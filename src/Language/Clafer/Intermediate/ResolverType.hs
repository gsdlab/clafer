{-# LANGUAGE NamedFieldPuns, FlexibleInstances, FlexibleContexts, GeneralizedNewtypeDeriving #-}
{-
 Copyright (C) 2012-2017 Jimmy Liang, Kacper Bak, Michal Antkiewicz <http://gsd.uwaterloo.ca>

 Permission is hereby granted, free of charge, to any person obtaining a copy of
 this software and associated documentation files (the "Software"), to deal in
 the Software without restriction, including without limitation the rights to
 use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies
 of the Software, and to permit persons to whom the Software is furnished to do
 so, subject to the following conditions:

 The above copyright notice and this permission notice shall be included in all
 copies or substantial portions of the Software.

 THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
 IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
 FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
 AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
 LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
 OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
 SOFTWARE.
-}
module Language.Clafer.Intermediate.ResolverType (resolveTModule, redundantExps)  where

import Language.ClaferT
import Language.Clafer.Common
import Language.Clafer.Intermediate.Intclafer hiding (uid)
import Language.Clafer.Intermediate.Desugarer
import Language.Clafer.Intermediate.TypeSystem
import Language.Clafer.Front.PrintClafer

import Control.Applicative
import Control.Exception (assert)
import Control.Lens ((&), (%~), traversed)
import Control.Lens.Plated (universeOn)
import Data.Data.Lens (biplate)
import Control.Monad
import Control.Monad.Except
import Control.Monad.Trans.List  -- instead of the deprecated Control.Monad.List
import Control.Monad.Reader
import Data.Either
import Data.List
import Data.Maybe
import Prelude hiding (exp)

type TypeDecls = [(String, IType)]
data TypeInfo = TypeInfo {iTypeDecls::TypeDecls, iUIDIClaferMap::UIDIClaferMap, iCurThis::IClafer, iCurPath::Maybe IType}

newtype TypeAnalysis a = TypeAnalysis (ReaderT TypeInfo (Either ClaferSErr) a)
  deriving (MonadError ClaferSErr, Monad, Functor, MonadReader TypeInfo, Applicative)

instance MonadFail TypeAnalysis where
  fail = throwError . ClaferErr

-- return the type of a UID but give preference to local declarations in quantified expressions, which shadow global names
typeOfUid :: MonadTypeAnalysis m => UID -> m IType
typeOfUid uid = fromMaybe (TClafer [uid]) . lookup uid <$> typeDecls

class MonadFail m => MonadTypeAnalysis m where
  -- What "this" refers to
  curThis :: m IClafer
  localCurThis :: IClafer -> m a -> m a

  -- The next path is a child of curPath (or Nothing)
  curPath :: m (Maybe IType)
  localCurPath :: IType -> m a -> m a

  -- Extra declarations
  typeDecls :: m TypeDecls
  localDecls :: TypeDecls -> m a -> m a

instance MonadTypeAnalysis TypeAnalysis where
  curThis = TypeAnalysis $ asks iCurThis
  localCurThis newThis (TypeAnalysis d) =
    TypeAnalysis $ local setCurThis d
    where
    setCurThis t = t{iCurThis = newThis}

  curPath = TypeAnalysis $ asks iCurPath
  localCurPath newPath (TypeAnalysis d) =
    TypeAnalysis $ local setCurPath d
    where
    setCurPath t = t{iCurPath = Just newPath}

  typeDecls = TypeAnalysis $ asks iTypeDecls
  localDecls extra (TypeAnalysis d) =
    TypeAnalysis $ local addTypeDecls d
    where
    addTypeDecls t@TypeInfo{iTypeDecls = c} = t{iTypeDecls = extra ++ c}

instance MonadTypeAnalysis m => MonadTypeAnalysis (ListT m) where
  curThis = lift curThis
  localCurThis = mapListT . localCurThis
  curPath = lift curPath
  localCurPath = mapListT . localCurPath
  typeDecls = lift typeDecls
  localDecls = mapListT . localDecls

instance MonadTypeAnalysis m => MonadTypeAnalysis (ExceptT ClaferSErr m) where
  curThis = lift curThis
  localCurThis = mapExceptT . localCurThis
  curPath = lift curPath
  localCurPath = mapExceptT . localCurPath
  typeDecls = lift typeDecls
  localDecls = mapExceptT . localDecls

-- | Type inference and checking
runTypeAnalysis :: TypeAnalysis a -> IModule -> Either ClaferSErr a
runTypeAnalysis (TypeAnalysis tc) imodule = runReaderT tc $ TypeInfo [] (createUidIClaferMap imodule) undefined Nothing

claferWithUid :: MonadFail m => UIDIClaferMap -> String -> m IClafer
claferWithUid uidIClaferMap' u = case findIClafer uidIClaferMap' u of
  Just c -> return c
  Nothing -> fail $ "ResolverType.claferWithUid: " ++ u ++ " not found!"

parentOf :: MonadFail m => UIDIClaferMap -> UID -> m UID
parentOf uidIClaferMap' c = case _parentUID <$> findIClafer uidIClaferMap' c of
  Just u -> return u
  Nothing -> fail $ "ResolverType.parentOf: " ++ c ++ " not found!"

{-
 - C is an direct child of B.
 -
 -  abstract A
 -    C      // C - child
 -  B : A    // B - parent
 -}
isIndirectChild :: MonadFail m => UIDIClaferMap -> UID -> UID -> m Bool
isIndirectChild uidIClaferMap' child parent = do
  (_:allSupers) <- hierarchy uidIClaferMap' parent
  childOfSupers <- mapM (isChild uidIClaferMap' child._uid) allSupers
  return $ or childOfSupers

isChild :: MonadFail m => UIDIClaferMap -> UID -> UID -> m Bool
isChild uidIClaferMap' child parent =
    case findIClafer uidIClaferMap' child of
        Nothing -> return False
        Just childIClafer -> do
            let directChild = (parent == _parentUID childIClafer)
            indirectChild <- isIndirectChild uidIClaferMap' child parent
            return $ directChild || indirectChild


str :: IType -> String
str t =
  case unionType t of
    [t'] -> t'
    ts   -> "[" ++ intercalate "," ts ++ "]"

showType :: PExp                   -> String
showType    PExp{ _iType=Nothing }  = "unknown type"
showType    PExp{ _iType=(Just t) } = show t

data TAMode
  = TAReferences    -- ^ Phase one: only process references
  | TAExpressions   -- ^ Phase two: only process constraints and goals

resolveTModule :: (IModule, GEnv) -> Either ClaferSErr IModule
resolveTModule (imodule, _) =
  case runTypeAnalysis (analysisReferences $ _mDecls imodule) imodule of
    Right mDecls' -> case runTypeAnalysis (analysisExpressions $ mDecls') imodule{_mDecls = mDecls'} of
      Right mDecls'' -> return imodule{_mDecls = mDecls''}
      Left err      -> throwError err
    Left err      -> throwError err
  where
  analysisReferences = mapM (resolveTElement TAReferences rootIdent)
  analysisExpressions = mapM (resolveTElement TAExpressions rootIdent)

-- Phase one: only process references
resolveTElement :: TAMode     -> String -> IElement          -> TypeAnalysis IElement
resolveTElement    TAReferences  _         (IEClafer iclafer) =
  do
    uidIClaferMap' <- asks iUIDIClaferMap
    reference' <- case _reference iclafer of
      Nothing -> return Nothing
      Just originalReference -> do
        refs' <- resolveTPExp $ _ref originalReference
        case refs' of
          []     -> return Nothing
          [ref'] -> return $ refWithNewType uidIClaferMap' originalReference ref'
          (ref':_) -> return $ refWithNewType uidIClaferMap' originalReference ref'
    elements' <- mapM (resolveTElement TAReferences (_uid iclafer)) (_elements iclafer)
    return $ IEClafer iclafer{_elements = elements', _reference=reference'}
  where
    refWithNewType uMap oRef r = let
        r' = r & iType.traversed %~ (addHierarchy uMap)
      in case _iType r' of
        Nothing -> Nothing
        Just t -> if isTBoolean t
                  then Nothing
                  else Just $ oRef{_ref=r'}
resolveTElement    TAReferences  _         iec@IEConstraint'{} = return iec
resolveTElement    TAReferences  _         ieg@IEGoal{} = return ieg
resolveTElement    TAReferences  _         iei@IEInitializer{} = return iei

-- Phase two: only process constraints and goals
resolveTElement    TAExpressions  _         (IEClafer iclafer) =
  do
    elements' <- mapM (resolveTElement TAExpressions (_uid iclafer)) (_elements iclafer)
    return $ IEClafer iclafer{_elements = elements'}
resolveTElement    TAExpressions parent'   (IEConstraint _isHard _pexp) =
  IEConstraint _isHard <$> (testBoolean =<< resolveTConstraint parent' _pexp)
  where
  testBoolean pexp' =
    do
      unless (isTBoolean $ typeOf pexp') $
        throwError $ SemanticErr (_inPos pexp') ("A constraint requires an expression of type 'TBoolean' but got '" ++ showType pexp' ++ "'")
      return pexp'
resolveTElement    TAExpressions parent' (IEGoal isMaximize' pexp') =
  IEGoal isMaximize' <$> resolveTConstraint parent' pexp'
-- the equation x = e of the initializer of x, a constraint of the parent of x (the root for a
-- top-level clafer), where e is written
resolveTElement    TAExpressions claf'   (IEInitializer k s clk pexp') =
  do
    uidIClaferMap' <- asks iUIDIClaferMap
    parentUID' <- _parentUID <$> claferWithUid uidIClaferMap' claf'
    let context' = if parentUID' == baseClafer then rootIdent else parentUID'
    pexp'' <- resolveTConstraint context' pexp'
    unless (isTBoolean $ typeOf pexp'') $
      throwError $ SemanticErr (_inPos pexp'') ("An initializer requires a value of the type of its reference, but got '" ++ showType pexp'' ++ "'")
    return $ IEInitializer k s clk pexp''

resolveTConstraint :: String -> PExp -> TypeAnalysis PExp
resolveTConstraint curThis' constraint =
  do
    uidIClaferMap' <- asks iUIDIClaferMap
    curThis'' <- claferWithUid uidIClaferMap' curThis'
    head <$> localCurThis curThis'' (resolveTPExp constraint :: TypeAnalysis [PExp])


resolveTPExp :: PExp -> TypeAnalysis [PExp]
resolveTPExp p =
  do
    x <- resolveTPExp' p
    case partitionEithers x of
      (f:_, []) -> throwError f                       -- Case 1: Only fails. Complain about the first one.
      ([], [])  -> throwError $ SemanticErr (_inPos p) ("No results but no errors for " ++ show p) -- Case 2: No success and no error message. Bug.
      (_,   xs) -> return xs                          -- Case 3: At least one success.

resolveTPExp' :: PExp -> TypeAnalysis [Either ClaferSErr PExp]
resolveTPExp' p@PExp{_inPos, _exp = IClaferId{_sident = "dref"}} = do
  uidIClaferMap' <- asks iUIDIClaferMap
  runListT $ runExceptT $ do
    curPath' <- curPath
    case curPath' of
      Just curPath'' -> do
        case concatMap (getTMaps uidIClaferMap') $ getTClafers uidIClaferMap' curPath'' of
          [t'] -> return $ p `withType` t'
          (t':_) -> return $ p `withType` t'
          [] -> throwError $ SemanticErr _inPos ("Cannot deref from type '" ++ str curPath'' ++ "'")
      Nothing -> throwError $ SemanticErr _inPos ("Cannot deref at the start of a path")
-- Name resolution fixes relation endpoints; type checking still has to resolve the
-- value expressions in restrictions (including Boolean shorthand and local bindings).
resolveTPExp' p@PExp{_inPos, _iType = Just TMap{}, _exp = IFunExp op args} | isRelation p =
  runListT $ runExceptT $ case args of
    [_] | op `elem` ["childRelation", "drefRelation", "parentRelation"] -> return p
    [l,r] | op `elem` [iDomain, iRange] -> do
      let (setArg, relArg) = if op == iDomain then (l,r) else (r,l)
      set' <- lift $ ListT $ local (\info -> info{iCurPath = Nothing}) $ resolveTPExp setArg
      rel' <- lift $ ListT $ resolveTPExp relArg
      uidMap <- lift $ lift $ asks iUIDIClaferMap
      let TMap dom rng = typeOf rel'
      overlap <- intersection uidMap (typeOf set') (if op == iDomain then dom else rng)
      when (isTBoolean (typeOf set') || isRelation set' || isNothing overlap) $
        throwError $ SemanticErr _inPos "Cannot restrict a relation with an incompatible set"
      return p{_exp = IFunExp op (if op == iDomain then [set',rel'] else [rel',set'])}
    _ -> do
      args' <- mapM (lift . ListT . resolveTPExp) args
      return p{_exp = IFunExp op args'}
resolveTPExp' p@PExp{_inPos, _exp = IClaferId{_sident = "parent"}} = do
  uidIClaferMap' <- asks iUIDIClaferMap
  runListT $ runExceptT $ do
    curPath' <- curPath
    case curPath' of
      Just curPath'' -> do
        parent' <- fromUnionType <$> runListT (parentOf uidIClaferMap' =<< liftList (unionType curPath''))
        when (isNothing parent') $
          throwError $ SemanticErr _inPos "Cannot parent from root"
        let result = p `withType` fromJust parent'
        return result
      Nothing -> throwError $ SemanticErr _inPos "Cannot parent at the start of a path"
resolveTPExp' p@PExp{_exp = IClaferId{_sident = "integer"}} = runListT $ runExceptT $ return $ p `withType` TInteger
resolveTPExp' p@PExp{_exp = IClaferId{_sident = "int"}} = runListT $ runExceptT $ return $ p `withType` TInteger
resolveTPExp' p@PExp{_exp = IClaferId{_sident = "string"}} = runListT $ runExceptT $ return $ p `withType` TString
resolveTPExp' p@PExp{_exp = IClaferId{_sident = "double"}} = runListT $ runExceptT $ return $ p `withType` TDouble
resolveTPExp' p@PExp{_exp = IClaferId{_sident = "real"}} = runListT $ runExceptT $ return $ p `withType` TReal
resolveTPExp' p@PExp{_exp = IClaferId{_sident = "decimal"}} = runListT $ runExceptT $ return $ p `withType` TDecimal
-- noclafer, the empty set, has no reference to dereference
resolveTPExp' p@PExp{_exp = IClaferId{_sident = "noclafer"}} = runListT $ runExceptT $ return $ p `withType` noClaferTClafer
-- clafer, the union of all clafers, which ResolverRoot writes out
resolveTPExp' p@PExp{_exp = IClaferId{_sident = "clafer"}} = runListT $ runExceptT $ return $ p `withType` claferTClafer
resolveTPExp' p@PExp{_inPos, _exp = IClaferId{_sident="this"}} =
  runListT $ runExceptT $ do
    sident' <- _uid <$> curThis
    result <- (p `withType`) <$> typeOfUid sident'
    return result
      <++>
      addDref result -- Case 2: Dereference the sident 1..* times
resolveTPExp' p@PExp{_inPos, _exp = IClaferId{_sident, _isTop}} = do
  uidIClaferMap' <- asks iUIDIClaferMap
  runListT $ runExceptT $ do
    curPath' <- curPath
    sident' <- if _sident == "this" then _uid <$> curThis else return _sident
    when (isJust curPath') $ do
      c <- mapM (isChild uidIClaferMap' sident') $ unionType $ fromJust curPath'
      let parentId' = str (fromJust curPath')
      unless (or c || parentId' == "root") $ throwError $ SemanticErr _inPos ("'" ++ sident' ++ "' is not a child of type '" ++ parentId' ++ "'")
    result <- (p `withType`) <$> typeOfUid sident'
    if _isTop
    then if isTBoolean (typeOf result)
         then return result
         else return result -- Case 1: Use the sident
                <++>
                addDref result -- Case 2: Dereference the sident 1..* times
                <++>
                addSome result
    else return result -- all not top-level identifiers must be in a path


resolveTPExp' p@PExp{_inPos, _exp} =
  runListT $ runExceptT $ (case _exp of
    e@IFunExp {_op = ".", _exps = [arg1, arg2]} -> do
        (iType', exp') <-  do
            arg1' <- lift $ ListT $ resolveTPExp arg1
            -- Implicit presence is an alternative of a navigable set, but a Boolean
            -- cannot itself be navigated (e.g., (some A).parent or a Boolean let binding).
            when (isTBoolean $ typeOf arg1') $
              throwError $ SemanticErr _inPos "Cannot navigate from a Boolean expression"
            localCurPath (typeOf arg1') $ do
                arg2' <- liftError $ lift $ ListT $ resolveTPExp arg2
                (case _iType arg2' of
                    Just (t'@TClafer{}) -> return (t', e{_exps = [arg1', arg2']})
                    Just (TMap{_so=s', _ta=t'}) -> do
                      uidMap <- lift $ lift $ asks iUIDIClaferMap
                      overlap <- intersection uidMap (typeOf arg1') s'
                      unless (isJust overlap) $
                        throwError $ SemanticErr _inPos "Cannot join a set with a relation of an incompatible domain"
                      return (t', e{_exps = [arg1', arg2']})
                    _ -> fail $ "Function '.' cannot be performed on " ++ showType arg1' ++ "\n.\n " ++ showType arg2')
        let result = p{_iType = Just iType', _exp = exp'}
        return result -- Case 1: Use the sident
          <++>
          addDref result -- Case 2: Dereference the sident 1..* times
          <++>
          addSome result
    _ -> do
      (iType', exp') <- ExceptT $ ListT $ resolveTExp _exp
      return p{_iType = Just iType', _exp = exp'})
  where
  resolveTExp :: IExp -> TypeAnalysis [Either ClaferSErr (IType, IExp)]
  resolveTExp e@(IInt _)    = runListT $ runExceptT $ return (TInteger, e)
  resolveTExp e@(IDouble _) = runListT $ runExceptT $ return (TDouble, e)
  resolveTExp e@(IDecimal _) = runListT $ runExceptT $ return (TDecimal, e)
  resolveTExp e@(IReal _) = runListT $ runExceptT $ return (TReal, e)
  resolveTExp e@(IStr _)    = runListT $ runExceptT $ return (TString, e)

  -- a behavioral pattern or a transition: formulas, each of which may be a set, which holds
  -- when it is not empty
  resolveTExp e@IFunExp {_op, _exps} | _op `elem` richTemporalOps =
    runListT $ runExceptT $ do
      args' <- mapM (lift . ListT . resolveTPExp) _exps
      unless (all (isTBoolean . typeOf) args') $
        throwError $ SemanticErr _inPos ("Function '" ++ _op ++ "' cannot be performed on " ++ intercalate ", " (map showType args'))
      return (TBoolean, e{_exps = args'})

  -- Negated implicit presence: !A becomes no A, while !yes for a Boolean binding stays !yes.
  resolveTExp (IFunExp op' [arg@(PExp{_exp = IFunExp pres [_]})]) | op' == iNot && pres == iPresence = do
    alts <- runListT $ runExceptT $ do
      body' <- liftError $ lift $ ListT $ resolveTPExp arg
      return $ case body' of
        PExp{_exp = IDeclPExp ISome [] inner} -> (TBoolean, IDeclPExp INo [] inner)
        _                                     -> (TBoolean, IFunExp iNot [body'])
    return $ nubRights alts

  -- Implicit presence coercion in a Boolean position: a Boolean stays itself, a set gets `some`.
  -- Deduplicate before Boolean operators form Cartesian products (avoids 2^n copies).
  resolveTExp (IFunExp op' [arg]) | op' == iPresence = do
    alts <- runListT $ runExceptT $ do
      body' <- liftError $ lift $ ListT $ resolveTPExp arg
      if isTBoolean (typeOf body')
        then case body' of PExp{_exp = bExp} -> return (TBoolean, bExp)
        else do
          PExp{_exp = sExp} <- addSome body'
          return (TBoolean, sExp)
    return $ nubRights alts

  resolveTExp e@IFunExp {_op, _exps = [arg]} =
    runListT $ runExceptT $ do
      arg' <- lift $ ListT $ resolveTPExp arg
      let t = typeOf arg'
      let
          test c =
            unless c $
              throwError $ SemanticErr _inPos ("Function '" ++ _op ++ "' cannot be performed on " ++ _op ++ " '" ++ showType arg' ++ "'")
      let result
            | _op == iNot = test (isTBoolean t) >> return TBoolean
            | _op `elem` ltlUnOps = test (isTBoolean t) >> return TBoolean
            | _op == iCSet = return TInteger
            -- a sum of decimals is a decimal; a sum/product of doubles (or double + integer) is a double
            | _op == iSumSet =
                test (allNumeric t && not (isTReal t) && not (isTDecimal t && isTDouble t))
                  >> return (if isTDouble t then TDouble else if isTDecimal t then TDecimal else TInteger)
            | _op == iProdSet =
                test (allNumeric t && not (isTReal t) && not (isTDecimal t))
                  >> return (if isTDouble t then TDouble else TInteger)
            | _op `elem` [iMin, iMinimum, iMaximum, iMinimize, iMaximize] = test (numeric t) >> return t
            | otherwise = assert False $ fail $ "Unknown op '" ++ _op ++ "'"
      result' <- result
      return (result', splitUnion result' e{_exps = [arg']})
    where
    -- The generators sum (multiply) the references of each instance, so
    -- sum (a ++ b) becomes sum a + sum b, and product (a ++ b) product a * product b.
    -- A constant in the union is added (multiplied) as is.
    -- Binary64 (double) folds sort all occurrences together before rounding each step,
    -- so splitting a union into separately rounded folds would change the result.
    splitUnion t' e'@IFunExp{_op = op', _exps = [PExp{_exp = IFunExp "++" [a, b]}]}
      | op' `elem` [iSumSet, iProdSet], not (isTDouble t') = IFunExp (if op' == iSumSet then iPlus else iMul) [part a, part b]
      | otherwise = e'
      where
      part a'@PExp{_exp = IInt _} = a'
      part a'@PExp{_exp = IDecimal _} = a'
      part a'@(PExp _ _ pos' _) = PExp (Just t') "" pos' (splitUnion t' $ IFunExp op' [a'])
    splitUnion _ e' = e'

  -- The unions of the fewest unrelated types (with distinct topmost supers) come
  -- first, so that a reference is dereferenced when that makes the operands
  -- alike: in `others ++ p1`, with `others -> Person` and `p1 : Person`,
  -- others.dref ++ p1 (Person) is preferred over others ++ p1 (others or
  -- Person), and in `BobPicks ++ 3`, BobPicks.dref ++ 3 (integer) over
  -- BobPicks ++ 3 (BobPicks or integer). Among equally good unions, the
  -- original order (without dereferencing) is kept. Unions of booleans come last.
  resolveTExp e@IFunExp {_op = "++", _exps = [arg1, arg2]} = do
      uidIClaferMap' <- asks iUIDIClaferMap
      unions <- runListT $ runExceptT $ do
        arg1' <- lift $ ListT $ resolveTPExp arg1
        arg2' <- lift $ ListT $ resolveTPExp arg2
        when (isRelation arg1' /= isRelation arg2') $
          throwError $ SemanticErr _inPos "Cannot combine a binary relation with a set"
        let t1 = typeOf arg1'
        let t2 = typeOf arg2'
        return (t1 +++ t2, e{_exps = [arg1', arg2']})
      return $ sortOn (either (const (True, maxBound)) (rank uidIClaferMap' . fst)) unions
    where
      rank uidIClaferMap' t = (isTBoolean t, length $ nub $ map (topmost uidIClaferMap') $ unionType t)
      topmost uidIClaferMap' u = maybe u (last . mapHierarchy _uid getSuper uidIClaferMap') $ findIClafer uidIClaferMap' u


  -- The alternatives which type check only through the type "clafer" come last.
  -- For example, under the reference `services -> Service` of Machine,
  -- `this.machine = parent` is this.dref.machine.dref = this.parent; the
  -- alternative this.dref.machine = this.dref.parent, the parent of the abstract
  -- Service of type "clafer", also type checks.
  -- A comparison, an intersection or a difference of two navigations to reference clafers is
  -- of their targets, e.g.,
  -- `this.a = parent.b.a` is this.a.dref = parent.b.a.dref: the instances of `a` under different
  -- parents are never equal (#87). An operand that is `this`, a variable or ends with `dref`
  -- is compared as it is.
  resolveTExp e@IFunExp {_op, _exps = [arg1, arg2]} = do
    uidIClaferMap' <- asks iUIDIClaferMap
    sortOn (either (const (maxBound, maxBound)) (\(_, e') -> (viaClafer e', comparesReferences uidIClaferMap' e'))) <$> (runListT $ runExceptT $ do
      arg1' <- lift $ ListT $ resolveTPExp arg1
      arg2' <- lift $ ListT $ resolveTPExp arg2
      let t1 = typeOf arg1'
      let t2 = typeOf arg2'
      when (isRelation arg1' /= isRelation arg2') $
        throwError $ SemanticErr _inPos "Cannot combine a value set and a binary relation; join the relation with a set first"
      let testIntersect e1 e2 =
            do
              it <- intersection uidIClaferMap' e1 e2
              case it of
                Just it' -> if isTBoolean it'
                            then throwError $ SemanticErr _inPos ("Function '" ++ _op ++ "' cannot be performed on\n" ++ showType arg1' ++ "\n" ++ _op ++ "\n" ++ showType arg2')
                            else return it'
                Nothing  -> throwError $ SemanticErr _inPos ("Function '" ++ _op ++ "' cannot be performed on\n" ++ showType arg1' ++ "\n" ++ _op ++ "\n" ++ showType arg2')
      let test c =
            unless c $
              throwError $ SemanticErr _inPos ("Function '" ++ _op ++ "' cannot be performed on\n" ++ showType arg1' ++ "\n" ++ _op ++ "\n" ++ showType arg2')
      let result
            | _op `elem` logBinOps = test (isTBoolean t1 && isTBoolean t2) >> return TBoolean
            | _op `elem` ltlBinOps = test (isTBoolean t1 && isTBoolean t2) >> return TBoolean
            | _op `elem` [iLt, iGt, iLte, iGte] = test (numeric t1 && numeric t2) >> return TBoolean
            | _op `elem` [iEq, iNeq] = testIntersect t1 t2 >> return TBoolean
            | _op == iDifference = testIntersect t1 t2 >> return t1
            | _op == iIntersection = testIntersect t1 t2
            | _op `elem` [iDomain, iRange] = testIntersect t1 t2
            | _op `elem` relSetBinOps = testIntersect t1 t2 >> return TBoolean
            | _op `elem` [iSub, iMul, iDiv, iRem] = test (allNumeric t1 && allNumeric t2) >> return (coerce t1 t2)
            | _op == iPlus =
                (test (isTString t1 && isTString t2) >> return TString) -- Case 1: String concatenation
                `catchError`
                const (test (allNumeric t1 && allNumeric t2) >> return (coerce t1 t2)) -- Case 2: Addition
            | otherwise = fail $ "ResolverType: Unknown op: " ++ show e
      result' <- result
      return (result', e{_exps = [arg1', arg2']}))
    where
      -- the number of operands of type "clafer"
      viaClafer :: IExp -> Int
      viaClafer IFunExp{_exps = exps'} = length [ () | PExp{_iType = Just t} <- exps', "clafer" `elem` unionType t ]
      viaClafer _ = 0
      -- whether a comparison, an intersection or a difference is of the instances of reference
      -- clafers on both sides
      comparesReferences :: UIDIClaferMap -> IExp -> Int
      comparesReferences uidIClaferMap' IFunExp{_op = op', _exps = [e1, e2]}
        | op' `elem` [iEq, iNeq, iIn, iNin, iIntersection, iDifference], all (isReferenceNav uidIClaferMap') [e1, e2] = 1
      comparesReferences _ _ = 0
      isReferenceNav uidIClaferMap' pexp = case lastName pexp of
        Just uid' -> maybe False (any (not . null) . mapHierarchy getReference getSuper uidIClaferMap') $ findIClafer uidIClaferMap' uid'
        Nothing -> False
      lastName PExp{_exp = IFunExp op' [_, r]} | op' == iJoin = lastName r
      lastName PExp{_exp = IClaferId{_sident = s, _binding = b}}
        | s `notElem` specialNames, not (isLocalBind b) = Just s
      lastName _ = Nothing
      isLocalBind (LocalBind _)    = True
      isLocalBind (CapturedBind _) = True
      isLocalBind _                = False

  resolveTExp e@(IFunExp "ifthenelse" [arg1, arg2, arg3]) = do
    uidIClaferMap' <- asks iUIDIClaferMap
    runListT $ runExceptT $ do
      arg1' <- lift $ ListT $ resolveTPExp arg1
      arg2' <- lift $ ListT $ resolveTPExp arg2
      arg3' <- lift $ ListT $ resolveTPExp arg3
      when (isRelation arg2' /= isRelation arg3') $
        throwError $ SemanticErr _inPos "Conditional branches must have the same arity"
      let t1 = typeOf arg1'
      let t2 = typeOf arg2'
      let t3 = typeOf arg3'

      unless (isTBoolean t1) $
        throwError $ SemanticErr _inPos ("The type of condition in 'if/then/else' must be 'TBoolean', insted it is " ++ showType arg1')

      it <- getIfThenElseType uidIClaferMap' t2 t3
      t <- case it of
        Just it' -> return it'
        Nothing  -> throwError $ SemanticErr _inPos ("Function 'if/then/else' cannot be performed on \nif\n" ++ showType arg1' ++ "\nthen\n" ++ showType arg2' ++ "\nelse\n" ++ showType arg3')

      return (t, e{_exps = [arg1', arg2', arg3']})
  resolveTExp (IDeclPExp ISum [d@IDecl{_decls = [n], _body = domain}] body') =
    runListT $ runExceptT $ do
      domain' <- lift $ ListT $ resolveTPExp domain
      unless (case typeOf domain' of TClafer{} -> True; TUnion ts -> all isObject ts; _ -> False) $
        throwError $ SemanticErr _inPos "A filtered aggregate domain must be a set of clafer instances"
      localDecls [(n, typeOf domain')] $ do
        body'' <- liftError $ lift $ ListT $ resolveTPExp body'
        unless (typeOf body'' == TInteger) $
          throwError $ SemanticErr _inPos "A filtered aggregate requires an integer body"
        return (TInteger, IDeclPExp ISum [d{_body = domain'}] body'')
    where
      isObject TClafer{} = True
      isObject _ = False
  -- some P, no P, one P
  -- P must not be TBoolean
  resolveTExp e@IDeclPExp{_oDecls=[], _bpexp} =
    runListT $ runExceptT $ do
      bpexp' <- liftError $ lift $ ListT $ resolveTPExp _bpexp
      case _iType bpexp' of
          Nothing -> fail $ "resolveTExp@IDeclPExp: No type computed for body\n" ++ show bpexp'
          Just t' -> if  isTBoolean t'
                     then throwError $ SemanticErr _inPos "The type of body of a quantified expression without local declarations must not be 'TBoolean'"
                     else return $ (TBoolean, e{_bpexp = bpexp'})
  -- some x : X | P, no x : X | P, one x : X | P
  -- X must not be TBoolean, P must be TBoolean
  resolveTExp e@IDeclPExp{_oDecls, _bpexp} =
    runListT $ runExceptT $ do
      oDecls' <- mapM resolveTDecl _oDecls
      let extraDecls = [(decl, typeOf $ _body oDecl) | oDecl <- oDecls', decl <- _decls oDecl]
      localDecls extraDecls $ do
        bpexp' <- liftError $ lift $ ListT $ resolveTPExp _bpexp
        case _iType bpexp' of
            Nothing -> fail $ "resolveTExp@IDeclPExp: No type computed for body\n" ++ show bpexp'
            Just t' -> if  isTBoolean t'
                       then return $ (TBoolean, e{_oDecls = oDecls', _bpexp = bpexp'})
                       else throwError $ SemanticErr _inPos $ "The type of body of a quantified expression with local declarations must be 'TBoolean', instead it is\n" ++ showType bpexp'
    where
    resolveTDecl d@IDecl{_body} =
      do
        body' <- lift $ ListT $ resolveTPExp _body
        case _iType body' of
            Nothing -> fail $ "resolveTExp@IDeclPExp: No type computed for local declaration\n" ++ show body'
            Just t' -> if  isTBoolean t'
                       then throwError $ SemanticErr _inPos "The type of declaration of a quantified expression must not be 'TBoolean'"
                       else return $ d{_body = body'}
  -- let v = val in body: resolve val to its first typing (so head sets stay heads)
  -- and resolve body with v bound to that type.
  resolveTExp (ILet v val@(PExp{_inPos = valPos}) letB) =
    runListT $ runExceptT $ do
      val' <- liftError $ ExceptT $ ListT $ do
        xs <- resolveTPExp' val
        case partitionEithers xs of
          (f:_, []) -> return [Left f]
          ([], [])  -> return [Left $ SemanticErr valPos ("No results but no errors for " ++ show val)]
          (_, v':_) -> return [Right v']
      body' <- liftError $ lift $ ListT $ localDecls [(v, typeOf val')] $ resolveTPExp letB
      return (typeOf body', ILet v val' body')
  resolveTExp e = fail $ "Unknown iexp: " ++ show e

-- Adds "dref"s at the end, effectively dereferencing Clafers when needed.
addDref :: PExp -> ExceptT ClaferSErr (ListT TypeAnalysis) PExp
addDref pexp =
  do
    localCurPath (typeOf pexp) $ do
      deref <- ExceptT (ListT $ resolveTPExp' $ newPExp $ IClaferId "" "dref" False NoBind) `catchError` const (lift mzero)
      let result = newPExp (IFunExp "." [pexp, deref]) `withType` typeOf deref
      return result <++> addDref result
  where
  newPExp = PExp Nothing "" $ _inPos pexp

-- Adds a quantifier "some" at the beginning, effectively turning an identifier into a TBoolean expression
addSome :: PExp -> ExceptT ClaferSErr (ListT TypeAnalysis) PExp
addSome pexp =
  do
    localCurPath (typeOf pexp) $ return $ (newPExp $ IDeclPExp ISome [] pexp) `withType` TBoolean
  where
  newPExp = PExp Nothing "" $ _inPos pexp

typeOf :: PExp -> IType
typeOf pexp = fromMaybe (error "No type") $ _iType pexp

withType :: PExp -> IType -> PExp
withType p t = p{_iType = Just t}

(<++>) :: MonadPlus m => ExceptT e m a -> ExceptT e m a -> ExceptT e m a
(ExceptT a) <++> (ExceptT b) = ExceptT $ a `mplus` b

liftError :: MonadError e m => ExceptT e m a -> ExceptT e m a
liftError e =
  liftCatch' catchError e throwError
  where
  liftCatch' catchError' m h = ExceptT $ runExceptT m `catchError'` (runExceptT . h)

{-
 -
 - Utility functions
 -
 -}

liftList :: Monad m => [a] -> ListT m a
liftList = ListT . return

nubRights :: Eq b => [Either a b] -> [Either a b]
nubRights = go []
  where
    go _ [] = []
    go seen (Left err : rest) = Left err : go seen rest
    go seen (Right x : rest)
      | x `elem` seen = go seen rest
      | otherwise     = Right x : go (x : seen) rest

syntaxOf :: PExp -> String
syntaxOf = printTree . sugarExp

-- | The comparisons, differences and intersections of an expression with itself, e.g., @x = x@:
-- correct, but probably not what was meant, so the compiler warns about them
redundantExps :: IModule -> [PExp]
redundantExps imodule =
  [ p | p@PExp{_exp = IFunExp fun [e1, e2]} <- universeOn biplate imodule
      , fun `elem` [iEq, iNeq, iDifference, iIntersection]
      , e1 `sameAs` e2 ]

-- Returns true iff the left and right expressions are syntactically identical
sameAs :: PExp -> PExp -> Bool
sameAs e1 e2 = syntaxOf e1 == syntaxOf e2 -- Not very efficient but hopefully correct
