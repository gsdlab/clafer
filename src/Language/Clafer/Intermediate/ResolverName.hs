{-# LANGUAGE FlexibleContexts #-}

{-
 Copyright (C) 2012-2017 Kacper Bak, Jimmy Liang, Michal Antkiewicz <http://gsd.uwaterloo.ca>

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
module Language.Clafer.Intermediate.ResolverName where

import Control.Applicative
import Control.Monad
import Control.Monad.Except
import Control.Monad.Trans.Maybe
import Control.Monad.State
import Data.Maybe
import Data.Function
import Data.List
import Prelude

import Language.ClaferT
import Language.Clafer.Common
import Language.Clafer.Intermediate.Intclafer

-- | this environment is created for each clafer
data SEnv
  = SEnv
  { clafers :: [IClafer]                 -- (constant) top level clafers
  , context :: Maybe IClafer             -- context of a constraint
  , subClafers :: [(IClafer, [IClafer])] -- descendans (BFS)
  , ancClafers :: [(IClafer, [IClafer])] -- ancesors (BFS)
  , bindings :: [([String], [IClafer], Bool)]  -- local names (True = let-captured)
  , resPath :: [IClafer]                 -- path to the current clafer
  , genv :: GEnv                         -- (constant)
  , aClafers :: [(IClafer, [IClafer])]   -- (constant) abstract clafers (BFS)
  , cClafers :: [(IClafer, [IClafer])]   -- (constant) all concrete clafers (BFS)
  , parentEnv :: Maybe SEnv              -- the environment of the parent of the context, where
                                         -- the equation of an initializer is resolved ('IEInitializer')
  } deriving Show

-- | How a given name was resolved
data HowResolved
  = Special     -- ^ "this", "parent", "dref", "root", "clafer", "children" and "noclafer"
  | TypeSpecial -- ^ primitive type: "integer", "string"
  | Binding     -- ^ local variable (in quantifiers)
  | CapturedBinding -- ^ local let-bound variable
  | Subclafers  -- ^ clafer's descendant
  | Reference   -- ^ resolved by a reference
  | TargetChild -- ^ child of the target of the reference clafer (the context)
  | Ancestor    -- ^ clafer's ancestor
  | AbsClafer   -- ^ abstract clafer
  | TopClafer   -- ^ non-abstract top-level clafer
  deriving (Eq, Show)

type Resolve = Either ClaferSErr

-- initialize the cache (env)
defSEnv :: GEnv -> [IElement] -> SEnv
defSEnv genv' declarations = env {aClafers = rCl aClafers',
                                 cClafers = rCl cClafers'}
  where
  env = SEnv (toClafers declarations) Nothing [] [] [] [] genv' [] [] Nothing
  rCl cs = bfs toNodeDeep $ map (\c -> env{context = Just c, resPath = [c]}) cs
  (aClafers', cClafers') = partition _isAbstract $ clafers env

checkDuplicateSiblings :: IModule -> Resolve [IElement]
checkDuplicateSiblings tree = case checkDuplicateSiblings' $ _mDecls tree of
  Just (name, pos') -> throwError $ SemanticErr pos' $ "Duplicate name: " ++ name
  Nothing -> return $ _mDecls tree

checkDuplicateSiblings' :: [IElement] -> Maybe (String,Span)
checkDuplicateSiblings' tree =if (isJust check) then check
                              else checkForJust $ map checkDuplicateSiblings' elementsList
  where
    clafers' = [ c | IEClafer c <- tree ]
    check = checkListDuplicates $ map (\c -> (_ident c, _cinPos c)) clafers'
    elementsList = map _elements clafers'


checkForJust :: [Maybe (String,Span)] -> Maybe (String,Span)
checkForJust [] = Nothing
checkForJust (h:rest) = if (isJust h) then
                          h
                        else
                          checkForJust rest

checkListDuplicates :: [(String, Span)] -> Maybe (String,Span)
checkListDuplicates list = checkListDuplicates' $ sortBy (compare `on` fst) list

checkListDuplicates' :: [(String,Span)] -> Maybe (String,Span)
checkListDuplicates' [] = Nothing
checkListDuplicates' [_] = Nothing
checkListDuplicates' ((a,b):(c,d):rest) = if a == c then
                                    Just (a,b)
                                  else
                                    checkListDuplicates' ((c,d):rest)

isIEClafer :: IElement -> Bool
isIEClafer (IEClafer _) = True
isIEClafer _            = False

resolveModuleNames :: (IModule, GEnv) -> Resolve IModule
resolveModuleNames    (imodule, genv') =
  do
    decls' <- checkDuplicateSiblings imodule
    let defaultSEnv = defSEnv genv' decls'
    mDecls' <- mapM (resolveElement defaultSEnv) decls'
    return $ imodule{_mDecls = mDecls'}

resolveClafer :: SEnv -> IClafer -> Resolve IClafer
resolveClafer env clafer =
  do
    elements' <- mapM (resolveElement env'{ subClafers = subClafers'
                                          , ancClafers = ancClafers'
                                          , parentEnv = Just env}) $
                          _elements clafer
    return $ clafer {_elements = elements'}
  where
  env' = env {context = Just clafer, resPath = clafer : resPath env}
  subClafers' = tail $ bfs toNodeDeep [env'{resPath = [clafer]}]
  ancClafers' = init (tails $ resPath env) >>= mkAncestorList env

mkAncestorList :: SEnv -> [IClafer] -> [(IClafer, [IClafer])]
mkAncestorList env rp =
  bfs toNodeDeep [env{context = Just $ head rp, resPath = rp}]

resolveElement :: SEnv -> IElement -> Resolve IElement
resolveElement env x = case x of
  IEClafer clafer  -> IEClafer <$> resolveClafer env clafer
  IEConstraint isHard' pexp  -> IEConstraint isHard' <$> resolvePExp env pexp
  IEGoal isMaximize' pexp  -> IEGoal isMaximize' <$> resolvePExp env pexp
  -- the equation of an initializer, in the context of the parent, where its value is written
  IEInitializer k s clk pexp -> case parentEnv env of
    Just penv -> IEInitializer k s clk <$> resolvePExp penv pexp
    Nothing -> throwError $ SemanticErr (_inPos pexp) "BUG: an initializer outside a clafer"

resolvePExp :: SEnv -> PExp                          -> Resolve PExp
resolvePExp    env     pexp@PExp{_exp=x} = case x of
  -- only local declarations change the environment
  IDeclPExp quant' decls' pexp2 -> do
    let (decls'', env') = runState (runExceptT $ (mapM (ExceptT . processDecl) decls')) env
    exp' <- IDeclPExp quant' <$> decls'' <*> resolvePExp env' pexp2
    return pexp{_exp=exp'}

  ILet n val body' -> do
    (val', path) <- resolveLetVal env val
    let env' = env { bindings = ([n], path, True) : bindings env }
    body'' <- resolvePExp env' body'
    return pexp{_exp = ILet n val' body''}

  IFunExp "." _ -> fst <$> resolveNav env pexp True
  IFunExp op' exps' -> do
                         exp' <- IFunExp op' <$> mapM (resolvePExp env) exps'
                         return $ pexp {_exp = exp'}
  IInt _ -> return pexp
  IDouble _ -> return pexp
  IDecimal _ -> return pexp
  IReal _ -> return pexp
  IStr _ -> return pexp
  IClaferId{} -> fst <$> resolveNav env pexp True

liftError :: Monad m => Either e a -> ExceptT e m a
liftError = ExceptT . return

processDecl :: MonadState SEnv m => IDecl -> m (Resolve IDecl)
processDecl decl = runExceptT $ do
  env <- lift get
  (body', path) <- liftError $ resolveNav env (_body decl) True
  lift $ modify (\e -> e { bindings = (_decls decl, path, False) : bindings e })
  return $ decl {_body = body'}

-- | Resolves a @let@ right-hand side or set expression, returning the resolved expression and
--   the clafer navigation path (if the expression denotes instances of a clafer) so that uses
--   of the bound name can still navigate to its children, parent or reference targets.
resolveLetVal :: SEnv -> PExp -> Resolve (PExp, [IClafer])
resolveLetVal env pexp0@PExp{_exp = x} = case x of
  ILet n val body' -> do
    (val', path) <- resolveLetVal env val
    let env' = env { bindings = ([n], path, True) : bindings env }
    (body'', path2) <- resolveLetVal env' body'
    return (pexp0{_exp = ILet n val' body''}, path2)
  IFunExp "." _ -> resolveNav env pexp0 True
  IClaferId{} -> resolveNav env pexp0 True
  IFunExp op' [l, r] | op' `elem` [iUnion, iIntersection, iDifference] -> do
    (l', pathL) <- resolveLetVal env l
    (r', pathR) <- resolveLetVal env r
    let path'
          | op' == iDifference   = pathL
          | op' == iIntersection = if null pathR then pathL else pathR
          | otherwise            = commonPath env pathL pathR
    return (pexp0{_exp = IFunExp op' [l', r']}, path')
  IFunExp op' [c, t, e] | op' == iIfThenElse -> do
    c' <- resolvePExp env c
    (t', pathT) <- resolveLetVal env t
    (e', pathE) <- resolveLetVal env e
    return (pexp0{_exp = IFunExp op' [c', t', e']}, commonPath env pathT pathE)
  _ -> do
    pexp' <- resolvePExp env pexp0
    return (pexp', [])

commonPath :: SEnv -> [IClafer] -> [IClafer] -> [IClafer]
commonPath _ [] p2 = p2
commonPath _ p1 [] = p1
commonPath env p1@(c1 : _) (c2 : _)
  | _uid c1 == _uid c2 = p1
  | otherwise = case find (`elem` supers c2) (supers c1) of
      Just s | _uid s `notElem` [rootIdent, baseClafer] -> [s]
      _ -> []
  where
  uidMap = uidClaferMap $ genv env
  supers c = findHierarchy getSuper uidMap c

resolveNav :: SEnv -> PExp                         -> Bool   -> Resolve (PExp, [IClafer])
resolveNav    env     pexp0@PExp{_inPos=pos', _exp=x} isFirst =
  case x of
    -- a navigation from the empty set is empty, whatever it navigates to, so the names after
    -- `noclafer` are not resolved; the compiler warns about it
    IFunExp "." [pexp1, _] | fromNoClafer pexp1 -> return (pexp0{_exp = noClaferIExp}, [])
    IFunExp "." [pexp1,pexp2] -> do
      (pexp1', path1) <- resolveNav env                                               pexp1 True
      (pexp2', path2) <- resolveNav env{context = listToMaybe path1, resPath = path1} pexp2 False
      -- if `dref` was added to the RHS we need to left rotate the tree
      case pexp2' of
        PExp{_exp=IFunExp "." [pexp2'l, pexp2'r]} -> case pexp2'l of
          -- after an explicit `dref`, e.g., to a union of clafers, a name of its target needs
          -- no second `dref`
          PExp{_exp=IClaferId{_sident="dref"}} | endsWithDref pexp1' ->
            return (pexp0{_exp=IFunExp iJoin [pexp1', pexp2'r]}, path2)
          PExp{_exp=IClaferId{_sident="dref"}} ->
            let -- move the `dref` to the LHS
              pexp0' = pexp0{_exp=IFunExp iJoin [pexp1', pexp2'l]}
            in -- keep the RHS as is
              return (pexp2{_exp=IFunExp iJoin [pexp0', pexp2'r]}, path2)
          _ -> return (pexp0{_exp=IFunExp iJoin [pexp1', pexp2']}, path2)
        -- the parent of an instance of a top-level clafer is the root (#112); that of another set
        -- of instances is the root when the set is not empty, which ResolverRoot decides
        PExp{_exp=IClaferId{_sident="parent"}} | Just c <- listToMaybe path1, isRootChild c, isSingleInstance pexp1' ->
          return (pexp0{_exp=rootIExp}, [])
        _ -> return (pexp0{_exp=IFunExp iJoin [pexp1', pexp2']}, path2)
    -- a navigation from an intersection or a difference of sets, e.g., (this ** g.f2).parent,
    -- which ResolverRoot writes for a split constraint (#112) and an explicit model keeps: the
    -- set is in the right operand of `**` and in the left of `--`, whose path the navigation
    -- continues from
    IFunExp op' [l, r] | op' `elem` [iUnion, iIntersection, iDifference] -> do
      (l', pathL) <- resolveLetVal env l
      (r', pathR) <- resolveLetVal env r
      let path'
            | op' == iDifference   = pathL
            | op' == iIntersection = if null pathR then pathL else pathR
            | otherwise            = commonPath env pathL pathR
      return (pexp0{_exp = IFunExp op' [l', r']}, path')
    IFunExp op' [c, t, e] | op' == iIfThenElse -> do
      c' <- resolvePExp env c
      (t', pathT) <- resolveLetVal env t
      (e', pathE) <- resolveLetVal env e
      return (pexp0{_exp = IFunExp op' [c', t', e']}, commonPath env pathT pathE)
    ILet n val body' -> do
      (val', path) <- resolveLetVal env val
      let env' = env { bindings = ([n], path, True) : bindings env }
      (body'', path2) <- resolveNav env' body' True
      return (pexp0{_exp = ILet n val' body''}, path2)
    IClaferId _ "root" _ _ -> return (pexp0, [])
    IClaferId _ "noclafer" _ _ -> return (pexp0{_exp = noClaferIExp}, [])
    -- clafer as a value, the union of all clafers, which ResolverRoot writes out
    IClaferId _ "clafer" _ _ | isFirst -> return (pexp0{_exp = IClaferId "" baseClafer True (GlobalBind baseClafer)}, [])
    IClaferId modName' id' _ _ -> if isFirst
      then do
             (exp', path') <- mkPath pos' env <$> resolveName pos' env id'
             return (pexp0{_exp=exp'}, derefPath env id' path')
      else do
             (exp', path') <- case resPath env of
               [] -> mkPath' pos' modName' <$> resolveTopLevelName pos' env id'
               _  -> mkPath' pos' modName' <$> resolveImmName pos' env id'
             return (pexp0{_exp=exp'}, derefPath env id' path')
    y -> throwError $ SemanticErr pos' $ "Cannot resolve nav of " ++ show y

-- | A concrete top-level clafer, whose parent is the root. The root is synthetic: it has no
--   instance in the outputs, and a navigation from it is a navigation from the top level.
isRootChild :: IClafer -> Bool
isRootChild c = _parentUID c == rootIdent && not (_isAbstract c)

-- | @this@ or a variable: one instance, whose parent always exists. The parent of a set of
--   instances of a top-level clafer is the root only when the set is not empty.
isSingleInstance :: PExp -> Bool
isSingleInstance PExp{_exp=IClaferId{_sident=s}} | s == thisIdent = True
isSingleInstance PExp{_exp=IClaferId{_binding=LocalBind _}} = True
isSingleInstance _ = False

rootIExp :: IExp
rootIExp = IClaferId "" rootIdent True (GlobalBind rootIdent)

noClaferIExp :: IExp
noClaferIExp = IClaferId "" noClaferIdent True (GlobalBind noClaferIdent)

-- | A navigation that starts at @noclafer@, e.g., @noclafer@ in @noclafer.d.e@, before resolution
fromNoClafer :: PExp -> Bool
fromNoClafer PExp{_exp = IFunExp "." [l, _]} = fromNoClafer l
fromNoClafer p = isNoClafer p

endsWithDref :: PExp -> Bool
endsWithDref PExp{_exp=IClaferId{_sident=s}} = s == drefIdent
endsWithDref PExp{_exp=IFunExp "." [_, r]} = endsWithDref r
endsWithDref _ = False

-- | After @dref@, the path continues at the target of the reference, which a clafer declares or
--   inherits, so that the names after it are the target's children: @this.dref.speed@ under
--   @l -> Port@ is the @speed@ of the port, not @this.dref.dref.speed@. A reference to a union
--   of clafers has no single target, and the path stays at the reference clafer.
derefPath :: SEnv -> String -> [IClafer] -> [IClafer]
derefPath env id' path
  | id' == drefIdent, c : _ <- path
  , [target] : _ <- filter (not . null) $ mapHierarchy getReference getSuper uidMap c
  , Just t <- findIClafer uidMap target
  = t : path
  | otherwise = path
  where
  uidMap = uidClaferMap $ genv env

-- | Depending on how resolved construct a navigation path from 'context env'
mkPath :: Span -> SEnv -> (HowResolved, String, [IClafer]) -> (IExp, [IClafer])
mkPath    pos'    env     (howResolved, id',    path)       = case howResolved of
  Binding -> (IClaferId "" id' True (LocalBind id'), path)
  CapturedBinding -> (IClaferId "" id' True (CapturedBind id'), path)
  Special -> (specIExp id', path)
  TypeSpecial -> (IClaferId "" id' True (GlobalBind id'), path)
  Subclafers -> (toNav $ tail $ reverse $ map toTuple path, path)
  Ancestor -> (toNav' pos' $ adjustAncestor (fromJust $ context env)
                                       (reverse $ map toTuple $ resPath env)
                                       (reverse $ map toTuple path), path)
  Reference -> (toNav' pos' $ reverse $ map toTuple path, path)
  TargetChild -> (toNav [("dref", context env), (id', Just $ head path)], path)
  AbsClafer -> (toNav' pos' $ reverse $ map toTuple path, path)
  TopClafer -> (toNav' pos' $ reverse $ map toTuple path, path)
  where
  toNav tuplePath = foldl'
          (\exp' (id'', cbind) -> IFunExp iJoin [pExpDefPid pos' exp', mkPLClaferId pos' id'' False $ createBind cbind])
          (IClaferId "" thisIdent True (createBind $ context env))
          tuplePath
  specIExp "this"     = IClaferId "" thisIdent True (createBind $ context env)
  -- at the top level, the parent of a concrete clafer is the root (#112); that of an abstract
  -- one is the parent of the instances of its subclafers
  specIExp "parent"   = case (path, context env) of
    ([], Just c) | isRootChild c -> rootIExp
    _ -> toNav [("parent", listToMaybe path)]
  specIExp "dref"     = toNav [("dref", Just $ head path)]
  specIExp "root"     = IClaferId "" rootIdent True (GlobalBind rootIdent)
  specIExp "noclafer" = noClaferIExp
  specIExp "children" = toNav [(id', Just $ head path)]
  specIExp i          = error $ "[BUG] ResolverName.specIExp: Unknown special id: " ++ i

toTuple :: IClafer->(String, Maybe IClafer)
toTuple c = (_uid c, Just c)

toNav' :: Span -> [(String, Maybe IClafer)] -> IExp
toNav'    pos'    tuplePath                  =
  (mkIFunExp pos' iJoin $ map (\(id', cbind) -> IClaferId "" id' (maybe False isTopLevel cbind) (createBind cbind)) tuplePath) :: IExp

createBind :: Maybe IClafer -> ClaferBinding
createBind (Just c) = GlobalBind $ _uid c
createBind _ = NoBind

adjustAncestor :: IClafer -> [(String, Maybe IClafer)] -> [(String, Maybe IClafer)] -> [(String, Maybe IClafer)]
adjustAncestor ctx cPath rPath = (thisIdent, Just ctx) : parents ++ (fromJust $ stripPrefix prefix rPath)
  where
  {-parents = replicate (length $ fromJust $ stripPrefix prefix cPath) (parentIdent, Nothing)-}
  parents = map createParent $ fromJust $ stripPrefix prefix cPath
  createParent :: (String, Maybe IClafer) -> (String, Maybe IClafer)
  createParent (_, clafer) = (parentIdent, clafer)
  prefix = fst $ unzip $ takeWhile (uncurry eqIds) $ zip cPath rPath
  eqIds a b = (fst a) == (fst b)


mkPath' :: Span -> String -> (HowResolved, String, [IClafer]) -> (IExp, [IClafer])
mkPath'    pos' modName'  (howResolved, id', path)          = case howResolved of
  -- the path is [the child, the reference clafer]: dref belongs to the reference clafer
  Reference -> (toNav' pos' (zip ["dref", id'] (map Just $ reverse path)), path)
  -- a top-level clafer after `root.` (#112)
  _ -> (IClaferId modName' id' (maybe False isTopLevel $ listToMaybe path) bind, path)
  where
  bind = case path of
    [] -> NoBind
    c:_ -> GlobalBind $ _uid c

-- -----------------------------------------------------------------------------

resolveTopLevelName :: Span -> SEnv -> String -> Resolve (HowResolved, String, [IClafer])
resolveTopLevelName pos' env id' = resolve env id'
  [resolveTopLevelOnly pos', resolveNone pos']

resolveName :: Span -> SEnv -> String -> Resolve (HowResolved, String, [IClafer])
resolveName pos' env id' = resolve env id'
  [resolveSpecial, resolveBind, resolveDescendants, resolveAncestor pos', resolveTargetChild pos', resolveTopLevel pos', resolveNone pos']


resolveImmName :: Span -> SEnv -> String -> Resolve (HowResolved, String, [IClafer])
resolveImmName pos' env id' = resolve env id'
  [resolveSpecial, resolveChildren pos', resolveReference pos', resolveNone pos']


-- when one strategy fails, we want to move to the next one
resolve :: Monad f => SEnv -> String -> [SEnv -> String -> f (Maybe b)] -> f b
resolve env id' fs = fromJust <$> (runMaybeT $ msum $ map (\x -> MaybeT $ x env id') fs)


-- reports error if clafer not found
resolveNone :: Span -> SEnv -> String -> Resolve t
resolveNone pos' env id' =
  throwError $ SemanticErr pos' $ concat
    [ "Name resolver: '"
    , id'
    , "' not found within paths:"
    , showPath $ map _uid $ resPath env
    , "in context of '"
    , show $ maybe "none" _uid (context env)
    , "'" ]


-- checks if ident is one of special identifiers
resolveSpecial :: SEnv -> String -> Resolve (Maybe (HowResolved, String, [IClafer]))
resolveSpecial env id'
  | id' == parentIdent = return $ Just (Special, id', safeTail $ resPath env)
  | isSpecial id'      = return $ Just (Special, id', resPath env)
  | isPrimitive id'    = return $ Just (TypeSpecial, id', [])
  | otherwise          = return Nothing


-- checks if ident is bound locally
resolveBind :: SEnv -> String -> Resolve (Maybe (HowResolved, String, [IClafer]))
resolveBind env id' = return $ find (\(ns, _, _) -> id' `elem` ns) (bindings env) >>=
  (\(_, path, isCap) -> Just (if isCap then CapturedBinding else Binding, id', path))


-- searches for a name in all subclafers (BFS)
resolveDescendants :: SEnv -> String -> Resolve (Maybe (HowResolved, String, [IClafer]))
resolveDescendants env id' = return $
  context env >> findFirst id' (subClafers env) >>= toMTriple Subclafers

-- searches for a name in immediate subclafers (BFS)
resolveChildren :: Span -> SEnv -> String -> Resolve (Maybe (HowResolved, String, [IClafer]))
resolveChildren pos' env id' = resolveChildren' pos' env id' allInhChildren Subclafers

-- searches for a name among the children of the target of the reference clafer
-- which is the context, e.g., machine in `services -> Service` with `Service`
-- having a child `machine`, which becomes this.dref.machine
resolveTargetChild :: Span -> SEnv -> String -> Resolve (Maybe (HowResolved, String, [IClafer]))
resolveTargetChild pos' env id' = case context env of
  Just IClafer{_reference = Just _} -> resolveChildren' pos' env id' targetChildren TargetChild
  _                                 -> return Nothing
  where
  targetChildren env' = allChildren env' \\ allInhChildren env'

-- searches for a name by dereferencing clafer
resolveReference :: Span -> SEnv -> String -> Resolve (Maybe (HowResolved, String, [IClafer]))
resolveReference pos' env id' = resolveChildren' pos' env id' allChildren Reference

resolveChildren' :: Span -> SEnv -> String -> (SEnv -> [IClafer]) -> HowResolved -> Either ClaferSErr (Maybe (HowResolved, String, [IClafer]))
resolveChildren' pos' env id' getChildrenF label =
  runMaybeT $ do
    _ <- liftMaybe $ context env
    u <- MaybeT $ findUnique pos' id' $ map (\x -> (x, [x,fromJust $ context env])) $ getChildrenF env
    liftMaybe $ toMTriple label u

liftMaybe :: Maybe a -> MaybeT (Either ClaferSErr) a
liftMaybe = MaybeT . return

resolveAncestor :: Span -> SEnv -> String -> Resolve (Maybe (HowResolved, String, [IClafer]))
resolveAncestor pos' env id' =
  runMaybeT $ do
    _ <- liftMaybe $ context env
    u <- MaybeT $ findUnique pos' id' $ ancClafers env
    liftMaybe $ toMTriple Ancestor u


-- searches for a feature starting from local root (BFS) and then continues with
-- other declarations
resolveTopLevel :: Span -> SEnv -> String -> Resolve (Maybe (HowResolved, String, [IClafer]))
resolveTopLevel pos' env id' = runMaybeT $ foldr1 mplus $ map
  (\(cs, hr) -> MaybeT (findUnique pos' id' cs) >>= (liftMaybe . toMTriple hr))
  [(aClafers env, AbsClafer), (cClafers env, TopClafer)]

-- searches for a name in all subclafers (BFS)
resolveTopLevelOnly :: Span -> SEnv -> String -> Resolve (Maybe (HowResolved, String, [IClafer]))
resolveTopLevelOnly _ env id' = return result
  where
    found = filter (\c -> _ident c == id') $ clafers env
    result = case found of
      [c]  -> Just (TopClafer, _uid c, found)
      _    -> Nothing


toNodeDeep :: SEnv -> ((IClafer, [IClafer]), [SEnv])
              -- ((curr. clafer, resolution path), remaining children to traverse)
toNodeDeep env
  | length (clafer `elemIndices` resPath env) > 1 = (result, [])  -- cut bfs recusion in case clafer repeats
  | otherwise = (result, map (\c -> env {context = Just c,
                                         resPath = c : resPath env}) $
                 allInhChildren env)
  where
  result = (clafer, resPath env)
  clafer = fromJust $ context env


-- return children and inherited children but no children of reference targets
allInhChildren :: SEnv -> [IClafer]
allInhChildren = selectChildren getSuper

-- return all children including inherited children children of reference targets
allChildren :: SEnv -> [IClafer]
allChildren = selectChildren getSuperAndReference

selectChildren :: (IClafer -> [String]) -> SEnv -> [IClafer]
selectChildren f env = getSubclafers $ concat $
                       mapHierarchy _elements f (uidClaferMap $ genv env)
                       (fromJust $ context env)

findUnique :: Span -> String -> [(IClafer, [IClafer])] -> Resolve (Maybe (String, [IClafer]))
findUnique pos' x xs =
  case filterPaths x $ nub xs of
    []     -> return Nothing
    [elem'] -> return $ Just (_uid $ fst elem', snd elem')
    xs'    -> throwError $ SemanticErr pos' $ "clafer " ++ show x ++ " " ++ errMsg
      where
      xs''   = map (map _uid.snd) xs'
      errMsg = (if isNamespaceConflict xs''
               then "cannot be defined because the name should be unique in the same namespace.\n"
               else "is not unique. ") ++
               "Available paths:\n" ++ (xs'' >>= showPath)

findFirst :: String -> [(IClafer, [IClafer])] -> Maybe (String, [IClafer])
findFirst x xs =
  case filterPaths x $ nub xs of
    []       -> Nothing
    (ele:_) -> Just $ (_uid $ fst ele, snd ele)

showPath :: [String] -> String
showPath xs = intercalate "." (reverse xs) ++ "\n"

isNamespaceConflict :: [[String]] -> Bool
isNamespaceConflict (xs:ys:_) = tail xs == tail ys
isNamespaceConflict x         = error $ "isNamespaceConflict must be given a list"
                                         ++ " of at least two elements, but was given " ++ show x

filterPaths :: String -> [(IClafer, [IClafer])] -> [(IClafer, [IClafer])]
filterPaths x = filter ((==) x._ident.fst)
