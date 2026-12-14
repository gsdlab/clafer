{-# LANGUAGE NamedFieldPuns #-}
{-
 Copyright (C) 2026 Kacper Bak, Michal Antkiewicz <http://gsd.uwaterloo.ca>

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
-- | Lowers @ILet@ bindings for the Alloy generators with evaluated-set capture and strict
--   right-hand side definedness (matching chocosolver's @AlloyLet@ and @clafer-semantics@ D1/D3).
--
--   * In temporal models ('lowerTemporalLets'), non-rigid sets are frozen into finite tuples of
--     first-order atom variables bounded by the model scopes, using a disjoint padding atom
--     (@0@ for clafers, @root@ for integers) so empty sets are represented without set quantifiers.
--   * In static models ('lowerStaticLets'), every expression evaluates in the single state, so
--     @let@ values are bound lexically (with capture-avoiding quantifier renaming) while strict
--     right-hand side definedness is still conjoined into the enclosing constraint.
--   * Declaration and anchor guards ('iGuard' / 'iNegGuard') control definedness, whereas user
--     Boolean operators (@!@, @||@, @=>@, @if/then/else@) cannot erase an undefined @let@ RHS.
module Language.Clafer.Generator.AlloyLet
  ( lowerStaticLets
  , lowerTemporalLets
  ) where

import Control.Lens.Plated (universeOn)
import Control.Monad (foldM, replicateM)
import Control.Monad.State
import Data.Data.Lens (biplate)
import qualified Data.Map as Map
import qualified Data.Set as Set
import Language.Clafer.Common
import Language.Clafer.Intermediate.Intclafer

data Binding = Binding
  { bValue :: PExp
  , bBound :: Integer
  }

data LetState = LetState
  { taken :: Set.Set String
  , counter :: Int
  }

type LetM = State LetState

-- | Lowers @ILet@ bindings for the static Alloy generator.
lowerStaticLets :: UIDIClaferMap -> IModule -> IModule
lowerStaticLets uidMap imodule =
  evalState (lowerModule (lowerConstraintStatic uidMap) imodule) (initState uidMap imodule)

-- | Lowers @ILet@ bindings for the temporal Alloy 6 generator.
lowerTemporalLets :: UIDIClaferMap -> [(UID, Integer)] -> IModule -> IModule
lowerTemporalLets uidMap scopes imodule =
  evalState (lowerModule (lowerConstraintTemporal uidMap (Map.fromList scopes)) imodule) (initState uidMap imodule)

initState :: UIDIClaferMap -> IModule -> LetState
initState uidMap imodule = LetState (Set.fromList names) 0
  where
  names = Map.keys uidMap
       ++ [ _sident e | e@IClaferId{} <- universeOn biplate imodule ]
       ++ [ n | PExp{_exp = ILet n _ _} <- universeOn biplate imodule ]
       ++ [ n | PExp{_exp = IDeclPExp _ ds _} <- universeOn biplate imodule, d <- ds, n <- _decls d ]

fresh :: LetM String
fresh = do
  st <- get
  let name = "capture_" ++ show (counter st)
  if Set.member name (taken st)
    then put st{counter = counter st + 1} >> fresh
    else do
      put st{taken = Set.insert name (taken st), counter = counter st + 1}
      return name

lowerModule :: (PExp -> LetM PExp) -> IModule -> LetM IModule
lowerModule f imodule = do
  decls' <- mapM (lowerElement f) (_mDecls imodule)
  return imodule{_mDecls = decls'}

lowerElement :: (PExp -> LetM PExp) -> IElement -> LetM IElement
lowerElement f (IEClafer c) = do
  elems' <- mapM (lowerElement f) (_elements c)
  return $ IEClafer c{_elements = elems'}
lowerElement f (IEConstraint' h p o) = do
  p' <- if hasLet p then f p else return (unguard p)
  return $ IEConstraint' h p' o
lowerElement _ e = return e

hasLet :: PExp -> Bool
hasLet PExp{_exp = e} = case e of
  ILet{}          -> True
  IFunExp _ args  -> any hasLet args
  IDeclPExp _ ds b -> any (hasLet . _body) ds || hasLet b
  _               -> False

unguard :: PExp -> PExp
unguard p@PExp{_exp = e} = case e of
  IFunExp op' args -> p{_exp = IFunExp (stripGuardOp op') (map unguard args)}
  IDeclPExp q ds b -> p{_exp = IDeclPExp q (map (\d -> d{_body = unguard (_body d)}) ds) (unguard b)}
  _                -> p

stripGuardOp :: String -> String
stripGuardOp op'
  | op' == iGuard    = iImpl
  | op' == iNegGuard = iAnd
  | otherwise        = op'

-- -----------------------------------------------------------------------------
-- Expression helpers

opP :: PExp -> Maybe IType -> String -> [PExp] -> PExp
opP at t op' args = PExp t (_pid at) (_inPos at) (IFunExp op' args)

boolP :: PExp -> String -> [PExp] -> PExp
boolP at op' [PExp{_exp = IInt a}, PExp{_exp = IInt b}]
  | op' `elem` [iEq, iNeq] =
      let res = (a == b) == (op' == iEq)
      in opP at (Just TBoolean) iEq [intP at 0, intP at (if res then 0 else 1)]
boolP at op' args = opP at (Just TBoolean) op' args

intP :: PExp -> Integer -> PExp
intP at n = PExp (Just TInteger) (_pid at) (_inPos at) (IInt n)

truthP :: PExp -> PExp
truthP at = boolP at iEq [intP at 0, intP at 0]

isTrueP :: PExp -> Bool
isTrueP PExp{_exp = IFunExp op' [a, b]} = op' == iEq && _exp a == _exp b
isTrueP _ = False

isFalseP :: PExp -> Bool
isFalseP PExp{_exp = IFunExp op' [PExp{_exp = IInt a}, PExp{_exp = IInt b}]} = op' == iEq && a /= b
isFalseP _ = False

andP :: PExp -> PExp -> PExp -> PExp
andP at a b
  | isFalseP a = a
  | isFalseP b = b
  | isTrueP a  = b
  | isTrueP b  = a
  | otherwise  = boolP at iAnd [a, b]

localP :: PExp -> Maybe IType -> String -> PExp
localP at t name = PExp t (_pid at) (_inPos at) (IClaferId "" name True (LocalBind name))

quantP :: PExp -> IQuant -> [IDecl] -> PExp -> PExp
quantP at q ds b = PExp (Just TBoolean) (_pid at) (_inPos at) (IDeclPExp q ds b)

isPrimType :: Maybe IType -> Bool
isPrimType (Just TInteger)   = True
isPrimType (Just TString)    = True
isPrimType (Just TDecimal)   = True
isPrimType (Just TDouble)    = True
isPrimType (Just TReal)      = True
isPrimType (Just (TMap _ t)) = isPrimType (Just t)
isPrimType (Just (TUnion ts)) = any (isPrimType . Just) ts
isPrimType _                 = False

isLocalRef :: ClaferBinding -> Bool
isLocalRef (LocalBind _)    = True
isLocalRef (CapturedBind _) = True
isLocalRef _                = False

-- -----------------------------------------------------------------------------
-- Static Alloy let lowering (single state; no tuple freezing needed)

lowerConstraintStatic :: UIDIClaferMap -> PExp -> LetM PExp
lowerConstraintStatic _ p = do
  d <- staticDefined p Map.empty False
  v <- staticValue p Map.empty
  return $ andP p d v

staticValue :: PExp -> Map.Map String PExp -> LetM PExp
staticValue p@PExp{_exp = e} env = case e of
  IClaferId _ sid _ b | isLocalRef b, Just bound' <- Map.lookup sid env -> return bound'
  ILet n val body' -> do
    v <- staticValue val env
    staticValue body' (Map.insert n v env)
  IFunExp op' args -> do
    args' <- mapM (`staticValue` env) args
    return p{_exp = IFunExp (stripGuardOp op') args'}
  IDeclPExp q ds body' -> do
    (ds', inner) <- renameDeclsStatic p ds env
    body'' <- staticValue body' inner
    return p{_exp = IDeclPExp q ds' body''}
  _ -> return p

renameDeclsStatic :: PExp -> [IDecl] -> Map.Map String PExp -> LetM ([IDecl], Map.Map String PExp)
renameDeclsStatic _ [] env = return ([], env)
renameDeclsStatic at (IDecl disj names dom : rest) env = do
  dom' <- staticValue dom env
  let freeInEnv = Set.fromList [ _sident c | v <- Map.elems env, c@IClaferId{} <- universeOn biplate v ]
  (names', env') <- foldM (\(acc, e') name -> do
    if Set.member name freeInEnv
      then do
        r <- fresh
        return (acc ++ [r], Map.insert name (localP at (_iType dom) r) e')
      else return (acc ++ [name], Map.delete name e')) ([], env) names
  (rest', finalEnv) <- renameDeclsStatic at rest env'
  return (IDecl disj names' dom' : rest', finalEnv)

staticDefined :: PExp -> Map.Map String PExp -> Bool -> LetM PExp
staticDefined p@PExp{_exp = e} env strict
  | not strict && not (hasLet p) = return (truthP p)
  | otherwise = case e of
      ILet n val body' -> do
        dVal <- staticDefined val env True
        v <- staticValue val env
        dBody <- staticDefined body' (Map.insert n v env) strict
        return $ andP p dVal dBody
      IDeclPExp _ ds@(_:_) body' -> staticDefinedQuant p ds body' env strict
      IDeclPExp _ [] body' -> staticDefined body' env strict
      IFunExp op' [cond, body'] | op' `elem` [iGuard, iNegGuard] -> do
        dCond <- staticDefined cond env strict
        vCond <- staticValue cond env
        dBody <- staticDefined body' env strict
        let guarded = if isTrueP dBody then dBody else boolP p iImpl [vCond, dBody]
        return $ andP p dCond guarded
      IFunExp op' args -> do
        ds <- mapM (\a -> staticDefined a env strict) args
        let demand0 = foldl (andP p) (truthP p) ds
        if strict && op' `elem` [iDiv, iRem] && length args >= 2
          then do
            d0 <- staticValue (args !! 1) env
            let divisor = case _exp d0 of
                  IInt _ -> d0
                  _      -> opP p (Just TInteger) iPlus [d0, intP p 0]
            return $ andP p demand0 (boolP p iNeq [divisor, intP p 0])
          else return demand0
      _ -> return (truthP p)

staticDefinedQuant :: PExp -> [IDecl] -> PExp -> Map.Map String PExp -> Bool -> LetM PExp
staticDefinedQuant _ [] body' env strict = staticDefined body' env strict
staticDefinedQuant p (IDecl disj names dom : rest) body' env strict = do
  dDom <- staticDefined dom env strict
  vDom <- staticValue dom env
  (names', inner) <- foldM (\(acc, e') name -> do
    r <- fresh
    return (acc ++ [r], Map.insert name (localP p (_iType dom) r) e')) ([], env) names
  dRest <- staticDefinedQuant p rest body' inner strict
  let req
        | isTrueP dRest = dRest
        | isFalseP dRest && (not disj || length names' == 1) = quantP p INo [] vDom
        | otherwise = quantP p IAll [IDecl disj names' vDom] dRest
  return $ andP p dDom req

-- -----------------------------------------------------------------------------
-- Temporal Alloy 6 let lowering (finite first-order tuple value capture)

lowerConstraintTemporal :: UIDIClaferMap -> Map.Map UID Integer -> PExp -> LetM PExp
lowerConstraintTemporal uidMap scopes p = do
  d <- defined p Map.empty False
  v <- value p Map.empty
  return $ andP p d v
  where
  value :: PExp -> Map.Map String Binding -> LetM PExp
  value q@PExp{_exp = e} env = case e of
    IClaferId _ sid _ b | isLocalRef b, Just bnd <- Map.lookup sid env -> return (bValue bnd)
    ILet n val body' ->
      if _iType q == Just TBoolean
        then bind q n val env (value body')
        else do
          resName <- fresh
          let res = localP q (_iType q) resName
              dom = localP q (_iType q) (if isPrimType (_iType q) then "Int" else "(univ - Int)")
          compBody <- bind q n val env $ \inner -> do
            vb <- value body' inner
            return $ boolP q iIn [res, vb]
          return $ opP q (_iType q) iComprehension [res, dom, compBody]
    IFunExp op' args -> do
      args' <- mapM (`value` env) args
      return q{_exp = IFunExp (stripGuardOp op') args'}
    IDeclPExp quant' ds body' -> do
      (ds', inner) <- lowerDecls q ds env
      body'' <- value body' inner
      return q{_exp = IDeclPExp quant' ds' body''}
    _ -> return q

  lowerDecls :: PExp -> [IDecl] -> Map.Map String Binding -> LetM ([IDecl], Map.Map String Binding)
  lowerDecls _ [] env = return ([], env)
  lowerDecls at (IDecl disj names dom : rest) env = do
    dom' <- value dom env
    (names', env') <- foldM (\(acc, e') name -> do
      r <- fresh
      return (acc ++ [r], Map.insert name (Binding (localP at (_iType dom) r) 1) e')) ([], env) names
    (rest', finalEnv) <- lowerDecls at rest env'
    return (IDecl disj names' dom' : rest', finalEnv)

  bind :: PExp -> String -> PExp -> Map.Map String Binding -> (Map.Map String Binding -> LetM PExp) -> LetM PExp
  bind _ name val env cont =
    freeze val env $ \captured cnt ->
      cont (Map.insert name (Binding captured cnt) env)

  freeze :: PExp -> Map.Map String Binding -> (PExp -> Integer -> LetM PExp) -> LetM PExp
  freeze source env cont = do
    evaluated <- value source env
    let cnt = bound source env
        at = source
    if rigid evaluated || cnt == 0
      then cont evaluated cnt
      else if cnt < 0
        then case _exp source of
          IFunExp op' args | op' `elem` [iUnion, iDifference, iIntersection, iIfThenElse] ->
            freezeArgs source op' args env [] cont
          _ -> error "AlloyLet: cannot bound the value captured by let"
        else if _iType evaluated == Just TBoolean
          then do
            name <- fresh
            let frozenRhs = opP evaluated (_iType evaluated) iValue [evaluated]
                flag = boolP at iEq [localP at (Just TInteger) name, intP at 1]
                match = boolP at iIff [flag, frozenRhs]
                dom = opP at (Just TInteger) iUnion [intP at 0, intP at 1]
            res <- cont flag 1
            return $ if isTrueP res
              then res
              else quantP at ISome [IDecl False [name] dom] (andP at match res)
          else do
            let frozenRhs = opP evaluated (_iType evaluated) iValue [evaluated]
                prim = isPrimType (_iType evaluated)
                padding = if prim then localP at (Just (TClafer [rootIdent])) rootIdent else intP at 0
                dom = opP at (_iType evaluated) iUnion [frozenRhs, padding]
            names <- replicateM (fromIntegral cnt) fresh
            let members = foldl1 (\a b -> opP at (_iType evaluated) iUnion [a, b])
                            (map (localP at (_iType evaluated)) names)
                captured0 = opP at (_iType evaluated) iDifference [members, padding]
                captured = if prim
                  then opP at (_iType evaluated) iIntersection [captured0, localP at (_iType evaluated) "Int"]
                  else captured0
            res <- cont captured cnt
            return $ if isTrueP res
              then res
              else quantP at ISome [IDecl False names dom] (andP at (boolP at iEq [captured, frozenRhs]) res)

  freezeArgs :: PExp -> String -> [PExp] -> Map.Map String Binding -> [PExp]
             -> (PExp -> Integer -> LetM PExp) -> LetM PExp
  freezeArgs source op' [] _ acc cont =
    cont source{_exp = IFunExp op' (reverse acc)} (-1)
  freezeArgs source op' (arg : rest) env acc cont =
    freeze arg env $ \captured _ ->
      freezeArgs source op' rest env (captured : acc) cont

  defined :: PExp -> Map.Map String Binding -> Bool -> LetM PExp
  defined q@PExp{_exp = e} env strict
    | not strict && not (hasLet q) = return (truthP q)
    | otherwise = case e of
        ILet n val body' -> do
          dVal <- defined val env True
          dBody <- bind q n val env (\inner -> defined body' inner strict)
          return $ andP q dVal dBody
        IDeclPExp _ ds@(_:_) body' -> definedQuant q ds body' env strict
        IDeclPExp _ [] body' -> defined body' env strict
        IFunExp op' [cond, body'] | op' `elem` [iGuard, iNegGuard] -> do
          dCond <- defined cond env strict
          vCond <- value cond env
          dBody <- defined body' env strict
          let guarded = if isTrueP dBody then dBody else boolP q iImpl [vCond, dBody]
          return $ andP q dCond guarded
        IFunExp op' args -> do
          ds <- mapM (\a -> defined a env strict) args
          let demand0 = foldl (andP q) (truthP q) ds
          if op' `elem` [iInitially, iFinally, iX]
            then return $ if isTrueP demand0 then demand0 else boolP q op' [demand0]
            else if op' == iPrevious
              then return $ if isTrueP demand0 then demand0 else boolP q iWeakPrevious [demand0]
              else if op' `elem` [iF, iG, iU, iW]
                then return $ if isTrueP demand0 then demand0 else boolP q iG [demand0]
                else if op' `elem` [iOnce, iHistorically, iSince, iTriggered]
                  then return $ if isTrueP demand0 then demand0 else boolP q iHistorically [demand0]
                  else if strict && op' `elem` [iDiv, iRem] && length args >= 2
                    then do
                      d0 <- value (args !! 1) env
                      let divisor = case _exp d0 of
                            IInt _ -> d0
                            _      -> opP q (Just TInteger) iPlus [d0, intP q 0]
                      return $ andP q demand0 (boolP q iNeq [divisor, intP q 0])
                    else return demand0
        _ -> return (truthP q)

  definedQuant :: PExp -> [IDecl] -> PExp -> Map.Map String Binding -> Bool -> LetM PExp
  definedQuant _ [] body' env strict = defined body' env strict
  definedQuant q (IDecl disj names dom : rest) body' env strict = do
    dDom <- defined dom env strict
    vDom <- value dom env
    (names', inner) <- foldM (\(acc, e') name -> do
      r <- fresh
      return (acc ++ [r], Map.insert name (Binding (localP q (_iType dom) r) 1) e')) ([], env) names
    dRest <- definedQuant q rest body' inner strict
    let req
          | isTrueP dRest = dRest
          | isFalseP dRest && (not disj || length names' == 1) = quantP q INo [] vDom
          | otherwise = quantP q IAll [IDecl disj names' vDom] dRest
    return $ andP q dDom req

  rigid :: PExp -> Bool
  rigid PExp{_exp = e} = case e of
    IInt _ -> True
    IClaferId _ sid _ b ->
      isLocalRef b || sid `elem` [rootIdent, "Int", "int", "integer", "string", noClaferIdent]
    IFunExp op' args ->
      op' `notElem` (iJoin : iInitially : iFinally : iWeakPrevious : ltlOps)
        && all rigid args
    _ -> False

  bound :: PExp -> Map.Map String Binding -> Integer
  bound PExp{_iType = t, _exp = e} env
    | t == Just TBoolean = 1
    | otherwise = case e of
        IInt _ -> 1
        IClaferId _ sid _ b
          | isLocalRef b, Just bnd <- Map.lookup sid env -> bBound bnd
          | sid == noClaferIdent -> 0
          | isLocalRef b || sid `elem` [thisIdent, rootIdent] -> 1
          | sid `elem` ["Int", "int", "integer", "string"] -> -1
          | otherwise -> extentBound Set.empty sid
        ILet n val body' ->
          bound body' (Map.insert n (Binding val (bound val env)) env)
        IFunExp op' args -> case (op', args) of
          (o, [a, b]) | o == iUnion        -> unionBound (bound a env) (bound b env)
          (o, [a, b]) | o == iIntersection -> intersectionBound (bound a env) (bound b env)
          (o, [a, _]) | o == iDifference   -> bound a env
          (o, [a])    | o `elem` [iMinimum, iMaximum] -> bound a env
          (o, [_, a, b]) | o == iIfThenElse -> unionBound (bound a env) (bound b env)
          (o, [a, b]) | o == iJoin -> case _exp b of
            IClaferId _ sid _ _ | sid `elem` [drefIdent, parentIdent] -> bound a env
            _ -> bound b env
          _ -> 1
        _ -> 1

  extentBound :: Set.Set UID -> UID -> Integer
  extentBound visited uid'
    | Set.member uid' visited = 0
    | otherwise = case findIClafer uidMap uid' of
        Just c | _isAbstract c ->
          let subs = [ _uid sub | sub <- Map.elems uidMap, getSuper sub == [uid'] ]
              subSum = foldl unionBound 0 (map (extentBound (Set.insert uid' visited)) subs)
          in max subSum (Map.findWithDefault 0 uid' scopes)
        _ -> Map.findWithDefault 1 uid' scopes

  unionBound :: Integer -> Integer -> Integer
  unionBound a b
    | a < 0 || b < 0 = -1
    | otherwise      = a + b

  intersectionBound :: Integer -> Integer -> Integer
  intersectionBound a b
    | a < 0     = b
    | b < 0     = a
    | otherwise = min a b
