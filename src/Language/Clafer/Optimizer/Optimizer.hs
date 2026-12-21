{-# LANGUAGE FlexibleContexts #-}
{-
 Copyright (C) 2012 Kacper Bak, Jimmy Liang <http://gsd.uwaterloo.ca>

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
module Language.Clafer.Optimizer.Optimizer where

import Data.Maybe
import Data.List
import Control.Applicative
import Control.Lens hiding (elements, children, un)
import Control.Monad
import Control.Monad.State
import Data.Data.Lens (biplate)
import qualified Data.Map as Map
import Prelude

import Language.Clafer.Common
import Language.Clafer.ClaferArgs
import Language.Clafer.Front.AbsClafer (Span(..))
import Language.Clafer.Intermediate.Intclafer
import Language.ClaferT (ClaferErr, CErr(..))

-- | Compute the global cardinalities, and flatten the inheritance with @--flatten-inheritance@.
-- The module keeps every clafer, with its multiplicity as written: removing the abstract clafers
-- that nothing needs ('removeUnusedAbstracts') and giving those that nothing extends no instances
-- ('zeroUnusedAbstracts') are optimizations for solving, which the backends choose.
optimizeModule :: ClaferArgs -> (IModule, GEnv) -> IModule
optimizeModule args (imodule, genv) =
  imodule{_mDecls = em $ map (optimizeElement (1, 1)) $
                   markTopModule $ _mDecls imodule}
  where
  em = if flatten_inheritance args then flip (curry expModule) genv else id

optimizeElement :: Interval -> IElement -> IElement
optimizeElement interval' x = case x of
  IEClafer c  -> IEClafer $ optimizeClafer interval' c
  IEConstraint _ _  -> x
  IEGoal _ _ -> x
  IEInitializer{} -> x

optimizeClafer :: Interval -> IClafer -> IClafer
optimizeClafer interval' c = c {_glCard = glCard',
  _elements = map (optimizeElement glCard') $ _elements c}
  where
  glCard' = multInt (fromJust $ _card c) interval'


multInt :: Interval -> Interval -> Interval
multInt (m, n) (m', n') = (m * m', multExInt n n')

multExInt :: Integer -> Integer -> Integer
multExInt 0 _ = 0
multExInt _  0 = 0
multExInt m n = if m == -1 || n == -1 then -1 else m * n

-- -----------------------------------------------------------------------------

-- | The module without the abstract clafers that nothing needs ('remUnusedAbs'), for a backend:
-- they have no instances, so the meaning is the same, and the solver has less to encode. The
-- explicit models keep them, since they print the model as written.
removeUnusedAbstracts :: IModule -> IModule
removeUnusedAbstracts imodule = imodule{_mDecls = remUnusedAbs $ _mDecls imodule}

-- | The module in which the top-level abstract clafers that no concrete clafer extends have no
-- instances (@0..0@), for a backend that needs it: in Alloy, an abstract signature that nothing
-- extends has atoms of its own.
zeroUnusedAbstracts :: IModule -> IModule
zeroUnusedAbstracts imodule = imodule{_mDecls = makeZeroUnusedAbs $ _mDecls imodule}

-- | Abstract clafers which no concrete clafer extends get no instances.
makeZeroUnusedAbs :: [IElement] -> [IElement]
makeZeroUnusedAbs decls' = map (\x -> if (x `elem` unusedAbs) then IEClafer (getIClafer x){_card = Just (0, 0)} else x) decls'
  where
  unusedAbs = map IEClafer $ findUnusedAbs clafers $ map _uid $
              filter (not._isAbstract) clafers
  clafers   = toClafers decls'
  getIClafer (IEClafer c) = c
  getIClafer _ = error "Function makeZeroUnusedAbs from Optimizer expected paramter of type IClafer got a differnt IElement" --This should never happen

-- | Removes the abstract clafers which no concrete clafer extends, unless a
-- reference or a constraint names them, or they have a lower bound: those are kept.
remUnusedAbs :: [IElement] -> [IElement]
remUnusedAbs decls' = decls' \\ unneededAbs
  where
  unneededAbs = map IEClafer $ findUnneededAbs clafers $ neededRoots decls'
  clafers     = toClafers decls'

-- | The clafers needed to begin with: the concrete clafers, the clafers named in constraints,
-- and the abstract clafers with a lower bound, which a model without their instances violates
-- (#129).
neededRoots :: [IElement] -> [String]
neededRoots decls' =
  map _uid (filter (not . _isAbstract) $ toClafers decls')
  ++ [ sid | pexp <- constraints decls', IClaferId{_sident = sid} <- universeOn biplate pexp ]
  ++ [ _uid c | c <- toClafers decls', _isAbstract c, maybe False ((> 0) . fst) (_card c) ]
  where
  constraints = concatMap constraint
  constraint (IEConstraint _ pexp) = [pexp]
  constraint (IEClafer c)          = constraints $ _elements c
  constraint _                     = []

-- | Like 'findUnusedAbs', but a clafer also needs the targets of its reference
-- and those of its subclafers.
findUnneededAbs :: [IClafer] -> [String] -> [IClafer]
findUnneededAbs maybeNeeded [] = maybeNeeded
findUnneededAbs [] _ = []
findUnneededAbs maybeNeeded needed = findUnneededAbs maybeNeeded' $ nub $ needed' >>= getNeeded
  where
  (needed', maybeNeeded') = partition (\c -> _uid c `elem` needed) maybeNeeded
  getNeeded c = getSuper c ++ getReference c ++ ((getSubclafers $ _elements c) >>= getNeeded)


findUnusedAbs :: [IClafer] -> [String] -> [IClafer]
findUnusedAbs maybeUsed [] = maybeUsed
findUnusedAbs [] _   = []
findUnusedAbs maybeUsed used = findUnusedAbs maybeUsed' $ getUniqExtended used'
  where
  (used', maybeUsed') = partition (\c -> _uid c `elem` used) maybeUsed

getUniqExtended :: [IClafer] -> [String]
getUniqExtended used = nub $ used >>= getExtended


getExtended :: IClafer -> [String]
getExtended c =
  sName ++ ((getSubclafers $ _elements c) >>= getExtended)
  where
  sName = getSuper c

-- -----------------------------------------------------------------------------
-- inheritance  expansions

expModule :: ([IElement], GEnv) -> [IElement]
expModule (decls', genv) = evalState (mapM expElement decls') genv

expClafer :: MonadState GEnv m => IClafer -> m IClafer
expClafer claf = do
  -- Inheritance resolution has already selected the supers that must remain.
  -- They name types, not sets of instances: expanding them can replace an abstract
  -- super with a concrete clafer or a union, which is invalid inheritance (-i -k).
  elements' <- mapM expElement $ _elements claf
  return $ claf {_elements = elements'}

expElement :: MonadState GEnv m => IElement -> m IElement
expElement x = case x of
  IEClafer claf  -> IEClafer `liftM` expClafer claf
  IEConstraint isHard' constraint  -> IEConstraint isHard' `liftM` expPExp constraint
  IEGoal isMaximize' goal -> IEGoal isMaximize' `liftM` expPExp goal
  IEInitializer k s clk pexp -> IEInitializer k s clk `liftM` expPExp pexp

expPExp :: MonadState GEnv m => PExp -> m PExp
expPExp (PExp t pid' pos' exp') = PExp t pid' pos' `liftM` expIExp pos' exp'

expIExp :: MonadState GEnv m => Span -> IExp -> m IExp
expIExp pos' x = case x of
  IDeclPExp quant' decls' pexp -> do
    decls'' <- mapM expDecl decls'
    pexp' <- expPExp pexp
    return $ IDeclPExp quant' decls'' pexp'
  ILet n val body' -> ILet n <$> expPExp val <*> expPExp body'
  IFunExp op' exps' -> if op' == iJoin
                     then expNav pos' x else IFunExp op' `liftM` mapM expPExp exps'
  IClaferId _ _ _ _ -> expNav pos' x
  _ -> return x

expDecl :: MonadState GEnv m => IDecl -> m IDecl
expDecl x = case x of
  IDecl disj locids pexp -> IDecl disj locids `liftM` expPExp pexp

expNav :: MonadState GEnv m => Span -> IExp -> m IExp
expNav pos' x = do
  xs <- split' x return
  xs' <- mapM (expNav' pos' "") xs
  return $ mkIFunExp pos' iUnion $ map fst xs'

expNav' :: MonadState GEnv m => Span -> String -> IExp -> m (IExp, String)
expNav' pos' context (IFunExp _ (p0:p:_)) = do
  (exp0', context') <- expNav' pos' context  $ _exp p0
  (exp', context'') <- expNav' pos' context' $ _exp p
  return (IFunExp iJoin [ p0 {_exp = exp0'}
                        , p  {_exp = exp'}], context'')
expNav' pos' context x@(IClaferId modName' id' isTop' bind' ) = do
  st <- gets stable
  if Map.member id' st
    then do
      let impls  = (Map.!) st id'
      let (impls', context') = maybe (impls, "")
           (\y -> ([[head y]], head y)) $
           find (\z -> context == (head.tail) z) impls
      return (mkIFunExp pos' iUnion $ map ((\u -> IClaferId modName' u isTop' bind') . head) impls', context')
    else do
      return (x, id')
expNav' pos' _ _ = error $ "Function expNav' from Optimizer expects an argument of type ClaferId or IFunExp but was given another IExp, " ++ show pos'

split' :: MonadState GEnv m => IExp -> (IExp -> m IExp) -> m [IExp]
split'(IFunExp _ (p:pexp:_)) f =
    split' (_exp p) (\s -> f $ IFunExp iJoin
      [p {_exp = s}, pexp])
split' (IClaferId modName' id' isTop' bind') f = do
    st <- gets stable
    mapM (f . (\y -> IClaferId modName' y isTop' bind')) $ maybe [id'] (map head) $ Map.lookup id' st
split' _ _ = error "Function split' from Optimizer expects an argument of type ClaferId or IFunExp but was given another IExp"

-- -----------------------------------------------------------------------------
-- checking if the names of all clafers can be their UIDs

-- | Whether the name of every clafer can be its UID, so that `-f` can skip renaming.
allUnique :: IModule -> Bool
allUnique = null . nonUidNames

-- | The clafers whose names cannot be their UIDs: a name of several clafers, or a name with an
-- | apostrophe, which a UID cannot contain (see Language.Clafer.Intermediate.UIDs).
nonUidNames :: IModule -> [ IClafer ]
nonUidNames iModule = filter (\c -> '\'' `elem` _ident c || Map.findWithDefault 0 (_ident c) counts > (1 :: Int)) allClafers
  where
    allClafers :: [ IClafer ]
    allClafers = universeOn biplate iModule
    counts = Map.fromListWith (+) [ (_ident c, 1) | c <- allClafers ]

checkConstraintElement :: [String] -> IElement -> Bool
checkConstraintElement idents x = case x of
  IEClafer claf -> all (checkConstraintElement idents) $ _elements claf
  IEConstraint _ pexp -> checkConstraintPExp idents pexp
  IEGoal _ _ ->  True
  IEInitializer _ _ _ pexp -> checkConstraintPExp idents pexp

checkConstraintPExp :: [String] -> PExp -> Bool
checkConstraintPExp idents pexp = checkConstraintIExp idents $ _exp pexp

checkConstraintIExp :: [String] -> IExp -> Bool
checkConstraintIExp idents x = case x of
   IDeclPExp _ oDecls' pexp ->
     checkConstraintPExp ((oDecls' >>= (checkConstraintIDecl idents)) ++ idents) pexp
   ILet n val body' ->
     checkConstraintPExp idents val && checkConstraintPExp (n : idents) body'
   IClaferId _ ident' _ _
     | ident' `elem` (specialNames ++ (rootIdent : idents)) -> True
     | otherwise -> error $ "optimizer: " ++ ident' ++ " not found"
   _ -> True

checkConstraintIDecl :: [String] -> IDecl -> [String]
checkConstraintIDecl idents (IDecl _ decls' pexp)
  | checkConstraintPExp idents pexp = decls'
  | otherwise                       = []

-- -----------------------------------------------------------------------------
findDupModule :: ClaferArgs -> IModule -> Either ClaferErr IModule
findDupModule args iModule = if check_duplicates args && (not $ null dups)
  then Left $ ClaferErr $ "--check-duplicates: Duplicate clafer names: " ++ (intercalate ", " dups)
  else Right iModule
  where
    allClafers :: [ IClafer ]
    allClafers = universeOn biplate iModule
    dups = findDuplicates allClafers

    findDuplicates :: [IClafer] -> [String]
    findDuplicates clafers =
      map head $ filter (\xs -> 1 < length xs) $ group $ sort $ map _ident clafers

-- -----------------------------------------------------------------------------
-- marks top clafers

markTopModule :: [IElement] -> [IElement]
markTopModule decls' = map (markTopElement (
      specialNames ++ primitiveTypes ++
      (map _uid $ toClafers decls'))) decls'


markTopClafer :: [String] -> IClafer -> IClafer
markTopClafer clafers c =
  c {_super = markTopPExp clafers <$> _super c,
     _elements = map (markTopElement clafers) $ _elements c}


markTopElement :: [String] -> IElement -> IElement
markTopElement clafers x = case x of
  IEClafer c  -> IEClafer $ markTopClafer clafers c
  IEConstraint isHard' pexp  -> IEConstraint isHard' $ markTopPExp clafers pexp
  IEGoal isMaximize' pexp -> IEGoal isMaximize' $ markTopPExp clafers pexp
  IEInitializer k s clk pexp -> IEInitializer k s clk $ markTopPExp clafers pexp

markTopPExp :: [String] -> PExp -> PExp
markTopPExp clafers pexp =
  pexp {_exp = markTopIExp clafers $ _exp pexp}


markTopIExp :: [String] -> IExp -> IExp
markTopIExp clafers x = case x of
  IDeclPExp quant' decl pexp -> IDeclPExp quant' (map (markTopDecl clafers) decl)
                                (markTopPExp ((decl >>= _decls) ++ clafers) pexp)
  ILet n val body' -> ILet n (markTopPExp clafers val) (markTopPExp (n : clafers) body')
  IFunExp op' exps' -> IFunExp op' $ map (markTopPExp clafers) exps'
  IClaferId modName' sident' _ bind'->
    IClaferId modName' sident' (sident' `elem` clafers) bind'
  _ -> x


markTopDecl :: [String] -> IDecl -> IDecl
markTopDecl clafers x = case x of
  IDecl disj locids pexp -> IDecl disj locids $ markTopPExp clafers pexp
