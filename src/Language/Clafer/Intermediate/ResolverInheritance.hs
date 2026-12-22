{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE NamedFieldPuns #-}
{-
 Copyright (C) 2012-2017 Kacper Bak, Michal Antkiewicz <http://gsd.uwaterloo.ca>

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
module Language.Clafer.Intermediate.ResolverInheritance where

import           Control.Applicative
import           Control.Lens  ((^.), (&), (%%~), (.~))
import           Control.Monad
import           Control.Monad.Except
import           Control.Monad.State
import           Data.Maybe
import           Data.Graph
import           Data.Tree
import           Data.List
import qualified Data.Map as Map
import           Prelude

import           Language.ClaferT
import           Language.Clafer.Common
import           Language.Clafer.Front.AbsClafer
import           Language.Clafer.Intermediate.Intclafer
import           Language.Clafer.Intermediate.ResolverName

-- | Resolve Non-overlapping inheritance
resolveNModule :: (IModule, GEnv) -> Resolve (IModule, GEnv)
resolveNModule (imodule, genv') =
  do
    let
      unresolvedDecls = _mDecls imodule
      allClafers = bfsClafers $ toClafers unresolvedDecls
      abstractClafers = filter _isAbstract allClafers
      ancestors' = ancestorsIn allClafers
    resolvedDecls <- mapM (resolveNElement allClafers ancestors' abstractClafers Nothing) unresolvedDecls
    let
      relocatedDecls = relocateTopLevelAbstractToParents resolvedDecls    -- F> Top-level abstract clafer extending a nested abstract clafer <https://github.com/gsdlab/clafer/issues/67> <F
      uidClaferMap' = createUidIClaferMap imodule{_mDecls = relocatedDecls}
    resolvedHierarchyDecls <- mapM (resolveHierarchy uidClaferMap') relocatedDecls
    let
        resolvedHierarchiesIModule = imodule{_mDecls = resolvedHierarchyDecls}
    return
      ( resolvedHierarchiesIModule
      , genv'{ sClafers = bfs toNodeShallow $ toClafers resolvedHierarchyDecls
             , uidClaferMap = createUidIClaferMap resolvedHierarchiesIModule}
      )

-- | The clafer and its ancestors, nearest first, among the given clafers.
ancestorsIn :: [IClafer] -> IClafer -> [IClafer]
ancestorsIn clafers = go []
  where
    byUID = Map.fromList [ (_uid c, c) | c <- clafers ]
    go visited c = c : case Map.lookup (_parentUID c) byUID of
      Just p | _uid p `notElem` visited -> go (_uid c : visited) p
      _                                 -> []

-- | Resolves the super of the clafer, given its parent (with the resolved super).
resolveNClafer :: [IClafer] -> (IClafer -> [IClafer]) -> [IClafer] -> Maybe IClafer -> IClafer -> Resolve IClafer
resolveNClafer allClafers ancestors' abstractClafers parent clafer =
  do
    -- a clafer cannot extend itself <https://github.com/gsdlab/clafer/issues/86>
    let abstractClafers' = filter ((/= _uid clafer) . _uid) abstractClafers
    -- unless it redefines another clafer with its name <https://github.com/gsdlab/clafer/issues/77>
    case _super clafer of
      Just (PExp _ _ _ (IClaferId _ id' _ _))
        | _isAbstract clafer && id' == _ident clafer && id' `notElem` map _ident abstractClafers'
        -> throwError $ SemanticErr (_cinPos clafer) $ "ResolverInheritance: clafer " ++ _uid clafer ++ " inherits from itself"
      _ -> return ()
    (super', superIClafer')    <- resolveNSuper allClafers ancestors' abstractClafers' parent clafer $ _super clafer
    -- F> Top-level abstract clafer extending a nested abstract clafer <https://github.com/gsdlab/clafer/issues/67> F>
    let
      parentUID' =
        case superIClafer' of
          (Just superIClafer'') ->
            if _isAbstract clafer && isTopLevel clafer && not (isTopLevel superIClafer'')
            then _parentUID superIClafer''   -- make clafer a sibling of the superIClafer'
            else _parentUID clafer
          Nothing               -> _parentUID clafer
    -- <F Top-level abstract clafer extending a nested abstract clafer <https://github.com/gsdlab/clafer/issues/67> <F
    elements' <- mapM (resolveNElement allClafers ancestors' abstractClafers (Just clafer{_super = super'})) $ _elements clafer
    return $ clafer
      { _super = super'
      , _parentUID = parentUID'
      , _modifiers = (_modifiers clafer)
          { _initial = _isInitial clafer || maybe False _isInitial superIClafer'  -- the clafer is declared as initial or inherits it
          , _final = _isFinal clafer || maybe False _isFinal superIClafer'        -- the clafer is declared as final or inherits it
          }
      , _elements = elements'
      }

resolveNSuper :: [IClafer] -> (IClafer -> [IClafer]) -> [IClafer] -> Maybe IClafer -> IClafer -> Maybe PExp -> Resolve (Maybe PExp, Maybe IClafer)
resolveNSuper _ _ _ _ _ Nothing = return (Nothing, Nothing)
resolveNSuper _ ancestors' abstractClafers parent _ (Just (PExp _ pid' pos' (IClaferId _ id' _ _))) =
    if isPrimitive id'
      then throwError $ SemanticErr pos' $ "Primitive types are not allowed as super types: " ++ id'
      else do
        r <- case inheritedSuper of
          Just c  -> return $ Just (_uid c, [c])
          Nothing -> resolveN pos' ancestors' abstractClafers id'
        (id'', superClafer') <- case r of
          Just (u, c : _) -> return (u, c)
          _ -> throwError $ SemanticErr pos' ("No superclafer found: " ++ id')
        return (Just $ PExp (Just $ TClafer [id'']) pid' pos' (IClaferId "" id'' (isTopLevel superClafer') (GlobalBind id''))
                 , Just superClafer')
  where
    -- The nearest abstract clafer with the name among the children of the parent and the
    -- children which the parent inherits, even if other abstract clafers have the name: a
    -- sibling, e.g., `h : Head` next to `abstract Head : Head`, or, for a redefinition, e.g.,
    -- `fa : fa -> T`, the inherited clafer (the clafer itself is not in abstractClafers).
    inheritedSuper = listToMaybe
      [ c | s <- maybe [] (\p -> p : superChain abstractClafers p) parent
          , IEClafer c <- _elements s
          , _isAbstract c
          , _ident c == id'
          , c `elem` abstractClafers ]
-- A path, e.g., `h : Person.Head`, names an abstract clafer by the path to it: the first
-- name is a clafer, and each next name is a child of the previous clafer, its own or,
-- if it has none with the name, an inherited one. So `Ella.Head` is the `Head` that Ella
-- redefines, e.g., with `Head : Head`, or else the `Head` of its super Person.
resolveNSuper allClafers ancestors' abstractClafers _ clafer (Just (PExp _ pid' pos' exp'@(IFunExp "." _))) =
    case pathNames exp' of
      Nothing -> throwError $ SemanticErr pos'
        "A super must be the name of an abstract clafer or a path to it, e.g., Person.Head"
      Just [] -> throwError $ SemanticErr pos' "BUG: an empty path as a super"
      Just names@(first : rest) -> do
        let path' = intercalate "." names
        start <- firstClafer path' first
        superClafer' <- foldM (child path') start rest
        when (_uid superClafer' == _uid clafer) $ throwError $ SemanticErr pos' $
          "ResolverInheritance: clafer " ++ _uid clafer ++ " inherits from itself"
        unless (_isAbstract superClafer') $ throwError $ SemanticErr pos' $
          "No superclafer found: " ++ path' ++ " is not abstract, and only abstract clafers can be supers"
        let id'' = _uid superClafer'
        return ( Just $ PExp (Just $ TClafer [id'']) pid' pos' (IClaferId "" id'' (isTopLevel superClafer') (GlobalBind id''))
               , Just superClafer')
  where
    pathNames :: IExp -> Maybe [String]
    pathNames IClaferId{_sident = s} = Just [s]
    pathNames (IFunExp "." [l, r]) = (++) <$> pathNames (_exp l) <*> pathNames (_exp r)
    pathNames _ = Nothing
    -- the first name of the path: the nearest enclosing clafer with the name, e.g., Ella
    -- in `h : Ella.Head` under Ella, or else the only clafer with the name, preferring a
    -- top-level one
    firstClafer path' n = case filter ((== n) . _ident) (drop 1 $ ancestors' clafer) of
      (c : _) -> return c
      [] -> case filter ((== n) . _ident) allClafers of
        [] -> throwError $ SemanticErr pos' $ "No superclafer found: no clafer " ++ n ++ " for " ++ path'
        [c] -> return c
        cs -> case filter isTopLevel cs of
          [c] -> return c
          _ -> throwError $ SemanticErr pos' $ "No superclafer found: the clafer " ++ n ++ " in " ++ path'
                 ++ " is not unique. Available paths:\n" ++ concatMap (pathOf . ancestors') cs
    pathOf cs = intercalate "." (reverse $ map _ident cs) ++ "\n"
    -- the child with the name, the clafer's own or else the nearest inherited one
    child path' c n = case [ e | s <- c : superChain abstractClafers c, IEClafer e <- _elements s, _ident e == n ] of
      (e : _) -> return e
      [] -> throwError $ SemanticErr pos' $ "No superclafer found: " ++ _ident c
              ++ " has no child " ++ n ++ ", neither its own nor an inherited one, for " ++ path'
resolveNSuper _ _ _ _ _ (Just p) = throwError $ SemanticErr (_inPos p)
  "A super must be the name of an abstract clafer or a path to it, e.g., Person.Head"

-- | The abstract supers of the clafer, nearest first. A super is found by its
-- uid when resolved, or by its name when it is unique.
superChain :: [IClafer] -> IClafer -> [IClafer]
superChain abstractClafers = go []
  where
    go visited c = case getSuper c of
      [s] | Just sup <- find ((== s) . _uid) abstractClafers <|> unique s
          , _uid sup `notElem` visited
          -> sup : go (_uid sup : visited) sup
      _   -> []
    unique s = case filter ((== s) . _ident) abstractClafers of
      [sup] -> Just sup
      _     -> Nothing


resolveNElement :: [IClafer] -> (IClafer -> [IClafer]) -> [IClafer] -> Maybe IClafer -> IElement -> Resolve IElement
resolveNElement allClafers ancestors' abstractClafers parent x = case x of
  IEClafer clafer  -> IEClafer <$> resolveNClafer allClafers ancestors' abstractClafers parent clafer
  IEConstraint _ _  -> return x
  IEGoal _ _ -> return x
  IEInitializer{} -> return x

-- | The abstract clafer with the name. An ambiguous name is an error which shows the
--   paths of the candidates, e.g., @A.A__T@ and @B.B__T@, and two candidates in the same
--   namespace are a duplicate definition.
resolveN :: Span -> (IClafer -> [IClafer]) -> [IClafer] -> String -> Resolve (Maybe (String, [IClafer]))
resolveN pos' ancestors' abstractClafers id' =
  fmap (fmap $ fmap $ take 1) $ findUnique pos' id' $ map (\x -> (x, ancestors' x)) abstractClafers


resolveHierarchy :: UIDIClaferMap -> IElement           -> Resolve IElement
resolveHierarchy    uidClaferMap'    (IEClafer iClafer') = IEClafer <$> (super.traverse.iType.traverse %%~ addHierarchy $ iClafer')
  where
    addHierarchy :: IType      -> Resolve IType
    addHierarchy    (TClafer _) = TClafer <$> checkForLoop (tail $ mapHierarchy _uid getSuper uidClaferMap' iClafer')
    addHierarchy    x           = return x
    checkForLoop :: [String] -> Resolve [String]
    checkForLoop    supers    = case find (_uid iClafer' ==) supers of
                                  Nothing -> return supers
                                  Just _ -> throwError $ SemanticErr (_cinPos iClafer') $ "ResolverInheritance: clafer " ++ _uid iClafer' ++ " inherits from itself"
resolveHierarchy    _                x                   = return x


-- | Resolve overlapping inheritance
resolveOModule :: (IModule, GEnv) -> Resolve (IModule, GEnv)
resolveOModule (imodule, genv') =
  do
    let decls' = _mDecls imodule
    decls'' <- mapM (resolveOElement (defSEnv genv' decls')) decls'
    let imodule' = imodule{_mDecls = decls''}
    return ( imodule'
           , genv'{sClafers = bfs toNodeShallow $ toClafers decls'', uidClaferMap = createUidIClaferMap imodule'})


resolveOClafer :: SEnv -> IClafer -> Resolve IClafer
resolveOClafer env clafer =
  do
    reference' <- resolveOReference env {context = Just clafer} $ _reference clafer
    elements' <- mapM (resolveOElement env {context = Just clafer}) $ _elements clafer
    return $ clafer {_reference = reference', _elements = elements'}


resolveOReference :: SEnv -> Maybe IReference -> Resolve (Maybe IReference)
resolveOReference _   Nothing                      = return Nothing
resolveOReference env (Just (IReference is' mods exp')) = Just <$> IReference is' mods <$> resolvePExp env exp'


resolveOElement :: SEnv -> IElement -> Resolve IElement
resolveOElement env x = case x of
  IEClafer clafer  -> IEClafer <$> resolveOClafer env clafer
  IEConstraint _ _ -> return x
  IEGoal _ _ -> return x
  IEInitializer{} -> return x


-- | Resolve inherited and default cardinalities
analyzeModule :: (IModule, GEnv) -> IModule
analyzeModule (imodule, genv') =
  imodule{_mDecls = map (analyzeElement (defSEnv genv' decls')) decls'}
  where
  decls' = _mDecls imodule


analyzeClafer :: SEnv -> IClafer -> IClafer
analyzeClafer env clafer =
  clafer' {_elements = map (analyzeElement env {context = Just clafer'}) $
           _elements clafer'}
  where
  clafer' = clafer {_gcard = analyzeGCard env clafer,
                    _card  = analyzeCard  env clafer}


-- only for non-overlapping
analyzeGCard :: SEnv -> IClafer -> Maybe IGCard
analyzeGCard env clafer = gcard' `mplus` (Just $ IGCard False (0, -1))
  where
  gcard'
    | isNothing $ _super clafer = _gcard clafer
    | otherwise                 = listToMaybe $ mapMaybe _gcard $ findHierarchy getSuper (uidClaferMap $ genv env) clafer


analyzeCard :: SEnv -> IClafer -> Maybe Interval
analyzeCard env clafer = _card clafer `mplus` Just card'
  where
  card'
    | _isAbstract clafer = (0, -1)
    -- mandatory under the default group; optional under a keyword group (opt included) or a numeric one
    | (isJust $ context env) && pGcard == IGCard False (0, -1)
      || (isTopLevel clafer) = (1, 1)
    | otherwise = (0, 1)
  pGcard = fromJust $ _gcard $ fromJust $ context env

analyzeElement :: SEnv -> IElement -> IElement
analyzeElement env x = case x of
  IEClafer clafer  -> IEClafer $ analyzeClafer env clafer
  IEConstraint _ _ -> x
  IEGoal _ _ -> x
  IEInitializer{} -> x

-- | Expand inheritance
resolveEModule :: (IModule, GEnv) -> (IModule, GEnv)
resolveEModule (imodule, genv') = (imodule', newGenv)
  where
  decls' = _mDecls imodule
  imodule' = imodule{_mDecls = decls''}
  newGenv = genv''{uidClaferMap = createUidIClaferMap imodule'}
  (decls'', genv'') = runState (mapM (resolveEElement []
                                    (unrollableModule imodule)
                                    False decls') decls') genv'

-- -----------------------------------------------------------------------------
unrollableModule :: IModule -> [String]
unrollableModule imodule = getDirUnrollables $
  mapMaybe unrollableAbstract $ bfsClafers $ toClafers $ _mDecls imodule

unrollableAbstract :: IClafer -> Maybe (String, [String])
unrollableAbstract clafer
  | _isAbstract clafer = Just (_uid clafer, unrollableClafer clafer)
  | otherwise          = Nothing

unrollableClafer :: IClafer -> [String]
unrollableClafer clafer = (getSuper clafer) ++ deps
  where
  deps = (toClafers $ _elements clafer) >>= unrollableClafer


getDirUnrollables :: [(String, [String])] -> [String]
getDirUnrollables dependencies = (filter isUnrollable $ map (map v2n) $
                                  map flatten (scc graph)) >>= map fst3
  where
  (graph, v2n, _) = graphFromEdges $ map (\(c, ss) -> (c, c, ss)) dependencies
  isUnrollable [x] = fst3 x `elem` trd3 x
  isUnrollable _ = True

-- -----------------------------------------------------------------------------
resolveEClafer :: MonadState GEnv m => [String] -> [String] -> Bool -> [IElement] -> IClafer -> m IClafer
resolveEClafer predecessors unrollables absAncestor declarations clafer = do
  uidClaferMap' <- gets uidClaferMap
  let puid = case predecessors of
               (p : _) -> p
               []      -> _parentUID clafer
  clafer' <- renameClafer absAncestor puid clafer
  let predecessors' = _uid clafer' : predecessors
  (sElements, super', superList, unrollSuper) <-
      resolveEInheritance predecessors' unrollables absAncestor declarations
        (findHierarchy getSuper uidClaferMap' clafer)
  let sClafer = Map.fromList $ zip (map _uid superList) $ repeat [predecessors']
  modify (\e -> e {stable = Map.delete "clafer" $
                            Map.unionWith ((nub.).(++)) sClafer $
                            stable e})
  elements' <-
      mapM (resolveEElement predecessors' unrollables absAncestor declarations)
            $ _elements clafer
  let flattenedChain = clafer : unrollSuper
      gcard' = listToMaybe $ mapMaybe _gcard flattenedChain
      reference' = listToMaybe $ mapMaybe _reference flattenedChain
      card' = if absAncestor && isNothing (_card clafer)
                then Just (defaultCopiedCard uidClaferMap' clafer)
                else _card clafer
      modifiers' = (_modifiers clafer')
        { _initial = any _isInitial flattenedChain
        , _final   = any _isFinal flattenedChain
        }
  return $ clafer'
    { _super = super'
    , _gcard = gcard'
    , _reference = reference'
    , _card = card'
    , _modifiers = modifiers'
    , _elements = elements' ++ sElements
    }

defaultCopiedCard :: UIDIClaferMap -> IClafer -> Interval
defaultCopiedCard uidClaferMap' clafer =
  case findIClafer uidClaferMap' (_parentUID clafer) of
    Just origParent ->
      let pGcard = fromMaybe (IGCard False (0, -1)) $
            listToMaybe $ mapMaybe _gcard $ findHierarchy getSuper uidClaferMap' origParent
      in if pGcard == IGCard False (0, -1) then (1, 1) else (0, 1)
    Nothing -> (1, 1)

renameClafer :: MonadState GEnv m => Bool -> UID -> IClafer -> m IClafer
renameClafer False _ clafer = return clafer
renameClafer True  puid clafer = renameClafer' puid clafer

renameClafer' :: MonadState GEnv m => UID -> IClafer -> m IClafer
renameClafer' puid clafer = do
  -- a copy of an inherited clafer (-i): the UID of the original with the first suffix __2,
  -- __3, ... that no clafer has (see Language.Clafer.Intermediate.UIDs)
  let original = _uid clafer
  identCountMap' <- gets identCountMap
  uidClaferMap' <- gets uidClaferMap
  let count = Map.findWithDefault 1 original identCountMap'
      taken n = isJust $ findIClafer uidClaferMap' (copyId original n)
      n' = head [ n | n <- [count + 1 ..], not (taken n) ]
  modify (\e -> e { identCountMap = Map.insert original n' identCountMap' } )
  return $ clafer { _uid = copyId original n', _parentUID = puid }

copyId :: String -> Int -> String
copyId id' n = id' ++ "__" ++ show n

resolveEInheritance :: MonadState GEnv m => [String] -> [String] -> Bool -> [IElement] -> [IClafer]  -> m ([IElement], Maybe PExp, [IClafer], [IClafer])
resolveEInheritance predecessors unrollables absAncestor declarations allSuper = do
    let (unrollSuper, keptSupers) = span (\s -> _uid s `notElem` unrollables) $ tail allSuper
    let superList = (if absAncestor then (clafer :) else id) unrollSuper
    elements' <-
        mapM (resolveEElement predecessors unrollables True declarations) $
             unrollSuper >>= _elements

    let super' = case keptSupers of
                    [] -> Nothing
                    _  -> _super (allSuper !! length unrollSuper)
    return (elements', super', superList, unrollSuper)
  where
  clafer = head allSuper

resolveEElement :: MonadState GEnv m => [String] -> [String] -> Bool -> [IElement] -> IElement -> m IElement
resolveEElement predecessors unrollables absAncestor declarations x = case x of
  IEClafer clafer  -> if _isAbstract clafer then return x else IEClafer `liftM`
    resolveEClafer predecessors unrollables absAncestor declarations clafer
  IEConstraint _ _  -> return x
  IEGoal _ _ -> return x
  IEInitializer{} -> return x

-- -----------------------------------------------------------------------------

resolveRedefinition :: (IModule, GEnv) -> Resolve IModule
resolveRedefinition    (iModule, _)  =
  if (not $ null improperClafers)
    then throwError $ SemanticErr noSpan ("Refinement errors in the following places:\n" ++  improperClafers)
    else return iModule
  where
    uidIClaferMap' = createUidIClaferMap iModule
    improperClafers :: String
    improperClafers = foldMapIR isImproper iModule

    isImproper :: Ir -> String
    isImproper (IRClafer claf@IClafer{_cinPos = (Span (Pos l c) _) ,_ident=i}) =
      let
        match = matchNestedInheritance uidIClaferMap' claf
      in
        if (isProperNesting uidIClaferMap' match)
        then let
               (properCardinalityRefinement, properBagToSetRefinement, properTargetSubtyping) = isProperRefinement uidIClaferMap' match
             in if (properCardinalityRefinement)
             then if (properBagToSetRefinement)
                  then if (properTargetSubtyping)
                       then ""
                       else ("Improper target subtyping for clafer '" ++ i ++ "' on line " ++ show l ++ " column " ++ show c ++ "\n")
                  else ("Improper bag to set refinement for clafer '" ++ i ++ "' on line " ++ show l ++ " column " ++ show c ++ "\n")
             else ("Improper cardinality refinement for clafer '" ++ i ++ "' on line " ++ show l ++ " column " ++ show c ++ "\n")
        else ("Improperly nested clafer '" ++ i ++ "' on line " ++ show l ++ " column " ++ show c ++ "\n")
    isImproper _ = ""

-- F> Top-level abstract clafer extending a nested abstract clafer <https://github.com/gsdlab/clafer/issues/67> F>
relocateTopLevelAbstractToParents :: [IElement]      -> [IElement]
relocateTopLevelAbstractToParents    originalElements =
  let
    (elementsToBeRelocated, remainingElements) = partition needsRelocation originalElements
  in
    case elementsToBeRelocated of
      [] -> originalElements
      _  -> map (insertElements $ mkParentUIDIElementMap elementsToBeRelocated) remainingElements
  where
    needsRelocation :: IElement -> Bool
    needsRelocation    IEClafer{_iClafer} = not $ isTopLevel _iClafer
    needsRelocation    _                  = False

    -- creates a map from parentUID to a list of elements to be added as children of a clafer with that UID
    mkParentUIDIElementMap :: [IElement] -> Map.Map UID [IElement]
    mkParentUIDIElementMap    elems       = foldl'
        (\accumMap' (parentUID', elem') -> Map.insertWith (++) parentUID' [elem'] accumMap')
        Map.empty
        (map (\e -> (_parentUID $ _iClafer e, e)) elems)

    insertElements :: Map.Map UID [IElement] -> IElement     -> IElement
    insertElements    parentMap               targetElement = let
        targetUID = targetElement ^. iClafer . uid
        newChildren = Map.findWithDefault [] targetUID parentMap
        currentElements = targetElement ^. iClafer . elements
        newElements =  map (insertElements parentMap) currentElements
                    ++ newChildren
      in
        targetElement & iClafer . elements .~ newElements
-- <F Top-level abstract clafer extending a nested abstract clafer <https://github.com/gsdlab/clafer/issues/67> <F
