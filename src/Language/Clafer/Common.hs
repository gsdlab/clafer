{-# LANGUAGE RankNTypes, KindSignatures, FlexibleContexts #-}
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
module Language.Clafer.Common where

import           Control.Applicative
import           Control.Lens (universeOn)
import           Data.Char
import           Data.Data.Lens (biplate)
import           Data.List
import qualified Data.Map as Map
import           Data.Maybe
import           Data.Tree
import           Prelude

import Language.Clafer.Front.AbsClafer
import Language.Clafer.Intermediate.Intclafer

-- -----------------------------------------------------------------------------
-- basic functions shared by desugarer, analyzer and code generator
type Result = String

transIdent :: PosIdent -> String
transIdent (PosIdent (_, "ref")) = "dref"
transIdent (PosIdent (_, str)) = str

mkIdent :: String -> PosIdent
mkIdent str = PosIdent ((0, 0), str)

mkInteger :: Read a => PosInteger -> a
mkInteger (PosInteger (_, n)) = read n

-- | Returns only [] or [_]
getSuper :: IClafer -> [String]
getSuper claf = case getSuperId <$> _super claf of
    Nothing       -> []
    Just "clafer" -> error "Bug: The identifier 'clafer' should never be returned as super type"
    Just x        -> [x]

-- | Returns a list of any length
getReference :: IClafer -> [String]
getReference c = maybe [] (getRefIds . _ref) (_reference c)

-- | Returns a list of any length
getSuperAndReference :: IClafer -> [String]
getSuperAndReference c = (getSuper c) ++ (getReference c)

getSuperId :: PExp -> String
getSuperId (PExp _ _ _ (IClaferId{ _sident = s})) = s
getSuperId (PExp _ _ _ (IFunExp{_op=".", _exps = [_, rightExp]})) = getSuperId rightExp
getSuperId pexp' = error $ "[Bug] Commmon.getSuperId called on unexpected argument '" ++ show pexp' ++ "'"

getRefIds :: PExp -> [String]
getRefIds (PExp _ _ _ (IClaferId{ _sident = s})) = [s]
getRefIds (PExp _ _ _ (IFunExp{_op=".", _exps = [_, rightExp]})) = getRefIds rightExp
getRefIds (PExp _ _ _ (IFunExp{_op="++", _exps = [leftExp, rightExp]})) = getRefIds leftExp ++ getRefIds rightExp
getRefIds (PExp _ _ _ (IFunExp{_op=",",  _exps = [leftExp, rightExp]})) = getRefIds leftExp ++ getRefIds rightExp
getRefIds (PExp _ _ _ (IFunExp{_op="--", _exps = [leftExp, rightExp]})) = getRefIds leftExp ++ getRefIds rightExp
getRefIds (PExp _ _ _ (IFunExp{_op="**", _exps = [leftExp, rightExp]})) = getRefIds leftExp ++ getRefIds rightExp
getRefIds (PExp _ _ _ (IInt _)) = [integerType]
getRefIds (PExp _ _ _ (IDouble _)) = [doubleType]
getRefIds (PExp _ _ _ (IDecimal _)) = [decimalType]
getRefIds (PExp _ _ _ (IReal _)) = [realType]
getRefIds (PExp _ _ _ (IStr _)) = [stringType]
getRefIds (PExp _ _ _ (IDeclPExp{_quant = ISome})) = []
getRefIds pexp' = error $ "[Bug] Commmon.getRefIds called on unexpected argument '" ++ show pexp' ++ "'"

isEqClaferId :: String -> IClafer -> Bool
isEqClaferId    uid'      claf'    = _uid claf' == uid'

mkPLClaferId :: Span -> CName -> Bool -> ClaferBinding -> PExp
mkPLClaferId pos' id' isTop' bind' = pExpDefPid pos' $ IClaferId "" id' isTop' bind'

pExpDefPidPos :: IExp -> PExp
pExpDefPidPos = pExpDefPid noSpan

pExpDefPid :: Span -> IExp -> PExp
pExpDefPid = pExpDef ""

pExpDef :: String -> Span -> IExp -> PExp
pExpDef = PExp Nothing

isParent :: PExp -> Bool
isParent (PExp _ _ _ (IClaferId _ id' _ _)) = id' == parentIdent
isParent _ = False

isClaferName :: PExp -> Bool
isClaferName (PExp _ _ _ (IClaferId _ id' _ _)) =
  id' `notElem` (specialNames ++ primitiveTypes)
isClaferName _ = False

isClaferName' :: PExp -> Bool
isClaferName' (PExp _ _ _ (IClaferId _ _ _ _)) = True
isClaferName' _ = False

getClaferName :: PExp -> String
getClaferName (PExp _ _ _ (IClaferId _ id' _ _)) = id'
getClaferName _ = ""

isTopLevel :: IClafer -> Bool
isTopLevel IClafer{_parentUID="root"}   = True
isTopLevel IClafer{_parentUID="clafer"} = True
isTopLevel _                            = False

-- -----------------------------------------------------------------------------
-- conversions
elemToClafer :: IElement -> Maybe IClafer
elemToClafer x = case x of
  IEClafer clafer  -> Just clafer
  _  -> Nothing

toClafers :: [IElement] -> [IClafer]
toClafers = mapMaybe elemToClafer


-- -----------------------------------------------------------------------------
-- UID -> IClafer map construction functions

type UIDIClaferMap = Map.Map UID IClafer

createUidIClaferMap :: IModule -> UIDIClaferMap
createUidIClaferMap    iModule  = foldl'
    (\accumMap' claf -> Map.insert (_uid claf) claf accumMap')
    (Map.singleton rootIdent rootClafer)
    (integerClafer : intClafer : stringClafer : decimalClafer : doubleClafer : realClafer : booleanClafer : clafer : allClafers)
  where
    allClafers :: [ IClafer ]
    allClafers = universeOn biplate iModule
    defaultModifiers = IClaferModifiers False True True [] False
    rootClafer = IClafer noSpan defaultModifiers (Just $ IGCard False (0, -1)) rootIdent rootIdent "" Nothing Nothing (Just (1,1)) (1, 1) (_mDecls iModule) Nothing
    -- integers are decimals, decimals and doubles are reals; integers also convert to doubles (see TypeSystem)
    integerClafer = IClafer noSpan defaultModifiers (Just $ IGCard False (0, -1)) integerType integerType "" (Just $ pExpDefPidPos $ IClaferId "" decimalType True $ GlobalBind decimalType) Nothing (Just (1,1)) (1, 1) [] Nothing
    intClafer = IClafer noSpan defaultModifiers (Just $ IGCard False (0, -1)) "int" "int" "" (Just $ pExpDefPidPos $ IClaferId "" decimalType True $ GlobalBind decimalType) Nothing (Just (1,1)) (1, 1) [] Nothing
    stringClafer = IClafer noSpan defaultModifiers (Just $ IGCard False (0, -1)) stringType stringType "" Nothing Nothing (Just (1,1)) (1, 1) [] Nothing
    decimalClafer = IClafer noSpan defaultModifiers (Just $ IGCard False (0, -1)) decimalType decimalType "" (Just $ pExpDefPidPos $ IClaferId "" realType True $ GlobalBind realType) Nothing (Just (1,1)) (1, 1) [] Nothing
    doubleClafer = IClafer noSpan defaultModifiers (Just $ IGCard False (0, -1)) doubleType doubleType "" (Just $ pExpDefPidPos $ IClaferId "" realType True $ GlobalBind realType) Nothing (Just (1,1)) (1, 1) [] Nothing
    realClafer = IClafer noSpan defaultModifiers (Just $ IGCard False (0, -1)) realType realType "" Nothing Nothing (Just (1,1)) (1, 1) [] Nothing
    booleanClafer = IClafer noSpan defaultModifiers (Just $ IGCard False (0, -1)) booleanType booleanType "" Nothing Nothing (Just (1,1)) (1, 1) [] Nothing
    clafer = IClafer noSpan defaultModifiers (Just $ IGCard False (0, -1)) baseClafer baseClafer "" Nothing Nothing (Just (1,1)) (1, 1) [] Nothing

-- -----------------------------------------------------------------------------
-- functions using the UID -> IClafer map

findIClafer :: UIDIClaferMap -> UID -> Maybe IClafer
findIClafer    uidIClaferMap    uid' = Map.lookup uid' uidIClaferMap

isTopLevelByUID :: UIDIClaferMap -> UID -> Maybe Bool
isTopLevelByUID    uidIClaferMap    uid' = isTopLevel <$> (findIClafer uidIClaferMap uid')

-- | Finds all super clafers according to sFun
findHierarchy :: (IClafer -> [String]) -> UIDIClaferMap -> IClafer -> [IClafer]
findHierarchy    sFun                     uidIClaferMap    clafer   = go [] clafer
  where
  -- A path through references can be a cycle, e.g., `abstract Person -> Bob` with
  -- `Bob : Person`: it ends at a clafer that is already on it, which is included once, so
  -- that an inheritance loop shows (ResolverInheritance.resolveHierarchy reports it).
  go path c
    | _uid c `elem` path = [c]
    | otherwise          = case sFun c of
        []           -> [c]  -- no super and no reference
        supersOrRefs -> c : concatMap (go (_uid c : path)) (mapMaybe (findIClafer uidIClaferMap) supersOrRefs)

-- | The set reference whose targets the instances of the clafer under one parent may not share
--   (@->@, Juodisius et al. 5, Definition 3.4 with erratum T11), as the clafer that declares it:
--   the clafer itself or, for a concrete clafer, the nearest super clafer with a reference
--   (gsdlab/clafer#121). The key is local to the parent: a top-level abstract clafer has none,
--   and its subclafers have one each, also across their parents (gsdlab/clafer#125). A clafer
--   with at most one instance per parent needs none, and neither does a bag reference (@->>@).
setReferenceKey :: UIDIClaferMap -> IClafer -> Maybe IClafer
setReferenceKey uidIClaferMap' c = case (declared, _card c) of
  (Just s, Just (lb, ub))
    | lb > 1 || ub > 1 || ub == -1
    , maybe False _isSet (_reference s)
    , not (_isAbstract c && isTopLevel c) -> Just s
  _ -> Nothing
  where
  declared = case _reference c of
    Just _ -> Just c
    Nothing | _isAbstract c -> Nothing
            | otherwise -> listToMaybe [ s | s <- drop 1 $ findHierarchy getSuper uidIClaferMap' c, isJust (_reference s) ]

-- | Finds hierarchy and transforms each element
mapHierarchy :: (IClafer -> b)
                -> (IClafer -> [String])
                -> UIDIClaferMap
                -> IClafer
                -> [b]
mapHierarchy f sf = (map f.).(findHierarchy sf)

-- | traverse the inheritance hierarchy upwards to find a clafer with the given uidToFind
findUIDinSupers :: UIDIClaferMap -> UID    -> IClafer      -> Maybe IClafer
findUIDinSupers    uidIClaferMap    uidToFind currentClafer =
  if uidToFind == _uid currentClafer
  then return currentClafer
  else do
      superClaferUID <- getSuperId <$> _super currentClafer
      superClafer <- findIClafer uidIClaferMap superClaferUID
      findUIDinSupers uidIClaferMap uidToFind superClafer

-- | traverse the containment hierarchy upwards to find a clafer with the given uidToFind
findUIDinParents :: UIDIClaferMap -> UID    -> IClafer      -> Maybe IClafer
findUIDinParents    uidIClaferMap    uidToFind currentClafer =
  if uidToFind == _uid currentClafer
  then return currentClafer
  else do
    parentClafer <- findIClafer uidIClaferMap $ _parentUID currentClafer
    findUIDinParents uidIClaferMap uidToFind parentClafer

data NestedInheritanceMatch
  = NestedInheritanceMatch
  { _headClafer :: IClafer               -- ^ the clafer for which the match is computed
  , _parentClafer :: IClafer             -- ^ parent of the head clafer
  , _parentsSuperClafer :: Maybe IClafer -- ^ parent of the super of the head clafer
  , _targetClafer :: [IClafer]           -- ^ targets of the head clafer
  , _targetsSuperClafer :: [IClafer] -- ^ super of the target of the head clafer
  , _superClafer :: IClafer              -- ^ super of the head clafer (must exist, otherwise no match)
  , _superClafersParent :: IClafer       -- ^ parent of the super of the head clafer
  , _superClafersTarget :: [IClafer]     -- ^ targets of the super of the head clafer
  } deriving Show

-- | This represents a match of this shape
--
--    superClafersParent
--         /\           <>
--        ?1|             \*
-- parentsSuperClafer      \
--         /\    [=]   superClafer --*-> superClafersTarget
--         *|              /\                     /\
--    parentClafer          |                      |?2
--               <>        *|       [=]   targetsSuperClafer
--                *\        |                     /\
--                  \       |                     *|
--                   headClafer -----*-----> targetClafer
--
-- The clafers are obtained by navigating from the headClafer
-- by following the links marked by *
-- The link marked by ?1 is checked for correctness of nesting (isProperNesting):
-- - _uid parentsSuperClafer == _parentUID superClafer
-- - top-level abstract clafers which extend nested abstract clafers are made into siblings of their supers (see https://github.com/gsdlab/clafer/issues/67)
-- The link marked by ?2 is checked for correctness of redefinition (isProperRefinement):
-- - proper subtyping, bag to set, proper cardinality restriction
-- Redefinition occurs when the name of headClafer is the same as the name of superClafer (isProperRedefinition):
-- - isProperNesting && isProperRefinement && (_ident headClafer) == (_ident superClafer)

isProperNesting :: UIDIClaferMap -> Maybe NestedInheritanceMatch -> Bool
isProperNesting _ Nothing  = True
isProperNesting uidIClaferMap (Just m) =
  (isTopLevel (_superClafer m) && _isAbstract (_superClafer m))
  ||
  (_parentUID (_headClafer m) == _parentUID (_superClafer m))
  ||
  (case _parentsSuperClafer m of
    Nothing                 -> _uid (_parentClafer m) == _uid (_superClafersParent m)
    Just parentsSuperClafer -> isJust $  findUIDinSupers uidIClaferMap (_parentUID $ _superClafer m) parentsSuperClafer
  )
-- ^ assumes that isProperNesting m == True
isProperRefinement :: UIDIClaferMap -> Maybe NestedInheritanceMatch
  -> (Bool,  Bool,  Bool)
isProperRefinement    _                Nothing
  = ( True
    , True
    , True )
isProperRefinement    uidIClaferMap    (Just m)
  = ( properCardinalityRefinement m
    , properBagToSetRefinement m
    , properTargetSubtyping m )
  where
    -- the multiplicity of an abstract clafer bounds the number of all its instances, of all its
    -- subclafers together, not the multiplicity of each subclafer (#129)
    properCardinalityRefinement NestedInheritanceMatch{_superClafer=hcs} | _isAbstract hcs = True
    properCardinalityRefinement NestedInheritanceMatch{_headClafer=hc, _superClafer=hcs}
      = case (_card hc, _card hcs) of
          (Just (hcl, hcu), Just (hcsl, hcsu)) -> hcl >= hcsl && (hcu <= hcsu || hcsu == -1)
          _ -> True
    properBagToSetRefinement NestedInheritanceMatch{_headClafer=hc, _superClafer=hcs}
      = case (_reference hc, _reference hcs) of
          (Just IReference{_isSet=headIsSet}, Just IReference{_isSet=superIsSet}) -> superIsSet <= headIsSet  -- set (True) implies set (True), bag (False) allows bag (False) or set (True)
          _ -> True -- covers 1) only one of them has a ref, and 2) none of them has a ref
    properTargetSubtyping NestedInheritanceMatch{_targetClafer=[targetClafer], _superClafersTarget=[superClafersTarget]}
      = isJust (findUIDinSupers uidIClaferMap (_uid superClafersTarget) targetClafer)
        -- integers are decimals in the hierarchy, and also doubles
        || (_uid targetClafer `elem` [integerType, intType] && _uid superClafersTarget == doubleType)
    properTargetSubtyping _
      = True -- covers 1) only one of the target clafers exists, and 2) none of the target clafers exist

-- ^ assumes that isProperNesting m == True and isProperRefinement m == (True, True, True)
isRedefinition :: Maybe NestedInheritanceMatch -> Bool -- ^ whether the name of headClafer is the same as superClafer
isRedefinition Nothing = True
isRedefinition (Just NestedInheritanceMatch{_headClafer=hc, _superClafer=hs})
  =  (_ident hc) == (_ident hs)



-- ^ try to match the nested inheritance pattern
-- ^ only available after the parentUIDs were computed
matchNestedInheritance :: UIDIClaferMap -> IClafer
  -> Maybe NestedInheritanceMatch
matchNestedInheritance    _                    IClafer{_super=Nothing}    = Nothing
matchNestedInheritance    uidIClaferMap        headClafer                 = do
--  traceM $ "matching nested inheritance for " ++ _uid headClafer
  parentClafer       <- findIClafer uidIClaferMap $ _parentUID headClafer
--  traceM $ "matched parentClafer " ++ _uid parentClafer
  superClafer        <- (findIClafer uidIClaferMap) =<< (getSuperId <$> _super headClafer)
--  traceM $ "matched superClafer " ++ _uid superClafer
  superClafersParent <- findIClafer uidIClaferMap $ _parentUID superClafer
--  traceM $ "matched superClafersParent " ++ _uid superClafersParent
  let
    parentsSuperClafer :: Maybe IClafer
    parentsSuperClafer = findIClafer uidIClaferMap =<< getSuperId <$> _super parentClafer  -- safe to use fromJust becuase _super is not isNothing
    targetClafer :: [IClafer]
    targetClafer = case _ref <$> _reference headClafer of
      Just pexp' -> mapMaybe (findIClafer uidIClaferMap) (getRefIds pexp')
      Nothing    -> []
    targetsSuperClafer :: [IClafer]
    targetsSuperClafer = mapMaybe (findIClafer uidIClaferMap . getSuperId) $ mapMaybe _super targetClafer
    superClafersTarget :: [IClafer]
    superClafersTarget = case _ref <$> _reference superClafer of
      Just pexp' -> mapMaybe (findIClafer uidIClaferMap) (getRefIds pexp')
      Nothing    -> []
--  traceM $ "matched parentsSuperClafer " ++ show (_uid <$> parentsSuperClafer)
--  traceM $ "matched targetClafer " ++ show (_uid <$> targetClafer)
--  traceM $ "matched targetsSuperClafer " ++ show (_uid <$> targetsSuperClafer)
--  traceM $ "matched superClafersTarget " ++ show (_uid <$> superClafersTarget)
  return $ NestedInheritanceMatch
    { _headClafer = headClafer
    , _parentClafer = parentClafer
    , _parentsSuperClafer = parentsSuperClafer
    , _superClafer = superClafer
    , _superClafersParent = superClafersParent
    , _targetClafer = targetClafer
    , _targetsSuperClafer = targetsSuperClafer
    , _superClafersTarget = superClafersTarget
    }


-- -----------------------------------------------------------------------------
-- generic functions

apply :: forall t t1. (t -> t1) -> t -> (t, t1)
apply f x = (x, f x)

-- lists all nodes of a tree (BFS). Take a function to extract subforest
bfs :: forall b b1. (b1 -> (b, [b1])) -> [b1] -> [b]
bfs toNode seed = map rootLabel $ concat $ takeWhile (not.null) $
  iterate (concatMap subForest) $ unfoldForest toNode seed


toNodeShallow :: IClafer -> (IClafer, [IClafer])
toNodeShallow = apply (getSubclafers._elements)


getSubclafers :: [IElement] -> [IClafer]
getSubclafers = mapMaybe elemToClafer


bfsClafers :: [IClafer] -> [IClafer]
bfsClafers clafers = bfs toNodeShallow clafers

lurry :: forall t t1. ([t1] -> t) -> t1 -> t1 -> t
lurry f x y = f [x,y]

fst3 :: forall t t1 t2. (t, t1, t2) -> t
fst3 (a, _, _) = a
snd3 :: forall t t1 t2. (t, t1, t2) -> t1
snd3 (_, b, _) = b
trd3 :: forall t t1 t2. (t, t1, t2) -> t2
trd3 (_, _, c) = c


toTriple :: forall t t1 t2. t -> (t1, t2) -> (t, t1, t2)
toTriple a (b,c) = (a, b, c)

toMTriple :: forall t t1 t2. t -> (t1, t2) -> Maybe (t, t1, t2)
toMTriple a (b,c) = Just (a, b, c)

-- unary operators
iNot :: String
iNot          = "!"

iG :: String
iG          = "G"

iF :: String
iF          = "F"

iX :: String
iX          = "X"

-- | The past-time operators of LTL with past (#127): @previous a@ (NuSMV's @Y@, Alloy's
--   @before@), @once a@, @historically a@, @a since b@ and @a triggered b@, which look back
--   while the parent of the context instance exists, in its current lifetime.
iPrevious :: String
iPrevious     = "previous"

iOnce :: String
iOnce         = "once"

iHistorically :: String
iHistorically = "historically"

iSince :: String
iSince        = "since"

iTriggered :: String
iTriggered    = "triggered"

-- | The weak previous, @not previous not a@ (NuSMV's @Z@), which only the negation pushing of
--   the temporal Alloy output writes; it has no keyword.
iWeakPrevious :: String
iWeakPrevious = "weakprevious"

-- | The past-time operators that a model can write.
pastOps :: [String]
pastOps = [iPrevious, iOnce, iHistorically, iSince, iTriggered]

iInitially :: String
iInitially    = "initially"

iFinally :: String
iFinally    = "finally"

iCSet :: String
iCSet         = "#"

iMin :: String
iMin          = "-"

iMaximum :: String
iMaximum  = "max"

iMinimum :: String
iMinimum  = "min"

iMaximize :: String
iMaximize  = "maximize"

iMinimize :: String
iMinimize  = "minimize"

iSumSet :: String
iSumSet  = "sum"

iProdSet :: String
iProdSet  = "product"

unOps :: [String]
unOps = [iNot, iCSet, iMin, iMaximum, iMinimum, iMaximize, iMinimize, iSumSet, iProdSet, iX, iF, iG, iInitially, iFinally, iPrevious, iOnce, iHistorically, iWeakPrevious]

-- binary operators
iIff :: String
iIff          = "<=>"

iImpl :: String
iImpl         = "=>"

iOr :: String
iOr           = "||"

iXor :: String
iXor          = "xor"

iAnd :: String
iAnd          = "&&"

iU :: String
iU          = "U"

iW :: String
iW          = "W"

logBinOps :: [String]
logBinOps = [iIff, iImpl, iOr, iXor, iAnd, iU, iW, iSince, iTriggered]

iLt :: String
iLt           = "<"

iGt :: String
iGt           = ">"

iEq :: String
iEq           = "="

iLte :: String
iLte          = "<="

iGte :: String
iGte          = ">="

iNeq :: String
iNeq          = "!="

iIn :: String
iIn           = "in"

iNin :: String
iNin          = "not in"

ltlOps :: [String]
ltlOps = [iW, iU, iX, iG, iF, iInitially, iFinally] ++ pastOps

ltlBinOps :: [String]
ltlBinOps = [iW, iU, iSince, iTriggered]

ltlUnOps :: [String]
ltlUnOps = [iX, iG, iF, iInitially, iFinally, iPrevious, iOnce, iHistorically]

-- | The behavioral patterns of Dwyer et al.'s catalogue: @never@, @sometime@, @lonce@ (at most
--   once), @always@, @s must precede p@ and @s must follow p@.
patternKinds :: [String]
patternKinds = ["never", "sometime", "lonce", "always", "precede", "follow"]

-- | The scopes of a pattern: globally (no keyword), @before r@, @after q@, @between q and r@
--   and @after q until r@.
patternScopes :: [String]
patternScopes = ["", "before", "after", "between", "after until"]

-- | The operator of a pattern in a scope, e.g., @never before@ for @never p before r@, which
--   the IR keeps (the rich explicit model) and "Language.Clafer.Intermediate.Core" lowers to
--   LTL. Its arguments are those of the pattern, @p@, or @s@ and @p@, then those of the scope.
patternOp :: String -> String -> String
patternOp kind ""    = kind
patternOp kind scope = kind ++ " " ++ scope

-- | The pattern and the scope of an operator, if it is a pattern's.
patternOf :: String -> Maybe (String, String)
patternOf op' = lookup op' [ (patternOp k s, (k, s)) | k <- patternKinds, s <- patternScopes ]

patternOps :: [String]
patternOps = [ patternOp k s | k <- patternKinds, s <- patternScopes ]

-- | The keywords of a pattern or a transition as written, for @--record-provenance@: e.g.,
--   @must precede between and@ for @s must precede p between q and r@, and @-[]->@ for
--   @a -[g]-> b@.
richOpSyntax :: String -> String
richOpSyntax op' = case patternOf op' of
  Just (kind, scope) -> unwords $ kindSyntax kind ++ scopeSyntax scope
  Nothing -> op'
  where
  kindSyntax k = if k `elem` ["precede", "follow"] then ["must", k] else [k]
  scopeSyntax "" = []
  scopeSyntax "between" = ["between", "and"]
  scopeSyntax s = [s]

-- | The transitions, which the IR keeps: @a --> b@, @a -[g]-> b@, @a -->> b@ and @a -[g]->> b@.
iTrans, iTransGuarded, iTransSync, iTransSyncGuarded :: String
iTrans            = "-->"
iTransGuarded     = "-[]->"
iTransSync        = "-->>"
iTransSyncGuarded = "-[]->>"

transitionOps :: [String]
transitionOps = [iTrans, iTransGuarded, iTransSync, iTransSyncGuarded]

-- | The temporal operators of the rich IR, which "Language.Clafer.Intermediate.Core" lowers;
--   their arguments and results are formulas.
richTemporalOps :: [String]
richTemporalOps = patternOps ++ transitionOps

relGenBinOps :: [String]
relGenBinOps = [iLt, iGt, iEq, iLte, iGte, iNeq]

relSetBinOps :: [String]
relSetBinOps = [iIn, iNin]

relBinOps :: [String]
relBinOps = relGenBinOps ++ relSetBinOps

iPlus :: String
iPlus         = "+"

iSub :: String
iSub          = "-"

iMul :: String
iMul          = "*"

iDiv :: String
iDiv          = "/"

iRem :: String
iRem          = "%"

arithBinOps :: [String]
arithBinOps = [iPlus, iSub, iMul, iDiv, iRem]

iUnion :: String
iUnion        = "++"

iDifference :: String
iDifference   = "--"

iIntersection :: String
iIntersection = "**"

iDomain :: String
iDomain       = "<:"

iRange :: String
iRange        = ":>"

iJoin :: String
iJoin         = "."

setBinOps :: [String]
setBinOps = [iUnion, iDifference, iIntersection, iDomain, iRange, iJoin]

binOps :: [String]
binOps = logBinOps ++ relBinOps ++ arithBinOps ++ setBinOps

-- temporal keywords and property patterns

temporalModifiers :: [String]
temporalModifiers = [ "final", "initial" ]

-- | The clocks of an initializer @:=@: @:= each e@ and @:= together e@ (kbak/clafer-semantics#194)
initializerClocks :: [String]
initializerClocks = [ "each", "together" ]

iLet :: String
iLet = "let"

-- | Internal marker for implicit presence coercion of a set in a Boolean position,
--   resolved in 'ResolverType' once lexical types (including Boolean @let@ bindings) are known.
iPresence :: String
iPresence = "$presence"

-- | Internal marker for declaration/anchor-generated guard implications in backend cores,
--   distinguishing them from user implications for strict @let@ RHS definedness.
iGuard :: String
iGuard = "$guard"

-- | Internal marker for negated anchor guards (@birth && a@ under @!@) in backend cores:
--   its value is conjunction while its definedness is guarded by the anchor condition.
iNegGuard :: String
iNegGuard = "$negGuard"

-- | Internal marker in Alloy @let@ lowering for an already-captured value expression.
iValue :: String
iValue = "$value"

-- | Internal marker in Alloy @let@ lowering for a set comprehension @{ x : domain | body }@.
iComprehension :: String
iComprehension = "$comprehension"

propertyKeywords :: [String]
propertyKeywords =
  [ "never", "sometime", "lonce", "always"
  , "must", "precede", "follow"
  , "initially", "finally"
  , "until", "weakuntil", "eventually", "globally", "next"
  , "before", "after", "between", "and", "after"
  ]

-- | Whether the expression applies a temporal operator, e.g., @always@ or @X@.
isTempOperator :: IExp -> Bool
isTempOperator (IFunExp op' _) = op' `elem` (iLet : propertyKeywords ++ ltlOps ++ richTemporalOps)
isTempOperator _               = False

-- | Whether the clafer is declared @initial@ or @final@.
hasTempModifier :: IClafer -> Bool
hasTempModifier c = _initial (_modifiers c) || _final (_modifiers c)

-- | Whether the model is dynamic: it has temporal operators or temporal modifiers.
isDynamicModule :: IModule -> Bool
isDynamicModule iModule = any isTempOperator iExps || any hasTempModifier iClafers
  where
    iExps :: [ IExp ]
    iExps = universeOn biplate iModule
    iClafers :: [ IClafer ]
    iClafers = universeOn biplate iModule

-- ternary operators
iIfThenElse :: String
iIfThenElse   = "ifthenelse"

mkIFunExp :: Span -> String -> [IExp] -> IExp
mkIFunExp _ _ [x] = x
mkIFunExp pos' op' xs = foldl1 (\x y -> IFunExp op' $ map (PExp Nothing "" pos') [x,y]) xs

toLowerS :: String -> String
toLowerS "" = ""
toLowerS (s:ss) = toLower s : ss

-- -----------------------------------------------------------------------------
-- Constants

rootIdent :: String
rootIdent = "root"

rootUID :: String
rootUID = "root"

thisIdent :: String
thisIdent = "this"

parentIdent :: String
parentIdent = "parent"

drefIdent :: String
drefIdent = "dref"

childrenIdent :: String
childrenIdent = "children"

-- | The empty set: no instance of any clafer, the dual of @clafer@, the union of all clafers. Like
-- | the root, it is not declared; its type is a subtype of every clafer type (kbak/clafer-semantics#134).
noClaferIdent :: String
noClaferIdent = "noclafer"

isNoClafer :: PExp -> Bool
isNoClafer PExp{_exp = IClaferId{_sident = s}} = s == noClaferIdent
isNoClafer _ = False

specialNames :: [String]
specialNames = [thisIdent, parentIdent, drefIdent, rootIdent, childrenIdent, noClaferIdent]

isSpecial :: String -> Bool
isSpecial = flip elem specialNames

stringType :: String
stringType = "string"

intType :: String
intType = "int"

integerType :: String
integerType = "integer"

realType :: String
realType = "real"

-- | Numbers with a fixed number of fractional digits, the decimal scale of the model
decimalType :: String
decimalType = "decimal"

doubleType :: String
doubleType = "double"

booleanType :: String
booleanType = "boolean"

baseClafer :: String
baseClafer = "clafer"

modSep :: String
modSep = "\\"

primitiveTypes :: [String]
primitiveTypes = [stringType, intType, integerType, decimalType, doubleType, realType]

isPrimitive :: String -> Bool
isPrimitive = flip elem primitiveTypes

-- | reserved keywords which cannot be used as clafer identifiers
keywordIdents :: [String]
keywordIdents =
  baseClafer :
  specialNames ++
  primitiveTypes ++
  [ iMaximum, iMinimum, iMaximize, iMinimize, iSumSet, iProdSet ] ++ -- unary operators
  [ iXor, iIn ] ++ -- binary operators
  [ "if", "then", "else" ] ++ -- ternary operators
  [ "no", "not", "some", "one", "all", "disj" ] ++ -- quantifiers
  [ "opt", "mux", "or", "lone" ] ++ -- group cardinalities
  [ "abstract", "enum" ] ++ -- keywords
  temporalModifiers ++ -- temporal
  initializerClocks ++ -- the clocks of :=
  ltlOps ++ -- LTL
  propertyKeywords ++ -- temp patterns
  [ iLet ]

data GEnv
  = GEnv
  { identCountMap :: Map.Map String Int
  , expCount :: Int
  , stable :: Map.Map UID [[UID]] -- super clafer names of a given clafer
  , sClafers ::[IClafer]          -- all clafers (no going through references)
  , uidClaferMap :: UIDIClaferMap -- the map needs to be re-created everytime IModule is rewritten
  } deriving (Eq, Show)

safeTail :: [a] -> [a]
safeTail [] = []
safeTail (_:xs) = xs
