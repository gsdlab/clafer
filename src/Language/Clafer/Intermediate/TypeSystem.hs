{-
 Copyright (C) 2015-2017 Michal Antkiewicz <http://gsd.uwaterloo.ca>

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
module Language.Clafer.Intermediate.TypeSystem where

import Language.Clafer.Common
import Language.Clafer.Intermediate.Intclafer hiding (uid)

import Control.Applicative
import Control.Lens ((&), (<&>), (%~))
import Control.Monad (mplus, liftM)
import Data.List (nub)
import Data.Maybe
import Prelude hiding (exp)

{- | Example Clafer model used in the various test cases.

abstract Person
    DOB -> integer

abstract Student : Person
    StudentID -> string

abstract Employee : Person
    EmplID -> integer

Alice : Student
    [ this.DOB.dref = 1990 ]
    [ this.StudentID.dref = "123Alice" ]

Bob : Employee
    [ this.EmplID.dref = 345 ]

AliceAndBob -> Person
[ root.AliceAndBob.dref = Alice, Bob ]

AliceAndBob2 -> Alice ++ Bob
-}

{- $setup
>>> :m + Control.Monad.Trans.Maybe

TClafer
>>> let tClaferPerson = TClafer [ "Person" ]
>>> let tClaferDOB = TClafer [ "DOB" ]
>>> let tClaferStudent = TClafer [ "Student", "Person" ]
>>> let tClaferStudentID = TClafer [ "StudentID" ]
>>> let tClaferEmployee = TClafer [ "Employee", "Person" ]
>>> let tClaferEmplID = TClafer [ "EmplID" ]
>>> let tClaferAlice = TClafer [ "Alice", "Student", "Person" ]
>>> let tClaferBob = TClafer [ "Bob", "Employee", "Person" ]
>>> let tClaferAliceAndBob = TClafer [ "AliceAndBob" ]
>>> let tClaferAliceAndBob2 = TClafer [ "AliceAndBob2" ]

TUnion
>>> let tUnionAliceBob = TUnion [ tClaferAlice, tClaferBob ]

TMap
>>> let tMapDOB = TMap tClaferPerson tClaferDOB
>>> let tDrefMapDOB = TMap tClaferDOB TInteger
>>> let tMapStudentID = TMap tClaferStudent tClaferStudentID
>>> let tDrefMapStudentID = TMap tClaferStudentID TString
>>> let tMapEmplID = TMap tClaferEmplID tClaferEmplID
>>> let tDrefMapEmplID = TMap tClaferEmplID TInteger
>>> let tDrefMapAliceAndBob = TMap tClaferAliceAndBob tClaferPerson
>>> let tDrefMapAliceAndBob2 = TMap tClaferAliceAndBob tUnionAliceBob

constants
>>> let t1990 = TInteger
>>> let t123Alice = TString
>>> let t345 = TInteger
-}

-- | Sing
rootTClafer :: IType
rootTClafer = TClafer ["root"]

-- | Obj
claferTClafer :: IType
claferTClafer = TClafer ["clafer"]

-- | The type of @noclafer@, the empty set: a subtype of every clafer type, so a union with it
-- | and an @if@ with it as a branch have the type of the other operand
noClaferTClafer :: IType
noClaferTClafer = TClafer ["noclafer"]

numeric :: IType     -> Bool
numeric TInteger     = True
numeric TDecimal     = True
numeric TReal        = True
numeric TDouble      = True
numeric (TMap _ ta') = numeric ta'
numeric (TUnion un') = any numeric un'
numeric _            = False

-- | Whether arithmetic can be performed on the type: unlike 'numeric', all
-- the types of a union must be numeric, so that 'coerce' can be applied.
allNumeric :: IType     -> Bool
allNumeric (TMap _ ta') = allNumeric ta'
allNumeric (TUnion un') = all allNumeric un'
allNumeric t            = numeric t

isTInteger :: IType    -> Bool
isTInteger TInteger     = True
isTInteger (TMap _ ta') = isTInteger ta'
isTInteger (TUnion un') = any isTInteger un'
isTInteger _            = False

isTDecimal :: IType    -> Bool
isTDecimal TDecimal     = True
isTDecimal (TMap _ ta') = isTDecimal ta'
isTDecimal (TUnion un') = any isTDecimal un'
isTDecimal _            = False

isTDouble :: IType    -> Bool
isTDouble TDouble      = True
isTDouble (TMap _ ta') = isTDouble ta'
isTDouble (TUnion un') = any isTDouble un'
isTDouble _            = False

isTReal :: IType    -> Bool
isTReal TReal        = True
isTReal (TMap _ ta') = isTReal ta'
isTReal (TUnion un') = any isTReal un'
isTReal _            = False

isTString :: IType    -> Bool
isTString TString      = True
isTString (TMap _ ta') = isTString ta'
isTString (TUnion un') = any isTString un'
isTString _            = False

isTBoolean :: IType    -> Bool
isTBoolean TBoolean      = True
isTBoolean (TMap _ ta') = isTBoolean ta'
isTBoolean (TUnion un') = any isTBoolean un'
isTBoolean _            = False

-- | Get TClafer for a given Clafer
-- can only be called after inheritance resolver
getTClafer :: IClafer -> IType
getTClafer    iClafer' = case _uid iClafer' of
  "root"   -> rootTClafer
  "clafer" -> claferTClafer
  _        -> case _super iClafer' of
    Nothing     -> TClafer [ _uid iClafer']
    Just super' -> fromJust (_iType super') & hi %~ (:) (_uid iClafer')

-- | Get TClafer for a given Clafer by its UID
-- can only be called after inheritance resolver
getTClaferByUID :: UIDIClaferMap -> UID -> Maybe IType
getTClaferByUID    uidIClaferMap'   uid' = case uid' of
  "root"   -> Just rootTClafer
  "clafer" -> Just claferTClafer
  "noclafer" -> Just noClaferTClafer
  _        -> findIClafer uidIClaferMap' uid' <&> getTClafer

-- | Get TClafer for a given Clafer by its UID
-- can only be called after inheritance resolver
getTClaferFromIExp :: UIDIClaferMap -> IExp -> Maybe IType
getTClaferFromIExp    uidIClaferMap'   (IClaferId _ uid' _ _) = getTClaferByUID uidIClaferMap' uid'
getTClaferFromIExp    _                (IInt _)               = Just TInteger
getTClaferFromIExp    _                (IDecimal _)           = Just TDecimal
getTClaferFromIExp    _                (IReal _)              = Just TReal
getTClaferFromIExp    _                (IDouble _)            = Just TDouble
getTClaferFromIExp    _                (IStr _)               = Just TString
getTClaferFromIExp    _                _                      = Nothing

-- | Get TMap for a given reference Clafer. Nothing for non-reference clafers.
-- can only be called after inheritance resolver
getDrefTMap :: IClafer -> Maybe IType
getDrefTMap    iClafer' = case _uid iClafer' of
  "root"   -> Nothing
  "clafer" -> Nothing
  _        -> TMap <$> (Just $ getTClafer iClafer') <*> (iClafer' & _reference <&> _ref >>= _iType)

-- | Get TMap for a given Clafer by its UID. Nothing for non-reference clafers.
-- can only be called after inheritance resolver
getDrefTMapByUID :: UIDIClaferMap -> UID -> Maybe IType
getDrefTMapByUID    uidIClaferMap'   uid' = case uid' of
  "root"   -> Nothing
  "clafer" -> Nothing
  "noclafer" -> Nothing
  _        -> findIClafer uidIClaferMap' uid' >>= getDrefTMap


hierarchy :: MonadFail m => UIDIClaferMap -> UID -> m [IClafer]
hierarchy uidIClaferMap' uid' = case findIClafer uidIClaferMap' uid' of
      Nothing -> fail $ "TypeSystem.hierarchy: clafer " ++ uid' ++ "not found!"
      Just clafer -> return $ findHierarchy getSuper uidIClaferMap' clafer

hierarchyMap :: MonadFail m => UIDIClaferMap -> (IClafer -> a) -> UID -> m [a]
hierarchyMap uidIClaferMap' f c = case findIClafer uidIClaferMap' c of
      Nothing -> fail $ "TypeSystem.hierarchyMap: clafer " ++ c ++ "not found!"
      Just clafer -> return $ mapHierarchy f getSuper uidIClaferMap' clafer


{- ---------------------------------------
 - Sums, Intersections, and Compositions -
 --------------------------------------- -}

unionType :: IType -> [String]
unionType TString  = [stringType]
unionType TReal    = [realType]
unionType TDecimal = [decimalType]
unionType TDouble  = [doubleType]
unionType TInteger = [integerType]
unionType TBoolean = [booleanType]
unionType (TClafer u) = u
unionType (TUnion types) = concatMap unionType types
unionType (TMap _ ta') = unionType ta'

fromUnionType :: [String] -> Maybe IType
fromUnionType u =
    case nub u of
        ["string"]  -> Just TString
        ["integer"] -> Just TInteger
        ["int"]     -> Just TInteger
        ["decimal"] -> Just TDecimal
        ["double"]  -> Just TDouble
        ["real"]    -> Just TReal
        ["root"]    -> Just rootTClafer
        ["clafer"]  -> Just claferTClafer
        ["noclafer"] -> Just noClaferTClafer
        []          -> Nothing
        u'          -> Just $ TClafer u'

{- | Union the two given types
>>> TString +++ TString
TString

Unions with only one type should be collapsed.
>>> TUnion [TString] +++ TString
TString

>>> TString +++ TInteger
TUnion {_un = [TString,TInteger]}

Integers are decimals, e.g., in `1, 2.5`.
>>> TInteger +++ TDecimal
TDecimal

>>> TString +++ TUnion [TInteger]
TUnion {_un = [TString,TInteger]}

>>> TUnion [TString] +++ TInteger
TUnion {_un = [TString,TInteger]}

>>> TUnion [TString] +++ TUnion[TInteger]
TUnion {_un = [TString,TInteger]}

>>> TUnion [TString] +++ TUnion[TInteger] +++ TInteger +++ TString
TUnion {_un = [TString,TInteger]}

Should return TUnion {_un = [TClafer {_hi = ["Alice","Student","Person"]},TClafer {_hi = ["Bob","Employee","Person"]}]}
>>> tClaferAlice +++ tClaferBob
TClafer {_hi = ["Alice","Student","Person","Bob","Employee"]}

>>> tClaferAlice +++ tClaferAlice
TClafer {_hi = ["Alice","Student","Person"]}

>>> (TClafer {_hi = ["A", "X"]} +++ TClafer {_hi = ["B", "X"]}) +++ TClafer {_hi = ["C", "X"]}
TClafer {_hi = ["A","X","B","C"]}

>>> TClafer {_hi = ["A", "X"]} +++ (TClafer {_hi = ["B", "X"]} +++ TClafer {_hi = ["C", "X"]})
TClafer {_hi = ["A","X","B","C"]}

A dereferenced reference in a union with a value, e.g., `BobPicks ++ 3`, is a union of the targets.
>>> tDrefMapEmplID +++ TInteger
TInteger

>>> TInteger +++ tDrefMapEmplID
TInteger
-}
(+++) :: IType -> IType -> IType
-- noclafer, the empty set, adds nothing
TClafer ["noclafer"] +++ t2         = t2
t1              +++ TClafer ["noclafer"] = t1
TBoolean        +++ TBoolean        = TBoolean
TString         +++ TString         = TString
TReal           +++ TReal           = TReal
TDecimal        +++ TDecimal        = TDecimal
TDecimal        +++ TInteger        = TDecimal
TInteger        +++ TDecimal        = TDecimal
TDouble         +++ TDouble         = TDouble
TInteger        +++ TInteger        = TInteger
t1@(TClafer u1) +++ t2@(TClafer u2) = if t1 == t2
                                      then t1
                                      else TClafer $ nub $ u1 ++ u2  -- should be TUnion [t1,t2]
(TMap so1 ta1)  +++ (TMap so2 ta2)  = TMap (so1 +++ so2) (ta1 +++ ta2)
(TMap _ ta1)    +++ t2              = ta1 +++ t2
t1              +++ (TMap _ ta2)    = t1 +++ ta2
(TUnion un1)    +++ (TUnion un2)    = collapseUnion (TUnion $ nub $ un1 ++ un2)
(TUnion un1)    +++ t2              = collapseUnion (TUnion $ nub $ un1 ++ [t2])
t1              +++ (TUnion un2)    = collapseUnion (TUnion $ nub $ t1:un2)
t1              +++ t2              = if t1 == t2
                                      then t1
                                      else TUnion [t1, t2]

collapseUnion :: IType    -> IType
collapseUnion (TUnion [t]) = t
collapseUnion t            = t

-- original version
-- (+++) :: IType -> IType -> IType
-- t1 +++ t2 = fromJust $ fromUnionType $ unionType t1 ++ unionType t2

{- | Intersection of two types.
>>> runMaybeT $ intersection undefined TString TString
Just (Just TString)

>>> runMaybeT $ intersection undefined TInteger TString
Just Nothing

>>> runMaybeT $ intersection undefined TInteger TReal
Just (Just TReal)

>>> runMaybeT $ intersection undefined tDrefMapDOB TInteger
Just (Just TInteger)

Cannot assign a TReal to a map to TInteger
>>> runMaybeT $ intersection undefined tDrefMapDOB TReal
Just Nothing

Cannot assign a TReal to a map to TInteger
>>> runMaybeT $ intersection undefined TReal tDrefMapDOB
Just Nothing

Integers are decimals.
>>> runMaybeT $ intersection undefined TInteger TDecimal
Just (Just TDecimal)

A decimal and a double have only real in common: 0.1 is not a double.
>>> runMaybeT $ intersection undefined TDecimal TDouble
Just (Just TReal)

runMaybeT $ intersection undefined TClafer {_hi = ["A","X","B","C"]} TClafer {_hi = ["X"]}
Just (Just TClafer {_hi = ["X"]})
-}

intersection :: MonadFail m => UIDIClaferMap -> IType -> IType -> m (Maybe IType)
intersection _              TBoolean        TBoolean      = return $ Just TBoolean
intersection _              TString         TString       = return $ Just TString
intersection _              TReal           TReal         = return $ Just TReal
intersection _              TReal           TDouble       = return $ Just TReal
intersection _              TDouble         TReal         = return $ Just TReal
intersection _              TReal           TInteger      = return $ Just TReal
intersection _              TInteger        TReal         = return $ Just TReal
intersection _              TDecimal        TDecimal      = return $ Just TDecimal
intersection _              TDecimal        TInteger      = return $ Just TDecimal
intersection _              TInteger        TDecimal      = return $ Just TDecimal
intersection _              TDecimal        TReal         = return $ Just TReal
intersection _              TReal           TDecimal      = return $ Just TReal
intersection _              TDecimal        TDouble       = return $ Just TReal
intersection _              TDouble         TDecimal      = return $ Just TReal
intersection _              TDouble         TDouble       = return $ Just TDouble
intersection _              TDouble         TInteger      = return $ Just TDouble
intersection _              TInteger        TDouble       = return $ Just TDouble
intersection _              TInteger        TInteger      = return $ Just TInteger
intersection _              t               (TClafer ["clafer"]) = return $ Just t
intersection _              (TClafer ["clafer"]) t               = return $ Just t
-- noclafer, the empty set, is in every set of clafers
intersection _              t@(TClafer ["noclafer"]) (TClafer _) = return $ Just t
intersection _              (TClafer _) t@(TClafer ["noclafer"]) = return $ Just t
intersection _              t@(TClafer ["noclafer"]) (TUnion _)  = return $ Just t
intersection _              (TUnion _) t@(TClafer ["noclafer"])  = return $ Just t
intersection uidIClaferMap' (TUnion t1s)    t2@(TClafer _) = do
  t1s' <- mapM (intersection uidIClaferMap' t2) t1s
  return $ case catMaybes t1s' of
    [] -> Nothing
    [t] -> Just t
    t1s'' -> Just $ TUnion t1s''
intersection uidIClaferMap' t1@(TClafer _)  (TUnion t2s) = do
  t2s' <- mapM (intersection uidIClaferMap' t1) t2s
  return $ case catMaybes t2s' of
    [] -> Nothing
    [t] -> Just t
    t2s'' -> Just $ TUnion t2s''
intersection uidIClaferMap' t@(TClafer ut1) (TClafer ut2) = if ut1 == ut2
  then return $ Just t
  else do
    h1 <- mapM (hierarchyMap uidIClaferMap' _uid) ut1
    h2 <- mapM (hierarchyMap uidIClaferMap' _uid) ut2
    return $ fromUnionType $ catMaybes [contains (head u1) u2 `mplus` contains (head u2) u1 | u1 <- h1, u2 <- h2 ]
  where
  contains i is = if i `elem` is then Just i else Nothing
intersection uidIClaferMap' (TMap _ ta1) (TMap _ ta2) = intersection uidIClaferMap' ta1 ta2
intersection uidIClaferMap' (TMap _ ta1) ot2          = do
  coercedType <- intersection uidIClaferMap' ta1 ot2
  -- that means ot2 was coerced to ta1, so it's safe
  return $ if Just ta1 == coercedType then coercedType else Nothing
intersection uidIClaferMap' ot1          (TMap _ ta2) = do
  coercedType <- intersection uidIClaferMap' ot1 ta2
  -- that means ot2 was coerced to ta1, so it's safe
  return $ if Just ta2 == coercedType then coercedType else Nothing
intersection _              _            _            = do
  -- traceM $ "(DEBUG) TypeSystem.intersection: cannot intersect incompatible types: '"
  --      ++ show t1
  --      ++ "'' and '"
  --      ++ show t2
  --      ++ "'"
  return Nothing

-- old version
-- intersection :: Monad m => UIDIClaferMap -> IType -> IType -> m (Maybe IType)
-- intersection uidIClaferMap' t1 t2 = do
--   h1 <- (mapM (hierarchyMap uidIClaferMap' _uid) $ unionType t1)
--   h2 <- (mapM (hierarchyMap uidIClaferMap' _uid) $ unionType t2)
--   return $ fromUnionType $ catMaybes [contains (head u1) u2 `mplus` contains (head u2) u1 | u1 <- h1, u2 <- h2 ]
--   where
--   contains i is = if i `elem` is then Just i else Nothing

-- | This function is similar to 'intersection', but takes into account more ancestors to be able to combine
-- clafers of different types, but with a common ancestor:
-- Inputs:
-- t1 is of type B
-- t2 is of type C
-- B : A
-- C : A
-- Outputs:
-- the resulting type is: A, and the type combination is valid
getIfThenElseType :: MonadFail m => UIDIClaferMap -> IType -> IType -> m (Maybe IType)
getIfThenElseType _              TBoolean        TBoolean      = return $ Just TBoolean
getIfThenElseType _              TString         TString       = return $ Just TString
getIfThenElseType _              TReal           TReal         = return $ Just TReal
getIfThenElseType _              TReal           TDouble       = return $ Just TReal
getIfThenElseType _              TDouble         TReal         = return $ Just TReal
getIfThenElseType _              TReal           TInteger      = return $ Just TReal
getIfThenElseType _              TInteger        TReal         = return $ Just TReal
getIfThenElseType _              TDecimal        TDecimal      = return $ Just TDecimal
getIfThenElseType _              TDecimal        TInteger      = return $ Just TDecimal
getIfThenElseType _              TInteger        TDecimal      = return $ Just TDecimal
getIfThenElseType _              TDecimal        TReal         = return $ Just TReal
getIfThenElseType _              TReal           TDecimal      = return $ Just TReal
getIfThenElseType _              TDecimal        TDouble       = return $ Just TReal
getIfThenElseType _              TDouble         TDecimal      = return $ Just TReal
getIfThenElseType _              TDouble         TDouble       = return $ Just TDouble
getIfThenElseType _              TDouble         TInteger      = return $ Just TDouble
getIfThenElseType _              TInteger        TDouble       = return $ Just TDouble
getIfThenElseType _              TInteger        TInteger      = return $ Just TInteger
-- noclafer, the empty set, as a branch: the type of the other branch, of clafers
getIfThenElseType _              (TClafer ["noclafer"]) t@(TClafer _) = return $ Just t
getIfThenElseType _              t@(TClafer _) (TClafer ["noclafer"]) = return $ Just t
getIfThenElseType _              (TClafer ["noclafer"]) t@(TUnion _)  = return $ Just t
getIfThenElseType _              t@(TUnion _)  (TClafer ["noclafer"]) = return $ Just t
-- Each type of a union must combine with the other branch, e.g., a union of
-- clafers and booleans does not combine with clafers.
getIfThenElseType uidIClaferMap' (TUnion t1s)    t2            = combineAll uidIClaferMap' [ (t1, t2) | t1 <- t1s ]
getIfThenElseType uidIClaferMap' t1              (TUnion t2s)  = combineAll uidIClaferMap' [ (t1, t2) | t2 <- t2s ]
-- A dereferenced reference, e.g., if c then a.dref else b, has the type of its targets.
getIfThenElseType uidIClaferMap' (TMap _ ta1)    t2            = getIfThenElseType uidIClaferMap' ta1 t2
getIfThenElseType uidIClaferMap' t1              (TMap _ ta2)  = getIfThenElseType uidIClaferMap' t1 ta2
getIfThenElseType uidIClaferMap' t@(TClafer ut1) (TClafer ut2) = if ut1 == ut2
  then return $ Just t
  else do
    h1 <- mapM (hierarchyMap uidIClaferMap' _uid) ut1
    h2 <- mapM (hierarchyMap uidIClaferMap' _uid) ut2
    let ut = catMaybes [commonHierarchy u1 u2 | u1 <- h1, u2 <- h2]
    return $ fromUnionType ut
    where
    commonHierarchy :: [UID] -> [UID] -> Maybe UID
    commonHierarchy h1 h2 = commonHierarchy' (reverse h1) (reverse h2) Nothing
    commonHierarchy' (x:xs) (y:ys) accumulator =
      if x == y
      then
        if null xs || null ys
        then Just x
        else commonHierarchy' xs ys $ Just x
      else accumulator
    commonHierarchy' _ _ _ = error "ResolverType.commonHierarchy' expects two non empty lists but was given at least one empty list!" -- Should never happen
getIfThenElseType _ _ _ = return Nothing

-- | The union of the if/then/else types of the pairs, if every pair combines.
combineAll :: MonadFail m => UIDIClaferMap -> [(IType, IType)] -> m (Maybe IType)
combineAll uidIClaferMap' pairs = do
  ts <- mapM (uncurry $ getIfThenElseType uidIClaferMap') pairs
  return $ foldr1 (+++) <$> (nonEmpty' =<< sequence ts)
  where
  nonEmpty' [] = Nothing
  nonEmpty' xs = Just xs


{- | Compute the type of sequential composition of two types
>>> runMaybeT $ composition undefined TString TString
Just Nothing

>>> runMaybeT $ composition undefined TInteger TString
Just Nothing

>>> runMaybeT $ composition undefined TInteger TReal
Just Nothing

>>> runMaybeT $ composition undefined tDrefMapDOB TInteger
Just (Just (TMap {_so = TClafer {_hi = ["DOB"]}, _ta = TInteger}))

Cannot assign a TReal to a map to TInteger, should return [Nothing]
>>> runMaybeT $ composition undefined tDrefMapDOB TReal
Just (Just (TMap {_so = TClafer {_hi = ["DOB"]}, _ta = TReal}))

Cannot assign a TInteger to a map to TInteger
>>> runMaybeT $ composition undefined TInteger tDrefMapDOB
Just Nothing

Cannot assign a TReal to a map to TInteger
>>> runMaybeT $ composition undefined TReal tDrefMapDOB
Just Nothing

>>> runMaybeT $ composition undefined tDrefMapDOB (TMap TReal TString)
Just (Just (TMap {_so = TClafer {_hi = ["DOB"]}, _ta = TString}))

The following should return [Nothing]
>>> runMaybeT $ composition undefined (TMap TString TReal) (TMap TInteger TString)
Just (Just (TMap {_so = TString, _ta = TString}))
-}
composition :: MonadFail m => UIDIClaferMap -> IType -> IType -> m (Maybe IType)
composition uidIClaferMap' (TMap so1 ta1) (TMap so2 ta2) = do
    -- check whether we can compose?
    _ <- intersection uidIClaferMap' ta1 so2
    return $ Just $ TMap so1 ta2
composition uidIClaferMap' ot1          (TMap so2 ta2) = do
    ot1' <- intersection uidIClaferMap' ot1 so2
    return $ TMap <$> ot1' <*> Just ta2
composition uidIClaferMap' (TMap so1 ta1) ot2          = do
    ot2' <- intersection uidIClaferMap' ta1 ot2
    return $ TMap so1 <$> ot2'
composition _              _            _            = do
  -- traceM $ "(DEBUG) ResolverType.composition: cannot compose incompatible types: '"
  --      ++ show t1
  --      ++ "'' and '"
  --      ++ show t2
  --      ++ "'"
  return Nothing

addHierarchy :: UIDIClaferMap -> IType           -> IType
addHierarchy    uidIClaferMap'   (TClafer [uid']) = TClafer $ mapHierarchy _uid getSuper uidIClaferMap' $ fromJust $ findIClafer uidIClaferMap' uid'
addHierarchy    uidIClaferMap'   (TMap so' ta')   = TMap (addHierarchy uidIClaferMap' so') (addHierarchy uidIClaferMap' ta')
addHierarchy    uidIClaferMap'   (TUnion un')     = TUnion $ map (addHierarchy uidIClaferMap') un'
addHierarchy    _                x                = x

closure :: MonadFail m => UIDIClaferMap -> [String] -> m [String]
closure uidIClaferMap' ut = concat `liftM` mapM (hierarchyMap uidIClaferMap' _uid) ut

getTMaps :: UIDIClaferMap -> IType        -> [IType]
getTMaps    uidIClaferMap'   (TClafer hi') = mapMaybe (getDrefTMapByUID uidIClaferMap') hi'
getTMaps    uidIClaferMap'   (TMap _ ta')  = getTMaps uidIClaferMap' ta'
getTMaps    uidIClaferMap'   (TUnion un')  = concatMap (getTMaps uidIClaferMap') un'
getTMaps    _                _             = []

getTClafers :: UIDIClaferMap -> IType          -> [IType]
getTClafers    uidIClaferMap'   (TClafer hi')   = mapMaybe (getTClaferByUID uidIClaferMap') hi'
getTClafers    uidIClaferMap'   (TMap _ ta')    = getTClafers uidIClaferMap' ta'
getTClafers    uidIClaferMap'   (TUnion un')    = concatMap (getTClafers uidIClaferMap') un'
getTClafers    _                _               = []


{- Coersions
>>> coerce tDrefMapDOB tDrefMapDOB
TInteger
>>> coerce tDrefMapDOB TInteger
TInteger
>>> coerce tDrefMapDOB tDrefMapDOB
TInteger
>>> coerce (TUnion [TInteger, TReal]) TInteger
TReal

>>> coerce TInteger TDecimal
TDecimal

>>> coerce TDecimal TDouble
TReal
-}

coerce :: IType -> IType -> IType
-- basic coersions
coerce TReal TReal       = TReal
coerce TReal TInteger    = TReal
coerce TInteger TReal    = TReal
coerce TReal TDouble     = TReal
coerce TDouble TReal     = TReal
coerce TDecimal TDecimal = TDecimal
coerce TDecimal TInteger = TDecimal
coerce TInteger TDecimal = TDecimal
coerce TDecimal TReal    = TReal
coerce TReal TDecimal    = TReal
coerce TDecimal TDouble  = TReal
coerce TDouble TDecimal  = TReal
coerce TDouble TDouble   = TDouble
coerce TDouble TInteger  = TDouble
coerce TInteger TDouble  = TDouble
coerce TInteger TInteger = TInteger
-- reduce complex types to simple ones
coerce (TMap _ t1) (TMap _ t2) = coerce t1 t2
coerce (TMap _ t1) t2          = coerce t1 t2
coerce t1          (TMap _ t2) = coerce t1 t2
-- unions of numeric types (see 'allNumeric')
coerce (TUnion un1) t2         = coerce (foldr1 coerce un1) t2
coerce t1          (TUnion un2) = coerce t1 (foldr1 coerce un2)
coerce x y = error $ "TypeSystem.coerce: Cannot coerce not numeric: " ++ show x ++ " and " ++ show y


{- | Return the type if it's possible to coerce the right type

coerceRight TString TInteger
Nothing

>>> coerceRight TInteger TInteger
Just TInteger

>>> coerceRight TDouble TInteger
Just TDouble

>>> coerceRight TReal TDouble
Just TReal

>>> coerceRight TInteger TDouble
Nothing

>>> coerceRight TDouble TReal
Nothing
-}
coerceRight :: IType -> IType -> Maybe IType
coerceRight    lt       rt     = let
    coercedRType = coerce lt rt
  in
    if lt == coercedRType then Just lt else Nothing

{- Note about intersections and unions

Refinement Intersections
========================

http://cstheory.stackexchange.com/questions/20536/what-are-the-practical-issues-with-intersection-and-union-types
"the intersection/union of two types can be formed only if they refine the same archetype"

In Clafer, that means that for
abstract Person
abstract Student : Person
Alice : Student   -- AT = TClafer [ Alice, Student, Person ]
Bob : Person      -- BT = TClafer [ Bob, Person ]

then

AT +++ BT = TClafer [ Person ]
AT *** BT = TClafer [ Person ]


Unrestricted Intersections
==========================

http://www.cs.cmu.edu/~joshuad/papers/intcomp/Dunfield12_elaboration.pdf

Subtyping Union Types
http://www.pps.univ-paris-diderot.fr/~vouillon/publi/subtyping-csl.pdf
-}
