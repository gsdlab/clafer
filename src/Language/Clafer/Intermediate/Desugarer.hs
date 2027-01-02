{-# LANGUAGE RankNTypes #-}
{-
 Copyright (C) 2012-2017 Kacper Bak, Jimmy Liang, Michal Antkiewicz, Paulius Juodisius <http://gsd.uwaterloo.ca>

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
{- | Transforms an Abstract Syntax Tree (AST) from "Language.Clafer.Front.AbsClafer"
into Intermediate representation (IR) from "Language.Clafer.Intermediate.Intclafer" of a Clafer model.
-}
module Language.Clafer.Intermediate.Desugarer where

import Control.Lens (transformOf)
import Data.Data.Lens (uniplate)
import Data.List (nub)
import Data.Maybe (fromMaybe, mapMaybe)
import Numeric (showEFloat, showFFloat)
import Prelude hiding ((||))
import Language.Clafer.Common
import Language.Clafer.Front.AbsClafer as AbsClafer
import Language.Clafer.Intermediate.Intclafer as IntClafer

-- | Transform the AST into the intermediate representation (IR). In a dynamic model, the
--   enumerations are final, so that their literals do not change over time, and an initializer
--   @:=@ gives the initial value of a reference (see 'desugarInit').
desugarModule :: Maybe String -> Module -> IModule
desugarModule mURL (Module _ declarations) = if isDynamicModule staticModule
  then desugarWith True
  else staticModule
  where
    -- neither the non-final enumerations nor the initializers make a model dynamic
    staticModule = desugarWith False
    desugarWith dynamic' = IModule
      (fromMaybe "" mURL)
      (declarations >>= desugarTopDeclaration dynamic')

-- | A declaration; the clafers of an enumeration are marked as such, so that the explicit model
--   keeps the enumeration ('_enum').
desugarTopDeclaration :: Bool -> Declaration -> [IElement]
desugarTopDeclaration dynamic' decl@EnumDecl{} = map markEnum $ desugarEnums dynamic' decl >>= desugarDeclaration dynamic'
  where
  markEnum (IEClafer c) = IEClafer c{_modifiers = (_modifiers c){_enum = True}}
  markEnum e = e
desugarTopDeclaration dynamic' decl = desugarDeclaration dynamic' decl

sugarModule :: IModule -> Module
sugarModule x = Module noSpan $ map sugarDeclaration $ _mDecls x -- (fragments x >>= mDecls)

-- | desugars enumeration to abstract and global singleton features; the abstract clafer is
--   final if requested, and its literals inherit the finality
desugarEnums :: Bool -> Declaration -> [Declaration]
desugarEnums finalEnum (EnumDecl (Span p1 p2) id' enumids) = absEnum : map mkEnum enumids
    where
    p2' = case enumids of
      -- the abstract enum clafer should end before the first literal begins
      ((EnumIdIdent (Span (Pos y' x') _) _):_) -> Pos y' (x'-3) -- cutting the ' = '
      [] -> p2 -- should never happen - cannot have enum without any literals. Return the original end pos.
    oneToOne pos' = (CardInterval noSpan $
                  NCard noSpan (PosInteger (pos', "1")) (ExIntegerNum noSpan $ PosInteger (pos', "1")))
    absEnum = let
        s1 = Span p1 p2'
      in
        ElementDecl s1 $
          Subclafer s1 $
            Clafer s1 (Abstract s1) [ Final s1 | finalEnum ] (GCardEmpty s1) id' (SuperEmpty s1) (ReferenceEmpty s1) (CardEmpty s1) (InitEmpty s1) (TransitionEmpty s1) (ElementsList s1 [])
    mkEnum (EnumIdIdent s2 eId) = -- each concrete clafer must fit within the original span of the literal
      ElementDecl s2 $
        Subclafer s2 $
          Clafer s2 (AbstractEmpty s2) [] (GCardEmpty s2) eId ((SuperSome s2) (ClaferId s2 $ Path s2 [ModIdIdent s2 id'])) (ReferenceEmpty s2) (oneToOne (0, 0)) (InitEmpty s2) (TransitionEmpty s2) (ElementsList s2 [])
desugarEnums _ x = [x]


-- | The first argument tells whether the model is dynamic.
desugarDeclaration :: Bool -> Declaration -> [IElement]
desugarDeclaration dynamic' (ElementDecl _ element) = desugarElement dynamic' element
desugarDeclaration _ _ = error "Desugarer.desugarDeclaration: enum declarations should have already been converted to clafers. BUG."


sugarDeclaration :: IElement -> Declaration
sugarDeclaration (IEClafer clafer) = ElementDecl (_cinPos clafer) $ Subclafer (_cinPos clafer) $ sugarClafer clafer
sugarDeclaration (IEConstraint True constraint) =
      ElementDecl (_inPos constraint) $ Subconstraint (_inPos constraint) $ sugarConstraint constraint
sugarDeclaration  (IEConstraint False assertion) =
      ElementDecl (_inPos assertion) $ SubAssertion (_inPos assertion) $ sugarAssertion assertion
sugarDeclaration  (IEGoal isMaximize' goal) = ElementDecl (_inPos goal) $ Subgoal (_inPos goal) $ sugarGoal goal isMaximize'
sugarDeclaration  (IEInitializer _ _ _ pexp) = error $ "Desugarer.sugarDeclaration: an initializer outside a clafer at " ++ show (_inPos pexp)


desugarClafer :: Bool -> Clafer -> [IElement]
-- Normalize before recognizing a constant initializer, including nested set targets.
desugarClafer dynamic' (Clafer s a tm g n su ref c i t es)
  | normalized /= ref = desugarClafer dynamic' (Clafer s a tm g n su normalized c i t es)
  where
    normalized = case ref of
      ReferenceSet p e -> ReferenceSet p $ foldReferenceTarget e
      ReferenceBag p e -> ReferenceBag p $ foldReferenceTarget e
      _ -> ref
-- A reference to a constant, e.g., `-> 1`, is a reference to its type with
-- the constant as the value: `-> integer = 1`.
desugarClafer dynamic' (Clafer s abstract' tmods gcrd' id' super' reference' crd' (InitEmpty si) trans' elements')
  | Just (typeReference, constant') <- referenceToConstant reference' =
    desugarClafer dynamic' (Clafer s abstract' tmods gcrd' id' super' typeReference crd' (InitSome si (InitConstant si) constant') trans' elements')
desugarClafer dynamic' claf@(Clafer s abstract' tmods gcrd' id' super' reference' crd' init' trans' elements') =
  case (super', reference') of
    (SuperSome ss setExp, ReferenceEmpty _) -> if isPrimitiveSuper setExp
      then desugarClafer' dynamic' (Clafer s abstract' tmods gcrd' id' (SuperEmpty s) (ReferenceSet ss setExp) crd' init' trans' elements')
      else desugarClafer' dynamic' claf
    (SuperSome _ setExp, ReferenceSet _ _) -> if isPrimitiveSuper setExp
      then error "Desugarer: cannot rewrite : with primitive type into -> because a reference is also present. Using : with primitive types is discouraged."
      else desugarClafer' dynamic' claf
    (SuperSome _ setExp, ReferenceBag _ _) -> if isPrimitiveSuper setExp
      then error "Desugarer: cannot rewrite : with primitive type into -> because a reference is also present. Using : with primitive types is discouraged."
      else desugarClafer' dynamic' claf
    _ -> desugarClafer' dynamic' claf

-- | For a reference to a constant, the reference to the constant's type, and the constant.
referenceToConstant :: Reference -> Maybe (Reference, Exp)
referenceToConstant (ReferenceSet s e) = (\t -> (ReferenceSet s t, e)) <$> constantType e
referenceToConstant (ReferenceBag s e) = (\t -> (ReferenceBag s t, e)) <$> constantType e
referenceToConstant _                  = Nothing

-- | The type of a constant, as a reference target.
constantType :: Exp -> Maybe Exp
constantType e = typeExp <$> case e of
    EInt _ _               -> Just integerType
    EDouble _ _            -> Just doubleType
    EReal _ _              -> Just decimalType
    EStr _ _               -> Just stringType
    EMinExp _ (EInt _ _)   -> Just integerType
    EMinExp _ (EDouble _ _) -> Just doubleType
    EMinExp _ (EReal _ _)  -> Just decimalType
    _                      -> Nothing
  where
    s = getSpan e
    typeExp t = ClaferId s (Path s [ModIdIdent s (mkIdent t)])

desugarClafer' :: Bool -> Clafer -> [IElement]
desugarClafer' dynamic' claf'@(Clafer s' abstract' tmods' gcrd' id' super' reference' crd' init' _ elements')
  =  [(IEClafer $ IClafer s' iClaferModifiers (desugarGCard gcrd') (transIdent id')
                          "" "" (desugarSuper super') (desugarReference tmods' reference')
                          crd'' (0, -1)
                          elements'' Nothing)]
  where
    iClaferModifiers = desugarModifiers abstract' tmods' reference'
    crd'' = desugarCard crd'
    ownInit = desugarInit crd'' id' init'
    -- the transition of a clafer is a constraint of the clafer, whose obligations last as long
    -- as its parent, e.g., `on --> off` takes the traffic light from on to off
    elements'' = desugarElements dynamic' elements' ++ desugarClaferTrans claf' ++ ownInit

desugarModifiers :: Abstract -> [TempModifier] -> Reference -> IClaferModifiers
desugarModifiers    abstract'    tmods           reference' =
  IClaferModifiers (desugarAbstract abstract') (desugarInitiality tmods) (desugarFinality tmods) inherited False
  where
  -- finalref or finaltarget of a clafer that inherits its reference, e.g., `finalref motor : engine`
  inherited = case reference' of
    ReferenceEmpty _ -> desugarRefModifiers [ m | m <- tmods, isRefMod m ]
    _ -> []
  isRefMod (AbsClafer.FinalRef _) = True
  isRefMod (AbsClafer.FinalTarget _) = True
  isRefMod _ = False

sugarModifier :: IClaferModifiers -> [TempModifier]
sugarModifier modifiers' =
  (if _initial modifiers' then [Initial noSpan] else [])
  ++
  (if _final modifiers' then [Final noSpan] else [])
  ++
  concatMap sugarRefModifier (_finalReferences modifiers')
  where
  sugarRefModifier m = case m of
     IntClafer.FinalRef -> [AbsClafer.FinalRef noSpan]
     IntClafer.FinalTarget -> [AbsClafer.FinalTarget noSpan]
     _ -> []


-- Only names and paths can denote primitive supers; other expressions are
-- diagnosed by the inheritance resolver, with their original source position.
isPrimitiveSuper :: Exp -> Bool
isPrimitiveSuper (ClaferId _ (Path _ [ModIdIdent _ ident])) = isPrimitive $ transIdent ident
isPrimitiveSuper (EJoin _ _ right) = isPrimitiveSuper right
isPrimitiveSuper _ = False

-- Adapted from Frank Zeyda's Sigil-Logic/clafer fixes a13f1a4 and 08cf2c5.
-- Fold declarations only. Integer division/remainder truncate toward zero;
-- decimal and double arithmetic retain their normal runtime semantics.
foldReferenceTarget :: Exp -> Exp
foldReferenceTarget = transformOf uniplate foldNode
  where
    foldNode (EMinExp s (EInt _ n)) = integer s $ negate (mkInteger n)
    foldNode (EMinExp s (EDouble _ (PosDouble (p, n)))) = EDouble s $ PosDouble (p, sign n)
    foldNode (EMinExp s (EReal _ (PosReal (p, n)))) = EReal s $ PosReal (p, sign n)
    foldNode e = case e of
      EAdd s (EInt _ a) (EInt _ b) -> binary s (+) a b
      ESub s (EInt _ a) (EInt _ b) -> binary s (-) a b
      EMul s (EInt _ a) (EInt _ b) -> binary s (*) a b
      EDiv s (EInt _ a) (EInt _ b) | (mkInteger b :: Integer) /= 0 -> binary s quot a b
      ERem s (EInt _ a) (EInt _ b) | (mkInteger b :: Integer) /= 0 -> binary s rem a b
      _ -> e
    integer s n = EInt s $ PosInteger ((0, 0), show (n :: Integer))
    binary s op a b = integer s $ op (mkInteger a) (mkInteger b)
    sign ('-' : n) = n
    sign n = '-' : n

sugarClafer :: IClafer -> Clafer
sugarClafer (IClafer s modifiers' gcard' _ uid' _ super' reference' crd' _ elements' _) =
    Clafer s (sugarAbstract $ _abstract modifiers') (sugarModifier modifiers') (sugarGCard gcard') (mkIdent uid')
      (sugarSuper super') (sugarReference reference') (sugarCard crd') init' (TransitionEmpty s) (sugarElements elements')
  where
    -- the initializer, with the value of its equation x = e
    init' = case [ (k, setInit, clk, e) | IEInitializer k setInit clk PExp{_exp = IFunExp _ [_, e]} <- elements' ] of
      (k, setInit, clk, e) : _ -> InitSome s (initHow k setInit clk) (sugarExp e)
      [] -> InitEmpty s
    initHow True _ _ = InitConstant s
    initHow False _ False = InitDefault s
    initHow False False True = InitEach s
    initHow False True True = InitTogether s

desugarSuper :: Super -> Maybe PExp
desugarSuper (SuperEmpty _) = Nothing
desugarSuper (SuperSome _ (ClaferId _ (Path _ [ (ModIdIdent _ (PosIdent (_, "clafer"))) ] ))) = Nothing
desugarSuper (SuperSome _ setexp) = Just $ desugarExp setexp

desugarReference :: [TempModifier] -> Reference -> Maybe IReference
desugarReference _ (ReferenceEmpty _) = Nothing
desugarReference mods (ReferenceSet _ setexp) = Just $ IReference True (desugarRefModifiers mods) $ desugarExp setexp
desugarReference mods (ReferenceBag _ setexp) = Just $ IReference False (desugarRefModifiers mods) $ desugarExp setexp

-- | The modifiers of the reference, e.g., `final` in `initial final x -> T`, and both in
--   `finalref finaltarget x -> T`, each once
desugarRefModifiers :: [TempModifier] -> [IReferenceModifier]
desugarRefModifiers mods = nub $ mapMaybe refModifier mods
  where
  refModifier modi = case modi of
    Final _ -> Just FinalRefTarget
    AbsClafer.FinalRef _ -> Just IntClafer.FinalRef
    AbsClafer.FinalTarget _ -> Just IntClafer.FinalTarget
    _ -> Nothing

-- | The initializer of the clafer @x@, kept as written (see 'IEInitializer'): @x -> T = e@ or
--   @x -> T := e@ is the equation @x = e@, which the name resolver and the type checker treat as a
--   constraint of the parent, where @e@ is written. The clock of @:=@ is the written one, @:= each e@
--   (each instance at its birth) or @:= together e@ (all the instances under a parent at its birth;
--   gsdlab/clafer-semantics#194); without one, whether it is a set initializer depends on
--   the multiplicity written for @x@, which is known only here: an abstract clafer has none, and
--   its default (@0..*@) is not a written @*@ (gsdlab/clafer-semantics#170). The backends give it
--   its meaning ("Language.Clafer.Intermediate.Initializers").
desugarInit :: Maybe Interval -> PosIdent -> Init -> [IElement]
desugarInit _ _ (InitEmpty _) = []
desugarInit crd id' (InitSome s inithow exp') =
    [ IEInitializer (isConstant' inithow) setInit explicitClock $ pExpDefPid s $ IFunExp iEq [cId, desugarExp exp'] ]
  where
    isConstant' (InitConstant _) = True
    isConstant' _ = False
    explicitClock = case inithow of
      InitEach _ -> True
      InitTogether _ -> True
      _ -> False
    -- the written clock, or more than one instance of x under a parent instance
    setInit = case inithow of
      InitEach _ -> False
      InitTogether _ -> True
      _ -> case crd of
        Just (_, ex) -> ex `notElem` [0, 1]  -- -1 is *, unbounded
        Nothing -> False
    cId :: PExp
    cId = mkPLClaferId (getSpan id') (snd $ getIdent id') False NoBind
    getIdent (PosIdent y) = y


desugarClaferTrans :: Clafer -> [IElement]
desugarClaferTrans (Clafer _ _ _ _ name _ _ _ _ trans _) =
  case trans of
      TransitionEmpty _ -> []
      -- the constraint spans the clafer's name and its transition, e.g., green --> yellow; its
      -- source is the instance of the clafer
      Transition s arrow e -> let s' = getSpan name >- s in [IEConstraint True (desugarExp $ TransitionExp s' (mkClaferIdExp s' thisIdent) arrow e)]

-- | A transition, which the IR keeps; "Language.Clafer.Intermediate.Core" gives its meaning.
--   The arguments are the source, the guard, if any, and the target, which is a transition
--   again in a chain, e.g., @a --> b --> c@. A transition @-->>@ whose source is not @this@ also
--   has @this@, the context instance, which lasts with the source until the target holds.
desugarTransition :: Span -> Exp -> TransArrow -> Exp -> IExp
desugarTransition s e1 arrow e2 = case arrow of
    NextTransArrow _ -> dop iTrans [e1, e2]
    GuardedNextTransArrow _ (TransGuard _ g) -> dop iTransGuarded [e1, g, e2]
    SyncTransArrow _ -> dop iTransSync $ [e1, e2] ++ this'
    GuardedSyncTransArrow _ (TransGuard _ g) -> dop iTransSyncGuarded $ [e1, g, e2] ++ this'
  where
    dop = desugarOp desugarExp
    this' = [ mkClaferIdExp s thisIdent | not (isThis e1) ]
    isThis (ClaferId _ (Path _ [ModIdIdent _ i])) = transIdent i == thisIdent
    -- the explicit model writes the source as a formula, @some this@
    isThis (EQuantExp _ (QuantSome _) e) = isThis e
    isThis _ = False

-- | A behavioral pattern, which the IR keeps ('patternOp'); "Language.Clafer.Intermediate.Core"
--   gives its meaning.
desugarPattern :: String -> [Exp] -> PatternScope -> IExp
desugarPattern kind args scope = desugarOp desugarExp (patternOp kind scopeName) (args ++ scopeArgs)
  where
    (scopeName, scopeArgs) = case scope of
      PatScopeEmpty _ -> ("", [])
      PatScopeBefore _ r -> ("before", [r])
      PatScopeAfter _ q -> ("after", [q])
      PatScopeBetweenAnd _ q r -> ("between", [q, r])
      PatScopeAfterUntil _ q r -> ("after until", [q, r])


desugarFinality :: [TempModifier] -> Bool
desugarFinality mods = any isFinalMod mods
  where
    isFinalMod (Final _) = True
    isFinalMod _ = False

desugarInitiality :: [TempModifier] -> Bool
desugarInitiality mods = any isInitialMod mods
  where
    isInitialMod (Initial _) = True
    isInitialMod _ = False


desugarName :: Name -> IExp
desugarName (Path _ path) =
      IClaferId (concatMap ((++ modSep).desugarModId) (init path))
                (desugarModId $ last path) True NoBind

desugarModId :: ModId -> Result
desugarModId (ModIdIdent _ id') = transIdent id'

sugarModId :: String -> ModId
sugarModId modid = ModIdIdent noSpan $ mkIdent modid

sugarSuper :: Maybe PExp -> Super
sugarSuper Nothing = SuperEmpty noSpan
sugarSuper (Just pexp') = SuperSome noSpan (sugarExp pexp')

sugarReference :: Maybe IReference -> Reference
sugarReference Nothing = ReferenceEmpty noSpan
sugarReference (Just (IReference True  _ pexp')) = ReferenceSet noSpan (sugarExp pexp')
sugarReference (Just (IReference False _ pexp')) = ReferenceBag noSpan (sugarExp pexp')

desugarConstraint :: Constraint -> PExp
desugarConstraint (Constraint _ exps') = desugarPath $ desugarExp $
    (if length exps' > 1 then foldl1 (EAnd noSpan) else head) exps'

desugarAssertion :: Assertion -> PExp
desugarAssertion (Assertion _ exps') = desugarPath $ desugarExp $
    (if length exps' > 1 then foldl1 (EAnd noSpan) else head) exps'

desugarGoal :: Goal -> IElement
desugarGoal (GoalMinimize s [exp'])      = mkMinimizeMaximizePExp False s exp'
desugarGoal (GoalMinDeprecated s [exp']) = mkMinimizeMaximizePExp False s exp'
desugarGoal (GoalMaximize s [exp'])      = mkMinimizeMaximizePExp True  s exp'
desugarGoal (GoalMaxDeprecated s [exp']) = mkMinimizeMaximizePExp True  s exp'
desugarGoal goal                         = error $ "Desugarer.desugarGoal: malformed objective:\n" ++ show goal

mkMinimizeMaximizePExp :: Bool     -> Span -> Exp -> IElement
mkMinimizeMaximizePExp    isMaximize' s       exp' =
  IEGoal isMaximize' $ desugarPath $ PExp Nothing "" s $ IFunExp (if isMaximize' then iMaximize else iMinimize) [desugarExp exp']

sugarConstraint :: PExp -> Constraint
sugarConstraint pexp = Constraint (_inPos pexp)  [sugarExp pexp]

sugarAssertion :: PExp -> Assertion
sugarAssertion pexp = Assertion (_inPos pexp) [sugarExp pexp]

sugarGoal :: PExp -> Bool -> Goal
sugarGoal PExp{_exp=IFunExp _ [pexp]} True  = GoalMaximize (_inPos pexp) [sugarExp pexp]
sugarGoal PExp{_exp=IFunExp _ [pexp]} False = GoalMinimize (_inPos pexp) [sugarExp pexp]
sugarGoal goal                        _     = error $ "Desugarer.sugarGoal: malformed objective:\n" ++ show goal

desugarAbstract :: Abstract -> Bool
desugarAbstract (AbstractEmpty _) = False
desugarAbstract (Abstract _) = True


sugarAbstract :: Bool -> Abstract
sugarAbstract False = AbstractEmpty noSpan
sugarAbstract True = Abstract noSpan


desugarElements :: Bool -> Elements -> [IElement]
desugarElements _ (ElementsEmpty _) = []
desugarElements dynamic' (ElementsList _ es)  = es >>= desugarElement dynamic'


sugarElements :: [IElement] -> Elements
sugarElements x = ElementsList noSpan $ map sugarElement [ e | e <- x, not (isInitializer e) ]
  where
  isInitializer IEInitializer{} = True
  isInitializer _ = False


desugarElement :: Bool -> Element -> [IElement]
desugarElement dynamic' x = case x of
  Subclafer _ claf  -> (desugarClafer dynamic' claf)
  ClaferUse s name crd es  -> desugarClafer dynamic' $ Clafer s
      (AbstractEmpty s) [] (GCardEmpty s) (mkIdent $ _sident $ desugarName name)
      (SuperSome s (ClaferId s name)) (ReferenceEmpty s) crd (InitEmpty s) (TransitionEmpty s) es
  Subconstraint _ constraint  ->
      [IEConstraint True $ desugarConstraint constraint]
  SubAssertion _ assertion ->
      [IEConstraint False $ desugarAssertion assertion]
  Subgoal _ goal -> [desugarGoal goal]


sugarElement :: IElement -> Element
sugarElement x = case x of
  IEClafer claf  -> Subclafer noSpan $ sugarClafer claf
  IEConstraint True constraint -> Subconstraint noSpan $ sugarConstraint constraint
  IEConstraint False assertion -> SubAssertion noSpan $ sugarAssertion assertion
  IEGoal isMaximize' goal -> Subgoal noSpan $ sugarGoal goal isMaximize'
  IEInitializer _ _ _ pexp -> error $ "Desugarer.sugarElement: an initializer is part of its clafer, at " ++ show (_inPos pexp)

desugarGCard :: GCard -> Maybe IGCard
desugarGCard x = case x of
  GCardEmpty _  -> Nothing
  GCardXor _ -> Just $ IGCard True (1, 1)
  GCardOr _  -> Just $ IGCard True (1, -1)
  GCardMux _ -> Just $ IGCard True (0, 1)
  GCardOpt _ -> Just $ IGCard True (0, -1)
  GCardInterval _ ncard ->
      Just $ IGCard False $ desugarNCard ncard

sugarGCard :: Maybe IGCard -> GCard
sugarGCard x = case x of
  Nothing -> GCardEmpty noSpan
  Just (IGCard _ (i, ex)) -> GCardInterval noSpan $ NCard noSpan (PosInteger ((0, 0), show i)) (sugarExInteger ex)


desugarCard :: Card -> Maybe Interval
desugarCard x = case x of
  CardEmpty _  -> Nothing
  CardLone _  ->  Just (0, 1)
  CardSome _  ->  Just (1, -1)
  CardAny _ ->  Just (0, -1)
  CardNum _ n  -> Just (mkInteger n, mkInteger n)
  CardInterval _ ncard  -> Just $ desugarNCard ncard

desugarNCard :: NCard -> (Integer, Integer)
desugarNCard (NCard _ i ex) = (mkInteger i, desugarExInteger ex)

desugarExInteger :: ExInteger -> Integer
desugarExInteger (ExIntegerAst _) = -1
desugarExInteger (ExIntegerNum _ n) = mkInteger n

sugarCard :: Maybe Interval -> Card
sugarCard x = case x of
  Nothing -> CardEmpty noSpan
  Just (i, ex) ->
      CardInterval noSpan $ NCard noSpan (PosInteger ((0, 0), show i)) (sugarExInteger ex)

sugarExInteger :: Integer -> ExInteger
sugarExInteger n = if n == -1 then ExIntegerAst noSpan else ExIntegerNum noSpan $ PosInteger ((0, 0), show n)

desugarExp :: Exp -> PExp
desugarExp x = pExpDefPid (getSpan x) $ desugarExp' x


-- | The temporal keywords that are LTL operators, e.g., @eventually@ for @F@.
translateTmpPatterns :: Exp -> Exp
translateTmpPatterns e = case e of
  TmpEventually s exp' -> LtlF s exp'
  TmpWUntil s exp0 exp1 -> LtlW s exp0 exp1
  TmpUntil s exp0 exp1 -> LtlU s exp0 exp1
  TmpGlobally s exp' -> LtlG s exp'
  TmpNext s exp' -> LtlX s exp'
  _ -> e


desugarExp' :: Exp -> IExp
desugarExp' x = let x' =  translateTmpPatterns x in case x' of
  EDeclAllDisj _ decl exp' ->
      IDeclPExp IAll [desugarDecl True decl] (dpe exp')
  EDeclAll _ decl exp' -> IDeclPExp IAll [desugarDecl False decl] (dpe exp')
  EDeclQuantDisj _ quant' decl exp' ->
      IDeclPExp (desugarQuant quant') [desugarDecl True decl] (dpe exp')
  EDeclQuant _ quant' decl exp' ->
      IDeclPExp (desugarQuant quant') [desugarDecl False decl] (dpe exp')
  EIff _ exp0 exp'  -> dop iIff [exp0, exp']
  EImplies _ exp0 exp'  -> dop iImpl [exp0, exp']
  EImpliesElse _ exp0 exp1 exp'  -> dop iIfThenElse [exp0, exp1, exp']
  EOr _ exp0 exp'  -> dop iOr   [exp0, exp']
  EXor _ exp0 exp'  -> dop iXor [exp0, exp']
  EAnd _ exp0 exp'  -> dop iAnd [exp0, exp']
  ENeg _ exp'  -> dop iNot [exp']
  LtlU  _ exp0 exp'  -> dop iU  [exp0, exp']
  LtlW  _ exp0 exp'  -> dop iW  [exp0, exp']
  LtlF  _ exp'  -> dop iF  [exp']
  LtlG  _ exp'  -> dop iG  [exp']
  LtlX  _ exp'  -> dop iX  [exp']
  TmpInitially _ exp' -> dop iInitially [exp']
  TmpPrevious _ exp' -> dop iPrevious [exp']
  TmpOnce _ exp' -> dop iOnce [exp']
  TmpHistorically _ exp' -> dop iHistorically [exp']
  TmpSince _ exp0 exp' -> dop iSince [exp0, exp']
  TmpTriggered _ exp0 exp' -> dop iTriggered [exp0, exp']
  TmpFinally _ exp' -> dop iFinally [exp']
  EQuantExp _ quant' exp' ->
      IDeclPExp (desugarQuant quant') [] (desugarExp exp')
  ELt  _ exp0 exp'  -> dop iLt  [exp0, exp']
  EGt  _ exp0 exp'  -> dop iGt  [exp0, exp']
  EEq  _ exp0 exp'  -> dop iEq  [exp0, exp']
  ELte _ exp0 exp'  -> dop iLte [exp0, exp']
  EGte _ exp0 exp'  -> dop iGte [exp0, exp']
  ENeq _ exp0 exp'  -> dop iNeq [exp0, exp']
  EIn  _ exp0 exp'  -> dop iIn  [exp0, exp']
  ENin _ exp0 exp'  -> dop iNin [exp0, exp']
  EAdd _ exp0 exp'  -> dop iPlus [exp0, exp']
  ESub _ exp0 exp'  -> dop iSub [exp0, exp']
  EMul _ exp0 exp'  -> dop iMul [exp0, exp']
  EDiv _ exp0 exp'  -> dop iDiv [exp0, exp']
  ERem _ exp0 exp'  -> dop iRem [exp0, exp']
  ECard _ exp'   -> dop iCSet [exp']
  EFilteredSum s n domain predicate value ->
    IDeclPExp ISum [IDecl False [desugarLocId n] (desugarExp domain)]
      (pExpDefPid s (IFunExp iIfThenElse [desugarPath (desugarExp predicate), desugarExp value, pExpDefPid s (IInt 0)]))
  EFilteredCount s n domain predicate -> desugarExp' (EFilteredSum s n domain predicate (EInt s (PosInteger ((0,0), "1"))))
  EInverse _ exp' -> dop "inverse" [exp']
  EClosure _ exp' -> dop "closure" [exp']
  ERClosure _ exp' -> dop "rclosure" [exp']
  EDrefRelation _ exp' -> dop "drefRelation" [exp']
  EParentRelation _ exp' -> dop "parentRelation" [exp']
  ESum _ exp' -> dop iSumSet [exp']
  EProd _ exp' -> dop iProdSet [exp']
  EMinExp _ exp'    -> dop iMin [exp']
  EGMax _ exp' -> dop iMaximum [exp']
  EGMin _ exp' -> dop iMinimum [exp']
  EInt _ n  -> IInt $ mkInteger n
  EDouble _ (PosDouble n) -> IDouble $ read $ snd n
  -- a plain decimal literal, e.g., 19.99, is a decimal, kept as written
  EReal _ (PosReal n) -> IDecimal $ snd n
  EStr _ (PosString str)  -> IStr $ snd str
  EUnion _ exp0 exp'        -> dop iUnion        [exp0, exp']
  EUnionCom _ exp0 exp'     -> dop iUnion        [exp0, exp']
  EDifference _ exp0 exp'   -> dop iDifference   [exp0, exp']
  EIntersection _ exp0 exp' -> dop iIntersection [exp0, exp']
  EIntersectionDeprecated _ exp0 exp' -> dop iIntersection [exp0, exp']
  EDomain _ exp0 exp'       -> dop iDomain       [exp0, exp']
  ERange _ exp0 exp'        -> dop iRange        [exp0, exp']
  EJoin _ exp0 exp'         -> dop iJoin         [exp0, exp']
  ClaferId _ name  -> desugarName name
  TransitionExp s e1 arrow e2 -> desugarTransition s e1 arrow e2
  LetExp _ (VarBinding _ locid val) body' -> ILet (desugarLocId locid) (desugarExp val) (desugarExp body')
  TmpPatNever _ p scope -> desugarPattern "never" [p] scope
  TmpPatSometime _ p scope -> desugarPattern "sometime" [p] scope
  TmpPatLessOrOnce _ p scope -> desugarPattern "lonce" [p] scope
  TmpPatAlways _ p scope -> desugarPattern "always" [p] scope
  TmpPatPrecede _ s p scope -> desugarPattern "precede" [s, p] scope
  TmpPatFollow _ s p scope -> desugarPattern "follow" [s, p] scope
  TmpUntil{} -> showPatErr
  TmpWUntil{} -> showPatErr
  TmpEventually{} -> showPatErr
  TmpNext{} -> showPatErr
  TmpGlobally{} -> showPatErr
  where
  showPatErr = error ("[bug] Desugarer: pattern expressions should have been transformed previously. Problem expression:\n" ++ show x)
  dop = desugarOp desugarExp
  dpe = desugarPath.desugarExp

desugarOp :: (a -> PExp) -> String -> [a] -> IExp
desugarOp f op' exps' =
    if (op' == iIfThenElse)
      then IFunExp op' $ (desugarPath $ head mappedList) : tail mappedList
      else IFunExp op' $ map (trans.f) exps'
    where
      mappedList = map f exps'
      trans = if op' `elem` ([iNot, iIfThenElse] ++ logBinOps ++ ltlUnOps ++ richTemporalOps)
          then desugarPath else id

sugarExp :: PExp -> Exp
sugarExp x = sugarExp' $ _exp x


sugarExp' :: IExp -> Exp
sugarExp' x = case x of
  IDeclPExp ISum [IDecl _ [n] domain] PExp{_exp = IFunExp "ifthenelse" [predicate, value, _]} ->
    EFilteredSum noSpan (sugarLocId n) (sugarExp domain) (sugarExp predicate) (sugarExp value)
  IDeclPExp quant' [] pexp -> EQuantExp noSpan (sugarQuant quant') (sugarExp pexp)
  IDeclPExp IAll [decl@(IDecl True _ _)] pexp ->
    EDeclAllDisj noSpan (sugarDecl decl) (sugarExp pexp)
  IDeclPExp IAll  [decl@(IDecl False _ _)] pexp ->
    EDeclAll noSpan (sugarDecl decl) (sugarExp pexp)
  IDeclPExp quant' [decl@(IDecl True _ _)] pexp ->
    EDeclQuantDisj noSpan (sugarQuant quant') (sugarDecl decl) (sugarExp pexp)
  IDeclPExp quant' [decl@(IDecl False _ _)] pexp ->
    EDeclQuant noSpan (sugarQuant quant') (sugarDecl decl) (sugarExp pexp)
  ILet v val body' -> LetExp noSpan (VarBinding noSpan (sugarLocId v) (sugarExp val)) (sugarExp body')
  IClaferId "" id' _ _ -> ClaferId noSpan $ Path noSpan [ModIdIdent noSpan $ mkIdent id']
  IClaferId modName' id' _ _ -> ClaferId noSpan $ Path noSpan $ (sugarModId modName') : [sugarModId id']
  IInt n -> EInt noSpan $ PosInteger ((0, 0), show n)
  -- in the forms of the tokens: a double with an exponent, e.g., 1.2e2, and a real without
  IDouble n -> EDouble noSpan $ PosDouble ((0, 0), showEFloat Nothing n "")
  IDecimal n -> EReal noSpan $ PosReal ((0, 0), n)
  IReal n -> EReal noSpan $ PosReal ((0, 0), showFFloat Nothing n "")
  IStr str -> EStr noSpan $ PosString ((0, 0), str)
  IFunExp "childRelation" [a] -> sugarExp a
  IFunExp "inverse" [a] -> EInverse noSpan (sugarExp a)
  IFunExp "closure" [a] -> EClosure noSpan (sugarExp a)
  IFunExp "rclosure" [a] -> ERClosure noSpan (sugarExp a)
  IFunExp "drefRelation" [a] -> EDrefRelation noSpan (sugarExp a)
  IFunExp "parentRelation" [a] -> EParentRelation noSpan (sugarExp a)
  IFunExp op' [a] | op' == iPresence -> sugarExp' $ _exp a
  IFunExp op' exps' | op' `elem` richTemporalOps -> sugarRich op' (map sugarExp exps')
  IFunExp op' exps' ->
    if op' `elem` unOps then (sugarUnOp op') (exps''!!0)
    else if op' `elem` binOps then (sugarOp op') (exps''!!0) (exps''!!1)
    else (sugarTerOp op') (exps''!!0) (exps''!!1) (exps''!!2)
    where
    exps'' = map sugarExp exps'
  x' -> error $ "Desugarer.sugarExp': invalid argument: " ++ show x' -- This should never happen
  where
  sugarUnOp op''
    | op'' == iNot           = ENeg noSpan
    | op'' == iCSet          = ECard noSpan
    | op'' == iMin           = EMinExp noSpan
    | op'' == iMaximum       = EGMax noSpan
    | op'' == iMinimum       = EGMin noSpan
    | op'' == iSumSet        = ESum noSpan
    | op'' == iProdSet       = EProd noSpan
    | op'' == iF             = LtlF noSpan
    | op'' == iG             = LtlG noSpan
    | op'' == iX             = LtlX noSpan
    | op'' == iInitially     = TmpInitially noSpan
    | op'' == iFinally       = TmpFinally noSpan
    | op'' == iPrevious      = TmpPrevious noSpan
    | op'' == iOnce          = TmpOnce noSpan
    | op'' == iHistorically  = TmpHistorically noSpan
    | otherwise              = error $ show op'' ++ "is not an op"
  sugarOp op''
    | op'' == iIff           = EIff noSpan
    | op'' == iImpl          = EImplies noSpan
    | op'' == iOr            = EOr noSpan
    | op'' == iXor           = EXor noSpan
    | op'' == iAnd           = EAnd noSpan
    | op'' == iLt            = ELt noSpan
    | op'' == iGt            = EGt noSpan
    | op'' == iEq            = EEq noSpan
    | op'' == iLte           = ELte noSpan
    | op'' == iGte           = EGte noSpan
    | op'' == iNeq           = ENeq noSpan
    | op'' == iIn            = EIn noSpan
    | op'' == iNin           = ENin noSpan
    | op'' == iPlus          = EAdd noSpan
    | op'' == iSub           = ESub noSpan
    | op'' == iMul           = EMul noSpan
    | op'' == iDiv           = EDiv noSpan
    | op'' == iRem           = ERem noSpan
    | op'' == iU             = LtlU noSpan
    | op'' == iW             = LtlW noSpan
    | op'' == iSince         = TmpSince noSpan
    | op'' == iTriggered     = TmpTriggered noSpan
    | op'' == iUnion         = EUnion noSpan
    | op'' == iDifference    = EDifference noSpan
    | op'' == iIntersection  = EIntersection noSpan
    | op'' == iDomain        = EDomain noSpan
    | op'' == iRange         = ERange noSpan
    | op'' == iJoin          = EJoin noSpan
    | otherwise            = error $ show op'' ++ "is not an op"
  sugarTerOp op''
    | op'' == iIfThenElse    = EImpliesElse noSpan
    | otherwise            = error $ show op'' ++ "is not an op"
  sugarRich op'' args'
    | op'' == iTrans, [a, b] <- args' = TransitionExp noSpan a (NextTransArrow noSpan) b
    | op'' == iTransGuarded, [a, g, b] <- args' = TransitionExp noSpan a (GuardedNextTransArrow noSpan $ TransGuard noSpan g) b
    | op'' == iTransSync, (a : b : _) <- args' = TransitionExp noSpan a (SyncTransArrow noSpan) b
    | op'' == iTransSyncGuarded, (a : g : b : _) <- args' = TransitionExp noSpan a (GuardedSyncTransArrow noSpan $ TransGuard noSpan g) b
    | Just (kind, scope) <- patternOf op'' = sugarPattern kind scope args'
    | otherwise = error $ show op'' ++ " is not an op"
  sugarPattern kind scope args' =
    let (own, scopeArgs) = splitAt (if kind `elem` ["precede", "follow"] then 2 else 1) args'
        scope' = case (scope, scopeArgs) of
          ("before", [r]) -> PatScopeBefore noSpan r
          ("after", [q]) -> PatScopeAfter noSpan q
          ("between", [q, r]) -> PatScopeBetweenAnd noSpan q r
          ("after until", [q, r]) -> PatScopeAfterUntil noSpan q r
          _ -> PatScopeEmpty noSpan
    in case (kind, own) of
      ("never", [p]) -> TmpPatNever noSpan p scope'
      ("sometime", [p]) -> TmpPatSometime noSpan p scope'
      ("lonce", [p]) -> TmpPatLessOrOnce noSpan p scope'
      ("always", [p]) -> TmpPatAlways noSpan p scope'
      ("precede", [s, p]) -> TmpPatPrecede noSpan s p scope'
      ("follow", [s, p]) -> TmpPatFollow noSpan s p scope'
      _ -> error $ "Desugarer.sugarPattern: " ++ kind


desugarPath :: PExp -> PExp
-- Keep child.parent navigation: it filters out parents whose child set is empty.
-- Names and effective cardinalities are not resolved at this stage (#148).
desugarPath (PExp iType' pid' pos' x) = PExp iType' pid' pos' result
  where
  result = case x of
    -- A let in a Boolean position coerces its body, not the let itself.
    ILet v val body' -> ILet v val (desugarPath body')
    -- A captured name can denote a Boolean. Delay implicit presence coercion
    -- until its lexical type is known in ResolverType; explicit `some` stays a quantifier.
    _ | isSetExp x  -> IFunExp iPresence [pExpDefPid pos' x]
      | isNegSome x -> IDeclPExp INo [] $ _bpexp $ _exp $ head $ _exps x
      | otherwise   -> x
  isNegSome (IFunExp op' [PExp _ _ _ (IDeclPExp ISome [] _)]) = op' == iNot
  isNegSome _ = False


isSetExp :: IExp -> Bool
isSetExp (IClaferId _ _ _ _)  = True
isSetExp (IFunExp op' _) = op' `elem` setBinOps
isSetExp _ = False


desugarDecl :: Bool -> Decl -> IDecl
desugarDecl isDisj' (Decl _ locids exp') =
    IDecl isDisj' (map desugarLocId locids) (desugarExp exp')


sugarDecl :: IDecl -> Decl
sugarDecl (IDecl _ locids exp') =
    Decl noSpan (map sugarLocId locids) (sugarExp exp')


desugarLocId :: LocId -> String
desugarLocId (LocIdIdent _ id') = transIdent id'


sugarLocId :: String -> LocId
sugarLocId x = LocIdIdent noSpan $ mkIdent x

desugarQuant :: Quant -> IQuant
desugarQuant (QuantNo _) = INo
desugarQuant (QuantNot _) = INo
desugarQuant (QuantLone _) = ILone
desugarQuant (QuantOne _) = IOne
desugarQuant (QuantSome _) = ISome

sugarQuant :: IQuant -> Quant
sugarQuant INo = QuantNo noSpan  -- will never sugar to QuantNOT
sugarQuant ILone = QuantLone noSpan
sugarQuant IOne = QuantOne noSpan
sugarQuant ISome = QuantSome noSpan
sugarQuant IAll = error "sugarQaunt was called on IAll, this is not allowed!" --Should never happen

mkClaferIdExp :: Span -> String -> Exp
mkClaferIdExp s name = ClaferId s $ Path s [ModIdIdent s $ mkIdent name]
