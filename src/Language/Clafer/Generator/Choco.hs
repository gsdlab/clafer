{-# LANGUAGE NamedFieldPuns #-}
{-
 Copyright (C) 2012-2017 Jimmy Liang, Michal Antkiewicz, Rafael Olaechea <http://gsd.uwaterloo.ca>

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
-- | Generates JS representation of IR for the <https://github.com/gsdlab/clafer-java clafer-java>.
module Language.Clafer.Generator.Choco (genCModule) where

import Data.Char (chr, isHexDigit, ord)
import Data.List
import qualified Data.Map as Map
import qualified Data.Set as Set
import Numeric (showHex)
import Language.Clafer.Common
import Language.Clafer.Front.LexClafer
import Language.Clafer.Generator.ChocoModel
import Language.Clafer.Intermediate.Intclafer

-- | Choco-solver code generation, with the given smallest and largest integers, if any, and the
--   number of fractional digits of decimals, if given
genCModule :: (IModule, GEnv) -> [(UID, Integer)] -> (Maybe Integer, Maybe Integer) -> Maybe Integer -> [Token] -> Either String Result
genCModule ir scopes intRange decimalDigits otherTokens'
    | all supportedElement (cmElements model) = Right $ jsModel model
    | otherwise = Left "Cannot take the product of this value set in Choco-solver: use references, x.ref, or a supported value bound by let"
  where
    model = chocoModel ir scopes intRange decimalDigits otherTokens'
    supportedElement (CEClafer c) = all (supportedExp . lowerChocoConstraint) (ccRefConstraints c)
                                   && all supportedElement (ccElements c)
    supportedElement (CEConstraint _ e) = supportedExp $ lowerChocoConstraint e
    supportedElement (CEAssert _ e) = supportedExp $ lowerChocoConstraint e
    supportedElement (CEObjective _ e) = let (definition, value) = lowerChocoObjective e
                                         in maybe True supportedExp definition && supportedExp value
    supportedElement (CEInitializer _ _ e) = supportedExp $ lowerChocoConstraint e
    -- A raw product left after normalization has no corresponding Choco-solver operation.
    supportedExp (CFun "productRaw" _) = False
    supportedExp (CFun _ args) = all supportedExp args
    supportedExp (CJoin e _) = supportedExp e
    supportedExp (CJoinRef e) = supportedExp e
    supportedExp (CJoinParent e) = supportedExp e
    supportedExp (CQuant _ ds e) = all (\(CDecl _ _ d) -> supportedExp d) ds && supportedExp e
    supportedExp (CLet _ v b) = supportedExp v && supportedExp b
    supportedExp _ = True

-- | The variable of a clafer: $ and its UID, e.g., $x for the clafer x, so that a clafer whose
--   name is a function of chocosolver's API (e.g., join) or a word of JavaScript does not
--   replace it.
jsVar :: UID -> String
jsVar = ('$' :)

-- | The variable of a local of a quantifier: $_ and its name, e.g., $_x for x, apart from the
--   clafers' variables (a name starts with a letter).
jsLocalVar :: String -> String
-- Apostrophes are legal in Clafer locals; '$' is not, so this encoding is injective.
jsLocalVar = ("$_" ++) . map (\c -> if c == '\'' then '$' else c)

-- | The clafers, then their supers, then their references, and then the constraints.
--   chocosolver checks a reference which refines an inherited one, e.g., @E1 : Edge -> N2@
--   under @abstract Edge -> Node ?@, when it reads it: the target must extend the inherited
--   target, and the super's reference must be known. So all the supers come before the
--   references, also those of the clafers declared further down, and the reference of a
--   super before those of its subclafers.
jsModel :: CModel -> Result
jsModel CModel{cmElements, cmScope, cmEscapes} =
    jsScope cmScope
    ++ "\n"
    ++ (jsClafer =<< cmElements)
    ++ (jsSuper =<< clafers)
    ++ (jsRef =<< sortOn superDepth clafers)
    ++ (jsLinks "root" =<< cmElements)
    ++ cmEscapes
  where
    clafers = allCClafers cmElements
    supers = Map.fromList [ (ccUid c, s) | c <- clafers, Just s <- [ccSuper c] ]
    superDepth = depth [] . ccUid
    depth visited uid' = case Map.lookup uid' supers of
      Just s | s `notElem` visited -> 1 + depth (s : visited) s
      _                            -> 0 :: Int

-- | The clafers, in pre-order
allCClafers :: [CElement] -> [CClafer]
allCClafers es = [ c' | CEClafer c <- es, c' <- c : allCClafers (ccElements c) ]

jsSuper :: CClafer -> Result
jsSuper CClafer{ccUid, ccLinked, ccSuper = Just super'} | ccLinked = jsVar ccUid ++ ".extending(" ++ jsVar super' ++ ");\n"
jsSuper _ = ""

jsRef :: CClafer -> Result
jsRef CClafer{ccUid, ccLinked, ccRef = Just ref'} | ccLinked = jsVar ccUid ++ refTo ref' ++ ";\n"
  where
    refTo (True, target)  = ".refToUnique(" ++ jsTarget target ++ ")"
    refTo (False, target) = ".refTo(" ++ jsTarget target ++ ")"
    jsTarget "integer" = "Int"
    jsTarget "int" = "Int"
    jsTarget "decimal" = "Decimal"
    jsTarget "string" = "string"
    jsTarget target = jsVar target
jsRef _ = ""

jsScope :: CScope -> Result
jsScope CScope{csClafers, csIntRange, csStringLength, csDecimalScale} =
    -- chocosolver looks the keys up as the clafers' variables
    (if null csClafers then "" else "scope({" ++ intercalate ", " [jsVar uid' ++ ":" ++ show scope | (uid', scope) <- csClafers] ++ "});\n")
    ++ "defaultScope(1);\n"
    ++ maybe "" (\(low, high) -> "intRange(" ++ show low ++ ", " ++ show high ++ ");\n") csIntRange
    ++ "stringLength(" ++ show csStringLength ++ ");\n"
    ++ maybe "" (\scale -> "decimalScale(" ++ show scale ++ ");\n") csDecimalScale

-- | The clafers, nested
jsClafer :: CElement -> Result
jsClafer (CEClafer CClafer{ccUid, ccParent, ccAbstract, ccCard, ccGCard, ccElements}) =
    jsVar ccUid
    ++ nesting
    ++ prop "withGroupCard" (jsCard ccGCard)
    ++ ";\n"
    ++ (jsClafer =<< ccElements)
  where
    nesting
        | ccAbstract && ccParent == "clafer" = " = Abstract(\"" ++ ccUid ++ "\")"
        | ccAbstract                         = " = " ++ jsVar ccParent ++ ".addAbstractChild(\"" ++ ccUid ++ "\")"
        | ccParent == "root"                 = " = Clafer(\"" ++ ccUid ++ "\")" ++ prop "withCard" (jsCard ccCard)
        | otherwise                          = " = " ++ jsVar ccParent ++ ".addChild(\"" ++ ccUid ++ "\")" ++ prop "withCard" (jsCard ccCard)
jsClafer _ = ""

-- | The constraints, objectives and assertions, in the context of a clafer
jsLinks :: String -> CElement -> Result
jsLinks _ (CEClafer CClafer{ccUid, ccLinked, ccRefConstraints, ccElements})
    | ccLinked =
        concatMap (\c -> jsVar ccUid ++ ".addConstraint(" ++ jsExp (lowerChocoConstraint c) ++ ");\n") ccRefConstraints
        ++ (jsLinks ccUid =<< ccElements)
    | otherwise = jsLinks ccUid =<< ccElements
jsLinks "root" (CEConstraint _ e) = "Constraint(" ++ jsExp (lowerChocoConstraint e) ++ ");\n"
jsLinks pUID (CEConstraint _ e) = jsVar pUID ++ ".addConstraint(" ++ jsExp (lowerChocoConstraint e) ++ ");\n"
jsLinks _ (CEAssert _ e) = "assert(" ++ jsExp (lowerChocoConstraint e) ++ ");\n"
jsLinks pUID (CEObjective isMax e) =
    let (mDef, term) = lowerChocoObjective e
        defConstraint = case mDef of
            Nothing -> ""
            Just d
                | pUID == "root" -> "Constraint(" ++ jsExp d ++ ");\n"
                | otherwise      -> jsVar pUID ++ ".addConstraint(" ++ jsExp d ++ ");\n"
        obj = (if isMax then "max" else "min") ++ "(" ++ jsExp term ++ ");\n"
    in defConstraint ++ obj
jsLinks _ (CEInitializer _ _ e) = error $ "[bug] Choco-solver: an initializer that was not lowered to a constraint, with the value " ++ jsExp e

prop :: String -> Maybe String -> String
prop name = maybe "" (\value -> "." ++ name ++ "(" ++ value ++ ")")

jsCard :: Maybe Interval -> Maybe String
jsCard (Just (low, -1))   = Just $ show low
jsCard (Just (low, high)) = Just $ show low ++ ", " ++ show high
jsCard Nothing            = Nothing

jsExp :: CExp -> String
jsExp CThis = "$this()"  -- this is a keyword in Javascript
jsExp (CGlobal u) = "global(" ++ jsVar u ++ ")"
jsExp (CName n) = jsLocalVar n
jsExp (CInt val) = "constant(" ++ show val ++ ")"
jsExp (CStr val) = "constant(" ++ jsString (unescapeClaferString val) ++ ")"
jsExp (CDouble val) = "constant(" ++ show val ++ ")"
jsExp (CDecimal val) = "decimal(\"" ++ val ++ "\")"
jsExp (CEmpty "Int") = "constant(Int)"
jsExp (CEmpty c) = "constant(" ++ jsVar c ++ ")"
jsExp (CJoin e c) = "join(" ++ jsExp e ++ ", " ++ jsVar c ++ ")"
jsExp (CJoinRef e) = "joinRef(" ++ jsExp e ++ ")"
jsExp (CJoinParent e) = "joinParent(" ++ jsExp e ++ ")"
jsExp (CFun op [CGlobal u]) | Just f <- lookup op [("childRelation","relation"),("drefRelation","ref"),("parentRelation","parent")] =
    f ++ "(" ++ jsVar u ++ ")"
jsExp (CFun "sumRaw" [a]) = "sum(" ++ jsExp a ++ ")"
jsExp (CFun "productRaw" [a]) = "product(" ++ jsExp a ++ ")"
jsExp (CFun f args') = f ++ "(" ++ intercalate ", " (map jsExp args') ++ ")"
jsExp (CLet _ _ _) = error "[bug] Choco-solver: unlowered CLet"
jsExp (CQuant ISum [CDecl _ [n] domain] (CFun "ifThenElse" [predicate, value, CInt 0])) =
    "(function(" ++ jsLocalVar n ++ ", $__domain) { return filteredSum(" ++ jsLocalVar n ++ ", $__domain, "
    ++ jsExp predicate ++ ", " ++ jsExp value
    ++ "); })(local(" ++ jsString n ++ "), " ++ jsExp domain ++ ")"
jsExp (CQuant q [] body') = jsQuant q ++ "(" ++ jsExp body' ++ ")"
jsExp (CQuant q decls' body') =
    jsQuant q ++ "([" ++ intercalate ", " (map jsDecl decls') ++ "], " ++ jsExp body' ++ ")"
  where
    jsDecl (CDecl isDisj' locals body'') =
        (if isDisj' then "disjDecl" else "decl") ++ "([" ++ intercalate ", " (map jsLocal locals) ++ "], " ++ jsExp body'' ++ ")"
    jsLocal local = jsLocalVar local ++ " = local(\"" ++ local ++ "\")"

jsQuant :: IQuant -> String
jsQuant INo = "none"
jsQuant ISome = "some"
jsQuant IAll = "all"
jsQuant IOne = "one"
jsQuant ILone = "lone"

-- | Lowers static @CLet@ bindings for Choco-solver: evaluates bindings in their lexical environment
--   and conjoins strict right-hand side definedness (respecting quantifiers), matching
--   chocosolver's @ToAst@. Also normalizes raw @sum@/@product@ aggregates exposed by lowering.
lowerChocoConstraint :: CExp -> CExp
lowerChocoConstraint e
    | not (hasCLet e) = normalizeRawAggs e
    | otherwise = case chocoDefined used Map.empty False e of
        Nothing -> chocoValue used Map.empty e
        Just d  -> CFun "and" [d, chocoValue used Map.empty e]
  where
    used = cNamesIn e

-- | Lowers an optimization objective term and returns any strict @let@ definedness obligation
--   separately so it is emitted as a model constraint.
lowerChocoObjective :: CExp -> (Maybe CExp, CExp)
lowerChocoObjective e
    | not (hasCLet e) = (Nothing, normalizeRawAggs e)
    | otherwise = (chocoDefined used Map.empty False e, chocoValue used Map.empty e)
  where
    used = cNamesIn e

hasCLet :: CExp -> Bool
hasCLet (CLet _ _ _) = True
hasCLet (CQuant ISum _ _) = True
hasCLet (CJoin e _) = hasCLet e
hasCLet (CJoinRef e) = hasCLet e
hasCLet (CJoinParent e) = hasCLet e
hasCLet (CFun _ args) = any hasCLet args
hasCLet (CQuant _ ds body') = any (\(CDecl _ _ b) -> hasCLet b) ds || hasCLet body'
hasCLet _ = False

normalizeRawAggs :: CExp -> CExp
normalizeRawAggs e = case e of
    CFun "sumRaw" [arg]     -> normalizeChocoAgg "sum" "add" 0 (normalizeRawAggs arg)
    CFun "productRaw" [arg] -> normalizeChocoAgg "product" "mul" 1 (normalizeRawAggs arg)
    CFun op' args           -> CFun op' (map normalizeRawAggs args)
    CJoin inner c           -> CJoin (normalizeRawAggs inner) c
    CJoinRef inner          -> CJoinRef (normalizeRawAggs inner)
    CJoinParent inner       -> CJoinParent (normalizeRawAggs inner)
    CQuant q ds body'       ->
        CQuant q (map (\(CDecl d ls b) -> CDecl d ls (normalizeRawAggs b)) ds) (normalizeRawAggs body')
    CLet n v b              -> CLet n (normalizeRawAggs v) (normalizeRawAggs b)
    _                       -> e

normalizeChocoAgg :: String -> String -> Integer -> CExp -> CExp
normalizeChocoAgg aggOp binOp neutral arg = case arg of
    -- Adapted from Sigil-Logic/clafer #47: current semantics distinguish
    -- reference occurrences from the distinct values of a difference/intersection.
    -- Choco-solver arithmetic sums an integer set; sum(set) instead expects references.
    CFun op' _ | aggOp == "sum", op' `elem` ["diff", "inter"] -> CFun "add" [arg, CInt 0]
    CFun op' _ | aggOp == "product", op' `elem` ["diff", "inter"] -> CFun "productRaw" [arg]
    CFun "union" [a, b]                    -> CFun binOp [go a, go b]
    CFun "ifThenElse" [c, t, e]            -> CFun "ifThenElse" [c, go t, go e]
    CJoinRef (CFun "union" [a, b])         -> CFun binOp [go (CJoinRef a), go (CJoinRef b)]
    CJoinRef (CFun "ifThenElse" [c, t, e]) -> CFun "ifThenElse" [c, go (CJoinRef t), go (CJoinRef e)]
    CJoinRef (CEmpty _)                    -> CInt neutral
    CJoinRef inner                         -> CFun aggOp [inner]
    CEmpty _                               -> CInt neutral
    CQuant ISum _ _                       -> arg
    CInt _                                 -> arg
    CDecimal _                             -> arg
    CDouble _                              -> arg
    CFun op' _ | op' `elem` scalarChocoOps -> arg
    _                                      -> CFun aggOp [arg]
  where
    go = normalizeChocoAgg aggOp binOp neutral
    scalarChocoOps = ["add", "sub", "mul", "div", "mod", "minus", "card", "sum", "product", "minimum", "maximum"]

cNamesIn :: CExp -> Set.Set String
cNamesIn (CName n) = Set.singleton n
cNamesIn (CJoin e _) = cNamesIn e
cNamesIn (CJoinRef e) = cNamesIn e
cNamesIn (CJoinParent e) = cNamesIn e
cNamesIn (CFun _ args) = Set.unions (map cNamesIn args)
cNamesIn (CQuant _ ds body') =
    Set.unions (cNamesIn body' : [ Set.union (Set.fromList ls) (cNamesIn b) | CDecl _ ls b <- ds ])
cNamesIn (CLet n v b) = Set.insert n (Set.union (cNamesIn v) (cNamesIn b))
cNamesIn _ = Set.empty

freshCName :: Set.Set String -> String -> String
freshCName used base = head [ n | k <- [1 :: Int ..], let n = base ++ "_" ++ show k, Set.notMember n used ]

chocoValue :: Set.Set String -> Map.Map String CExp -> CExp -> CExp
chocoValue used env e = case e of
    CName n -> Map.findWithDefault e n env
    CLet n val body' ->
        let v = chocoValue used env val
        in chocoValue used (Map.insert n v env) body'
    CJoin inner c -> CJoin (chocoValue used env inner) c
    CJoinRef inner -> CJoinRef (chocoValue used env inner)
    CJoinParent inner -> CJoinParent (chocoValue used env inner)
    CFun "sumRaw" [arg]     -> normalizeChocoAgg "sum" "add" 0 (chocoValue used env arg)
    CFun "productRaw" [arg] -> normalizeChocoAgg "product" "mul" 1 (chocoValue used env arg)
    CFun "sum" [arg]        -> normalizeChocoAgg "sum" "add" 0 (CJoinRef (chocoValue used env arg))
    CFun "product" [arg]    -> normalizeChocoAgg "product" "mul" 1 (CJoinRef (chocoValue used env arg))
    CFun op' args           -> CFun op' (map (chocoValue used env) args)
    CQuant q ds body' ->
        let (ds', used', env') = lowerCDecls used env ds
        in CQuant q ds' (chocoValue used' env' body')
    _ -> e

lowerCDecls :: Set.Set String -> Map.Map String CExp -> [CDecl] -> ([CDecl], Set.Set String, Map.Map String CExp)
lowerCDecls used env [] = ([], used, env)
lowerCDecls used env (CDecl disj locs dom : rest) =
    let dom' = chocoValue used env dom
        freeInEnv = Set.unions (map cNamesIn (Map.elems env))
        (locs', used1, env1) = foldl renameOne ([], used, env) locs
        renameOne (acc, u, m) loc
            | Set.member loc freeInEnv =
                let loc' = freshCName u loc
                in (acc ++ [loc'], Set.insert loc' u, Map.insert loc (CName loc') m)
            -- Keep active binders in the environment too: a nested quantifier must
            -- not assign to the JavaScript local of an enclosing aggregate or quantifier.
            | otherwise = (acc ++ [loc], u, Map.insert loc (CName loc) m)
        (rest', used2, env2) = lowerCDecls used1 env1 rest
    in (CDecl disj locs' dom' : rest', used2, env2)

-- | Returns @Nothing@ when definedness is trivially true, or @Just formula@ otherwise.
chocoDefined :: Set.Set String -> Map.Map String CExp -> Bool -> CExp -> Maybe CExp
chocoDefined used env strict e
    | not strict && not (hasCLet e) = Nothing
    | otherwise = case e of
        CLet n val body' ->
            let dVal = chocoDefined used env True val
                v = chocoValue used env val
                dBody = chocoDefined used (Map.insert n v env) strict body'
            in combineAnd [dVal, dBody]
        CQuant ISum ds (CFun "ifThenElse" [predicate, body', CInt 0]) ->
            let (ds', used', inner) = lowerCDecls used env ds
                f = chocoValue used' inner predicate
                truth = CFun "equal" [CInt 0, CInt 0]
                guardFold selection obligation = (\d -> CFun "equal"
                    [CQuant ISum ds' (CFun "ifThenElse" [selection,
                        CFun "ifThenElse" [d, CInt 0, CInt 1], CInt 0]), CInt 0]) <$> obligation
            in combineAnd ([chocoDefined used env True dom | CDecl _ _ dom <- ds] ++
                [guardFold truth (chocoDefined used' inner True predicate),
                 guardFold f (chocoDefined used' inner True body')])
        CQuant _ ds@(_:_) body' -> chocoDefinedQuant used env strict ds body'
        CQuant _ [] body' -> chocoDefined used env strict body'
        CFun op' args ->
            let ds = map (chocoDefined used env strict) args
                divCheck = if strict && op' `elem` ["div", "mod"] && length args >= 2
                    then divisorDefined (chocoValue used env (args !! 1))
                    else Nothing
            in combineAnd (ds ++ [divCheck])
        CJoin inner _ -> chocoDefined used env strict inner
        CJoinRef inner -> chocoDefined used env strict inner
        CJoinParent inner -> chocoDefined used env strict inner
        _ -> Nothing

chocoDefinedQuant :: Set.Set String -> Map.Map String CExp -> Bool -> [CDecl] -> CExp -> Maybe CExp
chocoDefinedQuant used env strict [] body' = chocoDefined used env strict body'
chocoDefinedQuant used env strict (CDecl disj locs dom : rest) body' =
    let dDom = chocoDefined used env strict dom
        vDom = chocoValue used env dom
        freeInEnv = Set.unions (map cNamesIn (Map.elems env))
        (locs', used', env') = foldl renameOne ([], used, env) locs
        renameOne (acc, u, m) loc
            | Set.member loc freeInEnv =
                let loc' = freshCName u loc
                in (acc ++ [loc'], Set.insert loc' u, Map.insert loc (CName loc') m)
            | otherwise = (acc ++ [loc], u, Map.insert loc (CName loc) m)
        dRest = chocoDefinedQuant used' env' strict rest body'
        wrapped = (\dr -> CQuant IAll [CDecl disj locs' vDom] dr) <$> dRest
    in combineAnd [dDom, wrapped]

divisorDefined :: CExp -> Maybe CExp
divisorDefined (CInt 0) = Just (CFun "equal" [CInt 0, CInt 1])
divisorDefined (CInt _) = Nothing
divisorDefined (CDecimal s)
    | all (\c -> c == '0' || c == '.' || c == '-') s = Just (CFun "equal" [CInt 0, CInt 1])
    | otherwise = Nothing
divisorDefined d = Just (CFun "notEqual" [CFun "add" [d, CInt 0], CInt 0])

combineAnd :: [Maybe CExp] -> Maybe CExp
combineAnd xs = case [ x | Just x <- xs ] of
    [] -> Nothing
    cs -> Just (foldl1 (\a b -> CFun "and" [a, b]) cs)

-- | Decodes a Clafer source string token (including its outer quotes and escapes) into its
--   character value, matching chocosolver's @Lexer.unescape@.
unescapeClaferString :: String -> String
unescapeClaferString ('"' : rest)
    | not (null rest), last rest == '"' = decode (init rest)
  where
    decode [] = []
    decode ('\\' : 'n' : cs) = '\n' : decode cs
    decode ('\\' : 't' : cs) = '\t' : decode cs
    decode ('\\' : '"' : cs) = '"' : decode cs
    decode ('\\' : '\\' : cs) = '\\' : decode cs
    decode ('\\' : 'u' : a : b : c : d : cs)
        | all isHexDigit [a, b, c, d] = chr (hexVal [a, b, c, d]) : decode cs
    decode ('\\' : c : cs) = c : decode cs
    decode (c : cs) = c : decode cs
    hexVal = foldl (\acc ch -> acc * 16 + hexDigit ch) 0
    hexDigit ch
        | '0' <= ch && ch <= '9' = ord ch - ord '0'
        | 'a' <= ch && ch <= 'f' = ord ch - ord 'a' + 10
        | otherwise              = ord ch - ord 'A' + 10
unescapeClaferString s = s

-- | Formats a character value as a JavaScript string literal.
jsString :: String -> String
jsString s = '"' : concatMap escapeChar s ++ "\""
  where
    escapeChar '"'      = "\\\""
    escapeChar '\\'     = "\\\\"
    escapeChar '\n'     = "\\n"
    escapeChar '\r'     = "\\r"
    escapeChar '\t'     = "\\t"
    escapeChar '\b'     = "\\b"
    escapeChar '\f'     = "\\f"
    escapeChar '\x2028' = "\\u2028"
    escapeChar '\x2029' = "\\u2029"
    escapeChar c
        | n < 0x20 || n == 0x7f = "\\u" ++ replicate (4 - length h) '0' ++ h
        | otherwise             = [c]
      where
        n = ord c
        h = showHex n ""
