module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sérgio Queiroz de Medeiros, Fabio
   Mascarenhas, "Towards Automatic Error Recovery in Parsing Expression", arXiv:2507.03629,
   https://arxiv.org/abs/2507.03629, DOI: https://doi.org/10.1145/3264637.3264638. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03629.Algorithm
import Mathlib.Tactic.Common

/-!
# Section 4 Case Studies: Titan Grammar Phenomena and Repetition Recovery

This module formalizes the formal language phenomena analyzed in Section 4 (`sec:eval`,
`main.tex:631-903`) of *Towards Automatic Error Recovery in Parsing Expression Grammars*
(`arXiv:2507.03629`):

1. **Item 1 — Non-disjoint choice (`castexp`) and left-factoring (`main.tex:690-705`)**:
   `castexp ← simpleexp AS type / simpleexp` receives no label from Algorithm 1, whereas
   left-factoring to `simpleexp (AS type / ε)` enables Algorithm 1 to label `type`.
2. **Error productions (`main.tex:707-730`)**: `&(exp ASSIGN) ⇑^{ExpAssign}` intercepts
   invalid l-values such as `3 = x` before falling through to expression statements.
3. **Item 2 — Non-LL(1) language change on Figure 4 (`fig:titanimport`, `main.tex:567-569,
   737-799, 1168-1172`)**: on the unlabeled Titan fragment without syntactic predicates,
   Algorithm 1 strictly shrinks the recognized language, rejecting the valid input
   `local x = import "foo"`; adding the Figure 4 predicates `!(IMPORT / FOREIGN)` and
   `!FOREIGN` restores acceptance with zero errors.
4. **Section 4.2 — Modified repetition recovery (`main.tex:844-882`)**: standard `annotate`
   leaves trailing unexpected tokens unmatched before `!.`, whereas the modified repetition
   `(!flw [labexp(p₁, false, flw)]^l)*` throws a recovery label and synchronizes.

## Main results

* `annotate_castGrammar_no_labels`, `annotate_castFactored_labels_type`: exact behavior of
  Algorithm 1 before and after left-factoring `castexp`.
* `errorProd_catches_invalid_lvalue`: error-production interception on `3 = x`.
* `annotate_titanUnlabeled_shrinks_language`: formal counterexample showing Algorithm 1
  changes the language of a non-LL(1) PEG (`local x = import "foo"`).
* `annotate_titanWithPreds_accepts_valid_inputs`: adding Figure 4's predicates restores
  zero-error acceptance of variable, `import`, and `foreign` declarations.
* `repRecovery_standard_fails_vs_modified_recovers`: comparison of standard vs. Section 4.2
  modified repetition recovery on trailing unexpected tokens.
-/

public section

namespace Papers.arxiv_2507_03629

/-! ### Section 4.1 Item 1: `castexp` and Left-Factoring (`main.tex:690-705`) -/

/-- Non-terminals for the Titan `castexp` example (`main.tex:695, 703-704`). -/
inductive CastNT : Type where
  | castexp | simpleexp | typeNT
  deriving DecidableEq, Repr

/-- Terminals for the Titan `castexp` example. -/
inductive CastTerm : Type where
  | kwAs | ident | tInt
  deriving DecidableEq, Repr

/-- Complete list of `CastNT` non-terminals. -/
@[expose] def castNTs : List CastNT := [.castexp, .simpleexp, .typeNT]

/-- Complete list of `CastTerm` terminals. -/
@[expose] def castTerms : List CastTerm := [.kwAs, .ident, .tInt]

private theorem mem_castNTs (A : CastNT) : A ∈ castNTs := by cases A <;> decide

private theorem mem_castTerms (a : CastTerm) : a ∈ castTerms := by cases a <;> decide

/-- Original unfactored Titan `castexp` rule (`main.tex:695`):
`castexp ← simpleexp AS type / simpleexp`. -/
@[expose] def castGrammar : LabeledPEG CastNT CastTerm Empty where
  rules
    | .castexp =>
        .choice
          (.seq (.nonTerm .simpleexp) (.seq (.term .kwAs) (.nonTerm .typeNT)))
          (.nonTerm .simpleexp)
    | .simpleexp => .term .ident
    | .typeNT => .term .tInt
  recovery := Empty.elim
  start := .nonTerm .castexp

/-- Left-factored Titan `castexp` rule (`main.tex:703-704`):
`castexp ← simpleexp (AS type / ε)`. -/
@[expose] def castFactoredGrammar : LabeledPEG CastNT CastTerm Empty where
  rules
    | .castexp =>
        .seq (.nonTerm .simpleexp)
          (.choice (.seq (.term .kwAs) (.nonTerm .typeNT)) .eps)
    | .simpleexp => .term .ident
    | .typeNT => .term .tInt
  recovery := Empty.elim
  start := .nonTerm .castexp

/-- The two alternatives of `castexp ← simpleexp AS type / simpleexp` are not disjoint, so
Algorithm 1 inserts zero labels (`main.tex:690-699`). -/
theorem annotate_castGrammar_no_labels :
    ¬ Disjoint
        (first castGrammar (.seq (.nonTerm .simpleexp) (.seq (.term .kwAs) (.nonTerm .typeNT))))
        (calck castGrammar (.nonTerm .simpleexp) (followNT castGrammar .castexp)) ∧
    (annotateWithState castNTs castTerms castGrammar).2.nextLabel = 0 := by
  refine ⟨fun hdisj ↦ ?_, by rfl⟩
  have hL : Lookahead.term .ident ∈
      first castGrammar (.seq (.nonTerm .simpleexp) (.seq (.term .kwAs) (.nonTerm .typeNT))) := by
    rw [← setOf_firstExprList_eq_first mem_castNTs mem_castTerms castGrammar]
    decide
  have hR : Lookahead.term .ident ∈
      calck castGrammar (.nonTerm .simpleexp) (followNT castGrammar .castexp) := by
    rw [← setOf_followNTList_eq_followNT mem_castNTs mem_castTerms castGrammar,
      ← setOf_calckList_eq_calck mem_castNTs mem_castTerms castGrammar]
    decide
  exact Set.disjoint_left.mp hdisj hL hR

/-- Left-factoring `castexp` to `simpleexp (AS type / ε)` makes the grammar LL(1), causes
Algorithm 1 to annotate `type` with a label, and preserves the exact language
(`main.tex:703-705`). -/
theorem annotate_castFactored_labels_type :
    IsLL1Grammar castFactoredGrammar ∧
    (annotateWithState castNTs castTerms castFactoredGrammar).2.nextLabel = 1 ∧
    (annotate castNTs castTerms castFactoredGrammar).rules .castexp =
      .seq (.nonTerm .simpleexp)
        (.choice (.seq (.term .kwAs) ((ParsingExpr.nonTerm .typeNT).labeled (Sum.inr 0))) .eps) ∧
    (annotate castNTs castTerms castFactoredGrammar).fullLanguage =
      castFactoredGrammar.fullLanguage := by
  have hdisj :
      Disjoint (first castFactoredGrammar (.seq (.term .kwAs) (.nonTerm .typeNT)))
        (calck castFactoredGrammar .eps (followNT castFactoredGrammar .castexp)) := by
    rw [← setOf_firstExprList_eq_first mem_castNTs mem_castTerms castFactoredGrammar,
      ← setOf_followNTList_eq_followNT mem_castNTs mem_castTerms castFactoredGrammar,
      ← setOf_calckList_eq_calck mem_castNTs mem_castTerms castFactoredGrammar,
      ← listDisjoint_eq_true_iff]
    rfl
  have hLL1 : IsLL1Grammar castFactoredGrammar := by
    rw [isLL1Grammar_iff]
    refine ⟨isLL1Expr_nonTerm _ _ _, fun A ↦ ?_⟩
    cases A with
    | castexp =>
      exact isLL1Expr_seq (isLL1Expr_nonTerm _ _ _)
        (isLL1Expr_choice hdisj
          (isLL1Expr_seq (isLL1Expr_term _ _ _) (isLL1Expr_nonTerm _ _ _))
          (isLL1Expr_eps _ _))
    | simpleexp => exact isLL1Expr_term _ _ _
    | typeNT => exact isLL1Expr_term _ _ _
  exact ⟨hLL1, by rfl, by rfl,
    annotate_fullLanguage_eq_of_isLL1 mem_castNTs mem_castTerms castFactoredGrammar hLL1⟩

/-! ### Section 4.1: Error Productions (`main.tex:707-730`) -/

/-- Non-terminals for the Titan error-production example (`main.tex:707-726`). -/
inductive ErrProdNT : Type where
  | stmt | assignStmt | callStmt | exp
  deriving DecidableEq, Repr

/-- Terminals for the Titan error-production example (`3 = x`, `main.tex:724`). -/
inductive ErrProdTerm : Type where
  | name | number | assign
  deriving DecidableEq, Repr

/-- Label thrown by the Titan error production `&(exp ASSIGN) ⇑^{ExpAssign}`
(`main.tex:715`). -/
inductive ErrProdLabel : Type where
  | expAssign
  deriving DecidableEq, Repr

/-- Statement grammar with error production `&(exp ASSIGN) ⇑^{ExpAssign}` guarding against
invalid assignment left-hand sides (`main.tex:715-726`). -/
@[expose] def errorProdGrammar : LabeledPEG ErrProdNT ErrProdTerm ErrProdLabel where
  rules
    | .stmt => ParsingExpr.choiceList
        [.nonTerm .assignStmt,
         .seq (ParsingExpr.andPred (.seq (.nonTerm .exp) (.term .assign))) (.throw .expAssign),
         .nonTerm .callStmt]
    | .assignStmt => ParsingExpr.seqList [.term .name, .term .assign, .nonTerm .exp]
    | .callStmt => .nonTerm .exp
    | .exp => .choice (.term .number) (.term .name)
  recovery := fun _ ↦ none
  start := .nonTerm .stmt

/-- The error production `&(exp ASSIGN) ⇑^{ExpAssign}` intercepts invalid l-value `3 = x`
with `ExpAssign`, while accepting valid assignment `x = 3` and expression statement `3`
(`main.tex:715-726`). -/
theorem errorProd_catches_invalid_lvalue :
    Eval errorProdGrammar errorProdGrammar.start [.number, .assign, .name]
      (.err .expAssign [.number, .assign, .name]) ∧
    Eval errorProdGrammar errorProdGrammar.start [.name, .assign, .number] (.ok []) ∧
    Eval errorProdGrammar errorProdGrammar.start [.number] (.ok []) :=
  ⟨evalFuel_sound 30 _ _ _ (by rfl),
   evalFuel_sound 30 _ _ _ (by rfl),
   evalFuel_sound 30 _ _ _ (by rfl)⟩

/-! ### Section 4.1 Item 2: Titan Figure 4 Language Change & Predicate Fix (`main.tex:737-799`) -/

/-- Non-terminals of the Figure 4 Titan fragment (`fig:titanimport`, `main.tex:745-763`). -/
inductive TitanNT : Type where
  | program | toplevelfunc | toplevelvar | toplevelrecord | importRule | foreignRule
  | decl | localopt | exp | typeNT
  deriving DecidableEq, Repr

/-- Terminals of the Figure 4 Titan fragment (`fig:titanimport`, `main.tex:745-763`). -/
inductive TitanTerm : Type where
  | kwLocal | kwFunc | kwRecord | kwImport | kwForeign
  | name | assign | colon | lpar | rpar | strLit | number
  deriving DecidableEq, Repr

/-- Complete list of `TitanNT` non-terminals. -/
@[expose] def titanNTs : List TitanNT :=
  [.program, .toplevelfunc, .toplevelvar, .toplevelrecord, .importRule, .foreignRule,
   .decl, .localopt, .exp, .typeNT]

/-- Complete list of `TitanTerm` terminals. -/
@[expose] def titanTerms : List TitanTerm :=
  [.kwLocal, .kwFunc, .kwRecord, .kwImport, .kwForeign,
   .name, .assign, .colon, .lpar, .rpar, .strLit, .number]

private theorem mem_titanNTs (A : TitanNT) : A ∈ titanNTs := by cases A <;> decide

private theorem mem_titanTerms (a : TitanTerm) : a ∈ titanTerms := by cases a <;> decide

/-- Unlabeled Titan Figure 4 grammar without the syntactic predicates `!(IMPORT / FOREIGN)`
and `!FOREIGN` (`main.tex:745-779`). -/
@[expose] def titanUnlabeled : LabeledPEG TitanNT TitanTerm Empty where
  rules
    | .program =>
        .seq (.star (ParsingExpr.choiceList
          [.nonTerm .toplevelfunc, .nonTerm .toplevelvar, .nonTerm .toplevelrecord,
           .nonTerm .importRule, .nonTerm .foreignRule]))
          (.notPred (.anyTerm titanTerms))
    | .toplevelfunc => .seq (.term .kwFunc) (.term .name)
    | .toplevelvar =>
        ParsingExpr.seqList
          [.nonTerm .localopt, .nonTerm .decl, .term .assign, .nonTerm .exp]
    | .toplevelrecord => .seq (.term .kwRecord) (.term .name)
    | .importRule =>
        ParsingExpr.seqList
          [.term .kwLocal, .term .name, .term .assign, .term .kwImport,
           .choice (ParsingExpr.seqList [.term .lpar, .term .strLit, .term .rpar])
             (.term .strLit)]
    | .foreignRule =>
        ParsingExpr.seqList
          [.term .kwLocal, .term .name, .term .assign, .term .kwForeign, .term .kwImport,
           .choice (ParsingExpr.seqList [.term .lpar, .term .strLit, .term .rpar])
             (.term .strLit)]
    | .decl =>
        .seq (.term .name) (.opt (.seq (.term .colon) (.nonTerm .typeNT)))
    | .localopt => .opt (.term .kwLocal)
    | .exp => .choice (.term .number) (.term .name)
    | .typeNT => .term .name
  recovery := Empty.elim
  start := .nonTerm .program

/-- Titan Figure 4 grammar with the syntactic predicates `!(IMPORT / FOREIGN)` in `toplevelvar`
and `!FOREIGN` in `import` (`fig:titanimport`, `main.tex:745-774, 796-799`). -/
@[expose] def titanWithPreds : LabeledPEG TitanNT TitanTerm Empty where
  rules
    | .toplevelvar =>
        ParsingExpr.seqList
          [.nonTerm .localopt, .nonTerm .decl, .term .assign,
           .notPred (.choice (.term .kwImport) (.term .kwForeign)),
           .nonTerm .exp]
    | .importRule =>
        ParsingExpr.seqList
          [.term .kwLocal, .term .name, .term .assign,
           .notPred (.term .kwForeign), .term .kwImport,
           .choice (ParsingExpr.seqList [.term .lpar, .term .strLit, .term .rpar])
             (.term .strLit)]
    | A => titanUnlabeled.rules A
  recovery := Empty.elim
  start := .nonTerm .program

/-- Valid Titan input `local x = import "foo"` (`main.tex:787`). -/
@[expose] def titanImportInput : List TitanTerm :=
  [.kwLocal, .name, .assign, .kwImport, .strLit]

/-- Valid Titan input `local x = foreign import "foo"`. -/
@[expose] def titanForeignInput : List TitanTerm :=
  [.kwLocal, .name, .assign, .kwForeign, .kwImport, .strLit]

/-- Valid Titan input `local x = 1`. -/
@[expose] def titanVarInput : List TitanTerm :=
  [.kwLocal, .name, .assign, .number]

/-- **Major Limitation Counterexample (`main.tex:567-569, 737-788, 1168-1172`)**:
1. The non-LL(1) alternatives `toplevelvar`, `import`, and `foreign` all contain `LOCAL` in
   their `FIRST` sets (`main.tex:780-781`).
2. `titanUnlabeled` accepts the valid input `local x = import "foo"`.
3. Running Algorithm 1 on `titanUnlabeled` inserts a label inside `toplevelvar` that throws an
   error on `local x = import "foo"` instead of backtracking to `import`.
4. Consequently, `(annotate titanNTs titanTerms titanUnlabeled).fullLanguage ≠
   titanUnlabeled.fullLanguage`. -/
theorem annotate_titanUnlabeled_shrinks_language :
    Lookahead.term .kwLocal ∈ first titanUnlabeled (.nonTerm .toplevelvar) ∧
    Lookahead.term .kwLocal ∈ first titanUnlabeled (.nonTerm .importRule) ∧
    Lookahead.term .kwLocal ∈ first titanUnlabeled (.nonTerm .foreignRule) ∧
    titanImportInput ∈ titanUnlabeled.fullLanguage ∧
    (∃ l pos, Eval (annotate titanNTs titanTerms titanUnlabeled)
      (annotate titanNTs titanTerms titanUnlabeled).start titanImportInput (.err l pos)) ∧
    titanImportInput ∉ (annotate titanNTs titanTerms titanUnlabeled).fullLanguage ∧
    (annotate titanNTs titanTerms titanUnlabeled).fullLanguage ≠ titanUnlabeled.fullLanguage := by
  have hLocVar : Lookahead.term .kwLocal ∈ first titanUnlabeled (.nonTerm .toplevelvar) := by
    rw [← setOf_firstExprList_eq_first mem_titanNTs mem_titanTerms titanUnlabeled]; decide
  have hLocImp : Lookahead.term .kwLocal ∈ first titanUnlabeled (.nonTerm .importRule) := by
    rw [← setOf_firstExprList_eq_first mem_titanNTs mem_titanTerms titanUnlabeled]; decide
  have hLocFor : Lookahead.term .kwLocal ∈ first titanUnlabeled (.nonTerm .foreignRule) := by
    rw [← setOf_firstExprList_eq_first mem_titanNTs mem_titanTerms titanUnlabeled]; decide
  have hAccept : titanImportInput ∈ titanUnlabeled.fullLanguage := by
    rw [LabeledPEG.mem_fullLanguage_iff]
    exact evalFuel_sound 100 _ _ _ (by rfl)
  have hThrow :
      Eval (annotate titanNTs titanTerms titanUnlabeled)
        (annotate titanNTs titanTerms titanUnlabeled).start titanImportInput
        (.err (Sum.inr 2) [.kwImport, .strLit]) :=
    evalFuel_sound 100 _ _ _ (by rfl)
  have hNotMem : titanImportInput ∉ (annotate titanNTs titanTerms titanUnlabeled).fullLanguage := by
    intro hmem
    rw [LabeledPEG.mem_fullLanguage_iff] at hmem
    exact absurd (eval_deterministic hThrow hmem) (by simp)
  have hNeq :
      (annotate titanNTs titanTerms titanUnlabeled).fullLanguage ≠ titanUnlabeled.fullLanguage := by
    intro heq
    exact hNotMem (heq ▸ hAccept)
  exact ⟨hLocVar, hLocImp, hLocFor, hAccept, ⟨Sum.inr 2, [.kwImport, .strLit], hThrow⟩,
    hNotMem, hNeq⟩

/-- **Predicate Fix Theorem (`fig:titanimport`, `main.tex:769-774, 796-799`)**: adding the
syntactic predicates `!(IMPORT / FOREIGN)` in `toplevelvar` and `!FOREIGN` in `import` allows
the Algorithm 1-annotated grammar to accept `local x = import "foo"`,
`local x = foreign import "foo"`, and `local x = 1` with zero errors logged under `EvalRec`. -/
theorem annotate_titanWithPreds_accepts_valid_inputs :
    let G' := annotate titanNTs titanTerms titanWithPreds
    EvalRec G' G'.start titanImportInput (.ok []) [] ∧
    EvalRec G' G'.start titanForeignInput (.ok []) [] ∧
    EvalRec G' G'.start titanVarInput (.ok []) [] :=
  ⟨evalRecFuel_sound 100 _ _ _ _ (by rfl),
   evalRecFuel_sound 100 _ _ _ _ (by rfl),
   evalRecFuel_sound 100 _ _ _ _ (by rfl)⟩

/-! ### Section 4.2: Modified Repetition Recovery (`main.tex:844-882`) -/

/-- Non-terminals for the Section 4.2 top-level repetition recovery model (`main.tex:844-882`). -/
inductive RepNT : Type where
  | program | declStmt
  deriving DecidableEq, Repr

/-- Terminals for the Section 4.2 top-level repetition recovery model (`= nil`,
`main.tex:846-864`). -/
inductive RepTerm : Type where
  | kwLocal | name | assign | kwNil
  deriving DecidableEq, Repr

/-- Complete list of `RepNT` non-terminals. -/
@[expose] def repNTs : List RepNT := [.program, .declStmt]

/-- Complete list of `RepTerm` terminals. -/
@[expose] def repTerms : List RepTerm := [.kwLocal, .name, .assign, .kwNil]

/-- Top-level repetition grammar `program ← (declStmt)* !.` modeling rule `program` of Titan
(`main.tex:860-864`). -/
@[expose] def repGrammar : LabeledPEG RepNT RepTerm Empty where
  rules
    | .program => .seq (.star (.nonTerm .declStmt)) (.notPred (.anyTerm repTerms))
    | .declStmt => ParsingExpr.seqList [.term .kwLocal, .term .name, .term .assign, .term .kwNil]
  recovery := Empty.elim
  start := .nonTerm .program

/-- Input with trailing stray tokens `= nil` after a valid declaration (`local x = nil = nil`,
analogous to `main.tex:846-864`). -/
@[expose] def repTrailingErrorInput : List RepTerm :=
  [.kwLocal, .name, .assign, .kwNil, .assign, .kwNil]

/-- Annotated `repGrammar` upgraded with Section 4.2's modified repetition pattern
`(!flw [declStmt]^l)*` (`main.tex:874`) and its synchronizing recovery expression `(!flw .)*`
where `flw = {eof}`. -/
@[expose] def repGrammarModified : LabeledPEG RepNT RepTerm (Empty ⊕ ℕ) where
  rules
    | .program =>
        .seq (modifiedStarExpr repTerms [.eof] (.nonTerm .declStmt) 99)
          (.notPred (.anyTerm repTerms))
    | .declStmt => (annotate repNTs repTerms repGrammar).rules .declStmt
  recovery
    | .inr 99 => some (recoveryExpr repTerms [.eof])
    | l => (annotate repNTs repTerms repGrammar).recovery l
  start := .nonTerm .program

/-- **Section 4.2 Repetition Recovery Comparison (`main.tex:844-882`)**:
1. Under standard Algorithm 1 (`annotate repNTs repTerms repGrammar`), the repetition exits
   early on the trailing stray `= nil`, leaving unconsumed input so `!.` fails without recovery.
2. Under the Section 4.2 modified repetition `(!flw [p₁]^l)*`, the stray `= nil` throws the
   recovery label (`Sum.inr 99`), whose recovery expression `(!flw .)*` synchronizes to EOF,
   allowing parsing to complete with `.ok []` and log the syntax error at `[=, nil]`. -/
theorem repRecovery_standard_fails_vs_modified_recovers :
    EvalRec (annotate repNTs repTerms repGrammar)
      (annotate repNTs repTerms repGrammar).start repTrailingErrorInput .fail [] ∧
    EvalRec repGrammarModified repGrammarModified.start repTrailingErrorInput
      (.ok []) [(Sum.inr 99, [.assign, .kwNil])] :=
  ⟨evalRecFuel_sound 100 _ _ _ _ (by rfl),
   evalRecFuel_sound 100 _ _ _ _ (by rfl)⟩

end Papers.arxiv_2507_03629

end
