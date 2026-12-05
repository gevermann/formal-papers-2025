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

public import Mathlib.Computability.Language
public import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Common

/-!
# Labeled Parsing Expression Grammars and Error Recovery Semantics

This module formalizes Section 2 (`sec:pegs`, `main.tex:211-450`) of *Towards Automatic Error
Recovery in Parsing Expression Grammars* (`arXiv:2507.03629`) by Sérgio Queiroz de Medeiros and
Fabio Mascarenhas.

## Main definitions

* `ParsingExpr`: abstract syntax of parsing expressions with labeled failures (`main.tex:269-272`).
* `LabeledPEG`: a labeled PEG `(V, T, P, L, R, fail, p_S)` (`main.tex:250-257`).
* `ParseOutcome`: outcome of evaluating a parsing expression (remaining suffix, regular `fail`,
  or a labeled error `(l, pos)`).
* `Eval`: big-step operational semantics of labeled PEGs without recovery (`main.tex:262-299`).
* `EvalRec`: big-step operational semantics of labeled PEGs with recovery expressions and error
  logging (`main.tex:287-290, 407-410`).
* `LabeledPEG.fullLanguage`, `LabeledPEG.prefixLanguage`: recognized `Mathlib` `Language T`.
* `skipUntil`: synchronizing prefix-skipping specification of `(!flw .)*`.

## Main results

* `eval_deterministic`, `evalRec_deterministic`: determinism of labeled PEG semantics.
* `eval_ok_isSuffix`, `eval_err_isSuffix`, `evalRec_ok_isSuffix`: suffix consumption invariants.
* `eval_unlabeled_ne_err`, `evalRec_of_recovery_none`: conservative extension over standard PEGs.
* `evalRec_ok_of_eval`, `evalRec_fail_of_eval`: error-free parses lift unchanged under recovery.
* `eval_labeled_ok`, `eval_labeled_fail`, `eval_labeled_err`: semantics of `[p]^l`.
* `eval_recoveryStar`: exact termination and synchronization behavior of `(!S .)*`.
-/

public section

namespace Papers.arxiv_2507_03629

universe u v w w'

/-- Abstract syntax of parsing expressions with labeled failures (`main.tex:269-272`):
`p = ε | a | A | p₁ p₂ | p₁ / p₂ | p* | !p | ⇑^l`. -/
inductive ParsingExpr (V : Type u) (T : Type v) (L : Type w) : Type (max u v w) where
  /-- Empty expression `ε`, matching without consuming input. -/
  | eps : ParsingExpr V T L
  /-- Terminal `a ∈ T`, matching and consuming `a`. -/
  | term (a : T) : ParsingExpr V T L
  /-- Non-terminal `A ∈ V`, invoking production `P(A)`. -/
  | nonTerm (A : V) : ParsingExpr V T L
  /-- Concatenation (sequence) `p₁ p₂`. -/
  | seq (p₁ p₂ : ParsingExpr V T L) : ParsingExpr V T L
  /-- Ordered choice `p₁ / p₂`. -/
  | choice (p₁ p₂ : ParsingExpr V T L) : ParsingExpr V T L
  /-- Greedy repetition `p*`. -/
  | star (p : ParsingExpr V T L) : ParsingExpr V T L
  /-- Negative lookahead predicate `!p`. -/
  | notPred (p : ParsingExpr V T L) : ParsingExpr V T L
  /-- Explicit labeled failure `⇑^l` for `l ∈ L`. -/
  | throw (l : L) : ParsingExpr V T L
  deriving DecidableEq, Repr

namespace ParsingExpr

/-- Syntactic sugar `[p]^l := p / ⇑^l` (`main.tex:323`). -/
@[expose] def labeled {V : Type u} {T : Type v} {L : Type w}
    (p : ParsingExpr V T L) (l : L) : ParsingExpr V T L :=
  .choice p (.throw l)

/-- Syntactic sugar `p? := p / ε` (`main.tex:758, 885`). -/
@[expose] def opt {V : Type u} {T : Type v} {L : Type w}
    (p : ParsingExpr V T L) : ParsingExpr V T L :=
  .choice p .eps

/-- Syntactic sugar `&p := !(!p)` (`main.tex:715`). -/
@[expose] def andPred {V : Type u} {T : Type v} {L : Type w}
    (p : ParsingExpr V T L) : ParsingExpr V T L :=
  .notPred (.notPred p)

/-- Syntactic sugar `p+ := p p*` (`main.tex:885`). -/
@[expose] def plus {V : Type u} {T : Type v} {L : Type w}
    (p : ParsingExpr V T L) : ParsingExpr V T L :=
  .seq p (.star p)

/-- Parsing expression that always produces regular `fail` without consuming input (`!ε`). -/
@[expose] def failExpr {V : Type u} {T : Type v} {L : Type w} : ParsingExpr V T L :=
  .notPred .eps

/-- Ordered choice over a finite list of terminals; matches any terminal in the list. -/
@[expose] def matchAnyOf {V : Type u} {T : Type v} {L : Type w} :
    List T → ParsingExpr V T L
  | [] => failExpr
  | [a] => .term a
  | a :: as => .choice (.term a) (matchAnyOf as)

/-- The wildcard parsing expression `.` matching any terminal from a complete terminal list
(`main.tex:424`). -/
@[expose] def anyTerm {V : Type u} {T : Type v} {L : Type w}
    (allTerms : List T) : ParsingExpr V T L :=
  matchAnyOf allTerms

/-- Right-nested sequence of a list of parsing expressions. -/
@[expose] def seqList {V : Type u} {T : Type v} {L : Type w} :
    List (ParsingExpr V T L) → ParsingExpr V T L
  | [] => .eps
  | [p] => p
  | p :: ps => .seq p (seqList ps)

/-- Right-nested ordered choice of a list of parsing expressions. -/
@[expose] def choiceList {V : Type u} {T : Type v} {L : Type w} :
    List (ParsingExpr V T L) → ParsingExpr V T L
  | [] => failExpr
  | [p] => p
  | p :: ps => .choice p (choiceList ps)

/-- Map failure labels along `f : L → L'`. -/
@[expose] def mapLabel {V : Type u} {T : Type v} {L : Type w} {L' : Type w'}
    (f : L → L') : ParsingExpr V T L → ParsingExpr V T L'
  | .eps => .eps
  | .term a => .term a
  | .nonTerm A => .nonTerm A
  | .seq p₁ p₂ => .seq (p₁.mapLabel f) (p₂.mapLabel f)
  | .choice p₁ p₂ => .choice (p₁.mapLabel f) (p₂.mapLabel f)
  | .star p => .star (p.mapLabel f)
  | .notPred p => .notPred (p.mapLabel f)
  | .throw l => .throw (f l)

/-- Predicate stating that a parsing expression contains no `throw` (`⇑^l`) subexpressions. -/
@[expose] def IsUnlabeled {V : Type u} {T : Type v} {L : Type w} :
    ParsingExpr V T L → Prop
  | .eps => True
  | .term _ => True
  | .nonTerm _ => True
  | .seq p₁ p₂ => p₁.IsUnlabeled ∧ p₂.IsUnlabeled
  | .choice p₁ p₂ => p₁.IsUnlabeled ∧ p₂.IsUnlabeled
  | .star p => p.IsUnlabeled
  | .notPred p => p.IsUnlabeled
  | .throw _ => False

/-- Predicate stating that a parsing expression contains no negative lookahead `!p`. -/
@[expose] def IsPredicateFree {V : Type u} {T : Type v} {L : Type w} :
    ParsingExpr V T L → Prop
  | .eps => True
  | .term _ => True
  | .nonTerm _ => True
  | .seq p₁ p₂ => p₁.IsPredicateFree ∧ p₂.IsPredicateFree
  | .choice p₁ p₂ => p₁.IsPredicateFree ∧ p₂.IsPredicateFree
  | .star p => p.IsPredicateFree
  | .notPred _ => False
  | .throw _ => True

/-- Erase `[p]^l = p / ⇑^l` annotations (where `l` is an inserted `Sum.inr` label), recovering
the underlying expression over original labels `L`. -/
@[expose] def eraseInsertedLabels {V : Type u} {T : Type v} {L : Type w} {L' : Type w'} :
    ParsingExpr V T (L ⊕ L') → ParsingExpr V T L
  | .eps => .eps
  | .term a => .term a
  | .nonTerm A => .nonTerm A
  | .seq p₁ p₂ => .seq p₁.eraseInsertedLabels p₂.eraseInsertedLabels
  | .choice p₁ (.throw (.inr _)) => p₁.eraseInsertedLabels
  | .choice p₁ p₂ => .choice p₁.eraseInsertedLabels p₂.eraseInsertedLabels
  | .star p => .star p.eraseInsertedLabels
  | .notPred p => .notPred p.eraseInsertedLabels
  | .throw (.inl l) => .throw l
  | .throw (.inr _) => failExpr

/-- Count the number of `throw` (`⇑^l`) occurrences in a parsing expression. -/
@[expose] def throwCount {V : Type u} {T : Type v} {L : Type w} :
    ParsingExpr V T L → ℕ
  | .eps => 0
  | .term _ => 0
  | .nonTerm _ => 0
  | .seq p₁ p₂ => p₁.throwCount + p₂.throwCount
  | .choice p₁ p₂ => p₁.throwCount + p₂.throwCount
  | .star p => p.throwCount
  | .notPred p => p.throwCount
  | .throw _ => 1

/-- Compare two parsing expressions for structural equality modulo label identities
(identifying all `throw l` nodes regardless of label name). -/
@[expose] def eraseAllLabelNames {V : Type u} {T : Type v} {L : Type w}
    (p : ParsingExpr V T L) : ParsingExpr V T Unit :=
  p.mapLabel (fun _ ↦ ())

/-- Mapping labels by the identity function leaves a parsing expression unchanged. -/
@[simp]
theorem mapLabel_id {V : Type u} {T : Type v} {L : Type w} (p : ParsingExpr V T L) :
    p.mapLabel id = p := by
  induction p with
  | eps | term _ | nonTerm _ | throw _ => rfl
  | seq _ _ ih₁ ih₂ => simp [mapLabel, ih₁, ih₂]
  | choice _ _ ih₁ ih₂ => simp [mapLabel, ih₁, ih₂]
  | star _ ih => simp [mapLabel, ih]
  | notPred _ ih => simp [mapLabel, ih]

/-- Mapping labels distributes over function composition. -/
@[simp]
theorem mapLabel_comp {V : Type u} {T : Type v} {L : Type w} {L' : Type w'} {L'' : Type*}
    (g : L' → L'') (f : L → L') (p : ParsingExpr V T L) :
    (p.mapLabel f).mapLabel g = p.mapLabel (g ∘ f) := by
  induction p with
  | eps | term _ | nonTerm _ | throw _ => rfl
  | seq _ _ ih₁ ih₂ => simp [mapLabel, ih₁, ih₂]
  | choice _ _ ih₁ ih₂ => simp [mapLabel, ih₁, ih₂]
  | star _ ih => simp [mapLabel, ih]
  | notPred _ ih => simp [mapLabel, ih]

/-- Erasing inserted (`Sum.inr`) labels from an unannotated lifted expression recovers the
original expression. -/
theorem eraseInsertedLabels_mapLabel_inl {V : Type u} {T : Type v} {L : Type w} {L' : Type w'}
    (p : ParsingExpr V T L) :
    (p.mapLabel (Sum.inl (β := L'))).eraseInsertedLabels = p := by
  induction p with
  | eps | term _ | nonTerm _ | throw _ => rfl
  | seq _ _ ih₁ ih₂ => simp [mapLabel, eraseInsertedLabels, ih₁, ih₂]
  | choice p₁ p₂ ih₁ ih₂ =>
    cases p₂ <;> simp [mapLabel, eraseInsertedLabels] at ih₂ ⊢ <;> simp [ih₁, ih₂]
  | star _ ih => simp [mapLabel, eraseInsertedLabels, ih]
  | notPred _ ih => simp [mapLabel, eraseInsertedLabels, ih]

/-- Mapping labels preserves unlabeledness. -/
theorem isUnlabeled_mapLabel {V : Type u} {T : Type v} {L : Type w} {L' : Type w'}
    (f : L → L') {p : ParsingExpr V T L} (h : p.IsUnlabeled) :
    (p.mapLabel f).IsUnlabeled := by
  induction p with
  | eps | term _ | nonTerm _ => trivial
  | throw _ => exact False.elim h
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | choice _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | star _ ih => exact ih h
  | notPred _ ih => exact ih h

/-- Mapping labels preserves predicate-freeness. -/
theorem isPredicateFree_mapLabel {V : Type u} {T : Type v} {L : Type w} {L' : Type w'}
    (f : L → L') {p : ParsingExpr V T L} (h : p.IsPredicateFree) :
    (p.mapLabel f).IsPredicateFree := by
  induction p with
  | eps | term _ | nonTerm _ | throw _ => trivial
  | notPred _ => exact False.elim h
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | choice _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | star _ ih => exact ih h

/-- A labeled expression `[p]^l` is never syntactically equal to a bare `throw` expression. -/
theorem labeled_ne_throw {V : Type u} {T : Type v} {L : Type w}
    (p : ParsingExpr V T L) (l l' : L) : p.labeled l ≠ .throw l' :=
  fun h ↦ nomatch h

/-- `eraseInsertedLabels` distributes over `seq`. -/
@[simp]
theorem eraseInsertedLabels_seq {V : Type u} {T : Type v} {L : Type w} {L' : Type w'}
    (p₁ p₂ : ParsingExpr V T (L ⊕ L')) :
    (ParsingExpr.seq p₁ p₂).eraseInsertedLabels =
      .seq p₁.eraseInsertedLabels p₂.eraseInsertedLabels := rfl

/-- `eraseInsertedLabels` strips an outer inserted `[p]^(Sum.inr k)` annotation. -/
@[simp]
theorem eraseInsertedLabels_labeled_inr {V : Type u} {T : Type v} {L : Type w} {L' : Type w'}
    (p : ParsingExpr V T (L ⊕ L')) (k : L') :
    (p.labeled (Sum.inr k)).eraseInsertedLabels = p.eraseInsertedLabels := rfl

/-- `eraseInsertedLabels` distributes over `choice` when the right branch is not an inserted
`throw`. -/
theorem eraseInsertedLabels_choice_of_ne {V : Type u} {T : Type v} {L : Type w} {L' : Type w'}
    {p₁ p₂ : ParsingExpr V T (L ⊕ L')} (hne : ∀ k : L', p₂ ≠ .throw (Sum.inr k)) :
    (ParsingExpr.choice p₁ p₂).eraseInsertedLabels =
      .choice p₁.eraseInsertedLabels p₂.eraseInsertedLabels := by
  cases p₂ with
  | throw l =>
    cases l with
    | inl _ => rfl
    | inr k => exact (hne k rfl).elim
  | eps | term _ | nonTerm _ | seq _ _ | choice _ _ | star _ | notPred _ => rfl

/-- `eraseInsertedLabels` distributes over `star`. -/
@[simp]
theorem eraseInsertedLabels_star {V : Type u} {T : Type v} {L : Type w} {L' : Type w'}
    (p : ParsingExpr V T (L ⊕ L')) :
    (ParsingExpr.star p).eraseInsertedLabels = .star p.eraseInsertedLabels := rfl

/-- `eraseInsertedLabels` distributes over `notPred`. -/
@[simp]
theorem eraseInsertedLabels_notPred {V : Type u} {T : Type v} {L : Type w} {L' : Type w'}
    (p : ParsingExpr V T (L ⊕ L')) :
    (ParsingExpr.notPred p).eraseInsertedLabels = .notPred p.eraseInsertedLabels := rfl

end ParsingExpr

/-- A labeled Parsing Expression Grammar `G = (V, T, P, L, R, fail, p_S)` (`main.tex:250-257`).
Here `fail ∉ L` is represented disjointly in `ParseOutcome.fail` vs `ParseOutcome.err l`, and
`recovery` maps each label `l ∈ L` to an optional recovery expression `R(l)`. -/
@[ext]
structure LabeledPEG (V : Type u) (T : Type v) (L : Type w) : Type (max u v w) where
  /-- Total production function `P : V → ParsingExpr V T L`. -/
  rules : V → ParsingExpr V T L
  /-- Recovery expression map `R : L → Option (ParsingExpr V T L)`. -/
  recovery : L → Option (ParsingExpr V T L)
  /-- Initial parsing expression `p_S`. -/
  start : ParsingExpr V T L

namespace LabeledPEG

/-- A labeled PEG is unlabeled if no production rule and neither `start` contains `throw`. -/
def IsUnlabeled {V : Type u} {T : Type v} {L : Type w} (G : LabeledPEG V T L) : Prop :=
  (∀ A : V, (G.rules A).IsUnlabeled) ∧ G.start.IsUnlabeled

/-- Characterization of `LabeledPEG.IsUnlabeled`. -/
theorem isUnlabeled_iff {V : Type u} {T : Type v} {L : Type w} (G : LabeledPEG V T L) :
    G.IsUnlabeled ↔ (∀ A : V, (G.rules A).IsUnlabeled) ∧ G.start.IsUnlabeled :=
  Iff.rfl

/-- A labeled PEG is predicate-free if no production rule and neither `start` contains `!p`. -/
def IsPredicateFree {V : Type u} {T : Type v} {L : Type w} (G : LabeledPEG V T L) : Prop :=
  (∀ A : V, (G.rules A).IsPredicateFree) ∧ G.start.IsPredicateFree

/-- Characterization of `LabeledPEG.IsPredicateFree`. -/
theorem isPredicateFree_iff {V : Type u} {T : Type v} {L : Type w} (G : LabeledPEG V T L) :
    G.IsPredicateFree ↔ (∀ A : V, (G.rules A).IsPredicateFree) ∧ G.start.IsPredicateFree :=
  Iff.rfl

/-- Replace the recovery map of a labeled PEG while keeping all rules and `start` unchanged. -/
@[expose] def withRecovery {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (R : L → Option (ParsingExpr V T L)) : LabeledPEG V T L where
  rules := G.rules
  recovery := R
  start := G.start

/-- Strip all recovery expressions (`R := fun _ ↦ none`). -/
@[expose] def withoutRecovery {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) : LabeledPEG V T L :=
  G.withRecovery (fun _ ↦ none)

end LabeledPEG

/-- Outcome of evaluating a labeled parsing expression on an input string (`main.tex:262-264`):
either consuming a prefix and returning the remaining suffix (`ok rest`), producing a regular
backtracking failure (`fail`), or throwing a failure label `l ∈ L` at remaining suffix `pos`
(`err l pos`). -/
inductive ParseOutcome (T : Type v) (L : Type w) : Type (max v w) where
  /-- Successful match returning the unconsumed suffix `rest`. -/
  | ok (rest : List T) : ParseOutcome T L
  /-- Regular failure (`fail`), triggering backtracking in `/` and `*`. -/
  | fail : ParseOutcome T L
  /-- Labeled error `l ∈ L` thrown at input position (remaining suffix) `pos`. -/
  | err (l : L) (pos : List T) : ParseOutcome T L
  deriving DecidableEq, Repr

/-- Big-step operational semantics of labeled PEGs without error recovery (`main.tex:262-299`).
Labels `l ∈ L` propagate through concatenation, ordered choice, and repetition, while `!p`
captures any label (both `fail` and `l ∈ L`) and turns it into success without consuming input. -/
inductive Eval {V : Type u} {T : Type v} {L : Type w} (G : LabeledPEG V T L) :
    ParsingExpr V T L → List T → ParseOutcome T L → Prop where
  | eps (s : List T) :
      Eval G .eps s (.ok s)
  | term_ok (a : T) (rest : List T) :
      Eval G (.term a) (a :: rest) (.ok rest)
  | term_fail_nil (a : T) :
      Eval G (.term a) [] .fail
  | term_fail_ne (a b : T) (rest : List T) (h : a ≠ b) :
      Eval G (.term a) (b :: rest) .fail
  | nonTerm (A : V) (s : List T) (res : ParseOutcome T L) :
      Eval G (G.rules A) s res →
      Eval G (.nonTerm A) s res
  | seq_ok (p₁ p₂ : ParsingExpr V T L) (s s₁ : List T) (res : ParseOutcome T L) :
      Eval G p₁ s (.ok s₁) →
      Eval G p₂ s₁ res →
      Eval G (.seq p₁ p₂) s res
  | seq_fail (p₁ p₂ : ParsingExpr V T L) (s : List T) :
      Eval G p₁ s .fail →
      Eval G (.seq p₁ p₂) s .fail
  | seq_err (p₁ p₂ : ParsingExpr V T L) (s pos : List T) (l : L) :
      Eval G p₁ s (.err l pos) →
      Eval G (.seq p₁ p₂) s (.err l pos)
  | choice_ok (p₁ p₂ : ParsingExpr V T L) (s s' : List T) :
      Eval G p₁ s (.ok s') →
      Eval G (.choice p₁ p₂) s (.ok s')
  | choice_fail (p₁ p₂ : ParsingExpr V T L) (s : List T) (res : ParseOutcome T L) :
      Eval G p₁ s .fail →
      Eval G p₂ s res →
      Eval G (.choice p₁ p₂) s res
  | choice_err (p₁ p₂ : ParsingExpr V T L) (s pos : List T) (l : L) :
      Eval G p₁ s (.err l pos) →
      Eval G (.choice p₁ p₂) s (.err l pos)
  | star_ok (p : ParsingExpr V T L) (s s₁ : List T) (res : ParseOutcome T L) :
      Eval G p s (.ok s₁) →
      Eval G (.star p) s₁ res →
      Eval G (.star p) s res
  | star_fail (p : ParsingExpr V T L) (s : List T) :
      Eval G p s .fail →
      Eval G (.star p) s (.ok s)
  | star_err (p : ParsingExpr V T L) (s pos : List T) (l : L) :
      Eval G p s (.err l pos) →
      Eval G (.star p) s (.err l pos)
  | notPred_ok (p : ParsingExpr V T L) (s s' : List T) :
      Eval G p s (.ok s') →
      Eval G (.notPred p) s .fail
  | notPred_fail (p : ParsingExpr V T L) (s : List T) :
      Eval G p s .fail →
      Eval G (.notPred p) s (.ok s)
  | notPred_err (p : ParsingExpr V T L) (s pos : List T) (l : L) :
      Eval G p s (.err l pos) →
      Eval G (.notPred p) s (.ok s)
  | throw (l : L) (s : List T) :
      Eval G (.throw l) s (.err l s)

/-- Big-step operational semantics of labeled PEGs with recovery expressions (`main.tex:287-290,
407-410`). When `⇑^l` is thrown at suffix `s`, the error `(l, s)` is logged; if `G.recovery l`
is `some p_r`, parsing resumes by evaluating `p_r` at `s`. Syntactic predicates `!p` evaluate
`p` without recovery and do not log spurious errors (`main.tex:296-299`). -/
inductive EvalRec {V : Type u} {T : Type v} {L : Type w} (G : LabeledPEG V T L) :
    ParsingExpr V T L → List T → ParseOutcome T L → List (L × List T) → Prop where
  | eps (s : List T) :
      EvalRec G .eps s (.ok s) []
  | term_ok (a : T) (rest : List T) :
      EvalRec G (.term a) (a :: rest) (.ok rest) []
  | term_fail_nil (a : T) :
      EvalRec G (.term a) [] .fail []
  | term_fail_ne (a b : T) (rest : List T) (h : a ≠ b) :
      EvalRec G (.term a) (b :: rest) .fail []
  | nonTerm (A : V) (s : List T) (res : ParseOutcome T L) (log : List (L × List T)) :
      EvalRec G (G.rules A) s res log →
      EvalRec G (.nonTerm A) s res log
  | seq_ok (p₁ p₂ : ParsingExpr V T L) (s s₁ : List T) (res : ParseOutcome T L)
      (log₁ log₂ : List (L × List T)) :
      EvalRec G p₁ s (.ok s₁) log₁ →
      EvalRec G p₂ s₁ res log₂ →
      EvalRec G (.seq p₁ p₂) s res (log₁ ++ log₂)
  | seq_fail (p₁ p₂ : ParsingExpr V T L) (s : List T) (log₁ : List (L × List T)) :
      EvalRec G p₁ s .fail log₁ →
      EvalRec G (.seq p₁ p₂) s .fail log₁
  | seq_err (p₁ p₂ : ParsingExpr V T L) (s pos : List T) (l : L)
      (log₁ : List (L × List T)) :
      EvalRec G p₁ s (.err l pos) log₁ →
      EvalRec G (.seq p₁ p₂) s (.err l pos) log₁
  | choice_ok (p₁ p₂ : ParsingExpr V T L) (s s' : List T) (log₁ : List (L × List T)) :
      EvalRec G p₁ s (.ok s') log₁ →
      EvalRec G (.choice p₁ p₂) s (.ok s') log₁
  | choice_fail (p₁ p₂ : ParsingExpr V T L) (s : List T) (res : ParseOutcome T L)
      (log₁ log₂ : List (L × List T)) :
      EvalRec G p₁ s .fail log₁ →
      EvalRec G p₂ s res log₂ →
      EvalRec G (.choice p₁ p₂) s res log₂
  | choice_err (p₁ p₂ : ParsingExpr V T L) (s pos : List T) (l : L)
      (log₁ : List (L × List T)) :
      EvalRec G p₁ s (.err l pos) log₁ →
      EvalRec G (.choice p₁ p₂) s (.err l pos) log₁
  | star_ok (p : ParsingExpr V T L) (s s₁ : List T) (res : ParseOutcome T L)
      (log₁ log₂ : List (L × List T)) :
      EvalRec G p s (.ok s₁) log₁ →
      EvalRec G (.star p) s₁ res log₂ →
      EvalRec G (.star p) s res (log₁ ++ log₂)
  | star_fail (p : ParsingExpr V T L) (s : List T) (log₁ : List (L × List T)) :
      EvalRec G p s .fail log₁ →
      EvalRec G (.star p) s (.ok s) []
  | star_err (p : ParsingExpr V T L) (s pos : List T) (l : L)
      (log₁ : List (L × List T)) :
      EvalRec G p s (.err l pos) log₁ →
      EvalRec G (.star p) s (.err l pos) log₁
  | notPred_ok (p : ParsingExpr V T L) (s s' : List T) :
      Eval G p s (.ok s') →
      EvalRec G (.notPred p) s .fail []
  | notPred_fail (p : ParsingExpr V T L) (s : List T) :
      Eval G p s .fail →
      EvalRec G (.notPred p) s (.ok s) []
  | notPred_err (p : ParsingExpr V T L) (s pos : List T) (l : L) :
      Eval G p s (.err l pos) →
      EvalRec G (.notPred p) s (.ok s) []
  | throw_none (l : L) (s : List T) :
      G.recovery l = none →
      EvalRec G (.throw l) s (.err l s) [(l, s)]
  | throw_some (l : L) (s : List T) (pr : ParsingExpr V T L)
      (res : ParseOutcome T L) (log : List (L × List T)) :
      G.recovery l = some pr →
      EvalRec G pr s res log →
      EvalRec G (.throw l) s res ((l, s) :: log)

namespace LabeledPEG

/-- The full-input language recognized by a labeled PEG without recovery: all strings completely
consumed by `G.start` (`main.tex:357-358`). -/
def fullLanguage {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) : Language T :=
  { w | Eval G G.start w (.ok []) }

/-- The prefix language recognized by a labeled PEG without recovery: all strings on which
`G.start` succeeds (possibly leaving an unconsumed suffix). -/
def prefixLanguage {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) : Language T :=
  { w | ∃ s', Eval G G.start w (.ok s') }

/-- Membership characterization for `LabeledPEG.fullLanguage`. -/
theorem mem_fullLanguage_iff {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (w : List T) :
    w ∈ G.fullLanguage ↔ Eval G G.start w (.ok []) :=
  Iff.rfl

/-- Membership characterization for `LabeledPEG.prefixLanguage`. -/
theorem mem_prefixLanguage_iff {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (w : List T) :
    w ∈ G.prefixLanguage ↔ ∃ s', Eval G G.start w (.ok s') :=
  Iff.rfl

/-- Every string in the full language belongs to the prefix language. -/
theorem fullLanguage_le_prefixLanguage {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) :
    G.fullLanguage ≤ G.prefixLanguage :=
  fun _ hw ↦ ⟨[], hw⟩

/-- Inclusion characterization for `LabeledPEG.fullLanguage`. -/
theorem fullLanguage_le_iff {V : Type u} {V' : Type*} {T : Type v} {L : Type w} {L' : Type w'}
    (G₁ : LabeledPEG V T L) (G₂ : LabeledPEG V' T L') :
    G₁.fullLanguage ≤ G₂.fullLanguage ↔
      ∀ w : List T, Eval G₁ G₁.start w (.ok []) → Eval G₂ G₂.start w (.ok []) :=
  Iff.rfl

/-- Inclusion characterization for `LabeledPEG.prefixLanguage`. -/
theorem prefixLanguage_le_iff {V : Type u} {V' : Type*} {T : Type v} {L : Type w} {L' : Type w'}
    (G₁ : LabeledPEG V T L) (G₂ : LabeledPEG V' T L') :
    G₁.prefixLanguage ≤ G₂.prefixLanguage ↔
      ∀ w s', Eval G₁ G₁.start w (.ok s') → ∃ s'', Eval G₂ G₂.start w (.ok s'') := by
  constructor
  · intro h w s' hw
    exact h ⟨s', hw⟩
  · rintro h w ⟨s', hw⟩
    exact h w s' hw

end LabeledPEG

/-- Non-recovering labeled PEG evaluation is deterministic. -/
theorem eval_deterministic {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {s : List T}
    {r₁ r₂ : ParseOutcome T L}
    (h₁ : Eval G p s r₁) (h₂ : Eval G p s r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | eps s =>
    cases h₂
    rfl
  | term_ok a rest =>
    cases h₂ with
    | term_ok => rfl
    | term_fail_ne _ _ _ hne => exact (hne rfl).elim
  | term_fail_nil a =>
    cases h₂
    rfl
  | term_fail_ne a b rest hne =>
    cases h₂ with
    | term_ok => exact (hne rfl).elim
    | term_fail_ne => rfl
  | nonTerm A s res _ ih =>
    cases h₂ with
    | nonTerm _ _ _ h₂' => exact ih h₂'
  | seq_ok p₁ p₂ s s₁ res _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq_ok _ _ _ s₁' _ h₁' h₂' =>
      have hs := ih₁ h₁'
      cases hs
      exact ih₂ h₂'
    | seq_fail _ _ _ h₁' => exact absurd (ih₁ h₁') (by simp)
    | seq_err _ _ _ _ _ h₁' => exact absurd (ih₁ h₁') (by simp)
  | seq_fail p₁ p₂ s _ ih =>
    cases h₂ with
    | seq_ok _ _ _ _ _ h₁' _ => exact absurd (ih h₁') (by simp)
    | seq_fail => rfl
    | seq_err _ _ _ _ _ h₁' => exact absurd (ih h₁') (by simp)
  | seq_err p₁ p₂ s pos l _ ih =>
    cases h₂ with
    | seq_ok _ _ _ _ _ h₁' _ => exact absurd (ih h₁') (by simp)
    | seq_fail _ _ _ h₁' => exact absurd (ih h₁') (by simp)
    | seq_err _ _ _ _ _ h₁' => exact ih h₁'
  | choice_ok p₁ p₂ s s' _ ih =>
    cases h₂ with
    | choice_ok _ _ _ _ h₁' => exact ih h₁'
    | choice_fail _ _ _ _ h₁' _ => exact absurd (ih h₁') (by simp)
    | choice_err _ _ _ _ _ h₁' => exact absurd (ih h₁') (by simp)
  | choice_fail p₁ p₂ s res _ _ ih₁ ih₂ =>
    cases h₂ with
    | choice_ok _ _ _ _ h₁' => exact absurd (ih₁ h₁') (by simp)
    | choice_fail _ _ _ _ _ h₂' => exact ih₂ h₂'
    | choice_err _ _ _ _ _ h₁' => exact absurd (ih₁ h₁') (by simp)
  | choice_err p₁ p₂ s pos l _ ih =>
    cases h₂ with
    | choice_ok _ _ _ _ h₁' => exact absurd (ih h₁') (by simp)
    | choice_fail _ _ _ _ h₁' _ => exact absurd (ih h₁') (by simp)
    | choice_err _ _ _ _ _ h₁' => exact ih h₁'
  | star_ok p s s₁ res _ _ ih₁ ih₂ =>
    cases h₂ with
    | star_ok _ _ s₁' _ h₁' h₂' =>
      have hs := ih₁ h₁'
      cases hs
      exact ih₂ h₂'
    | star_fail _ _ h₁' => exact absurd (ih₁ h₁') (by simp)
    | star_err _ _ _ _ h₁' => exact absurd (ih₁ h₁') (by simp)
  | star_fail p s _ ih =>
    cases h₂ with
    | star_ok _ _ _ _ h₁' _ => exact absurd (ih h₁') (by simp)
    | star_fail => rfl
    | star_err _ _ _ _ h₁' => exact absurd (ih h₁') (by simp)
  | star_err p s pos l _ ih =>
    cases h₂ with
    | star_ok _ _ _ _ h₁' _ => exact absurd (ih h₁') (by simp)
    | star_fail _ _ h₁' => exact absurd (ih h₁') (by simp)
    | star_err _ _ _ _ h₁' => exact ih h₁'
  | notPred_ok p s s' _ ih =>
    cases h₂ with
    | notPred_ok => rfl
    | notPred_fail _ _ h' => exact absurd (ih h') (by simp)
    | notPred_err _ _ _ _ h' => exact absurd (ih h') (by simp)
  | notPred_fail p s _ ih =>
    cases h₂ with
    | notPred_ok _ _ _ h' => exact absurd (ih h') (by simp)
    | notPred_fail => rfl
    | notPred_err => rfl
  | notPred_err p s pos l _ ih =>
    cases h₂ with
    | notPred_ok _ _ _ h' => exact absurd (ih h') (by simp)
    | notPred_fail => rfl
    | notPred_err => rfl
  | throw l s =>
    cases h₂
    rfl

/-- Recovering labeled PEG evaluation is deterministic in both outcome and error log. -/
theorem evalRec_deterministic {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {s : List T}
    {r₁ r₂ : ParseOutcome T L} {log₁ log₂ : List (L × List T)}
    (h₁ : EvalRec G p s r₁ log₁) (h₂ : EvalRec G p s r₂ log₂) :
    r₁ = r₂ ∧ log₁ = log₂ := by
  induction h₁ generalizing r₂ log₂ with
  | eps s =>
    cases h₂
    exact ⟨rfl, rfl⟩
  | term_ok a rest =>
    cases h₂ with
    | term_ok => exact ⟨rfl, rfl⟩
    | term_fail_ne _ _ _ hne => exact (hne rfl).elim
  | term_fail_nil a =>
    cases h₂
    exact ⟨rfl, rfl⟩
  | term_fail_ne a b rest hne =>
    cases h₂ with
    | term_ok => exact (hne rfl).elim
    | term_fail_ne => exact ⟨rfl, rfl⟩
  | nonTerm A s res log _ ih =>
    cases h₂ with
    | nonTerm _ _ _ _ h₂' => exact ih h₂'
  | seq_ok p₁ p₂ s s₁ res log₁ log₂ _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq_ok _ _ _ s₁' _ _ _ h₁' h₂' =>
      obtain ⟨hs, hlog₁⟩ := ih₁ h₁'
      cases hs
      obtain ⟨hres, hlog₂⟩ := ih₂ h₂'
      exact ⟨hres, by rw [hlog₁, hlog₂]⟩
    | seq_fail _ _ _ _ h₁' => exact absurd (ih₁ h₁').1 (by simp)
    | seq_err _ _ _ _ _ _ h₁' => exact absurd (ih₁ h₁').1 (by simp)
  | seq_fail p₁ p₂ s log₁ _ ih =>
    cases h₂ with
    | seq_ok _ _ _ _ _ _ _ h₁' _ => exact absurd (ih h₁').1 (by simp)
    | seq_fail _ _ _ _ h₁' => exact ih h₁'
    | seq_err _ _ _ _ _ _ h₁' => exact absurd (ih h₁').1 (by simp)
  | seq_err p₁ p₂ s pos l log₁ _ ih =>
    cases h₂ with
    | seq_ok _ _ _ _ _ _ _ h₁' _ => exact absurd (ih h₁').1 (by simp)
    | seq_fail _ _ _ _ h₁' => exact absurd (ih h₁').1 (by simp)
    | seq_err _ _ _ _ _ _ h₁' => exact ih h₁'
  | choice_ok p₁ p₂ s s' log₁ _ ih =>
    cases h₂ with
    | choice_ok _ _ _ _ _ h₁' => exact ih h₁'
    | choice_fail _ _ _ _ _ _ h₁' _ => exact absurd (ih h₁').1 (by simp)
    | choice_err _ _ _ _ _ _ h₁' => exact absurd (ih h₁').1 (by simp)
  | choice_fail p₁ p₂ s res log₁ log₂ _ _ ih₁ ih₂ =>
    cases h₂ with
    | choice_ok _ _ _ _ _ h₁' => exact absurd (ih₁ h₁').1 (by simp)
    | choice_fail _ _ _ _ _ _ _ h₂' => exact ih₂ h₂'
    | choice_err _ _ _ _ _ _ h₁' => exact absurd (ih₁ h₁').1 (by simp)
  | choice_err p₁ p₂ s pos l log₁ _ ih =>
    cases h₂ with
    | choice_ok _ _ _ _ _ h₁' => exact absurd (ih h₁').1 (by simp)
    | choice_fail _ _ _ _ _ _ h₁' _ => exact absurd (ih h₁').1 (by simp)
    | choice_err _ _ _ _ _ _ h₁' => exact ih h₁'
  | star_ok p s s₁ res log₁ log₂ _ _ ih₁ ih₂ =>
    cases h₂ with
    | star_ok _ _ s₁' _ _ _ h₁' h₂' =>
      obtain ⟨hs, hlog₁⟩ := ih₁ h₁'
      cases hs
      obtain ⟨hres, hlog₂⟩ := ih₂ h₂'
      exact ⟨hres, by rw [hlog₁, hlog₂]⟩
    | star_fail _ _ _ h₁' => exact absurd (ih₁ h₁').1 (by simp)
    | star_err _ _ _ _ _ h₁' => exact absurd (ih₁ h₁').1 (by simp)
  | star_fail p s log₁ _ ih =>
    cases h₂ with
    | star_ok _ _ _ _ _ _ h₁' _ => exact absurd (ih h₁').1 (by simp)
    | star_fail => exact ⟨rfl, rfl⟩
    | star_err _ _ _ _ _ h₁' => exact absurd (ih h₁').1 (by simp)
  | star_err p s pos l log₁ _ ih =>
    cases h₂ with
    | star_ok _ _ _ _ _ _ h₁' _ => exact absurd (ih h₁').1 (by simp)
    | star_fail _ _ _ h₁' => exact absurd (ih h₁').1 (by simp)
    | star_err _ _ _ _ _ h₁' => exact ih h₁'
  | notPred_ok p s s' hp =>
    cases h₂ with
    | notPred_ok => exact ⟨rfl, rfl⟩
    | notPred_fail _ _ h' => exact absurd (eval_deterministic hp h') (by simp)
    | notPred_err _ _ _ _ h' => exact absurd (eval_deterministic hp h') (by simp)
  | notPred_fail p s hp =>
    cases h₂ with
    | notPred_ok _ _ _ h' => exact absurd (eval_deterministic hp h') (by simp)
    | notPred_fail => exact ⟨rfl, rfl⟩
    | notPred_err => exact ⟨rfl, rfl⟩
  | notPred_err p s pos l hp =>
    cases h₂ with
    | notPred_ok _ _ _ h' => exact absurd (eval_deterministic hp h') (by simp)
    | notPred_fail => exact ⟨rfl, rfl⟩
    | notPred_err => exact ⟨rfl, rfl⟩
  | throw_none l s hnone =>
    cases h₂ with
    | throw_none => exact ⟨rfl, rfl⟩
    | throw_some _ _ _ _ _ hsome _ => rw [hnone] at hsome; cases hsome
  | throw_some l s pr res log hsome _ ih =>
    cases h₂ with
    | throw_none _ _ hnone => rw [hnone] at hsome; cases hsome
    | throw_some _ _ pr' _ _ hsome' h₂' =>
      rw [hsome] at hsome'
      cases hsome'
      obtain ⟨hres, hlog⟩ := ih h₂'
      exact ⟨hres, by rw [hlog]⟩

/-- Every successful or errored `Eval` derivation returns a suffix of the input string. -/
theorem eval_isSuffix {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {s : List T} {res : ParseOutcome T L}
    (h : Eval G p s res) :
    (∀ s', res = .ok s' → s' <:+ s) ∧ (∀ l pos, res = .err l pos → pos <:+ s) := by
  induction h with
  | eps s =>
    exact ⟨fun s' h' ↦ by cases h'; exact List.suffix_refl s, fun _ _ h' ↦ (nomatch h')⟩
  | term_ok a rest =>
    exact ⟨fun s' h' ↦ by cases h'; exact ⟨[a], rfl⟩, fun _ _ h' ↦ (nomatch h')⟩
  | term_fail_nil | term_fail_ne | seq_fail | notPred_ok =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun _ _ h' ↦ (nomatch h')⟩
  | nonTerm _ _ _ _ ih => exact ih
  | seq_ok _ _ _ _ _ _ _ ih₁ ih₂ =>
    have hs₁ := ih₁.1 _ rfl
    exact ⟨fun s' h' ↦ (ih₂.1 s' h').trans hs₁, fun l pos h' ↦ (ih₂.2 l pos h').trans hs₁⟩
  | seq_err _ _ _ _ _ _ ih =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun l pos h' ↦ by cases h'; exact ih.2 _ _ rfl⟩
  | choice_ok _ _ _ _ _ ih =>
    exact ⟨fun s' h' ↦ by cases h'; exact ih.1 _ rfl, fun _ _ h' ↦ (nomatch h')⟩
  | choice_fail _ _ _ _ _ _ _ ih₂ => exact ih₂
  | choice_err _ _ _ _ _ _ ih =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun l pos h' ↦ by cases h'; exact ih.2 _ _ rfl⟩
  | star_ok _ _ _ _ _ _ ih₁ ih₂ =>
    have hs₁ := ih₁.1 _ rfl
    exact ⟨fun s' h' ↦ (ih₂.1 s' h').trans hs₁, fun l pos h' ↦ (ih₂.2 l pos h').trans hs₁⟩
  | star_fail _ s =>
    exact ⟨fun s' h' ↦ by cases h'; exact List.suffix_refl s, fun _ _ h' ↦ (nomatch h')⟩
  | star_err _ _ _ _ _ ih =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun l pos h' ↦ by cases h'; exact ih.2 _ _ rfl⟩
  | notPred_fail _ s =>
    exact ⟨fun s' h' ↦ by cases h'; exact List.suffix_refl s, fun _ _ h' ↦ (nomatch h')⟩
  | notPred_err _ s =>
    exact ⟨fun s' h' ↦ by cases h'; exact List.suffix_refl s, fun _ _ h' ↦ (nomatch h')⟩
  | throw _ s =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun l pos h' ↦ by cases h'; exact List.suffix_refl s⟩

/-- A successful `Eval` derivation consumes a prefix and returns a suffix of the input. -/
theorem eval_ok_isSuffix {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {s s' : List T}
    (h : Eval G p s (.ok s')) : s' <:+ s :=
  (eval_isSuffix h).1 s' rfl

/-- An errored `Eval` derivation records a suffix position of the input. -/
theorem eval_err_isSuffix {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {s pos : List T} {l : L}
    (h : Eval G p s (.err l pos)) : pos <:+ s :=
  (eval_isSuffix h).2 l pos rfl

/-- Every successful or errored `EvalRec` derivation returns a suffix of the input string. -/
theorem evalRec_isSuffix {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {s : List T}
    {res : ParseOutcome T L} {log : List (L × List T)}
    (h : EvalRec G p s res log) :
    (∀ s', res = .ok s' → s' <:+ s) ∧ (∀ l pos, res = .err l pos → pos <:+ s) := by
  induction h with
  | eps s =>
    exact ⟨fun s' h' ↦ by cases h'; exact List.suffix_refl s, fun _ _ h' ↦ (nomatch h')⟩
  | term_ok a rest =>
    exact ⟨fun s' h' ↦ by cases h'; exact ⟨[a], rfl⟩, fun _ _ h' ↦ (nomatch h')⟩
  | term_fail_nil | term_fail_ne | seq_fail | notPred_ok =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun _ _ h' ↦ (nomatch h')⟩
  | nonTerm _ _ _ _ _ ih => exact ih
  | seq_ok _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    have hs₁ := ih₁.1 _ rfl
    exact ⟨fun s' h' ↦ (ih₂.1 s' h').trans hs₁, fun l pos h' ↦ (ih₂.2 l pos h').trans hs₁⟩
  | seq_err _ _ _ _ _ _ _ ih =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun l pos h' ↦ by cases h'; exact ih.2 _ _ rfl⟩
  | choice_ok _ _ _ _ _ _ ih =>
    exact ⟨fun s' h' ↦ by cases h'; exact ih.1 _ rfl, fun _ _ h' ↦ (nomatch h')⟩
  | choice_fail _ _ _ _ _ _ _ _ _ ih₂ => exact ih₂
  | choice_err _ _ _ _ _ _ _ ih =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun l pos h' ↦ by cases h'; exact ih.2 _ _ rfl⟩
  | star_ok _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    have hs₁ := ih₁.1 _ rfl
    exact ⟨fun s' h' ↦ (ih₂.1 s' h').trans hs₁, fun l pos h' ↦ (ih₂.2 l pos h').trans hs₁⟩
  | star_fail _ s =>
    exact ⟨fun s' h' ↦ by cases h'; exact List.suffix_refl s, fun _ _ h' ↦ (nomatch h')⟩
  | star_err _ _ _ _ _ _ ih =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun l pos h' ↦ by cases h'; exact ih.2 _ _ rfl⟩
  | notPred_fail _ s =>
    exact ⟨fun s' h' ↦ by cases h'; exact List.suffix_refl s, fun _ _ h' ↦ (nomatch h')⟩
  | notPred_err _ s =>
    exact ⟨fun s' h' ↦ by cases h'; exact List.suffix_refl s, fun _ _ h' ↦ (nomatch h')⟩
  | throw_none _ s =>
    exact ⟨fun _ h' ↦ (nomatch h'), fun l pos h' ↦ by cases h'; exact List.suffix_refl s⟩
  | throw_some _ _ _ _ _ _ _ ih => exact ih

/-- A successful `EvalRec` derivation returns a suffix of the input string. -/
theorem evalRec_ok_isSuffix {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {s s' : List T}
    {log : List (L × List T)} (h : EvalRec G p s (.ok s') log) : s' <:+ s :=
  (evalRec_isSuffix h).1 s' rfl

/-- Conservative extension (`main.tex:101-102, 174-175`): an unlabeled PEG never produces a
non-`fail` error label. -/
theorem eval_unlabeled_ne_err {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} (hG : ∀ A : V, (G.rules A).IsUnlabeled)
    {p : ParsingExpr V T L} (hp : p.IsUnlabeled)
    {s : List T} {res : ParseOutcome T L} (h : Eval G p s res) :
    ∀ l pos, res ≠ .err l pos := by
  induction h with
  | eps | term_ok | term_fail_nil | term_fail_ne | star_fail | notPred_ok | notPred_fail
  | notPred_err =>
    intro _ _ hne; cases hne
  | nonTerm A _ _ _ ih => exact ih (hG A)
  | seq_ok _ _ _ _ _ _ _ _ ih₂ => exact ih₂ hp.2
  | seq_fail => intro _ _ hne; cases hne
  | seq_err _ _ _ pos l _ ih => exact (ih hp.1 l pos rfl).elim
  | choice_ok => intro _ _ hne; cases hne
  | choice_fail _ _ _ _ _ _ _ ih₂ => exact ih₂ hp.2
  | choice_err _ _ _ pos l _ ih => exact (ih hp.1 l pos rfl).elim
  | star_ok _ _ _ _ _ _ _ ih₂ => exact ih₂ hp
  | star_err _ _ pos l _ ih => exact (ih hp l pos rfl).elim
  | throw _ _ => exact False.elim hp

/-- Non-recovering `Eval` is independent of the recovery map `G.recovery`. -/
theorem eval_withRecovery_iff {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (R : L → Option (ParsingExpr V T L))
    (p : ParsingExpr V T L) (s : List T) (res : ParseOutcome T L) :
    Eval (G.withRecovery R) p s res ↔ Eval G p s res := by
  constructor <;> intro h
  · induction h with
    | eps s => exact .eps s
    | term_ok a rest => exact .term_ok a rest
    | term_fail_nil a => exact .term_fail_nil a
    | term_fail_ne a b rest hne => exact .term_fail_ne a b rest hne
    | nonTerm A s res _ ih => exact .nonTerm A s res ih
    | seq_ok _ _ _ _ _ _ _ ih₁ ih₂ => exact .seq_ok _ _ _ _ _ ih₁ ih₂
    | seq_fail _ _ _ _ ih => exact .seq_fail _ _ _ ih
    | seq_err _ _ _ _ _ _ ih => exact .seq_err _ _ _ _ _ ih
    | choice_ok _ _ _ _ _ ih => exact .choice_ok _ _ _ _ ih
    | choice_fail _ _ _ _ _ _ ih₁ ih₂ => exact .choice_fail _ _ _ _ ih₁ ih₂
    | choice_err _ _ _ _ _ _ ih => exact .choice_err _ _ _ _ _ ih
    | star_ok _ _ _ _ _ _ ih₁ ih₂ => exact .star_ok _ _ _ _ ih₁ ih₂
    | star_fail _ _ _ ih => exact .star_fail _ _ ih
    | star_err _ _ _ _ _ ih => exact .star_err _ _ _ _ ih
    | notPred_ok _ _ _ _ ih => exact .notPred_ok _ _ _ ih
    | notPred_fail _ _ _ ih => exact .notPred_fail _ _ ih
    | notPred_err _ _ _ _ _ ih => exact .notPred_err _ _ _ _ ih
    | throw l s => exact .throw l s
  · induction h with
    | eps s => exact .eps s
    | term_ok a rest => exact .term_ok a rest
    | term_fail_nil a => exact .term_fail_nil a
    | term_fail_ne a b rest hne => exact .term_fail_ne a b rest hne
    | nonTerm A s res _ ih => exact .nonTerm A s res ih
    | seq_ok _ _ _ _ _ _ _ ih₁ ih₂ => exact .seq_ok _ _ _ _ _ ih₁ ih₂
    | seq_fail _ _ _ _ ih => exact .seq_fail _ _ _ ih
    | seq_err _ _ _ _ _ _ ih => exact .seq_err _ _ _ _ _ ih
    | choice_ok _ _ _ _ _ ih => exact .choice_ok _ _ _ _ ih
    | choice_fail _ _ _ _ _ _ ih₁ ih₂ => exact .choice_fail _ _ _ _ ih₁ ih₂
    | choice_err _ _ _ _ _ _ ih => exact .choice_err _ _ _ _ _ ih
    | star_ok _ _ _ _ _ _ ih₁ ih₂ => exact .star_ok _ _ _ _ ih₁ ih₂
    | star_fail _ _ _ ih => exact .star_fail _ _ ih
    | star_err _ _ _ _ _ ih => exact .star_err _ _ _ _ ih
    | notPred_ok _ _ _ _ ih => exact .notPred_ok _ _ _ ih
    | notPred_fail _ _ _ ih => exact .notPred_fail _ _ ih
    | notPred_err _ _ _ _ _ ih => exact .notPred_err _ _ _ _ ih
    | throw l s => exact .throw l s

/-- Any non-error `Eval` derivation lifts directly to an error-free `EvalRec` derivation for
arbitrary recovery expressions `G.recovery`. -/
theorem evalRec_of_eval_ne_err {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {s : List T} {res : ParseOutcome T L}
    (h : Eval G p s res) (hne : ∀ l pos, res ≠ .err l pos) :
    EvalRec G p s res [] := by
  induction h with
  | eps s => exact .eps s
  | term_ok a rest => exact .term_ok a rest
  | term_fail_nil a => exact .term_fail_nil a
  | term_fail_ne a b rest hne' => exact .term_fail_ne a b rest hne'
  | nonTerm A s res _ ih => exact .nonTerm A s res [] (ih hne)
  | seq_ok p₁ p₂ s s₁ res _ _ ih₁ ih₂ =>
    have h₁ := ih₁ (fun _ _ h' ↦ by cases h')
    have h₂ := ih₂ hne
    simpa using EvalRec.seq_ok p₁ p₂ s s₁ res [] [] h₁ h₂
  | seq_fail p₁ p₂ s _ ih =>
    exact .seq_fail p₁ p₂ s [] (ih (fun _ _ h' ↦ by cases h'))
  | seq_err _ _ _ pos l => exact (hne l pos rfl).elim
  | choice_ok p₁ p₂ s s' _ ih =>
    exact .choice_ok p₁ p₂ s s' [] (ih (fun _ _ h' ↦ by cases h'))
  | choice_fail p₁ p₂ s res _ _ ih₁ ih₂ =>
    exact .choice_fail p₁ p₂ s res [] [] (ih₁ (fun _ _ h' ↦ by cases h')) (ih₂ hne)
  | choice_err _ _ _ pos l => exact (hne l pos rfl).elim
  | star_ok p s s₁ res _ _ ih₁ ih₂ =>
    have h₁ := ih₁ (fun _ _ h' ↦ by cases h')
    have h₂ := ih₂ hne
    simpa using EvalRec.star_ok p s s₁ res [] [] h₁ h₂
  | star_fail p s _ ih =>
    exact .star_fail p s [] (ih (fun _ _ h' ↦ by cases h'))
  | star_err _ _ pos l => exact (hne l pos rfl).elim
  | notPred_ok p s s' hp => exact .notPred_ok p s s' hp
  | notPred_fail p s hp => exact .notPred_fail p s hp
  | notPred_err p s pos l hp => exact .notPred_err p s pos l hp
  | throw l s => exact (hne l s rfl).elim

/-- Successful `Eval` lifts to `EvalRec` with an empty error log. -/
theorem evalRec_ok_of_eval {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {s s' : List T}
    (h : Eval G p s (.ok s')) : EvalRec G p s (.ok s') [] :=
  evalRec_of_eval_ne_err h (fun _ _ h' ↦ by cases h')

/-- Regular failure `Eval` lifts to `EvalRec` with an empty error log. -/
theorem evalRec_fail_of_eval {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {s : List T}
    (h : Eval G p s .fail) : EvalRec G p s .fail [] :=
  evalRec_of_eval_ne_err h (fun _ _ h' ↦ by cases h')

private theorem eval_of_evalRec_recovery_none {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} (hR : ∀ l : L, G.recovery l = none)
    {p : ParsingExpr V T L} {s : List T} {res : ParseOutcome T L} {log : List (L × List T)}
    (h : EvalRec G p s res log) : Eval G p s res := by
  induction h with
  | eps s => exact .eps s
  | term_ok a rest => exact .term_ok a rest
  | term_fail_nil a => exact .term_fail_nil a
  | term_fail_ne a b rest hne => exact .term_fail_ne a b rest hne
  | nonTerm A s res _ _ ih => exact .nonTerm A s res ih
  | seq_ok _ _ _ _ _ _ _ _ _ ih₁ ih₂ => exact .seq_ok _ _ _ _ _ ih₁ ih₂
  | seq_fail _ _ _ _ _ ih => exact .seq_fail _ _ _ ih
  | seq_err _ _ _ _ _ _ _ ih => exact .seq_err _ _ _ _ _ ih
  | choice_ok _ _ _ _ _ _ ih => exact .choice_ok _ _ _ _ ih
  | choice_fail _ _ _ _ _ _ _ _ ih₁ ih₂ => exact .choice_fail _ _ _ _ ih₁ ih₂
  | choice_err _ _ _ _ _ _ _ ih => exact .choice_err _ _ _ _ _ ih
  | star_ok _ _ _ _ _ _ _ _ ih₁ ih₂ => exact .star_ok _ _ _ _ ih₁ ih₂
  | star_fail _ _ _ _ ih => exact .star_fail _ _ ih
  | star_err _ _ _ _ _ _ ih => exact .star_err _ _ _ _ ih
  | notPred_ok _ _ _ hp => exact .notPred_ok _ _ _ hp
  | notPred_fail _ _ hp => exact .notPred_fail _ _ hp
  | notPred_err _ _ _ _ hp => exact .notPred_err _ _ _ _ hp
  | throw_none l s => exact .throw l s
  | throw_some l _ _ _ _ hsome => rw [hR l] at hsome; cases hsome

/-- When no label has a recovery expression (`G.recovery = fun _ ↦ none`), `EvalRec` agrees
identically with `Eval`, logging `[]` on `ok`/`fail` and `[(l, pos)]` on `err l pos`. -/
theorem evalRec_of_recovery_none {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} (hR : ∀ l : L, G.recovery l = none)
    {p : ParsingExpr V T L} {s : List T} {res : ParseOutcome T L} :
    Eval G p s res ↔
      EvalRec G p s res (match res with | .err l pos => [(l, pos)] | _ => []) := by
  constructor
  · intro h
    induction h with
    | eps s => exact .eps s
    | term_ok a rest => exact .term_ok a rest
    | term_fail_nil a => exact .term_fail_nil a
    | term_fail_ne a b rest hne => exact .term_fail_ne a b rest hne
    | nonTerm A s res _ ih => exact .nonTerm A s res _ ih
    | seq_ok p₁ p₂ s s₁ res _ _ ih₁ ih₂ =>
      simpa using EvalRec.seq_ok p₁ p₂ s s₁ res [] _ ih₁ ih₂
    | seq_fail p₁ p₂ s _ ih => exact .seq_fail p₁ p₂ s [] ih
    | seq_err p₁ p₂ s pos l _ ih => exact .seq_err p₁ p₂ s pos l [(l, pos)] ih
    | choice_ok p₁ p₂ s s' _ ih => exact .choice_ok p₁ p₂ s s' [] ih
    | choice_fail p₁ p₂ s res _ _ ih₁ ih₂ => exact .choice_fail p₁ p₂ s res [] _ ih₁ ih₂
    | choice_err p₁ p₂ s pos l _ ih => exact .choice_err p₁ p₂ s pos l [(l, pos)] ih
    | star_ok p s s₁ res _ _ ih₁ ih₂ =>
      simpa using EvalRec.star_ok p s s₁ res [] _ ih₁ ih₂
    | star_fail p s _ ih => exact .star_fail p s [] ih
    | star_err p s pos l _ ih => exact .star_err p s pos l [(l, pos)] ih
    | notPred_ok p s s' hp => exact .notPred_ok p s s' hp
    | notPred_fail p s hp => exact .notPred_fail p s hp
    | notPred_err p s pos l hp => exact .notPred_err p s pos l hp
    | throw l s => exact .throw_none l s (hR l)
  · exact eval_of_evalRec_recovery_none hR

/-- Semantics of `[p]^l` (`main.tex:323-325`): succeeds when `p` succeeds. -/
theorem eval_labeled_ok {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {l : L} {s s' : List T}
    (h : Eval G p s (.ok s')) : Eval G (p.labeled l) s (.ok s') :=
  .choice_ok p (.throw l) s s' h

/-- Semantics of `[p]^l` (`main.tex:323-325`): throws `l` at `s` when `p` produces `fail`. -/
theorem eval_labeled_fail {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {l : L} {s : List T}
    (h : Eval G p s .fail) : Eval G (p.labeled l) s (.err l s) :=
  .choice_fail p (.throw l) s (.err l s) h (.throw l s)

/-- Semantics of `[p]^l` (`main.tex:323-325`): propagates any error label thrown inside `p`. -/
theorem eval_labeled_err {V : Type u} {T : Type v} {L : Type w}
    {G : LabeledPEG V T L} {p : ParsingExpr V T L} {l l' : L} {s pos : List T}
    (h : Eval G p s (.err l' pos)) : Eval G (p.labeled l) s (.err l' pos) :=
  .choice_err p (.throw l) s pos l' h

/-- `failExpr` (`!ε`) always returns regular `fail` without consuming input. -/
theorem eval_failExpr {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (s : List T) :
    Eval G ParsingExpr.failExpr s .fail :=
  .notPred_ok .eps s s (.eps s)

/-- `matchAnyOf ts` fails on the empty input. -/
theorem eval_matchAnyOf_nil {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (ts : List T) :
    Eval G (ParsingExpr.matchAnyOf ts) [] .fail := by
  induction ts with
  | nil => exact eval_failExpr G []
  | cons a rest ih =>
    cases rest with
    | nil => exact .term_fail_nil a
    | cons b bs =>
      exact .choice_fail (.term a) (ParsingExpr.matchAnyOf (b :: bs)) [] .fail
        (.term_fail_nil a) ih

/-- `matchAnyOf ts` succeeds on `a :: rest` iff `a ∈ ts`, consuming `a`. -/
theorem eval_matchAnyOf_cons_of_mem {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) {ts : List T} {a : T} (ha : a ∈ ts) (rest : List T) :
    Eval G (ParsingExpr.matchAnyOf ts) (a :: rest) (.ok rest) := by
  induction ts with
  | nil => cases ha
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [List.mem_singleton] at ha
      subst ha
      exact .term_ok a rest
    | cons c cs =>
      by_cases hba : b = a
      · subst hba
        exact .choice_ok (.term b) (ParsingExpr.matchAnyOf (c :: cs)) (b :: rest) rest
          (.term_ok b rest)
      · have ha' : a ∈ c :: cs := by
          rw [List.mem_cons] at ha
          exact ha.resolve_left (Ne.symm hba)
        exact .choice_fail (.term b) (ParsingExpr.matchAnyOf (c :: cs)) (a :: rest) (.ok rest)
          (.term_fail_ne b a rest hba) (ih ha')

/-- `matchAnyOf ts` fails on `a :: rest` when `a ∉ ts`. -/
theorem eval_matchAnyOf_cons_of_notMem {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) {ts : List T} {a : T} (ha : a ∉ ts) (rest : List T) :
    Eval G (ParsingExpr.matchAnyOf ts) (a :: rest) .fail := by
  induction ts with
  | nil => exact eval_failExpr G (a :: rest)
  | cons b bs ih =>
    have hba : b ≠ a := fun h ↦ ha (by simp [h])
    have ha' : a ∉ bs := fun h ↦ ha (List.mem_cons_of_mem b h)
    cases bs with
    | nil => exact .term_fail_ne b a rest hba
    | cons c cs =>
      exact .choice_fail (.term b) (ParsingExpr.matchAnyOf (c :: cs)) (a :: rest) .fail
        (.term_fail_ne b a rest hba) (ih ha')

/-- When `allTerms` lists all terminals of `T`, `anyTerm allTerms` fails on `[]`. -/
theorem eval_anyTerm_nil {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) (allTerms : List T) :
    Eval G (ParsingExpr.anyTerm allTerms) [] .fail :=
  eval_matchAnyOf_nil G allTerms

/-- When `allTerms` lists all terminals of `T`, `anyTerm allTerms` consumes any leading
terminal `a`. -/
theorem eval_anyTerm_cons {V : Type u} {T : Type v} {L : Type w}
    (G : LabeledPEG V T L) {allTerms : List T} (hall : ∀ x : T, x ∈ allTerms)
    (a : T) (rest : List T) :
    Eval G (ParsingExpr.anyTerm allTerms) (a :: rest) (.ok rest) :=
  eval_matchAnyOf_cons_of_mem G (hall a) rest

/-- Synchronizing skip function: drops leading terminals not in `syncTerms` until reaching
either a terminal in `syncTerms` or end-of-input (`main.tex:422-427, 546`). -/
@[expose] def skipUntil {T : Type v} [DecidableEq T] (syncTerms : Finset T) : List T → List T
  | [] => []
  | a :: rest => if a ∈ syncTerms then a :: rest else skipUntil syncTerms rest

/-- `skipUntil` always returns a suffix of the input list. -/
theorem skipUntil_isSuffix {T : Type v} [DecidableEq T] (syncTerms : Finset T) (s : List T) :
    skipUntil syncTerms s <:+ s := by
  induction s with
  | nil => exact List.suffix_refl []
  | cons a rest ih =>
    simp only [skipUntil]
    split_ifs
    · exact List.suffix_refl _
    · exact ih.trans ⟨[a], rfl⟩

/-- Any non-empty result of `skipUntil` begins with a synchronizing terminal in `syncTerms`. -/
theorem skipUntil_head_mem {T : Type v} [DecidableEq T] (syncTerms : Finset T) {s : List T}
    {a : T} {rest : List T} (h : skipUntil syncTerms s = a :: rest) :
    a ∈ syncTerms := by
  induction s with
  | nil => simp [skipUntil] at h
  | cons b bs ih =>
    simp only [skipUntil] at h
    split_ifs at h with hb
    · cases h
      exact hb
    · exact ih h

/-- Semantics of a synchronization recovery expression `(!p_flw .)*` (`main.tex:426, 546`):
for any predicate expression `p_flw` matching a head terminal `a` iff `a ∈ syncTerms`,
`(!p_flw .)*` always terminates and returns `skipUntil syncTerms s`. -/
theorem eval_recoveryStar {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (G : LabeledPEG V T L) {allTerms : List T} (hall : ∀ x : T, x ∈ allTerms)
    {syncTerms : Finset T} {pFlw : ParsingExpr V T L}
    (hNil : ∃ r, Eval G pFlw [] r)
    (hMem : ∀ a rest, a ∈ syncTerms → ∃ s', Eval G pFlw (a :: rest) (.ok s'))
    (hNotMem : ∀ a rest, a ∉ syncTerms → Eval G pFlw (a :: rest) .fail)
    (s : List T) :
    Eval G (.star (.seq (.notPred pFlw) (.anyTerm allTerms))) s
      (.ok (skipUntil syncTerms s)) := by
  induction s with
  | nil =>
    obtain ⟨r, hr⟩ := hNil
    cases r with
    | ok s' =>
      exact .star_fail _ [] (.seq_fail _ _ [] (.notPred_ok _ [] s' hr))
    | fail =>
      exact .star_fail _ []
        (.seq_ok _ _ [] [] .fail (.notPred_fail _ [] hr) (eval_anyTerm_nil G allTerms))
    | err l pos =>
      exact .star_fail _ []
        (.seq_ok _ _ [] [] .fail (.notPred_err _ [] pos l hr) (eval_anyTerm_nil G allTerms))
  | cons a rest ih =>
    simp only [skipUntil]
    by_cases ha : a ∈ syncTerms
    · simp only [ha, ↓reduceIte]
      obtain ⟨s', hs'⟩ := hMem a rest ha
      exact .star_fail _ (a :: rest) (.seq_fail _ _ (a :: rest) (.notPred_ok _ _ s' hs'))
    · simp only [ha, ↓reduceIte]
      have hstep : Eval G (.seq (.notPred pFlw) (.anyTerm allTerms)) (a :: rest) (.ok rest) :=
        .seq_ok _ _ (a :: rest) (a :: rest) (.ok rest)
          (.notPred_fail _ _ (hNotMem a rest ha))
          (eval_anyTerm_cons G hall a rest)
      exact .star_ok _ (a :: rest) rest (.ok (skipUntil syncTerms rest)) hstep ih

/-! ### Sound Fuel-Bounded Computable Evaluators -/

/-- Fuel-bounded computable evaluator for non-recovering labeled PEG semantics `Eval`. -/
@[expose] def evalFuel {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (G : LabeledPEG V T L) : ℕ → ParsingExpr V T L → List T → Option (ParseOutcome T L)
  | 0, _, _ => none
  | _ + 1, .eps, s => some (.ok s)
  | _ + 1, .term _, [] => some .fail
  | _ + 1, .term a, b :: rest => if a = b then some (.ok rest) else some .fail
  | n + 1, .nonTerm A, s => evalFuel G n (G.rules A) s
  | n + 1, .seq p₁ p₂, s =>
      match evalFuel G n p₁ s with
      | some (.ok s₁) => evalFuel G n p₂ s₁
      | some .fail => some .fail
      | some (.err l pos) => some (.err l pos)
      | none => none
  | n + 1, .choice p₁ p₂, s =>
      match evalFuel G n p₁ s with
      | some (.ok s') => some (.ok s')
      | some .fail => evalFuel G n p₂ s
      | some (.err l pos) => some (.err l pos)
      | none => none
  | n + 1, .star p, s =>
      match evalFuel G n p s with
      | some (.ok s₁) => evalFuel G n (.star p) s₁
      | some .fail => some (.ok s)
      | some (.err l pos) => some (.err l pos)
      | none => none
  | n + 1, .notPred p, s =>
      match evalFuel G n p s with
      | some (.ok _) => some .fail
      | some .fail => some (.ok s)
      | some (.err _ _) => some (.ok s)
      | none => none
  | _ + 1, .throw l, s => some (.err l s)

/-- Soundness of `evalFuel` with respect to big-step semantics `Eval`. -/
theorem evalFuel_sound {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    {G : LabeledPEG V T L} :
    ∀ (n : ℕ) (p : ParsingExpr V T L) (s : List T) (res : ParseOutcome T L),
      evalFuel G n p s = some res → Eval G p s res
  | 0, _, _, _, h => nomatch h
  | n + 1, .eps, s, res, h => by
      simp only [evalFuel, Option.some.injEq] at h
      subst h; exact .eps s
  | n + 1, .term a, [], res, h => by
      simp only [evalFuel, Option.some.injEq] at h
      subst h; exact .term_fail_nil a
  | n + 1, .term a, b :: rest, res, h => by
      simp only [evalFuel] at h
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, Option.some.injEq] at h
        subst h; exact .term_ok a rest
      · simp only [hab, ↓reduceIte, Option.some.injEq] at h
        subst h; exact .term_fail_ne a b rest hab
  | n + 1, .nonTerm A, s, res, h =>
      .nonTerm A s res (evalFuel_sound n (G.rules A) s res h)
  | n + 1, .seq p₁ p₂, s, res, h => by
      simp only [evalFuel] at h
      cases h₁ : evalFuel G n p₁ s with
      | none => rw [h₁] at h; cases h
      | some r₁ =>
        rw [h₁] at h
        cases r₁ with
        | ok s₁ =>
          exact .seq_ok p₁ p₂ s s₁ res (evalFuel_sound n p₁ s _ h₁)
            (evalFuel_sound n p₂ s₁ res h)
        | fail => cases h; exact .seq_fail p₁ p₂ s (evalFuel_sound n p₁ s .fail h₁)
        | err l pos => cases h; exact .seq_err p₁ p₂ s pos l (evalFuel_sound n p₁ s _ h₁)
  | n + 1, .choice p₁ p₂, s, res, h => by
      simp only [evalFuel] at h
      cases h₁ : evalFuel G n p₁ s with
      | none => rw [h₁] at h; cases h
      | some r₁ =>
        rw [h₁] at h
        cases r₁ with
        | ok s' => cases h; exact .choice_ok p₁ p₂ s s' (evalFuel_sound n p₁ s _ h₁)
        | fail =>
          exact .choice_fail p₁ p₂ s res (evalFuel_sound n p₁ s .fail h₁)
            (evalFuel_sound n p₂ s res h)
        | err l pos => cases h; exact .choice_err p₁ p₂ s pos l (evalFuel_sound n p₁ s _ h₁)
  | n + 1, .star p, s, res, h => by
      simp only [evalFuel] at h
      cases h₁ : evalFuel G n p s with
      | none => rw [h₁] at h; cases h
      | some r₁ =>
        rw [h₁] at h
        cases r₁ with
        | ok s₁ =>
          exact .star_ok p s s₁ res (evalFuel_sound n p s _ h₁)
            (evalFuel_sound n (.star p) s₁ res h)
        | fail => cases h; exact .star_fail p s (evalFuel_sound n p s .fail h₁)
        | err l pos => cases h; exact .star_err p s pos l (evalFuel_sound n p s _ h₁)
  | n + 1, .notPred p, s, res, h => by
      simp only [evalFuel] at h
      cases h₁ : evalFuel G n p s with
      | none => rw [h₁] at h; cases h
      | some r₁ =>
        rw [h₁] at h
        cases r₁ with
        | ok s' => cases h; exact .notPred_ok p s s' (evalFuel_sound n p s _ h₁)
        | fail => cases h; exact .notPred_fail p s (evalFuel_sound n p s .fail h₁)
        | err l pos => cases h; exact .notPred_err p s pos l (evalFuel_sound n p s _ h₁)
  | n + 1, .throw l, s, res, h => by
      simp only [evalFuel, Option.some.injEq] at h
      subst h; exact .throw l s

/-- Fuel-bounded computable evaluator for recovering labeled PEG semantics `EvalRec`. -/
@[expose] def evalRecFuel {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    (G : LabeledPEG V T L) :
    ℕ → ParsingExpr V T L → List T → Option (ParseOutcome T L × List (L × List T))
  | 0, _, _ => none
  | _ + 1, .eps, s => some (.ok s, [])
  | _ + 1, .term _, [] => some (.fail, [])
  | _ + 1, .term a, b :: rest => if a = b then some (.ok rest, []) else some (.fail, [])
  | n + 1, .nonTerm A, s => evalRecFuel G n (G.rules A) s
  | n + 1, .seq p₁ p₂, s =>
      match evalRecFuel G n p₁ s with
      | some (.ok s₁, log₁) =>
          match evalRecFuel G n p₂ s₁ with
          | some (res, log₂) => some (res, log₁ ++ log₂)
          | none => none
      | some (.fail, log₁) => some (.fail, log₁)
      | some (.err l pos, log₁) => some (.err l pos, log₁)
      | none => none
  | n + 1, .choice p₁ p₂, s =>
      match evalRecFuel G n p₁ s with
      | some (.ok s', log₁) => some (.ok s', log₁)
      | some (.fail, _) => evalRecFuel G n p₂ s
      | some (.err l pos, log₁) => some (.err l pos, log₁)
      | none => none
  | n + 1, .star p, s =>
      match evalRecFuel G n p s with
      | some (.ok s₁, log₁) =>
          match evalRecFuel G n (.star p) s₁ with
          | some (res, log₂) => some (res, log₁ ++ log₂)
          | none => none
      | some (.fail, _) => some (.ok s, [])
      | some (.err l pos, log₁) => some (.err l pos, log₁)
      | none => none
  | n + 1, .notPred p, s =>
      match evalFuel G n p s with
      | some (.ok _) => some (.fail, [])
      | some .fail => some (.ok s, [])
      | some (.err _ _) => some (.ok s, [])
      | none => none
  | n + 1, .throw l, s =>
      match G.recovery l with
      | none => some (.err l s, [(l, s)])
      | some pr =>
          match evalRecFuel G n pr s with
          | some (res, log) => some (res, (l, s) :: log)
          | none => none

/-- Soundness of `evalRecFuel` with respect to big-step recovery semantics `EvalRec`. -/
theorem evalRecFuel_sound {V : Type u} {T : Type v} {L : Type w} [DecidableEq T]
    {G : LabeledPEG V T L} :
    ∀ (n : ℕ) (p : ParsingExpr V T L) (s : List T) (res : ParseOutcome T L)
      (log : List (L × List T)),
      evalRecFuel G n p s = some (res, log) → EvalRec G p s res log
  | 0, _, _, _, _, h => nomatch h
  | n + 1, .eps, s, res, log, h => by
      simp only [evalRecFuel, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact .eps s
  | n + 1, .term a, [], res, log, h => by
      simp only [evalRecFuel, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact .term_fail_nil a
  | n + 1, .term a, b :: rest, res, log, h => by
      simp only [evalRecFuel] at h
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact .term_ok a rest
      · simp only [hab, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact .term_fail_ne a b rest hab
  | n + 1, .nonTerm A, s, res, log, h =>
      .nonTerm A s res log (evalRecFuel_sound n (G.rules A) s res log h)
  | n + 1, .seq p₁ p₂, s, res, log, h => by
      simp only [evalRecFuel] at h
      cases h₁ : evalRecFuel G n p₁ s with
      | none => rw [h₁] at h; cases h
      | some r₁ =>
        rw [h₁] at h
        rcases r₁ with ⟨o₁, log₁⟩
        cases o₁ with
        | ok s₁ =>
          dsimp only at h
          cases h₂ : evalRecFuel G n p₂ s₁ with
          | none => rw [h₂] at h; cases h
          | some r₂ =>
            rw [h₂] at h
            rcases r₂ with ⟨o₂, log₂⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .seq_ok p₁ p₂ s s₁ o₂ log₁ log₂ (evalRecFuel_sound n p₁ s _ _ h₁)
              (evalRecFuel_sound n p₂ s₁ _ _ h₂)
        | fail =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .seq_fail p₁ p₂ s log₁ (evalRecFuel_sound n p₁ s _ _ h₁)
        | err l pos =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .seq_err p₁ p₂ s pos l log₁ (evalRecFuel_sound n p₁ s _ _ h₁)
  | n + 1, .choice p₁ p₂, s, res, log, h => by
      simp only [evalRecFuel] at h
      cases h₁ : evalRecFuel G n p₁ s with
      | none => rw [h₁] at h; cases h
      | some r₁ =>
        rw [h₁] at h
        rcases r₁ with ⟨o₁, log₁⟩
        cases o₁ with
        | ok s' =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .choice_ok p₁ p₂ s s' log₁ (evalRecFuel_sound n p₁ s _ _ h₁)
        | fail =>
          exact .choice_fail p₁ p₂ s res log₁ log (evalRecFuel_sound n p₁ s _ _ h₁)
            (evalRecFuel_sound n p₂ s res log h)
        | err l pos =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .choice_err p₁ p₂ s pos l log₁ (evalRecFuel_sound n p₁ s _ _ h₁)
  | n + 1, .star p, s, res, log, h => by
      simp only [evalRecFuel] at h
      cases h₁ : evalRecFuel G n p s with
      | none => rw [h₁] at h; cases h
      | some r₁ =>
        rw [h₁] at h
        rcases r₁ with ⟨o₁, log₁⟩
        cases o₁ with
        | ok s₁ =>
          dsimp only at h
          cases h₂ : evalRecFuel G n (.star p) s₁ with
          | none => rw [h₂] at h; cases h
          | some r₂ =>
            rw [h₂] at h
            rcases r₂ with ⟨o₂, log₂⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .star_ok p s s₁ o₂ log₁ log₂ (evalRecFuel_sound n p s _ _ h₁)
              (evalRecFuel_sound n (.star p) s₁ _ _ h₂)
        | fail =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .star_fail p s log₁ (evalRecFuel_sound n p s _ _ h₁)
        | err l pos =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .star_err p s pos l log₁ (evalRecFuel_sound n p s _ _ h₁)
  | n + 1, .notPred p, s, res, log, h => by
      simp only [evalRecFuel] at h
      cases h₁ : evalFuel G n p s with
      | none => rw [h₁] at h; cases h
      | some r₁ =>
        rw [h₁] at h
        cases r₁ with
        | ok s' =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .notPred_ok p s s' (evalFuel_sound n p s _ h₁)
        | fail =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .notPred_fail p s (evalFuel_sound n p s .fail h₁)
        | err l pos =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .notPred_err p s pos l (evalFuel_sound n p s _ h₁)
  | n + 1, .throw l, s, res, log, h => by
      simp only [evalRecFuel] at h
      cases hR : G.recovery l with
      | none =>
        rw [hR] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .throw_none l s hR
      | some pr =>
        rw [hR] at h
        dsimp only at h
        cases h₂ : evalRecFuel G n pr s with
        | none => rw [h₂] at h; cases h
        | some r₂ =>
          rw [h₂] at h
          rcases r₂ with ⟨o₂, log₂⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .throw_some l s pr o₂ log₂ hR (evalRecFuel_sound n pr s o₂ log₂ h₂)

end Papers.arxiv_2507_03629

end
