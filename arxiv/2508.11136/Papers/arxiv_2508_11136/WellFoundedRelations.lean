module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Waldinger, "Automating the
   Derivation of Unification Algorithms: A Case Study in Deductive Program Synthesis",
   arXiv:2508.11136, https://arxiv.org/abs/2508.11136. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11136.Expressions
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Order.WellFounded

/-!
# Well-Founded Relations, Weakly Decreasing Sequences, and Lexicographic Orders

This module formalizes the mathematical-induction infrastructure from Richard Waldinger's paper
*"Automating the Derivation of Unification Algorithms: A Case Study in Deductive Program Synthesis"*
(`arXiv:2508.11136`, Section "A Brief Introduction to Deductive Program Synthesis", Subsection
"Mathematical Induction").

All definitions and theorems are universe-polymorphic under standard Lean axioms, with zero
decidable-equality assumptions imposed on carrier or variable types.

## Main declarations

* `Papers.arxiv_2508_11136.IsSubsequence`, `Papers.arxiv_2508_11136.IsInitialSubsequence`,
  `Papers.arxiv_2508_11136.SeqConverges`, `Papers.arxiv_2508_11136.SeqConvergesAt`:
  subsequences, initial subsequences, eventual stabilization of sequences, and unique convergence
  points (`seqConverges_iff_existsUnique_seqConvergesAt`).
* `Papers.arxiv_2508_11136.IsStrictlyDecreasingSeq`,
  `Papers.arxiv_2508_11136.HasNoDecreasingSeq`,
  `Papers.arxiv_2508_11136.wellFounded_iff_hasNoDecreasingSeq`,
  `Papers.arxiv_2508_11136.wellFounded_irrefl`, `Papers.arxiv_2508_11136.wellFounded_asymm`,
  `Papers.arxiv_2508_11136.natPrec`, `Papers.arxiv_2508_11136.wellFounded_induction_principle`,
  `Papers.arxiv_2508_11136.SExpr.wellFounded_occursProperly`: descending-chain characterization
  of well-foundedness, irreflexivity, asymmetry, the non-transitive predecessor benchmark, the
  Noetherian induction principle, and well-foundedness of proper subexpression occurrence.
* `Papers.arxiv_2508_11136.InducedRel`, `Papers.arxiv_2508_11136.wellFounded_inducedRel`,
  `Papers.arxiv_2508_11136.wellFounded_ssubset_of_finite`,
  `Papers.arxiv_2508_11136.SExpr.ltVars`, `Papers.arxiv_2508_11136.SExpr.ltSize`: induced
  well-founded relations, well-foundedness of strict subset on finite-set-valued functions, and the
  variable-set and size relations on symbolic expressions.
* `Papers.arxiv_2508_11136.ReflClosureRel`, `Papers.arxiv_2508_11136.IsWeaklyDecreasingSeq`,
  `Papers.arxiv_2508_11136.seqConverges_or_exists_strictlyDecreasing_subseq`,
  `Papers.arxiv_2508_11136.seqConverges_of_wellFounded_of_isWeaklyDecreasing`: reflexive closures,
  weakly decreasing sequences, the transitivity-free convergence-or-strict-subsequence dichotomy,
  and eventual convergence of weakly decreasing sequences under well-founded relations.
* `Papers.arxiv_2508_11136.FirstRel`, `Papers.arxiv_2508_11136.SExpr.pairLtVars`,
  `Papers.arxiv_2508_11136.SExpr.pairLtSize`: first-projection relation and tuple variable-set and
  size relations on pairs of expressions, together with decomposition laws.
* `Papers.arxiv_2508_11136.LexPair`, `Papers.arxiv_2508_11136.LexTriple`,
  `Papers.arxiv_2508_11136.InducedLex`, `Papers.arxiv_2508_11136.SExpr.varsSize`,
  `Papers.arxiv_2508_11136.lexSubsetLt`, `Papers.arxiv_2508_11136.SExpr.ltLexVarsSize`:
  lexicographic combinations on pairs and triples, reflexive lexicographic characterizations,
  induced lexicographic relations, and the `lex(vars, size)` well-founded order on expressions.

## Source correspondence

* `unify.tex`, lines 1165–1169: `IsSubsequence`, `IsInitialSubsequence`, `SeqConverges`,
  `SeqConvergesAt`, `seqConverges_iff_existsUnique_seqConvergesAt`.
* `unify.tex`, lines 1170–1200 (`prop:wf-irref`, `prop-wf-antisym`, `prop:wf-ind`,
  `prop:wf-subex`): `IsStrictlyDecreasingSeq`, `HasNoDecreasingSeq`,
  `wellFounded_iff_hasNoDecreasingSeq`, `wellFounded_irrefl`, `wellFounded_asymm`, `natPrec`,
  `wellFounded_natPrec`, `not_transitive_natPrec`, `wellFounded_induction_principle`,
  `SExpr.wellFounded_occursProperly`.
* `unify.tex`, lines 1201–1219 (`def:wf-induced`, `def:wf-vars`, `def:wf-size`): `InducedRel`,
  `wellFounded_inducedRel`, `wellFounded_ssubset_of_finite`, `SExpr.ltVars`,
  `SExpr.wellFounded_ltVars`, `SExpr.ltSize`, `SExpr.wellFounded_ltSize`,
  `SExpr.ltSize_left_of_not_isAtom`, `SExpr.ltSize_right_of_not_isAtom`.
* `unify.tex`, lines 1221–1250 (`def:rel-ref-clo`, `def:seq-weak-dec`, `prop:wf-seq-weak-dec`):
  `ReflClosureRel`, `SExpr.leVars_iff`, `IsWeaklyDecreasingSeq`,
  `seqConverges_or_exists_strictlyDecreasing_subseq`,
  `seqConverges_of_wellFounded_of_isWeaklyDecreasing`.
* `unify.tex`, lines 1251–1300 and lines 4364–4393: `FirstRel`, `wellFounded_firstRel`,
  `SExpr.pairLtVars`, `SExpr.wellFounded_pairLtVars`, `SExpr.pairLtSize`,
  `SExpr.wellFounded_pairLtSize`, `SExpr.exists_not_isAtom_not_pairLtVars_left_right`,
  `SExpr.pairLtSize_left_of_not_isAtom`, `SExpr.pairLtSize_right_of_not_isAtom`,
  `SExpr.vars_pair_subset_of_occursProperly`, `SExpr.vars_pair_left_subset_of_not_isAtom`,
  `SExpr.vars_pair_right_subset_of_not_isAtom`.
* `unify.tex`, lines 1304–1456 (`def:pairs-lex`, `prop:lex-refl`, `def:rel-induce-lex`,
  `def:fn-var-size`, `def:rel-lex-subset-size`, `def:rel-lex-vars-size`): `LexPair`,
  `lexPair_iff_reflClosure`, `wellFounded_lexPair`, `LexTriple`, `wellFounded_lexTriple`,
  `InducedLex`, `inducedLex_iff_inducedRel_lexPair`, `inducedLex_iff_reflClosure`,
  `wellFounded_inducedLex`, `SExpr.varsSize`, `lexSubsetLt`, `SExpr.ltLexVarsSize`,
  `SExpr.ltLexVarsSize_iff_inducedRel_varsSize`, `SExpr.ltLexVarsSize_iff_subset`,
  `SExpr.wellFounded_ltLexVarsSize`.

## Formalization Notes

* In `unify.tex`, lines 1293–1299, the displayed formulas state that for nonatomic expressions `e₁`
  and `e₂`, `⟨left(e₁), left(e₂)⟩ ≺_vars ⟨e₁, e₂⟩` and `⟨right(e₁), right(e₂)⟩ ≺_vars ⟨e₁, e₂⟩`
  with respect to strict variable-set inclusion `⊂`. When a variable is repeated across both
  branches, such as `e₁ = x • x` and `e₂ = x • x`, all variable sets equal `{x}`, so strict
  inclusion fails (`SExpr.exists_not_isAtom_not_pairLtVars_left_right`). The corresponding strict
  inequalities hold for `≺_size` (`SExpr.pairLtSize_left_of_not_isAtom`,
  `SExpr.pairLtSize_right_of_not_isAtom`), while variable sets satisfy weak inclusion `⊆`, matching
  the derivation step later in `unify.tex`, lines 4392–4393
  (`SExpr.vars_pair_left_subset_of_not_isAtom`, `SExpr.vars_pair_right_subset_of_not_isAtom`).
-/

@[expose] public section

namespace Papers.arxiv_2508_11136

universe u v w

/-! ### Sequences, Subsequences, and Stabilization Convergence -/

section Sequences

variable {α : Type u}

/-- Predicate stating that `a'` is a subsequence of `a`, extracted along a strictly increasing
index map `φ : ℕ → ℕ`. -/
def IsSubsequence (a' a : ℕ → α) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, a' n = a (φ n)

/-- Definitional unfolding of `IsSubsequence`. -/
theorem isSubsequence_def (a' a : ℕ → α) :
    IsSubsequence a' a = (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, a' n = a (φ n)) :=
  rfl

/-- Every sequence is a subsequence of itself. -/
theorem IsSubsequence.refl (a : ℕ → α) : IsSubsequence a a :=
  ⟨id, strictMono_id, fun _ ↦ rfl⟩

/-- The subsequence relation is transitive. -/
theorem IsSubsequence.trans {a'' a' a : ℕ → α}
    (h₁ : IsSubsequence a'' a') (h₂ : IsSubsequence a' a) : IsSubsequence a'' a := by
  rcases h₁ with ⟨φ₁, hφ₁, ha₁⟩
  rcases h₂ with ⟨φ₂, hφ₂, ha₂⟩
  exact ⟨φ₂ ∘ φ₁, hφ₂.comp hφ₁, fun n ↦ (ha₁ n).trans (ha₂ (φ₁ n))⟩

/-- Predicate stating that `a'` is an initial subsequence of `a`, i.e., a subsequence sharing the
same initial element `a' 0 = a 0`. -/
def IsInitialSubsequence (a' a : ℕ → α) : Prop :=
  IsSubsequence a' a ∧ a' 0 = a 0

/-- Definitional unfolding of `IsInitialSubsequence`. -/
theorem isInitialSubsequence_def (a' a : ℕ → α) :
    IsInitialSubsequence a' a = (IsSubsequence a' a ∧ a' 0 = a 0) :=
  rfl

/-- Every initial subsequence is a subsequence. -/
theorem IsInitialSubsequence.isSubsequence {a' a : ℕ → α}
    (h : IsInitialSubsequence a' a) : IsSubsequence a' a :=
  h.1

/-- Every sequence is an initial subsequence of itself. -/
theorem IsInitialSubsequence.refl (a : ℕ → α) : IsInitialSubsequence a a :=
  ⟨IsSubsequence.refl a, rfl⟩

/-- The initial-subsequence relation is transitive. -/
theorem IsInitialSubsequence.trans {a'' a' a : ℕ → α}
    (h₁ : IsInitialSubsequence a'' a') (h₂ : IsInitialSubsequence a' a) :
    IsInitialSubsequence a'' a :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- Predicate stating that a sequence `a : ℕ → α` converges (eventually stabilizes), meaning all
terms from some index `j` onward are equal to `a j`. -/
def SeqConverges (a : ℕ → α) : Prop :=
  ∃ j : ℕ, ∀ k ≥ j, a k = a j

/-- Definitional unfolding of `SeqConverges`. -/
theorem seqConverges_def (a : ℕ → α) :
    SeqConverges a = (∃ j : ℕ, ∀ k ≥ j, a k = a j) :=
  rfl

/-- Predicate stating that `j` is the least index from which the sequence `a` is constant. -/
def SeqConvergesAt (a : ℕ → α) (j : ℕ) : Prop :=
  (∀ k ≥ j, a k = a j) ∧ ∀ i < j, ¬ (∀ k ≥ i, a k = a i)

/-- Definitional unfolding of `SeqConvergesAt`. -/
theorem seqConvergesAt_def (a : ℕ → α) (j : ℕ) :
    SeqConvergesAt a j = ((∀ k ≥ j, a k = a j) ∧ ∀ i < j, ¬ (∀ k ≥ i, a k = a i)) :=
  rfl

/-- A sequence converges if and only if there exists a unique index `j` at which it converges. -/
theorem seqConverges_iff_existsUnique_seqConvergesAt {a : ℕ → α} :
    SeqConverges a ↔ ∃! j, SeqConvergesAt a j := by
  classical
  constructor
  · intro h
    refine ⟨Nat.find h, ⟨Nat.find_spec h, fun i hi ↦ Nat.find_min h hi⟩, ?_⟩
    intro j ⟨hj₁, hj₂⟩
    exact Nat.le_antisymm (Nat.le_of_not_lt fun hlt ↦ hj₂ (Nat.find h) hlt (Nat.find_spec h))
      (Nat.find_min' h hj₁)
  · rintro ⟨j, ⟨hj, _⟩, _⟩
    exact ⟨j, hj⟩

end Sequences

/-! ### Well-Founded Relations, Noetherian Induction, and Proper Subexpressions -/

section WellFoundedBasics

variable {α : Type u} {r : α → α → Prop}

/-- Predicate stating that `a : ℕ → α` is an infinite strictly decreasing sequence with respect to
`r`, i.e., `r (a (n + 1)) (a n)` holds for every `n`. -/
def IsStrictlyDecreasingSeq (r : α → α → Prop) (a : ℕ → α) : Prop :=
  ∀ n, r (a (n + 1)) (a n)

/-- Definitional unfolding of `IsStrictlyDecreasingSeq`. -/
theorem isStrictlyDecreasingSeq_def (r : α → α → Prop) (a : ℕ → α) :
    IsStrictlyDecreasingSeq r a = (∀ n, r (a (n + 1)) (a n)) :=
  rfl

/-- Predicate stating that `r` admits no infinite strictly decreasing sequence. -/
def HasNoDecreasingSeq (r : α → α → Prop) : Prop :=
  ¬ ∃ a : ℕ → α, IsStrictlyDecreasingSeq r a

/-- Definitional unfolding of `HasNoDecreasingSeq`. -/
theorem hasNoDecreasingSeq_def (r : α → α → Prop) :
    HasNoDecreasingSeq r = (¬ ∃ a : ℕ → α, IsStrictlyDecreasingSeq r a) :=
  rfl

/-- A binary relation is well-founded if and only if it admits no infinite strictly decreasing
sequence. -/
theorem wellFounded_iff_hasNoDecreasingSeq :
    WellFounded r ↔ HasNoDecreasingSeq r := by
  rw [wellFounded_iff_isEmpty_descending_chain, hasNoDecreasingSeq_def]
  constructor
  · rintro h ⟨a, ha⟩
    exact h.false ⟨a, ha⟩
  · intro h
    exact ⟨fun ⟨a, ha⟩ ↦ h ⟨a, ha⟩⟩

/-- Every well-founded relation is irreflexive: if `r x x`, the constant sequence `x, x, x, ...`
would be strictly decreasing. -/
theorem wellFounded_irrefl (hr : WellFounded r) (x : α) : ¬ r x x := by
  intro hxx
  exact wellFounded_iff_hasNoDecreasingSeq.mp hr ⟨fun _ ↦ x, fun _ ↦ hxx⟩

/-- Every well-founded relation is asymmetric (called antisymmetric in the source text for strict
relations): `r x y` and `r y x` cannot hold simultaneously. -/
theorem wellFounded_asymm (hr : WellFounded r) (x y : α) : ¬ (r x y ∧ r y x) := by
  rintro ⟨hxy, hyx⟩
  let a : ℕ → α := fun n ↦ if n % 2 = 0 then x else y
  have ha : IsStrictlyDecreasingSeq r a := by
    intro n
    dsimp [a]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have hn1 : (n + 1) % 2 = 1 := by omega
      rw [hn, hn1]
      exact hyx
    · have hn1 : (n + 1) % 2 = 0 := by omega
      rw [hn, hn1]
      exact hxy
  exact wellFounded_iff_hasNoDecreasingSeq.mp hr ⟨a, ha⟩

/-- Immediate-predecessor relation `x + 1 = y` on natural numbers, used as the benchmark example of
a well-founded relation that is not transitive. -/
def natPrec (x y : ℕ) : Prop :=
  x + 1 = y

/-- Definitional unfolding of `natPrec`. -/
theorem natPrec_def (x y : ℕ) : natPrec x y = (x + 1 = y) :=
  rfl

/-- Characterization of `natPrec`. -/
@[simp, grind =]
theorem natPrec_iff {x y : ℕ} : natPrec x y ↔ x + 1 = y :=
  Iff.rfl

/-- The immediate-predecessor relation `natPrec` on `ℕ` is well-founded. -/
theorem wellFounded_natPrec : WellFounded natPrec :=
  Subrelation.wf (fun {_ _} h ↦ Nat.lt_of_succ_le (Nat.le_of_eq h)) Nat.lt_wfRel.wf

/-- The immediate-predecessor relation `natPrec` on `ℕ` is not transitive. -/
theorem not_transitive_natPrec : ¬ (∀ x y z, natPrec x y → natPrec y z → natPrec x z) := by
  intro htr
  have h02 : natPrec 0 2 := htr 0 1 2 rfl rfl
  rw [natPrec_iff] at h02
  omega

/-- Well-founded (Noetherian) induction principle over a well-founded relation `r`. -/
theorem wellFounded_induction_principle {P : α → Prop} (hr : WellFounded r)
    (hstep : ∀ a, (∀ x, r x a → P x) → P a) : ∀ a, P a :=
  fun a ↦ hr.induction a hstep

end WellFoundedBasics

namespace SExpr

/-- The proper-subexpression relation `OccursProperly` (`ε`) on symbolic expressions is
well-founded. -/
theorem wellFounded_occursProperly {C : Type u} {V : Type v} :
    WellFounded (SExpr.OccursProperly : SExpr C V → SExpr C V → Prop) :=
  Subrelation.wf (fun {_ _} h ↦ SExpr.size_lt_of_occursProperly h)
    (InvImage.wf SExpr.size Nat.lt_wfRel.wf)

end SExpr

/-! ### Induced Relations, Finite-Set Strict Inclusion, `ltVars`, and `ltSize` -/

section InducedRelations

variable {α : Type u} {β : Type v}

/-- Binary relation on `α` induced by pulling back `r : β → β → Prop` along `g : α → β`. -/
def InducedRel (g : α → β) (r : β → β → Prop) (x y : α) : Prop :=
  r (g x) (g y)

/-- Definitional unfolding of `InducedRel`. -/
theorem inducedRel_def (g : α → β) (r : β → β → Prop) (x y : α) :
    InducedRel g r x y = r (g x) (g y) :=
  rfl

/-- Characterization of the relation induced by `g` and `r`. -/
@[simp, grind =]
theorem inducedRel_iff {g : α → β} {r : β → β → Prop} {x y : α} :
    InducedRel g r x y ↔ r (g x) (g y) :=
  Iff.rfl

/-- Pulling back a well-founded relation along any unary function preserves well-foundedness. -/
theorem wellFounded_inducedRel {g : α → β} {r : β → β → Prop} (hr : WellFounded r) :
    WellFounded (InducedRel g r) :=
  InvImage.wf g hr

/-- If `f : α → Set β` assigns a finite set to every element of `α`, then the strict-subset relation
`x ↦ y ↦ f x ⊂ f y` is well-founded on `α`. -/
theorem wellFounded_ssubset_of_finite (f : α → Set β) (hf : ∀ a, (f a).Finite) :
    WellFounded (fun x y : α ↦ f x ⊂ f y) := by
  classical
  refine Subrelation.wf (r := InvImage (· < ·) (fun a : α ↦ (hf a).toFinset.card)) ?_
    (InvImage.wf (fun a : α ↦ (hf a).toFinset.card) Nat.lt_wfRel.wf)
  intro x y hxy
  exact Finset.card_lt_card ((Set.Finite.toFinset_ssubset_toFinset).mpr hxy)

end InducedRelations

namespace SExpr

section VarsAndSizeOrders

variable {C : Type u} {V : Type v}

/-- Strict variable-set inclusion ordering `≺_vars` on symbolic expressions, holding when
`e₁.vars ⊂ e₂.vars`. -/
def ltVars (e₁ e₂ : SExpr C V) : Prop :=
  e₁.vars ⊂ e₂.vars

/-- Definitional unfolding of `SExpr.ltVars`. -/
theorem ltVars_def (e₁ e₂ : SExpr C V) : e₁.ltVars e₂ = (e₁.vars ⊂ e₂.vars) :=
  rfl

/-- Characterization of `SExpr.ltVars` as strict inclusion of variable sets. -/
@[simp, grind =]
theorem ltVars_iff {e₁ e₂ : SExpr C V} : e₁.ltVars e₂ ↔ e₁.vars ⊂ e₂.vars :=
  Iff.rfl

/-- `SExpr.ltVars` coincides with the relation induced by `SExpr.vars` and `(· ⊂ ·)`. -/
theorem ltVars_eq_inducedRel :
    (SExpr.ltVars : SExpr C V → SExpr C V → Prop) = InducedRel SExpr.vars (· ⊂ ·) :=
  rfl

/-- The strict variable-set relation `SExpr.ltVars` is well-founded on symbolic expressions. -/
theorem wellFounded_ltVars : WellFounded (SExpr.ltVars : SExpr C V → SExpr C V → Prop) :=
  wellFounded_ssubset_of_finite SExpr.vars SExpr.finite_vars

/-- Strict size ordering `≺_size` on symbolic expressions, holding when `e₁.size < e₂.size`. -/
def ltSize (e₁ e₂ : SExpr C V) : Prop :=
  e₁.size < e₂.size

/-- Definitional unfolding of `SExpr.ltSize`. -/
theorem ltSize_def (e₁ e₂ : SExpr C V) : e₁.ltSize e₂ = (e₁.size < e₂.size) :=
  rfl

/-- Characterization of `SExpr.ltSize` as strict inequality of expression sizes. -/
@[simp, grind =]
theorem ltSize_iff {e₁ e₂ : SExpr C V} : e₁.ltSize e₂ ↔ e₁.size < e₂.size :=
  Iff.rfl

/-- `SExpr.ltSize` coincides with the relation induced by `SExpr.size` and `(· < ·)`. -/
theorem ltSize_eq_inducedRel :
    (SExpr.ltSize : SExpr C V → SExpr C V → Prop) = InducedRel SExpr.size (· < ·) :=
  rfl

/-- The strict size relation `SExpr.ltSize` is well-founded on symbolic expressions. -/
theorem wellFounded_ltSize : WellFounded (SExpr.ltSize : SExpr C V → SExpr C V → Prop) :=
  wellFounded_inducedRel Nat.lt_wfRel.wf

/-- For any nonatomic expression `e`, its left component precedes `e` under `ltSize`. -/
theorem ltSize_left_of_not_isAtom {e : SExpr C V} (h : ¬ e.IsAtom) : e.left.ltSize e :=
  ltSize_iff.mpr (SExpr.size_left_lt_of_not_isAtom h)

/-- For any nonatomic expression `e`, its right component precedes `e` under `ltSize`. -/
theorem ltSize_right_of_not_isAtom {e : SExpr C V} (h : ¬ e.IsAtom) : e.right.ltSize e :=
  ltSize_iff.mpr (SExpr.size_right_lt_of_not_isAtom h)

end VarsAndSizeOrders

end SExpr

/-! ### Reflexive Closures and Weakly Decreasing Sequences -/

section WeaklyDecreasing

variable {α : Type u}

/-- Reflexive closure `≼_r` of a binary relation `r`, holding when `r x y` or `x = y`. -/
def ReflClosureRel (r : α → α → Prop) (x y : α) : Prop :=
  r x y ∨ x = y

/-- Definitional unfolding of `ReflClosureRel`. -/
theorem reflClosureRel_def (r : α → α → Prop) (x y : α) :
    ReflClosureRel r x y = (r x y ∨ x = y) :=
  rfl

/-- Characterization of the reflexive closure `ReflClosureRel`. -/
@[simp, grind =]
theorem reflClosureRel_iff {r : α → α → Prop} {x y : α} :
    ReflClosureRel r x y ↔ r x y ∨ x = y :=
  Iff.rfl

/-- Every element is related to itself under `ReflClosureRel r`. -/
theorem ReflClosureRel.refl (r : α → α → Prop) (x : α) : ReflClosureRel r x x :=
  Or.inr rfl

/-- Any pair related by `r` is related by `ReflClosureRel r`. -/
theorem ReflClosureRel.of_rel {r : α → α → Prop} {x y : α} (h : r x y) :
    ReflClosureRel r x y :=
  Or.inl h

/-- Predicate stating that `a : ℕ → α` is weakly decreasing with respect to `r`, meaning
`r (a (n + 1)) (a n) ∨ a (n + 1) = a n` for every `n`. -/
def IsWeaklyDecreasingSeq (r : α → α → Prop) (a : ℕ → α) : Prop :=
  ∀ n, ReflClosureRel r (a (n + 1)) (a n)

/-- Definitional unfolding of `IsWeaklyDecreasingSeq`. -/
theorem isWeaklyDecreasingSeq_def (r : α → α → Prop) (a : ℕ → α) :
    IsWeaklyDecreasingSeq r a = (∀ n, ReflClosureRel r (a (n + 1)) (a n)) :=
  rfl

/-- Dichotomy for weakly decreasing sequences (requiring no transitivity on `r`): every weakly
decreasing sequence either converges or admits an initial strictly decreasing subsequence. -/
theorem seqConverges_or_exists_strictlyDecreasing_subseq {r : α → α → Prop} {a : ℕ → α}
    (ha : IsWeaklyDecreasingSeq r a) :
    SeqConverges a ∨ ∃ b : ℕ → α, IsInitialSubsequence b a ∧ IsStrictlyDecreasingSeq r b := by
  classical
  by_cases hconv : SeqConverges a
  · exact Or.inl hconv
  · right
    have hstep : ∀ i : ℕ, ∃ m : ℕ, i < m ∧ a m ≠ a i := by
      intro i
      by_contra hno
      push Not at hno
      apply hconv
      refine ⟨i, fun k hk ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · rfl
      · exact hno k hlt
    let nextIdx (idx : ℕ) : ℕ := @Nat.find _ (Classical.decPred _) (hstep idx)
    have nextIdx_spec (idx : ℕ) : idx < nextIdx idx ∧ a (nextIdx idx) ≠ a idx :=
      @Nat.find_spec _ (Classical.decPred _) (hstep idx)
    have nextIdx_min (idx m : ℕ) (hm : m < nextIdx idx) : ¬ (idx < m ∧ a m ≠ a idx) :=
      @Nat.find_min _ (Classical.decPred _) (hstep idx) m hm
    let φ : ℕ → ℕ := fun n ↦ Nat.rec 0 (fun _ idx ↦ nextIdx idx) n
    have hφ_succ : ∀ k, φ (k + 1) = nextIdx (φ k) := fun _ ↦ rfl
    have hφ_lt : ∀ k, φ k < φ (k + 1) := by
      intro k
      rw [hφ_succ]
      exact (nextIdx_spec (φ k)).1
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_lt
    refine ⟨fun n ↦ a (φ n), ⟨⟨φ, hφ_mono, fun _ ↦ rfl⟩, rfl⟩, ?_⟩
    intro k
    have hlt : φ k < φ (k + 1) := hφ_lt k
    have hne : a (φ (k + 1)) ≠ a (φ k) := by
      rw [hφ_succ]
      exact (nextIdx_spec (φ k)).2
    have hpred_lt : φ (k + 1) - 1 < nextIdx (φ k) := by
      rw [← hφ_succ]
      omega
    have hpred_ge : φ k ≤ φ (k + 1) - 1 := by omega
    have hpred_eq : a (φ (k + 1) - 1) = a (φ k) := by
      rcases Nat.eq_or_lt_of_le hpred_ge with heq | hgt
      · rw [← heq]
      · by_contra hneq
        exact nextIdx_min (φ k) (φ (k + 1) - 1) hpred_lt ⟨hgt, hneq⟩
    have hm : φ (k + 1) - 1 + 1 = φ (k + 1) := by omega
    have hw : ReflClosureRel r (a (φ (k + 1))) (a (φ (k + 1) - 1)) := by
      simpa only [hm] using ha (φ (k + 1) - 1)
    rw [hpred_eq, reflClosureRel_iff] at hw
    rcases hw with hrel | heq
    · exact hrel
    · exact absurd heq hne

/-- Weakly decreasing sequence property of well-founded relations: if `r` is well-founded, every
sequence that is weakly decreasing with respect to `r` eventually converges. -/
theorem seqConverges_of_wellFounded_of_isWeaklyDecreasing {r : α → α → Prop} {a : ℕ → α}
    (hr : WellFounded r) (ha : IsWeaklyDecreasingSeq r a) : SeqConverges a := by
  rcases seqConverges_or_exists_strictlyDecreasing_subseq ha with hconv | ⟨b, _, hb⟩
  · exact hconv
  · exact False.elim (wellFounded_iff_hasNoDecreasingSeq.mp hr ⟨b, hb⟩)

end WeaklyDecreasing

namespace SExpr

/-- Reflexive-closure characterization of `SExpr.ltVars`: `ReflClosureRel ltVars e₁ e₂` holds if
and only if `e₁.vars ⊂ e₂.vars` or `e₁ = e₂`. -/
theorem leVars_iff {C : Type u} {V : Type v} {e₁ e₂ : SExpr C V} :
    ReflClosureRel SExpr.ltVars e₁ e₂ ↔ e₁.vars ⊂ e₂.vars ∨ e₁ = e₂ :=
  Iff.rfl

end SExpr

/-! ### Well-Founded Relations on Pairs and Expression-Pair Orders -/

section TupleRelations

variable {α : Type u} {β : Type v}

/-- Binary relation on pairs `α × β` induced by applying `r` to first components and ignoring
second components. -/
def FirstRel (r : α → α → Prop) (p q : α × β) : Prop :=
  InducedRel Prod.fst r p q

/-- Definitional unfolding of `FirstRel`. -/
theorem firstRel_def (r : α → α → Prop) (p q : α × β) :
    FirstRel r p q = InducedRel Prod.fst r p q :=
  rfl

/-- Characterization of `FirstRel` via first projections. -/
@[simp, grind =]
theorem firstRel_iff {r : α → α → Prop} {p q : α × β} :
    FirstRel r p q ↔ r p.1 q.1 :=
  Iff.rfl

/-- If `r` is well-founded on `α`, then `FirstRel r` is well-founded on `α × β`. -/
theorem wellFounded_firstRel {r : α → α → Prop} (hr : WellFounded r) :
    WellFounded (FirstRel r : α × β → α × β → Prop) :=
  wellFounded_inducedRel (g := Prod.fst) hr

end TupleRelations

namespace SExpr

section PairOrders

variable {C : Type u} {V : Type v}

/-- Strict variable-set ordering on pairs of symbolic expressions, holding when
`(pair p.1 p.2).vars ⊂ (pair q.1 q.2).vars`. -/
def pairLtVars (p q : SExpr C V × SExpr C V) : Prop :=
  (SExpr.pair p.1 p.2).vars ⊂ (SExpr.pair q.1 q.2).vars

/-- Definitional unfolding of `SExpr.pairLtVars`. -/
theorem pairLtVars_def (p q : SExpr C V × SExpr C V) :
    pairLtVars p q = ((SExpr.pair p.1 p.2).vars ⊂ (SExpr.pair q.1 q.2).vars) :=
  rfl

/-- Characterization of `SExpr.pairLtVars` via union of variable sets. -/
@[simp, grind =]
theorem pairLtVars_iff {p q : SExpr C V × SExpr C V} :
    pairLtVars p q ↔ p.1.vars ∪ p.2.vars ⊂ q.1.vars ∪ q.2.vars := by
  simp [pairLtVars_def]

/-- The strict variable-set relation `SExpr.pairLtVars` on pairs of expressions is well-founded. -/
theorem wellFounded_pairLtVars :
    WellFounded (SExpr.pairLtVars : SExpr C V × SExpr C V → SExpr C V × SExpr C V → Prop) :=
  wellFounded_ssubset_of_finite (fun p : SExpr C V × SExpr C V ↦ (SExpr.pair p.1 p.2).vars)
    (fun p ↦ SExpr.finite_vars (SExpr.pair p.1 p.2))

/-- Strict size ordering on pairs of symbolic expressions, holding when
`(pair p.1 p.2).size < (pair q.1 q.2).size`. -/
def pairLtSize (p q : SExpr C V × SExpr C V) : Prop :=
  (SExpr.pair p.1 p.2).size < (SExpr.pair q.1 q.2).size

/-- Definitional unfolding of `SExpr.pairLtSize`. -/
theorem pairLtSize_def (p q : SExpr C V × SExpr C V) :
    pairLtSize p q = ((SExpr.pair p.1 p.2).size < (SExpr.pair q.1 q.2).size) :=
  rfl

/-- Characterization of `SExpr.pairLtSize` via the sum of component sizes. -/
@[simp, grind =]
theorem pairLtSize_iff {p q : SExpr C V × SExpr C V} :
    pairLtSize p q ↔ p.1.size + p.2.size < q.1.size + q.2.size := by
  simp only [pairLtSize_def, SExpr.size_pair]
  omega

/-- The strict size relation `SExpr.pairLtSize` on pairs of expressions is well-founded. -/
theorem wellFounded_pairLtSize :
    WellFounded (SExpr.pairLtSize : SExpr C V × SExpr C V → SExpr C V × SExpr C V → Prop) :=
  wellFounded_inducedRel (g := fun p : SExpr C V × SExpr C V ↦ (SExpr.pair p.1 p.2).size)
    Nat.lt_wfRel.wf

/-- Counterexample to the literal `≺_vars` pair decomposition display in the source text: for any
variable `x`, taking `e₁ = x • x` and `e₂ = x • x` gives nonatomic expressions for which neither
`(e₁.left, e₂.left)` nor `(e₁.right, e₂.right)` strictly decreases variable sets relative to
`(e₁, e₂)`. -/
theorem exists_not_isAtom_not_pairLtVars_left_right (x : V) :
    ∃ e₁ e₂ : SExpr C V,
      ¬ e₁.IsAtom ∧ ¬ e₂.IsAtom ∧
        ¬ SExpr.pairLtVars (e₁.left, e₂.left) (e₁, e₂) ∧
        ¬ SExpr.pairLtVars (e₁.right, e₂.right) (e₁, e₂) := by
  refine ⟨.cons (.var x) (.var x), .cons (.var x) (.var x),
    SExpr.not_isAtom_cons _ _, SExpr.not_isAtom_cons _ _, ?_, ?_⟩ <;> simp

/-- Repaired strict left-component property on pairs: for nonatomic `e₁` and `e₂`,
`(e₁.left, e₂.left)` strictly precedes `(e₁, e₂)` under `pairLtSize`. -/
theorem pairLtSize_left_of_not_isAtom {e₁ e₂ : SExpr C V}
    (h₁ : ¬ e₁.IsAtom) (h₂ : ¬ e₂.IsAtom) :
    SExpr.pairLtSize (e₁.left, e₂.left) (e₁, e₂) := by
  simp only [pairLtSize_iff]
  have hs₁ := SExpr.size_left_lt_of_not_isAtom h₁
  have hs₂ := SExpr.size_left_lt_of_not_isAtom h₂
  omega

/-- Repaired strict right-component property on pairs: for nonatomic `e₁` and `e₂`,
`(e₁.right, e₂.right)` strictly precedes `(e₁, e₂)` under `pairLtSize`. -/
theorem pairLtSize_right_of_not_isAtom {e₁ e₂ : SExpr C V}
    (h₁ : ¬ e₁.IsAtom) (h₂ : ¬ e₂.IsAtom) :
    SExpr.pairLtSize (e₁.right, e₂.right) (e₁, e₂) := by
  simp only [pairLtSize_iff]
  have hs₁ := SExpr.size_right_lt_of_not_isAtom h₁
  have hs₂ := SExpr.size_right_lt_of_not_isAtom h₂
  omega

/-- Componentwise proper occurrence implies weak inclusion of pair variable sets
(`d₁ ε e₁ ∧ d₂ ε e₂ ⇒ vars(⟨d₁, d₂⟩) ⊆ vars(⟨e₁, e₂⟩)`). -/
theorem vars_pair_subset_of_occursProperly {d₁ d₂ e₁ e₂ : SExpr C V}
    (h₁ : d₁.OccursProperly e₁) (h₂ : d₂.OccursProperly e₂) :
    (SExpr.pair d₁ d₂).vars ⊆ (SExpr.pair e₁ e₂).vars := by
  simp only [SExpr.vars_pair]
  exact Set.union_subset_union (SExpr.vars_subset_of_occursProperly h₁)
    (SExpr.vars_subset_of_occursProperly h₂)

/-- Repaired weak left-component variable-set inclusion on pairs: for nonatomic `e₁` and `e₂`,
`vars(⟨left(e₁), left(e₂)⟩) ⊆ vars(⟨e₁, e₂⟩)`. -/
theorem vars_pair_left_subset_of_not_isAtom {e₁ e₂ : SExpr C V}
    (h₁ : ¬ e₁.IsAtom) (h₂ : ¬ e₂.IsAtom) :
    (SExpr.pair e₁.left e₂.left).vars ⊆ (SExpr.pair e₁ e₂).vars :=
  vars_pair_subset_of_occursProperly (SExpr.occursProperly_left_of_not_isAtom h₁)
    (SExpr.occursProperly_left_of_not_isAtom h₂)

/-- Repaired weak right-component variable-set inclusion on pairs: for nonatomic `e₁` and `e₂`,
`vars(⟨right(e₁), right(e₂)⟩) ⊆ vars(⟨e₁, e₂⟩)`. -/
theorem vars_pair_right_subset_of_not_isAtom {e₁ e₂ : SExpr C V}
    (h₁ : ¬ e₁.IsAtom) (h₂ : ¬ e₂.IsAtom) :
    (SExpr.pair e₁.right e₂.right).vars ⊆ (SExpr.pair e₁ e₂).vars :=
  vars_pair_subset_of_occursProperly (SExpr.occursProperly_right_of_not_isAtom h₁)
    (SExpr.occursProperly_right_of_not_isAtom h₂)

end PairOrders

end SExpr

/-! ### Lexicographic Combinations and Lexicographic Induced Relations -/

section Lexicographic

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Lexicographic combination `≺_lex(r₁, r₂)` of two binary relations on pairs `α × β`. -/
def LexPair (r₁ : α → α → Prop) (r₂ : β → β → Prop) (p q : α × β) : Prop :=
  r₁ p.1 q.1 ∨ (p.1 = q.1 ∧ r₂ p.2 q.2)

/-- Definitional unfolding of `LexPair`. -/
theorem lexPair_def (r₁ : α → α → Prop) (r₂ : β → β → Prop) (p q : α × β) :
    LexPair r₁ r₂ p q = (r₁ p.1 q.1 ∨ (p.1 = q.1 ∧ r₂ p.2 q.2)) :=
  rfl

/-- Characterization of `LexPair`. -/
@[simp, grind =]
theorem lexPair_iff {r₁ : α → α → Prop} {r₂ : β → β → Prop} {p q : α × β} :
    LexPair r₁ r₂ p q ↔ r₁ p.1 q.1 ∨ (p.1 = q.1 ∧ r₂ p.2 q.2) :=
  Iff.rfl

/-- Equivalence between `LexPair` and `Prod.Lex`. -/
theorem lexPair_iff_prodLex {r₁ : α → α → Prop} {r₂ : β → β → Prop} {p q : α × β} :
    LexPair r₁ r₂ p q ↔ Prod.Lex r₁ r₂ p q :=
  Prod.lex_def.symm

/-- Reflexive lexicographic property: `LexPair r₁ r₂ p q` is equivalent to replacing `p.1 = q.1`
in the second disjunct by `ReflClosureRel r₁ p.1 q.1`. -/
theorem lexPair_iff_reflClosure {r₁ : α → α → Prop} {r₂ : β → β → Prop} {p q : α × β} :
    LexPair r₁ r₂ p q ↔ r₁ p.1 q.1 ∨ (ReflClosureRel r₁ p.1 q.1 ∧ r₂ p.2 q.2) := by
  simp only [lexPair_iff, reflClosureRel_iff]
  constructor
  · rintro (h₁ | ⟨heq, h₂⟩)
    · exact Or.inl h₁
    · exact Or.inr ⟨Or.inr heq, h₂⟩
  · rintro (h₁ | ⟨h₁ | heq, h₂⟩)
    · exact Or.inl h₁
    · exact Or.inl h₁
    · exact Or.inr ⟨heq, h₂⟩

/-- If `r₁` and `r₂` are well-founded, their lexicographic combination `LexPair r₁ r₂` is
well-founded. -/
theorem wellFounded_lexPair {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (hr₁ : WellFounded r₁) (hr₂ : WellFounded r₂) : WellFounded (LexPair r₁ r₂) :=
  Subrelation.wf (fun {_ _} h ↦ lexPair_iff_prodLex.mp h)
    (Prod.lex ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩).wf

/-- Lexicographic combination `≺_lex(r₁, r₂, r₃)` of three binary relations on triples
`α × β × γ`. -/
def LexTriple (r₁ : α → α → Prop) (r₂ : β → β → Prop) (r₃ : γ → γ → Prop)
    (p q : α × β × γ) : Prop :=
  r₁ p.1 q.1 ∨ (p.1 = q.1 ∧ r₂ p.2.1 q.2.1) ∨ (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ r₃ p.2.2 q.2.2)

/-- Definitional unfolding of `LexTriple`. -/
theorem lexTriple_def (r₁ : α → α → Prop) (r₂ : β → β → Prop) (r₃ : γ → γ → Prop)
    (p q : α × β × γ) :
    LexTriple r₁ r₂ r₃ p q =
      (r₁ p.1 q.1 ∨ (p.1 = q.1 ∧ r₂ p.2.1 q.2.1) ∨
        (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ r₃ p.2.2 q.2.2)) :=
  rfl

/-- Characterization of `LexTriple`. -/
@[simp, grind =]
theorem lexTriple_iff {r₁ : α → α → Prop} {r₂ : β → β → Prop} {r₃ : γ → γ → Prop}
    {p q : α × β × γ} :
    LexTriple r₁ r₂ r₃ p q ↔
      r₁ p.1 q.1 ∨ (p.1 = q.1 ∧ r₂ p.2.1 q.2.1) ∨
        (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ r₃ p.2.2 q.2.2) :=
  Iff.rfl

/-- Characterization of `LexTriple` as nested `LexPair`. -/
theorem lexTriple_iff_lexPair {r₁ : α → α → Prop} {r₂ : β → β → Prop} {r₃ : γ → γ → Prop}
    {p q : α × β × γ} :
    LexTriple r₁ r₂ r₃ p q ↔ LexPair r₁ (LexPair r₂ r₃) p q := by
  simp only [lexTriple_def, lexPair_iff]
  tauto

/-- If `r₁`, `r₂`, and `r₃` are well-founded, their triple lexicographic combination
`LexTriple r₁ r₂ r₃` is well-founded. -/
theorem wellFounded_lexTriple {r₁ : α → α → Prop} {r₂ : β → β → Prop} {r₃ : γ → γ → Prop}
    (hr₁ : WellFounded r₁) (hr₂ : WellFounded r₂) (hr₃ : WellFounded r₃) :
    WellFounded (LexTriple r₁ r₂ r₃) :=
  Subrelation.wf (fun {_ _} h ↦ lexTriple_iff_lexPair.mp h)
    (wellFounded_lexPair hr₁ (wellFounded_lexPair hr₂ hr₃))

end Lexicographic

section InducedLexicographic

variable {α : Type u} {β₁ : Type v} {β₂ : Type w}

/-- Lexicographic combination of two induced relations on a common carrier `α`. -/
def InducedLex (g₁ : α → β₁) (r₁ : β₁ → β₁ → Prop) (g₂ : α → β₂) (r₂ : β₂ → β₂ → Prop)
    (x y : α) : Prop :=
  r₁ (g₁ x) (g₁ y) ∨ (g₁ x = g₁ y ∧ r₂ (g₂ x) (g₂ y))

/-- Definitional unfolding of `InducedLex`. -/
theorem inducedLex_def (g₁ : α → β₁) (r₁ : β₁ → β₁ → Prop) (g₂ : α → β₂) (r₂ : β₂ → β₂ → Prop)
    (x y : α) :
    InducedLex g₁ r₁ g₂ r₂ x y = (r₁ (g₁ x) (g₁ y) ∨ (g₁ x = g₁ y ∧ r₂ (g₂ x) (g₂ y))) :=
  rfl

/-- Characterization of `InducedLex`. -/
@[simp, grind =]
theorem inducedLex_iff {g₁ : α → β₁} {r₁ : β₁ → β₁ → Prop}
    {g₂ : α → β₂} {r₂ : β₂ → β₂ → Prop} {x y : α} :
    InducedLex g₁ r₁ g₂ r₂ x y ↔ r₁ (g₁ x) (g₁ y) ∨ (g₁ x = g₁ y ∧ r₂ (g₂ x) (g₂ y)) :=
  Iff.rfl

/-- `InducedLex g₁ r₁ g₂ r₂` coincides with the relation induced by `x ↦ (g₁ x, g₂ x)` on
`LexPair r₁ r₂`. -/
theorem inducedLex_iff_inducedRel_lexPair {g₁ : α → β₁} {r₁ : β₁ → β₁ → Prop}
    {g₂ : α → β₂} {r₂ : β₂ → β₂ → Prop} {x y : α} :
    InducedLex g₁ r₁ g₂ r₂ x y ↔ InducedRel (fun a ↦ (g₁ a, g₂ a)) (LexPair r₁ r₂) x y :=
  Iff.rfl

/-- Reflexive lexicographic characterization of `InducedLex`. -/
theorem inducedLex_iff_reflClosure {g₁ : α → β₁} {r₁ : β₁ → β₁ → Prop}
    {g₂ : α → β₂} {r₂ : β₂ → β₂ → Prop} {x y : α} :
    InducedLex g₁ r₁ g₂ r₂ x y ↔
      r₁ (g₁ x) (g₁ y) ∨ (ReflClosureRel r₁ (g₁ x) (g₁ y) ∧ r₂ (g₂ x) (g₂ y)) := by
  rw [inducedLex_iff_inducedRel_lexPair, inducedRel_iff, lexPair_iff_reflClosure]

/-- If `r₁` and `r₂` are well-founded, then `InducedLex g₁ r₁ g₂ r₂` is well-founded. -/
theorem wellFounded_inducedLex {g₁ : α → β₁} {r₁ : β₁ → β₁ → Prop}
    {g₂ : α → β₂} {r₂ : β₂ → β₂ → Prop} (hr₁ : WellFounded r₁) (hr₂ : WellFounded r₂) :
    WellFounded (InducedLex g₁ r₁ g₂ r₂) :=
  wellFounded_inducedRel (g := fun a ↦ (g₁ a, g₂ a)) (wellFounded_lexPair hr₁ hr₂)

end InducedLexicographic

/-- Lexicographic relation `≺_lex(⊂, <)` on pairs `(s, n) : Set V × ℕ`, comparing sets by strict
inclusion first and natural numbers by `<` when sets are equal. -/
def lexSubsetLt {V : Type v} (p q : Set V × ℕ) : Prop :=
  LexPair (· ⊂ ·) (· < ·) p q

/-- Definitional unfolding of `lexSubsetLt`. -/
theorem lexSubsetLt_def {V : Type v} (p q : Set V × ℕ) :
    lexSubsetLt p q = LexPair (· ⊂ ·) (· < ·) p q :=
  rfl

/-- Characterization of `lexSubsetLt`. -/
@[simp, grind =]
theorem lexSubsetLt_iff {V : Type v} {p q : Set V × ℕ} :
    lexSubsetLt p q ↔ p.1 ⊂ q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) :=
  Iff.rfl

namespace SExpr

section LexVarsSize

variable {C : Type u} {V : Type v}

/-- Combined `vars-size` map sending a symbolic expression `e` to `(e.vars, e.size)`. -/
def varsSize (e : SExpr C V) : Set V × ℕ :=
  (e.vars, e.size)

/-- Definitional unfolding of `SExpr.varsSize`. -/
theorem varsSize_def (e : SExpr C V) : e.varsSize = (e.vars, e.size) :=
  rfl

/-- First projection of `SExpr.varsSize`. -/
@[simp, grind =]
theorem varsSize_fst (e : SExpr C V) : e.varsSize.1 = e.vars :=
  rfl

/-- Second projection of `SExpr.varsSize`. -/
@[simp, grind =]
theorem varsSize_snd (e : SExpr C V) : e.varsSize.2 = e.size :=
  rfl

/-- Lexicographic variable-set and size relation `≺_lex(vars, size)` on symbolic expressions. -/
def ltLexVarsSize (e₁ e₂ : SExpr C V) : Prop :=
  e₁.vars ⊂ e₂.vars ∨ (e₁.vars = e₂.vars ∧ e₁.size < e₂.size)

/-- Definitional unfolding of `SExpr.ltLexVarsSize`. -/
theorem ltLexVarsSize_def (e₁ e₂ : SExpr C V) :
    e₁.ltLexVarsSize e₂ = (e₁.vars ⊂ e₂.vars ∨ (e₁.vars = e₂.vars ∧ e₁.size < e₂.size)) :=
  rfl

/-- Characterization of `SExpr.ltLexVarsSize`. -/
@[simp, grind =]
theorem ltLexVarsSize_iff {e₁ e₂ : SExpr C V} :
    e₁.ltLexVarsSize e₂ ↔ e₁.vars ⊂ e₂.vars ∨ (e₁.vars = e₂.vars ∧ e₁.size < e₂.size) :=
  Iff.rfl

/-- Equivalence between `SExpr.ltLexVarsSize` and the relation induced by `SExpr.varsSize` on
`lexSubsetLt`. -/
theorem ltLexVarsSize_iff_inducedRel_varsSize {e₁ e₂ : SExpr C V} :
    e₁.ltLexVarsSize e₂ ↔ InducedRel SExpr.varsSize lexSubsetLt e₁ e₂ :=
  Iff.rfl

/-- Reflexive lexicographic characterization of `SExpr.ltLexVarsSize`, replacing variable-set
equality `e₁.vars = e₂.vars` in the second disjunct by weak inclusion `e₁.vars ⊆ e₂.vars`. -/
theorem ltLexVarsSize_iff_subset {e₁ e₂ : SExpr C V} :
    e₁.ltLexVarsSize e₂ ↔ e₁.vars ⊂ e₂.vars ∨ (e₁.vars ⊆ e₂.vars ∧ e₁.size < e₂.size) := by
  rw [ltLexVarsSize_iff]
  constructor
  · rintro (hss | ⟨heq, hsz⟩)
    · exact Or.inl hss
    · exact Or.inr ⟨heq.subset, hsz⟩
  · rintro (hss | ⟨hsub, hsz⟩)
    · exact Or.inl hss
    · rcases hsub.eq_or_ssubset with heq | hss
      · exact Or.inr ⟨heq, hsz⟩
      · exact Or.inl hss

/-- The lexicographic variable-set and size relation `SExpr.ltLexVarsSize` is well-founded on
symbolic expressions. -/
theorem wellFounded_ltLexVarsSize :
    WellFounded (SExpr.ltLexVarsSize : SExpr C V → SExpr C V → Prop) := by
  let wfFinSet : WellFounded (fun x y : {s : Set V // s.Finite} ↦ x.1 ⊂ y.1) :=
    wellFounded_ssubset_of_finite Subtype.val (fun x ↦ x.2)
  exact Subrelation.wf (r := InducedLex (fun e : SExpr C V ↦ (⟨e.vars, e.finite_vars⟩ :
      {s : Set V // s.Finite})) (fun x y ↦ x.1 ⊂ y.1) SExpr.size (· < ·))
    (fun {e₁ e₂} h ↦ by
      rcases h with hss | ⟨heq, hsz⟩
      · exact Or.inl hss
      · exact Or.inr ⟨Subtype.ext heq, hsz⟩)
    (wellFounded_inducedLex wfFinSet Nat.lt_wfRel.wf)

end LexVarsSize

end SExpr

end Papers.arxiv_2508_11136
