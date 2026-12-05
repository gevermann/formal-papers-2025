module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molly Lynch, Michael Weselcouch,
   "Generalized Hockey Stick Theorem", arXiv:2506.16463 (v1), https://arxiv.org/abs/2506.16463.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16463.Defs

import PaperLib.Combinatorics.Partition.PartMultiplicity

/-!
# Preliminaries: Sign-Reversing Involutions and Compositions

This module formalizes Sections 2.1 and 2.2 of Molly Lynch and Michael Weselcouch,
*Generalized Hockey Stick Theorem* (`arXiv:2506.16463`), under standard Lean axioms:

1. **Sign-reversing involutions**: characterization and fixed-point cancellation lemmas
   (`sum_eq_sum_fix_of_signReversing`, `sum_eq_card_fix_of_signReversing`) for
   `IsSignReversingInvolution`, together with a non-vacuity witness
   (`exists_isSignReversingInvolution`).
2. **Compositions**: API and sign-reversal lemmas for `compSign`, `compRight`, `compUp`, and
   `compDiagDown` (`compSign_compRight`, `compSign_compUp`, `compSign_compDiagDown`,
   `compSign_ops_of_two_le_head`, `compSign_ops_of_composition`), bounded-part compositions
   `boundedPartCompositions` ($c(k, r)$) and `boundedCompositions` ($\mathcal{C}(k, r)$),
   equivalences with `Composition` (`boundedPartCompositionsEquivComposition`,
   `boundedCompositionsEquivSigmaComposition`), and specializations at $r = 0$, $r = 1$, and
   $(k, r) = (5, 3)$.

## Source correspondence

Source file: `main.tex` (lines 185–233):

- `\label{SRI}` (Section 2.1): `isSignReversingInvolution_def`, `isSignReversingInvolution_iff`,
  `sum_eq_sum_fix_of_signReversing`, `sum_eq_card_fix_of_signReversing`,
  `exists_isSignReversingInvolution`.
- `\label{comps}` (Section 2.2) & `\label{signofalpha}`: `compSign_def`, `compSign_nil`,
  `compRight_*`, `compUp_*`, `compDiagDown_*`, `compSign_compRight`, `compSign_compUp`,
  `compSign_compDiagDown`, `compSign_ops_of_two_le_head`, `compSign_ops_of_composition`,
  `boundedPartCompositions_def`, `mem_boundedPartCompositions_iff`, `boundedCompositions_def`,
  `mem_boundedCompositions_iff`, `boundedPartCompositionsEquivComposition`,
  `boundedCompositionsEquivSigmaComposition`, `boundedCompositions_zero_right`,
  `boundedCompositions_one_right`, `boundedCompositions_five_three`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16463

open scoped BigOperators Finset

/-! ### Section 2.1: Sign-Reversing Involutions -/

/-- Definitional equality for `IsSignReversingInvolution`. -/
theorem isSignReversingInvolution_def {α : Type*} (S : Finset α) (wt : α → ℤ) (τ : α → α) :
    IsSignReversingInvolution S wt τ =
      ((∀ x ∈ S, τ x ∈ S) ∧ (∀ x ∈ S, τ (τ x) = x) ∧ (∀ x ∈ S, τ x ≠ x → wt (τ x) = -wt x)) :=
  rfl

/-- Characterization of `IsSignReversingInvolution`. -/
theorem isSignReversingInvolution_iff {α : Type*} (S : Finset α) (wt : α → ℤ) (τ : α → α) :
    IsSignReversingInvolution S wt τ ↔
      (∀ x ∈ S, τ x ∈ S) ∧ (∀ x ∈ S, τ (τ x) = x) ∧ (∀ x ∈ S, τ x ≠ x → wt (τ x) = -wt x) :=
  Iff.rfl

/-- Cancellation principle for sign-reversing involutions: summing `wt` over `S` reduces to
summing over `{x ∈ S | τ x = x}`. -/
theorem sum_eq_sum_fix_of_signReversing {α : Type*} [DecidableEq α]
    (S : Finset α) (wt : α → ℤ) (τ : α → α) (hτ : IsSignReversingInvolution S wt τ) :
    ∑ x ∈ S, wt x = ∑ x ∈ {x ∈ S | τ x = x}, wt x := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x ↦ τ x = x)]
  have hzero : ∑ x ∈ {x ∈ S | ¬ τ x = x}, wt x = 0 := by
    refine Finset.sum_eq_zero_of_fixedPointFree_signReversing {x ∈ S | ¬ τ x = x} wt τ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hτ.1 x hx.1, fun heq ↦ hx.2 ((heq.symm.trans (hτ.2.1 x hx.1)))⟩
    · exact fun x hx ↦ hτ.2.1 x (Finset.mem_filter.mp hx).1
    · exact fun x hx ↦ (Finset.mem_filter.mp hx).2
    · exact fun x hx ↦ hτ.2.2 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  rw [hzero, add_zero]

/-- Fixed-point counting corollary: if `τ` is a sign-reversing involution on `S` and every fixed
point has weight `1`, then `∑ x ∈ S, wt x` equals `#{x ∈ S | τ x = x}`. -/
theorem sum_eq_card_fix_of_signReversing {α : Type*} [DecidableEq α]
    (S : Finset α) (wt : α → ℤ) (τ : α → α)
    (hτ : IsSignReversingInvolution S wt τ) (hfix : ∀ x ∈ S, τ x = x → wt x = 1) :
    ∑ x ∈ S, wt x = (#{x ∈ S | τ x = x} : ℤ) :=
  Finset.sum_eq_card_fixedPoints_of_signReversing S wt τ hτ.1 hτ.2.1 hfix hτ.2.2

/-- Non-vacuity witness for `IsSignReversingInvolution` with both a non-fixed pair and a fixed
point of weight `1`. -/
theorem exists_isSignReversingInvolution :
    ∃ (S : Finset (Fin 3)) (wt : Fin 3 → ℤ) (τ : Fin 3 → Fin 3),
      IsSignReversingInvolution S wt τ ∧ (∃ x ∈ S, τ x ≠ x) ∧ (∃ y ∈ S, τ y = y ∧ wt y = 1) := by
  refine ⟨Finset.univ, ![1, -1, 1], ![1, 0, 2], ?_, ⟨0, Finset.mem_univ 0, by decide⟩,
    ⟨2, Finset.mem_univ 2, by decide⟩⟩
  refine ⟨fun x _ ↦ Finset.mem_univ _, fun x _ ↦ ?_, fun x _ hx ↦ ?_⟩
  · fin_cases x <;> rfl
  · fin_cases x <;> simp_all

/-! ### Section 2.2: Compositions -/

/-- Definitional unfolding of `compSign`. -/
theorem compSign_def (α : List ℕ) : compSign α = (-1 : ℤ) ^ (α.sum - α.length) := rfl

/-- The empty composition has sign `1`. -/
@[simp] theorem compSign_nil : compSign [] = 1 := by rw [compSign_def]; simp

/-- Definitional unfolding of `compRight`. -/
theorem compRight_def (α : List ℕ) :
    compRight α = match α with | [] => [] | a :: as => (a + 1) :: as := by cases α <;> rfl

/-- Applying `compRight` to `[]` returns `[]`. -/
@[simp] theorem compRight_nil : compRight [] = [] := rfl

/-- Applying `compRight` to `a :: as` increments `a` by `1`. -/
@[simp] theorem compRight_cons (a : ℕ) (as : List ℕ) : compRight (a :: as) = (a + 1) :: as := rfl

/-- `compRight α` is empty if and only if `α` is empty. -/
@[simp] theorem compRight_eq_nil_iff {α : List ℕ} : compRight α = [] ↔ α = [] := by
  cases α <;> simp

/-- `compRight` preserves the number of parts. -/
@[simp] theorem compRight_length (α : List ℕ) : (compRight α).length = α.length := by
  cases α <;> simp

/-- For a nonempty list `α`, `compRight α` increases the sum of parts by `1`. -/
@[simp] theorem compRight_sum_of_ne_nil {α : List ℕ} (hα : α ≠ []) :
    (compRight α).sum = α.sum + 1 := by
  cases α with
  | nil => exact absurd rfl hα
  | cons a as => simp; omega

/-- For a nonempty list `α`, `compRight α` increases the first part by `1`. -/
theorem compRight_headD_of_ne_nil {α : List ℕ} (hα : α ≠ []) (d : ℕ) :
    (compRight α).headD d = α.headD d + 1 := by
  cases α with
  | nil => exact absurd rfl hα
  | cons a as => simp

/-- `compRight` preserves positivity of all parts. -/
theorem forall_one_le_compRight {α : List ℕ} (hpos : ∀ x ∈ α, 1 ≤ x) :
    ∀ x ∈ compRight α, 1 ≤ x := by
  cases α with
  | nil => simp
  | cons a as =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact hpos x (List.mem_cons_of_mem a hx)

/-- Definitional unfolding of `compUp`. -/
theorem compUp_def (α : List ℕ) : compUp α = 2 :: α := rfl

/-- `compUp []` is the singleton `[2]`. -/
@[simp] theorem compUp_nil : compUp [] = [2] := rfl

/-- `compUp α` is always nonempty. -/
@[simp] theorem compUp_ne_nil (α : List ℕ) : compUp α ≠ [] := List.cons_ne_nil 2 α

/-- `compUp` increases the length by `1`. -/
@[simp] theorem compUp_length (α : List ℕ) : (compUp α).length = α.length + 1 := rfl

/-- `compUp` increases the sum of parts by `2`. -/
@[simp] theorem compUp_sum (α : List ℕ) : (compUp α).sum = α.sum + 2 := by
  rw [compUp_def]; simp [add_comm]

/-- The first part of `compUp α` is always `2`. -/
theorem compUp_headD (α : List ℕ) (d : ℕ) : (compUp α).headD d = 2 := rfl

/-- `compUp` preserves positivity of all parts. -/
@[simp] theorem forall_one_le_compUp (α : List ℕ) :
    (∀ x ∈ compUp α, 1 ≤ x) ↔ ∀ x ∈ α, 1 ≤ x := by rw [compUp_def]; simp

/-- Definitional unfolding of `compDiagDown`. -/
theorem compDiagDown_def (α : List ℕ) :
    compDiagDown α =
      match α with | [] => [] | a :: as => if 2 < a then (a - 1) :: as else as := by
  cases α <;> rfl

/-- Applying `compDiagDown` to `[]` returns `[]`. -/
@[simp] theorem compDiagDown_nil : compDiagDown [] = [] := rfl

/-- Unfolding `compDiagDown` on `a :: as`. -/
theorem compDiagDown_cons (a : ℕ) (as : List ℕ) :
    compDiagDown (a :: as) = if 2 < a then (a - 1) :: as else as := rfl

/-- When the first part exceeds `2`, `compDiagDown` preserves the length. -/
theorem compDiagDown_length_of_two_lt_head {α : List ℕ} (h : 2 < α.headD 0) :
    (compDiagDown α).length = α.length := by
  cases α with
  | nil => simp at h
  | cons a as => simp only [List.headD_cons] at h; rw [compDiagDown_cons]; simp [h]

/-- When `α ≠ []` and its first part is at most `2`, `compDiagDown` decreases length by `1`. -/
theorem compDiagDown_length_of_head_le_two {α : List ℕ} (hα : α ≠ [])
    (h : α.headD 0 ≤ 2) : (compDiagDown α).length = α.length - 1 := by
  cases α with
  | nil => exact absurd rfl hα
  | cons a as =>
    simp only [List.headD_cons] at h
    rw [compDiagDown_cons]; simp [show ¬ 2 < a by omega]

/-- When the first part exceeds `2`, `compDiagDown` decreases the sum by `1`. -/
theorem compDiagDown_sum_of_two_lt_head {α : List ℕ} (h : 2 < α.headD 0) :
    (compDiagDown α).sum = α.sum - 1 := by
  cases α with
  | nil => simp at h
  | cons a as => simp only [List.headD_cons] at h; rw [compDiagDown_cons]; simp [h]; omega

/-- When the first part equals `2`, `compDiagDown` decreases the sum by `2`. -/
theorem compDiagDown_sum_of_head_eq_two {α : List ℕ} (h : α.headD 0 = 2) :
    (compDiagDown α).sum = α.sum - 2 := by
  cases α with
  | nil => simp at h
  | cons a as => simp only [List.headD_cons] at h; subst h; rw [compDiagDown_cons]; simp

/-- When the first part exceeds `2`, `compDiagDown` decreases the first part by `1`. -/
theorem compDiagDown_headD_of_two_lt_head {α : List ℕ} (h : 2 < α.headD 0) (d : ℕ) :
    (compDiagDown α).headD d = α.headD d - 1 := by
  cases α with
  | nil => simp at h
  | cons a as => simp only [List.headD_cons] at h ⊢; rw [compDiagDown_cons]; simp [h]

/-- When `α ≠ []` and its first part is at most `2`, the head of `compDiagDown α` is
the head of `α.tail`. -/
theorem compDiagDown_headD_of_head_le_two {α : List ℕ} (hα : α ≠ []) (h : α.headD 0 ≤ 2)
    (d : ℕ) : (compDiagDown α).headD d = α.tail.headD d := by
  cases α with
  | nil => exact absurd rfl hα
  | cons a as =>
    simp only [List.headD_cons] at h
    rw [compDiagDown_cons]; simp [show ¬ 2 < a by omega]

/-- `compDiagDown` preserves positivity of all parts. -/
theorem forall_one_le_compDiagDown {α : List ℕ} (hpos : ∀ x ∈ α, 1 ≤ x) :
    ∀ x ∈ compDiagDown α, 1 ≤ x := by
  cases α with
  | nil => simp
  | cons a as =>
    rw [compDiagDown_cons]
    split_ifs with h
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hpos x (List.mem_cons_of_mem a hx)
    · exact fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)

/-- `compDiagDown` is a left inverse to `compUp`. -/
@[simp] theorem compDiagDown_compUp (α : List ℕ) : compDiagDown (compUp α) = α := by
  rw [compUp_def, compDiagDown_cons]; simp

/-- When `2 ≤ α.headD 0`, `compDiagDown (compRight α) = α`. -/
theorem compDiagDown_compRight {α : List ℕ} (h : 2 ≤ α.headD 0) :
    compDiagDown (compRight α) = α := by
  cases α with
  | nil => simp at h
  | cons a as =>
    simp only [List.headD_cons] at h
    rw [compRight_cons, compDiagDown_cons]
    simp [show 2 < a + 1 by omega]

/-- When `2 < α.headD 0`, `compRight (compDiagDown α) = α`. -/
theorem compRight_compDiagDown {α : List ℕ} (h : 2 < α.headD 0) :
    compRight (compDiagDown α) = α := by
  cases α with
  | nil => simp at h
  | cons a as =>
    simp only [List.headD_cons] at h
    rw [compDiagDown_cons, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), compRight_cons,
      show a - 1 + 1 = a by omega]

/-- When `α.headD 0 = 2`, `compUp (compDiagDown α) = α`. -/
theorem compUp_compDiagDown {α : List ℕ} (h : α.headD 0 = 2) : compUp (compDiagDown α) = α := by
  cases α with
  | nil => simp at h
  | cons a as =>
    simp only [List.headD_cons] at h
    subst h
    rw [compDiagDown_cons, ite_eq_right_iff.mpr (fun hn ↦ absurd hn (by decide)), compUp_def]

private lemma neg_one_pow_succ_eq_neg {k : ℕ} : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by
  rw [pow_succ, mul_neg_one]

/-- For a nonempty positive composition `α`, `compSign (compRight α) = -compSign α`. -/
theorem compSign_compRight {α : List ℕ} (hpos : ∀ x ∈ α, 1 ≤ x) (hα : α ≠ []) :
    compSign (compRight α) = -compSign α := by
  have hlen : α.length ≤ α.sum := Combinatorics.length_le_sum_of_forall_pos hpos
  have hlen1 : 1 ≤ α.length := List.length_pos_iff.mpr hα
  rw [compSign_def, compSign_def, compRight_sum_of_ne_nil hα, compRight_length,
    show α.sum + 1 - α.length = (α.sum - α.length) + 1 by omega, neg_one_pow_succ_eq_neg]

/-- For a positive composition `α`, `compSign (compUp α) = -compSign α`. -/
theorem compSign_compUp {α : List ℕ} (hpos : ∀ x ∈ α, 1 ≤ x) :
    compSign (compUp α) = -compSign α := by
  have hlen : α.length ≤ α.sum := Combinatorics.length_le_sum_of_forall_pos hpos
  rw [compSign_def, compSign_def, compUp_sum, compUp_length,
    show α.sum + 2 - (α.length + 1) = (α.sum - α.length) + 1 by omega,
    neg_one_pow_succ_eq_neg]

/-- For a positive composition `α` with `2 ≤ α.headD 0`,
`compSign (compDiagDown α) = -compSign α`. -/
theorem compSign_compDiagDown {α : List ℕ} (hpos : ∀ x ∈ α, 1 ≤ x) (hhead : 2 ≤ α.headD 0) :
    compSign (compDiagDown α) = -compSign α := by
  rcases α with _ | ⟨a, as⟩
  · simp at hhead
  · simp only [List.headD_cons] at hhead
    have has_len : as.length ≤ as.sum :=
      Combinatorics.length_le_sum_of_forall_pos fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
    rw [compSign_def, compSign_def, compDiagDown_cons]
    split_ifs with hlt
    · simp only [List.sum_cons, List.length_cons]
      have hsub : a + as.sum - (as.length + 1) = ((a - 1 + as.sum) - (as.length + 1)) + 1 := by
        omega
      rw [hsub, neg_one_pow_succ_eq_neg, neg_neg]
    · have ha : a = 2 := by omega
      subst ha
      simp only [List.sum_cons, List.length_cons]
      rw [show 2 + as.sum - (as.length + 1) = (as.sum - as.length) + 1 by omega,
        neg_one_pow_succ_eq_neg, neg_neg]

/-- All three composition operations `compRight`, `compUp`, and `compDiagDown` negate `compSign`
when all parts are positive and `2 ≤ α.headD 0`. -/
theorem compSign_ops_of_two_le_head {α : List ℕ} (hpos : ∀ x ∈ α, 1 ≤ x)
    (hhead : 2 ≤ α.headD 0) :
    compSign (compRight α) = -compSign α ∧ compSign (compUp α) = -compSign α ∧
      compSign (compDiagDown α) = -compSign α := by
  have hne : α ≠ [] := fun h ↦ by subst h; simp at hhead
  exact ⟨compSign_compRight hpos hne, compSign_compUp hpos, compSign_compDiagDown hpos hhead⟩

/-- All three composition operations `compRight`, `compUp`, and `compDiagDown` negate `compSign`
on a `Composition k` whose first part is at least `2`. -/
theorem compSign_ops_of_composition {k : ℕ} (c : Composition k)
    (hhead : 2 ≤ c.blocks.headD 0) :
    compSign (compRight c.blocks) = -compSign c.blocks ∧
      compSign (compUp c.blocks) = -compSign c.blocks ∧
      compSign (compDiagDown c.blocks) = -compSign c.blocks :=
  compSign_ops_of_two_le_head (fun _ ha ↦ c.one_le_blocks ha) hhead

/-- Definitional unfolding of `boundedPartCompositions`. -/
theorem boundedPartCompositions_def (k r : ℕ) :
    boundedPartCompositions k r =
      (Combinatorics.posCompositions k).filter fun α ↦ ∀ a ∈ α, 2 ≤ a ∧ a ≤ r + 1 := rfl

/-- Membership characterization for `boundedPartCompositions k r`. -/
@[simp, grind =]
theorem mem_boundedPartCompositions_iff {k r : ℕ} {α : List ℕ} :
    α ∈ boundedPartCompositions k r ↔ α.sum = k ∧ ∀ a ∈ α, 2 ≤ a ∧ a ≤ r + 1 := by
  rw [boundedPartCompositions_def]
  simp only [Finset.mem_filter, Combinatorics.mem_posCompositions_iff]
  exact ⟨fun ⟨⟨_, hsum⟩, hbd⟩ ↦ ⟨hsum, hbd⟩,
    fun ⟨hsum, hbd⟩ ↦ ⟨⟨fun a ha ↦ by have := hbd a ha; omega, hsum⟩, hbd⟩⟩

/-- Definitional unfolding of `boundedCompositions`. -/
theorem boundedCompositions_def (k r : ℕ) :
    boundedCompositions k r =
      (Finset.range (k + 1)).biUnion fun j ↦ boundedPartCompositions j r := rfl

/-- Membership characterization for `boundedCompositions k r`. -/
@[simp, grind =]
theorem mem_boundedCompositions_iff {k r : ℕ} {α : List ℕ} :
    α ∈ boundedCompositions k r ↔ α.sum ≤ k ∧ ∀ a ∈ α, 2 ≤ a ∧ a ≤ r + 1 := by
  rw [boundedCompositions_def]
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_boundedPartCompositions_iff]
  exact ⟨fun ⟨_, hj, hsum, hbd⟩ ↦ ⟨by omega, hbd⟩,
    fun ⟨hsum, hbd⟩ ↦ ⟨α.sum, by omega, rfl, hbd⟩⟩

/-- Canonical equivalence between compositions of `k` with parts in `[2, r + 1]` and
`boundedPartCompositions k r`. -/
def boundedPartCompositionsEquivComposition (k r : ℕ) :
    {c : Composition k // ∀ a ∈ c.blocks, 2 ≤ a ∧ a ≤ r + 1} ≃
      {α : List ℕ // α ∈ boundedPartCompositions k r} where
  toFun c :=
    ⟨(Combinatorics.compositionEquivPosCompositions k c.1).1,
      Finset.mem_filter.mpr ⟨(Combinatorics.compositionEquivPosCompositions k c.1).2, c.2⟩⟩
  invFun α :=
    ⟨(Combinatorics.compositionEquivPosCompositions k).symm ⟨α.1, (Finset.mem_filter.mp α.2).1⟩,
      (mem_boundedPartCompositions_iff.mp α.2).2⟩
  left_inv _ := Subtype.ext <| Composition.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Definitional unfolding of `boundedPartCompositionsEquivComposition`. -/
theorem boundedPartCompositionsEquivComposition_def (k r : ℕ)
    (c : {c : Composition k // ∀ a ∈ c.blocks, 2 ≤ a ∧ a ≤ r + 1}) :
    (boundedPartCompositionsEquivComposition k r c).1 = c.1.blocks := rfl

/-- Evaluating `boundedPartCompositionsEquivComposition` returns `c.1.blocks`. -/
@[simp] theorem boundedPartCompositionsEquivComposition_apply (k r : ℕ)
    (c : {c : Composition k // ∀ a ∈ c.blocks, 2 ≤ a ∧ a ≤ r + 1}) :
    ((boundedPartCompositionsEquivComposition k r c :
        {α : List ℕ // α ∈ boundedPartCompositions k r}) : List ℕ) = c.1.blocks := rfl

/-- Applying the inverse of `boundedPartCompositionsEquivComposition` preserves blocks. -/
@[simp] theorem boundedPartCompositionsEquivComposition_symm_apply_blocks (k r : ℕ)
    (α : {α : List ℕ // α ∈ boundedPartCompositions k r}) :
    ((boundedPartCompositionsEquivComposition k r).symm α).1.blocks = α.1 := rfl

/-- Canonical equivalence between bounded-part compositions of size at most `k` and
`boundedCompositions k r`. -/
def boundedCompositionsEquivSigmaComposition (k r : ℕ) :
    {c : Σ j : Fin (k + 1), Composition j // ∀ a ∈ c.2.blocks, 2 ≤ a ∧ a ≤ r + 1} ≃
      {α : List ℕ // α ∈ boundedCompositions k r} where
  toFun c :=
    ⟨c.1.2.blocks, mem_boundedCompositions_iff.mpr
      ⟨by rw [c.1.2.blocks_sum]; exact Nat.lt_succ_iff.mp c.1.1.isLt, c.2⟩⟩
  invFun α :=
    have hmem := mem_boundedCompositions_iff.mp α.2
    ⟨⟨⟨α.1.sum, Nat.lt_succ_of_le hmem.1⟩,
        ⟨α.1, fun ha ↦ by have := hmem.2 _ ha; omega, rfl⟩⟩,
      hmem.2⟩
  left_inv c := by
    rcases c with ⟨⟨j, comp⟩, hbd⟩
    refine Subtype.ext (Sigma.ext (Fin.ext comp.blocks_sum) ?_)
    have hcomp : ∀ (m : ℕ) (hm : m = j.1) (c₁ : Composition m) (c₂ : Composition j.1),
        c₁.blocks = c₂.blocks → HEq c₁ c₂ := by
      rintro m rfl c₁ c₂ h
      exact heq_of_eq (Composition.ext h)
    exact hcomp _ comp.blocks_sum _ _ rfl
  right_inv _ := Subtype.ext rfl

/-- Evaluating `boundedCompositionsEquivSigmaComposition` returns `c.1.2.blocks`. -/
@[simp] theorem boundedCompositionsEquivSigmaComposition_apply (k r : ℕ)
    (c : {c : Σ j : Fin (k + 1), Composition j // ∀ a ∈ c.2.blocks, 2 ≤ a ∧ a ≤ r + 1}) :
    ((boundedCompositionsEquivSigmaComposition k r c :
        {α : List ℕ // α ∈ boundedCompositions k r}) : List ℕ) = c.1.2.blocks := rfl

/-- Applying the inverse of `boundedCompositionsEquivSigmaComposition` preserves blocks. -/
@[simp] theorem boundedCompositionsEquivSigmaComposition_symm_apply_blocks (k r : ℕ)
    (α : {α : List ℕ // α ∈ boundedCompositions k r}) :
    ((boundedCompositionsEquivSigmaComposition k r).symm α).1.2.blocks = α.1 := rfl

/-- Repeating `2` is an injective function `ℕ → List ℕ`. -/
theorem replicate_two_injective : Function.Injective (fun i : ℕ ↦ List.replicate i 2) :=
  fun _ _ h ↦ by simpa using congrArg List.length h

/-- When `r = 0`, the only composition in `boundedCompositions k 0` is `[]`. -/
@[simp] theorem boundedCompositions_zero_right (k : ℕ) : boundedCompositions k 0 = {[]} := by
  ext α
  simp only [mem_boundedCompositions_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hbd⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  cases α with
  | nil => rfl
  | cons a _ => have := hbd a List.mem_cons_self; omega

/-- When `r = 1`, `boundedCompositions k 1` consists of `List.replicate i 2` for `0 ≤ i ≤ k / 2`. -/
theorem boundedCompositions_one_right (k : ℕ) :
    boundedCompositions k 1 = (Finset.range (k / 2 + 1)).image (fun i ↦ List.replicate i 2) := by
  ext α
  simp only [mem_boundedCompositions_iff, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hsum, hbd⟩
    have hrep : α = List.replicate α.length 2 :=
      List.eq_replicate_iff.mpr ⟨rfl, fun a ha ↦ by have := hbd a ha; omega⟩
    have hs : (List.replicate α.length 2).sum = 2 * α.length := by
      simp [List.sum_replicate, Nat.mul_comm]
    rw [← hrep] at hs
    exact ⟨α.length, by omega, hrep.symm⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨by simp only [List.sum_replicate, smul_eq_mul]; omega, fun a ha ↦ ?_⟩
    rw [List.mem_replicate] at ha
    omega

/-- Explicit enumeration of `boundedCompositions 5 3`. -/
theorem boundedCompositions_five_three :
    boundedCompositions 5 3 = {[], [2], [3], [4], [2, 2], [2, 3], [3, 2]} := by
  ext α
  simp only [mem_boundedCompositions_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hsum, hbd⟩
    rcases α with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
    · left; rfl
    · have ha := hbd a List.mem_cons_self
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      right
      rcases show a = 2 ∨ a = 3 ∨ a = 4 by omega with rfl | rfl | rfl <;> simp
    · have ha := hbd a List.mem_cons_self
      have hb := hbd b (List.mem_cons_of_mem a List.mem_cons_self)
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      right; right; right; right
      rcases show (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) by omega with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · have ha := hbd a List.mem_cons_self
      have hb := hbd b (List.mem_cons_of_mem a List.mem_cons_self)
      have hc := hbd c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
      simp only [List.sum_cons] at hsum
      omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

end Papers.arxiv_2506_16463
