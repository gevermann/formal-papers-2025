module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Armbruster, Lars Rohwedder,
   Stefan Weltge, Andreas Wiese, Ruilong Zhang, "Multiplicative assignment with upgrades",
   arXiv:2504.07663 (v1), https://arxiv.org/abs/2504.07663v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07663.OptimalPairs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Multiplicative Assignment with Upgrades: Alternating Redistribution and Iterative Convergence

Formalizes the simultaneous monotone ordering of `A Δ B` for clean pairs, the alternating
redistribution `(A', B')`, the truncated instances `Π_t` and step-wise matching cost difference
identity, discrete window-sum concavity, the redistribution cost inequality (together with its
strict straddle refinement under distinct customer demands), the case analysis producing either an
optimal integral extreme point or a closer clean optimal pair, and iterative convergence from any
optimal pair to an optimal integral extreme point of `P(k)` from Section 3 of Alexander Armbruster,
Lars Rohwedder, Stefan Weltge, Andreas Wiese, and Ruilong Zhang, *Multiplicative assignment with
upgrades* (`arXiv:2504.07663v1`).

## Main declarations

* `Papers.arxiv_2504_07663.exists_clean_symmDiff_equiv`: simultaneous non-decreasing ordering of
  `b` and `c` on `symmDiff A B` for any clean pair `(A, B)`.
* `Papers.arxiv_2504_07663.IsRedistribution`,
  `Papers.arxiv_2504_07663.redistributePair`,
  `Papers.arxiv_2504_07663.isRedistribution_redistributePair`: alternating redistribution of
  `symmDiff A B` into `(A', B')` and its intersection, symmetric-difference, and cardinality API.
* `Papers.arxiv_2504_07663.truncInstance`,
  `Papers.arxiv_2504_07663.windowSum`,
  `Papers.arxiv_2504_07663.truncInstance_cost_sub_eq_windowSum`,
  `Papers.arxiv_2504_07663.windowSum_add_le_of_balanced`,
  `Papers.arxiv_2504_07663.windowSum_add_lt_of_balanced`: truncated instances `Π_t`, exact
  step-difference formula across threshold-free intervals, and window-sum concavity.
* `Papers.arxiv_2504_07663.redistribution_cost_le`,
  `Papers.arxiv_2504_07663.redistribution_card_and_cost`,
  `Papers.arxiv_2504_07663.redistribution_cost_lt_of_straddle_diff_gt_one`: redistribution cost
  inequality, cardinality-and-cost redistribution lemma, and strict cost inequality when straddling
  supplier counts differ by more than `1`.
* `Papers.arxiv_2504_07663.redistribution_clean_optimal_or_integral`,
  `Papers.arxiv_2504_07663.one_iteration_clean_optimal`,
  `Papers.arxiv_2504_07663.exists_optimal_integral_of_isOptimalPair`: single-step progress and
  finite termination at an optimal integral vertex of `P(k)` starting from any optimal pair.

## Source correspondence

* `main.tex`, Section 3 (`\label{secIntegrality}`, lines 568–749):
  * Clean ordering and alternating redistribution (lines 571–590):
    `exists_clean_symmDiff_equiv`, `IsRedistribution`, `redistributePair`.
  * Redistribution lemma `\label{lem:ConvexityAfterRearrangment}` (lines 591–594, 654–749),
    `\eqref{eq:costs}`, `\eqref{eqsdgh83h4g74}`, `\eqref{eq438gh9g99h}`, `\eqref{eq483gj94gj}`:
    `truncInstance`, `truncInstance_cost_sub_eq_windowSum`, `windowSum_add_le_of_balanced`,
    `redistribution_cost_le`, `redistribution_card_and_cost`,
    `redistribution_cost_lt_of_straddle_diff_gt_one` (used also in `\label{Lemt}`, lines 799–811).
  * `\label{corRedistributionNiceOptimal}` (lines 596–632):
    `redistribution_clean_optimal_or_integral`.
  * `\label{lem:one-iteration}` and iterative termination (lines 640–646):
    `one_iteration_clean_optimal`, `exists_optimal_integral_of_isOptimalPair`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2504_07663

open Finset Function

/-! ### Simultaneous ordering and alternating redistribution -/

section RedistributionStruct

private lemma card_range_filter_mod_two (n : ℕ) :
    ((Finset.range n).filter (fun m ↦ m % 2 = 1)).card = n / 2 ∧
      ((Finset.range n).filter (fun m ↦ m % 2 = 0)).card = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    have hnot1 : n ∉ (Finset.range n).filter (fun m ↦ m % 2 = 1) := by simp
    have hnot0 : n ∉ (Finset.range n).filter (fun m ↦ m % 2 = 0) := by simp
    split_ifs <;>
      simp only [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot0,
        ih.1, ih.2] <;>
      omega

private lemma card_fin_filter_mod_two (n : ℕ) :
    (Finset.univ.filter (fun r : Fin n ↦ r.1 % 2 = 1)).card = n / 2 ∧
      (Finset.univ.filter (fun r : Fin n ↦ r.1 % 2 = 0)).card = (n + 1) / 2 := by
  have himg : ∀ k : ℕ,
      (Finset.univ.filter (fun r : Fin n ↦ r.1 % 2 = k)).image Fin.val =
        (Finset.range n).filter (fun m ↦ m % 2 = k) := by
    intro k
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨by rintro ⟨r, hmod, rfl⟩; exact ⟨r.2, hmod⟩,
      fun ⟨hlt, hmod⟩ ↦ ⟨⟨m, hlt⟩, hmod, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg 1,
    ← Finset.card_image_of_injective _ Fin.val_injective, himg 0]
  exact card_range_filter_mod_two n

private lemma fin_downward_closed_eq_filter {n : ℕ} (D : Finset (Fin n))
    (hdown : ∀ r₁ r₂ : Fin n, r₁ ≤ r₂ → r₂ ∈ D → r₁ ∈ D) :
    D = Finset.univ.filter (fun r : Fin n ↦ r.1 < D.card) := by
  let F : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ r.1 < D.card)
  have hD_le : D.card ≤ n := (Finset.card_le_univ D).trans_eq (Fintype.card_fin n)
  have hF_card : F.card = D.card := by
    have himg : F.image Fin.val = Finset.range D.card := by
      ext m
      simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr,
        fun hm ↦ ⟨⟨m, lt_of_lt_of_le hm hD_le⟩, hm, rfl⟩⟩
    rw [← Finset.card_image_of_injective F Fin.val_injective, himg, Finset.card_range]
  have hsub : D ⊆ F := by
    intro r hr
    by_contra hrF
    have hge : D.card ≤ r.1 := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hrF
      exact hrF
    have hins : insert r F ⊆ D := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hsF
      · exact hr
      · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hsF
        exact hdown s r (Fin.le_def.mpr (le_of_lt (lt_of_lt_of_le hsF hge))) hr
    have hle := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hrF, hF_card] at hle
    omega
  exact Finset.eq_of_subset_of_card_le hsub hF_card.le

private lemma symmDiff_subset_of_inter_subset_of_subset_union {α : Type*} [DecidableEq α]
    {A B X Y : Finset α} (hX1 : A ∩ B ⊆ X) (hX2 : X ⊆ A ∪ B)
    (hY1 : A ∩ B ⊆ Y) (hY2 : Y ⊆ A ∪ B) :
    symmDiff X Y ⊆ symmDiff A B := by
  intro x hx
  rw [Finset.mem_symmDiff] at hx ⊢
  rcases hx with ⟨hxX, hxY⟩ | ⟨hxY, hxX⟩
  · have hxAB : x ∉ A ∩ B := fun h ↦ hxY (hY1 h)
    rcases Finset.mem_union.mp (hX2 hxX) with hxA | hxB
    · exact Or.inl ⟨hxA, fun hxB ↦ hxAB (Finset.mem_inter.mpr ⟨hxA, hxB⟩)⟩
    · exact Or.inr ⟨hxB, fun hxA ↦ hxAB (Finset.mem_inter.mpr ⟨hxA, hxB⟩)⟩
  · have hxAB : x ∉ A ∩ B := fun h ↦ hxX (hX1 h)
    rcases Finset.mem_union.mp (hY2 hxY) with hxA | hxB
    · exact Or.inl ⟨hxA, fun hxB ↦ hxAB (Finset.mem_inter.mpr ⟨hxA, hxB⟩)⟩
    · exact Or.inr ⟨hxB, fun hxA ↦ hxAB (Finset.mem_inter.mpr ⟨hxA, hxB⟩)⟩

private lemma odd_even_parts_props {I : Type*} [DecidableEq I] {A B : Finset I}
    (e : Fin (symmDiff A B).card ≃ ↥(symmDiff A B)) :
    let O := (Finset.univ.filter (fun r : Fin (symmDiff A B).card ↦ r.1 % 2 = 1)).image
      (fun r ↦ (e r).1)
    let E := (Finset.univ.filter (fun r : Fin (symmDiff A B).card ↦ r.1 % 2 = 0)).image
      (fun r ↦ (e r).1)
    O ⊆ symmDiff A B ∧ E ⊆ symmDiff A B ∧ Disjoint O E ∧ O ∪ E = symmDiff A B ∧
      Disjoint (A ∩ B) O ∧ Disjoint (A ∩ B) E := by
  intro O E
  have hinj : Function.Injective (fun r : Fin (symmDiff A B).card ↦ (e r).1) :=
    Subtype.val_injective.comp e.injective
  have hO_sub : O ⊆ symmDiff A B := by
    rintro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact (e r).2
  have hE_sub : E ⊆ symmDiff A B := by
    rintro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact (e r).2
  have hdisjOE : Disjoint O E := by
    rw [Finset.disjoint_left]
    intro x hxO hxE
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hxO
    obtain ⟨r₂, hr₂, heq⟩ := Finset.mem_image.mp hxE
    have hr12 : r₁ = r₂ := hinj heq.symm
    subst hr12
    have h1 := (Finset.mem_filter.mp hr₁).2
    have h0 := (Finset.mem_filter.mp hr₂).2
    omega
  have hunion : O ∪ E = symmDiff A B := by
    refine Finset.Subset.antisymm (Finset.union_subset hO_sub hE_sub) fun x hx ↦ ?_
    let r := e.symm ⟨x, hx⟩
    have hr_val : (e r).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    rcases Nat.mod_two_eq_zero_or_one r.1 with h0 | h1
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, h0⟩, hr_val⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, h1⟩, hr_val⟩)
  have hdisj_inter : Disjoint (A ∩ B) (symmDiff A B) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx1
    rcases Finset.mem_symmDiff.mp hx2 with ⟨_, hnotB⟩ | ⟨_, hnotA⟩
    · exact hnotB hxB
    · exact hnotA hxA
  exact ⟨hO_sub, hE_sub, hdisjOE, hunion,
    Finset.disjoint_of_subset_right hO_sub hdisj_inter,
    Finset.disjoint_of_subset_right hE_sub hdisj_inter⟩

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

/-- For any clean pair `(A, B)`, the elements of `symmDiff A B` admit a bijection from
`Fin (symmDiff A B).card` along which both `inst.b` and `inst.c` are non-decreasing. -/
theorem exists_clean_symmDiff_equiv (inst : AssignmentInstance I J) {A B : Finset I}
    (hclean : IsCleanPair inst A B) :
    ∃ e : Fin (symmDiff A B).card ≃ ↥(symmDiff A B),
      Monotone (fun r ↦ inst.b (e r).1) ∧ Monotone (fun r ↦ inst.c (e r).1) := by
  classical
  rw [isCleanPair_iff] at hclean
  let e₀ : Fin (symmDiff A B).card ≃ ↥(symmDiff A B) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (symmDiff A B))).symm
  let key : Fin (symmDiff A B).card → ℝ ×ₗ ℝ :=
    fun r ↦ toLex (inst.b (e₀ r).1, inst.c (e₀ r).1)
  let σ := Tuple.sort key
  let e : Fin (symmDiff A B).card ≃ ↥(symmDiff A B) := σ.trans e₀
  have hmono : Monotone (fun r ↦ toLex (inst.b (e r).1, inst.c (e r).1)) :=
    Tuple.monotone_sort key
  refine ⟨e, fun r₁ r₂ hr ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩
  · rcases Prod.Lex.toLex_le_toLex.mp (hmono hr) with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  · rcases Prod.Lex.toLex_le_toLex.mp (hmono hr) with hlt | ⟨_, hcle⟩
    · by_contra hnot
      exact hclean ⟨(e r₁).1, (e r₁).2, (e r₂).1, (e r₂).2, hlt, not_le.mp hnot⟩
    · exact hcle

/-- A pair `(A', B')` is an alternating redistribution of `(A, B)` if there exists an ordering
`e : Fin (symmDiff A B).card ≃ ↥(symmDiff A B)` monotone in both `inst.b` and `inst.c` such that
`A'` unions `A ∩ B` with the odd-indexed `0`-based positions (`2s` in `1`-based indexing) and `B'`
unions `A ∩ B` with the even-indexed `0`-based positions (`2s - 1` in `1`-based indexing). -/
def IsRedistribution (inst : AssignmentInstance I J) (A B A' B' : Finset I) : Prop :=
  ∃ e : Fin (symmDiff A B).card ≃ ↥(symmDiff A B),
    Monotone (fun r ↦ inst.b (e r).1) ∧
    Monotone (fun r ↦ inst.c (e r).1) ∧
    A' = (A ∩ B) ∪
      (Finset.univ.filter (fun r : Fin (symmDiff A B).card ↦ r.1 % 2 = 1)).image
        (fun r ↦ (e r).1) ∧
    B' = (A ∩ B) ∪
      (Finset.univ.filter (fun r : Fin (symmDiff A B).card ↦ r.1 % 2 = 0)).image
        (fun r ↦ (e r).1)

@[simp]
lemma isRedistribution_iff (inst : AssignmentInstance I J) (A B A' B' : Finset I) :
    IsRedistribution inst A B A' B' ↔
      ∃ e : Fin (symmDiff A B).card ≃ ↥(symmDiff A B),
        Monotone (fun r ↦ inst.b (e r).1) ∧
        Monotone (fun r ↦ inst.c (e r).1) ∧
        A' = (A ∩ B) ∪
          (Finset.univ.filter (fun r : Fin (symmDiff A B).card ↦ r.1 % 2 = 1)).image
            (fun r ↦ (e r).1) ∧
        B' = (A ∩ B) ∪
          (Finset.univ.filter (fun r : Fin (symmDiff A B).card ↦ r.1 % 2 = 0)).image
            (fun r ↦ (e r).1) := by
  rfl

/-- Canonical alternating redistribution `(A', B')` associated with a clean pair `(A, B)`. -/
noncomputable def redistributePair (inst : AssignmentInstance I J) (A B : Finset I)
    (hclean : IsCleanPair inst A B) : Finset I × Finset I :=
  let e := Classical.choose (exists_clean_symmDiff_equiv inst hclean)
  ((A ∩ B) ∪
      (Finset.univ.filter (fun r : Fin (symmDiff A B).card ↦ r.1 % 2 = 1)).image
        (fun r ↦ (e r).1),
   (A ∩ B) ∪
      (Finset.univ.filter (fun r : Fin (symmDiff A B).card ↦ r.1 % 2 = 0)).image
        (fun r ↦ (e r).1))

/-- The canonical pair `redistributePair inst A B hclean` satisfies `IsRedistribution`. -/
theorem isRedistribution_redistributePair (inst : AssignmentInstance I J) {A B : Finset I}
    (hclean : IsCleanPair inst A B) :
    IsRedistribution inst A B (redistributePair inst A B hclean).1
      (redistributePair inst A B hclean).2 := by
  obtain ⟨hb, hc⟩ := Classical.choose_spec (exists_clean_symmDiff_equiv inst hclean)
  exact ⟨Classical.choose (exists_clean_symmDiff_equiv inst hclean), hb, hc, rfl, rfl⟩

/-- An alternating redistribution preserves the intersection `A ∩ B`. -/
lemma IsRedistribution.inter_eq {inst : AssignmentInstance I J} {A B A' B' : Finset I}
    (hred : IsRedistribution inst A B A' B') :
    A' ∩ B' = A ∩ B := by
  obtain ⟨e, _, _, rfl, rfl⟩ := hred
  obtain ⟨_, _, hdisjOE, _, _, _⟩ := odd_even_parts_props e
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩
  rcases h1 with h | hO
  · exact h
  · rcases h2 with h | hE
    · exact h
    · exact absurd hE (Finset.disjoint_left.mp hdisjOE hO)

/-- An alternating redistribution preserves the union `A ∪ B`. -/
lemma IsRedistribution.union_eq {inst : AssignmentInstance I J} {A B A' B' : Finset I}
    (hred : IsRedistribution inst A B A' B') :
    A' ∪ B' = A ∪ B := by
  obtain ⟨e, _, _, rfl, rfl⟩ := hred
  obtain ⟨_, _, _, hunion, _, _⟩ := odd_even_parts_props e
  have hcov : (A ∩ B) ∪ symmDiff A B = A ∪ B := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff]; tauto
  ext x
  have hu := Finset.ext_iff.mp hunion x
  have hc := Finset.ext_iff.mp hcov x
  simp only [Finset.mem_union] at hu hc ⊢
  tauto

/-- An alternating redistribution preserves `symmDiff A B`. -/
lemma IsRedistribution.symmDiff_eq {inst : AssignmentInstance I J} {A B A' B' : Finset I}
    (hred : IsRedistribution inst A B A' B') :
    symmDiff A' B' = symmDiff A B := by
  have hinter := hred.inter_eq
  have hunion := hred.union_eq
  ext x
  have hi := Finset.ext_iff.mp hinter x
  have hu := Finset.ext_iff.mp hunion x
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_symmDiff] at hi hu ⊢
  tauto

/-- For any redistribution `(A', B')` of `(A, B)`, `symmDiff A A' ⊆ symmDiff A B`. -/
lemma IsRedistribution.symmDiff_left_left_subset {inst : AssignmentInstance I J}
    {A B A' B' : Finset I} (hred : IsRedistribution inst A B A' B') :
    symmDiff A A' ⊆ symmDiff A B := by
  refine symmDiff_subset_of_inter_subset_of_subset_union Finset.inter_subset_left
    Finset.subset_union_left ?_ ?_
  · rw [← hred.inter_eq]; exact Finset.inter_subset_left
  · rw [← hred.union_eq]; exact Finset.subset_union_left

/-- For any redistribution `(A', B')` of `(A, B)`, `symmDiff A B' ⊆ symmDiff A B`. -/
lemma IsRedistribution.symmDiff_left_right_subset {inst : AssignmentInstance I J}
    {A B A' B' : Finset I} (hred : IsRedistribution inst A B A' B') :
    symmDiff A B' ⊆ symmDiff A B := by
  refine symmDiff_subset_of_inter_subset_of_subset_union Finset.inter_subset_left
    Finset.subset_union_left ?_ ?_
  · rw [← hred.inter_eq]; exact Finset.inter_subset_right
  · rw [← hred.union_eq]; exact Finset.subset_union_right

/-- For any redistribution `(A', B')` of `(A, B)`, `symmDiff A' B ⊆ symmDiff A B`. -/
lemma IsRedistribution.symmDiff_right_left_subset {inst : AssignmentInstance I J}
    {A B A' B' : Finset I} (hred : IsRedistribution inst A B A' B') :
    symmDiff A' B ⊆ symmDiff A B := by
  refine symmDiff_subset_of_inter_subset_of_subset_union ?_ ?_ Finset.inter_subset_right
    Finset.subset_union_right
  · rw [← hred.inter_eq]; exact Finset.inter_subset_left
  · rw [← hred.union_eq]; exact Finset.subset_union_left

/-- For any redistribution `(A', B')` of `(A, B)`, `symmDiff B' B ⊆ symmDiff A B`. -/
lemma IsRedistribution.symmDiff_right_right_subset {inst : AssignmentInstance I J}
    {A B A' B' : Finset I} (hred : IsRedistribution inst A B A' B') :
    symmDiff B' B ⊆ symmDiff A B := by
  refine symmDiff_subset_of_inter_subset_of_subset_union ?_ ?_ Finset.inter_subset_right
    Finset.subset_union_right
  · rw [← hred.inter_eq]; exact Finset.inter_subset_right
  · rw [← hred.union_eq]; exact Finset.subset_union_right

/-- Cardinality of `A'` in an alternating redistribution `(A', B')` of `(A, B)`. -/
lemma IsRedistribution.card_left {inst : AssignmentInstance I J} {A B A' B' : Finset I}
    (hred : IsRedistribution inst A B A' B') :
    A'.card = (A ∩ B).card + (symmDiff A B).card / 2 := by
  obtain ⟨e, _, _, rfl, _⟩ := hred
  obtain ⟨_, _, _, _, hdisjO, _⟩ := odd_even_parts_props e
  have hinj : Function.Injective (fun r : Fin (symmDiff A B).card ↦ (e r).1) :=
    Subtype.val_injective.comp e.injective
  rw [Finset.card_union_of_disjoint hdisjO, Finset.card_image_of_injective _ hinj,
    (card_fin_filter_mod_two (symmDiff A B).card).1]

/-- Cardinality of `B'` in an alternating redistribution `(A', B')` of `(A, B)`. -/
lemma IsRedistribution.card_right {inst : AssignmentInstance I J} {A B A' B' : Finset I}
    (hred : IsRedistribution inst A B A' B') :
    B'.card = (A ∩ B).card + ((symmDiff A B).card + 1) / 2 := by
  obtain ⟨e, _, _, _, rfl⟩ := hred
  obtain ⟨_, _, _, _, _, hdisjE⟩ := odd_even_parts_props e
  have hinj : Function.Injective (fun r : Fin (symmDiff A B).card ↦ (e r).1) :=
    Subtype.val_injective.comp e.injective
  rw [Finset.card_union_of_disjoint hdisjE, Finset.card_image_of_injective _ hinj,
    (card_fin_filter_mod_two (symmDiff A B).card).2]

/-- Total cardinality `|A'| + |B'| = |A| + |B|` under alternating redistribution. -/
lemma IsRedistribution.card_add_card {inst : AssignmentInstance I J} {A B A' B' : Finset I}
    (hred : IsRedistribution inst A B A' B') :
    A'.card + B'.card = A.card + B.card := by
  rw [← Finset.card_union_add_card_inter A' B', ← Finset.card_union_add_card_inter A B,
    hred.union_eq, hred.inter_eq]

/-- In any alternating redistribution `(A', B')`, `|A'| ≤ |B'|`. -/
lemma IsRedistribution.card_le_card {inst : AssignmentInstance I J} {A B A' B' : Finset I}
    (hred : IsRedistribution inst A B A' B') :
    A'.card ≤ B'.card := by
  rw [hred.card_left, hred.card_right]; omega

/-- In any alternating redistribution `(A', B')`, `|B'| ≤ |A'| + 1`. -/
lemma IsRedistribution.card_le_card_add_one {inst : AssignmentInstance I J} {A B A' B' : Finset I}
    (hred : IsRedistribution inst A B A' B') :
    B'.card ≤ A'.card + 1 := by
  rw [hred.card_left, hred.card_right]; omega

/-- Whenever `|A| + 2 ≤ |B|`, alternating redistribution strictly shrinks the cardinality gap from
both sides: `|A| < |A'| ≤ |B'| < |B|`. -/
lemma IsRedistribution.strict_card_bounds {inst : AssignmentInstance I J} {A B A' B' : Finset I}
    (hred : IsRedistribution inst A B A' B') (hgap : A.card + 2 ≤ B.card) :
    A.card < A'.card ∧ A'.card ≤ B'.card ∧ B'.card < B.card := by
  have hsum := hred.card_add_card
  have hle := hred.card_le_card
  have hle1 := hred.card_le_card_add_one
  omega

/-- Every alternating redistribution `(A', B')` of `(A, B)` witnesses that `(A, B)` is clean. -/
lemma IsRedistribution.isCleanPair {inst : AssignmentInstance I J} {A B A' B' : Finset I}
    (hred : IsRedistribution inst A B A' B') :
    IsCleanPair inst A B := by
  obtain ⟨e, hb_mono, hc_mono, _, _⟩ := hred
  rw [isCleanPair_iff]
  rintro ⟨i, hi, i', hi', hb_lt, hc_lt⟩
  let r := e.symm ⟨i, hi⟩
  let r' := e.symm ⟨i', hi'⟩
  have hr_eq : (e r).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  have hr'_eq : (e r').1 = i' := congrArg Subtype.val (e.apply_symm_apply ⟨i', hi'⟩)
  rcases le_total r r' with hrr' | hr'r
  · have h := hc_mono hrr'
    dsimp only at h
    rw [hr_eq, hr'_eq] at h
    linarith
  · have h := hb_mono hr'r
    dsimp only at h
    rw [hr_eq, hr'_eq] at h
    linarith

end RedistributionStruct

/-! ### Truncated instances, step-difference formula, and window-sum concavity -/

section TruncatedInstances

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Truncated instance `Π_t` (`0 ≤ t`) in which supplier `i`'s upgraded unit cost cannot drop
below `t`: `b'_i = max (b_i) (min t c_i)` while `c`, `d`, and `k` remain unchanged. -/
def truncInstance (inst : AssignmentInstance I J) (t : ℝ) (ht : 0 ≤ t) :
    AssignmentInstance I J where
  b := fun i ↦ max (inst.b i) (min t (inst.c i))
  c := inst.c
  d := inst.d
  k := inst.k
  b_nonneg := fun i ↦ le_max_of_le_right (le_min ht (inst.c_nonneg i))
  b_le_c := fun i ↦ max_le (inst.b_le_c i) (min_le_right t (inst.c i))
  d_nonneg := inst.d_nonneg
  k_le_card := inst.k_le_card

@[simp]
lemma truncInstance_b (inst : AssignmentInstance I J) (t : ℝ) (ht : 0 ≤ t) (i : I) :
    (truncInstance inst t ht).b i = max (inst.b i) (min t (inst.c i)) := by
  rfl

@[simp]
lemma truncInstance_c (inst : AssignmentInstance I J) (t : ℝ) (ht : 0 ≤ t) :
    (truncInstance inst t ht).c = inst.c := by
  rfl

@[simp]
lemma truncInstance_d (inst : AssignmentInstance I J) (t : ℝ) (ht : 0 ≤ t) :
    (truncInstance inst t ht).d = inst.d := by
  rfl

@[simp]
lemma truncInstance_k (inst : AssignmentInstance I J) (t : ℝ) (ht : 0 ≤ t) :
    (truncInstance inst t ht).k = inst.k := by
  rfl

/-- Whenever `t ≤ inst.b i` for all suppliers `i`, `truncInstance inst t ht` coincides with
`inst`. -/
lemma truncInstance_eq_self_of_le_b (inst : AssignmentInstance I J) {t : ℝ} (ht : 0 ≤ t)
    (hle : ∀ i : I, t ≤ inst.b i) :
    truncInstance inst t ht = inst := by
  ext i
  · simp only [truncInstance_b]
    exact max_eq_left ((min_le_left t (inst.c i)).trans (hle i))
  · rfl
  · rfl
  · rfl

@[simp]
lemma truncInstance_zero (inst : AssignmentInstance I J) :
    truncInstance inst 0 le_rfl = inst := by
  exact truncInstance_eq_self_of_le_b inst le_rfl inst.b_nonneg

variable [DecidableEq I]

lemma truncInstance_cost_zero (inst : AssignmentInstance I J) (S : Finset I) :
    (truncInstance inst 0 le_rfl).cost S = inst.cost S := by
  rw [truncInstance_zero]

/-- Whenever `T` upper-bounds every regular cost `inst.c i`, upgrading in `truncInstance inst T hT`
leaves all effective costs equal to `inst.c`, so the optimal cost for any `S` equals
`inst.cost ∅`. -/
lemma truncInstance_cost_eq_cost_empty (inst : AssignmentInstance I J) {T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ i : I, inst.c i ≤ T) (S : Finset I) :
    (truncInstance inst T hT).cost S = inst.cost ∅ := by
  have heff : ∀ i : I, (truncInstance inst T hT).effCost S i = inst.effCost ∅ i := by
    intro i
    by_cases hi : i ∈ S
    · simp only [AssignmentInstance.effCost_of_mem _ hi, truncInstance_b, min_eq_right (hc i),
        max_eq_right (inst.b_le_c i), Finset.notMem_empty, not_false_eq_true,
        AssignmentInstance.effCost_of_notMem]
    · simp [hi]
  have hobj : (truncInstance inst T hT).matchingObj S = inst.matchingObj ∅ := by
    ext M
    simp only [AssignmentInstance.matchingObj_def, truncInstance_d, heff]
  rw [AssignmentInstance.cost_def, AssignmentInstance.cost_def, hobj]

/-- Sum of `f` over the contiguous index window `{r : Fin m | r₀ ≤ r.1 ∧ r.1 < r₀ + len}`. -/
def windowSum {m : ℕ} (f : Fin m → ℝ) (r₀ len : ℕ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r₀ ≤ r.1 ∧ r.1 < r₀ + len), f r

lemma windowSum_def {m : ℕ} (f : Fin m → ℝ) (r₀ len : ℕ) :
    windowSum f r₀ len =
      ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r₀ ≤ r.1 ∧ r.1 < r₀ + len), f r := by
  rfl

private lemma windowSum_succ {m : ℕ} (f : Fin m → ℝ) (r₀ k : ℕ) (hk : r₀ + (k + 1) ≤ m) :
    windowSum f r₀ (k + 1) = windowSum f r₀ k + f ⟨r₀ + k, by omega⟩ := by
  let rk : Fin m := ⟨r₀ + k, by omega⟩
  have hset : Finset.univ.filter (fun r : Fin m ↦ r₀ ≤ r.1 ∧ r.1 < r₀ + (k + 1)) =
      insert rk (Finset.univ.filter (fun r : Fin m ↦ r₀ ≤ r.1 ∧ r.1 < r₀ + k)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, rk]
    omega
  have hnot : rk ∉ Finset.univ.filter (fun r : Fin m ↦ r₀ ≤ r.1 ∧ r.1 < r₀ + k) := by simp [rk]
  rw [windowSum_def, windowSum_def, hset, Finset.sum_insert hnot, add_comm]

private lemma windowSum_step_le {m : ℕ} {f : Fin m → ℝ} (hf : Antitone f) {r₀ p q : ℕ}
    (hpq : p + 2 ≤ q) (hq : r₀ + q ≤ m) :
    windowSum f r₀ p + windowSum f r₀ q ≤ windowSum f r₀ (p + 1) + windowSum f r₀ (q - 1) := by
  have hp1 : r₀ + (p + 1) ≤ m := by omega
  have hq1 : r₀ + ((q - 1) + 1) ≤ m := by omega
  have hq_eq : q = (q - 1) + 1 := by omega
  have h1 := windowSum_succ f r₀ p hp1
  have h2 := windowSum_succ f r₀ (q - 1) hq1
  rw [← hq_eq] at h2
  have hfle : f ⟨r₀ + (q - 1), by omega⟩ ≤ f ⟨r₀ + p, by omega⟩ :=
    hf (Fin.le_def.mpr (by simp; omega))
  linarith

private lemma windowSum_step_lt {m : ℕ} {f : Fin m → ℝ} (hf : StrictAnti f) {r₀ p q : ℕ}
    (hpq : p + 2 ≤ q) (hq : r₀ + q ≤ m) :
    windowSum f r₀ p + windowSum f r₀ q < windowSum f r₀ (p + 1) + windowSum f r₀ (q - 1) := by
  have hp1 : r₀ + (p + 1) ≤ m := by omega
  have hq1 : r₀ + ((q - 1) + 1) ≤ m := by omega
  have hq_eq : q = (q - 1) + 1 := by omega
  have h1 := windowSum_succ f r₀ p hp1
  have h2 := windowSum_succ f r₀ (q - 1) hq1
  rw [← hq_eq] at h2
  have hflt : f ⟨r₀ + (q - 1), by omega⟩ < f ⟨r₀ + p, by omega⟩ :=
    hf (Fin.lt_def.mpr (by simp; omega))
  linarith

/-- Discrete concavity of `windowSum` for an antitone sequence `f`: balancing `(a, b)` to `(a', b')`
with `a + b = a' + b'` and `|(a' : ℤ) - b'| ≤ 1` cannot decrease the sum of window sums. -/
theorem windowSum_add_le_of_balanced {m : ℕ} {f : Fin m → ℝ} (hf : Antitone f) {r₀ a b a' b' : ℕ}
    (ha : r₀ + a ≤ m) (hb : r₀ + b ≤ m) (hsum : a + b = a' + b')
    (hbal : |(a' : ℤ) - (b' : ℤ)| ≤ 1) :
    windowSum f r₀ a + windowSum f r₀ b ≤ windowSum f r₀ a' + windowSum f r₀ b' := by
  have haux : ∀ d : ℕ, ∀ x y : ℕ, (x - y) + (y - x) ≤ d →
      r₀ + x ≤ m → r₀ + y ≤ m → x + y = a' + b' →
      windowSum f r₀ x + windowSum f r₀ y ≤ windowSum f r₀ a' + windowSum f r₀ b' := by
    intro d
    induction d with
    | zero =>
      intro x y hd _ _ hxy
      have heq : x = a' ∧ y = b' := by rw [abs_le] at hbal; omega
      rw [heq.1, heq.2]
    | succ d ih =>
      intro x y hd hx hy hxy
      by_cases hclose : |(x : ℤ) - (y : ℤ)| ≤ 1
      · have heq : (x = a' ∧ y = b') ∨ (x = b' ∧ y = a') := by
          rw [abs_le] at hbal hclose; omega
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact le_rfl
        · rw [add_comm]
      · rw [not_le] at hclose
        rcases le_or_gt x y with hxy_le | hyx_gt
        · have hgap : x + 2 ≤ y := by
            have hnonpos : (x : ℤ) - y ≤ 0 := by omega
            rw [abs_of_nonpos hnonpos] at hclose; omega
          exact (windowSum_step_le hf hgap hy).trans
            (ih (x + 1) (y - 1) (by omega) (by omega) (by omega) (by omega))
        · have hgap : y + 2 ≤ x := by
            have hpos : (0 : ℤ) < (x : ℤ) - y := by omega
            rw [abs_of_pos hpos] at hclose; omega
          have hstep := windowSum_step_le hf hgap hx
          have hrec := ih (y + 1) (x - 1) (by omega) (by omega) (by omega) (by omega)
          linarith
  exact haux ((a - b) + (b - a)) a b le_rfl ha hb hsum

/-- Strict discrete concavity of `windowSum` for a strictly antitone sequence `f`: whenever
`1 < |(a : ℤ) - b|`, balancing `(a, b)` to `(a', b')` with `a + b = a' + b'` and
`|(a' : ℤ) - b'| ≤ 1` strictly increases the sum of window sums. -/
theorem windowSum_add_lt_of_balanced {m : ℕ} {f : Fin m → ℝ} (hf : StrictAnti f)
    {r₀ a b a' b' : ℕ} (ha : r₀ + a ≤ m) (hb : r₀ + b ≤ m) (hsum : a + b = a' + b')
    (hbal : |(a' : ℤ) - (b' : ℤ)| ≤ 1) (hunbal : 1 < |(a : ℤ) - (b : ℤ)|) :
    windowSum f r₀ a + windowSum f r₀ b < windowSum f r₀ a' + windowSum f r₀ b' := by
  rcases le_or_gt a b with hab | hba
  · have hgap : a + 2 ≤ b := by
      have hnonpos : (a : ℤ) - b ≤ 0 := by omega
      rw [abs_of_nonpos hnonpos] at hunbal; omega
    exact lt_of_lt_of_le (windowSum_step_lt hf hgap hb)
      (windowSum_add_le_of_balanced hf.antitone (r₀ := r₀) (a := a + 1) (b := b - 1)
        (a' := a') (b' := b') (by omega) (by omega) (by omega) hbal)
  · have hgap : b + 2 ≤ a := by
      have hpos : (0 : ℤ) < (a : ℤ) - b := by omega
      rw [abs_of_pos hpos] at hunbal; omega
    have hstep := windowSum_step_lt hf hgap ha
    have hrest := windowSum_add_le_of_balanced hf.antitone (r₀ := r₀) (a := b + 1) (b := a - 1)
      (a' := a') (b' := b') (by omega) (by omega) (by omega) hbal
    linarith

/-- Across any open interval `(t₁, t₂)` (`0 ≤ t₁ < t₂`) containing no value of `inst.b` or
`inst.c`, a single supplier permutation is simultaneously optimal for `truncInstance inst t₁` and
`truncInstance inst t₂`, yielding the exact step-difference formula in terms of `windowSum`. -/
theorem truncInstance_cost_sub_eq_windowSum (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ < t₂)
    (hgap : ∀ i : I, ¬ (t₁ < inst.b i ∧ inst.b i < t₂) ∧ ¬ (t₁ < inst.c i ∧ inst.c i < t₂))
    (τ : Fin (Fintype.card J) ≃ J) (hτ : Antitone (inst.d ∘ τ)) (S : Finset I) :
    (truncInstance inst t₁ ht₁).cost S - (truncInstance inst t₂ (ht₁.trans ht₁₂.le)).cost S =
      (t₁ - t₂) * windowSum (inst.d ∘ τ)
        (Finset.univ.filter (fun i : I ↦ inst.c i ≤ t₁)).card
        (S.filter (fun i : I ↦ inst.b i ≤ t₁ ∧ t₂ ≤ inst.c i)).card := by
  classical
  let ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂.le
  let I_le := Finset.univ.filter (fun i : I ↦ inst.c i ≤ t₁)
  let S_star := S.filter (fun i : I ↦ inst.b i ≤ t₁ ∧ t₂ ≤ inst.c i)
  let inst₁ := truncInstance inst t₁ ht₁
  let inst₂ := truncInstance inst t₂ ht₂
  let e₁ := inst₁.effCost S
  let e₂ := inst₂.effCost S
  have h_Ile : ∀ i ∈ I_le, e₁ i = inst.c i ∧ e₂ i = inst.c i ∧ inst.c i ≤ t₁ := by
    intro i hi
    have hci : inst.c i ≤ t₁ := (Finset.mem_filter.mp hi).2
    have hci2 : inst.c i ≤ t₂ := hci.trans ht₁₂.le
    refine ⟨?_, ?_, hci⟩
    · by_cases hiS : i ∈ S
      · simp [e₁, inst₁, hiS, min_eq_right hci, max_eq_right (inst.b_le_c i)]
      · simp [e₁, inst₁, hiS]
    · by_cases hiS : i ∈ S
      · simp [e₂, inst₂, hiS, min_eq_right hci2, max_eq_right (inst.b_le_c i)]
      · simp [e₂, inst₂, hiS]
  have h_Sstar : ∀ i ∈ S_star, e₁ i = t₁ ∧ e₂ i = t₂ := by
    intro i hi
    obtain ⟨hiS, hbi, hci⟩ := by simpa [S_star] using hi
    exact ⟨by simp [e₁, inst₁, hiS, min_eq_left (ht₁₂.le.trans hci), max_eq_right hbi],
      by simp [e₂, inst₂, hiS, min_eq_left hci, max_eq_right (hbi.trans ht₁₂.le)]⟩
  have h_other : ∀ i : I, i ∉ I_le → i ∉ S_star → e₁ i = e₂ i ∧ t₂ ≤ e₁ i := by
    intro i hi_le hi_star
    have hci_gt : t₁ < inst.c i := not_le.mp fun h ↦
      hi_le (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hci_ge : t₂ ≤ inst.c i := by
      by_contra hlt; exact (hgap i).2 ⟨hci_gt, not_le.mp hlt⟩
    by_cases hiS : i ∈ S
    · have hbi_gt : t₁ < inst.b i := by
        by_contra hle; exact hi_star (Finset.mem_filter.mpr ⟨hiS, not_lt.mp hle, hci_ge⟩)
      have hbi_ge : t₂ ≤ inst.b i := by
        by_contra hlt; exact (hgap i).1 ⟨hbi_gt, not_le.mp hlt⟩
      have hmin1 : min t₁ (inst.c i) ≤ inst.b i := (min_le_left _ _).trans (ht₁₂.le.trans hbi_ge)
      have hmin2 : min t₂ (inst.c i) ≤ inst.b i := (min_le_left _ _).trans hbi_ge
      exact ⟨by simp [e₁, e₂, inst₁, inst₂, hiS, max_eq_left hmin1, max_eq_left hmin2],
        by simpa [e₁, inst₁, hiS, max_eq_left hmin1] using hbi_ge⟩
    · exact ⟨by simp [e₁, e₂, inst₁, inst₂, hiS], by simpa [e₁, inst₁, hiS] using hci_ge⟩
  have he1_le_e2 : ∀ i : I, e₁ i ≤ e₂ i := by
    intro i
    by_cases hi : i ∈ I_le
    · obtain ⟨h1, h2, _⟩ := h_Ile i hi; linarith
    · by_cases hst : i ∈ S_star
      · obtain ⟨h1, h2⟩ := h_Sstar i hst; linarith
      · obtain ⟨h12, _⟩ := h_other i hi hst; linarith
  let e₀ : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let key : Fin (Fintype.card I) → ℝ ×ₗ ℝ := fun r ↦ toLex (e₁ (e₀.symm r), e₂ (e₀.symm r))
  let σ : Fin (Fintype.card I) ≃ I := (Tuple.sort key).trans e₀.symm
  have hkey_mono : Monotone (fun r ↦ toLex (e₁ (σ r), e₂ (σ r))) := Tuple.monotone_sort key
  have hσ₁ : Monotone (e₁ ∘ σ) := by
    intro r₁ r₂ hr
    rcases Prod.Lex.toLex_le_toLex.mp (hkey_mono hr) with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hσ₂ : Monotone (e₂ ∘ σ) := by
    intro r₁ r₂ hr
    change e₂ (σ r₁) ≤ e₂ (σ r₂)
    rcases Prod.Lex.toLex_le_toLex.mp (hkey_mono hr) with hlt | ⟨_, hle⟩
    · dsimp only at hlt
      have hy12 := he1_le_e2 (σ r₂)
      by_cases hx_le : σ r₁ ∈ I_le
      · obtain ⟨hx1, hx2, _⟩ := h_Ile (σ r₁) hx_le; linarith
      · by_cases hx_st : σ r₁ ∈ S_star
        · obtain ⟨hx1, hx2⟩ := h_Sstar (σ r₁) hx_st
          by_cases hy_le : σ r₂ ∈ I_le
          · obtain ⟨hy1, _, hyc⟩ := h_Ile (σ r₂) hy_le; linarith
          · by_cases hy_st : σ r₂ ∈ S_star
            · obtain ⟨hy1, _⟩ := h_Sstar (σ r₂) hy_st; linarith
            · obtain ⟨heq_y, hyge⟩ := h_other (σ r₂) hy_le hy_st; linarith
        · obtain ⟨hx12, _⟩ := h_other (σ r₁) hx_le hx_st; linarith
    · exact hle
  let eCard : Fin (Fintype.card I) ≃ Fin (Fintype.card J) := finCongr hcard
  let M : I ≃ J := σ.symm.trans (eCard.trans τ)
  have hcost1 : inst₁.cost S = inst₁.matchingObj S M :=
    (optMatching_of_sorted inst₁ hcard S σ τ hσ₁ hτ).symm
  have hcost2 : inst₂.cost S = inst₂.matchingObj S M :=
    (optMatching_of_sorted inst₂ hcard S σ τ hσ₂ hτ).symm
  have hIle_iff : ∀ r : Fin (Fintype.card I),
      σ r ∈ I_le ↔ toLex (e₁ (σ r), e₂ (σ r)) < toLex (t₁, t₂) := by
    intro r
    rw [Prod.Lex.toLex_lt_toLex]
    dsimp only
    refine ⟨fun hr ↦ ?_, fun hlt ↦ ?_⟩
    · obtain ⟨h1, h2, hc⟩ := h_Ile (σ r) hr
      rw [h1, h2]
      rcases lt_or_eq_of_le hc with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, by linarith⟩
    · by_contra hnot
      by_cases hst : σ r ∈ S_star
      · obtain ⟨h1, h2⟩ := h_Sstar (σ r) hst
        rcases hlt with h | ⟨_, h⟩ <;> linarith
      · obtain ⟨_, hge⟩ := h_other (σ r) hnot hst
        rcases hlt with h | ⟨h, _⟩ <;> linarith
  have hU_iff : ∀ r : Fin (Fintype.card I),
      σ r ∈ I_le ∪ S_star ↔ toLex (e₁ (σ r), e₂ (σ r)) ≤ toLex (t₁, t₂) := by
    intro r
    rw [Finset.mem_union]
    refine ⟨fun hr ↦ ?_, fun hle ↦ ?_⟩
    · rcases hr with hle | hst
      · exact ((hIle_iff r).mp hle).le
      · obtain ⟨h1, h2⟩ := h_Sstar (σ r) hst; rw [h1, h2]
    · rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ((hIle_iff r).mpr hlt)
      · by_contra hnot
        rw [not_or] at hnot
        obtain ⟨_, hge⟩ := h_other (σ r) hnot.1 hnot.2
        have h1 : e₁ (σ r) = t₁ := (Prod.ext_iff.mp (ofLex_inj.mpr heq)).1
        linarith
  let D_le := Finset.univ.filter (fun r : Fin (Fintype.card I) ↦ σ r ∈ I_le)
  let D_U := Finset.univ.filter (fun r : Fin (Fintype.card I) ↦ σ r ∈ I_le ∪ S_star)
  have hD_le_eq : D_le = Finset.univ.filter (fun r : Fin (Fintype.card I) ↦ r.1 < D_le.card) :=
    fin_downward_closed_eq_filter D_le fun r₁ r₂ hr hr₂ ↦ by
      simp only [D_le, Finset.mem_filter, Finset.mem_univ, true_and, hIle_iff] at hr₂ ⊢
      exact lt_of_le_of_lt (hkey_mono hr) hr₂
  have hD_U_eq : D_U = Finset.univ.filter (fun r : Fin (Fintype.card I) ↦ r.1 < D_U.card) :=
    fin_downward_closed_eq_filter D_U fun r₁ r₂ hr hr₂ ↦ by
      simp only [D_U, Finset.mem_filter, Finset.mem_univ, true_and, hU_iff] at hr₂ ⊢
      exact (hkey_mono hr).trans hr₂
  have hdisj_IS : Disjoint I_le S_star := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    linarith [(Finset.mem_filter.mp hi1).2, (Finset.mem_filter.mp hi2).2.2]
  have hD_le_card : D_le.card = I_le.card := by
    have himg : D_le.image σ = I_le := by
      ext i
      simp only [D_le, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hi ↦ ⟨σ.symm i, by simp [hi], by simp⟩⟩
    rw [← Finset.card_image_of_injective D_le σ.injective, himg]
  have hD_U_card : D_U.card = I_le.card + S_star.card := by
    have himg : D_U.image σ = I_le ∪ S_star := by
      ext i
      simp only [D_U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hi ↦ ⟨σ.symm i, by simp [hi], by simp⟩⟩
    rw [← Finset.card_image_of_injective D_U σ.injective, himg,
      Finset.card_union_of_disjoint hdisj_IS]
  have hSstar_iff : ∀ r : Fin (Fintype.card I),
      σ r ∈ S_star ↔ I_le.card ≤ r.1 ∧ r.1 < I_le.card + S_star.card := by
    intro r
    have hmem_iff : σ r ∈ S_star ↔ r ∈ D_U ∧ r ∉ D_le := by
      simp only [D_U, D_le, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      refine ⟨fun h ↦ ⟨Or.inr h, Finset.disjoint_right.mp hdisj_IS h⟩, ?_⟩
      rintro ⟨h1 | h2, hnot⟩
      · exact absurd h1 hnot
      · exact h2
    have hrU : r ∈ D_U ↔ r.1 < D_U.card := by
      conv_lhs => rw [hD_U_eq]
      simp
    have hrle : r ∈ D_le ↔ r.1 < D_le.card := by
      conv_lhs => rw [hD_le_eq]
      simp
    rw [hmem_iff, hrU, hrle, hD_U_card, hD_le_card, not_lt, and_comm]
  change inst₁.cost S - inst₂.cost S = (t₁ - t₂) * windowSum (inst.d ∘ τ) I_le.card S_star.card
  rw [hcost1, hcost2, AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def,
    ← Finset.sum_sub_distrib, ← Equiv.sum_comp σ]
  have hterm : ∀ r : Fin (Fintype.card I),
      e₁ (σ r) * inst₁.d (M (σ r)) - e₂ (σ r) * inst₂.d (M (σ r)) =
        if I_le.card ≤ r.1 ∧ r.1 < I_le.card + S_star.card then
          (t₁ - t₂) * inst.d (τ (eCard r))
        else 0 := by
    intro r
    have hM : M (σ r) = τ (eCard r) := by simp [M]
    simp only [inst₁, inst₂, truncInstance_d, hM]
    split_ifs with hr_win
    · obtain ⟨h1, h2⟩ := h_Sstar (σ r) ((hSstar_iff r).mpr hr_win)
      rw [h1, h2]
      ring
    · have hst : σ r ∉ S_star := fun h ↦ hr_win ((hSstar_iff r).mp h)
      have heq12 : e₁ (σ r) = e₂ (σ r) := by
        by_cases hle : σ r ∈ I_le
        · obtain ⟨h1, h2, _⟩ := h_Ile (σ r) hle; exact h1.trans h2.symm
        · exact (h_other (σ r) hle hst).1
      rw [heq12, sub_self]
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Equiv.sum_comp eCard.symm]
  simp only [Equiv.apply_symm_apply, windowSum_def, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hval : (eCard.symm r).1 = r.1 := rfl
  rw [hval]
  split_ifs <;> simp

end TruncatedInstances

/-! ### Proof of the redistribution lemma and strict straddle refinement -/

section RedistributionLemma

private lemma card_Ico_mod_two_diff_le_one (L R : ℕ) :
    |((((Finset.Ico L R).filter (fun m ↦ m % 2 = 1)).card : ℤ) -
      (((Finset.Ico L R).filter (fun m ↦ m % 2 = 0)).card : ℤ))| ≤ 1 := by
  by_cases hLR : L ≤ R
  · have hfs : ∀ k : ℕ,
        (Finset.Ico L R).filter (fun m ↦ m % 2 = k) =
          (Finset.range R).filter (fun m ↦ m % 2 = k) \
            (Finset.range L).filter (fun m ↦ m % 2 = k) := by
      intro k; ext m
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_range]
      omega
    have hsub : ∀ k : ℕ, (Finset.range L).filter (fun m ↦ m % 2 = k) ⊆
        (Finset.range R).filter (fun m ↦ m % 2 = k) :=
      fun k ↦ Finset.filter_subset_filter _ (Finset.range_mono hLR)
    rw [hfs 1, hfs 0, Finset.card_sdiff_of_subset (hsub 1), Finset.card_sdiff_of_subset (hsub 0),
      (card_range_filter_mod_two R).1, (card_range_filter_mod_two L).1,
      (card_range_filter_mod_two R).2, (card_range_filter_mod_two L).2, abs_le]
    omega
  · have hnotlt : ¬ L < R := by omega
    rw [Finset.Ico_eq_empty hnotlt]
    simp

variable {I J : Type*} [Fintype I] [Fintype J]

private noncomputable def breakpoints (inst : AssignmentInstance I J) : Finset ℝ := by
  classical
  exact insert (0 : ℝ) (Finset.univ.image inst.b ∪ Finset.univ.image inst.c)

private lemma exists_sorted_breakpoints (inst : AssignmentInstance I J) :
    ∃ (M : ℕ) (hM : 0 < M) (bp : Fin M → ℝ),
      StrictMono bp ∧
      (∀ r : Fin M, 0 ≤ bp r) ∧
      (∀ x : ℝ, (∃ r : Fin M, bp r = x) ↔ x ∈ breakpoints inst) ∧
      bp ⟨0, hM⟩ = 0 ∧
      (∀ i : I, inst.c i ≤ bp ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) := by
  classical
  let B := breakpoints inst
  have h0_mem : (0 : ℝ) ∈ B := by simp [B, breakpoints]
  have hM : 0 < B.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  let e₀ : Fin B.card ≃ ↥B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let σ := Tuple.sort (fun r : Fin B.card ↦ (e₀ r).1)
  let e : Fin B.card ≃ ↥B := σ.trans e₀
  let bp : Fin B.card → ℝ := fun r ↦ (e r).1
  have hmono : Monotone bp := Tuple.monotone_sort (fun r : Fin B.card ↦ (e₀ r).1)
  have hstrict : StrictMono bp :=
    hmono.strictMono_of_injective (Subtype.val_injective.comp e.injective)
  have hnn : ∀ r : Fin B.card, 0 ≤ bp r := by
    intro r
    have hmem : bp r ∈ B := (e r).2
    simp only [B, breakpoints, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hmem
    rcases hmem with h0 | ⟨i, hbi⟩ | ⟨i, hci⟩
    · exact h0.ge
    · exact hbi ▸ inst.b_nonneg i
    · exact hci ▸ inst.c_nonneg i
  have hrange : ∀ x : ℝ, (∃ r : Fin B.card, bp r = x) ↔ x ∈ B := fun x ↦
    ⟨by rintro ⟨r, rfl⟩; exact (e r).2,
      fun hx ↦ ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩
  have hbp0 : bp ⟨0, hM⟩ = 0 := by
    obtain ⟨r₀, hr₀⟩ := (hrange 0).mpr h0_mem
    have h0le : (⟨0, hM⟩ : Fin B.card) ≤ r₀ := Fin.le_def.mpr (Nat.zero_le _)
    exact le_antisymm ((hmono h0le).trans_eq hr₀) (hnn ⟨0, hM⟩)
  have hlast : ∀ i : I, inst.c i ≤ bp ⟨B.card - 1, Nat.sub_lt hM zero_lt_one⟩ := by
    intro i
    have hc_mem : inst.c i ∈ B := by
      simp only [B, breakpoints, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact Or.inr (Or.inr ⟨i, rfl⟩)
    obtain ⟨ri, hri⟩ := (hrange (inst.c i)).mpr hc_mem
    have hri_lt := ri.2
    exact hri ▸ hmono (Fin.le_def.mpr (by simp; omega))
  exact ⟨B.card, hM, bp, hstrict, hnn, hrange, hbp0, hlast⟩

variable [DecidableEq I]

private lemma straddle_card_props {inst : AssignmentInstance I J} {A B A' B' : Finset I}
    (hred : IsRedistribution inst A B A' B') (t₁ t₂ : ℝ) :
    let P : I → Prop := fun i ↦ inst.b i ≤ t₁ ∧ t₂ ≤ inst.c i
    let _ : DecidablePred P := Classical.decPred P
    (A.filter P).card + (B.filter P).card = (A'.filter P).card + (B'.filter P).card ∧
      |(((A'.filter P).card : ℤ) - ((B'.filter P).card : ℤ))| ≤ 1 := by
  classical
  intro P _
  have hfi : ∀ X Y : Finset I, X.filter P ∩ Y.filter P = (X ∩ Y).filter P := by
    intro X Y; ext x; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
  have hsum : (A.filter P).card + (B.filter P).card = (A'.filter P).card + (B'.filter P).card := by
    have h1 := Finset.card_union_add_card_inter (A.filter P) (B.filter P)
    have h2 := Finset.card_union_add_card_inter (A'.filter P) (B'.filter P)
    rw [← Finset.filter_union, hfi] at h1 h2
    rw [hred.union_eq, hred.inter_eq] at h2
    omega
  obtain ⟨e, hb_mono, hc_mono, rfl, rfl⟩ := hred
  obtain ⟨_, _, _, _, hdisjO, hdisjE⟩ := odd_even_parts_props e
  let ℓ := (symmDiff A B).card
  let O := (Finset.univ.filter (fun r : Fin ℓ ↦ r.1 % 2 = 1)).image (fun r ↦ (e r).1)
  let E := (Finset.univ.filter (fun r : Fin ℓ ↦ r.1 % 2 = 0)).image (fun r ↦ (e r).1)
  have hdisjO' : Disjoint ((A ∩ B).filter P) (O.filter P) :=
    hdisjO.mono (Finset.filter_subset P _) (Finset.filter_subset P _)
  have hdisjE' : Disjoint ((A ∩ B).filter P) (E.filter P) :=
    hdisjE.mono (Finset.filter_subset P _) (Finset.filter_subset P _)
  have hcA' : ((A ∩ B ∪ O).filter P).card = ((A ∩ B).filter P).card + (O.filter P).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint hdisjO']
  have hcB' : ((A ∩ B ∪ E).filter P).card = ((A ∩ B).filter P).card + (E.filter P).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint hdisjE']
  let D₁ := Finset.univ.filter (fun r : Fin ℓ ↦ inst.b (e r).1 ≤ t₁)
  let D₂ := Finset.univ.filter (fun r : Fin ℓ ↦ inst.c (e r).1 < t₂)
  have hD₁_eq : D₁ = Finset.univ.filter (fun r : Fin ℓ ↦ r.1 < D₁.card) :=
    fin_downward_closed_eq_filter D₁ fun r₁ r₂ hr hr₂ ↦ by
      simp only [D₁, Finset.mem_filter, Finset.mem_univ, true_and] at hr₂ ⊢
      exact (hb_mono hr).trans hr₂
  have hD₂_eq : D₂ = Finset.univ.filter (fun r : Fin ℓ ↦ r.1 < D₂.card) :=
    fin_downward_closed_eq_filter D₂ fun r₁ r₂ hr hr₂ ↦ by
      simp only [D₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr₂ ⊢
      exact lt_of_le_of_lt (hc_mono hr) hr₂
  have hP_iff : ∀ r : Fin ℓ, P (e r).1 ↔ D₂.card ≤ r.1 ∧ r.1 < D₁.card := by
    intro r
    have hmem : P (e r).1 ↔ r ∈ D₁ ∧ r ∉ D₂ := by
      simp only [P, D₁, D₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    have hr1 : r ∈ D₁ ↔ r.1 < D₁.card := by conv_lhs => rw [hD₁_eq]; simp
    have hr2 : r ∈ D₂ ↔ r.1 < D₂.card := by conv_lhs => rw [hD₂_eq]; simp
    rw [hmem, hr1, hr2, not_lt, and_comm]
  have hD₁_le : D₁.card ≤ ℓ := (Finset.card_le_univ D₁).trans_eq (Fintype.card_fin ℓ)
  have hinj : Function.Injective (fun r : Fin ℓ ↦ (e r).1) :=
    Subtype.val_injective.comp e.injective
  have hc_parity : ∀ k : ℕ,
      (((Finset.univ.filter (fun r : Fin ℓ ↦ r.1 % 2 = k)).image (fun r ↦ (e r).1)).filter P).card =
        ((Finset.Ico D₂.card D₁.card).filter (fun m ↦ m % 2 = k)).card := by
    intro k
    have himg1 :
        (((Finset.univ.filter (fun r : Fin ℓ ↦ r.1 % 2 = k)).image (fun r ↦ (e r).1)).filter P) =
          (Finset.univ.filter (fun r : Fin ℓ ↦ r.1 % 2 = k ∧ P (e r).1)).image
            (fun r ↦ (e r).1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨by rintro ⟨⟨r, hmod, rfl⟩, hPx⟩; exact ⟨r, ⟨hmod, hPx⟩, rfl⟩,
        by rintro ⟨r, ⟨hmod, hPr⟩, rfl⟩; exact ⟨⟨r, hmod, rfl⟩, hPr⟩⟩
    have himg2 :
        (Finset.univ.filter (fun r : Fin ℓ ↦ r.1 % 2 = k ∧ P (e r).1)).image Fin.val =
          (Finset.Ico D₂.card D₁.card).filter (fun m ↦ m % 2 = k) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
        hP_iff]
      exact ⟨by rintro ⟨r, ⟨hmod, hL, hR⟩, rfl⟩; exact ⟨⟨hL, hR⟩, hmod⟩,
        fun ⟨⟨hL, hR⟩, hmod⟩ ↦ ⟨⟨m, lt_of_lt_of_le hR hD₁_le⟩, ⟨hmod, hL, hR⟩, rfl⟩⟩
    rw [himg1, Finset.card_image_of_injective _ hinj,
      ← Finset.card_image_of_injective _ Fin.val_injective, himg2]
  refine ⟨hsum, ?_⟩
  rw [hcA', hcB', Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub, hc_parity 1, hc_parity 0]
  exact card_Ico_mod_two_diff_le_one D₂.card D₁.card

private noncomputable def bpCost (inst : AssignmentInstance I J) {M : ℕ}
    (bp : Fin M → ℝ) (hnn : ∀ r : Fin M, 0 ≤ bp r) (S : Finset I) (k : ℕ) : ℝ :=
  if hk : k < M then (truncInstance inst (bp ⟨k, hk⟩) (hnn ⟨k, hk⟩)).cost S else 0

private lemma telescope_bpCost (inst : AssignmentInstance I J) {M : ℕ} (hM : 0 < M)
    (bp : Fin M → ℝ) (hnn : ∀ r : Fin M, 0 ≤ bp r) (hbp0 : bp ⟨0, hM⟩ = 0)
    (hlast : ∀ i : I, inst.c i ≤ bp ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) (S : Finset I) :
    ∑ h ∈ Finset.range (M - 1), (bpCost inst bp hnn S h - bpCost inst bp hnn S (h + 1)) =
      inst.cost S - inst.cost ∅ := by
  rw [Finset.sum_range_sub']
  have hg0 : bpCost inst bp hnn S 0 = inst.cost S := by
    simp only [bpCost, hM, ↓reduceDIte]
    have h0eq : truncInstance inst (bp ⟨0, hM⟩) (hnn ⟨0, hM⟩) = inst :=
      truncInstance_eq_self_of_le_b inst (hnn ⟨0, hM⟩) fun i ↦ hbp0 ▸ inst.b_nonneg i
    rw [h0eq]
  have hgm : bpCost inst bp hnn S (M - 1) = inst.cost ∅ := by
    have hm_lt : M - 1 < M := Nat.sub_lt hM zero_lt_one
    simp only [bpCost, hm_lt, ↓reduceDIte]
    exact truncInstance_cost_eq_cost_empty inst (hnn ⟨M - 1, hm_lt⟩) hlast S
  rw [hg0, hgm]

private lemma bpCost_step_props (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {M : ℕ} (bp : Fin M → ℝ)
    (hstrict : StrictMono bp) (hnn : ∀ r : Fin M, 0 ≤ bp r)
    (hrange : ∀ x : ℝ, (∃ r : Fin M, bp r = x) ↔ x ∈ breakpoints inst)
    (τ : Fin (Fintype.card J) ≃ J) (hτ : Antitone (inst.d ∘ τ))
    {h : ℕ} (hh : h < M - 1) :
    let r₁ : Fin M := ⟨h, by omega⟩
    let r₂ : Fin M := ⟨h + 1, by omega⟩
    let _ : DecidablePred (fun i : I ↦ inst.c i ≤ bp r₁) := Classical.decPred _
    let _ : DecidablePred (fun i : I ↦ inst.b i ≤ bp r₁ ∧ bp r₂ ≤ inst.c i) := Classical.decPred _
    bp r₁ < bp r₂ ∧
      (∀ S : Finset I,
        (Finset.univ.filter (fun i : I ↦ inst.c i ≤ bp r₁)).card +
          (S.filter (fun i : I ↦ inst.b i ≤ bp r₁ ∧ bp r₂ ≤ inst.c i)).card ≤ Fintype.card J) ∧
      (∀ S : Finset I,
        bpCost inst bp hnn S h - bpCost inst bp hnn S (h + 1) =
          (bp r₁ - bp r₂) * windowSum (inst.d ∘ τ)
            (Finset.univ.filter (fun i : I ↦ inst.c i ≤ bp r₁)).card
            (S.filter (fun i : I ↦ inst.b i ≤ bp r₁ ∧ bp r₂ ≤ inst.c i)).card) := by
  classical
  intro r₁ r₂ _ _
  have hh1 : h < M := by omega
  have hh2 : h + 1 < M := by omega
  have ht12 : bp r₁ < bp r₂ := hstrict (Fin.lt_def.mpr (by simp [r₁, r₂]))
  have hgap : ∀ i : I, ¬ (bp r₁ < inst.b i ∧ inst.b i < bp r₂) ∧
      ¬ (bp r₁ < inst.c i ∧ inst.c i < bp r₂) := by
    intro i
    refine ⟨fun ⟨hb1, hb2⟩ ↦ ?_, fun ⟨hc1, hc2⟩ ↦ ?_⟩
    · have hmem : inst.b i ∈ breakpoints inst := by
        simp only [breakpoints, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact Or.inr (Or.inl ⟨i, rfl⟩)
      obtain ⟨rb, hrb⟩ := (hrange (inst.b i)).mpr hmem
      rw [← hrb] at hb1 hb2
      have h1 : r₁ < rb := hstrict.lt_iff_lt.mp hb1
      have h2 : rb < r₂ := hstrict.lt_iff_lt.mp hb2
      simp only [r₁, r₂, Fin.lt_def] at h1 h2; omega
    · have hmem : inst.c i ∈ breakpoints inst := by
        simp only [breakpoints, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and]
        exact Or.inr (Or.inr ⟨i, rfl⟩)
      obtain ⟨rc, hrc⟩ := (hrange (inst.c i)).mpr hmem
      rw [← hrc] at hc1 hc2
      have h1 : r₁ < rc := hstrict.lt_iff_lt.mp hc1
      have h2 : rc < r₂ := hstrict.lt_iff_lt.mp hc2
      simp only [r₁, r₂, Fin.lt_def] at h1 h2; omega
  refine ⟨ht12, fun S ↦ ?_, fun S ↦ ?_⟩
  · have hdisj : Disjoint (Finset.univ.filter (fun i : I ↦ inst.c i ≤ bp r₁))
        (S.filter (fun i : I ↦ inst.b i ≤ bp r₁ ∧ bp r₂ ≤ inst.c i)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      linarith [(Finset.mem_filter.mp hi1).2, (Finset.mem_filter.mp hi2).2.2]
    rw [← hcard, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  · simp only [bpCost, hh1, hh2, ↓reduceDIte]
    have hstep := truncInstance_cost_sub_eq_windowSum inst hcard (hnn r₁) ht12 hgap τ hτ S
    refine Eq.trans hstep ?_
    congr 2
    exact congrArg Finset.card (Finset.ext fun _ ↦ by simp only [Finset.mem_filter])

private lemma bpCost_step_redistribution_le (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {A B A' B' : Finset I}
    (hred : IsRedistribution inst A B A' B') {M : ℕ} (bp : Fin M → ℝ)
    (hstrict : StrictMono bp) (hnn : ∀ r : Fin M, 0 ≤ bp r)
    (hrange : ∀ x : ℝ, (∃ r : Fin M, bp r = x) ↔ x ∈ breakpoints inst)
    (τ : Fin (Fintype.card J) ≃ J) (hτ : Antitone (inst.d ∘ τ))
    {h : ℕ} (hh : h ∈ Finset.range (M - 1)) :
    (bpCost inst bp hnn A' h - bpCost inst bp hnn A' (h + 1)) +
      (bpCost inst bp hnn B' h - bpCost inst bp hnn B' (h + 1)) ≤
    (bpCost inst bp hnn A h - bpCost inst bp hnn A (h + 1)) +
      (bpCost inst bp hnn B h - bpCost inst bp hnn B (h + 1)) := by
  have hh_lt : h < M - 1 := Finset.mem_range.mp hh
  obtain ⟨ht12, hdisj_bound, hdiff_eq⟩ :=
    bpCost_step_props inst hcard bp hstrict hnn hrange τ hτ hh_lt
  obtain ⟨hsum_card, hbal_card⟩ :=
    straddle_card_props hred (bp ⟨h, by omega⟩) (bp ⟨h + 1, by omega⟩)
  have hwin_ge := windowSum_add_le_of_balanced hτ (hdisj_bound A) (hdisj_bound B)
    hsum_card hbal_card
  have hmul := mul_le_mul_of_nonpos_left hwin_ge (sub_nonpos.mpr ht12.le)
  rw [hdiff_eq A', hdiff_eq B', hdiff_eq A, hdiff_eq B]
  linarith

/-- For any alternating redistribution `(A', B')` of `(A, B)` in a balanced instance,
`inst.cost A' + inst.cost B' ≤ inst.cost A + inst.cost B`. -/
theorem redistribution_cost_le (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {A B A' B' : Finset I}
    (hred : IsRedistribution inst A B A' B') :
    inst.cost A' + inst.cost B' ≤ inst.cost A + inst.cost B := by
  obtain ⟨τ, hτ⟩ := exists_antitone_equiv inst.d
  obtain ⟨M, hM, bp, hstrict, hnn, hrange, hbp0, hlast⟩ := exists_sorted_breakpoints inst
  have hsum_all := Finset.sum_le_sum fun h hh ↦
    bpCost_step_redistribution_le inst hcard hred bp hstrict hnn hrange τ hτ hh
  simp only [Finset.sum_add_distrib] at hsum_all
  rw [telescope_bpCost inst hM bp hnn hbp0 hlast A',
    telescope_bpCost inst hM bp hnn hbp0 hlast B',
    telescope_bpCost inst hM bp hnn hbp0 hlast A,
    telescope_bpCost inst hM bp hnn hbp0 hlast B] at hsum_all
  linarith

/-- Redistribution lemma: for any optimal pair `(A, B)` and alternating redistribution `(A', B')`,
we have `|A| < |A'| ≤ |B'| < |B|` and `inst.cost A' + inst.cost B' ≤ inst.cost A + inst.cost B`. -/
theorem redistribution_card_and_cost (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {A B A' B' : Finset I}
    (hopt : IsOptimalPair inst A B) (hred : IsRedistribution inst A B A' B') :
    A.card < A'.card ∧ A'.card ≤ B'.card ∧ B'.card < B.card ∧
      inst.cost A' + inst.cost B' ≤ inst.cost A + inst.cost B := by
  obtain ⟨hAk, hkB, _⟩ := (isOptimalPair_iff inst A B).mp hopt
  obtain ⟨h1, h2, h3⟩ := hred.strict_card_bounds (by omega)
  exact ⟨h1, h2, h3, redistribution_cost_le inst hcard hred⟩

/-- When customer demands are pairwise distinct (`Function.Injective inst.d`) and some non-threshold
value `t` is straddled by counts in `A` and `B` differing by more than `1`, alternating
redistribution strictly decreases the sum of costs:
`inst.cost A' + inst.cost B' < inst.cost A + inst.cost B`. -/
theorem redistribution_cost_lt_of_straddle_diff_gt_one
    (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J)
    {A B A' B' : Finset I} (hred : IsRedistribution inst A B A' B')
    (hd_inj : Function.Injective inst.d) {t : ℝ} (ht_b : ∀ i : I, t ≠ inst.b i)
    (ht_c : ∀ i : I, t ≠ inst.c i)
    (hdiff : 1 < |((A.filter (fun i ↦ inst.b i < t ∧ t < inst.c i)).card : ℤ) -
      ((B.filter (fun i ↦ inst.b i < t ∧ t < inst.c i)).card : ℤ)|) :
    inst.cost A' + inst.cost B' < inst.cost A + inst.cost B := by
  classical
  obtain ⟨τ, hτ⟩ := exists_antitone_equiv inst.d
  have hτ_strict : StrictAnti (inst.d ∘ τ) := hτ.strictAnti_of_injective (hd_inj.comp τ.injective)
  obtain ⟨M, hM, bp, hstrict, hnn, hrange, hbp0, hlast⟩ := exists_sorted_breakpoints inst
  obtain ⟨i₀, hi₀b, hi₀c⟩ : ∃ i₀ : I, inst.b i₀ < t ∧ t < inst.c i₀ := by
    by_contra hall
    push Not at hall
    have hAe : A.filter (fun i ↦ inst.b i < t ∧ t < inst.c i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ⟨h1, h2⟩ ↦ absurd h2 (not_lt.mpr (hall i h1))
    have hBe : B.filter (fun i ↦ inst.b i < t ∧ t < inst.c i) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ⟨h1, h2⟩ ↦ absurd h2 (not_lt.mpr (hall i h1))
    rw [hAe, hBe] at hdiff
    simp at hdiff
  have ht_pos : 0 < t := lt_of_le_of_lt (inst.b_nonneg i₀) hi₀b
  have ht_notMem : t ∉ breakpoints inst := by
    simp only [breakpoints, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    rintro (rfl | ⟨i, hbi⟩ | ⟨i, hci⟩)
    · exact lt_irrefl 0 ht_pos
    · exact ht_b i hbi.symm
    · exact ht_c i hci.symm
  let L_set := Finset.univ.filter (fun r : Fin M ↦ bp r < t)
  have hL_eq : L_set = Finset.univ.filter (fun r : Fin M ↦ r.1 < L_set.card) :=
    fin_downward_closed_eq_filter L_set fun r₁ r₂ hr hr₂ ↦ by
      simp only [L_set, Finset.mem_filter, Finset.mem_univ, true_and] at hr₂ ⊢
      exact lt_of_le_of_lt (hstrict.monotone hr) hr₂
  have h0_in_L : (⟨0, hM⟩ : Fin M) ∈ L_set := by simp [L_set, hbp0, ht_pos]
  have hL_pos : 1 ≤ L_set.card := Finset.card_pos.mpr ⟨⟨0, hM⟩, h0_in_L⟩
  have hlast_not_L : (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M) ∉ L_set := by
    simp only [L_set, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact hi₀c.le.trans (hlast i₀)
  have hL_lt_M : L_set.card < M := by
    have hle := (Finset.card_le_univ L_set).trans_eq (Fintype.card_fin M)
    by_contra hnot
    have heq : L_set.card = M := by omega
    have hmem : (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ : Fin M) ∈ L_set := by
      rw [hL_eq]; simp [heq]
    exact hlast_not_L hmem
  let h₀ := L_set.card - 1
  have hh₀_lt : h₀ < M - 1 := by omega
  have hh₀_mem : h₀ ∈ Finset.range (M - 1) := Finset.mem_range.mpr hh₀_lt
  have hstep_lt :
      (bpCost inst bp hnn A' h₀ - bpCost inst bp hnn A' (h₀ + 1)) +
        (bpCost inst bp hnn B' h₀ - bpCost inst bp hnn B' (h₀ + 1)) <
      (bpCost inst bp hnn A h₀ - bpCost inst bp hnn A (h₀ + 1)) +
        (bpCost inst bp hnn B h₀ - bpCost inst bp hnn B (h₀ + 1)) := by
    obtain ⟨ht12, hdisj_bound, hdiff_eq⟩ :=
      bpCost_step_props inst hcard bp hstrict hnn hrange τ hτ hh₀_lt
    obtain ⟨hsum_card, hbal_card⟩ :=
      straddle_card_props hred (bp ⟨h₀, by omega⟩) (bp ⟨h₀ + 1, by omega⟩)
    let r₁ : Fin M := ⟨h₀, by omega⟩
    let r₂ : Fin M := ⟨h₀ + 1, by omega⟩
    have hr₁_lt_t : bp r₁ < t := by
      have hmem : r₁ ∈ L_set := by
        rw [hL_eq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, r₁, h₀]; omega
      exact (Finset.mem_filter.mp hmem).2
    have ht_lt_r₂ : t < bp r₂ := by
      have hnot : r₂ ∉ L_set := by
        rw [hL_eq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, r₂, h₀]; omega
      have hle : t ≤ bp r₂ := not_lt.mp fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact lt_of_le_of_ne hle fun heq ↦ ht_notMem (heq ▸ (hrange (bp r₂)).mp ⟨r₂, rfl⟩)
    have hcard_eq : ∀ S : Finset I,
        (@Finset.filter I (fun i ↦ inst.b i ≤ bp r₁ ∧ bp r₂ ≤ inst.c i) (Classical.decPred _)
          S).card =
          (S.filter (fun i ↦ inst.b i < t ∧ t < inst.c i)).card := by
      intro S
      refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_lt h1 hr₁_lt_t,
        lt_of_lt_of_le ht_lt_r₂ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
      · have hmem : inst.b i ∈ breakpoints inst := by
          simp only [breakpoints, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact Or.inr (Or.inl ⟨i, rfl⟩)
        obtain ⟨rb, hrb⟩ := (hrange (inst.b i)).mpr hmem
        have hrb_L : rb ∈ L_set := Finset.mem_filter.mpr ⟨Finset.mem_univ rb, hrb.symm ▸ h1⟩
        rw [hL_eq] at hrb_L
        have hle_idx : rb ≤ r₁ := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrb_L
          simp only [Fin.le_def, r₁, h₀]; omega
        exact hrb ▸ hstrict.monotone hle_idx
      · have hmem : inst.c i ∈ breakpoints inst := by
          simp only [breakpoints, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact Or.inr (Or.inr ⟨i, rfl⟩)
        obtain ⟨rc, hrc⟩ := (hrange (inst.c i)).mpr hmem
        have hrc_notL : rc ∉ L_set := fun hL ↦
          not_lt.mpr (hrc ▸ h2.le) (Finset.mem_filter.mp hL).2
        rw [hL_eq] at hrc_notL
        have hle_idx : r₂ ≤ rc := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hrc_notL
          simp only [Fin.le_def, r₂, h₀]; omega
        exact hrc ▸ hstrict.monotone hle_idx
    have hunbal : 1 < |(((@Finset.filter I (fun i ↦ inst.b i ≤ bp r₁ ∧ bp r₂ ≤ inst.c i)
        (Classical.decPred _) A).card : ℤ) -
        ((@Finset.filter I (fun i ↦ inst.b i ≤ bp r₁ ∧ bp r₂ ≤ inst.c i)
          (Classical.decPred _) B).card : ℤ))| := by
      rw [hcard_eq A, hcard_eq B]
      exact hdiff
    have hwin_gt := windowSum_add_lt_of_balanced hτ_strict (hdisj_bound A) (hdisj_bound B)
      hsum_card hbal_card hunbal
    have hmul := mul_lt_mul_of_neg_left hwin_gt (sub_neg.mpr ht12)
    rw [hdiff_eq A', hdiff_eq B', hdiff_eq A, hdiff_eq B]
    linarith
  have hsum_all := Finset.sum_lt_sum
    (fun h hh ↦ bpCost_step_redistribution_le inst hcard hred bp hstrict hnn hrange τ hτ hh)
    ⟨h₀, hh₀_mem, hstep_lt⟩
  simp only [Finset.sum_add_distrib] at hsum_all
  rw [telescope_bpCost inst hM bp hnn hbp0 hlast A',
    telescope_bpCost inst hM bp hnn hbp0 hlast B',
    telescope_bpCost inst hM bp hnn hbp0 hlast A,
    telescope_bpCost inst hM bp hnn hbp0 hlast B] at hsum_all
  linarith

end RedistributionLemma

/-! ### Iterative convergence from an optimal pair to an optimal integral vertex -/

section IterativeConvergence

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private lemma isOptimalPair_or_integral_of_linear_bound (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {A B X : Finset I}
    (hopt : IsOptimalPair inst A B) (hclean : IsCleanPair inst A B)
    (hAX : A.card < X.card) (hXB : X.card < B.card)
    (hsubA : symmDiff A X ⊆ symmDiff A B) (hsubB : symmDiff X B ⊆ symmDiff A B)
    (hlin : ((B.card : ℝ) - A.card) * inst.cost X +
        (inst.cost A - inst.cost B) * (X.card : ℝ) ≤
      (B.card : ℝ) * inst.cost A - (A.card : ℝ) * inst.cost B) :
    (X.card = inst.k ∧
      chiMatching X (inst.optMatching hcard X) ∈ Set.extremePoints ℝ (lpPolytope inst) ∧
      IsOptimalLP inst (chiMatching X (inst.optMatching hcard X))) ∨
    (IsCleanPair inst A X ∧ IsOptimalPair inst A X) ∨
    (IsCleanPair inst X B ∧ IsOptimalPair inst X B) := by
  obtain ⟨hAk, hkB, hAB_eq⟩ := (isOptimalPair_iff inst A B).mp hopt
  have hdenAB : (0 : ℝ) < (B.card : ℝ) - A.card := by
    have : (A.card : ℝ) < B.card := Nat.cast_lt.mpr (lt_trans hAk hkB)
    linarith
  rcases lt_trichotomy X.card inst.k with hXk | hXeq | hkX
  · right; right
    rw [isOptimalPair_iff]
    refine ⟨hclean.mono_symmDiff hsubB, hXk, hkB,
      le_antisymm (optLPVal_le_pairInterpCost inst hcard hXk hkB) ?_⟩
    rw [hAB_eq]
    have hdenXB : (0 : ℝ) < (B.card : ℝ) - X.card := by
      have : (X.card : ℝ) < B.card := Nat.cast_lt.mpr hXB; linarith
    have hBk_pos : (0 : ℝ) < (B.card : ℝ) - inst.k := by
      have : (inst.k : ℝ) < B.card := Nat.cast_lt.mpr hkB; linarith
    have h1 : pairInterpCost inst X B inst.k =
        inst.cost B + ((B.card : ℝ) - inst.k) *
          ((inst.cost X - inst.cost B) / ((B.card : ℝ) - X.card)) := by
      rw [pairInterpCost_def]; field_simp; ring
    have h2 : pairInterpCost inst A B inst.k =
        inst.cost B + ((B.card : ℝ) - inst.k) *
          ((inst.cost A - inst.cost B) / ((B.card : ℝ) - A.card)) := by
      rw [pairInterpCost_def]; field_simp; ring
    have hslope : (inst.cost X - inst.cost B) / ((B.card : ℝ) - X.card) ≤
        (inst.cost A - inst.cost B) / ((B.card : ℝ) - A.card) := by
      rw [div_le_div_iff₀ hdenXB hdenAB]; linarith
    have hmul := mul_le_mul_of_nonneg_left hslope hBk_pos.le
    linarith
  · left
    refine ⟨hXeq,
      chiMatching_mem_extremePoints_lpPolytope inst X (inst.optMatching hcard X) hXeq.le, ?_⟩
    have hz_mem : chiMatching X (inst.optMatching hcard X) ∈ lpPolytope inst :=
      (chiMatching_mem_lpPolytope_iff inst X (inst.optMatching hcard X)).mpr hXeq.le
    rw [isOptimalLP_iff_lpObj_eq_optLPVal inst hz_mem, lpObj_chiMatching,
      inst.matchingObj_optMatching]
    refine le_antisymm ?_ (optLPVal_le_cost inst hcard hXeq.le)
    rw [hAB_eq, pairInterpCost_def]
    rw [hXeq] at hlin
    have hdiv : inst.cost X ≤
        (((B.card : ℝ) - inst.k) * inst.cost A + ((inst.k : ℝ) - A.card) * inst.cost B) /
          ((B.card : ℝ) - A.card) := by
      rw [le_div_iff₀ hdenAB]; linarith
    have hsplit :
        (((B.card : ℝ) - inst.k) * inst.cost A + ((inst.k : ℝ) - A.card) * inst.cost B) /
          ((B.card : ℝ) - A.card) =
        ((B.card : ℝ) - inst.k) / ((B.card : ℝ) - A.card) * inst.cost A +
          ((inst.k : ℝ) - A.card) / ((B.card : ℝ) - A.card) * inst.cost B := by
      ring
    linarith
  · right; left
    rw [isOptimalPair_iff]
    refine ⟨hclean.mono_symmDiff hsubA, hAk, hkX,
      le_antisymm (optLPVal_le_pairInterpCost inst hcard hAk hkX) ?_⟩
    rw [hAB_eq]
    have hdenAX : (0 : ℝ) < (X.card : ℝ) - A.card := by
      have : (A.card : ℝ) < X.card := Nat.cast_lt.mpr hAX; linarith
    have hkA_pos : (0 : ℝ) < (inst.k : ℝ) - A.card := by
      have : (A.card : ℝ) < inst.k := Nat.cast_lt.mpr hAk; linarith
    have h1 : pairInterpCost inst A X inst.k =
        inst.cost A + ((inst.k : ℝ) - A.card) *
          ((inst.cost X - inst.cost A) / ((X.card : ℝ) - A.card)) := by
      rw [pairInterpCost_def]; field_simp; ring
    have h2 : pairInterpCost inst A B inst.k =
        inst.cost A + ((inst.k : ℝ) - A.card) *
          ((inst.cost B - inst.cost A) / ((B.card : ℝ) - A.card)) := by
      rw [pairInterpCost_def]; field_simp; ring
    have hslope : (inst.cost X - inst.cost A) / ((X.card : ℝ) - A.card) ≤
        (inst.cost B - inst.cost A) / ((B.card : ℝ) - A.card) := by
      rw [div_le_div_iff₀ hdenAX hdenAB]; linarith
    have hmul := mul_le_mul_of_nonneg_left hslope hkA_pos.le
    linarith

/-- For any clean optimal pair `(A, B)` and alternating redistribution `(A', B')`, either one of
`A', B'` has cardinality `k` and induces an optimal integral vertex of `P(k)`, or one of the four
pairs `(A, B')`, `(A, A')`, `(A', B)`, `(B', B)` is again a clean optimal pair. -/
theorem redistribution_clean_optimal_or_integral (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {A B A' B' : Finset I}
    (hopt : IsOptimalPair inst A B) (hclean : IsCleanPair inst A B)
    (hred : IsRedistribution inst A B A' B') :
    (∃ S ∈ ({A', B'} : Finset (Finset I)), S.card = inst.k ∧
      chiMatching S (inst.optMatching hcard S) ∈ Set.extremePoints ℝ (lpPolytope inst) ∧
      IsOptimalLP inst (chiMatching S (inst.optMatching hcard S))) ∨
    ((IsCleanPair inst A B' ∧ IsOptimalPair inst A B') ∨
     (IsCleanPair inst A A' ∧ IsOptimalPair inst A A') ∨
     (IsCleanPair inst A' B ∧ IsOptimalPair inst A' B) ∨
     (IsCleanPair inst B' B ∧ IsOptimalPair inst B' B)) := by
  obtain ⟨hAA', hA'B', hB'B, hcost_le⟩ := redistribution_card_and_cost inst hcard hopt hred
  obtain ⟨hAk, hkB, _⟩ := (isOptimalPair_iff inst A B).mp hopt
  have hcard_sum : (A'.card : ℝ) + B'.card = (A.card : ℝ) + B.card := by
    exact_mod_cast hred.card_add_card
  let s : ℝ := (B.card : ℝ) - A.card
  let t : ℝ := inst.cost A - inst.cost B
  let r : ℝ := (B.card : ℝ) * inst.cost A - (A.card : ℝ) * inst.cost B
  have hs_pos : 0 < s := by
    have : (A.card : ℝ) < B.card := Nat.cast_lt.mpr (lt_trans hAk hkB)
    linarith
  have h2r : (s * inst.cost A' + t * (A'.card : ℝ)) +
      (s * inst.cost B' + t * (B'.card : ℝ)) ≤ 2 * r := by
    have hmul : s * (inst.cost A' + inst.cost B') ≤ s * (inst.cost A + inst.cost B) :=
      mul_le_mul_of_nonneg_left hcost_le hs_pos.le
    have htsum : t * ((A'.card : ℝ) + B'.card) = t * ((A.card : ℝ) + B.card) := by rw [hcard_sum]
    have hdist : (s * inst.cost A' + t * (A'.card : ℝ)) +
        (s * inst.cost B' + t * (B'.card : ℝ)) =
        s * (inst.cost A' + inst.cost B') + t * ((A'.card : ℝ) + B'.card) := by ring
    have hid : s * (inst.cost A + inst.cost B) + t * ((A.card : ℝ) + B.card) = 2 * r := by
      dsimp [s, t, r]; ring
    linarith
  rcases le_or_gt (s * inst.cost A' + t * (A'.card : ℝ)) r with hA'_lin | hA'_gt
  · rcases isOptimalPair_or_integral_of_linear_bound inst hcard hopt hclean hAA'
        (lt_of_le_of_lt hA'B' hB'B) hred.symmDiff_left_left_subset
        hred.symmDiff_right_left_subset hA'_lin with
      ⟨hcard_eq, hext, hLP⟩ | hAA'_opt | hA'B_opt
    · exact Or.inl ⟨A', by simp, hcard_eq, hext, hLP⟩
    · exact Or.inr (Or.inr (Or.inl hAA'_opt))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hA'B_opt)))
  · have hB'_lin : s * inst.cost B' + t * (B'.card : ℝ) ≤ r := by linarith
    rcases isOptimalPair_or_integral_of_linear_bound inst hcard hopt hclean
        (lt_of_lt_of_le hAA' hA'B') hB'B hred.symmDiff_left_right_subset
        hred.symmDiff_right_right_subset hB'_lin with
      ⟨hcard_eq, hext, hLP⟩ | hAB'_opt | hB'B_opt
    · exact Or.inl ⟨B', by simp, hcard_eq, hext, hLP⟩
    · exact Or.inr (Or.inl hAB'_opt)
    · exact Or.inr (Or.inr (Or.inr (Or.inr hB'B_opt)))

/-- One redistribution step from a clean optimal pair `(A, B)` produces either an optimal integral
extreme point of `P(k)` with exactly `k` upgrades, or a clean optimal pair `(A₁, B₁)` with strictly
smaller cardinality gap `|B₁| - |A₁| < |B| - |A|`. -/
theorem one_iteration_clean_optimal (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {A B : Finset I}
    (hopt : IsOptimalPair inst A B) (hclean : IsCleanPair inst A B) :
    (∃ S : Finset I, S.card = inst.k ∧
      chiMatching S (inst.optMatching hcard S) ∈ Set.extremePoints ℝ (lpPolytope inst) ∧
      IsOptimalLP inst (chiMatching S (inst.optMatching hcard S))) ∨
    (∃ A₁ B₁ : Finset I,
      IsCleanPair inst A₁ B₁ ∧ IsOptimalPair inst A₁ B₁ ∧
      B₁.card - A₁.card < B.card - A.card) := by
  let A' := (redistributePair inst A B hclean).1
  let B' := (redistributePair inst A B hclean).2
  have hred : IsRedistribution inst A B A' B' := isRedistribution_redistributePair inst hclean
  obtain ⟨hAA', hA'B', hB'B, _⟩ := redistribution_card_and_cost inst hcard hopt hred
  rcases redistribution_clean_optimal_or_integral inst hcard hopt hclean hred with
    ⟨S, _, hScard, hext, hLP⟩ | (⟨hc1, ho1⟩ | ⟨hc2, ho2⟩ | ⟨hc3, ho3⟩ | ⟨hc4, ho4⟩)
  · exact Or.inl ⟨S, hScard, hext, hLP⟩
  · exact Or.inr ⟨A, B', hc1, ho1, by omega⟩
  · exact Or.inr ⟨A, A', hc2, ho2, by omega⟩
  · exact Or.inr ⟨A', B, hc3, ho3, by omega⟩
  · exact Or.inr ⟨B', B, hc4, ho4, by omega⟩

/-- Iterating `one_iteration_clean_optimal` from any clean optimal pair `(A, B)` terminates in at
most `|B| - |A|` steps at a subset `S` of cardinality `k` whose canonical matching vector is an
optimal extreme point of `P(k)`. -/
theorem exists_optimal_integral_of_isCleanPair_isOptimalPair (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {A B : Finset I}
    (hclean : IsCleanPair inst A B) (hopt : IsOptimalPair inst A B) :
    ∃ S : Finset I, S.card = inst.k ∧
      chiMatching S (inst.optMatching hcard S) ∈ Set.extremePoints ℝ (lpPolytope inst) ∧
      IsOptimalLP inst (chiMatching S (inst.optMatching hcard S)) := by
  have haux : ∀ m : ℕ, ∀ A₀ B₀ : Finset I,
      IsCleanPair inst A₀ B₀ → IsOptimalPair inst A₀ B₀ → B₀.card - A₀.card ≤ m →
      ∃ S : Finset I, S.card = inst.k ∧
        chiMatching S (inst.optMatching hcard S) ∈ Set.extremePoints ℝ (lpPolytope inst) ∧
        IsOptimalLP inst (chiMatching S (inst.optMatching hcard S)) := by
    intro m
    induction m with
    | zero =>
      intro A₀ B₀ _ hopt₀ hm
      obtain ⟨hAk, hkB, _⟩ := (isOptimalPair_iff inst A₀ B₀).mp hopt₀
      omega
    | succ m ih =>
      intro A₀ B₀ hclean₀ hopt₀ hm
      rcases one_iteration_clean_optimal inst hcard hopt₀ hclean₀ with
        hdone | ⟨A₁, B₁, hclean₁, hopt₁, hlt⟩
      · exact hdone
      · exact ih A₁ B₁ hclean₁ hopt₁ (by omega)
  exact haux (B.card - A.card) A B hclean hopt le_rfl

/-- Starting from any optimal pair `(A, B)` in a balanced instance, simplifying and iterating
alternating redistribution yields an upgrade subset `S` with `|S| ≤ k` whose canonical matching
vector `chiMatching S (inst.optMatching hcard S)` is an optimal extreme point of `P(k)`. -/
theorem exists_optimal_integral_of_isOptimalPair (inst : AssignmentInstance I J)
    (hcard : Fintype.card I = Fintype.card J) {A B : Finset I}
    (hopt : IsOptimalPair inst A B) :
    ∃ S : Finset I, S.card ≤ inst.k ∧
      chiMatching S (inst.optMatching hcard S) ∈ Set.extremePoints ℝ (lpPolytope inst) ∧
      IsOptimalLP inst (chiMatching S (inst.optMatching hcard S)) := by
  obtain ⟨A', _, B', _, hA'simp, hB'simp, hcases⟩ := simplify_pair inst hcard hopt
  rcases hcases with hopt' | ⟨hextB', hLPB'⟩
  · have hclean' :=
      isCleanPair_of_isOptimalPair_of_isSimpleSet inst hcard hopt' hA'simp hB'simp
    obtain ⟨S, hScard, hextS, hLPS⟩ :=
      exists_optimal_integral_of_isCleanPair_isOptimalPair inst hcard hclean' hopt'
    exact ⟨S, hScard.le, hextS, hLPS⟩
  · have hB'le : B'.card ≤ inst.k :=
      (chiMatching_mem_lpPolytope_iff inst B' (inst.optMatching hcard B')).mp hextB'.1
    exact ⟨B', hB'le, hextB', hLPB'⟩

end IterativeConvergence

end Papers.arxiv_2504_07663
