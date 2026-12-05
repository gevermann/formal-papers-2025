module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghao Liang, Qunying Liao, "Two classes
   of NMDS codes from Roth-Lempel codes", arXiv:2506.19346 (v1),
   https://arxiv.org/abs/2506.19346v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19346.CodingPrelims
public import Papers.arxiv_2506_19346.Defs
public import Papers.arxiv_2506_19346.DualWeightCount
public import Papers.arxiv_2506_19346.SubsetSumVanishing

import Mathlib.Algebra.Field.ZMod

/-!
# Roth-Lempel Codes over Multiplicative Groups: NMDS and Boundary MDS Classification

This module formalizes Section 3 of Zhonghao Liang and Qunying Liao,
*"Two classes of NMDS codes from Roth-Lempel codes"* (`arXiv:2506.19346v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the sharp diagonal /
anti-diagonal characterization and `ZMod 5` counterexample for the boundary MDS regime.

## Main declarations

* `Papers.arxiv_2506_19346.le_hammingMinDist_rothLempelCode_units_euclideanDual`: dual minimum
  distance bound `k ≤ d(RL_k^⊥(𝔽_q^*, M))`.
* `Papers.arxiv_2506_19346.no_weight_k_dual_units_of_inr_zero`,
  `Papers.arxiv_2506_19346.no_weight_k_dual_units_of_inr_ne_zero`: exclusion of weight-`k` dual
  codewords over `𝔽_q^*` whose two appended coordinates both vanish or are both nonzero.
* `Papers.arxiv_2506_19346.card_supports_weight_k_dual_units_left`,
  `Papers.arxiv_2506_19346.no_supports_weight_k_dual_units_left`,
  `Papers.arxiv_2506_19346.card_supports_weight_k_dual_units_right`,
  `Papers.arxiv_2506_19346.no_supports_weight_k_dual_units_right`: exact `(k - 1)`-subset support
  counts `#N(k - 1, M_{1,s} / M_{0,s}, 𝔽_q^*)` and vanishing criteria for weight-`k` dual codewords.
* `Papers.arxiv_2506_19346.hammingMinDist_rothLempelCode_units_euclideanDual`,
  `Papers.arxiv_2506_19346.weightDistribution_rothLempelCode_units_euclideanDual_eq`: exact dual
  minimum distance `k` and 7-case closed form for `q · A_k^⊥`.
* `Papers.arxiv_2506_19346.isNMDS_rothLempelCode_units`,
  `Papers.arxiv_2506_19346.weightDistribution_min_rothLempelCode_units_eq`: NMDS property and
  exact minimum-weight multiplicity `q · A_{q + 1 - k}` of `RL_k(𝔽_q^*, M)`.
* `Papers.arxiv_2506_19346.isMDS_rothLempelCode_units_iff_of_boundary`,
  `Papers.arxiv_2506_19346.isMDS_rothLempelCode_units_of_diag_or_antiDiag`,
  `Papers.arxiv_2506_19346.isMDS_rothLempelCode_units_rothLempelZeroMat`,
  `Papers.arxiv_2506_19346.errata_corollary3_1_counterexample`: sharp characterization of MDS
  codes at the boundary dimensions `k ∈ {3, q - 2, q - 1}` (`p = 2`) or `k = q - 1` (`p ≠ 2`)
  iff `M` is diagonal or anti-diagonal, plus an explicit counterexample over `ZMod 5` for
  non-diagonal/non-anti-diagonal `M ∈ GL_2(𝔽_5)`.

## Source correspondence

* Section 3: `\label{C1dualdistance}`, and `\label{Fq0MDS}` of
  `arXiv:2506.19346v1`.

## Formalization Notes

* `\label{Fq0MDS}` asserts without restriction on `M ∈ GL_2(𝔽_q)` that `RL_k(𝔽_q^*, M)` is MDS
  when `(p = 2 ∧ k ∈ {3, q - 2, q - 1})` or `(p ≠ 2 ∧ k = q - 1)`. Because `A_k^⊥` involves
  `#N(k - 1, M_{1,s} / M_{0,s}, 𝔽_q^*)`, which vanishes at `3 ≤ k ≤ q - 2` only when the target
  ratio `M_{1,s} / M_{0,s}` is `0` (and at `k = q - 1` when `M_{1,s} / M_{0,s} = 0` since
  `∑_{x ∈ 𝔽_q^*} x = 0`), the MDS property holds if and only if `M` is diagonal or anti-diagonal
  (`M 0 0 * M 1 0 = 0 ∧ M 0 1 * M 1 1 = 0`); see `isMDS_rothLempelCode_units_iff_of_boundary`
  and `errata_corollary3_1_counterexample`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2506_19346

/-! ### Helper lemmas for unit-set image and matrix entry cases -/

section UnitsHelpers

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma image_val_units_eq_filter_ne_zero :
    (Finset.univ : Finset Fˣ).image (Units.val : Fˣ → F) =
      Finset.univ.filter (· ≠ (0 : F)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.ne_zero, fun hx ↦ ⟨Units.mk0 x hx, rfl⟩⟩

omit [DecidableEq F] in
private lemma units_range_bounds {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 3 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F ≠ 2)) :
    3 ≤ k ∧ k ≤ Fintype.card F - 1 ∧ 5 ≤ Fintype.card F := by
  rcases hk with ⟨hk4, hkq, _⟩ | ⟨hk3, hkq, _⟩ <;> omega

private lemma subsetSumCount_units_sub_one_ne_zero {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 3 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F ≠ 2))
    (b : F) :
    subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) (k - 1) b ≠ 0 := by
  obtain ⟨hk3, hkq, _⟩ := units_range_bounds hk
  by_cases hb : b = 0
  · subst hb
    intro h0
    have hiff := (subsetSumCount_units_zero_eq_zero_iff_of_three_le hk3 hkq).mp h0
    rcases hk with ⟨hk4, hkq3, hp2⟩ | ⟨_, hkq2, hp_ne⟩
    · rcases hiff with ⟨_, rfl | rfl | rfl⟩ | ⟨hp_ne, _⟩
      · omega
      · omega
      · omega
      · exact hp_ne hp2
    · rcases hiff with ⟨hp2, _⟩ | ⟨_, rfl⟩
      · exact hp_ne hp2
      · omega
  · exact subsetSumCount_units_ne_zero_of_ne_zero (by omega : 1 ≤ k - 1)
      (by rcases hk with ⟨_, hkq3, _⟩ | ⟨_, hkq2, _⟩ <;> omega) hb

omit [Fintype F] [DecidableEq F] in
private lemma units_matrix_case_split {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    (M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0) ∨
    (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
    (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0) ∨
    (M 0 0 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 1 = 0) ∨
    (M 0 1 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 0 = 0) ∨
    (M 0 1 * M 1 0 ≠ 0 ∧ M 0 0 = 0 ∧ M 1 1 = 0) ∨
    (M 0 0 * M 1 1 ≠ 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0) := by
  rw [Matrix.det_fin_two] at hM
  by_cases h00 : M 0 0 = 0 <;> by_cases h01 : M 0 1 = 0 <;>
    by_cases h10 : M 1 0 = 0 <;> by_cases h11 : M 1 1 = 0
  all_goals simp [h00, h01, h10, h11] at hM ⊢

end UnitsHelpers

/-! ### Dual distance and weight-`k` support structure -/

section UnitsDualStructure

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Dual minimum distance lower bound: For `3 ≤ k ≤ q - 1` and
`M ∈ GL_2(𝔽_q)`, `d(RL_k^⊥(𝔽_q^*, M)) ≥ k`. -/
theorem le_hammingMinDist_rothLempelCode_units_euclideanDual {k : ℕ} (hk3 : 3 ≤ k)
    (hkq : k ≤ Fintype.card F - 1) {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    k ≤ ((rothLempelCode (Units.val : Fˣ → F) k M).euclideanDual :
      Set (Fˣ ⊕ Fin 2 → F)).hammingMinDist :=
  le_hammingMinDist_rothLempelCode_euclideanDual Units.val_injective hk3
    (by rwa [Fintype.card_units]) hM

/-- Exclusion of weight-`k` dual codewords over `𝔽_q^*` with both appended coordinates zero
(`\label{noexistcodewords}`, part (1)). -/
theorem no_weight_k_dual_units_of_inr_zero {k : ℕ} (hk2 : 2 ≤ k)
    {M : Matrix (Fin 2) (Fin 2) F} {c : Fˣ ⊕ Fin 2 → F}
    (hc : c ∈ (rothLempelCode (Units.val : Fˣ → F) k M).euclideanDual)
    (hwt : hammingNorm c = k) (h0 : c (Sum.inr 0) = 0) (h1 : c (Sum.inr 1) = 0) : False :=
  no_weight_k_dual_of_inr_zero Units.val_injective hk2 hc hwt h0 h1

/-- Exclusion of weight-`k` dual codewords over `𝔽_q^*` with both appended coordinates nonzero
(`\label{noexistcodewords}`, part (2)). -/
theorem no_weight_k_dual_units_of_inr_ne_zero {k : ℕ} (hk2 : 2 ≤ k)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) {c : Fˣ ⊕ Fin 2 → F}
    (hc : c ∈ (rothLempelCode (Units.val : Fˣ → F) k M).euclideanDual)
    (hwt : hammingNorm c = k) (h0 : c (Sum.inr 0) ≠ 0) (h1 : c (Sum.inr 1) ≠ 0) : False :=
  no_weight_k_dual_of_inr_ne_zero Units.val_injective hk2 hM hc hwt h0 h1

private lemma card_filter_units_powerset_sum_eq (m : ℕ) (b : F) :
    (((Finset.univ : Finset Fˣ).powersetCard m).filter fun S ↦ ∑ u ∈ S, u.val = b).card =
      subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) m b := by
  rw [← image_val_units_eq_filter_ne_zero, subsetSumCount_def]
  refine Finset.card_bij (fun S _ ↦ S.image Units.val) ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSpc, hSsum⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
    · rw [Finset.card_image_of_injective S Units.val_injective,
        (Finset.mem_powersetCard.mp hSpc).2]
    · rwa [Finset.sum_image (fun _ _ _ _ h ↦ Units.val_injective h)]
  · intro S₁ _ S₂ _ h
    ext u
    have h1 : u ∈ S₁ ↔ u.val ∈ S₁.image Units.val :=
      ⟨Finset.mem_image_of_mem _, fun hu ↦ by
        rcases Finset.mem_image.mp hu with ⟨v, hv, heq⟩
        exact Units.val_injective heq ▸ hv⟩
    have h2 : u ∈ S₂ ↔ u.val ∈ S₂.image Units.val :=
      ⟨Finset.mem_image_of_mem _, fun hu ↦ by
        rcases Finset.mem_image.mp hu with ⟨v, hv, heq⟩
        exact Units.val_injective heq ▸ hv⟩
    rw [h1, h2, h]
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTpc, hTsum⟩
    let S := Finset.univ.filter fun u : Fˣ ↦ u.val ∈ T
    have himg : S.image Units.val = T := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        exact (Finset.mem_filter.mp hu).2
      · intro hx
        have hx_u := (Finset.mem_powersetCard.mp hTpc).1 hx
        rcases Finset.mem_image.mp hx_u with ⟨u, _, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩)
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩,
      himg⟩
    · rw [← Finset.card_image_of_injective S Units.val_injective, himg,
        (Finset.mem_powersetCard.mp hTpc).2]
    · have hsum_img := Finset.sum_image (f := id) (g := Units.val) (s := S)
        (fun _ _ _ _ h ↦ Units.val_injective h)
      simp only [id_eq, himg] at hsum_img
      exact hsum_img.symm.trans hTsum

/-- Number of `(k - 1)`-element unit supports `S ⊆ Fˣ` of weight-`k` dual codewords with
`c (Sum.inr 0) ≠ 0` and `c (Sum.inr 1) = 0` when `M 0 0 ≠ 0` (`\label{existcodewords}`,
part (1)). -/
theorem card_supports_weight_k_dual_units_left {k : ℕ} (hk2 : 2 ≤ k)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) (hM00 : M 0 0 ≠ 0) :
    Nat.card {S : Finset Fˣ // S.card = k - 1 ∧
      ∃ c ∈ (rothLempelCode (Units.val : Fˣ → F) k M).euclideanDual, hammingNorm c = k ∧
        c (Sum.inr 0) ≠ 0 ∧ c (Sum.inr 1) = 0 ∧ ∀ u, c (Sum.inl u) ≠ 0 ↔ u ∈ S} =
    subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) (k - 1) (M 1 0 / M 0 0) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_filter_units_powerset_sum_eq]
  congr 1; ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, Finset.mem_univ,
    true_and]
  refine and_congr_right fun hS ↦ ?_
  rw [weight_k_dual_inr_left_iff Units.val_injective hk2 hM hS]
  exact and_iff_right hM00

/-- Non-existence of weight-`k` dual codewords with `c (Sum.inr 0) ≠ 0` and `c (Sum.inr 1) = 0`
when `M 0 0 = 0` (`\label{existcodewords}`, part (2)). -/
theorem no_supports_weight_k_dual_units_left {k : ℕ} (hk2 : 2 ≤ k)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) (hM00 : M 0 0 = 0)
    {S : Finset Fˣ} (hScard : S.card = k - 1) :
    ¬ ∃ c ∈ (rothLempelCode (Units.val : Fˣ → F) k M).euclideanDual, hammingNorm c = k ∧
      c (Sum.inr 0) ≠ 0 ∧ c (Sum.inr 1) = 0 ∧ ∀ u, c (Sum.inl u) ≠ 0 ↔ u ∈ S := by
  rw [weight_k_dual_inr_left_iff Units.val_injective hk2 hM hScard]
  exact fun h ↦ h.1 hM00

/-- Number of `(k - 1)`-element unit supports `S ⊆ Fˣ` of weight-`k` dual codewords with
`c (Sum.inr 0) = 0` and `c (Sum.inr 1) ≠ 0` when `M 0 1 ≠ 0` (`\label{existcodewords}`,
part (3)). -/
theorem card_supports_weight_k_dual_units_right {k : ℕ} (hk2 : 2 ≤ k)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) (hM01 : M 0 1 ≠ 0) :
    Nat.card {S : Finset Fˣ // S.card = k - 1 ∧
      ∃ c ∈ (rothLempelCode (Units.val : Fˣ → F) k M).euclideanDual, hammingNorm c = k ∧
        c (Sum.inr 0) = 0 ∧ c (Sum.inr 1) ≠ 0 ∧ ∀ u, c (Sum.inl u) ≠ 0 ↔ u ∈ S} =
    subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) (k - 1) (M 1 1 / M 0 1) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_filter_units_powerset_sum_eq]
  congr 1; ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, Finset.mem_univ,
    true_and]
  refine and_congr_right fun hS ↦ ?_
  rw [weight_k_dual_inr_right_iff Units.val_injective hk2 hM hS]
  exact and_iff_right hM01

/-- Non-existence of weight-`k` dual codewords with `c (Sum.inr 0) = 0` and `c (Sum.inr 1) ≠ 0`
when `M 0 1 = 0` (`\label{existcodewords}`, part (4)). -/
theorem no_supports_weight_k_dual_units_right {k : ℕ} (hk2 : 2 ≤ k)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) (hM01 : M 0 1 = 0)
    {S : Finset Fˣ} (hScard : S.card = k - 1) :
    ¬ ∃ c ∈ (rothLempelCode (Units.val : Fˣ → F) k M).euclideanDual, hammingNorm c = k ∧
      c (Sum.inr 0) = 0 ∧ c (Sum.inr 1) ≠ 0 ∧ ∀ u, c (Sum.inl u) ≠ 0 ↔ u ∈ S := by
  rw [weight_k_dual_inr_right_iff Units.val_injective hk2 hM hScard]
  exact fun h ↦ h.1 hM01

end UnitsDualStructure

/-! ### Exact dual weight-`k` count, NMDS theorem, and boundary MDS classification -/

section UnitsNMDSAndBoundaryMDS

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma weightDistribution_units_dual_k_pos {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 3 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F ≠ 2))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    0 < ((rothLempelCode (Units.val : Fˣ → F) k M).euclideanDual :
      Set (Fˣ ⊕ Fin 2 → F)).weightDistribution k := by
  obtain ⟨hk3, _, hq5⟩ := units_range_bounds hk
  rw [weightDistribution_rothLempelCode_euclideanDual_k_eq Units.val_injective hk3 hM,
    image_val_units_eq_filter_ne_zero]
  have hcol : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0 := by
    by_contra h; push Not at h; rw [Matrix.det_fin_two, h.1, h.2] at hM; simp at hM
  refine Nat.mul_pos (by omega) ?_
  rcases hcol with h00 | h01
  · rw [ite_eq_right h00]
    exact Nat.add_pos_left (Nat.pos_of_ne_zero (subsetSumCount_units_sub_one_ne_zero hk _)) _
  · rw [ite_eq_right h01]
    exact Nat.add_pos_right _ (Nat.pos_of_ne_zero (subsetSumCount_units_sub_one_ne_zero hk _))

private lemma units_dual_k_formula_step {k : ℕ} (hk3 : 3 ≤ k) (hkq : k ≤ Fintype.card F - 1)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    (Fintype.card F : ℤ) *
        (((rothLempelCode (Units.val : Fˣ → F) k M).euclideanDual :
          Set (Fˣ ⊕ Fin 2 → F)).weightDistribution k : ℤ) =
      ((Fintype.card F : ℤ) - 1) *
        ((if M 0 0 = 0 then 0
          else (Fintype.card F : ℤ) *
            (subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) (k - 1) (M 1 0 / M 0 0) : ℤ)) +
         (if M 0 1 = 0 then 0
          else (Fintype.card F : ℤ) *
            (subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) (k - 1) (M 1 1 / M 0 1) : ℤ))) := by
  rw [weightDistribution_rothLempelCode_euclideanDual_k_eq Units.val_injective hk3 hM,
    image_val_units_eq_filter_ne_zero]
  push_cast [show 1 ≤ Fintype.card F by omega]
  split_ifs <;> ring

/-- Exact dual minimum distance `k` over `𝔽_q^*` (`\label{C1dualweight}`, first claim):
For `4 ≤ k ≤ q - 3` with `char(𝔽_q) = 2`, or `3 ≤ k ≤ q - 2` with `char(𝔽_q) ≠ 2`, and
`M ∈ GL_2(𝔽_q)`, `d(RL_k^⊥(𝔽_q^*, M)) = k`. -/
theorem hammingMinDist_rothLempelCode_units_euclideanDual {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 3 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F ≠ 2))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    ((rothLempelCode (Units.val : Fˣ → F) k M).euclideanDual :
      Set (Fˣ ⊕ Fin 2 → F)).hammingMinDist = k := by
  obtain ⟨hk3, hkq, _⟩ := units_range_bounds hk
  have hnmds := isNMDS_rothLempelCode_of_weight_k_dual_pos Units.val_injective hk3
    (by rwa [Fintype.card_units]) hM (weightDistribution_units_dual_k_pos hk hM)
  rw [hnmds.hammingMinDist_euclideanDual_eq,
    finrank_rothLempelCode Units.val_injective (by rwa [Fintype.card_units]) M]

/-- Exact 4-branch / 7-case closed form for `q · A_k^⊥` of `RL_k^⊥(𝔽_q^*, M)`
(`\label{C1dualweight}`, second claim). -/
theorem weightDistribution_rothLempelCode_units_euclideanDual_eq {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 3 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F ≠ 2))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    (Fintype.card F : ℤ) *
        (((rothLempelCode (Units.val : Fˣ → F) k M).euclideanDual :
          Set (Fˣ ⊕ Fin 2 → F)).weightDistribution k : ℤ) =
      if M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0 then
        2 * ((Fintype.card F : ℤ) - 1) * ((Fintype.card F - 1).choose (k - 1) : ℤ) +
          (-1 : ℤ) ^ (k + (k - 1) / ringChar F) * (2 * ((Fintype.card F : ℤ) - 1)) *
            ((Fintype.card F / ringChar F - 1).choose ((k - 1) / ringChar F) : ℤ)
      else if (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
          (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0) then
        2 * ((Fintype.card F : ℤ) - 1) * ((Fintype.card F - 1).choose (k - 1) : ℤ) +
          (-1 : ℤ) ^ (k - 1 + (k - 1) / ringChar F) *
            ((Fintype.card F : ℤ) ^ 2 - 3 * (Fintype.card F : ℤ) + 2) *
            ((Fintype.card F / ringChar F - 1).choose ((k - 1) / ringChar F) : ℤ)
      else if (M 0 0 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 1 = 0) ∨
          (M 0 1 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 0 = 0) then
        ((Fintype.card F : ℤ) - 1) * ((Fintype.card F - 1).choose (k - 1) : ℤ) +
          (-1 : ℤ) ^ (k + (k - 1) / ringChar F) * ((Fintype.card F : ℤ) - 1) *
            ((Fintype.card F / ringChar F - 1).choose ((k - 1) / ringChar F) : ℤ)
      else
        ((Fintype.card F : ℤ) - 1) * ((Fintype.card F - 1).choose (k - 1) : ℤ) +
          (-1 : ℤ) ^ (k - 1 + (k - 1) / ringChar F) * ((Fintype.card F : ℤ) - 1) ^ 2 *
            ((Fintype.card F / ringChar F - 1).choose ((k - 1) / ringChar F) : ℤ) := by
  obtain ⟨hk3, hkq, _⟩ := units_range_bounds hk
  rw [units_dual_k_formula_step hk3 hkq hM]
  have hu1 := subsetSumCount_units_eq (by omega : k - 1 ≤ Fintype.card F - 1) (M 1 0 / M 0 0)
  have hu2 := subsetSumCount_units_eq (by omega : k - 1 ≤ Fintype.card F - 1) (M 1 1 / M 0 1)
  rw [hu1, hu2]
  have hsign_flip :
      (-1 : ℤ) ^ (k - 1 + (k - 1) / ringChar F) = -((-1 : ℤ) ^ (k + (k - 1) / ringChar F)) := by
    rw [show k + (k - 1) / ringChar F = (k - 1 + (k - 1) / ringChar F) + 1 by omega, pow_succ]
    ring
  rcases units_matrix_case_split hM with h1 | ⟨h2, e2⟩ | ⟨h3, e3⟩ | ⟨h4, e4⟩ |
    ⟨h5, e5⟩ | ⟨h6, e6a, e6b⟩ | ⟨h7, e7a, e7b⟩
  · have h00 : M 0 0 ≠ 0 := by intro h; simp [h] at h1
    have h01 : M 0 1 ≠ 0 := by intro h; simp [h] at h1
    have h10 : M 1 0 ≠ 0 := by intro h; simp [h] at h1
    have h11 : M 1 1 ≠ 0 := by intro h; simp [h] at h1
    have hli1 : liWanWeight (M 1 0 / M 0 0) = -1 :=
      liWanWeight_of_ne_zero (div_ne_zero h10 h00)
    have hli2 : liWanWeight (M 1 1 / M 0 1) = -1 :=
      liWanWeight_of_ne_zero (div_ne_zero h11 h01)
    rw [ite_eq_right h00, ite_eq_right h01, ite_eq_left h1, hli1, hli2, hsign_flip]
    ring
  · have h00 : M 0 0 ≠ 0 := by intro h; simp [h] at h2
    have h01 : M 0 1 ≠ 0 := by intro h; simp [h] at h2
    have h10 : M 1 0 ≠ 0 := by intro h; simp [h] at h2
    have hli1 : liWanWeight (M 1 0 / M 0 0) = -1 :=
      liWanWeight_of_ne_zero (div_ne_zero h10 h00)
    have hli2 : liWanWeight (M 1 1 / M 0 1) = (Fintype.card F : ℤ) - 1 := by
      rw [e2, zero_div, liWanWeight_zero]
    have hc1 : ¬ (M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0) := by simp [e2]
    have hc2 : (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0) := Or.inl ⟨h2, e2⟩
    rw [ite_eq_right h00, ite_eq_right h01, ite_eq_right hc1, ite_eq_left hc2, hli1, hli2]
    ring
  · have h00 : M 0 0 ≠ 0 := by intro h; simp [h] at h3
    have h01 : M 0 1 ≠ 0 := by intro h; simp [h] at h3
    have h11 : M 1 1 ≠ 0 := by intro h; simp [h] at h3
    have hli1 : liWanWeight (M 1 0 / M 0 0) = (Fintype.card F : ℤ) - 1 := by
      rw [e3, zero_div, liWanWeight_zero]
    have hli2 : liWanWeight (M 1 1 / M 0 1) = -1 :=
      liWanWeight_of_ne_zero (div_ne_zero h11 h01)
    have hc1 : ¬ (M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0) := by simp [e3]
    have hc2 : (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0) := Or.inr ⟨h3, e3⟩
    rw [ite_eq_right h00, ite_eq_right h01, ite_eq_right hc1, ite_eq_left hc2, hli1, hli2]
    ring
  · have h00 : M 0 0 ≠ 0 := by intro h; simp [h] at h4
    have h10 : M 1 0 ≠ 0 := by intro h; simp [h] at h4
    have hli1 : liWanWeight (M 1 0 / M 0 0) = -1 :=
      liWanWeight_of_ne_zero (div_ne_zero h10 h00)
    have hc1 : ¬ (M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0) := by simp [e4]
    have hc2 : ¬ ((M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0)) := by simp [e4]
    have hc3 : (M 0 0 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 1 = 0) ∨
        (M 0 1 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 0 = 0) := Or.inl ⟨h4, e4⟩
    rw [ite_eq_right h00, ite_eq_left e4, ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc3,
      hli1, hsign_flip]
    ring
  · have h01 : M 0 1 ≠ 0 := by intro h; simp [h] at h5
    have h11 : M 1 1 ≠ 0 := by intro h; simp [h] at h5
    have hli2 : liWanWeight (M 1 1 / M 0 1) = -1 :=
      liWanWeight_of_ne_zero (div_ne_zero h11 h01)
    have hc1 : ¬ (M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0) := by simp [e5]
    have hc2 : ¬ ((M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0)) := by simp [e5]
    have hc3 : (M 0 0 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 1 = 0) ∨
        (M 0 1 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 0 = 0) := Or.inr ⟨h5, e5⟩
    rw [ite_eq_left e5, ite_eq_right h01, ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc3,
      hli2, hsign_flip]
    ring
  · have h01 : M 0 1 ≠ 0 := by intro h; simp [h] at h6
    have hli2 : liWanWeight (M 1 1 / M 0 1) = (Fintype.card F : ℤ) - 1 := by
      rw [e6b, zero_div, liWanWeight_zero]
    have hc1 : ¬ (M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0) := by simp [e6a]
    have hc2 : ¬ ((M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0)) := by simp [e6a]
    have hc3 : ¬ ((M 0 0 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 1 = 0) ∨
        (M 0 1 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 0 = 0)) := by simp [e6b]
    rw [ite_eq_left e6a, ite_eq_right h01, ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3,
      hli2]
    ring
  · have h00 : M 0 0 ≠ 0 := by intro h; simp [h] at h7
    have hli1 : liWanWeight (M 1 0 / M 0 0) = (Fintype.card F : ℤ) - 1 := by
      rw [e7b, zero_div, liWanWeight_zero]
    have hc1 : ¬ (M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0) := by simp [e7a]
    have hc2 : ¬ ((M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0)) := by simp [e7a]
    have hc3 : ¬ ((M 0 0 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 1 = 0) ∨
        (M 0 1 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 0 = 0)) := by simp [e7b]
    rw [ite_eq_right h00, ite_eq_left e7a, ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3,
      hli1]
    ring

/-- Main NMDS theorem over `𝔽_q^*` (`\label{RL1}`, first claim): For `4 ≤ k ≤ q - 3` with
`char(𝔽_q) = 2`, or `3 ≤ k ≤ q - 2` with `char(𝔽_q) ≠ 2`, and `M ∈ GL_2(𝔽_q)`, the Roth-Lempel
code `RL_k(𝔽_q^*, M)` is NMDS with parameters `[q + 1, k, q + 1 - k]_q`. -/
theorem isNMDS_rothLempelCode_units {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 3 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F ≠ 2))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    TauCeti.IsNMDS (rothLempelCode (Units.val : Fˣ → F) k M) := by
  obtain ⟨hk3, hkq, _⟩ := units_range_bounds hk
  exact isNMDS_rothLempelCode_of_weight_k_dual_pos Units.val_injective hk3
    (by rwa [Fintype.card_units]) hM (weightDistribution_units_dual_k_pos hk hM)

/-- Minimum-weight multiplicity `q · A_{q + 1 - k}` of `RL_k(𝔽_q^*, M)` (`\label{RL1}`, second
claim). -/
theorem weightDistribution_min_rothLempelCode_units_eq {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 3 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F ≠ 2))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    (Fintype.card F : ℤ) *
        ((rothLempelCode (Units.val : Fˣ → F) k M :
          Set (Fˣ ⊕ Fin 2 → F)).weightDistribution (Fintype.card F + 1 - k) : ℤ) =
      if M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0 then
        2 * ((Fintype.card F : ℤ) - 1) * ((Fintype.card F - 1).choose (k - 1) : ℤ) +
          (-1 : ℤ) ^ (k + (k - 1) / ringChar F) * (2 * ((Fintype.card F : ℤ) - 1)) *
            ((Fintype.card F / ringChar F - 1).choose ((k - 1) / ringChar F) : ℤ)
      else if (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
          (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0) then
        2 * ((Fintype.card F : ℤ) - 1) * ((Fintype.card F - 1).choose (k - 1) : ℤ) +
          (-1 : ℤ) ^ (k - 1 + (k - 1) / ringChar F) *
            ((Fintype.card F : ℤ) ^ 2 - 3 * (Fintype.card F : ℤ) + 2) *
            ((Fintype.card F / ringChar F - 1).choose ((k - 1) / ringChar F) : ℤ)
      else if (M 0 0 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 1 = 0) ∨
          (M 0 1 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 0 = 0) then
        ((Fintype.card F : ℤ) - 1) * ((Fintype.card F - 1).choose (k - 1) : ℤ) +
          (-1 : ℤ) ^ (k + (k - 1) / ringChar F) * ((Fintype.card F : ℤ) - 1) *
            ((Fintype.card F / ringChar F - 1).choose ((k - 1) / ringChar F) : ℤ)
      else
        ((Fintype.card F : ℤ) - 1) * ((Fintype.card F - 1).choose (k - 1) : ℤ) +
          (-1 : ℤ) ^ (k - 1 + (k - 1) / ringChar F) * ((Fintype.card F : ℤ) - 1) ^ 2 *
            ((Fintype.card F / ringChar F - 1).choose ((k - 1) / ringChar F) : ℤ) := by
  obtain ⟨hk3, hkq, hq5⟩ := units_range_bounds hk
  have hnmds := isNMDS_rothLempelCode_units hk hM
  have hdim := finrank_rothLempelCode (k := k) Units.val_injective
    (by rw [Fintype.card_units]; exact hkq) M
  have hcard : Fintype.card (Fˣ ⊕ Fin 2) = Fintype.card F + 1 := by
    rw [Fintype.card_sum, Fintype.card_units, Fintype.card_fin]
    omega
  have hd : (rothLempelCode (Units.val : Fˣ → F) k M : Set (Fˣ ⊕ Fin 2 → F)).hammingMinDist =
      Fintype.card (Fˣ ⊕ Fin 2) - k := by
    rw [hnmds.hammingMinDist_eq, hdim]
  have hd_dual := hammingMinDist_rothLempelCode_units_euclideanDual hk hM
  have heq := weightDistribution_min_eq_euclideanDual hnmds.ne_bot hnmds.ne_top hdim hd hd_dual
  rw [hcard] at heq
  rw [heq]
  exact weightDistribution_rothLempelCode_units_euclideanDual_eq hk hM

omit [Fintype F] [DecidableEq F] in
private lemma diag_or_antiDiag_iff_col_zero {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    ((M 0 1 = 0 ∧ M 1 0 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0)) ↔
      (M 0 0 * M 1 0 = 0 ∧ M 0 1 * M 1 1 = 0) := by
  rw [Matrix.det_fin_two] at hM
  by_cases h00 : M 0 0 = 0 <;> by_cases h01 : M 0 1 = 0 <;>
    by_cases h10 : M 1 0 = 0 <;> by_cases h11 : M 1 1 = 0
  all_goals simp [h00, h01, h10, h11] at hM ⊢

/-- Sharp boundary MDS characterization over `𝔽_q^*` (`\label{Fq0MDS}`, `M 0 0 * M 1 0 = 0 ∧
M 0 1 * M 1 1 = 0` form): For `3 ≤ k ≤ q - 1` with `(char(𝔽_q) = 2 ∧ k ∈ {3, q - 2, q - 1})` or
`(char(𝔽_q) ≠ 2 ∧ k = q - 1)` and `M ∈ GL_2(𝔽_q)`, `RL_k(𝔽_q^*, M)` is MDS if and only if
`M 0 0 * M 1 0 = 0 ∧ M 0 1 * M 1 1 = 0` (i.e. `M` is diagonal or anti-diagonal). -/
theorem isMDS_rothLempelCode_units_iff_of_boundary {k : ℕ} (hk3 : 3 ≤ k)
    (hkq : k ≤ Fintype.card F - 1)
    (hk : (ringChar F = 2 ∧ (k = 3 ∨ k = Fintype.card F - 2 ∨ k = Fintype.card F - 1)) ∨
      (ringChar F ≠ 2 ∧ k = Fintype.card F - 1))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    TauCeti.IsMDS (rothLempelCode (Units.val : Fˣ → F) k M) ↔
      M 0 0 * M 1 0 = 0 ∧ M 0 1 * M 1 1 = 0 := by
  have hq4 : 4 ≤ Fintype.card F := by omega
  have hk_units : k ≤ Fintype.card Fˣ := by rwa [Fintype.card_units]
  have hwt_formula := weightDistribution_rothLempelCode_euclideanDual_k_eq Units.val_injective
    hk3 hM
  rw [image_val_units_eq_filter_ne_zero] at hwt_formula
  have hzero_count : subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) (k - 1) 0 = 0 :=
    (subsetSumCount_units_zero_eq_zero_iff_of_three_le hk3 hkq).mpr hk
  have h_col_iff : ∀ a₀ a₁ : F,
      (if a₀ = 0 then 0
        else subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) (k - 1) (a₁ / a₀)) = 0 ↔
      a₀ * a₁ = 0 := by
    intro a₀ a₁
    by_cases ha0 : a₀ = 0
    · simp [ha0]
    · simp only [ha0, ↓reduceIte, mul_eq_zero, false_or]
      by_cases ha1 : a₁ = 0
      · subst ha1
        rw [zero_div, hzero_count]
        simp
      · exact iff_of_false
          (subsetSumCount_units_ne_zero_of_ne_zero (by omega) (by omega) (div_ne_zero ha1 ha0)) ha1
  have hwt_zero_iff : ((rothLempelCode (Units.val : Fˣ → F) k M).euclideanDual :
      Set (Fˣ ⊕ Fin 2 → F)).weightDistribution k = 0 ↔
      M 0 0 * M 1 0 = 0 ∧ M 0 1 * M 1 1 = 0 := by
    rw [hwt_formula, Nat.mul_eq_zero]
    have hq1_ne : Fintype.card F - 1 ≠ 0 := by omega
    simp only [hq1_ne, false_or, Nat.add_eq_zero_iff, h_col_iff]
  constructor
  · intro hmds
    by_contra hnot
    have hpos : 0 < ((rothLempelCode (Units.val : Fˣ → F) k M).euclideanDual :
        Set (Fˣ ⊕ Fin 2 → F)).weightDistribution k :=
      Nat.pos_of_ne_zero fun hz ↦ hnot (hwt_zero_iff.mp hz)
    have hnmds := isNMDS_rothLempelCode_of_weight_k_dual_pos Units.val_injective
      hk3 hk_units hM hpos
    exact hnmds.not_isMDS hmds
  · intro hcol
    exact isMDS_rothLempelCode_of_weight_k_dual_eq_zero Units.val_injective
      hk3 hk_units hM (hwt_zero_iff.mpr hcol)

/-- Diagonal / anti-diagonal restatement of `isMDS_rothLempelCode_units_iff_of_boundary`. -/
theorem isMDS_rothLempelCode_units_iff_diag_or_antiDiag_of_boundary {k : ℕ} (hk3 : 3 ≤ k)
    (hkq : k ≤ Fintype.card F - 1)
    (hk : (ringChar F = 2 ∧ (k = 3 ∨ k = Fintype.card F - 2 ∨ k = Fintype.card F - 1)) ∨
      (ringChar F ≠ 2 ∧ k = Fintype.card F - 1))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    TauCeti.IsMDS (rothLempelCode (Units.val : Fˣ → F) k M) ↔
      (M 0 1 = 0 ∧ M 1 0 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0) := by
  rw [diag_or_antiDiag_iff_col_zero hM]
  exact isMDS_rothLempelCode_units_iff_of_boundary hk3 hkq hk hM

/-- Sufficiency direction of `\label{Fq0MDS}`: When `M ∈ GL_2(𝔽_q)` is diagonal or anti-diagonal
(`M 0 0 * M 1 0 = 0 ∧ M 0 1 * M 1 1 = 0`) and `3 ≤ k ≤ q - 1` lies in the boundary set
`(p = 2 ∧ k ∈ {3, q - 2, q - 1})` or `(p ≠ 2 ∧ k = q - 1)`, `RL_k(𝔽_q^*, M)` is MDS. -/
theorem isMDS_rothLempelCode_units_of_diag_or_antiDiag {k : ℕ} (hk3 : 3 ≤ k)
    (hkq : k ≤ Fintype.card F - 1)
    (hk : (ringChar F = 2 ∧ (k = 3 ∨ k = Fintype.card F - 2 ∨ k = Fintype.card F - 1)) ∨
      (ringChar F ≠ 2 ∧ k = Fintype.card F - 1))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0)
    (hdiag : (M 0 1 = 0 ∧ M 1 0 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0)) :
    TauCeti.IsMDS (rothLempelCode (Units.val : Fˣ → F) k M) :=
  (isMDS_rothLempelCode_units_iff_diag_or_antiDiag_of_boundary hk3 hkq hk hM).mpr hdiag

/-- Specialization of `\label{Fq0MDS}` to `M_0 = rothLempelZeroMat F = [[0, 1], [1, 0]]`. -/
theorem isMDS_rothLempelCode_units_rothLempelZeroMat {k : ℕ} (hk3 : 3 ≤ k)
    (hkq : k ≤ Fintype.card F - 1)
    (hk : (ringChar F = 2 ∧ (k = 3 ∨ k = Fintype.card F - 2 ∨ k = Fintype.card F - 1)) ∨
      (ringChar F ≠ 2 ∧ k = Fintype.card F - 1)) :
    TauCeti.IsMDS (rothLempelCode (Units.val : Fˣ → F) k (rothLempelZeroMat F)) := by
  refine isMDS_rothLempelCode_units_of_diag_or_antiDiag hk3 hkq hk ?_ ?_
  · rw [rothLempelZeroMat_def]
    exact (isUnit_det_rothLempelMat 0).ne_zero
  · right
    simp [rothLempelZeroMat_def]

/-- Counterexample to the unguarded matrix hypothesis in `\label{Fq0MDS}`:
Over `ZMod 5` (`q = 5`, `p = 5 ≠ 2`) with `k = 4 = q - 1` and
`M = [[1, 1], [2, 1]] ∈ GL_2(𝔽_5)`, `M.det ≠ 0`, yet `RL_4(𝔽_5^*, M)` is NMDS and hence NOT MDS. -/
theorem errata_corollary3_1_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let M : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 then 1 else if j = 0 then 2 else 1
    M.det ≠ 0 ∧ ¬ TauCeti.IsMDS (rothLempelCode (Units.val : (ZMod 5)ˣ → ZMod 5) 4 M) := by
  intro _ M
  have hM : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    decide
  refine ⟨hM, ?_⟩
  have hcard : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  have hchar : ringChar (ZMod 5) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n 5]
    decide
  rw [isMDS_rothLempelCode_units_iff_of_boundary (by norm_num) (by rw [hcard])
    (Or.inr ⟨hchar, by rw [hcard]⟩) hM]
  decide

end UnitsNMDSAndBoundaryMDS

end Papers.arxiv_2506_19346
