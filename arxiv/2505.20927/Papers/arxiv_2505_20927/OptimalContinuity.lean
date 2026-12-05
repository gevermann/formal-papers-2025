module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Matin Jafarian, Bart De
   Schutter, "Uncertainty Partitioning with Probabilistic Feasibility and Performance Guarantees
   for Chance-Constrained Optimization", arXiv:2505.20927, https://arxiv.org/abs/2505.20927.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20927.PerformanceBounds
public import Papers.arxiv_2505_20927.PolytopeHausdorff

/-!
# Non-Jump Margin and Affine Polyhedral Feasibility Bridges

Formalization of subset-sum non-jump invariance of discrete chance constraints and exact bridges
between general `PiLp q` partition/relaxed feasible sets and affine polyhedral union
decompositions (`arXiv:2505.20927v1`), under standard Lean axioms. Deterministic and probabilistic
continuity intervals continue in `Papers.arxiv_2505_20927.OptimalContinuityBounds`, and
counterexamples and intended-domain witnesses appear in
`Papers.arxiv_2505_20927.OptimalContinuityCounterexamples`.

## Main declarations

- `Papers.arxiv_2505_20927.nonJumpMargin`,
  `Papers.arxiv_2505_20927.lt_nonJumpMargin_iff`,
  `Papers.arxiv_2505_20927.nonJumpMargin_pos_iff`,
  `Papers.arxiv_2505_20927.lt_nonJumpMargin_iff_ssubset_and_one`,
  `Papers.arxiv_2505_20927.nonJumpMargin_empirical_gt_of_maxSubsetProbError_le`:
  subset-sum non-jump margin across all `J : Finset (Fin K)` and propagation from true to empirical
  cell probabilities.
- `Papers.arxiv_2505_20927.relaxedFeasibleSet_eq_of_no_subsetSum_in_Ioc`,
  `Papers.arxiv_2505_20927.relaxedFeasibleSet_sub_eq_add`,
  `Papers.arxiv_2505_20927.relaxedOptVal_sub_eq_add`,
  `Papers.arxiv_2505_20927.multiRelaxedFeasibleSet_sub_eq_add`,
  `Papers.arxiv_2505_20927.multiRelaxedOptVal_sub_eq_add`,
  `Papers.arxiv_2505_20927.partitionFeasibleSet_sub_eq_self`,
  `Papers.arxiv_2505_20927.affinePPFeasibleSet_sub_eq_self`,
  `Papers.arxiv_2505_20927.affineRPFeasibleSet_sub_eq_add`:
  right-continuous step constancy and two-sided `ε ± δ` invariance under the non-jump condition.
- `Papers.arxiv_2505_20927.piLpCellImage`,
  `Papers.arxiv_2505_20927.affinePiLpRowConstraint`,
  `Papers.arxiv_2505_20927.affinePiLpRelaxation`,
  `Papers.arxiv_2505_20927.isMultiRelaxationBound_affinePiLp`,
  `Papers.arxiv_2505_20927.partitionFeasibleSet_affinePiLp_eq`,
  `Papers.arxiv_2505_20927.multiRelaxedFeasibleSet_affinePiLp_eq`,
  `Papers.arxiv_2505_20927.ModePieceIndex`,
  `Papers.arxiv_2505_20927.activeModePieces`,
  `Papers.arxiv_2505_20927.isClosed_affinePPFeasibleSet`,
  `Papers.arxiv_2505_20927.isClosed_affineRPFeasibleSet`,
  `Papers.arxiv_2505_20927.singleMode_affinePP_eq_biUnion`,
  `Papers.arxiv_2505_20927.singleMode_affineRP_eq_biUnion`,
  `Papers.arxiv_2505_20927.hausdorffDist_affine_stacked_le`,
  `Papers.arxiv_2505_20927.hausdorffDist_affine_singleMode_uniform_le`,
  `Papers.arxiv_2505_20927.hausdorffDist_affine_singleMode_general_le`:
  exact bridges between `PiLp q` chance-constrained programs and affine polyhedral pieces.

## Source correspondence

- `root.tex`:
  - Section IV.C & Appendix F, Lemma 6 (`\label{lemma:optimality_hdist}`,
    `\eqref{lemma:feas_set_jump:assum}`–`\eqref{lemma:feas_set_jump:delta_interval}`, pp. 5–6,
    11–12): `nonJumpMargin`, `relaxedFeasibleSet_eq_of_no_subsetSum_in_Ioc`,
    `relaxedFeasibleSet_sub_eq_add`, `affineRPFeasibleSet_sub_eq_add`.

## Formalization notes

Documents and implements the all-subset non-jump margin (`J ⊆ Finset.univ`, matching the `2^K`
subsets of Appendix F, where `\subset` in
`\eqref{lemma:feas_set_jump:assum}`–`\eqref{lemma:feas_set_jump:delta_interval}` must be read
non-strictly) and mode-selection polyhedral bridges (`ModePieceIndex`) referenced by
`Papers.arxiv_2505_20927.OptimalContinuityBounds` and
`Papers.arxiv_2505_20927.OptimalContinuityCounterexamples`.
-/

@[expose] public section

noncomputable section

open Bornology Function MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2505_20927

/-! ### 1. Subset-sum non-jump margin and risk-perturbation invariance -/

section NonJumpMargin

/-- Minimum distance `min_{J ⊆ Fin K} |ε - ∑_{j ∈ J} hp j|` from the risk parameter `ε` to all `2^K`
subset sums of the cell weights `hp`. -/
def nonJumpMargin {K : ℕ} (hp : Fin K → ℝ) (ε : ℝ) : ℝ :=
  (Finset.univ : Finset (Finset (Fin K))).inf' Finset.univ_nonempty
    (fun J ↦ |ε - ∑ j ∈ J, hp j|)

/-- Definitional unfolding of `nonJumpMargin`. -/
theorem nonJumpMargin_def {K : ℕ} (hp : Fin K → ℝ) (ε : ℝ) :
    nonJumpMargin hp ε =
      (Finset.univ : Finset (Finset (Fin K))).inf' Finset.univ_nonempty
        (fun J ↦ |ε - ∑ j ∈ J, hp j|) := rfl

/-- `nonJumpMargin hp ε` is nonnegative. -/
theorem nonJumpMargin_nonneg {K : ℕ} (hp : Fin K → ℝ) (ε : ℝ) : 0 ≤ nonJumpMargin hp ε :=
  (Finset.le_inf'_iff _ _).mpr fun _ _ ↦ abs_nonneg _

/-- `nonJumpMargin hp ε` bounds `|ε - ∑ j ∈ J, hp j|` below for every `J : Finset (Fin K)`. -/
theorem nonJumpMargin_le {K : ℕ} (hp : Fin K → ℝ) (ε : ℝ) (J : Finset (Fin K)) :
    nonJumpMargin hp ε ≤ |ε - ∑ j ∈ J, hp j| :=
  Finset.inf'_le _ (Finset.mem_univ J)

/-- `δ < nonJumpMargin hp ε` iff `δ < |ε - ∑ j ∈ J, hp j|` for every `J : Finset (Fin K)`. -/
@[simp, grind =]
theorem lt_nonJumpMargin_iff {K : ℕ} {hp : Fin K → ℝ} {ε δ : ℝ} :
    δ < nonJumpMargin hp ε ↔ ∀ J : Finset (Fin K), δ < |ε - ∑ j ∈ J, hp j| := by
  simp [nonJumpMargin_def, Finset.lt_inf'_iff]

/-- `0 < nonJumpMargin hp ε` iff `ε` avoids all subset sums `∑ j ∈ J, hp j`. -/
theorem nonJumpMargin_pos_iff {K : ℕ} {hp : Fin K → ℝ} {ε : ℝ} :
    0 < nonJumpMargin hp ε ↔ ∀ J : Finset (Fin K), ε ≠ ∑ j ∈ J, hp j := by
  simp only [lt_nonJumpMargin_iff, abs_pos, sub_ne_zero]

/-- Evaluating at `J = ∅` gives `nonJumpMargin hp ε ≤ |ε|`. -/
theorem nonJumpMargin_le_abs {K : ℕ} (hp : Fin K → ℝ) (ε : ℝ) : nonJumpMargin hp ε ≤ |ε| := by
  simpa using nonJumpMargin_le hp ε ∅

/-- When `0 ≤ ε` and `δ < nonJumpMargin hp ε`, automatically `δ < ε`. -/
theorem lt_eps_of_lt_nonJumpMargin {K : ℕ} {hp : Fin K → ℝ} {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : δ < nonJumpMargin hp ε) : δ < ε :=
  hδ.trans_le ((nonJumpMargin_le_abs hp ε).trans_eq (abs_of_nonneg hε))

/-- When `∑ j, hp j = 1`, evaluating at `J = Finset.univ` gives `nonJumpMargin hp ε ≤ |ε - 1|`. -/
theorem nonJumpMargin_le_abs_sub_one {K : ℕ} {hp : Fin K → ℝ} (hsum : ∑ j : Fin K, hp j = 1)
    (ε : ℝ) : nonJumpMargin hp ε ≤ |ε - 1| := by
  simpa [hsum] using nonJumpMargin_le hp ε Finset.univ

/-- Decomposition of `δ < nonJumpMargin hp ε` into `δ < |ε - 1|` and the strict-subset condition
`∀ J ⊂ Finset.univ, δ < |ε - ∑ j ∈ J, hp j|` when `∑ j, hp j = 1`. -/
theorem lt_nonJumpMargin_iff_ssubset_and_one {K : ℕ} {hp : Fin K → ℝ}
    (hsum : ∑ j : Fin K, hp j = 1) {ε δ : ℝ} :
    δ < nonJumpMargin hp ε ↔
      δ < |ε - 1| ∧ ∀ J : Finset (Fin K), J ⊂ Finset.univ → δ < |ε - ∑ j ∈ J, hp j| := by
  rw [lt_nonJumpMargin_iff]
  refine ⟨fun h ↦ ⟨by simpa [hsum] using h Finset.univ, fun J _ ↦ h J⟩, fun ⟨hone, hss⟩ J ↦ ?_⟩
  by_cases hJ : J = Finset.univ
  · subst hJ; simpa [hsum] using hone
  · exact hss J (Finset.ssubset_univ_iff.mpr hJ)

/-- **True-to-empirical non-jump propagation**: if
`2 * δ < nonJumpMargin (fun j ↦ P.real (Dcell j)) ε` and `maxSubsetProbError P Dcell θs ≤ δ`,
then `δ < nonJumpMargin (empiricalCellProb Dcell θs) ε`. -/
theorem nonJumpMargin_empirical_gt_of_maxSubsetProbError_le {N K : ℕ} {Y : Type*}
    [MeasurableSpace Y] (P : Measure Y) (Dcell : Fin K → Set Y) {θs : Fin N → Y} {ε δ : ℝ}
    (hmargin : 2 * δ < nonJumpMargin (fun j ↦ P.real (Dcell j)) ε)
    (herr : maxSubsetProbError P Dcell θs ≤ δ) :
    δ < nonJumpMargin (empiricalCellProb Dcell θs) ε := by
  rw [lt_nonJumpMargin_iff] at hmargin ⊢; intro J
  have htrue := hmargin J
  have hdiff := (maxSubsetProbError_le_iff P Dcell θs δ).mp herr J
  rw [Finset.sum_sub_distrib] at hdiff
  have htri := abs_sub_le ε (∑ j ∈ J, empiricalCellProb Dcell θs j) (∑ j ∈ J, P.real (Dcell j))
  rw [abs_sub_comm (∑ j ∈ J, empiricalCellProb Dcell θs j)] at htri; linarith

/-- Complement identity `1 - ε' ≤ ∑ j ∈ Jx, hp j ↔ ∑ j ∈ Jxᶜ, hp j ≤ ε'` when `∑ j, hp j = 1`. -/
theorem one_sub_le_sum_iff_sum_compl_le {K : ℕ} {hp : Fin K → ℝ} (hsum : ∑ j : Fin K, hp j = 1)
    (Jx : Finset (Fin K)) (ε' : ℝ) : 1 - ε' ≤ ∑ j ∈ Jx, hp j ↔ ∑ j ∈ Jxᶜ, hp j ≤ ε' := by
  have hcompl := (Finset.sum_add_sum_compl Jx hp).trans hsum
  constructor <;> intro h <;> linarith

/-- If `∑ j, hp j = 1`, `ε₁ ≤ ε₂`, and no subset sum of `hp` lies in `Set.Ioc ε₁ ε₂`, then
`1 - ε₁ ≤ ∑ j ∈ Jx, hp j ↔ 1 - ε₂ ≤ ∑ j ∈ Jx, hp j` for every `Jx : Finset (Fin K)`. -/
theorem subsetSum_ge_one_sub_iff_of_no_jump {K : ℕ} {hp : Fin K → ℝ}
    (hsum : ∑ j : Fin K, hp j = 1) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hno : ∀ J : Finset (Fin K), ∑ j ∈ J, hp j ∉ Set.Ioc ε₁ ε₂) (Jx : Finset (Fin K)) :
    1 - ε₁ ≤ ∑ j ∈ Jx, hp j ↔ 1 - ε₂ ≤ ∑ j ∈ Jx, hp j := by
  rw [one_sub_le_sum_iff_sum_compl_le hsum, one_sub_le_sum_iff_sum_compl_le hsum]
  refine ⟨fun h ↦ h.trans hε, fun h ↦ ?_⟩
  by_contra hnot; exact hno Jxᶜ ⟨lt_of_not_ge hnot, h⟩

/-- Right-continuous interval constancy of `relaxedFeasibleSet` across `[ε₁, ε₂]` when `(ε₁, ε₂]`
contains no subset sum of `hp` (`∑ j, hp j = 1`). -/
theorem relaxedFeasibleSet_eq_of_no_subsetSum_in_Ioc {K Z : ℕ} {X Y : Type*}
    (𝒳 : Set X) (htheta : Fin K → Y) {hp : Fin K → ℝ} (hsum : ∑ j : Fin K, hp j = 1)
    (g : Fin Z → X → Y → ℝ) (γ : Fin K → Fin Z → X → Y → ℝ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (hno : ∀ J : Finset (Fin K), ∑ j ∈ J, hp j ∉ Set.Ioc ε₁ ε₂) :
    relaxedFeasibleSet 𝒳 htheta hp g γ ε₁ = relaxedFeasibleSet 𝒳 htheta hp g γ ε₂ := by
  classical
  ext x; simp only [mem_relaxedFeasibleSet_iff, ← Finset.sum_filter]
  exact and_congr_right fun _ ↦ subsetSum_ge_one_sub_iff_of_no_jump hsum hε hno _

/-- Right-continuous interval constancy of `affineRPFeasibleSet` when `(ε₁, ε₂]` contains no subset
sum of `hp` (`∑ j, hp j = 1`). -/
theorem affineRPFeasibleSet_eq_of_no_subsetSum_in_Ioc {K Z n_c n_x n_θ : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    {hp : Fin K → ℝ} (hsum : ∑ j : Fin K, hp j = 1)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (hno : ∀ J : Finset (Fin K), ∑ j ∈ J, hp j ∉ Set.Ioc ε₁ ε₂) :
    affineRPFeasibleSet 𝒳 Dcell C D b htheta hp ε₁ =
      affineRPFeasibleSet 𝒳 Dcell C D b htheta hp ε₂ := by
  classical
  ext x; simp only [mem_affineRPFeasibleSet_iff, ← Finset.sum_filter]
  exact and_congr_right fun _ ↦ subsetSum_ge_one_sub_iff_of_no_jump hsum hε hno _

private lemma no_subsetSum_in_Icc_of_lt_nonJumpMargin {K : ℕ} {hp : Fin K → ℝ} {ε δ : ℝ}
    (hδ : δ < nonJumpMargin hp ε) (J : Finset (Fin K)) :
    ∑ j ∈ J, hp j ∉ Set.Icc (ε - δ) (ε + δ) := by
  rintro ⟨h1, h2⟩
  have hlt := lt_nonJumpMargin_iff.mp hδ J
  have habs : |ε - ∑ j ∈ J, hp j| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- Under `∑ j, hp j = 1`, `0 ≤ δ`, and `δ < nonJumpMargin hp ε`, the threshold condition
`1 - ε' ≤ ∑ j ∈ Jx, hp j` coincides at `ε' = ε - δ`, `ε' = ε`, and `ε' = ε + δ`. -/
theorem subsetSum_ge_one_sub_invariance {K : ℕ} {hp : Fin K → ℝ} (hsum : ∑ j : Fin K, hp j = 1)
    {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < nonJumpMargin hp ε) (Jx : Finset (Fin K)) :
    ((1 - (ε - δ) ≤ ∑ j ∈ Jx, hp j) ↔ (1 - ε ≤ ∑ j ∈ Jx, hp j)) ∧
      ((1 - (ε - δ) ≤ ∑ j ∈ Jx, hp j) ↔ (1 - (ε + δ) ≤ ∑ j ∈ Jx, hp j)) :=
  ⟨subsetSum_ge_one_sub_iff_of_no_jump hsum (by linarith) (fun J hJ ↦
      no_subsetSum_in_Icc_of_lt_nonJumpMargin hδ J ⟨hJ.1.le, hJ.2.trans (by linarith)⟩) Jx,
    subsetSum_ge_one_sub_iff_of_no_jump hsum (by linarith) (fun J hJ ↦
      no_subsetSum_in_Icc_of_lt_nonJumpMargin hδ J ⟨hJ.1.le, hJ.2⟩) Jx⟩

/-- **Non-jump invariance of `relaxedFeasibleSet`** between `ε - δ` and `ε + δ`. -/
theorem relaxedFeasibleSet_sub_eq_add {K Z : ℕ} {X Y : Type*}
    (𝒳 : Set X) (htheta : Fin K → Y) {hp : Fin K → ℝ} (hsum : ∑ j : Fin K, hp j = 1)
    (g : Fin Z → X → Y → ℝ) (γ : Fin K → Fin Z → X → Y → ℝ)
    {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < nonJumpMargin hp ε) :
    relaxedFeasibleSet 𝒳 htheta hp g γ (ε - δ) = relaxedFeasibleSet 𝒳 htheta hp g γ (ε + δ) :=
  relaxedFeasibleSet_eq_of_no_subsetSum_in_Ioc 𝒳 htheta hsum g γ (by linarith) fun J hJ ↦
    no_subsetSum_in_Icc_of_lt_nonJumpMargin hδ J ⟨hJ.1.le, hJ.2⟩

/-- Non-jump invariance of `relaxedOptVal` between `ε - δ` and `ε + δ`. -/
theorem relaxedOptVal_sub_eq_add {K Z : ℕ} {X Y : Type*}
    (𝒳 : Set X) {hp : Fin K → ℝ} (hsum : ∑ j : Fin K, hp j = 1) (htheta : Fin K → Y)
    (J : X → Y → ℝ) (g : Fin Z → X → Y → ℝ) (γ : Fin K → Fin Z → X → Y → ℝ)
    {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < nonJumpMargin hp ε) :
    relaxedOptVal 𝒳 hp htheta J g γ (ε - δ) = relaxedOptVal 𝒳 hp htheta J g γ (ε + δ) := by
  rw [relaxedOptVal_def, relaxedOptVal_def, relaxedFeasibleSet_sub_eq_add 𝒳 htheta hsum g γ hδ0 hδ]

/-- Non-jump invariance of `multiRelaxedFeasibleSet` between `ε - δ` and `ε + δ`. -/
theorem multiRelaxedFeasibleSet_sub_eq_add {K Z : ℕ} {L : Fin Z → ℕ} {X Y : Type*}
    (𝒳 : Set X) (htheta : Fin K → Y) {hp : Fin K → ℝ} (hsum : ∑ j : Fin K, hp j = 1)
    (gm : ∀ h : Fin Z, Fin (L h) → X → Y → ℝ)
    (γm : ∀ (_ : Fin K) (h : Fin Z), Fin (L h) → X → Y → ℝ)
    {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < nonJumpMargin hp ε) :
    multiRelaxedFeasibleSet 𝒳 htheta hp gm γm (ε - δ) =
      multiRelaxedFeasibleSet 𝒳 htheta hp gm γm (ε + δ) := by
  classical
  ext x; simp only [mem_multiRelaxedFeasibleSet_iff, ← Finset.sum_filter]
  exact and_congr_right fun _ ↦ (subsetSum_ge_one_sub_invariance hsum hδ0 hδ _).2

/-- Non-jump invariance of `multiRelaxedOptVal` between `ε - δ` and `ε + δ`. -/
theorem multiRelaxedOptVal_sub_eq_add {K Z : ℕ} {L : Fin Z → ℕ} {X Y : Type*}
    (𝒳 : Set X) {hp : Fin K → ℝ} (hsum : ∑ j : Fin K, hp j = 1) (htheta : Fin K → Y)
    (J : X → Y → ℝ) (gm : ∀ h : Fin Z, Fin (L h) → X → Y → ℝ)
    (γm : ∀ (_ : Fin K) (h : Fin Z), Fin (L h) → X → Y → ℝ)
    {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < nonJumpMargin hp ε) :
    multiRelaxedOptVal 𝒳 hp htheta J gm γm (ε - δ) =
      multiRelaxedOptVal 𝒳 hp htheta J gm γm (ε + δ) :=
  congrArg (fun S ↦ sInf (partitionObj hp htheta J '' S))
    (multiRelaxedFeasibleSet_sub_eq_add 𝒳 htheta hsum gm γm hδ0 hδ)

/-- Non-jump invariance of `partitionFeasibleSet` between `ε - δ` and `ε`. -/
theorem partitionFeasibleSet_sub_eq_self {K Z : ℕ} {X Y : Type*}
    (𝒳 : Set X) (Dcell : Fin K → Set Y) {hp : Fin K → ℝ} (hsum : ∑ j : Fin K, hp j = 1)
    (g : Fin Z → X → Y → ℝ) {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < nonJumpMargin hp ε) :
    partitionFeasibleSet 𝒳 Dcell hp g (ε - δ) = partitionFeasibleSet 𝒳 Dcell hp g ε := by
  classical
  ext x; simp only [mem_partitionFeasibleSet_iff, ← Finset.sum_filter]
  exact and_congr_right fun _ ↦ (subsetSum_ge_one_sub_invariance hsum hδ0 hδ _).1

/-- Non-jump invariance of `affinePPFeasibleSet` between `ε - δ` and `ε`. -/
theorem affinePPFeasibleSet_sub_eq_self {K Z n_c n_x n_θ : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    {hp : Fin K → ℝ} (hsum : ∑ j : Fin K, hp j = 1)
    {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < nonJumpMargin hp ε) :
    affinePPFeasibleSet 𝒳 Dcell C D b htheta hp (ε - δ) =
      affinePPFeasibleSet 𝒳 Dcell C D b htheta hp ε := by
  classical
  ext x; simp only [mem_affinePPFeasibleSet_iff, ← Finset.sum_filter]
  exact and_congr_right fun _ ↦ (subsetSum_ge_one_sub_invariance hsum hδ0 hδ _).1

/-- Non-jump invariance of `affineRPFeasibleSet` between `ε - δ` and `ε`. -/
theorem affineRPFeasibleSet_sub_eq_self {K Z n_c n_x n_θ : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    {hp : Fin K → ℝ} (hsum : ∑ j : Fin K, hp j = 1)
    {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < nonJumpMargin hp ε) :
    affineRPFeasibleSet 𝒳 Dcell C D b htheta hp (ε - δ) =
      affineRPFeasibleSet 𝒳 Dcell C D b htheta hp ε :=
  affineRPFeasibleSet_eq_of_no_subsetSum_in_Ioc 𝒳 Dcell C D b htheta hsum (by linarith) fun J hJ ↦
    no_subsetSum_in_Icc_of_lt_nonJumpMargin hδ J ⟨hJ.1.le, hJ.2.trans (by linarith)⟩

/-- Non-jump invariance of `affineRPFeasibleSet` between `ε - δ` and `ε + δ`. -/
theorem affineRPFeasibleSet_sub_eq_add {K Z n_c n_x n_θ : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    {hp : Fin K → ℝ} (hsum : ∑ j : Fin K, hp j = 1)
    {ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < nonJumpMargin hp ε) :
    affineRPFeasibleSet 𝒳 Dcell C D b htheta hp (ε - δ) =
      affineRPFeasibleSet 𝒳 Dcell C D b htheta hp (ε + δ) :=
  affineRPFeasibleSet_eq_of_no_subsetSum_in_Ioc 𝒳 Dcell C D b htheta hsum (by linarith) fun J hJ ↦
    no_subsetSum_in_Icc_of_lt_nonJumpMargin hδ J ⟨hJ.1.le, hJ.2⟩

end NonJumpMargin

/-! ### 2. Bridges between chance/partition programs and affine polyhedral pieces -/

section AffinePolyhedralBridges

/-- Coordinate image `WithLp.ofLp '' Dcell j` of a `PiLp q` uncertainty cell in `Fin n_θ → ℝ`. -/
def piLpCellImage {K n_θ : ℕ} {q : ℝ≥0∞}
    (Dcell : Fin K → Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))) (j : Fin K) : Set (Fin n_θ → ℝ) :=
  WithLp.ofLp '' Dcell j

/-- Definitional unfolding of `piLpCellImage`. -/
theorem piLpCellImage_def {K n_θ : ℕ} {q : ℝ≥0∞}
    (Dcell : Fin K → Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))) (j : Fin K) :
    piLpCellImage Dcell j = WithLp.ofLp '' Dcell j := rfl

/-- Boundedness of `Dcell j` in `PiLp q` implies boundedness of `piLpCellImage Dcell j`. -/
theorem isBounded_piLpCellImage {K n_θ : ℕ} {q : ℝ≥0∞}
    {Dcell : Fin K → Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))} {j : Fin K}
    (hbdd : IsBounded (Dcell j)) : IsBounded (piLpCellImage Dcell j) :=
  Bornology.isBounded_induced.mp hbdd

/-- Nonemptiness of `Dcell j` transfers to `piLpCellImage Dcell j`. -/
theorem nonempty_piLpCellImage {K n_θ : ℕ} {q : ℝ≥0∞}
    {Dcell : Fin K → Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))} {j : Fin K}
    (hne : (Dcell j).Nonempty) : (piLpCellImage Dcell j).Nonempty :=
  hne.image WithLp.ofLp

/-- Rowwise affine branch constraint `(C_h x + D_h θ + b_h)_l` on `PiLp q (fun _ : Fin n_θ ↦ ℝ)`. -/
def affinePiLpRowConstraint {Z n_c n_x n_θ : ℕ} {q : ℝ≥0∞}
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (h : Fin Z) (l : Fin n_c)
    (x : EuclideanSpace ℝ (Fin n_x)) (θ : PiLp q (fun _ : Fin n_θ ↦ ℝ)) : ℝ :=
  affineBranchVec C D b h x θ.ofLp l

/-- Evaluation of `affinePiLpRowConstraint`. -/
@[simp]
theorem affinePiLpRowConstraint_apply {Z n_c n_x n_θ : ℕ} {q : ℝ≥0∞}
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (h : Fin Z) (l : Fin n_c)
    (x : EuclideanSpace ℝ (Fin n_x)) (θ : PiLp q (fun _ : Fin n_θ ↦ ℝ)) :
    affinePiLpRowConstraint C D b h l x θ = affineBranchVec C D b h x θ.ofLp l := rfl

/-- Constant-in-`(x, θ)` rowwise relaxation wrapper matching `IsMultiRelaxationBound` on `PiLp q`.
-/
def affinePiLpRelaxation {K Z n_c n_x n_θ : ℕ} {q : ℝ≥0∞}
    (Dcell : Fin K → Set (PiLp q (fun _ : Fin n_θ ↦ ℝ)))
    (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (htheta : Fin K → PiLp q (fun _ : Fin n_θ ↦ ℝ))
    (j : Fin K) (h : Fin Z) (l : Fin n_c)
    (_x : EuclideanSpace ℝ (Fin n_x)) (_θ : PiLp q (fun _ : Fin n_θ ↦ ℝ)) : ℝ :=
  affineRelaxation (piLpCellImage Dcell) D (fun k ↦ (htheta k).ofLp) j h l

/-- When `htheta j ∈ Dcell j` and `Dcell j` is bounded for each `j`, `affinePiLpRelaxation`
satisfies `IsMultiRelaxationBound`. -/
theorem isMultiRelaxationBound_affinePiLp {K Z n_c n_x n_θ : ℕ} {q : ℝ≥0∞}
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x)))
    {Dcell : Fin K → Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))}
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) {htheta : Fin K → PiLp q (fun _ : Fin n_θ ↦ ℝ)}
    (hmem : ∀ j : Fin K, htheta j ∈ Dcell j) (hbdd : ∀ j : Fin K, IsBounded (Dcell j)) :
    IsMultiRelaxationBound 𝒳 Dcell (affinePiLpRowConstraint C D b) htheta
      (affinePiLpRelaxation Dcell D htheta) :=
  ⟨fun j h l _ _ ↦ affineRelaxation_nonneg (mem_image_of_mem WithLp.ofLp (hmem j))
      (isBounded_piLpCellImage (hbdd j)) h l,
   fun j h l x _ _ hθ ↦ affineBranchVec_sub_le_affineRelaxation C D b (fun k ↦ (htheta k).ofLp)
      (isBounded_piLpCellImage (hbdd j)) h x (mem_image_of_mem WithLp.ofLp hθ) l⟩

/-- Exact identity between `partitionFeasibleSet` on `PiLp q` with `maxConstraint` and
`affinePPFeasibleSet` when all cells `Dcell j` are nonempty and bounded. -/
theorem partitionFeasibleSet_affinePiLp_eq {K Z n_c n_x n_θ : ℕ} [NeZero n_c] {q : ℝ≥0∞}
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x)))
    {Dcell : Fin K → Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))}
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → PiLp q (fun _ : Fin n_θ ↦ ℝ))
    (hp : Fin K → ℝ) (ε : ℝ)
    (hne : ∀ j : Fin K, (Dcell j).Nonempty) (hbdd : ∀ j : Fin K, IsBounded (Dcell j)) :
    partitionFeasibleSet 𝒳 Dcell hp (fun h ↦ maxConstraint (affinePiLpRowConstraint C D b h)) ε =
      affinePPFeasibleSet 𝒳 (piLpCellImage Dcell) C D b (fun k ↦ (htheta k).ofLp) hp ε := by
  classical
  ext x; rw [mem_partitionFeasibleSet_iff, mem_affinePPFeasibleSet_iff]
  refine and_congr_right fun _ ↦ ?_
  have hcell (j : Fin K) :
      IsCellRobustSatisfied Dcell (fun h ↦ maxConstraint (affinePiLpRowConstraint C D b h)) x j ↔
        ∃ h : Fin Z, C h *ᵥ x.ofLp + D h *ᵥ (htheta j).ofLp + b h ≤
          -affineTightening (piLpCellImage Dcell) D (fun k ↦ (htheta k).ofLp) j h := by
    rw [isCellRobustSatisfied_maxConstraint_iff]
    refine exists_congr fun h ↦ ?_
    rw [← forall_affineBranchVec_le_zero_iff C D b (fun k ↦ (htheta k).ofLp)
      (nonempty_piLpCellImage (hne j)) (isBounded_piLpCellImage (hbdd j)) h x]
    simp [piLpCellImage, affinePiLpRowConstraint, Pi.le_def]
  simp only [hcell]

/-- Exact identity between `multiRelaxedFeasibleSet` on `PiLp q` and `affineRPFeasibleSet`. -/
theorem multiRelaxedFeasibleSet_affinePiLp_eq {K Z n_c n_x n_θ : ℕ} {q : ℝ≥0∞}
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x)))
    (Dcell : Fin K → Set (PiLp q (fun _ : Fin n_θ ↦ ℝ)))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → PiLp q (fun _ : Fin n_θ ↦ ℝ))
    (hp : Fin K → ℝ) (ε : ℝ) :
    multiRelaxedFeasibleSet 𝒳 htheta hp (affinePiLpRowConstraint C D b)
        (affinePiLpRelaxation Dcell D htheta) ε =
      affineRPFeasibleSet 𝒳 (piLpCellImage Dcell) C D b (fun k ↦ (htheta k).ofLp) hp ε := by
  classical
  ext x; rw [mem_multiRelaxedFeasibleSet_iff, mem_affineRPFeasibleSet_iff]
  refine and_congr_right fun _ ↦ ?_
  have hsum : (∑ j : Fin K, if ∃ h, ∀ l : Fin n_c,
        affinePiLpRowConstraint C D b h l x (htheta j) ≤
          affinePiLpRelaxation Dcell D htheta j h l x (htheta j) then hp j else 0) =
      ∑ j : Fin K, if ∃ h, C h *ᵥ x.ofLp + D h *ᵥ (htheta j).ofLp + b h ≤
        affineRelaxation (piLpCellImage Dcell) D (fun k ↦ (htheta k).ofLp) j h then hp j
        else 0 :=
    Finset.sum_congr rfl fun j _ ↦ if_congr (exists_congr fun _ ↦ Iff.rfl) rfl rfl
  rw [hsum]

/-- Raw `Fin n_θ → ℝ` bridge between `partitionFeasibleSet` with `affineBranchScalar` and
`affinePPFeasibleSet`. -/
theorem partitionFeasibleSet_affineBranchScalar_eq {K Z n_c n_x n_θ : ℕ} [NeZero n_c]
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) {Dcell : Fin K → Set (Fin n_θ → ℝ)}
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ) (hp : Fin K → ℝ) (ε : ℝ)
    (hne : ∀ j : Fin K, (Dcell j).Nonempty) (hbdd : ∀ j : Fin K, IsBounded (Dcell j)) :
    partitionFeasibleSet 𝒳 Dcell hp (fun h ↦ affineBranchScalar C D b h) ε =
      affinePPFeasibleSet 𝒳 Dcell C D b htheta hp ε := by
  classical
  ext x; rw [mem_partitionFeasibleSet_iff, mem_affinePPFeasibleSet_iff]
  simp only [isCellRobustSatisfied_def, affineBranchScalar_le_zero_iff,
    forall_affineBranchVec_le_zero_iff C D b htheta (hne _) (hbdd _)]

/-- Disjunctive mode-selection piece index `(J, h_sel)` where `J : Finset (Fin K)` is a subset of
cells and `h_sel : J → Fin Z` selects an active branch on each `j ∈ J`. -/
abbrev ModePieceIndex (K Z : ℕ) := (J : Finset (Fin K)) × (J → Fin Z)

/-- Active mode-selection pieces at risk tolerance `ε` (`1 - ε ≤ ∑ j ∈ k.1, hp j`). -/
def activeModePieces {K Z : ℕ} (hp : Fin K → ℝ) (ε : ℝ) : Finset (ModePieceIndex K Z) := by
  classical exact Finset.univ.filter fun k ↦ 1 - ε ≤ ∑ j ∈ k.1, hp j

/-- Membership characterization for `activeModePieces`. -/
@[simp, grind =]
theorem mem_activeModePieces_iff {K Z : ℕ} {hp : Fin K → ℝ} {ε : ℝ} {k : ModePieceIndex K Z} :
    k ∈ activeModePieces hp ε ↔ 1 - ε ≤ ∑ j ∈ k.1, hp j := by
  classical simp [activeModePieces]

/-- Under `[NeZero Z]`, `0 ≤ ε`, and `∑ j, hp j = 1`, `activeModePieces hp ε` is nonempty. -/
theorem activeModePieces_nonempty {K Z : ℕ} [NeZero Z] {hp : Fin K → ℝ}
    (hsum : ∑ j : Fin K, hp j = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (activeModePieces (Z := Z) hp ε).Nonempty :=
  ⟨⟨Finset.univ, fun _ ↦ 0⟩, mem_activeModePieces_iff.mpr (by linarith)⟩

/-- Stacked constraint matrix `A^k` for a mode-selection piece `k = ⟨J, h_sel⟩`. -/
def modePieceMatrix {K Z n_c n_x : ℕ} (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ)
    (k : ModePieceIndex K Z) : Matrix (k.1 × Fin n_c) (Fin n_x) ℝ :=
  Matrix.of fun p c ↦ C (k.2 p.1) p.2 c

/-- Stacked right-hand side baseline `b^k` (`-D_{h_sel(j)} htheta_j - b_{h_sel(j)}`) for piece `k`.
-/
def modePieceOffset {K Z n_c n_θ : ℕ} (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    (k : ModePieceIndex K Z) : k.1 × Fin n_c → ℝ :=
  fun p ↦ -(D (k.2 p.1) *ᵥ htheta p.1.1) p.2 - b (k.2 p.1) p.2

/-- Stacked tightening vector `τ^k` for piece `k`. -/
def modePieceTight {K Z n_c n_θ : ℕ} (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    (k : ModePieceIndex K Z) : k.1 × Fin n_c → ℝ :=
  fun p ↦ affineTightening Dcell D htheta p.1.1 (k.2 p.1) p.2

/-- Stacked relaxation vector `γ^k` for piece `k`. -/
def modePieceRelax {K Z n_c n_θ : ℕ} (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    (k : ModePieceIndex K Z) : k.1 × Fin n_c → ℝ :=
  fun p ↦ affineRelaxation Dcell D htheta p.1.1 (k.2 p.1) p.2

private lemma mem_polytopeTightSet_modePiece_iff {K Z n_c n_x n_θ : ℕ}
    (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    (k : ModePieceIndex K Z) (x : EuclideanSpace ℝ (Fin n_x)) :
    x ∈ polytopeTightSet (modePieceMatrix C k) (modePieceOffset D b htheta k)
        (modePieceTight Dcell D htheta k) ↔
      ∀ j : k.1, C (k.2 j) *ᵥ x.ofLp + D (k.2 j) *ᵥ htheta j.1 + b (k.2 j) ≤
        -affineTightening Dcell D htheta j.1 (k.2 j) := by
  simp only [mem_polytopeTightSet_iff, Pi.le_def, Prod.forall]
  refine forall_congr' fun j ↦ forall_congr' fun l ↦ ?_
  have hm : (modePieceMatrix C k *ᵥ x.ofLp) (j, l) = (C (k.2 j) *ᵥ x.ofLp) l := rfl
  simp only [hm, modePieceOffset, modePieceTight, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  constructor <;> intro h <;> linarith

private lemma mem_polytopeRelaxSet_modePiece_iff {K Z n_c n_x n_θ : ℕ}
    (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    (k : ModePieceIndex K Z) (x : EuclideanSpace ℝ (Fin n_x)) :
    x ∈ polytopeRelaxSet (modePieceMatrix C k) (modePieceOffset D b htheta k)
        (modePieceRelax Dcell D htheta k) ↔
      ∀ j : k.1, C (k.2 j) *ᵥ x.ofLp + D (k.2 j) *ᵥ htheta j.1 + b (k.2 j) ≤
        affineRelaxation Dcell D htheta j.1 (k.2 j) := by
  simp only [mem_polytopeRelaxSet_iff, Pi.le_def, Prod.forall]
  refine forall_congr' fun j ↦ forall_congr' fun l ↦ ?_
  have hm : (modePieceMatrix C k *ᵥ x.ofLp) (j, l) = (C (k.2 j) *ᵥ x.ofLp) l := rfl
  simp only [hm, modePieceOffset, modePieceRelax, Pi.add_apply]
  constructor <;> intro h <;> linarith

/-- Decomposition of `affinePPFeasibleSet` as a finite union over `activeModePieces hp ε`
intersected with `𝒳` (for `hp ≥ 0`). -/
theorem affinePPFeasibleSet_eq_biUnion_activeModePieces {K Z n_c n_x n_θ : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    {hp : Fin K → ℝ} (hhp : ∀ j, 0 ≤ hp j) (ε : ℝ) :
    affinePPFeasibleSet 𝒳 Dcell C D b htheta hp ε =
      ⋃ k ∈ activeModePieces (Z := Z) hp ε,
        𝒳 ∩ polytopeTightSet (modePieceMatrix C k) (modePieceOffset D b htheta k)
          (modePieceTight Dcell D htheta k) := by
  rw [affinePPFeasibleSet_eq_biUnion_modeSelection 𝒳 Dcell C D b htheta hhp ε]
  ext x; simp only [mem_iUnion, exists_prop, Sigma.exists, mem_activeModePieces_iff, mem_inter_iff,
    mem_polytopeTightSet_modePiece_iff, Set.mem_sep_iff]
  exact exists_congr fun J ↦
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Decomposition of `affineRPFeasibleSet` as a finite union over `activeModePieces hp ε`
intersected with `𝒳` (for `hp ≥ 0`). -/
theorem affineRPFeasibleSet_eq_biUnion_activeModePieces {K Z n_c n_x n_θ : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    {hp : Fin K → ℝ} (hhp : ∀ j, 0 ≤ hp j) (ε : ℝ) :
    affineRPFeasibleSet 𝒳 Dcell C D b htheta hp ε =
      ⋃ k ∈ activeModePieces (Z := Z) hp ε,
        𝒳 ∩ polytopeRelaxSet (modePieceMatrix C k) (modePieceOffset D b htheta k)
          (modePieceRelax Dcell D htheta k) := by
  rw [affineRPFeasibleSet_eq_biUnion_modeSelection 𝒳 Dcell C D b htheta hhp ε]
  ext x; simp only [mem_iUnion, exists_prop, Sigma.exists, mem_activeModePieces_iff, mem_inter_iff,
    mem_polytopeRelaxSet_modePiece_iff, Set.mem_sep_iff]
  exact exists_congr fun J ↦
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Whenever `𝒳` is closed and `hp ≥ 0`, `affinePPFeasibleSet` is closed. -/
theorem isClosed_affinePPFeasibleSet {K Z n_c n_x n_θ : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} (h𝒳_cl : IsClosed 𝒳)
    (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    {hp : Fin K → ℝ} (hhp : ∀ j, 0 ≤ hp j) (ε : ℝ) :
    IsClosed (affinePPFeasibleSet 𝒳 Dcell C D b htheta hp ε) := by
  rw [affinePPFeasibleSet_eq_biUnion_activeModePieces 𝒳 Dcell C D b htheta hhp ε]
  exact isClosed_biUnion_finset fun k _ ↦ h𝒳_cl.inter (isClosed_polytopeTightSet _ _ _)

/-- Whenever `𝒳` is closed and `hp ≥ 0`, `affineRPFeasibleSet` is closed. -/
theorem isClosed_affineRPFeasibleSet {K Z n_c n_x n_θ : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} (h𝒳_cl : IsClosed 𝒳)
    (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    {hp : Fin K → ℝ} (hhp : ∀ j, 0 ≤ hp j) (ε : ℝ) :
    IsClosed (affineRPFeasibleSet 𝒳 Dcell C D b htheta hp ε) := by
  rw [affineRPFeasibleSet_eq_biUnion_activeModePieces 𝒳 Dcell C D b htheta hhp ε]
  exact isClosed_biUnion_finset fun k _ ↦ h𝒳_cl.inter (isClosed_polytopeRelaxSet _ _ _)

/-- **Multi-mode (`Z ≥ 1`) stacked-polytope Hausdorff bound** between `affinePPFeasibleSet` and
`affineRPFeasibleSet` at risk level `ε`. -/
theorem hausdorffDist_affine_stacked_le {K Z n_c n_x n_θ : ℕ} [NeZero Z]
    (hn : 0 < n_x) {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} (h𝒳_bdd : IsBounded 𝒳)
    {Dcell : Fin K → Set (Fin n_θ → ℝ)} (hne_cell : ∀ j, (Dcell j).Nonempty)
    (hbdd_cell : ∀ j, IsBounded (Dcell j))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    {hp : Fin K → ℝ} (hhp : ∀ j, 0 ≤ hp j) (hsum : ∑ j : Fin K, hp j = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hne_tight : ∀ k ∈ activeModePieces (Z := Z) hp ε,
      (polytopeTightSet (modePieceMatrix C k) (modePieceOffset D b htheta k)
        (modePieceTight Dcell D htheta k)).Nonempty)
    (hsub_𝒳 : ∀ k ∈ activeModePieces (Z := Z) hp ε,
      polytopeRelaxSet (modePieceMatrix C k) (modePieceOffset D b htheta k)
        (modePieceRelax Dcell D htheta k) ⊆ 𝒳) :
    Metric.hausdorffDist
        (affinePPFeasibleSet 𝒳 Dcell C D b htheta hp ε)
        (affineRPFeasibleSet 𝒳 Dcell C D b htheta hp ε) ≤
      (activeModePieces (Z := Z) hp ε).sup' (activeModePieces_nonempty hsum hε)
        (fun k ↦ ‖WithLp.toLp 2 (modePieceRelax Dcell D htheta k +
            modePieceTight Dcell D htheta k)‖ /
          minSubmatrixSingularValue (modePieceMatrix C k)) := by
  have hτγ (k : ModePieceIndex K Z) :
      0 ≤ modePieceTight Dcell D htheta k + modePieceRelax Dcell D htheta k :=
    fun p ↦ affineTightening_add_affineRelaxation_nonneg D htheta
      (hne_cell p.1.1) (hbdd_cell p.1.1) (k.2 p.1) p.2
  have hPP_eq : affinePPFeasibleSet 𝒳 Dcell C D b htheta hp ε =
      ⋃ k ∈ activeModePieces (Z := Z) hp ε,
        polytopeTightSet (modePieceMatrix C k) (modePieceOffset D b htheta k)
          (modePieceTight Dcell D htheta k) := by
    rw [affinePPFeasibleSet_eq_biUnion_activeModePieces 𝒳 Dcell C D b htheta hhp ε]
    exact iUnion₂_congr fun k hk ↦ inter_eq_self_of_subset_right
      ((polytopeTightSet_subset_polytopeRelaxSet _ _ _ _ (hτγ k)).trans (hsub_𝒳 k hk))
  have hRP_eq : affineRPFeasibleSet 𝒳 Dcell C D b htheta hp ε =
      ⋃ k ∈ activeModePieces (Z := Z) hp ε,
        polytopeRelaxSet (modePieceMatrix C k) (modePieceOffset D b htheta k)
          (modePieceRelax Dcell D htheta k) := by
    rw [affineRPFeasibleSet_eq_biUnion_activeModePieces 𝒳 Dcell C D b htheta hhp ε]
    exact iUnion₂_congr fun k hk ↦ inter_eq_self_of_subset_right (hsub_𝒳 k hk)
  rw [hPP_eq, hRP_eq]
  exact hausdorffDist_biUnion_polytope_tight_relax_le hn (activeModePieces_nonempty hsum hε)
    (modePieceMatrix C) (modePieceOffset D b htheta) (modePieceTight Dcell D htheta)
    (modePieceRelax Dcell D htheta) (fun k _ ↦ hτγ k) hne_tight
    (fun k hk ↦ h𝒳_bdd.subset (hsub_𝒳 k hk))

/-- Active cell subsets `{J : Finset (Fin K) | 1 - ε ≤ ∑ j ∈ J, hp j}` for single-mode (`Z = 1`)
problems. -/
def activeCellSubsets {K : ℕ} (hp : Fin K → ℝ) (ε : ℝ) : Finset (Finset (Fin K)) := by
  classical exact Finset.univ.filter fun J ↦ 1 - ε ≤ ∑ j ∈ J, hp j

/-- Membership characterization for `activeCellSubsets`. -/
@[simp, grind =]
theorem mem_activeCellSubsets_iff {K : ℕ} {hp : Fin K → ℝ} {ε : ℝ} {J : Finset (Fin K)} :
    J ∈ activeCellSubsets hp ε ↔ 1 - ε ≤ ∑ j ∈ J, hp j := by
  classical simp [activeCellSubsets]

/-- For `0 ≤ ε` and `∑ j, hp j = 1`, `Finset.univ ∈ activeCellSubsets hp ε`. -/
theorem activeCellSubsets_nonempty {K : ℕ} {hp : Fin K → ℝ} (hsum : ∑ j : Fin K, hp j = 1)
    {ε : ℝ} (hε : 0 ≤ ε) : (activeCellSubsets hp ε).Nonempty :=
  ⟨Finset.univ, mem_activeCellSubsets_iff.mpr (by linarith)⟩

/-- Single-mode (`Z = 1`) union decomposition of `affinePPFeasibleSet` over `activeCellSubsets`. -/
theorem singleMode_affinePP_eq_biUnion {K n_c n_x n_θ : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin 1 → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin 1 → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin 1 → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    {hp : Fin K → ℝ} (hhp : ∀ j, 0 ≤ hp j) (ε : ℝ)
    (hne_cell : ∀ j, (Dcell j).Nonempty) (hbdd_cell : ∀ j, IsBounded (Dcell j))
    (hsub_𝒳 : ∀ J ∈ activeCellSubsets hp ε,
      polytopeRelaxSet (singleModeStackedMatrix (C 0) J)
        (fun p ↦ -(D 0 *ᵥ htheta p.1.1) p.2 - b 0 p.2)
        (fun p ↦ affineRelaxation Dcell D htheta p.1.1 0 p.2) ⊆ 𝒳) :
    affinePPFeasibleSet 𝒳 Dcell C D b htheta hp ε =
      ⋃ J ∈ activeCellSubsets hp ε,
        polytopeTightSet (singleModeStackedMatrix (C 0) J)
          (fun p ↦ -(D 0 *ᵥ htheta p.1.1) p.2 - b 0 p.2)
          (fun p ↦ affineTightening Dcell D htheta p.1.1 0 p.2) := by
  rw [affinePPFeasibleSet_eq_biUnion_activeModePieces 𝒳 Dcell C D b htheta hhp ε]
  ext x; simp only [mem_iUnion, exists_prop, Sigma.exists, mem_activeModePieces_iff,
    mem_activeCellSubsets_iff]
  constructor
  · rintro ⟨J, h_sel, hJ, _, hx⟩
    have h0 : h_sel = fun _ ↦ 0 := funext fun j ↦ Subsingleton.elim (h_sel j) 0
    subst h0; exact ⟨J, hJ, hx⟩
  · rintro ⟨J, hJ, hx⟩
    have hτγ : 0 ≤ (fun p : J × Fin n_c ↦ affineTightening Dcell D htheta p.1.1 0 p.2) +
        (fun p : J × Fin n_c ↦ affineRelaxation Dcell D htheta p.1.1 0 p.2) :=
      fun p ↦ affineTightening_add_affineRelaxation_nonneg D htheta
        (hne_cell p.1.1) (hbdd_cell p.1.1) 0 p.2
    exact ⟨J, fun _ ↦ 0, hJ, hsub_𝒳 J (mem_activeCellSubsets_iff.mpr hJ)
      (polytopeTightSet_subset_polytopeRelaxSet _ _ _ _ hτγ hx), hx⟩

/-- Single-mode (`Z = 1`) union decomposition of `affineRPFeasibleSet` over `activeCellSubsets`. -/
theorem singleMode_affineRP_eq_biUnion {K n_c n_x n_θ : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) (Dcell : Fin K → Set (Fin n_θ → ℝ))
    (C : Fin 1 → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin 1 → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin 1 → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    {hp : Fin K → ℝ} (hhp : ∀ j, 0 ≤ hp j) (ε : ℝ)
    (hsub_𝒳 : ∀ J ∈ activeCellSubsets hp ε,
      polytopeRelaxSet (singleModeStackedMatrix (C 0) J)
        (fun p ↦ -(D 0 *ᵥ htheta p.1.1) p.2 - b 0 p.2)
        (fun p ↦ affineRelaxation Dcell D htheta p.1.1 0 p.2) ⊆ 𝒳) :
    affineRPFeasibleSet 𝒳 Dcell C D b htheta hp ε =
      ⋃ J ∈ activeCellSubsets hp ε,
        polytopeRelaxSet (singleModeStackedMatrix (C 0) J)
          (fun p ↦ -(D 0 *ᵥ htheta p.1.1) p.2 - b 0 p.2)
          (fun p ↦ affineRelaxation Dcell D htheta p.1.1 0 p.2) := by
  rw [affineRPFeasibleSet_eq_biUnion_activeModePieces 𝒳 Dcell C D b htheta hhp ε]
  ext x; simp only [mem_iUnion, exists_prop, Sigma.exists, mem_activeModePieces_iff,
    mem_activeCellSubsets_iff]
  constructor
  · rintro ⟨J, h_sel, hJ, _, hx⟩
    have h0 : h_sel = fun _ ↦ 0 := funext fun j ↦ Subsingleton.elim (h_sel j) 0
    subst h0; exact ⟨J, hJ, hx⟩
  · rintro ⟨J, hJ, hx⟩
    exact ⟨J, fun _ ↦ 0, hJ, hsub_𝒳 J (mem_activeCellSubsets_iff.mpr hJ) hx, hx⟩

/-- **Single-mode (`Z = 1`) uniform-cell Hausdorff bound** for `affinePPFeasibleSet` vs.
`affineRPFeasibleSet`: bounded by `‖δ_max‖₂ / minSubmatrixSingularValue (C 0)`. -/
theorem hausdorffDist_affine_singleMode_uniform_le {K n_c n_x n_θ : ℕ} [NeZero K]
    (hn : 0 < n_x) {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} (h𝒳_bdd : IsBounded 𝒳)
    {Dcell : Fin K → Set (Fin n_θ → ℝ)} (hne_cell : ∀ j, (Dcell j).Nonempty)
    (hbdd_cell : ∀ j, IsBounded (Dcell j))
    (C : Fin 1 → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin 1 → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin 1 → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    {hp : Fin K → ℝ} (hhp : ∀ j, 0 ≤ hp j) (hsum : ∑ j : Fin K, hp j = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (δ_max : Fin n_c → ℝ)
    (hδ : ∀ j l, affineRelaxation Dcell D htheta j 0 l +
      affineTightening Dcell D htheta j 0 l ≤ δ_max l)
    (hne_tight : ∀ J ∈ activeCellSubsets hp ε,
      (polytopeTightSet (singleModeStackedMatrix (C 0) J)
        (fun p ↦ -(D 0 *ᵥ htheta p.1.1) p.2 - b 0 p.2)
        (fun p ↦ affineTightening Dcell D htheta p.1.1 0 p.2)).Nonempty)
    (hsub_𝒳 : ∀ J ∈ activeCellSubsets hp ε,
      polytopeRelaxSet (singleModeStackedMatrix (C 0) J)
        (fun p ↦ -(D 0 *ᵥ htheta p.1.1) p.2 - b 0 p.2)
        (fun p ↦ affineRelaxation Dcell D htheta p.1.1 0 p.2) ⊆ 𝒳) :
    Metric.hausdorffDist
        (affinePPFeasibleSet 𝒳 Dcell C D b htheta hp ε)
        (affineRPFeasibleSet 𝒳 Dcell C D b htheta hp ε) ≤
      ‖WithLp.toLp 2 δ_max‖ / minSubmatrixSingularValue (C 0) := by
  rw [singleMode_affinePP_eq_biUnion 𝒳 Dcell C D b htheta hhp ε hne_cell hbdd_cell hsub_𝒳,
    singleMode_affineRP_eq_biUnion 𝒳 Dcell C D b htheta hhp ε hsub_𝒳]
  exact hausdorffDist_singleMode_uniform_le hn (C 0) (activeCellSubsets_nonempty hsum hε)
    (fun j l ↦ -(D 0 *ᵥ htheta j) l - b 0 l)
    (fun j l ↦ affineTightening Dcell D htheta j 0 l)
    (fun j l ↦ affineRelaxation Dcell D htheta j 0 l) δ_max
    (fun j l ↦ affineTightening_add_affineRelaxation_nonneg D htheta (hne_cell j) (hbdd_cell j) 0 l)
    hδ hne_tight (fun J hJ ↦ h𝒳_bdd.subset (hsub_𝒳 J hJ))

/-- **Single-mode (`Z = 1`) general Hausdorff bound** for `affinePPFeasibleSet` vs.
`affineRPFeasibleSet`: bounded by
`√(min n_x K) * max_j ‖γ^{(j)} + τ^{(j)}‖₂ / minSubmatrixSingularValue (C 0)`. -/
theorem hausdorffDist_affine_singleMode_general_le {K n_c n_x n_θ : ℕ} [NeZero K]
    (hn : 0 < n_x) {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} (h𝒳_bdd : IsBounded 𝒳)
    {Dcell : Fin K → Set (Fin n_θ → ℝ)} (hne_cell : ∀ j, (Dcell j).Nonempty)
    (hbdd_cell : ∀ j, IsBounded (Dcell j))
    (C : Fin 1 → Matrix (Fin n_c) (Fin n_x) ℝ) (D : Fin 1 → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin 1 → Fin n_c → ℝ) (htheta : Fin K → Fin n_θ → ℝ)
    {hp : Fin K → ℝ} (hhp : ∀ j, 0 ≤ hp j) (hsum : ∑ j : Fin K, hp j = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hne_tight : ∀ J ∈ activeCellSubsets hp ε,
      (polytopeTightSet (singleModeStackedMatrix (C 0) J)
        (fun p ↦ -(D 0 *ᵥ htheta p.1.1) p.2 - b 0 p.2)
        (fun p ↦ affineTightening Dcell D htheta p.1.1 0 p.2)).Nonempty)
    (hsub_𝒳 : ∀ J ∈ activeCellSubsets hp ε,
      polytopeRelaxSet (singleModeStackedMatrix (C 0) J)
        (fun p ↦ -(D 0 *ᵥ htheta p.1.1) p.2 - b 0 p.2)
        (fun p ↦ affineRelaxation Dcell D htheta p.1.1 0 p.2) ⊆ 𝒳) :
    Metric.hausdorffDist
        (affinePPFeasibleSet 𝒳 Dcell C D b htheta hp ε)
        (affineRPFeasibleSet 𝒳 Dcell C D b htheta hp ε) ≤
      Real.sqrt ((min n_x K : ℕ) : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦
          ‖WithLp.toLp 2 (affineRelaxation Dcell D htheta j 0 +
            affineTightening Dcell D htheta j 0)‖) /
        minSubmatrixSingularValue (C 0) := by
  rw [singleMode_affinePP_eq_biUnion 𝒳 Dcell C D b htheta hhp ε hne_cell hbdd_cell hsub_𝒳,
    singleMode_affineRP_eq_biUnion 𝒳 Dcell C D b htheta hhp ε hsub_𝒳]
  exact hausdorffDist_singleMode_general_le hn (C 0) (activeCellSubsets_nonempty hsum hε)
    (fun j l ↦ -(D 0 *ᵥ htheta j) l - b 0 l)
    (fun j l ↦ affineTightening Dcell D htheta j 0 l)
    (fun j l ↦ affineRelaxation Dcell D htheta j 0 l)
    (fun j l ↦ affineTightening_add_affineRelaxation_nonneg D htheta (hne_cell j) (hbdd_cell j) 0 l)
    hne_tight (fun J hJ ↦ h𝒳_bdd.subset (hsub_𝒳 J hJ))

end AffinePolyhedralBridges

end Papers.arxiv_2505_20927
