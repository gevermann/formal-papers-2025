module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaaki Nagahara, Takuya Ikeda, and Ritsuki
   Hoshimoto, "Switched Systems Control via Discreteness-Promoting Regularization",
   arXiv:2505.01803 (v1), https://arxiv.org/abs/2505.01803. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01803.Formulation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time Discretization, Forward Euler Consistency, and Switched-System Benchmarks

Formalization of the zero-order-hold time discretization, forward Euler discrete-time optimal
control problem, global $O(h)$ trajectory and uniform cost convergence, and unstable two- and
three-mode switched-system benchmarks under standard Lean axioms.

## Main declarations

* Uniform grid partition: `gridSubinterval`, `gridSubinterval_def`, `mem_gridSubinterval_iff`,
  `halfOpenSubinterval`, `halfOpenSubinterval_def`, `mem_halfOpenSubinterval_iff`,
  `iUnion_gridSubinterval`, `pairwise_disjoint_gridSubinterval`, `biUnion_halfOpenSubinterval`.
* Zero-order-hold controls and exact regularization identity: `zohControl`, `zohControl_def`,
  `zohControl_eq_on_Ico`, `zohControl_eq_on_gridSubinterval`, `measurable_zohControl`,
  `aestronglyMeasurable_zohControl`, `zohControl_mem_relaxedControlSet`,
  `isRelaxedAdmissible_zohControl`, `isOneHotControl_zohControl`,
  `regularizationTerm_zohControl_eq`, `hasDerivAt_controlTrajectory_zohControl`.
* Forward Euler discrete-time problem and global existence: `eulerStep`, `eulerStep_def`,
  `eulerStep_apply`, `eulerStep_eq_sum`, `eulerTrajectory`, `eulerTrajectory_zero`,
  `eulerTrajectory_castSucc_succ`, `continuous_eulerTrajectory`, `eulerDiscretizedCost`,
  `IsDiscreteAdmissibleSeq`, `IsOptimalEulerControl`,
  `exists_isOptimalEulerControl_of_continuousOn`, `exists_isOptimalEulerControl_l1MinusL2Psi`.
* Global $O(h)$ Euler consistency and uniform cost convergence: `modeOperatorNormSum`,
  `eulerGlobalErrorConst`, `norm_eulerTrajectory_sub_controlTrajectory_zohControl_le`,
  `norm_eulerTrajectory_sub_controlTrajectory_zohControl_div_le`, `eulerCostErrorConst`,
  `abs_eulerDiscretizedCost_sub_relaxedCost_le`,
  `tendsto_eulerDiscretizedCost_sub_relaxedCost_uniform`,
  `tendsto_eulerDiscretizedCost_sub_relaxedCost_seq`.
* Unstable eigenmodes and numerical examples: `HasPositiveRealEigenmode`,
  `hasDerivAt_eigenmode`, `tendsto_norm_eigenmode_atTop`,
  `exists_unstable_trajectory_of_hasPositiveRealEigenmode`, `hasPositiveRealEigenmode_of_det_neg`,
  `example1Modes`, `det_example1Matrix0`, `det_example1Matrix1`,
  `hasPositiveRealEigenmode_example1Modes`, `posDef_exampleWeightMat`,
  `exists_isOptimalEulerControl_example1`, `example1SwitchSeq`, `example1_switching_reduces_cost`,
  `example2Modes`, `det_example2Matrix1`, `det_example2Matrix2`,
  `hasPositiveRealEigenmode_example2Modes`, `exists_isOptimalEulerControl_example2`,
  `example2SwitchSeq`, `example2SwitchSeq_uses_all_modes`, `example2_switching_reduces_cost`.

## Source correspondence

* `main.tex`, Section IV (`\label{sec:numerical computation}`, Eqs. (26)–(32) and Problem 4):
  `gridSubinterval`, `halfOpenSubinterval`, `iUnion_gridSubinterval`,
  `pairwise_disjoint_gridSubinterval`, `biUnion_halfOpenSubinterval`, `zohControl`,
  `regularizationTerm_zohControl_eq`, `hasDerivAt_controlTrajectory_zohControl`, `eulerStep`,
  `eulerTrajectory`, `eulerDiscretizedCost`, `IsDiscreteAdmissibleSeq`, `IsOptimalEulerControl`,
  `exists_isOptimalEulerControl_of_continuousOn`,
  `norm_eulerTrajectory_sub_controlTrajectory_zohControl_le`,
  `tendsto_eulerDiscretizedCost_sub_relaxedCost_uniform`.
* `main.tex`, Section V (Eqs. (33)–(34), Examples 1–2):
  `HasPositiveRealEigenmode`, `hasPositiveRealEigenmode_of_det_neg`, `example1Modes`,
  `hasPositiveRealEigenmode_example1Modes`, `exists_isOptimalEulerControl_example1`,
  `example1_switching_reduces_cost`, `example2Modes`,
  `hasPositiveRealEigenmode_example2Modes`, `exists_isOptimalEulerControl_example2`,
  `example2_switching_reduces_cost`.

## Formalization Notes

None.
-/

public section

open Filter Function Matrix MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2505_01803

/-! ### Uniform Subinterval Grid Partition -/

/-- Subinterval of the partition `[0, K * h]` of length `h`: half-open `[k*h, (k+1)*h)` for
`k + 1 < K` and closed `[k*h, (k+1)*h]` at the final step `k + 1 = K`. -/
@[expose] def gridSubinterval (h : ℝ) (K : ℕ) (k : Fin K) : Set ℝ :=
  if (k : ℕ) + 1 = K then Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h)
  else Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)

/-- Definitional unfolding of `gridSubinterval`. -/
theorem gridSubinterval_def (h : ℝ) (K : ℕ) (k : Fin K) :
    gridSubinterval h K k =
      if (k : ℕ) + 1 = K then Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h)
      else Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h) := rfl

@[simp, grind =]
theorem mem_gridSubinterval_iff (h : ℝ) (K : ℕ) (k : Fin K) (t : ℝ) :
    t ∈ gridSubinterval h K k ↔
      if (k : ℕ) + 1 = K then t ∈ Icc ((k : ℝ) * h) (((k : ℝ) + 1) * h)
      else t ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h) := by
  rw [gridSubinterval_def]; split_ifs <;> rfl

/-- Half-open sampling interval `[k * h, (k + 1) * h)`. -/
@[expose] def halfOpenSubinterval (h : ℝ) (k : ℕ) : Set ℝ :=
  Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)

/-- Definitional unfolding of `halfOpenSubinterval`. -/
theorem halfOpenSubinterval_def (h : ℝ) (k : ℕ) :
    halfOpenSubinterval h k = Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h) := rfl

@[simp, grind =]
theorem mem_halfOpenSubinterval_iff (h : ℝ) (k : ℕ) (t : ℝ) :
    t ∈ halfOpenSubinterval h k ↔ (k : ℝ) * h ≤ t ∧ t < ((k : ℝ) + 1) * h :=
  Iff.rfl

private lemma gridSubinterval_subset_Icc {h : ℝ} (hh : 0 ≤ h) {K : ℕ} (k : Fin K) :
    gridSubinterval h K k ⊆ Icc 0 ((K : ℝ) * h) := by
  intro t ht; rw [mem_gridSubinterval_iff] at ht
  have hle : ((k : ℝ) + 1) * h ≤ (K : ℝ) * h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt k.isLt) hh
  have hk0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh
  split_ifs at ht
  · exact ⟨hk0.trans ht.1, ht.2.trans hle⟩
  · exact ⟨hk0.trans ht.1, ht.2.le.trans hle⟩

/-- For `0 < K` and `0 < h`, the grid subintervals cover `[0, K * h]` exactly. -/
theorem iUnion_gridSubinterval {h : ℝ} {K : ℕ} (hK : 0 < K) (hh : 0 < h) :
    (⋃ k : Fin K, gridSubinterval h K k) = Icc 0 ((K : ℝ) * h) := by
  refine Subset.antisymm (iUnion_subset fun k ↦ gridSubinterval_subset_Icc hh.le k) fun t ht ↦ ?_
  rw [mem_iUnion]
  rcases ht.2.eq_or_lt with rfl | ht_lt
  · let k : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
    have hlast : (k : ℕ) + 1 = K := Nat.sub_add_cancel hK
    refine ⟨k, ?_⟩
    rw [mem_gridSubinterval_iff]; split_ifs
    have hcast : ((k : ℝ) + 1) = (K : ℝ) := by exact_mod_cast hlast
    exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le K 1) hh.le, by rw [hcast]⟩
  · have hdiv_nn : 0 ≤ t / h := div_nonneg ht.1 hh.le
    have hm_lt : ⌊t / h⌋₊ < K := (Nat.floor_lt hdiv_nn).mpr ((div_lt_iff₀ hh).mpr ht_lt)
    let k : Fin K := ⟨⌊t / h⌋₊, hm_lt⟩
    have hlo : (k : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Nat.floor_le hdiv_nn)
    have hhi : t < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))
    refine ⟨k, ?_⟩
    rw [mem_gridSubinterval_iff]; split_ifs
    · exact ⟨hlo, hhi.le⟩
    · exact ⟨hlo, hhi⟩

/-- Distinct grid subintervals are pairwise disjoint whenever `0 < h`. -/
theorem pairwise_disjoint_gridSubinterval {h : ℝ} (hh : 0 < h) (K : ℕ) :
    Pairwise (Disjoint on gridSubinterval h K) := by
  intro i j hij
  wlog hlt : i < j
  · exact (this hh K hij.symm ((lt_or_gt_of_ne hij).resolve_left hlt)).symm
  have hnot : (i : ℕ) + 1 ≠ K := ((Nat.succ_le_of_lt hlt).trans_lt j.isLt).ne
  have hle : ((i : ℝ) + 1) * h ≤ (j : ℝ) * h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hh.le
  refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
  rw [mem_gridSubinterval_iff] at hti htj
  split_ifs at hti with heq
  · exact absurd heq hnot
  · have htj_lo : (j : ℝ) * h ≤ t := by split_ifs at htj <;> exact htj.1
    linarith [hti.2]

/-- For `0 < h`, the half-open subintervals `[k*h, (k+1)*h)` for `k < K` cover `[0, K * h)`. -/
theorem biUnion_halfOpenSubinterval {h : ℝ} (hh : 0 < h) (K : ℕ) :
    (⋃ k ∈ Finset.range K, halfOpenSubinterval h k) = Ico 0 ((K : ℝ) * h) := by
  refine Subset.antisymm (iUnion₂_subset fun k hk t ht ↦ ?_) fun t ht ↦ ?_
  · rw [Finset.mem_range] at hk; rw [mem_halfOpenSubinterval_iff] at ht
    have hle : ((k : ℝ) + 1) * h ≤ (K : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk) hh.le
    exact ⟨(mul_nonneg (Nat.cast_nonneg k) hh.le).trans ht.1, ht.2.trans_le hle⟩
  · rw [mem_iUnion₂]
    have hdiv_nn : 0 ≤ t / h := div_nonneg ht.1 hh.le
    have hm_lt : ⌊t / h⌋₊ < K := (Nat.floor_lt hdiv_nn).mpr ((div_lt_iff₀ hh).mpr ht.2)
    refine ⟨⌊t / h⌋₊, Finset.mem_range.mpr hm_lt, ?_⟩
    rw [mem_halfOpenSubinterval_iff]
    exact ⟨(le_div_iff₀ hh).mp (Nat.floor_le hdiv_nn),
      (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))⟩

/-! ### Zero-Order-Hold Control Signals and Exact Regularization Identity -/

/-- Zero-order-hold piecewise-constant control generated by a finite step sequence `uSeq`,
taking `uSeq k` on `[k * h, (k + 1) * h)` and clamped to `uSeq (K - 1)` beyond `K * h`. -/
@[expose] noncomputable def zohControl {K N : ℕ} (h : ℝ) (uSeq : Fin K → Fin N → ℝ)
    (t : ℝ) : Fin N → ℝ :=
  if hK : 0 < K then
    if hm : ⌊t / h⌋₊ < K then uSeq ⟨⌊t / h⌋₊, hm⟩
    else uSeq ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
  else 0

/-- Definitional unfolding of `zohControl`. -/
theorem zohControl_def {K N : ℕ} (h : ℝ) (uSeq : Fin K → Fin N → ℝ) (t : ℝ) :
    zohControl h uSeq t =
      if hK : 0 < K then
        if hm : ⌊t / h⌋₊ < K then uSeq ⟨⌊t / h⌋₊, hm⟩
        else uSeq ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
      else 0 := rfl

private lemma zohControl_eq_comp_floor {K N : ℕ} (h : ℝ) (uSeq : Fin K → Fin N → ℝ) :
    zohControl h uSeq =
      (fun m : ℕ ↦
        if hK : 0 < K then
          if hm : m < K then uSeq ⟨m, hm⟩
          else uSeq ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
        else 0) ∘ (fun t : ℝ ↦ ⌊t / h⌋₊) := rfl

/-- On `[k * h, (k + 1) * h)` with `0 < h`, `zohControl h uSeq` equals `uSeq k`. -/
theorem zohControl_eq_on_Ico {K N : ℕ} {h : ℝ} (hh : 0 < h) (uSeq : Fin K → Fin N → ℝ)
    (k : Fin K) {t : ℝ} (ht : t ∈ Ico ((k : ℝ) * h) (((k : ℝ) + 1) * h)) :
    zohControl h uSeq t = uSeq k := by
  have hK : 0 < K := Fin.pos k
  have hdiv_nn : 0 ≤ t / h :=
    div_nonneg ((mul_nonneg (Nat.cast_nonneg k) hh.le).trans ht.1) hh.le
  have hfloor : ⌊t / h⌋₊ = (k : ℕ) :=
    (Nat.floor_eq_iff hdiv_nn).mpr ⟨(le_div_iff₀ hh).mpr ht.1, (div_lt_iff₀ hh).mpr ht.2⟩
  rw [zohControl_def, dite_eq_left hK, dite_eq_left (hfloor ▸ k.isLt)]
  exact congrArg uSeq (Fin.ext hfloor)

/-- On each `gridSubinterval h K k` with `0 < h`, `zohControl h uSeq` equals `uSeq k`. -/
theorem zohControl_eq_on_gridSubinterval {K N : ℕ} {h : ℝ} (hh : 0 < h)
    (uSeq : Fin K → Fin N → ℝ) (k : Fin K) {t : ℝ} (ht : t ∈ gridSubinterval h K k) :
    zohControl h uSeq t = uSeq k := by
  rw [mem_gridSubinterval_iff] at ht
  split_ifs at ht with hlast
  · rcases ht.2.eq_or_lt with rfl | hlt
    · have hK : 0 < K := Fin.pos k
      have hcast : ((k : ℝ) + 1) = (K : ℝ) := by exact_mod_cast hlast
      have hfloor : ⌊((k : ℝ) + 1) * h / h⌋₊ = K := by
        rw [hcast, mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
      rw [zohControl_def, dite_eq_left hK]
      split_ifs with hm
      · rw [hfloor] at hm; exact absurd hm (lt_irrefl K)
      · exact congrArg uSeq (Fin.ext (Nat.sub_eq_of_eq_add hlast.symm))
    · exact zohControl_eq_on_Ico hh uSeq k ⟨ht.1, hlt⟩
  · exact zohControl_eq_on_Ico hh uSeq k ht

/-- Measurability of `zohControl h uSeq` on `ℝ`. -/
theorem measurable_zohControl {K N : ℕ} (h : ℝ) (uSeq : Fin K → Fin N → ℝ) :
    Measurable (zohControl h uSeq) := by
  rw [zohControl_eq_comp_floor]
  exact Measurable.of_discrete.comp (Nat.measurable_floor.comp (measurable_id.div_const h))

/-- A.e. strong measurability of `zohControl h uSeq` with respect to any measure `μ` on `ℝ`. -/
theorem aestronglyMeasurable_zohControl {K N : ℕ} (h : ℝ) (uSeq : Fin K → Fin N → ℝ)
    (μ : Measure ℝ) : AEStronglyMeasurable (zohControl h uSeq) μ :=
  (measurable_zohControl h uSeq).aestronglyMeasurable

private lemma exists_index_of_zohControl {K N : ℕ} (hK : 0 < K) (h : ℝ)
    (uSeq : Fin K → Fin N → ℝ) (t : ℝ) : ∃ k : Fin K, zohControl h uSeq t = uSeq k := by
  rw [zohControl_def, dite_eq_left hK]
  split_ifs with hm
  · exact ⟨⟨⌊t / h⌋₊, hm⟩, rfl⟩
  · exact ⟨⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩, rfl⟩

/-- If `0 < K` and each step `uSeq k` lies in `relaxedControlSet N`, then `zohControl h uSeq`
takes values in `relaxedControlSet N` everywhere on `ℝ`. -/
theorem zohControl_mem_relaxedControlSet {K N : ℕ} (hK : 0 < K) (h : ℝ)
    {uSeq : Fin K → Fin N → ℝ} (hu : ∀ k : Fin K, uSeq k ∈ relaxedControlSet N) (t : ℝ) :
    zohControl h uSeq t ∈ relaxedControlSet N := by
  obtain ⟨k, hk⟩ := exists_index_of_zohControl hK h uSeq t; simpa only [hk] using hu k

private lemma measurable_comp_zohControl {K N : ℕ} (h : ℝ) (uSeq : Fin K → Fin N → ℝ)
    (ψ : (Fin N → ℝ) → ℝ) : Measurable (fun t ↦ ψ (zohControl h uSeq t)) := by
  change Measurable ((fun m : ℕ ↦ ψ (if hK' : 0 < K then
    if hm : m < K then uSeq ⟨m, hm⟩ else uSeq ⟨K - 1, Nat.sub_lt hK' Nat.one_pos⟩
    else 0)) ∘ (fun t : ℝ ↦ ⌊t / h⌋₊))
  exact Measurable.of_discrete.comp (Nat.measurable_floor.comp (measurable_id.div_const h))

/-- Any zero-order-hold control induced by a sequence in `relaxedControlSet N` is relaxed-admissible
on `[0, T]` for an arbitrary penalty function `ψ` (requiring no continuity of `ψ`). -/
theorem isRelaxedAdmissible_zohControl {K N : ℕ} (hK : 0 < K) {h : ℝ}
    {uSeq : Fin K → Fin N → ℝ} (hu : ∀ k : Fin K, uSeq k ∈ relaxedControlSet N)
    (T : ℝ) (ψ : (Fin N → ℝ) → ℝ) :
    IsRelaxedAdmissible T ψ (zohControl h uSeq) := by
  rw [isRelaxedAdmissible_iff]
  refine ⟨aestronglyMeasurable_zohControl h uSeq _,
    Eventually.of_forall fun t ↦ zohControl_mem_relaxedControlSet hK h hu t, ?_⟩
  refine (integrableOn_const (C := ∑ k : Fin K, |ψ (uSeq k)|)
    (hs := measure_Icc_lt_top.ne)).mono' (measurable_comp_zohControl h uSeq ψ).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  obtain ⟨k, hk⟩ := exists_index_of_zohControl hK h uSeq t
  rw [Real.norm_eq_abs, hk]
  exact Finset.single_le_sum (fun l _ ↦ abs_nonneg (ψ (uSeq l))) (Finset.mem_univ k)

/-- If `0 < K` and every step `uSeq k` is one-hot, then `zohControl h uSeq` is an admissible
one-hot control on `[0, T]`. -/
theorem isOneHotControl_zohControl {K N : ℕ} (hK : 0 < K) (h : ℝ)
    {uSeq : Fin K → Fin N → ℝ} (hu : ∀ k : Fin K, IsOneHotVec (uSeq k)) (T : ℝ) :
    IsOneHotControl T (zohControl h uSeq) := by
  rw [isOneHotControl_iff]
  refine ⟨aestronglyMeasurable_zohControl h uSeq _, Eventually.of_forall fun t ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_index_of_zohControl hK h uSeq t; simpa only [hk] using hu k

private lemma intervalIntegrable_comp_zohControl {K N : ℕ} {h : ℝ}
    (uSeq : Fin K → Fin N → ℝ) (ψ : (Fin N → ℝ) → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ ψ (zohControl h uSeq t)) volume a b := by
  have hbound : ∀ t : ℝ, ‖ψ (zohControl h uSeq t)‖ ≤ |ψ 0| + ∑ k : Fin K, |ψ (uSeq k)| := by
    intro t; rw [Real.norm_eq_abs]
    by_cases hK : 0 < K
    · obtain ⟨k, hk⟩ := exists_index_of_zohControl hK h uSeq t; rw [hk]
      exact (Finset.single_le_sum (fun l _ ↦ abs_nonneg (ψ (uSeq l))) (Finset.mem_univ k)).trans
        (le_add_of_nonneg_left (abs_nonneg _))
    · have hK0 : K = 0 := Nat.eq_zero_of_not_pos hK; subst hK0
      have hz : zohControl h uSeq t = 0 := by rw [zohControl_def, dite_eq_right hK]
      rw [hz]; simp
  exact ((intervalIntegrable_const (c := |ψ 0| + ∑ k : Fin K, |ψ (uSeq k)|)).mono_fun'
    (measurable_comp_zohControl h uSeq ψ).aestronglyMeasurable (Eventually.of_forall hbound))

/-- Exact quadrature identity: the continuous regularization integral of a zero-order-hold control
equals `h * ∑ l : Fin K, ψ (uSeq l)` with zero discretization error. -/
theorem regularizationTerm_zohControl_eq {K N : ℕ} {h : ℝ} (hh : 0 < h)
    (uSeq : Fin K → Fin N → ℝ) (ψ : (Fin N → ℝ) → ℝ) :
    regularizationTerm ((K : ℝ) * h) ψ (zohControl h uSeq) = h * ∑ l : Fin K, ψ (uSeq l) := by
  rw [regularizationTerm_def]
  have hstep (m : ℕ) (hm : m ≤ K) :
      (∫ t in (0 : ℝ)..((m : ℝ) * h), ψ (zohControl h uSeq t)) =
        h * ∑ l ∈ Finset.range m, if hl : l < K then ψ (uSeq ⟨l, hl⟩) else 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < K := hm
      have hsplit : (∫ t in (0 : ℝ)..(((m + 1 : ℕ) : ℝ) * h), ψ (zohControl h uSeq t)) =
          (∫ t in (0 : ℝ)..((m : ℝ) * h), ψ (zohControl h uSeq t)) +
            ∫ t in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), ψ (zohControl h uSeq t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_comp_zohControl uSeq ψ _ _)
          (intervalIntegrable_comp_zohControl uSeq ψ _ _)).symm
      have hsub : (∫ t in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), ψ (zohControl h uSeq t)) =
          h * ψ (uSeq ⟨m, hm_lt⟩) := by
        have hle : (m : ℝ) * h ≤ (((m + 1 : ℕ) : ℝ) * h) := by push_cast; nlinarith [hh.le]
        have hcongr : ∀ᵐ t : ℝ, t ∈ uIoc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h) →
            ψ (zohControl h uSeq t) = ψ (uSeq ⟨m, hm_lt⟩) := by
          have hne : ∀ᵐ t : ℝ, t ≠ (((m + 1 : ℕ) : ℝ) * h) := by
            simp [ae_iff, measure_singleton]
          filter_upwards [hne] with t htn ht_mem
          rw [uIoc_of_le hle] at ht_mem
          have hlt' : t < ((m : ℝ) + 1) * h := by
            simpa [Nat.cast_add, Nat.cast_one] using ht_mem.2.lt_of_ne htn
          rw [zohControl_eq_on_Ico hh uSeq ⟨m, hm_lt⟩ ⟨ht_mem.1.le, hlt'⟩]
        rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const, smul_eq_mul]
        push_cast; ring
      rw [hsplit, ih (Nat.le_of_lt hm_lt), hsub, Finset.sum_range_succ, dite_eq_left hm_lt]; ring
  rw [hstep K le_rfl]; congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun l : ℕ ↦ if hl : l < K then ψ (uSeq ⟨l, hl⟩) else 0)]
  exact Finset.sum_congr rfl fun l _ ↦ dite_eq_left l.isLt

private lemma integrableOn_norm_zohControl {K N : ℕ} (hK : 0 < K) (h : ℝ)
    (uSeq : Fin K → Fin N → ℝ) (T : ℝ) :
    IntegrableOn (fun t ↦ ‖zohControl h uSeq t‖) (Icc 0 T) := by
  refine (integrableOn_const (C := ∑ k : Fin K, ‖uSeq k‖)
    (hs := measure_Icc_lt_top.ne)).mono' (aestronglyMeasurable_zohControl h uSeq _).norm
    (Eventually.of_forall fun t ↦ ?_)
  obtain ⟨k, hk⟩ := exists_index_of_zohControl hK h uSeq t
  rw [Real.norm_of_nonneg (norm_nonneg _), hk]
  exact Finset.single_le_sum (fun l _ ↦ norm_nonneg (uSeq l)) (Finset.mem_univ k)

private lemma integrableOn_plantPhi_zohControl {n K N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (h : ℝ) {T : ℝ} (hK : 0 < K)
    (uSeq : Fin K → Fin N → ℝ) :
    IntegrableOn (fun t ↦ plantPhi A (controlTrajectory A ξ T (zohControl h uSeq) t) *ᵥ
      zohControl h uSeq t) (Icc 0 T) := by
  let x := controlTrajectory A ξ T (zohControl h uSeq)
  have hx_cont : ContinuousOn x (Icc 0 T) :=
    continuousOn_controlTrajectory A ξ T (zohControl h uSeq)
  have hu_meas : AEStronglyMeasurable (zohControl h uSeq) (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_zohControl h uSeq _
  have hmeas : AEStronglyMeasurable (fun t ↦ plantPhi A (x t) *ᵥ zohControl h uSeq t)
      (volume.restrict (Icc 0 T)) := by
    simp_rw [plantPhi_mulVec]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      ((continuous_apply i).comp_aestronglyMeasurable hu_meas).smul
        (((Matrix.mulVecLin (A i)).toContinuousLinearMap.continuous.comp_continuousOn
          hx_cont).aestronglyMeasurable measurableSet_Icc)
  obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  let M : ℝ := ∑ i : Fin N, ‖(Matrix.mulVecLin (A i)).toContinuousLinearMap‖
  let Cu : ℝ := ∑ l : Fin K, ‖uSeq l‖
  refine (integrableOn_const (C := M * Cu * max Cx 0) (hs := measure_Icc_lt_top.ne)).mono'
    hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  obtain ⟨l, hl⟩ := exists_index_of_zohControl hK h uSeq t
  rw [plantPhi_mulVec, hl]
  have hx_b : ‖x t‖ ≤ max Cx 0 := (hCx t ht).trans (le_max_left Cx 0)
  have hu_b : ‖uSeq l‖ ≤ Cu :=
    Finset.single_le_sum (fun m _ ↦ norm_nonneg (uSeq m)) (Finset.mem_univ l)
  calc ‖∑ i : Fin N, uSeq l i • (A i *ᵥ x t)‖
    _ ≤ ∑ i : Fin N, ‖uSeq l i • (A i *ᵥ x t)‖ := norm_sum_le _ _
    _ = ∑ i : Fin N, ‖uSeq l i‖ * ‖(Matrix.mulVecLin (A i)).toContinuousLinearMap (x t)‖ :=
        Finset.sum_congr rfl fun i _ ↦ norm_smul _ _
    _ ≤ ∑ i : Fin N, Cu * (‖(Matrix.mulVecLin (A i)).toContinuousLinearMap‖ * max Cx 0) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul ((norm_le_pi_norm (uSeq l) i).trans hu_b)
          (((Matrix.mulVecLin (A i)).toContinuousLinearMap.le_opNorm (x t)).trans
            (mul_le_mul_of_nonneg_left hx_b (norm_nonneg _)))
          (norm_nonneg _) (Finset.sum_nonneg fun m _ ↦ norm_nonneg _)
    _ = M * Cu * max Cx 0 := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring

/-- On each open subinterval `(k * h, (k + 1) * h)`, the continuous-time state trajectory driven by
`zohControl h uSeq` satisfies the autonomous linear ODE `ẋ(t) = (∑ i, uSeq k i • A i) x(t)`. -/
theorem hasDerivAt_controlTrajectory_zohControl {n K N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) {h : ℝ} (hh : 0 < h)
    (uSeq : Fin K → Fin N → ℝ) (k : Fin K) {t : ℝ}
    (ht : t ∈ Ioo ((k : ℝ) * h) (((k : ℝ) + 1) * h)) :
    HasDerivAt (controlTrajectory A ξ ((K : ℝ) * h) (zohControl h uSeq))
      ((∑ i : Fin N, uSeq k i • A i) *ᵥ
        controlTrajectory A ξ ((K : ℝ) * h) (zohControl h uSeq) t) t := by
  let T : ℝ := (K : ℝ) * h
  let x := controlTrajectory A ξ T (zohControl h uSeq)
  let Mk : Matrix (Fin n) (Fin n) ℝ := ∑ i : Fin N, uSeq k i • A i
  let g : ℝ → Fin n → ℝ := fun s ↦ Mk *ᵥ x s
  let a : ℝ := (k : ℝ) * h
  let b : ℝ := ((k : ℝ) + 1) * h
  have hK : 0 < K := Fin.pos k
  have hT : 0 ≤ T := mul_nonneg (Nat.cast_nonneg K) hh.le
  have hab_sub : Icc a b ⊆ Icc 0 T := fun s hs ↦
    ⟨(mul_nonneg (Nat.cast_nonneg k) hh.le).trans hs.1,
      hs.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt k.isLt) hh.le)⟩
  have hx_eq := controlTrajectory_eq_add_intervalIntegral (A := A) (ξ := ξ) hT
    (aestronglyMeasurable_zohControl h uSeq _) (integrableOn_norm_zohControl hK h uSeq T)
  have hf_int := integrableOn_plantPhi_zohControl A ξ h (T := T) hK uSeq
  have hg_cont : ContinuousOn g (Icc a b) :=
    (Matrix.mulVecLin Mk).toContinuousLinearMap.continuous.comp_continuousOn
      ((continuousOn_controlTrajectory A ξ T (zohControl h uSeq)).mono hab_sub)
  have hg_int : IntervalIntegrable g volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr
      (hg_cont.mono (Icc_subset_Icc_right ht.2.le)).integrableOn_Icc
  refine ((intervalIntegral.integral_hasDerivAt_right hg_int
    ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    ((hg_cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds ht.1 ht.2))).const_add
    (x a)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  have ha_mem : a ∈ Icc 0 T := hab_sub (left_mem_Icc.mpr (ht.1.le.trans ht.2.le))
  have hr_mem : r ∈ Icc 0 T := hab_sub (Ioo_subset_Icc_self hr)
  have hsplit : (∫ s in (0 : ℝ)..r, plantPhi A (x s) *ᵥ zohControl h uSeq s) =
      (∫ s in (0 : ℝ)..a, plantPhi A (x s) *ᵥ zohControl h uSeq s) +
        ∫ s in a..r, plantPhi A (x s) *ᵥ zohControl h uSeq s :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ha_mem.1).mpr
        (hf_int.mono_set (Icc_subset_Icc_right ha_mem.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1.le).mpr
        (hf_int.mono_set (Icc_subset_Icc ha_mem.1 hr_mem.2)))).symm
  have hcongr : (∫ s in a..r, plantPhi A (x s) *ᵥ zohControl h uSeq s) = ∫ s in a..r, g s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1.le] at hs
    rw [zohControl_eq_on_Ico hh uSeq k ⟨hs.1, hs.2.trans_lt hr.2⟩, plantPhi_mulVec_eq_sum_smul]
  calc x r
    _ = ξ + ∫ s in (0 : ℝ)..r, plantPhi A (x s) *ᵥ zohControl h uSeq s := hx_eq r hr_mem
    _ = (ξ + ∫ s in (0 : ℝ)..a, plantPhi A (x s) *ᵥ zohControl h uSeq s) +
          ∫ s in a..r, plantPhi A (x s) *ᵥ zohControl h uSeq s := by rw [hsplit, add_assoc]
    _ = x a + ∫ s in a..r, g s := by rw [← hx_eq a ha_mem, hcongr]

/-! ### Forward Euler Discrete-Time System and Problem 4 -/

/-- One step of the forward Euler discretization `x + h Φ(x) u`. -/
@[expose] def eulerStep {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x : Fin n → ℝ) (u : Fin N → ℝ) : Fin n → ℝ :=
  x + h • (plantPhi A x *ᵥ u)

/-- Definitional unfolding of `eulerStep`. -/
theorem eulerStep_def {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x : Fin n → ℝ) (u : Fin N → ℝ) :
    eulerStep A h x u = x + h • (plantPhi A x *ᵥ u) := rfl

@[simp, grind =]
theorem eulerStep_apply {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x : Fin n → ℝ) (u : Fin N → ℝ) :
    eulerStep A h x u = x + h • (plantPhi A x *ᵥ u) := rfl

/-- Modewise sum expansion of the forward Euler step `x + h ∑ i, u_i (A_i x)`. -/
theorem eulerStep_eq_sum {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x : Fin n → ℝ) (u : Fin N → ℝ) :
    eulerStep A h x u = x + h • ∑ i : Fin N, u i • (A i *ᵥ x) := by
  rw [eulerStep_def, plantPhi_mulVec]

/-- Linear-combination expansion `x + h ((∑ i, u_i A_i) x)` of `eulerStep`. -/
theorem eulerStep_eq_sum_smul {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x : Fin n → ℝ) (u : Fin N → ℝ) :
    eulerStep A h x u = x + h • ((∑ i : Fin N, u i • A i) *ᵥ x) := by
  rw [eulerStep_def, plantPhi_mulVec_eq_sum_smul]

/-- Forward Euler discrete-time state trajectory `x[0], …, x[K]` starting at `x[0] = ξ`. -/
@[expose] def eulerTrajectory {n N K : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (h : ℝ) (uSeq : Fin K → Fin N → ℝ) (j : Fin (K + 1)) : Fin n → ℝ :=
  Nat.rec (motive := fun _ ↦ Fin n → ℝ) ξ
    (fun m prev ↦ if hm : m < K then eulerStep A h prev (uSeq ⟨m, hm⟩) else prev) j.1

private def eulerSeq {n N K : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (h : ℝ) (uSeq : Fin K → Fin N → ℝ) : ℕ → Fin n → ℝ
  | 0 => ξ
  | m + 1 =>
      if hm : m < K then eulerStep A h (eulerSeq A ξ h uSeq m) (uSeq ⟨m, hm⟩)
      else eulerSeq A ξ h uSeq m

private lemma eulerSeq_eq_eulerTrajectory {n N K : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (h : ℝ) (uSeq : Fin K → Fin N → ℝ) (j : Fin (K + 1)) :
    eulerSeq A ξ h uSeq j.1 = eulerTrajectory A ξ h uSeq j := by
  suffices h : ∀ m : ℕ, eulerSeq A ξ h uSeq m =
      Nat.rec (motive := fun _ ↦ Fin n → ℝ) ξ
        (fun m prev ↦ if hm : m < K then eulerStep A h prev (uSeq ⟨m, hm⟩) else prev) m from
    h j.1
  intro m
  induction m with
  | zero => rfl
  | succ m ih => simp only [eulerSeq, ih]

/-- Initial state `eulerTrajectory A ξ h uSeq 0 = ξ`. -/
@[simp, grind =]
theorem eulerTrajectory_zero {n N K : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (h : ℝ) (uSeq : Fin K → Fin N → ℝ) :
    eulerTrajectory A ξ h uSeq 0 = ξ := rfl

/-- One-step recurrence for `eulerTrajectory` along `k : Fin K`. -/
@[simp, grind =]
theorem eulerTrajectory_castSucc_succ {n N K : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (h : ℝ) (uSeq : Fin K → Fin N → ℝ) (k : Fin K) :
    eulerTrajectory A ξ h uSeq k.succ =
      eulerStep A h (eulerTrajectory A ξ h uSeq k.castSucc) (uSeq k) := by
  rw [← eulerSeq_eq_eulerTrajectory, ← eulerSeq_eq_eulerTrajectory]
  change eulerSeq A ξ h uSeq (k.1 + 1) = eulerStep A h (eulerSeq A ξ h uSeq k.1) (uSeq k)
  rw [eulerSeq, dite_eq_left k.isLt]

private lemma continuous_eulerSeq {n N K : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (h : ℝ) (m : ℕ) :
    Continuous (fun uSeq : Fin K → Fin N → ℝ ↦ eulerSeq A ξ h uSeq m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    by_cases hm : m < K
    · simp only [eulerSeq, dite_eq_left hm, eulerStep_eq_sum]
      have hsum : Continuous (fun uSeq : Fin K → Fin N → ℝ ↦
          ∑ i : Fin N, uSeq ⟨m, hm⟩ i • (A i *ᵥ eulerSeq A ξ h uSeq m)) :=
        continuous_finsetSum Finset.univ fun i _ ↦
          ((continuous_apply i).comp (continuous_apply ⟨m, hm⟩)).smul
            ((Matrix.mulVecLin (A i)).toContinuousLinearMap.continuous.comp ih)
      exact ih.add (hsum.const_smul h)
    · simp only [eulerSeq, dite_eq_right hm]
      exact ih

/-- Continuity of each discrete state `uSeq ↦ eulerTrajectory A ξ h uSeq j` on
`Fin K → Fin N → ℝ`. -/
theorem continuous_eulerTrajectory {n N K : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (h : ℝ) (j : Fin (K + 1)) :
    Continuous (fun uSeq : Fin K → Fin N → ℝ ↦ eulerTrajectory A ξ h uSeq j) := by
  have heq : (fun uSeq : Fin K → Fin N → ℝ ↦ eulerTrajectory A ξ h uSeq j) =
      fun uSeq ↦ eulerSeq A ξ h uSeq j.1 :=
    funext fun uSeq ↦ (eulerSeq_eq_eulerTrajectory A ξ h uSeq j).symm
  rw [heq]
  exact continuous_eulerSeq A ξ h j.1

/-- Discretized objective `x[K]ᵀ Q x[K] + λ h ∑_{l=0}^{K-1} ψ(u[l])` for forward Euler control. -/
@[expose] def eulerDiscretizedCost {n N K : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (h lam : ℝ)
    (ψ : (Fin N → ℝ) → ℝ) (uSeq : Fin K → Fin N → ℝ) : ℝ :=
  terminalCost Q (eulerTrajectory A ξ h uSeq (Fin.last K)) + lam * h * ∑ l : Fin K, ψ (uSeq l)

/-- Definitional unfolding of `eulerDiscretizedCost`. -/
theorem eulerDiscretizedCost_def {n N K : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (h lam : ℝ)
    (ψ : (Fin N → ℝ) → ℝ) (uSeq : Fin K → Fin N → ℝ) :
    eulerDiscretizedCost A Q ξ h lam ψ uSeq =
      terminalCost Q (eulerTrajectory A ξ h uSeq (Fin.last K)) +
        lam * h * ∑ l : Fin K, ψ (uSeq l) := rfl

@[simp, grind =]
theorem eulerDiscretizedCost_apply {n N K : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (h lam : ℝ)
    (ψ : (Fin N → ℝ) → ℝ) (uSeq : Fin K → Fin N → ℝ) :
    eulerDiscretizedCost A Q ξ h lam ψ uSeq =
      terminalCost Q (eulerTrajectory A ξ h uSeq (Fin.last K)) +
        lam * h * ∑ l : Fin K, ψ (uSeq l) := rfl

/-- Discrete-time admissibility: each step control `uSeq k` lies in `relaxedControlSet N`. -/
@[expose] def IsDiscreteAdmissibleSeq {K N : ℕ} (uSeq : Fin K → Fin N → ℝ) : Prop :=
  ∀ k : Fin K, uSeq k ∈ relaxedControlSet N

/-- Definitional unfolding of `IsDiscreteAdmissibleSeq`. -/
theorem isDiscreteAdmissibleSeq_def {K N : ℕ} (uSeq : Fin K → Fin N → ℝ) :
    IsDiscreteAdmissibleSeq uSeq = ∀ k : Fin K, uSeq k ∈ relaxedControlSet N := rfl

@[simp, grind =]
theorem isDiscreteAdmissibleSeq_iff {K N : ℕ} (uSeq : Fin K → Fin N → ℝ) :
    IsDiscreteAdmissibleSeq uSeq ↔ ∀ k : Fin K, uSeq k ∈ relaxedControlSet N := Iff.rfl

/-- Compactness of `{uSeq | IsDiscreteAdmissibleSeq uSeq}` via Tychonoff compactness. -/
theorem isCompact_discreteAdmissibleSeq (K N : ℕ) :
    IsCompact {uSeq : Fin K → Fin N → ℝ | IsDiscreteAdmissibleSeq uSeq} := by
  have heq : {uSeq : Fin K → Fin N → ℝ | IsDiscreteAdmissibleSeq uSeq} =
      Set.pi univ (fun _ : Fin K ↦ relaxedControlSet N) := by
    ext uSeq; simp [isDiscreteAdmissibleSeq_iff]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_relaxedControlSet

/-- Continuity of `eulerDiscretizedCost` on `{uSeq | IsDiscreteAdmissibleSeq uSeq}` when `ψ` is
continuous on `relaxedControlSet N`. -/
theorem continuousOn_eulerDiscretizedCost {n N K : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (h lam : ℝ) {ψ : (Fin N → ℝ) → ℝ}
    (hψ : ContinuousOn ψ (relaxedControlSet N)) :
    ContinuousOn (eulerDiscretizedCost A Q ξ h lam ψ)
      {uSeq : Fin K → Fin N → ℝ | IsDiscreteAdmissibleSeq uSeq} := by
  simp_rw [funext (eulerDiscretizedCost_apply A Q ξ h lam ψ), terminalCost_apply]
  have hx := continuous_eulerTrajectory A ξ h (Fin.last K)
  have hQx := (Matrix.mulVecLin Q).toContinuousLinearMap.continuous.comp hx
  have hterm : Continuous (fun uSeq : Fin K → Fin N → ℝ ↦
      eulerTrajectory A ξ h uSeq (Fin.last K) ⬝ᵥ
        Q *ᵥ eulerTrajectory A ξ h uSeq (Fin.last K)) :=
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i |>.comp hx).mul
      (continuous_apply i |>.comp hQx)
  have hreg : ContinuousOn (fun uSeq : Fin K → Fin N → ℝ ↦ ∑ l : Fin K, ψ (uSeq l))
      {uSeq | IsDiscreteAdmissibleSeq uSeq} :=
    continuousOn_finsetSum Finset.univ fun l _ ↦
      hψ.comp (continuous_apply l).continuousOn fun _ hu ↦ hu l
  exact hterm.continuousOn.add (continuousOn_const.mul hreg)

/-- Optimality predicate for the discretized forward Euler optimal control problem. -/
@[expose] def IsOptimalEulerControl {n N K : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (h lam : ℝ)
    (ψ : (Fin N → ℝ) → ℝ) (uSeqStar : Fin K → Fin N → ℝ) : Prop :=
  IsDiscreteAdmissibleSeq uSeqStar ∧ ∀ uSeq : Fin K → Fin N → ℝ,
    IsDiscreteAdmissibleSeq uSeq →
      eulerDiscretizedCost A Q ξ h lam ψ uSeqStar ≤ eulerDiscretizedCost A Q ξ h lam ψ uSeq

/-- Definitional unfolding of `IsOptimalEulerControl`. -/
theorem isOptimalEulerControl_def {n N K : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (h lam : ℝ)
    (ψ : (Fin N → ℝ) → ℝ) (uSeqStar : Fin K → Fin N → ℝ) :
    IsOptimalEulerControl A Q ξ h lam ψ uSeqStar =
      (IsDiscreteAdmissibleSeq uSeqStar ∧ ∀ uSeq : Fin K → Fin N → ℝ,
        IsDiscreteAdmissibleSeq uSeq →
          eulerDiscretizedCost A Q ξ h lam ψ uSeqStar ≤ eulerDiscretizedCost A Q ξ h lam ψ uSeq) :=
  rfl

@[simp, grind =]
theorem isOptimalEulerControl_iff {n N K : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (h lam : ℝ)
    (ψ : (Fin N → ℝ) → ℝ) (uSeqStar : Fin K → Fin N → ℝ) :
    IsOptimalEulerControl A Q ξ h lam ψ uSeqStar ↔
      IsDiscreteAdmissibleSeq uSeqStar ∧ ∀ uSeq : Fin K → Fin N → ℝ,
        IsDiscreteAdmissibleSeq uSeq →
          eulerDiscretizedCost A Q ξ h lam ψ uSeqStar ≤ eulerDiscretizedCost A Q ξ h lam ψ uSeq :=
  Iff.rfl

/-- Global existence of an optimal discrete control sequence whenever `N ≠ 0` and `ψ` is
continuous on `relaxedControlSet N`. -/
theorem exists_isOptimalEulerControl_of_continuousOn {n N K : ℕ} [NeZero N]
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (h lam : ℝ) {ψ : (Fin N → ℝ) → ℝ}
    (hψ : ContinuousOn ψ (relaxedControlSet N)) :
    ∃ uSeqStar : Fin K → Fin N → ℝ, IsOptimalEulerControl A Q ξ h lam ψ uSeqStar := by
  obtain ⟨u₀, hu₀⟩ := nonempty_relaxedControlSet (N := N)
  obtain ⟨uStar, huStar_mem, huStar_min⟩ := (isCompact_discreteAdmissibleSeq K N).exists_isMinOn
    ⟨fun _ ↦ u₀, fun _ ↦ hu₀⟩ (continuousOn_eulerDiscretizedCost A Q ξ h lam hψ)
  exact ⟨uStar, huStar_mem, fun uSeq huSeq ↦ huStar_min huSeq⟩

/-- Global existence of an optimal discrete control sequence for `l1MinusL2Psi`. -/
theorem exists_isOptimalEulerControl_l1MinusL2Psi {n N K : ℕ} [NeZero N]
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (h lam : ℝ) :
    ∃ uSeqStar : Fin K → Fin N → ℝ, IsOptimalEulerControl A Q ξ h lam l1MinusL2Psi uSeqStar :=
  exists_isOptimalEulerControl_of_continuousOn A Q ξ h lam continuous_l1MinusL2Psi.continuousOn

/-! ### Global $O(h)$ Forward Euler Consistency and Uniform Cost Convergence -/

/-- Sum of operator norms `∑ i, ‖A_i‖` controlling the affine plant vector field over the
simplex `relaxedControlSet N`. -/
@[expose] noncomputable def modeOperatorNormSum {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin N, ‖(Matrix.mulVecLin (A i)).toContinuousLinearMap‖

/-- Definitional unfolding of `modeOperatorNormSum`. -/
theorem modeOperatorNormSum_def {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    modeOperatorNormSum A = ∑ i : Fin N, ‖(Matrix.mulVecLin (A i)).toContinuousLinearMap‖ := rfl

theorem modeOperatorNormSum_nonneg {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ modeOperatorNormSum A :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private lemma norm_plantPhi_mulVec_le {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {v : Fin N → ℝ} (hv : v ∈ relaxedControlSet N) (z : Fin n → ℝ) :
    ‖plantPhi A z *ᵥ v‖ ≤ modeOperatorNormSum A * ‖z‖ := by
  rw [plantPhi_mulVec, modeOperatorNormSum_def, Finset.sum_mul]
  calc ‖∑ i : Fin N, v i • (A i *ᵥ z)‖
    _ ≤ ∑ i : Fin N, ‖v i • (A i *ᵥ z)‖ := norm_sum_le _ _
    _ = ∑ i : Fin N, |v i| * ‖(Matrix.mulVecLin (A i)).toContinuousLinearMap z‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]; rfl
    _ ≤ ∑ i : Fin N, 1 * (‖(Matrix.mulVecLin (A i)).toContinuousLinearMap‖ * ‖z‖) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul ((abs_of_nonneg (hv.1 i).1).symm ▸ (hv.1 i).2)
            ((Matrix.mulVecLin (A i)).toContinuousLinearMap.le_opNorm z)
            (norm_nonneg _) zero_le_one
    _ = ∑ i : Fin N, ‖(Matrix.mulVecLin (A i)).toContinuousLinearMap‖ * ‖z‖ := by simp

private lemma plantPhi_mulVec_sub {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (y z : Fin n → ℝ) (v : Fin N → ℝ) :
    plantPhi A (y - z) *ᵥ v = plantPhi A y *ᵥ v - plantPhi A z *ᵥ v := by
  rw [plantPhi_mulVec_eq_sum_smul, plantPhi_mulVec_eq_sum_smul, plantPhi_mulVec_eq_sum_smul,
    mulVec_sub]

/-- Explicit $O(h)$ global discretization constant depending only on `A`, `ξ`, and `T`. -/
@[expose] noncomputable def eulerGlobalErrorConst {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T : ℝ) : ℝ :=
  let M := modeOperatorNormSum A
  (Real.exp (M * T) - 1) * M * ‖ξ‖ * Real.exp (M * T)

/-- Definitional unfolding of `eulerGlobalErrorConst`. -/
theorem eulerGlobalErrorConst_def {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) (T : ℝ) :
    eulerGlobalErrorConst A ξ T =
      (Real.exp (modeOperatorNormSum A * T) - 1) * modeOperatorNormSum A * ‖ξ‖ *
        Real.exp (modeOperatorNormSum A * T) := rfl

theorem eulerGlobalErrorConst_nonneg {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ eulerGlobalErrorConst A ξ T := by
  rw [eulerGlobalErrorConst_def]
  have hM := modeOperatorNormSum_nonneg A
  exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hM hT))) hM)
    (norm_nonneg ξ)) (Real.exp_nonneg _)

/-- Uniform Grönwall a priori state bound along any simplex-valued zero-order-hold trajectory. -/
theorem norm_controlTrajectory_zohControl_le {n N K : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) {h : ℝ} (hh : 0 < h)
    (hK : 0 < K) {uSeq : Fin K → Fin N → ℝ} (hu : IsDiscreteAdmissibleSeq uSeq)
    {t : ℝ} (ht : t ∈ Icc 0 ((K : ℝ) * h)) :
    ‖controlTrajectory A ξ ((K : ℝ) * h) (zohControl h uSeq) t‖ ≤
      ‖ξ‖ * Real.exp (modeOperatorNormSum A * ((K : ℝ) * h)) := by
  let T : ℝ := (K : ℝ) * h
  let u := zohControl h uSeq
  let x := controlTrajectory A ξ T u
  let M : ℝ := modeOperatorNormSum A
  have hT : 0 ≤ T := mul_nonneg (Nat.cast_nonneg K) hh.le
  have hM : 0 ≤ M := modeOperatorNormSum_nonneg A
  have hx_eq := controlTrajectory_eq_add_intervalIntegral (A := A) (ξ := ξ) hT
    (aestronglyMeasurable_zohControl h uSeq _) (integrableOn_norm_zohControl hK h uSeq T)
  have hx_cont : ContinuousOn x (Icc 0 T) := continuousOn_controlTrajectory A ξ T u
  have hf_int := integrableOn_plantPhi_zohControl A ξ h (T := T) hK uSeq
  have hgr : ∀ r ∈ Icc 0 T, ‖x r‖ ≤ ‖ξ‖ + ∫ s in (0 : ℝ)..r, M * ‖x s‖ := by
    intro r hr
    have hfi : IntervalIntegrable (fun s ↦ plantPhi A (x s) *ᵥ u s) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hf_int.mono_set (Icc_subset_Icc_right hr.2))
    have hMi : IntervalIntegrable (fun s ↦ M * ‖x s‖) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (((hx_cont.mono (Icc_subset_Icc_right hr.2)).norm.const_mul M).integrableOn_Icc)
    calc ‖x r‖
      _ = ‖ξ + ∫ s in (0 : ℝ)..r, plantPhi A (x s) *ᵥ u s‖ := congrArg norm (hx_eq r hr)
      _ ≤ ‖ξ‖ + ‖∫ s in (0 : ℝ)..r, plantPhi A (x s) *ᵥ u s‖ := norm_add_le _ _
      _ ≤ ‖ξ‖ + ∫ s in (0 : ℝ)..r, ‖plantPhi A (x s) *ᵥ u s‖ := by
          gcongr; exact intervalIntegral.norm_integral_le_integral_norm hr.1
      _ ≤ ‖ξ‖ + ∫ s in (0 : ℝ)..r, M * ‖x s‖ := by
          gcongr; exact intervalIntegral.integral_mono_on hr.1 hfi.norm hMi fun s _ ↦
            norm_plantPhi_mulVec_le A (zohControl_mem_relaxedControlSet hK h hu s) (x s)
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (u := fun s ↦ ‖x s‖) (k := fun _ ↦ M) hx_cont.norm
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hM) hgr t ht
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t M] at hres
  exact hres.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hM)) (norm_nonneg ξ))

/-- Global $O(h)$ convergence bound between the forward Euler trajectory and the continuous-time
zero-order-hold trajectory at all grid nodes `k : Fin (K + 1)`, with constant
`eulerGlobalErrorConst` independent of `K` and `uSeq`. -/
theorem norm_eulerTrajectory_sub_controlTrajectory_zohControl_le {n N K : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) {h : ℝ} (hh : 0 < h)
    (hK : 0 < K) {uSeq : Fin K → Fin N → ℝ} (hu : IsDiscreteAdmissibleSeq uSeq)
    (k : Fin (K + 1)) :
    ‖eulerTrajectory A ξ h uSeq k -
        controlTrajectory A ξ ((K : ℝ) * h) (zohControl h uSeq) ((k : ℝ) * h)‖ ≤
      eulerGlobalErrorConst A ξ ((K : ℝ) * h) * h := by
  let T : ℝ := (K : ℝ) * h
  let u := zohControl h uSeq
  let x := controlTrajectory A ξ T u
  let M : ℝ := modeOperatorNormSum A
  have hT : 0 ≤ T := mul_nonneg (Nat.cast_nonneg K) hh.le
  have hM : 0 ≤ M := modeOperatorNormSum_nonneg A
  have hx_eq := controlTrajectory_eq_add_intervalIntegral (A := A) (ξ := ξ) hT
    (aestronglyMeasurable_zohControl h uSeq _) (integrableOn_norm_zohControl hK h uSeq T)
  have hx_cont : ContinuousOn x (Icc 0 T) := continuousOn_controlTrajectory A ξ T u
  have hf_int := integrableOn_plantPhi_zohControl A ξ h (T := T) hK uSeq
  let α : ℝ := M * h
  let β : ℝ := M * ‖ξ‖ * Real.exp (M * T) * h
  have hα : 0 ≤ α := mul_nonneg hM hh.le
  have hβ : 0 ≤ β := by positivity
  have hstep (m : ℕ) (hm : m ≤ K) :
      ‖eulerSeq A ξ h uSeq m - x ((m : ℝ) * h)‖ ≤ ((1 + α) ^ m - 1) * β := by
    induction m with
    | zero => simp [eulerSeq, x, controlTrajectory_zero]
    | succ m ih =>
      have hm_lt : m < K := hm
      let kf : Fin K := ⟨m, hm_lt⟩
      let a : ℝ := (m : ℝ) * h
      let b : ℝ := ((m : ℝ) + 1) * h
      have ha_mem : a ∈ Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg m) hh.le,
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_lt hm_lt)) hh.le⟩
      have hb_mem : b ∈ Icc 0 T := ⟨mul_nonneg (by positivity) hh.le,
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hm_lt) hh.le⟩
      have hab : a ≤ b := by dsimp [a, b]; nlinarith [hh.le]
      have hba : b - a = h := by dsimp [a, b]; ring
      have hx_a : x a = ξ + ∫ τ in (0 : ℝ)..a, plantPhi A (x τ) *ᵥ u τ := hx_eq a ha_mem
      have hsub_int : IntervalIntegrable (fun τ ↦ plantPhi A (x τ) *ᵥ u τ) volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (hf_int.mono_set (Icc_subset_Icc ha_mem.1 hb_mem.2))
      have hsplit : (∫ τ in (0 : ℝ)..b, plantPhi A (x τ) *ᵥ u τ) =
          (∫ τ in (0 : ℝ)..a, plantPhi A (x τ) *ᵥ u τ) +
            ∫ τ in a..b, plantPhi A (x τ) *ᵥ u τ :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ha_mem.1).mpr
            (hf_int.mono_set (Icc_subset_Icc_right ha_mem.2))) hsub_int).symm
      have hx_ab : x b = x a + ∫ τ in a..b, plantPhi A (x τ) *ᵥ uSeq kf := by
        have hcongr : ∀ᵐ τ : ℝ, τ ∈ uIoc a b → plantPhi A (x τ) *ᵥ u τ =
            plantPhi A (x τ) *ᵥ uSeq kf := by
          filter_upwards [(by simp [ae_iff, measure_singleton] : ∀ᵐ τ : ℝ, τ ≠ b)]
            with τ hτn hτ_mem
          rw [uIoc_of_le hab] at hτ_mem
          rw [show u τ = uSeq kf from
            zohControl_eq_on_Ico hh uSeq kf ⟨hτ_mem.1.le, hτ_mem.2.lt_of_ne hτn⟩]
        calc x b = ξ + ∫ τ in (0 : ℝ)..b, plantPhi A (x τ) *ᵥ u τ := hx_eq b hb_mem
          _ = x a + ∫ τ in a..b, plantPhi A (x τ) *ᵥ u τ := by rw [hsplit, ← add_assoc, ← hx_a]
          _ = x a + ∫ τ in a..b, plantPhi A (x τ) *ᵥ uSeq kf := by
              rw [intervalIntegral.integral_congr_ae hcongr]
      have hx_inc (τ : ℝ) (hτ : τ ∈ Icc a b) :
          ‖x a - x τ‖ ≤ h * M * ‖ξ‖ * Real.exp (M * T) := by
        have hτ_mem : τ ∈ Icc 0 T := ⟨ha_mem.1.trans hτ.1, hτ.2.trans hb_mem.2⟩
        have hfiτ : IntervalIntegrable (fun s ↦ plantPhi A (x s) *ᵥ u s) volume a τ :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
            (hf_int.mono_set (Icc_subset_Icc ha_mem.1 hτ_mem.2))
        have hsplitτ : (∫ s in (0 : ℝ)..τ, plantPhi A (x s) *ᵥ u s) =
            (∫ s in (0 : ℝ)..a, plantPhi A (x s) *ᵥ u s) +
              ∫ s in a..τ, plantPhi A (x s) *ᵥ u s :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ha_mem.1).mpr
              (hf_int.mono_set (Icc_subset_Icc_right ha_mem.2))) hfiτ).symm
        have hx_τ : x τ = ξ + ∫ s in (0 : ℝ)..τ, plantPhi A (x s) *ᵥ u s := hx_eq τ hτ_mem
        have hdiffτ : x a - x τ = -∫ s in a..τ, plantPhi A (x s) *ᵥ u s := by
          rw [hx_τ, hx_a, hsplitτ]; abel
        calc ‖x a - x τ‖
          _ = ‖∫ s in a..τ, plantPhi A (x s) *ᵥ u s‖ := by rw [hdiffτ, norm_neg]
          _ ≤ ∫ s in a..τ, ‖plantPhi A (x s) *ᵥ u s‖ :=
              intervalIntegral.norm_integral_le_integral_norm hτ.1
          _ ≤ ∫ _ in a..τ, M * (‖ξ‖ * Real.exp (M * T)) := by
              refine intervalIntegral.integral_mono_on hτ.1 hfiτ.norm intervalIntegrable_const
                fun s hs ↦ (norm_plantPhi_mulVec_le A
                  (zohControl_mem_relaxedControlSet hK h hu s) (x s)).trans
                  (mul_le_mul_of_nonneg_left (norm_controlTrajectory_zohControl_le A ξ hh hK hu
                    ⟨ha_mem.1.trans hs.1, hs.2.trans hτ_mem.2⟩) hM)
          _ = (τ - a) * (M * (‖ξ‖ * Real.exp (M * T))) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ h * (M * (‖ξ‖ * Real.exp (M * T))) :=
              mul_le_mul_of_nonneg_right (by linarith [hτ.2, hba]) (by positivity)
          _ = h * M * ‖ξ‖ * Real.exp (M * T) := by ring
      let xE := eulerSeq A ξ h uSeq m
      have hsucc : eulerSeq A ξ h uSeq (m + 1) = xE + h • (plantPhi A xE *ᵥ uSeq kf) := by
        rw [eulerSeq, dite_eq_left hm_lt, eulerStep_def]
      have hx_ab_int : IntervalIntegrable (fun τ ↦ plantPhi A (x τ) *ᵥ uSeq kf) volume a b := by
        simp_rw [plantPhi_mulVec_eq_sum_smul]
        let Mk := ∑ i : Fin N, uSeq kf i • A i
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
          (((Matrix.mulVecLin Mk).toContinuousLinearMap.continuous.comp_continuousOn
            (hx_cont.mono (Icc_subset_Icc ha_mem.1 hb_mem.2))).integrableOn_Icc)
      have hrem_int :
          IntervalIntegrable (fun τ ↦ plantPhi A (x a - x τ) *ᵥ uSeq kf) volume a b := by
        have heq : (fun τ ↦ plantPhi A (x a - x τ) *ᵥ uSeq kf) =
            fun τ ↦ plantPhi A (x a) *ᵥ uSeq kf - plantPhi A (x τ) *ᵥ uSeq kf :=
          funext fun τ ↦ plantPhi_mulVec_sub A (x a) (x τ) (uSeq kf)
        exact heq ▸ intervalIntegrable_const.sub hx_ab_int
      have hint_const : h • (plantPhi A (x a) *ᵥ uSeq kf) =
          ∫ _ in a..b, plantPhi A (x a) *ᵥ uSeq kf := by rw [intervalIntegral.integral_const, hba]
      have herr_eq : eulerSeq A ξ h uSeq (m + 1) - x (((m + 1 : ℕ) : ℝ) * h) =
          ((xE - x a) + h • (plantPhi A (xE - x a) *ᵥ uSeq kf)) +
            ∫ τ in a..b, plantPhi A (x a - x τ) *ᵥ uSeq kf := by
        have hcastb : (((m + 1 : ℕ) : ℝ) * h) = b := by push_cast; rfl
        have h1 : plantPhi A xE *ᵥ uSeq kf =
            plantPhi A (xE - x a) *ᵥ uSeq kf + plantPhi A (x a) *ᵥ uSeq kf := by
          rw [plantPhi_mulVec_sub, sub_add_cancel]
        have h2 : (∫ _ in a..b, plantPhi A (x a) *ᵥ uSeq kf) -
            (∫ τ in a..b, plantPhi A (x τ) *ᵥ uSeq kf) =
            ∫ τ in a..b, plantPhi A (x a - x τ) *ᵥ uSeq kf := by
          rw [← intervalIntegral.integral_sub intervalIntegrable_const hx_ab_int]
          exact intervalIntegral.integral_congr fun τ _ ↦
            (plantPhi_mulVec_sub A (x a) (x τ) (uSeq kf)).symm
        rw [hcastb, hsucc, hx_ab, h1, smul_add, hint_const]
        calc (xE + (h • (plantPhi A (xE - x a) *ᵥ uSeq kf) +
              ∫ _ in a..b, plantPhi A (x a) *ᵥ uSeq kf)) -
            (x a + ∫ τ in a..b, plantPhi A (x τ) *ᵥ uSeq kf)
          _ = ((xE - x a) + h • (plantPhi A (xE - x a) *ᵥ uSeq kf)) +
              ((∫ _ in a..b, plantPhi A (x a) *ᵥ uSeq kf) -
                ∫ τ in a..b, plantPhi A (x τ) *ᵥ uSeq kf) := by abel
          _ = _ := by rw [h2]
      have hterm1 : ‖(xE - x a) + h • (plantPhi A (xE - x a) *ᵥ uSeq kf)‖ ≤
          (1 + α) * ‖xE - x a‖ := by
        calc ‖(xE - x a) + h • (plantPhi A (xE - x a) *ᵥ uSeq kf)‖
          _ ≤ ‖xE - x a‖ + ‖h • (plantPhi A (xE - x a) *ᵥ uSeq kf)‖ := norm_add_le _ _
          _ = ‖xE - x a‖ + h * ‖plantPhi A (xE - x a) *ᵥ uSeq kf‖ := by
              rw [norm_smul, Real.norm_of_nonneg hh.le]
          _ ≤ ‖xE - x a‖ + h * (M * ‖xE - x a‖) := by
              gcongr; exact norm_plantPhi_mulVec_le A (hu kf) (xE - x a)
          _ = (1 + α) * ‖xE - x a‖ := by dsimp [α]; ring
      have hterm2 : ‖∫ τ in a..b, plantPhi A (x a - x τ) *ᵥ uSeq kf‖ ≤ α * β := by
        calc ‖∫ τ in a..b, plantPhi A (x a - x τ) *ᵥ uSeq kf‖
          _ ≤ ∫ τ in a..b, ‖plantPhi A (x a - x τ) *ᵥ uSeq kf‖ :=
              intervalIntegral.norm_integral_le_integral_norm hab
          _ ≤ ∫ _ in a..b, M * (h * M * ‖ξ‖ * Real.exp (M * T)) :=
              intervalIntegral.integral_mono_on hab hrem_int.norm intervalIntegrable_const
                fun τ hτ ↦ (norm_plantPhi_mulVec_le A (hu kf) (x a - x τ)).trans
                  (mul_le_mul_of_nonneg_left (hx_inc τ hτ) hM)
          _ = α * β := by rw [intervalIntegral.integral_const, hba, smul_eq_mul]; dsimp [α, β]; ring
      have hih : ‖xE - x a‖ ≤ ((1 + α) ^ m - 1) * β := ih (Nat.le_of_lt hm_lt)
      calc ‖eulerSeq A ξ h uSeq (m + 1) - x (((m + 1 : ℕ) : ℝ) * h)‖
        _ ≤ ‖(xE - x a) + h • (plantPhi A (xE - x a) *ᵥ uSeq kf)‖ +
            ‖∫ τ in a..b, plantPhi A (x a - x τ) *ᵥ uSeq kf‖ := by
            rw [herr_eq]; exact norm_add_le _ _
        _ ≤ (1 + α) * ‖xE - x a‖ + α * β := add_le_add hterm1 hterm2
        _ ≤ (1 + α) * (((1 + α) ^ m - 1) * β) + α * β := by gcongr
        _ = ((1 + α) ^ (m + 1) - 1) * β := by ring
  have hpow : (1 + α) ^ (k : ℕ) ≤ Real.exp (M * T) := by
    have h1 : (1 + α) ^ (k : ℕ) ≤ Real.exp α ^ (k : ℕ) :=
      pow_le_pow_left₀ (add_nonneg zero_le_one hα) (by linarith [Real.add_one_le_exp α]) _
    have h2 : Real.exp α ^ (k : ℕ) = Real.exp ((k : ℝ) * α) := by rw [← Real.exp_nat_mul, mul_comm]
    have h3 : (k : ℝ) * α ≤ M * T := by
      have hk_le : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      calc (k : ℝ) * α = M * ((k : ℝ) * h) := by dsimp [α]; ring
        _ ≤ M * ((K : ℝ) * h) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_le hh.le) hM
    exact h1.trans (h2.symm ▸ Real.exp_le_exp.mpr h3)
  rw [← eulerSeq_eq_eulerTrajectory]
  refine (hstep k.1 (Nat.le_of_lt_succ k.isLt)).trans ?_
  calc ((1 + α) ^ (k : ℕ) - 1) * β
    _ ≤ (Real.exp (M * T) - 1) * β := mul_le_mul_of_nonneg_right (sub_le_sub_right hpow 1) hβ
    _ = eulerGlobalErrorConst A ξ T * h := by rw [eulerGlobalErrorConst_def]; dsimp [β]; ring

/-- Fixed-horizon `h = T / K` variant of the $O(h)$ forward Euler global consistency bound. -/
theorem norm_eulerTrajectory_sub_controlTrajectory_zohControl_div_le {n N K : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) {T : ℝ} (hT : 0 < T)
    (hK : 1 ≤ K) {uSeq : Fin K → Fin N → ℝ} (hu : IsDiscreteAdmissibleSeq uSeq)
    (k : Fin (K + 1)) :
    ‖eulerTrajectory A ξ (T / K) uSeq k -
        controlTrajectory A ξ T (zohControl (T / K) uSeq) ((k : ℝ) * (T / K))‖ ≤
      eulerGlobalErrorConst A ξ T * (T / K) := by
  have hK_pos : 0 < K := hK
  have hh : 0 < T / (K : ℝ) := div_pos hT (Nat.cast_pos.mpr hK_pos)
  have hKT : (K : ℝ) * (T / (K : ℝ)) = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hK_pos.ne')
  simpa only [hKT] using
    norm_eulerTrajectory_sub_controlTrajectory_zohControl_le A ξ hh hK_pos hu k

/-- Explicit $O(1/K)$ cost-difference bound between `eulerDiscretizedCost` and `relaxedCost`. -/
@[expose] noncomputable def eulerCostErrorConst {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) : ℝ :=
  let M := modeOperatorNormSum A
  let R := ‖ξ‖ * Real.exp (M * T) + eulerGlobalErrorConst A ξ T * T
  2 * (n : ℝ) * ‖(Matrix.mulVecLin Q).toContinuousLinearMap‖ * R * eulerGlobalErrorConst A ξ T

/-- Definitional unfolding of `eulerCostErrorConst`. -/
theorem eulerCostErrorConst_def {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) (T : ℝ) :
    eulerCostErrorConst A Q ξ T =
      2 * (n : ℝ) * ‖(Matrix.mulVecLin Q).toContinuousLinearMap‖ *
        (‖ξ‖ * Real.exp (modeOperatorNormSum A * T) + eulerGlobalErrorConst A ξ T * T) *
        eulerGlobalErrorConst A ξ T := rfl

theorem eulerCostErrorConst_nonneg {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ eulerCostErrorConst A Q ξ T := by
  rw [eulerCostErrorConst_def]
  have hC := eulerGlobalErrorConst_nonneg A ξ hT
  have hR : 0 ≤ ‖ξ‖ * Real.exp (modeOperatorNormSum A * T) + eulerGlobalErrorConst A ξ T * T :=
    add_nonneg (mul_nonneg (norm_nonneg ξ) (Real.exp_nonneg _)) (mul_nonneg hC hT)
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) hR) hC

private lemma abs_dotProduct_le {n : ℕ} (x y : Fin n → ℝ) :
    |x ⬝ᵥ y| ≤ (n : ℝ) * ‖x‖ * ‖y‖ := by
  calc |x ⬝ᵥ y| = |∑ i : Fin n, x i * y i| := rfl
    _ ≤ ∑ i : Fin n, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, ‖x i‖ * ‖y i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ∑ _ : Fin n, ‖x‖ * ‖y‖ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i)
          (norm_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * ‖x‖ * ‖y‖ := by simp [mul_assoc]

/-- Quantitative $O(1/K)$ cost-difference bound between the Euler discretized cost and the
continuous-time relaxed cost evaluated at the corresponding zero-order-hold control. -/
theorem abs_eulerDiscretizedCost_sub_relaxedCost_le {n N K : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) {T : ℝ} (hT : 0 < T) (lam : ℝ) (ψ : (Fin N → ℝ) → ℝ)
    (hK : 1 ≤ K) {uSeq : Fin K → Fin N → ℝ} (hu : IsDiscreteAdmissibleSeq uSeq) :
    |eulerDiscretizedCost A Q ξ (T / K) lam ψ uSeq -
        relaxedCost A Q ξ T lam ψ (zohControl (T / K) uSeq)| ≤
      eulerCostErrorConst A Q ξ T * (T / K) := by
  have hK_pos : 0 < K := hK
  have hh : 0 < T / (K : ℝ) := div_pos hT (Nat.cast_pos.mpr hK_pos)
  have hKT : (K : ℝ) * (T / (K : ℝ)) = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hK_pos.ne')
  let xE := eulerTrajectory A ξ (T / K) uSeq (Fin.last K)
  let xC := controlTrajectory A ξ T (zohControl (T / K) uSeq) T
  have hreg : regularizationTerm T ψ (zohControl (T / K) uSeq) =
      (T / K) * ∑ l : Fin K, ψ (uSeq l) := by
    have heq := regularizationTerm_zohControl_eq hh uSeq ψ; rwa [hKT] at heq
  have hcost_diff : eulerDiscretizedCost A Q ξ (T / K) lam ψ uSeq -
      relaxedCost A Q ξ T lam ψ (zohControl (T / K) uSeq) =
      terminalCost Q xE - terminalCost Q xC := by
    rw [eulerDiscretizedCost_def, relaxedCost_def, controlTerminalCost_def, hreg]
    change terminalCost Q xE + lam * (T / K) * ∑ l : Fin K, ψ (uSeq l) -
      (terminalCost Q xC + lam * ((T / K) * ∑ l : Fin K, ψ (uSeq l))) = _; ring
  have hquad : terminalCost Q xE - terminalCost Q xC =
      (xE - xC) ⬝ᵥ Q *ᵥ xE + xC ⬝ᵥ Q *ᵥ (xE - xC) := by
    rw [terminalCost_apply, terminalCost_apply, sub_dotProduct, mulVec_sub, dotProduct_sub]; ring
  have h_err : ‖xE - xC‖ ≤ eulerGlobalErrorConst A ξ T * (T / K) := by
    simpa only [Fin.val_last, hKT] using
      norm_eulerTrajectory_sub_controlTrajectory_zohControl_div_le A ξ hT hK hu (Fin.last K)
  have h_xC : ‖xC‖ ≤ ‖ξ‖ * Real.exp (modeOperatorNormSum A * T) := by
    simpa only [hKT] using
      norm_controlTrajectory_zohControl_le A ξ hh hK_pos hu ⟨hT.le, le_of_eq hKT.symm⟩
  have h_div_le : T / (K : ℝ) ≤ T := div_le_self hT.le (by exact_mod_cast hK)
  have hC : 0 ≤ eulerGlobalErrorConst A ξ T := eulerGlobalErrorConst_nonneg A ξ hT.le
  let R : ℝ := ‖ξ‖ * Real.exp (modeOperatorNormSum A * T) + eulerGlobalErrorConst A ξ T * T
  have h_xC_R : ‖xC‖ ≤ R := h_xC.trans (le_add_of_nonneg_right (mul_nonneg hC hT.le))
  have h_xE_R : ‖xE‖ ≤ R := by
    dsimp [R]
    calc ‖xE‖ = ‖xC + (xE - xC)‖ := by congr 1; abel
      _ ≤ ‖xC‖ + ‖xE - xC‖ := norm_add_le _ _
      _ ≤ ‖ξ‖ * Real.exp (modeOperatorNormSum A * T) + eulerGlobalErrorConst A ξ T * (T / K) :=
          add_le_add h_xC h_err
      _ ≤ ‖ξ‖ * Real.exp (modeOperatorNormSum A * T) + eulerGlobalErrorConst A ξ T * T := by
          gcongr
  let MQ : ℝ := ‖(Matrix.mulVecLin Q).toContinuousLinearMap‖
  have hR : 0 ≤ R := (norm_nonneg xC).trans h_xC_R
  have hQxE : ‖Q *ᵥ xE‖ ≤ MQ * R :=
    ((Matrix.mulVecLin Q).toContinuousLinearMap.le_opNorm xE).trans
      (mul_le_mul_of_nonneg_left h_xE_R (norm_nonneg _))
  have hQdiff : ‖Q *ᵥ (xE - xC)‖ ≤ MQ * ‖xE - xC‖ :=
    (Matrix.mulVecLin Q).toContinuousLinearMap.le_opNorm (xE - xC)
  rw [hcost_diff, hquad]
  calc |(xE - xC) ⬝ᵥ Q *ᵥ xE + xC ⬝ᵥ Q *ᵥ (xE - xC)|
    _ ≤ |(xE - xC) ⬝ᵥ Q *ᵥ xE| + |xC ⬝ᵥ Q *ᵥ (xE - xC)| := abs_add_le _ _
    _ ≤ (n : ℝ) * ‖xE - xC‖ * ‖Q *ᵥ xE‖ + (n : ℝ) * ‖xC‖ * ‖Q *ᵥ (xE - xC)‖ :=
        add_le_add (abs_dotProduct_le _ _) (abs_dotProduct_le _ _)
    _ ≤ (n : ℝ) * ‖xE - xC‖ * (MQ * R) + (n : ℝ) * R * (MQ * ‖xE - xC‖) := by
        gcongr
    _ = 2 * (n : ℝ) * MQ * R * ‖xE - xC‖ := by ring
    _ ≤ 2 * (n : ℝ) * MQ * R * (eulerGlobalErrorConst A ξ T * (T / K)) := by gcongr
    _ = eulerCostErrorConst A Q ξ T * (T / K) := by
        rw [eulerCostErrorConst_def]; dsimp [MQ, R]; ring

/-- Uniform convergence over all discrete admissible sequences `IsDiscreteAdmissibleSeq` of
`eulerDiscretizedCost` to `relaxedCost` along `zohControl (T / K)` as `K → ∞`. -/
theorem tendsto_eulerDiscretizedCost_sub_relaxedCost_uniform {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) {T : ℝ} (hT : 0 < T) (lam : ℝ) (ψ : (Fin N → ℝ) → ℝ) :
    ∀ ε > 0, ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ uSeq : Fin K → Fin N → ℝ,
      IsDiscreteAdmissibleSeq uSeq →
      |eulerDiscretizedCost A Q ξ (T / K) lam ψ uSeq -
        relaxedCost A Q ξ T lam ψ (zohControl (T / K) uSeq)| < ε := by
  intro ε hε
  let D : ℝ := eulerCostErrorConst A Q ξ T * T
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (D / ε)
  refine ⟨max K₀ 1, le_max_right K₀ 1, fun K hK uSeq hu ↦ ?_⟩
  have hK1 : 1 ≤ K := (le_max_right K₀ 1).trans hK
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hD_lt : D / ε < (K : ℝ) := hK₀.trans_le (by exact_mod_cast (le_max_left K₀ 1).trans hK)
  have hDK_lt : D / (K : ℝ) < ε :=
    (div_lt_iff₀ hK_pos).mpr ((div_lt_iff₀ hε).mp hD_lt |>.trans_eq (mul_comm _ _))
  have hmul : eulerCostErrorConst A Q ξ T * (T / (K : ℝ)) = D / (K : ℝ) := by dsimp [D]; ring
  exact (abs_eulerDiscretizedCost_sub_relaxedCost_le A Q ξ hT lam ψ hK1 hu).trans_lt
    (hmul ▸ hDK_lt)

/-- Sequential `Tendsto` form of uniform cost convergence for any family of discrete admissible
sequences `uSeq K`. -/
theorem tendsto_eulerDiscretizedCost_sub_relaxedCost_seq {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin n → ℝ) {T : ℝ} (hT : 0 < T) (lam : ℝ) (ψ : (Fin N → ℝ) → ℝ)
    (uSeq : ∀ K : ℕ, Fin K → Fin N → ℝ) (hu : ∀ K : ℕ, IsDiscreteAdmissibleSeq (uSeq K)) :
    Tendsto (fun K : ℕ ↦
        |eulerDiscretizedCost A Q ξ (T / K) lam ψ (uSeq K) -
          relaxedCost A Q ξ T lam ψ (zohControl (T / K) (uSeq K))|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, _, hK₀⟩ :=
    tendsto_eulerDiscretizedCost_sub_relaxedCost_uniform A Q ξ hT lam ψ ε hε
  refine ⟨K₀, fun K hK ↦ ?_⟩
  simpa only [Real.dist_eq, sub_zero, abs_abs] using hK₀ K hK (uSeq K) (hu K)

/-! ### Positive Real Eigenmodes, Divergence, and Two- and Three-Mode Benchmarks -/

/-- A square matrix `M` has a positive real eigenmode if `M *ᵥ v = μ • v` for some `μ > 0`
and nonzero eigenvector `v ≠ 0`. -/
@[expose] def HasPositiveRealEigenmode {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (μ : ℝ) (v : Fin n → ℝ), 0 < μ ∧ v ≠ 0 ∧ M *ᵥ v = μ • v

/-- Definitional unfolding of `HasPositiveRealEigenmode`. -/
theorem hasPositiveRealEigenmode_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    HasPositiveRealEigenmode M =
      ∃ (μ : ℝ) (v : Fin n → ℝ), 0 < μ ∧ v ≠ 0 ∧ M *ᵥ v = μ • v := rfl

@[simp, grind =]
theorem hasPositiveRealEigenmode_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    HasPositiveRealEigenmode M ↔
      ∃ (μ : ℝ) (v : Fin n → ℝ), 0 < μ ∧ v ≠ 0 ∧ M *ᵥ v = μ • v := Iff.rfl

/-- An eigenmode `x(t) = exp (μ t) • v` with `M *ᵥ v = μ • v` solves the autonomous linear
ODE `ẋ(t) = M x(t)` classically at every `t : ℝ`. -/
theorem hasDerivAt_eigenmode {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {v : Fin n → ℝ}
    (hv : M *ᵥ v = μ • v) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s) • v) (M *ᵥ (Real.exp (μ * t) • v)) t := by
  have hsmul : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s) • v)
      ((Real.exp (μ * t) * μ) • v) t :=
    ((((hasDerivAt_id t).const_mul μ).congr_deriv (mul_one μ)).exp).smul_const v
  refine hsmul.congr_deriv ?_
  rw [mulVec_smul, hv, smul_smul, mul_comm]

/-- For `0 < μ` and `v ≠ 0`, the norm of `t ↦ exp (μ t) • v` diverges to `+∞` as `t → +∞`. -/
theorem tendsto_norm_eigenmode_atTop {n : ℕ} {μ : ℝ} {v : Fin n → ℝ}
    (hμ : 0 < μ) (hv : v ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖Real.exp (μ * t) • v‖) atTop atTop := by
  have heq : (fun t : ℝ ↦ ‖Real.exp (μ * t) • v‖) = fun t : ℝ ↦ Real.exp (μ * t) * ‖v‖ := by
    ext t; rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [heq]
  exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hμ)).atTop_mul_const
    (norm_pos_iff.mpr hv)

/-- Any matrix with a positive real eigenmode admits a nonzero-initial autonomous trajectory
whose norm diverges to `+∞`. -/
theorem exists_unstable_trajectory_of_hasPositiveRealEigenmode {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : HasPositiveRealEigenmode M) :
    ∃ x : ℝ → Fin n → ℝ, x 0 ≠ 0 ∧ (∀ t : ℝ, HasDerivAt x (M *ᵥ x t) t) ∧
      Tendsto (fun t : ℝ ↦ ‖x t‖) atTop atTop := by
  obtain ⟨μ, v, hμ, hv_ne, hv_eq⟩ := hM
  refine ⟨fun t ↦ Real.exp (μ * t) • v, by simpa using hv_ne,
    hasDerivAt_eigenmode hv_eq, tendsto_norm_eigenmode_atTop hμ hv_ne⟩

/-- Determinant instability criterion in dimension 2: every `2 × 2` real matrix with
`M.det < 0` has a positive real eigenmode. -/
theorem hasPositiveRealEigenmode_of_det_neg {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det < 0) :
    HasPositiveRealEigenmode M := by
  rw [hasPositiveRealEigenmode_iff]
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  have hdet' : a * d - b * c < 0 := by simpa only [Matrix.det_fin_two] using hdet
  by_cases hb : b = 0
  · have had : a * d < 0 := by rw [hb, zero_mul, sub_zero] at hdet'; exact hdet'
    by_cases hd : 0 < d
    · refine ⟨d, ![0, 1], hd, fun h0 ↦ ?_, ?_⟩
      · have := congrFun h0 1; norm_num at this
      · ext i; fin_cases i <;> simp [mulVec, dotProduct, b, d, hb]
    · have ha : 0 < a := by
        by_contra ha0; push Not at ha0
        linarith [mul_nonneg_of_nonpos_of_nonpos ha0 (not_lt.mp hd)]
      refine ⟨a, ![a - d, c], ha,
        fun h0 ↦ (by linarith : a - d ≠ 0) (by simpa using congrFun h0 0), ?_⟩
      ext i; fin_cases i
      · simp [mulVec, dotProduct, a, b, d, hb]
      · simp [mulVec, dotProduct, a, c, d]; ring
  · let Δ : ℝ := (a - d) ^ 2 + 4 * b * c
    have hΔ_gt : (a + d) ^ 2 < Δ := by dsimp [Δ]; linarith
    have hΔ_pos : 0 < Δ := (sq_nonneg (a + d)).trans_lt hΔ_gt
    have hsqrt_gt : |a + d| < Real.sqrt Δ := by
      have := Real.sqrt_lt_sqrt (sq_nonneg (a + d)) hΔ_gt
      rwa [Real.sqrt_sq_eq_abs] at this
    let μ : ℝ := ((a + d) + Real.sqrt Δ) / 2
    have hμ_pos : 0 < μ := by
      have h1 : -(a + d) ≤ |a + d| := neg_le_abs (a + d); dsimp [μ]; linarith
    have hchar : (μ - a) * (μ - d) = b * c := by
      have h2 : (2 * μ - (a + d)) ^ 2 = Δ := by
        calc (2 * μ - (a + d)) ^ 2 = Real.sqrt Δ ^ 2 := by dsimp [μ]; ring_nf
          _ = Δ := Real.sq_sqrt hΔ_pos.le
      dsimp [Δ] at h2; linarith
    refine ⟨μ, ![b, μ - a], hμ_pos, fun h0 ↦ hb (by simpa using congrFun h0 0), ?_⟩
    ext i; fin_cases i
    · simp [mulVec, dotProduct, a, b]; ring
    · simp [mulVec, dotProduct]; linarith

/-- First mode matrix `[[-3, 1], [1, 2]]` of the two-mode and three-mode benchmarks. -/
@[expose] def example1Matrix0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -3 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2

/-- Second mode matrix `[[1, -1/2], [-3, -5]]` of the two-mode benchmark. -/
@[expose] noncomputable def example1Matrix1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -1 / 2 | 1, 0 => -3 | 1, 1 => -5

/-- Mode matrix family for the two-mode benchmark. -/
@[expose] noncomputable def example1Modes : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![example1Matrix0, example1Matrix1]

/-- Common initial state `[-3, 3]` for both numerical benchmarks. -/
@[expose] def exampleInitState : Fin 2 → ℝ := ![-3, 3]

/-- Identity terminal weighting matrix `Q = I` for both numerical benchmarks. -/
@[expose] def exampleWeightMat : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Euler discretization step `h = 0.1` for both numerical benchmarks. -/
@[expose] noncomputable def exampleStep : ℝ := 1 / 10

/-- Prediction horizon length `K = 10` for both numerical benchmarks. -/
@[expose] def exampleHorizonSteps : ℕ := 10

/-- Regularization parameter `λ = 1` for the two-mode benchmark. -/
@[expose] def example1Lambda : ℝ := 1

@[simp, grind =]
theorem det_example1Matrix0 : example1Matrix0.det = -7 := by
  rw [Matrix.det_fin_two]; simp [example1Matrix0]; norm_num

@[simp, grind =]
theorem det_example1Matrix1 : example1Matrix1.det = -13 / 2 := by
  rw [Matrix.det_fin_two]; simp [example1Matrix1]; norm_num

/-- Both mode matrices of the two-mode benchmark have positive real eigenmodes. -/
theorem hasPositiveRealEigenmode_example1Modes (i : Fin 2) :
    HasPositiveRealEigenmode (example1Modes i) := by
  fin_cases i
  · exact hasPositiveRealEigenmode_of_det_neg (by simp [example1Modes])
  · exact hasPositiveRealEigenmode_of_det_neg (by simp [example1Modes]; norm_num)

/-- Positive definiteness of the terminal weighting matrix `exampleWeightMat = I`. -/
theorem posDef_exampleWeightMat : exampleWeightMat.PosDef := by
  refine ⟨by simp [exampleWeightMat], fun x hx ↦ ?_⟩
  have hdiag : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * exampleWeightMat i j * xj) =
      x.sum fun _ xi ↦ xi ^ 2 := by
    refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [Finsupp.sum_eq_single i (fun j _ hji ↦ by
      simp [exampleWeightMat, hji.symm]) (by simp)]
    simp [exampleWeightMat, sq]
  rw [hdiag]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  exact Finsupp.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i, hi, sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)⟩

/-- Global existence of an optimal discrete control sequence for the two-mode benchmark. -/
theorem exists_isOptimalEulerControl_example1 :
    ∃ uSeqStar : Fin exampleHorizonSteps → Fin 2 → ℝ,
      IsOptimalEulerControl example1Modes exampleWeightMat exampleInitState
        exampleStep example1Lambda l1MinusL2Psi uSeqStar :=
  exists_isOptimalEulerControl_l1MinusL2Psi example1Modes exampleWeightMat
    exampleInitState exampleStep example1Lambda

/-- Concrete one-hot switching sequence for the two-mode benchmark (mode `0` for steps `0..4`,
mode `1` for steps `5..9`). -/
@[expose] def example1SwitchSeq : Fin 10 → Fin 2 → ℝ :=
  fun k ↦ if k.1 < 5 then Pi.single 0 1 else Pi.single 1 1

/-- Initial quadratic state energy `ξᵀ Q ξ = 18` at `exampleInitState`. -/
theorem terminalCost_exampleInitState :
    terminalCost exampleWeightMat exampleInitState = 18 := by
  rw [terminalCost_apply]; simp [exampleWeightMat, exampleInitState, dotProduct]; norm_num

private def trajZ2 {N K : ℕ} (B : Fin N → Fin 2 → Fin 2 → ℤ) (ξ : ℤ × ℤ)
    (idx : Fin K → Fin N) : ℕ → ℤ × ℤ
  | 0 => ξ
  | m + 1 =>
      if hm : m < K then
        let p := trajZ2 B ξ idx m
        let b := B (idx ⟨m, hm⟩)
        (b 0 0 * p.1 + b 0 1 * p.2, b 1 0 * p.1 + b 1 1 * p.2)
      else trajZ2 B ξ idx m

private def costZ2 {N K : ℕ} (B : Fin N → Fin 2 → Fin 2 → ℤ) (ξ : ℤ × ℤ)
    (idx : Fin K → Fin N) : ℤ :=
  let p := trajZ2 B ξ idx K
  p.1 ^ 2 + p.2 ^ 2

private lemma eulerSeq_eq_trajZ2 {N K : ℕ}
    (B : Fin N → Fin 2 → Fin 2 → ℤ) (M : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (hB : ∀ i a b, 20 * (if a = b then (1 : ℝ) else 0) + 2 * M i a b = (B i a b : ℝ))
    (ξ : ℤ × ℤ) (idx : Fin K → Fin N) (m : ℕ) (hm_le : m ≤ K) :
    eulerSeq M ![(ξ.1 : ℝ), (ξ.2 : ℝ)] (1 / 10) (fun k ↦ Pi.single (idx k) 1) m =
      ![((20 : ℝ)⁻¹ ^ m) * ((trajZ2 B ξ idx m).1 : ℝ),
        ((20 : ℝ)⁻¹ ^ m) * ((trajZ2 B ξ idx m).2 : ℝ)] := by
  induction m with
  | zero => simp [eulerSeq, trajZ2]
  | succ m ih =>
    have hm : m < K := hm_le
    rw [eulerSeq, dite_eq_left hm, trajZ2, dite_eq_left hm]
    simp only [ih (Nat.le_of_lt hm), eulerStep_def, plantPhi_mulVec_single]
    have h00 := hB (idx ⟨m, hm⟩) 0 0; have h01 := hB (idx ⟨m, hm⟩) 0 1
    have h10 := hB (idx ⟨m, hm⟩) 1 0; have h11 := hB (idx ⟨m, hm⟩) 1 1
    simp only [ite_true] at h00 h11; norm_num at h01 h10
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_add,
        Int.cast_mul, ← h00, ← h01, ← h10, ← h11] <;> ring

private lemma terminalCost_eulerTrajectory_eq_costZ2 {N K : ℕ}
    (B : Fin N → Fin 2 → Fin 2 → ℤ) (M : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (hB : ∀ i a b, 20 * (if a = b then (1 : ℝ) else 0) + 2 * M i a b = (B i a b : ℝ))
    (ξ : ℤ × ℤ) (idx : Fin K → Fin N) :
    terminalCost (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (eulerTrajectory M ![(ξ.1 : ℝ), (ξ.2 : ℝ)] (1 / 10)
          (fun k ↦ Pi.single (idx k) 1) (Fin.last K)) =
      ((20 : ℝ)⁻¹ ^ (2 * K)) * ((costZ2 B ξ idx : ℤ) : ℝ) := by
  have heq : eulerTrajectory M ![(ξ.1 : ℝ), (ξ.2 : ℝ)] (1 / 10)
      (fun k ↦ Pi.single (idx k) 1) (Fin.last K) =
      ![((20 : ℝ)⁻¹ ^ K) * ((trajZ2 B ξ idx K).1 : ℝ),
        ((20 : ℝ)⁻¹ ^ K) * ((trajZ2 B ξ idx K).2 : ℝ)] :=
    (eulerSeq_eq_eulerTrajectory M _ _ _ (Fin.last K)).symm.trans
      (eulerSeq_eq_trajZ2 B M hB ξ idx K le_rfl)
  rw [terminalCost_apply, heq]; simp [costZ2, dotProduct, two_mul, pow_add]; ring

private lemma scaled_costZ2_lt_18 {z : ℤ} (hz : z < 18 * 20 ^ 20) :
    ((20 : ℝ)⁻¹ ^ 20) * (z : ℝ) < 18 := by
  have hzR : (z : ℝ) < 18 * (20 : ℝ) ^ 20 := by exact_mod_cast hz
  linarith [mul_lt_mul_of_pos_left hzR (by positivity : (0 : ℝ) < (20 : ℝ)⁻¹ ^ 20),
    show ((20 : ℝ)⁻¹ ^ 20) * (18 * (20 : ℝ) ^ 20) = 18 by norm_num]

private def ex1ModesB : Fin 2 → Fin 2 → Fin 2 → ℤ
  | 0, 0, 0 => 14 | 0, 0, 1 => 2 | 0, 1, 0 => 2 | 0, 1, 1 => 24
  | 1, 0, 0 => 22 | 1, 0, 1 => -1 | 1, 1, 0 => -6 | 1, 1, 1 => 10

private lemma example1Modes_eq_ex1ModesB (i a b : Fin 2) :
    20 * (if a = b then (1 : ℝ) else 0) + 2 * example1Modes i a b = (ex1ModesB i a b : ℝ) := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [example1Modes, example1Matrix0, example1Matrix1, ex1ModesB] <;> norm_num

/-- Switching stabilization check for the two-mode benchmark: `example1SwitchSeq` is one-hot at
every step, strictly reduces the terminal cost below the initial energy `18`, and strictly beats
holding either unstable mode constant over all 10 steps. -/
theorem example1_switching_reduces_cost :
    (∀ k : Fin 10, IsOneHotVec (example1SwitchSeq k)) ∧
      terminalCost exampleWeightMat
          (eulerTrajectory example1Modes exampleInitState exampleStep example1SwitchSeq
            (Fin.last 10)) <
        terminalCost exampleWeightMat exampleInitState ∧
      ∀ i : Fin 2,
        terminalCost exampleWeightMat
            (eulerTrajectory example1Modes exampleInitState exampleStep example1SwitchSeq
              (Fin.last 10)) <
          terminalCost exampleWeightMat
            (eulerTrajectory example1Modes exampleInitState exampleStep
              (fun _ ↦ Pi.single i 1) (Fin.last 10)) := by
  let idxSw : Fin 10 → Fin 2 := fun k ↦ if k.1 < 5 then 0 else 1
  have hSw_eq : example1SwitchSeq = fun k ↦ Pi.single (idxSw k) 1 := by
    ext k j; simp only [example1SwitchSeq, idxSw]; split_ifs <;> rfl
  have hInit : exampleInitState = ![((-3 : ℤ) : ℝ), ((3 : ℤ) : ℝ)] := by
    ext i; fin_cases i <;> simp [exampleInitState]
  have hcSw : terminalCost exampleWeightMat
      (eulerTrajectory example1Modes exampleInitState exampleStep example1SwitchSeq
        (Fin.last 10)) = ((20 : ℝ)⁻¹ ^ 20) * ((costZ2 ex1ModesB (-3, 3) idxSw : ℤ) : ℝ) := by
    rw [exampleWeightMat, hSw_eq, hInit, show exampleStep = (1 / 10 : ℝ) from rfl]
    exact terminalCost_eulerTrajectory_eq_costZ2 ex1ModesB example1Modes example1Modes_eq_ex1ModesB
      (-3, 3) idxSw
  refine ⟨fun k ↦ by dsimp [example1SwitchSeq]; split_ifs <;> exact isOneHotVec_single _, ?_, ?_⟩
  · rw [hcSw, terminalCost_exampleInitState]
    exact scaled_costZ2_lt_18 (by simp only [costZ2, trajZ2, ex1ModesB, idxSw]; norm_num)
  · intro i
    have hci : terminalCost exampleWeightMat
        (eulerTrajectory example1Modes exampleInitState exampleStep
          (fun _ ↦ Pi.single i 1) (Fin.last 10)) =
        ((20 : ℝ)⁻¹ ^ 20) * ((costZ2 ex1ModesB (-3, 3) (fun _ : Fin 10 ↦ i) : ℤ) : ℝ) := by
      rw [exampleWeightMat, hInit, show exampleStep = (1 / 10 : ℝ) from rfl]
      exact terminalCost_eulerTrajectory_eq_costZ2 ex1ModesB example1Modes
        example1Modes_eq_ex1ModesB (-3, 3) (fun _ : Fin 10 ↦ i)
    rw [hcSw, hci]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact_mod_cast (by
      fin_cases i <;> simp only [costZ2, trajZ2, ex1ModesB, idxSw] <;> norm_num :
      costZ2 ex1ModesB (-3, 3) idxSw < costZ2 ex1ModesB (-3, 3) (fun _ : Fin 10 ↦ i))

/-- First mode matrix `[[-3, 1], [1, 2]]` of the three-mode benchmark. -/
@[expose] def example2Matrix0 : Matrix (Fin 2) (Fin 2) ℝ := example1Matrix0

/-- Second mode matrix `[[7, 1], [7, -15]]` of the three-mode benchmark. -/
@[expose] def example2Matrix1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 7 | 0, 1 => 1 | 1, 0 => 7 | 1, 1 => -15

/-- Third mode matrix `[[-5, 2], [4, 6]]` of the three-mode benchmark. -/
@[expose] def example2Matrix2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -5 | 0, 1 => 2 | 1, 0 => 4 | 1, 1 => 6

/-- Mode matrix family for the three-mode benchmark. -/
@[expose] def example2Modes : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![example2Matrix0, example2Matrix1, example2Matrix2]

/-- Regularization parameter `λ = 10000` for the three-mode benchmark. -/
@[expose] def example2Lambda : ℝ := 10000

@[simp, grind =]
theorem det_example2Matrix1 : example2Matrix1.det = -112 := by
  rw [Matrix.det_fin_two]; simp [example2Matrix1]; norm_num

@[simp, grind =]
theorem det_example2Matrix2 : example2Matrix2.det = -38 := by
  rw [Matrix.det_fin_two]; simp [example2Matrix2]; norm_num

/-- All three mode matrices of the three-mode benchmark have positive real eigenmodes. -/
theorem hasPositiveRealEigenmode_example2Modes (i : Fin 3) :
    HasPositiveRealEigenmode (example2Modes i) := by
  fin_cases i
  · exact hasPositiveRealEigenmode_of_det_neg (by simp [example2Modes, example2Matrix0])
  · exact hasPositiveRealEigenmode_of_det_neg (by simp [example2Modes])
  · exact hasPositiveRealEigenmode_of_det_neg (by simp [example2Modes])

/-- Global existence of an optimal discrete control sequence for the three-mode benchmark. -/
theorem exists_isOptimalEulerControl_example2 :
    ∃ uSeqStar : Fin exampleHorizonSteps → Fin 3 → ℝ,
      IsOptimalEulerControl example2Modes exampleWeightMat exampleInitState
        exampleStep example2Lambda l1MinusL2Psi uSeqStar :=
  exists_isOptimalEulerControl_l1MinusL2Psi example2Modes exampleWeightMat
    exampleInitState exampleStep example2Lambda

/-- Concrete mode schedule `(1, 2, 1, 0, 2, 2, 0, 2, 2, 2)` for the three-mode benchmark. -/
@[expose] def example2SwitchIndices : Fin 10 → Fin 3 :=
  ![1, 2, 1, 0, 2, 2, 0, 2, 2, 2]

/-- Concrete one-hot switching sequence induced by `example2SwitchIndices`. -/
@[expose] def example2SwitchSeq : Fin 10 → Fin 3 → ℝ :=
  fun k ↦ Pi.single (example2SwitchIndices k) 1

/-- Every mode `i ∈ {0, 1, 2}` is active at least once in `example2SwitchSeq`. -/
theorem example2SwitchSeq_uses_all_modes (i : Fin 3) :
    ∃ k : Fin 10, example2SwitchSeq k = Pi.single i 1 := by
  fin_cases i
  · exact ⟨3, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

private def ex2ModesB : Fin 3 → Fin 2 → Fin 2 → ℤ
  | 0, 0, 0 => 14 | 0, 0, 1 => 2 | 0, 1, 0 => 2 | 0, 1, 1 => 24
  | 1, 0, 0 => 34 | 1, 0, 1 => 2 | 1, 1, 0 => 14 | 1, 1, 1 => -10
  | 2, 0, 0 => 10 | 2, 0, 1 => 4 | 2, 1, 0 => 8 | 2, 1, 1 => 32

private lemma example2Modes_eq_ex2ModesB (i : Fin 3) (a b : Fin 2) :
    20 * (if a = b then (1 : ℝ) else 0) + 2 * example2Modes i a b = (ex2ModesB i a b : ℝ) := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [example2Modes, example2Matrix0, example1Matrix0, example2Matrix1, example2Matrix2,
      ex2ModesB] <;> norm_num

/-- Switching stabilization check for the three-mode benchmark: `example2SwitchSeq` is one-hot at
every step, strictly reduces the terminal cost below the initial energy `18`, and strictly beats
holding any of the three unstable modes constant over all 10 steps. -/
theorem example2_switching_reduces_cost :
    (∀ k : Fin 10, IsOneHotVec (example2SwitchSeq k)) ∧
      terminalCost exampleWeightMat
          (eulerTrajectory example2Modes exampleInitState exampleStep example2SwitchSeq
            (Fin.last 10)) <
        terminalCost exampleWeightMat exampleInitState ∧
      ∀ i : Fin 3,
        terminalCost exampleWeightMat
            (eulerTrajectory example2Modes exampleInitState exampleStep example2SwitchSeq
              (Fin.last 10)) <
          terminalCost exampleWeightMat
            (eulerTrajectory example2Modes exampleInitState exampleStep
              (fun _ ↦ Pi.single i 1) (Fin.last 10)) := by
  have hInit : exampleInitState = ![((-3 : ℤ) : ℝ), ((3 : ℤ) : ℝ)] := by
    ext i; fin_cases i <;> simp [exampleInitState]
  have hcSw : terminalCost exampleWeightMat
      (eulerTrajectory example2Modes exampleInitState exampleStep example2SwitchSeq
        (Fin.last 10)) =
      ((20 : ℝ)⁻¹ ^ 20) * ((costZ2 ex2ModesB (-3, 3) example2SwitchIndices : ℤ) : ℝ) := by
    rw [exampleWeightMat, hInit, show exampleStep = (1 / 10 : ℝ) from rfl]
    exact terminalCost_eulerTrajectory_eq_costZ2 ex2ModesB example2Modes example2Modes_eq_ex2ModesB
      (-3, 3) example2SwitchIndices
  refine ⟨fun k ↦ isOneHotVec_single _, ?_, ?_⟩
  · rw [hcSw, terminalCost_exampleInitState]
    exact scaled_costZ2_lt_18
      (by simp only [costZ2, trajZ2, ex2ModesB, example2SwitchIndices]; norm_num)
  · intro i
    have hci : terminalCost exampleWeightMat
        (eulerTrajectory example2Modes exampleInitState exampleStep
          (fun _ ↦ Pi.single i 1) (Fin.last 10)) =
        ((20 : ℝ)⁻¹ ^ 20) * ((costZ2 ex2ModesB (-3, 3) (fun _ : Fin 10 ↦ i) : ℤ) : ℝ) := by
      rw [exampleWeightMat, hInit, show exampleStep = (1 / 10 : ℝ) from rfl]
      exact terminalCost_eulerTrajectory_eq_costZ2 ex2ModesB example2Modes
        example2Modes_eq_ex2ModesB (-3, 3) (fun _ : Fin 10 ↦ i)
    rw [hcSw, hci]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact_mod_cast (by
      fin_cases i <;> simp only [costZ2, trajZ2, ex2ModesB, example2SwitchIndices] <;> norm_num :
      costZ2 ex2ModesB (-3, 3) example2SwitchIndices <
        costZ2 ex2ModesB (-3, 3) (fun _ : Fin 10 ↦ i))

end Papers.arxiv_2505_01803
