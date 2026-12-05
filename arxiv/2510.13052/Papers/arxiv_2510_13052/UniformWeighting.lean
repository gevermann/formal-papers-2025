module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Faraz Ul Abrar, Nicolò Michelusi,
   Erik G. Larsson, "Time-Varying Optimization for Streaming Data Via Temporal Weighting",
   arXiv:2510.13052 (v1), https://arxiv.org/abs/2510.13052v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13052.TrackingRecurrence
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Uniform Temporal Weighting and `O(1 / t)` Tracking Error Decay

This module formalizes Section 3.1 (`Uniform Weights`, Equations `\eqref{Recursive_uniform}`–
`\eqref{uniform_TE_final}`, Proposition 1 `\label{prop:uniform_sum}`, and Remark 1) of Abrar,
Michelusi, and Larsson (`arXiv:2510.13052v1`).

## Main declarations

* `Papers.arxiv_2510_13052.uniformWeights`: uniform temporal weights `a_i(t) = 1 / t` for
  `1 ≤ i ≤ t`.
* `Papers.arxiv_2510_13052.weightedObjective_uniform_succ`: recursive decomposition
  `F_{t+1}(w) = (t / (t + 1)) * F_t(w) + (1 / (t + 1)) * f_{t+1}(w)`
  (`\eqref{Recursive_uniform}`).
* `Papers.arxiv_2510_13052.driftConstant`: minimizer drift constant
  `C' = (1 + √(L / μ)) * (L * C / μ)`.
* `Papers.arxiv_2510_13052.norm_globalMinimizer_sub_uniform_le`: uniform minimizer drift bound
  `‖w̄*_{t+1} - w̄*_t‖ ≤ C' / (t + 1)` (`\eqref{minimizer_drift_uniform}`).
* `Papers.arxiv_2510_13052.uniformSeries`, `Papers.arxiv_2510_13052.uniformSeries_le`:
  Proposition 1, `S(t) ≤ A / t` for `t ≥ t_0`.
* `Papers.arxiv_2510_13052.trackingError_uniform_le`: explicit `O(1 / t)` tracking error upper
  bound (`\eqref{uniform_TE_final}`).
* `Papers.arxiv_2510_13052.uniformSeries_ge`,
  `Papers.arxiv_2510_13052.uniformSeries_isTheta`,
  `Papers.arxiv_2510_13052.trackingError_uniform_isBigO`,
  `Papers.arxiv_2510_13052.tendsto_trackingError_uniform_zero`,
  `Papers.arxiv_2510_13052.asymptoticTrackingError_uniform_eq_zero`: Remark 1 matching lower
  bound, tight `Θ(1 / t)` series rate, `O(1 / t)` tracking error rate, and vanishing asymptotic
  tracking error `ATE = 0`.

## Source correspondence

* `main.tex` (`arXiv:2510.13052v1`), Section 3.1:
  - Equation `\eqref{Recursive_uniform}`: `weightedObjective_uniform_succ`.
  - Equation `\eqref{minimizer_drift_uniform}`: `driftConstant`,
    `norm_globalMinimizer_sub_uniform_le`.
  - Equation `\eqref{uniform_TE}`: `trackingError_uniform_le_sum`.
  - Proposition 1: `uniformSeries`, `uniformThreshold`,
    `uniformConst`, `uniformSeries_le`.
  - Equation `\eqref{uniform_TE_final}`: `trackingError_uniform_le`.
  - Remark 1: `uniformSeries_ge`, `uniformSeries_isTheta`, `trackingError_uniform_isBigO`,
    `tendsto_trackingError_uniform_zero`, `asymptoticTrackingError_uniform_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13052

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped BigOperators InnerProductSpace

section UniformSchedule

/-- Uniform temporal weight schedule `a_i(t) = 1 / t` for `1 ≤ i ≤ t`. -/
noncomputable def uniformWeights (i t : ℕ) : ℝ :=
  if 1 ≤ i ∧ i ≤ t then 1 / (t : ℝ) else 0

theorem uniformWeights_def :
    uniformWeights = fun i t : ℕ ↦ if 1 ≤ i ∧ i ≤ t then 1 / (t : ℝ) else 0 :=
  rfl

@[simp]
theorem uniformWeights_apply (i t : ℕ) :
    uniformWeights i t = if 1 ≤ i ∧ i ≤ t then 1 / (t : ℝ) else 0 :=
  rfl

theorem uniformWeights_apply_of_mem {i t : ℕ} (hi : i ∈ Finset.Icc 1 t) :
    uniformWeights i t = 1 / (t : ℝ) := by
  simp [Finset.mem_Icc.mp hi]

/-- Uniform weights form a valid temporal weight schedule (`0 ≤ a_i(t) ≤ 1` and
`∑_{i=1}^t a_i(t) = 1` for all `t ≥ 1`). -/
theorem uniformWeights_isTemporalWeightSchedule : IsTemporalWeightSchedule uniformWeights := by
  intro t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ge_one : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [uniformWeights_apply_of_mem hi]
    exact ⟨div_nonneg zero_le_one ht_pos.le, div_le_one_of_le₀ ht_ge_one ht_pos.le⟩
  · calc
      ∑ i ∈ Finset.Icc 1 t, uniformWeights i t
        = ∑ _i ∈ Finset.Icc 1 t, (1 / (t : ℝ)) :=
          Finset.sum_congr rfl fun i hi ↦ uniformWeights_apply_of_mem hi
      _ = (Finset.Icc 1 t).card • (1 / (t : ℝ)) := Finset.sum_const _
      _ = (t : ℝ) * (1 / (t : ℝ)) := by simp [Nat.card_Icc]
      _ = 1 := mul_one_div_cancel ht_pos.ne'

/-- Recursive objective decomposition under uniform weights (`\eqref{Recursive_uniform}`):
`F_{t+1}(w) = (t / (t + 1)) * F_t(w) + (1 / (t + 1)) * f_{t+1}(w)` for `t ≥ 1`. -/
theorem weightedObjective_uniform_succ {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    {t : ℕ} (ht : 1 ≤ t) (w : EuclideanSpace ℝ (Fin d)) :
    weightedObjective f uniformWeights (t + 1) w =
      ((t : ℝ) / (t + 1 : ℝ)) * weightedObjective f uniformWeights t w +
        (1 / (t + 1 : ℝ)) * f (t + 1) w := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1_pos : (0 : ℝ) < (t + 1 : ℝ) := by positivity
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : t + 1 ∉ Finset.Icc 1 t := by
    simp only [Finset.mem_Icc]
    omega
  rw [weightedObjective_apply, hIcc, Finset.sum_insert hnotmem, add_comm]
  have hlast : uniformWeights (t + 1) (t + 1) * f (t + 1) w = (1 / (t + 1 : ℝ)) * f (t + 1) w := by
    rw [uniformWeights_apply_of_mem (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    simp
  have hinit : ∑ i ∈ Finset.Icc 1 t, uniformWeights i (t + 1) * f i w =
      ((t : ℝ) / (t + 1 : ℝ)) * weightedObjective f uniformWeights t w := by
    rw [weightedObjective_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ t := (Finset.mem_Icc.mp hi).2
    have hi_mem1 : i ∈ Finset.Icc 1 (t + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by omega⟩
    rw [uniformWeights_apply_of_mem hi_mem1, uniformWeights_apply_of_mem hi]
    push_cast
    field_simp [ht_pos.ne', ht1_pos.ne']
  rw [hlast, hinit]

end UniformSchedule

section UniformDrift

/-- Minimizer drift constant `C' = (1 + √(L / μ)) * (L * C / μ)` defined in
`\eqref{minimizer_drift_uniform}`. -/
noncomputable def driftConstant (μ L C : ℝ) : ℝ :=
  (1 + Real.sqrt (L / μ)) * (L * C / μ)

theorem driftConstant_def (μ L C : ℝ) :
    driftConstant μ L C = (1 + Real.sqrt (L / μ)) * (L * C / μ) :=
  rfl

@[simp]
theorem driftConstant_apply (μ L C : ℝ) :
    driftConstant μ L C = (1 + Real.sqrt (L / μ)) * (L * C / μ) :=
  rfl

theorem driftConstant_pos {μ L C : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hC : 0 < C) :
    0 < driftConstant μ L C := by
  rw [driftConstant_apply]
  positivity

/-- Uniform-weight minimizer drift bound (`\eqref{minimizer_drift_uniform}`):
`‖w̄*_{t+1} - w̄*_t‖ ≤ C' / (t + 1)` for all `t ≥ 1`. -/
theorem norm_globalMinimizer_sub_uniform_le {d : ℕ} {μ L C : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    (hb : HasBoundedSampleMinimizers C f) {t : ℕ} (ht : 1 ≤ t) :
    ‖globalMinimizer f uniformWeights (t + 1) - globalMinimizer f uniformWeights t‖ ≤
      driftConstant μ L C / (t + 1 : ℝ) := by
  have ha := uniformWeights_isTemporalWeightSchedule
  have ht1 : 1 ≤ t + 1 := by omega
  have ht1_pos : (0 : ℝ) < (t + 1 : ℝ) := by positivity
  have hdrift := norm_globalMinimizer_sub_le hf ha ht
  set wStar := globalMinimizer f uniformWeights t
  have hfun : weightedObjective f uniformWeights (t + 1) =
      fun w ↦ ((t : ℝ) / (t + 1 : ℝ)) * weightedObjective f uniformWeights t w +
        (1 / (t + 1 : ℝ)) * f (t + 1) w := by
    ext w
    exact weightedObjective_uniform_succ f ht w
  have hgradFt := (weightedObjective_hasLipschitzGrad hf ha ht).hasFDerivAt wStar
  have hgradft1 := (hf.hasLipschitzGrad ht1).hasFDerivAt wStar
  have hgrad_decomp : gradient (weightedObjective f uniformWeights (t + 1)) wStar =
      ((t : ℝ) / (t + 1 : ℝ)) • gradient (weightedObjective f uniformWeights t) wStar +
        (1 / (t + 1 : ℝ)) • gradient (f (t + 1)) wStar := by
    rw [hfun]
    have h1 := HasFDerivAt.add
      (HasFDerivAt.const_mul hgradFt ((t : ℝ) / (t + 1 : ℝ)))
      (HasFDerivAt.const_mul hgradft1 (1 / (t + 1 : ℝ)))
    rw [← map_smul, ← map_smul, ← map_add] at h1
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr h1).gradient
  have hgrad0 : gradient (weightedObjective f uniformWeights t) wStar = 0 :=
    gradient_globalMinimizer_eq_zero hf ha ht
  rw [hgrad0, smul_zero, zero_add] at hgrad_decomp
  have hgradf0 : gradient (f (t + 1)) (sampleMinimizer f (t + 1)) = 0 :=
    gradient_sampleMinimizer_eq_zero hf ht1
  have hlip : ‖gradient (f (t + 1)) wStar‖ ≤ L * ‖wStar - sampleMinimizer f (t + 1)‖ := by
    simpa [hgradf0] using (hf.hasLipschitzGrad ht1).lipschitz wStar (sampleMinimizer f (t + 1))
  have htri : ‖wStar - sampleMinimizer f (t + 1)‖ ≤
      ‖wStar‖ + ‖sampleMinimizer f (t + 1)‖ := by
    simpa [sub_eq_add_neg] using norm_add_le wStar (-sampleMinimizer f (t + 1))
  have hwStar_bnd : ‖wStar‖ ≤ Real.sqrt (L / μ) * C :=
    norm_globalMinimizer_le hf ha hb ht
  have hsamp_bnd : ‖sampleMinimizer f (t + 1)‖ ≤ C :=
    hb.norm_sampleMinimizer_le ht1
  have hcoef_nonneg : 0 ≤ (1 : ℝ) / (t + 1 : ℝ) := div_nonneg zero_le_one ht1_pos.le
  have hgrad_norm : ‖gradient (weightedObjective f uniformWeights (t + 1)) wStar‖ ≤
      (1 / (t + 1 : ℝ)) * (L * ((1 + Real.sqrt (L / μ)) * C)) := by
    rw [hgrad_decomp, norm_smul, Real.norm_of_nonneg hcoef_nonneg]
    have hmul : ‖gradient (f (t + 1)) wStar‖ ≤ L * ((1 + Real.sqrt (L / μ)) * C) := by
      calc
        ‖gradient (f (t + 1)) wStar‖ ≤ L * ‖wStar - sampleMinimizer f (t + 1)‖ := hlip
        _ ≤ L * (‖wStar‖ + ‖sampleMinimizer f (t + 1)‖) :=
            mul_le_mul_of_nonneg_left htri hf.L_pos.le
        _ ≤ L * (Real.sqrt (L / μ) * C + C) :=
            mul_le_mul_of_nonneg_left (add_le_add hwStar_bnd hsamp_bnd) hf.L_pos.le
        _ = L * ((1 + Real.sqrt (L / μ)) * C) := by ring
    exact mul_le_mul_of_nonneg_left hmul hcoef_nonneg
  calc
    ‖globalMinimizer f uniformWeights (t + 1) - wStar‖
      ≤ (1 / μ) * ‖gradient (weightedObjective f uniformWeights (t + 1)) wStar‖ := hdrift
    _ ≤ (1 / μ) * ((1 / (t + 1 : ℝ)) * (L * ((1 + Real.sqrt (L / μ)) * C))) :=
        mul_le_mul_of_nonneg_left hgrad_norm (div_nonneg zero_le_one hf.μ_pos.le)
    _ = driftConstant μ L C / (t + 1 : ℝ) := by
        rw [driftConstant_apply]
        ring

/-- Intermediate tracking error bound under uniform weights (`\eqref{uniform_TE}`). -/
theorem trackingError_uniform_le_sum {d : ℕ} [NeZero d] {μ L C η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    (hb : HasBoundedSampleMinimizers C f)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) (E : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    trackingError f uniformWeights η E w₀ t ≤
      contractionFactor μ η E ^ t * ‖w₀ - globalMinimizer f uniformWeights 1‖ +
        driftConstant μ L C *
          ∑ i ∈ Finset.Icc 1 (t - 1), contractionFactor μ η E ^ (t - i) / (i + 1 : ℝ) := by
  have ha := uniformWeights_isTemporalWeightSchedule
  have hunroll := trackingError_le_unrolled hf ha hη0 hη E w₀ ht
  have hμL : μ ≤ L :=
    (hf.strongConvexOn (by omega : 1 ≤ 1)).le_of_hasLipschitzGrad
      (hf.hasLipschitzGrad (by omega : 1 ≤ 1))
  have hα_nonneg : 0 ≤ contractionFactor μ η E :=
    contractionFactor_nonneg hf.μ_pos hμL hη0 hη E
  have hsum : ∑ i ∈ Finset.Icc 1 (t - 1),
      contractionFactor μ η E ^ (t - i) *
        ‖globalMinimizer f uniformWeights (i + 1) - globalMinimizer f uniformWeights i‖ ≤
      driftConstant μ L C *
        ∑ i ∈ Finset.Icc 1 (t - 1), contractionFactor μ η E ^ (t - i) / (i + 1 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hdrift := norm_globalMinimizer_sub_uniform_le hf hb hi1
    calc
      contractionFactor μ η E ^ (t - i) *
          ‖globalMinimizer f uniformWeights (i + 1) - globalMinimizer f uniformWeights i‖
        ≤ contractionFactor μ η E ^ (t - i) * (driftConstant μ L C / (i + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hdrift (pow_nonneg hα_nonneg _)
      _ = driftConstant μ L C * (contractionFactor μ η E ^ (t - i) / (i + 1 : ℝ)) := by ring
  exact hunroll.trans (add_le_add_right hsum _)

end UniformDrift

section UniformSeriesAndRate

/-- Harmonic-geometric series `S(t) = ∑_{i=1}^{t-1} α^{t-i} / (i + 1)` from Proposition 1. -/
noncomputable def uniformSeries (α : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (t - 1), α ^ (t - i) / (i + 1 : ℝ)

theorem uniformSeries_def (α : ℝ) (t : ℕ) :
    uniformSeries α t = ∑ i ∈ Finset.Icc 1 (t - 1), α ^ (t - i) / (i + 1 : ℝ) :=
  rfl

@[simp]
theorem uniformSeries_apply (α : ℝ) (t : ℕ) :
    uniformSeries α t = ∑ i ∈ Finset.Icc 1 (t - 1), α ^ (t - i) / (i + 1 : ℝ) :=
  rfl

theorem uniformSeries_zero (α : ℝ) : uniformSeries α 0 = 0 := by
  simp [uniformSeries]

theorem uniformSeries_one (α : ℝ) : uniformSeries α 1 = 0 := by
  simp [uniformSeries]

theorem uniformSeries_nonneg {α : ℝ} (hα0 : 0 ≤ α) (t : ℕ) :
    0 ≤ uniformSeries α t :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (pow_nonneg hα0 _) (by positivity)

/-- Recurrence `\eqref{Uniform_Sum_recursive}`: `S(t + 1) = α / (t + 1) + α * S(t)` for `t ≥ 1`. -/
theorem uniformSeries_succ (α : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    uniformSeries α (t + 1) = α / (t + 1 : ℝ) + α * uniformSeries α t := by
  have hIcc : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : t ∉ Finset.Icc 1 (t - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [uniformSeries_apply, Nat.add_sub_cancel, hIcc, Finset.sum_insert hnotmem, add_comm]
  have hlast : α ^ (t + 1 - t) / (t + 1 : ℝ) = α / (t + 1 : ℝ) := by
    have hexp : t + 1 - t = 1 := by omega
    rw [hexp, pow_one]
  have hinit : ∑ i ∈ Finset.Icc 1 (t - 1), α ^ (t + 1 - i) / (i + 1 : ℝ) =
      α * uniformSeries α t := by
    rw [uniformSeries_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ t - 1 := (Finset.mem_Icc.mp hi).2
    have hexp : t + 1 - i = (t - i) + 1 := by omega
    rw [hexp, pow_succ']
    ring
  rw [hlast, hinit, add_comm]

/-- Threshold index `t_0 = ⌈2α / (1 - α)⌉` in Proposition 1. -/
noncomputable def uniformThreshold (α : ℝ) : ℕ :=
  Nat.ceil (2 * α / (1 - α))

theorem uniformThreshold_def (α : ℝ) :
    uniformThreshold α = Nat.ceil (2 * α / (1 - α)) :=
  rfl

/-- Constant `A = max { t_0 * S(t_0), 2α / (1 - α) }` in Proposition 1. -/
noncomputable def uniformConst (α : ℝ) : ℝ :=
  max ((uniformThreshold α : ℝ) * uniformSeries α (uniformThreshold α)) (2 * α / (1 - α))

theorem uniformConst_def (α : ℝ) :
    uniformConst α =
      max ((uniformThreshold α : ℝ) * uniformSeries α (uniformThreshold α)) (2 * α / (1 - α)) :=
  rfl

/-- **Proposition 1**: for `0 ≤ α < 1`, `S(t) ≤ A / t` for all
`t ≥ t_0 = ⌈2α / (1 - α)⌉`. -/
theorem uniformSeries_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {t : ℕ} (ht : uniformThreshold α ≤ t) :
    uniformSeries α t ≤ uniformConst α / (t : ℝ) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set t₀ := uniformThreshold α
  set A := uniformConst α
  have hA_ge : 2 * α / (1 - α) ≤ A := le_max_right _ _
  have hA_nonneg : 0 ≤ A := (div_nonneg (by positivity) h1α.le).trans hA_ge
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction m with
  | zero =>
    rw [Nat.add_zero]
    by_cases ht₀ : t₀ = 0
    · simp [ht₀]
    · have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht₀)
      have hbase : (t₀ : ℝ) * uniformSeries α t₀ ≤ A := le_max_left _ _
      exact (le_div_iff₀' ht₀_pos).mpr hbase
  | succ m ih =>
    have hm_ge : t₀ ≤ t₀ + m := Nat.le_add_right t₀ m
    have hih := ih hm_ge
    by_cases htm : t₀ + m = 0
    · have ht₀0 : t₀ = 0 := by omega
      have hm0 : m = 0 := by omega
      have hα_eq : α = 0 := by
        have hle0 : 2 * α / (1 - α) ≤ 0 := Nat.ceil_eq_zero.mp ht₀0
        have hnum : 2 * α ≤ 0 := (div_le_iff₀ h1α).mp hle0 |>.trans_eq (zero_mul _)
        linarith
      simp only [ht₀0, hm0, hα_eq, zero_add, Nat.cast_one, div_one, uniformSeries_one]
      exact hA_nonneg
    · have htm1 : 1 ≤ t₀ + m := Nat.pos_of_ne_zero htm
      have htm_pos : (0 : ℝ) < ((t₀ + m : ℕ) : ℝ) := Nat.cast_pos.mpr htm1
      have htm1_pos : (0 : ℝ) < ((t₀ + m + 1 : ℕ) : ℝ) := by positivity
      have ht_bound : 2 * α / (1 - α) ≤ ((t₀ + m : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hm_ge)
      have hstep_ineq : 2 * α ≤ ((t₀ + m : ℕ) : ℝ) * (1 - α) :=
        (div_le_iff₀ h1α).mp ht_bound
      have hA_cond : α ≤ A * (1 - α - α / ((t₀ + m : ℕ) : ℝ)) := by
        have hdiv : α / ((t₀ + m : ℕ) : ℝ) ≤ (1 - α) / 2 := by
          rw [div_le_iff₀ htm_pos]
          nlinarith
        have h1 : (1 - α) / 2 ≤ 1 - α - α / ((t₀ + m : ℕ) : ℝ) := by linarith
        have h2 : α ≤ A * ((1 - α) / 2) := by
          have hmul := mul_le_mul_of_nonneg_right hA_ge h1α.le
          rw [div_mul_cancel₀ _ h1α.ne'] at hmul
          linarith
        exact h2.trans (mul_le_mul_of_nonneg_left h1 hA_nonneg)
      have hrhs_le : α / ((t₀ + m + 1 : ℕ) : ℝ) + α * (A / ((t₀ + m : ℕ) : ℝ)) ≤
          A / ((t₀ + m + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ htm1_pos]
        have hcast : ((t₀ + m + 1 : ℕ) : ℝ) = ((t₀ + m : ℕ) : ℝ) + 1 := by
          push_cast
          ring
        have hmul_eq : (α / ((t₀ + m + 1 : ℕ) : ℝ) + α * (A / ((t₀ + m : ℕ) : ℝ))) *
            ((t₀ + m + 1 : ℕ) : ℝ) =
            α + A * α + A * α / ((t₀ + m : ℕ) : ℝ) := by
          rw [hcast]
          have hne1 : ((t₀ + m : ℕ) : ℝ) + 1 ≠ 0 := by linarith
          field_simp [htm_pos.ne', hne1]
          ring
        rw [hmul_eq]
        have hreorg : α + A * α + A * α / ((t₀ + m : ℕ) : ℝ) ≤ A ↔
            α ≤ A * (1 - α - α / ((t₀ + m : ℕ) : ℝ)) := by
          constructor <;> intro h <;> linarith [show A * (1 - α - α / ((t₀ + m : ℕ) : ℝ)) =
            A - A * α - A * α / ((t₀ + m : ℕ) : ℝ) by ring]
        exact hreorg.mpr hA_cond
      calc
        uniformSeries α (t₀ + (m + 1))
          = uniformSeries α ((t₀ + m) + 1) := by ring_nf
        _ = α / ((t₀ + m + 1 : ℕ) : ℝ) + α * uniformSeries α (t₀ + m) := by
            rw [uniformSeries_succ α htm1]
            norm_cast
        _ ≤ α / ((t₀ + m + 1 : ℕ) : ℝ) + α * (A / ((t₀ + m : ℕ) : ℝ)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hih hα0) _
        _ ≤ A / ((t₀ + m + 1 : ℕ) : ℝ) := hrhs_le
        _ = A / ((t₀ + (m + 1) : ℕ) : ℝ) := by ring_nf

/-- Explicit `O(1 / t)` tracking error upper bound under uniform weights
(`\eqref{uniform_TE_final}`): for all `t ≥ max 1 t_0`,
`TE(t) ≤ α^t ‖w_0 - w̄*_1‖ + C' * (A / t)`. -/
theorem trackingError_uniform_le {d : ℕ} [NeZero d] {μ L C η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    (hb : HasBoundedSampleMinimizers C f)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) {E : ℕ} (hE : 1 ≤ E)
    (w₀ : EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : max 1 (uniformThreshold (contractionFactor μ η E)) ≤ t) :
    trackingError f uniformWeights η E w₀ t ≤
      contractionFactor μ η E ^ t * ‖w₀ - globalMinimizer f uniformWeights 1‖ +
        driftConstant μ L C * (uniformConst (contractionFactor μ η E) / (t : ℝ)) := by
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have htt₀ : uniformThreshold (contractionFactor μ η E) ≤ t := (le_max_right _ _).trans ht
  have hsum := trackingError_uniform_le_sum hf hb hη0 hη E w₀ ht1
  have hμL : μ ≤ L :=
    (hf.strongConvexOn (by omega : 1 ≤ 1)).le_of_hasLipschitzGrad
      (hf.hasLipschitzGrad (by omega : 1 ≤ 1))
  have hα0 : 0 ≤ contractionFactor μ η E := contractionFactor_nonneg hf.μ_pos hμL hη0 hη E
  have hα1 : contractionFactor μ η E < 1 := contractionFactor_lt_one hf.μ_pos hμL hη0 hη hE
  have hser := uniformSeries_le hα0 hα1 htt₀
  have hC' : 0 ≤ driftConstant μ L C := (driftConstant_pos hf.μ_pos hf.L_pos hb.C_pos).le
  exact hsum.trans (add_le_add_right (mul_le_mul_of_nonneg_left hser hC') _)

/-- Remark 1 matching lower bound: `S(t) ≥ (α / t) * ((1 - α^{t-1}) / (1 - α))` for `t ≥ 1`. -/
theorem uniformSeries_ge {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {t : ℕ} (ht : 1 ≤ t) :
    (α / (t : ℝ)) * ((1 - α ^ (t - 1)) / (1 - α)) ≤ uniformSeries α t := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hgeom : ∑ i ∈ Finset.Icc 1 (t - 1), α ^ (t - i) =
      α * ((1 - α ^ (t - 1)) / (1 - α)) := by
    have hbij : ∑ i ∈ Finset.Icc 1 (t - 1), α ^ (t - i) =
        ∑ j ∈ Finset.range (t - 1), α * α ^ j := by
      refine Finset.sum_bij (fun i _ ↦ t - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨t - 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        rw [Finset.mem_Icc] at hi
        have hexp : t - i = (t - 1 - i) + 1 := by omega
        rw [hexp, pow_succ']
    have hgeom_eq : (α ^ (t - 1) - 1) / (α - 1) = (1 - α ^ (t - 1)) / (1 - α) := by
      field_simp [h1α.ne', sub_ne_zero.mpr hα1.ne]
      ring
    rw [hbij, ← Finset.mul_sum, geom_sum_eq hα1.ne, hgeom_eq]
  calc
    (α / (t : ℝ)) * ((1 - α ^ (t - 1)) / (1 - α))
      = (1 / (t : ℝ)) * (α * ((1 - α ^ (t - 1)) / (1 - α))) := by ring
    _ = ∑ i ∈ Finset.Icc 1 (t - 1), α ^ (t - i) / (t : ℝ) := by
        rw [← hgeom, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.Icc 1 (t - 1), α ^ (t - i) / (i + 1 : ℝ) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ t - 1 := (Finset.mem_Icc.mp hi).2
        have hi1_pos : (0 : ℝ) < (i + 1 : ℝ) := by positivity
        have hi1_le : (i + 1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show i + 1 ≤ t by omega)
        exact div_le_div_of_nonneg_left (pow_nonneg hα0 _) hi1_pos hi1_le

/-- Remark 1 vanishing tracking error: `TE(t) → 0` as `t → ∞` under uniform weights. -/
theorem tendsto_trackingError_uniform_zero {d : ℕ} [NeZero d] {μ L C η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    (hb : HasBoundedSampleMinimizers C f)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) {E : ℕ} (hE : 1 ≤ E)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℕ ↦ trackingError f uniformWeights η E w₀ t) atTop (𝓝 0) := by
  have hμL : μ ≤ L :=
    (hf.strongConvexOn (by omega : 1 ≤ 1)).le_of_hasLipschitzGrad
      (hf.hasLipschitzGrad (by omega : 1 ≤ 1))
  set α := contractionFactor μ η E
  have hα0 : 0 ≤ α := contractionFactor_nonneg hf.μ_pos hμL hη0 hη E
  have hα1 : α < 1 := contractionFactor_lt_one hf.μ_pos hμL hη0 hη hE
  let U : ℕ → ℝ := fun t ↦
    α ^ t * ‖w₀ - globalMinimizer f uniformWeights 1‖ +
      driftConstant μ L C * (uniformConst α / (t : ℝ))
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℕ ↦ α ^ t * ‖w₀ - globalMinimizer f uniformWeights 1‖)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const
        ‖w₀ - globalMinimizer f uniformWeights 1‖
    have h2 : Tendsto (fun t : ℕ ↦ driftConstant μ L C * (uniformConst α / (t : ℝ)))
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hdiv : Tendsto (fun t : ℕ ↦ uniformConst α / (t : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hinv.const_mul (uniformConst α)
      simpa using hdiv.const_mul (driftConstant μ L C)
    simpa [U] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_lim
    (Eventually.of_forall fun t ↦ trackingError_nonneg f uniformWeights η E w₀ t) ?_
  rw [eventually_atTop]
  refine ⟨max 1 (uniformThreshold α), fun t ht ↦ ?_⟩
  exact trackingError_uniform_le hf hb hη0 hη hE w₀ ht

/-- Under uniform weights, the asymptotic tracking error vanishes: `ATE = 0` (Remark 1). -/
theorem asymptoticTrackingError_uniform_eq_zero {d : ℕ} [NeZero d] {μ L C η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    (hb : HasBoundedSampleMinimizers C f)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) {E : ℕ} (hE : 1 ≤ E)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    asymptoticTrackingError f uniformWeights η E w₀ = 0 := by
  rw [asymptoticTrackingError_def]
  exact (tendsto_trackingError_uniform_zero hf hb hη0 hη hE w₀).limsup_eq

/-- Under uniform weights, the tracking error decays at the asymptotic rate `O(1 / t)`. -/
theorem trackingError_uniform_isBigO {d : ℕ} [NeZero d] {μ L C η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    (hb : HasBoundedSampleMinimizers C f)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) {E : ℕ} (hE : 1 ≤ E)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    (fun t : ℕ ↦ trackingError f uniformWeights η E w₀ t) =O[atTop]
      (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ)) := by
  have hμL : μ ≤ L :=
    (hf.strongConvexOn (by omega : 1 ≤ 1)).le_of_hasLipschitzGrad
      (hf.hasLipschitzGrad (by omega : 1 ≤ 1))
  set α := contractionFactor μ η E
  have hα0 : 0 ≤ α := contractionFactor_nonneg hf.μ_pos hμL hη0 hη E
  have hα1 : α < 1 := contractionFactor_lt_one hf.μ_pos hμL hη0 hη hE
  set K := ‖w₀ - globalMinimizer f uniformWeights 1‖
  have hlim : Tendsto (fun t : ℕ ↦ (t : ℝ) * α ^ t * K) atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_self_mul_const_pow_of_lt_one hα0 hα1).mul_const K
  have hsmall : ∀ᶠ t : ℕ in atTop, (t : ℝ) * α ^ t * K ≤ 1 :=
    (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ h.le
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 + driftConstant μ L C * uniformConst α, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (uniformThreshold α)), hsmall] with t ht hts
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hte_le := trackingError_uniform_le hf hb hη0 hη hE w₀ ht
  have hgeom_le : α ^ t * K ≤ 1 / (t : ℝ) := by
    rw [le_div_iff₀' ht_pos]
    simpa [mul_assoc] using hts
  rw [Real.norm_of_nonneg (trackingError_nonneg f uniformWeights η E w₀ t),
    Real.norm_of_nonneg (div_nonneg zero_le_one ht_pos.le)]
  calc
    trackingError f uniformWeights η E w₀ t
      ≤ α ^ t * K + driftConstant μ L C * (uniformConst α / (t : ℝ)) := hte_le
    _ ≤ 1 / (t : ℝ) + driftConstant μ L C * (uniformConst α / (t : ℝ)) :=
        add_le_add hgeom_le le_rfl
    _ = (1 + driftConstant μ L C * uniformConst α) * (1 / (t : ℝ)) := by ring

/-- The harmonic-geometric series `S(t)` satisfies the tight asymptotic rate `S(t) = Θ(1 / t)`
for `0 < α < 1`. -/
theorem uniformSeries_isTheta {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    uniformSeries α =Θ[atTop] (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨uniformConst α, ?_⟩
    filter_upwards [eventually_ge_atTop (max 1 (uniformThreshold α))] with t ht
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have htt₀ : uniformThreshold α ≤ t := (le_max_right _ _).trans ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_of_nonneg (uniformSeries_nonneg hα0.le t),
      Real.norm_of_nonneg (div_nonneg zero_le_one ht_pos.le), mul_one_div]
    exact uniformSeries_le hα0.le hα1 htt₀
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2 * (1 - α) / α, ?_⟩
    have hpow : Tendsto (fun t : ℕ ↦ α ^ (t - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).comp (tendsto_sub_atTop_nat 1)
    have hpow_le : ∀ᶠ t : ℕ in atTop, α ^ (t - 1) ≤ 1 / 2 :=
      (hpow.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
    filter_upwards [eventually_ge_atTop 1, hpow_le] with t ht1 hαpow
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hge := uniformSeries_ge hα0.le hα1 ht1
    have hfrac : (1 : ℝ) / (2 * (1 - α)) ≤ (1 - α ^ (t - 1)) / (1 - α) := by
      rw [div_le_div_iff₀ (by positivity) h1α]
      nlinarith
    have hlb : (α / (t : ℝ)) * (1 / (2 * (1 - α))) ≤ uniformSeries α t :=
      (mul_le_mul_of_nonneg_left hfrac (div_nonneg hα0.le ht_pos.le)).trans hge
    have hconst_pos : 0 ≤ 2 * (1 - α) / α := by positivity
    rw [Real.norm_of_nonneg (div_nonneg zero_le_one ht_pos.le),
      Real.norm_of_nonneg (uniformSeries_nonneg hα0.le t)]
    calc
      (1 : ℝ) / (t : ℝ)
        = (2 * (1 - α) / α) * ((α / (t : ℝ)) * (1 / (2 * (1 - α)))) := by
            field_simp [hα0.ne', h1α.ne', ht_pos.ne']
      _ ≤ (2 * (1 - α) / α) * uniformSeries α t :=
            mul_le_mul_of_nonneg_left hlb hconst_pos

end UniformSeriesAndRate

end Papers.arxiv_2510_13052

end
