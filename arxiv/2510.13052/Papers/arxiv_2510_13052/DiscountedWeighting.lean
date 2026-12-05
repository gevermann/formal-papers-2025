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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2510_13052.UniformWeighting

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Geometrically Discounted Temporal Weighting and Asymptotic Tracking Error Floor

This module formalizes Section 3.2 (`Discounted Weights`, Equations `\eqref{Recursive_discount}`–
`\eqref{iter_complexity}`, Proposition 2 `\label{prop:discount_sum}`, Remarks 2–3
`\label{remark:ATE_discount}`, and Proposition 3
`\label{iter_complexity}`) of Abrar, Michelusi, and Larsson (`arXiv:2510.13052v1`).

## Main declarations

* `Papers.arxiv_2510_13052.discountedWeights`: normalized geometric weights
  `a_i(t) = ((1 - γ) / (1 - γ^t)) * γ^{t-i}` for `1 ≤ i ≤ t`.
* `Papers.arxiv_2510_13052.weightedObjective_discounted_succ`: recursive decomposition
  `F_{t+1}(w) = γ * ((1 - γ^t) / (1 - γ^{t+1})) * F_t(w) + ((1 - γ) / (1 - γ^{t+1})) * f_{t+1}(w)`
  (`\eqref{Recursive_discount}`).
* `Papers.arxiv_2510_13052.norm_globalMinimizer_sub_discounted_le`: discounted minimizer drift
  bound `‖w̄*_{t+1} - w̄*_t‖ ≤ ((1 - γ) / (1 - γ^{t+1})) * C'` (`\eqref{minimizer_drift_discount}`).
* `Papers.arxiv_2510_13052.discountSeries`, `Papers.arxiv_2510_13052.discountSeries_le`,
  `Papers.arxiv_2510_13052.tendsto_discountSeries`: Proposition 2,
  both the finite-time bound `S(t) ≤ A_γ * (1 - γ) / (1 - γ^t)` for `t ≥ t_0` and the exact limit
  `lim_{t → ∞} S(t) = (1 - γ) * α / (1 - α)`.
* `Papers.arxiv_2510_13052.trackingError_discounted_le`: explicit tracking error bound
  (`\eqref{discount_TE_final}`).
* `Papers.arxiv_2510_13052.asymptoticTrackingError_discounted_le`,
  `Papers.arxiv_2510_13052.asymptoticTrackingError_discounted_nonneg`: asymptotic tracking error
  bounds `0 ≤ ATE_γ ≤ C' * ((1 - γ) * α / (1 - α))` (Remark 2 `\label{remark:ATE_discount}`).
* `Papers.arxiv_2510_13052.tendsto_discountedWeights_one`,
  `Papers.arxiv_2510_13052.tendsto_discountedATEBound_one`,
  `Papers.arxiv_2510_13052.tendsto_asymptoticTrackingError_discounted_one`: `γ → 1⁻` limit
  recovering uniform weights and vanishing asymptotic tracking error `ATE_γ → 0` (Remark 3
  `\label{Remark:gamma_to_one}`).
* `Papers.arxiv_2510_13052.discountedATEBound_le_of_iter_ge`,
  `Papers.arxiv_2510_13052.asymptoticTrackingError_discounted_le_of_iter_ge`,
  `Papers.arxiv_2510_13052.asymptoticTrackingError_discounted_le_of_iter_ge_of_lt`,
  `Papers.arxiv_2510_13052.minDiscountIter`,
  `Papers.arxiv_2510_13052.asymptoticTrackingError_discounted_le_minDiscountIter`,
  `minDiscountIter_isBigO_log_inv`: Proposition 3, inner gradient iteration complexity `E ≥ ln(ε
  / (C'(1-γ) + ε)) /
  ln(1 - η μ)` ensuring `ATE_γ ≤ ε`, and its `O(ln(1 / ε))` asymptotic scaling as `ε → 0⁺`.

## Source correspondence

* `main.tex` (`arXiv:2510.13052v1`), Section 3.2:
  - Equation `(19)` (unlabeled weight definition): `discountedWeights`,
    `discountedWeights_isTemporalWeightSchedule`.
  - Equation `\eqref{Recursive_discount}`: `weightedObjective_discounted_succ`.
  - Equation `\eqref{minimizer_drift_discount}`: `norm_globalMinimizer_sub_discounted_le`.
  - Equation `\eqref{discount_TE}`: `trackingError_discounted_le_sum`.
  - Proposition 2: `discountSeries`, `discountThreshold`,
    `discountConst`, `discountSeries_le`, `tendsto_discountSeries`.
  - Equation `\eqref{discount_TE_final}`: `trackingError_discounted_le`.
  - Remark 2: `asymptoticTrackingError_discounted_le`,
    `asymptoticTrackingError_discounted_nonneg`.
  - Remark 3: `tendsto_discountedWeights_one`,
    `tendsto_discountedATEBound_one`, `tendsto_asymptoticTrackingError_discounted_one`.
  - Proposition 3: `discountedATEBound_le_of_iter_ge`,
    `asymptoticTrackingError_discounted_le_of_iter_ge`,
    `asymptoticTrackingError_discounted_le_of_iter_ge_of_lt`, `minDiscountIter`,
    `asymptoticTrackingError_discounted_le_minDiscountIter`, `minDiscountIter_isBigO_log_inv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13052

open Asymptotics Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped BigOperators InnerProductSpace

section DiscountedSchedule

/-- Normalized geometrically discounted temporal weight schedule
`a_i(t) = ((1 - γ) / (1 - γ^t)) * γ^{t-i}` for `1 ≤ i ≤ t`. -/
noncomputable def discountedWeights (γ : ℝ) (i t : ℕ) : ℝ :=
  if 1 ≤ i ∧ i ≤ t then ((1 - γ) / (1 - γ ^ t)) * γ ^ (t - i) else 0

theorem discountedWeights_def (γ : ℝ) :
    discountedWeights γ =
      fun i t : ℕ ↦ if 1 ≤ i ∧ i ≤ t then ((1 - γ) / (1 - γ ^ t)) * γ ^ (t - i) else 0 :=
  rfl

@[simp]
theorem discountedWeights_apply (γ : ℝ) (i t : ℕ) :
    discountedWeights γ i t =
      if 1 ≤ i ∧ i ≤ t then ((1 - γ) / (1 - γ ^ t)) * γ ^ (t - i) else 0 :=
  rfl

theorem discountedWeights_apply_of_mem (γ : ℝ) {i t : ℕ} (hi : i ∈ Finset.Icc 1 t) :
    discountedWeights γ i t = ((1 - γ) / (1 - γ ^ t)) * γ ^ (t - i) := by
  simp [Finset.mem_Icc.mp hi]

/-- For `0 < γ < 1`, discounted weights form a valid temporal weight schedule (`0 ≤ a_i(t) ≤ 1`
and `∑_{i=1}^t a_i(t) = 1` for all `t ≥ 1`). -/
theorem discountedWeights_isTemporalWeightSchedule {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IsTemporalWeightSchedule (discountedWeights γ) := by
  intro t ht
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hγt_lt : γ ^ t < 1 := pow_lt_one₀ hγ0.le hγ1 (by omega)
  have h1γt : 0 < 1 - γ ^ t := sub_pos.mpr hγt_lt
  have hγt_le_γ : γ ^ t ≤ γ := by simpa using pow_le_pow_of_le_one hγ0.le hγ1.le ht
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [discountedWeights_apply_of_mem γ hi]
    have hpow_nonneg : 0 ≤ γ ^ (t - i) := pow_nonneg hγ0.le _
    have hpow_le_one : γ ^ (t - i) ≤ 1 := pow_le_one₀ hγ0.le hγ1.le
    have hratio_le_one : (1 - γ) / (1 - γ ^ t) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) h1γt.le
    exact ⟨mul_nonneg (div_nonneg h1γ.le h1γt.le) hpow_nonneg,
      (mul_le_mul_of_nonneg_right hratio_le_one hpow_nonneg).trans (by simpa using hpow_le_one)⟩
  · have hbij : ∑ i ∈ Finset.Icc 1 t, γ ^ (t - i) = ∑ j ∈ Finset.range t, γ ^ j := by
      refine Finset.sum_bij (fun i _ ↦ t - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        refine ⟨t - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i _; rfl
    have hgeom : (γ ^ t - 1) / (γ - 1) = (1 - γ ^ t) / (1 - γ) := by
      field_simp [h1γ.ne', sub_ne_zero.mpr hγ1.ne]
      ring
    calc
      ∑ i ∈ Finset.Icc 1 t, discountedWeights γ i t
        = ∑ i ∈ Finset.Icc 1 t, ((1 - γ) / (1 - γ ^ t)) * γ ^ (t - i) :=
          Finset.sum_congr rfl fun i hi ↦ discountedWeights_apply_of_mem γ hi
      _ = ((1 - γ) / (1 - γ ^ t)) * ∑ i ∈ Finset.Icc 1 t, γ ^ (t - i) := by
          rw [← Finset.mul_sum]
      _ = ((1 - γ) / (1 - γ ^ t)) * ((1 - γ ^ t) / (1 - γ)) := by
          rw [hbij, geom_sum_eq hγ1.ne, hgeom]
      _ = 1 := by field_simp [h1γ.ne', h1γt.ne']

/-- Recursive objective decomposition under discounted weights (`\eqref{Recursive_discount}`):
`F_{t+1}(w) = γ * ((1 - γ^t) / (1 - γ^{t+1})) * F_t(w) + ((1 - γ) / (1 - γ^{t+1})) * f_{t+1}(w)`
for `t ≥ 1`. -/
theorem weightedObjective_discounted_succ {d : ℕ} (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {t : ℕ} (ht : 1 ≤ t) (w : EuclideanSpace ℝ (Fin d)) :
    weightedObjective f (discountedWeights γ) (t + 1) w =
      γ * ((1 - γ ^ t) / (1 - γ ^ (t + 1))) * weightedObjective f (discountedWeights γ) t w +
        ((1 - γ) / (1 - γ ^ (t + 1))) * f (t + 1) w := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γt : 0 < 1 - γ ^ t := sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega))
  have h1γt1 : 0 < 1 - γ ^ (t + 1) := sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega))
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : t + 1 ∉ Finset.Icc 1 t := by
    simp only [Finset.mem_Icc]
    omega
  rw [weightedObjective_apply, hIcc, Finset.sum_insert hnotmem, add_comm]
  have hlast : discountedWeights γ (t + 1) (t + 1) * f (t + 1) w =
      ((1 - γ) / (1 - γ ^ (t + 1))) * f (t + 1) w := by
    rw [discountedWeights_apply_of_mem γ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    simp
  have hinit : ∑ i ∈ Finset.Icc 1 t, discountedWeights γ i (t + 1) * f i w =
      γ * ((1 - γ ^ t) / (1 - γ ^ (t + 1))) * weightedObjective f (discountedWeights γ) t w := by
    rw [weightedObjective_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ t := (Finset.mem_Icc.mp hi).2
    have hi_mem1 : i ∈ Finset.Icc 1 (t + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by omega⟩
    rw [discountedWeights_apply_of_mem γ hi_mem1, discountedWeights_apply_of_mem γ hi]
    have hexp : t + 1 - i = (t - i) + 1 := by omega
    rw [hexp]
    field_simp [h1γ.ne', h1γt.ne', h1γt1.ne']
    rw [pow_succ']
    ring
  rw [hlast, hinit, add_comm]

end DiscountedSchedule

section DiscountedDrift

/-- Discounted-weight minimizer drift bound (`\eqref{minimizer_drift_discount}`):
`‖w̄*_{t+1} - w̄*_t‖ ≤ ((1 - γ) / (1 - γ^{t+1})) * C'` for all `t ≥ 1`. -/
theorem norm_globalMinimizer_sub_discounted_le {d : ℕ} {μ L C γ : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    (hb : HasBoundedSampleMinimizers C f)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {t : ℕ} (ht : 1 ≤ t) :
    ‖globalMinimizer f (discountedWeights γ) (t + 1) -
        globalMinimizer f (discountedWeights γ) t‖ ≤
      ((1 - γ) / (1 - γ ^ (t + 1))) * driftConstant μ L C := by
  have ha := discountedWeights_isTemporalWeightSchedule hγ0 hγ1
  have ht1 : 1 ≤ t + 1 := by omega
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γt1 : 0 < 1 - γ ^ (t + 1) := sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega))
  have hdrift := norm_globalMinimizer_sub_le hf ha ht
  set wStar := globalMinimizer f (discountedWeights γ) t
  have hfun : weightedObjective f (discountedWeights γ) (t + 1) =
      fun w ↦ γ * ((1 - γ ^ t) / (1 - γ ^ (t + 1))) *
        weightedObjective f (discountedWeights γ) t w +
        ((1 - γ) / (1 - γ ^ (t + 1))) * f (t + 1) w := by
    ext w
    exact weightedObjective_discounted_succ f hγ0 hγ1 ht w
  have hgradFt := (weightedObjective_hasLipschitzGrad hf ha ht).hasFDerivAt wStar
  have hgradft1 := (hf.hasLipschitzGrad ht1).hasFDerivAt wStar
  have hgrad_decomp : gradient (weightedObjective f (discountedWeights γ) (t + 1)) wStar =
      (γ * ((1 - γ ^ t) / (1 - γ ^ (t + 1)))) •
        gradient (weightedObjective f (discountedWeights γ) t) wStar +
        ((1 - γ) / (1 - γ ^ (t + 1))) • gradient (f (t + 1)) wStar := by
    rw [hfun]
    have h1 := HasFDerivAt.add
      (HasFDerivAt.const_mul hgradFt (γ * ((1 - γ ^ t) / (1 - γ ^ (t + 1)))))
      (HasFDerivAt.const_mul hgradft1 ((1 - γ) / (1 - γ ^ (t + 1))))
    rw [← map_smul, ← map_smul, ← map_add] at h1
    exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr h1).gradient
  have hgrad0 : gradient (weightedObjective f (discountedWeights γ) t) wStar = 0 :=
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
  have hcoef_nonneg : 0 ≤ (1 - γ) / (1 - γ ^ (t + 1)) := div_nonneg h1γ.le h1γt1.le
  have hgrad_norm : ‖gradient (weightedObjective f (discountedWeights γ) (t + 1)) wStar‖ ≤
      ((1 - γ) / (1 - γ ^ (t + 1))) * (L * ((1 + Real.sqrt (L / μ)) * C)) := by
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
    ‖globalMinimizer f (discountedWeights γ) (t + 1) - wStar‖
      ≤ (1 / μ) * ‖gradient (weightedObjective f (discountedWeights γ) (t + 1)) wStar‖ := hdrift
    _ ≤ (1 / μ) * (((1 - γ) / (1 - γ ^ (t + 1))) * (L * ((1 + Real.sqrt (L / μ)) * C))) :=
        mul_le_mul_of_nonneg_left hgrad_norm (div_nonneg zero_le_one hf.μ_pos.le)
    _ = ((1 - γ) / (1 - γ ^ (t + 1))) * driftConstant μ L C := by
        rw [driftConstant_apply]
        ring

end DiscountedDrift

section DiscountedSeriesAndATE

/-- Discounted geometric series `S(t) = ∑_{i=1}^{t-1} (1 - γ) α^{t-i} / (1 - γ^{i+1})` from
Proposition 2. -/
noncomputable def discountSeries (γ α : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (t - 1), (1 - γ) * α ^ (t - i) / (1 - γ ^ (i + 1))

theorem discountSeries_def (γ α : ℝ) (t : ℕ) :
    discountSeries γ α t =
      ∑ i ∈ Finset.Icc 1 (t - 1), (1 - γ) * α ^ (t - i) / (1 - γ ^ (i + 1)) :=
  rfl

@[simp]
theorem discountSeries_apply (γ α : ℝ) (t : ℕ) :
    discountSeries γ α t =
      ∑ i ∈ Finset.Icc 1 (t - 1), (1 - γ) * α ^ (t - i) / (1 - γ ^ (i + 1)) :=
  rfl

theorem discountSeries_zero (γ α : ℝ) : discountSeries γ α 0 = 0 := by
  simp [discountSeries]

theorem discountSeries_one (γ α : ℝ) : discountSeries γ α 1 = 0 := by
  simp [discountSeries]

theorem discountSeries_nonneg {γ α : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 ≤ α) (t : ℕ) :
    0 ≤ discountSeries γ α t := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γi1 : 0 < 1 - γ ^ (i + 1) := sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega))
  exact div_nonneg (mul_nonneg h1γ.le (pow_nonneg hα0 _)) h1γi1.le

/-- Recurrence `\eqref{Discount_Sum_recursive}`:
`S(t + 1) = (1 - γ) * α / (1 - γ^{t+1}) + α * S(t)` for `t ≥ 1`. -/
theorem discountSeries_succ (γ α : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    discountSeries γ α (t + 1) =
      (1 - γ) * α / (1 - γ ^ (t + 1)) + α * discountSeries γ α t := by
  have hIcc : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : t ∉ Finset.Icc 1 (t - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [discountSeries_apply, Nat.add_sub_cancel, hIcc, Finset.sum_insert hnotmem, add_comm]
  have hlast : (1 - γ) * α ^ (t + 1 - t) / (1 - γ ^ (t + 1)) =
      (1 - γ) * α / (1 - γ ^ (t + 1)) := by
    have hexp : t + 1 - t = 1 := by omega
    rw [hexp, pow_one]
  have hinit : ∑ i ∈ Finset.Icc 1 (t - 1), (1 - γ) * α ^ (t + 1 - i) / (1 - γ ^ (i + 1)) =
      α * discountSeries γ α t := by
    rw [discountSeries_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ t - 1 := (Finset.mem_Icc.mp hi).2
    have hexp : t + 1 - i = (t - i) + 1 := by omega
    rw [hexp, pow_succ']
    ring
  rw [hlast, hinit, add_comm]

/-- Intermediate tracking error bound under discounted weights (`\eqref{discount_TE}`). -/
theorem trackingError_discounted_le_sum {d : ℕ} [NeZero d] {μ L C γ η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    (hb : HasBoundedSampleMinimizers C f)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) (E : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    trackingError f (discountedWeights γ) η E w₀ t ≤
      contractionFactor μ η E ^ t * ‖w₀ - globalMinimizer f (discountedWeights γ) 1‖ +
        driftConstant μ L C * discountSeries γ (contractionFactor μ η E) t := by
  have ha := discountedWeights_isTemporalWeightSchedule hγ0 hγ1
  have hunroll := trackingError_le_unrolled hf ha hη0 hη E w₀ ht
  have hμL : μ ≤ L :=
    (hf.strongConvexOn (by omega : 1 ≤ 1)).le_of_hasLipschitzGrad
      (hf.hasLipschitzGrad (by omega : 1 ≤ 1))
  have hα_nonneg : 0 ≤ contractionFactor μ η E :=
    contractionFactor_nonneg hf.μ_pos hμL hη0 hη E
  have hsum : ∑ i ∈ Finset.Icc 1 (t - 1),
      contractionFactor μ η E ^ (t - i) *
        ‖globalMinimizer f (discountedWeights γ) (i + 1) -
          globalMinimizer f (discountedWeights γ) i‖ ≤
      driftConstant μ L C * discountSeries γ (contractionFactor μ η E) t := by
    rw [discountSeries_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hdrift := norm_globalMinimizer_sub_discounted_le hf hb hγ0 hγ1 hi1
    calc
      contractionFactor μ η E ^ (t - i) *
          ‖globalMinimizer f (discountedWeights γ) (i + 1) -
            globalMinimizer f (discountedWeights γ) i‖
        ≤ contractionFactor μ η E ^ (t - i) *
            (((1 - γ) / (1 - γ ^ (i + 1))) * driftConstant μ L C) :=
          mul_le_mul_of_nonneg_left hdrift (pow_nonneg hα_nonneg _)
      _ = driftConstant μ L C *
            ((1 - γ) * contractionFactor μ η E ^ (t - i) / (1 - γ ^ (i + 1))) := by ring
  exact hunroll.trans (add_le_add_right hsum _)

/-- Threshold index `t_0 = ⌈ln((1 - α) / (1 + α - 2 γ α)) / ln(γ)⌉` in Proposition 2. -/
noncomputable def discountThreshold (γ α : ℝ) : ℕ :=
  Nat.ceil (Real.log ((1 - α) / (1 + α - 2 * γ * α)) / Real.log γ)

theorem discountThreshold_def (γ α : ℝ) :
    discountThreshold γ α =
      Nat.ceil (Real.log ((1 - α) / (1 + α - 2 * γ * α)) / Real.log γ) :=
  rfl

/-- Constant `A_γ = max { (1 - γ^{t_0}) S(t_0) / (1 - γ), 2α / (1 - α) }` in Proposition 2. -/
noncomputable def discountConst (γ α : ℝ) : ℝ :=
  max ((1 - γ ^ discountThreshold γ α) * discountSeries γ α (discountThreshold γ α) / (1 - γ))
    (2 * α / (1 - α))

theorem discountConst_def (γ α : ℝ) :
    discountConst γ α =
      max ((1 - γ ^ discountThreshold γ α) * discountSeries γ α (discountThreshold γ α) / (1 - γ))
        (2 * α / (1 - α)) :=
  rfl

/-- **Proposition 2 (first part)**: for `0 < γ < 1` and
`0 ≤ α < 1`, `S(t) ≤ A_γ (1 - γ) / (1 - γ^t)` for all `t ≥ t_0`. -/
theorem discountSeries_le {γ α : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    {t : ℕ} (ht : discountThreshold γ α ≤ t) :
    discountSeries γ α t ≤ discountConst γ α * (1 - γ) / (1 - γ ^ t) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set t₀ := discountThreshold γ α
  set A := discountConst γ α
  have hA_ge : 2 * α / (1 - α) ≤ A := le_max_right _ _
  have hA_nonneg : 0 ≤ A := (div_nonneg (by positivity) h1α.le).trans hA_ge
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction m with
  | zero =>
    rw [Nat.add_zero]
    by_cases ht₀ : t₀ = 0
    · simp [ht₀]
    · have h1γt₀ : 0 < 1 - γ ^ t₀ := sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega))
      have hbase : (1 - γ ^ t₀) * discountSeries γ α t₀ / (1 - γ) ≤ A := le_max_left _ _
      have hmul1 : (1 - γ ^ t₀) * discountSeries γ α t₀ ≤ A * (1 - γ) :=
        (div_le_iff₀ h1γ).mp hbase
      rw [le_div_iff₀ h1γt₀, mul_comm]
      exact hmul1
  | succ m ih =>
    have hm_ge : t₀ ≤ t₀ + m := Nat.le_add_right t₀ m
    have hih := ih hm_ge
    by_cases htm : t₀ + m = 0
    · have ht₀0 : t₀ = 0 := by omega
      have hm0 : m = 0 := by omega
      have hα_eq : α = 0 := by
        by_contra hα_ne
        have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_ne)
        have hdenom_pos : 0 < 1 + α - 2 * γ * α := by nlinarith
        have hr_pos : 0 < (1 - α) / (1 + α - 2 * γ * α) := div_pos h1α hdenom_pos
        have hr_lt : (1 - α) / (1 + α - 2 * γ * α) < 1 := by
          rw [div_lt_one hdenom_pos]
          nlinarith
        have hlog_r : Real.log ((1 - α) / (1 + α - 2 * γ * α)) < 0 := Real.log_neg hr_pos hr_lt
        have hlog_γ : Real.log γ < 0 := Real.log_neg hγ0 hγ1
        have hratio_pos : 0 < Real.log ((1 - α) / (1 + α - 2 * γ * α)) / Real.log γ :=
          div_pos_of_neg_of_neg hlog_r hlog_γ
        have hceil_pos : 0 < t₀ := Nat.ceil_pos.mpr hratio_pos
        omega
      simp only [ht₀0, hm0, hα_eq, zero_add, pow_one, discountSeries_one]
      exact div_nonneg (mul_nonneg hA_nonneg h1γ.le) h1γ.le
    · have htm1 : 1 ≤ t₀ + m := Nat.pos_of_ne_zero htm
      have h1γk : 0 < 1 - γ ^ (t₀ + m) := sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega))
      have h1γk1 : 0 < 1 - γ ^ (t₀ + m + 1) := sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by omega))
      have hdenom_pos : 0 < 1 + α - 2 * γ * α := by nlinarith
      have hr_pos : 0 < (1 - α) / (1 + α - 2 * γ * α) := div_pos h1α hdenom_pos
      have hlog_γ : Real.log γ < 0 := Real.log_neg hγ0 hγ1
      have hlog_bound : Real.log ((1 - α) / (1 + α - 2 * γ * α)) / Real.log γ ≤
          ((t₀ + m : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hm_ge)
      have hlog_mul : ((t₀ + m : ℕ) : ℝ) * Real.log γ ≤
          Real.log ((1 - α) / (1 + α - 2 * γ * α)) := by
        have h := (div_le_iff_of_neg hlog_γ).mp hlog_bound
        linarith
      have hγk_le_r : γ ^ (t₀ + m) ≤ (1 - α) / (1 + α - 2 * γ * α) := by
        rw [← Real.log_le_log_iff (pow_pos hγ0 _) hr_pos, Real.log_pow]
        exact hlog_mul
      have hγk_frac : α * γ ^ (t₀ + m) * ((1 - γ) / (1 - γ ^ (t₀ + m))) ≤ (1 - α) / 2 := by
        have hcross : γ ^ (t₀ + m) * (1 + α - 2 * γ * α) ≤ 1 - α :=
          (le_div_iff₀ hdenom_pos).mp hγk_le_r
        have hcross2 : 2 * α * γ ^ (t₀ + m) * (1 - γ) ≤ (1 - α) * (1 - γ ^ (t₀ + m)) := by
          nlinarith
        have hdiv : 2 * α * γ ^ (t₀ + m) * (1 - γ) / (1 - γ ^ (t₀ + m)) ≤ 1 - α :=
          (div_le_iff₀ h1γk).mpr hcross2
        calc
          α * γ ^ (t₀ + m) * ((1 - γ) / (1 - γ ^ (t₀ + m)))
            = (2 * α * γ ^ (t₀ + m) * (1 - γ) / (1 - γ ^ (t₀ + m))) / 2 := by ring
          _ ≤ (1 - α) / 2 := div_le_div_of_nonneg_right hdiv (by norm_num)
      have hA_cond : α ≤
          A * (1 - α - α * γ ^ (t₀ + m) * ((1 - γ) / (1 - γ ^ (t₀ + m)))) := by
        have h1 : (1 - α) / 2 ≤ 1 - α - α * γ ^ (t₀ + m) * ((1 - γ) / (1 - γ ^ (t₀ + m))) := by
          linarith
        have h2 : α ≤ A * ((1 - α) / 2) := by
          have hmul := mul_le_mul_of_nonneg_right hA_ge h1α.le
          rw [div_mul_cancel₀ _ h1α.ne'] at hmul
          linarith
        exact h2.trans (mul_le_mul_of_nonneg_left h1 hA_nonneg)
      have hrhs_le : (1 - γ) * α / (1 - γ ^ (t₀ + m + 1)) +
          α * (A * (1 - γ) / (1 - γ ^ (t₀ + m))) ≤
          A * (1 - γ) / (1 - γ ^ (t₀ + m + 1)) := by
        rw [le_div_iff₀ h1γk1]
        have hmul_eq : ((1 - γ) * α / (1 - γ ^ (t₀ + m + 1)) +
            α * (A * (1 - γ) / (1 - γ ^ (t₀ + m)))) * (1 - γ ^ (t₀ + m + 1)) =
            (1 - γ) * (α + A * α * ((1 - γ ^ (t₀ + m + 1)) / (1 - γ ^ (t₀ + m)))) := by
          field_simp [h1γk.ne', h1γk1.ne']
        rw [hmul_eq, mul_comm A (1 - γ)]
        refine mul_le_mul_of_nonneg_left ?_ h1γ.le
        have hratio_split : (1 - γ ^ (t₀ + m + 1)) / (1 - γ ^ (t₀ + m)) =
            1 + γ ^ (t₀ + m) * ((1 - γ) / (1 - γ ^ (t₀ + m))) := by
          rw [pow_succ]
          field_simp [h1γk.ne']
          ring
        rw [hratio_split]
        linarith [show A * (1 - α - α * γ ^ (t₀ + m) * ((1 - γ) / (1 - γ ^ (t₀ + m)))) =
          A - A * α * (1 + γ ^ (t₀ + m) * ((1 - γ) / (1 - γ ^ (t₀ + m)))) by ring]
      calc
        discountSeries γ α (t₀ + (m + 1))
          = discountSeries γ α ((t₀ + m) + 1) := by ring_nf
        _ = (1 - γ) * α / (1 - γ ^ (t₀ + m + 1)) + α * discountSeries γ α (t₀ + m) :=
            discountSeries_succ γ α htm1
        _ ≤ (1 - γ) * α / (1 - γ ^ (t₀ + m + 1)) + α * (A * (1 - γ) / (1 - γ ^ (t₀ + m))) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hih hα0) _
        _ ≤ A * (1 - γ) / (1 - γ ^ (t₀ + m + 1)) := hrhs_le
        _ = A * (1 - γ) / (1 - γ ^ (t₀ + (m + 1))) := by ring_nf

/-- **Proposition 2 (second part)**: for `0 < γ < 1` and
`0 ≤ α < 1`, `lim_{t → ∞} S(t) = (1 - γ) * α / (1 - α)`. -/
theorem tendsto_discountSeries {γ α : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Tendsto (discountSeries γ α) atTop (𝓝 ((1 - γ) * α / (1 - α))) := by
  let x : ℕ → ℝ := fun k ↦ discountSeries γ α (k + 1)
  let b : ℕ → ℝ := fun k ↦ (1 - γ) * α / (1 - γ ^ (k + 2))
  have hb : Tendsto b atTop (𝓝 ((1 - γ) * α)) := by
    have hpow : Tendsto (fun k : ℕ ↦ γ ^ (k + 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).comp (tendsto_add_atTop_nat 2)
    have hden : Tendsto (fun k : ℕ ↦ 1 - γ ^ (k + 2)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
    have hdiv : Tendsto (fun k : ℕ ↦ (1 - γ) * α / (1 - γ ^ (k + 2))) atTop
        (𝓝 (((1 - γ) * α) / 1)) :=
      tendsto_const_nhds.div hden one_ne_zero
    simpa [b] using hdiv
  have hx : ∀ k : ℕ, x (k + 1) = α * x k + b k := by
    intro k
    change discountSeries γ α ((k + 1) + 1) =
      α * discountSeries γ α (k + 1) + (1 - γ) * α / (1 - γ ^ (k + 2))
    rw [discountSeries_succ γ α (by omega : 1 ≤ k + 1)]
    ring
  have hlim_x : Tendsto x atTop (𝓝 (((1 - γ) * α) / (1 - α))) :=
    tendsto_affineRecurrence hα0 hα1 hb hx
  rw [tendsto_atTop'] at hlim_x ⊢
  intro s hs
  obtain ⟨N, hN⟩ := hlim_x s hs
  refine ⟨N + 1, fun t ht ↦ ?_⟩
  have h1 : t = (t - 1) + 1 := by omega
  rw [h1]
  exact hN (t - 1) (by omega)

/-- Explicit tracking error upper bound under discounted weights (`\eqref{discount_TE_final}`):
for all `t ≥ max 1 t_0`,
`TE(t) ≤ α^t ‖w_0 - w̄*_1‖ + C' * (A_γ (1 - γ) / (1 - γ^t))`. -/
theorem trackingError_discounted_le {d : ℕ} [NeZero d] {μ L C γ η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    (hb : HasBoundedSampleMinimizers C f)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) {E : ℕ} (hE : 1 ≤ E)
    (w₀ : EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : max 1 (discountThreshold γ (contractionFactor μ η E)) ≤ t) :
    trackingError f (discountedWeights γ) η E w₀ t ≤
      contractionFactor μ η E ^ t * ‖w₀ - globalMinimizer f (discountedWeights γ) 1‖ +
        driftConstant μ L C *
          (discountConst γ (contractionFactor μ η E) * (1 - γ) / (1 - γ ^ t)) := by
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have htt₀ : discountThreshold γ (contractionFactor μ η E) ≤ t := (le_max_right _ _).trans ht
  have hsum := trackingError_discounted_le_sum hf hb hγ0 hγ1 hη0 hη E w₀ ht1
  have hμL : μ ≤ L :=
    (hf.strongConvexOn (by omega : 1 ≤ 1)).le_of_hasLipschitzGrad
      (hf.hasLipschitzGrad (by omega : 1 ≤ 1))
  have hα0 : 0 ≤ contractionFactor μ η E := contractionFactor_nonneg hf.μ_pos hμL hη0 hη E
  have hα1 : contractionFactor μ η E < 1 := contractionFactor_lt_one hf.μ_pos hμL hη0 hη hE
  have hser := discountSeries_le hγ0 hγ1 hα0 hα1 htt₀
  have hC' : 0 ≤ driftConstant μ L C := (driftConstant_pos hf.μ_pos hf.L_pos hb.C_pos).le
  exact hsum.trans (add_le_add_right (mul_le_mul_of_nonneg_left hser hC') _)

private lemma trackingError_discounted_eventually_le_tendsto {d : ℕ} [NeZero d] {μ L C γ η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    (hb : HasBoundedSampleMinimizers C f)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) {E : ℕ} (hE : 1 ≤ E)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ U : ℕ → ℝ,
      Tendsto U atTop
        (𝓝 (driftConstant μ L C *
          ((1 - γ) * contractionFactor μ η E / (1 - contractionFactor μ η E)))) ∧
      ∀ᶠ t : ℕ in atTop, trackingError f (discountedWeights γ) η E w₀ t ≤ U t := by
  have hμL : μ ≤ L :=
    (hf.strongConvexOn (by omega : 1 ≤ 1)).le_of_hasLipschitzGrad
      (hf.hasLipschitzGrad (by omega : 1 ≤ 1))
  set α := contractionFactor μ η E
  have hα0 : 0 ≤ α := contractionFactor_nonneg hf.μ_pos hμL hη0 hη E
  have hα1 : α < 1 := contractionFactor_lt_one hf.μ_pos hμL hη0 hη hE
  refine ⟨fun t ↦ α ^ t * ‖w₀ - globalMinimizer f (discountedWeights γ) 1‖ +
      driftConstant μ L C * discountSeries γ α t, ?_, ?_⟩
  · have h1 : Tendsto (fun t : ℕ ↦ α ^ t * ‖w₀ - globalMinimizer f (discountedWeights γ) 1‖)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const
        ‖w₀ - globalMinimizer f (discountedWeights γ) 1‖
    have h2 : Tendsto (fun t : ℕ ↦ driftConstant μ L C * discountSeries γ α t)
        atTop (𝓝 (driftConstant μ L C * ((1 - γ) * α / (1 - α)))) :=
      (tendsto_discountSeries hγ0 hγ1 hα0 hα1).const_mul (driftConstant μ L C)
    simpa using h1.add h2
  · rw [eventually_atTop]
    exact ⟨1, fun t ht ↦ trackingError_discounted_le_sum hf hb hγ0 hγ1 hη0 hη E w₀ ht⟩

/-- **Remark 2**: under discounted weights with `0 < γ < 1`,
`ATE_γ = limsup_{t → ∞} TE(t) ≤ C' * ((1 - γ) * α / (1 - α))`. -/
theorem asymptoticTrackingError_discounted_le {d : ℕ} [NeZero d] {μ L C γ η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    (hb : HasBoundedSampleMinimizers C f)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) {E : ℕ} (hE : 1 ≤ E)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    asymptoticTrackingError f (discountedWeights γ) η E w₀ ≤
      driftConstant μ L C *
        ((1 - γ) * contractionFactor μ η E / (1 - contractionFactor μ η E)) := by
  obtain ⟨U, hU_lim, hle_ev⟩ :=
    trackingError_discounted_eventually_le_tendsto hf hb hγ0 hγ1 hη0 hη hE w₀
  have hbdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun t : ℕ ↦ trackingError f (discountedWeights γ) η E w₀ t) :=
    isCoboundedUnder_le_of_eventually_le atTop
      (f := fun t ↦ trackingError f (discountedWeights γ) η E w₀ t)
      (x := 0) (Eventually.of_forall fun t ↦ trackingError_nonneg f (discountedWeights γ) η E w₀ t)
  rw [asymptoticTrackingError_def, ← hU_lim.limsup_eq]
  exact limsup_le_limsup hle_ev hbdd hU_lim.isBoundedUnder_le

/-- Under discounted weights with `0 < γ < 1`, the asymptotic tracking error is nonnegative. -/
theorem asymptoticTrackingError_discounted_nonneg {d : ℕ} [NeZero d] {μ L C γ η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    (hb : HasBoundedSampleMinimizers C f)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) {E : ℕ} (hE : 1 ≤ E)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ asymptoticTrackingError f (discountedWeights γ) η E w₀ := by
  obtain ⟨U, hU_lim, hle_ev⟩ :=
    trackingError_discounted_eventually_le_tendsto hf hb hγ0 hγ1 hη0 hη hE w₀
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop
      (fun t : ℕ ↦ trackingError f (discountedWeights γ) η E w₀ t) :=
    hU_lim.isBoundedUnder_le.mono_le hle_ev
  rw [asymptoticTrackingError_def, ← limsup_const (f := (atTop : Filter ℕ)) (0 : ℝ)]
  exact limsup_le_limsup
    (Eventually.of_forall fun t ↦ trackingError_nonneg f (discountedWeights γ) η E w₀ t)
    (isCoboundedUnder_le_of_eventually_le atTop (x :=
      (0 : ℝ)) (Eventually.of_forall fun _ ↦ le_rfl))
    hbdd_above

/-- **Remark 3 (weight limit)**: as `γ → 1` (with `γ ≠ 1`), the
discounted weights `a_i(t)` converge to the uniform weights `1 / t`. -/
theorem tendsto_discountedWeights_one {i t : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    Tendsto (fun γ : ℝ ↦ discountedWeights γ i t) (𝓝[≠] 1) (𝓝 (uniformWeights i t)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlim_geom : Tendsto (fun γ : ℝ ↦ (∑ k ∈ Finset.range t, γ ^ k)⁻¹ * γ ^ (t - i))
      (𝓝[≠] 1) (𝓝 (1 / (t : ℝ))) := by
    have hsum : Tendsto (fun γ : ℝ ↦ ∑ k ∈ Finset.range t, γ ^ k) (𝓝[≠] 1)
        (𝓝 (∑ _k ∈ Finset.range t, (1 : ℝ) ^ _k)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun γ : ℝ ↦ ∑ k ∈ Finset.range t, γ ^ k).tendsto 1)
    have hsum_val : (∑ _k ∈ Finset.range t, (1 : ℝ) ^ _k) = (t : ℝ) := by
      simp
    rw [hsum_val] at hsum
    have hpow : Tendsto (fun γ : ℝ ↦ γ ^ (t - i)) (𝓝[≠] 1) (𝓝 ((1 : ℝ) ^ (t - i))) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_pow (t - i)).tendsto 1)
    have hprod := (hsum.inv₀ ht_pos.ne').mul hpow
    simpa [one_div] using hprod
  rw [uniformWeights_apply_of_mem (Finset.mem_Icc.mpr ⟨hi, hit⟩)]
  refine hlim_geom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have hγ1 : γ ≠ 1 := hγ
  rw [discountedWeights_apply_of_mem γ (Finset.mem_Icc.mpr ⟨hi, hit⟩)]
  have hgeom : (1 - γ) / (1 - γ ^ t) = (∑ k ∈ Finset.range t, γ ^ k)⁻¹ := by
    rw [geom_sum_eq hγ1, inv_div]
    have h1 : 1 - γ = -(γ - 1) := by ring
    have h2 : 1 - γ ^ t = -(γ ^ t - 1) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [hgeom]

/-- **Remark 3 (ATE bound limit)**: as `γ → 1`, the asymptotic
tracking error upper bound `C' * ((1 - γ) * α / (1 - α))` converges to `0`. -/
theorem tendsto_discountedATEBound_one (C' α : ℝ) :
    Tendsto (fun γ : ℝ ↦ C' * ((1 - γ) * α / (1 - α))) (𝓝 1) (𝓝 0) := by
  have hcont : Continuous (fun γ : ℝ ↦ C' * ((1 - γ) * α / (1 - α))) := by fun_prop
  simpa using hcont.tendsto 1

/-- As `γ → 1⁻`, the asymptotic tracking error under discounted weights converges to `0`. -/
theorem tendsto_asymptoticTrackingError_discounted_one {d : ℕ} [NeZero d] {μ L C η : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    (hb : HasBoundedSampleMinimizers C f)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) {E : ℕ} (hE : 1 ≤ E)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun γ : ℝ ↦ asymptoticTrackingError f (discountedWeights γ) η E w₀)
      (𝓝[<] 1) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_discountedATEBound_one (driftConstant μ L C) (contractionFactor μ η E)).mono_left
      nhdsWithin_le_nhds) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with γ hγ
    exact asymptoticTrackingError_discounted_nonneg hf hb hγ.1 hγ.2 hη0 hη hE w₀
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with γ hγ
    exact asymptoticTrackingError_discounted_le hf hb hγ.1 hγ.2 hη0 hη hE w₀

/-- **Proposition 3 (algebraic iteration complexity)**: if `0 < γ < 1`,
`0 < η ≤ 2 / (μ + L)`, `C' > 0`, `ε > 0`, `1 ≤ E`, and
`E ≥ ln(ε / (C'(1 - γ) + ε)) / ln(1 - η μ)`, then
`C' * ((1 - γ) * α / (1 - α)) ≤ ε`. -/
theorem discountedATEBound_le_of_iter_ge {μ L η γ C' ε : ℝ} {E : ℕ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hC' : 0 < C') (hε : 0 < ε) (hE1 : 1 ≤ E)
    (hE : Real.log (ε / (C' * (1 - γ) + ε)) / Real.log (1 - η * μ) ≤ (E : ℝ)) :
    C' * ((1 - γ) * contractionFactor μ η E / (1 - contractionFactor μ η E)) ≤ ε := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hsum_pos : 0 < μ + L := add_pos hμ (hμ.trans_le hμL)
  have hmul : η * (μ + L) ≤ 2 := (le_div_iff₀ hsum_pos).mp hη
  have h1ημ_nonneg : 0 ≤ 1 - η * μ := by nlinarith
  have h1ημ_lt_one : 1 - η * μ < 1 := by nlinarith [mul_pos hη0 hμ]
  set α := contractionFactor μ η E
  have hα0 : 0 ≤ α := pow_nonneg h1ημ_nonneg E
  have hα1 : α < 1 := pow_lt_one₀ h1ημ_nonneg h1ημ_lt_one (by omega)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hα_le : α ≤ ε / (C' * (1 - γ) + ε) := by
    by_cases h1ημ0 : 1 - η * μ = 0
    · have hα_eq : α = 0 := by
        rw [show α = contractionFactor μ η E from rfl, contractionFactor_apply,
          h1ημ0, zero_pow (by omega)]
      rw [hα_eq]
      positivity
    · have h1ημ_pos : 0 < 1 - η * μ := lt_of_le_of_ne h1ημ_nonneg (Ne.symm h1ημ0)
      have hlog_neg : Real.log (1 - η * μ) < 0 := Real.log_neg h1ημ_pos h1ημ_lt_one
      have hdenom_pos : 0 < C' * (1 - γ) + ε :=
        lt_trans (mul_pos hγ0 hε) (by nlinarith [mul_pos hC' h1γ])
      have hratio_pos : 0 < ε / (C' * (1 - γ) + ε) := div_pos hε hdenom_pos
      have hlog_mul : (E : ℝ) * Real.log (1 - η * μ) ≤
          Real.log (ε / (C' * (1 - γ) + ε)) := by
        have h := (div_le_iff_of_neg hlog_neg).mp hE
        linarith
      change (1 - η * μ) ^ E ≤ ε / (C' * (1 - γ) + ε)
      rw [← Real.log_le_log_iff (pow_pos h1ημ_pos E) hratio_pos, Real.log_pow]
      exact hlog_mul
  have hdenom_pos : 0 < C' * (1 - γ) + ε := by positivity
  have hcross : α * (C' * (1 - γ) + ε) ≤ ε := (le_div_iff₀ hdenom_pos).mp hα_le
  have hrearr : C' * ((1 - γ) * α) ≤ ε * (1 - α) := by linarith
  calc
    C' * ((1 - γ) * α / (1 - α))
      = (C' * ((1 - γ) * α)) / (1 - α) := by ring
    _ ≤ ε := (div_le_iff₀ h1α).mpr hrearr

/-- **Proposition 3 (full ATE guarantee)**: under Assumptions 1 and 2,
for `0 < γ < 1`, `0 < η ≤ 2 / (μ + L)`, and `ε > 0`, performing
`E ≥ ln(ε / (C'(1 - γ) + ε)) / ln(1 - η μ)` inner gradient updates per step (`E ≥ 1`) guarantees
`ATE_γ ≤ ε`. -/
theorem asymptoticTrackingError_discounted_le_of_iter_ge {d : ℕ} [NeZero d] {μ L C γ η ε : ℝ}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvexLossSeq μ L f)
    (hb : HasBoundedSampleMinimizers C f)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) (hε : 0 < ε) {E : ℕ} (hE1 : 1 ≤ E)
    (hE : Real.log (ε / (driftConstant μ L C * (1 - γ) + ε)) / Real.log (1 - η * μ) ≤ (E : ℝ))
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    asymptoticTrackingError f (discountedWeights γ) η E w₀ ≤ ε := by
  have hμL : μ ≤ L :=
    (hf.strongConvexOn (by omega : 1 ≤ 1)).le_of_hasLipschitzGrad
      (hf.hasLipschitzGrad (by omega : 1 ≤ 1))
  exact (asymptoticTrackingError_discounted_le hf hb hγ0 hγ1 hη0 hη hE1 w₀).trans
    (discountedATEBound_le_of_iter_ge hf.μ_pos hμL hη0 hη hγ0 hγ1
      (driftConstant_pos hf.μ_pos hf.L_pos hb.C_pos) hε hE1 hE)

/-- When `η * μ < 1`, the logarithmic iteration bound automatically forces `1 ≤ E`, so
`E ≥ ln(ε / (C'(1 - γ) + ε)) / ln(1 - η μ)` alone ensures `ATE_γ ≤ ε`. -/
theorem asymptoticTrackingError_discounted_le_of_iter_ge_of_lt {d : ℕ} [NeZero d]
    {μ L C γ η ε : ℝ} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvexLossSeq μ L f) (hb : HasBoundedSampleMinimizers C f)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) (hημ : η * μ < 1) (hε : 0 < ε) {E : ℕ}
    (hE : Real.log (ε / (driftConstant μ L C * (1 - γ) + ε)) / Real.log (1 - η * μ) ≤ (E : ℝ))
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    asymptoticTrackingError f (discountedWeights γ) η E w₀ ≤ ε := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hC' : 0 < driftConstant μ L C := driftConstant_pos hf.μ_pos hf.L_pos hb.C_pos
  have hdenom_pos : 0 < driftConstant μ L C * (1 - γ) + ε := by positivity
  have hratio_pos : 0 < ε / (driftConstant μ L C * (1 - γ) + ε) := div_pos hε hdenom_pos
  have hratio_lt : ε / (driftConstant μ L C * (1 - γ) + ε) < 1 := by
    rw [div_lt_one hdenom_pos]
    nlinarith
  have hlog_num : Real.log (ε / (driftConstant μ L C * (1 - γ) + ε)) < 0 :=
    Real.log_neg hratio_pos hratio_lt
  have h1ημ_pos : 0 < 1 - η * μ := sub_pos.mpr hημ
  have h1ημ_lt : 1 - η * μ < 1 := by nlinarith [mul_pos hη0 hf.μ_pos]
  have hlog_den : Real.log (1 - η * μ) < 0 := Real.log_neg h1ημ_pos h1ημ_lt
  have hE_pos : (0 : ℝ) < (E : ℝ) := (div_pos_of_neg_of_neg hlog_num hlog_den).trans_le hE
  have hE1 : 1 ≤ E := Nat.succ_le_of_lt (Nat.cast_pos.mp hE_pos)
  exact asymptoticTrackingError_discounted_le_of_iter_ge hf hb hγ0 hγ1 hη0 hη hε hE1 hE w₀

/-- Minimal positive inner gradient iteration count sufficient to ensure `ATE_γ ≤ ε`. -/
noncomputable def minDiscountIter (μ η γ C' ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.log (ε / (C' * (1 - γ) + ε)) / Real.log (1 - η * μ)))

theorem minDiscountIter_def (μ η γ C' : ℝ) :
    minDiscountIter μ η γ C' =
      fun ε : ℝ ↦ max 1 (Nat.ceil (Real.log (ε / (C' * (1 - γ) + ε)) / Real.log (1 - η * μ))) :=
  rfl

@[simp]
theorem minDiscountIter_apply (μ η γ C' ε : ℝ) :
    minDiscountIter μ η γ C' ε =
      max 1 (Nat.ceil (Real.log (ε / (C' * (1 - γ) + ε)) / Real.log (1 - η * μ))) :=
  rfl

/-- Performing `minDiscountIter μ η γ C' ε` inner gradient updates per step ensures `ATE_γ ≤ ε`. -/
theorem asymptoticTrackingError_discounted_le_minDiscountIter {d : ℕ} [NeZero d]
    {μ L C γ η ε : ℝ} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvexLossSeq μ L f) (hb : HasBoundedSampleMinimizers C f)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L)) (hε : 0 < ε)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    asymptoticTrackingError f (discountedWeights γ) η
      (minDiscountIter μ η γ (driftConstant μ L C) ε) w₀ ≤ ε := by
  have hE1 : 1 ≤ minDiscountIter μ η γ (driftConstant μ L C) ε := le_max_left _ _
  have hE : Real.log (ε / (driftConstant μ L C * (1 - γ) + ε)) / Real.log (1 - η * μ) ≤
      (minDiscountIter μ η γ (driftConstant μ L C) ε : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  exact asymptoticTrackingError_discounted_le_of_iter_ge hf hb hγ0 hγ1 hη0 hη hε hE1 hE w₀

/-- As `ε → 0⁺`, the minimal inner gradient iteration count `minDiscountIter` scales as
`O(ln(1 / ε))`. -/
theorem minDiscountIter_isBigO_log_inv {μ L η γ C' : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η) (hη : η ≤ 2 / (μ + L))
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hC' : 0 < C') :
    (fun ε : ℝ ↦ (minDiscountIter μ η γ C' ε : ℝ)) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.log (1 / ε)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hsum_pos : 0 < μ + L := add_pos hμ (hμ.trans_le hμL)
  have hmul : η * (μ + L) ≤ 2 := (le_div_iff₀ hsum_pos).mp hη
  have h1ημ_nonneg : 0 ≤ 1 - η * μ := by nlinarith
  have h1ημ_lt_one : 1 - η * μ < 1 := by nlinarith [mul_pos hη0 hμ]
  have hlog_ge_one : ∀ ε : ℝ, 0 < ε → ε < Real.exp (-1) → 1 ≤ Real.log (1 / ε) := by
    intro ε hε0 hε_exp
    have hexp_le : Real.exp 1 ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]
      calc
        Real.exp 1 * ε ≤ Real.exp 1 * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left hε_exp.le (Real.exp_pos 1).le
        _ = 1 := by rw [← Real.exp_add]; simp
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos 1) hexp_le
  rw [Asymptotics.isBigO_iff]
  by_cases h1ημ0 : 1 - η * μ = 0
  · refine ⟨1, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (Real.exp_pos (-1)))] with ε hε0 hε_exp
    have h1_le : 1 ≤ Real.log (1 / ε) := hlog_ge_one ε hε0 hε_exp
    have hiter : minDiscountIter μ η γ C' ε = 1 := by
      simp [minDiscountIter_apply, h1ημ0]
    rw [hiter, Nat.cast_one, Real.norm_of_nonneg zero_le_one,
      Real.norm_of_nonneg (by linarith : 0 ≤ Real.log (1 / ε)), one_mul]
    exact h1_le
  · have h1ημ_pos : 0 < 1 - η * μ := lt_of_le_of_ne h1ημ_nonneg (Ne.symm h1ημ0)
    set c : ℝ := -Real.log (1 - η * μ)
    have hc : 0 < c := neg_pos.mpr (Real.log_neg h1ημ_pos h1ημ_lt_one)
    set M : ℝ := C' * (1 - γ)
    have hM : 0 < M := mul_pos hC' h1γ
    have hδ : 0 < min (Real.exp (-1)) M := lt_min (Real.exp_pos (-1)) hM
    refine ⟨2 + |Real.log (2 * M)| / c + 1 / c, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ε hε0 hεδ
    have hε_pos : 0 < ε := hε0
    have hε_exp : ε < Real.exp (-1) := lt_of_lt_of_le hεδ (min_le_left _ _)
    have hε_M : ε < M := lt_of_lt_of_le hεδ (min_le_right _ _)
    have h1_le : 1 ≤ Real.log (1 / ε) := hlog_ge_one ε hε_pos hε_exp
    have hlog_nonneg : 0 ≤ Real.log (1 / ε) := by linarith
    set x : ℝ := Real.log (ε / (M + ε)) / Real.log (1 - η * μ)
    have hx_eq : x = Real.log ((M + ε) / ε) / c := by
      have hnum : Real.log (ε / (M + ε)) = -Real.log ((M + ε) / ε) := by
        rw [← Real.log_inv, inv_div]
      have hden : Real.log (1 - η * μ) = -c := by simp [c]
      simp only [x, hnum, hden, neg_div_neg_eq]
    have hfrac_pos : 0 < (M + ε) / ε := div_pos (add_pos hM hε_pos) hε_pos
    have hfrac_le : (M + ε) / ε ≤ 2 * M * (1 / ε) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hε_pos.le
    have hlog_frac_le : Real.log ((M + ε) / ε) ≤ |Real.log (2 * M)| + Real.log (1 / ε) := by
      calc
        Real.log ((M + ε) / ε) ≤ Real.log (2 * M * (1 / ε)) :=
          Real.log_le_log hfrac_pos hfrac_le
        _ = Real.log (2 * M) + Real.log (1 / ε) :=
          Real.log_mul (mul_pos two_pos hM).ne' (div_pos one_pos hε_pos).ne'
        _ ≤ |Real.log (2 * M)| + Real.log (1 / ε) := by
          linarith [le_abs_self (Real.log (2 * M))]
    have hx_le : x ≤ |Real.log (2 * M)| / c + (1 / c) * Real.log (1 / ε) := by
      rw [hx_eq]
      calc
        Real.log ((M + ε) / ε) / c ≤ (|Real.log (2 * M)| + Real.log (1 / ε)) / c :=
          div_le_div_of_nonneg_right hlog_frac_le hc.le
        _ = |Real.log (2 * M)| / c + (1 / c) * Real.log (1 / ε) := by ring
    have habs_nonneg : 0 ≤ |Real.log (2 * M)| / c := div_nonneg (abs_nonneg _) hc.le
    have hinv_c_nonneg : 0 ≤ 1 / c := div_nonneg zero_le_one hc.le
    have hK_ge : 2 ≤ 2 + |Real.log (2 * M)| / c + 1 / c := by linarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nonneg,
      minDiscountIter_apply, Nat.cast_max, Nat.cast_one, max_le_iff]
    refine ⟨by nlinarith, ?_⟩
    by_cases hx0 : 0 ≤ x
    · have hceil_le : (Nat.ceil x : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0).le
      nlinarith
    · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge hx0), Nat.cast_zero]
      nlinarith

end DiscountedSeriesAndATE

end Papers.arxiv_2510_13052

end
