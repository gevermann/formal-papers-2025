/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Markou, "Opinion dynamics for an increasing population of agents. A symmetric continuous
agent model.", arXiv:2505.19791 (2025-05-26), https://arxiv.org/abs/2505.19791. Original paper
copyright (c) 2025 Ioannis Markou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2505_19791/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2505_19791.MicroClusterConvergence

import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.Analysis.ODE.DecayConvolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Long-Time Convergence for the Microscopic Consensus Model

`(C1)` variance decay and exponential rates (Proposition 5 `\label{proposition: C1_criterion}`),
Theorem 2 including the Type II pointwise counterexample,
Theorem 3 for positive Type I weights, and `d = 2` witnesses.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_19791

section ConvergenceHelpers

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

private lemma max_nonneg_of_bd (hN : HasPopulationGrowth b N) {R₀ : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀) (XB : ℝ) : 0 ≤ max R₀ XB :=
  (norm_nonneg (x₀ 0)).trans ((hx₀_bd 0 ⟨le_rfl, hN.zero_pos.le⟩).trans (le_max_left _ _))

private lemma measure_Ico_dist_gt_le (hN : HasPopulationGrowth b N)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    {t : ℝ} (ht : 0 ≤ t) (c : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    (volume {s ∈ Ico (0 : ℝ) (N t) | ε < ‖x t s - c‖}).toReal ≤
      (∫ s in (0 : ℝ)..N t, ‖x t s - c‖ ^ 2) / ε ^ 2 := by
  have hxT := hx (t + 1) (by linarith); have hNt := hN.pos ht
  let A_oc : Set ℝ := {s ∈ Ioc (0 : ℝ) (N t) | ε < ‖x t s - c‖}
  have hA_sub : A_oc ⊆ Ioc 0 (N t) := fun _ hs ↦ hs.1
  have hA_fin : volume A_oc ≠ ⊤ := ((measure_mono hA_sub).trans_lt (by simp [Real.volume_Ioc])).ne
  have hsub_u : {s ∈ Ico (0 : ℝ) (N t) | ε < ‖x t s - c‖} ⊆ A_oc ∪ {0} := fun s hs ↦
    (eq_or_lt_of_le hs.1.1).elim (fun h0 ↦ Or.inr h0.symm) fun h0 ↦ Or.inl ⟨⟨h0, hs.1.2.le⟩, hs.2⟩
  have hco_le : volume {s ∈ Ico (0 : ℝ) (N t) | ε < ‖x t s - c‖} ≤ volume A_oc :=
    (measure_mono hsub_u).trans ((measure_union_le A_oc {0}).trans (by simp))
  have hsq_int : IntegrableOn (fun s ↦ ‖x t s - c‖ ^ 2) (Ioc 0 (N t)) volume :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hNt.le).1 (hxT.intervalIntegrable_norm_sq hN
      ⟨ht, by linarith⟩)).const_mul 2 |>.add (integrableOn_const (C := 2 * ‖c‖ ^ 2)
      (hs := measure_Ioc_lt_top.ne))).mono'
      ((((hxT.measurable_slice t).sub measurable_const).norm.pow_const 2).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (x t s) c) 2,
          sq_nonneg (‖x t s‖ - ‖c‖)])
  have hm := setIntegral_mono_on (integrableOn_const (C := ε ^ 2) (hs := hA_fin))
    (hsq_int.mono_set hA_sub) (measurableSet_Ioc.inter (measurableSet_Ioi.preimage
      ((hxT.measurable_slice t).sub measurable_const).norm)) fun _ hs ↦
      pow_le_pow_left₀ hε.le hs.2.le 2
  rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm] at hm
  have hcheb := hm.trans (setIntegral_mono_set hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hA_sub.eventuallySubset)
  rw [← intervalIntegral.integral_of_le hNt.le] at hcheb
  exact (ENNReal.toReal_mono hA_fin hco_le).trans ((le_div_iff₀' (sq_pos_of_pos hε)).2 hcheb)

/-- The compactly supported weight `r ↦ max (1 - r) 0` is strictly unit-supported Type II. -/
theorem isStrictlyUnitSupportedCommWeight_one_sub_max :
    IsStrictlyUnitSupportedCommWeight (fun r : ℝ ↦ max (1 - r) 0) 1 := by
  rw [isStrictlyUnitSupportedCommWeight_iff, isTypeIICommWeight_iff, isLipschitzCommWeight_iff]
  refine ⟨⟨⟨zero_le_one, fun _ _ ↦ le_max_right _ _, fun r₁ _ r₂ _ ↦ ?_⟩,
    fun r hr ↦ max_eq_right (by linarith)⟩, fun r hr ↦ lt_max_of_lt_left (sub_pos.2 hr.2)⟩
  rw [one_mul]; rcases le_total 0 (1 - r₁) with h1 | h1 <;> rcases le_total 0 (1 - r₂) with h2 | h2
  · simp [max_eq_left h1, max_eq_left h2, abs_sub_comm]
  · simp only [max_eq_left h1, max_eq_right h2, sub_zero]
    exact abs_le.2 ⟨by linarith [abs_nonneg (r₁ - r₂)], by linarith [neg_le_abs (r₁ - r₂)]⟩
  · simp only [max_eq_right h1, max_eq_left h2, zero_sub]
    exact abs_le.2 ⟨by linarith [le_abs_self (r₁ - r₂)], by linarith [abs_nonneg (r₁ - r₂)]⟩
  · simp [max_eq_right h1, max_eq_right h2]

private lemma bounded_of_continuousOn_tendsto_zero {f : ℝ → ℝ}
    (hf_c : ContinuousOn f (Ici 0)) (hf_lim : Tendsto f atTop (𝓝 0)) :
    ∃ M : ℝ, ∀ t ≥ (0 : ℝ), |f t| ≤ M := by
  obtain ⟨T₁, hT₁⟩ :=
    (hf_lim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists_forall_of_atTop
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_c.mono Icc_subset_Ici_self : ContinuousOn f (Icc 0 (max T₁ 0)))
  exact ⟨max K₀ 1, fun t ht ↦ (le_total t (max T₁ 0)).elim
    (fun h ↦ (hK₀ t ⟨ht, h⟩).trans (le_max_left _ _)) fun h ↦
      (by simpa [dist_zero_right] using hT₁ t ((le_max_left T₁ 0).trans h) : ‖f t‖ < 1
        ).le.trans (le_max_right _ _)⟩

private lemma norm_unitVec1 : ‖(!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
  have : ‖(!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp
  nlinarith [norm_nonneg (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))]

private lemma locallyIntegrableOn_avgBoundaryDistSq (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) :
    LocallyIntegrableOn (microAvgBoundaryDistSq N X x) (Ici 0) := by
  intro t₀ (ht₀ : 0 ≤ t₀)
  refine ⟨Icc 0 (t₀ + 1), mem_nhdsWithin.2 ⟨Iio (t₀ + 1), isOpen_Iio, lt_add_one t₀,
    fun _ hu ↦ ⟨hu.2, hu.1.le⟩⟩, ?_⟩
  let T := t₀ + 1; have hT : 0 < T := by positivity
  have hxT := hx T hT
  have hx_m : Measurable (Function.uncurry x) :=
    ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hxT).1
  obtain ⟨M₀, _, hM⟩ := hxT.norm_le_bound
  have hM1_c := continuousOn_microMomentOne hN hψ hxT hT.le
  have hN_cl_c : Continuous (fun τ ↦ N (max τ 0)) :=
    hN.continuousOn.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ 0
  have hmin_c : Continuous (fun τ : ℝ ↦ min (max τ 0) T) :=
    (continuous_id.max continuous_const).min continuous_const
  have hm1_m : Measurable (fun τ ↦ ‖microMomentOne N x (min (max τ 0) T) -
      x (min (max τ 0) T) (N (max τ 0))‖ ^ 2) :=
    (((hM1_c.comp_continuous hmin_c fun τ ↦ ⟨le_min (le_max_right _ 0) hT.le,
      min_le_right _ _⟩).measurable.sub
      (hx_m.comp (hmin_c.measurable.prodMk hN_cl_c.measurable))).norm).pow_const 2
  have hae : (microAvgBoundaryDistSq N X x) =ᵐ[volume.restrict (Icc 0 T)]
      fun τ ↦ ‖microMomentOne N x (min (max τ 0) T) -
        x (min (max τ 0) T) (N (max τ 0))‖ ^ 2 :=
    (ae_restrict_mem measurableSet_Icc).mono fun τ hτ ↦ by
      have hxτ := ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hxT).2.2.2.1 τ hτ
      simp [microAvgBoundaryDistSq_def, max_eq_left hτ.1, min_eq_left hτ.2, hxτ]
  refine (integrableOn_const (C := (2 * M₀) ^ 2) (hs := isCompact_Icc.measure_lt_top.ne)).mono'
    (hm1_m.aestronglyMeasurable.congr hae.symm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  have hNt := hN.pos hτ.1
  have hm1n : ‖microMomentOne N x τ‖ ≤ M₀ := by
    rw [microMomentOne_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNt.le),
      inv_mul_le_iff₀ hNt]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [uIoc_of_le hNt.le] at hs; exact hM hτ ⟨hs.1.le, hs.2⟩).trans_eq
      (by rw [sub_zero, abs_of_nonneg hNt.le, mul_comm])
  have hXn : ‖X τ (N τ)‖ ≤ M₀ := by
    rw [← ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hxT).2.2.2.1 τ hτ]
    exact hM hτ ⟨hNt.le, le_rfl⟩
  rw [Real.norm_of_nonneg (le_trans (sq_nonneg _) (microAvgBoundaryDistSq_def N X x τ).ge),
    microAvgBoundaryDistSq_def]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2

private lemma locallyIntegrableOn_rate_mul_avgBoundaryDistSq (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) :
    LocallyIntegrableOn (fun s ↦ b s (N s) * microAvgBoundaryDistSq N X x s) (Ici 0) :=
  fun t₀ (ht₀ : 0 ≤ t₀) ↦ ⟨Icc 0 (t₀ + 1), mem_nhdsWithin.2 ⟨Iio (t₀ + 1), isOpen_Iio,
    lt_add_one t₀, fun _ hu ↦ ⟨hu.2, hu.1.le⟩⟩, by
    rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by linarith)]
    exact intervalIntegrable_rate_mul_avgBoundaryDistSq hN hψ
      (hx (t₀ + 1) (by linarith)) (right_mem_Icc.2 (by linarith))⟩

private lemma tendsto_inv_mul_integral_deriv_mul_zero (hN : HasPopulationGrowth b N)
    (hN_inf : Tendsto N atTop atTop) {g : ℝ → ℝ} (hg_loc : LocallyIntegrableOn g (Ici 0))
    {M : ℝ} (hM : ∀ t ≥ (0 : ℝ), |g t| ≤ M) (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t ↦ (N t)⁻¹ * ∫ s in (0 : ℝ)..t, deriv N s * g s) atTop (𝓝 0) := by
  let e₁ : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]; have he₁ : ‖e₁‖ = 1 := norm_unitVec1
  have hg_loc_vec : LocallyIntegrableOn (fun s ↦ g s • e₁) (Ici 0) := fun t ht ↦
    let ⟨U, hU, hi⟩ := hg_loc t ht; ⟨U, hU, hi.smul_const e₁⟩
  have hn : Tendsto (fun t ↦ ‖(N t)⁻¹ • ∫ s in (0 : ℝ)..t, deriv N s • (g s • e₁)‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero] using (tendsto_inv_smul_integral_deriv_smul_zero hN hN_inf hg_loc_vec
      (M := M)
      (fun t ht ↦ by simpa only [norm_smul, he₁, mul_one, Real.norm_eq_abs] using hM t ht)
      (by simpa only [zero_smul] using hg_lim.smul_const e₁)).norm
  exact tendsto_zero_iff_norm_tendsto_zero.2 <| hn.congr fun t ↦ by
    simp_rw [smul_smul, intervalIntegral.integral_smul_const, smul_smul, norm_smul, he₁, mul_one]

private lemma tendsto_integral_exp_neg_mul_zero_real {lam : ℝ} (hlam : 0 < lam) {g : ℝ → ℝ}
    (hg_loc : LocallyIntegrableOn g (Ici 0)) {M : ℝ} (hM : ∀ t ≥ (0 : ℝ), |g t| ≤ M)
    (hg_lim : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * g s) atTop (𝓝 0) := by
  let e₁ : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]; have he₁ : ‖e₁‖ = 1 := norm_unitVec1
  have hg_loc_vec : LocallyIntegrableOn (fun s ↦ g s • e₁) (Ici 0) := fun t ht ↦
    let ⟨U, hU, hi⟩ := hg_loc t ht; ⟨U, hU, hi.smul_const e₁⟩
  have hn : Tendsto (fun t ↦ ‖∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) • (g s • e₁)‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero] using (tendsto_integral_exp_neg_mul_zero hlam hg_loc_vec (M := M)
      (fun t ht ↦ by simpa only [norm_smul, he₁, mul_one, Real.norm_eq_abs] using hM t ht)
      (by simpa only [zero_smul] using hg_lim.smul_const e₁)).norm
  exact tendsto_zero_iff_norm_tendsto_zero.2 <| hn.congr fun t ↦ by
    simp_rw [smul_smul, intervalIntegral.integral_smul_const, norm_smul, he₁, mul_one]

private lemma isBigO_integral_exp_neg_mul_rpow_real {lam α C₀ : ℝ} (hlam : 0 < lam)
    (hα : 0 < α) {g : ℝ → ℝ} (hg_loc : LocallyIntegrableOn g (Ici 0))
    (hg_bd : ∀ s ≥ (0 : ℝ), |g s| ≤ C₀ * (1 + s) ^ (-α)) :
    (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * g s) =O[atTop] fun t ↦ t ^ (-α) := by
  let e₁ : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]; have he₁ : ‖e₁‖ = 1 := norm_unitVec1
  have hg_loc_vec : LocallyIntegrableOn (fun s ↦ g s • e₁) (Ici 0) := fun t ht ↦
    let ⟨U, hU, hi⟩ := hg_loc t ht; ⟨U, hU, hi.smul_const e₁⟩
  have hvec := isBigO_integral_exp_neg_mul_rpow hlam hα (C₀ := C₀) hg_loc_vec fun s hs ↦ by
    simpa only [norm_smul, he₁, mul_one, Real.norm_eq_abs] using hg_bd s hs
  refine Asymptotics.isBigO_norm_left.1 (hvec.norm_left.congr_left fun t ↦ by
    simp_rw [smul_smul, intervalIntegral.integral_smul_const, norm_smul, he₁, mul_one])

end ConvergenceHelpers

section InfiniteGrowthC1

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

/-- **Proposition 5 (`\label{proposition: C1_criterion}`, general `(C1)` case)**: when
`N_∞ = ∞` (`Tendsto N atTop atTop`) and `(C1)` holds, the microscopic variance
`microVariance N x t` vanishes as `t → ∞` (for any measurable bounded `X`, without `ContinuousOn`).
-/
theorem tendsto_microVariance_zero_of_hasC1Asymptotic (hN : HasPopulationGrowth b N)
    (hN_inf : Tendsto N atTop atTop) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hC1 : HasC1Asymptotic N X) : Tendsto (microVariance N x) atTop (𝓝 0) := by
  let M₁ := microAvgBoundaryDistSq N X x
  have hM₁_lim : Tendsto M₁ atTop (𝓝 0) := by
    simpa only [norm_zero, zero_pow two_ne_zero] using
      (((hasC1Asymptotic_iff_tendsto_microMomentOne_sub hN hψ hN_inf hx).1
        hC1).norm.pow 2).congr fun t ↦ (microAvgBoundaryDistSq_def N X x t).symm
  obtain ⟨T₁, hT₁⟩ :=
    (hM₁_lim.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).exists_forall_of_atTop
  let T₀ := max T₁ 0
  have hT₀_pos : 0 < T₀ + 1 := by dsimp [T₀]; positivity
  obtain ⟨B₀, _, hB₀⟩ := (hx (T₀ + 1) hT₀_pos).norm_le_bound
  have hM₁_bd : ∀ t ≥ (0 : ℝ), |M₁ t| ≤ max ((2 * B₀) ^ 2) 1 := fun t ht ↦ by
    rcases le_total t T₀ with ht0 | ht0
    · have htT : t ∈ Icc 0 (T₀ + 1) := ⟨ht, ht0.trans (by linarith)⟩
      have hNt := hN.pos ht
      have hXn : ‖X t (N t)‖ ≤ B₀ := by
        rw [← ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 (hx (T₀ + 1) hT₀_pos)).2.2.2.1 t
          htT]
        exact hB₀ htT ⟨hNt.le, le_rfl⟩
      have hm1n : ‖microMomentOne N x t‖ ≤ B₀ := by
        rw [microMomentOne_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hNt.le),
          inv_mul_le_iff₀ hNt]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
          rw [uIoc_of_le hNt.le] at hs; exact hB₀ htT ⟨hs.1.le, hs.2⟩).trans_eq
          (by rw [sub_zero, abs_of_nonneg hNt.le, mul_comm])
      rw [abs_of_nonneg (le_trans (sq_nonneg _) (microAvgBoundaryDistSq_def N X x t).ge),
        microAvgBoundaryDistSq_def]
      exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (microMomentOne N x t)
        (X t (N t))).trans (by linarith)) 2).trans (le_max_left _ _)
    · have hlt : M₁ t < 1 := (abs_lt.1 (by
        simpa only [Real.dist_eq, sub_zero] using hT₁ t ((le_max_left T₁ 0).trans ht0))).2
      rw [abs_of_nonneg (le_trans (sq_nonneg _) (microAvgBoundaryDistSq_def N X x t).ge)]
      exact hlt.le.trans (le_max_right _ _)
  have hM₁_loc : LocallyIntegrableOn M₁ (Ici 0) :=
    locallyIntegrableOn_avgBoundaryDistSq hN hψ hx
  have hr_lim : Tendsto (fun t ↦ (N t)⁻¹ * ∫ s in (0 : ℝ)..t, deriv N s * M₁ s) atTop (𝓝 0) :=
    tendsto_inv_mul_integral_deriv_mul_zero hN hN_inf hM₁_loc hM₁_bd hM₁_lim
  have h0_lim : Tendsto (fun t ↦ (N 0 / N t) * microVariance N x 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_const_nhds (x := N 0)).div_atTop hN_inf).mul_const _
  refine squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
    microVariance_nonneg (x := x) (hN.pos ht).le) ?_
    (by simpa only [add_zero] using h0_lim.add hr_lim)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hxT := hx (t + 1) (by linarith)
  have htT : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
  have hbal := microVariance_balance hN hψ hxT htT
  obtain ⟨MN, hMN⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hN.continuousOn.mono Icc_subset_Ici_self : ContinuousOn N (Icc 0 (t + 1)))
  have hN_am : AEStronglyMeasurable N (volume.restrict (Ioc 0 t)) :=
    (hN.continuousOn.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
      measurableSet_Ioc
  have hN_bdd : ∀ τ ∈ Ioc 0 t, ‖N τ‖ ≤ MN := fun τ hτ ↦ hMN τ ⟨hτ.1.le, hτ.2.trans (by linarith)⟩
  have hbm_int : IntervalIntegrable (fun τ ↦ (b τ (N τ) * N τ) * M₁ τ) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1
      (intervalIntegrable_rate_mul_avgBoundaryDistSq hN hψ hxT htT)
    exact (h1.bdd_mul hN_am (ae_restrict_of_forall_mem measurableSet_Ioc hN_bdd)).congr
      (ae_of_all _ fun τ ↦ by dsimp [M₁]; ring)
  have hND_int : IntervalIntegrable (fun τ ↦ N τ * microDissipation ψ N x τ) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact (integrableOn_Ioc_microDissipation hN hψ hxT htT).bdd_mul hN_am
      (ae_restrict_of_forall_mem measurableSet_Ioc hN_bdd)
  have hmono := intervalIntegral.integral_mono_on ht (hbm_int.sub hND_int) hbm_int fun τ hτ ↦
    sub_le_self _ (mul_nonneg (hN.pos hτ.1).le (microDissipation_nonneg hN hψ x hτ.1))
  have hr_eq : ∫ s in (0 : ℝ)..t, deriv N s * M₁ s = ∫ s in (0 : ℝ)..t, (b s (N s) * N s) * M₁ s :=
    intervalIntegral.integral_congr_ae <| by
      rw [uIoc_of_le ht]; filter_upwards [volume.ae_ne 0] with s hsne hs
      rw [(hN.hasDerivAt (lt_of_le_of_ne hs.1.le hsne.symm)).deriv]
  have hV_le := mul_le_mul_of_nonneg_left (show N t * microVariance N x t ≤
    N 0 * microVariance N x 0 + ∫ s in (0 : ℝ)..t, (b s (N s) * N s) * M₁ s by linarith)
    (inv_nonneg.2 (hN.pos ht).le)
  rw [← mul_assoc, inv_mul_cancel₀ (hN.pos ht).ne', one_mul, ← hr_eq] at hV_le
  exact hV_le.trans_eq (by ring)

/-- **Proposition 5 (`\label{proposition: C1_criterion}`, constant `X_c` bound for `V_X`)**: when
incoming opinions take a constant value `X_c`, the boundary-anchored variance satisfies
`V_X(x_t) ≤ V_X(x_0) * exp (-∫₀ᵗ b(s, N_s) ds)` for all `t ≥ 0`. -/
theorem microBoundaryVariance_const_le (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (X_c : EuclideanSpace ℝ (Fin d))
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ (fun _ _ ↦ X_c) T x)
    {t : ℝ} (ht : 0 ≤ t) :
    microBoundaryVariance N (fun _ _ ↦ X_c) x t ≤
      microBoundaryVariance N (fun _ _ ↦ X_c) x 0 * Real.exp (-∫ s in (0 : ℝ)..t, b s (N s)) := by
  let V_X := microBoundaryVariance N (fun _ _ ↦ X_c) x
  have hanti : AntitoneOn (fun τ ↦ N τ * V_X τ) (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun τ ↦ -N τ * microDissipation ψ N x τ) (convex_Ici 0) (hN.continuousOn.mul fun τ hτ ↦
      (hasDerivWithinAt_microBoundaryVariance_const hN hψ X_c hx hτ).continuousWithinAt)
    (fun τ hτ ↦ by
      rw [interior_Ici] at hτ
      exact (((hN.hasDerivWithinAt τ hτ.le).fun_mul
        (hasDerivWithinAt_microBoundaryVariance_const hN hψ X_c hx hτ.le)).mono
          interior_subset).congr_deriv (by ring))
    (fun τ hτ ↦ by
      rw [interior_Ici] at hτ
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hN.pos hτ.le).le)
        (microDissipation_nonneg hN hψ x hτ.le))
  have h1 := mul_le_mul_of_nonneg_left (hanti le_rfl ht ht) (inv_nonneg.2 (hN.pos ht).le)
  rw [← mul_assoc, inv_mul_cancel₀ (hN.pos ht).ne', one_mul] at h1
  have hV_le : V_X t ≤ V_X 0 * (N 0 / N t) := h1.trans_eq (by ring)
  rwa [← inv_div, hN.div_eq_exp_integral le_rfl ht, ← Real.exp_neg] at hV_le

/-- **Proposition 5 (`\label{proposition: C1_criterion}`, constant `X_c` bound for `V`)**: when
incoming opinions take a constant value `X_c`,
`V(x_t) ≤ (V(x_0) + ‖m_1(0) - X_c‖²) * exp (-∫₀ᵗ b(s, N_s) ds)` for all `t ≥ 0`. -/
theorem microVariance_const_le (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (X_c : EuclideanSpace ℝ (Fin d))
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ (fun _ _ ↦ X_c) T x)
    {t : ℝ} (ht : 0 ≤ t) :
    microVariance N x t ≤ (microVariance N x 0 + ‖microMomentOne N x 0 - X_c‖ ^ 2) *
      Real.exp (-∫ s in (0 : ℝ)..t, b s (N s)) := by
  have hxT := hx (t + 1) (by linarith); have hle := microBoundaryVariance_const_le hN hψ X_c hx ht
  rw [microBoundaryVariance_eq_add_of_sol hN hxT ⟨ht, by linarith⟩,
    microBoundaryVariance_eq_add_of_sol hN hxT ⟨le_rfl, by linarith⟩,
    microAvgBoundaryDistSq_def, microAvgBoundaryDistSq_def] at hle
  linarith [sq_nonneg ‖microMomentOne N x t - X_c‖]

end InfiniteGrowthC1

section TheoremTwo

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

/-- **Theorem 2(i) (`\label{thm: Convergence1}`, Type I branch)**: when `N_∞ < ∞` and `ψ` is
positive Type I (without assuming bounded `b` or continuity on `X`), `m₁(t) → m_*` and all agents
in a full-measure subset `C ⊆ [0, N_∞)` synchronize into a single cluster. -/
theorem convergence_micro_typeI_finite (hN : HasPopulationGrowth b N) {ψM : ℝ}
    (hψ : IsTypeICommWeight ψ Lψ ψM) {R₀ : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {XB : ℝ} (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hbdd : BddAbove (N '' Ici 0)) :
    let N_inf := sSup (N '' Ici 0)
    Tendsto (microMomentOne N x) atTop (𝓝 ((N 0 / N_inf) • microMomentOne N x 0 +
        N_inf⁻¹ • ∫ s in Ioi (0 : ℝ), (b s (N s) * N s) • X s (N s))) ∧
      ∃ C : Set ℝ, MeasurableSet C ∧ C ⊆ Ico (0 : ℝ) N_inf ∧
        (volume C).toReal = N_inf ∧ volume (Ico (0 : ℝ) N_inf \ C) = 0 ∧
        ∀ s ∈ C, ∀ s' ∈ C, Tendsto (fun t ↦ ‖x t s - x t s'‖) atTop (𝓝 0) :=
  ⟨tendsto_microMomentOne_of_bddAbove hN hψ.isLipschitz hx hbdd hX_bd,
    exists_monoCluster_of_typeI_bddAbove hN hψ hx₀_bd hX_bd hx hbdd⟩

/-- **Theorem 2(i) (`\label{thm: Convergence1}`, Type II branch)**: when `N_∞ < ∞` and `ψ` is
strictly unit-supported Type II, the first moment `m₁(t)` converges to `m_*` and opinions partition
`[0, N_∞)` into finitely many measurable clusters up to a null set. -/
theorem convergence_micro_finite (hN : HasPopulationGrowth b N)
    (hψ : IsStrictlyUnitSupportedCommWeight ψ Lψ) {R₀ : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {XB : ℝ} (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hbdd : BddAbove (N '' Ici 0)) :
    let N_inf := sSup (N '' Ici 0)
    Tendsto (microMomentOne N x) atTop (𝓝 ((N 0 / N_inf) • microMomentOne N x 0 +
        N_inf⁻¹ • ∫ s in Ioi (0 : ℝ), (b s (N s) * N s) • X s (N s))) ∧
      ∃ (J : ℕ) (C : Fin J → Set ℝ), 1 ≤ J ∧ (∀ j, MeasurableSet (C j)) ∧
        (∀ j, C j ⊆ Ico (0 : ℝ) N_inf) ∧ Pairwise (Function.onFun Disjoint C) ∧
        (∑ j : Fin J, (volume (C j)).toReal = N_inf) ∧
        (volume (Ico (0 : ℝ) N_inf \ ⋃ j, C j) = 0) ∧
        (∀ j, ∀ s ∈ C j, ∀ s' ∈ C j, Tendsto (fun t ↦ ‖x t s - x t s'‖) atTop (𝓝 0)) ∧
        (∀ i j, i ≠ j → ∀ s ∈ C i, ∀ s' ∈ C j, 1 ≤ liminf (fun t ↦ ‖x t s - x t s'‖) atTop) :=
  ⟨tendsto_microMomentOne_of_bddAbove hN hψ.isTypeII.isLipschitz hx hbdd hX_bd,
    exists_clusterPartition_of_bddAbove hN hψ hx₀_bd hX_bd hx hbdd⟩

/-- **Theorem 2(ii) (`\label{thm: Convergence1}`, general `(C1)` case)**: when `N_∞ = ∞` and
`(C1)` holds, `m₁(t) - X(t, N_t) → 0` and `V(x_t) → 0` as `t → ∞`. -/
theorem convergence_micro_infinite_hasC1 (hN : HasPopulationGrowth b N)
    (hN_inf : Tendsto N atTop atTop) (hψ : IsLipschitzCommWeight ψ Lψ)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) (hC1 : HasC1Asymptotic N X) :
    Tendsto (fun t ↦ microMomentOne N x t - X t (N t)) atTop (𝓝 0) ∧
      Tendsto (microVariance N x) atTop (𝓝 0) :=
  ⟨(hasC1Asymptotic_iff_tendsto_microMomentOne_sub hN hψ hN_inf hx).1 hC1,
    tendsto_microVariance_zero_of_hasC1Asymptotic hN hN_inf hψ hx hC1⟩

/-- **Theorem 2(ii) (`\label{thm: Convergence1}`, constant `X_c` case)**: when `N_∞ = ∞` and
`X(t, n) = X_c`, `m₁(t) → X_c`, `V(x_t) → 0`, `V_X(x_t) → 0` with exponential decay rates in
`∫₀ᵗ b(s, N_s) ds`, and opinions converge to `X_c` in normalized Lebesgue measure on `[0, N_t)`. -/
theorem convergence_micro_infinite_const (hN : HasPopulationGrowth b N)
    (hN_inf : Tendsto N atTop atTop) (hψ : IsLipschitzCommWeight ψ Lψ)
    (X_c : EuclideanSpace ℝ (Fin d))
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ (fun _ _ ↦ X_c) T x) :
    Tendsto (microMomentOne N x) atTop (𝓝 X_c) ∧ Tendsto (microVariance N x) atTop (𝓝 0) ∧
      Tendsto (microBoundaryVariance N (fun _ _ ↦ X_c) x) atTop (𝓝 0) ∧
      (∀ t ≥ (0 : ℝ), microBoundaryVariance N (fun _ _ ↦ X_c) x t ≤
        microBoundaryVariance N (fun _ _ ↦ X_c) x 0 * Real.exp (-∫ s in (0 : ℝ)..t, b s (N s))) ∧
      (∀ t ≥ (0 : ℝ), microVariance N x t ≤
        (microVariance N x 0 + ‖microMomentOne N x 0 - X_c‖ ^ 2) *
          Real.exp (-∫ s in (0 : ℝ)..t, b s (N s))) ∧
      (∀ ε > (0 : ℝ), Tendsto (fun t ↦ (N t)⁻¹ *
        (volume {s ∈ Ico (0 : ℝ) (N t) | ε < ‖x t s - X_c‖}).toReal) atTop (𝓝 0)) := by
  have hC1 := hasC1Asymptotic_const hN hN_inf X_c
  have hm1 : Tendsto (microMomentOne N x) atTop (𝓝 X_c) := by
    simpa using ((hasC1Asymptotic_iff_tendsto_microMomentOne_sub hN hψ hN_inf hx).1 hC1).add
      (tendsto_const_nhds (x := X_c))
  have hV := tendsto_microVariance_zero_of_hasC1Asymptotic hN hN_inf hψ hx hC1
  have hVX : Tendsto (microBoundaryVariance N (fun _ _ ↦ X_c) x) atTop (𝓝 0) :=
    (by simpa using hV.add ((hm1.sub (tendsto_const_nhds (x := X_c))).norm.pow 2) :
      Tendsto (fun t ↦ microVariance N x t + ‖microMomentOne N x t - X_c‖ ^ 2) atTop (𝓝 0)).congr'
      <| (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        rw [microBoundaryVariance_eq_add_of_sol hN (hx (t + 1) (by linarith)) ⟨ht, by linarith⟩,
          microAvgBoundaryDistSq_def]
  exact ⟨hm1, hV, hVX, fun _ ht ↦ microBoundaryVariance_const_le hN hψ X_c hx ht,
    fun _ ht ↦ microVariance_const_le hN hψ X_c hx ht, fun ε hε ↦ squeeze_zero'
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ mul_nonneg (inv_nonneg.2 (hN.pos ht).le)
        ENNReal.toReal_nonneg) ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        (mul_le_mul_of_nonneg_left (measure_Ico_dist_gt_le hN hx ht X_c hε)
          (inv_nonneg.2 (hN.pos ht).le)).trans_eq (show (N t)⁻¹ * ((∫ s in (0 : ℝ)..N t,
            ‖x t s - X_c‖ ^ 2) / ε ^ 2) = microBoundaryVariance N (fun _ _ ↦ X_c) x t / ε ^ 2 by
              rw [microBoundaryVariance_def]; ring))
      (by simpa only [zero_div] using hVX.div_const (ε ^ 2))⟩

/-- **Erratum counterexample for Theorem 2(ii)**: when
`ψ r = max (1 - r) 0` is a compactly supported Type II communication weight, `N_t = exp t → ∞`,
and `X(t, N_t) = X_c` is constant (`x₀ (N 0) = X_c` compatible), initial agents `s ∈ [0, 1/2]`
at distance `≥ 1` from `X_c` decouple permanently and never converge pointwise to `X_c`. -/
theorem not_tendsto_const_pointwise_typeII :
    ∃ (b : ℝ → ℝ → ℝ) (N ψ : ℝ → ℝ) (X_c : EuclideanSpace ℝ (Fin 1))
      (x₀ : ℝ → EuclideanSpace ℝ (Fin 1)) (x : ℝ → ℝ → EuclideanSpace ℝ (Fin 1)),
      HasPopulationGrowth b N ∧ Tendsto N atTop atTop ∧
      IsStrictlyUnitSupportedCommWeight ψ 1 ∧ HasC1Asymptotic N (fun _ _ ↦ X_c) ∧
      (∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ (fun _ _ ↦ X_c) T x) ∧
      ¬ Tendsto (fun t ↦ x t 0) atTop (𝓝 X_c) := by
  let b : ℝ → ℝ → ℝ := fun _ _ ↦ 1; let N : ℝ → ℝ := Real.exp
  let ψ : ℝ → ℝ := fun r ↦ max (1 - r) 0; let X_c : EuclideanSpace ℝ (Fin 1) := !₂[(10 : ℝ)]
  let x₀ : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ if s ≤ 1 / 2 then 0 else X_c
  let x : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ s ↦ if s ≤ 1 / 2 then 0 else X_c
  have hXc_norm : ‖X_c‖ = 10 := by
    have hsq : ‖X_c‖ ^ 2 = 10 ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [X_c]
    nlinarith [norm_nonneg X_c]
  have hN : HasPopulationGrowth b N := (hasPopulationGrowth_iff _ _).2
    ⟨by simp [N], continuousOn_const, fun _ _ _ _ ↦ zero_le_one,
      fun t _ ↦ by simpa [b, N] using (Real.hasDerivAt_exp t).hasDerivWithinAt⟩
  have hker0 (t s : ℝ) : consensusKernelField ψ N x t s = 0 := by
    rw [consensusKernelField_def]; simp [show ∀ s' : ℝ, ψ ‖x t s' - x t s‖ • (x t s' - x t s) = 0
      from fun s' ↦ by dsimp only [x]; split_ifs <;> simp [ψ, hXc_norm]]
  refine ⟨b, N, ψ, X_c, x₀, x, hN, Real.tendsto_exp_atTop,
    isStrictlyUnitSupportedCommWeight_one_sub_max,
    hasC1Asymptotic_const hN Real.tendsto_exp_atTop X_c, fun T _ ↦
      (isClassicalConsensusSolution_iff _ _ _ _ _ _).2
        ⟨measurable_const.ite (measurableSet_le measurable_snd measurable_const) measurable_const,
          ⟨10, fun p _ ↦ by dsimp only [x]; split_ifs <;> [simp; exact hXc_norm.le]⟩,
          fun s _ ↦ rfl,
          fun t ht ↦ by
            dsimp only [x, N]
            split_ifs with h
            · exact absurd h (by linarith [Real.one_le_exp ht.1])
            · rfl,
          fun _ _ ↦ by rw [hker0]; exact hasDerivWithinAt_const _ _ _,
          fun _ _ ↦ by rw [hker0]; exact hasDerivWithinAt_const _ _ _⟩, fun hlim ↦ ?_⟩
  rw [show (fun t ↦ x t 0) = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) by ext; simp [x]] at hlim
  have h0 := congrArg norm (tendsto_nhds_unique tendsto_const_nhds hlim)
  rw [norm_zero, hXc_norm] at h0; norm_num at h0

/-- **Erratum counterexample for Theorem 2(i) / Proposition 4 (`IsTypeIICommWeight` support
strictly inside `[0, 1]`)**: `ψ r = max (1 / 2 - r) 0` satisfies `IsTypeIICommWeight ψ 1`, yet with
`N t = 2 - exp (-t) → 2 < ∞`, `X ≡ !₂[3 / 8]`, and `x₀ s = if s ≤ 1 / 2 then !₂[-3 / 8] else
!₂[3 / 8]`, two stationary clusters persist at distance `3 / 4 < 1` on a set of positive product
measure `1 / 4` in `[0, 2)²`. -/
theorem not_ae_tendsto_zero_or_liminf_ge_one_typeII :
    ∃ (b : ℝ → ℝ → ℝ) (N ψ : ℝ → ℝ) (R₀ XB : ℝ)
      (x₀ : ℝ → EuclideanSpace ℝ (Fin 1)) (X x : ℝ → ℝ → EuclideanSpace ℝ (Fin 1)),
      HasPopulationGrowth b N ∧ BddAbove (N '' Ici 0) ∧ IsTypeIICommWeight ψ 1 ∧
      (∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀) ∧ (∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB) ∧
      (∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) ∧
      ¬ (∀ᵐ p ∂((volume.restrict (Ico (0 : ℝ) (sSup (N '' Ici 0)))).prod
          (volume.restrict (Ico (0 : ℝ) (sSup (N '' Ici 0))))),
        Tendsto (fun t ↦ ‖x t p.1 - x t p.2‖) atTop (𝓝 0) ∨
          1 ≤ liminf (fun t ↦ ‖x t p.1 - x t p.2‖) atTop) := by
  let b : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (-t) / (2 - Real.exp (-t))
  let N : ℝ → ℝ := fun t ↦ 2 - Real.exp (-t)
  let ψ : ℝ → ℝ := fun r ↦ max (1 / 2 - r) 0
  let p₁ : EuclideanSpace ℝ (Fin 1) := !₂[(-(3 / 8 : ℝ))]
  let p₂ : EuclideanSpace ℝ (Fin 1) := !₂[(3 / 8 : ℝ)]
  let x₀ : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ if s ≤ 1 / 2 then p₁ else p₂
  let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ p₂
  let x : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) := fun _ s ↦ x₀ s
  have hden (t : ℝ) (ht : 0 ≤ t) : 1 ≤ 2 - Real.exp (-t) := by
    linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 ht)]
  have hN : HasPopulationGrowth b N := (hasPopulationGrowth_iff _ _).2 ⟨by dsimp [N]; norm_num,
    (Real.continuous_exp.comp continuous_fst.neg).continuousOn.div
      (continuousOn_const.sub (Real.continuous_exp.comp continuous_fst.neg).continuousOn)
      (fun p hp ↦ by dsimp; linarith [hden p.1 hp.1]),
    fun t ht _ _ ↦ div_nonneg (Real.exp_pos _).le (by linarith [hden t ht]), fun t ht ↦
      (((hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t).fun_neg.exp).congr_deriv
        (by dsimp [id]; ring) : HasDerivAt N (Real.exp (-t)) t).hasDerivWithinAt.congr_deriv
        (by dsimp only [b, N]; field_simp [(by linarith [hden t ht] : 2 - Real.exp (-t) ≠ 0)])⟩
  have hbdd : BddAbove (N '' Ici 0) := ⟨2, by rintro _ ⟨t, _, rfl⟩; linarith [Real.exp_pos (-t)]⟩
  have hN_inf : sSup (N '' Ici 0) = 2 := tendsto_nhds_unique (hN.tendsto_limit_of_bddAbove hbdd)
    (by simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot))
  have hψ : IsTypeIICommWeight ψ 1 := (isTypeIICommWeight_iff ψ 1).2
    ⟨(isLipschitzCommWeight_iff ψ 1).2 ⟨zero_le_one, fun _ _ ↦ le_max_right _ _,
      fun r₁ _ r₂ _ ↦ by
        rw [one_mul]; dsimp only [ψ]
        rcases le_total 0 (1 / 2 - r₁) with h1 | h1 <;> rcases le_total 0 (1 / 2 - r₂) with h2 | h2
        · rw [max_eq_left h1, max_eq_left h2,
            show (1 / 2 - r₁) - (1 / 2 - r₂) = -(r₁ - r₂) by ring, abs_neg]
        · rw [max_eq_left h1, max_eq_right h2, sub_zero]
          exact abs_le.2 ⟨by linarith [abs_nonneg (r₁ - r₂)], by linarith [neg_le_abs (r₁ - r₂)]⟩
        · rw [max_eq_right h1, max_eq_left h2, zero_sub]
          exact abs_le.2 ⟨by linarith [le_abs_self (r₁ - r₂)], by linarith [abs_nonneg (r₁ - r₂)]⟩
        · rw [max_eq_right h1, max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _⟩,
      fun r hr ↦ max_eq_right (by linarith)⟩
  have hp_norm : ‖p₁‖ = 3 / 8 ∧ ‖p₂‖ = 3 / 8 := by
    have h1 : ‖p₁‖ ^ 2 = (3 / 8 : ℝ) ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [p₁]
    have h2 : ‖p₂‖ ^ 2 = (3 / 8 : ℝ) ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [p₂]
    exact ⟨by nlinarith [norm_nonneg p₁], by nlinarith [norm_nonneg p₂]⟩
  have hp_dist : ‖p₁ - p₂‖ = 3 / 4 := by
    have h1 : ‖p₁ - p₂‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [p₁, p₂]; ring
    nlinarith [norm_nonneg (p₁ - p₂)]
  have hker0 (t s : ℝ) : consensusKernelField ψ N x t s = 0 := by
    rw [consensusKernelField_def]
    have hzero : ∀ s' : ℝ, ψ ‖x t s' - x t s‖ • (x t s' - x t s) = 0 := fun s' ↦ by
      dsimp only [x, x₀]; split_ifs
      · simp
      · rw [hp_dist, show ψ (3 / 4) = 0 from max_eq_right (by norm_num), zero_smul]
      · rw [norm_sub_rev, hp_dist, show ψ (3 / 4) = 0 from max_eq_right (by norm_num), zero_smul]
      · simp
    simp [hzero]
  refine ⟨b, N, ψ, 3 / 8, 3 / 8, x₀, X, x, hN, hbdd, hψ,
    fun s _ ↦ by dsimp only [x₀]; split_ifs <;> [exact hp_norm.1.le; exact hp_norm.2.le],
    fun _ _ ↦ hp_norm.2.le, fun T _ ↦
      (isClassicalConsensusSolution_iff _ _ _ _ _ _).2
        ⟨measurable_const.ite (measurableSet_le measurable_snd measurable_const) measurable_const,
          ⟨3 / 8, fun p _ ↦ by
            dsimp only [x, x₀]; split_ifs <;> [exact hp_norm.1.le; exact hp_norm.2.le]⟩,
          fun _ _ ↦ rfl, fun t ht ↦ by
            dsimp only [x, x₀, X]
            split_ifs with h
            · exact absurd h (by linarith [hden t ht.1])
            · rfl,
          fun _ _ ↦ by rw [hker0]; exact hasDerivWithinAt_const _ _ _,
          fun _ _ ↦ by rw [hker0]; exact hasDerivWithinAt_const _ _ _⟩, fun hae ↦ ?_⟩
  rw [hN_inf] at hae
  let S : Set (ℝ × ℝ) := Ioo 0 (1 / 2) ×ˢ Ioo (1 / 2) 1
  let μp := (volume.restrict (Ico (0 : ℝ) 2)).prod (volume.restrict (Ico (0 : ℝ) 2))
  have hS_pos : 0 < μp S := by
    dsimp only [μp, S]; rw [Measure.prod_prod]
    rw [Measure.restrict_apply measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ico_self.trans (Ico_subset_Ico_right (by norm_num))),
      inter_eq_left.2 (Ioo_subset_Ico_self.trans (Ico_subset_Ico (by norm_num) (by norm_num))),
      Real.volume_Ioo, Real.volume_Ioo]
    norm_num
  have hsub : S ⊆ {p : ℝ × ℝ | ¬ (Tendsto (fun t ↦ ‖x t p.1 - x t p.2‖) atTop (𝓝 0) ∨
      1 ≤ liminf (fun t ↦ ‖x t p.1 - x t p.2‖) atTop)} := fun p hpS hp_disj ↦ by
    have hdist_const : (fun t ↦ ‖x t p.1 - x t p.2‖) = fun _ ↦ (3 / 4 : ℝ) := by
      ext t; dsimp only [x, x₀]; split_ifs
      · exact absurd hpS.2.1 (by linarith)
      · exact hp_dist
      · exact absurd hpS.1.2 (by linarith)
      · exact absurd hpS.1.2 (by linarith)
    rw [hdist_const] at hp_disj
    rcases hp_disj with hlim0 | hlim1
    · have := tendsto_nhds_unique hlim0 tendsto_const_nhds; norm_num at this
    · rw [liminf_const] at hlim1; norm_num at hlim1
  exact hS_pos.ne' (measure_mono_null hsub (ae_iff.1 hae))

end TheoremTwo

section PositiveWeightConvergence

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

private lemma microVariance_le_exp_add_integral (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {R₀ XB : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    {ψ_star : ℝ} (hψ_lb : ∀ r ∈ Icc 0 (2 * max R₀ XB), ψ_star ≤ ψ r) {t : ℝ} (ht : 0 ≤ t) :
    microVariance N x t ≤ Real.exp (-2 * ψ_star * t) * microVariance N x 0 +
      ∫ s in (0 : ℝ)..t, Real.exp (-2 * ψ_star * (t - s)) *
        (b s (N s) * microAvgBoundaryDistSq N X x s) := by
  let V := microVariance N x; let M₁ := microAvgBoundaryDistSq N X x
  let hxT := hx (t + 1) (by linarith)
  let g : ℝ → ℝ :=
    fun τ ↦ -b τ (N τ) * V τ + b τ (N τ) * M₁ τ - microDissipation ψ N x τ
  have hV_c : ContinuousOn V (Icc 0 (t + 1)) :=
    continuousOn_microVariance hN hψ hxT (by linarith)
  have hV_int : IntegrableOn (fun τ ↦ -b τ (N τ) * V τ) (Ioc 0 t) :=
    (((hN.continuousOn_rate.mono Icc_subset_Ici_self).neg.mul
      (hV_c.mono (Icc_subset_Icc_right (by linarith)))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
  have hM_int : IntegrableOn (fun τ ↦ b τ (N τ) * M₁ τ) (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1
      (intervalIntegrable_rate_mul_avgBoundaryDistSq hN hψ hxT ⟨ht, by linarith⟩)
  have hD_int : IntegrableOn (microDissipation ψ N x) (Ioc 0 t) :=
    integrableOn_Ioc_microDissipation hN hψ hxT ⟨ht, by linarith⟩
  have hg_int : IntegrableOn g (Ioc 0 t) := (hV_int.add hM_int).sub hD_int
  have hA : ∀ r ∈ Icc 0 t, V r - V 0 = ∫ τ in (0 : ℝ)..r, g τ := fun r hr ↦
    microVariance_sub_balance hN hψ hxT (left_mem_Icc.2 (by linarith))
      ⟨hr.1, hr.2.trans (by linarith)⟩ hr.1
  let w : ℝ → ℝ := fun τ ↦ Real.exp (2 * ψ_star * τ)
  let w' : ℝ → ℝ := fun τ ↦ 2 * ψ_star * Real.exp (2 * ψ_star * τ)
  have hw_c : Continuous w := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hw'_c : Continuous w' := continuous_const.mul hw_c
  have hw_deriv : ∀ τ ∈ Icc 0 t, HasDerivWithinAt w (w' τ) (Icc 0 t) τ := fun τ _ ↦
    ((((hasDerivAt_id τ).const_mul (2 * ψ_star)).exp).congr_deriv
      (by dsimp [id, w']; ring)).hasDerivWithinAt
  have hibp := intervalIntegral_mul_add_deriv_eq_sub ht hw_c.continuousOn hw_deriv
    hw'_c.continuousOn hg_int hA
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw_c.continuousOn :
    ContinuousOn w (Icc 0 t))
  have hw_am : AEStronglyMeasurable w (volume.restrict (Ioc 0 t)) :=
    hw_c.continuousOn.aestronglyMeasurable measurableSet_Ioc
  have hw'V_int : IntervalIntegrable (fun τ ↦ w' τ * V τ) volume 0 t := by
    have hc : ContinuousOn (fun τ ↦ w' τ * V τ) (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      exact hw'_c.continuousOn.mul (hV_c.mono (Icc_subset_Icc_right (by linarith)))
    exact hc.intervalIntegrable
  have hwg_int : IntervalIntegrable (fun τ ↦ w τ * g τ) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact hg_int.bdd_mul hw_am (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
      hMw τ (Ioc_subset_Icc_self hτ))
  have hwM_int : IntervalIntegrable (fun τ ↦ w τ * (b τ (N τ) * M₁ τ)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact hM_int.bdd_mul hw_am (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
      hMw τ (Ioc_subset_Icc_self hτ))
  have hmono := intervalIntegral.integral_mono_on ht (hw'V_int.add hwg_int) hwM_int
    fun τ hτ ↦ show w' τ * V τ + w τ * g τ ≤ w τ * (b τ (N τ) * M₁ τ) by
      have h1 := two_mul_psi_mul_microVariance_le_microDissipation hN hψ hx₀_bd hX_bd hx hψ_lb hτ.1
      have h2 := mul_nonneg (hN.rate_nonneg hτ.1) (microVariance_nonneg (x := x) (hN.pos hτ.1).le)
      have he : 0 ≤ w τ := (Real.exp_pos _).le
      have hdiff : w' τ * V τ + w τ * g τ - w τ * (b τ (N τ) * M₁ τ) =
          w τ * ((2 * ψ_star * V τ - microDissipation ψ N x τ) - b τ (N τ) * V τ) := by
        dsimp only [w, w', g]; ring
      linarith [mul_nonpos_of_nonneg_of_nonpos he (by linarith :
        (2 * ψ_star * V τ - microDissipation ψ N x τ) - b τ (N τ) * V τ ≤ 0)]
  have h0_val : w 0 = 1 := by dsimp [w]; simp
  rw [h0_val, one_mul] at hibp
  have hmul := mul_le_mul_of_nonneg_left (show w t * V t ≤
      V 0 + ∫ τ in (0 : ℝ)..t, w τ * (b τ (N τ) * M₁ τ) by linarith)
    (Real.exp_pos (-2 * ψ_star * t)).le
  dsimp only [w] at hmul
  rw [mul_add, ← mul_assoc, ← Real.exp_add, show -2 * ψ_star * t + 2 * ψ_star * t = 0 by ring,
    Real.exp_zero, one_mul, ← intervalIntegral.integral_const_mul] at hmul
  refine hmul.trans_eq (by
    congr 1; exact intervalIntegral.integral_congr fun τ _ ↦ by
      dsimp only [M₁]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring)

/-- **Theorem 3(i)**: for a Type I communication weight (`ψ(r) > 0`),
finite limiting population `N_∞ < ∞`, and bounded growth rate `b(t, N_t) ≤ B`, the microscopic
variance vanishes (`V(x_t) → 0`) and opinions converge in Lebesgue measure on `[0, N_∞)` to the
long-time average `m_*`. -/
theorem convergence_micro_pos_finite (hN : HasPopulationGrowth b N) {ψM : ℝ}
    (hψ : IsTypeICommWeight ψ Lψ ψM) {R₀ : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {XB : ℝ} (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hbdd : BddAbove (N '' Ici 0)) (hb_bdd : ∃ B : ℝ, ∀ t ≥ (0 : ℝ), b t (N t) ≤ B) :
    let N_inf := sSup (N '' Ici 0)
    let m_star := (N 0 / N_inf) • microMomentOne N x 0 +
      N_inf⁻¹ • ∫ s in Ioi (0 : ℝ), (b s (N s) * N s) • X s (N s)
    Tendsto (microVariance N x) atTop (𝓝 0) ∧
      ∀ ε > (0 : ℝ),
        Tendsto (fun t ↦ volume {s ∈ Ico (0 : ℝ) N_inf | ε < ‖x t s - m_star‖}) atTop (𝓝 0) := by
  intro N_inf m_star; let R := max R₀ XB; obtain ⟨B, hB⟩ := hb_bdd
  obtain ⟨ψ_star, hψ_pos, hψ_lb⟩ :=
    exists_pos_lower_bound_of_typeI hψ (max_nonneg_of_bd hN hx₀_bd XB)
  have hD_int :=
    integrableOn_microDissipation_of_bddAbove hN hψ.isLipschitz hx₀_bd hX_bd hx hbdd
  have hV_c : ContinuousOn (microVariance N x) (Ici 0) :=
    continuousOn_microVariance_of_global hN hψ.isLipschitz hx
  have hV_int : IntegrableOn (microVariance N x) (Ici 0) volume :=
    (hD_int.const_mul (2 * ψ_star)⁻¹).mono' (hV_c.aestronglyMeasurable measurableSet_Ici)
      (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ by
        rw [Real.norm_of_nonneg (microVariance_nonneg (x := x) (hN.pos ht).le)]
        exact (le_inv_mul_iff₀ (by positivity : 0 < 2 * ψ_star)).2 (mul_comm (2 * ψ_star) _ ▸
          two_mul_psi_mul_microVariance_le_microDissipation hN hψ.isLipschitz hx₀_bd hX_bd hx
            hψ_lb ht))
  have hV_uc : UniformContinuousOn (microVariance N x) (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    have hD_fin : ∫⁻ τ, ‖microDissipation ψ N x τ‖ₑ ∂(volume.restrict (Ici 0)) ≠ ∞ := hD_int.2.ne
    obtain ⟨η, hη_pos, hη⟩ :=
      exists_pos_setLIntegral_lt_of_measure_lt hD_fin (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
    obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ENNReal.ofReal δ₁ < η := by
      rcases eq_or_ne η ∞ with rfl | hη_top
      · exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
      · refine ⟨η.toReal / 2, half_pos (ENNReal.toReal_pos hη_pos.ne' hη_top), ?_⟩
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal hη_top, ENNReal.ofReal_ofNat]
        exact ENNReal.half_lt_self hη_pos.ne' hη_top
    let C_B : ℝ := max B 0 * (2 * R) ^ 2
    have hCB0 : 0 ≤ C_B := mul_nonneg (le_max_right _ _) (sq_nonneg _)
    let δ₂ : ℝ := ε / (2 * (C_B + 1))
    have hδ₂_pos : 0 < δ₂ := by positivity
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t₁ ht₁ t₂ ht₂ hdist ↦ ?_⟩
    have hord (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c) (hca : c - a < min δ₁ δ₂) :
        |microVariance N x c - microVariance N x a| < ε := by
      have hxT := hx (c + 1) (by linarith)
      have haT : a ∈ Icc 0 (c + 1) := ⟨ha, by linarith⟩
      have hcT : c ∈ Icc 0 (c + 1) := ⟨ha.trans hac, by linarith⟩
      have hbal := microVariance_sub_balance hN hψ.isLipschitz hxT haT hcT hac
      let ν : ℝ → ℝ := fun τ ↦
        -b τ (N τ) * microVariance N x τ + b τ (N τ) * microAvgBoundaryDistSq N X x τ
      have hsub_Ici : Icc a c ⊆ Ici 0 := fun _ h ↦ ha.trans h.1
      have hV_Icc : ContinuousOn (microVariance N x) (Icc a c) := hV_c.mono hsub_Ici
      have hV_int_ac :
          IntervalIntegrable (fun τ ↦ -b τ (N τ) * microVariance N x τ) volume a c := by
        have hc_ac : ContinuousOn (fun τ ↦ -b τ (N τ) * microVariance N x τ) (uIcc a c) := by
          rw [uIcc_of_le hac]
          exact ((hN.continuousOn_rate.mono hsub_Ici).neg).mul hV_Icc
        exact hc_ac.intervalIntegrable
      have hM_int_ac :
          IntervalIntegrable (fun τ ↦ b τ (N τ) * microAvgBoundaryDistSq N X x τ) volume a c :=
        (intervalIntegrable_rate_mul_avgBoundaryDistSq hN hψ.isLipschitz hxT hcT).mono_set (by
          rw [uIcc_of_le hac, uIcc_of_le (ha.trans hac)]
          exact Icc_subset_Icc_left ha)
      have hν_int : IntervalIntegrable ν volume a c := hV_int_ac.add hM_int_ac
      have hD_int_ac : IntervalIntegrable (microDissipation ψ N x) volume a c :=
        (intervalIntegrable_microDissipation hN hψ.isLipschitz hxT hcT).mono_set (by
          rw [uIcc_of_le hac, uIcc_of_le (ha.trans hac)]
          exact Icc_subset_Icc_left ha)
      have hν_bd : ∀ τ ∈ uIoc a c, ‖ν τ‖ ≤ C_B := fun τ hτ ↦ by
        have hτ0 : 0 ≤ τ := ha.trans (uIoc_of_le hac ▸ hτ).1.le
        rw [Real.norm_eq_abs, show ν τ = b τ (N τ) * (microAvgBoundaryDistSq N X x τ -
            microVariance N x τ) by dsimp [ν]; ring, abs_mul, abs_of_nonneg (hN.rate_nonneg hτ0)]
        have hR0 := max_nonneg_of_bd hN hx₀_bd XB
        exact mul_le_mul ((hB τ hτ0).trans (le_max_left B 0)) (abs_le.2 ⟨by
          linarith [le_trans (sq_nonneg _) (microAvgBoundaryDistSq_def N X x τ).ge,
            microVariance_le_sq hN hψ.isLipschitz hx₀_bd hX_bd hx hτ0, sq_nonneg R], by
          linarith [microVariance_nonneg (x := x) (hN.pos hτ0).le,
            microAvgBoundaryDistSq_le hN hψ.isLipschitz hx₀_bd hX_bd hx hτ0]⟩)
          (abs_nonneg _) (le_max_right B 0)
      have hν_le : |∫ τ in a..c, ν τ| ≤ C_B * (c - a) := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hac)] using
          intervalIntegral.norm_integral_le_of_norm_le_const hν_bd
      have hmeas : (volume.restrict (Ici 0)) (Icc a c) < η := by
        rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.2 hsub_Ici, Real.volume_Icc]
        exact (ENNReal.ofReal_lt_ofReal_iff hδ₁_pos).2 (hca.trans_le (min_le_left _ _)) |>.trans
          hδ₁_lt
      have hlint : ∫⁻ τ in Icc a c, ‖microDissipation ψ N x τ‖ₑ ∂(volume.restrict (Ici 0)) <
          ENNReal.ofReal (ε / 2) := hη (Icc a c) hmeas
      rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.2 hsub_Ici] at hlint
      have hint_D_Icc : IntegrableOn (fun τ ↦ ‖microDissipation ψ N x τ‖) (Icc a c) volume :=
        (hD_int.mono_set hsub_Ici).norm
      have heq_D : ENNReal.ofReal (∫ τ in Icc a c, ‖microDissipation ψ N x τ‖) =
          ∫⁻ τ in Icc a c, ‖microDissipation ψ N x τ‖ₑ := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_D_Icc
          (Eventually.of_forall fun _ ↦ norm_nonneg _)]
        exact lintegral_congr fun _ ↦ ofReal_norm _
      rw [← heq_D] at hlint
      have hD_lt : ∫ τ in Icc a c, ‖microDissipation ψ N x τ‖ < ε / 2 :=
        (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).1 hlint
      have hD_int_bd : |∫ τ in a..c, microDissipation ψ N x τ| < ε / 2 := by
        have h1 : |∫ τ in a..c, microDissipation ψ N x τ| ≤
            ∫ τ in a..c, ‖microDissipation ψ N x τ‖ := by
          rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hac
        have h2 : ∫ τ in a..c, ‖microDissipation ψ N x τ‖ =
            ∫ τ in Icc a c, ‖microDissipation ψ N x τ‖ := by
          rw [intervalIntegral.integral_of_le hac, ← integral_Icc_eq_integral_Ioc]
        exact (h1.trans_eq h2).trans_lt hD_lt
      have hCB_lt : C_B * (c - a) < ε / 2 := by
        have hlt2 : c - a < ε / (2 * (C_B + 1)) := hca.trans_le (min_le_right _ _)
        have hpos : 0 < C_B + 1 := by linarith
        have h1 : (C_B + 1) * (c - a) < ε / 2 := by
          refine (mul_lt_mul_of_pos_left hlt2 hpos).trans_eq ?_
          field_simp [hpos.ne']
        have h2 : C_B * (c - a) ≤ (C_B + 1) * (c - a) := by nlinarith [sub_nonneg.2 hac]
        linarith
      have hsub_eq : microVariance N x c - microVariance N x a =
          (∫ τ in a..c, ν τ) - ∫ τ in a..c, microDissipation ψ N x τ := by
        rw [hbal, ← intervalIntegral.integral_sub hν_int hD_int_ac]
      rw [hsub_eq]
      exact (abs_sub _ _).trans_lt (by linarith)
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total t₁ t₂ with h12 | h21
    · rw [abs_sub_comm]
      exact hord t₁ t₂ ht₁ h12 (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h12)] at hdist)
    · exact hord t₂ t₁ ht₂ h21 (by rwa [abs_of_nonneg (sub_nonneg.2 h21)] at hdist)
  have hV_lim : Tendsto (microVariance N x) atTop (𝓝 0) :=
    ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hV_int hV_uc
  refine ⟨hV_lim, fun ε hε ↦ ?_⟩
  have hm1_lim : Tendsto (microMomentOne N x) atTop (𝓝 m_star) :=
    tendsto_microMomentOne_of_bddAbove hN hψ.isLipschitz hx hbdd hX_bd
  have hrhs : Tendsto (fun t ↦ ENNReal.ofReal (N_inf * (microVariance N x t +
      ‖microMomentOne N x t - m_star‖ ^ 2) / ε ^ 2) + ENNReal.ofReal (N_inf - N t))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero, add_zero] using
      ((ENNReal.continuous_ofReal.tendsto 0).comp (by
        simpa only [sub_self, norm_zero, zero_pow two_ne_zero, add_zero, mul_zero, zero_div] using
          ((hV_lim.add ((hm1_lim.sub_const m_star).norm.pow 2)).const_mul N_inf).div_const
            (ε ^ 2))).add ((ENNReal.continuous_ofReal.tendsto 0).comp (by
        simpa only [N_inf, sub_self] using (tendsto_const_nhds (x := N_inf)).sub
          (hN.tendsto_limit_of_bddAbove hbdd)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ bot_le) ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
  have hNt := hN.pos ht; have hxT := hx (t + 1) (by linarith)
  have hmeas_lt : volume {s ∈ Ico (0 : ℝ) (N t) | ε < ‖x t s - m_star‖} < ∞ :=
    (measure_mono (sep_subset (Ico (0 : ℝ) (N t)) _)).trans_lt (by simp [Real.volume_Ico])
  have hint_eq : ∫ s in (0 : ℝ)..N t, ‖x t s - m_star‖ ^ 2 =
      N t * (microVariance N x t + ‖microMomentOne N x t - m_star‖ ^ 2) := by
    have hbd := microBoundaryVariance_eq_add (X := fun _ _ ↦ m_star) (x := x) hNt
      (hxT.intervalIntegrable_slice hN ⟨ht, by linarith⟩)
      (hxT.intervalIntegrable_norm_sq hN ⟨ht, by linarith⟩)
    rw [microBoundaryVariance_def, microAvgBoundaryDistSq_def] at hbd
    rw [← hbd, ← mul_assoc, mul_inv_cancel₀ hNt.ne', one_mul]
  refine (measure_mono (fun s hs ↦ (lt_or_ge s (N t)).elim (fun h ↦ Or.inl ⟨⟨hs.1.1, h⟩, hs.2⟩)
    fun h ↦ Or.inr ⟨h, hs.1.2⟩ : {s ∈ Ico (0 : ℝ) N_inf | ε < ‖x t s - m_star‖} ⊆
      {s ∈ Ico (0 : ℝ) (N t) | ε < ‖x t s - m_star‖} ∪ Ico (N t) N_inf)).trans
    ((measure_union_le _ _).trans (add_le_add ?_ (by simp [Real.volume_Ico])))
  rw [← ENNReal.ofReal_toReal hmeas_lt.ne]
  exact ENNReal.ofReal_le_ofReal ((measure_Ico_dist_gt_le hN hx ht m_star hε).trans
    (div_le_div_of_nonneg_right (hint_eq ▸ mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨t, ht, rfl⟩)
      (add_nonneg (microVariance_nonneg (x := x) hNt.le) (sq_nonneg _))) (sq_nonneg ε)))

/-- **Theorem 3(ii) (`\label{thm: Convergence2}`, vanishing growth rate)**: for a Type I
communication weight (`ψ(r) > 0`), if `b(t, N_t) → 0` as `t → ∞`, then the microscopic variance
vanishes (`V(x_t) → 0`). -/
theorem convergence_micro_pos_infinite_tendsto_zero (hN : HasPopulationGrowth b N) {ψM : ℝ}
    (hψ : IsTypeICommWeight ψ Lψ ψM) {R₀ : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {XB : ℝ} (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    (hb : Tendsto (fun t ↦ b t (N t)) atTop (𝓝 0)) :
    Tendsto (microVariance N x) atTop (𝓝 0) := by
  let R := max R₀ XB
  obtain ⟨ψ_star, _, hψ_lb⟩ := exists_pos_lower_bound_of_typeI hψ (max_nonneg_of_bd hN hx₀_bd XB)
  let M₁ := microAvgBoundaryDistSq N X x; let g : ℝ → ℝ := fun s ↦ b s (N s) * M₁ s
  have hg_loc : LocallyIntegrableOn g (Ici 0) :=
    locallyIntegrableOn_rate_mul_avgBoundaryDistSq hN hψ.isLipschitz hx
  obtain ⟨B, hb_bd⟩ := bounded_of_continuousOn_tendsto_zero hN.continuousOn_rate hb
  have hg_le (s : ℝ) (hs : 0 ≤ s) : |g s| ≤ |b s (N s)| * (2 * R) ^ 2 := by
    rw [show |g s| = |b s (N s)| * M₁ s by dsimp [g]; rw [abs_mul,
      abs_of_nonneg (le_trans (sq_nonneg _) (microAvgBoundaryDistSq_def N X x s).ge)]]
    exact mul_le_mul_of_nonneg_left
      (microAvgBoundaryDistSq_le hN hψ.isLipschitz hx₀_bd hX_bd hx hs) (abs_nonneg _)
  have hconv_lim := tendsto_integral_exp_neg_mul_zero_real (by positivity : 0 < 2 * ψ_star) hg_loc
    (fun s hs ↦ (hg_le s hs).trans (mul_le_mul_of_nonneg_right (hb_bd s hs) (sq_nonneg _)))
    (squeeze_zero_norm'
      (h' := by simpa only [abs_zero, zero_mul] using hb.abs.mul_const ((2 * R) ^ 2))
      ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ by
        simpa only [Real.norm_eq_abs] using hg_le s hs))
  have h_tot_lim : Tendsto (fun t ↦ Real.exp (-2 * ψ_star * t) * microVariance N x 0 +
      ∫ s in (0 : ℝ)..t, Real.exp (-(2 * ψ_star) * (t - s)) * g s) atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero] using
      (((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_const_mul_atTop_of_pos (by positivity : 0 < 2 * ψ_star)).2 tendsto_id))).congr
          fun t ↦ by dsimp only [Function.comp_def, id]; congr 1; ring).mul_const
            (microVariance N x 0)).add hconv_lim
  refine squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦
    microVariance_nonneg (x := x) (hN.pos ht).le) ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      (microVariance_le_exp_add_integral hN hψ.isLipschitz hx₀_bd hX_bd hx hψ_lb ht).trans_eq
        (by
          congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by
            dsimp only [g, M₁]; congr 2; ring)) h_tot_lim

/-- **Theorem 3(ii) (`\label{thm: Convergence2}`, polynomial rate `O(t^{-α})`)**: for a Type I
communication weight (`ψ(r) > 0`), if `b(t, N_t) = O(t^{-α})` with `α > 0`, then
`V(x_t) = O(t^{-α})` as `t → ∞`. -/
theorem convergence_micro_pos_infinite_isBigO (hN : HasPopulationGrowth b N) {ψM : ℝ}
    (hψ : IsTypeICommWeight ψ Lψ ψM) {R₀ : ℝ}
    (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {XB : ℝ} (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx : ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x)
    {α : ℝ} (hα : 0 < α) (hb : (fun t ↦ b t (N t)) =O[atTop] fun t ↦ t ^ (-α)) :
    microVariance N x =O[atTop] fun t ↦ t ^ (-α) := by
  let R := max R₀ XB
  obtain ⟨ψ_star, _, hψ_lb⟩ := exists_pos_lower_bound_of_typeI hψ (max_nonneg_of_bd hN hx₀_bd XB)
  obtain ⟨C₁, hC₁_ev⟩ := Asymptotics.isBigO_iff.1 hb
  obtain ⟨T₁, hT₁⟩ := hC₁_ev.exists_forall_of_atTop; let T₂ := max T₁ 1
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hN.continuousOn_rate.mono Icc_subset_Ici_self : ContinuousOn (fun s ↦ b s (N s)) (Icc 0 T₂))
  let C_b := max (max C₁ 0 * (2 : ℝ) ^ α) (max K₀ 0 * (1 + T₂) ^ α)
  have hT₂_pos : 0 < 1 + T₂ := by linarith [le_max_right T₁ 1]
  have hCb0 : 0 ≤ C_b :=
    le_max_of_le_right (mul_nonneg (le_max_right _ _) (rpow_nonneg hT₂_pos.le _))
  let M₁ := microAvgBoundaryDistSq N X x; let g : ℝ → ℝ := fun s ↦ b s (N s) * M₁ s
  have hg_loc : LocallyIntegrableOn g (Ici 0) :=
    locallyIntegrableOn_rate_mul_avgBoundaryDistSq hN hψ.isLipschitz hx
  have hb_bd : ∀ s ≥ (0 : ℝ), |b s (N s)| ≤ C_b * (1 + s) ^ (-α) := fun s hs ↦ by
    rcases le_total s T₂ with hs2 | hs2
    · refine ((hK₀ s ⟨hs, hs2⟩).trans (le_max_left K₀ 0)).trans ?_
      have h1 : max K₀ 0 = max K₀ 0 * (1 + T₂) ^ α * (1 + T₂) ^ (-α) := by
        rw [mul_assoc, ← rpow_add hT₂_pos, add_neg_cancel, rpow_zero, mul_one]
      exact h1 ▸ mul_le_mul (le_max_right _ _) (rpow_le_rpow_of_nonpos (by linarith)
        (by linarith) (neg_nonpos.2 hα.le)) (rpow_nonneg hT₂_pos.le _) hCb0
    · have h1 := hT₁ s ((le_max_left T₁ 1).trans hs2)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (rpow_nonneg hs _)] at h1
      have hs1 : 1 ≤ s := (le_max_right T₁ 1).trans hs2
      have hpow_s : s ^ (-α) = (2 : ℝ) ^ α * (2 * s) ^ (-α) := by
        rw [mul_rpow zero_le_two hs, ← mul_assoc, ← rpow_add two_pos, add_neg_cancel, rpow_zero,
          one_mul]
      calc |b s (N s)| ≤ max C₁ 0 * s ^ (-α) :=
            h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hs _))
        _ = (max C₁ 0 * (2 : ℝ) ^ α) * (2 * s) ^ (-α) := by rw [hpow_s]; ring
        _ ≤ C_b * (1 + s) ^ (-α) := mul_le_mul (le_max_left _ _) (rpow_le_rpow_of_nonpos
            (by linarith : 0 < 1 + s) (by linarith : 1 + s ≤ 2 * s) (neg_nonpos.2 hα.le))
            (rpow_nonneg (by linarith) _) hCb0
  have hconv_O := isBigO_integral_exp_neg_mul_rpow_real (by positivity : 0 < 2 * ψ_star) hα
    (C₀ := C_b * (2 * R) ^ 2) hg_loc fun s hs ↦ by
      have hM0 : 0 ≤ M₁ s := le_trans (sq_nonneg _) (microAvgBoundaryDistSq_def N X x s).ge
      rw [show |g s| = |b s (N s)| * M₁ s by dsimp [g]; rw [abs_mul, abs_of_nonneg hM0]]
      exact (mul_le_mul (hb_bd s hs) (microAvgBoundaryDistSq_le hN hψ.isLipschitz hx₀_bd hX_bd
        hx hs) hM0 (mul_nonneg hCb0 (rpow_nonneg (by linarith) _))).trans_eq (by ring)
  obtain ⟨C_e, hC_e, hexp_rpow⟩ := ODE.exists_rpow_mul_exp_neg_le_one_add_rpow_neg hα.le
    (c := 2 * ψ_star) (by positivity) (A := 1) zero_lt_one
  have hexp_O : (fun t ↦ Real.exp (-2 * ψ_star * t) * microVariance N x 0) =O[atTop]
      fun t ↦ t ^ (-α) := Asymptotics.isBigO_iff.2 ⟨C_e * microVariance N x 0,
    (eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ by
      have ht0 : 0 ≤ t := zero_le_one.trans ht; have h1 := hexp_rpow zero_lt_one le_rfl ht0
      rw [one_rpow, one_mul, mul_one] at h1
      have hV0 := microVariance_nonneg (x := x) (hN.pos le_rfl).le
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hV0),
        Real.norm_of_nonneg (rpow_nonneg ht0 _), show -2 * ψ_star * t = -(2 * ψ_star) * t by ring]
      exact (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos (by linarith : 0 < t) (by linarith : t ≤ 1 + t)
          (neg_nonpos.2 hα.le)) hC_e.le)) hV0).trans_eq (by ring)⟩
  obtain ⟨C_tot, hC_tot_ev⟩ := Asymptotics.isBigO_iff.1 (hexp_O.add hconv_O)
  refine Asymptotics.isBigO_iff.2 ⟨C_tot, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), hC_tot_ev] with t ht hCt
  rw [Real.norm_of_nonneg (microVariance_nonneg (x := x) (hN.pos ht).le)]
  have hrew : Real.exp (-2 * ψ_star * t) * microVariance N x 0 +
      ∫ s in (0 : ℝ)..t, Real.exp (-2 * ψ_star * (t - s)) * (b s (N s) * M₁ s) =
      Real.exp (-2 * ψ_star * t) * microVariance N x 0 +
      ∫ s in (0 : ℝ)..t, Real.exp (-(2 * ψ_star) * (t - s)) * g s := by
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [g, M₁]; congr 2; ring
  exact (microVariance_le_exp_add_integral hN hψ.isLipschitz hx₀_bd hX_bd hx hψ_lb ht).trans
    (hrew ▸ (le_abs_self _).trans (by simpa only [Pi.add_apply, Real.norm_eq_abs] using hCt))

end PositiveWeightConvergence

section Witnesses

private lemma isClassicalConsensusSolution_mono_time {d : ℕ} {ψ : ℝ → ℝ} {b : ℝ → ℝ → ℝ}
    {N : ℝ → ℝ} {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hN : HasPopulationGrowth b N) {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T₂ x) :
    IsClassicalConsensusSolution ψ N x₀ X T₁ x := by
  rcases (isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hx with
    ⟨hm, ⟨M, hbd⟩, hinit, hbdry, hd1, hd2⟩
  refine (isClassicalConsensusSolution_iff _ _ _ _ _ _).2 ⟨hm, ⟨M, fun p hp ↦
    have hp' := mem_consensusDomain_iff.1 hp
    hbd p (mem_consensusDomain_iff.2 ⟨hp'.1, hp'.2.1.trans hT₁₂, hp'.2.2⟩)⟩, hinit,
    fun t ht ↦ hbdry t ⟨ht.1, ht.2.trans hT₁₂⟩, fun p hp ↦
      have hp' := mem_consensusDomain₁_iff.1 hp
      (hd1 p (mem_consensusDomain₁_iff.2 ⟨hp'.1, hp'.2.1, hp'.2.2.1,
        hp'.2.2.2.trans hT₁₂⟩)).mono (Icc_subset_Icc_right hT₁₂),
    fun p hp ↦
      have hp' := mem_consensusDomain₂_iff.1 hp
      (hd2 p (mem_consensusDomain₂_iff.2 ⟨hp'.1, hp'.2.1.trans (hN.monotoneOn hT₁
        (hT₁.trans hT₁₂) hT₁₂), hp'.2.2.1, hp'.2.2.2.trans hT₁₂⟩)).mono
        (Icc_subset_Icc_right hT₁₂)⟩

private lemma exists_global_isClassicalConsensusSolution {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ}
    {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ} (hN : HasPopulationGrowth b N) (hstrict : StrictMonoOn N (Ici 0))
    (hψ : IsLipschitzCommWeight ψ Lψ) {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} (hx₀_meas : Measurable x₀)
    {R₀ : ℝ} (hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ R₀)
    {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable (Function.uncurry X))
    {XB : ℝ} (hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ XB)
    (hx₀_bdry : x₀ (N 0) = X 0 (N 0)) :
    ∃ x : ℝ → ℝ → EuclideanSpace ℝ (Fin d),
      ∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x := by
  choose xseq hxseq huniq using fun k : ℕ ↦ existsUnique_isClassicalConsensusSolution hN hstrict hψ
    hx₀_meas hx₀_bd hX_meas (T := (k : ℝ) + 1) (XB := XB) (fun t ht ↦ hX_bd t ht.1) (by positivity)
    hx₀_bdry
  let x : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun t s ↦ xseq (Nat.floor (max t 0)) t s
  have heq_dom (k : ℕ) (p : ℝ × ℝ) (hp : p ∈ consensusDomain N ((k : ℝ) + 1)) :
      x p.2 p.1 = xseq k p.2 p.1 :=
    let hp' := mem_consensusDomain_iff.1 hp; let m := Nat.floor (max p.2 0)
    have hpm : p ∈ consensusDomain N ((m : ℝ) + 1) := mem_consensusDomain_iff.2
      ⟨hp'.1, ((le_max_left p.2 0).trans_lt (Nat.lt_floor_add_one (max p.2 0))).le, hp'.2.2⟩
    (le_total m k).elim
      (fun _ ↦ (huniq m (xseq k) (isClassicalConsensusSolution_mono_time hN (by positivity)
        (by gcongr) (hxseq k)) p hpm).symm)
      fun _ ↦ huniq k (xseq m) (isClassicalConsensusSolution_mono_time hN (by positivity)
        (by gcongr) (hxseq m)) p hp
  have hx_meas : Measurable (Function.uncurry x) := fun s hs ↦ by
    rw [show (Function.uncurry x) ⁻¹' s = ⋃ k : ℕ, {q : ℝ × ℝ | Nat.floor (max q.1 0) = k} ∩
        (Function.uncurry (xseq k)) ⁻¹' s by ext ⟨t, u⟩; simp [x]]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.inter
      (((Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp
        (continuous_fst.max continuous_const).measurable) (measurableSet_singleton k))
      (((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 (hxseq k)).1 hs)
  refine ⟨x, fun T hT ↦ ?_⟩; let K := Nat.ceil T
  have hTK : T ≤ (K : ℝ) + 1 := (Nat.le_ceil T).trans (by linarith)
  rcases (isClassicalConsensusSolution_iff _ _ _ _ _ _).1
    (isClassicalConsensusSolution_mono_time hN hT.le hTK (hxseq K)) with
    ⟨_, ⟨M, hbd⟩, hinit, hbdry, hd1, hd2⟩
  have hdomK (p : ℝ × ℝ) (hp : p ∈ consensusDomain N T) : x p.2 p.1 = xseq K p.2 p.1 :=
    have hp' := mem_consensusDomain_iff.1 hp
    heq_dom K p (mem_consensusDomain_iff.2 ⟨hp'.1, hp'.2.1.trans hTK, hp'.2.2⟩)
  have hker_eq (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 (N t)) :
      consensusKernelField ψ N (xseq K) t s = consensusKernelField ψ N x t s := by
    rw [consensusKernelField_def, consensusKernelField_def]
    refine congr_arg _ <| intervalIntegral.integral_congr fun s' hs' ↦ ?_
    rw [uIcc_of_le (hN.pos ht.1).le] at hs'
    rw [hdomK (s', t) (mem_consensusDomain_iff.2 ⟨ht.1, ht.2, hs'.1, hs'.2⟩),
      hdomK (s, t) (mem_consensusDomain_iff.2 ⟨ht.1, ht.2, hs.1, hs.2⟩)]
  refine (isClassicalConsensusSolution_iff _ _ _ _ _ _).2 ⟨hx_meas,
    ⟨M, fun p hp ↦ (hdomK p hp).symm ▸ hbd p hp⟩,
    fun s hs ↦ (hdomK (s, 0) (mem_consensusDomain_iff.2 ⟨le_rfl, hT.le, hs⟩)).symm ▸ hinit s hs,
    fun t ht ↦ (hdomK (N t, t)
      (mem_consensusDomain_iff.2 ⟨ht.1, ht.2, (hN.pos ht.1).le, le_rfl⟩)).symm ▸ hbdry t ht,
    fun p hp ↦ by
      have hp' := mem_consensusDomain₁_iff.1 hp
      have hsNp : p.1 ∈ Icc 0 (N p.2) := ⟨hp'.1, hp'.2.1.trans (hN.le_self hp'.2.2.1)⟩
      rw [← hker_eq p.2 ⟨hp'.2.2.1, hp'.2.2.2⟩ p.1 hsNp]
      exact (hd1 p hp).congr (fun t ht ↦ hdomK (p.1, t) (mem_consensusDomain_iff.2
        ⟨ht.1, ht.2, hp'.1, hp'.2.1.trans (hN.le_self ht.1)⟩))
        (hdomK (p.1, p.2) (mem_consensusDomain_iff.2 ⟨hp'.2.2.1, hp'.2.2.2, hsNp⟩)),
    fun p hp ↦ by
      have hp' := mem_consensusDomain₂_iff.1 hp; have hp0 := populationGrowthInv_nonneg N p.1
      have hNt_le {u} (hu : populationGrowthInv N p.1 ≤ u) := (le_apply_iff_populationGrowthInv_le
        hN hstrict hT.le ⟨hp'.1.le, hp'.2.1⟩ (hp0.trans hu)).2 hu
      have hsNp : p.1 ∈ Icc 0 (N p.2) := ⟨hN.zero_pos.le.trans hp'.1.le, hNt_le hp'.2.2.1⟩
      rw [← hker_eq p.2 ⟨hp0.trans hp'.2.2.1, hp'.2.2.2⟩ p.1 hsNp]
      exact (hd2 p hp).congr (fun t ht ↦ hdomK (p.1, t) (mem_consensusDomain_iff.2
        ⟨hp0.trans ht.1, ht.2, hsNp.1, hNt_le ht.1⟩))
        (hdomK (p.1, p.2) (mem_consensusDomain_iff.2 ⟨hp0.trans hp'.2.2.1, hp'.2.2.2, hsNp⟩))⟩

private lemma norm_toLp2_le_two {a b : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 := by
  have hsq : ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, sq_abs]; nlinarith
  nlinarith [norm_nonneg (!₂[a, b] : EuclideanSpace ℝ (Fin 2))]

/-- Active finite-growth witness on `EuclideanSpace ℝ (Fin 2)` inhabiting `convergence_micro_finite`
with non-constant `x₀`, non-constant `X`, `N t = 2 - exp (-t) → 2`, and `ψ r = max (1 - r) 0`. -/
theorem witness_convergence_micro_finite :
    let b : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (-t) / (2 - Real.exp (-t))
    let N : ℝ → ℝ := fun t ↦ 2 - Real.exp (-t)
    let ψ : ℝ → ℝ := fun r ↦ max (1 - r) 0
    let x₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ !₂[1 - s, (1 + s ^ 2)⁻¹]
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun t n ↦ !₂[t / (1 + t ^ 2), (1 + n ^ 2)⁻¹]
    HasPopulationGrowth b N ∧ IsStrictlyUnitSupportedCommWeight ψ 1 ∧
      BddAbove (N '' Ici 0) ∧ sSup (N '' Ici 0) = 2 ∧ x₀ 0 ≠ x₀ 1 ∧ X 0 1 ≠ X 1 1 ∧
      ∃ x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) ∧
        Tendsto (microMomentOne N x) atTop (𝓝 ((1 / 2 : ℝ) • microMomentOne N x 0 +
          (2 : ℝ)⁻¹ • ∫ s in Ioi (0 : ℝ), (b s (N s) * N s) • X s (N s))) ∧
        ∃ (J : ℕ) (C : Fin J → Set ℝ), 1 ≤ J ∧ (∀ j, MeasurableSet (C j)) ∧
          (∀ j, C j ⊆ Ico (0 : ℝ) 2) ∧ Pairwise (Function.onFun Disjoint C) ∧
          (∑ j : Fin J, (volume (C j)).toReal = 2) ∧
          (volume (Ico (0 : ℝ) 2 \ ⋃ j, C j) = 0) ∧
          (∀ j, ∀ s ∈ C j, ∀ s' ∈ C j, Tendsto (fun t ↦ ‖x t s - x t s'‖) atTop (𝓝 0)) ∧
          (∀ i j, i ≠ j → ∀ s ∈ C i, ∀ s' ∈ C j, 1 ≤ liminf (fun t ↦ ‖x t s - x t s'‖) atTop) := by
  intro b N ψ x₀ X
  have hden (t : ℝ) (ht : 0 ≤ t) : 1 ≤ 2 - Real.exp (-t) := by
    linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 ht)]
  have hN : HasPopulationGrowth b N := (hasPopulationGrowth_iff _ _).2 ⟨by dsimp [N]; norm_num,
    (Real.continuous_exp.comp continuous_fst.neg).continuousOn.div
      (continuousOn_const.sub (Real.continuous_exp.comp continuous_fst.neg).continuousOn)
      (fun p hp ↦ by dsimp; linarith [hden p.1 hp.1]),
    fun t ht _ _ ↦ div_nonneg (Real.exp_pos _).le (by linarith [hden t ht]), fun t ht ↦
      (((hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t).fun_neg.exp).congr_deriv
        (by dsimp [id]; ring) : HasDerivAt N (Real.exp (-t)) t).hasDerivWithinAt.congr_deriv
        (by dsimp only [b, N]; field_simp [(by linarith [hden t ht] : 2 - Real.exp (-t) ≠ 0)])⟩
  have hstrict : StrictMonoOn N (Ici 0) := fun _ _ _ _ h12 ↦ by
    dsimp only [N]; linarith [Real.exp_lt_exp.2 (neg_lt_neg h12)]
  have hN0 : N 0 = 1 := by dsimp [N]; norm_num
  have hψ := isStrictlyUnitSupportedCommWeight_one_sub_max
  have hx₀_cont : Continuous x₀ := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi_iff.2 fun i ↦ by
      fin_cases i
      · exact continuous_const.sub continuous_id
      · exact (continuous_const.add (continuous_id.pow 2)).inv₀
          fun s ↦ show (1 : ℝ) + s ^ 2 ≠ 0 by positivity)
  have hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ 2 := fun s hs ↦ by
    rw [hN0] at hs
    refine norm_toLp2_le_two ?_ ?_
    · nlinarith [hs.1, hs.2]
    · rw [inv_pow, inv_le_one₀ (by positivity)]; nlinarith [sq_nonneg s]
  have hx₀_ne : x₀ 0 ≠ x₀ 1 := fun h ↦ by
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [x₀] at hv
  have hX_cont : Continuous (Function.uncurry X) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi_iff.2 fun i ↦ by
      fin_cases i
      · exact continuous_fst.div (continuous_const.add (continuous_fst.pow 2))
          fun p ↦ by dsimp; positivity
      · exact (continuous_const.add (continuous_snd.pow 2)).inv₀ fun p ↦ by dsimp; positivity)
  have hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ 2 := fun t _ ↦ norm_toLp2_le_two
    (by rw [div_pow, div_le_one (by positivity)]; nlinarith [sq_nonneg (t ^ 2 - 1)])
    (by rw [inv_pow, inv_le_one₀ (by positivity)]; nlinarith [sq_nonneg (N t)])
  have hx₀_bdry : x₀ (N 0) = X 0 (N 0) := by
    ext i; fin_cases i <;> simp [x₀, X, hN0]
  have hbdd : BddAbove (N '' Ici 0) := ⟨2, by rintro _ ⟨t, _, rfl⟩; linarith [Real.exp_pos (-t)]⟩
  have hN_inf : sSup (N '' Ici 0) = 2 := tendsto_nhds_unique (hN.tendsto_limit_of_bddAbove hbdd)
    (by simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot))
  obtain ⟨x, hx⟩ := exists_global_isClassicalConsensusSolution hN hstrict hψ.isTypeII.isLipschitz
    hx₀_cont.measurable hx₀_bd hX_cont.measurable hX_bd hx₀_bdry
  have hconv := convergence_micro_finite hN hψ hx₀_bd hX_bd hx hbdd
  rw [hN_inf, hN0] at hconv; dsimp only at hconv
  exact ⟨hN, hψ, hbdd, hN_inf, hx₀_ne, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [X] at h0,
    x, hx, hconv⟩

private lemma hasC1Asymptotic_witness_inf
    (hN : HasPopulationGrowth (fun t _ ↦ (1 + t)⁻¹) (fun t : ℝ ↦ 1 + t))
    (hN_inf : Tendsto (fun t : ℝ ↦ 1 + t) atTop atTop) :
    HasC1Asymptotic (fun t : ℝ ↦ 1 + t)
      (fun _ n ↦ (!₂[1, (1 + n ^ 2)⁻¹] : EuclideanSpace ℝ (Fin 2))) := by
  let N : ℝ → ℝ := fun t ↦ 1 + t; let X_c : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ n ↦ !₂[1, (1 + n ^ 2)⁻¹]
  let g : ℝ → _ := fun s ↦ !₂[0, (1 + (N s) ^ 2)⁻¹]
  have hg_cont : Continuous g := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi_iff.2 fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact (continuous_const.add ((continuous_const.add continuous_id).pow 2)).inv₀
          fun _ ↦ by dsimp [N]; positivity)
  have hg_norm (t : ℝ) : ‖g t‖ = (1 + (N t) ^ 2)⁻¹ := by
    have hsq : ‖g t‖ ^ 2 = ((1 + (N t) ^ 2)⁻¹) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, g, sq_abs]
    nlinarith [norm_nonneg (g t), show (0 : ℝ) ≤ (1 + (N t) ^ 2)⁻¹ by positivity]
  have hg_lim : Tendsto g atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 <|
    (tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
      ((tendsto_pow_atTop two_ne_zero).comp hN_inf))).congr fun t ↦ (hg_norm t).symm
  have hsplit (s : ℝ) : X s (N s) = X_c + g s := by ext i; fin_cases i <;> simp [X, X_c, g]
  have hderiv_N (s : ℝ) : deriv N s = 1 := ((hasDerivAt_id s).const_add (1 : ℝ)).deriv
  have hC1_c := hasC1Asymptotic_const hN hN_inf X_c; rw [hasC1Asymptotic_iff] at hC1_c ⊢
  have hcomb := (hC1_c.add (tendsto_inv_smul_integral_deriv_smul_zero hN hN_inf
    (hg_cont.continuousOn.locallyIntegrableOn measurableSet_Ici) (fun t _ ↦ (hg_norm t).le.trans
      (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (N t)]))) hg_lim)).sub hg_lim
  rw [add_zero, sub_zero] at hcomb
  refine hcomb.congr fun t ↦ ?_
  have hsplit_int : ∫ s in (0 : ℝ)..t, deriv N s • X s (N s) =
      (∫ s in (0 : ℝ)..t, deriv N s • X_c) + ∫ s in (0 : ℝ)..t, deriv N s • g s := by
    rw [← intervalIntegral.integral_add
      (by simp_rw [hderiv_N]; exact continuous_const.intervalIntegrable 0 t)
      (by simp_rw [hderiv_N, one_smul]; exact hg_cont.intervalIntegrable 0 t)]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [hsplit s, smul_add]
  dsimp only [N, X] at hsplit_int hsplit; rw [hsplit_int, hsplit t, smul_add]; abel

/-- Active infinite-growth Type I witness on `EuclideanSpace ℝ (Fin 2)` inhabiting both
`convergence_micro_infinite_hasC1` and `convergence_micro_pos_infinite_isBigO` (`α = 1`). -/
theorem witness_convergence_micro_infinite :
    let b : ℝ → ℝ → ℝ := fun t _ ↦ (1 + t)⁻¹
    let N : ℝ → ℝ := fun t ↦ 1 + t
    let ψ : ℝ → ℝ := fun r ↦ (1 + r)⁻¹
    let x₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ !₂[s, (1 + s ^ 2)⁻¹]
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ n ↦ !₂[1, (1 + n ^ 2)⁻¹]
    HasPopulationGrowth b N ∧ Tendsto N atTop atTop ∧ IsTypeICommWeight ψ 1 1 ∧
      HasC1Asymptotic N X ∧ ((fun t ↦ b t (N t)) =O[atTop] fun t ↦ t ^ (-1 : ℝ)) ∧
      x₀ 0 ≠ x₀ 1 ∧ X 0 0 ≠ X 0 1 ∧
      ∃ x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ T > (0 : ℝ), IsClassicalConsensusSolution ψ N x₀ X T x) ∧
        Tendsto (fun t ↦ microMomentOne N x t - X t (N t)) atTop (𝓝 0) ∧
        Tendsto (microVariance N x) atTop (𝓝 0) ∧
        (microVariance N x =O[atTop] fun t ↦ t ^ (-1 : ℝ)) := by
  intro b N ψ x₀ X
  have hN : HasPopulationGrowth b N := (hasPopulationGrowth_iff _ _).2 ⟨by dsimp [N]; norm_num,
    ((continuousOn_const (c := (1 : ℝ))).add continuousOn_fst).inv₀
      (fun p hp ↦ by have hp1 : 0 ≤ p.1 := hp.1; dsimp; linarith),
    fun t ht _ _ ↦ inv_nonneg.2 (by linarith), fun t ht ↦
      ((hasDerivAt_id t).const_add (1 : ℝ)).hasDerivWithinAt.congr_deriv (by
        dsimp only [b, N]; field_simp [(by linarith : 1 + t ≠ 0)])⟩
  have hstrict : StrictMonoOn N (Ici 0) := fun _ _ _ _ h ↦ by dsimp [N]; linarith
  have hN_inf : Tendsto N atTop atTop := tendsto_const_nhds.add_atTop tendsto_id
  have hψ : IsTypeICommWeight ψ 1 1 := (isTypeICommWeight_iff _ _ _).2
    ⟨(isLipschitzCommWeight_iff _ _).2 ⟨zero_le_one, fun r hr ↦ inv_nonneg.2 (by linarith),
      fun r₁ hr₁ r₂ hr₂ ↦ by
        rw [one_mul, show (1 + r₁)⁻¹ - (1 + r₂)⁻¹ = (r₂ - r₁) / ((1 + r₁) * (1 + r₂)) by
          field_simp; ring, abs_div, abs_of_pos (mul_pos (by linarith : 0 < 1 + r₁)
          (by linarith : 0 < 1 + r₂)), abs_sub_comm]
        exact div_le_self (abs_nonneg _) (by nlinarith)⟩,
      fun r hr ↦ inv_pos.2 (by linarith), fun r hr ↦ inv_le_one_of_one_le₀ (by linarith)⟩
  have hN0 : N 0 = 1 := by dsimp [N]; norm_num
  have hx₀_cont : Continuous x₀ := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi_iff.2 fun i ↦ by
      fin_cases i
      · exact continuous_id
      · exact (continuous_const.add (continuous_id.pow 2)).inv₀
          fun s ↦ show (1 : ℝ) + s ^ 2 ≠ 0 by positivity)
  have hx₀_bd : ∀ s ∈ Icc (0 : ℝ) (N 0), ‖x₀ s‖ ≤ 2 := fun s hs ↦ by
    rw [hN0] at hs
    refine norm_toLp2_le_two ?_ ?_
    · nlinarith [hs.1, hs.2]
    · rw [inv_pow, inv_le_one₀ (by positivity)]; nlinarith [sq_nonneg s]
  have hx₀_ne : x₀ 0 ≠ x₀ 1 := fun h ↦ by
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [x₀] at hv
  have hX_cont : Continuous (Function.uncurry X) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi_iff.2 fun i ↦ by
      fin_cases i <;> [exact continuous_const;
        exact (continuous_const.add (continuous_snd.pow 2)).inv₀ fun p ↦ by dsimp; positivity])
  have hX_bd : ∀ t ≥ (0 : ℝ), ‖X t (N t)‖ ≤ 2 := fun t _ ↦ norm_toLp2_le_two (one_pow 2).le
    (by rw [inv_pow, inv_le_one₀ (by positivity)]; nlinarith [sq_nonneg (N t)])
  have hx₀_bdry : x₀ (N 0) = X 0 (N 0) := by
    ext i; fin_cases i <;> simp [x₀, X, hN0]
  have hC1 : HasC1Asymptotic N X := hasC1Asymptotic_witness_inf hN hN_inf
  have hb_O : (fun t ↦ b t (N t)) =O[atTop] fun t ↦ t ^ (-1 : ℝ) := Asymptotics.isBigO_iff.2
    ⟨1, (eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith)),
        Real.norm_of_nonneg (rpow_nonneg (by linarith) _), Real.rpow_neg_one, one_mul]
      exact inv_anti₀ (by linarith) (by linarith)⟩
  obtain ⟨x, hx⟩ := exists_global_isClassicalConsensusSolution hN hstrict hψ.isLipschitz
    hx₀_cont.measurable hx₀_bd hX_cont.measurable hX_bd hx₀_bdry
  have h1 := convergence_micro_infinite_hasC1 hN hN_inf hψ.isLipschitz hx hC1
  have h2 := convergence_micro_pos_infinite_isBigO hN hψ hx₀_bd hX_bd hx zero_lt_one hb_O
  refine ⟨hN, hN_inf, hψ, hC1, hb_O, hx₀_ne, fun h ↦ ?_, x, hx, h1.1, h1.2, h2⟩
  have hv1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; norm_num [X] at hv1

end Witnesses

end Papers.arxiv_2505_19791
