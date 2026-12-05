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

public import Papers.arxiv_2505_19791.MicroWellPosedness
public import Papers.arxiv_2505_19791.MicroMomentsBalance
public import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Integral.Measurable
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Macroscopic Derivation, Velocity Regularity, and Continuity Equation Bridge

Formalizes Section 6.1 (`\label{proposition: kinet_derivation}`, `\eqref{eq: emp_meas}`,
`\eqref{eq: Weak_form}`, Def. 2) and Section 6.2 of `arXiv:2505.19791`: `W₁` continuity of
`microEmpiricalCurve`, `kineticVelocity` regularity, Proposition 6 (weak form on `C_c^1`), and
the `IsContinuityEquationWithSource` bridge (`witness_kineticDerivation`).

Source correspondence: Section 6.1 and Section 6.2 of `arXiv:2505.19791`. Source discrepancies:
None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Convolution ENNReal NNReal Topology

namespace Papers.arxiv_2505_19791

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ProbEuc (d : ℕ) := ProbabilityMeasure (Euc d)

section EmpiricalMeasure

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ} {T : ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

/-- Continuity of `ψ` on `[0, ∞)` deduced from `IsLipschitzCommWeight`. -/
theorem IsLipschitzCommWeight.continuousOn (hψ : IsLipschitzCommWeight ψ Lψ) :
    ContinuousOn ψ (Ici 0) := Metric.continuousOn_iff.2 fun r hr ε hε ↦ ⟨ε / (Lψ + 1),
  div_pos hε (by linarith [hψ.lipConst_nonneg]), fun r' hr' hd ↦ by
    rw [Real.dist_eq] at hd ⊢; have := hψ.lipConst_nonneg
    nlinarith [hψ.lip r' hr' r hr, mul_le_mul_of_nonneg_left hd.le this,
      mul_div_cancel₀ ε (by linarith : Lψ + 1 ≠ 0)]⟩

private lemma continuous_kernelVec (hψ : ContinuousOn ψ (Ici 0)) (z : Euc d) :
    Continuous (fun y : Euc d ↦ ψ ‖y - z‖ • (y - z)) :=
  (hψ.comp_continuous (continuous_id.sub continuous_const).norm fun _ ↦ norm_nonneg _).smul
    (continuous_id.sub continuous_const)

private lemma abs_inv_mul_intervalIntegral_le {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} {C : ℝ}
    (hg : ∀ᵐ s ∂volume.restrict (Ioo 0 a), ‖g s‖ ≤ C) : |a⁻¹ * ∫ s in (0 : ℝ)..a, g s| ≤ C := by
  rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo, abs_mul,
    abs_of_nonneg (inv_nonneg.2 ha.le)]
  have h := norm_setIntegral_le_of_norm_le_const_ae measure_Ioo_lt_top hg
  rw [Real.volume_real_Ioo_of_le ha.le, Real.norm_eq_abs, sub_zero] at h
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.2 ha.le)).trans_eq (by field_simp [ha.ne'])

/-- Probability measure property of `microEmpiricalMeasure N x t` (`\eqref{eq: emp_meas}`). -/
theorem isProbabilityMeasure_microEmpiricalMeasure {t : ℝ} (hNt : 0 < N t)
    (hxm : Measurable (x t)) : IsProbabilityMeasure (microEmpiricalMeasure N x t) := ⟨by
  rw [microEmpiricalMeasure_def, smul_apply, smul_eq_mul, Measure.map_apply hxm .univ,
    preimage_univ, Measure.restrict_apply .univ, univ_inter, Real.volume_Ioo, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hNt).ne' ENNReal.ofReal_ne_top⟩

/-- Integration against `microEmpiricalMeasure N x t` equals the normalized `0..N t` integral. -/
theorem integral_microEmpiricalMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (hNt : 0 ≤ N t) (hxm : Measurable (x t))
    {g : EuclideanSpace ℝ (Fin d) → F} (hgm : StronglyMeasurable g) :
    ∫ y, g y ∂microEmpiricalMeasure N x t = (N t)⁻¹ • ∫ s in (0 : ℝ)..N t, g (x t s) := by
  rw [microEmpiricalMeasure_def, integral_smul_measure, integral_map hxm.aemeasurable
    hgm.aestronglyMeasurable, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hNt, ENNReal.toReal_inv, ENNReal.toReal_ofReal hNt]

/-- `kineticVelocity` on `microEmpiricalMeasure N x t` equals the averaged interaction integral. -/
theorem kineticVelocity_microEmpiricalMeasure (hψ : ContinuousOn ψ (Ici 0)) {t : ℝ}
    (hNt : 0 ≤ N t) (hxm : Measurable (x t)) (z : EuclideanSpace ℝ (Fin d)) :
    kineticVelocity ψ (microEmpiricalMeasure N x t) z =
      (N t)⁻¹ • ∫ s' in (0 : ℝ)..N t, ψ ‖x t s' - z‖ • (x t s' - z) := by
  rw [kineticVelocity_def]
  exact integral_microEmpiricalMeasure hNt hxm (continuous_kernelVec hψ z).stronglyMeasurable

/-- At `x t s`, `kineticVelocity` on `microEmpiricalMeasure N x t` equals `consensusKernelField`. -/
theorem kineticVelocity_microEmpiricalMeasure_apply (hψ : ContinuousOn ψ (Ici 0)) {t : ℝ}
    (hNt : 0 ≤ N t) (hxm : Measurable (x t)) (s : ℝ) :
    kineticVelocity ψ (microEmpiricalMeasure N x t) (x t s) = consensusKernelField ψ N x t s := by
  rw [consensusKernelField_def]; exact kineticVelocity_microEmpiricalMeasure hψ hNt hxm (x t s)

/-- Support bound for `microEmpiricalMeasure N x t` in `closedBall 0 M`. -/
theorem microEmpiricalMeasure_compl_closedBall_eq_zero {t M : ℝ} (hxm : Measurable (x t))
    (hx_bd : ∀ s ∈ Ioo (0 : ℝ) (N t), ‖x t s‖ ≤ M) :
    microEmpiricalMeasure N x t (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M)ᶜ = 0 := by
  rw [microEmpiricalMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply hxm measurableSet_closedBall.compl,
    Measure.restrict_apply (hxm measurableSet_closedBall.compl),
    show x t ⁻¹' (Metric.closedBall 0 M)ᶜ ∩ Ioo (0 : ℝ) (N t) = ∅ from eq_empty_iff_forall_notMem.2
      fun s hm ↦ hm.1 (by simpa [Metric.mem_closedBall, dist_zero_right] using hx_bd s hm.2),
    measure_empty, mul_zero]

/-- Finite `p`-th moment of `microEmpiricalMeasure N x t` under boundedness on `(0, N t)`. -/
theorem hasFiniteMoment_microEmpiricalMeasure (p : ℝ≥0∞) {t M : ℝ} (hNt : 0 < N t)
    (hxm : Measurable (x t)) (hx_bd : ∀ s ∈ Ioo (0 : ℝ) (N t), ‖x t s‖ ≤ M) :
    TauCeti.HasFiniteMoment p (microEmpiricalMeasure N x t) :=
  have := isProbabilityMeasure_microEmpiricalMeasure hNt hxm
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : Euc d) Metric.isBounded_closedBall
    (ae_iff.2 (microEmpiricalMeasure_compl_closedBall_eq_zero hxm hx_bd))

/-- Specialization of `hasFiniteMoment_microEmpiricalMeasure` to classical solutions on `[0, T]`. -/
theorem hasFiniteMoment_microEmpiricalMeasure_of_sol (p : ℝ≥0∞)
    (hN : HasPopulationGrowth b N) (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : TauCeti.HasFiniteMoment p (microEmpiricalMeasure N x t) :=
  let ⟨_, hM⟩ := ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hx).2.1
  hasFiniteMoment_microEmpiricalMeasure p (hN.pos ht.1) (hx.measurable_slice t) fun s hs ↦
    hM (s, t) ((mem_consensusDomain_iff).2 ⟨ht.1, ht.2, hs.1.le, hs.2.le⟩)

/-- Lift of `microEmpiricalMeasure N x t` into `TauCeti.WassersteinSpace 1`. -/
def microEmpiricalWasserstein (N : ℝ → ℝ) (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hNt : 0 < N t) (hxm : Measurable (x t)) {M : ℝ}
    (hx_bd : ∀ s ∈ Ioo (0 : ℝ) (N t), ‖x t s‖ ≤ M) :
    TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)) := TauCeti.WassersteinSpace.mk
  (⟨microEmpiricalMeasure N x t, isProbabilityMeasure_microEmpiricalMeasure hNt hxm⟩ : ProbEuc d)
  (hasFiniteMoment_microEmpiricalMeasure 1 hNt hxm hx_bd)

/-- Definitional unfolding of `Papers.arxiv_2505_19791.microEmpiricalWasserstein`. -/
theorem microEmpiricalWasserstein_def (N : ℝ → ℝ) (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (hNt : 0 < N t) (hxm : Measurable (x t)) {M : ℝ}
    (hx_bd : ∀ s ∈ Ioo (0 : ℝ) (N t), ‖x t s‖ ≤ M) :
    microEmpiricalWasserstein N x t hNt hxm hx_bd = TauCeti.WassersteinSpace.mk
      (⟨microEmpiricalMeasure N x t, isProbabilityMeasure_microEmpiricalMeasure hNt hxm⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
      (hasFiniteMoment_microEmpiricalMeasure 1 hNt hxm hx_bd) := by rfl

@[simp]
theorem microEmpiricalWasserstein_coe (N : ℝ → ℝ) (x : ℝ → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (hNt : 0 < N t) (hxm : Measurable (x t)) {M : ℝ}
    (hx_bd : ∀ s ∈ Ioo (0 : ℝ) (N t), ‖x t s‖ ≤ M) :
    ((microEmpiricalWasserstein N x t hNt hxm hx_bd :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) = microEmpiricalMeasure N x t :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)

/-- Time-indexed curve `t ↦ microEmpiricalMeasure N x (min (max t 0) T)` in `W₁`. -/
def microEmpiricalCurve (hN : HasPopulationGrowth b N) (hT : 0 ≤ T)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) (t : ℝ) :
    TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d)) := let τ : ℝ := min (max t 0) T
  have hτ : τ ∈ Icc 0 T := ⟨le_min (le_max_right t 0) hT, min_le_right _ _⟩
  microEmpiricalWasserstein N x τ (hN.pos hτ.1) (hx.measurable_slice τ) fun s hs ↦
    Classical.choose_spec ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hx).2.1 (s, τ)
      ((mem_consensusDomain_iff).2 ⟨hτ.1, hτ.2, hs.1.le, hs.2.le⟩)

/-- Definitional unfolding of `Papers.arxiv_2505_19791.microEmpiricalCurve`. -/
theorem microEmpiricalCurve_def (hN : HasPopulationGrowth b N) (hT : 0 ≤ T)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) (t : ℝ) : microEmpiricalCurve hN hT hx t =
      let τ : ℝ := min (max t 0) T
      have hτ : τ ∈ Icc 0 T := ⟨le_min (le_max_right t 0) hT, min_le_right _ _⟩
      microEmpiricalWasserstein N x τ (hN.pos hτ.1) (hx.measurable_slice τ) fun s hs ↦
        Classical.choose_spec ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hx).2.1 (s, τ)
          ((mem_consensusDomain_iff).2 ⟨hτ.1, hτ.2, hs.1.le, hs.2.le⟩) := by rfl

@[simp]
theorem microEmpiricalCurve_coe (hN : HasPopulationGrowth b N) (hT : 0 ≤ T)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) (t : ℝ) :
    ((microEmpiricalCurve hN hT hx t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) = microEmpiricalMeasure N x (min (max t 0) T) := by
  simp [microEmpiricalCurve]

theorem microEmpiricalCurve_coe_of_mem (hN : HasPopulationGrowth b N) (hT : 0 ≤ T)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ((microEmpiricalCurve hN hT hx t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) = microEmpiricalMeasure N x t := by
  simp [max_eq_left ht.1, min_eq_left ht.2]

private lemma norm_sub_le_of_mem_Icc (hN : HasPopulationGrowth b N)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {CK : ℝ}
    (hCK : ∀ {τ s : ℝ}, τ ∈ Icc 0 T → s ∈ Icc 0 (N τ) → ‖consensusKernelField ψ N x τ s‖ ≤ CK)
    {t₁ t₂ s : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) (hs0 : 0 ≤ s)
    (hs1 : s < N t₁) : ‖x t₂ s - x t₁ s‖ ≤ CK * (t₂ - t₁) := by
  have hx' := (isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hx
  have ht0 := populationGrowthInv_le_of_lt N ht₁ hs1
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht₁₂), mul_comm] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u ↦ x u s) (s := Icc t₁ t₂)
      (fun τ hτ ↦ by
        rcases le_or_gt s (N 0) with hsN0 | hsN0
        · exact (hx'.2.2.2.2.1 (s, τ) ((mem_consensusDomain₁_iff).2 ⟨hs0, hsN0, ht₁.trans hτ.1,
            hτ.2.trans ht₂⟩)).mono fun _ hu ↦ ⟨ht₁.trans hu.1, hu.2.trans ht₂⟩
        · exact (hx'.2.2.2.2.2 (s, τ) ((mem_consensusDomain₂_iff).2 ⟨hsN0, hs1.le.trans
            (hN.monotoneOn ht₁ (ht₁.trans (ht₁₂.trans ht₂)) (ht₁₂.trans ht₂)), ht0.trans hτ.1,
            hτ.2.trans ht₂⟩)).mono fun _ hu ↦ ⟨ht0.trans hu.1, hu.2.trans ht₂⟩)
      (fun τ hτ ↦ hCK ⟨ht₁.trans hτ.1, hτ.2.trans ht₂⟩ ⟨hs0, hs1.le.trans (hN.monotoneOn ht₁
        (ht₁.trans hτ.1) hτ.1)⟩) (convex_Icc t₁ t₂) (left_mem_Icc.2 ht₁₂) (right_mem_Icc.2 ht₁₂)

private lemma dist_microEmpiricalCurve_le_of_le (hN : HasPopulationGrowth b N) {T : ℝ}
    (hT : 0 ≤ T) (hx : IsClassicalConsensusSolution ψ N x₀ X T x) {M₀ CK : ℝ}
    (hM₀ : ∀ {t s : ℝ}, t ∈ Icc 0 T → s ∈ Icc 0 (N t) → ‖x t s‖ ≤ M₀)
    (hCK : ∀ {τ s : ℝ}, τ ∈ Icc 0 T → s ∈ Icc 0 (N τ) → ‖consensusKernelField ψ N x τ s‖ ≤ CK)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (ht₁₂ : t₁ ≤ t₂) :
    dist (microEmpiricalCurve hN hT hx t₁) (microEmpiricalCurve hN hT hx t₂) ≤
      CK * (t₂ - t₁) + (2 * M₀ / N 0) * (N t₂ - N t₁) := by
  let γ := microEmpiricalCurve hN hT hx
  have hM₀0 := (norm_nonneg (x 0 0)).trans (hM₀ (left_mem_Icc.2 hT) ⟨le_rfl, hN.zero_pos.le⟩)
  have hCK0 := (norm_nonneg _).trans (hCK (left_mem_Icc.2 hT) ⟨le_rfl, hN.zero_pos.le⟩)
  have hNt₁ := hN.pos ht₁.1; have hNt₂ := hN.pos ht₂.1; have hN12 := hN.monotoneOn ht₁.1 ht₂.1 ht₁₂
  rw [TauCeti.WassersteinSpace.dist_def, ← TauCeti.WassersteinSpace.edist_def]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg hCK0 (sub_nonneg.2 ht₁₂))
    (mul_nonneg (div_nonneg (by positivity) hN.zero_pos.le) (sub_nonneg.2 hN12))) ?_
  rw [TauCeti.WassersteinSpace.edist_def, TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero
    (γ t₁).hasFiniteMoment (γ t₂).hasFiniteMoment (0 : Euc d)]
  refine iSup₂_le fun f hf ↦ iSup_le fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
  have hfb {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 (N t)) : |f (x t s)| ≤ M₀ := by
    simpa [hf0, dist_eq_norm] using (hf.dist_le_mul (x t s) 0).trans (by simpa using hM₀ ht hs)
  have hint {t : ℝ} (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun s ↦ f (x t s)) volume 0 (N t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hN.pos ht.1).le).2 <|
      (integrableOn_const (C := M₀) (hs := measure_Ioc_lt_top.ne)).mono'
        (hf.continuous.aestronglyMeasurable.comp_measurable (hx.measurable_slice t))
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          simpa [Real.norm_eq_abs] using hfb ht ⟨hs.1.le, hs.2⟩)
  have hint2₁ := (hint ht₂).mono_set
    (by rw [uIcc_of_le hNt₁.le, uIcc_of_le hNt₂.le]; exact Icc_subset_Icc_right hN12)
  have hI2 := intervalIntegral.integral_add_adjacent_intervals hint2₁ ((hint ht₂).mono_set
    (by rw [uIcc_of_le hN12, uIcc_of_le hNt₂.le]; exact Icc_subset_Icc_left hNt₁.le))
  have hμ {t : ℝ} (ht : t ∈ Icc 0 T) : ∫ y, f y ∂(γ t : ProbEuc d).toMeasure =
      (N t)⁻¹ * ∫ s in (0 : ℝ)..N t, f (x t s) := by
    simpa [γ, microEmpiricalCurve_coe_of_mem hN hT hx ht] using integral_microEmpiricalMeasure
      (hN.pos ht.1).le (hx.measurable_slice t) hf.continuous.stronglyMeasurable
  set I₁ := ∫ s in (0 : ℝ)..N t₁, f (x t₁ s); set I₂₁ := ∫ s in (0 : ℝ)..N t₁, f (x t₂ s)
  set I₂₂ := ∫ s in N t₁..N t₂, f (x t₂ s)
  have hdiv : (M₀ / N t₂) * (N t₂ - N t₁) ≤ (M₀ / N 0) * (N t₂ - N t₁) := mul_le_mul_of_nonneg_right
    (by gcongr; exacts [hN.zero_pos, hN.le_self ht₂.1]) (sub_nonneg.2 hN12)
  have hI_bd {t a b : ℝ} (ht : t ∈ Icc 0 T) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ N t) :
      |∫ s in a..b, f (x t s)| ≤ M₀ * (b - a) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M₀)
        (f := fun s ↦ f (x t s)) fun s hs ↦ hfb ht
          (by rw [uIoc_of_le hab] at hs; exact ⟨ha.trans hs.1.le, hs.2.trans hb⟩)
  have hterm1 : |(N t₂)⁻¹ * (I₁ - I₂₁)| ≤ CK * (t₂ - t₁) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hNt₂.le)]
    refine (mul_le_mul_of_nonneg_right (inv_anti₀ hNt₁ hN12) (abs_nonneg _)).trans ?_
    rw [← abs_of_nonneg (inv_nonneg.2 hNt₁.le), ← abs_mul,
      ← intervalIntegral.integral_sub (hint ht₁) hint2₁]
    exact abs_inv_mul_intervalIntegral_le hNt₁ ((ae_restrict_mem measurableSet_Ioo).mono
      fun s hs ↦ (by simpa [Real.dist_eq, dist_eq_norm, norm_sub_rev] using
        hf.dist_le_mul (x t₁ s) (x t₂ s) : ‖f (x t₁ s) - f (x t₂ s)‖ ≤ ‖x t₂ s - x t₁ s‖).trans
        (norm_sub_le_of_mem_Icc hN hx hCK ht₁.1 ht₁₂ ht₂.2 hs.1.le hs.2))
  have hterm2 : |((N t₁)⁻¹ - (N t₂)⁻¹) * I₁| ≤ (M₀ / N 0) * (N t₂ - N t₁) := by
    have hinv := sub_nonneg.2 (inv_anti₀ hNt₁ hN12); rw [abs_mul, abs_of_nonneg hinv]
    exact ((mul_le_mul_of_nonneg_left (hI_bd ht₁ le_rfl hNt₁.le le_rfl) hinv).trans_eq
      (by field_simp [hNt₁.ne', hNt₂.ne']; ring)).trans hdiv
  have hterm3 : |(N t₂)⁻¹ * I₂₂| ≤ (M₀ / N 0) * (N t₂ - N t₁) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hNt₂.le)]
    exact ((mul_le_mul_of_nonneg_left (hI_bd ht₂ hNt₁.le hN12 le_rfl)
      (inv_nonneg.2 hNt₂.le)).trans_eq (by ring)).trans hdiv
  rw [hμ ht₁, hμ ht₂, ← hI2, show (N t₁)⁻¹ * I₁ - (N t₂)⁻¹ * (I₂₁ + I₂₂) =
    (N t₂)⁻¹ * (I₁ - I₂₁) + ((N t₁)⁻¹ - (N t₂)⁻¹) * I₁ - (N t₂)⁻¹ * I₂₂ by ring]
  exact ((le_abs_self _).trans <| (abs_sub _ _).trans <| add_le_add ((abs_add_le _ _).trans
    (add_le_add hterm1 hterm2)) hterm3).trans_eq (by ring)

/-- Quantitative `W₁` continuity bound along `microEmpiricalCurve` on `[0, T]`. -/
theorem dist_microEmpiricalCurve_le (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {T : ℝ} (hT : 0 ≤ T)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
      dist (microEmpiricalCurve hN hT hx t₁) (microEmpiricalCurve hN hT hx t₂) ≤
        C₁ * |t₁ - t₂| + C₂ * |N t₁ - N t₂| := by
  obtain ⟨M, hM⟩ := ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hx).2.1
  obtain ⟨CK, hCK0, hCK⟩ := hx.norm_consensusKernelField_le hN hψ
  refine ⟨CK, 2 * max M 0 / N 0, hCK0, div_nonneg (by positivity) hN.zero_pos.le,
    fun {t₁ t₂} h1 h2 ↦ ?_⟩
  wlog h12 : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [dist_comm, abs_sub_comm t₁ t₂, abs_sub_comm (N t₁) (N t₂)]
    exact this h2 h1 (le_of_not_ge h12)
  simpa [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.2 h12), abs_sub_comm (N t₁) (N t₂),
    abs_of_nonneg (sub_nonneg.2 (hN.monotoneOn h1.1 h2.1 h12))] using
    dist_microEmpiricalCurve_le_of_le hN hT hx (fun {t s} ht hs ↦ (hM (_, _)
      ((mem_consensusDomain_iff).2 ⟨ht.1, ht.2, hs.1, hs.2⟩)).trans (le_max_left _ _))
      hCK h1 h2 h12

/-- Continuity of the empirical measure curve in `TauCeti.WassersteinSpace 1` on `[0, T]`. -/
theorem continuousOn_microEmpiricalWasserstein (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {T : ℝ} (hT : 0 ≤ T)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) :
    ContinuousOn (microEmpiricalCurve hN hT hx) (Icc 0 T) := by
  obtain ⟨C₁, C₂, _, _, hdist⟩ := dist_microEmpiricalCurve_le hN hψ hT hx
  refine fun t₀ ht₀ ↦ tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero'
    (Eventually.of_forall fun _ ↦ dist_nonneg) (eventually_nhdsWithin_of_forall fun _ ht ↦
      hdist ht ht₀) ?_
  simpa [sub_self] using ((tendsto_const_nhds (x := C₁)).mul
    (continuous_sub_right t₀).abs.continuousWithinAt).add ((tendsto_const_nhds (x := C₂)).mul
    ((hN.continuousOn.mono Icc_subset_Ici_self t₀ ht₀).sub (tendsto_const_nhds (x := N t₀))).abs)

/-- Global continuity of the clamped empirical measure curve `microEmpiricalCurve` on `ℝ`. -/
theorem continuous_microEmpiricalCurve (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {T : ℝ} (hT : 0 ≤ T)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) :
    Continuous (microEmpiricalCurve hN hT hx) := (show microEmpiricalCurve hN hT hx =
    fun t ↦ microEmpiricalCurve hN hT hx (min (max t 0) T) from funext fun t ↦
      TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
        simp [max_eq_left (le_min (le_max_right t 0) hT)]) ▸
  (continuousOn_microEmpiricalWasserstein hN hψ hT hx).comp_continuous
    ((continuous_id.max continuous_const).min continuous_const)
    fun t ↦ ⟨le_min (le_max_right t 0) hT, min_le_right _ _⟩

end EmpiricalMeasure

section KineticVelocityRegularity

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ ψM R R' : ℝ}

private lemma norm_kernelVec_sub_kernelVec_le (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) (u v : Euc d) :
    ‖ψ ‖u‖ • u - ψ ‖v‖ • v‖ ≤ (ψM + Lψ * ‖v‖) * ‖u - v‖ := by
  rw [show ψ ‖u‖ • u - ψ ‖v‖ • v = ψ ‖u‖ • (u - v) + (ψ ‖u‖ - ψ ‖v‖) • v by module]
  have := (hψ.lip ‖u‖ (norm_nonneg _) ‖v‖ (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) hψ.lipConst_nonneg)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg _ (norm_nonneg _)), norm_smul, Real.norm_eq_abs]
  nlinarith [norm_nonneg v, norm_nonneg (u - v), hψ_bd ‖u‖ (norm_nonneg u)]

private lemma integral_sub_integral_le_mul_dist {K : ℝ≥0} {g : Euc d → ℝ}
    (hg : LipschitzWith K g) (μ ν : TauCeti.WassersteinSpace 1 (Euc d)) :
    ∫ y, g y ∂(μ : ProbEuc d).toMeasure - ∫ y, g y ∂(ν : ProbEuc d).toMeasure ≤
      (K : ℝ) * dist μ ν := by
  let μm := (μ : ProbEuc d).toMeasure; let νm := (ν : ProbEuc d).toMeasure
  rcases eq_or_lt_of_le K.coe_nonneg with hK0 | hKpos
  · simp [fun y ↦ dist_le_zero.1 (by simpa [← hK0] using hg.dist_le_mul y 0), ← hK0]
  · let g₁ (y : Euc d) := (K : ℝ)⁻¹ * g y
    have hg₁ : LipschitzWith 1 g₁ := lipschitzWith_iff_dist_le_mul.2 fun y₁ y₂ ↦ by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.2 hKpos.le), NNReal.coe_one,
        one_mul]
      exact (mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hg.dist_le_mul y₁ y₂)
        (inv_nonneg.2 hKpos.le)).trans_eq (by field_simp [hKpos.ne'])
    have h1 : (K : ℝ)⁻¹ * (∫ y, g y ∂μm - ∫ y, g y ∂νm) ≤
        (TauCeti.wassersteinEDist 1 μm νm).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (TauCeti.WassersteinSpace.wassersteinEDist_ne_top
        measurable_edist μ ν)).1 <| (show (K : ℝ)⁻¹ * (∫ y, g y ∂μm - ∫ y, g y ∂νm) =
          ∫ y, g₁ y ∂μm - ∫ y, g₁ y ∂νm by simp [g₁, integral_const_mul, mul_sub]) ▸
        TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg₁
          (μ.hasFiniteMoment.integrable_of_lipschitzWith hg₁)
          (ν.hasFiniteMoment.integrable_of_lipschitzWith hg₁)
    rw [TauCeti.WassersteinSpace.dist_def]
    simpa [mul_inv_cancel_left₀ hKpos.ne'] using mul_le_mul_of_nonneg_left h1 hKpos.le

private lemma integral_norm_le_add_dist (μ ν : TauCeti.WassersteinSpace 1 (Euc d)) :
    ∫ y, ‖y‖ ∂(μ : ProbEuc d).toMeasure ≤ ∫ y, ‖y‖ ∂(ν : ProbEuc d).toMeasure + dist μ ν := by
  have h := integral_sub_integral_le_mul_dist (K := 1) (g := fun y ↦ ‖y‖)
    (lipschitzWith_iff_dist_le_mul.2 fun y₁ y₂ ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le y₁ y₂) μ ν
  rw [NNReal.coe_one, one_mul] at h; linarith

/-- Linear growth bound on `‖kineticVelocity ψ μ x‖` in terms of the first moment of `μ`. -/
theorem norm_kineticVelocity_le (hψ_nn : ∀ r ≥ (0 : ℝ), 0 ≤ ψ r)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖kineticVelocity ψ μ x‖ ≤ ψM * (∫ y, ‖y‖ ∂μ + ‖x‖) := by
  have hψM0 : 0 ≤ ψM := (hψ_nn 0 le_rfl).trans (hψ_bd 0 le_rfl)
  have hid : Integrable (fun y : Euc d ↦ y) μ := hμ.memLp_id.integrable le_rfl
  rw [kineticVelocity_def]; by_cases hInt : Integrable (fun y ↦ ψ ‖y - x‖ • (y - x)) μ
  · refine (norm_integral_le_integral_norm _).trans <| (integral_mono hInt.norm
      ((hid.norm.add (integrable_const ‖x‖)).const_mul ψM) fun y ↦ ?_).trans_eq
      (by rw [integral_const_mul, Pi.add_def, integral_add hid.norm (integrable_const _)]; simp)
    rw [norm_smul, Real.norm_of_nonneg (hψ_nn _ (norm_nonneg _))]
    exact mul_le_mul (hψ_bd _ (norm_nonneg _)) (norm_sub_le y x) (norm_nonneg _) hψM0
  · rw [integral_undef hInt, norm_zero]
    exact mul_nonneg hψM0 (add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _))

private lemma integrable_kernelVec_of_hasFiniteMoment (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) {μ : Measure (Euc d)} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (x : Euc d) :
    Integrable (fun y ↦ ψ ‖y - x‖ • (y - x)) μ :=
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  (((hμ.memLp_id.integrable le_rfl).norm.add (integrable_const ‖x‖)).const_mul ψM).mono'
    (continuous_kernelVec hψ.continuousOn x).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg _ (norm_nonneg _))]
      exact mul_le_mul (hψ_bd _ (norm_nonneg _)) (norm_sub_le y x) (norm_nonneg _) hψM0)

/-- Spatial Lipschitz bound on `kineticVelocity ψ μ` for measures with finite first moment. -/
theorem norm_kineticVelocity_sub_le (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ‖kineticVelocity ψ μ x - kineticVelocity ψ μ x'‖ ≤
      (ψM + Lψ * (∫ y, ‖y‖ ∂μ + ‖x'‖)) * ‖x - x'‖ := by
  have hid : Integrable (fun y : Euc d ↦ y) μ := hμ.memLp_id.integrable le_rfl
  have hi := integrable_kernelVec_of_hasFiniteMoment hψ hψ_bd hμ
  rw [kineticVelocity_def, kineticVelocity_def, ← integral_sub (hi x) (hi x')]
  refine (norm_integral_le_integral_norm _).trans <| (integral_mono ((hi x).sub (hi x')).norm
    (((integrable_const (ψM + Lψ * ‖x'‖)).add (hid.norm.const_mul Lψ)).mul_const ‖x - x'‖)
    fun y ↦ ?_).trans_eq (by
      rw [integral_mul_const, Pi.add_def, integral_add (integrable_const _) (hid.norm.const_mul Lψ),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]; ring)
  have h1 := norm_kernelVec_sub_kernelVec_le hψ hψ_bd (y - x) (y - x')
  rw [show (y - x) - (y - x') = x' - x by abel, norm_sub_rev x' x] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp; nlinarith [norm_sub_le y x',
    hψ.lipConst_nonneg]) (norm_nonneg _))

/-- Explicit spatial Lipschitz bound on `kineticVelocity ψ μ` when `μ` is supported in
`closedBall 0 R` and `x, x' ∈ closedBall 0 R'`. -/
theorem norm_kineticVelocity_sub_le_of_support (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ]
    (hμ_supp : μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    {x x' : EuclideanSpace ℝ (Fin d)} (_hx : x ∈ Metric.closedBall 0 R')
    (hx' : x' ∈ Metric.closedBall 0 R') :
    ‖kineticVelocity ψ μ x - kineticVelocity ψ μ x'‖ ≤ (ψM + Lψ * (R + R')) * ‖x - x'‖ := by
  have hμ_fin := TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (p := 1) (0 : Euc d)
    Metric.isBounded_closedBall (ae_iff.2 hμ_supp)
  have hint_norm : ∫ y, ‖y‖ ∂μ ≤ R := by
    simpa using integral_mono_ae (hμ_fin.memLp_id.integrable le_rfl).norm (integrable_const R)
      ((ae_iff.2 hμ_supp).mono fun y hy ↦ by simpa [dist_zero_right] using hy)
  exact (norm_kineticVelocity_sub_le hψ hψ_bd hμ_fin x x').trans
    (by gcongr; exacts [hψ.lipConst_nonneg, by simpa [dist_zero_right] using hx'])

/-- Explicit `1`-Wasserstein Lipschitz bound on `μ ↦ kineticVelocity ψ μ x` when both measures are
supported in `closedBall 0 R` and `x ∈ closedBall 0 R'`. -/
theorem norm_kineticVelocity_sub_measure_le (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    {μ ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}
    (hμ_supp : ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    (hν_supp : ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 R') :
    ‖kineticVelocity ψ ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) x -
      kineticVelocity ψ ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) x‖ ≤ (ψM + Lψ * (R + R')) * dist μ ν := by
  let μm := (μ : ProbEuc d).toMeasure; let νm := (ν : ProbEuc d).toMeasure
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  have hx_norm : ‖x‖ ≤ R' := by simpa [dist_zero_right] using hx
  have hR0 : 0 ≤ R := by_contra fun h ↦ by
    simp [Metric.closedBall_eq_empty.2 (not_le.1 h)] at hμ_supp
  set C := ψM + Lψ * (R + R'); set v := kineticVelocity ψ μm x - kineticVelocity ψ νm x
  have hC0 : 0 ≤ C := add_nonneg hψM0 (mul_nonneg hψ.lipConst_nonneg
    (add_nonneg hR0 ((norm_nonneg _).trans hx_norm)))
  by_cases hv : v = 0
  · rw [hv, norm_zero]; exact mul_nonneg hC0 dist_nonneg
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv; let u := (‖v‖)⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have huv : @inner ℝ _ _ u v = ‖v‖ := by simp [u, inner_smul_left, sq, hv_pos.ne']
    let F (y : Euc d) := ψ ‖y - x‖ • (y - x)
    have hg_lip : LipschitzOnWith ⟨C, hC0⟩ (fun y ↦ @inner ℝ _ _ u (F y))
        (Metric.closedBall 0 R) := lipschitzOnWith_iff_dist_le_mul.2 fun y₁ _ y₂ hy₂ ↦ by
      have hy₂x : ‖y₂ - x‖ ≤ R + R' :=
        (norm_sub_le y₂ x).trans (add_le_add (by simpa [dist_zero_right] using hy₂) hx_norm)
      have hF := (norm_kernelVec_sub_kernelVec_le hψ hψ_bd (y₁ - x) (y₂ - x)).trans
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy₂x
          hψ.lipConst_nonneg)) (norm_nonneg _))
      rw [show (y₁ - x) - (y₂ - x) = y₁ - y₂ by abel] at hF
      rw [Real.dist_eq, dist_eq_norm, ← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hu_norm, one_mul]; exact hF)
    obtain ⟨G, hG_lip, hGg⟩ := hg_lip.extend_real
    have hL (m : Measure (Euc d)) (hm : Integrable F m) :
        @inner ℝ _ _ u (∫ y, F y ∂m) = ∫ y, @inner ℝ _ _ u (F y) ∂m := by
      simpa [innerSL_apply_apply] using ((innerSL ℝ u).integral_comp_comm hm).symm
    rw [← huv, show v = (∫ y, F y ∂μm) - ∫ y, F y ∂νm by simp [v, kineticVelocity_def, F],
      inner_sub_right, hL μm (integrable_kernelVec_of_hasFiniteMoment hψ hψ_bd μ.hasFiniteMoment x),
      hL νm (integrable_kernelVec_of_hasFiniteMoment hψ hψ_bd ν.hasFiniteMoment x),
      integral_congr_ae ((ae_iff.2 hμ_supp).mono fun _ hy ↦ hGg hy),
      integral_congr_ae ((ae_iff.2 hν_supp).mono fun _ hy ↦ hGg hy)]
    exact integral_sub_integral_le_mul_dist hG_lip μ ν

/-- Joint continuity of `(t, x) ↦ kineticVelocity ψ (f t) x` on `s ×ˢ univ` for any `W₁`-continuous
curve `f` (without requiring uniform compact support). -/
theorem continuousOn_kineticVelocity_uncurry (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))} {s : Set ℝ}
    (hf : ContinuousOn f s) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      kineticVelocity ψ ((f p.1 : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) p.2) (s ×ˢ univ) := by
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  let μ (t : ℝ) := (f t : ProbEuc d).toMeasure
  intro ⟨t₀, x₀⟩ htx₀; have hft₀ : Tendsto f (𝓝[s] t₀) (𝓝 (f t₀)) := hf t₀ htx₀.1
  have hslice_cont : Tendsto (fun t ↦ kineticVelocity ψ (μ t) x₀) (𝓝[s] t₀)
      (𝓝 (kineticVelocity ψ (μ t₀) x₀)) := by
    simp_rw [μ, kineticVelocity_def]
    refine tendsto_integral_of_tendsto_wassersteinSpace (C := ψM) ENNReal.one_ne_top hft₀ x₀
      zero_le_one (by norm_num) (continuous_kernelVec hψ.continuousOn x₀) fun y ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg _ (norm_nonneg _)), Real.rpow_one, dist_eq_norm]
    exact mul_le_mul (hψ_bd _ (norm_nonneg _)) (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg _) hψM0
  let M₁ := ∫ y, ‖y‖ ∂μ t₀ + 1; let C_x := ψM + Lψ * (M₁ + ‖x₀‖)
  have ht_fst : Tendsto Prod.fst (𝓝[s ×ˢ univ] (t₀, x₀)) (𝓝[s] t₀) := by
    rw [nhdsWithin_prod_eq]; exact tendsto_fst
  refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero' (g := fun p ↦ C_x * ‖p.2 - x₀‖ +
      ‖kineticVelocity ψ (μ p.1) x₀ - kineticVelocity ψ (μ t₀) x₀‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (by
      filter_upwards [((tendsto_iff_dist_tendsto_zero.1 hft₀).comp ht_fst).eventually
        (gt_mem_nhds zero_lt_one)] with p hp_dist
      have hm : ∫ y, ‖y‖ ∂μ p.1 ≤ M₁ := (integral_norm_le_add_dist (f p.1) (f t₀)).trans
        (by dsimp only [Function.comp_def, μ, M₁] at hp_dist ⊢; linarith)
      exact (norm_sub_le_norm_sub_add_norm_sub _ (kineticVelocity ψ (μ p.1) x₀) _).trans
        (add_le_add ((norm_kineticVelocity_sub_le hψ hψ_bd (f p.1).hasFiniteMoment p.2 x₀).trans
          (mul_le_mul_of_nonneg_right (by dsimp only [C_x]; gcongr; exact hψ.lipConst_nonneg)
            (norm_nonneg _))) le_rfl)) (by
      simpa using ((tendsto_const_nhds (x := C_x)).mul (continuous_snd.continuousWithinAt.sub
        (tendsto_const_nhds (x := x₀))).norm).add (((hslice_cont.comp ht_fst).sub
        (tendsto_const_nhds (x := kineticVelocity ψ (μ t₀) x₀))).norm))

/-- Global joint continuity of `(t, x) ↦ kineticVelocity ψ (f t) x` on `ℝ × ℝ^d` when `f` is
globally `W₁`-continuous. -/
theorem continuous_kineticVelocity_uncurry (hψ : IsLipschitzCommWeight ψ Lψ)
    (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))} (hf : Continuous f) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      kineticVelocity ψ ((f p.1 : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) p.2) := continuousOn_univ.1 <| univ_prod_univ ▸
  continuousOn_kineticVelocity_uncurry hψ hψ_bd hf.continuousOn

/-- Continuity of the `FiniteMeasure`-valued curve `t ↦ (N t).toNNReal • (f t).toFiniteMeasure`
on `[a, b]` whenever `f` is `W₁`-continuous and `N` is continuous on `[a, b]`. -/
theorem continuousOn_finiteMeasure_of_continuousOn_wasserstein
    {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))} {N : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hN : ContinuousOn N (Icc a b)) :
    ContinuousOn (fun t ↦ (N t).toNNReal •
      (f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))).toFiniteMeasure) (Icc a b) :=
  (continuous_real_toNNReal.comp_continuousOn hN).smul
    ((MeasureTheory.ProbabilityMeasure.toFiniteMeasure_continuous.comp
      TauCeti.WassersteinSpace.continuous_toProbabilityMeasure).comp_continuousOn hf)

end KineticVelocityRegularity

section KineticDerivation

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {x₀ : ℝ → EuclideanSpace ℝ (Fin d)} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}
  {x : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}

private lemma continuous_kineticVelocity_of_compact_support (hψ : IsLipschitzCommWeight ψ Lψ)
    {μ : Measure (Euc d)} [IsProbabilityMeasure μ] {R : ℝ}
    (hsupp : μ (Metric.closedBall (0 : Euc d) R)ᶜ = 0) : Continuous (kineticVelocity ψ μ) :=
  continuous_iff_continuousAt.2 fun x₀ ↦ by
    let B := (ψ 0 + Lψ * (max R 0 + ‖x₀‖ + 1)) * (max R 0 + ‖x₀‖ + 1)
    have hB0 : 0 ≤ ψ 0 + Lψ * (max R 0 + ‖x₀‖ + 1) :=
      add_nonneg (hψ.nonneg 0 le_rfl) (mul_nonneg hψ.lipConst_nonneg (by positivity))
    change Tendsto (fun z ↦ kineticVelocity ψ μ z) (𝓝 x₀) (𝓝 (kineticVelocity ψ μ x₀))
    simp_rw [kineticVelocity_def]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
      (.of_forall fun z ↦ (continuous_kernelVec hψ.continuousOn z).aestronglyMeasurable)
      (eventually_of_mem (Metric.ball_mem_nhds x₀ one_pos) fun z hz ↦ (ae_iff.2 hsupp).mono
        fun y hy ↦ by
          rw [Metric.mem_closedBall, dist_zero_right] at hy
          rw [Metric.mem_ball, dist_eq_norm] at hz
          have hyz : ‖y - z‖ ≤ max R 0 + ‖x₀‖ + 1 := (norm_sub_le y z).trans
            (by linarith [hy.trans (le_max_left R 0), norm_sub_norm_le z x₀])
          have hlip := hψ.lip ‖y - z‖ (norm_nonneg _) 0 le_rfl
          rw [sub_zero, abs_of_nonneg (norm_nonneg _)] at hlip
          rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg _ (norm_nonneg _))]
          exact mul_le_mul (by nlinarith [(le_abs_self _).trans hlip, hψ.lipConst_nonneg]) hyz
            (norm_nonneg _) hB0) (integrable_const B) (.of_forall fun y ↦ by
        simpa [Function.comp_def, sub_zero] using ((continuous_kernelVec hψ.continuousOn
          (0 : Euc d)).comp (continuous_const.sub continuous_id)).continuousAt.tendsto)

/-- **Proposition 6 (`\label{proposition: kinet_derivation}`, `\eqref{eq: Weak_form}`):** weak form
for `ContDiff ℝ 1` test functions with compact support in `[0, T) × ℝ^d`. -/
theorem integral_weak_form_microEmpiricalMeasure (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {T : ℝ} (hT : 0 < T)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Iio T ×ˢ univ) :
    let f := microEmpiricalCurve hN hT.le hx
    (∫ t in Ioo (0 : ℝ) T,
      ∫ y, fderiv ℝ φ (t, y) (1, kineticVelocity ψ
        ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) y) -
        b t (N t) * φ (t, y) ∂((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))) =
      -(∫ t in Ioo (0 : ℝ) T, b t (N t) * φ (t, X t (N t))) -
        ∫ y, φ (0, y) ∂((f 0 : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) := by
  intro f; let m (t : ℝ) := (f t : ProbEuc d).toMeasure
  obtain ⟨M, hM⟩ := ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hx).2.1
  obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hφ_fd := hφ.continuous_fderiv one_ne_zero
  let G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun τ y ↦ φ (τ, y)
  have hG : ContDiff ℝ 1 (Function.uncurry G) := hφ
  obtain ⟨hbdy_int, hfld_int, hA_diff⟩ :=
    integral_movingBoundary_eq_sub_and_int (G := G) hG hN hψ hx (right_mem_Icc.2 hT.le)
  have hbal := integral_movingAvg_eq_sub (G := G) hG hN hψ hx (right_mem_Icc.2 hT.le)
  let I (τ : ℝ) := (N τ)⁻¹ * ∫ s in (0 : ℝ)..N τ, φ (τ, x τ s)
  let D (t : ℝ) := -b t (N t) * I t +
    (N t)⁻¹ * ∫ s in (0 : ℝ)..N t, fderiv ℝ φ (t, x t s) (1, consensusKernelField ψ N x t s)
  have hIT : I T = 0 := by
    simp [I, fun s ↦ image_eq_zero_of_notMem_tsupport (x := (T, x T s)) fun hm ↦ (hφs hm).1.ne rfl]
  have hI_eq {t : ℝ} (ht : t ∈ Icc 0 T) : I t = ∫ y, φ (t, y) ∂m t := by
    rw [show m t = microEmpiricalMeasure N x t from microEmpiricalCurve_coe_of_mem hN hT.le hx ht]
    simpa [I, smul_eq_mul] using (integral_microEmpiricalMeasure (hN.pos ht.1).le
      (hx.measurable_slice t) (hφ.continuous.comp (Continuous.prodMk_right t)).stronglyMeasurable
      ).symm
  have hI_cont : ContinuousOn I (Icc 0 T) := by
    let g_ind : ℝ → ℝ := (Ioc 0 T).indicator fun τ ↦
      (b τ (N τ) * N τ) • G τ (X τ (N τ)) + ∫ s in (0 : ℝ)..N τ,
        fderiv ℝ (Function.uncurry G) (τ, x τ s) (1, consensusKernelField ψ N x τ s)
    have hg_ind : Integrable g_ind volume :=
      (integrable_indicator_iff measurableSet_Ioc).2 (hbdy_int.add hfld_int)
    have hA_cont : ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..N u, G u (x u s)) (Icc 0 T) :=
      ((continuousOn_const (c := ∫ s in (0 : ℝ)..N 0, G 0 (x 0 s))).add
        (intervalIntegral.continuous_primitive
          (fun _ _ ↦ hg_ind.intervalIntegrable) 0).continuousOn).congr fun u hu ↦ by
        have heq : ∫ τ in (0 : ℝ)..u, g_ind τ = ∫ τ in (0 : ℝ)..u,
            ((b τ (N τ) * N τ) • G τ (X τ (N τ)) + ∫ s in (0 : ℝ)..N τ,
              fderiv ℝ (Function.uncurry G) (τ, x τ s)
                (1, consensusKernelField ψ N x τ s)) := by
          rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hu.1]
          exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦
            Set.indicator_of_mem (⟨hτ.1, hτ.2.trans hu.2⟩ : τ ∈ Ioc 0 T) _
        change (∫ s in (0 : ℝ)..N u, G u (x u s)) =
          (∫ s in (0 : ℝ)..N 0, G 0 (x 0 s)) + ∫ τ in (0 : ℝ)..u, g_ind τ
        rw [heq, ← hA_diff u hu]; ring
    exact ((hN.continuousOn.mono Icc_subset_Ici_self).inv₀ fun u hu ↦
      (hN.pos hu.1).ne').mul hA_cont
  have hinv_c : ContinuousOn (fun τ ↦ (N τ)⁻¹) (Icc 0 T) :=
    (hN.continuousOn.mono Icc_subset_Ici_self).inv₀ fun τ hτ ↦ (hN.pos hτ.1).ne'
  obtain ⟨M_inv, hM_inv⟩ := isCompact_Icc.exists_bound_of_continuousOn hinv_c
  have hinv_am : AEStronglyMeasurable (fun τ ↦ (N τ)⁻¹) (volume.restrict (Ioc 0 T)) :=
    (hinv_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbdy_int' : IntervalIntegrable (fun τ ↦ b τ (N τ) * φ (τ, X τ (N τ))) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    refine (hbdy_int.bdd_mul hinv_am (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
      hM_inv τ (Ioc_subset_Icc_self hτ))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    dsimp only [G]; rw [smul_eq_mul]; field_simp [(hN.pos hτ.1.le).ne']
  have hfld_int' : IntervalIntegrable (fun τ ↦ (N τ)⁻¹ * ∫ s in (0 : ℝ)..N τ,
      fderiv ℝ φ (τ, x τ s) (1, consensusKernelField ψ N x τ s)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact hfld_int.bdd_mul hinv_am (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦
      hM_inv τ (Ioc_subset_Icc_self hτ))
  have hbI_int : IntervalIntegrable (fun τ ↦ -b τ (N τ) * I τ) volume 0 T := by
    have hc : ContinuousOn (fun τ ↦ -b τ (N τ) * I τ) (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]; exact (hN.continuousOn_rate.mono Icc_subset_Ici_self).neg.mul hI_cont
    exact hc.intervalIntegrable
  have hD_int : IntervalIntegrable D volume 0 T := hbI_int.add hfld_int'
  let F (t : ℝ) (y : Euc d) := fderiv ℝ φ (t, y) (1, kineticVelocity ψ (m t) y)
  have hD_eq : ∀ t ∈ Icc 0 T, D t = ∫ y, F t y - b t (N t) * φ (t, y) ∂m t := fun t ht ↦ by
    have hNt := (hN.pos ht.1).le; have hxm := hx.measurable_slice t
    have hm_eq : m t = microEmpiricalMeasure N x t := microEmpiricalCurve_coe_of_mem hN hT.le hx ht
    have hsupp : m t (Metric.closedBall 0 (max M 0))ᶜ = 0 := hm_eq ▸
      microEmpiricalMeasure_compl_closedBall_eq_zero hxm fun s hs ↦ (hM (_, _)
        ((mem_consensusDomain_iff).2 ⟨ht.1, ht.2, hs.1.le, hs.2.le⟩)).trans (le_max_left _ _)
    have hFc : Continuous (fun y ↦ fderiv ℝ φ (t, y) (1, kineticVelocity ψ (m t) y)) :=
      (hφ_fd.comp (Continuous.prodMk_right t)).clm_apply
        (continuous_const.prodMk (continuous_kineticVelocity_of_compact_support hψ hsupp))
    have h2_eq : (N t)⁻¹ * ∫ s in (0 : ℝ)..N t, fderiv ℝ φ (t, x t s)
        (1, consensusKernelField ψ N x t s) = ∫ y, F t y ∂m t := by
      rw [intervalIntegral.integral_congr fun s _ ↦ by
          rw [← kineticVelocity_microEmpiricalMeasure_apply hψ.continuousOn hNt hxm], ← smul_eq_mul]
      dsimp only [F]; rw [hm_eq]
      exact (integral_microEmpiricalMeasure hNt hxm (hm_eq ▸ hFc).stronglyMeasurable).symm
    obtain ⟨CF, hCF⟩ :=
      (isCompact_closedBall (0 : Euc d) (max M 0)).exists_bound_of_continuousOn hFc.continuousOn
    have hint1 : Integrable (F t) (m t) :=
      (integrable_const CF).mono' hFc.aestronglyMeasurable ((ae_iff.2 hsupp).mono hCF)
    have hint2 : Integrable (fun y ↦ b t (N t) * φ (t, y)) (m t) := ((integrable_const Mφ).mono'
      (hφ.continuous.comp (Continuous.prodMk_right t)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ hMφ _)).const_mul _
    dsimp only [D]; rw [hI_eq ht, h2_eq, integral_sub hint1 hint2, integral_const_mul]; ring
  have hbal' : I T = I 0 + ∫ τ in (0 : ℝ)..T, (D τ + b τ (N τ) * φ (τ, X τ (N τ))) := by
    refine hbal.trans ?_; congr 1
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      rw [show Function.uncurry G = φ from rfl]
      dsimp only [I, D, G]; simp [smul_eq_mul]; ring
  rw [intervalIntegral.integral_add hD_int hbdy_int', hIT, hI_eq (left_mem_Icc.2 hT.le),
    intervalIntegral.integral_congr fun τ hτ ↦ hD_eq τ (uIcc_of_le hT.le ▸ hτ)] at hbal'
  simp_rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hbal'
  linarith

/-- **Proposition 6:** empirical measure curve of a
classical solution on `[0, T]` (`T > 0`) is an `IsKineticConsensusWeakSolution`. -/
theorem isKineticConsensusWeakSolution_microEmpiricalMeasure (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) {T : ℝ} (hT : 0 < T)
    (hx : IsClassicalConsensusSolution ψ N x₀ X T x) :
    IsKineticConsensusWeakSolution ψ b N X (microEmpiricalCurve hN hT.le hx 0) T
      (microEmpiricalCurve hN hT.le hx) := by
  rw [isKineticConsensusWeakSolution_iff]
  exact ⟨hT, (continuousOn_microEmpiricalWasserstein hN hψ hT.le hx).mono Ico_subset_Icc_self, rfl,
    fun _ hφ hφc hφs ↦ integral_weak_form_microEmpiricalMeasure hN hψ hT hx
      (hφ.of_le (by simp)) hφc hφs⟩

end KineticDerivation

section ContinuityEquationBridge

variable {d : ℕ} {ψ : ℝ → ℝ} {Lψ ψM : ℝ} {b : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
  {X : ℝ → ℝ → EuclideanSpace ℝ (Fin d)}
  {f₀ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))} {T T' : ℝ}
  {f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin d))}

private lemma contDiff_populationExt (hN : HasPopulationGrowth b N) :
    ContDiff ℝ 1 (fun t : ℝ ↦ if 0 ≤ t then N t else N 0 + (b 0 (N 0) * N 0) * t) := by
  let c := b 0 (N 0) * N 0; let N_ext (t : ℝ) := if 0 ≤ t then N t else N 0 + c * t
  let N_ext' (t : ℝ) := if 0 ≤ t then b t (N t) * N t else c
  have hd0 (t : ℝ) : HasDerivAt (fun u : ℝ ↦ N 0 + c * u) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add (N 0)
  have hderiv (t : ℝ) : HasDerivAt N_ext (N_ext' t) t := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simpa [N_ext', not_le_of_gt ht] using (hd0 t).congr_of_eventuallyEq <|
        eventually_of_mem (Iio_mem_nhds ht) fun u hu ↦ ite_eq_right (not_le_of_gt hu)
    · simpa [N_ext', Iic_union_Ici, hasDerivWithinAt_univ] using
        (((hd0 0).hasDerivWithinAt (s := Iic 0)).congr (fun _ (hu : _ ≤ 0) ↦ by
          rcases eq_or_lt_of_le hu with rfl | h0 <;> simp [not_le_of_gt, *]) (by simp)).union
          ((hN.hasDerivWithinAt 0 le_rfl).congr (fun _ hu ↦ ite_eq_left hu) (ite_eq_left le_rfl))
    · simpa [N_ext', ht.le] using (hN.hasDerivAt ht).congr_of_eventuallyEq <|
        eventually_of_mem (Ioi_mem_nhds ht) fun u hu ↦ ite_eq_left hu.le
  refine contDiff_one_iff_deriv.2 ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
  rw [show deriv N_ext = N_ext' from funext fun t ↦ (hderiv t).deriv]
  exact (Iic_union_Ici (a := (0 : ℝ)) ▸ continuousOn_univ (f := N_ext')).1 <|
    ContinuousOn.union_of_isClosed ((continuousOn_const (s := Iic (0 : ℝ)) (c := c)).congr
        fun u hu ↦ by rcases eq_or_lt_of_le hu with rfl | h0 <;> simp [N_ext', c, not_le_of_gt, *])
      ((hN.continuousOn_rate.mul hN.continuousOn).congr fun _ ht ↦ ite_eq_left ht)
      isClosed_Iic isClosed_Ici

private lemma exists_smooth_population_approx (hN : HasPopulationGrowth b N) (hT'0 : 0 < T') :
    ∃ (Nk : ℕ → ℝ → ℝ) (CM CM' : ℝ), 0 ≤ CM ∧ 0 ≤ CM' ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (Nk k)) ∧ (∀ k t, |Nk k t| ≤ CM) ∧
      (∀ k t, |deriv (Nk k) t| ≤ CM') ∧
      (∀ {t}, t ∈ Ioo 0 T' → Tendsto (fun k ↦ Nk k t) atTop (𝓝 (N t))) ∧
      (∀ {t}, t ∈ Ioo 0 T' → Tendsto (fun k ↦ deriv (Nk k) t) atTop (𝓝 (b t (N t) * N t))) := by
  let η : ContDiffBump (T' / 2) := ⟨T' / 2 + 1, T' / 2 + 2, by positivity, by linarith⟩
  let M_ext (t : ℝ) := η t * (if 0 ≤ t then N t else N 0 + (b 0 (N 0) * N 0) * t)
  have hM_cd : ContDiff ℝ 1 M_ext := (η.contDiff (n := 1)).mul (contDiff_populationExt hN)
  have hM_cpt : HasCompactSupport M_ext := η.hasCompactSupport.mul_right
  obtain ⟨CM, hCM⟩ := hM_cd.continuous.bounded_above_of_compact_support hM_cpt
  obtain ⟨CM', hCM'⟩ :=
    (hM_cd.continuous_deriv le_rfl).bounded_above_of_compact_support hM_cpt.deriv
  let β (k : ℕ) : ContDiffBump (0 : ℝ) := ContDiffBump.shrinking one_pos k
  let clm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let Nk (k : ℕ) := (β k).normed volume ⋆[clm, volume] M_ext
  have hNk_deriv (k : ℕ) (t : ℝ) :
      deriv (Nk k) t = ((β k).normed volume ⋆[clm, volume] deriv M_ext) t := by
    rw [← fderiv_apply_one_eq_deriv]; simpa [fderiv_apply_one_eq_deriv] using
      hM_cpt.fderiv_convolution_right_apply clm (β k).continuous_normed.locallyIntegrable hM_cd t 1
  have hM_Ioo {t : ℝ} (ht : t ∈ Ioo 0 T') : M_ext t = N t ∧ deriv M_ext t = b t (N t) * N t :=
    have heq : M_ext =ᶠ[𝓝 t] N := eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun u hu ↦ by
      have hη1 : η u = 1 := η.one_of_mem_closedBall <| Metric.mem_closedBall.2 <| by
        rw [Real.dist_eq, abs_le]; dsimp only [η]; constructor <;> linarith [hu.1, hu.2]
      simp [M_ext, hη1, hu.1.le]
    ⟨heq.eq_of_nhds, heq.deriv_eq.trans (hN.hasDerivAt ht.1).deriv⟩
  have hbd {g : ℝ → ℝ} {C : ℝ} (hg : ∀ p, ‖g p‖ ≤ C) (k : ℕ) (t : ℝ) :
      |((β k).normed volume ⋆[clm, volume] g) t| ≤ C := by
    simpa [Real.norm_eq_abs] using norm_convolution_lsmul_le_of_forall_norm_le
      (β k).support_normed_eq.subset (β k).nonneg_normed (β k).integral_normed fun p _ ↦ hg p
  have hconv {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
      Tendsto (fun k ↦ ((β k).normed volume ⋆[clm, volume] g) t) atTop (𝓝 (g t)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous
      (ContDiffBump.tendsto_rOut_shrinking one_pos) hg t
  refine ⟨Nk, CM, CM', (norm_nonneg _).trans (hCM 0), (norm_nonneg _).trans (hCM' 0),
    fun k ↦ (β k).hasCompactSupport_normed.contDiff_convolution_left clm (β k).contDiff_normed
      hM_cd.continuous.locallyIntegrable, fun k t ↦ hbd hCM k t,
    fun k t ↦ by rw [hNk_deriv]; exact hbd hCM' k t,
    fun {t} ht ↦ (hM_Ioo ht).1 ▸ hconv hM_cd.continuous t, fun {t} ht ↦ by
      rw [← (hM_Ioo ht).2]; simp_rw [hNk_deriv]; exact hconv (hM_cd.continuous_deriv le_rfl) t⟩

/-- Bridge to `MeasureTheory.IsContinuityEquationWithSource` on `[0, T'] ⊂ [0, T)` via
`ContDiffBump` mollification of `N`. -/
theorem isContinuityEquationWithSource_of_isKineticConsensusWeakSolution
    (hf : IsKineticConsensusWeakSolution ψ b N X f₀ T f) (hN : HasPopulationGrowth b N)
    (hψ : IsLipschitzCommWeight ψ Lψ) (hψ_bd : ∀ r ≥ (0 : ℝ), ψ r ≤ ψM)
    (hX_meas : Measurable (fun t ↦ X t (N t))) (hT'0 : 0 < T') (hT'T : T' < T) :
    let τ : ℝ → ℝ := fun t ↦ min (max t 0) T'
    MeasureTheory.IsContinuityEquationWithSource
      (fun t ↦ ENNReal.ofReal (N (τ t)) •
        ((f (τ t) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))))
      (fun t x ↦ kineticVelocity ψ
        ((f (τ t) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) x)
      (fun t ↦ ENNReal.ofReal (b (τ t) (N (τ t)) * N (τ t)) •
        Measure.dirac (X (τ t) (N (τ t)))) 0 T' := by
  intro τ; rw [isKineticConsensusWeakSolution_iff] at hf
  have hτ_cont : Continuous τ := (continuous_id.max continuous_const).min continuous_const
  have hτ_mem (t : ℝ) : τ t ∈ Icc 0 T' := ⟨le_min (le_max_right t 0) hT'0.le, min_le_right _ _⟩
  have hτ_id {t : ℝ} (ht : t ∈ Icc 0 T') : τ t = t := by simp [τ, ht.1, ht.2]
  have hf_cont : Continuous (fun t ↦ f (τ t)) :=
    hf.2.1.comp_continuous hτ_cont fun t ↦ ⟨(hτ_mem t).1, (hτ_mem t).2.trans_lt hT'T⟩
  let m (t : ℝ) := (f (τ t) : ProbEuc d).toMeasure
  have hN_cont := hN.continuousOn.comp_continuous hτ_cont fun t ↦ (hτ_mem t).1
  have hr_cont := hN.continuousOn_rate.comp_continuous hτ_cont fun t ↦ (hτ_mem t).1
  have hψM0 : 0 ≤ ψM := (hψ.nonneg 0 le_rfl).trans (hψ_bd 0 le_rfl)
  obtain ⟨M_dist, hM_dist⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_id.dist (continuous_const (y := f 0))).comp hf_cont).continuousOn (s := Icc 0 T')
  let M₁ := ∫ y, ‖y‖ ∂(f 0 : ProbEuc d).toMeasure + M_dist
  have hM₁ {t : ℝ} (ht : t ∈ Icc 0 T') : ∫ y, ‖y‖ ∂m t ≤ M₁ :=
    (integral_norm_le_add_dist (f (τ t)) (f 0)).trans <| add_le_add le_rfl
      ((Real.norm_of_nonneg dist_nonneg).symm.trans_le (hM_dist t ht))
  have hM₁0 : 0 ≤ M₁ := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hM₁ (left_mem_Icc.2 hT'0.le))
  obtain ⟨CB, hCB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hN.continuousOn_rate.mono fun _ ht ↦ ht.1) (s := Icc 0 T')
  have hCB0 := (norm_nonneg _).trans (hCB 0 (left_mem_Icc.2 hT'0.le))
  have hv_cont := continuous_kineticVelocity_uncurry hψ hψ_bd hf_cont
  have hf_meas : Measurable m := measurable_subtype_coe.comp
    (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp
      hf_cont).measurable_probabilityMeasure
  have hid (t : ℝ) : Integrable (fun y : Euc d ↦ ‖y‖) (m t) :=
    ((f (τ t)).hasFiniteMoment.memLp_id.integrable le_rfl).norm
  have hkv {t : ℝ} (ht : t ∈ Icc 0 T') (x : Euc d) :
      ‖kineticVelocity ψ (m t) x‖ ≤ ψM * (M₁ + ‖x‖) :=
    (norm_kineticVelocity_le hψ.nonneg hψ_bd (f (τ t)).hasFiniteMoment x).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hM₁ ht) le_rfl) hψM0)
  have hfin (c : ℝ) : ∫⁻ _ in Ioo (0 : ℝ) T', ENNReal.ofReal c < ∞ :=
    (setLIntegral_const _ _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top)
  refine ⟨Measure.measurable_of_measurable_coe _ fun _ hs ↦ (ENNReal.measurable_ofReal.comp
      hN_cont.measurable).mul ((Measure.measurable_coe hs).comp hf_meas),
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
      exact (ENNReal.measurable_ofReal.comp (hr_cont.mul hN_cont).measurable).mul
        ((measurable_one.indicator hs).comp (hX_meas.comp hτ_cont.measurable)),
    hv_cont.measurable, ?_, ?_, ?_, ?_⟩
  · refine (setLIntegral_mono' measurableSet_Ioo (g := fun _ ↦ ENNReal.ofReal (N T')) fun t ht ↦
      by simpa [hτ_id (Ioo_subset_Icc_self ht)] using
        ENNReal.ofReal_le_ofReal (hN.monotoneOn ht.1.le hT'0.le ht.2.le)).trans_lt (hfin _)
  · refine (setLIntegral_mono' measurableSet_Ioo (g := fun _ ↦ ENNReal.ofReal (CB * N T'))
        fun t ht ↦ ?_).trans_lt (hfin _)
    have hI := Ioo_subset_Icc_self ht
    simpa [hτ_id hI] using ENNReal.ofReal_le_ofReal (mul_le_mul (by
      simpa [Real.norm_eq_abs] using (le_abs_self _).trans (hCB t hI))
      (hN.monotoneOn hI.1 hT'0.le hI.2) (hN.pos hI.1).le hCB0)
  · refine (setLIntegral_mono' measurableSet_Ioo (g := fun _ ↦ ENNReal.ofReal (N T' * (ψM *
        (2 * M₁)))) fun t ht ↦ ?_).trans_lt (hfin _)
    have hI := Ioo_subset_Icc_self ht; rw [lintegral_smul_measure, smul_eq_mul]
    have hg := ((integrable_const M₁).add (hid t)).const_mul ψM
    have hv_int : Integrable (kineticVelocity ψ (m t)) (m t) := hg.mono'
      (hv_cont.comp (Continuous.prodMk_right _)).aestronglyMeasurable (ae_of_all _ (hkv hI))
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (by
      rw [hτ_id hI]; exact hN.monotoneOn hI.1 hT'0.le hI.2)) ?_).trans_eq
      (ENNReal.ofReal_mul (hN.pos hT'0.le).le).symm
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hv_int]
    refine ENNReal.ofReal_le_ofReal <| (integral_mono hv_int.norm hg (hkv hI)).trans (by
      rw [integral_const_mul, Pi.add_def, integral_add (integrable_const _) (hid t),
        integral_const, probReal_univ, smul_eq_mul, one_mul]; nlinarith [hM₁ hI])
  · intro φ hφ hφc hφs
    obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    have hφ_fd : Continuous (fderiv ℝ φ) := (hφ.of_le (by simp)).continuous_fderiv one_ne_zero
    obtain ⟨Cφ, hCφ⟩ := hφ_fd.bounded_above_of_compact_support (hφc.fderiv ℝ)
    obtain ⟨Nk, CM, CM', hCM0, _, hNk_cd, hNk_bd, hNk_deriv_bd, hNk_lim, hNk_deriv_lim⟩ :=
      exists_smooth_population_approx hN hT'0
    have hCφ0 := (norm_nonneg _).trans (hCφ 0)
    have hφk_fd (k : ℕ) (t : ℝ) (x w : Euc d) :
        fderiv ℝ (fun q : ℝ × Euc d ↦ Nk k q.1 * φ q) (t, x) (1, w) =
          Nk k t * fderiv ℝ φ (t, x) (1, w) + φ (t, x) * deriv (Nk k) t := by
      simp [(TauCeti.hasFDerivAt_mul_fst ((hNk_cd k).differentiable (by simp) t)
        ((hφ.differentiable (by simp)) (t, x))).fderiv]
    have hφ_zero {t : ℝ} (ht : t ∈ Ioo 0 T \ Ioo 0 T') (x : Euc d) :
        φ (t, x) = 0 ∧ fderiv ℝ φ (t, x) = 0 := let hn := fun hm ↦ ht.2 (hφs hm).1
      ⟨image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport ℝ hn⟩
    let F (t : ℝ) (x : Euc d) := fderiv ℝ φ (t, x) (1, kineticVelocity ψ (m t) x)
    have hsum_k (k : ℕ) : (∫ t in Ioo 0 T', ∫ x, (Nk k t * F t x +
          (deriv (Nk k) t - b (τ t) (N (τ t)) * Nk k t) * φ (t, x)) ∂m t) +
        ∫ t in Ioo 0 T', b t (N t) * (Nk k t * φ (t, X t (N t))) = 0 := by
      have hw := hf.2.2.2 (((hNk_cd k).comp contDiff_fst).mul hφ) hφc.mul_left
        (tsupport_mul_subset_right.trans (hφs.trans (prod_mono
          (Ioo_subset_Iio_self.trans (Iio_subset_Iio hT'T.le)) subset_rfl)))
      have hIoo := Ioo_subset_Ioo (le_rfl : (0 : ℝ) ≤ 0) hT'T.le
      simp only [Function.comp_def, show ∀ x, φ (0, x) = 0 from fun _ ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ (hφs hm).1.1.ne rfl, mul_zero,
        integral_zero, sub_zero] at hw
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hIoo (fun t ht ↦ by
          simp [fun x ↦ (hφ_zero ht x).1, fun x ↦ (hφ_zero ht x).2, hφk_fd]),
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hIoo (fun t ht ↦ by
          simp [(hφ_zero ht (X t (N t))).1]), setIntegral_congr_fun
        (g := fun t ↦ ∫ x, (Nk k t * F t x + (deriv (Nk k) t - b (τ t) (N (τ t)) * Nk k t) *
          φ (t, x)) ∂m t) measurableSet_Ioo fun t ht ↦ by
          simp only [F, m, hτ_id (Ioo_subset_Icc_self ht)]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hφk_fd]; ring)] at hw
      linarith
    have h_fderiv_int {t : ℝ} (ht : t ∈ Icc 0 T') :
        Integrable (F t) (m t) ∧ ‖∫ x, F t x ∂m t‖ ≤ Cφ * (1 + ψM * (2 * M₁)) := by
      have hbd (x : Euc d) : ‖F t x‖ ≤ Cφ * (1 + ψM * M₁) + (Cφ * ψM) * ‖x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hCφ _)
          (show ‖((1 : ℝ), kineticVelocity ψ (m t) x)‖ ≤ 1 + ψM * (M₁ + ‖x‖) by
            rw [Prod.norm_mk, norm_one]
            exact max_le (le_add_of_nonneg_right <| mul_nonneg hψM0 <| add_nonneg hM₁0
              (norm_nonneg _)) ((hkv ht x).trans (le_add_of_nonneg_left zero_le_one)))
          (norm_nonneg _) hCφ0).trans_eq (by ring))
      have hint : Integrable (F t) (m t) := ((integrable_const _).add ((hid t).const_mul _)).mono'
        ((hφ_fd.comp (Continuous.prodMk_right t)).clm_apply (continuous_const.prodMk
          (hv_cont.comp (Continuous.prodMk_right t)))).aestronglyMeasurable (ae_of_all _ hbd)
      refine ⟨hint, (norm_integral_le_integral_norm _).trans <| (integral_mono hint.norm
        ((integrable_const _).add ((hid t).const_mul _)) hbd).trans (by
          rw [Pi.add_def, integral_add (integrable_const _) ((hid t).const_mul _), integral_const,
            probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
          nlinarith [hM₁ ht, mul_nonneg hCφ0 hψM0])⟩
    have h_phi_int (t : ℝ) : Integrable (fun x ↦ φ (t, x)) (m t) := (integrable_const Mφ).mono'
      (hφ.continuous.comp (Continuous.prodMk_right t)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ hMφ _)
    have hlim_lhs : Tendsto (fun k ↦ ∫ t in Ioo 0 T', ∫ x, (Nk k t * F t x +
          (deriv (Nk k) t - b (τ t) (N (τ t)) * Nk k t) * φ (t, x)) ∂m t) atTop
        (𝓝 (∫ t in Ioo 0 T', ∫ x, F t x ∂(ENNReal.ofReal (N (τ t)) • m t))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ CM * (Cφ * (1 + ψM * (2 * M₁))) +
          (CM' + CB * CM) * Mφ) (fun k ↦ ((((hNk_cd k).continuous.comp continuous_fst).mul
          (hφ_fd.clm_apply (continuous_const.prodMk hv_cont))).add
          (((((hNk_cd k).continuous_deriv (by simp)).comp continuous_fst).sub
          ((hr_cont.comp continuous_fst).mul ((hNk_cd k).continuous.comp continuous_fst))).mul
          hφ.continuous)).stronglyMeasurable.aestronglyMeasurable_integral_measure hf_meas
          (ae_of_all _ fun _ ↦ measure_ne_top _ _))
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) (fun k ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hI := Ioo_subset_Icc_self ht
        rw [integral_add ((h_fderiv_int hI).1.const_mul _) ((h_phi_int t).const_mul _),
          integral_const_mul, integral_const_mul]
        have hc : |deriv (Nk k) t - b (τ t) (N (τ t)) * Nk k t| ≤ CM' + CB * CM :=
          (abs_sub _ _).trans (add_le_add (hNk_deriv_bd k t) (by
            rw [abs_mul]; exact mul_le_mul (by simpa [Real.norm_eq_abs] using hCB (τ t) (hτ_mem t))
              (hNk_bd k t) (abs_nonneg _) hCB0))
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · simpa [norm_mul] using mul_le_mul (hNk_bd k t) (h_fderiv_int hI).2 (norm_nonneg _) hCM0
        · simpa [norm_mul] using mul_le_mul hc ((norm_integral_le_of_norm_le_const (μ := m t)
            (ae_of_all _ fun x ↦ hMφ (t, x))).trans_eq (by simp [measureReal_def]))
            (norm_nonneg _) (by positivity)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hI := Ioo_subset_Icc_self ht
        simp_rw [integral_add ((h_fderiv_int hI).1.const_mul _) ((h_phi_int t).const_mul _),
          integral_const_mul, integral_smul_measure, ENNReal.toReal_ofReal (hN.pos
          (hτ_mem t).1).le, smul_eq_mul, hτ_id hI]
        simpa [sub_self] using ((hNk_lim ht).mul_const _).add
          (((hNk_deriv_lim ht).sub ((hNk_lim ht).const_mul (b t (N t)))).mul_const _)
    have hlim_rhs : Tendsto (fun k ↦ ∫ t in Ioo 0 T', b t (N t) * (Nk k t * φ (t, X t (N t))))
        atTop (𝓝 (∫ t in Ioo 0 T', ∫ x, φ (t, x) ∂(ENNReal.ofReal (b (τ t) (N (τ t)) * N (τ t)) •
          Measure.dirac (X (τ t) (N (τ t)))))) := by
      rw [setIntegral_congr_fun (g := fun t ↦ b t (N t) * (N t * φ (t, X t (N t))))
        measurableSet_Ioo fun t ht ↦ by rw [integral_smul_measure, integral_dirac,
          ENNReal.toReal_ofReal (mul_nonneg (hN.rate_nonneg (hτ_mem t).1) (hN.pos
          (hτ_mem t).1).le), smul_eq_mul, hτ_id (Ioo_subset_Icc_self ht), mul_assoc]]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ CB * (CM * Mφ)) (fun k ↦
          ((hr_cont.measurable.mul ((hNk_cd k).continuous.measurable.mul
            (hφ.continuous.measurable.comp (measurable_id.prodMk hX_meas)))).aestronglyMeasurable
            ).congr ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
              simp [hτ_id (Ioo_subset_Icc_self ht)]))
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) (fun k ↦
          (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using hCB t (Ioo_subset_Icc_self ht))
              (mul_le_mul (hNk_bd k t) (hMφ _) (abs_nonneg _) hCM0) (by positivity) hCB0)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ((hNk_lim ht).mul_const _).const_mul _)
    exact tendsto_nhds_unique (hlim_lhs.add hlim_rhs)
      (tendsto_const_nhds.congr fun k ↦ (hsum_k k).symm)

end ContinuityEquationBridge

section Witness

/-- Concrete witness (`d = 2`, `N = exp`, `ψ r = max (1 - r) 0`, nonconstant `x₀`, `X`)
inhabiting Proposition 6 and the continuity-equation bridge on `(0, 1/2)`. -/
theorem witness_kineticDerivation :
    let b : ℝ → ℝ → ℝ := fun _ _ ↦ 1; let N : ℝ → ℝ := Real.exp
    let ψ : ℝ → ℝ := fun r ↦ max (1 - r) 0
    let x₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ !₂[1 - s, (1 + s ^ 2)⁻¹]
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun t n ↦ !₂[t, (1 + n ^ 2)⁻¹]
    ∃ (x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
      (f : ℝ → TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin 2))),
      IsClassicalConsensusSolution ψ N x₀ X 1 x ∧
      0 < microVariance N x 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ((f t : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
          Measure (EuclideanSpace ℝ (Fin 2))) = microEmpiricalMeasure N x t) ∧
      IsKineticConsensusWeakSolution ψ b N X (f 0) 1 f ∧
      MeasureTheory.IsContinuityEquationWithSource
        (fun t ↦ ENNReal.ofReal (N (min (max t 0) (1 / 2))) •
          ((f (min (max t 0) (1 / 2)) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
            Measure (EuclideanSpace ℝ (Fin 2))))
        (fun t y ↦ kineticVelocity ψ
          ((f (min (max t 0) (1 / 2)) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
            Measure (EuclideanSpace ℝ (Fin 2))) y)
        (fun t ↦ ENNReal.ofReal (b (min (max t 0) (1 / 2)) (N (min (max t 0) (1 / 2))) *
            N (min (max t 0) (1 / 2))) •
          Measure.dirac (X (min (max t 0) (1 / 2)) (N (min (max t 0) (1 / 2))))) 0 (1 / 2) := by
  intro b N ψ x₀ X
  rcases witness_existsUnique_isClassicalConsensusSolution with
    ⟨hN, _, hψ, _, _, hX_meas, _, _, _, _, x, hx, _⟩
  have hwk := isKineticConsensusWeakSolution_microEmpiricalMeasure hN hψ zero_lt_one hx
  have hvar0 : 0 < microVariance N x 0 := by
    rw [microVariance_eq_microVarianceCenter_of_sol hN hx (left_mem_Icc.2 zero_le_one),
      microVarianceCenter_def]
    simp only [Real.exp_zero, inv_one, one_mul]
    set c : ℝ := microMomentOne Real.exp x 0 0
    have h_eq : ∀ s ∈ uIcc (0 : ℝ) 1,
        ‖x 0 s - microMomentOne Real.exp x 0‖ ^ 2 = ‖x₀ s - microMomentOne Real.exp x 0‖ ^ 2 :=
      fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs
        have hinit := ((isClassicalConsensusSolution_iff _ _ _ _ _ _).1 hx).2.2.1 s
          ⟨hs.1, by simpa [N] using hs.2⟩
        rw [hinit]
    have hx₀_cont : Continuous x₀ := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi_iff.2 fun i ↦ by fin_cases i <;> [exact continuous_const.sub continuous_id;
        exact ((continuous_const.add (continuous_id.pow 2)).inv₀
          fun s ↦ show (1 : ℝ) + s ^ 2 ≠ 0 by positivity)])
    have hx₀_int : IntervalIntegrable (fun s ↦ ‖x₀ s - microMomentOne Real.exp x 0‖ ^ 2)
        volume 0 1 := ((hx₀_cont.sub continuous_const).norm.pow 2).intervalIntegrable 0 1
    have hlow_int : IntervalIntegrable (fun s : ℝ ↦ (s - (1 - c)) ^ 2) volume 0 1 :=
      ((continuous_id.sub continuous_const).pow 2).intervalIntegrable 0 1
    have hd (s : ℝ) (_ : s ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun u : ℝ ↦ (u - (1 - c)) ^ 3 / 3) ((s - (1 - c)) ^ 2) s := by
      have h1 := ((hasDerivAt_id s).sub_const (1 - c)).pow 3
      simpa using h1.div_const 3
    have hint_val : ∫ s in (0 : ℝ)..1, (s - (1 - c)) ^ 2 = (c - 1 / 2) ^ 2 + 1 / 12 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hlow_int]; ring
    have hmono := intervalIntegral.integral_mono_on zero_le_one hlow_int hx₀_int fun s _ ↦ by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have h0 : (s - (1 - c)) ^ 2 ≤ ‖(x₀ s - microMomentOne Real.exp x 0) 0‖ ^ 2 := by
        simp only [PiLp.sub_apply, x₀, Matrix.cons_val_zero, c, Real.norm_eq_abs, sq_abs]
        exact le_of_eq (by ring)
      linarith [sq_nonneg ‖(x₀ s - microMomentOne Real.exp x 0) 1‖]
    rw [intervalIntegral.integral_congr h_eq]
    linarith [sq_nonneg (c - 1 / 2)]
  exact ⟨x, microEmpiricalCurve hN zero_le_one hx, hx, hvar0,
    fun t ht ↦ microEmpiricalCurve_coe_of_mem hN zero_le_one hx ht, hwk,
    isContinuityEquationWithSource_of_isKineticConsensusWeakSolution hwk hN hψ
      (fun _ _ ↦ max_le (by linarith) zero_le_one)
      (hX_meas.comp (measurable_id.prodMk Real.continuous_exp.measurable))
      (by norm_num) (by norm_num)⟩

end Witness

end Papers.arxiv_2505_19791
