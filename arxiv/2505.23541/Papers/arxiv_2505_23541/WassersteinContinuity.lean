module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nada Cvetković, Han Cheng Lie, "Upper and
   lower bounds for local Lipschitz stability of Bayesian posteriors", arXiv:2505.23541,
   https://arxiv.org/abs/2505.23541. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23541.AppendixA
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity in Wasserstein Metrics (`arXiv:2505.23541`, Section 7)

Continuity of the misfit-to-posterior map in $p$-Wasserstein distance for $1 \le p < \infty$,
repaired inverse weak-$L^2$ and strong-$L^2$ continuity under norm convergence (avoiding the
subsequence step in the paper's proof, whose counterexample via oscillating densities is
constructed separately), and continuity of the inverse prior-to-posterior map under bounded
continuous misfits.

## Main declarations

* `tendsto_gibbsPartition_and_wassersteinEDist_gibbsPosterior_of_tendsto_ae`: $\mu$-a.e.
  convergence of normalized nonnegative misfits implies convergence of evidence constants and
  $W_p$-convergence of Gibbs posteriors
  (`\Cref{lemma_Wasserstein_continuity_misfit_to_posterior_map}`).
* `isProbabilityMeasure_and_hasFiniteMoment_gibbsPosterior_of_continuous`: continuous nonnegative
  misfits yield probability Gibbs posteriors inheriting finite $p$-moments
  (`\Cref{lemma_Wasserstein_continuity_posterior_to_misfit_map}`).
* `tendsto_integral_mul_gibbsDensity_sub_of_tendsto_wassersteinEDist`,
  `tendsto_integral_gibbsDensity_sub_mul_self_of_tendsto_wassersteinEDist`: weak $L^2_\mu$
  convergence of Gibbs densities against bounded continuous test functions and against differences
  of densities under $W_p$-convergence of posteriors.
* `tendsto_lpNorm_two_gibbsDensity_sub_of_tendsto_wassersteinEDist`,
  `tendsto_lpNorm_two_sub_of_tendsto_wassersteinEDist`: repaired strong $L^2_\mu$ convergence of
  Gibbs densities and uniformly bounded constant-evidence misfits under $L^2_\mu$-norm convergence.
* `tendsto_gibbsPartition_and_wassersteinEDist_prior_of_tendsto_gibbsPosterior`: $W_p$-convergence
  of posteriors for a fixed bounded continuous nonnegative misfit implies convergence of evidence
  constants and $W_p$-convergence of the priors
  (`\Cref{lemma_Wasserstein_continuity_posterior_to_prior_map}`).

## Source correspondence

* `main.tex` (`arXiv:2505.23541`): Section 7 (`L1084–1111`),
  Appendix G (`L2203–2308`).

## Formalization notes

* In `\Cref{lemma_Wasserstein_continuity_posterior_to_misfit_map}` (`L1100–1104`, proof
  `L2251–2273`), passing from inner-product convergence against fixed differences
  $\ell_{\Phi_m, \mu} - \ell_{\Phi, \mu}$ (`L2261`) to strong $L^2_\mu$ convergence along a
  subsequence (`L2263–2266`) does not hold in general (for instance under Riemann–Lebesgue
  oscillations). We formalize the valid weak $L^2_\mu$ convergence and restore strong $L^2_\mu$
  convergence under the additional $L^2_\mu$-norm convergence hypothesis.
-/

public section

namespace Papers.arxiv_2505_23541

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

section Helpers

private lemma ae_nonneg_of_essInf_eq_zero {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    {Φ : Θ → ℝ} (hnn : 0 ≤ᵐ[μ] Φ) (hess : essInf Φ μ = 0) :
    0 ≤ᵐ[μ] Φ := by
  have hbdd : IsBoundedUnder (· ≥ ·) (ae μ) Φ := ⟨(0 : ℝ), hnn⟩
  exact (ae_essInf_le hbdd).mono fun θ (hθ : essInf Φ μ ≤ Φ θ) ↦ by
    change (0 : ℝ) ≤ Φ θ
    rwa [hess] at hθ

private lemma integrable_exp_neg_of_ae_nonneg {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsFiniteMeasure μ] {Φ : Θ → ℝ} (hΦ_meas : AEMeasurable Φ μ) (hΦ_nn : 0 ≤ᵐ[μ] Φ) :
    Integrable (fun θ ↦ Real.exp (-Φ θ)) μ := by
  have hmeas : AEStronglyMeasurable (fun θ ↦ Real.exp (-Φ θ)) μ :=
    ((Real.continuous_exp.comp continuous_neg).measurable.comp_aemeasurable hΦ_meas
      |>.aestronglyMeasurable)
  refine (integrable_const (1 : ℝ)).mono' hmeas ?_
  filter_upwards [hΦ_nn] with θ hθ
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ)

private lemma boundedContinuous_gibbsDensity {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    [OpensMeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ] {Φ : Θ → ℝ}
    (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ θ, 0 ≤ Φ θ) :
    ∃ g : BoundedContinuousFunction Θ ℝ, ∀ θ, g θ = gibbsDensity μ Φ θ := by
  have hL : Integrable (fun θ ↦ Real.exp (-Φ θ)) μ :=
    integrable_exp_neg_of_ae_nonneg hΦ_cont.aemeasurable (ae_of_all _ hΦ_nn)
  have hZ : 0 < gibbsPartition μ Φ := gibbsPartition_pos hL
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (gibbsDensity μ Φ)
    (by
      have h : gibbsDensity μ Φ = fun θ ↦ (gibbsPartition μ Φ)⁻¹ * Real.exp (-Φ θ) := by
        ext θ; rw [gibbsDensity_apply]
      rw [h]; fun_prop) (gibbsPartition μ Φ)⁻¹ fun θ ↦ ?_, fun _ ↦ rfl⟩
  rw [Real.norm_of_nonneg (gibbsDensity_nonneg μ Φ θ), gibbsDensity_apply]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hZ.le)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hΦ_nn θ)))

private lemma inv_gibbsPartition_mul_integral_exp_neg_mul {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} {Φ : Θ → ℝ} (hprob : IsProbabilityMeasure (gibbsPosterior μ Φ))
    (f : Θ → ℝ) :
    (gibbsPartition μ Φ)⁻¹ * ∫ θ, Real.exp (-Φ θ) * f θ ∂μ =
      ∫ θ, f θ ∂(gibbsPosterior μ Φ) := by
  rw [integral_gibbsPosterior_eq hprob f]
  have heq : (fun θ ↦ gibbsDensity μ Φ θ • f θ) =
      fun θ ↦ (gibbsPartition μ Φ)⁻¹ * (Real.exp (-Φ θ) * f θ) := by
    ext θ; rw [gibbsDensity_apply, smul_eq_mul, mul_assoc]
  rw [heq, integral_const_mul]

private lemma gibbsPartition_mul_integral_mul_exp {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} {Φ : Θ → ℝ} (hνp : IsProbabilityMeasure (gibbsPosterior ν Φ))
    (f : Θ → ℝ) :
    gibbsPartition ν Φ * ∫ θ, f θ * Real.exp (Φ θ) ∂(gibbsPosterior ν Φ) =
      ∫ θ, f θ ∂ν := by
  have hZ := gibbsPartition_pos_of_isProbabilityMeasure hνp
  rw [integral_gibbsPosterior_eq hνp]
  have h1 : (fun θ ↦ gibbsDensity ν Φ θ • (f θ * Real.exp (Φ θ))) =
      fun θ ↦ (gibbsPartition ν Φ)⁻¹ * f θ := by
    ext θ
    rw [gibbsDensity_apply, smul_eq_mul]
    calc (gibbsPartition ν Φ)⁻¹ * Real.exp (-Φ θ) * (f θ * Real.exp (Φ θ))
        = (gibbsPartition ν Φ)⁻¹ * f θ * (Real.exp (-Φ θ) * Real.exp (Φ θ)) := by ring
      _ = (gibbsPartition ν Φ)⁻¹ * f θ := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [h1, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]

end Helpers

/-! ### Continuity of the misfit-to-posterior map -/

section MisfitToPosterior

variable {Θ : Type*} [PseudoMetricSpace Θ] [TopologicalSpace.SeparableSpace Θ]
  [MeasurableSpace Θ] [OpensMeasurableSpace Θ]

/-- Pointwise $\mu$-almost-everywhere convergence of normalized nonnegative misfits yields
convergence of the evidence constants and $W_p$-convergence of the Gibbs posteriors for any
`1 ≤ p < ∞`. -/
theorem tendsto_gibbsPartition_and_wassersteinEDist_gibbsPosterior_of_tendsto_ae
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {μ : Measure Θ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p μ) {Φ : Θ → ℝ} (hΦ_meas : AEMeasurable Φ μ)
    (hΦ_nn : 0 ≤ᵐ[μ] Φ) (hΦ_ess : essInf Φ μ = 0) {Φ_n : ℕ → Θ → ℝ}
    (hΦn_meas : ∀ n, AEMeasurable (Φ_n n) μ) (hΦn_nn : ∀ n, 0 ≤ᵐ[μ] Φ_n n)
    (hΦn_ess : ∀ n, essInf (Φ_n n) μ = 0)
    (htend : ∀ᵐ θ ∂μ, Tendsto (fun n ↦ Φ_n n θ) atTop (𝓝 (Φ θ))) :
    IsProbabilityMeasure (gibbsPosterior μ Φ) ∧
      TauCeti.HasFiniteMoment p (gibbsPosterior μ Φ) ∧
      (∀ n, IsProbabilityMeasure (gibbsPosterior μ (Φ_n n))) ∧
      (∀ n, TauCeti.HasFiniteMoment p (gibbsPosterior μ (Φ_n n))) ∧
      Tendsto (fun n ↦ gibbsPartition μ (Φ_n n)) atTop (𝓝 (gibbsPartition μ Φ)) ∧
      Tendsto (fun n ↦ TauCeti.wassersteinEDist p (gibbsPosterior μ (Φ_n n))
        (gibbsPosterior μ Φ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (TauCeti.wassersteinEDist p (gibbsPosterior μ (Φ_n n))
        (gibbsPosterior μ Φ)).toReal) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hΦ_ae : 0 ≤ᵐ[μ] Φ := ae_nonneg_of_essInf_eq_zero hΦ_nn hΦ_ess
  have hΦn_ae : ∀ n, 0 ≤ᵐ[μ] Φ_n n := fun n ↦
    ae_nonneg_of_essInf_eq_zero (hΦn_nn n) (hΦn_ess n)
  have hL : Integrable (fun θ ↦ Real.exp (-Φ θ)) μ :=
    integrable_exp_neg_of_ae_nonneg hΦ_meas hΦ_ae
  have hLn : ∀ n, Integrable (fun θ ↦ Real.exp (-Φ_n n θ)) μ := fun n ↦
    integrable_exp_neg_of_ae_nonneg (hΦn_meas n) (hΦn_ae n)
  have hprob : IsProbabilityMeasure (gibbsPosterior μ Φ) := isProbabilityMeasure_gibbsPosterior hL
  have hprobn : ∀ n, IsProbabilityMeasure (gibbsPosterior μ (Φ_n n)) := fun n ↦
    isProbabilityMeasure_gibbsPosterior (hLn n)
  have hmom : TauCeti.HasFiniteMoment p (gibbsPosterior μ Φ) :=
    hasFiniteMoment_gibbsPosterior_of_nonneg hμ hΦ_ae hprob
  have hmomn : ∀ n, TauCeti.HasFiniteMoment p (gibbsPosterior μ (Φ_n n)) := fun n ↦
    hasFiniteMoment_gibbsPosterior_of_nonneg hμ (hΦn_ae n) (hprobn n)
  have hZ_pos : 0 < gibbsPartition μ Φ := gibbsPartition_pos hL
  have hexp_tend : ∀ᵐ θ ∂μ, Tendsto (fun n ↦ Real.exp (-Φ_n n θ)) atTop (𝓝 (Real.exp (-Φ θ))) :=
    htend.mono fun θ hθ ↦ ((Real.continuous_exp.comp continuous_neg).tendsto (Φ θ)).comp hθ
  have hZ_tend : Tendsto (fun n ↦ gibbsPartition μ (Φ_n n)) atTop (𝓝 (gibbsPartition μ Φ)) := by
    simp only [gibbsPartition_eq_integral]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hLn n).aestronglyMeasurable) (integrable_const (1 : ℝ)) (fun n ↦ ?_) hexp_tend
    filter_upwards [hΦn_ae n] with θ hθ
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ)
  have hZinv_tend :
      Tendsto (fun n ↦ (gibbsPartition μ (Φ_n n))⁻¹) atTop (𝓝 (gibbsPartition μ Φ)⁻¹) :=
    hZ_tend.inv₀ hZ_pos.ne'
  let ν : ProbabilityMeasure Θ := ⟨gibbsPosterior μ Φ, hprob⟩
  let ν_n : ℕ → ProbabilityMeasure Θ := fun n ↦ ⟨gibbsPosterior μ (Φ_n n), hprobn n⟩
  have hweak : Tendsto ν_n atTop (𝓝 ν) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    have hnum : Tendsto (fun n ↦ ∫ θ, Real.exp (-Φ_n n θ) * g θ ∂μ) atTop
        (𝓝 (∫ θ, Real.exp (-Φ θ) * g θ ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
        (fun n ↦ (hLn n).aestronglyMeasurable.mul g.continuous.aestronglyMeasurable)
        (integrable_const ‖g‖) (fun n ↦ ?_) (hexp_tend.mono fun θ hθ ↦ hθ.mul_const (g θ))
      filter_upwards [hΦn_ae n] with θ hθ
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-Φ_n n θ) * ‖g θ‖
          ≤ 1 * ‖g‖ := mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ))
            (g.norm_coe_le_norm θ) (norm_nonneg _) zero_le_one
        _ = ‖g‖ := one_mul _
    have hprod := hZinv_tend.mul hnum
    have hcongr : ∀ n, (gibbsPartition μ (Φ_n n))⁻¹ * ∫ θ, Real.exp (-Φ_n n θ) * g θ ∂μ =
        ∫ θ, g θ ∂(ν_n n : Measure Θ) := fun n ↦
      inv_gibbsPartition_mul_integral_exp_neg_mul (hprobn n) g
    have hlim_eq : (gibbsPartition μ Φ)⁻¹ * ∫ θ, Real.exp (-Φ θ) * g θ ∂μ =
        ∫ θ, g θ ∂(ν : Measure Θ) :=
      inv_gibbsPartition_mul_integral_exp_neg_mul hprob g
    rw [hlim_eq] at hprod
    exact hprod.congr hcongr
  obtain ⟨x₀⟩ := μ.nonempty_of_neZero
  have hmom_tend : Tendsto (fun n ↦ ∫ θ, dist θ x₀ ^ p.toReal ∂(ν_n n : Measure Θ)) atTop
      (𝓝 (∫ θ, dist θ x₀ ^ p.toReal ∂(ν : Measure Θ))) := by
    have hdist_int : Integrable (fun θ ↦ dist θ x₀ ^ p.toReal) μ :=
      integrable_dist_rpow_of_hasFiniteMoment hμ ENNReal.toReal_nonneg le_rfl x₀
    have hnum : Tendsto (fun n ↦ ∫ θ, Real.exp (-Φ_n n θ) * dist θ x₀ ^ p.toReal ∂μ) atTop
        (𝓝 (∫ θ, Real.exp (-Φ θ) * dist θ x₀ ^ p.toReal ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun θ ↦ dist θ x₀ ^ p.toReal)
        (fun n ↦ (hLn n).aestronglyMeasurable.mul hdist_int.aestronglyMeasurable)
        hdist_int (fun n ↦ ?_) (hexp_tend.mono fun θ hθ ↦ hθ.mul_const _)
      filter_upwards [hΦn_ae n] with θ hθ
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg dist_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ))
    have hprod := hZinv_tend.mul hnum
    have hcongr : ∀ n, (gibbsPartition μ (Φ_n n))⁻¹ *
        ∫ θ, Real.exp (-Φ_n n θ) * dist θ x₀ ^ p.toReal ∂μ =
        ∫ θ, dist θ x₀ ^ p.toReal ∂(ν_n n : Measure Θ) := fun n ↦
      inv_gibbsPartition_mul_integral_exp_neg_mul (hprobn n) _
    have hlim_eq : (gibbsPartition μ Φ)⁻¹ * ∫ θ, Real.exp (-Φ θ) * dist θ x₀ ^ p.toReal ∂μ =
        ∫ θ, dist θ x₀ ^ p.toReal ∂(ν : Measure Θ) :=
      inv_gibbsPartition_mul_integral_exp_neg_mul hprob _
    rw [hlim_eq] at hprod
    exact hprod.congr hcongr
  have hW_tend : Tendsto (fun n ↦ TauCeti.wassersteinEDist p (gibbsPosterior μ (Φ_n n))
      (gibbsPosterior μ Φ)) atTop (𝓝 0) :=
    tendsto_wassersteinEDist_of_tendsto_integral_dist_rpow hp0 hp_top hweak x₀ hmom
      (Eventually.of_forall hmomn) hmom_tend
  have hW_toReal : Tendsto (fun n ↦ (TauCeti.wassersteinEDist p (gibbsPosterior μ (Φ_n n))
      (gibbsPosterior μ Φ)).toReal) atTop (𝓝 0) := by
    have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hW_tend
    simpa only [Function.comp_def, ENNReal.toReal_zero] using ht
  exact ⟨hprob, hmom, hprobn, hmomn, hZ_tend, hW_tend, hW_toReal⟩

end MisfitToPosterior

/-! ### Repaired inverse continuity from posteriors to misfits -/

section PosteriorToMisfitMembership

variable {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]

/-- A continuous nonnegative misfit yields a probability Gibbs posterior that inherits any finite
moment order from the prior. -/
theorem isProbabilityMeasure_and_hasFiniteMoment_gibbsPosterior_of_continuous
    {p : ℝ≥0∞} {μ : Measure Θ} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment p μ)
    {Φ : Θ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ θ, 0 ≤ Φ θ) :
    IsProbabilityMeasure (gibbsPosterior μ Φ) ∧
      TauCeti.HasFiniteMoment p (gibbsPosterior μ Φ) := by
  have hL : Integrable (fun θ ↦ Real.exp (-Φ θ)) μ :=
    integrable_exp_neg_of_ae_nonneg hΦ_cont.aemeasurable (ae_of_all _ hΦ_nn)
  have hprob : IsProbabilityMeasure (gibbsPosterior μ Φ) := isProbabilityMeasure_gibbsPosterior hL
  exact ⟨hprob, hasFiniteMoment_gibbsPosterior_of_nonneg hμ (ae_of_all _ hΦ_nn) hprob⟩

end PosteriorToMisfitMembership

section PosteriorToMisfit

variable {Θ : Type*} [PseudoMetricSpace Θ] [PolishSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- Convergence of Gibbs posteriors in $W_p$ ($1 \le p < \infty$) implies weak $L^2_\mu$ convergence
of the Gibbs densities against every bounded continuous test function. -/
theorem tendsto_integral_mul_gibbsDensity_sub_of_tendsto_wassersteinEDist
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {μ : Measure Θ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p μ) {Φ : Θ → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_nn : ∀ θ, 0 ≤ Φ θ) {Φ_n : ℕ → Θ → ℝ} (hΦn_cont : ∀ n, Continuous (Φ_n n))
    (hΦn_nn : ∀ n θ, 0 ≤ Φ_n n θ)
    (hW : Tendsto (fun n ↦ TauCeti.wassersteinEDist p (gibbsPosterior μ (Φ_n n))
      (gibbsPosterior μ Φ)) atTop (𝓝 0))
    (g : BoundedContinuousFunction Θ ℝ) :
    Tendsto (fun n ↦ ∫ θ, g θ * (gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) ∂μ)
      atTop (𝓝 0) := by
  obtain ⟨hprob, hmom⟩ :=
    isProbabilityMeasure_and_hasFiniteMoment_gibbsPosterior_of_continuous hμ hΦ_cont hΦ_nn
  have hprobn : ∀ n, IsProbabilityMeasure (gibbsPosterior μ (Φ_n n)) := fun n ↦
    (isProbabilityMeasure_and_hasFiniteMoment_gibbsPosterior_of_continuous
      hμ (hΦn_cont n) (hΦn_nn n)).1
  obtain ⟨x₀⟩ := μ.nonempty_of_neZero
  let _ : IsProbabilityMeasure (gibbsPosterior μ Φ) := hprob
  have hweak := tendsto_integral_of_tendsto_wassersteinEDist hp1 hp_top
    (Eventually.of_forall hprobn) hmom hW x₀ (q := 0) (C := ‖g‖) le_rfl ENNReal.toReal_nonneg
    g.continuous fun y ↦ by
      rw [Real.rpow_zero, one_add_one_eq_two]
      exact (g.norm_coe_le_norm y).trans (le_mul_of_one_le_right (norm_nonneg _) (by norm_num))
  have hint_g : Integrable (fun θ ↦ g θ * gibbsDensity μ Φ θ) μ := by
    refine ((integrable_gibbsDensity_of_isProbabilityMeasure hprob).const_mul ‖g‖).mono'
      (g.continuous.aestronglyMeasurable.mul
        (integrable_gibbsDensity_of_isProbabilityMeasure hprob).aestronglyMeasurable)
      (ae_of_all _ fun θ ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (gibbsDensity_nonneg μ Φ θ)]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm θ) (gibbsDensity_nonneg μ Φ θ)
  have hint_gn : ∀ n, Integrable (fun θ ↦ g θ * gibbsDensity μ (Φ_n n) θ) μ := fun n ↦ by
    refine ((integrable_gibbsDensity_of_isProbabilityMeasure (hprobn n)).const_mul ‖g‖).mono'
      (g.continuous.aestronglyMeasurable.mul
        (integrable_gibbsDensity_of_isProbabilityMeasure (hprobn n)).aestronglyMeasurable)
      (ae_of_all _ fun θ ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (gibbsDensity_nonneg μ (Φ_n n) θ)]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm θ)
      (gibbsDensity_nonneg μ (Φ_n n) θ)
  have hsub : Tendsto (fun n ↦ ∫ θ, g θ ∂(gibbsPosterior μ (Φ_n n)) -
      ∫ θ, g θ ∂(gibbsPosterior μ Φ)) atTop (𝓝 0) :=
    sub_self (∫ θ, g θ ∂(gibbsPosterior μ Φ)) ▸ hweak.sub tendsto_const_nhds
  refine hsub.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [integral_gibbsPosterior_eq (hprobn n) g, integral_gibbsPosterior_eq hprob g]
  have e1 : (fun θ ↦ gibbsDensity μ (Φ_n n) θ • g θ) =
      fun θ ↦ g θ * gibbsDensity μ (Φ_n n) θ := funext fun θ ↦ by rw [smul_eq_mul, mul_comm]
  have e2 : (fun θ ↦ gibbsDensity μ Φ θ • g θ) =
      fun θ ↦ g θ * gibbsDensity μ Φ θ := funext fun θ ↦ by rw [smul_eq_mul, mul_comm]
  rw [e1, e2, ← integral_sub (hint_gn n) hint_g]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only
  ring

/-- Weak inner-product convergence against each fixed density discrepancy
`gibbsDensity μ (Φ_n m) - gibbsDensity μ Φ` under $W_p$-convergence of posteriors. -/
theorem tendsto_integral_gibbsDensity_sub_mul_self_of_tendsto_wassersteinEDist
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {μ : Measure Θ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p μ) {Φ : Θ → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_nn : ∀ θ, 0 ≤ Φ θ) {Φ_n : ℕ → Θ → ℝ} (hΦn_cont : ∀ n, Continuous (Φ_n n))
    (hΦn_nn : ∀ n θ, 0 ≤ Φ_n n θ)
    (hW : Tendsto (fun n ↦ TauCeti.wassersteinEDist p (gibbsPosterior μ (Φ_n n))
      (gibbsPosterior μ Φ)) atTop (𝓝 0))
    (m : ℕ) :
    Tendsto (fun n ↦ ∫ θ, (gibbsDensity μ (Φ_n m) θ - gibbsDensity μ Φ θ) *
        (gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) ∂μ) atTop (𝓝 0) := by
  obtain ⟨gm, hgm⟩ := boundedContinuous_gibbsDensity μ (hΦn_cont m) (hΦn_nn m)
  obtain ⟨g0, hg0⟩ := boundedContinuous_gibbsDensity μ hΦ_cont hΦ_nn
  simpa only [FunLike.coe_sub, Pi.sub_apply, hgm, hg0] using
    tendsto_integral_mul_gibbsDensity_sub_of_tendsto_wassersteinEDist hp1 hp_top hμ hΦ_cont
      hΦ_nn hΦn_cont hΦn_nn hW (gm - g0)

/-- Strong $L^2_\mu$ convergence of Gibbs densities under $W_p$-convergence of posteriors together
with convergence of the $L^2_\mu$ norms of the densities. -/
theorem tendsto_lpNorm_two_gibbsDensity_sub_of_tendsto_wassersteinEDist
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {μ : Measure Θ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p μ) {Φ : Θ → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_nn : ∀ θ, 0 ≤ Φ θ) {Φ_n : ℕ → Θ → ℝ} (hΦn_cont : ∀ n, Continuous (Φ_n n))
    (hΦn_nn : ∀ n θ, 0 ≤ Φ_n n θ)
    (hW : Tendsto (fun n ↦ TauCeti.wassersteinEDist p (gibbsPosterior μ (Φ_n n))
      (gibbsPosterior μ Φ)) atTop (𝓝 0))
    (hnorm : Tendsto (fun n ↦ ∫ θ, (gibbsDensity μ (Φ_n n) θ) ^ 2 ∂μ) atTop
      (𝓝 (∫ θ, (gibbsDensity μ Φ θ) ^ 2 ∂μ))) :
    Tendsto (fun n ↦ lpNorm (fun θ ↦ gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) 2 μ)
      atTop (𝓝 0) := by
  obtain ⟨g0, hg0⟩ := boundedContinuous_gibbsDensity μ hΦ_cont hΦ_nn
  have hweak := tendsto_integral_mul_gibbsDensity_sub_of_tendsto_wassersteinEDist hp1 hp_top hμ
    hΦ_cont hΦ_nn hΦn_cont hΦn_nn hW g0
  have hmem0 : MemLp (gibbsDensity μ Φ) 2 μ := by
    refine MemLp.of_bound (g0.continuous.aestronglyMeasurable.congr (ae_of_all _ hg0)) ‖g0‖ ?_
    filter_upwards with θ
    rw [← hg0 θ]
    exact g0.norm_coe_le_norm θ
  have hmemn : ∀ n, MemLp (gibbsDensity μ (Φ_n n)) 2 μ := fun n ↦ by
    obtain ⟨gn, hgn⟩ := boundedContinuous_gibbsDensity μ (hΦn_cont n) (hΦn_nn n)
    refine MemLp.of_bound (gn.continuous.aestronglyMeasurable.congr (ae_of_all _ hgn)) ‖gn‖ ?_
    filter_upwards with θ
    rw [← hgn θ]
    exact gn.norm_coe_le_norm θ
  have hint0_sq : Integrable (fun θ ↦ (gibbsDensity μ Φ θ) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hmem0.aestronglyMeasurable).mp hmem0
  have hintn_sq : ∀ n, Integrable (fun θ ↦ (gibbsDensity μ (Φ_n n) θ) ^ 2) μ := fun n ↦
    (memLp_two_iff_integrable_sq (hmemn n).aestronglyMeasurable).mp (hmemn n)
  have hint_cross : ∀ n, Integrable
      (fun θ ↦ g0 θ * (gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ)) μ := fun n ↦
    (hmem0.ae_eq (ae_of_all _ (fun θ ↦ (hg0 θ).symm))).integrable_mul ((hmemn n).sub hmem0)
  have hsq_tend : Tendsto (fun n ↦ ∫ θ, (gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (∫ θ, (gibbsDensity μ (Φ_n n) θ) ^ 2 ∂μ -
        ∫ θ, (gibbsDensity μ Φ θ) ^ 2 ∂μ) -
        2 * ∫ θ, g0 θ * (gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) ∂μ) atTop (𝓝 0) := by
      have ht := (hnorm.sub (tendsto_const_nhds (x := ∫ θ, (gibbsDensity μ Φ θ) ^ 2 ∂μ))).sub
        (hweak.const_mul 2)
      simpa only [sub_self, mul_zero, sub_zero] using ht
    refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    have hdiff_i : Integrable
        (fun θ ↦ (gibbsDensity μ (Φ_n n) θ) ^ 2 - (gibbsDensity μ Φ θ) ^ 2) μ :=
      (hintn_sq n).sub hint0_sq
    have hcross_i : Integrable
        (fun θ ↦ 2 * (g0 θ * (gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ))) μ :=
      (hint_cross n).const_mul 2
    have hdiff := integral_sub (hintn_sq n) hint0_sq
    have h2 : ∫ θ, (2 * (g0 θ * (gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ))) ∂μ =
        2 * ∫ θ, g0 θ * (gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) ∂μ :=
      integral_const_mul _ _
    have htot := integral_sub hdiff_i hcross_i
    rw [← hdiff, ← h2, ← htot]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [hg0 θ]
    ring
  have hsqrt_tend :
      Tendsto (fun n ↦ √(∫ θ, (gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) ^ 2 ∂μ))
        atTop (𝓝 0) := by
    have ht := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa only [Function.comp_def, Real.sqrt_zero] using ht
  refine hsqrt_tend.congr' (Eventually.of_forall fun n ↦ ?_)
  exact (lpNorm_two_eq_sqrt_integral_sq ((hmemn n).sub hmem0)).symm

/-- Strong $L^2_\mu$ convergence of uniformly bounded, constant-evidence misfits under
$W_p$-convergence of posteriors and $L^2_\mu$-norm convergence of densities. -/
theorem tendsto_lpNorm_two_sub_of_tendsto_wassersteinEDist
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {μ : Measure Θ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p μ) {Φ : Θ → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_nn : ∀ θ, 0 ≤ Φ θ) {Φ_n : ℕ → Θ → ℝ} (hΦn_cont : ∀ n, Continuous (Φ_n n))
    (hΦn_nn : ∀ n θ, 0 ≤ Φ_n n θ)
    (hW : Tendsto (fun n ↦ TauCeti.wassersteinEDist p (gibbsPosterior μ (Φ_n n))
      (gibbsPosterior μ Φ)) atTop (𝓝 0))
    (hnorm : Tendsto (fun n ↦ ∫ θ, (gibbsDensity μ (Φ_n n) θ) ^ 2 ∂μ) atTop
      (𝓝 (∫ θ, (gibbsDensity μ Φ θ) ^ 2 ∂μ)))
    (hM : ∃ M : ℝ, (∀ θ, Φ θ ≤ M) ∧ ∀ n θ, Φ_n n θ ≤ M)
    (hZeq : ∀ n, gibbsPartition μ (Φ_n n) = gibbsPartition μ Φ) :
    Tendsto (fun n ↦ lpNorm (fun θ ↦ Φ_n n θ - Φ θ) 2 μ) atTop (𝓝 0) := by
  obtain ⟨M, hΦ_M, hΦn_M⟩ := hM
  have hL : Integrable (fun θ ↦ Real.exp (-Φ θ)) μ :=
    integrable_exp_neg_of_ae_nonneg hΦ_cont.aemeasurable (ae_of_all _ hΦ_nn)
  have hZ_pos : 0 < gibbsPartition μ Φ := gibbsPartition_pos hL
  have hc_pos : 0 < Real.exp (-M) / gibbsPartition μ Φ := div_pos (Real.exp_pos _) hZ_pos
  have hdens_tend := tendsto_lpNorm_two_gibbsDensity_sub_of_tendsto_wassersteinEDist hp1 hp_top hμ
    hΦ_cont hΦ_nn hΦn_cont hΦn_nn hW hnorm
  have hpt : ∀ n θ, Real.exp (-M) / gibbsPartition μ Φ * |Φ_n n θ - Φ θ| ≤
      |gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ| := fun n θ ↦ by
    have h1 := (abs_exp_neg_sub_exp_neg_ge_and_le (Φ_n n θ) (Φ θ)).1
    have hmin : Real.exp (-M) ≤ Real.exp (-Φ_n n θ) ⊓ Real.exp (-Φ θ) :=
      le_min (Real.exp_le_exp.mpr (neg_le_neg (hΦn_M n θ)))
        (Real.exp_le_exp.mpr (neg_le_neg (hΦ_M θ)))
    have h2 : Real.exp (-M) * |Φ_n n θ - Φ θ| ≤
        |Real.exp (-Φ_n n θ) - Real.exp (-Φ θ)| :=
      (mul_le_mul_of_nonneg_right hmin (abs_nonneg _)).trans h1
    rw [gibbsDensity_apply, gibbsDensity_apply, hZeq n, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hZ_pos), div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hZ_pos.le)
  have hmem_diff : ∀ n, MemLp (fun θ ↦ Φ_n n θ - Φ θ) 2 μ := fun n ↦ by
    refine MemLp.of_bound ((hΦn_cont n).sub hΦ_cont).aestronglyMeasurable |M| ?_
    filter_upwards with θ
    rw [Real.norm_eq_abs]
    have h1 := hΦn_nn n θ
    have h2 := hΦ_nn θ
    have h3 := hΦn_M n θ
    have h4 := hΦ_M θ
    have hMnn : 0 ≤ M := h2.trans h4
    rw [abs_of_nonneg hMnn, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hle_norm : ∀ n, lpNorm (fun θ ↦ Φ_n n θ - Φ θ) 2 μ ≤
      (Real.exp (-M) / gibbsPartition μ Φ)⁻¹ *
        lpNorm (fun θ ↦ gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) 2 μ := fun n ↦ by
    have hmem_d : MemLp (fun θ ↦ gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) 2 μ := by
      obtain ⟨gn, hgn⟩ := boundedContinuous_gibbsDensity μ (hΦn_cont n) (hΦn_nn n)
      obtain ⟨g0, hg0⟩ := boundedContinuous_gibbsDensity μ hΦ_cont hΦ_nn
      refine MemLp.of_bound (((gn - g0).continuous.aestronglyMeasurable).congr
        (ae_of_all _ fun θ ↦ by simp [hgn θ, hg0 θ])) ‖gn - g0‖ ?_
      filter_upwards with θ
      simpa [hgn θ, hg0 θ] using (gn - g0).norm_coe_le_norm θ
    have hsq_le : ∫ θ, (Φ_n n θ - Φ θ) ^ 2 ∂μ ≤
        ((Real.exp (-M) / gibbsPartition μ Φ)⁻¹) ^ 2 *
          ∫ θ, (gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) ^ 2 ∂μ := by
      have hint_l : Integrable (fun θ ↦ (Φ_n n θ - Φ θ) ^ 2) μ :=
        (memLp_two_iff_integrable_sq (hmem_diff n).aestronglyMeasurable).mp (hmem_diff n)
      have hint_r : Integrable (fun θ ↦ (gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ) ^ 2) μ :=
        (memLp_two_iff_integrable_sq hmem_d.aestronglyMeasurable).mp hmem_d
      rw [← integral_const_mul]
      refine integral_mono hint_l (hint_r.const_mul _) fun θ ↦ ?_
      have hdiv : |Φ_n n θ - Φ θ| ≤
          (Real.exp (-M) / gibbsPartition μ Φ)⁻¹ *
            |gibbsDensity μ (Φ_n n) θ - gibbsDensity μ Φ θ| := by
        rw [← div_eq_inv_mul, le_div_iff₀' hc_pos]
        exact hpt n θ
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiv 2
      simpa only [sq_abs, mul_pow] using hsq
    rw [lpNorm_two_eq_sqrt_integral_sq (hmem_diff n), lpNorm_two_eq_sqrt_integral_sq hmem_d]
    have hsq' := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hc_pos.le)] at hsq'
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) hle_norm ?_
  simpa only [mul_zero] using hdens_tend.const_mul (Real.exp (-M) / gibbsPartition μ Φ)⁻¹

end PosteriorToMisfit

/-! ### Continuity of the inverse prior-to-posterior map -/

section PosteriorToPrior

variable {Θ : Type*} [PseudoMetricSpace Θ] [PolishSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- Convergence of Gibbs posteriors in $W_p$ ($1 \le p < \infty$) for a fixed bounded continuous
nonnegative misfit implies convergence of the evidence constants and $W_p$-convergence of the
priors. -/
theorem tendsto_gibbsPartition_and_wassersteinEDist_prior_of_tendsto_gibbsPosterior
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) {μ : Measure Θ} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p μ) {μ_n : ℕ → Measure Θ}
    (hprob_n : ∀ n, IsProbabilityMeasure (μ_n n)) (hμn : ∀ n, TauCeti.HasFiniteMoment p (μ_n n))
    {Φ : Θ → ℝ} (hΦ_cont : Continuous Φ) (hΦ_nn : ∀ θ, 0 ≤ Φ θ)
    (hΦ_bdd : ∃ M : ℝ, ∀ θ, Φ θ ≤ M)
    (hW : Tendsto (fun n ↦ TauCeti.wassersteinEDist p (gibbsPosterior (μ_n n) Φ)
      (gibbsPosterior μ Φ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ gibbsPartition (μ_n n) Φ) atTop (𝓝 (gibbsPartition μ Φ)) ∧
      Tendsto (fun n ↦ TauCeti.wassersteinEDist p (μ_n n) μ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (TauCeti.wassersteinEDist p (μ_n n) μ).toReal) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨M, hΦ_M⟩ := hΦ_bdd
  obtain ⟨hprob, hmom⟩ :=
    isProbabilityMeasure_and_hasFiniteMoment_gibbsPosterior_of_continuous hμ hΦ_cont hΦ_nn
  have hprobn : ∀ n, IsProbabilityMeasure (gibbsPosterior (μ_n n) Φ) := fun n ↦
    @isProbabilityMeasure_and_hasFiniteMoment_gibbsPosterior_of_continuous Θ _ _ _ p (μ_n n)
      (hprob_n n) (hμn n) Φ hΦ_cont hΦ_nn |>.1
  have hZ_pos : 0 < gibbsPartition μ Φ := gibbsPartition_pos_of_isProbabilityMeasure hprob
  let _ : IsProbabilityMeasure (gibbsPosterior μ Φ) := hprob
  obtain ⟨x₀⟩ := μ.nonempty_of_neZero
  have hexp_cont : Continuous (fun θ ↦ Real.exp (Φ θ)) := Real.continuous_exp.comp hΦ_cont
  have hexp_bd : ∀ θ, ‖Real.exp (Φ θ)‖ ≤ Real.exp M * (1 + dist θ x₀ ^ (0 : ℝ)) := fun θ ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_zero, one_add_one_eq_two]
    exact (Real.exp_le_exp.mpr (hΦ_M θ)).trans (le_mul_of_one_le_right (Real.exp_pos _).le
      (by norm_num))
  have hZinv_tend : Tendsto (fun n ↦ (gibbsPartition (μ_n n) Φ)⁻¹) atTop
      (𝓝 (gibbsPartition μ Φ)⁻¹) := by
    have ht := tendsto_integral_of_tendsto_wassersteinEDist hp1 hp_top
      (Eventually.of_forall hprobn) hmom hW x₀ (q := 0) (C := Real.exp M) le_rfl
      ENNReal.toReal_nonneg hexp_cont hexp_bd
    have heq : ∀ (ν : Measure Θ) [IsProbabilityMeasure ν]
        (hνp : IsProbabilityMeasure (gibbsPosterior ν Φ)),
        ∫ θ, Real.exp (Φ θ) ∂(gibbsPosterior ν Φ) = (gibbsPartition ν Φ)⁻¹ := fun ν _ hνp ↦ by
      rw [integral_gibbsPosterior_eq hνp]
      have h1 : (fun θ ↦ gibbsDensity ν Φ θ • Real.exp (Φ θ)) =
          fun _ ↦ (gibbsPartition ν Φ)⁻¹ := by
        ext θ
        rw [gibbsDensity_apply, smul_eq_mul, mul_assoc, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, mul_one]
      rw [h1, integral_const, probReal_univ, smul_eq_mul, one_mul]
    simpa only [heq (μ_n _) (hprobn _), heq μ hprob] using ht
  have hZ_tend : Tendsto (fun n ↦ gibbsPartition (μ_n n) Φ) atTop (𝓝 (gibbsPartition μ Φ)) := by
    have ht := hZinv_tend.inv₀ (inv_ne_zero hZ_pos.ne')
    simpa only [inv_inv] using ht
  let ν : ProbabilityMeasure Θ := ⟨μ, inferInstance⟩
  let ν_n : ℕ → ProbabilityMeasure Θ := fun n ↦ ⟨μ_n n, hprob_n n⟩
  have hweak : Tendsto ν_n atTop (𝓝 ν) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    have hg_cont : Continuous (fun θ ↦ g θ * Real.exp (Φ θ)) := g.continuous.mul hexp_cont
    have hg_bd : ∀ θ, ‖g θ * Real.exp (Φ θ)‖ ≤
        (‖g‖ * Real.exp M) * (1 + dist θ x₀ ^ (0 : ℝ)) := fun θ ↦ by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_zero, one_add_one_eq_two]
      have hmul := mul_le_mul (g.norm_coe_le_norm θ) (Real.exp_le_exp.mpr (hΦ_M θ))
        (Real.exp_pos _).le (norm_nonneg _)
      exact hmul.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
    have ht := tendsto_integral_of_tendsto_wassersteinEDist hp1 hp_top
      (Eventually.of_forall hprobn) hmom hW x₀ (q := 0) (C := ‖g‖ * Real.exp M) le_rfl
      ENNReal.toReal_nonneg hg_cont hg_bd
    have hprod := hZ_tend.mul ht
    have hcongr : ∀ n, gibbsPartition (μ_n n) Φ *
        ∫ θ, g θ * Real.exp (Φ θ) ∂(gibbsPosterior (μ_n n) Φ) =
        ∫ θ, g θ ∂(ν_n n : Measure Θ) := fun n ↦
      gibbsPartition_mul_integral_mul_exp (hprobn n) g
    have hlim_eq : gibbsPartition μ Φ * ∫ θ, g θ * Real.exp (Φ θ) ∂(gibbsPosterior μ Φ) =
        ∫ θ, g θ ∂(ν : Measure Θ) :=
      gibbsPartition_mul_integral_mul_exp hprob g
    rw [hlim_eq] at hprod
    exact hprod.congr hcongr
  have hmom_tend : Tendsto (fun n ↦ ∫ θ, dist θ x₀ ^ p.toReal ∂(ν_n n : Measure Θ)) atTop
      (𝓝 (∫ θ, dist θ x₀ ^ p.toReal ∂(ν : Measure Θ))) := by
    have hf_cont : Continuous (fun θ ↦ dist θ x₀ ^ p.toReal * Real.exp (Φ θ)) :=
      ((continuous_id.dist continuous_const).rpow_const fun _ ↦
        Or.inr ENNReal.toReal_nonneg).mul hexp_cont
    have hf_bd : ∀ θ, ‖dist θ x₀ ^ p.toReal * Real.exp (Φ θ)‖ ≤
        Real.exp M * (1 + dist θ x₀ ^ p.toReal) := fun θ ↦ by
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _),
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul (Real.exp_le_exp.mpr (hΦ_M θ)) (le_add_of_nonneg_left zero_le_one)
        (Real.rpow_nonneg dist_nonneg _) (Real.exp_pos _).le
    have ht := tendsto_integral_of_tendsto_wassersteinEDist hp1 hp_top
      (Eventually.of_forall hprobn) hmom hW x₀ (q := p.toReal) (C := Real.exp M)
      ENNReal.toReal_nonneg le_rfl hf_cont hf_bd
    have hprod := hZ_tend.mul ht
    have hcongr : ∀ n, gibbsPartition (μ_n n) Φ *
        ∫ θ, dist θ x₀ ^ p.toReal * Real.exp (Φ θ) ∂(gibbsPosterior (μ_n n) Φ) =
        ∫ θ, dist θ x₀ ^ p.toReal ∂(ν_n n : Measure Θ) := fun n ↦
      gibbsPartition_mul_integral_mul_exp (hprobn n) _
    have hlim_eq : gibbsPartition μ Φ *
        ∫ θ, dist θ x₀ ^ p.toReal * Real.exp (Φ θ) ∂(gibbsPosterior μ Φ) =
        ∫ θ, dist θ x₀ ^ p.toReal ∂(ν : Measure Θ) :=
      gibbsPartition_mul_integral_mul_exp hprob _
    rw [hlim_eq] at hprod
    exact hprod.congr hcongr
  have hW_prior : Tendsto (fun n ↦ TauCeti.wassersteinEDist p (μ_n n) μ) atTop (𝓝 0) :=
    tendsto_wassersteinEDist_of_tendsto_integral_dist_rpow hp0 hp_top hweak x₀ hμ
      (Eventually.of_forall hμn) hmom_tend
  have hW_prior_toReal :
      Tendsto (fun n ↦ (TauCeti.wassersteinEDist p (μ_n n) μ).toReal) atTop (𝓝 0) := by
    have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hW_prior
    simpa only [Function.comp_def, ENNReal.toReal_zero] using ht
  exact ⟨hZ_tend, hW_prior, hW_prior_toReal⟩

end PosteriorToPrior

end Papers.arxiv_2505_23541
