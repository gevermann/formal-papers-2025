module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André F. B. Menezes, Andrew C. Parnell,
   Keefe Murphy, "Finite mixture representations of zero-and-$N$-inflated distributions for
   count-compositional data", arXiv:2501.13879 (v2), https://arxiv.org/abs/2501.13879, DOI:
   https://doi.org/10.1016/j.jmva.2025.105492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.Comp
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Papers.arxiv_2501_13879.ZanidmInference

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Log-Scale $\beta_j = \log \alpha_j$ Target, Gaussian RW--MH, and Slice Sampler

This module formalizes the log-scale reparameterization $\beta_j = \log \alpha_j$ for the
concentration parameters $\alpha_j$ under a Normal prior $\beta_j \sim \mathrm{Normal}[m_j, s_j^2]$
in Section 4.2 of `arXiv:2501.13879v2`, together with the two
general MCMC schemes considered for sampling $\pi(\beta_j)$: Gaussian random-walk
Metropolis--Hastings (`\citet{Koslovsky2023}`) and auxiliary-variable slice sampling
(`\citet{Neal2003}`), all verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13879.betaTargetKernel`,
  `Papers.arxiv_2501_13879.zanidmPosteriorBeta_eq_normalized_betaTargetKernel`,
  `Papers.arxiv_2501_13879.map_exp_normalizedDensityMeasure_betaTargetKernel`,
  `Papers.arxiv_2501_13879.integrable_betaTargetKernel`,
  `Papers.arxiv_2501_13879.isProbabilityMeasure_normalizedDensityMeasure_betaTargetKernel`, and
  `Papers.arxiv_2501_13879.betaTargetKernel_tendsto_zero` — exact log-scale full conditional
  target density $\pi(\beta_j)$, LogNormal Jacobian correspondence, integrability, normalization,
  and cocompact decay.
* `Papers.arxiv_2501_13879.gaussianRwProposalDensity`,
  `Papers.arxiv_2501_13879.betaRwMhKernel`,
  `Papers.arxiv_2501_13879.mhAcceptProb_betaRw_eq_min`,
  `Papers.arxiv_2501_13879.isMarkovKernel_betaRwMhKernel`,
  `Papers.arxiv_2501_13879.isReversible_betaRwMhKernel`, and
  `Papers.arxiv_2501_13879.invariant_betaRwMhKernel` — symmetric Gaussian random-walk
  Metropolis--Hastings kernel, acceptance ratio, detailed balance, and stationarity.
* `Papers.arxiv_2501_13879.sliceLevelSet`,
  `Papers.arxiv_2501_13879.uniformSliceKernel`,
  `Papers.arxiv_2501_13879.horizontalSliceKernel`,
  `Papers.arxiv_2501_13879.normalizedDensityMeasure_uniformMeasure_sliceLevelSet`,
  `Papers.arxiv_2501_13879.sliceKernel`,
  `Papers.arxiv_2501_13879.isReversible_sliceKernel`,
  `Papers.arxiv_2501_13879.invariant_sliceKernel`,
  `Papers.arxiv_2501_13879.exists_bounded_sliceLevelSet_betaTargetKernel`,
  `Papers.arxiv_2501_13879.exists_sliceLevelSet_pos_volume_and_bounded_betaTargetKernel`, and
  `Papers.arxiv_2501_13879.invariant_sliceKernel_betaTargetKernel` — auxiliary-variable slice
  sampling kernel, bounded-interval conditioning equivalence, detailed balance via Tonelli, joint
  non-vacuity witness, and specialization to $\pi(\beta_j)$.

## Source correspondence

* Log-scale $\beta_j = \log \alpha_j$ target, Gaussian random-walk Metropolis--Hastings, and
  Neal slice sampling: `\label{eq:target_beta_mh_ss}` (`00__main_arXiv.tex` L901–910) and
  Algorithm S.2 Step 2 (`00__main_arXiv.tex` L1635–1636).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13879

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Log-scale $\beta_j = \log \alpha_j$ full conditional target and LogNormal bridge -/

/-- Unnormalized full conditional target density $\pi(\beta_j)$ for $\beta_j = \log \alpha_j$
under a Normal prior $\beta_j \sim \mathrm{Normal}[m_j, v_j]$ (`00__main_arXiv.tex` L904–907). -/
def betaTargetKernel (m : ℝ) (v : ℝ≥0) (sumLogLam : ℝ) (t : ℕ) (β : ℝ) : ℝ :=
  (Real.Gamma (Real.exp β))⁻¹ ^ t *
    Real.exp (Real.exp β * sumLogLam + β * (v : ℝ)⁻¹ * (m - 1 / 2 * β))

/-- Definitional unfolding of `betaTargetKernel`. -/
theorem betaTargetKernel_def (m : ℝ) (v : ℝ≥0) (sumLogLam : ℝ) (t : ℕ) :
    betaTargetKernel m v sumLogLam t = fun β ↦
      (Real.Gamma (Real.exp β))⁻¹ ^ t *
        Real.exp (Real.exp β * sumLogLam + β * (v : ℝ)⁻¹ * (m - 1 / 2 * β)) :=
  (rfl)

/-- Pointwise evaluation of `betaTargetKernel`. -/
@[simp, grind =]
theorem betaTargetKernel_apply (m : ℝ) (v : ℝ≥0) (sumLogLam : ℝ) (t : ℕ) (β : ℝ) :
    betaTargetKernel m v sumLogLam t β =
      (Real.Gamma (Real.exp β))⁻¹ ^ t *
        Real.exp (Real.exp β * sumLogLam + β * (v : ℝ)⁻¹ * (m - 1 / 2 * β)) :=
  (rfl)

/-- `betaTargetKernel` is strictly positive everywhere on $\mathbb{R}$. -/
theorem betaTargetKernel_pos (m : ℝ) (v : ℝ≥0) (sumLogLam : ℝ) (t : ℕ) (β : ℝ) :
    0 < betaTargetKernel m v sumLogLam t β :=
  mul_pos (pow_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (Real.exp_pos β))) t) (Real.exp_pos _)

/-- `betaTargetKernel` is nonnegative everywhere on $\mathbb{R}$. -/
theorem betaTargetKernel_nonneg (m : ℝ) (v : ℝ≥0) (sumLogLam : ℝ) (t : ℕ) (β : ℝ) :
    0 ≤ betaTargetKernel m v sumLogLam t β :=
  (betaTargetKernel_pos m v sumLogLam t β).le

/-- Continuity of `betaTargetKernel` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_betaTargetKernel (m : ℝ) (v : ℝ≥0) (sumLogLam : ℝ) (t : ℕ) :
    Continuous (betaTargetKernel m v sumLogLam t) := by
  have hGamma : Continuous (fun β : ℝ ↦ Real.Gamma (Real.exp β)) := by
    rw [continuous_iff_continuousAt]
    intro β
    have hdiff : DifferentiableAt ℝ Real.Gamma (Real.exp β) :=
      Real.differentiableAt_Gamma fun k ↦ by
        have hexp : 0 < Real.exp β := Real.exp_pos β
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
    exact hdiff.continuousAt.comp Real.continuous_exp.continuousAt
  refine ((hGamma.inv₀ fun β ↦ (Real.Gamma_pos_of_pos (Real.exp_pos β)).ne').pow t).mul ?_
  fun_prop

/-- Borel measurability of `betaTargetKernel`. -/
@[fun_prop]
theorem measurable_betaTargetKernel (m : ℝ) (v : ℝ≥0) (sumLogLam : ℝ) (t : ℕ) :
    Measurable (betaTargetKernel m v sumLogLam t) :=
  (continuous_betaTargetKernel m v sumLogLam t).measurable

/-- Product of the $\mathrm{Normal}[m, v]$ prior density and the $\beta$-space likelihood equals a
positive constant multiple of `betaTargetKernel m v sumLogLam t`. -/
theorem betaTargetKernel_eq_gaussianPDFReal_mul (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (sumLogLam : ℝ) (t : ℕ) (β : ℝ) :
    gaussianPDFReal m v β *
        ((Real.Gamma (Real.exp β))⁻¹ ^ t * Real.exp (Real.exp β * sumLogLam)) =
      ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-m ^ 2 / (2 * (v : ℝ)))) *
        betaTargetKernel m v sumLogLam t β := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [gaussianPDFReal_def, betaTargetKernel_apply]
  have hexp_eq : -(β - m) ^ 2 / (2 * (v : ℝ)) + Real.exp β * sumLogLam =
      -m ^ 2 / (2 * (v : ℝ)) +
        (Real.exp β * sumLogLam + β * (v : ℝ)⁻¹ * (m - 1 / 2 * β)) := by
    field_simp [hv_pos.ne']; ring
  calc (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(β - m) ^ 2 / (2 * (v : ℝ))) *
        ((Real.Gamma (Real.exp β))⁻¹ ^ t * Real.exp (Real.exp β * sumLogLam))
      = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (Real.Gamma (Real.exp β))⁻¹ ^ t *
          (Real.exp (-(β - m) ^ 2 / (2 * (v : ℝ))) * Real.exp (Real.exp β * sumLogLam)) := by
          ring
    _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (Real.Gamma (Real.exp β))⁻¹ ^ t *
          Real.exp (-(β - m) ^ 2 / (2 * (v : ℝ)) + Real.exp β * sumLogLam) := by
          rw [← Real.exp_add]
    _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (Real.Gamma (Real.exp β))⁻¹ ^ t *
          Real.exp (-m ^ 2 / (2 * (v : ℝ)) +
            (Real.exp β * sumLogLam + β * (v : ℝ)⁻¹ * (m - 1 / 2 * β))) := by
          rw [hexp_eq]
    _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (Real.Gamma (Real.exp β))⁻¹ ^ t *
          (Real.exp (-m ^ 2 / (2 * (v : ℝ))) *
            Real.exp (Real.exp β * sumLogLam + β * (v : ℝ)⁻¹ * (m - 1 / 2 * β))) := by
          rw [Real.exp_add]
    _ = ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-m ^ 2 / (2 * (v : ℝ)))) *
          ((Real.Gamma (Real.exp β))⁻¹ ^ t *
            Real.exp (Real.exp β * sumLogLam + β * (v : ℝ)⁻¹ * (m - 1 / 2 * β))) := by
          ring

/-- Prior--likelihood identification for $\beta_j = \log \alpha_j$:
normalizing the likelihood against $\mathrm{Normal}[m, v]$ coincides with normalizing
`betaTargetKernel m v sumLogLam t` against Lebesgue measure on $\mathbb{R}$. -/
theorem zanidmPosteriorBeta_eq_normalized_betaTargetKernel (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (sumLogLam : ℝ) (t : ℕ) :
    normalizedDensityMeasure (gaussianReal m v)
        (fun β ↦ ENNReal.ofReal
          ((Real.Gamma (Real.exp β))⁻¹ ^ t * Real.exp (Real.exp β * sumLogLam))) =
      normalizedDensityMeasure volume
        (fun β ↦ ENNReal.ofReal (betaTargetKernel m v sumLogLam t β)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let K : ℝ := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-m ^ 2 / (2 * (v : ℝ)))
  have hK_pos : 0 < K := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  let q : ℝ → ℝ≥0∞ := fun β ↦ ENNReal.ofReal (betaTargetKernel m v sumLogLam t β)
  have hq_meas : Measurable q := ENNReal.measurable_ofReal.comp
    (measurable_betaTargetKernel m v sumLogLam t)
  have hp_meas : Measurable (fun β ↦ ENNReal.ofReal
      ((Real.Gamma (Real.exp β))⁻¹ ^ t * Real.exp (Real.exp β * sumLogLam))) := by
    have hG : Measurable (fun β : ℝ ↦ Real.Gamma (Real.exp β)) :=
      Real.measurable_Gamma.comp Real.continuous_exp.measurable
    exact ENNReal.measurable_ofReal.comp
      (((hG.inv).pow_const t).mul ((Real.continuous_exp.measurable.mul_const _).exp))
  rw [gaussianReal_of_var_ne_zero m hv, normalizedDensityMeasure_def,
    normalizedDensityMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF m v) hp_meas,
    ← withDensity_mul _ (measurable_gaussianPDF m v) hp_meas]
  have hfn : (gaussianPDF m v * fun β ↦ ENNReal.ofReal
        ((Real.Gamma (Real.exp β))⁻¹ ^ t * Real.exp (Real.exp β * sumLogLam))) =
      fun β ↦ ENNReal.ofReal K * q β := by
    ext β
    dsimp only [Pi.mul_apply]
    have hl_nn : 0 ≤ (Real.Gamma (Real.exp β))⁻¹ ^ t * Real.exp (Real.exp β * sumLogLam) :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (Real.exp_pos β)).le) t)
        (Real.exp_pos _).le
    rw [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m v β),
      betaTargetKernel_eq_gaussianPDFReal_mul m hv sumLogLam t β, ENNReal.ofReal_mul hK_pos.le]
  have hsmul : (fun β ↦ ENNReal.ofReal K * q β) = ENNReal.ofReal K • q := rfl
  rw [hfn, lintegral_const_mul _ hq_meas, hsmul, withDensity_smul _ hq_meas,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hK_pos).ne') (Or.inl ENNReal.ofReal_ne_top),
    smul_smul, mul_comm ((ENNReal.ofReal K)⁻¹), mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hK_pos).ne' ENNReal.ofReal_ne_top, mul_one]

/-- Pushing forward a normalized density measure under `Real.exp` sends the $\beta$-posterior under
`gaussianReal m v` to the $\alpha$-posterior under `logNormalMeasure m v`. -/
theorem map_exp_normalizedDensityMeasure_eq_logNormal (m : ℝ) (v : ℝ≥0) {L : ℝ → ℝ}
    (hL : Measurable L) :
    (normalizedDensityMeasure (gaussianReal m v) (fun β ↦ ENNReal.ofReal (L (Real.exp β)))).map
        Real.exp =
      normalizedDensityMeasure (logNormalMeasure m v) (fun α ↦ ENNReal.ofReal (L α)) := by
  let p : ℝ → ℝ≥0∞ := fun α ↦ ENNReal.ofReal (L α)
  have hp : Measurable p := ENNReal.measurable_ofReal.comp hL
  have hexp : Measurable Real.exp := Real.continuous_exp.measurable
  have hZ : ∫⁻ β, p (Real.exp β) ∂(gaussianReal m v) = ∫⁻ α, p α ∂(logNormalMeasure m v) := by
    rw [logNormalMeasure_map_exp, lintegral_map hp hexp]
  ext s hs
  rw [Measure.map_apply hexp hs, normalizedDensityMeasure_apply _ _ (hs.preimage hexp),
    normalizedDensityMeasure_apply _ _ hs, hZ]
  congr 1
  rw [← lintegral_indicator (hs.preimage hexp), logNormalMeasure_map_exp,
    ← lintegral_indicator hs, lintegral_map (hp.indicator hs) hexp]
  rfl

/-- Pushing forward the normalized `betaTargetKernel` law by $\alpha = e^\beta$ gives the
$\alpha$-posterior under the induced prior $\alpha \sim \mathrm{LogNormal}[m, v]$. -/
theorem map_exp_normalizedDensityMeasure_betaTargetKernel (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (sumLogLam : ℝ) (t : ℕ) :
    (normalizedDensityMeasure volume
        (fun β ↦ ENNReal.ofReal (betaTargetKernel m v sumLogLam t β))).map Real.exp =
      normalizedDensityMeasure (logNormalMeasure m v)
        (fun α ↦ ENNReal.ofReal ((Real.Gamma α)⁻¹ ^ t * Real.exp (α * sumLogLam))) := by
  have hL : Measurable (fun α : ℝ ↦ (Real.Gamma α)⁻¹ ^ t * Real.exp (α * sumLogLam)) :=
    ((Real.measurable_Gamma.inv).pow_const t).mul ((measurable_id.mul_const _).exp)
  rw [← zanidmPosteriorBeta_eq_normalized_betaTargetKernel m hv sumLogLam t]
  exact map_exp_normalizedDensityMeasure_eq_logNormal m v hL

/-- Explicit Lebesgue-density form on $(0, \infty)$ for the $\mathrm{LogNormal}[m, v]$-induced
posterior of $\alpha_j$, displaying the change-of-variables Jacobian $\alpha^{-1}$ against
`betaTargetKernel m v sumLogLam t (Real.log α)`. -/
theorem normalizedDensityMeasure_logNormal_eq_jacobian (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (sumLogLam : ℝ) (t : ℕ) :
    normalizedDensityMeasure (logNormalMeasure m v)
        (fun α ↦ ENNReal.ofReal ((Real.Gamma α)⁻¹ ^ t * Real.exp (α * sumLogLam))) =
      normalizedDensityMeasure volume
        (fun α ↦ ENNReal.ofReal (if 0 < α then
          α⁻¹ * betaTargetKernel m v sumLogLam t (Real.log α) else 0)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let K : ℝ := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-m ^ 2 / (2 * (v : ℝ)))
  have hK_pos : 0 < K := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  let q : ℝ → ℝ≥0∞ := fun α ↦
    ENNReal.ofReal (if 0 < α then α⁻¹ * betaTargetKernel m v sumLogLam t (Real.log α) else 0)
  have hq_meas : Measurable q := by
    have hinner : Measurable (fun α : ℝ ↦
        α⁻¹ * betaTargetKernel m v sumLogLam t (Real.log α)) :=
      measurable_id.inv.mul ((measurable_betaTargetKernel m v sumLogLam t).comp Real.measurable_log)
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite measurableSet_Ioi hinner measurable_const)
  have hp_meas : Measurable (fun α : ℝ ↦
      ENNReal.ofReal ((Real.Gamma α)⁻¹ ^ t * Real.exp (α * sumLogLam))) :=
    ENNReal.measurable_ofReal.comp
      (((Real.measurable_Gamma.inv).pow_const t).mul ((measurable_id.mul_const _).exp))
  rw [logNormalMeasure_eq_withDensity m hv, normalizedDensityMeasure_def,
    normalizedDensityMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_logNormalPDF m v) hp_meas,
    ← withDensity_mul _ (measurable_logNormalPDF m v) hp_meas]
  have hfn : (logNormalPDF m v * fun α ↦
        ENNReal.ofReal ((Real.Gamma α)⁻¹ ^ t * Real.exp (α * sumLogLam))) =
      fun α ↦ ENNReal.ofReal K * q α := by
    ext α
    dsimp only [Pi.mul_apply]
    by_cases hα : 0 < α
    · have hl_nn : 0 ≤ (Real.Gamma α)⁻¹ ^ t * Real.exp (α * sumLogLam) :=
        mul_nonneg (pow_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hα).le) t) (Real.exp_pos _).le
      have hG := betaTargetKernel_eq_gaussianPDFReal_mul m hv sumLogLam t (Real.log α)
      rw [Real.exp_log hα] at hG
      have hreal : α⁻¹ * gaussianPDFReal m v (Real.log α) *
            ((Real.Gamma α)⁻¹ ^ t * Real.exp (α * sumLogLam)) =
          K * (α⁻¹ * betaTargetKernel m v sumLogLam t (Real.log α)) := by
        calc α⁻¹ * gaussianPDFReal m v (Real.log α) *
              ((Real.Gamma α)⁻¹ ^ t * Real.exp (α * sumLogLam))
            = α⁻¹ * (gaussianPDFReal m v (Real.log α) *
                ((Real.Gamma α)⁻¹ ^ t * Real.exp (α * sumLogLam))) := by ring
          _ = α⁻¹ * (K * betaTargetKernel m v sumLogLam t (Real.log α)) := by rw [hG]
          _ = K * (α⁻¹ * betaTargetKernel m v sumLogLam t (Real.log α)) := by ring
      rw [logNormalPDF_eq_ofReal, logNormalPDFReal_eq_gaussianPDFReal hα m v,
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hα.le) (gaussianPDFReal_nonneg m v _)),
        hreal, ENNReal.ofReal_mul hK_pos.le]
      simp [q, hα]
    · have hle : α ≤ 0 := not_lt.mp hα
      rw [logNormalPDF_of_nonpos hle, zero_mul]
      simp [q, hα]
  have hsmul : (fun α ↦ ENNReal.ofReal K * q α) = ENNReal.ofReal K • q := rfl
  rw [hfn, lintegral_const_mul _ hq_meas, hsmul, withDensity_smul _ hq_meas,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hK_pos).ne') (Or.inl ENNReal.ofReal_ne_top),
    smul_smul, mul_comm ((ENNReal.ofReal K)⁻¹), mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hK_pos).ne' ENNReal.ofReal_ne_top, mul_one]

/-- When all latent indicators are inactive (`activeCountStat z j = 0`), the sufficient statistic
`activeLogLamSum lam j` vanishes under `λ_{ij} = 0 ↔ z_{ij} = false`. -/
theorem activeLogLamSum_eq_zero_of_activeCountStat_zero {n d : ℕ} (lam : Fin n → Fin d → ℝ)
    (z : Fin n → Fin d → Bool) {j : Fin d} (hz : ∀ i, lam i j = 0 ↔ z i j = false)
    (ht0 : activeCountStat z j = 0) : activeLogLamSum lam j = 0 := by
  have hall_false : ∀ i : Fin n, z i j = false := fun i ↦ by
    by_contra hnf
    have hzt : z i j = true := Bool.eq_true_of_not_eq_false hnf
    have hpos : 0 < activeCountStat z j := by
      rw [activeCountStat_def]
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, Finset.mem_univ i, by simp [hzt]⟩
    omega
  rw [activeLogLamSum_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h0 : lam i j = 0 := (hz i).mpr (hall_false i)
  simp [h0]

/-- Domination of `betaTargetKernel m v sumLogLam t` by a constant multiple of
`gaussianPDFReal m v` whenever `v ≠ 0` and either `1 ≤ t` or `sumLogLam ≤ 0`. -/
theorem betaTargetKernel_le_const_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (sumLogLam : ℝ) {t : ℕ} (ht : 1 ≤ t ∨ sumLogLam ≤ 0) :
    ∃ M > 0, ∀ β : ℝ, betaTargetKernel m v sumLogLam t β ≤ M * gaussianPDFReal m v β := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let K : ℝ := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-m ^ 2 / (2 * (v : ℝ)))
  have hK_pos : 0 < K := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  have hunif : ∃ B > 0, ∀ β : ℝ,
      (Real.Gamma (Real.exp β))⁻¹ ^ t * Real.exp (Real.exp β * sumLogLam) ≤ B := by
    rcases ht with ht1 | hle0
    · let M : ℝ := max 0 sumLogLam
      have hM : 0 ≤ M := le_max_left 0 sumLogLam
      obtain ⟨C, hC, hinv⟩ := inv_Gamma_le_mul_exp_neg hM
      refine ⟨C ^ t, pow_pos hC t, fun β ↦ ?_⟩
      have hexp_pos : 0 < Real.exp β := Real.exp_pos β
      have hGinv :
          (Real.Gamma (Real.exp β))⁻¹ ^ t ≤ C ^ t * Real.exp (-((t : ℝ) * M * Real.exp β)) := by
        have hpow := pow_le_pow_left₀ (inv_nonneg.mpr (Real.Gamma_pos_of_pos hexp_pos).le)
          (hinv hexp_pos) t
        rw [mul_pow, ← Real.exp_nat_mul] at hpow
        refine hpow.trans_eq ?_
        congr 2; ring
      have hS_le : Real.exp (Real.exp β * sumLogLam) ≤ Real.exp (M * Real.exp β) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [le_max_right 0 sumLogLam, hexp_pos]
      have hsum_le : -((t : ℝ) * M * Real.exp β) + M * Real.exp β ≤ 0 := by
        have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht1
        have hMexp : 0 ≤ M * Real.exp β := mul_nonneg hM hexp_pos.le
        nlinarith
      calc (Real.Gamma (Real.exp β))⁻¹ ^ t * Real.exp (Real.exp β * sumLogLam)
          ≤ (C ^ t * Real.exp (-((t : ℝ) * M * Real.exp β))) * Real.exp (M * Real.exp β) :=
            mul_le_mul hGinv hS_le (Real.exp_pos _).le
              (mul_nonneg (pow_nonneg hC.le t) (Real.exp_pos _).le)
        _ = C ^ t * Real.exp (-((t : ℝ) * M * Real.exp β) + M * Real.exp β) := by
            rw [mul_assoc, ← Real.exp_add]
        _ ≤ C ^ t * Real.exp 0 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) (pow_nonneg hC.le t)
        _ = C ^ t := by simp
    · rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · refine ⟨1, one_pos, fun β ↦ ?_⟩
        rw [pow_zero, one_mul, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos β).le hle0)
      · obtain ⟨x_min, hx_mem, hx_min⟩ := Real.exists_isMinOn_Gamma_Ioi
        have hxg : 0 < Real.Gamma x_min := Real.Gamma_pos_of_pos (lt_trans zero_lt_one hx_mem.1)
        refine ⟨(Real.Gamma x_min)⁻¹ ^ t, pow_pos (inv_pos.mpr hxg) t, fun β ↦ ?_⟩
        have hexp_pos : 0 < Real.exp β := Real.exp_pos β
        have hG : (Real.Gamma (Real.exp β))⁻¹ ^ t ≤ (Real.Gamma x_min)⁻¹ ^ t :=
          pow_le_pow_left₀ (inv_nonneg.mpr (Real.Gamma_pos_of_pos hexp_pos).le)
            (inv_anti₀ hxg (hx_min hexp_pos)) t
        have hE : Real.exp (Real.exp β * sumLogLam) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hle0)
        simpa only [mul_one] using mul_le_mul hG hE (Real.exp_pos _).le
          (pow_nonneg (inv_nonneg.mpr hxg.le) t)
  obtain ⟨B, hB, hB_le⟩ := hunif
  refine ⟨B / K, div_pos hB hK_pos, fun β ↦ ?_⟩
  have hlink := betaTargetKernel_eq_gaussianPDFReal_mul m hv sumLogLam t β
  change gaussianPDFReal m v β *
      ((Real.Gamma (Real.exp β))⁻¹ ^ t * Real.exp (Real.exp β * sumLogLam)) =
    K * betaTargetKernel m v sumLogLam t β at hlink
  have h1 : K * betaTargetKernel m v sumLogLam t β ≤ gaussianPDFReal m v β * B := by
    rw [← hlink]
    exact mul_le_mul_of_nonneg_left (hB_le β) (gaussianPDFReal_nonneg m v β)
  rw [div_mul_eq_mul_div, le_div_iff₀ hK_pos]
  linarith [mul_comm K (betaTargetKernel m v sumLogLam t β), mul_comm (gaussianPDFReal m v β) B]

/-- Lebesgue integrability of `betaTargetKernel m v sumLogLam t` on $\mathbb{R}$ whenever `v ≠ 0`
and `1 ≤ t ∨ sumLogLam ≤ 0`. -/
theorem integrable_betaTargetKernel (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (sumLogLam : ℝ) {t : ℕ}
    (ht : 1 ≤ t ∨ sumLogLam ≤ 0) :
    Integrable (betaTargetKernel m v sumLogLam t) volume := by
  obtain ⟨M, _, hM_le⟩ := betaTargetKernel_le_const_mul_gaussianPDFReal m hv sumLogLam ht
  refine Integrable.mono' ((integrable_gaussianPDFReal m v).const_mul M)
    (measurable_betaTargetKernel m v sumLogLam t).aestronglyMeasurable (ae_of_all _ fun β ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (betaTargetKernel_nonneg m v sumLogLam t β)]
  exact hM_le β

/-- Normalization of `betaTargetKernel m v sumLogLam t` against Lebesgue measure yields a genuine
probability measure on $\mathbb{R}$ whenever `v ≠ 0` and `1 ≤ t ∨ sumLogLam ≤ 0`. -/
theorem isProbabilityMeasure_normalizedDensityMeasure_betaTargetKernel (m : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (sumLogLam : ℝ) {t : ℕ} (ht : 1 ≤ t ∨ sumLogLam ≤ 0) :
    IsProbabilityMeasure
      (normalizedDensityMeasure volume
        (fun β ↦ ENNReal.ofReal (betaTargetKernel m v sumLogLam t β))) := by
  have hint := integrable_betaTargetKernel m hv sumLogLam ht
  have hlt : ∫⁻ β, ENNReal.ofReal (betaTargetKernel m v sumLogLam t β) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (betaTargetKernel_nonneg m v sumLogLam t))]
    exact ENNReal.ofReal_lt_top
  obtain ⟨β₀, hβ₀_mem, hβ₀_min⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (⟨(0 : ℝ), by norm_num, by norm_num⟩) (continuous_betaTargetKernel m v sumLogLam t).continuousOn
  have hc₀ : 0 < betaTargetKernel m v sumLogLam t β₀ :=
    betaTargetKernel_pos m v sumLogLam t β₀
  have hpos : 0 < ∫⁻ β, ENNReal.ofReal (betaTargetKernel m v sumLogLam t β) := by
    have hlow :
        0 < ∫⁻ _β in Icc (0 : ℝ) 1, ENNReal.ofReal (betaTargetKernel m v sumLogLam t β₀) := by
      rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
      exact ENNReal.ofReal_pos.mpr hc₀
    exact hlow.trans_le ((setLIntegral_mono' measurableSet_Icc fun β hβ ↦
      ENNReal.ofReal_le_ofReal (hβ₀_min hβ)).trans (setLIntegral_le_lintegral _ _))
  exact isProbabilityMeasure_normalizedDensityMeasure hpos hlt.ne

/-- Vanishing at $\pm\infty$ (`cocompact ℝ`) of `betaTargetKernel m v sumLogLam t` whenever `v ≠ 0`
and `1 ≤ t ∨ sumLogLam ≤ 0`. -/
theorem betaTargetKernel_tendsto_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (sumLogLam : ℝ) {t : ℕ}
    (ht : 1 ≤ t ∨ sumLogLam ≤ 0) :
    Tendsto (betaTargetKernel m v sumLogLam t) (cocompact ℝ) (𝓝 0) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  obtain ⟨M, _, hM_le⟩ := betaTargetKernel_le_const_mul_gaussianPDFReal m hv sumLogLam ht
  have hnorm : Tendsto (fun β : ℝ ↦ ‖β - m‖) (cocompact ℝ) atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop (b + ‖m‖)] with
      β hβ
    have htri : ‖β‖ ≤ ‖β - m‖ + ‖m‖ := by
      simpa only [sub_add_cancel] using norm_add_le (β - m) m
    linarith
  have hsq : Tendsto (fun β : ℝ ↦ (β - m) ^ 2) (cocompact ℝ) atTop := by
    have hpow := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hnorm
    refine hpow.congr fun β ↦ ?_
    simp [Real.norm_eq_abs]
  have hexp_arg : Tendsto (fun β : ℝ ↦ -(β - m) ^ 2 / (2 * (v : ℝ))) (cocompact ℝ) atBot := by
    have hid : (fun β : ℝ ↦ -(β - m) ^ 2 / (2 * (v : ℝ))) =
        fun β ↦ -((β - m) ^ 2 * (2 * (v : ℝ))⁻¹) := by
      ext β; rw [neg_div, div_eq_mul_inv]
    rw [hid]
    exact tendsto_neg_atTop_atBot.comp (hsq.atTop_mul_const (by positivity))
  have hg_zero : Tendsto (fun β : ℝ ↦ M * gaussianPDFReal m v β) (cocompact ℝ) (𝓝 0) := by
    have h0 := Real.tendsto_exp_atBot.comp hexp_arg
    have h1 := h0.const_mul (M * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹)
    simpa only [mul_zero, gaussianPDFReal_def, Function.comp_apply, mul_assoc] using h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_zero
    (betaTargetKernel_nonneg m v sumLogLam t) hM_le

/-! ### Gaussian random-walk Metropolis--Hastings sampler for $\beta_j$ -/

/-- Symmetric Gaussian random-walk proposal transition density
$q(\beta, \beta') = \varphi(\beta'; \beta, v_{\mathrm{prop}})$ (`00__main_arXiv.tex` L908–909,
`\citet{Koslovsky2023}`). -/
def gaussianRwProposalDensity (vProp : ℝ≥0) (β β' : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianPDFReal β vProp β')

/-- Definitional unfolding of `gaussianRwProposalDensity`. -/
theorem gaussianRwProposalDensity_def (vProp : ℝ≥0) (β β' : ℝ) :
    gaussianRwProposalDensity vProp β β' = ENNReal.ofReal (gaussianPDFReal β vProp β') :=
  (rfl)

/-- Symmetry of the Gaussian random-walk proposal density: $q(\beta, \beta') = q(\beta', \beta)$. -/
theorem gaussianRwProposalDensity_symm (vProp : ℝ≥0) (β β' : ℝ) :
    gaussianRwProposalDensity vProp β β' = gaussianRwProposalDensity vProp β' β := by
  simp only [gaussianRwProposalDensity_def, gaussianPDFReal_def]
  congr 2
  ring_nf

/-- Joint measurability of `gaussianRwProposalDensity vProp`. -/
@[fun_prop]
theorem measurable_uncurry_gaussianRwProposalDensity (vProp : ℝ≥0) :
    Measurable (Function.uncurry (gaussianRwProposalDensity vProp)) := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 vProp p.2) :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact ENNReal.measurable_ofReal.comp hm

/-- Markov normalization of `gaussianRwProposalDensity vProp β` whenever `vProp ≠ 0`. -/
theorem lintegral_gaussianRwProposalDensity {vProp : ℝ≥0} (hvProp : vProp ≠ 0) (β : ℝ) :
    ∫⁻ β', gaussianRwProposalDensity vProp β β' = 1 := by
  simpa only [gaussianRwProposalDensity_def] using lintegral_gaussianPDFReal_eq_one β hvProp

/-- The proposal kernel induced by `gaussianRwProposalDensity vProp` at state $\beta$ equals
`gaussianReal β vProp` whenever `vProp ≠ 0`. -/
theorem proposalDensityKernel_gaussianRw_apply {vProp : ℝ≥0} (hvProp : vProp ≠ 0) (β : ℝ) :
    proposalDensityKernel volume (gaussianRwProposalDensity vProp) β = gaussianReal β vProp := by
  rw [proposalDensityKernel_apply volume (measurable_uncurry_gaussianRwProposalDensity vProp) β,
    gaussianReal_of_var_ne_zero β hvProp]
  rfl

/-- Gaussian random-walk Metropolis--Hastings transition kernel for the log-scale $\beta_j$ target
`betaTargetKernel m v sumLogLam t`. -/
def betaRwMhKernel (m : ℝ) (v vProp : ℝ≥0) (sumLogLam : ℝ) (t : ℕ) : Kernel ℝ ℝ :=
  mhKernel volume (fun β ↦ ENNReal.ofReal (betaTargetKernel m v sumLogLam t β))
    (gaussianRwProposalDensity vProp)

/-- Definitional unfolding of `betaRwMhKernel`. -/
theorem betaRwMhKernel_def (m : ℝ) (v vProp : ℝ≥0) (sumLogLam : ℝ) (t : ℕ) :
    betaRwMhKernel m v vProp sumLogLam t =
      mhKernel volume (fun β ↦ ENNReal.ofReal (betaTargetKernel m v sumLogLam t β))
        (gaussianRwProposalDensity vProp) :=
  (rfl)

/-- By symmetry of the Gaussian random-walk proposal, the Metropolis--Hastings acceptance
probability reduces to `targetRatioAcceptProb` whenever `vProp ≠ 0`. -/
theorem mhAcceptProb_betaRw_eq_targetRatio (m : ℝ) (v : ℝ≥0) {vProp : ℝ≥0} (hvProp : vProp ≠ 0)
    (sumLogLam : ℝ) (t : ℕ) (β β' : ℝ) :
    mhAcceptProb (fun x ↦ ENNReal.ofReal (betaTargetKernel m v sumLogLam t x))
        (gaussianRwProposalDensity vProp) β β' =
      targetRatioAcceptProb (fun x ↦ ENNReal.ofReal (betaTargetKernel m v sumLogLam t x)) β β' :=
  mhAcceptProb_eq_targetRatioAcceptProb_of_symm (gaussianRwProposalDensity_symm vProp β β')
    (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos β vProp β' hvProp)) ENNReal.ofReal_ne_top

/-- Explicit target-ratio acceptance probability $\min\{1, \pi(\beta') / \pi(\beta)\}$ for the
Gaussian random-walk Metropolis--Hastings sampler whenever `vProp ≠ 0`. -/
theorem mhAcceptProb_betaRw_eq_min (m : ℝ) (v : ℝ≥0) {vProp : ℝ≥0} (hvProp : vProp ≠ 0)
    (sumLogLam : ℝ) (t : ℕ) (β β' : ℝ) :
    mhAcceptProb (fun x ↦ ENNReal.ofReal (betaTargetKernel m v sumLogLam t x))
        (gaussianRwProposalDensity vProp) β β' =
      ENNReal.ofReal
        (min 1 (betaTargetKernel m v sumLogLam t β' / betaTargetKernel m v sumLogLam t β)) := by
  have hβ_pos : 0 < betaTargetKernel m v sumLogLam t β :=
    betaTargetKernel_pos m v sumLogLam t β
  have hβ'_nn : 0 ≤ betaTargetKernel m v sumLogLam t β' :=
    betaTargetKernel_nonneg m v sumLogLam t β'
  have hne : ENNReal.ofReal (betaTargetKernel m v sumLogLam t β) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hβ_pos).ne'
  rw [mhAcceptProb_betaRw_eq_targetRatio m v hvProp sumLogLam t β β',
    targetRatioAcceptProb_of_ne_zero
      (π := fun x ↦ ENNReal.ofReal (betaTargetKernel m v sumLogLam t x)) hne,
    ← ENNReal.ofReal_div_of_pos hβ_pos, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]

/-- Real-valued Gaussian random-walk acceptance probability
$\min\{1, \pi(\beta') / \pi(\beta)\}$. -/
theorem toReal_mhAcceptProb_betaRw (m : ℝ) (v : ℝ≥0) {vProp : ℝ≥0} (hvProp : vProp ≠ 0)
    (sumLogLam : ℝ) (t : ℕ) (β β' : ℝ) :
    (mhAcceptProb (fun x ↦ ENNReal.ofReal (betaTargetKernel m v sumLogLam t x))
        (gaussianRwProposalDensity vProp) β β').toReal =
      min 1 (betaTargetKernel m v sumLogLam t β' / betaTargetKernel m v sumLogLam t β) := by
  rw [mhAcceptProb_betaRw_eq_min m v hvProp sumLogLam t β β', ENNReal.toReal_ofReal]
  exact le_min zero_le_one
    (div_nonneg (betaTargetKernel_nonneg m v sumLogLam t β')
      (betaTargetKernel_nonneg m v sumLogLam t β))

/-- Kernel-level equality between `betaRwMhKernel` and the symmetric accept--reject kernel driven by
`targetRatioAcceptProb`. -/
theorem betaRwMhKernel_eq_acceptRejectKernel_targetRatio (m : ℝ) (v vProp : ℝ≥0) (sumLogLam : ℝ)
    (t : ℕ) :
    betaRwMhKernel m v vProp sumLogLam t =
      acceptRejectKernel (proposalDensityKernel volume (gaussianRwProposalDensity vProp))
        (targetRatioAcceptProb (fun x ↦ ENNReal.ofReal (betaTargetKernel m v sumLogLam t x))) :=
  mhKernel_eq_acceptRejectKernel_of_symm volume
    (ENNReal.measurable_ofReal.comp (measurable_betaTargetKernel m v sumLogLam t))
    (measurable_uncurry_gaussianRwProposalDensity vProp)
    (gaussianRwProposalDensity_symm vProp) (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- `betaRwMhKernel` is a Markov kernel whenever the random-walk proposal variance `vProp ≠ 0`. -/
theorem isMarkovKernel_betaRwMhKernel (m : ℝ) (v : ℝ≥0) {vProp : ℝ≥0} (hvProp : vProp ≠ 0)
    (sumLogLam : ℝ) (t : ℕ) :
    IsMarkovKernel (betaRwMhKernel m v vProp sumLogLam t) :=
  isMarkovKernel_mhKernel volume
    (ENNReal.measurable_ofReal.comp (measurable_betaTargetKernel m v sumLogLam t))
    (measurable_uncurry_gaussianRwProposalDensity vProp)
    (lintegral_gaussianRwProposalDensity hvProp)

/-- Detailed balance (`Kernel.IsReversible`) of `betaRwMhKernel` with respect to the normalized
log-scale target posterior measure. -/
theorem isReversible_betaRwMhKernel (m : ℝ) (v vProp : ℝ≥0) (sumLogLam : ℝ) (t : ℕ) :
    (betaRwMhKernel m v vProp sumLogLam t).IsReversible
      (normalizedDensityMeasure volume
        (fun β ↦ ENNReal.ofReal (betaTargetKernel m v sumLogLam t β))) :=
  isReversible_mhKernel_normalizedDensityMeasure volume
    (ENNReal.measurable_ofReal.comp (measurable_betaTargetKernel m v sumLogLam t))
    (measurable_uncurry_gaussianRwProposalDensity vProp)
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Stationarity (`Kernel.Invariant`) of the normalized log-scale target posterior measure under
`betaRwMhKernel` whenever `vProp ≠ 0`. -/
theorem invariant_betaRwMhKernel (m : ℝ) (v : ℝ≥0) {vProp : ℝ≥0} (hvProp : vProp ≠ 0)
    (sumLogLam : ℝ) (t : ℕ) :
    (betaRwMhKernel m v vProp sumLogLam t).Invariant
      (normalizedDensityMeasure volume
        (fun β ↦ ENNReal.ofReal (betaTargetKernel m v sumLogLam t β))) :=
  invariant_mhKernel_normalizedDensityMeasure volume
    (ENNReal.measurable_ofReal.comp (measurable_betaTargetKernel m v sumLogLam t))
    (measurable_uncurry_gaussianRwProposalDensity vProp)
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (lintegral_gaussianRwProposalDensity hvProp)

/-! ### Auxiliary-variable slice sampler (`Neal 2003`) and specialization to $\beta_j$ -/

/-- The horizontal slice level set $S(y) = \{x \in \mathbb{R} : y < f(x)\}$ at height $y \in
\mathbb{R}$. -/
def sliceLevelSet (f : ℝ → ℝ) (y : ℝ) : Set ℝ :=
  {x : ℝ | y < f x}

/-- Definitional unfolding of `sliceLevelSet`. -/
theorem sliceLevelSet_def (f : ℝ → ℝ) (y : ℝ) :
    sliceLevelSet f y = {x : ℝ | y < f x} := (rfl)

/-- Membership criterion for `sliceLevelSet`. -/
@[simp, grind =]
theorem mem_sliceLevelSet_iff (f : ℝ → ℝ) (y x : ℝ) :
    x ∈ sliceLevelSet f y ↔ y < f x := Iff.rfl

/-- `sliceLevelSet f y` is open whenever `f` is continuous. -/
theorem isOpen_sliceLevelSet {f : ℝ → ℝ} (hf : Continuous f) (y : ℝ) :
    IsOpen (sliceLevelSet f y) :=
  isOpen_Ioi.preimage hf

/-- `sliceLevelSet f y` is Borel measurable whenever `f` is measurable. -/
theorem measurableSet_sliceLevelSet {f : ℝ → ℝ} (hf : Measurable f) (y : ℝ) :
    MeasurableSet (sliceLevelSet f y) :=
  measurableSet_Ioi.preimage hf

/-- For a nonnegative integrable density `f` and height `0 < y`, the slice level set
`sliceLevelSet f y` has finite Lebesgue measure (by Markov's inequality). -/
theorem volume_sliceLevelSet_lt_top {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) {y : ℝ} (hy : 0 < y) :
    volume (sliceLevelSet f y) < ⊤ := by
  have hy_pos : (0 : ℝ≥0∞) < ENNReal.ofReal y := ENNReal.ofReal_pos.mpr hy
  have hsub : sliceLevelSet f y ⊆ {x : ℝ | ENNReal.ofReal y ≤ ENNReal.ofReal (f x)} :=
    fun x hx ↦ ENNReal.ofReal_le_ofReal (le_of_lt hx)
  have hmarkov := mul_meas_ge_le_lintegral (μ := volume)
    (ENNReal.measurable_ofReal.comp hf_int.aemeasurable.measurable_mk) (ENNReal.ofReal y)
  have hlt : ∫⁻ x, ENNReal.ofReal (f x) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
    exact ENNReal.ofReal_lt_top
  have hmarkov' :
      ENNReal.ofReal y * volume {x : ℝ | ENNReal.ofReal y ≤ ENNReal.ofReal (f x)} ≤
        ∫⁻ x, ENNReal.ofReal (f x) := by
    have hae : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[volume]
        fun x ↦ ENNReal.ofReal (hf_int.aemeasurable.mk f x) :=
      (hf_int.aemeasurable.ae_eq_mk).fun_comp ENNReal.ofReal
    have hset : volume {x : ℝ | ENNReal.ofReal y ≤ ENNReal.ofReal (f x)} =
        volume {x : ℝ | ENNReal.ofReal y ≤ ENNReal.ofReal (hf_int.aemeasurable.mk f x)} :=
      measure_congr (hae.mono fun x hx ↦ by
        dsimp only at hx
        simp only [Set.mem_ofPred_eq]
        rw [hx])
    rw [hset, lintegral_congr_ae hae]
    exact hmarkov
  have hprod_lt :
      ENNReal.ofReal y * volume (sliceLevelSet f y) < ⊤ :=
    ((mul_le_mul_right (measure_mono hsub) _).trans hmarkov').trans_lt hlt
  rcases eq_or_ne (volume (sliceLevelSet f y)) ⊤ with htop | hne
  · rw [htop, ENNReal.mul_top hy_pos.ne'] at hprod_lt
    exact absurd hprod_lt (lt_irrefl ⊤)
  · exact lt_top_iff_ne_top.mpr hne

/-- Vertical slice step measure $y \mid x \sim \mathrm{Uniform}(0, f(x))$ when $0 < f(x)$ (and
$\delta_0$ otherwise). -/
def uniformSliceMeasure (f : ℝ → ℝ) (x : ℝ) : Measure ℝ :=
  if 0 < f x then uniformMeasure 0 (f x) else Measure.dirac 0

/-- Definitional unfolding of `uniformSliceMeasure`. -/
theorem uniformSliceMeasure_def (f : ℝ → ℝ) (x : ℝ) :
    uniformSliceMeasure f x = if 0 < f x then uniformMeasure 0 (f x) else Measure.dirac 0 :=
  (rfl)

/-- Measurability of `uniformSliceMeasure f` whenever `f` is Borel measurable. -/
theorem measurable_uniformSliceMeasure {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (uniformSliceMeasure f) := by
  have hunif : Measurable (fun x : ℝ ↦ uniformMeasure 0 (f x)) :=
    measurable_uniformMeasure.comp (measurable_const.prodMk hf)
  exact Measurable.ite (measurableSet_Ioi.preimage hf) hunif measurable_const

/-- Vertical slice transition kernel $x \mapsto \mathrm{Uniform}(0, f(x))$. -/
def uniformSliceKernel (f : ℝ → ℝ) (hf : Measurable f) : Kernel ℝ ℝ :=
  Kernel.mk (uniformSliceMeasure f) (measurable_uniformSliceMeasure hf)

/-- Pointwise evaluation of `uniformSliceKernel`. -/
@[simp, grind =]
theorem uniformSliceKernel_apply (f : ℝ → ℝ) (hf : Measurable f) (x : ℝ) :
    uniformSliceKernel f hf x = uniformSliceMeasure f x := (rfl)

/-- `uniformSliceKernel f hf` is a Markov kernel. -/
instance isMarkovKernel_uniformSliceKernel (f : ℝ → ℝ) (hf : Measurable f) :
    IsMarkovKernel (uniformSliceKernel f hf) := by
  refine ⟨fun x ↦ ?_⟩
  rw [uniformSliceKernel_apply, uniformSliceMeasure_def]
  split_ifs with hfx
  · exact isProbabilityMeasure_uniformMeasure hfx
  · infer_instance

/-- Horizontal slice step measure $x' \mid y \sim \mathrm{Uniform}(S(y))$ when $0 < y$ and
$0 < \mathrm{Leb}(S(y)) < \infty$ (and $\delta_0$ otherwise). -/
def horizontalSliceMeasure (f : ℝ → ℝ) (y : ℝ) : Measure ℝ :=
  if 0 < y ∧ 0 < volume (sliceLevelSet f y) ∧ volume (sliceLevelSet f y) < ⊤ then
    (volume (sliceLevelSet f y))⁻¹ • volume.restrict (sliceLevelSet f y)
  else
    Measure.dirac 0

/-- Definitional unfolding of `horizontalSliceMeasure`. -/
theorem horizontalSliceMeasure_def (f : ℝ → ℝ) (y : ℝ) :
    horizontalSliceMeasure f y =
      if 0 < y ∧ 0 < volume (sliceLevelSet f y) ∧ volume (sliceLevelSet f y) < ⊤ then
        (volume (sliceLevelSet f y))⁻¹ • volume.restrict (sliceLevelSet f y)
      else
        Measure.dirac 0 :=
  (rfl)

private lemma measurable_volume_sliceLevelSet_inter {f : ℝ → ℝ} (hf : Measurable f)
    {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun y : ℝ ↦ volume (sliceLevelSet f y ∩ A)) := by
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < f p.2}
  have hE : MeasurableSet E := measurableSet_lt measurable_fst (hf.comp measurable_snd)
  have hEA : MeasurableSet (E ∩ (univ ×ˢ A)) := hE.inter (MeasurableSet.univ.prod hA)
  let g : ℝ × ℝ → ℝ≥0∞ := (E ∩ (univ ×ˢ A)).indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator hEA
  have heq : (fun y : ℝ ↦ volume (sliceLevelSet f y ∩ A)) = fun y ↦ ∫⁻ x, g (y, x) := by
    ext y
    have hslice_eq : (fun x : ℝ ↦ g (y, x)) =
        (sliceLevelSet f y ∩ A).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hyx : y < f x <;> by_cases hxA : x ∈ A <;> simp [g, E, hyx, hxA]
    rw [hslice_eq, lintegral_indicator_const (μ := volume)
        ((measurableSet_sliceLevelSet hf y).inter hA) 1,
      one_mul]
  rw [heq]
  exact hg.lintegral_prod_right'

/-- Measurability of `horizontalSliceMeasure f` whenever `f` is Borel measurable. -/
theorem measurable_horizontalSliceMeasure {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (horizontalSliceMeasure f) := by
  have hvol : Measurable (fun y : ℝ ↦ volume (sliceLevelSet f y)) := by
    simpa only [inter_univ] using measurable_volume_sliceLevelSet_inter hf MeasurableSet.univ
  have hgood : MeasurableSet
      {y : ℝ | 0 < y ∧ 0 < volume (sliceLevelSet f y) ∧ volume (sliceLevelSet f y) < ⊤} :=
    measurableSet_Ioi.inter ((measurableSet_Ioi.preimage hvol).inter
      (measurableSet_Iio.preimage hvol))
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heval : (fun y : ℝ ↦ horizontalSliceMeasure f y s) = fun y ↦
      if y ∈ {y : ℝ | 0 < y ∧ 0 < volume (sliceLevelSet f y) ∧ volume (sliceLevelSet f y) < ⊤}
      then (volume (sliceLevelSet f y))⁻¹ * volume (sliceLevelSet f y ∩ s)
      else Measure.dirac 0 s := by
    ext y
    simp only [horizontalSliceMeasure_def, Set.mem_ofPred_eq]
    split_ifs
    · rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs, inter_comm]
    · rfl
  rw [heval]
  exact Measurable.ite hgood
    (hvol.inv.mul (measurable_volume_sliceLevelSet_inter hf hs)) measurable_const

/-- Horizontal slice transition kernel $y \mapsto \mathrm{Uniform}(S(y))$. -/
def horizontalSliceKernel (f : ℝ → ℝ) (hf : Measurable f) : Kernel ℝ ℝ :=
  Kernel.mk (horizontalSliceMeasure f) (measurable_horizontalSliceMeasure hf)

/-- Pointwise evaluation of `horizontalSliceKernel`. -/
@[simp, grind =]
theorem horizontalSliceKernel_apply (f : ℝ → ℝ) (hf : Measurable f) (y : ℝ) :
    horizontalSliceKernel f hf y = horizontalSliceMeasure f y := (rfl)

/-- `horizontalSliceKernel f hf` is a Markov kernel. -/
instance isMarkovKernel_horizontalSliceKernel (f : ℝ → ℝ) (hf : Measurable f) :
    IsMarkovKernel (horizontalSliceKernel f hf) := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  rw [horizontalSliceKernel_apply, horizontalSliceMeasure_def]
  split_ifs with hy
  · rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      ENNReal.inv_mul_cancel hy.2.1.ne' hy.2.2.ne]
  · simp

/-- Conditioning `uniformMeasure L R` on the slice level set $S(y) \subseteq (L, R]$ recovers the
horizontal slice distribution `horizontalSliceMeasure f y` whenever $L < R$, $0 < y$, and
$0 < \mathrm{Leb}(S(y))$. This connects uniform sampling on any bracket $[L, R] \supseteq S(y)$
found by Neal's stepping-out / shrinkage procedure to the horizontal slice kernel. -/
theorem normalizedDensityMeasure_uniformMeasure_sliceLevelSet {f : ℝ → ℝ} (hf : Measurable f)
    {L R y : ℝ} (hLR : L < R) (hy : 0 < y) (hsub : sliceLevelSet f y ⊆ Ioc L R)
    (hpos : 0 < volume (sliceLevelSet f y)) :
    normalizedDensityMeasure (uniformMeasure L R) ((sliceLevelSet f y).indicator 1) =
      horizontalSliceMeasure f y := by
  have hS_meas : MeasurableSet (sliceLevelSet f y) := measurableSet_sliceLevelSet hf y
  have hvol_le : volume (sliceLevelSet f y) ≤ volume (Ioc L R) := measure_mono hsub
  have hvol_lt : volume (sliceLevelSet f y) < ⊤ :=
    hvol_le.trans_lt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  have hc_pos : 0 < ENNReal.ofReal (R - L) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hLR)
  let p : ℝ → ℝ≥0∞ := (sliceLevelSet f y).indicator 1
  have hp_meas : Measurable p := measurable_const.indicator hS_meas
  have hlint : ∫⁻ x, p x ∂(uniformMeasure L R) =
      (ENNReal.ofReal (R - L))⁻¹ * volume (sliceLevelSet f y) := by
    rw [uniformMeasure_eq_smul, lintegral_smul_measure]
    have hp_eq : (∫⁻ a in Ioc L R, p a ∂volume) =
        ∫⁻ a in Ioc L R,
          (sliceLevelSet f y).indicator (fun _ ↦ (1 : ℝ≥0∞)) a ∂volume := rfl
    rw [hp_eq, lintegral_indicator_const (μ := volume.restrict (Ioc L R)) hS_meas 1, one_mul,
      Measure.restrict_apply hS_meas, inter_eq_left.mpr hsub, smul_eq_mul]
  have hp_wd : (uniformMeasure L R).withDensity p =
      (ENNReal.ofReal (R - L))⁻¹ • volume.restrict (sliceLevelSet f y) := by
    ext A hA
    rw [withDensity_apply _ hA, smul_apply, smul_eq_mul, uniformMeasure_eq_smul,
      setLIntegral_smul_measure, smul_eq_mul, Measure.restrict_apply hA,
      ← lintegral_indicator hA]
    congr 1
    have hind : (fun x ↦ A.indicator p x) =
        (A ∩ sliceLevelSet f y).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hxA : x ∈ A <;> by_cases hxS : x ∈ sliceLevelSet f y <;> simp [p, hxA, hxS]
    rw [show (∫⁻ a in Ioc L R, A.indicator p a ∂volume) =
          ∫⁻ a in Ioc L R, (A ∩ sliceLevelSet f y).indicator (fun _ ↦ (1 : ℝ≥0∞)) a ∂volume
        by simp_rw [hind],
      lintegral_indicator_const (μ := volume.restrict (Ioc L R)) (hA.inter hS_meas) 1,
      one_mul, Measure.restrict_apply (hA.inter hS_meas), inter_assoc, inter_eq_left.mpr hsub]
  rw [normalizedDensityMeasure_def, hlint, hp_wd, smul_smul,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))
      (Or.inl (ENNReal.inv_ne_top.mpr hc_pos.ne')),
    inv_inv, mul_right_comm,
    ENNReal.mul_inv_cancel hc_pos.ne' ENNReal.ofReal_ne_top, one_mul,
    horizontalSliceMeasure_def, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hy, hpos, hvol_lt⟩).elim]

/-- Ideal auxiliary-variable slice sampling Markov kernel on $\mathbb{R}$ for target density $f$:
`horizontalSliceKernel f hf ∘ₖ uniformSliceKernel f hf` (`00__main_arXiv.tex` L909–910,
`\citet{Neal2003}`). -/
def sliceKernel (f : ℝ → ℝ) (hf : Measurable f) : Kernel ℝ ℝ :=
  horizontalSliceKernel f hf ∘ₖ uniformSliceKernel f hf

/-- Definitional unfolding of `sliceKernel`. -/
theorem sliceKernel_def (f : ℝ → ℝ) (hf : Measurable f) :
    sliceKernel f hf = horizontalSliceKernel f hf ∘ₖ uniformSliceKernel f hf := (rfl)

/-- `sliceKernel f hf` is a Markov kernel. -/
instance isMarkovKernel_sliceKernel (f : ℝ → ℝ) (hf : Measurable f) :
    IsMarkovKernel (sliceKernel f hf) := by
  rw [sliceKernel_def]; infer_instance

/-- Detailed balance (`Kernel.IsReversible`) of the slice sampling kernel `sliceKernel f hf`
with respect to the unnormalized target measure `volume.withDensity (fun x ↦ ENNReal.ofReal (f x))`
for any continuous nonnegative integrable target `f`. -/
theorem isReversible_sliceKernel {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) :
    (sliceKernel f hf_cont.measurable).IsReversible
      (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  have hf_meas : Measurable f := hf_cont.measurable
  let π : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  have hπ_meas : Measurable π := ENNReal.measurable_ofReal.comp hf_meas
  intro A B hA hB
  let gB : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.2 < f p.1 then horizontalSliceKernel f hf_meas p.2 B else 0
  have hgB_meas : Measurable gB :=
    Measurable.ite (measurableSet_lt measurable_snd (hf_meas.comp measurable_fst))
      (((horizontalSliceKernel f hf_meas).measurable_coe hB).comp measurable_snd) measurable_const
  have hstep : ∀ x : ℝ,
      π x * sliceKernel f hf_meas x B = ∫⁻ y in Ioi (0 : ℝ), gB (x, y) := fun x ↦ by
    rw [sliceKernel_def, Kernel.comp_apply' _ _ _ hB, uniformSliceKernel_apply,
      uniformSliceMeasure_def]
    by_cases hfx : 0 < f x
    · have hπ_ne0 : π x ≠ 0 := (ENNReal.ofReal_pos.mpr hfx).ne'
      rw [ite_eq_left_iff.mpr fun hnc ↦ (hnc hfx).elim, uniformMeasure_eq_smul, sub_zero,
        lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hπ_ne0 ENNReal.ofReal_ne_top, one_mul,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy0 : 0 < y
      · by_cases hyfx : y < f x
        · simp [gB, hy0, hyfx]
        · simp [gB, hy0, hyfx]
      · simp [hy0]
    · have hf0 : f x = 0 := le_antisymm (not_lt.mp hfx) (hf_nn x)
      have hπ0 : π x = 0 := by simp [π, hf0]
      have hgBx : Measurable (fun y ↦ gB (x, y)) :=
        hgB_meas.comp (measurable_const.prodMk measurable_id)
      rw [hπ0, zero_mul, eq_comm, setLIntegral_eq_zero_iff (μ := volume) measurableSet_Ioi hgBx]
      filter_upwards with y hy
      have hy0 : (0 : ℝ) < y := hy
      have hnot : ¬ y < f x := by linarith
      simp [gB, hnot]
  have hLHS : (∫⁻ x in A, sliceKernel f hf_meas x B ∂(volume.withDensity π)) =
      ∫⁻ y in Ioi (0 : ℝ),
        (volume (sliceLevelSet f y))⁻¹ * volume (sliceLevelSet f y ∩ B) *
          volume (sliceLevelSet f y ∩ A) := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hπ_meas
      ((sliceKernel f hf_meas).measurable_coe hB) hA]
    simp_rw [Pi.mul_apply, hstep]
    rw [lintegral_lintegral_swap hgB_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : (0 : ℝ) < y := hy
    have hS_open : IsOpen (sliceLevelSet f y) := isOpen_sliceLevelSet hf_cont y
    have hS_meas : MeasurableSet (sliceLevelSet f y) := hS_open.measurableSet
    have hinner : (∫⁻ x in A, gB (x, y)) =
        horizontalSliceKernel f hf_meas y B * volume (sliceLevelSet f y ∩ A) := by
      have hind : (fun x : ℝ ↦ gB (x, y)) =
          (sliceLevelSet f y).indicator (fun _ ↦ horizontalSliceKernel f hf_meas y B) := by
        ext x; by_cases hx : y < f x <;> simp [gB, hx]
      rw [hind, lintegral_indicator_const (μ := volume.restrict A) hS_meas,
        Measure.restrict_apply hS_meas]
    rw [hinner]
    by_cases hne : (sliceLevelSet f y).Nonempty
    · have hvol_pos : 0 < volume (sliceLevelSet f y) := hS_open.measure_pos volume hne
      have hvol_lt : volume (sliceLevelSet f y) < ⊤ :=
        volume_sliceLevelSet_lt_top hf_nn hf_int hy0
      rw [horizontalSliceKernel_apply, horizontalSliceMeasure_def,
        ite_eq_left_iff.mpr fun hnc ↦ (hnc ⟨hy0, hvol_pos, hvol_lt⟩).elim,
        smul_apply, smul_eq_mul, Measure.restrict_apply hB, inter_comm B]
    · rw [not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have hRHS : (∫⁻ x in B, sliceKernel f hf_meas x A ∂(volume.withDensity π)) =
      ∫⁻ y in Ioi (0 : ℝ),
        (volume (sliceLevelSet f y))⁻¹ * volume (sliceLevelSet f y ∩ A) *
          volume (sliceLevelSet f y ∩ B) := by
    let gA : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      if p.2 < f p.1 then horizontalSliceKernel f hf_meas p.2 A else 0
    have hgA_meas : Measurable gA :=
      Measurable.ite (measurableSet_lt measurable_snd (hf_meas.comp measurable_fst))
        (((horizontalSliceKernel f hf_meas).measurable_coe hA).comp measurable_snd) measurable_const
    have hstepA : ∀ x : ℝ,
        π x * sliceKernel f hf_meas x A = ∫⁻ y in Ioi (0 : ℝ), gA (x, y) := fun x ↦ by
      rw [sliceKernel_def, Kernel.comp_apply' _ _ _ hA, uniformSliceKernel_apply,
        uniformSliceMeasure_def]
      by_cases hfx : 0 < f x
      · have hπ_ne0 : π x ≠ 0 := (ENNReal.ofReal_pos.mpr hfx).ne'
        rw [ite_eq_left_iff.mpr fun hnc ↦ (hnc hfx).elim, uniformMeasure_eq_smul, sub_zero,
          lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel hπ_ne0 ENNReal.ofReal_ne_top, one_mul,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← lintegral_indicator measurableSet_Ioo,
          ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy0 : 0 < y
        · by_cases hyfx : y < f x <;> simp [gA, hy0, hyfx]
        · simp [hy0]
      · have hf0 : f x = 0 := le_antisymm (not_lt.mp hfx) (hf_nn x)
        have hπ0 : π x = 0 := by simp [π, hf0]
        have hgAx : Measurable (fun y ↦ gA (x, y)) :=
          hgA_meas.comp (measurable_const.prodMk measurable_id)
        rw [hπ0, zero_mul, eq_comm, setLIntegral_eq_zero_iff (μ := volume) measurableSet_Ioi hgAx]
        filter_upwards with y hy
        have hy0 : (0 : ℝ) < y := hy
        have hnot : ¬ y < f x := by linarith
        simp [gA, hnot]
    rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hπ_meas
      ((sliceKernel f hf_meas).measurable_coe hA) hB]
    simp_rw [Pi.mul_apply, hstepA]
    rw [lintegral_lintegral_swap hgA_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : (0 : ℝ) < y := hy
    have hS_open : IsOpen (sliceLevelSet f y) := isOpen_sliceLevelSet hf_cont y
    have hS_meas : MeasurableSet (sliceLevelSet f y) := hS_open.measurableSet
    have hinner : (∫⁻ x in B, gA (x, y)) =
        horizontalSliceKernel f hf_meas y A * volume (sliceLevelSet f y ∩ B) := by
      have hind : (fun x : ℝ ↦ gA (x, y)) =
          (sliceLevelSet f y).indicator (fun _ ↦ horizontalSliceKernel f hf_meas y A) := by
        ext x; by_cases hx : y < f x <;> simp [gA, hx]
      rw [hind, lintegral_indicator_const (μ := volume.restrict B) hS_meas,
        Measure.restrict_apply hS_meas]
    rw [hinner]
    by_cases hne : (sliceLevelSet f y).Nonempty
    · have hvol_pos : 0 < volume (sliceLevelSet f y) := hS_open.measure_pos volume hne
      have hvol_lt : volume (sliceLevelSet f y) < ⊤ :=
        volume_sliceLevelSet_lt_top hf_nn hf_int hy0
      rw [horizontalSliceKernel_apply, horizontalSliceMeasure_def,
        ite_eq_left_iff.mpr fun hnc ↦ (hnc ⟨hy0, hvol_pos, hvol_lt⟩).elim,
        smul_apply, smul_eq_mul, Measure.restrict_apply hA, inter_comm A]
    · rw [not_nonempty_iff_eq_empty] at hne
      simp [hne]
  rw [hLHS, hRHS]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [mul_right_comm]

/-- Detailed balance of `sliceKernel f hf_cont.measurable` with respect to the normalized
probability measure `normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x))`. -/
theorem isReversible_sliceKernel_normalized {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) :
    (sliceKernel f hf_cont.measurable).IsReversible
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x))) :=
  isReversible_smul_measure (isReversible_sliceKernel hf_cont hf_nn hf_int) _

/-- Stationarity (`Kernel.Invariant`) of `normalizedDensityMeasure volume (fun x ↦
ENNReal.ofReal (f x))` under `sliceKernel f hf_cont.measurable`. -/
theorem invariant_sliceKernel_normalized {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) :
    (sliceKernel f hf_cont.measurable).Invariant
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (f x))) :=
  (isReversible_sliceKernel_normalized hf_cont hf_nn hf_int).invariant

/-- Every positive-height slice level set `sliceLevelSet (betaTargetKernel m v sumLogLam t) y`
is bounded in $\mathbb{R}$ (contained in an open/half-open interval `Ioc (-R) R`) whenever
`v ≠ 0` and `1 ≤ t ∨ sumLogLam ≤ 0`, guaranteeing finite stepping-out bracket containment. -/
theorem exists_bounded_sliceLevelSet_betaTargetKernel (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (sumLogLam : ℝ) {t : ℕ} (ht : 1 ≤ t ∨ sumLogLam ≤ 0) {y : ℝ} (hy : 0 < y) :
    ∃ R > 0, sliceLevelSet (betaTargetKernel m v sumLogLam t) y ⊆ Ioc (-R) R := by
  have htend := betaTargetKernel_tendsto_zero m hv sumLogLam ht
  have hmem : {x : ℝ | betaTargetKernel m v sumLogLam t x < y} ∈ cocompact ℝ :=
    htend (Iio_mem_nhds hy)
  obtain ⟨r, hr⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hmem 0
  let R : ℝ := max r 0 + 1
  refine ⟨R, by positivity, fun x hx ↦ ?_⟩
  have hx_cb : x ∈ Metric.closedBall (0 : ℝ) r := by
    by_contra hnc
    have hlt : betaTargetKernel m v sumLogLam t x < y := hr hnc
    exact absurd hx (not_lt.mpr hlt.le)
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hx_cb
  have hR_gt : r < R := lt_of_le_of_lt (le_max_left r 0) (lt_add_one _)
  exact ⟨by linarith [hx_cb.1], by linarith [hx_cb.2]⟩

/-- Joint non-vacuity of the slice-level-set hypotheses on `betaTargetKernel`: since
`0 < betaTargetKernel m v sumLogLam t 0` by `betaTargetKernel_pos`, any height `y` with
`0 < y < betaTargetKernel m v sumLogLam t 0` ensures `0 ∈ sliceLevelSet ... y`; openness
(`isOpen_sliceLevelSet`) yields `0 < volume (sliceLevelSet ... y)`, while
`exists_bounded_sliceLevelSet_betaTargetKernel` yields `R > 0` with
`sliceLevelSet ... ⊆ Ioc (-R) R`, jointly satisfying all hypotheses (`-R < R`, `0 < y`,
containment, positive volume) of `normalizedDensityMeasure_uniformMeasure_sliceLevelSet`. -/
theorem exists_sliceLevelSet_pos_volume_and_bounded_betaTargetKernel (m : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (sumLogLam : ℝ) {t : ℕ} (ht : 1 ≤ t ∨ sumLogLam ≤ 0) {y : ℝ}
    (hy0 : 0 < y) (hy_top : y < betaTargetKernel m v sumLogLam t 0) :
    ∃ R > 0,
      sliceLevelSet (betaTargetKernel m v sumLogLam t) y ⊆ Ioc (-R) R ∧
        0 < volume (sliceLevelSet (betaTargetKernel m v sumLogLam t) y) ∧
        normalizedDensityMeasure (uniformMeasure (-R) R)
            ((sliceLevelSet (betaTargetKernel m v sumLogLam t) y).indicator 1) =
          horizontalSliceMeasure (betaTargetKernel m v sumLogLam t) y := by
  obtain ⟨R, hR, hsub⟩ := exists_bounded_sliceLevelSet_betaTargetKernel m hv sumLogLam ht hy0
  have hopen : IsOpen (sliceLevelSet (betaTargetKernel m v sumLogLam t) y) :=
    isOpen_sliceLevelSet (continuous_betaTargetKernel m v sumLogLam t) y
  have hpos : 0 < volume (sliceLevelSet (betaTargetKernel m v sumLogLam t) y) :=
    hopen.measure_pos volume ⟨0, hy_top⟩
  exact ⟨R, hR, hsub, hpos,
    normalizedDensityMeasure_uniformMeasure_sliceLevelSet
      (measurable_betaTargetKernel m v sumLogLam t) (by linarith) hy0 hsub hpos⟩

/-- Slice sampling Markov kernel specialized to the log-scale target `betaTargetKernel`. -/
theorem isMarkovKernel_sliceKernel_betaTargetKernel (m : ℝ) (v : ℝ≥0) (sumLogLam : ℝ) (t : ℕ) :
    IsMarkovKernel
      (sliceKernel (betaTargetKernel m v sumLogLam t)
        (measurable_betaTargetKernel m v sumLogLam t)) :=
  inferInstance

/-- Detailed balance of the slice sampling kernel for `betaTargetKernel m v sumLogLam t` with
respect to the normalized log-scale target posterior measure whenever `v ≠ 0` and
`1 ≤ t ∨ sumLogLam ≤ 0`. -/
theorem isReversible_sliceKernel_betaTargetKernel (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (sumLogLam : ℝ)
    {t : ℕ} (ht : 1 ≤ t ∨ sumLogLam ≤ 0) :
    (sliceKernel (betaTargetKernel m v sumLogLam t)
        (measurable_betaTargetKernel m v sumLogLam t)).IsReversible
      (normalizedDensityMeasure volume
        (fun β ↦ ENNReal.ofReal (betaTargetKernel m v sumLogLam t β))) :=
  isReversible_sliceKernel_normalized (continuous_betaTargetKernel m v sumLogLam t)
    (betaTargetKernel_nonneg m v sumLogLam t) (integrable_betaTargetKernel m hv sumLogLam ht)

/-- Stationarity (`Kernel.Invariant`) of the normalized log-scale target posterior measure under
`sliceKernel` whenever `v ≠ 0` and `1 ≤ t ∨ sumLogLam ≤ 0`. -/
theorem invariant_sliceKernel_betaTargetKernel (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (sumLogLam : ℝ)
    {t : ℕ} (ht : 1 ≤ t ∨ sumLogLam ≤ 0) :
    (sliceKernel (betaTargetKernel m v sumLogLam t)
        (measurable_betaTargetKernel m v sumLogLam t)).Invariant
      (normalizedDensityMeasure volume
        (fun β ↦ ENNReal.ofReal (betaTargetKernel m v sumLogLam t β))) :=
  invariant_sliceKernel_normalized (continuous_betaTargetKernel m v sumLogLam t)
    (betaTargetKernel_nonneg m v sumLogLam t) (integrable_betaTargetKernel m hv sumLogLam ht)

end Papers.arxiv_2501_13879
