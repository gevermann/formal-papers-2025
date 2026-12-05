module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Gagnon,
   "Simple proof of robustness for Bayesian heavy-tailed linear regression models",
   arXiv:2501.06349, https://arxiv.org/abs/2501.06349.
   Original paper copyright (c) 2025 Philippe Gagnon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2501_06349.LinearRegressionSetup
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import Papers.arxiv_2501_06349.TailBounds
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# Robustness Characterization under Normal--Inverse-Gamma Priors (`arXiv:2501.06349`)

Formalization of the Normal--Inverse-Gamma prior assumption, posterior properness, exponential
tail decay of `I₂(ω)`, the main robustness characterization theorem, and concrete Student-$t$ and
LPTN witnesses (`\label{ass:prior}`, `\label{prop:proper}`, `\label{Thm}`, `\label{sec:proof}`)
from Philippe Gagnon, *Simple proof of robustness for Bayesian heavy-tailed linear regression
models* (`arXiv:2501.06349`).

## Main declarations

* `ProbabilityTheory.sigmaInvGammaPDFReal`, `ProbabilityTheory.condIsoNormalPDFReal`,
  `ProbabilityTheory.normalInvGammaPriorPDF`,
  `ProbabilityTheory.integral_sigmaInvGammaPDFReal_eq_one`,
  `ProbabilityTheory.integral_condIsoNormalPDFReal_eq_one`,
  `ProbabilityTheory.hasLinRegPrior_normalInvGammaPriorPDF`
* `ProbabilityTheory.tendsto_linRegI2_zero_of_normalInvGammaPrior`
* `ProbabilityTheory.linReg_proper_of_normalInvGammaPrior`,
  `ProbabilityTheory.linReg_robustness_of_normalInvGammaPrior`
* `ProbabilityTheory.studentT_linReg_robustness_witness`,
  `ProbabilityTheory.lptn_linReg_robustness_witness`

## Source correspondence

* Section 2, Assumption 2 (`\label{ass:prior}`): `sigmaInvGammaPDFReal`, `condIsoNormalPDFReal`,
  `normalInvGammaPriorPDF`, `hasLinRegPrior_normalInvGammaPriorPDF`.
* Section 3, Proposition 4 (`\label{prop:proper}`): `linReg_proper_of_normalInvGammaPrior`.
* Sections 3--4, Theorem 1 (`\label{Thm}`, `\label{sec:proof}`, `\label{eqn:bound}`):
  `tendsto_linRegI2_zero_of_normalInvGammaPrior`, `linReg_robustness_of_normalInvGammaPrior`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2501_06349

/-! ### 1. Normal--Inverse-Gamma Prior (`\label{ass:prior}`) -/

section NormalInvGammaPrior

/-- Marginal prior density of `σ > 0` induced by `σ² ~ InvGamma(a, b)`, zero on `σ ≤ 0`. -/
def sigmaInvGammaPDFReal (a b σ : ℝ) : ℝ :=
  if 0 < σ then 2 * σ * TauCeti.Probability.inverseGammaPDFReal a b (σ ^ 2) else 0

/-- Unfolding identity for `ProbabilityTheory.sigmaInvGammaPDFReal`. -/
theorem sigmaInvGammaPDFReal_def (a b σ : ℝ) : sigmaInvGammaPDFReal a b σ =
    if 0 < σ then 2 * σ * TauCeti.Probability.inverseGammaPDFReal a b (σ ^ 2) else 0 := rfl

/-- `ProbabilityTheory.sigmaInvGammaPDFReal` vanishes on `σ ≤ 0`. -/
@[simp]
theorem sigmaInvGammaPDFReal_of_nonpos (a b : ℝ) {σ : ℝ} (hσ : σ ≤ 0) :
    sigmaInvGammaPDFReal a b σ = 0 := by rw [sigmaInvGammaPDFReal_def, ite_eq_right (not_lt.mpr hσ)]

/-- Evaluation of `ProbabilityTheory.sigmaInvGammaPDFReal` for positive `σ > 0`. -/
theorem sigmaInvGammaPDFReal_of_pos (a b : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    sigmaInvGammaPDFReal a b σ = 2 * σ * TauCeti.Probability.inverseGammaPDFReal a b (σ ^ 2) := by
  rw [sigmaInvGammaPDFReal_def, ite_eq_left hσ]

/-- Pointwise nonnegativity of `ProbabilityTheory.sigmaInvGammaPDFReal`. -/
theorem sigmaInvGammaPDFReal_nonneg (a b σ : ℝ) : 0 ≤ sigmaInvGammaPDFReal a b σ := by
  rcases le_or_gt σ 0 with hσ | hσ
  · rw [sigmaInvGammaPDFReal_of_nonpos a b hσ]
  · rw [sigmaInvGammaPDFReal_of_pos a b hσ]
    exact mul_nonneg (by positivity) (TauCeti.Probability.inverseGammaPDFReal_nonneg a b (σ ^ 2))

/-- Borel measurability of `ProbabilityTheory.sigmaInvGammaPDFReal`. -/
@[fun_prop]
theorem measurable_sigmaInvGammaPDFReal (a b : ℝ) : Measurable (sigmaInvGammaPDFReal a b) := by
  rw [show sigmaInvGammaPDFReal a b = fun σ ↦
      if 0 < σ then 2 * σ * TauCeti.Probability.inverseGammaPDFReal a b (σ ^ 2) else 0 from
    funext (sigmaInvGammaPDFReal_def a b)]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((measurable_const.mul measurable_id).mul
      ((TauCeti.Probability.measurable_inverseGammaPDFReal a b).comp (measurable_id.pow_const 2)))
    measurable_const

/-- Conditional isotropic normal prior density `∏ j, φ_{0, σ²}(β_j)` of `β | σ ~ N(0, σ² I_p)`. -/
def condIsoNormalPDFReal {p : ℕ} (σ : ℝ) (β : Fin p → ℝ) : ℝ :=
  ∏ j : Fin p, gaussianPDFReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) (β j)

/-- Unfolding identity for `ProbabilityTheory.condIsoNormalPDFReal`. -/
theorem condIsoNormalPDFReal_def {p : ℕ} (σ : ℝ) (β : Fin p → ℝ) : condIsoNormalPDFReal σ β =
    ∏ j : Fin p, gaussianPDFReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) (β j) := rfl

/-- Pointwise nonnegativity of `ProbabilityTheory.condIsoNormalPDFReal`. -/
theorem condIsoNormalPDFReal_nonneg {p : ℕ} (σ : ℝ) (β : Fin p → ℝ) :
    0 ≤ condIsoNormalPDFReal σ β := Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _

/-- Joint measurability of `(β, σ) ↦ condIsoNormalPDFReal σ β`. -/
@[fun_prop]
theorem measurable_condIsoNormalPDFReal {p : ℕ} :
    Measurable fun θ : (Fin p → ℝ) × ℝ ↦ condIsoNormalPDFReal θ.2 θ.1 := by
  rw [show (fun θ : (Fin p → ℝ) × ℝ ↦ condIsoNormalPDFReal θ.2 θ.1) =
      fun θ ↦ ∏ j : Fin p, gaussianPDFReal 0 (⟨θ.2 ^ 2, sq_nonneg θ.2⟩ : ℝ≥0) (θ.1 j) from
    funext fun θ ↦ condIsoNormalPDFReal_def θ.2 θ.1]
  refine Finset.measurable_prod Finset.univ fun j _ ↦ measurable_uncurry_gaussianPDFReal.comp
    (f := fun θ : (Fin p → ℝ) × ℝ ↦ ((0 : ℝ), (⟨θ.2 ^ 2, sq_nonneg θ.2⟩ : ℝ≥0), θ.1 j))
    (measurable_const.prodMk (((measurable_snd.pow_const 2).subtype_mk).prodMk
      ((measurable_pi_apply j).comp measurable_fst)))

/-- Joint Normal--Inverse-Gamma prior density `π(β, σ) = π(σ) π(β | σ)`. -/
def normalInvGammaPriorPDF {p : ℕ} (a b : ℝ) (θ : (Fin p → ℝ) × ℝ) : ℝ :=
  sigmaInvGammaPDFReal a b θ.2 * condIsoNormalPDFReal θ.2 θ.1

/-- Unfolding identity for `ProbabilityTheory.normalInvGammaPriorPDF`. -/
theorem normalInvGammaPriorPDF_def {p : ℕ} (a b : ℝ) (θ : (Fin p → ℝ) × ℝ) :
    normalInvGammaPriorPDF a b θ = sigmaInvGammaPDFReal a b θ.2 * condIsoNormalPDFReal θ.2 θ.1 :=
  rfl

/-- Pointwise nonnegativity of `ProbabilityTheory.normalInvGammaPriorPDF`. -/
theorem normalInvGammaPriorPDF_nonneg {p : ℕ} (a b : ℝ) (θ : (Fin p → ℝ) × ℝ) :
    0 ≤ normalInvGammaPriorPDF a b θ :=
  mul_nonneg (sigmaInvGammaPDFReal_nonneg a b θ.2) (condIsoNormalPDFReal_nonneg θ.2 θ.1)

/-- Borel measurability of `ProbabilityTheory.normalInvGammaPriorPDF`. -/
@[fun_prop]
theorem measurable_normalInvGammaPriorPDF {p : ℕ} (a b : ℝ) :
    Measurable (normalInvGammaPriorPDF (p := p) a b) := by
  rw [show normalInvGammaPriorPDF (p := p) a b = fun θ ↦
      sigmaInvGammaPDFReal a b θ.2 * condIsoNormalPDFReal θ.2 θ.1 from
    funext (normalInvGammaPriorPDF_def (p := p) a b)]
  exact ((measurable_sigmaInvGammaPDFReal a b).comp measurable_snd).mul
    measurable_condIsoNormalPDFReal

private lemma sigmaInvGammaPDFReal_lintegral_change_of_vars {a b : ℝ}
    {H : ℝ → ℝ} (hHm : Measurable H) :
    ∫⁻ σ : ℝ, ENNReal.ofReal (sigmaInvGammaPDFReal a b σ * H (σ ^ 2)) =
      ∫⁻ τ : ℝ, ENNReal.ofReal (H τ) ∂(TauCeti.Probability.inverseGammaMeasure a b) := by
  have hIoi : (fun σ : ℝ ↦ ENNReal.ofReal (sigmaInvGammaPDFReal a b σ * H (σ ^ 2))) =
      (Ioi (0 : ℝ)).indicator (fun σ ↦ ENNReal.ofReal (2 * σ) *
        (TauCeti.Probability.inverseGammaPDF a b (σ ^ 2) * ENNReal.ofReal (H (σ ^ 2)))) := by
    funext σ; rcases le_or_gt σ 0 with hσ | hσ
    · rw [Set.indicator_of_notMem (not_lt.mpr hσ), sigmaInvGammaPDFReal_of_nonpos a b hσ,
        zero_mul, ENNReal.ofReal_zero]
    · rw [Set.indicator_of_mem hσ, sigmaInvGammaPDFReal_of_pos a b hσ,
        TauCeti.Probability.inverseGammaPDF_eq_ofReal, mul_assoc,
        ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (TauCeti.Probability.inverseGammaPDFReal_nonneg _ _ _)]
  have hmap := congrArg (fun ν : Measure ℝ ↦ ν Set.univ)
    (TauCeti.MeasureTheory.map_sq_withDensity_restrict_Ioi
      (fun τ ↦ TauCeti.Probability.inverseGammaPDF a b τ * ENNReal.ofReal (H τ)))
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hmap
  have hind : (fun τ : ℝ ↦ TauCeti.Probability.inverseGammaPDF a b τ * ENNReal.ofReal (H τ)) =
      (Ioi (0 : ℝ)).indicator
        (fun τ ↦ TauCeti.Probability.inverseGammaPDF a b τ * ENNReal.ofReal (H τ)) := by
    funext τ; rcases le_or_gt τ 0 with hτ | hτ
    · rw [Set.indicator_of_notMem (not_lt.mpr hτ), TauCeti.Probability.inverseGammaPDF_of_nonpos hτ,
        zero_mul]
    · rw [Set.indicator_of_mem hτ]
  rw [hIoi, lintegral_indicator measurableSet_Ioi, hmap, ← lintegral_indicator measurableSet_Ioi,
    ← hind, TauCeti.Probability.inverseGammaMeasure_eq_withDensity a b,
    lintegral_withDensity_eq_lintegral_mul₀
      (TauCeti.Probability.measurable_inverseGammaPDF a b).aemeasurable
      hHm.ennreal_ofReal.aemeasurable]; rfl

private lemma sigmaInvGammaPDFReal_integrable_change_of_vars_iff {a b : ℝ}
    {H : ℝ → ℝ} (hHm : Measurable H) (hHnn : ∀ τ, 0 ≤ H τ) :
    Integrable (fun σ : ℝ ↦ sigmaInvGammaPDFReal a b σ * H (σ ^ 2)) ↔
      Integrable H (TauCeti.Probability.inverseGammaMeasure a b) := by
  have hlhs : AEStronglyMeasurable (fun σ : ℝ ↦ sigmaInvGammaPDFReal a b σ * H (σ ^ 2)) volume :=
    ((measurable_sigmaInvGammaPDFReal a b).mul
      (hHm.comp (measurable_id.pow_const 2))).aestronglyMeasurable
  rw [Integrable, Integrable, and_iff_right hlhs, and_iff_right hHm.aestronglyMeasurable,
    hasFiniteIntegral_iff_ofReal (ae_of_all _ fun σ ↦
      mul_nonneg (sigmaInvGammaPDFReal_nonneg a b σ) (hHnn _)),
    hasFiniteIntegral_iff_ofReal (ae_of_all _ hHnn),
    sigmaInvGammaPDFReal_lintegral_change_of_vars hHm]

/-- For `a > 0` and `b > 0`, `sigmaInvGammaPDFReal a b` integrates to `1` over `ℝ`. -/
theorem integral_sigmaInvGammaPDFReal_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ σ : ℝ, sigmaInvGammaPDFReal a b σ = 1 := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure ha hb
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (sigmaInvGammaPDFReal_nonneg a b))
      (measurable_sigmaInvGammaPDFReal a b).aestronglyMeasurable,
    show (fun σ : ℝ ↦ ENNReal.ofReal (sigmaInvGammaPDFReal a b σ)) =
      fun σ ↦ ENNReal.ofReal (sigmaInvGammaPDFReal a b σ * (fun _ ↦ (1 : ℝ)) (σ ^ 2)) from
      funext fun σ ↦ by rw [mul_one],
    sigmaInvGammaPDFReal_lintegral_change_of_vars measurable_const]
  simp [measure_univ]

/-- For `σ > 0`, `condIsoNormalPDFReal σ` integrates to `1` over `Fin p → ℝ`. -/
theorem integral_condIsoNormalPDFReal_eq_one {p : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ∫ β : Fin p → ℝ, condIsoNormalPDFReal σ β = 1 := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hvar : v ≠ 0 := fun h ↦ (pow_pos hσ 2).ne' (congrArg NNReal.toReal h)
  rw [show condIsoNormalPDFReal (p := p) σ = fun β ↦ ∏ j : Fin p, gaussianPDFReal 0 v (β j) from
      funext (condIsoNormalPDFReal_def σ),
    integral_fintype_prod_volume_eq_pow, integral_gaussianPDFReal_eq_one 0 hvar, one_pow]

private lemma lintegral_condIsoNormalPDFReal_eq_one {p : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ β : Fin p → ℝ, ENNReal.ofReal (condIsoNormalPDFReal σ β) = 1 := by
  have hint : Integrable (condIsoNormalPDFReal (p := p) σ) := by
    rw [show condIsoNormalPDFReal (p := p) σ =
        fun β ↦ ∏ j : Fin p, gaussianPDFReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) (β j) from
      funext (condIsoNormalPDFReal_def σ)]
    exact Integrable.fintype_prod fun _ ↦ integrable_gaussianPDFReal 0 _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (condIsoNormalPDFReal_nonneg σ)),
    integral_condIsoNormalPDFReal_eq_one hσ, ENNReal.ofReal_one]

/-- For `a > 0` and `b > 0`, the Normal--Inverse-Gamma prior `normalInvGammaPriorPDF a b` satisfies
`HasLinRegPrior`. -/
theorem hasLinRegPrior_normalInvGammaPriorPDF {p : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasLinRegPrior (normalInvGammaPriorPDF (p := p) a b) := by
  have hcm (σ : ℝ) : Measurable (fun β : Fin p → ℝ ↦ ENNReal.ofReal (condIsoNormalPDFReal σ β)) :=
    (measurable_condIsoNormalPDFReal.comp (measurable_id'.prodMk measurable_const)).ennreal_ofReal
  refine
    { measurable := measurable_normalInvGammaPriorPDF a b
      nonneg := normalInvGammaPriorPDF_nonneg a b
      support_pos := fun β σ hσ ↦ by
        rw [normalInvGammaPriorPDF_def, sigmaInvGammaPDFReal_of_nonpos a b hσ, zero_mul]
      integral_eq_one := ?_
      integrable_inv_rpow := ?_ }
  · have hlint : ∫⁻ θ : (Fin p → ℝ) × ℝ, ENNReal.ofReal (normalInvGammaPriorPDF a b θ) = 1 := by
      rw [Measure.volume_eq_prod, lintegral_prod_symm' _
        (measurable_normalInvGammaPriorPDF a b).ennreal_ofReal]
      have hinner : ∀ σ : ℝ,
          (∫⁻ β : Fin p → ℝ, ENNReal.ofReal (normalInvGammaPriorPDF a b (β, σ))) =
          ENNReal.ofReal (sigmaInvGammaPDFReal a b σ) := fun σ ↦ by
        simp_rw [normalInvGammaPriorPDF_def, ENNReal.ofReal_mul (sigmaInvGammaPDFReal_nonneg a b σ),
          lintegral_const_mul _ (hcm σ)]
        rcases le_or_gt σ 0 with hσ | hσ
        · rw [sigmaInvGammaPDFReal_of_nonpos a b hσ]; simp
        · rw [lintegral_condIsoNormalPDFReal_eq_one hσ, mul_one]
      simp_rw [hinner]
      have hprob := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure ha hb
      have hint_sig : Integrable (sigmaInvGammaPDFReal a b) := by
        simpa using (sigmaInvGammaPDFReal_integrable_change_of_vars_iff (a := a) (b := b)
          (H := fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one)).mpr (integrable_const 1)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sig
          (ae_of_all _ (sigmaInvGammaPDFReal_nonneg a b)),
        integral_sigmaInvGammaPDFReal_eq_one ha hb, ENNReal.ofReal_one]
    have hint_prior : Integrable (normalInvGammaPriorPDF (p := p) a b) :=
      ⟨(measurable_normalInvGammaPriorPDF a b).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ (normalInvGammaPriorPDF_nonneg a b))).mpr
          (hlint.symm ▸ ENNReal.one_lt_top)⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (normalInvGammaPriorPDF_nonneg a b))
        hint_prior.aestronglyMeasurable, hlint, ENNReal.toReal_one]
  · intro κ hκ
    let H : ℝ → ℝ := fun τ ↦ if 0 < τ then τ ^ (-κ / 2) else 0
    have hHm : Measurable H := Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_id.pow_const _) measurable_const
    have hHnn : ∀ τ, 0 ≤ H τ := fun τ ↦ by
      dsimp only [H]; split_ifs with hτ
      · exact (Real.rpow_pos_of_pos hτ _).le
      · exact le_rfl
    have hH_int : Integrable H (TauCeti.Probability.inverseGammaMeasure a b) := by
      rw [integrable_congr ((TauCeti.Probability.ae_pos_inverseGammaMeasure a b).mono
        fun τ hτ ↦ ite_eq_left hτ),
        TauCeti.Probability.integrable_rpow_inverseGammaMeasure_iff ha hb]; linarith
    have hsig_int := (sigmaInvGammaPDFReal_integrable_change_of_vars_iff hHm hHnn).mpr hH_int
    have hfn_nn : ∀ θ : (Fin p → ℝ) × ℝ, 0 ≤ normalInvGammaPriorPDF a b θ * θ.2 ^ (-κ) := fun θ ↦ by
      rcases le_or_gt θ.2 0 with hθ | hθ
      · rw [normalInvGammaPriorPDF_def, sigmaInvGammaPDFReal_of_nonpos a b hθ, zero_mul, zero_mul]
      · exact mul_nonneg (normalInvGammaPriorPDF_nonneg a b θ) (Real.rpow_pos_of_pos hθ _).le
    have hfn_meas : Measurable (fun θ : (Fin p → ℝ) × ℝ ↦
        normalInvGammaPriorPDF (p := p) a b θ * θ.2 ^ (-κ)) :=
      (measurable_normalInvGammaPriorPDF a b).mul (measurable_snd.pow_const _)
    have hlint_lt : ∫⁻ θ : (Fin p → ℝ) × ℝ,
        ENNReal.ofReal (normalInvGammaPriorPDF (p := p) a b θ * θ.2 ^ (-κ)) < ⊤ := by
      rw [Measure.volume_eq_prod, lintegral_prod_symm' _ hfn_meas.ennreal_ofReal]
      have hinner : ∀ σ : ℝ, (∫⁻ β : Fin p → ℝ,
            ENNReal.ofReal (normalInvGammaPriorPDF (p := p) a b (β, σ) * σ ^ (-κ))) =
            ENNReal.ofReal (sigmaInvGammaPDFReal a b σ * H (σ ^ 2)) := fun σ ↦ by
        rcases le_or_gt σ 0 with hσ | hσ
        · simp [normalInvGammaPriorPDF_def, sigmaInvGammaPDFReal_of_nonpos a b hσ]
        · have hpow_eq : σ ^ (-κ) = H (σ ^ 2) := by
            rw [show H (σ ^ 2) = (σ ^ 2) ^ (-κ / 2) from ite_eq_left (sq_pos_of_pos hσ),
              ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]; congr 1; ring
          simp_rw [show ∀ β : Fin p → ℝ,
              ENNReal.ofReal (normalInvGammaPriorPDF a b (β, σ) * σ ^ (-κ)) =
              ENNReal.ofReal (sigmaInvGammaPDFReal a b σ * H (σ ^ 2)) *
                ENNReal.ofReal (condIsoNormalPDFReal σ β) from fun β ↦ by
            rw [normalInvGammaPriorPDF_def, hpow_eq,
              show sigmaInvGammaPDFReal a b σ * condIsoNormalPDFReal σ β * H (σ ^ 2) =
                (sigmaInvGammaPDFReal a b σ * H (σ ^ 2)) * condIsoNormalPDFReal σ β by ring,
              ENNReal.ofReal_mul (mul_nonneg (sigmaInvGammaPDFReal_nonneg a b σ) (hHnn _))]]
          rw [lintegral_const_mul _ (hcm σ), lintegral_condIsoNormalPDFReal_eq_one hσ, mul_one]
      simp_rw [hinner]
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun σ ↦
        mul_nonneg (sigmaInvGammaPDFReal_nonneg a b σ) (hHnn _))).mp hsig_int.hasFiniteIntegral
    exact ⟨hfn_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hfn_nn)).mpr hlint_lt⟩

private lemma pi_gaussianReal_eq_withDensity_condIsoNormal {p : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (Measure.pi fun _ : Fin p ↦
        (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) : Measure ℝ)) =
      volume.withDensity fun β ↦ ENNReal.ofReal (condIsoNormalPDFReal σ β) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  have hvar : v ≠ 0 := fun h ↦ (pow_pos hσ 2).ne' (congrArg NNReal.toReal h)
  have hfac : ∀ _ : Fin p, (gaussianReal 0 v : Measure ℝ) =
      volume.withDensity (gaussianPDF 0 v) := fun _ ↦ gaussianReal_of_var_ne_zero 0 hvar
  rw [show (fun _ : Fin p ↦ (gaussianReal 0 v : Measure ℝ)) =
      fun _ ↦ volume.withDensity (gaussianPDF 0 v) from funext hfac,
    @TauCeti.pi_withDensity (Fin p) _ (fun _ ↦ ℝ) _ (fun _ ↦ (volume : Measure ℝ)) _
      (fun _ ↦ gaussianPDF 0 v) (fun _ ↦ measurable_gaussianPDF 0 v)
      (fun i ↦ by rw [← hfac i]; infer_instance), ← volume_pi]
  refine withDensity_congr_ae (ae_of_all _ fun β ↦ ?_)
  dsimp only
  rw [condIsoNormalPDFReal_def]
  exact (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _).symm

private lemma hasLaw_dotProduct_pi_gaussianReal {p : ℕ} (v : Fin p → ℝ) (σ : ℝ) :
    HasLaw (fun β : Fin p → ℝ ↦ v ⬝ᵥ β)
      (gaussianReal 0 (NNReal.mk ((∑ j : Fin p, v j ^ 2) * σ ^ 2) (by positivity)))
      (Measure.pi fun _ : Fin p ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
  let vσ : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  let μ : Measure (Fin p → ℝ) := Measure.pi fun _ : Fin p ↦ gaussianReal 0 vσ
  have hindep : iIndepFun (fun (j : Fin p) (β : Fin p → ℝ) ↦ v j * β j) μ :=
    (iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).comp
      (fun j u ↦ v j * u) (fun j ↦ measurable_const_mul (v j))
  have hcoord : ∀ j : Fin p, HasLaw (fun β : Fin p → ℝ ↦ v j * β j)
      (gaussianReal 0 (NNReal.mk (v j ^ 2 * σ ^ 2) (by positivity))) μ := fun j ↦ by
    have h0 : HasLaw (fun β : Fin p → ℝ ↦ β j) (gaussianReal 0 vσ) μ :=
      ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
    convert gaussianReal_const_mul h0 (v j) using 2
    · rw [mul_zero]
    · apply NNReal.coe_injective; simp [vσ]
  have hsum : ∀ s : Finset (Fin p),
      HasLaw (∑ j ∈ s, fun β : Fin p → ℝ ↦ v j * β j)
        (gaussianReal 0 (NNReal.mk ((∑ j ∈ s, v j ^ 2) * σ ^ 2) (by positivity))) μ := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_mul]
      have hvar0 : NNReal.mk 0 le_rfl = (0 : ℝ≥0) := rfl
      rw [hvar0, gaussianReal_zero_var]
      exact ⟨aemeasurable_const, by
        change Measure.map (fun _ ↦ (0 : ℝ)) μ = Measure.dirac 0
        rw [Measure.map_const, measure_univ, one_smul]⟩
    | insert j s hj ih =>
      have hind_js := (hindep.indepFun_finsetSum_of_notMem₀
        (fun k ↦ (hcoord k).aemeasurable) hj).symm
      have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_js (hcoord j) ih
      have hvar_eq : NNReal.mk (v j ^ 2 * σ ^ 2) (by positivity) +
          NNReal.mk ((∑ k ∈ s, v k ^ 2) * σ ^ 2) (by positivity) =
          NNReal.mk ((∑ k ∈ insert j s, v k ^ 2) * σ ^ 2) (by positivity) := by
        apply NNReal.coe_injective; simp [Finset.sum_insert hj]; ring
      rw [zero_add, hvar_eq] at hmap; rw [Finset.sum_insert hj]
      exact ⟨(hcoord j).aemeasurable.add ih.aemeasurable, hmap⟩
  simpa only [show (∑ j : Fin p, fun β : Fin p → ℝ ↦ v j * β j) = fun β ↦ v ⬝ᵥ β from
    funext fun β ↦ by simp [dotProduct, Finset.sum_apply]] using hsum Finset.univ

private lemma measureReal_pi_gaussianReal_compl_linRegGoodSet_le {n p : ℕ}
    (x : Fin n → Fin p → ℝ) {σ ω : ℝ} (hσ : 0 < σ) (hω : 0 < ω) :
    (Measure.pi fun _ : Fin p ↦
        gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (linRegGoodSet x ω)ᶜ ≤
      ∑ i : Fin n, if (∑ j : Fin p, x i j ^ 2) = 0 then 0 else
        (4 * Real.sqrt (∑ j : Fin p, x i j ^ 2) / Real.sqrt (2 * Real.pi)) * ω⁻¹ * σ *
          Real.exp (-ω ^ 2 / (8 * (∑ j : Fin p, x i j ^ 2) * σ ^ 2)) := by
  let μ := Measure.pi fun _ : Fin p ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  rw [linRegGoodSet_compl_eq_iUnion]
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  set v : ℝ := ∑ j : Fin p, x i j ^ 2
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hv : v = 0
  · rw [ite_eq_left hv]
    have hxi0 : ∀ j : Fin p, x i j = 0 := fun j ↦ sq_eq_zero_iff.mp (le_antisymm
      (hv ▸ Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)) (sq_nonneg _))
    have hempty : {β : Fin p → ℝ | ω / 2 < |x i ⬝ᵥ β|} = ∅ := by
      ext β; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [show x i ⬝ᵥ β = 0 from by simp [dotProduct, hxi0], abs_zero]; linarith
    rw [hempty, measureReal_empty]
  · rw [ite_eq_right hv]; set s : ℝ := Real.sqrt v
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (lt_of_le_of_ne hv_nn (Ne.symm hv))
    have hvar_eq : NNReal.mk (v * σ ^ 2) (by positivity) =
        NNReal.mk ((s * σ) ^ 2) (sq_nonneg (s * σ)) := by
      apply NNReal.coe_injective; simp [s, mul_pow, Real.sq_sqrt hv_nn]
    have hlaw : HasLaw (fun β : Fin p → ℝ ↦ x i ⬝ᵥ β)
        (gaussianReal 0 (NNReal.mk ((s * σ) ^ 2) (sq_nonneg (s * σ)))) μ := by
      simpa only [← hvar_eq] using hasLaw_dotProduct_pi_gaussianReal (x i) σ
    refine (HasLaw.measureReal_abs_gt_le_of_gaussianReal hlaw (mul_pos hs_pos hσ)
      (half_pos hω)).trans_eq ?_
    rw [show (s * σ) ^ 2 = v * σ ^ 2 from by rw [mul_pow, Real.sq_sqrt hv_nn]]
    field_simp [(lt_of_le_of_ne hv_nn (Ne.symm hv)).ne', hσ.ne', hω.ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']; ring_nf

private lemma integral_sigmaInvGammaPDFReal_mul_rpow_mul_exp_le {n : ℕ} {a b v ω : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hn : 0 < n) (hv : 0 < v) (hω : 1 ≤ ω) :
    Integrable (fun σ : ℝ ↦ if 0 < σ then sigmaInvGammaPDFReal a b σ * σ ^ (-(n : ℝ)) *
        (σ * Real.exp (-ω ^ 2 / (8 * v * σ ^ 2))) else 0) ∧
      ∫ σ : ℝ, (if 0 < σ then sigmaInvGammaPDFReal a b σ * σ ^ (-(n : ℝ)) *
          (σ * Real.exp (-ω ^ 2 / (8 * v * σ ^ 2))) else 0) ≤
        (b ^ a / Real.Gamma a) * Real.Gamma (((n : ℝ) - 1) / 2 + a) *
          (8 * v) ^ (((n : ℝ) - 1) / 2 + a) * ω ^ (-(((n : ℝ) - 1) + 2 * a)) := by
  have hω0 : 0 < ω := lt_of_lt_of_le one_pos hω
  let H : ℝ → ℝ := fun τ ↦
    if 0 < τ then τ ^ (-((n : ℝ) - 1) / 2) * Real.exp (-(ω ^ 2 / (8 * v)) * τ⁻¹) else 0
  have hHm : Measurable H := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_inv))) measurable_const
  have hHnn : ∀ τ, 0 ≤ H τ := fun τ ↦ by
    dsimp only [H]; split_ifs with hτ
    · exact mul_nonneg (Real.rpow_pos_of_pos hτ _).le (Real.exp_pos _).le
    · exact le_rfl
  have hfun_eq : (fun σ : ℝ ↦ if 0 < σ then sigmaInvGammaPDFReal a b σ * σ ^ (-(n : ℝ)) *
        (σ * Real.exp (-ω ^ 2 / (8 * v * σ ^ 2))) else 0) =
      fun σ : ℝ ↦ sigmaInvGammaPDFReal a b σ * H (σ ^ 2) := funext fun σ ↦ by
    rcases le_or_gt σ 0 with hσ | hσ
    · simp [hσ]
    · have hsq : 0 < σ ^ 2 := sq_pos_of_pos hσ
      have hpow : σ ^ (-(n : ℝ)) * σ = (σ ^ 2) ^ (-((n : ℝ) - 1) / 2) := by
        calc σ ^ (-(n : ℝ)) * σ = σ ^ (-(n : ℝ)) * σ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = σ ^ (-(n : ℝ) + 1) := (Real.rpow_add hσ _ _).symm
          _ = (σ ^ (2 : ℝ)) ^ (-((n : ℝ) - 1) / 2) := by
              rw [← Real.rpow_mul hσ.le]; congr 1; ring
          _ = (σ ^ 2) ^ (-((n : ℝ) - 1) / 2) := by rw [Real.rpow_two]
      rw [ite_eq_left hσ, show H (σ ^ 2) = (σ ^ 2) ^ (-((n : ℝ) - 1) / 2) *
          Real.exp (-(ω ^ 2 / (8 * v)) * (σ ^ 2)⁻¹) from ite_eq_left hsq, ← hpow,
        show -ω ^ 2 / (8 * v * σ ^ 2) = -(ω ^ 2 / (8 * v)) * (σ ^ 2)⁻¹ by
          field_simp [hv.ne', hsq.ne']]; ring
  set s : ℝ := ((n : ℝ) - 1) / 2 + a; set r' : ℝ := b + ω ^ 2 / (8 * v)
  have hs : 0 < s := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    dsimp only [s]; linarith
  have hr' : 0 < r' := by dsimp only [r']; positivity
  have hgam_eq : ∀ τ ∈ Ioi (0 : ℝ), (b ^ a / Real.Gamma a * τ ^ (a - 1) * Real.exp (-(b * τ))) *
      H τ⁻¹ = (b ^ a / Real.Gamma a) * (τ ^ (s - 1) * Real.exp (-(r' * τ))) :=
    fun τ (hτ : 0 < τ) ↦ by
      have hH_inv : H τ⁻¹ = τ ^ (((n : ℝ) - 1) / 2) * Real.exp (-(ω ^ 2 / (8 * v) * τ)) := by
        rw [show H τ⁻¹ = (τ⁻¹) ^ (-((n : ℝ) - 1) / 2) * Real.exp (-(ω ^ 2 / (8 * v)) * τ⁻¹⁻¹) from
            ite_eq_left (inv_pos.mpr hτ), inv_inv, Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le]
        congr 2 <;> ring
      have hpow : τ ^ (a - 1) * τ ^ (((n : ℝ) - 1) / 2) = τ ^ (s - 1) := by
        rw [← Real.rpow_add hτ]; congr 1; dsimp only [s]; ring
      have hexp : Real.exp (-(b * τ)) * Real.exp (-(ω ^ 2 / (8 * v) * τ)) =
          Real.exp (-(r' * τ)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [r']; ring
      rw [hH_inv]
      calc _ = (b ^ a / Real.Gamma a) * ((τ ^ (a - 1) * τ ^ (((n : ℝ) - 1) / 2)) *
              (Real.exp (-(b * τ)) * Real.exp (-(ω ^ 2 / (8 * v) * τ)))) := by ring
        _ = _ := by rw [hpow, hexp]
  have hkernel : IntegrableOn (fun τ : ℝ ↦ τ ^ (s - 1) * Real.exp (-(r' * τ))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := s - 1) (b := r')
        (by linarith : (-1 : ℝ) < s - 1) one_pos hr'
  have hint_ig : Integrable H (TauCeti.Probability.inverseGammaMeasure a b) := by
    rw [TauCeti.Probability.inverseGammaMeasure_of_pos ha hb,
      integrable_map_measure hHm.aestronglyMeasurable measurable_inv.aemeasurable,
      TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi ha hb]
    simpa only [smul_eq_mul, Function.comp_def] using
      IntegrableOn.congr_fun (hkernel.const_mul _)
        (fun τ hτ ↦ (hgam_eq τ hτ).symm) measurableSet_Ioi
  have hlhs_meas : AEStronglyMeasurable
      (fun σ ↦ sigmaInvGammaPDFReal a b σ * H (σ ^ 2)) volume :=
    ((measurable_sigmaInvGammaPDFReal a b).mul
      (hHm.comp (measurable_id.pow_const 2))).aestronglyMeasurable
  rw [hfun_eq]
  refine ⟨(sigmaInvGammaPDFReal_integrable_change_of_vars_iff hHm hHnn).mpr hint_ig, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun σ ↦
      mul_nonneg (sigmaInvGammaPDFReal_nonneg a b σ) (hHnn _)) hlhs_meas,
    sigmaInvGammaPDFReal_lintegral_change_of_vars hHm,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hHnn) hHm.aestronglyMeasurable,
    TauCeti.Probability.inverseGammaMeasure_of_pos ha hb,
    integral_map measurable_inv.aemeasurable hHm.aestronglyMeasurable,
    show (fun x ↦ H (Inv.inv x)) = fun τ ↦ H τ⁻¹ from rfl,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hb]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hgam_eq, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hs hr']
  have hinv_le : (1 / r') ^ s ≤ (8 * v / ω ^ 2) ^ s := Real.rpow_le_rpow (by positivity) (by
    rw [one_div, show 8 * v / ω ^ 2 = (ω ^ 2 / (8 * v))⁻¹ by field_simp [hv.ne', hω0.ne']]
    exact inv_anti₀ (by positivity) (by dsimp only [r']; linarith)) hs.le
  have hpow_eq : (8 * v / ω ^ 2) ^ s = (8 * v) ^ s * ω ^ (-(((n : ℝ) - 1) + 2 * a)) := by
    rw [Real.div_rpow (by positivity) (sq_nonneg ω), div_eq_mul_inv,
      ← Real.rpow_natCast ω 2, ← Real.rpow_mul hω0.le, ← Real.rpow_neg hω0.le]
    congr 2; dsimp only [s]; ring
  calc (b ^ a / Real.Gamma a) * ((1 / r') ^ s * Real.Gamma s)
      = (b ^ a / Real.Gamma a) * Real.Gamma s * (1 / r') ^ s := by ring
    _ ≤ (b ^ a / Real.Gamma a) * Real.Gamma s * (8 * v / ω ^ 2) ^ s :=
        mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (div_nonneg (Real.rpow_nonneg hb.le _)
          (Real.Gamma_pos_of_pos ha).le) (Real.Gamma_pos_of_pos hs).le)
    _ = _ := by rw [hpow_eq]; ring

private lemma integral_compl_goodSet_normalInvGamma_le {n p : ℕ} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hn : 0 < n) (x : Fin n → Fin p → ℝ) {ω : ℝ} (hω : 1 ≤ ω) :
    let v : Fin n → ℝ := fun i ↦ ∑ j : Fin p, x i j ^ 2
    let c₀ : Fin n → ℝ := fun i ↦ if v i = 0 then 0 else
      (4 * Real.sqrt (v i) / Real.sqrt (2 * Real.pi)) * ((b ^ a / Real.Gamma a) *
        Real.Gamma (((n : ℝ) - 1) / 2 + a) * (8 * v i) ^ (((n : ℝ) - 1) / 2 + a))
    ∫ θ : (Fin p → ℝ) × ℝ, ((linRegGoodSet x ω)ᶜ ×ˢ Set.univ).indicator
        (fun θ ↦ normalInvGammaPriorPDF a b θ * θ.2 ^ (-(n : ℝ))) θ ≤
      (∑ i : Fin n, c₀ i) * (ω ^ n)⁻¹ := by
  intro v c₀
  have hω0 : 0 < ω := lt_of_lt_of_le one_pos hω
  have hπ := hasLinRegPrior_normalInvGammaPriorPDF (p := p) ha hb
  have hset : MeasurableSet ((linRegGoodSet x ω)ᶜ ×ˢ (Set.univ : Set ℝ)) :=
    (measurableSet_linRegGoodSet x ω).compl.prod MeasurableSet.univ
  have hF_prod : Integrable (fun θ : (Fin p → ℝ) × ℝ ↦ ((linRegGoodSet x ω)ᶜ ×ˢ Set.univ).indicator
      (fun θ ↦ normalInvGammaPriorPDF a b θ * θ.2 ^ (-(n : ℝ))) θ) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using
      (hπ.integrable_inv_rpow n (Nat.cast_nonneg n)).indicator hset
  let term : Fin n → ℝ → ℝ := fun i σ ↦ if 0 < σ then sigmaInvGammaPDFReal a b σ * σ ^ (-(n : ℝ)) *
    (if v i = 0 then 0 else (4 * Real.sqrt (v i) / Real.sqrt (2 * Real.pi)) * ω⁻¹ * σ *
      Real.exp (-ω ^ 2 / (8 * v i * σ ^ 2))) else 0
  have hB_int : ∀ i : Fin n, Integrable (term i) := fun i ↦ by
    by_cases hvi : v i = 0
    · simp [term, hvi]
    · have hv_pos : 0 < v i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hvi)
      refine ((integral_sigmaInvGammaPDFReal_mul_rpow_mul_exp_le ha hb hn hv_pos hω).1.const_mul
        ((4 * Real.sqrt (v i) / Real.sqrt (2 * Real.pi)) * ω⁻¹)).congr
        (ae_of_all _ fun σ ↦ ?_)
      dsimp only [term]; rcases le_or_gt σ 0 with hσ | hσ
      · simp [hσ]
      · simp [hσ, hvi]; ring
  have hpt_outer : ∀ σ : ℝ, (∫ β : Fin p → ℝ, ((linRegGoodSet x ω)ᶜ ×ˢ Set.univ).indicator
      (fun θ ↦ normalInvGammaPriorPDF a b θ * θ.2 ^ (-(n : ℝ))) (β, σ)) ≤
      ∑ i : Fin n, term i σ := fun σ ↦ by
    rcases le_or_gt σ 0 with hσ | hσ
    · have h0 : ∀ β : Fin p → ℝ, ((linRegGoodSet x ω)ᶜ ×ˢ Set.univ).indicator
          (fun θ ↦ normalInvGammaPriorPDF a b θ * θ.2 ^ (-(n : ℝ))) (β, σ) = 0 := fun β ↦ by
        by_cases hmem : (β, σ) ∈ (linRegGoodSet x ω)ᶜ ×ˢ (Set.univ : Set ℝ)
        · rw [Set.indicator_of_mem hmem, normalInvGammaPriorPDF_def,
            sigmaInvGammaPDFReal_of_nonpos a b hσ, zero_mul, zero_mul]
        · rw [Set.indicator_of_notMem hmem]
      simp_rw [h0]; simp [term, hσ]
    · have hslice : (fun β : Fin p → ℝ ↦ ((linRegGoodSet x ω)ᶜ ×ˢ Set.univ).indicator
          (fun θ ↦ normalInvGammaPriorPDF a b θ * θ.2 ^ (-(n : ℝ))) (β, σ)) =
          fun β : Fin p → ℝ ↦ sigmaInvGammaPDFReal a b σ * σ ^ (-(n : ℝ)) *
            ((linRegGoodSet x ω)ᶜ).indicator (condIsoNormalPDFReal σ) β := funext fun β ↦ by
        by_cases hβ : β ∈ (linRegGoodSet x ω)ᶜ
        · rw [Set.indicator_of_mem (⟨hβ, Set.mem_univ _⟩ :
              (β, σ) ∈ (linRegGoodSet x ω)ᶜ ×ˢ (Set.univ : Set ℝ)),
            Set.indicator_of_mem hβ, normalInvGammaPriorPDF_def]; ring
        · rw [Set.indicator_of_notMem
              (fun h : (β, σ) ∈ (linRegGoodSet x ω)ᶜ ×ˢ Set.univ ↦ hβ h.1),
            Set.indicator_of_notMem hβ, mul_zero]
      have hint_cond : Integrable (condIsoNormalPDFReal (p := p) σ) := by
        rw [show condIsoNormalPDFReal (p := p) σ =
            fun β ↦ ∏ j : Fin p, gaussianPDFReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) (β j) from
          funext (condIsoNormalPDFReal_def σ)]
        exact Integrable.fintype_prod fun _ ↦ integrable_gaussianPDFReal 0 _
      have hmeas_eq : ∫ β : Fin p → ℝ, ((linRegGoodSet x ω)ᶜ).indicator (condIsoNormalPDFReal σ) β =
          (Measure.pi fun _ : Fin p ↦
            gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).real (linRegGoodSet x ω)ᶜ := by
        rw [pi_gaussianReal_eq_withDensity_condIsoNormal hσ, measureReal_def,
          withDensity_apply _ (measurableSet_linRegGoodSet x ω).compl,
          ← ofReal_integral_eq_lintegral_ofReal hint_cond.integrableOn
            (ae_of_all _ (condIsoNormalPDFReal_nonneg σ)),
          ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_linRegGoodSet x ω).compl
            fun _ _ ↦ condIsoNormalPDFReal_nonneg σ _),
          integral_indicator (measurableSet_linRegGoodSet x ω).compl]
      rw [hslice, integral_const_mul, hmeas_eq, show ∑ i : Fin n, term i σ =
          sigmaInvGammaPDFReal a b σ * σ ^ (-(n : ℝ)) * ∑ i : Fin n, if v i = 0 then 0 else
            (4 * Real.sqrt (v i) / Real.sqrt (2 * Real.pi)) * ω⁻¹ * σ *
              Real.exp (-ω ^ 2 / (8 * v i * σ ^ 2)) from by
        dsimp only [term]; simp_rw [ite_eq_left hσ, ← Finset.mul_sum]]
      exact mul_le_mul_of_nonneg_left (measureReal_pi_gaussianReal_compl_linRegGoodSet_le x hσ hω0)
        (mul_nonneg (sigmaInvGammaPDFReal_nonneg a b σ) (Real.rpow_pos_of_pos hσ _).le)
  have hterm_le : ∀ i : Fin n, ∫ σ : ℝ, term i σ ≤ c₀ i * (ω ^ n)⁻¹ := fun i ↦ by
    by_cases hvi : v i = 0
    · simp [term, c₀, hvi]
    · have hv_pos : 0 < v i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hvi)
      have heq_i : term i = fun σ : ℝ ↦ (4 * Real.sqrt (v i) / Real.sqrt (2 * Real.pi)) * ω⁻¹ *
          (if 0 < σ then sigmaInvGammaPDFReal a b σ * σ ^ (-(n : ℝ)) *
            (σ * Real.exp (-ω ^ 2 / (8 * v i * σ ^ 2))) else 0) := funext fun σ ↦ by
        dsimp only [term]; rcases le_or_gt σ 0 with hσ | hσ
        · simp [hσ]
        · simp [hσ, hvi]; ring
      rw [heq_i, integral_const_mul]
      have hcore := (integral_sigmaInvGammaPDFReal_mul_rpow_mul_exp_le ha hb hn hv_pos hω).2
      have hpow_comb : ω⁻¹ * ω ^ (-(((n : ℝ) - 1) + 2 * a)) ≤ (ω ^ n)⁻¹ := by
        have h1 : ω⁻¹ * ω ^ (-(((n : ℝ) - 1) + 2 * a)) = ω ^ (-((n : ℝ) + 2 * a)) := by
          rw [← Real.rpow_neg_one ω, ← Real.rpow_add hω0]; congr 1; ring
        rw [h1, ← Real.rpow_natCast ω n, ← Real.rpow_neg hω0.le]
        exact Real.rpow_le_rpow_of_exponent_le hω (by linarith)
      have hc₀_nn : 0 ≤ c₀ i := by
        dsimp only [c₀]; rw [ite_eq_right hvi]
        have hGam : 0 < Real.Gamma (((n : ℝ) - 1) / 2 + a) := by
          have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
          exact Real.Gamma_pos_of_pos (by linarith)
        have hGama : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha; positivity
      calc _ ≤ (4 * Real.sqrt (v i) / Real.sqrt (2 * Real.pi)) * ω⁻¹ *
              ((b ^ a / Real.Gamma a) * Real.Gamma (((n : ℝ) - 1) / 2 + a) *
                (8 * v i) ^ (((n : ℝ) - 1) / 2 + a) * ω ^ (-(((n : ℝ) - 1) + 2 * a))) :=
            mul_le_mul_of_nonneg_left hcore (by positivity)
        _ = c₀ i * (ω⁻¹ * ω ^ (-(((n : ℝ) - 1) + 2 * a))) := by
            dsimp only [c₀]; rw [ite_eq_right hvi]; ring
        _ ≤ c₀ i * (ω ^ n)⁻¹ := mul_le_mul_of_nonneg_left hpow_comb hc₀_nn
  calc ∫ θ : (Fin p → ℝ) × ℝ, ((linRegGoodSet x ω)ᶜ ×ˢ Set.univ).indicator
          (fun θ ↦ normalInvGammaPriorPDF a b θ * θ.2 ^ (-(n : ℝ))) θ
      = ∫ σ : ℝ, ∫ β : Fin p → ℝ, ((linRegGoodSet x ω)ᶜ ×ˢ Set.univ).indicator
          (fun θ ↦ normalInvGammaPriorPDF a b θ * θ.2 ^ (-(n : ℝ))) (β, σ) := by
        rw [Measure.volume_eq_prod]; exact integral_prod_symm _ hF_prod
    _ ≤ ∫ σ : ℝ, ∑ i : Fin n, term i σ := integral_mono hF_prod.integral_prod_right
        (integrable_finsetSum Finset.univ fun i _ ↦ hB_int i) hpt_outer
    _ = ∑ i : Fin n, ∫ σ : ℝ, term i σ := integral_finsetSum Finset.univ fun i _ ↦ hB_int i
    _ ≤ ∑ i : Fin n, c₀ i * (ω ^ n)⁻¹ := Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = (∑ i : Fin n, c₀ i) * (ω ^ n)⁻¹ := by rw [← Finset.sum_mul]

/-- Under the Normal--Inverse-Gamma prior (`0 < a`, `0 < b`), heavy-tailed errors, and the
outlier sample-size condition, the complement integral `linRegI2 (normalInvGammaPriorPDF a b)`
converges to `0` as `ω → +∞`. -/
theorem tendsto_linRegI2_zero_of_normalInvGammaPrior {n p : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {b₀ : Fin n → ℝ} (hO : t.SampleSizeCondition n (linRegOutlierSet b₀))
    (x : Fin n → Fin p → ℝ) {a₀ : Fin n → ℝ} {y : Fin n → ℝ → ℝ}
    (hy : IsLinRegOutlierPath a₀ b₀ y) :
    Tendsto (linRegI2 (normalInvGammaPriorPDF a b) f t x y b₀) atTop (𝓝 0) := by
  have hπ := hasLinRegPrior_normalInvGammaPriorPDF (p := p) ha hb
  set O := linRegOutlierSet b₀
  rcases O.eq_empty_or_nonempty with hO_empty | ⟨i₀, _⟩
  · exact tendsto_linRegI2_zero_of_empty_outlierSet hπ hf hO hO_empty x hy
  · have hn : 0 < n := Fin.pos i₀
    set m₀ := linRegLimitMarginal (normalInvGammaPriorPDF a b) f t x (fun i ↦ y i 0) O
    have hm₀ : 0 < m₀ := linRegLimitMarginal_pos hπ hf hO x (fun i ↦ y i 0)
    obtain ⟨C, hC, hI2_ev⟩ := linRegI2_le_of_eventually hπ hf hO x hy
    let v : Fin n → ℝ := fun i ↦ ∑ j : Fin p, x i j ^ 2
    let c₀ : Fin n → ℝ := fun i ↦ if v i = 0 then 0 else
      (4 * Real.sqrt (v i) / Real.sqrt (2 * Real.pi)) * ((b ^ a / Real.Gamma a) *
        Real.Gamma (((n : ℝ) - 1) / 2 + a) * (8 * v i) ^ (((n : ℝ) - 1) / 2 + a))
    have hlem2 := (tendsto_inv_pow_mul_prod_inv_errorPDF hf hO hn
      (fun _ hi ↦ one_le_of_mem_linRegOutlierSet hi)).const_mul (m₀⁻¹ * C ^ n * ∑ i : Fin n, c₀ i)
    rw [mul_zero] at hlem2
    refine squeeze_zero' (Eventually.of_forall fun ω ↦ linRegI2_nonneg hπ hf hO x hy ω) ?_ hlem2
    filter_upwards [eventually_ge_atTop (1 : ℝ), hI2_ev] with ω hω hI2
    have hprod_nn : 0 ≤ ∏ i ∈ O, (f (2 * b₀ i * ω))⁻¹ :=
      Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (hf.nonneg _)
    calc linRegI2 (normalInvGammaPriorPDF a b) f t x y b₀ ω
        ≤ m₀⁻¹ * C ^ n * (∏ i ∈ O, (f (2 * b₀ i * ω))⁻¹) *
            ∫ θ : (Fin p → ℝ) × ℝ, ((linRegGoodSet x ω)ᶜ ×ˢ Set.univ).indicator
              (fun θ ↦ normalInvGammaPriorPDF a b θ * θ.2 ^ (-(n : ℝ))) θ := hI2
      _ ≤ m₀⁻¹ * C ^ n * (∏ i ∈ O, (f (2 * b₀ i * ω))⁻¹) * ((∑ i : Fin n, c₀ i) * (ω ^ n)⁻¹) :=
          mul_le_mul_of_nonneg_left (integral_compl_goodSet_normalInvGamma_le ha hb hn x hω)
            (mul_nonneg (mul_nonneg (inv_nonneg.mpr hm₀.le) (pow_nonneg hC.le _)) hprod_nn)
      _ = (m₀⁻¹ * C ^ n * ∑ i : Fin n, c₀ i) * ((ω ^ n)⁻¹ * ∏ i ∈ O, (f (2 * b₀ i * ω))⁻¹) := by
          ring

end NormalInvGammaPrior

/-! ### 2. Properness, Robustness Theorem, and Intended-Domain Witnesses -/

section MainTheoremsAndWitnesses

/-- Under heavy-tailed errors, the Normal--Inverse-Gamma prior (`0 < a`, `0 < b`), and the
outlier sample-size condition, both the finite-sample and limiting unnormalized integrands are
integrable with strictly positive marginals, and both posterior measures are probability measures
for every observation vector `y : Fin n → ℝ`. -/
theorem linReg_proper_of_normalInvGammaPrior {n p : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {O : Finset (Fin n)} (hO : t.SampleSizeCondition n O)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    Integrable (linRegUnnormIntegrand (normalInvGammaPriorPDF a b) f x y) ∧
      0 < linRegMarginal (normalInvGammaPriorPDF a b) f x y ∧
      Integrable (linRegLimitUnnormIntegrand (normalInvGammaPriorPDF a b) f t x y O) ∧
      0 < linRegLimitMarginal (normalInvGammaPriorPDF a b) f t x y O ∧
      IsProbabilityMeasure (linRegPosteriorMeasure (normalInvGammaPriorPDF a b) f x y) ∧
      IsProbabilityMeasure (linRegLimitPosteriorMeasure (normalInvGammaPriorPDF a b) f t x y O) :=
  linReg_proper_of_hasLinRegPrior (hasLinRegPrior_normalInvGammaPriorPDF ha hb) hf hO x y

/-- Under heavy-tailed errors, the Normal--Inverse-Gamma prior (`0 < a`, `0 < b`), and the
outlier sample-size condition, along any outlier path `IsLinRegOutlierPath a₀ b₀ y`:
(a) `m_ω(y) / ∏_{i ∈ O} f(y_i) → m(y_{Oᶜ})`,
(b) `π_ω(β, σ | y) → π(β, σ | y_{Oᶜ})` pointwise for all `β ∈ ℝᵖ` and `σ > 0`,
(c) the posterior densities converge in `L¹` and the posterior probability measures converge weakly
    in `ProbabilityMeasure ((Fin p → ℝ) × ℝ)`. -/
theorem linReg_robustness_of_normalInvGammaPrior {n p : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} {t : ErrorTailType} (hf : IsHeavyTailedErrorPDF f t)
    {b₀ : Fin n → ℝ} (hO : t.SampleSizeCondition n (linRegOutlierSet b₀))
    (x : Fin n → Fin p → ℝ) {a₀ : Fin n → ℝ} {y : Fin n → ℝ → ℝ}
    (hy : IsLinRegOutlierPath a₀ b₀ y) :
    Tendsto (fun ω : ℝ ↦
        linRegMarginal (normalInvGammaPriorPDF a b) f x (fun i ↦ y i ω) /
          ∏ i ∈ linRegOutlierSet b₀, f (y i ω)) atTop
        (𝓝 (linRegLimitMarginal (normalInvGammaPriorPDF a b) f t x (fun i ↦ y i 0)
          (linRegOutlierSet b₀))) ∧
      (∀ (β : Fin p → ℝ) (σ : ℝ), 0 < σ → Tendsto
        (fun ω : ℝ ↦
          linRegPosteriorDensity (normalInvGammaPriorPDF a b) f x (fun i ↦ y i ω) (β, σ))
        atTop (𝓝 (linRegLimitPosteriorDensity (normalInvGammaPriorPDF a b) f t x (fun i ↦ y i 0)
          (linRegOutlierSet b₀) (β, σ)))) ∧
      (Tendsto (fun ω : ℝ ↦ ∫ θ : (Fin p → ℝ) × ℝ,
          |linRegPosteriorDensity (normalInvGammaPriorPDF a b) f x (fun i ↦ y i ω) θ -
            linRegLimitPosteriorDensity (normalInvGammaPriorPDF a b) f t x (fun i ↦ y i 0)
              (linRegOutlierSet b₀) θ|) atTop (𝓝 0) ∧
       Tendsto (fun ω : ℝ ↦ @Measure.toProbabilityMeasure ((Fin p → ℝ) × ℝ) _
          (linRegPosteriorMeasure (normalInvGammaPriorPDF a b) f x (fun i ↦ y i ω))
          (isProbabilityMeasure_linRegPosteriorMeasure
            (hasLinRegPrior_normalInvGammaPriorPDF ha hb) hf x (fun i ↦ y i ω))) atTop
        (𝓝 (@Measure.toProbabilityMeasure ((Fin p → ℝ) × ℝ) _
          (linRegLimitPosteriorMeasure (normalInvGammaPriorPDF a b) f t x (fun i ↦ y i 0)
            (linRegOutlierSet b₀))
          (isProbabilityMeasure_linRegLimitPosteriorMeasure
            (hasLinRegPrior_normalInvGammaPriorPDF ha hb) hf hO x (fun i ↦ y i 0))))) :=
  linReg_robustness_of_tendsto_I2_zero (hasLinRegPrior_normalInvGammaPriorPDF ha hb) hf hO x hy
    (tendsto_linRegI2_zero_of_normalInvGammaPrior ha hb hf hO x hy)

/-- Concrete intended-domain witness for Student's `t` (`ν = 2`) linear regression with `n = 4`,
`p = 2`, `1` outlier (`|O| = 1 < 4 / 3`, `|Oᶜ| = 3 > 2 * 1`), and Normal--Inverse-Gamma prior
parameters `a = 2, b = 1`, satisfying posterior properness and all three convergence conclusions
simultaneously. -/
theorem studentT_linReg_robustness_witness :
    let x : Fin 4 → Fin 2 → ℝ := fun i j ↦ if j = 0 then 1 else (i : ℝ) + 1
    let a₀ : Fin 4 → ℝ := fun _ ↦ 1
    let b₀ : Fin 4 → ℝ := fun i ↦ if i = 3 then 1 else 0
    let y : Fin 4 → ℝ → ℝ := fun i ω ↦ if i = 3 then 1 + ω else 1
    let π := normalInvGammaPriorPDF (p := 2) 2 1
    let f := TauCeti.Probability.studentTPDFReal 2
    let t := ErrorTailType.regularlyVarying
      (Real.Gamma ((2 + 1) / 2) * (2 : ℝ) ^ ((2 : ℝ) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (2 / 2))) 2
    HasLinRegPrior π ∧ IsHeavyTailedErrorPDF f t ∧ (linRegOutlierSet b₀).Nonempty ∧
      t.SampleSizeCondition 4 (linRegOutlierSet b₀) ∧ IsLinRegOutlierPath a₀ b₀ y ∧
      (∀ ω, Integrable (linRegUnnormIntegrand π f x (fun i ↦ y i ω)) ∧
        0 < linRegMarginal π f x (fun i ↦ y i ω)) ∧
      Integrable (linRegLimitUnnormIntegrand π f t x (fun i ↦ y i 0) (linRegOutlierSet b₀)) ∧
      0 < linRegLimitMarginal π f t x (fun i ↦ y i 0) (linRegOutlierSet b₀) ∧
      Tendsto (fun ω ↦ linRegMarginal π f x (fun i ↦ y i ω) /
          ∏ i ∈ linRegOutlierSet b₀, f (y i ω))
        atTop (𝓝 (linRegLimitMarginal π f t x (fun i ↦ y i 0) (linRegOutlierSet b₀))) ∧
      (∀ β : Fin 2 → ℝ, ∀ σ : ℝ, 0 < σ →
        Tendsto (fun ω ↦ linRegPosteriorDensity π f x (fun i ↦ y i ω) (β, σ))
          atTop (𝓝 (linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0)
            (linRegOutlierSet b₀) (β, σ)))) ∧
      Tendsto (fun ω ↦ ∫ θ, |linRegPosteriorDensity π f x (fun i ↦ y i ω) θ -
          linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) (linRegOutlierSet b₀) θ|)
        atTop (𝓝 0) := by
  intro x a₀ b₀ y π f t
  have ha : (0 : ℝ) < 2 := by norm_num
  have hb : (0 : ℝ) < 1 := by norm_num
  have hf : IsHeavyTailedErrorPDF f t := isHeavyTailedErrorPDF_studentTPDFReal (by norm_num)
  have hO_eq : linRegOutlierSet b₀ = {3} := by ext i; fin_cases i <;> simp [b₀]
  have hO : t.SampleSizeCondition 4 (linRegOutlierSet b₀) := by
    rw [ErrorTailType.sampleSizeCondition_regularlyVarying, hO_eq, Finset.card_singleton,
      show (Finset.univ \ ({3} : Finset (Fin 4))).card = 3 by decide]; norm_num
  have hy := isLinRegOutlierPath_single (3 : Fin 4)
  have hprop := fun ω ↦ linReg_proper_of_normalInvGammaPrior ha hb hf hO x (fun i ↦ y i ω)
  have hprop0 := linReg_proper_of_normalInvGammaPrior ha hb hf hO x (fun i ↦ y i 0)
  obtain ⟨hA, hB, hC1, _⟩ := linReg_robustness_of_normalInvGammaPrior ha hb hf hO x hy
  exact ⟨hasLinRegPrior_normalInvGammaPriorPDF ha hb, hf,
    by rw [hO_eq]; exact ⟨3, Finset.mem_singleton_self 3⟩, hO, hy,
    fun ω ↦ ⟨(hprop ω).1, (hprop ω).2.1⟩, hprop0.2.2.1, hprop0.2.2.2.1, hA, hB, hC1⟩

/-- Concrete intended-domain witness for LPTN (`ρ = Φ(1) ∈ (2Φ(1) - 1, 1)`) linear regression with
`n = 2`, `p = 2`, `1` outlier (`|O| = 1 ≤ 1 = |Oᶜ|`), and Normal--Inverse-Gamma prior parameters
`a = 2, b = 1`, satisfying posterior properness and all three convergence conclusions
simultaneously. -/
theorem lptn_linReg_robustness_witness :
    let x : Fin 2 → Fin 2 → ℝ := fun i j ↦ if j = 0 then 1 else (i : ℝ) + 1
    let a₀ : Fin 2 → ℝ := fun _ ↦ 1
    let b₀ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    let y : Fin 2 → ℝ → ℝ := fun i ω ↦ if i = 1 then 1 + ω else 1
    let ρ : ℝ := cdf (gaussianReal 0 1) 1
    let π := normalInvGammaPriorPDF (p := 2) 2 1
    let f := lptnPDFReal ρ
    let t := ErrorTailType.logRegularlyVarying
      (gaussianPDFReal 0 1 (lptnThreshold ρ) * lptnThreshold ρ *
        (Real.log (lptnThreshold ρ)) ^ (lptnLambda ρ + 1))
      (lptnLambda ρ)
    HasLinRegPrior π ∧ IsHeavyTailedErrorPDF f t ∧ (linRegOutlierSet b₀).Nonempty ∧
      t.SampleSizeCondition 2 (linRegOutlierSet b₀) ∧ IsLinRegOutlierPath a₀ b₀ y ∧
      (∀ ω, Integrable (linRegUnnormIntegrand π f x (fun i ↦ y i ω)) ∧
        0 < linRegMarginal π f x (fun i ↦ y i ω)) ∧
      Integrable (linRegLimitUnnormIntegrand π f t x (fun i ↦ y i 0) (linRegOutlierSet b₀)) ∧
      0 < linRegLimitMarginal π f t x (fun i ↦ y i 0) (linRegOutlierSet b₀) ∧
      Tendsto (fun ω ↦ linRegMarginal π f x (fun i ↦ y i ω) /
          ∏ i ∈ linRegOutlierSet b₀, f (y i ω))
        atTop (𝓝 (linRegLimitMarginal π f t x (fun i ↦ y i 0) (linRegOutlierSet b₀))) ∧
      (∀ β : Fin 2 → ℝ, ∀ σ : ℝ, 0 < σ →
        Tendsto (fun ω ↦ linRegPosteriorDensity π f x (fun i ↦ y i ω) (β, σ))
          atTop (𝓝 (linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0)
            (linRegOutlierSet b₀) (β, σ)))) ∧
      Tendsto (fun ω ↦ ∫ θ, |linRegPosteriorDensity π f x (fun i ↦ y i ω) θ -
          linRegLimitPosteriorDensity π f t x (fun i ↦ y i 0) (linRegOutlierSet b₀) θ|)
        atTop (𝓝 0) := by
  intro x a₀ b₀ y ρ π f t
  have ha : (0 : ℝ) < 2 := by norm_num
  have hb : (0 : ℝ) < 1 := by norm_num
  have hρ : ρ ∈ Set.Ioo (2 * cdf (gaussianReal 0 1) 1 - 1) 1 :=
    ⟨by linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1],
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1⟩
  have hf : IsHeavyTailedErrorPDF f t := isHeavyTailedErrorPDF_lptnPDFReal hρ
  have hO_eq : linRegOutlierSet b₀ = {1} := by ext i; fin_cases i <;> simp [b₀]
  have hO : t.SampleSizeCondition 2 (linRegOutlierSet b₀) := by
    rw [ErrorTailType.sampleSizeCondition_logRegularlyVarying, hO_eq, Finset.card_singleton,
      show (Finset.univ \ ({1} : Finset (Fin 2))).card = 1 by decide]
  have hy := isLinRegOutlierPath_single (1 : Fin 2)
  have hprop := fun ω ↦ linReg_proper_of_normalInvGammaPrior ha hb hf hO x (fun i ↦ y i ω)
  have hprop0 := linReg_proper_of_normalInvGammaPrior ha hb hf hO x (fun i ↦ y i 0)
  obtain ⟨hA, hB, hC1, _⟩ := linReg_robustness_of_normalInvGammaPrior ha hb hf hO x hy
  exact ⟨hasLinRegPrior_normalInvGammaPriorPDF ha hb, hf,
    by rw [hO_eq]; exact ⟨1, Finset.mem_singleton_self 1⟩, hO, hy,
    fun ω ↦ ⟨(hprop ω).1, (hprop ω).2.1⟩, hprop0.2.2.1, hprop0.2.2.2.1, hA, hB, hC1⟩

end MainTheoremsAndWitnesses

end Papers.arxiv_2501_06349

end
