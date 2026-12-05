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

public import Papers.arxiv_2501_06349.GammaGLMSetup
public import Papers.arxiv_2501_06349.LinearRegressionRobustness
public import TauCeti.Probability.Distributions.LogNormal.Basic

import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# Robustness Characterization under Alternative Independent Priors (`arXiv:2501.06349`)

Formalization of the alternative prior assumption, posterior properness, exponential tail decay of
`I₂(ω)`, and asymptotic robustness characterization in Appendix D (`\label{sec:alternativeprior}`,
`\label{ass:prioralternative}`) of Philippe Gagnon, *Simple proof of robustness for Bayesian
heavy-tailed linear regression models* (`arXiv:2501.06349`), together with concrete inverse-gamma
and log-normal scale prior instantiations and intended-domain witnesses.

## Main declarations

* `ProbabilityTheory.HasFiniteInverseMomentsPrior`,
  `ProbabilityTheory.hasFiniteInverseMomentsPrior_iff`,
  `ProbabilityTheory.HasFiniteInverseMomentsPrior.integrable`,
  `ProbabilityTheory.HasFiniteInverseMomentsPrior.integrable_sq_inv_rpow`,
  `ProbabilityTheory.hasFiniteInverseMomentsPrior_iff_sq_inv_rpow`:
  finite-inverse-moment regularity on a positive scale prior density `πσ : ℝ → ℝ` and its
  equivalence with finite inverse moments of `σ²`.
* `ProbabilityTheory.indepPriorPDF`, `ProbabilityTheory.indepPriorPDF_def`,
  `ProbabilityTheory.indepPriorPDF_nonneg`, `ProbabilityTheory.measurable_indepPriorPDF`:
  independent product prior density `π(β, σ) = πβ(β) * πσ(σ)` on `(Fin p → ℝ) × ℝ`.
* `ProbabilityTheory.IsAlternativeLinRegPrior`,
  `ProbabilityTheory.isAlternativeLinRegPrior_iff`,
  `ProbabilityTheory.IsAlternativeLinRegPrior.hasLinRegPrior`:
  Assumption 5 (`\label{ass:prioralternative}`), combining independent sub-exponential regression
  coefficients (`IsSubExponentialPriorGLM`) and a finite-inverse-moment scale prior
  (`HasFiniteInverseMomentsPrior`), and its reduction to `HasLinRegPrior`.
* `ProbabilityTheory.hasFiniteInverseMomentsPrior_sigmaInvGammaPDFReal`,
  `ProbabilityTheory.hasFiniteInverseMomentsPrior_logNormalPDFReal`:
  concrete instantiations for inverse-gamma squared scale and log-normal scale priors.
* `ProbabilityTheory.linReg_proper_of_alternativePrior`,
  `ProbabilityTheory.tendsto_linRegI2_zero_of_alternativePrior`,
  `ProbabilityTheory.linReg_robustness_of_alternativePrior`:
  posterior properness, complement integral decay `I₂(ω) → 0`, and full asymptotic robustness
  characterization (marginal equivalence, pointwise posterior density convergence, `L¹` Scheffé
  convergence, and weak convergence in `ProbabilityMeasure ((Fin p → ℝ) × ℝ)`) under the
  alternative prior.
* `ProbabilityTheory.alternativePrior_linReg_robustness_witness`,
  `ProbabilityTheory.logNormal_alternativePrior_linReg_robustness_witness`:
  concrete intended-domain witnesses with `n = 4`, `p = 2`, Student's `t` (`ν = 2`) errors, one
  outlier, standard normal regression coefficients, and both inverse-gamma squared-scale and
  log-normal scale priors.

## Source correspondence

* Section 1 (`\label{sec:intro}`) scale-prior discussion and Appendix D, Assumption 5
  (`\label{ass:prioralternative}`): `HasFiniteInverseMomentsPrior`,
  `hasFiniteInverseMomentsPrior_iff`, `indepPriorPDF`, `IsAlternativeLinRegPrior`,
  `isAlternativeLinRegPrior_iff`, `IsAlternativeLinRegPrior.hasLinRegPrior`,
  `hasFiniteInverseMomentsPrior_sigmaInvGammaPDFReal`,
  `hasFiniteInverseMomentsPrior_logNormalPDFReal`.
* Appendix D (`\label{sec:alternativeprior}`): `linReg_proper_of_alternativePrior`,
  `tendsto_linRegI2_zero_of_alternativePrior`, `linReg_robustness_of_alternativePrior`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2501_06349

/-! ### 1. Alternative Independent Prior (`\label{ass:prioralternative}`) -/

section AlternativePriorSetup

/-- Regularity and finite-inverse-moment condition on a positive scale prior density `πσ : ℝ → ℝ`:
measurability, nonnegativity, support on `σ > 0`, unit total mass, and `∫ σ, πσ σ * σ ^ (-κ) < ∞`
for every `κ ≥ 0`. -/
structure HasFiniteInverseMomentsPrior (πσ : ℝ → ℝ) : Prop where
  /-- Borel measurability of `πσ`. -/
  measurable : Measurable πσ
  /-- Pointwise nonnegativity of `πσ`. -/
  nonneg : ∀ σ, 0 ≤ πσ σ
  /-- Vanishing on the nonpositive half-line `σ ≤ 0`. -/
  support_pos : ∀ σ, σ ≤ 0 → πσ σ = 0
  /-- Normalization `∫ σ, πσ σ = 1` with respect to Lebesgue measure on `ℝ`. -/
  integral_eq_one : ∫ σ : ℝ, πσ σ = 1
  /-- Finiteness of all nonnegative-order inverse moments of `σ`. -/
  integrable_inv_rpow : ∀ κ : ℝ, 0 ≤ κ → Integrable (fun σ : ℝ ↦ πσ σ * σ ^ (-κ))

/-- Conjunction characterization of `ProbabilityTheory.HasFiniteInverseMomentsPrior`. -/
theorem hasFiniteInverseMomentsPrior_iff (πσ : ℝ → ℝ) :
    HasFiniteInverseMomentsPrior πσ ↔
      Measurable πσ ∧ (∀ σ, 0 ≤ πσ σ) ∧ (∀ σ, σ ≤ 0 → πσ σ = 0) ∧
        (∫ σ : ℝ, πσ σ = 1) ∧
        ∀ κ : ℝ, 0 ≤ κ → Integrable (fun σ : ℝ ↦ πσ σ * σ ^ (-κ)) :=
  ⟨fun h ↦ ⟨h.measurable, h.nonneg, h.support_pos, h.integral_eq_one, h.integrable_inv_rpow⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace HasFiniteInverseMomentsPrior

/-- A scale prior density satisfying `HasFiniteInverseMomentsPrior` is Lebesgue integrable. -/
theorem integrable {πσ : ℝ → ℝ} (hπσ : HasFiniteInverseMomentsPrior πσ) : Integrable πσ :=
  Integrable.of_integral_ne_zero (by rw [hπσ.integral_eq_one]; exact one_ne_zero)

/-- Under `HasFiniteInverseMomentsPrior πσ`, the squared scale `σ²` has finite inverse moments
`𝔼[(σ²) ^ (-κ)] < ∞` for all `κ > 0` under the probability law with density `πσ`. -/
theorem integrable_sq_inv_rpow {πσ : ℝ → ℝ} (hπσ : HasFiniteInverseMomentsPrior πσ)
    {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun σ : ℝ ↦ (σ ^ 2) ^ (-κ))
      (volume.withDensity fun σ ↦ ENNReal.ofReal (πσ σ)) := by
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hπσ.measurable.aemeasurable
    (ae_of_all _ hπσ.nonneg)]
  refine (hπσ.integrable_inv_rpow (2 * κ) (by linarith)).congr (ae_of_all _ fun σ ↦ ?_)
  rcases le_or_gt σ 0 with hσ | hσ
  · simp [hπσ.support_pos σ hσ]
  · simp only [smul_eq_mul]
    congr 1
    rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
    congr 1
    ring

end HasFiniteInverseMomentsPrior

/-- Characterization of `HasFiniteInverseMomentsPrior πσ` in terms of finite positive-order
inverse moments of the squared scale `σ²` under `volume.withDensity (ENNReal.ofReal ∘ πσ)`. -/
theorem hasFiniteInverseMomentsPrior_iff_sq_inv_rpow (πσ : ℝ → ℝ) :
    HasFiniteInverseMomentsPrior πσ ↔
      Measurable πσ ∧ (∀ σ, 0 ≤ πσ σ) ∧ (∀ σ, σ ≤ 0 → πσ σ = 0) ∧
        (∫ σ : ℝ, πσ σ = 1) ∧
        ∀ κ : ℝ, 0 < κ →
          Integrable (fun σ : ℝ ↦ (σ ^ 2) ^ (-κ))
            (volume.withDensity fun σ ↦ ENNReal.ofReal (πσ σ)) := by
  constructor
  · intro h
    exact ⟨h.measurable, h.nonneg, h.support_pos, h.integral_eq_one,
      fun _ hκ ↦ h.integrable_sq_inv_rpow hκ⟩
  · rintro ⟨hm, hnn, hsupp, hint1, hsq⟩
    refine ⟨hm, hnn, hsupp, hint1, fun κ hκ ↦ ?_⟩
    rcases eq_or_lt_of_le hκ with rfl | hκ_pos
    · have hint : Integrable πσ :=
        Integrable.of_integral_ne_zero (by rw [hint1]; exact one_ne_zero)
      simpa using hint
    · have hκ2 := hsq (κ / 2) (half_pos hκ_pos)
      rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hm.aemeasurable
        (ae_of_all _ hnn)] at hκ2
      refine hκ2.congr (ae_of_all _ fun σ ↦ ?_)
      rcases le_or_gt σ 0 with hσ | hσ
      · simp [hsupp σ hσ]
      · simp only [smul_eq_mul]
        congr 1
        rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
        congr 1
        ring

/-- Independent product prior density `π(β, σ) = πβ(β) * πσ(σ)` on `(Fin p → ℝ) × ℝ`. -/
def indepPriorPDF {p : ℕ} (πβ : (Fin p → ℝ) → ℝ) (πσ : ℝ → ℝ) (θ : (Fin p → ℝ) × ℝ) : ℝ :=
  πβ θ.1 * πσ θ.2

/-- Unfolding identity for `ProbabilityTheory.indepPriorPDF`. -/
theorem indepPriorPDF_def {p : ℕ} (πβ : (Fin p → ℝ) → ℝ) (πσ : ℝ → ℝ) (θ : (Fin p → ℝ) × ℝ) :
    indepPriorPDF πβ πσ θ = πβ θ.1 * πσ θ.2 := rfl

/-- Pointwise nonnegativity of `indepPriorPDF` when both marginal densities are nonnegative. -/
theorem indepPriorPDF_nonneg {p : ℕ} {πβ : (Fin p → ℝ) → ℝ} {πσ : ℝ → ℝ}
    (hβ : ∀ β, 0 ≤ πβ β) (hσ : ∀ σ, 0 ≤ πσ σ) (θ : (Fin p → ℝ) × ℝ) :
    0 ≤ indepPriorPDF πβ πσ θ :=
  mul_nonneg (hβ θ.1) (hσ θ.2)

/-- Borel measurability of `indepPriorPDF` when both marginal densities are measurable. -/
@[fun_prop]
theorem measurable_indepPriorPDF {p : ℕ} {πβ : (Fin p → ℝ) → ℝ} {πσ : ℝ → ℝ}
    (hβ : Measurable πβ) (hσ : Measurable πσ) :
    Measurable (indepPriorPDF πβ πσ) :=
  (hβ.comp measurable_fst).mul (hσ.comp measurable_snd)

/-- Alternative linear-regression prior assumption: `(β, σ)` are independent with density
`indepPriorPDF πβ πσ`, the coordinates of `β` are independent and sub-exponential
(`IsSubExponentialPriorGLM πβ`), and the scale prior `πσ` is supported on `(0, ∞)` with finite
inverse moments of all nonnegative orders (`HasFiniteInverseMomentsPrior πσ`). -/
structure IsAlternativeLinRegPrior {p : ℕ} (πβ : (Fin p → ℝ) → ℝ) (πσ : ℝ → ℝ) : Prop where
  /-- Independent sub-exponential prior density for the regression coefficients `β`. -/
  beta_subExp : IsSubExponentialPriorGLM πβ
  /-- Finite-inverse-moment positive prior density for the error scale `σ`. -/
  sigma_invMom : HasFiniteInverseMomentsPrior πσ

/-- Conjunction characterization of `ProbabilityTheory.IsAlternativeLinRegPrior`. -/
theorem isAlternativeLinRegPrior_iff {p : ℕ} (πβ : (Fin p → ℝ) → ℝ) (πσ : ℝ → ℝ) :
    IsAlternativeLinRegPrior πβ πσ ↔
      IsSubExponentialPriorGLM πβ ∧ HasFiniteInverseMomentsPrior πσ :=
  ⟨fun h ↦ ⟨h.beta_subExp, h.sigma_invMom⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Any prior satisfying `IsAlternativeLinRegPrior πβ πσ` induces a joint linear-regression prior
satisfying `HasLinRegPrior (indepPriorPDF πβ πσ)`. -/
theorem IsAlternativeLinRegPrior.hasLinRegPrior {p : ℕ} {πβ : (Fin p → ℝ) → ℝ} {πσ : ℝ → ℝ}
    (hπ : IsAlternativeLinRegPrior πβ πσ) :
    HasLinRegPrior (indepPriorPDF πβ πσ) := by
  refine
    { measurable := measurable_indepPriorPDF hπ.beta_subExp.measurable hπ.sigma_invMom.measurable
      nonneg := indepPriorPDF_nonneg hπ.beta_subExp.nonneg hπ.sigma_invMom.nonneg
      support_pos := fun β σ hσ ↦ by
        rw [indepPriorPDF_def, hπ.sigma_invMom.support_pos σ hσ, mul_zero]
      integral_eq_one := ?_
      integrable_inv_rpow := ?_ }
  · rw [Measure.volume_eq_prod]
    have heq : indepPriorPDF πβ πσ = fun θ : (Fin p → ℝ) × ℝ ↦ πβ θ.1 * πσ θ.2 :=
      funext (indepPriorPDF_def πβ πσ)
    rw [heq, integral_prod_mul, hπ.beta_subExp.integral_eq_one, hπ.sigma_invMom.integral_eq_one,
      mul_one]
  · intro κ hκ
    rw [Measure.volume_eq_prod]
    have heq : (fun θ : (Fin p → ℝ) × ℝ ↦ indepPriorPDF πβ πσ θ * θ.2 ^ (-κ)) =
        fun θ : (Fin p → ℝ) × ℝ ↦ πβ θ.1 * (πσ θ.2 * θ.2 ^ (-κ)) := funext fun θ ↦ by
      rw [indepPriorPDF_def, mul_assoc]
    rw [heq]
    exact hπ.beta_subExp.integrable.mul_prod (hπ.sigma_invMom.integrable_inv_rpow κ hκ)

/-! ### 2. Concrete Scale Prior Instantiations -/

/-- For `a > 0` and `b > 0`, the inverse-gamma-induced scale density `sigmaInvGammaPDFReal a b`
satisfies `HasFiniteInverseMomentsPrior`. -/
theorem hasFiniteInverseMomentsPrior_sigmaInvGammaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasFiniteInverseMomentsPrior (sigmaInvGammaPDFReal a b) := by
  refine
    { measurable := measurable_sigmaInvGammaPDFReal a b
      nonneg := sigmaInvGammaPDFReal_nonneg a b
      support_pos := fun _ hσ ↦ sigmaInvGammaPDFReal_of_nonpos a b hσ
      integral_eq_one := integral_sigmaInvGammaPDFReal_eq_one ha hb
      integrable_inv_rpow := fun κ hκ ↦ ?_ }
  let H : ℝ → ℝ := fun τ ↦ if 0 < τ then τ ^ (-κ / 2) else 0
  have hHm : Measurable H := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_id.pow_const _) measurable_const
  have hHnn : ∀ τ, 0 ≤ H τ := fun τ ↦ by
    dsimp only [H]
    split_ifs with hτ
    · exact (Real.rpow_pos_of_pos hτ _).le
    · exact le_rfl
  have hH_int : Integrable H (TauCeti.Probability.inverseGammaMeasure a b) := by
    rw [integrable_congr ((TauCeti.Probability.ae_pos_inverseGammaMeasure a b).mono
      fun τ hτ ↦ ite_eq_left hτ),
      TauCeti.Probability.integrable_rpow_inverseGammaMeasure_iff ha hb]
    linarith
  have hfun_eq : (fun σ : ℝ ↦ sigmaInvGammaPDFReal a b σ * σ ^ (-κ)) =
      fun σ : ℝ ↦ sigmaInvGammaPDFReal a b σ * H (σ ^ 2) := funext fun σ ↦ by
    rcases le_or_gt σ 0 with hσ | hσ
    · simp [sigmaInvGammaPDFReal_of_nonpos a b hσ]
    · congr 1
      rw [show H (σ ^ 2) = (σ ^ 2) ^ (-κ / 2) from ite_eq_left (sq_pos_of_pos hσ),
        ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
      congr 1
      ring
  have hIoi : (fun σ : ℝ ↦ ENNReal.ofReal (sigmaInvGammaPDFReal a b σ * H (σ ^ 2))) =
      (Ioi (0 : ℝ)).indicator (fun σ ↦ ENNReal.ofReal (2 * σ) *
        (TauCeti.Probability.inverseGammaPDF a b (σ ^ 2) * ENNReal.ofReal (H (σ ^ 2)))) := by
    funext σ
    rcases le_or_gt σ 0 with hσ | hσ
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
    funext τ
    rcases le_or_gt τ 0 with hτ | hτ
    · rw [Set.indicator_of_notMem (not_lt.mpr hτ),
        TauCeti.Probability.inverseGammaPDF_of_nonpos hτ, zero_mul]
    · rw [Set.indicator_of_mem hτ]
  have hlint : ∫⁻ σ : ℝ, ENNReal.ofReal (sigmaInvGammaPDFReal a b σ * H (σ ^ 2)) =
      ∫⁻ τ : ℝ, ENNReal.ofReal (H τ) ∂(TauCeti.Probability.inverseGammaMeasure a b) := by
    rw [hIoi, lintegral_indicator measurableSet_Ioi, hmap, ← lintegral_indicator measurableSet_Ioi,
      ← hind, TauCeti.Probability.inverseGammaMeasure_eq_withDensity a b,
      lintegral_withDensity_eq_lintegral_mul₀
        (TauCeti.Probability.measurable_inverseGammaPDF a b).aemeasurable
        hHm.ennreal_ofReal.aemeasurable]
    rfl
  rw [hfun_eq]
  refine ⟨((measurable_sigmaInvGammaPDFReal a b).mul
      (hHm.comp (measurable_id.pow_const 2))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun σ ↦
    mul_nonneg (sigmaInvGammaPDFReal_nonneg a b σ) (hHnn _)), hlint]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hHnn)).mp hH_int.hasFiniteIntegral

/-- For any log-mean `m : ℝ` and nonzero log-variance `v : ℝ≥0`, the log-normal density
`TauCeti.Probability.logNormalPDFReal m v` satisfies `HasFiniteInverseMomentsPrior`. -/
theorem hasFiniteInverseMomentsPrior_logNormalPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    HasFiniteInverseMomentsPrior (TauCeti.Probability.logNormalPDFReal m v) := by
  have hmeas := TauCeti.Probability.measurable_logNormalPDFReal m v
  have hnn := TauCeti.Probability.logNormalPDFReal_nonneg m v
  have hlaw : TauCeti.Probability.logNormalMeasure m v =
      volume.withDensity fun σ ↦ ENNReal.ofReal (TauCeti.Probability.logNormalPDFReal m v σ) := by
    rw [TauCeti.Probability.logNormalMeasure_eq_withDensity m hv]
    congr 1; funext σ; exact TauCeti.Probability.logNormalPDF_eq_ofReal m v σ
  refine
    { measurable := hmeas
      nonneg := hnn
      support_pos := fun _ hσ ↦ TauCeti.Probability.logNormalPDFReal_of_nonpos hσ m v
      integral_eq_one := ?_
      integrable_inv_rpow := fun κ _ ↦ ?_ }
  · have h1 := TauCeti.Probability.integral_withDensity_ofReal (μ := volume) hmeas.aemeasurable
      (ae_of_all _ hnn) (fun _ : ℝ ↦ (1 : ℝ))
    rw [← hlaw, integral_const, probReal_univ, one_smul] at h1
    simpa only [smul_eq_mul, mul_one] using h1.symm
  · have hint := TauCeti.Probability.integrable_rpow_logNormalMeasure m v (-κ)
    rw [hlaw, TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas.aemeasurable
      (ae_of_all _ hnn)] at hint
    simpa only [smul_eq_mul] using hint

end AlternativePriorSetup

/-! ### 3. Properness, Exponential Decay of `I₂`, and Robustness Theorem -/

section MainTheorems

/-- Under heavy-tailed errors, an alternative independent prior `IsAlternativeLinRegPrior πβ πσ`,
and the outlier sample-size condition, both the finite-sample and limiting unnormalized integrands
are integrable with strictly positive marginals, and both posterior measures are probability
measures for every observation vector `y : Fin n → ℝ`. -/
theorem linReg_proper_of_alternativePrior {n p : ℕ} {πβ : (Fin p → ℝ) → ℝ} {πσ : ℝ → ℝ}
    (hπ : IsAlternativeLinRegPrior πβ πσ) {f : ℝ → ℝ} {t : ErrorTailType}
    (hf : IsHeavyTailedErrorPDF f t) {O : Finset (Fin n)} (hO : t.SampleSizeCondition n O)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    Integrable (linRegUnnormIntegrand (indepPriorPDF πβ πσ) f x y) ∧
      0 < linRegMarginal (indepPriorPDF πβ πσ) f x y ∧
      Integrable (linRegLimitUnnormIntegrand (indepPriorPDF πβ πσ) f t x y O) ∧
      0 < linRegLimitMarginal (indepPriorPDF πβ πσ) f t x y O ∧
      IsProbabilityMeasure (linRegPosteriorMeasure (indepPriorPDF πβ πσ) f x y) ∧
      IsProbabilityMeasure (linRegLimitPosteriorMeasure (indepPriorPDF πβ πσ) f t x y O) :=
  linReg_proper_of_hasLinRegPrior hπ.hasLinRegPrior hf hO x y

/-- Under `IsAlternativeLinRegPrior πβ πσ`, heavy-tailed errors, and the outlier sample-size
condition, the complement integral `linRegI2 (indepPriorPDF πβ πσ)` converges to `0` as
`ω → +∞`. -/
theorem tendsto_linRegI2_zero_of_alternativePrior {n p : ℕ} {πβ : (Fin p → ℝ) → ℝ} {πσ : ℝ → ℝ}
    (hπ : IsAlternativeLinRegPrior πβ πσ) {f : ℝ → ℝ} {t : ErrorTailType}
    (hf : IsHeavyTailedErrorPDF f t) {b : Fin n → ℝ}
    (hO : t.SampleSizeCondition n (linRegOutlierSet b)) (x : Fin n → Fin p → ℝ)
    {a : Fin n → ℝ} {y : Fin n → ℝ → ℝ} (hy : IsLinRegOutlierPath a b y) :
    Tendsto (linRegI2 (indepPriorPDF πβ πσ) f t x y b) atTop (𝓝 0) := by
  have hπLR := hπ.hasLinRegPrior
  set O := linRegOutlierSet b
  set m₀ := linRegLimitMarginal (indepPriorPDF πβ πσ) f t x (fun i ↦ y i 0) O
  have hm₀ : 0 < m₀ := linRegLimitMarginal_pos hπLR hf hO x (fun i ↦ y i 0)
  obtain ⟨C, hC, hI2_ev⟩ := linRegI2_le_of_eventually hπLR hf hO x hy
  have hPprob : IsProbabilityMeasure (priorMeasureGLM πβ) := hπ.beta_subExp.isProbabilityMeasure
  obtain ⟨C₀, hC₀, c₀, hc₀, htail⟩ := exists_measureReal_iUnion_abs_sum_mul_gt_half_eventually_le
    (P := priorMeasureGLM πβ) (β := fun j β ↦ β j) hπ.beta_subExp.indep_priorMeasureGLM
    (fun j ↦ (measurable_pi_apply j).aestronglyMeasurable)
    hπ.beta_subExp.subExp_priorMeasureGLM x
  set Eσ : ℝ := ∫ σ : ℝ, πσ σ * σ ^ (-(n : ℝ))
  have hEσ_nn : 0 ≤ Eσ := integral_nonneg fun σ ↦ by
    rcases le_or_gt σ 0 with hσ | hσ
    · rw [Pi.zero_apply, hπ.sigma_invMom.support_pos σ hσ, zero_mul]
    · rw [Pi.zero_apply]
      exact mul_nonneg (hπ.sigma_invMom.nonneg σ) (Real.rpow_pos_of_pos hσ _).le
  have hfac : ∀ ω : ℝ,
      ∫ θ : (Fin p → ℝ) × ℝ, ((linRegGoodSet x ω)ᶜ ×ˢ Set.univ).indicator
          (fun θ ↦ indepPriorPDF πβ πσ θ * θ.2 ^ (-(n : ℝ))) θ =
        (priorMeasureGLM πβ).real (⋃ i : Fin n, {β : Fin p → ℝ | ω / 2 < |∑ j, x i j * β j|}) *
          Eσ := fun ω ↦ by
    have hpt : (fun θ : (Fin p → ℝ) × ℝ ↦ ((linRegGoodSet x ω)ᶜ ×ˢ Set.univ).indicator
          (fun θ ↦ indepPriorPDF πβ πσ θ * θ.2 ^ (-(n : ℝ))) θ) =
        fun θ : (Fin p → ℝ) × ℝ ↦
          ((linRegGoodSet x ω)ᶜ.indicator πβ θ.1) * (πσ θ.2 * θ.2 ^ (-(n : ℝ))) :=
      funext fun θ ↦ by
        by_cases hβ : θ.1 ∈ (linRegGoodSet x ω)ᶜ
        · rw [Set.indicator_of_mem (⟨hβ, Set.mem_univ _⟩ :
              θ ∈ (linRegGoodSet x ω)ᶜ ×ˢ (Set.univ : Set ℝ)),
            Set.indicator_of_mem hβ, indepPriorPDF_def, mul_assoc]
        · rw [Set.indicator_of_notMem
              (fun h : θ ∈ (linRegGoodSet x ω)ᶜ ×ˢ (Set.univ : Set ℝ) ↦ hβ h.1),
            Set.indicator_of_notMem hβ, zero_mul]
    have hmeas_eq : ∫ β : Fin p → ℝ, (linRegGoodSet x ω)ᶜ.indicator πβ β =
        (priorMeasureGLM πβ).real (⋃ i : Fin n, {β : Fin p → ℝ | ω / 2 < |∑ j, x i j * β j|}) := by
      have hset_eq : (linRegGoodSet x ω)ᶜ =
          ⋃ i : Fin n, {β : Fin p → ℝ | ω / 2 < |∑ j, x i j * β j|} := by
        rw [linRegGoodSet_compl_eq_iUnion]
        rfl
      rw [← hset_eq, priorMeasureGLM_def, measureReal_def,
        withDensity_apply _ (measurableSet_linRegGoodSet x ω).compl,
        ← ofReal_integral_eq_lintegral_ofReal hπ.beta_subExp.integrable.integrableOn
          (ae_of_all _ hπ.beta_subExp.nonneg),
        ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_linRegGoodSet x ω).compl
          fun _ _ ↦ hπ.beta_subExp.nonneg _),
        integral_indicator (measurableSet_linRegGoodSet x ω).compl]
    rw [hpt, Measure.volume_eq_prod,
      integral_prod_mul (f := (linRegGoodSet x ω)ᶜ.indicator πβ)
        (g := fun σ : ℝ ↦ πσ σ * σ ^ (-(n : ℝ))),
      hmeas_eq]
  have hlim := (tendsto_prod_inv_errorPDF_mul_exp_neg hf (O := O)
    (fun _ hi ↦ one_le_of_mem_linRegOutlierSet hi) hc₀).const_mul (m₀⁻¹ * C ^ n * C₀ * Eσ)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun ω ↦ linRegI2_nonneg hπLR hf hO x hy ω) ?_ hlim
  filter_upwards [hI2_ev, htail] with ω hI2 htail_ω
  have hprod_nn : 0 ≤ ∏ i ∈ O, (f (2 * b i * ω))⁻¹ :=
    Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (hf.nonneg _)
  calc linRegI2 (indepPriorPDF πβ πσ) f t x y b ω
      ≤ m₀⁻¹ * C ^ n * (∏ i ∈ O, (f (2 * b i * ω))⁻¹) *
          ∫ θ : (Fin p → ℝ) × ℝ, ((linRegGoodSet x ω)ᶜ ×ˢ Set.univ).indicator
            (fun θ ↦ indepPriorPDF πβ πσ θ * θ.2 ^ (-(n : ℝ))) θ := hI2
    _ = m₀⁻¹ * C ^ n * (∏ i ∈ O, (f (2 * b i * ω))⁻¹) *
          ((priorMeasureGLM πβ).real
            (⋃ i : Fin n, {β : Fin p → ℝ | ω / 2 < |∑ j, x i j * β j|}) * Eσ) := by
          rw [hfac ω]
    _ ≤ m₀⁻¹ * C ^ n * (∏ i ∈ O, (f (2 * b i * ω))⁻¹) * (C₀ * Real.exp (-c₀ * ω) * Eσ) := by
          gcongr
    _ = (m₀⁻¹ * C ^ n * C₀ * Eσ) * ((∏ i ∈ O, (f (2 * b i * ω))⁻¹) * Real.exp (-c₀ * ω)) := by
          ring

/-- Under heavy-tailed errors, an alternative independent prior `IsAlternativeLinRegPrior πβ πσ`,
and the outlier sample-size condition, along any outlier path `IsLinRegOutlierPath a b y`:
(a) `m_ω(y) / ∏_{i ∈ O} f(y_i) → m(y_{Oᶜ})`,
(b) `π_ω(β, σ | y) → π(β, σ | y_{Oᶜ})` pointwise for all `β ∈ ℝᵖ` and `σ > 0`,
(c) the posterior densities converge in `L¹` and the posterior probability measures converge weakly
    in `ProbabilityMeasure ((Fin p → ℝ) × ℝ)`. -/
theorem linReg_robustness_of_alternativePrior {n p : ℕ} {πβ : (Fin p → ℝ) → ℝ} {πσ : ℝ → ℝ}
    (hπ : IsAlternativeLinRegPrior πβ πσ) {f : ℝ → ℝ} {t : ErrorTailType}
    (hf : IsHeavyTailedErrorPDF f t) {b : Fin n → ℝ}
    (hO : t.SampleSizeCondition n (linRegOutlierSet b)) (x : Fin n → Fin p → ℝ)
    {a : Fin n → ℝ} {y : Fin n → ℝ → ℝ} (hy : IsLinRegOutlierPath a b y) :
    Tendsto (fun ω : ℝ ↦
        linRegMarginal (indepPriorPDF πβ πσ) f x (fun i ↦ y i ω) /
          ∏ i ∈ linRegOutlierSet b, f (y i ω)) atTop
        (𝓝 (linRegLimitMarginal (indepPriorPDF πβ πσ) f t x (fun i ↦ y i 0)
          (linRegOutlierSet b))) ∧
      (∀ (β : Fin p → ℝ) (σ : ℝ), 0 < σ → Tendsto
        (fun ω : ℝ ↦
          linRegPosteriorDensity (indepPriorPDF πβ πσ) f x (fun i ↦ y i ω) (β, σ))
        atTop (𝓝 (linRegLimitPosteriorDensity (indepPriorPDF πβ πσ) f t x (fun i ↦ y i 0)
          (linRegOutlierSet b) (β, σ)))) ∧
      (Tendsto (fun ω : ℝ ↦ ∫ θ : (Fin p → ℝ) × ℝ,
          |linRegPosteriorDensity (indepPriorPDF πβ πσ) f x (fun i ↦ y i ω) θ -
            linRegLimitPosteriorDensity (indepPriorPDF πβ πσ) f t x (fun i ↦ y i 0)
              (linRegOutlierSet b) θ|) atTop (𝓝 0) ∧
       Tendsto (fun ω : ℝ ↦ @Measure.toProbabilityMeasure ((Fin p → ℝ) × ℝ) _
          (linRegPosteriorMeasure (indepPriorPDF πβ πσ) f x (fun i ↦ y i ω))
          (isProbabilityMeasure_linRegPosteriorMeasure hπ.hasLinRegPrior hf x (fun i ↦ y i ω)))
        atTop (𝓝 (@Measure.toProbabilityMeasure ((Fin p → ℝ) × ℝ) _
          (linRegLimitPosteriorMeasure (indepPriorPDF πβ πσ) f t x (fun i ↦ y i 0)
            (linRegOutlierSet b))
          (isProbabilityMeasure_linRegLimitPosteriorMeasure hπ.hasLinRegPrior hf hO x
            (fun i ↦ y i 0))))) :=
  linReg_robustness_of_tendsto_I2_zero hπ.hasLinRegPrior hf hO x hy
    (tendsto_linRegI2_zero_of_alternativePrior hπ hf hO x hy)

end MainTheorems

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete intended-domain witness for heavy-tailed linear regression under the alternative
independent prior: `n = 4`, `p = 2`, Student's `t` (`ν = 2`) error density, `1` outlier,
independent standard normal regression coefficients (`gaussianProductPriorGLM 2`), and
inverse-gamma squared scale (`sigmaInvGammaPDFReal 2 1`), satisfying all hypotheses, posterior
properness, and all asymptotic robustness conclusions simultaneously. -/
theorem alternativePrior_linReg_robustness_witness :
    let x : Fin 4 → Fin 2 → ℝ := fun i j ↦ if j = 0 then 1 else (i : ℝ) + 1
    let a₀ : Fin 4 → ℝ := fun _ ↦ 1
    let b₀ : Fin 4 → ℝ := fun i ↦ if i = 3 then 1 else 0
    let y : Fin 4 → ℝ → ℝ := fun i ω ↦ if i = 3 then 1 + ω else 1
    let πβ := gaussianProductPriorGLM 2
    let πσ := sigmaInvGammaPDFReal 2 1
    let π := indepPriorPDF πβ πσ
    let f := TauCeti.Probability.studentTPDFReal 2
    let t := ErrorTailType.regularlyVarying
      (Real.Gamma ((2 + 1) / 2) * (2 : ℝ) ^ ((2 : ℝ) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (2 / 2))) 2
    IsAlternativeLinRegPrior πβ πσ ∧ IsHeavyTailedErrorPDF f t ∧ (linRegOutlierSet b₀).Nonempty ∧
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
  intro x a₀ b₀ y πβ πσ π f t
  have hπ : IsAlternativeLinRegPrior πβ πσ :=
    ⟨isSubExponentialPriorGLM_gaussianProductPriorGLM 2,
      hasFiniteInverseMomentsPrior_sigmaInvGammaPDFReal (by norm_num) (by norm_num)⟩
  have hf : IsHeavyTailedErrorPDF f t := isHeavyTailedErrorPDF_studentTPDFReal (by norm_num)
  have hO_eq : linRegOutlierSet b₀ = {3} := by ext i; fin_cases i <;> simp [b₀]
  have hO : t.SampleSizeCondition 4 (linRegOutlierSet b₀) := by
    rw [ErrorTailType.sampleSizeCondition_regularlyVarying, hO_eq, Finset.card_singleton,
      show (Finset.univ \ ({3} : Finset (Fin 4))).card = 3 by decide]
    norm_num
  have hy := isLinRegOutlierPath_single (3 : Fin 4)
  have hprop := fun ω ↦ linReg_proper_of_alternativePrior hπ hf hO x (fun i ↦ y i ω)
  have hprop0 := linReg_proper_of_alternativePrior hπ hf hO x (fun i ↦ y i 0)
  obtain ⟨hA, hB, hC1, _⟩ := linReg_robustness_of_alternativePrior hπ hf hO x hy
  exact ⟨hπ, hf, by rw [hO_eq]; exact ⟨3, Finset.mem_singleton_self 3⟩, hO, hy,
    fun ω ↦ ⟨(hprop ω).1, (hprop ω).2.1⟩, hprop0.2.2.1, hprop0.2.2.2.1, hA, hB, hC1⟩

/-- Concrete intended-domain witness for heavy-tailed linear regression under the alternative
independent prior with a log-normal scale prior: `n = 4`, `p = 2`, Student's `t` (`ν = 2`) error
density, `1` outlier, independent standard normal regression coefficients
(`gaussianProductPriorGLM 2`), and standard log-normal error scale
(`TauCeti.Probability.logNormalPDFReal 0 1`). -/
theorem logNormal_alternativePrior_linReg_robustness_witness :
    let x : Fin 4 → Fin 2 → ℝ := fun i j ↦ if j = 0 then 1 else (i : ℝ) + 1
    let a₀ : Fin 4 → ℝ := fun _ ↦ 1
    let b₀ : Fin 4 → ℝ := fun i ↦ if i = 3 then 1 else 0
    let y : Fin 4 → ℝ → ℝ := fun i ω ↦ if i = 3 then 1 + ω else 1
    let πβ := gaussianProductPriorGLM 2
    let πσ := TauCeti.Probability.logNormalPDFReal 0 1
    let π := indepPriorPDF πβ πσ
    let f := TauCeti.Probability.studentTPDFReal 2
    let t := ErrorTailType.regularlyVarying
      (Real.Gamma ((2 + 1) / 2) * (2 : ℝ) ^ ((2 : ℝ) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (2 / 2))) 2
    IsAlternativeLinRegPrior πβ πσ ∧ IsHeavyTailedErrorPDF f t ∧ (linRegOutlierSet b₀).Nonempty ∧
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
  intro x a₀ b₀ y πβ πσ π f t
  have hπ : IsAlternativeLinRegPrior πβ πσ :=
    ⟨isSubExponentialPriorGLM_gaussianProductPriorGLM 2,
      hasFiniteInverseMomentsPrior_logNormalPDFReal 0 one_ne_zero⟩
  have hf : IsHeavyTailedErrorPDF f t := isHeavyTailedErrorPDF_studentTPDFReal (by norm_num)
  have hO_eq : linRegOutlierSet b₀ = {3} := by ext i; fin_cases i <;> simp [b₀]
  have hO : t.SampleSizeCondition 4 (linRegOutlierSet b₀) := by
    rw [ErrorTailType.sampleSizeCondition_regularlyVarying, hO_eq, Finset.card_singleton,
      show (Finset.univ \ ({3} : Finset (Fin 4))).card = 3 by decide]
    norm_num
  have hy := isLinRegOutlierPath_single (3 : Fin 4)
  have hprop := fun ω ↦ linReg_proper_of_alternativePrior hπ hf hO x (fun i ↦ y i ω)
  have hprop0 := linReg_proper_of_alternativePrior hπ hf hO x (fun i ↦ y i 0)
  obtain ⟨hA, hB, hC1, _⟩ := linReg_robustness_of_alternativePrior hπ hf hO x hy
  exact ⟨hπ, hf, by rw [hO_eq]; exact ⟨3, Finset.mem_singleton_self 3⟩, hO, hy,
    fun ω ↦ ⟨(hprop ω).1, (hprop ω).2.1⟩, hprop0.2.2.1, hprop0.2.2.2.1, hA, hB, hC1⟩

end Witness

end Papers.arxiv_2501_06349

end
