module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wataru Nozawa, "Mean-Field Analysis and Optimal
   Control of a Dynamic Rating and Matchmaking System", arXiv:2512.22038v1,
   https://arxiv.org/abs/2512.22038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2512_22038.TransitionAlgebra

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.MeasureTheory.Constructions.EuclideanSpace
import TauCeti.Probability.Distributions.Gaussian.LowDimension

/-!
# Kinetic Modeling and Mean-Field Gaussian Closure (`arxiv-2512.22038`)

Formalization of the microscopic skill and matchmaking kernels, centered bivariate Gaussian state
carrier, weak Boltzmann / McKean--Vlasov kinetic evolution, preservation of Gaussianity, and
exact moment transition laws for Wataru Nozawa, *Mean-Field Analysis and Optimal Control of a
Dynamic Rating and Matchmaking System* (`arXiv:2512.22038v1`).

## Main declarations

* **Skill drift & matchmaking kernels**:
  `Papers.arxiv_2512_22038.MeanFieldRating.skillTransitionKernel`,
  `skillTransitionKernel_comp_gaussianReal`, `matchingKernel`, `matchingKernel_zero_sigma`,
  `matchingKernel_one_eta`, `gaussianPDFReal_matchingKernel`, `matchingKernel_eq_withDensity`,
  `matchingKernel_comp_gaussianReal`, `compProd_matchingKernel_eq_bivariateGaussian`,
  `covariance_compProd_matchingKernel`, `corr_compProd_matchingKernel`, `hasLaw_matchScore`,
  `hasLaw_pair_matchScore`, `corr_matchScore`.
* **Centered bivariate Gaussian carrier & disintegration**: `bivariateGaussianCov`,
  `bivariateProdEquiv`, `bivariateGaussian`, `IsCenteredBivariateGaussian`,
  `isCenteredBivariateGaussian_of_isGaussian`, `condDistrib_fst_snd_bivariateGaussian`.
* **Weak Boltzmann / McKean--Vlasov kinetic evolution**: `condSkillGivenRating`,
  `boltzmannCouplingMeasure`, `boltzmannPreScalingMap`, `boltzmannUnscaledStep`,
  `boltzmannPreScalingStd`, `boltzmannScaleFactor`, `boltzmannStep`, `boltzmannTrajectory`,
  `integral_boltzmannStep`, `integral_boltzmannStep_of_bounded`.
* **Gaussian closure & accuracy transition dynamics**: `boltzmannStep_isCenteredBivariateGaussian`,
  `boltzmannTrajectory_isCenteredBivariateGaussian`, `variance_fst_boltzmannStep`,
  `variance_snd_boltzmannUnscaledStep`, `variance_snd_boltzmannStep`,
  `covariance_boltzmannStep`, `corr_boltzmannStep`, `boltzmannStep_bivariateGaussianCov`,
  `boltzmannTrajectory_eq_bivariateGaussianCov`.

## Source correspondence

* `main_1225.tex`:
  * Section 2.1 (Eqs. (1), (3), (4), (5), (6), lines 222–328):
    `skillTransitionKernel`, `matchingKernel`, `hasLaw_matchScore`, `corr_matchScore`.
  * Section 2.2 (Eqs. (7)–(8), lines 329–394):
    `gaussianPDFReal_matchingKernel`, `matchingKernel_zero_sigma`, `boltzmannStep`,
    `integral_boltzmannStep`.
  * Section 2.3, Proposition 2.2 (lines 399–427) and Appendix A (lines 1015–1041):
    `boltzmannStep_isCenteredBivariateGaussian`, `boltzmannTrajectory_isCenteredBivariateGaussian`.
  * Section 2.3, Theorem 2.3 (lines 442–461) and Appendix A.4 (lines 1286–1375):
    `variance_fst_boltzmannStep`, `variance_snd_boltzmannUnscaledStep`,
    `variance_snd_boltzmannStep`, `covariance_boltzmannStep`, `corr_boltzmannStep`,
    `boltzmannStep_bivariateGaussianCov`.

## Formalization Notes

Under the degenerate initial rating normalization `\sigma_0 = 0` (lines 216–217 and 436–437),
correlation is undefined and the paper sets `r_0 := 0` by convention; accordingly, Theorem 2.3
includes `σ = 0 → r = 0` so that the initial degenerate law `N(0, 1) ⊗ δ_0` reproduces the
`r = 0` transition formula.
-/

public section

namespace Papers.arxiv_2512_22038.MeanFieldRating

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace

/-! ### Private Measure and Gaussian Helpers -/

private lemma map_const_add_sqrt_mul_gaussianReal {v : ℝ≥0} (a c : ℝ) (hc : 0 ≤ c) :
    (gaussianReal 0 v).map (fun x ↦ a + Real.sqrt c * x) =
      gaussianReal a (Real.toNNReal c * v) := by
  rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero]
  congr 1; apply NNReal.coe_injective; simp [Real.sq_sqrt hc, Real.coe_toNNReal c hc]

private lemma map_prod_compProd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν₁ : Measure α) [SFinite ν₁] (ν₂ : Measure β) [IsFiniteMeasure ν₂]
    (κ : Kernel α γ) [IsSFiniteKernel κ] (g : α → β → γ)
    (hg : Measurable (fun p : α × β ↦ g p.1 p.2)) (hκ : ∀ a, ν₂.map (g a) = κ a) :
    (ν₁.prod ν₂).map (fun p : α × β ↦ (p.1, g p.1 p.2)) = ν₁ ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (measurable_fst.prodMk hg) hs,
    Measure.prod_apply (hs.preimage (measurable_fst.prodMk hg)), Measure.compProd_apply hs]
  refine lintegral_congr fun a ↦ ?_
  have hga : Measurable (g a) := hg.comp measurable_prodMk_left
  rw [← hκ a, Measure.map_apply hga (measurable_prodMk_left hs)]; rfl

private lemma comp_comap_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel β γ) (μ : Measure α) {f : α → β} (hf : Measurable f) :
    κ.comap f hf ∘ₘ μ = κ ∘ₘ (μ.map f) := by
  ext s hs
  rw [Measure.bind_apply hs (by fun_prop), Measure.bind_apply hs (by fun_prop),
    MeasureTheory.lintegral_map (κ.measurable_coe hs) hf]; rfl

private lemma integral_id_prod_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E} {ν : Measure F}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable id μ)
    (hν : Integrable id ν) (hmμ : ∫ x, x ∂μ = 0) (hmν : ∫ y, y ∂ν = 0) :
    ∫ p, p ∂(μ.prod ν) = 0 := by
  have hint : Integrable (id : E × F → E × F) (μ.prod ν) := (hμ.comp_fst ν).prodMk (hν.comp_snd μ)
  ext
  · have hf := (ContinuousLinearMap.fst ℝ E F).integral_comp_id_comm hint
    rw [ContinuousLinearMap.coe_fst'] at hf
    rw [← hf, integral_prod (fun p : E × F ↦ p.1) (hμ.comp_fst ν)]; simp [hmμ]
  · have hs := (ContinuousLinearMap.snd ℝ E F).integral_comp_id_comm hint
    rw [ContinuousLinearMap.coe_snd'] at hs
    rw [← hs, integral_prod (fun p : E × F ↦ p.2) (hν.comp_snd μ)]; simp [hmν]

private lemma cov_fst_snd_of_prod {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Φ : Ω → α × β} (hΦ : HasLaw Φ (μ.prod ν) P) {f : α → ℝ} {g : β → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    cov[fun ω ↦ f (Φ ω).1, fun ω ↦ g (Φ ω).2; P] = 0 := by
  rw [hΦ.covariance_fun_comp (f := fun q : α × β ↦ f q.1) (g := fun q : α × β ↦ g q.2)
    (hf_meas.comp measurable_fst).aemeasurable (hg_meas.comp measurable_snd).aemeasurable]
  exact covariance_fst_snd_prod hf hg

/-! ### Skill Drift and Matchmaking Kernels -/

/-- Discrete-time Ornstein--Uhlenbeck skill transition kernel `ρ ↦ N(lam * ρ, 1 - lam²)`. -/
noncomputable def skillTransitionKernel (lam : ℝ) : Kernel ℝ ℝ where
  toFun ρ := gaussianReal (lam * ρ) (Real.toNNReal (1 - lam ^ 2))
  measurable' := measurable_gaussianReal.comp
    ((measurable_const.mul measurable_id).prodMk measurable_const)

@[simp]
theorem skillTransitionKernel_apply (lam ρ : ℝ) :
    skillTransitionKernel lam ρ = gaussianReal (lam * ρ) (Real.toNNReal (1 - lam ^ 2)) := by rfl

instance isMarkovKernel_skillTransitionKernel (lam : ℝ) :
    IsMarkovKernel (skillTransitionKernel lam) where
  isProbabilityMeasure ρ := by rw [skillTransitionKernel_apply]; infer_instance

/-- Representation of the skill transition kernel as the affine pushforward of a standard
Gaussian shock `ξ ~ N(0, 1)`. -/
theorem skillTransitionKernel_eq_map {lam : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 1) (ρ : ℝ) :
    skillTransitionKernel lam ρ =
      (gaussianReal 0 1).map (fun ξ ↦ lam * ρ + Real.sqrt (1 - lam ^ 2) * ξ) := by
  have h1lam : 0 ≤ 1 - lam ^ 2 := by nlinarith [hlam.1, hlam.2]
  rw [skillTransitionKernel_apply, map_const_add_sqrt_mul_gaussianReal _ _ h1lam, mul_one]

/-- Stationarity of the standard Gaussian skill distribution `N(0, 1)` under the skill
transition kernel for `lam ∈ [-1, 1]`. -/
theorem skillTransitionKernel_comp_gaussianReal {lam : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 1) :
    skillTransitionKernel lam ∘ₘ gaussianReal 0 1 = gaussianReal 0 1 := by
  have h1lam : 0 ≤ 1 - lam ^ 2 := by nlinarith [hlam.1, hlam.2]
  have hcomb : lam ^ 2 + (Real.sqrt (1 - lam ^ 2)) ^ 2 = 1 := by rw [Real.sq_sqrt h1lam]; ring
  have hprod := map_prod_compProd (gaussianReal 0 1) (gaussianReal 0 1)
    (skillTransitionKernel lam) (fun ρ ξ ↦ lam * ρ + Real.sqrt (1 - lam ^ 2) * ξ)
    (by fun_prop) (fun ρ ↦ (skillTransitionKernel_eq_map hlam ρ).symm)
  have hsnd := congrArg Measure.snd hprod
  rw [Measure.snd_compProd] at hsnd
  rw [← hsnd, Measure.snd, Measure.map_map (by fun_prop) (by fun_prop)]
  exact TauCeti.Probability.gaussianReal_map_linear_combination lam (Real.sqrt (1 - lam ^ 2)) hcomb

/-- Matchmaking Markov kernel `x ↦ N(η * x, (1 - η²) * σ²)` giving the conditional distribution
of an opponent's rating given own rating `x`. -/
noncomputable def matchingKernel (η σ : ℝ) : Kernel ℝ ℝ where
  toFun x := gaussianReal (η * x) (Real.toNNReal ((1 - η ^ 2) * σ ^ 2))
  measurable' := measurable_gaussianReal.comp
    ((measurable_const.mul measurable_id).prodMk measurable_const)

@[simp]
theorem matchingKernel_apply (η σ x : ℝ) :
    matchingKernel η σ x = gaussianReal (η * x) (Real.toNNReal ((1 - η ^ 2) * σ ^ 2)) := by rfl

instance isMarkovKernel_matchingKernel (η σ : ℝ) : IsMarkovKernel (matchingKernel η σ) where
  isProbabilityMeasure x := by rw [matchingKernel_apply]; infer_instance

/-- At degenerate rating dispersion `σ = 0`, the matching kernel reduces to the Dirac mass at
`η * x`. -/
theorem matchingKernel_zero_sigma (η x : ℝ) :
    matchingKernel η 0 x = Measure.dirac (η * x) := by
  simp [matchingKernel_apply]

/-- At perfect assortativity `η = 1`, the matching kernel reduces to the Dirac mass at `x`. -/
theorem matchingKernel_one_eta (σ x : ℝ) :
    matchingKernel 1 σ x = Measure.dirac x := by
  simp [matchingKernel_apply]

/-- Explicit Gaussian density formula for the matching kernel when `0 < σ` and `|η| < 1`. -/
theorem gaussianPDFReal_matchingKernel {η σ : ℝ} (hσ : 0 < σ) (hη : |η| < 1) (x x_star : ℝ) :
    gaussianPDFReal (η * x) (Real.toNNReal ((1 - η ^ 2) * σ ^ 2)) x_star =
      (Real.sqrt (2 * Real.pi * (1 - η ^ 2) * σ ^ 2))⁻¹ *
        Real.exp (-(x_star - η * x) ^ 2 / (2 * (1 - η ^ 2) * σ ^ 2)) := by
  have h1η : 0 < 1 - η ^ 2 := by have hηb := abs_lt.mp hη; nlinarith [hηb.1, hηb.2]
  rw [gaussianPDFReal_def, Real.coe_toNNReal _ (by positivity)]; ring_nf

/-- Representation of the non-degenerate matching kernel (`0 < σ`, `|η| < 1`) as a Lebesgue
measure with the explicit Gaussian matching density. -/
theorem matchingKernel_eq_withDensity {η σ : ℝ} (hσ : 0 < σ) (hη : |η| < 1) (x : ℝ) :
    matchingKernel η σ x = volume.withDensity (fun x_star ↦
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (1 - η ^ 2) * σ ^ 2))⁻¹ *
        Real.exp (-(x_star - η * x) ^ 2 / (2 * (1 - η ^ 2) * σ ^ 2)))) := by
  have h1η : 0 < 1 - η ^ 2 := by have hηb := abs_lt.mp hη; nlinarith [hηb.1, hηb.2]
  have hv_pos : 0 < (1 - η ^ 2) * σ ^ 2 := by positivity
  have hv_ne : Real.toNNReal ((1 - η ^ 2) * σ ^ 2) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  rw [matchingKernel_apply, gaussianReal_of_var_ne_zero _ hv_ne]
  congr 1; ext x_star; simp only [gaussianPDF_def, gaussianPDFReal_matchingKernel hσ hη]

/-- Representation of the matching kernel as the affine pushforward `v ↦ η * x + √(1 - η²) * v`
of an independent rating draw `v ~ N(0, σ²)`. -/
theorem matchingKernel_eq_map {η : ℝ} (hη : |η| ≤ 1) (σ x : ℝ) :
    matchingKernel η σ x =
      (gaussianReal 0 (Real.toNNReal (σ ^ 2))).map
        (fun v ↦ η * x + Real.sqrt (1 - η ^ 2) * v) := by
  have hηb := abs_le.mp hη
  have h1η : 0 ≤ 1 - η ^ 2 := by nlinarith [hηb.1, hηb.2]
  rw [matchingKernel_apply, map_const_add_sqrt_mul_gaussianReal _ _ h1η, ← Real.toNNReal_mul h1η]

/-- Marginal preservation of `N(0, σ²)` under the matching kernel `matchingKernel η σ` when
`|η| ≤ 1`. -/
theorem matchingKernel_comp_gaussianReal {η : ℝ} (hη : |η| ≤ 1) (σ : ℝ) :
    matchingKernel η σ ∘ₘ gaussianReal 0 (Real.toNNReal (σ ^ 2)) =
      gaussianReal 0 (Real.toNNReal (σ ^ 2)) := by
  have h1η : 0 ≤ 1 - η ^ 2 := by have hηb := abs_le.mp hη; nlinarith [hηb.1, hηb.2]
  set μ := gaussianReal 0 (Real.toNNReal (σ ^ 2))
  have hprod := map_prod_compProd μ μ (matchingKernel η σ)
    (fun x v ↦ η * x + Real.sqrt (1 - η ^ 2) * v) (by fun_prop)
    (fun x ↦ (matchingKernel_eq_map hη σ x).symm)
  have hsnd := congrArg Measure.snd hprod
  rw [Measure.snd_compProd, Measure.snd, Measure.map_map (by fun_prop) (by fun_prop)] at hsnd
  have hmap : (μ.prod μ).map (fun p : ℝ × ℝ ↦ η * p.1 + Real.sqrt (1 - η ^ 2) * p.2) =
      (μ.map (fun x ↦ η * x)) ∗ (μ.map (fun v ↦ Real.sqrt (1 - η ^ 2) * v)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [← hsnd, show Prod.snd ∘ (fun p : ℝ × ℝ ↦ (p.1, η * p.1 + Real.sqrt (1 - η ^ 2) * p.2)) =
      fun p : ℝ × ℝ ↦ η * p.1 + Real.sqrt (1 - η ^ 2) * p.2 from rfl, hmap,
    gaussianReal_map_const_mul, gaussianReal_map_const_mul, mul_zero, mul_zero,
    gaussianReal_conv_gaussianReal, zero_add]
  congr 1; apply NNReal.coe_injective
  simp [Real.sq_sqrt h1η, Real.coe_toNNReal _ (sq_nonneg σ)]; ring

/-- Covariance of own and matched opponent ratings under `N(0, σ²) ⊗ₘ matchingKernel η σ`. -/
theorem covariance_compProd_matchingKernel {η : ℝ} (hη : |η| ≤ 1) (σ : ℝ) :
    cov[Prod.fst, Prod.snd; gaussianReal 0 (Real.toNNReal (σ ^ 2)) ⊗ₘ matchingKernel η σ] =
      η * σ ^ 2 := by
  set μ := gaussianReal 0 (Real.toNNReal (σ ^ 2))
  have hprod := map_prod_compProd μ μ (matchingKernel η σ)
    (fun x v ↦ η * x + Real.sqrt (1 - η ^ 2) * v) (by fun_prop)
    (fun x ↦ (matchingKernel_eq_map hη σ x).symm)
  rw [← hprod, covariance_map_fun (by fun_prop) (by fun_prop) (by fun_prop)]
  have hm1 : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 (μ.prod μ) := (memLp_id_gaussianReal 2).comp_fst μ
  have hm2 : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 (μ.prod μ) := (memLp_id_gaussianReal 2).comp_snd μ
  have h0 : cov[fun p : ℝ × ℝ ↦ p.1, Prod.snd; μ.prod μ] = 0 := by
    simpa using covariance_fst_snd_prod (X := id) (Y := id)
      (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)
  change cov[fun p : ℝ × ℝ ↦ p.1,
      fun p : ℝ × ℝ ↦ η * p.1 + Real.sqrt (1 - η ^ 2) * p.2; μ.prod μ] = η * σ ^ 2
  rw [show (fun p : ℝ × ℝ ↦ η * p.1 + Real.sqrt (1 - η ^ 2) * p.2) =
      (fun p ↦ η * p.1) + (fun p ↦ Real.sqrt (1 - η ^ 2) * p.2) from rfl,
    covariance_add_right hm1 (hm1.const_mul η) (hm2.const_mul _),
    covariance_const_mul_right, covariance_const_mul_right, h0, mul_zero, add_zero,
    covariance_self (by fun_prop),
    (measurePreserving_fst (μ := μ) (ν := μ)).variance_fun_comp
      (f := fun x : ℝ ↦ x) measurable_id.aemeasurable,
    variance_fun_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ)]

/-- Correlation between own and matched opponent ratings under
`N(0, σ²) ⊗ₘ matchingKernel η σ` for `σ > 0` and `|η| ≤ 1`. -/
theorem corr_compProd_matchingKernel {η σ : ℝ} (hσ : 0 < σ) (hη : |η| ≤ 1) :
    cov[Prod.fst, Prod.snd; gaussianReal 0 (Real.toNNReal (σ ^ 2)) ⊗ₘ matchingKernel η σ] /
      σ ^ 2 = η := by
  rw [covariance_compProd_matchingKernel hη σ]; field_simp [pow_ne_zero 2 hσ.ne']

/-- Microscopic match-score coupling: for independent `X ~ N(0, σ²)` and `v ~ N(0, σ²)`,
the score `Y = η * X + √(1 - η²) * v` has marginal law `N(0, σ²)`. -/
theorem hasLaw_matchScore {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X v : Ω → ℝ}
    {σ : ℝ} (hIndep : IndepFun X v P)
    (hX : HasLaw X (gaussianReal 0 (Real.toNNReal (σ ^ 2))) P)
    (hv : HasLaw v (gaussianReal 0 (Real.toNNReal (σ ^ 2))) P) {η : ℝ} (hη : |η| ≤ 1) :
    HasLaw (fun ω ↦ η * X ω + Real.sqrt (1 - η ^ 2) * v ω)
      (gaussianReal 0 (Real.toNNReal (σ ^ 2))) P := by
  have h1η : 0 ≤ 1 - η ^ 2 := by have hηb := abs_le.mp hη; nlinarith [hηb.1, hηb.2]
  have hX' : HasLaw (fun ω ↦ η * X ω)
      ((gaussianReal 0 (Real.toNNReal (σ ^ 2))).map (fun x ↦ η * x)) P :=
    HasLaw.comp ⟨by fun_prop, rfl⟩ hX
  have hv' : HasLaw (fun ω ↦ Real.sqrt (1 - η ^ 2) * v ω)
      ((gaussianReal 0 (Real.toNNReal (σ ^ 2))).map (fun y ↦ Real.sqrt (1 - η ^ 2) * y)) P :=
    HasLaw.comp ⟨by fun_prop, rfl⟩ hv
  have hind' := hIndep.comp (by fun_prop : Measurable (fun x : ℝ ↦ η * x))
    (by fun_prop : Measurable (fun y : ℝ ↦ Real.sqrt (1 - η ^ 2) * y))
  refine ⟨by fun_prop, ?_⟩
  rw [show (fun ω ↦ η * X ω + Real.sqrt (1 - η ^ 2) * v ω) =
      (fun ω ↦ η * X ω) + (fun ω ↦ Real.sqrt (1 - η ^ 2) * v ω) from rfl,
    hind'.map_add_eq_map_conv_map₀' hX'.aemeasurable hv'.aemeasurable, hX'.map_eq, hv'.map_eq,
    gaussianReal_map_const_mul, gaussianReal_map_const_mul, mul_zero, mul_zero,
    gaussianReal_conv_gaussianReal, zero_add]
  · congr 2; apply NNReal.coe_injective
    simp [Real.sq_sqrt h1η, Real.coe_toNNReal _ (sq_nonneg σ)]; ring
  · rw [hX'.map_eq]; infer_instance
  · rw [hv'.map_eq]; infer_instance

/-- Joint law of `(X, η * X + √(1 - η²) * v)` for independent `X, v ~ N(0, σ²)` equals the
composition-product `N(0, σ²) ⊗ₘ matchingKernel η σ`. -/
theorem hasLaw_pair_matchScore {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X v : Ω → ℝ}
    {σ : ℝ} (hIndep : IndepFun X v P)
    (hX : HasLaw X (gaussianReal 0 (Real.toNNReal (σ ^ 2))) P)
    (hv : HasLaw v (gaussianReal 0 (Real.toNNReal (σ ^ 2))) P) {η : ℝ} (hη : |η| ≤ 1) :
    HasLaw (fun ω ↦ (X ω, η * X ω + Real.sqrt (1 - η ^ 2) * v ω))
      (gaussianReal 0 (Real.toNNReal (σ ^ 2)) ⊗ₘ matchingKernel η σ) P := by
  have hP : IsFiniteMeasure P := hX.isFiniteMeasure
  have hprod := map_prod_compProd (gaussianReal 0 (Real.toNNReal (σ ^ 2)))
    (gaussianReal 0 (Real.toNNReal (σ ^ 2))) (matchingKernel η σ)
    (fun x y ↦ η * x + Real.sqrt (1 - η ^ 2) * y) (by fun_prop)
    (fun x ↦ (matchingKernel_eq_map hη σ x).symm)
  exact HasLaw.comp ⟨by fun_prop, hprod⟩ (hIndep.hasLaw_prod hX hv)

/-- Correlation between `X` and the match score `Y = η * X + √(1 - η²) * v` equals `η` when
`σ > 0` and `|η| ≤ 1`. -/
theorem corr_matchScore {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X v : Ω → ℝ}
    {σ : ℝ} (hIndep : IndepFun X v P)
    (hX : HasLaw X (gaussianReal 0 (Real.toNNReal (σ ^ 2))) P)
    (hv : HasLaw v (gaussianReal 0 (Real.toNNReal (σ ^ 2))) P) {η : ℝ} (hσ : 0 < σ)
    (hη : |η| ≤ 1) :
    cov[X, fun ω ↦ η * X ω + Real.sqrt (1 - η ^ 2) * v ω; P] /
      (Real.sqrt Var[X; P] *
        Real.sqrt Var[fun ω ↦ η * X ω + Real.sqrt (1 - η ^ 2) * v ω; P]) = η := by
  have hpair := hasLaw_pair_matchScore hIndep hX hv hη
  have hY := hasLaw_matchScore hIndep hX hv hη
  have hcov : cov[X, fun ω ↦ η * X ω + Real.sqrt (1 - η ^ 2) * v ω; P] = η * σ ^ 2 := by
    have h := hpair.covariance_fun_comp (f := Prod.fst) (g := Prod.snd) (by fun_prop) (by fun_prop)
    rw [covariance_compProd_matchingKernel hη σ] at h; exact h
  have hvX : Var[X; P] = σ ^ 2 := by
    rw [hX.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ)]
  have hvY : Var[fun ω ↦ η * X ω + Real.sqrt (1 - η ^ 2) * v ω; P] = σ ^ 2 := by
    rw [hY.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ)]
  rw [hcov, hvX, hvY, Real.sqrt_sq hσ.le, ← sq]; field_simp [pow_ne_zero 2 hσ.ne']

/-! ### Bivariate Zero-Mean Gaussian Carrier and Disintegration -/

/-- Symmetric `2 × 2` covariance matrix `[[v_ρ, r * σ], [r * σ, σ²]]` for a centered bivariate
skill-rating distribution. -/
def bivariateGaussianCov (v_ρ r σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => v_ρ | 0, 1 => r * σ | 1, 0 => r * σ | 1, 1 => σ ^ 2

@[simp] theorem bivariateGaussianCov_zero_zero (v_ρ r σ : ℝ) :
    bivariateGaussianCov v_ρ r σ 0 0 = v_ρ := by rfl
@[simp] theorem bivariateGaussianCov_zero_one (v_ρ r σ : ℝ) :
    bivariateGaussianCov v_ρ r σ 0 1 = r * σ := by rfl
@[simp] theorem bivariateGaussianCov_one_zero (v_ρ r σ : ℝ) :
    bivariateGaussianCov v_ρ r σ 1 0 = r * σ := by rfl
@[simp] theorem bivariateGaussianCov_one_one (v_ρ r σ : ℝ) :
    bivariateGaussianCov v_ρ r σ 1 1 = σ ^ 2 := by rfl

/-- Symmetry of `bivariateGaussianCov`. -/
theorem bivariateGaussianCov_isHermitian (v_ρ r σ : ℝ) :
    (bivariateGaussianCov v_ρ r σ).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Positive-semidefiniteness characterization of `bivariateGaussianCov`. -/
theorem bivariateGaussianCov_posSemidef_iff (v_ρ r σ : ℝ) :
    (bivariateGaussianCov v_ρ r σ).PosSemidef ↔ 0 ≤ v_ρ ∧ (r * σ) ^ 2 ≤ v_ρ * σ ^ 2 := by
  have h := Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℝ) v_ρ (r * σ) (σ ^ 2)
  have heq : bivariateGaussianCov v_ρ r σ = Matrix.of ![![v_ρ, r * σ], ![r * σ, σ ^ 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [heq]; simpa [sq_nonneg σ] using h

/-- Positive-semidefiniteness of `bivariateGaussianCov 1 r σ` whenever `|r| ≤ 1`. -/
theorem bivariateGaussianCov_one_posSemidef {r : ℝ} (hr : |r| ≤ 1) (σ : ℝ) :
    (bivariateGaussianCov 1 r σ).PosSemidef := by
  rw [bivariateGaussianCov_posSemidef_iff]
  have hrb := abs_le.mp hr
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hrb.1, hrb.2]
  exact ⟨zero_le_one, by nlinarith [sq_nonneg σ]⟩

/-- Continuous linear equivalence identifying `EuclideanSpace ℝ (Fin 2)` with `ℝ × ℝ`. -/
def bivariateProdEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ where
  toFun z := (z 0, z 1)
  invFun p := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else p.2)
  left_inv z := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  map_add' x y := by simp
  map_smul' c x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])

@[simp] theorem bivariateProdEquiv_apply (z : EuclideanSpace ℝ (Fin 2)) :
    bivariateProdEquiv z = (z 0, z 1) := by rfl
@[simp] theorem bivariateProdEquiv_symm_apply_zero (p : ℝ × ℝ) :
    bivariateProdEquiv.symm p 0 = p.1 := by rfl
@[simp] theorem bivariateProdEquiv_symm_apply_one (p : ℝ × ℝ) :
    bivariateProdEquiv.symm p 1 = p.2 := by rfl

/-- Centered bivariate Gaussian measure on `ℝ × ℝ` with covariance matrix `S`. -/
noncomputable def bivariateGaussian (S : Matrix (Fin 2) (Fin 2) ℝ) : Measure (ℝ × ℝ) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S).map bivariateProdEquiv

theorem bivariateGaussian_def (S : Matrix (Fin 2) (Fin 2) ℝ) :
    bivariateGaussian S =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S).map bivariateProdEquiv := by rfl

instance isGaussian_bivariateGaussian (S : Matrix (Fin 2) (Fin 2) ℝ) :
    IsGaussian (bivariateGaussian S) := by rw [bivariateGaussian_def]; infer_instance

instance isProbabilityMeasure_bivariateGaussian (S : Matrix (Fin 2) (Fin 2) ℝ) :
    IsProbabilityMeasure (bivariateGaussian S) := by infer_instance

@[simp] theorem integral_id_bivariateGaussian (S : Matrix (Fin 2) (Fin 2) ℝ) :
    ∫ z, z ∂bivariateGaussian S = 0 := by
  rw [bivariateGaussian_def, ContinuousLinearEquiv.integral_id_map bivariateProdEquiv,
    integral_id_multivariateGaussian, map_zero]

@[simp] theorem integral_fst_bivariateGaussian (S : Matrix (Fin 2) (Fin 2) ℝ) :
    ∫ z, z.1 ∂bivariateGaussian S = 0 := by
  rw [bivariateGaussian_def, integral_map (by fun_prop) (by fun_prop)]
  exact TauCeti.Probability.integral_eval_multivariateGaussian 0 S 0

@[simp] theorem integral_snd_bivariateGaussian (S : Matrix (Fin 2) (Fin 2) ℝ) :
    ∫ z, z.2 ∂bivariateGaussian S = 0 := by
  rw [bivariateGaussian_def, integral_map (by fun_prop) (by fun_prop)]
  exact TauCeti.Probability.integral_eval_multivariateGaussian 0 S 1

/-- Every centered bivariate Gaussian has finite moments of every order `q ≠ ∞`. -/
theorem memLp_id_bivariateGaussian (S : Matrix (Fin 2) (Fin 2) ℝ) {q : ℝ≥0∞} (hq : q ≠ ∞) :
    MemLp id q (bivariateGaussian S) :=
  (IsGaussian.hasGaussianLaw_id (μ := bivariateGaussian S)).memLp hq

theorem memLp_fst_bivariateGaussian (S : Matrix (Fin 2) (Fin 2) ℝ) {q : ℝ≥0∞} (hq : q ≠ ∞) :
    MemLp Prod.fst q (bivariateGaussian S) :=
  (IsGaussian.hasGaussianLaw_id (μ := bivariateGaussian S)).fst.memLp hq

theorem memLp_snd_bivariateGaussian (S : Matrix (Fin 2) (Fin 2) ℝ) {q : ℝ≥0∞} (hq : q ≠ ∞) :
    MemLp Prod.snd q (bivariateGaussian S) :=
  (IsGaussian.hasGaussianLaw_id (μ := bivariateGaussian S)).snd.memLp hq

/-- First coordinate marginal of `bivariateGaussian S` for positive-semidefinite `S`. -/
theorem map_fst_bivariateGaussian {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    (bivariateGaussian S).map Prod.fst = gaussianReal 0 (Real.toNNReal (S 0 0)) := by
  rw [bivariateGaussian_def, Measure.map_map (by fun_prop) (by fun_prop),
    show Prod.fst ∘ (bivariateProdEquiv : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) = fun x ↦ x 0 from rfl]
  simpa using (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := 0)).map_eq

/-- Second coordinate marginal of `bivariateGaussian S` for positive-semidefinite `S`. -/
theorem map_snd_bivariateGaussian {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    (bivariateGaussian S).map Prod.snd = gaussianReal 0 (Real.toNNReal (S 1 1)) := by
  rw [bivariateGaussian_def, Measure.map_map (by fun_prop) (by fun_prop),
    show Prod.snd ∘ (bivariateProdEquiv : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) = fun x ↦ x 1 from rfl]
  simpa using (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := 1)).map_eq

/-- First-coordinate variance of `bivariateGaussian S`. -/
theorem variance_fst_bivariateGaussian {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    Var[Prod.fst; bivariateGaussian S] = S 0 0 := by
  rw [← variance_id_map (by fun_prop), map_fst_bivariateGaussian hS, variance_id_gaussianReal,
    Real.coe_toNNReal _ hS.diag_nonneg]

/-- Second-coordinate variance of `bivariateGaussian S`. -/
theorem variance_snd_bivariateGaussian {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    Var[Prod.snd; bivariateGaussian S] = S 1 1 := by
  rw [← variance_id_map (by fun_prop), map_snd_bivariateGaussian hS, variance_id_gaussianReal,
    Real.coe_toNNReal _ hS.diag_nonneg]

/-- Cross-covariance `cov[Prod.fst, Prod.snd; bivariateGaussian S]` equals `S 0 1`. -/
theorem covariance_fst_snd_bivariateGaussian {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    cov[Prod.fst, Prod.snd; bivariateGaussian S] = S 0 1 := by
  rw [bivariateGaussian_def, covariance_map_fun (by fun_prop) (by fun_prop) (by fun_prop)]
  exact covariance_eval_multivariateGaussian hS 0 1

private lemma eq_bivariateGaussian_of_isGaussian {μ : Measure (ℝ × ℝ)} [IsGaussian μ]
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) (hm : ∫ z, z ∂μ = 0)
    (hv0 : Var[Prod.fst; μ] = S 0 0) (hv1 : Var[Prod.snd; μ] = S 1 1)
    (hc : cov[Prod.fst, Prod.snd; μ] = S 0 1) : μ = bivariateGaussian S := by
  set ν := μ.map bivariateProdEquiv.symm
  have hcov : TauCeti.covMatrix ν = S := by
    ext i j
    rw [TauCeti.covMatrix_apply]
    dsimp only [ν]
    rw [covariance_map_fun (by fun_prop) (by fun_prop)
      bivariateProdEquiv.symm.continuous.measurable.aemeasurable]
    fin_cases i <;> fin_cases j <;> dsimp only [Function.comp_def]
    · change cov[Prod.fst, Prod.fst; μ] = S 0 0
      rw [covariance_self measurable_fst.aemeasurable]; exact hv0
    · change cov[Prod.fst, Prod.snd; μ] = S 0 1; exact hc
    · change cov[Prod.snd, Prod.fst; μ] = S 1 0
      rw [covariance_comm]; exact hc.trans (by simpa using hS.isHermitian.apply 1 0)
    · change cov[Prod.snd, Prod.snd; μ] = S 1 1
      rw [covariance_self measurable_snd.aemeasurable]; exact hv1
  have hν : ν = multivariateGaussian 0 S := by
    apply IsGaussian.ext
    · simp only [id_eq]; dsimp only [ν]
      rw [ContinuousLinearEquiv.integral_id_map bivariateProdEquiv.symm,
        integral_id_multivariateGaussian, hm, map_zero]
    · ext x y
      rw [TauCeti.covarianceBilin_eq_covMatrix ν IsGaussian.memLp_two_id,
        TauCeti.covarianceBilin_eq_covMatrix (multivariateGaussian 0 S) IsGaussian.memLp_two_id,
        TauCeti.Probability.covMatrix_multivariateGaussian 0 hS, hcov]
  rw [bivariateGaussian_def, ← hν, Measure.map_map bivariateProdEquiv.continuous.measurable
    bivariateProdEquiv.symm.continuous.measurable]
  simp

/-- Joint law of `N(0, σ²) ⊗ₘ matchingKernel η σ` as `bivariateGaussian`. -/
theorem compProd_matchingKernel_eq_bivariateGaussian {η : ℝ} (hη : |η| ≤ 1) (σ : ℝ) :
    gaussianReal 0 (Real.toNNReal (σ ^ 2)) ⊗ₘ matchingKernel η σ =
      bivariateGaussian (bivariateGaussianCov (σ ^ 2) (η * σ) σ) := by
  have hS : (bivariateGaussianCov (σ ^ 2) (η * σ) σ).PosSemidef := by
    rw [bivariateGaussianCov_posSemidef_iff]
    have hrb := abs_le.mp hη
    have hη2 : η ^ 2 ≤ 1 := by nlinarith [hrb.1, hrb.2]
    exact ⟨sq_nonneg σ, by nlinarith [sq_nonneg σ]⟩
  set μ_X := gaussianReal 0 (Real.toNNReal (σ ^ 2))
  have hprod := map_prod_compProd μ_X μ_X (matchingKernel η σ)
    (fun x v ↦ η * x + Real.sqrt (1 - η ^ 2) * v) (by fun_prop)
    (fun x ↦ (matchingKernel_eq_map hη σ x).symm)
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (η • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Real.sqrt (1 - η ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : (fun p : ℝ × ℝ ↦ (p.1, η * p.1 + Real.sqrt (1 - η ^ 2) * p.2)) = L := by
    ext p <;> simp [L]
  have hLHS : IsGaussian (μ_X ⊗ₘ matchingKernel η σ) := by rw [← hprod, hL]; infer_instance
  refine eq_bivariateGaussian_of_isGaussian hS ?_ ?_ ?_ ?_
  · rw [← hprod, hL, ContinuousLinearMap.integral_id_map IsGaussian.integrable_id L,
      integral_id_prod_eq_zero IsGaussian.integrable_id IsGaussian.integrable_id
        integral_id_gaussianReal integral_id_gaussianReal, map_zero]
  · rw [← variance_id_map (by fun_prop), ← Measure.fst, Measure.fst_compProd]
    simpa [μ_X] using Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
  · rw [← variance_id_map (by fun_prop), ← Measure.snd, Measure.snd_compProd,
      matchingKernel_comp_gaussianReal hη]
    simpa [μ_X] using Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
  · dsimp only [μ_X]
    rw [bivariateGaussianCov_zero_one, covariance_compProd_matchingKernel hη σ]; ring

/-- Predicate stating that `μ : Measure (ℝ × ℝ)` is a centered bivariate Gaussian measure, i.e.,
`μ = bivariateGaussian S` for some positive-semidefinite covariance matrix `S`. -/
def IsCenteredBivariateGaussian (μ : Measure (ℝ × ℝ)) : Prop :=
  ∃ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosSemidef ∧ μ = bivariateGaussian S

theorem isCenteredBivariateGaussian_def (μ : Measure (ℝ × ℝ)) :
    IsCenteredBivariateGaussian μ ↔
      ∃ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosSemidef ∧ μ = bivariateGaussian S := by exact Iff.rfl

@[simp, grind =]
theorem isCenteredBivariateGaussian_iff (μ : Measure (ℝ × ℝ)) :
    IsCenteredBivariateGaussian μ ↔
      ∃ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosSemidef ∧ μ = bivariateGaussian S := by exact Iff.rfl

theorem IsCenteredBivariateGaussian.isGaussian {μ : Measure (ℝ × ℝ)}
    (hμ : IsCenteredBivariateGaussian μ) : IsGaussian μ := by
  rcases hμ with ⟨S, _, rfl⟩; infer_instance

theorem IsCenteredBivariateGaussian.isProbabilityMeasure {μ : Measure (ℝ × ℝ)}
    (hμ : IsCenteredBivariateGaussian μ) : IsProbabilityMeasure μ := by
  have : IsGaussian μ := hμ.isGaussian; infer_instance
theorem IsCenteredBivariateGaussian.hasGaussianLaw_id {μ : Measure (ℝ × ℝ)}
    (hμ : IsCenteredBivariateGaussian μ) : HasGaussianLaw id μ := by
  have : IsGaussian μ := hμ.isGaussian; exact IsGaussian.hasGaussianLaw_id
theorem IsCenteredBivariateGaussian.integral_id_eq_zero {μ : Measure (ℝ × ℝ)}
    (hμ : IsCenteredBivariateGaussian μ) : ∫ z, z ∂μ = 0 := by
  rcases hμ with ⟨S, _, rfl⟩; exact integral_id_bivariateGaussian S
theorem IsCenteredBivariateGaussian.integral_fst_eq_zero {μ : Measure (ℝ × ℝ)}
    (hμ : IsCenteredBivariateGaussian μ) : ∫ z, z.1 ∂μ = 0 := by
  rcases hμ with ⟨S, _, rfl⟩; exact integral_fst_bivariateGaussian S
theorem IsCenteredBivariateGaussian.integral_snd_eq_zero {μ : Measure (ℝ × ℝ)}
    (hμ : IsCenteredBivariateGaussian μ) : ∫ z, z.2 ∂μ = 0 := by
  rcases hμ with ⟨S, _, rfl⟩; exact integral_snd_bivariateGaussian S
theorem IsCenteredBivariateGaussian.memLp_norm {μ : Measure (ℝ × ℝ)}
    (hμ : IsCenteredBivariateGaussian μ) {q : ℝ≥0∞} (hq : q ≠ ∞) :
    MemLp (fun z : ℝ × ℝ ↦ ‖z‖) q μ := by
  rcases hμ with ⟨S, _, rfl⟩; exact (memLp_id_bivariateGaussian S hq).norm
theorem IsCenteredBivariateGaussian.memLp_fst {μ : Measure (ℝ × ℝ)}
    (hμ : IsCenteredBivariateGaussian μ) {q : ℝ≥0∞} (hq : q ≠ ∞) : MemLp Prod.fst q μ := by
  rcases hμ with ⟨S, _, rfl⟩; exact memLp_fst_bivariateGaussian S hq
theorem IsCenteredBivariateGaussian.memLp_snd {μ : Measure (ℝ × ℝ)}
    (hμ : IsCenteredBivariateGaussian μ) {q : ℝ≥0∞} (hq : q ≠ ∞) : MemLp Prod.snd q μ := by
  rcases hμ with ⟨S, _, rfl⟩; exact memLp_snd_bivariateGaussian S hq

/-- Any Gaussian measure on `ℝ × ℝ` with mean zero is a centered bivariate Gaussian. -/
theorem isCenteredBivariateGaussian_of_isGaussian {μ : Measure (ℝ × ℝ)} [IsGaussian μ]
    (hm : ∫ z, z ∂μ = 0) : IsCenteredBivariateGaussian μ := by
  set ν := μ.map bivariateProdEquiv.symm
  set S := TauCeti.covMatrix ν
  have hS : S.PosSemidef := TauCeti.posSemidef_covMatrix ν IsGaussian.memLp_two_id
  refine ⟨S, hS, eq_bivariateGaussian_of_isGaussian hS hm ?_ ?_ ?_⟩
  · simp only [S, TauCeti.covMatrix_apply]
    rw [covariance_map_fun (by fun_prop) (by fun_prop)
      bivariateProdEquiv.symm.continuous.measurable.aemeasurable,
      show (fun ω : ℝ × ℝ ↦ (bivariateProdEquiv.symm ω) 0) = Prod.fst from rfl,
      covariance_self measurable_fst.aemeasurable]
  · simp only [S, TauCeti.covMatrix_apply]
    rw [covariance_map_fun (by fun_prop) (by fun_prop)
      bivariateProdEquiv.symm.continuous.measurable.aemeasurable,
      show (fun ω : ℝ × ℝ ↦ (bivariateProdEquiv.symm ω) 1) = Prod.snd from rfl,
      covariance_self measurable_snd.aemeasurable]
  · simp only [S, TauCeti.covMatrix_apply]
    rw [covariance_map_fun (by fun_prop) (by fun_prop)
      bivariateProdEquiv.symm.continuous.measurable.aemeasurable]; rfl

private def sumUnitEquivFinTwo : Unit ⊕ Unit ≃ Fin 2 where
  toFun
    | Sum.inl () => 0
    | Sum.inr () => 1
  invFun i := if i = 0 then Sum.inl () else Sum.inr ()
  left_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  right_inv i := by fin_cases i <;> rfl

private noncomputable def condGaussianKernel (S : Matrix (Fin 2) (Fin 2) ℝ) : Kernel ℝ ℝ where
  toFun x_star := gaussianReal ((S 0 1 / S 1 1) * x_star)
    (Real.toNNReal (S 0 0 - S 0 1 ^ 2 / S 1 1))
  measurable' := measurable_gaussianReal.comp
    ((measurable_const.mul measurable_id).prodMk measurable_const)

private instance isMarkovKernel_condGaussianKernel (S : Matrix (Fin 2) (Fin 2) ℝ) :
    IsMarkovKernel (condGaussianKernel S) where
  isProbabilityMeasure x_star := by
    change IsProbabilityMeasure (gaussianReal ((S 0 1 / S 1 1) * x_star)
      (Real.toNNReal (S 0 0 - S 0 1 ^ 2 / S 1 1)))
    infer_instance

/-- Regular conditional distribution of skill `Prod.fst` given rating `Prod.snd` under a centered
bivariate Gaussian `bivariateGaussian S` (`S.PosSemidef`). -/
theorem condDistrib_fst_snd_bivariateGaussian {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    ∀ᵐ x_star ∂((bivariateGaussian S).map Prod.snd),
      condDistrib Prod.fst Prod.snd (bivariateGaussian S) x_star =
        gaussianReal ((S 0 1 / S 1 1) * x_star)
          (Real.toNNReal (S 0 0 - S 0 1 ^ 2 / S 1 1)) := by
  let S' : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
    S.submatrix sumUnitEquivFinTwo sumUnitEquivFinTwo
  have hS' : S'.PosSemidef := hS.submatrix (sumUnitEquivFinTwo : Unit ⊕ Unit → Fin 2)
  have hdisint := EuclideanSpace.map_snd_fst_multivariateGaussian
    (0 : EuclideanSpace ℝ (Unit ⊕ Unit)) hS'
  have hreidx : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S).map
      (fun x ↦ WithLp.toLp 2 fun k ↦ x (sumUnitEquivFinTwo k)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Unit ⊕ Unit)) S' := by
    have h0 : (WithLp.toLp 2 fun k ↦
        (0 : EuclideanSpace ℝ (Fin 2)) (sumUnitEquivFinTwo k)) = 0 := by ext k; simp
    rw [TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) hS sumUnitEquivFinTwo, h0]
  let uEquiv : EuclideanSpace ℝ Unit ≃ᵐ ℝ :=
    { toFun := fun u ↦ u default
      invFun := EuclideanSpace.single default
      left_inv := fun u ↦ by ext i; simp [Unique.eq_default i]
      right_inv := fun r ↦ by simp
      measurable_toFun := (PiLp.continuous_apply 2 (fun _ ↦ ℝ) default).measurable
      measurable_invFun := EuclideanSpace.measurable_single default }
  have hswap : (bivariateGaussian S).map (fun p : ℝ × ℝ ↦ (p.2, p.1)) =
      (bivariateGaussian S).map Prod.snd ⊗ₘ condGaussianKernel S := by
    have hprodMap_meas : Measurable (Prod.map (uEquiv : EuclideanSpace ℝ Unit → ℝ)
        (uEquiv : EuclideanSpace ℝ Unit → ℝ)) := uEquiv.measurable.prodMap uEquiv.measurable
    have hmap_lhs : (bivariateGaussian S).map (fun p : ℝ × ℝ ↦ (p.2, p.1)) =
        ((multivariateGaussian 0 S').map
          (fun x ↦ ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1))).map
          (Prod.map uEquiv uEquiv) := by
      rw [← hreidx, bivariateGaussian_def, Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_map hprodMap_meas (by fun_prop),
        Measure.map_map (hprodMap_meas.comp (by fun_prop)) (by fun_prop)]
      rfl
    rw [hmap_lhs, hdisint]
    ext s hs
    rw [Measure.map_apply hprodMap_meas hs, Measure.compProd_apply hs,
      Measure.compProd_apply (hs.preimage hprodMap_meas)]
    have hm_snd : (bivariateGaussian S).map Prod.snd =
        (multivariateGaussian (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Unit ⊕ Unit))).2
          (S'.submatrix Sum.inr Sum.inr)).map uEquiv := by
      rw [map_snd_bivariateGaussian hS, EuclideanSpace.multivariateGaussian_eq_map_single,
        Measure.map_map uEquiv.measurable (EuclideanSpace.measurable_single default)]
      simp [S', sumUnitEquivFinTwo, Function.comp_def, uEquiv]
    rw [hm_snd, MeasureTheory.lintegral_map (Kernel.measurable_kernel_prodMk_left hs)
      uEquiv.measurable]
    have hcond_map : ∀ x₂ : EuclideanSpace ℝ Unit,
        ((0 : EuclideanSpace ℝ (Unit ⊕ Unit)).gaussianCondKernel S' x₂).map uEquiv =
          condGaussianKernel S (uEquiv x₂) := by
      intro x₂
      rw [EuclideanSpace.gaussianCondKernel_apply,
        EuclideanSpace.multivariateGaussian_eq_map_single,
        Measure.map_map uEquiv.measurable (EuclideanSpace.measurable_single default),
        EuclideanSpace.gaussianCondMean_apply_of_unique 0 (hS'.submatrix Sum.inr) x₂ default,
        Matrix.gaussianCondCov_apply_of_unique (hS'.submatrix Sum.inr) default default]
      have hsymm : S 1 0 = S 0 1 := hS.isHermitian.apply 0 1
      have hcomp : (uEquiv : EuclideanSpace ℝ Unit → ℝ) ∘
          EuclideanSpace.single (default : Unit) = id := by ext r; simp [uEquiv]
      rw [hcomp, Measure.map_id]
      simp only [condGaussianKernel, PiLp.zero_apply, zero_add, sub_zero, S',
        Matrix.submatrix_apply, sumUnitEquivFinTwo, Equiv.coe_fn_mk, hsymm, ← sq]; rfl
    refine lintegral_congr fun x₂ ↦ ?_
    rw [← hcond_map x₂, Measure.map_apply uEquiv.measurable (measurable_prodMk_left hs)]; rfl
  exact ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd
    measurable_snd.aemeasurable measurable_fst.aemeasurable hswap

/-- Specialization of `condDistrib_fst_snd_bivariateGaussian` to positive rating variance
`0 < S 1 1`. -/
theorem condDistrib_fst_snd_bivariateGaussian_of_pos {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (_ : 0 < S 1 1) :
    ∀ᵐ x_star ∂((bivariateGaussian S).map Prod.snd),
      condDistrib Prod.fst Prod.snd (bivariateGaussian S) x_star =
        gaussianReal ((S 0 1 / S 1 1) * x_star)
          (Real.toNNReal (S 0 0 - S 0 1 ^ 2 / S 1 1)) :=
  condDistrib_fst_snd_bivariateGaussian hS

/-- Specialization of `condDistrib_fst_snd_bivariateGaussian` to degenerate rating variance
`S 1 1 = 0`. -/
theorem condDistrib_fst_snd_bivariateGaussian_of_zero {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (h0 : S 1 1 = 0) :
    ∀ᵐ x_star ∂((bivariateGaussian S).map Prod.snd),
      condDistrib Prod.fst Prod.snd (bivariateGaussian S) x_star =
        gaussianReal 0 (Real.toNNReal (S 0 0)) := by
  filter_upwards [condDistrib_fst_snd_bivariateGaussian hS] with x_star hx
  rw [hx, h0, div_zero, zero_mul, div_zero, sub_zero]

/-! ### Weak Boltzmann / McKean--Vlasov One-Step Evolution -/

/-- Regular conditional distribution of latent skill given observable rating for a probability or
finite measure `μ`, defaulting to a deterministic Markov kernel outside finite measures. -/
noncomputable def condSkillGivenRating (μ : Measure (ℝ × ℝ)) : Kernel ℝ ℝ :=
  @dite (Kernel ℝ ℝ) (IsFiniteMeasure μ) (Classical.propDecidable _)
    (fun _ ↦ condDistrib Prod.fst Prod.snd μ)
    (fun _ ↦ Kernel.deterministic id measurable_id)

theorem condSkillGivenRating_of_isFiniteMeasure (μ : Measure (ℝ × ℝ)) [hμ : IsFiniteMeasure μ] :
    condSkillGivenRating μ = condDistrib Prod.fst Prod.snd μ := by
  classical
  simp only [condSkillGivenRating, hμ, ↓reduceDIte]

instance isMarkovKernel_condSkillGivenRating (μ : Measure (ℝ × ℝ)) :
    IsMarkovKernel (condSkillGivenRating μ) := by
  classical
  by_cases hμ : IsFiniteMeasure μ
  · simp only [condSkillGivenRating, hμ, ↓reduceDIte]; infer_instance
  · simp only [condSkillGivenRating, hμ, ↓reduceDIte]; infer_instance

/-- Joint interaction coupling measure over `(((ρ, x), x_star), ρ_star), (ξ, ω)` for one
collision step of the weak Boltzmann operator. -/
noncomputable def boltzmannCouplingMeasure (β η : ℝ) (μ : Measure (ℝ × ℝ)) :
    Measure ((((ℝ × ℝ) × ℝ) × ℝ) × (ℝ × ℝ)) :=
  let σ_cur := Real.sqrt Var[Prod.snd; μ]
  let κ_match := (matchingKernel η σ_cur).comap Prod.snd measurable_snd
  let κ_opp := (condSkillGivenRating μ).comap Prod.snd measurable_snd
  let noise := (gaussianReal 0 1).prod (gaussianReal 0 (Real.toNNReal (β ^ 2)))
  ((μ ⊗ₘ κ_match) ⊗ₘ κ_opp).prod noise

instance isProbabilityMeasure_boltzmannCouplingMeasure (β η : ℝ) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (boltzmannCouplingMeasure β η μ) := by
  rw [boltzmannCouplingMeasure]; infer_instance

/-- Microscopic unscaled post-collision map sending `(((ρ, x), x_star), ρ_star), (ξ, ω)` to
`(λ ρ + √(1 - λ²) ξ, x + K ((ρ - ρ_star) + ω - (x - x_star)))`. -/
noncomputable def boltzmannPreScalingMap (lam K : ℝ)
    (p : ((((ℝ × ℝ) × ℝ) × ℝ) × (ℝ × ℝ))) : ℝ × ℝ :=
  let z := p.1.1.1; let x_star := p.1.1.2; let ρ_star := p.1.2
  (lam * z.1 + Real.sqrt (1 - lam ^ 2) * p.2.1,
    z.2 + K * ((z.1 - ρ_star) + p.2.2 - (z.2 - x_star)))

@[fun_prop]
private lemma measurable_boltzmannPreScalingMap (lam K : ℝ) :
    Measurable (boltzmannPreScalingMap lam K) := by unfold boltzmannPreScalingMap; fun_prop

/-- Pre-scaled joint measure of `(ρ', x̃')` produced by one kinetic step before rating
rescaling. -/
noncomputable def boltzmannUnscaledStep (lam β K η : ℝ) (μ : Measure (ℝ × ℝ)) :
    Measure (ℝ × ℝ) :=
  (boltzmannCouplingMeasure β η μ).map (boltzmannPreScalingMap lam K)

instance isProbabilityMeasure_boltzmannUnscaledStep (lam β K η : ℝ) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (boltzmannUnscaledStep lam β K η μ) := by
  rw [boltzmannUnscaledStep]; infer_instance

/-- Standard deviation `Λ` of the unscaled post-collision rating `x̃'`. -/
noncomputable def boltzmannPreScalingStd (lam β K η : ℝ) (μ : Measure (ℝ × ℝ)) : ℝ :=
  Real.sqrt Var[Prod.snd; boltzmannUnscaledStep lam β K η μ]

/-- Dispersion scaling factor `L = σ_next / Λ` (guarded by `0` when `Λ = 0`). -/
noncomputable def boltzmannScaleFactor (lam β K η σ_next : ℝ) (μ : Measure (ℝ × ℝ)) : ℝ :=
  if boltzmannPreScalingStd lam β K η μ = 0 then 0
  else σ_next / boltzmannPreScalingStd lam β K η μ

/-- One-step weak-form Boltzmann / McKean--Vlasov operator advancing the joint skill-rating
distribution `μ` with parameters `(lam, β, K, η, σ_next)`. -/
noncomputable def boltzmannStep (lam β K η σ_next : ℝ) (μ : Measure (ℝ × ℝ)) :
    Measure (ℝ × ℝ) :=
  (boltzmannUnscaledStep lam β K η μ).map
    (fun p ↦ (p.1, boltzmannScaleFactor lam β K η σ_next μ * p.2))

theorem boltzmannStep_def (lam β K η σ_next : ℝ) (μ : Measure (ℝ × ℝ)) :
    boltzmannStep lam β K η σ_next μ =
      (boltzmannUnscaledStep lam β K η μ).map
        (fun p ↦ (p.1, boltzmannScaleFactor lam β K η σ_next μ * p.2)) := by rfl

instance isProbabilityMeasure_boltzmannStep (lam β K η σ_next : ℝ) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (boltzmannStep lam β K η σ_next μ) := by
  rw [boltzmannStep_def]; infer_instance

/-- Discrete-time kinetic trajectory generated by iterating `boltzmannStep` along control
sequences `(K t, η t, σ_seq (t + 1))`. -/
noncomputable def boltzmannTrajectory (lam β : ℝ) (K η σ_seq : ℕ → ℝ)
    (f₀ : Measure (ℝ × ℝ)) : ℕ → Measure (ℝ × ℝ)
  | 0 => f₀
  | t + 1 =>
    boltzmannStep lam β (K t) (η t) (σ_seq (t + 1))
      (boltzmannTrajectory lam β K η σ_seq f₀ t)

@[simp, grind =] theorem boltzmannTrajectory_zero (lam β : ℝ) (K η σ_seq : ℕ → ℝ)
    (f₀ : Measure (ℝ × ℝ)) : boltzmannTrajectory lam β K η σ_seq f₀ 0 = f₀ := by rfl

@[simp, grind =] theorem boltzmannTrajectory_succ (lam β : ℝ) (K η σ_seq : ℕ → ℝ)
    (f₀ : Measure (ℝ × ℝ)) (t : ℕ) :
    boltzmannTrajectory lam β K η σ_seq f₀ (t + 1) =
      boltzmannStep lam β (K t) (η t) (σ_seq (t + 1))
        (boltzmannTrajectory lam β K η σ_seq f₀ t) := by rfl

/-- Weak formulation identity for `boltzmannStep` against any integrable observable `φ`. -/
theorem integral_boltzmannStep {lam β K η σ_next : ℝ} {μ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] {φ : ℝ × ℝ → ℝ}
    (hφ : Integrable φ (boltzmannStep lam β K η σ_next μ)) :
    ∫ w, φ w ∂boltzmannStep lam β K η σ_next μ =
      ∫ z, ∫ x_star, ∫ ρ_star, ∫ n,
        φ (lam * z.1 + Real.sqrt (1 - lam ^ 2) * n.1,
           boltzmannScaleFactor lam β K η σ_next μ *
             (z.2 + K * ((z.1 - ρ_star) + n.2 - (z.2 - x_star))))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 (Real.toNNReal (β ^ 2))))
        ∂(condDistrib Prod.fst Prod.snd μ x_star)
        ∂(matchingKernel η (Real.sqrt Var[Prod.snd; μ]) z.2)
        ∂μ := by
  set L_next := boltzmannScaleFactor lam β K η σ_next μ
  let scaleMap : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, L_next * p.2)
  have hstep : boltzmannStep lam β K η σ_next μ =
      (boltzmannCouplingMeasure β η μ).map (scaleMap ∘ boltzmannPreScalingMap lam K) := by
    rw [boltzmannStep_def, boltzmannUnscaledStep, Measure.map_map (by fun_prop) (by fun_prop)]
  rw [hstep] at hφ
  have hcomp_meas : Measurable (scaleMap ∘ boltzmannPreScalingMap lam K) := by fun_prop
  have hφ_int : Integrable (fun p ↦ φ (scaleMap (boltzmannPreScalingMap lam K p)))
      (boltzmannCouplingMeasure β η μ) :=
    (integrable_map_measure hφ.aestronglyMeasurable hcomp_meas.aemeasurable).mp hφ
  rw [hstep, integral_map hcomp_meas.aemeasurable hφ.aestronglyMeasurable]
  dsimp only [boltzmannCouplingMeasure] at hφ_int ⊢
  set κ_match := (matchingKernel η (Real.sqrt Var[Prod.snd; μ])).comap Prod.snd measurable_snd
  set κ_opp := (condSkillGivenRating μ).comap Prod.snd measurable_snd
  set noise := (gaussianReal 0 1).prod (gaussianReal 0 (Real.toNNReal (β ^ 2)))
  simp_rw [Function.comp_apply]
  rw [integral_prod _ hφ_int]
  have h1 : Integrable (fun q ↦ ∫ n, φ (scaleMap (boltzmannPreScalingMap lam K (q, n))) ∂noise)
      ((μ ⊗ₘ κ_match) ⊗ₘ κ_opp) := hφ_int.integral_prod_left
  rw [Measure.integral_compProd h1]
  have h2 : Integrable (fun p ↦ ∫ ρ_star, ∫ n,
        φ (scaleMap (boltzmannPreScalingMap lam K ((p, ρ_star), n))) ∂noise ∂(κ_opp p))
      (μ ⊗ₘ κ_match) := h1.integral_compProd
  rw [Measure.integral_compProd h2]
  simp_rw [κ_opp, κ_match, Kernel.comap_apply, condSkillGivenRating_of_isFiniteMeasure]; rfl

/-- Weak formulation identity for `boltzmannStep` against any bounded measurable test function
`φ`. -/
theorem integral_boltzmannStep_of_bounded {lam β K η σ_next : ℝ} {μ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ] {φ : ℝ × ℝ → ℝ}
    (hφ_meas : AEStronglyMeasurable φ (boltzmannStep lam β K η σ_next μ))
    {C : ℝ} (hφ_bound : ∀ w, ‖φ w‖ ≤ C) :
    ∫ w, φ w ∂boltzmannStep lam β K η σ_next μ =
      ∫ z, ∫ x_star, ∫ ρ_star, ∫ n,
        φ (lam * z.1 + Real.sqrt (1 - lam ^ 2) * n.1,
           boltzmannScaleFactor lam β K η σ_next μ *
             (z.2 + K * ((z.1 - ρ_star) + n.2 - (z.2 - x_star))))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 (Real.toNNReal (β ^ 2))))
        ∂(condDistrib Prod.fst Prod.snd μ x_star)
        ∂(matchingKernel η (Real.sqrt Var[Prod.snd; μ]) z.2)
        ∂μ :=
  integral_boltzmannStep (Integrable.of_bound hφ_meas C (Filter.Eventually.of_forall hφ_bound))

/-! ### Preservation of Gaussianity -/

private noncomputable def gaussianNoiseProduct (S : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) :
    Measure ((((ℝ × ℝ) × ℝ) × ℝ) × (ℝ × ℝ)) :=
  (((bivariateGaussian S).prod (gaussianReal 0 (Real.toNNReal (S 1 1)))).prod
    (gaussianReal 0 1)).prod
    ((gaussianReal 0 1).prod (gaussianReal 0 (Real.toNNReal (β ^ 2))))

private instance isGaussian_gaussianNoiseProduct (S : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) :
    IsGaussian (gaussianNoiseProduct S β) := by rw [gaussianNoiseProduct]; infer_instance

private lemma integral_id_gaussianNoiseProduct (S : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) :
    ∫ p, p ∂gaussianNoiseProduct S β = 0 := by
  rw [gaussianNoiseProduct]
  refine integral_id_prod_eq_zero IsGaussian.integrable_id IsGaussian.integrable_id ?_ ?_
  · refine integral_id_prod_eq_zero IsGaussian.integrable_id IsGaussian.integrable_id ?_
      integral_id_gaussianReal
    exact integral_id_prod_eq_zero IsGaussian.integrable_id IsGaussian.integrable_id
      (integral_id_bivariateGaussian S) integral_id_gaussianReal
  · exact integral_id_prod_eq_zero IsGaussian.integrable_id IsGaussian.integrable_id
      integral_id_gaussianReal integral_id_gaussianReal

private noncomputable def gaussianPreScalingCLM (S : Matrix (Fin 2) (Fin 2) ℝ)
    (lam K η : ℝ) : ((((ℝ × ℝ) × ℝ) × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ × ℝ where
  toFun p :=
    let z := p.1.1.1
    let x_star := η * z.2 + Real.sqrt (1 - η ^ 2) * p.1.1.2
    let ρ_star := (S 0 1 / S 1 1) * x_star + Real.sqrt (S 0 0 - S 0 1 ^ 2 / S 1 1) * p.1.2
    (lam * z.1 + Real.sqrt (1 - lam ^ 2) * p.2.1,
      z.2 + K * ((z.1 - ρ_star) + p.2.2 - (z.2 - x_star)))
  map_add' p q := by ext <;> dsimp only <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c p := by
    ext <;> dsimp only <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring
  cont := by fun_prop

private lemma boltzmannUnscaledStep_bivariateGaussian_eq_map {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (lam β K : ℝ) {η : ℝ} (hη : |η| ≤ 1) :
    boltzmannUnscaledStep lam β K η (bivariateGaussian S) =
      (gaussianNoiseProduct S β).map (gaussianPreScalingCLM S lam K η) := by
  set μ := bivariateGaussian S
  have hσ_cur : Real.sqrt Var[Prod.snd; μ] ^ 2 = S 1 1 := by
    rw [variance_snd_bivariateGaussian hS, Real.sq_sqrt hS.diag_nonneg]
  have h1η : 0 ≤ 1 - η ^ 2 := by have hηb := abs_le.mp hη; nlinarith [hηb.1, hηb.2]
  have hcond_nonneg : 0 ≤ S 0 0 - S 0 1 ^ 2 / S 1 1 := by
    rcases (hS.diag_nonneg (i := 1)).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero, sub_zero]; exact hS.diag_nonneg
    · have hdet := hS.det_nonneg
      have hsymm : S 1 0 = S 0 1 := by simpa using (hS.isHermitian.apply 1 0).symm
      rw [Matrix.det_fin_two, hsymm, ← sq] at hdet; rw [sub_nonneg, div_le_iff₀ hpos]; linarith
  set κ_match := (matchingKernel η (Real.sqrt Var[Prod.snd; μ])).comap Prod.snd measurable_snd
  let g₁ : (ℝ × ℝ) → ℝ → ℝ := fun z Z ↦ η * z.2 + Real.sqrt (1 - η ^ 2) * Z
  have hμ₁ : (μ.prod (gaussianReal 0 (Real.toNNReal (S 1 1)))).map
      (fun p : (ℝ × ℝ) × ℝ ↦ (p.1, g₁ p.1 p.2)) = μ ⊗ₘ κ_match := by
    refine map_prod_compProd μ (gaussianReal 0 (Real.toNNReal (S 1 1))) κ_match g₁ (by fun_prop)
      fun z ↦ ?_
    rw [Kernel.comap_apply, matchingKernel_apply, map_const_add_sqrt_mul_gaussianReal _ _ h1η,
      ← Real.toNNReal_mul h1η, hσ_cur]
  have hμ₁_snd : (μ ⊗ₘ κ_match).map Prod.snd = μ.map Prod.snd := by
    change Measure.snd (μ ⊗ₘ κ_match) = μ.map Prod.snd
    rw [Measure.snd_compProd, comp_comap_eq _ _ measurable_snd, map_snd_bivariateGaussian hS,
      show Real.toNNReal (S 1 1) = Real.toNNReal ((Real.sqrt Var[Prod.snd; μ]) ^ 2) by
        rw [hσ_cur], matchingKernel_comp_gaussianReal hη]
  let κ_opp_gauss : Kernel ((ℝ × ℝ) × ℝ) ℝ := (condGaussianKernel S).comap Prod.snd measurable_snd
  have hae_opp : ⇑((condSkillGivenRating μ).comap Prod.snd measurable_snd :
      Kernel ((ℝ × ℝ) × ℝ) ℝ) =ᵐ[μ ⊗ₘ κ_match] ⇑κ_opp_gauss := by
    have hcd :
        (condSkillGivenRating μ : ℝ → Measure ℝ) =ᵐ[μ.map Prod.snd] condGaussianKernel S := by
      filter_upwards [condDistrib_fst_snd_bivariateGaussian hS] with x_star hx
      rw [condSkillGivenRating_of_isFiniteMeasure, hx]; rfl
    rw [← hμ₁_snd] at hcd
    change (⇑(condSkillGivenRating μ) ∘ (Prod.snd : (ℝ × ℝ) × ℝ → ℝ)) =ᵐ[μ ⊗ₘ κ_match]
      (⇑(condGaussianKernel S) ∘ (Prod.snd : (ℝ × ℝ) × ℝ → ℝ))
    exact ae_eq_comp measurable_snd.aemeasurable hcd
  let g₂ : ((ℝ × ℝ) × ℝ) → ℝ → ℝ := fun q ζ ↦
    (S 0 1 / S 1 1) * q.2 + Real.sqrt (S 0 0 - S 0 1 ^ 2 / S 1 1) * ζ
  have hμ₂ : (((μ ⊗ₘ κ_match).prod (gaussianReal 0 1))).map
      (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ (p.1, g₂ p.1 p.2)) =
      (μ ⊗ₘ κ_match) ⊗ₘ ((condSkillGivenRating μ).comap Prod.snd measurable_snd) := by
    rw [Measure.compProd_congr hae_opp]
    refine map_prod_compProd (μ ⊗ₘ κ_match) (gaussianReal 0 1) κ_opp_gauss g₂ (by fun_prop)
      fun q ↦ ?_
    rw [Kernel.comap_apply, map_const_add_sqrt_mul_gaussianReal _ _ hcond_nonneg, mul_one]; rfl
  let Φ₁ : ((ℝ × ℝ) × ℝ) × ℝ → ((ℝ × ℝ) × ℝ) × ℝ := fun p ↦ (p.1, g₂ p.1 p.2)
  let Φ₀ : ((ℝ × ℝ) × ℝ) × ℝ → ((ℝ × ℝ) × ℝ) × ℝ :=
    Prod.map (fun p : (ℝ × ℝ) × ℝ ↦ (p.1, g₁ p.1 p.2)) id
  have hμ₂' : (((μ.prod (gaussianReal 0 (Real.toNNReal (S 1 1)))).prod (gaussianReal 0 1))).map
      (Φ₁ ∘ Φ₀) =
      (μ ⊗ₘ κ_match) ⊗ₘ ((condSkillGivenRating μ).comap Prod.snd measurable_snd) := by
    rw [← Measure.map_map (by fun_prop) (by fun_prop), ← hμ₂]
    congr 1; rw [← hμ₁]
    calc ((μ.prod (gaussianReal 0 (Real.toNNReal (S 1 1)))).prod (gaussianReal 0 1)).map Φ₀
        = ((μ.prod (gaussianReal 0 (Real.toNNReal (S 1 1)))).map
            (fun p ↦ (p.1, g₁ p.1 p.2))).prod ((gaussianReal 0 1).map id) :=
          (Measure.map_prod_map _ _ (by fun_prop) measurable_id).symm
      _ = _ := by rw [Measure.map_id]
  have hcoupl : boltzmannCouplingMeasure β η μ =
      (gaussianNoiseProduct S β).map (Prod.map (Φ₁ ∘ Φ₀) id) := by
    rw [boltzmannCouplingMeasure, ← hμ₂', gaussianNoiseProduct]
    conv_lhs =>
      rhs
      rw [← Measure.map_id (μ := (gaussianReal 0 1).prod (gaussianReal 0 (Real.toNNReal (β ^ 2))))]
    exact Measure.map_prod_map _ _ (by fun_prop : Measurable (Φ₁ ∘ Φ₀)) measurable_id
  rw [boltzmannUnscaledStep, hcoupl, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Preservation of centered bivariate Gaussianity under one step of `boltzmannStep` when
`|η| ≤ 1`. -/
theorem boltzmannStep_isCenteredBivariateGaussian {lam β K η σ_next : ℝ}
    {μ : Measure (ℝ × ℝ)} (hμ : IsCenteredBivariateGaussian μ) (hη : |η| ≤ 1) :
    IsCenteredBivariateGaussian (boltzmannStep lam β K η σ_next μ) := by
  rcases hμ with ⟨S, hS, rfl⟩
  set L_scale : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (boltzmannScaleFactor lam β K η σ_next (bivariateGaussian S) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hstep : boltzmannStep lam β K η σ_next (bivariateGaussian S) =
      (gaussianNoiseProduct S β).map (L_scale ∘L gaussianPreScalingCLM S lam K η) := by
    rw [boltzmannStep_def, boltzmannUnscaledStep_bivariateGaussian_eq_map hS lam β K hη,
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have : IsGaussian (boltzmannStep lam β K η σ_next (bivariateGaussian S)) := by
    rw [hstep]; infer_instance
  refine isCenteredBivariateGaussian_of_isGaussian ?_
  rw [hstep, ContinuousLinearMap.integral_id_map IsGaussian.integrable_id
    (L_scale ∘L gaussianPreScalingCLM S lam K η), integral_id_gaussianNoiseProduct, map_zero]

/-- Preservation of centered bivariate Gaussianity along any kinetic trajectory
`boltzmannTrajectory` starting from a centered bivariate Gaussian initial distribution. -/
theorem boltzmannTrajectory_isCenteredBivariateGaussian {lam β : ℝ} {K η σ_seq : ℕ → ℝ}
    {f₀ : Measure (ℝ × ℝ)} (hf₀ : IsCenteredBivariateGaussian f₀)
    (hη : ∀ t, η t ∈ Set.Ico (0 : ℝ) 1) (t : ℕ) :
    IsCenteredBivariateGaussian (boltzmannTrajectory lam β K η σ_seq f₀ t) := by
  induction t with
  | zero => exact hf₀
  | succ t ih =>
    exact boltzmannStep_isCenteredBivariateGaussian ih
      (abs_le.mpr ⟨by linarith [(hη t).1], (hη t).2.le⟩)

/-! ### Accuracy Transition Function and Variance Derivation -/

private lemma variance_bivariate_step_helper (β r K η σ lam : ℝ)
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hr0 : σ = 0 → r = 0)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    let S := bivariateGaussianCov 1 r σ
    let P := gaussianNoiseProduct S β
    let L := gaussianPreScalingCLM S lam K η
    Var[fun p ↦ (L p).1; P] = 1 ∧
      Var[fun p ↦ (L p).2; P] = preScalingVar β r K η σ ∧
      cov[fun p ↦ (L p).1, fun p ↦ (L p).2; P] = lam * transitionNum r K η σ := by
  intro S P L
  have hS : S.PosSemidef := bivariateGaussianCov_one_posSemidef (abs_le.mpr hr) σ
  let ρ : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ × ℝ) → ℝ := fun p ↦ p.1.1.1.1
  let X : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ × ℝ) → ℝ := fun p ↦ p.1.1.1.2
  let Z : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ × ℝ) → ℝ := fun p ↦ p.1.1.2
  let ζ : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ × ℝ) → ℝ := fun p ↦ p.1.2
  let ξ : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ × ℝ) → ℝ := fun p ↦ p.2.1
  let ω : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ × ℝ) → ℝ := fun p ↦ p.2.2
  let μ0 : Measure (ℝ × ℝ) := bivariateGaussian S
  let μZ : Measure ℝ := gaussianReal 0 (Real.toNNReal (S 1 1))
  let μ1 : Measure ℝ := gaussianReal 0 1
  let μω : Measure ℝ := gaussianReal 0 (Real.toNNReal (β ^ 2))
  have hmp_top : MeasurePreserving id P (((μ0.prod μZ).prod μ1).prod (μ1.prod μω)) :=
    MeasurePreserving.id _
  have hmp0Zζ : MeasurePreserving (fun p : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ × ℝ) ↦ p.1) P
      ((μ0.prod μZ).prod μ1) := measurePreserving_fst (μ := (μ0.prod μZ).prod μ1) (ν := μ1.prod μω)
  have hmp0Z : MeasurePreserving (fun p : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ × ℝ) ↦ p.1.1) P (μ0.prod μZ) :=
    (measurePreserving_fst (μ := μ0.prod μZ) (ν := μ1)).comp hmp0Zζ
  have hmp0 : MeasurePreserving (fun p : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ × ℝ) ↦ p.1.1.1) P μ0 :=
    (measurePreserving_fst (μ := μ0) (ν := μZ)).comp hmp0Z
  have hmp_noise : MeasurePreserving (fun p : ((((ℝ × ℝ) × ℝ) × ℝ) × ℝ × ℝ) ↦ p.2) P
      (μ1.prod μω) := measurePreserving_snd (μ := (μ0.prod μZ).prod μ1) (ν := μ1.prod μω)
  have hm0_1 : MemLp Prod.fst 2 μ0 := memLp_fst_bivariateGaussian S (by simp)
  have hm0_2 : MemLp Prod.snd 2 μ0 := memLp_snd_bivariateGaussian S (by simp)
  have hmρ : MemLp ρ 2 P := hm0_1.comp_measurePreserving hmp0
  have hmX : MemLp X 2 P := hm0_2.comp_measurePreserving hmp0
  have hmpZ : MeasurePreserving Z P μZ :=
    (measurePreserving_snd (μ := μ0) (ν := μZ)).comp hmp0Z
  have hmpζ : MeasurePreserving ζ P μ1 :=
    (measurePreserving_snd (μ := μ0.prod μZ) (ν := μ1)).comp hmp0Zζ
  have hmpξ : MeasurePreserving ξ P μ1 :=
    (measurePreserving_fst (μ := μ1) (ν := μω)).comp hmp_noise
  have hmpω : MeasurePreserving ω P μω :=
    (measurePreserving_snd (μ := μ1) (ν := μω)).comp hmp_noise
  have hmZ : MemLp Z 2 P := (memLp_id_gaussianReal 2).comp_measurePreserving hmpZ
  have hmζ : MemLp ζ 2 P := (memLp_id_gaussianReal 2).comp_measurePreserving hmpζ
  have hmξ : MemLp ξ 2 P := (memLp_id_gaussianReal 2).comp_measurePreserving hmpξ
  have hmω : MemLp ω 2 P := (memLp_id_gaussianReal 2).comp_measurePreserving hmpω
  have hvρ : Var[ρ; P] = 1 := by
    rw [show ρ = fun p ↦ Prod.fst p.1.1.1 from rfl,
      hmp0.variance_fun_comp measurable_fst.aemeasurable, variance_fst_bivariateGaussian hS]; rfl
  have hvX : Var[X; P] = σ ^ 2 := by
    rw [show X = fun p ↦ Prod.snd p.1.1.1 from rfl,
      hmp0.variance_fun_comp measurable_snd.aemeasurable, variance_snd_bivariateGaussian hS]; rfl
  have hcovρX : cov[ρ, X; P] = r * σ := by
    have h2 := hmp0.hasLaw.covariance_fun_comp (f := Prod.fst) (g := Prod.snd)
      (by fun_prop) (by fun_prop)
    rw [covariance_fst_snd_bivariateGaussian hS] at h2; exact h2
  have hvZ : Var[Z; P] = σ ^ 2 := by
    rw [hmpZ.hasLaw.variance_eq, variance_id_gaussianReal]
    simpa [μZ, S] using Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
  have hvζ : Var[ζ; P] = 1 := by
    rw [hmpζ.hasLaw.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hvξ : Var[ξ; P] = 1 := by
    rw [hmpξ.hasLaw.variance_eq, variance_id_gaussianReal, NNReal.coe_one]
  have hvω : Var[ω; P] = β ^ 2 := by
    rw [hmpω.hasLaw.variance_eq, variance_id_gaussianReal]
    simpa [μω] using Real.coe_toNNReal (β ^ 2) (sq_nonneg β)
  let b_eta := Real.sqrt (1 - η ^ 2)
  let c_lam := Real.sqrt (1 - lam ^ 2)
  let m := S 0 1 / S 1 1
  let s := Real.sqrt (S 0 0 - S 0 1 ^ 2 / S 1 1)
  have hbη2 : b_eta ^ 2 = 1 - η ^ 2 := Real.sq_sqrt (by nlinarith [hη.1, hη.2])
  have hc_lam2 : c_lam ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt (by nlinarith [hlam.1, hlam.2])
  have hmσ2 : m * σ ^ 2 = r * σ := by
    simp only [m, S, bivariateGaussianCov_zero_one, bivariateGaussianCov_one_one]
    by_cases hσ0 : σ = 0 <;> [simp [hσ0]; field_simp [pow_ne_zero 2 hσ0]]
  have hmrσ : m * (r * σ) = r ^ 2 := by
    simp only [m, S, bivariateGaussianCov_zero_one, bivariateGaussianCov_one_one]
    by_cases hσ0 : σ = 0 <;> [(rw [hr0 hσ0]; simp [hσ0]); field_simp [pow_ne_zero 2 hσ0]]
  have hm2σ2 : m ^ 2 * σ ^ 2 = r ^ 2 := by
    calc m ^ 2 * σ ^ 2 = m * (m * σ ^ 2) := by ring
      _ = m * (r * σ) := by rw [hmσ2]
      _ = r ^ 2 := hmrσ
  have hs2 : s ^ 2 = 1 - r ^ 2 := by
    have hcond : 0 ≤ S 0 0 - S 0 1 ^ 2 / S 1 1 := by
      simp only [S, bivariateGaussianCov_zero_zero, bivariateGaussianCov_zero_one,
        bivariateGaussianCov_one_one]
      by_cases hσ0 : σ = 0
      · simp [hσ0]
      · have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ0
        have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
        rw [sub_nonneg, div_le_iff₀ hσ2]; nlinarith [sq_nonneg σ]
    rw [show s ^ 2 = S 0 0 - S 0 1 ^ 2 / S 1 1 from Real.sq_sqrt hcond]
    simp only [S, bivariateGaussianCov_zero_zero, bivariateGaussianCov_zero_one,
      bivariateGaussianCov_one_one]
    by_cases hσ0 : σ = 0 <;> [(rw [hr0 hσ0]; simp [hσ0]); field_simp [pow_ne_zero 2 hσ0]]
  let α_X : ℝ := (1 - K) + K * (1 - m) * η
  let α_Z : ℝ := K * (1 - m) * b_eta
  let α_ζ : ℝ := -K * s
  let U₀ : _ → ℝ := fun p ↦ K * ρ p + α_X * X p
  let U₁ : _ → ℝ := fun p ↦ α_Z * Z p
  let U₂ : _ → ℝ := fun p ↦ α_ζ * ζ p
  let U₃ : _ → ℝ := fun p ↦ K * ω p
  have hmU₀_0 : MemLp (fun z : ℝ × ℝ ↦ K * z.1 + α_X * z.2) 2 μ0 :=
    (hm0_1.const_mul K).add (hm0_2.const_mul α_X)
  have hmU₀ : MemLp U₀ 2 P := (hmρ.const_mul K).add (hmX.const_mul α_X)
  have hmU₁ : MemLp U₁ 2 P := hmZ.const_mul α_Z
  have hmU₂ : MemLp U₂ 2 P := hmζ.const_mul α_ζ
  have hmU₃ : MemLp U₃ 2 P := hmω.const_mul K
  have hcov_ρξ : cov[ρ, ξ; P] = 0 := cov_fst_snd_of_prod hmp_top.hasLaw
    (measurable_fst.comp (measurable_fst.comp measurable_fst)) measurable_fst
    ((hm0_1.comp_fst _).comp_fst _) ((memLp_id_gaussianReal 2).comp_fst _)
  have hcov_U₀U₁ : cov[U₀, U₁; P] = 0 := cov_fst_snd_of_prod hmp0Z.hasLaw (by fun_prop)
    (by fun_prop) hmU₀_0 ((memLp_id_gaussianReal 2).const_mul α_Z)
  have hcov_U₀₁U₂ : cov[U₀ + U₁, U₂; P] = 0 := cov_fst_snd_of_prod hmp0Zζ.hasLaw (by fun_prop)
    (by fun_prop) ((hmU₀_0.comp_fst _).add (((memLp_id_gaussianReal 2).comp_snd _).const_mul α_Z))
    ((memLp_id_gaussianReal 2).const_mul α_ζ)
  have hcov_U₀₁₂U₃ : cov[(U₀ + U₁) + U₂, U₃; P] = 0 := cov_fst_snd_of_prod hmp_top.hasLaw
    (by fun_prop) (by fun_prop)
    ((((hmU₀_0.comp_fst _).add (((memLp_id_gaussianReal 2).comp_snd _).const_mul α_Z)).comp_fst
      _).add (((memLp_id_gaussianReal 2).comp_snd _).const_mul α_ζ))
    (((memLp_id_gaussianReal 2).comp_snd _).const_mul K)
  have hcov_ξω : cov[ξ, ω; P] = 0 := cov_fst_snd_of_prod hmp_noise.hasLaw measurable_id
    measurable_id (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)
  have hcov_ρU₁₂₃ : cov[ρ, U₁ + U₂ + U₃; P] = 0 := by
    have h1 : cov[ρ, U₁; P] = 0 := cov_fst_snd_of_prod hmp0Z.hasLaw measurable_fst (by fun_prop)
      hm0_1 ((memLp_id_gaussianReal 2).const_mul α_Z)
    have h2 : cov[ρ, U₂; P] = 0 := cov_fst_snd_of_prod hmp0Zζ.hasLaw
      (measurable_fst.comp measurable_fst) (by fun_prop) (hm0_1.comp_fst _)
      ((memLp_id_gaussianReal 2).const_mul α_ζ)
    have h3 : cov[ρ, U₃; P] = 0 := cov_fst_snd_of_prod hmp_top.hasLaw
      (measurable_fst.comp (measurable_fst.comp measurable_fst)) (by fun_prop)
      ((hm0_1.comp_fst _).comp_fst _) (((memLp_id_gaussianReal 2).comp_snd _).const_mul K)
    rw [covariance_add_right hmρ (hmU₁.add hmU₂) hmU₃, covariance_add_right hmρ hmU₁ hmU₂,
      h1, h2, h3, zero_add, zero_add]
  have hL1 : (fun p ↦ (L p).1) = fun p ↦ lam * ρ p + c_lam * ξ p := rfl
  have hL2 : (fun p ↦ (L p).2) = ((U₀ + U₁) + U₂) + U₃ := by
    ext p; simp only [Pi.add_apply, U₀, U₁, U₂, U₃, α_X, α_Z, α_ζ, L, gaussianPreScalingCLM,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hL1, variance_fun_add (hmρ.const_mul lam) (hmξ.const_mul c_lam), variance_const_mul,
      variance_const_mul, covariance_const_mul_left, covariance_const_mul_right,
      hvρ, hvξ, hcov_ρξ, hc_lam2]; ring
  · have hvU₀ : Var[U₀; P] = K ^ 2 + 2 * K * α_X * (r * σ) + α_X ^ 2 * σ ^ 2 := by
      rw [show U₀ = (fun p ↦ K * ρ p) + (fun p ↦ α_X * X p) from rfl,
        variance_add (hmρ.const_mul K) (hmX.const_mul α_X), variance_const_mul, variance_const_mul,
        covariance_const_mul_left, covariance_const_mul_right, hvρ, hvX, hcovρX]; ring
    have hvU₁ : Var[U₁; P] = α_Z ^ 2 * σ ^ 2 := by
      rw [show U₁ = fun p ↦ α_Z * Z p from rfl, variance_const_mul, hvZ]
    have hvU₂ : Var[U₂; P] = α_ζ ^ 2 := by
      rw [show U₂ = fun p ↦ α_ζ * ζ p from rfl, variance_const_mul, hvζ, mul_one]
    have hvU₃ : Var[U₃; P] = K ^ 2 * β ^ 2 := by
      rw [show U₃ = fun p ↦ K * ω p from rfl, variance_const_mul, hvω]
    rw [hL2, variance_add ((hmU₀.add hmU₁).add hmU₂) hmU₃, variance_add (hmU₀.add hmU₁) hmU₂,
      variance_add hmU₀ hmU₁, hcov_U₀U₁, hcov_U₀₁U₂, hcov_U₀₁₂U₃, hvU₀, hvU₁, hvU₂, hvU₃,
      preScalingVar_eq_expanded]
    simp only [α_X, α_Z, α_ζ]
    calc (K ^ 2 + 2 * K * (1 - K + K * (1 - m) * η) * (r * σ) +
            (1 - K + K * (1 - m) * η) ^ 2 * σ ^ 2) + 2 * 0 +
          (K * (1 - m) * b_eta) ^ 2 * σ ^ 2 + 2 * 0 + (-K * s) ^ 2 + 2 * 0 + K ^ 2 * β ^ 2
        = K ^ 2 + 2 * K * (1 - K + K * η) * (r * σ) - 2 * K ^ 2 * η * (m * (r * σ)) +
            (1 - K + K * η) ^ 2 * σ ^ 2 - 2 * (1 - K + K * η) * K * η * (m * σ ^ 2) +
            K ^ 2 * η ^ 2 * (m ^ 2 * σ ^ 2) +
            K ^ 2 * b_eta ^ 2 * (σ ^ 2 - 2 * (m * σ ^ 2) + m ^ 2 * σ ^ 2) +
            K ^ 2 * s ^ 2 + K ^ 2 * β ^ 2 := by ring
      _ = _ := by rw [hmσ2, hmrσ, hm2σ2, hbη2, hs2]; ring
  · have hcov_ρU₀ : cov[ρ, U₀; P] = K + ((1 - K) + K * (1 - m) * η) * (r * σ) := by
      rw [show U₀ = (fun p ↦ K * ρ p) + (fun p ↦ α_X * X p) from rfl,
        covariance_add_right hmρ (hmρ.const_mul K) (hmX.const_mul α_X),
        covariance_const_mul_right, covariance_const_mul_right,
        covariance_self hmρ.aemeasurable, hvρ, hcovρX]; simp only [α_X]; ring
    have hcov_ξL2 : cov[ξ, (U₀ + U₁) + U₂ + U₃; P] = 0 := by
      have hU₀₁₂ : cov[U₀ + U₁ + U₂, ξ; P] = 0 := cov_fst_snd_of_prod hmp_top.hasLaw (by fun_prop)
        measurable_fst ((((hmU₀_0.comp_fst _).add (((memLp_id_gaussianReal 2).comp_snd _).const_mul
          α_Z)).comp_fst _).add (((memLp_id_gaussianReal 2).comp_snd _).const_mul α_ζ))
        ((memLp_id_gaussianReal 2).comp_fst _)
      have hU₃ : cov[ξ, U₃; P] = 0 := by
        rw [show U₃ = fun p ↦ K * ω p from rfl, covariance_const_mul_right, hcov_ξω, mul_zero]
      rw [covariance_add_right hmξ ((hmU₀.add hmU₁).add hmU₂) hmU₃, covariance_comm ξ _,
        hU₀₁₂, hU₃, add_zero]
    rw [hL1, hL2, show (fun p ↦ lam * ρ p + c_lam * ξ p) =
        (fun p ↦ lam * ρ p) + (fun p ↦ c_lam * ξ p) from rfl,
      covariance_add_left (hmρ.const_mul lam) (hmξ.const_mul c_lam)
        (((hmU₀.add hmU₁).add hmU₂).add hmU₃), covariance_const_mul_left, covariance_const_mul_left,
      hcov_ξL2, mul_zero, add_zero,
      show ((U₀ + U₁) + U₂) + U₃ = U₀ + (U₁ + U₂ + U₃) by ext p; simp [Pi.add_apply]; ring,
      covariance_add_right hmρ hmU₀ ((hmU₁.add hmU₂).add hmU₃),
      hcov_ρU₀, hcov_ρU₁₂₃, add_zero, transitionNum_def]
    calc lam * (K + (1 - K + K * (1 - m) * η) * (r * σ))
        = lam * (K + (1 - K + K * η) * (r * σ) - K * η * (m * (r * σ))) := by ring
      _ = lam * (r * σ * (1 - K * (1 - η)) + K * (1 - η * r ^ 2)) := by rw [hmrσ]; ring

private lemma preScalingVar_pos_of_params {β r K η σ : ℝ} (hσ : 0 ≤ σ)
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hK : 0 < K) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    0 < preScalingVar β r K η σ := by
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · exact preScalingVar_zero_sigma_pos β hK.ne' (abs_le.mpr hr) hη
  · exact preScalingVar_pos β K hσ_pos (abs_le.mpr hr) hη

/-- Exact pre-scaling rating variance `Var[Prod.snd; boltzmannUnscaledStep ...] = preScalingVar`. -/
theorem variance_snd_boltzmannUnscaledStep {lam β r K η σ : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hr0 : σ = 0 → r = 0)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    Var[Prod.snd;
        boltzmannUnscaledStep lam β K η (bivariateGaussian (bivariateGaussianCov 1 r σ))] =
      preScalingVar β r K η σ := by
  have hS := bivariateGaussianCov_one_posSemidef (abs_le.mpr hr) σ
  have hη_abs : |η| ≤ 1 := abs_le.mpr ⟨by linarith [hη.1], hη.2.le⟩
  rw [boltzmannUnscaledStep_bivariateGaussian_eq_map hS lam β K hη_abs,
    variance_map (by fun_prop) (by fun_prop)]
  exact (variance_bivariate_step_helper β r K η σ lam hr hr0 hlam hη).2.1

private lemma boltzmannScaleFactor_bivariateGaussianCov (lam β : ℝ) {r K η σ : ℝ} (σ_next : ℝ)
    (hσ : 0 ≤ σ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hr0 : σ = 0 → r = 0)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hK : 0 < K) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    boltzmannScaleFactor lam β K η σ_next (bivariateGaussian (bivariateGaussianCov 1 r σ)) =
      σ_next / Real.sqrt (preScalingVar β r K η σ) := by
  set μ := bivariateGaussian (bivariateGaussianCov 1 r σ)
  have hvar_pre := variance_snd_boltzmannUnscaledStep (lam := lam) (β := β) (K := K) hr hr0 hlam hη
  have hpos : 0 < preScalingVar β r K η σ := preScalingVar_pos_of_params hσ hr hK hη
  have hstd_pos : 0 < boltzmannPreScalingStd lam β K η μ := by
    rw [boltzmannPreScalingStd, hvar_pre]; exact Real.sqrt_pos.mpr hpos
  rw [boltzmannScaleFactor]
  split_ifs with h0
  · exact absurd h0 hstd_pos.ne'
  · rw [boltzmannPreScalingStd, hvar_pre]

/-- First-coordinate (skill) variance of a single kinetic update from a centered bivariate Gaussian
equals `1`. -/
theorem variance_fst_boltzmannStep {lam β r K η σ σ_next : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hr0 : σ = 0 → r = 0)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    Var[Prod.fst; boltzmannStep lam β K η σ_next
        (bivariateGaussian (bivariateGaussianCov 1 r σ))] = 1 := by
  have hS := bivariateGaussianCov_one_posSemidef (abs_le.mpr hr) σ
  have hη_abs : |η| ≤ 1 := abs_le.mpr ⟨by linarith [hη.1], hη.2.le⟩
  rw [boltzmannStep_def, boltzmannUnscaledStep_bivariateGaussian_eq_map hS lam β K hη_abs,
    Measure.map_map (by fun_prop) (by fun_prop), variance_map (by fun_prop) (by fun_prop)]
  exact (variance_bivariate_step_helper β r K η σ lam hr hr0 hlam hη).1

/-- Second-coordinate (scaled rating) variance of a single kinetic update equals `σ_next²`. -/
theorem variance_snd_boltzmannStep {lam β r K η σ σ_next : ℝ}
    (hσ : 0 ≤ σ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hr0 : σ = 0 → r = 0)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hK : 0 < K) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    Var[Prod.snd; boltzmannStep lam β K η σ_next
        (bivariateGaussian (bivariateGaussianCov 1 r σ))] = σ_next ^ 2 := by
  set μ := bivariateGaussian (bivariateGaussianCov 1 r σ)
  have hvar_pre := variance_snd_boltzmannUnscaledStep (lam := lam) (β := β) (K := K) hr hr0 hlam hη
  have hpos : 0 < preScalingVar β r K η σ := preScalingVar_pos_of_params hσ hr hK hη
  have hL := boltzmannScaleFactor_bivariateGaussianCov lam β σ_next hσ hr hr0 hlam hK hη
  rw [boltzmannStep_def, variance_map (by fun_prop) (by fun_prop),
    show Prod.snd ∘ (fun p : ℝ × ℝ ↦ (p.1, boltzmannScaleFactor lam β K η σ_next μ * p.2)) =
      fun p ↦ boltzmannScaleFactor lam β K η σ_next μ * p.2 from rfl,
    variance_const_mul, hvar_pre, hL, div_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']

/-- Cross-covariance of skill and scaled rating after one kinetic update equals
`σ_next * transitionPsi lam β r K η σ`. -/
theorem covariance_boltzmannStep {lam β r K η σ σ_next : ℝ}
    (hσ : 0 ≤ σ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hr0 : σ = 0 → r = 0)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hK : 0 < K) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    cov[Prod.fst, Prod.snd; boltzmannStep lam β K η σ_next
        (bivariateGaussian (bivariateGaussianCov 1 r σ))] =
      σ_next * transitionPsi lam β r K η σ := by
  have hS := bivariateGaussianCov_one_posSemidef (abs_le.mpr hr) σ
  have hη_abs : |η| ≤ 1 := abs_le.mpr ⟨by linarith [hη.1], hη.2.le⟩
  have hL := boltzmannScaleFactor_bivariateGaussianCov lam β σ_next hσ hr hr0 hlam hK hη
  rw [boltzmannStep_def, boltzmannUnscaledStep_bivariateGaussian_eq_map hS lam β K hη_abs,
    Measure.map_map (by fun_prop) (by fun_prop),
    covariance_map_fun (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [Function.comp_apply]
  rw [covariance_const_mul_right,
    (variance_bivariate_step_helper β r K η σ lam hr hr0 hlam hη).2.2, hL, transitionPsi_def]
  ring

/-- Next-step correlation `cov[Prod.fst, Prod.snd; f_{t+1}] / (√Var[Prod.fst] * √Var[Prod.snd])`
equals `transitionPsi lam β r K η σ`. -/
theorem corr_boltzmannStep {lam β r K η σ σ_next : ℝ}
    (hσ : 0 ≤ σ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hr0 : σ = 0 → r = 0)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hK : 0 < K) (hη : η ∈ Set.Ico (0 : ℝ) 1)
    (hσ_next : 0 < σ_next) :
    let f_next := boltzmannStep lam β K η σ_next
      (bivariateGaussian (bivariateGaussianCov 1 r σ))
    cov[Prod.fst, Prod.snd; f_next] /
      (Real.sqrt Var[Prod.fst; f_next] * Real.sqrt Var[Prod.snd; f_next]) =
      transitionPsi lam β r K η σ := by
  intro f_next
  rw [covariance_boltzmannStep hσ hr hr0 hlam hK hη, variance_fst_boltzmannStep hr hr0 hlam hη,
    variance_snd_boltzmannStep hσ hr hr0 hlam hK hη, Real.sqrt_one, Real.sqrt_sq hσ_next.le,
    one_mul]
  field_simp [hσ_next.ne']

/-- Exact closed-form Gaussian update: one step of `boltzmannStep` from
`bivariateGaussian (bivariateGaussianCov 1 r σ)` equals
`bivariateGaussian (bivariateGaussianCov 1 (transitionPsi lam β r K η σ) σ_next)`. -/
theorem boltzmannStep_bivariateGaussianCov {lam β r K η σ σ_next : ℝ}
    (hσ : 0 ≤ σ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hr0 : σ = 0 → r = 0)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hK : 0 < K) (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    boltzmannStep lam β K η σ_next (bivariateGaussian (bivariateGaussianCov 1 r σ)) =
      bivariateGaussian (bivariateGaussianCov 1 (transitionPsi lam β r K η σ) σ_next) := by
  have hS := bivariateGaussianCov_one_posSemidef (abs_le.mpr hr) σ
  have hη_abs : |η| ≤ 1 := abs_le.mpr ⟨by linarith [hη.1], hη.2.le⟩
  have hgauss := boltzmannStep_isCenteredBivariateGaussian
    (lam := lam) (β := β) (K := K) (σ_next := σ_next) ⟨_, hS, rfl⟩ hη_abs
  have : IsGaussian (boltzmannStep lam β K η σ_next
      (bivariateGaussian (bivariateGaussianCov 1 r σ))) := hgauss.isGaussian
  rcases hgauss with ⟨S_next, hS_next, h_eq⟩
  have hmat : S_next = bivariateGaussianCov 1 (transitionPsi lam β r K η σ) σ_next := by
    ext i j; fin_cases i <;> fin_cases j
    · change S_next 0 0 = 1
      rw [← variance_fst_bivariateGaussian hS_next, ← h_eq]
      exact variance_fst_boltzmannStep hr hr0 hlam hη
    · change S_next 0 1 = transitionPsi lam β r K η σ * σ_next
      rw [← covariance_fst_snd_bivariateGaussian hS_next, ← h_eq,
        covariance_boltzmannStep hσ hr hr0 hlam hK hη, mul_comm]
    · change S_next 1 0 = transitionPsi lam β r K η σ * σ_next
      rw [show S_next 1 0 = S_next 0 1 by simpa using (hS_next.isHermitian.apply 1 0).symm,
        ← covariance_fst_snd_bivariateGaussian hS_next, ← h_eq,
        covariance_boltzmannStep hσ hr hr0 hlam hK hη, mul_comm]
    · change S_next 1 1 = σ_next ^ 2
      rw [← variance_snd_bivariateGaussian hS_next, ← h_eq]
      exact variance_snd_boltzmannStep hσ hr hr0 hlam hK hη
  rw [h_eq, hmat]

/-- Macroscopic reduction along the entire kinetic trajectory: starting from
`f₀ = bivariateGaussian (bivariateGaussianCov 1 0 0)`, `boltzmannTrajectory` equals
`bivariateGaussian (bivariateGaussianCov 1 (r_seq t) (σ_seq t))` for all `t : ℕ`, where
`r_seq 0 = 0`, `σ_seq 0 = 0`, and
`r_seq (t + 1) = transitionPsi lam β (r_seq t) (K t) (η t) (σ_seq t)`. -/
theorem boltzmannTrajectory_eq_bivariateGaussianCov {lam β : ℝ} {K η σ_seq r_seq : ℕ → ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hK : ∀ t, 0 < K t)
    (hη : ∀ t, η t ∈ Set.Ico (0 : ℝ) 1) (hσ0 : σ_seq 0 = 0) (hσ_pos : ∀ t, 0 < σ_seq (t + 1))
    (hr0 : r_seq 0 = 0)
    (hr_rec : ∀ t, r_seq (t + 1) = transitionPsi lam β (r_seq t) (K t) (η t) (σ_seq t)) :
    ∀ t : ℕ,
      boltzmannTrajectory lam β K η σ_seq
          (bivariateGaussian (bivariateGaussianCov 1 0 0)) t =
        bivariateGaussian (bivariateGaussianCov 1 (r_seq t) (σ_seq t)) ∧
      r_seq t ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 ≤ σ_seq t := by
  intro t
  induction t with
  | zero =>
    refine ⟨?_, ⟨by norm_num [hr0], by norm_num [hr0]⟩, by simp [hσ0]⟩
    rw [boltzmannTrajectory, hr0, hσ0]
  | succ t ih =>
    rcases ih with ⟨hf_eq, hr_t, hσ_t⟩
    have hr_icc : r_seq t ∈ Set.Icc (-1 : ℝ) 1 := ⟨hr_t.1.le, hr_t.2.le⟩
    have hσr0 : σ_seq t = 0 → r_seq t = 0 := fun h ↦ by
      cases t with
      | zero => exact hr0
      | succ k => exact absurd h (hσ_pos k).ne'
    have hstep : boltzmannTrajectory lam β K η σ_seq
        (bivariateGaussian (bivariateGaussianCov 1 0 0)) (t + 1) =
        bivariateGaussian (bivariateGaussianCov 1 (r_seq (t + 1)) (σ_seq (t + 1))) := by
      rw [boltzmannTrajectory, hf_eq, hr_rec t]
      exact boltzmannStep_bivariateGaussianCov hσ_t hr_icc hσr0 hlam (hK t) (hη t)
    have hr_bound : |r_seq (t + 1)| < 1 := by
      rw [hr_rec t]
      cases t with
      | zero =>
        rw [hσ0, hr0]
        exact (abs_transitionPsi_zero_sigma_le hlam.1 β
          (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1) (hη 0) (hK 0)).trans_lt
          (invariantPhi_lt_one hlam.1 hlam.2 β
            (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1))
      | succ k =>
        exact (abs_transitionPsi_le_invariantPhi hlam.1 β hr_t (hη (k + 1)) (hσ_pos k)
          (K (k + 1))).trans_lt (invariantPhi_lt_one hlam.1 hlam.2 β hr_t)
    exact ⟨hstep, abs_lt.mp hr_bound, (hσ_pos t).le⟩

end Papers.arxiv_2512_22038.MeanFieldRating
