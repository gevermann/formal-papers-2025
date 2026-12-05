module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Langmore, "Moment Expansions of the
   Energy Distance", arXiv:2505.20647 (v1), https://arxiv.org/abs/2505.20647. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# M-Dependent Marginal Expansion and Covariance Gradient Cosine Similarity

This module formalizes two core sections of Ian Langmore, *"Moment Expansions of the Energy
Distance"* (`arXiv:2505.20647v1`):

1. **Section 2 (Leading marginal approximation and perturbative Taylor expansion)**:
   - `marginalEnergyLead`: the leading marginal energy proxy
     `\sqrt{\mu_1^2 + 2\lambda^2} - \frac{1}{\sqrt{2}}\sqrt{\lambda^2 + \delta^2/2} -
     \frac{1}{\sqrt{2}}\sqrt{\lambda^2 - \delta^2/2}`.
   - `mDependent_marginal_expectation_identities`: derivation of `marginalEnergyLead` from
     independent square-integrable marginal random variables `X₁, Y₁` and independent identically
     distributed copies `X₁', Y₁'`.
   - `mDependent_asymptotic_result_bound` and `mDependent_asymptotic_result_isBigO`: explicit
     fifth-order Taylor remainder bound
     `|\mathrm{marginalEnergyLead}(\mu_1, \lambda, \delta) - 2^{-3/2}(\mu_1^2/\lambda -
     \mu_1^4/(8\lambda^3) + \delta^4/(8\lambda^3))| \le 4(\mu_1^6 + \delta^6)/\lambda^5` for
     `\mu_1^2 + \delta^2 \le \lambda^2` (`\lambda > 0`) and its asymptotic `O(\lambda^{-5})` form.
   - `sqrt_sq_add_taylor_bound` and `not_sqrt_sq_add_naive_taylor`: repaired delta-method Taylor
     bound for `\sqrt{\nu^2 + \varepsilon}` and concrete counterexample to the intermediate
     unnumbered slip `\nu(1 + \varepsilon/(2\nu) - \varepsilon^2/(8\nu^2))` at `\nu = 2`,
     `\varepsilon = 1`.

2. **Section 3.3.2 (Cosine similarity of covariance loss gradients and Table 1 regimes)**:
   - `frobeniusNormSq`, `idealCovLoss`, `energyCovLoss`, `idealCovLossEig`, `energyCovLossEig`:
     matrix and eigenvalue-spectrum covariance discrepancy functionals, bridged via the spectral
     theorem for real symmetric matrices.
   - `gradIdealCovLossEig`, `gradEnergyCovLossEig`, `hasGradientAt_idealCovLossEig`,
     `hasGradientAt_energyCovLossEig`: exact Fréchet/Hilbert gradients on
     `EuclideanSpace ℝ (Fin d)`.
   - `diagImportanceRatio`, `diagImportanceRatioEig`, `gradCosineSimilarity`,
     `cosine_similarity_of_grads`: exact formula
     `\mathcal{S} = (2 + \gamma^2) / \sqrt{4 + \gamma^2(4 + d)}` where
     `\gamma^2 = (\sum_n \Lambda_n)^2 / \sum_n \Lambda_n^2 \in [0, d]`.
   - `tendsto_cosineSimilarity_local_biased`, `tendsto_cosineSimilarity_local_unbiased`,
     `tendsto_cosineSimilarity_global_biased`, `tendsto_cosineSimilarity_global_unbiased`: the four
     asymptotic regimes as `d \to \infty`, together with symmetric-matrix counterparts and concrete
     `Fin 2` / `Fin 4` and matrix-family witnesses.

## Main declarations

- `Papers.«arxiv-2505.20647».marginalEnergyLead`
- `Papers.«arxiv-2505.20647».mDependent_marginal_expectation_identities`
- `Papers.«arxiv-2505.20647».mDependent_asymptotic_result_bound`
- `Papers.«arxiv-2505.20647».mDependent_asymptotic_result_isBigO`
- `Papers.«arxiv-2505.20647».sqrt_sq_add_taylor_bound`
- `Papers.«arxiv-2505.20647».not_sqrt_sq_add_naive_taylor`
- `Papers.«arxiv-2505.20647».frobeniusNormSq`
- `Papers.«arxiv-2505.20647».idealCovLoss`
- `Papers.«arxiv-2505.20647».energyCovLoss`
- `Papers.«arxiv-2505.20647».idealCovLossEig`
- `Papers.«arxiv-2505.20647».energyCovLossEig`
- `Papers.«arxiv-2505.20647».gradIdealCovLossEig`
- `Papers.«arxiv-2505.20647».gradEnergyCovLossEig`
- `Papers.«arxiv-2505.20647».diagImportanceRatio`
- `Papers.«arxiv-2505.20647».diagImportanceRatioEig`
- `Papers.«arxiv-2505.20647».gradCosineSimilarity`
- `Papers.«arxiv-2505.20647».cosine_similarity_of_grads`
- `Papers.«arxiv-2505.20647».tendsto_cosineSimilarity_local_biased`
- `Papers.«arxiv-2505.20647».tendsto_cosineSimilarity_local_unbiased`
- `Papers.«arxiv-2505.20647».tendsto_cosineSimilarity_global_biased`
- `Papers.«arxiv-2505.20647».tendsto_cosineSimilarity_global_unbiased`

## Source correspondence

- Section 2 (`align:M-dependent-asymptotic-result`): `marginalEnergyLead`,
  `mDependent_marginal_expectation_identities`, `mDependent_asymptotic_result_bound`,
  `mDependent_asymptotic_result_isBigO`.
- Section 2 unnumbered delta-method step: `sqrt_sq_add_taylor_bound`,
  `not_sqrt_sq_add_naive_taylor`, `sqrt_sq_add_naive_taylor_linear_gap`.
- Section 3.3.2 (`align:cosine-similarity-of-grads`): `idealCovLoss`, `energyCovLoss`,
  `idealCovLossEig`, `energyCovLossEig`, `gradIdealCovLossEig`, `gradEnergyCovLossEig`,
  `diagImportanceRatio`, `diagImportanceRatioEig`, `gradCosineSimilarity`,
  `cosine_similarity_of_grads`.
- Section 3.3.2 Table 1 (`tab:cosine-distance-cases`): `tendsto_cosineSimilarity_local_biased`,
  `tendsto_cosineSimilarity_local_unbiased`, `tendsto_cosineSimilarity_local_unbiased_large_M`,
  `tendsto_cosineSimilarity_global_biased`, `tendsto_cosineSimilarity_global_unbiased`.

## Formalization notes

- **Section 2 unnumbered delta-method display**: In `arXiv:2505.20647v1`,
  `\sqrt{\nu^2 + \varepsilon}` is expanded as
  `\nu[1 + \varepsilon/(2\nu) - \varepsilon^2/(8\nu^2) + O(\varepsilon^3/\nu^3)]` instead of
  `\nu[1 + \varepsilon/(2\nu^2) - \varepsilon^2/(8\nu^4) + O(\varepsilon^3/\nu^6)]`, which leaves
  a linear `O(\varepsilon)` discrepancy (witnessed by `not_sqrt_sq_add_naive_taylor` and
  `sqrt_sq_add_naive_taylor_linear_gap`). The subsequent marginal expansion in Section 2 is
  unaffected (`mDependent_asymptotic_result_bound`, `mDependent_asymptotic_result_isBigO`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Asymptotics

open scoped Topology InnerProductSpace

namespace Papers.arxiv_2505_20647

/-! ### Section 2: Leading Marginal Approximation and Perturbative Taylor Expansion -/

/-- Leading marginal energy distance proxy
`√(μ₁² + 2λ²) - (1 / √2) √(λ² + δ² / 2) - (1 / √2) √(λ² - δ² / 2)`
for marginal mean difference `μ₁`, baseline scale `λ`, and variance perturbation `δ`. -/
noncomputable def marginalEnergyLead (μ₁ lam δ : ℝ) : ℝ :=
  Real.sqrt (μ₁ ^ 2 + 2 * lam ^ 2) -
    (1 / Real.sqrt 2) * Real.sqrt (lam ^ 2 + δ ^ 2 / 2) -
    (1 / Real.sqrt 2) * Real.sqrt (lam ^ 2 - δ ^ 2 / 2)

theorem marginalEnergyLead_def (μ₁ lam δ : ℝ) :
    marginalEnergyLead μ₁ lam δ =
      Real.sqrt (μ₁ ^ 2 + 2 * lam ^ 2) -
        (1 / Real.sqrt 2) * Real.sqrt (lam ^ 2 + δ ^ 2 / 2) -
        (1 / Real.sqrt 2) * Real.sqrt (lam ^ 2 - δ ^ 2 / 2) :=
  rfl

@[simp]
theorem marginalEnergyLead_neg_mean (μ₁ lam δ : ℝ) :
    marginalEnergyLead (-μ₁) lam δ = marginalEnergyLead μ₁ lam δ := by
  simp [marginalEnergyLead]

@[simp]
theorem marginalEnergyLead_neg_delta (μ₁ lam δ : ℝ) :
    marginalEnergyLead μ₁ lam (-δ) = marginalEnergyLead μ₁ lam δ := by
  simp [marginalEnergyLead]

theorem marginalEnergyLead_zero_params {lam : ℝ} (hlam : 0 ≤ lam) :
    marginalEnergyLead 0 lam 0 = 0 := by
  rw [marginalEnergyLead_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, zero_div,
    add_zero, sub_zero]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hlam]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs2]
  ring_nf
  norm_num

private lemma integral_sub_sq_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ} (hUV : IndepFun U V P) (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    ∫ ω, (U ω - V ω) ^ 2 ∂P = Var[U; P] + Var[V; P] + (∫ ω, U ω - V ω ∂P) ^ 2 := by
  have hSub : MemLp (U - V) 2 P := hU.sub hV
  have hEqSub : Var[U - V; P] = (∫ ω, (U ω - V ω) ^ 2 ∂P) - (∫ ω, U ω - V ω ∂P) ^ 2 :=
    variance_eq_sub hSub
  have hVarSub : Var[U - V; P] = Var[U; P] - 2 * cov[U, V; P] + Var[V; P] :=
    variance_sub hU hV
  have hCov : cov[U, V; P] = 0 := hUV.covariance_eq_zero hU hV
  linarith

private lemma integral_sub_sq_of_indepFun_identDistrib
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U U' : Ω → ℝ} (hUU' : IndepFun U U' P) (hId : IdentDistrib U U' P P)
    (hU : MemLp U 2 P) :
    ∫ ω, (U ω - U' ω) ^ 2 ∂P = 2 * Var[U; P] := by
  have hU' : MemLp U' 2 P := hId.memLp_snd hU
  have hVar : Var[U'; P] = Var[U; P] := hId.variance_eq.symm
  have hInt : ∫ ω, U ω - U' ω ∂P = 0 := by
    rw [integral_sub (hU.integrable one_le_two) (hU'.integrable one_le_two),
      hId.integral_eq, sub_self]
  rw [integral_sub_sq_of_indepFun hUU' hU hU', hVar, hInt]
  ring

private lemma half_sqrt_two_mul (a : ℝ) :
    (1 / 2 : ℝ) * Real.sqrt (2 * a) = (1 / Real.sqrt 2) * Real.sqrt a := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
  congr 1
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hs2]
  rw [Real.sq_sqrt (by norm_num)]

/-- Marginal second-moment and energy-proxy identities for independent square-integrable
variables `X₁, Y₁` and independent identically distributed copies `X₁', Y₁'`. -/
theorem mDependent_marginal_expectation_identities
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ Y₁ X₁' Y₁' : Ω → ℝ}
    (hXY : IndepFun X₁ Y₁ P) (hXX' : IndepFun X₁ X₁' P) (hYY' : IndepFun Y₁ Y₁' P)
    (hIdX : IdentDistrib X₁ X₁' P P) (hIdY : IdentDistrib Y₁ Y₁' P P)
    (hX : MemLp X₁ 2 P) (hY : MemLp Y₁ 2 P)
    {μ₁ lam δ : ℝ}
    (hMean : ∫ ω, X₁ ω - Y₁ ω ∂P = μ₁)
    (hVarY : Var[Y₁; P] = lam ^ 2 - δ ^ 2 / 2)
    (hVarX : Var[X₁; P] = lam ^ 2 + δ ^ 2 / 2) :
    (∫ ω, (X₁ ω - Y₁ ω) ^ 2 ∂P = μ₁ ^ 2 + 2 * lam ^ 2) ∧
    (∫ ω, (X₁ ω - X₁' ω) ^ 2 ∂P = 2 * (lam ^ 2 + δ ^ 2 / 2)) ∧
    (∫ ω, (Y₁ ω - Y₁' ω) ^ 2 ∂P = 2 * (lam ^ 2 - δ ^ 2 / 2)) ∧
    (Real.sqrt (∫ ω, (X₁ ω - Y₁ ω) ^ 2 ∂P) -
      (1 / 2) * Real.sqrt (∫ ω, (X₁ ω - X₁' ω) ^ 2 ∂P) -
      (1 / 2) * Real.sqrt (∫ ω, (Y₁ ω - Y₁' ω) ^ 2 ∂P) =
      marginalEnergyLead μ₁ lam δ) := by
  have h1 : ∫ ω, (X₁ ω - Y₁ ω) ^ 2 ∂P = μ₁ ^ 2 + 2 * lam ^ 2 := by
    rw [integral_sub_sq_of_indepFun hXY hX hY, hVarX, hVarY, hMean]
    ring
  have h2 : ∫ ω, (X₁ ω - X₁' ω) ^ 2 ∂P = 2 * (lam ^ 2 + δ ^ 2 / 2) := by
    rw [integral_sub_sq_of_indepFun_identDistrib hXX' hIdX hX, hVarX]
  have h3 : ∫ ω, (Y₁ ω - Y₁' ω) ^ 2 ∂P = 2 * (lam ^ 2 - δ ^ 2 / 2) := by
    rw [integral_sub_sq_of_indepFun_identDistrib hYY' hIdY hY, hVarY]
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1, h2, h3, half_sqrt_two_mul, half_sqrt_two_mul, marginalEnergyLead_def]

private lemma abs_sqrt_one_add_sub_taylor_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.sqrt (1 + u) - (1 + u / 2 - u ^ 2 / 8)| ≤ |u| ^ 3 / 4 := by
  obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hu
  have h1u : 0 ≤ 1 + u := by linarith
  set s := Real.sqrt (1 + u)
  set p := 1 + u / 2 - u ^ 2 / 8
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 + u := Real.sq_sqrt h1u
  have hu_sq : u ^ 2 ≤ 1 / 4 := by nlinarith
  have hp_ge : 23 / 32 ≤ p := by dsimp [p]; linarith
  have hsp_ge : 23 / 32 ≤ s + p := by linarith
  have hsp_abs : |s + p| = s + p := abs_of_nonneg (by linarith)
  have hdiff_sq : s ^ 2 - p ^ 2 = u ^ 3 * (8 - u) / 64 := by
    rw [hs_sq]
    dsimp [p]
    ring
  have hprod : |s - p| * |s + p| = |u| ^ 3 * |8 - u| / 64 := by
    rw [← abs_mul, mul_comm (s - p), ← sq_sub_sq, hdiff_sq, abs_div, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 64)]
  have h8u : |8 - u| ≤ 17 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbound : |s - p| * (23 / 32) ≤ |u| ^ 3 * (17 / 2) / 64 := by
    calc
      |s - p| * (23 / 32) ≤ |s - p| * |s + p| := by
        rw [hsp_abs]
        exact mul_le_mul_of_nonneg_left hsp_ge (abs_nonneg _)
      _ = |u| ^ 3 * |8 - u| / 64 := hprod
      _ ≤ |u| ^ 3 * (17 / 2) / 64 := by
        gcongr
  have hu3_nonneg : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
  linarith

private lemma two_rpow_three_halves :
    (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
  have hsplit : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
  rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Fifth-order Taylor remainder bound for the leading marginal energy distance proxy
`marginalEnergyLead μ₁ lam δ` in the perturbative regime `μ₁ ^ 2 + δ ^ 2 ≤ lam ^ 2` (`lam > 0`). -/
theorem mDependent_asymptotic_result_bound {μ₁ lam δ : ℝ} (hlam : 0 < lam)
    (hSmall : μ₁ ^ 2 + δ ^ 2 ≤ lam ^ 2) :
    |marginalEnergyLead μ₁ lam δ -
      (1 / (2 : ℝ) ^ ((3 : ℝ) / 2)) *
        (μ₁ ^ 2 / lam - μ₁ ^ 4 / (8 * lam ^ 3) + δ ^ 4 / (8 * lam ^ 3))| ≤
      4 * (μ₁ ^ 6 + δ ^ 6) / lam ^ 5 := by
  set u₁ := μ₁ ^ 2 / (2 * lam ^ 2)
  set u₂ := δ ^ 2 / (2 * lam ^ 2)
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hu₁_nonneg : 0 ≤ u₁ := by positivity
  have hu₂_nonneg : 0 ≤ u₂ := by positivity
  have hmu_le : μ₁ ^ 2 ≤ lam ^ 2 := by linarith [sq_nonneg δ]
  have hdel_le : δ ^ 2 ≤ lam ^ 2 := by linarith [sq_nonneg μ₁]
  have hu₁_le : |u₁| ≤ 1 / 2 := by
    rw [abs_of_nonneg hu₁_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hu₂_le : |u₂| ≤ 1 / 2 := by
    rw [abs_of_nonneg hu₂_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hneg_u₂_le : |-u₂| ≤ 1 / 2 := by simpa [abs_neg] using hu₂_le
  have hs1 : Real.sqrt (μ₁ ^ 2 + 2 * lam ^ 2) = Real.sqrt 2 * lam * Real.sqrt (1 + u₁) := by
    have hcoeff : 0 ≤ Real.sqrt 2 * lam := by positivity
    have hrad : μ₁ ^ 2 + 2 * lam ^ 2 = (Real.sqrt 2 * lam) ^ 2 * (1 + u₁) := by
      dsimp [u₁]
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      field_simp [hlam.ne']
      ring
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcoeff]
  have hs2 : Real.sqrt (lam ^ 2 + δ ^ 2 / 2) = lam * Real.sqrt (1 + u₂) := by
    have hrad : lam ^ 2 + δ ^ 2 / 2 = lam ^ 2 * (1 + u₂) := by
      dsimp [u₂]
      field_simp [hlam.ne']
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]
  have hs3 : Real.sqrt (lam ^ 2 - δ ^ 2 / 2) = lam * Real.sqrt (1 + -u₂) := by
    have hrad : lam ^ 2 - δ ^ 2 / 2 = lam ^ 2 * (1 + -u₂) := by
      dsimp [u₂]
      field_simp [hlam.ne']
      ring
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]
  set s₁ : ℝ := Real.sqrt (1 + u₁)
  set s₂ : ℝ := Real.sqrt (1 + u₂)
  set s₃ : ℝ := Real.sqrt (1 + -u₂)
  set T : ℝ → ℝ := fun u ↦ 1 + u / 2 - u ^ 2 / 8
  set R : ℝ → ℝ := fun u ↦ Real.sqrt (1 + u) - T u
  have hR1 : |R u₁| ≤ u₁ ^ 3 / 4 := by
    simpa [R, T, abs_of_nonneg hu₁_nonneg] using abs_sqrt_one_add_sub_taylor_le hu₁_le
  have hR2 : |R u₂| ≤ u₂ ^ 3 / 4 := by
    simpa [R, T, abs_of_nonneg hu₂_nonneg] using abs_sqrt_one_add_sub_taylor_le hu₂_le
  have hR3 : |R (-u₂)| ≤ u₂ ^ 3 / 4 := by
    simpa [R, T, abs_neg, abs_of_nonneg hu₂_nonneg] using
      abs_sqrt_one_add_sub_taylor_le hneg_u₂_le
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdecomp :
      marginalEnergyLead μ₁ lam δ -
        (1 / (2 : ℝ) ^ ((3 : ℝ) / 2)) *
          (μ₁ ^ 2 / lam - μ₁ ^ 4 / (8 * lam ^ 3) + δ ^ 4 / (8 * lam ^ 3)) =
        Real.sqrt 2 * lam * R u₁ - (lam / Real.sqrt 2) * R u₂ -
          (lam / Real.sqrt 2) * R (-u₂) := by
    rw [marginalEnergyLead_def, hs1, hs2, hs3, two_rpow_three_halves]
    change Real.sqrt 2 * lam * s₁ - (1 / Real.sqrt 2) * (lam * s₂) -
        (1 / Real.sqrt 2) * (lam * s₃) -
        (1 / (2 * Real.sqrt 2)) *
          (μ₁ ^ 2 / lam - μ₁ ^ 4 / (8 * lam ^ 3) + δ ^ 4 / (8 * lam ^ 3)) =
      Real.sqrt 2 * lam * (s₁ - (1 + u₁ / 2 - u₁ ^ 2 / 8)) -
        (lam / Real.sqrt 2) * (s₂ - (1 + u₂ / 2 - u₂ ^ 2 / 8)) -
        (lam / Real.sqrt 2) * (s₃ - (1 + (-u₂) / 2 - (-u₂) ^ 2 / 8))
    dsimp [u₁, u₂]
    field_simp [hlam.ne', hs2_ne]
    rw [hs2_sq]
    ring
  have hc1 : 0 ≤ Real.sqrt 2 * lam := by positivity
  have hc2 : 0 ≤ lam / Real.sqrt 2 := by positivity
  have hs2_le_two : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsum_eq :
      Real.sqrt 2 * lam * (u₁ ^ 3 / 4) + (lam / Real.sqrt 2) * (u₂ ^ 3 / 4) +
        (lam / Real.sqrt 2) * (u₂ ^ 3 / 4) =
        (Real.sqrt 2 / 32) * (μ₁ ^ 6 + δ ^ 6) / lam ^ 5 := by
    dsimp [u₁, u₂]
    field_simp [hlam.ne', hs2_ne]
    rw [hs2_sq]
    ring
  rw [hdecomp]
  calc
    |Real.sqrt 2 * lam * R u₁ - (lam / Real.sqrt 2) * R u₂ -
        (lam / Real.sqrt 2) * R (-u₂)|
      ≤ |Real.sqrt 2 * lam * R u₁ - (lam / Real.sqrt 2) * R u₂| +
          |(lam / Real.sqrt 2) * R (-u₂)| := abs_sub _ _
    _ ≤ (|Real.sqrt 2 * lam * R u₁| + |(lam / Real.sqrt 2) * R u₂|) +
          |(lam / Real.sqrt 2) * R (-u₂)| := add_le_add (abs_sub _ _) le_rfl
    _ = Real.sqrt 2 * lam * |R u₁| + (lam / Real.sqrt 2) * |R u₂| +
          (lam / Real.sqrt 2) * |R (-u₂)| := by
        simp only [abs_mul, abs_of_nonneg hc1, abs_of_nonneg hc2]
    _ ≤ Real.sqrt 2 * lam * (u₁ ^ 3 / 4) + (lam / Real.sqrt 2) * (u₂ ^ 3 / 4) +
          (lam / Real.sqrt 2) * (u₂ ^ 3 / 4) := by gcongr
    _ = (Real.sqrt 2 / 32) * (μ₁ ^ 6 + δ ^ 6) / lam ^ 5 := hsum_eq
    _ ≤ 4 * (μ₁ ^ 6 + δ ^ 6) / lam ^ 5 := by
        gcongr
        linarith

/-- Asymptotic `O(λ⁻⁵)` form of the Section 2 marginal energy distance expansion as `λ → ∞`
for fixed marginal mean difference `μ₁` and variance perturbation `δ`. -/
theorem mDependent_asymptotic_result_isBigO (μ₁ δ : ℝ) :
    (fun lam : ℝ ↦ marginalEnergyLead μ₁ lam δ -
      (1 / (2 : ℝ) ^ ((3 : ℝ) / 2)) *
        (μ₁ ^ 2 / lam - μ₁ ^ 4 / (8 * lam ^ 3) + δ ^ 4 / (8 * lam ^ 3))) =O[atTop]
      fun lam : ℝ ↦ (1 : ℝ) / lam ^ 5 := by
  refine IsBigO.of_bound (4 * (μ₁ ^ 6 + δ ^ 6)) ?_
  filter_upwards [eventually_ge_atTop (max 1 (Real.sqrt (μ₁ ^ 2 + δ ^ 2)))] with lam hlam
  have hlam1 : 1 ≤ lam := (le_max_left _ _).trans hlam
  have hlamPos : 0 < lam := lt_of_lt_of_le one_pos hlam1
  have hsqrt : Real.sqrt (μ₁ ^ 2 + δ ^ 2) ≤ lam := (le_max_right _ _).trans hlam
  have hSmall : μ₁ ^ 2 + δ ^ 2 ≤ lam ^ 2 := by
    calc
      μ₁ ^ 2 + δ ^ 2 = Real.sqrt (μ₁ ^ 2 + δ ^ 2) ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm
      _ ≤ lam ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  have hbound := mDependent_asymptotic_result_bound hlamPos hSmall
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  simpa only [mul_one_div] using hbound

/-- Repaired delta-method Taylor bound for `Real.sqrt (ν ^ 2 + ε)` when `ν > 0` and
`|ε| ≤ ν ^ 2 / 2`. -/
theorem sqrt_sq_add_taylor_bound {ν ε : ℝ} (hν : 0 < ν) (hε : |ε| ≤ ν ^ 2 / 2) :
    |Real.sqrt (ν ^ 2 + ε) - ν * (1 + ε / (2 * ν ^ 2) - ε ^ 2 / (8 * ν ^ 4))| ≤
      |ε| ^ 3 / (4 * ν ^ 5) := by
  have hν2 : 0 < ν ^ 2 := sq_pos_of_pos hν
  have hu : |ε / ν ^ 2| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hν2, div_le_iff₀ hν2]
    linarith
  have hsqrt : Real.sqrt (ν ^ 2 + ε) = ν * Real.sqrt (1 + ε / ν ^ 2) := by
    have hrad : ν ^ 2 + ε = ν ^ 2 * (1 + ε / ν ^ 2) := by
      field_simp [hν.ne']
    rw [hrad, Real.sqrt_mul (sq_nonneg ν), Real.sqrt_sq hν.le]
  have hpoly :
      ν * (1 + ε / (2 * ν ^ 2) - ε ^ 2 / (8 * ν ^ 4)) =
        ν * (1 + (ε / ν ^ 2) / 2 - (ε / ν ^ 2) ^ 2 / 8) := by
    field_simp [hν.ne']
  rw [hsqrt, hpoly, ← mul_sub, abs_mul, abs_of_pos hν]
  have hrem := abs_sqrt_one_add_sub_taylor_le hu
  calc
    ν * |Real.sqrt (1 + ε / ν ^ 2) - (1 + ε / ν ^ 2 / 2 - (ε / ν ^ 2) ^ 2 / 8)|
      ≤ ν * (|ε / ν ^ 2| ^ 3 / 4) := mul_le_mul_of_nonneg_left hrem hν.le
    _ = |ε| ^ 3 / (4 * ν ^ 5) := by
      rw [abs_div, abs_of_pos hν2]
      field_simp [hν.ne']

/-- Concrete witness refuting the unnumbered intermediate delta-method slip
`Real.sqrt (ν ^ 2 + ε) = ν * (1 + ε / (2 * ν) - ε ^ 2 / (8 * ν ^ 2))` at `ν = 2, ε = 1`. -/
theorem not_sqrt_sq_add_naive_taylor :
    let ν : ℝ := 2
    let ε : ℝ := 1
    Real.sqrt (ν ^ 2 + ε) ≠ ν * (1 + ε / (2 * ν) - ε ^ 2 / (8 * ν ^ 2)) := by
  intro ν ε h
  have hsq : Real.sqrt ((2 : ℝ) ^ 2 + 1) ^ 2 =
      (2 * (1 + 1 / (2 * 2) - 1 ^ 2 / (8 * 2 ^ 2))) ^ 2 := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Quantitative linear-order discrepancy for the unnumbered Section 2 delta-method slip at
`ν = 2` and `0 ≤ ε ≤ 1`. -/
theorem sqrt_sq_add_naive_taylor_linear_gap {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    let ν : ℝ := 2
    (3 / 16 : ℝ) * ε ≤
      ν * (1 + ε / (2 * ν) - ε ^ 2 / (8 * ν ^ 2)) - Real.sqrt (ν ^ 2 + ε) := by
  have hsqrt_le : Real.sqrt ((2 : ℝ) ^ 2 + ε) ≤ 2 + ε / 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg ε]
  have hε_sq : ε ^ 2 ≤ ε := by nlinarith
  linarith

/-! ### Section 3.3.2: Cosine Similarity of Covariance Loss Gradients -/

/-- Squared Frobenius norm `∑ i, ∑ j, Δ i j ^ 2` of a real `d × d` matrix `Δ`. -/
def frobeniusNormSq {d : ℕ} (Δ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i, ∑ j, Δ i j ^ 2

theorem frobeniusNormSq_def {d : ℕ} (Δ : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNormSq Δ = ∑ i, ∑ j, Δ i j ^ 2 :=
  rfl

theorem frobeniusNormSq_nonneg {d : ℕ} (Δ : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobeniusNormSq Δ := by
  rw [frobeniusNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Ideal `L²` covariance discrepancy loss `‖Δ‖_F²` for covariance difference `Δ`. -/
def idealCovLoss {d : ℕ} (Δ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  frobeniusNormSq Δ

theorem idealCovLoss_def {d : ℕ} (Δ : Matrix (Fin d) (Fin d) ℝ) :
    idealCovLoss Δ = frobeniusNormSq Δ :=
  rfl

/-- Leading covariance contribution `2 ‖Δ‖_F² + (tr Δ)²` in the energy distance expansion. -/
def energyCovLoss {d : ℕ} (Δ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  2 * frobeniusNormSq Δ + (Matrix.trace Δ) ^ 2

theorem energyCovLoss_def {d : ℕ} (Δ : Matrix (Fin d) (Fin d) ℝ) :
    energyCovLoss Δ = 2 * frobeniusNormSq Δ + (Matrix.trace Δ) ^ 2 :=
  rfl

/-- Eigenvalue-spectrum ideal covariance loss `∑ n, Λ n ^ 2` on `EuclideanSpace ℝ (Fin d)`. -/
def idealCovLossEig {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ n, Λ n ^ 2

theorem idealCovLossEig_def {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    idealCovLossEig Λ = ∑ n, Λ n ^ 2 :=
  rfl

theorem idealCovLossEig_eq_norm_sq {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    idealCovLossEig Λ = ‖Λ‖ ^ 2 := by
  rw [idealCovLossEig_def, EuclideanSpace.real_norm_sq_eq]

/-- Eigenvalue-spectrum energy covariance loss `2 ∑ n, Λ n ^ 2 + (∑ n, Λ n) ^ 2`. -/
def energyCovLossEig {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * (∑ n, Λ n ^ 2) + (∑ n, Λ n) ^ 2

theorem energyCovLossEig_def {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    energyCovLossEig Λ = 2 * (∑ n, Λ n ^ 2) + (∑ n, Λ n) ^ 2 :=
  rfl

theorem frobeniusNormSq_eq_trace_mul_self {d : ℕ} {Δ : Matrix (Fin d) (Fin d) ℝ}
    (hΔ : Δ.IsHermitian) :
    frobeniusNormSq Δ = Matrix.trace (Δ * Δ) := by
  rw [frobeniusNormSq_def, Matrix.trace]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : Δ j i = Δ i j := by
    simpa using (hΔ.apply j i).symm
  rw [hij, sq]

theorem frobeniusNormSq_eq_sum_sq_eigenvalues {d : ℕ} {Δ : Matrix (Fin d) (Fin d) ℝ}
    (hΔ : Δ.IsHermitian) :
    frobeniusNormSq Δ = ∑ n, hΔ.eigenvalues n ^ 2 := by
  rw [frobeniusNormSq_eq_trace_mul_self hΔ]
  let U : Matrix (Fin d) (Fin d) ℝ := hΔ.eigenvectorUnitary
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal hΔ.eigenvalues
  have hspec : Δ = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hΔ.spectral_theorem
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hΔ.eigenvectorUnitary
  have hmul : Δ * Δ = U * (D * D) * star U := by
    calc
      Δ * Δ = (U * D * star U) * (U * D * star U) := by rw [hspec]
      _ = U * (D * (star U * U) * D) * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hU, Matrix.mul_one]
  rw [hmul, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  simp [D, Matrix.diagonal_mul_diagonal, sq]

theorem idealCovLoss_eq_eig {d : ℕ} {Δ : Matrix (Fin d) (Fin d) ℝ} (hΔ : Δ.IsHermitian) :
    idealCovLoss Δ = idealCovLossEig (WithLp.toLp 2 hΔ.eigenvalues) := by
  rw [idealCovLoss_def, idealCovLossEig_def, frobeniusNormSq_eq_sum_sq_eigenvalues hΔ]

theorem energyCovLoss_eq_eig {d : ℕ} {Δ : Matrix (Fin d) (Fin d) ℝ} (hΔ : Δ.IsHermitian) :
    energyCovLoss Δ = energyCovLossEig (WithLp.toLp 2 hΔ.eigenvalues) := by
  rw [energyCovLoss_def, energyCovLossEig_def, frobeniusNormSq_eq_sum_sq_eigenvalues hΔ,
    hΔ.trace_eq_sum_eigenvalues]
  rfl

/-- Gradient `∇_Λ (∑ n, Λ n ^ 2) = 2 Λ` of the ideal covariance loss. -/
def gradIdealCovLossEig {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun n ↦ 2 * Λ n)

@[simp, grind =]
theorem gradIdealCovLossEig_apply {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) (n : Fin d) :
    gradIdealCovLossEig Λ n = 2 * Λ n :=
  rfl

/-- Gradient `∇_Λ (2 ∑ n, Λ n ^ 2 + (∑ n, Λ n) ^ 2)` with components
`4 Λ_n + 2 ∑ m, Λ_m`. -/
def gradEnergyCovLossEig {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun n ↦ 4 * Λ n + 2 * ∑ m, Λ m)

@[simp, grind =]
theorem gradEnergyCovLossEig_apply {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) (n : Fin d) :
    gradEnergyCovLossEig Λ n = 4 * Λ n + 2 * ∑ m, Λ m :=
  rfl

/-- `idealCovLossEig` has exact Hilbert-space gradient `gradIdealCovLossEig Λ` everywhere. -/
theorem hasGradientAt_idealCovLossEig {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt idealCovLossEig (gradIdealCovLossEig Λ) Λ := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hdiff : ∀ h : EuclideanSpace ℝ (Fin d),
      idealCovLossEig (Λ + h) - idealCovLossEig Λ - ⟪gradIdealCovLossEig Λ, h⟫_ℝ = ‖h‖ ^ 2 := by
    intro h
    rw [idealCovLossEig_def, idealCovLossEig_def, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.add_apply, RCLike.inner_apply, conj_trivial, gradIdealCovLossEig_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  simp_rw [hdiff]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds 0 hc] with h hh
  rw [mem_ball_zero_iff] at hh
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

@[simp]
theorem gradient_idealCovLossEig {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    gradient idealCovLossEig Λ = gradIdealCovLossEig Λ :=
  (hasGradientAt_idealCovLossEig Λ).gradient

theorem hasFDerivAt_idealCovLossEig {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt idealCovLossEig
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradIdealCovLossEig Λ)) Λ :=
  (hasGradientAt_idealCovLossEig Λ).hasFDerivAt

/-- `energyCovLossEig` has exact Hilbert-space gradient `gradEnergyCovLossEig Λ` everywhere. -/
theorem hasGradientAt_energyCovLossEig {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt energyCovLossEig (gradEnergyCovLossEig Λ) Λ := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hdiff : ∀ h : EuclideanSpace ℝ (Fin d),
      energyCovLossEig (Λ + h) - energyCovLossEig Λ - ⟪gradEnergyCovLossEig Λ, h⟫_ℝ =
        2 * (∑ n, h n ^ 2) + (∑ n, h n) ^ 2 := by
    intro h
    rw [energyCovLossEig_def, energyCovLossEig_def, PiLp.inner_apply]
    simp only [PiLp.add_apply, RCLike.inner_apply, conj_trivial, gradEnergyCovLossEig_apply]
    have hsum1 : ∑ n : Fin d, (Λ n + h n) ^ 2 =
        ∑ n, Λ n ^ 2 + 2 * (∑ n, Λ n * h n) + ∑ n, h n ^ 2 := by
      have hterm1 : ∀ n : Fin d, (Λ n + h n) ^ 2 = Λ n ^ 2 + 2 * (Λ n * h n) + h n ^ 2 :=
        fun n ↦ by ring
      simp_rw [hterm1, Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
    have hsum2 : ∑ n : Fin d, (Λ n + h n) = (∑ n, Λ n) + ∑ n, h n :=
      Finset.sum_add_distrib
    have hinner : ∑ n : Fin d, h n * (4 * Λ n + 2 * ∑ m, Λ m) =
        4 * (∑ n, Λ n * h n) + 2 * (∑ m, Λ m) * (∑ n, h n) := by
      have hterm : ∀ n : Fin d,
          h n * (4 * Λ n + 2 * ∑ m, Λ m) = 4 * (Λ n * h n) + (2 * ∑ m, Λ m) * h n := by
        intro n
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum1, hsum2, hinner]
    ring
  simp_rw [hdiff]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hpos : (0 : ℝ) < 2 + (d : ℝ) := by positivity
  filter_upwards [Metric.ball_mem_nhds 0 (div_pos hc hpos)] with h hh
  rw [mem_ball_zero_iff] at hh
  have hnonneg : 0 ≤ 2 * (∑ n, h n ^ 2) + (∑ n, h n) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hcs : (∑ n : Fin d, h n) ^ 2 ≤ (d : ℝ) * (∑ n, h n ^ 2) := by
    have hraw := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ)) h
    simpa using hraw
  have hnorm_sq : ∑ n : Fin d, h n ^ 2 = ‖h‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq h).symm
  have hle : 2 * (∑ n, h n ^ 2) + (∑ n, h n) ^ 2 ≤ (2 + (d : ℝ)) * ‖h‖ ^ 2 := by
    rw [← hnorm_sq]
    linarith
  have hmul_le : (2 + (d : ℝ)) * ‖h‖ ≤ c := (le_div_iff₀' hpos).mp hh.le
  calc
    2 * (∑ n, h n ^ 2) + (∑ n, h n) ^ 2 ≤ (2 + (d : ℝ)) * ‖h‖ ^ 2 := hle
    _ = ((2 + (d : ℝ)) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hmul_le (norm_nonneg h)

@[simp]
theorem gradient_energyCovLossEig {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    gradient energyCovLossEig Λ = gradEnergyCovLossEig Λ :=
  (hasGradientAt_energyCovLossEig Λ).gradient

theorem hasFDerivAt_energyCovLossEig {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt energyCovLossEig
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradEnergyCovLossEig Λ)) Λ :=
  (hasGradientAt_energyCovLossEig Λ).hasFDerivAt

/-- Diagonal importance ratio `γ² = (tr Δ)² / ‖Δ‖_F²` for a matrix `Δ`. -/
noncomputable def diagImportanceRatio {d : ℕ} (Δ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (Matrix.trace Δ) ^ 2 / frobeniusNormSq Δ

theorem diagImportanceRatio_def {d : ℕ} (Δ : Matrix (Fin d) (Fin d) ℝ) :
    diagImportanceRatio Δ = (Matrix.trace Δ) ^ 2 / frobeniusNormSq Δ :=
  rfl

theorem diagImportanceRatio_nonneg {d : ℕ} (Δ : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ diagImportanceRatio Δ := by
  rw [diagImportanceRatio_def]
  exact div_nonneg (sq_nonneg _) (frobeniusNormSq_nonneg Δ)

/-- Eigenvalue-spectrum diagonal importance ratio `γ² = (∑ n, Λ n)² / (∑ n, Λ n²)`. -/
noncomputable def diagImportanceRatioEig {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ n, Λ n) ^ 2 / (∑ n, Λ n ^ 2)

theorem diagImportanceRatioEig_def {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    diagImportanceRatioEig Λ = (∑ n, Λ n) ^ 2 / (∑ n, Λ n ^ 2) :=
  rfl

theorem diagImportanceRatio_eq_eig {d : ℕ} {Δ : Matrix (Fin d) (Fin d) ℝ}
    (hΔ : Δ.IsHermitian) :
    diagImportanceRatio Δ = diagImportanceRatioEig (WithLp.toLp 2 hΔ.eigenvalues) := by
  rw [diagImportanceRatio_def, diagImportanceRatioEig_def,
    frobeniusNormSq_eq_sum_sq_eigenvalues hΔ, hΔ.trace_eq_sum_eigenvalues]
  rfl

theorem diagImportanceRatioEig_nonneg {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ diagImportanceRatioEig Λ := by
  rw [diagImportanceRatioEig_def]
  exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem diagImportanceRatioEig_le_dim {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    diagImportanceRatioEig Λ ≤ (d : ℝ) := by
  rw [diagImportanceRatioEig_def]
  have hN_nonneg : 0 ≤ ∑ n : Fin d, Λ n ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hN_nonneg with hN0 | hNpos
  · rw [← hN0, div_zero]
    exact Nat.cast_nonneg d
  · rw [div_le_iff₀ hNpos]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ)) Λ
    simpa using hcs

/-- Cosine similarity `⟨∇_Λ L, ∇_Λ I⟩ / (‖∇_Λ L‖ ‖∇_Λ I‖)` between the energy and ideal
covariance loss gradients. -/
noncomputable def gradCosineSimilarity {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪gradEnergyCovLossEig Λ, gradIdealCovLossEig Λ⟫_ℝ /
    (‖gradEnergyCovLossEig Λ‖ * ‖gradIdealCovLossEig Λ‖)

theorem gradCosineSimilarity_def {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    gradCosineSimilarity Λ =
      ⟪gradEnergyCovLossEig Λ, gradIdealCovLossEig Λ⟫_ℝ /
        (‖gradEnergyCovLossEig Λ‖ * ‖gradIdealCovLossEig Λ‖) :=
  rfl

/-- Exact formula for the gradient cosine similarity:
`gradCosineSimilarity Λ = (2 + γ²) / √(4 + γ² (4 + d))` for any `Λ ≠ 0`, where
`γ² = diagImportanceRatioEig Λ`. -/
theorem cosine_similarity_of_grads {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) (hΛ : Λ ≠ 0) :
    gradCosineSimilarity Λ =
      (2 + diagImportanceRatioEig Λ) /
        Real.sqrt (4 + diagImportanceRatioEig Λ * (4 + (d : ℝ))) := by
  set N : ℝ := ∑ n, Λ n ^ 2
  set T : ℝ := ∑ n, Λ n
  have hN_pos : 0 < N := by
    have hnorm : 0 < ‖Λ‖ := norm_pos_iff.mpr hΛ
    simpa [N, EuclideanSpace.real_norm_sq_eq] using sq_pos_of_pos hnorm
  have hN_ne : N ≠ 0 := hN_pos.ne'
  set γ2 : ℝ := T ^ 2 / N
  have hγ2_eq : diagImportanceRatioEig Λ = γ2 := rfl
  have hinner : ⟪gradEnergyCovLossEig Λ, gradIdealCovLossEig Λ⟫_ℝ = 4 * N * (2 + γ2) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, gradEnergyCovLossEig_apply,
      gradIdealCovLossEig_apply]
    have hsum : ∑ n : Fin d, (2 * Λ n) * (4 * Λ n + 2 * T) =
        8 * (∑ n, Λ n ^ 2) + 4 * T * (∑ n, Λ n) := by
      have hterm : ∀ n : Fin d,
          (2 * Λ n) * (4 * Λ n + 2 * T) = 8 * (Λ n ^ 2) + (4 * T) * Λ n := by
        intro n
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]
    change 8 * N + 4 * T * T = 4 * N * (2 + γ2)
    dsimp [γ2]
    field_simp [hN_ne]
    ring
  have hnormI_sq : ‖gradIdealCovLossEig Λ‖ ^ 2 = 4 * N := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [gradIdealCovLossEig_apply]
    have hterm : ∀ n : Fin d, (2 * Λ n) ^ 2 = 4 * (Λ n ^ 2) := fun n ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum]
    rfl
  have hnormL_sq : ‖gradEnergyCovLossEig Λ‖ ^ 2 = 4 * N * (4 + γ2 * (4 + (d : ℝ))) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [gradEnergyCovLossEig_apply]
    change ∑ n : Fin d, (4 * Λ n + 2 * T) ^ 2 = 4 * N * (4 + γ2 * (4 + (d : ℝ)))
    have hterm : ∀ n : Fin d,
        (4 * Λ n + 2 * T) ^ 2 = 16 * (Λ n ^ 2) + (16 * T) * Λ n + 4 * T ^ 2 := by
      intro n
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change 16 * N + 16 * T * T + (d : ℝ) * (4 * T ^ 2) =
      4 * N * (4 + γ2 * (4 + (d : ℝ)))
    dsimp [γ2]
    field_simp [hN_ne]
    ring
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnormI : ‖gradIdealCovLossEig Λ‖ = 2 * Real.sqrt N := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnormI_sq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
  have hnormL : ‖gradEnergyCovLossEig Λ‖ =
      2 * Real.sqrt N * Real.sqrt (4 + γ2 * (4 + (d : ℝ))) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnormL_sq, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4]
  have hprod : ‖gradEnergyCovLossEig Λ‖ * ‖gradIdealCovLossEig Λ‖ =
      4 * N * Real.sqrt (4 + γ2 * (4 + (d : ℝ))) := by
    rw [hnormL, hnormI]
    calc
      2 * Real.sqrt N * Real.sqrt (4 + γ2 * (4 + (d : ℝ))) * (2 * Real.sqrt N)
        = 4 * (Real.sqrt N * Real.sqrt N) * Real.sqrt (4 + γ2 * (4 + (d : ℝ))) := by ring
      _ = 4 * N * Real.sqrt (4 + γ2 * (4 + (d : ℝ))) := by rw [Real.mul_self_sqrt hN_pos.le]
  rw [gradCosineSimilarity_def, hinner, hprod, hγ2_eq]
  exact mul_div_mul_left _ _ (by positivity)

private lemma gradIdealCovLossEig_zero (d : ℕ) :
    gradIdealCovLossEig (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i
  simp

theorem gradCosineSimilarity_nonneg {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gradCosineSimilarity Λ := by
  by_cases hΛ : Λ = 0
  · subst hΛ
    simp [gradCosineSimilarity_def, gradIdealCovLossEig_zero]
  · rw [cosine_similarity_of_grads Λ hΛ]
    have hγ := diagImportanceRatioEig_nonneg Λ
    positivity

theorem gradCosineSimilarity_le_one {d : ℕ} (Λ : EuclideanSpace ℝ (Fin d)) :
    gradCosineSimilarity Λ ≤ 1 := by
  by_cases hΛ : Λ = 0
  · subst hΛ
    simp [gradCosineSimilarity_def, gradIdealCovLossEig_zero]
  · rw [cosine_similarity_of_grads Λ hΛ]
    set γ2 := diagImportanceRatioEig Λ
    have hγ_nonneg : 0 ≤ γ2 := diagImportanceRatioEig_nonneg Λ
    have hγ_le : γ2 ≤ (d : ℝ) := diagImportanceRatioEig_le_dim Λ
    have hden_pos : 0 < Real.sqrt (4 + γ2 * (4 + (d : ℝ))) := by positivity
    rw [div_le_one hden_pos]
    exact Real.le_sqrt_of_sq_le (by nlinarith)

private lemma eventually_ne_zero_and_ratio_isEquivalent
    {Λ : (d : ℕ) → EuclideanSpace ℝ (Fin d)} {fNorm fTrace : ℕ → ℝ}
    (hfNorm : ∀ᶠ d in atTop, 0 < fNorm d)
    (hNorm : (fun d ↦ ∑ n, Λ d n ^ 2) ~[atTop] fNorm)
    (hTrace : (fun d ↦ (∑ n, Λ d n) ^ 2) ~[atTop] fTrace) :
    (∀ᶠ d in atTop, Λ d ≠ 0) ∧
      ((fun d ↦ diagImportanceRatioEig (Λ d)) ~[atTop] fun d ↦ fTrace d / fNorm d) := by
  have hfNorm_ne : ∀ᶠ d in atTop, fNorm d ≠ 0 := hfNorm.mono fun _ h ↦ h.ne'
  have hLimOne : Tendsto (fun d ↦ (∑ n, Λ d n ^ 2) / fNorm d) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hfNorm_ne).mp hNorm
  have hHalf : ∀ᶠ d in atTop, (1 / 2 : ℝ) < (∑ n, Λ d n ^ 2) / fNorm d :=
    hLimOne.eventually (eventually_gt_nhds (by norm_num))
  have hNe : ∀ᶠ d in atTop, Λ d ≠ 0 := by
    filter_upwards [hfNorm, hHalf] with d hdPos hdHalf
    have hSumPos : 0 < ∑ n, Λ d n ^ 2 := by
      have hMul : (1 / 2 : ℝ) * fNorm d < ∑ n, Λ d n ^ 2 := (lt_div_iff₀ hdPos).mp hdHalf
      linarith
    intro hZero
    rw [hZero] at hSumPos
    simp at hSumPos
  have hRatio : (fun d ↦ diagImportanceRatioEig (Λ d)) ~[atTop] fun d ↦ fTrace d / fNorm d :=
    hTrace.div hNorm
  exact ⟨hNe, hRatio⟩

private lemma tendsto_const_div_natCast_zero (c : ℝ) :
    Tendsto (fun d : ℕ ↦ c / (d : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma tendsto_div_sqrt_congr
    {f num denSq : ℕ → ℝ} {LNum LDenSq L : ℝ}
    (hDenPos : 0 < LDenSq) (hTarget : LNum / Real.sqrt LDenSq = L)
    (hNum : Tendsto num atTop (𝓝 LNum)) (hDenSq : Tendsto denSq atTop (𝓝 LDenSq))
    (hEq : ∀ᶠ d in atTop, num d / Real.sqrt (denSq d) = f d) :
    Tendsto f atTop (𝓝 L) := by
  have hLim := hNum.div hDenSq.sqrt (by positivity)
  rw [hTarget] at hLim
  refine hLim.congr' (hEq.mono fun d hd ↦ ?_)
  simpa only [Pi.div_apply] using hd

private lemma gradCosineSimilarity_div_sqrt_scale
    {d : ℕ} (hd : 1 ≤ d) {Λ : EuclideanSpace ℝ (Fin d)} (hΛ : Λ ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    (2 + diagImportanceRatioEig Λ) /
        Real.sqrt (4 * s + ((d : ℝ) * s * diagImportanceRatioEig Λ) * (4 / (d : ℝ) + 1)) =
      gradCosineSimilarity Λ / Real.sqrt s := by
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [cosine_similarity_of_grads Λ hΛ]
  set γ2 := diagImportanceRatioEig Λ
  have hγ2 : 0 ≤ γ2 := diagImportanceRatioEig_nonneg Λ
  have hRad : 4 * s + ((d : ℝ) * s * γ2) * (4 / (d : ℝ) + 1) =
      s * (4 + γ2 * (4 + (d : ℝ))) := by
    field_simp [hdPos.ne']
  rw [hRad, Real.sqrt_mul hs.le]
  have hss : Real.sqrt s ≠ 0 := by positivity
  field_simp [hss]

private lemma tendsto_ratio_mul_const
    {γ2 g : ℕ → ℝ} {c : ℝ}
    (hg : ∀ᶠ d : ℕ in atTop, g d ≠ 0)
    (hRatio : γ2 ~[atTop] g)
    (hEq : ∀ᶠ d : ℕ in atTop, (d : ℝ) ≠ 0 → g d = c) :
    Tendsto γ2 atTop (𝓝 c) := by
  have hLimOne := (isEquivalent_iff_tendsto_one hg).mp hRatio
  have hScaled : Tendsto (fun d : ℕ ↦ (γ2 d / g d) * c) atTop (𝓝 (1 * c)) :=
    hLimOne.mul_const c
  rw [one_mul] at hScaled
  refine hScaled.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hg, hEq] with d hd hgd hdEq
  have hdNe : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hdEq hdNe, div_mul_cancel₀ _ (hdEq hdNe ▸ hgd)]

private lemma tendsto_div_nat_mul_add_one
    {c γ2 : ℕ → ℝ} {L : ℝ}
    (hLim : Tendsto (fun d : ℕ ↦ c d * γ2 d) atTop (𝓝 L)) :
    Tendsto (fun d : ℕ ↦ ((d : ℝ) * (c d / (d : ℝ)) * γ2 d) * (4 / (d : ℝ) + 1))
      atTop (𝓝 L) := by
  have hFourDivD := tendsto_const_div_natCast_zero 4
  have hAdd := (hFourDivD.mul hLim).add hLim
  rw [zero_mul, zero_add] at hAdd
  refine hAdd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hdNe : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hdNe]

private lemma eventually_pos_mul_natCast {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, 0 < c * (d : ℝ) :=
  (eventually_ge_atTop 1).mono fun _ hd ↦ mul_pos hc (Nat.cast_pos.mpr hd)

private lemma eventually_pos_mul_natCast_sq {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, 0 < c * (d : ℝ) ^ 2 :=
  (eventually_ge_atTop 1).mono fun _ hd ↦ mul_pos hc (sq_pos_of_pos (Nat.cast_pos.mpr hd))

/-- Table 1, Regime 1 (Local correlations, biased scales): when `‖Δ_d‖_F² ~ M d` and
`(tr Δ_d)² ~ d²` with `M > 0`, the cosine similarity satisfies `S_d / (1 / √M) → 1`. -/
theorem tendsto_cosineSimilarity_local_biased
    {Λ : (d : ℕ) → EuclideanSpace ℝ (Fin d)} {M : ℝ} (hM : 0 < M)
    (hNorm : (fun d ↦ ∑ n, Λ d n ^ 2) ~[atTop] fun d : ℕ ↦ M * (d : ℝ))
    (hTrace : (fun d ↦ (∑ n, Λ d n) ^ 2) ~[atTop] fun d : ℕ ↦ (d : ℝ) ^ 2) :
    Tendsto (fun d ↦ gradCosineSimilarity (Λ d) / (1 / Real.sqrt M)) atTop (𝓝 1) := by
  obtain ⟨hNe, hRatio⟩ :=
    eventually_ne_zero_and_ratio_isEquivalent (eventually_pos_mul_natCast hM) hNorm hTrace
  have hGammaDiv : Tendsto (fun d : ℕ ↦ diagImportanceRatioEig (Λ d) / (d : ℝ))
      atTop (𝓝 (1 / M)) := by
    refine tendsto_ratio_mul_const ?_ (hRatio.div IsEquivalent.refl) ?_
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      dsimp only [Pi.div_apply]
      positivity
    · refine Eventually.of_forall fun d hdNe ↦ ?_
      dsimp only [Pi.div_apply]
      field_simp [hdNe, hM.ne']
  have hTwoDivD := tendsto_const_div_natCast_zero 2
  have hFourDivD := tendsto_const_div_natCast_zero 4
  have hFourDivD2 : Tendsto (fun d : ℕ ↦ (4 : ℝ) / (d : ℝ) ^ 2) atTop (𝓝 0) := by
    have hmul := hFourDivD.mul (tendsto_const_div_natCast_zero 1)
    rw [mul_zero] at hmul
    exact hmul.congr fun d ↦ by ring
  have hNum : Tendsto (fun d : ℕ ↦ 2 / (d : ℝ) + diagImportanceRatioEig (Λ d) / (d : ℝ))
      atTop (𝓝 (1 / M)) := by simpa only [zero_add] using hTwoDivD.add hGammaDiv
  have hDenSq : Tendsto
      (fun d : ℕ ↦ 4 / (d : ℝ) ^ 2 + (diagImportanceRatioEig (Λ d) / (d : ℝ)) * (4 / (d : ℝ) + 1))
      atTop (𝓝 (1 / M)) := by
    simpa only [zero_add, mul_one] using
      hFourDivD2.add (hGammaDiv.mul (hFourDivD.add (tendsto_const_nhds (x := (1 : ℝ)))))
  have hTarget : (1 / M) / Real.sqrt (1 / M) = 1 / Real.sqrt M := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    field_simp [hM.ne']
    rw [Real.sq_sqrt hM.le]
  have hLimS : Tendsto (fun d ↦ gradCosineSimilarity (Λ d)) atTop (𝓝 (1 / Real.sqrt M)) := by
    refine tendsto_div_sqrt_congr (by positivity) hTarget hNum hDenSq ?_
    filter_upwards [eventually_ge_atTop 1, hNe] with d hd hdNe
    have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [cosine_similarity_of_grads (Λ d) hdNe]
    set γ2 := diagImportanceRatioEig (Λ d)
    have hγ2 : 0 ≤ γ2 := diagImportanceRatioEig_nonneg (Λ d)
    have hRad : 4 / (d : ℝ) ^ 2 + (γ2 / (d : ℝ)) * (4 / (d : ℝ) + 1) =
        (4 + γ2 * (4 + (d : ℝ))) / (d : ℝ) ^ 2 := by
      field_simp [hdPos.ne']
    rw [hRad, Real.sqrt_div (by positivity), Real.sqrt_sq hdPos.le]
    field_simp [hdPos.ne']
  have hScaled : Tendsto (fun d ↦ gradCosineSimilarity (Λ d) / (1 / Real.sqrt M))
      atTop (𝓝 ((1 / Real.sqrt M) / (1 / Real.sqrt M))) := hLimS.div_const _
  rwa [div_self (by positivity)] at hScaled

/-- Table 1, Regime 2 (Local correlations, unbiased scales): when `‖Δ_d‖_F² ~ M d` and
`(tr Δ_d)² ~ d` with `M > 0` fixed, `S_d / √(M / d) → 2 + 1 / M` and
`S_d =Θ[atTop] (fun d ↦ √(M / d))`. -/
theorem tendsto_cosineSimilarity_local_unbiased
    {Λ : (d : ℕ) → EuclideanSpace ℝ (Fin d)} {M : ℝ} (hM : 0 < M)
    (hNorm : (fun d ↦ ∑ n, Λ d n ^ 2) ~[atTop] fun d : ℕ ↦ M * (d : ℝ))
    (hTrace : (fun d ↦ (∑ n, Λ d n) ^ 2) ~[atTop] fun d : ℕ ↦ (d : ℝ)) :
    Tendsto (fun d ↦ gradCosineSimilarity (Λ d) / Real.sqrt (M / (d : ℝ)))
      atTop (𝓝 (2 + 1 / M)) ∧
    ((fun d ↦ gradCosineSimilarity (Λ d)) =Θ[atTop]
      fun d : ℕ ↦ Real.sqrt (M / (d : ℝ))) := by
  obtain ⟨hNe, hRatio⟩ :=
    eventually_ne_zero_and_ratio_isEquivalent (eventually_pos_mul_natCast hM) hNorm hTrace
  have hGamma : Tendsto (fun d : ℕ ↦ diagImportanceRatioEig (Λ d)) atTop (𝓝 (1 / M)) := by
    refine tendsto_ratio_mul_const ?_ hRatio ?_
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      positivity
    · exact Eventually.of_forall fun d hdNe ↦ by field_simp [hdNe, hM.ne']
  have hFourMDivD : Tendsto (fun d : ℕ ↦ 4 * (M / (d : ℝ))) atTop (𝓝 0) :=
    (tendsto_const_div_natCast_zero (4 * M)).congr fun d ↦ by ring
  have hNum : Tendsto (fun d ↦ 2 + diagImportanceRatioEig (Λ d)) atTop (𝓝 (2 + 1 / M)) :=
    tendsto_const_nhds.add hGamma
  have hDenSq : Tendsto
      (fun d : ℕ ↦ 4 * (M / (d : ℝ)) +
        ((d : ℝ) * (M / (d : ℝ)) * diagImportanceRatioEig (Λ d)) * (4 / (d : ℝ) + 1))
      atTop (𝓝 1) := by
    have hMGammaD : Tendsto (fun d : ℕ ↦ M * diagImportanceRatioEig (Λ d))
        atTop (𝓝 (M * (1 / M))) := hGamma.const_mul M
    rw [mul_one_div_cancel hM.ne'] at hMGammaD
    simpa only [zero_add] using hFourMDivD.add (tendsto_div_nat_mul_add_one hMGammaD)
  have hTarget : (2 + 1 / M) / Real.sqrt 1 = 2 + 1 / M := by rw [Real.sqrt_one, div_one]
  have hLimQuot : Tendsto (fun d ↦ gradCosineSimilarity (Λ d) / Real.sqrt (M / (d : ℝ)))
      atTop (𝓝 (2 + 1 / M)) := by
    refine tendsto_div_sqrt_congr one_pos hTarget hNum hDenSq ?_
    filter_upwards [eventually_ge_atTop 1, hNe] with d hd hdNe
    have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    exact gradCosineSimilarity_div_sqrt_scale hd hdNe (by positivity)
  exact ⟨hLimQuot, (isTheta_of_div_tendsto_nhds_ne_zero hLimQuot (by positivity)).symm⟩

/-- Table 1, Regime 2 in the `d ≫ M ≫ 1` limit (`M d → ∞` and `M d / d → 0`):
`S_d / √(M d / d) → 2`. -/
theorem tendsto_cosineSimilarity_local_unbiased_large_M
    {Λ : (d : ℕ) → EuclideanSpace ℝ (Fin d)} {M : ℕ → ℝ}
    (hMTop : Tendsto M atTop atTop)
    (hMSmall : Tendsto (fun d ↦ M d / (d : ℝ)) atTop (𝓝 0))
    (hNorm : (fun d ↦ ∑ n, Λ d n ^ 2) ~[atTop] fun d : ℕ ↦ M d * (d : ℝ))
    (hTrace : (fun d ↦ (∑ n, Λ d n) ^ 2) ~[atTop] fun d : ℕ ↦ (d : ℝ)) :
    Tendsto (fun d ↦ gradCosineSimilarity (Λ d) / Real.sqrt (M d / (d : ℝ)))
      atTop (𝓝 2) := by
  have hMPos : ∀ᶠ d in atTop, 0 < M d := hMTop.eventually (eventually_gt_atTop 0)
  have hfNorm : ∀ᶠ d : ℕ in atTop, 0 < M d * (d : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hMPos] with d hd hm
    have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  obtain ⟨hNe, hRatio⟩ := eventually_ne_zero_and_ratio_isEquivalent hfNorm hNorm hTrace
  have hDivNe : ∀ᶠ d : ℕ in atTop, (d : ℝ) / (M d * (d : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1, hMPos] with d hd hm
    have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    positivity
  have hLimOne := (isEquivalent_iff_tendsto_one hDivNe).mp hRatio
  have hMGamma : Tendsto (fun d : ℕ ↦ M d * diagImportanceRatioEig (Λ d)) atTop (𝓝 1) := by
    refine hLimOne.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hMPos] with d hd hm
    have hdNe : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Pi.div_apply]
    field_simp [hdNe, hm.ne']
  have hGamma : Tendsto (fun d : ℕ ↦ diagImportanceRatioEig (Λ d)) atTop (𝓝 0) := by
    have hDiv := hMGamma.div_atTop hMTop
    refine hDiv.congr' ?_
    filter_upwards [hMPos] with d hm
    rw [mul_div_cancel_left₀ _ hm.ne']
  have hNum : Tendsto (fun d ↦ 2 + diagImportanceRatioEig (Λ d)) atTop (𝓝 2) := by
    simpa only [add_zero] using tendsto_const_nhds (x := (2 : ℝ)) |>.add hGamma
  have hDenSq : Tendsto
      (fun d : ℕ ↦ 4 * (M d / (d : ℝ)) +
        ((d : ℝ) * (M d / (d : ℝ)) * diagImportanceRatioEig (Λ d)) * (4 / (d : ℝ) + 1))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun d ↦ 4 * (M d / (d : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hMSmall.const_mul 4
    simpa only [zero_add] using h1.add (tendsto_div_nat_mul_add_one hMGamma)
  have hTarget : (2 : ℝ) / Real.sqrt 1 = 2 := by rw [Real.sqrt_one, div_one]
  refine tendsto_div_sqrt_congr one_pos hTarget hNum hDenSq ?_
  filter_upwards [eventually_ge_atTop 1, hMPos, hNe] with d hd hm hdNe
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  exact gradCosineSimilarity_div_sqrt_scale hd hdNe (by positivity)

/-- Table 1, Regime 3 (Global correlations, biased scales): when `‖Δ_d‖_F² ~ ρ d²` and
`(tr Δ_d)² ~ d²` with `0 < ρ < 1`, `S_d / √(1 / d) → √ρ (2 + 1 / ρ)` and
`S_d =Θ[atTop] (fun d ↦ √(1 / d))`. -/
theorem tendsto_cosineSimilarity_global_biased
    {Λ : (d : ℕ) → EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hρ₀ : 0 < ρ) (_hρ₁ : ρ < 1)
    (hNorm : (fun d ↦ ∑ n, Λ d n ^ 2) ~[atTop] fun d : ℕ ↦ ρ * (d : ℝ) ^ 2)
    (hTrace : (fun d ↦ (∑ n, Λ d n) ^ 2) ~[atTop] fun d : ℕ ↦ (d : ℝ) ^ 2) :
    Tendsto (fun d ↦ gradCosineSimilarity (Λ d) / Real.sqrt (1 / (d : ℝ)))
      atTop (𝓝 (Real.sqrt ρ * (2 + 1 / ρ))) ∧
    ((fun d ↦ gradCosineSimilarity (Λ d)) =Θ[atTop]
      fun d : ℕ ↦ Real.sqrt (1 / (d : ℝ))) := by
  obtain ⟨hNe, hRatio⟩ :=
    eventually_ne_zero_and_ratio_isEquivalent (eventually_pos_mul_natCast_sq hρ₀) hNorm hTrace
  have hGamma : Tendsto (fun d : ℕ ↦ diagImportanceRatioEig (Λ d)) atTop (𝓝 (1 / ρ)) := by
    refine tendsto_ratio_mul_const ?_ hRatio ?_
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      positivity
    · exact Eventually.of_forall fun d hdNe ↦ by field_simp [hdNe, hρ₀.ne']
  have hFourDivD := tendsto_const_div_natCast_zero 4
  have hNum : Tendsto (fun d ↦ 2 + diagImportanceRatioEig (Λ d)) atTop (𝓝 (2 + 1 / ρ)) :=
    tendsto_const_nhds.add hGamma
  have hDenSq : Tendsto
      (fun d : ℕ ↦ 4 * (1 / (d : ℝ)) +
        ((d : ℝ) * (1 / (d : ℝ)) * diagImportanceRatioEig (Λ d)) * (4 / (d : ℝ) + 1))
      atTop (𝓝 (1 / ρ)) := by
    have hOneGamma : Tendsto (fun d : ℕ ↦ (1 : ℝ) * diagImportanceRatioEig (Λ d))
        atTop (𝓝 (1 / ρ)) := by simpa only [one_mul] using hGamma
    have h4 : Tendsto (fun d : ℕ ↦ 4 * (1 / (d : ℝ))) atTop (𝓝 0) :=
      hFourDivD.congr fun d ↦ by ring
    simpa only [zero_add] using h4.add (tendsto_div_nat_mul_add_one hOneGamma)
  have hTarget : (2 + 1 / ρ) / Real.sqrt (1 / ρ) = Real.sqrt ρ * (2 + 1 / ρ) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    field_simp [hρ₀.ne']
  have hLimQuot : Tendsto (fun d ↦ gradCosineSimilarity (Λ d) / Real.sqrt (1 / (d : ℝ)))
      atTop (𝓝 (Real.sqrt ρ * (2 + 1 / ρ))) := by
    refine tendsto_div_sqrt_congr (by positivity) hTarget hNum hDenSq ?_
    filter_upwards [eventually_ge_atTop 1, hNe] with d hd hdNe
    have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    exact gradCosineSimilarity_div_sqrt_scale hd hdNe (by positivity)
  exact ⟨hLimQuot, (isTheta_of_div_tendsto_nhds_ne_zero hLimQuot (by positivity)).symm⟩

/-- Table 1, Regime 4 (Global correlations, unbiased scales): when `‖Δ_d‖_F² ~ ρ d²` and
`(tr Δ_d)² ~ d` with `0 < ρ < 1`, `S_d → 2 / √(4 + 1 / ρ)` and
`S_d =Θ[atTop] (fun _ ↦ (1 : ℝ))`. -/
theorem tendsto_cosineSimilarity_global_unbiased
    {Λ : (d : ℕ) → EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hρ₀ : 0 < ρ) (_hρ₁ : ρ < 1)
    (hNorm : (fun d ↦ ∑ n, Λ d n ^ 2) ~[atTop] fun d : ℕ ↦ ρ * (d : ℝ) ^ 2)
    (hTrace : (fun d ↦ (∑ n, Λ d n) ^ 2) ~[atTop] fun d : ℕ ↦ (d : ℝ)) :
    Tendsto (fun d ↦ gradCosineSimilarity (Λ d))
      atTop (𝓝 (2 / Real.sqrt (4 + 1 / ρ))) ∧
    ((fun d ↦ gradCosineSimilarity (Λ d)) =Θ[atTop]
      fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨hNe, hRatio⟩ :=
    eventually_ne_zero_and_ratio_isEquivalent (eventually_pos_mul_natCast_sq hρ₀) hNorm hTrace
  have hGammaMulD : Tendsto (fun d : ℕ ↦ diagImportanceRatioEig (Λ d) * (d : ℝ))
      atTop (𝓝 (1 / ρ)) := by
    refine tendsto_ratio_mul_const ?_ (hRatio.mul IsEquivalent.refl) ?_
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      dsimp only [Pi.mul_apply]
      positivity
    · refine Eventually.of_forall fun d hdNe ↦ ?_
      dsimp only [Pi.mul_apply]
      field_simp [hdNe, hρ₀.ne']
  have hGamma : Tendsto (fun d : ℕ ↦ diagImportanceRatioEig (Λ d)) atTop (𝓝 0) := by
    have hDiv := hGammaMulD.div_atTop tendsto_natCast_atTop_atTop
    refine hDiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hdNe : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel_right₀ _ hdNe]
  have hNum : Tendsto (fun d ↦ 2 + diagImportanceRatioEig (Λ d)) atTop (𝓝 2) := by
    have h := tendsto_const_nhds (x := (2 : ℝ)) |>.add hGamma
    rwa [add_zero] at h
  have hDenSq : Tendsto
      (fun d : ℕ ↦ 4 + 4 * diagImportanceRatioEig (Λ d) + diagImportanceRatioEig (Λ d) * (d : ℝ))
      atTop (𝓝 (4 + 1 / ρ)) := by
    have h4Gamma : Tendsto (fun d : ℕ ↦ 4 + 4 * diagImportanceRatioEig (Λ d)) atTop (𝓝 4) := by
      have h := tendsto_const_nhds (x := (4 : ℝ)) |>.add (hGamma.const_mul 4)
      rwa [mul_zero, add_zero] at h
    exact h4Gamma.add hGammaMulD
  have hLimS : Tendsto (fun d ↦ gradCosineSimilarity (Λ d))
      atTop (𝓝 (2 / Real.sqrt (4 + 1 / ρ))) := by
    refine tendsto_div_sqrt_congr (by positivity) rfl hNum hDenSq ?_
    filter_upwards [hNe] with d hdNe
    rw [cosine_similarity_of_grads (Λ d) hdNe]
    have hlin : 4 + diagImportanceRatioEig (Λ d) * (4 + (d : ℝ)) =
        4 + 4 * diagImportanceRatioEig (Λ d) + diagImportanceRatioEig (Λ d) * (d : ℝ) := by
      ring
    rw [hlin]
  have hDivOne : Tendsto (fun d : ℕ ↦ gradCosineSimilarity (Λ d) / (1 : ℝ))
      atTop (𝓝 (2 / Real.sqrt (4 + 1 / ρ))) := by
    simpa only [div_one] using hLimS
  exact ⟨hLimS, (isTheta_of_div_tendsto_nhds_ne_zero hDivOne (by positivity)).symm⟩

private lemma sum_sq_toLp_eigenvalues {d : ℕ} {Δ : Matrix (Fin d) (Fin d) ℝ}
    (hΔ : Δ.IsHermitian) :
    frobeniusNormSq Δ = ∑ n, (WithLp.toLp 2 hΔ.eigenvalues) n ^ 2 := by
  rw [frobeniusNormSq_eq_sum_sq_eigenvalues hΔ]

private lemma trace_sq_toLp_eigenvalues {d : ℕ} {Δ : Matrix (Fin d) (Fin d) ℝ}
    (hΔ : Δ.IsHermitian) :
    (Matrix.trace Δ) ^ 2 = (∑ n, (WithLp.toLp 2 hΔ.eigenvalues) n) ^ 2 := by
  rw [hΔ.trace_eq_sum_eigenvalues]
  rfl

/-- Symmetric-matrix counterpart of `tendsto_cosineSimilarity_local_biased`. -/
theorem tendsto_cosineSimilarity_mat_local_biased
    {Δ : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ} (hΔ : ∀ d, (Δ d).IsHermitian)
    {M : ℝ} (hM : 0 < M)
    (hNorm : (fun d ↦ frobeniusNormSq (Δ d)) ~[atTop] fun d : ℕ ↦ M * (d : ℝ))
    (hTrace : (fun d ↦ (Matrix.trace (Δ d)) ^ 2) ~[atTop] fun d : ℕ ↦ (d : ℝ) ^ 2) :
    Tendsto
      (fun d ↦ gradCosineSimilarity (WithLp.toLp 2 (hΔ d).eigenvalues) / (1 / Real.sqrt M))
      atTop (𝓝 1) :=
  tendsto_cosineSimilarity_local_biased hM
    (hNorm.congr_left (Eventually.of_forall fun d ↦ sum_sq_toLp_eigenvalues (hΔ d)))
    (hTrace.congr_left (Eventually.of_forall fun d ↦ trace_sq_toLp_eigenvalues (hΔ d)))

/-- Symmetric-matrix counterpart of `tendsto_cosineSimilarity_local_unbiased`. -/
theorem tendsto_cosineSimilarity_mat_local_unbiased
    {Δ : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ} (hΔ : ∀ d, (Δ d).IsHermitian)
    {M : ℝ} (hM : 0 < M)
    (hNorm : (fun d ↦ frobeniusNormSq (Δ d)) ~[atTop] fun d : ℕ ↦ M * (d : ℝ))
    (hTrace : (fun d ↦ (Matrix.trace (Δ d)) ^ 2) ~[atTop] fun d : ℕ ↦ (d : ℝ)) :
    Tendsto
      (fun d ↦ gradCosineSimilarity (WithLp.toLp 2 (hΔ d).eigenvalues) / Real.sqrt (M / (d : ℝ)))
      atTop (𝓝 (2 + 1 / M)) ∧
    ((fun d ↦ gradCosineSimilarity (WithLp.toLp 2 (hΔ d).eigenvalues)) =Θ[atTop]
      fun d : ℕ ↦ Real.sqrt (M / (d : ℝ))) :=
  tendsto_cosineSimilarity_local_unbiased hM
    (hNorm.congr_left (Eventually.of_forall fun d ↦ sum_sq_toLp_eigenvalues (hΔ d)))
    (hTrace.congr_left (Eventually.of_forall fun d ↦ trace_sq_toLp_eigenvalues (hΔ d)))

/-- Symmetric-matrix counterpart of `tendsto_cosineSimilarity_global_biased`. -/
theorem tendsto_cosineSimilarity_mat_global_biased
    {Δ : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ} (hΔ : ∀ d, (Δ d).IsHermitian)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hNorm : (fun d ↦ frobeniusNormSq (Δ d)) ~[atTop] fun d : ℕ ↦ ρ * (d : ℝ) ^ 2)
    (hTrace : (fun d ↦ (Matrix.trace (Δ d)) ^ 2) ~[atTop] fun d : ℕ ↦ (d : ℝ) ^ 2) :
    Tendsto
      (fun d ↦ gradCosineSimilarity (WithLp.toLp 2 (hΔ d).eigenvalues) / Real.sqrt (1 / (d : ℝ)))
      atTop (𝓝 (Real.sqrt ρ * (2 + 1 / ρ))) ∧
    ((fun d ↦ gradCosineSimilarity (WithLp.toLp 2 (hΔ d).eigenvalues)) =Θ[atTop]
      fun d : ℕ ↦ Real.sqrt (1 / (d : ℝ))) :=
  tendsto_cosineSimilarity_global_biased hρ₀ hρ₁
    (hNorm.congr_left (Eventually.of_forall fun d ↦ sum_sq_toLp_eigenvalues (hΔ d)))
    (hTrace.congr_left (Eventually.of_forall fun d ↦ trace_sq_toLp_eigenvalues (hΔ d)))

/-- Symmetric-matrix counterpart of `tendsto_cosineSimilarity_global_unbiased`. -/
theorem tendsto_cosineSimilarity_mat_global_unbiased
    {Δ : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ} (hΔ : ∀ d, (Δ d).IsHermitian)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hNorm : (fun d ↦ frobeniusNormSq (Δ d)) ~[atTop] fun d : ℕ ↦ ρ * (d : ℝ) ^ 2)
    (hTrace : (fun d ↦ (Matrix.trace (Δ d)) ^ 2) ~[atTop] fun d : ℕ ↦ (d : ℝ)) :
    Tendsto
      (fun d ↦ gradCosineSimilarity (WithLp.toLp 2 (hΔ d).eigenvalues))
      atTop (𝓝 (2 / Real.sqrt (4 + 1 / ρ))) ∧
    ((fun d ↦ gradCosineSimilarity (WithLp.toLp 2 (hΔ d).eigenvalues)) =Θ[atTop]
      fun _ : ℕ ↦ (1 : ℝ)) :=
  tendsto_cosineSimilarity_global_unbiased hρ₀ hρ₁
    (hNorm.congr_left (Eventually.of_forall fun d ↦ sum_sq_toLp_eigenvalues (hΔ d)))
    (hTrace.congr_left (Eventually.of_forall fun d ↦ trace_sq_toLp_eigenvalues (hΔ d)))

/-! ### Concrete Witnesses and Intended-Domain Inhabitation -/

private lemma ne_zero_of_coord_zero {d : ℕ} (hd : 0 < d)
    (v : EuclideanSpace ℝ (Fin d)) (hv : v ⟨0, hd⟩ ≠ 0) : v ≠ 0 := by
  intro h0
  have hval := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u ⟨0, hd⟩) h0
  rw [PiLp.zero_apply] at hval
  exact hv hval

/-- Isotropic perturbation `Λ_n = 1` in dimension `d` achieves maximal diagonal importance
`γ² = d` and exact gradient alignment `S = 1`. -/
theorem isotropic_perturbation_witness {d : ℕ} (hd : 0 < d) :
    let Λ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    diagImportanceRatioEig Λ = (d : ℝ) ∧ gradCosineSimilarity Λ = 1 := by
  intro Λ
  have hNe : Λ ≠ 0 := ne_zero_of_coord_zero hd Λ (by simp [Λ])
  have hγ : diagImportanceRatioEig Λ = (d : ℝ) := by
    rw [diagImportanceRatioEig_def]
    change (∑ _ : Fin d, (1 : ℝ)) ^ 2 / (∑ _ : Fin d, (1 : ℝ) ^ 2) = (d : ℝ)
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have hdNe : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp [hdNe]
  refine ⟨hγ, ?_⟩
  rw [cosine_similarity_of_grads Λ hNe, hγ]
  have hsq : 4 + (d : ℝ) * (4 + (d : ℝ)) = (2 + (d : ℝ)) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity), div_self (by positivity)]

/-- Concrete `Fin 2` and `Fin 4` isotropic witnesses (`γ² = 2` and `γ² = 4`, both with `S = 1`). -/
theorem isotropic_fin2_fin4_witnesses :
    (diagImportanceRatioEig !₂[(1 : ℝ), 1] = 2 ∧
      gradCosineSimilarity !₂[(1 : ℝ), 1] = 1) ∧
    (diagImportanceRatioEig !₂[(1 : ℝ), 1, 1, 1] = 4 ∧
      gradCosineSimilarity !₂[(1 : ℝ), 1, 1, 1] = 1) := by
  have h2 := isotropic_perturbation_witness (d := 2) (by norm_num)
  have h4 := isotropic_perturbation_witness (d := 4) (by norm_num)
  rw [show (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))) = !₂[(1 : ℝ), 1] by
    ext i; fin_cases i <;> rfl] at h2
  rw [show (WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 : ℝ))) = !₂[(1 : ℝ), 1, 1, 1] by
    ext i; fin_cases i <;> rfl] at h4
  exact ⟨h2, h4⟩

/-- Concrete `Fin 2` and `Fin 4` traceless witnesses (`!₂[1, -1]` and `!₂[1, -1, 1, -1]`) giving
`γ² = 0` and `S = 1`. -/
theorem traceless_fin2_fin4_witnesses :
    (diagImportanceRatioEig !₂[(1 : ℝ), -1] = 0 ∧
      gradCosineSimilarity !₂[(1 : ℝ), -1] = 1) ∧
    (diagImportanceRatioEig !₂[(1 : ℝ), -1, 1, -1] = 0 ∧
      gradCosineSimilarity !₂[(1 : ℝ), -1, 1, -1] = 1) := by
  have hNe2 : !₂[(1 : ℝ), -1] ≠ 0 := ne_zero_of_coord_zero (by norm_num) _ (by simp)
  have hNe4 : !₂[(1 : ℝ), -1, 1, -1] ≠ 0 := ne_zero_of_coord_zero (by norm_num) _ (by simp)
  have hγ2 : diagImportanceRatioEig !₂[(1 : ℝ), -1] = 0 := by
    norm_num [diagImportanceRatioEig_def, Fin.sum_univ_two]
  have hγ4 : diagImportanceRatioEig !₂[(1 : ℝ), -1, 1, -1] = 0 := by
    norm_num [diagImportanceRatioEig_def, Fin.sum_univ_four]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨hγ2, ?_⟩, ⟨hγ4, ?_⟩⟩
  · norm_num [cosine_similarity_of_grads _ hNe2, hγ2, h4]
  · norm_num [cosine_similarity_of_grads _ hNe4, hγ4, h4]

/-- Negative witnesses on `Fin 2` (`!₂[1, 0]`) and `Fin 4` (`!₂[1, 0, 0, 0]`) where `γ² = 1`
and gradient alignment is strictly less than `1` (`3 / √10 < 1` and `3 / √12 < 1`). -/
theorem rankOne_nonparallel_witnesses :
    (diagImportanceRatioEig !₂[(1 : ℝ), 0] = 1 ∧
      gradCosineSimilarity !₂[(1 : ℝ), 0] = 3 / Real.sqrt 10 ∧
      gradCosineSimilarity !₂[(1 : ℝ), 0] < 1) ∧
    (diagImportanceRatioEig !₂[(1 : ℝ), 0, 0, 0] = 1 ∧
      gradCosineSimilarity !₂[(1 : ℝ), 0, 0, 0] = 3 / Real.sqrt 12 ∧
      gradCosineSimilarity !₂[(1 : ℝ), 0, 0, 0] < 1) := by
  have hNe2 : !₂[(1 : ℝ), 0] ≠ 0 := ne_zero_of_coord_zero (by norm_num) _ (by simp)
  have hNe4 : !₂[(1 : ℝ), 0, 0, 0] ≠ 0 := ne_zero_of_coord_zero (by norm_num) _ (by simp)
  have hγ2 : diagImportanceRatioEig !₂[(1 : ℝ), 0] = 1 := by
    norm_num [diagImportanceRatioEig_def, Fin.sum_univ_two]
  have hγ4 : diagImportanceRatioEig !₂[(1 : ℝ), 0, 0, 0] = 1 := by
    norm_num [diagImportanceRatioEig_def, Fin.sum_univ_four]
  have hs2 : gradCosineSimilarity !₂[(1 : ℝ), 0] = 3 / Real.sqrt 10 := by
    rw [cosine_similarity_of_grads _ hNe2, hγ2]; norm_num
  have hs4 : gradCosineSimilarity !₂[(1 : ℝ), 0, 0, 0] = 3 / Real.sqrt 12 := by
    rw [cosine_similarity_of_grads _ hNe4, hγ4]; norm_num
  refine ⟨⟨hγ2, hs2, hs2 ▸ (div_lt_one (by positivity)).mpr
    (Real.lt_sqrt_of_sq_lt (by norm_num))⟩,
    ⟨hγ4, hs4, hs4 ▸ (div_lt_one (by positivity)).mpr
    (Real.lt_sqrt_of_sq_lt (by norm_num))⟩⟩

private lemma constDiagOffDiag_isHermitian (d : ℕ) (a b : ℝ) :
    (Matrix.of fun i j : Fin d ↦ if i = j then a else b).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

private lemma constDiagOffDiag_frobeniusNormSq (d : ℕ) (a b : ℝ) :
    frobeniusNormSq (Matrix.of fun i j : Fin d ↦ if i = j then a else b) =
      b ^ 2 * (d : ℝ) ^ 2 + (a ^ 2 - b ^ 2) * (d : ℝ) := by
  rw [frobeniusNormSq_def]
  have hrow : ∀ i : Fin d,
      (∑ j : Fin d, (if i = j then a else b) ^ 2) = b ^ 2 * (d : ℝ) + (a ^ 2 - b ^ 2) := by
    intro i
    have hterm : ∀ j : Fin d,
        (if i = j then a else b) ^ 2 = b ^ 2 + (if j = i then a ^ 2 - b ^ 2 else 0) := by
      intro j; by_cases hj : j = i <;> simp [hj, Ne.symm]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  simp_rw [Matrix.of_apply, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private lemma frobeniusNormSq_diagonal {d : ℕ} (v : Fin d → ℝ) :
    frobeniusNormSq (Matrix.diagonal v) = ∑ i : Fin d, v i ^ 2 := by
  rw [frobeniusNormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diagonal_apply]

private lemma abs_sum_neg_one_pow_le (m : ℕ) :
    |(∑ n : Fin m, (-1 : ℝ) ^ n.1)| ≤ 1 := by
  rw [Fin.sum_neg_one_pow]
  split_ifs <;> norm_num

private lemma sum_add_neg_one_pow_mul (a b : ℝ) (d : ℕ) :
    |(∑ i : Fin d, (a + (-1 : ℝ) ^ i.1 * b)) - (d : ℝ) * a| ≤ |b| := by
  have hsum : ∑ i : Fin d, (a + (-1 : ℝ) ^ i.1 * b) =
      (d : ℝ) * a + b * ∑ i : Fin d, (-1 : ℝ) ^ i.1 := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm _ b, ← Finset.mul_sum]
  rw [hsum, add_sub_cancel_left, abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_sum_neg_one_pow_le d) (abs_nonneg b)

private lemma sum_sq_add_neg_one_pow_mul (a b : ℝ) (d : ℕ) :
    |(∑ i : Fin d, (a + (-1 : ℝ) ^ i.1 * b) ^ 2) - (d : ℝ) * (a ^ 2 + b ^ 2)| ≤
      2 * |a| * |b| := by
  have hsq : ∀ i : Fin d,
      (a + (-1 : ℝ) ^ i.1 * b) ^ 2 = (a ^ 2 + b ^ 2) + (-1 : ℝ) ^ i.1 * (2 * a * b) := by
    intro i
    have h1 : ((-1 : ℝ) ^ i.1) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination b ^ 2 * h1
  simp_rw [hsq]
  simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc] using
    sum_add_neg_one_pow_mul (a ^ 2 + b ^ 2) (2 * a * b) d

private lemma isEquivalent_of_abs_sub_le
    {f g : ℕ → ℝ} {C c : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hDiff : ∀ᶠ (d : ℕ) in atTop, |f d - g d| ≤ C)
    (hg : ∀ᶠ (d : ℕ) in atTop, c * (d : ℝ) ≤ g d) :
    f ~[atTop] g := by
  refine isEquivalent_of_tendsto_one (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
  have hLim : Tendsto (fun d : ℕ ↦ (C / c) * (1 / (d : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_div_natCast_zero 1).const_mul (C / c)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hLim
  filter_upwards [eventually_ge_atTop 1, hDiff, hg] with d hd hD hG
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hgpos : 0 < g d := lt_of_lt_of_le (by positivity) hG
  dsimp only [Pi.div_apply]
  rw [Real.norm_eq_abs, show f d / g d - 1 = (f d - g d) / g d by field_simp [hgpos.ne'],
    abs_div, abs_of_pos hgpos]
  calc |f d - g d| / g d ≤ C / (c * (d : ℝ)) := by gcongr
    _ = (C / c) * (1 / (d : ℝ)) := by ring

private lemma isEquivalent_constDiagOffDiag_norm
    {a : ℕ → ℝ} {ρ : ℝ} (hρ₀ : 0 < ρ)
    (ha : Tendsto (fun d : ℕ ↦ a d ^ 2 / (d : ℝ)) atTop (𝓝 0)) :
    (fun d : ℕ ↦ frobeniusNormSq (Matrix.of fun i j : Fin d ↦
        if i = j then a d else Real.sqrt ρ)) ~[atTop]
      fun d : ℕ ↦ ρ * (d : ℝ) ^ 2 := by
  refine isEquivalent_of_tendsto_one ?_
  have hLim : Tendsto
      (fun d : ℕ ↦ 1 + (1 / ρ) * (a d ^ 2 / (d : ℝ)) - (1 : ℝ) / (d : ℝ))
      atTop (𝓝 (1 + (1 / ρ) * 0 - 0)) :=
    (tendsto_const_nhds.add (ha.const_mul (1 / ρ))).sub (tendsto_const_div_natCast_zero 1)
  rw [mul_zero, add_zero, sub_zero] at hLim
  refine hLim.congr' ((eventually_ge_atTop 1).mono fun d hd ↦ ?_)
  have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  dsimp only [Pi.div_apply]
  rw [constDiagOffDiag_frobeniusNormSq, Real.sq_sqrt hρ₀.le]
  field_simp [hdPos.ne', hρ₀.ne']
  ring

/-- Intended-domain inhabitation witness for Table 1 (Regime 1, local biased correlations):
for any `1 < M`, the diagonal matrix family `Δ d` with alternating eigenvalues `1 ± √(M - 1)`
satisfies `(Δ d).IsHermitian`, `‖Δ_d‖_F² ~ M d`, and `(tr Δ_d)² ~ d²`. -/
theorem local_biased_regime_inhabited {M : ℝ} (hM : 1 < M) :
    let Δ : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ :=
      fun d ↦ Matrix.diagonal fun i : Fin d ↦ 1 + (-1 : ℝ) ^ i.1 * Real.sqrt (M - 1)
    (∀ d, (Δ d).IsHermitian) ∧
    ((fun d ↦ frobeniusNormSq (Δ d)) ~[atTop] fun d : ℕ ↦ M * (d : ℝ)) ∧
    ((fun d ↦ (Matrix.trace (Δ d)) ^ 2) ~[atTop] fun d : ℕ ↦ (d : ℝ) ^ 2) := by
  intro Δ
  have hMpos : 0 < M := lt_trans one_pos hM
  set b := Real.sqrt (M - 1)
  have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : 1 ^ 2 + b ^ 2 = M := by rw [one_pow, Real.sq_sqrt (by linarith)]; ring
  refine ⟨fun d ↦ Matrix.isHermitian_diagonal _, ?_, ?_⟩
  · refine isEquivalent_of_abs_sub_le hMpos (C := 2 * b) (by positivity)
      (Eventually.of_forall fun d ↦ ?_) (Eventually.of_forall fun _ ↦ le_rfl)
    rw [frobeniusNormSq_diagonal, mul_comm M]
    simpa only [hb2, abs_one, mul_one, abs_of_nonneg hb_nonneg] using
      sum_sq_add_neg_one_pow_mul 1 b d
  · have hTr : (fun d ↦ Matrix.trace (Δ d)) ~[atTop] fun d : ℕ ↦ (d : ℝ) := by
      refine isEquivalent_of_abs_sub_le one_pos hb_nonneg (Eventually.of_forall fun d ↦ ?_)
        (Eventually.of_forall fun _ ↦ by rw [one_mul])
      rw [Matrix.trace_diagonal]
      simpa only [mul_one, abs_of_nonneg hb_nonneg] using sum_add_neg_one_pow_mul 1 b d
    exact hTr.pow 2

/-- Intended-domain inhabitation witness for Table 1 (Regime 2, local unbiased correlations):
for any `0 < M`, the diagonal matrix family `Δ d` with alternating eigenvalues `1 / √d ± √M`
satisfies `(Δ d).IsHermitian`, `‖Δ_d‖_F² ~ M d`, and `(tr Δ_d)² ~ d`. -/
theorem local_unbiased_regime_inhabited {M : ℝ} (hM : 0 < M) :
    let Δ : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ :=
      fun d ↦ Matrix.diagonal fun i : Fin d ↦
        1 / Real.sqrt (d : ℝ) + (-1 : ℝ) ^ i.1 * Real.sqrt M
    (∀ d, (Δ d).IsHermitian) ∧
    ((fun d ↦ frobeniusNormSq (Δ d)) ~[atTop] fun d : ℕ ↦ M * (d : ℝ)) ∧
    ((fun d ↦ (Matrix.trace (Δ d)) ^ 2) ~[atTop] fun d : ℕ ↦ (d : ℝ)) := by
  intro Δ
  set b := Real.sqrt M
  have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg M
  have hb2 : b ^ 2 = M := Real.sq_sqrt hM.le
  refine ⟨fun d ↦ Matrix.isHermitian_diagonal _, ?_, ?_⟩
  · refine isEquivalent_of_abs_sub_le hM (by positivity : 0 ≤ 2 * b + 1) ?_
      (Eventually.of_forall fun _ ↦ le_rfl)
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    set a := 1 / Real.sqrt (d : ℝ)
    have ha_le : a ≤ 1 :=
      (div_le_one (by positivity)).mpr (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hd))
    have ha2 : (d : ℝ) * a ^ 2 = 1 := by
      dsimp [a]; rw [one_div_pow, Real.sq_sqrt hdpos.le, mul_one_div_cancel hdpos.ne']
    rw [frobeniusNormSq_diagonal]
    have h2 := sum_sq_add_neg_one_pow_mul a b d
    rw [show (d : ℝ) * (a ^ 2 + b ^ 2) = M * (d : ℝ) + 1 by rw [mul_add, ha2, hb2]; ring,
      abs_of_nonneg (by positivity : 0 ≤ a), abs_of_nonneg hb_nonneg] at h2
    have htri := abs_sub_le (∑ i : Fin d, (a + (-1 : ℝ) ^ i.1 * b) ^ 2)
      (M * (d : ℝ) + 1) (M * (d : ℝ))
    have h1 : |(M * (d : ℝ) + 1) - M * (d : ℝ)| = 1 := by norm_num
    have hmul : 2 * a * b ≤ 2 * 1 * b := by gcongr
    linarith
  · refine isEquivalent_of_tendsto_one ?_
    have hSqrt : Tendsto (fun d : ℕ ↦ Real.sqrt (d : ℝ)) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun x ↦ ⟨Nat.ceil (x ^ 2), fun d hd ↦
        Real.le_sqrt_of_sq_le (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hd))⟩
    have hRatio : Tendsto (fun d : ℕ ↦ Matrix.trace (Δ d) / Real.sqrt (d : ℝ)) atTop (𝓝 1) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [mul_zero] using
          (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hSqrt).const_mul b))
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hspos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
      have hraw := sum_add_neg_one_pow_mul (1 / Real.sqrt (d : ℝ)) b d
      have hdSqrt : (d : ℝ) * (1 / Real.sqrt (d : ℝ)) = Real.sqrt (d : ℝ) := by
        rw [one_div, mul_inv_eq_iff_eq_mul₀ hspos.ne', Real.mul_self_sqrt hdpos.le]
      rw [← Matrix.trace_diagonal, hdSqrt, abs_of_nonneg hb_nonneg] at hraw
      rw [Real.norm_eq_abs, show Matrix.trace (Δ d) / Real.sqrt (d : ℝ) - 1 =
          (Matrix.trace (Δ d) - Real.sqrt (d : ℝ)) / Real.sqrt (d : ℝ) by
        field_simp [hspos.ne'], abs_div, abs_of_pos hspos, div_eq_mul_one_div]
      simpa only [mul_comm b] using
        mul_le_mul_of_nonneg_right hraw (by positivity : 0 ≤ 1 / Real.sqrt (d : ℝ))
    have hSq : Tendsto (fun d : ℕ ↦ (Matrix.trace (Δ d) / Real.sqrt (d : ℝ)) ^ 2)
        atTop (𝓝 1) := by simpa only [one_pow] using hRatio.pow 2
    refine hSq.congr' ((eventually_ge_atTop 1).mono fun d hd ↦ ?_)
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    dsimp only [Pi.div_apply]
    rw [div_pow, Real.sq_sqrt hdpos.le]

/-- Intended-domain inhabitation witness for Table 1 (Regime 3, global biased correlations):
for any `0 < ρ < 1`, the symmetric matrix family `Δ d` with diagonal `1` and off-diagonal `√ρ`
satisfies `(Δ d).IsHermitian`, `‖Δ_d‖_F² ~ ρ d²`, and `(tr Δ_d)² ~ d²`. -/
theorem global_biased_regime_inhabited {ρ : ℝ} (hρ₀ : 0 < ρ) (_hρ₁ : ρ < 1) :
    let Δ : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then 1 else Real.sqrt ρ
    (∀ d, (Δ d).IsHermitian) ∧
    ((fun d ↦ frobeniusNormSq (Δ d)) ~[atTop] fun d : ℕ ↦ ρ * (d : ℝ) ^ 2) ∧
    ((fun d ↦ (Matrix.trace (Δ d)) ^ 2) ~[atTop] fun d : ℕ ↦ (d : ℝ) ^ 2) := by
  intro Δ
  refine ⟨fun d ↦ constDiagOffDiag_isHermitian d 1 (Real.sqrt ρ),
    isEquivalent_constDiagOffDiag_norm (a := fun _ ↦ 1) hρ₀
      (by simpa only [one_pow] using tendsto_const_div_natCast_zero 1), ?_⟩
  refine isEquivalent_of_tendsto_one (tendsto_const_nhds.congr'
    ((eventually_ge_atTop 1).mono fun d hd ↦ ?_))
  have hdNe : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Pi.div_apply, Δ]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hdNe]

/-- Intended-domain inhabitation witness for Table 1 (Regime 4, global unbiased correlations):
for any `0 < ρ < 1`, the symmetric matrix family `Δ d` with diagonal `1 / √d` and off-diagonal
`√ρ` satisfies `(Δ d).IsHermitian`, `‖Δ_d‖_F² ~ ρ d²`, and `(tr Δ_d)² ~ d`. -/
theorem global_unbiased_regime_inhabited {ρ : ℝ} (hρ₀ : 0 < ρ) (_hρ₁ : ρ < 1) :
    let Δ : (d : ℕ) → Matrix (Fin d) (Fin d) ℝ :=
      fun d ↦ Matrix.of fun i j ↦ if i = j then 1 / Real.sqrt (d : ℝ) else Real.sqrt ρ
    (∀ d, (Δ d).IsHermitian) ∧
    ((fun d ↦ frobeniusNormSq (Δ d)) ~[atTop] fun d : ℕ ↦ ρ * (d : ℝ) ^ 2) ∧
    ((fun d ↦ (Matrix.trace (Δ d)) ^ 2) ~[atTop] fun d : ℕ ↦ (d : ℝ)) := by
  intro Δ
  refine ⟨fun d ↦ constDiagOffDiag_isHermitian d (1 / Real.sqrt (d : ℝ)) (Real.sqrt ρ), ?_, ?_⟩
  · refine isEquivalent_constDiagOffDiag_norm hρ₀ ?_
    have hInv := tendsto_const_div_natCast_zero 1
    refine ((by simpa only [mul_zero] using hInv.mul hInv :
      Tendsto (fun d : ℕ ↦ (1 / (d : ℝ)) * (1 / (d : ℝ))) atTop (𝓝 0))).congr'
      ((eventually_ge_atTop 1).mono fun d hd ↦ ?_)
    have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    dsimp only
    rw [one_div_pow, Real.sq_sqrt hdPos.le, div_eq_mul_one_div]; ring
  · refine isEquivalent_of_tendsto_one (tendsto_const_nhds.congr'
      ((eventually_ge_atTop 1).mono fun d hd ↦ ?_))
    have hdPos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    dsimp only [Pi.div_apply, Δ]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_pow, one_div_pow, Real.sq_sqrt hdPos.le]
    field_simp [hdPos.ne']

end Papers.arxiv_2505_20647
