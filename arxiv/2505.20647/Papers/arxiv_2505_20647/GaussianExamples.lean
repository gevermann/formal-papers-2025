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

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2505_20647.LeadingMoments

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Satisfying Assumptions 3.1, Multivariate Gaussians, and the $M$-Dependent Case Revisited

This module formalizes Section 3.2 (`\label{section:satisfying-assumptions}`) and Section 3.3.1
(`\eqref{align:multivariate-normal-leading-moments}` and
`\eqref{align:M-dependent-normal-leading-moments}`) of Ian Langmore, *"Moment Expansions of the
Energy Distance"*, `arXiv:2505.20647v1`:

1. **Rescaling and satisfying `Assumptions 3.1` (Section 3.2)**:
   - `rescaled_charFun_cumulant_identities`: rescaling $X \mapsto \lambda X$, $Y \mapsto \lambda Y$
     transforms characteristic functions $F, G$ to $F(\lambda\omega), G(\lambda\omega)$ with
     $\tilde{H}(\omega) = |F(\lambda\omega)G(\lambda\omega)|$ and
     $|e^{W(\omega)/2} - e^{-W(\omega)/2}| =
     |\sqrt{F(\lambda\omega)/G(\lambda\omega)} - \sqrt{G(\lambda\omega)/F(\lambda\omega)}|$.
   - `gaussian1D_envelope_and_expNegW`, `not_gaussian1D_expNegW_le_exp_mul_delta`, and
     `gaussian1D_envelope_integral_bound`: the 1D Gaussian variance-perturbation example
     $Y \sim \mathcal{N}(0, \lambda^2)$, $X \sim \mathcal{N}(0, \lambda^2 + \delta^2)$ with
     $h(r) = e^{-r^2(\lambda^2 + \delta^2/2)}$, $e^{-W(r)} = e^{r^2\delta^2/2}$, radial decay with
     $b = \delta^2 / \lambda^2 \in (0, 1)$, and a concrete witness at $\delta = 3, r = 1$
     refuting the minor exponent slip $e^{-W(r)} \le e^{r^2\delta}$ in Eq. (450).
   - `gaussianShiftAssumptions` and `gaussianShift_leadingMomentsAssumptions`: full non-vacuity
     instantiation of `LeadingMomentsAssumptions d` and `IsSphericallySymmetricEnvelope` on
     $d$-dimensional shifted isotropic Gaussians $Y_\lambda \sim \mathcal{N}(0, \lambda^2 I_d)$ and
     $X_\lambda \sim \mathcal{N}(e_0, \lambda^2 I_d)$ for every $d \ge 2$.
2. **Multivariate Gaussians and the $M$-dependent case revisited (Section 3.3.1)**:
   - `gaussianEnvelope`, `gaussianRadialProfile`, `gaussianEnvelope_isSphericallySymmetric`,
     `integral_Ioi_gaussianRadialProfile` ($\int_0^\infty e^{-r^2}\,dr = \sqrt{\pi}/2$), and
     `integral_Ioi_gaussianRadialProfile_mul_sq` ($\int_0^\infty e^{-r^2} r^2\,dr = \sqrt{\pi}/4$).
   - `multivariateNormal_envelope_scaling`, `multivariateNormal_moments_and_symm`,
     `multivariateNormalLeadingApprox`, and `leadingMomentsAsymptoticApprox_gaussian_eq`
     (`\eqref{align:multivariate-normal-leading-moments}`).
   - `constMeanVec`, `bandedToeplitzCov`, `frobeniusNormSq_bandedToeplitzCov_of_gt`,
     `frobeniusNormSq_bandedToeplitzCov_isEquivalent`, and
     `multivariateNormalLeadingApprox_mDependent_eq`
     (`\eqref{align:M-dependent-normal-leading-moments}`).

## Main declarations

- `Papers.«arxiv-2505.20647».rescaled_charFun_cumulant_identities`
- `Papers.«arxiv-2505.20647».gaussian1D_envelope_and_expNegW`
- `Papers.«arxiv-2505.20647».not_gaussian1D_expNegW_le_exp_mul_delta`
- `Papers.«arxiv-2505.20647».gaussian1D_envelope_integral_bound`
- `Papers.«arxiv-2505.20647».gaussianShiftAssumptions`
- `Papers.«arxiv-2505.20647».gaussianShift_leadingMomentsAssumptions`
- `Papers.«arxiv-2505.20647».gaussianEnvelope`
- `Papers.«arxiv-2505.20647».gaussianRadialProfile`
- `Papers.«arxiv-2505.20647».integral_Ioi_gaussianRadialProfile`
- `Papers.«arxiv-2505.20647».integral_Ioi_gaussianRadialProfile_mul_sq`
- `Papers.«arxiv-2505.20647».multivariateNormal_envelope_scaling`
- `Papers.«arxiv-2505.20647».multivariateNormal_moments_and_symm`
- `Papers.«arxiv-2505.20647».multivariateNormalLeadingApprox`
- `Papers.«arxiv-2505.20647».leadingMomentsAsymptoticApprox_gaussian_eq`
- `Papers.«arxiv-2505.20647».constMeanVec`
- `Papers.«arxiv-2505.20647».bandedToeplitzCov`
- `Papers.«arxiv-2505.20647».multivariateNormalLeadingApprox_mDependent_eq`

## Source correspondence

- Section 3.2 (`\label{section:satisfying-assumptions}`):
  `rescaled_charFun_cumulant_identities`, `gaussian1D_envelope_and_expNegW`,
  `not_gaussian1D_expNegW_le_exp_mul_delta`, `gaussian1D_envelope_integral_bound`,
  `gaussianShiftAssumptions`, `gaussianShift_leadingMomentsAssumptions`.
- Section 3.3.1 (`\eqref{align:multivariate-normal-leading-moments}`):
  `gaussianEnvelope`, `gaussianRadialProfile`, `gaussianEnvelope_isSphericallySymmetric`,
  `integral_Ioi_gaussianRadialProfile`, `integral_Ioi_gaussianRadialProfile_mul_sq`,
  `multivariateNormal_envelope_scaling`, `multivariateNormal_moments_and_symm`,
  `multivariateNormalLeadingApprox`, `leadingMomentsAsymptoticApprox_gaussian_eq`.
- Section 3.3.1 (`\eqref{align:M-dependent-normal-leading-moments}`):
  `constMeanVec`, `bandedToeplitzCov`, `frobeniusNormSq_bandedToeplitzCov_of_gt`,
  `frobeniusNormSq_bandedToeplitzCov_isEquivalent`,
  `multivariateNormalLeadingApprox_mDependent_eq`.

## Formalization notes

- **Section 3.2 unnumbered exponent bound (`arXiv:2505.20647v1`, line 450)**: for
  $Y \sim \mathcal{N}(0, \lambda^2)$ and $X \sim \mathcal{N}(0, \lambda^2 + \delta^2)$,
  $W(r) = -\frac{1}{2}\delta^2 r^2$ so $e^{-W(r)} = e^{r^2\delta^2/2}$; the paper prints
  $e^{-W(r)} \le e^{r^2\delta}$ (missing the power $\delta^2/2$, which fails for $\delta > 2$ at
  $r = 1$, witnessed by `not_gaussian1D_expNegW_le_exp_mul_delta`) before using the corrected
  quadratic exponent $e^{r^2\delta^2}$ on the very next display (`gaussian1D_envelope_and_expNegW`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set ProbabilityTheory Asymptotics
open scoped ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_20647

/-! ### Gaussian Envelopes and Radial Integrals -/

section GaussianProfiles

/-- Standard isotropic Gaussian characteristic-function envelope $H(\omega) = e^{-\|\omega\|^2}$
(`Section 3.3.1`). -/
noncomputable def gaussianEnvelope {d : ℕ} (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖ω‖ ^ 2)

/-- Standard Gaussian radial profile $h(r) = e^{-r^2}$ (`Section 3.3.1`). -/
noncomputable def gaussianRadialProfile (r : ℝ) : ℝ :=
  Real.exp (-r ^ 2)

/-- `gaussianEnvelope` is spherically symmetric with radial profile `gaussianRadialProfile`. -/
theorem gaussianEnvelope_isSphericallySymmetric {d : ℕ} :
    IsSphericallySymmetricEnvelope (gaussianEnvelope (d := d)) gaussianRadialProfile := by
  refine ⟨fun r _ ↦ (Real.exp_pos _).le, ?_, fun ω ↦ rfl⟩
  unfold gaussianRadialProfile; fun_prop

/-- Zeroth radial moment $\int_0^\infty e^{-r^2}\,dr = \frac{\sqrt{\pi}}{2}$
(`Section 3.3.1`, Eq. 483). -/
theorem integral_Ioi_gaussianRadialProfile :
    (∫ r in Ioi (0 : ℝ), gaussianRadialProfile r) = Real.sqrt Real.pi / 2 := by
  have h := integral_gaussian_Ioi (1 : ℝ)
  simpa [gaussianRadialProfile, neg_mul, one_mul] using h

private lemma tendsto_mul_exp_neg_sq_atTop :
    Tendsto (fun r : ℝ ↦ r * Real.exp (-r ^ 2)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun r : ℝ ↦ Real.exp 1 * Real.exp (-r)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (Real.exp 1)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [sub_zero, Real.norm_of_nonneg (mul_nonneg hr (Real.exp_pos _).le)]
  have hr_exp : r ≤ Real.exp r := le_trans (by linarith) (Real.add_one_le_exp r)
  have hsq_exp : -r ^ 2 ≤ -2 * r + 1 := by nlinarith [sq_nonneg (r - 1)]
  calc
    r * Real.exp (-r ^ 2) ≤ Real.exp r * Real.exp (-2 * r + 1) :=
      mul_le_mul hr_exp (Real.exp_le_exp.mpr hsq_exp) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp 1 * Real.exp (-r) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring

private lemma tendsto_cube_exp_neg_sq_atTop :
    Tendsto (fun r : ℝ ↦ (r ^ 2 + 1) * Real.exp (-r ^ 2)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun r : ℝ ↦ (3 * Real.exp 1) * Real.exp (-r)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (3 * Real.exp 1)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  rw [sub_zero, Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
  have hr2_exp : r ^ 2 + 1 ≤ 3 * Real.exp r := by
    have hsum := Real.sum_le_exp_of_nonneg hr 3
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at hsum
    have hexp_ge : 1 ≤ Real.exp r := Real.one_le_exp hr
    linarith
  have hsq_exp : -r ^ 2 ≤ -2 * r + 1 := by nlinarith [sq_nonneg (r - 1)]
  calc
    (r ^ 2 + 1) * Real.exp (-r ^ 2) ≤ (3 * Real.exp r) * Real.exp (-2 * r + 1) :=
      mul_le_mul hr2_exp (Real.exp_le_exp.mpr hsq_exp) (Real.exp_pos _).le (by positivity)
    _ = (3 * Real.exp 1) * Real.exp (-r) := by
      rw [mul_assoc, ← Real.exp_add]
      rw [show r + (-2 * r + 1) = 1 + -r by ring, Real.exp_add]
      ring

private lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (1 / 2)]

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have h2 := exp_half_le_two
  nlinarith [Real.exp_pos (1 / 2)]

/-- Second radial moment $\int_0^\infty e^{-r^2} r^2\,dr = \frac{\sqrt{\pi}}{4}$
(`Section 3.3.1`, Eq. 485). -/
theorem integral_Ioi_gaussianRadialProfile_mul_sq :
    (∫ r in Ioi (0 : ℝ), gaussianRadialProfile r * r ^ 2) = Real.sqrt Real.pi / 4 := by
  let F : ℝ → ℝ := fun r ↦ -(1 / 2 : ℝ) * r * Real.exp (-r ^ 2)
  let F' : ℝ → ℝ := fun r ↦ gaussianRadialProfile r * r ^ 2 - (1 / 2 : ℝ) * gaussianRadialProfile r
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F (F' r) r := by
    intro r _
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x) (-(1 / 2 : ℝ)) r := by
      simpa using (hasDerivAt_id r).const_mul (-(1 / 2 : ℝ))
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2))
        (Real.exp (-r ^ 2) * (-(2 * r))) r := by
      have hsq : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * r)) r := by
        convert (hasDerivAt_pow 2 r).neg using 2
        norm_num
      exact hsq.exp
    convert hd1.mul hd2 using 1
    dsimp only [F', gaussianRadialProfile]
    ring
  have hlim_top : Tendsto F atTop (𝓝 0) := by
    simpa [F, mul_assoc] using tendsto_mul_exp_neg_sq_atTop.const_mul (-(1 / 2 : ℝ))
  have hint0 : IntegrableOn gaussianRadialProfile (Ioi 0) volume := by
    unfold gaussianRadialProfile
    simpa [neg_mul, one_mul] using integrableOn_Ioi_exp_neg_mul_sq_iff.mpr zero_lt_one
  have hint2 : IntegrableOn (fun r : ℝ ↦ gaussianRadialProfile r * r ^ 2) (Ioi 0) volume := by
    have hdom : IntegrableOn (fun r : ℝ ↦ 8 * Real.exp (-r)) (Ioi 0) volume :=
      (integrableOn_exp_neg_Ioi 0).const_mul 8
    refine hdom.mono' (by unfold gaussianRadialProfile; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    unfold gaussianRadialProfile
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg r))]
    have hr2_exp : r ^ 2 ≤ 2 * Real.exp r := by
      have hsum := Real.sum_le_exp_of_nonneg (mem_Ioi.mp hr).le 3
      simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at hsum
      linarith [Real.one_le_exp (mem_Ioi.mp hr).le, (mem_Ioi.mp hr).le]
    have hsq_exp : -r ^ 2 ≤ -2 * r + 1 := by nlinarith [sq_nonneg (r - 1)]
    have hexp1 : Real.exp 1 ≤ 4 := exp_one_le_four
    calc
      Real.exp (-r ^ 2) * r ^ 2 = r ^ 2 * Real.exp (-r ^ 2) := mul_comm _ _
      _ ≤ (2 * Real.exp r) * Real.exp (-2 * r + 1) :=
        mul_le_mul hr2_exp (Real.exp_le_exp.mpr hsq_exp) (Real.exp_pos _).le (by positivity)
      _ = (2 * Real.exp 1) * Real.exp (-r) := by
        rw [mul_assoc, ← Real.exp_add]
        rw [show r + (-2 * r + 1) = 1 + -r by ring, Real.exp_add]
        ring
      _ ≤ 8 * Real.exp (-r) := by gcongr; linarith
  have hintF' : IntegrableOn F' (Ioi 0) volume := hint2.sub (hint0.const_mul _)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hintF' hlim_top
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  have hsub : (∫ r in Ioi (0 : ℝ), F' r) =
      (∫ r in Ioi (0 : ℝ), gaussianRadialProfile r * r ^ 2) -
      (1 / 2 : ℝ) * ∫ r in Ioi (0 : ℝ), gaussianRadialProfile r := by
    dsimp only [F']
    rw [integral_sub hint2 (hint0.const_mul _), integral_const_mul]
  rw [hsub, integral_Ioi_gaussianRadialProfile] at hftc
  linarith

private lemma integral_Ioi_gaussianRadialProfile_mul_cube :
    (∫ r in Ioi (0 : ℝ), gaussianRadialProfile r * r ^ 3) = 1 / 2 := by
  let F : ℝ → ℝ := fun r ↦ -(1 / 2 : ℝ) * (r ^ 2 + 1) * Real.exp (-r ^ 2)
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F (gaussianRadialProfile r * r ^ 3) r := by
    intro r _
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * (x ^ 2 + 1)) (-(1 / 2 : ℝ) * (2 * r)) r := by
      simpa using (((hasDerivAt_pow 2 r).add_const (1 : ℝ)).const_mul (-(1 / 2 : ℝ)))
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2))
        (Real.exp (-r ^ 2) * (-(2 * r))) r := by
      have hsq : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * r)) r := by
        convert (hasDerivAt_pow 2 r).neg using 2
        norm_num
      exact hsq.exp
    convert hd1.mul hd2 using 1
    dsimp only [gaussianRadialProfile]
    ring
  have hlim_top : Tendsto F atTop (𝓝 0) := by
    simpa [F, mul_assoc] using tendsto_cube_exp_neg_sq_atTop.const_mul (-(1 / 2 : ℝ))
  have hint3 : IntegrableOn (fun r : ℝ ↦ gaussianRadialProfile r * r ^ 3) (Ioi 0) volume := by
    have hdom : IntegrableOn (fun r : ℝ ↦ 24 * Real.exp (-r)) (Ioi 0) volume :=
      (integrableOn_exp_neg_Ioi 0).const_mul 24
    refine hdom.mono' (by unfold gaussianRadialProfile; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    unfold gaussianRadialProfile
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (mem_Ioi.mp hr).le 3))]
    have hr3_exp : r ^ 3 ≤ 6 * Real.exp r := by
      have hsum := Real.sum_le_exp_of_nonneg (mem_Ioi.mp hr).le 4
      simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at hsum
      have hf3 : ((3).factorial : ℝ) = 6 := by norm_num
      rw [hf3] at hsum
      linarith [Real.one_le_exp (mem_Ioi.mp hr).le, (mem_Ioi.mp hr).le,
        sq_nonneg r]
    have hsq_exp : -r ^ 2 ≤ -2 * r + 1 := by nlinarith [sq_nonneg (r - 1)]
    have hexp1 : Real.exp 1 ≤ 4 := exp_one_le_four
    calc
      Real.exp (-r ^ 2) * r ^ 3 = r ^ 3 * Real.exp (-r ^ 2) := mul_comm _ _
      _ ≤ (6 * Real.exp r) * Real.exp (-2 * r + 1) :=
        mul_le_mul hr3_exp (Real.exp_le_exp.mpr hsq_exp) (Real.exp_pos _).le (by positivity)
      _ = (6 * Real.exp 1) * Real.exp (-r) := by
        rw [mul_assoc, ← Real.exp_add]
        rw [show r + (-2 * r + 1) = 1 + -r by ring, Real.exp_add]
        ring
      _ ≤ 24 * Real.exp (-r) := by gcongr; linarith
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint3 hlim_top
  have hF0 : F 0 = -(1 / 2 : ℝ) := by simp [F]
  rw [hF0] at hftc
  linarith

end GaussianProfiles

/-! ### Section 3.2: Scaling and Satisfying Assumptions 3.1 -/

section SatisfyingAssumptions

/-- Rescaling characteristic functions $F(\omega) = e^{U_0(\omega)}$, $G(\omega) = e^{V_0(\omega)}$
by $\omega \mapsto \lambda\omega$ gives $\tilde{H}(\omega) = |F(\lambda\omega) G(\lambda\omega)|$
and $|e^{W(\omega)/2} - e^{-W(\omega)/2}| =
|\sqrt{F(\lambda\omega)/G(\lambda\omega)} - \sqrt{G(\lambda\omega)/F(\lambda\omega)}|$
(`Section 3.2`, Eqs. 429 and 434–441). -/
theorem rescaled_charFun_cumulant_identities {d : ℕ}
    (U₀ V₀ : EuclideanSpace ℝ (Fin d) → ℂ) (lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    let U : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ U₀ (lam • ξ)
    let V : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ V₀ (lam • ξ)
    let W : EuclideanSpace ℝ (Fin d) → ℂ := U - V
    let sF : ℂ := Complex.exp (U₀ (lam • ω) / 2)
    let sG : ℂ := Complex.exp (V₀ (lam • ω) / 2)
    (‖Complex.exp ((U ω + V ω) / 2)‖ ^ 2 =
      ‖Complex.exp (U₀ (lam • ω)) * Complex.exp (V₀ (lam • ω))‖) ∧
    (‖Complex.exp (W ω / 2) - Complex.exp (-W ω / 2)‖ = ‖sF / sG - sG / sF‖) := by
  intro U V W sF sG
  refine ⟨?_, ?_⟩
  · rw [sq, ← norm_mul, ← Complex.exp_add]
    have hhalf : (U ω + V ω) / 2 + (U ω + V ω) / 2 = U ω + V ω := by ring
    rw [hhalf, Complex.exp_add]
  · have h1 : Complex.exp (W ω / 2) = sF / sG := by
      dsimp only [W, U, V, sF, sG, Pi.sub_apply]
      rw [← Complex.exp_sub]
      congr 1; ring
    have h2 : Complex.exp (-W ω / 2) = sG / sF := by
      dsimp only [W, U, V, sF, sG, Pi.sub_apply]
      rw [← Complex.exp_sub]
      congr 1; ring
    rw [h1, h2]

/-- Exact envelope and exponential-difference identities for the 1D Gaussian variance perturbation
$Y \sim \mathcal{N}(0, \lambda^2)$, $X \sim \mathcal{N}(0, \lambda^2 + \delta^2)$
(`Section 3.2`, Eqs. 449–453). -/
theorem gaussian1D_envelope_and_expNegW (lam δ r : ℝ) :
    let U : ℝ → ℂ := fun ω ↦ -((1 / 2 : ℂ) * ((lam ^ 2 + δ ^ 2 : ℝ) : ℂ) * (ω : ℂ) ^ 2)
    let V : ℝ → ℂ := fun ω ↦ -((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * (ω : ℂ) ^ 2)
    let W : ℝ → ℂ := U - V
    (‖Complex.exp ((U r + V r) / 2)‖ ^ 2 = Real.exp (-r ^ 2 * (lam ^ 2 + δ ^ 2 / 2))) ∧
    (Complex.exp (-W r) = Complex.exp ((r ^ 2 * δ ^ 2 / 2 : ℝ) : ℂ)) ∧
    (‖Complex.exp (-W r)‖ ≤ Real.exp (r ^ 2 * δ ^ 2)) := by
  intro U V W
  refine ⟨?_, ?_, ?_⟩
  · have harg : (U r + V r) / 2 = ((-r ^ 2 * (lam ^ 2 + δ ^ 2 / 2) / 2 : ℝ) : ℂ) := by
      dsimp only [U, V]; push_cast; ring
    rw [harg, Complex.norm_exp_ofReal, sq, ← Real.exp_add]
    congr 1; ring
  · dsimp only [W, U, V, Pi.sub_apply]
    congr 1; push_cast; ring
  · have harg : -W r = ((r ^ 2 * δ ^ 2 / 2 : ℝ) : ℂ) := by
      dsimp only [W, U, V, Pi.sub_apply]; push_cast; ring
    rw [harg, Complex.norm_exp_ofReal, Real.exp_le_exp]
    have hnn : 0 ≤ r ^ 2 * δ ^ 2 := by positivity
    linarith

/-- Concrete counterexample at $\delta = 3, r = 1$ refuting the minor exponent slip
$\|e^{-W(r)}\| \le e^{r^2 \delta}$ in `Section 3.2` (Eq. 450 of `arXiv:2505.20647v1`):
for $\delta = 3, r = 1$, $e^{-W(1)} = e^{9/2} > e^3$. -/
theorem not_gaussian1D_expNegW_le_exp_mul_delta :
    let δ : ℝ := 3
    let r : ℝ := 1
    ¬ (Real.exp (r ^ 2 * δ ^ 2 / 2) ≤ Real.exp (r ^ 2 * δ)) := by
  intro δ r h
  have hle := Real.exp_le_exp.mp h
  dsimp [δ, r] at hle
  norm_num at hle

/-- Radial integral decay bound for the 1D Gaussian $C^5$ envelope (`Section 3.2`, Eq. 454):
for any $0 < \delta < \lambda$ with $\lambda \ge 2$, setting $b = \delta^2 / \lambda^2 \in (0, 1)$,
$\int_0^\infty e^{-(\lambda^2 + \delta^2/2)r^2} r^3 (1 + (r/\lambda)^5)
e^{(r/\lambda)^2 \delta^2}\,dr \le 1200 \cdot \lambda^{\delta^2 / \lambda^2}$. -/
theorem gaussian1D_envelope_integral_bound {δ lam : ℝ}
    (hδ : 0 < δ) (hδ_lt : δ < lam) (hlam2 : 2 ≤ lam) :
    let b := δ ^ 2 / lam ^ 2
    0 < b ∧ b < 1 ∧
    IntegrableOn (fun r : ℝ ↦
      Real.exp (-r ^ 2 * (lam ^ 2 + δ ^ 2 / 2)) * r ^ 3 *
        (1 + (r / lam) ^ 5) * Real.exp ((r / lam) ^ 2 * δ ^ 2)) (Ioi 0) volume ∧
    (∫ r in Ioi (0 : ℝ),
      Real.exp (-r ^ 2 * (lam ^ 2 + δ ^ 2 / 2)) * r ^ 3 *
        (1 + (r / lam) ^ 5) * Real.exp ((r / lam) ^ 2 * δ ^ 2)) ≤
      1200 * lam ^ (δ ^ 2 / lam ^ 2) := by
  intro b
  have hlam_pos : 0 < lam := by linarith
  have hb_pos : 0 < b := div_pos (sq_pos_of_pos hδ) (sq_pos_of_pos hlam_pos)
  have hb_lt : b < 1 :=
    (div_lt_one (sq_pos_of_pos hlam_pos)).mpr (sq_lt_sq' (by linarith) hδ_lt)
  have hdom_pt : ∀ r : ℝ, 0 < r →
      Real.exp (-r ^ 2 * (lam ^ 2 + δ ^ 2 / 2)) * r ^ 3 *
        (1 + (r / lam) ^ 5) * Real.exp ((r / lam) ^ 2 * δ ^ 2) ≤
      1200 * Real.exp (-r) := by
    intro r hr
    have h1 : r / lam ≤ r := div_le_self hr.le (by linarith)
    have h2 : (r / lam) ^ 5 ≤ r ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
    have hpoly : r ^ 3 * (1 + (r / lam) ^ 5) ≤ r ^ 3 + r ^ 8 := by
      have : r ^ 3 * (1 + (r / lam) ^ 5) ≤ r ^ 3 * (1 + r ^ 5) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith [show r ^ 3 * (1 + r ^ 5) = r ^ 3 + r ^ 8 by ring]
    have hexp_le : -r ^ 2 * (lam ^ 2 + δ ^ 2 / 2) + (r / lam) ^ 2 * δ ^ 2 ≤ -r ^ 2 := by
      have hratio : (r / lam) ^ 2 * δ ^ 2 = r ^ 2 * (δ ^ 2 / lam ^ 2) := by
        rw [div_pow]; ring
      rw [hratio]
      have hcoeff : 1 + δ ^ 2 / lam ^ 2 ≤ lam ^ 2 + δ ^ 2 / 2 := by
        nlinarith [hb_lt.le]
      nlinarith [sq_nonneg r]
    have hr8_half : r ^ 8 ≤ 384 * Real.exp (r ^ 2 / 2) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ r ^ 2 / 2) 5
      have hterm := Finset.single_le_sum (f := fun k ↦ (r ^ 2 / 2) ^ k / (k.factorial : ℝ))
        (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by norm_num : 4 < 5))
      have hf4 : ((4).factorial : ℝ) = 24 := by norm_num
      rw [hf4] at hterm
      have hpow8 : (r ^ 2 / 2) ^ 4 / 24 = r ^ 8 / 384 := by ring
      rw [hpow8] at hterm
      linarith [hterm.trans hsum]
    have hr3_half : r ^ 3 ≤ 8 * Real.exp (r ^ 2 / 2) := by
      by_cases hr1 : r ≤ 1
      · have h3le : r ^ 3 ≤ 1 := pow_le_one₀ hr.le hr1
        have hexp_ge : 1 ≤ Real.exp (r ^ 2 / 2) := Real.one_le_exp (by positivity)
        linarith
      · push Not at hr1
        have h34 : r ^ 3 ≤ r ^ 4 := pow_le_pow_right₀ hr1.le (by norm_num)
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ r ^ 2 / 2) 3
        have hterm := Finset.single_le_sum (f := fun k ↦ (r ^ 2 / 2) ^ k / (k.factorial : ℝ))
          (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by norm_num : 2 < 3))
        have hf2 : ((2).factorial : ℝ) = 2 := by norm_num
        rw [hf2] at hterm
        have hpow4 : (r ^ 2 / 2) ^ 2 / 2 = r ^ 4 / 8 := by ring
        rw [hpow4] at hterm
        linarith [hterm.trans hsum]
    have hr_shift : -r ^ 2 ≤ -(r ^ 2 / 2) + -r + 1 / 2 := by
      nlinarith [sq_nonneg (r - 1)]
    have hexp_half : Real.exp (1 / 2) ≤ 2 := exp_half_le_two
    calc
      Real.exp (-r ^ 2 * (lam ^ 2 + δ ^ 2 / 2)) * r ^ 3 *
          (1 + (r / lam) ^ 5) * Real.exp ((r / lam) ^ 2 * δ ^ 2)
        = (r ^ 3 * (1 + (r / lam) ^ 5)) *
            (Real.exp (-r ^ 2 * (lam ^ 2 + δ ^ 2 / 2)) * Real.exp ((r / lam) ^ 2 * δ ^ 2)) := by
          ring
      _ ≤ (r ^ 3 + r ^ 8) * Real.exp (-r ^ 2) := by
          refine mul_le_mul hpoly ?_ (by positivity) (by positivity)
          rw [← Real.exp_add, Real.exp_le_exp]
          exact hexp_le
      _ ≤ (392 * Real.exp (r ^ 2 / 2)) *
            (Real.exp (-(r ^ 2 / 2)) * Real.exp (-r) * Real.exp (1 / 2)) := by
          refine mul_le_mul (by linarith) ?_ (Real.exp_pos _).le (by positivity)
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          exact hr_shift
      _ = 392 * Real.exp (1 / 2) * Real.exp (-r) := by
          have hcancel : Real.exp (r ^ 2 / 2) * Real.exp (-(r ^ 2 / 2)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          calc
            (392 * Real.exp (r ^ 2 / 2)) *
                (Real.exp (-(r ^ 2 / 2)) * Real.exp (-r) * Real.exp (1 / 2))
              = 392 * (Real.exp (r ^ 2 / 2) * Real.exp (-(r ^ 2 / 2))) *
                  Real.exp (1 / 2) * Real.exp (-r) := by ring
            _ = 392 * Real.exp (1 / 2) * Real.exp (-r) := by rw [hcancel, mul_one]
      _ ≤ 1200 * Real.exp (-r) := by
          have : 392 * Real.exp (1 / 2) ≤ 1200 := by linarith
          exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have hint : IntegrableOn (fun r : ℝ ↦
      Real.exp (-r ^ 2 * (lam ^ 2 + δ ^ 2 / 2)) * r ^ 3 *
        (1 + (r / lam) ^ 5) * Real.exp ((r / lam) ^ 2 * δ ^ 2)) (Ioi 0) volume := by
    refine ((integrableOn_exp_neg_Ioi 0).const_mul 1200).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := (mem_Ioi.mp hr).le
    rw [Real.norm_of_nonneg (by positivity)]
    exact hdom_pt r hr
  refine ⟨hb_pos, hb_lt, hint, ?_⟩
  calc
    (∫ r in Ioi (0 : ℝ),
        Real.exp (-r ^ 2 * (lam ^ 2 + δ ^ 2 / 2)) * r ^ 3 *
          (1 + (r / lam) ^ 5) * Real.exp ((r / lam) ^ 2 * δ ^ 2))
      ≤ ∫ r in Ioi (0 : ℝ), 1200 * Real.exp (-r) :=
        setIntegral_mono_on hint ((integrableOn_exp_neg_Ioi 0).const_mul 1200)
          measurableSet_Ioi fun r hr ↦ hdom_pt r hr
    _ = 1200 := by
        rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
    _ ≤ 1200 * lam ^ b := by
        have hpow_ge : 1 ≤ lam ^ b := Real.one_le_rpow (by linarith) hb_pos.le
        linarith

private lemma iteratedFDeriv_exp_linear_aux {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ)
    (k : ℕ) :
    ∃ M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℂ,
      (∀ v, M v = ∏ m : Fin k, L (v m)) ∧
      (∀ ω, iteratedFDeriv ℝ k (fun x ↦ Complex.exp (L x)) ω = Complex.exp (L ω) • M) := by
  induction k with
  | zero =>
    refine ⟨iteratedFDeriv ℝ 0 (fun x ↦ Complex.exp (L x)) 0, ?_, ?_⟩
    · intro v; simp
    · intro ω
      ext v
      simp
  | succ k ih =>
    rcases ih with ⟨M, hM_val, hM_eq⟩
    have hfd : ∀ z, HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (L x) • M)
        ((Complex.exp (L z) • L.toContinuousLinearMap).smulRight M) z :=
      fun z ↦ (L.hasFDerivAt.cexp).smul_const M
    have hstep : ∀ ω, iteratedFDeriv ℝ (k + 1) (fun x ↦ Complex.exp (L x)) ω =
        Complex.exp (L ω) •
          iteratedFDeriv ℝ (k + 1) (fun x ↦ Complex.exp (L x)) 0 := by
      intro ω
      ext v
      simp only [iteratedFDeriv_succ_apply_left, funext (fun x ↦ hM_eq x),
        (hfd ω).fderiv, (hfd 0).fderiv, map_zero, Complex.exp_zero, one_smul,
        smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
      ring
    refine ⟨iteratedFDeriv ℝ (k + 1) (fun x ↦ Complex.exp (L x)) 0, ?_, hstep⟩
    intro v
    simp only [iteratedFDeriv_succ_apply_left, funext (fun x ↦ hM_eq x),
      (hfd 0).fderiv, map_zero, Complex.exp_zero, one_smul,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      hM_val, Fin.prod_univ_succ, Fin.tail_def]
    rfl

private lemma iteratedFDeriv_exp_linear {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ)
    (k : ℕ) (ω : EuclideanSpace ℝ (Fin d)) (v : Fin k → EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ k (fun x ↦ Complex.exp (L x)) ω v =
      Complex.exp (L ω) * ∏ m : Fin k, L (v m) := by
  rcases iteratedFDeriv_exp_linear_aux L k with ⟨M, hM_val, hM_eq⟩
  rw [hM_eq ω, smul_apply, hM_val v, smul_eq_mul]

private lemma c5BallNorm_exp_linear_le {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ)
    (hre : ∀ ω, (L ω).re = 0)
    (hbasis : ∀ i : Fin d, ‖L (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1) (r : ℝ) :
    c5BallNorm (Complex.exp ∘ L) r ≤ ∑ k ∈ Finset.range 6, (d : ℝ) ^ k := by
  have hpt : ∀ ω, c5PointNorm (Complex.exp ∘ L) ω ≤ ∑ k ∈ Finset.range 6, (d : ℝ) ^ k := by
    intro ω
    rw [c5PointNorm_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc
      ∑ α : Fin k → Fin d,
          ‖iteratedFDeriv ℝ k (Complex.exp ∘ L) ω (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ))‖
        ≤ ∑ _α : Fin k → Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          change ‖iteratedFDeriv ℝ k (fun x ↦ Complex.exp (L x)) ω
            (fun m ↦ EuclideanSpace.single (α m) (1 : ℝ))‖ ≤ 1
          rw [iteratedFDeriv_exp_linear, norm_mul, Complex.norm_exp, hre ω, Real.exp_zero,
            one_mul, norm_prod]
          refine Finset.induction_on (Finset.univ : Finset (Fin k)) (by simp) fun a s ha ih ↦ ?_
          rw [Finset.prod_insert ha]
          calc
            ‖L (EuclideanSpace.single (α a) (1 : ℝ))‖ *
                ∏ x ∈ s, ‖L (EuclideanSpace.single (α x) (1 : ℝ))‖
              ≤ 1 * 1 :=
                mul_le_mul (hbasis (α a)) ih
                  (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (d : ℝ) ^ k := by
          simp [Finset.sum_const]
  rw [c5BallNorm_def]
  by_cases hr_neg : r < 0
  · have hemp : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r = ∅ :=
      Metric.closedBall_eq_empty.mpr hr_neg
    simp only [hemp, image_empty, Real.sSup_empty]
    positivity
  · push Not at hr_neg
    refine csSup_le ⟨c5PointNorm (Complex.exp ∘ L) 0,
      mem_image_of_mem _ (Metric.mem_closedBall_self hr_neg)⟩ ?_
    rintro _ ⟨ω, _, rfl⟩
    exact hpt ω

/-- Continuous $\mathbb{R}$-linear phase functional $\omega \mapsto c \langle v, \omega \rangle$
used to construct shifted Gaussian characteristic-function exponents. -/
noncomputable def shiftPhaseCLM {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (c : ℂ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  (c • Complex.ofRealCLM).comp (innerSL ℝ v)

@[simp]
lemma shiftPhaseCLM_apply {d : ℕ} (v ω : EuclideanSpace ℝ (Fin d)) (c : ℂ) :
    shiftPhaseCLM v c ω = c * (⟪v, ω⟫_ℝ : ℂ) := rfl

/-- Explicit non-vacuity family of shifted isotropic Gaussians
$Y_\lambda \sim \mathcal{N}(0, \lambda^2 I_d)$ and
$X_\lambda \sim \mathcal{N}(e_0, \lambda^2 I_d)$ satisfying all of
`Assumptions 3.1 (i)–(iv)` (`LeadingMomentsAssumptions d` and `IsSphericallySymmetricEnvelope`)
for every dimension $d \ge 2$ (`Section 3.2`). -/
noncomputable def gaussianShiftAssumptions (d : ℕ) (hd : 2 ≤ d) :
    LeadingMomentsAssumptions d where
  hd := by omega
  H := gaussianEnvelope
  hH_nonneg := fun _ ↦ (Real.exp_pos _).le
  hH_meas := by unfold gaussianEnvelope; fun_prop
  lam₀ := 1
  hlam₀ := zero_lt_one
  M_ball := 2 * ∑ k ∈ Finset.range 6, (d : ℝ) ^ k
  hM_ball := by
    have h0 : (1 : ℝ) ≤ ∑ k ∈ Finset.range 6, (d : ℝ) ^ k := by
      have := Finset.single_le_sum (f := fun k ↦ (d : ℝ) ^ k)
        (fun k _ ↦ by positivity) (by decide : (0 : ℕ) ∈ Finset.range 6)
      simpa using this
    linarith
  b := 1 / 2
  hb_pos := by norm_num
  hb_lt := by norm_num
  C_decay :=
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal *
      (∑ k ∈ Finset.range 6, (d : ℝ) ^ k) + 1
  hC_decay := by
    have h1 : 0 ≤ ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal *
        (∑ k ∈ Finset.range 6, (d : ℝ) ^ k) :=
      mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
    linarith
  μ := fun lam ↦
    multivariateGaussian (EuclideanSpace.single (ι := Fin d) ⟨0, Nat.zero_lt_of_lt hd⟩ (1 : ℝ))
      ((lam ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  ν := fun lam ↦
    multivariateGaussian 0 ((lam ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  U := fun lam ω ↦
    shiftPhaseCLM
      (EuclideanSpace.single (ι := Fin d) ⟨0, Nat.zero_lt_of_lt hd⟩ (1 : ℝ)) Complex.I ω -
      ((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ω‖ ^ 2 : ℝ) : ℂ))
  V := fun lam ω ↦
    -((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ω‖ ^ 2 : ℝ) : ℂ))
  B := fun _ _ ↦ 2 * ∑ k ∈ Finset.range 6, (d : ℝ) ^ k
  hμ_prob := fun _ _ ↦ inferInstance
  hν_prob := fun _ _ ↦ inferInstance
  hμ_mom3 := fun lam _ ↦ by
    have hmem : MemLp id 3
        (multivariateGaussian
          (EuclideanSpace.single (ι := Fin d) ⟨0, Nat.zero_lt_of_lt hd⟩ (1 : ℝ))
          ((lam ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
      IsGaussian.memLp_id _ 3 (by simp)
    simpa using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
  hν_mom3 := fun lam _ ↦ by
    have hmem : MemLp id 3
        (multivariateGaussian 0 ((lam ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
      IsGaussian.memLp_id _ 3 (by simp)
    simpa using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
  hU_cd := fun lam _ ↦ by
    have h1 : ContDiff ℝ 5
        (shiftPhaseCLM
          (EuclideanSpace.single (ι := Fin d) ⟨0, Nat.zero_lt_of_lt hd⟩ (1 : ℝ)) Complex.I) :=
      ContinuousLinearMap.contDiff _
    have h2 : ContDiff ℝ 5 (fun ω : EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ω‖ ^ 2 : ℝ) : ℂ)) := by
      have hn : ContDiff ℝ 5 (fun ω : EuclideanSpace ℝ (Fin d) ↦ ‖ω‖ ^ 2) :=
        contDiff_norm_sq ℝ
      exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hn)
    exact h1.sub h2
  hV_cd := fun lam _ ↦ by
    have hn : ContDiff ℝ 5 (fun ω : EuclideanSpace ℝ (Fin d) ↦ ‖ω‖ ^ 2) :=
      contDiff_norm_sq ℝ
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hn)).neg
  hU_zero := fun lam _ ↦ by simp
  hV_zero := fun lam _ ↦ by simp
  hμ_char := fun lam _ ξ ↦ by
    have hpsd : ((lam ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sq_nonneg lam)
    rw [charFun_multivariateGaussian hpsd ξ]
    congr 1
    have hinner : ξ.ofLp ⬝ᵥ ξ.ofLp = ‖ξ‖ ^ 2 := by
      have h1 := EuclideanSpace.inner_eq_star_dotProduct ξ ξ
      simp only [star_trivial, real_inner_self_eq_norm_sq] at h1
      exact h1.symm
    have hquad : ξ.ofLp ⬝ᵥ ((lam ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ.ofLp =
        lam ^ 2 * ‖ξ‖ ^ 2 := by
      simp only [Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul, hinner]
    rw [hquad]
    simp only [shiftPhaseCLM_apply]
    rw [real_inner_comm ξ]
    push_cast; ring
  hν_char := fun lam _ ξ ↦ by
    have hpsd : ((lam ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sq_nonneg lam)
    rw [charFun_multivariateGaussian hpsd ξ]
    congr 1
    have hinner : ξ.ofLp ⬝ᵥ ξ.ofLp = ‖ξ‖ ^ 2 := by
      have h1 := EuclideanSpace.inner_eq_star_dotProduct ξ ξ
      simp only [star_trivial, real_inner_self_eq_norm_sq] at h1
      exact h1.symm
    have hquad : ξ.ofLp ⬝ᵥ ((lam ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ.ofLp =
        lam ^ 2 * ‖ξ‖ ^ 2 := by
      simp only [Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul, hinner]
    rw [hquad]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    push_cast; ring
  hH_scale := fun lam _ ξ ↦ by
    let e₀ := EuclideanSpace.single (ι := Fin d) ⟨0, Nat.zero_lt_of_lt hd⟩ (1 : ℝ)
    have harg : (shiftPhaseCLM e₀ Complex.I ξ -
          ((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) +
          -((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) / 2 =
        ((-‖lam • ξ‖ ^ 2 / 2 : ℝ) : ℂ) +
          (((⟪e₀, ξ⟫_ℝ / 2 : ℝ) : ℂ) * Complex.I) := by
      simp only [shiftPhaseCLM_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      push_cast; ring
    rw [harg, Complex.norm_exp, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    simp only [mul_zero, zero_mul, sub_self, add_zero, sq, ← Real.exp_add]
    unfold gaussianEnvelope
    congr 1; ring
  hW_ball := fun lam _ ↦ by
    let e₀ := EuclideanSpace.single (ι := Fin d) ⟨0, Nat.zero_lt_of_lt hd⟩ (1 : ℝ)
    have hdiff : (fun ξ ↦
        (shiftPhaseCLM e₀ Complex.I ξ -
          ((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) -
        (-((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))) =
        shiftPhaseCLM e₀ Complex.I := by
      ext ξ; ring
    have hndiff : -(fun ξ ↦
        (shiftPhaseCLM e₀ Complex.I ξ -
          ((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) -
        (-((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))) =
        shiftPhaseCLM e₀ (-Complex.I) := by
      ext ξ; simp [shiftPhaseCLM_apply]
    have he₀_norm : ‖e₀‖ = 1 := by
      simp [e₀, PiLp.norm_single]
    have hb1 : ∀ i : Fin d,
        ‖shiftPhaseCLM e₀ Complex.I (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 := by
      intro i
      simp only [shiftPhaseCLM_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      calc
        |⟪e₀, EuclideanSpace.single i (1 : ℝ)⟫_ℝ| ≤ ‖e₀‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          abs_real_inner_le_norm _ _
        _ = 1 := by simp [he₀_norm, PiLp.norm_single]
    have hb2 : ∀ i : Fin d,
        ‖shiftPhaseCLM e₀ (-Complex.I) (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 := by
      intro i
      simp only [shiftPhaseCLM_apply, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      calc
        |⟪e₀, EuclideanSpace.single i (1 : ℝ)⟫_ℝ| ≤ ‖e₀‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          abs_real_inner_le_norm _ _
        _ = 1 := by simp [he₀_norm, PiLp.norm_single]
    have h1 := c5BallNorm_exp_linear_le (shiftPhaseCLM e₀ Complex.I)
      (fun ω ↦ by simp [shiftPhaseCLM_apply]) hb1 1
    have h2 := c5BallNorm_exp_linear_le (shiftPhaseCLM e₀ (-Complex.I))
      (fun ω ↦ by simp [shiftPhaseCLM_apply]) hb2 1
    have hc1 : Complex.exp ∘
        ((fun ξ ↦ shiftPhaseCLM e₀ Complex.I ξ -
            ((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) -
          fun ξ ↦ -((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) =
        Complex.exp ∘ shiftPhaseCLM e₀ Complex.I := congrArg (Complex.exp ∘ ·) hdiff
    have hc2 : Complex.exp ∘
        (-((fun ξ ↦ shiftPhaseCLM e₀ Complex.I ξ -
            ((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) -
          fun ξ ↦ -((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))) =
        Complex.exp ∘ shiftPhaseCLM e₀ (-Complex.I) := congrArg (Complex.exp ∘ ·) hndiff
    rw [hc1, hc2]
    linarith
  hW_bound := fun lam _ r _ ↦ by
    let e₀ := EuclideanSpace.single (ι := Fin d) ⟨0, Nat.zero_lt_of_lt hd⟩ (1 : ℝ)
    have hdiff : (fun ξ ↦
        (shiftPhaseCLM e₀ Complex.I ξ -
          ((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) -
        (-((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))) =
        shiftPhaseCLM e₀ Complex.I := by
      ext ξ; ring
    have hndiff : -(fun ξ ↦
        (shiftPhaseCLM e₀ Complex.I ξ -
          ((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) -
        (-((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))) =
        shiftPhaseCLM e₀ (-Complex.I) := by
      ext ξ; simp [shiftPhaseCLM_apply]
    have he₀_norm : ‖e₀‖ = 1 := by
      simp [e₀, PiLp.norm_single]
    have hb1 : ∀ i : Fin d,
        ‖shiftPhaseCLM e₀ Complex.I (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 := by
      intro i
      simp only [shiftPhaseCLM_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      calc
        |⟪e₀, EuclideanSpace.single i (1 : ℝ)⟫_ℝ| ≤ ‖e₀‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          abs_real_inner_le_norm _ _
        _ = 1 := by simp [he₀_norm, PiLp.norm_single]
    have hb2 : ∀ i : Fin d,
        ‖shiftPhaseCLM e₀ (-Complex.I) (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 := by
      intro i
      simp only [shiftPhaseCLM_apply, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      calc
        |⟪e₀, EuclideanSpace.single i (1 : ℝ)⟫_ℝ| ≤ ‖e₀‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          abs_real_inner_le_norm _ _
        _ = 1 := by simp [he₀_norm, PiLp.norm_single]
    have h1 := c5BallNorm_exp_linear_le (shiftPhaseCLM e₀ Complex.I)
      (fun ω ↦ by simp [shiftPhaseCLM_apply]) hb1 r
    have h2 := c5BallNorm_exp_linear_le (shiftPhaseCLM e₀ (-Complex.I))
      (fun ω ↦ by simp [shiftPhaseCLM_apply]) hb2 r
    have hc1 : Complex.exp ∘
        ((fun ξ ↦ shiftPhaseCLM e₀ Complex.I ξ -
            ((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) -
          fun ξ ↦ -((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) =
        Complex.exp ∘ shiftPhaseCLM e₀ Complex.I := congrArg (Complex.exp ∘ ·) hdiff
    have hc2 : Complex.exp ∘
        (-((fun ξ ↦ shiftPhaseCLM e₀ Complex.I ξ -
            ((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))) -
          fun ξ ↦ -((1 / 2 : ℂ) * ((lam ^ 2 : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)))) =
        Complex.exp ∘ shiftPhaseCLM e₀ (-Complex.I) := congrArg (Complex.exp ∘ ·) hndiff
    rw [hc1, hc2]
    linarith
  hB_int := fun _ _ ↦ by
    let M0 : ℝ := 2 * ∑ k ∈ Finset.range 6, (d : ℝ) ^ k
    have hrad : Integrable (fun r : Ioi (0 : ℝ) ↦
        gaussianRadialProfile (r : ℝ) * (r : ℝ) ^ 3 * M0) (Measure.volumeIoiPow 0) := by
      have hint3 : IntegrableOn (fun r : ℝ ↦ gaussianRadialProfile r * r ^ 3 * M0)
          (Ioi 0) volume := by
        have hdom : IntegrableOn (fun r : ℝ ↦ 24 * Real.exp (-r)) (Ioi 0) volume :=
          (integrableOn_exp_neg_Ioi 0).const_mul 24
        have hbase : IntegrableOn (fun r : ℝ ↦ gaussianRadialProfile r * r ^ 3)
            (Ioi 0) volume := by
          refine hdom.mono' (by unfold gaussianRadialProfile; fun_prop) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          unfold gaussianRadialProfile
          rw [Real.norm_of_nonneg
            (mul_nonneg (Real.exp_pos _).le (pow_nonneg (mem_Ioi.mp hr).le 3))]
          have hr3_exp : r ^ 3 ≤ 6 * Real.exp r := by
            have hsum := Real.sum_le_exp_of_nonneg (mem_Ioi.mp hr).le 4
            simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
              Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at hsum
            have hf3 : ((3).factorial : ℝ) = 6 := by norm_num
            rw [hf3] at hsum
            linarith [Real.one_le_exp (mem_Ioi.mp hr).le, (mem_Ioi.mp hr).le, sq_nonneg r]
          have hsq_exp : -r ^ 2 ≤ -2 * r + 1 := by nlinarith [sq_nonneg (r - 1)]
          have hexp_half : Real.exp (1 / 2) ≤ 2 := by
            have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
              linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
            have h2 : Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            nlinarith [Real.exp_pos (1 / 2)]
          have hexp1 : Real.exp 1 ≤ 4 := by
            have h1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
              rw [← Real.exp_add]; congr 1; norm_num
            nlinarith [Real.exp_pos (1 / 2)]
          calc
            Real.exp (-r ^ 2) * r ^ 3 = r ^ 3 * Real.exp (-r ^ 2) := mul_comm _ _
            _ ≤ (6 * Real.exp r) * Real.exp (-2 * r + 1) :=
              mul_le_mul hr3_exp (Real.exp_le_exp.mpr hsq_exp) (Real.exp_pos _).le (by positivity)
            _ = (6 * Real.exp 1) * Real.exp (-r) := by
              rw [mul_assoc, ← Real.exp_add]
              rw [show r + (-2 * r + 1) = 1 + -r by ring, Real.exp_add]
              ring
            _ ≤ 24 * Real.exp (-r) := by gcongr; linarith
        exact hbase.mul_const M0
      refine ⟨by unfold gaussianRadialProfile; fun_prop, ?_⟩
      have hfin : (∫⁻ r : ℝ in Ioi 0, ‖gaussianRadialProfile r * r ^ 3 * M0‖ₑ) < ∞ := hint3.2
      rw [hasFiniteIntegral_def,
        TauCeti.lintegral_volumeIoiPow 0 (fun r : ℝ ↦ ‖gaussianRadialProfile r * r ^ 3 * M0‖ₑ)]
      simp only [pow_zero, ENNReal.ofReal_one, one_mul]
      exact hfin
    have hprod := hrad.comp_snd (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere)
    refine hprod.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    have hp1 : ‖(p.1 : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.2
    simp only [gaussianEnvelope, gaussianRadialProfile, norm_smul,
      Real.norm_of_nonneg (mem_Ioi.mp p.2.2).le, hp1, mul_one, M0]
  hB_decay := fun lam hlam ↦ by
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
    let M0 : ℝ := 2 * ∑ k ∈ Finset.range 6, (d : ℝ) ^ k
    have hM0_nn : 0 ≤ M0 := by
      dsimp [M0]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hray : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ r in Ioi (0 : ℝ),
          gaussianEnvelope (r • (θ : EuclideanSpace ℝ (Fin d))) * r ^ 3 * M0) =
        (1 / 2 : ℝ) * M0 := by
      intro θ
      have hθ : ‖(θ : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      have heq : EqOn
          (fun r : ℝ ↦ gaussianEnvelope (r • (θ : EuclideanSpace ℝ (Fin d))) * r ^ 3 * M0)
          (fun r : ℝ ↦ (gaussianRadialProfile r * r ^ 3) * M0) (Ioi 0) := by
        intro r hr
        simp only [gaussianEnvelope, gaussianRadialProfile, norm_smul,
          Real.norm_of_nonneg (mem_Ioi.mp hr).le, hθ, mul_one]
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_mul_const,
        integral_Ioi_gaussianRadialProfile_mul_cube]
    have hint_eq :
        (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ∫ r in Ioi (0 : ℝ),
            gaussianEnvelope (r • (θ : EuclideanSpace ℝ (Fin d))) * r ^ 3 * M0) =
        fun _ ↦ (1 / 2 : ℝ) * M0 := funext hray
    rw [hint_eq, integral_const, Measure.real, smul_eq_mul]
    have hconst_le :
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal *
          ((1 / 2 : ℝ) * M0) ≤
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal *
          (∑ k ∈ Finset.range 6, (d : ℝ) ^ k) + 1 := by
      have hvol_nn : 0 ≤ ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal :=
        ENNReal.toReal_nonneg
      have hhalf : (1 / 2 : ℝ) * M0 = ∑ k ∈ Finset.range 6, (d : ℝ) ^ k := by dsimp [M0]; ring
      rw [hhalf]
      linarith
    have hpow_le : lam ^ (4 - (1 / 2 : ℝ)) ≤ lam ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast lam 4]
      exact Real.rpow_le_rpow_of_exponent_le hlam (by norm_num)
    calc
      (1 / lam ^ 4) *
          (((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal *
            ((1 / 2 : ℝ) * M0))
        ≤ (1 / lam ^ 4) *
            (((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal *
              (∑ k ∈ Finset.range 6, (d : ℝ) ^ k) + 1) := by gcongr
      _ = (((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal *
              (∑ k ∈ Finset.range 6, (d : ℝ) ^ k) + 1) / lam ^ (4 : ℕ) := by ring
      _ ≤ (((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal *
              (∑ k ∈ Finset.range 6, (d : ℝ) ^ k) + 1) / lam ^ (4 - (1 / 2 : ℝ)) := by
        have hnum_nn :
            0 ≤ ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal *
              (∑ k ∈ Finset.range 6, (d : ℝ) ^ k) + 1 := by
          have : 0 ≤ ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ).toReal *
              (∑ k ∈ Finset.range 6, (d : ℝ) ^ k) :=
            mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
          linarith
        exact div_le_div_of_nonneg_left hnum_nn (Real.rpow_pos_of_pos hlam_pos _) hpow_le

/-- Non-vacuity theorem for `LeadingMomentsAssumptions` and `IsSphericallySymmetricEnvelope`:
for every $d \ge 2$, `gaussianShiftAssumptions d hd` satisfies `IsSphericallySymmetricEnvelope`
with `gaussianRadialProfile` and has nonzero mean shift `meanDiff = e₀` (`μ lam ≠ ν lam`)
for every $\lambda \ge 1$. -/
theorem gaussianShift_leadingMomentsAssumptions (d : ℕ) (hd : 2 ≤ d) :
    IsSphericallySymmetricEnvelope (gaussianShiftAssumptions d hd).H gaussianRadialProfile ∧
    ∀ lam, 1 ≤ lam →
      meanDiff ((gaussianShiftAssumptions d hd).μ lam) ((gaussianShiftAssumptions d hd).ν lam) =
        EuclideanSpace.single (ι := Fin d) ⟨0, Nat.zero_lt_of_lt hd⟩ (1 : ℝ) ∧
      (gaussianShiftAssumptions d hd).μ lam ≠ (gaussianShiftAssumptions d hd).ν lam := by
  refine ⟨gaussianEnvelope_isSphericallySymmetric, fun lam _ ↦ ?_⟩
  have hmean :
      meanDiff ((gaussianShiftAssumptions d hd).μ lam) ((gaussianShiftAssumptions d hd).ν lam) =
        EuclideanSpace.single (ι := Fin d) ⟨0, Nat.zero_lt_of_lt hd⟩ (1 : ℝ) := by
    dsimp only [gaussianShiftAssumptions]
    have hμ1 : Integrable id
        (multivariateGaussian
          (EuclideanSpace.single (ι := Fin d) ⟨0, Nat.zero_lt_of_lt hd⟩ (1 : ℝ))
          ((lam ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
      IsGaussian.integrable_id
    have hν1 : Integrable id
        (multivariateGaussian 0 ((lam ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
      IsGaussian.integrable_id
    rw [meanDiff_eq_integral_sub hμ1 hν1, integral_id_multivariateGaussian,
      integral_id_multivariateGaussian, sub_zero]
  refine ⟨hmean, fun heq ↦ ?_⟩
  have h0 :
      meanDiff ((gaussianShiftAssumptions d hd).μ lam)
        ((gaussianShiftAssumptions d hd).ν lam) = 0 := by
    rw [heq, meanDiff_self]
  rw [hmean] at h0
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, Nat.zero_lt_of_lt hd⟩) h0
  simp at h1

end SatisfyingAssumptions

/-! ### Section 3.3.1: Multivariate Gaussians and the $M$-Dependent Case Revisited -/

section MultivariateGaussians

/-- Characteristic-function envelope scaling for multivariate Gaussians
$Y \sim \mathcal{N}(0, \lambda^2 I - \Delta/2)$ and
$X \sim \mathcal{N}(\mu, \lambda^2 I + \Delta/2)$:
$\|F(\omega)\|\,\|G(\omega)\| = e^{-\|\lambda\omega\|^2} = H(\lambda\omega)$
(`Section 3.3.1`, Eqs. 475–480). -/
theorem multivariateNormal_envelope_scaling {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) (Δ : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (hX : (lam ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) + (1 / 2 : ℝ) • Δ).PosSemidef)
    (hY : (lam ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) - (1 / 2 : ℝ) • Δ).PosSemidef)
    (ω : EuclideanSpace ℝ (Fin d)) :
    ‖charFun (multivariateGaussian μ (lam ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) + (1 / 2 : ℝ) • Δ))
        ω‖ *
      ‖charFun (multivariateGaussian 0 (lam ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) - (1 / 2 : ℝ) • Δ))
        ω‖ =
      gaussianEnvelope (lam • ω) := by
  rw [charFun_multivariateGaussian hX ω, charFun_multivariateGaussian hY ω,
    Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
  unfold gaussianEnvelope
  congr 1
  have hinner : ω.ofLp ⬝ᵥ ω.ofLp = ‖ω‖ ^ 2 := by
    have h1 := EuclideanSpace.inner_eq_star_dotProduct ω ω
    simp only [star_trivial, real_inner_self_eq_norm_sq] at h1
    exact h1.symm
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_self, zero_sub, inner_zero_right, Complex.ofReal_zero,
    Complex.div_ofNat_re, Complex.neg_re, Matrix.add_mulVec, Matrix.sub_mulVec,
    dotProduct_add, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec,
    smul_eq_mul, hinner, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma multivariateGaussian_map_reflect_eq {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {SigmaM : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : SigmaM.PosSemidef) :
    (multivariateGaussian μ SigmaM).map (fun x ↦ μ - (x - μ)) =
      multivariateGaussian μ SigmaM := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ μ - (x - μ)) := by fun_prop
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop),
    charFun_multivariateGaussian hSigma t]
  have hrefl :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (⟪μ - (x - μ), t⟫_ℝ * Complex.I)) =
      fun x ↦ Complex.exp (((2 * ⟪t, μ⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (⟪x, -t⟫_ℝ * Complex.I) := by
    ext x
    rw [← Complex.exp_add]
    congr 1
    have hinner : ⟪μ - (x - μ), t⟫_ℝ = 2 * ⟪t, μ⟫_ℝ + ⟪x, -t⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left, inner_neg_right, real_inner_comm μ t]
      ring
    rw [hinner]
    push_cast; ring
  rw [hrefl, integral_const_mul, ← charFun_apply, charFun_multivariateGaussian hSigma (-t),
    ← Complex.exp_add]
  congr 1
  simp only [inner_neg_left, WithLp.ofLp_neg, neg_dotProduct, Matrix.mulVec_neg,
    dotProduct_neg, neg_neg, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Mean difference, covariance difference, and vanishing third central moment tensor
$\beta \equiv 0$ for multivariate Gaussians $Y \sim \mathcal{N}(0, \Sigma_Y)$ and
$X \sim \mathcal{N}(\mu, \Sigma_X)$ (`Section 3.3.1`, Eq. 487). -/
theorem multivariateNormal_moments_and_symm {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {SigmaX SigmaY : Matrix (Fin d) (Fin d) ℝ}
    (hSigmaX : SigmaX.PosSemidef) (hSigmaY : SigmaY.PosSemidef) :
    meanDiff (multivariateGaussian μ SigmaX) (multivariateGaussian 0 SigmaY) = μ ∧
    covDiff (multivariateGaussian μ SigmaX) (multivariateGaussian 0 SigmaY) = SigmaX - SigmaY ∧
    skewDiff (multivariateGaussian μ SigmaX) (multivariateGaussian 0 SigmaY) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hμ1 : Integrable id (multivariateGaussian μ SigmaX) := IsGaussian.integrable_id
    have hν1 : Integrable id (multivariateGaussian 0 SigmaY) := IsGaussian.integrable_id
    rw [meanDiff_eq_integral_sub hμ1 hν1, integral_id_multivariateGaussian,
      integral_id_multivariateGaussian, sub_zero]
  · ext m n
    rw [covDiff_apply, covariance_eval_multivariateGaussian hSigmaX m n,
      covariance_eval_multivariateGaussian hSigmaY m n, Matrix.sub_apply]
  · have hμ1 : Integrable id (multivariateGaussian μ SigmaX) := IsGaussian.integrable_id
    have hν1 : Integrable id (multivariateGaussian 0 SigmaY) := IsGaussian.integrable_id
    have hsymX : Measure.map (fun x ↦ (2 : ℝ) • ∫ z, z ∂(multivariateGaussian μ SigmaX) - x)
        (multivariateGaussian μ SigmaX) = multivariateGaussian μ SigmaX := by
      have hrefl_fn : (fun x : EuclideanSpace ℝ (Fin d) ↦
          (2 : ℝ) • ∫ z, z ∂(multivariateGaussian μ SigmaX) - x) =
          fun x ↦ μ - (x - μ) := by
        ext x
        rw [integral_id_multivariateGaussian, two_smul ℝ]
        abel
      rw [hrefl_fn]
      exact multivariateGaussian_map_reflect_eq μ hSigmaX
    have hsymY : Measure.map (fun y ↦ (2 : ℝ) • ∫ z, z ∂(multivariateGaussian 0 SigmaY) - y)
        (multivariateGaussian 0 SigmaY) = multivariateGaussian 0 SigmaY := by
      have hrefl_fn : (fun y : EuclideanSpace ℝ (Fin d) ↦
          (2 : ℝ) • ∫ z, z ∂(multivariateGaussian 0 SigmaY) - y) =
          fun y ↦ (0 : EuclideanSpace ℝ (Fin d)) - (y - 0) := by
        ext y
        rw [integral_id_multivariateGaussian, two_smul ℝ]
        abel
      rw [hrefl_fn]
      exact multivariateGaussian_map_reflect_eq (0 : EuclideanSpace ℝ (Fin d)) hSigmaY
    ext m n l
    exact skewDiff_eq_zero_of_symm
      (μ := multivariateGaussian μ SigmaX) (ν := multivariateGaussian 0 SigmaY)
      hμ1 hν1 hsymX hsymY m n l

/-- Leading-order asymptotic energy distance approximation for multivariate Gaussians
(`Section 3.3.1`, `\eqref{align:multivariate-normal-leading-moments}`):
$\frac{1}{\lambda}\frac{1}{\sqrt{8d}}\|\mu\|^2 +
\frac{1}{\lambda^3}\frac{1}{8d\sqrt{8d}}[2\|\Delta\|_F^2 + \mathrm{Trace}(\Delta)^2
- \|\mu\|^4]$. -/
noncomputable def multivariateNormalLeadingApprox (d : ℕ)
    (μ : EuclideanSpace ℝ (Fin d)) (Δ : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) : ℝ :=
  (1 / lam) * (1 / Real.sqrt (8 * (d : ℝ))) * ‖μ‖ ^ 2 +
  (1 / lam ^ 3) * (1 / (8 * (d : ℝ))) * (1 / Real.sqrt (8 * (d : ℝ))) *
    (2 * frobeniusNormSq Δ + (Matrix.trace Δ) ^ 2 - ‖μ‖ ^ 4)

/-- Exact specialization of `leadingMomentsAsymptoticApprox` to the Gaussian radial profile
$h(r) = e^{-r^2}$ and vanishing skewness $\kappa = 0$
(`Section 3.3.1`, `\eqref{align:multivariate-normal-leading-moments}`). -/
theorem leadingMomentsAsymptoticApprox_gaussian_eq {d : ℕ} (hd : 1 ≤ d)
    (μ : EuclideanSpace ℝ (Fin d)) (Δ : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) :
    leadingMomentsAsymptoticApprox d gaussianRadialProfile μ Δ 0 lam =
      multivariateNormalLeadingApprox d μ Δ lam := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hskew0 : skewMeanAlignment (0 : Fin d → Fin d → Fin d → ℝ) μ = 0 := by
    rw [skewMeanAlignment_def]
    simp
  rw [leadingMomentsAsymptoticApprox_def, multivariateNormalLeadingApprox,
    integral_Ioi_gaussianRadialProfile, integral_Ioi_gaussianRadialProfile_mul_sq, hskew0]
  have hsqrt_rel : Real.sqrt (8 * (d : ℝ)) = 2 * Real.sqrt ((d : ℝ) * 2) := by
    have h8 : (8 : ℝ) * (d : ℝ) = 4 * ((d : ℝ) * 2) := by ring
    rw [h8, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsqrt_dpi : Real.sqrt ((d : ℝ) * (2 * Real.pi)) =
      Real.sqrt ((d : ℝ) * 2) * Real.sqrt Real.pi := by
    rw [show (d : ℝ) * (2 * Real.pi) = ((d : ℝ) * 2) * Real.pi by ring,
      Real.sqrt_mul (by positivity)]
  have hs1 : Real.sqrt ((d : ℝ) * 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  rw [hsqrt_rel, hsqrt_dpi]
  field_simp [hd_pos.ne', hs1, hs2]
  ring

/-- Constant mean vector $\mu = (\mu_1, \dots, \mu_1) \in \mathbb{R}^d$ (`Section 3.3.1`). -/
noncomputable def constMeanVec (d : ℕ) (μ₁ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ : Fin d ↦ μ₁)

/-- Banded Toeplitz covariance difference $\Delta \in \mathbb{R}^{d \times d}$ with $\delta^2$ on
the main diagonal and $\rho^2$ on the $M$ sub- and super-diagonals (`Section 3.3.1`). -/
def bandedToeplitzCov (d M : ℕ) (δ ρ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j : Fin d ↦
    if i = j then δ ^ 2
    else if Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ M then ρ ^ 2
    else 0

/-- Squared norm $\|\mu\|^2 = d \mu_1^2$ of the constant mean vector
(`Section 3.3.1`, Eq. 505). -/
theorem norm_constMeanVec_sq (d : ℕ) (μ₁ : ℝ) :
    ‖constMeanVec d μ₁‖ ^ 2 = (d : ℝ) * μ₁ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [constMeanVec, Real.norm_eq_abs, sq_abs]

/-- Trace $\mathrm{Trace}(\Delta) = d \delta^2$ of `bandedToeplitzCov`
(`Section 3.3.1`, Eq. 506). -/
theorem trace_bandedToeplitzCov (d M : ℕ) (δ ρ : ℝ) :
    Matrix.trace (bandedToeplitzCov d M δ ρ) = (d : ℝ) * δ ^ 2 := by
  simp [Matrix.trace, Matrix.diag, bandedToeplitzCov]

/-- Exact Frobenius norm squared of `bandedToeplitzCov d M δ ρ` for $M < d$:
$\|\Delta\|_F^2 = d\delta^4 + \left(\sum_{k=1}^M 2(d - k)\right)\rho^4$
(`Section 3.3.1`, Eq. 508). -/
theorem frobeniusNormSq_bandedToeplitzCov_of_gt {d M : ℕ} (hMd : M < d) (δ ρ : ℝ) :
    frobeniusNormSq (bandedToeplitzCov d M δ ρ) =
      (d : ℝ) * δ ^ 4 + (∑ k ∈ Finset.Icc 1 M, 2 * ((d : ℝ) - (k : ℝ))) * ρ ^ 4 := by
  rw [frobeniusNormSq_def]
  have hdiag_split :
      (∑ i : Fin d, ∑ j : Fin d, (bandedToeplitzCov d M δ ρ i j) ^ 2) =
      (∑ i : Fin d, (bandedToeplitzCov d M δ ρ i i) ^ 2) +
      ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (bandedToeplitzCov d M δ ρ i j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [hdiag_split]
  have hdiag_val : (∑ i : Fin d, (bandedToeplitzCov d M δ ρ i i) ^ 2) = (d : ℝ) * δ ^ 4 := by
    simp only [bandedToeplitzCov, Matrix.of_apply, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hdiag_val]
  congr 1
  -- Partition off-diagonal pairs `(i, j)` with `j ≠ i` by distance `k = Int.natAbs (i - j)`
  have hoff_eq :
      (∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, (bandedToeplitzCov d M δ ρ i j) ^ 2) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d ↦
          1 ≤ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ∧
          Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≤ M), ρ ^ 4 := by
    rw [Finset.sum_sigma']
    let S_off : Finset (Fin d × Fin d) :=
      (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d ↦ p.1 ≠ p.2)
    have hsigma :
        (∑ x ∈ Finset.univ.sigma (fun i : Fin d ↦ Finset.univ.erase i),
          (bandedToeplitzCov d M δ ρ x.1 x.2) ^ 2) =
        ∑ p ∈ S_off, (bandedToeplitzCov d M δ ρ p.1 p.2) ^ 2 := by
      refine Finset.sum_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hx
        simp only [S_off, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact hx.1.symm
      · intro x₁ _ x₂ _ h
        cases x₁; cases x₂
        simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq] at h ⊢
        exact h
      · intro p hp
        simp only [S_off, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        refine ⟨⟨p.1, p.2⟩, ?_, rfl⟩
        simp [hp.symm]
      · intro _ _; rfl
    rw [hsigma]
    have hfilter_split :
        (∑ p ∈ S_off, (bandedToeplitzCov d M δ ρ p.1 p.2) ^ 2) =
        ∑ p ∈ S_off.filter (fun p : Fin d × Fin d ↦
          Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≤ M), (bandedToeplitzCov d M δ ρ p.1 p.2) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not S_off
        (fun p : Fin d × Fin d ↦ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≤ M)]
      have hzero :
          (∑ p ∈ S_off.filter (fun p : Fin d × Fin d ↦
              ¬ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≤ M),
            (bandedToeplitzCov d M δ ρ p.1 p.2) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        simp only [S_off, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        simp [bandedToeplitzCov, hp.1, hp.2]
      linarith
    rw [hfilter_split]
    have hset_eq :
        S_off.filter (fun p : Fin d × Fin d ↦ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≤ M) =
        (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin d × Fin d ↦
          1 ≤ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ∧
          Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≤ M) := by
      ext p
      simp only [S_off, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hle⟩
        have habs_ne : Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≠ 0 := by
          intro h0
          have : (p.1 : ℤ) = (p.2 : ℤ) := sub_eq_zero.mp (Int.natAbs_eq_zero.mp h0)
          exact hne (Fin.ext (Int.ofNat_inj.mp this))
        exact ⟨by omega, hle⟩
      · rintro ⟨hge1, hle⟩
        refine ⟨fun heq ↦ ?_, hle⟩
        rw [heq] at hge1
        simp at hge1
    rw [hset_eq]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    have hne : p.1 ≠ p.2 := fun heq ↦ by
      rw [heq, sub_self, Int.natAbs_zero] at hp
      exact Nat.not_succ_le_zero 0 hp.1
    simp only [bandedToeplitzCov, Matrix.of_apply, hne, ↓reduceIte, hp.2]
    ring
  rw [hoff_eq, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- Group by `k = Int.natAbs (p.1 - p.2) ∈ Finset.Icc 1 M`
  let distFn : Fin d × Fin d → ℕ := fun p ↦ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))
  have hmap : ∀ p ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin d × Fin d ↦ 1 ≤ distFn p ∧ distFn p ≤ M), distFn p ∈ Finset.Icc 1 M := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_Icc] at hp ⊢
    exact hp
  have hfiber := Finset.card_eq_sum_card_fiberwise hmap
  rw [hfiber, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_bounds : 1 ≤ k ∧ k ≤ M := Finset.mem_Icc.mp hk
  have hkd : k ≤ d := le_trans hk_bounds.2 hMd.le
  -- Fiber of `distFn = k` has cardinality `2 * (d - k)`
  let fib := ((Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin d × Fin d ↦ 1 ≤ distFn p ∧ distFn p ≤ M)).filter (fun p ↦ distFn p = k)
  let up : Finset (Fin d × Fin d) :=
    (Finset.range (d - k)).attach.image
      (fun ⟨i, hi⟩ ↦ (⟨i, by have := Finset.mem_range.mp hi; omega⟩,
        ⟨i + k, by have := Finset.mem_range.mp hi; omega⟩))
  let dn : Finset (Fin d × Fin d) :=
    (Finset.range (d - k)).attach.image
      (fun ⟨j, hj⟩ ↦ (⟨j + k, by have := Finset.mem_range.mp hj; omega⟩,
        ⟨j, by have := Finset.mem_range.mp hj; omega⟩))
  have hfib_eq : fib = up ∪ dn := by
    ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hval : ∀ (n : ℕ) (hn : n < d), ((⟨n, hn⟩ : Fin d) : ℤ) = (n : ℤ) := fun _ _ ↦ rfl
    simp only [fib, up, dn, distFn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_union, Finset.mem_image, Finset.mem_attach, Prod.mk.injEq,
      Fin.ext_iff, hval, Subtype.exists, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨_, hdist⟩
      by_cases hij : i ≤ j
      · left
        refine ⟨i, by omega, rfl, by omega⟩
      · right
        refine ⟨j, by omega, by omega, rfl⟩
    · rintro (⟨a, ha, h1, h2⟩ | ⟨b, hb, h1, h2⟩)
      · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
      · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  have hdisj : Disjoint up dn := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hup hdn
    simp only [up, dn, Finset.mem_image, Finset.mem_attach, true_and, Prod.mk.injEq,
      Fin.ext_iff, Subtype.exists, Finset.mem_range] at hup hdn
    rcases hup with ⟨a, _, ha1, ha2⟩
    rcases hdn with ⟨b, _, hb1, hb2⟩
    omega
  have hup_card : up.card = d - k := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      exact Subtype.ext h.1), Finset.card_attach, Finset.card_range]
  have hdn_card : dn.card = d - k := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      exact Subtype.ext h.2), Finset.card_attach, Finset.card_range]
  have hcard : fib.card = 2 * (d - k) := by
    rw [hfib_eq, Finset.card_union_of_disjoint hdisj, hup_card, hdn_card]
    omega
  change (fib.card : ℝ) = 2 * ((d : ℝ) - (k : ℝ))
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hkd]

/-- Asymptotic Frobenius norm squared $\|\Delta\|_F^2 \sim d\delta^4 + 2dM\rho^4$ as $d \to \infty$
(`Section 3.3.1`, Eq. 508). -/
theorem frobeniusNormSq_bandedToeplitzCov_isEquivalent (M : ℕ) {δ ρ : ℝ}
    (hpos : 0 < δ ^ 4 + 2 * (M : ℝ) * ρ ^ 4) :
    (fun d : ℕ ↦ frobeniusNormSq (bandedToeplitzCov d M δ ρ)) ~[atTop]
      fun d : ℕ ↦ (d : ℝ) * δ ^ 4 + 2 * (d : ℝ) * (M : ℝ) * ρ ^ 4 := by
  refine isEquivalent_of_tendsto_one ?_
  let C_off : ℝ := (∑ k ∈ Finset.Icc 1 M, 2 * (k : ℝ)) * ρ ^ 4
  have hlim_zero :
      Tendsto (fun d : ℕ ↦ (-C_off) / ((d : ℝ) * (δ ^ 4 + 2 * (M : ℝ) * ρ ^ 4))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ ↦ (-C_off) / ((δ ^ 4 + 2 * (M : ℝ) * ρ ^ 4) * (d : ℝ)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hpos)
    refine h1.congr fun d ↦ by ring
  have hlim_one :
      Tendsto (fun d : ℕ ↦ 1 + (-C_off) / ((d : ℝ) * (δ ^ 4 + 2 * (M : ℝ) * ρ ^ 4)))
        atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hlim_zero
  refine hlim_one.congr' ((eventually_gt_atTop M).mono fun d hd ↦ ?_)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only [Pi.div_apply]
  rw [frobeniusNormSq_bandedToeplitzCov_of_gt hd δ ρ]
  have hsum_split :
      (∑ k ∈ Finset.Icc 1 M, 2 * ((d : ℝ) - (k : ℝ))) =
      2 * (d : ℝ) * (M : ℝ) - ∑ k ∈ Finset.Icc 1 M, 2 * (k : ℝ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      add_tsub_cancel_right, nsmul_eq_mul]
    ring
  rw [hsum_split]
  have hD_eq : (d : ℝ) * δ ^ 4 + 2 * (d : ℝ) * (M : ℝ) * ρ ^ 4 =
      (d : ℝ) * (δ ^ 4 + 2 * (M : ℝ) * ρ ^ 4) := by ring
  have hD_ne : (d : ℝ) * (δ ^ 4 + 2 * (M : ℝ) * ρ ^ 4) ≠ 0 :=
    mul_ne_zero hd_pos.ne' hpos.ne'
  dsimp only [C_off]
  rw [hD_eq]
  symm
  rw [div_eq_iff hD_ne, add_mul, one_mul, div_mul_cancel₀ _ hD_ne]
  ring

/-- Exact specialization of `multivariateNormalLeadingApprox` to the $M$-dependent constant-mean
Banded-Toeplitz Gaussian family with asymptotic $\|\Delta\|_F^2 = d\delta^4 + 2dM\rho^4$,
reproducing Eq. (512) (`\eqref{align:M-dependent-normal-leading-moments}`):
$\mathcal{D}^2(X, Y) \sim \frac{1}{\lambda}\sqrt{\frac{d}{8}}\mu_1^2 +
\frac{1}{\lambda^3}\sqrt{\frac{d}{8}}\left[\frac{\delta^4}{8} - \frac{\mu_1^4}{8} +
\frac{\delta^4}{4d} + \frac{M\rho^4}{2d}\right]$. -/
theorem multivariateNormalLeadingApprox_mDependent_eq {d M : ℕ} (hd : 1 ≤ d)
    (μ₁ δ ρ lam : ℝ) :
    let μ := constMeanVec d μ₁
    let Δ := bandedToeplitzCov d M δ ρ
    let frobAsymp := (d : ℝ) * δ ^ 4 + 2 * (d : ℝ) * (M : ℝ) * ρ ^ 4
    (1 / lam) * (1 / Real.sqrt (8 * (d : ℝ))) * ‖μ‖ ^ 2 +
      (1 / lam ^ 3) * (1 / (8 * (d : ℝ))) * (1 / Real.sqrt (8 * (d : ℝ))) *
        (2 * frobAsymp + (Matrix.trace Δ) ^ 2 - ‖μ‖ ^ 4) =
      (1 / lam) * Real.sqrt ((d : ℝ) / 8) * μ₁ ^ 2 +
      (1 / lam ^ 3) * Real.sqrt ((d : ℝ) / 8) *
        (δ ^ 4 / 8 - μ₁ ^ 4 / 8 + δ ^ 4 / (4 * (d : ℝ)) + (M : ℝ) * ρ ^ 4 / (2 * (d : ℝ))) := by
  intro μ Δ frobAsymp
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hμ2 : ‖μ‖ ^ 2 = (d : ℝ) * μ₁ ^ 2 := norm_constMeanVec_sq d μ₁
  have hμ4 : ‖μ‖ ^ 4 = ((d : ℝ) * μ₁ ^ 2) ^ 2 := by
    rw [show ‖μ‖ ^ 4 = (‖μ‖ ^ 2) ^ 2 by ring, hμ2]
  have htr : Matrix.trace Δ = (d : ℝ) * δ ^ 2 := trace_bandedToeplitzCov d M δ ρ
  rw [hμ2, hμ4, htr]
  dsimp only [frobAsymp]
  have hsqrt8 : Real.sqrt (8 * (d : ℝ)) = 2 * Real.sqrt 2 * Real.sqrt (d : ℝ) := by
    rw [show (8 : ℝ) * (d : ℝ) = (4 * 2) * (d : ℝ) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 * 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hsqrtd8 : Real.sqrt ((d : ℝ) / 8) = Real.sqrt (d : ℝ) / (2 * Real.sqrt 2) := by
    rw [Real.sqrt_div hd_pos.le,
      show (8 : ℝ) = 4 * 2 by norm_num,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsd : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have hsq_d : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  rw [hsqrt8, hsqrtd8]
  field_simp [hd_pos.ne', hs2, hsd]
  rw [hsq_d]
  ring

end MultivariateGaussians

end Papers.arxiv_2505_20647
