module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Otani, Takeru Matsuda, "Wasserstein
   projection estimators for circular distributions", arXiv:2510.18367,
   https://arxiv.org/abs/2510.18367. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2510_18367.CircularMoments
public import TauCeti.Probability.Distributions.VonMises.Basic
public import TauCeti.Probability.Distributions.WrappedCauchy.Density

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Kullback–Leibler divergences between von Mises and wrapped Cauchy distributions

This module formalizes the analytical derivations of the Kullback–Leibler divergences between
the von Mises distribution and the wrapped Cauchy distribution on the circle `AddCircle (2 * π)`
(using the trigonometric moments from `Papers.arxiv_2510_18367.CircularMoments`):

* The Fourier cosine series expansion of `log (1 + ρ ^ 2 - 2 * ρ * cos x)` for `0 ≤ ρ < 1`.
* Expected Haar-referenced log-densities and closed-form Kullback–Leibler divergences
  `D_KL(vonMises ‖ wrappedCauchy)` and `D_KL(wrappedCauchy ‖ vonMises)` in terms of both the
  wrapped Cauchy scale parameter `γ > 0` (`ρ = exp (-γ)`) and the concentration parameter
  `ρ ∈ (0, 1)`, together with the uniform `ρ = 0` (`AddCircle.haarAddCircle`) boundary cases.

## Main declarations

* `Papers.arxiv_2510_18367.hasSum_log_one_add_sq_sub_two_mul_cos`: Fourier series of
  `log (1 + ρ ^ 2 - 2 * ρ * cos x)`.
* `Papers.arxiv_2510_18367.integral_log_vonMisesPDFReal_vonMisesMeasure`,
  `Papers.arxiv_2510_18367.integral_log_wrappedCauchyPDFReal_vonMisesMeasure`,
  `Papers.arxiv_2510_18367.integral_log_wrappedCauchyPDFReal_wrappedCauchyMeasure`,
  `Papers.arxiv_2510_18367.integral_log_vonMisesPDFReal_wrappedCauchyMeasure`: expected
  Haar-referenced log-densities.
* `Papers.arxiv_2510_18367.klDiv_vonMises_wrappedCauchy_toReal`,
  `Papers.arxiv_2510_18367.klDiv_vonMises_wrappedCauchy_toReal_of_mem_Ioo`,
  `Papers.arxiv_2510_18367.klDiv_vonMises_haarAddCircle_toReal`: closed-form series expression
  and uniform boundary case for `D_KL(vonMises ‖ wrappedCauchy)`.
* `Papers.arxiv_2510_18367.klDiv_wrappedCauchy_vonMises_toReal`,
  `Papers.arxiv_2510_18367.klDiv_wrappedCauchy_vonMises_toReal_of_mem_Ioo`,
  `Papers.arxiv_2510_18367.klDiv_haarAddCircle_vonMises_toReal`: closed-form expression and
  uniform boundary case for `D_KL(wrappedCauchy ‖ vonMises)`.

## Source correspondence

* Source: `arXiv:2510.18367v2` (`West_circle_arxiv_v2.tex`), Appendix A, equation `\eqref{denom}`
  and Subsections A.1–A.2.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_18367

local instance instFactTwoPiPosKL : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-! ### Fourier cosine expansion of `log (1 + ρ ^ 2 - 2 * ρ * cos x)` -/

private lemma norm_sq_one_sub_ofReal_mul_exp_I (ρ x : ℝ) :
    ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp ((x : ℂ) * I)‖ ^ 2 =
      1 + ρ ^ 2 - 2 * ρ * Real.cos x := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, sub_im, one_im, mul_im]
  nlinarith [Real.sin_sq_add_cos_sq x]

private lemma one_add_sq_sub_two_mul_cos_pos {ρ : ℝ} (hρ0 : -1 < ρ) (hρ1 : ρ < 1) (x : ℝ) :
    0 < 1 + ρ ^ 2 - 2 * ρ * Real.cos x := by
  have hcos : Real.cos x ≤ 1 := Real.cos_le_one x
  have hcos' : -1 ≤ Real.cos x := Real.neg_one_le_cos x
  have hsq1 : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hρ1)
  have hsq2 : 0 < (1 + ρ) ^ 2 := sq_pos_of_pos (by linarith)
  rcases le_or_gt 0 ρ with hρ | hρ
  · nlinarith
  · nlinarith

/-- Fourier series expansion of `log (1 + ρ ^ 2 - 2 * ρ * cos x)` for `0 ≤ ρ < 1`:
`log (1 + ρ ^ 2 - 2 * ρ * cos x) = -2 ∑_{n=1}^∞ (ρ ^ n / n) cos (n x)`. -/
theorem hasSum_log_one_add_sq_sub_two_mul_cos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (x : ℝ) :
    HasSum (fun n : ℕ ↦ -2 * (ρ ^ (n + 1) / (n + 1 : ℝ)) * Real.cos ((n + 1 : ℝ) * x))
      (Real.log (1 + ρ ^ 2 - 2 * ρ * Real.cos x)) := by
  let z : ℂ := (ρ : ℂ) * Complex.exp ((x : ℂ) * I)
  have hz : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0, Complex.norm_exp_ofReal_mul_I,
      mul_one]
    exact hρ1
  have hseries := (Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_neg_log' hz)).mul_left (-2)
  have hterm :
      (fun n : ℕ ↦ -2 * (Complex.reCLM (z ^ (n + 1) / ((n : ℂ) + 1)))) =
        fun n : ℕ ↦ -2 * (ρ ^ (n + 1) / (n + 1 : ℝ)) * Real.cos ((n + 1 : ℝ) * x) := by
    funext n
    simp only [Complex.reCLM_apply]
    have hpow : z ^ (n + 1) = (ρ ^ (n + 1) : ℝ) * Complex.exp (((n + 1 : ℝ) * x : ℝ) * I) := by
      dsimp only [z]
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    have hdiv :
        (z ^ (n + 1) / ((n : ℂ) + 1)).re =
          (ρ ^ (n + 1) / (n + 1 : ℝ)) * Real.cos ((n + 1 : ℝ) * x) := by
      rw [hpow, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        mul_div_right_comm, ← Complex.ofReal_div, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re]
    rw [hdiv]
    ring
  rw [hterm] at hseries
  have hrhs :
      -2 * (Complex.reCLM (-Complex.log (1 - z))) =
        Real.log (1 + ρ ^ 2 - 2 * ρ * Real.cos x) := by
    simp only [Complex.reCLM_apply, Complex.neg_re, Complex.log_re]
    rw [← norm_sq_one_sub_ofReal_mul_exp_I ρ x, Real.log_pow]
    push_cast
    ring
  rwa [hrhs] at hseries

private lemma hasSum_log_one_add_sq_sub_two_mul_cos_circle {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (α : AddCircle (2 * π)) :
    HasSum
      (fun n : ℕ ↦ -2 * (ρ ^ (n + 1) / (n + 1 : ℝ)) * Real.cos_periodic.lift ((n + 1) • α))
      (Real.log (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift α)) := by
  induction α using QuotientAddGroup.induction_on with | H x =>
    rw [Function.Periodic.lift_coe]
    convert hasSum_log_one_add_sq_sub_two_mul_cos hρ0 hρ1 x using 2 with n
    rw [← AddCircle.coe_nsmul, Function.Periodic.lift_coe, nsmul_eq_mul]
    push_cast
    rfl

private lemma summable_two_mul_pow_div (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun n : ℕ ↦ 2 * (ρ ^ (n + 1) / (n + 1 : ℝ)) := by
  have hgeom : Summable fun n : ℕ ↦ 2 * ρ * ρ ^ n :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left (2 * ρ)
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdiv : ρ ^ (n + 1) / (n + 1 : ℝ) ≤ ρ ^ (n + 1) :=
    div_le_self (pow_nonneg hρ0 _) hn1
  calc
    2 * (ρ ^ (n + 1) / (n + 1 : ℝ)) ≤ 2 * ρ ^ (n + 1) := by linarith
    _ = 2 * ρ * ρ ^ n := by ring

private lemma hasSum_pow_div_neg_log_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ r ^ (n + 1) / (n + 1 : ℝ)) (-Real.log (1 - r)) := by
  have h := hasSum_log_one_add_sq_sub_two_mul_cos hr0 hr1 0
  simp only [mul_zero, Real.cos_zero, mul_one] at h
  have hsq : 1 + r ^ 2 - 2 * r = (1 - r) ^ 2 := by ring
  rw [hsq, Real.log_pow] at h
  have hdiv := h.mul_left (-(1 / 2 : ℝ))
  convert hdiv using 2 with n
  · ring
  · push_cast
    ring

/-! ### General KL divergence formula for positive continuous densities on `AddCircle (2 * π)` -/

private lemma toReal_klDiv_withDensity_haarAddCircle
    {P Q : Measure (AddCircle (2 * π))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p q : AddCircle (2 * π) → ℝ}
    (hP_eq : P = AddCircle.haarAddCircle.withDensity fun θ ↦ ENNReal.ofReal (p θ))
    (hQ_eq : Q = AddCircle.haarAddCircle.withDensity fun θ ↦ ENNReal.ofReal (q θ))
    (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_pos : ∀ θ, 0 < p θ) (hq_pos : ∀ θ, 0 < q θ) :
    (InformationTheory.klDiv P Q).toReal =
      (∫ θ, Real.log (p θ) ∂P) - ∫ θ, Real.log (q θ) ∂P := by
  have hp_meas : Measurable fun θ ↦ ENNReal.ofReal (p θ) :=
    ENNReal.measurable_ofReal.comp hp_cont.measurable
  have hq_meas : Measurable fun θ ↦ ENNReal.ofReal (q θ) :=
    ENNReal.measurable_ofReal.comp hq_cont.measurable
  have hP_ac_haar : P ≪ AddCircle.haarAddCircle := by
    rw [hP_eq]
    exact withDensity_absolutelyContinuous _ _
  have hQ_ac_haar : Q ≪ AddCircle.haarAddCircle := by
    rw [hQ_eq]
    exact withDensity_absolutelyContinuous _ _
  have hhaar_ac_Q : AddCircle.haarAddCircle ≪ Q := by
    rw [hQ_eq]
    exact withDensity_absolutelyContinuous' hq_meas.aemeasurable
      (ae_of_all _ fun θ ↦ (ENNReal.ofReal_pos.mpr (hq_pos θ)).ne')
  have hPQ : P ≪ Q := hP_ac_haar.trans hhaar_ac_Q
  have hrn1 : P.rnDeriv Q =ᵐ[Q]
      fun θ ↦ ENNReal.ofReal (p θ) * AddCircle.haarAddCircle.rnDeriv Q θ := by
    rw [hP_eq]
    exact Measure.rnDeriv_withDensity_left (μ := AddCircle.haarAddCircle) (ν := Q)
      hp_meas.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hrn2 : AddCircle.haarAddCircle.rnDeriv Q =ᵐ[Q]
      fun θ ↦ (ENNReal.ofReal (q θ))⁻¹ *
        AddCircle.haarAddCircle.rnDeriv AddCircle.haarAddCircle θ := by
    have h := hQ_ac_haar.ae_eq (Measure.rnDeriv_withDensity_right AddCircle.haarAddCircle
      AddCircle.haarAddCircle hq_meas.aemeasurable
      (ae_of_all _ fun θ ↦ (ENNReal.ofReal_pos.mpr (hq_pos θ)).ne')
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top))
    rwa [← hQ_eq] at h
  have hrn3 : AddCircle.haarAddCircle.rnDeriv AddCircle.haarAddCircle =ᵐ[Q] 1 :=
    hQ_ac_haar.ae_eq (Measure.rnDeriv_self AddCircle.haarAddCircle)
  have hllr_ae : llr P Q =ᵐ[P] fun θ ↦ Real.log (p θ) - Real.log (q θ) := by
    refine hPQ.ae_eq ?_
    filter_upwards [hrn1, hrn2, hrn3] with θ h1 h2 h3
    rw [llr, h1, h2, h3, Pi.one_apply, mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (hp_pos θ).le, ENNReal.toReal_ofReal (hq_pos θ).le,
      ← div_eq_mul_inv, Real.log_div (hp_pos θ).ne' (hq_pos θ).ne']
  have hlogp_int : Integrable (fun θ ↦ Real.log (p θ)) P :=
    (hp_cont.log fun θ ↦ (hp_pos θ).ne').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlogq_int : Integrable (fun θ ↦ Real.log (q θ)) P :=
    (hq_cont.log fun θ ↦ (hq_pos θ).ne').integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hllr_int : Integrable (llr P Q) P :=
    (integrable_congr hllr_ae).mpr (hlogp_int.sub hlogq_int)
  rw [InformationTheory.toReal_klDiv hPQ hllr_int, integral_congr_ae hllr_ae,
    integral_sub hlogp_int hlogq_int]
  simp [measureReal_def]

/-! ### Appendix A.1: Formula for `D_KL(vonMises ‖ wrappedCauchy)` -/

/-- Expected log-density `E_P[log p(θ)] = κ I_1(κ) / I_0(κ) - log I_0(κ)` of the von Mises
distribution `P = vM(m_P, κ)` with respect to normalized Haar measure `AddCircle.haarAddCircle`. -/
theorem integral_log_vonMisesPDFReal_vonMisesMeasure
    (mP : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ θ, Real.log (vonMisesPDFReal mP κ θ) ∂vonMisesMeasure mP κ =
      κ * (Real.besselI 1 κ / Real.besselI 0 κ) - Real.log (Real.besselI 0 κ) := by
  have : IsProbabilityMeasure (vonMisesMeasure mP κ) :=
    isProbabilityMeasure_vonMisesMeasure mP hκ
  have hlog : ∀ θ, Real.log (vonMisesPDFReal mP κ θ) =
      κ * Real.cos_periodic.lift (θ - mP) - Real.log (Real.besselI 0 κ) := by
    intro θ
    rw [vonMisesPDFReal_def,
      Real.log_div (Real.exp_pos _).ne' (Real.besselI_zero_left_pos κ).ne', Real.log_exp]
  have hint : Integrable (fun θ ↦ Real.cos_periodic.lift (θ - mP)) (vonMisesMeasure mP κ) := by
    simpa using (continuous_cos_periodic_lift_nsmul 1 mP).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hlog]
  rw [integral_sub (hint.const_mul κ) (integrable_const _), integral_const_mul,
    integral_const]
  have h1 := vonMises_integral_cos_lift mP hκ 1
  simp only [one_nsmul, Nat.cast_one] at h1
  rw [h1]
  simp [measureReal_def]

/-- Expected wrapped Cauchy log-density under the von Mises law `P = vM(μ_P, κ)` for `0 ≤ κ` and
`0 < γ`, with `ρ = exp (-γ)`:
`E_P[log q(θ)] = log (1 - ρ^2) + 2 ∑_{n=1}^∞ (ρ^n I_n(κ) / (n I_0(κ))) cos(n(μ_P - μ_Q))`. -/
theorem integral_log_wrappedCauchyPDFReal_vonMisesMeasure
    (μP μQ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {γ : ℝ≥0} (hγ : 0 < γ) :
    ∫ θ, Real.log (wrappedCauchyPDFReal (μQ : AddCircle (2 * π)) γ θ)
        ∂vonMisesMeasure (μP : AddCircle (2 * π)) κ =
      Real.log (1 - Real.exp (-(γ : ℝ)) ^ 2) +
        2 * ∑' n : ℕ,
          (Real.exp (-(γ : ℝ)) ^ (n + 1) * Real.besselI (n + 1) κ /
            ((n + 1 : ℝ) * Real.besselI 0 κ)) *
            Real.cos ((n + 1 : ℝ) * (μP - μQ)) := by
  let ρ := Real.exp (-(γ : ℝ))
  let mP : AddCircle (2 * π) := (μP : AddCircle (2 * π))
  let mQ : AddCircle (2 * π) := (μQ : AddCircle (2 * π))
  have : IsProbabilityMeasure (vonMisesMeasure mP κ) :=
    isProbabilityMeasure_vonMisesMeasure mP hκ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (NNReal.coe_pos.mpr hγ))
  have hnum : 0 < 1 - ρ ^ 2 := sub_pos.mpr (pow_lt_one₀ hρ0 hρ1 two_ne_zero)
  have hden : ∀ θ : AddCircle (2 * π),
      0 < 1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - mQ) := by
    intro θ
    induction θ - mQ using QuotientAddGroup.induction_on with | H y =>
      rw [Function.Periodic.lift_coe]
      exact one_add_sq_sub_two_mul_cos_pos (by linarith) hρ1 y
  have hlog : ∀ θ,
      Real.log (wrappedCauchyPDFReal mQ γ θ) =
        Real.log (1 - ρ ^ 2) +
          (-Real.log (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - mQ))) := by
    intro θ
    rw [wrappedCauchyPDFReal_apply, angle_cos_eq_cos_periodic_lift,
      Real.log_div hnum.ne' (hden θ).ne', sub_eq_add_neg]
  let F : ℕ → AddCircle (2 * π) → ℝ := fun n θ ↦
    2 * (ρ ^ (n + 1) / (n + 1 : ℝ)) * Real.cos_periodic.lift ((n + 1) • (θ - mQ))
  have hF_int : ∀ n : ℕ, Integrable (F n) (vonMisesMeasure mP κ) := fun n ↦
    ((continuous_cos_periodic_lift_nsmul (n + 1) mQ).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF_bound : ∀ n : ℕ, ∀ θ : AddCircle (2 * π),
      ‖F n θ‖ ≤ 2 * (ρ ^ (n + 1) / (n + 1 : ℝ)) := by
    intro n θ
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have habs : |Real.cos_periodic.lift ((n + 1) • (θ - mQ))| ≤ 1 := by
      induction (n + 1) • (θ - mQ) using QuotientAddGroup.induction_on with | H y =>
        rw [Function.Periodic.lift_coe]
        exact Real.abs_cos_le_one y
    exact mul_le_of_le_one_right (by positivity) habs
  have hF_lim : ∀ θ : AddCircle (2 * π),
      HasSum (fun n : ℕ ↦ F n θ)
        (-Real.log (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - mQ))) := by
    intro θ
    have h := (hasSum_log_one_add_sq_sub_two_mul_cos_circle hρ0 hρ1 (θ - mQ)).neg
    convert h using 2 with n
    dsimp only [F]
    ring
  have hsum_int :
      HasSum (fun n : ℕ ↦ ∫ θ, F n θ ∂vonMisesMeasure mP κ)
        (∫ θ, (-Real.log (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - mQ)))
          ∂vonMisesMeasure mP κ) :=
    hasSum_integral_of_dominated_convergence (fun n _ ↦ 2 * (ρ ^ (n + 1) / (n + 1 : ℝ)))
      (fun n ↦ (hF_int n).1) (fun n ↦ ae_of_all _ (hF_bound n))
      (ae_of_all _ fun _ ↦ summable_two_mul_pow_div ρ hρ0 hρ1)
      (integrable_const _) (ae_of_all _ hF_lim)
  have hneglog_int :
      Integrable (fun θ ↦ -Real.log (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - mQ)))
        (vonMisesMeasure mP κ) := by
    have hcont_den : Continuous fun θ : AddCircle (2 * π) ↦
        1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - mQ) := by
      have h1 := continuous_cos_periodic_lift_nsmul 1 mQ
      simp only [one_nsmul] at h1
      exact continuous_const.sub (continuous_const.mul h1)
    exact (hcont_den.log fun θ ↦ (hden θ).ne').neg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_eq : (fun θ ↦ Real.log (wrappedCauchyPDFReal mQ γ θ)) =
      fun θ ↦ Real.log (1 - ρ ^ 2) +
        (-Real.log (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - mQ))) := funext hlog
  rw [hint_eq, integral_add (integrable_const _) hneglog_int, integral_const, ← hsum_int.tsum_eq,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  dsimp only [F, ρ]
  rw [integral_const_mul, vonMises_integral_cos_sub_other μP μQ hκ (n + 1)]
  push_cast
  field_simp

/-- **Kullback–Leibler divergence `D_KL(vonMises(μ_P, κ) ‖ wrappedCauchy(μ_Q, γ))`** for `0 ≤ κ`
and `0 < γ` (`ρ = exp (-γ)`):
`D_KL(P ‖ Q) = κ I_1(κ)/I_0(κ) - log I_0(κ) - log(1 - ρ^2)
- 2 ∑_{n=1}^∞ (ρ^n I_n(κ)/(n I_0(κ))) cos(n(μ_P - μ_Q))`. -/
theorem klDiv_vonMises_wrappedCauchy_toReal
    (μP μQ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {γ : ℝ≥0} (hγ : 0 < γ) :
    (InformationTheory.klDiv
        (vonMisesMeasure (μP : AddCircle (2 * π)) κ)
        (wrappedCauchyMeasure (μQ : AddCircle (2 * π)) γ)).toReal =
      κ * (Real.besselI 1 κ / Real.besselI 0 κ) - Real.log (Real.besselI 0 κ) -
        Real.log (1 - Real.exp (-(γ : ℝ)) ^ 2) -
        2 * ∑' n : ℕ,
          (Real.exp (-(γ : ℝ)) ^ (n + 1) * Real.besselI (n + 1) κ /
            ((n + 1 : ℝ) * Real.besselI 0 κ)) *
            Real.cos ((n + 1 : ℝ) * (μP - μQ)) := by
  let mP : AddCircle (2 * π) := (μP : AddCircle (2 * π))
  let mQ : AddCircle (2 * π) := (μQ : AddCircle (2 * π))
  have : IsProbabilityMeasure (vonMisesMeasure mP κ) :=
    isProbabilityMeasure_vonMisesMeasure mP hκ
  rw [toReal_klDiv_withDensity_haarAddCircle
      (vonMisesMeasure_eq_withDensity_ofReal mP hκ)
      (wrappedCauchyMeasure_eq_withDensity_ofReal mQ hγ)
      (continuous_vonMisesPDFReal mP κ) (continuous_wrappedCauchyPDFReal mQ γ)
      (vonMisesPDFReal_pos mP κ) (wrappedCauchyPDFReal_pos mQ hγ),
    integral_log_vonMisesPDFReal_vonMisesMeasure mP hκ,
    integral_log_wrappedCauchyPDFReal_vonMisesMeasure μP μQ hκ hγ]
  ring

/-- Corollary of `klDiv_vonMises_wrappedCauchy_toReal` parameterized directly by concentration
`ρ ∈ (0, 1)` with `γ = Real.toNNReal (-Real.log ρ)`. -/
theorem klDiv_vonMises_wrappedCauchy_toReal_of_mem_Ioo
    (μP μQ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    (InformationTheory.klDiv
        (vonMisesMeasure (μP : AddCircle (2 * π)) κ)
        (wrappedCauchyMeasure (μQ : AddCircle (2 * π)) (Real.toNNReal (-Real.log ρ)))).toReal =
      κ * (Real.besselI 1 κ / Real.besselI 0 κ) - Real.log (Real.besselI 0 κ) -
        Real.log (1 - ρ ^ 2) -
        2 * ∑' n : ℕ,
          (ρ ^ (n + 1) * Real.besselI (n + 1) κ / ((n + 1 : ℝ) * Real.besselI 0 κ)) *
            Real.cos ((n + 1 : ℝ) * (μP - μQ)) := by
  set γ : ℝ≥0 := Real.toNNReal (-Real.log ρ)
  have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ.1 hρ.2
  have hγ : 0 < γ := Real.toNNReal_pos.mpr (neg_pos.mpr hlog_neg)
  have hρ_eq : Real.exp (-(γ : ℝ)) = ρ := by
    rw [Real.coe_toNNReal _ (neg_nonneg.mpr hlog_neg.le), neg_neg, Real.exp_log hρ.1]
  have h := klDiv_vonMises_wrappedCauchy_toReal μP μQ hκ hγ
  rwa [hρ_eq] at h

/-- Boundary case `ρ = 0` (`wrappedCauchy` degenerating to uniform `AddCircle.haarAddCircle`):
`D_KL(vonMises(m_P, κ) ‖ haarAddCircle) = κ I_1(κ)/I_0(κ) - log I_0(κ)`. -/
theorem klDiv_vonMises_haarAddCircle_toReal
    (mP : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 ≤ κ) :
    (InformationTheory.klDiv (vonMisesMeasure mP κ) AddCircle.haarAddCircle).toReal =
      κ * (Real.besselI 1 κ / Real.besselI 0 κ) - Real.log (Real.besselI 0 κ) := by
  have : IsProbabilityMeasure (vonMisesMeasure mP κ) :=
    isProbabilityMeasure_vonMisesMeasure mP hκ
  have hQ_eq : AddCircle.haarAddCircle =
      AddCircle.haarAddCircle.withDensity fun _ : AddCircle (2 * π) ↦ ENNReal.ofReal 1 := by
    simp
  rw [toReal_klDiv_withDensity_haarAddCircle (vonMisesMeasure_eq_withDensity_ofReal mP hκ) hQ_eq
      (continuous_vonMisesPDFReal mP κ) continuous_const
      (vonMisesPDFReal_pos mP κ) (fun _ ↦ zero_lt_one),
    integral_log_vonMisesPDFReal_vonMisesMeasure mP hκ]
  simp

/-! ### Appendix A.2: Formula for `D_KL(wrappedCauchy ‖ vonMises)` -/

/-- Expected log-density `E_Q[log q(θ)] = -log (1 - ρ ^ 2)` of the wrapped Cauchy distribution
`Q = WC(m_Q, γ)` (`0 < γ`, `ρ = exp (-γ)`) with respect to `AddCircle.haarAddCircle`. -/
theorem integral_log_wrappedCauchyPDFReal_wrappedCauchyMeasure
    (mQ : AddCircle (2 * π)) {γ : ℝ≥0} (hγ : 0 < γ) :
    ∫ θ, Real.log (wrappedCauchyPDFReal mQ γ θ) ∂wrappedCauchyMeasure mQ γ =
      -Real.log (1 - Real.exp (-(γ : ℝ)) ^ 2) := by
  let ρ := Real.exp (-(γ : ℝ))
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (NNReal.coe_pos.mpr hγ))
  have hnum : 0 < 1 - ρ ^ 2 := sub_pos.mpr (pow_lt_one₀ hρ0 hρ1 two_ne_zero)
  have hden : ∀ θ : AddCircle (2 * π),
      0 < 1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - mQ) := by
    intro θ
    induction θ - mQ using QuotientAddGroup.induction_on with | H y =>
      rw [Function.Periodic.lift_coe]
      exact one_add_sq_sub_two_mul_cos_pos (by linarith) hρ1 y
  have hlog : ∀ θ,
      Real.log (wrappedCauchyPDFReal mQ γ θ) =
        Real.log (1 - ρ ^ 2) +
          (-Real.log (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - mQ))) := by
    intro θ
    rw [wrappedCauchyPDFReal_apply, angle_cos_eq_cos_periodic_lift,
      Real.log_div hnum.ne' (hden θ).ne', sub_eq_add_neg]
  let F : ℕ → AddCircle (2 * π) → ℝ := fun n θ ↦
    2 * (ρ ^ (n + 1) / (n + 1 : ℝ)) * Real.cos_periodic.lift ((n + 1) • (θ - mQ))
  have hF_int : ∀ n : ℕ, Integrable (F n) (wrappedCauchyMeasure mQ γ) := fun n ↦
    ((continuous_cos_periodic_lift_nsmul (n + 1) mQ).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF_bound : ∀ n : ℕ, ∀ θ : AddCircle (2 * π),
      ‖F n θ‖ ≤ 2 * (ρ ^ (n + 1) / (n + 1 : ℝ)) := by
    intro n θ
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have habs : |Real.cos_periodic.lift ((n + 1) • (θ - mQ))| ≤ 1 := by
      induction (n + 1) • (θ - mQ) using QuotientAddGroup.induction_on with | H y =>
        rw [Function.Periodic.lift_coe]
        exact Real.abs_cos_le_one y
    exact mul_le_of_le_one_right (by positivity) habs
  have hF_lim : ∀ θ : AddCircle (2 * π),
      HasSum (fun n : ℕ ↦ F n θ)
        (-Real.log (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - mQ))) := by
    intro θ
    have h := (hasSum_log_one_add_sq_sub_two_mul_cos_circle hρ0 hρ1 (θ - mQ)).neg
    convert h using 2 with n
    dsimp only [F]
    ring
  have hsum_int :
      HasSum (fun n : ℕ ↦ ∫ θ, F n θ ∂wrappedCauchyMeasure mQ γ)
        (∫ θ, (-Real.log (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - mQ)))
          ∂wrappedCauchyMeasure mQ γ) :=
    hasSum_integral_of_dominated_convergence (fun n _ ↦ 2 * (ρ ^ (n + 1) / (n + 1 : ℝ)))
      (fun n ↦ (hF_int n).1) (fun n ↦ ae_of_all _ (hF_bound n))
      (ae_of_all _ fun _ ↦ summable_two_mul_pow_div ρ hρ0 hρ1)
      (integrable_const _) (ae_of_all _ hF_lim)
  have hneglog_int :
      Integrable (fun θ ↦ -Real.log (1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - mQ)))
        (wrappedCauchyMeasure mQ γ) := by
    have hcont_den : Continuous fun θ : AddCircle (2 * π) ↦
        1 + ρ ^ 2 - 2 * ρ * Real.cos_periodic.lift (θ - mQ) := by
      have h1 := continuous_cos_periodic_lift_nsmul 1 mQ
      simp only [one_nsmul] at h1
      exact continuous_const.sub (continuous_const.mul h1)
    exact (hcont_den.log fun θ ↦ (hden θ).ne').neg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hlog]
  rw [integral_add (integrable_const _) hneglog_int, integral_const, ← hsum_int.tsum_eq]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hseries :
      ∑' n : ℕ, ∫ θ, F n θ ∂wrappedCauchyMeasure mQ γ = -2 * Real.log (1 - ρ ^ 2) := by
    have hterm :
        (fun n : ℕ ↦ ∫ θ, F n θ ∂wrappedCauchyMeasure mQ γ) =
          fun n : ℕ ↦ 2 * ((ρ ^ 2) ^ (n + 1) / (n + 1 : ℝ)) := by
      funext n
      dsimp only [F]
      rw [integral_const_mul, wrappedCauchy_integral_cos_lift mQ γ (n + 1)]
      dsimp only [ρ]
      ring
    rw [hterm, tsum_mul_left,
      (hasSum_pow_div_neg_log_one_sub (sq_nonneg ρ) (pow_lt_one₀ hρ0 hρ1 two_ne_zero)).tsum_eq]
    ring
  rw [hseries]
  dsimp only [ρ]
  ring

/-- Expected von Mises log-density under the wrapped Cauchy law `Q = WC(μ_Q, γ)` (`ρ = exp (-γ)`):
`E_Q[log p(θ)] = -log I_0(κ) + κ ρ cos(μ_P - μ_Q)`. -/
theorem integral_log_vonMisesPDFReal_wrappedCauchyMeasure
    (μP μQ : ℝ) (κ : ℝ) (γ : ℝ≥0) :
    ∫ θ, Real.log (vonMisesPDFReal (μP : AddCircle (2 * π)) κ θ)
        ∂wrappedCauchyMeasure (μQ : AddCircle (2 * π)) γ =
      -Real.log (Real.besselI 0 κ) + κ * Real.exp (-(γ : ℝ)) * Real.cos (μP - μQ) := by
  have hlog : ∀ θ,
      Real.log (vonMisesPDFReal (μP : AddCircle (2 * π)) κ θ) =
        κ * Real.cos_periodic.lift (θ - (μP : AddCircle (2 * π))) -
          Real.log (Real.besselI 0 κ) := by
    intro θ
    rw [vonMisesPDFReal_def,
      Real.log_div (Real.exp_pos _).ne' (Real.besselI_zero_left_pos κ).ne', Real.log_exp]
  have hint :
      Integrable (fun θ ↦ Real.cos_periodic.lift (θ - (μP : AddCircle (2 * π))))
        (wrappedCauchyMeasure (μQ : AddCircle (2 * π)) γ) := by
    simpa using (continuous_cos_periodic_lift_nsmul 1 _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hlog]
  rw [integral_sub (hint.const_mul κ) (integrable_const _), integral_const_mul,
    integral_const]
  have h1 := wrappedCauchy_integral_cos_sub_other μP μQ γ 1
  simp only [one_nsmul, pow_one, Nat.cast_one, one_mul] at h1
  rw [h1]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- **Kullback–Leibler divergence `D_KL(wrappedCauchy(μ_Q, γ) ‖ vonMises(μ_P, κ))`** for `0 ≤ κ`
and `0 < γ` (`ρ = exp (-γ)`):
`D_KL(Q ‖ P) = log I_0(κ) - log(1 - ρ^2) - κ ρ cos(μ_P - μ_Q)`. -/
theorem klDiv_wrappedCauchy_vonMises_toReal
    (μP μQ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {γ : ℝ≥0} (hγ : 0 < γ) :
    (InformationTheory.klDiv
        (wrappedCauchyMeasure (μQ : AddCircle (2 * π)) γ)
        (vonMisesMeasure (μP : AddCircle (2 * π)) κ)).toReal =
      Real.log (Real.besselI 0 κ) - Real.log (1 - Real.exp (-(γ : ℝ)) ^ 2) -
        κ * Real.exp (-(γ : ℝ)) * Real.cos (μP - μQ) := by
  let mP : AddCircle (2 * π) := (μP : AddCircle (2 * π))
  let mQ : AddCircle (2 * π) := (μQ : AddCircle (2 * π))
  have : IsProbabilityMeasure (vonMisesMeasure mP κ) :=
    isProbabilityMeasure_vonMisesMeasure mP hκ
  rw [toReal_klDiv_withDensity_haarAddCircle
      (wrappedCauchyMeasure_eq_withDensity_ofReal mQ hγ)
      (vonMisesMeasure_eq_withDensity_ofReal mP hκ)
      (continuous_wrappedCauchyPDFReal mQ γ) (continuous_vonMisesPDFReal mP κ)
      (wrappedCauchyPDFReal_pos mQ hγ) (vonMisesPDFReal_pos mP κ),
    integral_log_wrappedCauchyPDFReal_wrappedCauchyMeasure mQ hγ,
    integral_log_vonMisesPDFReal_wrappedCauchyMeasure μP μQ κ γ]
  ring

/-- Corollary of `klDiv_wrappedCauchy_vonMises_toReal` parameterized directly by concentration
`ρ ∈ (0, 1)` with `γ = Real.toNNReal (-Real.log ρ)`. -/
theorem klDiv_wrappedCauchy_vonMises_toReal_of_mem_Ioo
    (μP μQ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    (InformationTheory.klDiv
        (wrappedCauchyMeasure (μQ : AddCircle (2 * π)) (Real.toNNReal (-Real.log ρ)))
        (vonMisesMeasure (μP : AddCircle (2 * π)) κ)).toReal =
      Real.log (Real.besselI 0 κ) - Real.log (1 - ρ ^ 2) - κ * ρ * Real.cos (μP - μQ) := by
  set γ : ℝ≥0 := Real.toNNReal (-Real.log ρ)
  have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ.1 hρ.2
  have hγ : 0 < γ := Real.toNNReal_pos.mpr (neg_pos.mpr hlog_neg)
  have hρ_eq : Real.exp (-(γ : ℝ)) = ρ := by
    rw [Real.coe_toNNReal _ (neg_nonneg.mpr hlog_neg.le), neg_neg, Real.exp_log hρ.1]
  have h := klDiv_wrappedCauchy_vonMises_toReal μP μQ hκ hγ
  rwa [hρ_eq] at h

/-- Boundary case `ρ = 0` (`wrappedCauchy` degenerating to uniform `AddCircle.haarAddCircle`):
`D_KL(haarAddCircle ‖ vonMises(m_P, κ)) = log I_0(κ)`. -/
theorem klDiv_haarAddCircle_vonMises_toReal
    (mP : AddCircle (2 * π)) {κ : ℝ} (hκ : 0 ≤ κ) :
    (InformationTheory.klDiv AddCircle.haarAddCircle (vonMisesMeasure mP κ)).toReal =
      Real.log (Real.besselI 0 κ) := by
  have : IsProbabilityMeasure (vonMisesMeasure mP κ) :=
    isProbabilityMeasure_vonMisesMeasure mP hκ
  have hP_eq : AddCircle.haarAddCircle =
      AddCircle.haarAddCircle.withDensity fun _ : AddCircle (2 * π) ↦ ENNReal.ofReal 1 := by
    simp
  have hlog : ∀ θ, Real.log (vonMisesPDFReal mP κ θ) =
      κ * Real.cos_periodic.lift (θ - mP) - Real.log (Real.besselI 0 κ) := by
    intro θ
    rw [vonMisesPDFReal_def,
      Real.log_div (Real.exp_pos _).ne' (Real.besselI_zero_left_pos κ).ne', Real.log_exp]
  have hint : Integrable (fun θ ↦ Real.cos_periodic.lift (θ - mP)) AddCircle.haarAddCircle := by
    simpa using (continuous_cos_periodic_lift_nsmul 1 mP).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcos0 : ∫ θ, Real.cos_periodic.lift (θ - mP) ∂AddCircle.haarAddCircle = 0 := by
    have h1 := vonMises_integral_cos_lift mP le_rfl 1
    simp only [one_nsmul, Nat.cast_one, Real.besselI_zero, ite_false, one_ne_zero, zero_div,
      vonMisesMeasure_zero_concentration] at h1
    exact h1
  rw [toReal_klDiv_withDensity_haarAddCircle hP_eq
      (vonMisesMeasure_eq_withDensity_ofReal mP hκ)
      continuous_const (continuous_vonMisesPDFReal mP κ)
      (fun _ ↦ zero_lt_one) (vonMisesPDFReal_pos mP κ)]
  simp_rw [hlog]
  rw [integral_sub (hint.const_mul κ) (integrable_const _), integral_const_mul, hcos0,
    integral_const]
  simp [measureReal_def]

end Papers.arxiv_2510_18367
