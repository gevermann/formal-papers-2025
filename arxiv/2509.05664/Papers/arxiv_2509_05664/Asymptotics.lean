module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico M. Temme, "Asymptotic analysis of the
   normal inverse Gaussian cumulative distribution", arXiv:2509.05664v2,
   https://arxiv.org/abs/2509.05664. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2509_05664.Coefficients
public import Papers.arxiv_2509_05664.Defs
public import Papers.arxiv_2509_05664.Transformations
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Asymptotic Expansions, Theorem 4.1, Corollary 4.2, and Observations

This module proves the Gaussian even-moment formula, the non-uniform Laplace asymptotic expansion
of $U(\rho, z)$, the Cauchy-Gaussian and Faddeeva integral representations, the uniform
complementary-error-function expansion of $U(\rho, z)$, Theorem 4.1,
Corollary 4.2, Observations 1–5, counterexamples for Eqs. (3.7) and (4.5),
and Table 1 witnesses from Section 4 of Nico M. Temme, *Asymptotic analysis of the normal inverse
Gaussian cumulative distribution* (`arXiv:2509.05664v2`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_05664

open Complex Filter MeasureTheory Set
open scoped Topology

/-! ### Private complex and Gaussian moment helpers -/

private lemma neg_I_mul_ofReal_re (r : ℝ) : (-Complex.I * (r : ℂ)).re = 0 := by simp
private lemma neg_I_mul_ofReal_im (r : ℝ) : (-Complex.I * (r : ℂ)).im = -r := by simp
private lemma I_mul_neg_I_mul_ofReal_re (r : ℝ) : (Complex.I * (-Complex.I * (r : ℂ))).re = r := by
  simp only [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, Complex.ofReal_re]

private lemma exp_neg_mul_sq_mul_pow_even_le {z : ℝ} (hz : 0 < z) (k : ℕ) (σ : ℝ) :
    Real.exp (-z * σ ^ 2) * σ ^ (2 * k) ≤
      (Nat.factorial k : ℝ) / (z / 2) ^ k * Real.exp (-(z / 2) * σ ^ 2) := by
  have h1 := Real.pow_div_factorial_le_exp (z / 2 * σ ^ 2) (by positivity) k
  rw [mul_pow, ← pow_mul, div_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial k)] at h1
  have h3 : σ ^ (2 * k) ≤ (Nat.factorial k : ℝ) / (z / 2) ^ k * Real.exp (z / 2 * σ ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (z / 2) ^ k)]; linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.exp_pos (-z * σ ^ 2)))
  rw [show Real.exp (-z * σ ^ 2) * ((Nat.factorial k : ℝ) / (z / 2) ^ k *
      Real.exp (z / 2 * σ ^ 2)) = (Nat.factorial k : ℝ) / (z / 2) ^ k *
      (Real.exp (-z * σ ^ 2) * Real.exp (z / 2 * σ ^ 2)) by ring, ← Real.exp_add,
    show -z * σ ^ 2 + z / 2 * σ ^ 2 = -(z / 2) * σ ^ 2 by ring] at h4
  exact h4

private lemma integrable_exp_neg_mul_sq_mul_pow_even {z : ℝ} (hz : 0 < z) (k : ℕ) :
    Integrable (fun σ : ℝ ↦ Real.exp (-z * σ ^ 2) * σ ^ (2 * k)) volume :=
  ((integrable_exp_neg_mul_sq (half_pos hz)).const_mul
    ((Nat.factorial k : ℝ) / (z / 2) ^ k)).mono' (by fun_prop) (Eventually.of_forall fun σ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (le_of_lt (Real.exp_pos _)) (by rw [pow_mul]; positivity))]
    exact exp_neg_mul_sq_mul_pow_even_le hz k σ)

private lemma tendsto_exp_neg_mul_sq_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ Real.exp (-c * σ ^ 2)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp <|
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) (tendsto_pow_atTop (by norm_num))

private lemma tendsto_exp_neg_mul_sq_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ Real.exp (-c * σ ^ 2)) atBot (𝓝 0) := by
  simpa only [Function.comp_def, neg_sq] using
    (tendsto_exp_neg_mul_sq_atTop hc).comp tendsto_neg_atBot_atTop

private lemma tendsto_pow_mul_exp_neg_mul_sq_atTop {z : ℝ} (hz : 0 < z) (m : ℕ) :
    Tendsto (fun σ : ℝ ↦ -σ ^ (2 * m + 1) * Real.exp (-z * σ ^ 2) / (2 * z)) atTop (𝓝 0) := by
  let C : ℝ := (1 + (Nat.factorial (m + 1) : ℝ) / (z / 2) ^ (m + 1)) / (2 * z)
  refine squeeze_zero_norm (fun σ ↦ ?_) (by
    simpa only [mul_zero] using (tendsto_exp_neg_mul_sq_atTop (half_pos hz)).const_mul C)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_pow, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity : (0 : ℝ) < 2 * z)]
  have hpow : |σ| ^ (2 * m + 1) ≤ 1 + σ ^ (2 * (m + 1)) := by
    by_cases hle : |σ| ≤ 1
    · have : 0 ≤ σ ^ (2 * (m + 1)) := by rw [pow_mul]; positivity
      linarith [pow_le_one₀ (n := 2 * m + 1) (abs_nonneg σ) hle]
    · have h1 := pow_le_pow_right₀ (le_of_lt (not_le.mp hle)) (by omega : 2 * m + 1 ≤ 2 * (m + 1))
      rw [pow_mul, sq_abs, ← pow_mul] at h1; linarith
  have hexp : Real.exp (-z * σ ^ 2) ≤ Real.exp (-(z / 2) * σ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg σ])
  have h2 := exp_neg_mul_sq_mul_pow_even_le hz (m + 1) σ
  have hstep : |σ| ^ (2 * m + 1) * Real.exp (-z * σ ^ 2) ≤
      (1 + (Nat.factorial (m + 1) : ℝ) / (z / 2) ^ (m + 1)) * Real.exp (-(z / 2) * σ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos (-z * σ ^ 2)))]
  simpa only [C, div_mul_eq_mul_div] using
    div_le_div_of_nonneg_right hstep (by positivity : 0 ≤ 2 * z)

private lemma tendsto_pow_mul_exp_neg_mul_sq_atBot {z : ℝ} (hz : 0 < z) (m : ℕ) :
    Tendsto (fun σ : ℝ ↦ -σ ^ (2 * m + 1) * Real.exp (-z * σ ^ 2) / (2 * z)) atBot (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_mul_sq_atTop hz m).neg).comp tendsto_neg_atBot_atTop
  rw [neg_zero] at h
  refine h.congr fun σ ↦ ?_
  simp only [Function.comp_def, neg_sq]; rw [pow_succ, pow_mul, neg_sq, ← pow_mul, pow_succ]; ring

/-! ### Section 4: Gaussian even moments and non-uniform Laplace expansion -/

/-- Gaussian even-moment formula $\int_{-\infty}^\infty e^{-z\sigma^2}\sigma^{2k}\,d\sigma =
\sqrt{\pi/z}\,(1/2)_k / z^k$ for $z > 0$ (Eq. (4.2)). -/
theorem integral_exp_neg_mul_sq_mul_pow_even {z : ℝ} (hz : 0 < z) (k : ℕ) :
    ∫ σ : ℝ, Real.exp (-z * σ ^ 2) * σ ^ (2 * k) =
      Real.sqrt (Real.pi / z) * (pochhammer (1 / 2) k / z ^ k) := by
  induction k with
  | zero =>
    simp only [mul_zero, pow_zero, mul_one, pochhammer_zero, div_one]; exact integral_gaussian z
  | succ k ih =>
    let F : ℝ → ℝ := fun σ ↦ -σ ^ (2 * k + 1) * Real.exp (-z * σ ^ 2) / (2 * z)
    let F' : ℝ → ℝ := fun σ ↦ Real.exp (-z * σ ^ 2) * σ ^ (2 * (k + 1)) -
      ((k : ℝ) + 1 / 2) / z * (Real.exp (-z * σ ^ 2) * σ ^ (2 * k))
    have hderiv : ∀ σ : ℝ, HasDerivAt F (F' σ) σ := fun σ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ (2 * k + 1))
          (-(((2 * k + 1 : ℕ) : ℝ) * σ ^ (2 * k))) σ := by
        simpa only [Nat.add_sub_cancel] using (hasDerivAt_pow (2 * k + 1) σ).fun_neg
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-z * t ^ 2))
          (Real.exp (-z * σ ^ 2) * (-z * (2 * σ))) σ :=
        (by simpa using (hasDerivAt_pow 2 σ).const_mul (-z) :
          HasDerivAt (fun t : ℝ ↦ -z * t ^ 2) (-z * (2 * σ)) σ).exp
      refine ((h1.mul h2).div_const (2 * z)).congr_deriv ?_; dsimp only [F']
      rw [show σ ^ (2 * (k + 1)) = σ ^ (2 * k + 1) * σ by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]]
      push_cast; field_simp [ne_of_gt hz]; ring
    have hint1 := integrable_exp_neg_mul_sq_mul_pow_even hz (k + 1)
    have hint0 := (integrable_exp_neg_mul_sq_mul_pow_even hz k).const_mul (((k : ℝ) + 1 / 2) / z)
    have hzero : ∫ σ : ℝ, F' σ = 0 := by
      simpa only [sub_self] using integral_of_hasDerivAt_of_tendsto hderiv (hint1.sub hint0)
        (tendsto_pow_mul_exp_neg_mul_sq_atBot hz k) (tendsto_pow_mul_exp_neg_mul_sq_atTop hz k)
    rw [integral_sub hint1 hint0, integral_const_mul] at hzero
    rw [show ∫ σ : ℝ, Real.exp (-z * σ ^ 2) * σ ^ (2 * (k + 1)) =
        ((k : ℝ) + 1 / 2) / z * ∫ σ : ℝ, Real.exp (-z * σ ^ 2) * σ ^ (2 * k) by linarith,
      ih, pochhammer_half_succ, pow_succ]
    field_simp [ne_of_gt hz, pow_ne_zero k (ne_of_gt hz)]

private lemma abs_integral_sub_sum_le_of_rem {N : ℕ} {z C : ℝ} {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hz1 : 1 ≤ z) (hC : 0 ≤ C)
    (hf : Integrable (fun σ ↦ Real.exp (-z * σ ^ 2) * f σ) volume)
    (hrem : ∀ σ : ℝ, |f σ - ∑ k ∈ Finset.range N, a k * σ ^ (2 * k)| ≤
      C * (σ ^ (2 * N) + σ ^ (4 * N))) :
    |(∫ σ : ℝ, Real.exp (-z * σ ^ 2) * f σ) -
      Real.sqrt (Real.pi / z) * ∑ k ∈ Finset.range N, a k * pochhammer (1 / 2) k / z ^ k| ≤
      C * (pochhammer (1 / 2) N + pochhammer (1 / 2) (2 * N)) *
        Real.sqrt (Real.pi / z) / z ^ N := by
  have hz : 0 < z := by linarith
  have hint4 : Integrable (fun σ : ℝ ↦ Real.exp (-z * σ ^ 2) * σ ^ (4 * N)) volume := by
    simpa only [show 2 * (2 * N) = 4 * N by ring] using
      integrable_exp_neg_mul_sq_mul_pow_even hz (2 * N)
  have hsum_fn : (fun σ : ℝ ↦ Real.exp (-z * σ ^ 2) * ∑ k ∈ Finset.range N, a k * σ ^ (2 * k)) =
      fun σ ↦ ∑ k ∈ Finset.range N, a k * (Real.exp (-z * σ ^ 2) * σ ^ (2 * k)) := by
    ext σ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hk_int : ∀ k ∈ Finset.range N,
      Integrable (fun σ ↦ a k * (Real.exp (-z * σ ^ 2) * σ ^ (2 * k))) volume := fun k _ ↦
    (integrable_exp_neg_mul_sq_mul_pow_even hz k).const_mul _
  have hsum_eq : ∫ σ : ℝ, Real.exp (-z * σ ^ 2) * ∑ k ∈ Finset.range N, a k * σ ^ (2 * k) =
      Real.sqrt (Real.pi / z) * ∑ k ∈ Finset.range N, a k * pochhammer (1 / 2) k / z ^ k := by
    rw [hsum_fn, integral_finsetSum _ hk_int, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_const_mul, integral_exp_neg_mul_sq_mul_pow_even hz k]; ring
  rw [← hsum_eq, ← integral_sub hf (hsum_fn ▸ integrable_finsetSum _ hk_int)]
  have h1 : |∫ σ : ℝ, (Real.exp (-z * σ ^ 2) * f σ -
      Real.exp (-z * σ ^ 2) * ∑ k ∈ Finset.range N, a k * σ ^ (2 * k))| ≤
      ∫ σ : ℝ, C * (Real.exp (-z * σ ^ 2) * σ ^ (2 * N) +
        Real.exp (-z * σ ^ 2) * σ ^ (4 * N)) :=
    abs_integral_le_integral_abs.trans <|
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (((integrable_exp_neg_mul_sq_mul_pow_even hz N).add hint4).const_mul C)
        (Eventually.of_forall fun σ ↦ by
          dsimp only; rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
          linarith [mul_le_mul_of_nonneg_left (hrem σ) (le_of_lt (Real.exp_pos (-z * σ ^ 2)))])
  rw [integral_const_mul, integral_add (integrable_exp_neg_mul_sq_mul_pow_even hz N) hint4,
    integral_exp_neg_mul_sq_mul_pow_even hz N,
    show (fun σ : ℝ ↦ Real.exp (-z * σ ^ 2) * σ ^ (4 * N)) =
      fun σ ↦ Real.exp (-z * σ ^ 2) * σ ^ (2 * (2 * N)) by ext σ; congr 2; ring,
    integral_exp_neg_mul_sq_mul_pow_even hz (2 * N)] at h1
  have hdiv : pochhammer (1 / 2) (2 * N) / z ^ (2 * N) ≤
      pochhammer (1 / 2) (2 * N) / z ^ N :=
    div_le_div_of_nonneg_left (le_of_lt (pochhammer_pos (a := 1 / 2) (by norm_num) (2 * N)))
      (pow_pos hz N) (pow_le_pow_right₀ hz1 (by omega))
  have hsq : 0 ≤ Real.sqrt (Real.pi / z) := Real.sqrt_nonneg _
  rw [show C * (pochhammer (1 / 2) N + pochhammer (1 / 2) (2 * N)) * Real.sqrt (Real.pi / z) /
      z ^ N = C * (Real.sqrt (Real.pi / z) * (pochhammer (1 / 2) N / z ^ N) +
      Real.sqrt (Real.pi / z) * (pochhammer (1 / 2) (2 * N) / z ^ N)) by ring]
  exact h1.trans (by gcongr)

private lemma integrable_nigIntegralU_of_neg {z : ℝ} {ρ : ℂ} (hz : 0 < z) (hρ : (ρ ^ 2).re < 0) :
    Integrable (fun σ : ℝ ↦ Real.exp (-z * σ ^ 2) *
      (1 / ((σ ^ 2 - (ρ ^ 2).re) * Real.sqrt (1 + σ ^ 2)))) volume := by
  have hden : ∀ σ : ℝ, 0 < (σ ^ 2 - (ρ ^ 2).re) * Real.sqrt (1 + σ ^ 2) := fun σ ↦
    mul_pos (by linarith [sq_nonneg σ]) (Real.sqrt_pos.mpr (by positivity))
  refine ((integrable_exp_neg_mul_sq hz).const_mul (-(ρ ^ 2).re)⁻¹).mono'
    ((Continuous.mul (by fun_prop)
      (continuous_const.div (by fun_prop) fun σ ↦ ne_of_gt (hden σ))).aestronglyMeasurable)
    (Eventually.of_forall fun σ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_one, abs_of_pos (Real.exp_pos _),
    abs_of_pos (hden σ), mul_one_div, mul_comm _ (Real.exp _), ← div_eq_mul_inv]
  have hsq : 1 ≤ Real.sqrt (1 + σ ^ 2) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg σ]))
  exact div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (by linarith)
    (by nlinarith [sq_nonneg σ])

/-- Non-uniform Laplace error bound for $U(\rho, z)$ (Eq. (4.2)). -/
theorem exists_bound_nigIntegralU_sub_nigAsympSumU (N : ℕ) :
    ∃ C ≥ 0, ∀ (ρ : ℂ) (z : ℝ), (ρ ^ 2).re ≤ -1 / 4 → 1 ≤ z →
      |nigIntegralU ρ z - nigAsympSumU N ρ z| ≤ C * Real.sqrt (Real.pi / z) / z ^ N := by
  obtain ⟨C_N, hCN, hrem⟩ := exists_taylor_remainder_bound_nigCoeffU N
  have hpN := le_of_lt (pochhammer_pos (a := 1 / 2) (by norm_num) N)
  have hp2N := le_of_lt (pochhammer_pos (a := 1 / 2) (by norm_num) (2 * N))
  refine ⟨C_N * (pochhammer (1 / 2) N + pochhammer (1 / 2) (2 * N)), by positivity,
    fun ρ z hρ hz1 ↦ ?_⟩
  rw [nigIntegralU_def, nigAsympSumU_def,
    show (fun σ : ℝ ↦ Real.exp (-z * σ ^ 2) / ((σ ^ 2 - (ρ ^ 2).re) * Real.sqrt (1 + σ ^ 2))) =
      fun σ ↦ Real.exp (-z * σ ^ 2) * (1 / ((σ ^ 2 - (ρ ^ 2).re) * Real.sqrt (1 + σ ^ 2))) by
      ext σ; ring]
  exact abs_integral_sub_sum_le_of_rem hz1 hCN
    (integrable_nigIntegralU_of_neg (by linarith) (by linarith)) (fun σ ↦ hrem ρ σ hρ)

/-- Non-uniform Laplace expansion of $U(\rho, z)$ as $z \to \infty$ (Eq. (4.2)). -/
theorem isBigO_nigIntegralU_sub_nigAsympSumU (N : ℕ) {ρ : ℂ} (hρ : (ρ ^ 2).re ≤ -1 / 4) :
    (fun z : ℝ ↦ nigIntegralU ρ z - nigAsympSumU N ρ z) =O[atTop]
      (fun z : ℝ ↦ Real.sqrt (Real.pi / z) / z ^ N) := by
  obtain ⟨C, _, hbd⟩ := exists_bound_nigIntegralU_sub_nigAsympSumU N
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_ge_atTop (1 : ℝ) |>.mono fun z hz ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith) N))]
  simpa only [mul_div_assoc] using hbd ρ z hρ hz

/-! ### Section 4.1: Cauchy-Gaussian integral, Faddeeva function, and $V(\rho, z)$ -/

/-- Cauchy-Gaussian integral $\int_{-\infty}^\infty \frac{e^{-t^2}}{t^2+a^2}\,dt =
\frac{\pi}{a} e^{a^2}\mathrm{erfc}(a)$ for $a > 0$ (Eqs. (4.4)–(4.5)). -/
theorem integral_exp_neg_sq_div_sq_add {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, Real.exp (-t ^ 2) / (t ^ 2 + a ^ 2) =
      Real.pi / a * Real.exp (a ^ 2) * TauCeti.Real.erfc a := by
  let J : ℝ → ℝ := fun x ↦ ∫ u : ℝ, Real.exp (-x ^ 2 * (1 + u ^ 2)) / (1 + u ^ 2)
  have hJ_int : ∀ x : ℝ, Integrable (fun u : ℝ ↦
      Real.exp (-x ^ 2 * (1 + u ^ 2)) / (1 + u ^ 2)) volume := fun x ↦
    integrable_inv_one_add_sq.mono'
      ((Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _),
          abs_of_pos (by positivity : (0 : ℝ) < 1 + u ^ 2), ← one_div]
        exact div_le_div_of_nonneg_right
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x, sq_nonneg u])) (by positivity))
  have hJ_deriv : ∀ {x : ℝ}, 0 < x →
      HasDerivAt J (-2 * Real.sqrt Real.pi * Real.exp (-x ^ 2)) x := fun {x} hx ↦ by
    have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun y u ↦ -2 * y * Real.exp (-y ^ 2 * (1 + u ^ 2)))
      (bound := fun u ↦ 3 * x * Real.exp (-(x / 2) ^ 2 * u ^ 2))
      (Metric.ball_mem_nhds x (half_pos hx))
      (Eventually.of_forall fun y ↦ (hJ_int y).aestronglyMeasurable) (hJ_int x) (by fun_prop)
      (Eventually.of_forall fun u y hy ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
        have hy2 : (x / 2) ^ 2 ≤ y ^ 2 := by nlinarith
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
          abs_of_pos (by linarith), abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr
          (by nlinarith [sq_nonneg u, sq_nonneg y])) (le_of_lt (Real.exp_pos _)) (by linarith))
      ((integrable_exp_neg_mul_sq (sq_pos_of_pos (half_pos hx))).const_mul (3 * x))
      (Eventually.of_forall fun u y _ ↦ by
        have hp : HasDerivAt (fun w : ℝ ↦ -w ^ 2 * (1 + u ^ 2)) (-2 * y * (1 + u ^ 2)) y := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using
            ((hasDerivAt_pow 2 y).fun_neg.mul_const (1 + u ^ 2))
        refine ((hp.exp).div_const (1 + u ^ 2)).congr_deriv ?_
        field_simp [show (1 + u ^ 2 : ℝ) ≠ 0 by positivity])
    refine hD.2.congr_deriv ?_
    rw [show (fun u : ℝ ↦ -2 * x * Real.exp (-x ^ 2 * (1 + u ^ 2))) =
        fun u ↦ (-2 * x * Real.exp (-x ^ 2)) * Real.exp (-x ^ 2 * u ^ 2) by
        ext u; rw [mul_assoc (-2 * x), ← Real.exp_add]; congr 2; ring,
      integral_const_mul, integral_gaussian (x ^ 2), Real.sqrt_div (le_of_lt Real.pi_pos),
      Real.sqrt_sq (le_of_lt hx)]
    field_simp [ne_of_gt hx]
  have hD_const : ∀ b : ℝ, a ≤ b →
      J b - Real.pi * TauCeti.Real.erfc b = J a - Real.pi * TauCeti.Real.erfc a := fun b hab ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ J x - Real.pi * TauCeti.Real.erfc x) (f' := fun _ ↦ (0 : ℝ)) (fun x hx ↦ by
        rw [Set.uIcc_of_le hab] at hx
        refine ((hJ_deriv (by linarith [hx.1])).sub
          ((TauCeti.Real.hasDerivAt_erfc x).const_mul Real.pi)).congr_deriv ?_
        have hsq : Real.pi / Real.sqrt Real.pi = Real.sqrt Real.pi := by
          rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)),
            Real.mul_self_sqrt (le_of_lt Real.pi_pos)]
        linear_combination 2 * Real.exp (-x ^ 2) * hsq)
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc; linarith
  have hJ_tendsto : Tendsto J atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun x ↦ ?_) (by
      simpa only [zero_mul] using (tendsto_exp_neg_mul_sq_atTop (c := 1) one_pos).mul_const
        (∫ u : ℝ, (1 + u ^ 2)⁻¹))
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun u ↦ by positivity)]
    simpa only [integral_const_mul] using integral_mono (hJ_int x)
      (integrable_inv_one_add_sq.const_mul _) fun u ↦ by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x, sq_nonneg u])) (by positivity)
  have hDa : J a = Real.pi * TauCeti.Real.erfc a := sub_eq_zero.mp <| tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      ((Filter.eventually_ge_atTop a).mono fun b hb ↦ (hD_const b hb).symm))
    (by simpa only [sub_zero, mul_zero] using
      hJ_tendsto.sub (TauCeti.Real.tendsto_erfc_atTop.const_mul Real.pi))
  have hch := Measure.integral_comp_mul_left (fun t : ℝ ↦ Real.exp (-t ^ 2) / (t ^ 2 + a ^ 2)) a
  simp_rw [show ∀ u : ℝ, Real.exp (-(a * u) ^ 2) / ((a * u) ^ 2 + a ^ 2) =
      (Real.exp (a ^ 2) / a ^ 2) * (Real.exp (-a ^ 2 * (1 + u ^ 2)) / (1 + u ^ 2)) from fun u ↦ by
    rw [show Real.exp (-(a * u) ^ 2) = Real.exp (a ^ 2) * Real.exp (-a ^ 2 * (1 + u ^ 2)) by
        rw [← Real.exp_add]; congr 1; ring,
      show (a * u) ^ 2 + a ^ 2 = a ^ 2 * (1 + u ^ 2) by ring]
    field_simp [ne_of_gt ha, show (1 + u ^ 2 : ℝ) ≠ 0 by positivity]] at hch
  rw [integral_const_mul, smul_eq_mul, abs_of_pos (inv_pos.mpr ha)] at hch
  have h1 := congr_arg (a * ·) hch
  rw [← mul_assoc a a⁻¹, mul_inv_cancel₀ (ne_of_gt ha), one_mul] at h1
  rw [← h1, show ∫ u : ℝ, Real.exp (-a ^ 2 * (1 + u ^ 2)) / (1 + u ^ 2) = J a from rfl, hDa]
  field_simp [ne_of_gt ha]

private lemma ofReal_sub_ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) (t : ℝ) :
    (t : ℂ) - w ≠ 0 := fun h0 ↦ by
  have := congr_arg Complex.im h0
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at this; linarith

private lemma norm_exp_neg_sq_div_pow_le {w : ℂ} (hw : 0 < w.im) (n : ℕ) (t : ℝ) :
    ‖Complex.exp (-(t : ℂ) ^ 2) / ((t : ℂ) - w) ^ n‖ ≤ (w.im ^ n)⁻¹ * Real.exp (-1 * t ^ 2) := by
  rw [norm_div, norm_pow, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    show -(t ^ 2) = -1 * t ^ 2 by ring, mul_comm _ (Real.exp _), ← div_eq_mul_inv]
  have hlb : w.im ≤ ‖(t : ℂ) - w‖ := by
    have := Complex.abs_im_le_norm ((t : ℂ) - w)
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hw] at this
    exact this
  exact div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (pow_pos hw n)
    (pow_le_pow_left₀ (le_of_lt hw) hlb n)

private lemma integrable_complex_exp_neg_sq_div {w : ℂ} (hw : 0 < w.im) :
    Integrable (fun t : ℝ ↦ Complex.exp (-(t : ℂ) ^ 2) / ((t : ℂ) - w)) volume :=
  ((integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul w.im⁻¹).mono'
    ((Continuous.div (by fun_prop) (by fun_prop)
      fun t ↦ ofReal_sub_ne_zero_of_im_pos hw t).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ by simpa only [pow_one] using norm_exp_neg_sq_div_pow_le hw 1 t)

private lemma integrable_complex_exp_neg_sq_div_sq {w : ℂ} (hw : 0 < w.im) :
    Integrable (fun t : ℝ ↦ Complex.exp (-(t : ℂ) ^ 2) / ((t : ℂ) - w) ^ 2) volume :=
  ((integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (w.im ^ 2)⁻¹).mono'
    ((Continuous.div (by fun_prop) (by fun_prop)
      fun t ↦ pow_ne_zero 2 (ofReal_sub_ne_zero_of_im_pos hw t)).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ norm_exp_neg_sq_div_pow_le hw 2 t)

private lemma integral_complex_exp_neg_sq_div_I :
    ∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2) / ((t : ℂ) - Complex.I) =
      Complex.I * ((Real.pi * Real.exp 1 * TauCeti.Real.erfc 1 : ℝ) : ℂ) := by
  let fre : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2) * t / (t ^ 2 + 1)
  let fim : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2) / (t ^ 2 + 1)
  have hg1 := integrable_exp_neg_mul_sq (b := 1) one_pos
  have hpt : ∀ t : ℝ, Complex.exp (-(t : ℂ) ^ 2) / ((t : ℂ) - Complex.I) =
      (fre t : ℂ) + Complex.I * (fim t : ℂ) := fun t ↦ by
    have hden : (t ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff (ofReal_sub_ne_zero_of_im_pos (w := Complex.I) (by simp) t),
      ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    apply Complex.ext <;>
      (simp only [fre, fim, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.add_im,
        Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, one_mul, zero_sub];
       field_simp [hden]; ring)
  have hfre_int : Integrable fre volume := hg1.mono'
    ((Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, show fre t = _ from rfl, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : (0 : ℝ) < t ^ 2 + 1), show -(t ^ 2) = -1 * t ^ 2 by ring,
        div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (|t| - 1), sq_abs t, Real.exp_pos (-1 * t ^ 2)])
  have hfim_int : Integrable fim volume := hg1.mono'
    ((Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, show fim t = _ from rfl, abs_div, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : (0 : ℝ) < t ^ 2 + 1), show -(t ^ 2) = -1 * t ^ 2 by ring]
      exact div_le_self (le_of_lt (Real.exp_pos _)) (by linarith [sq_nonneg t]))
  have hodd : ∫ t : ℝ, fre t = 0 := by
    have hch := Measure.integral_comp_mul_left fre (-1)
    simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hch
    simp_rw [show ∀ t : ℝ, fre (-t) = -fre t from fun t ↦ by simp only [fre, neg_sq]; ring] at hch
    rw [integral_neg] at hch; linarith
  have hre := Complex.ofRealCLM.integral_comp_comm hfre_int
  have him := Complex.ofRealCLM.integral_comp_comm hfim_int
  simp only [Complex.ofRealCLM_apply] at hre him; simp_rw [hpt]
  rw [integral_add (f := fun t : ℝ ↦ (fre t : ℂ)) (g := fun t : ℝ ↦ Complex.I * (fim t : ℂ))
      hfre_int.ofReal (hfim_int.ofReal.const_mul Complex.I),
    integral_const_mul, hre, him, hodd, Complex.ofReal_zero, zero_add]
  have h1 := integral_exp_neg_sq_div_sq_add (a := 1) one_pos; simp only [one_pow, div_one] at h1
  rw [show (∫ t : ℝ, fim t) = Real.pi * Real.exp 1 * TauCeti.Real.erfc 1 from h1]

/-- Integral representation $w(z) = \frac{1}{\pi i}\int_{-\infty}^\infty \frac{e^{-t^2}}{t-z}\,dt$
for $\mathrm{Im}\, z > 0$ (Eq. (4.4)). -/
theorem faddeevaW_eq_integral {z : ℂ} (hz : 0 < z.im) :
    faddeevaW z = 1 / (Real.pi * Complex.I) *
      ∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2) / ((t : ℂ) - z) := by
  let E : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ) ^ 2)
  let K : ℂ → ℂ := fun w ↦ ∫ t : ℝ, E t / ((t : ℂ) - w)
  let H : ℂ → ℂ := fun w ↦ Complex.exp (w ^ 2) * (1 / (Real.pi * Complex.I) * K w)
  have hE_eq : E = fun t : ℝ ↦ ((Real.exp (-1 * t ^ 2) : ℝ) : ℂ) := by
    ext t; dsimp only [E]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp]; ring_nf
  have hint_E : Integrable E volume := hE_eq ▸ (integrable_exp_neg_mul_sq (b := 1) one_pos).ofReal
  have hint_g : ∫ t : ℝ, E t = (Real.sqrt Real.pi : ℂ) := by
    have h2 := Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_mul_sq (b := 1) one_pos)
    simp only [Complex.ofRealCLM_apply] at h2; rw [hE_eq, h2, integral_gaussian (1 : ℝ), div_one]
  have hK_deriv : ∀ {w : ℂ}, 0 < w.im →
      HasDerivAt K (-2 * (Real.sqrt Real.pi : ℂ) - 2 * w * K w) w := fun {w} hw ↦ by
    have hball_im : ∀ {u : ℂ}, u ∈ Metric.ball w (w.im / 2) → w.im / 2 < u.im := fun {u} hu ↦ by
      rw [Metric.mem_ball, Complex.dist_eq] at hu
      have := (Complex.abs_im_le_norm (u - w)).trans_lt hu
      rw [Complex.sub_im, abs_lt] at this; linarith
    have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u t ↦ E t / ((t : ℂ) - u)) (F' := fun u t ↦ E t / ((t : ℂ) - u) ^ 2)
      (bound := fun t ↦ ((w.im / 2) ^ 2)⁻¹ * Real.exp (-1 * t ^ 2))
      (Metric.ball_mem_nhds w (half_pos hw))
      (Filter.Eventually.mono (Metric.ball_mem_nhds w (half_pos hw)) fun u hu ↦
        (integrable_complex_exp_neg_sq_div (by linarith [hball_im hu])).aestronglyMeasurable)
      (integrable_complex_exp_neg_sq_div hw)
      (integrable_complex_exp_neg_sq_div_sq hw).aestronglyMeasurable
      (Eventually.of_forall fun t u hu ↦
        (norm_exp_neg_sq_div_pow_le (by linarith [hball_im hu]) 2 t).trans <|
          mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos (half_pos hw))
            (by nlinarith [hball_im hu, half_pos hw])) (le_of_lt (Real.exp_pos _)))
      ((integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul _)
      (Eventually.of_forall fun t u hu ↦ by
        have hne := ofReal_sub_ne_zero_of_im_pos (w := u) (by linarith [hball_im hu]) t
        refine (((hasDerivAt_id' u).const_sub (t : ℂ)).inv hne |>.const_mul (E t)).congr_deriv ?_
        field_simp [hne])
    refine hD.2.congr_deriv ?_
    have hG_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -E s / ((s : ℂ) - w))
        (2 * E t + 2 * w * (E t / ((t : ℂ) - w)) + E t / ((t : ℂ) - w) ^ 2) t := fun t ↦ by
      have hne := ofReal_sub_ne_zero_of_im_pos hw t
      have hc : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have he : HasDerivAt (fun s : ℝ ↦ -E s) (-(E t * (-(2 * (t : ℂ))))) t :=
        ((by simpa using (hc.pow 2).fun_neg :
          HasDerivAt (fun s : ℝ ↦ -(s : ℂ) ^ 2) (-(2 * (t : ℂ))) t).cexp).fun_neg
      refine (he.div (hc.sub_const w) hne).congr_deriv ?_; field_simp [hne]; ring
    have hG_norm : ∀ t : ℝ, ‖-E t / ((t : ℂ) - w)‖ ≤ w.im⁻¹ * Real.exp (-1 * t ^ 2) := fun t ↦ by
      simpa only [E, neg_div, norm_neg, pow_one] using norm_exp_neg_sq_div_pow_le hw 1 t
    have h1 : Integrable (fun t : ℝ ↦ 2 * E t) volume := hint_E.const_mul 2
    have h2 : Integrable (fun t : ℝ ↦ 2 * w * (E t / ((t : ℂ) - w))) volume :=
      (integrable_complex_exp_neg_sq_div hw).const_mul (2 * w)
    have h3 : Integrable (fun t : ℝ ↦ E t / ((t : ℂ) - w) ^ 2) volume :=
      integrable_complex_exp_neg_sq_div_sq hw
    have h12 : Integrable (fun t : ℝ ↦ 2 * E t + 2 * w * (E t / ((t : ℂ) - w))) volume := h1.add h2
    have hG0 :
        ∫ t : ℝ, (2 * E t + 2 * w * (E t / ((t : ℂ) - w)) + E t / ((t : ℂ) - w) ^ 2) = 0 := by
      simpa only [sub_self] using integral_of_hasDerivAt_of_tendsto hG_deriv (h12.add h3)
        (squeeze_zero_norm hG_norm (by
          simpa only [mul_zero] using (tendsto_exp_neg_mul_sq_atBot (c := 1) one_pos).const_mul _))
        (squeeze_zero_norm hG_norm (by
          simpa only [mul_zero] using (tendsto_exp_neg_mul_sq_atTop (c := 1) one_pos).const_mul _))
    rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
      hint_g] at hG0
    dsimp only [E, K] at hG0 ⊢; linear_combination hG0
  have hH_deriv : ∀ {w : ℂ}, 0 < w.im →
      HasDerivAt (fun u ↦ H u - (1 - Complex.erf (-Complex.I * u))) 0 w := fun {w} hw ↦ by
    have h1 : HasDerivAt (fun u : ℂ ↦ Complex.exp (u ^ 2)) (Complex.exp (w ^ 2) * (2 * w)) w := by
      simpa using (hasDerivAt_pow 2 w).cexp
    have h3 := ((Complex.hasDerivAt_erf (-Complex.I * w)).const_sub 1).comp w
      (by simpa using (hasDerivAt_id' w).const_mul (-Complex.I) :
        HasDerivAt (fun u : ℂ ↦ -Complex.I * u) (-Complex.I) w)
    refine ((h1.mul ((hK_deriv hw).const_mul (1 / (Real.pi * Complex.I)))).sub h3).congr_deriv ?_
    have hpi : (Real.pi : ℂ) = (Real.sqrt Real.pi : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)]
    rw [show ((-Complex.I * w) ^ 2 : ℂ) = -(w ^ 2) by rw [mul_pow, neg_sq, Complex.I_sq]; ring,
      neg_neg]
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos),
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)), Complex.I_ne_zero]
    rw [hpi, Complex.I_sq]; ring
  let γ : ℝ → ℂ := fun s ↦ Complex.I + (s : ℂ) * (z - Complex.I)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ ↦ H (γ t) - (1 - Complex.erf (-Complex.I * γ t))) (f' := fun _ ↦ (0 : ℂ))
    (fun s hs ↦ by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have hγim : 0 < (γ s).im := by
        dsimp only [γ]; simp only [Complex.add_im, Complex.I_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.I_re, zero_mul, add_zero]
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos; · norm_num
        · nlinarith [hs.2]
      simpa only [Function.comp_def, smul_zero] using (hH_deriv hγim).scomp s (by
        simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const
          (z - Complex.I)).const_add Complex.I : HasDerivAt γ (z - Complex.I) s))
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, γ, Complex.ofReal_one, one_mul, add_sub_cancel,
    Complex.ofReal_zero, zero_mul, add_zero] at hftc
  have hHI : H Complex.I = 1 - Complex.erf (-Complex.I * Complex.I) := by
    dsimp only [H, K, E]
    rw [integral_complex_exp_neg_sq_div_I,
      show -Complex.I * Complex.I = (1 : ℂ) by rw [neg_mul, Complex.I_mul_I, neg_neg],
      Complex.I_sq, show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, Complex.erf_ofReal, TauCeti.Real.erfc_def]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos), Complex.I_ne_zero]
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [hHI, sub_self] at hftc
  have hHz : H z = 1 - Complex.erf (-Complex.I * z) := sub_eq_zero.mp (by linear_combination -hftc)
  rw [faddeevaW_def, ← hHz]; dsimp only [H, K, E]
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- Closed form of $V(\rho, z)$ via `erfc` for $\mathrm{Re}\,\rho = 0, \mathrm{Im}\,\rho < 0, z > 0$
(Eq. (4.5)). -/
theorem nigIntegralV_eq_erfc {ρ : ℂ} {z : ℝ} (hre : ρ.re = 0) (him : ρ.im < 0) (hz : 0 < z) :
    nigIntegralV ρ z =
      Real.pi / (Complex.I * ρ).re * Real.exp (-z * (ρ ^ 2).re) *
        TauCeti.Real.erfc ((Complex.I * ρ).re * Real.sqrt z) := by
  let c : ℝ := -ρ.im; have hc : 0 < c := by dsimp only [c]; linarith
  have hsqz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  rw [nigIntegralV_def, show (Complex.I * ρ).re = c by simp [c],
    show (ρ ^ 2).re = -c ^ 2 by rw [sq, Complex.mul_re, hre]; simp [c, sq]]
  have hch := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Real.exp (-t ^ 2) / (t ^ 2 + (c * Real.sqrt z) ^ 2)) (Real.sqrt z)
  simp_rw [show ∀ σ : ℝ,
      Real.exp (-(Real.sqrt z * σ) ^ 2) / ((Real.sqrt z * σ) ^ 2 + (c * Real.sqrt z) ^ 2) =
      (1 / z) * (Real.exp (-z * σ ^ 2) / (σ ^ 2 - -c ^ 2)) from fun σ ↦ by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hz), show -(z * σ ^ 2) = -z * σ ^ 2 by ring,
      sub_neg_eq_add, show z * σ ^ 2 + c ^ 2 * z = z * (σ ^ 2 + c ^ 2) by ring]
    field_simp [ne_of_gt hz, show (σ ^ 2 + c ^ 2 : ℝ) ≠ 0 by positivity]] at hch
  rw [integral_const_mul, smul_eq_mul, abs_of_pos (inv_pos.mpr hsqz),
    integral_exp_neg_sq_div_sq_add (mul_pos hc hsqz)] at hch
  have h1 := congr_arg (z * ·) hch
  rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hz), one_mul] at h1
  rw [h1, mul_pow, Real.sq_sqrt (le_of_lt hz), show -z * -c ^ 2 = c ^ 2 * z by ring]
  field_simp [ne_of_gt hc, ne_of_gt hsqz]; rw [Real.sq_sqrt (le_of_lt hz)]

/-- Amended Faddeeva form $V(\rho, z) = \frac{\pi}{i \rho} w(-\rho \sqrt{z})$ (Eq. (4.5)). -/
theorem nigIntegralV_eq_faddeevaW_neg {ρ : ℂ} {z : ℝ} (hre : ρ.re = 0) (him : ρ.im < 0)
    (hz : 0 < z) :
    ((nigIntegralV ρ z : ℝ) : ℂ) =
      Real.pi / (Complex.I * ρ) * faddeevaW (-ρ * (Real.sqrt z : ℂ)) := by
  rw [nigIntegralV_eq_erfc hre him hz, faddeevaW_def]
  have hρ : ρ = ((ρ.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
  rw [show -(-ρ * (Real.sqrt z : ℂ)) ^ 2 = ((-z * (ρ ^ 2).re : ℝ) : ℂ) by
      rw [hρ, neg_mul, mul_pow, neg_sq, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
        ← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hz)]
      apply Complex.ext <;> simp [sq]; ring,
    show -Complex.I * (-ρ * (Real.sqrt z : ℂ)) = (((Complex.I * ρ).re * Real.sqrt z : ℝ) : ℂ) by
      rw [hρ]; apply Complex.ext <;> simp,
    Complex.erf_ofReal, TauCeti.Real.erfc_def, ← Complex.ofReal_exp,
    show (Complex.I * ρ).re = -ρ.im by simp,
    show Complex.I * ρ = ((-ρ.im : ℝ) : ℂ) by rw [hρ]; apply Complex.ext <;> simp]
  push_cast; ring

/-- Counterexample to the literal Faddeeva sign in Eq. (4.5) (`\label{eq:asy07}`,
`NIG03arXivRev1_.tex:378-380`) at $\rho = -i, z = 1$. -/
theorem nigIntegralV_ne_faddeevaW_literal :
    ((nigIntegralV (-Complex.I) 1 : ℝ) : ℂ) ≠
      Real.pi / (Complex.I * (-Complex.I)) * faddeevaW ((-Complex.I) * (Real.sqrt 1 : ℂ)) := by
  intro heq
  have h1 := nigIntegralV_eq_erfc (ρ := -Complex.I) (z := 1) (by simp) (by simp) one_pos
  have hI : Complex.I * (-Complex.I) = 1 := by simp
  rw [hI, show ((-Complex.I) ^ 2).re = -1 by simp [sq]] at h1
  simp only [Complex.one_re, div_one, neg_mul, one_mul, neg_neg, Real.sqrt_one, mul_one] at h1
  rw [h1, faddeevaW_def, hI, div_one, Real.sqrt_one, Complex.ofReal_one, mul_one,
    show -(-Complex.I) ^ 2 = ((1 : ℝ) : ℂ) by simp [sq],
    show -Complex.I * (-Complex.I) = ((-1 : ℝ) : ℂ) by simp, Complex.erf_ofReal,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← TauCeti.Real.erfc_def, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul] at heq
  have hre := Complex.ofReal_injective heq
  exact ne_of_lt (TauCeti.Real.strictAnti_erfc (by norm_num : (-1 : ℝ) < 1))
    (mul_left_cancel₀ (ne_of_gt (mul_pos Real.pi_pos (Real.exp_pos 1))) (by linarith))

/-! ### Section 4.1: Uniform decomposition of $U(\rho, z)$ and connection to $F^\pm, G^+, G, F$ -/

private lemma integrable_exp_neg_mul_sq_mul_nigKernelG {ρ : ℂ} {z : ℝ} (hw : 0 < nigW ρ)
    (hz : 0 < z) :
    Integrable (fun σ : ℝ ↦ Real.exp (-z * σ ^ 2) * nigKernelG σ ρ) volume := by
  simp_rw [nigKernelG_def]
  have hden : ∀ σ : ℝ,
      0 < Real.sqrt (1 + σ ^ 2) * nigW ρ * (Real.sqrt (1 + σ ^ 2) + nigW ρ) := fun σ ↦ by
    have : 0 < Real.sqrt (1 + σ ^ 2) := Real.sqrt_pos.mpr (by positivity); positivity
  refine ((integrable_exp_neg_mul_sq hz).const_mul (nigW ρ * (1 + nigW ρ))⁻¹).mono'
    ((Continuous.mul (by fun_prop)
      (continuous_const.div (by fun_prop) fun σ ↦ ne_of_gt (hden σ))).aestronglyMeasurable)
    (Eventually.of_forall fun σ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos (Real.exp_pos _),
    abs_of_pos (hden σ), mul_comm _ (Real.exp _), ← one_div]
  have hA : 1 ≤ Real.sqrt (1 + σ ^ 2) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg σ]))
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul (le_mul_of_one_le_left (le_of_lt hw) hA) (by linarith) (by positivity)
      (by positivity))) (le_of_lt (Real.exp_pos _))

private lemma integrable_nigIntegralV_integrand {ρ : ℂ} {z : ℝ} (hρ : (ρ ^ 2).re < 0)
    (hz : 0 < z) :
    Integrable (fun σ : ℝ ↦ Real.exp (-z * σ ^ 2) / (σ ^ 2 - (ρ ^ 2).re)) volume := by
  refine ((integrable_exp_neg_mul_sq hz).const_mul (-(ρ ^ 2).re)⁻¹).mono'
    ((Continuous.div (by fun_prop) (by fun_prop) fun σ ↦
      ne_of_gt (by linarith [sq_nonneg σ] : 0 < σ ^ 2 - (ρ ^ 2).re)).aestronglyMeasurable)
    (Eventually.of_forall fun σ ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by linarith [sq_nonneg σ] : 0 < σ ^ 2 - (ρ ^ 2).re),
    mul_comm _ (Real.exp _), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (by linarith)
    (by linarith [sq_nonneg σ])

/-- Exact uniform decomposition of $U(\rho, z)$ into the complementary error function term and the
regularized integral $\int_{-\infty}^\infty e^{-z \sigma^2} g(\sigma, \rho)\,d\sigma$
(Eq. (4.8)). -/
theorem nigIntegralU_eq_erfc_add_integral_nigKernelG {ρ : ℂ} {z : ℝ} (hre : ρ.re = 0)
    (him : ρ.im < 0) (hw : 0 < nigW ρ) (hz : 0 < z) :
    nigIntegralU ρ z =
      Real.pi / ((Complex.I * ρ).re * nigW ρ) * Real.exp (-z * (ρ ^ 2).re) *
          TauCeti.Real.erfc ((Complex.I * ρ).re * Real.sqrt z) +
        ∫ σ : ℝ, Real.exp (-z * σ ^ 2) * nigKernelG σ ρ := by
  have hsqneg : (ρ ^ 2).re < 0 := by rw [sq, Complex.mul_re, hre]; nlinarith [sq_pos_of_neg him]
  rw [nigIntegralU_def]
  simp_rw [show ∀ σ : ℝ, Real.exp (-z * σ ^ 2) / ((σ ^ 2 - (ρ ^ 2).re) * Real.sqrt (1 + σ ^ 2)) =
      Real.exp (-z * σ ^ 2) * nigKernelG σ ρ +
        (1 / nigW ρ) * (Real.exp (-z * σ ^ 2) / (σ ^ 2 - (ρ ^ 2).re)) from fun σ ↦ by
    have h1 := inv_sub_sq_mul_sqrt_eq_nigKernelG_add hw (by linarith [sq_nonneg σ] : σ ^ 2 ≠ _)
    rw [show Real.exp (-z * σ ^ 2) / ((σ ^ 2 - (ρ ^ 2).re) * Real.sqrt (1 + σ ^ 2)) =
        Real.exp (-z * σ ^ 2) * (1 / ((σ ^ 2 - (ρ ^ 2).re) * Real.sqrt (1 + σ ^ 2))) by ring, h1]
    field_simp [ne_of_gt hw, show σ ^ 2 - (ρ ^ 2).re ≠ 0 by linarith [sq_nonneg σ]]]
  rw [integral_add (integrable_exp_neg_mul_sq_mul_nigKernelG hw hz)
      ((integrable_nigIntegralV_integrand hsqneg hz).const_mul _),
    integral_const_mul, ← nigIntegralV_def, nigIntegralV_eq_erfc hre him hz]
  field_simp [ne_of_gt hw, show (Complex.I * ρ).re ≠ 0 by simp; linarith]; ring

private lemma cos_half_diff_pos {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    0 < Real.cos ((nigNu x μ δ - nigTau α β) / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(nigNu_mem_Ioo (x := x) h).1, (nigTau_mem_Ioo h).2],
    by linarith [(nigNu_mem_Ioo (x := x) h).2, (nigTau_mem_Ioo h).1]⟩

private lemma sin_half_diff_pos {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hlt : nigTau α β < nigNu x μ δ) : 0 < Real.sin ((nigNu x μ δ - nigTau α β) / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [(nigNu_mem_Ioo (x := x) h).2, (nigTau_mem_Ioo h).1])

private lemma sin_half_diff_neg {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hgt : nigNu x μ δ < nigTau α β) : Real.sin ((nigNu x μ δ - nigTau α β) / 2) < 0 := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi (x := -((nigNu x μ δ - nigTau α β) / 2))
    (by linarith) (by linarith [(nigNu_mem_Ioo (x := x) h).1, (nigTau_mem_Ioo h).2])
  rw [Real.sin_neg] at h1; linarith

private lemma exp_mul_exp_neg (a : ℝ) : Real.exp a * Real.exp (-a) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- For $\tau < \nu$ ($x < x_0$), the unregularized integral `nigFPlusIntegral` coincides with the
globally smooth pole-regularized form `nigFPlus` (Theorem 3.1 and Eq. (4.8)). -/
theorem nigFPlusIntegral_eq_nigFPlus {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hlt : nigTau α β < nigNu x μ δ) : nigFPlusIntegral x α β μ δ = nigFPlus x α β μ δ := by
  let θ := (nigNu x μ δ - nigTau α β) / 2
  let z := nigLargeParam x α μ δ; let σp := nigSigmaPlus x α β μ δ
  have hsin : 0 < Real.sin θ := sin_half_diff_pos h hlt
  have hcos : 0 < Real.cos θ := cos_half_diff_pos h
  have hre : σp.re = 0 := by dsimp only [σp]; rw [nigSigmaPlus_def]; exact neg_I_mul_ofReal_re _
  have him : σp.im < 0 := by
    dsimp only [σp]; rw [nigSigmaPlus_def, neg_I_mul_ofReal_im]; exact neg_lt_zero.mpr hsin
  have hw : nigW σp = Real.cos θ := nigW_nigSigmaPlus h
  have hIre : (Complex.I * σp).re = Real.sin θ := by
    dsimp only [σp]; rw [nigSigmaPlus_def]; exact I_mul_neg_I_mul_ofReal_re _
  rw [nigFPlusIntegral_def, nigFPlus_def,
    nigIntegralU_eq_erfc_add_integral_nigKernelG hre him (hw.symm ▸ hcos) (nigLargeParam_pos h),
    hw, hIre, nigZetaPlus_def, show nigNu x μ δ - nigTau α β = 2 * θ by dsimp only [θ]; ring,
    show 2 * θ / 2 = θ by ring, Real.sin_two_mul, mul_add]
  congr 1
  rw [show Real.exp (z * (σp ^ 2).re) / (4 * Real.pi) * (2 * Real.sin θ * Real.cos θ) *
      (Real.pi / (Real.sin θ * Real.cos θ) * Real.exp (-z * (σp ^ 2).re) *
        TauCeti.Real.erfc (Real.sin θ * Real.sqrt z)) =
      1 / 2 * (Real.exp (z * (σp ^ 2).re) * Real.exp (-(z * (σp ^ 2).re))) *
        TauCeti.Real.erfc (Real.sin θ * Real.sqrt z) by
      rw [neg_mul]; field_simp [ne_of_gt Real.pi_pos, ne_of_gt hsin, ne_of_gt hcos]; ring,
    exp_mul_exp_neg, mul_one]

/-- For $\nu < \tau$ ($x > x_0$), `nigFPlusIntegral` equals `-nigGPlus` (Observation 4). -/
theorem nigFPlusIntegral_eq_neg_nigGPlus {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hgt : nigNu x μ δ < nigTau α β) : nigFPlusIntegral x α β μ δ = -nigGPlus x α β μ δ := by
  let θ := (nigNu x μ δ - nigTau α β) / 2
  let z := nigLargeParam x α μ δ; let σp := nigSigmaPlus x α β μ δ; let ρ := -σp
  have hsin_neg : Real.sin θ < 0 := sin_half_diff_neg h hgt
  have hcos : 0 < Real.cos θ := cos_half_diff_pos h
  have hρ_eq : ρ = -Complex.I * ((-Real.sin θ : ℝ) : ℂ) := by
    change -nigSigmaPlus x α β μ δ = _; rw [nigSigmaPlus_def, Complex.ofReal_neg, mul_neg]
  have hρ_sq : (ρ ^ 2).re = (σp ^ 2).re := by simp [ρ]
  have hρ_W : nigW ρ = Real.cos θ := by rw [nigW_def, hρ_sq, ← nigW_def, nigW_nigSigmaPlus h]
  have hU_eq : nigIntegralU σp z = nigIntegralU ρ z := by
    rw [nigIntegralU_def, nigIntegralU_def, hρ_sq]
  have hρ_Ire : (Complex.I * ρ).re = -Real.sin θ := by rw [hρ_eq]; exact I_mul_neg_I_mul_ofReal_re _
  rw [nigFPlusIntegral_def, hU_eq, nigIntegralU_eq_erfc_add_integral_nigKernelG
      (by rw [hρ_eq]; exact neg_I_mul_ofReal_re _)
      (by rw [hρ_eq, neg_I_mul_ofReal_im, neg_neg]; exact hsin_neg)
      (hρ_W.symm ▸ hcos) (nigLargeParam_pos h),
    hρ_W, hρ_Ire, hρ_sq, nigGPlus_def, nigFPlus_def, nigZetaPlus_def]
  simp_rw [show ∀ σ : ℝ, nigKernelG σ ρ = nigKernelG σ σp from fun σ ↦ by
    rw [nigKernelG_def, nigKernelG_def, hρ_W, nigW_nigSigmaPlus h]]
  rw [show -Real.sin θ * Real.sqrt z = -(Real.sin θ * Real.sqrt z) by ring,
    TauCeti.Real.erfc_neg, show nigNu x μ δ - nigTau α β = 2 * θ by dsimp only [θ]; ring,
    show 2 * θ / 2 = θ by ring, Real.sin_two_mul, mul_add]
  rw [show Real.exp (z * (σp ^ 2).re) / (4 * Real.pi) * (2 * Real.sin θ * Real.cos θ) *
      (Real.pi / (-Real.sin θ * Real.cos θ) * Real.exp (-z * (σp ^ 2).re) *
        (2 - TauCeti.Real.erfc (Real.sin θ * Real.sqrt z))) =
      -(1 / 2) * (Real.exp (z * (σp ^ 2).re) * Real.exp (-(z * (σp ^ 2).re))) *
        (2 - TauCeti.Real.erfc (Real.sin θ * Real.sqrt z)) by
      rw [neg_mul]; field_simp [ne_of_gt Real.pi_pos, ne_of_lt hsin_neg, ne_of_gt hcos]; ring,
    exp_mul_exp_neg]; ring

/-- **Observation 4** (`NIG03arXivRev1_.tex:525-526`): for $\nu < \tau$ ($x > x_0$), the
shifted-path integral `nigShiftedIntegralG` equals `nigG`. -/
theorem nigShiftedIntegralG_eq_nigG {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hgt : nigNu x μ δ < nigTau α β) :
    nigShiftedIntegralG x α β μ δ = ((nigG x α β μ δ : ℝ) : ℂ) := by
  have hneg : nigShiftedIntegralG x α β μ δ = -nigShiftedIntegralF x α β μ δ := by
    rw [nigShiftedIntegralG_def, nigShiftedIntegralF_def]
    simp_rw [show ∀ s : ℝ, ((Real.exp (-α * nigOmega x μ δ * Real.cosh s) : ℝ) : ℂ) *
        (Complex.sinh ((s : ℂ) + Complex.I * (nigNu x μ δ : ℂ)) /
          (Complex.cosh ((s : ℂ) + Complex.I * (nigNu x μ δ : ℂ)) -
            ((Real.cos (nigTau α β) : ℝ) : ℂ))) =
        -(((Real.exp (-α * nigOmega x μ δ * Real.cosh s) : ℝ) : ℂ) *
          (Complex.sinh ((s : ℂ) + Complex.I * (nigNu x μ δ : ℂ)) /
            (((Real.cos (nigTau α β) : ℝ) : ℂ) -
              Complex.cosh ((s : ℂ) + Complex.I * (nigNu x μ δ : ℂ))))) from fun s ↦ by
      rw [← mul_neg, ← div_neg, neg_sub]]
    rw [integral_neg]; ring
  rw [hneg, thm01_nigShiftedIntegralF_eq_add h (ne_of_gt hgt),
    nigFPlusIntegral_eq_neg_nigGPlus h hgt, nigGPlus_def, nigG_def, nigF_def]
  push_cast; ring

/-- For $\tau < \nu$ ($x < x_0$), the shifted-path integral `nigShiftedIntegralF` equals `nigF`. -/
theorem nigShiftedIntegralF_eq_nigF {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hlt : nigTau α β < nigNu x μ δ) :
    nigShiftedIntegralF x α β μ δ = ((nigF x α β μ δ : ℝ) : ℂ) := by
  rw [thm01_nigShiftedIntegralF_eq_add h (ne_of_lt hlt),
    nigFPlusIntegral_eq_nigFPlus h hlt, nigF_def]

/-! ### Section 4.1: Uniform asymptotic expansion of $U(\rho, z)$ (Eq. (4.10)) -/

private theorem exists_bound_integral_nigKernelG_sub_sum (N : ℕ) :
    ∃ C ≥ 0, ∀ (ρ : ℂ) (z : ℝ), 1 / 2 ≤ nigW ρ → nigW ρ ≤ 1 → 1 ≤ z →
      |(∫ σ : ℝ, Real.exp (-z * σ ^ 2) * nigKernelG σ ρ) -
        nigKernelGZero ρ * Real.sqrt (Real.pi / z) *
          ∑ k ∈ Finset.range N, nigCoeffD k (nigW ρ) / z ^ k| ≤
        C * Real.sqrt (Real.pi / z) / z ^ N := by
  obtain ⟨C_N, hCN, hrem⟩ := exists_taylor_remainder_bound_nigKernelG N
  have hpN := le_of_lt (pochhammer_pos (a := 1 / 2) (by norm_num) N)
  have hp2N := le_of_lt (pochhammer_pos (a := 1 / 2) (by norm_num) (2 * N))
  refine ⟨C_N * (pochhammer (1 / 2) N + pochhammer (1 / 2) (2 * N)), by positivity,
    fun ρ z hw1 hw2 hz1 ↦ ?_⟩
  rw [show nigKernelGZero ρ * Real.sqrt (Real.pi / z) *
        ∑ k ∈ Finset.range N, nigCoeffD k (nigW ρ) / z ^ k =
      Real.sqrt (Real.pi / z) * ∑ k ∈ Finset.range N,
        (nigKernelGZero ρ * nigCoeffC k (nigW ρ)) * pochhammer (1 / 2) k / z ^ k by
      rw [mul_comm (nigKernelGZero ρ), mul_assoc, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [nigCoeffD_def]; ring]
  refine abs_integral_sub_sum_le_of_rem hz1 hCN
    (integrable_exp_neg_mul_sq_mul_nigKernelG (by linarith) (by linarith)) fun σ ↦ ?_
  have h1 := hrem ρ σ hw1 hw2; rw [Finset.mul_sum] at h1
  convert h1 using 2; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Uniform error bound for the complementary-error-function asymptotic expansion of $U(\rho, z)$
on $1 / 2 \le w(\rho) \le 1$ and $z \ge 1$ (Eq. (4.10)). -/
theorem exists_bound_nigIntegralU_sub_nigUniformAsympU (N : ℕ) :
    ∃ C ≥ 0, ∀ (ρ : ℂ) (z : ℝ), ρ.re = 0 → ρ.im < 0 →
      1 / 2 ≤ nigW ρ → nigW ρ ≤ 1 → 1 ≤ z →
      |nigIntegralU ρ z - nigUniformAsympU N ρ z| ≤ C * Real.sqrt (Real.pi / z) / z ^ N := by
  obtain ⟨C, hC, hbd⟩ := exists_bound_integral_nigKernelG_sub_sum N
  refine ⟨C, hC, fun ρ z hre him hw1 hw2 hz1 ↦ ?_⟩
  rw [nigIntegralU_eq_erfc_add_integral_nigKernelG hre him (by linarith) (by linarith),
    nigUniformAsympU_def, add_sub_add_left_eq_sub]
  exact hbd ρ z hw1 hw2 hz1

/-- Uniform asymptotic expansion of $U(\rho, z)$ as $z \to \infty$ (Eq. (4.10)). -/
theorem isBigO_nigIntegralU_sub_nigUniformAsympU (N : ℕ) {ρ : ℂ} (hre : ρ.re = 0)
    (him : ρ.im < 0) (hw1 : 1 / 2 ≤ nigW ρ) (hw2 : nigW ρ ≤ 1) :
    (fun z : ℝ ↦ nigIntegralU ρ z - nigUniformAsympU N ρ z) =O[atTop]
      (fun z : ℝ ↦ Real.sqrt (Real.pi / z) / z ^ N) := by
  obtain ⟨C, _, hbd⟩ := exists_bound_nigIntegralU_sub_nigUniformAsympU N
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_ge_atTop (1 : ℝ) |>.mono fun z hz ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith) N))]
  simpa only [mul_div_assoc] using hbd ρ z hre him hw1 hw2 hz

/-! ### Section 4.1: Simplifications Eqs. (4.13) and (4.16) and Source-Note Counterexamples -/

private lemma sin_mul_neg_inv_cos_mul_one_add_cos {θ : ℝ} (hcos : 0 < Real.cos θ)
    (hcos2 : 0 < Real.cos (θ / 2)) :
    Real.sin (2 * θ) * (-1 / (Real.cos θ * (1 + Real.cos θ))) = -2 * Real.tan (θ / 2) := by
  have h1 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
  have h2 : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
    have hc := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hc; linarith
  rw [Real.sin_two_mul, h1, h2, Real.tan_eq_sin_div_cos]
  field_simp [ne_of_gt hcos, ne_of_gt hcos2]

private lemma sin_two_div_neg_I_sin_cos {θ : ℝ} (hs : Real.sin θ ≠ 0) (hc : Real.cos θ ≠ 0) :
    ((Real.sin (2 * θ) : ℝ) : ℂ) / ((-Complex.I * (Real.sin θ : ℂ)) * (Real.cos θ : ℂ)) =
      2 * Complex.I := by
  rw [Real.sin_two_mul]; simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hs)) (Complex.ofReal_ne_zero.mpr hc))]
  linear_combination (2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) * Complex.I_sq

/-- Prefactor simplification $\sin(\nu - \tau)/(\sigma_+ \sqrt{1+\sigma_+^2}) = 2i$ (Eq. (4.13)). -/
theorem sin_div_nigSigmaPlus_mul_nigW {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hne : nigTau α β ≠ nigNu x μ δ) :
    ((Real.sin (nigNu x μ δ - nigTau α β) : ℝ) : ℂ) /
      (nigSigmaPlus x α β μ δ * (nigW (nigSigmaPlus x α β μ δ) : ℂ)) = 2 * Complex.I := by
  let θ := (nigNu x μ δ - nigTau α β) / 2
  have hsin_ne : Real.sin θ ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_gt (sin_half_diff_pos h hlt)
    · exact ne_of_lt (sin_half_diff_neg h hgt)
  rw [nigW_nigSigmaPlus h, nigSigmaPlus_def,
    show nigNu x μ δ - nigTau α β = 2 * θ by dsimp only [θ]; ring, show 2 * θ / 2 = θ by ring]
  exact sin_two_div_neg_I_sin_cos hsin_ne (ne_of_gt (cos_half_diff_pos h))

/-- Prefactor simplification $\sin(\nu + \tau)/(\sigma_- \sqrt{1+\sigma_-^2}) = 2i$ (Eq. (4.13)). -/
theorem sin_div_nigSigmaMinus_mul_nigW {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hsum : nigNu x μ δ + nigTau α β < Real.pi) :
    ((Real.sin (nigNu x μ δ + nigTau α β) : ℝ) : ℂ) /
      (nigSigmaMinus x α β μ δ * (nigW (nigSigmaMinus x α β μ δ) : ℂ)) = 2 * Complex.I := by
  have hτ := nigTau_mem_Ioo h; have hν := nigNu_mem_Ioo (x := x) h
  let θ := (nigNu x μ δ + nigTau α β) / 2
  rw [nigW_nigSigmaMinus h (le_of_lt hsum), nigSigmaMinus_def,
    show nigNu x μ δ + nigTau α β = 2 * θ by dsimp only [θ]; ring, show 2 * θ / 2 = θ by ring]
  exact sin_two_div_neg_I_sin_cos
    (ne_of_gt <| Real.sin_pos_of_pos_of_lt_pi (by dsimp only [θ]; linarith [hν.1, hτ.1])
      (by dsimp only [θ]; linarith [Real.pi_pos]))
    (ne_of_gt <| Real.cos_pos_of_mem_Ioo
      ⟨by dsimp only [θ]; linarith [hν.1, hτ.1, Real.pi_pos], by dsimp only [θ]; linarith⟩)

/-- Tangent identity $\sin(\nu - \tau) g(0, \sigma_+) = -2 \tan((\nu - \tau) / 4)$ (Eq. (4.13)). -/
theorem sin_mul_nigKernelGZero_sigmaPlus {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    Real.sin (nigNu x μ δ - nigTau α β) * nigKernelGZero (nigSigmaPlus x α β μ δ) =
      -2 * Real.tan ((nigNu x μ δ - nigTau α β) / 4) := by
  have hτ := nigTau_mem_Ioo h; have hν := nigNu_mem_Ioo (x := x) h
  let θ := (nigNu x μ δ - nigTau α β) / 2
  rw [nigKernelGZero_def, nigW_nigSigmaPlus h,
    show nigNu x μ δ - nigTau α β = 2 * θ by dsimp only [θ]; ring,
    show 2 * θ / 2 = θ by ring, show 2 * θ / 4 = θ / 2 by ring]
  exact sin_mul_neg_inv_cos_mul_one_add_cos (cos_half_diff_pos h) (Real.cos_pos_of_mem_Ioo
    ⟨by dsimp only [θ]; linarith [hν.1, hτ.2, Real.pi_pos],
      by dsimp only [θ]; linarith [hν.2, hτ.1, Real.pi_pos]⟩)

/-- Tangent identity $\sin(\nu + \tau) g(0, \sigma_-) = -2 \tan((\nu + \tau) / 4)$ (Eq. (4.13)). -/
theorem sin_mul_nigKernelGZero_sigmaMinus {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hsum : nigNu x μ δ + nigTau α β < Real.pi) :
    Real.sin (nigNu x μ δ + nigTau α β) * nigKernelGZero (nigSigmaMinus x α β μ δ) =
      -2 * Real.tan ((nigNu x μ δ + nigTau α β) / 4) := by
  have hτ := nigTau_mem_Ioo h; have hν := nigNu_mem_Ioo (x := x) h
  let θ := (nigNu x μ δ + nigTau α β) / 2
  rw [nigKernelGZero_def, nigW_nigSigmaMinus h (le_of_lt hsum),
    show nigNu x μ δ + nigTau α β = 2 * θ by dsimp only [θ]; ring,
    show 2 * θ / 2 = θ by ring, show 2 * θ / 4 = θ / 2 by ring]
  exact sin_mul_neg_inv_cos_mul_one_add_cos
    (Real.cos_pos_of_mem_Ioo
      ⟨by dsimp only [θ]; linarith [hν.1, hτ.1, Real.pi_pos], by dsimp only [θ]; linarith⟩)
    (Real.cos_pos_of_mem_Ioo ⟨by dsimp only [θ]; linarith [hν.1, hτ.1, Real.pi_pos],
      by dsimp only [θ]; linarith [Real.pi_pos]⟩)

/-- Eq. (4.13) (`\label{eq:asy18}`, `NIG03arXivRev1_.tex:438`):
$z(\mathrm{Re}\,\sigma_+^2 - \mathrm{Re}\,\sigma_-^2) = 2\gamma\delta$. -/
theorem nigLargeParam_mul_sigmaSq_diff_eq_two_gamma_delta {x α β μ δ : ℝ}
    (h : ValidNIGParams α β μ δ) :
    nigLargeParam x α μ δ *
        (((nigSigmaPlus x α β μ δ) ^ 2).re - ((nigSigmaMinus x α β μ δ) ^ 2).re) =
      2 * nigGamma α β * δ := by
  have hsq : ∀ θ : ℝ, Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := fun θ ↦ by
    have h1 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [nigLargeParam_def, nigSigmaPlus_sq_re, nigSigmaMinus_sq_re, hsq, hsq,
    Real.cos_sub, Real.cos_add]
  linear_combination -2 * δ * nigGamma_eq_mul_sin_nigTau h -
    2 * α * Real.sin (nigTau α β) * delta_eq_nigOmega_mul_sin_nigNu (x := x) h

/-- Counterexample to the intermediate expression $i\sin(s_- / 2)$ in Eq. (3.7)
(`\label{eq:prep07}`, `NIG03arXivRev1_.tex:296`). -/
theorem nigSigmaMinus_ne_I_mul_sin_half_poleSMinus {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    Complex.sinh (nigPoleSMinus x α β μ δ / 2) ≠
      Complex.I * Complex.sin (nigPoleSMinus x α β μ δ / 2) := by
  intro heq
  let θ := (nigNu x μ δ + nigTau α β) / 2
  have hθ : 0 < θ := by
    dsimp only [θ]; linarith [(nigNu_mem_Ioo (x := x) h).1, (nigTau_mem_Ioo h).1]
  have harg : nigPoleSMinus x α β μ δ / 2 = -((θ : ℂ) * Complex.I) := by
    rw [nigPoleSMinus_def]; dsimp only [θ]; push_cast; ring
  rw [harg, Complex.sinh_neg, Complex.sinh_mul_I, Complex.sin_neg, Complex.sin_mul_I] at heq
  have hre := congr_arg Complex.re heq
  simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.sinh_ofReal_re, Complex.sinh_ofReal_im,
    Complex.neg_im, mul_zero, sub_zero, add_zero, neg_zero, one_mul, mul_one,
    zero_sub, neg_neg] at hre
  have hsinh : 0 < Real.sinh θ := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -θ < θ)]
  dsimp only [θ] at hsinh; linarith

/-- $\zeta_+ = \mathrm{Re}(i \sigma_+) \sqrt{z}$ (Eq. (4.16)). -/
theorem nigZetaPlus_eq_I_mul_sigmaPlus_mul_sqrt (x α β μ δ : ℝ) :
    nigZetaPlus x α β μ δ =
      (Complex.I * nigSigmaPlus x α β μ δ).re * Real.sqrt (nigLargeParam x α μ δ) := by
  rw [nigZetaPlus_def, nigSigmaPlus_def, I_mul_neg_I_mul_ofReal_re]

/-- $\zeta_- = \mathrm{Re}(i \sigma_-) \sqrt{z}$ (Eq. (4.16)). -/
theorem nigZetaMinus_eq_I_mul_sigmaMinus_mul_sqrt (x α β μ δ : ℝ) :
    nigZetaMinus x α β μ δ =
      (Complex.I * nigSigmaMinus x α β μ δ).re * Real.sqrt (nigLargeParam x α μ δ) := by
  rw [nigZetaMinus_def, nigSigmaMinus_def, I_mul_neg_I_mul_ofReal_re]

/-- $\zeta_+ = \mathrm{sign}(x_0 - x)\sqrt{\alpha\omega - \beta\xi - \gamma\delta}$ (Eq. (4.16)). -/
theorem nigZetaPlus_eq_sign_sqrt {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigZetaPlus x α β μ δ =
      Real.sign (nigTransitionPoint α β μ δ - x) *
        Real.sqrt (α * nigOmega x μ δ - β * nigXi x μ - nigGamma α β * δ) := by
  let θ := (nigNu x μ δ - nigTau α β) / 2
  have hrad : α * nigOmega x μ δ - β * nigXi x μ - nigGamma α β * δ =
      Real.sin θ ^ 2 * nigLargeParam x α μ δ := by
    have := exponent_identity_prep09 (x := x) h; rw [nigLargeParam_def]; dsimp only [θ]; linarith
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, nigZetaPlus_def]
  rcases lt_trichotomy x (nigTransitionPoint α β μ δ) with hlt | rfl | hgt
  · have hsin : 0 < Real.sin θ := sin_half_diff_pos h ((nigTau_lt_nigNu_iff h).mpr hlt)
    rw [Real.sign_of_pos (sub_pos.mpr hlt), one_mul, abs_of_pos hsin]
  · have hθ : θ = 0 := by dsimp only [θ]; linarith [(nigTau_eq_nigNu_iff h).mpr rfl]
    change Real.sin θ * _ = _; rw [sub_self, Real.sign_zero, zero_mul, hθ]; simp
  · have hsin : Real.sin θ < 0 := sin_half_diff_neg h ((nigTau_gt_nigNu_iff h).mpr hgt)
    rw [Real.sign_of_neg (sub_neg.mpr hgt), abs_of_neg hsin]; ring

/-- $\zeta_- = \sqrt{\alpha\omega - \beta\xi + \gamma\delta}$ (Eq. (4.16)). -/
theorem nigZetaMinus_eq_sqrt {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigZetaMinus x α β μ δ =
      Real.sqrt (α * nigOmega x μ δ - β * nigXi x μ + nigGamma α β * δ) := by
  let θ := (nigNu x μ δ + nigTau α β) / 2
  have hsin : 0 ≤ Real.sin θ := le_of_lt <| Real.sin_pos_of_pos_of_lt_pi
    (by dsimp only [θ]; linarith [(nigNu_mem_Ioo (x := x) h).1, (nigTau_mem_Ioo h).1])
    (by dsimp only [θ]; linarith [(nigNu_mem_Ioo (x := x) h).2, (nigTau_mem_Ioo h).2])
  have hrad : α * nigOmega x μ δ - β * nigXi x μ + nigGamma α β * δ =
      Real.sin θ ^ 2 * nigLargeParam x α μ δ := by
    have h1 := exponent_identity_prep09_sigmaPlus (x := x) h
    have h2 := nigLargeParam_mul_sigmaSq_diff_eq_two_gamma_delta (x := x) h
    rw [nigSigmaMinus_sq_re] at h2; dsimp only [θ]; linarith
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsin, nigZetaMinus_def]

/-- $-\zeta_+^2 = z\,\mathrm{Re}\,\sigma_+^2$ (Theorem 4.1, Eq. (4.15)). -/
theorem neg_nigZetaPlus_sq_eq {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    -(nigZetaPlus x α β μ δ) ^ 2 =
      nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re := by
  rw [nigZetaPlus_def, nigSigmaPlus_sq_re, mul_pow, Real.sq_sqrt (nigLargeParam_pos h).le]; ring

/-- $-\zeta_-^2 = z\,\mathrm{Re}\,\sigma_-^2$ (Theorem 4.1, Eq. (4.15)). -/
theorem neg_nigZetaMinus_sq_eq {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    -(nigZetaMinus x α β μ δ) ^ 2 =
      nigLargeParam x α μ δ * ((nigSigmaMinus x α β μ δ) ^ 2).re := by
  rw [nigZetaMinus_def, nigSigmaMinus_sq_re, mul_pow, Real.sq_sqrt (nigLargeParam_pos h).le]; ring

/-- $2\gamma\delta = \zeta_-^2 - \zeta_+^2$ (Eq. (4.15), `NIG03arXivRev1_.tex:466`). -/
theorem two_mul_nigGamma_mul_delta_eq_nigZetaMinus_sq_sub_nigZetaPlus_sq {x α β μ δ : ℝ}
    (h : ValidNIGParams α β μ δ) :
    2 * nigGamma α β * δ = nigZetaMinus x α β μ δ ^ 2 - nigZetaPlus x α β μ δ ^ 2 := by
  rw [← nigLargeParam_mul_sigmaSq_diff_eq_two_gamma_delta (x := x) h, mul_sub,
    ← neg_nigZetaPlus_sq_eq h, ← neg_nigZetaMinus_sq_eq h]; ring

/-! ### Theorem 4.1 and Corollary 4.2 -/

private lemma sqrt_pi_div_eq_inv_sqrt_mul {z : ℝ} (hz : 0 < z) :
    Real.sqrt (Real.pi / z) / (2 * Real.pi) = 1 / (2 * Real.sqrt (Real.pi * z)) := by
  rw [Real.sqrt_div (le_of_lt Real.pi_pos), Real.sqrt_mul (le_of_lt Real.pi_pos)]
  have hpi := (Real.mul_self_sqrt (le_of_lt Real.pi_pos)).symm
  field_simp [ne_of_gt Real.pi_pos, ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos),
    ne_of_gt (Real.sqrt_pos.mpr hz)]; linarith

/-- Equivalence of primary (Eq. (4.14)) and simplified (Eq. (4.15)) approximations of $F^+$. -/
theorem nigUniformAsympFPlus_eq_simplified (N : ℕ) {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigUniformAsympFPlus N x α β μ δ = nigUniformAsympFPlusSimplified N x α β μ δ := by
  let z := nigLargeParam x α μ δ; let σp := nigSigmaPlus x α β μ δ
  have hpi := ne_of_gt Real.pi_pos
  rw [nigUniformAsympFPlus_def, nigUniformAsympFPlusSimplified_def]; dsimp only
  rw [← nigZetaPlus_eq_I_mul_sigmaPlus_mul_sqrt, neg_nigZetaPlus_sq_eq h, mul_sub, neg_mul]; congr 1
  · let e := TauCeti.Real.erfc (nigZetaPlus x α β μ δ)
    rw [show Real.exp (z * (σp ^ 2).re) / (4 * Real.pi) *
        (2 * Real.pi * Real.exp (-(z * (σp ^ 2).re)) * e) =
        1 / 2 * (Real.exp (z * (σp ^ 2).re) * Real.exp (-(z * (σp ^ 2).re))) * e by
        field_simp [hpi]; ring, exp_mul_exp_neg, mul_one]
  · linear_combination Real.exp (z * (σp ^ 2).re) * Real.tan ((nigNu x μ δ - nigTau α β) / 4) *
      (∑ k ∈ Finset.range N, nigCoeffD k (nigW σp) / z ^ k) *
      sqrt_pi_div_eq_inv_sqrt_mul (nigLargeParam_pos h)

/-- Equivalence of primary (Eq. (4.14)) and simplified (Eq. (4.15)) forms of $F^-$. -/
theorem nigUniformAsympFMinus_eq_simplified (N : ℕ) {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigUniformAsympFMinus N x α β μ δ = nigUniformAsympFMinusSimplified N x α β μ δ := by
  let z := nigLargeParam x α μ δ
  let σp := nigSigmaPlus x α β μ δ; let σm := nigSigmaMinus x α β μ δ
  have hpi := ne_of_gt Real.pi_pos
  rw [nigUniformAsympFMinus_def, nigUniformAsympFMinusSimplified_def]; dsimp only
  rw [← nigZetaMinus_eq_I_mul_sigmaMinus_mul_sqrt, neg_nigZetaPlus_sq_eq h, mul_sub]; congr 1
  · have hexp : Real.exp (z * (σp ^ 2).re) * Real.exp (-z * (σm ^ 2).re) =
        Real.exp (2 * nigGamma α β * δ) := by
      rw [← Real.exp_add]; congr 1; rw [← nigLargeParam_mul_sigmaSq_diff_eq_two_gamma_delta h]; ring
    let e := TauCeti.Real.erfc (nigZetaMinus x α β μ δ)
    rw [show Real.exp (z * (σp ^ 2).re) / (4 * Real.pi) *
        (2 * Real.pi * Real.exp (-z * (σm ^ 2).re) * e) =
        1 / 2 * (Real.exp (z * (σp ^ 2).re) * Real.exp (-z * (σm ^ 2).re)) * e by
        field_simp [hpi]; ring, hexp]
  · linear_combination Real.exp (z * (σp ^ 2).re) * Real.tan ((nigNu x μ δ + nigTau α β) / 4) *
      (∑ k ∈ Finset.range N, nigCoeffD k (nigW σm) / z ^ k) *
      sqrt_pi_div_eq_inv_sqrt_mul (nigLargeParam_pos h)

private lemma nigW_bounds_of_pure_imag_norm_le_half {ρ : ℂ} (hre : ρ.re = 0)
    (hnorm : ‖ρ‖ ≤ 1 / 2) : 1 / 2 ≤ nigW ρ ∧ nigW ρ ≤ 1 := by
  have hsq : (ρ ^ 2).re = -ρ.im ^ 2 := by rw [sq, Complex.mul_re, hre]; ring
  have him2 : ρ.im ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp ((Complex.abs_im_le_norm ρ).trans hnorm); nlinarith
  rw [nigW_def, hsq]
  exact ⟨(Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith),
    Real.sqrt_le_one.mpr (by linarith [sq_nonneg ρ.im])⟩

private lemma thm02_err_bound_aux {N : ℕ} {z a θ err C₀ : ℝ} (hz : 0 < z)
    (herr : |err| ≤ C₀ * Real.sqrt (Real.pi / z) / z ^ N) :
    |Real.exp a / (4 * Real.pi) * Real.sin θ * err| ≤
      C₀ / 4 * Real.exp a / (Real.sqrt (Real.pi * z) * z ^ N) := by
  rw [abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
  have hsin := Real.abs_sin_le_one θ
  calc Real.exp a / (4 * Real.pi) * |Real.sin θ| * |err|
      ≤ Real.exp a / (4 * Real.pi) * 1 * (C₀ * Real.sqrt (Real.pi / z) / z ^ N) := by gcongr
    _ = C₀ / 2 * Real.exp a * (Real.sqrt (Real.pi / z) / (2 * Real.pi)) / z ^ N := by ring
    _ = _ := by rw [sqrt_pi_div_eq_inv_sqrt_mul hz]; ring

/-- **Theorem 4.1** (`\label{thm:thm02}`, Eq. (4.14)): uniform asymptotic expansion of $F^+$. -/
theorem thm02_uniform_asymp_FPlus (N : ℕ) :
    ∃ C ≥ 0, ∀ x α β μ δ : ℝ, ValidNIGParams α β μ δ →
      1 ≤ nigLargeParam x α μ δ → ‖nigSigmaPlus x α β μ δ‖ ≤ 1 / 2 →
      |nigFPlus x α β μ δ - nigUniformAsympFPlus N x α β μ δ| ≤
        C * Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) /
          (Real.sqrt (Real.pi * nigLargeParam x α μ δ) * (nigLargeParam x α μ δ) ^ N) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_bound_integral_nigKernelG_sub_sum N
  refine ⟨C₀ / 4, by positivity, fun x α β μ δ h hz1 hnorm ↦ ?_⟩
  let z := nigLargeParam x α μ δ; let σp := nigSigmaPlus x α β μ δ
  have hz : 0 < z := by dsimp only [z]; linarith
  have hre : σp.re = 0 := by dsimp only [σp]; rw [nigSigmaPlus_def]; exact neg_I_mul_ofReal_re _
  obtain ⟨hw1, hw2⟩ := nigW_bounds_of_pure_imag_norm_le_half hre hnorm
  have hdiff : nigFPlus x α β μ δ - nigUniformAsympFPlus N x α β μ δ =
      Real.exp (z * (σp ^ 2).re) / (4 * Real.pi) * Real.sin (nigNu x μ δ - nigTau α β) *
        ((∫ σ : ℝ, Real.exp (-z * σ ^ 2) * nigKernelG σ σp) - nigKernelGZero σp *
          Real.sqrt (Real.pi / z) * ∑ k ∈ Finset.range N, nigCoeffD k (nigW σp) / z ^ k) := by
    rw [nigUniformAsympFPlus_eq_simplified N h, nigFPlus_def, nigUniformAsympFPlusSimplified_def,
      neg_nigZetaPlus_sq_eq h]; dsimp only [z, σp] at hz ⊢
    linear_combination Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) *
        (Real.sqrt (Real.pi / nigLargeParam x α μ δ) / (4 * Real.pi)) *
        (∑ k ∈ Finset.range N, nigCoeffD k (nigW (nigSigmaPlus x α β μ δ)) /
          nigLargeParam x α μ δ ^ k) * sin_mul_nigKernelGZero_sigmaPlus (x := x) h -
      Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) *
        Real.tan ((nigNu x μ δ - nigTau α β) / 4) *
        (∑ k ∈ Finset.range N, nigCoeffD k (nigW (nigSigmaPlus x α β μ δ)) /
          nigLargeParam x α μ δ ^ k) * sqrt_pi_div_eq_inv_sqrt_mul hz
  rw [hdiff]; exact thm02_err_bound_aux hz (hbd σp z hw1 hw2 hz1)

/-- **Theorem 4.1** (`\label{thm:thm02}`, Eq. (4.15)): simplified uniform expansion of $F^+$. -/
theorem thm02_uniform_asymp_FPlusSimplified (N : ℕ) :
    ∃ C ≥ 0, ∀ x α β μ δ : ℝ, ValidNIGParams α β μ δ →
      1 ≤ nigLargeParam x α μ δ → ‖nigSigmaPlus x α β μ δ‖ ≤ 1 / 2 →
      |nigFPlus x α β μ δ - nigUniformAsympFPlusSimplified N x α β μ δ| ≤
        C * Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) /
          (Real.sqrt (Real.pi * nigLargeParam x α μ δ) * (nigLargeParam x α μ δ) ^ N) := by
  obtain ⟨C, hC, hbd⟩ := thm02_uniform_asymp_FPlus N
  exact ⟨C, hC, fun x α β μ δ h hz1 hnorm ↦ by
    rw [← nigUniformAsympFPlus_eq_simplified N h]; exact hbd x α β μ δ h hz1 hnorm⟩

/-- **Theorem 4.1** (`\label{thm:thm02}`, Eq. (4.14)): uniform expansion of $F^-$. -/
theorem thm02_uniform_asymp_FMinus (N : ℕ) :
    ∃ C ≥ 0, ∀ x α β μ δ : ℝ, ValidNIGParams α β μ δ →
      nigNu x μ δ + nigTau α β < Real.pi → 1 ≤ nigLargeParam x α μ δ →
      ‖nigSigmaMinus x α β μ δ‖ ≤ 1 / 2 →
      |nigFMinus x α β μ δ - nigUniformAsympFMinus N x α β μ δ| ≤
        C * Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) /
          (Real.sqrt (Real.pi * nigLargeParam x α μ δ) * (nigLargeParam x α μ δ) ^ N) := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_bound_nigIntegralU_sub_nigUniformAsympU N
  refine ⟨C₀ / 4, by positivity, fun x α β μ δ h hsum hz1 hnorm ↦ ?_⟩
  let z := nigLargeParam x α μ δ; let θ := (nigNu x μ δ + nigTau α β) / 2
  let σp := nigSigmaPlus x α β μ δ; let σm := nigSigmaMinus x α β μ δ
  have hτ := nigTau_mem_Ioo h; have hν := nigNu_mem_Ioo (x := x) h
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
    (by dsimp only [θ]; linarith [hν.1, hτ.1]) (by dsimp only [θ]; linarith [Real.pi_pos])
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by dsimp only [θ]; linarith [hν.1, hτ.1, Real.pi_pos], by dsimp only [θ]; linarith⟩
  have hre : σm.re = 0 := by dsimp only [σm]; rw [nigSigmaMinus_def]; exact neg_I_mul_ofReal_re _
  have him : σm.im < 0 := by
    dsimp only [σm]; rw [nigSigmaMinus_def, neg_I_mul_ofReal_im]; exact neg_lt_zero.mpr hsin
  obtain ⟨hw1, hw2⟩ := nigW_bounds_of_pure_imag_norm_le_half hre hnorm
  have h2 : Real.sin (nigNu x μ δ + nigTau α β) * (Real.pi / ((Complex.I * σm).re * nigW σm)) =
      2 * Real.pi := by
    have hIre : (Complex.I * σm).re = Real.sin θ := by
      dsimp only [σm]; rw [nigSigmaMinus_def]; exact I_mul_neg_I_mul_ofReal_re _
    rw [hIre, nigW_nigSigmaMinus h (le_of_lt hsum),
      show nigNu x μ δ + nigTau α β = 2 * θ by dsimp only [θ]; ring, Real.sin_two_mul]
    field_simp [ne_of_gt hsin, ne_of_gt hcos]
  have hdiff : nigFMinus x α β μ δ - nigUniformAsympFMinus N x α β μ δ =
      Real.exp (z * (σp ^ 2).re) / (4 * Real.pi) * Real.sin (nigNu x μ δ + nigTau α β) *
        (nigIntegralU σm z - nigUniformAsympU N σm z) := by
    rw [nigFMinus_def, nigUniformAsympFMinus_def, nigUniformAsympU_def]
    dsimp only [z, σp, σm] at h2 ⊢
    linear_combination Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) /
        (4 * Real.pi) * (Real.exp (-nigLargeParam x α μ δ * ((nigSigmaMinus x α β μ δ) ^ 2).re) *
        TauCeti.Real.erfc ((Complex.I * nigSigmaMinus x α β μ δ).re *
          Real.sqrt (nigLargeParam x α μ δ))) * h2 +
      Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) / (4 * Real.pi) *
        (Real.sqrt (Real.pi / nigLargeParam x α μ δ) *
          ∑ k ∈ Finset.range N, nigCoeffD k (nigW (nigSigmaMinus x α β μ δ)) /
            nigLargeParam x α μ δ ^ k) * sin_mul_nigKernelGZero_sigmaMinus h hsum
  rw [hdiff]; exact thm02_err_bound_aux (by linarith) (hbd σm z hre him hw1 hw2 hz1)

/-- **Theorem 4.1** (`\label{thm:thm02}`, Eq. (4.15)): simplified expansion of $F^-$. -/
theorem thm02_uniform_asymp_FMinusSimplified (N : ℕ) :
    ∃ C ≥ 0, ∀ x α β μ δ : ℝ, ValidNIGParams α β μ δ →
      nigNu x μ δ + nigTau α β < Real.pi → 1 ≤ nigLargeParam x α μ δ →
      ‖nigSigmaMinus x α β μ δ‖ ≤ 1 / 2 →
      |nigFMinus x α β μ δ - nigUniformAsympFMinusSimplified N x α β μ δ| ≤
        C * Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) /
          (Real.sqrt (Real.pi * nigLargeParam x α μ δ) * (nigLargeParam x α μ δ) ^ N) := by
  obtain ⟨C, hC, hbd⟩ := thm02_uniform_asymp_FMinus N
  exact ⟨C, hC, fun x α β μ δ h hsum hz1 hnorm ↦ by
    rw [← nigUniformAsympFMinus_eq_simplified N h]; exact hbd x α β μ δ h hsum hz1 hnorm⟩

/-- On $\xi > 0$ with $\|\sigma_-\| \le 1 / 2$, the condition $\nu + \tau < \pi$ holds. -/
theorem nigNu_add_nigTau_lt_pi_of_xi_pos_of_norm_le_half {x α β μ δ : ℝ}
    (h : ValidNIGParams α β μ δ) (hξ : 0 < nigXi x μ)
    (hnorm : ‖nigSigmaMinus x α β μ δ‖ ≤ 1 / 2) : nigNu x μ δ + nigTau α β < Real.pi := by
  by_contra hge; push Not at hge
  have hν := nigNu_mem_Ioo_pi_div_two h hξ; have hτ := nigTau_mem_Ioo h
  let θ := (nigNu x μ δ + nigTau α β) / 2
  have hsin_gt : 1 / 2 < Real.sin θ := by
    rw [← Real.sin_pi_sub]
    have h1 : Real.sin (Real.pi / 4) < Real.sin (Real.pi - θ) :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by dsimp only [θ]; linarith [hν.2, hτ.2, Real.pi_pos], by dsimp only [θ]; linarith⟩
        (by dsimp only [θ]; linarith [hν.2, hτ.2])
    rw [Real.sin_pi_div_four] at h1
    linarith [(Real.lt_sqrt (by norm_num)).mpr (by norm_num : (1 : ℝ) ^ 2 < 2)]
  rw [nigSigmaMinus_def, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith)] at hnorm; linarith

/-- **Corollary 4.2** (`\label{cor:cor01}`, Eq. (4.17)): $G = G^+ - F^-$. -/
theorem cor01_nigG_eq_sub (x α β μ δ : ℝ) :
    nigG x α β μ δ = nigGPlus x α β μ δ - nigFMinus x α β μ δ := by
  rw [nigG_def, nigF_def, nigGPlus_def]; ring

/-- **Corollary 4.2** (`\label{cor:cor01}`, Eq. (4.18)): uniform asymptotic expansion of $G^+$. -/
theorem cor01_uniform_asymp_GPlus (N : ℕ) :
    ∃ C ≥ 0, ∀ x α β μ δ : ℝ, ValidNIGParams α β μ δ →
      1 ≤ nigLargeParam x α μ δ → ‖nigSigmaPlus x α β μ δ‖ ≤ 1 / 2 →
      |nigGPlus x α β μ δ - nigUniformAsympGPlus N x α β μ δ| ≤
        C * Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) /
          (Real.sqrt (Real.pi * nigLargeParam x α μ δ) * (nigLargeParam x α μ δ) ^ N) := by
  obtain ⟨C, hC, hbd⟩ := thm02_uniform_asymp_FPlusSimplified N
  refine ⟨C, hC, fun x α β μ δ h hz1 hnorm ↦ ?_⟩
  have heq : nigGPlus x α β μ δ - nigUniformAsympGPlus N x α β μ δ =
      -(nigFPlus x α β μ δ - nigUniformAsympFPlusSimplified N x α β μ δ) := by
    rw [nigGPlus_def, nigUniformAsympGPlus_def, nigUniformAsympFPlusSimplified_def]
    dsimp only; rw [TauCeti.Real.erfc_neg, neg_nigZetaPlus_sq_eq h]; ring
  rw [heq, abs_neg]; exact hbd x α β μ δ h hz1 hnorm

/-! ### Observations 1–5 and Reflection Symmetry -/

/-- Exponent function $\psi(\xi) = \alpha \sqrt{\xi^2 + \delta^2} - \beta \xi - \gamma \delta$
(Eq. (4.16) and Observation 1). -/
def nigExponentPsi (α β δ ξ : ℝ) : ℝ :=
  α * Real.sqrt (ξ ^ 2 + δ ^ 2) - β * ξ - nigGamma α β * δ

theorem nigExponentPsi_def (α β δ ξ : ℝ) :
    nigExponentPsi α β δ ξ = α * Real.sqrt (ξ ^ 2 + δ ^ 2) - β * ξ - nigGamma α β * δ := by rfl

@[simp] theorem nigExponentPsi_apply (α β δ ξ : ℝ) :
    nigExponentPsi α β δ ξ = α * Real.sqrt (ξ ^ 2 + δ ^ 2) - β * ξ - nigGamma α β * δ := by rfl

private lemma nigXiZero_sq_add_delta_sq {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    Real.sqrt (nigXiZero α β δ ^ 2 + δ ^ 2) = α * δ / nigGamma α β := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, _, _, hδ⟩
  have hγ := nigGamma_pos h; have hγsq := nigGamma_sq h
  rw [nigXiZero_def, show (β * δ / nigGamma α β) ^ 2 + δ ^ 2 = (α * δ / nigGamma α β) ^ 2 by
    field_simp [ne_of_gt hγ]; rw [hγsq]; ring]
  exact Real.sqrt_sq (by positivity)

/-- **Observation 1**: $\psi(\xi_0) = 0$ at the transition point $\xi_0 = \beta \delta / \gamma$. -/
theorem nigExponentPsi_xiZero {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigExponentPsi α β δ (nigXiZero α β δ) = 0 := by
  have hγ := nigGamma_pos h; have hγsq := nigGamma_sq h
  rw [nigExponentPsi_def, nigXiZero_sq_add_delta_sq h, nigXiZero_def]
  field_simp [ne_of_gt hγ]; rw [hγsq]; ring

/-- **Observation 1**: first derivative $\psi'(\xi) = \alpha\xi/\sqrt{\xi^2+\delta^2} - \beta$. -/
theorem hasDerivAt_nigExponentPsi {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) (ξ : ℝ) :
    HasDerivAt (nigExponentPsi α β δ) (α * ξ / Real.sqrt (ξ ^ 2 + δ ^ 2) - β) ξ := by
  have hδ := ((validNIGParams_iff ..).mp h).2.2.2; have hpos : 0 < ξ ^ 2 + δ ^ 2 := by positivity
  have h1 := ((by simpa using (hasDerivAt_pow 2 ξ).add_const (δ ^ 2) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 + δ ^ 2) (2 * ξ) ξ).sqrt (ne_of_gt hpos))
  refine (((h1.const_mul α).sub ((hasDerivAt_id' ξ).const_mul β)).sub_const _).congr_deriv ?_
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]

/-- **Observation 1**: critical point $\psi'(\xi_0) = 0$. -/
theorem hasDerivAt_nigExponentPsi_xiZero {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    HasDerivAt (nigExponentPsi α β δ) 0 (nigXiZero α β δ) := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, _, _, hδ⟩; have hγ := nigGamma_pos h
  refine (hasDerivAt_nigExponentPsi h (nigXiZero α β δ)).congr_deriv ?_
  rw [nigXiZero_sq_add_delta_sq h, nigXiZero_def]
  field_simp [ne_of_gt hα, ne_of_gt hδ, ne_of_gt hγ]; ring

/-- **Observation 1**: second derivative $\psi''(\xi) = \alpha\delta^2/(\xi^2+\delta^2)^{3/2}$. -/
theorem hasDerivAt_deriv_nigExponentPsi {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) (ξ : ℝ) :
    HasDerivAt (deriv (nigExponentPsi α β δ))
      (α * δ ^ 2 / (ξ ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ)) ξ := by
  have hδ := ((validNIGParams_iff ..).mp h).2.2.2; have hpos : 0 < ξ ^ 2 + δ ^ 2 := by positivity
  rw [show deriv (nigExponentPsi α β δ) = fun t : ℝ ↦ α * t / Real.sqrt (t ^ 2 + δ ^ 2) - β from
    funext fun t ↦ (hasDerivAt_nigExponentPsi h t).deriv]
  have hsq := ((by simpa using (hasDerivAt_pow 2 ξ).add_const (δ ^ 2) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 + δ ^ 2) (2 * ξ) ξ).sqrt (ne_of_gt hpos))
  refine ((((hasDerivAt_id' ξ).const_mul α).div hsq
    (ne_of_gt (Real.sqrt_pos.mpr hpos))).sub_const β).congr_deriv ?_
  rw [show (ξ ^ 2 + δ ^ 2) ^ (3 / 2 : ℝ) = (ξ ^ 2 + δ ^ 2) * Real.sqrt (ξ ^ 2 + δ ^ 2) by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hpos) (by norm_num)]; norm_num]
  field_simp [ne_of_gt hpos, ne_of_gt (Real.sqrt_pos.mpr hpos)]
  rw [Real.sq_sqrt (le_of_lt hpos)]; ring

/-- **Observation 1**: strict positivity $\psi''(\xi) > 0$ for all $\xi \in \mathbb{R}$. -/
theorem deriv_deriv_nigExponentPsi_pos {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) (ξ : ℝ) :
    0 < deriv (deriv (nigExponentPsi α β δ)) ξ := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, _, _, hδ⟩
  rw [(hasDerivAt_deriv_nigExponentPsi h ξ).deriv]; positivity

/-- **Observation 1**: strict convexity of $\psi$ on $\mathbb{R}$. -/
theorem strictConvexOn_nigExponentPsi {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    StrictConvexOn ℝ Set.univ (nigExponentPsi α β δ) :=
  strictConvexOn_of_deriv2_pos' convex_univ (continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_nigExponentPsi h t).continuousAt).continuousOn fun ξ _ ↦ by
    simpa only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
      Function.comp_apply] using deriv_deriv_nigExponentPsi_pos h ξ

/-- **Observation 2**: $\zeta_+ = 0 \iff x = x_0$. -/
theorem nigZetaPlus_eq_zero_iff {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigZetaPlus x α β μ δ = 0 ↔ x = nigTransitionPoint α β μ δ := by
  rw [nigZetaPlus_def, mul_eq_zero,
    or_iff_left (ne_of_gt (Real.sqrt_pos.mpr (nigLargeParam_pos (x := x) h))),
    ← nigTau_eq_nigNu_iff h]
  refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_, fun heq ↦ by rw [heq, sub_self, zero_div, Real.sin_zero]⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [sin_half_diff_pos h hlt]
  · linarith [sin_half_diff_neg h hgt]

/-- **Observation 2**: $\zeta_+ > 0 \iff x < x_0$. -/
theorem nigZetaPlus_pos_iff {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    0 < nigZetaPlus x α β μ δ ↔ x < nigTransitionPoint α β μ δ := by
  rw [nigZetaPlus_def,
    mul_pos_iff_of_pos_right (Real.sqrt_pos.mpr (nigLargeParam_pos (x := x) h)),
    ← nigTau_lt_nigNu_iff h]
  refine ⟨fun hpos ↦ by_contra fun hle ↦ ?_, fun hlt ↦ sin_half_diff_pos h hlt⟩
  rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
  · linarith [sin_half_diff_neg h hlt]
  · rw [heq, sub_self, zero_div, Real.sin_zero] at hpos; linarith

/-- **Observation 2**: $\zeta_+ < 0 \iff x_0 < x$. -/
theorem nigZetaPlus_neg_iff {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigZetaPlus x α β μ δ < 0 ↔ nigTransitionPoint α β μ δ < x := by
  have hsq := Real.sqrt_pos.mpr (nigLargeParam_pos (x := x) h)
  rw [nigZetaPlus_def, mul_neg_iff, ← nigTau_gt_nigNu_iff h]
  simp only [hsq, not_lt.mpr (le_of_lt hsq), and_true, and_false, false_or]
  refine ⟨fun hneg ↦ by_contra fun hle ↦ ?_, fun hlt ↦ sin_half_diff_neg h hlt⟩
  rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
  · linarith [sin_half_diff_pos h hlt]
  · rw [heq, sub_self, zero_div, Real.sin_zero] at hneg; linarith

/-- **Observation 3**: $F^+(x_0; \alpha, \beta, \mu, \delta) = 1 / 2$. -/
theorem nigFPlus_eq_half_at_transition {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    nigFPlus (nigTransitionPoint α β μ δ) α β μ δ = 1 / 2 := by
  rw [nigFPlus_def, (nigZetaPlus_eq_zero_iff h).mpr rfl, ← (nigTau_eq_nigNu_iff h).mpr rfl,
    sub_self, Real.sin_zero, TauCeti.Real.erfc_zero]; ring

private lemma integral_exp_mul_nigKernelG_nonpos {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    ∫ σ : ℝ, Real.exp (-nigLargeParam x α μ δ * σ ^ 2) *
      nigKernelG σ (nigSigmaPlus x α β μ δ) ≤ 0 := by
  have hw : 0 < nigW (nigSigmaPlus x α β μ δ) := (nigW_nigSigmaPlus h).symm ▸ cos_half_diff_pos h
  refine integral_nonpos fun σ ↦ ?_; rw [nigKernelG_def]
  have hA : 0 < Real.sqrt (1 + σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

/-- **Observation 3**: $F^+(x; \alpha, \beta, \mu, \delta) < 1 / 2$ for $x < x_0$. -/
theorem nigFPlus_lt_half_of_lt {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hlt : x < nigTransitionPoint α β μ δ) : nigFPlus x α β μ δ < 1 / 2 := by
  have herfc : TauCeti.Real.erfc (nigZetaPlus x α β μ δ) < 1 :=
    TauCeti.Real.erfc_zero ▸ TauCeti.Real.strictAnti_erfc ((nigZetaPlus_pos_iff h).mpr hlt)
  have hsin : 0 < Real.sin (nigNu x μ δ - nigTau α β) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [(nigTau_lt_nigNu_iff h).mpr hlt])
    (by linarith [(nigNu_mem_Ioo (x := x) h).2, (nigTau_mem_Ioo h).1])
  have hterm := mul_nonpos_of_nonneg_of_nonpos (by positivity :
    0 ≤ Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) / (4 * Real.pi) *
      Real.sin (nigNu x μ δ - nigTau α β)) (integral_exp_mul_nigKernelG_nonpos (x := x) h)
  rw [nigFPlus_def]; linarith

/-- **Observation 3**: $1 / 2 < F^+(x; \alpha, \beta, \mu, \delta)$ for $x_0 < x$. -/
theorem half_lt_nigFPlus_of_gt {x α β μ δ : ℝ} (h : ValidNIGParams α β μ δ)
    (hgt : nigTransitionPoint α β μ δ < x) : 1 / 2 < nigFPlus x α β μ δ := by
  have herfc : 1 < TauCeti.Real.erfc (nigZetaPlus x α β μ δ) :=
    TauCeti.Real.erfc_zero ▸ TauCeti.Real.strictAnti_erfc ((nigZetaPlus_neg_iff h).mpr hgt)
  have hsin : Real.sin (nigNu x μ δ - nigTau α β) < 0 := by
    have h1 := Real.sin_pos_of_pos_of_lt_pi (x := -(nigNu x μ δ - nigTau α β))
      (by linarith [(nigTau_gt_nigNu_iff h).mpr hgt])
      (by linarith [(nigNu_mem_Ioo (x := x) h).1, (nigTau_mem_Ioo h).2])
    rw [Real.sin_neg] at h1; linarith
  have hterm := mul_nonneg_of_nonpos_of_nonpos (le_of_lt (mul_neg_of_pos_of_neg (by positivity :
    0 < Real.exp (nigLargeParam x α μ δ * ((nigSigmaPlus x α β μ δ) ^ 2).re) / (4 * Real.pi))
    hsin)) (integral_exp_mul_nigKernelG_nonpos (x := x) h)
  rw [nigFPlus_def]; linarith

/-- **Observation 3**: continuity of $x \mapsto F^+(x)$ on $\mathbb{R}$. -/
theorem continuous_nigFPlus {α β μ δ : ℝ} (h : ValidNIGParams α β μ δ) :
    Continuous (fun x : ℝ ↦ nigFPlus x α β μ δ) := by
  rcases (validNIGParams_iff ..).mp h with ⟨hα, _, _, hδ⟩
  have hcont_ω : Continuous (fun x : ℝ ↦ nigOmega x μ δ) := by
    simp only [nigOmega_def, nigXi_def]; fun_prop
  have hcont_z : Continuous (fun x : ℝ ↦ nigLargeParam x α μ δ) := by
    simp only [nigLargeParam_def]; exact continuous_const.mul hcont_ω
  have hcont_ν : Continuous (fun x : ℝ ↦ nigNu x μ δ) := by
    simp only [nigNu_def, nigXi_def]
    exact Real.continuous_arccos.comp
      ((continuous_id.sub continuous_const).div hcont_ω (fun _ ↦ ne_of_gt (nigOmega_pos h)))
  have hcont_σp : Continuous (fun x : ℝ ↦ nigSigmaPlus x α β μ δ) := by
    simp only [nigSigmaPlus_def]; fun_prop
  have hcont_w : Continuous (fun x : ℝ ↦ nigW (nigSigmaPlus x α β μ δ)) := by
    simp only [nigW_def]; fun_prop
  have hcont_int : Continuous (fun x : ℝ ↦
      ∫ σ : ℝ, Real.exp (-nigLargeParam x α μ δ * σ ^ 2) *
        nigKernelG σ (nigSigmaPlus x α β μ δ)) := by
    rw [continuous_iff_continuousAt]; intro x₀
    let w₀ := nigW (nigSigmaPlus x₀ α β μ δ)
    have hw₀ : 0 < w₀ := by
      dsimp only [w₀]; rw [nigW_nigSigmaPlus h]; exact cos_half_diff_pos h
    have hnhds : ∀ᶠ x in 𝓝 x₀, w₀ / 2 < nigW (nigSigmaPlus x α β μ δ) :=
      hcont_w.continuousAt.eventually (Ioi_mem_nhds (by linarith))
    refine continuousAt_of_dominated
      (bound := fun σ ↦ (w₀ / 2 * (1 + w₀ / 2))⁻¹ * Real.exp (-(2 * α * δ) * σ ^ 2))
      (hnhds.mono fun x hx ↦ (integrable_exp_neg_mul_sq_mul_nigKernelG (by linarith)
        (nigLargeParam_pos h)).aestronglyMeasurable)
      (hnhds.mono fun x hx ↦ Eventually.of_forall fun σ ↦ ?_)
      ((integrable_exp_neg_mul_sq (by positivity : 0 < 2 * α * δ)).const_mul _)
      (Eventually.of_forall fun σ ↦ ?_)
    · let A := Real.sqrt (1 + σ ^ 2); let w := nigW (nigSigmaPlus x α β μ δ)
      have hA : 1 ≤ A := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg σ]))
      have hw : 0 < w := by dsimp only [w]; linarith
      have hz_ge : 2 * α * δ ≤ nigLargeParam x α μ δ := by
        rw [nigLargeParam_def, nigOmega_def]
        have hδle : δ ≤ Real.sqrt (nigXi x μ ^ 2 + δ ^ 2) := (Real.sqrt_sq (le_of_lt hδ)).symm
          |>.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg (nigXi x μ)]))
        nlinarith
      rw [Real.norm_eq_abs, nigKernelG_def, abs_mul, abs_div, abs_neg, abs_one,
        abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < A * w * (A + w)),
        mul_comm _ (Real.exp (-(2 * α * δ) * σ ^ 2)), ← one_div]
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg σ]))
        (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul ((le_of_lt hx).trans (le_mul_of_one_le_left (le_of_lt hw) hA))
            (by linarith) (by positivity) (by positivity)))
        (by positivity) (le_of_lt (Real.exp_pos _))
    · have hA : 0 < Real.sqrt (1 + σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      simp only [nigKernelG_def]
      exact ((Real.continuous_exp.comp ((hcont_z.neg).mul continuous_const)).continuousAt).mul
        (continuousAt_const.div ((continuousAt_const.mul hcont_w.continuousAt).mul
          (continuousAt_const.add hcont_w.continuousAt)) (by positivity))
  have hcont_ζ : Continuous (fun x : ℝ ↦ nigZetaPlus x α β μ δ) := by
    simp only [nigZetaPlus_def]; fun_prop
  simp only [nigFPlus_def]
  exact (continuous_const.mul (TauCeti.Real.continuous_erfc.comp hcont_ζ)).add (by fun_prop)

private lemma nigReflect_angles (x α β μ δ : ℝ) :
    nigLargeParam (-x) α (-μ) δ = nigLargeParam x α μ δ ∧
    nigNu (-x) (-μ) δ - nigTau α (-β) = -(nigNu x μ δ - nigTau α β) ∧
    nigNu (-x) (-μ) δ + nigTau α (-β) = 2 * Real.pi - (nigNu x μ δ + nigTau α β) := by
  have hξ : nigXi (-x) (-μ) = -nigXi x μ := by simp; ring
  have hω : nigOmega (-x) (-μ) δ = nigOmega x μ δ := by rw [nigOmega_def, nigOmega_def, hξ, neg_sq]
  have hτ : nigTau α (-β) = Real.pi - nigTau α β := by
    rw [nigTau_def, nigTau_def, neg_div, Real.arccos_neg]
  have hν : nigNu (-x) (-μ) δ = Real.pi - nigNu x μ δ := by
    rw [nigNu_def, nigNu_def, hξ, hω, neg_div, Real.arccos_neg]
  exact ⟨by rw [nigLargeParam_def, nigLargeParam_def, hω], by rw [hν, hτ]; ring,
    by rw [hν, hτ]; ring⟩

/-- **Observation 5**: reflection $F^+(-x; \alpha, -\beta, -\mu, \delta) = G^+(x)$. -/
theorem nigFPlus_neg (x α β μ δ : ℝ) : nigFPlus (-x) α (-β) (-μ) δ = nigGPlus x α β μ δ := by
  obtain ⟨hz, hdiff, _⟩ := nigReflect_angles x α β μ δ
  have hσp_sq : ((nigSigmaPlus (-x) α (-β) (-μ) δ) ^ 2).re = ((nigSigmaPlus x α β μ δ) ^ 2).re := by
    rw [nigSigmaPlus_sq_re, nigSigmaPlus_sq_re, hdiff, neg_div, Real.sin_neg, neg_sq]
  have hg : ∀ σ : ℝ, nigKernelG σ (nigSigmaPlus (-x) α (-β) (-μ) δ) =
      nigKernelG σ (nigSigmaPlus x α β μ δ) := fun σ ↦ by
    rw [nigKernelG_def, nigKernelG_def, nigW_def, nigW_def, hσp_sq]
  have hζ : nigZetaPlus (-x) α (-β) (-μ) δ = -nigZetaPlus x α β μ δ := by
    rw [nigZetaPlus_def, nigZetaPlus_def, hdiff, neg_div, Real.sin_neg, hz]; ring
  rw [nigFPlus_def, nigGPlus_def, nigFPlus_def, hζ, TauCeti.Real.erfc_neg, hz, hσp_sq, hdiff,
    Real.sin_neg]; simp_rw [hg]; ring

/-- **Observation 5**: reflection $F^-(-x; \alpha, -\beta, -\mu, \delta) = -F^-(x)$. -/
theorem nigFMinus_neg (x α β μ δ : ℝ) : nigFMinus (-x) α (-β) (-μ) δ = -nigFMinus x α β μ δ := by
  obtain ⟨hz, hdiff, hsum⟩ := nigReflect_angles x α β μ δ
  have hσp_sq : ((nigSigmaPlus (-x) α (-β) (-μ) δ) ^ 2).re = ((nigSigmaPlus x α β μ δ) ^ 2).re := by
    rw [nigSigmaPlus_sq_re, nigSigmaPlus_sq_re, hdiff, neg_div, Real.sin_neg, neg_sq]
  have hσm : nigSigmaMinus (-x) α (-β) (-μ) δ = nigSigmaMinus x α β μ δ := by
    rw [nigSigmaMinus_def, nigSigmaMinus_def, hsum,
      show (2 * Real.pi - (nigNu x μ δ + nigTau α β)) / 2 =
        Real.pi - (nigNu x μ δ + nigTau α β) / 2 by ring, Real.sin_pi_sub]
  rw [nigFMinus_def, nigFMinus_def, hz, hσp_sq, hσm, hsum, Real.sin_two_pi_sub]; ring

/-- **Observation 5**: global reflection $G(-x; \alpha, -\beta, -\mu, \delta) = F(x)$. -/
theorem nigG_neg_eq_nigF (x α β μ δ : ℝ) : nigG (-x) α (-β) (-μ) δ = nigF x α β μ δ := by
  rw [nigG_def, nigF_def, nigFPlus_neg, nigFMinus_neg, nigGPlus_def, nigF_def]; ring

/-! ### Table 1 Parameter Rows and Joint Non-Vacuity Witnesses -/

/-- Table 1 Row 1 parameter tuple $(\alpha, \beta, \mu, \delta) = (8, -4, 3, 2)$. -/
theorem validNIGParams_table1_row1 : ValidNIGParams 8 (-4) 3 2 := (validNIGParams_iff ..).mpr
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Table 1 Row 2 parameter tuple $(\alpha, \beta, \mu, \delta) = (8, 2, 3, 2)$. -/
theorem validNIGParams_table1_row2 : ValidNIGParams 8 2 3 2 := (validNIGParams_iff ..).mpr
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Table 1 Row 3 parameter tuple $(\alpha, \beta, \mu, \delta) = (8, 15 / 2, 3, 2)$. -/
theorem validNIGParams_table1_row3 : ValidNIGParams 8 (15 / 2) 3 2 := (validNIGParams_iff ..).mpr
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma norm_nigSigma_le_half_of_cos_ge {θ : ℝ} (hcos : 1 / 2 ≤ Real.cos θ) :
    ‖-Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)‖ ≤ 1 / 2 := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h1
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2), sq_abs (Real.sin (θ / 2)),
    abs_nonneg (Real.sin (θ / 2))]

/-- Joint non-vacuity witness for Theorems 3.1 and 4.1 using Table 1 Row 3 at $x = 8$. -/
theorem exists_joint_witness_thm01_thm02 :
    ∃ x α β μ δ : ℝ, ValidNIGParams α β μ δ ∧ 0 < nigXi x μ ∧
      nigTau α β < nigNu x μ δ ∧ 1 ≤ nigLargeParam x α μ δ ∧
      ‖nigSigmaPlus x α β μ δ‖ ≤ 1 / 2 ∧ ‖nigSigmaMinus x α β μ δ‖ ≤ 1 / 2 ∧
      nigNu x μ δ + nigTau α β < Real.pi := by
  have h29_lt : Real.sqrt 29 < 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h31_lt : Real.sqrt (31 / 4) < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcos_add : 1 / 2 ≤ Real.cos (nigNu 8 3 2 + nigTau 8 (15 / 2)) := by
    rw [Real.cos_add, cos_nigNu validNIGParams_table1_row3, cos_nigTau validNIGParams_table1_row3,
      sin_nigNu validNIGParams_table1_row3, sin_nigTau validNIGParams_table1_row3]
    simp only [nigXi_def, nigOmega_def, nigGamma_def]
    rw [show (8 - 3 : ℝ) ^ 2 + 2 ^ 2 = 29 by norm_num,
      show (8 : ℝ) ^ 2 - (15 / 2 : ℝ) ^ 2 = 31 / 4 by norm_num,
      show (8 - 3 : ℝ) / Real.sqrt 29 * (15 / 2 / 8) - 2 / Real.sqrt 29 * (Real.sqrt (31 / 4) / 8) =
        (75 / 2 - 2 * Real.sqrt (31 / 4)) / (8 * Real.sqrt 29) by ring,
      le_div_iff₀ (by positivity)]; linarith
  have hnorm_m : ‖nigSigmaMinus 8 8 (15 / 2) 3 2‖ ≤ 1 / 2 :=
    nigSigmaMinus_def 8 8 (15 / 2) 3 2 ▸ norm_nigSigma_le_half_of_cos_ge hcos_add
  refine ⟨8, 8, 15 / 2, 3, 2, validNIGParams_table1_row3, by simp; norm_num, ?_, ?_, ?_, hnorm_m,
    nigNu_add_nigTau_lt_pi_of_xi_pos_of_norm_le_half validNIGParams_table1_row3
      (by simp; norm_num) hnorm_m⟩
  · rw [nigTau_lt_nigNu_iff validNIGParams_table1_row3, nigTransitionPoint_def, nigXiZero_def,
      nigGamma_def, show (8 : ℝ) ^ 2 - (15 / 2 : ℝ) ^ 2 = 31 / 4 by norm_num]
    linarith [(lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 31 / 4))).mpr
      (by linarith : (5 : ℝ) * Real.sqrt (31 / 4) < (15 / 2) * 2)]
  · rw [nigLargeParam_def, nigOmega_def, nigXi_def, show (8 - 3 : ℝ) ^ 2 + 2 ^ 2 = 29 by norm_num]
    linarith [(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num : (1 : ℝ) ^ 2 ≤ 29)]
  · rw [nigSigmaPlus_def]; refine norm_nigSigma_le_half_of_cos_ge (hcos_add.trans ?_)
    rw [Real.cos_add, Real.cos_sub]
    nlinarith [Real.sin_pos_of_pos_of_lt_pi (nigNu_mem_Ioo (x := 8) validNIGParams_table1_row3).1
      (nigNu_mem_Ioo (x := 8) validNIGParams_table1_row3).2,
      Real.sin_pos_of_pos_of_lt_pi (nigTau_mem_Ioo validNIGParams_table1_row3).1
        (nigTau_mem_Ioo validNIGParams_table1_row3).2]

/-- Non-vacuity witness with $\xi < 0$ (Observation 5) using Table 1 Row 1 at $x = 0$. -/
theorem exists_negative_xi_witness_thm02 :
    ∃ x α β μ δ : ℝ, ValidNIGParams α β μ δ ∧ nigXi x μ < 0 ∧
      1 ≤ nigLargeParam x α μ δ ∧ ‖nigSigmaPlus x α β μ δ‖ ≤ 1 / 2 := by
  have h13_lt : Real.sqrt 13 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h48_ge : (6 : ℝ) ≤ Real.sqrt 48 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  refine ⟨0, 8, -4, 3, 2, validNIGParams_table1_row1, by simp, ?_, ?_⟩
  · rw [nigLargeParam_def, nigOmega_def, nigXi_def, show (0 - 3 : ℝ) ^ 2 + 2 ^ 2 = 13 by norm_num]
    linarith [(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num : (1 : ℝ) ^ 2 ≤ 13)]
  · rw [nigSigmaPlus_def]; refine norm_nigSigma_le_half_of_cos_ge ?_
    rw [Real.cos_sub, cos_nigNu validNIGParams_table1_row1, cos_nigTau validNIGParams_table1_row1,
      sin_nigNu validNIGParams_table1_row1, sin_nigTau validNIGParams_table1_row1]
    simp only [nigXi_def, nigOmega_def, nigGamma_def]
    rw [show (0 - 3 : ℝ) ^ 2 + 2 ^ 2 = 13 by norm_num,
      show (8 : ℝ) ^ 2 - (-4 : ℝ) ^ 2 = 48 by norm_num,
      show (0 - 3 : ℝ) / Real.sqrt 13 * (-4 / 8) + 2 / Real.sqrt 13 * (Real.sqrt 48 / 8) =
        (3 / 2 + Real.sqrt 48 / 4) / Real.sqrt 13 by ring,
      le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith

end Papers.arxiv_2509_05664
end
end
