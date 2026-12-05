module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Antonio González Layja, "Evaluating
   Six Apéry-like Series of Weight $5$", arXiv:2510.15008, https://arxiv.org/abs/2510.15008,
   DOI: https://doi.org/10.1080/10652469.2025.2507205. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15008.Defs

import PaperLib.Analysis.SpecialFunctions.LogSine
import PaperLib.Analysis.SpecialFunctions.LogSineGenerating
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fourier Series and Moment Integrals of $\ln(\sin x)$ and $\ln(\cos x)$

This module formalizes Lemma 3 of Jorge Antonio González Layja, *Evaluating Six
Apéry-like Series of Weight $5$*, `arXiv:2510.15008v1`, under standard Lean axioms.

Because the Fourier cosine series
$$-\ln 2 - \sum_{k=1}^\infty \frac{\cos(2kx)}{k} = \ln(\sin x) \quad (0 < x < \pi)$$
and
$$-\ln 2 - \sum_{k=1}^\infty \frac{(-1)^k \cos(2kx)}{k} = \ln(\cos x) \quad (|x| < \pi / 2)$$
converge conditionally rather than absolutely (at $x = \pi / 2$ the first series is the
alternating harmonic series $\sum_{k=1}^\infty (-1)^k / k$, proved not unconditionally `Summable`
in `not_summable_cos_two_mul_div_at_pi_div_two`), parts `(i)` and `(ii)` are formulated via
ordered partial sums over `Finset.Icc 1 N` as $N \to \infty$. Parts `(iii)` through `(viii)`
evaluate $\int_0^{\pi/2} x^r \ln(\sin x)\,dx$ and $\int_0^{\pi/2} x^r \ln(\cos x)\,dx$ for
$r \in \{1, 2, 3\}$ by integrating the finite Fourier expansion with remainder control,
integrating $\int_0^{\pi/2} x^r \cos(2kx)\,dx$ by parts, and summing the resulting Riemann zeta
and alternating zeta series.

## Main declarations

- `Papers.arxiv_2510_15008.not_summable_cos_two_mul_div_at_pi_div_two`: failure of unconditional
  summability of $\cos(2kx)/k$ at $x = \pi / 2 \in (0, \pi)$, justifying ordered partial sums.
- `Papers.arxiv_2510_15008.lemma3_i`, `Papers.arxiv_2510_15008.lemma3_ii`: Fourier cosine
  series of $\ln(\sin x)$ on $(0, \pi)$ and $\ln(\cos x)$ on $(-\pi/2, \pi/2)$.
- `Papers.arxiv_2510_15008.intervalIntegrable_pow_mul_log_sin`,
  `Papers.arxiv_2510_15008.intervalIntegrable_pow_mul_log_cos`: interval integrability of
  $x^r \ln(\sin x)$ and $x^r \ln(\cos x)$ on $[0, \pi/2]$ for all $r \in \mathbb{N}$.
- `Papers.arxiv_2510_15008.lemma3_iii`, `Papers.arxiv_2510_15008.lemma3_iv`,
  `Papers.arxiv_2510_15008.lemma3_v`, `Papers.arxiv_2510_15008.lemma3_vi`,
  `Papers.arxiv_2510_15008.lemma3_vii`, `Papers.arxiv_2510_15008.lemma3_viii`: closed-form
  zeta evaluations of $\int_0^{\pi/2} x^r \ln(\sin x)\,dx$ and
  $\int_0^{\pi/2} x^r \ln(\cos x)\,dx$ for $r = 1, 2, 3$.

## Source correspondence

- `main.tex` (`arXiv:2510.15008v1`), Section 2, Lemma 3
  (`\label{lma3}`, `main.tex:125-141`):
  - `(i)` (`main.tex:127`): `not_summable_cos_two_mul_div_at_pi_div_two`, `lemma3_i`
  - `(ii)` (`main.tex:128`): `lemma3_ii`
  - `(iii)` (`main.tex:129`): `intervalIntegrable_pow_mul_log_sin`, `lemma3_iii`
  - `(iv)` (`main.tex:130`): `intervalIntegrable_pow_mul_log_cos`, `lemma3_iv`
  - `(v)` (`main.tex:131`): `lemma3_v`
  - `(vi)` (`main.tex:132`): `lemma3_vi`
  - `(vii)` (`main.tex:133`): `lemma3_vii`
  - `(viii)` (`main.tex:134`): `lemma3_viii`
-/

public section

namespace Papers.arxiv_2510_15008

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Conditional Convergence Benchmark and Finite Index Helpers -/

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), Finset.sum_range_succ, ih]

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma cont_int {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f volume a b := hf.intervalIntegrable a b

/-- At $x = \pi / 2 \in (0, \pi)$, the Fourier summand $\cos(2(k+1)x)/(k+1) = (-1)^{k+1}/(k+1)$
is not unconditionally summable in $\mathbb{R}$, so the Fourier series of $\ln(\sin x)$ must be
expressed via ordered partial sums. -/
theorem not_summable_cos_two_mul_div_at_pi_div_two :
    ¬ Summable (fun k : ℕ ↦
        Real.cos (2 * ((k + 1 : ℕ) : ℝ) * (Real.pi / 2)) / ((k + 1 : ℕ) : ℝ)) := by
  intro hsum
  have hnorm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    refine hsum.norm.congr fun k ↦ ?_
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [show 2 * ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) = ((k + 1 : ℕ) : ℝ) * Real.pi by ring,
      Real.cos_nat_mul_pi, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos hk_pos]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hnorm)

/-! ### Integral Remainder Representation and Fourier Series `(i)`–`(ii)` -/

private noncomputable def fourierDenom (x t : ℝ) : ℝ := (1 - t) ^ 2 + 4 * t * Real.sin x ^ 2

private lemma fourierDenom_eq_quad (x t : ℝ) :
    fourierDenom x t = 1 - 2 * t * Real.cos (2 * x) + t ^ 2 := by
  dsimp [fourierDenom]; rw [Real.cos_two_mul]; linear_combination 4 * t * Real.sin_sq_add_cos_sq x

private lemma fourierDenom_lower_bound {x t : ℝ} (hx0 : 0 < x) (hxπ : x < Real.pi) (ht0 : 0 ≤ t) :
    min (1 / 2) (Real.sin x) ^ 2 ≤ fourierDenom x t := by
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
  have hc_pos : 0 < min (1 / 2) (Real.sin x) := lt_min (by positivity) hsin
  dsimp [fourierDenom]
  rcases le_or_gt t (1 / 2) with ht | ht
  · have hsq : min (1 / 2) (Real.sin x) ^ 2 ≤ (1 - t) ^ 2 :=
      pow_le_pow_left₀ hc_pos.le ((min_le_left _ _).trans (by linarith)) 2
    have hnonneg : 0 ≤ 4 * t * Real.sin x ^ 2 := by positivity
    linarith
  · have h1 : min (1 / 2) (Real.sin x) ^ 2 ≤ Real.sin x ^ 2 :=
      pow_le_pow_left₀ hc_pos.le (min_le_right _ _) 2
    have h2 : Real.sin x ^ 2 ≤ 4 * t * Real.sin x ^ 2 := by nlinarith
    linarith [sq_nonneg (1 - t)]

private lemma fourierDenom_pos {x t : ℝ} (hx0 : 0 < x) (hxπ : x < Real.pi) (ht0 : 0 ≤ t) :
    0 < fourierDenom x t := by
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
  exact (by positivity : 0 < min (1 / 2) (Real.sin x) ^ 2).trans_le
    (fourierDenom_lower_bound hx0 hxπ ht0)

private noncomputable def fourierRemKernel (N : ℕ) (x t : ℝ) : ℝ :=
  t ^ N * ((Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I)) ^ (N + 1) /
    (1 - (t : ℂ) * Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I))).re

private lemma normSq_one_sub_mul_exp (x t : ℝ) :
    Complex.normSq (1 - (t : ℂ) * Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I)) =
      fourierDenom x t := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul,
    sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero, zero_sub]
  rw [fourierDenom_eq_quad]
  linear_combination (t ^ 2) * Real.sin_sq_add_cos_sq (2 * x)

private lemma one_sub_mul_exp_ne_zero {x t : ℝ} (hx0 : 0 < x) (hxπ : x < Real.pi) (ht0 : 0 ≤ t) :
    1 - (t : ℂ) * Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  have hsq : Complex.normSq (1 - (t : ℂ) * Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I)) = 0 := by
    rw [hzero, map_zero]
  rw [normSq_one_sub_mul_exp] at hsq
  exact (fourierDenom_pos hx0 hxπ ht0).ne' hsq

private lemma complex_geom_sum_identity {z w : ℂ} (hw : 1 - w ≠ 0) (N : ℕ) :
    ∑ k ∈ Finset.range N, z * w ^ k = z / (1 - w) - z * w ^ N / (1 - w) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp [hw]; ring

private lemma fourier_pointwise_geom_re {x t : ℝ} (hx0 : 0 < x) (hxπ : x < Real.pi)
    (ht0 : 0 ≤ t) (N : ℕ) :
    ∑ k ∈ Finset.range N, t ^ k * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * x) =
      (Real.cos (2 * x) - t) / fourierDenom x t - fourierRemKernel N x t := by
  let z : ℂ := Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I)
  have hgeom := congrArg Complex.re (complex_geom_sum_identity
    (z := z) (w := (t : ℂ) * z) (one_sub_mul_exp_ne_zero hx0 hxπ ht0) N)
  have hlhs : (∑ k ∈ Finset.range N, z * ((t : ℂ) * z) ^ k).re =
      ∑ k ∈ Finset.range N, t ^ k * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * x) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzpow : z * ((t : ℂ) * z) ^ k =
        (t : ℂ) ^ k * Complex.exp (((2 * ((k + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
      rw [mul_pow, show z * ((t : ℂ) ^ k * z ^ k) = (t : ℂ) ^ k * z ^ (k + 1) by
        rw [pow_succ]; ring, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hzpow, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  have hrhs1 : (z / (1 - (t : ℂ) * z)).re = (Real.cos (2 * x) - t) / fourierDenom x t := by
    rw [Complex.div_re, normSq_one_sub_mul_exp]
    simp only [z, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.sub_re,
      Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero, zero_sub]
    rw [← add_div]; congr 1; linear_combination -t * Real.sin_sq_add_cos_sq (2 * x)
  have hrhs2 : (z * ((t : ℂ) * z) ^ N / (1 - (t : ℂ) * z)).re = fourierRemKernel N x t := by
    rw [show z * ((t : ℂ) * z) ^ N / (1 - (t : ℂ) * z) =
        (t : ℂ) ^ N * (z ^ (N + 1) / (1 - (t : ℂ) * z)) by rw [mul_pow, pow_succ]; ring,
      ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    rfl
  rw [hlhs, Complex.sub_re, hrhs1, hrhs2] at hgeom
  exact hgeom

private lemma norm_fourierRemKernel_le (x : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (N : ℕ) :
    ‖fourierRemKernel N x t‖ ≤ t ^ N / Real.sqrt (fourierDenom x t) := by
  let z : ℂ := Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I)
  rw [fourierRemKernel, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0 N)]
  have hre : |(z ^ (N + 1) / (1 - (t : ℂ) * z)).re| ≤ 1 / Real.sqrt (fourierDenom x t) :=
    (Complex.abs_re_le_norm _).trans_eq <| by
      rw [norm_div, norm_pow, show ‖z‖ = 1 from Complex.norm_exp_ofReal_mul_I (2 * x), one_pow,
        Complex.norm_def, normSq_one_sub_mul_exp]
  calc t ^ N * |(z ^ (N + 1) / (1 - (t : ℂ) * z)).re|
      ≤ t ^ N * (1 / Real.sqrt (fourierDenom x t)) :=
        mul_le_mul_of_nonneg_left hre (pow_nonneg ht0 N)
    _ = t ^ N / Real.sqrt (fourierDenom x t) := by ring

private lemma integral_fourier_main_term {x : ℝ} (hx0 : 0 < x) (hxπ : x < Real.pi) :
    ∫ t in (0 : ℝ)..1, (Real.cos (2 * x) - t) / fourierDenom x t =
      -Real.log 2 - Real.log (Real.sin x) := by
  let F : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.log (fourierDenom x t)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F ((Real.cos (2 * x) - t) / fourierDenom x t) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hpos : 0 < fourierDenom x t := fourierDenom_pos hx0 hxπ ht.1
    have hd_quad : HasDerivAt (fourierDenom x) (-2 * (Real.cos (2 * x) - t)) t := by
      rw [funext (fourierDenom_eq_quad x)]
      exact (((hasDerivAt_const t (1 : ℝ)).sub
        (((hasDerivAt_id' t).const_mul 2).mul_const (Real.cos (2 * x)))).add
        (hasDerivAt_pow 2 t)).congr_deriv (by push_cast; ring)
    exact ((hd_quad.log hpos.ne').const_mul (-(1 / 2 : ℝ))).congr_deriv (by field_simp [hpos.ne'])
  have hcont : ContinuousOn (fun t : ℝ ↦ (Real.cos (2 * x) - t) / fourierDenom x t)
      (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by unfold fourierDenom; fun_prop)
      fun t ht ↦ (fourierDenom_pos hx0 hxπ ht.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
  dsimp [F]
  rw [show fourierDenom x 0 = 1 by simp [fourierDenom],
    show fourierDenom x 1 = (2 * Real.sin x) ^ 2 by dsimp [fourierDenom]; ring,
    Real.log_one, mul_zero, sub_zero, Real.log_pow, Nat.cast_ofNat,
    Real.log_mul two_ne_zero hsin_pos.ne']
  ring

private lemma fourier_partial_sum_sub_log_sin_eq_integral {x : ℝ} (hx0 : 0 < x)
    (hxπ : x < Real.pi) (N : ℕ) :
    (-Real.log 2 - ∑ k ∈ Finset.Icc 1 N, Real.cos (2 * (k : ℝ) * x) / (k : ℝ)) -
        Real.log (Real.sin x) =
      ∫ t in (0 : ℝ)..1, fourierRemKernel N x t := by
  have hint_main : IntervalIntegrable
      (fun t : ℝ ↦ (Real.cos (2 * x) - t) / fourierDenom x t) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by unfold fourierDenom; fun_prop)
      fun t ht ↦ (fourierDenom_pos hx0 hxπ ht.1).ne'
  have hint_rem : IntervalIntegrable (fourierRemKernel N x) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
    unfold fourierRemKernel
    exact ContinuousOn.mul (by fun_prop) (Complex.continuous_re.comp_continuousOn <|
      ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦
        one_sub_mul_exp_ne_zero hx0 hxπ ht.1)
  have hlhs : ∫ t in (0 : ℝ)..1,
      (∑ k ∈ Finset.range N, t ^ k * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * x)) =
      ∑ k ∈ Finset.Icc 1 N, Real.cos (2 * (k : ℝ) * x) / (k : ℝ) := by
    rw [intervalIntegral.integral_finsetSum (fun k _ ↦ cont_int (by fun_prop) 0 1),
      sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero k),
      one_pow, sub_zero, Nat.cast_add, Nat.cast_one]; ring
  have hcongr : ∫ t in (0 : ℝ)..1,
      (∑ k ∈ Finset.range N, t ^ k * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * x)) =
      (∫ t in (0 : ℝ)..1, (Real.cos (2 * x) - t) / fourierDenom x t) -
        ∫ t in (0 : ℝ)..1, fourierRemKernel N x t := by
    rw [← intervalIntegral.integral_sub hint_main hint_rem]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact fourier_pointwise_geom_re hx0 hxπ ht.1 N
  rw [hlhs, integral_fourier_main_term hx0 hxπ] at hcongr
  linarith

/-- For $0 < x < \pi$, the Fourier series $-\ln 2 - \sum_{k=1}^\infty \frac{\cos(2kx)}{k}$
converges to $\ln(\sin x)$. -/
theorem lemma3_i {x : ℝ} (hx0 : 0 < x) (hxπ : x < Real.pi) :
    Filter.Tendsto
      (fun N : ℕ ↦ -Real.log 2 - ∑ k ∈ Finset.Icc 1 N, Real.cos (2 * (k : ℝ) * x) / (k : ℝ))
      Filter.atTop (𝓝 (Real.log (Real.sin x))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let c : ℝ := min (1 / 2) (Real.sin x)
  have hc_pos : 0 < c := lt_min (by positivity) (Real.sin_pos_of_pos_of_lt_pi hx0 hxπ)
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun N : ℕ ↦ 1 / (c * ((N : ℝ) + 1))) (fun N ↦ ?_) ?_
  · rw [fourier_partial_sum_sub_log_sin_eq_integral hx0 hxπ N]
    refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (f := fourierRemKernel N x) (g := fun t ↦ t ^ N / c)
      (Filter.Eventually.of_forall fun t ht ↦ ?_) (cont_int (by fun_prop) 0 1)).trans_eq ?_
    · have h2 : c ≤ Real.sqrt (fourierDenom x t) := by
        rw [← Real.sqrt_sq hc_pos.le]
        exact Real.sqrt_le_sqrt (fourierDenom_lower_bound hx0 hxπ ht.1.le)
      exact (norm_fourierRemKernel_le x ht.1.le N).trans
        (div_le_div_of_nonneg_left (pow_nonneg ht.1.le N) hc_pos h2)
    · simp only [div_eq_mul_inv]
      rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero N),
        one_pow, sub_zero]
      field_simp [hc_pos.ne']
  · simpa [div_div, mul_comm] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c⁻¹

/-- For $|x| < \pi / 2$, the alternating Fourier series
$-\ln 2 - \sum_{k=1}^\infty \frac{(-1)^k \cos(2kx)}{k}$ converges to $\ln(\cos x)$. -/
theorem lemma3_ii {x : ℝ} (hx : |x| < Real.pi / 2) :
    Filter.Tendsto
      (fun N : ℕ ↦
        -Real.log 2 - ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k * Real.cos (2 * (k : ℝ) * x) / (k : ℝ))
      Filter.atTop (𝓝 (Real.log (Real.cos x))) := by
  have hx_bounds := abs_lt.mp hx
  have hshift := lemma3_i (x := x + Real.pi / 2) (by linarith) (by linarith)
  rw [Real.sin_add_pi_div_two] at hshift
  refine hshift.congr fun N ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show 2 * (k : ℝ) * (x + Real.pi / 2) = 2 * (k : ℝ) * x + (k : ℝ) * Real.pi by ring,
    Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, mul_zero, sub_zero, mul_comm]

/-! ### Trigonometric Moment Integrals by Parts -/

private lemma hasDerivAt_sin_two_mul (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (2 * (k : ℝ) * t))
      (2 * (k : ℝ) * Real.cos (2 * (k : ℝ) * x)) x :=
  (((hasDerivAt_id' x).const_mul (2 * (k : ℝ))).sin).congr_deriv (by ring)

private lemma hasDerivAt_cos_two_mul (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (2 * (k : ℝ) * t))
      (-(2 * (k : ℝ) * Real.sin (2 * (k : ℝ) * x))) x :=
  (((hasDerivAt_id' x).const_mul (2 * (k : ℝ))).cos).congr_deriv (by ring)

private lemma integral_sin_two_mul {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin (2 * (k : ℝ) * x) =
      (1 - (-1 : ℝ) ^ k) / (2 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ ↦ -Real.cos (2 * (k : ℝ) * t) / (2 * (k : ℝ)))
        (Real.sin (2 * (k : ℝ) * x)) x := fun x _ ↦
    ((hasDerivAt_cos_two_mul k x).neg.div_const (2 * (k : ℝ))).congr_deriv (by field_simp [hk_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (cont_int (by fun_prop) _ _),
    show 2 * (k : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi by ring, Real.cos_nat_mul_pi, mul_zero,
    Real.cos_zero]
  ring

private lemma integral_cos_two_mul {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * (k : ℝ) * x) = 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ ↦ Real.sin (2 * (k : ℝ) * t) / (2 * (k : ℝ)))
        (Real.cos (2 * (k : ℝ) * x)) x := fun x _ ↦
    ((hasDerivAt_sin_two_mul k x).div_const (2 * (k : ℝ))).congr_deriv (by field_simp [hk_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (cont_int (by fun_prop) _ _),
    show 2 * (k : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi by ring, Real.sin_nat_mul_pi, mul_zero,
    Real.sin_zero, zero_div, sub_self]

private lemma integral_pow_mul_sin_ibp (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ (m + 1) * Real.sin (2 * (k : ℝ) * x) =
      -(Real.pi / 2) ^ (m + 1) * (-1 : ℝ) ^ k / (2 * (k : ℝ)) +
        (((m + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) *
          ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ m * Real.cos (2 * (k : ℝ) * x) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := Real.pi / 2)
    (u := fun x ↦ x ^ (m + 1)) (u' := fun x ↦ ((m + 1 : ℕ) : ℝ) * x ^ m)
    (v := fun x ↦ -Real.cos (2 * (k : ℝ) * x) / (2 * (k : ℝ)))
    (v' := fun x ↦ Real.sin (2 * (k : ℝ) * x))
    (fun x _ ↦ by simpa using hasDerivAt_pow (m + 1) x)
    (fun x _ ↦ ((hasDerivAt_cos_two_mul k x).neg.div_const (2 * (k : ℝ))).congr_deriv
      (by field_simp [hk_ne]))
    (cont_int (by fun_prop) _ _) (cont_int (by fun_prop) _ _)
  have hrem : ∫ x in (0 : ℝ)..(Real.pi / 2),
      (((m + 1 : ℕ) : ℝ) * x ^ m) * (-Real.cos (2 * (k : ℝ) * x) / (2 * (k : ℝ))) =
      -(((m + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) *
        ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ m * Real.cos (2 * (k : ℝ) * x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hibp, hrem, zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero,
    show 2 * (k : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi by ring, Real.cos_nat_mul_pi]
  ring

private lemma integral_pow_mul_cos_ibp (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ (m + 1) * Real.cos (2 * (k : ℝ) * x) =
      -(((m + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) *
        ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ m * Real.sin (2 * (k : ℝ) * x) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := Real.pi / 2)
    (u := fun x ↦ x ^ (m + 1)) (u' := fun x ↦ ((m + 1 : ℕ) : ℝ) * x ^ m)
    (v := fun x ↦ Real.sin (2 * (k : ℝ) * x) / (2 * (k : ℝ)))
    (v' := fun x ↦ Real.cos (2 * (k : ℝ) * x))
    (fun x _ ↦ by simpa using hasDerivAt_pow (m + 1) x)
    (fun x _ ↦ ((hasDerivAt_sin_two_mul k x).div_const (2 * (k : ℝ))).congr_deriv
      (by field_simp [hk_ne]))
    (cont_int (by fun_prop) _ _) (cont_int (by fun_prop) _ _)
  have hrem : ∫ x in (0 : ℝ)..(Real.pi / 2),
      (((m + 1 : ℕ) : ℝ) * x ^ m) * (Real.sin (2 * (k : ℝ) * x) / (2 * (k : ℝ))) =
      (((m + 1 : ℕ) : ℝ) / (2 * (k : ℝ))) *
        ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ m * Real.sin (2 * (k : ℝ) * x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hibp, hrem, zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero,
    show 2 * (k : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi by ring, Real.sin_nat_mul_pi, zero_div,
    mul_zero, zero_sub]
  ring

private lemma integral_mul_sin_two_mul {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x * Real.sin (2 * (k : ℝ) * x) =
      -Real.pi * (-1 : ℝ) ^ k / (4 * (k : ℝ)) := by
  rw [show (fun x : ℝ ↦ x * Real.sin (2 * (k : ℝ) * x)) =
      fun x : ℝ ↦ x ^ 1 * Real.sin (2 * (k : ℝ) * x) by funext x; rw [pow_one],
    integral_pow_mul_sin_ibp 0 hk]
  simp only [pow_zero, one_mul, integral_cos_two_mul hk, mul_zero, add_zero]; push_cast; ring

private lemma integral_mul_cos_two_mul {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x * Real.cos (2 * (k : ℝ) * x) =
      ((-1 : ℝ) ^ k - 1) / (4 * (k : ℝ) ^ 2) := by
  rw [show (fun x : ℝ ↦ x * Real.cos (2 * (k : ℝ) * x)) =
      fun x : ℝ ↦ x ^ 1 * Real.cos (2 * (k : ℝ) * x) by funext x; rw [pow_one],
    integral_pow_mul_cos_ibp 0 hk]
  simp only [pow_zero, one_mul, integral_sin_two_mul hk]; push_cast; ring

private lemma integral_sq_mul_sin_two_mul {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 2 * Real.sin (2 * (k : ℝ) * x) =
      -Real.pi ^ 2 * (-1 : ℝ) ^ k / (8 * (k : ℝ)) + ((-1 : ℝ) ^ k - 1) / (4 * (k : ℝ) ^ 3) := by
  rw [integral_pow_mul_sin_ibp 1 hk]; simp only [pow_one, integral_mul_cos_two_mul hk]
  push_cast; ring

private lemma integral_sq_mul_cos_two_mul {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 2 * Real.cos (2 * (k : ℝ) * x) =
      Real.pi * (-1 : ℝ) ^ k / (4 * (k : ℝ) ^ 2) := by
  rw [integral_pow_mul_cos_ibp 1 hk]; simp only [pow_one, integral_mul_sin_two_mul hk]
  push_cast; ring

private lemma integral_cube_mul_cos_two_mul {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 3 * Real.cos (2 * (k : ℝ) * x) =
      3 * Real.pi ^ 2 * (-1 : ℝ) ^ k / (16 * (k : ℝ) ^ 2) -
        3 * ((-1 : ℝ) ^ k - 1) / (8 * (k : ℝ) ^ 4) := by
  rw [integral_pow_mul_cos_ibp 2 hk]; simp only [integral_sq_mul_sin_two_mul hk]; push_cast; ring

/-! ### Interval Integrability and Uniform Remainder Decay on $[0, \pi / 2]$ -/

private lemma intervalIntegrable_log_sin :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (Real.sin x)) volume (0 : ℝ) (Real.pi / 2) := by
  have hbase :=
    (Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 0 Real.pi).comp_mul_left
      (c := (2 : ℝ))
  rw [zero_div] at hbase
  refine (hbase.sub (intervalIntegrable_const (c := Real.log 2))).congr fun x hx ↦ ?_
  rw [uIoc_of_le (by positivity)] at hx
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
  simp only [pow_zero, pow_one, one_mul, show 2 * x / 2 = x by ring]
  rw [abs_of_pos (by positivity), Real.log_mul two_ne_zero hsin_pos.ne']; ring

private lemma intervalIntegrable_log_cos :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (Real.cos x)) volume (0 : ℝ) (Real.pi / 2) := by
  have hsub := (intervalIntegrable_log_sin.comp_sub_left (Real.pi / 2)).symm
  rw [sub_self, sub_zero] at hsub
  exact hsub.congr fun x _ ↦ by rw [Real.sin_pi_div_two_sub]

/-- For every $r \in \mathbb{N}$, $x^r \ln(\sin x)$ is interval integrable on $[0, \pi / 2]$. -/
theorem intervalIntegrable_pow_mul_log_sin (r : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ r * Real.log (Real.sin x))
      MeasureTheory.volume (0 : ℝ) (Real.pi / 2) :=
  intervalIntegrable_log_sin.continuousOn_mul (by fun_prop)

/-- For every $r \in \mathbb{N}$, $x^r \ln(\cos x)$ is interval integrable on $[0, \pi / 2]$. -/
theorem intervalIntegrable_pow_mul_log_cos (r : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ r * Real.log (Real.cos x))
      MeasureTheory.volume (0 : ℝ) (Real.pi / 2) :=
  intervalIntegrable_log_cos.continuousOn_mul (by fun_prop)

private noncomputable def fourierSinRem (N : ℕ) (x : ℝ) : ℝ :=
  (-Real.log 2 - ∑ k ∈ Finset.Icc 1 N, Real.cos (2 * (k : ℝ) * x) / (k : ℝ)) -
    Real.log (Real.sin x)

private lemma intervalIntegrable_pow_mul_fourierSinRem (r N : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ r * fourierSinRem N x) volume (0 : ℝ) (Real.pi / 2) := by
  have hconst := cont_int (f := fun x : ℝ ↦ x ^ r * (-Real.log 2)) (by fun_prop) 0 (Real.pi / 2)
  have hsum := cont_int
    (f := fun x : ℝ ↦ x ^ r * ∑ k ∈ Finset.Icc 1 N, Real.cos (2 * (k : ℝ) * x) / (k : ℝ))
    (by fun_prop) 0 (Real.pi / 2)
  exact ((hconst.sub hsum).sub (intervalIntegrable_pow_mul_log_sin r)).congr fun x _ ↦ by
    dsimp [fourierSinRem]; ring

private lemma mul_div_sqrt_fourierDenom_le_pi {x t : ℝ} (hx0 : 0 < x) (hx_half : x ≤ Real.pi / 2)
    (ht0 : 0 ≤ t) :
    x / Real.sqrt (fourierDenom x t) ≤ Real.pi := by
  have hxπ : x < Real.pi := by linarith [Real.pi_pos]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (fourierDenom_pos hx0 hxπ ht0))]
  rcases le_or_gt t (1 / 2) with ht | ht
  · have hsq : (1 / 2 : ℝ) ^ 2 ≤ fourierDenom x t := by
      dsimp [fourierDenom]
      have h1 : (1 / 2 : ℝ) ^ 2 ≤ (1 - t) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h2 : 0 ≤ 4 * t * Real.sin x ^ 2 := by positivity
      linarith
    have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (fourierDenom x t) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt hsq
    nlinarith [Real.pi_pos]
  · have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxπ
    have hsq : Real.sin x ^ 2 ≤ fourierDenom x t := by
      dsimp [fourierDenom]
      have h1 : Real.sin x ^ 2 ≤ 4 * t * Real.sin x ^ 2 := by nlinarith
      linarith [sq_nonneg (1 - t)]
    have hsqrt : Real.sin x ≤ Real.sqrt (fourierDenom x t) := by
      rw [← Real.sqrt_sq hsin_pos.le]; exact Real.sqrt_le_sqrt hsq
    have hmul := mul_le_mul_of_nonneg_left
      ((Real.mul_le_sin hx0.le hx_half).trans hsqrt) Real.pi_pos.le
    have hcancel : Real.pi * (2 / Real.pi * x) = 2 * x := by field_simp [Real.pi_ne_zero]
    linarith

private lemma integral_fourierSinRem_zero (N : ℕ) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), fourierSinRem N x = 0 := by
  have hint_log : IntervalIntegrable (fun x : ℝ ↦ -Real.log 2 - Real.log (Real.sin x))
      volume 0 (Real.pi / 2) := intervalIntegrable_const.sub intervalIntegrable_log_sin
  have hint_sum := cont_int
    (f := fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 N, Real.cos (2 * (k : ℝ) * x) / (k : ℝ))
    (by fun_prop) 0 (Real.pi / 2)
  have hlog_zero : ∫ x in (0 : ℝ)..(Real.pi / 2), (-Real.log 2 - Real.log (Real.sin x)) = 0 := by
    have hls := Real.logSine_two_pi; rw [Real.logSine_def] at hls
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi / 2)
      (c := (2 : ℝ)) (fun θ ↦ θ ^ 0 * (Real.log |2 * Real.sin (θ / 2)|) ^ (2 - 1 - 0)) two_ne_zero
    have h1 : ∫ θ in (0 : ℝ)..Real.pi,
        θ ^ 0 * (Real.log |2 * Real.sin (θ / 2)|) ^ (2 - 1 - 0) = 0 := by linarith
    rw [mul_zero, show 2 * (Real.pi / 2) = Real.pi by ring, h1, smul_zero] at hcomp
    have hzero : ∫ x in (0 : ℝ)..(Real.pi / 2), Real.log |2 * Real.sin x| = 0 :=
      (intervalIntegral.integral_congr fun x _ ↦ by
        rw [pow_zero, one_mul, show 2 - 1 - 0 = 1 by omega, pow_one,
          show 2 * x / 2 = x by ring]).trans hcomp
    have heq : ∫ x in (0 : ℝ)..(Real.pi / 2), (-Real.log 2 - Real.log (Real.sin x)) =
        ∫ x in (0 : ℝ)..(Real.pi / 2), -Real.log |2 * Real.sin x| := by
      rw [intervalIntegral.integral_of_le (by positivity),
        intervalIntegral.integral_of_le (by positivity)]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      have hsin_pos : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
      rw [abs_of_pos (by positivity), Real.log_mul two_ne_zero hsin_pos.ne']; ring
    rw [heq, intervalIntegral.integral_neg, hzero, neg_zero]
  have hcos_zero : ∫ x in (0 : ℝ)..(Real.pi / 2),
      (∑ k ∈ Finset.Icc 1 N, Real.cos (2 * (k : ℝ) * x) / (k : ℝ)) = 0 := by
    rw [intervalIntegral.integral_finsetSum (fun k _ ↦ cont_int (by fun_prop) _ _)]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [intervalIntegral.integral_div, integral_cos_two_mul (Finset.mem_Icc.mp hk).1, zero_div]
  rw [show ∫ x in (0 : ℝ)..(Real.pi / 2), fourierSinRem N x =
      (∫ x in (0 : ℝ)..(Real.pi / 2), (-Real.log 2 - Real.log (Real.sin x))) -
        ∫ x in (0 : ℝ)..(Real.pi / 2),
          (∑ k ∈ Finset.Icc 1 N, Real.cos (2 * (k : ℝ) * x) / (k : ℝ)) from by
    rw [← intervalIntegral.integral_sub hint_log hint_sum]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [fourierSinRem]; ring,
    hlog_zero, hcos_zero, sub_self]

private lemma tendsto_integral_pow_mul_fourierSinRem (r : ℕ) :
    Tendsto (fun N : ℕ ↦ ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * fourierSinRem N x)
      atTop (𝓝 0) := by
  cases r with
  | zero => simp only [pow_zero, one_mul, integral_fourierSinRem_zero]; exact tendsto_const_nhds
  | succ m =>
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun N : ℕ ↦ Real.pi ^ (m + 1) / ((N : ℝ) + 1) * |Real.pi / 2 - 0|) (fun N ↦ ?_) ?_
    · refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le (by positivity)] at hx
      have hxπ : x < Real.pi := by linarith [hx.2, Real.pi_pos]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx.1.le (m + 1)), fourierSinRem,
        fourier_partial_sum_sub_log_sin_eq_integral hx.1 hxπ N, ← Real.norm_eq_abs]
      have hrem_le : ‖∫ t in (0 : ℝ)..1, fourierRemKernel N x t‖ ≤
          (Real.pi / x) * (1 / ((N : ℝ) + 1)) := by
        refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (f := fourierRemKernel N x) (g := fun t ↦ (Real.pi / x) * t ^ N)
          (Filter.Eventually.of_forall fun t ht ↦ ?_) (cont_int (by fun_prop) 0 1)).trans_eq ?_
        · have hden_pos : 0 < Real.sqrt (fourierDenom x t) :=
            Real.sqrt_pos.mpr (fourierDenom_pos hx.1 hxπ ht.1.le)
          have hxd := mul_div_sqrt_fourierDenom_le_pi hx.1 hx.2 ht.1.le
          have hinv : 1 / Real.sqrt (fourierDenom x t) ≤ Real.pi / x := by
            rw [div_le_div_iff₀ hden_pos hx.1]
            linarith [(div_le_iff₀ hden_pos).mp hxd]
          calc ‖fourierRemKernel N x t‖
              ≤ t ^ N * (1 / Real.sqrt (fourierDenom x t)) := by
                simpa [div_eq_mul_inv] using norm_fourierRemKernel_le x ht.1.le N
            _ ≤ t ^ N * (Real.pi / x) := mul_le_mul_of_nonneg_left hinv (pow_nonneg ht.1.le N)
            _ = (Real.pi / x) * t ^ N := mul_comm _ _
        · rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero N),
            one_pow, sub_zero, one_div]
      have hxm : x ^ m ≤ Real.pi ^ m :=
        pow_le_pow_left₀ hx.1.le (by linarith [hx.2, Real.pi_pos]) m
      calc x ^ (m + 1) * ‖∫ t in (0 : ℝ)..1, fourierRemKernel N x t‖
          ≤ x ^ (m + 1) * ((Real.pi / x) * (1 / ((N : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hrem_le (pow_nonneg hx.1.le (m + 1))
        _ = x ^ m * Real.pi / ((N : ℝ) + 1) := by rw [pow_succ]; field_simp [hx.1.ne']
        _ ≤ Real.pi ^ m * Real.pi / ((N : ℝ) + 1) := by gcongr
        _ = Real.pi ^ (m + 1) / ((N : ℝ) + 1) := by rw [pow_succ]
    · simpa [div_eq_mul_inv] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (Real.pi ^ (m + 1))).mul_const |Real.pi / 2 - 0|

private lemma tendsto_integral_pow_mul_fourier_of_rem {g : ℝ → ℝ} (c : ℕ → ℝ) (r : ℕ)
    (hg : IntervalIntegrable g volume 0 (Real.pi / 2))
    (hrem : Tendsto (fun N : ℕ ↦ ∫ x in (0 : ℝ)..(Real.pi / 2),
      x ^ r * ((-Real.log 2 - ∑ k ∈ Finset.Icc 1 N, c k * Real.cos (2 * (k : ℝ) * x) / (k : ℝ)) -
        g x)) atTop (𝓝 0)) :
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (c k / (k : ℝ)) * ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * Real.cos (2 * (k : ℝ) * x))
      atTop (𝓝 (∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * (-Real.log 2 - g x))) := by
  have hint_target : IntervalIntegrable (fun x : ℝ ↦ x ^ r * (-Real.log 2 - g x))
      volume 0 (Real.pi / 2) := (intervalIntegrable_const.sub hg).continuousOn_mul (by fun_prop)
  have hsub := tendsto_const_nhds
    (x := ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * (-Real.log 2 - g x)).sub hrem
  rw [sub_zero] at hsub
  refine hsub.congr fun N ↦ ?_
  have hint_rem : IntervalIntegrable (fun x : ℝ ↦
      x ^ r * ((-Real.log 2 - ∑ k ∈ Finset.Icc 1 N, c k * Real.cos (2 * (k : ℝ) * x) / (k : ℝ)) -
        g x)) volume 0 (Real.pi / 2) :=
    (hint_target.sub <| cont_int
      (f := fun x : ℝ ↦ x ^ r * ∑ k ∈ Finset.Icc 1 N, c k * Real.cos (2 * (k : ℝ) * x) / (k : ℝ))
      (by fun_prop) 0 (Real.pi / 2)).congr fun x _ ↦ by ring
  rw [← intervalIntegral.integral_sub hint_target hint_rem,
    show ∫ x in (0 : ℝ)..(Real.pi / 2), (x ^ r * (-Real.log 2 - g x) -
      x ^ r * ((-Real.log 2 - ∑ k ∈ Finset.Icc 1 N, c k * Real.cos (2 * (k : ℝ) * x) / (k : ℝ)) -
        g x)) = ∫ x in (0 : ℝ)..(Real.pi / 2),
          (∑ k ∈ Finset.Icc 1 N, (c k / (k : ℝ)) * (x ^ r * Real.cos (2 * (k : ℝ) * x))) from by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hsum_eq : x ^ r * (∑ k ∈ Finset.Icc 1 N, c k * Real.cos (2 * (k : ℝ) * x) / (k : ℝ)) =
          ∑ k ∈ Finset.Icc 1 N, (c k / (k : ℝ)) * (x ^ r * Real.cos (2 * (k : ℝ) * x)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith,
    intervalIntegral.integral_finsetSum (fun k _ ↦ cont_int (by fun_prop) _ _)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const_mul]

private lemma tendsto_integral_pow_mul_fourier_sin (r : ℕ) :
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (1 / (k : ℝ)) * ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * Real.cos (2 * (k : ℝ) * x))
      atTop (𝓝 (∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * (-Real.log 2 - Real.log (Real.sin x)))) :=
  tendsto_integral_pow_mul_fourier_of_rem (fun _ ↦ 1) r intervalIntegrable_log_sin <|
    (tendsto_integral_pow_mul_fourierSinRem r).congr fun N ↦
      intervalIntegral.integral_congr fun x _ ↦ by simp [fourierSinRem]

private lemma tendsto_integral_pow_mul_fourier_cos (r : ℕ) :
    Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ k / (k : ℝ)) *
          ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * Real.cos (2 * (k : ℝ) * x))
      atTop
      (𝓝 (∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * (-Real.log 2 - Real.log (Real.cos x)))) := by
  refine tendsto_integral_pow_mul_fourier_of_rem (fun k ↦ (-1 : ℝ) ^ k) r
    intervalIntegrable_log_cos ?_
  have hpoly_rem : Tendsto
      (fun N : ℕ ↦ ∫ y in (0 : ℝ)..(Real.pi / 2), (Real.pi / 2 - y) ^ r * fourierSinRem N y)
      atTop (𝓝 0) := by
    have hbinom : ∀ N : ℕ,
        ∫ y in (0 : ℝ)..(Real.pi / 2), (Real.pi / 2 - y) ^ r * fourierSinRem N y =
          ∑ j ∈ Finset.range (r + 1),
            ((-1 : ℝ) ^ j * (Real.pi / 2) ^ (r - j) * (r.choose j : ℝ)) *
              ∫ y in (0 : ℝ)..(Real.pi / 2), y ^ j * fourierSinRem N y := fun N ↦ by
      have hexp : ∀ y : ℝ, (Real.pi / 2 - y) ^ r * fourierSinRem N y =
          ∑ j ∈ Finset.range (r + 1),
            ((-1 : ℝ) ^ j * (Real.pi / 2) ^ (r - j) * (r.choose j : ℝ)) *
              (y ^ j * fourierSinRem N y) := fun y ↦ by
        rw [sub_eq_add_neg, add_comm, add_pow, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_pow]; ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_finsetSum
        (fun j _ ↦ (intervalIntegrable_pow_mul_fourierSinRem j N).const_mul _)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [intervalIntegral.integral_const_mul]
    simp_rw [hbinom]
    exact tendsto_sum_zero (Finset.range (r + 1)) fun j _ ↦ by
      simpa using (tendsto_integral_pow_mul_fourierSinRem j).const_mul
        ((-1 : ℝ) ^ j * (Real.pi / 2) ^ (r - j) * (r.choose j : ℝ))
  refine hpoly_rem.congr fun N ↦ ?_
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun y ↦ (Real.pi / 2 - y) ^ r * fourierSinRem N y) (Real.pi / 2)
    (a := (0 : ℝ)) (b := Real.pi / 2)
  rw [sub_self, sub_zero] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp [fourierSinRem]
  rw [show Real.pi / 2 - (Real.pi / 2 - x) = x by ring, Real.sin_pi_div_two_sub]
  congr 3
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show 2 * (k : ℝ) * (Real.pi / 2 - x) = (k : ℝ) * Real.pi - 2 * (k : ℝ) * x by ring,
    Real.cos_nat_mul_pi_sub]

/-! ### Zeta and Alternating Zeta Partial-Sum Limits -/

private lemma tendsto_sum_one_div_pow {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ n)
      atTop (𝓝 (riemannZeta (n : ℂ)).re) := by
  refine (Harmonic.hasSum_one_div_nat_add_one_pow hn).tendsto_sum_nat.congr fun N ↦ ?_
  rw [sum_Icc_one_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_add, Nat.cast_one]

private lemma tendsto_sum_neg_one_pow_div_pow {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) ^ n)
      atTop (𝓝 (-(1 - 1 / (2 : ℝ) ^ (n - 1)) * (riemannZeta (n : ℂ)).re)) := by
  let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) ^ n
  have hf_sum : Summable f :=
    Summable.of_norm_bounded (Harmonic.summable_one_div_nat_add_one_pow hn) fun k ↦ by
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ n := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hk_pos]
  have hfull : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) ^ n)
      atTop (𝓝 (∑' k : ℕ, f k)) :=
    hf_sum.hasSum.tendsto_sum_nat.congr fun N ↦ by
      rw [sum_Icc_one_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp [f]; rw [Nat.cast_add, Nat.cast_one]
  have heven_id : ∀ M : ℕ,
      ∑ k ∈ Finset.Icc 1 (2 * M), (-1 : ℝ) ^ k / (k : ℝ) ^ n =
        (1 / (2 : ℝ) ^ n) * (∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1) ^ n) -
          ∑ m ∈ Finset.range M, 1 / (2 * (m : ℝ) + 1) ^ n := fun M ↦ by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, Finset.sum_range_succ,
        show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_add, pow_mul]; norm_num,
        show (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; norm_num,
        show ((2 * m + 1 : ℕ) : ℝ) ^ n = (2 * (m : ℝ) + 1) ^ n by push_cast; rfl,
        show ((2 * m + 1 + 1 : ℕ) : ℝ) ^ n = (2 : ℝ) ^ n * ((m : ℝ) + 1) ^ n by
          rw [← mul_pow]; congr 1; push_cast; ring]
      ring
  have h2_atTop : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have heven_lim : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.Icc 1 (2 * M), (-1 : ℝ) ^ k / (k : ℝ) ^ n)
      atTop (𝓝 (-(1 - 1 / (2 : ℝ) ^ (n - 1)) * (riemannZeta (n : ℂ)).re)) := by
    simp_rw [heven_id]
    have hsub := (((Harmonic.hasSum_one_div_nat_add_one_pow hn).tendsto_sum_nat).const_mul
      (1 / (2 : ℝ) ^ n)).sub (Harmonic.hasSum_one_div_two_mul_add_one_pow hn).tendsto_sum_nat
    have hlim_eq : 1 / (2 : ℝ) ^ n * (riemannZeta (n : ℂ)).re -
        (1 - 1 / (2 : ℝ) ^ n) * (riemannZeta (n : ℂ)).re =
        -(1 - 1 / (2 : ℝ) ^ (n - 1)) * (riemannZeta (n : ℂ)).re := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      rw [Nat.add_sub_cancel, pow_succ]; ring
    rwa [hlim_eq] at hsub
  rwa [tendsto_nhds_unique (hfull.comp h2_atTop) heven_lim] at hfull

private lemma tendsto_sum_one_div_cube :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 3) atTop (𝓝 (riemannZeta 3).re) := by
  simpa [Nat.cast_ofNat] using tendsto_sum_one_div_pow (n := 3) (by omega)

private lemma tendsto_sum_neg_one_pow_div_cube :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) ^ 3)
      atTop (𝓝 (-3 / 4 * (riemannZeta 3).re)) := by
  have h := tendsto_sum_neg_one_pow_div_pow (n := 3) (by omega)
  rwa [show -(1 - 1 / (2 : ℝ) ^ (3 - 1)) * (riemannZeta ((3 : ℕ) : ℂ)).re =
      -3 / 4 * (riemannZeta 3).re by push_cast; norm_num] at h

private lemma tendsto_sum_one_div_pow_five :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℝ) ^ 5) atTop (𝓝 (riemannZeta 5).re) := by
  simpa [Nat.cast_ofNat] using tendsto_sum_one_div_pow (n := 5) (by omega)

private lemma tendsto_sum_neg_one_pow_div_pow_five :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / (k : ℝ) ^ 5)
      atTop (𝓝 (-15 / 16 * (riemannZeta 5).re)) := by
  have h := tendsto_sum_neg_one_pow_div_pow (n := 5) (by omega)
  rwa [show -(1 - 1 / (2 : ℝ) ^ (5 - 1)) * (riemannZeta ((5 : ℕ) : ℂ)).re =
      -15 / 16 * (riemannZeta 5).re by push_cast; norm_num] at h

private lemma integral_pow_mul_neg_log_two_sub {g : ℝ → ℝ} (r : ℕ)
    (hg : IntervalIntegrable (fun x : ℝ ↦ x ^ r * g x) volume 0 (Real.pi / 2)) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * (-Real.log 2 - g x) =
      -(Real.pi / 2) ^ (r + 1) / ((r : ℝ) + 1) * Real.log 2 -
        ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * g x := by
  have h1 := cont_int (f := fun x : ℝ ↦ x ^ r * (-Real.log 2)) (by fun_prop) 0 (Real.pi / 2)
  rw [show ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * (-Real.log 2 - g x) =
      (∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * (-Real.log 2)) -
        ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * g x from by
    rw [← intervalIntegral.integral_sub h1 hg]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring,
    intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero r), sub_zero]
  ring

private lemma integral_pow_mul_neg_log_two_sub_log_sin (r : ℕ) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * (-Real.log 2 - Real.log (Real.sin x)) =
      -(Real.pi / 2) ^ (r + 1) / ((r : ℝ) + 1) * Real.log 2 -
        ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * Real.log (Real.sin x) :=
  integral_pow_mul_neg_log_two_sub r (intervalIntegrable_pow_mul_log_sin r)

private lemma integral_pow_mul_neg_log_two_sub_log_cos (r : ℕ) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * (-Real.log 2 - Real.log (Real.cos x)) =
      -(Real.pi / 2) ^ (r + 1) / ((r : ℝ) + 1) * Real.log 2 -
        ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ r * Real.log (Real.cos x) :=
  integral_pow_mul_neg_log_two_sub r (intervalIntegrable_pow_mul_log_cos r)

/-! ### Closed-Form Evaluations `(iii)`–`(viii)` -/

/-- Evaluation of the first logarithmic sine moment:
$\int_0^{\pi/2} x \ln(\sin x)\,dx = \frac{7}{16}\zeta(3) - \frac{3}{4}\ln(2)\zeta(2)$. -/
theorem lemma3_iii :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x * Real.log (Real.sin x) =
      7 / 16 * (riemannZeta 3).re - 3 / 4 * Real.log 2 * (riemannZeta 2).re := by
  have h1 := (tendsto_sum_neg_one_pow_div_cube.const_mul (1 / 4 : ℝ)).sub
    (tendsto_sum_one_div_cube.const_mul (1 / 4 : ℝ))
  rw [show (1 / 4 : ℝ) * (-3 / 4 * (riemannZeta 3).re) - (1 / 4 : ℝ) * (riemannZeta 3).re =
      -7 / 16 * (riemannZeta 3).re by ring] at h1
  have heq := tendsto_nhds_unique (tendsto_integral_pow_mul_fourier_sin 1) <| h1.congr fun N ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [pow_one, integral_mul_cos_two_mul (Finset.mem_Icc.mp hk).1]; ring
  rw [integral_pow_mul_neg_log_two_sub_log_sin 1] at heq
  simp only [pow_one, Nat.cast_one] at heq
  have hpi2 : Real.pi ^ 2 = 6 * (riemannZeta 2).re := by linarith [Harmonic.riemannZeta_two_re]
  rw [show -(Real.pi / 2) ^ (1 + 1) / (1 + 1) * Real.log 2 =
      -(1 / 8 : ℝ) * Real.pi ^ 2 * Real.log 2 by ring, hpi2] at heq
  linarith

/-- Evaluation of the first logarithmic cosine moment:
$\int_0^{\pi/2} x \ln(\cos x)\,dx = -\frac{7}{16}\zeta(3) - \frac{3}{4}\ln(2)\zeta(2)$. -/
theorem lemma3_iv :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x * Real.log (Real.cos x) =
      -7 / 16 * (riemannZeta 3).re - 3 / 4 * Real.log 2 * (riemannZeta 2).re := by
  have h1 := (tendsto_sum_one_div_cube.const_mul (1 / 4 : ℝ)).sub
    (tendsto_sum_neg_one_pow_div_cube.const_mul (1 / 4 : ℝ))
  rw [show (1 / 4 : ℝ) * (riemannZeta 3).re - (1 / 4 : ℝ) * (-3 / 4 * (riemannZeta 3).re) =
      7 / 16 * (riemannZeta 3).re by ring] at h1
  have heq := tendsto_nhds_unique (tendsto_integral_pow_mul_fourier_cos 1) <| h1.congr fun N ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [pow_one, integral_mul_cos_two_mul (Finset.mem_Icc.mp hk).1]
    have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination (1 / (4 * (k : ℝ) ^ 3)) * hsq.symm
  rw [integral_pow_mul_neg_log_two_sub_log_cos 1] at heq
  simp only [pow_one, Nat.cast_one] at heq
  have hpi2 : Real.pi ^ 2 = 6 * (riemannZeta 2).re := by linarith [Harmonic.riemannZeta_two_re]
  rw [show -(Real.pi / 2) ^ (1 + 1) / (1 + 1) * Real.log 2 =
      -(1 / 8 : ℝ) * Real.pi ^ 2 * Real.log 2 by ring, hpi2] at heq
  linarith

/-- Evaluation of the second logarithmic sine moment:
$\int_0^{\pi/2} x^2 \ln(\sin x)\,dx = \frac{3\pi}{16}\zeta(3) - \frac{\pi^3}{24}\ln(2)$. -/
theorem lemma3_v :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 2 * Real.log (Real.sin x) =
      3 * Real.pi / 16 * (riemannZeta 3).re - Real.pi ^ 3 / 24 * Real.log 2 := by
  have h1 := tendsto_sum_neg_one_pow_div_cube.const_mul (Real.pi / 4)
  rw [show (Real.pi / 4) * (-3 / 4 * (riemannZeta 3).re) =
      -3 * Real.pi / 16 * (riemannZeta 3).re by ring] at h1
  have heq := tendsto_nhds_unique (tendsto_integral_pow_mul_fourier_sin 2) <| h1.congr fun N ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_sq_mul_cos_two_mul (Finset.mem_Icc.mp hk).1]; ring
  rw [integral_pow_mul_neg_log_two_sub_log_sin 2] at heq; push_cast at heq; linarith

/-- Evaluation of the second logarithmic cosine moment:
$\int_0^{\pi/2} x^2 \ln(\cos x)\,dx = -\frac{\pi}{4}\zeta(3) - \frac{\pi^3}{24}\ln(2)$. -/
theorem lemma3_vi :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 2 * Real.log (Real.cos x) =
      -Real.pi / 4 * (riemannZeta 3).re - Real.pi ^ 3 / 24 * Real.log 2 := by
  have heq := tendsto_nhds_unique (tendsto_integral_pow_mul_fourier_cos 2) <|
    (tendsto_sum_one_div_cube.const_mul (Real.pi / 4)).congr fun N ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [integral_sq_mul_cos_two_mul (Finset.mem_Icc.mp hk).1]
      have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      linear_combination (Real.pi / (4 * (k : ℝ) ^ 3)) * hsq.symm
  rw [integral_pow_mul_neg_log_two_sub_log_cos 2] at heq; push_cast at heq; linarith

/-- Evaluation of the third logarithmic sine moment:
$\int_0^{\pi/2} x^3 \ln(\sin x)\,dx =
  -\frac{93}{128}\zeta(5) + \frac{27}{32}\zeta(2)\zeta(3) - \frac{45}{32}\ln(2)\zeta(4)$. -/
theorem lemma3_vii :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 3 * Real.log (Real.sin x) =
      -93 / 128 * (riemannZeta 5).re + 27 / 32 * (riemannZeta 2).re * (riemannZeta 3).re -
        45 / 32 * Real.log 2 * (riemannZeta 4).re := by
  have h1 := (tendsto_sum_neg_one_pow_div_cube.const_mul (3 * Real.pi ^ 2 / 16)).sub
    ((tendsto_sum_neg_one_pow_div_pow_five.const_mul (3 / 8 : ℝ)).sub
      (tendsto_sum_one_div_pow_five.const_mul (3 / 8 : ℝ)))
  rw [show (3 * Real.pi ^ 2 / 16) * (-3 / 4 * (riemannZeta 3).re) -
      ((3 / 8 : ℝ) * (-15 / 16 * (riemannZeta 5).re) - (3 / 8 : ℝ) * (riemannZeta 5).re) =
      93 / 128 * (riemannZeta 5).re - 9 / 64 * Real.pi ^ 2 * (riemannZeta 3).re by ring] at h1
  have heq := tendsto_nhds_unique (tendsto_integral_pow_mul_fourier_sin 3) <| h1.congr fun N ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_cube_mul_cos_two_mul (Finset.mem_Icc.mp hk).1]; ring
  rw [integral_pow_mul_neg_log_two_sub_log_sin 3] at heq; push_cast at heq
  have hpi2 : Real.pi ^ 2 = 6 * (riemannZeta 2).re := by linarith [Harmonic.riemannZeta_two_re]
  have hpi4 : Real.pi ^ 4 = 90 * (riemannZeta 4).re := by linarith [Harmonic.riemannZeta_four_re]
  rw [show -(Real.pi / 2) ^ (3 + 1) / (3 + 1) * Real.log 2 =
      -(1 / 64 : ℝ) * Real.pi ^ 4 * Real.log 2 by ring, hpi2, hpi4] at heq
  linarith

/-- Evaluation of the third logarithmic cosine moment:
$\int_0^{\pi/2} x^3 \ln(\cos x)\,dx =
  \frac{93}{128}\zeta(5) - \frac{9}{8}\zeta(2)\zeta(3) - \frac{45}{32}\ln(2)\zeta(4)$. -/
theorem lemma3_viii :
    ∫ x in (0 : ℝ)..(Real.pi / 2), x ^ 3 * Real.log (Real.cos x) =
      93 / 128 * (riemannZeta 5).re - 9 / 8 * (riemannZeta 2).re * (riemannZeta 3).re -
        45 / 32 * Real.log 2 * (riemannZeta 4).re := by
  have h1 := (tendsto_sum_one_div_cube.const_mul (3 * Real.pi ^ 2 / 16)).sub
    ((tendsto_sum_one_div_pow_five.const_mul (3 / 8 : ℝ)).sub
      (tendsto_sum_neg_one_pow_div_pow_five.const_mul (3 / 8 : ℝ)))
  rw [show (3 * Real.pi ^ 2 / 16) * (riemannZeta 3).re -
      ((3 / 8 : ℝ) * (riemannZeta 5).re - (3 / 8 : ℝ) * (-15 / 16 * (riemannZeta 5).re)) =
      -93 / 128 * (riemannZeta 5).re + 3 / 16 * Real.pi ^ 2 * (riemannZeta 3).re by ring] at h1
  have heq := tendsto_nhds_unique (tendsto_integral_pow_mul_fourier_cos 3) <| h1.congr fun N ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_cube_mul_cos_two_mul (Finset.mem_Icc.mp hk).1]
    have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination
      (3 * Real.pi ^ 2 / (16 * (k : ℝ) ^ 3) - 3 / (8 * (k : ℝ) ^ 5)) * hsq.symm
  rw [integral_pow_mul_neg_log_two_sub_log_cos 3] at heq; push_cast at heq
  have hpi2 : Real.pi ^ 2 = 6 * (riemannZeta 2).re := by linarith [Harmonic.riemannZeta_two_re]
  have hpi4 : Real.pi ^ 4 = 90 * (riemannZeta 4).re := by linarith [Harmonic.riemannZeta_four_re]
  rw [show -(Real.pi / 2) ^ (3 + 1) / (3 + 1) * Real.log 2 =
      -(1 / 64 : ℝ) * Real.pi ^ 4 * Real.log 2 by ring, hpi2, hpi4] at heq
  linarith

end Papers.arxiv_2510_15008
