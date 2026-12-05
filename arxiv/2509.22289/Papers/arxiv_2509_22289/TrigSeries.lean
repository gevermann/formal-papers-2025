module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Nagai, "Beyond the Euler--Mascheroni
   Constant: A Family of Functionals", arXiv:2509.22289 (v1), https://arxiv.org/abs/2509.22289.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.SpecialFunctions.TangentSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Trigonometric Power Series, Beta Integrals, and Harmonic Logarithmic Integrals

This module establishes the analytical prerequisites used in `arXiv:2509.22289v1`:

1. Euler's Maclaurin expansion for $-\log(\sin(\pi x)/(\pi x))$ on $(0, 1)$ in terms of even
   Riemann zeta values $\zeta(2m)$, and the resulting expansion of $\log(2\sin(\pi x))$.
2. Termwise differentiation on $(0, 1)$ yielding the even-zeta and Bernoulli number expansions of
   $\pi \cot(\pi x) - 1/x$ and $1 - \pi x \cot(\pi x)$, together with the Bernoulli--zeta identity
   from Section 3 of `arXiv:2509.22289v1`.
3. The Euler Beta polynomial integral $\int_0^1 (1 - u)^{n-1} u^m\,du = (n-1)! m! / (m+n)!$ and
   the harmonic logarithmic integral $n \int_0^1 (1 - u)^{n-1} \log u\,du = -H_n$ for $n \ge 1$.

## Main declarations

* `Papers.arxiv_2509_22289.hasSum_zeta_div_mul_pow_log_sin`: Maclaurin series of
  $-\log(\sin(\pi x)/(\pi x))$ on $(0, 1)$.
* `Papers.arxiv_2509_22289.hasSum_log_two_mul_sin`: series expansion of
  $\log(2\sin(\pi x)) - \log(2\pi x)$ on $(0, 1)$.
* `Papers.arxiv_2509_22289.riemannZeta_two_mul_eq_bernoulli`: Bernoulli--zeta identity
  $\mathrm{Re}\,\zeta(2m) = (-1)^{m+1} (2\pi)^{2m} B_{2m} / (2(2m)!)$.
* `Papers.arxiv_2509_22289.hasSum_bernoulli_cot`, `hasSum_one_sub_pi_mul_cot`: cotangent
  expansions from Section 3 and Proposition 2.3 of `arXiv:2509.22289v1`.
* `Papers.arxiv_2509_22289.integral_one_sub_pow_mul_pow`: Beta polynomial integral
  $\int_0^1 (1 - u)^{n-1} u^m\,du = (n-1)! m! / (m+n)!$.
* `Papers.arxiv_2509_22289.intervalIntegrable_one_sub_pow_mul_log`,
  `Papers.arxiv_2509_22289.integral_one_sub_pow_mul_log`: integrability and exact harmonic
  evaluation $n \int_0^1 (1 - u)^{n-1} \log u\,du = -H_n$.

## Source correspondence

* `backup00_beyond_gamma_v1.0.tex` (`arXiv:2509.22289v1`):
  - Section 2 (Beta and harmonic integrals underlying Propositions 2.1, 2.3, 2.4):
    `integral_one_sub_pow_mul_pow`, `intervalIntegrable_one_sub_pow_mul_log`,
    `integral_one_sub_pow_mul_log`.
  - Section 3 (cotangent expansion and Bernoulli--zeta relation):
    `riemannZeta_two_mul_eq_bernoulli`, `hasSum_bernoulli_cot`, `hasSum_one_sub_pi_mul_cot`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Nat Topology

namespace Papers.arxiv_2509_22289

/-! ### Euler's $\log(\sin(\pi x)/(\pi x))$ series on $(0, 1)$ -/

private lemma hasSum_riemannZeta_two_mul_add_one (m : ℕ) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (2 * (m + 1)))⁻¹)
      (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re := by
  have hs : (1 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 < 2 * (m + 1))
  have hsC : 1 < (((2 * (m + 1) : ℕ) : ℝ) : ℂ).re := by simpa using hs
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow hsC
  have hsum : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (2 * (m + 1)))⁻¹) := by
    have h := (summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow (p := 2 * (m + 1))).mpr (by omega))
    exact h.congr fun k ↦ by push_cast; rw [one_div]
  have hcast : ∑' k : ℕ, (1 : ℂ) / ((k : ℂ) + 1) ^ (((2 * (m + 1) : ℕ) : ℝ) : ℂ) =
      ((∑' k : ℕ, ((k + 1 : ℝ) ^ (2 * (m + 1)))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    have hnat : (((2 * (m + 1) : ℕ) : ℝ) : ℂ) = ((2 * (m + 1) : ℕ) : ℂ) := by norm_cast
    rw [hnat, Complex.cpow_natCast]
    push_cast
    rw [one_div]
  rw [hz, hcast, Complex.ofReal_re]
  exact hsum.hasSum

/-- Euler's Maclaurin expansion for $-\log(\sin(\pi x)/(\pi x))$ on $(0, 1)$:
$$\sum_{m=0}^{\infty} \frac{\mathrm{Re}\,\zeta(2m+2)}{m+1} x^{2m+2}
  = -\log\frac{\sin(\pi x)}{\pi x}.$$ -/
theorem hasSum_zeta_div_mul_pow_log_sin {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum
      (fun m : ℕ ↦ (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) * x ^ (2 * (m + 1)))
      (-Real.log (Real.sin (Real.pi * x) / (Real.pi * x))) := by
  have hpix_pos : 0 < Real.pi * x := mul_pos Real.pi_pos hx0
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi hpix_pos (mul_lt_of_lt_one_right Real.pi_pos hx1)
  have hratio_pos : 0 < Real.sin (Real.pi * x) / (Real.pi * x) := div_pos hsin_pos hpix_pos
  have hratio_le : Real.sin (Real.pi * x) / (Real.pi * x) ≤ 1 := by
    rw [div_le_one hpix_pos]
    exact Real.sin_le hpix_pos.le
  have hprod : Tendsto
      (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1 - x ^ 2 / ((k : ℝ) + 1) ^ 2))
      atTop (𝓝 (Real.sin (Real.pi * x) / (Real.pi * x))) := by
    refine ((Real.tendsto_euler_sin_prod x).div_const (Real.pi * x)).congr fun n ↦ ?_
    rw [mul_div_cancel_left₀ _ hpix_pos.ne']
  let t : ℕ → ℝ := fun k ↦ x ^ 2 / ((k : ℝ) + 1) ^ 2
  have ht_nonneg : ∀ k : ℕ, 0 ≤ t k := fun k ↦ by dsimp [t]; positivity
  have ht_lt_one : ∀ k : ℕ, t k < 1 := by
    intro k
    dsimp [t]
    have hden_pos : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
    rw [div_lt_one hden_pos]
    have hxsq : x ^ 2 < 1 := by nlinarith
    have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    linarith
  have hterm_pos : ∀ k : ℕ, 0 < 1 - t k := fun k ↦ sub_pos.mpr (ht_lt_one k)
  have hneg_log_nonneg : ∀ k : ℕ, 0 ≤ -Real.log (1 - t k) := fun k ↦
    neg_nonneg.mpr (Real.log_nonpos (hterm_pos k).le (sub_le_self 1 (ht_nonneg k)))
  have hlog_prod : HasSum (fun k : ℕ ↦ -Real.log (1 - t k))
      (-Real.log (Real.sin (Real.pi * x) / (Real.pi * x))) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hneg_log_nonneg]
    refine (((Real.continuousAt_log hratio_pos.ne').neg.tendsto).comp hprod).congr fun n ↦ ?_
    simp only [Function.comp_def, Pi.neg_apply, t]
    rw [Real.log_prod (fun k _ ↦ (hterm_pos k).ne'), ← Finset.sum_neg_distrib]
  have hinner : ∀ k : ℕ, HasSum (fun m : ℕ ↦ (t k) ^ (m + 1) / ((m : ℝ) + 1))
      (-Real.log (1 - t k)) := fun k ↦ by
    simpa using Real.hasSum_pow_div_log_of_abs_lt_one
      (by rw [abs_of_nonneg (ht_nonneg k)]; exact ht_lt_one k)
  have houter : ∀ m : ℕ, HasSum (fun k : ℕ ↦ (t k) ^ (m + 1) / ((m : ℝ) + 1))
      ((riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) * x ^ (2 * (m + 1))) := by
    intro m
    have hz := (hasSum_riemannZeta_two_mul_add_one m).mul_right
      (x ^ (2 * (m + 1)) / ((m : ℝ) + 1))
    convert hz using 1
    · ext k
      dsimp only [t]
      rw [div_pow, ← pow_mul ((k : ℝ) + 1) 2 (m + 1), div_div,
        mul_comm (((k : ℝ) + 1) ^ (2 * (m + 1))), ← div_div, div_eq_inv_mul]
      ring
    · ring
  have henn :
      ENNReal.ofReal (-Real.log (Real.sin (Real.pi * x) / (Real.pi * x))) =
        ∑' m : ℕ, ENNReal.ofReal
          ((riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) * x ^ (2 * (m + 1))) := by
    calc
      ENNReal.ofReal (-Real.log (Real.sin (Real.pi * x) / (Real.pi * x)))
          = ∑' k : ℕ, ENNReal.ofReal (-Real.log (1 - t k)) := by
            rw [← hlog_prod.tsum_eq,
              ENNReal.ofReal_tsum_of_nonneg hneg_log_nonneg hlog_prod.summable]
      _ = ∑' k : ℕ, ∑' m : ℕ, ENNReal.ofReal ((t k) ^ (m + 1) / ((m : ℝ) + 1)) :=
            tsum_congr fun k ↦ by
              rw [← (hinner k).tsum_eq,
                ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity [ht_nonneg k])
                  (hinner k).summable]
      _ = ∑' m : ℕ, ∑' k : ℕ, ENNReal.ofReal ((t k) ^ (m + 1) / ((m : ℝ) + 1)) := tsum_comm
      _ = ∑' m : ℕ, ENNReal.ofReal
            ((riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) * x ^ (2 * (m + 1))) :=
            tsum_congr fun m ↦ by
              rw [← (houter m).tsum_eq,
                ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity [ht_nonneg k])
                  (houter m).summable]
  have hterm_nonneg : ∀ m : ℕ,
      0 ≤ (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) * x ^ (2 * (m + 1)) := by
    intro m
    have hz_pos : 0 < (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re :=
      Real.riemannZeta_re_pos_of_one_lt (by exact_mod_cast (by omega : 1 < 2 * (m + 1)))
    rw [pow_mul]
    positivity
  have hsummable : Summable (fun m : ℕ ↦
      (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) * x ^ (2 * (m + 1))) := by
    have hnn : Summable (fun m : ℕ ↦
        ((riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) *
          x ^ (2 * (m + 1))).toNNReal) := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      simpa only [ENNReal.ofReal] using (henn ▸ ENNReal.ofReal_ne_top : _ ≠ ⊤)
    exact (NNReal.summable_coe.mpr hnn).congr fun m ↦ Real.coe_toNNReal _ (hterm_nonneg m)
  have htsum_eq :
      ∑' m : ℕ, (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) * x ^ (2 * (m + 1)) =
        -Real.log (Real.sin (Real.pi * x) / (Real.pi * x)) := by
    have h1 := ENNReal.ofReal_tsum_of_nonneg hterm_nonneg hsummable
    rw [← henn] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hterm_nonneg)
      (neg_nonneg.mpr (Real.log_nonpos hratio_pos.le hratio_le))).mp h1
  rw [← htsum_eq]
  exact hsummable.hasSum

/-- Logarithmic sine expansion on $(0, 1)$:
$$\log(2\sin(\pi x)) - \log(2\pi x)
  = -\sum_{m=0}^{\infty} \frac{\mathrm{Re}\,\zeta(2m+2)}{m+1} x^{2m+2}.$$ -/
theorem hasSum_log_two_mul_sin {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum
      (fun m : ℕ ↦ -((riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) * x ^ (2 * (m + 1))))
      (Real.log (2 * Real.sin (Real.pi * x)) - Real.log (2 * Real.pi * x)) := by
  have hpix_pos : 0 < Real.pi * x := mul_pos Real.pi_pos hx0
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi hpix_pos (mul_lt_of_lt_one_right Real.pi_pos hx1)
  have hlog_eq : Real.log (2 * Real.sin (Real.pi * x)) - Real.log (2 * Real.pi * x) =
      -(-Real.log (Real.sin (Real.pi * x) / (Real.pi * x))) := by
    rw [Real.log_div hsin_pos.ne' hpix_pos.ne',
      Real.log_mul two_ne_zero hsin_pos.ne',
      Real.log_mul (by positivity : (2 * Real.pi) ≠ 0) hx0.ne',
      Real.log_mul two_ne_zero Real.pi_ne_zero,
      Real.log_mul Real.pi_ne_zero hx0.ne']
    ring
  rw [hlog_eq]
  exact (hasSum_zeta_div_mul_pow_log_sin hx0 hx1).neg

/-! ### Bernoulli--zeta relation and cotangent expansion (Section 3) -/

/-- Bernoulli--zeta relation from Section 3 of `arXiv:2509.22289v1`: for every $m \ge 1$,
$$\mathrm{Re}\,\zeta(2m) = (-1)^{m+1} \frac{(2\pi)^{2m} B_{2m}}{2 (2m)!}.$$ -/
theorem riemannZeta_two_mul_eq_bernoulli {m : ℕ} (hm : 1 ≤ m) :
    (riemannZeta ((2 * m : ℕ) : ℝ)).re =
      (-1 : ℝ) ^ (m + 1) * (2 * Real.pi) ^ (2 * m) * (bernoulli (2 * m) : ℝ) /
        (2 * ((2 * m).factorial : ℝ)) := by
  have hz := riemannZeta_two_mul_nat (by omega : m ≠ 0)
  have harg : (((2 * m : ℕ) : ℝ) : ℂ) = 2 * (m : ℂ) := by push_cast; rfl
  have hcast : (-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ (2 * m - 1) * (Real.pi : ℂ) ^ (2 * m) *
      (bernoulli (2 * m) : ℂ) / ((2 * m).factorial : ℂ) =
      (((-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
        (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [harg, hz, hcast, Complex.ofReal_re]
  have hpow : (2 * Real.pi) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) := by
    rw [mul_pow, show (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]]
  have hfac : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
  rw [hpow]
  field_simp [hfac]

private lemma hasDerivAt_log_sin_sub_log_pi_mul {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ ↦ -Real.log (Real.sin (Real.pi * t) / (Real.pi * t)))
      (1 / x - Real.pi * Real.cot (Real.pi * x)) x := by
  have hpix_pos : 0 < Real.pi * x := mul_pos Real.pi_pos hx0
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi hpix_pos (mul_lt_of_lt_one_right Real.pi_pos hx1)
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hsin_d : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
      (Real.cos (Real.pi * x) * Real.pi) x :=
    (Real.hasDerivAt_sin (Real.pi * x)).comp x hlin
  have hdiv_d : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t) / (Real.pi * t))
      ((Real.cos (Real.pi * x) * Real.pi * (Real.pi * x) - Real.sin (Real.pi * x) * Real.pi) /
        (Real.pi * x) ^ 2) x :=
    hsin_d.div hlin hpix_pos.ne'
  have hlog_d := (hdiv_d.log (div_pos hsin_pos hpix_pos).ne').neg
  refine hlog_d.congr_deriv ?_
  rw [Real.cot_eq_cos_div_sin]
  field_simp [Real.pi_ne_zero, hx0.ne', hsin_pos.ne']
  ring

private lemma hasDerivAt_tsum_zeta_div_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasDerivAt
      (fun t : ℝ ↦
        ∑' m : ℕ, (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) * t ^ (2 * (m + 1)))
      (∑' m : ℕ, 2 * (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re * x ^ (2 * m + 1)) x := by
  obtain ⟨r, hxr, hr1⟩ := exists_between hx
  have hr_pos : 0 < r := (abs_nonneg x).trans_lt hxr
  have hmajor : Summable fun m : ℕ ↦ 2 * (Real.pi ^ 2 / 6) * r ^ (2 * m + 1) := by
    have hg : Summable fun m : ℕ ↦ (r ^ 2) ^ m :=
      summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)
    refine (hg.mul_left (2 * (Real.pi ^ 2 / 6) * r)).congr fun m ↦ ?_
    rw [pow_succ r (2 * m), pow_mul r 2 m]; ring
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun m (t : ℝ) ↦
      (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) * t ^ (2 * (m + 1)))
    (g' := fun m (t : ℝ) ↦ 2 * (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re * t ^ (2 * m + 1))
    (u := fun m : ℕ ↦ 2 * (Real.pi ^ 2 / 6) * r ^ (2 * m + 1))
    hmajor (isOpen_Ioo (a := -r) (b := r)) (convex_Ioo (-r) r).isPreconnected
    (fun m t _ ↦ ?_) (fun m t ht ↦ ?_) (Set.mem_Ioo.mpr ⟨by linarith, hr_pos⟩)
    (by simp) (abs_lt.mp hxr)
  · have hp : HasDerivAt (fun t : ℝ ↦ t ^ (2 * (m + 1)))
        (((2 * (m + 1) : ℕ) : ℝ) * t ^ (2 * m + 1)) t := by
      simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using hasDerivAt_pow (2 * (m + 1)) t
    refine (hp.const_mul _).congr_deriv ?_
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hm1]
  · have hz_nn : 0 ≤ (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re :=
      (Real.riemannZeta_re_pos_of_one_lt
        (by exact_mod_cast (by omega : 1 < 2 * (m + 1)) :
          (1 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ))).le
    have hz_le : (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re ≤ Real.pi ^ 2 / 6 :=
      Real.riemannZeta_two_mul_nat_le_two (by omega)
    have ht_abs : |t| ≤ r := (abs_lt.mpr ht).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hz_nn, abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hz_le zero_le_two)
      (pow_le_pow_left₀ (abs_nonneg t) ht_abs _) (pow_nonneg (abs_nonneg t) _)
      (by positivity)

/-- Even-zeta series for $1/x - \pi\cot(\pi x)$ on $(0, 1)$:
$$\sum_{m=0}^{\infty} 2\,\mathrm{Re}\,\zeta(2m+2)\,x^{2m+1}
  = \frac{1}{x} - \pi \cot(\pi x).$$ -/
theorem hasSum_zeta_mul_pow_cot {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum
      (fun m : ℕ ↦ 2 * (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re * x ^ (2 * m + 1))
      (1 / x - Real.pi * Real.cot (Real.pi * x)) := by
  have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  have hsumm : Summable fun m : ℕ ↦
      2 * (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re * x ^ (2 * m + 1) := by
    have hgeom : Summable fun m : ℕ ↦ 2 * (Real.pi ^ 2 / 6) * x ^ (2 * m + 1) := by
      have hg : Summable fun m : ℕ ↦ (x ^ 2) ^ m :=
        summable_geometric_of_lt_one (sq_nonneg x) (by nlinarith)
      refine (hg.mul_left (2 * (Real.pi ^ 2 / 6) * x)).congr fun m ↦ ?_
      rw [pow_succ x (2 * m), pow_mul x 2 m]; ring
    refine hgeom.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    · have hz := Real.riemannZeta_re_pos_of_one_lt
        (by exact_mod_cast (by omega : 1 < 2 * (m + 1)) :
          (1 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ))
      positivity
    · have hz := Real.riemannZeta_two_mul_nat_le_two (by omega : 1 ≤ m + 1)
      gcongr
  have heq_on : Set.EqOn
      (fun t : ℝ ↦
        ∑' m : ℕ, (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re / ((m : ℝ) + 1) * t ^ (2 * (m + 1)))
      (fun t : ℝ ↦ -Real.log (Real.sin (Real.pi * t) / (Real.pi * t)))
      (Set.Ioo 0 1) := fun t ht ↦
    (hasSum_zeta_div_mul_pow_log_sin ht.1 ht.2).tsum_eq
  have hd1 := (hasDerivAt_tsum_zeta_div_mul_pow hx_abs).congr_of_eventuallyEq
    (heq_on.eventuallyEq_of_mem (Ioo_mem_nhds hx0 hx1)).symm
  have hval := hd1.unique (hasDerivAt_log_sin_sub_log_pi_mul hx0 hx1)
  rw [← hval]
  exact hsumm.hasSum

/-- Cotangent Bernoulli expansion from Section 3 of `arXiv:2509.22289v1` on $(0, 1)$:
$$\pi \cot(\pi x) - \frac{1}{x}
  = \sum_{m=1}^{\infty} (-1)^m \frac{2^{2m} B_{2m}}{(2m)!} \pi^{2m} x^{2m-1}.$$ -/
theorem hasSum_bernoulli_cot {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum
      (fun k : ℕ ↦
        (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * (k + 1)) * (bernoulli (2 * (k + 1)) : ℝ) /
          ((2 * (k + 1)).factorial : ℝ) * Real.pi ^ (2 * (k + 1)) * x ^ (2 * k + 1))
      (Real.pi * Real.cot (Real.pi * x) - 1 / x) := by
  have h := (hasSum_zeta_mul_pow_cot hx0 hx1).neg
  convert h using 1
  · ext k
    rw [riemannZeta_two_mul_eq_bernoulli (Nat.succ_pos k)]
    have hsign : -((-1 : ℝ) ^ (k + 1 + 1)) = (-1 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    have hpow : (2 * Real.pi) ^ (2 * (k + 1)) =
        (2 : ℝ) ^ (2 * (k + 1)) * Real.pi ^ (2 * (k + 1)) := mul_pow 2 Real.pi _
    have halg : -(2 * ((-1 : ℝ) ^ (k + 1 + 1) * (2 * Real.pi) ^ (2 * (k + 1)) *
          (bernoulli (2 * (k + 1)) : ℝ) / (2 * ((2 * (k + 1)).factorial : ℝ))) *
          x ^ (2 * k + 1)) =
        (-((-1 : ℝ) ^ (k + 1 + 1))) * (2 * Real.pi) ^ (2 * (k + 1)) *
          (bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) *
          x ^ (2 * k + 1) := by
      ring
    rw [halg, hsign, hpow]
    ring
  · ring

/-- Series expansion for $1 - \pi x \cot(\pi x)$ on $(0, 1)$:
$$\sum_{m=0}^{\infty} 2\,\mathrm{Re}\,\zeta(2m+2)\,x^{2m+2}
  = 1 - \pi x \cot(\pi x).$$ -/
theorem hasSum_one_sub_pi_mul_cot {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasSum
      (fun m : ℕ ↦ 2 * (riemannZeta ((2 * (m + 1) : ℕ) : ℝ)).re * x ^ (2 * (m + 1)))
      (1 - Real.pi * x * Real.cot (Real.pi * x)) := by
  have h := (hasSum_zeta_mul_pow_cot hx0 hx1).mul_right x
  convert h using 1
  · ext m; rw [pow_succ]; ring
  · field_simp [hx0.ne']

/-! ### Euler Beta polynomial integral and harmonic logarithmic integral -/

/-- Euler Beta polynomial integral for $n \ge 1$ and $m \in \mathbb{N}$:
$$\int_0^1 (1 - u)^{n-1} u^m\,du = \frac{(n-1)!\,m!}{(m + n)!}.$$ -/
theorem integral_one_sub_pow_mul_pow {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1) * u ^ m =
      (((n - 1).factorial * m.factorial : ℕ) : ℝ) / ((m + n).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.zero_add]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ((1 - u) ^ k) u := by
      intro u _
      have h2 := ((hasDerivAt_id u).const_sub (1 : ℝ)).pow (k + 1) |>.neg.div_const
        ((k + 1 : ℕ) : ℝ)
      refine h2.congr_deriv ?_
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [id_eq, Nat.add_sub_cancel]
      field_simp [hk_ne]
    have hint : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ k) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ k).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [sub_self, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hk_ne]
    simp
  | succ m ih =>
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) * t ^ m) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) * t ^ m).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ k) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ k).intervalIntegrable 0 1
    have h_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ ↦ t ^ (m + 1))
      (u' := fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) * t ^ m)
      (v := fun t : ℝ ↦ -(1 - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
      (v' := fun t : ℝ ↦ (1 - t) ^ k)
      (a := 0) (b := 1)
      (fun u _ ↦ hasDerivAt_pow (m + 1) u)
      (fun u _ ↦ by
        have h2 := ((hasDerivAt_id u).const_sub (1 : ℝ)).pow (k + 1) |>.neg.div_const
          ((k + 1 : ℕ) : ℝ)
        refine h2.congr_deriv ?_
        have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [id_eq, Nat.add_sub_cancel]
        field_simp [hk_ne])
      hint1 hint2
    have hcomm : (∫ u in (0 : ℝ)..1, (1 - u) ^ k * u ^ (m + 1)) =
        ∫ u in (0 : ℝ)..1, u ^ (m + 1) * (1 - u) ^ k :=
      intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
    have hsimp : (∫ u in (0 : ℝ)..1,
        ((m + 1 : ℕ) : ℝ) * u ^ m * (-(1 - u) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) =
        -(((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
          ∫ u in (0 : ℝ)..1, (1 - u) ^ k * u ^ m * (1 - u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [pow_succ (1 - u) k]
      field_simp [hk_ne]
    have hint_a : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ k * u ^ m) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ k * u ^ m).intervalIntegrable 0 1
    have hint_b : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ k * u ^ (m + 1)) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ k * u ^ (m + 1)).intervalIntegrable 0 1
    have hsplit : (∫ u in (0 : ℝ)..1, (1 - u) ^ k * u ^ m * (1 - u)) =
        (∫ u in (0 : ℝ)..1, (1 - u) ^ k * u ^ m) -
          (∫ u in (0 : ℝ)..1, (1 - u) ^ k * u ^ (m + 1)) := by
      rw [← intervalIntegral.integral_sub hint_a hint_b]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [pow_succ]; ring
    have heq0 : (∫ u in (0 : ℝ)..1, (1 - u) ^ k * u ^ (m + 1)) =
        (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
          (((k.factorial * m.factorial : ℕ) : ℝ) / ((m + (k + 1)).factorial : ℝ) -
            ∫ u in (0 : ℝ)..1, (1 - u) ^ k * u ^ (m + 1)) := by
      conv_lhs => rw [hcomm, h_ibp]
      simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero k), zero_div, neg_zero, mul_zero,
        zero_pow (Nat.succ_ne_zero m), zero_mul, sub_self, zero_sub]
      rw [hsimp, neg_mul, neg_neg, hsplit, ih]
    generalize hI : (∫ u in (0 : ℝ)..1, (1 - u) ^ k * u ^ (m + 1)) = I at heq0 ⊢
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmk_ne : ((m + (k + 1)).factorial : ℝ) ≠ 0 := by positivity
    have hmk1_ne : ((m + 1 + (k + 1)).factorial : ℝ) ≠ 0 := by positivity
    have hfac_step :
        ((m + 1 + (k + 1)).factorial : ℝ) =
          ((m + 1 + (k + 1) : ℕ) : ℝ) * ((m + (k + 1)).factorial : ℝ) := by
      rw [show m + 1 + (k + 1) = (m + (k + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    have hm_fac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hlin : (1 + ((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * I =
        (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
          (((k.factorial * m.factorial : ℕ) : ℝ) / ((m + (k + 1)).factorial : ℝ)) := by
      linarith
    have hlin2 : ((m + 1 + (k + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) * I =
        (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
          (((k.factorial * m.factorial : ℕ) : ℝ) / ((m + (k + 1)).factorial : ℝ)) := by
      convert hlin using 2
      push_cast; field_simp [hk_ne]; ring
    have hlin3 : ((m + 1 + (k + 1) : ℕ) : ℝ) * I * ((m + (k + 1)).factorial : ℝ) =
        ((m + 1 : ℕ) : ℝ) * ((k.factorial * m.factorial : ℕ) : ℝ) := by
      have := congrArg (((k + 1 : ℕ) : ℝ) * ·) hlin2
      field_simp [hk_ne, hmk_ne] at this
      exact this
    rw [eq_div_iff hmk1_ne, hfac_step, ← mul_assoc, mul_comm I, hlin3,
      Nat.cast_mul k.factorial (m + 1).factorial, hm_fac]
    push_cast
    ring

/-- The function $u \mapsto (1 - u)^{n-1} \log u$ is interval-integrable on $[0, 1]$. -/
theorem intervalIntegrable_one_sub_pow_mul_log (n : ℕ) :
    IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (n - 1) * Real.log u) volume 0 1 := by
  have hmul : (fun u : ℝ ↦ (1 - u) ^ (n - 1) * Real.log u) =
      fun u : ℝ ↦ Real.log u * (1 - u) ^ (n - 1) := by
    ext u; ring
  rw [hmul]
  exact IntervalIntegrable.mul_continuousOn intervalIntegral.intervalIntegrable_log'
    (by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ (n - 1)).continuousOn

/-- Harmonic logarithmic Beta integral: for every $n \ge 1$,
$$n \int_0^1 (1 - u)^{n-1} \log u\,du = -H_n.$$ -/
theorem integral_one_sub_pow_mul_log {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ∫ u in (0 : ℝ)..1, (1 - u) ^ (n - 1) * Real.log u = -(harmonic n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero =>
    simp [harmonic_succ, harmonic_zero]
  | succ k ih =>
    have hih := ih (by omega)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hih
    let F : ℝ → ℝ := fun u ↦ u * (1 - u) ^ (k + 1) * Real.log u
    let F' : ℝ → ℝ := fun u ↦
      (((k + 2 : ℕ) : ℝ) * (1 - u) ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * (1 - u) ^ k) * Real.log u +
        (1 - u) ^ (k + 1)
    have hcont : ContinuousOn F (Set.Icc 0 1) := by
      have hrew : F = fun u : ℝ ↦ (u * Real.log u) * (1 - u) ^ (k + 1) := by
        ext u; dsimp [F]; ring
      rw [hrew]
      exact (Continuous.mul Real.continuous_mul_log
        (by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ (k + 1))).continuousOn
    have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' u) u := by
      intro u hu
      have hu_ne : u ≠ 0 := hu.1.ne'
      have hpow := ((hasDerivAt_id u).const_sub (1 : ℝ)).pow (k + 1)
      have hprod := (hasDerivAt_id u).mul hpow
      have hfull := hprod.mul (Real.hasDerivAt_log hu_ne)
      refine hfull.congr_deriv ?_
      dsimp [F']
      have hpow_split : (1 - u) ^ (k + 1) = (1 - u) ^ k * (1 - u) := pow_succ (1 - u) k
      rw [hpow_split]
      push_cast
      field_simp [hu_ne]
      ring
    have h1 : IntervalIntegrable
        (fun u : ℝ ↦ ((k + 2 : ℕ) : ℝ) * ((1 - u) ^ (k + 1) * Real.log u)) volume 0 1 :=
      (intervalIntegrable_one_sub_pow_mul_log (k + 2)).const_mul _
    have h2 : IntervalIntegrable
        (fun u : ℝ ↦ ((k + 1 : ℕ) : ℝ) * ((1 - u) ^ k * Real.log u)) volume 0 1 :=
      (intervalIntegrable_one_sub_pow_mul_log (k + 1)).const_mul _
    have h3 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (k + 1)) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ (k + 1)).intervalIntegrable 0 1
    have hint_F' : IntervalIntegrable F' volume 0 1 :=
      ((h1.sub h2).add h3).congr fun u _ ↦ by dsimp [F']; ring
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint_F'
    have hF0 : F 0 = 0 := by simp [F]
    have hF1 : F 1 = 0 := by simp [F]
    rw [hF1, hF0, sub_zero] at hftc
    have hsplit : (∫ u in (0 : ℝ)..1, F' u) =
        ((k + 2 : ℕ) : ℝ) * (∫ u in (0 : ℝ)..1, (1 - u) ^ (k + 1) * Real.log u) -
          ((k + 1 : ℕ) : ℝ) * (∫ u in (0 : ℝ)..1, (1 - u) ^ k * Real.log u) +
          (∫ u in (0 : ℝ)..1, (1 - u) ^ (k + 1)) := by
      have hcongr : (∫ u in (0 : ℝ)..1, F' u) =
          ∫ u in (0 : ℝ)..1,
            (((k + 2 : ℕ) : ℝ) * ((1 - u) ^ (k + 1) * Real.log u) -
              ((k + 1 : ℕ) : ℝ) * ((1 - u) ^ k * Real.log u)) + (1 - u) ^ (k + 1) :=
        intervalIntegral.integral_congr fun u _ ↦ by dsimp [F']; ring
      rw [hcongr, intervalIntegral.integral_add (h1.sub h2) h3,
        intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hbeta0 := integral_one_sub_pow_mul_pow (n := k + 2) (by omega) 0
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.zero_add,
      Nat.factorial_succ, Nat.cast_mul] at hbeta0
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [show k + 2 - 1 = k + 1 by omega] at hbeta0
    have hbeta0' : ∫ u in (0 : ℝ)..1, (1 - u) ^ (k + 1) = 1 / ((k + 2 : ℕ) : ℝ) := by
      rw [hbeta0, Nat.factorial_succ k, Nat.cast_mul]
      push_cast
      field_simp [hfac_ne, hk1_ne]
      ring
    rw [hsplit, hih, hbeta0'] at hftc
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    push_cast at hftc ⊢
    have h1div : (1 : ℝ) / ((k : ℝ) + 2) = ((k : ℝ) + 1 + 1)⁻¹ := by
      rw [one_div]; ring_nf
    linarith

end Papers.arxiv_2509_22289
