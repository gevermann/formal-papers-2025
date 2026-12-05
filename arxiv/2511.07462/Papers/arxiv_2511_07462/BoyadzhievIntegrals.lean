module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahid M. Mangontarum, Norlailah M. Madid,
   and Asnawi A. Campong, "Integral Formulas for the Noncentral Tanny-Dowling Polynomials",
   arXiv:2511.07462, https://arxiv.org/abs/2511.07462
   (DOI: https://doi.org/10.29020/nybg.ejpam.v18i4.6743).
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2511_07462.DowlingAnalyticEGF

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Boyadzhiev-Type Integral Generating Functions for Noncentral Tanny–Dowling Polynomials

Building on `Papers.arxiv_2511_07462.DowlingAnalyticEGF`, this module establishes the exact sharp
convergence radius $R(m, x) \in [0, \infty]$ of the exponential generating series of the noncentral
Tanny–Dowling polynomials $\widetilde{F}_{m, a}(n; x)$, the convergent complex and real exponential
generating functions on $\|z\| < R(m, x)$, the Boyadzhiev-type exponential-integral generating
function for $\widetilde{F}_{m, a}(n; x)$ (Theorem 7), classical $(m, a) = (1, 0)$ specializations
for `Polynomial.fubini` and `Nat.orderedBell`, concrete divergence witnesses outside the
convergence disk, and an intended-domain non-vacuity benchmark.

## Main declarations

- `Papers.arxiv_2511_07462.noncentralTannyDowlingRadius`: the exact sharp convergence radius
  $R(m, x) \in [0, \infty]$ of the exponential generating series of $\widetilde{F}_{m, a}(n; x)$
  for $m > 0$.
- `Papers.arxiv_2511_07462.hasSum_eval_noncentralTannyDowlingPoly_div_factorial_complex`,
  `Papers.arxiv_2511_07462.hasSum_eval_noncentralTannyDowlingPoly_div_factorial`: convergent
  exponential generating series $\sum_{n=0}^{\infty} \widetilde{F}_{m, a}(n; x) \frac{z^n}{n!}
    = \frac{m e^{-a z}}{m - x (e^{m z} - 1)}$ on the sharp disk $\|z\| < R(m, x)$.
- `Papers.arxiv_2511_07462.hasSum_eval_noncentralTannyDowlingPoly_eq_integral`,
  `Papers.arxiv_2511_07462.tsum_eval_noncentralTannyDowlingPoly_eq_integral`,
  `Papers.arxiv_2511_07462.tsum_eval_noncentralTannyDowlingPoly_eq_integral_of_abs_lt`,
  `Papers.arxiv_2511_07462.tsum_eval_noncentralTannyDowlingPoly_eq_integral_nat`: Boyadzhiev-type
  integral generating formula
  $\sum_{n=0}^{\infty} \widetilde{F}_{m, a}(n; x) \frac{z^n}{n!}
    = \int_0^{\infty} \exp(-a z - \lambda (1 - \frac{x}{m}(e^{m z} - 1)))\, \mathrm{d}\lambda$
  on the sharp convergence domain $|z| < R(m, x)$ (and under $|x| (e^{m |z|} - 1) < m$).
- `Papers.arxiv_2511_07462.hasSum_eval_fubini_div_factorial`,
  `Papers.arxiv_2511_07462.hasSum_orderedBell_div_factorial`,
  `Papers.arxiv_2511_07462.tsum_eval_fubini_eq_integral`: classical specializations for
  `Polynomial.fubini` and `Nat.orderedBell`.
- `Papers.arxiv_2511_07462.not_summable_noncentralTannyDowlingPoly_neg_one`,
  `Papers.arxiv_2511_07462.not_integrableOn_noncentralTannyDowling_integrand_one`: concrete
  divergence witnesses demonstrating that a convergence restriction on $z$ is necessary.
- `Papers.arxiv_2511_07462.boyadzhiev_benchmark_two_one`: concrete intended-domain non-vacuity
  witness at $(m, a, x, z) = (2, 1, 1, 1/4)$.

## Source correspondence

Formalizes Theorem 7, Remark 8, and the corresponding Introduction identities of
`Integral_Formulas_for_the_Noncentral_Tanny-Dowling_polynomials.tex`
(`arXiv:2511.07462v1`):
- Eq. (3) (line 88): `Papers.arxiv_2511_07462.hasSum_eval_fubini_div_factorial`.
- Eq. (5) (line 96): `Papers.arxiv_2511_07462.hasSum_orderedBell_div_factorial`.
- Eq. (12) (line 125) and Remark 8 / Eq. (24) (lines 263–269):
  `Papers.arxiv_2511_07462.tsum_eval_fubini_eq_integral`.
- Eq. (14) (line 135):
  `Papers.arxiv_2511_07462.hasSum_eval_noncentralTannyDowlingPoly_div_factorial_complex`,
  `Papers.arxiv_2511_07462.hasSum_eval_noncentralTannyDowlingPoly_div_factorial`.
- Theorem 7 / Eq. (23) (lines 245–250):
  `Papers.arxiv_2511_07462.hasSum_eval_noncentralTannyDowlingPoly_eq_integral`,
  `Papers.arxiv_2511_07462.tsum_eval_noncentralTannyDowlingPoly_eq_integral`,
  `Papers.arxiv_2511_07462.tsum_eval_noncentralTannyDowlingPoly_eq_integral_of_abs_lt`,
  `Papers.arxiv_2511_07462.tsum_eval_noncentralTannyDowlingPoly_eq_integral_nat`.

See `README.md#formalization-notes` for convergence-domain notes and divergence witnesses.
-/

public section

namespace Papers.arxiv_2511_07462

open Finset MeasureTheory Set Polynomial

/-! ### Sharp convergence radius and analytic EGF for noncentral Tanny–Dowling polynomials -/

section AnalyticEGF

/-- Exact sharp convergence radius $R(m, x) \in [0, \infty]$ of the exponential generating series
$\sum_{n=0}^{\infty} \widetilde{F}_{m, a}(n; x) \frac{z^n}{n!}
  = \frac{m e^{-a z}}{m - x (e^{m z} - 1)}$
for $m > 0$ and $x \in \mathbb{R}$, given by the distance from $0$ to the nearest pole of
$z \mapsto (m - x(e^{m z} - 1))^{-1}$ in $\mathbb{C}$:
- $\infty$ if $x = 0$ or $x = -m$;
- $\frac{1}{m} \log(1 + m / x)$ if $x > 0$;
- $\frac{1}{m} \sqrt{(\log |1 + m / x|)^2 + \pi^2}$ if $-m < x < 0$;
- $-\frac{1}{m} \log(1 + m / x)$ if $x < -m$. -/
@[expose] noncomputable def noncentralTannyDowlingRadius (m x : ℝ) : ENNReal :=
  if x = 0 ∨ x = -m then ⊤
  else if 0 < x then ENNReal.ofReal (Real.log (1 + m / x) / m)
  else if -m < x then ENNReal.ofReal (Real.sqrt ((Real.log (-(1 + m / x))) ^ 2 + Real.pi ^ 2) / m)
  else ENNReal.ofReal (-Real.log (1 + m / x) / m)

/-- Definitional unfolding of `Papers.arxiv_2511_07462.noncentralTannyDowlingRadius`. -/
theorem noncentralTannyDowlingRadius_def (m x : ℝ) :
    noncentralTannyDowlingRadius m x =
      if x = 0 ∨ x = -m then ⊤
      else if 0 < x then ENNReal.ofReal (Real.log (1 + m / x) / m)
      else if -m < x then
        ENNReal.ofReal (Real.sqrt ((Real.log (-(1 + m / x))) ^ 2 + Real.pi ^ 2) / m)
      else ENNReal.ofReal (-Real.log (1 + m / x) / m) :=
  rfl

/-- At $x = 0$, the convergence radius is $\infty$. -/
@[simp]
theorem noncentralTannyDowlingRadius_zero (m : ℝ) :
    noncentralTannyDowlingRadius m 0 = ⊤ := by
  simp [noncentralTannyDowlingRadius]

/-- At $x = -m$, the convergence radius is $\infty$. -/
@[simp]
theorem noncentralTannyDowlingRadius_neg (m : ℝ) :
    noncentralTannyDowlingRadius m (-m) = ⊤ := by
  simp [noncentralTannyDowlingRadius]

/-- For $m > 0$ and $x > 0$, $R(m, x) = \frac{1}{m} \log(1 + m / x)$. -/
theorem noncentralTannyDowlingRadius_of_pos {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    noncentralTannyDowlingRadius m x = ENNReal.ofReal (Real.log (1 + m / x) / m) := by
  have h1 : ¬(x = 0 ∨ x = -m) := by rintro (rfl | rfl) <;> linarith
  simp [noncentralTannyDowlingRadius, h1, hx]

/-- For $m > 0$ and $x \in \mathbb{R}$, the sharp convergence radius $R(m, x)$ is strictly
positive. -/
theorem noncentralTannyDowlingRadius_pos {m : ℝ} (hm : 0 < m) (x : ℝ) :
    0 < noncentralTannyDowlingRadius m x := by
  unfold noncentralTannyDowlingRadius
  split_ifs with h1 h2 h3
  · exact ENNReal.zero_lt_top
  · refine ENNReal.ofReal_pos.mpr (div_pos (Real.log_pos ?_) hm)
    have : 0 < m / x := div_pos hm h2
    linarith
  · refine ENNReal.ofReal_pos.mpr (div_pos (Real.sqrt_pos.mpr ?_) hm)
    positivity
  · push Not at h1 h2 h3
    have hxlt : x < -m := lt_of_le_of_ne h3 h1.2
    have hxneg : x < 0 := by linarith
    have hlt1 : 1 + m / x < 1 := by
      have : m / x < 0 := div_neg_of_pos_of_neg hm hxneg
      linarith
    have hpos : 0 < 1 + m / x := by
      rw [show (1 : ℝ) + m / x = (x + m) / x by field_simp [hxneg.ne]]
      exact div_pos_of_neg_of_neg (by linarith) hxneg
    have hlog : Real.log (1 + m / x) < 0 := Real.log_neg hpos hlt1
    exact ENNReal.ofReal_pos.mpr (div_pos (by linarith) hm)

/-- On the open disk $\lVert z \rVert < R(m, x)$ (for $m > 0, x \in \mathbb{R}$), the denominator
$m - x (e^{m z} - 1)$ never vanishes in $\mathbb{C}$. -/
theorem denominator_ne_zero_of_mem_eball {m : ℝ} (hm : 0 < m) (x : ℝ) {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) (noncentralTannyDowlingRadius m x)) :
    (m : ℂ) - (x : ℂ) * (Complex.exp ((m : ℂ) * z) - 1) ≠ 0 := by
  intro hzero
  have h1 : (x : ℂ) * Complex.exp ((m : ℂ) * z) = ((m + x : ℝ) : ℂ) := by
    push_cast
    linear_combination -hzero
  by_cases hx0 : x = 0
  · subst hx0
    simp [hm.ne'] at hzero
  · by_cases hxm : x = -m
    · subst hxm
      have hmx : ((-m : ℝ) : ℂ) * Complex.exp ((m : ℂ) * z) = 0 := by
        simpa [add_neg_cancel] using h1
      have hneg : ((-m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr hm.ne'
      exact Complex.exp_ne_zero _ ((mul_eq_zero.mp hmx).resolve_left hneg)
    · have hexp_eq : Complex.exp ((m : ℂ) * z) = ((1 + m / x : ℝ) : ℂ) := by
        have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
        have hdiv : ((1 + m / x : ℝ) : ℂ) = ((m + x : ℝ) : ℂ) / (x : ℂ) := by
          push_cast
          field_simp [hxC]
          ring
        rw [hdiv, eq_div_iff hxC, mul_comm]
        exact h1
      have hnorm_eq : Real.exp (m * z.re) = |1 + m / x| := by
        have h := congrArg norm hexp_eq
        rw [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs] at h
        simpa [Complex.mul_re] using h
      have hre_sq : (m * z.re) ^ 2 + (m * z.im) ^ 2 = (m * ‖z‖) ^ 2 := by
        have hnsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          ring
        calc
          (m * z.re) ^ 2 + (m * z.im) ^ 2 = m ^ 2 * (z.re ^ 2 + z.im ^ 2) := by ring
          _ = m ^ 2 * ‖z‖ ^ 2 := by rw [hnsq]
          _ = (m * ‖z‖) ^ 2 := by ring
      by_cases hxpos : 0 < x
      · have hpos : 0 < 1 + m / x := by
          have : 0 < m / x := div_pos hm hxpos
          linarith
        have hre : m * z.re = Real.log (1 + m / x) := by
          rw [abs_of_pos hpos] at hnorm_eq
          rw [← Real.log_exp (m * z.re), hnorm_eq]
        have hlog_pos : 0 < Real.log (1 + m / x) := Real.log_pos (by
          have : 0 < m / x := div_pos hm hxpos; linarith)
        have hle : Real.log (1 + m / x) / m ≤ ‖z‖ := by
          rw [div_le_iff₀ hm, ← hre]
          calc
            m * z.re ≤ m * ‖z‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hm.le
            _ = ‖z‖ * m := mul_comm m ‖z‖
        rw [noncentralTannyDowlingRadius_of_pos hm hxpos, Metric.mem_eball, edist_zero_right,
          ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (div_pos hlog_pos hm)] at hz
        linarith
      · push Not at hxpos
        have hxneg : x < 0 := lt_of_le_of_ne hxpos hx0
        by_cases hmid : -m < x
        · have hneg : 1 + m / x < 0 := by
            rw [show (1 : ℝ) + m / x = (x + m) / x by field_simp [hxneg.ne]]
            exact div_neg_of_pos_of_neg (by linarith) hxneg
          have hre : m * z.re = Real.log (-(1 + m / x)) := by
            rw [abs_of_neg hneg] at hnorm_eq
            rw [← Real.log_exp (m * z.re), hnorm_eq]
          have him_eq : Real.sin (m * z.im) = 0 ∧ Real.cos (m * z.im) = -1 := by
            have him0 : (Complex.exp ((m : ℂ) * z)).im = 0 := by
              rw [hexp_eq, Complex.ofReal_im]
            have hre0 : (Complex.exp ((m : ℂ) * z)).re = 1 + m / x := by
              rw [hexp_eq, Complex.ofReal_re]
            rw [Complex.exp_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              sub_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
              at him0
            rw [Complex.exp_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              sub_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
              at hre0
            have hexp_pos : 0 < Real.exp (m * z.re) := Real.exp_pos _
            have hsin : Real.sin (m * z.im) = 0 :=
              (mul_eq_zero.mp him0).resolve_left hexp_pos.ne'
            have hcos : Real.cos (m * z.im) = -1 := by
              rw [abs_of_neg hneg] at hnorm_eq
              nlinarith [hre0, hnorm_eq, hneg]
            exact ⟨hsin, hcos⟩
          have hpi_le : Real.pi ≤ |m * z.im| := by
            by_contra hlt
            push Not at hlt
            have hcos_gt : -1 < Real.cos (m * z.im) := by
              rcases lt_or_ge (m * z.im) 0 with hneg_im | hnonneg_im
              · have hpos_im : 0 < -(m * z.im) := by linarith
                have hlt_pi : -(m * z.im) < Real.pi := by
                  rwa [abs_of_neg hneg_im] at hlt
                rw [← Real.cos_neg, ← Real.cos_pi]
                exact Real.strictAntiOn_cos ⟨hpos_im.le, hlt_pi.le⟩
                  ⟨Real.pi_pos.le, le_rfl⟩ hlt_pi
              · have hlt_pi : m * z.im < Real.pi := by
                  rwa [abs_of_nonneg hnonneg_im] at hlt
                rw [← Real.cos_pi]
                exact Real.strictAntiOn_cos ⟨hnonneg_im, hlt_pi.le⟩
                  ⟨Real.pi_pos.le, le_rfl⟩ hlt_pi
            linarith [him_eq.2]
          have hrad_le : Real.sqrt ((Real.log (-(1 + m / x))) ^ 2 + Real.pi ^ 2) / m ≤ ‖z‖ := by
            rw [div_le_iff₀ hm]
            have hsq_le :
                (Real.log (-(1 + m / x))) ^ 2 + Real.pi ^ 2 ≤ (‖z‖ * m) ^ 2 := by
              have him_sq : Real.pi ^ 2 ≤ (m * z.im) ^ 2 :=
                sq_le_sq.mpr (by rwa [abs_of_pos Real.pi_pos])
              have hre_sq_val : (m * z.re) ^ 2 = (Real.log (-(1 + m / x))) ^ 2 := by rw [hre]
              have hzm : (m * ‖z‖) ^ 2 = (‖z‖ * m) ^ 2 := by ring
              linarith [hre_sq, hre_sq_val, him_sq, hzm]
            calc
              Real.sqrt ((Real.log (-(1 + m / x))) ^ 2 + Real.pi ^ 2)
                  ≤ Real.sqrt ((‖z‖ * m) ^ 2) := Real.sqrt_le_sqrt hsq_le
              _ = ‖z‖ * m := Real.sqrt_sq (mul_nonneg (norm_nonneg z) hm.le)
          have hrad_eq :
              noncentralTannyDowlingRadius m x =
                ENNReal.ofReal
                  (Real.sqrt ((Real.log (-(1 + m / x))) ^ 2 + Real.pi ^ 2) / m) := by
            have hnot1 : ¬(x = 0 ∨ x = -m) := by rintro (rfl | rfl) <;> contradiction
            have hnot2 : ¬(0 < x) := not_lt.mpr hxpos
            simp [noncentralTannyDowlingRadius, hnot1, hnot2, hmid]
          rw [hrad_eq, Metric.mem_eball, edist_zero_right, ← ofReal_norm,
            ENNReal.ofReal_lt_ofReal_iff (div_pos (Real.sqrt_pos.mpr (by positivity)) hm)] at hz
          linarith
        · push Not at hmid
          have hxlt : x < -m := lt_of_le_of_ne hmid hxm
          have hpos : 0 < 1 + m / x := by
            rw [show (1 : ℝ) + m / x = (x + m) / x by field_simp [hxneg.ne]]
            exact div_pos_of_neg_of_neg (by linarith) hxneg
          have hlt1 : 1 + m / x < 1 := by
            have : m / x < 0 := div_neg_of_pos_of_neg hm hxneg
            linarith
          have hre : m * z.re = Real.log (1 + m / x) := by
            rw [abs_of_pos hpos] at hnorm_eq
            rw [← Real.log_exp (m * z.re), hnorm_eq]
          have hlog_neg : Real.log (1 + m / x) < 0 := Real.log_neg hpos hlt1
          have hle : -Real.log (1 + m / x) / m ≤ ‖z‖ := by
            rw [div_le_iff₀ hm]
            have hneg_re : -z.re ≤ ‖z‖ := by
              calc
                -z.re ≤ |z.re| := neg_le_abs z.re
                _ ≤ ‖z‖ := Complex.abs_re_le_norm z
            have : -(m * z.re) ≤ ‖z‖ * m := by nlinarith [hneg_re, hm]
            linarith [hre]
          have hrad_eq :
              noncentralTannyDowlingRadius m x = ENNReal.ofReal (-Real.log (1 + m / x) / m) := by
            have hnot1 : ¬(x = 0 ∨ x = -m) := by rintro (rfl | rfl) <;> contradiction
            have hnot2 : ¬(0 < x) := not_lt.mpr hxpos
            have hnot3 : ¬(-m < x) := not_lt.mpr hmid
            simp [noncentralTannyDowlingRadius, hnot1, hnot2, hnot3]
          rw [hrad_eq, Metric.mem_eball, edist_zero_right, ← ofReal_norm,
            ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith) hm)] at hz
          linarith

/-- On the open disk $\lVert z \rVert < R(m, x)$ (for $m > 0, x \in \mathbb{R}$), the real
exponent coefficient $1 - \frac{x}{m} (e^{m z} - 1)$ is strictly positive for real $z$. -/
theorem one_sub_div_mul_exp_sub_one_pos {m : ℝ} (hm : 0 < m) (x : ℝ) {z : ℝ}
    (hz : ENNReal.ofReal |z| < noncentralTannyDowlingRadius m x) :
    0 < 1 - (x / m) * (Real.exp (m * z) - 1) := by
  have hrew : 1 - (x / m) * (Real.exp (m * z) - 1) =
      (m - x * (Real.exp (m * z) - 1)) / m := by
    field_simp [hm.ne']
  rw [hrew]
  refine div_pos ?_ hm
  let g : ℝ → ℝ := fun t ↦ m - x * (Real.exp (m * t) - 1)
  have hg_cont : Continuous g :=
    continuous_const.sub
      (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const))
  have hg_ne : ∀ t ∈ Set.uIcc (0 : ℝ) z, g t ≠ 0 := by
    intro t ht
    have ht_abs : |t| ≤ |z| := by
      rcases le_total 0 z with hz0 | hz0
      · rw [Set.uIcc_of_le hz0] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg hz0]
        exact ht.2
      · rw [Set.uIcc_of_ge hz0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hz0]
        linarith [ht.1]
    have ht_mem : (t : ℂ) ∈ Metric.eball (0 : ℂ) (noncentralTannyDowlingRadius m x) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht_abs) hz
    have hC := denominator_ne_zero_of_mem_eball hm x ht_mem
    intro hg0
    apply hC
    have hcast :
        (m : ℂ) - (x : ℂ) * (Complex.exp ((m : ℂ) * (t : ℂ)) - 1) = ((g t : ℝ) : ℂ) := by
      dsimp [g]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    rw [hcast, hg0, Complex.ofReal_zero]
  by_contra hle
  push Not at hle
  have h0_gt : 0 < g 0 := by simp [g, hm]
  rcases eq_or_lt_of_le hle with hgz0 | hgzlt
  · exact hg_ne z Set.right_mem_uIcc hgz0
  · have hmem0 : (0 : ℝ) ∈ Set.Icc (g z) (g 0) := ⟨hgzlt.le, h0_gt.le⟩
    have hIVT : Set.Icc (g z) (g 0) ⊆ g '' Set.uIcc 0 z := by
      rcases le_total 0 z with hz0 | hz0
      · rw [Set.uIcc_of_le hz0]
        exact intermediate_value_Icc' hz0 hg_cont.continuousOn
      · rw [Set.uIcc_of_ge hz0]
        exact intermediate_value_Icc hz0 hg_cont.continuousOn
    obtain ⟨t, ht, hgt0⟩ := hIVT hmem0
    exact hg_ne t ht hgt0

/-- Complex exponential generating function of the noncentral Tanny–Dowling polynomials on the
sharp open disk $\lVert z \rVert < R(m, x)$:
for $m > 0$, $a \in \mathbb{C}$, $x \in \mathbb{R}$, and $z \in \mathbb{C}$ with
$z \in \mathrm{eball}(0, R(m, x))$,
$\sum_{n=0}^{\infty} \widetilde{F}_{m, a}(n; x) \frac{z^n}{n!}
  = \frac{m e^{-a z}}{m - x (e^{m z} - 1)}$. -/
theorem hasSum_eval_noncentralTannyDowlingPoly_div_factorial_complex {m : ℝ} (hm : 0 < m)
    (a : ℂ) (x : ℝ) {z : ℂ}
    (hz : z ∈ Metric.eball (0 : ℂ) (noncentralTannyDowlingRadius m x)) :
    HasSum
      (fun n : ℕ ↦ (noncentralTannyDowlingPoly (m : ℂ) a n).eval (x : ℂ) * z ^ n /
        (n.factorial : ℂ))
      ((m : ℂ) * Complex.exp (-a * z) /
        ((m : ℂ) - (x : ℂ) * (Complex.exp ((m : ℂ) * z) - 1))) := by
  let f : ℂ → ℂ := fun w ↦
    (m : ℂ) * Complex.exp (-a * w) / ((m : ℂ) - (x : ℂ) * (Complex.exp ((m : ℂ) * w) - 1))
  let g : ℂ → ℂ := fun w ↦ (m : ℂ) - (x : ℂ) * (Complex.exp ((m : ℂ) * w) - 1)
  have hf_diff :
      DifferentiableOn ℂ f (Metric.eball (0 : ℂ) (noncentralTannyDowlingRadius m x)) := by
    intro w hw
    have hnum : DifferentiableAt ℂ (fun u : ℂ ↦ (m : ℂ) * Complex.exp (-a * u)) w :=
      ((differentiableAt_id.const_mul (-a)).cexp).const_mul (m : ℂ)
    have hden : DifferentiableAt ℂ g w :=
      (differentiableAt_const _).sub
        ((((differentiableAt_id.const_mul (m : ℂ)).cexp).sub (differentiableAt_const 1)).const_mul
          (x : ℂ))
    exact (hnum.div hden (denominator_ne_zero_of_mem_eball hm x hw)).differentiableWithinAt
  have hr : 0 < noncentralTannyDowlingRadius m x := noncentralTannyDowlingRadius_pos hm x
  have ha_f : AnalyticAt ℂ f 0 :=
    (hf_diff.analyticOnNhd Metric.isOpen_eball) 0 (Metric.mem_eball_self hr)
  have ha_mexp : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp ((m : ℂ) * w)) 0 :=
    (analyticAt_const.mul analyticAt_id).cexp
  have ha_sub : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp ((m : ℂ) * w) - 1) 0 :=
    ha_mexp.sub analyticAt_const
  have ha_g : AnalyticAt ℂ g 0 :=
    analyticAt_const.sub (analyticAt_const.mul ha_sub)
  have hts_g :
      TauCeti.taylorSeries g 0 =
        PowerSeries.C (m : ℂ) -
          PowerSeries.C (x : ℂ) * (PowerSeries.rescale (m : ℂ) (PowerSeries.exp ℂ) - 1) := by
    have h1 :
        TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp ((m : ℂ) * w) - 1) 0 =
          PowerSeries.rescale (m : ℂ) (PowerSeries.exp ℂ) - 1 := by
      have heq : (fun w : ℂ ↦ Complex.exp ((m : ℂ) * w) - 1) =
          (fun w : ℂ ↦ Complex.exp ((m : ℂ) * w)) + fun _ ↦ (-1 : ℂ) := by
        ext w; simp [sub_eq_add_neg]
      rw [heq, TauCeti.taylorSeries_add ha_mexp analyticAt_const,
        taylorSeries_complex_exp_const_mul_zero, TauCeti.taylorSeries_const, map_neg, map_one,
        sub_eq_add_neg]
    have h2 : g = (fun _ : ℂ ↦ (m : ℂ)) +
        ((fun _ : ℂ ↦ -(x : ℂ)) * fun w : ℂ ↦ Complex.exp ((m : ℂ) * w) - 1) := by
      ext w; dsimp [g]; ring
    rw [h2, TauCeti.taylorSeries_add analyticAt_const (analyticAt_const.mul ha_sub),
      TauCeti.taylorSeries_mul analyticAt_const ha_sub,
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_const, h1, map_neg]
    ring
  have hfg_germ : f * g =ᶠ[nhds (0 : ℂ)] fun w : ℂ ↦ (m : ℂ) * Complex.exp (-a * w) := by
    refine Filter.eventually_of_mem (Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hr))
      fun w hw ↦ ?_
    change f w * g w = (m : ℂ) * Complex.exp (-a * w)
    exact div_mul_cancel₀ _ (denominator_ne_zero_of_mem_eball hm x hw)
  have hts_prod :
      TauCeti.taylorSeries f 0 * TauCeti.taylorSeries g 0 =
        PowerSeries.C (m : ℂ) * PowerSeries.rescale (-a) (PowerSeries.exp ℂ) := by
    rw [← TauCeti.taylorSeries_mul ha_f ha_g, TauCeti.taylorSeries_congr hfg_germ]
    change TauCeti.taylorSeries ((fun _ : ℂ ↦ (m : ℂ)) * fun w : ℂ ↦ Complex.exp (-a * w)) 0 = _
    have ha_aexp : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (-a * w)) 0 :=
      (analyticAt_const.mul analyticAt_id).cexp
    rw [TauCeti.taylorSeries_mul analyticAt_const ha_aexp,
      TauCeti.taylorSeries_const, taylorSeries_complex_exp_const_mul_zero]
  have hts_f :
      TauCeti.taylorSeries f 0 = noncentralTannyDowlingSeries (m : ℂ) a (x : ℂ) := by
    have hformal := noncentralTannyDowlingSeries_mul (m : ℂ) a (x : ℂ)
    rw [hts_g] at hts_prod
    have hne :
        PowerSeries.C (m : ℂ) -
            PowerSeries.C (x : ℂ) * (PowerSeries.rescale (m : ℂ) (PowerSeries.exp ℂ) - 1) ≠ 0 := by
      intro h0
      have hc := congrArg (PowerSeries.coeff (R := ℂ) 0) h0
      simp only [map_sub, PowerSeries.coeff_C, ↓reduceIte, map_zero, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_exp, Nat.factorial_zero,
        Nat.cast_one, div_one, PowerSeries.coeff_one] at hc
      norm_num at hc
      exact hm.ne' hc
    exact mul_right_cancel₀ hne (hts_prod.trans hformal.symm)
  rw [noncentralTannyDowlingSeries_def] at hts_f
  exact hasSum_of_taylorSeries_on_eball hf_diff hr hts_f hz

/-- Real exponential generating function of the noncentral Tanny–Dowling polynomials on the sharp
interval $|z| < R(m, x)$:
for $m > 0$, $a, x, z \in \mathbb{R}$ with $|z| < R(m, x)$,
$\sum_{n=0}^{\infty} \widetilde{F}_{m, a}(n; x) \frac{z^n}{n!}
  = \frac{m e^{-a z}}{m - x (e^{m z} - 1)}$. -/
theorem hasSum_eval_noncentralTannyDowlingPoly_div_factorial {m : ℝ} (hm : 0 < m) (a x : ℝ)
    {z : ℝ} (hz : ENNReal.ofReal |z| < noncentralTannyDowlingRadius m x) :
    HasSum
      (fun n : ℕ ↦ (noncentralTannyDowlingPoly m a n).eval x * z ^ n / (n.factorial : ℝ))
      (m * Real.exp (-a * z) / (m - x * (Real.exp (m * z) - 1))) := by
  have hmem : (z : ℂ) ∈ Metric.eball (0 : ℂ) (noncentralTannyDowlingRadius m x) := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  have hC := hasSum_eval_noncentralTannyDowlingPoly_div_factorial_complex hm (a : ℂ) x hmem
  have hRe := Complex.hasSum_re hC
  refine (hRe.congr_fun fun n ↦ ?_).trans_eq ?_
  · have heval :
        (noncentralTannyDowlingPoly (m : ℂ) (a : ℂ) n).eval (x : ℂ) =
          (((noncentralTannyDowlingPoly m a n).eval x : ℝ) : ℂ) := by
      rw [eval_noncentralTannyDowlingPoly, eval_noncentralTannyDowlingPoly, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
        ← Complex.coe_algebraMap, ← map_noncentralWhitneySecond (algebraMap ℝ ℂ)]
    rw [heval, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, Complex.ofReal_re]
  · rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Elementary sufficient condition for $|z| < R(m, x)$: if $m > 0$ and
$|x| (e^{m |z|} - 1) < m$, then $|z| < R(m, x)$. -/
theorem ofReal_abs_lt_noncentralTannyDowlingRadius_of_abs_mul_exp_sub_one_lt {m : ℝ} (hm : 0 < m)
    {x z : ℝ} (hbound : |x| * (Real.exp (m * |z|) - 1) < m) :
    ENNReal.ofReal |z| < noncentralTannyDowlingRadius m x := by
  unfold noncentralTannyDowlingRadius
  split_ifs with h1 h2 h3
  · exact ENNReal.ofReal_lt_top
  · have hpos : 0 < 1 + m / x := by
      have : 0 < m / x := div_pos hm h2
      linarith
    have hlog_pos : 0 < Real.log (1 + m / x) := Real.log_pos (by
      have : 0 < m / x := div_pos hm h2; linarith)
    rw [ENNReal.ofReal_lt_ofReal_iff (div_pos hlog_pos hm), lt_div_iff₀ hm, mul_comm]
    rw [abs_of_pos h2] at hbound
    have hexp_lt : Real.exp (m * |z|) < 1 + m / x := by
      have h1' : Real.exp (m * |z|) - 1 < m / x := (lt_div_iff₀' h2).mpr hbound
      linarith
    have hlog_lt := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rwa [Real.log_exp] at hlog_lt
  · push Not at h1 h2
    have hxneg : x < 0 := lt_of_le_of_ne h2 h1.1
    rw [abs_of_neg hxneg] at hbound
    have hrad_pos : 0 < Real.sqrt ((Real.log (-(1 + m / x))) ^ 2 + Real.pi ^ 2) / m :=
      div_pos (Real.sqrt_pos.mpr (by positivity)) hm
    rw [ENNReal.ofReal_lt_ofReal_iff hrad_pos, lt_div_iff₀ hm, mul_comm]
    have hexp_bound :
        ∀ w : ℂ, ‖w‖ ≤ |z| → (m : ℂ) - (x : ℂ) * (Complex.exp ((m : ℂ) * w) - 1) ≠ 0 := by
      intro w hw h0
      have h1 : (x : ℂ) * (Complex.exp ((m : ℂ) * w) - 1) = (m : ℂ) := by linear_combination -h0
      have h2 := congrArg norm h1
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hm] at h2
      have h3 : ‖Complex.exp ((m : ℂ) * w) - 1‖ ≤ Real.exp (m * ‖w‖) - 1 := by
        have hsumC : HasSum (fun n : ℕ ↦ ((m : ℂ) * w) ^ (n + 1) / ((n + 1).factorial : ℂ))
            (Complex.exp ((m : ℂ) * w) - 1) := by
          have h := (NormedSpace.expSeries_div_hasSum_exp ((m : ℂ) * w))
          rw [← Complex.exp_eq_exp_ℂ] at h
          have h' := (hasSum_nat_add_iff' 1).mpr h
          simpa [Finset.sum_range_one] using h'
        have hsumR : HasSum (fun n : ℕ ↦ (m * ‖w‖) ^ (n + 1) / ((n + 1).factorial : ℝ))
            (Real.exp (m * ‖w‖) - 1) := by
          have h := (NormedSpace.expSeries_div_hasSum_exp (m * ‖w‖))
          rw [← Real.exp_eq_exp_ℝ] at h
          have h' := (hasSum_nat_add_iff' 1).mpr h
          simpa [Finset.sum_range_one] using h'
        have hle_norm :
            ‖Complex.exp ((m : ℂ) * w) - 1‖ ≤
              ∑' n : ℕ, ‖((m : ℂ) * w) ^ (n + 1) / ((n + 1).factorial : ℂ)‖ := by
          rw [← hsumC.tsum_eq]
          refine norm_tsum_le_tsum_norm (by
            refine hsumR.summable.of_nonneg_of_le
              (fun n ↦ norm_nonneg (((m : ℂ) * w) ^ (n + 1) / ((n + 1).factorial : ℂ))) fun n ↦ ?_
            rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm,
              Complex.norm_natCast])
        refine hle_norm.trans_eq ?_
        rw [← hsumR.tsum_eq]
        congr 1
        ext n
        rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm,
          Complex.norm_natCast]
      have h4 : Real.exp (m * ‖w‖) - 1 ≤ Real.exp (m * |z|) - 1 :=
        sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hm.le)) 1
      have h5 : |x| * ‖Complex.exp ((m : ℂ) * w) - 1‖ ≤ |x| * (Real.exp (m * |z|) - 1) :=
        mul_le_mul_of_nonneg_left (h3.trans h4) (abs_nonneg x)
      rw [h2, abs_of_neg hxneg] at h5
      linarith
    let w0 : ℂ := ((Real.log (-(1 + m / x)) : ℂ) + (Real.pi : ℂ) * Complex.I) / (m : ℂ)
    have hw0_pole : (m : ℂ) - (x : ℂ) * (Complex.exp ((m : ℂ) * w0) - 1) = 0 := by
      have hmw0 : (m : ℂ) * w0 = (Real.log (-(1 + m / x)) : ℂ) + (Real.pi : ℂ) * Complex.I :=
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hm.ne')
      have hneg : 1 + m / x < 0 := by
        rw [show (1 : ℝ) + m / x = (x + m) / x by field_simp [hxneg.ne]]
        exact div_neg_of_pos_of_neg (by linarith) hxneg
      rw [hmw0, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
        Real.exp_log (by linarith)]
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxneg.ne
      push_cast
      field_simp [hxC]
      ring
    have hw0_norm : ‖w0‖ = Real.sqrt ((Real.log (-(1 + m / x))) ^ 2 + Real.pi ^ 2) / m := by
      dsimp [w0]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
      congr 1
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [sq]
    by_contra hle_rad
    push Not at hle_rad
    have hw0_le : ‖w0‖ ≤ |z| := by
      rw [hw0_norm, div_le_iff₀ hm]
      linarith
    exact hexp_bound w0 hw0_le hw0_pole
  · push Not at h1 h2 h3
    have hxlt : x < -m := lt_of_le_of_ne h3 h1.2
    have hxneg : x < 0 := by linarith
    have hpos : 0 < 1 + m / x := by
      rw [show (1 : ℝ) + m / x = (x + m) / x by field_simp [hxneg.ne]]
      exact div_pos_of_neg_of_neg (by linarith) hxneg
    have hlt1 : 1 + m / x < 1 := by
      have : m / x < 0 := div_neg_of_pos_of_neg hm hxneg
      linarith
    have hlog_neg : Real.log (1 + m / x) < 0 := Real.log_neg hpos hlt1
    rw [ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith) hm), lt_div_iff₀ hm, mul_comm]
    rw [abs_of_neg hxneg] at hbound
    have hexp_bound : Real.exp (m * |z|) < 1 / (1 + m / x) := by
      have h1' : Real.exp (m * |z|) - 1 < m / (-x) := (lt_div_iff₀' (by linarith)).mpr hbound
      have h2' : Real.exp (m * |z|) < 1 - m / x := by
        rw [div_neg] at h1'
        linarith
      have h3' : 1 - m / x < 1 / (1 + m / x) := by
        rw [lt_div_iff₀ hpos]
        have hsq : 0 < (m / x) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hm.ne' hxneg.ne)
        nlinarith
      exact h2'.trans h3'
    have hlog_lt := Real.log_lt_log (Real.exp_pos _) hexp_bound
    rw [Real.log_exp, Real.log_div one_ne_zero hpos.ne', Real.log_one, zero_sub] at hlog_lt
    exact hlog_lt

/-! ### Boyadzhiev-type integral generating function for noncentral Tanny–Dowling polynomials -/

/-- Integrability of the Boyadzhiev-type exponential integrand on $(0, \infty)$:
for all $m, a, x, z \in \mathbb{R}$ with $1 - \frac{x}{m} (e^{m z} - 1) > 0$,
$\lambda \mapsto \exp(-a z - \lambda (1 - \frac{x}{m} (e^{m z} - 1)))$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_noncentralTannyDowling_integrand (m a x z : ℝ)
    (hpos : 0 < 1 - (x / m) * (Real.exp (m * z) - 1)) :
    IntegrableOn
      (fun l : ℝ ↦ Real.exp (-a * z - l * (1 - (x / m) * (Real.exp (m * z) - 1)))) (Ioi 0) := by
  have heq :
      (fun l : ℝ ↦ Real.exp (-a * z - l * (1 - (x / m) * (Real.exp (m * z) - 1)))) =
        fun l : ℝ ↦ Real.exp (-a * z) *
          Real.exp (-(1 - (x / m) * (Real.exp (m * z) - 1)) * l) := by
    ext l
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact (integrableOn_exp_mul_Ioi (a := -(1 - (x / m) * (Real.exp (m * z) - 1)))
    (by linarith) 0).const_mul (Real.exp (-a * z))

/-- Exact evaluation of the Boyadzhiev-type exponential integral on $(0, \infty)$:
for $m \ne 0$ and $a, x, z \in \mathbb{R}$ with $1 - \frac{x}{m} (e^{m z} - 1) > 0$,
$\int_0^{\infty} \exp\!\left(-a z - \lambda \left(1 - \frac{x}{m}(e^{m z} - 1)\right)\right)
  \mathrm{d}\lambda = \frac{m e^{-a z}}{m - x (e^{m z} - 1)}$. -/
theorem integral_noncentralTannyDowling_integrand {m : ℝ} (hm : m ≠ 0) (a x z : ℝ)
    (hpos : 0 < 1 - (x / m) * (Real.exp (m * z) - 1)) :
    ∫ l in Ioi (0 : ℝ), Real.exp (-a * z - l * (1 - (x / m) * (Real.exp (m * z) - 1))) =
      m * Real.exp (-a * z) / (m - x * (Real.exp (m * z) - 1)) := by
  have heq :
      (fun l : ℝ ↦ Real.exp (-a * z - l * (1 - (x / m) * (Real.exp (m * z) - 1)))) =
        fun l : ℝ ↦ Real.exp (-a * z) *
          Real.exp (-(1 - (x / m) * (Real.exp (m * z) - 1)) * l) := by
    ext l
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_const_mul,
    integral_exp_mul_Ioi (a := -(1 - (x / m) * (Real.exp (m * z) - 1))) (by linarith) 0,
    mul_zero, Real.exp_zero]
  have hrew : 1 - (x / m) * (Real.exp (m * z) - 1) =
      (m - x * (Real.exp (m * z) - 1)) / m := by field_simp [hm]
  have hden : m - x * (Real.exp (m * z) - 1) ≠ 0 := by
    intro h
    rw [h, zero_div] at hrew
    linarith
  field_simp [hm, hpos.ne', hden]

/-- **Boyadzhiev-type integral exponential generating function** (`HasSum` form) for the noncentral
Tanny–Dowling polynomials on the exact sharp convergence domain $|z| < R(m, x)$:
for $m > 0$, $a, x, z \in \mathbb{R}$ with $|z| < R(m, x)$,
$\sum_{n=0}^{\infty} \widetilde{F}_{m, a}(n; x) \frac{z^n}{n!}
  = \int_0^{\infty} \exp\!\left(-a z - \lambda \left(1 - \frac{x}{m}(e^{m z} - 1)\right)\right)
    \mathrm{d}\lambda$. -/
theorem hasSum_eval_noncentralTannyDowlingPoly_eq_integral {m : ℝ} (hm : 0 < m) (a x : ℝ) {z : ℝ}
    (hz : ENNReal.ofReal |z| < noncentralTannyDowlingRadius m x) :
    HasSum
      (fun n : ℕ ↦ (noncentralTannyDowlingPoly m a n).eval x * z ^ n / (n.factorial : ℝ))
      (∫ l in Ioi (0 : ℝ), Real.exp (-a * z - l * (1 - (x / m) * (Real.exp (m * z) - 1)))) := by
  have hpos := one_sub_div_mul_exp_sub_one_pos hm x hz
  rw [integral_noncentralTannyDowling_integrand hm.ne' a x z hpos]
  exact hasSum_eval_noncentralTannyDowlingPoly_div_factorial hm a x hz

/-- **Boyadzhiev-type integral exponential generating function** (`tsum` form) for the noncentral
Tanny–Dowling polynomials on the exact sharp convergence domain $|z| < R(m, x)$. -/
theorem tsum_eval_noncentralTannyDowlingPoly_eq_integral {m : ℝ} (hm : 0 < m) (a x : ℝ) {z : ℝ}
    (hz : ENNReal.ofReal |z| < noncentralTannyDowlingRadius m x) :
    (∑' n : ℕ, (noncentralTannyDowlingPoly m a n).eval x * z ^ n / (n.factorial : ℝ)) =
      ∫ l in Ioi (0 : ℝ), Real.exp (-a * z - l * (1 - (x / m) * (Real.exp (m * z) - 1))) :=
  (hasSum_eval_noncentralTannyDowlingPoly_eq_integral hm a x hz).tsum_eq

/-- Elementary sufficient-domain form of the Boyadzhiev-type integral exponential generating
function: whenever $m > 0$ and $|x| (e^{m |z|} - 1) < m$,
$\sum_{n=0}^{\infty} \widetilde{F}_{m, a}(n; x) \frac{z^n}{n!}
  = \int_0^{\infty} \exp\!\left(-a z - \lambda \left(1 - \frac{x}{m}(e^{m z} - 1)\right)\right)
    \mathrm{d}\lambda$. -/
theorem tsum_eval_noncentralTannyDowlingPoly_eq_integral_of_abs_lt {m : ℝ} (hm : 0 < m)
    (a : ℝ) {x z : ℝ} (hbound : |x| * (Real.exp (m * |z|) - 1) < m) :
    (∑' n : ℕ, (noncentralTannyDowlingPoly m a n).eval x * z ^ n / (n.factorial : ℝ)) =
      ∫ l in Ioi (0 : ℝ), Real.exp (-a * z - l * (1 - (x / m) * (Real.exp (m * z) - 1))) :=
  tsum_eval_noncentralTannyDowlingPoly_eq_integral hm a x
    (ofReal_abs_lt_noncentralTannyDowlingRadius_of_abs_mul_exp_sub_one_lt hm hbound)

/-- Positive-integer specialization ($m \in \mathbb{N}, 0 < m$) of the Boyadzhiev-type integral
exponential generating function. -/
theorem tsum_eval_noncentralTannyDowlingPoly_eq_integral_nat {m : ℕ} (hm : 0 < m) (a x : ℝ)
    {z : ℝ} (hz : ENNReal.ofReal |z| < noncentralTannyDowlingRadius (m : ℝ) x) :
    (∑' n : ℕ, (noncentralTannyDowlingPoly (m : ℝ) a n).eval x * z ^ n / (n.factorial : ℝ)) =
      ∫ l in Ioi (0 : ℝ),
        Real.exp (-a * z - l * (1 - (x / (m : ℝ)) * (Real.exp ((m : ℝ) * z) - 1))) :=
  tsum_eval_noncentralTannyDowlingPoly_eq_integral (Nat.cast_pos.mpr hm) a x hz

/-! ### Classical Fubini-polynomial and ordered-Bell specializations -/

/-- Convergent exponential generating series for the canonical Fubini polynomials
`Polynomial.fubini`: for $|z| < R(1, x)$,
$\sum_{n=0}^{\infty} F_n(x) \frac{z^n}{n!} = \frac{1}{1 - x (e^z - 1)}$. -/
theorem hasSum_eval_fubini_div_factorial (x : ℝ) {z : ℝ}
    (hz : ENNReal.ofReal |z| < noncentralTannyDowlingRadius 1 x) :
    HasSum
      (fun n : ℕ ↦ (Polynomial.fubini ℝ n).eval x * z ^ n / (n.factorial : ℝ))
      (1 / (1 - x * (Real.exp z - 1))) := by
  simpa [noncentralTannyDowlingPoly_one_zero] using
    hasSum_eval_noncentralTannyDowlingPoly_div_factorial (m := 1) zero_lt_one 0 x hz

/-- Convergent exponential generating series for the ordered Bell (Fubini) numbers
`Nat.orderedBell`: for $|z| < \log 2$,
$\sum_{n=0}^{\infty} w_n \frac{z^n}{n!} = \frac{1}{2 - e^z}$. -/
theorem hasSum_orderedBell_div_factorial {z : ℝ} (hz : |z| < Real.log 2) :
    HasSum
      (fun n : ℕ ↦ (Nat.orderedBell n : ℝ) * z ^ n / (n.factorial : ℝ))
      (1 / (2 - Real.exp z)) := by
  have hrad : ENNReal.ofReal |z| < noncentralTannyDowlingRadius 1 1 := by
    rw [noncentralTannyDowlingRadius_of_pos zero_lt_one zero_lt_one, div_one, div_one,
      show (1 : ℝ) + 1 = 2 by norm_num, ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by norm_num))]
    exact hz
  have h := hasSum_eval_fubini_div_factorial 1 hrad
  have hden : 1 - (1 : ℝ) * (Real.exp z - 1) = 2 - Real.exp z := by ring
  rw [hden] at h
  refine h.congr_fun fun n ↦ ?_
  rw [eval_fubini_one]

/-- **Boyadzhiev's integral exponential generating function** for the canonical Fubini polynomials
`Polynomial.fubini`: for $|z| < R(1, x)$,
$\int_0^{\infty} e^{-\lambda (1 - x (e^z - 1))}\, \mathrm{d}\lambda
  = \sum_{n=0}^{\infty} F_n(x) \frac{z^n}{n!}$. -/
theorem tsum_eval_fubini_eq_integral (x : ℝ) {z : ℝ}
    (hz : ENNReal.ofReal |z| < noncentralTannyDowlingRadius 1 x) :
    (∑' n : ℕ, (Polynomial.fubini ℝ n).eval x * z ^ n / (n.factorial : ℝ)) =
      ∫ l in Ioi (0 : ℝ), Real.exp (-l * (1 - x * (Real.exp z - 1))) := by
  have h := tsum_eval_noncentralTannyDowlingPoly_eq_integral (m := 1) zero_lt_one 0 x hz
  simpa [noncentralTannyDowlingPoly_one_zero] using h

/-! ### Divergence witnesses outside the convergence domain and non-vacuity benchmark -/

/-- Divergence witness for the exponential generating series of $\widetilde{F}_{1, 0}(n; 1) = w_n$
at $z = -1$: the series $\sum_{n=0}^{\infty} w_n \frac{(-1)^n}{n!}$ is not summable (every term
has absolute value at least $1$, since $n! \le w_n$), whereas the improper Laplace integral
$\int_0^{\infty} e^{-\lambda (2 - e^{-1})}\, \mathrm{d}\lambda$ converges to
$(2 - e^{-1})^{-1}$. -/
theorem not_summable_noncentralTannyDowlingPoly_neg_one :
    ¬ Summable (fun n : ℕ ↦
        (noncentralTannyDowlingPoly (1 : ℝ) 0 n).eval 1 * (-1 : ℝ) ^ n / (n.factorial : ℝ)) ∧
      IntegrableOn
        (fun l : ℝ ↦ Real.exp (-(0 : ℝ) * (-1) - l * (1 - (1 / 1) * (Real.exp (1 * (-1)) - 1))))
        (Ioi 0) := by
  constructor
  · intro hsum
    have htend :
        Filter.Tendsto
          (fun n : ℕ ↦
            |(noncentralTannyDowlingPoly (1 : ℝ) 0 n).eval 1 * (-1 : ℝ) ^ n / (n.factorial : ℝ)|)
          Filter.atTop (nhds 0) := by
      have ht := hsum.tendsto_atTop_zero.norm
      simpa only [Real.norm_eq_abs, abs_zero] using ht
    have hge1 : ∀ n : ℕ,
        (1 : ℝ) ≤
          |(noncentralTannyDowlingPoly (1 : ℝ) 0 n).eval 1 * (-1 : ℝ) ^ n / (n.factorial : ℝ)| := by
      intro n
      rw [noncentralTannyDowlingPoly_one_zero, eval_fubini_one, abs_div, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)),
        one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos n))]
      exact_mod_cast Nat.factorial_le_orderedBell n
    have hlim_ge : (1 : ℝ) ≤ 0 :=
      ge_of_tendsto htend (Filter.Eventually.of_forall hge1)
    linarith
  · refine integrableOn_noncentralTannyDowling_integrand 1 0 1 (-1) ?_
    have hexp : Real.exp (1 * (-1 : ℝ)) < 1 := by
      rw [mul_neg_one, Real.exp_lt_one_iff]
      norm_num
    rw [div_one, one_mul]
    linarith

/-- Divergence witness for the improper Laplace integral at $(m, a, x, z) = (1, 0, 1, 1)$:
$1 - (e - 1) = 2 - e < 0$, so the integrand grows exponentially as $\lambda \to \infty$ and is
not integrable on $(0, \infty)$. -/
theorem not_integrableOn_noncentralTannyDowling_integrand_one :
    ¬ IntegrableOn
      (fun l : ℝ ↦ Real.exp (-(0 : ℝ) * 1 - l * (1 - (1 / 1) * (Real.exp (1 * 1) - 1))))
      (Ioi 0) := by
  intro hint
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have h1 := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hge1 : ∀ l ∈ Ioi (0 : ℝ),
      (1 : ℝ) ≤ Real.exp (-(0 : ℝ) * 1 - l * (1 - (1 / 1) * (Real.exp (1 * 1) - 1))) := by
    intro l hl
    rw [Set.mem_Ioi] at hl
    have hexp_ge : 0 ≤ -(0 : ℝ) * 1 - l * (1 - (1 / 1) * (Real.exp (1 * 1) - 1)) := by
      have : 1 - (1 / 1 : ℝ) * (Real.exp (1 * 1) - 1) < 0 := by
        rw [div_one, one_mul, mul_one]
        linarith
      nlinarith
    exact Real.one_le_exp hexp_ge
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) := by
    refine hint.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    rw [Real.norm_eq_abs, abs_one]
    exact hge1 l hl
  have hfin : volume (Ioi (0 : ℝ)) < ⊤ := by
    have h := (integrableOn_const_iff (C := (1 : ℝ))).mp h1_int
    rcases h with h0 | hlt
    · simp at h0
    · exact hlt
  simp [Real.volume_Ioi] at hfin

/-- Concrete intended-domain non-vacuity benchmark for the Boyadzhiev-type integral formulas at
$(m, a, x, z) = (2, 1, 1, 1/4)$: verifies $\widetilde{F}_{2, 1}(2; 1) = 3$,
$|1| (e^{2 \cdot 1/4} - 1) < 2$, and both Boyadzhiev integral representations (Theorem 5 and
Theorem 7). -/
theorem boyadzhiev_benchmark_two_one :
    (noncentralTannyDowlingPoly (2 : ℝ) 1 2).eval 1 = 3 ∧
      ∫ l in Ioi (0 : ℝ), (noncentralDowlingPoly (2 : ℝ) 1 2).eval (1 * l) * Real.exp (-l) = 3 ∧
      |(1 : ℝ)| * (Real.exp ((2 : ℝ) * |(1 / 4 : ℝ)|) - 1) < 2 ∧
      (∑' n : ℕ, (noncentralTannyDowlingPoly (2 : ℝ) 1 n).eval 1 * (1 / 4 : ℝ) ^ n /
        (n.factorial : ℝ)) =
        ∫ l in Ioi (0 : ℝ),
          Real.exp (-(1 : ℝ) * (1 / 4) - l * (1 - (1 / 2) * (Real.exp (2 * (1 / 4)) - 1))) := by
  have hF2 : (noncentralTannyDowlingPoly (2 : ℝ) 1 2).eval 1 = 3 := by
    rw [eval_noncentralTannyDowlingPoly, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have h0 : noncentralWhitneySecond (2 : ℝ) 1 2 0 = 1 := by
      rw [noncentralWhitneySecond_zero_right]
      norm_num
    have h1 : noncentralWhitneySecond (2 : ℝ) 1 2 1 = 0 := by
      rw [noncentralWhitneySecond_succ_succ, noncentralWhitneySecond_zero_right,
        noncentralWhitneySecond_succ_succ, noncentralWhitneySecond_zero_right,
        noncentralWhitneySecond_zero_succ]
      norm_num
    have h2 : noncentralWhitneySecond (2 : ℝ) 1 2 2 = 1 := noncentralWhitneySecond_self 2 1 2
    rw [h0, h1, h2]
    norm_num
  have hInt :
      ∫ l in Ioi (0 : ℝ), (noncentralDowlingPoly (2 : ℝ) 1 2).eval (1 * l) * Real.exp (-l) = 3 := by
    rw [← integral_noncentralDowlingPoly_mul_exp_neg 2 1 1 2, hF2]
  have hbound : |(1 : ℝ)| * (Real.exp ((2 : ℝ) * |(1 / 4 : ℝ)|) - 1) < 2 := by
    have habs : (2 : ℝ) * |(1 / 4 : ℝ)| = 1 / 2 := by norm_num
    rw [abs_one, one_mul, habs]
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hSeriesInt :=
    tsum_eval_noncentralTannyDowlingPoly_eq_integral_of_abs_lt (m := 2) zero_lt_two 1 hbound
  exact ⟨hF2, hInt, hbound, hSeriesInt⟩

end AnalyticEGF

end Papers.arxiv_2511_07462
