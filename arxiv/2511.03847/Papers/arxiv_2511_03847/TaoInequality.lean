module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Altizio, "Zeros of Stern polynomials in the complex plane", arXiv:2511.03847 (v1),
https://arxiv.org/abs/2511.03847. Original paper copyright (c) 2025 David Altizio, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2511_03847.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Trigonometric, Bernoulli, and Beenakker–Tao Inequalities

Sections 4.1 and 4.2 of David Altizio, *Zeros of Stern polynomials in the complex plane*
(`arXiv:2511.03847v1`), establishing elementary trigonometric and quadratic Bernoulli bounds,
Mitrinović's lower bound on finite geometric sums in $\{\mathrm{Re}(z) \ge 1\}$, monotonicity along
horizontal lines toward $\mathrm{Re}(w) = 1$, the explicit small-$n$ norm-squared polynomials
$P_n$, and the Beenakker–Tao inequality.

## Main declarations (in `namespace Papers.arxiv_2511_03847`)

* `Papers.arxiv_2511_03847.one_sub_two_mul_div_pi_le_cos`,
  `Papers.arxiv_2511_03847.sub_sq_div_pi_le_sin`,
  `Papers.arxiv_2511_03847.one_sub_div_pi_le_sin_div`,
  `Papers.arxiv_2511_03847.one_add_mul_add_quadratic_le_rpow`: elementary cosine, parabolic sine,
  and second-order Bernoulli bounds.
* `Papers.arxiv_2511_03847.norm_pow_pred_le_norm_sternGeom`,
  `Papers.arxiv_2511_03847.sternGeom_ne_zero_of_one_le_re`: Mitrinović's bound
  $|(z)_a| \ge |z|^{a-1}$ and nonvanishing of $(z)_a$ for $\mathrm{Re}(z) \ge 1$, $a \ge 1$.
* `Papers.arxiv_2511_03847.norm_sternGeom_eq_prod`,
  `Papers.arxiv_2511_03847.norm_sternGeom_le_of_re_le`,
  `Papers.arxiv_2511_03847.norm_sternGeom_one_add_im_le`: root-of-unity product formula and
  left-pushing inequality $|(x + iy)_n| \ge |(x_0 + iy)_n|$ for $1 \le x_0 \le x$.
* `Papers.arxiv_2511_03847.sternImLineSqPoly`,
  `Papers.arxiv_2511_03847.norm_sq_sternGeom_one_add_im_eq`,
  `Papers.arxiv_2511_03847.sternImLineSqPoly_eq_of_le_fourteen`,
  `Papers.arxiv_2511_03847.min_le_norm_sternGeom_one_add_im`: the polynomials $P_n$ satisfying
  $|(1 + it)_n|^2 = P_n(t^2)$, their explicit formulas for $1 \le n \le 14$, and the lower bound
  $|(1 + it)_n| \ge \min(n, 11/2)$.
* `Papers.arxiv_2511_03847.norm_exp_mul_I_sub_one`,
  `Papers.arxiv_2511_03847.norm_exp_mul_I_sub_one_of_sin_nonneg`,
  `Papers.arxiv_2511_03847.norm_exp_neg_pi_mul_I_sub_one_ne_two_mul_sin`,
  `Papers.arxiv_2511_03847.bernoulli_cos_bound_lt_at_three`,
  `Papers.arxiv_2511_03847.norm_exp_sub_one_le_norm_one_add_div_pow_sub_one`,
  `Papers.arxiv_2511_03847.two_mul_sin_div_two_le_norm_one_add_div_pow_sub_one`: the
  Beenakker–Tao inequality $|(1 + it/n)^n - 1| \ge |e^{it} - 1| = 2|\sin(t/2)|$ together with the
  erratum witness at $t = -\pi$ and the intermediate Bernoulli–cosine witness at $n = 3$, $t = 8/3$.

## Source correspondence

* `\label{eqn:cos-ineq}`,
  `\label{prop:ineq-bernoulli}`: `Papers.arxiv_2511_03847.one_sub_two_mul_div_pi_le_cos`,
  `Papers.arxiv_2511_03847.sub_sq_div_pi_le_sin`,
  `Papers.arxiv_2511_03847.one_sub_div_pi_le_sin_div`,
  `Papers.arxiv_2511_03847.one_add_mul_add_quadratic_le_rpow`.
* `\label{thm:mitrinovic}`: `Papers.arxiv_2511_03847.norm_pow_pred_le_norm_sternGeom`,
  `Papers.arxiv_2511_03847.sternGeom_ne_zero_of_one_le_re`.
* `\label{lemma:ineq-push-left}`: `Papers.arxiv_2511_03847.norm_sternGeom_eq_prod`,
  `Papers.arxiv_2511_03847.norm_sternGeom_le_of_re_le`,
  `Papers.arxiv_2511_03847.norm_sternGeom_one_add_im_le`.
* `\label{table:min-polys}`: `Papers.arxiv_2511_03847.sternImLineSqPoly`,
  `Papers.arxiv_2511_03847.norm_sq_sternGeom_one_add_im_eq`,
  `Papers.arxiv_2511_03847.sternImLineSqPoly_eq_of_le_fourteen`,
  `Papers.arxiv_2511_03847.min_le_norm_sternGeom_one_add_im`.
* `\label{thm:MO-ineq}`, `\label{eqn:tao-ineq}`:
  `Papers.arxiv_2511_03847.norm_exp_mul_I_sub_one`,
  `Papers.arxiv_2511_03847.norm_exp_mul_I_sub_one_of_sin_nonneg`,
  `Papers.arxiv_2511_03847.norm_exp_neg_pi_mul_I_sub_one_ne_two_mul_sin`,
  `Papers.arxiv_2511_03847.bernoulli_cos_bound_lt_at_three`,
  `Papers.arxiv_2511_03847.norm_exp_sub_one_le_norm_one_add_div_pow_sub_one`,
  `Papers.arxiv_2511_03847.two_mul_sin_div_two_le_norm_one_add_div_pow_sub_one`.

## Formalization Notes

* Section 4.2 (`arXiv:2511.03847v1`, line 534): the identity $|e^{it} - 1| = 2\sin(t/2)$ omits
  absolute value bars around $\sin(t/2)$; at $t = -\pi$, $|e^{-i\pi} - 1| = 2 \neq -2 =
  2\sin(-\pi/2)$ (`Papers.arxiv_2511_03847.norm_exp_neg_pi_mul_I_sub_one_ne_two_mul_sin`),
  whereas $|e^{it} - 1| = 2|\sin(t/2)|$ holds unconditionally
  (`Papers.arxiv_2511_03847.norm_exp_mul_I_sub_one`).
* Section 4.2 (`arXiv:2511.03847v1`, lines 594–598): in Step 3 of the proof, simplifying the
  intermediate inequality drops a factor of $n$ on $t^3 / (3n^2)$; at $n = 3$, $t = 8/3$, the
  intermediate lower bound fails (`Papers.arxiv_2511_03847.bernoulli_cos_bound_lt_at_three`). The
  argument holds verbatim for $n \ge 4$, while $n = 3$ holds directly from
  $|(1 + it/3)^3 - 1| \ge |t|$.
-/

@[expose] public section

namespace Papers.arxiv_2511_03847

/-! ### 1. Elementary trigonometric and Bernoulli inequalities -/

section Section41

/-- Jordan-type lower bound for cosine: $1 - \frac{2x}{\pi} \le \cos x$ on $[0, \pi / 2]$ and on
$[\pi, \infty)$. -/
theorem one_sub_two_mul_div_pi_le_cos {x : ℝ}
    (hx : x ∈ Set.Icc 0 (Real.pi / 2) ∨ Real.pi ≤ x) :
    1 - 2 * x / Real.pi ≤ Real.cos x := by
  rcases hx with ⟨hx0, hxpi⟩ | hxpi
  · have hsin := Real.mul_le_sin (x := Real.pi / 2 - x) (by linarith) (by linarith)
    rw [Real.sin_pi_div_two_sub] at hsin
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : 2 / Real.pi * (Real.pi / 2 - x) = 1 - 2 * x / Real.pi := by field_simp
    linarith
  · have hdiv : 2 ≤ 2 * x / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith)
    linarith [Real.neg_one_le_cos x]

private lemma deriv_sin_sub_parabola (t : ℝ) :
    deriv (fun u : ℝ ↦ Real.sin u - (u - u ^ 2 / Real.pi)) t =
      Real.cos t - (1 - 2 * t / Real.pi) := by
  have hd2 : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / Real.pi) (1 - 2 * t / Real.pi) t := by
    convert (hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).div_const Real.pi) using 1
    simp only [Nat.cast_ofNat]; ring
  rw [((Real.hasDerivAt_sin t).fun_sub hd2).deriv]

/-- Global parabolic lower bound for sine: $x - \frac{x^2}{\pi} \le \sin x$ for every real $x$. -/
theorem sub_sq_div_pi_le_sin (x : ℝ) : x - x ^ 2 / Real.pi ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t ↦ Real.sin t - (t - t ^ 2 / Real.pi)
  have hdiff : Differentiable ℝ f := by fun_prop
  have hhalf : ∀ y ∈ Set.Icc (0 : ℝ) (Real.pi / 2), y - y ^ 2 / Real.pi ≤ Real.sin y := by
    intro y hy
    have hmono : MonotoneOn f (Set.Icc 0 (Real.pi / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun t ht ↦ ?_
      rw [show deriv f t = Real.cos t - (1 - 2 * t / Real.pi) from deriv_sin_sub_parabola t]
      exact sub_nonneg.mpr (one_sub_two_mul_div_pi_le_cos (Or.inl (interior_subset ht)))
    have hf0 := hmono ⟨le_rfl, by positivity⟩ hy hy.1
    have hzero : f 0 = 0 := by simp [f]
    linarith [show f y = Real.sin y - (y - y ^ 2 / Real.pi) from rfl]
  rcases le_or_gt x 0 with hx0 | hx0
  · linarith [Real.le_sin hx0, show 0 ≤ x ^ 2 / Real.pi by positivity]
  · rcases le_or_gt x (Real.pi / 2) with hx1 | hx1
    · exact hhalf x ⟨hx0.le, hx1⟩
    · rcases le_or_gt x Real.pi with hx2 | hx2
      · have h := hhalf (Real.pi - x) ⟨by linarith, by linarith⟩
        rw [Real.sin_pi_sub] at h
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have heq : (Real.pi - x) - (Real.pi - x) ^ 2 / Real.pi = x - x ^ 2 / Real.pi := by
          field_simp; ring
        linarith
      · have hmono : MonotoneOn f (Set.Ici Real.pi) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici Real.pi) hdiff.continuous.continuousOn
            hdiff.differentiableOn fun t ht ↦ ?_
          rw [show deriv f t = Real.cos t - (1 - 2 * t / Real.pi) from deriv_sin_sub_parabola t]
          exact sub_nonneg.mpr (one_sub_two_mul_div_pi_le_cos (Or.inr (interior_subset ht)))
        have hfpi := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx2.le) hx2.le
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hfpi0 : f Real.pi = 0 := by
          simp only [f, Real.sin_pi, zero_sub]; field_simp; ring
        linarith [show f x = Real.sin x - (x - x ^ 2 / Real.pi) from rfl]

/-- Normalized sinc lower bound: $1 - \frac{x}{\pi} \le \frac{\sin x}{x}$ for all $x > 0$. -/
theorem one_sub_div_pi_le_sin_div {x : ℝ} (hx : 0 < x) :
    1 - x / Real.pi ≤ Real.sin x / x := by
  rw [le_div_iff₀ hx, show (1 - x / Real.pi) * x = x - x ^ 2 / Real.pi by ring]
  exact sub_sq_div_pi_le_sin x

/-- Second-order Bernoulli inequality: for $x \ge 0$ and real $r \ge 2$,
$1 + r x + \frac{r(r-1)}{2} x^2 \le (1 + x)^r$. -/
theorem one_add_mul_add_quadratic_le_rpow {x r : ℝ} (hx : 0 ≤ x) (hr : 2 ≤ r) :
    1 + r * x + r * (r - 1) / 2 * x ^ 2 ≤ (1 + x) ^ r := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ (r - 1) - (1 + (r - 1) * t)
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    have hcont : ContinuousOn g (Set.Ici 0) :=
      (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
        Or.inl (by linarith [Set.mem_Ici.mp ht])).sub (by fun_prop)
    have hdiff : DifferentiableOn ℝ g (interior (Set.Ici 0)) :=
      (DifferentiableOn.rpow_const (by fun_prop) fun t ht ↦
        Or.inl (by rw [interior_Ici] at ht; linarith [Set.mem_Ioi.mp ht])).sub (by fun_prop)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    have hpos : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ (r - 1)) ((r - 1) * (1 + t) ^ (r - 2)) t := by
      convert ((hasDerivAt_id' t).const_add 1).rpow_const (p := r - 1) (Or.inl hpos.ne') using 1
      ring_nf
    have hd2 : HasDerivAt (fun u : ℝ ↦ 1 + (r - 1) * u) (r - 1) t := by
      convert ((hasDerivAt_id' t).const_mul (r - 1)).const_add 1 using 1; ring
    rw [(hd1.fun_sub hd2).deriv]
    have hge1 : 1 ≤ (1 + t) ^ (r - 2) := Real.one_le_rpow (by linarith) (by linarith)
    nlinarith
  let f : ℝ → ℝ := fun t ↦ (1 + t) ^ r - (1 + r * t + r * (r - 1) / 2 * t ^ 2)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    have hcont : ContinuousOn f (Set.Ici 0) :=
      (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦
        Or.inl (by linarith [Set.mem_Ici.mp ht])).sub (by fun_prop)
    have hdiff : DifferentiableOn ℝ f (interior (Set.Ici 0)) :=
      (DifferentiableOn.rpow_const (by fun_prop) fun t ht ↦
        Or.inl (by rw [interior_Ici] at ht; linarith [Set.mem_Ioi.mp ht])).sub (by fun_prop)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    have hpos : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ r) (r * (1 + t) ^ (r - 1)) t := by
      convert ((hasDerivAt_id' t).const_add 1).rpow_const (p := r) (Or.inl hpos.ne') using 1
      ring_nf
    have hd2 : HasDerivAt (fun u : ℝ ↦ 1 + r * u + r * (r - 1) / 2 * u ^ 2)
        (r + r * (r - 1) * t) t := by
      have hsq : HasDerivAt (fun u : ℝ ↦ r * (r - 1) / 2 * u ^ 2) (r * (r - 1) * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (r * (r - 1) / 2) using 1; ring
      have hlin : HasDerivAt (fun u : ℝ ↦ 1 + r * u) r t := by
        convert ((hasDerivAt_id' t).const_mul r).const_add 1 using 1; ring
      exact hlin.fun_add hsq
    rw [(hd1.fun_sub hd2).deriv]
    have hg0 : 0 ≤ g t := by
      have h0 := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht0) ht0; simpa [g] using h0
    rw [show r * (1 + t) ^ (r - 1) - (r + r * (r - 1) * t) = r * g t by simp only [g]; ring]
    exact mul_nonneg (by linarith) hg0
  have hf0 := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hf_zero : f 0 = 0 := by simp [f]
  linarith [show f x = (1 + x) ^ r - (1 + r * x + r * (r - 1) / 2 * x ^ 2) from rfl]

end Section41

/-! ### 2. Mitrinović's inequality on $\{\mathrm{Re}(z) \ge 1\}$ -/

section Mitrinovic

private lemma sum_pow_sq_ge_of_nonneg (c : ℝ) (hc : 0 ≤ c) (a : ℕ) (ha : 2 ≤ a) :
    ((a : ℝ) - 1) ^ 2 * c ^ (a - 2) ≤ (∑ j ∈ Finset.range (a - 1), c ^ j) ^ 2 := by
  let s : ℝ := Real.sqrt c
  have hs2 : s ^ 2 = c := Real.sq_sqrt hc
  have hpair : ∀ j ∈ Finset.range (a - 1), 2 * s ^ (a - 2) ≤ c ^ j + c ^ (a - 2 - j) := by
    intro j hj
    have hj_le : j ≤ a - 2 := by have := Finset.mem_range.mp hj; omega
    have hsq : 0 ≤ (s ^ j - s ^ (a - 2 - j)) ^ 2 := sq_nonneg _
    have hid1 : (s ^ j) ^ 2 = c ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul, hs2]
    have hid2 : (s ^ (a - 2 - j)) ^ 2 = c ^ (a - 2 - j) := by
      rw [← pow_mul, mul_comm (a - 2 - j) 2, pow_mul, hs2]
    have hid3 : s ^ j * s ^ (a - 2 - j) = s ^ (a - 2) := by
      rw [← pow_add, Nat.add_sub_cancel' hj_le]
    nlinarith
  have hsum_refl :
      ∑ j ∈ Finset.range (a - 1), c ^ (a - 2 - j) = ∑ j ∈ Finset.range (a - 1), c ^ j := by
    have hrefl := Finset.sum_range_reflect (fun j ↦ c ^ j) (a - 1)
    have hid : ∀ j, a - 1 - 1 - j = a - 2 - j := fun j ↦ by omega
    simpa [hid] using hrefl
  have h2sum : 2 * ((a - 1 : ℕ) : ℝ) * s ^ (a - 2) ≤ 2 * ∑ j ∈ Finset.range (a - 1), c ^ j := by
    calc 2 * ((a - 1 : ℕ) : ℝ) * s ^ (a - 2)
        = ∑ j ∈ Finset.range (a - 1), (2 * s ^ (a - 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ Finset.range (a - 1), (c ^ j + c ^ (a - 2 - j)) := Finset.sum_le_sum hpair
      _ = 2 * ∑ j ∈ Finset.range (a - 1), c ^ j := by rw [Finset.sum_add_distrib, hsum_refl]; ring
  have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at h2sum
  have hlin : ((a : ℝ) - 1) * s ^ (a - 2) ≤ ∑ j ∈ Finset.range (a - 1), c ^ j := by linarith
  have ha1_nn : 0 ≤ (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hsq := pow_le_pow_left₀
    (mul_nonneg ha1_nn (pow_nonneg (Real.sqrt_nonneg c) (a - 2))) hlin 2
  calc ((a : ℝ) - 1) ^ 2 * c ^ (a - 2)
      = ((a : ℝ) - 1) ^ 2 * (s ^ 2) ^ (a - 2) := by rw [hs2]
    _ = (((a : ℝ) - 1) * s ^ (a - 2)) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm 2, pow_mul]
    _ ≤ (∑ j ∈ Finset.range (a - 1), c ^ j) ^ 2 := hsq

private lemma cos_sq_add_cos_pow_ge {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi / 2)
    {a : ℕ} (ha : 2 ≤ a) :
    2 * Real.cos θ ^ a * Real.cos (a * θ) ≤ Real.cos θ ^ 2 + Real.cos θ ^ (2 * a) := by
  set c := Real.cos θ
  have hcpos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
  rcases le_or_gt ((a : ℝ) * θ) (Real.pi / 2) with ha1 | ha1
  · have hle : Real.cos ((a : ℝ) * θ) ≤ c := by
      apply Real.strictAntiOn_cos.antitoneOn
      · exact ⟨hθ0, hθpi.le.trans (half_le_self Real.pi_pos.le)⟩
      · exact ⟨mul_nonneg (Nat.cast_nonneg a) hθ0, ha1.trans (half_le_self Real.pi_pos.le)⟩
      · have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
        nlinarith
    have hca : 0 ≤ c ^ a := pow_nonneg hcpos.le a
    have h1 : 2 * c ^ a * Real.cos ((a : ℝ) * θ) ≤ 2 * c ^ (a + 1) := by
      calc 2 * c ^ a * Real.cos ((a : ℝ) * θ) ≤ 2 * c ^ a * c := by gcongr
        _ = 2 * c ^ (a + 1) := by rw [pow_succ']; ring
    have hid : (c - c ^ a) ^ 2 = c ^ 2 + c ^ (2 * a) - 2 * c ^ (a + 1) := by
      have hp : c ^ (2 * a) = (c ^ a) ^ 2 := by rw [mul_comm, pow_mul]
      have hp2 : c * c ^ a = c ^ (a + 1) := by rw [pow_succ']
      linarith [show (c - c ^ a) ^ 2 = c ^ 2 - 2 * (c * c ^ a) + (c ^ a) ^ 2 by ring]
    linarith [sq_nonneg (c - c ^ a)]
  · rcases le_or_gt ((a : ℝ) * θ) (3 * Real.pi / 2) with ha2 | ha2
    · have hcos_le := Real.cos_nonpos_of_pi_div_two_le_of_le ha1.le (by linarith)
      have hprod := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * c ^ a) hcos_le
      linarith [show 0 ≤ c ^ 2 + c ^ (2 * a) by positivity]
    · have ha4 : 4 ≤ a := by
        by_contra hlt
        have ha3 : (a : ℝ) ≤ 3 := by exact_mod_cast (by omega : a ≤ 3)
        nlinarith [Real.pi_pos]
      have hc1 : c ≤ 1 := Real.cos_le_one θ
      have hθ_lo : 3 * Real.pi / (2 * a) < θ := (div_lt_iff₀ (by positivity)).mpr (by linarith)
      have ha4' : (4 : ℝ) ≤ a := by exact_mod_cast ha4
      have harg_le : 3 * Real.pi / (2 * a) ≤ Real.pi :=
        (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])
      have hc_le : c ≤ Real.cos (3 * Real.pi / (2 * a)) := by
        apply Real.strictAntiOn_cos.antitoneOn ⟨by positivity, harg_le⟩
          ⟨hθ0, hθpi.le.trans (half_le_self Real.pi_pos.le)⟩ hθ_lo.le
      have hsin_lb : 3 / (2 * (a : ℝ)) ≤ Real.sin (3 * Real.pi / (4 * a)) := by
        have h4a_le : 3 * Real.pi / (4 * (a : ℝ)) ≤ Real.pi / 2 :=
          (div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by nlinarith [Real.pi_pos])
        have hmul := Real.mul_le_sin (by positivity) h4a_le
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have heq : 2 / Real.pi * (3 * Real.pi / (4 * (a : ℝ))) = 3 / (2 * (a : ℝ)) := by
          field_simp; ring
        linarith
      have h1sub : 9 / (2 * (a : ℝ) ^ 2) ≤ 1 - c := by
        have hcos2 : Real.cos (3 * Real.pi / (2 * (a : ℝ))) =
            1 - 2 * Real.sin (3 * Real.pi / (4 * (a : ℝ))) ^ 2 := by
          rw [show 3 * Real.pi / (2 * (a : ℝ)) = 2 * (3 * Real.pi / (4 * (a : ℝ))) by ring,
            Real.cos_two_mul']
          linarith [Real.sin_sq_add_cos_sq (3 * Real.pi / (4 * (a : ℝ)))]
        have hsq := pow_le_pow_left₀ (by positivity) hsin_lb 2
        have heq : 2 * (3 / (2 * (a : ℝ))) ^ 2 = 9 / (2 * (a : ℝ) ^ 2) := by ring
        linarith
      have hprod_ge : (2 : ℝ) < (1 - c) * ((a : ℝ) - 1) ^ 2 := by
        have h81 : (2 : ℝ) < 9 / (2 * (a : ℝ) ^ 2) * ((a : ℝ) - 1) ^ 2 := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
          have hpoly : 9 * ((a : ℝ) - 1) ^ 2 - 4 * (a : ℝ) ^ 2 =
              5 * ((a : ℝ) - 4) ^ 2 + 22 * ((a : ℝ) - 4) + 17 := by ring
          nlinarith [sq_nonneg ((a : ℝ) - 4)]
        nlinarith [mul_le_mul_of_nonneg_right h1sub (sq_nonneg ((a : ℝ) - 1))]
      have hgeom : (1 - c) * ∑ j ∈ Finset.range (a - 1), c ^ j = 1 - c ^ (a - 1) := by
        have h := mul_geom_sum c (a - 1)
        linarith [show (c - 1) * ∑ j ∈ Finset.range (a - 1), c ^ j =
          -((1 - c) * ∑ j ∈ Finset.range (a - 1), c ^ j) by ring]
      have hsum_sq := sum_pow_sq_ge_of_nonneg c hcpos.le a ha
      have hid : 1 + c ^ (2 * a - 2) - 2 * c ^ (a - 2) =
          (1 - c) ^ 2 * (∑ j ∈ Finset.range (a - 1), c ^ j) ^ 2 - 2 * c ^ (a - 2) * (1 - c) := by
        have hp1 : (1 - c ^ (a - 1)) ^ 2 =
            (1 - c) ^ 2 * (∑ j ∈ Finset.range (a - 1), c ^ j) ^ 2 := by rw [← mul_pow, hgeom]
        have hp2 : c ^ (2 * a - 2) = (c ^ (a - 1)) ^ 2 := by
          rw [← pow_mul, show (a - 1) * 2 = 2 * a - 2 by omega]
        have hp3 : c ^ (a - 2) * c = c ^ (a - 1) := by
          rw [← pow_succ, show a - 2 + 1 = a - 1 by omega]
        linarith [show (1 - c ^ (a - 1)) ^ 2 = 1 - 2 * c ^ (a - 1) + (c ^ (a - 1)) ^ 2 by ring,
          show 2 * c ^ (a - 2) * (1 - c) = 2 * c ^ (a - 2) - 2 * (c ^ (a - 2) * c) by ring]
      have hinner : 0 ≤ 1 + c ^ (2 * a - 2) - 2 * c ^ (a - 2) := by
        rw [hid]
        have h1c_pos : 0 ≤ 1 - c := sub_nonneg.mpr hc1
        have hca2 : 0 ≤ c ^ (a - 2) := pow_nonneg hcpos.le _
        have hbr : 0 ≤ (1 - c) * (∑ j ∈ Finset.range (a - 1), c ^ j) ^ 2 - 2 * c ^ (a - 2) := by
          have hmul := mul_le_mul_of_nonneg_left hsum_sq h1c_pos
          have hmul2 : 2 * c ^ (a - 2) ≤ (1 - c) * (((a : ℝ) - 1) ^ 2 * c ^ (a - 2)) := by
            rw [show (1 - c) * (((a : ℝ) - 1) ^ 2 * c ^ (a - 2)) =
              ((1 - c) * ((a : ℝ) - 1) ^ 2) * c ^ (a - 2) by ring]
            exact mul_le_mul_of_nonneg_right hprod_ge.le hca2
          linarith
        nlinarith [mul_nonneg h1c_pos hbr]
      have hmul_c2 := mul_nonneg (sq_nonneg c) hinner
      have hp_a : c ^ 2 * c ^ (a - 2) = c ^ a := by rw [← pow_add, show 2 + (a - 2) = a by omega]
      have hp_2a : c ^ 2 * c ^ (2 * a - 2) = c ^ (2 * a) := by
        rw [← pow_add, show 2 + (2 * a - 2) = 2 * a by omega]
      have hcos_le1 : 2 * c ^ a * Real.cos ((a : ℝ) * θ) ≤ 2 * c ^ a := by
        have := Real.cos_le_one ((a : ℝ) * θ); nlinarith [pow_nonneg hcpos.le a]
      linarith

private lemma mitrinovic_radial_poly_nonneg {c cosA r : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hcosA : cosA ≤ 1) {a : ℕ} (ha : 2 ≤ a) (hcos : 2 * c ^ a * cosA ≤ c ^ 2 + c ^ (2 * a))
    (hrc : 1 ≤ r * c) :
    0 ≤ 2 * r ^ (2 * a - 1) * c - r ^ (2 * a - 2) - 2 * r ^ a * cosA + 1 := by
  let f : ℝ → ℝ := fun t ↦ 2 * t ^ (2 * a - 1) * c - t ^ (2 * a - 2) - 2 * t ^ a * cosA + 1
  have hr_ge : 1 / c ≤ r := (div_le_iff₀ hc0).mpr hrc
  have h1c_ge1 : 1 ≤ 1 / c := (le_div_iff₀ hc0).mpr (by linarith)
  have hf_mono : MonotoneOn f (Set.Ici (1 / c)) := by
    have hdiff : Differentiable ℝ f := by fun_prop
    refine monotoneOn_of_deriv_nonneg (convex_Ici (1 / c)) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht_ge : 1 ≤ t := h1c_ge1.trans (Set.mem_Ioi.mp ht).le
    have htc : 1 ≤ t * c := by
      have := mul_le_mul_of_nonneg_right (Set.mem_Ioi.mp ht).le hc0.le
      rwa [div_mul_cancel₀ _ hc0.ne'] at this
    have hd1 : HasDerivAt (fun u : ℝ ↦ 2 * u ^ (2 * a - 1) * c)
        (2 * (((2 * a - 1 : ℕ) : ℝ) * t ^ (2 * a - 2)) * c) t := by
      simpa [show 2 * a - 1 - 1 = 2 * a - 2 by omega] using
        ((hasDerivAt_pow (2 * a - 1) t).const_mul 2).mul_const c
    have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ (2 * a - 2))
        (((2 * a - 2 : ℕ) : ℝ) * t ^ (2 * a - 3)) t := by
      simpa [show 2 * a - 2 - 1 = 2 * a - 3 by omega] using hasDerivAt_pow (2 * a - 2) t
    have hd3 : HasDerivAt (fun u : ℝ ↦ 2 * u ^ a * cosA)
        (2 * ((a : ℝ) * t ^ (a - 1)) * cosA) t := by
      simpa using ((hasDerivAt_pow a t).const_mul 2).mul_const cosA
    have hd : HasDerivAt f (2 * (((2 * a - 1 : ℕ) : ℝ) * t ^ (2 * a - 2)) * c -
        ((2 * a - 2 : ℕ) : ℝ) * t ^ (2 * a - 3) - 2 * ((a : ℝ) * t ^ (a - 1)) * cosA) t :=
      ((hd1.sub hd2).sub hd3).add_const 1
    rw [hd.deriv]
    have hpow_t : t ^ (2 * a - 2) = t ^ (2 * a - 3) * t := by
      rw [← pow_succ, show 2 * a - 3 + 1 = 2 * a - 2 by omega]
    have hpow_ge : t ^ (a - 1) ≤ t ^ (2 * a - 3) := pow_le_pow_right₀ ht_ge (by omega)
    have h1 : 2 * (((2 * a - 1 : ℕ) : ℝ) * t ^ (2 * a - 2)) * c =
        (4 * (a : ℝ) - 2) * (t ^ (2 * a - 3) * (t * c)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hpow_t]; ring
    have h2 : ((2 * a - 2 : ℕ) : ℝ) * t ^ (2 * a - 3) = (2 * (a : ℝ) - 2) * t ^ (2 * a - 3) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    have h3 : (4 * (a : ℝ) - 2) * (t ^ (2 * a - 3) * 1) ≤
        (4 * (a : ℝ) - 2) * (t ^ (2 * a - 3) * (t * c)) := by
      gcongr; have ha2' : (2 : ℝ) ≤ a := by exact_mod_cast ha
      linarith
    have h4 : 2 * ((a : ℝ) * t ^ (a - 1)) * cosA ≤ 2 * (a : ℝ) * t ^ (2 * a - 3) := by
      have ht_nn : 0 ≤ t ^ (a - 1) := pow_nonneg (by linarith) _
      calc 2 * ((a : ℝ) * t ^ (a - 1)) * cosA ≤ 2 * ((a : ℝ) * t ^ (a - 1)) * 1 := by gcongr
        _ = 2 * (a : ℝ) * t ^ (a - 1) := by ring
        _ ≤ 2 * (a : ℝ) * t ^ (2 * a - 3) := by gcongr
    linarith
  have hf_le := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr_ge) hr_ge
  have hc2a : 0 < c ^ (2 * a) := pow_pos hc0 (2 * a); have hc_ne : c ≠ 0 := hc0.ne'
  have h1 : c ^ (2 * a) * (1 / c) ^ (2 * a - 1) * c = c ^ 2 := by
    rw [one_div, inv_pow, show c ^ (2 * a) = c ^ (2 * a - 1) * c by
      rw [← pow_succ, show 2 * a - 1 + 1 = 2 * a by omega]]; field_simp
  have h2 : c ^ (2 * a) * (1 / c) ^ (2 * a - 2) = c ^ 2 := by
    rw [one_div, inv_pow, show c ^ (2 * a) = c ^ (2 * a - 2) * c ^ 2 by
      rw [← pow_add, show 2 * a - 2 + 2 = 2 * a by omega]]; field_simp
  have h3 : c ^ (2 * a) * (1 / c) ^ a = c ^ a := by
    rw [one_div, inv_pow, show c ^ (2 * a) = c ^ a * c ^ a by
      rw [← pow_add, show a + a = 2 * a by omega]]; field_simp
  have hval : c ^ (2 * a) * f (1 / c) = c ^ 2 + c ^ (2 * a) - 2 * c ^ a * cosA := by
    simp only [f]; linear_combination 2 * h1 - h2 - 2 * cosA * h3
  exact (nonneg_of_mul_nonneg_right (by rw [hval]; linarith) hc2a).trans hf_le

/-- Mitrinović's inequality: for all $z \in \mathbb{C}$ with $\mathrm{Re}(z) \ge 1$ and $a \ge 1$,
$\|(z)_a\| \ge \|z\|^{a - 1}$. -/
theorem norm_pow_pred_le_norm_sternGeom {z : ℂ} (hz : 1 ≤ z.re) {a : ℕ} (ha : 1 ≤ a) :
    ‖z‖ ^ (a - 1) ≤ ‖sternGeom ℂ z a‖ := by
  wlog him : 0 ≤ z.im generalizing z
  · have h := this (z := starRingEnd ℂ z) (by simpa using hz) (by simpa using le_of_not_ge him)
    rw [← star_sternGeom] at h; simpa only [Complex.norm_conj] using h
  rcases eq_or_lt_of_le ha with rfl | ha2
  · simp
  have ha2' : 2 ≤ a := ha2
  by_cases hz1 : z = 1
  · subst hz1; simp only [norm_one, one_pow, sternGeom_one_left, Complex.norm_natCast]
    exact_mod_cast ha
  · rw [sternGeom_eq_div hz1, norm_div, le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz1))]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, ← pow_mul, mul_comm (a - 1) 2]
    set r := ‖z‖; set θ := Complex.arg z
    have hθ0 : 0 ≤ θ := Complex.arg_nonneg_iff.mpr him
    have hθpi : θ < Real.pi / 2 :=
      (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith)))).2
    have hpolar : z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    have hrc : r * Real.cos θ = z.re := Complex.norm_mul_cos_arg z
    have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθpi⟩
    have hnorm_sub_sq : ‖z - 1‖ ^ 2 = r ^ 2 - 2 * r * Real.cos θ + 1 := by
      have hsq_r : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
        have h := Complex.sq_norm z; rw [Complex.normSq_apply] at h; dsimp [r]; nlinarith
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      nlinarith
    have hpow_polar : z ^ a = (r ^ a : ℝ) * Complex.exp (((a * θ : ℝ) : ℂ) * Complex.I) := by
      rw [hpolar, mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
    have hnorm_pow_sub_sq : ‖z ^ a - 1‖ ^ 2 = r ^ (2 * a) - 2 * r ^ a * Real.cos (a * θ) + 1 := by
      have hre_pow : (z ^ a).re = r ^ a * Real.cos (a * θ) := by
        rw [hpow_polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
      have hsq_pow : (z ^ a).re ^ 2 + (z ^ a).im ^ 2 = r ^ (2 * a) := by
        have h := Complex.sq_norm (z ^ a)
        rw [Complex.normSq_apply, norm_pow, ← pow_mul, mul_comm a 2] at h; nlinarith
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      nlinarith
    have hpow_split : r ^ (2 * a - 2) * r ^ 2 = r ^ (2 * a) := by
      rw [← pow_add, show 2 * a - 2 + 2 = 2 * a by omega]
    have hpow_split1 : r ^ (2 * a - 2) * r = r ^ (2 * a - 1) := by
      rw [← pow_succ, show 2 * a - 2 + 1 = 2 * a - 1 by omega]
    have hdiff : ‖z ^ a - 1‖ ^ 2 - r ^ (2 * (a - 1)) * ‖z - 1‖ ^ 2 =
        2 * r ^ (2 * a - 1) * Real.cos θ - r ^ (2 * a - 2) -
          2 * r ^ a * Real.cos (a * θ) + 1 := by
      rw [hnorm_pow_sub_sq, hnorm_sub_sq, show 2 * (a - 1) = 2 * a - 2 by omega]
      linear_combination -hpow_split + 2 * Real.cos θ * hpow_split1
    have hrad := mitrinovic_radial_poly_nonneg (r := r) hc_pos (Real.cos_le_one θ)
      (Real.cos_le_one _) ha2' (cos_sq_add_cos_pow_ge hθ0 hθpi ha2') (by linarith)
    linarith

/-- For all $z \in \mathbb{C}$ with $\mathrm{Re}(z) \ge 1$ and $a \ge 1$, $(z)_a \neq 0$. -/
theorem sternGeom_ne_zero_of_one_le_re {z : ℂ} (hz : 1 ≤ z.re) {a : ℕ} (ha : 1 ≤ a) :
    sternGeom ℂ z a ≠ 0 := by
  have hnorm1 : 1 ≤ ‖z‖ := (hz.trans (le_abs_self z.re)).trans (Complex.abs_re_le_norm z)
  have hge := (one_le_pow₀ hnorm1).trans (norm_pow_pred_le_norm_sternGeom hz ha)
  exact norm_pos_iff.mp (by linarith)

end Mitrinovic

/-! ### 3. Pushing geometric sums left toward $\mathrm{Re}(w) = 1$ -/

section PushLeft

private lemma sub_one_mul_sternGeomPoly (n : ℕ) :
    (Polynomial.X - 1 : Polynomial ℂ) * sternGeomPoly ℂ n = Polynomial.X ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [sternGeomPoly_succ, mul_add, ih, sub_mul, one_mul, pow_succ']; abel

/-- Root-of-unity factorization of the modulus of a finite geometric sum: for $n \ge 1$,
$\|(z)_n\| = \prod_{j=1}^{n-1} \|z - e^{2\pi i j / n}\|$. -/
theorem norm_sternGeom_eq_prod (z : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ‖sternGeom ℂ z n‖ =
      ∏ j ∈ Finset.Ico 1 n, ‖z - Complex.exp (2 * Real.pi * j / n * Complex.I)‖ := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  have hprod : (Polynomial.X : Polynomial ℂ) ^ n - 1 =
      ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
    simpa [one_mul, map_one] using X_pow_sub_C_eq_prod hζ hn (one_pow n)
  have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0 : (0 : ℕ) ∉ Finset.Ico 1 n := by simp
  have hmul : (Polynomial.X - 1 : Polynomial ℂ) * sternGeomPoly ℂ n =
      (Polynomial.X - 1 : Polynomial ℂ) *
        ∏ j ∈ Finset.Ico 1 n, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
    rw [sub_one_mul_sternGeomPoly, hprod, hrange, Finset.prod_insert h0, pow_zero, map_one]
  have hpoly : sternGeomPoly ℂ n =
      ∏ j ∈ Finset.Ico 1 n, (Polynomial.X - Polynomial.C (ζ ^ j)) :=
    mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero 1) hmul
  have heval := congrArg (Polynomial.eval z) hpoly
  rw [eval_sternGeomPoly, Polynomial.eval_prod] at heval
  rw [heval, norm_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : ζ ^ j = Complex.exp (2 * Real.pi * j / n * Complex.I) := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp [hj]

/-- Horizontal monotonicity in the right half-plane $\mathrm{Re}(w) \ge 1$: if $n \ge 1$ and
$1 \le x_0 \le x$, then $\|(x_0 + iy)_n\| \le \|(x + iy)_n\|$. -/
theorem norm_sternGeom_le_of_re_le {n : ℕ} (hn : 1 ≤ n) {x x₀ y : ℝ}
    (hx₀ : 1 ≤ x₀) (hxx₀ : x₀ ≤ x) :
    ‖sternGeom ℂ (x₀ + y * Complex.I) n‖ ≤ ‖sternGeom ℂ (x + y * Complex.I) n‖ := by
  rw [norm_sternGeom_eq_prod _ hn, norm_sternGeom_eq_prod _ hn]
  gcongr with j _
  let w : ℂ := Complex.exp (2 * Real.pi * j / n * Complex.I)
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [show (2 * Real.pi * (j : ℂ) / (n : ℂ) * Complex.I) =
      ((2 * Real.pi * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hw_re : w.re ≤ 1 := (Complex.re_le_norm w).trans_eq hw_norm
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  have h1 : (x₀ + (y : ℂ) * Complex.I - w).re = x₀ - w.re := by simp
  have h2 : (x + (y : ℂ) * Complex.I - w).re = x - w.re := by simp
  have h3 : (x₀ + (y : ℂ) * Complex.I - w).im = y - w.im := by simp
  have h4 : (x + (y : ℂ) * Complex.I - w).im = y - w.im := by simp
  rw [h1, h2, h3, h4]
  nlinarith

/-- Specialization of horizontal monotonicity to $\mathrm{Re}(w) = 1$: if $n \ge 1$ and
$\mathrm{Re}(z) \ge 1$, then $\|(1 + i\,\mathrm{Im}(z))_n\| \le \|(z)_n\|$. -/
theorem norm_sternGeom_one_add_im_le {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : 1 ≤ z.re) :
    ‖sternGeom ℂ (1 + z.im * Complex.I) n‖ ≤ ‖sternGeom ℂ z n‖ := by
  have h := norm_sternGeom_le_of_re_le hn (y := z.im) le_rfl hz
  simpa [Complex.re_add_im z] using h

end PushLeft

/-! ### 4. Norm-squared polynomials on $\mathrm{Re}(w) = 1$ and small-$n$ bounds -/

section Table2

/-- The polynomial $P_n(x)$ satisfying $|(1 + it)_n|^2 = P_n(t^2)$ for every $n \in \mathbb{N}$
and $t \in \mathbb{R}$. -/
def sternImLineSqPoly (n : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) * x ^ (k - 1)) -
    2 * ∑ j ∈ Finset.Ico 1 (n / 2 + 1), (-1 : ℝ) ^ j * (Nat.choose n (2 * j) : ℝ) * x ^ (j - 1)

theorem sternImLineSqPoly_def (n : ℕ) (x : ℝ) :
    sternImLineSqPoly n x =
      (∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) * x ^ (k - 1)) -
        2 * ∑ j ∈ Finset.Ico 1 (n / 2 + 1),
          (-1 : ℝ) ^ j * (Nat.choose n (2 * j) : ℝ) * x ^ (j - 1) := rfl

@[simp, grind =]
theorem sternImLineSqPoly_zero (x : ℝ) : sternImLineSqPoly 0 x = 0 := by
  simp [sternImLineSqPoly_def]

private lemma re_one_add_mul_I_pow (n : ℕ) (t : ℝ) :
    ((1 + (t : ℂ) * Complex.I) ^ n).re =
      ∑ j ∈ Finset.range (n / 2 + 1), (-1 : ℝ) ^ j * (Nat.choose n (2 * j) : ℝ) * (t ^ 2) ^ j := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, Complex.re_sum, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero]
  have hI : ∀ k : ℕ, (((t : ℂ) * Complex.I) ^ k).re =
      if k % 2 = 0 then (-1 : ℝ) ^ (k / 2) * t ^ k else 0 := by
    intro k
    rw [mul_pow]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hmod : (2 * m) % 2 = 0 := by omega
      have hdiv : (2 * m) / 2 = m := by omega
      simp only [hmod, ↓reduceIte, hdiv]
      rw [pow_mul Complex.I 2 m, Complex.I_sq, ← Complex.ofReal_pow, ← Complex.ofReal_one,
        ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
        mul_comm]
    · have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte]
      rw [pow_add Complex.I (2 * m) 1, pow_one, pow_mul Complex.I 2 m, Complex.I_sq]
      have hzero : (t : ℂ) ^ (2 * m + 1) * ((-1 : ℂ) ^ m * Complex.I) =
          ((t ^ (2 * m + 1) * (-1) ^ m : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hzero]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  simp_rw [hI, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun k ↦ k / 2) (fun j ↦ 2 * j) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk; rw [Finset.mem_range]; omega
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · intro k hk; rw [Finset.mem_filter] at hk; omega
  · intro j _; omega
  · intro k hk
    rw [Finset.mem_filter] at hk
    have hk2 : 2 * (k / 2) = k := by omega
    conv_lhs => rw [← hk2]
    rw [pow_mul, hk2]
    ring

/-- Identity $\|(1 + it)_n\|^2 = P_n(t^2)$ for all $n \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem norm_sq_sternGeom_one_add_im_eq (n : ℕ) (t : ℝ) :
    ‖sternGeom ℂ (1 + t * Complex.I) n‖ ^ 2 = sternImLineSqPoly n (t ^ 2) := by
  by_cases ht : t = 0
  · subst ht
    simp only [Complex.ofReal_zero, zero_mul, add_zero, sternGeom_one_left, Complex.norm_natCast,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sternImLineSqPoly_def]
    rcases n with _ | _ | m
    · simp
    · simp
    · have h1 : ∑ k ∈ Finset.Ico 1 (m + 1 + 1 + 1),
          (Nat.choose (m + 1 + 1) k : ℝ) * (0 : ℝ) ^ (k - 1) = (m + 2 : ℝ) := by
        rw [Finset.sum_eq_single 1]
        · simp; norm_cast
        · intro k hk _; have := (Finset.mem_Ico.mp hk).1; simp [zero_pow (by omega : k - 1 ≠ 0)]
        · intro h; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) h
      have h2 : ∑ j ∈ Finset.Ico 1 ((m + 1 + 1) / 2 + 1),
          (-1 : ℝ) ^ j * (Nat.choose (m + 1 + 1) (2 * j) : ℝ) * (0 : ℝ) ^ (j - 1) =
          -(Nat.choose (m + 2) 2 : ℝ) := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro j hj _; have := (Finset.mem_Ico.mp hj).1; simp [zero_pow (by omega : j - 1 ≠ 0)]
        · intro h; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) h
      have hch : 2 * (Nat.choose (m + 2) 2 : ℝ) = (m + 2 : ℝ) * (m + 1 : ℝ) := by
        norm_cast
        have hdvd : 2 ∣ (m + 2) * (m + 2 - 1) := (Nat.even_mul_pred_self (m + 2)).two_dvd
        have hmul : 2 * Nat.choose (m + 2) 2 = (m + 2) * (m + 2 - 1) := by
          rw [Nat.choose_two_right (m + 2), Nat.mul_div_cancel' hdvd]
        rw [hmul, show m + 2 - 1 = m + 1 by omega]
      rw [h1, h2]; push_cast; linarith
  · have hne1 : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h ↦
      ht (by simpa using congrArg Complex.im h)
    rw [sternGeom_eq_div hne1, norm_div]
    have hden : ‖(1 : ℂ) + (t : ℂ) * Complex.I - 1‖ = |t| := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs]
    rw [div_pow, hden, sq_abs, div_eq_iff (pow_ne_zero 2 ht)]
    set w : ℂ := 1 + (t : ℂ) * Complex.I
    have hnorm_w : ‖w‖ ^ 2 = 1 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [w]; ring
    have hnum : ‖w ^ n - 1‖ ^ 2 = (1 + t ^ 2) ^ n - 2 * (w ^ n).re + 1 := by
      have hnorm_wn : (w ^ n).re ^ 2 + (w ^ n).im ^ 2 = (1 + t ^ 2) ^ n := by
        have h := Complex.sq_norm (w ^ n)
        rw [Complex.normSq_apply, norm_pow, ← pow_mul, mul_comm n 2, pow_mul, hnorm_w] at h
        nlinarith
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
      nlinarith
    have hbin : (1 + t ^ 2) ^ n =
        1 + t ^ 2 * ∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) * (t ^ 2) ^ (k - 1) := by
      rw [add_comm 1 (t ^ 2), add_pow, Finset.sum_range_succ', pow_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one, one_pow]
      simp only [one_pow, mul_one]
      have hsum : ∑ k ∈ Finset.range n, (t ^ 2) ^ (k + 1) * (Nat.choose n (k + 1) : ℝ) =
          t ^ 2 * ∑ k ∈ Finset.Ico 1 (n + 1), (Nat.choose n k : ℝ) * (t ^ 2) ^ (k - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun k ↦ k + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico]; exact ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        · intro k _; omega
        · intro k hk; rw [Finset.mem_Ico] at hk; omega
        · intro k _; simp only [Nat.add_sub_cancel]; rw [pow_succ']; ring
      linarith
    have hre : (w ^ n).re = 1 + t ^ 2 * ∑ j ∈ Finset.Ico 1 (n / 2 + 1),
        (-1 : ℝ) ^ j * (Nat.choose n (2 * j) : ℝ) * (t ^ 2) ^ (j - 1) := by
      rw [re_one_add_mul_I_pow, Finset.sum_range_succ']
      simp only [pow_zero, mul_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hsum : ∑ j ∈ Finset.range (n / 2),
          (-1 : ℝ) ^ (j + 1) * (Nat.choose n (2 * (j + 1)) : ℝ) * (t ^ 2) ^ (j + 1) =
          t ^ 2 * ∑ j ∈ Finset.Ico 1 (n / 2 + 1),
            (-1 : ℝ) ^ j * (Nat.choose n (2 * j) : ℝ) * (t ^ 2) ^ (j - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun j ↦ j + 1) (fun j ↦ j - 1) ?_ ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico]; exact ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
        · intro j _; omega
        · intro j hj; rw [Finset.mem_Ico] at hj; omega
        · intro j _; simp only [Nat.add_sub_cancel]; rw [pow_succ' (t ^ 2) j]; ring
      linarith
    rw [hnum, hbin, hre, sternImLineSqPoly_def]
    ring

private lemma quad_nonneg_of_disc_nonpos {a b c x : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 4 * a * c) :
    0 ≤ a * x ^ 2 + b * x + c := by
  have hsq : 0 ≤ (2 * a * x + b) ^ 2 := sq_nonneg _; nlinarith

private lemma quartic_nonneg_of_split {a b c d e p q r2 r1 r0 x : ℝ}
    (ha : 0 < a) (hr2 : 0 < r2) (hdisc : r1 ^ 2 ≤ 4 * r2 * r0)
    (hid : a * x ^ 4 + b * x ^ 3 + c * x ^ 2 + d * x + e =
      a * (x ^ 2 + p * x + q) ^ 2 + (r2 * x ^ 2 + r1 * x + r0)) :
    0 ≤ a * x ^ 4 + b * x ^ 3 + c * x ^ 2 + d * x + e := by
  rw [hid]
  linarith [quad_nonneg_of_disc_nonpos hr2 hdisc (x := x),
    mul_nonneg ha.le (sq_nonneg (x ^ 2 + p * x + q))]

private lemma sternImLineSqPoly_sum_expand (n : ℕ) (x : ℝ) :
    sternImLineSqPoly n x =
      (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℝ) * x ^ k) -
        2 * ∑ j ∈ Finset.range (n / 2),
          (-1 : ℝ) ^ (j + 1) * (Nat.choose n (2 * (j + 1)) : ℝ) * x ^ j := by
  rw [sternImLineSqPoly_def]
  congr 1
  · rw [← Finset.sum_Ico_add' (fun k ↦ (Nat.choose n k : ℝ) * x ^ (k - 1)) 0 n 1]; simp
  · congr 1
    rw [← Finset.sum_Ico_add'
      (fun j ↦ (-1 : ℝ) ^ j * (Nat.choose n (2 * j) : ℝ) * x ^ (j - 1)) 0 (n / 2) 1]; simp

/-- Explicit formulas for the norm-squared polynomials $P_n(x)$ for $1 \le n \le 14$. -/
theorem sternImLineSqPoly_eq_of_le_fourteen {n : ℕ} (hn1 : 1 ≤ n) (hn14 : n ≤ 14) (x : ℝ) :
    sternImLineSqPoly n x =
      if n = 1 then 1
      else if n = 2 then x + 4
      else if n = 3 then x ^ 2 + 3 * x + 9
      else if n = 4 then x ^ 3 + 4 * x ^ 2 + 4 * x + 16
      else if n = 5 then x ^ 4 + 5 * x ^ 3 + 10 * x ^ 2 + 25
      else if n = 6 then x ^ 5 + 6 * x ^ 4 + 15 * x ^ 3 + 22 * x ^ 2 - 15 * x + 36
      else if n = 7 then x ^ 6 + 7 * x ^ 5 + 21 * x ^ 4 + 35 * x ^ 3 + 49 * x ^ 2 - 49 * x + 49
      else if n = 8 then
        x ^ 7 + 8 * x ^ 6 + 28 * x ^ 5 + 56 * x ^ 4 + 68 * x ^ 3 + 112 * x ^ 2 - 112 * x + 64
      else if n = 9 then
        x ^ 8 + 9 * x ^ 7 + 36 * x ^ 6 + 84 * x ^ 5 + 126 * x ^ 4 + 108 * x ^ 3 +
          252 * x ^ 2 - 216 * x + 81
      else if n = 10 then
        x ^ 9 + 10 * x ^ 8 + 45 * x ^ 7 + 120 * x ^ 6 + 210 * x ^ 5 + 254 * x ^ 4 +
          120 * x ^ 3 + 540 * x ^ 2 - 375 * x + 100
      else if n = 11 then
        x ^ 10 + 11 * x ^ 9 + 55 * x ^ 8 + 165 * x ^ 7 + 330 * x ^ 6 + 462 * x ^ 5 +
          484 * x ^ 4 + 1089 * x ^ 2 - 605 * x + 121
      else if n = 12 then
        x ^ 11 + 12 * x ^ 10 + 66 * x ^ 9 + 220 * x ^ 8 + 495 * x ^ 7 + 792 * x ^ 6 +
          922 * x ^ 5 + 924 * x ^ 4 - 495 * x ^ 3 + 2068 * x ^ 2 - 924 * x + 144
      else if n = 13 then
        x ^ 12 + 13 * x ^ 11 + 78 * x ^ 10 + 286 * x ^ 9 + 715 * x ^ 8 + 1287 * x ^ 7 +
          1716 * x ^ 6 + 1690 * x ^ 5 + 1859 * x ^ 4 - 1859 * x ^ 3 + 3718 * x ^ 2 -
          1352 * x + 169
      else
        x ^ 13 + 14 * x ^ 12 + 91 * x ^ 11 + 364 * x ^ 10 + 1001 * x ^ 9 + 2002 * x ^ 8 +
          3003 * x ^ 7 + 3434 * x ^ 6 + 2821 * x ^ 5 + 4004 * x ^ 4 - 5005 * x ^ 3 +
          6370 * x ^ 2 - 1911 * x + 196 := by
  interval_cases n <;>
    (rw [sternImLineSqPoly_sum_expand];
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceDiv];
      norm_num [Nat.choose]) <;>
    ring

/-- Lower bound along $\mathrm{Re}(w) = 1$ for $1 \le n \le 14$:
$\min(n, 11/2) \le \|(1 + it)_n\|$. -/
theorem min_le_norm_sternGeom_one_add_im {n : ℕ} (hn1 : 1 ≤ n) (hn14 : n ≤ 14) (t : ℝ) :
    min (n : ℝ) (11 / 2) ≤ ‖sternGeom ℂ (1 + t * Complex.I) n‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_sternGeom_one_add_im_eq, sternImLineSqPoly_eq_of_le_fourteen hn1 hn14]
  set x : ℝ := t ^ 2; have hx : 0 ≤ x := sq_nonneg t
  interval_cases n <;> simp only [Nat.reduceEqDiff, ↓reduceIte]
  · norm_num
  · rw [min_eq_left (by norm_num)]; norm_num; linarith
  · rw [min_eq_left (by norm_num)]; norm_num; nlinarith
  · rw [min_eq_left (by norm_num)]; norm_num; positivity
  · rw [min_eq_left (by norm_num)]; norm_num; positivity
  · rw [min_eq_right (by norm_num)]
    linarith [quad_nonneg_of_disc_nonpos (a := 22) (b := -15) (c := 23 / 4) (x := x)
      (by norm_num) (by norm_num), show 0 ≤ x ^ 5 + 6 * x ^ 4 + 15 * x ^ 3 by positivity]
  · rw [min_eq_right (by norm_num)]
    linarith [quad_nonneg_of_disc_nonpos (a := 49) (b := -49) (c := 75 / 4) (x := x)
      (by norm_num) (by norm_num),
      show 0 ≤ x ^ 6 + 7 * x ^ 5 + 21 * x ^ 4 + 35 * x ^ 3 by positivity]
  · rw [min_eq_right (by norm_num)]
    linarith [quad_nonneg_of_disc_nonpos (a := 112) (b := -112) (c := 135 / 4) (x := x)
      (by norm_num) (by norm_num),
      show 0 ≤ x ^ 7 + 8 * x ^ 6 + 28 * x ^ 5 + 56 * x ^ 4 + 68 * x ^ 3 by positivity]
  · rw [min_eq_right (by norm_num)]
    linarith [quad_nonneg_of_disc_nonpos (a := 252) (b := -216) (c := 203 / 4) (x := x)
      (by norm_num) (by norm_num),
      show 0 ≤ x ^ 8 + 9 * x ^ 7 + 36 * x ^ 6 + 84 * x ^ 5 + 126 * x ^ 4 + 108 * x ^ 3 by
        positivity]
  · rw [min_eq_right (by norm_num)]
    linarith [quad_nonneg_of_disc_nonpos (a := 540) (b := -375) (c := 279 / 4) (x := x)
      (by norm_num) (by norm_num),
      show 0 ≤ x ^ 9 + 10 * x ^ 8 + 45 * x ^ 7 + 120 * x ^ 6 + 210 * x ^ 5 +
        254 * x ^ 4 + 120 * x ^ 3 by positivity]
  · rw [min_eq_right (by norm_num)]
    linarith [quad_nonneg_of_disc_nonpos (a := 1089) (b := -605) (c := 363 / 4) (x := x)
      (by norm_num) (by norm_num),
      show 0 ≤ x ^ 10 + 11 * x ^ 9 + 55 * x ^ 8 + 165 * x ^ 7 + 330 * x ^ 6 +
        462 * x ^ 5 + 484 * x ^ 4 by positivity]
  · rw [min_eq_right (by norm_num)]
    linarith [quartic_nonneg_of_split (a := 924) (b := -495) (c := 2068) (d := -924)
      (e := 455 / 4) (p := -15 / 56) (q := 0) (r2 := 224191 / 112) (r1 := -924)
      (r0 := 455 / 4) (x := x) (by norm_num) (by norm_num) (by norm_num) (by ring),
      show 0 ≤ x ^ 11 + 12 * x ^ 10 + 66 * x ^ 9 + 220 * x ^ 8 + 495 * x ^ 7 +
        792 * x ^ 6 + 922 * x ^ 5 by positivity]
  · rw [min_eq_right (by norm_num)]
    linarith [quartic_nonneg_of_split (a := 1859) (b := -1859) (c := 3718) (d := -1352)
      (e := 555 / 4) (p := -1 / 2) (q := 1 / 16) (r2 := 24167 / 8) (r1 := -19773 / 16)
      (r0 := 33661 / 256) (x := x) (by norm_num) (by norm_num) (by norm_num) (by ring),
      show 0 ≤ x ^ 12 + 13 * x ^ 11 + 78 * x ^ 10 + 286 * x ^ 9 + 715 * x ^ 8 +
        1287 * x ^ 7 + 1716 * x ^ 6 + 1690 * x ^ 5 by positivity]
  · rw [min_eq_right (by norm_num)]
    linarith [quartic_nonneg_of_split (a := 4004) (b := -5005) (c := 6370) (d := -1911)
      (e := 663 / 4) (p := -5 / 8) (q := 1 / 16) (r2 := 68887 / 16) (r1 := -25571 / 16)
      (r0 := 9607 / 64) (x := x) (by norm_num) (by norm_num) (by norm_num) (by ring),
      show 0 ≤ x ^ 13 + 14 * x ^ 12 + 91 * x ^ 11 + 364 * x ^ 10 + 1001 * x ^ 9 +
        2002 * x ^ 8 + 3003 * x ^ 7 + 3434 * x ^ 6 + 2821 * x ^ 5 by positivity]

end Table2

/-! ### 5. The Beenakker–Tao inequality -/

section BeenakkerTao

/-- Exact norm formula $|e^{it} - 1| = 2 |\sin(t / 2)|$ for every real $t$. -/
theorem norm_exp_mul_I_sub_one (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
  rw [mul_comm (t : ℂ) Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos zero_lt_two]

/-- When $\sin(t / 2) \ge 0$, $|e^{it} - 1| = 2 \sin(t / 2)$. -/
theorem norm_exp_mul_I_sub_one_of_sin_nonneg {t : ℝ} (ht : 0 ≤ Real.sin (t / 2)) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * Real.sin (t / 2) := by
  rw [norm_exp_mul_I_sub_one, abs_of_nonneg ht]

/-- Counterexample witnessing the necessity of absolute-value bars in $|e^{it} - 1| =
2|\sin(t/2)|$: at $t = -\pi$, $|e^{-i\pi} - 1| = 2 \neq -2 = 2\sin(-\pi/2)$. -/
theorem norm_exp_neg_pi_mul_I_sub_one_ne_two_mul_sin :
    ‖Complex.exp ((-Real.pi : ℂ) * Complex.I) - 1‖ ≠ 2 * Real.sin (-Real.pi / 2) := by
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
    show (-1 : ℂ) - 1 = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
    neg_div, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

/-- Counterexample witnessing that the intermediate Bernoulli–cosine lower bound
$2(n/2)(t^2/n^2)(1 - t^3/(3n^2)) \ge 2t^3/(3n^2)$ fails at $n = 3$, $t = 8/3$. -/
theorem bernoulli_cos_bound_lt_at_three :
    2 * (3 / 2 : ℝ) * ((8 / 3 : ℝ) ^ 2 / 3 ^ 2) * (1 - (8 / 3 : ℝ) ^ 3 / (3 * 3 ^ 2)) <
      2 * (8 / 3 : ℝ) ^ 3 / (3 * 3 ^ 2) := by
  norm_num

private lemma sub_cube_div_three_le_arctan {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ Real.arctan x := by
  let h : ℝ → ℝ := fun u ↦ Real.arctan u - (u - u ^ 3 / 3)
  have hdiff : Differentiable ℝ h := Real.differentiable_arctan.sub (by fun_prop)
  have hmono : MonotoneOn h (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun u _ ↦ ?_
    have hd2 : HasDerivAt (fun v : ℝ ↦ v - v ^ 3 / 3) (1 - u ^ 2) u := by
      convert (hasDerivAt_id' u).fun_sub ((hasDerivAt_pow 3 u).div_const 3) using 1
      simp only [Nat.cast_ofNat]; ring
    rw [((Real.hasDerivAt_arctan u).fun_sub hd2).deriv]
    have hden : 0 < 1 + u ^ 2 := by positivity
    rw [show 1 / (1 + u ^ 2) - (1 - u ^ 2) = u ^ 4 / (1 + u ^ 2) by field_simp; ring]
    positivity
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hz : h 0 = 0 := by simp [h]
  linarith [show h x = Real.arctan x - (x - x ^ 3 / 3) from rfl]

private lemma beenakker_tao_small_n (t : ℝ) {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ ‖(1 + (t : ℂ) * Complex.I / n) ^ n - 1‖ := by
  have hexp : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
    rw [norm_exp_mul_I_sub_one]
    have hsin := Real.abs_sin_le_abs (x := t / 2)
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num] at hsin
    linarith
  refine hexp.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [sq_abs]
  interval_cases n
  · simp
  · have hI2 : Complex.I ^ 2 + 1 = 0 := by simp
    have hid : (1 + (t : ℂ) * Complex.I / 2) ^ 2 - 1 =
        ((-(t ^ 2 / 4) : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      push_cast; linear_combination (t ^ 2 / 4 : ℂ) * hI2
    rw [Nat.cast_ofNat, hid, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    nlinarith [sq_nonneg (t ^ 2 / 4)]
  · have hI2 : Complex.I ^ 2 + 1 = 0 := by simp
    have hI3 : Complex.I ^ 3 + Complex.I = 0 := by rw [pow_succ, Complex.I_sq]; ring
    have hid : (1 + (t : ℂ) * Complex.I / 3) ^ 3 - 1 =
        ((-(t ^ 2 / 3) : ℝ) : ℂ) + ((t - t ^ 3 / 27 : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination (t ^ 2 / 3 : ℂ) * hI2 + (t ^ 3 / 27 : ℂ) * hI3
    rw [Nat.cast_ofNat, hid, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    nlinarith [sq_nonneg (t ^ 3 / 27), sq_nonneg t]

private lemma cos_sub_cos_le_mul_sin {t ε : ℝ} (hε0 : 0 ≤ ε) (hεt : ε ≤ t)
    (htpi : t ≤ Real.pi / 2) : Real.cos (t - ε) - Real.cos t ≤ ε * Real.sin t := by
  let φ : ℝ → ℝ := fun x ↦ Real.cos x + x * Real.sin t
  have hdiff : Differentiable ℝ φ := by fun_prop
  have hmono : MonotoneOn φ (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun x hx ↦ ?_
    have hx' := Set.mem_Icc.mp (interior_subset hx)
    have hd2 : HasDerivAt (fun u : ℝ ↦ u * Real.sin t) (Real.sin t) x := by
      simpa using (hasDerivAt_id' x).mul_const (Real.sin t)
    rw [((Real.hasDerivAt_cos x).fun_add hd2).deriv]
    have hsin_le : Real.sin x ≤ Real.sin t :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, hx'.1], hx'.2.trans htpi⟩
        ⟨by linarith [Real.pi_pos, hε0, hεt], htpi⟩ hx'.2
    linarith
  have hle := hmono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : t - ε ≤ t)
  dsimp [φ] at hle
  linarith

private lemma half_mul_sin_le_one_sub_cos {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi / 2) :
    t / 2 * Real.sin t ≤ 1 - Real.cos t := by
  have ht2_0 : 0 ≤ t / 2 := by linarith
  have ht2_lt : t / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
  have htan := Real.le_tan ht2_0 ht2_lt
  have hcos_pos : 0 < Real.cos (t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht2_lt⟩
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos_pos] at htan
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi ht2_0 (by linarith [Real.pi_pos])
  have hmul := mul_le_mul_of_nonneg_left htan hsin_nn
  have hsin2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    have := Real.sin_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at this
  have hcos2 : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul' (t / 2); rw [show 2 * (t / 2) = t by ring] at this
    linarith [Real.sin_sq_add_cos_sq (t / 2)]
  rw [hsin2, hcos2]
  nlinarith

private lemma beenakker_tao_polar {t : ℝ} {n : ℕ} (hn : 4 ≤ n) :
    ‖(1 + (t : ℂ) * Complex.I / n) ^ n - 1‖ ^ 2 =
      ((1 + t ^ 2 / (n : ℝ) ^ 2) ^ ((n : ℝ) / 2)) ^ 2 -
        2 * ((1 + t ^ 2 / (n : ℝ) ^ 2) ^ ((n : ℝ) / 2)) *
          Real.cos ((n : ℝ) * Real.arctan (t / n)) + 1 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  set r : ℝ := (1 + t ^ 2 / (n : ℝ) ^ 2) ^ ((n : ℝ) / 2)
  set θ : ℝ := (n : ℝ) * Real.arctan (t / n)
  have hpolar1 : 1 + (t : ℂ) * Complex.I / n =
      (Real.sqrt (1 + (t / n) ^ 2) : ℂ) * Complex.exp ((Real.arctan (t / n) : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, Real.cos_arctan, Real.sin_arctan,
      show (t : ℂ) * Complex.I / (n : ℂ) = ((t / (n : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    have hsqrt_pos : Real.sqrt (1 + (t / n) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add, zero_mul, sub_zero]
      field_simp
    · simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, add_zero, Complex.add_re,
        Complex.mul_re, sub_self, zero_mul]
      field_simp
  have hsqrt_pow : (Real.sqrt (1 + (t / n) ^ 2)) ^ n = r := by
    have hpos : 0 ≤ 1 + (t / n) ^ 2 := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
    congr 1 <;> ring
  have hpolar : (1 + (t : ℂ) * Complex.I / n) ^ n =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [hpolar1, mul_pow, ← Complex.ofReal_pow, hsqrt_pow, ← Complex.exp_nat_mul]
    congr 2; dsimp [θ]; push_cast; ring
  have hre : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
  have him : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
  rw [hpolar, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, hre, him]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma beenakker_tao_r_ub {t : ℝ} (ht : 0 ≤ t) (ht3 : t ≤ Real.pi / 2) {n : ℕ}
    (hn : 4 ≤ n) : (1 + t ^ 2 / (n : ℝ) ^ 2) ^ ((n : ℝ) / 2) ≤ 3 / 4 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 + t ^ 2 / (n : ℝ) ^ 2 ≤ 1 + (Real.pi / 2) ^ 2 / (n : ℝ) ^ 2 := by
    have ht_sq := pow_le_pow_left₀ ht ht3 2; gcongr
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ (n : ℝ) / 2)
  have h3 : 1 + (Real.pi / 2) ^ 2 / (n : ℝ) ^ 2 ≤ Real.exp ((Real.pi / 2) ^ 2 / (n : ℝ) ^ 2) := by
    linarith [Real.add_one_le_exp ((Real.pi / 2) ^ 2 / (n : ℝ) ^ 2)]
  have h4 := Real.rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ (n : ℝ) / 2)
  have h5 : (Real.exp ((Real.pi / 2) ^ 2 / (n : ℝ) ^ 2)) ^ ((n : ℝ) / 2) =
      Real.exp (Real.pi ^ 2 / (8 * (n : ℝ))) := by
    rw [← Real.exp_mul]; congr 1; field_simp; ring
  have h6 : Real.pi ^ 2 / (8 * (n : ℝ)) ≤ 1 / 2 := by
    have hpi2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h7 : Real.exp (1 / 2) < 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp1 : Real.exp 1 < 4 := Real.exp_one_lt_three.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  have h8 : Real.exp (Real.pi ^ 2 / (8 * (n : ℝ))) ≤ 2 := (Real.exp_le_exp.mpr h6).trans h7.le
  exact (h2.trans (h4.trans_eq h5)).trans (h8.trans (by linarith))

private lemma beenakker_tao_nonneg {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 4 ≤ n) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ ‖(1 + (t : ℂ) * Complex.I / n) ^ n - 1‖ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  set r : ℝ := (1 + t ^ 2 / (n : ℝ) ^ 2) ^ ((n : ℝ) / 2)
  set ε : ℝ := t - (n : ℝ) * Real.arctan (t / n)
  have hε0 : 0 ≤ ε := by
    have ha := Real.arctan_le_self (div_nonneg ht hn_pos.le)
    have hmul := mul_le_mul_of_nonneg_left ha hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul; linarith
  have hε_ub : ε ≤ t ^ 3 / (3 * (n : ℝ) ^ 2) := by
    have ha := sub_cube_div_three_le_arctan (div_nonneg ht hn_pos.le)
    have hmul := mul_le_mul_of_nonneg_left ha hn_pos.le
    have hid : (n : ℝ) * (t / n - (t / n) ^ 3 / 3) = t - t ^ 3 / (3 * (n : ℝ) ^ 2) := by
      field_simp
    rw [hid] at hmul; linarith
  have hεt : ε ≤ t := by
    have harctan : 0 ≤ Real.arctan (t / n) := Real.arctan_nonneg.mpr (div_nonneg ht hn_pos.le)
    nlinarith [mul_nonneg hn_pos.le harctan]
  have hr_ge : 1 + t ^ 2 / (2 * (n : ℝ)) ≤ r := by
    have hs : -1 ≤ t ^ 2 / (n : ℝ) ^ 2 := by
      have : 0 ≤ t ^ 2 / (n : ℝ) ^ 2 := by positivity
      linarith
    have hbern := one_add_mul_self_le_rpow_one_add hs (p := (n : ℝ) / 2) (by linarith)
    have hid : 1 + (n : ℝ) / 2 * (t ^ 2 / (n : ℝ) ^ 2) = 1 + t ^ 2 / (2 * (n : ℝ)) := by field_simp
    rwa [hid] at hbern
  have hr1 : 1 ≤ r := by linarith [show 0 ≤ t ^ 2 / (2 * (n : ℝ)) by positivity]
  have hnorm_lhs : ‖(1 + (t : ℂ) * Complex.I / n) ^ n - 1‖ ^ 2 =
      r ^ 2 - 2 * r * Real.cos (t - ε) + 1 := by
    rw [beenakker_tao_polar hn, show (n : ℝ) * Real.arctan (t / n) = t - ε by dsimp [ε]; ring]
  have hnorm_exp : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos t := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq t]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [hnorm_lhs, hnorm_exp]
  suffices hmain : 2 * (Real.cos (t - ε) - Real.cos t) ≤
      (r - 1) ^ 2 + 2 * (r - 1) * (1 - Real.cos (t - ε)) by linarith
  have hcos_diff : Real.cos (t - ε) - Real.cos t ≤ t ^ 3 / (3 * (n : ℝ) ^ 2) := by
    have hlip := Real.abs_cos_sub_cos_le (t - ε) t
    rw [show t - ε - t = -ε by ring, abs_neg, abs_of_nonneg hε0] at hlip
    exact (le_abs_self _).trans (hlip.trans hε_ub)
  rcases lt_or_ge (8 / 3) t with ht2 | ht2
  · have hr_sq : 2 * (t ^ 3 / (3 * (n : ℝ) ^ 2)) ≤ (r - 1) ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity) (show t ^ 2 / (2 * (n : ℝ)) ≤ r - 1 by linarith) 2
      have h3 : 2 * (t ^ 3 / (3 * (n : ℝ) ^ 2)) ≤ (t ^ 2 / (2 * (n : ℝ))) ^ 2 := by
        rw [← sub_nonneg, show (t ^ 2 / (2 * (n : ℝ))) ^ 2 - 2 * (t ^ 3 / (3 * (n : ℝ) ^ 2)) =
            t ^ 3 * (3 * t - 8) / (12 * (n : ℝ) ^ 2) by field_simp; ring]
        exact div_nonneg (mul_nonneg (pow_nonneg ht 3) (by linarith)) (by positivity)
      exact h3.trans h2
    have hrem : 0 ≤ 2 * (r - 1) * (1 - Real.cos (t - ε)) :=
      mul_nonneg (mul_nonneg zero_lt_two.le (by linarith)) (sub_nonneg.mpr (Real.cos_le_one _))
    linarith
  · rcases lt_or_ge (Real.pi / 2) t with ht3 | ht3
    · have hcos_te : Real.cos (t - ε) ≤ ε := by
        rcases le_or_gt (t - ε) (Real.pi / 2) with hte | hte
        · have hsin := Real.sin_le (x := Real.pi / 2 - (t - ε)) (by linarith)
          rw [Real.sin_pi_div_two_sub] at hsin; linarith
        · exact (Real.cos_nonpos_of_pi_div_two_le_of_le hte.le
            (by linarith [Real.pi_gt_three])).trans hε0
      have h1cos : 1 - t ^ 3 / (3 * (n : ℝ) ^ 2) ≤ 1 - Real.cos (t - ε) := by linarith
      have h1sub_nn : 0 ≤ 1 - t ^ 3 / (3 * (n : ℝ) ^ 2) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        have ht3' : t ^ 3 ≤ (8 / 3) ^ 3 := pow_le_pow_left₀ ht ht2 3
        have hn2 : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        nlinarith
      have hstep3 : 2 * (t ^ 3 / (3 * (n : ℝ) ^ 2)) ≤
          2 * (t ^ 2 / (2 * (n : ℝ))) * (1 - t ^ 3 / (3 * (n : ℝ) ^ 2)) := by
        rw [← sub_nonneg, show 2 * (t ^ 2 / (2 * (n : ℝ))) * (1 - t ^ 3 / (3 * (n : ℝ) ^ 2)) -
            2 * (t ^ 3 / (3 * (n : ℝ) ^ 2)) =
            t ^ 2 * (3 * (n : ℝ) ^ 2 - 2 * t * (n : ℝ) - t ^ 3) / (3 * (n : ℝ) ^ 3) by
          field_simp; ring]
        refine div_nonneg (mul_nonneg (sq_nonneg t) ?_) (by positivity)
        have ht3' : t ^ 3 ≤ (8 / 3) ^ 3 := pow_le_pow_left₀ ht ht2 3
        nlinarith [mul_le_mul_of_nonneg_right ht2 hn_pos.le]
      have hr_mul : 2 * (t ^ 2 / (2 * (n : ℝ))) * (1 - t ^ 3 / (3 * (n : ℝ) ^ 2)) ≤
          2 * (r - 1) * (1 - Real.cos (t - ε)) :=
        mul_le_mul (by linarith) h1cos h1sub_nn (by linarith)
      linarith [sq_nonneg (r - 1)]
    · suffices hmod : 2 * r * (Real.cos (t - ε) - Real.cos t) ≤
          2 * (r - 1) * (1 - Real.cos t) by linarith [sq_nonneg (r - 1)]
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi ht
        (ht3.trans (half_le_self Real.pi_pos.le))
      have hcd := cos_sub_cos_le_mul_sin hε0 hεt ht3
      have hsc := half_mul_sin_le_one_sub_cos ht ht3
      have hr_ub : r ≤ 3 / 4 * (n : ℝ) := beenakker_tao_r_ub ht ht3 hn
      have hleft : 2 * r * (Real.cos (t - ε) - Real.cos t) ≤
          2 * r * (t ^ 3 / (3 * (n : ℝ) ^ 2)) * Real.sin t := by
        have hr_nn : 0 ≤ r := by positivity
        calc 2 * r * (Real.cos (t - ε) - Real.cos t) ≤ 2 * r * (ε * Real.sin t) := by gcongr
          _ ≤ 2 * r * (t ^ 3 / (3 * (n : ℝ) ^ 2) * Real.sin t) := by gcongr
          _ = 2 * r * (t ^ 3 / (3 * (n : ℝ) ^ 2)) * Real.sin t := by ring
      have hmid : 2 * r * (t ^ 3 / (3 * (n : ℝ) ^ 2)) * Real.sin t ≤
          2 * (t ^ 2 / (2 * (n : ℝ))) * (t / 2 * Real.sin t) := by
        have hsin_t3 : 0 ≤ t ^ 3 * Real.sin t := mul_nonneg (pow_nonneg ht 3) hsin_nn
        have hcoef : 2 * r * (t ^ 3 / (3 * (n : ℝ) ^ 2)) * Real.sin t =
            (2 * r / (3 * (n : ℝ) ^ 2)) * (t ^ 3 * Real.sin t) := by ring
        have hcoef2 : 2 * (t ^ 2 / (2 * (n : ℝ))) * (t / 2 * Real.sin t) =
            (1 / (2 * (n : ℝ))) * (t ^ 3 * Real.sin t) := by field_simp
        rw [hcoef, hcoef2]
        refine mul_le_mul_of_nonneg_right ?_ hsin_t3
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h4r : 4 * r ≤ 3 * (n : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_right h4r hn_pos.le
        linarith
      have hright : 2 * (t ^ 2 / (2 * (n : ℝ))) * (t / 2 * Real.sin t) ≤
          2 * (r - 1) * (1 - Real.cos t) :=
        mul_le_mul (by linarith) hsc (by positivity) (by linarith)
      exact hleft.trans (hmid.trans hright)

/-- Beenakker–Tao inequality: for every real $t$ and positive integer $n \ge 1$,
$|e^{it} - 1| \le |(1 + it/n)^n - 1|$. -/
theorem norm_exp_sub_one_le_norm_one_add_div_pow_sub_one (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ ‖(1 + (t : ℂ) * Complex.I / n) ^ n - 1‖ := by
  wlog ht : 0 ≤ t generalizing t
  · have hneg := this (-t) (by linarith)
    have hexp : ‖Complex.exp (((-t : ℝ) : ℂ) * Complex.I) - 1‖ =
        ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ := by
      rw [← Complex.norm_conj, map_sub, map_one, ← Complex.exp_conj]
      simp [Complex.conj_I]
    have hpow : ‖(1 + ((-t : ℝ) : ℂ) * Complex.I / n) ^ n - 1‖ =
        ‖(1 + (t : ℂ) * Complex.I / n) ^ n - 1‖ := by
      rw [← Complex.norm_conj, map_sub, map_one, map_pow, map_add, map_one, map_div₀, map_mul]
      simp [Complex.conj_I]
    rwa [hexp, hpow] at hneg
  rcases le_or_gt n 3 with hn3 | hn4
  · exact beenakker_tao_small_n t hn hn3
  · exact beenakker_tao_nonneg ht hn4

/-- Trigonometric form of the Beenakker–Tao inequality: for every real $t$ and $n \ge 1$,
$2\sin(t/2) \le |(1 + it/n)^n - 1|$. -/
theorem two_mul_sin_div_two_le_norm_one_add_div_pow_sub_one (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    2 * Real.sin (t / 2) ≤ ‖(1 + (t : ℂ) * Complex.I / n) ^ n - 1‖ := by
  have h1 : 2 * Real.sin (t / 2) ≤ 2 * |Real.sin (t / 2)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) zero_lt_two.le
  rw [← norm_exp_mul_I_sub_one] at h1
  exact h1.trans (norm_exp_sub_one_le_norm_one_add_div_pow_sub_one t hn)

/-- Absolute-value trigonometric form of the Beenakker–Tao inequality: for every real $t$ and
$n \ge 1$, $2|\sin(t/2)| \le |(1 + it/n)^n - 1|$. -/
theorem two_mul_abs_sin_div_two_le_norm_one_add_div_pow_sub_one (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    2 * |Real.sin (t / 2)| ≤ ‖(1 + (t : ℂ) * Complex.I / n) ^ n - 1‖ := by
  rw [← norm_exp_mul_I_sub_one]
  exact norm_exp_sub_one_le_norm_one_add_div_pow_sub_one t hn

end BeenakkerTao

end Papers.arxiv_2511_03847
