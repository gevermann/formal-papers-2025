module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas L. Curtright, "Bernoulli
   Partitions", arXiv:2502.09633, https://arxiv.org/abs/2502.09633. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Sinc
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

import PaperLib.NumberTheory.BernoulliPolynomial.EvenBounds
import PaperLib.NumberTheory.BernoulliPolynomial.SunDuality
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Sinc Series Identity, Finite Bernoulli Sum Identity, and Even Zeta Bridge

This module formalizes the foundational identities in the opening part of Thomas L. Curtright's
preprint *Bernoulli Partitions* (`arXiv:2502.09633`, lines 180–214):
* the scale-invariant scattering sinc series identity (Equation `(1)`):
  $$\mathrm{sinc}(\pi x) + 2 \sum_{l=1}^{\infty} (-1)^l \mathrm{sinc}\!\left(\pi \sqrt{l^2 +
  x^2}\right) = 1 \qquad (x \in \mathbb{R}),$$
  proved via pointwise convergence of the $2$-periodic Fourier series of the kernel
  $G_x(t) = \sum_{k=0}^\infty \frac{(-1)^k}{(k!)^2} \left(\frac{\pi x}{2}\right)^{2k} (1 -
  t^2)^k$ on $[-1, 1]$ evaluated at $t = 1$;
* divided Bernoulli numbers $\beta_m = B_m / m$, odd-index vanishing $B_{2n+1} = 0$, alternating
  even signs $B_{2n} = (-1)^{n+1} |B_{2n}|$, and the finite trinomial Bernoulli sum identity
  (Equation `(2)`) for every integer $n \ge 1$:
  $$1 = (-1)^{n+1} (4n + 2) \sum_{k=0}^n \frac{(2n)!}{n! \, k! \, (n - k)!} \frac{B_{n + k +
  1}}{n + k + 1},$$
  derived from Z.-W. Sun's Bernoulli polynomial duality identity;
* Euler's even-zeta representation (Equation `(3)`):
  $$|B_{2n}| = \frac{2(2n)!}{(2\pi)^{2n}} \zeta(2n) \qquad (n \ge 1).$$

## Main declarations

* `Papers.arxiv_2502_09633.dividedBernoulli`, `Papers.arxiv_2502_09633.dividedBernoulli_def`:
  divided Bernoulli numbers $\beta_m = B_m / m$.
* `Papers.arxiv_2502_09633.hasSum_sinc_sqrt_identity`,
  `Papers.arxiv_2502_09633.tsum_sinc_sqrt_identity`,
  `Papers.arxiv_2502_09633.sin_div_pi_mul_add_two_mul_tsum_eq_one`:
  Equation `(1)` in `HasSum`, `tsum`, and explicit `sin z / z` quotient form.
* `Papers.arxiv_2502_09633.bernoulli_two_mul_add_one_eq_zero`,
  `Papers.arxiv_2502_09633.bernoulli_two_mul_eq_neg_one_pow_mul_abs`,
  `Papers.arxiv_2502_09633.finite_bernoulli_trinomial_identity`,
  `Papers.arxiv_2502_09633.finite_bernoulli_trinomial_identity_real`: odd vanishing, sign
  alternation, and Equation `(2)` in $\mathbb{Q}$ and $\mathbb{R}$.
* `Papers.arxiv_2502_09633.abs_bernoulli_two_mul_eq_zeta_re`,
  `Papers.arxiv_2502_09633.abs_bernoulli_two_mul_eq_tsum_zeta`: Euler's even-zeta bridge
  Equation `(3)`.

## Source correspondence

* `main.tex` (`arXiv:2502.09633`, lines 180–214):
  - Equation `(1)`: `hasSum_sinc_sqrt_identity`, `tsum_sinc_sqrt_identity`,
    `sin_div_pi_mul_add_two_mul_tsum_eq_one`.
  - Equation `(2)` and divided Bernoulli numbers: `dividedBernoulli`,
    `dividedBernoulli_def`, `bernoulli_two_mul_add_one_eq_zero`,
    `bernoulli_two_mul_eq_neg_one_pow_mul_abs`, `finite_bernoulli_trinomial_identity`,
    `finite_bernoulli_trinomial_identity_real`.
  - Equation `(3)`: `abs_bernoulli_two_mul_eq_zeta_re`,
    `abs_bernoulli_two_mul_eq_tsum_zeta`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_09633

open Complex MeasureTheory Set Filter Finset
open scoped Nat Real Topology BigOperators

/-! ### Divided Bernoulli numbers and finite trinomial identity (Eqs. (2) and (3)) -/

/-- Divided Bernoulli number $\beta_m = B_m / m$ in $\mathbb{Q}$. -/
def dividedBernoulli (m : ℕ) : ℚ := _root_.bernoulli m / (m : ℚ)

/-- Definitional expansion of `dividedBernoulli`. -/
theorem dividedBernoulli_def (m : ℕ) :
    dividedBernoulli m = _root_.bernoulli m / (m : ℚ) := rfl

/-- Odd-indexed Bernoulli numbers vanish for all odd indices $2n + 1$ with $n \ge 1$. -/
theorem bernoulli_two_mul_add_one_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    _root_.bernoulli (2 * n + 1) = 0 :=
  _root_.bernoulli_eq_zero_of_odd ⟨n, rfl⟩ (by omega)

/-- Phase-magnitude relation $B_{2n} = (-1)^{n+1} |B_{2n}|$ for all $n \ge 1$. -/
theorem bernoulli_two_mul_eq_neg_one_pow_mul_abs {n : ℕ} (hn : 1 ≤ n) :
    (_root_.bernoulli (2 * n) : ℝ) = (-1 : ℝ) ^ (n + 1) * |(_root_.bernoulli (2 * n) : ℝ)| := by
  rw [Bernoulli.abs_bernoulli_two_mul_eq_mul hn, ← mul_assoc, ← pow_add,
    show (n + 1) + (n + 1) = 2 * (n + 1) by omega, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma trinomial_coeff_rat_eq (n k : ℕ) (hk : k ≤ n) :
    ((2 * n)! : ℚ) / ((n ! : ℚ) * (k ! : ℚ) * ((n - k)! : ℚ)) =
      (((2 * n).choose n * n.choose k : ℕ) : ℚ) := by
  have h1 : (2 * n).choose n * n ! * (2 * n - n)! = (2 * n)! :=
    Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
  rw [show 2 * n - n = n by omega] at h1
  have h2 : n.choose k * k ! * (n - k)! = n ! :=
    Nat.choose_mul_factorial_mul_factorial hk
  have hn : (n ! : ℚ) ≠ 0 := by positivity
  have hk' : (k ! : ℚ) ≠ 0 := by positivity
  have hnk : ((n - k)! : ℚ) ≠ 0 := by positivity
  have h1q : (((2 * n).choose n : ℕ) : ℚ) * (n ! : ℚ) * (n ! : ℚ) = ((2 * n)! : ℚ) := by
    exact_mod_cast h1
  have h2q : ((n.choose k : ℕ) : ℚ) * (k ! : ℚ) * ((n - k)! : ℚ) = (n ! : ℚ) := by
    exact_mod_cast h2
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero hn hk') hnk)]
  push_cast
  calc ((2 * n)! : ℚ)
    _ = (((2 * n).choose n : ℕ) : ℚ) * (n ! : ℚ) * (n ! : ℚ) := h1q.symm
    _ = (((2 * n).choose n : ℕ) : ℚ) *
          (((n.choose k : ℕ) : ℚ) * (k ! : ℚ) * ((n - k)! : ℚ)) * (n ! : ℚ) := by
        rw [h2q]
    _ = (((2 * n).choose n : ℕ) : ℚ) * ((n.choose k : ℕ) : ℚ) *
          ((n ! : ℚ) * (k ! : ℚ) * ((n - k)! : ℚ)) := by ring

/-- Finite trinomial Bernoulli sum identity: for every integer $n \ge 1$,
$$(-1)^{n+1} (4n + 2) \sum_{k=0}^n \frac{(2n)!}{n! \, k! \, (n - k)!} \frac{B_{n + k + 1}}{n + k +
1} = 1.$$ -/
theorem finite_bernoulli_trinomial_identity {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℚ) ^ (n + 1) * (4 * (n : ℚ) + 2) *
        ∑ k ∈ Finset.range (n + 1),
          (((2 * n)! : ℚ) / ((n ! : ℚ) * (k ! : ℚ) * ((n - k)! : ℚ))) *
            dividedBernoulli (n + k + 1) = 1 := by
  have hmid := Polynomial.sum_choose_bernoulli_one_sub_div_two (R := ℚ) n 1
  have hmap : (algebraMap ℚ ℚ) = RingHom.id ℚ := rfl
  have heval : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℚ) * (algebraMap ℚ ℚ) (1 / ((n + k + 1 : ℕ) : ℚ)) *
        Polynomial.aeval ((algebraMap ℚ ℚ) (1 / 2 : ℚ) * (1 - 1))
          (Polynomial.bernoulli (n + k + 1)) * (1 : ℚ) ^ (n - k) =
      (n.choose k : ℚ) * dividedBernoulli (n + k + 1) := by
    intro k _
    have h0 : (algebraMap ℚ ℚ) (1 / 2 : ℚ) * (1 - 1 : ℚ) = 0 := by norm_num
    rw [h0, one_pow, mul_one, hmap, RingHom.id_apply, Polynomial.coe_aeval_eq_eval,
      Polynomial.bernoulli_eval_zero, dividedBernoulli_def]
    ring
  rw [Finset.sum_congr rfl heval] at hmid
  have hsum_eq :
      ∑ k ∈ Finset.range (n + 1),
          (((2 * n)! : ℚ) / ((n ! : ℚ) * (k ! : ℚ) * ((n - k)! : ℚ))) *
            dividedBernoulli (n + k + 1) =
        (((2 * n).choose n : ℕ) : ℚ) *
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * dividedBernoulli (n + k + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [trinomial_coeff_rat_eq n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    push_cast
    ring
  rw [hsum_eq,
    show (-1 : ℚ) ^ (n + 1) * (4 * (n : ℚ) + 2) * ((((2 * n).choose n : ℕ) : ℚ) *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * dividedBernoulli (n + k + 1)) =
      (-1 : ℚ) ^ (n + 1) * (2 * ((2 * (n : ℚ) + 1) * (((2 * n).choose n : ℕ) : ℚ))) *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * dividedBernoulli (n + k + 1) by ring,
    hmid]
  have hden : (2 * ((2 * n + 1 : ℕ) : ℚ) * ((2 * n).choose n : ℚ)) ≠ 0 := by
    have hc : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
    have hnpos : 0 < n := hn
    positivity
  have hsign : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [one_pow, mul_one, hmap, RingHom.id_apply]
  calc (-1 : ℚ) ^ (n + 1) * (2 * ((2 * (n : ℚ) + 1) * (((2 * n).choose n : ℕ) : ℚ))) *
        ((-1 : ℚ) ^ (n + 1) * (1 / (2 * ((2 * n + 1 : ℕ) : ℚ) * ((2 * n).choose n : ℚ))))
    _ = ((-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1)) *
          ((2 * ((2 * (n : ℚ) + 1) * (((2 * n).choose n : ℕ) : ℚ))) /
            (2 * ((2 * n + 1 : ℕ) : ℚ) * ((2 * n).choose n : ℚ))) := by ring
    _ = 1 := by
        rw [hsign, one_mul, div_eq_one_iff_eq hden]
        push_cast; ring

/-- Real-valued version of the finite trinomial Bernoulli sum identity. -/
theorem finite_bernoulli_trinomial_identity_real {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℝ) ^ (n + 1) * (4 * (n : ℝ) + 2) *
        ∑ k ∈ Finset.range (n + 1),
          (((2 * n)! : ℝ) / ((n ! : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ))) *
            ((_root_.bernoulli (n + k + 1) : ℝ) / ((n + k + 1 : ℕ) : ℝ)) = 1 := by
  have h := congr_arg (Rat.cast (K := ℝ)) (finite_bernoulli_trinomial_identity hn)
  simpa [dividedBernoulli_def] using h

/-- Euler's even-zeta identity: for every integer $n \ge 1$,
$$|B_{2n}| = \frac{2(2n)!}{(2\pi)^{2n}} (\mathrm{Re}\,\zeta(2n)).$$ -/
theorem abs_bernoulli_two_mul_eq_zeta_re {n : ℕ} (hn : 1 ≤ n) :
    |(_root_.bernoulli (2 * n) : ℝ)| =
      2 * ((2 * n)! : ℝ) / (2 * Real.pi) ^ (2 * n) * (riemannZeta (2 * n)).re := by
  have hz : riemannZeta (2 * n) =
      (((∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n)) : ℝ) : ℂ) := by
    rw [← Nat.cast_two, ← Nat.cast_mul, zeta_nat_eq_tsum_of_gt_one (by omega)]
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    push_cast
    ring
  rw [hz, Complex.ofReal_re]
  exact Bernoulli.abs_bernoulli_two_mul_eq_zeta hn

/-- Euler's even-zeta series identity: for every integer $n \ge 1$,
$$|B_{2n}| = \frac{2(2n)!}{(2\pi)^{2n}} \sum_{k=0}^\infty \frac{1}{k^{2n}}.$$ -/
theorem abs_bernoulli_two_mul_eq_tsum_zeta {n : ℕ} (hn : 1 ≤ n) :
    |(_root_.bernoulli (2 * n) : ℝ)| =
      2 * ((2 * n)! : ℝ) / (2 * Real.pi) ^ (2 * n) * (∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n)) :=
  Bernoulli.abs_bernoulli_two_mul_eq_zeta hn

/-! ### Fourier proof of the scattering sinc identity (Eq. (1)) -/

private noncomputable def sincKernelTerm (x t : ℝ) (k : ℕ) : ℂ :=
  ((-1 : ℂ) ^ k / ((k.factorial : ℂ) ^ 2)) *
    (((Real.pi * x / 2 : ℝ) : ℂ) ^ (2 * k)) * (((1 - t ^ 2 : ℝ) : ℂ) ^ k)

private noncomputable def sincKernel (x t : ℝ) : ℂ :=
  ∑' k : ℕ, sincKernelTerm x t k

private lemma norm_sincKernelTerm_le {x t : ℝ} (ht : |t| ≤ 1) (k : ℕ) :
    ‖sincKernelTerm x t k‖ ≤ ((Real.pi * |x| / 2) ^ 2) ^ k / (k.factorial : ℝ) := by
  have h1t : |1 - t ^ 2| ≤ 1 := by
    rw [abs_le]
    have hsq : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
    constructor <;> linarith [sq_nonneg t]
  have hfac : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by
    have hk : (1 : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
    nlinarith
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  simp only [sincKernelTerm, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  have hpx : |Real.pi| * |x| / |2| = Real.pi * |x| / 2 := by
    rw [abs_of_pos Real.pi_pos, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  rw [hpx, pow_mul, one_div]
  calc ((k.factorial : ℝ) ^ 2)⁻¹ * ((Real.pi * |x| / 2) ^ 2) ^ k * |1 - t ^ 2| ^ k
    _ ≤ (k.factorial : ℝ)⁻¹ * ((Real.pi * |x| / 2) ^ 2) ^ k * 1 ^ k := by
        have hinv : ((k.factorial : ℝ) ^ 2)⁻¹ ≤ (k.factorial : ℝ)⁻¹ := inv_anti₀ hfac_pos hfac
        gcongr
    _ = ((Real.pi * |x| / 2) ^ 2) ^ k / (k.factorial : ℝ) := by ring

private lemma continuousOn_sincKernel (x : ℝ) :
    ContinuousOn (sincKernel x) (Icc (-1 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_tsum (fun k ↦ ?_) (Real.summable_pow_div_factorial ((Real.pi * |x| / 2) ^ 2))
    (fun k u ↦ norm_sincKernelTerm_le (abs_le.mpr u.2) k)
  dsimp only [sincKernelTerm, Set.domRestrict]
  fun_prop

private lemma sincKernel_one (x : ℝ) : sincKernel x 1 = 1 := by
  have hterm : ∀ k : ℕ, sincKernelTerm x 1 k = if k = 0 then 1 else 0 := by
    intro k
    rcases k with _ | k
    · simp [sincKernelTerm]
    · simp [sincKernelTerm, zero_pow (Nat.succ_ne_zero k)]
  simp [sincKernel, hterm]

private lemma sincKernel_neg_one (x : ℝ) : sincKernel x (-1) = 1 := by
  have hterm : ∀ k : ℕ, sincKernelTerm x (-1) k = if k = 0 then 1 else 0 := by
    intro k
    rcases k with _ | k
    · simp [sincKernelTerm]
    · simp [sincKernelTerm, zero_pow (Nat.succ_ne_zero k)]
  simp [sincKernel, hterm]

private lemma integral_pow_mul_one_sub_sq_pow (j k : ℕ) :
    (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ k =
      (4 : ℝ) ^ k * (k.factorial : ℝ) * ((j + k).factorial : ℝ) /
        ((2 * k + 2 * j + 1).factorial : ℝ) * ((2 * j).factorial : ℝ) / (j.factorial : ℝ) := by
  have heven : ∀ m l : ℕ,
      ∫ t in (-1 : ℝ)..1, t ^ (2 * m) * (1 - t ^ 2) ^ l =
        2 * ∫ t in (0 : ℝ)..1, t ^ (2 * m) * (1 - t ^ 2) ^ l := by
    intro m l
    let g : ℝ → ℝ := fun t ↦ t ^ (2 * m) * (1 - t ^ 2) ^ l
    have hg : Continuous g := by fun_prop
    have hL : IntervalIntegrable g volume (-1) 0 := hg.intervalIntegrable _ _
    have hR : IntervalIntegrable g volume 0 1 := hg.intervalIntegrable _ _
    have hneg : ∫ t in (-1 : ℝ)..0, g t = ∫ t in (0 : ℝ)..1, g t := by
      simpa [g, pow_mul, neg_sq] using
        (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
    change ∫ t in (-1 : ℝ)..1, g t = 2 * ∫ t in (0 : ℝ)..1, g t
    rw [← intervalIntegral.integral_add_adjacent_intervals hL hR, hneg, two_mul]
  rw [heven j k, show (1 / 2 : ℝ) * (2 * ∫ t in (0 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ k) =
    ∫ t in (0 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ k by ring]
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, ne_eq, Nat.add_eq_zero_iff,
      mul_eq_zero, OfNat.ofNat_ne_zero, false_or, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, sub_zero, add_zero, Nat.factorial_zero]
    have hj : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
    have h2jf : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
    have hfac : ((2 * j + 1).factorial : ℝ) = (2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [show 2 * 0 + 2 * j + 1 = 2 * j + 1 by omega, hfac]
    field_simp [hj, hjf, h2jf]
    push_cast
    ring
  | succ k ih =>
    let u : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (k + 1)
    let u' : ℝ → ℝ := fun t ↦ -2 * ((k : ℝ) + 1) * t * (1 - t ^ 2) ^ k
    let v : ℝ → ℝ := fun t ↦ t ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
    let v' : ℝ → ℝ := fun t ↦ t ^ (2 * j)
    have hu : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
        simpa using ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by ring)
      convert h1.pow (k + 1) using 1
      dsimp [u']
      push_cast
      ring
    have hv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := by
      intro t _
      have h2j : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      convert (hasDerivAt_pow (2 * j + 1) t).div_const (2 * (j : ℝ) + 1) using 1
      dsimp [v']
      push_cast
      field_simp [h2j]
    have hu_int : IntervalIntegrable u' volume 0 1 :=
      (by fun_prop : Continuous u').intervalIntegrable 0 1
    have hv_int : IntervalIntegrable v' volume 0 1 :=
      (by fun_prop : Continuous v').intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu_int hv_int
    have hmain : ∫ t in (0 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ (k + 1) =
        (2 * ((k : ℝ) + 1) / (2 * (j : ℝ) + 1)) *
          ∫ t in (0 : ℝ)..1, t ^ (2 * (j + 1)) * (1 - t ^ 2) ^ k := by
      have hL : ∫ t in (0 : ℝ)..1, u t * v' t =
          ∫ t in (0 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ (k + 1) := by
        refine intervalIntegral.integral_congr fun t _ ↦ by dsimp [u, v']; ring
      have hR : ∫ t in (0 : ℝ)..1, u' t * v t =
          -(2 * ((k : ℝ) + 1) / (2 * (j : ℝ) + 1)) *
            ∫ t in (0 : ℝ)..1, t ^ (2 * (j + 1)) * (1 - t ^ 2) ^ k := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp [u', v]
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, pow_succ]
        ring
      have hbd : u 1 * v 1 - u 0 * v 0 = 0 := by
        simp [u, v, zero_pow (Nat.succ_ne_zero k), zero_pow (Nat.succ_ne_zero (2 * j))]
      rw [hL, hR, hbd] at hibp
      linarith
    rw [hmain, ih (j + 1)]
    have h2j : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
    have hk1f : ((2 * k + 2 * (j + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    have hfac_j1 : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_2j2 : ((2 * (j + 1)).factorial : ℝ) =
        (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac_k1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hjk_eq : j + 1 + k = j + (k + 1) := by omega
    have hkj_eq : 2 * (k + 1) + 2 * j + 1 = 2 * k + 2 * (j + 1) + 1 := by omega
    rw [hjk_eq, hkj_eq, hfac_j1, hfac_2j2, hfac_k1, pow_succ (4 : ℝ) k]
    have hj1_ne : ((j : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h2j, hjf, hk1f, hj1_ne]
    ring

private lemma hasSum_sinc_sq_add (x y : ℝ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ) * (x ^ 2 + y ^ 2) ^ m)
      (Real.sinc (Real.sqrt (x ^ 2 + y ^ 2))) := by
  set r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hr0 : r = 0
  · have hxy0 : x ^ 2 + y ^ 2 = 0 := by rw [← hr_sq, hr0, sq, mul_zero]
    rw [hr0, Real.sinc_zero]
    convert hasSum_ite_eq 0 (1 : ℝ) using 1
    ext m
    rcases m with _ | m
    · simp
    · simp [hxy0, zero_pow (Nat.succ_ne_zero m)]
  · rw [Real.sinc_of_ne_zero hr0]
    have hsin := (Real.hasSum_sin r).div_const r
    refine hsin.congr_fun fun m ↦ ?_
    rw [show r ^ (2 * m + 1) = r * (r ^ 2) ^ m by rw [pow_succ', pow_mul], hr_sq]
    field_simp [hr0]

private lemma fourierCoeffOn_sincKernel (x : ℝ) (l : ℤ) :
    fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (sincKernel x) l =
      ((Real.sinc (Real.pi * Real.sqrt ((l : ℝ) ^ 2 + x ^ 2)) : ℝ) : ℂ) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  rw [fourierCoeffOn_eq_integral]
  have hfourier_eq : ∀ t : ℝ,
      fourier (-l) (t : AddCircle (1 - (-1 : ℝ))) • sincKernel x t =
        Complex.cos (Real.pi * (l : ℝ) * t) * sincKernel x t -
          Complex.I * (Complex.sin (Real.pi * (l : ℝ) * t) * sincKernel x t) := by
    intro t
    rw [smul_eq_mul, fourier_coe_apply]
    have hexp : 2 * ↑Real.pi * Complex.I * ↑(-l) * ↑t / ↑(1 - (-1 : ℝ)) =
        ((-(Real.pi * (l : ℝ) * t) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  simp_rw [hfourier_eq]
  have hcont_k : ContinuousOn (sincKernel x) (uIcc (-1 : ℝ) 1) := by
    simpa [uIcc_of_le hab.le] using continuousOn_sincKernel x
  have hint_cos : IntervalIntegrable
      (fun t : ℝ ↦ Complex.cos (Real.pi * (l : ℝ) * t) * sincKernel x t) volume (-1) 1 :=
    ((by fun_prop : Continuous fun t : ℝ ↦ Complex.cos (Real.pi * (l : ℝ) * t)).continuousOn.mul
      hcont_k).intervalIntegrable
  have hint_sin : IntervalIntegrable
      (fun t : ℝ ↦ Complex.I * (Complex.sin (Real.pi * (l : ℝ) * t) * sincKernel x t))
      volume (-1) 1 := by
    have h1 : ContinuousOn (fun t : ℝ ↦ Complex.I * Complex.sin (Real.pi * (l : ℝ) * t))
        (uIcc (-1 : ℝ) 1) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.I *
        Complex.sin (Real.pi * (l : ℝ) * t)).continuousOn
    exact (h1.mul hcont_k).intervalIntegrable.congr (fun t _ ↦ mul_assoc _ _ _)
  rw [intervalIntegral.integral_sub hint_cos hint_sin]
  have hsin_zero :
      ∫ t in (-1 : ℝ)..1, Complex.I * (Complex.sin (Real.pi * (l : ℝ) * t) * sincKernel x t) =
        0 := by
    rw [intervalIntegral.integral_const_mul]
    have hodd : ∫ t in (-1 : ℝ)..1, Complex.sin (Real.pi * (l : ℝ) * t) * sincKernel x t = 0 := by
      have hneg := intervalIntegral.integral_comp_neg
        (fun t : ℝ ↦ Complex.sin (Real.pi * (l : ℝ) * t) * sincKernel x t) (a := -1) (b := 1)
      simp only [neg_neg] at hneg
      have hsym : ∀ t : ℝ,
          Complex.sin (Real.pi * (l : ℝ) * ((-t : ℝ) : ℂ)) * sincKernel x (-t) =
            -(Complex.sin (Real.pi * (l : ℝ) * (t : ℂ)) * sincKernel x t) := by
        intro t
        have hker : sincKernel x (-t) = sincKernel x t := by
          simp [sincKernel, sincKernelTerm]
        rw [hker, show (Real.pi * (l : ℝ) * ((-t : ℝ) : ℂ) : ℂ) =
          -(Real.pi * (l : ℝ) * (t : ℂ)) by push_cast; ring, Complex.sin_neg, neg_mul]
      have hneg2 : (∫ t in (-1 : ℝ)..1,
          Complex.sin (Real.pi * (l : ℝ) * ((-t : ℝ) : ℂ)) * sincKernel x (-t)) =
          -(∫ t in (-1 : ℝ)..1, Complex.sin (Real.pi * (l : ℝ) * (t : ℂ)) * sincKernel x t) := by
        simp_rw [hsym]
        exact intervalIntegral.integral_neg
      rw [hneg2] at hneg
      have h2 : (2 : ℂ) * ∫ t in (-1 : ℝ)..1,
          Complex.sin (Real.pi * (l : ℝ) * t) * sincKernel x t = 0 := by
        linear_combination -hneg
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hodd, mul_zero]
  rw [hsin_zero, sub_zero]
  have hcos_sum : ∀ k : ℕ,
      (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1,
          Complex.cos (Real.pi * (l : ℝ) * t) * sincKernelTerm x t k =
        ∑' j : ℕ, ((-1 : ℂ) ^ (k + j) / (((2 * k + 2 * j + 1).factorial : ℕ) : ℂ)) *
          ((((k + j).choose k : ℕ) : ℂ)) *
          (((Real.pi * x) ^ (2 * k) : ℝ) : ℂ) * (((Real.pi * (l : ℝ)) ^ (2 * j) : ℝ) : ℂ) := by
    intro k
    have hcos_series : ∀ t : ℝ,
        HasSum (fun j : ℕ ↦ ((-1 : ℂ) ^ j / ((2 * j).factorial : ℂ)) *
            (((Real.pi * (l : ℝ)) ^ (2 * j) : ℝ) : ℂ) * ((t ^ (2 * j) : ℝ) : ℂ))
          (Complex.cos (Real.pi * (l : ℝ) * t)) := by
      intro t
      have hs := Complex.hasSum_cos (Real.pi * (l : ℝ) * t)
      refine hs.congr_fun fun j ↦ ?_
      push_cast
      ring
    let Fj : ℕ → ℝ → ℂ := fun j t ↦
      (((-1 : ℂ) ^ j / ((2 * j).factorial : ℂ)) *
        (((Real.pi * (l : ℝ)) ^ (2 * j) : ℝ) : ℂ) *
        ((-1 : ℂ) ^ k / ((k.factorial : ℂ) ^ 2)) *
        (((Real.pi * x / 2 : ℝ) : ℂ) ^ (2 * k))) *
        (((t ^ (2 * j) * (1 - t ^ 2) ^ k : ℝ) : ℂ))
    have hterm_series : ∀ t : ℝ,
        HasSum (fun j : ℕ ↦ Fj j t)
          (Complex.cos (Real.pi * (l : ℝ) * t) * sincKernelTerm x t k) := by
      intro t
      refine ((hcos_series t).mul_right (sincKernelTerm x t k)).congr_fun fun j ↦ ?_
      dsimp [Fj, sincKernelTerm]
      push_cast
      ring
    let B : ℕ → ℝ := fun j ↦
      (Real.pi * |(l : ℝ)|) ^ (2 * j) / ((2 * j).factorial : ℝ) *
        ((Real.pi * |x| / 2) ^ 2) ^ k / (k.factorial : ℝ)
    have hB_sum : Summable B := by
      have hs : Summable (fun j : ℕ ↦
          (Real.pi * |(l : ℝ)|) ^ (2 * j) / ((2 * j).factorial : ℝ)) :=
        (Real.summable_pow_div_factorial (Real.pi * |(l : ℝ)|)).comp_injective
          (mul_right_injective₀ two_ne_zero)
      simpa [B, mul_div_assoc] using
        hs.mul_right (((Real.pi * |x| / 2) ^ 2) ^ k / (k.factorial : ℝ))
    have hmeas_j : ∀ j : ℕ, AEStronglyMeasurable (Fj j) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
      fun j ↦ (by dsimp [Fj]; fun_prop : Continuous _).aestronglyMeasurable
    have hbd_j : ∀ j : ℕ, ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1), ‖Fj j t‖ ≤ B j := by
      intro j
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have h1t : |1 - t ^ 2| ≤ 1 := by
        rw [abs_le]
        have hsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        constructor <;> linarith [sq_nonneg t]
      have hfac : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by
        have hk : (1 : ℝ) ≤ (k.factorial : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
        nlinarith
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      simp only [Fj, B, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      have hpx : |Real.pi| * |x| / |2| = Real.pi * |x| / 2 := by
        rw [abs_of_pos Real.pi_pos, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have hpl : |Real.pi| * |(l : ℝ)| = Real.pi * |(l : ℝ)| := by
        rw [abs_of_pos Real.pi_pos]
      rw [hpx, hpl, pow_mul (Real.pi * |x| / 2) 2 k, one_div, one_div]
      calc ((2 * j).factorial : ℝ)⁻¹ * (Real.pi * |(l : ℝ)|) ^ (2 * j) *
            ((k.factorial : ℝ) ^ 2)⁻¹ * ((Real.pi * |x| / 2) ^ 2) ^ k *
            (|t| ^ (2 * j) * |1 - t ^ 2| ^ k)
        _ ≤ ((2 * j).factorial : ℝ)⁻¹ * (Real.pi * |(l : ℝ)|) ^ (2 * j) *
              (k.factorial : ℝ)⁻¹ * ((Real.pi * |x| / 2) ^ 2) ^ k *
              (1 ^ (2 * j) * 1 ^ k) := by
            have hinv : ((k.factorial : ℝ) ^ 2)⁻¹ ≤ (k.factorial : ℝ)⁻¹ := inv_anti₀ hfac_pos hfac
            gcongr
        _ = (Real.pi * |(l : ℝ)|) ^ (2 * j) / ((2 * j).factorial : ℝ) *
              ((Real.pi * |x| / 2) ^ 2) ^ k / (k.factorial : ℝ) := by ring
    have hdom := hasSum_integral_of_dominated_convergence (fun j (_ : ℝ) ↦ B j) hmeas_j hbd_j
      (Eventually.of_forall fun _ ↦ hB_sum) (integrable_const _)
      (Eventually.of_forall fun t ↦ hterm_series t)
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hdom
    have hts : (∑' j : ℕ, ∫ t in (-1 : ℝ)..1, Fj j t) =
        ∫ t in (-1 : ℝ)..1, Complex.cos (Real.pi * (l : ℝ) * t) * sincKernelTerm x t k := by
      rw [← hdom.tsum_eq]
      refine tsum_congr fun j ↦ ?_
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [← hts, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    dsimp [Fj]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have hbeta := integral_pow_mul_one_sub_sq_pow j k
    have hbeta_c :
        (1 / 2 : ℂ) * ((∫ t in (-1 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ k : ℝ) : ℂ) =
          ((4 : ℂ) ^ k * (k.factorial : ℂ) * ((j + k).factorial : ℂ) /
            ((2 * k + 2 * j + 1).factorial : ℂ) * ((2 * j).factorial : ℂ) / (j.factorial : ℂ)) := by
      have hc := congr_arg (fun r : ℝ ↦ (r : ℂ)) hbeta
      simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
        using hc
    calc (1 / 2 : ℂ) * ((((-1 : ℂ) ^ j / ((2 * j).factorial : ℂ)) *
            (((Real.pi * (l : ℝ)) ^ (2 * j) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ k / ((k.factorial : ℂ) ^ 2)) *
            (((Real.pi * x / 2 : ℝ) : ℂ) ^ (2 * k))) *
            ((∫ t in (-1 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ k : ℝ) : ℂ))
      _ = ((((-1 : ℂ) ^ j / ((2 * j).factorial : ℂ)) *
            (((Real.pi * (l : ℝ)) ^ (2 * j) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ k / ((k.factorial : ℂ) ^ 2)) *
            (((Real.pi * x / 2 : ℝ) : ℂ) ^ (2 * k)))) *
            ((1 / 2 : ℂ) * ((∫ t in (-1 : ℝ)..1, t ^ (2 * j) * (1 - t ^ 2) ^ k : ℝ) : ℂ)) := by
          ring
      _ = ((((-1 : ℂ) ^ j / ((2 * j).factorial : ℂ)) *
            (((Real.pi * (l : ℝ)) ^ (2 * j) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ k / ((k.factorial : ℂ) ^ 2)) *
            (((Real.pi * x / 2 : ℝ) : ℂ) ^ (2 * k)))) *
            ((4 : ℂ) ^ k * (k.factorial : ℂ) * ((j + k).factorial : ℂ) /
              ((2 * k + 2 * j + 1).factorial : ℂ) *
              ((2 * j).factorial : ℂ) / (j.factorial : ℂ)) := by
          rw [hbeta_c]
      _ = ((-1 : ℂ) ^ (k + j) / (((2 * k + 2 * j + 1).factorial : ℕ) : ℂ)) *
            ((((k + j).choose k : ℕ) : ℂ)) *
            (((Real.pi * x) ^ (2 * k) : ℝ) : ℂ) * (((Real.pi * (l : ℝ)) ^ (2 * j) : ℝ) : ℂ) := by
          have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          have h2j_ne : ((2 * j).factorial : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * j))
          have hkj_ne : ((2 * k + 2 * j + 1).factorial : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k + 2 * j + 1))
          have hch : (((k + j).choose k : ℕ) : ℂ) * (k.factorial : ℂ) * (j.factorial : ℂ) =
              ((k + j).factorial : ℂ) := by
            have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ k + j)
            rw [show k + j - k = j by omega] at hnat
            exact_mod_cast hnat
          simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
            Complex.ofReal_intCast, Complex.ofReal_ofNat]
          rw [div_pow, pow_mul (2 : ℂ), show (2 : ℂ) ^ 2 = 4 by norm_num, pow_add (-1 : ℂ) k j,
            show j + k = k + j by omega]
          field_simp [hk_ne, hj_ne, h2j_ne, hkj_ne]
          rw [← hch]
          ring
  let Bk : ℕ → ℝ := fun k ↦
    ((Real.pi * |x| / 2) ^ 2) ^ k / (k.factorial : ℝ)
  let Fk : ℕ → ℝ → ℂ := fun k t ↦ Complex.cos (Real.pi * (l : ℝ) * t) * sincKernelTerm x t k
  have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable (Fk k) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    fun k ↦ (by dsimp [Fk, sincKernelTerm]; fun_prop : Continuous _).aestronglyMeasurable
  have hbd_k : ∀ k : ℕ, ∀ᵐ t ∂volume.restrict (Ioc (-1 : ℝ) 1), ‖Fk k t‖ ≤ Bk k := by
    intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have hcos_le : ‖Complex.cos (Real.pi * (l : ℝ) * t)‖ ≤ 1 := by
      have hre : Complex.cos (Real.pi * (l : ℝ) * t) =
          ((Real.cos (Real.pi * (l : ℝ) * t) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hre, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    dsimp [Fk]
    rw [norm_mul]
    calc ‖Complex.cos (Real.pi * (l : ℝ) * t)‖ * ‖sincKernelTerm x t k‖
      _ ≤ 1 * Bk k :=
          mul_le_mul hcos_le (norm_sincKernelTerm_le ht_abs k) (norm_nonneg _) zero_le_one
      _ = Bk k := one_mul _
  have hdom_k := hasSum_integral_of_dominated_convergence (fun k (_ : ℝ) ↦ Bk k) hmeas_k hbd_k
    (Eventually.of_forall fun _ ↦ Real.summable_pow_div_factorial ((Real.pi * |x| / 2) ^ 2))
    (integrable_const _) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have hs : Summable (sincKernelTerm x t) :=
        Summable.of_norm_bounded (Real.summable_pow_div_factorial ((Real.pi * |x| / 2) ^ 2))
          (fun k ↦ norm_sincKernelTerm_le ht_abs k)
      exact (hs.hasSum.mul_left _).congr_fun fun k ↦ rfl)
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hdom_k
  have hts_k : (∑' k : ℕ, ∫ t in (-1 : ℝ)..1,
      Complex.cos (Real.pi * (l : ℝ) * t) * sincKernelTerm x t k) =
      ∫ t in (-1 : ℝ)..1, Complex.cos (Real.pi * (l : ℝ) * t) * sincKernel x t := by
    have hts' : (∑' b : ℕ, ∫ a in Ioc (-1 : ℝ) 1, Fk b a) =
        ∫ t in (-1 : ℝ)..1, Complex.cos (Real.pi * (l : ℝ) * t) * sincKernel x t :=
      hdom_k.tsum_eq
    rw [← hts']
    refine tsum_congr fun k ↦ ?_
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have h12 : (1 / (1 - (-1 : ℝ)) : ℝ) • ∫ t in (-1 : ℝ)..1,
      Complex.cos (Real.pi * (l : ℝ) * t) * sincKernel x t =
      ∑' k : ℕ, (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1,
        Complex.cos (Real.pi * (l : ℝ) * t) * sincKernelTerm x t k := by
    rw [← hts_k, real_smul, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    norm_num
  rw [h12]
  simp_rw [hcos_sum]
  let F : ℕ × ℕ → ℝ := fun kj ↦
    ((-1 : ℝ) ^ (kj.1 + kj.2) / ((2 * kj.1 + 2 * kj.2 + 1).factorial : ℝ)) *
      (((kj.1 + kj.2).choose kj.1 : ℕ) : ℝ) *
      ((Real.pi * x) ^ (2 * kj.1)) * ((Real.pi * (l : ℝ)) ^ (2 * kj.2))
  have hF_sum : Summable F := by
    let G1 : ℕ → ℝ := fun k ↦ (2 * Real.pi * |x|) ^ (2 * k) / ((2 * k).factorial : ℝ)
    let G2 : ℕ → ℝ := fun j ↦ (2 * Real.pi * |(l : ℝ)|) ^ (2 * j) / ((2 * j).factorial : ℝ)
    have hG1 : Summable G1 :=
      (Real.summable_pow_div_factorial (2 * Real.pi * |x|)).comp_injective
        (mul_right_injective₀ two_ne_zero)
    have hG2 : Summable G2 :=
      (Real.summable_pow_div_factorial (2 * Real.pi * |(l : ℝ)|)).comp_injective
        (mul_right_injective₀ two_ne_zero)
    refine Summable.of_norm_bounded (hG1.mul_of_nonneg hG2
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)) fun ⟨k, j⟩ ↦ ?_
    have hfac_ineq : (2 * k).factorial * (2 * j).factorial ≤ (2 * k + 2 * j + 1).factorial := by
      have h1 : (2 * k).factorial * (2 * j).factorial ≤ (2 * k + 2 * j).factorial := by
        have hch := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k ≤ 2 * k + 2 * j)
        rw [show 2 * k + 2 * j - 2 * k = 2 * j by omega] at hch
        calc (2 * k).factorial * (2 * j).factorial
          _ ≤ (2 * k + 2 * j).choose (2 * k) * (2 * k).factorial * (2 * j).factorial := by
              have hpos : 0 < (2 * k + 2 * j).choose (2 * k) := Nat.choose_pos (by omega)
              nlinarith
          _ = (2 * k + 2 * j).factorial := hch
      exact h1.trans (Nat.factorial_le (by omega))
    have hch_ineq : (k + j).choose k ≤ 2 ^ (k + j) :=
      Nat.choose_le_two_pow (k + j) k
    have hch_ineq' : (((k + j).choose k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * j) := by
      have h1 : (((k + j).choose k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + j) := by exact_mod_cast hch_ineq
      have h2 : (2 : ℝ) ^ (k + j) ≤ (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * j) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact h1.trans h2
    simp only [F, G1, G2, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
      one_pow, Nat.abs_cast, one_div]
    rw [abs_of_pos Real.pi_pos]
    have hden_le : (((2 * k + 2 * j + 1).factorial : ℕ) : ℝ)⁻¹ ≤
        (((2 * k).factorial : ℝ) * ((2 * j).factorial : ℝ))⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast hfac_ineq
    calc (((2 * k + 2 * j + 1).factorial : ℕ) : ℝ)⁻¹ * (((k + j).choose k : ℕ) : ℝ) *
          (Real.pi * |x|) ^ (2 * k) * (Real.pi * |(l : ℝ)|) ^ (2 * j)
      _ ≤ (((2 * k).factorial : ℝ) * ((2 * j).factorial : ℝ))⁻¹ *
            ((2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (2 * j)) *
            (Real.pi * |x|) ^ (2 * k) * (Real.pi * |(l : ℝ)|) ^ (2 * j) := by
          gcongr
      _ = ((2 * Real.pi * |x|) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
            ((2 * Real.pi * |(l : ℝ)|) ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
          rw [mul_pow, mul_pow]
          ring
  have hF_c :
      (∑' k : ℕ, ∑' j : ℕ, ((-1 : ℂ) ^ (k + j) / (((2 * k + 2 * j + 1).factorial : ℕ) : ℂ)) *
          ((((k + j).choose k : ℕ) : ℂ)) *
          (((Real.pi * x) ^ (2 * k) : ℝ) : ℂ) * (((Real.pi * (l : ℝ)) ^ (2 * j) : ℝ) : ℂ)) =
        (((∑' k : ℕ, ∑' j : ℕ, F (k, j)) : ℝ) : ℂ) := by
    simp only [F, Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ tsum_congr fun j ↦ ?_
    push_cast
    ring
  rw [hF_c]
  congr 1
  rw [← hF_sum.tsum_prod' hF_sum.prod_factor,
    ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F]
  have hF_sig : Summable fun s : Σ m : ℕ, Finset.antidiagonal m ↦ F (s.2 : ℕ × ℕ) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hF_sum
  simp only [Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [hF_sig.tsum_sigma' fun m ↦ (hasSum_fintype _).summable]
  have hdiag : ∀ m : ℕ,
      (∑' s : Finset.antidiagonal m, F (s : ℕ × ℕ)) =
        (-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ) *
          ((Real.pi * (l : ℝ)) ^ 2 + (Real.pi * x) ^ 2) ^ m := by
    intro m
    rw [tsum_fintype, Finset.sum_coe_sort (Finset.antidiagonal m) F,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k j ↦ F (k, j)) m]
    have hsub : ∀ k ∈ Finset.range (m + 1),
        F (k, m - k) =
          ((-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ)) *
            (((Real.pi * x) ^ 2) ^ k * ((Real.pi * (l : ℝ)) ^ 2) ^ (m - k) *
              (m.choose k : ℝ)) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hmk : k + (m - k) = m := Nat.add_sub_cancel' hkm
      simp only [F]
      rw [hmk, show 2 * k + 2 * (m - k) + 1 = 2 * m + 1 by omega, pow_mul, pow_mul]
      ring
    rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum, ← add_pow]
    ring
  simp_rw [hdiag]
  have hs := hasSum_sinc_sq_add (Real.pi * (l : ℝ)) (Real.pi * x)
  have harg : Real.sqrt ((Real.pi * (l : ℝ)) ^ 2 + (Real.pi * x) ^ 2) =
      Real.pi * Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) := by
    rw [show (Real.pi * (l : ℝ)) ^ 2 + (Real.pi * x) ^ 2 =
      Real.pi ^ 2 * ((l : ℝ) ^ 2 + x ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]
  rw [harg] at hs
  exact hs.tsum_eq

private lemma abs_sinc_pi_sqrt_add_sq_le (x : ℝ) {l : ℤ} (hl : l ≠ 0) :
    |Real.sinc (Real.pi * Real.sqrt ((l : ℝ) ^ 2 + x ^ 2))| ≤ (x ^ 2 / 2) / (l : ℝ) ^ 2 := by
  have hl_pos : (0 : ℝ) < |(l : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hl)
  have hr_ge : |(l : ℝ)| ≤ Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
  have hr_pos : 0 < Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) := lt_of_lt_of_le hl_pos hr_ge
  have hpir_pos : 0 < Real.pi * Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) := mul_pos Real.pi_pos hr_pos
  rw [Real.sinc_of_ne_zero hpir_pos.ne', abs_div, abs_of_pos hpir_pos]
  have hsin_eq : |Real.sin (Real.pi * Real.sqrt ((l : ℝ) ^ 2 + x ^ 2))| =
      |Real.sin (Real.pi * (Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) - |(l : ℝ)|))| := by
    have hn : |(l : ℝ)| = (l.natAbs : ℝ) := by
      rcases Int.natAbs_eq l with h | h
      · conv_lhs => rw [h]
        simp
      · conv_lhs => rw [h]
        simp
    have hpi_n : Real.pi * |(l : ℝ)| = (l.natAbs : ℝ) * Real.pi := by rw [hn]; ring
    have hsplit : Real.pi * Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) =
        Real.pi * (Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) - |(l : ℝ)|) + (l.natAbs : ℝ) * Real.pi := by
      linear_combination hpi_n
    rw [hsplit, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hsin_le : |Real.sin (Real.pi * Real.sqrt ((l : ℝ) ^ 2 + x ^ 2))| ≤
      Real.pi * (Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) - |(l : ℝ)|) := by
    rw [hsin_eq]
    calc |Real.sin (Real.pi * (Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) - |(l : ℝ)|))|
      _ ≤ |Real.pi * (Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) - |(l : ℝ)|)| := Real.abs_sin_le_abs
      _ = Real.pi * (Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) - |(l : ℝ)|) :=
          abs_of_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hr_ge))
  have hdiff_le : Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) - |(l : ℝ)| ≤ x ^ 2 / (2 * |(l : ℝ)|) := by
    have hsum_pos : 0 < Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) + |(l : ℝ)| := by positivity
    have hsq_diff : (Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) - |(l : ℝ)|) *
        (Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) + |(l : ℝ)|) = x ^ 2 := by
      have h1 : Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) ^ 2 = (l : ℝ) ^ 2 + x ^ 2 :=
        Real.sq_sqrt (by positivity)
      have h2 : |(l : ℝ)| ^ 2 = (l : ℝ) ^ 2 := sq_abs (l : ℝ)
      linear_combination h1 - h2
    have h2l_le : 2 * |(l : ℝ)| ≤ Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) + |(l : ℝ)| := by linarith
    calc Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) - |(l : ℝ)|
      _ = x ^ 2 / (Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) + |(l : ℝ)|) :=
          eq_div_of_mul_eq hsum_pos.ne' hsq_diff
      _ ≤ x ^ 2 / (2 * |(l : ℝ)|) :=
          div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) h2l_le
  have hnum_le : |Real.sin (Real.pi * Real.sqrt ((l : ℝ) ^ 2 + x ^ 2))| ≤
      Real.pi * (x ^ 2 / (2 * |(l : ℝ)|)) :=
    hsin_le.trans (mul_le_mul_of_nonneg_left hdiff_le Real.pi_pos.le)
  have hden_le : Real.pi * |(l : ℝ)| ≤ Real.pi * Real.sqrt ((l : ℝ) ^ 2 + x ^ 2) :=
    mul_le_mul_of_nonneg_left hr_ge Real.pi_pos.le
  calc |Real.sin (Real.pi * Real.sqrt ((l : ℝ) ^ 2 + x ^ 2))| /
        (Real.pi * Real.sqrt ((l : ℝ) ^ 2 + x ^ 2))
    _ ≤ (Real.pi * (x ^ 2 / (2 * |(l : ℝ)|))) / (Real.pi * |(l : ℝ)|) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_le
    _ = (x ^ 2 / 2) / (l : ℝ) ^ 2 := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        rw [← sq_abs (l : ℝ)]
        field_simp [hpi, hl_pos.ne']

private lemma hasSum_nat_two_mul_of_hasSum_int_even {f : ℤ → ℝ} {L : ℝ}
    (hf : HasSum f L) (heven : ∀ n : ℕ, f (-((n + 1 : ℕ) : ℤ)) = f ((n + 1 : ℕ) : ℤ)) :
    HasSum (fun n : ℕ ↦ 2 * f ((n + 1 : ℕ) : ℤ)) (L - f 0) := by
  have hsum_nat : Summable (fun n : ℕ ↦ 2 * f ((n + 1 : ℕ) : ℤ)) := by
    have hs : Summable (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ)) :=
      hf.summable.comp_injective fun a b h ↦ by omega
    exact hs.mul_left 2
  rw [Summable.hasSum_iff_tendsto_nat hsum_nat]
  have hpart : ∀ N : ℕ,
      ∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f l =
        f 0 + ∑ n ∈ Finset.range N, 2 * f ((n + 1 : ℕ) : ℤ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      let negN : ℤ := -((N + 1 : ℕ) : ℤ)
      let posN : ℤ := ((N + 1 : ℕ) : ℤ)
      have hdisj : Disjoint (Finset.Icc (-(N : ℤ)) (N : ℤ)) ({negN, posN} : Finset ℤ) := by
        rw [Finset.disjoint_left]
        intro x hx hx2
        rw [Finset.mem_Icc] at hx
        rcases Finset.mem_insert.mp hx2 with rfl | hx2
        · dsimp [negN] at *; omega
        · rw [Finset.mem_singleton] at hx2
          dsimp [posN] at *; omega
      have hunion : Finset.Icc negN posN =
          Finset.Icc (-(N : ℤ)) (N : ℤ) ∪ {negN, posN} := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          negN, posN]
        omega
      have hpair : negN ≠ posN := by dsimp [negN, posN]; omega
      rw [show Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) = Finset.Icc negN posN by rfl,
        hunion, Finset.sum_union hdisj, Finset.sum_pair hpair,
        show f negN = f posN from heven N, ih, Finset.sum_range_succ]
      ring
  have htend_icc : Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f l)
      atTop (𝓝 L) := by
    have hcof : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro s
      refine ⟨s.sup Int.natAbs, fun N hN x hx ↦ Finset.mem_Icc.mpr ?_⟩
      have hle : x.natAbs ≤ s.sup Int.natAbs := Finset.le_sup hx
      omega
    exact hf.comp hcof
  have hsub : Tendsto (fun N : ℕ ↦ (∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f l) - f 0)
      atTop (𝓝 (L - f 0)) := htend_icc.sub_const (f 0)
  refine hsub.congr fun N ↦ ?_
  rw [hpart N]
  ring

/-- **Scattering Sinc Series Identity**: for every $x \in \mathbb{R}$,
$$\mathrm{sinc}(\pi x) + 2 \sum_{l=1}^{\infty} (-1)^l \mathrm{sinc}\!\left(\pi \sqrt{l^2 +
x^2}\right) = 1,$$
stated in `HasSum` form over $l \in \mathbb{N}$ (indexed by $l + 1 \ge 1$). -/
theorem hasSum_sinc_sqrt_identity (x : ℝ) :
    HasSum (fun l : ℕ ↦ 2 * (-1 : ℝ) ^ (l + 1) *
        Real.sinc (Real.pi * Real.sqrt (((l + 1 : ℕ) : ℝ) ^ 2 + x ^ 2)))
      (1 - Real.sinc (Real.pi * x)) := by
  have hT : Fact (0 < (2 : ℝ)) := ⟨(two_pos : (0 : ℝ) < 2)⟩
  have hab : (-1 : ℝ) + 2 = 1 := by norm_num
  have hper : sincKernel x (-1) = sincKernel x (-1 + 2) := by
    rw [hab, sincKernel_neg_one, sincKernel_one]
  have hcont : Continuous (AddCircle.liftIoc (2 : ℝ) (-1) (sincKernel x)) :=
    AddCircle.liftIoc_continuous hper (by simpa [hab] using continuousOn_sincKernel x)
  let G : C(AddCircle (2 : ℝ), ℂ) := ⟨AddCircle.liftIoc (2 : ℝ) (-1) (sincKernel x), hcont⟩
  have hcoeff : ∀ l : ℤ, fourierCoeff G l =
      ((Real.sinc (Real.pi * Real.sqrt ((l : ℝ) ^ 2 + x ^ 2)) : ℝ) : ℂ) := by
    intro l
    change fourierCoeff (AddCircle.liftIoc (2 : ℝ) (-1) (sincKernel x)) l = _
    rw [fourierCoeff_liftIoc_eq]
    simpa [show (-1 : ℝ) + 2 = 1 by norm_num] using fourierCoeffOn_sincKernel x l
  have hsum_coeff : Summable (fourierCoeff G) := by
    have hp : Summable (fun l : ℤ ↦ (x ^ 2 / 2) * (1 / (l : ℝ) ^ 2)) :=
      (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (x ^ 2 / 2)
    refine Summable.of_norm_bounded_eventually hp ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℤ)).subset fun l hl ↦ ?_
    rw [Set.mem_singleton_iff]
    by_contra hl0
    exact hl (by
      rw [hcoeff l, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_one_div]
      exact abs_sinc_pi_sqrt_add_sq_le x hl0)
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff ((1 : ℝ) : AddCircle (2 : ℝ))
  have hG1 : G ((1 : ℝ) : AddCircle (2 : ℝ)) = 1 := by
    change AddCircle.liftIoc (2 : ℝ) (-1) (sincKernel x) ((1 : ℝ) : AddCircle (2 : ℝ)) = 1
    rw [AddCircle.liftIoc_coe_apply (by norm_num : (1 : ℝ) ∈ Ioc (-1 : ℝ) (-1 + 2)), sincKernel_one]
  have hterm : ∀ l : ℤ,
      fourierCoeff G l • fourier l ((1 : ℝ) : AddCircle (2 : ℝ)) =
        ((((-1 : ℝ) ^ l.natAbs *
          Real.sinc (Real.pi * Real.sqrt ((l : ℝ) ^ 2 + x ^ 2))) : ℝ) : ℂ) := by
    intro l
    rw [hcoeff l, smul_eq_mul, fourier_coe_apply]
    have hexp :
        2 * ↑Real.pi * Complex.I * ↑l * ↑(1 : ℝ) / ↑(2 : ℝ) = ↑l * (↑Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hsign : (-1 : ℂ) ^ l = ((((-1 : ℝ) ^ l.natAbs : ℝ) : ℂ)) := by
      rcases Int.natAbs_eq l with hl_eq | hl_eq
      · conv_lhs => rw [hl_eq, zpow_natCast]
        push_cast; rfl
      · conv_lhs => rw [hl_eq, zpow_neg, zpow_natCast, ← inv_pow]
        have hinv : (-1 : ℂ)⁻¹ = -1 := by norm_num
        rw [hinv]
        push_cast; rfl
    rw [hsign]
    push_cast
    ring
  simp_rw [hterm, hG1] at hpt
  have hre : HasSum (fun l : ℤ ↦ (-1 : ℝ) ^ l.natAbs *
      Real.sinc (Real.pi * Real.sqrt ((l : ℝ) ^ 2 + x ^ 2))) 1 := by
    have hre' := Complex.reCLM.hasSum hpt
    simp only [Complex.reCLM_apply, Complex.ofReal_re, Complex.one_re] at hre'
    exact hre'
  have hzero :
      (-1 : ℝ) ^ (0 : ℤ).natAbs * Real.sinc (Real.pi * Real.sqrt (((0 : ℤ) : ℝ) ^ 2 + x ^ 2)) =
        Real.sinc (Real.pi * x) := by
    simp only [Int.natAbs_zero, pow_zero, one_mul, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, Real.sqrt_sq_eq_abs]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, mul_neg, Real.sinc_neg]
  have hcomb := hasSum_nat_two_mul_of_hasSum_int_even hre fun n ↦ by
    simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, neg_sq]
  rw [hzero] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  simp only [Int.natAbs_natCast, Int.cast_natCast]
  ring

/-- Series form of the scattering sinc identity:
$$\mathrm{sinc}(\pi x) + 2 \sum_{l=1}^{\infty} (-1)^l \mathrm{sinc}\!\left(\pi \sqrt{l^2 +
x^2}\right) = 1.$$ -/
theorem tsum_sinc_sqrt_identity (x : ℝ) :
    Real.sinc (Real.pi * x) +
        2 * ∑' l : ℕ, (-1 : ℝ) ^ (l + 1) *
          Real.sinc (Real.pi * Real.sqrt (((l + 1 : ℕ) : ℝ) ^ 2 + x ^ 2)) = 1 := by
  have hs := (hasSum_sinc_sqrt_identity x).tsum_eq
  have hmul :
      (∑' l : ℕ, 2 * (-1 : ℝ) ^ (l + 1) *
          Real.sinc (Real.pi * Real.sqrt (((l + 1 : ℕ) : ℝ) ^ 2 + x ^ 2))) =
        2 * ∑' l : ℕ, (-1 : ℝ) ^ (l + 1) *
          Real.sinc (Real.pi * Real.sqrt (((l + 1 : ℕ) : ℝ) ^ 2 + x ^ 2)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun l ↦ by ring
  linarith

/-- Explicit sine-quotient form of the scattering sinc identity for all $x \ne 0$:
$$\frac{\sin(\pi x)}{\pi x} + 2 \sum_{l=1}^{\infty}
\frac{(-1)^l \sin\!\left(\pi \sqrt{l^2 + x^2}\right)}{\pi \sqrt{l^2 + x^2}} = 1.$$ -/
theorem sin_div_pi_mul_add_two_mul_tsum_eq_one {x : ℝ} (hx : x ≠ 0) :
    Real.sin (Real.pi * x) / (Real.pi * x) +
        2 * ∑' l : ℕ, (-1 : ℝ) ^ (l + 1) *
          Real.sin (Real.pi * Real.sqrt (((l + 1 : ℕ) : ℝ) ^ 2 + x ^ 2)) /
            (Real.pi * Real.sqrt (((l + 1 : ℕ) : ℝ) ^ 2 + x ^ 2)) = 1 := by
  have hp : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
  have hterm : ∀ l : ℕ,
      (-1 : ℝ) ^ (l + 1) * Real.sin (Real.pi * Real.sqrt (((l + 1 : ℕ) : ℝ) ^ 2 + x ^ 2)) /
          (Real.pi * Real.sqrt (((l + 1 : ℕ) : ℝ) ^ 2 + x ^ 2)) =
        (-1 : ℝ) ^ (l + 1) * Real.sinc (Real.pi * Real.sqrt (((l + 1 : ℕ) : ℝ) ^ 2 + x ^ 2)) := by
    intro l
    have hr : Real.pi * Real.sqrt (((l + 1 : ℕ) : ℝ) ^ 2 + x ^ 2) ≠ 0 := by positivity
    rw [Real.sinc_of_ne_zero hr, mul_div_assoc]
  simp_rw [hterm]
  rw [← Real.sinc_of_ne_zero hp]
  exact tsum_sinc_sqrt_identity x

end Papers.arxiv_2502_09633
