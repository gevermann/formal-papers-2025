module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Larry Wasserman, Sivaraman
   Balakrishnan, "Testing Random Effects for Binomial Data", arXiv:2504.13977,
   https://arxiv.org/abs/2504.13977. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2504_13977.Model

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Chebyshev-to-Bernstein Basis Conversion and Coefficient Bounds

Formalization of direct degree-`t` Bernstein approximation, shifted Chebyshev polynomials on
`[0, 1]`, Chebyshev-to-Bernstein basis conversion, and Proposition `prop:coeff_bound` (combining
Rababah's Chu–Vandermonde bound and Vinayak et al. Lemma 4.4 saddle-point bound) for Lucas Kania,
Larry Wasserman, and Sivaraman Balakrishnan, *Testing Random Effects for Binomial Data*
(`arXiv:2504.13977`, Section 3.2 and Appendix B).

## Main declarations

* Direct degree-`t` Bernstein approximation for `1`-Lipschitz functions:
  `bernsteinApproximation_lipschitz_error` and `bernsteinApproximation_lipschitz_error_two`.
* Shifted Chebyshev polynomials and Chebyshev-to-Bernstein basis conversion:
  `shiftedChebyshev`, `chebBernsteinCoeff`, `shiftedChebyshev_eval_eq_sum_bernstein`.
* Rababah / Chu–Vandermonde and Vinayak et al. Lemma 4.4 coefficient bounds:
  `choose_two_mul_le_pow_mul_choose`, `abs_chebBernsteinCoeff_le_two_pow`,
  `abs_chebBernsteinCoeff_le_exp`, `prop_coeff_bound`, and `prop_coeff_bound_of_half`.
-/

@[expose] public section

namespace Papers.arxiv_2504_13977

open MeasureTheory Set Finset
open scoped unitInterval BigOperators

noncomputable section

/-! ### Direct Degree-`t` Bernstein Approximation for `1`-Lipschitz Functions -/

/-- Direct degree-`t` Bernstein operator error bound for a `1`-Lipschitz function on `[0, 1]`. -/
theorem bernsteinApproximation_lipschitz_error {t : ℕ} (ht : 1 ≤ t)
    {f : unitInterval → ℝ} (hf : LipschitzWith 1 f) (x : unitInterval) :
    |f x - ∑ j : Fin (t + 1), f (bernstein.z j) * bernsteinBasis t j (x : ℝ)| ≤
      1 / (2 * Real.sqrt t) := by
  have ht0 : t ≠ 0 := by omega
  have htpos : (0 : ℝ) < t := by positivity
  simp_rw [show ∀ j : Fin (t + 1), bernsteinBasis t j (x : ℝ) = bernstein t j x from
    fun j ↦ by rw [bernsteinBasis_apply, bernstein_apply]]
  have hsum : f x - ∑ j : Fin (t + 1), f (bernstein.z j) * bernstein t j x =
      ∑ j : Fin (t + 1), (f x - f (bernstein.z j)) * bernstein t j x := by
    conv_lhs => rw [← mul_one (f x), ← bernstein.probability t x]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  have htri : |∑ j : Fin (t + 1), (f x - f (bernstein.z j)) * bernstein t j x| ≤
      ∑ j : Fin (t + 1), |(x : ℝ) - (bernstein.z j : ℝ)| * bernstein t j x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg bernstein_nonneg]
    have hlip := hf.dist_le_mul x (bernstein.z j)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hlip
    exact mul_le_mul_of_nonneg_right hlip bernstein_nonneg
  let u : Fin (t + 1) → ℝ := fun j ↦ |(x : ℝ) - (bernstein.z j : ℝ)| * √(bernstein t j x)
  let v : Fin (t + 1) → ℝ := fun j ↦ √(bernstein t j x)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simp_rw [show ∀ j, u j * v j = |(x : ℝ) - (bernstein.z j : ℝ)| * bernstein t j x from fun j ↦ by
      dsimp [u, v]; rw [mul_assoc, Real.mul_self_sqrt bernstein_nonneg],
    show ∀ j, u j ^ 2 = ((x : ℝ) - (bernstein.z j : ℝ)) ^ 2 * bernstein t j x from fun j ↦ by
      dsimp [u]; rw [mul_pow, sq_abs, Real.sq_sqrt bernstein_nonneg],
    show ∀ j, v j ^ 2 = bernstein t j x from fun j ↦ Real.sq_sqrt bernstein_nonneg,
    bernstein.variance ht0 x, bernstein.probability t x, mul_one] at hcs
  have hmu : (x : ℝ) * (1 - x) ≤ 1 / 4 := by simpa [muVal_apply] using muVal_le_quarter (x : ℝ)
  have hpow := pow_le_pow_left₀ (abs_nonneg _) htri 2
  have hdiv : (x : ℝ) * (1 - x) / t ≤ 1 / (4 * (t : ℝ)) := by
    calc (x : ℝ) * (1 - x) / t ≤ (1 / 4) / t := div_le_div_of_nonneg_right hmu htpos.le
      _ = 1 / (4 * (t : ℝ)) := by ring
  have hsq2 : (1 / (2 * Real.sqrt t)) ^ 2 = 1 / (4 * (t : ℝ)) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt htpos.le]; ring
  exact le_of_sq_le_sq (by linarith) (by positivity)

/-- Coarse `2 / √t` direct Bernstein error bound for a `1`-Lipschitz function on `[0, 1]`. -/
theorem bernsteinApproximation_lipschitz_error_two {t : ℕ} (ht : 1 ≤ t)
    {f : unitInterval → ℝ} (hf : LipschitzWith 1 f) (x : unitInterval) :
    |f x - ∑ j : Fin (t + 1), f (bernstein.z j) * bernsteinBasis t j (x : ℝ)| ≤
      2 / Real.sqrt t := by
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by positivity)
  refine (bernsteinApproximation_lipschitz_error ht hf x).trans ?_
  rw [div_le_div_iff₀ (by positivity) hsqrt]; nlinarith

/-- Nodewise coefficient bound `|f (j / t)| ≤ 1` when `f 0 = 0`. -/
theorem abs_eval_bernstein_z_le_one_of_zero {t : ℕ} {f : unitInterval → ℝ}
    (hf : LipschitzWith 1 f) (hf0 : f 0 = 0) (j : Fin (t + 1)) :
    |f (bernstein.z j)| ≤ 1 := by
  have h := hf.dist_le_mul (bernstein.z j) 0
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, hf0, sub_zero, Real.dist_eq,
    show ((0 : unitInterval) : ℝ) = 0 by rfl, sub_zero, abs_of_nonneg (bernstein.z j).2.1] at h
  exact h.trans (bernstein.z j).2.2

/-- Nodewise coefficient bound `|f (j / t)| ≤ 1` when `f (1 / 2) = 0`. -/
theorem abs_eval_bernstein_z_le_one_of_mid {t : ℕ} {f : unitInterval → ℝ}
    (hf : LipschitzWith 1 f) (hf0 : f ⟨1 / 2, by norm_num⟩ = 0) (j : Fin (t + 1)) :
    |f (bernstein.z j)| ≤ 1 := by
  have h := hf.dist_le_mul (bernstein.z j) ⟨1 / 2, by norm_num⟩
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, hf0, sub_zero, Real.dist_eq] at h
  exact h.trans (abs_le.mpr ⟨by linarith [(bernstein.z j).2.1], by linarith [(bernstein.z j).2.2]⟩)

/-! ### Shifted Chebyshev Polynomials and Chebyshev-to-Bernstein Conversion -/

/-- Shifted Chebyshev polynomial `T_m(2x - 1)` of degree `m` on `[0, 1]`. -/
def shiftedChebyshev (m : ℕ) : Polynomial ℝ :=
  (Polynomial.Chebyshev.T ℝ (m : ℤ)).comp (2 * Polynomial.X - 1)

/-- Unfolding lemma for `shiftedChebyshev`. -/
theorem shiftedChebyshev_def (m : ℕ) :
    shiftedChebyshev m = (Polynomial.Chebyshev.T ℝ (m : ℤ)).comp (2 * Polynomial.X - 1) := rfl

/-- Degree bound `natDegree (shiftedChebyshev m) ≤ m`. -/
theorem shiftedChebyshev_natDegree_le (m : ℕ) : (shiftedChebyshev m).natDegree ≤ m := by
  rw [shiftedChebyshev_def]
  refine Polynomial.natDegree_comp_le.trans ?_
  have hT : (Polynomial.Chebyshev.T ℝ (m : ℤ)).natDegree = m := by
    simp [Polynomial.Chebyshev.natDegree_T]
  have hlin : (2 * Polynomial.X - 1 : Polynomial ℝ).natDegree ≤ 1 := by compute_degree!
  simpa [hT] using Nat.mul_le_mul_left m hlin

/-- Trigonometric evaluation `(shiftedChebyshev m).eval ((1 + cos θ) / 2) = cos (m * θ)`. -/
theorem shiftedChebyshev_eval_cos (m : ℕ) (θ : ℝ) :
    (shiftedChebyshev m).eval ((1 + Real.cos θ) / 2) = Real.cos ((m : ℝ) * θ) := by
  rw [shiftedChebyshev_def, Polynomial.eval_comp,
    show (2 * Polynomial.X - 1 : Polynomial ℝ).eval ((1 + Real.cos θ) / 2) = Real.cos θ by
      simp; ring]
  simp [Polynomial.Chebyshev.T_real_cos]

/-- Uniform bound `|(shiftedChebyshev m).eval x| ≤ 1` on `[0, 1]`. -/
theorem abs_shiftedChebyshev_eval_le_one (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(shiftedChebyshev m).eval x| ≤ 1 := by
  set θ := Real.arccos (2 * x - 1)
  have hcos : Real.cos θ = 2 * x - 1 := Real.cos_arccos (by linarith) (by linarith)
  rw [show x = (1 + Real.cos θ) / 2 by linarith, shiftedChebyshev_eval_cos]
  exact Real.abs_cos_le_one _

/-- Helper identity `(a + b) ^ (2 * m) + (a - b) ^ (2 * m)` keeping only even binomial terms. -/
private lemma pow_two_mul_add_sub_eq (a b : ℂ) (m : ℕ) :
    (a + b) ^ (2 * m) + (a - b) ^ (2 * m) =
      2 * ∑ l ∈ Finset.range (m + 1),
        ((2 * m).choose (2 * l) : ℂ) * a ^ (2 * (m - l)) * b ^ (2 * l) := by
  rw [add_comm a b, sub_eq_add_neg, add_comm a (-b), add_pow, add_pow, ← Finset.sum_add_distrib]
  have hterm (s : ℕ) : b ^ s * a ^ (2 * m - s) * ((2 * m).choose s : ℂ) +
      (-b) ^ s * a ^ (2 * m - s) * ((2 * m).choose s : ℂ) =
      if Even s then 2 * (((2 * m).choose s : ℂ) * a ^ (2 * m - s) * b ^ s) else 0 := by
    rcases Nat.even_or_odd s with ⟨l, rfl⟩ | ho
    · simp only [show Even (l + l) from ⟨l, rfl⟩, ↓reduceIte]
      rw [neg_eq_neg_one_mul, mul_pow, show l + l = 2 * l by omega, pow_mul (-1 : ℂ) 2 l]
      norm_num; ring
    · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte]
      rw [neg_eq_neg_one_mul, mul_pow, ho.neg_one_pow]; ring
  simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]; congr 1
  refine Finset.sum_nbij' (· / 2) (2 * ·)
    (fun s hs ↦ Finset.mem_range.mpr (by rw [Finset.mem_filter, Finset.mem_range] at hs; omega))
    (fun l hl ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hl; omega), even_two_mul l⟩)
    (fun s hs ↦ by rw [Finset.mem_filter] at hs; rcases hs.2 with ⟨l, rfl⟩; omega)
    (fun _ _ ↦ by omega) (fun s hs ↦ by
      rw [Finset.mem_filter] at hs; rcases hs.2 with ⟨l, rfl⟩
      rw [show l + l = 2 * l by omega, Nat.mul_div_right _ (by norm_num),
        show 2 * m - 2 * l = 2 * (m - l) by omega])

/-- Auxiliary identity for the real part of `(cos φ + I * sin φ) ^ (2 * m)`. -/
private lemma re_cos_add_I_sin_pow_two_mul (m : ℕ) (φ : ℝ) :
    (((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) ^ (2 * m)).re =
      ∑ l ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - l) * ((2 * m).choose (2 * l) : ℝ) *
          (Real.cos φ ^ 2) ^ l * (1 - Real.cos φ ^ 2) ^ (m - l) := by
  let z : ℂ := (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)
  have hstar : star z = (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) := by
    apply Complex.ext <;> simp [z]
  have hre : ((z ^ (2 * m) + (star z) ^ (2 * m)).re) = 2 * (z ^ (2 * m)).re := by
    rw [← star_pow, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have hpow : z ^ (2 * m) + (star z) ^ (2 * m) =
      (Complex.I * (Real.sin φ : ℂ) + (Real.cos φ : ℂ)) ^ (2 * m) +
        (Complex.I * (Real.sin φ : ℂ) - (Real.cos φ : ℂ)) ^ (2 * m) := by
    rw [show Complex.I * (Real.sin φ : ℂ) + (Real.cos φ : ℂ) = z by dsimp [z]; ring,
      show Complex.I * (Real.sin φ : ℂ) - (Real.cos φ : ℂ) = -(star z) by rw [hstar]; ring,
      neg_eq_neg_one_mul, mul_pow, pow_mul (-1 : ℂ) 2 m]; norm_num
  rw [hpow, pow_two_mul_add_sub_eq] at hre
  refine mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) ?_
  rw [← hre, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_pow, pow_mul Complex.I 2 (m - l), Complex.I_sq, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, show (((2 * m).choose (2 * l) : ℂ) * ((-1 : ℂ) ^ (m - l) *
        (Real.sin φ ^ (2 * (m - l)) : ℝ)) * (Real.cos φ ^ (2 * l) : ℝ)) =
      (((-1 : ℝ) ^ (m - l) * ((2 * m).choose (2 * l) : ℝ) * (Real.cos φ ^ 2) ^ l *
        (1 - Real.cos φ ^ 2) ^ (m - l) : ℝ) : ℂ) by
      push_cast
      rw [pow_mul (Complex.cos (φ : ℂ)) 2 l, pow_mul (Complex.sin (φ : ℂ)) 2 (m - l),
        Complex.sin_sq]
      ring,
    Complex.ofReal_re]

/-- Binomial-form evaluation of `shiftedChebyshev m` on all of `ℝ`. -/
theorem shiftedChebyshev_eval_eq_sum_binomial (m : ℕ) (x : ℝ) :
    (shiftedChebyshev m).eval x =
      ∑ l ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - l) * ((2 * m).choose (2 * l) : ℝ) * x ^ l * (1 - x) ^ (m - l) := by
  let q : Polynomial ℝ := ∑ l ∈ Finset.range (m + 1),
    Polynomial.C ((-1 : ℝ) ^ (m - l) * ((2 * m).choose (2 * l) : ℝ)) *
      Polynomial.X ^ l * (1 - Polynomial.X) ^ (m - l)
  have hpoly : shiftedChebyshev m = q := by
    refine Polynomial.eq_of_infinite_eval_eq (shiftedChebyshev m) q
      ((Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).mono fun y hy ↦ ?_)
    set φ : ℝ := Real.arccos (Real.sqrt y)
    have hycos : y = Real.cos φ ^ 2 := by
      rw [Real.cos_arccos (by linarith [Real.sqrt_nonneg y]) (Real.sqrt_le_one.mpr hy.2),
        Real.sq_sqrt hy.1]
    have hlhs : (shiftedChebyshev m).eval y = Real.cos ((2 * m : ℝ) * φ) := by
      rw [show y = (1 + Real.cos (2 * φ)) / 2 by rw [Real.cos_two_mul, hycos]; ring,
        shiftedChebyshev_eval_cos]; congr 1; ring
    have hdemoivre : (((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) ^ (2 * m)).re =
        Real.cos ((2 * m : ℝ) * φ) := by
      rw [show (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ) =
          Complex.exp ((φ : ℂ) * Complex.I) by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring,
        ← Complex.exp_nat_mul, show ((2 * m : ℕ) : ℂ) * ((φ : ℂ) * Complex.I) =
          (((2 * m : ℝ) * φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have hrhs : q.eval y = (((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) ^ (2 * m)).re := by
      rw [re_cos_add_I_sin_pow_two_mul, ← hycos]; simp [q, Polynomial.eval_finsetSum, mul_assoc]
    rw [Set.mem_ofPred_eq, hlhs, hrhs, hdemoivre]
  simpa [q, Polynomial.eval_finsetSum, mul_assoc] using congrArg (Polynomial.eval x) hpoly

/-- Shifted Chebyshev polynomial `T_m(2x - 1)` expanded in the degree-`m` Bernstein basis. -/
theorem shiftedChebyshev_eq_sum_bernstein_deg_self (m : ℕ) :
    shiftedChebyshev m =
      ∑ l ∈ Finset.range (m + 1),
        Polynomial.C ((-1 : ℝ) ^ (m - l) * ((2 * m).choose (2 * l) : ℝ) / (m.choose l : ℝ)) *
          bernsteinPolynomial ℝ m l := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun x _ ↦ ?_)
  simp only [Set.mem_ofPred_eq, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    bernsteinPolynomial, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, shiftedChebyshev_eval_eq_sum_binomial]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hch : (m.choose l : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).ne'
  field_simp [hch]

/-- Chebyshev-to-Bernstein conversion coefficient `C_{t, m, j}` for expanding `T_m(2x - 1)` in
the degree-`t` Bernstein basis. -/
def chebBernsteinCoeff (t m j : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc (j + m - t) (min j m),
    (-1 : ℝ) ^ (m - l) * ((2 * m).choose (2 * l) : ℝ) * ((t - m).choose (j - l) : ℝ) /
      (t.choose j : ℝ)

/-- Unfolding lemma for `chebBernsteinCoeff`. -/
theorem chebBernsteinCoeff_def (t m j : ℕ) :
    chebBernsteinCoeff t m j =
      ∑ l ∈ Finset.Icc (j + m - t) (min j m),
        (-1 : ℝ) ^ (m - l) * ((2 * m).choose (2 * l) : ℝ) * ((t - m).choose (j - l) : ℝ) /
          (t.choose j : ℝ) := rfl

/-- Boundary value `chebBernsteinCoeff t m 0 = (-1) ^ m` when `m ≤ t`. -/
@[simp]
theorem chebBernsteinCoeff_zero_right {t m : ℕ} (hmt : m ≤ t) :
    chebBernsteinCoeff t m 0 = (-1 : ℝ) ^ m := by
  rw [chebBernsteinCoeff_def, zero_add, Nat.sub_eq_zero_of_le hmt, Nat.zero_min, Finset.Icc_self,
    Finset.sum_singleton]; simp

/-- Boundary value `chebBernsteinCoeff t m t = 1` for `m ≤ t`. -/
@[simp]
theorem chebBernsteinCoeff_self_right {t m : ℕ} (hmt : m ≤ t) :
    chebBernsteinCoeff t m t = 1 := by
  rw [chebBernsteinCoeff_def, show t + m - t = m by omega, min_eq_right hmt, Finset.Icc_self,
    Finset.sum_singleton]; simp

/-- Diagonal value `chebBernsteinCoeff m m j` when `m = t`. -/
theorem chebBernsteinCoeff_diag {m j : ℕ} (hjm : j ≤ m) :
    chebBernsteinCoeff m m j =
      (-1 : ℝ) ^ (m - j) * ((2 * m).choose (2 * j) : ℝ) / (m.choose j : ℝ) := by
  rw [chebBernsteinCoeff_def, Nat.add_sub_cancel, min_eq_left hjm, Finset.Icc_self,
    Finset.sum_singleton]; simp

/-- Polynomial-level Chebyshev-to-Bernstein expansion at degree `t ≥ m`. -/
theorem shiftedChebyshev_eq_sum_bernsteinPolynomial {t m : ℕ} (hmt : m ≤ t) :
    shiftedChebyshev m =
      ∑ j ∈ Finset.Iic t, Polynomial.C (chebBernsteinCoeff t m j) * bernsteinPolynomial ℝ t j := by
  let c : ℕ → ℝ := fun l ↦
    (-1 : ℝ) ^ (m - l) * ((2 * m).choose (2 * l) : ℝ) / (m.choose l : ℝ)
  have h1' : shiftedChebyshev m = ∑ l ∈ Finset.range (m + 1), c l • bernsteinPolynomial ℝ m l := by
    rw [shiftedChebyshev_eq_sum_bernstein_deg_self m]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [c, Algebra.smul_def]
  rw [h1', Polynomial.sum_bernsteinPolynomial_degree_elevation (K := ℝ) hmt c,
    ← Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def, ← Polynomial.C_eq_algebraMap]; congr 2
  rw [chebBernsteinCoeff_def, show Finset.Icc (j + m - t) (min j m) =
      (Finset.range (min m j + 1)).filter (fun l ↦ j + m - t ≤ l) by
    ext l; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlm : l ≤ m := by rw [Finset.mem_range] at hl; omega
  have hchm : (m.choose l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hlm).ne'
  by_cases hlow : j + m - t ≤ l
  · simp only [hlow, ↓reduceIte, c]; field_simp [hchm]
  · simp [hlow, Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hl; omega : t - m < j - l)]

/-- Pointwise evaluation of `shiftedChebyshev m` in the degree-`t` Bernstein basis (`m ≤ t`). -/
theorem shiftedChebyshev_eval_eq_sum_bernstein {t m : ℕ} (hmt : m ≤ t) (x : ℝ) :
    (shiftedChebyshev m).eval x =
      ∑ j ∈ Finset.Iic t, chebBernsteinCoeff t m j * bernsteinBasis t j x := by
  have h := congrArg (Polynomial.eval x) (shiftedChebyshev_eq_sum_bernsteinPolynomial hmt)
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    ← bernsteinBasis_def] using h

/-- `Fin (t + 1)`-indexed evaluation of `shiftedChebyshev m` in the degree-`t` Bernstein basis. -/
theorem shiftedChebyshev_eval_eq_sum_bernstein_fin {t m : ℕ} (hmt : m ≤ t) (x : ℝ) :
    (shiftedChebyshev m).eval x =
      ∑ j : Fin (t + 1), chebBernsteinCoeff t m j * bernsteinBasis t j x := by
  rw [shiftedChebyshev_eval_eq_sum_bernstein hmt x, ← Nat.range_succ_eq_Iic,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ chebBernsteinCoeff t m j * bernsteinBasis t j x)]

/-! ### Chebyshev-to-Bernstein Coefficient Bounds -/

/-- Factorial ratio identity for `n.choose k` over `ℝ`. -/
private lemma cast_choose_eq_factorial_div (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hk)
  push_cast at h
  rw [eq_div_iff (by positivity : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0)]; linarith

/-- One-step ratio identity for `((2 * m).choose (2 * l)) / (m.choose l)` when `l ≤ m`. -/
private lemma choose_two_mul_ratio_succ (m l : ℕ) (hl : l ≤ m) :
    ((2 * (m + 1)).choose (2 * l) : ℝ) / ((m + 1).choose l : ℝ) =
      ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 1 - 2 * (l : ℝ))) *
        (((2 * m).choose (2 * l) : ℝ) / (m.choose l : ℝ)) := by
  rw [cast_choose_eq_factorial_div (2 * (m + 1)) (2 * l) (by omega),
    cast_choose_eq_factorial_div (m + 1) l (by omega),
    cast_choose_eq_factorial_div (2 * m) (2 * l) (by omega),
    cast_choose_eq_factorial_div m l hl, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
    show 2 * m + 1 + 1 - 2 * l = (2 * m - 2 * l + 1) + 1 by omega,
    show m + 1 - l = (m - l) + 1 by omega, Nat.factorial_succ (2 * m + 1),
    Nat.factorial_succ (2 * m), Nat.factorial_succ m, Nat.factorial_succ (2 * m - 2 * l + 1),
    Nat.factorial_succ (2 * m - 2 * l), Nat.factorial_succ (m - l)]
  have hm_ge : (l : ℝ) ≤ m := by exact_mod_cast hl
  have hnz1 : (2 * (m : ℝ) + 1 - 2 * (l : ℝ)) ≠ 0 := by linarith
  have hnz2 : ((m : ℝ) - (l : ℝ) + 1) ≠ 0 := by linarith
  push_cast; rw [Nat.cast_sub (by omega : 2 * l ≤ 2 * m), Nat.cast_sub hl]
  push_cast; field_simp [hnz1, hnz2]; ring

/-- Diagonal two-step ratio identity at `(2 * (r + 1), r + 1)`. -/
private lemma choose_two_mul_ratio_diag (r : ℕ) :
    ((2 * (2 * (r + 1))).choose (2 * (r + 1)) : ℝ) / ((2 * (r + 1)).choose (r + 1) : ℝ) =
      ((4 * (r : ℝ) + 3) * (4 * (r : ℝ) + 1) / (2 * (r : ℝ) + 1) ^ 2) *
        (((2 * (2 * r)).choose (2 * r) : ℝ) / ((2 * r).choose r : ℝ)) := by
  rw [show 2 * (2 * (r + 1)) = 4 * r + 4 by omega, show 2 * (r + 1) = 2 * r + 2 by omega,
    show 2 * (2 * r) = 4 * r by omega,
    cast_choose_eq_factorial_div (4 * r + 4) (2 * r + 2) (by omega),
    cast_choose_eq_factorial_div (2 * r + 2) (r + 1) (by omega),
    cast_choose_eq_factorial_div (4 * r) (2 * r) (by omega),
    cast_choose_eq_factorial_div (2 * r) r (by omega),
    show 4 * r + 4 - (2 * r + 2) = 2 * r + 2 by omega,
    show 2 * r + 2 - (r + 1) = r + 1 by omega, show 4 * r - 2 * r = 2 * r by omega,
    show 2 * r - r = r by omega, show 4 * r + 4 = (((4 * r + 2) + 1) + 1) by omega,
    show 4 * r + 2 = (4 * r + 1) + 1 by omega, Nat.factorial_succ (4 * r + 3),
    Nat.factorial_succ (4 * r + 2), Nat.factorial_succ (4 * r + 1), Nat.factorial_succ (4 * r),
    Nat.factorial_succ (2 * r + 1), Nat.factorial_succ (2 * r), Nat.factorial_succ r]
  push_cast; field_simp; ring

/-- Step helper for `choose_two_mul_le_pow_mul_choose` when `2 * l ≤ m'`. -/
private lemma choose_two_mul_step_lt {m' l : ℕ} (hl : 2 * l ≤ m')
    (ih : ((2 * m').choose (2 * l) : ℝ) / (m'.choose l : ℝ) ≤ (2 : ℝ) ^ m') :
    ((2 * (m' + 1)).choose (2 * l) : ℝ) / ((m' + 1).choose l : ℝ) ≤ (2 : ℝ) ^ (m' + 1) := by
  have hlr : 2 * (l : ℝ) ≤ m' := by exact_mod_cast hl
  have hfac : (2 * (m' : ℝ) + 1) / (2 * (m' : ℝ) + 1 - 2 * (l : ℝ)) ≤ 2 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [choose_two_mul_ratio_succ m' l (by omega)]
  exact (mul_le_mul hfac ih (by positivity) (by positivity)).trans_eq (by ring)

/-- Rababah binomial ratio bound `((2 * m).choose (2 * l)) / (m.choose l) ≤ 2 ^ m` for `l ≤ m`. -/
theorem choose_two_mul_le_pow_mul_choose {m l : ℕ} (hl : l ≤ m) :
    ((2 * m).choose (2 * l) : ℝ) / (m.choose l : ℝ) ≤ (2 : ℝ) ^ m := by
  induction m using Nat.strong_induction_on generalizing l with
  | ind m ih =>
    by_cases hlt : 2 * l < m
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      exact choose_two_mul_step_lt (by omega) (ih m' (Nat.lt_succ_self m') (by omega))
    · by_cases hgt : m < 2 * l
      · rw [show (2 * m).choose (2 * l) = (2 * m).choose (2 * (m - l)) by
            rw [show 2 * (m - l) = 2 * m - 2 * l by omega, Nat.choose_symm (by omega)],
          ← Nat.choose_symm hl]
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        exact choose_two_mul_step_lt (by omega) (ih m' (Nat.lt_succ_self m') (by omega))
      · obtain rfl : m = 2 * l := by omega
        rcases Nat.eq_zero_or_pos l with rfl | hlpos
        · norm_num
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hlpos.ne'
          have hIH := ih (2 * r) (by omega) (by omega : r ≤ 2 * r)
          have hfac : (4 * (r : ℝ) + 3) * (4 * (r : ℝ) + 1) / (2 * (r : ℝ) + 1) ^ 2 ≤ 4 :=
            (div_le_iff₀ (by positivity)).mpr (by nlinarith)
          rw [choose_two_mul_ratio_diag r]
          exact (mul_le_mul hfac hIH (by positivity) (by positivity)).trans_eq
            (by rw [Nat.succ_eq_add_one]; ring)

/-- Chu–Vandermonde partition of unity for `C_{t, m, j}` convex-combination weights. -/
theorem sum_chuVandermonde_weights {t m j : ℕ} (hmt : m ≤ t) (hjt : j ≤ t) :
    ∑ l ∈ Finset.Icc (j + m - t) (min j m),
      (m.choose l : ℝ) * ((t - m).choose (j - l) : ℝ) / (t.choose j : ℝ) = 1 := by
  have hcv := Nat.add_choose_eq m (t - m) j
  rw [Nat.add_sub_of_le hmt, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ m.choose a * (t - m).choose b)] at hcv
  have hsub : ∑ l ∈ Finset.range (j + 1), m.choose l * (t - m).choose (j - l) =
      ∑ l ∈ Finset.Icc (j + m - t) (min j m), m.choose l * (t - m).choose (j - l) := by
    refine (Finset.sum_subset (fun l hl ↦
      Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hl; omega)) fun l hl hnot ↦ ?_).symm
    rw [Finset.mem_range] at hl; rw [Finset.mem_Icc] at hnot
    by_cases hlm : m < l
    · simp [Nat.choose_eq_zero_of_lt hlm]
    · simp [Nat.choose_eq_zero_of_lt (by omega : t - m < j - l)]
  rw [hsub] at hcv
  have hcvR := congrArg (Nat.cast (R := ℝ)) hcv
  push_cast at hcvR
  rw [← Finset.sum_div, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (Nat.choose_pos hjt).ne')]
  exact hcvR.symm

/-- Rababah bound `|chebBernsteinCoeff t m j| ≤ 2 ^ m` for all `m ≤ t` and `j ≤ t`. -/
theorem abs_chebBernsteinCoeff_le_two_pow {t m j : ℕ} (hmt : m ≤ t) (hjt : j ≤ t) :
    |chebBernsteinCoeff t m j| ≤ (2 : ℝ) ^ m := by
  rw [chebBernsteinCoeff_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l hl ↦ ?_).trans_eq
    (by rw [← Finset.mul_sum, sum_chuVandermonde_weights hmt hjt, mul_one]))
  have hlm : l ≤ m := (Finset.mem_Icc.mp hl).2.trans (min_le_right _ _)
  have hm0 : (m.choose l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hlm).ne'
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _), show ((2 * m).choose (2 * l) : ℝ) *
      ((t - m).choose (j - l) : ℝ) / (t.choose j : ℝ) =
      (((2 * m).choose (2 * l) : ℝ) / (m.choose l : ℝ)) *
        ((m.choose l : ℝ) * ((t - m).choose (j - l) : ℝ) / (t.choose j : ℝ)) by field_simp [hm0]]
  exact mul_le_mul_of_nonneg_right (choose_two_mul_le_pow_mul_choose hlm) (by positivity)

/-- Exponential variant `|chebBernsteinCoeff t m j| ≤ exp m` for all `m ≤ t` and `j ≤ t`. -/
theorem abs_chebBernsteinCoeff_le_exp_of_le {t m j : ℕ} (hmt : m ≤ t) (hjt : j ≤ t) :
    |chebBernsteinCoeff t m j| ≤ Real.exp m := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact (abs_chebBernsteinCoeff_le_two_pow hmt hjt).trans
    ((pow_le_pow_left₀ (by norm_num) h2e m).trans_eq (by rw [← Real.exp_nat_mul, mul_one]))

/-- Helper for `(Real.sqrt a) ^ n = Real.sqrt (a ^ n)` when `0 ≤ a`. -/
private lemma real_sqrt_pow {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : Real.sqrt a ^ n = Real.sqrt (a ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ih, Real.sqrt_mul (pow_nonneg ha n)]

/-- Complex saddle-point integrand for Vinayak et al. Lemma 4.4. -/
private def chebSaddleF (t m : ℕ) (r φ : ℝ) : ℂ :=
  let w : ℂ := (Real.sqrt r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  (1 + w ^ 2) ^ (t - m) *
    (((-1 : ℂ) ^ m / 2) * ((1 + Complex.I * w) ^ (2 * m) + (1 - Complex.I * w) ^ (2 * m)))

/-- Fourier expansion of `chebSaddleF` in powers of `exp (2 * I * φ)`. -/
private lemma chebSaddleF_eq_sum {t m : ℕ} (hmt : m ≤ t) {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    chebSaddleF t m r φ =
      ∑ k ∈ Finset.Iic t, (((t.choose k : ℝ) * chebBernsteinCoeff t m k * r ^ k : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * k : ℕ) : ℝ) * (φ : ℂ)) := by
  let w : ℂ := (Real.sqrt r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  have hw2 : w ^ 2 = (r : ℂ) * Complex.exp (Complex.I * (2 : ℂ) * (φ : ℂ)) := by
    dsimp [w]; rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr, ← Complex.exp_nat_mul]
    congr 2; ring
  have hhalf : ((-1 : ℂ) ^ m / 2) *
      ((1 + Complex.I * w) ^ (2 * m) + (1 - Complex.I * w) ^ (2 * m)) =
      ∑ l ∈ Finset.range (m + 1),
        ((-1 : ℂ) ^ (m - l) * ((2 * m).choose (2 * l) : ℂ)) * (w ^ 2) ^ l := by
    rw [pow_two_mul_add_sub_eq (1 : ℂ) (Complex.I * w) m, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ l = (-1 : ℂ) ^ (m - l) := by
      rw [← Nat.sub_add_cancel hlm, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    rw [one_pow, mul_one, mul_pow, pow_mul Complex.I 2 l, Complex.I_sq, ← pow_mul w 2 l,
      show ((-1 : ℂ) ^ m / 2 * 2) * (((2 * m).choose (2 * l) : ℂ) * ((-1 : ℂ) ^ l * w ^ (2 * l)))
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ l) * ((2 * m).choose (2 * l) : ℂ) * w ^ (2 * l) by ring,
      hsign]
  change (1 + w ^ 2) ^ (t - m) *
      (((-1 : ℂ) ^ m / 2) * ((1 + Complex.I * w) ^ (2 * m) + (1 - Complex.I * w) ^ (2 * m))) = _
  rw [mul_comm, hhalf, show (1 + w ^ 2) ^ (t - m) =
      ∑ q ∈ Finset.range (t - m + 1), ((t - m).choose q : ℂ) * (w ^ 2) ^ q by
    rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun q _ ↦ by rw [one_pow, mul_one, mul_comm],
    Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hlhs_swap : (∑ l ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (t - m + 1),
        ((-1 : ℂ) ^ (m - l) * ((2 * m).choose (2 * l) : ℂ)) * (w ^ 2) ^ l *
          (((t - m).choose q : ℂ) * (w ^ 2) ^ q)) =
      ∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.Iic t, if l ≤ k ∧ k - l ≤ t - m then
        (-1 : ℂ) ^ (m - l) * ((2 * m).choose (2 * l) : ℂ) * ((t - m).choose (k - l) : ℂ) *
          (w ^ 2) ^ k else 0 := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [← Finset.sum_filter, show (Finset.Iic t).filter (fun k ↦ l ≤ k ∧ k - l ≤ t - m) =
        Finset.Ico l (l + (t - m + 1)) by
      ext k; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ico]; omega,
      Finset.sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_left]; exact Finset.sum_congr rfl fun q _ ↦ by rw [pow_add]; ring
  rw [hlhs_swap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hchk : (t.choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Finset.mem_Iic.mp hk)).ne'
  rw [← Finset.sum_filter, show (Finset.range (m + 1)).filter (fun l ↦ l ≤ k ∧ k - l ≤ t - m) =
      Finset.Icc (k + m - t) (min k m) by
    ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega,
    chebBernsteinCoeff_def, ← Finset.sum_div, mul_div_cancel₀ _ hchk,
    show (w ^ 2) ^ k = (r : ℂ) ^ k * Complex.exp (Complex.I * ((2 * k : ℕ) : ℝ) * (φ : ℂ)) by
      rw [hw2, mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring]
  push_cast; simp only [mul_assoc, Finset.sum_mul]

/-- Orthogonality of `exp (2 * I * k * φ)` on `[0, π]`. -/
private lemma integral_cexp_two_mul_sub (k j : ℕ) :
    ∫ φ in (0 : ℝ)..Real.pi, Complex.exp (Complex.I * ((2 * k : ℕ) : ℝ) * (φ : ℂ)) *
        Complex.exp (-Complex.I * ((2 * j : ℕ) : ℝ) * (φ : ℂ)) =
      if k = j then (Real.pi : ℂ) else 0 := by
  simp_rw [← Complex.exp_add, show ∀ φ : ℝ,
      Complex.I * ((2 * k : ℕ) : ℝ) * (φ : ℂ) + -Complex.I * ((2 * j : ℕ) : ℝ) * (φ : ℂ) =
      (Complex.I * (2 * ((k : ℤ) - (j : ℤ) : ℤ) : ℂ)) * (φ : ℂ) by intro φ; push_cast; ring]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp only [hkj, ↓reduceIte]
    have hz : Complex.I * (2 * ((k : ℤ) - (j : ℤ) : ℤ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num)
        (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hkj))))
    rw [integral_exp_mul_complex hz, show (Complex.I * (2 * ((k : ℤ) - (j : ℤ) : ℤ) : ℂ)) *
        (Real.pi : ℂ) = (((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- Helper for `Complex.normSq (1 + ε * I * √r * exp(I * φ))` (`ε = ±1`). -/
private lemma normSq_one_add_signed_I_mul {r : ℝ} (hr : 0 ≤ r) (ε φ : ℝ) :
    Complex.normSq (1 + (ε : ℂ) * Complex.I *
        ((Real.sqrt r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) =
      1 + ε ^ 2 * r - 2 * ε * Real.sqrt r * Real.sin φ := by
  have hexp : 1 + (ε : ℂ) * Complex.I * ((Real.sqrt r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
      ((1 - ε * Real.sqrt r * Real.sin φ : ℝ) : ℂ) +
        ((ε * Real.sqrt r * Real.cos φ : ℝ) : ℂ) * Complex.I := by
    rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; apply Complex.ext <;> simp <;> ring
  rw [hexp, Complex.normSq_add_mul_I]
  have hsq : (ε * Real.sqrt r * Real.sin φ) ^ 2 + (ε * Real.sqrt r * Real.cos φ) ^ 2 = ε ^ 2 * r :=
    (by ring : _ = ε ^ 2 * Real.sqrt r ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2)).trans
      (by rw [Real.sin_sq_add_cos_sq, Real.sq_sqrt hr, mul_one])
  linarith

/-- Uniform saddle-point upper bound on `‖chebSaddleF t m r φ‖` for `0 < r` and `m < t`. -/
private lemma norm_chebSaddleF_le {t m : ℕ} (hmt : m < t) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    ‖chebSaddleF t m r φ‖ ≤ (1 + r) ^ t * Real.exp ((m : ℝ) ^ 2 / t) := by
  let w : ℂ := (Real.sqrt r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  have ⟨hr0, h1r⟩ : 0 ≤ r ∧ 0 < 1 + r := ⟨hr.le, by linarith⟩
  have hw2_ns : Complex.normSq (1 + w ^ 2) = (1 + r) ^ 2 - 4 * r * Real.sin φ ^ 2 := by
    have h1 : 1 + w ^ 2 = ((1 + r * Real.cos (2 * φ) : ℝ) : ℂ) +
        ((r * Real.sin (2 * φ) : ℝ) : ℂ) * Complex.I := by
      dsimp [w]; rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr0, ← Complex.exp_nat_mul,
        show (2 : ℕ) * (Complex.I * (φ : ℂ)) = (((2 * φ : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      apply Complex.ext <;> simp <;> ring
    rw [h1, Complex.normSq_add_mul_I,
      show (1 + r * Real.cos (2 * φ)) ^ 2 + (r * Real.sin (2 * φ)) ^ 2 =
        1 + 2 * r * Real.cos (2 * φ) + r ^ 2 * (Real.cos (2 * φ) ^ 2 + Real.sin (2 * φ) ^ 2) by
        ring, Real.cos_sq_add_sin_sq, Real.cos_two_mul_eq_one_sub]; ring
  have hplus_ns : Complex.normSq (1 + Complex.I * w) = 1 + r - 2 * Real.sqrt r * Real.sin φ := by
    rw [show 1 + Complex.I * w = 1 + ((1 : ℝ) : ℂ) * Complex.I *
        ((Real.sqrt r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) by simp [w],
      normSq_one_add_signed_I_mul hr0 1 φ]; ring
  have hminus_ns : Complex.normSq (1 - Complex.I * w) = 1 + r + 2 * Real.sqrt r * Real.sin φ := by
    rw [show 1 - Complex.I * w = 1 + ((-1 : ℝ) : ℂ) * Complex.I *
        ((Real.sqrt r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) by simp [w]; ring,
      normSq_one_add_signed_I_mul hr0 (-1) φ]; ring
  let u : ℝ := 2 * Real.sqrt r / (1 + r) * |Real.sin φ|
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    have h2 : 2 * Real.sqrt r / (1 + r) ≤ 1 :=
      (div_le_one h1r).mpr (by nlinarith [sq_nonneg (1 - Real.sqrt r), Real.sq_sqrt hr0])
    simpa [u] using mul_le_mul h2 (Real.abs_sin_le_one φ) (abs_nonneg _) zero_le_one
  have hu_sq : (1 + r) ^ 2 - 4 * r * Real.sin φ ^ 2 = (1 + r) ^ 2 * ((1 - u) * (1 + u)) := by
    have hsq : u ^ 2 = 4 * r / (1 + r) ^ 2 * Real.sin φ ^ 2 := by
      dsimp [u]; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hr0, sq_abs]; ring
    rw [show (1 - u) * (1 + u) = 1 - u ^ 2 by ring, hsq]; field_simp [h1r.ne']
  have hnorm_w2 : ‖1 + w ^ 2‖ ^ (t - m) =
      (1 + r) ^ (t - m) * Real.sqrt ((1 - u) ^ (t - m) * (1 + u) ^ (t - m)) := by
    rw [Complex.norm_def, hw2_ns, hu_sq, Real.sqrt_mul (sq_nonneg (1 + r)), Real.sqrt_sq h1r.le,
      mul_pow, real_sqrt_pow (mul_nonneg (sub_nonneg.mpr hu1) (by linarith)), mul_pow]
  have hnorm_pm :
      ‖((-1 : ℂ) ^ m / 2) * ((1 + Complex.I * w) ^ (2 * m) + (1 - Complex.I * w) ^ (2 * m))‖ ≤
        (1 + r) ^ m * (1 + u) ^ m := by
    have hadd : (1 + r - 2 * Real.sqrt r * Real.sin φ) ^ m +
        (1 + r + 2 * Real.sqrt r * Real.sin φ) ^ m = (1 + r) ^ m * ((1 - u) ^ m + (1 + u) ^ m) := by
      have hpm (s : ℝ) (hs : s = Real.sin φ ∨ s = -Real.sin φ) :
          (1 + r - 2 * Real.sqrt r * s) ^ m + (1 + r + 2 * Real.sqrt r * s) ^ m =
            (1 + r - 2 * Real.sqrt r * Real.sin φ) ^ m +
              (1 + r + 2 * Real.sqrt r * Real.sin φ) ^ m := by rcases hs with rfl | rfl <;> ring
      rw [← hpm |Real.sin φ| (abs_choice _),
        show 1 + r - 2 * Real.sqrt r * |Real.sin φ| = (1 + r) * (1 - u) by
          dsimp [u]; field_simp [h1r.ne'],
        show 1 + r + 2 * Real.sqrt r * |Real.sin φ| = (1 + r) * (1 + u) by
          dsimp [u]; field_simp [h1r.ne'], mul_pow, mul_pow]; ring
    have hle : (1 - u) ^ m + (1 + u) ^ m ≤ 2 * (1 + u) ^ m := by
      linarith [pow_le_pow_left₀ (sub_nonneg.mpr hu1) (by linarith : 1 - u ≤ 1 + u) m]
    have htri : ‖(1 + Complex.I * w) ^ (2 * m) + (1 - Complex.I * w) ^ (2 * m)‖ ≤
        (1 + r) ^ m * ((1 - u) ^ m + (1 + u) ^ m) := by
      refine (norm_add_le _ _).trans_eq ?_
      simp_rw [norm_pow, pow_mul, ← Complex.normSq_eq_norm_sq, hplus_ns, hminus_ns, hadd]
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left hle (pow_nonneg h1r.le m)]
  have hpow_exp (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (n : ℕ) :
      (a / b) ^ n ≤ Real.exp ((n : ℝ) * ((a - b) / b)) := by
    rw [Real.exp_nat_mul]; refine pow_le_pow_left₀ (div_nonneg ha hb.le) ?_ n
    simpa [show (a - b) / b + 1 = a / b by field_simp [hb.ne']; ring] using
      Real.add_one_le_exp ((a - b) / b)
  have hsaddle : (1 - u) ^ (t - m) * (1 + u) ^ (t + m) ≤ Real.exp (2 * (m : ℝ) ^ 2 / t) := by
    have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    let u0 : ℝ := (m : ℝ) / t
    have h1mu0 : 0 < 1 - u0 := by dsimp [u0]; rw [sub_pos, div_lt_one htpos]; exact_mod_cast hmt
    have h1pu0 : 0 < 1 + u0 := by positivity
    have hexp0 : ((t - m : ℕ) : ℝ) * (((1 - u) - (1 - u0)) / (1 - u0)) +
        ((t + m : ℕ) : ℝ) * (((1 + u) - (1 + u0)) / (1 + u0)) = 0 := by
      rw [Nat.cast_sub hmt.le, Nat.cast_add]
      have htm : (t : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmt.ne')
      dsimp [u0]; field_simp [htpos.ne', htm, (by positivity : (t : ℝ) + m ≠ 0)]; ring
    have hdiv1 : (1 - u) ^ (t - m) * (1 + u) ^ (t + m) ≤
        (1 - u0) ^ (t - m) * (1 + u0) ^ (t + m) :=
      (div_le_one (by positivity)).mp (by
        rw [show ((1 - u) ^ (t - m) * (1 + u) ^ (t + m)) /
            ((1 - u0) ^ (t - m) * (1 + u0) ^ (t + m)) =
            ((1 - u) / (1 - u0)) ^ (t - m) * ((1 + u) / (1 + u0)) ^ (t + m) by
          simp [div_pow, div_mul_div_comm]]
        exact (mul_le_mul (hpow_exp _ _ (sub_nonneg.mpr hu1) h1mu0 _)
          (hpow_exp _ _ (by linarith) h1pu0 _) (by positivity) (by positivity)).trans_eq
          (by rw [← Real.exp_add, hexp0, Real.exp_zero]))
    exact hdiv1.trans ((mul_le_mul
      (by simpa using hpow_exp (1 - u0) 1 h1mu0.le zero_lt_one (t - m))
      (by simpa using hpow_exp (1 + u0) 1 h1pu0.le zero_lt_one (t + m))
      (by positivity) (by positivity)).trans_eq (by
        rw [← Real.exp_add]; congr 1
        rw [Nat.cast_sub hmt.le]; dsimp [u0]; field_simp [htpos.ne']; ring))
  have hsqrt_le : Real.sqrt ((1 - u) ^ (t - m) * (1 + u) ^ (t + m)) ≤ Real.exp ((m : ℝ) ^ 2 / t) :=
    (Real.sqrt_le_sqrt hsaddle).trans_eq (by
      rw [← Real.sqrt_sq (Real.exp_pos ((m : ℝ) ^ 2 / t)).le, ← Real.exp_nat_mul]; congr 2; ring)
  have hcomb : Real.sqrt ((1 - u) ^ (t - m) * (1 + u) ^ (t - m)) * (1 + u) ^ m =
      Real.sqrt ((1 - u) ^ (t - m) * (1 + u) ^ (t + m)) := by
    rw [show (1 + u) ^ m = Real.sqrt ((1 + u) ^ (2 * m)) by
        rw [mul_comm 2 m, pow_mul, Real.sqrt_sq (by positivity)],
      ← Real.sqrt_mul (by positivity), mul_assoc, ← pow_add, show t - m + 2 * m = t + m by omega]
  change ‖(1 + w ^ 2) ^ (t - m) *
      (((-1 : ℂ) ^ m / 2) * ((1 + Complex.I * w) ^ (2 * m) + (1 - Complex.I * w) ^ (2 * m)))‖ ≤ _
  rw [norm_mul, norm_pow, hnorm_w2]
  refine (mul_le_mul (le_refl _) hnorm_pm (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel hmt.le, hcomb]
  exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)

/-- Exact difference between consecutive Bernstein terms at `p = j / t`. -/
private lemma bernsteinBasis_succ_sub_at_ratio {t j k : ℕ} (ht0 : 0 < t) (hkt : k < t) :
    bernsteinBasis t (k + 1) ((j : ℝ) / t) - bernsteinBasis t k ((j : ℝ) / t) =
      (t.choose k : ℝ) * ((j : ℝ) / t) ^ k * (((t : ℝ) - (j : ℝ)) / t) ^ (t - (k + 1)) /
        (((k : ℝ) + 1) * t) * (((t : ℝ) - k) * j - ((k : ℝ) + 1) * ((t : ℝ) - j)) := by
  have htpos : (0 : ℝ) < t := by positivity
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hch := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq t k)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkt.le] at hch; push_cast at hch
  rw [bernsteinBasis_apply, bernsteinBasis_apply,
    show 1 - (j : ℝ) / t = ((t : ℝ) - (j : ℝ)) / t by field_simp [htpos.ne'],
    show t - k = (t - (k + 1)) + 1 by omega, pow_succ _ (t - (k + 1)),
    pow_succ ((j : ℝ) / t) k,
    show (t.choose (k + 1) : ℝ) = ((t : ℝ) - k) * (t.choose k : ℝ) / ((k : ℝ) + 1) by
      rw [eq_div_iff hk1]; linarith]
  field_simp [hk1, htpos.ne']

/-- Sharpened mode lower bound `(t.choose j) * (j/(t-j))^j / (1 + j/(t-j))^t ≥ √2 / (t + 1)`
for all `0 < j < t` (since `0 < j < t` implies `2 ≤ t`). -/
private lemma binomial_mode_lower_bound {t j : ℕ} (hj0 : 0 < j) (hjt : j < t) :
    Real.sqrt 2 / ((t : ℝ) + 1) ≤
      (t.choose j : ℝ) * ((j : ℝ) / (t - j : ℝ)) ^ j / (1 + (j : ℝ) / (t - j : ℝ)) ^ t := by
  have ⟨ht0, htpos, htmj⟩ : 0 < t ∧ (0 : ℝ) < t ∧ (0 : ℝ) < (t - j : ℝ) :=
    ⟨hj0.trans hjt, Nat.cast_pos.mpr (hj0.trans hjt), sub_pos.mpr (by exact_mod_cast hjt)⟩
  let p : ℝ := (j : ℝ) / t
  have hnonneg : ∀ k < t, 0 ≤ (t.choose k : ℝ) * ((j : ℝ) / t) ^ k *
      (((t : ℝ) - (j : ℝ)) / t) ^ (t - (k + 1)) / (((k : ℝ) + 1) * t) := fun k _ ↦ by
    have : 0 ≤ ((t : ℝ) - j) / t := div_nonneg htmj.le htpos.le; positivity
  have hstep_up : ∀ k, k < j → bernsteinBasis t k p ≤ bernsteinBasis t (k + 1) p := fun k hkj ↦ by
    have hd := bernsteinBasis_succ_sub_at_ratio (j := j) ht0 (hkj.trans hjt)
    have h1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
    linarith [mul_nonneg (hnonneg k (hkj.trans hjt))
      (by nlinarith : 0 ≤ ((t : ℝ) - k) * j - ((k : ℝ) + 1) * ((t : ℝ) - j))]
  have hstep_dn : ∀ k, j ≤ k → k < t → bernsteinBasis t (k + 1) p ≤ bernsteinBasis t k p :=
      fun k hjk hkt ↦ by
    have hd := bernsteinBasis_succ_sub_at_ratio (j := j) ht0 hkt
    have h1 : (j : ℝ) ≤ k := by exact_mod_cast hjk
    linarith [mul_nonpos_of_nonneg_of_nonpos (hnonneg k hkt)
      (by nlinarith : ((t : ℝ) - k) * j - ((k : ℝ) + 1) * ((t : ℝ) - j) ≤ 0)]
  have hmax : ∀ k ≤ t, bernsteinBasis t k p ≤ bernsteinBasis t j p := fun k hk ↦ by
    by_cases hkj : k ≤ j
    · have hdown : ∀ d, d ≤ j → bernsteinBasis t (j - d) p ≤ bernsteinBasis t j p := fun d ↦ by
        induction d with
        | zero => simp
        | succ d ih => exact fun hd ↦ ((hstep_up _ (by omega)).trans_eq
            (by congr 1; omega)).trans (ih (by omega))
      simpa [Nat.sub_sub_self hkj] using hdown (j - k) (by omega)
    · have hup : ∀ d, j + d ≤ t → bernsteinBasis t (j + d) p ≤ bernsteinBasis t j p := fun d ↦ by
        induction d with
        | zero => simp
        | succ d ih => exact fun hd ↦ (hstep_dn (j + d) (by omega) (by omega)).trans (ih (by omega))
      simpa [Nat.add_sub_cancel' (by omega : j ≤ k)] using hup (k - j) (by omega)
  have hrhs_eq :
      (t.choose j : ℝ) * ((j : ℝ) / (t - j : ℝ)) ^ j / (1 + (j : ℝ) / (t - j : ℝ)) ^ t =
        bernsteinBasis t j p := by
    have hpow_sub (x : ℝ) : x ^ t = x ^ j * x ^ (t - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjt.le]
    rw [bernsteinBasis_apply,
      show 1 + (j : ℝ) / (t - j : ℝ) = t / (t - j : ℝ) by field_simp [htmj.ne']; ring,
      show 1 - (j : ℝ) / t = ((t : ℝ) - (j : ℝ)) / t by field_simp [htpos.ne'],
      div_pow, div_pow, div_pow, div_pow]
    field_simp [htpos.ne', htmj.ne']; rw [hpow_sub ((t : ℝ) - j), hpow_sub t]; ring
  rw [hrhs_eq, div_le_iff₀' (by positivity)]
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one htpos).mpr (by exact_mod_cast hjt.le)
  have hsq_suff : 2 ≤ (((t : ℝ) + 1) * bernsteinBasis t j p) ^ 2 →
      Real.sqrt 2 ≤ ((t : ℝ) + 1) * bernsteinBasis t j p := fun h2 ↦
    (Real.sqrt_le_sqrt h2).trans_eq
      (Real.sqrt_sq (mul_nonneg (by positivity) (bernsteinBasis_nonneg t j hp0 hp1)))
  apply hsq_suff
  by_cases ht5 : t ≤ 5
  · have ht2 : 2 ≤ t := by omega
    dsimp only [p]
    interval_cases t <;> interval_cases j <;> norm_num [bernsteinBasis_apply, Nat.choose]
  · have ht6 : 6 ≤ t := by omega
    let M : ℕ := t / 5
    have hM1 : 1 ≤ M := by omega
    let pu : unitInterval := ⟨p, ⟨hp0, hp1⟩⟩
    have hvar : ∑ k ∈ Finset.Iic t, ((k : ℝ) - j) ^ 2 * bernsteinBasis t k p ≤ (t : ℝ) / 4 := by
      have hv := bernstein.variance (by omega : t ≠ 0) pu
      have hconv : ∑ k : Fin (t + 1), ((pu : ℝ) - (bernstein.z k : ℝ)) ^ 2 * bernstein t k pu =
          (1 / (t : ℝ) ^ 2) * ∑ k ∈ Finset.Iic t, ((k : ℝ) - j) ^ 2 * bernsteinBasis t k p := by
        rw [← Nat.range_succ_eq_Iic, ← Fin.sum_univ_eq_sum_range
            (fun k : ℕ ↦ ((k : ℝ) - j) ^ 2 * bernsteinBasis t k p), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hzk : (bernstein.z k : ℝ) = (k : ℝ) / t := by simp [bernstein.z]
        rw [bernstein_apply, bernsteinBasis_apply, hzk]
        dsimp [pu, p]; field_simp [htpos.ne']; ring
      rw [hconv] at hv
      have hmu : (pu : ℝ) * (1 - (pu : ℝ)) ≤ 1 / 4 := by
        simpa [muVal_apply] using muVal_le_quarter (pu : ℝ)
      have hle : (1 / (t : ℝ) ^ 2) *
          ∑ k ∈ Finset.Iic t, ((k : ℝ) - j) ^ 2 * bernsteinBasis t k p ≤ (1 / 4) / (t : ℝ) :=
        hv.trans_le (div_le_div_of_nonneg_right hmu htpos.le)
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg (t : ℝ))
      field_simp [htpos.ne'] at hmul; linarith
    let Snear : Finset ℕ := (Finset.Iic t).filter (fun k : ℕ ↦ |(k : ℝ) - j| < (M : ℝ) + 1)
    let Sfar : Finset ℕ := (Finset.Iic t).filter (fun k : ℕ ↦ ¬ |(k : ℝ) - j| < (M : ℝ) + 1)
    have hsplit : (1 : ℝ) =
        ∑ k ∈ Snear, bernsteinBasis t k p + ∑ k ∈ Sfar, bernsteinBasis t k p := by
      rw [← sum_bernsteinBasis_Iic t p, ← Finset.sum_filter_add_sum_filter_not (Finset.Iic t)
        (fun k : ℕ ↦ |(k : ℝ) - j| < (M : ℝ) + 1)]
    have hcard : Snear.card ≤ 2 * M + 1 := by
      have hsub : Snear ⊆ Finset.Icc (j - M) (j + M) := fun k hk ↦ by
        have hlt := (Finset.mem_filter.mp hk).2
        have ⟨h1, h2⟩ := abs_lt.mp hlt
        have hk1 : ((j : ℤ) - (M : ℤ) - 1 : ℝ) < (k : ℝ) := by push_cast; linarith
        have hk2 : (k : ℝ) < ((j : ℤ) + (M : ℤ) + 1 : ℝ) := by push_cast; linarith
        have hz1 : (j : ℤ) - (M : ℤ) - 1 < (k : ℤ) := by exact_mod_cast hk1
        have hz2 : (k : ℤ) < (j : ℤ) + (M : ℤ) + 1 := by exact_mod_cast hk2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hnear : ∑ k ∈ Snear, bernsteinBasis t k p ≤ (2 * (M : ℝ) + 1) * bernsteinBasis t j p := by
      calc ∑ k ∈ Snear, bernsteinBasis t k p
          ≤ ∑ _ ∈ Snear, bernsteinBasis t j p :=
            Finset.sum_le_sum fun k hk ↦ hmax k (Finset.mem_Iic.mp (Finset.mem_filter.mp hk).1)
        _ = (Snear.card : ℝ) * bernsteinBasis t j p := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (M : ℝ) + 1) * bernsteinBasis t j p :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (bernsteinBasis_nonneg t j hp0 hp1)
    have hfar : ∑ k ∈ Sfar, bernsteinBasis t k p ≤ ((t : ℝ) / 4) / ((M : ℝ) + 1) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc (∑ k ∈ Sfar, bernsteinBasis t k p) * ((M : ℝ) + 1) ^ 2
          = ∑ k ∈ Sfar, ((M : ℝ) + 1) ^ 2 * bernsteinBasis t k p := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ ∑ k ∈ Sfar, ((k : ℝ) - j) ^ 2 * bernsteinBasis t k p := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_
              (bernsteinBasis_nonneg t k hp0 hp1)
            have hge : (M : ℝ) + 1 ≤ |(k : ℝ) - j| := not_lt.mp (Finset.mem_filter.mp hk).2
            exact (pow_le_pow_left₀ (by positivity) hge 2).trans_eq (sq_abs _)
        _ ≤ ∑ k ∈ Finset.Iic t, ((k : ℝ) - j) ^ 2 * bernsteinBasis t k p :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
              mul_nonneg (sq_nonneg _) (bernsteinBasis_nonneg t k hp0 hp1)
        _ ≤ (t : ℝ) / 4 := hvar
    have hlow : (4 * ((M : ℝ) + 1) ^ 2 - t) / (4 * ((M : ℝ) + 1) ^ 2) ≤
        (2 * (M : ℝ) + 1) * bernsteinBasis t j p := by
      have h1 : 1 - ((t : ℝ) / 4) / ((M : ℝ) + 1) ^ 2 ≤
          (2 * (M : ℝ) + 1) * bernsteinBasis t j p := by linarith
      exact (by field_simp : (4 * ((M : ℝ) + 1) ^ 2 - t) / (4 * ((M : ℝ) + 1) ^ 2) =
        1 - ((t : ℝ) / 4) / ((M : ℝ) + 1) ^ 2).trans_le h1
    let r : ℕ := t % 5
    have hdiv_mod : t = 5 * M + r := (Nat.div_add_mod t 5).symm
    have hr_lt : r < 5 := Nat.mod_lt t (by omega)
    have hpoly : 32 * (2 * (M : ℝ) + 1) ^ 2 * ((M : ℝ) + 1) ^ 4 ≤
        ((4 * ((M : ℝ) + 1) ^ 2 - t) * ((t : ℝ) + 1)) ^ 2 := by
      have ht_cast : (t : ℝ) = 5 * (M : ℝ) + (r : ℝ) := by exact_mod_cast hdiv_mod
      rw [ht_cast]
      interval_cases r
      · have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
        set u : ℝ := (M : ℝ) - 2
        have hu : 0 ≤ u := by linarith
        have hMu : (M : ℝ) = u + 2 := by dsimp [u]; ring
        have hdiff : ((4 * ((M : ℝ) + 1) ^ 2 - (5 * (M : ℝ) + (0 : ℕ))) *
            (5 * (M : ℝ) + (0 : ℕ) + 1)) ^ 2 -
            32 * (2 * (M : ℝ) + 1) ^ 2 * ((M : ℝ) + 1) ^ 4 =
            16996 + 55668 * u + 71741 * u ^ 2 + 47698 * u ^ 3 +
              17489 * u ^ 4 + 3384 * u ^ 5 + 272 * u ^ 6 := by push_cast; rw [hMu]; ring
        have hpos : (0 : ℝ) ≤ 16996 + 55668 * u + 71741 * u ^ 2 + 47698 * u ^ 3 +
            17489 * u ^ 4 + 3384 * u ^ 5 + 272 * u ^ 6 := by positivity
        linarith
      · have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
        set u : ℝ := (M : ℝ) - 1
        have hu : 0 ≤ u := by linarith
        have hMu : (M : ℝ) = u + 1 := by dsimp [u]; ring
        have hdiff : ((4 * ((M : ℝ) + 1) ^ 2 - (5 * (M : ℝ) + (1 : ℕ))) *
            (5 * (M : ℝ) + (1 : ℕ) + 1)) ^ 2 -
            32 * (2 * (M : ℝ) + 1) ^ 2 * ((M : ℝ) + 1) ^ 4 =
            292 + 2420 * u + 6501 * u ^ 2 + 8266 * u ^ 3 +
              5537 * u ^ 4 + 1912 * u ^ 5 + 272 * u ^ 6 := by push_cast; rw [hMu]; ring
        have hpos : (0 : ℝ) ≤ 292 + 2420 * u + 6501 * u ^ 2 + 8266 * u ^ 3 +
            5537 * u ^ 4 + 1912 * u ^ 5 + 272 * u ^ 6 := by positivity
        linarith
      · have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
        set u : ℝ := (M : ℝ) - 1
        have hu : 0 ≤ u := by linarith
        have hMu : (M : ℝ) = u + 1 := by dsimp [u]; ring
        have hdiff : ((4 * ((M : ℝ) + 1) ^ 2 - (5 * (M : ℝ) + (2 : ℕ))) *
            (5 * (M : ℝ) + (2 : ℕ) + 1)) ^ 2 -
            32 * (2 * (M : ℝ) + 1) ^ 2 * ((M : ℝ) + 1) ^ 4 =
            576 + 3792 * u + 8969 * u ^ 2 + 10406 * u ^ 3 +
              6457 * u ^ 4 + 2072 * u ^ 5 + 272 * u ^ 6 := by push_cast; rw [hMu]; ring
        have hpos : (0 : ℝ) ≤ 576 + 3792 * u + 8969 * u ^ 2 + 10406 * u ^ 3 +
            6457 * u ^ 4 + 2072 * u ^ 5 + 272 * u ^ 6 := by positivity
        linarith
      · have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
        set u : ℝ := (M : ℝ) - 1
        have hu : 0 ≤ u := by linarith
        have hMu : (M : ℝ) = u + 1 := by dsimp [u]; ring
        have hdiff : ((4 * ((M : ℝ) + 1) ^ 2 - (5 * (M : ℝ) + (3 : ℕ))) *
            (5 * (M : ℝ) + (3 : ℕ) + 1)) ^ 2 -
            32 * (2 * (M : ℝ) + 1) ^ 2 * ((M : ℝ) + 1) ^ 4 =
            576 + 4656 * u + 11177 * u ^ 2 + 12562 * u ^ 3 +
              7409 * u ^ 4 + 2232 * u ^ 5 + 272 * u ^ 6 := by push_cast; rw [hMu]; ring
        have hpos : (0 : ℝ) ≤ 576 + 4656 * u + 11177 * u ^ 2 + 12562 * u ^ 3 +
            7409 * u ^ 4 + 2232 * u ^ 5 + 272 * u ^ 6 := by positivity
        linarith
      · have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
        set u : ℝ := (M : ℝ) - 1
        have hu : 0 ≤ u := by linarith
        have hMu : (M : ℝ) = u + 1 := by dsimp [u]; ring
        have hdiff : ((4 * ((M : ℝ) + 1) ^ 2 - (5 * (M : ℝ) + (4 : ℕ))) *
            (5 * (M : ℝ) + (4 : ℕ) + 1)) ^ 2 -
            32 * (2 * (M : ℝ) + 1) ^ 2 * ((M : ℝ) + 1) ^ 4 =
            292 + 4940 * u + 13077 * u ^ 2 + 14734 * u ^ 3 +
              8393 * u ^ 4 + 2392 * u ^ 5 + 272 * u ^ 6 := by push_cast; rw [hMu]; ring
        have hpos : (0 : ℝ) ≤ 292 + 4940 * u + 13077 * u ^ 2 + 14734 * u ^ 3 +
            8393 * u ^ 4 + 2392 * u ^ 5 + 272 * u ^ 6 := by positivity
        linarith
    have hnum_nn : 0 ≤ 4 * ((M : ℝ) + 1) ^ 2 - t := by
      have htr : (t : ℝ) ≤ 5 * (M : ℝ) + 4 := by exact_mod_cast (show t ≤ 5 * M + 4 by omega)
      have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
      have hsqM : 5 * (M : ℝ) + 4 ≤ 4 * ((M : ℝ) + 1) ^ 2 := by
        linarith [sq_nonneg (M : ℝ)]
      linarith
    have hden_pos : (0 : ℝ) < (2 * (M : ℝ) + 1) * (4 * ((M : ℝ) + 1) ^ 2) := by positivity
    have hdiv_ge : (4 * ((M : ℝ) + 1) ^ 2 - t) * ((t : ℝ) + 1) /
        ((2 * (M : ℝ) + 1) * (4 * ((M : ℝ) + 1) ^ 2)) ≤
        ((t : ℝ) + 1) * bernsteinBasis t j p := by
      rw [div_le_iff₀ hden_pos]
      have hlow' : 4 * ((M : ℝ) + 1) ^ 2 - t ≤
          (2 * (M : ℝ) + 1) * bernsteinBasis t j p * (4 * ((M : ℝ) + 1) ^ 2) :=
        (div_le_iff₀ (by positivity)).mp hlow
      exact (mul_le_mul_of_nonneg_right hlow' (by positivity)).trans_eq (by ring)
    have hsq_ge := pow_le_pow_left₀ (div_nonneg (mul_nonneg hnum_nn (by positivity)) hden_pos.le)
      hdiv_ge 2
    refine le_trans ?_ hsq_ge
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hden_pos)]
    exact (by ring : 2 * ((2 * (M : ℝ) + 1) * (4 * ((M : ℝ) + 1) ^ 2)) ^ 2 =
      32 * (2 * (M : ℝ) + 1) ^ 2 * ((M : ℝ) + 1) ^ 4).trans_le hpoly

/-- Sharpened Vinayak et al. saddle-point bound for `2 ≤ t`:
`|chebBernsteinCoeff t m j| ≤ ((t + 1) / √2) * exp (m ^ 2 / t)` for all `m < t` and `j ≤ t`. -/
private lemma abs_chebBernsteinCoeff_le_exp_div_sqrt_two {t m j : ℕ} (ht2 : 2 ≤ t)
    (hmt : m < t) (hjt : j ≤ t) :
    |chebBernsteinCoeff t m j| ≤ (((t : ℝ) + 1) / Real.sqrt 2) * Real.exp ((m : ℝ) ^ 2 / t) := by
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have ht2R : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have h1le_coeff : 1 ≤ ((t : ℝ) + 1) / Real.sqrt 2 := by
    rw [one_le_div hsqrt2]
    have hsq : Real.sqrt 2 ≤ 3 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith
  have hexp_ge : 1 ≤ Real.exp ((m : ℝ) ^ 2 / t) := Real.one_le_exp (by positivity)
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [chebBernsteinCoeff_zero_right hmt.le, abs_pow, abs_neg, abs_one, one_pow]; nlinarith
  rcases eq_or_ne j t with rfl | hjt_eq
  · rw [chebBernsteinCoeff_self_right hmt.le, abs_one]; nlinarith
  have ⟨hj_pos, hj_lt⟩ : 0 < j ∧ j < t := ⟨Nat.pos_of_ne_zero hj0, lt_of_le_of_ne hjt hjt_eq⟩
  let r : ℝ := (j : ℝ) / (t - j : ℝ)
  have hr : 0 < r := div_pos (by positivity) (sub_pos.mpr (by exact_mod_cast hj_lt))
  have hF_int : ∫ φ in (0 : ℝ)..Real.pi,
        chebSaddleF t m r φ * Complex.exp (-Complex.I * ((2 * j : ℕ) : ℝ) * (φ : ℂ)) =
      (Real.pi : ℂ) * (((t.choose j : ℝ) * chebBernsteinCoeff t m j * r ^ j : ℝ) : ℂ) := by
    simp_rw [show ∀ φ : ℝ,
        chebSaddleF t m r φ * Complex.exp (-Complex.I * ((2 * j : ℕ) : ℝ) * (φ : ℂ)) =
          ∑ k ∈ Finset.Iic t, (((t.choose k : ℝ) * chebBernsteinCoeff t m k * r ^ k : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((2 * k : ℕ) : ℝ) * (φ : ℂ)) *
              Complex.exp (-Complex.I * ((2 * j : ℕ) : ℝ) * (φ : ℂ))) by
      intro φ; rw [chebSaddleF_eq_sum hmt.le hr.le φ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring]
    rw [intervalIntegral.integral_finsetSum
      (fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)]
    simp_rw [intervalIntegral.integral_const_mul, integral_cexp_two_mul_sub]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hjn ↦ absurd (Finset.mem_Iic.mpr hjt) hjn)]; simp [mul_comm]
  have hLHS : ‖∫ φ in (0 : ℝ)..Real.pi, chebSaddleF t m r φ *
        Complex.exp (-Complex.I * ((2 * j : ℕ) : ℝ) * (φ : ℂ))‖ =
      Real.pi * ((t.choose j : ℝ) * |chebBernsteinCoeff t m j| * r ^ j) := by
    rw [hF_int, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hr.le j)]
  have hRHS : ‖∫ φ in (0 : ℝ)..Real.pi, chebSaddleF t m r φ *
        Complex.exp (-Complex.I * ((2 * j : ℕ) : ℝ) * (φ : ℂ))‖ ≤
      (1 + r) ^ t * Real.exp ((m : ℝ) ^ 2 / t) * Real.pi := by
    simpa [sub_zero, abs_of_pos Real.pi_pos] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := fun φ ↦
        chebSaddleF t m r φ * Complex.exp (-Complex.I * ((2 * j : ℕ) : ℝ) * (φ : ℂ)))
        (a := 0) (b := Real.pi) (C := (1 + r) ^ t * Real.exp ((m : ℝ) ^ 2 / t)) fun φ _ ↦ by
      rw [norm_mul, show ‖Complex.exp (-Complex.I * ((2 * j : ℕ) : ℝ) * (φ : ℂ))‖ = 1 by
        rw [show -Complex.I * ((2 * j : ℕ) : ℝ) * (φ : ℂ) =
          ((-(2 * j : ℝ) * φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _, mul_one]; exact norm_chebSaddleF_le hmt hr φ
  have hden_pos : 0 < (t.choose j : ℝ) * r ^ j :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hjt)) (pow_pos hr j)
  have hmode2 : (1 + r) ^ t / ((t.choose j : ℝ) * r ^ j) ≤ ((t : ℝ) + 1) / Real.sqrt 2 := by
    have hm := binomial_mode_lower_bound hj_pos hj_lt
    have hdiv := one_div_le_one_div_of_le (by positivity) hm
    simpa [one_div_div] using hdiv
  exact (((le_div_iff₀ hden_pos).mpr (by nlinarith [Real.pi_pos])).trans_eq
    (div_mul_eq_mul_div _ _ _).symm).trans (mul_le_mul_of_nonneg_right hmode2 (Real.exp_pos _).le)

/-- Vinayak et al. Lemma 4.4 saddle-point bound
`|chebBernsteinCoeff t m j| ≤ (t + 1) * exp (m ^ 2 / t)` for all `m < t` and `j ≤ t`. -/
theorem abs_chebBernsteinCoeff_le_exp {t m j : ℕ} (hmt : m < t) (hjt : j ≤ t) :
    |chebBernsteinCoeff t m j| ≤ ((t : ℝ) + 1) * Real.exp ((m : ℝ) ^ 2 / t) := by
  by_cases ht2 : 2 ≤ t
  · refine (abs_chebBernsteinCoeff_le_exp_div_sqrt_two ht2 hmt hjt).trans ?_
    refine mul_le_mul_of_nonneg_right (div_le_self (by positivity) ?_) (Real.exp_pos _).le
    rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
  · obtain ⟨rfl, rfl⟩ : t = 1 ∧ m = 0 := ⟨by omega, by omega⟩
    interval_cases j <;> simp [chebBernsteinCoeff_zero_right, chebBernsteinCoeff_self_right]

/-- Generic Cauchy–Schwarz `ℓ¹–ℓ²` bound for finite linear combinations. -/
private lemma abs_sum_mul_le_sqrt_mul {k : ℕ} {a c : Fin (k + 1) → ℝ}
    (ha : ∑ m : Fin (k + 1), a m ^ 2 ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ m : Fin (k + 1), |c m| ≤ M) :
    |∑ m : Fin (k + 1), a m * c m| ≤ Real.sqrt ((k : ℝ) + 1) * M := by
  have hC : ∑ m : Fin (k + 1), c m ^ 2 ≤ ((k : ℝ) + 1) * M ^ 2 := (Finset.sum_le_sum fun m _ ↦
    (sq_abs (c m)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (hc m) 2).trans_eq (by simp)
  have hsq : (∑ m : Fin (k + 1), a m * c m) ^ 2 ≤ (Real.sqrt ((k : ℝ) + 1) * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a c).trans ((mul_le_mul ha hC
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact abs_le_of_sq_le_sq hsq (by positivity)

/-- Combined Chebyshev-to-Bernstein coefficient bound (`\label{prop:coeff_bound}`, eqs. 966–969)
for `‖a‖₂² ≤ 1` and `k ≤ t`: gives `√(t + 1) * 2 ^ t` when `k = t`, `√(k + 1) * e ^ k` for all
`k ≤ t`, and exact `√k * (t + 1) * exp (k ^ 2 / t)` when `1 ≤ k < t` (matching `√t < k < t`). -/
theorem prop_coeff_bound {t k : ℕ} (hkt : k ≤ t) {a : Fin (k + 1) → ℝ}
    (ha : ∑ m : Fin (k + 1), a m ^ 2 ≤ 1) (j : Fin (t + 1)) :
    (k = t → |∑ m : Fin (k + 1), a m * chebBernsteinCoeff t m j| ≤
        Real.sqrt ((t : ℝ) + 1) * (2 : ℝ) ^ t) ∧
      |∑ m : Fin (k + 1), a m * chebBernsteinCoeff t m j| ≤
        Real.sqrt ((k : ℝ) + 1) * Real.exp k ∧
      (1 ≤ k → k < t → |∑ m : Fin (k + 1), a m * chebBernsteinCoeff t m j| ≤
        Real.sqrt k * ((t : ℝ) + 1) * Real.exp ((k : ℝ) ^ 2 / t)) := by
  have h2pow : |∑ m : Fin (k + 1), a m * chebBernsteinCoeff t m j| ≤
      Real.sqrt ((k : ℝ) + 1) * (2 : ℝ) ^ k :=
    abs_sum_mul_le_sqrt_mul ha (by positivity) fun m ↦
      (abs_chebBernsteinCoeff_le_two_pow ((Nat.lt_succ_iff.mp m.isLt).trans hkt)
        (Nat.lt_succ_iff.mp j.isLt)).trans (pow_le_pow_right₀ (by norm_num)
          (Nat.lt_succ_iff.mp m.isLt))
  refine ⟨by rintro rfl; exact h2pow, ?_, fun hk1 hlt ↦ ?_⟩
  · have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h2pow.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2e k)
      (by positivity)).trans_eq (by rw [← Real.exp_nat_mul, mul_one]))
  · have ht2 : 2 ≤ t := by omega
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hk_ratio : Real.sqrt ((k : ℝ) + 1) / Real.sqrt 2 ≤ Real.sqrt k := by
      have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      rw [div_le_iff₀ hsqrt2, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hcs := abs_sum_mul_le_sqrt_mul ha (by positivity)
      (M := (((t : ℝ) + 1) / Real.sqrt 2) * Real.exp ((k : ℝ) ^ 2 / t)) fun m ↦ by
        have hm_le : (m : ℕ) ≤ k := Nat.lt_succ_iff.mp m.isLt
        have hm2 : (m : ℝ) ^ 2 / t ≤ (k : ℝ) ^ 2 / t := by gcongr
        exact (abs_chebBernsteinCoeff_le_exp_div_sqrt_two ht2 (lt_of_le_of_lt hm_le hlt)
          (Nat.lt_succ_iff.mp j.isLt)).trans (by gcongr)
    calc |∑ m : Fin (k + 1), a m * chebBernsteinCoeff t m j|
        ≤ (Real.sqrt ((k : ℝ) + 1) / Real.sqrt 2) *
            (((t : ℝ) + 1) * Real.exp ((k : ℝ) ^ 2 / t)) :=
          hcs.trans_eq (by ring)
      _ ≤ Real.sqrt k * ((t : ℝ) + 1) * Real.exp ((k : ℝ) ^ 2 / t) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hk_ratio (by positivity)

/-- Sharpened coefficient bound when `‖a‖₂² ≤ 1 / 2` and `1 ≤ k`, yielding the `√k` factor. -/
theorem prop_coeff_bound_of_half {t k : ℕ} (hk : 1 ≤ k) (hkt : k ≤ t) {a : Fin (k + 1) → ℝ}
    (ha : ∑ m : Fin (k + 1), a m ^ 2 ≤ 1 / 2) (j : Fin (t + 1)) :
    (k = t → |∑ m : Fin (k + 1), a m * chebBernsteinCoeff t m j| ≤
        Real.sqrt t * (2 : ℝ) ^ t) ∧
      |∑ m : Fin (k + 1), a m * chebBernsteinCoeff t m j| ≤ Real.sqrt k * Real.exp k ∧
      (k < t → |∑ m : Fin (k + 1), a m * chebBernsteinCoeff t m j| ≤
        Real.sqrt k * ((t : ℝ) + 1) * Real.exp ((k : ℝ) ^ 2 / t)) := by
  let b : Fin (k + 1) → ℝ := fun m ↦ Real.sqrt 2 * a m
  have hb : ∑ m : Fin (k + 1), b m ^ 2 ≤ 1 := by
    have heq : ∑ m : Fin (k + 1), b m ^ 2 = 2 * ∑ m : Fin (k + 1), a m ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by
        dsimp [b]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hmain := prop_coeff_bound hkt hb j
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hk_ratio : Real.sqrt ((k : ℝ) + 1) / Real.sqrt 2 ≤ Real.sqrt k := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_iff₀ hsqrt2, ← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt (by linarith)
  have hdiv : |∑ m : Fin (k + 1), a m * chebBernsteinCoeff t m j| =
      |∑ m : Fin (k + 1), b m * chebBernsteinCoeff t m j| / Real.sqrt 2 := by
    rw [show ∑ m : Fin (k + 1), b m * chebBernsteinCoeff t m j =
        Real.sqrt 2 * ∑ m : Fin (k + 1), a m * chebBernsteinCoeff t m j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by dsimp [b]; ring,
      abs_mul, abs_of_pos hsqrt2, mul_div_cancel_left₀ _ hsqrt2.ne']
  have hscale {M : ℝ} (hM : 0 ≤ M)
      (hbd : |∑ m : Fin (k + 1), b m * chebBernsteinCoeff t m j| ≤ Real.sqrt ((k : ℝ) + 1) * M) :
      |∑ m : Fin (k + 1), a m * chebBernsteinCoeff t m j| ≤ Real.sqrt k * M := by
    rw [hdiv]; exact ((div_le_div_of_nonneg_right hbd hsqrt2.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hk_ratio hM)
  refine ⟨fun hkt' ↦ by subst hkt'; exact hscale (by positivity) (hmain.1 rfl),
    hscale (by positivity) hmain.2.1, fun hlt ↦ ?_⟩
  exact (prop_coeff_bound hkt (ha.trans (by norm_num)) j).2.2 hk hlt

end
end Papers.arxiv_2504_13977
