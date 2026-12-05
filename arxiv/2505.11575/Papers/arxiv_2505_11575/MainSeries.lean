module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "On Some Series Involving the Central Binomial Coefficients", arXiv:2505.11575 (v1),
   https://arxiv.org/abs/2505.11575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexArctan
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.Analysis.SpecialFunctions.Artanh

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Generating Series Involving Central Binomial Coefficients and Repeating Sign Patterns

This module formalizes the special-function definitions, introductory Catalan and Binet identities,
complex inverse-sine decomposition, first- and second-order radical derivatives, Maclaurin
expansion of $\arcsin$, six primary central-binomial power series with sign patterns
$(-1)^{\lceil n/2 \rceil}$ and $(-1)^{\lfloor n/2 \rfloor}$, endpoint behavior, and four-step
bisected corollaries from Sections 1–2 of Adegoke, Frontczak, and Goy (`arXiv:2505.11575v1`),
proved under standard Lean axioms.

## Main declarations

* `silverRatio`, `arccot`, `arccoth`, `complexArcsin`, `complexArtanh`, `neg_one_zpow_ceil_half`,
  `neg_one_zpow_floor_half`, `one_add_I_mul_I_pow`, `re_one_add_I_pow_odd`, `im_one_add_I_pow_odd`,
  `choose_two_mul_eq_succ_mul_catalan`, `coe_intFib_binet`, `coe_intLucas_binet`.
* `re_complexArcsin_one_add_I_mul`, `im_complexArcsin_one_add_I_mul`, `deriv_arctan_div_sqrt`,
  `deriv_artanh_div_sqrt`, `hasDerivAt_deriv_artanh_div_sqrt`, `deriv_sq_arctan_div_sqrt`,
  `deriv_sq_artanh_div_sqrt`, `mul_deriv_arctan_artanh_div_sqrt`,
  `mul_deriv_sq_arctan_artanh_div_sqrt`.
* `hasSum_arcsin`, `hasSum_ceil_centralBinom_div_odd`, `hasSum_floor_centralBinom_div_odd`,
  `hasSum_ceil_centralBinom`, `tendsto_sum_ceil_centralBinom`, `hasSum_floor_centralBinom`,
  `tendsto_sum_floor_centralBinom`, `hasSum_ceil_mul_centralBinom`, `hasSum_floor_mul_centralBinom`,
  `not_tendsto_sum_Icc_ceil_mul_centralBinom_of_abs_eq_one`, `hasSum_choose_four_mul_div`,
  `hasSum_choose_four_mul_add_two_div`.

## Source correspondence

* Section 1, p. 2, Catalan relation & Eq. `(1.1)`: `choose_two_mul_eq_succ_mul_catalan`,
  `coe_intFib_binet`, `coe_intLucas_binet`.
* Section 2, Lemmas 1–2, Theorem 3, & Corollary 9: `re_complexArcsin_one_add_I_mul` through
  `tsum_choose_four_mul_add_two_div`.
-/

public section

noncomputable section

open Filter
open scoped Topology Real

namespace Papers.arxiv_2505_11575

private lemma add_I_mul_ofReal_re (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).re = a := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]; ring
private lemma add_I_mul_ofReal_im (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re]; ring
private lemma mul_add_I_mul (a b c d : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)) *
    ((c : ℂ) + Complex.I * (d : ℂ)) = ((a * c - b * d : ℝ) : ℂ) +
      Complex.I * ((a * d + b * c : ℝ) : ℂ) := by
  rw [show ((a : ℂ) + Complex.I * (b : ℂ)) * ((c : ℂ) + Complex.I * (d : ℂ)) = ((a * c : ℝ) : ℂ) +
    Complex.I ^ 2 * ((b * d : ℝ) : ℂ) + Complex.I * ((a * d + b * c : ℝ) : ℂ) by push_cast; ring,
    Complex.I_sq]; push_cast; ring
private lemma sq_add_I_mul (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)) ^ 2 =
    ((a ^ 2 - b ^ 2 : ℝ) : ℂ) + Complex.I * ((2 * a * b : ℝ) : ℂ) := by
  rw [sq, mul_add_I_mul]; push_cast; ring
private lemma hasSum_re_of_add_I_mul {f g : ℕ → ℝ} {a b : ℝ}
    (h : HasSum (fun n ↦ (f n : ℂ) + Complex.I * (g n : ℂ)) ((a : ℂ) + Complex.I * (b : ℂ))) :
    HasSum f a := by simpa only [add_I_mul_ofReal_re] using Complex.hasSum_re h
private lemma hasSum_im_of_add_I_mul {f g : ℕ → ℝ} {a b : ℝ}
    (h : HasSum (fun n ↦ (f n : ℂ) + Complex.I * (g n : ℂ)) ((a : ℂ) + Complex.I * (b : ℂ))) :
    HasSum g b := by simpa only [add_I_mul_ofReal_im] using Complex.hasSum_im h

/-! ### Special functions, constants, and sign-exponent lemmas -/

/-- The silver ratio $\delta = 1 + \sqrt{2}$. -/
def silverRatio : ℝ := 1 + Real.sqrt 2

/-- Defining formula for `silverRatio`. -/
theorem silverRatio_def : silverRatio = 1 + Real.sqrt 2 := by rfl

/-- The silver ratio is strictly positive. -/
theorem silverRatio_pos : 0 < silverRatio := by rw [silverRatio_def]; positivity

/-- Reciprocal identity $\delta^{-1} = \sqrt{2} - 1$ for the silver ratio. -/
theorem inv_silverRatio : silverRatio⁻¹ = Real.sqrt 2 - 1 := inv_eq_of_mul_eq_one_right <| by
  rw [silverRatio_def]; nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]

/-- Quadratic relation $\delta^2 = 2 \delta + 1$ satisfied by the silver ratio. -/
theorem silverRatio_sq : silverRatio ^ 2 = 2 * silverRatio + 1 := by
  rw [silverRatio_def]; nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]

/-- The real inverse cotangent $\mathrm{arccot}(x) = \pi / 2 - \arctan x$. -/
def arccot (x : ℝ) : ℝ := Real.pi / 2 - Real.arctan x

/-- Defining formula for `arccot`. -/
theorem arccot_def (x : ℝ) : arccot x = Real.pi / 2 - Real.arctan x := by rfl

/-- Value of `arccot` at the origin: $\mathrm{arccot}(0) = \pi / 2$. -/
@[simp, grind =] theorem arccot_zero : arccot 0 = Real.pi / 2 := by simp [arccot]

/-- For $x > 0$, $\mathrm{arccot}(x) = \arctan(x^{-1})$. -/
theorem arccot_eq_arctan_inv {x : ℝ} (hx : 0 < x) : arccot x = Real.arctan x⁻¹ := by
  rw [arccot_def, Real.arctan_inv_of_pos hx]

/-- Right-inverse identity $\cot(\mathrm{arccot}(x)) = x$ for every $x \in \mathbb{R}$. -/
@[simp, grind =] theorem cot_arccot (x : ℝ) : Real.cot (arccot x) = x := by
  rw [arccot_def, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    ← Real.tan_eq_sin_div_cos, Real.tan_arctan]

/-- Real inverse hyperbolic cotangent $\mathrm{arccoth}(x) = \frac{1}{2}\log\frac{x + 1}{x - 1}$. -/
def arccoth (x : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log ((x + 1) / (x - 1))

/-- Defining formula for `arccoth`. -/
theorem arccoth_def (x : ℝ) : arccoth x = (1 / 2 : ℝ) * Real.log ((x + 1) / (x - 1)) := by rfl

/-- Totalized value $\mathrm{arccoth}(0) = 0$. -/
@[simp, grind =] theorem arccoth_zero : arccoth 0 = 0 := by rw [arccoth_def]; norm_num

/-- For $|x| > 1$, $\mathrm{arccoth}(x) = \mathrm{artanh}(x^{-1})$. -/
theorem arccoth_eq_artanh_inv {x : ℝ} (hx : 1 < |x|) : arccoth x = Real.artanh x⁻¹ := by
  have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx; linarith
  have hinv_abs : |x⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hx
  rw [arccoth_def, Real.artanh_eq_half_log (abs_le.mp hinv_abs.le)]; congr 2; field_simp [hx_ne]

/-- Principal branch of complex $\arcsin z = -i \log\bigl(i z + (1 - z^2)^{1/2}\bigr)$. -/
def complexArcsin (z : ℂ) : ℂ :=
  -Complex.I * Complex.log (Complex.I * z + (1 - z ^ 2) ^ ((1 : ℂ) / 2))

/-- Defining formula for `complexArcsin`. -/
theorem complexArcsin_def (z : ℂ) :
    complexArcsin z = -Complex.I * Complex.log (Complex.I * z + (1 - z ^ 2) ^ ((1 : ℂ) / 2)) := by
  rfl

/-- Value of `complexArcsin` at the origin: $\arcsin 0 = 0$. -/
@[simp, grind =] theorem complexArcsin_zero : complexArcsin 0 = 0 := by simp [complexArcsin]
private lemma cpow_one_half_sq (w : ℂ) : (w ^ ((1 : ℂ) / 2)) ^ 2 = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul, Nat.cast_ofNat,
      show (2 : ℂ) * (Complex.log w * (1 / 2)) = Complex.log w by ring, Complex.exp_log hw]
private lemma cpow_one_half_re_nonneg (w : ℂ) : 0 ≤ (w ^ ((1 : ℂ) / 2)).re := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
    have him : (Complex.log w * ((1 : ℂ) / 2)).im = w.arg / 2 := by
      rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]; ring
    exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Complex.neg_pi_lt_arg w, him], by linarith [Complex.arg_le_pi w, him]⟩)
private lemma complexArcsin_arg_ne_zero (z : ℂ) :
    Complex.I * z + (1 - z ^ 2) ^ ((1 : ℂ) / 2) ≠ 0 := fun h ↦ by
  have hsq := cpow_one_half_sq (1 - z ^ 2)
  rw [eq_neg_of_add_eq_zero_right h, neg_sq, mul_pow, Complex.I_sq] at hsq
  exact one_ne_zero (by linear_combination -hsq : (1 : ℂ) = 0)
private lemma complexArcsin_arg_mem_slitPlane (z : ℂ) :
    Complex.I * z + (1 - z ^ 2) ^ ((1 : ℂ) / 2) ∈ Complex.slitPlane := by
  set s : ℂ := (1 - z ^ 2) ^ ((1 : ℂ) / 2); set u : ℂ := Complex.I * z + s
  rw [Complex.mem_slitPlane_iff]; by_contra hnot; push Not at hnot; obtain ⟨hure, huim⟩ := hnot
  have hur_lt : u.re < 0 := lt_of_le_of_ne hure fun hr0 ↦
    complexArcsin_arg_ne_zero z (Complex.ext hr0 huim)
  have hu_eq : u = (u.re : ℂ) := Complex.ext rfl huim
  have hs_eq : s = (u.re : ℂ) - Complex.I * z := by dsimp [u] at hu_eq; linear_combination hu_eq
  have hsq : 1 - z ^ 2 = (u.re : ℂ) ^ 2 - 2 * (u.re : ℂ) * (Complex.I * z) +
      Complex.I ^ 2 * z ^ 2 := by
    rw [← cpow_one_half_sq (1 - z ^ 2)]; change s ^ 2 = _; rw [hs_eq]; ring
  rw [Complex.I_sq] at hsq
  have hIz : ((2 * u.re : ℝ) : ℂ) * (Complex.I * z) = ((u.re ^ 2 - 1 : ℝ) : ℂ) := by
    push_cast; linear_combination hsq
  have hre_ne : (2 * u.re : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hur_lt.ne
  have hIz_real : Complex.I * z = (((u.re ^ 2 - 1) / (2 * u.re) : ℝ) : ℂ) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hre_ne)
      (by rw [hIz, ← Complex.ofReal_mul, mul_div_cancel₀ _ hre_ne])
  have hs_re : s.re = (u.re ^ 2 + 1) / (2 * u.re) := by
    rw [hs_eq, hIz_real, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    field_simp [hre_ne]; ring
  linarith [cpow_one_half_re_nonneg (1 - z ^ 2),
    hs_re ▸ div_neg_of_pos_of_neg (by positivity : 0 < u.re ^ 2 + 1) (by linarith : 2 * u.re < 0)]

/-- Right-inverse identity $\sin(\arcsin z) = z$ for every $z \in \mathbb{C}$. -/
@[simp, grind =] theorem sin_complexArcsin (z : ℂ) : Complex.sin (complexArcsin z) = z := by
  set s : ℂ := (1 - z ^ 2) ^ ((1 : ℂ) / 2); set u : ℂ := Complex.I * z + s
  have hu_mul : u * (s - Complex.I * z) = 1 := by
    rw [show u * (s - Complex.I * z) = s ^ 2 - Complex.I ^ 2 * z ^ 2 by dsimp [u]; ring,
      cpow_one_half_sq, Complex.I_sq]; ring
  have hI (w : ℂ) : (-Complex.I * w) * Complex.I = w := by
    rw [show (-Complex.I * w) * Complex.I = -(Complex.I ^ 2) * w by ring, Complex.I_sq]; ring
  rw [Complex.sin, complexArcsin_def]
  change (Complex.exp (-(-Complex.I * Complex.log u) * Complex.I) -
      Complex.exp ((-Complex.I * Complex.log u) * Complex.I)) * Complex.I / 2 = z
  rw [neg_mul (-Complex.I * Complex.log u) Complex.I, hI, Complex.exp_neg,
    Complex.exp_log (complexArcsin_arg_ne_zero z), inv_eq_of_mul_eq_one_right hu_mul,
    show (s - Complex.I * z - u) * Complex.I / 2 = -(Complex.I ^ 2) * z by dsimp [u]; ring,
    Complex.I_sq]; ring

/-- Compatibility of `complexArcsin` with `Real.arcsin` on $[-1, 1]$. -/
theorem complexArcsin_ofReal {x : ℝ} (hx : |x| ≤ 1) : complexArcsin x = Real.arcsin x := by
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
  have hcpow : (1 - (x : ℂ) ^ 2) ^ ((1 : ℂ) / 2) = (Real.sqrt (1 - x ^ 2) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by nlinarith [hx_mem.1, hx_mem.2])]; push_cast; rfl
  set θ : ℝ := Real.arcsin x
  have hsin : Real.sin θ = x := Real.sin_arcsin' hx_mem
  have hcos : Real.cos θ = Real.sqrt (1 - x ^ 2) := Real.cos_arcsin x
  have hexp : Complex.I * (x : ℂ) + (1 - (x : ℂ) ^ 2) ^ ((1 : ℂ) / 2) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [hcpow, ← hcos, ← hsin, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  rw [complexArcsin_def, hexp, Complex.log_exp
    (by simp [θ]; linarith [Real.neg_pi_div_two_le_arcsin x, Real.pi_pos])
    (by simp [θ]; linarith [Real.arcsin_le_pi_div_two x, Real.pi_pos]),
    show -Complex.I * ((θ : ℂ) * Complex.I) = -(Complex.I ^ 2) * (θ : ℂ) by ring,
    Complex.I_sq]; ring

/-- Principal branch of complex $\mathrm{artanh}\, z = \frac{1}{2}\log\frac{1 + z}{1 - z}$. -/
def complexArtanh (z : ℂ) : ℂ := (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))

/-- Defining formula for `complexArtanh`. -/
theorem complexArtanh_def (z : ℂ) :
    complexArtanh z = (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z)) := by rfl

/-- Value of `complexArtanh` at the origin: $\mathrm{artanh}\, 0 = 0$. -/
@[simp, grind =] theorem complexArtanh_zero : complexArtanh 0 = 0 := by simp [complexArtanh]

/-- Compatibility of `complexArtanh` with `Real.artanh` on $(-1, 1)$. -/
theorem complexArtanh_ofReal {x : ℝ} (hx : |x| < 1) : complexArtanh x = Real.artanh x := by
  obtain ⟨hx1, hx2⟩ := abs_lt.mp hx
  rw [Real.artanh_eq_half_log ⟨hx1.le, hx2.le⟩, Complex.ofReal_mul,
    Complex.ofReal_log (div_nonneg (by linarith) (by linarith)), complexArtanh_def]; push_cast; rfl

/-- Imaginary-argument rotation $\arctan(i z) = i\,\mathrm{artanh}(z)$ on $\|z\| < 1$. -/
theorem arctan_mul_I {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.arctan (Complex.I * z) = Complex.I * complexArtanh z := by
  set w : ℂ := -Complex.I * z
  have hw : w ∈ Complex.arctanSlitPlane :=
    Or.inr ((Complex.abs_im_le_norm w).trans_lt (by simpa [w] using hz))
  have hwI : w * Complex.I = z := by
    rw [show (-Complex.I * z) * Complex.I = -(Complex.I ^ 2) * z by ring, Complex.I_sq]; ring
  set q : ℂ := (1 + z) / (1 - z)
  have hq : q ∈ Complex.slitPlane := by
    simpa [q, hwI] using Complex.one_add_mul_I_div_one_sub_mul_I_mem_slitPlane_iff.mpr hw
  have hzI : Complex.I * z * Complex.I = -z := by
    rw [show Complex.I * z * Complex.I = Complex.I ^ 2 * z by ring, Complex.I_sq]; ring
  rw [Complex.arctan, hzI, sub_neg_eq_add, ← sub_eq_add_neg,
    show (1 - z) / (1 + z) = q⁻¹ by dsimp [q]; rw [inv_div],
    Complex.log_inv q (Complex.mem_slitPlane_iff_arg.mp hq).1, complexArtanh_def]; ring

/-- Imaginary-argument rotation $\mathrm{artanh}(i z) = i \arctan z$ on $\|z\| < 1$. -/
theorem complexArtanh_mul_I {z : ℂ} (hz : ‖z‖ < 1) :
    complexArtanh (Complex.I * z) = Complex.I * Complex.arctan z := by
  have h := arctan_mul_I (show ‖-Complex.I * z‖ < 1 by simpa using hz)
  rw [show Complex.I * (-Complex.I * z) = z by
    rw [show Complex.I * (-Complex.I * z) = -(Complex.I ^ 2) * z by ring, Complex.I_sq]; ring] at h
  set q : ℂ := (1 + Complex.I * z) / (1 - Complex.I * z)
  have hq : q ∈ Complex.slitPlane := by
    simpa [q, mul_comm] using Complex.one_add_mul_I_div_one_sub_mul_I_mem_slitPlane_iff.mpr
      (Or.inr ((Complex.abs_im_le_norm z).trans_lt hz))
  have hodd : complexArtanh (-Complex.I * z) = -complexArtanh (Complex.I * z) := by
    rw [complexArtanh_def, complexArtanh_def,
      show (1 + -Complex.I * z) / (1 - -Complex.I * z) = q⁻¹ by dsimp [q]; rw [inv_div]; ring_nf,
      Complex.log_inv q (Complex.mem_slitPlane_iff_arg.mp hq).1]; ring
  rw [hodd] at h; rw [h, show Complex.I * (Complex.I * -complexArtanh (Complex.I * z)) =
    -(Complex.I ^ 2) * complexArtanh (Complex.I * z) by ring, Complex.I_sq]; ring
private lemma ceil_half_natCast (n : ℕ) : (⌈(n : ℝ) / 2⌉ : ℤ) = ((n + 1) / 2 : ℕ) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show (2 * k + 1) / 2 = k by omega]; push_cast
    rw [mul_div_cancel_left₀ (k : ℝ) two_ne_zero, Int.ceil_natCast]
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, Int.ceil_eq_iff]; push_cast
    constructor <;> linarith
private lemma floor_half_natCast (n : ℕ) : (⌊(n : ℝ) / 2⌋ : ℤ) = (n / 2 : ℕ) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show (2 * k) / 2 = k by omega]; push_cast
    rw [mul_div_cancel_left₀ (k : ℝ) two_ne_zero, Int.floor_natCast]
  · rw [show (2 * k + 1) / 2 = k by omega, Int.floor_eq_iff]; push_cast
    constructor <;> linarith

/-- Sign-exponent simplification $(-1)^{\lceil n/2 \rceil} = (-1)^{(n + 1) / 2}$. -/
theorem neg_one_zpow_ceil_half (n : ℕ) :
    (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) = (-1 : ℝ) ^ ((n + 1) / 2) := by
  rw [ceil_half_natCast, zpow_natCast]

/-- Sign-exponent simplification $(-1)^{\lfloor n/2 \rfloor} = (-1)^{n / 2}$. -/
theorem neg_one_zpow_floor_half (n : ℕ) : (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) = (-1 : ℝ) ^ (n / 2) := by
  rw [floor_half_natCast, zpow_natCast]

/-- Unit identity $(1 + i) i^n = (-1)^{\lceil n/2 \rceil} + i (-1)^{\lfloor n/2 \rfloor}$. -/
theorem one_add_I_mul_I_pow (n : ℕ) :
    (1 + Complex.I) * Complex.I ^ n = (((-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) : ℝ) : ℂ) +
      Complex.I * (((-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) : ℝ) : ℂ) := by
  rw [ceil_half_natCast, floor_half_natCast, zpow_natCast, zpow_natCast]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega, pow_mul, Complex.I_sq]
    push_cast; ring
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega,
      pow_succ Complex.I, pow_mul, Complex.I_sq, pow_succ (-1 : ℝ)]; push_cast
    rw [show (1 + Complex.I) * ((-1 : ℂ) ^ k * Complex.I) =
      Complex.I ^ 2 * (-1 : ℂ) ^ k + Complex.I * (-1 : ℂ) ^ k by ring, Complex.I_sq]; ring

/-- Odd powers $(1 + i)^{2n+1} = (-1)^{\lceil n/2 \rceil} 2^n + i(-1)^{\lfloor n/2 \rfloor} 2^n$. -/
theorem one_add_I_pow_odd (n : ℕ) :
    (1 + Complex.I) ^ (2 * n + 1) = (((-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * 2 ^ n : ℝ) : ℂ) +
      Complex.I * (((-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * 2 ^ n : ℝ) : ℂ) := by
  have hsq : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    rw [show (1 + Complex.I) ^ 2 = 1 + 2 * Complex.I + Complex.I ^ 2 by ring, Complex.I_sq]; ring
  calc (1 + Complex.I) ^ (2 * n + 1)
    _ = (2 : ℂ) ^ n * ((1 + Complex.I) * Complex.I ^ n) := by
        rw [pow_add, pow_one, pow_mul, hsq, mul_pow]; ring
    _ = _ := by rw [one_add_I_mul_I_pow]; push_cast; ring

/-- Real part $\mathrm{Re}\bigl((1 + i)^{2n + 1}\bigr) = (-1)^{\lceil n/2 \rceil} 2^n$. -/
theorem re_one_add_I_pow_odd (n : ℕ) :
    ((1 + Complex.I) ^ (2 * n + 1)).re = (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * 2 ^ n := by
  rw [one_add_I_pow_odd, add_I_mul_ofReal_re]

/-- Imaginary part $\mathrm{Im}\bigl((1 + i)^{2n + 1}\bigr) = (-1)^{\lfloor n/2 \rfloor} 2^n$. -/
theorem im_one_add_I_pow_odd (n : ℕ) :
    ((1 + Complex.I) ^ (2 * n + 1)).im = (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * 2 ^ n := by
  rw [one_add_I_pow_odd, add_I_mul_ofReal_im]

/-! ### Introductory Catalan and Binet identities -/

/-- Central binomial coefficients in terms of Catalan numbers: $\binom{2n}{n} = (n + 1) C_n$. -/
theorem choose_two_mul_eq_succ_mul_catalan (n : ℕ) : (2 * n).choose n = (n + 1) * catalan n := by
  rw [← Nat.centralBinom_eq_two_mul_choose, succ_mul_catalan_eq_centralBinom]

/-- Two-sided Binet formula for integer-indexed Fibonacci numbers. -/
theorem coe_intFib_binet (n : ℤ) : (Int.fib n : ℝ) =
    (Real.goldenRatio ^ n - Real.goldenConj ^ n) / (Real.goldenRatio - Real.goldenConj) := by
  rw [Real.coe_intFib_eq, Real.goldenRatio_sub_goldenConj]

/-- Two-sided Binet formula for integer-indexed Lucas numbers. -/
theorem coe_intLucas_binet (n : ℤ) :
    (Int.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  have hφ2 : Real.goldenRatio ^ (2 : ℤ) = Real.goldenRatio + 1 := by
    rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, Real.goldenRatio_sq]
  have hψ2 : Real.goldenConj ^ (2 : ℤ) = Real.goldenConj + 1 := by
    have hc : Real.goldenConj = 1 - Real.goldenRatio := by
      linarith [Real.goldenRatio_add_goldenConj]
    rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, hc]
    linear_combination Real.goldenRatio_sq
  have h0 : (Int.lucas 0 : ℝ) = Real.goldenRatio ^ (0 : ℤ) + Real.goldenConj ^ (0 : ℤ) := by
    rw [Int.lucas_zero]; norm_num
  have h1 : (Int.lucas 1 : ℝ) = Real.goldenRatio ^ (1 : ℤ) + Real.goldenConj ^ (1 : ℤ) := by
    rw [Int.lucas_one, zpow_one, zpow_one, Real.goldenRatio_add_goldenConj]; norm_num
  have hstep : ∀ m : ℤ,
      (Int.lucas (m + 2) : ℝ) = (Int.lucas m : ℝ) + (Int.lucas (m + 1) : ℝ) := fun m ↦ by
    have h := congr_arg (Int.cast : ℤ → ℝ) (Int.lucas_add_two m)
    push_cast at h
    linarith
  have hzstep : ∀ m : ℤ,
      (Real.goldenRatio ^ (m + 2) + Real.goldenConj ^ (m + 2)) =
        (Real.goldenRatio ^ m + Real.goldenConj ^ m) +
          (Real.goldenRatio ^ (m + 1) + Real.goldenConj ^ (m + 1)) := fun m ↦ by
    rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero,
      zpow_add_one₀ Real.goldenRatio_ne_zero, zpow_add_one₀ Real.goldenConj_ne_zero, hφ2, hψ2]
    ring
  have hpos : ∀ k : ℕ,
      (Int.lucas (k : ℤ) : ℝ) = Real.goldenRatio ^ (k : ℤ) + Real.goldenConj ^ (k : ℤ) ∧
      (Int.lucas ((k : ℤ) + 1) : ℝ) =
        Real.goldenRatio ^ ((k : ℤ) + 1) + Real.goldenConj ^ ((k : ℤ) + 1) := by
    intro k
    induction k with
    | zero => exact ⟨h0, by simp⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [Nat.cast_succ, show ((k : ℤ) + 1 + 1) = (k : ℤ) + 2 by ring,
        hstep (k : ℤ), hzstep (k : ℤ), ih.1, ih.2]
  have hneg : ∀ k : ℕ,
      (Int.lucas (-(k : ℤ)) : ℝ) =
        Real.goldenRatio ^ (-(k : ℤ)) + Real.goldenConj ^ (-(k : ℤ)) ∧
      (Int.lucas (1 - (k : ℤ)) : ℝ) =
        Real.goldenRatio ^ (1 - (k : ℤ)) + Real.goldenConj ^ (1 - (k : ℤ)) := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using h0, by simp⟩
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · set m : ℤ := -((k + 1 : ℕ) : ℤ)
        have hm1 : m + 1 = -(k : ℤ) := by simp only [m, Nat.cast_add, Nat.cast_one]; ring
        have hm2 : m + 2 = 1 - (k : ℤ) := by simp only [m, Nat.cast_add, Nat.cast_one]; ring
        have hl := hstep m
        have hz := hzstep m
        rw [hm1, hm2, ih.1, ih.2] at hl
        rw [hm1, hm2] at hz
        linarith
      · rw [Nat.cast_succ, show 1 - ((k : ℤ) + 1) = -(k : ℤ) by ring]
        exact ih.1
  cases n with
  | ofNat k => exact (hpos k).1
  | negSucc k =>
    have h := (hneg (k + 1)).1
    push_cast at h
    rwa [Int.negSucc_eq]

/-! ### Complex inverse-sine decomposition along $(1 + i) x$ -/

private lemma sq_cpow_one_half {s : ℂ} (hs : 0 < s.re) : (s ^ 2) ^ ((1 : ℂ) / 2) = s := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  obtain ⟨harg1, harg2⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs))
  have hexp : s ^ 2 = Complex.exp (2 * Complex.log s) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, Complex.exp_log hs_ne]
  have him : (2 * Complex.log s).im = 2 * s.arg := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.log_im]; ring
  rw [Complex.cpow_def_of_ne_zero (pow_ne_zero 2 hs_ne), hexp,
    Complex.log_exp (by linarith) (by linarith),
    show 2 * Complex.log s * (1 / 2) = Complex.log s by ring, Complex.exp_log hs_ne]
private lemma arg_eq_arctan_div_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    w.arg = Real.arctan (w.im / w.re) := by
  set θ : ℝ := Real.arctan (w.im / w.re); have hcos : 0 < Real.cos θ := Real.cos_arctan_pos _
  set r : ℝ := w.re / Real.cos θ
  have hre_eq : r * Real.cos θ = w.re := div_mul_cancel₀ w.re hcos.ne'
  have him_eq : r * Real.sin θ = w.im := by
    dsimp [r, θ]; rw [div_mul_eq_mul_div, mul_comm w.re, ← div_mul_eq_mul_div,
      ← Real.tan_eq_sin_div_cos, Real.tan_arctan, div_mul_cancel₀ _ hw.ne']
  have hw_eq : w = (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.re_add_im w, ← hre_eq, ← him_eq]
    push_cast; ring
  rw [hw_eq, Complex.arg_mul_cos_add_sin_mul_I (div_pos hw hcos)
    ⟨by linarith [(Real.arctan_mem_Ioo (w.im / w.re)).1, Real.pi_pos],
      by linarith [(Real.arctan_mem_Ioo (w.im / w.re)).2, Real.pi_pos]⟩]
private lemma complexArcsin_one_add_I_mul_eq (x : ℝ) : complexArcsin ((1 + Complex.I) * x) =
      (Real.arctan (Real.sqrt 2 * x / Real.sqrt (Real.sqrt (1 + 4 * x ^ 4) + 1)) : ℂ) + Complex.I *
          (Real.artanh (Real.sqrt 2 * x / Real.sqrt (Real.sqrt (1 + 4 * x ^ 4) + 1)) : ℂ) := by
  set r : ℝ := Real.sqrt (1 + 4 * x ^ 4)
  have hr_sq : r ^ 2 = 1 + 4 * x ^ 4 := Real.sq_sqrt (by positivity)
  set u : ℝ := Real.sqrt ((r + 1) / 2); have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 = (r + 1) / 2 := Real.sq_sqrt (by positivity)
  set v : ℝ := -x ^ 2 / u
  have h2u : (2 * u ^ 2 - 1) ^ 2 = r ^ 2 := by rw [hu_sq]; ring
  have hu4 : u ^ 4 - x ^ 4 = u ^ 2 := by nlinarith [hr_sq, h2u]
  have hv_sq : u ^ 2 - v ^ 2 = 1 := by
    dsimp [v]; rw [div_pow, neg_sq]; field_simp [hu_pos.ne']; linarith [hu4]
  have huv : 2 * u * v = -2 * x ^ 2 := by dsimp [v]; field_simp [hu_pos.ne']
  have hs_sq : ((u : ℂ) + Complex.I * (v : ℂ)) ^ 2 = 1 - ((1 + Complex.I) * (x : ℂ)) ^ 2 := by
    calc ((u : ℂ) + Complex.I * (v : ℂ)) ^ 2 = 1 - (2 * Complex.I) * (x : ℂ) ^ 2 := by
          rw [sq_add_I_mul, hv_sq, huv]; push_cast; ring
      _ = 1 - (1 + 2 * Complex.I + Complex.I ^ 2) * (x : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = 1 - ((1 + Complex.I) * (x : ℂ)) ^ 2 := by ring
  have hcpow : (1 - ((1 + Complex.I) * (x : ℂ)) ^ 2) ^ ((1 : ℂ) / 2) =
      (u : ℂ) + Complex.I * (v : ℂ) := by rw [← hs_sq]; exact sq_cpow_one_half (by simp [hu_pos])
  set t : ℝ := x / u
  have ht_eq : t = Real.sqrt 2 * x / Real.sqrt (r + 1) := by
    dsimp [t, u]; rw [Real.sqrt_div (by positivity : 0 ≤ r + 1) 2, div_div_eq_mul_div, mul_comm]
  have hut4 : u ^ 2 * (1 - t ^ 4) = 1 := by dsimp [t]; field_simp [hu_pos.ne']; nlinarith [hu4]
  have ht_lt : |t| < 1 := by
    by_contra hge; push Not at hge
    have ht4 : 1 ≤ t ^ 4 := by
      simpa [Even.pow_abs (by decide : Even 4)] using one_le_pow₀ hge (n := 4)
    nlinarith [sq_pos_of_pos hu_pos, hut4]
  obtain ⟨ht1, ht2⟩ := abs_lt.mp ht_lt
  set w : ℂ := Complex.I * ((1 + Complex.I) * (x : ℂ)) + ((u : ℂ) + Complex.I * (v : ℂ))
  have hw_eq : w = ((u * (1 - t) : ℝ) : ℂ) + Complex.I * ((u * (1 - t) * t : ℝ) : ℂ) := by
    have hx_ut : x = u * t := by dsimp [t]; exact (mul_div_cancel₀ x hu_pos.ne').symm
    have hv_ut : v = -(u * t ^ 2) := by dsimp [v, t]; field_simp [hu_pos.ne']
    calc w = (Complex.I + Complex.I ^ 2) * (x : ℂ) + ((u : ℂ) + Complex.I * (v : ℂ)) := by
          dsimp [w]; ring
      _ = _ := by rw [Complex.I_sq, hx_ut, hv_ut]; push_cast; ring
  have hw_re : w.re = u * (1 - t) := by rw [hw_eq, add_I_mul_ofReal_re]
  have hw_im : w.im = u * (1 - t) * t := by rw [hw_eq, add_I_mul_ofReal_im]
  have hw_re_pos : 0 < u * (1 - t) := mul_pos hu_pos (by linarith)
  have hnorm : ‖w‖ = Real.sqrt ((1 - t) / (1 + t)) := by
    rw [← Real.sqrt_sq (norm_nonneg w), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw_re,
      hw_im, show (u * (1 - t)) * (u * (1 - t)) + (u * (1 - t) * t) * (u * (1 - t) * t) =
        (1 - t) / (1 + t) by rw [eq_div_iff (by linarith)]; linear_combination (1 - t) * hut4]
  have harg : w.arg = Real.arctan t := by
    rw [arg_eq_arctan_div_of_re_pos (hw_re ▸ hw_re_pos), hw_im, hw_re,
      mul_div_cancel_left₀ t hw_re_pos.ne']
  have hlog_im : -Real.log ‖w‖ = Real.artanh t := by
    rw [hnorm, Real.log_sqrt (div_pos (by linarith) (by linarith)).le,
      Real.artanh_eq_half_log ⟨ht1.le, ht2.le⟩,
      show (1 - t) / (1 + t) = ((1 + t) / (1 - t))⁻¹ by rw [inv_div], Real.log_inv]; ring
  rw [complexArcsin_def, hcpow]; change -Complex.I * Complex.log w = _
  rw [Complex.log, harg, ← ht_eq, ← hlog_im,
    show -Complex.I * ((Real.log ‖w‖ : ℂ) + (Real.arctan t : ℂ) * Complex.I) =
      -(Complex.I ^ 2) * (Real.arctan t : ℂ) + Complex.I * (-(Real.log ‖w‖ : ℂ)) by ring,
    Complex.I_sq]; push_cast; ring

/-- Real part of $\arcsin\bigl((1 + i) x\bigr)$ for $x \in \mathbb{R}$. -/
theorem re_complexArcsin_one_add_I_mul (x : ℝ) : (complexArcsin ((1 + Complex.I) * x)).re =
      Real.arctan (Real.sqrt 2 * x / Real.sqrt (Real.sqrt (1 + 4 * x ^ 4) + 1)) := by
  rw [complexArcsin_one_add_I_mul_eq, add_I_mul_ofReal_re]

/-- Imaginary part of $\arcsin\bigl((1 + i) x\bigr)$ for $x \in \mathbb{R}$. -/
theorem im_complexArcsin_one_add_I_mul (x : ℝ) : (complexArcsin ((1 + Complex.I) * x)).im =
      Real.artanh (Real.sqrt 2 * x / Real.sqrt (Real.sqrt (1 + 4 * x ^ 4) + 1)) := by
  rw [complexArcsin_one_add_I_mul_eq, add_I_mul_ofReal_im]

/-! ### Derivatives of $\arctan$ and $\mathrm{artanh}$ radical compositions -/

private lemma sq_lt_sqrt_one_add_pow_four (x : ℝ) : x ^ 2 < Real.sqrt (1 + x ^ 4) := by
  rw [Real.lt_sqrt (sq_nonneg x)]; linarith
private lemma div_sqrt_one_add_sqrt_mem_Ioo (x : ℝ) :
    x / Real.sqrt (1 + Real.sqrt (1 + x ^ 4)) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hR : x ^ 2 < Real.sqrt (1 + x ^ 4) := sq_lt_sqrt_one_add_pow_four x
  have hS_pos : 0 < Real.sqrt (1 + Real.sqrt (1 + x ^ 4)) := Real.sqrt_pos.mpr (by positivity)
  rw [Set.mem_Ioo, ← abs_lt, abs_div, abs_of_pos hS_pos, div_lt_one hS_pos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
private lemma hasDerivAt_sqrt_one_add_pow_four (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ 4)) (2 * x ^ 3 / Real.sqrt (1 + x ^ 4)) x := by
  refine (((hasDerivAt_pow 4 x).const_add 1).sqrt (by positivity)).congr_deriv ?_
  have hR_ne : Real.sqrt (1 + x ^ 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hR_ne]; ring
private lemma hasDerivAt_div_sqrt_one_add_sqrt (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y / Real.sqrt (1 + Real.sqrt (1 + y ^ 4)))
      (1 / (Real.sqrt (1 + x ^ 4) * Real.sqrt (1 + Real.sqrt (1 + x ^ 4)))) x := by
  have hR_pos : 0 < Real.sqrt (1 + x ^ 4) := Real.sqrt_pos.mpr (by positivity)
  have hS_pos : 0 < Real.sqrt (1 + Real.sqrt (1 + x ^ 4)) := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : Real.sqrt (1 + x ^ 4) ^ 2 = 1 + x ^ 4 := Real.sq_sqrt (by positivity)
  have hS_sq : Real.sqrt (1 + Real.sqrt (1 + x ^ 4)) ^ 2 = 1 + Real.sqrt (1 + x ^ 4) :=
    Real.sq_sqrt (by positivity)
  have hd_S : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + Real.sqrt (1 + y ^ 4)))
      (x ^ 3 / (Real.sqrt (1 + x ^ 4) * Real.sqrt (1 + Real.sqrt (1 + x ^ 4)))) x :=
    (((hasDerivAt_sqrt_one_add_pow_four x).const_add 1).sqrt (by positivity)).congr_deriv
      (by field_simp [hR_pos.ne', hS_pos.ne'])
  refine ((hasDerivAt_id x).div hd_S hS_pos.ne').congr_deriv ?_
  dsimp only [id]
  have hnum : Real.sqrt (1 + Real.sqrt (1 + x ^ 4)) -
      x * (x ^ 3 / (Real.sqrt (1 + x ^ 4) * Real.sqrt (1 + Real.sqrt (1 + x ^ 4)))) =
      Real.sqrt (1 + Real.sqrt (1 + x ^ 4)) / Real.sqrt (1 + x ^ 4) := by
    field_simp [hR_pos.ne', hS_pos.ne']; nlinarith [hR_sq, hS_sq]
  rw [one_mul, hnum]; field_simp [hR_pos.ne', hS_pos.ne']
private lemma first_deriv_radical_simpl {s : ℝ} (hs : s ^ 2 = 1) (x : ℝ)
    (hden : 0 < 1 + Real.sqrt (1 + x ^ 4) + s * x ^ 2) :
    (1 + s * (x / Real.sqrt (1 + Real.sqrt (1 + x ^ 4))) ^ 2)⁻¹ *
        (1 / (Real.sqrt (1 + x ^ 4) * Real.sqrt (1 + Real.sqrt (1 + x ^ 4)))) =
      Real.sqrt ((Real.sqrt (1 + x ^ 4) - s * x ^ 2) / (2 * (1 + x ^ 4))) := by
  set R : ℝ := Real.sqrt (1 + x ^ 4); set S : ℝ := Real.sqrt (1 + R)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = 1 + x ^ 4 := Real.sq_sqrt (by positivity)
  have hS_sq : S ^ 2 = 1 + R := Real.sq_sqrt (by positivity)
  have hlhs : (1 + s * (x / S) ^ 2)⁻¹ * (1 / (R * S)) = S / (R * (1 + R + s * x ^ 2)) := by
    rw [show 1 + s * (x / S) ^ 2 = (1 + R + s * x ^ 2) / S ^ 2 by
      rw [div_pow, hS_sq]; field_simp [hS_pos.ne']]
    field_simp [hR_pos.ne', hS_pos.ne', hden.ne']
  rw [hlhs, ← Real.sqrt_sq (div_pos hS_pos (mul_pos hR_pos hden)).le]; congr 1
  rw [div_pow, mul_pow, hS_sq, hR_sq, div_eq_div_iff (by positivity) (by positivity)]
  have hpoly : (1 + R + s * x ^ 2) ^ 2 * (R - s * x ^ 2) = 2 * (1 + R) := by
    rcases sq_eq_one_iff.mp hs with rfl | rfl
    · linear_combination (R + x ^ 2 + 2) * hR_sq
    · linear_combination (R - x ^ 2 + 2) * hR_sq
  linear_combination -(1 + x ^ 4) * hpoly

/-- First derivative of $x \mapsto \arctan\bigl(x / \sqrt{1 + \sqrt{1 + x^4}}\bigr)$. -/
theorem hasDerivAt_arctan_div_sqrt (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.arctan (y / Real.sqrt (1 + Real.sqrt (1 + y ^ 4))))
      (Real.sqrt ((Real.sqrt (1 + x ^ 4) - x ^ 2) / (2 * (1 + x ^ 4)))) x :=
  ((Real.hasDerivAt_arctan _).comp x (hasDerivAt_div_sqrt_one_add_sqrt x)).congr_deriv <| by
    simpa [one_div] using first_deriv_radical_simpl (s := 1) (by norm_num) x (by positivity)

/-- `deriv` form of `hasDerivAt_arctan_div_sqrt`. -/
theorem deriv_arctan_div_sqrt (x : ℝ) :
    deriv (fun y : ℝ ↦ Real.arctan (y / Real.sqrt (1 + Real.sqrt (1 + y ^ 4)))) x =
      Real.sqrt ((Real.sqrt (1 + x ^ 4) - x ^ 2) / (2 * (1 + x ^ 4))) :=
  (hasDerivAt_arctan_div_sqrt x).deriv

/-- First derivative of $x \mapsto \mathrm{artanh}\bigl(x / \sqrt{1 + \sqrt{1 + x^4}}\bigr)$. -/
theorem hasDerivAt_artanh_div_sqrt (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.artanh (y / Real.sqrt (1 + Real.sqrt (1 + y ^ 4))))
      (Real.sqrt ((Real.sqrt (1 + x ^ 4) + x ^ 2) / (2 * (1 + x ^ 4)))) x :=
  ((hasDerivAt_div_sqrt_one_add_sqrt x).artanh (div_sqrt_one_add_sqrt_mem_Ioo x)).congr_deriv <| by
    simpa [sub_eq_add_neg] using first_deriv_radical_simpl (s := -1) (by norm_num) x
      (by linarith [sq_lt_sqrt_one_add_pow_four x])

/-- `deriv` form of `hasDerivAt_artanh_div_sqrt`. -/
theorem deriv_artanh_div_sqrt (x : ℝ) :
    deriv (fun y : ℝ ↦ Real.artanh (y / Real.sqrt (1 + Real.sqrt (1 + y ^ 4)))) x =
      Real.sqrt ((Real.sqrt (1 + x ^ 4) + x ^ 2) / (2 * (1 + x ^ 4))) :=
  (hasDerivAt_artanh_div_sqrt x).deriv
private lemma hasDerivAt_sqrt_signed_radical {s : ℝ} (hs : s ^ 2 = 1) (x : ℝ)
    (hpos : 0 < Real.sqrt (1 + x ^ 4) + s * x ^ 2) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt ((Real.sqrt (1 + y ^ 4) + s * y ^ 2) / (2 * (1 + y ^ 4))))
      (s * x * (Real.sqrt (1 + x ^ 4) - 2 * s * x ^ 2) *
        Real.sqrt ((Real.sqrt (1 + x ^ 4) + s * x ^ 2) / (2 * (1 + x ^ 4) ^ 3))) x := by
  have h1x4_pos : (0 : ℝ) < 1 + x ^ 4 := by positivity
  have hR_pos : 0 < Real.sqrt (1 + x ^ 4) := Real.sqrt_pos.mpr h1x4_pos
  have hR_sq : Real.sqrt (1 + x ^ 4) ^ 2 = 1 + x ^ 4 := Real.sq_sqrt h1x4_pos.le
  have hd_num : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ 4) + s * y ^ 2)
      (2 * s * x * (Real.sqrt (1 + x ^ 4) + s * x ^ 2) / Real.sqrt (1 + x ^ 4)) x := by
    refine ((hasDerivAt_sqrt_one_add_pow_four x).add
      ((hasDerivAt_pow 2 x).const_mul s)).congr_deriv ?_
    change 2 * x ^ 3 / Real.sqrt (1 + x ^ 4) + s * (2 * x ^ (2 - 1)) = _
    rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> (field_simp [hR_pos.ne']; ring)
  have hd_den : HasDerivAt (fun y : ℝ ↦ 2 * (1 + y ^ 4)) (8 * x ^ 3) x := by
    simpa [mul_assoc] using (((hasDerivAt_pow 4 x).const_add 1).const_mul 2).congr_deriv (by ring)
  have hd_quot : HasDerivAt (fun y : ℝ ↦ (Real.sqrt (1 + y ^ 4) + s * y ^ 2) / (2 * (1 + y ^ 4)))
      (s * x * (Real.sqrt (1 + x ^ 4) - 2 * s * x ^ 2) *
        (Real.sqrt (1 + x ^ 4) + s * x ^ 2) / (1 + x ^ 4) ^ 2) x := by
    refine (hd_num.div hd_den (by positivity)).congr_deriv ?_
    generalize Real.sqrt (1 + x ^ 4) = R at hR_pos hR_sq ⊢; rw [← hR_sq]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> (field_simp [hR_pos.ne']; ring)
  set Q : ℝ := (Real.sqrt (1 + x ^ 4) + s * x ^ 2) / (2 * (1 + x ^ 4))
  have hQ_pos : 0 < Q := div_pos hpos (by positivity)
  refine (hd_quot.sqrt hQ_pos.ne').congr_deriv ?_
  change (s * x * (Real.sqrt (1 + x ^ 4) - 2 * s * x ^ 2) *
      (Real.sqrt (1 + x ^ 4) + s * x ^ 2) / (1 + x ^ 4) ^ 2) / (2 * Real.sqrt Q) = _
  have hsqrt_rel : Real.sqrt ((Real.sqrt (1 + x ^ 4) + s * x ^ 2) / (2 * (1 + x ^ 4) ^ 3)) =
      Real.sqrt Q / (1 + x ^ 4) := by
    rw [show (Real.sqrt (1 + x ^ 4) + s * x ^ 2) / (2 * (1 + x ^ 4) ^ 3) = Q / (1 + x ^ 4) ^ 2 by
      dsimp [Q]; field_simp [h1x4_pos.ne'], Real.sqrt_div hQ_pos.le, Real.sqrt_sq h1x4_pos.le]
  have hRx_eq : Real.sqrt (1 + x ^ 4) + s * x ^ 2 = 2 * (1 + x ^ 4) * Real.sqrt Q ^ 2 := by
    rw [Real.sq_sqrt hQ_pos.le]; dsimp [Q]; field_simp [h1x4_pos.ne']
  have hsqQ_ne : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ_pos).ne'
  rw [hsqrt_rel, hRx_eq]; field_simp [h1x4_pos.ne', hsqQ_ne]

/-- Derivative of $x \mapsto \sqrt{(\sqrt{1 + x^4} - x^2) / (2 (1 + x^4))}$. -/
theorem hasDerivAt_deriv_arctan_div_sqrt (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt ((Real.sqrt (1 + y ^ 4) - y ^ 2) / (2 * (1 + y ^ 4))))
      (-x * (Real.sqrt (1 + x ^ 4) + 2 * x ^ 2) *
        Real.sqrt ((Real.sqrt (1 + x ^ 4) - x ^ 2) / (2 * (1 + x ^ 4) ^ 3))) x := by
  simpa [sub_eq_add_neg] using hasDerivAt_sqrt_signed_radical (s := -1) (by norm_num) x
    (by linarith [sq_lt_sqrt_one_add_pow_four x])

/-- Second derivative of $x \mapsto \arctan\bigl(x / \sqrt{1 + \sqrt{1 + x^4}}\bigr)$. -/
theorem deriv_sq_arctan_div_sqrt (x : ℝ) :
    deriv^[2] (fun y : ℝ ↦ Real.arctan (y / Real.sqrt (1 + Real.sqrt (1 + y ^ 4)))) x =
      -x * (Real.sqrt (1 + x ^ 4) + 2 * x ^ 2) *
        Real.sqrt ((Real.sqrt (1 + x ^ 4) - x ^ 2) / (2 * (1 + x ^ 4) ^ 3)) := by
  change deriv (deriv (fun y : ℝ ↦ Real.arctan (y / Real.sqrt (1 + Real.sqrt (1 + y ^ 4))))) x = _
  rw [funext deriv_arctan_div_sqrt]; exact (hasDerivAt_deriv_arctan_div_sqrt x).deriv

/-- Derivative of $x \mapsto \sqrt{(\sqrt{1 + x^4} + x^2) / (2 (1 + x^4))}$. -/
theorem hasDerivAt_deriv_artanh_div_sqrt (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt ((Real.sqrt (1 + y ^ 4) + y ^ 2) / (2 * (1 + y ^ 4))))
      (x * (Real.sqrt (1 + x ^ 4) - 2 * x ^ 2) *
        Real.sqrt ((Real.sqrt (1 + x ^ 4) + x ^ 2) / (2 * (1 + x ^ 4) ^ 3))) x := by
  simpa using hasDerivAt_sqrt_signed_radical (s := 1) (by norm_num) x (by positivity)

/-- Second derivative of $x \mapsto \mathrm{artanh}\bigl(x / \sqrt{1 + \sqrt{1 + x^4}}\bigr)$. -/
theorem deriv_sq_artanh_div_sqrt (x : ℝ) :
    deriv^[2] (fun y : ℝ ↦ Real.artanh (y / Real.sqrt (1 + Real.sqrt (1 + y ^ 4)))) x =
      x * (Real.sqrt (1 + x ^ 4) - 2 * x ^ 2) *
        Real.sqrt ((Real.sqrt (1 + x ^ 4) + x ^ 2) / (2 * (1 + x ^ 4) ^ 3)) := by
  change deriv (deriv (fun y : ℝ ↦ Real.artanh (y / Real.sqrt (1 + Real.sqrt (1 + y ^ 4))))) x = _
  rw [funext deriv_artanh_div_sqrt]; exact (hasDerivAt_deriv_artanh_div_sqrt x).deriv
private lemma mul_sqrt_signed_radical {d : ℝ} (hd : 0 < d) (x : ℝ) :
    Real.sqrt ((Real.sqrt (1 + x ^ 4) - x ^ 2) / d) *
      Real.sqrt ((Real.sqrt (1 + x ^ 4) + x ^ 2) / d) = 1 / d := by
  have hRx : 0 ≤ Real.sqrt (1 + x ^ 4) - x ^ 2 := (sub_pos.mpr (sq_lt_sqrt_one_add_pow_four x)).le
  rw [← Real.sqrt_mul (div_nonneg hRx hd.le), div_mul_div_comm,
    show (Real.sqrt (1 + x ^ 4) - x ^ 2) * (Real.sqrt (1 + x ^ 4) + x ^ 2) = 1 by
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + x ^ 4)],
    ← sq, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hd.le]

/-- Product of the first derivatives of the $\arctan$ and $\mathrm{artanh}$ radical compositions. -/
theorem mul_deriv_arctan_artanh_div_sqrt (x : ℝ) :
    deriv (fun y : ℝ ↦ Real.arctan (y / Real.sqrt (1 + Real.sqrt (1 + y ^ 4)))) x *
      deriv (fun y : ℝ ↦ Real.artanh (y / Real.sqrt (1 + Real.sqrt (1 + y ^ 4)))) x =
      1 / (2 * (1 + x ^ 4)) := by
  rw [deriv_arctan_div_sqrt, deriv_artanh_div_sqrt]; exact mul_sqrt_signed_radical (by positivity) x

/-- Product of the second derivatives of the $\arctan$ and $\mathrm{artanh}$ compositions. -/
theorem mul_deriv_sq_arctan_artanh_div_sqrt (x : ℝ) :
    deriv^[2] (fun y : ℝ ↦ Real.arctan (y / Real.sqrt (1 + Real.sqrt (1 + y ^ 4)))) x *
      deriv^[2] (fun y : ℝ ↦ Real.artanh (y / Real.sqrt (1 + Real.sqrt (1 + y ^ 4)))) x =
      x ^ 2 * (3 * x ^ 4 - 1) / (2 * (1 + x ^ 4) ^ 3) := by
  rw [deriv_sq_arctan_div_sqrt, deriv_sq_artanh_div_sqrt]
  calc (-x * (Real.sqrt (1 + x ^ 4) + 2 * x ^ 2) *
          Real.sqrt ((Real.sqrt (1 + x ^ 4) - x ^ 2) / (2 * (1 + x ^ 4) ^ 3))) *
        (x * (Real.sqrt (1 + x ^ 4) - 2 * x ^ 2) *
          Real.sqrt ((Real.sqrt (1 + x ^ 4) + x ^ 2) / (2 * (1 + x ^ 4) ^ 3)))
    _ = -x ^ 2 * (Real.sqrt (1 + x ^ 4) ^ 2 - 4 * x ^ 4) *
          (Real.sqrt ((Real.sqrt (1 + x ^ 4) - x ^ 2) / (2 * (1 + x ^ 4) ^ 3)) *
            Real.sqrt ((Real.sqrt (1 + x ^ 4) + x ^ 2) / (2 * (1 + x ^ 4) ^ 3))) := by ring
    _ = x ^ 2 * (3 * x ^ 4 - 1) / (2 * (1 + x ^ 4) ^ 3) := by
        rw [mul_sqrt_signed_radical (by positivity) x, Real.sq_sqrt (by positivity)]; ring

/-! ### Maclaurin expansion of $\arcsin$ -/

private lemma centralBinomHalf_eq_choose_div (n : ℕ) :
    Real.centralBinomHalf n = ((2 * n).choose n : ℝ) / 2 ^ (2 * n) := by
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, pow_mul]; norm_num
private lemma summable_centralBinomHalf_div_odd :
    Summable (fun n : ℕ ↦ Real.centralBinomHalf n / (2 * (n : ℝ) + 1)) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le
    (fun m ↦ div_nonneg (Real.centralBinomHalf_pos (m + 1)).le (by positivity)) (fun m ↦ ?_)
    ((summable_nat_add_iff 1).mpr Real.summable_abs_ringChoose_one_half)
  rw [Real.abs_ringChoose_one_half_succ, Real.centralBinomHalf_sub_succ]
  exact div_le_div₀ (Real.centralBinomHalf_pos m).le
    (Real.strictAnti_centralBinomHalf.antitone (Nat.le_succ m)) (by positivity)
    (by push_cast; linarith)
private lemma continuousAt_complexArcsin_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ContinuousAt complexArcsin z := by
  have hw_re : 0 ≤ (1 - z ^ 2).re := by
    have h1 : (z ^ 2).re ≤ ‖z ^ 2‖ := Complex.re_le_norm (z ^ 2)
    have h2 : ‖z ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hc_sqrt : ContinuousAt (fun u : ℂ ↦ (1 - u ^ 2) ^ ((1 : ℂ) / 2)) z :=
    ContinuousAt.comp (g := fun w : ℂ ↦ w ^ ((1 : ℂ) / 2))
      (Complex.continuousAt_cpow_const_of_re_pos (Or.inl hw_re) (by norm_num))
      (continuousAt_const.sub (continuousAt_id.pow 2))
  exact continuousAt_const.mul <| ContinuousAt.comp (g := Complex.log)
    (continuousAt_clog (complexArcsin_arg_mem_slitPlane z))
    ((continuousAt_const.mul continuousAt_id).add hc_sqrt)
private lemma hasDerivAt_complexArcsin {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt complexArcsin (1 / (1 - z ^ 2) ^ ((1 : ℂ) / 2)) z := by
  have hz2 : ‖-z ^ 2‖ < 1 := by rw [norm_neg, norm_pow]; nlinarith [norm_nonneg z]
  have hslit : 1 - z ^ 2 ∈ Complex.slitPlane := by
    simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hz2
  set s : ℂ := (1 - z ^ 2) ^ ((1 : ℂ) / 2)
  have hs_ne : s ≠ 0 := fun h ↦ Complex.slitPlane_ne_zero hslit
    (by dsimp only [s] at h; rw [← cpow_one_half_sq (1 - z ^ 2), h, zero_pow two_ne_zero])
  have hd_sub : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z := by
    simpa [neg_mul] using (hasDerivAt_pow 2 z).const_sub (1 : ℂ)
  have hd_s : HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2) ^ ((1 : ℂ) / 2)) (-z / s) z := by
    refine (hd_sub.cpow_const hslit).congr_deriv ?_
    rw [show (1 : ℂ) / 2 - 1 = -((1 : ℂ) / 2) by ring, Complex.cpow_neg]
    dsimp only [s]; field_simp [hs_ne]
  set u : ℂ := Complex.I * z + s
  have hd_u : HasDerivAt (fun w : ℂ ↦ Complex.I * w + (1 - w ^ 2) ^ ((1 : ℂ) / 2))
      (Complex.I * u / s) z := by
    refine (((hasDerivAt_id z).const_mul Complex.I).add hd_s).congr_deriv ?_
    dsimp [u]; field_simp [hs_ne]
    calc Complex.I * s + -z = Complex.I * s + Complex.I ^ 2 * z := by rw [Complex.I_sq]; ring
      _ = Complex.I * (Complex.I * z + s) := by ring
  refine (((Complex.hasDerivAt_log (complexArcsin_arg_mem_slitPlane z)).comp z hd_u).const_mul
    (-Complex.I)).congr_deriv ?_
  have hu_ne : u ≠ 0 := complexArcsin_arg_ne_zero z
  dsimp only [u, s] at hu_ne hs_ne ⊢; field_simp [hs_ne, hu_ne]; rw [Complex.I_sq]; ring
private lemma ofScalars_apply (c : ℕ → ℂ) (n : ℕ) (w : ℂ) :
    (FormalMultilinearSeries.ofScalars ℂ c n) (fun _ ↦ w) = c n * w ^ n := by
  simp [FormalMultilinearSeries.ofScalars]
private lemma hasSum_inv_sqrt_one_sub_cpow {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (Real.centralBinomHalf n : ℂ) * w ^ n) (1 / (1 - w) ^ ((1 : ℂ) / 2)) := by
  have hw_ball : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hw
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero ((1 : ℂ) / 2)).hasSum hw_ball
  rw [zero_add] at h; refine h.congr_fun fun n ↦ ?_
  rw [ofScalars_apply, Real.centralBinomHalf_eq_choose_sub_one_half, Complex.ofReal_choose]
  congr 2; push_cast; ring
private lemma norm_arcsin_term_le {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖((Real.centralBinomHalf n / (2 * (n : ℝ) + 1) : ℝ) : ℂ) * z ^ (2 * n + 1)‖ ≤
      Real.centralBinomHalf n / (2 * (n : ℝ) + 1) := by
  have ha_nn : 0 ≤ Real.centralBinomHalf n / (2 * (n : ℝ) + 1) :=
    div_nonneg (Real.centralBinomHalf_pos n).le (by positivity)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_nn, norm_pow]
  exact mul_le_of_le_one_right ha_nn (pow_le_one₀ (norm_nonneg z) hz)
private lemma hasSum_complexArcsin_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((Real.centralBinomHalf n / (2 * (n : ℝ) + 1) : ℝ) : ℂ) * z ^ (2 * n + 1))
      (complexArcsin z) := by
  set a : ℕ → ℝ := fun n ↦ Real.centralBinomHalf n / (2 * (n : ℝ) + 1)
  set r : ℝ := (1 + ‖z‖) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hz_ball : z ∈ Metric.ball (0 : ℂ) r := by simp [r]; linarith
  have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr_pos
  have hu_sum : Summable (fun n : ℕ ↦ (r ^ 2) ^ n) :=
    summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)
  have hderiv_S : ∀ w ∈ Metric.ball (0 : ℂ) r,
      HasDerivAt (fun u : ℂ ↦ ∑' n : ℕ, ((a n : ℝ) : ℂ) * u ^ (2 * n + 1))
        (1 / (1 - w ^ 2) ^ ((1 : ℂ) / 2)) w := fun w hw ↦ by
    have hw_lt : ‖w‖ < r := by simpa using hw
    have hw2_lt : ‖w ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg w]
    have hd_term : ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : ℂ) r,
        HasDerivAt (fun u : ℂ ↦ ((a n : ℝ) : ℂ) * u ^ (2 * n + 1))
          ((Real.centralBinomHalf n : ℂ) * y ^ (2 * n)) y := fun n y _ ↦ by
      refine ((hasDerivAt_pow (2 * n + 1) y).const_mul ((a n : ℝ) : ℂ)).congr_deriv ?_
      dsimp [a]
      have hne : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (2 * (n : ℝ) + 1) ≠ 0)
      push_cast; field_simp [hne]
    have hbound : ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : ℂ) r,
        ‖(Real.centralBinomHalf n : ℂ) * y ^ (2 * n)‖ ≤ (r ^ 2) ^ n := fun n y hy ↦ by
      have hy_le : ‖y‖ ≤ r := (by simpa using hy : ‖y‖ < r).le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.centralBinomHalf_pos n).le,
        norm_pow, pow_mul]
      calc Real.centralBinomHalf n * (‖y‖ ^ 2) ^ n
        _ ≤ 1 * (r ^ 2) ^ n := by gcongr; exact Real.centralBinomHalf_le_one n
        _ = (r ^ 2) ^ n := one_mul _
    have hg0 : Summable (fun n : ℕ ↦ ((a n : ℝ) : ℂ) * (0 : ℂ) ^ (2 * n + 1)) := by
      simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]; exact summable_zero
    have hd := hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
      (convex_ball (0 : ℂ) r).isPreconnected hd_term hbound h0_ball hg0 hw
    rwa [show (∑' n : ℕ, (Real.centralBinomHalf n : ℂ) * w ^ (2 * n)) =
        1 / (1 - w ^ 2) ^ ((1 : ℂ) / 2) by
      simpa [pow_mul] using (hasSum_inv_sqrt_one_sub_cpow hw2_lt).tsum_eq] at hd
  have hderiv_A : ∀ w ∈ Metric.ball (0 : ℂ) r,
      HasDerivAt complexArcsin (1 / (1 - w ^ 2) ^ ((1 : ℂ) / 2)) w := fun w hw ↦
    hasDerivAt_complexArcsin ((by simpa using hw : ‖w‖ < r).trans hr_lt)
  have heq : Set.EqOn (fun u : ℂ ↦ ∑' n : ℕ, ((a n : ℝ) : ℂ) * u ^ (2 * n + 1))
      complexArcsin (Metric.ball (0 : ℂ) r) :=
    Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) r).isPreconnected
      (fun w hw ↦ (hderiv_S w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hderiv_A w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ by rw [(hderiv_S w hw).deriv, (hderiv_A w hw).deriv]) h0_ball
      (by simp [zero_pow (Nat.succ_ne_zero _)])
  rw [← heq hz_ball]
  exact (Summable.of_norm_bounded summable_centralBinomHalf_div_odd
    (norm_arcsin_term_le hz.le)).hasSum
private lemma hasSum_complexArcsin {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ ((Real.centralBinomHalf n / (2 * (n : ℝ) + 1) : ℝ) : ℂ) * z ^ (2 * n + 1))
      (complexArcsin z) := by
  rcases hz.lt_or_eq with hz_lt | hz_eq
  · exact hasSum_complexArcsin_of_norm_lt_one hz_lt
  · set a : ℕ → ℝ := fun n ↦ Real.centralBinomHalf n / (2 * (n : ℝ) + 1)
    have hcont_S : ContinuousOn (fun w : ℂ ↦ ∑' n : ℕ, ((a n : ℝ) : ℂ) * w ^ (2 * n + 1))
        (Metric.closedBall (0 : ℂ) 1) :=
      continuousOn_tsum (fun n ↦ Continuous.continuousOn (by fun_prop))
        summable_centralBinomHalf_div_odd fun n w hw ↦
          norm_arcsin_term_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hw) n
    have hc_mul : Continuous (fun r : ℝ ↦ (r : ℂ) * z) := by fun_prop
    have hpath : Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (𝓝[<] (1 : ℝ))
        (𝓝[Metric.closedBall (0 : ℂ) 1] z) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (hc_mul.tendsto 1).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
            rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr.1.le, hz_eq, mul_one]; exact hr.2.le)
    have hlim1 := (hcont_S.continuousWithinAt (by simp [hz_eq])).tendsto.comp hpath
    have hlim2 := (continuousAt_complexArcsin_of_norm_le_one hz).tendsto.comp
      (by simpa using (hc_mul.tendsto 1).mono_left nhdsWithin_le_nhds :
        Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (𝓝[<] 1) (𝓝 z))
    have heq_ev : (fun r : ℝ ↦ ∑' n : ℕ, ((a n : ℝ) : ℂ) * ((r : ℂ) * z) ^ (2 * n + 1))
        =ᶠ[𝓝[<] 1] fun r : ℝ ↦ complexArcsin ((r : ℂ) * z) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact (hasSum_complexArcsin_of_norm_lt_one (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hz_eq, mul_one]
        exact hr.2)).tsum_eq
    rw [← tendsto_nhds_unique (hlim1.congr' heq_ev) hlim2]
    exact (Summable.of_norm_bounded summable_centralBinomHalf_div_odd
      (norm_arcsin_term_le hz)).hasSum

/-- Maclaurin expansion of `Real.arcsin` on $[-1, 1]$ in `HasSum` form. -/
theorem hasSum_arcsin {x : ℝ} (hx : |x| ≤ 1) : HasSum
      (fun n : ℕ ↦ ((2 * n).choose n : ℝ) / (2 ^ (2 * n) * (2 * (n : ℝ) + 1)) * x ^ (2 * n + 1))
      (Real.arcsin x) := by
  have hc := Complex.hasSum_re (hasSum_complexArcsin (show ‖(x : ℂ)‖ ≤ 1 by
    simpa [Real.norm_eq_abs] using hx))
  rw [complexArcsin_ofReal hx, Complex.ofReal_re] at hc
  exact hc.congr_fun fun n ↦ by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
      centralBinomHalf_eq_choose_div, div_div]

/-- Maclaurin expansion of `Real.arcsin` on $[-1, 1]$ in `tsum` form. -/
theorem tsum_arcsin {x : ℝ} (hx : |x| ≤ 1) :
    (∑' n : ℕ, ((2 * n).choose n : ℝ) / (2 ^ (2 * n) * (2 * (n : ℝ) + 1)) * x ^ (2 * n + 1)) =
      Real.arcsin x := (hasSum_arcsin hx).tsum_eq

/-! ### Main central-binomial series with ceiling and floor sign patterns -/

private lemma hasSum_complex_centralBinom_div_odd {x : ℝ} (hx : |x| ≤ 1) : HasSum (fun n : ℕ ↦
        (((-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
            ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * x ^ (2 * n + 1) : ℝ) : ℂ) +
          Complex.I * (((-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
            ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * x ^ (2 * n + 1) : ℝ) : ℂ))
      (((Real.sqrt 2 * Real.arctan (x / Real.sqrt (1 + Real.sqrt (1 + x ^ 4))) : ℝ) : ℂ) +
        Complex.I * ((Real.sqrt 2 *
          Real.artanh (x / Real.sqrt (1 + Real.sqrt (1 + x ^ 4))) : ℝ) : ℂ)) := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hnorm_1I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  set z : ℂ := (1 + Complex.I) * ((x / Real.sqrt 2 : ℝ) : ℂ)
  have hz : ‖z‖ ≤ 1 := by
    dsimp [z]; rw [norm_mul, hnorm_1I, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hsq2_pos, mul_div_cancel₀ _ hsq2_pos.ne']; exact hx
  have hser := (hasSum_complexArcsin hz).mul_left (Real.sqrt 2 : ℂ)
  have hrhs : (Real.sqrt 2 : ℂ) * complexArcsin z =
      ((Real.sqrt 2 * Real.arctan (x / Real.sqrt (1 + Real.sqrt (1 + x ^ 4))) : ℝ) : ℂ) +
        Complex.I * ((Real.sqrt 2 *
          Real.artanh (x / Real.sqrt (1 + Real.sqrt (1 + x ^ 4))) : ℝ) : ℂ) := by
    have h4 : 4 * (x / Real.sqrt 2) ^ 4 = x ^ 4 := by
      rw [div_pow, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hsq2_sq]; ring
    dsimp [z]; rw [complexArcsin_one_add_I_mul_eq (x / Real.sqrt 2), mul_div_cancel₀ _ hsq2_pos.ne',
      h4, add_comm (Real.sqrt (1 + x ^ 4)) 1]; push_cast; ring
  rw [hrhs] at hser; refine hser.congr_fun fun n ↦ ?_
  have hsq2_odd : (Real.sqrt 2 : ℂ) ^ (2 * n + 1) = (2 : ℂ) ^ n * (Real.sqrt 2 : ℂ) := by
    rw [pow_add, pow_one, pow_mul, show (Real.sqrt 2 : ℂ) ^ 2 = 2 by exact_mod_cast hsq2_sq]
  have hne1 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq2_pos.ne'
  have h2nc : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hpow : (Real.sqrt 2 : ℂ) * z ^ (2 * n + 1) =
      (1 + Complex.I) ^ (2 * n + 1) / (2 : ℂ) ^ n * (x : ℂ) ^ (2 * n + 1) := by
    dsimp [z]; rw [mul_pow, Complex.ofReal_div, div_pow, hsq2_odd]; field_simp [hne1, h2nc]
  symm; rw [mul_left_comm, hpow, one_add_I_pow_odd n, centralBinomHalf_eq_choose_div]
  push_cast; field_simp [h2nc]

/-- Ceiling-signed odd-denominator central binomial series on $[-1, 1]$. -/
theorem hasSum_ceil_centralBinom_div_odd {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * x ^ (2 * n + 1))
      (Real.sqrt 2 * Real.arctan (x / Real.sqrt (1 + Real.sqrt (1 + x ^ 4)))) :=
  hasSum_re_of_add_I_mul (hasSum_complex_centralBinom_div_odd hx)

/-- `tsum` form of `hasSum_ceil_centralBinom_div_odd` on $[-1, 1]$. -/
theorem tsum_ceil_centralBinom_div_odd {x : ℝ} (hx : |x| ≤ 1) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * x ^ (2 * n + 1)) =
      Real.sqrt 2 * Real.arctan (x / Real.sqrt (1 + Real.sqrt (1 + x ^ 4))) :=
  (hasSum_ceil_centralBinom_div_odd hx).tsum_eq

/-- Floor-signed odd-denominator central binomial series on $[-1, 1]$. -/
theorem hasSum_floor_centralBinom_div_odd {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * x ^ (2 * n + 1))
      (Real.sqrt 2 * Real.artanh (x / Real.sqrt (1 + Real.sqrt (1 + x ^ 4)))) :=
  hasSum_im_of_add_I_mul (hasSum_complex_centralBinom_div_odd hx)

/-- `tsum` form of `hasSum_floor_centralBinom_div_odd` on $[-1, 1]$. -/
theorem tsum_floor_centralBinom_div_odd {x : ℝ} (hx : |x| ≤ 1) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * x ^ (2 * n + 1)) =
      Real.sqrt 2 * Real.artanh (x / Real.sqrt (1 + Real.sqrt (1 + x ^ 4))) :=
  (hasSum_floor_centralBinom_div_odd hx).tsum_eq
private lemma sqrt_one_add_sq_add_pos (x : ℝ) : 0 < Real.sqrt (1 + x ^ 2) + x := by
  have h : |x| < Real.sqrt (1 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  linarith [(abs_lt.mp h).1]
private lemma one_add_I_div_sqrt_one_sub_I_mul (x : ℝ) :
    (1 + Complex.I) / (1 - Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2) =
      (Real.sqrt ((Real.sqrt (1 + x ^ 2) - x) / (1 + x ^ 2)) : ℂ) +
        Complex.I * (Real.sqrt ((Real.sqrt (1 + x ^ 2) + x) / (1 + x ^ 2)) : ℂ) := by
  set r : ℝ := Real.sqrt (1 + x ^ 2); have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hrx_add : 0 < r + x := sqrt_one_add_sq_add_pos x
  have hrx_sub : 0 < r - x := by simpa [r, sub_eq_add_neg] using sqrt_one_add_sq_add_pos (-x)
  set u : ℝ := Real.sqrt ((r + 1) / 2); have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 = (r + 1) / 2 := Real.sq_sqrt (by positivity)
  set v : ℝ := -x / (2 * u)
  have hv_sq : v ^ 2 = (r - 1) / 2 := by
    dsimp [v]; rw [div_pow, neg_sq, mul_pow, hu_sq]
    have hr1 : 0 < r + 1 := by positivity
    field_simp [hr1.ne']; nlinarith [hr_sq]
  have huv : 2 * u * v = -x := by dsimp [v]; field_simp [hu_pos.ne']
  have hs_sq : ((u : ℂ) + Complex.I * (v : ℂ)) ^ 2 = 1 - Complex.I * (x : ℂ) := by
    rw [sq_add_I_mul, show u ^ 2 - v ^ 2 = 1 by linarith [hu_sq, hv_sq], huv]; push_cast; ring
  have hcpow : (1 - Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2) = (u : ℂ) + Complex.I * (v : ℂ) := by
    rw [← hs_sq]; exact sq_cpow_one_half (by simp [hu_pos])
  have huv_sum_sq : u ^ 2 + v ^ 2 = r := by linarith [hu_sq, hv_sq]
  have hrad_sign : ∀ s : ℝ, s ^ 2 = 1 → 0 < r + 1 - s * x →
      (u + s * v) / r = Real.sqrt ((r - s * x) / (1 + x ^ 2)) := fun s hs hpos ↦ by
    have hupos : 0 < (u + s * v) / r := by
      rw [show u + s * v = (r + 1 - s * x) / (2 * u) by
        dsimp [v]; field_simp [hu_pos.ne']; linarith [hu_sq]]
      exact div_pos (div_pos hpos (by positivity)) hr_pos
    rw [← Real.sqrt_sq hupos.le]; congr 1; rw [div_pow, hr_sq]; congr 1
    linear_combination huv_sum_sq + s * huv + v ^ 2 * hs
  have ha_eq : (u + v) / r = Real.sqrt ((r - x) / (1 + x ^ 2)) := by
    simpa using hrad_sign 1 (by norm_num) (by linarith)
  have hb_eq : (u - v) / r = Real.sqrt ((r + x) / (1 + x ^ 2)) := by
    simpa [sub_eq_add_neg] using hrad_sign (-1) (by norm_num) (by linarith)
  rw [hcpow, ← ha_eq, ← hb_eq]
  have hs_ne : (u : ℂ) + Complex.I * (v : ℂ) ≠ 0 := fun h ↦ by
    have := congr_arg Complex.re h; simp at this; linarith
  have hr_nec : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  rw [div_eq_iff hs_ne]; push_cast; field_simp [hr_nec]
  rw [show (r : ℂ) = (u : ℂ) ^ 2 + (v : ℂ) ^ 2 by exact_mod_cast huv_sum_sq.symm]
  calc (1 + Complex.I) * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)
    _ = ((u + v) * u + Complex.I ^ 2 * (u - v) * v) +
          Complex.I * ((u + v) * v + (u - v) * u) := by rw [Complex.I_sq]; ring
    _ = ((u + v) + Complex.I * (u - v)) * (u + Complex.I * v) := by ring
private lemma hasSum_complex_centralBinom {x : ℝ} (hx : |x| < 1) : HasSum (fun n : ℕ ↦
        (((-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * x ^ n : ℝ) : ℂ) +
          Complex.I * (((-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) *
            x ^ n : ℝ) : ℂ)) ((Real.sqrt ((Real.sqrt (1 + x ^ 2) - x) / (1 + x ^ 2)) : ℂ) +
        Complex.I * (Real.sqrt ((Real.sqrt (1 + x ^ 2) + x) / (1 + x ^ 2)) : ℂ)) := by
  have hz : ‖Complex.I * (x : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have h := (hasSum_inv_sqrt_one_sub_cpow hz).mul_left (1 + Complex.I)
  rw [mul_one_div, one_add_I_div_sqrt_one_sub_I_mul x] at h
  refine h.congr_fun fun n ↦ ?_
  symm; rw [mul_pow, show (1 + Complex.I) * ((Real.centralBinomHalf n : ℂ) *
      (Complex.I ^ n * (x : ℂ) ^ n)) = ((1 + Complex.I) * Complex.I ^ n) *
      (Real.centralBinomHalf n : ℂ) * (x : ℂ) ^ n by ring,
    one_add_I_mul_I_pow n, centralBinomHalf_eq_choose_div]; push_cast; ring

/-- Ceiling-signed central binomial generating series on $(-1, 1)$ in `HasSum` form. -/
theorem hasSum_ceil_centralBinom {x : ℝ} (hx : |x| < 1) : HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * x ^ n)
      (Real.sqrt ((Real.sqrt (1 + x ^ 2) - x) / (1 + x ^ 2))) :=
  hasSum_re_of_add_I_mul (hasSum_complex_centralBinom hx)

/-- `tsum` form of `hasSum_ceil_centralBinom` on $(-1, 1)$. -/
theorem tsum_ceil_centralBinom {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * x ^ n) =
      Real.sqrt ((Real.sqrt (1 + x ^ 2) - x) / (1 + x ^ 2)) :=
  (hasSum_ceil_centralBinom hx).tsum_eq

/-- Floor-signed central binomial generating series on $(-1, 1)$ in `HasSum` form. -/
theorem hasSum_floor_centralBinom {x : ℝ} (hx : |x| < 1) : HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * x ^ n)
      (Real.sqrt ((Real.sqrt (1 + x ^ 2) + x) / (1 + x ^ 2))) :=
  hasSum_im_of_add_I_mul (hasSum_complex_centralBinom hx)

/-- `tsum` form of `hasSum_floor_centralBinom` on $(-1, 1)$. -/
theorem tsum_floor_centralBinom {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * x ^ n) =
      Real.sqrt ((Real.sqrt (1 + x ^ 2) + x) / (1 + x ^ 2)) :=
  (hasSum_floor_centralBinom hx).tsum_eq
private lemma exists_tendsto_sum_floor_sign_of_antitone {d : ℕ → ℝ} (hd_anti : Antitone d)
    (hd_zero : Tendsto d atTop (𝓝 0)) :
    ∃ L : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n / 2) * d n) atTop (𝓝 L) := by
  set S : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n / 2) * d n
  set b : ℕ → ℝ := fun m ↦ d (2 * m) + d (2 * m + 1)
  have hb_anti : Antitone b := fun m k hmk ↦ add_le_add (hd_anti (by omega)) (hd_anti (by omega))
  have hm_even : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_id.const_mul_atTop' (by omega : 0 < 2)
  have hb_zero : Tendsto b atTop (𝓝 0) := by
    simpa using (hd_zero.comp hm_even).add (hd_zero.comp ((tendsto_add_atTop_nat 1).comp hm_even))
  obtain ⟨L, hL⟩ := hb_anti.tendsto_alternating_series_of_tendsto_zero hb_zero
  have hS_even : ∀ M : ℕ, S (2 * M) = ∑ m ∈ Finset.range M, (-1 : ℝ) ^ m * b m := by
    intro M; induction M with
    | zero => simp [S]
    | succ M ih =>
      dsimp only [S]
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        show (2 * M + 1) / 2 = M by omega, show (2 * M) / 2 = M by omega]
      change S (2 * M) + (-1 : ℝ) ^ M * d (2 * M) + (-1 : ℝ) ^ M * d (2 * M + 1) = _
      rw [ih, Finset.sum_range_succ]; dsimp [b]; ring
  have hS_odd : Tendsto (fun M : ℕ ↦ S (2 * M + 1)) atTop (𝓝 L) := by
    have heq : (fun M : ℕ ↦ S (2 * M + 1)) = fun M : ℕ ↦ S (2 * M) + (-1 : ℝ) ^ M * d (2 * M) := by
      ext M; simp [S, Finset.sum_range_succ, show (2 * M) / 2 = M by omega]
    have hrem : Tendsto (fun M : ℕ ↦ (-1 : ℝ) ^ M * d (2 * M)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hd2 : Tendsto (fun M : ℕ ↦ ‖d (2 * M)‖) atTop (𝓝 0) :=
        (tendsto_zero_iff_norm_tendsto_zero.mp hd_zero).comp hm_even
      simpa using hd2
    rw [heq]; simpa [← hS_even] using hL.add hrem
  refine ⟨L, tendsto_atTop_nhds.mpr fun U hU hUo ↦ ?_⟩
  simp_rw [← hS_even] at hL
  obtain ⟨M₁, hM₁⟩ := tendsto_atTop_nhds.mp hL U hU hUo
  obtain ⟨M₂, hM₂⟩ := tendsto_atTop_nhds.mp hS_odd U hU hUo
  refine ⟨2 * max M₁ M₂ + 1, fun N hN ↦ ?_⟩
  rcases Nat.even_or_odd' N with ⟨K, rfl | rfl⟩ <;> [exact hM₁ K (by omega); exact hM₂ K (by omega)]
private lemma neg_one_ceil_mul_neg_one_pow (n : ℕ) :
    (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) := by
  rw [neg_one_zpow_ceil_half, neg_one_zpow_floor_half, ← pow_add]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show (2 * k + 1) / 2 + 2 * k = 2 * k + k by omega, show (2 * k) / 2 = k by omega,
      pow_add, Even.neg_one_pow ⟨k, by ring⟩, one_mul]
  · rw [show (2 * k + 1 + 1) / 2 + (2 * k + 1) = 2 * (k + 1) + k by omega,
      show (2 * k + 1) / 2 = k by omega, pow_add, Even.neg_one_pow ⟨k + 1, by ring⟩, one_mul]
private lemma tendsto_sum_abel_at_one {f : ℕ → ℝ} {F : ℝ → ℝ} {L : ℝ}
    (hL : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n) atTop (𝓝 L))
    (hF : Continuous F) (h_open : ∀ x : ℝ, |x| < 1 → (∑' n : ℕ, f n * x ^ n) = F x) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n) atTop (𝓝 (F 1)) := by
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hL
  have hev : (fun x : ℝ ↦ ∑' n : ℕ, f n * x ^ n) =ᶠ[𝓝[<] (1 : ℝ)] F := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with x hx
    exact h_open x (abs_lt.mpr hx)
  rwa [← tendsto_nhds_unique (habel.congr' hev) ((hF.tendsto 1).mono_left nhdsWithin_le_nhds)]
private lemma tendsto_sum_floor_centralBinom_one : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n))
      atTop (𝓝 (Real.sqrt ((Real.sqrt 2 + 1) / 2))) := by
  set f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n)
  have hf_eq : ∀ n : ℕ, f n = (-1 : ℝ) ^ (n / 2) * Real.centralBinomHalf n := fun n ↦ by
    dsimp [f]; rw [neg_one_zpow_floor_half, centralBinomHalf_eq_choose_div]; ring
  obtain ⟨L, hL⟩ := exists_tendsto_sum_floor_sign_of_antitone
    Real.strictAnti_centralBinomHalf.antitone Real.tendsto_centralBinomHalf_atTop
  have hLf : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n) atTop (𝓝 L) := by
    simp_rw [hf_eq]; exact hL
  have hc : Continuous (fun x : ℝ ↦ Real.sqrt ((Real.sqrt (1 + x ^ 2) + x) / (1 + x ^ 2))) :=
    Continuous.sqrt (((Continuous.sqrt (by fun_prop)).add continuous_id).div
      (by fun_prop) (fun _ ↦ by positivity))
  have h := tendsto_sum_abel_at_one hLf hc (fun _ hx ↦ tsum_floor_centralBinom hx)
  rwa [show (1 : ℝ) + 1 ^ 2 = 2 by norm_num] at h
private lemma tendsto_sum_ceil_centralBinom_one : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n))
      atTop (𝓝 (Real.sqrt ((Real.sqrt 2 - 1) / 2))) := by
  set f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n)
  have hf_succ : ∀ k : ℕ, f (k + 1) = -((-1 : ℝ) ^ (k / 2) * Real.centralBinomHalf (k + 1)) := by
    intro k; dsimp [f]; rw [neg_one_zpow_ceil_half, centralBinomHalf_eq_choose_div,
      show (k + 1 + 1) / 2 = k / 2 + 1 by omega, pow_succ]; ring
  obtain ⟨M, hM⟩ := exists_tendsto_sum_floor_sign_of_antitone
    (fun a b hab ↦ Real.strictAnti_centralBinomHalf.antitone (by omega))
    (Real.tendsto_centralBinomHalf_atTop.comp (tendsto_add_atTop_nat 1))
  have hshift : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range (K + 1), f n) atTop (𝓝 (1 - M)) := by
    have heq : (fun K : ℕ ↦ ∑ n ∈ Finset.range (K + 1), f n) =
        fun K : ℕ ↦ 1 - ∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k / 2) * Real.centralBinomHalf (k + 1) :=
      by ext K; rw [Finset.sum_range_succ']; have hf0 : f 0 = 1 := by simp [f]
         simp_rw [hf_succ, Finset.sum_neg_distrib, hf0]; ring
    rw [heq]; exact tendsto_const_nhds.sub hM
  have hc : Continuous (fun x : ℝ ↦ Real.sqrt ((Real.sqrt (1 + x ^ 2) - x) / (1 + x ^ 2))) :=
    Continuous.sqrt (((Continuous.sqrt (by fun_prop)).sub continuous_id).div
      (by fun_prop) (fun _ ↦ by positivity))
  have h := tendsto_sum_abel_at_one ((tendsto_add_atTop_iff_nat 1).mp hshift) hc
    (fun _ hx ↦ tsum_ceil_centralBinom hx)
  rwa [show (1 : ℝ) + 1 ^ 2 = 2 by norm_num] at h

/-- Ordered partial-sum convergence of the ceiling-signed central binomial series on $[-1, 1]$. -/
theorem tendsto_sum_ceil_centralBinom {x : ℝ} (hx : |x| ≤ 1) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * x ^ n)
      atTop (𝓝 (Real.sqrt ((Real.sqrt (1 + x ^ 2) - x) / (1 + x ^ 2)))) := by
  rcases hx.lt_or_eq with hx_lt | hx_eq
  · exact (hasSum_ceil_centralBinom hx_lt).tendsto_sum_nat
  · rcases abs_eq (zero_le_one' ℝ) |>.mp hx_eq with rfl | rfl
    · simp_rw [one_pow, mul_one]
      rw [show (1 : ℝ) + 1 = 2 by norm_num]; exact tendsto_sum_ceil_centralBinom_one
    · have hcongr : (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * (-1) ^ n) =
          fun N : ℕ ↦ ∑ n ∈ Finset.range N,
            (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) := by
        ext N; refine Finset.sum_congr rfl fun n _ ↦ by rw [← neg_one_ceil_mul_neg_one_pow]; ring
      rw [hcongr, show (1 : ℝ) + (-1 : ℝ) ^ 2 = 2 by norm_num, sub_neg_eq_add]
      exact tendsto_sum_floor_centralBinom_one

/-- Ordered partial-sum convergence of the floor-signed central binomial series on $[-1, 1]$. -/
theorem tendsto_sum_floor_centralBinom {x : ℝ} (hx : |x| ≤ 1) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * x ^ n)
      atTop (𝓝 (Real.sqrt ((Real.sqrt (1 + x ^ 2) + x) / (1 + x ^ 2)))) := by
  have h := tendsto_sum_ceil_centralBinom (x := -x) (by rwa [abs_neg])
  rw [neg_sq, sub_neg_eq_add] at h
  refine h.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [neg_eq_neg_one_mul x, mul_pow, ← neg_one_ceil_mul_neg_one_pow]; ring

/-! ### Weighted central-binomial series and endpoint divergence at $|x| = 1$ -/

private lemma succ_mul_centralBinomHalf_succ (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * Real.centralBinomHalf (m + 1) =
      (1 / 2 : ℝ) * Ring.choose ((m : ℝ) + 1 / 2) m := by
  have h1 : Real.centralBinomHalf (m + 1) = Ring.choose ((m : ℝ) + 1 / 2) (m + 1) := by
    rw [Real.centralBinomHalf_eq_choose_sub_one_half (m + 1)]; congr 1; push_cast; ring
  have h2 := Ring.choose_smul_choose ((m : ℝ) + 1 / 2) (by omega : m ≤ m + 1)
  rw [Nat.choose_succ_self_right, show m + 1 - m = 1 by omega, add_sub_cancel_left,
    Ring.choose_one_right, nsmul_eq_mul] at h2
  rw [h1, h2]; ring
private lemma sqrt_div_one_add_sq_rel (y : ℝ) :
    Real.sqrt ((Real.sqrt (1 + y ^ 2) + y) / (1 + y ^ 2)) =
      (Real.sqrt (1 + y ^ 2) + y) * Real.sqrt ((Real.sqrt (1 + y ^ 2) - y) / (1 + y ^ 2)) := by
  have h1 : 0 < 1 + y ^ 2 := by positivity
  have hadd : 0 < Real.sqrt (1 + y ^ 2) + y := sqrt_one_add_sq_add_pos y
  have hsub : 0 < Real.sqrt (1 + y ^ 2) - y := by
    simpa [sub_eq_add_neg] using sqrt_one_add_sq_add_pos (-y)
  rw [← Real.sqrt_sq (mul_pos hadd (Real.sqrt_pos.mpr (div_pos hsub h1))).le]; congr 1
  rw [mul_pow, Real.sq_sqrt (div_pos hsub h1).le]; field_simp [h1.ne']
  nlinarith [Real.sq_sqrt h1.le]
private lemma sqrt_div_one_add_sq_cube {c x : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (c / (1 + x ^ 2)) / (1 + x ^ 2) = Real.sqrt (c / (1 + x ^ 2) ^ 3) := by
  have h1 : 0 < 1 + x ^ 2 := by positivity
  rw [show c / (1 + x ^ 2) ^ 3 = (c / (1 + x ^ 2)) / (1 + x ^ 2) ^ 2 by field_simp [h1.ne'],
    Real.sqrt_div (div_nonneg hc h1.le), Real.sqrt_sq h1.le]
private lemma half_one_add_I_mul_div_cpow_three_halves (x : ℝ) :
    (1 / 2 : ℂ) * (1 + Complex.I) * (Complex.I * (x : ℂ)) /
        (1 - Complex.I * (x : ℂ)) ^ ((3 : ℂ) / 2) = ((-(x / 2) * (Real.sqrt (1 + x ^ 2) + 2 * x) *
          Real.sqrt ((Real.sqrt (1 + x ^ 2) - x) / (1 + x ^ 2) ^ 3) : ℝ) : ℂ) +
        Complex.I * (((x / 2) * (Real.sqrt (1 + x ^ 2) - 2 * x) *
          Real.sqrt ((Real.sqrt (1 + x ^ 2) + x) / (1 + x ^ 2) ^ 3) : ℝ) : ℂ) := by
  have hw_ne : 1 - Complex.I * (x : ℂ) ≠ 0 := fun h ↦ by
    have := congr_arg Complex.re h; simp at this
  have hcpow3 : (1 - Complex.I * (x : ℂ)) ^ ((3 : ℂ) / 2) =
      (1 - Complex.I * (x : ℂ)) * (1 - Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2) := by
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.cpow_def_of_ne_zero hw_ne,
      show Complex.log (1 - Complex.I * (x : ℂ)) * ((3 : ℂ) / 2) =
        Complex.log (1 - Complex.I * (x : ℂ)) +
          Complex.log (1 - Complex.I * (x : ℂ)) * ((1 : ℂ) / 2) by ring,
      Complex.exp_add, Complex.exp_log hw_ne]
  have h1x2_pos : 0 < 1 + x ^ 2 := by positivity
  have hquot1 : (1 / 2 : ℂ) * (Complex.I * (x : ℂ)) / (1 - Complex.I * (x : ℂ)) =
      ((-x ^ 2 / (2 * (1 + x ^ 2)) : ℝ) : ℂ) + Complex.I * ((x / (2 * (1 + x ^ 2)) : ℝ) : ℂ) := by
    rw [div_eq_iff hw_ne,
      show (1 : ℂ) - Complex.I * (x : ℂ) = ((1 : ℝ) : ℂ) + Complex.I * ((-x : ℝ) : ℂ) by
        push_cast; ring, mul_add_I_mul,
      show (1 / 2 : ℂ) * (Complex.I * (x : ℂ)) = ((0 : ℝ) : ℂ) + Complex.I * ((x / 2 : ℝ) : ℂ) by
        push_cast; ring]
    congr 2 <;> [skip; congr 1] <;> (field_simp [h1x2_pos.ne']; ring)
  set r : ℝ := Real.sqrt (1 + x ^ 2)
  set a : ℝ := Real.sqrt ((r - x) / (1 + x ^ 2)); set b : ℝ := Real.sqrt ((r + x) / (1 + x ^ 2))
  have hb_rel : b = (r + x) * a := sqrt_div_one_add_sq_rel x
  have ha_rel : a = (r - x) * b := by
    simpa [r, a, b, sub_eq_add_neg] using sqrt_div_one_add_sq_rel (-x)
  have ha3 : a / (1 + x ^ 2) = Real.sqrt ((r - x) / (1 + x ^ 2) ^ 3) :=
    sqrt_div_one_add_sq_cube (by simpa [r, sub_eq_add_neg] using (sqrt_one_add_sq_add_pos (-x)).le)
  have hb3 : b / (1 + x ^ 2) = Real.sqrt ((r + x) / (1 + x ^ 2) ^ 3) :=
    sqrt_div_one_add_sq_cube (sqrt_one_add_sq_add_pos x).le
  have h12 : (1 + Complex.I) / (1 - Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2) =
      (a : ℂ) + Complex.I * (b : ℂ) := one_add_I_div_sqrt_one_sub_I_mul x
  rw [hcpow3, show (1 / 2 : ℂ) * (1 + Complex.I) * (Complex.I * (x : ℂ)) /
      ((1 - Complex.I * (x : ℂ)) * (1 - Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2)) =
      ((1 / 2 : ℂ) * (Complex.I * (x : ℂ)) / (1 - Complex.I * (x : ℂ))) *
        ((1 + Complex.I) / (1 - Complex.I * (x : ℂ)) ^ ((1 : ℂ) / 2)) by
      rw [div_mul_div_comm]; ring, hquot1, h12, mul_add_I_mul]
  congr 2
  · rw [hb_rel, ← ha3]; field_simp [h1x2_pos.ne']; ring
  · congr 1; rw [ha_rel, ← hb3]; field_simp [h1x2_pos.ne']; ring
private lemma hasSum_complex_mul_centralBinom_succ {x : ℝ} (hx : |x| < 1) : HasSum (fun n : ℕ ↦
        (((-1 : ℝ) ^ (⌈((n + 1 : ℕ) : ℝ) / 2⌉ : ℤ) * ((2 * (n + 1)).choose (n + 1) : ℝ) *
            (n + 1 : ℝ) / 2 ^ (2 * (n + 1)) * x ^ (n + 1) : ℝ) : ℂ) +
          Complex.I * (((-1 : ℝ) ^ (⌊((n + 1 : ℕ) : ℝ) / 2⌋ : ℤ) *
            ((2 * (n + 1)).choose (n + 1) : ℝ) * (n + 1 : ℝ) / 2 ^ (2 * (n + 1)) *
            x ^ (n + 1) : ℝ) : ℂ)) (((-(x / 2) * (Real.sqrt (1 + x ^ 2) + 2 * x) *
          Real.sqrt ((Real.sqrt (1 + x ^ 2) - x) / (1 + x ^ 2) ^ 3) : ℝ) : ℂ) +
        Complex.I * (((x / 2) * (Real.sqrt (1 + x ^ 2) - 2 * x) *
          Real.sqrt ((Real.sqrt (1 + x ^ 2) + x) / (1 + x ^ 2) ^ 3) : ℝ) : ℂ)) := by
  have hz_ball : Complex.I * (x : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact ENNReal.ofReal_lt_one.mpr (by simpa [Real.norm_eq_abs] using hx)
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero ((3 : ℂ) / 2)).hasSum hz_ball
  rw [zero_add] at h
  have hmul := h.mul_left ((1 / 2 : ℂ) * (1 + Complex.I) * (Complex.I * (x : ℂ)))
  rw [mul_one_div, half_one_add_I_mul_div_cpow_three_halves x] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  have hch : Ring.choose ((3 : ℂ) / 2 + (n : ℂ) - 1) n =
      Complex.ofReal (Ring.choose ((n : ℝ) + 1 / 2) n) := by
    rw [Complex.ofReal_choose]; congr 1; push_cast; ring
  have hrel : (1 / 2 : ℝ) * Ring.choose ((n : ℝ) + 1 / 2) n =
      ((2 * (n + 1)).choose (n + 1) : ℝ) * (n + 1 : ℝ) / 2 ^ (2 * (n + 1)) := by
    rw [← succ_mul_centralBinomHalf_succ n, centralBinomHalf_eq_choose_div (n + 1)]; push_cast; ring
  symm; rw [ofScalars_apply, hch, mul_pow,
    show (1 / 2 : ℂ) * (1 + Complex.I) * (Complex.I * (x : ℂ)) *
        (Complex.ofReal (Ring.choose ((n : ℝ) + 1 / 2) n) * (Complex.I ^ n * (x : ℂ) ^ n)) =
      ((1 + Complex.I) * Complex.I ^ (n + 1)) *
        (((1 / 2 : ℝ) * Ring.choose ((n : ℝ) + 1 / 2) n : ℝ) : ℂ) * (x : ℂ) ^ (n + 1) by
      rw [pow_succ Complex.I n, pow_succ (x : ℂ) n]; push_cast; ring,
    one_add_I_mul_I_pow (n + 1), hrel]; push_cast; ring
private lemma hasSum_nat_succ_of_zero {f : ℕ → ℝ} {S : ℝ} (hf0 : f 0 = 0)
    (h : HasSum (fun n ↦ f (n + 1)) S) : HasSum f S := by
  have h1 := (hasSum_nat_add_iff (f := f) 1).mp h
  rwa [Finset.sum_range_one, hf0, add_zero] at h1

/-- Ceiling-signed weighted central binomial series starting at $n = 1$ on $(-1, 1)$. -/
theorem hasSum_ceil_mul_centralBinom_succ {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈((n + 1 : ℕ) : ℝ) / 2⌉ : ℤ) *
        ((2 * (n + 1)).choose (n + 1) : ℝ) * (n + 1 : ℝ) / 2 ^ (2 * (n + 1)) * x ^ (n + 1))
      (-(x / 2) * (Real.sqrt (1 + x ^ 2) + 2 * x) *
        Real.sqrt ((Real.sqrt (1 + x ^ 2) - x) / (1 + x ^ 2) ^ 3)) :=
  hasSum_re_of_add_I_mul (hasSum_complex_mul_centralBinom_succ hx)

/-- `tsum` form of `hasSum_ceil_mul_centralBinom_succ` on $(-1, 1)$. -/
theorem tsum_ceil_mul_centralBinom_succ {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈((n + 1 : ℕ) : ℝ) / 2⌉ : ℤ) * ((2 * (n + 1)).choose (n + 1) : ℝ) *
        (n + 1 : ℝ) / 2 ^ (2 * (n + 1)) * x ^ (n + 1)) =
      -(x / 2) * (Real.sqrt (1 + x ^ 2) + 2 * x) *
        Real.sqrt ((Real.sqrt (1 + x ^ 2) - x) / (1 + x ^ 2) ^ 3) :=
  (hasSum_ceil_mul_centralBinom_succ hx).tsum_eq

/-- Ceiling-signed weighted central binomial series starting at $n = 0$ on $(-1, 1)$. -/
theorem hasSum_ceil_mul_centralBinom {x : ℝ} (hx : |x| < 1) : HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) * (n : ℝ) / 2 ^ (2 * n) * x ^ n)
      (-(x / 2) * (Real.sqrt (1 + x ^ 2) + 2 * x) *
        Real.sqrt ((Real.sqrt (1 + x ^ 2) - x) / (1 + x ^ 2) ^ 3)) :=
  hasSum_nat_succ_of_zero (by simp) <|
    (hasSum_ceil_mul_centralBinom_succ hx).congr_fun fun _ ↦ by push_cast; rfl

/-- `tsum` form of `hasSum_ceil_mul_centralBinom` on $(-1, 1)$. -/
theorem tsum_ceil_mul_centralBinom {x : ℝ} (hx : |x| < 1) : (∑' n : ℕ,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) * (n : ℝ) / 2 ^ (2 * n) * x ^ n) =
      -(x / 2) * (Real.sqrt (1 + x ^ 2) + 2 * x) *
        Real.sqrt ((Real.sqrt (1 + x ^ 2) - x) / (1 + x ^ 2) ^ 3) :=
  (hasSum_ceil_mul_centralBinom hx).tsum_eq

/-- Floor-signed weighted central binomial series starting at $n = 1$ on $(-1, 1)$. -/
theorem hasSum_floor_mul_centralBinom_succ {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊((n + 1 : ℕ) : ℝ) / 2⌋ : ℤ) *
        ((2 * (n + 1)).choose (n + 1) : ℝ) * (n + 1 : ℝ) / 2 ^ (2 * (n + 1)) * x ^ (n + 1))
      ((x / 2) * (Real.sqrt (1 + x ^ 2) - 2 * x) *
        Real.sqrt ((Real.sqrt (1 + x ^ 2) + x) / (1 + x ^ 2) ^ 3)) :=
  hasSum_im_of_add_I_mul (hasSum_complex_mul_centralBinom_succ hx)

/-- `tsum` form of `hasSum_floor_mul_centralBinom_succ` on $(-1, 1)$. -/
theorem tsum_floor_mul_centralBinom_succ {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊((n + 1 : ℕ) : ℝ) / 2⌋ : ℤ) * ((2 * (n + 1)).choose (n + 1) : ℝ) *
        (n + 1 : ℝ) / 2 ^ (2 * (n + 1)) * x ^ (n + 1)) =
      (x / 2) * (Real.sqrt (1 + x ^ 2) - 2 * x) *
        Real.sqrt ((Real.sqrt (1 + x ^ 2) + x) / (1 + x ^ 2) ^ 3) :=
  (hasSum_floor_mul_centralBinom_succ hx).tsum_eq

/-- Floor-signed weighted central binomial series starting at $n = 0$ on $(-1, 1)$. -/
theorem hasSum_floor_mul_centralBinom {x : ℝ} (hx : |x| < 1) : HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) * (n : ℝ) / 2 ^ (2 * n) * x ^ n)
      ((x / 2) * (Real.sqrt (1 + x ^ 2) - 2 * x) *
        Real.sqrt ((Real.sqrt (1 + x ^ 2) + x) / (1 + x ^ 2) ^ 3)) :=
  hasSum_nat_succ_of_zero (by simp) <|
    (hasSum_floor_mul_centralBinom_succ hx).congr_fun fun _ ↦ by push_cast; rfl

/-- `tsum` form of `hasSum_floor_mul_centralBinom` on $(-1, 1)$. -/
theorem tsum_floor_mul_centralBinom {x : ℝ} (hx : |x| < 1) : (∑' n : ℕ,
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) * (n : ℝ) / 2 ^ (2 * n) * x ^ n) =
      (x / 2) * (Real.sqrt (1 + x ^ 2) - 2 * x) *
        Real.sqrt ((Real.sqrt (1 + x ^ 2) + x) / (1 + x ^ 2) ^ 3) :=
  (hasSum_floor_mul_centralBinom hx).tsum_eq
private lemma sqrt_div_two_le_abs_signed_mul_centralBinom {s : ℝ} (hs : |s| = 1)
    {x : ℝ} (hx : |x| = 1) {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n / 2 ≤ |s * ((2 * n).choose n : ℝ) * (n : ℝ) / 2 ^ (2 * n) * x ^ n| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  rw [abs_mul, abs_div, abs_mul, abs_mul, hs, one_mul, Nat.abs_cast, Nat.abs_cast,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 * n)), abs_pow x n, hx, one_pow, mul_one,
    mul_div_right_comm, ← centralBinomHalf_eq_choose_div]
  refine (le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_right (Real.inv_two_mul_sqrt_le_centralBinomHalf hn) hn_pos.le)
  have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  field_simp [hsqn_pos.ne']; linarith [hsq]

/-- Lower bound $\sqrt{n}/2$ on the $n$-th ceiling-signed weighted summand at $|x| = 1$. -/
theorem sqrt_div_two_le_abs_ceil_mul_centralBinom {x : ℝ} (hx : |x| = 1) {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n / 2 ≤
      |(-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) * (n : ℝ) / 2 ^ (2 * n) * x ^ n| :=
  sqrt_div_two_le_abs_signed_mul_centralBinom
    (by rw [neg_one_zpow_ceil_half, abs_pow, abs_neg, abs_one, one_pow]) hx hn

/-- Lower bound $\sqrt{n}/2$ on the $n$-th floor-signed weighted summand at $|x| = 1$. -/
theorem sqrt_div_two_le_abs_floor_mul_centralBinom {x : ℝ} (hx : |x| = 1) {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n / 2 ≤
      |(-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) * (n : ℝ) / 2 ^ (2 * n) * x ^ n| :=
  sqrt_div_two_le_abs_signed_mul_centralBinom
    (by rw [neg_one_zpow_floor_half, abs_pow, abs_neg, abs_one, one_pow]) hx hn
private lemma not_tendsto_zero_of_sqrt_div_two_le_abs {f : ℕ → ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → Real.sqrt n / 2 ≤ |f n|) : ¬ Tendsto f atTop (𝓝 0) := fun h0 ↦ by
  have habs := (tendsto_zero_iff_norm_tendsto_zero.mp h0).comp (tendsto_add_atTop_nat 1)
  have hge : ∀ n : ℕ, (1 / 2 : ℝ) ≤ ‖f (n + 1)‖ := fun n ↦ by
    rw [Real.norm_eq_abs]; linarith [hf (n + 1) (Nat.succ_pos n),
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos n : (1 : ℝ) ≤ (n + 1 : ℕ))]
  linarith [ge_of_tendsto' habs hge]
private lemma not_tendsto_sum_Icc_of_not_tendsto_zero {f : ℕ → ℝ}
    (hf : ¬ Tendsto f atTop (𝓝 0)) (L : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n) atTop (𝓝 L) := fun hL ↦ hf <| by
  have hdiff := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  rw [sub_self] at hdiff; dsimp only [Function.comp_def] at hdiff
  have heq : (fun M : ℕ ↦ (∑ n ∈ Finset.Icc 1 (M + 1), f n) - ∑ n ∈ Finset.Icc 1 M, f n) =
      fun M : ℕ ↦ f (M + 1) := by
    ext M
    rw [show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), add_sub_cancel_right]
  rw [heq] at hdiff; exact (tendsto_add_atTop_iff_nat 1).mp hdiff

/-- At $|x| = 1$, the ceiling-signed weighted central binomial summand does not tend to $0$. -/
theorem not_tendsto_ceil_mul_centralBinom_zero_of_abs_eq_one {x : ℝ} (hx : |x| = 1) :
    ¬ Tendsto (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) * (n : ℝ) / 2 ^ (2 * n) * x ^ n)
      atTop (𝓝 0) := not_tendsto_zero_of_sqrt_div_two_le_abs fun _ hn ↦
    sqrt_div_two_le_abs_ceil_mul_centralBinom hx hn

/-- At $|x| = 1$, the floor-signed weighted central binomial summand does not tend to $0$. -/
theorem not_tendsto_floor_mul_centralBinom_zero_of_abs_eq_one {x : ℝ} (hx : |x| = 1) :
    ¬ Tendsto (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) * (n : ℝ) / 2 ^ (2 * n) * x ^ n)
      atTop (𝓝 0) := not_tendsto_zero_of_sqrt_div_two_le_abs fun _ hn ↦
    sqrt_div_two_le_abs_floor_mul_centralBinom hx hn

/-- Endpoint divergence of $\sum_{n=1}^N (-1)^{\lceil n/2 \rceil}\binom{2n}{n} n/2^{2n} x^n$. -/
theorem not_tendsto_sum_Icc_ceil_mul_centralBinom_of_abs_eq_one {x : ℝ} (hx : |x| = 1) (L : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) * (n : ℝ) / 2 ^ (2 * n) * x ^ n)
      atTop (𝓝 L) := not_tendsto_sum_Icc_of_not_tendsto_zero
    (not_tendsto_ceil_mul_centralBinom_zero_of_abs_eq_one hx) L

/-- Endpoint divergence of $\sum_{n=1}^N (-1)^{\lfloor n/2 \rfloor}\binom{2n}{n} n/2^{2n} x^n$. -/
theorem not_tendsto_sum_Icc_floor_mul_centralBinom_of_abs_eq_one {x : ℝ} (hx : |x| = 1) (L : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) * (n : ℝ) / 2 ^ (2 * n) * x ^ n)
      atTop (𝓝 L) := not_tendsto_sum_Icc_of_not_tendsto_zero
    (not_tendsto_floor_mul_centralBinom_zero_of_abs_eq_one hx) L

/-! ### Four-step central binomial series corollaries on $|x| \le 1 / 2$ -/

private lemma two_mul_pow_odd_div_two_pow (s x : ℝ) (m : ℕ) :
    s * ((2 * m).choose m : ℝ) / ((2 * (m : ℝ) + 1) * 2 ^ (2 * m)) * (2 * x) ^ (2 * m + 1) =
      2 * s * ((2 * m).choose m : ℝ) / (2 * (m : ℝ) + 1) * x ^ (2 * m + 1) := by
  have h2ne : (2 : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hm_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_pow, pow_add, pow_one]; field_simp [h2ne, hm_ne]
private lemma hasSum_bisect_four_comb (s : ℝ) {x : ℝ} (hx : |x| ≤ 1 / 2) :
    HasSum (fun m : ℕ ↦ 1 / 2 *
        ((-1 : ℝ) ^ (⌊(m : ℝ) / 2⌋ : ℤ) + s * (-1 : ℝ) ^ (⌈(m : ℝ) / 2⌉ : ℤ)) *
        (((2 * m).choose m : ℝ) / (2 * (m : ℝ) + 1) * x ^ (2 * m + 1))) (Real.sqrt 2 / 4 *
        (Real.artanh (2 * x / Real.sqrt (1 + Real.sqrt (1 + 16 * x ^ 4))) +
          s * Real.arctan (2 * x / Real.sqrt (1 + Real.sqrt (1 + 16 * x ^ 4))))) := by
  have h2x : |2 * x| ≤ 1 := by rw [abs_mul, abs_of_pos zero_lt_two]; linarith
  have hcomb := ((hasSum_floor_centralBinom_div_odd h2x).add
    ((hasSum_ceil_centralBinom_div_odd h2x).mul_left s)).mul_left (1 / 4 : ℝ)
  rw [show (2 * x) ^ 4 = 16 * x ^ 4 by ring, show 1 / 4 *
      (Real.sqrt 2 * Real.artanh (2 * x / Real.sqrt (1 + Real.sqrt (1 + 16 * x ^ 4))) +
        s * (Real.sqrt 2 * Real.arctan (2 * x / Real.sqrt (1 + Real.sqrt (1 + 16 * x ^ 4))))) =
      Real.sqrt 2 / 4 * (Real.artanh (2 * x / Real.sqrt (1 + Real.sqrt (1 + 16 * x ^ 4))) +
        s * Real.arctan (2 * x / Real.sqrt (1 + Real.sqrt (1 + 16 * x ^ 4)))) by ring] at hcomb
  refine hcomb.congr_fun fun m ↦ ?_
  rw [two_mul_pow_odd_div_two_pow, two_mul_pow_odd_div_two_pow]; ring

/-- Series $\sum_{n=0}^\infty \frac{(-1)^n \binom{4n}{2n}}{4n + 1} x^{4n + 1}$ on $|x| \le 1/2$. -/
theorem hasSum_choose_four_mul_div {x : ℝ} (hx : |x| ≤ 1 / 2) : HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ n * ((4 * n).choose (2 * n) : ℝ) / (4 * (n : ℝ) + 1) * x ^ (4 * n + 1))
      (Real.sqrt 2 / 4 * (Real.artanh (2 * x / Real.sqrt (1 + Real.sqrt (1 + 16 * x ^ 4))) +
          Real.arctan (2 * x / Real.sqrt (1 + Real.sqrt (1 + 16 * x ^ 4))))) := by
  have hcomb := by simpa using hasSum_bisect_four_comb 1 hx
  have h_inj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b h ↦ by dsimp at h; omega
  refine ((h_inj.hasSum_iff ?_).mpr hcomb).congr_fun fun n ↦ ?_
  · intro m hm; rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact False.elim (hm ⟨k, rfl⟩)
    · rw [neg_one_zpow_floor_half, neg_one_zpow_ceil_half, show (2 * k + 1) / 2 = k by omega,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega, pow_succ]; ring
  · dsimp [Function.comp_def]
    rw [neg_one_zpow_floor_half, neg_one_zpow_ceil_half, show (2 * n) / 2 = n by omega,
      show (2 * n + 1) / 2 = n by omega, show 2 * (2 * n) = 4 * n by omega]; push_cast; ring

/-- `tsum` form of `hasSum_choose_four_mul_div` on $|x| \le 1 / 2$. -/
theorem tsum_choose_four_mul_div {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (∑' n : ℕ, (-1 : ℝ) ^ n * ((4 * n).choose (2 * n) : ℝ) / (4 * (n : ℝ) + 1) * x ^ (4 * n + 1)) =
      Real.sqrt 2 / 4 * (Real.artanh (2 * x / Real.sqrt (1 + Real.sqrt (1 + 16 * x ^ 4))) +
          Real.arctan (2 * x / Real.sqrt (1 + Real.sqrt (1 + 16 * x ^ 4)))) :=
  (hasSum_choose_four_mul_div hx).tsum_eq

/-- Series $\sum_{n=0}^\infty \frac{(-1)^n \binom{4n+2}{2n+1}}{4n+3} x^{4n+3}$ on $|x| \le 1/2$. -/
theorem hasSum_choose_four_mul_add_two_div {x : ℝ} (hx : |x| ≤ 1 / 2) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * ((4 * n + 2).choose (2 * n + 1) : ℝ) /
        (4 * (n : ℝ) + 3) * x ^ (4 * n + 3)) (Real.sqrt 2 / 4 *
        (Real.artanh (2 * x / Real.sqrt (1 + Real.sqrt (1 + 16 * x ^ 4))) -
          Real.arctan (2 * x / Real.sqrt (1 + Real.sqrt (1 + 16 * x ^ 4))))) := by
  have hcomb := by simpa [sub_eq_add_neg] using hasSum_bisect_four_comb (-1) hx
  have h_inj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun a b h ↦ by dsimp at h; omega
  refine ((h_inj.hasSum_iff ?_).mpr hcomb).congr_fun fun n ↦ ?_
  · intro m hm; rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [neg_one_zpow_floor_half, neg_one_zpow_ceil_half, show (2 * k) / 2 = k by omega,
        show (2 * k + 1) / 2 = k by omega]; ring
    · exact False.elim (hm ⟨k, rfl⟩)
  · dsimp [Function.comp_def]
    rw [neg_one_zpow_floor_half, neg_one_zpow_ceil_half, show (2 * n + 1) / 2 = n by omega,
      show (2 * n + 1 + 1) / 2 = n + 1 by omega, pow_succ (-1 : ℝ) n,
      show 2 * (2 * n + 1) = 4 * n + 2 by omega]; push_cast; ring

/-- `tsum` form of `hasSum_choose_four_mul_add_two_div` on $|x| \le 1 / 2$. -/
theorem tsum_choose_four_mul_add_two_div {x : ℝ} (hx : |x| ≤ 1 / 2) :
    (∑' n : ℕ, (-1 : ℝ) ^ n * ((4 * n + 2).choose (2 * n + 1) : ℝ) / (4 * (n : ℝ) + 3) *
        x ^ (4 * n + 3)) = Real.sqrt 2 / 4 *
        (Real.artanh (2 * x / Real.sqrt (1 + Real.sqrt (1 + 16 * x ^ 4))) -
          Real.arctan (2 * x / Real.sqrt (1 + Real.sqrt (1 + 16 * x ^ 4)))) :=
  (hasSum_choose_four_mul_add_two_div hx).tsum_eq

end Papers.arxiv_2505_11575

end
