module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nat Sothanaphan, "An improved lower bound
   to Erdos' problem concerning products of distances for fixed diameter", arXiv:2512.14251
   (2025-12-16), https://arxiv.org/abs/2512.14251. Original paper copyright (c) 2025 Nat
   Sothanaphan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Integral Constant $I$ and Lower-Bound Constant $C$

This module formalizes the definite double integral $I$, the exponential constant
$C = \exp(-I \pi^2 / 128)$, the exact trigonometric factorization and uniform bound on the
integrand, the swap and reflection symmetries implying $\mathrm{Im}\,I = 0$, and the
one-dimensional reductions of $\mathrm{Re}\,I$ to a smooth sinc-cosine integral and a
cotangent integral on $[0, \pi / 2]$.

## Main declarations

* `erdosIntegrand`, `erdosIntegrand_def`: the complex two-variable integrand defining $I$.
* `erdosIntegral`, `erdosIntegral_def`, `erdosIntegral_im`, `erdosIntegral_eq_ofReal`: the double
  integral $I$ and the proof that $I$ is real.
* `erdosConst`, `erdosConst_def`, `erdosConst_pos`: the lower-bound constant
  $C = \exp(-I \pi^2 / 128) > 0$.
* `erdosA`, `erdosA_def`, `erdosB`, `erdosB_def`, `erdosIntegrand_eq_trig`, `abs_erdosA_le_half`,
  `abs_erdosB_le_half`, `norm_erdosIntegrand_le_one`, `norm_erdosIntegrand_le_one_of_mem_Icc`:
  exact trigonometric factorization and uniform bound $\|F(x, y)\| \le 1$.
* `integrableOn_erdosIntegrand_prod`, `intervalIntegrable_erdosIntegrand_right`,
  `intervalIntegrable_erdosIntegrand_outer`: product and iterated integrability on $[0, 2\pi]^2$.
* `erdosIntegrand_symm`, `erdosIntegrand_reflect`: variable-swap and $2\pi$-reflection conjugate
  symmetries.
* `erdosReducedIntegrand`, `erdosReducedIntegrand_def`, `intervalIntegrable_erdosReducedIntegrand`,
  `erdosIntegral_re_eq_reduced`, `intervalIntegrable_cotIntegrand`, `erdosIntegral_re_eq_cot`: 1D
  reductions of $\mathrm{Re}\,I$.

## Source correspondence

* `main.tex` (`arXiv:2512.14251`, lines 42--52, 141--150):
  - `prop:lowerBd` (`lines 42--51`): `erdosIntegrand`, `erdosIntegral`, `erdosConst`,
    `erdosConst_pos`.
  - Section 4.3.1 (`lines 141--150`): boundedness, swap and reflection symmetries,
    `erdosIntegral_im`, `erdosIntegral_re_eq_reduced`, `erdosIntegral_re_eq_cot`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped ComplexConjugate

namespace Papers.arxiv_2512_14251

/-! ### Definitions of the Integrand, Integral $I$, and Constant $C$ -/

/-- The complex two-variable integrand defining the constant $I$ in `arXiv:2512.14251`. -/
noncomputable def erdosIntegrand (x y : ℝ) : ℂ :=
  (((1 - x / Real.pi : ℂ) * Complex.exp (Complex.I * x / 2) -
      (1 - y / Real.pi : ℂ) * Complex.exp (Complex.I * y / 2)) ^ 2 *
    (Complex.exp (Complex.I * x) + Complex.exp (Complex.I * y))) /
  (Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)) ^ 2

/-- Definitional unfolding of `erdosIntegrand`. -/
theorem erdosIntegrand_def (x y : ℝ) :
    erdosIntegrand x y =
      (((1 - x / Real.pi : ℂ) * Complex.exp (Complex.I * x / 2) -
          (1 - y / Real.pi : ℂ) * Complex.exp (Complex.I * y / 2)) ^ 2 *
        (Complex.exp (Complex.I * x) + Complex.exp (Complex.I * y))) /
      (Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)) ^ 2 :=
  rfl

/-- The definite double integral $I$ on $[0, 2\pi]^2$. -/
noncomputable def erdosIntegral : ℂ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), erdosIntegrand x y

/-- Definitional unfolding of `erdosIntegral`. -/
theorem erdosIntegral_def :
    erdosIntegral =
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), erdosIntegrand x y :=
  rfl

/-- The lower-bound constant $C = \exp(-\mathrm{Re}(I) \pi^2 / 128)$. -/
noncomputable def erdosConst : ℝ :=
  Real.exp (-erdosIntegral.re * Real.pi ^ 2 / 128)

/-- Definitional unfolding of `erdosConst`. -/
theorem erdosConst_def :
    erdosConst = Real.exp (-erdosIntegral.re * Real.pi ^ 2 / 128) :=
  rfl

/-- The constant `erdosConst` is strictly positive. -/
theorem erdosConst_pos : 0 < erdosConst :=
  Real.exp_pos _

/-! ### Exact Trigonometric Factorization and Uniform Bounds -/

/-- Real part factor $A(x, y) = \frac{1 - (x + y)/(2\pi)}{2 \cos((x - y)/4)}$ in the
trigonometric factorization of `erdosIntegrand`. -/
noncomputable def erdosA (x y : ℝ) : ℝ :=
  (1 - (x + y) / (2 * Real.pi)) / (2 * Real.cos ((x - y) / 4))

/-- Definitional unfolding of `erdosA`. -/
theorem erdosA_def (x y : ℝ) :
    erdosA x y = (1 - (x + y) / (2 * Real.pi)) / (2 * Real.cos ((x - y) / 4)) :=
  rfl

/-- Imaginary part factor $B(x, y) = \frac{1/\pi}{\mathrm{sinc}((x - y)/4)}$ in the
trigonometric factorization of `erdosIntegrand`. -/
noncomputable def erdosB (x y : ℝ) : ℝ :=
  (1 / Real.pi) / Real.sinc ((x - y) / 4)

/-- Definitional unfolding of `erdosB`. -/
theorem erdosB_def (x y : ℝ) :
    erdosB x y = (1 / Real.pi) / Real.sinc ((x - y) / 4) :=
  rfl

private lemma exp_I_ofReal (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Exact trigonometric factorization of `erdosIntegrand x y` whenever `sin ((x - y) / 2) ≠ 0`. -/
theorem erdosIntegrand_eq_trig {x y : ℝ} (hsin : Real.sin ((x - y) / 2) ≠ 0) :
    erdosIntegrand x y =
      (2 * Real.cos ((x - y) / 2) : ℂ) *
        ((erdosA x y : ℂ) + Complex.I * (erdosB x y : ℂ)) ^ 2 := by
  set u : ℝ := (x + y) / 4
  set v : ℝ := (x - y) / 4
  have h2v : (x - y) / 2 = 2 * v := by ring
  have hsin2v : Real.sin (2 * v) ≠ 0 := by rwa [← h2v]
  have hsin_mul : Real.sin (2 * v) = 2 * Real.sin v * Real.cos v := Real.sin_two_mul v
  have hsinv : Real.sin v ≠ 0 := by
    intro h
    apply hsin2v
    simp [hsin_mul, h]
  have hcosv : Real.cos v ≠ 0 := by
    intro h
    apply hsin2v
    simp [hsin_mul, h]
  have hv0 : v ≠ 0 := by
    intro h
    apply hsinv
    simp [h]
  have hsincv : Real.sinc v = Real.sin v / v := Real.sinc_of_ne_zero hv0
  have hexp_x : Complex.exp (Complex.I * x) =
      Complex.exp (Complex.I * (2 * u)) * Complex.exp (Complex.I * (2 * v)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast [u, v]
    ring
  have hexp_y : Complex.exp (Complex.I * y) =
      Complex.exp (Complex.I * (2 * u)) * Complex.exp (Complex.I * (-2 * v)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast [u, v]
    ring
  have hexp_hx : Complex.exp (Complex.I * x / 2) =
      Complex.exp (Complex.I * u) * Complex.exp (Complex.I * v) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast [u, v]
    ring
  have hexp_hy : Complex.exp (Complex.I * y / 2) =
      Complex.exp (Complex.I * u) * Complex.exp (Complex.I * (-v)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast [u, v]
    ring
  have hexp_sum : Complex.exp (Complex.I * x) + Complex.exp (Complex.I * y) =
      Complex.exp (Complex.I * (2 * u)) * (2 * (Real.cos (2 * v) : ℂ)) := by
    rw [hexp_x, hexp_y, ← mul_add]
    congr 1
    have h1 : Complex.exp (Complex.I * (2 * (v : ℂ))) =
        (Real.cos (2 * v) : ℂ) + (Real.sin (2 * v) : ℂ) * Complex.I := by
      rw [show (2 * (v : ℂ)) = ((2 * v : ℝ) : ℂ) by push_cast; rfl, exp_I_ofReal]
    have h2 : Complex.exp (Complex.I * (-2 * (v : ℂ))) =
        (Real.cos (2 * v) : ℂ) - (Real.sin (2 * v) : ℂ) * Complex.I := by
      rw [show (-2 * (v : ℂ)) = ((-(2 * v) : ℝ) : ℂ) by push_cast; ring, exp_I_ofReal,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [h1, h2]
    ring
  have hexp_sub : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) =
      Complex.exp (Complex.I * (2 * u)) *
        (4 * Complex.I * (Real.sin v : ℂ) * (Real.cos v : ℂ)) := by
    rw [hexp_x, hexp_y, ← mul_sub]
    congr 1
    have h1 : Complex.exp (Complex.I * (2 * (v : ℂ))) =
        (Real.cos (2 * v) : ℂ) + (Real.sin (2 * v) : ℂ) * Complex.I := by
      rw [show (2 * (v : ℂ)) = ((2 * v : ℝ) : ℂ) by push_cast; rfl, exp_I_ofReal]
    have h2 : Complex.exp (Complex.I * (-2 * (v : ℂ))) =
        (Real.cos (2 * v) : ℂ) - (Real.sin (2 * v) : ℂ) * Complex.I := by
      rw [show (-2 * (v : ℂ)) = ((-(2 * v) : ℝ) : ℂ) by push_cast; ring, exp_I_ofReal,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [h1, h2, Real.sin_two_mul]
    push_cast
    ring
  have hexp_sub_ne : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) ≠ 0 := by
    rw [hexp_sub]
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hsinv)) (Complex.ofReal_ne_zero.mpr hcosv)
  have h_factor :
      ((1 - x / Real.pi : ℂ) * Complex.exp (Complex.I * x / 2) -
          (1 - y / Real.pi : ℂ) * Complex.exp (Complex.I * y / 2)) =
        Complex.exp (-(Complex.I * u)) *
          ((erdosA x y : ℂ) + Complex.I * (erdosB x y : ℂ)) *
          (Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)) := by
    rw [hexp_hx, hexp_hy, hexp_sub]
    have h1 := exp_I_ofReal v
    have h2 : Complex.exp (Complex.I * -(v : ℂ)) =
        (Real.cos v : ℂ) - (Real.sin v : ℂ) * Complex.I := by
      rw [← Complex.ofReal_neg, exp_I_ofReal, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [h1, h2]
    have hexp_cancel : Complex.exp (-(Complex.I * (u : ℂ))) *
        Complex.exp (Complex.I * (2 * (u : ℂ))) = Complex.exp (Complex.I * (u : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      (1 - (x : ℂ) / Real.pi) * (Complex.exp (Complex.I * u) *
            ((Real.cos v : ℂ) + (Real.sin v : ℂ) * Complex.I)) -
          (1 - (y : ℂ) / Real.pi) * (Complex.exp (Complex.I * u) *
            ((Real.cos v : ℂ) - (Real.sin v : ℂ) * Complex.I))
          = Complex.exp (Complex.I * u) *
              (((y - x : ℝ) / Real.pi : ℂ) * (Real.cos v : ℂ) +
                ((2 - (x + y) / Real.pi : ℝ) : ℂ) * (Real.sin v : ℂ) * Complex.I) := by
            push_cast
            ring
      _ = Complex.exp (Complex.I * u) *
            (((erdosA x y : ℂ) + Complex.I * (erdosB x y : ℂ)) *
              (4 * Complex.I * (Real.sin v : ℂ) * (Real.cos v : ℂ))) := by
            congr 1
            rw [erdosA_def, erdosB_def, show (x - y) / 4 = v from rfl, hsincv]
            have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            have hsinv_c : (Real.sin v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinv
            have hcosv_c : (Real.cos v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcosv
            simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
              Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
            field_simp [hpi, hsinv_c, hcosv_c]
            ring_nf
            simp only [Complex.I_sq]
            have hv_c : (v : ℂ) = ((x : ℂ) - (y : ℂ)) / 4 := by
              push_cast [v]
              ring
            rw [hv_c]
            ring
      _ = Complex.exp (-(Complex.I * u)) *
            ((erdosA x y : ℂ) + Complex.I * (erdosB x y : ℂ)) *
            (Complex.exp (Complex.I * (2 * u)) *
              (4 * Complex.I * (Real.sin v : ℂ) * (Real.cos v : ℂ))) := by
            rw [show Complex.exp (-(Complex.I * u)) *
                ((erdosA x y : ℂ) + Complex.I * (erdosB x y : ℂ)) *
                (Complex.exp (Complex.I * (2 * u)) *
                  (4 * Complex.I * (Real.sin v : ℂ) * (Real.cos v : ℂ))) =
                (Complex.exp (-(Complex.I * u)) * Complex.exp (Complex.I * (2 * u))) *
                  ((erdosA x y : ℂ) + Complex.I * (erdosB x y : ℂ)) *
                  (4 * Complex.I * (Real.sin v : ℂ) * (Real.cos v : ℂ)) by ring, hexp_cancel]
            ring
  rw [erdosIntegrand_def, h_factor, hexp_sum]
  have hexp_sq :
      Complex.exp (-(Complex.I * (u : ℂ))) ^ 2 * Complex.exp (Complex.I * (2 * (u : ℂ))) = 1 := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  have hpow : (Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hexp_sub_ne
  rw [show ((Complex.exp (-(Complex.I * u)) *
        ((erdosA x y : ℂ) + Complex.I * (erdosB x y : ℂ)) *
        (Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y))) ^ 2 *
      (Complex.exp (Complex.I * (2 * u)) * (2 * (Real.cos (2 * v) : ℂ)))) =
      ((Complex.exp (-(Complex.I * u)) ^ 2 * Complex.exp (Complex.I * (2 * u))) *
        (2 * (Real.cos (2 * v) : ℂ)) *
        ((erdosA x y : ℂ) + Complex.I * (erdosB x y : ℂ)) ^ 2) *
      (Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)) ^ 2 by ring]
  rw [mul_div_cancel_right₀ _ hpow, hexp_sq, one_mul, ← h2v]

/-- Uniform bound $|A(x, y)| \le 1 / 2$ on $[0, 2\pi]^2 \setminus \{(0, 2\pi), (2\pi, 0)\}$. -/
theorem abs_erdosA_le_half {x y : ℝ} (hx : x ∈ Set.Icc 0 (2 * Real.pi))
    (hy : y ∈ Set.Icc 0 (2 * Real.pi)) (h0 : (x, y) ≠ (0, 2 * Real.pi))
    (h1 : (x, y) ≠ (2 * Real.pi, 0)) : |erdosA x y| ≤ 1 / 2 := by
  have habs_lt : |x - y| < 2 * Real.pi := by
    rw [abs_lt]
    constructor
    · by_contra hle
      push Not at hle
      have hx0 : x = 0 := by linarith [hx.1, hy.2]
      have hy2 : y = 2 * Real.pi := by linarith [hx.1, hy.2]
      exact h0 (Prod.ext hx0 hy2)
    · by_contra hle
      push Not at hle
      have hx2 : x = 2 * Real.pi := by linarith [hx.2, hy.1]
      have hy0 : y = 0 := by linarith [hx.2, hy.1]
      exact h1 (Prod.ext hx2 hy0)
  have hcos_pos : 0 < Real.cos ((x - y) / 4) := by
    refine Real.cos_pos_of_mem_Ioo ?_
    rw [abs_lt] at habs_lt
    constructor <;> linarith
  have h_lin : |2 * Real.pi - x - y| ≤ 2 * Real.pi - |x - y| := by
    rw [abs_le]
    constructor
    · rcases le_total x y with hxy | hyx
      · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
        linarith [hy.2]
      · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
        linarith [hx.2]
    · rcases le_total x y with hxy | hyx
      · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
        linarith [hx.1]
      · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
        linarith [hy.1]
  have h_jordan : 1 - |x - y| / (2 * Real.pi) ≤ Real.cos ((x - y) / 4) := by
    have h0_arg : 0 ≤ Real.pi / 2 - |x - y| / 4 := by linarith
    have hpi2_arg : Real.pi / 2 - |x - y| / 4 ≤ Real.pi / 2 := by
      linarith [abs_nonneg (x - y)]
    have hsin := Real.mul_le_sin h0_arg hpi2_arg
    have hlhs : 2 / Real.pi * (Real.pi / 2 - |x - y| / 4) = 1 - |x - y| / (2 * Real.pi) := by
      field_simp [Real.pi_ne_zero]
      ring
    have hrhs : Real.sin (Real.pi / 2 - |x - y| / 4) = Real.cos ((x - y) / 4) := by
      rw [Real.sin_pi_div_two_sub]
      rcases le_total 0 (x - y) with hxy | hxy
      · rw [abs_of_nonneg hxy]
      · rw [abs_of_nonpos hxy, neg_div, Real.cos_neg]
    linarith
  have h_num : |1 - (x + y) / (2 * Real.pi)| ≤ Real.cos ((x - y) / 4) := by
    have h_eq : 1 - (x + y) / (2 * Real.pi) = (2 * Real.pi - x - y) / (2 * Real.pi) := by
      field_simp [Real.pi_ne_zero]
      ring
    rw [h_eq, abs_div, abs_of_pos Real.two_pi_pos]
    calc
      |2 * Real.pi - x - y| / (2 * Real.pi)
          ≤ (2 * Real.pi - |x - y|) / (2 * Real.pi) := by gcongr
      _ = 1 - |x - y| / (2 * Real.pi) := by field_simp [Real.pi_ne_zero]
      _ ≤ Real.cos ((x - y) / 4) := h_jordan
  rw [erdosA_def, abs_div, abs_of_pos (mul_pos zero_lt_two hcos_pos)]
  calc
    |1 - (x + y) / (2 * Real.pi)| / (2 * Real.cos ((x - y) / 4))
        ≤ Real.cos ((x - y) / 4) / (2 * Real.cos ((x - y) / 4)) := by gcongr
    _ = 1 / 2 := by field_simp [hcos_pos.ne']

/-- Uniform bound $|B(x, y)| \le 1 / 2$ whenever $|x - y| \le 2\pi$. -/
theorem abs_erdosB_le_half {x y : ℝ} (hxy : |x - y| ≤ 2 * Real.pi) : |erdosB x y| ≤ 1 / 2 := by
  have h_abs : |(x - y) / 4| ≤ |Real.pi / 2| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos Real.pi_div_two_pos]
    linarith
  have hsinc_le : 2 / Real.pi ≤ Real.sinc ((x - y) / 4) := by
    rw [← Real.sinc_pi_div_two]
    exact Real.sinc_le_sinc_of_abs_le h_abs
      (by rw [abs_of_pos Real.pi_div_two_pos]; linarith [Real.pi_pos])
  have hsinc_pos : 0 < Real.sinc ((x - y) / 4) :=
    lt_of_lt_of_le (by positivity [Real.pi_pos]) hsinc_le
  have hB_pos : 0 < erdosB x y := by
    rw [erdosB_def]
    positivity [Real.pi_pos, hsinc_pos]
  rw [abs_of_pos hB_pos, erdosB_def]
  calc
    (1 / Real.pi) / Real.sinc ((x - y) / 4)
        ≤ (1 / Real.pi) / (2 / Real.pi) := by gcongr
    _ = 1 / 2 := by field_simp [Real.pi_ne_zero]

private lemma exp_sub_eq_zero_of_sin_eq_zero {x y : ℝ} (hsin : Real.sin ((x - y) / 2) = 0) :
    Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) = 0 := by
  set u : ℝ := (x + y) / 2
  set v : ℝ := (x - y) / 2
  have hexp_x : Complex.exp (Complex.I * x) =
      Complex.exp (Complex.I * u) * Complex.exp (Complex.I * v) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast [u, v]
    ring
  have hexp_y : Complex.exp (Complex.I * y) =
      Complex.exp (Complex.I * u) * Complex.exp (Complex.I * (-v)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast [u, v]
    ring
  rw [hexp_x, hexp_y, ← mul_sub]
  have h1 := exp_I_ofReal v
  have h2 : Complex.exp (Complex.I * -(v : ℂ)) =
      (Real.cos v : ℂ) - (Real.sin v : ℂ) * Complex.I := by
    rw [← Complex.ofReal_neg, exp_I_ofReal, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [h1, h2, show v = (x - y) / 2 from rfl, hsin]
  simp

private lemma norm_erdosIntegrand_le_one_of_sin_ne_zero {x y : ℝ}
    (hx : x ∈ Set.Icc 0 (2 * Real.pi)) (hy : y ∈ Set.Icc 0 (2 * Real.pi))
    (hsin : Real.sin ((x - y) / 2) ≠ 0) : ‖erdosIntegrand x y‖ ≤ 1 := by
  have h0 : (x, y) ≠ (0, 2 * Real.pi) := by
    intro h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    apply hsin
    ring_nf
    simp
  have h1 : (x, y) ≠ (2 * Real.pi, 0) := by
    intro h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    apply hsin
    ring_nf
    simp
  have hA : |erdosA x y| ≤ 1 / 2 := abs_erdosA_le_half hx hy h0 h1
  have hB : |erdosB x y| ≤ 1 / 2 := by
    refine abs_erdosB_le_half ?_
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  rw [erdosIntegrand_eq_trig hsin, norm_mul, norm_pow]
  have hnorm_cos :
      ‖(2 * Real.cos ((x - y) / 2) : ℂ)‖ = 2 * |Real.cos ((x - y) / 2)| := by
    rw [show (2 * Real.cos ((x - y) / 2) : ℂ) =
        ((2 * Real.cos ((x - y) / 2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
  have hnorm_sq : ‖(erdosA x y : ℂ) + Complex.I * (erdosB x y : ℂ)‖ ^ 2 =
      erdosA x y ^ 2 + erdosB x y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    ring
  rw [hnorm_cos, hnorm_sq]
  have hcos_le : |Real.cos ((x - y) / 2)| ≤ 1 := Real.abs_cos_le_one _
  have hA_sq : erdosA x y ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hA]
  have hB_sq : erdosB x y ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hB]
  nlinarith [abs_nonneg (Real.cos ((x - y) / 2))]

/-- Uniform bound $\|F(x, y)\| \le 1$ on the closed square $[0, 2\pi]^2$. -/
theorem norm_erdosIntegrand_le_one_of_mem_Icc {x y : ℝ}
    (hx : x ∈ Set.Icc 0 (2 * Real.pi)) (hy : y ∈ Set.Icc 0 (2 * Real.pi)) :
    ‖erdosIntegrand x y‖ ≤ 1 := by
  by_cases hsin : Real.sin ((x - y) / 2) = 0
  · rw [erdosIntegrand_def, exp_sub_eq_zero_of_sin_eq_zero hsin]
    simp
  · exact norm_erdosIntegrand_le_one_of_sin_ne_zero hx hy hsin

/-- Uniform bound $\|F(x, y)\| \le 1$ on the open square $(0, 2\pi)^2$ away from the diagonal. -/
theorem norm_erdosIntegrand_le_one {x y : ℝ} (hx : x ∈ Set.Ioo 0 (2 * Real.pi))
    (hy : y ∈ Set.Ioo 0 (2 * Real.pi)) (hxy : x ≠ y) : ‖erdosIntegrand x y‖ ≤ 1 := by
  have hsin : Real.sin ((x - y) / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hpos : 0 < Real.sin (-((x - y) / 2)) :=
        Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith [hx.1, hy.2]⟩
      rw [Real.sin_neg] at hpos
      linarith
    · exact (Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith [hx.2, hy.1]⟩).ne'
  exact norm_erdosIntegrand_le_one_of_sin_ne_zero
    (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hsin

/-! ### Integrability on $[0, 2\pi]^2$ -/

private lemma measurable_erdosIntegrand :
    Measurable (fun p : ℝ × ℝ ↦ erdosIntegrand p.1 p.2) := by
  simp_rw [erdosIntegrand_def]
  have hnum : Continuous (fun p : ℝ × ℝ ↦
      (((1 - p.1 / Real.pi : ℂ) * Complex.exp (Complex.I * p.1 / 2) -
          (1 - p.2 / Real.pi : ℂ) * Complex.exp (Complex.I * p.2 / 2)) ^ 2 *
        (Complex.exp (Complex.I * p.1) + Complex.exp (Complex.I * p.2)))) := by
    fun_prop
  have hden : Continuous (fun p : ℝ × ℝ ↦
      (Complex.exp (Complex.I * p.1) - Complex.exp (Complex.I * p.2)) ^ 2) := by
    fun_prop
  exact hnum.measurable.div hden.measurable

/-- Product integrability of `erdosIntegrand` on `(0, 2π] × (0, 2π]`. -/
theorem integrableOn_erdosIntegrand_prod :
    IntegrableOn (fun p : ℝ × ℝ ↦ erdosIntegrand p.1 p.2)
      (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 (2 * Real.pi)) := by
  have h_fin :
      volume (Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  refine (integrableOn_const (C := (1 : ℝ)) h_fin.ne).mono'
    measurable_erdosIntegrand.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  exact norm_erdosIntegrand_le_one_of_mem_Icc (Ioc_subset_Icc_self hp.1)
    (Ioc_subset_Icc_self hp.2)

/-- Interval integrability of `y ↦ erdosIntegrand x y` on `[0, 2π]` for every `x ∈ [0, 2π]`. -/
theorem intervalIntegrable_erdosIntegrand_right {x : ℝ} (hx : x ∈ Set.Icc 0 (2 * Real.pi)) :
    IntervalIntegrable (fun y ↦ erdosIntegrand x y) MeasureTheory.volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
  refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
    (measurable_erdosIntegrand.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact norm_erdosIntegrand_le_one_of_mem_Icc hx (Ioc_subset_Icc_self hy)

/-- Interval integrability of `x ↦ ∫ y in 0..(2π), erdosIntegrand x y` on `[0, 2π]`. -/
theorem intervalIntegrable_erdosIntegrand_outer :
    IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..(2 * Real.pi), erdosIntegrand x y)
      MeasureTheory.volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
  have hprod : Integrable (fun p : ℝ × ℝ ↦ erdosIntegrand p.1 p.2)
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact integrableOn_erdosIntegrand_prod
  have hint : IntegrableOn (fun x ↦ ∫ y in Set.Ioc 0 (2 * Real.pi), erdosIntegrand x y)
      (Set.Ioc 0 (2 * Real.pi)) := hprod.integral_prod_left
  refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
  exact (intervalIntegral.integral_of_le Real.two_pi_pos.le).symm

/-! ### Symmetries and Reality of $I$ -/

/-- Variable-swap symmetry `erdosIntegrand x y = erdosIntegrand y x`. -/
theorem erdosIntegrand_symm (x y : ℝ) : erdosIntegrand x y = erdosIntegrand y x := by
  simp only [erdosIntegrand_def]
  ring

private lemma conj_exp_I_mul (t : ℝ) :
    Complex.exp (Complex.I * ((2 * Real.pi - t : ℝ) : ℂ)) =
      starRingEnd ℂ (Complex.exp (Complex.I * t)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have heq : Complex.I * ((2 * Real.pi - t : ℝ) : ℂ) =
      2 * Real.pi * Complex.I + (-Complex.I * (t : ℂ)) := by
    push_cast
    ring
  rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

private lemma conj_exp_I_mul_div_two (t : ℝ) :
    Complex.exp (Complex.I * ((2 * Real.pi - t : ℝ) : ℂ) / 2) =
      -starRingEnd ℂ (Complex.exp (Complex.I * t / 2)) := by
  rw [← Complex.exp_conj, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  have heq : Complex.I * ((2 * Real.pi - t : ℝ) : ℂ) / 2 =
      Real.pi * Complex.I + -Complex.I * (t : ℂ) / 2 := by
    push_cast
    ring
  rw [heq, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

/-- Reflection conjugate symmetry under `(x, y) ↦ (2π - x, 2π - y)`. -/
theorem erdosIntegrand_reflect (x y : ℝ) :
    erdosIntegrand (2 * Real.pi - x) (2 * Real.pi - y) = starRingEnd ℂ (erdosIntegrand x y) := by
  have hlin (t : ℝ) :
      (1 - ((2 * Real.pi - t : ℝ) : ℂ) / Real.pi) = -(1 - (t : ℂ) / Real.pi) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring
  have hterm (t : ℝ) :
      (1 - ((2 * Real.pi - t : ℝ) : ℂ) / Real.pi) *
          Complex.exp (Complex.I * ((2 * Real.pi - t : ℝ) : ℂ) / 2) =
        starRingEnd ℂ ((1 - (t : ℂ) / Real.pi) * Complex.exp (Complex.I * t / 2)) := by
    rw [hlin t, conj_exp_I_mul_div_two t, neg_mul_neg, map_mul, map_sub, map_one, map_div₀,
      Complex.conj_ofReal, Complex.conj_ofReal]
  simp only [erdosIntegrand_def]
  rw [hterm x, hterm y, conj_exp_I_mul x, conj_exp_I_mul y]
  simp only [map_div₀, map_mul, map_pow, map_sub, map_add]

/-- The imaginary part of `erdosIntegral` is zero. -/
theorem erdosIntegral_im : erdosIntegral.im = 0 := by
  have hconj : erdosIntegral = starRingEnd ℂ erdosIntegral := by
    rw [erdosIntegral_def]
    have hsub_outer := intervalIntegral.integral_comp_sub_left
      (fun x ↦ ∫ y in (0 : ℝ)..(2 * Real.pi), erdosIntegrand x y) (2 * Real.pi)
      (a := 0) (b := 2 * Real.pi)
    simp only [sub_self, sub_zero] at hsub_outer
    nth_rw 1 [← hsub_outer]
    have hinner :
        (fun x : ℝ ↦ ∫ y in (0 : ℝ)..(2 * Real.pi), erdosIntegrand (2 * Real.pi - x) y) =
          fun x : ℝ ↦ starRingEnd ℂ (∫ y in (0 : ℝ)..(2 * Real.pi), erdosIntegrand x y) := by
      ext x
      have hsub_in := intervalIntegral.integral_comp_sub_left
        (fun y ↦ erdosIntegrand (2 * Real.pi - x) y) (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
      simp only [sub_self, sub_zero] at hsub_in
      rw [← hsub_in]
      simp only [erdosIntegrand_reflect, intervalIntegral.intervalIntegral_conj]
    rw [hinner, intervalIntegral.intervalIntegral_conj]
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- `erdosIntegral` equals the complex coercion of its real part. -/
theorem erdosIntegral_eq_ofReal : erdosIntegral = (erdosIntegral.re : ℂ) :=
  Complex.ext rfl (by simp [erdosIntegral_im])

/-! ### One-Dimensional Reductions on `[0, π / 2]` -/

/-- The smooth 1D reduced integrand on `[0, π / 2]`. -/
noncomputable def erdosReducedIntegrand (s : ℝ) : ℝ :=
  16 * Real.cos (2 * s) *
    ((Real.pi / 6) * (1 - 2 * s / Real.pi) ^ 3 / (Real.cos s) ^ 2 -
      (2 / Real.pi) * (1 - 2 * s / Real.pi) / (Real.sinc s) ^ 2)

/-- Definitional unfolding of `erdosReducedIntegrand`. -/
theorem erdosReducedIntegrand_def (s : ℝ) :
    erdosReducedIntegrand s =
      16 * Real.cos (2 * s) *
        ((Real.pi / 6) * (1 - 2 * s / Real.pi) ^ 3 / (Real.cos s) ^ 2 -
          (2 / Real.pi) * (1 - 2 * s / Real.pi) / (Real.sinc s) ^ 2) :=
  rfl

private noncomputable def reIntegrand (x y : ℝ) : ℝ :=
  (erdosIntegrand x y).re

private lemma measurable_reIntegrand : Measurable (fun p : ℝ × ℝ ↦ reIntegrand p.1 p.2) :=
  Complex.continuous_re.measurable.comp measurable_erdosIntegrand

private lemma measurable_reIntegrand_comp {α : Type*} [MeasurableSpace α]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ reIntegrand (f a) (g a)) := by
  have heq : (fun a ↦ reIntegrand (f a) (g a)) =
      (fun p : ℝ × ℝ ↦ reIntegrand p.1 p.2) ∘ (fun a ↦ (f a, g a)) := rfl
  rw [heq]
  exact measurable_reIntegrand.comp (hf.prodMk hg)

private lemma erdosIntegral_re_eq_iterated :
    erdosIntegral.re =
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), reIntegrand x y := by
  rw [erdosIntegral_def, ← RCLike.re_eq_complex_re,
    ← intervalIntegral.intervalIntegral_re intervalIntegrable_erdosIntegrand_outer]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le Real.two_pi_pos.le] at hx
  exact (intervalIntegral.intervalIntegral_re
    (intervalIntegrable_erdosIntegrand_right hx)).symm

private lemma erdosIntegral_re_eq_twice_triangle :
    erdosIntegral.re =
      2 * ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in y..(2 * Real.pi), reIntegrand x y := by
  rw [erdosIntegral_re_eq_iterated]
  let G : ℝ → ℝ → ℝ := fun x y ↦ if y ≤ x then reIntegrand x y else 0
  let G' : ℝ → ℝ → ℝ := fun x y ↦ if x < y then reIntegrand x y else 0
  have h_fin :
      volume (Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  have h_int_G :
      IntegrableOn G.uncurry (uIoc 0 (2 * Real.pi) ×ˢ uIoc 0 (2 * Real.pi)) := by
    rw [uIoc_of_le Real.two_pi_pos.le]
    refine (integrableOn_const (C := (1 : ℝ)) h_fin.ne).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      change Measurable (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then reIntegrand p.1 p.2 else 0)
      exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        measurable_reIntegrand measurable_const
    · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      change |G p.1 p.2| ≤ 1
      dsimp only [G]
      split_ifs
      · exact (Complex.abs_re_le_norm _).trans (norm_erdosIntegrand_le_one_of_mem_Icc
          (Ioc_subset_Icc_self hp.1) (Ioc_subset_Icc_self hp.2))
      · norm_num
  have h_int_G' :
      IntegrableOn G'.uncurry (uIoc 0 (2 * Real.pi) ×ˢ uIoc 0 (2 * Real.pi)) := by
    rw [uIoc_of_le Real.two_pi_pos.le]
    refine (integrableOn_const (C := (1 : ℝ)) h_fin.ne).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      change Measurable (fun p : ℝ × ℝ ↦ if p.1 < p.2 then reIntegrand p.1 p.2 else 0)
      exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        measurable_reIntegrand measurable_const
    · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      change |G' p.1 p.2| ≤ 1
      dsimp only [G']
      split_ifs
      · exact (Complex.abs_re_le_norm _).trans (norm_erdosIntegrand_le_one_of_mem_Icc
          (Ioc_subset_Icc_self hp.1) (Ioc_subset_Icc_self hp.2))
      · norm_num
  have hG_outer :
      IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..(2 * Real.pi), G x y)
        MeasureTheory.volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    have hprod : Integrable G.uncurry ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← uIoc_of_le Real.two_pi_pos.le]
      exact h_int_G
    have hint : IntegrableOn (fun x ↦ ∫ y in Set.Ioc 0 (2 * Real.pi), G x y)
        (Set.Ioc 0 (2 * Real.pi)) := hprod.integral_prod_left
    refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
    exact (intervalIntegral.integral_of_le Real.two_pi_pos.le).symm
  have hG'_outer :
      IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..(2 * Real.pi), G' x y)
        MeasureTheory.volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    have hprod : Integrable G'.uncurry ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← uIoc_of_le Real.two_pi_pos.le]
      exact h_int_G'
    have hint : IntegrableOn (fun x ↦ ∫ y in Set.Ioc 0 (2 * Real.pi), G' x y)
        (Set.Ioc 0 (2 * Real.pi)) := hprod.integral_prod_left
    refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
    exact (intervalIntegral.integral_of_le Real.two_pi_pos.le).symm
  have h_sum_fn : ∀ x ∈ Set.uIcc 0 (2 * Real.pi),
      (∫ y in (0 : ℝ)..(2 * Real.pi), reIntegrand x y) =
        (∫ y in (0 : ℝ)..(2 * Real.pi), G x y) +
          ∫ y in (0 : ℝ)..(2 * Real.pi), G' x y := by
    intro x hx
    rw [Set.uIcc_of_le Real.two_pi_pos.le] at hx
    have h_row : Measurable (fun y : ℝ ↦ reIntegrand x y) :=
      measurable_reIntegrand_comp measurable_const measurable_id
    have hGx : IntervalIntegrable (G x) MeasureTheory.volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
      refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono' ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_
        change Measurable (fun y : ℝ ↦ if y ≤ x then reIntegrand x y else 0)
        exact Measurable.ite (measurableSet_le measurable_id measurable_const)
          h_row measurable_const
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        change |G x y| ≤ 1
        dsimp only [G]
        split_ifs
        · exact (Complex.abs_re_le_norm _).trans
            (norm_erdosIntegrand_le_one_of_mem_Icc hx (Ioc_subset_Icc_self hy))
        · norm_num
    have hG'x : IntervalIntegrable (G' x) MeasureTheory.volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
      refine (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono' ?_ ?_
      · refine Measurable.aestronglyMeasurable ?_
        change Measurable (fun y : ℝ ↦ if x < y then reIntegrand x y else 0)
        exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
          h_row measurable_const
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        change |G' x y| ≤ 1
        dsimp only [G']
        split_ifs
        · exact (Complex.abs_re_le_norm _).trans
            (norm_erdosIntegrand_le_one_of_mem_Icc hx (Ioc_subset_Icc_self hy))
        · norm_num
    rw [← intervalIntegral.integral_add hGx hG'x]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp only [G, G']
    split_ifs with h1 h2 h2
    · exfalso; linarith
    · ring
    · ring
    · exfalso; exact h1 (not_lt.mp h2)
  rw [intervalIntegral.integral_congr h_sum_fn, intervalIntegral.integral_add hG_outer hG'_outer]
  have hswap :
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), G x y) =
        ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), G' y x := by
    rw [intervalIntegral_intervalIntegral_swap h_int_G]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x : ℝ, x ≠ y := ae_iff.mpr (by simp)
    filter_upwards [hne] with x hxy _
    dsimp only [G, G']
    have h_symm : reIntegrand x y = reIntegrand y x := by
      simp only [reIntegrand, erdosIntegrand_symm]
    split_ifs with h1 h2
    · exact h_symm
    · exfalso; exact h2 (lt_of_le_of_ne h1 hxy.symm)
    · exfalso; linarith
    · rfl
  have h_tri : ∀ y ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (∫ x in (0 : ℝ)..(2 * Real.pi), G' y x) = ∫ x in y..(2 * Real.pi), reIntegrand x y := by
    intro y hy
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, intervalIntegral.integral_of_le hy.2]
    have heq_ind : (fun x : ℝ ↦ G' y x) = Set.indicator (Set.Ioi y) (fun x ↦ reIntegrand y x) := by
      ext x
      simp only [G', Set.indicator_apply, Set.mem_Ioi]
    rw [heq_ind, setIntegral_indicator measurableSet_Ioi]
    have hinter : Set.Ioc 0 (2 * Real.pi) ∩ Set.Ioi y = Set.Ioc y (2 * Real.pi) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      constructor
      · intro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · intro ⟨h1, h2⟩; exact ⟨⟨hy.1.trans_lt h1, h2⟩, h1⟩
    rw [hinter]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    simp only [reIntegrand, erdosIntegrand_symm]
  have h_eq_G' :
      (∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), G' y x) =
        ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in y..(2 * Real.pi), reIntegrand x y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le Real.two_pi_pos.le] at hy
      exact h_tri y hy
  rw [hswap, h_eq_G']
  ring

private lemma erdosIntegral_re_eq_eight_swap :
    erdosIntegral.re =
      8 * ∫ s in (0 : ℝ)..(Real.pi / 2),
        ∫ y in (0 : ℝ)..(2 * Real.pi - 4 * s), reIntegrand (y + 4 * s) y := by
  rw [erdosIntegral_re_eq_twice_triangle]
  have h_subst : ∀ y ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      (∫ x in y..(2 * Real.pi), reIntegrand x y) =
        4 * ∫ s in (0 : ℝ)..((2 * Real.pi - y) / 4), reIntegrand (y + 4 * s) y := by
    intro y _
    have hmul := intervalIntegral.integral_comp_add_mul (fun x ↦ reIntegrand x y)
      (by norm_num : (4 : ℝ) ≠ 0) y (a := 0) (b := (2 * Real.pi - y) / 4)
    simp only [mul_zero, add_zero, smul_eq_mul] at hmul
    rw [show y + 4 * ((2 * Real.pi - y) / 4) = 2 * Real.pi by ring] at hmul
    linarith
  rw [intervalIntegral.integral_congr h_subst, intervalIntegral.integral_const_mul]
  let H : ℝ → ℝ → ℝ :=
    fun y s ↦ if s ≤ (2 * Real.pi - y) / 4 then reIntegrand (y + 4 * s) y else 0
  have h_fin :
      volume (Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (0 : ℝ) (Real.pi / 2)) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  have h_int_H :
      IntegrableOn H.uncurry (uIoc 0 (2 * Real.pi) ×ˢ uIoc 0 (Real.pi / 2)) := by
    rw [uIoc_of_le Real.two_pi_pos.le, uIoc_of_le Real.pi_div_two_pos.le]
    refine (integrableOn_const (C := (1 : ℝ)) h_fin.ne).mono' ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      change Measurable
        (fun p : ℝ × ℝ ↦
          if p.2 ≤ (2 * Real.pi - p.1) / 4 then reIntegrand (p.1 + 4 * p.2) p.1 else 0)
      have hmeas_cond : MeasurableSet {p : ℝ × ℝ | p.2 ≤ (2 * Real.pi - p.1) / 4} :=
        measurableSet_le measurable_snd ((measurable_const.sub measurable_fst).div_const 4)
      have hmeas_fn : Measurable (fun p : ℝ × ℝ ↦ reIntegrand (p.1 + 4 * p.2) p.1) :=
        measurable_reIntegrand_comp (measurable_fst.add (measurable_const.mul measurable_snd))
          measurable_fst
      exact Measurable.ite hmeas_cond hmeas_fn measurable_const
    · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      change |H p.1 p.2| ≤ 1
      dsimp only [H]
      split_ifs with hle
      · have hp1 : p.1 ∈ Set.Icc 0 (2 * Real.pi) := Ioc_subset_Icc_self hp.1
        have hp_add : p.1 + 4 * p.2 ∈ Set.Icc 0 (2 * Real.pi) :=
          ⟨by linarith [hp.1.1, hp.2.1], by linarith⟩
        exact (Complex.abs_re_le_norm _).trans (norm_erdosIntegrand_le_one_of_mem_Icc hp_add hp1)
      · norm_num
  have h_lhs :
      (∫ y in (0 : ℝ)..(2 * Real.pi),
          ∫ s in (0 : ℝ)..((2 * Real.pi - y) / 4), reIntegrand (y + 4 * s) y) =
        ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..(Real.pi / 2), H y s := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le Real.two_pi_pos.le] at hy
    have h_upper : 0 ≤ (2 * Real.pi - y) / 4 := by linarith [hy.2]
    have h_le_pi2 : (2 * Real.pi - y) / 4 ≤ Real.pi / 2 := by linarith [hy.1]
    rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
      intervalIntegral.integral_of_le h_upper]
    have heq_ind : (fun s : ℝ ↦ H y s) =
        Set.indicator (Set.Iic ((2 * Real.pi - y) / 4)) (fun s ↦ reIntegrand (y + 4 * s) y) := by
      ext s
      simp only [H, Set.indicator_apply, Set.mem_Iic]
    rw [heq_ind, setIntegral_indicator measurableSet_Iic]
    have hinter :
        Set.Ioc 0 (Real.pi / 2) ∩ Set.Iic ((2 * Real.pi - y) / 4) =
          Set.Ioc 0 ((2 * Real.pi - y) / 4) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      constructor
      · intro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · intro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans h_le_pi2⟩, h2⟩
    rw [hinter]
  have h_rhs :
      (∫ s in (0 : ℝ)..(Real.pi / 2), ∫ y in (0 : ℝ)..(2 * Real.pi), H y s) =
        ∫ s in (0 : ℝ)..(Real.pi / 2),
          ∫ y in (0 : ℝ)..(2 * Real.pi - 4 * s), reIntegrand (y + 4 * s) y := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le Real.pi_div_two_pos.le] at hs
    have h_upper : 0 ≤ 2 * Real.pi - 4 * s := by linarith [hs.2]
    have h_le_2pi : 2 * Real.pi - 4 * s ≤ 2 * Real.pi := by linarith [hs.1]
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, intervalIntegral.integral_of_le h_upper]
    have heq_ind : (fun y : ℝ ↦ H y s) =
        Set.indicator (Set.Iic (2 * Real.pi - 4 * s)) (fun y ↦ reIntegrand (y + 4 * s) y) := by
      ext y
      simp only [H, Set.indicator_apply, Set.mem_Iic]
      have hiff : s ≤ (2 * Real.pi - y) / 4 ↔ y ≤ 2 * Real.pi - 4 * s := by
        constructor <;> intro h <;> linarith
      simp [hiff]
    rw [heq_ind, setIntegral_indicator measurableSet_Iic]
    have hinter :
        Set.Ioc 0 (2 * Real.pi) ∩ Set.Iic (2 * Real.pi - 4 * s) =
          Set.Ioc 0 (2 * Real.pi - 4 * s) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      constructor
      · intro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · intro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans h_le_2pi⟩, h2⟩
    rw [hinter]
  rw [h_lhs, intervalIntegral_intervalIntegral_swap h_int_H, h_rhs]
  ring

private lemma inner_y_integral_eq {s : ℝ} (hs : s ∈ Set.Ioo 0 (Real.pi / 2)) :
    8 * ∫ y in (0 : ℝ)..(2 * Real.pi - 4 * s), reIntegrand (y + 4 * s) y =
      erdosReducedIntegrand s := by
  have h2s : 2 * s ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsin2s : Real.sin (2 * s) ≠ 0 := (Real.sin_pos_of_mem_Ioo h2s).ne'
  have hcos_ne : Real.cos s ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩).ne'
  have hsinc_ne : Real.sinc s ≠ 0 := (Real.sinc_pos (by
    rw [abs_of_pos hs.1]; linarith [hs.2, Real.pi_pos])).ne'
  have hre_pt (y : ℝ) : reIntegrand (y + 4 * s) y =
      2 * Real.cos (2 * s) *
        ((1 - (y + 2 * s) / Real.pi) ^ 2 / (4 * Real.cos s ^ 2) -
          (1 / Real.pi ^ 2) / Real.sinc s ^ 2) := by
    have hsin_xy : Real.sin (((y + 4 * s) - y) / 2) ≠ 0 := by
      rwa [show ((y + 4 * s) - y) / 2 = 2 * s by ring]
    have htrig := erdosIntegrand_eq_trig hsin_xy
    have hre := congrArg Complex.re htrig
    change reIntegrand (y + 4 * s) y = _ at hre
    rw [hre]
    have hAB_re :
        (((2 * Real.cos ((y + 4 * s - y) / 2) : ℂ)) *
          ((erdosA (y + 4 * s) y : ℂ) + Complex.I * (erdosB (y + 4 * s) y : ℂ)) ^ 2).re =
          2 * Real.cos (2 * s) * (erdosA (y + 4 * s) y ^ 2 - erdosB (y + 4 * s) y ^ 2) := by
      rw [show (y + 4 * s - y) / 2 = 2 * s by ring]
      have hcast : (2 * Real.cos (2 * s) : ℂ) = ((2 * Real.cos (2 * s) : ℝ) : ℂ) := by
        push_cast; rfl
      have hsq :
          ((erdosA (y + 4 * s) y : ℂ) + Complex.I * (erdosB (y + 4 * s) y : ℂ)) ^ 2 =
            ((erdosA (y + 4 * s) y ^ 2 - erdosB (y + 4 * s) y ^ 2 : ℝ) : ℂ) +
              ((2 * erdosA (y + 4 * s) y * erdosB (y + 4 * s) y : ℝ) : ℂ) * Complex.I := by
        rw [add_sq, mul_pow, Complex.I_sq]
        push_cast
        ring
      rw [hcast, hsq, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero]
      ring
    rw [hAB_re, erdosA_def, erdosB_def, show (y + 4 * s + y) / (2 * Real.pi) =
        (y + 2 * s) / Real.pi by ring, show (y + 4 * s - y) / 4 = s by ring]
    ring
  simp_rw [hre_pt]
  rw [intervalIntegral.integral_const_mul]
  have h_quad_int :
      IntervalIntegrable (fun y : ℝ ↦ (1 - (y + 2 * s) / Real.pi) ^ 2 / (4 * Real.cos s ^ 2))
        MeasureTheory.volume 0 (2 * Real.pi - 4 * s) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h_const_int :
      IntervalIntegrable (fun _ : ℝ ↦ (1 / Real.pi ^ 2) / Real.sinc s ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi - 4 * s) :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_sub h_quad_int h_const_int, intervalIntegral.integral_div,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have h_poly_anti :
      ∫ y in (0 : ℝ)..(2 * Real.pi - 4 * s), (1 - (y + 2 * s) / Real.pi) ^ 2 =
        (2 * Real.pi / 3) * (1 - 2 * s / Real.pi) ^ 3 := by
    let P : ℝ → ℝ := fun y ↦ -(Real.pi / 3) * (1 - (y + 2 * s) / Real.pi) ^ 3
    have hderiv : ∀ y ∈ Set.uIcc 0 (2 * Real.pi - 4 * s),
        HasDerivAt P ((1 - (y + 2 * s) / Real.pi) ^ 2) y := by
      intro y _
      have h1 : HasDerivAt (fun y : ℝ ↦ (y + 2 * s) / Real.pi) (1 / Real.pi) y :=
        (((hasDerivAt_id y).add_const (2 * s)).div_const Real.pi).congr_deriv (by ring)
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 - (y + 2 * s) / Real.pi) (-1 / Real.pi) y :=
        ((hasDerivAt_const y (1 : ℝ)).sub h1).congr_deriv (by ring)
      refine ((hlin.pow 3).const_mul (-(Real.pi / 3))).congr_deriv ?_
      norm_num
      field_simp [Real.pi_ne_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp only [P]
    have h_end : 1 - (2 * Real.pi - 4 * s + 2 * s) / Real.pi = -(1 - 2 * s / Real.pi) := by
      field_simp [Real.pi_ne_zero]
      ring
    rw [h_end, zero_add]
    ring
  rw [h_poly_anti, erdosReducedIntegrand_def]
  field_simp [Real.pi_ne_zero, hcos_ne, hsinc_ne]
  ring

/-- 1D reduction of `erdosIntegral.re` to `erdosReducedIntegrand` on `[0, π / 2]`. -/
theorem erdosIntegral_re_eq_reduced :
    erdosIntegral.re = ∫ s in (0 : ℝ)..(Real.pi / 2), erdosReducedIntegrand s := by
  rw [erdosIntegral_re_eq_eight_swap, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le Real.pi_div_two_pos.le ?_
  intro s hs
  exact inner_y_integral_eq hs

/-! ### Reduction to the Cotangent Integral on `[0, π / 2]` -/

private lemma sinc_ne_zero_of_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc 0 (Real.pi / 2)) :
    Real.sinc s ≠ 0 := by
  refine (Real.sinc_pos ?_).ne'
  rw [abs_of_nonneg hs.1]
  linarith [hs.2, Real.pi_pos]

private lemma intervalIntegrable_quad_mul_cot (a b : ℝ) :
    IntervalIntegrable (fun s ↦ (a * s ^ 2 + b * s) * Real.cot s)
      MeasureTheory.volume 0 (Real.pi / 2) := by
  let g : ℝ → ℝ := fun s ↦ (a * s + b) * (Real.cos s / Real.sinc s)
  have hg_cont : ContinuousOn g (Set.Icc 0 (Real.pi / 2)) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact ContinuousOn.div Real.continuous_cos.continuousOn
      Real.continuous_sinc.continuousOn fun s hs ↦ sinc_ne_zero_of_mem_Icc hs
  refine (hg_cont.intervalIntegrable_of_Icc Real.pi_div_two_pos.le).congr_uIoo ?_
  rw [Set.uIoo_of_le Real.pi_div_two_pos.le]
  intro s hs
  have hsin_ne : Real.sin s ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩).ne'
  dsimp only [g]
  rw [Real.cot_eq_cos_div_sin, Real.sinc_of_ne_zero hs.1.ne']
  field_simp [hs.1.ne', hsin_ne]

/-- Interval integrability of `(4 * s ^ 2 / π - 2 * s) * cot s` on `[0, π / 2]`. -/
theorem intervalIntegrable_cotIntegrand :
    IntervalIntegrable (fun s ↦ (4 * s ^ 2 / Real.pi - 2 * s) * Real.cot s)
      MeasureTheory.volume 0 (Real.pi / 2) := by
  have heq : (fun s : ℝ ↦ (4 * s ^ 2 / Real.pi - 2 * s) * Real.cot s) =
      fun s ↦ ((4 / Real.pi) * s ^ 2 + (-2) * s) * Real.cot s := by
    ext s
    ring
  rw [heq]
  exact intervalIntegrable_quad_mul_cot _ _

private noncomputable def polyPart (s : ℝ) : ℝ :=
  (16 * Real.pi / 3) * (1 - 2 * s / Real.pi) ^ 3 + (64 / Real.pi) * s ^ 2 * (1 - 2 * s / Real.pi)

private noncomputable def secSqTerm (s : ℝ) : ℝ :=
  -(8 * Real.pi / 3) * (1 - 2 * s / Real.pi) ^ 3 / (Real.cos s) ^ 2

private noncomputable def cscSqTerm (s : ℝ) : ℝ :=
  -(32 / Real.pi) * (1 - 2 * s / Real.pi) / (Real.sinc s) ^ 2

private lemma intervalIntegrable_secSqTerm :
    IntervalIntegrable secSqTerm MeasureTheory.volume 0 (Real.pi / 2) := by
  let g : ℝ → ℝ :=
    fun s ↦ -(64 / (3 * Real.pi ^ 2)) * (Real.pi / 2 - s) / (Real.sinc (Real.pi / 2 - s)) ^ 2
  have hg_cont : ContinuousOn g (Set.Icc 0 (Real.pi / 2)) := by
    refine ContinuousOn.div (by fun_prop) ?_ ?_
    · exact (Real.continuous_sinc.comp (continuous_const.sub continuous_id)).continuousOn.pow 2
    · intro s hs
      exact pow_ne_zero 2 (sinc_ne_zero_of_mem_Icc ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  refine (hg_cont.intervalIntegrable_of_Icc Real.pi_div_two_pos.le).congr_uIoo ?_
  rw [Set.uIoo_of_le Real.pi_div_two_pos.le]
  intro s hs
  have hne : Real.pi / 2 - s ≠ 0 := by linarith [hs.2]
  have hcos_ne : Real.cos s ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩).ne'
  dsimp only [g, secSqTerm]
  rw [Real.sinc_of_ne_zero hne, Real.sin_pi_div_two_sub]
  field_simp [Real.pi_ne_zero, hne, hcos_ne]
  ring

private lemma intervalIntegrable_cscSqTerm :
    IntervalIntegrable cscSqTerm MeasureTheory.volume 0 (Real.pi / 2) := by
  have hcont : ContinuousOn cscSqTerm (Set.Icc 0 (Real.pi / 2)) := by
    refine ContinuousOn.div (by fun_prop) (Real.continuous_sinc.continuousOn.pow 2) ?_
    intro s hs
    exact pow_ne_zero 2 (sinc_ne_zero_of_mem_Icc hs)
  exact hcont.intervalIntegrable_of_Icc Real.pi_div_two_pos.le

private lemma erdosReducedIntegrand_eq_decomp {s : ℝ} (hs : s ∈ Set.Ioo 0 (Real.pi / 2)) :
    erdosReducedIntegrand s = polyPart s + secSqTerm s + cscSqTerm s := by
  have hcos_ne : Real.cos s ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩).ne'
  have hsin_ne : Real.sin s ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩).ne'
  have hcos2_1 : Real.cos (2 * s) = 2 * Real.cos s ^ 2 - 1 := Real.cos_two_mul s
  have hcos2_2 : Real.cos (2 * s) = 1 - 2 * Real.sin s ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq s, Real.cos_two_mul' s]
  rw [erdosReducedIntegrand_def, polyPart, secSqTerm, cscSqTerm]
  have h1 : 16 * Real.cos (2 * s) * ((Real.pi / 6) * (1 - 2 * s / Real.pi) ^ 3 / Real.cos s ^ 2) =
      (16 * Real.pi / 3) * (1 - 2 * s / Real.pi) ^ 3 -
        (8 * Real.pi / 3) * (1 - 2 * s / Real.pi) ^ 3 / Real.cos s ^ 2 := by
    rw [hcos2_1]
    field_simp [hcos_ne]
    ring
  have h2 : -(16 * Real.cos (2 * s) * ((2 / Real.pi) * (1 - 2 * s / Real.pi) / Real.sinc s ^ 2)) =
      (64 / Real.pi) * s ^ 2 * (1 - 2 * s / Real.pi) -
        (32 / Real.pi) * (1 - 2 * s / Real.pi) / Real.sinc s ^ 2 := by
    rw [hcos2_2, Real.sinc_of_ne_zero hs.1.ne']
    field_simp [Real.pi_ne_zero, hs.1.ne', hsin_ne]
    ring
  have hsplit :
      16 * Real.cos (2 * s) *
          ((Real.pi / 6) * (1 - 2 * s / Real.pi) ^ 3 / Real.cos s ^ 2 -
            (2 / Real.pi) * (1 - 2 * s / Real.pi) / Real.sinc s ^ 2) =
        16 * Real.cos (2 * s) * ((Real.pi / 6) * (1 - 2 * s / Real.pi) ^ 3 / Real.cos s ^ 2) +
          -(16 * Real.cos (2 * s) * ((2 / Real.pi) * (1 - 2 * s / Real.pi) / Real.sinc s ^ 2)) := by
    ring
  rw [hsplit, h1, h2]
  ring

private lemma integral_polyPart :
    ∫ s in (0 : ℝ)..(Real.pi / 2), polyPart s = (4 / 3) * Real.pi ^ 2 := by
  let P : ℝ → ℝ := fun s ↦
    -(2 * Real.pi ^ 2 / 3) * (1 - 2 * s / Real.pi) ^ 4 +
      (64 / Real.pi) * (s ^ 3 / 3 - s ^ 4 / (2 * Real.pi))
  have hderiv : ∀ s ∈ Set.uIcc 0 (Real.pi / 2), HasDerivAt P (polyPart s) s := by
    intro s _
    have ha : HasDerivAt (fun t : ℝ ↦ 2 * t / Real.pi) (2 / Real.pi) s :=
      (((hasDerivAt_id s).const_mul 2).div_const Real.pi).congr_deriv (by ring)
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t / Real.pi) (-2 / Real.pi) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub ha).congr_deriv (by ring)
    have h_a : HasDerivAt (fun t : ℝ ↦ -(2 * Real.pi ^ 2 / 3) * (1 - 2 * t / Real.pi) ^ 4)
        ((16 * Real.pi / 3) * (1 - 2 * s / Real.pi) ^ 3) s := by
      refine ((h1.pow 4).const_mul (-(2 * Real.pi ^ 2 / 3))).congr_deriv ?_
      norm_num
      field_simp [Real.pi_ne_zero]
      ring
    have h_b : HasDerivAt (fun t : ℝ ↦ (64 / Real.pi) * (t ^ 3 / 3 - t ^ 4 / (2 * Real.pi)))
        ((64 / Real.pi) * s ^ 2 * (1 - 2 * s / Real.pi)) s := by
      have hp3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (s ^ 2) s := by
        refine ((hasDerivAt_pow 3 s).div_const 3).congr_deriv ?_
        norm_num
      have hp4 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / (2 * Real.pi)) (2 * s ^ 3 / Real.pi) s := by
        refine ((hasDerivAt_pow 4 s).div_const (2 * Real.pi)).congr_deriv ?_
        norm_num
        field_simp [Real.pi_ne_zero]
        ring
      refine ((hp3.sub hp4).const_mul (64 / Real.pi)).congr_deriv ?_
      ring
    exact h_a.add h_b
  have hcont : Continuous polyPart := by
    unfold polyPart
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable _ _)]
  dsimp only [P]
  have h_end : 1 - 2 * (Real.pi / 2) / Real.pi = 0 := by field_simp [Real.pi_ne_zero]; ring
  rw [h_end]
  field_simp [Real.pi_ne_zero]
  ring

private lemma integral_secSqTerm :
    ∫ s in (0 : ℝ)..(Real.pi / 2), secSqTerm s =
      -∫ s in (0 : ℝ)..(Real.pi / 2), (64 * s ^ 2 / Real.pi ^ 2) * Real.cot s := by
  let U : ℝ → ℝ := fun s ↦ -(8 * Real.pi / 3) * (1 - 2 * s / Real.pi) ^ 3 * Real.tan s
  let T : ℝ → ℝ := fun s ↦ 16 * (1 - 2 * s / Real.pi) ^ 2 * Real.tan s
  have hU_cont : ContinuousOn U (Set.Icc 0 (Real.pi / 2)) := by
    let U' : ℝ → ℝ := fun s ↦
      -(64 / (3 * Real.pi ^ 2)) * (Real.pi / 2 - s) ^ 2 * Real.sin s /
        Real.sinc (Real.pi / 2 - s)
    have hU'_cont : ContinuousOn U' (Set.Icc 0 (Real.pi / 2)) := by
      refine ContinuousOn.div (by fun_prop)
        (Real.continuous_sinc.comp (continuous_const.sub continuous_id)).continuousOn ?_
      intro s hs
      exact sinc_ne_zero_of_mem_Icc ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine hU'_cont.congr fun s hs ↦ ?_
    by_cases hs_end : s = Real.pi / 2
    · subst hs_end
      simp only [U, U', sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_mul, zero_div]
      rw [show 1 - 2 * (Real.pi / 2) / Real.pi = 0 by field_simp [Real.pi_ne_zero]; ring]
      simp
    · have hne : Real.pi / 2 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs_end)
      have hcos_ne : Real.cos s ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos],
          lt_of_le_of_ne hs.2 hs_end⟩).ne'
      dsimp only [U, U']
      rw [Real.tan_eq_sin_div_cos, Real.sinc_of_ne_zero hne, Real.sin_pi_div_two_sub]
      field_simp [Real.pi_ne_zero, hne, hcos_ne]
      ring
  have hT_int : IntervalIntegrable T MeasureTheory.volume 0 (Real.pi / 2) := by
    let T' : ℝ → ℝ := fun s ↦
      (64 / Real.pi ^ 2) * (Real.pi / 2 - s) * Real.sin s / Real.sinc (Real.pi / 2 - s)
    have hT'_cont : ContinuousOn T' (Set.Icc 0 (Real.pi / 2)) := by
      refine ContinuousOn.div (by fun_prop)
        (Real.continuous_sinc.comp (continuous_const.sub continuous_id)).continuousOn ?_
      intro s hs
      exact sinc_ne_zero_of_mem_Icc ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine (hT'_cont.intervalIntegrable_of_Icc Real.pi_div_two_pos.le).congr_uIoo ?_
    rw [Set.uIoo_of_le Real.pi_div_two_pos.le]
    intro s hs
    have hne : Real.pi / 2 - s ≠ 0 := by linarith [hs.2]
    have hcos_ne : Real.cos s ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩).ne'
    dsimp only [T, T']
    rw [Real.tan_eq_sin_div_cos, Real.sinc_of_ne_zero hne, Real.sin_pi_div_two_sub]
    field_simp [Real.pi_ne_zero, hne, hcos_ne]
    ring
  have hderiv : ∀ s ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt U (secSqTerm s + T s) s := by
    intro s hs
    have hcos_ne : Real.cos s ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩).ne'
    have ha : HasDerivAt (fun t : ℝ ↦ 2 * t / Real.pi) (2 / Real.pi) s :=
      (((hasDerivAt_id s).const_mul 2).div_const Real.pi).congr_deriv (by ring)
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t / Real.pi) (-2 / Real.pi) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub ha).congr_deriv (by ring)
    have hcub : HasDerivAt (fun t : ℝ ↦ -(8 * Real.pi / 3) * (1 - 2 * t / Real.pi) ^ 3)
        (16 * (1 - 2 * s / Real.pi) ^ 2) s := by
      refine ((h1.pow 3).const_mul (-(8 * Real.pi / 3))).congr_deriv ?_
      norm_num
      field_simp [Real.pi_ne_zero]
      ring
    have htan := Real.hasDerivAt_tan hcos_ne
    refine (hcub.mul htan).congr_deriv ?_
    dsimp only [secSqTerm, T]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_div_two_pos.le hU_cont
    hderiv (intervalIntegrable_secSqTerm.add hT_int)
  have hU0 : U 0 = 0 := by simp [U]
  have hUpi2 : U (Real.pi / 2) = 0 := by
    dsimp only [U]
    rw [show 1 - 2 * (Real.pi / 2) / Real.pi = 0 by field_simp [Real.pi_ne_zero]; ring]
    simp
  rw [hU0, hUpi2, sub_zero,
    intervalIntegral.integral_add intervalIntegrable_secSqTerm hT_int] at hftc
  have h_eq : ∫ s in (0 : ℝ)..(Real.pi / 2), secSqTerm s = -∫ s in (0 : ℝ)..(Real.pi / 2), T s :=
    eq_neg_of_add_eq_zero_left hftc
  rw [h_eq]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left T (Real.pi / 2) (a := 0) (b := Real.pi / 2)
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only [T]
  rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin, inv_div]
  have hlin : 1 - 2 * (Real.pi / 2 - s) / Real.pi = 2 * s / Real.pi := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hlin]
  ring

private lemma integral_cscSqTerm :
    ∫ s in (0 : ℝ)..(Real.pi / 2), cscSqTerm s =
      ∫ s in (0 : ℝ)..(Real.pi / 2),
        (32 / Real.pi) * (6 * s ^ 2 / Real.pi - 2 * s) * Real.cot s := by
  let U : ℝ → ℝ := fun s ↦ (32 / Real.pi) * s ^ 2 * (1 - 2 * s / Real.pi) * Real.cot s
  let T : ℝ → ℝ := fun s ↦ (32 / Real.pi) * (2 * s - 6 * s ^ 2 / Real.pi) * Real.cot s
  have hU_cont : ContinuousOn U (Set.Icc 0 (Real.pi / 2)) := by
    let U' : ℝ → ℝ :=
      fun s ↦ (32 / Real.pi) * s * (1 - 2 * s / Real.pi) * (Real.cos s / Real.sinc s)
    have hU'_cont : ContinuousOn U' (Set.Icc 0 (Real.pi / 2)) := by
      refine ContinuousOn.mul (by fun_prop) ?_
      exact ContinuousOn.div Real.continuous_cos.continuousOn Real.continuous_sinc.continuousOn
        fun s hs ↦ sinc_ne_zero_of_mem_Icc hs
    refine hU'_cont.congr fun s hs ↦ ?_
    by_cases hs0 : s = 0
    · subst hs0; simp [U, U']
    · have hsin_ne : Real.sin s ≠ 0 :=
        (Real.sin_pos_of_mem_Ioo ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),
          by linarith [hs.2, Real.pi_pos]⟩).ne'
      dsimp only [U, U']
      rw [Real.cot_eq_cos_div_sin, Real.sinc_of_ne_zero hs0]
      field_simp [hs0, hsin_ne]
  have hT_int : IntervalIntegrable T MeasureTheory.volume 0 (Real.pi / 2) := by
    have heq : T = fun s ↦ ((-(192 / Real.pi ^ 2)) * s ^ 2 + (64 / Real.pi) * s) * Real.cot s := by
      ext s
      dsimp only [T]
      ring
    rw [heq]
    exact intervalIntegrable_quad_mul_cot _ _
  have hderiv : ∀ s ∈ Set.Ioo 0 (Real.pi / 2), HasDerivAt U (cscSqTerm s + T s) s := by
    intro s hs
    have hsin_ne : Real.sin s ≠ 0 :=
      (Real.sin_pos_of_mem_Ioo ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩).ne'
    have hcot : HasDerivAt Real.cot (-(1 / Real.sin s ^ 2)) s := by
      rw [show Real.cot = fun t : ℝ ↦ Real.cos t / Real.sin t from funext Real.cot_eq_cos_div_sin]
      refine ((Real.hasDerivAt_cos s).div (Real.hasDerivAt_sin s) hsin_ne).congr_deriv ?_
      have hpyth := Real.sin_sq_add_cos_sq s
      field_simp [hsin_ne]
      nlinarith
    have hpoly : HasDerivAt (fun t : ℝ ↦ (32 / Real.pi) * t ^ 2 * (1 - 2 * t / Real.pi))
        ((32 / Real.pi) * (2 * s - 6 * s ^ 2 / Real.pi)) s := by
      have ha : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t / Real.pi) (2 / Real.pi) s :=
        (((hasDerivAt_id s).const_mul 2).div_const Real.pi).congr_deriv (by ring)
      have hb : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t / Real.pi) (-2 / Real.pi) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub h2).congr_deriv (by ring)
      refine ((ha.const_mul (32 / Real.pi)).mul hb).congr_deriv ?_
      ring
    refine (hpoly.mul hcot).congr_deriv ?_
    dsimp only [cscSqTerm, T]
    rw [Real.sinc_of_ne_zero hs.1.ne']
    field_simp [Real.pi_ne_zero, hs.1.ne', hsin_ne]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_div_two_pos.le hU_cont
    hderiv (intervalIntegrable_cscSqTerm.add hT_int)
  have hU0 : U 0 = 0 := by simp [U]
  have hUpi2 : U (Real.pi / 2) = 0 := by
    dsimp only [U]
    rw [show 1 - 2 * (Real.pi / 2) / Real.pi = 0 by field_simp [Real.pi_ne_zero]; ring]
    simp
  rw [hU0, hUpi2, sub_zero,
    intervalIntegral.integral_add intervalIntegrable_cscSqTerm hT_int] at hftc
  have h_eq : ∫ s in (0 : ℝ)..(Real.pi / 2), cscSqTerm s = -∫ s in (0 : ℝ)..(Real.pi / 2), T s :=
    eq_neg_of_add_eq_zero_left hftc
  rw [h_eq, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only [T]
  ring

/-- Interval integrability of `erdosReducedIntegrand` on `[0, π / 2]`. -/
theorem intervalIntegrable_erdosReducedIntegrand :
    IntervalIntegrable erdosReducedIntegrand MeasureTheory.volume 0 (Real.pi / 2) := by
  have hpoly_int : IntervalIntegrable polyPart MeasureTheory.volume 0 (Real.pi / 2) := by
    have hcont : Continuous polyPart := by
      unfold polyPart
      fun_prop
    exact hcont.intervalIntegrable _ _
  refine ((hpoly_int.add intervalIntegrable_secSqTerm).add intervalIntegrable_cscSqTerm).congr_uIoo
    ?_
  rw [Set.uIoo_of_le Real.pi_div_two_pos.le]
  intro s hs
  exact (erdosReducedIntegrand_eq_decomp hs).symm

/-- 1D cotangent integral reduction of `erdosIntegral.re`. -/
theorem erdosIntegral_re_eq_cot :
    erdosIntegral.re =
      (4 / 3) * Real.pi ^ 2 +
        (32 / Real.pi) *
          ∫ s in (0 : ℝ)..(Real.pi / 2), (4 * s ^ 2 / Real.pi - 2 * s) * Real.cot s := by
  rw [erdosIntegral_re_eq_reduced]
  have hpoly_int : IntervalIntegrable polyPart MeasureTheory.volume 0 (Real.pi / 2) := by
    have hcont : Continuous polyPart := by
      unfold polyPart
      fun_prop
    exact hcont.intervalIntegrable _ _
  have h_eq :
      ∫ s in (0 : ℝ)..(Real.pi / 2), erdosReducedIntegrand s =
        ∫ s in (0 : ℝ)..(Real.pi / 2), (polyPart s + secSqTerm s + cscSqTerm s) :=
    intervalIntegral.integral_congr_Ioo_of_le Real.pi_div_two_pos.le
      fun s hs ↦ erdosReducedIntegrand_eq_decomp hs
  rw [h_eq, intervalIntegral.integral_add (hpoly_int.add intervalIntegrable_secSqTerm)
      intervalIntegrable_cscSqTerm,
    intervalIntegral.integral_add hpoly_int intervalIntegrable_secSqTerm,
    integral_polyPart, integral_secSqTerm, integral_cscSqTerm]
  have h_cot_int1 :
      IntervalIntegrable (fun s ↦ (64 * s ^ 2 / Real.pi ^ 2) * Real.cot s)
        MeasureTheory.volume 0 (Real.pi / 2) := by
    have heq : (fun s : ℝ ↦ (64 * s ^ 2 / Real.pi ^ 2) * Real.cot s) =
        fun s ↦ ((64 / Real.pi ^ 2) * s ^ 2 + 0 * s) * Real.cot s := by
      ext s; ring
    rw [heq]
    exact intervalIntegrable_quad_mul_cot _ _
  have h_cot_int2 :
      IntervalIntegrable
        (fun s ↦ (32 / Real.pi) * (6 * s ^ 2 / Real.pi - 2 * s) * Real.cot s)
        MeasureTheory.volume 0 (Real.pi / 2) := by
    have heq : (fun s : ℝ ↦ (32 / Real.pi) * (6 * s ^ 2 / Real.pi - 2 * s) * Real.cot s) =
        fun s ↦ ((192 / Real.pi ^ 2) * s ^ 2 + (-(64 / Real.pi)) * s) * Real.cot s := by
      ext s; ring
    rw [heq]
    exact intervalIntegrable_quad_mul_cot _ _
  have h_neg :
      (-∫ s in (0 : ℝ)..(Real.pi / 2), (64 * s ^ 2 / Real.pi ^ 2) * Real.cot s) =
        ∫ s in (0 : ℝ)..(Real.pi / 2), (-fun s ↦ (64 * s ^ 2 / Real.pi ^ 2) * Real.cot s) s :=
    intervalIntegral.integral_neg.symm
  rw [add_assoc, h_neg, ← intervalIntegral.integral_add h_cot_int1.neg h_cot_int2]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only [Pi.neg_apply]
  field_simp [Real.pi_ne_zero]
  ring

end Papers.arxiv_2512_14251
