module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat, "Further
   Classes of Series Involving Central Binomial Coefficients", arXiv:2511.00109,
   https://arxiv.org/abs/2511.00109v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00109.Basic
public import Papers.arxiv_2511_00109.BellPolygamma
public import Papers.arxiv_2511_00109.TransformIntegrals
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Missing Odd Negative Integer Values in the Central Binomial Series

This module formalizes Section 3 of Karl Dilcher and Christophe Vignat,
*Further Classes of Series Involving Central Binomial Coefficients* (`arXiv:2511.00109v1`),
evaluating the punctured central binomial series $\sum_{k \ne m} \binom{2k}{k} / (4^k (2k - 2m))$
at the odd negative integer singularities $z = -2m - 1$ ($m \ge 0$) via L'Hospital's rule and
the digamma and half-integer Gamma evaluations. All theorems in this module hold under standard
Lean axioms.

## Main declarations

- **Digamma and half-integer Gamma identities**: `hasDerivAt_Gamma_mul_digamma`,
  `deriv_Gamma_eq_Gamma_mul_digamma`, `digamma_eq_deriv_Gamma_div_Gamma`,
  `real_digamma_nat_add_one`, `real_digamma_nat_add_one_half`,
  `digamma_eq_digamma_one_sub_sub_cot`, `digamma_neg_nat_add_one_half`,
  `digamma_one_half_sub_nat`, `Gamma_nat_add_one_half`, `Gamma_neg_nat_add_one_half`,
  `real_Gamma_neg_nat_add_one_half`.
- **Auxiliary factors `G`, `H`, `P` and Gamma shift**: `missingGammaShift`,
  `missingGammaShift_def`, `missingGammaShift_apply`, `missingGammaHalf`, `missingGammaHalf_def`,
  `missingGammaHalf_apply`, `oddLinearProd`, `oddLinearProd_def`, `oddLinearProd_apply`,
  `missingGammaShift_eval`, `hasDerivAt_missingGammaShift`, `deriv_missingGammaShift`,
  `missingGammaHalf_eval`, `hasDerivAt_missingGammaHalf`, `deriv_missingGammaHalf`,
  `oddLinearProd_eval`, `hasDerivAt_oddLinearProd_sum`, `hasDerivAt_oddLinearProd`,
  `deriv_oddLinearProd`, `gamma_mul_add_eq_div_oddLinearProd`.
- **Theorem 3.1 and specializations**: `tsum_punctured_eq_deriv_quotient`,
  `hasSum_centralBinom_punctured`, `tsum_centralBinom_punctured`,
  `hasSum_centralBinomHalf_punctured`, `tsum_centralBinomHalf_punctured`,
  `tsum_centralBinom_punctured_zero`, `hasSum_centralBinom_div_two_mul_succ`,
  `tsum_centralBinom_div_two_mul_succ`, `hasSum_centralBinomHalf_div_two_mul_succ`,
  `tsum_centralBinomHalf_div_two_mul_succ`, `tsum_centralBinom_punctured_one`,
  `tsum_centralBinom_punctured_two`, `tsum_centralBinom_punctured_three`.

## Source correspondence

From `further6.tex` (Section 3, `arXiv:2511.00109v1`):

- Eq. `(3.1)`: `hasSum_centralBinom_div_two_mul_succ`, `tsum_centralBinom_div_two_mul_succ`,
  `tsum_centralBinom_punctured_zero` (and normalized `hasSum_centralBinomHalf_div_two_mul_succ`,
  `tsum_centralBinomHalf_div_two_mul_succ`).
- `thm:3.1` / eq. `(3.3)`: `hasSum_centralBinom_punctured`, `tsum_centralBinom_punctured`,
  `hasSum_centralBinomHalf_punctured`, `tsum_centralBinomHalf_punctured`.
- Unnumbered examples after `thm:3.1` ($m = 1, 2, 3$): `tsum_centralBinom_punctured_one`,
  `tsum_centralBinom_punctured_two`, `tsum_centralBinom_punctured_three`.
- Eq. `(3.4)`: `hasDerivAt_Gamma_mul_digamma`, `deriv_Gamma_eq_Gamma_mul_digamma`,
  `digamma_eq_deriv_Gamma_div_Gamma`.
- Eq. `(3.5)`: `real_digamma_nat_add_one`, `real_digamma_nat_add_one_half` (building on
  `digamma_nat_add_one_half` in `BellPolygamma`).
- Eq. `(3.6)`–`(3.7)`: `digamma_eq_digamma_one_sub_sub_cot`, `digamma_neg_nat_add_one_half`,
  `digamma_one_half_sub_nat`.
- Eq. `(3.8)`: `gamma_mul_add_eq_div_oddLinearProd`, `tsum_punctured_eq_deriv_quotient`.
- Eq. `(3.9)`–`(3.10)`: `missingGammaShift_eval`, `hasDerivAt_missingGammaShift`,
  `deriv_missingGammaShift`.
- Eq. `(3.11)`–`(3.12)`: `Gamma_neg_nat_add_one_half`, `real_Gamma_neg_nat_add_one_half`,
  `missingGammaHalf_eval`, `hasDerivAt_missingGammaHalf`, `deriv_missingGammaHalf`.
- Eq. `(3.13)`–`(3.14)`: `oddLinearProd_eval`, `hasDerivAt_oddLinearProd_sum`,
  `hasDerivAt_oddLinearProd`, `deriv_oddLinearProd`.

## Formalization Notes

In `further6.tex` eq. `(3.2)`, the zeroth harmonic number is printed as $H_0 := 1$ rather than
$H_0 = 0$; here we use Mathlib's canonical `harmonic` (for which `harmonic 0 = 0`), matching
`(3.3)`, `(3.5)`, and `(3.14)` at $m = 0$.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators Nat Real

namespace Papers.arxiv_2511_00109

/-! ### Section 3: Digamma and Half-Integer Gamma Identities -/

/-- Derivative of `Complex.Gamma` in terms of `Complex.digamma` away from nonpositive integers. -/
theorem hasDerivAt_Gamma_mul_digamma {z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    HasDerivAt Complex.Gamma (Complex.Gamma z * Complex.digamma z) z := by
  have hdiff : DifferentiableAt ℂ Complex.Gamma z := Complex.differentiableAt_Gamma z hz
  have hne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz
  refine hdiff.hasDerivAt.congr_deriv ?_
  rw [Complex.digamma_def, _root_.logDeriv_apply, mul_div_cancel₀ _ hne]

/-- `deriv` form of `Γ'(z) = Γ(z) ψ(z)` away from nonpositive integers. -/
theorem deriv_Gamma_eq_Gamma_mul_digamma {z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    deriv Complex.Gamma z = Complex.Gamma z * Complex.digamma z :=
  (hasDerivAt_Gamma_mul_digamma hz).deriv

/-- Logarithmic-derivative characterization `ψ(z) = Γ'(z) / Γ(z)` away from nonpositive
integers. -/
theorem digamma_eq_deriv_Gamma_div_Gamma {z : ℂ} (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    Complex.digamma z = deriv Complex.Gamma z / Complex.Gamma z := by
  rw [deriv_Gamma_eq_Gamma_mul_digamma hz, mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero hz)]

/-- Real integer-argument digamma evaluation `ψ(m + 1) = H_m - γ`. -/
theorem real_digamma_nat_add_one (m : ℕ) :
    Real.digamma ((m : ℝ) + 1) = (harmonic m : ℝ) - Real.eulerMascheroniConstant := by
  have hc := Complex.digamma_nat_add_one m
  rw [show (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.digamma_ofReal] at hc
  have hre := congrArg Complex.re hc
  simpa using hre

/-- Real half-integer digamma evaluation `ψ(m + 1 / 2) = 2 H_{2m} - H_m - 2 log 2 - γ`. -/
theorem real_digamma_nat_add_one_half (m : ℕ) :
    Real.digamma ((m : ℝ) + 1 / 2) =
      2 * (harmonic (2 * m) : ℝ) - (harmonic m : ℝ) - 2 * Real.log 2 -
        Real.eulerMascheroniConstant := by
  have hc := digamma_nat_add_one_half m
  rw [show (m : ℂ) + 1 / 2 = (((m : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.digamma_ofReal] at hc
  have hre := congrArg Complex.re hc
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] at hre
  exact hre

/-- Reflection formula `ψ(z) = ψ(1 - z) - π cot(π z)` for `z ∉ ℤ`. -/
theorem digamma_eq_digamma_one_sub_sub_cot {z : ℂ} (hz : ∀ n : ℤ, z ≠ (n : ℂ)) :
    Complex.digamma z =
      Complex.digamma (1 - z) - (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) := by
  linear_combination -(Complex.digamma_one_sub hz)

private lemma neg_nat_add_one_half_ne_int (m : ℕ) (n : ℤ) :
    -(m : ℂ) + 1 / 2 ≠ (n : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re, Complex.div_ofNat_re,
    Complex.one_re, Complex.intCast_re] at hre
  have h2 : (2 * n + 2 * (m : ℤ) : ℝ) = 1 := by push_cast; linarith
  have hZ : 2 * n + 2 * (m : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- Negative half-integer digamma identity
`ψ(-m + 1 / 2) = 2 H_{2m} - H_m - 2 log 2 - γ` for all `m : ℕ`. -/
theorem digamma_neg_nat_add_one_half (m : ℕ) :
    Complex.digamma (-(m : ℂ) + 1 / 2) =
      2 * (harmonic (2 * m) : ℂ) - (harmonic m : ℂ) - 2 * (Real.log 2 : ℂ) -
        (Real.eulerMascheroniConstant : ℂ) := by
  rw [digamma_eq_digamma_one_sub_sub_cot (neg_nat_add_one_half_ne_int m)]
  have h1 : 1 - (-(m : ℂ) + 1 / 2) = (m : ℂ) + 1 / 2 := by ring
  have hcot : Complex.cot ((Real.pi : ℂ) * (-(m : ℂ) + 1 / 2)) = 0 := by
    rw [Complex.cot_eq_cos_div_sin,
      show (Real.pi : ℂ) * (-(m : ℂ) + 1 / 2) = -((m : ℂ) * Real.pi) + Real.pi / 2 by ring,
      Complex.cos_add_pi_div_two, Complex.sin_neg]
    have hsin : Complex.sin ((m : ℂ) * Real.pi) = 0 := by
      rw [show (m : ℂ) * Real.pi = (((m : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero]
    simp [hsin]
  rw [h1, hcot, mul_zero, sub_zero, digamma_nat_add_one_half]

/-- Symmetry `ψ(1 / 2 - m) = ψ(1 / 2 + m)` at half-integers. -/
theorem digamma_one_half_sub_nat (m : ℕ) :
    Complex.digamma (1 / 2 - (m : ℂ)) = Complex.digamma (1 / 2 + (m : ℂ)) := by
  rw [show (1 / 2 : ℂ) - (m : ℂ) = -(m : ℂ) + 1 / 2 by ring,
    show (1 / 2 : ℂ) + (m : ℂ) = (m : ℂ) + 1 / 2 by ring,
    digamma_neg_nat_add_one_half, digamma_nat_add_one_half]

/-- Complex half-integer Gamma evaluation `Γ(m + 1 / 2) = (2m)! √π / (4^m m!)`. -/
theorem Gamma_nat_add_one_half (m : ℕ) :
    Complex.Gamma ((m : ℂ) + 1 / 2) =
      ((2 * m).factorial : ℂ) * (Real.sqrt Real.pi : ℂ) / (4 ^ m * (m.factorial : ℂ)) := by
  have hr := congrArg Complex.ofReal (Real.Gamma_nat_add_half_eq_factorial m)
  rw [← Complex.Gamma_ofReal] at hr
  push_cast at hr
  exact hr

/-- Negative half-integer Gamma evaluation `Γ(-m + 1 / 2) = (-4)^m m! √π / (2m)!`. -/
theorem Gamma_neg_nat_add_one_half (m : ℕ) :
    Complex.Gamma (-(m : ℂ) + 1 / 2) =
      (-4 : ℂ) ^ m * (m.factorial : ℂ) * (Real.sqrt Real.pi : ℂ) / ((2 * m).factorial : ℂ) := by
  have hrefl := Complex.Gamma_mul_Gamma_one_sub (-(m : ℂ) + 1 / 2)
  have h1 : 1 - (-(m : ℂ) + 1 / 2) = (m : ℂ) + 1 / 2 := by ring
  have hsin : Complex.sin ((Real.pi : ℂ) * (-(m : ℂ) + 1 / 2)) = (-1 : ℂ) ^ m := by
    rw [show (Real.pi : ℂ) * (-(m : ℂ) + 1 / 2) = -((m : ℂ) * Real.pi) + Real.pi / 2 by ring,
      Complex.sin_add_pi_div_two, Complex.cos_neg,
      show (m : ℂ) * Real.pi = (((m : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
    push_cast
    rfl
  rw [h1, hsin, Gamma_nat_add_one_half] at hrefl
  have hfac2 : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hsq : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have h4 : (-4 : ℂ) ^ m = (-1 : ℂ) ^ m * (4 : ℂ) ^ m := by
    rw [← mul_pow]; norm_num
  have hne_rhs : ((2 * m).factorial : ℂ) * (Real.sqrt Real.pi : ℂ) /
      (4 ^ m * (m.factorial : ℂ)) ≠ 0 :=
    div_ne_zero (mul_ne_zero hfac2 hsqrt) (mul_ne_zero (pow_ne_zero m (by norm_num)) hfac)
  apply mul_right_cancel₀ hne_rhs
  rw [hrefl, h4]
  field_simp [hfac2, hfac, hsqrt, pow_ne_zero m (by norm_num : (-1 : ℂ) ≠ 0)]
  have hsq' : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by rw [sq, hsq]
  have hsign' : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [sq, hsign]
  rw [hsq', hsign']
  ring

/-- Real negative half-integer Gamma evaluation `Γ(-m + 1 / 2) = (-4)^m m! √π / (2m)!`. -/
theorem real_Gamma_neg_nat_add_one_half (m : ℕ) :
    Real.Gamma (-(m : ℝ) + 1 / 2) =
      (-4 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi / ((2 * m).factorial : ℝ) := by
  have hc := Gamma_neg_nat_add_one_half m
  rw [show -(m : ℂ) + 1 / 2 = ((-(m : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal] at hc
  have hre := congrArg Complex.re hc
  have hrhs : ((-4 : ℂ) ^ m * (m.factorial : ℂ) * (Real.sqrt Real.pi : ℂ) /
      ((2 * m).factorial : ℂ)) =
      (((-4 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt Real.pi /
        ((2 * m).factorial : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hrhs, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

/-! ### Section 3: Auxiliary Factors `G`, `H`, `P` and Punctured Odd-Negative-Integer Series -/

/-- Numerator Gamma factor `G(z) = Γ(m + 1 + (z + 1) / 2)` in the proof of Theorem 3.1. -/
def missingGammaShift (m : ℕ) (z : ℂ) : ℂ :=
  Complex.Gamma ((m : ℂ) + 1 + (z + 1) / 2)

/-- Unapplied unfolding of `missingGammaShift`. -/
theorem missingGammaShift_def (m : ℕ) :
    missingGammaShift m = fun z : ℂ ↦ Complex.Gamma ((m : ℂ) + 1 + (z + 1) / 2) := by
  rfl

/-- Pointwise evaluation of `missingGammaShift`. -/
@[simp, grind =]
theorem missingGammaShift_apply (m : ℕ) (z : ℂ) :
    missingGammaShift m z = Complex.Gamma ((m : ℂ) + 1 + (z + 1) / 2) := by
  rfl

/-- Denominator Gamma factor `H(z) = Γ((z + 2) / 2)` in the proof of Theorem 3.1. -/
def missingGammaHalf (z : ℂ) : ℂ :=
  Complex.Gamma ((z + 2) / 2)

/-- Unapplied unfolding of `missingGammaHalf`. -/
theorem missingGammaHalf_def :
    missingGammaHalf = fun z : ℂ ↦ Complex.Gamma ((z + 2) / 2) := by
  rfl

/-- Pointwise evaluation of `missingGammaHalf`. -/
@[simp, grind =]
theorem missingGammaHalf_apply (z : ℂ) :
    missingGammaHalf z = Complex.Gamma ((z + 2) / 2) := by
  rfl

/-- Finite odd-shift product `P(z) = (z + 1)(z + 3)⋯(z + 2m - 1)` in the proof of Theorem 3.1. -/
def oddLinearProd (m : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range m, (z + 2 * (j : ℂ) + 1)

/-- Unapplied unfolding of `oddLinearProd`. -/
theorem oddLinearProd_def (m : ℕ) :
    oddLinearProd m = fun z : ℂ ↦ ∏ j ∈ Finset.range m, (z + 2 * (j : ℂ) + 1) := by
  rfl

/-- Pointwise evaluation of `oddLinearProd`. -/
@[simp, grind =]
theorem oddLinearProd_apply (m : ℕ) (z : ℂ) :
    oddLinearProd m z = ∏ j ∈ Finset.range m, (z + 2 * (j : ℂ) + 1) := by
  rfl

/-- Evaluation `G(-2m - 1) = Γ(1) = 1`. -/
theorem missingGammaShift_eval (m : ℕ) :
    missingGammaShift m (-2 * (m : ℂ) - 1) = 1 := by
  rw [missingGammaShift_apply,
    show (m : ℂ) + 1 + (-2 * (m : ℂ) - 1 + 1) / 2 = 1 by ring, Complex.Gamma_one]

/-- Derivative `G'(-2m - 1) = -γ / 2`. -/
theorem hasDerivAt_missingGammaShift (m : ℕ) :
    HasDerivAt (missingGammaShift m) (-(Real.eulerMascheroniConstant : ℂ) / 2)
      (-2 * (m : ℂ) - 1) := by
  have hlin : HasDerivAt (fun z : ℂ ↦ (m : ℂ) + 1 + (z + 1) / 2) (1 / 2 : ℂ)
      (-2 * (m : ℂ) - 1) := by
    have hd := (((hasDerivAt_id (-2 * (m : ℂ) - 1)).add_const (1 : ℂ)).div_const (2 : ℂ))
    simpa [one_div] using hd.const_add ((m : ℂ) + 1)
  have hpt : (m : ℂ) + 1 + (-2 * (m : ℂ) - 1 + 1) / 2 = 1 := by ring
  have h1ne : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := fun n h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hG := (hpt ▸ hasDerivAt_Gamma_mul_digamma h1ne).comp (-2 * (m : ℂ) - 1) hlin
  refine (hG.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [hpt, Complex.Gamma_one, Complex.digamma_one]
  ring

/-- `deriv` form of `G'(-2m - 1) = -γ / 2`. -/
theorem deriv_missingGammaShift (m : ℕ) :
    deriv (missingGammaShift m) (-2 * (m : ℂ) - 1) = -(Real.eulerMascheroniConstant : ℂ) / 2 :=
  (hasDerivAt_missingGammaShift m).deriv

/-- Evaluation `H(-2m - 1) = Γ(-m + 1 / 2) = (-4)^m m! √π / (2m)!`. -/
theorem missingGammaHalf_eval (m : ℕ) :
    missingGammaHalf (-2 * (m : ℂ) - 1) =
      (-4 : ℂ) ^ m * (m.factorial : ℂ) * (Real.sqrt Real.pi : ℂ) / ((2 * m).factorial : ℂ) := by
  rw [missingGammaHalf_apply, show (-2 * (m : ℂ) - 1 + 2) / 2 = -(m : ℂ) + 1 / 2 by ring,
    Gamma_neg_nat_add_one_half]

/-- Derivative `H'(-2m - 1) = (1 / 2) Γ(-m + 1 / 2) ψ(-m + 1 / 2)` in closed form. -/
theorem hasDerivAt_missingGammaHalf (m : ℕ) :
    HasDerivAt missingGammaHalf
      ((-4 : ℂ) ^ m * (m.factorial : ℂ) * (Real.sqrt Real.pi : ℂ) /
          (2 * ((2 * m).factorial : ℂ)) *
        (2 * (harmonic (2 * m) : ℂ) - (harmonic m : ℂ) - 2 * (Real.log 2 : ℂ) -
          (Real.eulerMascheroniConstant : ℂ)))
      (-2 * (m : ℂ) - 1) := by
  have hlin : HasDerivAt (fun z : ℂ ↦ (z + 2) / 2) (1 / 2 : ℂ) (-2 * (m : ℂ) - 1) := by
    simpa [one_div] using ((hasDerivAt_id (-2 * (m : ℂ) - 1)).add_const (2 : ℂ)).div_const (2 : ℂ)
  have hpt : (-2 * (m : ℂ) - 1 + 2) / 2 = -(m : ℂ) + 1 / 2 := by ring
  have hne : ∀ n : ℕ, -(m : ℂ) + 1 / 2 ≠ -(n : ℂ) := fun n h ↦
    neg_nat_add_one_half_ne_int m (-(n : ℤ)) (by simpa using h)
  have hH := (hpt ▸ hasDerivAt_Gamma_mul_digamma hne).comp (-2 * (m : ℂ) - 1) hlin
  refine (hH.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [hpt, Gamma_neg_nat_add_one_half, digamma_neg_nat_add_one_half]
  ring

/-- `deriv` form of `H'(-2m - 1)`. -/
theorem deriv_missingGammaHalf (m : ℕ) :
    deriv missingGammaHalf (-2 * (m : ℂ) - 1) =
      (-4 : ℂ) ^ m * (m.factorial : ℂ) * (Real.sqrt Real.pi : ℂ) /
          (2 * ((2 * m).factorial : ℂ)) *
        (2 * (harmonic (2 * m) : ℂ) - (harmonic m : ℂ) - 2 * (Real.log 2 : ℂ) -
          (Real.eulerMascheroniConstant : ℂ)) :=
  (hasDerivAt_missingGammaHalf m).deriv

/-- Evaluation `P(-2m - 1) = (-2)^m m!`. -/
theorem oddLinearProd_eval (m : ℕ) :
    oddLinearProd m (-2 * (m : ℂ) - 1) = (-2 : ℂ) ^ m * (m.factorial : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [oddLinearProd_apply]
    have hrefl := Finset.prod_range_reflect
      (fun i : ℕ ↦ (-2 : ℂ) * ((i : ℂ) + 1)) (m + 1)
    have hcongr : (∏ j ∈ Finset.range (m + 1), (-2 * ((m + 1 : ℕ) : ℂ) - 1 + 2 * (j : ℂ) + 1)) =
        ∏ j ∈ Finset.range (m + 1), (-2 : ℂ) * (((m + 1 - 1 - j : ℕ) : ℂ) + 1) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m + 1 := Finset.mem_range.mp hj
      have hsub : ((m + 1 - 1 - j : ℕ) : ℂ) = (m : ℂ) - (j : ℂ) := by
        rw [Nat.add_sub_cancel, Nat.cast_sub (Nat.lt_succ_iff.mp hj_lt)]
      rw [hsub]
      push_cast
      ring
    rw [hcongr, hrefl, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    exact_mod_cast Finset.prod_range_add_one_eq_factorial (m + 1)

/-- Logarithmic-derivative formula `P'(z) = P(z) ∑_{j=0}^{m-1} 1 / (z + 2j + 1)` away from the
zeros of `P`. -/
theorem hasDerivAt_oddLinearProd_sum (m : ℕ) {z : ℂ}
    (hz : ∀ j ∈ Finset.range m, z + 2 * (j : ℂ) + 1 ≠ 0) :
    HasDerivAt (oddLinearProd m)
      (oddLinearProd m z * ∑ j ∈ Finset.range m, 1 / (z + 2 * (j : ℂ) + 1)) z := by
  induction m with
  | zero =>
    simpa [oddLinearProd_def] using hasDerivAt_const z (1 : ℂ)
  | succ m ih =>
    have hz_m : ∀ j ∈ Finset.range m, z + 2 * (j : ℂ) + 1 ≠ 0 := fun j hj ↦
      hz j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have hlast : z + 2 * (m : ℂ) + 1 ≠ 0 :=
      hz m (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have hlin : HasDerivAt (fun w : ℂ ↦ w + 2 * (m : ℂ) + 1) 1 z := by
      simpa using (hasDerivAt_id z).add_const (2 * (m : ℂ) + 1)
    have hprod := (ih hz_m).mul hlin
    refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · simp [oddLinearProd_apply, Finset.prod_range_succ, add_assoc]
    · rw [oddLinearProd_apply (m + 1), Finset.prod_range_succ, ← oddLinearProd_apply m,
        Finset.sum_range_succ, mul_add]
      have hterm : oddLinearProd m z * (z + 2 * (m : ℂ) + 1) * (1 / (z + 2 * (m : ℂ) + 1)) =
          oddLinearProd m z := by
        rw [mul_assoc, mul_one_div_cancel hlast, mul_one]
      rw [mul_add (oddLinearProd m z * (z + 2 * (m : ℂ) + 1)), hterm]
      ring

/-- Derivative evaluation `P'(-2m - 1) = (-2)^(m - 1) m! H_m`. -/
theorem hasDerivAt_oddLinearProd (m : ℕ) :
    HasDerivAt (oddLinearProd m)
      ((-2 : ℂ) ^ ((m : ℤ) - 1) * (m.factorial : ℂ) * (harmonic m : ℂ))
      (-2 * (m : ℂ) - 1) := by
  have hz : ∀ j ∈ Finset.range m, -2 * (m : ℂ) - 1 + 2 * (j : ℂ) + 1 ≠ 0 := fun j hj h ↦ by
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re,
      Complex.natCast_im, Complex.one_re, mul_zero, sub_zero, Complex.zero_re] at hr
    have hjm : (j : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hj_lt
    linarith
  refine (hasDerivAt_oddLinearProd_sum m hz).congr_deriv ?_
  rw [oddLinearProd_eval]
  have hrefl := Finset.sum_range_reflect
    (fun i : ℕ ↦ (-2 : ℂ)⁻¹ * (1 / ((i : ℂ) + 1))) m
  have hsum : (∑ j ∈ Finset.range m, 1 / (-2 * (m : ℂ) - 1 + 2 * (j : ℂ) + 1)) =
      (-2 : ℂ)⁻¹ * (harmonic m : ℂ) := by
    have hcongr : (∑ j ∈ Finset.range m, (1 : ℂ) / (-2 * (m : ℂ) - 1 + 2 * (j : ℂ) + 1)) =
        ∑ j ∈ Finset.range m, (-2 : ℂ)⁻¹ * (1 / (((m - 1 - j : ℕ) : ℂ) + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hden : -2 * (m : ℂ) - 1 + 2 * (j : ℂ) + 1 = (-2 : ℂ) * (((m - 1 - j : ℕ) : ℂ) + 1) := by
        have hnat : (m - 1 - j + 1) + j = m := by omega
        have hc : (((m - 1 - j + 1 + j : ℕ) : ℂ)) = m := by exact_mod_cast hnat
        push_cast at hc
        linear_combination 2 * hc
      rw [hden, ← one_div_mul_one_div, one_div (-2 : ℂ)]
    rw [hcongr, hrefl, ← Finset.mul_sum]
    congr 1
    push_cast [harmonic]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [one_div]
  rw [hsum, zpow_sub₀ (by norm_num : (-2 : ℂ) ≠ 0), zpow_natCast, zpow_one, div_eq_mul_inv]
  ring

/-- `deriv` form of `P'(-2m - 1) = (-2)^(m - 1) m! H_m`. -/
theorem deriv_oddLinearProd (m : ℕ) :
    deriv (oddLinearProd m) (-2 * (m : ℂ) - 1) =
      (-2 : ℂ) ^ ((m : ℤ) - 1) * (m.factorial : ℂ) * (harmonic m : ℂ) :=
  (hasDerivAt_oddLinearProd m).deriv

/-- Iterated Gamma shift identity
`Γ((z + 1) / 2) * (m + (z + 1) / 2) = 2^m G(z) / P(z)` away from negative odd integers. -/
theorem gamma_mul_add_eq_div_oddLinearProd (m : ℕ) {z : ℂ}
    (hz : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0) :
    Complex.Gamma ((z + 1) / 2) * ((m : ℂ) + (z + 1) / 2) =
      2 ^ m * missingGammaShift m z / oddLinearProd m z := by
  have hprod_ne : oddLinearProd m z ≠ 0 := by
    rw [oddLinearProd_apply]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    intro h
    exact hz j (by linear_combination h)
  have hstep : ∀ n : ℕ, Complex.Gamma ((n : ℂ) + (z + 1) / 2) =
      Complex.Gamma ((z + 1) / 2) * (oddLinearProd n z / 2 ^ n) := by
    intro n
    induction n with
    | zero => simp [oddLinearProd_apply]
    | succ n ih =>
      have hne_n : (n : ℂ) + (z + 1) / 2 ≠ 0 := by
        intro h
        exact hz n (by linear_combination 2 * h)
      rw [show ((n + 1 : ℕ) : ℂ) + (z + 1) / 2 = ((n : ℂ) + (z + 1) / 2) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ hne_n, ih, oddLinearProd_apply (n + 1), Finset.prod_range_succ,
        ← oddLinearProd_apply n, pow_succ]
      have h2 : (n : ℂ) + (z + 1) / 2 = (z + 2 * (n : ℂ) + 1) / 2 := by ring
      rw [h2]
      ring
  have htop : missingGammaShift m z =
      ((m : ℂ) + (z + 1) / 2) * Complex.Gamma ((m : ℂ) + (z + 1) / 2) := by
    rw [missingGammaShift_apply,
      show (m : ℂ) + 1 + (z + 1) / 2 = ((m : ℂ) + (z + 1) / 2) + 1 by ring,
      Complex.Gamma_add_one]
    intro h
    exact hz m (by linear_combination 2 * h)
  rw [htop, hstep m]
  field_simp [hprod_ne]

private lemma continuousAt_punctured_series (m : ℕ) :
    ContinuousAt
      (fun z : ℂ ↦ ∑' k : ℕ,
        if k = m then (0 : ℂ) else (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z))
      (-2 * (m : ℂ) - 1) := by
  let z₀ : ℂ := -2 * (m : ℂ) - 1
  let K : ℕ := max (m + 1) ⌈‖z₀‖ + 1⌉₊
  let tail : ℂ → ℂ := fun z ↦
    ∑' k : ℕ, (Real.centralBinomHalf (k + K) : ℂ) / (2 * ((k + K : ℕ) : ℂ) + 1 + z)
  let pref : ℂ → ℂ := fun z ↦
    ∑ k ∈ Finset.range K,
      if k = m then (0 : ℂ) else (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)
  have hden_ball : ∀ (k : ℕ) {z : ℂ}, z ∈ Metric.ball z₀ 1 →
      ((k + K : ℕ) : ℝ) + 1 ≤ ‖2 * ((k + K : ℕ) : ℂ) + 1 + z‖ := fun k z hz ↦ by
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have h1 := norm_sub_norm_le z z₀
    have hK : ‖z₀‖ + 1 ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right (m + 1) _)
    have hzn : ‖z‖ ≤ ((k + K : ℕ) : ℝ) :=
      (by linarith : ‖z‖ ≤ ‖z₀‖ + 1).trans (hK.trans (by exact_mod_cast Nat.le_add_left K k))
    have hnat : ‖2 * ((k + K : ℕ) : ℂ) + 1‖ = 2 * ((k + K : ℕ) : ℝ) + 1 := by
      have : (2 * ((k + K : ℕ) : ℂ) + 1 : ℂ) = (((2 * ((k + K : ℕ) : ℝ) + 1 : ℝ) : ℂ)) := by
        push_cast; ring
      rw [this, Complex.norm_of_nonneg (by positivity)]
    have htri := norm_sub_norm_le (2 * ((k + K : ℕ) : ℂ) + 1) (-z)
    rw [sub_neg_eq_add, norm_neg, hnat] at htri
    linarith
  have hnorm_bound : ∀ (k : ℕ) (z : ℂ), z ∈ Metric.ball z₀ 1 →
      ‖(Real.centralBinomHalf (k + K) : ℂ) / (2 * ((k + K : ℕ) : ℂ) + 1 + z)‖ ≤
        (((k + K : ℕ) : ℝ) + 1) ^ (-3 / 2 : ℝ) := fun k z hz ↦ by
    have hk1_pos : (0 : ℝ) < ((k + K : ℕ) : ℝ) + 1 := by positivity
    have hnum : ‖(Real.centralBinomHalf (k + K) : ℂ)‖ ≤ 1 / Real.sqrt (((k + K : ℕ) : ℝ) + 1) := by
      rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_centralBinomHalf]
      exact (Real.centralBinomHalf_le_inv_sqrt _).trans
        (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hk1_pos) (Real.sqrt_le_sqrt (by linarith)))
    rw [norm_div]
    calc ‖(Real.centralBinomHalf (k + K) : ℂ)‖ / ‖2 * ((k + K : ℕ) : ℂ) + 1 + z‖
        ≤ (1 / Real.sqrt (((k + K : ℕ) : ℝ) + 1)) / (((k + K : ℕ) : ℝ) + 1) :=
          div_le_div₀ (by positivity) hnum hk1_pos (hden_ball k hz)
      _ = (((k + K : ℕ) : ℝ) + 1) ^ (-3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, one_div, div_eq_mul_inv, ← Real.rpow_neg hk1_pos.le,
            ← Real.rpow_neg_one, ← Real.rpow_add hk1_pos]
          congr 1; ring
  have hsum_maj : Summable (fun k : ℕ ↦ (((k + K : ℕ) : ℝ) + 1) ^ (-3 / 2 : ℝ)) := by
    have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-3 / 2 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    exact ((summable_nat_add_iff (K + 1)).mpr hp).congr fun k ↦ by push_cast; ring_nf
  have htail_cont : ContinuousAt tail z₀ := by
    have htail_diff : DifferentiableOn ℂ tail (Metric.ball z₀ 1) := by
      refine Complex.differentiableOn_tsum_of_summable_norm hsum_maj ?_ Metric.isOpen_ball
        hnorm_bound
      intro k z hz
      have hne : 2 * ((k + K : ℕ) : ℂ) + 1 + z ≠ 0 :=
        norm_pos_iff.mp ((by positivity : (0 : ℝ) < ((k + K : ℕ) : ℝ) + 1).trans_le
          (hden_ball k hz))
      exact ((differentiableAt_const _).div
        ((differentiableAt_const _).add differentiableAt_id) hne).differentiableWithinAt
    exact (htail_diff.differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).continuousAt
  have hpref_cont : ContinuousAt pref z₀ := by
    refine ContinuousAt.congr (f := fun z ↦ ∑ k ∈ Finset.range K,
        if k = m then (0 : ℂ) else (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)) ?_
      (Eventually.of_forall fun _ ↦ rfl)
    refine tendsto_finsetSum (Finset.range K) fun k _ ↦ ?_
    by_cases hkm : k = m
    · simp only [hkm, ↓reduceIte]; exact continuousAt_const
    · simp only [hkm, ↓reduceIte]
      refine continuousAt_const.div (continuousAt_const.add continuousAt_id) fun h ↦ hkm ?_
      have hr := congrArg Complex.re h
      simp only [z₀, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
        Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im,
        Complex.one_re, mul_zero, sub_zero, Complex.zero_re] at hr
      have hR : (k : ℝ) = (m : ℝ) := by linarith
      exact Nat.cast_injective hR
  have heq : (fun z : ℂ ↦ ∑' k : ℕ,
      if k = m then (0 : ℂ) else (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)) =
      fun z ↦ pref z + tail z := by
    ext z
    have hs : Summable (fun k : ℕ ↦
        if k = m then (0 : ℂ) else (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)) := by
      refine Summable.of_norm_bounded (summable_centralBinomHalf_div_linear z).norm fun k ↦ ?_
      by_cases hkm : k = m
      · simp only [hkm, ↓reduceIte, norm_zero]; exact norm_nonneg _
      · simp [hkm]
    rw [← hs.sum_add_tsum_nat_add K]
    congr 1
    exact tsum_congr fun k ↦ by
      have hmK : m + 1 ≤ K := le_max_left _ _
      simp [show k + K ≠ m by omega, Nat.cast_add]
  rw [heq]
  exact hpref_cont.add htail_cont

private lemma factorial_two_mul_eq (m : ℕ) :
    ((2 * m).factorial : ℂ) = (Nat.centralBinom m : ℂ) * (m.factorial : ℂ) ^ 2 := by
  have hnat : Nat.centralBinom m * m.factorial * m.factorial = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m zero_lt_two)
    rwa [show 2 * m - m = m by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  have hc : (Nat.centralBinom m : ℂ) * (m.factorial : ℂ) * (m.factorial : ℂ) =
      ((2 * m).factorial : ℂ) := by exact_mod_cast hnat
  linear_combination -hc

private lemma missingGammaHalf_ne_zero (m : ℕ) : missingGammaHalf (-2 * (m : ℂ) - 1) ≠ 0 := by
  rw [missingGammaHalf_eval]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero m (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma oddLinearProd_ne_zero (m : ℕ) : oddLinearProd m (-2 * (m : ℂ) - 1) ≠ 0 := by
  rw [oddLinearProd_eval]
  exact mul_ne_zero (pow_ne_zero m (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

private lemma hasDerivAt_missingQuotient (m : ℕ) :
    HasDerivAt
      (fun z : ℂ ↦ 2 ^ m * (Real.sqrt Real.pi : ℂ) *
        (missingGammaShift m z / (missingGammaHalf z * oddLinearProd m z)))
      ((Nat.centralBinom m : ℂ) *
        ((Real.log 2 : ℂ) - (harmonic (2 * m) : ℂ) + (harmonic m : ℂ)) / 4 ^ m)
      (-2 * (m : ℂ) - 1) := by
  have hquot := ((hasDerivAt_missingGammaShift m).div
    ((hasDerivAt_missingGammaHalf m).mul (hasDerivAt_oddLinearProd m))
    (mul_ne_zero (missingGammaHalf_ne_zero m) (oddLinearProd_ne_zero m))).const_mul
    ((2 : ℂ) ^ m * (Real.sqrt Real.pi : ℂ))
  refine hquot.congr_deriv ?_
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hcb : (Nat.centralBinom m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero m)
  have h8 : (-4 : ℂ) ^ m * (-2 : ℂ) ^ m = (8 : ℂ) ^ m := by rw [← mul_pow]; norm_num
  have h8_split : (8 : ℂ) ^ m = (2 : ℂ) ^ m * (4 : ℂ) ^ m := by rw [← mul_pow]; norm_num
  have hzpow : (-2 : ℂ) ^ ((m : ℤ) - 1) = (-2 : ℂ) ^ m * (-1 / 2 : ℂ) := by
    rw [zpow_sub₀ (by norm_num : (-2 : ℂ) ≠ 0), zpow_natCast, zpow_one]; ring
  rw [Pi.mul_apply, missingGammaShift_eval, missingGammaHalf_eval, oddLinearProd_eval, hzpow,
    factorial_two_mul_eq m]
  have hHP_val : (-4 : ℂ) ^ m * (m.factorial : ℂ) * (Real.sqrt Real.pi : ℂ) /
        ((Nat.centralBinom m : ℂ) * (m.factorial : ℂ) ^ 2) *
      ((-2 : ℂ) ^ m * (m.factorial : ℂ)) =
      (8 : ℂ) ^ m * (Real.sqrt Real.pi : ℂ) / (Nat.centralBinom m : ℂ) := by
    field_simp [hfac, hcb]; rw [h8]
  rw [hHP_val]
  field_simp [hfac, hsqrt, hcb, pow_ne_zero m (by norm_num : (8 : ℂ) ≠ 0),
    pow_ne_zero m (by norm_num : (4 : ℂ) ≠ 0)]
  rw [h8, h8_split]; ring

private lemma missingQuotient_eval (m : ℕ) :
    (2 : ℂ) ^ m * (Real.sqrt Real.pi : ℂ) *
      (missingGammaShift m (-2 * (m : ℂ) - 1) /
        (missingGammaHalf (-2 * (m : ℂ) - 1) * oddLinearProd m (-2 * (m : ℂ) - 1))) =
      (Real.centralBinomHalf m : ℂ) := by
  rw [missingGammaShift_eval, missingGammaHalf_eval, oddLinearProd_eval, factorial_two_mul_eq,
    Real.centralBinomHalf_def]
  push_cast
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hcb : (Nat.centralBinom m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero m)
  have h8 : (-4 : ℂ) ^ m * (-2 : ℂ) ^ m = (2 : ℂ) ^ m * (4 : ℂ) ^ m := by
    rw [← mul_pow, ← mul_pow]; norm_num
  field_simp [hfac, hsqrt, hcb, pow_ne_zero m (by norm_num : (-4 : ℂ) ≠ 0),
    pow_ne_zero m (by norm_num : (-2 : ℂ) ≠ 0), pow_ne_zero m (by norm_num : (4 : ℂ) ≠ 0)]
  rw [h8]

/-- Derivative representation of the punctured odd-negative-integer series (`(3.8)`). -/
theorem tsum_punctured_eq_deriv_quotient (m : ℕ) :
    (∑' k : {k : ℕ // k ≠ m},
        (Nat.centralBinom k.1 : ℂ) / (4 ^ k.1 * (2 * (k.1 : ℂ) - 2 * (m : ℂ)))) =
      2 ^ m * (Real.sqrt Real.pi : ℂ) *
        deriv (fun z : ℂ ↦ missingGammaShift m z / (missingGammaHalf z * oddLinearProd m z))
          (-2 * (m : ℂ) - 1) := by
  let z₀ : ℂ := -2 * (m : ℂ) - 1
  let Q : ℂ → ℂ := fun z ↦ 2 ^ m * (Real.sqrt Real.pi : ℂ) *
    (missingGammaShift m z / (missingGammaHalf z * oddLinearProd m z))
  let S : ℂ → ℂ := fun z ↦ ∑' k : ℕ,
    if k = m then (0 : ℂ) else (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)
  have hS_lim : Tendsto S (𝓝[≠] z₀) (𝓝 (S z₀)) :=
    (continuousAt_punctured_series m).tendsto.mono_left nhdsWithin_le_nhds
  have hQ_deriv := hasDerivAt_missingQuotient m
  have heq_near : S =ᶠ[𝓝[≠] z₀] slope Q z₀ := by
    filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds z₀ one_pos) _] with z hz
    have hzne_odd : ∀ k : ℕ, 2 * (k : ℂ) + 1 + z ≠ 0 := fun k hk ↦ by
      rcases eq_or_ne k m with rfl | hkm
      · exact hz.2 (Set.mem_singleton_iff.mpr (by dsimp [z₀]; linear_combination hk))
      · have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz.1
        have hdiff : z - z₀ = 2 * ((m : ℂ) - (k : ℂ)) := by dsimp [z₀]; linear_combination hk
        rw [hdiff, norm_mul, Complex.norm_ofNat] at hdist
        have h1 : (1 : ℝ) ≤ ‖(m : ℂ) - (k : ℂ)‖ := by
          have hc : (m : ℂ) - (k : ℂ) = (((m : ℝ) - (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [hc, Complex.norm_real, Real.norm_eq_abs]
          have hZ : (1 : ℤ) ≤ |(m : ℤ) - (k : ℤ)| :=
            Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hkm.symm))
          exact_mod_cast hZ
        linarith
    have hsplit : (∑' k : ℕ, (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)) =
        (Real.centralBinomHalf m : ℂ) / (2 * (m : ℂ) + 1 + z) + S z := by
      have hs_ite : Summable (fun k : ℕ ↦
          if k = m then (0 : ℂ) else (Real.centralBinomHalf k : ℂ) / (2 * k + 1 + z)) := by
        refine Summable.of_norm_bounded (summable_centralBinomHalf_div_linear z).norm fun k ↦ ?_
        by_cases hkm : k = m
        · simp only [hkm, ↓reduceIte, norm_zero]; exact norm_nonneg _
        · simp [hkm]
      exact ((hasSum_ite_eq m _).add hs_ite.hasSum |>.congr_fun fun k ↦ by
        by_cases hkm : k = m <;> simp [hkm]).tsum_eq
    have hts := tsum_centralBinomHalf_div_linear hzne_odd
    rw [hsplit] at hts
    have hSz := eq_sub_of_add_eq' hts
    have hzz₀_ne : 2 * (m : ℂ) + 1 + z ≠ 0 := hzne_odd m
    have hG_rel := gamma_mul_add_eq_div_oddLinearProd m hzne_odd
    rw [show (m : ℂ) + (z + 1) / 2 = (2 * (m : ℂ) + 1 + z) / 2 by ring] at hG_rel
    have hGamma_eq : Complex.Gamma ((z + 1) / 2) =
        2 ^ (m + 1) * missingGammaShift m z / (oddLinearProd m z * (2 * (m : ℂ) + 1 + z)) := by
      have hprod_ne : oddLinearProd m z ≠ 0 := by
        rw [oddLinearProd_apply]
        exact Finset.prod_ne_zero_iff.mpr fun j _ h ↦ hzne_odd j (by linear_combination h)
      rw [pow_succ]
      field_simp [hprod_ne, hzz₀_ne] at hG_rel ⊢
      linear_combination hG_rel
    dsimp only [Q, z₀]
    rw [hSz, slope_def_field, missingQuotient_eval m,
      show z - (-2 * (m : ℂ) - 1) = 2 * (m : ℂ) + 1 + z by ring,
      hGamma_eq, ← missingGammaHalf_apply, pow_succ]
    field_simp [hzz₀_ne]
  have hS_val : S z₀ = deriv Q z₀ :=
    tendsto_nhds_unique hS_lim (hQ_deriv.tendsto_slope.congr' heq_near.symm) ▸ hQ_deriv.deriv.symm
  have hsub_eq : (∑' k : {k : ℕ // k ≠ m},
      (Nat.centralBinom k.1 : ℂ) / (4 ^ k.1 * (2 * (k.1 : ℂ) - 2 * (m : ℂ)))) = S z₀ := by
    have hsub := tsum_subtype {k : ℕ | k ≠ m}
      (fun k : ℕ ↦ (Nat.centralBinom k : ℂ) / (4 ^ k * (2 * (k : ℂ) - 2 * (m : ℂ))))
    change (∑' k : {k : ℕ // k ∈ {k : ℕ | k ≠ m}},
        (Nat.centralBinom k.1 : ℂ) / (4 ^ k.1 * (2 * (k.1 : ℂ) - 2 * (m : ℂ)))) = S z₀
    rw [hsub]
    refine tsum_congr fun k ↦ ?_
    by_cases hkm : k = m
    · simp [Set.indicator, hkm]
    · simp only [z₀, Set.indicator, Set.mem_ofPred_eq, ne_eq, hkm, not_false_eq_true, ↓reduceIte,
        centralBinomHalf_div_eq_complex]
      congr 2; ring
  rw [hsub_eq, hS_val]
  dsimp [Q]
  rw [deriv_const_mul]
  exact (hasDerivAt_missingGammaShift m).differentiableAt.div
    ((hasDerivAt_missingGammaHalf m).differentiableAt.mul
      (hasDerivAt_oddLinearProd m).differentiableAt)
    (mul_ne_zero (missingGammaHalf_ne_zero m) (oddLinearProd_ne_zero m))

/-- **Theorem 3.1** (`HasSum` form): for all `m : ℕ`,
`∑_{k ≠ m} (2k choose k) / (4^k (2k - 2m)) = (2m choose m) (log 2 - H_{2m} + H_m) / 4^m`. -/
theorem hasSum_centralBinom_punctured (m : ℕ) :
    HasSum
      (fun k : {k : ℕ // k ≠ m} ↦
        (Nat.centralBinom k.1 : ℝ) / (4 ^ k.1 * (2 * (k.1 : ℝ) - 2 * (m : ℝ))))
      ((Nat.centralBinom m : ℝ) *
        (Real.log 2 - (harmonic (2 * m) : ℝ) + (harmonic m : ℝ)) / 4 ^ m) := by
  have hs_sub : Summable
      (fun k : {k : ℕ // k ≠ m} ↦
        (Nat.centralBinom k.1 : ℂ) / (4 ^ k.1 * (2 * (k.1 : ℂ) - 2 * (m : ℂ)))) :=
    ((summable_centralBinom_div_four_pow_mul_linear
      (-2 * (m : ℂ) - 1)).comp_injective Subtype.val_injective).congr
      fun k ↦ by simp only [Function.comp_apply]; congr 2; ring
  have hts_c : (∑' k : {k : ℕ // k ≠ m},
      (Nat.centralBinom k.1 : ℂ) / (4 ^ k.1 * (2 * (k.1 : ℂ) - 2 * (m : ℂ)))) =
      (Nat.centralBinom m : ℂ) *
        ((Real.log 2 : ℂ) - (harmonic (2 * m) : ℂ) + (harmonic m : ℂ)) / 4 ^ m := by
    have hd := (hasDerivAt_missingQuotient m).deriv
    rw [deriv_const_mul] at hd
    · rw [tsum_punctured_eq_deriv_quotient, hd]
    · exact (hasDerivAt_missingGammaShift m).differentiableAt.div
        ((hasDerivAt_missingGammaHalf m).differentiableAt.mul
          (hasDerivAt_oddLinearProd m).differentiableAt)
        (mul_ne_zero (missingGammaHalf_ne_zero m) (oddLinearProd_ne_zero m))
  have hr := Complex.reCLM.hasSum (hts_c ▸ hs_sub.hasSum)
  refine (hr.congr_fun fun k ↦ ?_).trans_eq ?_
  · have hcast : (((Nat.centralBinom k.1 : ℝ) /
        (4 ^ k.1 * (2 * (k.1 : ℝ) - 2 * (m : ℝ))) : ℝ) : ℂ) =
        (Nat.centralBinom k.1 : ℂ) / (4 ^ k.1 * (2 * (k.1 : ℂ) - 2 * (m : ℂ))) := by push_cast; rfl
    rw [Complex.reCLM_apply, ← hcast, Complex.ofReal_re]
  · have hcast : (((Nat.centralBinom m : ℝ) *
        (Real.log 2 - (harmonic (2 * m) : ℝ) + (harmonic m : ℝ)) / 4 ^ m : ℝ) : ℂ) =
        (Nat.centralBinom m : ℂ) *
          ((Real.log 2 : ℂ) - (harmonic (2 * m) : ℂ) + (harmonic m : ℂ)) / 4 ^ m := by
      push_cast; rfl
    rw [Complex.reCLM_apply, ← hcast, Complex.ofReal_re]

/-- `tsum` form of Theorem 3.1 (`(3.3)`). -/
theorem tsum_centralBinom_punctured (m : ℕ) :
    (∑' k : {k : ℕ // k ≠ m},
        (Nat.centralBinom k.1 : ℝ) / (4 ^ k.1 * (2 * (k.1 : ℝ) - 2 * (m : ℝ)))) =
      (Nat.centralBinom m : ℝ) *
        (Real.log 2 - (harmonic (2 * m) : ℝ) + (harmonic m : ℝ)) / 4 ^ m :=
  (hasSum_centralBinom_punctured m).tsum_eq

/-- Normalized `Real.centralBinomHalf` `HasSum` form of Theorem 3.1. -/
theorem hasSum_centralBinomHalf_punctured (m : ℕ) :
    HasSum
      (fun k : {k : ℕ // k ≠ m} ↦ Real.centralBinomHalf k.1 / (2 * (k.1 : ℝ) - 2 * (m : ℝ)))
      (Real.centralBinomHalf m * (Real.log 2 - (harmonic (2 * m) : ℝ) + (harmonic m : ℝ))) := by
  refine ((hasSum_centralBinom_punctured m).congr_fun fun k ↦ ?_).trans_eq ?_
  · exact centralBinomHalf_div_eq_real k.1 _
  · rw [Real.centralBinomHalf_def, div_mul_eq_mul_div]

/-- Normalized `Real.centralBinomHalf` `tsum` form of Theorem 3.1. -/
theorem tsum_centralBinomHalf_punctured (m : ℕ) :
    (∑' k : {k : ℕ // k ≠ m}, Real.centralBinomHalf k.1 / (2 * (k.1 : ℝ) - 2 * (m : ℝ))) =
      Real.centralBinomHalf m * (Real.log 2 - (harmonic (2 * m) : ℝ) + (harmonic m : ℝ)) :=
  (hasSum_centralBinomHalf_punctured m).tsum_eq

/-- Case `m = 0` of Theorem 3.1: `∑_{k ≠ 0} (2k choose k) / (4^k (2k)) = log 2`. -/
theorem tsum_centralBinom_punctured_zero :
    (∑' k : {k : ℕ // k ≠ 0},
        (Nat.centralBinom k.1 : ℝ) / (4 ^ k.1 * (2 * (k.1 : ℝ) - 2 * ((0 : ℕ) : ℝ)))) =
      Real.log 2 := by
  rw [tsum_centralBinom_punctured 0]
  simp

/-- Classical series `∑_{k=0}^∞ (2(k+1) choose (k+1)) / (4^{k+1} * 2(k+1)) = log 2` (`(3.1)`). -/
theorem hasSum_centralBinom_div_two_mul_succ :
    HasSum
      (fun k : ℕ ↦ (Nat.centralBinom (k + 1) : ℝ) / (4 ^ (k + 1) * (2 * ((k + 1 : ℕ) : ℝ))))
      (Real.log 2) := by
  let e : ℕ ≃ {k : ℕ // k ≠ 0} :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_ne_zero k⟩
      invFun := fun k ↦ k.1 - 1
      left_inv := fun k ↦ rfl
      right_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr k.2)) }
  have h := e.hasSum_iff.mpr (hasSum_centralBinom_punctured 0)
  refine (h.congr_fun fun k ↦ ?_).trans_eq (by simp)
  simp [e]

/-- `tsum` form of `(3.1)`. -/
theorem tsum_centralBinom_div_two_mul_succ :
    (∑' k : ℕ, (Nat.centralBinom (k + 1) : ℝ) / (4 ^ (k + 1) * (2 * ((k + 1 : ℕ) : ℝ)))) =
      Real.log 2 :=
  hasSum_centralBinom_div_two_mul_succ.tsum_eq

/-- Normalized `Real.centralBinomHalf` companion of `(3.1)`. -/
theorem hasSum_centralBinomHalf_div_two_mul_succ :
    HasSum (fun k : ℕ ↦ Real.centralBinomHalf (k + 1) / (2 * ((k + 1 : ℕ) : ℝ))) (Real.log 2) :=
  hasSum_centralBinom_div_two_mul_succ.congr_fun fun k ↦ centralBinomHalf_div_eq_real (k + 1) _

/-- Normalized `tsum` companion of `(3.1)`. -/
theorem tsum_centralBinomHalf_div_two_mul_succ :
    (∑' k : ℕ, Real.centralBinomHalf (k + 1) / (2 * ((k + 1 : ℕ) : ℝ))) = Real.log 2 :=
  hasSum_centralBinomHalf_div_two_mul_succ.tsum_eq

/-- Case `m = 1` of Theorem 3.1:
`∑_{k ≠ 1} (2k choose k) / (4^k (2k - 2)) = log 2 / 2 - 1 / 4`. -/
theorem tsum_centralBinom_punctured_one :
    (∑' k : {k : ℕ // k ≠ 1},
        (Nat.centralBinom k.1 : ℝ) / (4 ^ k.1 * (2 * (k.1 : ℝ) - 2 * ((1 : ℕ) : ℝ)))) =
      Real.log 2 / 2 - 1 / 4 := by
  rw [tsum_centralBinom_punctured 1]
  have hh1 : harmonic 1 = 1 := by simp [harmonic_succ]
  have hh2 : harmonic 2 = 3 / 2 := by norm_num [harmonic_succ]
  have hcb : Nat.centralBinom 1 = 2 := by decide
  rw [Nat.mul_one, hh1, hh2, hcb]
  push_cast
  ring

/-- Case `m = 2` of Theorem 3.1:
`∑_{k ≠ 2} (2k choose k) / (4^k (2k - 4)) = 3 log 2 / 8 - 7 / 32`. -/
theorem tsum_centralBinom_punctured_two :
    (∑' k : {k : ℕ // k ≠ 2},
        (Nat.centralBinom k.1 : ℝ) / (4 ^ k.1 * (2 * (k.1 : ℝ) - 2 * ((2 : ℕ) : ℝ)))) =
      3 * Real.log 2 / 8 - 7 / 32 := by
  rw [tsum_centralBinom_punctured 2]
  have hh2 : harmonic 2 = 3 / 2 := by norm_num [harmonic_succ]
  have hh4 : harmonic 4 = 25 / 12 := by norm_num [harmonic_succ]
  have hcb : Nat.centralBinom 2 = 6 := by decide
  rw [show 2 * 2 = 4 from rfl, hh2, hh4, hcb]
  push_cast
  ring

/-- Case `m = 3` of Theorem 3.1:
`∑_{k ≠ 3} (2k choose k) / (4^k (2k - 6)) = 5 log 2 / 16 - 37 / 192`. -/
theorem tsum_centralBinom_punctured_three :
    (∑' k : {k : ℕ // k ≠ 3},
        (Nat.centralBinom k.1 : ℝ) / (4 ^ k.1 * (2 * (k.1 : ℝ) - 2 * ((3 : ℕ) : ℝ)))) =
      5 * Real.log 2 / 16 - 37 / 192 := by
  rw [tsum_centralBinom_punctured 3]
  have hh3 : harmonic 3 = 11 / 6 := by norm_num [harmonic_succ]
  have hh6 : harmonic 6 = 49 / 20 := by norm_num [harmonic_succ]
  have hcb : Nat.centralBinom 3 = 20 := by decide
  rw [show 2 * 3 = 6 from rfl, hh3, hh6, hcb]
  push_cast
  ring

end Papers.arxiv_2511_00109

end
