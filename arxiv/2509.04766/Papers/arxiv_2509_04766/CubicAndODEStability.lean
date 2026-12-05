module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Enrico Valdinoci,
   "Stability and Self-Organized Patterns in Coupled Ecohydrological--Fire Dynamics: A Model of
   Vegetation--Rainfall--Bushfire Interactions", arXiv:2509.04766 (v2),
   https://arxiv.org/abs/2509.04766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2509_04766.Model

import Mathlib.Topology.Order.IntermediateValue

/-!
# Cubic Routh--Hurwitz Criteria, Equilibrium Linear Stability, and Threshold Asymptotics

This module formalizes Appendix A and Section 2 (`\label{SEC:II}`, and the parameter-regime
asymptotics of `Υ(α)`) of Dipierro and Valdinoci
(`arXiv:2509.04766v2`):

1. **Cubic polynomial root criteria (Appendix A)**:
   - `vieta_cubic_coeffs_of_splits`, `vieta_routh_product_eq`, and `vieta_routh_product_complex_eq`:
     Vieta's formulas and the product identity `a₀ - a₁ * a₂ = (r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃)`
     (`\eqref{mag}`).
   - `cubic_routhHurwitz_iff`: for `a₀, a₁, a₂ > 0`, all complex roots of
     `z^3 + a₂ z^2 + a₁ z + a₀ = 0` satisfy `z.re < 0` if and only if `a₀ < a₁ * a₂`.
   - `cubic_purelyImaginary_root_iff`, `cubic_hopf_factorization`, and `cubic_hopf_root_iff`:
     existence of a nonzero purely imaginary root `i r` (`r ≠ 0`) if and only
     if `0 < a₁` and `a₁ * a₂ = a₀`, with factorization `(z + a₂) * (z - i √a₁) * (z + i √a₁)`
     and exact root set `{-a₂, i √a₁, -i √a₁}`.
   - `cubic_exists_re_pos_of_hopf_lt` and `cubic_neutral_of_hopf_eq`: instability (`∃ z, z.re > 0`)
     when `a₁ * a₂ < a₀` and marginal neutrality (`∀ z, z.re ≤ 0` with nonzero purely imaginary
     roots) when `a₁ * a₂ = a₀`.
2. **Linear stability of `E₀` and `E₁` (Section 2)**:
   - `charpoly_jacobian_E₀`, `eigenvalue_E₀_pos`, and `not_isHurwitzStable_jacobian_E₀`: explicit
     factorization of the characteristic polynomial of `J(E₀)`, strict positivity of the
     eigenvalue `γ ζ / ε > 0`, and instability of `E₀`.
   - `charCoeffA₂`, `charCoeffA₁`, `charCoeffA₀`, `charpoly_jacobian_E₁`, and `hurwitz_diff_E₁`:
     explicit positive coefficients of the characteristic polynomial of `J(E₁)`
     (`\eqref{0jdocwg-21rtghb:001}`) and the identity
     `a₁ * a₂ - a₀ = δ * ζ * v_⋆ * w_⋆ * Υ` (`\eqref{0jdocwg-21rtghb:002}`).
   - `theorem_STAL`: complete linear stability classification of `E₀` and `E₁`
     governed by the sign of `Υ`.
3. **Asymptotic limits and sign change of `Υ(α)`**:
   - `upsilonOfAlpha`, `tendsto_upsilonOfAlpha_atTop`, `tendsto_upsilonOfAlpha_nhdsGT_zero`, and
     `exists_upsilon_pos_neg_zero`: limits `Υ(α) → ε - β γ / ε` as `α → +∞` and `Υ(α) → +∞` as
     `α → 0⁺`, together with existence of parameter regimes where `Υ > 0`, `Υ < 0`, and `Υ = 0`
     whenever `ε^2 < β γ`.

## Main declarations

* `vieta_routh_product_eq`, `cubic_routhHurwitz_iff`, `cubic_purelyImaginary_root_iff`,
  `cubic_hopf_factorization`, `cubic_hopf_root_iff`, `cubic_exists_re_pos_of_hopf_lt`,
  `cubic_neutral_of_hopf_eq`.
* `ModelParams.charpoly_jacobian_E₀`, `ModelParams.eigenvalue_E₀_pos`,
  `ModelParams.not_isHurwitzStable_jacobian_E₀`.
* `ModelParams.charCoeffA₂`, `ModelParams.charCoeffA₁`, `ModelParams.charCoeffA₀`,
  `ModelParams.charpoly_jacobian_E₁`, `ModelParams.hurwitz_diff_E₁`, `ModelParams.theorem_STAL`,
  `ModelParams.linearized_ODE_exp_decay_of_upsilon_pos`,
  `ModelParams.linearized_ODE_tendsto_zero_of_upsilon_pos`.
* `upsilonOfAlpha`, `tendsto_upsilonOfAlpha_atTop`, `tendsto_upsilonOfAlpha_nhdsGT_zero`,
  `exists_upsilon_pos_neg_zero`, `exists_modelParams_upsilon_pos_neg_zero`,
  `exists_theorem_STAL_witnesses`.

## Source correspondence

- Source file: `FTuring-250804.tex` (`arXiv:2509.04766v2`).
- Section 2: Theorem `\label{STAL}` and equations
  `\eqref{0jdocwg-21rtghb:001}`–`\eqref{0jdocwg-21rtghb:002}`.
- Appendix A: Lemmas `\label{LE:A}` and `\label{LEMMA2}` and equation
  `\eqref{mag}`.
-/

@[expose] public section

open Filter Matrix Polynomial Topology

namespace Papers.arxiv_2509_04766

/-! ### 1. Cubic Polynomials and Root Location Criteria (Appendix A) -/

/-- Vieta's formulas for a split monic cubic polynomial over an arbitrary commutative ring `R`:
if `(X - C r₁) * (X - C r₂) * (X - C r₃) = X^3 + C a₂ * X^2 + C a₁ * X + C a₀`, then
`a₂ = -(r₁ + r₂ + r₃)`, `a₁ = r₁ * r₂ + r₁ * r₃ + r₂ * r₃`, and `a₀ = -(r₁ * r₂ * r₃)`. -/
theorem vieta_cubic_coeffs_of_splits {R : Type*} [CommRing R] {a₀ a₁ a₂ r₁ r₂ r₃ : R}
    (hfac : (X - C r₁) * (X - C r₂) * (X - C r₃) =
      X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) :
    a₂ = -(r₁ + r₂ + r₃) ∧
    a₁ = r₁ * r₂ + r₁ * r₃ + r₂ * r₃ ∧
    a₀ = -(r₁ * r₂ * r₃) := by
  have hexp :
      (X - C r₁) * (X - C r₂) * (X - C r₃) =
        X ^ 3 + C (-(r₁ + r₂ + r₃)) * X ^ 2 +
          C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * X + C (-(r₁ * r₂ * r₃)) := by
    simp only [map_neg, map_add, map_mul]
    ring
  rw [hexp] at hfac
  have hc0 := congrArg (fun P : R[X] ↦ P.coeff 0) hfac
  have hc1 := congrArg (fun P : R[X] ↦ P.coeff 1) hfac
  have hc2 := congrArg (fun P : R[X] ↦ P.coeff 2) hfac
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc0 hc1 hc2
  norm_num at hc0 hc1 hc2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -hc2
  · linear_combination -hc1
  · linear_combination -hc0

/-- Algebraic Vieta product identity (`\eqref{mag}`): whenever a monic cubic splits as
`(X - C r₁) * (X - C r₂) * (X - C r₃) = X^3 + C a₂ * X^2 + C a₁ * X + C a₀`,
`a₀ - a₁ * a₂ = (r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃)`. -/
theorem vieta_routh_product_eq {R : Type*} [CommRing R] {a₀ a₁ a₂ r₁ r₂ r₃ : R}
    (hfac : (X - C r₁) * (X - C r₂) * (X - C r₃) =
      X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) :
    a₀ - a₁ * a₂ = (r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃) := by
  obtain ⟨ha₂, ha₁, ha₀⟩ := vieta_cubic_coeffs_of_splits hfac
  rw [ha₂, ha₁, ha₀]
  ring

/-- Complex specialization of the Vieta product identity (`\eqref{mag}`) for a real cubic
`X^3 + C a₂ * X^2 + C a₁ * X + C a₀` splitting over `ℂ`. -/
theorem vieta_routh_product_complex_eq {a₀ a₁ a₂ : ℝ} {r₁ r₂ r₃ : ℂ}
    (hfac : (X - C r₁) * (X - C r₂) * (X - C r₃) =
      X ^ 3 + C (a₂ : ℂ) * X ^ 2 + C (a₁ : ℂ) * X + C (a₀ : ℂ)) :
    (a₀ : ℂ) - (a₁ : ℂ) * (a₂ : ℂ) = (r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃) :=
  vieta_routh_product_eq hfac

/-- **Cubic Routh--Hurwitz criterion**: for positive real coefficients
`a₀, a₁, a₂ > 0`, every complex root `z` of `z^3 + a₂ z^2 + a₁ z + a₀ = 0` has strictly negative
real part if and only if `a₀ < a₁ * a₂`. -/
theorem cubic_routhHurwitz_iff {a₀ a₁ a₂ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    (∀ z : ℂ, z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → z.re < 0) ↔
      a₀ < a₁ * a₂ := by
  rw [Polynomial.forall_re_neg_of_cubic_iff a₂ a₁ a₀]
  exact ⟨fun ⟨_, _, _, h⟩ ↦ by linarith, fun h ↦ ⟨ha₂, ha₁, ha₀, by linarith⟩⟩

private lemma cubic_purelyImaginary_eval_eq (a₀ a₁ a₂ r : ℝ) :
    ((r : ℂ) * Complex.I) ^ 3 + (a₂ : ℂ) * ((r : ℂ) * Complex.I) ^ 2 +
      (a₁ : ℂ) * ((r : ℂ) * Complex.I) + (a₀ : ℂ) =
      ((a₀ - a₂ * r ^ 2 : ℝ) : ℂ) + ((r * (a₁ - r ^ 2) : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;>
    simp [pow_three, sq, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;>
    ring

/-- **Purely imaginary roots of a real cubic (`\label{LEMMA2}`, part 1)**: for `a₀, a₁, a₂ : ℝ`,
the cubic `z^3 + a₂ z^2 + a₁ z + a₀ = 0` has a nonzero purely imaginary root `z = r * I` (`r ≠ 0`)
if and only if `0 < a₁` and `a₁ * a₂ = a₀`. -/
theorem cubic_purelyImaginary_root_iff (a₀ a₁ a₂ : ℝ) :
    (∃ r : ℝ, r ≠ 0 ∧
      ((r : ℂ) * Complex.I) ^ 3 + (a₂ : ℂ) * ((r : ℂ) * Complex.I) ^ 2 +
        (a₁ : ℂ) * ((r : ℂ) * Complex.I) + (a₀ : ℂ) = 0) ↔
      0 < a₁ ∧ a₁ * a₂ = a₀ := by
  constructor
  · rintro ⟨r, hr0, hz⟩
    rw [cubic_purelyImaginary_eval_eq] at hz
    have hre : a₀ - a₂ * r ^ 2 = 0 := by
      have := congrArg Complex.re hz
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.zero_re, mul_zero, mul_one, sub_zero,
        add_zero] using this
    have him : r * (a₁ - r ^ 2) = 0 := by
      have := congrArg Complex.im hz
      simpa only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.zero_im, mul_one, mul_zero, zero_add,
        add_zero] using this
    have ha₁_eq : a₁ = r ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp him).resolve_left hr0)
    have ha₁_pos : 0 < a₁ := by
      rw [ha₁_eq]
      exact sq_pos_of_ne_zero hr0
    refine ⟨ha₁_pos, ?_⟩
    rw [ha₁_eq]
    linarith
  · rintro ⟨ha₁_pos, hhopf⟩
    refine ⟨Real.sqrt a₁, (Real.sqrt_pos.mpr ha₁_pos).ne', ?_⟩
    rw [cubic_purelyImaginary_eval_eq, Real.sq_sqrt ha₁_pos.le]
    have hre : a₀ - a₂ * a₁ = 0 := by linear_combination -hhopf
    have him : Real.sqrt a₁ * (a₁ - a₁) = 0 := by ring
    rw [hre, him]
    simp

/-- **Hopf-boundary cubic factorization (`\label{LEMMA2}`, part 2)**: when `0 ≤ a₁` and
`a₁ * a₂ = a₀`, the cubic `z^3 + a₂ z^2 + a₁ z + a₀` factors over `ℂ` as
`(z + a₂) * (z - I * √a₁) * (z + I * √a₁)`. -/
theorem cubic_hopf_factorization {a₀ a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (hhopf : a₁ * a₂ = a₀) (z : ℂ) :
    z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) =
      (z + (a₂ : ℂ)) * (z - Complex.I * (Real.sqrt a₁ : ℂ)) *
        (z + Complex.I * (Real.sqrt a₁ : ℂ)) := by
  have hsqrt : ((Real.sqrt a₁ : ℂ)) ^ 2 = (a₁ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ha₁]
  have h0 : (a₀ : ℂ) = (a₁ : ℂ) * (a₂ : ℂ) := by
    rw [← hhopf, Complex.ofReal_mul]
  rw [h0]
  calc
    z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₁ : ℂ) * (a₂ : ℂ)
        = (z + (a₂ : ℂ)) * (z ^ 2 + (a₁ : ℂ)) := by ring
    _ = (z + (a₂ : ℂ)) * (z ^ 2 - Complex.I ^ 2 * (Real.sqrt a₁ : ℂ) ^ 2) := by
        rw [Complex.I_sq, hsqrt]; ring
    _ = (z + (a₂ : ℂ)) * (z - Complex.I * (Real.sqrt a₁ : ℂ)) *
          (z + Complex.I * (Real.sqrt a₁ : ℂ)) := by ring

/-- **Exact roots on the Hopf boundary (`\label{LEMMA2}`, part 3)**: when `0 ≤ a₁` and
`a₁ * a₂ = a₀`, the complex roots of `z^3 + a₂ z^2 + a₁ z + a₀ = 0` are precisely `-a₂`,
`I * √a₁`, and `-I * √a₁`. -/
theorem cubic_hopf_root_iff {a₀ a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (hhopf : a₁ * a₂ = a₀) (z : ℂ) :
    z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 ↔
      z = -(a₂ : ℂ) ∨ z = Complex.I * (Real.sqrt a₁ : ℂ) ∨
        z = -(Complex.I * (Real.sqrt a₁ : ℂ)) := by
  rw [cubic_hopf_factorization ha₁ hhopf z, mul_eq_zero, mul_eq_zero,
    add_eq_zero_iff_eq_neg, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

private lemma exists_quadratic_root_re_pos_of_coeff_neg {p q : ℝ} (hp : p < 0) :
    ∃ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 ∧ 0 < z.re := by
  by_cases hdisc : 0 ≤ p ^ 2 - 4 * q
  · let x : ℝ := (-p + Real.sqrt (p ^ 2 - 4 * q)) / 2
    refine ⟨(x : ℂ), ?_, ?_⟩
    · have hreal : x ^ 2 + p * x + q = 0 := by
        have hsq : Real.sqrt (p ^ 2 - 4 * q) ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hdisc
        dsimp [x]
        linear_combination (1 / 4 : ℝ) * hsq
      exact_mod_cast hreal
    · rw [Complex.ofReal_re]
      have hsqrt : 0 ≤ Real.sqrt (p ^ 2 - 4 * q) := Real.sqrt_nonneg _
      dsimp [x]
      linarith
  · push Not at hdisc
    let y : ℝ := Real.sqrt (4 * q - p ^ 2) / 2
    let z : ℂ := ⟨-p / 2, y⟩
    have hy_sq : y ^ 2 = q - p ^ 2 / 4 := by
      have hsq : Real.sqrt (4 * q - p ^ 2) ^ 2 = 4 * q - p ^ 2 := Real.sq_sqrt (by linarith)
      dsimp [y]
      linear_combination (1 / 4 : ℝ) * hsq
    refine ⟨z, ?_, ?_⟩
    · apply Complex.ext
      · simp only [z, sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re]
        linear_combination -hy_sq
      · simp only [z, sq, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_im, zero_mul, add_zero]
        ring
    · simp only [z]
      linarith

/-- **Cubic instability when `a₁ * a₂ < a₀`**: for positive real coefficients `a₀, a₁, a₂ > 0`,
if `a₁ * a₂ < a₀`, then `z^3 + a₂ z^2 + a₁ z + a₀ = 0` admits at least one complex root `z` with
strictly positive real part `0 < z.re`. -/
theorem cubic_exists_re_pos_of_hopf_lt {a₀ a₁ a₂ : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hlt : a₁ * a₂ < a₀) :
    ∃ z : ℂ, z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 ∧ 0 < z.re := by
  obtain ⟨r, hr⟩ := Polynomial.exists_real_root_of_cubic a₂ a₁ a₀
  have hr_neg : r < 0 := by
    by_contra h
    push Not at h
    have hpos : 0 < r ^ 3 + a₂ * r ^ 2 + a₁ * r + a₀ := by positivity
    linarith
  set s : ℝ := -r
  set p : ℝ := a₂ + r
  set q : ℝ := a₁ + r * (a₂ + r)
  have hs_pos : 0 < s := neg_pos.mpr hr_neg
  have ha₂_eq : a₂ = s + p := by dsimp [s, p]; ring
  have ha₁_eq : a₁ = q + s * p := by dsimp [s, p, q]; ring
  have ha₀_eq : a₀ = s * q := by dsimp [s, q]; linear_combination hr
  have hrouth : a₁ * a₂ - a₀ = p * (s ^ 2 + a₁) := by
    rw [ha₂_eq, ha₁_eq, ha₀_eq]; ring
  have hs2_pos : 0 < s ^ 2 + a₁ := by nlinarith [sq_nonneg s]
  have hp_neg : p < 0 := by nlinarith [hrouth]
  obtain ⟨z, hz_quad, hz_re⟩ := exists_quadratic_root_re_pos_of_coeff_neg (q := q) hp_neg
  have hrC : (r : ℂ) ^ 3 + (a₂ : ℂ) * (r : ℂ) ^ 2 + (a₁ : ℂ) * (r : ℂ) + (a₀ : ℂ) = 0 := by
    exact_mod_cast hr
  have hfac := Polynomial.cubic_factor_of_root hrC z
  refine ⟨z, ?_, hz_re⟩
  rw [hfac]
  have hpC : (a₂ : ℂ) + (r : ℂ) = (p : ℂ) := by
    dsimp [p]; push_cast; rfl
  have hqC : (a₁ : ℂ) + (r : ℂ) * (p : ℂ) = (q : ℂ) := by
    rw [← hpC]; dsimp [q]; push_cast; rfl
  rw [hpC, hqC, hz_quad, mul_zero]

/-- **Cubic marginal neutrality when `a₁ * a₂ = a₀`**: for `a₁, a₂ > 0` with `a₁ * a₂ = a₀`, every
complex root `z` of `z^3 + a₂ z^2 + a₁ z + a₀ = 0` satisfies `z.re ≤ 0`, there exists a positive
frequency `r > 0` with purely imaginary root `r * I`, and strict Hurwitz stability fails. -/
theorem cubic_neutral_of_hopf_eq {a₀ a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hhopf : a₁ * a₂ = a₀) :
    (∀ z : ℂ, z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → z.re ≤ 0) ∧
      (∃ r : ℝ, 0 < r ∧
        ((r : ℂ) * Complex.I) ^ 3 + (a₂ : ℂ) * ((r : ℂ) * Complex.I) ^ 2 +
          (a₁ : ℂ) * ((r : ℂ) * Complex.I) + (a₀ : ℂ) = 0) ∧
      ¬ (∀ z : ℂ, z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 → z.re < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rcases (cubic_hopf_root_iff ha₁.le hhopf z).mp hz with rfl | rfl | rfl
    · simp only [Complex.neg_re, Complex.ofReal_re]
      linarith
    · simp
    · simp
  · refine ⟨Real.sqrt a₁, Real.sqrt_pos.mpr ha₁, ?_⟩
    rw [cubic_hopf_root_iff ha₁.le hhopf]
    right; left
    ring
  · intro hall
    have hroot : (Complex.I * (Real.sqrt a₁ : ℂ)) ^ 3 +
        (a₂ : ℂ) * (Complex.I * (Real.sqrt a₁ : ℂ)) ^ 2 +
        (a₁ : ℂ) * (Complex.I * (Real.sqrt a₁ : ℂ)) + (a₀ : ℂ) = 0 := by
      rw [cubic_hopf_root_iff ha₁.le hhopf]
      right; left; rfl
    have hlt := hall _ hroot
    simp at hlt

/-! ### 2. Linear Stability of `E₀` and `E₁` (Section 2, Theorem `\label{STAL}`) -/

namespace ModelParams

/-- Characteristic polynomial of `J(E₀)` (Section 2):
`det(X I - J(E₀)) = (X + β γ / ε) * (X - γ ζ / ε) * (X + ε)`. -/
theorem charpoly_jacobian_E₀ (p : ModelParams) :
    p.jacobian_E₀.charpoly =
      (X + C (p.β * p.γ / p.ε)) * (X - C (p.γ * p.ζ / p.ε)) * (X + C p.ε) := by
  have htr : p.jacobian_E₀.trace = -(p.β * p.γ / p.ε - p.γ * p.ζ / p.ε + p.ε) := by
    rw [p.jacobian_E₀_eq, Matrix.trace_fin_three]
    simp only [Matrix.of_apply]
    ring
  have hm2 :
      (p.jacobian_E₀ 0 0 * p.jacobian_E₀ 1 1 - p.jacobian_E₀ 0 1 * p.jacobian_E₀ 1 0) +
        (p.jacobian_E₀ 0 0 * p.jacobian_E₀ 2 2 - p.jacobian_E₀ 0 2 * p.jacobian_E₀ 2 0) +
        (p.jacobian_E₀ 1 1 * p.jacobian_E₀ 2 2 - p.jacobian_E₀ 1 2 * p.jacobian_E₀ 2 1) =
        (p.β * p.γ / p.ε) * (-(p.γ * p.ζ / p.ε)) + (p.β * p.γ / p.ε) * p.ε +
          (-(p.γ * p.ζ / p.ε)) * p.ε := by
    rw [p.jacobian_E₀_eq]
    simp only [Matrix.of_apply]
    ring
  have hdet : p.jacobian_E₀.det = -((p.β * p.γ / p.ε) * (-(p.γ * p.ζ / p.ε)) * p.ε) := by
    rw [p.jacobian_E₀_eq, Matrix.det_fin_three]
    simp only [Matrix.of_apply]
    ring
  rw [Matrix.charpoly_fin_three_eq, htr, hm2, hdet]
  simp only [map_add, map_sub, map_mul, map_neg]
  ring

/-- The Jacobian `J(E₀)` has the strictly positive real eigenvalue `γ ζ / ε > 0`. -/
theorem eigenvalue_E₀_pos (p : ModelParams) :
    0 < p.γ * p.ζ / p.ε ∧
      aeval ((p.γ * p.ζ / p.ε : ℝ) : ℂ) p.jacobian_E₀.charpoly = 0 := by
  refine ⟨div_pos (mul_pos p.hγ p.hζ) p.hε, ?_⟩
  rw [p.charpoly_jacobian_E₀]
  simp only [map_mul, map_add, map_sub, aeval_X, aeval_C]
  change (((p.γ * p.ζ / p.ε : ℝ) : ℂ) + ((p.β * p.γ / p.ε : ℝ) : ℂ)) *
      (((p.γ * p.ζ / p.ε : ℝ) : ℂ) - ((p.γ * p.ζ / p.ε : ℝ) : ℂ)) *
      (((p.γ * p.ζ / p.ε : ℝ) : ℂ) + (p.ε : ℂ)) = 0
  ring

/-- The trivial equilibrium `E₀` is linearly unstable (`¬ p.jacobian_E₀.IsHurwitzStable`). -/
theorem not_isHurwitzStable_jacobian_E₀ (p : ModelParams) :
    ¬ p.jacobian_E₀.IsHurwitzStable := by
  intro hstab
  obtain ⟨hpos, hroot⟩ := p.eigenvalue_E₀_pos
  have hre := Matrix.isHurwitzStable_iff.mp hstab _ hroot
  rw [Complex.ofReal_re] at hre
  linarith

/-- Quadratic-term coefficient `a₂ = δ v_⋆ + ε` of the characteristic polynomial of `J(E₁)`
(`\eqref{0jdocwg-21rtghb:001}`). -/
noncomputable def charCoeffA₂ (p : ModelParams) : ℝ :=
  p.δ * p.vStar + p.ε

/-- Definitional unfolding of `ModelParams.charCoeffA₂`. -/
theorem charCoeffA₂_def (p : ModelParams) :
    p.charCoeffA₂ = p.δ * p.vStar + p.ε :=
  rfl

/-- Linear-term coefficient `a₁ = δ ζ v_⋆ w_⋆ + α η f_⋆ v_⋆` of the characteristic polynomial of
`J(E₁)` (`\eqref{0jdocwg-21rtghb:001}`). -/
noncomputable def charCoeffA₁ (p : ModelParams) : ℝ :=
  p.δ * p.ζ * p.vStar * p.wStar + p.α * p.η * p.fStar * p.vStar

/-- Definitional unfolding of `ModelParams.charCoeffA₁`. -/
theorem charCoeffA₁_def (p : ModelParams) :
    p.charCoeffA₁ = p.δ * p.ζ * p.vStar * p.wStar + p.α * p.η * p.fStar * p.vStar :=
  rfl

/-- Constant-term coefficient `a₀ = α η f_⋆ v_⋆ (δ v_⋆ + ε) + β δ η f_⋆ v_⋆ w_⋆` of the
characteristic polynomial of `J(E₁)` (`\eqref{0jdocwg-21rtghb:001}`). -/
noncomputable def charCoeffA₀ (p : ModelParams) : ℝ :=
  p.α * p.η * p.fStar * p.vStar * (p.δ * p.vStar + p.ε) +
    p.β * p.δ * p.η * p.fStar * p.vStar * p.wStar

/-- Definitional unfolding of `ModelParams.charCoeffA₀`. -/
theorem charCoeffA₀_def (p : ModelParams) :
    p.charCoeffA₀ =
      p.α * p.η * p.fStar * p.vStar * (p.δ * p.vStar + p.ε) +
        p.β * p.δ * p.η * p.fStar * p.vStar * p.wStar :=
  rfl

/-- Positivity of `charCoeffA₂` (`a₂ > 0`). -/
theorem charCoeffA₂_pos (p : ModelParams) : 0 < p.charCoeffA₂ := by
  rw [charCoeffA₂_def]
  have := p.hδ; have := p.vStar_pos; have := p.hε
  positivity

/-- Positivity of `charCoeffA₁` (`a₁ > 0`). -/
theorem charCoeffA₁_pos (p : ModelParams) : 0 < p.charCoeffA₁ := by
  rw [charCoeffA₁_def]
  have := p.hδ; have := p.hζ; have := p.vStar_pos; have := p.wStar_pos
  have := p.hα; have := p.hη; have := p.fStar_pos
  positivity

/-- Positivity of `charCoeffA₀` (`a₀ > 0`). -/
theorem charCoeffA₀_pos (p : ModelParams) : 0 < p.charCoeffA₀ := by
  rw [charCoeffA₀_def]
  have := p.hα; have := p.hη; have := p.fStar_pos; have := p.vStar_pos
  have := p.hδ; have := p.hε; have := p.hβ; have := p.wStar_pos
  positivity

/-- Characteristic polynomial of `J(E₁)` (`\eqref{0jdocwg-21rtghb:001}`):
`det(X I - J(E₁)) = X^3 + a₂ X^2 + a₁ X + a₀`. -/
theorem charpoly_jacobian_E₁ (p : ModelParams) :
    p.jacobian_E₁.charpoly =
      X ^ 3 + C p.charCoeffA₂ * X ^ 2 + C p.charCoeffA₁ * X + C p.charCoeffA₀ := by
  rw [Matrix.charpoly_fin_three_eq, p.jacobian_E₁_eq, Matrix.trace_fin_three,
    Matrix.det_fin_three, charCoeffA₂_def, charCoeffA₁_def, charCoeffA₀_def]
  simp only [Matrix.of_apply, map_add, map_sub, map_mul, map_neg, map_zero]
  ring

/-- Evaluation of `J(E₁).charpoly` over `ℂ`. -/
theorem aeval_charpoly_jacobian_E₁ (p : ModelParams) (z : ℂ) :
    aeval z p.jacobian_E₁.charpoly =
      z ^ 3 + (p.charCoeffA₂ : ℂ) * z ^ 2 + (p.charCoeffA₁ : ℂ) * z + (p.charCoeffA₀ : ℂ) := by
  rw [p.charpoly_jacobian_E₁]
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
  rfl

/-- Fundamental Routh--Hurwitz identity at `E₁` (`\eqref{0jdocwg-21rtghb:002}`):
`a₁ * a₂ - a₀ = δ * ζ * v_⋆ * w_⋆ * Υ`. -/
theorem hurwitz_diff_E₁ (p : ModelParams) :
    p.charCoeffA₁ * p.charCoeffA₂ - p.charCoeffA₀ =
      p.δ * p.ζ * p.vStar * p.wStar * p.upsilon := by
  rw [charCoeffA₁_def, charCoeffA₂_def, charCoeffA₀_def, p.upsilon_eq_wStar_formula]
  have h1 : p.η * p.fStar = p.ζ * p.wStar := p.eta_mul_fStar
  have h2 : p.α * p.vStar = p.β * p.wStar := p.alpha_mul_vStar
  have hα0 : p.α ≠ 0 := p.hα.ne'
  field_simp [hα0]
  linear_combination
    -p.α * p.β * p.δ * p.vStar * p.wStar * h1 + p.δ ^ 2 * p.ζ * p.vStar * p.wStar * h2

/-- The coexistence equilibrium `E₁` is Hurwitz stable if and only if `0 < p.upsilon`. -/
theorem isHurwitzStable_jacobian_E₁_iff (p : ModelParams) :
    p.jacobian_E₁.IsHurwitzStable ↔ 0 < p.upsilon := by
  rw [Matrix.isHurwitzStable_fin_three_iff_of_charpoly p.charpoly_jacobian_E₁]
  have hdiff := p.hurwitz_diff_E₁
  have hfac : 0 < p.δ * p.ζ * p.vStar * p.wStar := by
    have := p.hδ; have := p.hζ; have := p.vStar_pos; have := p.wStar_pos
    positivity
  constructor
  · rintro ⟨_, _, _, hlt⟩
    have hpos : 0 < p.δ * p.ζ * p.vStar * p.wStar * p.upsilon := by linarith
    exact pos_of_mul_pos_right hpos hfac.le
  · intro hu
    refine ⟨p.charCoeffA₂_pos, p.charCoeffA₁_pos, p.charCoeffA₀_pos, ?_⟩
    have hpos : 0 < p.δ * p.ζ * p.vStar * p.wStar * p.upsilon := mul_pos hfac hu
    linarith

/-- **Linear stability of equilibria**:
1. The trivial equilibrium `E₀` is unstable (`¬ p.jacobian_E₀.IsHurwitzStable`).
2. If `0 < p.upsilon`, the coexistence equilibrium `E₁` is linearly stable
   (`p.jacobian_E₁.IsHurwitzStable`).
3. If `p.upsilon < 0`, `E₁` is unstable: `J(E₁)` has an eigenvalue with strictly positive real
   part and `¬ p.jacobian_E₁.IsHurwitzStable`.
4. If `p.upsilon = 0`, `E₁` is neutral: every eigenvalue of `J(E₁)` has nonpositive real part,
   there exists `r > 0` with purely imaginary eigenvalue `r * I`, and
   `¬ p.jacobian_E₁.IsHurwitzStable`. -/
theorem theorem_STAL (p : ModelParams) :
    ¬ p.jacobian_E₀.IsHurwitzStable ∧
    (0 < p.upsilon → p.jacobian_E₁.IsHurwitzStable) ∧
    (p.upsilon < 0 →
      (∃ z : ℂ, aeval z p.jacobian_E₁.charpoly = 0 ∧ 0 < z.re) ∧
        ¬ p.jacobian_E₁.IsHurwitzStable) ∧
    (p.upsilon = 0 →
      (∀ z : ℂ, aeval z p.jacobian_E₁.charpoly = 0 → z.re ≤ 0) ∧
        (∃ r : ℝ, 0 < r ∧ aeval ((r : ℂ) * Complex.I) p.jacobian_E₁.charpoly = 0) ∧
        ¬ p.jacobian_E₁.IsHurwitzStable) := by
  have hfac : 0 < p.δ * p.ζ * p.vStar * p.wStar := by
    have := p.hδ; have := p.hζ; have := p.vStar_pos; have := p.wStar_pos
    positivity
  refine ⟨p.not_isHurwitzStable_jacobian_E₀, p.isHurwitzStable_jacobian_E₁_iff.mpr, ?_, ?_⟩
  · intro hu
    have hlt : p.charCoeffA₁ * p.charCoeffA₂ < p.charCoeffA₀ := by
      have hneg : p.δ * p.ζ * p.vStar * p.wStar * p.upsilon < 0 := mul_neg_of_pos_of_neg hfac hu
      linarith [p.hurwitz_diff_E₁]
    obtain ⟨z, hz, hre⟩ :=
      cubic_exists_re_pos_of_hopf_lt p.charCoeffA₀_pos p.charCoeffA₁_pos p.charCoeffA₂_pos hlt
    rw [← p.aeval_charpoly_jacobian_E₁] at hz
    exact ⟨⟨z, hz, hre⟩, fun hstab ↦ lt_asymm hre (Matrix.isHurwitzStable_iff.mp hstab z hz)⟩
  · intro hu
    have hhopf : p.charCoeffA₁ * p.charCoeffA₂ = p.charCoeffA₀ := by
      have h0 : p.δ * p.ζ * p.vStar * p.wStar * p.upsilon = 0 := by rw [hu, mul_zero]
      linarith [p.hurwitz_diff_E₁]
    obtain ⟨hle, ⟨r, hr_pos, hr_root⟩, hnot_strict⟩ :=
      cubic_neutral_of_hopf_eq p.charCoeffA₁_pos p.charCoeffA₂_pos hhopf
    simp only [← p.aeval_charpoly_jacobian_E₁] at hle hr_root hnot_strict
    exact ⟨hle, ⟨r, hr_pos, hr_root⟩, fun hstab ↦ hnot_strict (Matrix.isHurwitzStable_iff.mp hstab)⟩

/-- Exponential decay of linearized ODE perturbations around `E₁` when `0 < p.upsilon`:
every solution `e : ℝ → Fin 3 → ℝ` of `ė = J(E₁) e` decays exponentially to `0` as
`t → +∞`. -/
theorem linearized_ODE_exp_decay_of_upsilon_pos (p : ModelParams) (hu : 0 < p.upsilon) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ∀ e : ℝ → Fin 3 → ℝ,
        (∀ s, HasDerivAt e (p.jacobian_E₁ *ᵥ e s) s) →
          ‖e t‖ ≤ K * Real.exp (-α * t) * ‖e 0‖ :=
  (p.isHurwitzStable_jacobian_E₁_iff.mpr hu).exists_exp_decay

/-- Asymptotic convergence of linearized ODE perturbations around `E₁` when `0 < p.upsilon`:
every solution `e : ℝ → Fin 3 → ℝ` of `ė = J(E₁) e` tends to `0` as `t → +∞`. -/
theorem linearized_ODE_tendsto_zero_of_upsilon_pos (p : ModelParams) (hu : 0 < p.upsilon)
    {e : ℝ → Fin 3 → ℝ} (he : ∀ s, HasDerivAt e (p.jacobian_E₁ *ᵥ e s) s) :
    Tendsto e atTop (𝓝 0) :=
  (p.isHurwitzStable_jacobian_E₁_iff.mpr hu).tendsto_atTop_zero he

end ModelParams

/-! ### 3. Asymptotics and Sign Change of `Υ(α)` (Section 2) -/

/-- Stability indicator `Υ(α)` viewed as a function of the fire-growth rate `α > 0` for fixed
structural parameters `(β, γ, δ, ε)`. -/
noncomputable def upsilonOfAlpha (β γ δ ε α : ℝ) : ℝ :=
  2 * β * γ * (δ - α) / (Real.sqrt (α ^ 2 * ε ^ 2 + 4 * α * β * γ * δ) + α * ε) + ε

/-- Definitional unfolding of `upsilonOfAlpha`. -/
theorem upsilonOfAlpha_def (β γ δ ε α : ℝ) :
    upsilonOfAlpha β γ δ ε α =
      2 * β * γ * (δ - α) / (Real.sqrt (α ^ 2 * ε ^ 2 + 4 * α * β * γ * δ) + α * ε) + ε :=
  rfl

/-- Agreement of `upsilonOfAlpha` with `ModelParams.upsilon`. -/
theorem upsilonOfAlpha_modelParams (p : ModelParams) :
    upsilonOfAlpha p.β p.γ p.δ p.ε p.α = p.upsilon :=
  rfl

private lemma upsilonOfAlpha_eq_scaled {β γ δ ε α : ℝ} (hα : 0 < α) :
    upsilonOfAlpha β γ δ ε α =
      2 * β * γ * (δ / α - 1) / (Real.sqrt (ε ^ 2 + 4 * β * γ * δ / α) + ε) + ε := by
  rw [upsilonOfAlpha_def]
  have hα0 : α ≠ 0 := hα.ne'
  have harg : α ^ 2 * ε ^ 2 + 4 * α * β * γ * δ = α ^ 2 * (ε ^ 2 + 4 * β * γ * δ / α) := by
    field_simp [hα0]
  have hsqrt :
      Real.sqrt (α ^ 2 * ε ^ 2 + 4 * α * β * γ * δ) =
        α * Real.sqrt (ε ^ 2 + 4 * β * γ * δ / α) := by
    rw [harg, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  rw [hsqrt]
  have hnum : 2 * β * γ * (δ - α) = α * (2 * β * γ * (δ / α - 1)) := by
    field_simp [hα0]
  have hden :
      α * Real.sqrt (ε ^ 2 + 4 * β * γ * δ / α) + α * ε =
        α * (Real.sqrt (ε ^ 2 + 4 * β * γ * δ / α) + ε) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hα0]

/-- **High-flammability asymptotic limit (`α → +∞`)**: for `ε > 0`,
`lim_{α → +∞} Υ(α) = ε - β γ / ε`. -/
theorem tendsto_upsilonOfAlpha_atTop {β γ δ ε : ℝ} (hε : 0 < ε) :
    Tendsto (upsilonOfAlpha β γ δ ε) atTop (nhds (ε - β * γ / ε)) := by
  have hlim_frac :
      Tendsto
        (fun α : ℝ ↦ 2 * β * γ * (δ / α - 1) / (Real.sqrt (ε ^ 2 + 4 * β * γ * δ / α) + ε))
        atTop (nhds (2 * β * γ * (0 - 1) / (Real.sqrt (ε ^ 2 + 0) + ε))) := by
    refine Tendsto.div ?_ ?_ ?_
    · exact tendsto_const_nhds.mul
        ((tendsto_const_nhds.div_atTop tendsto_id).sub tendsto_const_nhds)
    · refine Tendsto.add ?_ tendsto_const_nhds
      exact Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id))
    · rw [add_zero, Real.sqrt_sq hε.le]
      linarith
  have hlim_total :
      Tendsto
        (fun α : ℝ ↦ 2 * β * γ * (δ / α - 1) / (Real.sqrt (ε ^ 2 + 4 * β * γ * δ / α) + ε) + ε)
        atTop (nhds (ε - β * γ / ε)) := by
    have hval : 2 * β * γ * (0 - 1) / (Real.sqrt (ε ^ 2 + 0) + ε) + ε = ε - β * γ / ε := by
      rw [add_zero, Real.sqrt_sq hε.le]
      have hε0 : ε ≠ 0 := hε.ne'
      field_simp [hε0]
      ring
    rw [← hval]
    exact hlim_frac.add tendsto_const_nhds
  refine hlim_total.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  exact (upsilonOfAlpha_eq_scaled hα).symm

/-- **Low-flammability asymptotic limit (`α → 0⁺`)**: for `β, γ, δ, ε > 0`,
`lim_{α → 0⁺} Υ(α) = +∞`. -/
theorem tendsto_upsilonOfAlpha_nhdsGT_zero {β γ δ ε : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) :
    Tendsto (upsilonOfAlpha β γ δ ε) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  let num : ℝ → ℝ := fun α ↦ 2 * β * γ * (δ - α)
  let den : ℝ → ℝ := fun α ↦ Real.sqrt (α ^ 2 * ε ^ 2 + 4 * α * β * γ * δ) + α * ε
  have hnum_cont : Continuous num := by fun_prop
  have hden_cont : Continuous den := by fun_prop
  have hnum_lim : Tendsto num (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * β * γ * δ)) := by
    have h0 : num 0 = 2 * β * γ * δ := by dsimp [num]; ring
    simpa only [h0] using hnum_cont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0)
  have hden_lim : Tendsto den (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : den 0 = 0 := by dsimp [den]; simp
    simpa only [h0] using hden_cont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0)
  have hden_pos : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < den α := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have h1 : 0 ≤ Real.sqrt (α ^ 2 * ε ^ 2 + 4 * α * β * γ * δ) := Real.sqrt_nonneg _
    have h2 : 0 < α * ε := mul_pos hα hε
    dsimp [den]
    linarith
  have hden_gt : Tendsto den (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hden_lim, hden_pos⟩
  have hinv_top : Tendsto (fun α ↦ (den α)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_gt
  have hnum_pos : 0 < 2 * β * γ * δ := by positivity
  have hdiv_top : Tendsto (fun α ↦ num α / den α) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [div_eq_mul_inv] using hnum_lim.pos_mul_atTop hnum_pos hinv_top
  exact Filter.tendsto_atTop_add_const_right (nhdsWithin (0 : ℝ) (Set.Ioi 0)) ε hdiv_top

/-- **Sign change of `Υ(α)`**: whenever `β, γ, δ, ε > 0` satisfy `ε^2 < β γ`, there exist
positive values of `α` for which `Υ(α) > 0`, `Υ(α) < 0`, and `Υ(α) = 0`. -/
theorem exists_upsilon_pos_neg_zero {β γ δ ε : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hcond : ε ^ 2 < β * γ) :
    (∃ α > 0, 0 < upsilonOfAlpha β γ δ ε α) ∧
    (∃ α > 0, upsilonOfAlpha β γ δ ε α < 0) ∧
    (∃ α > 0, upsilonOfAlpha β γ δ ε α = 0) := by
  have hlim_neg : ε - β * γ / ε < 0 := by
    rw [sub_neg, lt_div_iff₀ hε]
    linarith
  have hev_neg : ∀ᶠ α in atTop, 0 < α ∧ upsilonOfAlpha β γ δ ε α < 0 :=
    (eventually_gt_atTop (0 : ℝ)).and
      ((tendsto_order.mp (tendsto_upsilonOfAlpha_atTop (β := β) (γ := γ) (δ := δ) hε)).2
        0 hlim_neg)
  obtain ⟨α₂, hα₂_pos, hα₂_neg⟩ := hev_neg.exists
  have hioo : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0), α ∈ Set.Ioo (0 : ℝ) α₂ :=
    Ioo_mem_nhdsGT hα₂_pos
  have hev_pos : ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      α ∈ Set.Ioo (0 : ℝ) α₂ ∧ 1 ≤ upsilonOfAlpha β γ δ ε α :=
    hioo.and (tendsto_atTop.mp (tendsto_upsilonOfAlpha_nhdsGT_zero hβ hγ hδ hε) 1)
  obtain ⟨α₁, ⟨hα₁_pos, hα₁_lt_α₂⟩, hα₁_ge_one⟩ := hev_pos.exists
  have hα₁_pos_val : 0 < upsilonOfAlpha β γ δ ε α₁ := by linarith
  have hcont : ContinuousOn (upsilonOfAlpha β γ δ ε) (Set.Icc α₁ α₂) := by
    have hnum : Continuous (fun α : ℝ ↦ 2 * β * γ * (δ - α)) := by fun_prop
    have hden : Continuous (fun α : ℝ ↦ Real.sqrt (α ^ 2 * ε ^ 2 + 4 * α * β * γ * δ) + α * ε) := by
      fun_prop
    have hdiv : ContinuousOn
        (fun α : ℝ ↦
          2 * β * γ * (δ - α) / (Real.sqrt (α ^ 2 * ε ^ 2 + 4 * α * β * γ * δ) + α * ε))
        (Set.Icc α₁ α₂) :=
      hnum.continuousOn.div hden.continuousOn fun α hα ↦ by
        have hα_pos : 0 < α := lt_of_lt_of_le hα₁_pos hα.1
        have h1 : 0 ≤ Real.sqrt (α ^ 2 * ε ^ 2 + 4 * α * β * γ * δ) := Real.sqrt_nonneg _
        have h2 : 0 < α * ε := mul_pos hα_pos hε
        linarith
    exact hdiv.add continuousOn_const
  have h0_mem : (0 : ℝ) ∈ Set.Icc (upsilonOfAlpha β γ δ ε α₂) (upsilonOfAlpha β γ δ ε α₁) :=
    ⟨hα₂_neg.le, hα₁_pos_val.le⟩
  obtain ⟨α₀, hα₀_mem, hα₀_eq⟩ := intermediate_value_Icc' hα₁_lt_α₂.le hcont h0_mem
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le hα₁_pos hα₀_mem.1
  exact ⟨⟨α₁, hα₁_pos, hα₁_pos_val⟩, ⟨α₂, hα₂_pos, hα₂_neg⟩, ⟨α₀, hα₀_pos, hα₀_eq⟩⟩

/-- Existence of concrete `ModelParams` realizations achieving `Υ > 0` (stable `E₁`), `Υ < 0`
(unstable `E₁`), and `Υ = 0` (neutral `E₁`) for any prescribed `(β, γ, δ, ε, η, ζ, c, d)` with
`ε^2 < β γ`. -/
theorem exists_modelParams_upsilon_pos_neg_zero {β γ δ ε η ζ c d : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε)
    (hη : 0 < η) (hζ : 0 < ζ) (hc : 0 < c) (hd : 0 < d)
    (hcond : ε ^ 2 < β * γ) :
    (∃ p : ModelParams, p.β = β ∧ p.γ = γ ∧ p.δ = δ ∧ p.ε = ε ∧
      p.η = η ∧ p.ζ = ζ ∧ p.c = c ∧ p.d = d ∧ 0 < p.upsilon) ∧
    (∃ p : ModelParams, p.β = β ∧ p.γ = γ ∧ p.δ = δ ∧ p.ε = ε ∧
      p.η = η ∧ p.ζ = ζ ∧ p.c = c ∧ p.d = d ∧ p.upsilon < 0) ∧
    (∃ p : ModelParams, p.β = β ∧ p.γ = γ ∧ p.δ = δ ∧ p.ε = ε ∧
      p.η = η ∧ p.ζ = ζ ∧ p.c = c ∧ p.d = d ∧ p.upsilon = 0) := by
  obtain ⟨⟨α₁, hα₁, hu₁⟩, ⟨α₂, hα₂, hu₂⟩, ⟨α₀, hα₀, hu₀⟩⟩ :=
    exists_upsilon_pos_neg_zero hβ hγ hδ hε hcond
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨⟨α₁, β, γ, δ, ε, η, ζ, c, d, hα₁, hβ, hγ, hδ, hε, hη, hζ, hc, hd⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hu₁⟩
  · exact ⟨⟨α₂, β, γ, δ, ε, η, ζ, c, d, hα₂, hβ, hγ, hδ, hε, hη, hζ, hc, hd⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hu₂⟩
  · exact ⟨⟨α₀, β, γ, δ, ε, η, ζ, c, d, hα₀, hβ, hγ, hδ, hε, hη, hζ, hc, hd⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hu₀⟩

/-- Non-vacuity witness theorem realizing all three coexistence-equilibrium stability regimes of
`ModelParams.theorem_STAL` on concrete parameters:
1. Linearly stable `E₁` (`stableSampleParams`, `Υ = 1 > 0`).
2. Unstable `E₁` (`unstableSampleParams`, `Υ < 0`, eigenvalue with positive real part).
3. Marginally neutral `E₁` on the Hopf threshold (`Υ = 0`, all eigenvalues having nonpositive
   real part and a nonzero purely imaginary eigenvalue `r * I`). -/
theorem exists_theorem_STAL_witnesses :
    (0 < stableSampleParams.upsilon ∧ stableSampleParams.jacobian_E₁.IsHurwitzStable) ∧
    (unstableSampleParams.upsilon < 0 ∧
      (∃ z : ℂ, aeval z unstableSampleParams.jacobian_E₁.charpoly = 0 ∧ 0 < z.re) ∧
      ¬ unstableSampleParams.jacobian_E₁.IsHurwitzStable) ∧
    (∃ p : ModelParams, p.upsilon = 0 ∧
      (∀ z : ℂ, aeval z p.jacobian_E₁.charpoly = 0 → z.re ≤ 0) ∧
      (∃ r : ℝ, 0 < r ∧ aeval ((r : ℂ) * Complex.I) p.jacobian_E₁.charpoly = 0) ∧
      ¬ p.jacobian_E₁.IsHurwitzStable) := by
  have hstab_pos : 0 < stableSampleParams.upsilon := by
    rw [ModelParams.upsilon_stableSampleParams]
    exact zero_lt_one
  have hunstab_neg : unstableSampleParams.upsilon < 0 :=
    ModelParams.upsilon_unstableSampleParams_neg
  obtain ⟨_, _, p, _, _, _, _, _, _, _, _, hp0⟩ :=
    exists_modelParams_upsilon_pos_neg_zero
      (β := 2) (γ := 1) (δ := 1) (ε := 1) (η := 1) (ζ := 1) (c := 1) (d := 1)
      (by norm_num) zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one (by norm_num)
  exact ⟨⟨hstab_pos, stableSampleParams.theorem_STAL.2.1 hstab_pos⟩,
    ⟨hunstab_neg, unstableSampleParams.theorem_STAL.2.2.1 hunstab_neg⟩,
    ⟨p, hp0, p.theorem_STAL.2.2.2 hp0⟩⟩

end Papers.arxiv_2509_04766
