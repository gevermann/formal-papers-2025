module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Inês Aniceto,
   Panayotis G. Kevrekidis, "Borel-Padé exponential asymptotics for the discrete nonlinear
   Schrödinger model with next-to-nearest neighbour interactions", arXiv:2506.21120 (v1),
   https://arxiv.org/abs/2506.21120v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21120.SolitonExpansion
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inner Algebraic Series, Laurent Derivative Calculus, and Recurrence Derivation

This module formalizes the recursive algebraic series `Φ^{(0)}(η) = ∑_{ℓ=0}^∞ a_{2ℓ}^{(0)}
η^{-(2ℓ+1)}` of the inner equation `\eqref{e:innereq3}`, derives the `η^{-(2k+3)}` linear and
cubic Laurent balance directly via higher-order derivatives of `z⁻¹ ^ (k + 1)`, and establishes the
corrected recurrence `\eqref{eq:recurborel}`, pure imaginariness of `a_{2ℓ}^{(0)}` for `-1 / 4 ≤ μ`
(using the complex dispersion parameter `betaC μ`, with real coefficients for `μ < -1 / 4`), and
the exact coefficient `a₂^{(0)} = i √2 (1 + 16 μ) / (3 β)` matching `\eqref{e:q1nearzs}` from
Section 4 of Lustri, Aniceto, and Kevrekidis (`arXiv:2506.21120v1`).

## Main declarations

- `innerAlgebraicEvenCoeff`, `innerAlgebraicCoeff`, `innerAlgebraicEvenCoeff_zero`,
  `innerAlgebraicEvenCoeff_zero_of_ge`, `innerAlgebraicEvenCoeff_succ`: recursive algebraic series
  coefficients `a_{2ℓ}^{(0)}` (via `betaC μ`) and vanishing odd coefficients `a_{2ℓ+1}^{(0)} = 0`
  (`\eqref{eq:recurborel}`, lines 438–443).
- `innerAlgebraicEvenCoeff_re_eq_zero`, `innerAlgebraicEvenCoeff_im_eq_zero_of_lt`,
  `innerAlgebraicEvenCoeff_zero_sq`, `innerAlgebraicEvenCoeff_one`,
  `innerAlgebraicEvenCoeff_one_ne_unscaled`: pure imaginariness for `-1 / 4 ≤ μ`, reality for
  `μ < -1 / 4`, leading-order square `(a₀^{(0)})² = -2 c₁`, exact `a₂^{(0)}`, and disproof of the
  unscaled `\eqref{eq:recurborel}` formula without `2 / (2n + 2)!`.
- `iteratedDeriv_inv_pow`, `inner_laurent_ode_coeff_match`, `inner_laurent_ode_coeff_match_zero`,
  `truncatedLaurentCubicCoeff`, `laurent_sum_cube_eq`, `inner_laurent_ode_balance_eq`,
  `innerAlgebraicEvenCoeff_solves_laurent_ode`: exact `n`-th derivative of `z⁻¹ ^ (k + 1)` and
  term-by-term extraction of `\eqref{eq:recurborel}` from the inner equation.

## Source correspondence

- `Main_ArXiv.tex`, Section 4 (`\eqref{eq:transs-pert-ansatz}`–
  `\eqref{eq:recurborel}`, lines 435–443).

## Formalization notes

- In `Main_ArXiv.tex` `\eqref{eq:recurborel}` (line 440), the linear sum omits `2 / (2n + 2)!`
  arising from `2 ∑_{m=1}^∞ (c_m / (2m)!) d^{2m} Φ^{(0)} / dη^{2m}` (`\eqref{e:innereq3}` uses
  analytic continuation `q̂³` of real-axis `|q|² q`).
-/

namespace Papers.arxiv_2506_21120

public section

/-- Bounded recursive helper computing `a_{2ℓ}^{(0)}` via the corrected inner recurrence
`\eqref{eq:recurborel}` (lines 438–442, restoring `2 / (2n + 2)!` in the linear sum). -/
noncomputable def innerAlgebraicEvenCoeffAux (μ : ℝ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | _ + 1, 0 => -Complex.I * (Real.sqrt 2 : ℂ) * betaC μ
  | fuel + 1, l + 1 =>
    let k := l + 1
    let lhsFactor : ℂ := (((2 * k + 1) * (2 * k + 2) - 6 : ℕ) : ℂ) * (cm μ 1 : ℂ)
    let a0 : ℂ := -Complex.I * (Real.sqrt 2 : ℂ) * betaC μ
    let linearSum : ℂ := ∑ n ∈ Finset.Icc 1 k,
      ((2 : ℂ) / ((2 * n + 2).factorial : ℂ)) * (cm μ (n + 1) : ℂ) *
        innerAlgebraicEvenCoeffAux μ fuel (k - n) *
        (((Nat.factorial (2 + 2 * k) : ℝ) / (Nat.factorial (2 * k - 2 * n) : ℝ)) : ℂ)
    let quadSum : ℂ := 3 * a0 * ∑ l2 ∈ Finset.Ico 1 k,
      innerAlgebraicEvenCoeffAux μ fuel l2 * innerAlgebraicEvenCoeffAux μ fuel (k - l2)
    let cubicSum : ℂ := ∑ l1 ∈ Finset.Ico 1 k, ∑ l2 ∈ Finset.Ico 1 l1,
      innerAlgebraicEvenCoeffAux μ fuel (k - l1) *
        innerAlgebraicEvenCoeffAux μ fuel (l1 - l2) *
        innerAlgebraicEvenCoeffAux μ fuel l2
    (-(linearSum + quadSum + cubicSum)) / lhsFactor

/-- Even-index coefficients `a_{2ℓ}^{(0)}` of the inner algebraic series `Φ^{(0)}(η)`
(`\eqref{eq:recurborel}`, lines 438–442). -/
noncomputable def innerAlgebraicEvenCoeff (μ : ℝ) (l : ℕ) : ℂ :=
  innerAlgebraicEvenCoeffAux μ (l + 1) l

theorem innerAlgebraicEvenCoeff_def (μ : ℝ) (l : ℕ) :
    innerAlgebraicEvenCoeff μ l = innerAlgebraicEvenCoeffAux μ (l + 1) l := by
  rw [innerAlgebraicEvenCoeff]

/-- Full inner algebraic coefficient sequence `a_k^{(0)}` with `a_{2ℓ+1}^{(0)} = 0`
(line 438). -/
noncomputable def innerAlgebraicCoeff (μ : ℝ) (k : ℕ) : ℂ :=
  if Even k then innerAlgebraicEvenCoeff μ (k / 2) else 0

theorem innerAlgebraicCoeff_def (μ : ℝ) (k : ℕ) :
    innerAlgebraicCoeff μ k = if Even k then innerAlgebraicEvenCoeff μ (k / 2) else 0 := by
  rw [innerAlgebraicCoeff]

@[simp]
theorem innerAlgebraicEvenCoeff_zero (μ : ℝ) :
    innerAlgebraicEvenCoeff μ 0 = -Complex.I * (Real.sqrt 2 : ℂ) * betaC μ := by
  simp [innerAlgebraicEvenCoeff, innerAlgebraicEvenCoeffAux]

theorem innerAlgebraicEvenCoeff_zero_of_ge {μ : ℝ} (hμ : -1 / 4 ≤ μ) :
    innerAlgebraicEvenCoeff μ 0 = -Complex.I * (Real.sqrt 2 : ℂ) * (beta μ : ℂ) := by
  rw [innerAlgebraicEvenCoeff_zero, betaC_of_ge hμ]

@[simp]
theorem innerAlgebraicCoeff_two_mul (μ : ℝ) (l : ℕ) :
    innerAlgebraicCoeff μ (2 * l) = innerAlgebraicEvenCoeff μ l := by
  simp [innerAlgebraicCoeff]

@[simp]
theorem innerAlgebraicCoeff_two_mul_add_one (μ : ℝ) (l : ℕ) :
    innerAlgebraicCoeff μ (2 * l + 1) = 0 := by
  have hodd : ¬ Even (2 * l + 1) := Nat.not_even_iff_odd.mpr ⟨l, rfl⟩
  simp [innerAlgebraicCoeff, hodd]

private lemma re_eq_zero_mul_of_re_eq_zero {x y : ℂ} (hx : x.re = 0) (hy : y.re = 0) :
    (x * y).im = 0 := by
  simp [Complex.mul_im, hx, hy]

private lemma re_eq_zero_mul_three {x y z : ℂ} (hx : x.re = 0) (hy : y.re = 0) (hz : z.re = 0) :
    (x * y * z).re = 0 := by
  simp [Complex.mul_re, Complex.mul_im, hx, hy, hz]

private lemma innerAlgebraicEvenCoeffAux_re_eq_zero {μ : ℝ} (hμ : -1 / 4 ≤ μ) :
    ∀ (fuel l : ℕ), (innerAlgebraicEvenCoeffAux μ fuel l).re = 0
  | 0, _ => by simp [innerAlgebraicEvenCoeffAux]
  | _ + 1, 0 => by simp [innerAlgebraicEvenCoeffAux, betaC_of_ge hμ]
  | fuel + 1, l + 1 => by
    simp only [innerAlgebraicEvenCoeffAux]
    have hlin : (∑ n ∈ Finset.Icc 1 (l + 1),
        ((2 : ℂ) / ((2 * n + 2).factorial : ℂ)) * (cm μ (n + 1) : ℂ) *
          innerAlgebraicEvenCoeffAux μ fuel (l + 1 - n) *
          (((Nat.factorial (2 + 2 * (l + 1)) : ℝ) /
            (Nat.factorial (2 * (l + 1) - 2 * n) : ℝ)) : ℂ)).re = 0 := by
      rw [Complex.re_sum]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have ih := innerAlgebraicEvenCoeffAux_re_eq_zero hμ fuel (l + 1 - n)
      have hreal : ((2 : ℂ) / ((2 * n + 2).factorial : ℂ)) * (cm μ (n + 1) : ℂ) =
          (((2 : ℝ) / ((2 * n + 2).factorial : ℝ) * cm μ (n + 1) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal]
      simp [Complex.mul_re, ih]
    have hquad : (3 * (-Complex.I * (Real.sqrt 2 : ℂ) * betaC μ) *
        ∑ l2 ∈ Finset.Ico 1 (l + 1),
          innerAlgebraicEvenCoeffAux μ fuel l2 *
            innerAlgebraicEvenCoeffAux μ fuel (l + 1 - l2)).re = 0 := by
      have him : (∑ l2 ∈ Finset.Ico 1 (l + 1),
          innerAlgebraicEvenCoeffAux μ fuel l2 *
            innerAlgebraicEvenCoeffAux μ fuel (l + 1 - l2)).im = 0 := by
        rw [Complex.im_sum]
        exact Finset.sum_eq_zero fun l2 _ ↦ re_eq_zero_mul_of_re_eq_zero
          (innerAlgebraicEvenCoeffAux_re_eq_zero hμ fuel l2)
          (innerAlgebraicEvenCoeffAux_re_eq_zero hμ fuel (l + 1 - l2))
      rw [Complex.mul_re, show (3 * (-Complex.I * (Real.sqrt 2 : ℂ) * betaC μ)).re = 0 by
        simp [betaC_of_ge hμ], him]
      ring
    have hcub : (∑ l1 ∈ Finset.Ico 1 (l + 1), ∑ l2 ∈ Finset.Ico 1 l1,
        innerAlgebraicEvenCoeffAux μ fuel (l + 1 - l1) *
          innerAlgebraicEvenCoeffAux μ fuel (l1 - l2) *
          innerAlgebraicEvenCoeffAux μ fuel l2).re = 0 := by
      rw [Complex.re_sum]
      refine Finset.sum_eq_zero fun l1 _ ↦ ?_
      rw [Complex.re_sum]
      exact Finset.sum_eq_zero fun l2 _ ↦ re_eq_zero_mul_three
        (innerAlgebraicEvenCoeffAux_re_eq_zero hμ fuel (l + 1 - l1))
        (innerAlgebraicEvenCoeffAux_re_eq_zero hμ fuel (l1 - l2))
        (innerAlgebraicEvenCoeffAux_re_eq_zero hμ fuel l2)
    have hden : ((((2 * (l + 1) + 1) * (2 * (l + 1) + 2) - 6 : ℕ) : ℂ) * (cm μ 1 : ℂ)) =
        (((((2 * (l + 1) + 1) * (2 * (l + 1) + 2) - 6 : ℕ) : ℝ) * cm μ 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hden, Complex.div_ofReal_re, Complex.neg_re, Complex.add_re, Complex.add_re,
      hlin, hquad, hcub]
    norm_num

/-- For `-1 / 4 ≤ μ`, every inner algebraic coefficient `a_{2ℓ}^{(0)}` is purely imaginary
(`Re(a_{2ℓ}^{(0)}) = 0`, line 443). -/
theorem innerAlgebraicEvenCoeff_re_eq_zero {μ : ℝ} (hμ : -1 / 4 ≤ μ) (l : ℕ) :
    (innerAlgebraicEvenCoeff μ l).re = 0 :=
  innerAlgebraicEvenCoeffAux_re_eq_zero hμ (l + 1) l

private lemma betaC_re_eq_zero_of_lt {μ : ℝ} (hμ : μ < -1 / 4) : (betaC μ).re = 0 := by
  have hsq : (betaC μ) ^ 2 = ((1 + 4 * μ : ℝ) : ℂ) := by
    rw [betaC_sq]
    push_cast
    rfl
  have him : (betaC μ).re * (betaC μ).im = 0 := by
    have h := congrArg Complex.im hsq
    rw [sq, Complex.mul_im, Complex.ofReal_im] at h
    linear_combination h / 2
  have hre : (betaC μ).re * (betaC μ).re - (betaC μ).im * (betaC μ).im = 1 + 4 * μ := by
    have h := congrArg Complex.re hsq
    rw [sq, Complex.mul_re, Complex.ofReal_re] at h
    exact h
  rcases mul_eq_zero.mp him with hre0 | him0
  · exact hre0
  · exfalso
    rw [him0, mul_zero, sub_zero] at hre
    linarith [mul_self_nonneg (betaC μ).re]

private lemma a0_im_eq_zero_of_lt {μ : ℝ} (hμ : μ < -1 / 4) :
    (-Complex.I * (Real.sqrt 2 : ℂ) * betaC μ).im = 0 := by
  simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, betaC_re_eq_zero_of_lt hμ]
  ring

private lemma im_eq_zero_mul_of_im_eq_zero {x y : ℂ} (hx : x.im = 0) (hy : y.im = 0) :
    (x * y).im = 0 := by
  rw [Complex.mul_im, hx, hy]
  ring

private lemma im_eq_zero_mul_three {x y z : ℂ} (hx : x.im = 0) (hy : y.im = 0) (hz : z.im = 0) :
    (x * y * z).im = 0 := by
  rw [Complex.mul_im, Complex.mul_im, hx, hy, hz]
  ring

private lemma innerAlgebraicEvenCoeffAux_im_eq_zero_of_lt {μ : ℝ} (hμ : μ < -1 / 4) :
    ∀ (fuel l : ℕ), (innerAlgebraicEvenCoeffAux μ fuel l).im = 0
  | 0, _ => by simp [innerAlgebraicEvenCoeffAux]
  | _ + 1, 0 => by
    rw [innerAlgebraicEvenCoeffAux]
    exact a0_im_eq_zero_of_lt hμ
  | fuel + 1, l + 1 => by
    simp only [innerAlgebraicEvenCoeffAux]
    have hlin : (∑ n ∈ Finset.Icc 1 (l + 1),
        ((2 : ℂ) / ((2 * n + 2).factorial : ℂ)) * (cm μ (n + 1) : ℂ) *
          innerAlgebraicEvenCoeffAux μ fuel (l + 1 - n) *
          (((Nat.factorial (2 + 2 * (l + 1)) : ℝ) /
            (Nat.factorial (2 * (l + 1) - 2 * n) : ℝ)) : ℂ)).im = 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have ih := innerAlgebraicEvenCoeffAux_im_eq_zero_of_lt hμ fuel (l + 1 - n)
      have hreal : ((2 : ℂ) / ((2 * n + 2).factorial : ℂ)) * (cm μ (n + 1) : ℂ) =
          (((2 : ℝ) / ((2 * n + 2).factorial : ℝ) * cm μ (n + 1) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal]
      exact im_eq_zero_mul_of_im_eq_zero
        (im_eq_zero_mul_of_im_eq_zero (Complex.ofReal_im _) ih) (by simp)
    have hquad : (3 * (-Complex.I * (Real.sqrt 2 : ℂ) * betaC μ) *
        ∑ l2 ∈ Finset.Ico 1 (l + 1),
          innerAlgebraicEvenCoeffAux μ fuel l2 *
            innerAlgebraicEvenCoeffAux μ fuel (l + 1 - l2)).im = 0 := by
      have h3a0 : (3 * (-Complex.I * (Real.sqrt 2 : ℂ) * betaC μ)).im = 0 :=
        im_eq_zero_mul_of_im_eq_zero (Complex.im_ofNat 3) (a0_im_eq_zero_of_lt hμ)
      have hsum : (∑ l2 ∈ Finset.Ico 1 (l + 1),
          innerAlgebraicEvenCoeffAux μ fuel l2 *
            innerAlgebraicEvenCoeffAux μ fuel (l + 1 - l2)).im = 0 := by
        rw [Complex.im_sum]
        exact Finset.sum_eq_zero fun l2 _ ↦ im_eq_zero_mul_of_im_eq_zero
          (innerAlgebraicEvenCoeffAux_im_eq_zero_of_lt hμ fuel l2)
          (innerAlgebraicEvenCoeffAux_im_eq_zero_of_lt hμ fuel (l + 1 - l2))
      exact im_eq_zero_mul_of_im_eq_zero h3a0 hsum
    have hcub : (∑ l1 ∈ Finset.Ico 1 (l + 1), ∑ l2 ∈ Finset.Ico 1 l1,
        innerAlgebraicEvenCoeffAux μ fuel (l + 1 - l1) *
          innerAlgebraicEvenCoeffAux μ fuel (l1 - l2) *
          innerAlgebraicEvenCoeffAux μ fuel l2).im = 0 := by
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun l1 _ ↦ ?_
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun l2 _ ↦ im_eq_zero_mul_three
        (innerAlgebraicEvenCoeffAux_im_eq_zero_of_lt hμ fuel (l + 1 - l1))
        (innerAlgebraicEvenCoeffAux_im_eq_zero_of_lt hμ fuel (l1 - l2))
        (innerAlgebraicEvenCoeffAux_im_eq_zero_of_lt hμ fuel l2)
    have hden : ((((2 * (l + 1) + 1) * (2 * (l + 1) + 2) - 6 : ℕ) : ℂ) * (cm μ 1 : ℂ)) =
        (((((2 * (l + 1) + 1) * (2 * (l + 1) + 2) - 6 : ℕ) : ℝ) * cm μ 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hden, Complex.div_ofReal_im, Complex.neg_im, Complex.add_im, Complex.add_im,
      hlin, hquad, hcub]
    norm_num

/-- For `μ < -1 / 4`, every inner algebraic coefficient `a_{2ℓ}^{(0)}` is real
(`Im(a_{2ℓ}^{(0)}) = 0`). -/
theorem innerAlgebraicEvenCoeff_im_eq_zero_of_lt {μ : ℝ} (hμ : μ < -1 / 4) (l : ℕ) :
    (innerAlgebraicEvenCoeff μ l).im = 0 :=
  innerAlgebraicEvenCoeffAux_im_eq_zero_of_lt hμ (l + 1) l

private lemma innerAlgebraicEvenCoeffAux_eq_of_le (μ : ℝ) :
    ∀ (l fuel₁ fuel₂ : ℕ), l + 1 ≤ fuel₁ → l + 1 ≤ fuel₂ →
      innerAlgebraicEvenCoeffAux μ fuel₁ l = innerAlgebraicEvenCoeffAux μ fuel₂ l := by
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro fuel₁ fuel₂ hf₁ hf₂
    rcases l with _ | k <;> rcases fuel₁ with _ | f₁ <;> rcases fuel₂ with _ | f₂
    all_goals try omega
    · simp [innerAlgebraicEvenCoeffAux]
    · simp only [innerAlgebraicEvenCoeffAux]
      have hlin : ∑ n ∈ Finset.Icc 1 (k + 1),
          ((2 : ℂ) / ((2 * n + 2).factorial : ℂ)) * (cm μ (n + 1) : ℂ) *
            innerAlgebraicEvenCoeffAux μ f₁ (k + 1 - n) *
            (((Nat.factorial (2 + 2 * (k + 1)) : ℝ) /
              (Nat.factorial (2 * (k + 1) - 2 * n) : ℝ)) : ℂ) =
          ∑ n ∈ Finset.Icc 1 (k + 1),
          ((2 : ℂ) / ((2 * n + 2).factorial : ℂ)) * (cm μ (n + 1) : ℂ) *
            innerAlgebraicEvenCoeffAux μ f₂ (k + 1 - n) *
            (((Nat.factorial (2 + 2 * (k + 1)) : ℝ) /
              (Nat.factorial (2 * (k + 1) - 2 * n) : ℝ)) : ℂ) :=
        Finset.sum_congr rfl fun n hn ↦ by
          rw [Finset.mem_Icc] at hn
          rw [ih (k + 1 - n) (by omega) f₁ f₂ (by omega) (by omega)]
      have hquad : ∑ l2 ∈ Finset.Ico 1 (k + 1),
          innerAlgebraicEvenCoeffAux μ f₁ l2 * innerAlgebraicEvenCoeffAux μ f₁ (k + 1 - l2) =
          ∑ l2 ∈ Finset.Ico 1 (k + 1),
          innerAlgebraicEvenCoeffAux μ f₂ l2 * innerAlgebraicEvenCoeffAux μ f₂ (k + 1 - l2) :=
        Finset.sum_congr rfl fun l2 hl2 ↦ by
          rw [Finset.mem_Ico] at hl2
          rw [ih l2 (by omega) f₁ f₂ (by omega) (by omega),
            ih (k + 1 - l2) (by omega) f₁ f₂ (by omega) (by omega)]
      have hcub : ∑ l1 ∈ Finset.Ico 1 (k + 1), ∑ l2 ∈ Finset.Ico 1 l1,
          innerAlgebraicEvenCoeffAux μ f₁ (k + 1 - l1) *
            innerAlgebraicEvenCoeffAux μ f₁ (l1 - l2) * innerAlgebraicEvenCoeffAux μ f₁ l2 =
          ∑ l1 ∈ Finset.Ico 1 (k + 1), ∑ l2 ∈ Finset.Ico 1 l1,
          innerAlgebraicEvenCoeffAux μ f₂ (k + 1 - l1) *
            innerAlgebraicEvenCoeffAux μ f₂ (l1 - l2) * innerAlgebraicEvenCoeffAux μ f₂ l2 :=
        Finset.sum_congr rfl fun l1 hl1 ↦ Finset.sum_congr rfl fun l2 hl2 ↦ by
          rw [Finset.mem_Ico] at hl1 hl2
          rw [ih (k + 1 - l1) (by omega) f₁ f₂ (by omega) (by omega),
            ih (l1 - l2) (by omega) f₁ f₂ (by omega) (by omega),
            ih l2 (by omega) f₁ f₂ (by omega) (by omega)]
      rw [hlin, hquad, hcub]

/-- Fuel-free recurrence equation for `a_{2(ℓ+1)}^{(0)}` (`\eqref{eq:recurborel}`, lines
438–442, with the `2 / (2n + 2)!` linear prefactor) for `μ ≠ -1 / 4`. -/
theorem innerAlgebraicEvenCoeff_succ {μ : ℝ} (hμ4 : μ ≠ -1 / 4) (l : ℕ) :
    innerAlgebraicEvenCoeff μ (l + 1) =
      (-(∑ n ∈ Finset.Icc 1 (l + 1),
          ((2 : ℂ) / ((2 * n + 2).factorial : ℂ)) * (cm μ (n + 1) : ℂ) *
            innerAlgebraicEvenCoeff μ (l + 1 - n) *
            (((Nat.factorial (2 + 2 * (l + 1)) : ℝ) /
              (Nat.factorial (2 * (l + 1) - 2 * n) : ℝ)) : ℂ) +
        3 * innerAlgebraicEvenCoeff μ 0 * ∑ l2 ∈ Finset.Ico 1 (l + 1),
          innerAlgebraicEvenCoeff μ l2 * innerAlgebraicEvenCoeff μ (l + 1 - l2) +
        ∑ l1 ∈ Finset.Ico 1 (l + 1), ∑ l2 ∈ Finset.Ico 1 l1,
          innerAlgebraicEvenCoeff μ (l + 1 - l1) *
            innerAlgebraicEvenCoeff μ (l1 - l2) * innerAlgebraicEvenCoeff μ l2)) /
        ((((2 * (l + 1) + 1) * (2 * (l + 1) + 2) - 6 : ℕ) : ℂ) * (cm μ 1 : ℂ)) := by
  have hlhs_ne :
      ((((2 * (l + 1) + 1) * (2 * (l + 1) + 2) - 6 : ℕ) : ℂ) * (cm μ 1 : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (by nlinarith)))
      (Complex.ofReal_ne_zero.mpr (by rw [cm_one]; exact fun h0 ↦ hμ4 (by linarith)))
  have hlin : ∑ n ∈ Finset.Icc 1 (l + 1),
      ((2 : ℂ) / ((2 * n + 2).factorial : ℂ)) * (cm μ (n + 1) : ℂ) *
        innerAlgebraicEvenCoeffAux μ (l + 1) (l + 1 - n) *
        (((Nat.factorial (2 + 2 * (l + 1)) : ℝ) /
          (Nat.factorial (2 * (l + 1) - 2 * n) : ℝ)) : ℂ) =
      ∑ n ∈ Finset.Icc 1 (l + 1),
      ((2 : ℂ) / ((2 * n + 2).factorial : ℂ)) * (cm μ (n + 1) : ℂ) *
        innerAlgebraicEvenCoeff μ (l + 1 - n) *
        (((Nat.factorial (2 + 2 * (l + 1)) : ℝ) /
          (Nat.factorial (2 * (l + 1) - 2 * n) : ℝ)) : ℂ) :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [Finset.mem_Icc] at hn
      rw [innerAlgebraicEvenCoeff,
        innerAlgebraicEvenCoeffAux_eq_of_le μ (l + 1 - n) (l + 1) (l + 1 - n + 1) (by omega) le_rfl]
  have hquad : ∑ l2 ∈ Finset.Ico 1 (l + 1),
      innerAlgebraicEvenCoeffAux μ (l + 1) l2 *
        innerAlgebraicEvenCoeffAux μ (l + 1) (l + 1 - l2) =
      ∑ l2 ∈ Finset.Ico 1 (l + 1),
      innerAlgebraicEvenCoeff μ l2 * innerAlgebraicEvenCoeff μ (l + 1 - l2) :=
    Finset.sum_congr rfl fun l2 hl2 ↦ by
      rw [Finset.mem_Ico] at hl2
      rw [innerAlgebraicEvenCoeff, innerAlgebraicEvenCoeff,
        innerAlgebraicEvenCoeffAux_eq_of_le μ l2 (l + 1) (l2 + 1) (by omega) le_rfl,
        innerAlgebraicEvenCoeffAux_eq_of_le μ (l + 1 - l2) (l + 1) (l + 1 - l2 + 1)
          (by omega) le_rfl]
  have hcub : ∑ l1 ∈ Finset.Ico 1 (l + 1), ∑ l2 ∈ Finset.Ico 1 l1,
      innerAlgebraicEvenCoeffAux μ (l + 1) (l + 1 - l1) *
        innerAlgebraicEvenCoeffAux μ (l + 1) (l1 - l2) *
        innerAlgebraicEvenCoeffAux μ (l + 1) l2 =
      ∑ l1 ∈ Finset.Ico 1 (l + 1), ∑ l2 ∈ Finset.Ico 1 l1,
      innerAlgebraicEvenCoeff μ (l + 1 - l1) *
        innerAlgebraicEvenCoeff μ (l1 - l2) * innerAlgebraicEvenCoeff μ l2 :=
    Finset.sum_congr rfl fun l1 hl1 ↦ Finset.sum_congr rfl fun l2 hl2 ↦ by
      rw [Finset.mem_Ico] at hl1 hl2
      rw [innerAlgebraicEvenCoeff, innerAlgebraicEvenCoeff, innerAlgebraicEvenCoeff,
        innerAlgebraicEvenCoeffAux_eq_of_le μ (l + 1 - l1) (l + 1) (l + 1 - l1 + 1)
          (by omega) le_rfl,
        innerAlgebraicEvenCoeffAux_eq_of_le μ (l1 - l2) (l + 1) (l1 - l2 + 1) (by omega) le_rfl,
        innerAlgebraicEvenCoeffAux_eq_of_le μ l2 (l + 1) (l2 + 1) (by omega) le_rfl]
  refine eq_div_of_mul_eq hlhs_ne ?_
  rw [innerAlgebraicEvenCoeff, innerAlgebraicEvenCoeffAux]
  rw [div_mul_cancel₀ _ hlhs_ne, hlin, hquad, hcub, innerAlgebraicEvenCoeff_zero]

/-- Explicit `ℓ = 1` inner algebraic coefficient `a₂^{(0)} = i √2 (1 + 16 μ) / (3 β)` matching
`\eqref{e:q1nearzs}` (`\eqref{eq:recurborel}`, lines 235, 440, 658). -/
theorem innerAlgebraicEvenCoeff_one {μ : ℝ} (hμ : -1 / 4 < μ) :
    innerAlgebraicEvenCoeff μ 1 =
      Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) / (3 * (beta μ : ℂ)) := by
  rw [innerAlgebraicEvenCoeff_succ hμ.ne' 0]
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  have hcm1 : (cm μ 1 : ℂ) = (beta μ : ℂ) ^ 2 := by
    exact_mod_cast (by rw [cm_one, beta_sq hμ.le] : cm μ 1 = (beta μ) ^ 2)
  have hcm2 : (cm μ 2 : ℂ) = 1 + 16 * (μ : ℂ) := by exact_mod_cast cm_two μ
  simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self,
    Finset.sum_empty, mul_zero, add_zero, innerAlgebraicEvenCoeff_zero_of_ge hμ.le, hcm1, hcm2]
  norm_num [Nat.factorial]
  field_simp
  ring

/-- The unscaled linear term printed in `Main_ArXiv.tex` `\eqref{eq:recurborel}` (omitting
`2 / (2n + 2)!`) yields `4 i √2 (1 + 16 μ) / β` at `ℓ = 1`, disagreeing with
`innerAlgebraicEvenCoeff μ 1` whenever `-1 / 4 < μ` and `μ ≠ -1 / 16`. -/
theorem innerAlgebraicEvenCoeff_one_ne_unscaled {μ : ℝ} (hμ : -1 / 4 < μ)
    (hμ16 : μ ≠ -1 / 16) :
    -((cm μ 2 : ℂ) * innerAlgebraicEvenCoeff μ 0 *
        (((Nat.factorial 4 : ℝ) / (Nat.factorial 0 : ℝ)) : ℂ)) /
        ((((3 * 4 - 6 : ℕ) : ℂ) * (cm μ 1 : ℂ))) ≠
      innerAlgebraicEvenCoeff μ 1 := by
  rw [innerAlgebraicEvenCoeff_one hμ, innerAlgebraicEvenCoeff_zero_of_ge hμ.le]
  have hb : (beta μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne_zero hμ)
  have hrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have h16 : (1 + 16 * (μ : ℂ)) ≠ 0 := fun h0 ↦ hμ16 <| by
    have hr : 1 + 16 * μ = 0 := Complex.ofReal_eq_zero.mp (by push_cast; exact h0)
    linarith
  have hcm1 : (cm μ 1 : ℂ) = (beta μ : ℂ) ^ 2 := by
    exact_mod_cast (by rw [cm_one, beta_sq hμ.le] : cm μ 1 = (beta μ) ^ 2)
  have hcm2 : (cm μ 2 : ℂ) = 1 + 16 * (μ : ℂ) := by exact_mod_cast cm_two μ
  rw [hcm1, hcm2]
  norm_num [Nat.factorial]
  intro heq
  have hmul := congrArg (fun z : ℂ ↦ z * (6 * (beta μ : ℂ) ^ 2)) heq
  have hsimp : ((1 + 16 * (μ : ℂ)) * (Complex.I * (Real.sqrt 2 : ℂ) * (beta μ : ℂ)) * 24) /
      (6 * (beta μ : ℂ) ^ 2) * (6 * (beta μ : ℂ) ^ 2) =
      Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) * (beta μ : ℂ) * 24 := by
    field_simp
  have hrhs : Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) / (3 * (beta μ : ℂ)) *
      (6 * (beta μ : ℂ) ^ 2) =
      Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) * (beta μ : ℂ) * 2 := by
    field_simp; ring
  rw [hsimp, hrhs] at hmul
  have hdiff : Complex.I * (Real.sqrt 2 : ℂ) * (1 + 16 * (μ : ℂ)) * (beta μ : ℂ) * 22 = 0 := by
    linear_combination hmul
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hrt2) h16) hb)
    (by norm_num)) hdiff

/-- Square of `a₀^{(0)} = -i √2 β_ℂ` equals `-2 c₁` for all `μ : ℝ`. -/
theorem innerAlgebraicEvenCoeff_zero_sq (μ : ℝ) :
    (innerAlgebraicEvenCoeff μ 0) ^ 2 = -2 * (cm μ 1 : ℂ) := by
  rw [innerAlgebraicEvenCoeff_zero]
  have hrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hcm1 : (cm μ 1 : ℂ) = (betaC μ) ^ 2 := by
    rw [betaC_sq]
    exact_mod_cast cm_one μ
  rw [hcm1, mul_pow, mul_pow, neg_sq, Complex.I_sq, hrt2]
  ring

/-- Exact `n`-th complex derivative of `z ↦ z⁻¹ ^ (k + 1)` away from the origin. -/
theorem iteratedDeriv_inv_pow (n k : ℕ) {η : ℂ} (hη : η ≠ 0) :
    iteratedDeriv n (fun z : ℂ ↦ z⁻¹ ^ (k + 1)) η =
      (-1 : ℂ) ^ n * ((Nat.factorial (k + n) : ℂ) / (Nat.factorial k : ℂ)) *
        η⁻¹ ^ (k + n + 1) := by
  induction n generalizing η with
  | zero =>
    have hfk : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp [div_self hfk]
  | succ n ih =>
    have hev : iteratedDeriv n (fun z : ℂ ↦ z⁻¹ ^ (k + 1)) =ᶠ[nhds η]
        fun z : ℂ ↦ (-1 : ℂ) ^ n * ((Nat.factorial (k + n) : ℂ) / (Nat.factorial k : ℂ)) *
          z⁻¹ ^ (k + n + 1) := by
      filter_upwards [eventually_ne_nhds hη] with z hz using ih hz
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hpow : HasDerivAt (fun z : ℂ ↦ z⁻¹ ^ (k + n + 1))
        (-((k + n + 1 : ℕ) : ℂ) * η⁻¹ ^ (k + n + 2)) η := by
      convert (hasDerivAt_inv hη).pow (k + n + 1) using 1
      rw [Nat.add_sub_cancel, pow_add]
      field_simp [hη]
    rw [(hpow.const_mul ((-1 : ℂ) ^ n *
      ((Nat.factorial (k + n) : ℂ) / (Nat.factorial k : ℂ)))).deriv]
    rw [show k + (n + 1) = k + n + 1 by omega, Nat.factorial_succ (k + n), pow_succ]
    push_cast
    ring

/-- Linear-operator Laurent coefficient match at order `η⁻¹ ^ (2k + 3)` for `n ≤ k` (applied to
`1 ≤ n ≤ k` in `\eqref{eq:recurborel}`):
`2 (c_{n+1} / (2(n+1))!) d^{2(n+1)}/dη^{2(n+1)} (a_{k-n} η^{-(2(k-n)+1)})` matches the
`n`-th summand of `\eqref{eq:recurborel}` with exact prefactor `2 / (2n + 2)!`. -/
theorem inner_laurent_ode_coeff_match (μ : ℝ) (a : ℕ → ℂ) {n k : ℕ}
    (hnk : n ≤ k) {η : ℂ} (hη : η ≠ 0) :
    2 * ((cm μ (n + 1) : ℂ) / ((2 * (n + 1)).factorial : ℂ)) *
        iteratedDeriv (2 * (n + 1)) (fun z : ℂ ↦ a (k - n) * z⁻¹ ^ (2 * (k - n) + 1)) η =
      ((2 : ℂ) / ((2 * n + 2).factorial : ℂ)) * (cm μ (n + 1) : ℂ) * a (k - n) *
        (((Nat.factorial (2 + 2 * k) : ℝ) / (Nat.factorial (2 * k - 2 * n) : ℝ)) : ℂ) *
        η⁻¹ ^ (2 * k + 3) := by
  have hc : ContDiffAt ℂ (2 * (n + 1)) (fun z : ℂ ↦ z⁻¹ ^ (2 * (k - n) + 1)) η := by
    fun_prop (disch := exact hη)
  rw [iteratedDeriv_const_mul (a (k - n)) hc, iteratedDeriv_inv_pow (2 * (n + 1)) (2 * (k - n)) hη]
  have heven : (-1 : ℂ) ^ (2 * (n + 1)) = 1 := Even.neg_one_pow ⟨n + 1, by ring⟩
  have h1 : 2 * (k - n) + 2 * (n + 1) = 2 + 2 * k := by omega
  have h2 : 2 * (k - n) = 2 * k - 2 * n := by omega
  have h3 : 2 + 2 * k + 1 = 2 * k + 3 := by omega
  have h4 : 2 * (n + 1) = 2 * n + 2 := by omega
  rw [heven, h1, h2, h3, h4]
  push_cast
  ring

/-- Leading `n = 0` (`c₁ / 2!`) linear-operator Laurent term at order `η⁻¹ ^ (2k + 3)`:
`2 (c₁ / 2) d²/dη² (a_k η^{-(2k+1)}) = (2k+1)(2k+2) c₁ a_k η^{-(2k+3)}`. -/
theorem inner_laurent_ode_coeff_match_zero (μ : ℝ) (a : ℕ → ℂ) (k : ℕ) {η : ℂ} (hη : η ≠ 0) :
    2 * ((cm μ 1 : ℂ) / 2) * iteratedDeriv 2 (fun z : ℂ ↦ a k * z⁻¹ ^ (2 * k + 1)) η =
      (((2 * k + 1) * (2 * k + 2) : ℕ) : ℂ) * (cm μ 1 : ℂ) * a k * η⁻¹ ^ (2 * k + 3) := by
  have hc : ContDiffAt ℂ 2 (fun z : ℂ ↦ z⁻¹ ^ (2 * k + 1)) η := by
    fun_prop (disch := exact hη)
  rw [iteratedDeriv_const_mul (a k) hc, iteratedDeriv_inv_pow 2 (2 * k) hη]
  have hfac : ((2 * k + 2).factorial : ℂ) / ((2 * k).factorial : ℂ) =
      (((2 * k + 1) * (2 * k + 2) : ℕ) : ℂ) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ (2 * k + 1),
      Nat.factorial_succ (2 * k)]
    have hne : ((2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp [hne]
  rw [show (-1 : ℂ) ^ 2 = 1 by norm_num, one_mul, hfac, show 2 * k + 2 + 1 = 2 * k + 3 by omega]
  ring

/-- Coefficient of `η⁻¹ ^ (2m + 3)` in `(∑ l ∈ Finset.range (k + 1), a l * η⁻¹ ^ (2l + 1)) ^ 3`.
-/
def truncatedLaurentCubicCoeff (a : ℕ → ℂ) (k m : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1),
    (if j ≤ k then a j else 0) *
    (if i - j ≤ k then a (i - j) else 0) *
    (if m - i ≤ k then a (m - i) else 0)

theorem truncatedLaurentCubicCoeff_def (a : ℕ → ℂ) (k m : ℕ) :
    truncatedLaurentCubicCoeff a k m =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1),
        (if j ≤ k then a j else 0) *
        (if i - j ≤ k then a (i - j) else 0) *
        (if m - i ≤ k then a (m - i) else 0) := by
  rw [truncatedLaurentCubicCoeff]

private lemma poly_truncated_coeff (a : ℕ → ℂ) (k m : ℕ) :
    (∑ l ∈ Finset.range (k + 1), Polynomial.C (a l) * Polynomial.X ^ l).coeff m =
      if m ≤ k then a m else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m ≤ k
  · simp only [hm, ↓reduceIte]
    rw [Finset.sum_eq_single m (fun l _ hl ↦ by simp [Ne.symm hl])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
    simp
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

private lemma poly_truncated_cube_coeff (a : ℕ → ℂ) (k m : ℕ) :
    ((∑ l ∈ Finset.range (k + 1), Polynomial.C (a l) * Polynomial.X ^ l) ^ 3).coeff m =
      truncatedLaurentCubicCoeff a k m := by
  let P : Polynomial ℂ := ∑ l ∈ Finset.range (k + 1), Polynomial.C (a l) * Polynomial.X ^ l
  change (P ^ 3).coeff m = _
  rw [pow_three, ← mul_assoc, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ (P * P).coeff x * P.coeff y),
    truncatedLaurentCubicCoeff_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ P.coeff x * P.coeff y),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [poly_truncated_coeff, poly_truncated_coeff, poly_truncated_coeff]

/-- Exact finite Laurent expansion of `(∑ l ∈ Finset.range (k + 1), a l * η⁻¹ ^ (2l + 1)) ^ 3`
in powers `η⁻¹ ^ (2m + 3)`. -/
theorem laurent_sum_cube_eq (a : ℕ → ℂ) (k : ℕ) (η : ℂ) :
    (∑ l ∈ Finset.range (k + 1), a l * η⁻¹ ^ (2 * l + 1)) ^ 3 =
      ∑ m ∈ Finset.range (3 * k + 1), truncatedLaurentCubicCoeff a k m * η⁻¹ ^ (2 * m + 3) := by
  let P : Polynomial ℂ := ∑ l ∈ Finset.range (k + 1), Polynomial.C (a l) * Polynomial.X ^ l
  have hP_deg : P.natDegree ≤ k := Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl ↦ by
    rw [Finset.mem_range] at hl
    exact (Polynomial.natDegree_C_mul_X_pow_le (a l) l).trans (by omega)
  have hP3_deg : (P ^ 3).natDegree < 3 * k + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 3 hP_deg)) (by omega)
  have hsum : ∑ l ∈ Finset.range (k + 1), a l * η⁻¹ ^ (2 * l + 1) =
      η⁻¹ * P.eval (η⁻¹ ^ 2) := by
    dsimp [P]
    rw [← Polynomial.coe_evalRingHom (η⁻¹ ^ 2), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul, show 2 * l + 1 = 1 + 2 * l by omega,
      pow_add, pow_one]
    ring
  rw [hsum, mul_pow, ← Polynomial.eval_pow, Polynomial.eval_eq_sum_range' hP3_deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [poly_truncated_cube_coeff, ← pow_mul, show 2 * m + 3 = 3 + 2 * m by omega, pow_add]
  ring

/-- Uniqueness of Laurent coefficients in `laurent_sum_cube_eq`: any sequence matching the finite
cubic Laurent expansion on `ℂ \ {0}` agrees with `truncatedLaurentCubicCoeff a k m`. -/
theorem laurent_sum_cube_coeff_unique (a c : ℕ → ℂ) (k : ℕ)
    (hc : ∀ η : ℂ, η ≠ 0 →
      (∑ l ∈ Finset.range (k + 1), a l * η⁻¹ ^ (2 * l + 1)) ^ 3 =
        ∑ m ∈ Finset.range (3 * k + 1), c m * η⁻¹ ^ (2 * m + 3))
    {m : ℕ} (hm : m < 3 * k + 1) :
    c m = truncatedLaurentCubicCoeff a k m := by
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (3 * k + 1),
    Polynomial.C (c j - truncatedLaurentCubicCoeff a k j) * Polynomial.X ^ (2 * j + 3)
  have hQ_zero : ∀ w : ℂ, Q.eval w = (0 : Polynomial ℂ).eval w := by
    intro w
    rw [Polynomial.eval_zero]
    dsimp [Q]
    rw [← Polynomial.coe_evalRingHom w, map_sum]
    by_cases hw : w = 0
    · subst hw
      exact Finset.sum_eq_zero fun j _ ↦ by simp [zero_pow (by omega : 2 * j + 3 ≠ 0)]
    · have heq := hc w⁻¹ (inv_ne_zero hw)
      rw [laurent_sum_cube_eq, inv_inv] at heq
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact heq.symm
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff (2 * m + 3)) (Polynomial.funext hQ_zero)
  simp only [Polynomial.coeff_zero] at hcoeff
  have hQm : Q.coeff (2 * m + 3) = c m - truncatedLaurentCubicCoeff a k m := by
    dsimp [Q]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m
      (fun j _ hj ↦ by
        rw [Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))
      (fun hnot ↦ absurd (Finset.mem_range.mpr hm) hnot),
      Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [hQm] at hcoeff
  exact sub_eq_zero.mp hcoeff

/-- Explicit simplification of `truncatedLaurentCubicCoeff a k m` when `m ≤ k`. -/
theorem truncatedLaurentCubicCoeff_eq_of_le (a : ℕ → ℂ) {k m : ℕ} (hmk : m ≤ k) :
    truncatedLaurentCubicCoeff a k m =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1), a j * a (i - j) * a (m - i) := by
  rw [truncatedLaurentCubicCoeff_def]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hi hj
  simp [show j ≤ k by omega, show i - j ≤ k by omega, show m - i ≤ k by omega]

private lemma sum_range_double_split (a : ℕ → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (i + 1), a j * a (i - j) * a (k - i)) =
      3 * a 0 ^ 2 * a k +
        3 * a 0 * ∑ l2 ∈ Finset.Ico 1 k, a l2 * a (k - l2) +
        ∑ l1 ∈ Finset.Ico 1 k, ∑ l2 ∈ Finset.Ico 1 l1, a (k - l1) * a (l1 - l2) * a l2 := by
  have hsplit_i : ∑ i ∈ Finset.range (k + 1),
      (∑ j ∈ Finset.range (i + 1), a j * a (i - j) * a (k - i)) =
      a 0 * a 0 * a k +
        (∑ i ∈ Finset.Ico 1 k, ∑ j ∈ Finset.range (i + 1), a j * a (i - j) * a (k - i)) +
        ∑ j ∈ Finset.range (k + 1), a j * a (k - j) * a 0 := by
    rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hk,
      Finset.sum_range_one]
    simp only [tsub_zero, tsub_self]
  have h_top : ∑ j ∈ Finset.range (k + 1), a j * a (k - j) * a 0 =
      2 * a 0 ^ 2 * a k + a 0 * ∑ l2 ∈ Finset.Ico 1 k, a l2 * a (k - l2) := by
    rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hk]
    simp only [tsub_zero, tsub_self]
    rw [Finset.mul_sum, Finset.sum_congr rfl fun l2 _ ↦ show a l2 * a (k - l2) * a 0 =
      a 0 * (a l2 * a (k - l2)) by ring]
    ring
  have h_mid : (∑ i ∈ Finset.Ico 1 k, ∑ j ∈ Finset.range (i + 1), a j * a (i - j) * a (k - i)) =
      2 * a 0 * ∑ l2 ∈ Finset.Ico 1 k, a l2 * a (k - l2) +
        ∑ l1 ∈ Finset.Ico 1 k, ∑ l2 ∈ Finset.Ico 1 l1, a (k - l1) * a (l1 - l2) * a l2 := by
    have hinner : ∀ i ∈ Finset.Ico 1 k,
        (∑ j ∈ Finset.range (i + 1), a j * a (i - j) * a (k - i)) =
          2 * a 0 * (a i * a (k - i)) +
            ∑ l2 ∈ Finset.Ico 1 i, a (k - i) * a (i - l2) * a l2 := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hi.1]
      simp only [tsub_zero, tsub_self]
      rw [Finset.sum_congr rfl fun l2 _ ↦ show a l2 * a (i - l2) * a (k - i) =
        a (k - i) * a (i - l2) * a l2 by ring]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit_i, h_top, h_mid]
  ring

/-- Decomposition of the `η⁻¹ ^ (2k + 3)` cubic Laurent coefficient (`1 ≤ k`) into the diagonal
`3 a₀² a_k` term, the quadratic cross sum, and the strict double cubic sum of
`\eqref{eq:recurborel}`. -/
theorem truncatedLaurentCubicCoeff_self_decomp (a : ℕ → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    truncatedLaurentCubicCoeff a k k =
      3 * a 0 ^ 2 * a k +
        3 * a 0 * ∑ l2 ∈ Finset.Ico 1 k, a l2 * a (k - l2) +
        ∑ l1 ∈ Finset.Ico 1 k, ∑ l2 ∈ Finset.Ico 1 l1, a (k - l1) * a (l1 - l2) * a l2 := by
  rw [truncatedLaurentCubicCoeff_eq_of_le a le_rfl]
  exact sum_range_double_split a hk

/-- Exact derivation of `\eqref{eq:recurborel}` from `\eqref{e:innereq3}`: combining the `n = 0`
and `1 ≤ n ≤ k` linear derivative terms at order `η⁻¹ ^ (2k + 3)` with the `η⁻¹ ^ (2k + 3)`
cubic Laurent coefficient (`1 ≤ k`, `a 0 = innerAlgebraicEvenCoeff μ 0`). -/
theorem inner_laurent_ode_balance_eq (μ : ℝ) (a : ℕ → ℂ)
    (ha0 : a 0 = innerAlgebraicEvenCoeff μ 0) {k : ℕ} (hk : 1 ≤ k) {η : ℂ} (hη : η ≠ 0) :
    2 * ((cm μ 1 : ℂ) / 2) * iteratedDeriv 2 (fun z : ℂ ↦ a k * z⁻¹ ^ (2 * k + 1)) η +
      (∑ n ∈ Finset.Icc 1 k,
        2 * ((cm μ (n + 1) : ℂ) / ((2 * (n + 1)).factorial : ℂ)) *
          iteratedDeriv (2 * (n + 1)) (fun z : ℂ ↦ a (k - n) * z⁻¹ ^ (2 * (k - n) + 1)) η) +
      truncatedLaurentCubicCoeff a k k * η⁻¹ ^ (2 * k + 3) =
      (((((2 * k + 1) * (2 * k + 2) - 6 : ℕ) : ℂ) * (cm μ 1 : ℂ) * a k +
        ∑ n ∈ Finset.Icc 1 k,
          ((2 : ℂ) / ((2 * n + 2).factorial : ℂ)) * (cm μ (n + 1) : ℂ) * a (k - n) *
            (((Nat.factorial (2 + 2 * k) : ℝ) / (Nat.factorial (2 * k - 2 * n) : ℝ)) : ℂ) +
        3 * a 0 * ∑ l2 ∈ Finset.Ico 1 k, a l2 * a (k - l2) +
        ∑ l1 ∈ Finset.Ico 1 k, ∑ l2 ∈ Finset.Ico 1 l1, a (k - l1) * a (l1 - l2) * a l2)) *
        η⁻¹ ^ (2 * k + 3) := by
  rw [inner_laurent_ode_coeff_match_zero μ a k hη, truncatedLaurentCubicCoeff_self_decomp a hk]
  have hlin : ∑ n ∈ Finset.Icc 1 k,
      2 * ((cm μ (n + 1) : ℂ) / ((2 * (n + 1)).factorial : ℂ)) *
        iteratedDeriv (2 * (n + 1)) (fun z : ℂ ↦ a (k - n) * z⁻¹ ^ (2 * (k - n) + 1)) η =
      (∑ n ∈ Finset.Icc 1 k,
        ((2 : ℂ) / ((2 * n + 2).factorial : ℂ)) * (cm μ (n + 1) : ℂ) * a (k - n) *
          (((Nat.factorial (2 + 2 * k) : ℝ) / (Nat.factorial (2 * k - 2 * n) : ℝ)) : ℂ)) *
        η⁻¹ ^ (2 * k + 3) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun n hn ↦ by
      rw [Finset.mem_Icc] at hn
      exact inner_laurent_ode_coeff_match μ a hn.2 hη
  have hsub : (((2 * k + 1) * (2 * k + 2) - 6 : ℕ) : ℂ) =
      (((2 * k + 1) * (2 * k + 2) : ℕ) : ℂ) - 6 := by
    have hge : 6 ≤ (2 * k + 1) * (2 * k + 2) := by nlinarith
    rw [Nat.cast_sub hge]
    norm_num
  have ha0_sq : a 0 ^ 2 = -2 * (cm μ 1 : ℂ) := by
    rw [ha0, innerAlgebraicEvenCoeff_zero_sq μ]
  rw [hlin, hsub, ha0_sq]
  ring

/-- For `μ ≠ -1 / 4`, `innerAlgebraicEvenCoeff μ` annihilates the exact `η⁻¹ ^ (2k + 3)` ODE
residual of `\eqref{e:innereq3}` for every `k ≥ 1`. -/
theorem innerAlgebraicEvenCoeff_solves_laurent_ode {μ : ℝ} (hμ : μ ≠ -1 / 4) {k : ℕ}
    (hk : 1 ≤ k) {η : ℂ} (hη : η ≠ 0) :
    2 * ((cm μ 1 : ℂ) / 2) *
        iteratedDeriv 2 (fun z : ℂ ↦ innerAlgebraicEvenCoeff μ k * z⁻¹ ^ (2 * k + 1)) η +
      (∑ n ∈ Finset.Icc 1 k,
        2 * ((cm μ (n + 1) : ℂ) / ((2 * (n + 1)).factorial : ℂ)) *
          iteratedDeriv (2 * (n + 1))
            (fun z : ℂ ↦ innerAlgebraicEvenCoeff μ (k - n) * z⁻¹ ^ (2 * (k - n) + 1)) η) +
      truncatedLaurentCubicCoeff (innerAlgebraicEvenCoeff μ) k k * η⁻¹ ^ (2 * k + 3) = 0 := by
  rcases k with _ | l
  · omega
  · rw [inner_laurent_ode_balance_eq μ (innerAlgebraicEvenCoeff μ) rfl hk hη,
      innerAlgebraicEvenCoeff_succ hμ l]
    have hlhs_ne : ((((2 * (l + 1) + 1) * (2 * (l + 1) + 2) - 6 : ℕ) : ℂ) * (cm μ 1 : ℂ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (by nlinarith)))
        (Complex.ofReal_ne_zero.mpr (by rw [cm_one]; exact fun h0 ↦ hμ (by linarith)))
    rw [mul_div_cancel₀ _ hlhs_ne]
    ring

end

end Papers.arxiv_2506_21120
