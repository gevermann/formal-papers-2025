module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Three-parameter
   generalizations of formulas due to Guillera", arXiv:2502.15249,
   https://arxiv.org/abs/2502.15249, DOI: https://doi.org/10.1007/s11139-026-01417-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Three-Parameter Generalizations of Guillera's Formulas

This module defines the real-indexed Pochhammer symbol, hypergeometric bracket notation,
Campbell's bivariate summand `F(n, k)`, its Wilf--Zeilberger rational certificate `R(n, k)` and
pole-cancelled companion `G(n, k)`, the recursion functions `p₁, p₂, r₁, r₂, r₃, r₄`, and the
accelerated series terms for Theorem 1 and Theorem 2 of Campbell (`arXiv:2502.15249`).

## Main declarations

* `Papers.arxiv_2502_15249.pochhammer`: real-indexed Pochhammer symbol `(a)_x = Γ(a + x) / Γ(a)`.
* `Papers.arxiv_2502_15249.hypergeomBracket`: hypergeometric bracket quotient `[num ; den]_x`.
* `Papers.arxiv_2502_15249.F`, `Papers.arxiv_2502_15249.f` (with `_def`/`_eq` APIs): summand and
  sum `f(n, b)`.
* `Papers.arxiv_2502_15249.R`, `Papers.arxiv_2502_15249.G`,
  `Papers.arxiv_2502_15249.p₁` (`p₁_def`), `Papers.arxiv_2502_15249.p₂` (`p₂_def`),
  `Papers.arxiv_2502_15249.r₁` (`r₁_def`), `Papers.arxiv_2502_15249.r₂` (`r₂_def`),
  `Papers.arxiv_2502_15249.Rcal` (`Rcal_def`), `Papers.arxiv_2502_15249.thm1Term`
  (`thm1Term_def`, `thm1Term_eq`): Theorem 1 certificate and summand.
* `Papers.arxiv_2502_15249.q₁` (`q₁_def`), `Papers.arxiv_2502_15249.q₂` (`q₂_def`),
  `Papers.arxiv_2502_15249.s₁` (`s₁_def`), `Papers.arxiv_2502_15249.s₂` (`s₂_def`),
  `Papers.arxiv_2502_15249.r₃` (`r₃_def`), `Papers.arxiv_2502_15249.r₄` (`r₄_def`),
  `Papers.arxiv_2502_15249.r₄Literal` (`r₄Literal_def`),
  `Papers.arxiv_2502_15249.thm2TermLiteral`, `Papers.arxiv_2502_15249.thm2Term`:
  Theorem 2 double-acceleration certificate, literal printed term, and repaired 4-denominator term.

## Source correspondence

* `main.tex` (`arXiv:2502.15249`):
  - Section 1 (`L69-74`): `pochhammer`, `hypergeomBracket`.
  - Section 3 (`L399-451`): `F`, `f`, `R`, `G`, `p₁`, `p₂`, `r₁`, `r₂`,
    `Rcal`, `thm1Term`.
  - Subsection 3.1 (`L593-647`): `q₁`, `q₂`, `s₁`, `s₂`, `r₃`, `r₄`,
    `r₄Literal`, `thm2TermLiteral`, `thm2Term`.

## Formalization Notes

* In `main.tex:624`, the second hypergeometric bracket of Theorem 2 prints a single denominator
  parameter `n + j - a + 2` (`thm2TermLiteral`) rather than four copies (`thm2Term`).
* In `main.tex:643`, `r_4(n, b)` prints `+ r_2(n, b) r_3(n + 1, b)` (`r₄Literal`) rather than
  `- r_2(n, b) r_3(n + 1, b)` (`r₄`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_15249

/-- Real-indexed Pochhammer symbol `(a)_x := Γ(a + x) / Γ(a)`. -/
def pochhammer (a x : ℝ) : ℝ :=
  Real.Gamma (a + x) / Real.Gamma a

/-- Definitional unfolding of `pochhammer`. -/
theorem pochhammer_def (a x : ℝ) :
    pochhammer a x = Real.Gamma (a + x) / Real.Gamma a := by rfl

/-- Universal reciprocal Gamma shift identity `1 / Γ(s) = s * (1 / Γ(s + 1))` on `ℝ`. -/
theorem inv_Gamma_eq_self_mul_inv_Gamma_add_one (s : ℝ) :
    (Real.Gamma s)⁻¹ = s * (Real.Gamma (s + 1))⁻¹ := by
  by_cases hs : s = 0
  · subst hs; simp [Real.Gamma_zero]
  · rw [Real.Gamma_add_one hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

/-- At shift `0`, `(a)_0 = 1` whenever `Γ(a) ≠ 0`. -/
theorem pochhammer_zero_of_ne_zero {a : ℝ} (ha : Real.Gamma a ≠ 0) :
    pochhammer a 0 = 1 := by
  rw [pochhammer_def, add_zero, div_self ha]

/-- At `x = 1`, `(a)_1 = a` whenever `a ≠ 0` and `Γ(a) ≠ 0`. -/
theorem pochhammer_one {a : ℝ} (ha0 : a ≠ 0) (ha : Real.Gamma a ≠ 0) :
    pochhammer a 1 = a := by
  rw [pochhammer_def, Real.Gamma_add_one ha0, mul_div_cancel_right₀ _ ha]

/-- Right unit-step recurrence `(a)_{x + 1} = (a + x) * (a)_x` whenever `a + x ≠ 0`. -/
theorem pochhammer_add_one_right (a x : ℝ) (hax : a + x ≠ 0) :
    pochhammer a (x + 1) = (a + x) * pochhammer a x := by
  rw [pochhammer_def, pochhammer_def, ← add_assoc, Real.Gamma_add_one hax, mul_div_assoc]

/-- Left unit-step identity `(a)_{x + 1} = a * (a + 1)_x` unconditionally on `ℝ`. -/
theorem pochhammer_add_one_left (a x : ℝ) :
    pochhammer a (x + 1) = a * pochhammer (a + 1) x := by
  rw [pochhammer_def, pochhammer_def, show a + (x + 1) = a + 1 + x by ring]
  by_cases ha : a = 0
  · simp [ha, Real.Gamma_zero]
  · rw [Real.Gamma_add_one ha, ← mul_div_assoc, mul_div_mul_left _ _ ha]

/-- Additive shift `(a)_{x + y} = (a)_x * (a + x)_y` whenever `Γ(a + x) ≠ 0`. -/
theorem pochhammer_add (a x y : ℝ) (hax : Real.Gamma (a + x) ≠ 0) :
    pochhammer a (x + y) = pochhammer a x * pochhammer (a + x) y := by
  rw [pochhammer_def, pochhammer_def, pochhammer_def, ← add_assoc]
  field_simp [hax]

/-- Evaluation at `-1`: `(a)_{-1} = (a - 1)⁻¹` whenever `Γ(a) ≠ 0`. -/
theorem pochhammer_neg_one {a : ℝ} (ha : Real.Gamma a ≠ 0) :
    pochhammer a (-1) = (a - 1)⁻¹ := by
  rw [pochhammer_def, ← sub_eq_add_neg]
  by_cases ha1 : a - 1 = 0
  · have ha' : a = 1 := sub_eq_zero.mp ha1
    subst ha'; simp [Real.Gamma_zero]
  · have hG : Real.Gamma a = (a - 1) * Real.Gamma (a - 1) := by
      simpa [sub_add_cancel] using Real.Gamma_add_one ha1
    have hGm1 : Real.Gamma (a - 1) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hG
      exact ha hG
    rw [hG, div_mul_eq_div_div, div_right_comm, div_self hGm1, one_div]

/-- Universal reciprocal Pochhammer recurrence `(a)_x⁻¹ = (a + x) * (a)_{x + 1}⁻¹`, valid
unconditionally on `ℝ` (even when `a + x ∈ -ℕ`). -/
theorem inv_pochhammer_eq_add_mul_inv_add_one (a x : ℝ) :
    (pochhammer a x)⁻¹ = (a + x) * (pochhammer a (x + 1))⁻¹ := by
  rw [pochhammer_def, pochhammer_def, inv_div, inv_div,
    show Real.Gamma a / Real.Gamma (a + x) = Real.Gamma a * (Real.Gamma (a + x))⁻¹ by rfl,
    inv_Gamma_eq_self_mul_inv_Gamma_add_one (a + x), ← add_assoc]
  ring

/-- Nonvanishing of `pochhammer a x` when `Γ(a) ≠ 0` and `Γ(a + x) ≠ 0`. -/
theorem pochhammer_ne_zero {a x : ℝ} (ha : Real.Gamma a ≠ 0) (hax : Real.Gamma (a + x) ≠ 0) :
    pochhammer a x ≠ 0 :=
  div_ne_zero hax ha

/-- Positivity of `pochhammer a x` when `0 < a` and `0 < a + x`. -/
theorem pochhammer_pos {a x : ℝ} (ha : 0 < a) (hax : 0 < a + x) :
    0 < pochhammer a x :=
  div_pos (Real.Gamma_pos_of_pos hax) (Real.Gamma_pos_of_pos ha)

/-- Bridge to Mathlib's polynomial rising factorial `ascPochhammer` at `n : ℕ`. -/
theorem pochhammer_natCast (a : ℝ) (n : ℕ) (ha : Real.Gamma a ≠ 0) :
    pochhammer a (n : ℝ) = (ascPochhammer ℝ n).eval a := by
  have hnp : ∀ k : ℕ, a ≠ -(k : ℝ) := fun k hk ↦ ha (hk ▸ Real.Gamma_neg_nat_eq_zero k)
  rw [pochhammer_def, Real.Gamma_add_nat_div_Gamma_eq a hnp]

/-- Hypergeometric bracket `[α₁, ..., α_p ; β₁, ..., β_q]_x` from Campbell (`L70-74`). -/
def hypergeomBracket (num den : List ℝ) (x : ℝ) : ℝ :=
  (num.map fun a ↦ pochhammer a x).prod / (den.map fun b ↦ pochhammer b x).prod

/-- Definitional unfolding of `hypergeomBracket`. -/
theorem hypergeomBracket_def (num den : List ℝ) (x : ℝ) :
    hypergeomBracket num den x =
      (num.map fun a ↦ pochhammer a x).prod / (den.map fun b ↦ pochhammer b x).prod := by rfl

@[simp]
theorem hypergeomBracket_nil (x : ℝ) : hypergeomBracket [] [] x = 1 := by
  simp [hypergeomBracket_def]

/-- Evaluation of `[num ; den]_x` with 4 identical numerator and denominator parameters. -/
theorem hypergeomBracket_four_four (a d x : ℝ) :
    hypergeomBracket [a, a, a, a] [d, d, d, d] x =
      (pochhammer a x) ^ 4 / (pochhammer d x) ^ 4 := by
  simp only [hypergeomBracket_def, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  ring

/-- Evaluation of `[a^5 ; d₁, d₂^4]_x`. -/
theorem hypergeomBracket_five_one_four (a d₁ d₂ x : ℝ) :
    hypergeomBracket [a, a, a, a, a] [d₁, d₂, d₂, d₂, d₂] x =
      (pochhammer a x) ^ 5 / (pochhammer d₁ x * (pochhammer d₂ x) ^ 4) := by
  simp only [hypergeomBracket_def, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  ring

/-- Evaluation of `[a^5 ; d₁^4, d₂]_x`. -/
theorem hypergeomBracket_five_four_one (a d₁ d₂ x : ℝ) :
    hypergeomBracket [a, a, a, a, a] [d₁, d₁, d₁, d₁, d₂] x =
      (pochhammer a x) ^ 5 / ((pochhammer d₁ x) ^ 4 * pochhammer d₂ x) := by
  simp only [hypergeomBracket_def, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  ring

/-- Evaluation of `[a^5 ; d^5]_x`. -/
theorem hypergeomBracket_five_five (a d x : ℝ) :
    hypergeomBracket [a, a, a, a, a] [d, d, d, d, d] x =
      (pochhammer a x) ^ 5 / (pochhammer d x) ^ 5 := by
  simp only [hypergeomBracket_def, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  ring

/-- Evaluation of `[a^4 ; d]_x`. -/
theorem hypergeomBracket_four_one (a d x : ℝ) :
    hypergeomBracket [a, a, a, a] [d] x = (pochhammer a x) ^ 4 / pochhammer d x := by
  simp only [hypergeomBracket_def, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  ring

/-- Evaluation of `[a₁^5, a₂^3 ; d₁^4, d₂^4]_x`. -/
theorem hypergeomBracket_five_three_four_four (a₁ a₂ d₁ d₂ x : ℝ) :
    hypergeomBracket [a₁, a₁, a₁, a₁, a₁, a₂, a₂, a₂]
      [d₁, d₁, d₁, d₁, d₂, d₂, d₂, d₂] x =
      ((pochhammer a₁ x) ^ 5 * (pochhammer a₂ x) ^ 3) /
        ((pochhammer d₁ x) ^ 4 * (pochhammer d₂ x) ^ 4) := by
  simp only [hypergeomBracket_def, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  ring

/-- Evaluation of `[a₁^3, a₂^5 ; d₁^4, d₂^4]_x`. -/
theorem hypergeomBracket_three_five_four_four (a₁ a₂ d₁ d₂ x : ℝ) :
    hypergeomBracket [a₁, a₁, a₁, a₂, a₂, a₂, a₂, a₂]
      [d₁, d₁, d₁, d₁, d₂, d₂, d₂, d₂] x =
      ((pochhammer a₁ x) ^ 3 * (pochhammer a₂ x) ^ 5) /
        ((pochhammer d₁ x) ^ 4 * (pochhammer d₂ x) ^ 4) := by
  simp only [hypergeomBracket_def, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  ring

/-- Evaluation of `[a₁^3, a₂^2 ; d^5]_x`. -/
theorem hypergeomBracket_three_two_five (a₁ a₂ d x : ℝ) :
    hypergeomBracket [a₁, a₁, a₁, a₂, a₂] [d, d, d, d, d] x =
      ((pochhammer a₁ x) ^ 3 * (pochhammer a₂ x) ^ 2) / (pochhammer d x) ^ 5 := by
  simp only [hypergeomBracket_def, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  ring

/-- Evaluation of `[a₁^4, a₂ ; d₁^4, d₂]_x`. -/
theorem hypergeomBracket_four_one_four_one (a₁ a₂ d₁ d₂ x : ℝ) :
    hypergeomBracket [a₁, a₁, a₁, a₁, a₂] [d₁, d₁, d₁, d₁, d₂] x =
      ((pochhammer a₁ x) ^ 4 * pochhammer a₂ x) /
        ((pochhammer d₁ x) ^ 4 * pochhammer d₂ x) := by
  simp only [hypergeomBracket_def, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  ring

/-- Campbell's bivariate hypergeometric summand `F(n, k)` (`main.tex:399-404`, `594-599`). -/
def F (a b n : ℝ) (k : ℕ) : ℝ :=
  hypergeomBracket [a, a, a, a] [1 + n - a, 1 + n - a, 1 + n - a, 1 + n - a]
    ((k : ℝ) + b) * (n + 2 * (k : ℝ) + 2 * b)

/-- Definitional unfolding of `F`. -/
theorem F_def (a b n : ℝ) (k : ℕ) :
    F a b n k =
      hypergeomBracket [a, a, a, a] [1 + n - a, 1 + n - a, 1 + n - a, 1 + n - a]
        ((k : ℝ) + b) * (n + 2 * (k : ℝ) + 2 * b) := by rfl

/-- Expanded Pochhammer expression for `F a b n k`. -/
theorem F_eq (a b n : ℝ) (k : ℕ) :
    F a b n k =
      ((pochhammer a ((k : ℝ) + b)) ^ 4 / (pochhammer (1 + n - a) ((k : ℝ) + b)) ^ 4) *
        (n + 2 * (k : ℝ) + 2 * b) := by
  rw [F_def, hypergeomBracket_four_four]

/-- Series sum `f(n, b) = ∑_{k=0}^∞ F(n, k)` (`main.tex:446`, `594-599`). -/
def f (a b n : ℝ) : ℝ :=
  ∑' k : ℕ, F a b n k

/-- Definitional unfolding of `f`. -/
theorem f_def (a b n : ℝ) : f a b n = ∑' k : ℕ, F a b n k := by rfl

/-- Zeilberger rational certificate `R(n, k)` from the proof of Theorem 1 (`main.tex:437-441`). -/
def R (a b n : ℝ) (k : ℕ) : ℝ :=
  (a - n - 1) ^ 4 *
    (10 * a ^ 2 - 8 * a * b - 8 * a * (k : ℝ) - 14 * a * n - 6 * a +
      2 * b ^ 2 + 4 * b * (k : ℝ) + 6 * b * n + 2 * b +
      2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) * n + 2 * (k : ℝ) + 5 * n ^ 2 + 4 * n + 1) /
    (2 * b + 2 * (k : ℝ) + n)

/-- Definitional unfolding of `R`. -/
theorem R_def (a b n : ℝ) (k : ℕ) :
    R a b n k =
      (a - n - 1) ^ 4 *
        (10 * a ^ 2 - 8 * a * b - 8 * a * (k : ℝ) - 14 * a * n - 6 * a +
          2 * b ^ 2 + 4 * b * (k : ℝ) + 6 * b * n + 2 * b +
          2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) * n + 2 * (k : ℝ) + 5 * n ^ 2 + 4 * n + 1) /
        (2 * b + 2 * (k : ℝ) + n) := by rfl

/-- Pole-cancelled WZ companion `G(n, k)` extending `R(n, k) F(n, k)` smoothly across zeros of
`n + 2 k + 2 b` (`main.tex:442`). -/
def G (a b n : ℝ) (k : ℕ) : ℝ :=
  hypergeomBracket [a, a, a, a] [1 + n - a, 1 + n - a, 1 + n - a, 1 + n - a]
    ((k : ℝ) + b) *
    ((a - n - 1) ^ 4 *
      (10 * a ^ 2 - 8 * a * b - 8 * a * (k : ℝ) - 14 * a * n - 6 * a +
        2 * b ^ 2 + 4 * b * (k : ℝ) + 6 * b * n + 2 * b +
        2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) * n + 2 * (k : ℝ) + 5 * n ^ 2 + 4 * n + 1))

/-- Definitional unfolding of `G`. -/
theorem G_def (a b n : ℝ) (k : ℕ) :
    G a b n k =
      hypergeomBracket [a, a, a, a] [1 + n - a, 1 + n - a, 1 + n - a, 1 + n - a]
        ((k : ℝ) + b) *
        ((a - n - 1) ^ 4 *
          (10 * a ^ 2 - 8 * a * b - 8 * a * (k : ℝ) - 14 * a * n - 6 * a +
            2 * b ^ 2 + 4 * b * (k : ℝ) + 6 * b * n + 2 * b +
            2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) * n + 2 * (k : ℝ) + 5 * n ^ 2 + 4 * n + 1)) := by rfl

/-- Expanded Pochhammer expression for `G a b n k`. -/
theorem G_eq (a b n : ℝ) (k : ℕ) :
    G a b n k =
      ((pochhammer a ((k : ℝ) + b)) ^ 4 / (pochhammer (1 + n - a) ((k : ℝ) + b)) ^ 4) *
        ((a - n - 1) ^ 4 *
          (10 * a ^ 2 - 8 * a * b - 8 * a * (k : ℝ) - 14 * a * n - 6 * a +
            2 * b ^ 2 + 4 * b * (k : ℝ) + 6 * b * n + 2 * b +
            2 * (k : ℝ) ^ 2 + 6 * (k : ℝ) * n + 2 * (k : ℝ) + 5 * n ^ 2 + 4 * n + 1)) := by
  rw [G_def, hypergeomBracket_four_four]

/-- Agreement `G(n, k) = R(n, k) * F(n, k)` away from `2 b + 2 k + n = 0`. -/
theorem G_eq_R_mul_F {a b n : ℝ} {k : ℕ} (h : 2 * b + 2 * (k : ℝ) + n ≠ 0) :
    G a b n k = R a b n k * F a b n k := by
  rw [G_def, R_def, F_def, div_mul_eq_mul_div, eq_div_iff h]
  ring

/-- Leading polynomial `p₁(n) = (2a - n - 1)^5` (`main.tex:442`). -/
def p₁ (a n : ℝ) : ℝ :=
  (2 * a - n - 1) ^ 5

/-- Definitional unfolding of `p₁`. -/
theorem p₁_def (a n : ℝ) : p₁ a n = (2 * a - n - 1) ^ 5 := by rfl

/-- Trailing polynomial `p₂(n) = 2 (4a - 2n - 1) (a - n - 1)^4` (`main.tex:442`). -/
def p₂ (a n : ℝ) : ℝ :=
  2 * (4 * a - 2 * n - 1) * (a - n - 1) ^ 4

/-- Definitional unfolding of `p₂`. -/
theorem p₂_def (a n : ℝ) : p₂ a n = 2 * (4 * a - 2 * n - 1) * (a - n - 1) ^ 4 := by rfl

/-- Inhomogeneous term `r₁(n, b) = -G(n, 0) / p₂(n)` (`main.tex:450`, `636`). -/
def r₁ (a b n : ℝ) : ℝ :=
  -(G a b n 0) / p₂ a n

/-- Definitional unfolding of `r₁`. -/
theorem r₁_def (a b n : ℝ) : r₁ a b n = -(G a b n 0) / p₂ a n := by rfl

/-- Homogeneous multiplier `r₂(n) = -p₁(n) / p₂(n)` (`main.tex:450`). -/
def r₂ (a n : ℝ) : ℝ :=
  -(p₁ a n) / p₂ a n

/-- Definitional unfolding of `r₂`. -/
theorem r₂_def (a n : ℝ) : r₂ a n = -(p₁ a n) / p₂ a n := by rfl

/-- Polynomial rational factor `\mathcal{R}(n, j)` in Theorem 1 (`main.tex:415-417`). -/
def Rcal (a b n : ℝ) (j : ℕ) : ℝ :=
  (n - 2 * a + 1) ^ 5 /
    ((2 * n - 4 * a + 1) * (2 * n - 4 * a + 2 * (j : ℝ) + 1) * (n - a + 1) ^ 4) *
    (10 * a ^ 2 - 8 * a * b - 14 * a * (j : ℝ) - 14 * a * n - 6 * a +
      2 * b ^ 2 + 6 * b * (j : ℝ) + 6 * b * n + 2 * b +
      5 * (j : ℝ) ^ 2 + 10 * (j : ℝ) * n + 4 * (j : ℝ) + 5 * n ^ 2 + 4 * n + 1)

/-- Definitional unfolding of `Rcal`. -/
theorem Rcal_def (a b n : ℝ) (j : ℕ) :
    Rcal a b n j =
      (n - 2 * a + 1) ^ 5 /
        ((2 * n - 4 * a + 1) * (2 * n - 4 * a + 2 * (j : ℝ) + 1) * (n - a + 1) ^ 4) *
        (10 * a ^ 2 - 8 * a * b - 14 * a * (j : ℝ) - 14 * a * n - 6 * a +
          2 * b ^ 2 + 6 * b * (j : ℝ) + 6 * b * n + 2 * b +
          5 * (j : ℝ) ^ 2 + 10 * (j : ℝ) * n + 4 * (j : ℝ) + 5 * n ^ 2 + 4 * n + 1) := by rfl

/-- Summand of the accelerated series in Theorem 1 (`main.tex:423-430`). -/
def thm1Term (a b n : ℝ) (j : ℕ) : ℝ :=
  (-1 / 4 : ℝ) ^ j *
    hypergeomBracket
      [n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2]
      [n - 2 * a + 3 / 2, n - a + 2, n - a + 2, n - a + 2, n - a + 2]
      ((j : ℝ) - 1) *
    hypergeomBracket [a, a, a, a]
      [n - a + (j : ℝ) + 1, n - a + (j : ℝ) + 1, n - a + (j : ℝ) + 1,
        n - a + (j : ℝ) + 1] b *
    Rcal a b n j

/-- Definitional unfolding of `thm1Term`. -/
theorem thm1Term_def (a b n : ℝ) (j : ℕ) :
    thm1Term a b n j =
      (-1 / 4 : ℝ) ^ j *
        hypergeomBracket
          [n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2]
          [n - 2 * a + 3 / 2, n - a + 2, n - a + 2, n - a + 2, n - a + 2]
          ((j : ℝ) - 1) *
        hypergeomBracket [a, a, a, a]
          [n - a + (j : ℝ) + 1, n - a + (j : ℝ) + 1, n - a + (j : ℝ) + 1,
            n - a + (j : ℝ) + 1] b *
        Rcal a b n j := by rfl

/-- Expanded Pochhammer expression for `thm1Term`. -/
theorem thm1Term_eq (a b n : ℝ) (j : ℕ) :
    thm1Term a b n j =
      (-1 / 4 : ℝ) ^ j *
        ((pochhammer (n - 2 * a + 2) ((j : ℝ) - 1)) ^ 5 /
          (pochhammer (n - 2 * a + 3 / 2) ((j : ℝ) - 1) *
            (pochhammer (n - a + 2) ((j : ℝ) - 1)) ^ 4)) *
        ((pochhammer a b) ^ 4 / (pochhammer (n - a + (j : ℝ) + 1) b) ^ 4) *
        Rcal a b n j := by
  rw [thm1Term_def, hypergeomBracket_five_one_four, hypergeomBracket_four_four]

/-- Quadratic polynomial `q₁(j)` in Theorem 2 (`main.tex:607`). -/
def q₁ (a b n : ℝ) (j : ℤ) : ℝ :=
  -10 * a ^ 2 + 8 * a * b + 22 * a * (j : ℝ) + 14 * a * n + 28 * a - 2 * b ^ 2 -
    10 * b * (j : ℝ) - 6 * b * n - 12 * b - 13 * (j : ℝ) ^ 2 - 16 * (j : ℝ) * n -
    32 * (j : ℝ) - 5 * n ^ 2 - 20 * n - 20

/-- Definitional unfolding of `q₁`. -/
theorem q₁_def (a b n : ℝ) (j : ℤ) :
    q₁ a b n j =
      -10 * a ^ 2 + 8 * a * b + 22 * a * (j : ℝ) + 14 * a * n + 28 * a - 2 * b ^ 2 -
        10 * b * (j : ℝ) - 6 * b * n - 12 * b - 13 * (j : ℝ) ^ 2 - 16 * (j : ℝ) * n -
        32 * (j : ℝ) - 5 * n ^ 2 - 20 * n - 20 := by rfl

/-- Linear denominator `q₂(j) = 4a - 2j - 2n - 3` in Theorem 2 (`main.tex:608`). -/
def q₂ (a n : ℝ) (j : ℤ) : ℝ :=
  4 * a - 2 * (j : ℝ) - 2 * n - 3

/-- Definitional unfolding of `q₂`. -/
theorem q₂_def (a n : ℝ) (j : ℤ) :
    q₂ a n j = 4 * a - 2 * (j : ℝ) - 2 * n - 3 := by rfl

/-- Leading scalar prefactor `s₁(n)` in Theorem 2 (`main.tex:609`). -/
def s₁ (a n : ℝ) : ℝ :=
  (-2 * a + n + 1) ^ 5 / (4 * (4 * a - 2 * n - 1) * (-a + n + 1) ^ 4)

/-- Definitional unfolding of `s₁`. -/
theorem s₁_def (a n : ℝ) :
    s₁ a n = (-2 * a + n + 1) ^ 5 / (4 * (4 * a - 2 * n - 1) * (-a + n + 1) ^ 4) := by rfl

/-- Rational correction `s₂(j)` in Theorem 2 (`main.tex:611`). -/
def s₂ (a b n : ℝ) (j : ℤ) : ℝ :=
  (-2 * a + (j : ℝ) + n + 2) ^ 5 * (2 * b + 3 * (j : ℝ) + n + 4) /
    (-a + b + 2 * (j : ℝ) + n + 3) ^ 4

/-- Definitional unfolding of `s₂`. -/
theorem s₂_def (a b n : ℝ) (j : ℤ) :
    s₂ a b n j =
      (-2 * a + (j : ℝ) + n + 2) ^ 5 * (2 * b + 3 * (j : ℝ) + n + 4) /
        (-a + b + 2 * (j : ℝ) + n + 3) ^ 4 := by rfl

/-- First-difference term `r₃(n, b) = -[a^4 ; (n - a + 1)^4]_b (n + 2b)` (`main.tex:638-641`). -/
def r₃ (a b n : ℝ) : ℝ :=
  -hypergeomBracket [a, a, a, a] [n - a + 1, n - a + 1, n - a + 1, n - a + 1] b *
    (n + 2 * b)

/-- Definitional unfolding of `r₃`. -/
theorem r₃_def (a b n : ℝ) :
    r₃ a b n =
      -hypergeomBracket [a, a, a, a] [n - a + 1, n - a + 1, n - a + 1, n - a + 1] b *
        (n + 2 * b) := by rfl

/-- Identity `r₃ a b n = -(F a b n 0)`. -/
theorem r₃_eq_neg_F_zero (a b n : ℝ) : r₃ a b n = -(F a b n 0) := by
  rw [r₃_def, F_def]
  have h1 : n - a + 1 = 1 + n - a := by ring
  have h2 : ((0 : ℕ) : ℝ) + b = b := by ring
  have h3 : n + 2 * ((0 : ℕ) : ℝ) + 2 * b = n + 2 * b := by ring
  rw [h1, h2, h3]
  ring

/-- Repaired double-step inhomogeneous term `r₄(n, b) = r₁(n, b) - r₂(n) r₃(n + 1, b)`. -/
def r₄ (a b n : ℝ) : ℝ :=
  r₁ a b n - r₂ a n * r₃ a b (n + 1)

/-- Definitional unfolding of `r₄`. -/
theorem r₄_def (a b n : ℝ) : r₄ a b n = r₁ a b n - r₂ a n * r₃ a b (n + 1) := by rfl

/-- Literal printed expression `r₁(n, b) + r₂(n) r₃(n + 1, b)` from `main.tex:643` (sign typo
for `r₄`). -/
def r₄Literal (a b n : ℝ) : ℝ :=
  r₁ a b n + r₂ a n * r₃ a b (n + 1)

/-- Definitional unfolding of `r₄Literal`. -/
theorem r₄Literal_def (a b n : ℝ) :
    r₄Literal a b n = r₁ a b n + r₂ a n * r₃ a b (n + 1) := by rfl

/-- Literal printed summand of Theorem 2 (`main.tex:614-625`), containing only one denominator
parameter `n + j - a + 2` in the second bracket. -/
def thm2TermLiteral (a b n : ℝ) (j : ℤ) : ℝ :=
  s₁ a n * (-1 / 4 : ℝ) ^ j * ((q₁ a b n j + s₂ a b n j) / q₂ a n j) *
    hypergeomBracket
      [n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2]
      [n - 2 * a + 3 / 2, n - a + 2, n - a + 2, n - a + 2, n - a + 2]
      (j : ℝ) *
    hypergeomBracket [a, a, a, a] [n + (j : ℝ) - a + 2] ((j : ℝ) + b + 1)

/-- Definitional unfolding of `thm2TermLiteral`. -/
theorem thm2TermLiteral_def (a b n : ℝ) (j : ℤ) :
    thm2TermLiteral a b n j =
      s₁ a n * (-1 / 4 : ℝ) ^ j * ((q₁ a b n j + s₂ a b n j) / q₂ a n j) *
        hypergeomBracket
          [n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2]
          [n - 2 * a + 3 / 2, n - a + 2, n - a + 2, n - a + 2, n - a + 2]
          (j : ℝ) *
        hypergeomBracket [a, a, a, a] [n + (j : ℝ) - a + 2] ((j : ℝ) + b + 1) := by rfl

/-- Expanded Pochhammer expression for `thm2TermLiteral`. -/
theorem thm2TermLiteral_eq (a b n : ℝ) (j : ℤ) :
    thm2TermLiteral a b n j =
      s₁ a n * (-1 / 4 : ℝ) ^ j * ((q₁ a b n j + s₂ a b n j) / q₂ a n j) *
        ((pochhammer (n - 2 * a + 2) (j : ℝ)) ^ 5 /
          (pochhammer (n - 2 * a + 3 / 2) (j : ℝ) *
            (pochhammer (n - a + 2) (j : ℝ)) ^ 4)) *
        ((pochhammer a ((j : ℝ) + b + 1)) ^ 4 /
          pochhammer (n + (j : ℝ) - a + 2) ((j : ℝ) + b + 1)) := by
  rw [thm2TermLiteral_def, hypergeomBracket_five_one_four, hypergeomBracket_four_one]

/-- Repaired summand of Theorem 2 (`main.tex:614-625`), repeating `n + j - a + 2` four times in
the denominator of the second hypergeometric bracket. -/
def thm2Term (a b n : ℝ) (j : ℤ) : ℝ :=
  s₁ a n * (-1 / 4 : ℝ) ^ j * ((q₁ a b n j + s₂ a b n j) / q₂ a n j) *
    hypergeomBracket
      [n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2]
      [n - 2 * a + 3 / 2, n - a + 2, n - a + 2, n - a + 2, n - a + 2]
      (j : ℝ) *
    hypergeomBracket [a, a, a, a]
      [n + (j : ℝ) - a + 2, n + (j : ℝ) - a + 2, n + (j : ℝ) - a + 2,
        n + (j : ℝ) - a + 2] ((j : ℝ) + b + 1)

/-- Definitional unfolding of `thm2Term`. -/
theorem thm2Term_def (a b n : ℝ) (j : ℤ) :
    thm2Term a b n j =
      s₁ a n * (-1 / 4 : ℝ) ^ j * ((q₁ a b n j + s₂ a b n j) / q₂ a n j) *
        hypergeomBracket
          [n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2, n - 2 * a + 2]
          [n - 2 * a + 3 / 2, n - a + 2, n - a + 2, n - a + 2, n - a + 2]
          (j : ℝ) *
        hypergeomBracket [a, a, a, a]
          [n + (j : ℝ) - a + 2, n + (j : ℝ) - a + 2, n + (j : ℝ) - a + 2,
            n + (j : ℝ) - a + 2] ((j : ℝ) + b + 1) := by rfl

/-- Expanded Pochhammer expression for `thm2Term`. -/
theorem thm2Term_eq (a b n : ℝ) (j : ℤ) :
    thm2Term a b n j =
      s₁ a n * (-1 / 4 : ℝ) ^ j * ((q₁ a b n j + s₂ a b n j) / q₂ a n j) *
        ((pochhammer (n - 2 * a + 2) (j : ℝ)) ^ 5 /
          (pochhammer (n - 2 * a + 3 / 2) (j : ℝ) *
            (pochhammer (n - a + 2) (j : ℝ)) ^ 4)) *
        ((pochhammer a ((j : ℝ) + b + 1)) ^ 4 /
          (pochhammer (n + (j : ℝ) - a + 2) ((j : ℝ) + b + 1)) ^ 4) := by
  rw [thm2Term_def, hypergeomBracket_five_one_four, hypergeomBracket_four_four]

end Papers.arxiv_2502_15249
