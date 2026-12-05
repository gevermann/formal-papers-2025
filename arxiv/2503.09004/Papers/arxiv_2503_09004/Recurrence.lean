module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Bifurcation of
   limit cycles from a cubic reversible isochrone", arXiv:2503.09004,
   https://arxiv.org/abs/2503.09004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09004.PeriodIntegrals
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Recurrence Relations and Algebraic Structure of the Abelian Integral

This module formalizes the polynomial-coefficient recurrence identities and algebraic basis
reductions for the period-annulus integrals `I_{i, j}(h)` and Abelian integral `I(h)` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Differential and algebraic recurrences `(2.3)`–`(2.6)`** relating `I_{i, j}(h)` via
   differentiation of `H(x, y) = h`, periodic integration by parts (`periodIntegralDy_eq`), and
   the level-curve relation `16 h x² = (x - 1)² ((x + 1)² + 4 y²)`.
2. **Reduction of `I_{k, 3}(h)` for `k ≥ 2`** (`lemma_2_1`, `(2.7)`) into `I_{1, 3}`, `I_{0, 3}`,
   `I_{0, 1}`, `I_{1, 1}`, `I_{k+1, 1}`, and a linear-polynomial combination of `I_{i, 1}` for
   `2 ≤ i ≤ k`.
3. **Reduction of `I_{k, 1}(h)` for `k ≥ 3`** (`lemma_2_2`, `(2.9)`–`(2.10)`) and the Abelian
   integral `I(h)` (`lemma_2_3`) into `{I_{0, 1}, I_{1, 1}, I_{3, 1}, I_{2, 1}}` with explicit
   degree bounds `⌊(n - 3)/2⌋` and `⌊(n - 2)/2⌋`.

## Main declarations

* `periodIntegral_relation_2_3`, `periodIntegral_relation_2_3_div`
* `periodIntegral_relation_2_4`
* `periodIntegral_relation_2_5`, `periodIntegral_relation_2_5_div`
* `periodIntegral_relation_2_6`, `periodIntegral_relation_2_6_div`
* `periodIntegral_two_three_eq`, `periodIntegral_three_three_eq`, `lemma_2_1`
* `periodIntegral_one_three_relation`, `periodIntegral_three_one_relation`,
  `periodIntegral_zero_three_eq`, `lemma_2_2`, `lemma_2_3`

## Source correspondence

* `main.tex`: Section 2, Equations `(2.3)`–`(2.10)`,
  Lemma 2.1, Lemma 2.2, Lemma 2.3 (lines 126–210).

## Formalization Notes

None for the recurrence identities and reduction lemmas in this module.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2503_09004

section RecurrenceIdentities

private lemma polar_curve_poly_eq {h : ℝ} (hh : 0 < h) (θ : ℝ) :
    ((polarPoint θ h).1 - 1) ^ 2 *
        (((polarPoint θ h).1 + 1) ^ 2 + 4 * (polarPoint θ h).2 ^ 2) -
      16 * h * (polarPoint θ h).1 ^ 2 = 0 := by
  have hx_ne : (polarPoint θ h).1 ≠ 0 := (polarPoint_fst_neg hh).ne
  have hH := firstIntegralH_polarPoint hh (θ := θ)
  rw [firstIntegralH_eq_div hx_ne, div_eq_iff (by positivity)] at hH; linarith

private lemma polar_curve_diff_eq {h : ℝ} (hh : 0 < h) (θ : ℝ) :
    ((polarPoint θ h).1 - 1) *
        ((polarPoint θ h).2 ^ 2 +
          ((polarPoint θ h).1 ^ 3 + (polarPoint θ h).1 ^ 2 + (polarPoint θ h).1 + 1) / 4) *
        deriv (fun α ↦ (polarPoint α h).1) θ +
      (polarPoint θ h).1 * ((polarPoint θ h).1 - 1) ^ 2 * (polarPoint θ h).2 *
        deriv (fun α ↦ (polarPoint α h).2) θ = 0 := by
  let xθ α := (polarPoint α h).1; let yθ α := (polarPoint α h).2
  let x' := deriv xθ; let y' := deriv yθ
  have hx_d := (polarPoint_fst_hasDerivAt hh θ).hasDerivAt
  have hy_d := (polarPoint_snd_hasDerivAt hh θ).hasDerivAt
  have hF := (((hx_d.sub_const 1).pow 2).mul
    (((hx_d.add_const 1).pow 2).add ((hy_d.pow 2).const_mul 4))).sub
    ((hx_d.pow 2).const_mul (16 * h))
  have hd0 := hF.unique ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun α ↦ polar_curve_poly_eq hh α))
  simp only [Pi.pow_apply, Pi.add_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat] at hd0
  linarith [show 8 * ((xθ θ - 1) * (yθ θ ^ 2 + (xθ θ ^ 3 + xθ θ ^ 2 + xθ θ + 1) / 4) * x' θ +
      xθ θ * (xθ θ - 1) ^ 2 * yθ θ * y' θ) = 0 by
    linear_combination xθ θ * hd0 - 2 * x' θ * sub_eq_zero.mp (polar_curve_poly_eq hh θ)]

private def integrandF (m : ℤ) (n : ℕ) (h α : ℝ) : ℝ :=
  ((polarPoint α h).1 - 1) * (polarPoint α h).1 ^ (m - 3) * (polarPoint α h).2 ^ n *
    deriv (fun β ↦ (polarPoint β h).1) α

private lemma integrable_integrand (m : ℤ) (n : ℕ) {h : ℝ} (hh : 0 < h) :
    IntervalIntegrable (integrandF m n h) volume 0 (2 * π) :=
  ((((continuous_polarPoint_fst hh).sub continuous_const).mul
    ((continuous_polarPoint_fst hh).zpow₀ (m - 3) fun _ ↦ Or.inl (polarPoint_fst_neg hh).ne)).mul
    ((continuous_polarPoint_snd hh).pow n)).mul
    (continuous_deriv_polarPoint_fst hh) |>.intervalIntegrable 0 (2 * π)

private lemma zpow_shift {x : ℝ} (hx : x ≠ 0) (a b : ℤ) (n : ℕ) (h : a = b + n) :
    x ^ a = x ^ b * x ^ n := by subst h; rw [zpow_add₀ hx, zpow_natCast]

private lemma periodIntegral_step_eq (i : ℤ) (j₀ : ℕ) {h : ℝ} (hh : 0 < h) :
    periodIntegral i (j₀ + 2) h =
      -(1 / 4 : ℝ) * (periodIntegral (i + 3) j₀ h + periodIntegral (i + 2) j₀ h +
          periodIntegral (i + 1) j₀ h + periodIntegral i j₀ h) -
        periodIntegralDy (i - 2) (j₀ + 1) h := by
  have hx_ne : ∀ α, (polarPoint α h).1 ≠ 0 := fun α ↦ (polarPoint_fst_neg hh).ne
  let g α := ((polarPoint α h).1 - 1) ^ 2 * (polarPoint α h).1 ^ (i - 2) *
    (polarPoint α h).2 ^ (j₀ + 1) * deriv (fun β ↦ (polarPoint β h).2) α
  have hg : IntervalIntegrable g volume 0 (2 * π) :=
    ((((continuous_polarPoint_fst hh).sub continuous_const).pow 2).mul
      ((continuous_polarPoint_fst hh).zpow₀ (i - 2) fun α ↦ Or.inl (hx_ne α))).mul
      ((continuous_polarPoint_snd hh).pow (j₀ + 1)) |>.mul
      (continuous_deriv_polarPoint_snd hh) |>.intervalIntegrable 0 (2 * π)
  have hint := integral_congr (a := (0 : ℝ)) (b := 2 * π) (μ := volume)
    fun α _ ↦ show integrandF i (j₀ + 2) h α = -(1 / 4 : ℝ) * (integrandF (i + 3) j₀ h α +
        integrandF (i + 2) j₀ h α + integrandF (i + 1) j₀ h α + integrandF i j₀ h α) - g α from by
      dsimp only [integrandF, g]
      rw [zpow_shift (hx_ne α) (i + 3 - 3) (i - 3) 3 (by ring),
        zpow_shift (hx_ne α) (i + 2 - 3) (i - 3) 2 (by ring),
        zpow_shift (hx_ne α) (i + 1 - 3) (i - 3) 1 (by ring),
        zpow_shift (hx_ne α) (i - 2) (i - 3) 1 (by ring), pow_one,
        pow_add ((polarPoint α h).2) j₀ 2, pow_succ ((polarPoint α h).2) j₀]
      linear_combination ((polarPoint α h).1 ^ (i - 3) * (polarPoint α h).2 ^ j₀) *
        polar_curve_diff_eq hh α
  have hf := fun m n ↦ integrable_integrand m n hh
  have hsum := (((hf (i + 3) j₀).add (hf (i + 2) j₀)).add (hf (i + 1) j₀)).add (hf i j₀)
  rw [integral_sub (hsum.const_mul _) hg, intervalIntegral.integral_const_mul,
    integral_add (((hf (i + 3) j₀).add (hf (i + 2) j₀)).add (hf (i + 1) j₀)) (hf i j₀),
    integral_add ((hf (i + 3) j₀).add (hf (i + 2) j₀)) (hf (i + 1) j₀),
    integral_add (hf (i + 3) j₀) (hf (i + 2) j₀)] at hint
  simp_rw [periodIntegral_def, periodIntegralDy_def]; exact hint

/-- First differential recurrence identity relating `I_{i, j₀+2}(h)` to `I_{i+1, j₀+2}(h)` and
`I_{i+m, j₀}(h)` (`0 ≤ m ≤ 3`) in cleared-denominator form. -/
theorem periodIntegral_relation_2_3 (i : ℤ) (j₀ : ℕ) {h : ℝ} (hh : 0 < h) :
    ((i : ℝ) + j₀) * periodIntegral i (j₀ + 2) h =
      (i : ℝ) * periodIntegral (i + 1) (j₀ + 2) h -
        (((j₀ : ℝ) + 2) / 4) *
          (periodIntegral (i + 3) j₀ h + periodIntegral (i + 2) j₀ h +
            periodIntegral (i + 1) j₀ h + periodIntegral i j₀ h) := by
  have hstep := periodIntegral_step_eq i j₀ hh
  have hdy := periodIntegralDy_eq (i - 2) (j₀ + 1) hh
  rw [show (i - 2 : ℤ) + 3 = i + 1 by ring, show (i - 2 : ℤ) + 2 = i by ring,
    show (j₀ + 1 : ℕ) + 1 = j₀ + 2 by ring] at hdy
  have hj2 : (j₀ : ℝ) + 2 ≠ 0 := by positivity
  rw [hdy] at hstep; push_cast at hstep; field_simp [hj2] at hstep; linarith

/-- Divided form of the first differential recurrence identity when `i + j₀ ≠ 0`. -/
theorem periodIntegral_relation_2_3_div (i : ℤ) (j₀ : ℕ) {h : ℝ} (hh : 0 < h)
    (hi : (i : ℝ) + j₀ ≠ 0) :
    periodIntegral i (j₀ + 2) h =
      ((j₀ : ℝ) + 2) / ((i : ℝ) + j₀) *
        ((i : ℝ) / ((j₀ : ℝ) + 2) * periodIntegral (i + 1) (j₀ + 2) h -
          (1 / 4 : ℝ) * periodIntegral (i + 3) j₀ h -
          (1 / 4 : ℝ) * periodIntegral (i + 2) j₀ h -
          (1 / 4 : ℝ) * periodIntegral (i + 1) j₀ h -
          (1 / 4 : ℝ) * periodIntegral i j₀ h) := by
  apply mul_left_cancel₀ hi; rw [periodIntegral_relation_2_3 i j₀ hh]
  field_simp [(by positivity : (j₀ : ℝ) + 2 ≠ 0)]; ring

/-- Second algebraic recurrence identity expressing `I_{i, j}(h)` in terms of shifted `x`-powers
and `y^{j+2}` moments, derived directly from the first-integral equation `H(x, y) = h`. -/
theorem periodIntegral_relation_2_4 (i : ℤ) (j : ℕ) {h : ℝ} (hh : 0 < h) :
    periodIntegral i j h =
      2 * (8 * h + 1) * periodIntegral (i - 2) j h - periodIntegral (i - 4) j h -
        4 * periodIntegral (i - 2) (j + 2) h + 8 * periodIntegral (i - 3) (j + 2) h -
        4 * periodIntegral (i - 4) (j + 2) h := by
  have hx_ne : ∀ α, (polarPoint α h).1 ≠ 0 := fun α ↦ (polarPoint_fst_neg hh).ne
  have hint := integral_congr (a := (0 : ℝ)) (b := 2 * π) (μ := volume)
    fun α _ ↦ show integrandF i j h α = 2 * (8 * h + 1) * integrandF (i - 2) j h α -
        integrandF (i - 4) j h α - 4 * integrandF (i - 2) (j + 2) h α +
        8 * integrandF (i - 3) (j + 2) h α - 4 * integrandF (i - 4) (j + 2) h α from by
      dsimp only [integrandF]
      rw [zpow_shift (hx_ne α) (i - 3) (i - 7) 4 (by ring),
        zpow_shift (hx_ne α) (i - 2 - 3) (i - 7) 2 (by ring),
        zpow_shift (hx_ne α) (i - 3 - 3) (i - 7) 1 (by ring), pow_one,
        show (i - 4 - 3 : ℤ) = i - 7 by ring, pow_add ((polarPoint α h).2) j 2]
      linear_combination (((polarPoint α h).1 - 1) * (polarPoint α h).1 ^ (i - 7) *
        (polarPoint α h).2 ^ j * deriv (fun β ↦ (polarPoint β h).1) α) *
        sub_eq_zero.mp (polar_curve_poly_eq hh α)
  have hf := fun m n ↦ integrable_integrand m n hh
  have hA := (hf (i - 2) j).const_mul (2 * (8 * h + 1)); have hB := hA.sub (hf (i - 4) j)
  have hC := hB.sub ((hf (i - 2) (j + 2)).const_mul 4)
  rw [integral_sub (hC.add ((hf (i - 3) (j + 2)).const_mul 8)) ((hf (i - 4) (j + 2)).const_mul 4),
    integral_add hC ((hf (i - 3) (j + 2)).const_mul 8),
    integral_sub hB ((hf (i - 2) (j + 2)).const_mul 4), integral_sub hA (hf (i - 4) j),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  simp_rw [periodIntegral_def]; exact hint

/-- Combined recurrence eliminating `I_{i-3, j+2}` between the two basic recurrence identities,
in cleared-denominator form valid for all `i : ℤ`, `j : ℕ`, and `0 < h`. -/
theorem periodIntegral_relation_2_5 (i : ℤ) (j : ℕ) {h : ℝ} (hh : 0 < h) :
    ((i : ℝ) + 3 * j + 1) * periodIntegral i j h =
      (16 * h * ((i : ℝ) + j - 3) + 2 * i - 10) * periodIntegral (i - 2) j h -
        ((i : ℝ) + j - 3) * periodIntegral (i - 4) j h -
        4 * ((i : ℝ) + j - 3) * periodIntegral (i - 4) (j + 2) h +
        (4 * i - 4 * j - 12) * periodIntegral (i - 2) (j + 2) h -
        (2 * j + 4) * periodIntegral (i - 1) j h -
        (2 * j + 4) * periodIntegral (i - 3) j h := by
  have h23 := periodIntegral_relation_2_3 (i - 3) j hh
  have h24 := periodIntegral_relation_2_4 i j hh
  rw [show (i - 3) + 1 = i - 2 by ring, show (i - 3) + 3 = i by ring,
    show (i - 3) + 2 = i - 1 by ring] at h23
  push_cast at h23; linear_combination ((i : ℝ) + j - 3) * h24 + 8 * h23

/-- Divided form of the combined recurrence when `i + 3 j + 1 ≠ 0` and `i + j - 3 ≠ 0`. -/
theorem periodIntegral_relation_2_5_div (i : ℤ) (j : ℕ) {h : ℝ} (hh : 0 < h)
    (hden : (i : ℝ) + 3 * j + 1 ≠ 0) (hsub : (i : ℝ) + j - 3 ≠ 0) :
    periodIntegral i j h =
      ((i : ℝ) + j - 3) / ((i : ℝ) + 3 * j + 1) *
        ((16 * h + (2 * i - 10) / ((i : ℝ) + j - 3)) * periodIntegral (i - 2) j h -
          periodIntegral (i - 4) j h -
          4 * periodIntegral (i - 4) (j + 2) h +
          (4 * i - 4 * j - 12) / ((i : ℝ) + j - 3) * periodIntegral (i - 2) (j + 2) h -
          (2 * j + 4) / ((i : ℝ) + j - 3) * periodIntegral (i - 1) j h -
          (2 * j + 4) / ((i : ℝ) + j - 3) * periodIntegral (i - 3) j h) := by
  apply mul_left_cancel₀ hden; rw [periodIntegral_relation_2_5 i j hh, ← mul_assoc,
    mul_div_cancel₀ _ hden]; field_simp [hsub]; ring

/-- Recurrence expressing `I_{i, j₀+2}(h)` in terms of `I_{i-1, j₀+2}(h)`, `I_{i-2, j₀+2}(h)`,
and `j₀`-moments, in cleared-denominator form valid for all `i : ℤ`, `j₀ : ℕ`, and `0 < h`. -/
theorem periodIntegral_relation_2_6 (i : ℤ) (j₀ : ℕ) {h : ℝ} (hh : 0 < h) :
    ((i : ℝ) + j₀ + 1) * periodIntegral i (j₀ + 2) h =
      (((j₀ : ℝ) + 2) / 4) * (16 * h + 3) * periodIntegral i j₀ h +
        ((i : ℝ) + 3 * (j₀ + 2) - 3) * periodIntegral (i - 1) (j₀ + 2) h +
        (((j₀ : ℝ) + 2) / 4) *
          (periodIntegral (i + 1) j₀ h + periodIntegral (i - 1) j₀ h -
            periodIntegral (i - 2) j₀ h) -
        ((j₀ : ℝ) + 2) * periodIntegral (i - 2) (j₀ + 2) h := by
  have h23 := periodIntegral_relation_2_3 (i - 1) j₀ hh
  have h24 := periodIntegral_relation_2_4 (i + 2) j₀ hh
  rw [show (i - 1) + 1 = i by ring, show (i - 1) + 3 = i + 2 by ring,
    show (i - 1) + 2 = i + 1 by ring] at h23
  rw [show (i + 2) - 2 = i by ring, show (i + 2) - 4 = i - 2 by ring,
    show (i + 2) - 3 = i - 1 by ring] at h24
  push_cast at h23; linear_combination -h23 + (((j₀ : ℝ) + 2) / 4) * h24

/-- Divided form of the `j₀ + 2` recurrence when `i + j₀ + 1 ≠ 0`. -/
theorem periodIntegral_relation_2_6_div (i : ℤ) (j₀ : ℕ) {h : ℝ} (hh : 0 < h)
    (hden : (i : ℝ) + j₀ + 1 ≠ 0) :
    periodIntegral i (j₀ + 2) h =
      ((j₀ : ℝ) + 2) / ((i : ℝ) + j₀ + 1) *
        ((1 / 4 : ℝ) * (16 * h + 3) * periodIntegral i j₀ h +
          ((i : ℝ) + 3 * ((j₀ : ℝ) + 2) - 3) / ((j₀ : ℝ) + 2) *
            periodIntegral (i - 1) (j₀ + 2) h +
          (1 / 4 : ℝ) * periodIntegral (i + 1) j₀ h +
          (1 / 4 : ℝ) * periodIntegral (i - 1) j₀ h -
          (1 / 4 : ℝ) * periodIntegral (i - 2) j₀ h -
          periodIntegral (i - 2) (j₀ + 2) h) := by
  apply mul_left_cancel₀ hden; rw [periodIntegral_relation_2_6 i j₀ hh]
  have hj2 : (j₀ : ℝ) + 2 ≠ 0 := (by positivity); field_simp [hj2]; ring

end RecurrenceIdentities

section ReductionLemmas

private lemma natDegree_add_le_of_le {p q : Polynomial ℝ} {n : ℕ} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) : (p + q).natDegree ≤ n :=
  (Polynomial.natDegree_add_le p q).trans (max_le hp hq)

private lemma natDegree_sub_le_of_le {p q : Polynomial ℝ} {n : ℕ} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) : (p - q).natDegree ≤ n :=
  (Polynomial.natDegree_sub_le p q).trans (max_le hp hq)

private lemma natDegree_C_mul_le (c : ℝ) (p : Polynomial ℝ) :
    (Polynomial.C c * p).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_mul_le.trans_eq (by rw [Polynomial.natDegree_C, zero_add])

private lemma natDegree_mul_C_le (p : Polynomial ℝ) (c : ℝ) :
    (p * Polynomial.C c).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_mul_le.trans_eq (by rw [Polynomial.natDegree_C, add_zero])

private lemma natDegree_linear_le (a b : ℝ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
  natDegree_add_le_of_le ((natDegree_C_mul_le a _).trans (by simp)) (by simp)

private lemma natDegree_ite_C_le (P : Prop) [Decidable P] (c : ℝ) (n : ℕ) :
    (if P then Polynomial.C c else 0).natDegree ≤ n := by split_ifs <;> simp

private lemma sum_ite_mem_poly {s t : Finset ℕ} (hts : t ⊆ s) (f : ℕ → Polynomial ℝ)
    (g : ℕ → ℝ) (h : ℝ) :
    (∑ i ∈ s, (if i ∈ t then f i else 0).eval h * g i) = ∑ i ∈ t, (f i).eval h * g i := by
  rw [← Finset.sum_subset hts fun i _ hni ↦ by simp [hni]]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

private lemma sum_ite_eq_poly {s : Finset ℕ} {m : ℕ} (hm : m ∈ s) (p : Polynomial ℝ)
    (g : ℕ → ℝ) (h : ℝ) :
    (∑ i ∈ s, (if i = m then p else 0).eval h * g i) = p.eval h * g m := by
  rw [Finset.sum_eq_single m (fun i _ hne ↦ by simp [hne]) (fun hnm ↦ absurd hm hnm)]; simp

/-- Explicit expansion of `I_{2, 3}(h)` in terms of `I_{1, 3}`, `I_{0, 3}`, and `I_{m, 1}`. -/
theorem periodIntegral_two_three_eq {h : ℝ} (hh : 0 < h) :
    periodIntegral 2 3 h =
      2 * periodIntegral 1 3 h - (3 / 4 : ℝ) * periodIntegral 0 3 h +
        (3 / 16 : ℝ) * (16 * h + 3) * periodIntegral 2 1 h -
        (3 / 16 : ℝ) * periodIntegral 0 1 h +
        (3 / 16 : ℝ) * periodIntegral 1 1 h + (3 / 16 : ℝ) * periodIntegral 3 1 h := by
  have h2 := periodIntegral_relation_2_6 2 1 hh; norm_num at h2; linarith

/-- Explicit expansion of `I_{3, 3}(h)` in terms of `I_{1, 3}`, `I_{0, 3}`, and `I_{m, 1}`. -/
theorem periodIntegral_three_three_eq {h : ℝ} (hh : 0 < h) :
    periodIntegral 3 3 h =
      3 * periodIntegral 1 3 h - (27 / 20 : ℝ) * periodIntegral 0 3 h +
        (3 / 80 : ℝ) * (64 * h + 21) * periodIntegral 3 1 h +
        (3 / 80 : ℝ) * (144 * h + 31) * periodIntegral 2 1 h -
        (27 / 80 : ℝ) * periodIntegral 0 1 h +
        (3 / 16 : ℝ) * periodIntegral 1 1 h + (3 / 20 : ℝ) * periodIntegral 4 1 h := by
  have h2 := periodIntegral_two_three_eq hh; have h3 := periodIntegral_relation_2_6 3 1 hh
  norm_num at h3; linear_combination (h3 + 9 * h2) / 5

private lemma lemma_2_1_aux (k : ℕ) (hk : 1 ≤ k) :
    ∃ lam₁ lam₂ lam₃ lam₄ : ℝ, ∃ P : ℕ → Polynomial ℝ,
      (∀ i ∈ Finset.Icc 2 k, (P i).natDegree ≤ 1) ∧
      ∀ {h : ℝ}, 0 < h →
        periodIntegral (k : ℤ) 3 h =
          (k : ℝ) * periodIntegral 1 3 h + lam₁ * periodIntegral 0 3 h +
            (∑ i ∈ Finset.Icc 2 k, (P i).eval h * periodIntegral (i : ℤ) 1 h) +
            lam₂ * periodIntegral 0 1 h + lam₃ * periodIntegral 1 1 h +
            lam₄ * periodIntegral ((k : ℤ) + 1) 1 h := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | hk4
      · exact ⟨0, 0, 0, 0, fun _ ↦ 0, by simp, fun _ ↦ by simp⟩
      · refine ⟨-(3 / 4 : ℝ), -(3 / 16 : ℝ), 3 / 16, 3 / 16,
          fun i ↦ if i = 2 then Polynomial.C 3 * Polynomial.X + Polynomial.C (9 / 16 : ℝ) else 0,
          fun i _ ↦ by dsimp only; split_ifs <;> first | exact natDegree_linear_le _ _ | simp,
          fun hh ↦ ?_⟩
        rw [Finset.Icc_self, Finset.sum_singleton]
        simp only [↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Nat.cast_ofNat]; linarith [periodIntegral_two_three_eq hh]
      · refine ⟨-(27 / 20 : ℝ), -(27 / 80 : ℝ), 3 / 16, 3 / 20, fun i ↦
          if i = 2 then Polynomial.C (27 / 5 : ℝ) * Polynomial.X + Polynomial.C (93 / 80 : ℝ)
          else if i = 3 then Polynomial.C (12 / 5 : ℝ) * Polynomial.X + Polynomial.C (63 / 80 : ℝ)
          else 0,
          fun i _ ↦ by dsimp only; split_ifs <;> first | exact natDegree_linear_le _ _ | simp,
          fun hh ↦ ?_⟩
        rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide)]
        simp only [↓reduceIte, show (3 : ℕ) ≠ 2 by decide, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Nat.cast_ofNat]
        linarith [periodIntegral_three_three_eq hh]
      · obtain ⟨l₁₁, l₂₁, l₃₁, l₄₁, P₁, hdeg₁, hrep₁⟩ := ih (k - 1) (by omega) (by omega)
        obtain ⟨l₁₂, l₂₂, l₃₂, l₄₂, P₂, hdeg₂, hrep₂⟩ := ih (k - 2) (by omega) (by omega)
        let c₁ := ((k : ℝ) + 6) / ((k : ℝ) + 2); let c₂ := -(3 : ℝ) / ((k : ℝ) + 2)
        let d := (3 : ℝ) / (4 * ((k : ℝ) + 2))
        let Pk := Polynomial.C (16 * d) * Polynomial.X + Polynomial.C (c₁ * l₄₁ + 3 * d)
        let P i := (if i ∈ Finset.Icc 2 (k - 1) then Polynomial.C c₁ * P₁ i else 0) +
          (if i ∈ Finset.Icc 2 (k - 2) then Polynomial.C c₂ * P₂ i else 0) +
          (if i = k then Pk else 0) + (if i = k - 1 then Polynomial.C (c₂ * l₄₂ + d) else 0) +
          (if i = k - 2 then Polynomial.C (-d) else 0)
        refine ⟨c₁ * l₁₁ + c₂ * l₁₂, c₁ * l₂₁ + c₂ * l₂₂, c₁ * l₃₁ + c₂ * l₃₂, d, P,
          fun i _ ↦ ?_, fun {h} hh ↦ ?_⟩
        · refine natDegree_add_le_of_le (natDegree_add_le_of_le (natDegree_add_le_of_le
            (natDegree_add_le_of_le ?_ ?_) ?_) (natDegree_ite_C_le _ _ _))
            (natDegree_ite_C_le _ _ _)
          · split_ifs with hm <;>
              first | exact (natDegree_C_mul_le c₁ _).trans (hdeg₁ i hm) | simp
          · split_ifs with hm <;>
              first | exact (natDegree_C_mul_le c₂ _).trans (hdeg₂ i hm) | simp
          · split_ifs <;> first | exact natDegree_linear_le _ _ | simp
        · have h26 := periodIntegral_relation_2_6 (k : ℤ) 1 hh
          have h1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          have h2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
          have hr₁ := hrep₁ hh; have hr₂ := hrep₂ hh
          rw [h1, show ((k : ℤ) - 1 + 1) = (k : ℤ) by ring] at hr₁
          rw [h2, show ((k : ℤ) - 2 + 1) = (k : ℤ) - 1 by ring] at hr₂
          have hsum_P : (∑ i ∈ Finset.Icc 2 k, (P i).eval h * periodIntegral (i : ℤ) 1 h) =
              c₁ * (∑ i ∈ Finset.Icc 2 (k - 1), (P₁ i).eval h * periodIntegral (i : ℤ) 1 h) +
              c₂ * (∑ i ∈ Finset.Icc 2 (k - 2), (P₂ i).eval h * periodIntegral (i : ℤ) 1 h) +
              Pk.eval h * periodIntegral (k : ℤ) 1 h +
              (c₂ * l₄₂ + d) * periodIntegral ((k : ℤ) - 1) 1 h -
              d * periodIntegral ((k : ℤ) - 2) 1 h := by
            simp only [P, Polynomial.eval_add, add_mul, Finset.sum_add_distrib]
            rw [sum_ite_mem_poly (Finset.Icc_subset_Icc_right (by omega)),
              sum_ite_mem_poly (Finset.Icc_subset_Icc_right (by omega)),
              sum_ite_eq_poly (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩),
              sum_ite_eq_poly (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
              sum_ite_eq_poly (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), h1, h2]
            simp only [Polynomial.eval_mul, Polynomial.eval_C, mul_assoc, ← Finset.mul_sum]; ring
          apply mul_left_cancel₀ (by positivity : (k : ℝ) + 2 ≠ 0)
          rw [hsum_P]; rw [hr₁, hr₂] at h26; dsimp only [c₁, c₂, d, Pk]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)] at h26
          push_cast at h26; field_simp; linear_combination 4 * h26

/-- Decomposition of `I_{k, 3}(h)` for `k ≥ 2` into `I_{1, 3}`, `I_{0, 3}`, `I_{0, 1}`,
`I_{1, 1}`, `I_{k+1, 1}`, and a linear-polynomial combination of `I_{i, 1}` for `2 ≤ i ≤ k`. -/
theorem lemma_2_1 {k : ℕ} (hk : 2 ≤ k) :
    ∃ lam₁ lam₂ lam₃ lam₄ : ℝ, ∃ P : ℕ → Polynomial ℝ,
      (∀ i ∈ Finset.Icc 2 k, (P i).natDegree ≤ 1) ∧
      ∀ {h : ℝ}, 0 < h →
        periodIntegral (k : ℤ) 3 h =
          (k : ℝ) * periodIntegral 1 3 h + lam₁ * periodIntegral 0 3 h +
            (∑ i ∈ Finset.Icc 2 k, (P i).eval h * periodIntegral (i : ℤ) 1 h) +
            lam₂ * periodIntegral 0 1 h + lam₃ * periodIntegral 1 1 h +
            lam₄ * periodIntegral ((k : ℤ) + 1) 1 h :=
  lemma_2_1_aux k (by omega)

/-- Relation expressing `I_{1, 3}(h)` in terms of `I_{-1, 3}(h)`, `I_{0, 3}(h)`, and
first-order moments `I_{m, 1}(h)` (`-1 ≤ m ≤ 2`). -/
theorem periodIntegral_one_three_relation {h : ℝ} (hh : 0 < h) :
    periodIntegral 1 3 h =
      (1 / 4 : ℝ) * (16 * h + 3) * periodIntegral 1 1 h +
        (7 / 3 : ℝ) * periodIntegral 0 3 h + (1 / 4 : ℝ) * periodIntegral 2 1 h -
        periodIntegral (-1) 3 h +
        (1 / 4 : ℝ) * periodIntegral 0 1 h - (1 / 4 : ℝ) * periodIntegral (-1) 1 h := by
  have h26 := periodIntegral_relation_2_6 1 1 hh; norm_num at h26; linarith

/-- Linear identity expressing `I_{3, 1}(h)` in the basis
`{I_{0, 1}, I_{1, 1}, I_{0, 3}, I_{2, 1}}`. -/
theorem periodIntegral_three_one_relation {h : ℝ} (hh : 0 < h) :
    periodIntegral 3 1 h =
      -periodIntegral 0 1 h - periodIntegral 1 1 h -
        (4 / 3 : ℝ) * periodIntegral 0 3 h - periodIntegral 2 1 h := by
  have h25 := periodIntegral_relation_2_5 3 1 hh
  have h29 := periodIntegral_one_three_relation hh; norm_num at h25; linarith

/-- Inversion expressing `I_{0, 3}(h)` in the basis `{I_{0,1}, I_{1,1}, I_{3,1}, I_{2,1}}`. -/
theorem periodIntegral_zero_three_eq {h : ℝ} (hh : 0 < h) :
    periodIntegral 0 3 h =
      -(3 / 4 : ℝ) * (periodIntegral 0 1 h + periodIntegral 1 1 h +
        periodIntegral 3 1 h + periodIntegral 2 1 h) := by
  linarith [periodIntegral_three_one_relation hh]

private def degBound (c m : ℕ) : ℕ := if m ≤ 2 then 0 else (m - c) / 2

private lemma degBound_mono_le {c m k : ℕ} (hm : m ≤ k) : degBound c m ≤ (k - c) / 2 := by
  dsimp only [degBound]; split_ifs
  · exact Nat.zero_le _
  · exact Nat.div_le_div_right (by omega)

private lemma one_add_degBound_le {c i k : ℕ} (hi : i ≤ k - 2) (hc : c ≤ 3) (hk : 5 ≤ k) :
    1 + degBound c i ≤ (k - c) / 2 := by
  dsimp only [degBound]; split_ifs
  · omega
  · rw [show (k - c) / 2 = 1 + (k - c - 2) / 2 by omega]
    exact Nat.add_le_add_left (Nat.div_le_div_right (by omega)) 1

private lemma natDegree_ite_mem_C_mul_le {m t k : ℕ} (c : ℝ) (P : ℕ → Polynomial ℝ)
    (ht : t ≤ k - 2) (hP : ∀ i ∈ Finset.Icc 2 t, (P i).natDegree ≤ 1) :
    (if m ∈ Finset.Icc 2 t then Polynomial.C c * P m else 0).natDegree ≤
      (if m ≤ k - 2 then 1 else 0) := by
  split_ifs with hm h2
  · exact (natDegree_C_mul_le c _).trans (hP m hm)
  · rw [Finset.mem_Icc] at hm; omega
  all_goals exact Nat.zero_le _

private lemma lemma_2_2_all (k : ℕ) :
    ∃ Pbar Qbar Rbar Sbar : Polynomial ℝ,
      Pbar.natDegree ≤ degBound 3 k ∧ Qbar.natDegree ≤ degBound 3 k ∧
      Rbar.natDegree ≤ degBound 3 k ∧ Sbar.natDegree ≤ degBound 2 k ∧
      ∀ {h : ℝ}, 0 < h →
        periodIntegral (k : ℤ) 1 h =
          Pbar.eval h * periodIntegral 0 1 h + Qbar.eval h * periodIntegral 1 1 h +
            Rbar.eval h * periodIntegral 0 3 h + Sbar.eval h * periodIntegral 2 1 h := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with
        rfl | rfl | rfl | rfl | rfl | hk5
      · refine ⟨Polynomial.C 1, 0, 0, 0, ?_, ?_, ?_, ?_, fun _ ↦ by simp⟩ <;> simp [degBound]
      · refine ⟨0, Polynomial.C 1, 0, 0, ?_, ?_, ?_, ?_, fun _ ↦ by simp⟩ <;> simp [degBound]
      · refine ⟨0, 0, 0, Polynomial.C 1, ?_, ?_, ?_, ?_, fun _ ↦ by simp⟩ <;> simp [degBound]
      · refine ⟨Polynomial.C (-1), Polynomial.C (-1), Polynomial.C (-(4 / 3 : ℝ)),
          Polynomial.C (-1), by simp [degBound], by simp [degBound], by simp [degBound],
          by simp [degBound], fun hh ↦ ?_⟩
        simp; linarith [periodIntegral_three_one_relation hh]
      · refine ⟨Polynomial.C (1 / 2 : ℝ), 0, 0,
          Polynomial.C 4 * Polynomial.X + Polynomial.C (1 / 2), by simp [degBound],
          by simp [degBound], by simp [degBound], by simp [degBound], fun hh ↦ ?_⟩
        have h25 := periodIntegral_relation_2_5 4 1 hh
        have h210 := periodIntegral_three_one_relation hh; norm_num at h25; simp; linarith
      · choose rp rq rr rs hdp hdq hdr hds hrep using fun m hm ↦ ih m hm
        obtain ⟨la₁, la₂, la₃, la₄, Pa, hPa_deg, hPa_rep⟩ := lemma_2_1_aux (k - 2) (by omega)
        obtain ⟨lb₁, lb₂, lb₃, lb₄, Pb, hPb_deg, hPb_rep⟩ := lemma_2_1_aux (k - 4) (by omega)
        let α := 4 * ((k : ℝ) - 4); let β := -4 * ((k : ℝ) - 2); let invk4 := ((k : ℝ) + 4)⁻¹
        let linMid := Polynomial.C (16 * ((k : ℝ) - 2)) * Polynomial.X +
          Polynomial.C (2 * (k : ℝ) - 10)
        let coeffOf m := (if m ∈ Finset.Icc 2 (k - 2) then Polynomial.C α * Pa m else 0) +
          (if m ∈ Finset.Icc 2 (k - 4) then Polynomial.C β * Pb m else 0) +
          (if m = k - 2 then linMid else 0) +
          (if m = k - 1 then Polynomial.C (α * la₄ - 6) else 0) +
          (if m = k - 3 then Polynomial.C (β * lb₄ - 6) else 0) +
          (if m = k - 4 then Polynomial.C (-((k : ℝ) - 2)) else 0) +
          (if m = 0 then Polynomial.C (α * la₂ + β * lb₂) else 0) +
          (if m = 1 then Polynomial.C (α * la₃ + β * lb₃) else 0)
        have hcoeff_deg : ∀ m ∈ Finset.range k,
            (coeffOf m).natDegree ≤ (if m ≤ k - 2 then 1 else 0) := fun m _ ↦ by
          refine natDegree_add_le_of_le (natDegree_add_le_of_le (natDegree_add_le_of_le
            (natDegree_add_le_of_le (natDegree_add_le_of_le (natDegree_add_le_of_le
              (natDegree_add_le_of_le (natDegree_ite_mem_C_mul_le α Pa (by omega) hPa_deg)
                (natDegree_ite_mem_C_mul_le β Pb (by omega) hPb_deg)) ?_)
              (natDegree_ite_C_le _ _ _)) (natDegree_ite_C_le _ _ _)) (natDegree_ite_C_le _ _ _))
            (natDegree_ite_C_le _ _ _)) (natDegree_ite_C_le _ _ _)
          split_ifs <;> first | exact natDegree_linear_le _ _ | omega | simp
        let mkPoly (f : ∀ m, m < k → Polynomial ℝ) :=
          (∑ m ∈ Finset.range k, coeffOf m * if hlt : m < k then f m hlt else 0) *
            Polynomial.C invk4
        have hbd : ∀ c ≤ 3, ∀ (f : ∀ m, m < k → Polynomial ℝ),
            (∀ m (hm : m < k), (f m hm).natDegree ≤ degBound c m) →
            (mkPoly f).natDegree ≤ (k - c) / 2 := fun c hc f hf ↦
          (natDegree_mul_C_le _ invk4).trans
            (Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ by
              have hm_lt := Finset.mem_range.mp hm
              have hcd := hcoeff_deg m hm
              have hfm : (if hlt : m < k then f m hlt else 0).natDegree ≤ degBound c m := by
                simp only [hm_lt, ↓reduceDIte]; exact hf m hm_lt
              refine Polynomial.natDegree_mul_le.trans ?_
              split_ifs at hcd with hm2
              · exact (Nat.add_le_add hcd hfm).trans (one_add_degBound_le hm2 hc hk5)
              · exact (Nat.add_le_add hcd hfm).trans
                  (by rw [zero_add]; exact degBound_mono_le hm_lt.le))
        let Rsum := Polynomial.C ((α * la₁ + β * lb₁) * invk4) + mkPoly rr
        have hk2 : ¬k ≤ 2 := by omega
        refine ⟨mkPoly rp, mkPoly rq, Rsum, mkPoly rs,
          by simpa [degBound, hk2] using hbd 3 (by omega) rp hdp,
          by simpa [degBound, hk2] using hbd 3 (by omega) rq hdq, ?_,
          by simpa [degBound, hk2] using hbd 2 (by omega) rs hds, fun {h} hh ↦ ?_⟩
        · rw [show degBound 3 k = (k - 3) / 2 by simp [degBound, hk2]]
          exact natDegree_add_le_of_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _)
            (hbd 3 (by omega) rr hdr)
        · have h25 := periodIntegral_relation_2_5 (k : ℤ) 1 hh
          have hz : ∀ j ≤ 4, ((k - j : ℕ) : ℤ) = (k : ℤ) - j := fun j hj ↦ by omega
          have ha := hPa_rep hh; have hb := hPb_rep hh
          rw [hz 2 (by omega), Nat.cast_ofNat, show ((k : ℤ) - 2 + 1) = (k : ℤ) - 1 by ring] at ha
          rw [hz 4 (by omega), Nat.cast_ofNat, show ((k : ℤ) - 4 + 1) = (k : ℤ) - 3 by ring] at hb
          have hsub : ∀ {t : ℕ}, t ≤ k - 1 → Finset.Icc 2 t ⊆ Finset.range k := fun ht _ hm ↦
            Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega)
          have hrm : ∀ {m : ℕ}, m < k → m ∈ Finset.range k := Finset.mem_range.mpr
          have heval_sum :
              (∑ m ∈ Finset.range k, (coeffOf m).eval h * periodIntegral (m : ℤ) 1 h) =
                α * (∑ m ∈ Finset.Icc 2 (k - 2), (Pa m).eval h * periodIntegral (m : ℤ) 1 h) +
                β * (∑ m ∈ Finset.Icc 2 (k - 4), (Pb m).eval h * periodIntegral (m : ℤ) 1 h) +
                linMid.eval h * periodIntegral ((k : ℤ) - 2) 1 h +
                (α * la₄ - 6) * periodIntegral ((k : ℤ) - 1) 1 h +
                (β * lb₄ - 6) * periodIntegral ((k : ℤ) - 3) 1 h -
                ((k : ℝ) - 2) * periodIntegral ((k : ℤ) - 4) 1 h +
                (α * la₂ + β * lb₂) * periodIntegral 0 1 h +
                (α * la₃ + β * lb₃) * periodIntegral 1 1 h := by
            simp only [coeffOf, Polynomial.eval_add, add_mul, Finset.sum_add_distrib]
            rw [sum_ite_mem_poly (hsub (by omega)), sum_ite_mem_poly (hsub (by omega)),
              sum_ite_eq_poly (hrm (by omega)), sum_ite_eq_poly (hrm (by omega)),
              sum_ite_eq_poly (hrm (by omega)), sum_ite_eq_poly (hrm (by omega)),
              sum_ite_eq_poly (hrm (by omega)), sum_ite_eq_poly (hrm (by omega)),
              hz 1 (by omega), hz 2 (by omega), hz 3 (by omega), hz 4 (by omega)]
            simp only [Polynomial.eval_mul, Polynomial.eval_C, mul_assoc, ← Finset.mul_sum]
            push_cast; ring
          have hcancel : α * ((k - 2 : ℕ) : ℝ) + β * ((k - 4 : ℕ) : ℝ) = 0 := by
            rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 4 ≤ k)]
            push_cast; dsimp only [α, β]; ring
          have hsum_coeff : (∑ m ∈ Finset.range k, (coeffOf m).eval h *
              periodIntegral (m : ℤ) 1 h) + (α * la₁ + β * lb₁) * periodIntegral 0 3 h =
              ((k : ℝ) + 4) * periodIntegral (k : ℤ) 1 h := by
            rw [heval_sum]; dsimp only [α, β, linMid]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X]
            push_cast at h25
            linear_combination -h25 - 4 * ((k : ℝ) - 4) * ha + 4 * ((k : ℝ) - 2) * hb -
              periodIntegral 1 3 h * hcancel
          let evalSum (f : ∀ m, m < k → Polynomial ℝ) :=
            ∑ m ∈ Finset.range k, (coeffOf m * if hlt : m < k then f m hlt else 0).eval h
          have hmk f : (mkPoly f).eval h = evalSum f * invk4 := by
            dsimp only [mkPoly, evalSum]
            rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
          have hexpand :
              (∑ m ∈ Finset.range k, (coeffOf m).eval h * periodIntegral (m : ℤ) 1 h) =
                evalSum rp * periodIntegral 0 1 h + evalSum rq * periodIntegral 1 1 h +
                evalSum rr * periodIntegral 0 3 h + evalSum rs * periodIntegral 2 1 h := by
            simp only [evalSum, Finset.sum_mul, Polynomial.eval_mul]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hm_lt := Finset.mem_range.mp hm
            simp only [hm_lt, ↓reduceDIte]; rw [hrep m hm_lt hh]; ring
          rw [hexpand] at hsum_coeff; rw [hmk rp, hmk rq, hmk rs]
          rw [show Rsum.eval h = ((α * la₁ + β * lb₁) + evalSum rr) * invk4 by
            dsimp only [Rsum]; rw [Polynomial.eval_add, Polynomial.eval_C, hmk]; ring]
          dsimp only [invk4]; field_simp [(by positivity : (k : ℝ) + 4 ≠ 0)]; linarith

/-- Polynomial-coefficient reduction of `I_{k, 1}(h)` for `k ≥ 3` into the generating basis
`{I_{0, 1}, I_{1, 1}, I_{0, 3}, I_{2, 1}}` with sharp half-integer degree bounds. -/
theorem lemma_2_2 {k : ℕ} (hk : 3 ≤ k) :
    ∃ Pbar Qbar Rbar Sbar : Polynomial ℝ,
      Pbar.natDegree ≤ (k - 3) / 2 ∧ Qbar.natDegree ≤ (k - 3) / 2 ∧
      Rbar.natDegree ≤ (k - 3) / 2 ∧ Sbar.natDegree ≤ (k - 2) / 2 ∧
      ∀ {h : ℝ}, 0 < h →
        periodIntegral (k : ℤ) 1 h =
          Pbar.eval h * periodIntegral 0 1 h + Qbar.eval h * periodIntegral 1 1 h +
            Rbar.eval h * periodIntegral 0 3 h + Sbar.eval h * periodIntegral 2 1 h := by
  obtain ⟨Pbar, Qbar, Rbar, Sbar, hP, hQ, hR, hS, heq⟩ := lemma_2_2_all k
  simp only [degBound, show ¬k ≤ 2 by omega, ↓reduceIte] at hP hQ hR hS
  exact ⟨Pbar, Qbar, Rbar, Sbar, hP, hQ, hR, hS, heq⟩

/-- Abelian integral evaluation at degree `0`. -/
lemma abelianIntegral_zero (a : ℕ → ℝ) (h : ℝ) :
    abelianIntegral a 0 h = (1 / 2 : ℝ) * a 0 * periodIntegral 0 1 h := by
  rw [abelianIntegral_def, Finset.sum_range_one, Nat.cast_zero]; ring

/-- Abelian integral evaluation at degree `1`. -/
lemma abelianIntegral_one (a : ℕ → ℝ) (h : ℝ) :
    abelianIntegral a 1 h =
      (1 / 2 : ℝ) * a 0 * periodIntegral 0 1 h + (1 / 2 : ℝ) * a 1 * periodIntegral 1 1 h := by
  rw [abelianIntegral_def, Finset.sum_range_succ, Finset.sum_range_one]; push_cast; ring

/-- Abelian integral evaluation at degree `2`. -/
lemma abelianIntegral_two (a : ℕ → ℝ) (h : ℝ) :
    abelianIntegral a 2 h =
      (1 / 2 : ℝ) * a 0 * periodIntegral 0 1 h + (1 / 2 : ℝ) * a 1 * periodIntegral 1 1 h +
        (1 / 2 : ℝ) * a 2 * periodIntegral 2 1 h := by
  rw [abelianIntegral_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]; push_cast; ring

/-- One-step splitting of `abelianIntegral a (n + 1) h`. -/
lemma abelianIntegral_succ (a : ℕ → ℝ) (n : ℕ) (h : ℝ) :
    abelianIntegral a (n + 1) h =
      abelianIntegral a n h + (1 / 2 : ℝ) * a (n + 1) * periodIntegral ((n : ℤ) + 1) 1 h := by
  rw [abelianIntegral_def, abelianIntegral_def, Finset.sum_range_succ]; push_cast; ring

/-- Vanishing top coefficient reduces `abelianIntegral a (n + 1) h` to `abelianIntegral a n h`. -/
lemma abelianIntegral_succ_of_eq_zero {a : ℕ → ℝ} {n : ℕ} (ha : a (n + 1) = 0) (h : ℝ) :
    abelianIntegral a (n + 1) h = abelianIntegral a n h := by
  rw [abelianIntegral_succ, ha, mul_zero, zero_mul, add_zero]

/-- Truncation of `abelianIntegral` when coefficients vanish above `m ≤ n`. -/
lemma abelianIntegral_eq_of_eq_zero {a : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (ha : ∀ i, m < i → i ≤ n → a i = 0) (h : ℝ) :
    abelianIntegral a n h = abelianIntegral a m h := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
      rw [abelianIntegral_succ_of_eq_zero (ha (n + 1) (by omega) le_rfl)]
      exact ih fun i hi1 hi2 ↦ ha i hi1 (by omega)

/-- Polynomial coefficients truncate cleanly at `p.natDegree` whenever `p.natDegree ≤ n`. -/
lemma abelianIntegral_coeff_poly (p : Polynomial ℝ) {n : ℕ} (hn : p.natDegree ≤ n) (h : ℝ) :
    abelianIntegral (fun i ↦ p.coeff i) n h =
      abelianIntegral (fun i ↦ p.coeff i) p.natDegree h :=
  abelianIntegral_eq_of_eq_zero hn (fun _ hi _ ↦ Polynomial.coeff_eq_zero_of_natDegree_lt hi) h

/-- Polynomial-coefficient algebraic structure of the Abelian integral `I(h)` for `n ≥ 3` in
the basis `{I_{0, 1}, I_{1, 1}, I_{3, 1}, I_{2, 1}}` with degree bounds `⌊(n-3)/2⌋` and
`⌊(n-2)/2⌋`. -/
theorem lemma_2_3 (a : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n) :
    ∃ P Q R S : Polynomial ℝ,
      P.natDegree ≤ (n - 3) / 2 ∧ Q.natDegree ≤ (n - 3) / 2 ∧
      R.natDegree ≤ (n - 3) / 2 ∧ S.natDegree ≤ (n - 2) / 2 ∧
      ∀ {h : ℝ}, 0 < h →
        abelianIntegral a n h =
          P.eval h * periodIntegral 0 1 h + Q.eval h * periodIntegral 1 1 h +
            R.eval h * periodIntegral 3 1 h + S.eval h * periodIntegral 2 1 h := by
  choose rp rq rr rs hdp hdq hdr hds hrep using lemma_2_2_all
  let sumPoly (f : ℕ → Polynomial ℝ) :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.C ((1 / 2 : ℝ) * a i) * f i
  have hdeg : ∀ (c : ℕ) (f : ℕ → Polynomial ℝ),
      (∀ i, (f i).natDegree ≤ degBound c i) → (sumPoly f).natDegree ≤ (n - c) / 2 :=
    fun c f hf ↦ Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (natDegree_C_mul_le _ _).trans ((hf i).trans
        (degBound_mono_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
  have hRbar := hdeg 3 rr hdr
  let P := sumPoly rp - Polynomial.C (3 / 4 : ℝ) * sumPoly rr
  let Q := sumPoly rq - Polynomial.C (3 / 4 : ℝ) * sumPoly rr
  let R := Polynomial.C (-(3 / 4 : ℝ)) * sumPoly rr
  let S := sumPoly rs - Polynomial.C (3 / 4 : ℝ) * sumPoly rr
  refine ⟨P, Q, R, S,
    natDegree_sub_le_of_le (hdeg 3 rp hdp) ((natDegree_C_mul_le _ _).trans hRbar),
    natDegree_sub_le_of_le (hdeg 3 rq hdq) ((natDegree_C_mul_le _ _).trans hRbar),
    (natDegree_C_mul_le _ _).trans hRbar,
    natDegree_sub_le_of_le (hdeg 2 rs hds)
      ((natDegree_C_mul_le _ _).trans (hRbar.trans (Nat.div_le_div_right (by omega)))),
    fun {h} hh ↦ ?_⟩
  rw [show abelianIntegral a n h = (sumPoly rp).eval h * periodIntegral 0 1 h +
      (sumPoly rq).eval h * periodIntegral 1 1 h + (sumPoly rr).eval h * periodIntegral 0 3 h +
      (sumPoly rs).eval h * periodIntegral 2 1 h by
    rw [abelianIntegral_def, Finset.mul_sum]
    simp only [sumPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Finset.sum_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hrep i hh]; ring,
    periodIntegral_zero_three_eq hh]
  simp only [P, Q, R, S, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; ring

end ReductionLemmas

end Papers.arxiv_2503_09004
