module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
   Zhanybai T. Zhusubaliyev, "Nonlinear dynamics in pulse-modulated feedback drug dosing",
   arXiv:2502.19878 (v1), https://arxiv.org/abs/2502.19878. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.DividedDifference
public import Papers.arxiv_2502_19878.PlantAndPKPD

import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divided Differences, Closed-Form Wiener Matrix Exponential, and Coordinate Firing Map

This module formalizes divided-difference identities on canonical `Lagrange.dividedDiff`, the
closed-form lower-triangular matrix exponential `exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂)` for
pairwise distinct compartmental decay rates, strict lower-triangular positivity, and the
coordinate-wise discrete firing map from Section V and the Appendix of Medvedev, Proskurnikov,
and Zhusubaliyev (`arXiv:2502.19878v1`).

## Main declarations

- **Divided-difference identities on `Lagrange.dividedDiff`**:
  - `Papers.«arxiv-2502.19878».dividedDiff_singleton_eq`,
    `Papers.«arxiv-2502.19878».dividedDiff_pair_eq`,
    `Papers.«arxiv-2502.19878».dividedDiff_pair_comm`,
    `Papers.«arxiv-2502.19878».dividedDiff_step_recurrence`,
    `Papers.«arxiv-2502.19878».dividedDiff_triple_eq`,
    `Papers.«arxiv-2502.19878».dividedDiff_triple_eq_sum`,
    `Papers.«arxiv-2502.19878».dividedDiff_triple_swap_left`,
    `Papers.«arxiv-2502.19878».dividedDiff_triple_swap_right`,
    `Papers.«arxiv-2502.19878».dividedDiff_triple_rev`, and strict positivity
    `Papers.«arxiv-2502.19878».dividedDiff_triple_exp_pos` via the mean-value theorem on `Real.exp`.
- **Closed-form Wiener matrix exponential**:
  - `Papers.«arxiv-2502.19878».wienerExpMatrix` with entrywise `@[simp, grind =]` simp lemmas,
    identity evaluation `wienerExpMatrix_zero`, and ODE generator identity
    `hasDerivAt_wienerExpMatrix_apply`.
  - Exact exponential evaluations `Papers.«arxiv-2502.19878».exp_smul_wienerMatrix_eq` (for all
    `t : ℝ` when `a₁, a₂, a₃` are pairwise distinct) and
    `Papers.«arxiv-2502.19878».exp_smul_wienerMatrix_dividedDiff` (in divided-difference form for
    `t ≠ 0`).
  - Strict lower-triangular positivity
    `Papers.«arxiv-2502.19878».exp_smul_wienerMatrix_entry_pos` for `0 < t`, `0 < g₁`, `0 < g₂`,
    and pairwise distinct `a₁, a₂, a₃`.
- **Coordinate-wise discrete firing map**:
  - `Papers.«arxiv-2502.19878».firingMapCoord` with coordinate lemmas `firingMapCoord_zero`,
    `firingMapCoord_one`, `firingMapCoord_two`, matrix-exponential equivalence theorems
    `exp_smul_wienerMatrix_mulVec_add_inputVec_eq_wienerExpMatrix` and
    `exp_smul_wienerMatrix_mulVec_add_inputVec_eq_firingMapCoord`, and strict positivity
    `firingMapCoord_pos` on the nonnegative orthant.

## Source correspondence

- `EMBC25.tex`, Appendix (lines 647--654):
  - First and recursive higher-order divided differences on `Lagrange.dividedDiff`:
    `dividedDiff_singleton_eq`, `dividedDiff_pair_eq`, `dividedDiff_step_recurrence`,
    `dividedDiff_triple_eq`.
- `EMBC25.tex`, Appendix (lines 656--663):
  - Closed-form matrix exponential of the third-order Wiener state matrix: `wienerExpMatrix`,
    `exp_smul_wienerMatrix_eq`, `exp_smul_wienerMatrix_dividedDiff`,
    `exp_smul_wienerMatrix_entry_pos`.
- `EMBC25.tex`, Section V (`\label{eq:map_element}`, lines 364--371)
  and Appendix (lines 664--670):
  - Element-wise discrete firing map: `firingMapCoord`,
    `exp_smul_wienerMatrix_mulVec_add_inputVec_eq_firingMapCoord`, `firingMapCoord_pos`. In the
    Appendix display, the arguments inside `\mathrm{e}[-a_i t, \dots]` denote `-a_i T_n` with
    firing interval `T_n = Φ(x_{3,n})`.

-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2502_19878

/-! ### 1. First, second, and recursive divided-difference identities on `Lagrange.dividedDiff` -/

/-- Evaluating `Lagrange.dividedDiff` at a single node `![x₀]` returns `h x₀`. -/
theorem dividedDiff_singleton_eq (h : ℝ → ℝ) (x₀ : ℝ) :
    Lagrange.dividedDiff ![x₀] h = h x₀ := by
  simp [Lagrange.dividedDiff_apply]

/-- First divided difference `h[x₁, x₂] = (h x₁ - h x₂) / (x₁ - x₂)` on canonical
`Lagrange.dividedDiff ![x₁, x₂] h` (holding unconditionally by `0⁻¹ = 0` when `x₁ = x₂`). -/
theorem dividedDiff_pair_eq (h : ℝ → ℝ) (x₁ x₂ : ℝ) :
    Lagrange.dividedDiff ![x₁, x₂] h = (h x₁ - h x₂) / (x₁ - x₂) := by
  rw [Lagrange.dividedDiff_apply, Fin.sum_univ_two]
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp only [he0, he1, Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [show x₂ - x₁ = -(x₁ - x₂) by ring, inv_neg, div_eq_mul_inv]
  ring

/-- Symmetry of the first divided difference: `h[x₁, x₂] = h[x₂, x₁]`. -/
theorem dividedDiff_pair_comm (h : ℝ → ℝ) (x₁ x₂ : ℝ) :
    Lagrange.dividedDiff ![x₁, x₂] h = Lagrange.dividedDiff ![x₂, x₁] h := by
  have heq : (![x₂, x₁] ∘ Equiv.swap (0 : Fin 2) 1) = ![x₁, x₂] := by
    ext i; fin_cases i <;> rfl
  rw [← heq, Lagrange.dividedDiff_comp_equiv]

/-- Recursive Appendix identity on `Lagrange.dividedDiff` for any injective node tuple
`x : Fin (m + 2) → ℝ`:
`h[x₀, …, x_{m+1}] = (h[x₁, …, x_{m+1}] - h[x₀, …, x_m]) / (x_{m+1} - x₀)`. -/
theorem dividedDiff_step_recurrence {m : ℕ} {x : Fin (m + 2) → ℝ}
    (hx : Function.Injective x) (h : ℝ → ℝ) :
    Lagrange.dividedDiff x h =
      (Lagrange.dividedDiff (Fin.tail x) h - Lagrange.dividedDiff (Fin.init x) h) /
        (x (Fin.last (m + 1)) - x 0) := by
  have hne : x (Fin.last (m + 1)) - x 0 ≠ 0 :=
    sub_ne_zero.mpr (hx.ne Fin.last_pos.ne')
  exact (eq_div_iff hne).mpr (by rw [mul_comm]; exact Lagrange.sub_mul_dividedDiff_tail_init hx h)

/-- Second divided difference `h[x₀, x₁, x₂] = (h[x₁, x₂] - h[x₀, x₁]) / (x₂ - x₀)` on
canonical `Lagrange.dividedDiff ![x₀, x₁, x₂] h` for pairwise distinct nodes. -/
theorem dividedDiff_triple_eq (h : ℝ → ℝ) {x₀ x₁ x₂ : ℝ}
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) :
    Lagrange.dividedDiff ![x₀, x₁, x₂] h =
      (Lagrange.dividedDiff ![x₁, x₂] h - Lagrange.dividedDiff ![x₀, x₁] h) / (x₂ - x₀) := by
  have hinj : Function.Injective ![x₀, x₁, x₂] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have htail : Fin.tail ![x₀, x₁, x₂] = ![x₁, x₂] := by
    ext i; fin_cases i <;> rfl
  have hinit : Fin.init ![x₀, x₁, x₂] = ![x₀, x₁] := by
    ext i; fin_cases i <;> rfl
  have hrec := dividedDiff_step_recurrence hinj h
  have hlast : (![x₀, x₁, x₂] : Fin 3 → ℝ) (Fin.last 2) = x₂ := rfl
  have hzero : (![x₀, x₁, x₂] : Fin 3 → ℝ) 0 = x₀ := rfl
  rwa [htail, hinit, hlast, hzero] at hrec

/-- Symmetric partial-fraction expansion of `Lagrange.dividedDiff ![x₀, x₁, x₂] h`. -/
theorem dividedDiff_triple_eq_sum (h : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) :
    Lagrange.dividedDiff ![x₀, x₁, x₂] h =
      h x₀ / ((x₀ - x₁) * (x₀ - x₂)) +
        h x₁ / ((x₁ - x₀) * (x₁ - x₂)) +
        h x₂ / ((x₂ - x₀) * (x₂ - x₁)) := by
  rw [Lagrange.dividedDiff_apply, Fin.sum_univ_three]
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have hv0 : (![x₀, x₁, x₂] : Fin 3 → ℝ) 0 = x₀ := rfl
  have hv1 : (![x₀, x₁, x₂] : Fin 3 → ℝ) 1 = x₁ := rfl
  have hv2 : (![x₀, x₁, x₂] : Fin 3 → ℝ) 2 = x₂ := rfl
  simp only [he0, he1, he2]
  rw [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  simp only [hv0, hv1, hv2, div_eq_mul_inv, mul_inv]

/-- Reversal symmetry `h[x₀, x₁, x₂] = h[x₂, x₁, x₀]` on `Lagrange.dividedDiff`. -/
theorem dividedDiff_triple_rev (h : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) :
    Lagrange.dividedDiff ![x₀, x₁, x₂] h = Lagrange.dividedDiff ![x₂, x₁, x₀] h := by
  have heq : (![x₂, x₁, x₀] ∘ Equiv.swap (0 : Fin 3) 2) = ![x₀, x₁, x₂] := by
    ext i; fin_cases i <;> rfl
  rw [← heq, Lagrange.dividedDiff_comp_equiv]

/-- Transposing the first two nodes preserves `Lagrange.dividedDiff ![x₀, x₁, x₂] h`. -/
theorem dividedDiff_triple_swap_left (h : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) :
    Lagrange.dividedDiff ![x₀, x₁, x₂] h = Lagrange.dividedDiff ![x₁, x₀, x₂] h := by
  have heq : (![x₁, x₀, x₂] ∘ Equiv.swap (0 : Fin 3) 1) = ![x₀, x₁, x₂] := by
    ext i; fin_cases i <;> rfl
  rw [← heq, Lagrange.dividedDiff_comp_equiv]

/-- Transposing the last two nodes preserves `Lagrange.dividedDiff ![x₀, x₁, x₂] h`. -/
theorem dividedDiff_triple_swap_right (h : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) :
    Lagrange.dividedDiff ![x₀, x₁, x₂] h = Lagrange.dividedDiff ![x₀, x₂, x₁] h := by
  have heq : (![x₀, x₂, x₁] ∘ Equiv.swap (1 : Fin 3) 2) = ![x₀, x₁, x₂] := by
    ext i; fin_cases i <;> rfl
  rw [← heq, Lagrange.dividedDiff_comp_equiv]

private lemma dividedDiff_triple_exp_pos_of_lt {x₀ x₁ x₂ : ℝ}
    (h₀₁ : x₀ < x₁) (h₁₂ : x₁ < x₂) :
    0 < Lagrange.dividedDiff ![x₀, x₁, x₂] Real.exp := by
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp h₀₁
    Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp h₁₂
    Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
  have hd₁ : Lagrange.dividedDiff ![x₀, x₁] Real.exp = Real.exp c₁ := by
    rw [dividedDiff_pair_comm, dividedDiff_pair_eq, hslope₁]
  have hd₂ : Lagrange.dividedDiff ![x₁, x₂] Real.exp = Real.exp c₂ := by
    rw [dividedDiff_pair_comm, dividedDiff_pair_eq, hslope₂]
  have hexp : Real.exp c₁ < Real.exp c₂ := Real.exp_lt_exp.mpr (lt_trans hc₁.2 hc₂.1)
  rw [dividedDiff_triple_eq Real.exp h₀₁.ne (lt_trans h₀₁ h₁₂).ne h₁₂.ne, hd₁, hd₂]
  exact div_pos (sub_pos.mpr hexp) (sub_pos.mpr (lt_trans h₀₁ h₁₂))

/-- For any pairwise distinct nodes `x₀, x₁, x₂ : ℝ`, the second divided difference
`Lagrange.dividedDiff ![x₀, x₁, x₂] Real.exp` of the exponential function is strictly positive. -/
theorem dividedDiff_triple_exp_pos {x₀ x₁ x₂ : ℝ}
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) :
    0 < Lagrange.dividedDiff ![x₀, x₁, x₂] Real.exp := by
  rcases lt_trichotomy x₀ x₁ with h01 | rfl | h10
  · rcases lt_trichotomy x₁ x₂ with h12 | rfl | h21
    · exact dividedDiff_triple_exp_pos_of_lt h01 h12
    · exact absurd rfl h₁₂
    · rcases lt_trichotomy x₀ x₂ with h02 | rfl | h20
      · rw [dividedDiff_triple_swap_right]
        exact dividedDiff_triple_exp_pos_of_lt h02 h21
      · exact absurd rfl h₀₂
      · rw [dividedDiff_triple_swap_right, dividedDiff_triple_swap_left]
        exact dividedDiff_triple_exp_pos_of_lt h20 h01
  · exact absurd rfl h₀₁
  · rcases lt_trichotomy x₀ x₂ with h02 | rfl | h20
    · rw [dividedDiff_triple_swap_left]
      exact dividedDiff_triple_exp_pos_of_lt h10 h02
    · exact absurd rfl h₀₂
    · rcases lt_trichotomy x₁ x₂ with h12 | rfl | h21
      · rw [dividedDiff_triple_swap_left, dividedDiff_triple_swap_right]
        exact dividedDiff_triple_exp_pos_of_lt h12 h20
      · exact absurd rfl h₁₂
      · rw [dividedDiff_triple_rev]
        exact dividedDiff_triple_exp_pos_of_lt h21 h10

/-! ### 2. Closed-form matrix exponential of the `3 × 3` Wiener state matrix -/

/-- Closed-form `3 × 3` lower-triangular transition matrix `exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂)`
for distinct decay rates `a₁, a₂, a₃`. -/
noncomputable def wienerExpMatrix (a₁ a₂ a₃ g₁ g₂ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![Real.exp (-a₁ * t), 0, 0],
      ![g₁ * (Real.exp (-a₁ * t) - Real.exp (-a₂ * t)) / (a₂ - a₁), Real.exp (-a₂ * t), 0],
      ![g₁ * g₂ *
          ((Real.exp (-a₁ * t) - Real.exp (-a₂ * t)) / (a₂ - a₁) -
            (Real.exp (-a₂ * t) - Real.exp (-a₃ * t)) / (a₃ - a₂)) /
          (a₃ - a₁),
        g₂ * (Real.exp (-a₂ * t) - Real.exp (-a₃ * t)) / (a₃ - a₂),
        Real.exp (-a₃ * t)]]

/-- Definitional expansion of `wienerExpMatrix`. -/
theorem wienerExpMatrix_def (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    wienerExpMatrix a₁ a₂ a₃ g₁ g₂ t =
      Matrix.of
        ![![Real.exp (-a₁ * t), 0, 0],
          ![g₁ * (Real.exp (-a₁ * t) - Real.exp (-a₂ * t)) / (a₂ - a₁), Real.exp (-a₂ * t), 0],
          ![g₁ * g₂ *
              ((Real.exp (-a₁ * t) - Real.exp (-a₂ * t)) / (a₂ - a₁) -
                (Real.exp (-a₂ * t) - Real.exp (-a₃ * t)) / (a₃ - a₂)) /
              (a₃ - a₁),
            g₂ * (Real.exp (-a₂ * t) - Real.exp (-a₃ * t)) / (a₃ - a₂),
            Real.exp (-a₃ * t)]] :=
  rfl

@[simp, grind =]
theorem wienerExpMatrix_zero_zero (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    wienerExpMatrix a₁ a₂ a₃ g₁ g₂ t 0 0 = Real.exp (-a₁ * t) :=
  rfl

@[simp, grind =]
theorem wienerExpMatrix_zero_one (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    wienerExpMatrix a₁ a₂ a₃ g₁ g₂ t 0 1 = 0 :=
  rfl

@[simp, grind =]
theorem wienerExpMatrix_zero_two (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    wienerExpMatrix a₁ a₂ a₃ g₁ g₂ t 0 2 = 0 :=
  rfl

@[simp, grind =]
theorem wienerExpMatrix_one_zero (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    wienerExpMatrix a₁ a₂ a₃ g₁ g₂ t 1 0 =
      g₁ * (Real.exp (-a₁ * t) - Real.exp (-a₂ * t)) / (a₂ - a₁) :=
  rfl

@[simp, grind =]
theorem wienerExpMatrix_one_one (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    wienerExpMatrix a₁ a₂ a₃ g₁ g₂ t 1 1 = Real.exp (-a₂ * t) :=
  rfl

@[simp, grind =]
theorem wienerExpMatrix_one_two (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    wienerExpMatrix a₁ a₂ a₃ g₁ g₂ t 1 2 = 0 :=
  rfl

@[simp, grind =]
theorem wienerExpMatrix_two_zero (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    wienerExpMatrix a₁ a₂ a₃ g₁ g₂ t 2 0 =
      g₁ * g₂ *
        ((Real.exp (-a₁ * t) - Real.exp (-a₂ * t)) / (a₂ - a₁) -
          (Real.exp (-a₂ * t) - Real.exp (-a₃ * t)) / (a₃ - a₂)) /
        (a₃ - a₁) :=
  rfl

@[simp, grind =]
theorem wienerExpMatrix_two_one (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    wienerExpMatrix a₁ a₂ a₃ g₁ g₂ t 2 1 =
      g₂ * (Real.exp (-a₂ * t) - Real.exp (-a₃ * t)) / (a₃ - a₂) :=
  rfl

@[simp, grind =]
theorem wienerExpMatrix_two_two (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    wienerExpMatrix a₁ a₂ a₃ g₁ g₂ t 2 2 = Real.exp (-a₃ * t) :=
  rfl

/-- At `t = 0`, `wienerExpMatrix a₁ a₂ a₃ g₁ g₂ 0` equals the identity matrix `1`. -/
@[simp, grind =]
theorem wienerExpMatrix_zero (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    wienerExpMatrix a₁ a₂ a₃ g₁ g₂ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma hasDerivAt_exp_neg_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s)) (-a * Real.exp (-a * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -a * s) (-a) t := by
    simpa using (hasDerivAt_id t).const_mul (-a)
  have hcomp : HasDerivAt (Real.exp ∘ fun s : ℝ ↦ -a * s) (Real.exp (-a * t) * -a) t :=
    (Real.hasDerivAt_exp (-a * t)).comp t hlin
  simpa [Function.comp_def, mul_comm] using hcomp

private lemma hasDerivAt_wienerExpMatrix_apply (a₁ a₂ a₃ g₁ g₂ : ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ wienerExpMatrix a₁ a₂ a₃ g₁ g₂ s i j)
      ((wienerMatrix a₁ a₂ a₃ g₁ g₂ * wienerExpMatrix a₁ a₂ a₃ g₁ g₂ t) i j) t := by
  have d₂₁ : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have d₃₁ : a₃ - a₁ ≠ 0 := sub_ne_zero.mpr h₁₃.symm
  have d₃₂ : a₃ - a₂ ≠ 0 := sub_ne_zero.mpr h₂₃.symm
  have he₁ := hasDerivAt_exp_neg_mul a₁ t
  have he₂ := hasDerivAt_exp_neg_mul a₂ t
  have he₃ := hasDerivAt_exp_neg_mul a₃ t
  have hf₁₂ : HasDerivAt
      (fun s : ℝ ↦ (Real.exp (-a₁ * s) - Real.exp (-a₂ * s)) / (a₂ - a₁))
      ((-a₁ * Real.exp (-a₁ * t) - -a₂ * Real.exp (-a₂ * t)) / (a₂ - a₁)) t :=
    (he₁.sub he₂).div_const (a₂ - a₁)
  have hf₂₃ : HasDerivAt
      (fun s : ℝ ↦ (Real.exp (-a₂ * s) - Real.exp (-a₃ * s)) / (a₃ - a₂))
      ((-a₂ * Real.exp (-a₂ * t) - -a₃ * Real.exp (-a₃ * t)) / (a₃ - a₂)) t :=
    (he₂.sub he₃).div_const (a₃ - a₂)
  fin_cases i <;> fin_cases j
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using he₁
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const t (0 : ℝ)
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const t (0 : ℝ)
  · have h10' : HasDerivAt
        (fun s : ℝ ↦ g₁ * (Real.exp (-a₁ * s) - Real.exp (-a₂ * s)) / (a₂ - a₁))
        (g₁ * ((-a₁ * Real.exp (-a₁ * t) - -a₂ * Real.exp (-a₂ * t)) / (a₂ - a₁))) t := by
      simpa [mul_div_assoc] using hf₁₂.const_mul g₁
    have hval :
        g₁ * ((-a₁ * Real.exp (-a₁ * t) - -a₂ * Real.exp (-a₂ * t)) / (a₂ - a₁)) =
          (wienerMatrix a₁ a₂ a₃ g₁ g₂ * wienerExpMatrix a₁ a₂ a₃ g₁ g₂ t) 1 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three, wienerMatrix_one_zero,
        wienerMatrix_one_one, wienerMatrix_one_two, wienerExpMatrix_zero_zero,
        wienerExpMatrix_one_zero, wienerExpMatrix_two_zero]
      field_simp [d₂₁]
      ring
    rwa [hval] at h10'
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using he₂
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hasDerivAt_const t (0 : ℝ)
  · have h20 : HasDerivAt
        (fun s : ℝ ↦
          g₁ * g₂ *
            ((Real.exp (-a₁ * s) - Real.exp (-a₂ * s)) / (a₂ - a₁) -
              (Real.exp (-a₂ * s) - Real.exp (-a₃ * s)) / (a₃ - a₂)) /
            (a₃ - a₁))
        (g₁ * g₂ *
          (((-a₁ * Real.exp (-a₁ * t) - -a₂ * Real.exp (-a₂ * t)) / (a₂ - a₁)) -
            ((-a₂ * Real.exp (-a₂ * t) - -a₃ * Real.exp (-a₃ * t)) / (a₃ - a₂))) /
          (a₃ - a₁)) t :=
      ((hf₁₂.sub hf₂₃).const_mul (g₁ * g₂)).div_const (a₃ - a₁)
    have hval :
        g₁ * g₂ *
          (((-a₁ * Real.exp (-a₁ * t) - -a₂ * Real.exp (-a₂ * t)) / (a₂ - a₁)) -
            ((-a₂ * Real.exp (-a₂ * t) - -a₃ * Real.exp (-a₃ * t)) / (a₃ - a₂))) /
          (a₃ - a₁) =
          (wienerMatrix a₁ a₂ a₃ g₁ g₂ * wienerExpMatrix a₁ a₂ a₃ g₁ g₂ t) 2 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three, wienerMatrix_two_zero,
        wienerMatrix_two_one, wienerMatrix_two_two, wienerExpMatrix_zero_zero,
        wienerExpMatrix_one_zero, wienerExpMatrix_two_zero]
      field_simp [d₂₁, d₃₁, d₃₂]
      ring
    rwa [hval] at h20
  · have h21 : HasDerivAt
        (fun s : ℝ ↦ g₂ * (Real.exp (-a₂ * s) - Real.exp (-a₃ * s)) / (a₃ - a₂))
        (g₂ * ((-a₂ * Real.exp (-a₂ * t) - -a₃ * Real.exp (-a₃ * t)) / (a₃ - a₂))) t := by
      simpa [mul_div_assoc] using hf₂₃.const_mul g₂
    have hval :
        g₂ * ((-a₂ * Real.exp (-a₂ * t) - -a₃ * Real.exp (-a₃ * t)) / (a₃ - a₂)) =
          (wienerMatrix a₁ a₂ a₃ g₁ g₂ * wienerExpMatrix a₁ a₂ a₃ g₁ g₂ t) 2 1 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three, wienerMatrix_two_zero,
        wienerMatrix_two_one, wienerMatrix_two_two, wienerExpMatrix_zero_one,
        wienerExpMatrix_one_one, wienerExpMatrix_two_one]
      field_simp [d₃₂]
      ring
    rwa [hval] at h21
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using he₃

/-- Closed-form matrix exponential of the third-order Wiener matrix: for pairwise distinct decay
rates `a₁, a₂, a₃` and every `t : ℝ`,
`NormedSpace.exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂) = wienerExpMatrix a₁ a₂ a₃ g₁ g₂ t`. -/
theorem exp_smul_wienerMatrix_eq (a₁ a₂ a₃ g₁ g₂ : ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) (t : ℝ) :
    NormedSpace.exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂) =
      wienerExpMatrix a₁ a₂ a₃ g₁ g₂ t := by
  let A := wienerMatrix a₁ a₂ a₃ g₁ g₂
  let E := wienerExpMatrix a₁ a₂ a₃ g₁ g₂
  have hzero : ∀ (i j : Fin 3) (s : ℝ),
      HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (-u • A) * E u) i j) 0 s := by
    intro i j s
    have hneg : HasDerivAt (fun u : ℝ ↦ -u) (-1) s := (hasDerivAt_id s).neg
    have hterm : ∀ k : Fin 3,
        HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-u • A) i k * E u k j)
          (-((NormedSpace.exp (-s • A) * A) i k) * E s k j +
            NormedSpace.exp (-s • A) i k * (A * E s) k j) s := by
      intro k
      have hcomp : HasDerivAt ((fun u : ℝ ↦ NormedSpace.exp (u • A) i k) ∘ fun u : ℝ ↦ -u)
          ((NormedSpace.exp ((-s) • A) * A) i k * -1) s :=
        (Matrix.hasDerivAt_exp_smul_const_apply A (-s) i k).comp s hneg
      have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-u • A) i k)
          (-((NormedSpace.exp (-s • A) * A) i k)) s := by
        simpa [Function.comp_def, neg_smul] using hcomp
      exact hexp.mul (hasDerivAt_wienerExpMatrix_apply a₁ a₂ a₃ g₁ g₂ h₁₂ h₁₃ h₂₃ s k j)
    have hsum : HasDerivAt
        (fun u : ℝ ↦ ∑ k : Fin 3, NormedSpace.exp (-u • A) i k * E u k j)
        (∑ k : Fin 3,
          (-((NormedSpace.exp (-s • A) * A) i k) * E s k j +
            NormedSpace.exp (-s • A) i k * (A * E s) k j)) s := by
      simp_rw [Fin.sum_univ_three]
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    have hcancel :
        (∑ k : Fin 3,
          (-((NormedSpace.exp (-s • A) * A) i k) * E s k j +
            NormedSpace.exp (-s • A) i k * (A * E s) k j)) = 0 := by
      have hassoc : ((NormedSpace.exp (-s • A) * A) * E s) i j =
          (NormedSpace.exp (-s • A) * (A * E s)) i j := by
        rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Fin.sum_univ_three] at hassoc ⊢
      linarith
    rwa [hcancel] at hsum
  have hconst : NormedSpace.exp (-t • A) * E t = 1 := by
    ext i j
    have hcont : ContinuousOn (fun u : ℝ ↦ (NormedSpace.exp (-u • A) * E u) i j)
        (Set.Icc (min 0 t) (max 0 t)) :=
      fun u _ ↦ (hzero i j u).continuousAt.continuousWithinAt
    by_cases ht : t = 0
    · simp [ht, E, NormedSpace.exp_zero, wienerExpMatrix_zero]
    · have hlt : min 0 t < max 0 t := by
        rcases lt_or_gt_of_ne ht with hneg | hpos
        · simp [min_eq_right hneg.le, max_eq_left hneg.le, hneg]
        · simp [min_eq_left hpos.le, max_eq_right hpos.le, hpos]
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun u : ℝ ↦ (NormedSpace.exp (-u • A) * E u) i j) (fun _ ↦ 0) hlt hcont
        fun u _ ↦ hzero i j u
      have hsub : (NormedSpace.exp (-max 0 t • A) * E (max 0 t)) i j -
          (NormedSpace.exp (-min 0 t • A) * E (min 0 t)) i j = 0 := by
        rw [eq_comm, div_eq_zero_iff] at hslope
        rcases hslope with hnum | hden
        · exact hnum
        · exact absurd hden (sub_ne_zero.mpr hlt.ne')
      have heq : (NormedSpace.exp (-t • A) * E t) i j =
          (NormedSpace.exp (-(0 : ℝ) • A) * E 0) i j := by
        rcases lt_or_gt_of_ne ht with hneg | hpos
        · simp only [min_eq_right hneg.le, max_eq_left hneg.le] at hsub
          linarith
        · simp only [min_eq_left hpos.le, max_eq_right hpos.le] at hsub
          linarith
      simpa [E, NormedSpace.exp_zero, wienerExpMatrix_zero] using heq
  have hinv : NormedSpace.exp (t • A) * NormedSpace.exp (-t • A) = 1 := by
    have hcomm : Commute (t • A) (-t • A) :=
      ((Commute.refl A).smul_left t).smul_right (-t)
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  calc
    NormedSpace.exp (t • A)
      = NormedSpace.exp (t • A) * 1 := by rw [Matrix.mul_one]
    _ = NormedSpace.exp (t • A) * (NormedSpace.exp (-t • A) * E t) := by rw [hconst]
    _ = (NormedSpace.exp (t • A) * NormedSpace.exp (-t • A)) * E t := by rw [Matrix.mul_assoc]
    _ = 1 * E t := by rw [hinv]
    _ = E t := by rw [Matrix.one_mul]

/-- Divided-difference representation of the matrix exponential
`NormedSpace.exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂)` for `t ≠ 0` and pairwise distinct decay rates
`a₁, a₂, a₃`. -/
theorem exp_smul_wienerMatrix_dividedDiff (a₁ a₂ a₃ g₁ g₂ : ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) {t : ℝ} (ht : t ≠ 0) :
    NormedSpace.exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂) =
      Matrix.of
        ![![Real.exp (-a₁ * t), 0, 0],
          ![g₁ * t * Lagrange.dividedDiff ![-a₁ * t, -a₂ * t] Real.exp,
            Real.exp (-a₂ * t), 0],
          ![g₁ * g₂ * t ^ 2 * Lagrange.dividedDiff ![-a₁ * t, -a₂ * t, -a₃ * t] Real.exp,
            g₂ * t * Lagrange.dividedDiff ![-a₂ * t, -a₃ * t] Real.exp,
            Real.exp (-a₃ * t)]] := by
  have d₂₁ : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have d₃₂ : a₃ - a₂ ≠ 0 := sub_ne_zero.mpr h₂₃.symm
  have d₃₁ : a₃ - a₁ ≠ 0 := sub_ne_zero.mpr h₁₃.symm
  have hdiff₁₂ : -a₁ * t - -a₂ * t ≠ 0 := by
    rw [show -a₁ * t - -a₂ * t = (a₂ - a₁) * t by ring]
    exact mul_ne_zero d₂₁ ht
  have hdiff₃₁ : -a₃ * t - -a₁ * t ≠ 0 := by
    rw [show -a₃ * t - -a₁ * t = (a₁ - a₃) * t by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h₁₃) ht
  have hdiff₂₃ : -a₂ * t - -a₃ * t ≠ 0 := by
    rw [show -a₂ * t - -a₃ * t = (a₃ - a₂) * t by ring]
    exact mul_ne_zero d₃₂ ht
  have ht₁₂ : -a₁ * t ≠ -a₂ * t := sub_ne_zero.mp hdiff₁₂
  have ht₁₃ : -a₁ * t ≠ -a₃ * t := (sub_ne_zero.mp hdiff₃₁).symm
  have ht₂₃ : -a₂ * t ≠ -a₃ * t := sub_ne_zero.mp hdiff₂₃
  have hd₁₂ :
      Lagrange.dividedDiff ![-a₁ * t, -a₂ * t] Real.exp =
        ((Real.exp (-a₁ * t) - Real.exp (-a₂ * t)) / (a₂ - a₁)) / t := by
    rw [dividedDiff_pair_eq, div_div, div_eq_div_iff hdiff₁₂ (mul_ne_zero d₂₁ ht)]
    ring
  have hd₂₃ :
      Lagrange.dividedDiff ![-a₂ * t, -a₃ * t] Real.exp =
        ((Real.exp (-a₂ * t) - Real.exp (-a₃ * t)) / (a₃ - a₂)) / t := by
    rw [dividedDiff_pair_eq, div_div, div_eq_div_iff hdiff₂₃ (mul_ne_zero d₃₂ ht)]
    ring
  rw [exp_smul_wienerMatrix_eq a₁ a₂ a₃ g₁ g₂ h₁₂ h₁₃ h₂₃ t]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, wienerExpMatrix,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
  · rw [hd₁₂, mul_assoc g₁ t, mul_div_cancel₀ _ ht, mul_div_assoc]
  · rw [dividedDiff_triple_eq Real.exp ht₁₂ ht₁₃ ht₂₃, hd₂₃, hd₁₂, ← sub_div, div_div,
      ← mul_div_assoc, div_eq_div_iff d₃₁ (mul_ne_zero ht hdiff₃₁)]
    ring
  · rw [hd₂₃, mul_assoc g₂ t, mul_div_cancel₀ _ ht, mul_div_assoc]

private lemma exp_sub_div_sub_pos {a b t : ℝ} (hab : a ≠ b) (ht : 0 < t) :
    0 < (Real.exp (-a * t) - Real.exp (-b * t)) / (b - a) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hexp : Real.exp (-b * t) < Real.exp (-a * t) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact div_pos (sub_pos.mpr hexp) (sub_pos.mpr hlt)
  · have hexp : Real.exp (-a * t) < Real.exp (-b * t) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact div_pos_of_neg_of_neg (sub_neg.mpr hexp) (sub_neg.mpr hgt)

/-- Strict lower-triangular positivity of the Wiener matrix exponential: for `0 < t`, `0 < g₁`,
`0 < g₂`, and pairwise distinct decay rates `a₁, a₂, a₃`, every entry `(i, j)` with `j ≤ i` of
`NormedSpace.exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂)` is strictly positive. -/
theorem exp_smul_wienerMatrix_entry_pos (a₁ a₂ a₃ : ℝ) {g₁ g₂ t : ℝ}
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (ht : 0 < t)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) {i j : Fin 3} (hji : j ≤ i) :
    0 < NormedSpace.exp (t • wienerMatrix a₁ a₂ a₃ g₁ g₂) i j := by
  rw [exp_smul_wienerMatrix_dividedDiff a₁ a₂ a₃ g₁ g₂ h₁₂ h₁₃ h₂₃ ht.ne']
  have hn₁₂ : -(a₁ * t) ≠ -(a₂ * t) := fun h ↦ h₁₂ (by nlinarith)
  have hn₁₃ : -(a₁ * t) ≠ -(a₃ * t) := fun h ↦ h₁₃ (by nlinarith)
  have hn₂₃ : -(a₂ * t) ≠ -(a₃ * t) := fun h ↦ h₂₃ (by nlinarith)
  fin_cases i <;> fin_cases j <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val] at hji ⊢
  · exact Real.exp_pos _
  · exact absurd hji (by decide)
  · exact absurd hji (by decide)
  · have hpos : 0 < Lagrange.dividedDiff ![-(a₁ * t), -(a₂ * t)] Real.exp := by
      have heq : Lagrange.dividedDiff ![-(a₁ * t), -(a₂ * t)] Real.exp =
          ((Real.exp (-a₁ * t) - Real.exp (-a₂ * t)) / (a₂ - a₁)) / t := by
        rw [dividedDiff_pair_eq]
        have : -(a₁ * t) - -(a₂ * t) = (a₂ - a₁) * t := by ring
        rw [this, div_div, neg_mul, neg_mul]
      rw [heq]
      exact div_pos (exp_sub_div_sub_pos h₁₂ ht) ht
    exact mul_pos (mul_pos hg₁ ht) hpos
  · exact Real.exp_pos _
  · exact absurd hji (by decide)
  · exact mul_pos (mul_pos (mul_pos hg₁ hg₂) (sq_pos_of_pos ht))
      (dividedDiff_triple_exp_pos hn₁₂ hn₁₃ hn₂₃)
  · have hpos : 0 < Lagrange.dividedDiff ![-(a₂ * t), -(a₃ * t)] Real.exp := by
      have heq : Lagrange.dividedDiff ![-(a₂ * t), -(a₃ * t)] Real.exp =
          ((Real.exp (-a₂ * t) - Real.exp (-a₃ * t)) / (a₃ - a₂)) / t := by
        rw [dividedDiff_pair_eq]
        have : -(a₂ * t) - -(a₃ * t) = (a₃ - a₂) * t := by ring
        rw [this, div_div, neg_mul, neg_mul]
      rw [heq]
      exact div_pos (exp_sub_div_sub_pos h₂₃ ht) ht
    exact mul_pos (mul_pos hg₂ ht) hpos
  · exact Real.exp_pos _

/-! ### 3. Element-wise discrete firing map -/

/-- Element-wise discrete firing map `X ↦ Q(X)` evaluated via divided differences of `Real.exp`,
with firing period `T = Φ (x 2)` and bolus impulse weight `lam = F (x 2)`. -/
noncomputable def firingMapCoord (a₁ a₂ a₃ g₁ g₂ : ℝ) (F Φ : ℝ → ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let T := Φ (x 2)
  let lam := F (x 2)
  ![Real.exp (-a₁ * T) * (x 0 + lam),
    Real.exp (-a₂ * T) * x 1 +
      g₁ * T * Lagrange.dividedDiff ![-a₁ * T, -a₂ * T] Real.exp * (x 0 + lam),
    Real.exp (-a₃ * T) * x 2 +
      g₂ * T *
        (g₁ * T * Lagrange.dividedDiff ![-a₁ * T, -a₂ * T, -a₃ * T] Real.exp * (x 0 + lam) +
          Lagrange.dividedDiff ![-a₂ * T, -a₃ * T] Real.exp * x 1)]

/-- Definitional expansion of `firingMapCoord`. -/
theorem firingMapCoord_def (a₁ a₂ a₃ g₁ g₂ : ℝ) (F Φ : ℝ → ℝ) (x : Fin 3 → ℝ) :
    firingMapCoord a₁ a₂ a₃ g₁ g₂ F Φ x =
      let T := Φ (x 2)
      let lam := F (x 2)
      ![Real.exp (-a₁ * T) * (x 0 + lam),
        Real.exp (-a₂ * T) * x 1 +
          g₁ * T * Lagrange.dividedDiff ![-a₁ * T, -a₂ * T] Real.exp * (x 0 + lam),
        Real.exp (-a₃ * T) * x 2 +
          g₂ * T *
            (g₁ * T * Lagrange.dividedDiff ![-a₁ * T, -a₂ * T, -a₃ * T] Real.exp *
                (x 0 + lam) +
              Lagrange.dividedDiff ![-a₂ * T, -a₃ * T] Real.exp * x 1)] :=
  rfl

/-- First coordinate of `firingMapCoord`. -/
@[simp, grind =]
theorem firingMapCoord_zero (a₁ a₂ a₃ g₁ g₂ : ℝ) (F Φ : ℝ → ℝ) (x : Fin 3 → ℝ) :
    firingMapCoord a₁ a₂ a₃ g₁ g₂ F Φ x 0 =
      Real.exp (-a₁ * Φ (x 2)) * (x 0 + F (x 2)) :=
  rfl

/-- Second coordinate of `firingMapCoord`. -/
@[simp, grind =]
theorem firingMapCoord_one (a₁ a₂ a₃ g₁ g₂ : ℝ) (F Φ : ℝ → ℝ) (x : Fin 3 → ℝ) :
    firingMapCoord a₁ a₂ a₃ g₁ g₂ F Φ x 1 =
      Real.exp (-a₂ * Φ (x 2)) * x 1 +
        g₁ * Φ (x 2) * Lagrange.dividedDiff ![-a₁ * Φ (x 2), -a₂ * Φ (x 2)] Real.exp *
          (x 0 + F (x 2)) :=
  rfl

/-- Third coordinate of `firingMapCoord`. -/
@[simp, grind =]
theorem firingMapCoord_two (a₁ a₂ a₃ g₁ g₂ : ℝ) (F Φ : ℝ → ℝ) (x : Fin 3 → ℝ) :
    firingMapCoord a₁ a₂ a₃ g₁ g₂ F Φ x 2 =
      Real.exp (-a₃ * Φ (x 2)) * x 2 +
        g₂ * Φ (x 2) *
          (g₁ * Φ (x 2) *
              Lagrange.dividedDiff ![-a₁ * Φ (x 2), -a₂ * Φ (x 2), -a₃ * Φ (x 2)] Real.exp *
              (x 0 + F (x 2)) +
            Lagrange.dividedDiff ![-a₂ * Φ (x 2), -a₃ * Φ (x 2)] Real.exp * x 1) :=
  rfl

/-- Unconditional matrix-exponential evaluation of the discrete firing map via
`wienerExpMatrix` for pairwise distinct decay rates `a₁, a₂, a₃`. -/
theorem exp_smul_wienerMatrix_mulVec_add_inputVec_eq_wienerExpMatrix
    (a₁ a₂ a₃ g₁ g₂ : ℝ) (F Φ : ℝ → ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃) (x : Fin 3 → ℝ) :
    NormedSpace.exp (Φ (linearOutput x) • wienerMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ
        (x + F (linearOutput x) • inputVec) =
      wienerExpMatrix a₁ a₂ a₃ g₁ g₂ (Φ (linearOutput x)) *ᵥ
        (x + F (linearOutput x) • inputVec) := by
  rw [exp_smul_wienerMatrix_eq a₁ a₂ a₃ g₁ g₂ h₁₂ h₁₃ h₂₃]

/-- Agreement between the matrix-exponential discrete map
`exp (Φ (linearOutput x) • A) *ᵥ (x + F (linearOutput x) • inputVec)` and the element-wise
divided-difference formula `firingMapCoord` whenever `a₁, a₂, a₃` are pairwise distinct and
`Φ (x 2) ≠ 0`. -/
theorem exp_smul_wienerMatrix_mulVec_add_inputVec_eq_firingMapCoord
    (a₁ a₂ a₃ g₁ g₂ : ℝ) (F Φ : ℝ → ℝ)
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    {x : Fin 3 → ℝ} (hΦ : Φ (x 2) ≠ 0) :
    NormedSpace.exp (Φ (linearOutput x) • wienerMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ
        (x + F (linearOutput x) • inputVec) =
      firingMapCoord a₁ a₂ a₃ g₁ g₂ F Φ x := by
  simp only [linearOutput_apply]
  rw [exp_smul_wienerMatrix_dividedDiff a₁ a₂ a₃ g₁ g₂ h₁₂ h₁₃ h₂₃ hΦ]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, inputVec_zero, inputVec_one,
      inputVec_two] <;>
    ring

/-- Strict positivity of every coordinate of `firingMapCoord` on the nonnegative orthant when
`0 < g₁`, `0 < g₂`, `0 < Φ (x 2)`, `0 < F (x 2)`, and `a₁, a₂, a₃` are pairwise distinct. -/
theorem firingMapCoord_pos (a₁ a₂ a₃ : ℝ) {g₁ g₂ : ℝ} (F Φ : ℝ → ℝ)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    {x : Fin 3 → ℝ} (hx : ∀ j, 0 ≤ x j) (hΦ : 0 < Φ (x 2)) (hF : 0 < F (x 2)) (i : Fin 3) :
    0 < firingMapCoord a₁ a₂ a₃ g₁ g₂ F Φ x i := by
  have hvec :
      NormedSpace.exp (Φ (linearOutput x) • wienerMatrix a₁ a₂ a₃ g₁ g₂) *ᵥ
          (x + F (linearOutput x) • inputVec) =
        firingMapCoord a₁ a₂ a₃ g₁ g₂ F Φ x :=
    exp_smul_wienerMatrix_mulVec_add_inputVec_eq_firingMapCoord
      a₁ a₂ a₃ g₁ g₂ F Φ h₁₂ h₁₃ h₂₃ hΦ.ne'
  rw [← hvec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [linearOutput_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    inputVec_zero, inputVec_one, inputVec_two, mul_one, mul_zero, add_zero]
  have hΦ' : 0 < Φ (x 2) := hΦ
  have h0 : 0 < x 0 + F (x 2) := add_pos_of_nonneg_of_pos (hx 0) hF
  have he0 : 0 < NormedSpace.exp (Φ (x 2) • wienerMatrix a₁ a₂ a₃ g₁ g₂) i 0 :=
    exp_smul_wienerMatrix_entry_pos a₁ a₂ a₃ hg₁ hg₂ hΦ' h₁₂ h₁₃ h₂₃ (Fin.zero_le i)
  have he1 : 0 ≤ NormedSpace.exp (Φ (x 2) • wienerMatrix a₁ a₂ a₃ g₁ g₂) i 1 :=
    isEntrywiseNonneg_exp_smul_wienerMatrix a₁ a₂ a₃ hg₁.le hg₂.le hΦ'.le i 1
  have he2 : 0 ≤ NormedSpace.exp (Φ (x 2) • wienerMatrix a₁ a₂ a₃ g₁ g₂) i 2 :=
    isEntrywiseNonneg_exp_smul_wienerMatrix a₁ a₂ a₃ hg₁.le hg₂.le hΦ'.le i 2
  have ht0 : 0 < NormedSpace.exp (Φ (x 2) • wienerMatrix a₁ a₂ a₃ g₁ g₂) i 0 * (x 0 + F (x 2)) :=
    mul_pos he0 h0
  have ht1 : 0 ≤ NormedSpace.exp (Φ (x 2) • wienerMatrix a₁ a₂ a₃ g₁ g₂) i 1 * x 1 :=
    mul_nonneg he1 (hx 1)
  have ht2 : 0 ≤ NormedSpace.exp (Φ (x 2) • wienerMatrix a₁ a₂ a₃ g₁ g₂) i 2 * x 2 :=
    mul_nonneg he2 (hx 2)
  linarith

end Papers.arxiv_2502_19878
