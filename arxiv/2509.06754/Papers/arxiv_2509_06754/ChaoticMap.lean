module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiqi Tang, "Image Encryption Scheme Based
   on Hyper-Chaotic Map and Self-Adaptive Diffusion", arXiv:2509.06754,
   https://arxiv.org/abs/2509.06754. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06754.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Rastrigin, Ackley, 2D-RA Chaotic Map, Jacobian, and Chaos Indicators

Formalization of Section 2 of Yiqi Tang, *"Image Encryption Scheme Based on Hyper-Chaotic Map and
Self-Adaptive Diffusion"* (`arXiv:2509.06754`), proved under standard Lean axioms.

## Main results

- `rastrigin_fin2`, `rastrigin_nonneg`, `rastrigin_eq_zero_iff`: consistency of Eqs. (1)–(2) and
  non-negativity with unique global minimum at `0`.
- `ackley_fin2`, `ackley_nonneg`, `ackley_eq_zero_iff`: consistency of Eqs. (3)–(4) and
  non-negativity with unique global minimum at `0`.
- `raMap_mem_Ico`, `raSequence_nonneg`, `raSequence_lt_one`: invariance of the 2D-RA map in
  `[0, 1) × [0, 1)` and `[0, 1)` bounds for the interleaved chaotic sequence (`main.tex`, Eq. (5)).
- `raJacobian`, `hasFDerivAt_raUnwrapped`, `hasFDerivAt_raMap`,
  `not_differentiableAt_raUnwrappedX_origin`: exact Fréchet derivative / Jacobian matrix of the
  2D-RA map away from the origin (and away from integer mod-1 jumps), conical cusp
  non-differentiability at `(0, 0)`, and quantitative expansion bounds at `(1/2, 1/2)` and
  `(1/4, 1/4)` (`main.tex`, Eqs. (6)–(7)).
- `lyapunovApprox_pos`, `test01MSD_nonneg`, `correlationIntegralPaper_le_two`,
  `correlationIntegralPaper_eq_two_mul_unordered`, `kolmogorovEntropyApprox_eq`: formal properties
  of the chaos indicators in Section 2.2 (`main.tex`, Eqs. (8)–(16)).
-/

public section

namespace Papers.arxiv_2509_06754

/-! ### 1. Rastrigin and Ackley Benchmark Functions (Section 2.1.1, Eqs. (1)–(4)) -/

/-- The 2D Rastrigin formula (Eq. (2)) agrees with the general `n`-D formula (Eq. (1)) at `n = 2`.
-/
theorem rastrigin_fin2 (A x y : ℝ) : rastrigin A ![x, y] = rastrigin2D A x y := by
  rw [rastrigin_eq, rastrigin2D_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The Rastrigin function is nonnegative for all `A ≥ 0`. -/
theorem rastrigin_nonneg {n : ℕ} {A : ℝ} (hA : 0 ≤ A) (x : Fin n → ℝ) : 0 ≤ rastrigin A x := by
  rw [rastrigin_eq]
  have hAn : A * (n : ℝ) = ∑ _i : Fin n, A := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  rw [hAn, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hcos : Real.cos (2 * Real.pi * x i) ≤ 1 := Real.cos_le_one _
  have h1 : 0 ≤ A * (1 - Real.cos (2 * Real.pi * x i)) := mul_nonneg hA (sub_nonneg.mpr hcos)
  have h2 : 0 ≤ (x i) ^ 2 := sq_nonneg (x i)
  linarith

/-- The Rastrigin function vanishes at the origin. -/
theorem rastrigin_zero {n : ℕ} (A : ℝ) : rastrigin A (0 : Fin n → ℝ) = 0 := by
  rw [rastrigin_eq]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.cos_zero, mul_one, zero_sub, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For `A ≥ 0`, the origin is the unique global minimizer of the Rastrigin function. -/
theorem rastrigin_eq_zero_iff {n : ℕ} {A : ℝ} (hA : 0 ≤ A) (x : Fin n → ℝ) :
    rastrigin A x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    rw [rastrigin_eq] at hx
    have hAn : A * (n : ℝ) = ∑ _i : Fin n, A := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    rw [hAn, ← Finset.sum_add_distrib] at hx
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ A + ((x i) ^ 2 - A * Real.cos (2 * Real.pi * x i)) := by
      intro i _
      have hcos : Real.cos (2 * Real.pi * x i) ≤ 1 := Real.cos_le_one _
      have h1 : 0 ≤ A * (1 - Real.cos (2 * Real.pi * x i)) := mul_nonneg hA (sub_nonneg.mpr hcos)
      have h2 : 0 ≤ (x i) ^ 2 := sq_nonneg (x i)
      linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hx
    funext i
    have hi := hall i (Finset.mem_univ i)
    have hcos : Real.cos (2 * Real.pi * x i) ≤ 1 := Real.cos_le_one _
    have h1 : 0 ≤ A * (1 - Real.cos (2 * Real.pi * x i)) := mul_nonneg hA (sub_nonneg.mpr hcos)
    have hsq : (x i) ^ 2 = 0 := by nlinarith [sq_nonneg (x i)]
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl
    exact rastrigin_zero A

/-- The 2D Rastrigin function is nonnegative for `A ≥ 0`. -/
theorem rastrigin2D_nonneg {A : ℝ} (hA : 0 ≤ A) (x y : ℝ) : 0 ≤ rastrigin2D A x y := by
  rw [← rastrigin_fin2]
  exact rastrigin_nonneg hA ![x, y]

/-- The 2D Rastrigin function vanishes at `(0, 0)`. -/
theorem rastrigin2D_zero (A : ℝ) : rastrigin2D A 0 0 = 0 := by
  rw [rastrigin2D_eq]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.cos_zero,
    mul_one]
  ring

/-- The 2D Rastrigin function is even in its first argument. -/
theorem rastrigin2D_neg_left (A x y : ℝ) : rastrigin2D A (-x) y = rastrigin2D A x y := by
  rw [rastrigin2D_eq, rastrigin2D_eq, neg_sq, mul_neg, Real.cos_neg]

/-- The 2D Rastrigin function is symmetric in `(x, y)`. -/
theorem rastrigin2D_swap (A x y : ℝ) : rastrigin2D A y x = rastrigin2D A x y := by
  rw [rastrigin2D_eq, rastrigin2D_eq]
  ring

/-- The 2D Ackley formula (Eq. (4)) agrees with the general `n`-D formula (Eq. (3)) at `n = 2`. -/
theorem ackley_fin2 (x y : ℝ) : ackley ![x, y] = ackley2D x y := by
  rw [ackley_eq, ackley2D_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf

/-- The Ackley function is nonnegative in every positive dimension `n ≥ 1`. -/
theorem ackley_nonneg {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : 0 ≤ ackley x := by
  rw [ackley_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : -(1 / 5 : ℝ) * Real.sqrt ((∑ i : Fin n, (x i) ^ 2) / (n : ℝ)) ≤ 0 := by
    have hsqrt : 0 ≤ Real.sqrt ((∑ i : Fin n, (x i) ^ 2) / (n : ℝ)) := Real.sqrt_nonneg _
    linarith
  have hexp1 : Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((∑ i : Fin n, (x i) ^ 2) / (n : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr h1
  have hcos_sum : ∑ i : Fin n, Real.cos (2 * Real.pi * x i) ≤ (n : ℝ) := by
    calc ∑ i : Fin n, Real.cos (2 * Real.pi * x i)
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ Real.cos_le_one _
      _ = (n : ℝ) := by simp
  have hcos_avg : (∑ i : Fin n, Real.cos (2 * Real.pi * x i)) / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr hcos_sum
  have hexp2 : Real.exp ((∑ i : Fin n, Real.cos (2 * Real.pi * x i)) / (n : ℝ)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr hcos_avg
  linarith

/-- The Ackley function vanishes at the origin for every `n ≥ 1`. -/
theorem ackley_zero {n : ℕ} (hn : 0 < n) : ackley (0 : Fin n → ℝ) = 0 := by
  rw [ackley_eq]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_div, Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one,
    Real.cos_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    div_self hn_ne]
  ring

/-- For every `n ≥ 1`, the origin is the unique global minimizer of the Ackley function. -/
theorem ackley_eq_zero_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ackley x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    rw [ackley_eq] at hx
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqrt_nonneg : 0 ≤ Real.sqrt ((∑ i : Fin n, (x i) ^ 2) / (n : ℝ)) := Real.sqrt_nonneg _
    have hexp1 : Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((∑ i : Fin n, (x i) ^ 2) / (n : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hcos_sum : ∑ i : Fin n, Real.cos (2 * Real.pi * x i) ≤ (n : ℝ) := by
      calc ∑ i : Fin n, Real.cos (2 * Real.pi * x i)
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ Real.cos_le_one _
        _ = (n : ℝ) := by simp
    have hexp2 : Real.exp ((∑ i : Fin n, Real.cos (2 * Real.pi * x i)) / (n : ℝ)) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr ((div_le_one hn_pos).mpr hcos_sum)
    have hexp1_eq : Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((∑ i : Fin n, (x i) ^ 2) / (n : ℝ))) = 1 :=
      by linarith
    have harg : -(1 / 5 : ℝ) * Real.sqrt ((∑ i : Fin n, (x i) ^ 2) / (n : ℝ)) = 0 :=
      Real.exp_injective (hexp1_eq.trans Real.exp_zero.symm)
    have hsqrt_eq : Real.sqrt ((∑ i : Fin n, (x i) ^ 2) / (n : ℝ)) = 0 := by linarith
    have hsum_nonneg : 0 ≤ (∑ i : Fin n, (x i) ^ 2) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hn_pos.le
    have hdiv_zero : (∑ i : Fin n, (x i) ^ 2) / (n : ℝ) = 0 :=
      (Real.sqrt_eq_zero hsum_nonneg).mp hsqrt_eq
    have hsum_zero : ∑ i : Fin n, (x i) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hdiv_zero).resolve_right (ne_of_gt hn_pos)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (x i)).mp hsum_zero
    funext i
    exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
  · rintro rfl
    exact ackley_zero hn

/-- The 2D Ackley function is nonnegative. -/
theorem ackley2D_nonneg (x y : ℝ) : 0 ≤ ackley2D x y := by
  rw [← ackley_fin2]
  exact ackley_nonneg (by norm_num) ![x, y]

/-- The 2D Ackley function vanishes at `(0, 0)`. -/
theorem ackley2D_zero : ackley2D 0 0 = 0 := by
  rw [ackley2D_eq]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
    Real.sqrt_zero, Real.exp_zero, mul_one, Real.cos_zero]
  ring_nf

/-- The 2D Ackley function is even in its first argument. -/
theorem ackley2D_neg_left (x y : ℝ) : ackley2D (-x) y = ackley2D x y := by
  rw [ackley2D_eq, ackley2D_eq, neg_sq, mul_neg, Real.cos_neg]

/-- The 2D Ackley function is symmetric in `(x, y)`. -/
theorem ackley2D_swap (x y : ℝ) : ackley2D y x = ackley2D x y := by
  rw [ackley2D_eq, ackley2D_eq, add_comm (y ^ 2), add_comm (Real.cos (2 * Real.pi * y))]

/-! ### 2. 2D-RA Map Domain Invariance and Symmetries (Section 2.1.2, Eq. (5)) -/

/-- Every output of the 2D-RA map lies in `[0, 1) × [0, 1)`. -/
theorem raMap_mem_Ico (α β : ℕ) (bias : ℝ) (pt : ℝ × ℝ) :
    (raMap α β bias pt).1 ∈ Set.Ico (0 : ℝ) 1 ∧ (raMap α β bias pt).2 ∈ Set.Ico (0 : ℝ) 1 := by
  rw [Set.mem_Ico, Set.mem_Ico, raMap_fst, raMap_snd]
  exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩

/-- Every positive iterate of the 2D-RA orbit lies in `[0, 1) × [0, 1)`. -/
theorem raOrbit_mem_Ico (α β : ℕ) (bias x₀ y₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (raOrbit α β bias x₀ y₀ n).1 ∈ Set.Ico (0 : ℝ) 1 ∧
      (raOrbit α β bias x₀ y₀ n).2 ∈ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [raOrbit_succ]
  exact raMap_mem_Ico α β bias _

/-- Every entry of the interleaved 2D-RA chaotic sequence is nonnegative. -/
theorem raSequence_nonneg (α β : ℕ) (bias x₀ y₀ : ℝ) (k : ℕ) :
    0 ≤ raSequence α β bias x₀ y₀ k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, raSequence_even]
    exact (raOrbit_mem_Ico α β bias x₀ y₀ (Nat.succ_pos m)).1.1
  · rw [raSequence_odd]
    exact (raOrbit_mem_Ico α β bias x₀ y₀ (Nat.succ_pos m)).2.1

/-- Every entry of the interleaved 2D-RA chaotic sequence is strictly less than `1`. -/
theorem raSequence_lt_one (α β : ℕ) (bias x₀ y₀ : ℝ) (k : ℕ) :
    raSequence α β bias x₀ y₀ k < 1 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, raSequence_even]
    exact (raOrbit_mem_Ico α β bias x₀ y₀ (Nat.succ_pos m)).1.2
  · rw [raSequence_odd]
    exact (raOrbit_mem_Ico α β bias x₀ y₀ (Nat.succ_pos m)).2.2

/-- The unwrapped first coordinate of 2D-RA is even in `x`. -/
theorem raUnwrappedX_neg_left (α β : ℕ) (bias x y : ℝ) :
    raUnwrappedX α β bias (-x) y = raUnwrappedX α β bias x y := by
  rw [raUnwrappedX_eq, raUnwrappedX_eq, neg_sq, mul_neg, Real.cos_neg]

/-- The unwrapped first coordinate of 2D-RA is even in `y`. -/
theorem raUnwrappedX_neg_right (α β : ℕ) (bias x y : ℝ) :
    raUnwrappedX α β bias x (-y) = raUnwrappedX α β bias x y := by
  rw [raUnwrappedX_eq, raUnwrappedX_eq, neg_sq]

/-- The unwrapped second coordinate of 2D-RA is even in `x`. -/
theorem raUnwrappedY_neg_left (α β : ℕ) (bias x y : ℝ) :
    raUnwrappedY α β bias (-x) y = raUnwrappedY α β bias x y := by
  rw [raUnwrappedY_eq, raUnwrappedY_eq, mul_neg, Real.cos_neg]

/-- The unwrapped second coordinate of 2D-RA is even in `y`. -/
theorem raUnwrappedY_neg_right (α β : ℕ) (bias x y : ℝ) :
    raUnwrappedY α β bias x (-y) = raUnwrappedY α β bias x y := by
  rw [raUnwrappedY_eq, raUnwrappedY_eq, neg_sq, mul_neg, Real.cos_neg]

/-! ### 3. Explicit Jacobian Matrix and Differentiability (Section 2.2.3, Eqs. (6)–(7)) -/

/-- `(0, 0)` entry `∂F₁/∂x` of the 2D-RA Jacobian matrix (`main.tex`, Eq. (7)). -/
noncomputable def raJac00 (α β : ℕ) (bias x y : ℝ) : ℝ :=
  2 * x + ((β : ℝ) + bias) * (2 * Real.pi * Real.sin (2 * Real.pi * x)) +
    ((α : ℝ) + bias) *
      Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2)) *
      ((1 / 10 : ℝ) * x / Real.sqrt ((1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2))

/-- `(0, 1)` entry `∂F₁/∂y` of the 2D-RA Jacobian matrix (`main.tex`, Eq. (7)). -/
noncomputable def raJac01 (α : ℕ) (bias x y : ℝ) : ℝ :=
  ((α : ℝ) + bias) *
    Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2)) *
    ((1 / 10 : ℝ) * y / Real.sqrt ((1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2))

/-- `(1, 0)` entry `∂F₂/∂x` of the 2D-RA Jacobian matrix (`main.tex`, Eq. (7)). -/
noncomputable def raJac10 (α : ℕ) (bias x y : ℝ) : ℝ :=
  ((α : ℝ) + bias) *
    Real.exp ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * x) +
      (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y)) *
    (Real.pi * Real.sin (2 * Real.pi * x))

/-- `(1, 1)` entry `∂F₂/∂y` of the 2D-RA Jacobian matrix (`main.tex`, Eq. (7)). -/
noncomputable def raJac11 (α β : ℕ) (bias x y : ℝ) : ℝ :=
  2 * y + ((β : ℝ) + bias) * (2 * Real.pi * Real.sin (2 * Real.pi * y)) +
    ((α : ℝ) + bias) *
      Real.exp ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * x) +
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y)) *
      (Real.pi * Real.sin (2 * Real.pi * y))

/-- The `2 × 2` Jacobian matrix `J(x, y)` of the 2D-RA map (`main.tex`, Eq. (7)). -/
noncomputable def raJacobian (α β : ℕ) (bias x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => raJac00 α β bias x y
    | 0, 1 => raJac01 α bias x y
    | 1, 0 => raJac10 α bias x y
    | 1, 1 => raJac11 α β bias x y

/-- Continuous linear map on `ℝ × ℝ` induced by a `2 × 2` Jacobian matrix. -/
noncomputable def mat2CLM (J : Matrix (Fin 2) (Fin 2) ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (J 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (J 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + J 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma half_sum_sq_pos {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) :
    0 < (1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2 := by
  rcases not_and_or.mp (fun h ↦ hxy (Prod.ext h.1 h.2)) with hx | hy
  · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    nlinarith [sq_nonneg y]
  · have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    nlinarith [sq_nonneg x]

private lemma hasFDerivAt_raUnwrappedX (α β : ℕ) (bias : ℝ) {pt : ℝ × ℝ}
    (hpt : pt ≠ (0, 0)) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ raUnwrappedX α β bias p.1 p.2)
      (raJac00 α β bias pt.1 pt.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        raJac01 α bias pt.1 pt.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) pt := by
  rcases pt with ⟨x, y⟩
  have hfun : (fun p : ℝ × ℝ ↦ raUnwrappedX α β bias p.1 p.2) =
      fun p : ℝ × ℝ ↦
        p.1 ^ 2 - ((β : ℝ) + bias) * Real.cos (2 * Real.pi * p.1) -
          ((α : ℝ) + bias) *
            Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2)) :=
    funext fun p ↦ raUnwrappedX_eq α β bias p.1 p.2
  rw [hfun]
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
    hasFDerivAt_snd
  have hx2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2)
      ((2 * x) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) := by
    simpa [pow_one] using hfst.pow 2
  have hy2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2)
      ((2 * y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    simpa [pow_one] using hsnd.pow 2
  have hcos : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cos (2 * Real.pi * p.1))
      ((-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) := by
    have hlin : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * Real.pi * p.1)
        ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) := hfst.const_mul (2 * Real.pi)
    have h1 := hlin.cos
    convert h1 using 1
    rw [smul_smul, neg_mul]
  have hrad_inner : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2)
      (x • ContinuousLinearMap.fst ℝ ℝ ℝ + y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    have h1 := hx2.const_mul (1 / 2 : ℝ)
    have h2 := hy2.const_mul (1 / 2 : ℝ)
    have hadd : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2) _
        (x, y) := h1.add h2
    convert hadd using 1
    refine ContinuousLinearMap.ext fun d ↦ ?_
    rcases d with ⟨dx, dy⟩
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      add_apply, smul_apply]
    ring
  have hpos : (1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2 ≠ 0 := ne_of_gt (half_sum_sq_pos hpt)
  have hsqrt : HasFDerivAt
      (fun p : ℝ × ℝ ↦ Real.sqrt ((1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2))
      ((1 / (2 * Real.sqrt ((1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2))) •
        (x • ContinuousLinearMap.fst ℝ ℝ ℝ + y • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, y) :=
    hrad_inner.sqrt hpos
  have hexp : HasFDerivAt
      (fun p : ℝ × ℝ ↦ Real.exp
        (-(1 / 5 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2)))
      (Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2)) •
        ((-(1 / 5 : ℝ)) •
          ((1 / (2 * Real.sqrt ((1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2))) •
            (x • ContinuousLinearMap.fst ℝ ℝ ℝ + y • ContinuousLinearMap.snd ℝ ℝ ℝ)))) (x, y) :=
    (hsqrt.const_mul (-(1 / 5 : ℝ))).exp
  have hcomb : HasFDerivAt
      (fun p : ℝ × ℝ ↦
        p.1 ^ 2 - ((β : ℝ) + bias) * Real.cos (2 * Real.pi * p.1) -
          ((α : ℝ) + bias) *
            Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2)))
      _ (x, y) :=
    (hx2.sub (hcos.const_mul ((β : ℝ) + bias))).sub (hexp.const_mul ((α : ℝ) + bias))
  convert hcomb using 1
  refine ContinuousLinearMap.ext fun d ↦ ?_
  rcases d with ⟨dx, dy⟩
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    add_apply, sub_apply, smul_apply, raJac00, raJac01]
  have hr_ne : Real.sqrt ((1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * y ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (half_sum_sq_pos hpt))
  field_simp [hr_ne]
  ring

private lemma hasFDerivAt_raUnwrappedY (α β : ℕ) (bias : ℝ) (pt : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ raUnwrappedY α β bias p.1 p.2)
      (raJac10 α bias pt.1 pt.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        raJac11 α β bias pt.1 pt.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) pt := by
  rcases pt with ⟨x, y⟩
  have hfun : (fun p : ℝ × ℝ ↦ raUnwrappedY α β bias p.1 p.2) =
      fun p : ℝ × ℝ ↦
        p.2 ^ 2 - ((β : ℝ) + bias) * Real.cos (2 * Real.pi * p.2) -
          ((α : ℝ) + bias) *
            Real.exp ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * p.1) +
              (1 / 2 : ℝ) * Real.cos (2 * Real.pi * p.2)) + Real.exp 1 :=
    funext fun p ↦ raUnwrappedY_eq α β bias p.1 p.2
  rw [hfun]
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
    hasFDerivAt_snd
  have hy2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2)
      ((2 * y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    simpa [pow_one] using hsnd.pow 2
  have hcosX : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cos (2 * Real.pi * p.1))
      ((-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) := by
    have h1 := (hfst.const_mul (2 * Real.pi)).cos
    convert h1 using 1
    rw [smul_smul, neg_mul]
  have hcosY : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cos (2 * Real.pi * p.2))
      ((-Real.sin (2 * Real.pi * y) * (2 * Real.pi)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    have h1 := (hsnd.const_mul (2 * Real.pi)).cos
    convert h1 using 1
    rw [smul_smul, neg_mul]
  have hsum := (hcosX.const_mul (1 / 2 : ℝ)).add (hcosY.const_mul (1 / 2 : ℝ))
  have hexp := hsum.exp
  have hcomb : HasFDerivAt
      (fun p : ℝ × ℝ ↦
        p.2 ^ 2 - ((β : ℝ) + bias) * Real.cos (2 * Real.pi * p.2) -
          ((α : ℝ) + bias) *
            Real.exp ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * p.1) +
              (1 / 2 : ℝ) * Real.cos (2 * Real.pi * p.2)) + Real.exp 1)
      _ (x, y) :=
    ((hy2.sub (hcosY.const_mul ((β : ℝ) + bias))).sub
      (hexp.const_mul ((α : ℝ) + bias))).add_const (Real.exp 1)
  convert hcomb using 1
  refine ContinuousLinearMap.ext fun d ↦ ?_
  rcases d with ⟨dx, dy⟩
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    add_apply, sub_apply, smul_apply, Pi.add_apply, raJac10, raJac11]
  ring

/-- The unwrapped 2D-RA map is Fréchet differentiable at every nonzero point `(x, y) ≠ (0, 0)`,
with Fréchet derivative given by the explicit Jacobian matrix `raJacobian` (`main.tex`, Eq. (7)).
-/
theorem hasFDerivAt_raUnwrapped (α β : ℕ) (bias : ℝ) {pt : ℝ × ℝ} (hpt : pt ≠ (0, 0)) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (raUnwrappedX α β bias p.1 p.2, raUnwrappedY α β bias p.1 p.2))
      (mat2CLM (raJacobian α β bias pt.1 pt.2)) pt := by
  exact (hasFDerivAt_raUnwrappedX α β bias hpt).prodMk (hasFDerivAt_raUnwrappedY α β bias pt)

private lemma hasFDerivAt_intFract_comp {f : (ℝ × ℝ) → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ} {pt : ℝ × ℝ}
    (hf : HasFDerivAt f L pt) (hu : f pt ∉ Set.range (Int.cast : ℤ → ℝ)) :
    HasFDerivAt (fun p ↦ Int.fract (f p)) L pt := by
  have hlt : (⌊f pt⌋ : ℝ) < f pt :=
    lt_of_le_of_ne (Int.floor_le (f pt)) fun heq ↦ hu ⟨⌊f pt⌋, heq⟩
  have hgt : f pt < (⌊f pt⌋ : ℝ) + 1 := Int.lt_floor_add_one (f pt)
  have hmem : Set.Ioo ((⌊f pt⌋ : ℝ)) ((⌊f pt⌋ : ℝ) + 1) ∈ nhds (f pt) := Ioo_mem_nhds hlt hgt
  have hev : (fun p ↦ Int.fract (f p)) =ᶠ[nhds pt] fun p ↦ f p - (⌊f pt⌋ : ℝ) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds hmem] with p hp
    have hfl : ⌊f p⌋ = ⌊f pt⌋ := Int.floor_eq_iff.mpr ⟨hp.1.le, hp.2⟩
    rw [Int.fract, hfl]
  exact (hf.sub_const (⌊f pt⌋ : ℝ)).congr_of_eventuallyEq hev

/-- Away from `(0, 0)` and away from integer jumps of `mod 1`, the wrapped 2D-RA map `raMap` is
Fréchet differentiable with the same Jacobian matrix `raJacobian` (`main.tex`, Eqs. (5)–(7)). -/
theorem hasFDerivAt_raMap (α β : ℕ) (bias : ℝ) {pt : ℝ × ℝ} (hpt : pt ≠ (0, 0))
    (hx : raUnwrappedX α β bias pt.1 pt.2 ∉ Set.range (Int.cast : ℤ → ℝ))
    (hy : raUnwrappedY α β bias pt.1 pt.2 ∉ Set.range (Int.cast : ℤ → ℝ)) :
    HasFDerivAt (raMap α β bias) (mat2CLM (raJacobian α β bias pt.1 pt.2)) pt := by
  have hfun : raMap α β bias =
      fun p : ℝ × ℝ ↦
        (Int.fract (raUnwrappedX α β bias p.1 p.2), Int.fract (raUnwrappedY α β bias p.1 p.2)) :=
    funext fun p ↦ Prod.ext (raMap_fst α β bias p) (raMap_snd α β bias p)
  rw [hfun]
  have hX := hasFDerivAt_intFract_comp (hasFDerivAt_raUnwrappedX α β bias hpt) hx
  have hY := hasFDerivAt_intFract_comp (hasFDerivAt_raUnwrappedY α β bias pt) hy
  exact hX.prodMk hY

/-- When `α + bias ≠ 0`, the unwrapped first coordinate `x ↦ raUnwrappedX α β bias x 0` is not
differentiable at the origin `x = 0` due to the conical cusp of `√(0.5 x^2) = |x| / √2`. -/
theorem not_differentiableAt_raUnwrappedX_origin (α β : ℕ) (bias : ℝ)
    (hc : (α : ℝ) + bias ≠ 0) :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ raUnwrappedX α β bias x 0) 0 := by
  intro hdiff
  have hEven : (fun x : ℝ ↦ raUnwrappedX α β bias (-x) 0) =
      fun x : ℝ ↦ raUnwrappedX α β bias x 0 :=
    funext fun x ↦ raUnwrappedX_neg_left α β bias x 0
  have hd : HasDerivAt (fun x : ℝ ↦ raUnwrappedX α β bias x 0)
      (deriv (fun x : ℝ ↦ raUnwrappedX α β bias x 0) 0) 0 := hdiff.hasDerivAt
  have hd0 : HasDerivAt (fun x : ℝ ↦ raUnwrappedX α β bias x 0)
      (deriv (fun x : ℝ ↦ raUnwrappedX α β bias x 0) 0) (-0) := by
    simpa only [neg_zero] using hd
  have hd_neg : HasDerivAt (fun x : ℝ ↦ raUnwrappedX α β bias (-x) 0)
      (-deriv (fun x : ℝ ↦ raUnwrappedX α β bias x 0) 0) 0 := by
    have h1 := hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa only [Function.comp_def, mul_neg_one] using h1
  rw [hEven] at hd_neg
  have hzero : deriv (fun x : ℝ ↦ raUnwrappedX α β bias x 0) 0 = 0 := by
    have heq := hd.unique hd_neg
    linarith
  have hg : HasDerivAt
      (fun x : ℝ ↦ x ^ 2 - ((β : ℝ) + bias) * Real.cos (2 * Real.pi * x) -
        ((α : ℝ) + bias) * Real.exp (-(1 / 5 : ℝ) * (Real.sqrt (1 / 2 : ℝ) * x)))
      (((α : ℝ) + bias) * ((1 / 5 : ℝ) * Real.sqrt (1 / 2 : ℝ))) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    have h2 : HasDerivAt (fun x : ℝ ↦ ((β : ℝ) + bias) * Real.cos (2 * Real.pi * x)) 0 0 := by
      have hc0 : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) 0 0 := by
        have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
        have hcomp := (Real.hasDerivAt_cos (2 * Real.pi * 0)).comp 0 hlin
        have hcomp' : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * Real.pi * x))
            (-Real.sin (2 * Real.pi * 0) * (2 * Real.pi)) 0 := hcomp
        convert hcomp' using 1
        simp only [mul_zero, Real.sin_zero, neg_zero, zero_mul]
      simpa using hc0.const_mul ((β : ℝ) + bias)
    have h3 : HasDerivAt
        (fun x : ℝ ↦ ((α : ℝ) + bias) *
          Real.exp (-(1 / 5 : ℝ) * (Real.sqrt (1 / 2 : ℝ) * x)))
        (((α : ℝ) + bias) * (-(1 / 5 : ℝ) * Real.sqrt (1 / 2 : ℝ))) 0 := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -(1 / 5 : ℝ) * (Real.sqrt (1 / 2 : ℝ) * x))
          (-(1 / 5 : ℝ) * Real.sqrt (1 / 2 : ℝ)) 0 := by
        simpa [mul_assoc] using
          ((hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt (1 / 2 : ℝ))).const_mul (-(1 / 5 : ℝ))
      have hexp := (Real.hasDerivAt_exp _).comp 0 hlin
      have hconst := hexp.const_mul ((α : ℝ) + bias)
      have hconst' : HasDerivAt
          (fun x : ℝ ↦ ((α : ℝ) + bias) *
            Real.exp (-(1 / 5 : ℝ) * (Real.sqrt (1 / 2 : ℝ) * x)))
          (((α : ℝ) + bias) * (Real.exp (-(1 / 5 : ℝ) * (Real.sqrt (1 / 2 : ℝ) * 0)) *
            (-(1 / 5 : ℝ) * Real.sqrt (1 / 2 : ℝ)))) 0 := hconst
      convert hconst' using 1
      simp only [mul_zero, Real.exp_zero, one_mul]
    have hsub := (h1.sub h2).sub h3
    convert hsub using 1
    ring
  have hagree : (fun x : ℝ ↦ raUnwrappedX α β bias x 0) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun x : ℝ ↦ x ^ 2 - ((β : ℝ) + bias) * Real.cos (2 * Real.pi * x) -
        ((α : ℝ) + bias) * Real.exp (-(1 / 5 : ℝ) * (Real.sqrt (1 / 2 : ℝ) * x)) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [raUnwrappedX_eq]
    have hsq : Real.sqrt ((1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * 0 ^ 2) =
        Real.sqrt (1 / 2 : ℝ) * x := by
      rw [zero_pow (by norm_num), mul_zero, add_zero, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq hx.le]
    rw [hsq]
  have hd_within : HasDerivWithinAt (fun x : ℝ ↦ raUnwrappedX α β bias x 0) 0 (Set.Ioi 0) 0 := by
    rw [hzero] at hd
    exact hd.hasDerivWithinAt
  have hg_within : HasDerivWithinAt (fun x : ℝ ↦ raUnwrappedX α β bias x 0)
      (((α : ℝ) + bias) * ((1 / 5 : ℝ) * Real.sqrt (1 / 2 : ℝ))) (Set.Ioi 0) 0 := by
    have h0 : raUnwrappedX α β bias 0 0 =
        0 ^ 2 - ((β : ℝ) + bias) * Real.cos (2 * Real.pi * 0) -
          ((α : ℝ) + bias) * Real.exp (-(1 / 5 : ℝ) * (Real.sqrt (1 / 2 : ℝ) * 0)) := by
      rw [raUnwrappedX_eq]
      simp
    exact hg.hasDerivWithinAt.congr_of_eventuallyEq hagree h0
  have huniq : UniqueDiffWithinAt ℝ (Set.Ioi (0 : ℝ)) 0 := uniqueDiffWithinAt_Ioi 0
  have hclm := huniq.eq hd_within.hasFDerivWithinAt hg_within.hasFDerivWithinAt
  have heq : (0 : ℝ) = ((α : ℝ) + bias) * ((1 / 5 : ℝ) * Real.sqrt (1 / 2 : ℝ)) := by
    have h1 := DFunLike.congr_fun hclm (1 : ℝ)
    simpa using h1
  have hpos_r : (0 : ℝ) < (1 / 5 : ℝ) * Real.sqrt (1 / 2 : ℝ) := by positivity
  exact hc ((mul_eq_zero.mp heq.symm).resolve_right (ne_of_gt hpos_r))

/-- Exact Jacobian diagonal entry `∂F₁/∂x` at `(1/2, 1/2)` (the paper's test point `x_init = 0.5,
y_init = 0.5`; `main.tex`, Figs. 1–7). -/
theorem raJacobian_half_00 (α β : ℕ) (bias : ℝ) :
    raJacobian α β bias (1 / 2) (1 / 2) 0 0 =
      1 + ((α : ℝ) + bias) * (1 / 10 : ℝ) * Real.exp (-(1 / 10 : ℝ)) := by
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2) = 1 / 2 := by
    have h1 : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      ring
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hsin : Real.sin (2 * Real.pi * (1 / 2 : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
  have hexp : -(1 / 5 : ℝ) * (1 / 2 : ℝ) = -(1 / 10 : ℝ) := by norm_num
  simp only [raJacobian, Matrix.of_apply, raJac00, hsq, hsin, hexp]
  ring

/-- Exact Jacobian entry `∂F₂/∂x` vanishes at `(1/2, 1/2)`, making `raJacobian` upper-triangular.
-/
theorem raJacobian_half_10 (α β : ℕ) (bias : ℝ) :
    raJacobian α β bias (1 / 2) (1 / 2) 1 0 = 0 := by
  have hsin : Real.sin (2 * Real.pi * (1 / 2 : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
  simp only [raJacobian, Matrix.of_apply, raJac10, hsin, mul_zero]

/-- Exact Jacobian entry `∂F₂/∂y` equals `1` at `(1/2, 1/2)`. -/
theorem raJacobian_half_11 (α β : ℕ) (bias : ℝ) :
    raJacobian α β bias (1 / 2) (1 / 2) 1 1 = 1 := by
  have hsin : Real.sin (2 * Real.pi * (1 / 2 : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
  simp only [raJacobian, Matrix.of_apply, raJac11, hsin]
  ring

/-- Quantitative first-step local expansion at `(1/2, 1/2)` with `bias = raBias = 10^8`:
the `x`-eigenvalue `∂F₁/∂x` exceeds `8 × 10^6` for every `α, β : ℕ`. -/
theorem raJacobian_half_00_gt (α β : ℕ) :
    (8 * 10 ^ 6 : ℝ) < raJacobian α β raBias (1 / 2) (1 / 2) 0 0 := by
  rw [raJacobian_half_00, raBias_eq]
  have hexp : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 10 : ℝ))
    linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) α]

/-- Quantitative hyper-chaotic expansion at `(1/4, 1/4)` with `bias = raBias = 10^8`:
the Jacobian trace exceeds `10^9` for all `α, β : ℕ`. -/
theorem raJacobian_quarter_trace_gt (α β : ℕ) :
    (10 ^ 9 : ℝ) < Matrix.trace (raJacobian α β raBias (1 / 4) (1 / 4)) := by
  have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hcos : Real.cos (2 * Real.pi * (1 / 4 : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2) = 1 / 4 := by
    have h1 : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      ring
    rw [h1, Real.sqrt_sq (by norm_num)]
  rw [Matrix.trace_fin_two]
  simp only [raJacobian, Matrix.of_apply, raJac00, raJac11, hsin, hcos, hsq, raBias_eq]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hexp_pos : 0 < Real.exp (-(1 / 5 : ℝ) * (1 / 4 : ℝ)) := Real.exp_pos _
  have hexp0 : Real.exp ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0) = 1 := by simp
  rw [hexp0]
  nlinarith [hpi, hexp_pos, Nat.cast_nonneg (α := ℝ) α, Nat.cast_nonneg (α := ℝ) β]

/-! ### 4. Chaos Performance Indicators (Section 2.2, Eqs. (8)–(16)) -/

/-- Finite-time Lyapunov exponent average `(1 / N) ∑_{k=0}^{N-1} ln |λ_k|` (`main.tex`, Eq. (8)).
-/
noncomputable def lyapunovApprox (eig : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ k : Fin N, Real.log |eig k.val|) / (N : ℝ)

/-- If every step eigenvalue magnitude strictly exceeds `1`, the finite-time Lyapunov exponent
average is strictly positive. -/
theorem lyapunovApprox_pos {eig : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    (heig : ∀ k < N, 1 < |eig k|) : 0 < lyapunovApprox eig N := by
  rw [lyapunovApprox]
  refine div_pos ?_ (Nat.cast_pos.mpr hN)
  refine Finset.sum_pos (fun k _ ↦ Real.log_pos (heig k.val k.isLt)) ?_
  exact ⟨⟨0, hN⟩, Finset.mem_univ _⟩

/-- Translation coordinate `c(n)` of the 0–1 test for chaos (`main.tex`, Eq. (11)). -/
noncomputable def test01C (series : ℕ → ℝ) (cParam : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => test01C series cParam n + series n * Real.cos (cParam * (n : ℝ))

/-- Translation coordinate `s(n)` of the 0–1 test for chaos (`main.tex`, Eq. (12)). -/
noncomputable def test01S (series : ℕ → ℝ) (cParam : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => test01S series cParam n + series n * Real.sin (cParam * (n : ℝ))

/-- Closed-form sum representation of `test01C`. -/
theorem test01C_eq_sum (series : ℕ → ℝ) (cParam : ℝ) (n : ℕ) :
    test01C series cParam n = ∑ j ∈ Finset.range n, series j * Real.cos (cParam * (j : ℝ)) := by
  induction n with
  | zero => simp [test01C]
  | succ n ih => rw [test01C, ih, Finset.sum_range_succ]

/-- Closed-form sum representation of `test01S`. -/
theorem test01S_eq_sum (series : ℕ → ℝ) (cParam : ℝ) (n : ℕ) :
    test01S series cParam n = ∑ j ∈ Finset.range n, series j * Real.sin (cParam * (j : ℝ)) := by
  induction n with
  | zero => simp [test01S]
  | succ n ih => rw [test01S, ih, Finset.sum_range_succ]

/-- Finite-sample mean square displacement `M_N(n)` of the 0–1 test (`main.tex`, Eq. (10)). -/
noncomputable def test01MSD (series : ℕ → ℝ) (cParam : ℝ) (N n : ℕ) : ℝ :=
  (∑ i : Fin N,
    ((test01C series cParam (i.val + n) - test01C series cParam i.val) ^ 2 +
      (test01S series cParam (i.val + n) - test01S series cParam i.val) ^ 2)) / (N : ℝ)

/-- Asymptotic growth rate ratio `K = ln M / ln n` of the 0–1 test (`main.tex`, Eq. (9)). -/
noncomputable def test01K (M : ℝ) (n : ℕ) : ℝ :=
  Real.log M / Real.log (n : ℝ)

/-- The finite-sample mean square displacement `M_N(n)` is always nonnegative. -/
theorem test01MSD_nonneg (series : ℕ → ℝ) (cParam : ℝ) (N n : ℕ) :
    0 ≤ test01MSD series cParam N n := by
  rw [test01MSD]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Nat.cast_nonneg N)

/-- At lag `n = 0`, the mean square displacement vanishes identically. -/
theorem test01MSD_zero_lag (series : ℕ → ℝ) (cParam : ℝ) (N : ℕ) :
    test01MSD series cParam N 0 = 0 := by
  simp [test01MSD]

/-- Heaviside step function `H(t)` (`0` for `t < 0`, `1` for `t ≥ 0`; `main.tex`, Eq. (14)). -/
noncomputable def heaviside (t : ℝ) : ℝ :=
  if t < 0 then 0 else 1

/-- The Heaviside step function is nonnegative. -/
theorem heaviside_nonneg (t : ℝ) : 0 ≤ heaviside t := by
  unfold heaviside
  split_ifs <;> norm_num

/-- The Heaviside step function is bounded above by `1`. -/
theorem heaviside_le_one (t : ℝ) : heaviside t ≤ 1 := by
  unfold heaviside
  split_ifs <;> norm_num

/-- The Heaviside step function is monotone. -/
theorem heaviside_mono : Monotone heaviside := by
  intro a b hab
  unfold heaviside
  split_ifs with h1 h2
  · exact le_rfl
  · norm_num
  · linarith
  · exact le_rfl

/-- Correlation integral formula as written in `main.tex`, Eq. (13):
`(2 / (N * (N - 1))) ∑_{i} ∑_{j ≠ i} H(R - |s_i - s_j|)`. -/
noncomputable def correlationIntegralPaper {N : ℕ} (s : Fin N → ℝ) (R : ℝ) : ℝ :=
  (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, heaviside (R - |s i - s j|)

/-- Standard unordered-pair correlation integral `(2 / (N * (N - 1))) ∑_{i < j} H(R - |s_i - s_j|)`.
-/
noncomputable def correlationIntegralUnordered {N : ℕ} (s : Fin N → ℝ) (R : ℝ) : ℝ :=
  (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), heaviside (R - |s i - s j|)

/-- The correlation integral in Eq. (13) is nonnegative for `N ≥ 2`. -/
theorem correlationIntegralPaper_nonneg {N : ℕ} (hN : 2 ≤ N) (s : Fin N → ℝ) (R : ℝ) :
    0 ≤ correlationIntegralPaper s R := by
  rw [correlationIntegralPaper]
  have hN1 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  exact mul_nonneg (div_nonneg (by norm_num) (mul_nonneg hN1.le hN2.le))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ heaviside_nonneg _)

/-- The correlation integral in Eq. (13) is monotone in the radius `R` for `N ≥ 2`. -/
theorem correlationIntegralPaper_mono {N : ℕ} (hN : 2 ≤ N) (s : Fin N → ℝ) :
    Monotone (correlationIntegralPaper s) := by
  intro R₁ R₂ hR
  rw [correlationIntegralPaper, correlationIntegralPaper]
  have hN1 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) (mul_nonneg hN1.le hN2.le))
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact heaviside_mono (by linarith)

/-- Because Eq. (13) sums over all ordered pairs `i ≠ j` while retaining the factor
`2 / (N * (N - 1))`, its value equals twice the unordered-pair correlation integral. -/
theorem correlationIntegralPaper_eq_two_mul_unordered {N : ℕ} (s : Fin N → ℝ) (R : ℝ) :
    correlationIntegralPaper s R = 2 * correlationIntegralUnordered s R := by
  rw [correlationIntegralPaper, correlationIntegralUnordered]
  suffices hsum :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, heaviside (R - |s i - s j|)) =
        2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
          heaviside (R - |s i - s j|) by
    rw [hsum]
    ring
  have hsplit : ∀ i : Fin N,
      (∑ j ∈ Finset.univ.erase i, heaviside (R - |s i - s j|)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), heaviside (R - |s i - s j|)) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i), heaviside (R - |s i - s j|)) := by
    intro i
    rw [← Finset.sum_union]
    · congr 1
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ⟨fun hne ↦ lt_or_gt_of_ne hne.symm, fun h ↦ h.elim ne_of_gt ne_of_lt⟩
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact lt_asymm hj1 hj2
  have hswap :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i),
          heaviside (R - |s i - s j|)) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
          heaviside (R - |s i - s j|) := by
    calc ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i),
            heaviside (R - |s i - s j|)
        = ∑ i : Fin N, ∑ j : Fin N, if j < i then heaviside (R - |s i - s j|) else 0 := by
          simp [Finset.sum_filter]
      _ = ∑ j : Fin N, ∑ i : Fin N, if j < i then heaviside (R - |s i - s j|) else 0 :=
          Finset.sum_comm
      _ = ∑ j : Fin N, ∑ i : Fin N, if j < i then heaviside (R - |s j - s i|) else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_sub_comm]
      _ = ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
            heaviside (R - |s i - s j|) := by
          simp [Finset.sum_filter]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, hswap, two_mul]

/-- The ordered-pair formula in Eq. (13) is bounded above by `2` for `N ≥ 2` (and reaches `2`
for large `R`, rather than `1`). -/
theorem correlationIntegralPaper_le_two {N : ℕ} (hN : 2 ≤ N) (s : Fin N → ℝ) (R : ℝ) :
    correlationIntegralPaper s R ≤ 2 := by
  rw [correlationIntegralPaper]
  have hN1 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hsum : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, heaviside (R - |s i - s j|)) ≤
      (N : ℝ) * ((N : ℝ) - 1) := by
    calc ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, heaviside (R - |s i - s j|)
        ≤ ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ heaviside_le_one _
      _ = (N : ℝ) * ((N : ℝ) - 1) := by
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  calc (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, heaviside (R - |s i - s j|)
      ≤ (2 / ((N : ℝ) * ((N : ℝ) - 1))) * ((N : ℝ) * ((N : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg (by norm_num) (mul_nonneg hN1.le hN2.le))
    _ = 2 := by field_simp [ne_of_gt hN1, ne_of_gt hN2]

/-- The ordered-pair formula in Eq. (13) evaluates to `2` whenever `R` dominates all pairwise
distances (`N ≥ 2`). -/
theorem correlationIntegralPaper_eq_two_of_diam_le {N : ℕ} (hN : 2 ≤ N) (s : Fin N → ℝ) {R : ℝ}
    (hR : ∀ i j : Fin N, |s i - s j| ≤ R) :
    correlationIntegralPaper s R = 2 := by
  rw [correlationIntegralPaper]
  have hN1 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have h1 : ∀ i j : Fin N, heaviside (R - |s i - s j|) = 1 := by
    intro i j
    have hge : 0 ≤ R - |s i - s j| := sub_nonneg.mpr (hR i j)
    simp [heaviside, not_lt.mpr hge]
  simp_rw [h1]
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ N),
    Nat.cast_one]
  field_simp [ne_of_gt hN1, ne_of_gt hN2]

/-- Information entropy `K_n = -∑ P_i ln P_i` in the Kolmogorov entropy definition (`main.tex`,
Eq. (16)). -/
noncomputable def kolmogorovBlockEntropy {n : ℕ} (P : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, P i * Real.log (P i)

/-- Finite-horizon Kolmogorov entropy average `(1 / N) ∑_{n=0}^{N-1} (K_{n+1} - K_n)` (`main.tex`,
Eq. (15)). -/
noncomputable def kolmogorovEntropyApprox (K : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range N, (K (n + 1) - K n)) / (N : ℝ)

/-- The finite-horizon Kolmogorov entropy average telescopes to `(K N - K 0) / N`. -/
theorem kolmogorovEntropyApprox_eq (K : ℕ → ℝ) (N : ℕ) :
    kolmogorovEntropyApprox K N = (K N - K 0) / (N : ℝ) := by
  rw [kolmogorovEntropyApprox, Finset.sum_range_sub]

end Papers.arxiv_2509_06754

end
