module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhen Qin, Zonglin Liu, Marcel van Gerven,
   "Control of Discrete-Time Linear Systems with Charge-Balanced Inputs", arXiv:2512.07506 (v1),
   https://arxiv.org/abs/2512.07506v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07506.Defs
public import Papers.arxiv_2512_07506.NonRepetitiveControllability
public import Papers.arxiv_2512_07506.RepetitiveControl
public import PaperLib.Optimization.Control.Controllability.Steering
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Separable.OfRootCount

/-!
# Numerical Examples and Remarks for Charge-Balanced Linear Control

This module formalizes Examples 1–4 and Remark 1 of
*Control of Discrete-Time Linear Systems with Charge-Balanced Inputs* (`arXiv:2512.07506v1`).

## Main declarations

- `ex1A`, `ex1B`, `ex1_isControllable`, `ex1_h2_isControllable`,
  `ex1_isChargeBalancedControllable` (Example 1): `2 × 2` rotation system
  with eigenvalues `e^{±2πi/3}`, controllable under charge-balanced inputs already at `h = 2`.
- `ex2_steering_h2_b10`, `ex2_steering_h4_b5`, `ex2_corollary3_h2_b10`, `ex2_corollary3_h4_b5`
  (Example 2): minimum-energy non-repetitive charge-balanced steering from `[-0.2, 0.2]ᵀ` to
  `[1, -0.6]ᵀ` in `N = 20` steps for both `(h = 2, b = 10)` and `(h = 4, b = 5)` via the
  closed-form Gramian inverse law and Corollary 3.
- `ex1_rem1_h3_isControllable` (Remark 1): at `h = 3`, `ex1A ^ 3 = I₂` has repeated eigenvalue `1`,
  yet `(ex1A ^ 3, S_3 Q_3)` remains controllable.
- `ex3A`, `ex3B`, `ex3_repetitive_controllable_and_steering`, `ex3_repetitive_min_energy`
  (Example 3): `2 × 2` full-actuation system steered from `[-0.2, 0.3]ᵀ` to `[1, -0.6]ᵀ` in
  `b = 10` repetitive blocks (`N = 20`) with unique minimum energy via Theorem 2 and Lemma 4.
- `ex4A`, `ex4B`, `ex4B_rank`, `ex4_repetitive_full_rank_and_controllable`,
  `ex4_repetitive_min_energy_steering` (Example 4): `4 × 4` underactuated system with
  `rank(B) = 2 < 4` (violating Theorem 2 (iii)) that is controllable under repetitive
  charge-balanced inputs for `h = 3` and `b = 5` and achieves unique minimum-energy steering in
  `N = 15` steps.

## Source correspondence

- `main.tex` (`arXiv:2512.07506v1`):
  - Example 1 (`Example 3.7`, `main.tex:323-354`), Example 2 (`Example 3.10`, `main.tex:388-390`),
    and Remark 1 (`Remark 3.11`, `main.tex:393-395`).
  - Example 3 (`Example 4.6`, `main.tex:503-515`) and Example 4 (`Example 4.7`, `main.tex:527-551`).
-/

namespace Papers.arxiv_2512_07506

open Matrix Polynomial

public section

section MatrixRankHelpers

private lemma isUnit_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  exact hdet

private lemma rank_eq_two_of_isUnit {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsUnit M) :
    M.rank = 2 := by
  rw [Matrix.rank_of_isUnit M hM, Fintype.card_fin]

private lemma rank_eq_two_of_cols {p : Type*} [Fintype p]
    (M : Matrix (Fin 2) p ℝ) (c₀ c₁ : p)
    (hdet : M 0 c₀ * M 1 c₁ - M 0 c₁ * M 1 c₀ ≠ 0) :
    M.rank = 2 := by
  let f : Fin 2 → p := fun j ↦ match (j : ℕ) with | 0 => c₀ | _ => c₁
  have hunit : IsUnit (M.submatrix id f) := isUnit_fin_two (by simpa [f] using hdet)
  have hle1 : 2 ≤ M.rank := by
    calc
      2 = (M.submatrix id f).rank := (rank_eq_two_of_isUnit hunit).symm
      _ ≤ M.rank := Matrix.rank_submatrix_le M id f
  have hle2 : M.rank ≤ 2 := by
    simpa using Matrix.rank_le_card_height M
  omega

private lemma posDef_controllabilityGramian_of_isControllable {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hctrl : Matrix.IsControllable A B)
    {b : ℕ} (hb : Fintype.card n ≤ b) :
    (Matrix.controllabilityGramian A B b).PosDef := by
  rw [Matrix.posDef_controllabilityGramian_iff,
    Matrix.reachableSubmoduleUpTo_eq_of_card_le hb,
    ← Matrix.reachableSubmoduleUpTo_card]
  exact Matrix.isControllable_iff_reachableSubmoduleUpTo_card.mp hctrl

end MatrixRankHelpers

section Example1AndRemark1

/-- System matrix `A` from Example 1 (`Example 3.7`, `main.tex:326-329`), representing a
counterclockwise rotation by `2π / 3`. -/
@[expose] noncomputable def ex1A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦
    match (i : ℕ), (j : ℕ) with
    | 0, 0 => -(1 / 2 : ℝ)
    | 0, 1 => -(Real.sqrt 3 / 2)
    | 1, 0 => Real.sqrt 3 / 2
    | _, _ => -(1 / 2 : ℝ)

/-- Defining equation for `ex1A`. -/
theorem ex1A_def :
    ex1A =
      Matrix.of fun (i j : Fin 2) ↦
        match (i : ℕ), (j : ℕ) with
        | 0, 0 => -(1 / 2 : ℝ)
        | 0, 1 => -(Real.sqrt 3 / 2)
        | 1, 0 => Real.sqrt 3 / 2
        | _, _ => -(1 / 2 : ℝ) := rfl

/-- Entrywise evaluation of `ex1A`. -/
@[simp]
lemma ex1A_apply (i j : Fin 2) :
    ex1A i j =
      match (i : ℕ), (j : ℕ) with
      | 0, 0 => -(1 / 2 : ℝ)
      | 0, 1 => -(Real.sqrt 3 / 2)
      | 1, 0 => Real.sqrt 3 / 2
      | _, _ => -(1 / 2 : ℝ) := rfl

/-- Input matrix `B = [1, 0]ᵀ` from Example 1 (`Example 3.7`, `main.tex:329-331`). -/
@[expose] def ex1B : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ match (i : ℕ) with | 0 => 1 | _ => 0

/-- Defining equation for `ex1B`. -/
theorem ex1B_def :
    ex1B =
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ match (i : ℕ) with | 0 => 1 | _ => 0 := rfl

/-- Entrywise evaluation of `ex1B`. -/
@[simp]
lemma ex1B_apply (i : Fin 2) (j : Fin 1) :
    ex1B i j = match (i : ℕ) with | 0 => 1 | _ => 0 := rfl

/-- Explicit formula for `ex1A ^ 2`. -/
theorem ex1A_sq :
    ex1A ^ 2 =
      Matrix.of fun (i j : Fin 2) ↦
        match (i : ℕ), (j : ℕ) with
        | 0, 0 => -(1 / 2 : ℝ)
        | 0, 1 => Real.sqrt 3 / 2
        | 1, 0 => -(Real.sqrt 3 / 2)
        | _, _ => -(1 / 2 : ℝ) := by
  rw [sq]
  ext i j
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ex1A] <;>
    ring_nf at * <;>
    nlinarith

/-- `ex1A ^ 3 = I₂` since the eigenvalues of `ex1A` are cube roots of unity (`main.tex:333`). -/
theorem ex1A_cube : ex1A ^ 3 = 1 := by
  have h3 : (3 : ℕ) = 2 + 1 := rfl
  rw [h3, pow_succ, ex1A_sq]
  ext i j
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ex1A] <;>
    ring_nf at * <;>
    nlinarith

/-- The pair `(ex1A, ex1B)` is controllable (`main.tex:333`). -/
theorem ex1_isControllable : Matrix.IsControllable ex1A ex1B := by
  rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
    Matrix.controllabilityRank_eq_rank]
  refine rank_eq_two_of_cols (Matrix.controllabilityMatrix ex1A ex1B) (0, 0) (1, 0) ?_
  simp [Matrix.controllabilityMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, ex1A, ex1B]

/-- Characteristic polynomial of `ex1A` over `ℂ` is `λ^2 + λ + 1` (`main.tex:333`). -/
theorem ex1_charpoly :
    Matrix.charpoly (ex1A.map (algebraMap ℝ ℂ)) = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  have h14 : Polynomial.C (2⁻¹ : ℂ) * Polynomial.C (2⁻¹ : ℂ) = Polynomial.C (1 / 4 : ℂ) := by
    rw [← map_mul]
    norm_num
  have h34 : Polynomial.C ((Real.sqrt 3 : ℂ) / 2) * Polynomial.C ((Real.sqrt 3 : ℂ) / 2) =
      Polynomial.C (3 / 4 : ℂ) := by
    rw [← map_mul]
    congr 1
    calc
      ((Real.sqrt 3 : ℂ) / 2) * ((Real.sqrt 3 : ℂ) / 2) =
          ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) / 4 := by ring
      _ = 3 / 4 := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
          norm_num
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [ex1A, Complex.coe_algebraMap, Fin.isValue, Matrix.charmatrix_apply_eq,
    Matrix.map_apply, ne_eq, zero_ne_one, not_false_eq_true, Matrix.charmatrix_apply_ne,
    one_ne_zero, mul_neg, neg_mul, neg_neg, Matrix.of_apply, Fin.val_zero, Fin.val_one]
  push_cast
  simp only [map_neg, sub_neg_eq_add, neg_mul, one_div]
  calc
    ((Polynomial.X + Polynomial.C (2⁻¹ : ℂ)) * (Polynomial.X + Polynomial.C (2⁻¹ : ℂ)) +
        Polynomial.C ((Real.sqrt 3 : ℂ) / 2) * Polynomial.C ((Real.sqrt 3 : ℂ) / 2) :
          Polynomial ℂ) =
      Polynomial.X ^ 2 + Polynomial.X * (Polynomial.C (2⁻¹ : ℂ) + Polynomial.C (2⁻¹ : ℂ)) +
        (Polynomial.C (2⁻¹ : ℂ) * Polynomial.C (2⁻¹ : ℂ) +
          Polynomial.C ((Real.sqrt 3 : ℂ) / 2) * Polynomial.C ((Real.sqrt 3 : ℂ) / 2)) := by ring
    _ = Polynomial.X ^ 2 + Polynomial.X + 1 := by
        rw [h14, h34, ← map_add, ← map_add]
        norm_num

/-- `1` is not an eigenvalue of `ex1A`, and every eigenvalue satisfies `λ^3 = 1`. -/
theorem ex1_no_one_and_cube_root :
    ¬ (Matrix.charpoly (ex1A.map (algebraMap ℝ ℂ))).IsRoot 1 ∧
      ∀ lam : ℂ, (Matrix.charpoly (ex1A.map (algebraMap ℝ ℂ))).IsRoot lam → lam ^ 3 = 1 := by
  refine ⟨?_, ?_⟩
  · rw [Polynomial.IsRoot, ex1_charpoly]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  · intro lam hlam
    rw [Polynomial.IsRoot, ex1_charpoly] at hlam
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hlam
    linear_combination (lam - 1) * hlam

/-- The complex eigenvalues of `ex1A` are `e^{± 2π i / 3}` (`main.tex:333`). -/
theorem ex1_eigenvalues_exp :
    Complex.exp (2 * Real.pi * Complex.I / 3) ∈ complexSpectrum ex1A ∧
      Complex.exp (-(2 * Real.pi * Complex.I / 3)) ∈ complexSpectrum ex1A := by
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hexp_pos : Complex.exp (2 * Real.pi * Complex.I / 3) =
      ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩ := by
    rw [show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    apply Complex.ext <;> simp
  have hexp_neg : Complex.exp (-(2 * Real.pi * Complex.I / 3)) =
      ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
    rw [show -(2 * Real.pi * Complex.I / 3 : ℂ) = ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, hcos, hsin]
    apply Complex.ext <;> simp
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [mem_complexSpectrum_iff_isRoot_charpoly, ← Matrix.charpoly_map, Polynomial.IsRoot,
      ex1_charpoly, hexp_pos]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, sq]
    apply Complex.ext <;> simp <;> ring_nf; linarith
  · rw [mem_complexSpectrum_iff_isRoot_charpoly, ← Matrix.charpoly_map, Polynomial.IsRoot,
      ex1_charpoly, hexp_neg]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, sq]
    apply Complex.ext <;> simp <;> ring_nf; linarith

/-- Explicit lifted input matrix `S Q = [-3√2 / 4, √6 / 4]ᵀ` at `h = 2` (`main.tex:342-344`). -/
theorem ex1_h2_lifted_input :
    blockControllabilityMatrix ex1A ex1B 2 * canonicalChargeBalanceBasis 2 (Fin 1) =
      Matrix.of fun (i : Fin 2) (_ : Fin (2 - 1) × Fin 1) ↦
        match (i : ℕ) with
        | 0 => -(3 * Real.sqrt 2 / 4)
        | _ => Real.sqrt 6 / 4 := by
  rw [blockControllabilityMatrix_two_mul_canonical]
  ext i ⟨r, j⟩
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  fin_cases r; fin_cases j; fin_cases i <;>
    simp [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_two, ex1A, ex1B]
  · field_simp [h2pos.ne']
    norm_num
  · field_simp [h2pos.ne']
    rw [h6]
    ring_nf
    rw [h2]
    ring

/-- At `h = 2`, the lifted pair `(ex1A ^ 2, S_2 Q_2)` is controllable and `(ex1A, ex1B)` is
controllable under charge-balanced inputs (`main.tex:346-353`). -/
theorem ex1_h2_isControllable :
    Matrix.IsControllable (ex1A ^ 2)
      (blockControllabilityMatrix ex1A ex1B 2 * canonicalChargeBalanceBasis 2 (Fin 1)) := by
  rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
    Matrix.controllabilityRank_eq_rank]
  refine rank_eq_two_of_cols
    (Matrix.controllabilityMatrix (ex1A ^ 2)
      (blockControllabilityMatrix ex1A ex1B 2 * canonicalChargeBalanceBasis 2 (Fin 1)))
    (0, (0, 0)) (1, (0, 0)) ?_
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3cube : Real.sqrt 3 ^ 3 = Real.sqrt 3 * 3 := by
    rw [pow_succ, h3, mul_comm]
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  simp only [Matrix.controllabilityMatrix_apply, Fin.val_zero, pow_zero, Matrix.one_mul,
    ex1_h2_lifted_input, ex1A_sq]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Nat.add_one_sub_one, Fin.isValue,
    Matrix.of_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, one_div, Fintype.card_fin,
    Nat.mod_succ, pow_one, neg_mul, ne_eq]
  rw [h6]
  ring_nf at *
  rw [h2, h3cube]
  ring_nf
  linarith

/-- Example 1 system `(ex1A, ex1B)` is controllable under charge-balanced inputs. -/
theorem ex1_isChargeBalancedControllable : IsChargeBalancedControllable ex1A ex1B :=
  isChargeBalancedControllable_of_lifted_isControllable (by omega)
    (isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega) (Fin 1))
    ex1_h2_isControllable

/-- **Remark 1 (`main.tex:393-395`)**: at `h = 3`, `ex1A ^ 3 = 1` has repeated eigenvalue `1`
(violating the distinct-eigenvalues condition of Theorem 1), yet `(ex1A ^ 3, S_3 Q_3)` is still
controllable. -/
theorem ex1_rem1_h3_isControllable :
    ex1A ^ 3 = 1 ∧
    Matrix.IsControllable (ex1A ^ 3)
      (blockControllabilityMatrix ex1A ex1B 3 * canonicalChargeBalanceBasis 3 (Fin 1)) := by
  refine ⟨ex1A_cube, ?_⟩
  rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
    Matrix.controllabilityRank_eq_rank]
  refine rank_eq_two_of_cols
    (Matrix.controllabilityMatrix (ex1A ^ 3)
      (blockControllabilityMatrix ex1A ex1B 3 * canonicalChargeBalanceBasis 3 (Fin 1)))
    (0, (0, 0)) (0, (1, 0)) ?_
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h6pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hf2_1 : ((1 : Fin 2) : ℕ) = 1 := rfl
  have hf3_1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have hf3_2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  simp only [Matrix.controllabilityMatrix_apply, Fin.val_zero, pow_zero,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
    blockControllabilityMatrix_apply, canonicalChargeBalanceBasis_apply, helmertMatrix_apply,
    hf3_1, hf3_2]
  have hsub0 : 3 - 1 - 0 = 2 := rfl
  have hsub1 : 3 - 1 - 1 = 1 := rfl
  have hsub2 : 3 - 1 - 2 = 0 := rfl
  simp only [hsub0, hsub1, hsub2, ex1A_sq, pow_one, pow_zero, Matrix.one_apply]
  simp only [ex1A, ex1B, Matrix.of_apply, Fin.val_zero, hf2_1]
  norm_num
  field_simp [h2pos.ne', h6pos.ne']
  linarith

/-- **Remark 1 (`main.tex:393-395`)**: at `h = 3`, `ex1A ^ 3 = 1` has repeated eigenvalue `1`
(algebraic multiplicity `2`), so `ex1A ^ 3` does not have simple complex spectrum. -/
theorem ex1_rem1_not_hasSimpleComplexSpectrum : ¬ HasSimpleComplexSpectrum (ex1A ^ 3) := by
  rw [hasSimpleComplexSpectrum_iff, ex1A_cube, Matrix.charpoly_one, Fintype.card_fin]
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
  intro hsep
  have hle := Polynomial.rootMultiplicity_le_one_of_separable hsep 1
  rw [← map_one Polynomial.C, Polynomial.rootMultiplicity_X_sub_C_pow] at hle
  omega

end Example1AndRemark1

section Example2

/-- Initial state `x₀ = [-0.2, 0.2]ᵀ` in Example 2 (`main.tex:389`). -/
@[expose] noncomputable def ex2x₀ : Fin 2 → ℝ :=
  fun i ↦ match (i : ℕ) with | 0 => -(1 / 5 : ℝ) | _ => 1 / 5

/-- Target state `x_f = [1, -0.6]ᵀ` in Example 2 (`main.tex:389`). -/
@[expose] noncomputable def ex2xf : Fin 2 → ℝ :=
  fun i ↦ match (i : ℕ) with | 0 => 1 | _ => -(3 / 5 : ℝ)

/-- Defining equation for `ex2xf`. -/
theorem ex2xf_def :
    ex2xf = fun i : Fin 2 ↦ match (i : ℕ) with | 0 => 1 | _ => -(3 / 5 : ℝ) := rfl

/-- At `h = 4`, the lifted pair `(ex1A ^ 4, S_4 Q_4)` is controllable. -/
theorem ex1_h4_isControllable :
    Matrix.IsControllable (ex1A ^ 4)
      (blockControllabilityMatrix ex1A ex1B 4 * canonicalChargeBalanceBasis 4 (Fin 1)) := by
  rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
    Matrix.controllabilityRank_eq_rank]
  refine rank_eq_two_of_cols
    (Matrix.controllabilityMatrix (ex1A ^ 4)
      (blockControllabilityMatrix ex1A ex1B 4 * canonicalChargeBalanceBasis 4 (Fin 1)))
    (0, (0, 0)) (0, (1, 0)) ?_
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h6pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hf2_1 : ((1 : Fin 2) : ℕ) = 1 := rfl
  have hf3_1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have hf4_1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have hf4_2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have hf4_3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Matrix.controllabilityMatrix_apply, Fin.val_zero, pow_zero,
    Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two,
    blockControllabilityMatrix_apply, canonicalChargeBalanceBasis_apply, helmertMatrix_apply,
    hf3_1, hf4_1, hf4_2, hf4_3]
  have hsub0 : 4 - 1 - 0 = 3 := rfl
  have hsub1 : 4 - 1 - 1 = 2 := rfl
  have hsub2 : 4 - 1 - 2 = 1 := rfl
  have hsub3 : 4 - 1 - 3 = 0 := rfl
  simp only [hsub0, hsub1, hsub2, hsub3, ex1A_cube, ex1A_sq, pow_one, pow_zero, Matrix.one_apply]
  simp only [ex1A, ex1B, Matrix.of_apply, Fin.val_zero, hf2_1]
  norm_num
  field_simp [h2pos.ne', h6pos.ne']
  linarith

/-- **Example 2 (`main.tex:388-390`)**, case `(h = 2, b = 10)` (`N = 20` steps): the closed-form
Gramian-inverse non-repetitive control law `U_p = Q w_p^*` is charge-balanced on every block,
steers `ex2x₀` to `ex2xf` in `20` steps, and minimizes lifted control energy. -/
theorem ex2_steering_h2_b10 :
    let h := 2
    let b := 10
    let Q := canonicalChargeBalanceBasis h (Fin 1)
    let Abar := ex1A ^ h
    let Bbar := blockControllabilityMatrix ex1A ex1B h * Q
    let G := Matrix.controllabilityGramian Abar Bbar b
    let η := G⁻¹ *ᵥ (ex2xf - (Abar ^ b) *ᵥ ex2x₀)
    let w := Matrix.gramianSteeringControl Abar Bbar b η
    let u := ofBlockSeq fun p ↦ Q *ᵥ w p
    (∀ p : ℕ, chargeBalanceMatrix h (Fin 1) *ᵥ blockVec u h p = 0) ∧
    Matrix.controlTrajectory ex1A ex1B ex2x₀ u 20 = ex2xf ∧
    (∀ w' : ℕ → Fin (h - 1) × Fin 1 → ℝ,
      Matrix.controlTrajectory Abar Bbar ex2x₀ w' b = ex2xf →
      Matrix.controlEnergy b w ≤ Matrix.controlEnergy b w') := by
  intro h b Q Abar Bbar G η w u
  have hG : G.PosDef :=
    posDef_controllabilityGramian_of_isControllable ex1_h2_isControllable (by decide)
  have hQ := isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega : 1 ≤ h) (Fin 1)
  have hη : G *ᵥ η = ex2xf - (Abar ^ b) *ᵥ ex2x₀ := by
    dsimp only [η]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), Matrix.one_mulVec]
  refine ⟨fun p ↦ ?_, ?_, fun w' hw' ↦ ?_⟩
  · rw [blockVec_ofBlockSeq]
    exact hQ.mulVec_eq_zero (w p)
  · have h20 : 20 = b * h := rfl
    rw [h20, controlTrajectory_block_lifted ex1A ex1B Q ex2x₀ u w b
      (fun p _ ↦ blockVec_ofBlockSeq _ p)]
    exact Matrix.controlTrajectory_gramianSteeringControl_inv hG ex2x₀ ex2xf
  · exact Matrix.controlEnergy_gramianSteeringControl_le hη hw'

/-- **Example 2 (`main.tex:388-390`)**, case `(h = 4, b = 5)` (`N = 20` steps): the closed-form
Gramian-inverse non-repetitive control law `U_p = Q w_p^*` is charge-balanced on every block,
steers `ex2x₀` to `ex2xf` in `20` steps, and minimizes lifted control energy. -/
theorem ex2_steering_h4_b5 :
    let h := 4
    let b := 5
    let Q := canonicalChargeBalanceBasis h (Fin 1)
    let Abar := ex1A ^ h
    let Bbar := blockControllabilityMatrix ex1A ex1B h * Q
    let G := Matrix.controllabilityGramian Abar Bbar b
    let η := G⁻¹ *ᵥ (ex2xf - (Abar ^ b) *ᵥ ex2x₀)
    let w := Matrix.gramianSteeringControl Abar Bbar b η
    let u := ofBlockSeq fun p ↦ Q *ᵥ w p
    (∀ p : ℕ, chargeBalanceMatrix h (Fin 1) *ᵥ blockVec u h p = 0) ∧
    Matrix.controlTrajectory ex1A ex1B ex2x₀ u 20 = ex2xf ∧
    (∀ w' : ℕ → Fin (h - 1) × Fin 1 → ℝ,
      Matrix.controlTrajectory Abar Bbar ex2x₀ w' b = ex2xf →
      Matrix.controlEnergy b w ≤ Matrix.controlEnergy b w') := by
  intro h b Q Abar Bbar G η w u
  have hG : G.PosDef :=
    posDef_controllabilityGramian_of_isControllable ex1_h4_isControllable (by decide)
  have hQ := isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega : 1 ≤ h) (Fin 1)
  have hη : G *ᵥ η = ex2xf - (Abar ^ b) *ᵥ ex2x₀ := by
    dsimp only [η]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), Matrix.one_mulVec]
  refine ⟨fun p ↦ ?_, ?_, fun w' hw' ↦ ?_⟩
  · rw [blockVec_ofBlockSeq]
    exact hQ.mulVec_eq_zero (w p)
  · have h20 : 20 = b * h := rfl
    rw [h20, controlTrajectory_block_lifted ex1A ex1B Q ex2x₀ u w b
      (fun p _ ↦ blockVec_ofBlockSeq _ p)]
    exact Matrix.controlTrajectory_gramianSteeringControl_inv hG ex2x₀ ex2xf
  · exact Matrix.controlEnergy_gramianSteeringControl_le hη hw'

private lemma h1_not_ex1 : (1 : ℂ) ∉ complexSpectrum ex1A := by
  rw [mem_complexSpectrum_iff_isRoot_charpoly, ← Matrix.charpoly_map]
  exact ex1_no_one_and_cube_root.1

private lemma ex1_sq_hasSimpleComplexSpectrum : HasSimpleComplexSpectrum (ex1A ^ 2) := by
  have heq : ex1A = exmp1MatrixA := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [heq]
  exact hasSimpleComplexSpectrum_exmp1_sq

private lemma ex1_pow_four_hasSimpleComplexSpectrum : HasSimpleComplexSpectrum (ex1A ^ 4) := by
  have hpow : ex1A ^ 4 = ex1A := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, ex1A_cube, one_mul]
  rw [hpow, hasSimpleComplexSpectrum_iff, ← Matrix.charpoly_map, ex1_charpoly]
  have hprod : (Polynomial.X - 1 : Polynomial ℂ) * (Polynomial.X ^ 2 + Polynomial.X + 1) =
      Polynomial.X ^ 3 - Polynomial.C 1 := by
    simp only [map_one]
    ring
  have hsep : (Polynomial.X ^ 3 - Polynomial.C (1 : ℂ)).Separable :=
    Polynomial.separable_X_pow_sub_C 1 (by norm_num : ((3 : ℕ) : ℂ) ≠ 0) one_ne_zero
  rw [← hprod] at hsep
  exact hsep.of_mul_right

/-- **Example 2 (`main.tex:388-390`, via Corollary 3)**, case `(h = 2, b = 10)` (`N = 20` steps):
invertibility of `blockControllabilityGramian`, closed-form `G_{2,10}⁻¹` block formula, charge
balance, steering from `ex2x₀` to `ex2xf` in `20` steps, and uniqueness of minimum energy over
all charge-balanced inputs `u : ℕ → Fin 1 → ℝ`. -/
theorem ex2_corollary3_h2_b10 :
    let h := 2
    let b := 10
    let Q := canonicalChargeBalanceBasis h (Fin 1)
    let G := blockControllabilityGramian ex1A ex1B Q b
    let u_star := nonRepetitiveMinEnergyControl ex1A ex1B Q b ex2x₀ ex2xf
    IsUnit G ∧
      (∀ p < b, nonRepetitiveMinEnergyBlock ex1A ex1B Q b ex2x₀ ex2xf p =
        (Q * Qᵀ * (blockControllabilityMatrix ex1A ex1B h)ᵀ * ((ex1A ^ h)ᵀ ^ (b - 1 - p)) *
          G⁻¹) *ᵥ (ex2xf - ((ex1A ^ h) ^ b) *ᵥ ex2x₀)) ∧
      (∀ p : ℕ, chargeBalanceMatrix h (Fin 1) *ᵥ blockVec u_star h p = 0) ∧
      Matrix.controlTrajectory ex1A ex1B ex2x₀ u_star 20 = ex2xf ∧
      (∀ u : ℕ → Fin 1 → ℝ,
        (∀ p < b, chargeBalanceMatrix h (Fin 1) *ᵥ blockVec u h p = 0) →
        Matrix.controlTrajectory ex1A ex1B ex2x₀ u 20 = ex2xf →
        Matrix.controlEnergy 20 u_star ≤ Matrix.controlEnergy 20 u ∧
        (Matrix.controlEnergy 20 u = Matrix.controlEnergy 20 u_star ↔
          ∀ p < b, blockVec u h p = nonRepetitiveMinEnergyBlock ex1A ex1B Q b ex2x₀ ex2xf p)) := by
  intro h b Q G u_star
  exact corollary3_nonRepetitiveMinEnergyControl_eq_inv ex1_isControllable h1_not_ex1
    (by omega) ex1_sq_hasSimpleComplexSpectrum
    (isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega) (Fin 1))
    (by decide : Fintype.card (Fin 2) ≤ 10) ex2x₀ ex2xf

/-- **Example 2 (`main.tex:388-390`, via Corollary 3)**, case `(h = 4, b = 5)` (`N = 20` steps):
invertibility of `blockControllabilityGramian`, closed-form `G_{4,5}⁻¹` block formula, charge
balance, steering from `ex2x₀` to `ex2xf` in `20` steps, and uniqueness of minimum energy over
all charge-balanced inputs `u : ℕ → Fin 1 → ℝ`. -/
theorem ex2_corollary3_h4_b5 :
    let h := 4
    let b := 5
    let Q := canonicalChargeBalanceBasis h (Fin 1)
    let G := blockControllabilityGramian ex1A ex1B Q b
    let u_star := nonRepetitiveMinEnergyControl ex1A ex1B Q b ex2x₀ ex2xf
    IsUnit G ∧
      (∀ p < b, nonRepetitiveMinEnergyBlock ex1A ex1B Q b ex2x₀ ex2xf p =
        (Q * Qᵀ * (blockControllabilityMatrix ex1A ex1B h)ᵀ * ((ex1A ^ h)ᵀ ^ (b - 1 - p)) *
          G⁻¹) *ᵥ (ex2xf - ((ex1A ^ h) ^ b) *ᵥ ex2x₀)) ∧
      (∀ p : ℕ, chargeBalanceMatrix h (Fin 1) *ᵥ blockVec u_star h p = 0) ∧
      Matrix.controlTrajectory ex1A ex1B ex2x₀ u_star 20 = ex2xf ∧
      (∀ u : ℕ → Fin 1 → ℝ,
        (∀ p < b, chargeBalanceMatrix h (Fin 1) *ᵥ blockVec u h p = 0) →
        Matrix.controlTrajectory ex1A ex1B ex2x₀ u 20 = ex2xf →
        Matrix.controlEnergy 20 u_star ≤ Matrix.controlEnergy 20 u ∧
        (Matrix.controlEnergy 20 u = Matrix.controlEnergy 20 u_star ↔
          ∀ p < b, blockVec u h p = nonRepetitiveMinEnergyBlock ex1A ex1B Q b ex2x₀ ex2xf p)) := by
  intro h b Q G u_star
  exact corollary3_nonRepetitiveMinEnergyControl_eq_inv ex1_isControllable h1_not_ex1
    (by omega) ex1_pow_four_hasSimpleComplexSpectrum
    (isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega) (Fin 1))
    (by decide : Fintype.card (Fin 2) ≤ 5) ex2x₀ ex2xf

end Example2

section Example3

/-- System matrix `A = [[2, 1], [0, 1/2]]` from Example 3 (`main.tex:506-509`). -/
@[expose] noncomputable def ex3A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦
    match (i : ℕ), (j : ℕ) with
    | 0, 0 => 2
    | 0, 1 => 1
    | 1, 0 => 0
    | _, _ => 1 / 2

/-- Defining equation for `ex3A`. -/
theorem ex3A_def :
    ex3A =
      Matrix.of fun (i j : Fin 2) ↦
        match (i : ℕ), (j : ℕ) with
        | 0, 0 => 2
        | 0, 1 => 1
        | 1, 0 => 0
        | _, _ => 1 / 2 := rfl

/-- Input matrix `B = I₂` from Example 3 (`main.tex:509-512`). -/
@[expose] def ex3B : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- Defining equation for `ex3B`. -/
theorem ex3B_def : ex3B = (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Initial state `x₀ = [-0.2, 0.3]ᵀ` in Example 3 (`main.tex:514`). -/
@[expose] noncomputable def ex3x₀ : Fin 2 → ℝ :=
  fun i ↦ match (i : ℕ) with | 0 => -(1 / 5 : ℝ) | _ => 3 / 10

/-- Target state `x_f = [1, -0.6]ᵀ` in Example 3 (`main.tex:514`). -/
@[expose] noncomputable def ex3xf : Fin 2 → ℝ :=
  fun i ↦ match (i : ℕ) with | 0 => 1 | _ => -(3 / 5 : ℝ)

/-- Defining equation for `ex3xf`. -/
theorem ex3xf_def :
    ex3xf = fun i : Fin 2 ↦ match (i : ℕ) with | 0 => 1 | _ => -(3 / 5 : ℝ) := rfl

/-- Characteristic polynomial of `ex3A` over `ℂ` is `(X - 2)(X - 1/2)` (`main.tex:514`). -/
theorem ex3_charpoly :
    Matrix.charpoly (ex3A.map (algebraMap ℝ ℂ)) =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (1 / 2)) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [Matrix.charmatrix, ex3A]

/-- **Example 3 (`main.tex:503-515`)**: for `h = 2` and `b = 10`, Theorem 2 yields
`rank(H_{10} S_2 Q_2) = 2` and charge-balanced controllability of `(ex3A, ex3B)`, and Lemma 4
yields the unique minimum-energy repetitive control steering `ex3x₀` to `ex3xf` in `N = 20`
steps (`b = 10` blocks). -/
theorem ex3_repetitive_controllable_and_steering :
    let h := 2
    let b := 10
    let Q := canonicalChargeBalanceBasis h (Fin 2)
    let M := repetitiveTransferSum ex3A h b * (blockControllabilityMatrix ex3A ex3B h * Q)
    let w_star := repetitiveMinEnergyCoord ex3A ex3B h Q b ex3x₀ ex3xf
    let u_star := ofBlockSeq fun _ ↦ Q *ᵥ w_star
    M.rank = 2 ∧
    IsChargeBalancedControllable ex3A ex3B ∧
    (∀ p : ℕ, chargeBalanceMatrix h (Fin 2) *ᵥ blockVec u_star h p = 0) ∧
    Matrix.controlTrajectory ex3A ex3B ex3x₀ u_star 20 = ex3xf := by
  intro h b Q M w_star u_star
  have hroots : ∀ lam : ℂ, (Matrix.charpoly (ex3A.map (algebraMap ℝ ℂ))).IsRoot lam →
      lam = 2 ∨ lam = 1 / 2 := by
    intro lam hlam
    rw [Polynomial.IsRoot, ex3_charpoly, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero, sub_eq_zero] at hlam
    exact hlam
  have hno_root : ∀ lam : ℂ, (Matrix.charpoly (ex3A.map (algebraMap ℝ ℂ))).IsRoot lam →
      ¬ (lam ^ (2 * b) = 1 ∧ lam ^ 2 ≠ 1) := by
    intro lam hlam ⟨h20, _⟩
    rcases hroots lam hlam with rfl | rfl <;> norm_num at h20
  have hno_one : ¬ (Matrix.charpoly (ex3A.map (algebraMap ℝ ℂ))).IsRoot 1 := by
    intro h1
    rcases hroots 1 h1 with h | h <;> norm_num at h
  have hrankB : ex3B.rank = Fintype.card (Fin 2) := by
    simp [ex3B]
  obtain ⟨hrankM, _, hctrl⟩ := repetitive_full_rank_and_controllable_two
    (by omega : 1 ≤ b) hno_root hno_one hrankB
  have hfin : Module.finrank ℝ (LinearMap.range M.mulVecLin) = Module.finrank ℝ (Fin 2 → ℝ) := by
    rw [Module.finrank_pi]
    exact hrankM
  have htop : LinearMap.range M.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq hfin
  have hmem : ex3xf - ((ex3A ^ h) ^ b) *ᵥ ex3x₀ ∈ LinearMap.range M.mulVecLin := by
    rw [htop]
    exact Submodule.mem_top
  have hQ := isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega : 1 ≤ h) (Fin 2)
  obtain ⟨_, _, htraj, _⟩ := repetitive_reachability_and_min_energy
    (by omega : 2 ≤ h) hQ (by omega : 1 ≤ b) hmem
  refine ⟨hrankM, hctrl, fun p ↦ ?_, htraj⟩
  rw [blockVec_ofBlockSeq]
  exact hQ.mulVec_eq_zero w_star

/-- **Example 3 (`main.tex:514-515`, via Lemma 4)**: for `h = 2` and `b = 10`, the repetitive
coordinate `w_star = repetitiveMinEnergyCoord ex3A ex3B 2 Q 10 ex3x₀ ex3xf` yields a
charge-balanced control steering `ex3x₀` to `ex3xf` in `N = 20` steps with strictly minimum
repetitive `(20)`-step control energy among all feasible constant block coordinates `w`. -/
theorem ex3_repetitive_min_energy :
    let h := 2
    let b := 10
    let Q := canonicalChargeBalanceBasis h (Fin 2)
    let w_star := repetitiveMinEnergyCoord ex3A ex3B h Q b ex3x₀ ex3xf
    let u_star := ofBlockSeq fun _ ↦ Q *ᵥ w_star
    (∀ p : ℕ, chargeBalanceMatrix h (Fin 2) *ᵥ blockVec u_star h p = 0) ∧
    Matrix.controlTrajectory ex3A ex3B ex3x₀ u_star 20 = ex3xf ∧
    (∀ w : Fin (h - 1) × Fin 2 → ℝ,
      Matrix.controlTrajectory (ex3A ^ h) (blockControllabilityMatrix ex3A ex3B h * Q) ex3x₀
        (fun _ ↦ w) b = ex3xf →
      Matrix.controlEnergy 20 u_star ≤ Matrix.controlEnergy 20 (ofBlockSeq fun _ ↦ Q *ᵥ w) ∧
      (Matrix.controlEnergy 20 (ofBlockSeq fun _ ↦ Q *ᵥ w) = Matrix.controlEnergy 20 u_star ↔
        w = w_star)) := by
  intro h b Q w_star u_star
  have hrankM : (repetitiveTransferSum ex3A h b *
      (blockControllabilityMatrix ex3A ex3B h * Q)).rank = 2 :=
    ex3_repetitive_controllable_and_steering.1
  have hfin : Module.finrank ℝ (LinearMap.range
      (repetitiveTransferSum ex3A h b * (blockControllabilityMatrix ex3A ex3B h * Q)).mulVecLin) =
      Module.finrank ℝ (Fin 2 → ℝ) := by
    rw [Module.finrank_pi]
    exact hrankM
  have htop : LinearMap.range
      (repetitiveTransferSum ex3A h b * (blockControllabilityMatrix ex3A ex3B h * Q)).mulVecLin =
      ⊤ := Submodule.eq_top_of_finrank_eq hfin
  have hmem : ex3xf - ((ex3A ^ h) ^ b) *ᵥ ex3x₀ ∈ LinearMap.range
      (repetitiveTransferSum ex3A h b *
        (blockControllabilityMatrix ex3A ex3B h * Q)).mulVecLin := by
    rw [htop]
    exact Submodule.mem_top
  have hQ := isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega : 1 ≤ h) (Fin 2)
  have hmin := repetitive_min_energy_of_controlTrajectory
    (by omega : 2 ≤ h) hQ (by omega : 1 ≤ b) hmem
  have h20 : b * h = 20 := rfl
  refine ⟨ex3_repetitive_controllable_and_steering.2.2.1,
    ex3_repetitive_controllable_and_steering.2.2.2, fun w hw ↦ ?_⟩
  rw [← h20]
  exact hmin w hw

end Example3

section Example4

/-- System matrix `A ∈ ℝ^{4 × 4}` from Example 4 (`main.tex:530-535`). -/
@[expose] def ex4A : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun (i j : Fin 4) ↦
    match (i : ℕ), (j : ℕ) with
    | 0, 0 => 1  | 0, 1 => 2  | 0, 2 => -2 | 0, 3 => 1
    | 1, 0 => 1  | 1, 1 => 2  | 1, 2 => 2  | 1, 3 => -1
    | 2, 0 => -1 | 2, 1 => 1  | 2, 2 => 3  | 2, 3 => 1
    | _, 0 => -6 | _, 1 => 6  | _, 2 => -6 | _, _ => 8

/-- Defining equation for `ex4A`. -/
theorem ex4A_def :
    ex4A =
      Matrix.of fun (i j : Fin 4) ↦
        match (i : ℕ), (j : ℕ) with
        | 0, 0 => 1  | 0, 1 => 2  | 0, 2 => -2 | 0, 3 => 1
        | 1, 0 => 1  | 1, 1 => 2  | 1, 2 => 2  | 1, 3 => -1
        | 2, 0 => -1 | 2, 1 => 1  | 2, 2 => 3  | 2, 3 => 1
        | _, 0 => -6 | _, 1 => 6  | _, 2 => -6 | _, _ => 8 := rfl

/-- Input matrix `B ∈ ℝ^{4 × 2}` from Example 4 (`main.tex:535-540`). -/
@[expose] def ex4B : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
    match (i : ℕ), (j : ℕ) with
    | 0, 0 => 1 | 0, _ => 0
    | 1, 0 => 0 | 1, _ => 1
    | 2, _ => 1
    | _, 0 => 0 | _, _ => 1

/-- Defining equation for `ex4B`. -/
theorem ex4B_def :
    ex4B =
      Matrix.of fun (i : Fin 4) (j : Fin 2) ↦
        match (i : ℕ), (j : ℕ) with
        | 0, 0 => 1 | 0, _ => 0
        | 1, 0 => 0 | 1, _ => 1
        | 2, _ => 1
        | _, 0 => 0 | _, _ => 1 := rfl

/-- `rank(ex4B) = 2 < 4`, violating Condition (iii) of Theorem 2 (`main.tex:542`). -/
theorem ex4B_rank : ex4B.rank = 2 := by
  have hle : ex4B.rank ≤ 2 := by
    simpa using Matrix.rank_le_card_width ex4B
  let r : Fin 2 → Fin 4 := fun i ↦ match (i : ℕ) with | 0 => 0 | _ => 1
  have hunit : IsUnit (ex4B.submatrix r id) :=
    isUnit_fin_two (by simp [r, ex4B])
  have hge : 2 ≤ ex4B.rank := by
    calc
      2 = (ex4B.submatrix r id).rank := (rank_eq_two_of_isUnit hunit).symm
      _ ≤ ex4B.rank := Matrix.rank_submatrix_le ex4B r id
  omega

/-- Explicit entries of `helmertMatrix 3` matching `V` in Example 4 (`main.tex:544-548`). -/
theorem ex4_helmert3_eq :
    helmertMatrix 3 =
      Matrix.of fun (i : Fin 3) (r : Fin 2) ↦
        match (i : ℕ), (r : ℕ) with
        | 0, 0 => 1 / Real.sqrt 2
        | 0, _ => 1 / Real.sqrt 6
        | 1, 0 => -(1 / Real.sqrt 2)
        | 1, _ => 1 / Real.sqrt 6
        | _, 0 => 0
        | _, _ => -(2 / Real.sqrt 6) := by
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  ext i r
  fin_cases i <;> fin_cases r <;> simp [helmertMatrix_apply, h6] <;> norm_num

/-- Characteristic polynomial of `ex4A` over `ℂ` is `(X - 5)(X - 4)(X - 3)(X - 2)`. -/
theorem ex4_charpoly :
    Matrix.charpoly (ex4A.map (algebraMap ℝ ℂ)) =
      (Polynomial.X - Polynomial.C 5) * (Polynomial.X - Polynomial.C 4) *
        (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C 2) := by
  rw [Matrix.charpoly]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.charmatrix, ex4A, Fin.succAbove]
  norm_num
  simp only [Polynomial.C_ofNat]
  ring

private lemma ex4A_sq :
    ex4A ^ 2 = (Matrix.of fun (i j : Fin 4) ↦
      match (i : ℕ), (j : ℕ) with
      | 0, 0 => -1  | 0, 1 => 10 | 0, 2 => -10 | 0, 3 => 5
      | 1, 0 => 7   | 1, 1 => 2  | 1, 2 => 14  | 1, 3 => -7
      | 2, 0 => -9  | 2, 1 => 9  | 2, 2 => 7   | 2, 3 => 9
      | _, 0 => -42 | _, 1 => 42 | _, 2 => -42 | _, _ => 46 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [sq]
  ext i j
  have hf4_1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have hf4_2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have hf4_3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, ex4A, Matrix.of_apply,
      Fin.val_zero, hf4_1, hf4_2, hf4_3] <;>
    norm_num

private def ex4SQInt : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun (i j : Fin 4) ↦
    match (i : ℕ), (j : ℕ) with
    | 0, 0 => -10 | 0, 1 => 4  | 0, 2 => -14 | 0, _ => 6
    | 1, 0 => 18  | 1, 1 => 6  | 1, 2 => 24  | 1, _ => 10
    | 2, 0 => -4  | 2, 1 => 20 | 2, 2 => -2  | 2, _ => 28
    | _, 0 => -72 | _, 1 => 38 | _, 2 => -96 | _, _ => 52

private lemma ex4SQInt_isUnit : IsUnit ex4SQInt := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, ex4SQInt, Matrix.of_apply, Fin.succAbove]
  norm_num

private def ex4ColEquiv : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun j := match (j : ℕ) with | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | _ => (1, 1)
  invFun q := match (q.1 : ℕ), (q.2 : ℕ) with
    | 0, 0 => 0 | 0, _ => 1 | _, 0 => 2 | _, _ => 3
  left_inv j := by fin_cases j <;> rfl
  right_inv q := by rcases q with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

private noncomputable def ex4ColScale : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal fun j : Fin 4 ↦
    match (j : ℕ) with | 0 => Real.sqrt 2 | 1 => Real.sqrt 2 | _ => Real.sqrt 6

private lemma ex4ColScale_isUnit : IsUnit ex4ColScale := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ex4ColScale, Matrix.det_diagonal,
    Fin.prod_univ_four]
  simp only [Fin.val_zero, Fin.val_one]
  positivity

private lemma ex4_SQ_col0 (i : Fin 4) :
    ((blockControllabilityMatrix ex4A ex4B 3 * canonicalChargeBalanceBasis 3 (Fin 2)).submatrix
        (Equiv.refl (Fin 4)) ex4ColEquiv *
      ex4ColScale) i 0 = ex4SQInt i 0 := by
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.refl_apply, ex4ColScale,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · fin_cases i <;>
      simp [ex4ColEquiv, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
        blockControllabilityMatrix_apply, canonicalChargeBalanceBasis_apply,
        helmertMatrix_apply, ex4SQInt, ex4A_sq] <;>
      simp [Fin.sum_univ_four, ex4A, ex4B] <;>
      field_simp [h2pos.ne'] <;>
      norm_num
  · intro j' _ hj'
    simp [hj']
  · intro hjmem
    exact (hjmem (Finset.mem_univ _)).elim

private lemma ex4_SQ_col1 (i : Fin 4) :
    ((blockControllabilityMatrix ex4A ex4B 3 * canonicalChargeBalanceBasis 3 (Fin 2)).submatrix
        (Equiv.refl (Fin 4)) ex4ColEquiv *
      ex4ColScale) i 1 = ex4SQInt i 1 := by
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.refl_apply, ex4ColScale,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (1 : Fin 4)]
  · fin_cases i <;>
      simp [ex4ColEquiv, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
        blockControllabilityMatrix_apply, canonicalChargeBalanceBasis_apply,
        helmertMatrix_apply, ex4SQInt, ex4A_sq] <;>
      simp [Fin.sum_univ_four, ex4A, ex4B] <;>
      field_simp [h2pos.ne'] <;>
      norm_num
  · intro j' _ hj'
    simp [hj']
  · intro hjmem
    exact (hjmem (Finset.mem_univ _)).elim

private lemma ex4_SQ_col2 (i : Fin 4) :
    ((blockControllabilityMatrix ex4A ex4B 3 * canonicalChargeBalanceBasis 3 (Fin 2)).submatrix
        (Equiv.refl (Fin 4)) ex4ColEquiv *
      ex4ColScale) i 2 = ex4SQInt i 2 := by
  have h6pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have h6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.refl_apply, ex4ColScale,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (2 : Fin 4)]
  · fin_cases i <;>
      simp [ex4ColEquiv, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
        blockControllabilityMatrix_apply, canonicalChargeBalanceBasis_apply,
        helmertMatrix_apply, ex4SQInt, ex4A_sq] <;>
      simp [Fin.sum_univ_four, ex4A, ex4B] <;>
      field_simp [h6pos.ne'] <;>
      norm_num <;>
      rw [h6] <;>
      ring
  · intro j' _ hj'
    simp [hj']
  · intro hjmem
    exact (hjmem (Finset.mem_univ _)).elim

private lemma ex4_SQ_col3 (i : Fin 4) :
    ((blockControllabilityMatrix ex4A ex4B 3 * canonicalChargeBalanceBasis 3 (Fin 2)).submatrix
        (Equiv.refl (Fin 4)) ex4ColEquiv *
      ex4ColScale) i 3 = ex4SQInt i 3 := by
  have h6pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have h6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.refl_apply, ex4ColScale,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (3 : Fin 4)]
  · fin_cases i <;>
      simp [ex4ColEquiv, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
        blockControllabilityMatrix_apply, canonicalChargeBalanceBasis_apply,
        helmertMatrix_apply, ex4SQInt, ex4A_sq] <;>
      simp [Fin.sum_univ_four, ex4A, ex4B] <;>
      field_simp [h6pos.ne'] <;>
      norm_num <;>
      rw [h6] <;>
      ring
  · intro j' _ hj'
    simp [hj']
  · intro hjmem
    exact (hjmem (Finset.mem_univ _)).elim

private lemma ex4_SQ_mul_scale_eq :
    (blockControllabilityMatrix ex4A ex4B 3 * canonicalChargeBalanceBasis 3 (Fin 2)).submatrix
        (Equiv.refl (Fin 4)) ex4ColEquiv *
      ex4ColScale = ex4SQInt := by
  ext i j
  fin_cases j
  · exact ex4_SQ_col0 i
  · exact ex4_SQ_col1 i
  · exact ex4_SQ_col2 i
  · exact ex4_SQ_col3 i

/-- **Example 4 (`main.tex:527-551`)**: although `rank(ex4B) = 2 < 4`, choosing `h = 3` and
`b = 5` yields `rank(H_5 S_3 Q_3) = 4`, so `(ex4A, ex4B)` is controllable under repetitive
charge-balanced inputs (and hence under charge-balanced inputs). -/
theorem ex4_repetitive_full_rank_and_controllable :
    let h := 3
    let b := 5
    let Q := canonicalChargeBalanceBasis h (Fin 2)
    let M := repetitiveTransferSum ex4A h b * (blockControllabilityMatrix ex4A ex4B h * Q)
    M.rank = 4 ∧
    IsLiftedRepetitiveControllable ex4A ex4B h Q ∧
    IsChargeBalancedControllable ex4A ex4B := by
  intro h b Q M
  have hroots : ∀ lam : ℂ, (Matrix.charpoly (ex4A.map (algebraMap ℝ ℂ))).IsRoot lam →
      lam = 5 ∨ lam = 4 ∨ lam = 3 ∨ lam = 2 := by
    intro lam hlam
    rw [Polynomial.IsRoot, ex4_charpoly] at hlam
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hlam
    rcases hlam with ((h5 | h4) | h3) | h2
    · exact Or.inl h5
    · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h2))
  have hno_root : ∀ lam : ℂ, (Matrix.charpoly (ex4A.map (algebraMap ℝ ℂ))).IsRoot lam →
      ¬ (lam ^ (h * b) = 1 ∧ lam ^ h ≠ 1) := by
    intro lam hlam ⟨h15, _⟩
    rcases hroots lam hlam with rfl | rfl | rfl | rfl <;> norm_num at h15
  have hH_rank := rank_repetitiveTransferSum_mul_eq ex4A ex4B h Q (by omega : 1 ≤ b) hno_root
  let SQ_sub := (blockControllabilityMatrix ex4A ex4B h * Q).submatrix
    (Equiv.refl (Fin 4)) ex4ColEquiv
  have hSQ_unit : IsUnit SQ_sub := by
    have hprod : IsUnit (SQ_sub * ex4ColScale) := by
      rw [ex4_SQ_mul_scale_eq]
      exact ex4SQInt_isUnit
    obtain ⟨u, hu⟩ := ex4ColScale_isUnit
    have hinv : SQ_sub = (SQ_sub * ex4ColScale) * (u⁻¹ : (Matrix (Fin 4) (Fin 4) ℝ)ˣ).val := by
      rw [← hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    rw [hinv]
    exact hprod.mul u⁻¹.isUnit
  have hSQ_rank : (blockControllabilityMatrix ex4A ex4B h * Q).rank = 4 := by
    calc
      (blockControllabilityMatrix ex4A ex4B h * Q).rank = SQ_sub.rank :=
        (Matrix.rank_submatrix _ (Equiv.refl (Fin 4)) ex4ColEquiv).symm
      _ = 4 := by rw [Matrix.rank_of_isUnit SQ_sub hSQ_unit, Fintype.card_fin]
  have hrankM : M.rank = 4 := hH_rank.trans hSQ_rank
  refine ⟨hrankM,
    isLiftedRepetitiveControllable_of_rank_eq_card (by omega : 1 ≤ b) hrankM,
    isChargeBalancedControllable_of_repetitive_rank_eq_card (by omega : 2 ≤ h)
      (isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega : 1 ≤ h) (Fin 2))
      (by omega : 1 ≤ b) hrankM⟩

/-- **Example 4 (`main.tex:550-551`, via Lemma 4)**: for `h = 3` and `b = 5` (`N = 15` steps),
the repetitive minimum-energy coordinate `w_star = repetitiveMinEnergyCoord ex4A ex4B 3 Q 5 x₀ x_f`
is charge-balanced on every block, steers any initial state `x₀` to any desired state `x_f` in
`15` steps, and uniquely minimizes the `15`-step control energy among all feasible constant block
coordinates `w`. -/
theorem ex4_repetitive_min_energy_steering (x₀ x_f : Fin 4 → ℝ) :
    let h := 3
    let b := 5
    let Q := canonicalChargeBalanceBasis h (Fin 2)
    let w_star := repetitiveMinEnergyCoord ex4A ex4B h Q b x₀ x_f
    let u_star := ofBlockSeq fun _ ↦ Q *ᵥ w_star
    (∀ p : ℕ, chargeBalanceMatrix h (Fin 2) *ᵥ blockVec u_star h p = 0) ∧
    Matrix.controlTrajectory ex4A ex4B x₀ u_star 15 = x_f ∧
    (∀ w : Fin (h - 1) × Fin 2 → ℝ,
      Matrix.controlTrajectory (ex4A ^ h) (blockControllabilityMatrix ex4A ex4B h * Q) x₀
        (fun _ ↦ w) b = x_f →
      Matrix.controlEnergy 15 u_star ≤ Matrix.controlEnergy 15 (ofBlockSeq fun _ ↦ Q *ᵥ w) ∧
      (Matrix.controlEnergy 15 (ofBlockSeq fun _ ↦ Q *ᵥ w) = Matrix.controlEnergy 15 u_star ↔
        w = w_star)) := by
  intro h b Q w_star u_star
  have hrankM : (repetitiveTransferSum ex4A h b *
      (blockControllabilityMatrix ex4A ex4B h * Q)).rank = 4 :=
    ex4_repetitive_full_rank_and_controllable.1
  have hfin : Module.finrank ℝ (LinearMap.range
      (repetitiveTransferSum ex4A h b * (blockControllabilityMatrix ex4A ex4B h * Q)).mulVecLin) =
      Module.finrank ℝ (Fin 4 → ℝ) := by
    rw [Module.finrank_pi]
    exact hrankM
  have htop : LinearMap.range
      (repetitiveTransferSum ex4A h b * (blockControllabilityMatrix ex4A ex4B h * Q)).mulVecLin =
      ⊤ := Submodule.eq_top_of_finrank_eq hfin
  have hmem : x_f - ((ex4A ^ h) ^ b) *ᵥ x₀ ∈ LinearMap.range
      (repetitiveTransferSum ex4A h b *
        (blockControllabilityMatrix ex4A ex4B h * Q)).mulVecLin := by
    rw [htop]
    exact Submodule.mem_top
  have hQ := isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega : 1 ≤ h) (Fin 2)
  obtain ⟨_, _, htraj, _⟩ :=
    repetitive_reachability_and_min_energy (by omega : 2 ≤ h) hQ (by omega : 1 ≤ b) hmem
  have hmin := repetitive_min_energy_of_controlTrajectory
    (by omega : 2 ≤ h) hQ (by omega : 1 ≤ b) hmem
  have h15 : b * h = 15 := rfl
  refine ⟨fun p ↦ ?_, ?_, fun w hw ↦ ?_⟩
  · rw [blockVec_ofBlockSeq]
    exact hQ.mulVec_eq_zero w_star
  · rw [← h15]
    exact htraj
  · rw [← h15]
    exact hmin w hw

end Example4

section NonVacuityWitness

/-- **Unconditional non-vacuity witness**: verifies on explicit non-degenerate finite-dimensional
real linear systems (`Fin 2` and `Fin 4`) that all standing and local hypotheses of the paper's
main theorems—kernel basis orthonormality (`IsChargeBalancedKernelBasis`), Theorem 1, Lemma 3,
Corollary 2 (distinct real spectrum), Corollary 3 (`b ≥ Fintype.card n`), Lemma 4, Lemma 5,
Lemma 6, and Theorem 2—are jointly satisfied. -/
theorem nonvacuity_joint_hypotheses_witness :
    IsChargeBalancedKernelBasis (canonicalChargeBalanceBasis 2 (Fin 1)) ∧
    IsChargeBalancedKernelBasis (canonicalChargeBalanceBasis 3 (Fin 2)) ∧
    (Matrix.IsControllable ex1A ex1B ∧
      (1 : ℂ) ∉ complexSpectrum ex1A ∧
      HasSimpleComplexSpectrum ex1A ∧
      HasSimpleComplexSpectrum (ex1A ^ 2)) ∧
    (Matrix.IsControllable ex3A ex3B ∧
      (1 : ℂ) ∉ complexSpectrum ex3A ∧
      HasSimpleComplexSpectrum ex3A ∧
      (∀ lam ∈ complexSpectrum ex3A, lam.im = 0) ∧
      ex3B.rank = Fintype.card (Fin 2) ∧
      ∀ lam : ℂ, (Matrix.charpoly (ex3A.map (algebraMap ℝ ℂ))).IsRoot lam →
        ¬ (lam ^ (2 * 10) = 1 ∧ lam ^ 2 ≠ 1)) ∧
    ((repetitiveTransferSum ex4A 3 5 *
      (blockControllabilityMatrix ex4A ex4B 3 * canonicalChargeBalanceBasis 3 (Fin 2))).rank =
        Fintype.card (Fin 4) ∧
      ∀ lam : ℂ, (Matrix.charpoly (ex4A.map (algebraMap ℝ ℂ))).IsRoot lam →
        ¬ (lam ^ (3 * 5) = 1 ∧ lam ^ 3 ≠ 1)) := by
  have h1_not_ex1 : (1 : ℂ) ∉ complexSpectrum ex1A := by
    rw [mem_complexSpectrum_iff_isRoot_charpoly, ← Matrix.charpoly_map]
    exact ex1_no_one_and_cube_root.1
  have hsimp_ex1 : HasSimpleComplexSpectrum ex1A := by
    rw [hasSimpleComplexSpectrum_iff]
    have hmap : ex1A.charpoly.map (algebraMap ℝ ℂ) = Polynomial.X ^ 2 + Polynomial.X + 1 := by
      rw [← Matrix.charpoly_map]
      exact ex1_charpoly
    have hp_deg : (ex1A.charpoly.map (algebraMap ℝ ℂ)).natDegree = 2 := by
      rw [Polynomial.natDegree_map, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [hmap] at hp_deg ⊢
    let p : Polynomial ℂ := Polynomial.X ^ 2 + Polynomial.X + 1
    have hp_ne : p ≠ 0 := by
      intro h0
      have h00 := congrArg (fun q : Polynomial ℂ ↦ q.eval 0) h0
      simp [p] at h00
    let z₁ : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
    let z₂ : ℂ := ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩
    have hz_ne : z₁ ≠ z₂ := by
      intro heq
      have him := congrArg Complex.im heq
      dsimp [z₁, z₂] at him
      have hs_pos : 0 < Real.sqrt 3 := by positivity
      linarith
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hz₁ : z₁ ∈ p.rootSet ℂ := by
      rw [Polynomial.mem_rootSet]
      refine ⟨hp_ne, ?_⟩
      simp only [p, Polynomial.aeval_def, Polynomial.eval₂_add,
        Polynomial.eval₂_X, Polynomial.eval₂_one, sq]
      apply Complex.ext <;> simp [z₁] <;> ring_nf; linarith
    have hz₂ : z₂ ∈ p.rootSet ℂ := by
      rw [Polynomial.mem_rootSet]
      refine ⟨hp_ne, ?_⟩
      simp only [p, Polynomial.aeval_def, Polynomial.eval₂_add,
        Polynomial.eval₂_X, Polynomial.eval₂_one, sq]
      apply Complex.ext <;> simp [z₂] <;> ring_nf; linarith
    have hsub : ({z₁, z₂} : Finset ℂ) ⊆ (p.rootSet ℂ).toFinset := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Set.mem_toFinset]
      rcases hz with rfl | rfl
      · exact hz₁
      · exact hz₂
    have hge : 2 ≤ Fintype.card (p.rootSet ℂ) := by
      rw [← Set.toFinset_card]
      calc
        2 = ({z₁, z₂} : Finset ℂ).card := (Finset.card_pair hz_ne).symm
        _ ≤ (p.rootSet ℂ).toFinset.card := Finset.card_le_card hsub
    exact Polynomial.separable_of_natDegree_le_card_rootSet hp_ne (hp_deg ▸ hge)
  have hsimp_ex1_sq : HasSimpleComplexSpectrum (ex1A ^ 2) := by
    have heq : ex1A = exmp1MatrixA := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ex1A, exmp1MatrixA_apply]
    rw [heq]
    exact hasSimpleComplexSpectrum_exmp1_sq
  have hctrl_ex3 : Matrix.IsControllable ex3A ex3B := by
    rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_rank]
    refine rank_eq_two_of_cols (Matrix.controllabilityMatrix ex3A ex3B) (0, 0) (0, 1) ?_
    simp [Matrix.controllabilityMatrix_apply, ex3B]
  have hspec_ex3 : ∀ lam ∈ complexSpectrum ex3A, lam = 2 ∨ lam = 1 / 2 := by
    intro lam hlam
    rw [mem_complexSpectrum_iff_isRoot_charpoly, ← Matrix.charpoly_map, Polynomial.IsRoot,
      ex3_charpoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, sub_eq_zero,
      sub_eq_zero] at hlam
    exact hlam
  have h1_not_ex3 : (1 : ℂ) ∉ complexSpectrum ex3A := by
    intro h1
    rcases hspec_ex3 1 h1 with h | h <;> norm_num at h
  have hsimp_ex3 : HasSimpleComplexSpectrum ex3A := by
    rw [hasSimpleComplexSpectrum_iff]
    have hmap : ex3A.charpoly.map (algebraMap ℝ ℂ) =
        (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (1 / 2)) := by
      rw [← Matrix.charpoly_map]
      exact ex3_charpoly
    have hp_deg : (ex3A.charpoly.map (algebraMap ℝ ℂ)).natDegree = 2 := by
      rw [Polynomial.natDegree_map, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [hmap] at hp_deg ⊢
    let p : Polynomial ℂ :=
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (1 / 2))
    have hp_ne : p ≠ 0 := by
      intro h0
      have h00 := congrArg (fun q : Polynomial ℂ ↦ q.eval 0) h0
      norm_num [p] at h00
    have hz_ne : (2 : ℂ) ≠ (1 / 2 : ℂ) := by norm_num
    have hz1 : (2 : ℂ) ∈ p.rootSet ℂ := by
      rw [Polynomial.mem_rootSet]
      exact ⟨hp_ne, by simp [p]⟩
    have hz2 : (1 / 2 : ℂ) ∈ p.rootSet ℂ := by
      rw [Polynomial.mem_rootSet]
      exact ⟨hp_ne, by simp [p]⟩
    have hsub : ({(2 : ℂ), (1 / 2 : ℂ)} : Finset ℂ) ⊆ (p.rootSet ℂ).toFinset := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Set.mem_toFinset]
      rcases hz with rfl | rfl
      · exact hz1
      · exact hz2
    have hge : 2 ≤ Fintype.card (p.rootSet ℂ) := by
      rw [← Set.toFinset_card]
      calc
        2 = ({(2 : ℂ), (1 / 2 : ℂ)} : Finset ℂ).card := (Finset.card_pair hz_ne).symm
        _ ≤ (p.rootSet ℂ).toFinset.card := Finset.card_le_card hsub
    exact Polynomial.separable_of_natDegree_le_card_rootSet hp_ne (hp_deg ▸ hge)
  have hreal_ex3 : ∀ lam ∈ complexSpectrum ex3A, lam.im = 0 := by
    intro lam hlam
    rcases hspec_ex3 lam hlam with rfl | rfl <;> norm_num
  have hrankB_ex3 : ex3B.rank = Fintype.card (Fin 2) := by
    simp [ex3B]
  have hno_root_ex3 : ∀ lam : ℂ, (Matrix.charpoly (ex3A.map (algebraMap ℝ ℂ))).IsRoot lam →
      ¬ (lam ^ (2 * 10) = 1 ∧ lam ^ 2 ≠ 1) := by
    intro lam hlam ⟨h20, _⟩
    rw [Polynomial.IsRoot, ex3_charpoly] at hlam
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hlam
    rcases hlam with rfl | rfl <;> norm_num at h20
  have hno_root_ex4 : ∀ lam : ℂ, (Matrix.charpoly (ex4A.map (algebraMap ℝ ℂ))).IsRoot lam →
      ¬ (lam ^ (3 * 5) = 1 ∧ lam ^ 3 ≠ 1) := by
    intro lam hlam ⟨h15, _⟩
    rw [Polynomial.IsRoot, ex4_charpoly] at hlam
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hlam
    rcases hlam with ((rfl | rfl) | rfl) | rfl <;> norm_num at h15
  exact ⟨isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega) (Fin 1),
    isChargeBalancedKernelBasis_canonicalChargeBalanceBasis (by omega) (Fin 2),
    ⟨ex1_isControllable, h1_not_ex1, hsimp_ex1, hsimp_ex1_sq⟩,
    ⟨hctrl_ex3, h1_not_ex3, hsimp_ex3, hreal_ex3, hrankB_ex3, hno_root_ex3⟩,
    ⟨ex4_repetitive_full_rank_and_controllable.1, hno_root_ex4⟩⟩

end NonVacuityWitness

end

end Papers.arxiv_2512_07506
