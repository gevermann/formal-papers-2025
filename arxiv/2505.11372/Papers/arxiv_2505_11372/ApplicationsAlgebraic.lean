module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad AlSharawi, Jose S. Cánovas,
   "Increasing delay as a strategy to prove stability", arXiv:2505.11372v2,
   https://arxiv.org/abs/2505.11372, DOI: https://doi.org/10.1080/10236198.2025.2508263.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.DelayExpansion
public import PaperLib.Analysis.Complex.UnitDiskStability
public import Papers.arxiv_2505_11372.Linear

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Algebraic Spectral Stability Example and Disk Rescaling (`arXiv:2505.11372v2`, Section 5)

This module formalizes the parameterized $5 \times 5$ algebraic matrix example and the general
disk-rescaling stability criterion of Ziyad AlSharawi and Jose S. Cánovas,
*Increasing delay as a strategy to prove stability* (`arXiv:2505.11372v2`), in Lean under standard
Lean axioms.

## Main declarations

- **Matrix, coefficients, and characteristic polynomial**: `ex1Matrix`, `ex1Coeffs`,
  `delayCharPoly_ex1Coeffs_zero`, `charpoly_ex1Matrix`, `charpoly_ex1Matrix_eq`.
- **Necessary Jury conditions**: `ex1_eval_zero`, `ex1_eval_one`, `ex1_neg_eval_neg_one`,
  `ex1_det`, `ex1_det_abs_lt_one_iff`, `ex1_necessary_interval_of_isSchurStable`.
- **Delay expansion vectors and stability on $I_3$**: `ex1_polyL1Norm_zero`,
  `ex1_polyL1Norm_zero_gt_two`, `ex1_V1_eq`, `ex1_V2_eq`, `ex1_V3_eq`,
  `ex1_l1Norm_V1_ge_one`, `ex1_l1Norm_V2_ge_one`, `ex1_l1Norm_V3_lt_one_iff`,
  `ex1_isSchurStable_of_mem_I3`, `ex1_roots_lt_one_of_mem_I3`.
- **Disk rescaling to radius $R > 0$**: `rescaledDelayCoeffs`,
  `delayExpandCoeffs_rescaledDelayCoeffs`, `roots_norm_lt_iff_rescaled_hasRootsInUnitDisk`,
  `roots_norm_lt_of_rescaled_l1Norm_lt_one`,
  `ex1_rescaled_R_three_halves_l1Norm_V1_lt_one_iff`, `ex1_roots_lt_three_halves`,
  `ex1_rescaled_R_five_fourths_l1Norm_V3_lt_one`, `ex1_roots_lt_five_fourths`.

## Source correspondence

Corresponds to Section 5, Example 5.1 (algebraic $5 \times 5$ matrix $A(c)$, characteristic
polynomial $p_0$, necessary Jury interval $\tilde{I}_0$, $\|p_0\|_{\ell_1} > 2$, expanded vectors
$V_1, V_2, V_3$, Schur stability on $I_3$, and disk rescaling to radii $R > 0$, $R = 3/2$, and
$R = 5/4$).
-/

public section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2505_11372

/-! ### 1. Parameterized Matrix, Coefficient Vector, and Characteristic Polynomial -/

section AlgebraicMatrix

/-- Parameterized $5 \times 5$ matrix $A(c)$ in the algebraic delay-expansion example. -/
noncomputable def ex1Matrix (c : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  ![![7 / 5, -1, -1, -1, 1],
    ![43157 / 2400, 1, 1, 2, -1],
    ![c, -2, 0, 0, 1],
    ![-139397 / 2592, 1, 1, -2, 0],
    ![c - 82564 / 2025, 0, 1, -1, 1]]

/-- Definitional formula for `ex1Matrix c`. -/
theorem ex1Matrix_def (c : ℝ) :
    ex1Matrix c =
      ![![7 / 5, -1, -1, -1, 1],
        ![43157 / 2400, 1, 1, 2, -1],
        ![c, -2, 0, 0, 1],
        ![-139397 / 2592, 1, 1, -2, 0],
        ![c - 82564 / 2025, 0, 1, -1, 1]] := by rfl

/-- Delay coefficient vector $V_0(c)$ encoding the characteristic polynomial of `ex1Matrix c`. -/
noncomputable def ex1Coeffs (c : ℝ) : Fin 5 → ℝ :=
  ![7 / 5, -3509 / 3600, 2933 / 7200, -3199 / 32400, c - 299959 / 16200]

/-- Definitional formula for `ex1Coeffs c`. -/
theorem ex1Coeffs_def (c : ℝ) :
    ex1Coeffs c =
      ![7 / 5, -3509 / 3600, 2933 / 7200, -3199 / 32400, c - 299959 / 16200] := by rfl

@[simp] theorem ex1Coeffs_zero (c : ℝ) : ex1Coeffs c 0 = 7 / 5 := by rfl
@[simp] theorem ex1Coeffs_one (c : ℝ) : ex1Coeffs c 1 = -3509 / 3600 := by rfl
@[simp] theorem ex1Coeffs_two (c : ℝ) : ex1Coeffs c 2 = 2933 / 7200 := by rfl
@[simp] theorem ex1Coeffs_three (c : ℝ) : ex1Coeffs c 3 = -3199 / 32400 := by rfl
@[simp] theorem ex1Coeffs_four (c : ℝ) : ex1Coeffs c 4 = c - 299959 / 16200 := by rfl

/-- Explicit polynomial expansion of `Dynamics.delayCharPoly (ex1Coeffs c) 0`. -/
theorem delayCharPoly_ex1Coeffs_zero (c : ℝ) :
    Dynamics.delayCharPoly (ex1Coeffs c) 0 =
      X ^ 5 - C (7 / 5) * X ^ 4 + C (3509 / 3600) * X ^ 3 -
        C (2933 / 7200) * X ^ 2 + C (3199 / 32400) * X + C (299959 / 16200 - c) := by
  rw [Dynamics.delayCharPoly_def, Dynamics.delayExpandCoeffs_zero, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, Nat.reduceSub, pow_one,
    pow_zero, mul_one, ex1Coeffs_zero, ex1Coeffs_one, ex1Coeffs_two, ex1Coeffs_three,
    ex1Coeffs_four, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
    show (-3509 / 3600 : ℝ) = -(3509 / 3600) by ring,
    show (-3199 / 32400 : ℝ) = -(3199 / 32400) by ring, map_neg, map_sub]
  ring

private lemma charmatrix_entry {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (A : Matrix n n R) (i j : n) :
    Matrix.charmatrix A i j = (if i = j then X else 0) - C (A i j) := by
  simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply]

private lemma ex1_minor_det_eq {c : ℝ} {r : Fin 5} (M : Matrix (Fin 4) (Fin 4) ℝ[X]) {p : ℝ[X]}
    (hM : ∀ i j, (if Fin.succAbove r i = j.succ then X else 0) -
        C (ex1Matrix c (Fin.succAbove r i) j.succ) = M i j)
    (hp :
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) = p) :
    ((Matrix.charmatrix (ex1Matrix c)).submatrix (Fin.succAbove r) Fin.succ).det = p := by
  have heq : (Matrix.charmatrix (ex1Matrix c)).submatrix (Fin.succAbove r) Fin.succ = M := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.submatrix_apply, charmatrix_entry]
    exact hM i j
  rw [heq, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, pow_zero, pow_one,
    show (-1 : ℝ[X]) ^ (2 : ℕ) = 1 by ring, show (-1 : ℝ[X]) ^ (3 : ℕ) = -1 by ring,
    show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl,
    show (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 from rfl,
    show (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 from rfl,
    show (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 from rfl]
  norm_num [Fin.lt_def]
  rw [← hp]
  ring

private lemma ex1_charmatrix_minor0 (c : ℝ) :
    ((Matrix.charmatrix (ex1Matrix c)).submatrix (Fin.succAbove 0) Fin.succ).det =
      X ^ 4 - 4 * X ^ 2 + 7 * X - 6 :=
  ex1_minor_det_eq
    ![![X - 1, -1, -2, 1], ![2, X, 0, -1], ![-1, -1, X + 2, 0], ![0, -1, 1, X - 1]]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [ex1Matrix, Fin.succAbove, map_ofNat])
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

private lemma ex1_charmatrix_minor1 (c : ℝ) :
    ((Matrix.charmatrix (ex1Matrix c)).submatrix (Fin.succAbove 1) Fin.succ).det =
      X ^ 3 - 5 * X + 5 :=
  ex1_minor_det_eq
    ![![1, 1, 1, -1], ![2, X, 0, -1], ![-1, -1, X + 2, 0], ![0, -1, 1, X - 1]]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [ex1Matrix, Fin.succAbove, map_ofNat])
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

private lemma ex1_charmatrix_minor2 (c : ℝ) :
    ((Matrix.charmatrix (ex1Matrix c)).submatrix (Fin.succAbove 2) Fin.succ).det =
      -X ^ 3 - X ^ 2 + 4 * X - 1 :=
  ex1_minor_det_eq
    ![![1, 1, 1, -1], ![X - 1, -1, -2, 1], ![-1, -1, X + 2, 0], ![0, -1, 1, X - 1]]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [ex1Matrix, Fin.succAbove, map_ofNat])
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

private lemma ex1_charmatrix_minor3 (c : ℝ) :
    ((Matrix.charmatrix (ex1Matrix c)).submatrix (Fin.succAbove 3) Fin.succ).det =
      X ^ 3 + X ^ 2 - 5 * X + 3 :=
  ex1_minor_det_eq
    ![![1, 1, 1, -1], ![X - 1, -1, -2, 1], ![2, X, 0, -1], ![0, -1, 1, X - 1]]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [ex1Matrix, Fin.succAbove, map_ofNat])
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

private lemma ex1_charmatrix_minor4 (c : ℝ) :
    ((Matrix.charmatrix (ex1Matrix c)).submatrix (Fin.succAbove 4) Fin.succ).det =
      X ^ 3 + X ^ 2 - 4 * X + 2 :=
  ex1_minor_det_eq
    ![![1, 1, 1, -1], ![X - 1, -1, -2, 1], ![2, X, 0, -1], ![-1, -1, X + 2, 0]]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [ex1Matrix, Fin.succAbove, map_ofNat])
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

/-- The characteristic polynomial of `ex1Matrix c` equals the degree-5 delay characteristic
polynomial `Dynamics.delayCharPoly (ex1Coeffs c) 0`. -/
theorem charpoly_ex1Matrix (c : ℝ) :
    (ex1Matrix c).charpoly = Dynamics.delayCharPoly (ex1Coeffs c) 0 := by
  rw [Matrix.charpoly, Matrix.det_succ_column_zero, Fin.sum_univ_five,
    ex1_charmatrix_minor0, ex1_charmatrix_minor1, ex1_charmatrix_minor2,
    ex1_charmatrix_minor3, ex1_charmatrix_minor4, delayCharPoly_ex1Coeffs_zero]
  have hc0 : Matrix.charmatrix (ex1Matrix c) 0 0 = X - C (7 / 5 : ℝ) := by
    rw [charmatrix_entry]; simp [ex1Matrix]
  have hc1 : Matrix.charmatrix (ex1Matrix c) 1 0 = -C (43157 / 2400 : ℝ) := by
    rw [charmatrix_entry]; simp [ex1Matrix]
  have hc2 : Matrix.charmatrix (ex1Matrix c) 2 0 = -C c := by
    rw [charmatrix_entry]; simp [ex1Matrix]
  have hc3 : Matrix.charmatrix (ex1Matrix c) 3 0 = C (139397 / 2592 : ℝ) := by
    rw [charmatrix_entry]
    simp [ex1Matrix, show (-139397 / 2592 : ℝ) = -(139397 / 2592) by ring]
  have hc4 : Matrix.charmatrix (ex1Matrix c) 4 0 = -C (c - 82564 / 2025 : ℝ) := by
    rw [charmatrix_entry]; simp [ex1Matrix]
  rw [hc0, hc1, hc2, hc3, hc4]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
    pow_zero, pow_one,
    show (-1 : ℝ[X]) ^ (2 : ℕ) = 1 by ring,
    show (-1 : ℝ[X]) ^ (3 : ℕ) = -1 by ring,
    show (-1 : ℝ[X]) ^ (4 : ℕ) = 1 by ring]
  calc
    1 * (X - C (7 / 5 : ℝ)) * (X ^ 4 - 4 * X ^ 2 + 7 * X - 6) +
        -1 * -C (43157 / 2400 : ℝ) * (X ^ 3 - 5 * X + 5) +
        1 * -C c * (-X ^ 3 - X ^ 2 + 4 * X - 1) +
        -1 * C (139397 / 2592 : ℝ) * (X ^ 3 + X ^ 2 - 5 * X + 3) +
        1 * -C (c - 82564 / 2025 : ℝ) * (X ^ 3 + X ^ 2 - 4 * X + 2)
      = X ^ 5 - C (7 / 5 : ℝ) * X ^ 4 +
          C (-4 + 43157 / 2400 - 139397 / 2592 + 82564 / 2025 : ℝ) * X ^ 3 +
          C (7 + 4 * (7 / 5) - 139397 / 2592 + 82564 / 2025 : ℝ) * X ^ 2 +
          C (-6 - 7 * (7 / 5) - 5 * (43157 / 2400) + 5 * (139397 / 2592) -
            4 * (82564 / 2025) : ℝ) * X +
          C (6 * (7 / 5) + 5 * (43157 / 2400) - 3 * (139397 / 2592) +
            2 * (82564 / 2025) - c : ℝ) := by
        simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
        ring
    _ = X ^ 5 - C (7 / 5 : ℝ) * X ^ 4 + C (3509 / 3600 : ℝ) * X ^ 3 -
          C (2933 / 7200 : ℝ) * X ^ 2 + C (3199 / 32400 : ℝ) * X +
          C (299959 / 16200 - c : ℝ) := by
        rw [show (-4 + 43157 / 2400 - 139397 / 2592 + 82564 / 2025 : ℝ) = 3509 / 3600 by
              norm_num,
          show (7 + 4 * (7 / 5) - 139397 / 2592 + 82564 / 2025 : ℝ) = -(2933 / 7200) by
              norm_num,
          show (-6 - 7 * (7 / 5) - 5 * (43157 / 2400) + 5 * (139397 / 2592) -
            4 * (82564 / 2025) : ℝ) = 3199 / 32400 by norm_num,
          show (6 * (7 / 5) + 5 * (43157 / 2400) - 3 * (139397 / 2592) +
            2 * (82564 / 2025) - c : ℝ) = 299959 / 16200 - c by ring]
        simp only [map_neg]
        ring

/-- Explicit closed form of the characteristic polynomial of `ex1Matrix c`. -/
theorem charpoly_ex1Matrix_eq (c : ℝ) :
    (ex1Matrix c).charpoly =
      X ^ 5 - C (7 / 5) * X ^ 4 + C (3509 / 3600) * X ^ 3 -
        C (2933 / 7200) * X ^ 2 + C (3199 / 32400) * X + C (299959 / 16200 - c) := by
  rw [charpoly_ex1Matrix, delayCharPoly_ex1Coeffs_zero]

end AlgebraicMatrix

/-! ### 2. Necessary Jury Conditions and Parameter Interval -/

section NecessaryConditions

/-- Constant term $p_0(0) = \frac{299959}{16200} - c$. -/
theorem ex1_eval_zero (c : ℝ) :
    (Dynamics.delayCharPoly (ex1Coeffs c) 0).eval 0 = 299959 / 16200 - c := by
  rw [delayCharPoly_ex1Coeffs_zero]; simp

/-- Evaluation $p_0(1) = \frac{45077}{2400} - c$. -/
theorem ex1_eval_one (c : ℝ) :
    (Dynamics.delayCharPoly (ex1Coeffs c) 0).eval 1 = 45077 / 2400 - c := by
  rw [delayCharPoly_ex1Coeffs_zero]; simp; ring

/-- Evaluation $-p_0(-1) = c - \frac{948359}{64800}$. -/
theorem ex1_neg_eval_neg_one (c : ℝ) :
    -(Dynamics.delayCharPoly (ex1Coeffs c) 0).eval (-1) = c - 948359 / 64800 := by
  rw [delayCharPoly_ex1Coeffs_zero]; simp; ring

/-- Exact determinant of `ex1Matrix c`: $\det A(c) = c - \frac{299959}{16200} = -p_0(0)$. -/
theorem ex1_det (c : ℝ) : (ex1Matrix c).det = c - 299959 / 16200 := by
  have h := Matrix.det_eq_sign_charpoly_coeff (ex1Matrix c)
  rw [Fintype.card_fin, Polynomial.coeff_zero_eq_eval_zero, charpoly_ex1Matrix,
    ex1_eval_zero] at h
  rw [h]; ring

/-- Necessary determinant condition $|\det A(c)| < 1 \iff c \in (\frac{283759}{16200},
\frac{316159}{16200})$. -/
theorem ex1_det_abs_lt_one_iff (c : ℝ) :
    |(ex1Matrix c).det| < 1 ↔ c ∈ Set.Ioo (283759 / 16200 : ℝ) (316159 / 16200) := by
  rw [ex1_det, abs_lt, Set.mem_Ioo]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Necessary parameter interval for Schur stability of `ex1Matrix c`:
$c \in (\frac{283759}{16200}, \frac{45077}{2400})$. -/
theorem ex1_necessary_interval_of_isSchurStable {c : ℝ} (h : (ex1Matrix c).IsSchurStable) :
    c ∈ Set.Ioo (283759 / 16200 : ℝ) (45077 / 2400) := by
  have hdisk : (Dynamics.delayCharPoly (ex1Coeffs c) 0).HasRootsInUnitDisk := by
    rw [← charpoly_ex1Matrix]
    exact Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk.mp h
  have hmon := Dynamics.monic_delayCharPoly (ex1Coeffs c) 0
  have hdeg := Dynamics.natDegree_delayCharPoly (ex1Coeffs c) 0
  obtain ⟨h0, h1, _⟩ := hasRootsInUnitDisk_necessary_conditions hmon (by omega) hdisk
  rw [ex1_eval_zero, abs_lt] at h0
  rw [ex1_eval_one] at h1
  exact ⟨by linarith, by linarith⟩

end NecessaryConditions

/-! ### 3. Polynomial $\ell_1$-Norm, Expansion Vectors $V_1, V_2, V_3$, and Stability on $I_3$ -/

section DelayExpansionComputations

/-- Exact $\ell_1$-norm of the initial characteristic polynomial $p_0$. -/
theorem ex1_polyL1Norm_zero (c : ℝ) :
    (Dynamics.delayCharPoly (ex1Coeffs c) 0).l1Norm =
      251477 / 64800 + |c - 299959 / 16200| := by
  rw [Dynamics.l1Norm_delayCharPoly, Dynamics.delayExpandCoeffs_zero, Dynamics.l1Norm_def,
    Fin.sum_univ_five]
  simp only [ex1Coeffs_zero, ex1Coeffs_one, ex1Coeffs_two, ex1Coeffs_three, ex1Coeffs_four]
  have hconst :
      (1 : ℝ) + (|(7 / 5 : ℝ)| + |-3509 / 3600| + |2933 / 7200| + |-3199 / 32400|) =
        251477 / 64800 := by
    norm_num
  linarith

/-- The direct Rouché criterion $\|p_0\|_{\ell_1} < 2$ fails for all $c \in \mathbb{R}$. -/
theorem ex1_polyL1Norm_zero_gt_two (c : ℝ) :
    2 < (Dynamics.delayCharPoly (ex1Coeffs c) 0).l1Norm := by
  rw [ex1_polyL1Norm_zero]
  linarith [abs_nonneg (c - 299959 / 16200)]

private lemma fin5_eq_of_entries {α : Type*} {u v : Fin 5 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) (h4 : u 4 = v 4) :
    u = v := by
  ext j; fin_cases j <;> assumption

private lemma delayExpandCoeffs_succ_fin5 (a : Fin 5 → ℝ) (m : ℕ) :
    Dynamics.delayExpandCoeffs a (m + 1) =
      ![a 0 * Dynamics.delayExpandCoeffs a m 0 + Dynamics.delayExpandCoeffs a m 1,
        a 1 * Dynamics.delayExpandCoeffs a m 0 + Dynamics.delayExpandCoeffs a m 2,
        a 2 * Dynamics.delayExpandCoeffs a m 0 + Dynamics.delayExpandCoeffs a m 3,
        a 3 * Dynamics.delayExpandCoeffs a m 0 + Dynamics.delayExpandCoeffs a m 4,
        a 4 * Dynamics.delayExpandCoeffs a m 0] := by
  refine fin5_eq_of_entries ?_ ?_ ?_ ?_ ?_
  · exact Dynamics.delayExpandCoeffs_succ_castSucc a m (0 : Fin 4)
  · exact Dynamics.delayExpandCoeffs_succ_castSucc a m (1 : Fin 4)
  · exact Dynamics.delayExpandCoeffs_succ_castSucc a m (2 : Fin 4)
  · exact Dynamics.delayExpandCoeffs_succ_castSucc a m (3 : Fin 4)
  · exact Dynamics.delayExpandCoeffs_succ_last a m

/-- First expanded coefficient vector $V_1(c) = J_0^\top V_0(c)$. -/
theorem ex1_V1_eq (c : ℝ) :
    Dynamics.delayExpandCoeffs (ex1Coeffs c) 1 =
      ![3547 / 3600, -3829 / 4000, 152789 / 324000, c - 3021983 / 162000,
        7 / 5 * c - 2099713 / 81000] := by
  rw [delayExpandCoeffs_succ_fin5, Dynamics.delayExpandCoeffs_zero]
  refine fin5_eq_of_entries ?_ ?_ ?_ ?_ ?_ <;>
    simp only [ex1Coeffs_zero, ex1Coeffs_one, ex1Coeffs_two, ex1Coeffs_three, ex1Coeffs_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

/-- Second expanded coefficient vector $V_2(c) = (J_0^\top)^2 V_0(c)$. -/
theorem ex1_V2_eq (c : ℝ) :
    Dynamics.delayExpandCoeffs (ex1Coeffs c) 2 =
      ![15197 / 36000, -2111621 / 4320000, c - 157704643 / 8640000,
        7 / 5 * c - 3034933573 / 116640000,
        3547 / 3600 * c - 1063954573 / 58320000] := by
  rw [delayExpandCoeffs_succ_fin5, ex1_V1_eq]
  refine fin5_eq_of_entries ?_ ?_ ?_ ?_ ?_ <;>
    simp only [ex1Coeffs_zero, ex1Coeffs_one, ex1Coeffs_two, ex1Coeffs_three, ex1Coeffs_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

/-- Third expanded coefficient vector $V_3(c) = (J_0^\top)^3 V_0(c)$. -/
theorem ex1_V3_eq (c : ℝ) :
    Dynamics.delayExpandCoeffs (ex1Coeffs c) 3 =
      ![17659 / 172800, c - 1209447959 / 64800000,
        7 / 5 * c - 60297516251 / 2332800000,
        3547 / 3600 * c - 21327706663 / 1166400000,
        15197 / 36000 * c - 4558476923 / 583200000] := by
  rw [delayExpandCoeffs_succ_fin5, ex1_V2_eq]
  refine fin5_eq_of_entries ?_ ?_ ?_ ?_ ?_ <;>
    simp only [ex1Coeffs_zero, ex1Coeffs_one, ex1Coeffs_two, ex1Coeffs_three, ex1Coeffs_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

/-- The first expansion step satisfies $\|V_1(c)\|_1 \ge 1$ for every $c \in \mathbb{R}$. -/
theorem ex1_l1Norm_V1_ge_one (c : ℝ) :
    1 ≤ Dynamics.l1Norm (Dynamics.delayExpandCoeffs (ex1Coeffs c) 1) := by
  rw [ex1_V1_eq, Dynamics.l1Norm_def, Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hconst : (1 : ℝ) ≤ |(3547 / 3600 : ℝ)| + |-3829 / 4000| + |152789 / 324000| := by
    norm_num
  linarith [abs_nonneg (c - 3021983 / 162000), abs_nonneg (7 / 5 * c - 2099713 / 81000)]

/-- The second expansion step satisfies $\|V_2(c)\|_1 \ge 1$ for every $c \in \mathbb{R}$. -/
theorem ex1_l1Norm_V2_ge_one (c : ℝ) :
    1 ≤ Dynamics.l1Norm (Dynamics.delayExpandCoeffs (ex1Coeffs c) 2) := by
  rw [ex1_V2_eq, Dynamics.l1Norm_def, Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h01 : |(15197 / 36000 : ℝ)| + |-2111621 / 4320000| = 3935261 / 4320000 := by norm_num
  have h2 := le_abs_self (c - 157704643 / 8640000)
  have h3a := neg_le_abs (7 / 5 * c - 3034933573 / 116640000)
  have h3b := abs_nonneg (7 / 5 * c - 3034933573 / 116640000)
  have h4 := abs_nonneg (3547 / 3600 * c - 1063954573 / 58320000)
  linarith

private lemma abs_affine_convex_lt {a b c cL cR : ℝ}
    (hL : cL < c) (hR : c < cR) (hneg : a * cL + b < 0) (hpos : 0 < a * cR + b) :
    |a * c + b| <
      ((cR - c) / (cR - cL)) * (-(a * cL + b)) + ((c - cL) / (cR - cL)) * (a * cR + b) := by
  have hden : 0 < cR - cL := by linarith
  have ht1 : 0 < (cR - c) / (cR - cL) := div_pos (by linarith) hden
  have ht2 : 0 < (c - cL) / (cR - cL) := div_pos (by linarith) hden
  have hcomb : a * c + b =
      ((cR - c) / (cR - cL)) * (a * cL + b) + ((c - cL) / (cR - cL)) * (a * cR + b) := by
    field_simp [hden.ne']; ring
  rw [hcomb, abs_lt]
  constructor <;> nlinarith

private lemma abs_affine_convex_le {a b c cL cR : ℝ}
    (hL : cL ≤ c) (hR : c ≤ cR) (hLR : cL < cR) :
    |a * c + b| ≤
      ((cR - c) / (cR - cL)) * |a * cL + b| + ((c - cL) / (cR - cL)) * |a * cR + b| := by
  have hden : 0 < cR - cL := by linarith
  have ht1 : 0 ≤ (cR - c) / (cR - cL) := div_nonneg (by linarith) hden.le
  have ht2 : 0 ≤ (c - cL) / (cR - cL) := div_nonneg (by linarith) hden.le
  have hcomb : a * c + b =
      ((cR - c) / (cR - cL)) * (a * cL + b) + ((c - cL) / (cR - cL)) * (a * cR + b) := by
    field_simp [hden.ne']; ring
  rw [hcomb]
  calc |((cR - c) / (cR - cL)) * (a * cL + b) + ((c - cL) / (cR - cL)) * (a * cR + b)|
      ≤ |((cR - c) / (cR - cL)) * (a * cL + b)| + |((c - cL) / (cR - cL)) * (a * cR + b)| :=
        abs_add_le _ _
    _ = ((cR - c) / (cR - cL)) * |a * cL + b| + ((c - cL) / (cR - cL)) * |a * cR + b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht2]

private lemma abs_sum_four_lt_one_iff {c0 a1 b1 a2 b2 a3 b3 a4 b4 cL cR c : ℝ}
    (ha : 0 < a1 + a2 + a3 + a4)
    (hL : c0 - ((a1 * cL + b1) + (a2 * cL + b2) + (a3 * cL + b3) + (a4 * cL + b4)) = 1)
    (hR : c0 + ((a1 * cR + b1) + (a2 * cR + b2) + (a3 * cR + b3) + (a4 * cR + b4)) = 1)
    (hn1 : a1 * cL + b1 < 0) (hp1 : 0 < a1 * cR + b1)
    (hn2 : a2 * cL + b2 < 0) (hp2 : 0 < a2 * cR + b2)
    (hn3 : a3 * cL + b3 < 0) (hp3 : 0 < a3 * cR + b3)
    (hn4 : a4 * cL + b4 < 0) (hp4 : 0 < a4 * cR + b4) :
    c0 + |a1 * c + b1| + |a2 * c + b2| + |a3 * c + b3| + |a4 * c + b4| < 1 ↔
      c ∈ Set.Ioo cL cR := by
  rw [Set.mem_Ioo]
  constructor
  · intro hl1
    exact ⟨by nlinarith [neg_le_abs (a1 * c + b1), neg_le_abs (a2 * c + b2),
        neg_le_abs (a3 * c + b3), neg_le_abs (a4 * c + b4)],
      by nlinarith [le_abs_self (a1 * c + b1), le_abs_self (a2 * c + b2),
        le_abs_self (a3 * c + b3), le_abs_self (a4 * c + b4)]⟩
  · intro ⟨hLc, hcR⟩
    have hden : cR - cL ≠ 0 := by linarith
    let t1 : ℝ := (cR - c) / (cR - cL)
    let t2 : ℝ := (c - cL) / (cR - cL)
    have ht : t1 + t2 = 1 := by dsimp [t1, t2]; field_simp [hden]; ring
    have h1 : |a1 * c + b1| < t1 * -(a1 * cL + b1) + t2 * (a1 * cR + b1) :=
      abs_affine_convex_lt hLc hcR hn1 hp1
    have h2 : |a2 * c + b2| < t1 * -(a2 * cL + b2) + t2 * (a2 * cR + b2) :=
      abs_affine_convex_lt hLc hcR hn2 hp2
    have h3 : |a3 * c + b3| < t1 * -(a3 * cL + b3) + t2 * (a3 * cR + b3) :=
      abs_affine_convex_lt hLc hcR hn3 hp3
    have h4 : |a4 * c + b4| < t1 * -(a4 * cL + b4) + t2 * (a4 * cR + b4) :=
      abs_affine_convex_lt hLc hcR hn4 hp4
    have hsum :
        c0 + (t1 * -(a1 * cL + b1) + t2 * (a1 * cR + b1)) +
          (t1 * -(a2 * cL + b2) + t2 * (a2 * cR + b2)) +
          (t1 * -(a3 * cL + b3) + t2 * (a3 * cR + b3)) +
          (t1 * -(a4 * cL + b4) + t2 * (a4 * cR + b4)) = 1 := by
      linear_combination t1 * hL + t2 * hR + (1 - c0) * ht
    linarith

private lemma abs_sum_two_lt_one_iff {c0 a1 b1 a2 b2 cL cR c : ℝ}
    (ha : 0 < a1 + a2)
    (hL : c0 - ((a1 * cL + b1) + (a2 * cL + b2)) = 1)
    (hR : c0 + ((a1 * cR + b1) + (a2 * cR + b2)) = 1)
    (hn1 : a1 * cL + b1 < 0) (hp1 : 0 < a1 * cR + b1)
    (hn2 : a2 * cL + b2 < 0) (hp2 : 0 < a2 * cR + b2) :
    c0 + |a1 * c + b1| + |a2 * c + b2| < 1 ↔ c ∈ Set.Ioo cL cR := by
  rw [Set.mem_Ioo]
  constructor
  · intro hl1
    exact ⟨by nlinarith [neg_le_abs (a1 * c + b1), neg_le_abs (a2 * c + b2)],
      by nlinarith [le_abs_self (a1 * c + b1), le_abs_self (a2 * c + b2)]⟩
  · intro ⟨hLc, hcR⟩
    have hden : cR - cL ≠ 0 := by linarith
    let t1 : ℝ := (cR - c) / (cR - cL)
    let t2 : ℝ := (c - cL) / (cR - cL)
    have ht : t1 + t2 = 1 := by dsimp [t1, t2]; field_simp [hden]; ring
    have h1 : |a1 * c + b1| < t1 * -(a1 * cL + b1) + t2 * (a1 * cR + b1) :=
      abs_affine_convex_lt hLc hcR hn1 hp1
    have h2 : |a2 * c + b2| < t1 * -(a2 * cL + b2) + t2 * (a2 * cR + b2) :=
      abs_affine_convex_lt hLc hcR hn2 hp2
    have hsum :
        c0 + (t1 * -(a1 * cL + b1) + t2 * (a1 * cR + b1)) +
          (t1 * -(a2 * cL + b2) + t2 * (a2 * cR + b2)) = 1 := by
      linear_combination t1 * hL + t2 * hR + (1 - c0) * ht
    linarith

private lemma abs_sum_four_lt_one_of_Icc {c0 a1 b1 a2 b2 a3 b3 a4 b4 cL cR c : ℝ}
    (hLR : cL < cR) (hc : c ∈ Set.Icc cL cR)
    (hvalL : c0 + |a1 * cL + b1| + |a2 * cL + b2| + |a3 * cL + b3| + |a4 * cL + b4| < 1)
    (hvalR : c0 + |a1 * cR + b1| + |a2 * cR + b2| + |a3 * cR + b3| + |a4 * cR + b4| < 1) :
    c0 + |a1 * c + b1| + |a2 * c + b2| + |a3 * c + b3| + |a4 * c + b4| < 1 := by
  have hden : 0 < cR - cL := by linarith
  let t1 : ℝ := (cR - c) / (cR - cL)
  let t2 : ℝ := (c - cL) / (cR - cL)
  have ht1 : 0 ≤ t1 := div_nonneg (by linarith [hc.2]) hden.le
  have ht2 : 0 ≤ t2 := div_nonneg (by linarith [hc.1]) hden.le
  have ht : t1 + t2 = 1 := by dsimp [t1, t2]; field_simp [hden.ne']; ring
  have h1 : |a1 * c + b1| ≤ t1 * |a1 * cL + b1| + t2 * |a1 * cR + b1| :=
    abs_affine_convex_le hc.1 hc.2 hLR
  have h2 : |a2 * c + b2| ≤ t1 * |a2 * cL + b2| + t2 * |a2 * cR + b2| :=
    abs_affine_convex_le hc.1 hc.2 hLR
  have h3 : |a3 * c + b3| ≤ t1 * |a3 * cL + b3| + t2 * |a3 * cR + b3| :=
    abs_affine_convex_le hc.1 hc.2 hLR
  have h4 : |a4 * c + b4| ≤ t1 * |a4 * cL + b4| + t2 * |a4 * cR + b4| :=
    abs_affine_convex_le hc.1 hc.2 hLR
  have hpos :
      0 < t1 * (1 - (c0 + |a1 * cL + b1| + |a2 * cL + b2| + |a3 * cL + b3| + |a4 * cL + b4|)) +
        t2 * (1 - (c0 + |a1 * cR + b1| + |a2 * cR + b2| + |a3 * cR + b3| + |a4 * cR + b4|)) := by
    rcases lt_or_eq_of_le ht1 with h | h <;> nlinarith
  have hlin :
      t1 * (1 - (c0 + |a1 * cL + b1| + |a2 * cL + b2| + |a3 * cL + b3| + |a4 * cL + b4|)) +
        t2 * (1 - (c0 + |a1 * cR + b1| + |a2 * cR + b2| + |a3 * cR + b3| + |a4 * cR + b4|)) =
      1 - (c0 + (t1 * |a1 * cL + b1| + t2 * |a1 * cR + b1|) +
        (t1 * |a2 * cL + b2| + t2 * |a2 * cR + b2|) +
        (t1 * |a3 * cL + b3| + t2 * |a3 * cR + b3|) +
        (t1 * |a4 * cL + b4| + t2 * |a4 * cR + b4|)) := by
    linear_combination (1 - c0) * ht
  linarith

/-- Exact characterization of the third-step contraction region:
$\|V_3(c)\|_1 < 1 \iff c \in (\frac{860489737}{46994400}, \frac{45077}{2400})$. -/
theorem ex1_l1Norm_V3_lt_one_iff (c : ℝ) :
    Dynamics.l1Norm (Dynamics.delayExpandCoeffs (ex1Coeffs c) 3) < 1 ↔
      c ∈ Set.Ioo (860489737 / 46994400 : ℝ) (45077 / 2400) := by
  rw [ex1_V3_eq, Dynamics.l1Norm_def, Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show |(17659 / 172800 : ℝ)| = 17659 / 172800 by norm_num,
    show c - 1209447959 / 64800000 = 1 * c + -1209447959 / 64800000 by ring,
    show 7 / 5 * c - 60297516251 / 2332800000 = 7 / 5 * c + -60297516251 / 2332800000 by ring,
    show 3547 / 3600 * c - 21327706663 / 1166400000 =
      3547 / 3600 * c + -21327706663 / 1166400000 by ring,
    show 15197 / 36000 * c - 4558476923 / 583200000 =
      15197 / 36000 * c + -4558476923 / 583200000 by ring]
  exact abs_sum_four_lt_one_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- For every $c \in I_3 = (\frac{860489737}{46994400}, \frac{45077}{2400})$, the matrix
`ex1Matrix c` is Schur stable. -/
theorem ex1_isSchurStable_of_mem_I3 {c : ℝ}
    (hc : c ∈ Set.Ioo (860489737 / 46994400 : ℝ) (45077 / 2400)) :
    (ex1Matrix c).IsSchurStable := by
  have hl1 : Dynamics.l1Norm (Dynamics.delayExpandCoeffs (ex1Coeffs c) 3) < 1 :=
    (ex1_l1Norm_V3_lt_one_iff c).mpr hc
  have hdisk3 := Dynamics.hasRootsInUnitDisk_delayCharPoly_of_l1Norm_lt_one hl1
  rw [Dynamics.delayCharPoly_eq_mul, Polynomial.hasRootsInUnitDisk_mul_iff] at hdisk3
  rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, charpoly_ex1Matrix]
  exact hdisk3.1

/-- For every $c \in I_3$, every complex root of `(ex1Matrix c).charpoly` lies in the open unit
disk. -/
theorem ex1_roots_lt_one_of_mem_I3 {c : ℝ}
    (hc : c ∈ Set.Ioo (860489737 / 46994400 : ℝ) (45077 / 2400)) {z : ℂ}
    (hz : Polynomial.aeval z (ex1Matrix c).charpoly = 0) : ‖z‖ < 1 :=
  (Polynomial.hasRootsInUnitDisk_iff.mp
    (Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk.mp
      (ex1_isSchurStable_of_mem_I3 hc))) z hz

end DelayExpansionComputations

/-! ### 4. Disk Rescaling to Radius $R > 0$ -/

section DiskRescaling

/-- Rescaled delay coefficients $a_j / R^{j+1}$ corresponding to the monic rescaled polynomial
$R^{-(k+1)} p_0(R x)$. -/
noncomputable def rescaledDelayCoeffs {k : ℕ} (R : ℝ) (a : Fin (k + 1) → ℝ) :
    Fin (k + 1) → ℝ :=
  fun j ↦ a j / R ^ (j.1 + 1)

/-- Definitional formula for `rescaledDelayCoeffs`. -/
theorem rescaledDelayCoeffs_def {k : ℕ} (R : ℝ) (a : Fin (k + 1) → ℝ) :
    rescaledDelayCoeffs R a = fun j ↦ a j / R ^ (j.1 + 1) := by rfl

@[simp]
theorem rescaledDelayCoeffs_apply {k : ℕ} (R : ℝ) (a : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    rescaledDelayCoeffs R a j = a j / R ^ (j.1 + 1) := by rfl

/-- Scaling equivariance of iterated delay-expansion coefficients:
$b_m(a_R)_j = b_m(a)_j / R^{j + 1 + m}$. -/
theorem delayExpandCoeffs_rescaledDelayCoeffs {k : ℕ} (R : ℝ) (a : Fin (k + 1) → ℝ)
    (m : ℕ) (j : Fin (k + 1)) :
    Dynamics.delayExpandCoeffs (rescaledDelayCoeffs R a) m j =
      Dynamics.delayExpandCoeffs a m j / R ^ (j.1 + 1 + m) := by
  induction m generalizing j with
  | zero =>
    simp [Dynamics.delayExpandCoeffs_zero, rescaledDelayCoeffs_apply]
  | succ m ih =>
    refine Fin.lastCases ?_ (fun p ↦ ?_) j
    · rw [Dynamics.delayExpandCoeffs_succ_last, Dynamics.delayExpandCoeffs_succ_last,
        rescaledDelayCoeffs_apply, ih 0, div_mul_div_comm, ← pow_add]
      have hexp : (Fin.last k).1 + 1 + ((0 : Fin (k + 1)).1 + 1 + m) =
          (Fin.last k).1 + 1 + (m + 1) := by simp; omega
      rw [hexp]
    · rw [Dynamics.delayExpandCoeffs_succ_castSucc, Dynamics.delayExpandCoeffs_succ_castSucc,
        rescaledDelayCoeffs_apply, ih 0, ih p.succ, div_mul_div_comm, ← pow_add]
      have h1 : p.castSucc.1 + 1 + ((0 : Fin (k + 1)).1 + 1 + m) =
          p.castSucc.1 + 1 + (m + 1) := by simp; omega
      have h2 : p.succ.1 + 1 + m = p.castSucc.1 + 1 + (m + 1) := by simp; omega
      rw [h1, h2, ← add_div]

private lemma pow_mul_aeval_delayCharPoly_rescaled {k : ℕ} {R : ℝ} (hR : R ≠ 0)
    (a : Fin (k + 1) → ℝ) (w : ℂ) :
    (R : ℂ) ^ (k + 1) *
        Polynomial.aeval w (Dynamics.delayCharPoly (rescaledDelayCoeffs R a) 0) =
      Polynomial.aeval ((R : ℂ) * w) (Dynamics.delayCharPoly a 0) := by
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  rw [Dynamics.delayCharPoly_def, Dynamics.delayCharPoly_def,
    Dynamics.delayExpandCoeffs_zero, Dynamics.delayExpandCoeffs_zero]
  simp only [map_sub, map_pow, map_sum, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap,
    rescaledDelayCoeffs_apply, Complex.ofReal_div, Complex.ofReal_pow, mul_sub, Finset.mul_sum]
  congr 1
  · rw [mul_pow]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hRpow : (R : ℂ) ^ (k + 1) = (R : ℂ) ^ (j.1 + 1) * (R : ℂ) ^ (k - j.1) := by
      rw [← pow_add]; congr 1; omega
    have hpow : (R : ℂ) ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ hRC
    rw [mul_pow, hRpow]
    field_simp [hpow]

/-- Disk-rescaling equivalence: all complex roots of $p_0$ lie in the open disk of radius $R > 0$
if and only if the rescaled delay characteristic polynomial has all roots in the unit disk. -/
theorem roots_norm_lt_iff_rescaled_hasRootsInUnitDisk {k : ℕ} {R : ℝ} (hR : 0 < R)
    (a : Fin (k + 1) → ℝ) :
    (∀ z : ℂ, Polynomial.aeval z (Dynamics.delayCharPoly a 0) = 0 → ‖z‖ < R) ↔
      (Dynamics.delayCharPoly (rescaledDelayCoeffs R a) 0).HasRootsInUnitDisk := by
  rw [Polynomial.hasRootsInUnitDisk_iff]
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hnormR : ‖(R : ℂ)‖ = R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  constructor
  · intro h w hw
    have hz : Polynomial.aeval ((R : ℂ) * w) (Dynamics.delayCharPoly a 0) = 0 := by
      rw [← pow_mul_aeval_delayCharPoly_rescaled hR.ne' a w, hw, mul_zero]
    have hlt := h ((R : ℂ) * w) hz
    rw [norm_mul, hnormR] at hlt
    nlinarith
  · intro h z hz
    have hmul : (R : ℂ) ^ (k + 1) *
        Polynomial.aeval (z / (R : ℂ))
          (Dynamics.delayCharPoly (rescaledDelayCoeffs R a) 0) = 0 := by
      rw [pow_mul_aeval_delayCharPoly_rescaled hR.ne' a (z / (R : ℂ)), mul_div_cancel₀ z hRC, hz]
    have hw : Polynomial.aeval (z / (R : ℂ))
        (Dynamics.delayCharPoly (rescaledDelayCoeffs R a) 0) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hRC)
    have hlt := h (z / (R : ℂ)) hw
    rw [norm_div, hnormR, div_lt_one hR] at hlt
    exact hlt

/-- General disk-rescaling $\ell_1$ criterion: if the $m$-th expanded coefficient vector of the
$R$-rescaled system has $\ell_1$-norm strictly less than $1$, then every complex root of $p_0$
satisfies $\|z\| < R$. -/
theorem roots_norm_lt_of_rescaled_l1Norm_lt_one {k : ℕ} {R : ℝ} (hR : 0 < R)
    {a : Fin (k + 1) → ℝ} {m : ℕ}
    (hl1 : Dynamics.l1Norm (Dynamics.delayExpandCoeffs (rescaledDelayCoeffs R a) m) < 1)
    {z : ℂ} (hz : Polynomial.aeval z (Dynamics.delayCharPoly a 0) = 0) :
    ‖z‖ < R := by
  have hdiskm := Dynamics.hasRootsInUnitDisk_delayCharPoly_of_l1Norm_lt_one hl1
  rw [Dynamics.delayCharPoly_eq_mul, Polynomial.hasRootsInUnitDisk_mul_iff] at hdiskm
  exact ((roots_norm_lt_iff_rescaled_hasRootsInUnitDisk hR a).mpr hdiskm.1) z hz

/-- Exact characterization of the first-step contraction region for radius $R = 3/2$:
$\|V_1(a_{3/2})\|_1 < 1 \iff c \in (\frac{33561737}{1879200}, \frac{36297467}{1879200})$. -/
theorem ex1_rescaled_R_three_halves_l1Norm_V1_lt_one_iff (c : ℝ) :
    Dynamics.l1Norm
        (Dynamics.delayExpandCoeffs (rescaledDelayCoeffs (3 / 2) (ex1Coeffs c)) 1) < 1 ↔
      c ∈ Set.Ioo (33561737 / 1879200 : ℝ) (36297467 / 1879200) := by
  rw [Dynamics.l1Norm_def, Fin.sum_univ_five]
  simp only [delayExpandCoeffs_rescaledDelayCoeffs, ex1_V1_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
  rw [show |(3547 / 3600 : ℝ) / (3 / 2) ^ (0 + 1 + 1)| + |-3829 / 4000 / (3 / 2) ^ (1 + 1 + 1)| +
        |152789 / 324000 / (3 / 2) ^ (2 + 1 + 1)| = 133628 / 164025 by norm_num,
    show (c - 3021983 / 162000) / (3 / 2 : ℝ) ^ (3 + 1 + 1) =
        32 / 243 * c + -6043966 / 2460375 by ring,
    show (7 / 5 * c - 2099713 / 81000) / (3 / 2 : ℝ) ^ (4 + 1 + 1) =
        448 / 3645 * c + -16797704 / 7381125 by ring]
  exact abs_sum_two_lt_one_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- For $c \in (\frac{33561737}{1879200}, \frac{36297467}{1879200})$, all complex eigenvalues of
`ex1Matrix c` lie in the open disk of radius $3/2$. -/
theorem ex1_roots_lt_three_halves {c : ℝ}
    (hc : c ∈ Set.Ioo (33561737 / 1879200 : ℝ) (36297467 / 1879200)) {z : ℂ}
    (hz : Polynomial.aeval z (ex1Matrix c).charpoly = 0) : ‖z‖ < 3 / 2 := by
  rw [charpoly_ex1Matrix] at hz
  exact roots_norm_lt_of_rescaled_l1Norm_lt_one (by norm_num)
    ((ex1_rescaled_R_three_halves_l1Norm_V1_lt_one_iff c).mpr hc) hz

/-- For $c \in [17.57, 19.54]$, the third-step rescaled vector at radius $R = 5/4$ satisfies
$\|V_3(a_{5/4})\|_1 < 1$. -/
theorem ex1_rescaled_R_five_fourths_l1Norm_V3_lt_one {c : ℝ}
    (hc : c ∈ Set.Icc (1757 / 100 : ℝ) (1954 / 100)) :
    Dynamics.l1Norm
      (Dynamics.delayExpandCoeffs (rescaledDelayCoeffs (5 / 4) (ex1Coeffs c)) 3) < 1 := by
  rw [Dynamics.l1Norm_def, Fin.sum_univ_five]
  simp only [delayExpandCoeffs_rescaledDelayCoeffs, ex1_V3_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
  rw [show |(17659 / 172800 : ℝ) / (5 / 4) ^ (0 + 1 + 3)| = 17659 / 421875 by norm_num,
    show (c - 1209447959 / 64800000) / (5 / 4 : ℝ) ^ (1 + 1 + 3) =
        1024 / 3125 * c + -4837791836 / 791015625 by ring,
    show (7 / 5 * c - 60297516251 / 2332800000) / (5 / 4 : ℝ) ^ (2 + 1 + 3) =
        28672 / 78125 * c + -241190065004 / 35595703125 by ring,
    show (3547 / 3600 * c - 21327706663 / 1166400000) / (5 / 4 : ℝ) ^ (3 + 1 + 3) =
        3632128 / 17578125 * c + -682486613216 / 177978515625 by ring,
    show (15197 / 36000 * c - 4558476923 / 583200000) / (5 / 4 : ℝ) ^ (4 + 1 + 3) =
        31123456 / 439453125 * c + -1166970092288 / 889892578125 by ring]
  exact abs_sum_four_lt_one_of_Icc (by norm_num) hc (by norm_num) (by norm_num)

/-- For $c \in [17.57, 19.54]$, all complex eigenvalues of `ex1Matrix c` lie in the open disk of
radius $5/4$. -/
theorem ex1_roots_lt_five_fourths {c : ℝ}
    (hc : c ∈ Set.Icc (1757 / 100 : ℝ) (1954 / 100)) {z : ℂ}
    (hz : Polynomial.aeval z (ex1Matrix c).charpoly = 0) : ‖z‖ < 5 / 4 := by
  rw [charpoly_ex1Matrix] at hz
  exact roots_norm_lt_of_rescaled_l1Norm_lt_one (by norm_num)
    (ex1_rescaled_R_five_fourths_l1Norm_V3_lt_one hc) hz

end DiskRescaling

end Papers.arxiv_2505_11372
