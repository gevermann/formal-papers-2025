module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nurgül Gökgöz, "Generalized Chebyshev
   Acceleration", arXiv:2504.18465, https://arxiv.org/abs/2504.18465v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18465.MainResult
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Section 4: Example 2 and Asymptotic $A_2$ Spectral Analysis (`arXiv:2504.18465v1`)

This module formalizes Example 2 and the asymptotic $A_2$ spectral companion
analysis of Section 4 of Nurgül Gökgöz, *Generalized Chebyshev Acceleration*
(`arXiv:2504.18465v1`, `chebyacc.tex:305–380`):

* The $4 \times 4$ non-Hermitian linear system `example2A`, `example2B`, `example2X`
  (`chebyacc.tex:307–314`), nonzero diagonal entries `example2A_diag_ne_zero`, solution
  verification `example2A_mulVec_example2X`, nonsingularity `example2A_det_ne_zero` and
  `isUnit_example2A`, and uniqueness `example2A_mulVec_eq_example2B_iff`.
* The Jacobi iteration matrix `example2M` and right-hand vector `example2G`
  (`chebyacc.tex:315–322`), verified against `Matrix.jacobiMatrix` (`example2A_jacobiMatrix_eq`)
  and `jacobiRhs` (`example2A_jacobiRhs_eq`), together with the fixed-point identity
  `example2M_mulVec_example2X_add_example2G`.
* The complex spectrum `example2Eigenvalues` and dominant eigenvalue `example2Lambda1`
  (`norm_example2Lambda1`, `example2Eigenvalues_injective`), exact characteristic polynomial
  factorization `example2M_charpoly_eq`, root characterization `example2M_isRoot_charpoly_iff`,
  spectral radius bound `example2M_eigenvalue_norm_le`, Steiner deltoid containment
  `example2_eigenvalue_ratios_mem_steinerDeltoid`, existence of the eigenvector diagonalization and
  conjugate-eigenvalue companion pair `example2_exists_conjEigenMatrix`, and joint non-vacuity
  `example2_joint_hypotheses_satisfied` (`chebyacc.tex:323–341`).
* Asymptotic $A_2$ spectral companion analysis (`chebyacc.tex:355–377`): the limiting coefficients
  `asymptoticA2CoeffA` (`asymptoticA2CoeffA_def`), `asymptoticA2CoeffB`
  (`asymptoticA2CoeffB_def`), and `asymptoticA2CoeffC` (`asymptoticA2CoeffC_def`) with
  consistency identity `asymptoticA2Coeffs_sum_eq_one`, the asymptotic iteration
  `asymptoticA2Iter` and error recurrence `asymptoticA2Error_recurrence`, the $3 \times 3$ block
  companion step `asymptoticA2CompanionStep` (`asymptoticA2Error_companionStep`,
  `asymptoticA2Companion_eigenvalue_iff`), the exact Steiner-cubic factorization
  `asymptoticA2_cubic_factorization`, the unimodular scaled root property
  `asymptoticA2_root_norm_eq`, and the explicit Example 2 asymptotic convergence factor
  `example2_asymptotic_factor`.
-/

public section

namespace Papers.arxiv_2504_18465

open Matrix Polynomial Complex Filter Topology

/-! ### Example 2 (`\label{ex2}`, `chebyacc.tex:305–341`) and joint non-vacuity -/

section Example2

/-- The $4 \times 4$ system matrix $A$ of Example 2 (`\label{ex2}`, `chebyacc.tex:307–309`). -/
def example2A : Matrix (Fin 4) (Fin 4) ℂ :=
  !![2250, 0, 0, 17;
     2250, 2250, 0, 181;
     0, 900, 900, 53;
     0, 0, 1, 1]

/-- The right-hand vector $\mathbf{b} = (2267, 4681, 1853, 2)^T$ of Example 2
(`chebyacc.tex:311–313`). -/
def example2B : Fin 4 → ℂ :=
  ![2267, 4681, 1853, 2]

/-- The unique solution $\mathbf{x} = (1, 1, 1, 1)^T$ of Example 2 (`chebyacc.tex:314`). -/
def example2X : Fin 4 → ℂ :=
  ![1, 1, 1, 1]

/-- The Jacobi iteration matrix $M$ of Example 2 (`chebyacc.tex:315–320`). -/
noncomputable def example2M : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, -17 / 2250;
     -1, 0, 0, -181 / 2250;
     0, -1, 0, -53 / 900;
     0, 0, -1, 0]

/-- The Jacobi vector $\mathbf{g} = D^{-1}\mathbf{b}$ of Example 2 (`chebyacc.tex:320–322`). -/
noncomputable def example2G : Fin 4 → ℂ :=
  ![2267 / 2250, 4681 / 2250, 1853 / 900, 2]

/-- All diagonal entries of `example2A` are nonzero (`2250, 2250, 900, 1`). -/
theorem example2A_diag_ne_zero (i : Fin 4) : example2A i i ≠ 0 := by
  fin_cases i <;> norm_num [example2A]

/-- Verification that $\mathbf{x} = (1, 1, 1, 1)^T$ solves $A\mathbf{x} = \mathbf{b}$ in Example 2
(`chebyacc.tex:314`). -/
theorem example2A_mulVec_example2X : example2A *ᵥ example2X = example2B := by
  ext i
  fin_cases i <;>
    simp [example2A, example2X, example2B, mulVec, dotProduct, Fin.sum_univ_four] <;>
    norm_num

/-- Determinant of `example2A` is $4500598500 \ne 0$, so `example2A` is nonsingular. -/
theorem example2A_det_ne_zero : example2A.det ≠ 0 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.det_succ_row_zero, Fin.sum_univ_three,
    Fin.sum_univ_two, Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove, example2A]
  norm_num [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]

/-- `example2A` is an invertible matrix unit. -/
theorem isUnit_example2A : IsUnit example2A :=
  (isUnit_iff_isUnit_det example2A).mpr (Ne.isUnit example2A_det_ne_zero)

/-- Uniqueness of the solution $\mathbf{x} = (1, 1, 1, 1)^T$ to $A\mathbf{y} = \mathbf{b}$ in
Example 2 (`chebyacc.tex:314`). -/
theorem example2A_mulVec_eq_example2B_iff (y : Fin 4 → ℂ) :
    example2A *ᵥ y = example2B ↔ y = example2X := by
  have hdet : IsUnit example2A.det := Ne.isUnit example2A_det_ne_zero
  constructor
  · intro hy
    have hmul : example2A⁻¹ *ᵥ (example2A *ᵥ y) = example2A⁻¹ *ᵥ (example2A *ᵥ example2X) := by
      rw [hy, example2A_mulVec_example2X]
    simpa only [mulVec_mulVec, nonsing_inv_mul example2A hdet, one_mulVec] using hmul
  · rintro rfl
    exact example2A_mulVec_example2X

private lemma example2A_diag_ringInverse :
    Ring.inverse example2A.diag = ![1 / 2250, 1 / 2250, 1 / 900, 1] := by
  let u : (Fin 4 → ℂ)ˣ :=
    { val := example2A.diag
      inv := ![1 / 2250, 1 / 2250, 1 / 900, 1]
      val_inv := by
        ext i
        fin_cases i <;> simp [example2A]
      inv_val := by
        ext i
        fin_cases i <;> simp [example2A] }
  have hu : IsUnit example2A.diag := ⟨u, rfl⟩
  have h := Ring.inverse_of_isUnit hu
  have hu_eq : hu.unit = u := Units.ext hu.unit_spec
  rw [hu_eq] at h
  exact h

/-- The canonical Jacobi iteration matrix `example2A.jacobiMatrix` equals `example2M`
(`chebyacc.tex:315–320`). -/
theorem example2A_jacobiMatrix_eq : example2A.jacobiMatrix = example2M := by
  rw [Matrix.jacobiMatrix_def, Matrix.diagPart_def, Matrix.inv_diagonal,
    example2A_diag_ringInverse]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, example2A, example2M] <;>
    norm_num

/-- The canonical Jacobi right-hand vector `jacobiRhs example2A example2B` equals `example2G`
(`chebyacc.tex:320–322`). -/
theorem example2A_jacobiRhs_eq : jacobiRhs example2A example2B = example2G := by
  rw [jacobiRhs_def, Matrix.diagPart_def, Matrix.inv_diagonal, example2A_diag_ringInverse]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, example2B, example2G] <;>
    norm_num

/-- Fixed-point equation $M\mathbf{x} + \mathbf{g} = \mathbf{x}$ for Example 2
(`chebyacc.tex:294, 314–322`). -/
theorem example2M_mulVec_example2X_add_example2G :
    example2M *ᵥ example2X + example2G = example2X := by
  rw [← example2A_jacobiMatrix_eq, ← example2A_jacobiRhs_eq]
  exact (jacobi_fixedPoint_iff example2A_diag_ne_zero example2B example2X).mpr
    example2A_mulVec_example2X

/-- The four eigenvalues of `example2M` listed in `chebyacc.tex:323`:
$\lambda_1 = -1/2$, $\lambda_2 = 1/10$, $\lambda_3 = 1/5 + i/3$, $\lambda_4 = 1/5 - i/3$. -/
noncomputable def example2Eigenvalues : Fin 4 → ℂ :=
  ![-1 / 2, 1 / 10, 1 / 5 + Complex.I / 3, 1 / 5 - Complex.I / 3]

/-- Dominant eigenvalue $\lambda_1 = -1/2$ of `example2M` (`chebyacc.tex:323, 339`). -/
noncomputable def example2Lambda1 : ℂ :=
  -1 / 2

/-- Norm of the dominant eigenvalue $\lambda_1 = -1/2$ is $\rho = 1/2 \in (0, 1)$
(`chebyacc.tex:323`). -/
theorem norm_example2Lambda1 :
    ‖example2Lambda1‖ = 1 / 2 ∧ 0 < ‖example2Lambda1‖ ∧ ‖example2Lambda1‖ < 1 := by
  have h : ‖example2Lambda1‖ = 1 / 2 := by
    rw [example2Lambda1, show (-1 / 2 : ℂ) = -((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  refine ⟨h, by linarith, by linarith⟩

/-- The four eigenvalues of `example2M` are pairwise distinct (`chebyacc.tex:323, 340`). -/
theorem example2Eigenvalues_injective : Function.Injective example2Eigenvalues := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    revert hij <;>
    simp [example2Eigenvalues, Complex.ext_iff] <;>
    norm_num

/-- Exact factorization of the characteristic polynomial of `example2M` (`chebyacc.tex:323`):
$$\det(\lambda I - M) = (\lambda + 1/2)(\lambda - 1/10)
(\lambda - (1/5 + i/3))(\lambda - (1/5 - i/3)).$$ -/
theorem example2M_charpoly_eq :
    example2M.charpoly =
      (Polynomial.X - Polynomial.C (example2Eigenvalues 0)) *
      (Polynomial.X - Polynomial.C (example2Eigenvalues 1)) *
      (Polynomial.X - Polynomial.C (example2Eigenvalues 2)) *
      (Polynomial.X - Polynomial.C (example2Eigenvalues 3)) := by
  have hlhs :
      example2M.charpoly =
        Polynomial.X ^ 4 - Polynomial.C (53 / 900 : ℂ) * Polynomial.X ^ 2 +
          Polynomial.C (181 / 2250 : ℂ) * Polynomial.X - Polynomial.C (17 / 2250 : ℂ) := by
    rw [Matrix.charpoly, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.charmatrix_apply, example2M]
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.det_unique,
      Fin.default_eq_zero, Fin.isValue, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.succAbove]
    norm_num [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  have h12 :
      (Polynomial.X - Polynomial.C (-1 / 2 : ℂ)) * (Polynomial.X - Polynomial.C (1 / 10 : ℂ)) =
        Polynomial.X ^ 2 + Polynomial.C (2 / 5 : ℂ) * Polynomial.X -
          Polynomial.C (1 / 20 : ℂ) := by
    have hmul : Polynomial.C (-1 / 2 : ℂ) * Polynomial.C (1 / 10 : ℂ) =
        -Polynomial.C (1 / 20 : ℂ) := by
      rw [← Polynomial.C_mul, ← Polynomial.C_neg]
      norm_num
    have hadd : Polynomial.C (-1 / 2 : ℂ) + Polynomial.C (1 / 10 : ℂ) =
        -Polynomial.C (2 / 5 : ℂ) := by
      rw [← Polynomial.C_add, ← Polynomial.C_neg]
      norm_num
    calc
      (Polynomial.X - Polynomial.C (-1 / 2 : ℂ)) * (Polynomial.X - Polynomial.C (1 / 10 : ℂ))
        = Polynomial.X ^ 2 - (Polynomial.C (-1 / 2 : ℂ) +
          Polynomial.C (1 / 10 : ℂ)) * Polynomial.X +
            Polynomial.C (-1 / 2 : ℂ) * Polynomial.C (1 / 10 : ℂ) := by ring
      _ = Polynomial.X ^ 2 + Polynomial.C (2 / 5 : ℂ) * Polynomial.X -
            Polynomial.C (1 / 20 : ℂ) := by
          rw [hadd, hmul]
          ring
  have h34 :
      (Polynomial.X - Polynomial.C (1 / 5 + Complex.I / 3)) *
        (Polynomial.X - Polynomial.C (1 / 5 - Complex.I / 3)) =
        Polynomial.X ^ 2 - Polynomial.C (2 / 5 : ℂ) * Polynomial.X +
          Polynomial.C (34 / 225 : ℂ) := by
    have hi2 : (Complex.I / 3 : ℂ) ^ 2 = -1 / 9 := by
      rw [div_pow, Complex.I_sq]
      norm_num
    have hquad :
        (Polynomial.X - Polynomial.C (1 / 5 + Complex.I / 3)) *
          (Polynomial.X - Polynomial.C (1 / 5 - Complex.I / 3)) =
          (Polynomial.X - Polynomial.C (1 / 5 : ℂ)) ^ 2 -
            Polynomial.C (-1 / 9 : ℂ) := by
      rw [← hi2, Polynomial.C_pow, map_add, map_sub]
      ring
    have h2 : Polynomial.C (2 / 5 : ℂ) = 2 * Polynomial.C (1 / 5 : ℂ) := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]
      norm_num
    have h34c : Polynomial.C (34 / 225 : ℂ) =
        Polynomial.C (1 / 5 : ℂ) ^ 2 - Polynomial.C (-1 / 9 : ℂ) := by
      rw [← Polynomial.C_pow, ← Polynomial.C_sub]
      norm_num
    rw [hquad, h2, h34c]
    ring
  have hrhs :
      (Polynomial.X - Polynomial.C (example2Eigenvalues 0)) *
        (Polynomial.X - Polynomial.C (example2Eigenvalues 1)) *
        (Polynomial.X - Polynomial.C (example2Eigenvalues 2)) *
        (Polynomial.X - Polynomial.C (example2Eigenvalues 3)) =
        Polynomial.X ^ 4 - Polynomial.C (53 / 900 : ℂ) * Polynomial.X ^ 2 +
          Polynomial.C (181 / 2250 : ℂ) * Polynomial.X - Polynomial.C (17 / 2250 : ℂ) := by
    dsimp [example2Eigenvalues]
    rw [mul_assoc ((Polynomial.X - Polynomial.C (-1 / 2 : ℂ)) *
      (Polynomial.X - Polynomial.C (1 / 10 : ℂ))), h12, h34]
    have hc2 : Polynomial.C (2 / 5 : ℂ) * Polynomial.C (2 / 5 : ℂ) =
        Polynomial.C (4 / 25 : ℂ) := by
      rw [← Polynomial.C_mul]
      norm_num
    have hc1a : Polynomial.C (2 / 5 : ℂ) * Polynomial.C (34 / 225 : ℂ) =
        Polynomial.C (68 / 1125 : ℂ) := by
      rw [← Polynomial.C_mul]
      norm_num
    have hc1b : Polynomial.C (1 / 20 : ℂ) * Polynomial.C (2 / 5 : ℂ) =
        Polynomial.C (1 / 50 : ℂ) := by
      rw [← Polynomial.C_mul]
      norm_num
    have hc0 : Polynomial.C (1 / 20 : ℂ) * Polynomial.C (34 / 225 : ℂ) =
        Polynomial.C (17 / 2250 : ℂ) := by
      rw [← Polynomial.C_mul]
      norm_num
    have hsum2 : Polynomial.C (34 / 225 : ℂ) - Polynomial.C (4 / 25 : ℂ) -
        Polynomial.C (1 / 20 : ℂ) = -Polynomial.C (53 / 900 : ℂ) := by
      rw [← Polynomial.C_sub, ← Polynomial.C_sub, ← Polynomial.C_neg]
      norm_num
    have hsum1 : Polynomial.C (68 / 1125 : ℂ) + Polynomial.C (1 / 50 : ℂ) =
        Polynomial.C (181 / 2250 : ℂ) := by
      rw [← Polynomial.C_add]
      norm_num
    calc
      (Polynomial.X ^ 2 + Polynomial.C (2 / 5 : ℂ) * Polynomial.X - Polynomial.C (1 / 20 : ℂ)) *
          (Polynomial.X ^ 2 - Polynomial.C (2 / 5 : ℂ) * Polynomial.X + Polynomial.C (34 / 225 : ℂ))
        = Polynomial.X ^ 4 +
            (Polynomial.C (34 / 225 : ℂ) - Polynomial.C (2 / 5 : ℂ) * Polynomial.C (2 / 5 : ℂ) -
              Polynomial.C (1 / 20 : ℂ)) * Polynomial.X ^ 2 +
            (Polynomial.C (2 / 5 : ℂ) * Polynomial.C (34 / 225 : ℂ) +
              Polynomial.C (1 / 20 : ℂ) * Polynomial.C (2 / 5 : ℂ)) * Polynomial.X -
            Polynomial.C (1 / 20 : ℂ) * Polynomial.C (34 / 225 : ℂ) := by ring
      _ = Polynomial.X ^ 4 - Polynomial.C (53 / 900 : ℂ) * Polynomial.X ^ 2 +
            Polynomial.C (181 / 2250 : ℂ) * Polynomial.X - Polynomial.C (17 / 2250 : ℂ) := by
          rw [hc2, hc1a, hc1b, hc0, hsum2, hsum1]
          ring
  exact hlhs.trans hrhs.symm

/-- The roots of `example2M.charpoly` are the four eigenvalues
$\{-1/2, 1/10, 1/5 + i/3, 1/5 - i/3\}$ (`chebyacc.tex:323`). -/
theorem example2M_isRoot_charpoly_iff (μ : ℂ) :
    example2M.charpoly.IsRoot μ ↔ ∃ i : Fin 4, μ = example2Eigenvalues i := by
  rw [Polynomial.IsRoot.def, example2M_charpoly_eq]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp

/-- Every eigenvalue of `example2M` has modulus bounded by $|\lambda_1| = \rho = 1/2 < 1$
(`chebyacc.tex:323`). -/
theorem example2M_eigenvalue_norm_le (i : Fin 4) :
    ‖example2Eigenvalues i‖ ≤ ‖example2Lambda1‖ := by
  rw [norm_example2Lambda1.1]
  fin_cases i
  · change ‖example2Lambda1‖ ≤ 1 / 2
    rw [norm_example2Lambda1.1]
  · dsimp [example2Eigenvalues]
    rw [show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  · dsimp [example2Eigenvalues]
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    norm_num
  · dsimp [example2Eigenvalues]
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    norm_num

/-- Verification of the key spectral condition of Example 2 (`chebyacc.tex:339`): for every
eigenvalue $\lambda \in \{-1/2, 1/10, 1/5 + i/3, 1/5 - i/3\}$ of `example2M` and dominant
eigenvalue $\lambda_1 = -1/2$, the ratio $\lambda / \lambda_1$ lies in the Steiner deltoid region
$\Delta$. -/
theorem example2_eigenvalue_ratios_mem_steinerDeltoid (i : Fin 4) :
    example2Eigenvalues i / example2Lambda1 ∈ steinerDeltoid := by
  rw [mem_steinerDeltoid_iff_quartic_le_four]
  fin_cases i <;>
    dsimp [example2Eigenvalues, example2Lambda1] <;>
    simp only [div_eq_mul_inv] <;>
    norm_num

/-- Existence of an invertible eigenvector matrix $P$ and conjugate-eigenvalue companion
pair $(\widetilde{M}, \widetilde{\mathbf{g}})$ for Example 2 (`chebyacc.tex:340`): there
exist an invertible matrix $P \in \mathbb{C}^{4 \times 4}$,
$\widetilde{M} = P \overline{D}_0 P^{-1}$, and $\widetilde{\mathbf{g}} \in \mathbb{C}^4$ such
that $M = P D_0 P^{-1}$ and $\widetilde{M}\mathbf{x} + \widetilde{\mathbf{g}} = \mathbf{x}$,
where $D_0 = \mathrm{diagonal}(\lambda_1, \lambda_2, \lambda_3, \lambda_4)$. -/
theorem example2_exists_conjEigenMatrix :
    ∃ (P Mtilde : Matrix (Fin 4) (Fin 4) ℂ) (gtilde : Fin 4 → ℂ),
      IsUnit P ∧
      example2M = P * diagonal example2Eigenvalues * P⁻¹ ∧
      Mtilde = conjEigenMatrix P example2Eigenvalues ∧
      Mtilde *ᵥ example2X + gtilde = example2X := by
  have hex : ∀ i : Fin 4, ∃ v : Fin 4 → ℂ, v ≠ 0 ∧ example2M *ᵥ v = example2Eigenvalues i • v := by
    intro i
    have hdet : (Matrix.scalar (Fin 4) (example2Eigenvalues i) - example2M).det = 0 := by
      rw [← Matrix.eval_charpoly]
      exact (example2M_isRoot_charpoly_iff (example2Eigenvalues i)).mpr ⟨i, rfl⟩
    obtain ⟨v, hv_ne, hv_eq⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
    refine ⟨v, hv_ne, ?_⟩
    have hsmul : Matrix.scalar (Fin 4) (example2Eigenvalues i) *ᵥ v =
      example2Eigenvalues i • v := by
      ext k
      simp [Matrix.scalar_apply, mulVec_diagonal, mul_comm]
    rw [sub_mulVec, hsmul, sub_eq_zero] at hv_eq
    exact hv_eq.symm
  choose v hv_ne hv_eq using hex
  let f : Module.End ℂ (Fin 4 → ℂ) := Matrix.toLin' example2M
  have h_eig : ∀ i : Fin 4, f.HasEigenvector (example2Eigenvalues i) (v i) := by
    intro i
    rw [Module.End.hasEigenvector_iff]
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne i⟩
    change example2M *ᵥ v i = example2Eigenvalues i • v i
    exact hv_eq i
  have hv_lin : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' f example2Eigenvalues
      example2Eigenvalues_injective v h_eig
  have hcard : Fintype.card (Fin 4) = Module.finrank ℂ (Fin 4 → ℂ) := by simp
  let b : Module.Basis (Fin 4) ℂ (Fin 4 → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank' v hv_lin hcard
  have hb_eq : ∀ i : Fin 4, b i = v i :=
    fun i ↦ congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank' v hv_lin hcard) i
  let e : Module.Basis (Fin 4) ℂ (Fin 4 → ℂ) := Pi.basisFun ℂ (Fin 4)
  let P : Matrix (Fin 4) (Fin 4) ℂ := e.toMatrix b
  let Q : Matrix (Fin 4) (Fin 4) ℂ := b.toMatrix e
  have hPQ : P * Q = 1 := by
    dsimp [P, Q]
    rw [e.toMatrix_mul_toMatrix, e.toMatrix_self]
  have hQP : Q * P = 1 := by
    dsimp [P, Q]
    rw [b.toMatrix_mul_toMatrix, b.toMatrix_self]
  have hP_unit : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hP_inv : P⁻¹ = Q := inv_eq_right_inv hPQ
  have hP_col : ∀ j : Fin 4, P *ᵥ Pi.single j 1 = v j := by
    intro j
    ext i
    rw [mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
    dsimp [P, e]
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr, hb_eq j]
  have hMP : example2M * P = P * diagonal example2Eigenvalues := by
    ext i j
    have hcol :
        (example2M * P) *ᵥ Pi.single j 1 =
          (P * diagonal example2Eigenvalues) *ᵥ Pi.single j 1 := by
      have hsingle :
          Pi.single j (example2Eigenvalues j) =
            example2Eigenvalues j • Pi.single j (1 : ℂ) := by
        ext k
        simp [Pi.single_apply]
      rw [← mulVec_mulVec, hP_col j, hv_eq j, ← mulVec_mulVec, diagonal_mulVec_single, mul_one,
        hsingle, mulVec_smul, hP_col j]
    have hi := congr_fun hcol i
    simp only [mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] at hi
    exact hi
  have hdiag : example2M = P * diagonal example2Eigenvalues * P⁻¹ := by
    rw [← hMP, mul_assoc, hP_inv, hPQ, mul_one]
  refine ⟨P, conjEigenMatrix P example2Eigenvalues,
    example2X - conjEigenMatrix P example2Eigenvalues *ᵥ example2X,
    hP_unit, hdiag, rfl, add_sub_cancel _ _⟩

/-- Joint non-vacuity of the Section 4 standing hypotheses on the $4 \times 4$ non-Hermitian
linear system of Example 2 (`chebyacc.tex:278–280, 305–341`):
1. $A$ has nonzero diagonal entries, is nonsingular, and $A\mathbf{x} = \mathbf{b}$ has unique
   solution $\mathbf{x} = (1, 1, 1, 1)^T$,
2. $M = A.\mathrm{jacobiMatrix}$ and $\mathbf{g} = \mathrm{jacobiRhs}(A, \mathbf{b})$ satisfy
   $M\mathbf{x} + \mathbf{g} = \mathbf{x}$,
3. $M$ is non-Hermitian ($M \ne M^*$) and has four distinct complex eigenvalues with dominant
   eigenvalue $\lambda_1 = -1/2$ satisfying $0 < |\lambda_1| = 1/2 < 1$,
4. Every eigenvalue $\lambda$ of $M$ satisfies $|\lambda| \le |\lambda_1|$ and
   $\lambda / \lambda_1 \in \Delta$,
5. There exist an invertible eigenvector matrix $P$ and companion pair
   $(\widetilde{M}, \widetilde{\mathbf{g}})$ with $M = P D_0 P^{-1}$,
   $\widetilde{M} = P \overline{D}_0 P^{-1}$, and
   $\widetilde{M}\mathbf{x} + \widetilde{\mathbf{g}} = \mathbf{x}$. -/
theorem example2_joint_hypotheses_satisfied :
    (∀ i : Fin 4, example2A i i ≠ 0) ∧
    IsUnit example2A ∧
    example2A *ᵥ example2X = example2B ∧
    example2A.jacobiMatrix = example2M ∧
    jacobiRhs example2A example2B = example2G ∧
    example2M *ᵥ example2X + example2G = example2X ∧
    example2M ≠ example2Mᴴ ∧
    Function.Injective example2Eigenvalues ∧
    example2M.charpoly.IsRoot example2Lambda1 ∧
    0 < ‖example2Lambda1‖ ∧ ‖example2Lambda1‖ = 1 / 2 ∧ ‖example2Lambda1‖ < 1 ∧
    (∀ μ : ℂ, example2M.charpoly.IsRoot μ →
      ‖μ‖ ≤ ‖example2Lambda1‖ ∧ μ / example2Lambda1 ∈ steinerDeltoid) ∧
    (∃ (P Mtilde : Matrix (Fin 4) (Fin 4) ℂ) (gtilde : Fin 4 → ℂ),
      IsUnit P ∧
      example2M = P * diagonal example2Eigenvalues * P⁻¹ ∧
      Mtilde = conjEigenMatrix P example2Eigenvalues ∧
      Mtilde *ᵥ example2X + gtilde = example2X) := by
  refine ⟨example2A_diag_ne_zero, isUnit_example2A, example2A_mulVec_example2X,
    example2A_jacobiMatrix_eq, example2A_jacobiRhs_eq, example2M_mulVec_example2X_add_example2G,
    ?_, example2Eigenvalues_injective, ?_, norm_example2Lambda1.2.1, norm_example2Lambda1.1,
    norm_example2Lambda1.2.2, ?_, example2_exists_conjEigenMatrix⟩
  · intro hH
    have h10 := congr_fun (congr_fun hH 1) 0
    revert h10
    simp [example2M]
  · rw [example2M_isRoot_charpoly_iff]
    exact ⟨0, rfl⟩
  · intro μ hμ
    rw [example2M_isRoot_charpoly_iff] at hμ
    rcases hμ with ⟨i, rfl⟩
    exact ⟨example2M_eigenvalue_norm_le i, example2_eigenvalue_ratios_mem_steinerDeltoid i⟩

end Example2

/-! ### Asymptotic $A_2$ spectral companion analysis (`chebyacc.tex:355–377`) -/

section AsymptoticAnalysis

variable {I : Type*} [Fintype I]

/-- First asymptotic coefficient $a(\alpha) := 1 + e^{-\alpha} + e^{-2\alpha}$
(`chebyacc.tex:358, 362`). -/
noncomputable def asymptoticA2CoeffA (α : ℂ) : ℂ :=
  1 + cexp (-α) + cexp (-2 * α)

/-- Definitional expansion of `asymptoticA2CoeffA`. -/
theorem asymptoticA2CoeffA_def (α : ℂ) :
    asymptoticA2CoeffA α = 1 + cexp (-α) + cexp (-2 * α) := by
  rfl

/-- Second asymptotic coefficient $b(\alpha) := -(e^{-\alpha} + e^{-2\alpha} + e^{-3\alpha})$
(`chebyacc.tex:359, 362`). -/
noncomputable def asymptoticA2CoeffB (α : ℂ) : ℂ :=
  -(cexp (-α) + cexp (-2 * α) + cexp (-3 * α))

/-- Definitional expansion of `asymptoticA2CoeffB`. -/
theorem asymptoticA2CoeffB_def (α : ℂ) :
    asymptoticA2CoeffB α = -(cexp (-α) + cexp (-2 * α) + cexp (-3 * α)) := by
  rfl

/-- Third asymptotic coefficient $c(\alpha) := e^{-3\alpha}$ (`chebyacc.tex:360, 362`). -/
noncomputable def asymptoticA2CoeffC (α : ℂ) : ℂ :=
  cexp (-3 * α)

/-- Definitional expansion of `asymptoticA2CoeffC`. -/
theorem asymptoticA2CoeffC_def (α : ℂ) :
    asymptoticA2CoeffC α = cexp (-3 * α) := by
  rfl

/-- Consistency identity $a(\alpha) + b(\alpha) + c(\alpha) = 1$ for the asymptotic $A_2$
coefficients (`chebyacc.tex:358–364`). -/
theorem asymptoticA2Coeffs_sum_eq_one (α : ℂ) :
    asymptoticA2CoeffA α + asymptoticA2CoeffB α + asymptoticA2CoeffC α = 1 := by
  rw [asymptoticA2CoeffA_def, asymptoticA2CoeffB_def, asymptoticA2CoeffC_def]
  ring

/-- Asymptotic $A_2$ iterative process (`chebyacc.tex:358–361`):
$$\mathbf{y}^{(m)} = (1 + e^{-\alpha} + e^{-2\alpha})(M\mathbf{y}^{(m-1)} + \mathbf{g}) -
(e^{-\alpha} + e^{-2\alpha} + e^{-3\alpha})(\widetilde{M}\mathbf{y}^{(m-2)} +
\widetilde{\mathbf{g}}) + e^{-3\alpha}\mathbf{y}^{(m-3)}, \quad m \ge 3.$$ -/
noncomputable def asymptoticA2Iter (α : ℂ) (M Mtilde : Matrix I I ℂ)
    (g gtilde y₀ y₁ y₂ : I → ℂ) : ℕ → I → ℂ
  | 0 => y₀
  | 1 => y₁
  | 2 => y₂
  | m + 3 =>
      asymptoticA2CoeffA α •
        (M *ᵥ asymptoticA2Iter α M Mtilde g gtilde y₀ y₁ y₂ (m + 2) + g) +
      asymptoticA2CoeffB α •
        (Mtilde *ᵥ asymptoticA2Iter α M Mtilde g gtilde y₀ y₁ y₂ (m + 1) + gtilde) +
      asymptoticA2CoeffC α •
        asymptoticA2Iter α M Mtilde g gtilde y₀ y₁ y₂ m

/-- Asymptotic error recurrence (`chebyacc.tex:363–365`): when
$M\mathbf{x} + \mathbf{g} = \mathbf{x}$ and $\widetilde{M}\mathbf{x} + \widetilde{\mathbf{g}} =
\mathbf{x}$, the error vector $\eta^{(m)} := \mathbf{x} - \mathbf{y}^{(m)}$ of `asymptoticA2Iter`
satisfies
$$\eta^{(m+3)} = a(\alpha) M\eta^{(m+2)} + b(\alpha)\widetilde{M}\eta^{(m+1)} +
c(\alpha)\eta^{(m)}.$$ -/
theorem asymptoticA2Error_recurrence (α : ℂ) {M Mtilde : Matrix I I ℂ}
    {g gtilde x : I → ℂ} (hx : M *ᵥ x + g = x) (hx_tilde : Mtilde *ᵥ x + gtilde = x)
    (y₀ y₁ y₂ : I → ℂ) (m : ℕ) :
    x - asymptoticA2Iter α M Mtilde g gtilde y₀ y₁ y₂ (m + 3) =
      asymptoticA2CoeffA α •
        (M *ᵥ (x - asymptoticA2Iter α M Mtilde g gtilde y₀ y₁ y₂ (m + 2))) +
      asymptoticA2CoeffB α •
        (Mtilde *ᵥ (x - asymptoticA2Iter α M Mtilde g gtilde y₀ y₁ y₂ (m + 1))) +
      asymptoticA2CoeffC α •
        (x - asymptoticA2Iter α M Mtilde g gtilde y₀ y₁ y₂ m) := by
  have hx_decomp :
      x = asymptoticA2CoeffA α • (M *ᵥ x + g) +
          asymptoticA2CoeffB α • (Mtilde *ᵥ x + gtilde) +
          asymptoticA2CoeffC α • x := by
    rw [hx, hx_tilde, ← add_smul, ← add_smul, asymptoticA2Coeffs_sum_eq_one, one_smul]
  change x - (asymptoticA2CoeffA α •
      (M *ᵥ asymptoticA2Iter α M Mtilde g gtilde y₀ y₁ y₂ (m + 2) + g) +
    asymptoticA2CoeffB α •
      (Mtilde *ᵥ asymptoticA2Iter α M Mtilde g gtilde y₀ y₁ y₂ (m + 1) + gtilde) +
    asymptoticA2CoeffC α •
      asymptoticA2Iter α M Mtilde g gtilde y₀ y₁ y₂ m) = _
  conv_lhs => rw [hx_decomp]
  simp only [mulVec_sub, smul_sub, smul_add]
  abel

/-- The $3 \times 3$ block companion operator (`chebyacc.tex:367–373`)
$$\begin{bmatrix} a M & b \widetilde{M} & c I \\ I & 0 & 0 \\ 0 & I & 0 \end{bmatrix}$$
acting on a block triple $(\eta_1, \eta_2, \eta_3) \in (\mathbb{C}^I)^3$. -/
def asymptoticA2CompanionStep (a b c : ℂ) (M Mtilde : Matrix I I ℂ)
    (w : (I → ℂ) × (I → ℂ) × (I → ℂ)) : (I → ℂ) × (I → ℂ) × (I → ℂ) :=
  (a • (M *ᵥ w.1) + b • (Mtilde *ᵥ w.2.1) + c • w.2.2, w.1, w.2.1)

/-- Block-matrix form of the asymptotic error recurrence (`chebyacc.tex:367–373`):
$$\begin{bmatrix} \eta^{(m+3)} \\ \eta^{(m+2)} \\ \eta^{(m+1)} \end{bmatrix} =
\begin{bmatrix} a M & b \widetilde{M} & c I \\ I & 0 & 0 \\ 0 & I & 0 \end{bmatrix}
\begin{bmatrix} \eta^{(m+2)} \\ \eta^{(m+1)} \\ \eta^{(m)} \end{bmatrix}.$$ -/
theorem asymptoticA2Error_companionStep (α : ℂ) {M Mtilde : Matrix I I ℂ}
    {g gtilde x : I → ℂ} (hx : M *ᵥ x + g = x) (hx_tilde : Mtilde *ᵥ x + gtilde = x)
    (y₀ y₁ y₂ : I → ℂ) (m : ℕ) :
    (x - asymptoticA2Iter α M Mtilde g gtilde y₀ y₁ y₂ (m + 3),
     x - asymptoticA2Iter α M Mtilde g gtilde y₀ y₁ y₂ (m + 2),
     x - asymptoticA2Iter α M Mtilde g gtilde y₀ y₁ y₂ (m + 1)) =
      asymptoticA2CompanionStep (asymptoticA2CoeffA α) (asymptoticA2CoeffB α)
        (asymptoticA2CoeffC α) M Mtilde
        (x - asymptoticA2Iter α M Mtilde g gtilde y₀ y₁ y₂ (m + 2),
         x - asymptoticA2Iter α M Mtilde g gtilde y₀ y₁ y₂ (m + 1),
         x - asymptoticA2Iter α M Mtilde g gtilde y₀ y₁ y₂ m) := by
  rw [asymptoticA2CompanionStep, ← asymptoticA2Error_recurrence α hx hx_tilde y₀ y₁ y₂ m]

/-- Characteristic cubic equation for the eigenvalues $\mu$ of the $3 \times 3$ block companion
operator (`chebyacc.tex:374–376`): for a nonzero joint eigenvector $\mathbf{v}$ satisfying
$M\mathbf{v} = \lambda\mathbf{v}$ and $\widetilde{M}\mathbf{v} = \bar{\lambda}\mathbf{v}$, the
block vector $(\mu^2\mathbf{v}, \mu\mathbf{v}, \mathbf{v})$ is an eigenvector of
`asymptoticA2CompanionStep` with eigenvalue $\mu$ if and only if
$$\mu^3 - a\lambda\mu^2 - b\bar{\lambda}\mu - c = 0.$$ -/
theorem asymptoticA2Companion_eigenvalue_iff {a b c μ_M μ : ℂ} {M Mtilde : Matrix I I ℂ}
    {v : I → ℂ} (hv_ne : v ≠ 0) (hv : M *ᵥ v = μ_M • v) (hv_tilde : Mtilde *ᵥ v = star μ_M • v) :
    asymptoticA2CompanionStep a b c M Mtilde ((μ ^ 2) • v, μ • v, v) =
      (μ • ((μ ^ 2) • v), μ • (μ • v), μ • v) ↔
      μ ^ 3 - a * μ_M * μ ^ 2 - b * star μ_M * μ - c = 0 := by
  rw [asymptoticA2CompanionStep, Prod.mk.injEq, Prod.mk.injEq]
  have hmid : (μ ^ 2) • v = μ • (μ • v) ∧ μ • v = μ • v := by
    refine ⟨?_, rfl⟩
    rw [smul_smul, sq]
  rw [and_iff_left hmid]
  simp only [mulVec_smul, hv, hv_tilde, smul_smul, ← add_smul]
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, or_iff_left hv_ne]
  constructor <;> intro h <;> linear_combination -h

private lemma asymptoticA2Coeffs_of_hyperbolic {μ₁ : ℝ} (hμ₁ : μ₁ ≠ 0) {α : ℂ}
    (hα : (cexp α + cexp (-α) + 1) / 3 = 1 / (μ₁ : ℂ)) :
    let r : ℂ := cexp (-α)
    asymptoticA2CoeffA α = 3 * r / (μ₁ : ℂ) ∧
    asymptoticA2CoeffB α = -(3 * r ^ 2 / (μ₁ : ℂ)) ∧
    asymptoticA2CoeffC α = r ^ 3 := by
  intro r
  have hμ₁c : (μ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₁
  have hexp1 : cexp α * r = 1 := by
    dsimp [r]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hexp2 : cexp (-2 * α) = r ^ 2 := by
    dsimp [r]
    rw [sq, ← Complex.exp_add]
    ring_nf
  have hexp3 : cexp (-3 * α) = r ^ 3 := by
    dsimp [r]
    rw [show (-3 : ℂ) * α = -α + (-α + -α) by ring, Complex.exp_add, Complex.exp_add]
    ring
  have hsum : 1 + r + r ^ 2 = 3 * r / (μ₁ : ℂ) := by
    have hmul3 : cexp α + r + 1 = 3 / (μ₁ : ℂ) := by
      dsimp [r]
      linear_combination 3 * hα
    calc
      1 + r + r ^ 2 = cexp α * r + r + r ^ 2 := by rw [hexp1]
      _ = r * (cexp α + r + 1) := by ring
      _ = r * (3 / (μ₁ : ℂ)) := by rw [hmul3]
      _ = 3 * r / (μ₁ : ℂ) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [asymptoticA2CoeffA_def]
    change 1 + r + cexp (-2 * α) = 3 * r / (μ₁ : ℂ)
    rw [hexp2, hsum]
  · rw [asymptoticA2CoeffB_def]
    change -(r + cexp (-2 * α) + cexp (-3 * α)) = -(3 * r ^ 2 / (μ₁ : ℂ))
    rw [hexp2, hexp3]
    have hr : r + r ^ 2 + r ^ 3 = r * (1 + r + r ^ 2) := by ring
    rw [hr, hsum]
    ring
  · rw [asymptoticA2CoeffC_def, hexp3]

/-- Factorization of the asymptotic companion characteristic cubic in terms of
`Complex.steinerCubic` (`chebyacc.tex:374–376`): for real $\lambda_1 \ne 0$ and
$\alpha \in \mathbb{C}$ with $(e^\alpha + e^{-\alpha} + 1)/3 = 1/\lambda_1$, setting
$r := e^{-\alpha}$,
$$\mu^3 - a(\alpha)\lambda\mu^2 - b(\alpha)\bar{\lambda}\mu - c(\alpha) =
r^3 Q_{\lambda / \lambda_1}(\mu / r),$$
and at $\lambda = \lambda_1$ this cubic equals $(\mu - e^{-\alpha})^3$. -/
theorem asymptoticA2_cubic_factorization {μ₁ : ℝ} (hμ₁ : μ₁ ≠ 0) {α : ℂ}
    (hα : (cexp α + cexp (-α) + 1) / 3 = 1 / (μ₁ : ℂ)) (μ_M μ : ℂ) :
    (μ ^ 3 - asymptoticA2CoeffA α * μ_M * μ ^ 2 -
        asymptoticA2CoeffB α * star μ_M * μ - asymptoticA2CoeffC α =
      cexp (-α) ^ 3 * (steinerCubic (μ_M / (μ₁ : ℂ))).eval (μ / cexp (-α))) ∧
    (μ ^ 3 - asymptoticA2CoeffA α * (μ₁ : ℂ) * μ ^ 2 -
        asymptoticA2CoeffB α * star (μ₁ : ℂ) * μ - asymptoticA2CoeffC α =
      (μ - cexp (-α)) ^ 3) := by
  set r : ℂ := cexp (-α)
  have hr_ne : r ≠ 0 := Complex.exp_ne_zero (-α)
  have hμ₁c : (μ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₁
  obtain ⟨ha, hb, hc⟩ := asymptoticA2Coeffs_of_hyperbolic hμ₁ hα
  have hstar_real : star (μ₁ : ℂ) = (μ₁ : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hmain :
      ∀ z : ℂ,
        μ ^ 3 - asymptoticA2CoeffA α * z * μ ^ 2 -
            asymptoticA2CoeffB α * star z * μ - asymptoticA2CoeffC α =
          r ^ 3 * (steinerCubic (z / (μ₁ : ℂ))).eval (μ / r) := by
    intro z
    rw [eval_steinerCubic, star_div₀, hstar_real, ha, hb, hc]
    field_simp [hr_ne, hμ₁c]
    ring
  refine ⟨hmain μ_M, ?_⟩
  rw [hmain (μ₁ : ℂ), div_self hμ₁c, eval_steinerCubic, star_one]
  field_simp [hr_ne]
  ring

/-- Unimodular scaled root property for the asymptotic companion cubic (`chebyacc.tex:374–376`):
when $\lambda_1 \in \mathbb{R} \setminus \{0\}$, $(e^\alpha + e^{-\alpha} + 1)/3 = 1/\lambda_1$, and
$\lambda / \lambda_1 \in \Delta$, every root $\mu$ of
$\mu^3 - a(\alpha)\lambda\mu^2 - b(\alpha)\bar{\lambda}\mu - c(\alpha) = 0$ satisfies
$\|\mu\| = \|e^{-\alpha}\|$. -/
theorem asymptoticA2_root_norm_eq {μ₁ : ℝ} (hμ₁ : μ₁ ≠ 0) {α : ℂ}
    (hα : (cexp α + cexp (-α) + 1) / 3 = 1 / (μ₁ : ℂ)) {μ_M : ℂ}
    (hΔ : μ_M / (μ₁ : ℂ) ∈ steinerDeltoid) {μ : ℂ}
    (hroot : μ ^ 3 - asymptoticA2CoeffA α * μ_M * μ ^ 2 -
      asymptoticA2CoeffB α * star μ_M * μ - asymptoticA2CoeffC α = 0) :
    ‖μ‖ = ‖cexp (-α)‖ := by
  have hfac := (asymptoticA2_cubic_factorization hμ₁ hα μ_M μ).1
  rw [hroot] at hfac
  have hr3_ne : cexp (-α) ^ 3 ≠ 0 := pow_ne_zero 3 (Complex.exp_ne_zero (-α))
  have heval : (steinerCubic (μ_M / (μ₁ : ℂ))).eval (μ / cexp (-α)) = 0 :=
    (mul_eq_zero.mp hfac.symm).resolve_left hr3_ne
  have hnorm1 : ‖μ / cexp (-α)‖ = 1 :=
    mem_steinerDeltoid_iff_forall_root_norm_eq_one.mp hΔ (μ / cexp (-α)) heval
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (Complex.exp_ne_zero (-α)))] at hnorm1
  exact hnorm1

/-- Exact asymptotic convergence factor in Example 2 (`chebyacc.tex:355–376`): for any
$\alpha \in \mathbb{C}$ satisfying $(e^\alpha + e^{-\alpha} + 1)/3 = -2 = 1/\lambda_1$ with
$\mathrm{Re}(\alpha) > 0$,
$$e^{-\alpha} = \frac{-7 + 3\sqrt{5}}{2}, \qquad
\|e^{-\alpha}\| = \frac{7 - 3\sqrt{5}}{2} \in (0.145, 0.146).$$ -/
theorem example2_asymptotic_factor {α : ℂ}
    (hα : (cexp α + cexp (-α) + 1) / 3 = (-2 : ℂ)) (hre : 0 < α.re) :
    cexp (-α) = (((-7 + 3 * Real.sqrt 5) / 2 : ℝ) : ℂ) ∧
      ‖cexp (-α)‖ = (7 - 3 * Real.sqrt 5) / 2 ∧
      (0.145 : ℝ) < (7 - 3 * Real.sqrt 5) / 2 ∧
      (7 - 3 * Real.sqrt 5) / 2 < (0.146 : ℝ) := by
  set r : ℂ := cexp (-α)
  have hexp : cexp α * r = 1 := by
    dsimp [r]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hquad : r ^ 2 + 7 * r + 1 = 0 := by
    have hmul3 : cexp α + r + 1 = -6 := by
      dsimp [r]
      linear_combination 3 * hα
    linear_combination r * hmul3 - hexp
  let r₁ : ℝ := (-7 + 3 * Real.sqrt 5) / 2
  let r₂ : ℝ := (-7 - 3 * Real.sqrt 5) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac : (r - (r₁ : ℂ)) * (r - (r₂ : ℂ)) = 0 := by
    have hprod : (r₁ : ℂ) * (r₂ : ℂ) = 1 := by
      dsimp [r₁, r₂]
      push_cast
      have hsq5c : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by exact_mod_cast hsq5
      linear_combination -(9 / 4 : ℂ) * hsq5c
    have hsum : (r₁ : ℂ) + (r₂ : ℂ) = -7 := by
      dsimp [r₁, r₂]
      push_cast
      ring
    calc
      (r - (r₁ : ℂ)) * (r - (r₂ : ℂ))
        = r ^ 2 - ((r₁ : ℂ) + (r₂ : ℂ)) * r + (r₁ : ℂ) * (r₂ : ℂ) := by ring
      _ = r ^ 2 + 7 * r + 1 := by rw [hsum, hprod]; ring
      _ = 0 := hquad
  have hr_lt : ‖r‖ < 1 := by
    dsimp [r]
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hr_eq : r = (r₁ : ℂ) := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hr2 : r = (r₂ : ℂ) := sub_eq_zero.mp h2
      have hr2_neg : r₂ ≤ 0 := by
        dsimp [r₂]
        linarith [Real.sqrt_nonneg 5]
      have hnorm2 : ‖r‖ = (7 + 3 * Real.sqrt 5) / 2 := by
        rw [hr2, Complex.norm_real, Real.norm_of_nonpos hr2_neg]
        dsimp [r₂]
        ring
      linarith [Real.sqrt_nonneg 5]
  have hr1_neg : r₁ ≤ 0 := by
    dsimp [r₁]
    nlinarith [Real.sqrt_nonneg 5, hsq5]
  have hnorm_eq : ‖r‖ = (7 - 3 * Real.sqrt 5) / 2 := by
    rw [hr_eq, Complex.norm_real, Real.norm_of_nonpos hr1_neg]
    dsimp [r₁]
    ring
  have hlo : (0.145 : ℝ) < (7 - 3 * Real.sqrt 5) / 2 := by
    nlinarith [Real.sqrt_nonneg 5, hsq5]
  have hhi : (7 - 3 * Real.sqrt 5) / 2 < (0.146 : ℝ) := by
    nlinarith [Real.sqrt_nonneg 5, hsq5]
  exact ⟨hr_eq, hnorm_eq, hlo, hhi⟩

end AsymptoticAnalysis

end Papers.arxiv_2504_18465
