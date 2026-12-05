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

public import Papers.arxiv_2504_18465.ChebyshevAcceleration
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Section 2 (Example 1): Linear System and Fox–Parker Asymptotic Analysis (`arXiv:2504.18465v1`)

This module formalizes Example 1 (`\label{ex1}`, `chebyacc.tex:153–222`) of Nurgül Gökgöz,
*Generalized Chebyshev Acceleration* (`arXiv:2504.18465v1`):

* The concrete $4 \times 4$ linear system $A\mathbf{x} = \mathbf{b}$ (`example1A`, `example1B`,
  `example1X`), nonzero diagonal `example1A_diag_ne_zero`, nonsingularity `example1A_det`, and
  unique solution `example1A_mulVec_example1X` and `example1A_mulVec_eq_iff`.
* Jacobi iteration matrix `example1M` and vector `example1G`, linked to the canonical splitting
  constructions via `example1A_jacobiMatrix_eq`, `example1A_jacobiRhs_eq`, and fixed-point
  equation `example1M_mulVec_example1X_add_example1G`.
* Exact characteristic polynomial factorization `example1M_charpoly_eq`, eigenvalue
  characterization `example1M_isRoot_charpoly_iff`, and spectral radius bound
  `example1M_eigenvalue_abs_le_half` showing $\rho = 1/2 < 1$ with eigenvalues
  $\{-1/2, 1/4, 1/6, 1/12\}$.
* Fox–Parker asymptotic Chebyshev iteration (`asymptoticChebyshevIter`,
  `asymptoticChebyshevIter_zero`, `asymptoticChebyshevIter_one`,
  `asymptoticChebyshevIter_add_two`) and error recurrence (`asymptoticChebyshevError`,
  `asymptoticChebyshevError_def`, `asymptoticChebyshevError_add_two`,
  `asymptoticChebyshevError_recurrence`).
* Block $2 \times 2$ companion matrix `asymptoticCompanionMatrix` (`asymptoticCompanionMatrix_def`),
  error transition `asymptoticCompanionMatrix_mulVec_error`, characteristic quadratic equivalence
  `asymptoticCompanionMatrix_mulVec_eigenvector_iff`, and sign-error counterexample
  `printed_asymptoticCompanionMatrix_line213_counterexample` to the $(1, 2)$ block
  $+e^{-2\theta}$ at `chebyacc.tex:213`.
* Hyperbolic-parameter identities `one_add_exp_neg_two_mul_eq_two_exp_neg` and
  `exp_neg_eq_one_sub_sqrt_div_of_cosh_eq_inv`, extremal factorization
  `asymptoticCompanion_quadratic_at_rho`, uniform root-modulus formula
  `asymptoticCompanion_root_norm_eq_of_abs_le`, and numerical convergence factor
  `example1_asymptotic_factor` ($2 - \sqrt{3} \in (0.267, 0.269)$).
-/

public section

namespace Papers.arxiv_2504_18465

open Matrix Polynomial

/-! ### Example 1 (`\label{ex1}`,
  `chebyacc.tex:153–174`): $4 \times 4$ system and Jacobi spectrum -/

/-- Coefficient matrix $A$ of the $4 \times 4$ linear system in Example 1 (`\label{ex1}`,
`chebyacc.tex:155–160`). -/
def example1A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![576, 0, 0, 1;
     144, 144, 0, 5;
     0, 144, 144, 25;
     0, 0, 1, 1]

/-- Right-hand side vector $\mathbf{b} = (577, 293, 313, 2)^T$ in Example 1 (`\label{ex1}`,
`chebyacc.tex:163–164`). -/
def example1B : Fin 4 → ℝ :=
  ![577, 293, 313, 2]

/-- Exact solution vector $\mathbf{x} = (1, 1, 1, 1)^T$ in Example 1 (`\label{ex1}`,
`chebyacc.tex:165`). -/
def example1X : Fin 4 → ℝ :=
  ![1, 1, 1, 1]

/-- Jacobi iteration matrix $M$ of Example 1 (`\label{ex1}`, `chebyacc.tex:166–171`). -/
noncomputable def example1M : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, -1 / 576;
     -1, 0, 0, -5 / 144;
     0, -1, 0, -25 / 144;
     0, 0, -1, 0]

/-- Jacobi right-hand vector $\mathbf{g} = D^{-1}\mathbf{b}$ of Example 1 (`\label{ex1}`,
`chebyacc.tex:171–173`). -/
noncomputable def example1G : Fin 4 → ℝ :=
  ![577 / 576, 293 / 144, 313 / 144, 2]

/-- All diagonal entries of `example1A` are nonzero (`576, 144, 144, 1`). -/
theorem example1A_diag_ne_zero (i : Fin 4) : example1A i i ≠ 0 := by
  fin_cases i <;> norm_num [example1A]

/-- Verification that $\mathbf{x} = (1, 1, 1, 1)^T$ satisfies $A\mathbf{x} = \mathbf{b}$ in
Example 1 (`chebyacc.tex:165`). -/
theorem example1A_mulVec_example1X :
    example1A *ᵥ example1X = example1B := by
  ext i
  fin_cases i <;>
    simp [example1A, example1X, example1B, mulVec, dotProduct, Fin.sum_univ_four] <;>
    norm_num

/-- Determinant of `example1A`: $\det(A) = 10264320 \ne 0$, confirming nonsingularity
(`chebyacc.tex:165`). -/
theorem example1A_det :
    example1A.det = 10264320 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.det_succ_row_zero, Fin.sum_univ_three,
    Fin.sum_univ_two, Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove, example1A]
  norm_num [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]

/-- Uniqueness of the solution $\mathbf{x} = (1, 1, 1, 1)^T$ to $A\mathbf{x} = \mathbf{b}$ in
Example 1 (`chebyacc.tex:165`). -/
theorem example1A_mulVec_eq_iff (x : Fin 4 → ℝ) :
    example1A *ᵥ x = example1B ↔ x = example1X := by
  constructor
  · intro hx
    have hunit : IsUnit example1A.det := isUnit_iff_ne_zero.mpr (by rw [example1A_det]; norm_num)
    have hmul : example1A⁻¹ *ᵥ (example1A *ᵥ x) = example1A⁻¹ *ᵥ (example1A *ᵥ example1X) := by
      rw [hx, example1A_mulVec_example1X]
    rwa [mulVec_mulVec, mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, one_mulVec,
      one_mulVec] at hmul
  · rintro rfl
    exact example1A_mulVec_example1X

private lemma example1A_diagPart_inv :
    example1A.diagPart⁻¹ = Matrix.diagonal ![1 / 576, 1 / 144, 1 / 144, 1] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.diagPart_def, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [example1A]

/-- The canonical Jacobi iteration matrix `example1A.jacobiMatrix` equals `example1M`
(`chebyacc.tex:166–171`). -/
theorem example1A_jacobiMatrix_eq :
    example1A.jacobiMatrix = example1M := by
  ext i j
  rw [Matrix.jacobiMatrix_def, example1A_diagPart_inv, Matrix.diagPart_def, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [example1A, example1M] <;>
    norm_num

/-- The canonical Jacobi right-hand vector `jacobiRhs example1A example1B` equals `example1G`
(`chebyacc.tex:171–173`). -/
theorem example1A_jacobiRhs_eq :
    jacobiRhs example1A example1B = example1G := by
  ext i
  rw [jacobiRhs_def, example1A_diagPart_inv]
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_four, example1B, example1G] <;>
    norm_num

/-- Fixed-point relation $M\mathbf{x} + \mathbf{g} = \mathbf{x}$ for Example 1
(`chebyacc.tex:165–173`). -/
theorem example1M_mulVec_example1X_add_example1G :
    example1M *ᵥ example1X + example1G = example1X := by
  rw [← example1A_jacobiMatrix_eq, ← example1A_jacobiRhs_eq]
  exact (jacobi_fixedPoint_iff example1A_diag_ne_zero example1B example1X).mpr
    example1A_mulVec_example1X

/-- Exact characteristic polynomial of the Jacobi iteration matrix `example1M` in Example 1
(`chebyacc.tex:174`):
$$\det(\lambda I - M) = (\lambda + 1/2)(\lambda - 1/4)(\lambda - 1/6)(\lambda - 1/12).$$ -/
theorem example1M_charpoly_eq :
    example1M.charpoly =
      (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) *
        (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) *
        (Polynomial.X - Polynomial.C (1 / 6 : ℝ)) *
        (Polynomial.X - Polynomial.C (1 / 12 : ℝ)) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.charmatrix_apply, example1M,
    Matrix.det_succ_row_zero, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.det_unique,
    Fin.default_eq_zero, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.succAbove]
  norm_num [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h1 : Polynomial.C (1 / 2 : ℝ) - Polynomial.C (1 / 4 : ℝ) -
      Polynomial.C (1 / 6 : ℝ) - Polynomial.C (1 / 12 : ℝ) = 0 := by
    simp only [← Polynomial.C_sub]
    norm_num
  have h2 : -(Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 4 : ℝ)) -
      Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 6 : ℝ) -
      Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 12 : ℝ) +
      Polynomial.C (1 / 4 : ℝ) * Polynomial.C (1 / 6 : ℝ) +
      Polynomial.C (1 / 4 : ℝ) * Polynomial.C (1 / 12 : ℝ) +
      Polynomial.C (1 / 6 : ℝ) * Polynomial.C (1 / 12 : ℝ) =
      -Polynomial.C (25 / 144 : ℝ) := by
    simp only [← Polynomial.C_mul, ← Polynomial.C_add, ← Polynomial.C_sub, ← Polynomial.C_neg]
    norm_num
  have h3 : Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 4 : ℝ) * Polynomial.C (1 / 6 : ℝ) +
      Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 4 : ℝ) * Polynomial.C (1 / 12 : ℝ) +
      Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 6 : ℝ) * Polynomial.C (1 / 12 : ℝ) -
      Polynomial.C (1 / 4 : ℝ) * Polynomial.C (1 / 6 : ℝ) * Polynomial.C (1 / 12 : ℝ) =
      Polynomial.C (5 / 144 : ℝ) := by
    simp only [← Polynomial.C_mul, ← Polynomial.C_add, ← Polynomial.C_sub]
    norm_num
  have h4 : Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 4 : ℝ) *
      Polynomial.C (1 / 6 : ℝ) * Polynomial.C (1 / 12 : ℝ) =
      Polynomial.C (1 / 576 : ℝ) := by
    simp only [← Polynomial.C_mul]
    norm_num
  calc
    Polynomial.X * (Polynomial.X * (Polynomial.X * Polynomial.X +
        -Polynomial.C (25 / 144 : ℝ)) + Polynomial.C (5 / 144 : ℝ)) +
        -Polynomial.C (1 / 576 : ℝ)
      = Polynomial.X ^ 4 + (-Polynomial.C (25 / 144 : ℝ)) * Polynomial.X ^ 2 +
          Polynomial.C (5 / 144 : ℝ) * Polynomial.X - Polynomial.C (1 / 576 : ℝ) := by
        ring
    _ = Polynomial.X ^ 4 +
          (Polynomial.C (1 / 2 : ℝ) - Polynomial.C (1 / 4 : ℝ) -
            Polynomial.C (1 / 6 : ℝ) - Polynomial.C (1 / 12 : ℝ)) * Polynomial.X ^ 3 +
          (-(Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 4 : ℝ)) -
            Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 6 : ℝ) -
            Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 12 : ℝ) +
            Polynomial.C (1 / 4 : ℝ) * Polynomial.C (1 / 6 : ℝ) +
            Polynomial.C (1 / 4 : ℝ) * Polynomial.C (1 / 12 : ℝ) +
            Polynomial.C (1 / 6 : ℝ) * Polynomial.C (1 / 12 : ℝ)) * Polynomial.X ^ 2 +
          (Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 4 : ℝ) * Polynomial.C (1 / 6 : ℝ) +
            Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 4 : ℝ) * Polynomial.C (1 / 12 : ℝ) +
            Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 6 : ℝ) * Polynomial.C (1 / 12 : ℝ) -
            Polynomial.C (1 / 4 : ℝ) * Polynomial.C (1 / 6 : ℝ) * Polynomial.C (1 / 12 : ℝ)) *
            Polynomial.X -
          Polynomial.C (1 / 2 : ℝ) * Polynomial.C (1 / 4 : ℝ) *
            Polynomial.C (1 / 6 : ℝ) * Polynomial.C (1 / 12 : ℝ) := by
        rw [h1, h2, h3, h4]
        ring
    _ = (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) *
          (Polynomial.X - Polynomial.C (1 / 4 : ℝ)) *
          (Polynomial.X - Polynomial.C (1 / 6 : ℝ)) *
          (Polynomial.X - Polynomial.C (1 / 12 : ℝ)) := by
        ring

/-- The eigenvalues (roots of the characteristic polynomial) of the Jacobi iteration matrix
`example1M` in Example 1 are $-1/2$, $1/4$, $1/6$, and $1/12$ (`chebyacc.tex:174`). -/
theorem example1M_isRoot_charpoly_iff (μ : ℝ) :
    example1M.charpoly.IsRoot μ ↔
      μ = -1 / 2 ∨ μ = 1 / 4 ∨ μ = 1 / 6 ∨ μ = 1 / 12 := by
  rw [Polynomial.IsRoot.def, example1M_charpoly_eq]
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (((h | h) | h) | h)
    · left; linarith
    · right; left; exact h
    · right; right; left; exact h
    · right; right; right; exact h
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num

/-- Every eigenvalue $\mu$ of `example1M` satisfies $|\mu| \le \rho = 1/2 < 1$, with maximum
modulus $\rho = 1/2$ attained at $\mu = -1/2$ (`chebyacc.tex:174`). -/
theorem example1M_eigenvalue_abs_le_half :
    (example1M.charpoly.IsRoot (-1 / 2) ∧ |(-1 / 2 : ℝ)| = 1 / 2) ∧
      ∀ μ : ℝ, example1M.charpoly.IsRoot μ → |μ| ≤ 1 / 2 := by
  refine ⟨⟨(example1M_isRoot_charpoly_iff (-1 / 2)).mpr (Or.inl rfl), by norm_num⟩, ?_⟩
  intro μ hμ
  rw [example1M_isRoot_charpoly_iff] at hμ
  rcases hμ with rfl | rfl | rfl | rfl <;> norm_num

/-! ### Fox–Parker asymptotic Chebyshev recurrence and block companion analysis
(`chebyacc.tex:201–221`) -/

section FoxParkerAsymptotics

variable {I : Type*}

/-- Asymptotic Chebyshev iterative process (`chebyacc.tex:203`):
$$\mathbf{y}^{(m)} = (1 + e^{-2\theta})(M\mathbf{y}^{(m-1)} + \mathbf{g}) -
e^{-2\theta}\mathbf{y}^{(m-2)}, \quad m \ge 2.$$ -/
noncomputable def asymptoticChebyshevIter [Fintype I] (θ : ℝ) (M : Matrix I I ℝ)
    (g y₀ y₁ : I → ℝ) : ℕ → I → ℝ
  | 0 => y₀
  | 1 => y₁
  | m + 2 =>
    (1 + Real.exp (-2 * θ)) • (M *ᵥ asymptoticChebyshevIter θ M g y₀ y₁ (m + 1) + g) -
      Real.exp (-2 * θ) • asymptoticChebyshevIter θ M g y₀ y₁ m

/-- At step $0$, `asymptoticChebyshevIter` returns $\mathbf{y}_0$. -/
@[simp]
theorem asymptoticChebyshevIter_zero [Fintype I] (θ : ℝ) (M : Matrix I I ℝ) (g y₀ y₁ : I → ℝ) :
    asymptoticChebyshevIter θ M g y₀ y₁ 0 = y₀ := by
  rfl

/-- At step $1$, `asymptoticChebyshevIter` returns $\mathbf{y}_1$. -/
@[simp]
theorem asymptoticChebyshevIter_one [Fintype I] (θ : ℝ) (M : Matrix I I ℝ) (g y₀ y₁ : I → ℝ) :
    asymptoticChebyshevIter θ M g y₀ y₁ 1 = y₁ := by
  rfl

/-- Two-step update of `asymptoticChebyshevIter` at $m + 2$ (`chebyacc.tex:203`). -/
@[simp]
theorem asymptoticChebyshevIter_add_two [Fintype I] (θ : ℝ) (M : Matrix I I ℝ)
    (g y₀ y₁ : I → ℝ) (m : ℕ) :
    asymptoticChebyshevIter θ M g y₀ y₁ (m + 2) =
      (1 + Real.exp (-2 * θ)) • (M *ᵥ asymptoticChebyshevIter θ M g y₀ y₁ (m + 1) + g) -
        Real.exp (-2 * θ) • asymptoticChebyshevIter θ M g y₀ y₁ m := by
  rfl

/-- Asymptotic error vector $\eta^{(m)} = \mathbf{x} - \mathbf{y}^{(m)}$ (`chebyacc.tex:206–208`).
-/
noncomputable def asymptoticChebyshevError [Fintype I] (x : I → ℝ) (θ : ℝ) (M : Matrix I I ℝ)
    (g y₀ y₁ : I → ℝ) (m : ℕ) : I → ℝ :=
  x - asymptoticChebyshevIter θ M g y₀ y₁ m

/-- Definitional expansion of `asymptoticChebyshevError`. -/
theorem asymptoticChebyshevError_def [Fintype I] (x : I → ℝ) (θ : ℝ) (M : Matrix I I ℝ)
    (g y₀ y₁ : I → ℝ) (m : ℕ) :
    asymptoticChebyshevError x θ M g y₀ y₁ m = x - asymptoticChebyshevIter θ M g y₀ y₁ m := by
  rfl

/-- Asymptotic error recurrence (`chebyacc.tex:207`): when $M\mathbf{x} + \mathbf{g} = \mathbf{x}$,
$$\eta^{(m+2)} = (1 + e^{-2\theta}) M \eta^{(m+1)} - e^{-2\theta}\eta^{(m)}.$$ -/
theorem asymptoticChebyshevError_add_two [Fintype I] {M : Matrix I I ℝ} {g x : I → ℝ}
    (hx : M *ᵥ x + g = x) (θ : ℝ) (y₀ y₁ : I → ℝ) (m : ℕ) :
    asymptoticChebyshevError x θ M g y₀ y₁ (m + 2) =
      (1 + Real.exp (-2 * θ)) • (M *ᵥ asymptoticChebyshevError x θ M g y₀ y₁ (m + 1)) -
        Real.exp (-2 * θ) • asymptoticChebyshevError x θ M g y₀ y₁ m := by
  rw [asymptoticChebyshevError_def, asymptoticChebyshevError_def, asymptoticChebyshevError_def,
    asymptoticChebyshevIter_add_two, mulVec_sub]
  have hx_split : x = (1 + Real.exp (-2 * θ)) • (M *ᵥ x + g) - Real.exp (-2 * θ) • x := by
    rw [hx, ← sub_smul, add_sub_cancel_right, one_smul]
  conv_lhs =>
    enter [1]
    rw [hx_split]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Asymptotic error recurrence for general $m \ge 2$ (`chebyacc.tex:207`). -/
theorem asymptoticChebyshevError_recurrence [Fintype I] {M : Matrix I I ℝ} {g x : I → ℝ}
    (hx : M *ᵥ x + g = x) (θ : ℝ) (y₀ y₁ : I → ℝ) {m : ℕ} (hm : 2 ≤ m) :
    asymptoticChebyshevError x θ M g y₀ y₁ m =
      (1 + Real.exp (-2 * θ)) • (M *ᵥ asymptoticChebyshevError x θ M g y₀ y₁ (m - 1)) -
        Real.exp (-2 * θ) • asymptoticChebyshevError x θ M g y₀ y₁ (m - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : k + 2 - 1 = k + 1 := by omega
  have h2 : k + 2 - 2 = k := by omega
  rw [add_comm 2 k, asymptoticChebyshevError_add_two hx, h1, h2]

/-- The $2 \times 2$ block companion matrix governing the asymptotic error transition
$(\eta^{(m+1)}, \eta^{(m)}) \mapsto (\eta^{(m+2)}, \eta^{(m+1)})$ (`chebyacc.tex:210–216`, with
top-right block $-e^{-2\theta} I$ matching the $-\,e^{-2\theta}\eta^{(m)}$ term of line 207 and
the $+\,e^{-2\theta}$ term of the characteristic quadratic on line 218). -/
noncomputable def asymptoticCompanionMatrix [DecidableEq I] (θ : ℝ) (M : Matrix I I ℝ) :
    Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  Matrix.fromBlocks ((1 + Real.exp (-2 * θ)) • M) (-Real.exp (-2 * θ) • (1 : Matrix I I ℝ)) 1 0

/-- Definitional expansion of `asymptoticCompanionMatrix`. -/
theorem asymptoticCompanionMatrix_def [DecidableEq I] (θ : ℝ) (M : Matrix I I ℝ) :
    asymptoticCompanionMatrix θ M =
      Matrix.fromBlocks ((1 + Real.exp (-2 * θ)) • M)
        (-Real.exp (-2 * θ) • (1 : Matrix I I ℝ)) 1 0 := by
  rfl

/-- Block matrix form of the asymptotic error iteration (`chebyacc.tex:210–216`). -/
theorem asymptoticCompanionMatrix_mulVec_error [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} {g x : I → ℝ} (hx : M *ᵥ x + g = x) (θ : ℝ) (y₀ y₁ : I → ℝ) (m : ℕ) :
    asymptoticCompanionMatrix θ M *ᵥ
        Sum.elim (asymptoticChebyshevError x θ M g y₀ y₁ (m + 1))
          (asymptoticChebyshevError x θ M g y₀ y₁ m) =
      Sum.elim (asymptoticChebyshevError x θ M g y₀ y₁ (m + 2))
        (asymptoticChebyshevError x θ M g y₀ y₁ (m + 1)) := by
  rw [asymptoticCompanionMatrix_def, Matrix.fromBlocks_mulVec]
  ext (i | i)
  · simp [asymptoticChebyshevError_add_two hx, neg_mulVec, smul_mulVec, sub_eq_add_neg]
  · simp

/-- Eigenvalue equation for the $2 \times 2$ block companion matrix (`chebyacc.tex:217–218`): for
an eigenvector $M\mathbf{v} = \lambda\mathbf{v}$ with $\mathbf{v} \ne 0$, the block vector
$(\mu\mathbf{v}, \mathbf{v})^T$ is an eigenvector of `asymptoticCompanionMatrix θ M` with
eigenvalue $\mu$ if and only if
$$\mu^2 - \mu(1 + e^{-2\theta})\lambda + e^{-2\theta} = 0.$$ -/
theorem asymptoticCompanionMatrix_mulVec_eigenvector_iff [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} {v : I → ℝ} (hv_ne : v ≠ 0) {μ_M : ℝ} (hv : M *ᵥ v = μ_M • v)
    (θ μ : ℝ) :
    asymptoticCompanionMatrix θ M *ᵥ Sum.elim (μ • v) v = μ • Sum.elim (μ • v) v ↔
      μ ^ 2 - μ * (1 + Real.exp (-2 * θ)) * μ_M + Real.exp (-2 * θ) = 0 := by
  rw [asymptoticCompanionMatrix_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, smul_mulVec, mulVec_smul, hv, one_mulVec,
    zero_mulVec, add_zero]
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i : I, v i ≠ 0 := Function.ne_iff.mp hv_ne
    have hi_eq := congr_fun h (Sum.inl i)
    simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi_eq
    have hmul : (μ ^ 2 - μ * (1 + Real.exp (-2 * θ)) * μ_M + Real.exp (-2 * θ)) * v i = 0 := by
      linarith
    exact (mul_eq_zero.mp hmul).resolve_right hi
  · intro hquad
    ext (i | i)
    · simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(v i) * hquad
    · simp

private lemma printed_asymptoticCompanionMatrix_eigenvector_iff [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} {v : I → ℝ} (hv_ne : v ≠ 0) {μ_M : ℝ} (hv : M *ᵥ v = μ_M • v)
    (θ μ : ℝ) :
    Matrix.fromBlocks ((1 + Real.exp (-2 * θ)) • M)
        (Real.exp (-2 * θ) • (1 : Matrix I I ℝ)) 1 0 *ᵥ Sum.elim (μ • v) v =
      μ • Sum.elim (μ • v) v ↔
      μ ^ 2 - μ * (1 + Real.exp (-2 * θ)) * μ_M - Real.exp (-2 * θ) = 0 := by
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, smul_mulVec, mulVec_smul, hv, one_mulVec,
    zero_mulVec, add_zero]
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i : I, v i ≠ 0 := Function.ne_iff.mp hv_ne
    have hi_eq := congr_fun h (Sum.inl i)
    simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi_eq
    have hmul : (μ ^ 2 - μ * (1 + Real.exp (-2 * θ)) * μ_M - Real.exp (-2 * θ)) * v i = 0 := by
      linarith
    exact (mul_eq_zero.mp hmul).resolve_right hi
  · intro hquad
    ext (i | i)
    · simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(v i) * hquad
    · simp

/-- Counterexample to the sign of the $(1, 2)$ block $+e^{-2\theta}\mathbf{I}$ printed in
`chebyacc.tex:213`: replacing $-e^{-2\theta}\mathbf{I}$ by $+e^{-2\theta}\mathbf{I}$ fails to
reproduce `asymptoticChebyshevError_add_two` (`chebyacc.tex:207`) and instead yields the
characteristic quadratic $\mu^2 - \mu(1 + e^{-2\theta})\lambda - e^{-2\theta} = 0$ rather than
the `+ e^{-2\theta}` quadratic of `chebyacc.tex:218`. -/
theorem printed_asymptoticCompanionMatrix_line213_counterexample :
    (let M : Matrix (Fin 1) (Fin 1) ℝ := 0
     let g : Fin 1 → ℝ := 0
     let x : Fin 1 → ℝ := 0
     let y₀ : Fin 1 → ℝ := ![-1]
     let y₁ : Fin 1 → ℝ := 0
     let θ : ℝ := 1
     let printedB : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
       Matrix.fromBlocks ((1 + Real.exp (-2 * θ)) • M)
         (Real.exp (-2 * θ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0
     let err := asymptoticChebyshevError x θ M g y₀ y₁
     0 < θ ∧ M *ᵥ x + g = x ∧
     printedB *ᵥ Sum.elim (err 1) (err 0) ≠ Sum.elim (err 2) (err 1)) ∧
    (∀ θ μ μ_M : ℝ,
      let M : Matrix (Fin 1) (Fin 1) ℝ := μ_M • 1
      let v : Fin 1 → ℝ := ![1]
      M *ᵥ v = μ_M • v ∧ v ≠ 0 ∧
      (Matrix.fromBlocks ((1 + Real.exp (-2 * θ)) • M)
          (Real.exp (-2 * θ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 0 *ᵥ
        Sum.elim (μ • v) v = μ • Sum.elim (μ • v) v ↔
        μ ^ 2 - μ * (1 + Real.exp (-2 * θ)) * μ_M - Real.exp (-2 * θ) = 0)) := by
  constructor
  · dsimp only
    have hx : (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (0 : Fin 1 → ℝ) + 0 = 0 := by simp
    refine ⟨by norm_num, hx, ?_⟩
    intro hEq
    have h0 := congr_fun hEq (Sum.inl 0)
    rw [Matrix.fromBlocks_mulVec] at h0
    simp only [Sum.elim_inl, smul_mulVec, zero_mulVec, smul_zero, one_mulVec,
      zero_add, Sum.elim_comp_inr, Pi.smul_apply, smul_eq_mul,
      asymptoticChebyshevError_add_two hx] at h0
    have herr0 : asymptoticChebyshevError (0 : Fin 1 → ℝ) 1 0 0 ![-1] 0 0 0 = 1 := by
      simp [asymptoticChebyshevError_def]
    change Real.exp (-2 * 1) * asymptoticChebyshevError (0 : Fin 1 → ℝ) 1 0 0 ![-1] 0 0 0 =
      0 - Real.exp (-2 * 1) * asymptoticChebyshevError (0 : Fin 1 → ℝ) 1 0 0 ![-1] 0 0 0 at h0
    rw [herr0] at h0
    linarith [Real.exp_pos (-2 * (1 : ℝ))]
  · intro θ μ μ_M
    dsimp only
    have hv : (μ_M • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ ![1] = μ_M • ![1] := by
      rw [smul_mulVec, one_mulVec]
    have hv_ne : (![1] : Fin 1 → ℝ) ≠ 0 := by
      intro h
      have h0 := congr_fun h 0
      simp only [Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply] at h0
      norm_num at h0
    exact ⟨hv, hv_ne, printed_asymptoticCompanionMatrix_eigenvector_iff hv_ne hv θ μ⟩

/-- When $1/\rho = \cosh\theta$, $(1 + e^{-2\theta})\rho = 2 e^{-\theta}$ (`chebyacc.tex:201,
218–220`). -/
theorem one_add_exp_neg_two_mul_eq_two_exp_neg {θ ρ : ℝ} (hρ_pos : 0 < ρ)
    (hcosh : 1 / ρ = Real.cosh θ) :
    (1 + Real.exp (-2 * θ)) * ρ = 2 * Real.exp (-θ) := by
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hcosh_exp : Real.cosh θ = (Real.exp θ + Real.exp (-θ)) / 2 := Real.cosh_eq θ
  have hexp_mul : Real.exp θ * Real.exp (-θ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_two : Real.exp (-2 * θ) = Real.exp (-θ) * Real.exp (-θ) := by
    rw [← Real.exp_add]
    ring_nf
  have hinv : 1 = ρ * (Real.exp θ + Real.exp (-θ)) / 2 := by
    have h1 := hcosh
    rw [hcosh_exp] at h1
    have h2 : 1 = (Real.exp θ + Real.exp (-θ)) / 2 * ρ := (div_eq_iff hρ_ne).mp h1
    linarith
  calc
    (1 + Real.exp (-2 * θ)) * ρ
      = (Real.exp θ * Real.exp (-θ) + Real.exp (-θ) * Real.exp (-θ)) * ρ := by
        rw [hexp_mul, hexp_two]
    _ = 2 * (ρ * (Real.exp θ + Real.exp (-θ)) / 2) * Real.exp (-θ) := by ring
    _ = 2 * 1 * Real.exp (-θ) := by rw [← hinv]
    _ = 2 * Real.exp (-θ) := by ring

/-- Equation on lines 220–221 of `chebyacc.tex`: when $\theta > 0$ and $1/\rho = \cosh\theta$
(so $0 < \rho < 1$),
$$e^{-\theta} = \frac{1 - \sqrt{1 - \rho^2}}{\rho}.$$ -/
theorem exp_neg_eq_one_sub_sqrt_div_of_cosh_eq_inv {θ ρ : ℝ} (hθ : 0 < θ) (hρ_pos : 0 < ρ)
    (hcosh : 1 / ρ = Real.cosh θ) :
    Real.exp (-θ) = (1 - Real.sqrt (1 - ρ ^ 2)) / ρ := by
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hprod : (1 + Real.exp (-2 * θ)) * ρ = 2 * Real.exp (-θ) :=
    one_add_exp_neg_two_mul_eq_two_exp_neg hρ_pos hcosh
  have hexp_two : Real.exp (-2 * θ) = Real.exp (-θ) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have h1_sub_sq : 1 - ρ ^ 2 = (1 - ρ * Real.exp (-θ)) ^ 2 := by
    have hrel : ρ + ρ * Real.exp (-θ) ^ 2 = 2 * Real.exp (-θ) := by
      calc
        ρ + ρ * Real.exp (-θ) ^ 2 = (1 + Real.exp (-2 * θ)) * ρ := by
          rw [hexp_two]
          ring
        _ = 2 * Real.exp (-θ) := hprod
    calc
      1 - ρ ^ 2 = 1 - ρ ^ 2 + (ρ + ρ * Real.exp (-θ) ^ 2 - 2 * Real.exp (-θ)) * ρ := by
        rw [hrel, sub_self, zero_mul, add_zero]
      _ = (1 - ρ * Real.exp (-θ)) ^ 2 := by ring
  have hexp_lt_one : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hcosh_gt_one : 1 < Real.cosh θ := by
    rw [Real.cosh_eq]
    have hprod1 : Real.exp θ * Real.exp (-θ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq_pos : 0 < (Real.exp θ - 1) ^ 2 :=
      sq_pos_of_ne_zero (by linarith [Real.one_lt_exp_iff.mpr hθ])
    nlinarith [Real.exp_pos (-θ)]
  have hρ_lt_one : ρ < 1 := by
    have hinv_gt : 1 < 1 / ρ := by linarith
    rw [one_div] at hinv_gt
    exact (one_lt_inv₀ hρ_pos).mp hinv_gt
  have hnonneg : 0 ≤ 1 - ρ * Real.exp (-θ) := by
    nlinarith [Real.exp_pos (-θ), hexp_lt_one, hρ_lt_one]
  rw [h1_sub_sq, Real.sqrt_sq hnonneg]
  field_simp [hρ_ne]
  ring

/-- At the extremal eigenvalues $\lambda = \pm\rho$ where $1/\rho = \cosh\theta$ ($\theta > 0$),
the characteristic quadratic $\mu^2 - \mu(1 + e^{-2\theta})\lambda + e^{-2\theta}$ factors as a
perfect square $(\mu \mp e^{-\theta})^2$, so the unique root at $|\lambda| = \rho$ has absolute
value $|\mu|_{\max} = e^{-\theta} = \frac{1 - \sqrt{1 - \rho^2}}{\rho}$ (`chebyacc.tex:218–221`).
-/
theorem asymptoticCompanion_quadratic_at_rho {θ ρ : ℝ} (hθ : 0 < θ) (hρ_pos : 0 < ρ)
    (hcosh : 1 / ρ = Real.cosh θ) (μ : ℝ) :
    (μ ^ 2 - μ * (1 + Real.exp (-2 * θ)) * ρ + Real.exp (-2 * θ) =
      (μ - Real.exp (-θ)) ^ 2) ∧
    (μ ^ 2 - μ * (1 + Real.exp (-2 * θ)) * (-ρ) + Real.exp (-2 * θ) =
      (μ + Real.exp (-θ)) ^ 2) ∧
    (|Real.exp (-θ)| = (1 - Real.sqrt (1 - ρ ^ 2)) / ρ ∧
      |-Real.exp (-θ)| = (1 - Real.sqrt (1 - ρ ^ 2)) / ρ) := by
  have hprod : (1 + Real.exp (-2 * θ)) * ρ = 2 * Real.exp (-θ) :=
    one_add_exp_neg_two_mul_eq_two_exp_neg hρ_pos hcosh
  have hexp_two : Real.exp (-2 * θ) = Real.exp (-θ) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  refine ⟨?_, ?_, ?_⟩
  · calc
      μ ^ 2 - μ * (1 + Real.exp (-2 * θ)) * ρ + Real.exp (-2 * θ)
        = μ ^ 2 - μ * ((1 + Real.exp (-2 * θ)) * ρ) + Real.exp (-θ) ^ 2 := by
          rw [hexp_two, mul_assoc]
      _ = μ ^ 2 - μ * (2 * Real.exp (-θ)) + Real.exp (-θ) ^ 2 := by rw [hprod]
      _ = (μ - Real.exp (-θ)) ^ 2 := by ring
  · calc
      μ ^ 2 - μ * (1 + Real.exp (-2 * θ)) * (-ρ) + Real.exp (-2 * θ)
        = μ ^ 2 + μ * ((1 + Real.exp (-2 * θ)) * ρ) + Real.exp (-θ) ^ 2 := by
          rw [hexp_two]
          ring
      _ = μ ^ 2 + μ * (2 * Real.exp (-θ)) + Real.exp (-θ) ^ 2 := by rw [hprod]
      _ = (μ + Real.exp (-θ)) ^ 2 := by ring
  · rw [abs_neg, abs_of_pos (Real.exp_pos (-θ)),
      exp_neg_eq_one_sub_sqrt_div_of_cosh_eq_inv hθ hρ_pos hcosh]
    exact ⟨rfl, rfl⟩

/-- Uniform spectral modulus identity for the asymptotic $2 \times 2$ companion matrix
(`chebyacc.tex:218–220`): whenever $\theta > 0$, $1/\rho = \cosh\theta$ ($\rho > 0$), and
$\lambda \in [-\rho, \rho]$, every complex root $\mu \in \mathbb{C}$ of
$$\mu^2 - \mu(1 + e^{-2\theta})\lambda + e^{-2\theta} = 0$$
satisfies $\|\mu\| = e^{-\theta} = \frac{1 - \sqrt{1 - \rho^2}}{\rho}$. -/
theorem asymptoticCompanion_root_norm_eq_of_abs_le {θ ρ : ℝ} (hθ : 0 < θ) (hρ_pos : 0 < ρ)
    (hcosh : 1 / ρ = Real.cosh θ) {μ_M : ℝ} (hμ_M : |μ_M| ≤ ρ) {μ : ℂ}
    (hroot : μ ^ 2 - μ * ((1 + Real.exp (-2 * θ) : ℝ) : ℂ) * (μ_M : ℂ) +
      (Real.exp (-2 * θ) : ℂ) = 0) :
    ‖μ‖ = Real.exp (-θ) ∧ ‖μ‖ = (1 - Real.sqrt (1 - ρ ^ 2)) / ρ := by
  let a : ℝ := 1 + Real.exp (-2 * θ)
  let b : ℝ := a * μ_M
  let c : ℝ := Real.exp (-2 * θ)
  have ha_pos : 0 < a := by positivity
  have hprod : a * ρ = 2 * Real.exp (-θ) :=
    one_add_exp_neg_two_mul_eq_two_exp_neg hρ_pos hcosh
  have hb_abs : |b| ≤ 2 * Real.exp (-θ) := by
    calc
      |b| = a * |μ_M| := by rw [abs_mul, abs_of_pos ha_pos]
      _ ≤ a * ρ := mul_le_mul_of_nonneg_left hμ_M ha_pos.le
      _ = 2 * Real.exp (-θ) := hprod
  have hc_eq : c = Real.exp (-θ) ^ 2 := by
    dsimp [c]
    rw [sq, ← Real.exp_add]
    ring_nf
  have hdisc : b ^ 2 ≤ 4 * c := by
    have hb_sq : b ^ 2 ≤ (2 * Real.exp (-θ)) ^ 2 := by
      rw [← sq_abs b]
      exact sq_le_sq' (by linarith [abs_nonneg b]) hb_abs
    calc
      b ^ 2 ≤ (2 * Real.exp (-θ)) ^ 2 := hb_sq
      _ = 4 * Real.exp (-θ) ^ 2 := by ring
      _ = 4 * c := by rw [← hc_eq]
  have hpoly : μ ^ 2 - (b : ℂ) * μ + (c : ℂ) = 0 := by
    convert hroot using 1
    dsimp [a, b, c]
    push_cast
    ring
  have hre : μ.re ^ 2 - μ.im ^ 2 - b * μ.re + c = 0 := by
    have h0 := congr_arg Complex.re hpoly
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, sq, zero_mul, sub_zero, Complex.zero_re] at h0
    linarith
  have him : (2 * μ.re - b) * μ.im = 0 := by
    have h0 := congr_arg Complex.im hpoly
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, sq, zero_mul, add_zero, Complex.zero_im] at h0
    linarith
  have hnormSq : Complex.normSq μ = c := by
    rw [Complex.normSq_apply]
    rcases mul_eq_zero.mp him with hlin | him0
    · have hb_eq : b = 2 * μ.re := by linarith
      rw [hb_eq] at hre
      linarith
    · rw [him0] at hre ⊢
      have hsq : (2 * μ.re - b) ^ 2 = b ^ 2 - 4 * c := by linarith
      have hsq0 : (2 * μ.re - b) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * μ.re - b)]
      have hlin : 2 * μ.re - b = 0 := sq_eq_zero_iff.mp hsq0
      have hre_eq : μ.re = b / 2 := by linarith
      have hbc : b ^ 2 = 4 * c := by linarith
      calc
        μ.re * μ.re + 0 * 0 = (b / 2) ^ 2 := by rw [hre_eq]; ring
        _ = b ^ 2 / 4 := by ring
        _ = c := by rw [hbc]; ring
  have hnorm_sq : ‖μ‖ ^ 2 = Real.exp (-θ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hnormSq, hc_eq]
  have hnorm : ‖μ‖ = Real.exp (-θ) := by
    rw [← abs_of_nonneg (norm_nonneg μ), ← abs_of_pos (Real.exp_pos (-θ)),
      ← sq_eq_sq_iff_abs_eq_abs]
    exact hnorm_sq
  exact ⟨hnorm, hnorm.trans (exp_neg_eq_one_sub_sqrt_div_of_cosh_eq_inv hθ hρ_pos hcosh)⟩

/-- Numerical asymptotic convergence factor in Example 1 (`\label{ex1}`, `chebyacc.tex:220–221`):
for $\rho = 1/2$,
$$|\mu|_{\max} = \frac{1 - \sqrt{1 - (1/2)^2}}{1/2} = 2 - \sqrt{3} \in (0.267, 0.269).$$ -/
theorem example1_asymptotic_factor :
    (1 - Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) / (1 / 2 : ℝ) = 2 - Real.sqrt 3 ∧
      (0.267 : ℝ) < 2 - Real.sqrt 3 ∧ 2 - Real.sqrt 3 < (0.269 : ℝ) := by
  have hsqrt : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    rw [show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hlt1 : (1.731 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.731)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt2 : Real.sqrt 3 < (1.733 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.733)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, by linarith, by linarith⟩
  rw [hsqrt]
  ring

end FoxParkerAsymptotics

end Papers.arxiv_2504_18465
