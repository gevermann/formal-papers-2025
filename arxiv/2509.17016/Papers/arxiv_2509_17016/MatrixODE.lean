module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Bar-Shalom, Alexander Ovseevich,
   Michael Margaliot, "Guardian maps for continuous-time systems: A Lie-algebraic approach",
   arXiv:2509.17016, https://arxiv.org/abs/2509.17016v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2509_17016.Compound
public import Papers.arxiv_2509_17016.Guardian
public import Papers.arxiv_2509_17016.Schlaflian

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed

/-!
# Matrix Differential Equation Approach to Guardian Representations

This module formalizes the appendix of Bar-Shalom, Ovseevich, and Margaliot, *Guardian maps for
continuous-time systems: A Lie-algebraic approach* (`arXiv:2509.17016`), establishing the matrix
Lyapunov differential equation $\dot X(t) = A X(t) + X(t) A^\top$ and its induced linear ODEs
under row-stacking vectorization ($A \oplus A$), symmetric restriction ($L_2(A)$), and
skew-symmetric restriction ($A^{[2]}$) under standard Lean axioms.

## Main declarations

* `matrixLyapRHS`, `matrixLyapSol`, `hasDerivAt_matrixLyapSol`, `eq_matrixLyapSol_of_hasDerivAt`:
  the matrix differential equation $\dot X(t) = A X(t) + X(t) A^\top$ and uniqueness of its
  solution $e^{At} X(0) e^{A^\top t}$.
* `rowVecProd`, `rowVec`, `rowVecProdLinearEquiv`, `rowVecLinearEquiv`, `rowVec_fin_two`,
  `rowVecProd_mul_left`, `rowVecProd_mul_transpose_right`, `rowVecProd_add_mul_transpose`,
  `rowVec_add_mul_transpose`, `hasDerivAt_rowVecProd_of_ode`, `hasDerivAt_rowVec_of_ode`:
  row-stacking vectorization and its induced Kronecker-sum ODE governed by $A \oplus A$.
* `symmVec`, `symmVec_fin_two`, `lowerSchlaflian_two_mulVec_symmVec`,
  `lowerSchlaflian_two_mulVec_symmVec_fin_two`, `isSymm_matrixLyapSol`, `prop_symm_ode`,
  `symmVec_outer`, `hasDerivAt_outer_of_ode`: invariance of symmetry and reduction of the matrix
  ODE on symmetric matrices to $\dot w = L_2(A) w$.
* `skewVec`, `stdSkewBasis`, `pairCol`, `basisWedgeVec`, `skewLiftOp`,
  `skewLiftOp_basisWedgeVec_single`, `skewLiftOp_basisWedgeVec_single_any`,
  `skewLiftOp_skewVec`, `skewVec_skewLiftOp`, `skewLiftOp_isSkewSymm`, `lemma_la2`,
  `skewLiftOp_mulVec_lexAddCompound`, `lexAddCompound_two_mulVec_skew`,
  `isSkewSymm_matrixLyapSol`, `prop_skew_ode`, `skewVec_fin_two`,
  `skew_fin_two_mul_add_mul_transpose`, `skew_fin_three_eq`, `skewVec_fin_three`,
  `skew_fin_three_basis_decomp`, `matrixODE_witnesses`, `matrixODE_witness3`: invariance of
  skew-symmetry, basis lifting, and reduction of the matrix ODE on skew-symmetric matrices to
  $\dot v = A^{[2]} v$.

## Source correspondence

Corresponds to `main.tex`, Appendix (lines 1302–1624):
* `\eqref{eq:adotax}` and `\eqref{eq:sol_matrix_ODE}` (lines 1309–1320): `matrixLyapRHS`,
  `matrixLyapSol`, `hasDerivAt_matrixLyapSol`, `eq_matrixLyapSol_of_hasDerivAt`.
* Vectorization (lines 1321–1342): `rowVecProd`, `rowVec`, `rowVec_fin_two`,
  `rowVecProd_mul_left`, `rowVecProd_mul_transpose_right`, `rowVecProd_add_mul_transpose`,
  `rowVec_add_mul_transpose`, `hasDerivAt_rowVec_of_ode`.
* Subsection `The symmetric case` (`Proposition \ref{prop:symm}`, `\eqref{eq:symmv}`,
  `\eqref{eq:exhu}`, `\eqref{eq:potr}`, lines 1347–1447): `symmVec`, `symmVec_fin_two`,
  `lowerSchlaflian_two_mulVec_symmVec`, `lowerSchlaflian_two_mulVec_symmVec_fin_two`,
  `isSymm_matrixLyapSol`, `prop_symm_ode`, `symmVec_outer`, `hasDerivAt_outer_of_ode`.
* Subsection `The skew-symmetric case` (`Proposition \ref{prop:skew}`, `Lemma \ref{lem:la2}`,
  `\eqref{eq:vxder}`, lines 1451–1624): `skewVec`, `stdSkewBasis`, `pairCol`, `basisWedgeVec`,
  `skewLiftOp`, `skewLiftOp_basisWedgeVec_single`, `skewLiftOp_skewVec`, `skewVec_skewLiftOp`,
  `skewLiftOp_isSkewSymm`, `lemma_la2`, `skewLiftOp_mulVec_lexAddCompound`,
  `lexAddCompound_two_mulVec_skew`, `isSkewSymm_matrixLyapSol`, `prop_skew_ode`,
  `skewVec_fin_two`, `skew_fin_two_mul_add_mul_transpose`, `skew_fin_three_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_17016

open scoped Kronecker Matrix

/-! ### 0. Entrywise matrix differentiation helpers -/

section EntrywiseHelpers

private lemma matrix_hasDerivAt_entrywise {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {p q : Type*} {f : 𝕜 → Matrix p q 𝕜} {f' : Matrix p q 𝕜} {t₀ : 𝕜}
    (h : HasDerivAt f f' t₀) (i : p) (j : q) :
    HasDerivAt (fun t ↦ f t i j) (f' i j) t₀ := by
  let e : Matrix p q 𝕜 →L[𝕜] 𝕜 :=
    ⟨Matrix.entryLinearMap 𝕜 𝕜 i j, continuous_id.matrix_elem i j⟩
  rw [hasDerivAt_iff_hasFDerivAt]
  refine HasFDerivAt.of_isLittleOTVS ?_
  have he := e.isBigOTVS_comp.trans_isLittleOTVS h.hasFDerivAt.isLittleOTVS
  refine he.congr' (Filter.Eventually.of_forall fun x ↦ ?_) Filter.EventuallyEq.rfl
  dsimp [e, Function.comp_def]
  simp [smul_eq_mul]
  rfl

end EntrywiseHelpers

/-! ### 1. Matrix Lyapunov ODE and exponential solution -/

section MatrixLyapODE

/-- The right-hand side `A * X + X * Aᵀ` of the matrix differential equation
`\mathrm{d}X/\mathrm{d}t = A X + X A^\top`. -/
@[expose] def matrixLyapRHS {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A * X + X * Aᵀ

/-- Definitional expansion of `matrixLyapRHS`. -/
theorem matrixLyapRHS_def {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℝ) :
    matrixLyapRHS A X = A * X + X * Aᵀ := rfl

/-- Entrywise expansion of `matrixLyapRHS`. -/
@[simp, grind =]
theorem matrixLyapRHS_apply {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    matrixLyapRHS A X i j = (A * X + X * Aᵀ) i j := rfl

/-- Explicit solution `exp (t • A) * X₀ * exp (t • Aᵀ)` of the matrix differential equation
with initial value `X₀`. -/
@[expose] noncomputable def matrixLyapSol {n : ℕ} (A X₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (t • A) * X₀ * NormedSpace.exp (t • Aᵀ)

/-- Definitional expansion of `matrixLyapSol`. -/
theorem matrixLyapSol_def {n : ℕ} (A X₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    matrixLyapSol A X₀ t = NormedSpace.exp (t • A) * X₀ * NormedSpace.exp (t • Aᵀ) := rfl

/-- At `t = 0`, `matrixLyapSol A X₀ 0` equals `X₀`. -/
@[simp, grind =]
theorem matrixLyapSol_zero {n : ℕ} (A X₀ : Matrix (Fin n) (Fin n) ℝ) :
    matrixLyapSol A X₀ 0 = X₀ := by
  simp [matrixLyapSol_def, zero_smul, NormedSpace.exp_zero]

/-- `matrixLyapSol A X₀` satisfies the matrix differential equation
`X'(t) = A * X(t) + X(t) * Aᵀ` for every `t : ℝ`. -/
theorem hasDerivAt_matrixLyapSol {n : ℕ} (A X₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (matrixLyapSol A X₀)
      (A * matrixLyapSol A X₀ t + matrixLyapSol A X₀ t * Aᵀ) t :=
  Matrix.hasDerivAt_exp_smul_mul_exp_smul_transpose A X₀ t

/-- Uniqueness of solutions to the matrix differential equation `X'(t) = A * X(t) + X(t) * Aᵀ`:
any global solution equals `matrixLyapSol A (X 0) t`. -/
theorem eq_matrixLyapSol_of_hasDerivAt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ t, HasDerivAt X (A * X t + X t * Aᵀ) t) :
    ∀ t, X t = matrixLyapSol A (X 0) t := by
  intro t
  open scoped Matrix.Norms.L2Operator in
  let Y : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s ↦ NormedSpace.exp (s • (-A)) * X s * NormedSpace.exp (s • (-Aᵀ))
  have hY_deriv : ∀ s : ℝ, HasDerivAt Y 0 s := fun s ↦ by
    let : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) := .restrictScalars ℚ ℝ _
    have hL : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-A)))
        (NormedSpace.exp (s • (-A)) * (-A)) s := hasDerivAt_exp_smul_const (-A) s
    have hR : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-Aᵀ)))
        ((-Aᵀ) * NormedSpace.exp (s • (-Aᵀ))) s := hasDerivAt_exp_smul_const' (-Aᵀ) s
    have hprod := (hL.mul (hX s)).mul hR
    refine hprod.congr_deriv ?_
    change ((NormedSpace.exp (s • (-A)) * (-A)) * X s +
        NormedSpace.exp (s • (-A)) * (A * X s + X s * Aᵀ)) * NormedSpace.exp (s • (-Aᵀ)) +
      (NormedSpace.exp (s • (-A)) * X s) * ((-Aᵀ) * NormedSpace.exp (s • (-Aᵀ))) = 0
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hY_const : Y t = Y 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hY_deriv s).differentiableAt)
      (fun s ↦ (hY_deriv s).deriv) t 0
  have hY0 : Y 0 = X 0 := by
    simp [Y, zero_smul, NormedSpace.exp_zero]
  rw [hY0] at hY_const
  have hL_inv : NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A)) = 1 := by
    rw [smul_neg, ← neg_smul, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl A).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hR_inv : NormedSpace.exp (t • (-Aᵀ)) * NormedSpace.exp (t • Aᵀ) = 1 := by
    rw [smul_neg, ← neg_smul, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl Aᵀ).smul_left (-t)).smul_right t),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  calc X t = 1 * X t * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A))) * X t *
          (NormedSpace.exp (t • (-Aᵀ)) * NormedSpace.exp (t • Aᵀ)) := by rw [hL_inv, hR_inv]
    _ = NormedSpace.exp (t • A) * Y t * NormedSpace.exp (t • Aᵀ) := by
          dsimp only [Y]
          simp only [Matrix.mul_assoc]
    _ = matrixLyapSol A (X 0) t := by rw [hY_const, matrixLyapSol_def]

end MatrixLyapODE

/-! ### 2. Row-stacking vectorization and Kronecker-sum dynamics -/

section RowVec

/-- Row-stacking vectorization of `B : Matrix (Fin m) (Fin n) R` indexed by `Fin m × Fin n`. -/
@[expose] def rowVecProd {R : Type*} {m n : ℕ} (B : Matrix (Fin m) (Fin n) R) :
    (Fin m × Fin n) → R :=
  fun ij ↦ B ij.1 ij.2

/-- Definitional expansion of `rowVecProd`. -/
theorem rowVecProd_def {R : Type*} {m n : ℕ} (B : Matrix (Fin m) (Fin n) R) :
    rowVecProd B = fun ij ↦ B ij.1 ij.2 := rfl

/-- Evaluation of `rowVecProd B` at `(i, j)`. -/
@[simp, grind =]
theorem rowVecProd_apply {R : Type*} {m n : ℕ} (B : Matrix (Fin m) (Fin n) R)
    (ij : Fin m × Fin n) :
    rowVecProd B ij = B ij.1 ij.2 := rfl

@[simp]
theorem rowVecProd_zero {R : Type*} [Zero R] {m n : ℕ} :
    rowVecProd (0 : Matrix (Fin m) (Fin n) R) = 0 := rfl

@[simp]
theorem rowVecProd_add {R : Type*} [Add R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) :
    rowVecProd (A + B) = rowVecProd A + rowVecProd B := rfl

@[simp]
theorem rowVecProd_sub {R : Type*} [Sub R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) :
    rowVecProd (A - B) = rowVecProd A - rowVecProd B := rfl

@[simp]
theorem rowVecProd_smul {α R : Type*} [SMul α R] {m n : ℕ} (c : α)
    (B : Matrix (Fin m) (Fin n) R) :
    rowVecProd (c • B) = c • rowVecProd B := rfl

theorem rowVecProd_inj {R : Type*} {m n : ℕ} {A B : Matrix (Fin m) (Fin n) R} :
    rowVecProd A = rowVecProd B ↔ A = B := by
  constructor
  · intro h
    ext i j
    exact congrFun h (i, j)
  · rintro rfl
    rfl

/-- Row-stacking vectorization of `B : Matrix (Fin m) (Fin n) R` into `Fin (m * n) → R`. -/
@[expose] def rowVec {R : Type*} {m n : ℕ} (B : Matrix (Fin m) (Fin n) R) : Fin (m * n) → R :=
  rowVecProd B ∘ finProdFinEquiv.symm

/-- Definitional expansion of `rowVec`. -/
theorem rowVec_def {R : Type*} {m n : ℕ} (B : Matrix (Fin m) (Fin n) R) :
    rowVec B = rowVecProd B ∘ finProdFinEquiv.symm := rfl

/-- Entrywise evaluation of `rowVec B`. -/
@[simp, grind =]
theorem rowVec_apply {R : Type*} {m n : ℕ} (B : Matrix (Fin m) (Fin n) R) (k : Fin (m * n)) :
    rowVec B k = B (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

theorem rowVec_finProdFinEquiv {R : Type*} {m n : ℕ} (B : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    rowVec B (finProdFinEquiv (i, j)) = B i j := by
  simp

@[simp]
theorem rowVec_zero {R : Type*} [Zero R] {m n : ℕ} :
    rowVec (0 : Matrix (Fin m) (Fin n) R) = 0 := rfl

@[simp]
theorem rowVec_add {R : Type*} [Add R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) :
    rowVec (A + B) = rowVec A + rowVec B := rfl

@[simp]
theorem rowVec_sub {R : Type*} [Sub R] {m n : ℕ} (A B : Matrix (Fin m) (Fin n) R) :
    rowVec (A - B) = rowVec A - rowVec B := rfl

@[simp]
theorem rowVec_smul {α R : Type*} [SMul α R] {m n : ℕ} (c : α)
    (B : Matrix (Fin m) (Fin n) R) :
    rowVec (c • B) = c • rowVec B := rfl

theorem rowVec_inj {R : Type*} {m n : ℕ} {A B : Matrix (Fin m) (Fin n) R} :
    rowVec A = rowVec B ↔ A = B := by
  constructor
  · intro h
    ext i j
    have hij := congrFun h (finProdFinEquiv (i, j))
    simpa only [rowVec_finProdFinEquiv] using hij
  · rintro rfl
    rfl

/-- `rowVecProd` bundled as an `R`-linear equivalence
`Matrix (Fin m) (Fin n) R ≃ₗ[R] ((Fin m × Fin n) → R)`. -/
@[expose] def rowVecProdLinearEquiv (R : Type*) [Semiring R] (m n : ℕ) :
    Matrix (Fin m) (Fin n) R ≃ₗ[R] ((Fin m × Fin n) → R) where
  toFun := rowVecProd
  invFun v := Matrix.of fun i j ↦ v (i, j)
  map_add' := rowVecProd_add
  map_smul' := rowVecProd_smul
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional expansion of `rowVecProdLinearEquiv`. -/
theorem rowVecProdLinearEquiv_def (R : Type*) [Semiring R] (m n : ℕ) :
    ⇑(rowVecProdLinearEquiv R m n) = rowVecProd := rfl

/-- Evaluation of `rowVecProdLinearEquiv`. -/
@[simp, grind =]
theorem rowVecProdLinearEquiv_apply {R : Type*} [Semiring R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) R) :
    rowVecProdLinearEquiv R m n B = rowVecProd B := rfl

/-- Inverse evaluation of `rowVecProdLinearEquiv`. -/
@[simp, grind =]
theorem rowVecProdLinearEquiv_symm_apply {R : Type*} [Semiring R] {m n : ℕ}
    (v : (Fin m × Fin n) → R) (i : Fin m) (j : Fin n) :
    (rowVecProdLinearEquiv R m n).symm v i j = v (i, j) := rfl

/-- `rowVec` bundled as an `R`-linear equivalence
`Matrix (Fin m) (Fin n) R ≃ₗ[R] (Fin (m * n) → R)`. -/
@[expose] def rowVecLinearEquiv (R : Type*) [Semiring R] (m n : ℕ) :
    Matrix (Fin m) (Fin n) R ≃ₗ[R] (Fin (m * n) → R) where
  toFun := rowVec
  invFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  map_add' := rowVec_add
  map_smul' := rowVec_smul
  left_inv B := by
    ext i j
    simp
  right_inv v := by
    ext k
    dsimp only
    rw [rowVec_apply, Matrix.of_apply, finProdFinEquiv.apply_symm_apply]

/-- Definitional expansion of `rowVecLinearEquiv`. -/
theorem rowVecLinearEquiv_def (R : Type*) [Semiring R] (m n : ℕ) :
    ⇑(rowVecLinearEquiv R m n) = rowVec := rfl

/-- Evaluation of `rowVecLinearEquiv`. -/
@[simp, grind =]
theorem rowVecLinearEquiv_apply {R : Type*} [Semiring R] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) R) :
    rowVecLinearEquiv R m n B = rowVec B := rfl

/-- Inverse evaluation of `rowVecLinearEquiv`. -/
@[simp, grind =]
theorem rowVecLinearEquiv_symm_apply {R : Type*} [Semiring R] {m n : ℕ}
    (v : Fin (m * n) → R) (i : Fin m) (j : Fin n) :
    (rowVecLinearEquiv R m n).symm v i j = v (finProdFinEquiv (i, j)) := rfl

/-- Explicit `2 × 2` row-stacking example: `rowVec A = ![A 0 0, A 0 1, A 1 0, A 1 1]`. -/
theorem rowVec_fin_two {R : Type*} (A : Matrix (Fin 2) (Fin 2) R) :
    rowVec A = ![A 0 0, A 0 1, A 1 0, A 1 1] := by
  ext k
  fin_cases k <;> rfl

/-- Row-vectorizing left multiplication by `A` corresponds to multiplying by `A ⊗ₖ 1`. -/
theorem rowVecProd_mul_left {R : Type*} [Semiring R] {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (X : Matrix (Fin m) (Fin n) R) :
    rowVecProd (A * X) = (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)) *ᵥ rowVecProd X := by
  ext ⟨i, j⟩
  simp [rowVecProd_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.one_apply]

/-- Row-vectorizing right multiplication by `Aᵀ` corresponds to multiplying by `1 ⊗ₖ A`. -/
theorem rowVecProd_mul_transpose_right {R : Type*} [CommSemiring R] {m n k : ℕ}
    (X : Matrix (Fin m) (Fin n) R) (A : Matrix (Fin k) (Fin n) R) :
    rowVecProd (X * Aᵀ) = ((1 : Matrix (Fin m) (Fin m) R) ⊗ₖ A) *ᵥ rowVecProd X := by
  ext ⟨i, j⟩
  simp [rowVecProd_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.one_apply, mul_comm]

/-- Row-vectorizing `A * X + X * Aᵀ` produces `(Matrix.kroneckerSum A A) *ᵥ rowVecProd X`. -/
theorem rowVecProd_add_mul_transpose {R : Type*} [CommSemiring R] {n : ℕ}
    (A X : Matrix (Fin n) (Fin n) R) :
    rowVecProd (A * X + X * Aᵀ) = (Matrix.kroneckerSum A A) *ᵥ rowVecProd X := by
  rw [rowVecProd_add, rowVecProd_mul_left, rowVecProd_mul_transpose_right,
    Matrix.kroneckerSum_def, Matrix.add_mulVec]

/-- Reindexed row-vectorization of `A * X + X * Aᵀ` equals
`kroneckerSumSelfFin n A *ᵥ rowVec X`. -/
theorem rowVec_add_mul_transpose {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℝ) :
    rowVec (A * X + X * Aᵀ) = kroneckerSumSelfFin n A *ᵥ rowVec X := by
  ext k
  let ij := finProdFinEquiv.symm k
  have hk : k = finProdFinEquiv ij := (finProdFinEquiv.apply_symm_apply k).symm
  rw [rowVec_apply]
  change rowVecProd (A * X + X * Aᵀ) ij = (kroneckerSumSelfFin n A *ᵥ rowVec X) k
  rw [rowVecProd_add_mul_transpose]
  simp only [Matrix.mulVec, dotProduct]
  rw [← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change (A.kroneckerSum A) ij p * rowVecProd X p =
    kroneckerSumSelfFin n A k (finProdFinEquiv p) * rowVec X (finProdFinEquiv p)
  rw [hk, kroneckerSumSelfFin_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, rowVec_finProdFinEquiv, rowVecProd_apply]

/-- Vectorized form of the matrix ODE `\mathrm{d}X/\mathrm{d}t = A X + X A^\top` indexed on
`Fin n × Fin n`. -/
theorem hasDerivAt_rowVecProd_of_ode {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ t, HasDerivAt X (A * X t + X t * Aᵀ) t) :
    ∀ t, HasDerivAt (fun s ↦ rowVecProd (X s))
      (kroneckerSumSelf n A *ᵥ rowVecProd (X t)) t := by
  intro t
  rw [kroneckerSumSelf_apply, ← rowVecProd_add_mul_transpose A (X t)]
  refine hasDerivAt_pi.2 fun ij ↦ ?_
  exact matrix_hasDerivAt_entrywise (hX t) ij.1 ij.2

/-- Vectorized form of the matrix ODE `\mathrm{d}X/\mathrm{d}t = A X + X A^\top` in
`Fin (n * n) → ℝ`. -/
theorem hasDerivAt_rowVec_of_ode {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ t, HasDerivAt X (A * X t + X t * Aᵀ) t) :
    ∀ t, HasDerivAt (fun s ↦ rowVec (X s))
      (kroneckerSumSelfFin n A *ᵥ rowVec (X t)) t := by
  intro t
  rw [← rowVec_add_mul_transpose A (X t)]
  refine hasDerivAt_pi.2 fun k ↦ ?_
  exact matrix_hasDerivAt_entrywise (hX t) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

end RowVec

/-! ### 3. The symmetric case and lower Schläflian reduction -/

section SymmetricCase

/-- Upper-triangular vector `w(X)` extracting the `(n + 1).choose 2` entries `X i j` with
`i ≤ j` in lexicographical order. -/
@[expose] def symmVec {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Fin ((n + 2 - 1).choose 2) → ℝ :=
  fun i ↦ X ((monoTupleOrderIsoFin n 2).symm i 0) ((monoTupleOrderIsoFin n 2).symm i 1)

/-- Definitional expansion of `symmVec`. -/
theorem symmVec_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    symmVec X = fun i ↦
      X ((monoTupleOrderIsoFin n 2).symm i 0) ((monoTupleOrderIsoFin n 2).symm i 1) := rfl

/-- Evaluation of `symmVec X` at a reindexed monotone pair `α : MonoTuple n 2`. -/
@[grind =]
theorem symmVec_apply_iso {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (α : MonoTuple n 2) :
    symmVec X (monoTupleOrderIsoFin n 2 α) = X (α 0) (α 1) := by
  simp [symmVec_def]

@[simp]
theorem symmVec_zero {n : ℕ} : symmVec (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := rfl

@[simp]
theorem symmVec_add {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    symmVec (X + Y) = symmVec X + symmVec Y := rfl

@[simp]
theorem symmVec_sub {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    symmVec (X - Y) = symmVec X - symmVec Y := rfl

@[simp]
theorem symmVec_smul {n : ℕ} (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    symmVec (c • X) = c • symmVec X := rfl

/-- Explicit `n = 2` upper-triangular vector `w(X) = ![X 0 0, X 0 1, X 1 1]`. -/
theorem symmVec_fin_two (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (fun i : Fin 3 ↦ symmVec X (Fin.castOrderIso card_two_two.symm i)) =
      ![X 0 0, X 0 1, X 1 1] := by
  obtain ⟨h0, h1, h2⟩ := monoTupleOrderIsoFin_fin_two_two
  ext i
  have mk0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have mk1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have mk2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  fin_cases i <;> simp only [mk0, mk1, mk2, symmVec_def]
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h2]; rfl

/-- For any symmetric `X`, `lowerSchlaflian 2 A *ᵥ symmVec X = symmVec (A * X + X * Aᵀ)`. -/
theorem lowerSchlaflian_two_mulVec_symmVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    lowerSchlaflian 2 A *ᵥ symmVec X = symmVec (A * X + X * Aᵀ) := by
  ext i
  let α := (monoTupleOrderIsoFin n 2).symm i
  have hα : α 0 ≤ α 1 := α.monotone' (by decide : (0 : Fin 2) ≤ 1)
  have hi : i = monoTupleOrderIsoFin n 2 (monoTuplePair hα) := by
    rw [← monoTuple_two_eq_pair α, (monoTupleOrderIsoFin n 2).apply_symm_apply i]
  rw [hi, symmVec_apply_iso, symmVec_def]
  exact lowerSchlaflian_two_mulVec_symm A X hX hα

/-- Concrete `n = 2` check of `L_2(A) w(X) = w(A X + X Aᵀ)` matching the explicit `3 × 3`
formula for `L_2(A)`. -/
theorem lowerSchlaflian_two_mulVec_symmVec_fin_two (A X : Matrix (Fin 2) (Fin 2) ℝ)
    (hX : X.IsSymm) :
    Matrix.of ![ ![2 * A 0 0, 2 * A 0 1, 0],
                ![A 1 0, A 0 0 + A 1 1, A 0 1],
                ![0, 2 * A 1 0, 2 * A 1 1] ] *ᵥ ![X 0 0, X 0 1, X 1 1] =
      ![(A * X + X * Aᵀ) 0 0, (A * X + X * Aᵀ) 0 1, (A * X + X * Aᵀ) 1 1] := by
  have h10 : X 1 0 = X 0 1 := congrFun (congrFun hX 0) 1
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.mul_apply,
      h10] <;>
    ring

/-- The matrix Lyapunov solution `exp (t • A) * X₀ * exp (t • Aᵀ)` preserves symmetry. -/
theorem isSymm_matrixLyapSol {n : ℕ} (A X₀ : Matrix (Fin n) (Fin n) ℝ)
    (hX₀ : X₀.IsSymm) (t : ℝ) : (matrixLyapSol A X₀ t).IsSymm := by
  rw [Matrix.IsSymm, matrixLyapSol_def, Matrix.transpose_mul, Matrix.transpose_mul,
    ← Matrix.exp_transpose, ← Matrix.exp_transpose, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_transpose, hX₀.eq, Matrix.mul_assoc]

/-- If `X(0)` is symmetric, every solution of `X'(t) = A * X(t) + X(t) * Aᵀ` remains symmetric
for all `t`, and `w(X(t)) = symmVec (X(t))` satisfies `w'(t) = L_2(A) w(t)`. -/
theorem prop_symm_ode {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ t, HasDerivAt X (A * X t + X t * Aᵀ) t)
    (hX₀ : (X 0).IsSymm) :
    (∀ t, (X t).IsSymm) ∧
      (∀ t, HasDerivAt (fun s ↦ symmVec (X s)) (lowerSchlaflian 2 A *ᵥ symmVec (X t)) t) := by
  have hsymm : ∀ t, (X t).IsSymm := fun t ↦ by
    rw [eq_matrixLyapSol_of_hasDerivAt hX t]
    exact isSymm_matrixLyapSol A (X 0) hX₀ t
  refine ⟨hsymm, fun t ↦ ?_⟩
  rw [lowerSchlaflian_two_mulVec_symmVec A (hsymm t)]
  refine hasDerivAt_pi.2 fun i ↦ ?_
  exact matrix_hasDerivAt_entrywise (hX t) ((monoTupleOrderIsoFin n 2).symm i 0)
    ((monoTupleOrderIsoFin n 2).symm i 1)

/-- For a vector `z : Fin n → ℝ`, the symmetric vector `symmVec (z * zᵀ)` of the rank-one outer
product `(i, j) ↦ z i * z j` equals the quadratic monomial lift `monoLift n 2 z = s_2(z)`. -/
theorem symmVec_outer (n : ℕ) (z : Fin n → ℝ) :
    symmVec (fun i j ↦ z i * z j) = monoLift n 2 z := by
  ext i
  simp only [monoLift_def, monoLiftRing_def, monoLiftIdx_def, Fin.prod_univ_two]
  rfl

/-- If `z'(t) = A *ᵥ z(t)`, then the rank-one outer product
`X(t) := Matrix.of (fun i j ↦ z t i * z t j)` is symmetric and satisfies the matrix ODE
`X'(t) = A * X(t) + X(t) * Aᵀ`. -/
theorem hasDerivAt_outer_of_ode {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {z : ℝ → Fin n → ℝ} (hz : ∀ t, HasDerivAt z (A *ᵥ z t) t) :
    (Matrix.of (fun i j ↦ z 0 i * z 0 j)).IsSymm ∧
      ∀ t, HasDerivAt (fun s ↦ Matrix.of (fun i j ↦ z s i * z s j))
        (A * Matrix.of (fun i j ↦ z t i * z t j) +
          Matrix.of (fun i j ↦ z t i * z t j) * Aᵀ) t := by
  refine ⟨?_, fun t ↦ ?_⟩
  · ext i j
    exact mul_comm (z 0 j) (z 0 i)
  · change HasDerivAt (fun s i j ↦ z s i * z s j)
      (fun i j ↦ (A * Matrix.of (fun i j ↦ z t i * z t j) +
        Matrix.of (fun i j ↦ z t i * z t j) * Aᵀ) i j) t
    rw [hasDerivAt_pi]
    intro i
    rw [hasDerivAt_pi]
    intro j
    have hi := hasDerivAt_pi.1 (hz t) i
    have hj := hasDerivAt_pi.1 (hz t) j
    refine (hi.mul hj).congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

end SymmetricCase

/-! ### 4. The skew-symmetric case, `Lemma \ref{lem:la2}`, and `Proposition \ref{prop:skew}` -/

section SkewSymmetricCase

/-- Strictly upper-triangular vector `v(X)` extracting the `n.choose 2` entries `X i j` with
`i < j` in lexicographical order. -/
@[expose] noncomputable def skewVec {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Fin (n.choose 2) → ℝ :=
  fun i ↦ X (((lexSubseqOrderIsoFin n 2).symm i).toOrderEmb 0)
    (((lexSubseqOrderIsoFin n 2).symm i).toOrderEmb 1)

/-- Definitional expansion of `skewVec`. -/
theorem skewVec_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    skewVec X = fun i ↦ X (((lexSubseqOrderIsoFin n 2).symm i).toOrderEmb 0)
      (((lexSubseqOrderIsoFin n 2).symm i).toOrderEmb 1) := rfl

/-- Evaluation of `skewVec X` at a reindexed `α : LexSubseq n 2`. -/
@[simp, grind =]
theorem skewVec_apply_iso {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (α : LexSubseq n 2) :
    skewVec X (lexSubseqOrderIsoFin n 2 α) = X (α.toOrderEmb 0) (α.toOrderEmb 1) := by
  simp [skewVec_def]

/-- Evaluation of `skewVec X` at `lexSubseqPair hij` (`i < j`). -/
theorem skewVec_apply_pair {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i < j) :
    skewVec X (lexSubseqOrderIsoFin n 2 (lexSubseqPair hij)) = X i j := by
  simp

@[simp]
theorem skewVec_zero {n : ℕ} : skewVec (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := rfl

@[simp]
theorem skewVec_add {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    skewVec (X + Y) = skewVec X + skewVec Y := rfl

@[simp]
theorem skewVec_sub {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ) :
    skewVec (X - Y) = skewVec X - skewVec Y := rfl

@[simp]
theorem skewVec_smul {n : ℕ} (c : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    skewVec (c • X) = c • skewVec X := rfl

/-- Standard skew-symmetric basis matrix `S_{ij} = E_{ij} - E_{ji}`. -/
@[expose] def stdSkewBasis (n : ℕ) (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.single i j (1 : ℝ) - Matrix.single j i (1 : ℝ)

/-- Definitional expansion of `stdSkewBasis`. -/
theorem stdSkewBasis_def (n : ℕ) (i j : Fin n) :
    stdSkewBasis n i j = Matrix.single i j (1 : ℝ) - Matrix.single j i (1 : ℝ) := rfl

/-- Entrywise formula for `stdSkewBasis n i j`. -/
@[simp, grind =]
theorem stdSkewBasis_apply (n : ℕ) (i j a b : Fin n) :
    stdSkewBasis n i j a b =
      (if i = a ∧ j = b then (1 : ℝ) else 0) - (if j = a ∧ i = b then (1 : ℝ) else 0) := by
  simp [stdSkewBasis_def, Matrix.single_apply]

/-- On the diagonal, `stdSkewBasis n i i = 0`. -/
@[simp]
theorem stdSkewBasis_self (n : ℕ) (i : Fin n) : stdSkewBasis n i i = 0 := by
  simp [stdSkewBasis_def]

/-- Swapping indices negates `stdSkewBasis`. -/
theorem stdSkewBasis_swap (n : ℕ) (i j : Fin n) :
    stdSkewBasis n j i = -stdSkewBasis n i j := by
  simp [stdSkewBasis_def]

/-- Every `stdSkewBasis n i j` is skew-symmetric (`S + Sᵀ = 0`). -/
theorem stdSkewBasis_isSkewSymm (n : ℕ) (i j : Fin n) :
    stdSkewBasis n i j + (stdSkewBasis n i j)ᵀ = 0 := by
  rw [stdSkewBasis_def, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single]
  abel

/-- The `n × 2` matrix `[u v]` with columns `u` and `v`. -/
@[expose] def pairCol (n : ℕ) (u v : Fin n → ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of (fun r c ↦ if c = 0 then u r else v r)

/-- Definitional expansion of `pairCol`. -/
theorem pairCol_def (n : ℕ) (u v : Fin n → ℝ) :
    pairCol n u v = Matrix.of (fun r c ↦ if c = 0 then u r else v r) := rfl

/-- Entrywise evaluation of `pairCol`. -/
@[simp, grind =]
theorem pairCol_apply (n : ℕ) (u v : Fin n → ℝ) (r : Fin n) (c : Fin 2) :
    pairCol n u v r c = if c = 0 then u r else v r := rfl

/-- The `2`-multiplicative compound `[u v]^{(2)}` as a vector in `Fin (n.choose 2) → ℝ`. -/
@[expose] noncomputable def basisWedgeVec (n : ℕ) (u v : Fin n → ℝ) : Fin (n.choose 2) → ℝ :=
  fun r ↦ lexMultCompound 2 (pairCol n u v) r ⟨0, by decide⟩

/-- Definitional expansion of `basisWedgeVec`. -/
theorem basisWedgeVec_def (n : ℕ) (u v : Fin n → ℝ) :
    basisWedgeVec n u v = fun r ↦ lexMultCompound 2 (pairCol n u v) r ⟨0, by decide⟩ := rfl

/-- Explicit `2 × 2` minor evaluation of `basisWedgeVec n u v` at `lexSubseqOrderIsoFin n 2 α`. -/
@[simp, grind =]
theorem basisWedgeVec_apply_iso (n : ℕ) (u v : Fin n → ℝ) (α : LexSubseq n 2) :
    basisWedgeVec n u v (lexSubseqOrderIsoFin n 2 α) =
      u (α.toOrderEmb 0) * v (α.toOrderEmb 1) - v (α.toOrderEmb 0) * u (α.toOrderEmb 1) := by
  dsimp only [basisWedgeVec]
  rw [lexMultCompound_apply, (lexSubseqOrderIsoFin n 2).symm_apply_apply]
  have h2 : (lexSubseqOrderIsoFin 2 2).symm ⟨0, by decide⟩ =
      lexSubseqPair (by decide : (0 : Fin 2) < 1) :=
    Subsingleton.elim _ _
  rw [h2, Matrix.det_fin_two]
  simp

theorem basisWedgeVec_add_left (n : ℕ) (u₁ u₂ v : Fin n → ℝ) :
    basisWedgeVec n (u₁ + u₂) v = basisWedgeVec n u₁ v + basisWedgeVec n u₂ v := by
  ext r
  rw [← (lexSubseqOrderIsoFin n 2).apply_symm_apply r]
  simp only [Pi.add_apply, basisWedgeVec_apply_iso]
  ring

theorem basisWedgeVec_smul_left (n : ℕ) (c : ℝ) (u v : Fin n → ℝ) :
    basisWedgeVec n (c • u) v = c • basisWedgeVec n u v := by
  ext r
  rw [← (lexSubseqOrderIsoFin n 2).apply_symm_apply r]
  simp only [Pi.smul_apply, smul_eq_mul, basisWedgeVec_apply_iso]
  ring

theorem basisWedgeVec_add_right (n : ℕ) (u v₁ v₂ : Fin n → ℝ) :
    basisWedgeVec n u (v₁ + v₂) = basisWedgeVec n u v₁ + basisWedgeVec n u v₂ := by
  ext r
  rw [← (lexSubseqOrderIsoFin n 2).apply_symm_apply r]
  simp only [Pi.add_apply, basisWedgeVec_apply_iso]
  ring

theorem basisWedgeVec_smul_right (n : ℕ) (c : ℝ) (u v : Fin n → ℝ) :
    basisWedgeVec n u (c • v) = c • basisWedgeVec n u v := by
  ext r
  rw [← (lexSubseqOrderIsoFin n 2).apply_symm_apply r]
  simp only [Pi.smul_apply, smul_eq_mul, basisWedgeVec_apply_iso]
  ring

theorem basisWedgeVec_swap (n : ℕ) (u v : Fin n → ℝ) :
    basisWedgeVec n v u = -basisWedgeVec n u v := by
  ext r
  rw [← (lexSubseqOrderIsoFin n 2).apply_symm_apply r]
  simp only [Pi.neg_apply, basisWedgeVec_apply_iso]
  ring

@[simp]
theorem basisWedgeVec_self (n : ℕ) (u : Fin n → ℝ) : basisWedgeVec n u u = 0 := by
  ext r
  rw [← (lexSubseqOrderIsoFin n 2).apply_symm_apply r]
  simp only [Pi.zero_apply, basisWedgeVec_apply_iso]
  ring

/-- For `i < j`, `[e^i e^j]^{(2)}` is the standard basis vector at index `(i, j)`. -/
theorem basisWedgeVec_single_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    basisWedgeVec n (Pi.single i 1) (Pi.single j 1) =
      Pi.single (lexSubseqOrderIsoFin n 2 (lexSubseqPair hij)) 1 := by
  ext r
  let α := (lexSubseqOrderIsoFin n 2).symm r
  have hr : r = lexSubseqOrderIsoFin n 2 α := ((lexSubseqOrderIsoFin n 2).apply_symm_apply r).symm
  rw [hr, basisWedgeVec_apply_iso]
  have hα_lt : α.toOrderEmb 0 < α.toOrderEmb 1 :=
    α.toOrderEmb.strictMono (by decide : (0 : Fin 2) < 1)
  have hα_eq : α = lexSubseqPair hij ↔ α.toOrderEmb 0 = i ∧ α.toOrderEmb 1 = j := by
    conv_lhs => rw [eq_lexSubseqPair α]
    exact lexSubseqPair_eq_iff _ _
  simp only [Pi.single_apply, (lexSubseqOrderIsoFin n 2).injective.eq_iff, hα_eq]
  have hji : ¬ (α.toOrderEmb 0 = j ∧ α.toOrderEmb 1 = i) :=
    fun ⟨h0, h1⟩ ↦ absurd (hij.trans (h0 ▸ h1 ▸ hα_lt)) (lt_irrefl _)
  by_cases h0 : α.toOrderEmb 0 = i <;> by_cases h1 : α.toOrderEmb 1 = j <;>
    by_cases h2 : α.toOrderEmb 0 = j <;> by_cases h3 : α.toOrderEmb 1 = i <;>
    simp_all

/-- The linear isomorphism `L : ℝ^{\binom{n}{2}} →ₗ[ℝ] \mathfrak{so}_n(ℝ)` sending the coordinate
indexed by `α = (i < j)` to `S_{ij} = E_{ij} - E_{ji}`. -/
@[expose] noncomputable def skewLiftOp (n : ℕ) :
    (Fin (n.choose 2) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun x := ∑ α : LexSubseq n 2,
    x (lexSubseqOrderIsoFin n 2 α) • stdSkewBasis n (α.toOrderEmb 0) (α.toOrderEmb 1)
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- Definitional expansion of `skewLiftOp`. -/
theorem skewLiftOp_def (n : ℕ) (x : Fin (n.choose 2) → ℝ) :
    skewLiftOp n x = ∑ α : LexSubseq n 2,
      x (lexSubseqOrderIsoFin n 2 α) • stdSkewBasis n (α.toOrderEmb 0) (α.toOrderEmb 1) := rfl

/-- Evaluation of `skewLiftOp`. -/
@[simp, grind =]
theorem skewLiftOp_apply (n : ℕ) (x : Fin (n.choose 2) → ℝ) :
    skewLiftOp n x = ∑ α : LexSubseq n 2,
      x (lexSubseqOrderIsoFin n 2 α) • stdSkewBasis n (α.toOrderEmb 0) (α.toOrderEmb 1) := rfl

/-- For `i < j`, `skewLiftOp n ([e^i e^j]^{(2)}) = S_{ij}`. -/
theorem skewLiftOp_basisWedgeVec_single {n : ℕ} {i j : Fin n} (hij : i < j) :
    skewLiftOp n (basisWedgeVec n (Pi.single i 1) (Pi.single j 1)) = stdSkewBasis n i j := by
  rw [skewLiftOp_apply, basisWedgeVec_single_lt hij]
  rw [Finset.sum_eq_single (lexSubseqPair hij)]
  · simp
  · intro α _ hα
    rw [Pi.single_apply, ite_eq_right (fun h ↦ hα ((lexSubseqOrderIsoFin n 2).injective h)),
      zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- For arbitrary `i, j : Fin n`, `skewLiftOp n ([e^i e^j]^{(2)}) = S_{ij}`. -/
theorem skewLiftOp_basisWedgeVec_single_any (n : ℕ) (i j : Fin n) :
    skewLiftOp n (basisWedgeVec n (Pi.single i 1) (Pi.single j 1)) = stdSkewBasis n i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact skewLiftOp_basisWedgeVec_single hij
  · simp
  · rw [basisWedgeVec_swap n (Pi.single j 1) (Pi.single i 1), map_neg,
      skewLiftOp_basisWedgeVec_single hji, stdSkewBasis_swap n i j, neg_neg]

/-- Applying `skewLiftOp n` after `skewVec` recovers any skew-symmetric matrix `X`. -/
theorem skewLiftOp_skewVec {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X + Xᵀ = 0) :
    skewLiftOp n (skewVec X) = X := by
  have hdiag : ∀ a : Fin n, X a a = 0 := fun a ↦ by
    have h := congrFun (congrFun hX a) a
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    linarith
  have hswap : ∀ a b : Fin n, X b a = -X a b := fun a b ↦ by
    have h := congrFun (congrFun hX a) b
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    linarith
  ext a b
  rw [skewLiftOp_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, skewVec_apply_iso, stdSkewBasis_apply]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Finset.sum_eq_single (lexSubseqPair hab)]
    · have hne : ¬ (b = a ∧ a = b) := fun ⟨h, _⟩ ↦ hab.ne h.symm
      simp [hne]
    · intro α _ hα
      have hα_lt : α.toOrderEmb 0 < α.toOrderEmb 1 :=
        α.toOrderEmb.strictMono (by decide : (0 : Fin 2) < 1)
      have h1 : ¬ (α.toOrderEmb 0 = a ∧ α.toOrderEmb 1 = b) := by
        rintro ⟨h0, h1⟩
        apply hα
        rw [eq_lexSubseqPair α, lexSubseqPair_eq_iff]
        exact ⟨h0, h1⟩
      have h2 : ¬ (α.toOrderEmb 1 = a ∧ α.toOrderEmb 0 = b) := by
        rintro ⟨h0, h1⟩
        exact absurd (hab.trans (h1 ▸ h0 ▸ hα_lt)) (lt_irrefl _)
      simp [h1, h2]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [hdiag a]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    by_cases h0 : α.toOrderEmb 0 = a ∧ α.toOrderEmb 1 = a
    · have hα_lt : α.toOrderEmb 0 < α.toOrderEmb 1 :=
        α.toOrderEmb.strictMono (by decide : (0 : Fin 2) < 1)
      exact absurd (h0.1.symm ▸ h0.2 ▸ hα_lt) (lt_irrefl _)
    · have h1 : ¬ (α.toOrderEmb 1 = a ∧ α.toOrderEmb 0 = a) := fun ⟨h1, h2⟩ ↦ h0 ⟨h2, h1⟩
      simp [h0, h1]
  · rw [Finset.sum_eq_single (lexSubseqPair hba)]
    · have h1 : ¬ (b = a ∧ a = b) := fun ⟨h, _⟩ ↦ hba.ne h
      simp [h1, hswap b a]
    · intro α _ hα
      have hα_lt : α.toOrderEmb 0 < α.toOrderEmb 1 :=
        α.toOrderEmb.strictMono (by decide : (0 : Fin 2) < 1)
      have h1 : ¬ (α.toOrderEmb 0 = a ∧ α.toOrderEmb 1 = b) := by
        rintro ⟨h0, h1⟩
        exact absurd (hba.trans (h0 ▸ h1 ▸ hα_lt)) (lt_irrefl _)
      have h2 : ¬ (α.toOrderEmb 1 = a ∧ α.toOrderEmb 0 = b) := by
        rintro ⟨h0, h1⟩
        apply hα
        rw [eq_lexSubseqPair α, lexSubseqPair_eq_iff]
        exact ⟨h1, h0⟩
      simp [h1, h2]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- `skewVec` is a left inverse to `skewLiftOp n`. -/
theorem skewVec_skewLiftOp (n : ℕ) (x : Fin (n.choose 2) → ℝ) :
    skewVec (skewLiftOp n x) = x := by
  ext r
  let β := (lexSubseqOrderIsoFin n 2).symm r
  have hr : r = lexSubseqOrderIsoFin n 2 β := ((lexSubseqOrderIsoFin n 2).apply_symm_apply r).symm
  rw [hr, skewVec_apply_iso, skewLiftOp_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, stdSkewBasis_apply]
  have hβ_lt : β.toOrderEmb 0 < β.toOrderEmb 1 :=
    β.toOrderEmb.strictMono (by decide : (0 : Fin 2) < 1)
  rw [Finset.sum_eq_single β]
  · simp
  · intro α _ hα
    have hα_lt : α.toOrderEmb 0 < α.toOrderEmb 1 :=
      α.toOrderEmb.strictMono (by decide : (0 : Fin 2) < 1)
    have h1 : ¬ (α.toOrderEmb 0 = β.toOrderEmb 0 ∧ α.toOrderEmb 1 = β.toOrderEmb 1) := by
      rintro ⟨h0, h1⟩
      apply hα
      rw [eq_lexSubseqPair α, eq_lexSubseqPair β, lexSubseqPair_eq_iff]
      exact ⟨h0, h1⟩
    have h2 : ¬ (α.toOrderEmb 1 = β.toOrderEmb 0 ∧ α.toOrderEmb 0 = β.toOrderEmb 1) := by
      rintro ⟨h0, h1⟩
      exact absurd (hβ_lt.trans (h0 ▸ h1 ▸ hα_lt)) (lt_irrefl _)
    simp [h1, h2]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `skewLiftOp n` is injective. -/
theorem skewLiftOp_injective (n : ℕ) : Function.Injective (skewLiftOp n) := by
  intro x y hxy
  have h := congrArg skewVec hxy
  simpa only [skewVec_skewLiftOp] using h

/-- The image of `skewLiftOp n` consists of skew-symmetric matrices. -/
theorem skewLiftOp_isSkewSymm (n : ℕ) (x : Fin (n.choose 2) → ℝ) :
    skewLiftOp n x + (skewLiftOp n x)ᵀ = 0 := by
  rw [skewLiftOp_apply, Matrix.transpose_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [Matrix.transpose_smul, ← smul_add, stdSkewBasis_isSkewSymm, smul_zero]

private lemma one_add_smul_mul_pairCol (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) (ε : ℝ) :
    (1 + ε • A) * pairCol n u v = pairCol n (u + ε • (A *ᵥ u)) (v + ε • (A *ᵥ v)) := by
  ext r c
  fin_cases c
  · simp only [Fin.zero_eta, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, pairCol_apply, ↓reduceIte, add_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, Matrix.mulVec,
      dotProduct, Pi.add_apply, Pi.smul_apply]
    simp_rw [mul_assoc, ← Finset.mul_sum]
  · simp only [Fin.mk_one, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, pairCol_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
      add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply]
    simp_rw [mul_assoc, ← Finset.mul_sum]

/-- Action of the second additive compound `A^{[2]}` on a decomposable wedge vector
`[u v]^{(2)}`: `A^{[2]} [u v]^{(2)} = [A u, v]^{(2)} + [u, A v]^{(2)}`. -/
theorem lexAddCompound_two_mulVec_basisWedgeVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) :
    lexAddCompound 2 n A *ᵥ basisWedgeVec n u v =
      basisWedgeVec n (A *ᵥ u) v + basisWedgeVec n u (A *ᵥ v) := by
  ext r
  let α := (lexSubseqOrderIsoFin n 2).symm r
  have hr : r = lexSubseqOrderIsoFin n 2 α := ((lexSubseqOrderIsoFin n 2).apply_symm_apply r).symm
  have h1 : HasDerivAt
      (fun ε : ℝ ↦ (lexMultCompound 2 (1 + ε • A) *ᵥ basisWedgeVec n u v) r)
      ((lexAddCompound 2 n A *ᵥ basisWedgeVec n u v) r) 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun c _ ↦
      (matrix_hasDerivAt_entrywise (hasDerivAt_lexMultCompound_one_add 2 n A) r c).mul_const _
  have hfun : (fun ε : ℝ ↦ (lexMultCompound 2 (1 + ε • A) *ᵥ basisWedgeVec n u v) r) =
      fun ε : ℝ ↦
        basisWedgeVec n (u + ε • (A *ᵥ u)) (v + ε • (A *ᵥ v)) (lexSubseqOrderIsoFin n 2 α) := by
    funext ε
    have hmul := congrFun (congrFun (lexMultCompound_mul 2 (1 + ε • A) (pairCol n u v)) r)
      ⟨0, by decide⟩
    rw [one_add_smul_mul_pairCol] at hmul
    rw [← hr]
    change (lexMultCompound 2 (1 + ε • A) *ᵥ basisWedgeVec n u v) r =
      lexMultCompound 2 (pairCol n (u + ε • (A *ᵥ u)) (v + ε • (A *ᵥ v))) r ⟨0, by decide⟩
    rw [hmul, Matrix.mul_apply]
    rfl
  have h2 : HasDerivAt
      (fun ε : ℝ ↦
        basisWedgeVec n (u + ε • (A *ᵥ u)) (v + ε • (A *ᵥ v)) (lexSubseqOrderIsoFin n 2 α))
      ((basisWedgeVec n (A *ᵥ u) v + basisWedgeVec n u (A *ᵥ v)) r) 0 := by
    simp only [basisWedgeVec_apply_iso, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    let d (a b : ℝ) : HasDerivAt (fun ε : ℝ ↦ a + ε * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    have hd := ((d (u (α.toOrderEmb 0)) ((A *ᵥ u) (α.toOrderEmb 0))).mul
      (d (v (α.toOrderEmb 1)) ((A *ᵥ v) (α.toOrderEmb 1)))).sub
      ((d (v (α.toOrderEmb 0)) ((A *ᵥ v) (α.toOrderEmb 0))).mul
      (d (u (α.toOrderEmb 1)) ((A *ᵥ u) (α.toOrderEmb 1))))
    refine hd.congr_deriv ?_
    rw [hr]
    simp only [basisWedgeVec_apply_iso]
    ring
  rw [hfun] at h1
  exact h1.unique h2

private lemma mul_single_one_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    A * Matrix.single i j (1 : ℝ) = ∑ k : Fin n, A k i • Matrix.single k j (1 : ℝ) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hjb : j = b <;> simp [hjb]

private lemma single_one_mul_transpose_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    Matrix.single i j (1 : ℝ) * Aᵀ = ∑ k : Fin n, A k j • Matrix.single i k (1 : ℝ) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.transpose_apply, ite_mul, one_mul,
    zero_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hia : i = a <;> simp [hia]

/-- Lifting action of `A^{[2]}` on canonical wedge basis vectors: for `i < j`,
`skewLiftOp n (A^{[2]} *ᵥ [e^i e^j]^{(2)}) = A * skewLiftOp n ([e^i e^j]^{(2)}) +
skewLiftOp n ([e^i e^j]^{(2)}) * Aᵀ`. -/
theorem lemma_la2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i < j) :
    skewLiftOp n (lexAddCompound 2 n A *ᵥ basisWedgeVec n (Pi.single i 1) (Pi.single j 1)) =
      A * skewLiftOp n (basisWedgeVec n (Pi.single i 1) (Pi.single j 1)) +
        skewLiftOp n (basisWedgeVec n (Pi.single i 1) (Pi.single j 1)) * Aᵀ := by
  have hcol : ∀ p : Fin n, A *ᵥ Pi.single p (1 : ℝ) = ∑ k : Fin n, A k p • Pi.single k 1 := by
    intro p
    ext r
    simp [Matrix.mulVec_single, Pi.single_apply]
  have hleft_vec :
      basisWedgeVec n (A *ᵥ Pi.single i 1) (Pi.single j 1) =
        ∑ k : Fin n, A k i • basisWedgeVec n (Pi.single k 1) (Pi.single j 1) := by
    rw [hcol i]
    ext r
    rw [← (lexSubseqOrderIsoFin n 2).apply_symm_apply r]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisWedgeVec_apply_iso]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hright_vec :
      basisWedgeVec n (Pi.single i 1) (A *ᵥ Pi.single j 1) =
        ∑ k : Fin n, A k j • basisWedgeVec n (Pi.single i 1) (Pi.single k 1) := by
    rw [hcol j]
    ext r
    rw [← (lexSubseqOrderIsoFin n 2).apply_symm_apply r]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisWedgeVec_apply_iso]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [lexAddCompound_two_mulVec_basisWedgeVec, hleft_vec, hright_vec, map_add, map_sum, map_sum,
    skewLiftOp_basisWedgeVec_single hij]
  simp only [map_smul, skewLiftOp_basisWedgeVec_single_any]
  simp only [stdSkewBasis_def, smul_sub, Finset.sum_sub_distrib, ← mul_single_one_eq_sum,
    ← single_one_mul_transpose_eq_sum, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- Linear extension of `lemma_la2` to every vector `x : Fin (n.choose 2) → ℝ`:
`skewLiftOp n (lexAddCompound 2 n A *ᵥ x) = A * skewLiftOp n x + skewLiftOp n x * Aᵀ`. -/
theorem skewLiftOp_mulVec_lexAddCompound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (n.choose 2) → ℝ) :
    skewLiftOp n (lexAddCompound 2 n A *ᵥ x) = A * skewLiftOp n x + skewLiftOp n x * Aᵀ := by
  have hx : x = ∑ α : LexSubseq n 2,
      x (lexSubseqOrderIsoFin n 2 α) •
        basisWedgeVec n (Pi.single (α.toOrderEmb 0) 1) (Pi.single (α.toOrderEmb 1) 1) := by
    ext r
    let β := (lexSubseqOrderIsoFin n 2).symm r
    have hβ : β.toOrderEmb 0 < β.toOrderEmb 1 :=
      β.toOrderEmb.strictMono (by decide : (0 : Fin 2) < 1)
    have hr : r = lexSubseqOrderIsoFin n 2 β :=
      ((lexSubseqOrderIsoFin n 2).apply_symm_apply r).symm
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single β]
    · simp [basisWedgeVec_single_lt hβ, hr, ← eq_lexSubseqPair β]
    · intro α _ hα
      have hα_lt : α.toOrderEmb 0 < α.toOrderEmb 1 :=
        α.toOrderEmb.strictMono (by decide : (0 : Fin 2) < 1)
      rw [Pi.smul_apply, smul_eq_mul, basisWedgeVec_single_lt hα_lt, hr, Pi.single_apply,
        ite_eq_right (fun h ↦ hα (by
          have h' := (lexSubseqOrderIsoFin n 2).injective h.symm
          rw [eq_lexSubseqPair α]
          exact h')), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [Matrix.mulVec_sum, map_sum, map_sum, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hα_lt : α.toOrderEmb 0 < α.toOrderEmb 1 :=
    α.toOrderEmb.strictMono (by decide : (0 : Fin 2) < 1)
  rw [Matrix.mulVec_smul, map_smul, lemma_la2 A hα_lt, map_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add]

private lemma isSkewSymm_add_mul_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X + Xᵀ = 0) :
    (A * X + X * Aᵀ) + (A * X + X * Aᵀ)ᵀ = 0 := by
  have hX' : Xᵀ = -X := eq_neg_of_add_eq_zero_right hX
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hX', Matrix.mul_neg, Matrix.neg_mul]
  abel

/-- For any skew-symmetric `X` (`X + Xᵀ = 0`), `lexAddCompound 2 n A *ᵥ skewVec X =
skewVec (A * X + X * Aᵀ)`. -/
theorem lexAddCompound_two_mulVec_skew {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X + Xᵀ = 0) :
    lexAddCompound 2 n A *ᵥ skewVec X = skewVec (A * X + X * Aᵀ) := by
  apply skewLiftOp_injective n
  rw [skewLiftOp_mulVec_lexAddCompound, skewLiftOp_skewVec hX,
    skewLiftOp_skewVec (isSkewSymm_add_mul_transpose A hX)]

/-- The matrix Lyapunov solution `exp (t • A) * X₀ * exp (t • Aᵀ)` preserves skew-symmetry. -/
theorem isSkewSymm_matrixLyapSol {n : ℕ} (A X₀ : Matrix (Fin n) (Fin n) ℝ)
    (hX₀ : X₀ + X₀ᵀ = 0) (t : ℝ) :
    matrixLyapSol A X₀ t + (matrixLyapSol A X₀ t)ᵀ = 0 := by
  have hX₀' : X₀ᵀ = -X₀ := eq_neg_of_add_eq_zero_right hX₀
  rw [matrixLyapSol_def, Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.exp_transpose,
    ← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_transpose, hX₀', Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
    add_neg_cancel]

/-- Skew-symmetric matrix ODE reduction: if `X(0)` is skew-symmetric, every solution of
`X'(t) = A * X(t) + X(t) * Aᵀ` remains skew-symmetric for all `t`, and `v(X(t)) = skewVec (X(t))`
satisfies `v'(t) = A^{[2]} v(t)`. -/
theorem prop_skew_ode {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ t, HasDerivAt X (A * X t + X t * Aᵀ) t)
    (hX₀ : X 0 + (X 0)ᵀ = 0) :
    (∀ t, X t + (X t)ᵀ = 0) ∧
      (∀ t, HasDerivAt (fun s ↦ skewVec (X s)) (lexAddCompound 2 n A *ᵥ skewVec (X t)) t) := by
  have hskew : ∀ t, X t + (X t)ᵀ = 0 := fun t ↦ by
    rw [eq_matrixLyapSol_of_hasDerivAt hX t]
    exact isSkewSymm_matrixLyapSol A (X 0) hX₀ t
  refine ⟨hskew, fun t ↦ ?_⟩
  rw [lexAddCompound_two_mulVec_skew A (hskew t)]
  refine hasDerivAt_pi.2 fun i ↦ ?_
  exact matrix_hasDerivAt_entrywise (hX t) (((lexSubseqOrderIsoFin n 2).symm i).toOrderEmb 0)
    (((lexSubseqOrderIsoFin n 2).symm i).toOrderEmb 1)

/-! ### 5. Concrete `n = 2`, `n = 3`, and Hurwitz-witness examples -/

/-- For `n = 2`, `skewVec X = ![X 0 1]`. -/
theorem skewVec_fin_two (X : Matrix (Fin 2) (Fin 2) ℝ) :
    skewVec X = ![X 0 1] := by
  ext i
  have hi : i = ⟨0, by decide⟩ := Fin.ext (by
    have hlt := i.isLt
    have h2 : Nat.choose 2 2 = 1 := by decide
    omega)
  subst hi
  have h2 : (lexSubseqOrderIsoFin 2 2).symm ⟨0, by decide⟩ =
      lexSubseqPair (by decide : (0 : Fin 2) < 1) :=
    Subsingleton.elim _ _
  simp only [skewVec_def, h2, lexSubseqPair_apply_zero, lexSubseqPair_apply_one]
  rfl

/-- Concrete `n = 2` skew-symmetric matrix ODE identity:
`v'(t) = (a_{11} + a_{22}) x_{12} = A^{[2]} v(t)`. -/
theorem skew_fin_two_mul_add_mul_transpose (A X : Matrix (Fin 2) (Fin 2) ℝ)
    (hX : X + Xᵀ = 0) :
    (A * X + X * Aᵀ) 0 1 = (A 0 0 + A 1 1) * X 0 1 ∧
      (lexAddCompound 2 2 A *ᵥ skewVec X) ⟨0, by decide⟩ = (A 0 0 + A 1 1) * X 0 1 := by
  have h00 : X 0 0 = 0 := by
    have h := congrFun (congrFun hX 0) 0
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    linarith
  have h11 : X 1 1 = 0 := by
    have h := congrFun (congrFun hX 1) 1
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    linarith
  have h10 : X 1 0 = -X 0 1 := by
    have h := congrFun (congrFun hX 0) 1
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    linarith
  have h01 : (A * X + X * Aᵀ) 0 1 = (A 0 0 + A 1 1) * X 0 1 := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      h00, h11]
    ring
  refine ⟨h01, ?_⟩
  rw [lexAddCompound_two_mulVec_skew A hX, skewVec_fin_two]
  exact h01

private theorem lexSubseqOrderIsoFin_fin_three_two :
    (lexSubseqOrderIsoFin 3 2).symm ⟨0, by decide⟩ =
        lexSubseqPair (by decide : (0 : Fin 3) < 1) ∧
      (lexSubseqOrderIsoFin 3 2).symm ⟨1, by decide⟩ =
        lexSubseqPair (by decide : (0 : Fin 3) < 2) ∧
      (lexSubseqOrderIsoFin 3 2).symm ⟨2, by decide⟩ =
        lexSubseqPair (by decide : (1 : Fin 3) < 2) := by
  let e := lexSubseqOrderIsoFin 3 2
  let α0 := lexSubseqPair (by decide : (0 : Fin 3) < 1)
  let α1 := lexSubseqPair (by decide : (0 : Fin 3) < 2)
  let α2 := lexSubseqPair (by decide : (1 : Fin 3) < 2)
  have h01 : (e α0 : ℕ) < e α1 :=
    e.strictMono ((lexSubseqPair_lt_iff _ _).2 (Or.inr ⟨rfl, by decide⟩))
  have h12 : (e α1 : ℕ) < e α2 :=
    e.strictMono ((lexSubseqPair_lt_iff _ _).2 (Or.inl (by decide)))
  have hchoose : Nat.choose 3 2 = 3 := by decide
  have hlt : (e α2 : ℕ) < 3 := lt_of_lt_of_eq (e α2).isLt hchoose
  have h0 : e α0 = ⟨0, by decide⟩ := Fin.ext (show (e α0 : ℕ) = 0 by omega)
  have h1 : e α1 = ⟨1, by decide⟩ := Fin.ext (show (e α1 : ℕ) = 1 by omega)
  have h2 : e α2 = ⟨2, by decide⟩ := Fin.ext (show (e α2 : ℕ) = 2 by omega)
  exact ⟨by rw [← h0, e.symm_apply_apply], by rw [← h1, e.symm_apply_apply],
    by rw [← h2, e.symm_apply_apply]⟩

/-- Explicit `3 × 3` skew-symmetric matrix decomposition from the source paper. -/
theorem skew_fin_three_eq (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : X + Xᵀ = 0) :
    X = Matrix.of ![ ![0, X 0 1, X 0 2], ![-X 0 1, 0, X 1 2], ![-X 0 2, -X 1 2, 0] ] := by
  have hdiag : ∀ i : Fin 3, X i i = 0 := fun i ↦ by
    have h := congrFun (congrFun hX i) i
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    linarith
  have hswap : ∀ i j : Fin 3, X j i = -X i j := fun i j ↦ by
    have h := congrFun (congrFun hX i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact hdiag _ | exact hswap _ _ | rfl

/-- For `n = 3`, `skewVec X = ![X 0 1, X 0 2, X 1 2]`. -/
theorem skewVec_fin_three (X : Matrix (Fin 3) (Fin 3) ℝ) :
    skewVec X = ![X 0 1, X 0 2, X 1 2] := by
  obtain ⟨h0, h1, h2⟩ := lexSubseqOrderIsoFin_fin_three_two
  ext i
  have hchoose : Nat.choose 3 2 = 3 := by decide
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
    have hlt := i.isLt
    omega
  rcases hi with h | h | h
  · have hi0 : i = ⟨0, by decide⟩ := Fin.ext h
    subst hi0
    simp only [skewVec_def, h0, lexSubseqPair_apply_zero, lexSubseqPair_apply_one]
    rfl
  · have hi1 : i = ⟨1, by decide⟩ := Fin.ext h
    subst hi1
    simp only [skewVec_def, h1, lexSubseqPair_apply_zero, lexSubseqPair_apply_one]
    rfl
  · have hi2 : i = ⟨2, by decide⟩ := Fin.ext h
    subst hi2
    simp only [skewVec_def, h2, lexSubseqPair_apply_zero, lexSubseqPair_apply_one]
    rfl

/-- Explicit `3 × 3` expansion of a skew-symmetric matrix in the standard basis `S_{ij}`. -/
theorem skew_fin_three_basis_decomp (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : X + Xᵀ = 0) :
    X = X 0 1 • stdSkewBasis 3 0 1 + X 0 2 • stdSkewBasis 3 0 2 +
      X 1 2 • stdSkewBasis 3 1 2 := by
  rw [skew_fin_three_eq X hX]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stdSkewBasis_apply]

/-- Non-vacuity witness instantiating the matrix ODE, Kronecker-sum vectorization, symmetric
`L_2(A)` reduction, and skew-symmetric `A^{[2]}` reduction on `hurwitzWitness2` and nontrivial
symmetric and skew-symmetric initial matrices. -/
theorem matrixODE_witnesses :
    let Xsym : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![1, 2], ![2, 3] ]
    let Xskew : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![0, 1], ![-1, 0] ]
    Xsym.IsSymm ∧
      (∀ t, HasDerivAt (fun s ↦ rowVec (matrixLyapSol hurwitzWitness2 Xsym s))
        (kroneckerSumSelfFin 2 hurwitzWitness2 *ᵥ
          rowVec (matrixLyapSol hurwitzWitness2 Xsym t)) t) ∧
      (∀ t, HasDerivAt (fun s ↦ symmVec (matrixLyapSol hurwitzWitness2 Xsym s))
        (lowerSchlaflian 2 hurwitzWitness2 *ᵥ
          symmVec (matrixLyapSol hurwitzWitness2 Xsym t)) t) ∧
      (Xskew + Xskewᵀ = 0) ∧
      (∀ t, HasDerivAt (fun s ↦ skewVec (matrixLyapSol hurwitzWitness2 Xskew s))
        (lexAddCompound 2 2 hurwitzWitness2 *ᵥ
          skewVec (matrixLyapSol hurwitzWitness2 Xskew t)) t) := by
  intro Xsym Xskew
  have hXsym : Xsym.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hXskew : Xskew + Xskewᵀ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Xskew]
  have hode_sym : ∀ t, HasDerivAt (matrixLyapSol hurwitzWitness2 Xsym)
      (hurwitzWitness2 * matrixLyapSol hurwitzWitness2 Xsym t +
        matrixLyapSol hurwitzWitness2 Xsym t * hurwitzWitness2ᵀ) t :=
    hasDerivAt_matrixLyapSol hurwitzWitness2 Xsym
  have hode_skew : ∀ t, HasDerivAt (matrixLyapSol hurwitzWitness2 Xskew)
      (hurwitzWitness2 * matrixLyapSol hurwitzWitness2 Xskew t +
        matrixLyapSol hurwitzWitness2 Xskew t * hurwitzWitness2ᵀ) t :=
    hasDerivAt_matrixLyapSol hurwitzWitness2 Xskew
  refine ⟨hXsym, hasDerivAt_rowVec_of_ode hode_sym, ?_, hXskew, ?_⟩
  · exact (prop_symm_ode hode_sym (by simpa using hXsym)).2
  · exact (prop_skew_ode hode_skew (by simpa using hXskew)).2

/-- Non-vacuity witness at dimension `n = 3` instantiating the matrix ODE, Kronecker-sum
vectorization, symmetric `L_2(A)` reduction, and skew-symmetric `A^{[2]}` reduction on
`hurwitzWitness3`. -/
theorem matrixODE_witness3 :
    let Xsym : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![ ![1, 2, -1], ![2, 3, 4], ![-1, 4, 5] ]
    let Xskew : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![ ![0, 1, -2], ![-1, 0, 3], ![2, -3, 0] ]
    Xsym.IsSymm ∧
      (∀ t, HasDerivAt (fun s ↦ rowVec (matrixLyapSol hurwitzWitness3 Xsym s))
        (kroneckerSumSelfFin 3 hurwitzWitness3 *ᵥ
          rowVec (matrixLyapSol hurwitzWitness3 Xsym t)) t) ∧
      (∀ t, HasDerivAt (fun s ↦ symmVec (matrixLyapSol hurwitzWitness3 Xsym s))
        (lowerSchlaflian 2 hurwitzWitness3 *ᵥ
          symmVec (matrixLyapSol hurwitzWitness3 Xsym t)) t) ∧
      (Xskew + Xskewᵀ = 0) ∧
      (∀ t, HasDerivAt (fun s ↦ skewVec (matrixLyapSol hurwitzWitness3 Xskew s))
        (lexAddCompound 2 3 hurwitzWitness3 *ᵥ
          skewVec (matrixLyapSol hurwitzWitness3 Xskew t)) t) := by
  intro Xsym Xskew
  have hXsym : Xsym.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hXskew : Xskew + Xskewᵀ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Xskew]
  have hode_sym : ∀ t, HasDerivAt (matrixLyapSol hurwitzWitness3 Xsym)
      (hurwitzWitness3 * matrixLyapSol hurwitzWitness3 Xsym t +
        matrixLyapSol hurwitzWitness3 Xsym t * hurwitzWitness3ᵀ) t :=
    hasDerivAt_matrixLyapSol hurwitzWitness3 Xsym
  have hode_skew : ∀ t, HasDerivAt (matrixLyapSol hurwitzWitness3 Xskew)
      (hurwitzWitness3 * matrixLyapSol hurwitzWitness3 Xskew t +
        matrixLyapSol hurwitzWitness3 Xskew t * hurwitzWitness3ᵀ) t :=
    hasDerivAt_matrixLyapSol hurwitzWitness3 Xskew
  refine ⟨hXsym, hasDerivAt_rowVec_of_ode hode_sym, ?_, hXskew, ?_⟩
  · exact (prop_symm_ode hode_sym (by simpa using hXsym)).2
  · exact (prop_skew_ode hode_skew (by simpa using hXskew)).2

end SkewSymmetricCase

end Papers.arxiv_2509_17016
