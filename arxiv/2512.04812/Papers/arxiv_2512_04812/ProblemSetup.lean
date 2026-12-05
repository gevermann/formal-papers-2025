module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prince Kanhya, Udit Raj, "Construction of
   the Nearest Nonnegative Hankel Matrix for a Prescribed Eigenpair", arXiv:2512.04812,
   https://arxiv.org/abs/2512.04812. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.HankelStructure
public import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
public import Mathlib.Basic.Complex.Basic

/-!
# Nearest Nonnegative Hankel Matrix for a Prescribed Eigenpair: Problem Setup

This module formalizes the problem setup, structured Hankel parameterization, Stage A / Stage B
convex optimization formulations, real stacked quadratic forms, and polyhedral quadratic
programming bridges from Prince Kanhya and Udit Raj, *"Construction of the Nearest Nonnegative
Hankel Matrix for a Prescribed Eigenpair"* (`arXiv:2512.04812v1`), under standard Lean axioms:

1. **Entrywise nonnegativity and exact eigenpair realization** (`EntrywiseNonneg`,
   `IsExactRealization`, `eigenpairResidual`): admissibility conditions for a real `n × n`
   Hankel perturbation `ΔH` making `H + ΔH` entrywise nonnegative and realizing `(lam, x)` as an
   exact eigenpair, together with the Euclidean residual `‖(H + ΔH) x - lam • x‖₂`.
2. **Target residual, Hankel constraint matrix, and anti-diagonal parameterization**
   (`targetResidual`, `constraintMatrix`, `perturbationMatrix`): definitions of `r = lam • x - H x`,
   `C(x) = (I_n ⊗ xᵀ) S`, and `ΔH(z) = vec⁻¹(S z)`, proving `C(x) z = ΔH(z) x` and the Kronecker
   compatibility identity with `(xᵀ ⊗ I_n) vec(ΔH(z))`.
3. **Stage A and Stage B optimization problems** (`stageAObj`, `IsStageAFeasible`,
   `StageAFeasible`, `IsStageAMinimizer`, `stageBObj`, `IsStageBFeasible`, `IsStageBMinimizer`):
   minimum Frobenius-norm exact realization (Stage A), constrained least-squares eigenpair residual
   minimization (Stage B), equivalence with exact realization, and nonemptiness of Stage B
   feasibility for every Hankel matrix `H`.
4. **Real stacked quadratic forms and polyhedral QP bridges** (`stageBRealMat`, `stageBRealRhs`,
   `stageBHessianReal`, `stageBLinearReal`, `stageAIneqMat`, `stageAIneqRhs`, `stageBIneqMat`,
   `stageBIneqRhs`): real stacked representations of `C(x)` and `r`, quadratic-plus-linear
   decomposition of `stageBObj`, positive semidefiniteness of `stageBHessianReal`, and full
   equivalences with `Optimization.IsQPFeasible` and `Optimization.IsQPPrimalOpt`.

## Main declarations

- `EntrywiseNonneg`, `IsExactRealization`, `eigenpairResidual`.
- `targetResidual`, `constraintMatrix`, `constraintMatrix_eq_kronecker`, `perturbationMatrix`,
  `exists_perturbationMatrix_of_isHankelMatrix`, `hankelSubspace_finrank`,
  `constraintMatrix_mulVec_eq`, `kronecker_row_one_mulVec_perturbationMatrix`.
- `stageAObj`, `IsStageAFeasible`, `StageAFeasible`, `IsStageAMinimizer`,
  `isStageAFeasible_iff_isExactRealization`, `stageAFeasible_iff_exists_isExactRealization`.
- `stageBObj`, `IsStageBFeasible`, `IsStageBMinimizer`, `stageBObj_eq_eigenpairResidual_sq`,
  `stageBFeasible_nonempty`.
- `stageBRealMat`, `stageBRealRhs`, `stageBObj_eq_real_norm_sq`, `stageBHessianReal`,
  `stageBLinearReal`, `stageBHessianReal_eq_re_conjTranspose_mul`,
  `stageBLinearReal_eq_neg_two_re_conjTranspose_mulVec`, `stageBObj_eq_quad_add_linear`,
  `posSemidef_stageBHessianReal`, `stageBHessianReal_eq_transpose_mul_of_real`,
  `dotProduct_stageBHessianReal_eq_norm_sq`.
- `stageAIneqMat`, `stageAIneqRhs`, `isStageAFeasible_iff_isQPFeasible`,
  `isStageAMinimizer_iff_isQPPrimalOpt`, `stageBIneqMat`, `stageBIneqRhs`,
  `isStageBFeasible_iff_isQPFeasible`, `isStageBMinimizer_iff_isQPPrimalOpt`.

## Source correspondence

- `main.tex`:
  - Section 1 & Section 3.1 (Hankel subspace dimension): `hankelSubspace_finrank`.
  - Section 3 (Preliminaries and Notations, Hankel structure matrix `S`, Kronecker action, and
    Stage A / Stage B problem definitions): `EntrywiseNonneg`, `IsExactRealization`,
    `eigenpairResidual`, `targetResidual`, `constraintMatrix`, `perturbationMatrix`.
  - Section 4 (Main theorem & its proof: formulation of optimization problems (A) and (B) and
    real quadratic form): `stageAObj`, `IsStageAFeasible`, `StageAFeasible`, `IsStageAMinimizer`,
    `stageBObj`, `IsStageBFeasible`, `IsStageBMinimizer`, `stageBRealMat`, `stageBRealRhs`,
    `stageBHessianReal`, `stageBLinearReal`, `stageBHessianReal_eq_re_conjTranspose_mul`,
    `stageBLinearReal_eq_neg_two_re_conjTranspose_mulVec`, `stageAIneqMat`, `stageAIneqRhs`,
    `stageBIneqMat`, `stageBIneqRhs`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius Kronecker

namespace Papers.arxiv_2512_04812

/-! ### 1. Entrywise Nonnegativity & Exact Eigenpair Realization -/

section NonnegAndExactRealization

/-- Entrywise nonnegativity predicate for a real `m × n` matrix `A`: every entry satisfies
`0 ≤ A i j`. -/
def EntrywiseNonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, 0 ≤ A i j

/-- Definitional formula for `EntrywiseNonneg`. -/
theorem entrywiseNonneg_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EntrywiseNonneg A = ∀ i j, 0 ≤ A i j := rfl

/-- Entrywise characterization of `EntrywiseNonneg`. -/
@[simp, grind =]
theorem entrywiseNonneg_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    EntrywiseNonneg A ↔ ∀ i j, 0 ≤ A i j := Iff.rfl

/-- The zero matrix is entrywise nonnegative. -/
theorem entrywiseNonneg_zero {m n : ℕ} :
    EntrywiseNonneg (0 : Matrix (Fin m) (Fin n) ℝ) :=
  fun _ _ ↦ le_rfl

/-- Sum of two entrywise nonnegative matrices is entrywise nonnegative. -/
theorem EntrywiseNonneg.add {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (hA : EntrywiseNonneg A) (hB : EntrywiseNonneg B) :
    EntrywiseNonneg (A + B) :=
  fun i j ↦ add_nonneg (hA i j) (hB i j)

/-- Nonnegative scalar multiple of an entrywise nonnegative matrix is entrywise nonnegative. -/
theorem EntrywiseNonneg.smul {m n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : EntrywiseNonneg A) :
    EntrywiseNonneg (c • A) :=
  fun i j ↦ mul_nonneg hc (hA i j)

/-- Entrywise nonnegativity of `A` is equivalent to componentwise nonnegativity of its
column-major vectorization `Matrix.vecFin A`. -/
theorem entrywiseNonneg_iff_nonneg_vecFin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EntrywiseNonneg A ↔ 0 ≤ Matrix.vecFin A := by
  rw [entrywiseNonneg_iff, Pi.le_def]
  refine ⟨fun h p ↦ ?_, fun h i j ↦ ?_⟩
  · obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    rw [Pi.zero_apply, Matrix.vecFin_finProdFinEquiv]
    exact h i j
  · rw [← Matrix.vecFin_finProdFinEquiv A j i]
    exact h (finProdFinEquiv (j, i))

/-- Exact eigenpair realization predicate: a real `n × n` perturbation `ΔH` is an admissible
exact structured perturbation for `(H, lam, x)` when `ΔH` is Hankel, `H + ΔH` is entrywise
nonnegative, and `(H + ΔH) *ᵥ x = lam • x` over `ℂ`. -/
def IsExactRealization {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ)
    (ΔH : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ΔH.IsHankelMatrix ∧ EntrywiseNonneg (H + ΔH) ∧
    (H + ΔH).map Complex.ofReal *ᵥ x = lam • x

/-- Definitional formula for `IsExactRealization`. -/
theorem isExactRealization_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (ΔH : Matrix (Fin n) (Fin n) ℝ) :
    IsExactRealization H lam x ΔH =
      (ΔH.IsHankelMatrix ∧ EntrywiseNonneg (H + ΔH) ∧
        (H + ΔH).map Complex.ofReal *ᵥ x = lam • x) := rfl

/-- Characterization of `IsExactRealization`. -/
@[simp, grind =]
theorem isExactRealization_iff {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ}
    {x : Fin n → ℂ} {ΔH : Matrix (Fin n) (Fin n) ℝ} :
    IsExactRealization H lam x ΔH ↔
      ΔH.IsHankelMatrix ∧ (∀ i j, 0 ≤ (H + ΔH) i j) ∧
        (H + ΔH).map Complex.ofReal *ᵥ x = lam • x := Iff.rfl

/-- Hankel structure projection from `IsExactRealization`. -/
theorem IsExactRealization.isHankel {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ}
    {x : Fin n → ℂ} {ΔH : Matrix (Fin n) (Fin n) ℝ}
    (h : IsExactRealization H lam x ΔH) : ΔH.IsHankelMatrix := h.1

/-- Entrywise nonnegativity projection from `IsExactRealization`. -/
theorem IsExactRealization.nonneg {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ}
    {x : Fin n → ℂ} {ΔH : Matrix (Fin n) (Fin n) ℝ}
    (h : IsExactRealization H lam x ΔH) : EntrywiseNonneg (H + ΔH) := h.2.1

/-- Eigenpair equation projection from `IsExactRealization`. -/
theorem IsExactRealization.eigenpair {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ}
    {x : Fin n → ℂ} {ΔH : Matrix (Fin n) (Fin n) ℝ}
    (h : IsExactRealization H lam x ΔH) :
    (H + ΔH).map Complex.ofReal *ᵥ x = lam • x := h.2.2

/-- Euclidean `ℓ²` eigenpair residual `‖H x - lam • x‖₂` of a real matrix `H` at `(lam, x)`. -/
noncomputable def eigenpairResidual {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) : ℝ :=
  ‖WithLp.toLp 2 (H.map Complex.ofReal *ᵥ x - lam • x)‖

/-- Definitional formula for `eigenpairResidual`. -/
theorem eigenpairResidual_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) :
    eigenpairResidual H lam x = ‖WithLp.toLp 2 (H.map Complex.ofReal *ᵥ x - lam • x)‖ := rfl

/-- The eigenpair residual at `x = 0` vanishes. -/
@[simp, grind =]
theorem eigenpairResidual_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) :
    eigenpairResidual H lam 0 = 0 := by
  simp [eigenpairResidual_def]

/-- The eigenpair residual is nonnegative. -/
theorem eigenpairResidual_nonneg {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) : 0 ≤ eigenpairResidual H lam x :=
  norm_nonneg _

/-- The eigenpair residual vanishes if and only if `(lam, x)` satisfies `H x = lam • x`. -/
theorem eigenpairResidual_eq_zero_iff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) :
    eigenpairResidual H lam x = 0 ↔ H.map Complex.ofReal *ᵥ x = lam • x := by
  rw [eigenpairResidual_def, norm_eq_zero]
  exact ⟨fun h ↦ sub_eq_zero.mp (congrArg WithLp.ofLp h),
    fun h ↦ by rw [sub_eq_zero.mpr h]; rfl⟩

end NonnegAndExactRealization

/-! ### 2. Target Residual, Hankel Constraint Matrix, and Perturbation Parameterization -/

section ResidualAndConstraintMatrix

/-- Target eigenpair residual `r = lam • x - H x` for the structured perturbation equation. -/
def targetResidual {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ) :
    Fin n → ℂ :=
  lam • x - H.map Complex.ofReal *ᵥ x

/-- Definitional formula for `targetResidual`. -/
theorem targetResidual_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ) :
    targetResidual H lam x = lam • x - H.map Complex.ofReal *ᵥ x := rfl

/-- Entrywise evaluation of `targetResidual`. -/
@[simp, grind =]
theorem targetResidual_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (i : Fin n) :
    targetResidual H lam x i = lam * x i - (H.map Complex.ofReal *ᵥ x) i := rfl

/-- Complex `n × (2n - 1)` Hankel constraint matrix `C(x) = (I_n ⊗ xᵀ) S` associated with
`x : Fin n → ℂ`. -/
def constraintMatrix {n : ℕ} (x : Fin n → ℂ) : Matrix (Fin n) (Fin (2 * n - 1)) ℂ :=
  Matrix.hankelActionMatrix x

/-- Definitional formula for `constraintMatrix`. -/
theorem constraintMatrix_def {n : ℕ} (x : Fin n → ℂ) :
    constraintMatrix x = Matrix.hankelActionMatrix x := rfl

/-- Entrywise formula for `constraintMatrix`. -/
@[simp, grind =]
theorem constraintMatrix_apply {n : ℕ} (x : Fin n → ℂ) (i : Fin n) (k : Fin (2 * n - 1)) :
    constraintMatrix x i k = ∑ j : Fin n, if i.val + j.val = k.val then x j else 0 :=
  Matrix.hankelActionMatrix_apply x i k

/-- Kronecker-structure factorization `C(x) = (I_n ⊗ xᵀ) S` of `constraintMatrix x`. -/
theorem constraintMatrix_eq_kronecker {n : ℕ} (x : Fin n → ℂ) :
    constraintMatrix x =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Matrix.of (fun (_ : Fin 1) j ↦ x j)).submatrix
        (fun i ↦ (i, 0)) finProdFinEquiv.symm * Matrix.hankelStructureMatrix n ℂ :=
  Matrix.hankelActionMatrix_def x

/-- Real `n × n` Hankel perturbation matrix `ΔH(z) = vec⁻¹(S z)` parameterized by its
`2n - 1` anti-diagonal entries `z : Fin (2 * n - 1) → ℝ`. -/
def perturbationMatrix (n : ℕ) (z : Fin (2 * n - 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.unvecFin n n (Matrix.hankelStructureMatrix n ℝ *ᵥ z)

/-- Definitional formula for `perturbationMatrix`. -/
theorem perturbationMatrix_def (n : ℕ) (z : Fin (2 * n - 1) → ℝ) :
    perturbationMatrix n z = Matrix.unvecFin n n (Matrix.hankelStructureMatrix n ℝ *ᵥ z) := rfl

/-- Entrywise evaluation of `perturbationMatrix n z` along anti-diagonals `i + j`. -/
@[simp, grind =]
theorem perturbationMatrix_apply (n : ℕ) (z : Fin (2 * n - 1) → ℝ) (i j : Fin n) :
    perturbationMatrix n z i j = z ⟨i.val + j.val, by omega⟩ := by
  rw [perturbationMatrix_def, Matrix.unvecFin_hankelStructureMatrix_mulVec,
    Matrix.hankelOfVec_apply]

/-- Equality between `perturbationMatrix n z` and `Matrix.hankelOfVec n z`. -/
theorem perturbationMatrix_eq_hankelOfVec (n : ℕ) (z : Fin (2 * n - 1) → ℝ) :
    perturbationMatrix n z = Matrix.hankelOfVec n z :=
  Matrix.unvecFin_hankelStructureMatrix_mulVec n z

/-- Every `perturbationMatrix n z` is a Hankel matrix. -/
@[simp]
theorem isHankelMatrix_perturbationMatrix (n : ℕ) (z : Fin (2 * n - 1) → ℝ) :
    (perturbationMatrix n z).IsHankelMatrix :=
  Matrix.isHankelMatrix_unvecFin_hankelStructureMatrix_mulVec n z

/-- Every real `n × n` Hankel matrix `H` is realized as `perturbationMatrix n z` for some
parameter vector `z : Fin (2 * n - 1) → ℝ`. -/
theorem exists_perturbationMatrix_of_isHankelMatrix {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHankelMatrix) :
    ∃ z : Fin (2 * n - 1) → ℝ, perturbationMatrix n z = H := by
  refine ⟨Matrix.vecOfHankel H, ?_⟩
  rw [perturbationMatrix_def, ← hH.vecFin_eq_hankelStructureMatrix_mulVec,
    Matrix.unvecFin_vecFin]

/-- The space of `n × n` Hankel matrices over a field `F` has dimension `2 * n - 1`. -/
theorem hankelSubspace_finrank (n : ℕ) (F : Type*) [Field F] :
    Module.finrank F (Matrix.hankelSubmodule n F) = 2 * n - 1 :=
  Matrix.finrank_hankelSubmodule n F

/-- Action of `constraintMatrix x` on a real parameter vector `z` agrees with matrix-vector
multiplication by the complexified perturbation `(perturbationMatrix n z).map Complex.ofReal`. -/
theorem constraintMatrix_mulVec_eq {n : ℕ} (x : Fin n → ℂ) (z : Fin (2 * n - 1) → ℝ) :
    constraintMatrix x *ᵥ (Complex.ofReal ∘ z) =
      (perturbationMatrix n z).map Complex.ofReal *ᵥ x := by
  rw [constraintMatrix_def, perturbationMatrix_def]
  exact Matrix.hankelActionMatrix_map_mulVec_eq x z

/-- Equivalence between the left-Kronecker row action `(xᵀ ⊗ I_n) vec(ΔH(z))` and the
right-Kronecker constraint product `C(x) z`. -/
theorem kronecker_row_one_mulVec_perturbationMatrix {n : ℕ} (x : Fin n → ℂ)
    (z : Fin (2 * n - 1) → ℝ) (i : Fin n) :
    ((Matrix.of (fun (_ : Fin 1) j ↦ x j) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
        ((perturbationMatrix n z).map Complex.ofReal).vec) (0, i) =
      (constraintMatrix x *ᵥ (Complex.ofReal ∘ z)) i := by
  rw [Matrix.kronecker_row_one_mulVec_vec, constraintMatrix_mulVec_eq]

end ResidualAndConstraintMatrix

/-! ### 3. Stage A & Stage B Objectives, Feasibility, and Optimality Predicates -/

section StageAAndStageB

/-- Stage A objective function `‖S z‖₂²`, equal to the squared Frobenius norm `‖ΔH(z)‖_F²`. -/
noncomputable def stageAObj (n : ℕ) (z : Fin (2 * n - 1) → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (Matrix.hankelStructureMatrix n ℝ *ᵥ z)‖ ^ 2

/-- Definitional formula for `stageAObj`. -/
theorem stageAObj_def (n : ℕ) (z : Fin (2 * n - 1) → ℝ) :
    stageAObj n z = ‖WithLp.toLp 2 (Matrix.hankelStructureMatrix n ℝ *ᵥ z)‖ ^ 2 := rfl

/-- The Stage A objective vanishes at `z = 0`. -/
@[simp, grind =]
theorem stageAObj_zero (n : ℕ) : stageAObj n 0 = 0 := by
  simp [stageAObj_def]

/-- The Stage A objective is nonnegative. -/
theorem stageAObj_nonneg (n : ℕ) (z : Fin (2 * n - 1) → ℝ) : 0 ≤ stageAObj n z :=
  sq_nonneg _

/-- The Stage A objective `stageAObj n z` equals the squared Frobenius norm
`‖perturbationMatrix n z‖ ^ 2`. -/
theorem stageAObj_eq_frobenius_norm_sq (n : ℕ) (z : Fin (2 * n - 1) → ℝ) :
    stageAObj n z = ‖perturbationMatrix n z‖ ^ 2 := by
  rw [stageAObj_def, perturbationMatrix_def,
    Matrix.frobenius_norm_sq_unvecFin_hankelStructureMatrix_mulVec]

/-- The Stage A objective `stageAObj n z` equals the Gram quadratic form
`z ⬝ᵥ ((Sᵀ * S) *ᵥ z)`. -/
theorem stageAObj_eq_dotProduct_gram (n : ℕ) (z : Fin (2 * n - 1) → ℝ) :
    stageAObj n z =
      z ⬝ᵥ (((Matrix.hankelStructureMatrix n ℝ)ᵀ * Matrix.hankelStructureMatrix n ℝ) *ᵥ z) := by
  rw [stageAObj_def, Matrix.norm_sq_hankelStructureMatrix_mulVec]

/-- Feasibility predicate for Stage A: `C(x) z = r` and `S z ≥ -vec(H)`. -/
def IsStageAFeasible {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ)
    (z : Fin (2 * n - 1) → ℝ) : Prop :=
  constraintMatrix x *ᵥ (Complex.ofReal ∘ z) = targetResidual H lam x ∧
    -(Matrix.vecFin H) ≤ Matrix.hankelStructureMatrix n ℝ *ᵥ z

/-- Definitional formula for `IsStageAFeasible`. -/
theorem isStageAFeasible_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (z : Fin (2 * n - 1) → ℝ) :
    IsStageAFeasible H lam x z =
      (constraintMatrix x *ᵥ (Complex.ofReal ∘ z) = targetResidual H lam x ∧
        -(Matrix.vecFin H) ≤ Matrix.hankelStructureMatrix n ℝ *ᵥ z) := rfl

/-- Characterization of `IsStageAFeasible`. -/
@[simp, grind =]
theorem isStageAFeasible_iff {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ}
    {x : Fin n → ℂ} {z : Fin (2 * n - 1) → ℝ} :
    IsStageAFeasible H lam x z ↔
      constraintMatrix x *ᵥ (Complex.ofReal ∘ z) = targetResidual H lam x ∧
        -(Matrix.vecFin H) ≤ Matrix.hankelStructureMatrix n ℝ *ᵥ z := Iff.rfl

/-- Linear equality projection from `IsStageAFeasible`. -/
theorem IsStageAFeasible.mulVec_eq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ}
    {x : Fin n → ℂ} {z : Fin (2 * n - 1) → ℝ} (h : IsStageAFeasible H lam x z) :
    constraintMatrix x *ᵥ (Complex.ofReal ∘ z) = targetResidual H lam x := h.1

/-- Nonnegativity inequality projection from `IsStageAFeasible`. -/
theorem IsStageAFeasible.nonneg_ineq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ}
    {x : Fin n → ℂ} {z : Fin (2 * n - 1) → ℝ} (h : IsStageAFeasible H lam x z) :
    -(Matrix.vecFin H) ≤ Matrix.hankelStructureMatrix n ℝ *ᵥ z := h.2

/-- Stage A feasibility of `z` is equivalent to
`IsExactRealization H lam x (perturbationMatrix n z)`. -/
theorem isStageAFeasible_iff_isExactRealization {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℂ) (x : Fin n → ℂ) (z : Fin (2 * n - 1) → ℝ) :
    IsStageAFeasible H lam x z ↔ IsExactRealization H lam x (perturbationMatrix n z) := by
  have hnonneg : -(Matrix.vecFin H) ≤ Matrix.hankelStructureMatrix n ℝ *ᵥ z ↔
      ∀ i j, 0 ≤ (H + perturbationMatrix n z) i j := by
    rw [perturbationMatrix_def, Matrix.entrywiseNonneg_add_unvecFin_iff]
  have heig : constraintMatrix x *ᵥ (Complex.ofReal ∘ z) = targetResidual H lam x ↔
      (H + perturbationMatrix n z).map Complex.ofReal *ᵥ x = lam • x := by
    rw [constraintMatrix_mulVec_eq, targetResidual_def,
      Matrix.map_add Complex.ofReal Complex.ofReal_add, Matrix.add_mulVec, eq_sub_iff_add_eq']
  rw [isStageAFeasible_iff, isExactRealization_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨isHankelMatrix_perturbationMatrix n z, hnonneg.mp h2, heig.mp h1⟩,
    fun ⟨_, h2, h1⟩ ↦ ⟨heig.mpr h1, hnonneg.mpr h2⟩⟩

/-- Existence of a Stage A feasible parameter vector `z`. -/
def StageAFeasible {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ) : Prop :=
  ∃ z, IsStageAFeasible H lam x z

/-- Definitional formula for `StageAFeasible`. -/
theorem stageAFeasible_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) :
    StageAFeasible H lam x = ∃ z, IsStageAFeasible H lam x z := rfl

/-- Characterization of `StageAFeasible`. -/
@[simp, grind =]
theorem stageAFeasible_iff {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ}
    {x : Fin n → ℂ} :
    StageAFeasible H lam x ↔ ∃ z, IsStageAFeasible H lam x z := Iff.rfl

/-- `StageAFeasible H lam x` holds if and only if there exists a structured perturbation `ΔH`
satisfying `IsExactRealization H lam x ΔH`. -/
theorem stageAFeasible_iff_exists_isExactRealization {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℂ) (x : Fin n → ℂ) :
    StageAFeasible H lam x ↔ ∃ ΔH, IsExactRealization H lam x ΔH := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨perturbationMatrix n z, (isStageAFeasible_iff_isExactRealization H lam x z).mp hz⟩
  · rintro ⟨ΔH, hΔ⟩
    obtain ⟨z, rfl⟩ := exists_perturbationMatrix_of_isHankelMatrix hΔ.isHankel
    exact ⟨z, (isStageAFeasible_iff_isExactRealization H lam x z).mpr hΔ⟩

/-- Global minimizer predicate for Stage A: `zStar` is Stage A feasible and minimizes
`stageAObj n` among all Stage A feasible vectors. -/
def IsStageAMinimizer {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ)
    (zStar : Fin (2 * n - 1) → ℝ) : Prop :=
  IsStageAFeasible H lam x zStar ∧
    ∀ z, IsStageAFeasible H lam x z → stageAObj n zStar ≤ stageAObj n z

/-- Definitional formula for `IsStageAMinimizer`. -/
theorem isStageAMinimizer_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (zStar : Fin (2 * n - 1) → ℝ) :
    IsStageAMinimizer H lam x zStar =
      (IsStageAFeasible H lam x zStar ∧
        ∀ z, IsStageAFeasible H lam x z → stageAObj n zStar ≤ stageAObj n z) := rfl

/-- Characterization of `IsStageAMinimizer`. -/
@[simp, grind =]
theorem isStageAMinimizer_iff {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ}
    {x : Fin n → ℂ} {zStar : Fin (2 * n - 1) → ℝ} :
    IsStageAMinimizer H lam x zStar ↔
      IsStageAFeasible H lam x zStar ∧
        ∀ z, IsStageAFeasible H lam x z → stageAObj n zStar ≤ stageAObj n z := Iff.rfl

/-- Feasibility projection from `IsStageAMinimizer`. -/
theorem IsStageAMinimizer.feasible {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ}
    {x : Fin n → ℂ} {zStar : Fin (2 * n - 1) → ℝ}
    (h : IsStageAMinimizer H lam x zStar) : IsStageAFeasible H lam x zStar := h.1

/-- Optimality inequality projection from `IsStageAMinimizer`. -/
theorem IsStageAMinimizer.le_of_feasible {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ}
    {x : Fin n → ℂ} {zStar z : Fin (2 * n - 1) → ℝ}
    (h : IsStageAMinimizer H lam x zStar) (hz : IsStageAFeasible H lam x z) :
    stageAObj n zStar ≤ stageAObj n z := h.2 z hz

/-- Stage B objective function `‖C(x) z - r‖₂²`, equal to the squared eigenpair residual of
`H + perturbationMatrix n z` at `(lam, x)`. -/
noncomputable def stageBObj {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ)
    (z : Fin (2 * n - 1) → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (constraintMatrix x *ᵥ (Complex.ofReal ∘ z) - targetResidual H lam x)‖ ^ 2

/-- Definitional formula for `stageBObj`. -/
theorem stageBObj_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ)
    (z : Fin (2 * n - 1) → ℝ) :
    stageBObj H lam x z =
      ‖WithLp.toLp 2 (constraintMatrix x *ᵥ (Complex.ofReal ∘ z) - targetResidual H lam x)‖ ^ 2 :=
  rfl

/-- The Stage B objective at `z = 0` equals the squared norm of `targetResidual H lam x`. -/
@[simp, grind =]
theorem stageBObj_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ) :
    stageBObj H lam x 0 = ‖WithLp.toLp 2 (targetResidual H lam x)‖ ^ 2 := by
  simp [stageBObj_def]

/-- The Stage B objective is nonnegative. -/
theorem stageBObj_nonneg {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ)
    (z : Fin (2 * n - 1) → ℝ) : 0 ≤ stageBObj H lam x z :=
  sq_nonneg _

/-- The Stage B objective `stageBObj H lam x z` equals the squared eigenpair residual
`eigenpairResidual (H + perturbationMatrix n z) lam x ^ 2`. -/
theorem stageBObj_eq_eigenpairResidual_sq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (z : Fin (2 * n - 1) → ℝ) :
    stageBObj H lam x z = eigenpairResidual (H + perturbationMatrix n z) lam x ^ 2 := by
  rw [stageBObj_def, eigenpairResidual_def]
  congr 2
  rw [constraintMatrix_mulVec_eq, targetResidual_def,
    Matrix.map_add Complex.ofReal Complex.ofReal_add, Matrix.add_mulVec]
  abel_nf

/-- Feasibility predicate for Stage B: `S z ≥ -vec(H)` (entrywise nonnegativity of
`H + perturbationMatrix n z`). -/
def IsStageBFeasible {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (z : Fin (2 * n - 1) → ℝ) : Prop :=
  -(Matrix.vecFin H) ≤ Matrix.hankelStructureMatrix n ℝ *ᵥ z

/-- Definitional formula for `IsStageBFeasible`. -/
theorem isStageBFeasible_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin (2 * n - 1) → ℝ) :
    IsStageBFeasible H z = (-(Matrix.vecFin H) ≤ Matrix.hankelStructureMatrix n ℝ *ᵥ z) := rfl

/-- Characterization of `IsStageBFeasible`. -/
@[simp, grind =]
theorem isStageBFeasible_iff {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin (2 * n - 1) → ℝ} :
    IsStageBFeasible H z ↔ -(Matrix.vecFin H) ≤ Matrix.hankelStructureMatrix n ℝ *ᵥ z := Iff.rfl

/-- Every Stage A feasible parameter vector is Stage B feasible. -/
theorem IsStageAFeasible.isStageBFeasible {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ}
    {x : Fin n → ℂ} {z : Fin (2 * n - 1) → ℝ} (h : IsStageAFeasible H lam x z) :
    IsStageBFeasible H z := h.2

/-- Stage B feasibility of `z` is equivalent to entrywise nonnegativity of
`H + perturbationMatrix n z`. -/
theorem isStageBFeasible_iff_nonneg {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin (2 * n - 1) → ℝ) :
    IsStageBFeasible H z ↔ EntrywiseNonneg (H + perturbationMatrix n z) := by
  rw [isStageBFeasible_iff, entrywiseNonneg_iff, perturbationMatrix_def,
    Matrix.entrywiseNonneg_add_unvecFin_iff]

/-- For every `n × n` Hankel matrix `H`, the Stage B feasible region is nonempty
(witnessed by `z = -Matrix.vecOfHankel H`). -/
theorem stageBFeasible_nonempty {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHankelMatrix) :
    ∃ z, IsStageBFeasible H z := by
  refine ⟨-(Matrix.vecOfHankel H), ?_⟩
  rw [isStageBFeasible_iff, Matrix.mulVec_neg, ← hH.vecFin_eq_hankelStructureMatrix_mulVec]

/-- Global minimizer predicate for Stage B: `zTilde` is Stage B feasible and minimizes
`stageBObj H lam x` among all Stage B feasible vectors. -/
def IsStageBMinimizer {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ)
    (zTilde : Fin (2 * n - 1) → ℝ) : Prop :=
  IsStageBFeasible H zTilde ∧
    ∀ z, IsStageBFeasible H z → stageBObj H lam x zTilde ≤ stageBObj H lam x z

/-- Definitional formula for `IsStageBMinimizer`. -/
theorem isStageBMinimizer_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (zTilde : Fin (2 * n - 1) → ℝ) :
    IsStageBMinimizer H lam x zTilde =
      (IsStageBFeasible H zTilde ∧
        ∀ z, IsStageBFeasible H z → stageBObj H lam x zTilde ≤ stageBObj H lam x z) := rfl

/-- Characterization of `IsStageBMinimizer`. -/
@[simp, grind =]
theorem isStageBMinimizer_iff {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ}
    {x : Fin n → ℂ} {zTilde : Fin (2 * n - 1) → ℝ} :
    IsStageBMinimizer H lam x zTilde ↔
      IsStageBFeasible H zTilde ∧
        ∀ z, IsStageBFeasible H z → stageBObj H lam x zTilde ≤ stageBObj H lam x z := Iff.rfl

/-- Feasibility projection from `IsStageBMinimizer`. -/
theorem IsStageBMinimizer.feasible {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ}
    {x : Fin n → ℂ} {zTilde : Fin (2 * n - 1) → ℝ}
    (h : IsStageBMinimizer H lam x zTilde) : IsStageBFeasible H zTilde := h.1

/-- Optimality inequality projection from `IsStageBMinimizer`. -/
theorem IsStageBMinimizer.le_of_feasible {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ}
    {x : Fin n → ℂ} {zTilde z : Fin (2 * n - 1) → ℝ}
    (h : IsStageBMinimizer H lam x zTilde) (hz : IsStageBFeasible H z) :
    stageBObj H lam x zTilde ≤ stageBObj H lam x z := h.2 z hz

end StageAAndStageB

/-! ### 4. Real Quadratic Form & Standard QP Bridges for Stage A and Stage B -/

section RealQuadraticAndQPBridges

/-- Real `(2n) × (2n - 1)` matrix stacking the real part `Re(C(x))` above the imaginary part
`Im(C(x))`. -/
def stageBRealMat {n : ℕ} (x : Fin n → ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin (2 * n - 1)) ℝ :=
  Matrix.of (Sum.elim (fun i k ↦ (constraintMatrix x i k).re)
    (fun i k ↦ (constraintMatrix x i k).im))

/-- Definitional formula for `stageBRealMat`. -/
theorem stageBRealMat_def {n : ℕ} (x : Fin n → ℂ) :
    stageBRealMat x =
      Matrix.of (Sum.elim (fun i k ↦ (constraintMatrix x i k).re)
        (fun i k ↦ (constraintMatrix x i k).im)) := rfl

/-- Entrywise evaluation of `stageBRealMat` on the real-part block `Sum.inl i`. -/
@[simp, grind =]
theorem stageBRealMat_apply_inl {n : ℕ} (x : Fin n → ℂ) (i : Fin n) (k : Fin (2 * n - 1)) :
    stageBRealMat x (Sum.inl i) k =
      ∑ j : Fin n, if i.val + j.val = k.val then (x j).re else 0 := by
  change (constraintMatrix x i k).re = _
  rw [constraintMatrix_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Entrywise evaluation of `stageBRealMat` on the imaginary-part block `Sum.inr i`. -/
@[simp, grind =]
theorem stageBRealMat_apply_inr {n : ℕ} (x : Fin n → ℂ) (i : Fin n) (k : Fin (2 * n - 1)) :
    stageBRealMat x (Sum.inr i) k =
      ∑ j : Fin n, if i.val + j.val = k.val then (x j).im else 0 := by
  change (constraintMatrix x i k).im = _
  rw [constraintMatrix_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Real `2n`-vector stacking the real part `Re(r)` above the imaginary part `Im(r)` of
`r = targetResidual H lam x`. -/
def stageBRealRhs {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ) :
    Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i ↦ (targetResidual H lam x i).re)
    (fun i ↦ (targetResidual H lam x i).im)

/-- Definitional formula for `stageBRealRhs`. -/
theorem stageBRealRhs_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ) :
    stageBRealRhs H lam x =
      Sum.elim (fun i ↦ (targetResidual H lam x i).re)
        (fun i ↦ (targetResidual H lam x i).im) := rfl

/-- Entrywise evaluation of `stageBRealRhs` on the real-part block `Sum.inl i`. -/
@[simp, grind =]
theorem stageBRealRhs_apply_inl {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (i : Fin n) :
    stageBRealRhs H lam x (Sum.inl i) =
      (lam * x i).re - ((H.map Complex.ofReal *ᵥ x) i).re := by
  change (targetResidual H lam x i).re = _
  rw [targetResidual_apply, Complex.sub_re]

/-- Entrywise evaluation of `stageBRealRhs` on the imaginary-part block `Sum.inr i`. -/
@[simp, grind =]
theorem stageBRealRhs_apply_inr {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (i : Fin n) :
    stageBRealRhs H lam x (Sum.inr i) =
      (lam * x i).im - ((H.map Complex.ofReal *ᵥ x) i).im := by
  change (targetResidual H lam x i).im = _
  rw [targetResidual_apply, Complex.sub_im]

private lemma stageBRealMat_mulVec_inl {n : ℕ} (x : Fin n → ℂ) (z : Fin (2 * n - 1) → ℝ)
    (i : Fin n) :
    (stageBRealMat x *ᵥ z) (Sum.inl i) =
      ((constraintMatrix x *ᵥ (Complex.ofReal ∘ z)) i).re := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hent : stageBRealMat x (Sum.inl i) k = (constraintMatrix x i k).re := rfl
  rw [hent, Function.comp_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

private lemma stageBRealMat_mulVec_inr {n : ℕ} (x : Fin n → ℂ) (z : Fin (2 * n - 1) → ℝ)
    (i : Fin n) :
    (stageBRealMat x *ᵥ z) (Sum.inr i) =
      ((constraintMatrix x *ᵥ (Complex.ofReal ∘ z)) i).im := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hent : stageBRealMat x (Sum.inr i) k = (constraintMatrix x i k).im := rfl
  rw [hent, Function.comp_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_add]

private lemma complex_norm_sq_eq_real_sum {n : ℕ} (v : Fin n → ℂ) :
    ‖WithLp.toLp 2 v‖ ^ 2 =
      ‖WithLp.toLp 2 (Sum.elim (fun i ↦ (v i).re) (fun i ↦ (v i).im))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Equivalence between the complex Stage B objective `stageBObj H lam x z` and the real
stacked squared Euclidean norm `‖stageBRealMat x *ᵥ z - stageBRealRhs H lam x‖₂²`. -/
theorem stageBObj_eq_real_norm_sq {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (z : Fin (2 * n - 1) → ℝ) :
    stageBObj H lam x z =
      ‖WithLp.toLp 2 (stageBRealMat x *ᵥ z - stageBRealRhs H lam x)‖ ^ 2 := by
  rw [stageBObj_def, complex_norm_sq_eq_real_sum]
  congr 2
  ext p
  rcases p with i | i
  · simp only [Sum.elim_inl, Pi.sub_apply, Complex.sub_re, stageBRealMat_mulVec_inl]
    rfl
  · simp only [Sum.elim_inr, Pi.sub_apply, Complex.sub_im, stageBRealMat_mulVec_inr]
    rfl

/-- Real `(2n - 1) × (2n - 1)` Gram Hessian `(stageBRealMat x)ᵀ * stageBRealMat x` of Stage B
(equal to `Re(C(x)ᴴ C(x))`). -/
def stageBHessianReal {n : ℕ} (x : Fin n → ℂ) :
    Matrix (Fin (2 * n - 1)) (Fin (2 * n - 1)) ℝ :=
  (stageBRealMat x)ᵀ * stageBRealMat x

/-- Definitional formula for `stageBHessianReal`. -/
theorem stageBHessianReal_def {n : ℕ} (x : Fin n → ℂ) :
    stageBHessianReal x = (stageBRealMat x)ᵀ * stageBRealMat x := rfl

/-- Entrywise evaluation of `stageBHessianReal`. -/
@[simp, grind =]
theorem stageBHessianReal_apply {n : ℕ} (x : Fin n → ℂ) (j k : Fin (2 * n - 1)) :
    stageBHessianReal x j k =
      ∑ p : Fin n ⊕ Fin n, stageBRealMat x p j * stageBRealMat x p k := by
  rw [stageBHessianReal_def, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply]

/-- Real `(2n - 1)`-dimensional linear coefficient vector `-2 * (stageBRealMat x)ᵀ *ᵥ
stageBRealRhs H lam x` of the Stage B quadratic expansion. -/
def stageBLinearReal {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ) :
    Fin (2 * n - 1) → ℝ :=
  (-2 : ℝ) • ((stageBRealMat x)ᵀ *ᵥ stageBRealRhs H lam x)

/-- Definitional formula for `stageBLinearReal`. -/
theorem stageBLinearReal_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) :
    stageBLinearReal H lam x =
      (-2 : ℝ) • ((stageBRealMat x)ᵀ *ᵥ stageBRealRhs H lam x) := rfl

/-- Entrywise evaluation of `stageBLinearReal`. -/
@[simp, grind =]
theorem stageBLinearReal_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (k : Fin (2 * n - 1)) :
    stageBLinearReal H lam x k =
      (-2 : ℝ) * ∑ p : Fin n ⊕ Fin n, stageBRealMat x p k * stageBRealRhs H lam x p := by
  rw [stageBLinearReal_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  simp [Matrix.transpose_apply]

/-- Entrywise identity `stageBHessianReal x j k = Re((C(x)ᴴ * C(x)) j k)`. -/
theorem stageBHessianReal_eq_re_conjTranspose_mul {n : ℕ} (x : Fin n → ℂ)
    (j k : Fin (2 * n - 1)) :
    stageBHessianReal x j k =
      (((constraintMatrix x)ᴴ * constraintMatrix x) j k).re := by
  rw [stageBHessianReal_apply, Fintype.sum_sum_type, Matrix.mul_apply, Complex.re_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hre (m : Fin (2 * n - 1)) :
      stageBRealMat x (Sum.inl i) m = (constraintMatrix x i m).re := rfl
  have him (m : Fin (2 * n - 1)) :
      stageBRealMat x (Sum.inr i) m = (constraintMatrix x i m).im := rfl
  rw [hre, hre, him, him, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Entrywise identity `stageBLinearReal H lam x k = -2 * Re((C(x)ᴴ *ᵥ r) k)`. -/
theorem stageBLinearReal_eq_neg_two_re_conjTranspose_mulVec {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ) (k : Fin (2 * n - 1)) :
    stageBLinearReal H lam x k =
      (-2 : ℝ) * (((constraintMatrix x)ᴴ *ᵥ targetResidual H lam x) k).re := by
  rw [stageBLinearReal_apply, Fintype.sum_sum_type, Matrix.mulVec, dotProduct, Complex.re_sum,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hre : stageBRealMat x (Sum.inl i) k = (constraintMatrix x i k).re := rfl
  have him : stageBRealMat x (Sum.inr i) k = (constraintMatrix x i k).im := rfl
  have hrre : stageBRealRhs H lam x (Sum.inl i) = (targetResidual H lam x i).re := rfl
  have hrim : stageBRealRhs H lam x (Sum.inr i) = (targetResidual H lam x i).im := rfl
  rw [hre, him, hrre, hrim, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Exact quadratic-plus-linear decomposition of `stageBObj H lam x z`. -/
theorem stageBObj_eq_quad_add_linear {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (z : Fin (2 * n - 1) → ℝ) :
    stageBObj H lam x z =
      z ⬝ᵥ (stageBHessianReal x *ᵥ z) + stageBLinearReal H lam x ⬝ᵥ z +
        ‖WithLp.toLp 2 (targetResidual H lam x)‖ ^ 2 := by
  rw [stageBObj_eq_real_norm_sq]
  let u : Fin n ⊕ Fin n → ℝ := stageBRealMat x *ᵥ z
  let w : Fin n ⊕ Fin n → ℝ := stageBRealRhs H lam x
  have hnorm_sq : ‖WithLp.toLp 2 (u - w)‖ ^ 2 =
      u ⬝ᵥ u + (-2 : ℝ) * (u ⬝ᵥ w) + w ⬝ᵥ w := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hdot : (∑ p : Fin n ⊕ Fin n, ((WithLp.toLp 2 (u - w)).ofLp p) ^ 2) =
        (u - w) ⬝ᵥ (u - w) := by
      simp [dotProduct, sq]
    rw [hdot, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w u]
    ring
  have huu : u ⬝ᵥ u = z ⬝ᵥ (stageBHessianReal x *ᵥ z) := by
    dsimp [u]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      dotProduct_comm, stageBHessianReal_def]
  have huw : (-2 : ℝ) * (u ⬝ᵥ w) = stageBLinearReal H lam x ⬝ᵥ z := by
    dsimp [u, w]
    rw [dotProduct_comm (stageBRealMat x *ᵥ z), Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, stageBLinearReal_def, smul_dotProduct, smul_eq_mul]
  have hww : w ⬝ᵥ w = ‖WithLp.toLp 2 (targetResidual H lam x)‖ ^ 2 := by
    have h0 := stageBObj_eq_real_norm_sq H lam x 0
    rw [stageBObj_zero, Matrix.mulVec_zero, zero_sub, EuclideanSpace.real_norm_sq_eq] at h0
    simpa [w, dotProduct, sq] using h0.symm
  change ‖WithLp.toLp 2 (u - w)‖ ^ 2 = _
  rw [hnorm_sq, huu, huw, hww]

/-- The real Stage B Gram Hessian `stageBHessianReal x` is positive semidefinite for every
`x : Fin n → ℂ`. -/
theorem posSemidef_stageBHessianReal {n : ℕ} (x : Fin n → ℂ) :
    (stageBHessianReal x).PosSemidef := by
  rw [stageBHessianReal_def, ← Matrix.conjTranspose_eq_transpose_of_trivial (stageBRealMat x)]
  exact Matrix.posSemidef_conjTranspose_mul_self (stageBRealMat x)

/-- For a real vector `x : Fin n → ℝ`, `stageBHessianReal (Complex.ofReal ∘ x)` reduces to
`(Matrix.hankelActionMatrix x)ᵀ * Matrix.hankelActionMatrix x`. -/
theorem stageBHessianReal_eq_transpose_mul_of_real {n : ℕ} (x : Fin n → ℝ) :
    stageBHessianReal (Complex.ofReal ∘ x) =
      (Matrix.hankelActionMatrix x)ᵀ * Matrix.hankelActionMatrix x := by
  ext j k
  rw [stageBHessianReal_apply, Fintype.sum_sum_type, Matrix.mul_apply]
  have hmap : constraintMatrix (Complex.ofReal ∘ x) =
      (Matrix.hankelActionMatrix x).map Complex.ofReal := by
    rw [constraintMatrix_def, ← Complex.coe_algebraMap,
      ← Matrix.hankelActionMatrix_map (algebraMap ℝ ℂ) x]
  have hinl (i : Fin n) (m : Fin (2 * n - 1)) :
      stageBRealMat (Complex.ofReal ∘ x) (Sum.inl i) m = Matrix.hankelActionMatrix x i m := by
    change (constraintMatrix (Complex.ofReal ∘ x) i m).re = _
    rw [hmap, Matrix.map_apply, Complex.ofReal_re]
  have hinr (i : Fin n) (m : Fin (2 * n - 1)) :
      stageBRealMat (Complex.ofReal ∘ x) (Sum.inr i) m = 0 := by
    change (constraintMatrix (Complex.ofReal ∘ x) i m).im = _
    rw [hmap, Matrix.map_apply, Complex.ofReal_im]
  simp [hinl, hinr]

/-- Quadratic form identity `d ⬝ᵥ (stageBHessianReal x *ᵥ d) = ‖C(x) d‖₂²` for all
`d : Fin (2 * n - 1) → ℝ`. -/
theorem dotProduct_stageBHessianReal_eq_norm_sq {n : ℕ} (x : Fin n → ℂ)
    (d : Fin (2 * n - 1) → ℝ) :
    d ⬝ᵥ (stageBHessianReal x *ᵥ d) =
      ‖WithLp.toLp 2 (constraintMatrix x *ᵥ (Complex.ofReal ∘ d))‖ ^ 2 := by
  have h0 := stageBObj_eq_quad_add_linear (0 : Matrix (Fin n) (Fin n) ℝ) 0 x d
  have hr0 : targetResidual (0 : Matrix (Fin n) (Fin n) ℝ) 0 x = 0 := by
    ext i
    simp
  have hrhs0 : stageBRealRhs (0 : Matrix (Fin n) (Fin n) ℝ) 0 x = 0 := by
    ext p
    rcases p with i | i <;> simp
  have hlin0 : stageBLinearReal (0 : Matrix (Fin n) (Fin n) ℝ) 0 x = 0 := by
    rw [stageBLinearReal_def, hrhs0, Matrix.mulVec_zero, smul_zero]
  rw [stageBObj_def, hr0, sub_zero, hlin0, zero_dotProduct, add_zero] at h0
  simpa using h0.symm

/-- Polyhedral inequality matrix for Stage A, stacking `stageBRealMat x` (for `C_real z ≤ r_real`),
`-stageBRealMat x` (for `-C_real z ≤ -r_real`), and `-S` (for `-S z ≤ vec(H)`). -/
def stageAIneqMat {n : ℕ} (x : Fin n → ℂ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) ⊕ Fin (n * n)) (Fin (2 * n - 1)) ℝ :=
  Matrix.of (Sum.elim (stageBRealMat x)
    (Sum.elim (-(stageBRealMat x)) (-(Matrix.hankelStructureMatrix n ℝ))))

/-- Definitional formula for `stageAIneqMat`. -/
theorem stageAIneqMat_def {n : ℕ} (x : Fin n → ℂ) :
    stageAIneqMat x =
      Matrix.of (Sum.elim (stageBRealMat x)
        (Sum.elim (-(stageBRealMat x)) (-(Matrix.hankelStructureMatrix n ℝ)))) := rfl

/-- Entrywise evaluation of `stageAIneqMat` on the upper equality block `Sum.inl p`. -/
@[simp, grind =]
theorem stageAIneqMat_apply_inl {n : ℕ} (x : Fin n → ℂ) (p : Fin n ⊕ Fin n)
    (k : Fin (2 * n - 1)) :
    stageAIneqMat x (Sum.inl p) k = stageBRealMat x p k := rfl

/-- Entrywise evaluation of `stageAIneqMat` on the lower equality block `Sum.inr (Sum.inl p)`. -/
@[simp, grind =]
theorem stageAIneqMat_apply_inr_inl {n : ℕ} (x : Fin n → ℂ) (p : Fin n ⊕ Fin n)
    (k : Fin (2 * n - 1)) :
    stageAIneqMat x (Sum.inr (Sum.inl p)) k = -stageBRealMat x p k := rfl

/-- Entrywise evaluation of `stageAIneqMat` on the nonnegativity block `Sum.inr (Sum.inr p)`. -/
@[simp, grind =]
theorem stageAIneqMat_apply_inr_inr {n : ℕ} (x : Fin n → ℂ) (p : Fin (n * n))
    (k : Fin (2 * n - 1)) :
    stageAIneqMat x (Sum.inr (Sum.inr p)) k = -Matrix.hankelStructureMatrix n ℝ p k := rfl

/-- Polyhedral inequality right-hand side vector for Stage A, stacking `stageBRealRhs H lam x`,
`-stageBRealRhs H lam x`, and `Matrix.vecFin H`. -/
def stageAIneqRhs {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ) :
    (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) ⊕ Fin (n * n) → ℝ :=
  Sum.elim (stageBRealRhs H lam x)
    (Sum.elim (-(stageBRealRhs H lam x)) (Matrix.vecFin H))

/-- Definitional formula for `stageAIneqRhs`. -/
theorem stageAIneqRhs_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) (x : Fin n → ℂ) :
    stageAIneqRhs H lam x =
      Sum.elim (stageBRealRhs H lam x)
        (Sum.elim (-(stageBRealRhs H lam x)) (Matrix.vecFin H)) := rfl

/-- Entrywise evaluation of `stageAIneqRhs` on the upper equality block `Sum.inl p`. -/
@[simp, grind =]
theorem stageAIneqRhs_apply_inl {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (p : Fin n ⊕ Fin n) :
    stageAIneqRhs H lam x (Sum.inl p) = stageBRealRhs H lam x p := rfl

/-- Entrywise evaluation of `stageAIneqRhs` on the lower equality block `Sum.inr (Sum.inl p)`. -/
@[simp, grind =]
theorem stageAIneqRhs_apply_inr_inl {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (p : Fin n ⊕ Fin n) :
    stageAIneqRhs H lam x (Sum.inr (Sum.inl p)) = -stageBRealRhs H lam x p := rfl

/-- Entrywise evaluation of `stageAIneqRhs` on the nonnegativity block `Sum.inr (Sum.inr p)`. -/
@[simp, grind =]
theorem stageAIneqRhs_apply_inr_inr {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (p : Fin (n * n)) :
    stageAIneqRhs H lam x (Sum.inr (Sum.inr p)) =
      H (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1 := rfl

private lemma stageBRealMat_mulVec_eq_iff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (z : Fin (2 * n - 1) → ℝ) :
    stageBRealMat x *ᵥ z = stageBRealRhs H lam x ↔
      constraintMatrix x *ᵥ (Complex.ofReal ∘ z) = targetResidual H lam x := by
  rw [funext_iff, Sum.forall, funext_iff]
  refine ⟨fun ⟨hre, him⟩ i ↦ Complex.ext ?_ ?_, fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · simpa [stageBRealMat_mulVec_inl] using hre i
  · simpa [stageBRealMat_mulVec_inr] using him i
  · rw [stageBRealMat_mulVec_inl, h i]; rfl
  · rw [stageBRealMat_mulVec_inr, h i]; rfl

private lemma forall_sum_sum {α β γ : Type*} {P : α ⊕ β ⊕ γ → Prop} :
    (∀ q, P q) ↔
      (∀ a, P (Sum.inl a)) ∧ (∀ b, P (Sum.inr (Sum.inl b))) ∧ (∀ c, P (Sum.inr (Sum.inr c))) :=
  ⟨fun h ↦ ⟨fun a ↦ h _, fun b ↦ h _, fun c ↦ h _⟩,
    fun ⟨ha, hb, hc⟩ q ↦ by rcases q with a | b | c; exacts [ha a, hb b, hc c]⟩

/-- Stage A feasibility `IsStageAFeasible H lam x z` is equivalent to standard polyhedral QP
feasibility `Optimization.IsQPFeasible (stageAIneqMat x) (stageAIneqRhs H lam x) z`. -/
theorem isStageAFeasible_iff_isQPFeasible {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (z : Fin (2 * n - 1) → ℝ) :
    IsStageAFeasible H lam x z ↔
      Optimization.IsQPFeasible (stageAIneqMat x) (stageAIneqRhs H lam x) z := by
  rw [isStageAFeasible_iff, Optimization.isQPFeasible_iff, forall_sum_sum,
    ← stageBRealMat_mulVec_eq_iff]
  have htop : (∀ p : Fin n ⊕ Fin n,
      (stageAIneqMat x *ᵥ z) (Sum.inl p) ≤ stageAIneqRhs H lam x (Sum.inl p)) ↔
      ∀ p : Fin n ⊕ Fin n, (stageBRealMat x *ᵥ z) p ≤ stageBRealRhs H lam x p := Iff.rfl
  have hmid : (∀ p : Fin n ⊕ Fin n,
      (stageAIneqMat x *ᵥ z) (Sum.inr (Sum.inl p)) ≤
        stageAIneqRhs H lam x (Sum.inr (Sum.inl p))) ↔
      ∀ p : Fin n ⊕ Fin n, stageBRealRhs H lam x p ≤ (stageBRealMat x *ᵥ z) p := by
    refine forall_congr' fun p ↦ ?_
    have hmul : (stageAIneqMat x *ᵥ z) (Sum.inr (Sum.inl p)) = -((stageBRealMat x *ᵥ z) p) := by
      change (-(stageBRealMat x) *ᵥ z) p = _
      rw [Matrix.neg_mulVec, Pi.neg_apply]
    rw [hmul, stageAIneqRhs_apply_inr_inl, neg_le_neg_iff]
  have hbot : (∀ p : Fin (n * n),
      (stageAIneqMat x *ᵥ z) (Sum.inr (Sum.inr p)) ≤
        stageAIneqRhs H lam x (Sum.inr (Sum.inr p))) ↔
      -(Matrix.vecFin H) ≤ Matrix.hankelStructureMatrix n ℝ *ᵥ z := by
    rw [Pi.le_def]
    refine forall_congr' fun p ↦ ?_
    have hmul : (stageAIneqMat x *ᵥ z) (Sum.inr (Sum.inr p)) =
        -((Matrix.hankelStructureMatrix n ℝ *ᵥ z) p) := by
      change (-(Matrix.hankelStructureMatrix n ℝ) *ᵥ z) p = _
      rw [Matrix.neg_mulVec, Pi.neg_apply]
    have hrhs : stageAIneqRhs H lam x (Sum.inr (Sum.inr p)) = Matrix.vecFin H p := rfl
    rw [hmul, hrhs, Pi.neg_apply, neg_le]
  rw [htop, hmid, hbot, funext_iff]
  exact ⟨fun ⟨heq, hineq⟩ ↦ ⟨fun p ↦ (heq p).le, fun p ↦ (heq p).ge, hineq⟩,
    fun ⟨hle, hge, hineq⟩ ↦ ⟨fun p ↦ le_antisymm (hle p) (hge p), hineq⟩⟩

/-- Global Stage A optimality `IsStageAMinimizer H lam x zStar` is equivalent to standard QP
primal optimality `Optimization.IsQPPrimalOpt ((2 : ℝ) • ((Matrix.hankelStructureMatrix n ℝ)ᵀ *
Matrix.hankelStructureMatrix n ℝ)) 0 (stageAIneqMat x) (stageAIneqRhs H lam x) zStar`. -/
theorem isStageAMinimizer_iff_isQPPrimalOpt {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (zStar : Fin (2 * n - 1) → ℝ) :
    IsStageAMinimizer H lam x zStar ↔
      Optimization.IsQPPrimalOpt
        ((2 : ℝ) • ((Matrix.hankelStructureMatrix n ℝ)ᵀ * Matrix.hankelStructureMatrix n ℝ))
        0 (stageAIneqMat x) (stageAIneqRhs H lam x) zStar := by
  have hobj (z : Fin (2 * n - 1) → ℝ) :
      Optimization.qpObj
        ((2 : ℝ) • ((Matrix.hankelStructureMatrix n ℝ)ᵀ * Matrix.hankelStructureMatrix n ℝ))
        0 z = stageAObj n z := by
    rw [Optimization.qpObj_def, zero_dotProduct, zero_add, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, stageAObj_eq_dotProduct_gram]
    ring
  rw [isStageAMinimizer_iff, Optimization.isQPPrimalOpt_iff,
    isStageAFeasible_iff_isQPFeasible H lam x zStar]
  refine and_congr_right fun _ ↦ forall_congr' fun z ↦ ?_
  rw [isStageAFeasible_iff_isQPFeasible H lam x z, hobj zStar, hobj z]

/-- Polyhedral inequality matrix `-(Matrix.hankelStructureMatrix n ℝ)` for Stage B. -/
def stageBIneqMat (n : ℕ) : Matrix (Fin (n * n)) (Fin (2 * n - 1)) ℝ :=
  -(Matrix.hankelStructureMatrix n ℝ)

/-- Definitional formula for `stageBIneqMat`. -/
theorem stageBIneqMat_def (n : ℕ) :
    stageBIneqMat n = -(Matrix.hankelStructureMatrix n ℝ) := rfl

/-- Entrywise evaluation of `stageBIneqMat`. -/
@[simp, grind =]
theorem stageBIneqMat_apply (n : ℕ) (p : Fin (n * n)) (k : Fin (2 * n - 1)) :
    stageBIneqMat n p k = -Matrix.hankelStructureMatrix n ℝ p k := rfl

/-- Polyhedral inequality right-hand side vector `Matrix.vecFin H` for Stage B. -/
def stageBIneqRhs {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Fin (n * n) → ℝ :=
  Matrix.vecFin H

/-- Definitional formula for `stageBIneqRhs`. -/
theorem stageBIneqRhs_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    stageBIneqRhs H = Matrix.vecFin H := rfl

/-- Entrywise evaluation of `stageBIneqRhs`. -/
@[simp, grind =]
theorem stageBIneqRhs_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (p : Fin (n * n)) :
    stageBIneqRhs H p = H (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1 := rfl

/-- Stage B feasibility `IsStageBFeasible H z` is equivalent to standard polyhedral QP
feasibility `Optimization.IsQPFeasible (stageBIneqMat n) (stageBIneqRhs H) z`. -/
theorem isStageBFeasible_iff_isQPFeasible {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin (2 * n - 1) → ℝ) :
    IsStageBFeasible H z ↔ Optimization.IsQPFeasible (stageBIneqMat n) (stageBIneqRhs H) z := by
  rw [isStageBFeasible_iff, Optimization.isQPFeasible_iff, Pi.le_def]
  refine forall_congr' fun p ↦ ?_
  rw [stageBIneqMat_def, stageBIneqRhs_def, Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply, neg_le]

/-- Global Stage B optimality `IsStageBMinimizer H lam x zTilde` is equivalent to standard QP
primal optimality `Optimization.IsQPPrimalOpt ((2 : ℝ) • stageBHessianReal x)
(stageBLinearReal H lam x) (stageBIneqMat n) (stageBIneqRhs H) zTilde`. -/
theorem isStageBMinimizer_iff_isQPPrimalOpt {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ)
    (x : Fin n → ℂ) (zTilde : Fin (2 * n - 1) → ℝ) :
    IsStageBMinimizer H lam x zTilde ↔
      Optimization.IsQPPrimalOpt ((2 : ℝ) • stageBHessianReal x)
        (stageBLinearReal H lam x) (stageBIneqMat n) (stageBIneqRhs H) zTilde := by
  have hobj (z : Fin (2 * n - 1) → ℝ) :
      stageBObj H lam x z =
        Optimization.qpObj ((2 : ℝ) • stageBHessianReal x) (stageBLinearReal H lam x) z +
          ‖WithLp.toLp 2 (targetResidual H lam x)‖ ^ 2 := by
    rw [stageBObj_eq_quad_add_linear, Optimization.qpObj_def, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [isStageBMinimizer_iff, Optimization.isQPPrimalOpt_iff,
    isStageBFeasible_iff_isQPFeasible H zTilde]
  refine and_congr_right fun _ ↦ forall_congr' fun z ↦ ?_
  rw [isStageBFeasible_iff_isQPFeasible H z, hobj zTilde, hobj z, add_le_add_iff_right]

end RealQuadraticAndQPBridges

end Papers.arxiv_2512_04812
