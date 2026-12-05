module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangan Li, Yashar Mehmani, "Preconditioning
   and Reduced-Order Modeling of Navier-Stokes Equations in Complex Porous Microstructures",
   arXiv:2510.22077, https://arxiv.org/abs/2510.22077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Aggregation
public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockSplitting
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Domain-Decomposition Permutation, Column-Sum Velocity Closure, and Interface Reduction

Formalizes the first two stages of the global preconditioner `M_G` from `arXiv:2510.22077`:
orthogonal domain-decomposition permutation (`W`), the linear column-sum velocity-closure
operator (`\mathcal{C}`) decoupling contact-interface face unknowns (`f`) and primary grids
(`p_1, ..., p_n`), and the interface pressure reduction matrix (`Q`) forming the reduced system
`A_M = Qᵀ \bar{A} Q`.

## Main declarations

- **Permutation**: `permMatrixOfEquiv`, `permMatrixOfEquiv_mul_transpose`,
  `permMatrixOfEquiv_transpose_mul`, `permMatrixOfEquiv_mulVec_eq_iff`.
- **Column-sum closure & decoupling**: `csum`, `csum_eq_mulVec_one`, `reduceStep1PC`,
  `reduceStep1Full`, `reduceStep1Full_mulVec_eq_iff`, `primaryLocalBlock`, `primaryBlockLump`,
  `isUnit_primaryBlockLump_iff`, `primaryBlockLump_inv`, `reduceStep2PC`, `colSumClosureOp`
  (bundled `LinearMap`), `colSumClosureOp_idempotent`, `colSumClosureOp_mulVec_const_pc`.
- **Interface pressure reduction**: `interfaceAggMap`, `isAggregatePartition_interfaceAggMap`,
  `interfaceReductionQ0`, `reductionQ`, `reductionQFull`, `reductionQ_mulVec_inr`,
  `reductionQ_transpose_mulVec_inr`, `reducedMatrix`, `reducedMatrix_eq_fromBlocks`,
  `reducedMatrix_toBlocks₁₁`, `reductionQFull_transpose_mul_colSumClosureOp_mul`.

## Source correspondence

- `3_MultiPrecon.tex`:
  - `\label{eq:permute}`, `\label{eq:permute_act}`, `\label{eq:permute_blk}`: `permMatrixOfEquiv`,
    `permMatrixOfEquiv_mul_transpose`, `permMatrixOfEquiv_mulVec_eq_iff`.
  - `\label{eq:reduce_1}`, `\label{eq:Atilde}`, `\label{eq:xf}`: `csum`, `reduceStep1PC`,
    `reduceStep1Full`, `reduceStep1Full_mulVec_eq_iff`.
  - `\label{eq:reduce_2}`, `\label{eq:Abar}`: `primaryLocalBlock`, `primaryBlockLump`,
    `reduceStep2PC`, `colSumClosureOp`, `colSumClosureOp_idempotent`,
    `colSumClosureOp_mulVec_const_pc`.
  - `\label{eq:reduce_3}`, `\label{eq:reduced_defs}`, `\label{eq:reduced_sys}`,
    `\label{eq:reduced_blk}`: `interfaceReductionQ0`, `reductionQ`, `reductionQFull`,
    `reducedMatrix`, `reductionQ_mulVec_inr`, `reductionQ_transpose_mulVec_inr`.

-/

public section

namespace Papers.arxiv_2510_22077

open Matrix

/-! ### 1. Orthogonal Permutation Matrix `W` -/

section PermutationDefs

variable {Fine Perm R : Type*} [DecidableEq Perm] [Zero R] [One R]

/-- Permutation matrix `W` associated with an index equivalence `e : Fine ≃ Perm`,
with entries `W i j = 1` if `e i = j` and `0` otherwise. -/
def permMatrixOfEquiv (e : Fine ≃ Perm) : Matrix Fine Perm R :=
  Matrix.of fun i j ↦ if e i = j then 1 else 0

/-- Definitional expansion of `permMatrixOfEquiv`. -/
theorem permMatrixOfEquiv_def (e : Fine ≃ Perm) :
    (permMatrixOfEquiv e : Matrix Fine Perm R) =
      Matrix.of fun i j ↦ if e i = j then 1 else 0 := by rfl

@[simp] theorem permMatrixOfEquiv_apply (e : Fine ≃ Perm) (i : Fine) (j : Perm) :
    (permMatrixOfEquiv e : Matrix Fine Perm R) i j = if e i = j then 1 else 0 := by rfl

end PermutationDefs

section PermutationProps

variable {Fine Perm R : Type*} [Semiring R]

/-- Unitarity / orthogonality of the permutation matrix: `W * Wᵀ = 1`. -/
theorem permMatrixOfEquiv_mul_transpose [DecidableEq Fine] [Fintype Perm] [DecidableEq Perm]
    (e : Fine ≃ Perm) :
    (permMatrixOfEquiv e : Matrix Fine Perm R) *
      (permMatrixOfEquiv e : Matrix Fine Perm R)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, permMatrixOfEquiv_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e i)]
  · simp [e.injective.eq_iff, eq_comm]
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Unitarity / orthogonality of the permutation matrix: `Wᵀ * W = 1`. -/
theorem permMatrixOfEquiv_transpose_mul [Fintype Fine] [DecidableEq Perm]
    (e : Fine ≃ Perm) :
    (permMatrixOfEquiv e : Matrix Fine Perm R)ᵀ *
      (permMatrixOfEquiv e : Matrix Fine Perm R) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, permMatrixOfEquiv_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm i)]
  · simp [e.apply_symm_apply]
  · intro k _ hk
    have hne : e k ≠ i := fun h ↦ hk (by simpa using congr_arg e.symm h)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Equivalence of the original system `Â x̂ = b̂` and the permuted system
`(Wᵀ Â W)(Wᵀ x̂) = Wᵀ b̂`. -/
theorem permMatrixOfEquiv_mulVec_eq_iff [Fintype Fine] [Fintype Perm] [DecidableEq Perm]
    (e : Fine ≃ Perm) (A_hat : Matrix Fine Fine R) (x_hat b_hat : Fine → R) :
    let W : Matrix Fine Perm R := permMatrixOfEquiv e
    (Wᵀ * A_hat * W) *ᵥ (Wᵀ *ᵥ x_hat) = Wᵀ *ᵥ b_hat ↔ A_hat *ᵥ x_hat = b_hat := by
  classical
  intro W
  have hWWt : W * Wᵀ = 1 := permMatrixOfEquiv_mul_transpose e
  have hmul : (Wᵀ * A_hat * W) *ᵥ (Wᵀ *ᵥ x_hat) = Wᵀ *ᵥ (A_hat *ᵥ x_hat) := by
    calc (Wᵀ * A_hat * W) *ᵥ (Wᵀ *ᵥ x_hat)
        = (Wᵀ * A_hat * (W * Wᵀ)) *ᵥ x_hat := by
          rw [mulVec_mulVec]; simp only [Matrix.mul_assoc]
      _ = Wᵀ *ᵥ (A_hat *ᵥ x_hat) := by
          rw [hWWt, Matrix.mul_one, ← mulVec_mulVec]
  rw [hmul]
  constructor
  · intro h
    have h' := congr_arg W.mulVec h
    rw [mulVec_mulVec (A_hat *ᵥ x_hat) W Wᵀ, mulVec_mulVec b_hat W Wᵀ,
      hWWt, one_mulVec, one_mulVec] at h'
    exact h'
  · intro h; rw [h]

end PermutationProps

/-! ### 2. Column-Sum Closure Operator `C(·)` and Reduction Steps 1–2 -/

section ColumnSum

variable {m n R : Type*} [Fintype n]

/-- Column-sum operator `csum(M)` summing all columns of `M` into a single column vector
`(csum M) i = ∑ j, M i j`. -/
def csum [AddCommMonoid R] (M : Matrix m n R) : m → R :=
  fun i ↦ ∑ j : n, M i j

/-- Definitional expansion of `csum`. -/
theorem csum_def [AddCommMonoid R] (M : Matrix m n R) :
    csum M = fun i ↦ ∑ j : n, M i j := by rfl

@[simp] theorem csum_apply [AddCommMonoid R] (M : Matrix m n R) (i : m) :
    csum M i = ∑ j : n, M i j := by rfl

@[simp] theorem csum_zero [AddCommMonoid R] : csum (0 : Matrix m n R) = 0 := by
  ext i; simp [csum_apply]

@[simp] theorem csum_add [AddCommMonoid R] (M N : Matrix m n R) :
    csum (M + N) = csum M + csum N := by
  ext i; simp [csum_apply, Finset.sum_add_distrib]

@[simp] theorem csum_smul [Semiring R] (c : R) (M : Matrix m n R) :
    csum (c • M) = c • csum M := by
  ext i; simp [csum_apply, Finset.mul_sum]

/-- `csum M` equals the action of `M` on the all-ones vector. -/
theorem csum_eq_mulVec_one [Semiring R] (M : Matrix m n R) :
    csum M = M *ᵥ (fun _ ↦ (1 : R)) := by
  ext i; simp [csum_apply, mulVec, dotProduct]

end ColumnSum

section Step1Reduction

variable {I_p I_c FIdx R : Type*}
  {U_p : I_p → Type*} {U_c : I_c → Type*}

/-- Step-1 `(p, c)` reduced matrix `\tilde{A}` obtained by lumping column-sums of `A^p_f` and
`A^c_f` onto the main diagonals of `A^p_p` and `A^c_c`. -/
def reduceStep1PC [DecidableEq I_p] [∀ i, DecidableEq (U_p i)]
    [DecidableEq I_c] [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [AddCommMonoid R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    Matrix ((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j))
      ((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) R :=
  Matrix.fromBlocks
    (A.toBlocks₁₁.toBlocks₁₁ + Matrix.diagonal (csum (A.toBlocks₁₂.submatrix Sum.inl id)))
    A.toBlocks₁₁.toBlocks₁₂
    A.toBlocks₁₁.toBlocks₂₁
    (A.toBlocks₁₁.toBlocks₂₂ + Matrix.diagonal (csum (A.toBlocks₁₂.submatrix Sum.inr id)))

/-- Definitional expansion of `reduceStep1PC`. -/
theorem reduceStep1PC_def [DecidableEq I_p] [∀ i, DecidableEq (U_p i)]
    [DecidableEq I_c] [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [AddCommMonoid R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    reduceStep1PC A =
      Matrix.fromBlocks
        (A.toBlocks₁₁.toBlocks₁₁ + Matrix.diagonal (csum (A.toBlocks₁₂.submatrix Sum.inl id)))
        A.toBlocks₁₁.toBlocks₁₂
        A.toBlocks₁₁.toBlocks₂₁
        (A.toBlocks₁₁.toBlocks₂₂ + Matrix.diagonal (csum (A.toBlocks₁₂.submatrix Sum.inr id))) := by
  rfl

@[simp] theorem reduceStep1PC_toBlocks₁₁ [DecidableEq I_p] [∀ i, DecidableEq (U_p i)]
    [DecidableEq I_c] [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [AddCommMonoid R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    (reduceStep1PC A).toBlocks₁₁ =
      A.toBlocks₁₁.toBlocks₁₁ + Matrix.diagonal (csum (A.toBlocks₁₂.submatrix Sum.inl id)) := by rfl

@[simp] theorem reduceStep1PC_toBlocks₁₂ [DecidableEq I_p] [∀ i, DecidableEq (U_p i)]
    [DecidableEq I_c] [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [AddCommMonoid R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    (reduceStep1PC A).toBlocks₁₂ = A.toBlocks₁₁.toBlocks₁₂ := by rfl

@[simp] theorem reduceStep1PC_toBlocks₂₁ [DecidableEq I_p] [∀ i, DecidableEq (U_p i)]
    [DecidableEq I_c] [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [AddCommMonoid R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    (reduceStep1PC A).toBlocks₂₁ = A.toBlocks₁₁.toBlocks₂₁ := by rfl

@[simp] theorem reduceStep1PC_toBlocks₂₂ [DecidableEq I_p] [∀ i, DecidableEq (U_p i)]
    [DecidableEq I_c] [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [AddCommMonoid R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    (reduceStep1PC A).toBlocks₂₂ =
      A.toBlocks₁₁.toBlocks₂₂ + Matrix.diagonal (csum (A.toBlocks₁₂.submatrix Sum.inr id)) := by rfl

/-- Full `3 × 3`-block Step-1 approximation decoupling interface face unknowns `f` from `(p, c)`. -/
def reduceStep1Full [DecidableEq I_p] [∀ i, DecidableEq (U_p i)]
    [DecidableEq I_c] [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [AddCommMonoid R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R :=
  Matrix.fromBlocks (reduceStep1PC A) 0 A.toBlocks₂₁ A.toBlocks₂₂

/-- Definitional expansion of `reduceStep1Full`. -/
theorem reduceStep1Full_def [DecidableEq I_p] [∀ i, DecidableEq (U_p i)]
    [DecidableEq I_c] [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [AddCommMonoid R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    reduceStep1Full A = Matrix.fromBlocks (reduceStep1PC A) 0 A.toBlocks₂₁ A.toBlocks₂₂ := by rfl

/-- **Exact decoupling & back-substitution equivalence for Step 1**: when `A^f_f` is invertible,
solving the Step-1 approximate system is equivalent to solving `\tilde{A} \tilde{x} = \tilde{b}`
for `(x^p, x^c)` followed by back-substitution
`x^f = (A^f_f)⁻¹ (b^f - [A^f_p, A^f_c] \tilde{x})`. -/
theorem reduceStep1Full_mulVec_eq_iff [Fintype I_p] [DecidableEq I_p]
    [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)]
    [Fintype I_c] [DecidableEq I_c] [∀ j, Fintype (U_c j)] [∀ j, DecidableEq (U_c j)]
    [Fintype FIdx] [DecidableEq FIdx] [CommRing R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    (hAff : IsUnit A.toBlocks₂₂)
    (x_pc b_pc : (Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j) → R)
    (x_f b_f : FIdx → R) :
    reduceStep1Full A *ᵥ Sum.elim x_pc x_f = Sum.elim b_pc b_f ↔
      reduceStep1PC A *ᵥ x_pc = b_pc ∧
        x_f = A.toBlocks₂₂⁻¹ *ᵥ (b_f - A.toBlocks₂₁ *ᵥ x_pc) := by
  have hdet : IsUnit A.toBlocks₂₂.det := (Matrix.isUnit_iff_isUnit_det _).mp hAff
  rw [reduceStep1Full_def, fromBlocks_mulVec, zero_mulVec, add_zero]
  constructor
  · intro h
    have h1 : reduceStep1PC A *ᵥ x_pc = b_pc := by
      ext k; simpa using congr_fun h (Sum.inl k)
    have h2 : A.toBlocks₂₁ *ᵥ x_pc + A.toBlocks₂₂ *ᵥ x_f = b_f := by
      ext k; simpa using congr_fun h (Sum.inr k)
    refine ⟨h1, ?_⟩
    have h2' : A.toBlocks₂₂ *ᵥ x_f = b_f - A.toBlocks₂₁ *ᵥ x_pc := eq_sub_of_add_eq' h2
    calc x_f = (A.toBlocks₂₂⁻¹ * A.toBlocks₂₂) *ᵥ x_f := by
          rw [Matrix.nonsing_inv_mul _ hdet, one_mulVec]
      _ = A.toBlocks₂₂⁻¹ *ᵥ (A.toBlocks₂₂ *ᵥ x_f) := by rw [mulVec_mulVec]
      _ = A.toBlocks₂₂⁻¹ *ᵥ (b_f - A.toBlocks₂₁ *ᵥ x_pc) := by rw [h2']
  · rintro ⟨h1, h2⟩
    ext k
    cases k with
    | inl i => simpa using congr_fun h1 i
    | inr j =>
      have hf : A.toBlocks₂₂ *ᵥ x_f = b_f - A.toBlocks₂₁ *ᵥ x_pc := by
        rw [h2, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
      simp [hf]

private lemma reduceStep1PC_add [DecidableEq I_p] [∀ i, DecidableEq (U_p i)]
    [DecidableEq I_c] [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [AddCommMonoid R]
    (A B : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    reduceStep1PC (A + B) = reduceStep1PC A + reduceStep1PC B := by
  ext (i | j) (k | l)
  · simp only [reduceStep1PC_def, Matrix.add_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.diagonal_apply, csum_apply, Matrix.submatrix_apply, id_eq, Matrix.toBlocks₁₁,
      Matrix.toBlocks₁₂, Matrix.of_apply]
    split_ifs
    · simp only [Finset.sum_add_distrib]; abel
    · simp
  · simp [reduceStep1PC_def, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂]
  · simp [reduceStep1PC_def, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁]
  · simp only [reduceStep1PC_def, Matrix.add_apply, Matrix.fromBlocks_apply₂₂,
      Matrix.diagonal_apply, csum_apply, Matrix.submatrix_apply, id_eq, Matrix.toBlocks₁₁,
      Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.of_apply]
    split_ifs
    · simp only [Finset.sum_add_distrib]; abel
    · simp

private lemma reduceStep1PC_smul [DecidableEq I_p] [∀ i, DecidableEq (U_p i)]
    [DecidableEq I_c] [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [Semiring R] (c : R)
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    reduceStep1PC (c • A) = c • reduceStep1PC A := by
  ext (i | j) (k | l)
  · simp only [reduceStep1PC_def, Matrix.smul_apply, Matrix.add_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.diagonal_apply, csum_apply, Matrix.submatrix_apply, id_eq, Matrix.toBlocks₁₁,
      Matrix.toBlocks₁₂, Matrix.of_apply, smul_eq_mul]
    split_ifs
    · simp only [Finset.mul_sum, mul_add]
    · simp
  · simp [reduceStep1PC_def, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂]
  · simp [reduceStep1PC_def, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁]
  · simp only [reduceStep1PC_def, Matrix.smul_apply, Matrix.add_apply, Matrix.fromBlocks_apply₂₂,
      Matrix.diagonal_apply, csum_apply, Matrix.submatrix_apply, id_eq, Matrix.toBlocks₁₁,
      Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.of_apply, smul_eq_mul]
    split_ifs
    · simp only [Finset.mul_sum, mul_add]
    · simp

end Step1Reduction

section Step2Reduction

variable {I_p R : Type*} {U_p : I_p → Type*}
  [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)]

/-- Step-2 local diagonal block on primary grid `i`:
`\bar{A}^{p_i}_{p_i} = \tilde{A}^{p_i}_{p_i} + diag(∑_{j ≠ i} csum(\tilde{A}^{p_i}_{p_j}))`. -/
def primaryLocalBlock [AddCommMonoid R]
    (B : Matrix (Σ i : I_p, U_p i) (Σ i : I_p, U_p i) R) (i : I_p) :
    Matrix (U_p i) (U_p i) R :=
  B.blockDiagExtract i +
    Matrix.diagonal fun k ↦
      ∑ j ∈ Finset.univ.erase i, ∑ l : U_p j, B ⟨i, k⟩ ⟨j, l⟩

/-- Definitional expansion of `primaryLocalBlock`. -/
theorem primaryLocalBlock_def [AddCommMonoid R]
    (B : Matrix (Σ i : I_p, U_p i) (Σ i : I_p, U_p i) R) (i : I_p) :
    primaryLocalBlock B i =
      B.blockDiagExtract i +
        Matrix.diagonal fun k ↦
          ∑ j ∈ Finset.univ.erase i, ∑ l : U_p j, B ⟨i, k⟩ ⟨j, l⟩ := by rfl

/-- Step-2 block-diagonal lumping `\bar{A}^p_p = blockDiag(\bar{A}^{p_i}_{p_i})`, decoupling all
primary grids from one another. -/
def primaryBlockLump [AddCommMonoid R]
    (B : Matrix (Σ i : I_p, U_p i) (Σ i : I_p, U_p i) R) :
    Matrix (Σ i : I_p, U_p i) (Σ i : I_p, U_p i) R :=
  Matrix.blockDiagonal' (primaryLocalBlock B)

/-- Definitional expansion of `primaryBlockLump`. -/
theorem primaryBlockLump_def [AddCommMonoid R]
    (B : Matrix (Σ i : I_p, U_p i) (Σ i : I_p, U_p i) R) :
    primaryBlockLump B = Matrix.blockDiagonal' (primaryLocalBlock B) := by rfl

/-- `primaryBlockLump B` has `primaryLocalBlock B i` as its `i`-th diagonal block. -/
@[simp] theorem primaryBlockLump_blockDiagExtract [AddCommMonoid R]
    (B : Matrix (Σ i : I_p, U_p i) (Σ i : I_p, U_p i) R) (i : I_p) :
    (primaryBlockLump B).blockDiagExtract i = primaryLocalBlock B i := by
  ext k l
  simp [primaryBlockLump_def, Matrix.blockDiagExtract_apply, Matrix.blockDiagonal'_apply]

/-- `primaryBlockLump B` equals its own block-diagonal part. -/
theorem primaryBlockLump_eq_blockDiagPart' [AddCommMonoid R]
    (B : Matrix (Σ i : I_p, U_p i) (Σ i : I_p, U_p i) R) :
    primaryBlockLump B = (primaryBlockLump B).blockDiagPart' := by
  rw [Matrix.blockDiagPart'_def, primaryBlockLump_def]
  congr 1; ext i k l
  simp [Matrix.blockDiagExtract_apply, Matrix.blockDiagonal'_apply]

/-- Invertibility of `\bar{A}^p_p` is equivalent to invertibility of every local primary-grid
block `\bar{A}^{p_i}_{p_i}`. -/
theorem isUnit_primaryBlockLump_iff [CommRing R]
    (B : Matrix (Σ i : I_p, U_p i) (Σ i : I_p, U_p i) R) :
    IsUnit (primaryBlockLump B) ↔ ∀ i : I_p, IsUnit (primaryLocalBlock B i) := by
  conv_lhs => rw [primaryBlockLump_eq_blockDiagPart']
  rw [Matrix.isUnit_blockDiagPart'_iff]
  simp only [primaryBlockLump_blockDiagExtract]

/-- The inverse of `\bar{A}^p_p` is the block-diagonal matrix of local inverses
`(\bar{A}^{p_i}_{p_i})⁻¹`. -/
theorem primaryBlockLump_inv [CommRing R]
    (B : Matrix (Σ i : I_p, U_p i) (Σ i : I_p, U_p i) R)
    (hloc : ∀ i : I_p, IsUnit (primaryLocalBlock B i)) :
    (primaryBlockLump B)⁻¹ = Matrix.blockDiagonal' (fun i ↦ (primaryLocalBlock B i)⁻¹) := by
  conv_lhs => rw [primaryBlockLump_eq_blockDiagPart']
  rw [Matrix.blockDiagPart'_inv]
  · simp only [primaryBlockLump_blockDiagExtract]
  · simpa only [primaryBlockLump_blockDiagExtract] using hloc

private lemma primaryBlockLump_add [AddCommMonoid R]
    (A B : Matrix (Σ i : I_p, U_p i) (Σ i : I_p, U_p i) R) :
    primaryBlockLump (A + B) = primaryBlockLump A + primaryBlockLump B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hij : i = j
  · subst hij
    simp only [primaryBlockLump_def, primaryLocalBlock_def, Matrix.blockDiagonal'_apply,
      ↓reduceDIte, cast_eq, Matrix.add_apply, Matrix.blockDiagExtract_apply, Matrix.diagonal_apply]
    split_ifs
    · simp only [Finset.sum_add_distrib]; abel
    · simp
  · simp [primaryBlockLump_def, Matrix.blockDiagonal'_apply, hij]

private lemma primaryBlockLump_smul [Semiring R] (c : R)
    (A : Matrix (Σ i : I_p, U_p i) (Σ i : I_p, U_p i) R) :
    primaryBlockLump (c • A) = c • primaryBlockLump A := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hij : i = j
  · subst hij
    simp only [primaryBlockLump_def, primaryLocalBlock_def, Matrix.blockDiagonal'_apply,
      ↓reduceDIte, cast_eq, Matrix.smul_apply, Matrix.add_apply, Matrix.blockDiagExtract_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    split_ifs
    · simp only [Finset.mul_sum, mul_add]
    · simp
  · simp [primaryBlockLump_def, Matrix.blockDiagonal'_apply, hij]

end Step2Reduction

section ColSumClosureLinear

variable {I_p I_c FIdx R : Type*}
  {U_p : I_p → Type*} {U_c : I_c → Type*}
  [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)]
  [DecidableEq I_c] [∀ j, DecidableEq (U_c j)] [Fintype FIdx]

/-- Step-2 `(p, c)` matrix `\bar{A} = [[\bar{A}^p_p, A^p_c], [A^c_p, \tilde{A}^c_c]]`. -/
def reduceStep2PC [AddCommMonoid R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    Matrix ((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j))
      ((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) R :=
  let Atilde := reduceStep1PC A
  Matrix.fromBlocks (primaryBlockLump Atilde.toBlocks₁₁) Atilde.toBlocks₁₂
    Atilde.toBlocks₂₁ Atilde.toBlocks₂₂

/-- Definitional expansion of `reduceStep2PC`. -/
theorem reduceStep2PC_def [AddCommMonoid R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    reduceStep2PC A =
      Matrix.fromBlocks (primaryBlockLump (reduceStep1PC A).toBlocks₁₁)
        (reduceStep1PC A).toBlocks₁₂ (reduceStep1PC A).toBlocks₂₁
        (reduceStep1PC A).toBlocks₂₂ := by rfl

private def colSumClosureRaw [AddCommMonoid R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R :=
  Matrix.fromBlocks (reduceStep2PC A) 0 A.toBlocks₂₁ A.toBlocks₂₂

/-- The **linear column-sum velocity-closure operator** `\mathcal{C}(\cdot)` encapsulating Steps 1
and 2 on the permuted `3 × 3` block matrix space. -/
def colSumClosureOp [CommSemiring R] :
    Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R →ₗ[R]
    Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R where
  toFun := colSumClosureRaw
  map_add' A B := by
    have hpc : reduceStep2PC (A + B) = reduceStep2PC A + reduceStep2PC B := by
      have h11 : (reduceStep1PC (A + B)).toBlocks₁₁ =
          (reduceStep1PC A).toBlocks₁₁ + (reduceStep1PC B).toBlocks₁₁ := by
        rw [reduceStep1PC_add]; rfl
      have h12 : (reduceStep1PC (A + B)).toBlocks₁₂ =
          (reduceStep1PC A).toBlocks₁₂ + (reduceStep1PC B).toBlocks₁₂ := by
        rw [reduceStep1PC_add]; rfl
      have h21 : (reduceStep1PC (A + B)).toBlocks₂₁ =
          (reduceStep1PC A).toBlocks₂₁ + (reduceStep1PC B).toBlocks₂₁ := by
        rw [reduceStep1PC_add]; rfl
      have h22 : (reduceStep1PC (A + B)).toBlocks₂₂ =
          (reduceStep1PC A).toBlocks₂₂ + (reduceStep1PC B).toBlocks₂₂ := by
        rw [reduceStep1PC_add]; rfl
      rw [reduceStep2PC_def, reduceStep2PC_def, reduceStep2PC_def, h11, h12, h21, h22,
        primaryBlockLump_add, fromBlocks_add]
    ext ((i | j) | f) ((k | l) | g) <;>
      simp [colSumClosureRaw, hpc, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
  map_smul' c A := by
    have hpc : reduceStep2PC (c • A) = c • reduceStep2PC A := by
      have h11 : (reduceStep1PC (c • A)).toBlocks₁₁ = c • (reduceStep1PC A).toBlocks₁₁ := by
        rw [reduceStep1PC_smul]; rfl
      have h12 : (reduceStep1PC (c • A)).toBlocks₁₂ = c • (reduceStep1PC A).toBlocks₁₂ := by
        rw [reduceStep1PC_smul]; rfl
      have h21 : (reduceStep1PC (c • A)).toBlocks₂₁ = c • (reduceStep1PC A).toBlocks₂₁ := by
        rw [reduceStep1PC_smul]; rfl
      have h22 : (reduceStep1PC (c • A)).toBlocks₂₂ = c • (reduceStep1PC A).toBlocks₂₂ := by
        rw [reduceStep1PC_smul]; rfl
      rw [reduceStep2PC_def, reduceStep2PC_def, h11, h12, h21, h22, primaryBlockLump_smul,
        fromBlocks_smul]
    ext ((i | j) | f) ((k | l) | g) <;>
      simp [colSumClosureRaw, hpc, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

/-- Definitional expansion of `colSumClosureOp`. -/
theorem colSumClosureOp_apply [CommSemiring R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    colSumClosureOp A = Matrix.fromBlocks (reduceStep2PC A) 0 A.toBlocks₂₁ A.toBlocks₂₂ := by rfl

/-- The column-sum closure operator `\mathcal{C}` is idempotent:
`\mathcal{C}(\mathcal{C}(A)) = \mathcal{C}(A)`. -/
theorem colSumClosureOp_idempotent [CommSemiring R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    colSumClosureOp (colSumClosureOp A) = colSumClosureOp A := by
  have h1 : reduceStep1PC (colSumClosureOp A) = reduceStep2PC A := by
    ext (i | j) (k | l) <;>
      simp [colSumClosureOp_apply, reduceStep1PC_def, reduceStep2PC_def]
  have h2 : primaryBlockLump (primaryBlockLump (reduceStep1PC A).toBlocks₁₁) =
      primaryBlockLump (reduceStep1PC A).toBlocks₁₁ := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases hij : i = j
    · subst hij
      have hzero : ∀ k' : U_p i, ∑ j' ∈ Finset.univ.erase i,
          ∑ l' : U_p j', primaryBlockLump (reduceStep1PC A).toBlocks₁₁ ⟨i, k'⟩ ⟨j', l'⟩ = 0 :=
        fun k' ↦ Finset.sum_eq_zero fun j' hj' ↦ Finset.sum_eq_zero fun l' _ ↦ by
          have hne : i ≠ j' := (Finset.mem_erase.mp hj').1.symm
          simp [primaryBlockLump_def, Matrix.blockDiagonal'_apply, hne]
      rw [primaryBlockLump_def, Matrix.blockDiagonal'_apply]
      simp only [↓reduceDIte, cast_eq]
      rw [primaryLocalBlock_def]
      simp only [Matrix.add_apply, primaryBlockLump_blockDiagExtract, hzero,
        Matrix.diagonal_zero, Matrix.zero_apply, add_zero]
      rw [primaryBlockLump_def, Matrix.blockDiagonal'_apply]
      simp only [↓reduceDIte, cast_eq]
    · simp [primaryBlockLump_def, Matrix.blockDiagonal'_apply, hij]
  conv_lhs => rw [colSumClosureOp_apply]
  conv_rhs => rw [colSumClosureOp_apply]
  have h21 : (colSumClosureOp A).toBlocks₂₁ = A.toBlocks₂₁ := by
    rw [colSumClosureOp_apply]; rfl
  have h22 : (colSumClosureOp A).toBlocks₂₂ = A.toBlocks₂₂ := by
    rw [colSumClosureOp_apply]; rfl
  rw [h21, h22]
  congr 1
  rw [reduceStep2PC_def, h1]
  conv_rhs => rw [reduceStep2PC_def]
  have hb11 : (reduceStep2PC A).toBlocks₁₁ = primaryBlockLump (reduceStep1PC A).toBlocks₁₁ := by
    rw [reduceStep2PC_def]; rfl
  have hb12 : (reduceStep2PC A).toBlocks₁₂ = (reduceStep1PC A).toBlocks₁₂ := by
    rw [reduceStep2PC_def]; rfl
  have hb21 : (reduceStep2PC A).toBlocks₂₁ = (reduceStep1PC A).toBlocks₂₁ := by
    rw [reduceStep2PC_def]; rfl
  have hb22 : (reduceStep2PC A).toBlocks₂₂ = (reduceStep1PC A).toBlocks₂₂ := by
    rw [reduceStep2PC_def]; rfl
  rw [hb11, hb12, hb21, hb22, h2]

/-- **Row-sum / constant-vector invariance on `(p, c)` rows**: `\mathcal{C}(A)` has the exact same
action on constant vectors `(c, c, c)` as `A` on every primary-grid and contact-interface row
(the algebraic counterpart of enforcing zero normal gradient on constant modes). -/
theorem colSumClosureOp_mulVec_const_pc [Fintype I_c] [∀ j, Fintype (U_c j)] [CommSemiring R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R)
    (c : R) (k : (Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) :
    (colSumClosureOp A *ᵥ fun _ ↦ c) (Sum.inl k) = (A *ᵥ fun _ ↦ c) (Sum.inl k) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type]
  cases k with
  | inl pk =>
    rcases pk with ⟨i, a⟩
    have hdiag : ∑ x : Σ i' : I_p, U_p i',
        primaryBlockLump (reduceStep1PC A).toBlocks₁₁ ⟨i, a⟩ x * c =
        ∑ x : Σ i' : I_p, U_p i', (reduceStep1PC A).toBlocks₁₁ ⟨i, a⟩ x * c := by
      simp only [Fintype.sum_sigma]
      rw [Finset.sum_eq_single i]
      · simp only [primaryBlockLump_def, primaryLocalBlock_def, Matrix.blockDiagonal'_apply,
          ↓reduceDIte, cast_eq, Matrix.add_apply, Matrix.blockDiagExtract_apply,
          Matrix.diagonal_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
        have hsplit : ∑ j : I_p, ∑ l : U_p j, (reduceStep1PC A).toBlocks₁₁ ⟨i, a⟩ ⟨j, l⟩ * c =
            (∑ l : U_p i, (reduceStep1PC A).toBlocks₁₁ ⟨i, a⟩ ⟨i, l⟩ * c) +
              ∑ j ∈ Finset.univ.erase i,
                ∑ l : U_p j, (reduceStep1PC A).toBlocks₁₁ ⟨i, a⟩ ⟨j, l⟩ * c :=
          (Finset.add_sum_erase Finset.univ
            (fun j : I_p ↦ ∑ l : U_p j, (reduceStep1PC A).toBlocks₁₁ ⟨i, a⟩ ⟨j, l⟩ * c)
            (Finset.mem_univ i)).symm
        rw [hsplit]
      · intro j _ hji
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [primaryBlockLump_def, Matrix.blockDiagonal'_apply, Ne.symm hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hstep1 : ∑ x : Σ i' : I_p, U_p i', (reduceStep1PC A).toBlocks₁₁ ⟨i, a⟩ x * c =
        (∑ x : Σ i' : I_p, U_p i', A (Sum.inl (Sum.inl ⟨i, a⟩)) (Sum.inl (Sum.inl x)) * c) +
          ∑ f : FIdx, A (Sum.inl (Sum.inl ⟨i, a⟩)) (Sum.inr f) * c := by
      simp only [reduceStep1PC_toBlocks₁₁, Matrix.add_apply, Matrix.diagonal_apply, add_mul,
        Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        csum_apply, Finset.sum_mul]
      rfl
    simp only [colSumClosureOp_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, reduceStep2PC_def]
    rw [hdiag, hstep1, add_assoc]
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply]
    abel
  | inr ck =>
    simp only [colSumClosureOp_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, reduceStep2PC_def,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, reduceStep1PC_toBlocks₂₁,
      reduceStep1PC_toBlocks₂₂, Matrix.add_apply, Matrix.diagonal_apply, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      csum_apply, Finset.sum_mul]
    simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
      Matrix.submatrix_apply, Matrix.of_apply, id_eq]
    abel

end ColSumClosureLinear

/-! ### 3. Interface Pressure Reduction Matrix `Q` and Reduced System `A_M` -/

section InterfaceReduction

variable {I_p I_c FIdx R : Type*}
  {U_p : I_p → Type*} {U_c : I_c → Type*}

/-- The aggregate partition grouping fine contact-interface pressure cells `Σ j : I_c, U_c j`
by their contact interface `j : I_c`. -/
def interfaceAggMap [∀ j, Fintype (U_c j)] : I_c → Finset (Σ j : I_c, U_c j) :=
  fun j ↦ Finset.univ.map ⟨fun k ↦ ⟨j, k⟩, fun _ _ h ↦ by cases h; rfl⟩

/-- Membership characterization for `interfaceAggMap`. -/
@[simp] theorem mem_interfaceAggMap [∀ j, Fintype (U_c j)]
    (j : I_c) (x : Σ j' : I_c, U_c j') :
    x ∈ interfaceAggMap j ↔ x.1 = j := by
  rcases x with ⟨j', k'⟩
  simp only [interfaceAggMap, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    exact (congr_arg Sigma.fst hk).symm
  · rintro rfl
    exact ⟨k', rfl⟩

/-- `interfaceAggMap` forms an aggregate partition of the contact-interface cells. -/
theorem isAggregatePartition_interfaceAggMap [∀ j, Fintype (U_c j)] :
    Matrix.IsAggregatePartition (interfaceAggMap (I_c := I_c) (U_c := U_c)) := by
  rw [Matrix.isAggregatePartition_iff]
  refine ⟨?_, fun ⟨j, k⟩ ↦ ⟨j, (mem_interfaceAggMap j ⟨j, k⟩).mpr rfl⟩⟩
  intro j₁ j₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact hne (((mem_interfaceAggMap j₁ x).mp hx₁).symm.trans ((mem_interfaceAggMap j₂ x).mp hx₂))

/-- Contact-interface aggregation matrix `Q^o = blockDiag(\mathbf{1}^{c_1}, ..., \mathbf{1}^{c_m})`
mapping one coarse pressure unknown per interface to constant values across each interface. -/
noncomputable def interfaceReductionQ0 [∀ j, Fintype (U_c j)] [Zero R] [One R] :
    Matrix (Σ j : I_c, U_c j) I_c R :=
  Matrix.aggProlongation (interfaceAggMap (I_c := I_c) (U_c := U_c))

/-- Definitional expansion of `interfaceReductionQ0`. -/
theorem interfaceReductionQ0_def [∀ j, Fintype (U_c j)] [Zero R] [One R] :
    (interfaceReductionQ0 : Matrix (Σ j : I_c, U_c j) I_c R) =
      Matrix.aggProlongation (interfaceAggMap (I_c := I_c) (U_c := U_c)) := by rfl

@[simp] theorem interfaceReductionQ0_apply [DecidableEq I_c] [∀ j, Fintype (U_c j)]
    [Zero R] [One R] (x : Σ j : I_c, U_c j) (j : I_c) :
    (interfaceReductionQ0 : Matrix (Σ j : I_c, U_c j) I_c R) x j =
      if x.1 = j then 1 else 0 := by
  classical
  simp [interfaceReductionQ0_def, Matrix.aggProlongation_apply]

/-- Interface pressure reduction matrix `Q = blockDiag(I, Q^o)` on the `(p, c)` subsystem. -/
noncomputable def reductionQ [DecidableEq I_p] [∀ i, DecidableEq (U_p i)]
    [∀ j, Fintype (U_c j)] [Zero R] [One R] :
    Matrix ((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j))
      ((Σ i : I_p, U_p i) ⊕ I_c) R :=
  Matrix.fromBlocks 1 0 0 (interfaceReductionQ0 (I_c := I_c) (U_c := U_c))

/-- Definitional expansion of `reductionQ`. -/
theorem reductionQ_def [DecidableEq I_p] [∀ i, DecidableEq (U_p i)]
    [∀ j, Fintype (U_c j)] [Zero R] [One R] :
    (reductionQ : Matrix ((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j))
      ((Σ i : I_p, U_p i) ⊕ I_c) R) =
      Matrix.fromBlocks 1 0 0 (interfaceReductionQ0 (I_c := I_c) (U_c := U_c)) := by rfl

/-- Zero-padded reduction matrix `Q_full = [Q; 0]` embedding `(p, c)` into the full `(p, c, f)`
permuted fine-grid index space. -/
noncomputable def reductionQFull [DecidableEq I_p] [∀ i, DecidableEq (U_p i)]
    [∀ j, Fintype (U_c j)] [Zero R] [One R] :
    Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      ((Σ i : I_p, U_p i) ⊕ I_c) R :=
  Matrix.fromRows (reductionQ (I_p := I_p) (I_c := I_c) (U_p := U_p) (U_c := U_c)) 0

/-- Definitional expansion of `reductionQFull`. -/
theorem reductionQFull_def [DecidableEq I_p] [∀ i, DecidableEq (U_p i)]
    [∀ j, Fintype (U_c j)] [Zero R] [One R] :
    (reductionQFull (FIdx := FIdx) :
      Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
        ((Σ i : I_p, U_p i) ⊕ I_c) R) =
      Matrix.fromRows (reductionQ (I_p := I_p) (I_c := I_c) (U_p := U_p) (U_c := U_c)) 0 := by rfl

/-- **Constant-pressure closure on each contact interface**: applying `Q` assigns the coarse
interface pressure `x^o j` uniformly to every fine cell `k ∈ U_c j` on contact interface `j`. -/
theorem reductionQ_mulVec_inr [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)]
    [∀ i, DecidableEq (U_p i)] [Fintype I_c] [∀ j, Fintype (U_c j)] [Semiring R]
    (x_p : (Σ i : I_p, U_p i) → R) (x_o : I_c → R) (j : I_c) (k : U_c j) :
    ((reductionQ (I_p := I_p) (I_c := I_c) (U_p := U_p) (U_c := U_c) :
      Matrix _ _ R) *ᵥ Sum.elim x_p x_o) (Sum.inr ⟨j, k⟩) = x_o j := by
  rw [reductionQ_def, fromBlocks_mulVec]
  simp only [Sum.elim_inr, zero_mulVec, zero_add, interfaceReductionQ0_def]
  exact (isAggregatePartition_interfaceAggMap (I_c := I_c) (U_c := U_c)).isAggregateFamily
    |>.aggProlongation_mulVec_of_mem x_o (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩)

/-- **Weak interface mass conservation**: left-multiplying by `Qᵀ` sums all fine-scale residuals
over each contact interface `j`. -/
theorem reductionQ_transpose_mulVec_inr [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)]
    [∀ i, DecidableEq (U_p i)] [Fintype I_c] [∀ j, Fintype (U_c j)] [Semiring R]
    (v_p : (Σ i : I_p, U_p i) → R) (v_c : (Σ j : I_c, U_c j) → R) (j : I_c) :
    ((reductionQ (I_p := I_p) (I_c := I_c) (U_p := U_p) (U_c := U_c) :
      Matrix _ _ R)ᵀ *ᵥ Sum.elim v_p v_c) (Sum.inr j) = ∑ k : U_c j, v_c ⟨j, k⟩ := by
  rw [reductionQ_def, fromBlocks_transpose, fromBlocks_mulVec]
  simp only [transpose_zero, Sum.elim_inr, zero_mulVec, zero_add, interfaceReductionQ0_def,
    Matrix.aggProlongation_transpose_mulVec, interfaceAggMap, Finset.sum_map]
  rfl

/-- Reduced system matrix `A_M = Qᵀ \bar{A} Q`. -/
noncomputable def reducedMatrix [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)]
    [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c] [∀ j, Fintype (U_c j)]
    [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [Semiring R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    Matrix ((Σ i : I_p, U_p i) ⊕ I_c) ((Σ i : I_p, U_p i) ⊕ I_c) R :=
  (reductionQ (I_p := I_p) (I_c := I_c) (U_p := U_p) (U_c := U_c))ᵀ *
    reduceStep2PC A *
    reductionQ (I_p := I_p) (I_c := I_c) (U_p := U_p) (U_c := U_c)

/-- Definitional expansion of `reducedMatrix`. -/
theorem reducedMatrix_def [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)]
    [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c] [∀ j, Fintype (U_c j)]
    [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [Semiring R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    reducedMatrix A =
      (reductionQ (I_p := I_p) (I_c := I_c) (U_p := U_p) (U_c := U_c))ᵀ *
        reduceStep2PC A *
        reductionQ (I_p := I_p) (I_c := I_c) (U_p := U_p) (U_c := U_c) := by rfl

/-- Exact block structure of `A_M = Qᵀ \bar{A} Q`. -/
theorem reducedMatrix_eq_fromBlocks [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)]
    [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c] [∀ j, Fintype (U_c j)]
    [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [Semiring R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    let Abar := reduceStep2PC A
    let Q0 : Matrix (Σ j : I_c, U_c j) I_c R := interfaceReductionQ0
    reducedMatrix A =
      Matrix.fromBlocks Abar.toBlocks₁₁ (Abar.toBlocks₁₂ * Q0)
        (Q0ᵀ * Abar.toBlocks₂₁) (Q0ᵀ * Abar.toBlocks₂₂ * Q0) := by
  intro Abar Q0
  rw [reducedMatrix_def, reductionQ_def, fromBlocks_transpose]
  have hAbar : Abar =
      Matrix.fromBlocks Abar.toBlocks₁₁ Abar.toBlocks₁₂ Abar.toBlocks₂₁ Abar.toBlocks₂₂ :=
    (fromBlocks_toBlocks Abar).symm
  conv_lhs => rw [show reduceStep2PC A = Abar from rfl, hAbar]
  simp only [transpose_one, transpose_zero, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rfl

/-- The `(1,1)` block of `A_M` is the block-diagonal primary matrix `\bar{A}^p_p`. -/
theorem reducedMatrix_toBlocks₁₁ [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)]
    [∀ i, DecidableEq (U_p i)] [Fintype I_c] [DecidableEq I_c] [∀ j, Fintype (U_c j)]
    [∀ j, DecidableEq (U_c j)] [Fintype FIdx] [Semiring R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    (reducedMatrix A).toBlocks₁₁ = primaryBlockLump (reduceStep1PC A).toBlocks₁₁ := by
  rw [reducedMatrix_eq_fromBlocks]
  rfl

/-- Exact compatibility of `Q_full` and `\mathcal{C}(A)`:
`Q_fullᵀ * \mathcal{C}(A) * Q_full = A_M`. -/
theorem reductionQFull_transpose_mul_colSumClosureOp_mul
    [Fintype I_p] [DecidableEq I_p] [∀ i, Fintype (U_p i)] [∀ i, DecidableEq (U_p i)]
    [Fintype I_c] [DecidableEq I_c] [∀ j, Fintype (U_c j)] [∀ j, DecidableEq (U_c j)]
    [Fintype FIdx] [CommSemiring R]
    (A : Matrix (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx)
      (((Σ i : I_p, U_p i) ⊕ (Σ j : I_c, U_c j)) ⊕ FIdx) R) :
    (reductionQFull (I_p := I_p) (I_c := I_c) (U_p := U_p) (U_c := U_c) (FIdx := FIdx))ᵀ *
      colSumClosureOp A *
      reductionQFull (I_p := I_p) (I_c := I_c) (U_p := U_p) (U_c := U_c) (FIdx := FIdx) =
      reducedMatrix A := by
  rw [reductionQFull_def, colSumClosureOp_apply, reducedMatrix_def]
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr, Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, Matrix.fromBlocks_apply₁₁]

end InterfaceReduction

end Papers.arxiv_2510_22077
