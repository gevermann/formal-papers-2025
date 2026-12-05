module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Bao, Jorge Cortes, Sonia Martinez,
   "Distributed Time-Varying Coverage Control via Singular Perturbations", arXiv:2512.02163,
   https://arxiv.org/abs/2512.02163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02163.VoronoiCoverage
public import Papers.arxiv_2512_02163.ContinuousControl

import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# Block Matrix Decompositions and 1-Hop / 2-Hop Delaunay Gradient Splittings

Formalization of Section V.A and the beginning of Section V.B of Brandon Bao, Jorge Cortés, and
Sonia Martínez, *Distributed Time-Varying Coverage Control via Singular Perturbations*
(`arXiv:2512.02163`), establishing:

1. Block extraction and assembly maps (`blockMat`, `ofBlockMat`, `blockVec`, `ofBlockVec`) between
   joint matrices $\mathbb{R}^{nd \times nd}$ / joint vectors $\mathbb{R}^{nd}$ and agent-indexed
   $d \times d$ matrix blocks / $\mathbb{R}^d$ subvectors.
2. The 1-hop Delaunay sparsity predicate `IsDelaunaySparseJacobian` expressing that
   $\frac{\partial c_i}{\partial p_j} = 0$ whenever $j \ne i$ and $j \notin N_i(p)$, together
   with its first-principles derivation for the Voronoi centroid `voronoiCentroid` on a compact
   convex domain $Q$ (`voronoiRegion_update_eq_of_not_mem_delaunayNeighbors`,
   `isDelaunaySparseJacobian_of_voronoiCentroid`).
3. Explicit block entries of the normal-equations matrix $A = (I - J_p)^\top (I - J_p)$ and offset
   vector $b = -(I - J_p)^\top r$ in $\nabla F(u) = A u + b$, 2-hop sparsity of $A$, and symmetry
   of $A$ (Lemma `lem:block-entries`).
4. The fresh/delayed matrix splittings $A = \mathcal{A}^f + \mathcal{A}^d$ and
   $A = \mathsf{A}^f + \mathsf{A}^d$, their 1-hop/2-hop block sparsity and distributed block-vector
   evaluation laws, the corresponding gradient decompositions
   $\nabla F(u) = \mathcal{A}^f u + \mathcal{A}^d u + b = \mathsf{A}^f u + \mathsf{A}^d u + b$,
   and symmetry of $\mathcal{A}^f, \mathcal{A}^d, \mathsf{A}^f, \mathsf{A}^d$
   (Lemma `lem:gradient-decomp`).

## Main declarations

* `Papers.arxiv_2512_02163.blockMat`, `Papers.arxiv_2512_02163.ofBlockMat`,
  `Papers.arxiv_2512_02163.blockVec`, `Papers.arxiv_2512_02163.ofBlockVec`: block-matrix and
  block-vector extraction and assembly maps.
* `Papers.arxiv_2512_02163.IsDelaunaySparseJacobian`,
  `Papers.arxiv_2512_02163.voronoiRegion_update_eq_of_not_mem_delaunayNeighbors`,
  `Papers.arxiv_2512_02163.voronoiCentroid_update_eq_of_not_mem_delaunayNeighbors`, and
  `Papers.arxiv_2512_02163.isDelaunaySparseJacobian_of_voronoiCentroid`
  (with `hasFDerivAt_voronoiCentroid_update_eq_zero_of_not_mem_delaunayNeighbors` and
  `fderiv_voronoiCentroid_update_eq_zero_of_not_mem_delaunayNeighbors`):
  1-hop Delaunay sparsity of the centroid Jacobian $J_p$ and its first-principles proof from
  `voronoiCentroid`.
* `Papers.arxiv_2512_02163.blockEntries_normalMatrix_diag`,
  `Papers.arxiv_2512_02163.blockEntries_normalMatrix_offDiag`,
  `Papers.arxiv_2512_02163.blockMat_normalMatrix_eq_zero_of_not_mem`,
  `Papers.arxiv_2512_02163.blockEntries_gradOffset`,
  `Papers.arxiv_2512_02163.blockVec_normalMatrix_mulVec`,
  `Papers.arxiv_2512_02163.isSymm_normalMatrix`: block structure, 2-hop sparsity, distributed
  block-vector evaluation, and symmetry of $A$ and $b$ (Lemma `lem:block-entries`).
* `Papers.arxiv_2512_02163.freshMatrixAc`, `Papers.arxiv_2512_02163.delayedMatrixAc`,
  `Papers.arxiv_2512_02163.freshMatrixAf`, `Papers.arxiv_2512_02163.delayedMatrixAf`,
  `Papers.arxiv_2512_02163.blockMat_freshMatrixAc_eq_zero_of_not_mem`,
  `Papers.arxiv_2512_02163.blockMat_delayedMatrixAc_eq_zero_of_not_mem`,
  `Papers.arxiv_2512_02163.blockMat_freshMatrixAf_eq_zero_of_not_mem`,
  `Papers.arxiv_2512_02163.blockMat_delayedMatrixAf_eq_zero_of_not_mem`,
  `Papers.arxiv_2512_02163.blockVec_freshMatrixAc_mulVec`,
  `Papers.arxiv_2512_02163.blockVec_delayedMatrixAc_mulVec`,
  `Papers.arxiv_2512_02163.blockVec_freshMatrixAf_mulVec`,
  `Papers.arxiv_2512_02163.blockVec_delayedMatrixAf_mulVec`,
  `Papers.arxiv_2512_02163.freshMatrixAc_add_delayedMatrixAc`,
  `Papers.arxiv_2512_02163.freshMatrixAf_add_delayedMatrixAf`,
  `Papers.arxiv_2512_02163.gradient_decomp_Ac`,
  `Papers.arxiv_2512_02163.gradient_decomp_Af`: fresh/delayed splittings, 1-hop/2-hop sparsity,
  and distributed evaluation of $A$ and $\nabla F(u)$ (Lemma `lem:gradient-decomp`).

## Source correspondence

* `arxiv.tex`:
  - Eq. `(1)`, Section II (`N_i`, `N_i^2`), and eq. `(10)`:
    `voronoiRegion_update_eq_of_not_mem_delaunayNeighbors`,
    `voronoiCentroid_update_eq_of_not_mem_delaunayNeighbors`,
    `hasFDerivAt_voronoiCentroid_update_eq_zero_of_not_mem_delaunayNeighbors`,
    `fderiv_voronoiCentroid_update_eq_zero_of_not_mem_delaunayNeighbors`,
    `isDelaunaySparseJacobian_of_voronoiCentroid`.
  - Eq. `(18)` and Lemma `lem:block-entries` (lines 700–821):
    `IsDelaunaySparseJacobian`, `blockEntries_normalMatrix_diag`,
    `blockEntries_normalMatrix_offDiag`, `blockMat_normalMatrix_eq_zero_of_not_mem`,
    `blockEntries_gradOffset`, `blockVec_normalMatrix_mulVec`, `isSymm_normalMatrix`.
  - Lemma `lem:gradient-decomp` (lines 920–987): `freshMatrixAc`, `delayedMatrixAc`,
    `freshMatrixAf`, `delayedMatrixAf`, `blockMat_freshMatrixAc_eq_zero_of_not_mem`,
    `blockMat_delayedMatrixAc_eq_zero_of_not_mem`, `blockMat_freshMatrixAf_eq_zero_of_not_mem`,
    `blockMat_delayedMatrixAf_eq_zero_of_not_mem`, `blockVec_freshMatrixAc_mulVec`,
    `blockVec_delayedMatrixAc_mulVec`, `blockVec_freshMatrixAf_mulVec`,
    `blockVec_delayedMatrixAf_mulVec`, `freshMatrixAc_add_delayedMatrixAc`,
    `freshMatrixAf_add_delayedMatrixAf`, `gradient_decomp_Ac`, `gradient_decomp_Af`,
    `isSymm_freshMatrixAc`, `isSymm_delayedMatrixAc`, `isSymm_freshMatrixAf`,
    `isSymm_delayedMatrixAf`.

## Formalization notes

None.
-/

public section

open Filter Matrix Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2512_02163

section BlockAlgebra

variable {d n : ℕ}

/-- Extract the `(i, j)`-th `d × d` block of a joint matrix `A : JointMatrix d n`. -/
def blockMat (A : JointMatrix d n) (i j : Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ A (i, a) (j, b)

/-- Assemble a `Fin n × Fin n` family of `d × d` blocks into a `JointMatrix d n`. -/
def ofBlockMat (B : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ) : JointMatrix d n :=
  Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2

/-- Extract the `i`-th `d`-dimensional agent subvector of a joint state `x : JointState d n`. -/
def blockVec (x : JointState d n) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun a ↦ x (i, a)

/-- Assemble an `n`-tuple of `d`-dimensional agent vectors into a `JointState d n`. -/
def ofBlockVec (v : Fin n → EuclideanSpace ℝ (Fin d)) : JointState d n :=
  WithLp.toLp 2 fun p ↦ v p.1 p.2

/-- Entrywise evaluation of `blockMat`. -/
@[simp]
theorem blockMat_apply (A : JointMatrix d n) (i j : Fin n) (a b : Fin d) :
    blockMat A i j a b = A (i, a) (j, b) := by
  dsimp [blockMat]

/-- Entrywise evaluation of `ofBlockMat`. -/
@[simp]
theorem ofBlockMat_apply (B : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ) (p q : Fin n × Fin d) :
    ofBlockMat B p q = B p.1 q.1 p.2 q.2 := by
  dsimp [ofBlockMat]

/-- Coordinatewise evaluation of `blockVec`. -/
@[simp]
theorem blockVec_apply (x : JointState d n) (i : Fin n) (a : Fin d) :
    blockVec x i a = x (i, a) := by
  dsimp [blockVec]

/-- Coordinatewise evaluation of `ofBlockVec`. -/
@[simp]
theorem ofBlockVec_apply (v : Fin n → EuclideanSpace ℝ (Fin d)) (p : Fin n × Fin d) :
    ofBlockVec v p = v p.1 p.2 := by
  dsimp [ofBlockVec]

/-- Extracting blocks after `ofBlockMat` recovers the original block family. -/
@[simp]
theorem blockMat_ofBlockMat (B : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ) (i j : Fin n) :
    blockMat (ofBlockMat B) i j = B i j := by
  ext a b
  simp

/-- Assembling all blocks of `A` recovers `A`. -/
@[simp]
theorem ofBlockMat_blockMat (A : JointMatrix d n) :
    ofBlockMat (blockMat A) = A := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp

/-- Extensionality for `JointMatrix d n` via its `d × d` blocks. -/
theorem ext_blockMat {A B : JointMatrix d n}
    (h : ∀ i j : Fin n, blockMat A i j = blockMat B i j) : A = B := by
  rw [← ofBlockMat_blockMat A, ← ofBlockMat_blockMat B]
  congr 1
  ext i j a b
  exact congrFun (congrFun (h i j) a) b

/-- Extracting subvectors after `ofBlockVec` recovers the original agent vectors. -/
@[simp]
theorem blockVec_ofBlockVec (v : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    blockVec (ofBlockVec v) i = v i := by
  ext a
  simp

/-- Assembling all subvectors of `x` recovers `x`. -/
@[simp]
theorem ofBlockVec_blockVec (x : JointState d n) :
    ofBlockVec (blockVec x) = x := by
  ext ⟨i, a⟩
  simp

/-- Extensionality for `JointState d n` via its `d`-dimensional agent subvectors. -/
theorem ext_blockVec {x y : JointState d n}
    (h : ∀ i : Fin n, blockVec x i = blockVec y i) : x = y := by
  rw [← ofBlockVec_blockVec x, ← ofBlockVec_blockVec y]
  congr 1
  ext i a
  exact congrFun (congrArg WithLp.ofLp (h i)) a

/-- Blocks of the zero joint matrix are zero. -/
@[simp]
theorem blockMat_zero (i j : Fin n) :
    blockMat (0 : JointMatrix d n) i j = 0 := by
  ext a b
  simp

/-- Blocks of the identity joint matrix are `1` on the diagonal and `0` off the diagonal. -/
theorem blockMat_one (i j : Fin n) :
    blockMat (1 : JointMatrix d n) i j = if i = j then 1 else 0 := by
  ext a b
  by_cases hij : i = j
  · subst hij
    simp [Matrix.one_apply]
  · simp [hij]

/-- Diagonal block of the identity joint matrix. -/
@[simp]
theorem blockMat_one_self (i : Fin n) :
    blockMat (1 : JointMatrix d n) i i = 1 := by
  simp [blockMat_one]

/-- Off-diagonal block of the identity joint matrix. -/
@[simp]
theorem blockMat_one_of_ne {i j : Fin n} (hij : i ≠ j) :
    blockMat (1 : JointMatrix d n) i j = 0 := by
  simp [blockMat_one, hij]

/-- Block extraction commutes with matrix addition. -/
@[simp]
theorem blockMat_add (A B : JointMatrix d n) (i j : Fin n) :
    blockMat (A + B) i j = blockMat A i j + blockMat B i j := by
  ext a b
  simp

/-- Block extraction commutes with matrix subtraction. -/
@[simp]
theorem blockMat_sub (A B : JointMatrix d n) (i j : Fin n) :
    blockMat (A - B) i j = blockMat A i j - blockMat B i j := by
  ext a b
  simp

/-- Block extraction commutes with matrix negation. -/
@[simp]
theorem blockMat_neg (A : JointMatrix d n) (i j : Fin n) :
    blockMat (-A) i j = -blockMat A i j := by
  ext a b
  simp

/-- Block extraction swaps block indices and transposes each block under matrix transpose. -/
@[simp]
theorem blockMat_transpose (A : JointMatrix d n) (i j : Fin n) :
    blockMat Aᵀ i j = (blockMat A j i)ᵀ := by
  ext a b
  simp

/-- Block multiplication formula for `JointMatrix d n`. -/
theorem blockMat_mul (A B : JointMatrix d n) (i j : Fin n) :
    blockMat (A * B) i j = ∑ k : Fin n, blockMat A i k * blockMat B k j := by
  ext a b
  simp only [blockMat_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- A `JointMatrix d n` is symmetric iff `(blockMat A i j)ᵀ = blockMat A j i` for all `i, j`. -/
theorem isSymm_iff_blockMat (A : JointMatrix d n) :
    A.IsSymm ↔ ∀ i j : Fin n, (blockMat A i j)ᵀ = blockMat A j i := by
  constructor
  · intro hA i j
    rw [← blockMat_transpose, hA]
  · intro hA
    refine ext_blockMat fun i j ↦ ?_
    rw [blockMat_transpose, hA j i]

/-- A block matrix assembled via `ofBlockMat` is symmetric when
`(B i j)ᵀ = B j i` for all `i, j`. -/
theorem isSymm_ofBlockMat {B : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ i j : Fin n, (B i j)ᵀ = B j i) :
    (ofBlockMat B).IsSymm := by
  rw [isSymm_iff_blockMat]
  intro i j
  simp [hB i j]

/-- Subvectors of the zero joint state are zero. -/
@[simp]
theorem blockVec_zero (i : Fin n) :
    blockVec (0 : JointState d n) i = 0 := by
  ext a
  simp

/-- Subvector extraction commutes with vector addition. -/
@[simp]
theorem blockVec_add (x y : JointState d n) (i : Fin n) :
    blockVec (x + y) i = blockVec x i + blockVec y i := by
  ext a
  simp

/-- Subvector extraction commutes with vector subtraction. -/
@[simp]
theorem blockVec_sub (x y : JointState d n) (i : Fin n) :
    blockVec (x - y) i = blockVec x i - blockVec y i := by
  ext a
  simp

/-- Subvector extraction commutes with vector negation. -/
@[simp]
theorem blockVec_neg (x : JointState d n) (i : Fin n) :
    blockVec (-x) i = -blockVec x i := by
  ext a
  simp

private lemma ofLp_sum_apply {ι κ : Type*} (s : Finset ι)
    (u : ι → EuclideanSpace ℝ κ) (a : κ) :
    (∑ j ∈ s, u j).ofLp a = ∑ j ∈ s, (u j).ofLp a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, PiLp.add_apply, ih]

/-- Block matrix-vector multiplication formula for `mulVec`. -/
theorem blockVec_mulVec (A : JointMatrix d n) (x : JointState d n) (i : Fin n) :
    blockVec (WithLp.toLp 2 (A *ᵥ x.ofLp)) i =
      ∑ j : Fin n, WithLp.toLp 2 (blockMat A i j *ᵥ (blockVec x j).ofLp) := by
  ext a
  rw [blockVec_apply, WithLp.ofLp_toLp, ofLp_sum_apply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockMat_apply, blockVec_apply]

/-- Block matrix-vector multiplication formula for `Matrix.toEuclideanLin`. -/
theorem blockVec_toEuclideanLin (A : JointMatrix d n) (x : JointState d n) (i : Fin n) :
    blockVec (A.toEuclideanLin x) i =
      ∑ j : Fin n, (blockMat A i j).toEuclideanLin (blockVec x j) := by
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using blockVec_mulVec A x i

end BlockAlgebra

section DelaunaySparsity

variable {d n : ℕ}

/-- 1-hop Delaunay sparsity of the centroid Jacobian $J_p = \frac{\partial c}{\partial p}$:
for distinct agents `i ≠ j`, the off-diagonal block $\frac{\partial c_i}{\partial p_j}$ vanishes
whenever `j` is not a 1-hop Delaunay neighbor of `i` (`j ∉ delaunayNeighbors Q p i`). -/
def IsDelaunaySparseJacobian (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (Jp : JointMatrix d n) : Prop :=
  ∀ i j : Fin n, i ≠ j → j ∉ delaunayNeighbors Q p i → blockMat Jp i j = 0

/-- Defining equivalence for `IsDelaunaySparseJacobian`. -/
theorem isDelaunaySparseJacobian_def (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (Jp : JointMatrix d n) :
    IsDelaunaySparseJacobian Q p Jp ↔
      ∀ i j : Fin n, i ≠ j → j ∉ delaunayNeighbors Q p i → blockMat Jp i j = 0 := by
  dsimp [IsDelaunaySparseJacobian]
  rfl

private lemma blockMat_one_sub_diag (Jp : JointMatrix d n) (i : Fin n) :
    blockMat (1 - Jp) i i = 1 - blockMat Jp i i := by
  simp

private lemma blockMat_one_sub_of_ne (Jp : JointMatrix d n) {i j : Fin n} (hij : i ≠ j) :
    blockMat (1 - Jp) i j = -blockMat Jp i j := by
  simp [hij]

private lemma blockMat_one_sub_eq_zero {Q : Set (EuclideanSpace ℝ (Fin d))} {p : AgentConfig d n}
    {Jp : JointMatrix d n} (hJp : IsDelaunaySparseJacobian Q p Jp) {i j : Fin n} (hij : i ≠ j)
    (hj : j ∉ delaunayNeighbors Q p i) :
    blockMat (1 - Jp) i j = 0 := by
  rw [blockMat_one_sub_of_ne Jp hij, hJp i j hij hj, neg_zero]

private lemma sum_eq_diag_add_sum_delaunayNeighbors {M : Type*} [AddCommMonoid M]
    (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n) (i : Fin n) (f : Fin n → M)
    (hf : ∀ k : Fin n, k ≠ i → k ∉ delaunayNeighbors Q p i → f k = 0) :
    ∑ k : Fin n, f k = f i + ∑ k ∈ delaunayNeighbors Q p i, f k := by
  have hi_not_mem : i ∉ delaunayNeighbors Q p i := not_mem_delaunayNeighbors_self Q p i
  have hsub : insert i (delaunayNeighbors Q p i) ⊆ (Finset.univ : Finset (Fin n)) :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub, Finset.sum_insert hi_not_mem]
  intro k _ hk
  simp only [Finset.mem_insert, not_or] at hk
  exact hf k hk.1 hk.2

end DelaunaySparsity

section BlockEntries

variable {d n : ℕ}

/-- Diagonal block $A_{ii}$ of the normal-equations matrix $A = (I - J_p)^\top (I - J_p)$
(Lemma `lem:block-entries`). -/
theorem blockEntries_normalMatrix_diag {Q : Set (EuclideanSpace ℝ (Fin d))} {p : AgentConfig d n}
    {Jp : JointMatrix d n} (hJp : IsDelaunaySparseJacobian Q p Jp) (i : Fin n) :
    blockMat ((1 - Jp)ᵀ * (1 - Jp)) i i =
      (1 - blockMat Jp i i)ᵀ * (1 - blockMat Jp i i) +
        ∑ j ∈ delaunayNeighbors Q p i, (blockMat Jp j i)ᵀ * blockMat Jp j i := by
  rw [blockMat_mul]
  simp only [blockMat_transpose]
  rw [sum_eq_diag_add_sum_delaunayNeighbors Q p i
    (fun k ↦ (blockMat (1 - Jp) k i)ᵀ * blockMat (1 - Jp) k i)]
  · rw [blockMat_one_sub_diag]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (mem_delaunayNeighbors_iff.mp hj).1
    rw [blockMat_one_sub_of_ne Jp hji, Matrix.transpose_neg, neg_mul_neg]
  · intro k hki hk
    have hk' : i ∉ delaunayNeighbors Q p k := fun hmem ↦ hk (delaunayNeighbors_symm.mpr hmem)
    rw [blockMat_one_sub_eq_zero hJp hki hk', Matrix.transpose_zero, zero_mul]

/-- Off-diagonal block $A_{ij}$ (`i ≠ j`) of the normal-equations matrix
$A = (I - J_p)^\top (I - J_p)$ (Lemma `lem:block-entries`). -/
theorem blockEntries_normalMatrix_offDiag {Q : Set (EuclideanSpace ℝ (Fin d))}
    {p : AgentConfig d n} {Jp : JointMatrix d n} (hJp : IsDelaunaySparseJacobian Q p Jp)
    {i j : Fin n} (hij : i ≠ j) :
    blockMat ((1 - Jp)ᵀ * (1 - Jp)) i j =
      (if j ∈ delaunayNeighbors Q p i then
        -((1 - blockMat Jp i i)ᵀ * blockMat Jp i j +
          (blockMat Jp j i)ᵀ * (1 - blockMat Jp j j))
      else 0) +
      (if j ∈ delaunayTwoHopNeighbors Q p i then
        ∑ k ∈ delaunayNeighbors Q p i ∩ delaunayNeighbors Q p j,
          (blockMat Jp k i)ᵀ * blockMat Jp k j
      else 0) := by
  classical
  rw [blockMat_mul]
  simp only [blockMat_transpose]
  let f : Fin n → Matrix (Fin d) (Fin d) ℝ :=
    fun k ↦ (blockMat (1 - Jp) k i)ᵀ * blockMat (1 - Jp) k j
  have hsplit : ∑ k : Fin n, f k =
      f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem, add_assoc]
  have h_ij : f i + f j =
      if j ∈ delaunayNeighbors Q p i then
        -((1 - blockMat Jp i i)ᵀ * blockMat Jp i j +
          (blockMat Jp j i)ᵀ * (1 - blockMat Jp j j))
      else 0 := by
    dsimp [f]
    rw [blockMat_one_sub_diag, blockMat_one_sub_of_ne Jp hij,
      blockMat_one_sub_of_ne Jp hij.symm, blockMat_one_sub_diag]
    split_ifs with hmem
    · simp only [Matrix.mul_neg, Matrix.transpose_neg, Matrix.neg_mul, neg_add_rev, add_comm]
    · have hmem' : i ∉ delaunayNeighbors Q p j :=
        fun h ↦ hmem (delaunayNeighbors_symm.mpr h)
      rw [hJp i j hij hmem, hJp j i hij.symm hmem']
      simp
  have h_rest : ∑ k ∈ (Finset.univ.erase i).erase j, f k =
      if j ∈ delaunayTwoHopNeighbors Q p i then
        ∑ k ∈ delaunayNeighbors Q p i ∩ delaunayNeighbors Q p j,
          (blockMat Jp k i)ᵀ * blockMat Jp k j
      else 0 := by
    have hsub : delaunayNeighbors Q p i ∩ delaunayNeighbors Q p j ⊆
        (Finset.univ.erase i).erase j := by
      intro k hk
      rcases Finset.mem_inter.mp hk with ⟨hki, hkj⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨(mem_delaunayNeighbors_iff.mp hkj).1, (mem_delaunayNeighbors_iff.mp hki).1⟩
    have hsum_inter : ∑ k ∈ (Finset.univ.erase i).erase j, f k =
        ∑ k ∈ delaunayNeighbors Q p i ∩ delaunayNeighbors Q p j,
          (blockMat Jp k i)ᵀ * blockMat Jp k j := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rcases Finset.mem_inter.mp hk with ⟨hki, hkj⟩
        dsimp [f]
        rw [blockMat_one_sub_of_ne Jp (mem_delaunayNeighbors_iff.mp hki).1,
          blockMat_one_sub_of_ne Jp (mem_delaunayNeighbors_iff.mp hkj).1,
          Matrix.transpose_neg, neg_mul_neg]
      · intro k hk_univ hk_not_inter
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk_univ
        simp only [Finset.mem_inter, not_and] at hk_not_inter
        dsimp [f]
        by_cases hki : k ∈ delaunayNeighbors Q p i
        · have hkj : k ∉ delaunayNeighbors Q p j := hk_not_inter hki
          have hjk : j ∉ delaunayNeighbors Q p k :=
            fun hmem ↦ hkj (delaunayNeighbors_symm.mpr hmem)
          rw [blockMat_one_sub_eq_zero hJp hk_univ.1 hjk, mul_zero]
        · have hik : i ∉ delaunayNeighbors Q p k :=
            fun hmem ↦ hki (delaunayNeighbors_symm.mpr hmem)
          rw [blockMat_one_sub_eq_zero hJp hk_univ.2 hik, Matrix.transpose_zero, zero_mul]
    rw [hsum_inter]
    split_ifs with h2hop
    · rfl
    · have hempty : delaunayNeighbors Q p i ∩ delaunayNeighbors Q p j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        rcases Finset.mem_inter.mp hk with ⟨hki, hkj⟩
        exact h2hop (mem_delaunayTwoHopNeighbors_iff.mpr ⟨hij.symm, k, hki, hkj⟩)
      rw [hempty, Finset.sum_empty]
  change ∑ k : Fin n, f k = _
  rw [hsplit, h_ij, h_rest]

/-- Off-diagonal (`i ≠ j`) block $A_{ij}$ of $A = (I - J_p)^\top (I - J_p)$ vanishes whenever
`j ∉ delaunayNeighbors Q p i` and `j ∉ delaunayTwoHopNeighbors Q p i`. -/
theorem blockMat_normalMatrix_eq_zero_of_not_mem {Q : Set (EuclideanSpace ℝ (Fin d))}
    {p : AgentConfig d n} {Jp : JointMatrix d n} (hJp : IsDelaunaySparseJacobian Q p Jp)
    {i j : Fin n} (hij : i ≠ j) (h1 : j ∉ delaunayNeighbors Q p i)
    (h2 : j ∉ delaunayTwoHopNeighbors Q p i) :
    blockMat ((1 - Jp)ᵀ * (1 - Jp)) i j = 0 := by
  rw [blockEntries_normalMatrix_offDiag hJp hij, ite_eq_right h1, ite_eq_right h2, add_zero]

/-- Block component $b_i$ of the offset vector $b = -(I - J_p)^\top r$
(Lemma `lem:block-entries`). -/
theorem blockEntries_gradOffset {Q : Set (EuclideanSpace ℝ (Fin d))} {p : AgentConfig d n}
    {Jp : JointMatrix d n} (hJp : IsDelaunaySparseJacobian Q p Jp)
    (r : JointState d n) (i : Fin n) :
    blockVec (-(1 - Jp)ᵀ.toEuclideanLin r) i =
      -(1 - blockMat Jp i i)ᵀ.toEuclideanLin (blockVec r i) +
        ∑ j ∈ delaunayNeighbors Q p i,
          (blockMat Jp j i)ᵀ.toEuclideanLin (blockVec r j) := by
  rw [blockVec_neg, blockVec_toEuclideanLin]
  simp only [blockMat_transpose]
  rw [sum_eq_diag_add_sum_delaunayNeighbors Q p i
    (fun k ↦ (blockMat (1 - Jp) k i)ᵀ.toEuclideanLin (blockVec r k))]
  · rw [blockMat_one_sub_diag, neg_add_rev, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (mem_delaunayNeighbors_iff.mp hj).1
    rw [blockMat_one_sub_of_ne Jp hji, Matrix.transpose_neg, map_neg, LinearMap.neg_apply, neg_neg]
  · intro k hki hk
    have hk' : i ∉ delaunayNeighbors Q p k := fun hmem ↦ hk (delaunayNeighbors_symm.mpr hmem)
    rw [blockMat_one_sub_eq_zero hJp hki hk', Matrix.transpose_zero, map_zero, LinearMap.zero_apply]

/-- Symmetry of the normal-equations matrix $A = (I - J_p)^\top (I - J_p)$. -/
theorem isSymm_normalMatrix (Jp : JointMatrix d n) :
    ((1 - Jp)ᵀ * (1 - Jp)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

end BlockEntries

section GradientDecompositions

variable {d n : ℕ}

private def oneHopCrossTerm (Jp : JointMatrix d n) (i j : Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  -((1 - blockMat Jp i i)ᵀ * blockMat Jp i j + (blockMat Jp j i)ᵀ * (1 - blockMat Jp j j))

private noncomputable def twoHopCommonTerm (Q : Set (EuclideanSpace ℝ (Fin d)))
    (p : AgentConfig d n) (Jp : JointMatrix d n) (i j : Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ k ∈ delaunayNeighbors Q p i ∩ delaunayNeighbors Q p j, (blockMat Jp k i)ᵀ * blockMat Jp k j

private lemma oneHopCrossTerm_transpose (Jp : JointMatrix d n) (i j : Fin n) :
    (oneHopCrossTerm Jp i j)ᵀ = oneHopCrossTerm Jp j i := by
  simp only [oneHopCrossTerm, Matrix.transpose_neg, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_transpose, add_comm]

private lemma twoHopCommonTerm_transpose (Q : Set (EuclideanSpace ℝ (Fin d)))
    (p : AgentConfig d n) (Jp : JointMatrix d n) (i j : Fin n) :
    (twoHopCommonTerm Q p Jp i j)ᵀ = twoHopCommonTerm Q p Jp j i := by
  simp only [twoHopCommonTerm, Matrix.transpose_sum, Matrix.transpose_mul,
    Matrix.transpose_transpose, Finset.inter_comm]

private lemma leastSquaresGrad_eq_normal_sub (M : JointMatrix d n) (r u : JointState d n) :
    leastSquaresGrad M r u = (Mᵀ * M).toEuclideanLin u - Mᵀ.toEuclideanLin r := by
  rw [leastSquaresGrad_eq_transpose_mul_sub, map_sub]
  congr 1
  change (Mᵀ.toLpLin 2 2) ((M.toLpLin 2 2) u) = ((Mᵀ * M).toLpLin 2 2) u
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- Fresh matrix $\mathcal{A}^f$ for the $2 \setminus 1$-neighbors-delayed update
(Lemma `lem:gradient-decomp`). -/
noncomputable def freshMatrixAc (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (Jp : JointMatrix d n) : JointMatrix d n := by
  classical
  exact ofBlockMat fun i j ↦
    if i = j then
      blockMat ((1 - Jp)ᵀ * (1 - Jp)) i i
    else if j ∈ delaunayNeighbors Q p i \ delaunayTwoHopNeighbors Q p i then
      oneHopCrossTerm Jp i j
    else if j ∈ delaunayNeighbors Q p i ∩ delaunayTwoHopNeighbors Q p i then
      oneHopCrossTerm Jp i j + twoHopCommonTerm Q p Jp i j
    else
      0

/-- Delayed matrix $\mathcal{A}^d$ for the $2 \setminus 1$-neighbors-delayed update
(Lemma `lem:gradient-decomp`). -/
noncomputable def delayedMatrixAc (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (Jp : JointMatrix d n) : JointMatrix d n := by
  classical
  exact ofBlockMat fun i j ↦
    if j ∈ delaunayTwoHopNeighbors Q p i \ delaunayNeighbors Q p i then
      twoHopCommonTerm Q p Jp i j
    else
      0

/-- Fresh matrix $\mathsf{A}^f$ for the $2$-neighbors-delayed update
(Lemma `lem:gradient-decomp`). -/
noncomputable def freshMatrixAf (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (Jp : JointMatrix d n) : JointMatrix d n := by
  classical
  exact ofBlockMat fun i j ↦
    if i = j then
      blockMat ((1 - Jp)ᵀ * (1 - Jp)) i i
    else if j ∈ delaunayNeighbors Q p i then
      oneHopCrossTerm Jp i j
    else
      0

/-- Delayed matrix $\mathsf{A}^d$ for the $2$-neighbors-delayed update
(Lemma `lem:gradient-decomp`). -/
noncomputable def delayedMatrixAf (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (Jp : JointMatrix d n) : JointMatrix d n := by
  classical
  exact ofBlockMat fun i j ↦
    if j ∈ delaunayTwoHopNeighbors Q p i then
      twoHopCommonTerm Q p Jp i j
    else
      0

/-- Diagonal block of `freshMatrixAc`. -/
theorem blockMat_freshMatrixAc_diag (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (Jp : JointMatrix d n) (i : Fin n) :
    blockMat (freshMatrixAc Q p Jp) i i = blockMat ((1 - Jp)ᵀ * (1 - Jp)) i i := by
  classical
  simp [freshMatrixAc]

/-- Off-diagonal block (`i ≠ j`) of `freshMatrixAc`. -/
theorem blockMat_freshMatrixAc_of_ne (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (Jp : JointMatrix d n) {i j : Fin n} (hij : i ≠ j) :
    blockMat (freshMatrixAc Q p Jp) i j =
      if j ∈ delaunayNeighbors Q p i \ delaunayTwoHopNeighbors Q p i then
        -((1 - blockMat Jp i i)ᵀ * blockMat Jp i j +
          (blockMat Jp j i)ᵀ * (1 - blockMat Jp j j))
      else if j ∈ delaunayNeighbors Q p i ∩ delaunayTwoHopNeighbors Q p i then
        -((1 - blockMat Jp i i)ᵀ * blockMat Jp i j +
          (blockMat Jp j i)ᵀ * (1 - blockMat Jp j j)) +
          ∑ k ∈ delaunayNeighbors Q p i ∩ delaunayNeighbors Q p j,
            (blockMat Jp k i)ᵀ * blockMat Jp k j
      else
        0 := by
  classical
  simp [freshMatrixAc, hij, oneHopCrossTerm, twoHopCommonTerm]

/-- Block `(i, j)` of `delayedMatrixAc`. -/
theorem blockMat_delayedMatrixAc (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (Jp : JointMatrix d n) (i j : Fin n) :
    blockMat (delayedMatrixAc Q p Jp) i j =
      if j ∈ delaunayTwoHopNeighbors Q p i \ delaunayNeighbors Q p i then
        ∑ k ∈ delaunayNeighbors Q p i ∩ delaunayNeighbors Q p j,
          (blockMat Jp k i)ᵀ * blockMat Jp k j
      else
        0 := by
  classical
  simp [delayedMatrixAc, twoHopCommonTerm]

/-- Diagonal block of `freshMatrixAf`. -/
theorem blockMat_freshMatrixAf_diag (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (Jp : JointMatrix d n) (i : Fin n) :
    blockMat (freshMatrixAf Q p Jp) i i = blockMat ((1 - Jp)ᵀ * (1 - Jp)) i i := by
  classical
  simp [freshMatrixAf]

/-- Off-diagonal block (`i ≠ j`) of `freshMatrixAf`. -/
theorem blockMat_freshMatrixAf_of_ne (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (Jp : JointMatrix d n) {i j : Fin n} (hij : i ≠ j) :
    blockMat (freshMatrixAf Q p Jp) i j =
      if j ∈ delaunayNeighbors Q p i then
        -((1 - blockMat Jp i i)ᵀ * blockMat Jp i j +
          (blockMat Jp j i)ᵀ * (1 - blockMat Jp j j))
      else
        0 := by
  classical
  simp [freshMatrixAf, hij, oneHopCrossTerm]

/-- Block `(i, j)` of `delayedMatrixAf`. -/
theorem blockMat_delayedMatrixAf (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (Jp : JointMatrix d n) (i j : Fin n) :
    blockMat (delayedMatrixAf Q p Jp) i j =
      if j ∈ delaunayTwoHopNeighbors Q p i then
        ∑ k ∈ delaunayNeighbors Q p i ∩ delaunayNeighbors Q p j,
          (blockMat Jp k i)ᵀ * blockMat Jp k j
      else
        0 := by
  classical
  simp [delayedMatrixAf, twoHopCommonTerm]

/-- Off-diagonal (`i ≠ j`) block `(i, j)` of `freshMatrixAc` vanishes whenever
`j ∉ delaunayNeighbors Q p i`. -/
theorem blockMat_freshMatrixAc_eq_zero_of_not_mem (Q : Set (EuclideanSpace ℝ (Fin d)))
    (p : AgentConfig d n) (Jp : JointMatrix d n) {i j : Fin n} (hij : i ≠ j)
    (h1 : j ∉ delaunayNeighbors Q p i) :
    blockMat (freshMatrixAc Q p Jp) i j = 0 := by
  classical
  rw [blockMat_freshMatrixAc_of_ne Q p Jp hij]
  simp [h1]

/-- Block `(i, j)` of `delayedMatrixAc` vanishes whenever
`j ∉ delaunayTwoHopNeighbors Q p i \ delaunayNeighbors Q p i`. -/
theorem blockMat_delayedMatrixAc_eq_zero_of_not_mem (Q : Set (EuclideanSpace ℝ (Fin d)))
    (p : AgentConfig d n) (Jp : JointMatrix d n) {i j : Fin n}
    (h : j ∉ delaunayTwoHopNeighbors Q p i \ delaunayNeighbors Q p i) :
    blockMat (delayedMatrixAc Q p Jp) i j = 0 := by
  rw [blockMat_delayedMatrixAc, ite_eq_right h]

/-- Off-diagonal (`i ≠ j`) block `(i, j)` of `freshMatrixAf` vanishes whenever
`j ∉ delaunayNeighbors Q p i`. -/
theorem blockMat_freshMatrixAf_eq_zero_of_not_mem (Q : Set (EuclideanSpace ℝ (Fin d)))
    (p : AgentConfig d n) (Jp : JointMatrix d n) {i j : Fin n} (hij : i ≠ j)
    (h1 : j ∉ delaunayNeighbors Q p i) :
    blockMat (freshMatrixAf Q p Jp) i j = 0 := by
  rw [blockMat_freshMatrixAf_of_ne Q p Jp hij, ite_eq_right h1]

/-- Block `(i, j)` of `delayedMatrixAf` vanishes whenever
`j ∉ delaunayTwoHopNeighbors Q p i`. -/
theorem blockMat_delayedMatrixAf_eq_zero_of_not_mem (Q : Set (EuclideanSpace ℝ (Fin d)))
    (p : AgentConfig d n) (Jp : JointMatrix d n) {i j : Fin n}
    (h2 : j ∉ delaunayTwoHopNeighbors Q p i) :
    blockMat (delayedMatrixAf Q p Jp) i j = 0 := by
  rw [blockMat_delayedMatrixAf, ite_eq_right h2]

/-- Matrix splitting $\mathcal{A}^f + \mathcal{A}^d = (I - J_p)^\top (I - J_p)$
(Lemma `lem:gradient-decomp`). -/
theorem freshMatrixAc_add_delayedMatrixAc {Q : Set (EuclideanSpace ℝ (Fin d))}
    {p : AgentConfig d n} {Jp : JointMatrix d n} (hJp : IsDelaunaySparseJacobian Q p Jp) :
    freshMatrixAc Q p Jp + delayedMatrixAc Q p Jp = (1 - Jp)ᵀ * (1 - Jp) := by
  classical
  refine ext_blockMat fun i j ↦ ?_
  rw [blockMat_add]
  by_cases hij : i = j
  · subst hij
    simp [freshMatrixAc, delayedMatrixAc]
  · rw [blockEntries_normalMatrix_offDiag hJp hij]
    simp only [freshMatrixAc, delayedMatrixAc, blockMat_ofBlockMat, hij, ↓reduceIte,
      Finset.mem_sdiff, Finset.mem_inter, oneHopCrossTerm, twoHopCommonTerm]
    by_cases h1 : j ∈ delaunayNeighbors Q p i <;> by_cases h2 : j ∈ delaunayTwoHopNeighbors Q p i
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]

/-- Matrix splitting $\mathsf{A}^f + \mathsf{A}^d = (I - J_p)^\top (I - J_p)$
(Lemma `lem:gradient-decomp`). -/
theorem freshMatrixAf_add_delayedMatrixAf {Q : Set (EuclideanSpace ℝ (Fin d))}
    {p : AgentConfig d n} {Jp : JointMatrix d n} (hJp : IsDelaunaySparseJacobian Q p Jp) :
    freshMatrixAf Q p Jp + delayedMatrixAf Q p Jp = (1 - Jp)ᵀ * (1 - Jp) := by
  classical
  refine ext_blockMat fun i j ↦ ?_
  rw [blockMat_add]
  by_cases hij : i = j
  · subst hij
    simp [freshMatrixAf, delayedMatrixAf]
  · rw [blockEntries_normalMatrix_offDiag hJp hij]
    simp [freshMatrixAf, delayedMatrixAf, hij, oneHopCrossTerm, twoHopCommonTerm]

/-- First gradient decomposition $\nabla F(u) = \mathcal{A}^f u + \mathcal{A}^d u + b$
(Lemma `lem:gradient-decomp`). -/
theorem gradient_decomp_Ac {Q : Set (EuclideanSpace ℝ (Fin d))} {p : AgentConfig d n}
    {Jp : JointMatrix d n} (hJp : IsDelaunaySparseJacobian Q p Jp)
    (r u : JointState d n) :
    leastSquaresGrad (1 - Jp) r u =
      (freshMatrixAc Q p Jp).toEuclideanLin u +
        (delayedMatrixAc Q p Jp).toEuclideanLin u - (1 - Jp)ᵀ.toEuclideanLin r := by
  rw [leastSquaresGrad_eq_normal_sub, ← freshMatrixAc_add_delayedMatrixAc hJp,
    map_add, LinearMap.add_apply]

/-- Second gradient decomposition $\nabla F(u) = \mathsf{A}^f u + \mathsf{A}^d u + b$
(Lemma `lem:gradient-decomp`). -/
theorem gradient_decomp_Af {Q : Set (EuclideanSpace ℝ (Fin d))} {p : AgentConfig d n}
    {Jp : JointMatrix d n} (hJp : IsDelaunaySparseJacobian Q p Jp)
    (r u : JointState d n) :
    leastSquaresGrad (1 - Jp) r u =
      (freshMatrixAf Q p Jp).toEuclideanLin u +
        (delayedMatrixAf Q p Jp).toEuclideanLin u - (1 - Jp)ᵀ.toEuclideanLin r := by
  rw [leastSquaresGrad_eq_normal_sub, ← freshMatrixAf_add_delayedMatrixAf hJp,
    map_add, LinearMap.add_apply]

/-- Symmetry of the fresh matrix $\mathcal{A}^f$. -/
theorem isSymm_freshMatrixAc (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (Jp : JointMatrix d n) :
    (freshMatrixAc Q p Jp).IsSymm := by
  classical
  refine isSymm_ofBlockMat fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← blockMat_transpose, (isSymm_normalMatrix Jp).eq]
  · have hji : j ≠ i := Ne.symm hij
    have h1 : (i ∈ delaunayNeighbors Q p j) ↔ (j ∈ delaunayNeighbors Q p i) :=
      delaunayNeighbors_symm
    have h2 : (i ∈ delaunayTwoHopNeighbors Q p j) ↔ (j ∈ delaunayTwoHopNeighbors Q p i) :=
      delaunayTwoHopNeighbors_symm
    simp only [hij, hji, ↓reduceIte, Finset.mem_sdiff, Finset.mem_inter, h1, h2]
    split_ifs
    · exact oneHopCrossTerm_transpose Jp i j
    · rw [Matrix.transpose_add, oneHopCrossTerm_transpose, twoHopCommonTerm_transpose]
    · exact Matrix.transpose_zero

/-- Symmetry of the delayed matrix $\mathcal{A}^d$. -/
theorem isSymm_delayedMatrixAc (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (Jp : JointMatrix d n) :
    (delayedMatrixAc Q p Jp).IsSymm := by
  classical
  refine isSymm_ofBlockMat fun i j ↦ ?_
  have h1 : (i ∈ delaunayNeighbors Q p j) ↔ (j ∈ delaunayNeighbors Q p i) :=
    delaunayNeighbors_symm
  have h2 : (i ∈ delaunayTwoHopNeighbors Q p j) ↔ (j ∈ delaunayTwoHopNeighbors Q p i) :=
    delaunayTwoHopNeighbors_symm
  simp only [Finset.mem_sdiff, h1, h2]
  split_ifs
  · exact twoHopCommonTerm_transpose Q p Jp i j
  · exact Matrix.transpose_zero

/-- Symmetry of the fresh matrix $\mathsf{A}^f$. -/
theorem isSymm_freshMatrixAf (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (Jp : JointMatrix d n) :
    (freshMatrixAf Q p Jp).IsSymm := by
  classical
  refine isSymm_ofBlockMat fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← blockMat_transpose, (isSymm_normalMatrix Jp).eq]
  · have hji : j ≠ i := Ne.symm hij
    have h1 : (i ∈ delaunayNeighbors Q p j) ↔ (j ∈ delaunayNeighbors Q p i) :=
      delaunayNeighbors_symm
    simp only [hij, hji, ↓reduceIte, h1]
    split_ifs
    · exact oneHopCrossTerm_transpose Jp i j
    · exact Matrix.transpose_zero

/-- Symmetry of the delayed matrix $\mathsf{A}^d$. -/
theorem isSymm_delayedMatrixAf (Q : Set (EuclideanSpace ℝ (Fin d))) (p : AgentConfig d n)
    (Jp : JointMatrix d n) :
    (delayedMatrixAf Q p Jp).IsSymm := by
  classical
  refine isSymm_ofBlockMat fun i j ↦ ?_
  have h2 : (i ∈ delaunayTwoHopNeighbors Q p j) ↔ (j ∈ delaunayTwoHopNeighbors Q p i) :=
    delaunayTwoHopNeighbors_symm
  simp only [h2]
  split_ifs
  · exact twoHopCommonTerm_transpose Q p Jp i j
  · exact Matrix.transpose_zero

/-- Distributed 1-hop evaluation of $\mathcal{A}^f u$: agent `i`'s block depends only on `u_i`
and `u_j` for `j ∈ delaunayNeighbors Q p i`. -/
theorem blockVec_freshMatrixAc_mulVec (Q : Set (EuclideanSpace ℝ (Fin d)))
    (p : AgentConfig d n) (Jp : JointMatrix d n) (u : JointState d n) (i : Fin n) :
    blockVec ((freshMatrixAc Q p Jp).toEuclideanLin u) i =
      (blockMat (freshMatrixAc Q p Jp) i i).toEuclideanLin (blockVec u i) +
        ∑ j ∈ delaunayNeighbors Q p i,
          (blockMat (freshMatrixAc Q p Jp) i j).toEuclideanLin (blockVec u j) := by
  rw [blockVec_toEuclideanLin]
  refine sum_eq_diag_add_sum_delaunayNeighbors Q p i
    (fun j ↦ (blockMat (freshMatrixAc Q p Jp) i j).toEuclideanLin (blockVec u j)) ?_
  intro j hij h1
  rw [blockMat_freshMatrixAc_eq_zero_of_not_mem Q p Jp hij.symm h1, map_zero, LinearMap.zero_apply]

/-- Distributed evaluation of $\mathcal{A}^d u$: agent `i`'s block depends only on `u_j` for
`j ∈ delaunayTwoHopNeighbors Q p i \ delaunayNeighbors Q p i`. -/
theorem blockVec_delayedMatrixAc_mulVec (Q : Set (EuclideanSpace ℝ (Fin d)))
    (p : AgentConfig d n) (Jp : JointMatrix d n) (u : JointState d n) (i : Fin n) :
    blockVec ((delayedMatrixAc Q p Jp).toEuclideanLin u) i =
      ∑ j ∈ delaunayTwoHopNeighbors Q p i \ delaunayNeighbors Q p i,
        (blockMat (delayedMatrixAc Q p Jp) i j).toEuclideanLin (blockVec u j) := by
  rw [blockVec_toEuclideanLin]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro j _ hj
  rw [blockMat_delayedMatrixAc_eq_zero_of_not_mem Q p Jp hj, map_zero, LinearMap.zero_apply]

/-- Distributed 1-hop evaluation of $\mathsf{A}^f u$: agent `i`'s block depends only on `u_i`
and `u_j` for `j ∈ delaunayNeighbors Q p i`. -/
theorem blockVec_freshMatrixAf_mulVec (Q : Set (EuclideanSpace ℝ (Fin d)))
    (p : AgentConfig d n) (Jp : JointMatrix d n) (u : JointState d n) (i : Fin n) :
    blockVec ((freshMatrixAf Q p Jp).toEuclideanLin u) i =
      (blockMat (freshMatrixAf Q p Jp) i i).toEuclideanLin (blockVec u i) +
        ∑ j ∈ delaunayNeighbors Q p i,
          (blockMat (freshMatrixAf Q p Jp) i j).toEuclideanLin (blockVec u j) := by
  rw [blockVec_toEuclideanLin]
  refine sum_eq_diag_add_sum_delaunayNeighbors Q p i
    (fun j ↦ (blockMat (freshMatrixAf Q p Jp) i j).toEuclideanLin (blockVec u j)) ?_
  intro j hij h1
  rw [blockMat_freshMatrixAf_eq_zero_of_not_mem Q p Jp hij.symm h1, map_zero, LinearMap.zero_apply]

/-- Distributed evaluation of $\mathsf{A}^d u$: agent `i`'s block depends only on `u_j` for
`j ∈ delaunayTwoHopNeighbors Q p i`. -/
theorem blockVec_delayedMatrixAf_mulVec (Q : Set (EuclideanSpace ℝ (Fin d)))
    (p : AgentConfig d n) (Jp : JointMatrix d n) (u : JointState d n) (i : Fin n) :
    blockVec ((delayedMatrixAf Q p Jp).toEuclideanLin u) i =
      ∑ j ∈ delaunayTwoHopNeighbors Q p i,
        (blockMat (delayedMatrixAf Q p Jp) i j).toEuclideanLin (blockVec u j) := by
  rw [blockVec_toEuclideanLin]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro j _ hj
  rw [blockMat_delayedMatrixAf_eq_zero_of_not_mem Q p Jp hj, map_zero, LinearMap.zero_apply]

/-- Distributed 2-hop block evaluation of $A u$ for $A = (I - J_p)^\top (I - J_p)$
(`arxiv.tex` lines 785–806, proof of Lemma `lem:block-entries`). -/
theorem blockVec_normalMatrix_mulVec {Q : Set (EuclideanSpace ℝ (Fin d))}
    {p : AgentConfig d n} {Jp : JointMatrix d n} (hJp : IsDelaunaySparseJacobian Q p Jp)
    (u : JointState d n) (i : Fin n) :
    blockVec (((1 - Jp)ᵀ * (1 - Jp)).toEuclideanLin u) i =
      ((1 - blockMat Jp i i)ᵀ * (1 - blockMat Jp i i) +
        ∑ j ∈ delaunayNeighbors Q p i,
          (blockMat Jp j i)ᵀ * blockMat Jp j i).toEuclideanLin (blockVec u i) -
      ∑ j ∈ delaunayNeighbors Q p i,
        ((1 - blockMat Jp i i)ᵀ * blockMat Jp i j +
          (blockMat Jp j i)ᵀ * (1 - blockMat Jp j j)).toEuclideanLin (blockVec u j) +
      ∑ j ∈ delaunayTwoHopNeighbors Q p i,
        (∑ k ∈ delaunayNeighbors Q p i ∩ delaunayNeighbors Q p j,
          (blockMat Jp k i)ᵀ * blockMat Jp k j).toEuclideanLin (blockVec u j) := by
  classical
  rw [← freshMatrixAf_add_delayedMatrixAf hJp, map_add, LinearMap.add_apply, blockVec_add,
    blockVec_freshMatrixAf_mulVec, blockVec_delayedMatrixAf_mulVec,
    blockMat_freshMatrixAf_diag, blockEntries_normalMatrix_diag hJp]
  congr 1
  · conv_rhs => rw [sub_eq_add_neg]
    rw [← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := (mem_delaunayNeighbors_iff.mp hj).1
    rw [blockMat_freshMatrixAf_of_ne Q p Jp hji.symm]
    simp [hj]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [blockMat_delayedMatrixAf]
    simp [hj]

end GradientDecompositions

section CentroidJacobianSparsity

variable {d n : ℕ}

/-- First-principles invariance of non-neighbor Voronoi cells: when `Q` is compact and convex,
`p` is injective with `p i ∈ Q`, `i ≠ j`, and `j ∉ delaunayNeighbors Q p i`, perturbing `p j`
within a sufficiently small open ball leaves `voronoiRegion Q p i` unchanged. -/
theorem voronoiRegion_update_eq_of_not_mem_delaunayNeighbors
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ_compact : IsCompact Q) (hQ_conv : Convex ℝ Q)
    {p : AgentConfig d n} (hp : Function.Injective p) {i j : Fin n}
    (hpi : p i ∈ Q) (hij : i ≠ j) (hj : j ∉ delaunayNeighbors Q p i) :
    ∃ r > (0 : ℝ), ∀ x ∈ Metric.ball (p j) r,
      voronoiRegion Q (Function.update p j x) i = voronoiRegion Q p i := by
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    {q ∈ Q | ∀ k : Fin n, k ≠ i → k ≠ j → ‖q - p i‖ ≤ ‖q - p k‖}
  have hK_eq : K =
      Q ∩ ⋂ (k : Fin n) (_ : k ≠ i) (_ : k ≠ j), Metric.bisectorHalfSpace (p i) (p k) := by
    ext q
    simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      ← Metric.dist_le_dist_iff_mem_bisectorHalfSpace, dist_eq_norm]
  have hK_compact : IsCompact K := by
    rw [hK_eq]
    refine hQ_compact.inter_right ?_
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      Metric.isClosed_bisectorHalfSpace (p i) (p k)
  have hK_conv : Convex ℝ K := by
    rw [hK_eq]
    refine hQ_conv.inter ?_
    exact convex_iInter fun k ↦ convex_iInter fun _ ↦ convex_iInter fun _ ↦
      Metric.convex_bisectorHalfSpace (p i) (p k)
  have hpi_K : p i ∈ K := by
    refine ⟨hpi, fun k _ _ ↦ ?_⟩
    rw [sub_self, norm_zero]
    exact norm_nonneg _
  have hK_ne : K.Nonempty := ⟨p i, hpi_K⟩
  have hK_strict : ∀ q ∈ K, ‖q - p i‖ < ‖q - p j‖ := by
    intro q hq
    by_contra! hle
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun θ ↦ (1 - θ) • p i + θ • q
    let g : ℝ → ℝ := fun θ ↦ ‖γ θ - p i‖ - ‖γ θ - p j‖
    have hg_cont : Continuous g := by fun_prop
    have hg0 : g 0 < 0 := by
      have hγ0 : γ 0 = p i := by simp [γ]
      dsimp [g]
      rw [hγ0, sub_self, norm_zero, zero_sub, neg_lt_zero, norm_sub_pos_iff]
      exact hp.ne hij
    have hg1 : 0 ≤ g 1 := by
      have hγ1 : γ 1 = q := by simp [γ]
      dsimp [g]
      rw [hγ1]
      exact sub_nonneg.mpr hle
    have hmem_Icc : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨hg0.le, hg1⟩
    obtain ⟨θ, hθ, hgθ⟩ :=
      intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont.continuousOn hmem_Icc
    let qθ : EuclideanSpace ℝ (Fin d) := γ θ
    have hqθ_K : qθ ∈ K :=
      hK_conv hpi_K hq (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
    have hqθ_eq : ‖qθ - p i‖ = ‖qθ - p j‖ := sub_eq_zero.mp hgθ
    have hqθ_Vi : qθ ∈ voronoiRegion Q p i := by
      rw [mem_voronoiRegion_iff]
      refine ⟨hqθ_K.1, fun k hki ↦ ?_⟩
      by_cases hkj : k = j
      · subst hkj
        exact hqθ_eq.le
      · exact hqθ_K.2 k hki hkj
    have hqθ_Vj : qθ ∈ voronoiRegion Q p j := by
      rw [mem_voronoiRegion_iff]
      refine ⟨hqθ_K.1, fun k hkj ↦ ?_⟩
      by_cases hki : k = i
      · subst hki
        exact hqθ_eq.symm.le
      · rw [← hqθ_eq]
        exact hqθ_K.2 k hki hkj
    exact hj (mem_delaunayNeighbors_iff.mpr ⟨hij.symm, ⟨qθ, hqθ_Vi, hqθ_Vj⟩⟩)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦ ‖q - p j‖ - ‖q - p i‖
  have hf_cont : Continuous f := by fun_prop
  obtain ⟨q₀, hq₀_K, hq₀_min⟩ := hK_compact.exists_isMinOn hK_ne hf_cont.continuousOn
  let r : ℝ := f q₀
  have hr_pos : 0 < r := sub_pos.mpr (hK_strict q₀ hq₀_K)
  refine ⟨r, hr_pos, fun x hx ↦ ?_⟩
  have hx_norm : ‖x - p j‖ < r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  ext q
  simp only [mem_voronoiRegion_iff]
  constructor
  · rintro ⟨hqQ, hq_upd⟩
    have hqK : q ∈ K := by
      refine ⟨hqQ, fun k hki hkj ↦ ?_⟩
      simpa [Function.update_of_ne hij, Function.update_of_ne hkj] using hq_upd k hki
    refine ⟨hqQ, fun k hki ↦ ?_⟩
    by_cases hkj : k = j
    · subst hkj
      exact (hK_strict q hqK).le
    · exact hqK.2 k hki hkj
  · rintro ⟨hqQ, hq_orig⟩
    have hqK : q ∈ K := ⟨hqQ, fun k hki _ ↦ hq_orig k hki⟩
    have hr_le : r ≤ ‖q - p j‖ - ‖q - p i‖ := hq₀_min hqK
    refine ⟨hqQ, fun k hki ↦ ?_⟩
    rw [Function.update_of_ne hij]
    by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self]
      have htri : ‖q - p k‖ ≤ ‖q - x‖ + ‖x - p k‖ := by
        calc ‖q - p k‖ = ‖(q - x) + (x - p k)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖q - x‖ + ‖x - p k‖ := norm_add_le _ _
      linarith
    · rw [Function.update_of_ne hkj]
      exact hq_orig k hki

/-- Local constancy of the Voronoi centroid `voronoiCentroid Q ϕ (Function.update p j x) t i`
around `x = p j` whenever `i ≠ j` and `j ∉ delaunayNeighbors Q p i`. -/
theorem voronoiCentroid_update_eq_of_not_mem_delaunayNeighbors
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ_compact : IsCompact Q) (hQ_conv : Convex ℝ Q)
    {p : AgentConfig d n} (hp : Function.Injective p) {i j : Fin n}
    (hpi : p i ∈ Q) (hij : i ≠ j) (hj : j ∉ delaunayNeighbors Q p i)
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) :
    ∃ r > (0 : ℝ), ∀ x ∈ Metric.ball (p j) r,
      voronoiCentroid Q ϕ (Function.update p j x) t i = voronoiCentroid Q ϕ p t i := by
  obtain ⟨r, hr_pos, hr⟩ :=
    voronoiRegion_update_eq_of_not_mem_delaunayNeighbors hQ_compact hQ_conv hp hpi hij hj
  refine ⟨r, hr_pos, fun x hx ↦ ?_⟩
  have hreg : voronoiRegion Q (Function.update p j x) i = voronoiRegion Q p i := hr x hx
  have hmass : voronoiMass Q ϕ (Function.update p j x) t i = voronoiMass Q ϕ p t i := by
    change (∫ q in voronoiRegion Q (Function.update p j x) i, ϕ q t) =
      ∫ q in voronoiRegion Q p i, ϕ q t
    rw [hreg]
  change (voronoiMass Q ϕ (Function.update p j x) t i)⁻¹ •
      ∫ q in voronoiRegion Q (Function.update p j x) i, ϕ q t • q =
    (voronoiMass Q ϕ p t i)⁻¹ • ∫ q in voronoiRegion Q p i, ϕ q t • q
  rw [hmass, hreg]

/-- Zero partial Fréchet derivative of the Voronoi centroid $c_i(p, t)$ with respect to a
non-neighbor agent position $p_j$ (`i ≠ j`, `j ∉ delaunayNeighbors Q p i`). -/
theorem hasFDerivAt_voronoiCentroid_update_eq_zero_of_not_mem_delaunayNeighbors
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ_compact : IsCompact Q) (hQ_conv : Convex ℝ Q)
    {p : AgentConfig d n} (hp : Function.Injective p) {i j : Fin n}
    (hpi : p i ∈ Q) (hij : i ≠ j) (hj : j ∉ delaunayNeighbors Q p i)
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) :
    HasFDerivAt (fun x ↦ voronoiCentroid Q ϕ (Function.update p j x) t i)
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (p j) := by
  obtain ⟨r, hr_pos, hr⟩ :=
    voronoiCentroid_update_eq_of_not_mem_delaunayNeighbors hQ_compact hQ_conv hp hpi hij hj ϕ t
  have hev : (fun x ↦ voronoiCentroid Q ϕ (Function.update p j x) t i) =ᶠ[nhds (p j)]
      fun _ ↦ voronoiCentroid Q ϕ p t i :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (p j) hr_pos) hr
  exact (hasFDerivAt_const (voronoiCentroid Q ϕ p t i) (p j)).congr_of_eventuallyEq hev

/-- Vanishing of `fderiv ℝ` of the Voronoi centroid $c_i(p, t)$ with respect to a non-neighbor
agent position $p_j$ (`i ≠ j`, `j ∉ delaunayNeighbors Q p i`). -/
theorem fderiv_voronoiCentroid_update_eq_zero_of_not_mem_delaunayNeighbors
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ_compact : IsCompact Q) (hQ_conv : Convex ℝ Q)
    {p : AgentConfig d n} (hp : Function.Injective p) {i j : Fin n}
    (hpi : p i ∈ Q) (hij : i ≠ j) (hj : j ∉ delaunayNeighbors Q p i)
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) :
    fderiv ℝ (fun x ↦ voronoiCentroid Q ϕ (Function.update p j x) t i) (p j) = 0 :=
  (hasFDerivAt_voronoiCentroid_update_eq_zero_of_not_mem_delaunayNeighbors
    hQ_compact hQ_conv hp hpi hij hj ϕ t).fderiv

/-- First-principles verification of `IsDelaunaySparseJacobian`: if `Q` is compact and convex,
`p` is injective with all positions in `Q`, and each `(i, j)` block of `Jp` agrees with the
partial Fréchet derivative of `voronoiCentroid` wrt `p j`, then `Jp` is 1-hop Delaunay sparse. -/
theorem isDelaunaySparseJacobian_of_voronoiCentroid
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ_compact : IsCompact Q) (hQ_conv : Convex ℝ Q)
    {p : AgentConfig d n} (hp : Function.Injective p) (hpQ : ∀ i : Fin n, p i ∈ Q)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {t : ℝ} {Jp : JointMatrix d n}
    (hJp : ∀ (i j : Fin n) (v : EuclideanSpace ℝ (Fin d)),
      (blockMat Jp i j).toEuclideanLin v =
        fderiv ℝ (fun x ↦ voronoiCentroid Q ϕ (Function.update p j x) t i) (p j) v) :
    IsDelaunaySparseJacobian Q p Jp := by
  intro i j hij hj
  rw [← Matrix.toEuclideanLin.map_eq_zero_iff]
  ext1 v
  rw [hJp i j v,
    fderiv_voronoiCentroid_update_eq_zero_of_not_mem_delaunayNeighbors
      hQ_compact hQ_conv hp (hpQ i) hij hj ϕ t]
  rfl

end CentroidJacobianSparsity

end Papers.arxiv_2512_02163
