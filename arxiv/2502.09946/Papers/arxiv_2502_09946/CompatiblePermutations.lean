module

/- Source paper attribution (adapted work):
Hai Jin, "Graded automorphisms of quantum affine spaces",
arXiv:2502.09946 (https://arxiv.org/abs/2502.09946),
Proc. Amer. Math. Soc. (2025), DOI: https://doi.org/10.1090/proc/17093.
Copyright © 2025 Hai Jin.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Distributed without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author is implied. -/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Order.Partition.Finpartition

/-!
# Compatible Permutations and Block Decomposition

This module formalizes skeleton permutations, permutation matrices, compatible permutations,
row-equality block decompositions, and invariant compatible permutations for an `n × n` parameter
matrix `q : Matrix (Fin n) (Fin n) k`.

For `m : Matrix (Fin n) (Fin n) k`, `skeletonSet m` consists of permutations
`π : Equiv.Perm (Fin n)` satisfying `m (π i) i ≠ 0` for all `i : Fin n`; over any nontrivial
commutative ring, every invertible matrix admits a skeleton permutation. Each `π` is represented by
`permMatrix k π` with `(i, j)`-entry `1` when `i = π j` and `0` otherwise, defining an injective
group homomorphism `permMatrixGL k : Equiv.Perm (Fin n) →* GL (Fin n) k` over any nontrivial
semiring with `skeletonSet (permMatrix k π) = {π}`.

For `q : Matrix (Fin n) (Fin n) k`, `compatiblePermSubgroup q` is the subgroup of permutations
satisfying `q (π i) (π j) = q i j` for all `i, j`. Row equality partitions `Fin n` into blocks
`block q i`, forming a `Finpartition` and quotient `blockQuotient q`. Compatible permutations act
on `blockQuotient q` via `compatiblePermToBlockQuotientPerm q`, whose kernel is the normal subgroup
`invariantPermSubgroup q` of invariant compatible permutations.

## Main declarations

* `QuantumAffineSpace.skeletonSet`, `QuantumAffineSpace.exists_mem_skeletonSet`: skeleton
  permutations and their existence for invertible matrices over nontrivial commutative rings.
* `QuantumAffineSpace.permMatrix`, `QuantumAffineSpace.permMatrixGL`,
  `QuantumAffineSpace.skeletonSet_permMatrix`: the permutation matrix `(r_π)_{ij} = δ_{i, π(j)}`,
  its group homomorphism into `GL (Fin n) k`, and its singleton skeleton set.
* `QuantumAffineSpace.IsCompatiblePerm`, `QuantumAffineSpace.compatiblePermSubgroup`: compatible
  permutations preserving `q` under simultaneous row and column relabeling.
* `QuantumAffineSpace.block`, `QuantumAffineSpace.blockSetoid`, `QuantumAffineSpace.blockQuotient`,
  `QuantumAffineSpace.blockOfQuotient`, `QuantumAffineSpace.blockCount`,
  `QuantumAffineSpace.blockPartition`, `QuantumAffineSpace.blockDecompEquiv`: row-equality block
  decomposition of `Fin n` determined by `q`.
* `QuantumAffineSpace.block_eq_tfae`, `QuantumAffineSpace.image_block_eq_block_apply`,
  `QuantumAffineSpace.compatiblePermToBlockQuotientPerm`: action of compatible permutations on
  blocks and on `blockQuotient q`.
* `QuantumAffineSpace.IsInvariantCompatiblePerm`, `QuantumAffineSpace.invariantPermSubgroup`,
  `QuantumAffineSpace.instNormalInvariantPermSubgroup`,
  `QuantumAffineSpace.invariantPermSubgroup_eq_ker`: invariant compatible permutations and their
  normality in `compatiblePermSubgroup q`.
* `QuantumAffineSpace.exampleMatrixQ1`, `QuantumAffineSpace.exampleMatrixQ2`,
  `QuantumAffineSpace.compatiblePermSubgroup_exampleMatrixQ1`,
  `QuantumAffineSpace.compatiblePermSubgroup_exampleMatrixQ2`: explicit `3 × 3` compatible
  permutation group calculations.

## Source correspondence

* `\label{skeleton}`: `QuantumAffineSpace.skeletonSet`,
  `QuantumAffineSpace.exists_mem_skeletonSet`, `QuantumAffineSpace.permMatrix`,
  `QuantumAffineSpace.skeletonSet_permMatrix`.
* `\label{defcp}`: `QuantumAffineSpace.IsCompatiblePerm`,
  `QuantumAffineSpace.compatiblePermSubgroup`.
* Examples (compatible permutations for `q₁`, `q₂` on `k³`):
  `QuantumAffineSpace.exampleMatrixQ1`, `QuantumAffineSpace.exampleMatrixQ2`,
  `QuantumAffineSpace.compatiblePermSubgroup_exampleMatrixQ1`,
  `QuantumAffineSpace.compatiblePermSubgroup_exampleMatrixQ2`.
* `\label{defblock}`: `QuantumAffineSpace.block`, `QuantumAffineSpace.blockSetoid`,
  `QuantumAffineSpace.blockQuotient`, `QuantumAffineSpace.blockOfQuotient`,
  `QuantumAffineSpace.blockCount`, `QuantumAffineSpace.blockPartition`.
* `\label{remarkpar}`: `QuantumAffineSpace.block_eq_block_iff_row`.
* `\label{lemmablock}`: `QuantumAffineSpace.block_perm_eq_iff`,
  `QuantumAffineSpace.block_eq_tfae`.
* `\label{corpi}`: `QuantumAffineSpace.image_block_eq_block_apply`,
  `QuantumAffineSpace.compatiblePermToBlockQuotientPerm`.
* `\label{defip}`: `QuantumAffineSpace.IsInvariantCompatiblePerm`,
  `QuantumAffineSpace.invariantPermSubgroup`.
* `\label{lemmaiq}`: `QuantumAffineSpace.instNormalInvariantPermSubgroup`,
  `QuantumAffineSpace.invariantPermSubgroup_eq_ker`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace QuantumAffineSpace

section Skeleton

variable {n : ℕ} {k : Type*}

section Zero

variable [Zero k]

/-- The set of skeleton permutations of an `n × n` matrix `m`: permutations `π` of `Fin n` such
that `m (π i) i ≠ 0` for every `i : Fin n`. -/
def skeletonSet (m : Matrix (Fin n) (Fin n) k) : Set (Equiv.Perm (Fin n)) :=
  {π | ∀ i : Fin n, m (π i) i ≠ 0}

theorem skeletonSet_def (m : Matrix (Fin n) (Fin n) k) :
    skeletonSet m = {π | ∀ i : Fin n, m (π i) i ≠ 0} := by rfl

@[simp, grind =]
theorem mem_skeletonSet_iff {m : Matrix (Fin n) (Fin n) k} {π : Equiv.Perm (Fin n)} :
    π ∈ skeletonSet m ↔ ∀ i : Fin n, m (π i) i ≠ 0 := by rfl

/-- A permutation `π` is a skeleton permutation of `mᵀ` if and only if `π⁻¹` is a skeleton
permutation of `m`. -/
theorem mem_skeletonSet_transpose_iff {m : Matrix (Fin n) (Fin n) k} {π : Equiv.Perm (Fin n)} :
    π ∈ skeletonSet mᵀ ↔ π⁻¹ ∈ skeletonSet m := by
  simp only [mem_skeletonSet_iff, Matrix.transpose_apply]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using h (π⁻¹ i)
  · simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h (π i)

end Zero

section CommRing

variable [CommRing k]

/-- Any `n × n` matrix over a commutative ring with nonzero determinant admits a skeleton
permutation. -/
theorem exists_mem_skeletonSet_of_det_ne_zero {m : Matrix (Fin n) (Fin n) k} (hm : m.det ≠ 0) :
    ∃ π : Equiv.Perm (Fin n), π ∈ skeletonSet m := by
  rw [Matrix.det_apply] at hm
  obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  refine ⟨π, fun i hi ↦ hπ ?_⟩
  rw [Finset.prod_eq_zero (f := fun j ↦ m (π j) j) (Finset.mem_univ i) hi, smul_zero]

/-- Every invertible `n × n` matrix over a nontrivial commutative ring admits a skeleton
permutation. -/
theorem exists_mem_skeletonSet [Nontrivial k] (m : GL (Fin n) k) :
    ∃ π : Equiv.Perm (Fin n), π ∈ skeletonSet m.val :=
  exists_mem_skeletonSet_of_det_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero m)

end CommRing

end Skeleton

section PermMatrix

variable {n : ℕ} {k : Type*}

section ZeroOne

variable [Zero k] [One k]

variable (k) in
/-- The permutation matrix `r_π` associated to `π : Equiv.Perm (Fin n)`, defined entrywise by
`(permMatrix k π) i j = 1` if `i = π j` and `0` otherwise. -/
def permMatrix (π : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j ↦ if i = π j then 1 else 0

theorem permMatrix_def (π : Equiv.Perm (Fin n)) :
    permMatrix k π = Matrix.of fun i j ↦ if i = π j then 1 else 0 := by rfl

@[simp, grind =]
theorem permMatrix_apply (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMatrix k π i j = if i = π j then 1 else 0 := by rfl

theorem permMatrix_apply_self (π : Equiv.Perm (Fin n)) (j : Fin n) :
    permMatrix k π (π j) j = 1 := by simp

theorem permMatrix_apply_of_ne {π : Equiv.Perm (Fin n)} {i j : Fin n} (h : i ≠ π j) :
    permMatrix k π i j = 0 := by simp [h]

/-- `permMatrix k π` equals Mathlib's permutation matrix `π⁻¹.permMatrix k`. -/
theorem permMatrix_eq_inv_permMatrix (π : Equiv.Perm (Fin n)) :
    permMatrix k π = π⁻¹.permMatrix k := by
  ext i j
  rw [permMatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp only [Option.mem_def, Option.some.injEq, Equiv.Perm.eq_inv_iff_eq, eq_comm]

@[simp]
theorem permMatrix_one : permMatrix k (1 : Equiv.Perm (Fin n)) = 1 := by
  rw [permMatrix_eq_inv_permMatrix, inv_one, Matrix.permMatrix_one]

@[simp]
theorem permMatrix_transpose (π : Equiv.Perm (Fin n)) :
    (permMatrix k π)ᵀ = permMatrix k π⁻¹ := by
  rw [permMatrix_eq_inv_permMatrix, permMatrix_eq_inv_permMatrix, Matrix.transpose_permMatrix]

/-- Over a type with `0 ≠ 1`, distinct permutations yield distinct permutation matrices. -/
theorem permMatrix_injective [NeZero (1 : k)] : Function.Injective (permMatrix (n := n) k) := by
  intro π σ h
  refine Equiv.ext fun j ↦ ?_
  have hj := congr_fun (congr_fun h (π j)) j
  simp only [permMatrix_apply, ↓reduceIte] at hj
  by_contra hne
  simp only [hne, ↓reduceIte] at hj
  exact NeZero.ne (1 : k) hj

/-- Over a type with `0 ≠ 1`, the unique skeleton permutation of `permMatrix k π` is `π`. -/
@[simp]
theorem skeletonSet_permMatrix [NeZero (1 : k)] (π : Equiv.Perm (Fin n)) :
    skeletonSet (permMatrix k π) = {π} := by
  ext σ
  simp only [mem_skeletonSet_iff, permMatrix_apply, Set.mem_singleton_iff, Equiv.Perm.ext_iff]
  refine forall_congr' fun i ↦ ?_
  by_cases h : σ i = π i <;> simp [h, NeZero.ne (1 : k)]

end ZeroOne

section NonAssocSemiring

variable [NonAssocSemiring k]

/-- `permMatrix k π` coincides with Mathlib's bundled homomorphism `Matrix.permMatrixHom π`. -/
theorem permMatrix_eq_permMatrixHom (π : Equiv.Perm (Fin n)) :
    permMatrix k π = Matrix.permMatrixHom (R := k) π := by
  rw [permMatrix_eq_inv_permMatrix, Matrix.permMatrixHom_apply]

@[simp]
theorem permMatrix_mul (π σ : Equiv.Perm (Fin n)) :
    permMatrix k π * permMatrix k σ = permMatrix k (π * σ) := by
  simp only [permMatrix_eq_permMatrixHom, map_mul]

theorem permMatrix_mul_inv (π : Equiv.Perm (Fin n)) :
    permMatrix k π * permMatrix k π⁻¹ = 1 := by
  rw [permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem permMatrix_inv_mul (π : Equiv.Perm (Fin n)) :
    permMatrix k π⁻¹ * permMatrix k π = 1 := by
  rw [permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- Left multiplication by `permMatrix k π` permutes rows by `π⁻¹`. -/
@[simp]
theorem permMatrix_mul_matrix_apply (π : Equiv.Perm (Fin n))
    (m : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (permMatrix k π * m) i j = m (π⁻¹ i) j := by
  rw [permMatrix_eq_inv_permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    Matrix.submatrix_apply, id_eq]

/-- Left multiplication by `permMatrix k π⁻¹` permutes rows by `π`. -/
theorem permMatrix_inv_mul_matrix_apply (π : Equiv.Perm (Fin n))
    (m : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (permMatrix k π⁻¹ * m) i j = m (π i) j := by
  rw [permMatrix_mul_matrix_apply, inv_inv]

/-- Right multiplication by `permMatrix k π` permutes columns by `π`. -/
@[simp]
theorem matrix_mul_permMatrix_apply (m : Matrix (Fin n) (Fin n) k)
    (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    (m * permMatrix k π) i j = m i (π j) := by
  rw [permMatrix_eq_inv_permMatrix, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv,
    Matrix.submatrix_apply, id_eq]
  rfl

/-- Right multiplication by `permMatrix k π⁻¹` permutes columns by `π⁻¹`. -/
theorem matrix_mul_permMatrix_inv_apply (m : Matrix (Fin n) (Fin n) k)
    (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    (m * permMatrix k π⁻¹) i j = m i (π⁻¹ j) := by
  rw [matrix_mul_permMatrix_apply]

end NonAssocSemiring

section Semiring

variable [Semiring k]

/-- Conjugating a matrix by `permMatrix k π` relabels both rows and columns by `π⁻¹`. -/
theorem permMatrix_mul_matrix_mul_permMatrix_inv_apply (π : Equiv.Perm (Fin n))
    (m : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (permMatrix k π * m * permMatrix k π⁻¹) i j = m (π⁻¹ i) (π⁻¹ j) := by
  rw [matrix_mul_permMatrix_apply, permMatrix_mul_matrix_apply]

/-- Conjugating a matrix by `permMatrix k π⁻¹` relabels both rows and columns by `π`. -/
theorem permMatrix_inv_mul_matrix_mul_permMatrix_apply (π : Equiv.Perm (Fin n))
    (m : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (permMatrix k π⁻¹ * m * permMatrix k π) i j = m (π i) (π j) := by
  rw [matrix_mul_permMatrix_apply, permMatrix_inv_mul_matrix_apply]

/-- Every permutation matrix over a semiring is a unit in `Matrix (Fin n) (Fin n) k`. -/
theorem isUnit_permMatrix (π : Equiv.Perm (Fin n)) : IsUnit (permMatrix k π) :=
  ⟨⟨permMatrix k π, permMatrix k π⁻¹, permMatrix_mul_inv π, permMatrix_inv_mul π⟩, rfl⟩

variable (k) in
/-- The group homomorphism sending each permutation `π : Equiv.Perm (Fin n)` to its permutation
matrix in `GL (Fin n) k`. -/
def permMatrixGL : Equiv.Perm (Fin n) →* GL (Fin n) k where
  toFun π := ⟨permMatrix k π, permMatrix k π⁻¹, permMatrix_mul_inv π, permMatrix_inv_mul π⟩
  map_one' := Units.ext permMatrix_one
  map_mul' π σ := Units.ext (permMatrix_mul π σ).symm

theorem permMatrixGL_def (π : Equiv.Perm (Fin n)) :
    permMatrixGL k π =
      ⟨permMatrix k π, permMatrix k π⁻¹, permMatrix_mul_inv π, permMatrix_inv_mul π⟩ := by rfl

@[simp, grind =]
theorem coe_permMatrixGL (π : Equiv.Perm (Fin n)) :
    (permMatrixGL k π : Matrix (Fin n) (Fin n) k) = permMatrix k π := by rfl

/-- Over a nontrivial semiring, the permutation-matrix homomorphism `permMatrixGL k` is
injective. -/
theorem permMatrixGL_injective [Nontrivial k] :
    Function.Injective (permMatrixGL (n := n) k) :=
  fun _ _ h ↦ permMatrix_injective (k := k) (congr_arg Units.val h)

end Semiring

section CommRing

variable [CommRing k]

/-- The determinant of `permMatrix k π` equals the sign of `π`. -/
@[simp]
theorem det_permMatrix (π : Equiv.Perm (Fin n)) :
    (permMatrix k π).det = Equiv.Perm.sign π := by
  rw [permMatrix_eq_inv_permMatrix, Matrix.det_permutation, map_inv, Int.units_inv_eq_self]

end CommRing

end PermMatrix

section CompatiblePerm

variable {n : ℕ} {k : Type*} {q : Matrix (Fin n) (Fin n) k} {π σ : Equiv.Perm (Fin n)}

/-- A permutation `π : Equiv.Perm (Fin n)` is compatible with `q : Matrix (Fin n) (Fin n) k` if
simultaneously permuting rows and columns by `π` preserves every entry of `q`. -/
def IsCompatiblePerm (q : Matrix (Fin n) (Fin n) k) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, q (π i) (π j) = q i j

@[simp, grind =]
theorem isCompatiblePerm_iff : IsCompatiblePerm q π ↔ ∀ i j : Fin n, q (π i) (π j) = q i j := by
  rfl

/-- `π` is compatible with `q` if and only if reindexing both indices of `q` by `π` fixes `q`. -/
theorem isCompatiblePerm_iff_submatrix_eq : IsCompatiblePerm q π ↔ q.submatrix π π = q := by
  simp only [isCompatiblePerm_iff, ← Matrix.ext_iff, Matrix.submatrix_apply]

theorem isCompatiblePerm_one (q : Matrix (Fin n) (Fin n) k) : IsCompatiblePerm q 1 :=
  fun _ _ ↦ rfl

/-- The product of two compatible permutations is compatible with `q`. -/
theorem IsCompatiblePerm.mul (hπ : IsCompatiblePerm q π) (hσ : IsCompatiblePerm q σ) :
    IsCompatiblePerm q (π * σ) :=
  fun i j ↦ (hπ (σ i) (σ j)).trans (hσ i j)

/-- The inverse of a compatible permutation is compatible with `q`. -/
theorem IsCompatiblePerm.inv (hπ : IsCompatiblePerm q π) : IsCompatiblePerm q π⁻¹ := by
  intro i j
  have h := hπ (π⁻¹ i) (π⁻¹ j)
  simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using h.symm

theorem isCompatiblePerm_inv_iff : IsCompatiblePerm q π⁻¹ ↔ IsCompatiblePerm q π :=
  ⟨fun h ↦ by simpa only [inv_inv] using h.inv, IsCompatiblePerm.inv⟩

/-- The subgroup `compatiblePermSubgroup q` of `Equiv.Perm (Fin n)` consisting of all permutations
compatible with `q`. -/
def compatiblePermSubgroup (q : Matrix (Fin n) (Fin n) k) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {π | IsCompatiblePerm q π}
  mul_mem' hπ hσ := hπ.mul hσ
  one_mem' := isCompatiblePerm_one q
  inv_mem' hπ := hπ.inv

theorem compatiblePermSubgroup_carrier (q : Matrix (Fin n) (Fin n) k) :
    (compatiblePermSubgroup q : Set (Equiv.Perm (Fin n))) = {π | IsCompatiblePerm q π} := by rfl

@[simp, grind =]
theorem mem_compatiblePermSubgroup_iff :
    π ∈ compatiblePermSubgroup q ↔ ∀ i j : Fin n, q (π i) (π j) = q i j := by rfl

theorem mem_compatiblePermSubgroup_iff_isCompatiblePerm :
    π ∈ compatiblePermSubgroup q ↔ IsCompatiblePerm q π := by rfl

theorem mem_compatiblePermSubgroup_iff_submatrix_eq :
    π ∈ compatiblePermSubgroup q ↔ q.submatrix π π = q :=
  isCompatiblePerm_iff_submatrix_eq

/-- For a compatible permutation `π`, `q (π⁻¹ i) j = q i (π j)`. -/
theorem apply_inv_left_of_mem_compatiblePermSubgroup
    (hπ : π ∈ compatiblePermSubgroup q) (i j : Fin n) : q (π⁻¹ i) j = q i (π j) := by
  simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
    (mem_compatiblePermSubgroup_iff.mp hπ (π⁻¹ i) j).symm

/-- For a compatible permutation `π`, `q i (π⁻¹ j) = q (π i) j`. -/
theorem apply_inv_right_of_mem_compatiblePermSubgroup
    (hπ : π ∈ compatiblePermSubgroup q) (i j : Fin n) : q i (π⁻¹ j) = q (π i) j := by
  simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
    (mem_compatiblePermSubgroup_iff.mp hπ i (π⁻¹ j)).symm

/-- Over a semiring, a permutation `π` is compatible with `q` if and only if conjugation by
`permMatrix k π` fixes `q`. -/
theorem mem_compatiblePermSubgroup_iff_conj_permMatrix [Semiring k] :
    π ∈ compatiblePermSubgroup q ↔ permMatrix k π * q * permMatrix k π⁻¹ = q := by
  rw [← Matrix.ext_iff]
  simp only [permMatrix_mul_matrix_mul_permMatrix_inv_apply]
  rw [← isCompatiblePerm_iff, isCompatiblePerm_inv_iff,
    mem_compatiblePermSubgroup_iff_isCompatiblePerm]

end CompatiblePerm

section BlockDecomposition

variable {n : ℕ} {k : Type*}

/-- The block of `i : Fin n` determined by `q : Matrix (Fin n) (Fin n) k`: all indices whose row
in `q` agrees with row `i`. -/
noncomputable def block (q : Matrix (Fin n) (Fin n) k) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i' ↦ ∀ j : Fin n, q i' j = q i j

@[simp, grind =]
theorem mem_block_iff {q : Matrix (Fin n) (Fin n) k} {i i' : Fin n} :
    i' ∈ block q i ↔ ∀ j : Fin n, q i' j = q i j := by
  classical
  simp [block]

theorem mem_block_iff_row {q : Matrix (Fin n) (Fin n) k} {i i' : Fin n} :
    i' ∈ block q i ↔ q i' = q i := by
  rw [mem_block_iff, funext_iff]

theorem mem_block_self (q : Matrix (Fin n) (Fin n) k) (i : Fin n) : i ∈ block q i :=
  mem_block_iff.mpr fun _ ↦ rfl

theorem block_nonempty (q : Matrix (Fin n) (Fin n) k) (i : Fin n) : (block q i).Nonempty :=
  ⟨i, mem_block_self q i⟩

/-- Two indices determine the same block if and only if every corresponding entry in their rows of
`q` agrees. -/
theorem block_eq_block_iff {q : Matrix (Fin n) (Fin n) k} {i j : Fin n} :
    block q i = block q j ↔ ∀ s : Fin n, q i s = q j s := by
  refine ⟨fun h ↦ mem_block_iff.mp (h ▸ mem_block_self q i), fun h ↦ ?_⟩
  ext i'
  simp only [mem_block_iff]
  exact ⟨fun hi' s ↦ (hi' s).trans (h s), fun hi' s ↦ (hi' s).trans (h s).symm⟩

/-- Two indices are in the same block if and only if their rows in `q` are equal. -/
theorem block_eq_block_iff_row {q : Matrix (Fin n) (Fin n) k} {i j : Fin n} :
    block q i = block q j ↔ q i = q j := by
  rw [block_eq_block_iff, funext_iff]

theorem mem_block_iff_block_eq {q : Matrix (Fin n) (Fin n) k} {i i' : Fin n} :
    i' ∈ block q i ↔ block q i' = block q i := by
  rw [mem_block_iff, block_eq_block_iff]

/-- Distinct blocks of `q` are disjoint. -/
theorem block_disjoint_of_ne {q : Matrix (Fin n) (Fin n) k} {i j : Fin n}
    (h : block q i ≠ block q j) : Disjoint (block q i) (block q j) :=
  Finset.disjoint_left.mpr fun _ hsi hsj ↦
    h ((mem_block_iff_block_eq.mp hsi).symm.trans (mem_block_iff_block_eq.mp hsj))

/-- The equivalence relation on `Fin n` identifying indices in the same block of `q`. -/
def blockSetoid (q : Matrix (Fin n) (Fin n) k) : Setoid (Fin n) where
  r i j := block q i = block q j
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp]
theorem blockSetoid_rel_iff {q : Matrix (Fin n) (Fin n) k} {i j : Fin n} :
    (blockSetoid q).r i j ↔ block q i = block q j := by rfl

/-- The quotient of `Fin n` by the block equivalence relation `blockSetoid q`, indexing the
distinct blocks of `q`. -/
@[expose] def blockQuotient (q : Matrix (Fin n) (Fin n) k) : Type :=
  Quotient (blockSetoid q)

/-- The canonical projection from `Fin n` to the block index type `blockQuotient q`. -/
def blockQuotientMk (q : Matrix (Fin n) (Fin n) k) : Fin n → blockQuotient q :=
  Quotient.mk (blockSetoid q)

@[simp, grind =]
theorem blockQuotientMk_eq_iff {q : Matrix (Fin n) (Fin n) k} {i j : Fin n} :
    blockQuotientMk q i = blockQuotientMk q j ↔ block q i = block q j :=
  Quotient.eq (r := blockSetoid q)

theorem blockQuotientMk_surjective (q : Matrix (Fin n) (Fin n) k) :
    Function.Surjective (blockQuotientMk q) :=
  Quotient.mk_surjective

/-- Induction principle on `blockQuotient q`: a predicate holds on every block class if it holds on
`blockQuotientMk q i` for every `i : Fin n`. -/
@[elab_as_elim]
theorem blockQuotient_ind {q : Matrix (Fin n) (Fin n) k} {motive : blockQuotient q → Prop}
    (h : ∀ i : Fin n, motive (blockQuotientMk q i)) (w : blockQuotient q) : motive w :=
  Quotient.ind h w

/-- Descends a block-constant function `Fin n → α` to `blockQuotient q`. -/
def blockQuotientLift (q : Matrix (Fin n) (Fin n) k) {α : Sort*} (f : Fin n → α)
    (hf : ∀ i j : Fin n, block q i = block q j → f i = f j) : blockQuotient q → α :=
  Quotient.lift f hf

@[simp, grind =]
theorem blockQuotientLift_mk (q : Matrix (Fin n) (Fin n) k) {α : Sort*} (f : Fin n → α)
    (hf : ∀ i j : Fin n, block q i = block q j → f i = f j) (i : Fin n) :
    blockQuotientLift q f hf (blockQuotientMk q i) = f i := by rfl

/-- `blockQuotient q` is finite as a quotient of `Fin n`. -/
noncomputable instance instFintypeBlockQuotient (q : Matrix (Fin n) (Fin n) k) :
    Fintype (blockQuotient q) := by
  classical
  exact Quotient.fintype (blockSetoid q)

/-- Classical decidable equality on `blockQuotient q`. -/
noncomputable instance instDecidableEqBlockQuotient (q : Matrix (Fin n) (Fin n) k) :
    DecidableEq (blockQuotient q) :=
  Classical.decEq (blockQuotient q)

/-- The block `Finset (Fin n)` associated to a block class `w : blockQuotient q`. -/
noncomputable def blockOfQuotient (q : Matrix (Fin n) (Fin n) k) :
    blockQuotient q → Finset (Fin n) :=
  blockQuotientLift q (block q) fun _ _ h ↦ h

@[simp, grind =]
theorem blockOfQuotient_mk (q : Matrix (Fin n) (Fin n) k) (i : Fin n) :
    blockOfQuotient q (blockQuotientMk q i) = block q i := by rfl

theorem blockOfQuotient_injective (q : Matrix (Fin n) (Fin n) k) :
    Function.Injective (blockOfQuotient q) := by
  intro w₁ w₂ h
  induction w₁ using blockQuotient_ind with
  | h i => induction w₂ using blockQuotient_ind with | h j => exact blockQuotientMk_eq_iff.mpr h

theorem blockOfQuotient_nonempty (q : Matrix (Fin n) (Fin n) k) (w : blockQuotient q) :
    (blockOfQuotient q w).Nonempty := by
  induction w using blockQuotient_ind with | h i => exact block_nonempty q i

@[simp, grind =]
theorem mem_blockOfQuotient_iff (q : Matrix (Fin n) (Fin n) k) {i : Fin n}
    {w : blockQuotient q} :
    i ∈ blockOfQuotient q w ↔ blockQuotientMk q i = w := by
  induction w using blockQuotient_ind with
  | h j => rw [blockOfQuotient_mk, mem_block_iff_block_eq, blockQuotientMk_eq_iff]

/-- Distinct block classes yield disjoint blocks of `Fin n`. -/
theorem pairwise_disjoint_blockOfQuotient (q : Matrix (Fin n) (Fin n) k) :
    Pairwise fun w₁ w₂ : blockQuotient q ↦
      Disjoint (blockOfQuotient q w₁) (blockOfQuotient q w₂) := by
  intro w₁ w₂ hne
  induction w₁ using blockQuotient_ind with
  | h i =>
    induction w₂ using blockQuotient_ind with
    | h j => exact block_disjoint_of_ne (mt blockQuotientMk_eq_iff.mpr hne)

/-- The blocks indexed by `blockQuotient q` cover all of `Fin n`. -/
theorem biUnion_blockOfQuotient (q : Matrix (Fin n) (Fin n) k) :
    (Finset.univ : Finset (blockQuotient q)).biUnion (blockOfQuotient q) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_blockOfQuotient_iff, iff_true]
  exact ⟨blockQuotientMk q i, rfl⟩

/-- The sum of the sizes of the blocks of `q` equals `n`. -/
theorem sum_card_blockOfQuotient (q : Matrix (Fin n) (Fin n) k) :
    ∑ w : blockQuotient q, (blockOfQuotient q w).card = n := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (blockQuotient q)))
      (blockOfQuotient q) :=
    fun _ _ _ _ hne ↦ pairwise_disjoint_blockOfQuotient q hne
  rw [← Finset.card_biUnion hdisj, biUnion_blockOfQuotient, Finset.card_univ, Fintype.card_fin]

/-- The number of distinct blocks in the block decomposition of `q`. -/
noncomputable def blockCount (q : Matrix (Fin n) (Fin n) k) : ℕ :=
  Fintype.card (blockQuotient q)

theorem blockCount_def (q : Matrix (Fin n) (Fin n) k) :
    blockCount q = Fintype.card (blockQuotient q) := by rfl

/-- The number of blocks of an `n × n` matrix `q` is at most `n`. -/
theorem blockCount_le (q : Matrix (Fin n) (Fin n) k) : blockCount q ≤ n := by
  simpa only [blockCount_def, Fintype.card_fin] using
    Fintype.card_le_of_surjective (blockQuotientMk q) (blockQuotientMk_surjective q)

/-- The block decomposition of `Fin n` determined by `q`, bundled as a `Finpartition` of
`Finset.univ`. -/
noncomputable def blockPartition (q : Matrix (Fin n) (Fin n) k) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  classical
  exact Finpartition.ofSetoid (blockSetoid q)

@[simp]
theorem blockPartition_part (q : Matrix (Fin n) (Fin n) k) (i : Fin n) :
    (blockPartition q).part i = block q i := by
  classical
  ext j
  simp only [blockPartition, Finpartition.mem_part_ofSetoid_iff_rel, blockSetoid_rel_iff,
    mem_block_iff_block_eq, eq_comm]

theorem blockPartition_parts (q : Matrix (Fin n) (Fin n) k) :
    (blockPartition q).parts = Finset.univ.image (block q) := by
  classical
  change Finset.univ.image (fun i ↦ Finset.univ.filter fun j ↦ (blockSetoid q).r i j) =
    Finset.univ.image (block q)
  refine Finset.image_congr fun i _ ↦ ?_
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockSetoid_rel_iff,
    mem_block_iff_block_eq, eq_comm]

/-- The number of parts in `blockPartition q` equals `blockCount q`. -/
theorem card_blockPartition_parts (q : Matrix (Fin n) (Fin n) k) :
    (blockPartition q).parts.card = blockCount q := by
  have himg : (blockPartition q).parts = Finset.univ.image (blockOfQuotient q) := by
    rw [blockPartition_parts]
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨blockQuotientMk q i, hi⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := blockQuotientMk_surjective q w
    exact ⟨i, hw⟩
  rw [himg, Finset.card_image_of_injective _ (blockOfQuotient_injective q), Finset.card_univ,
    blockCount_def]

/-- The canonical equivalence decomposing `Fin n` as the disjoint union of the blocks
`blockOfQuotient q w` over `w : blockQuotient q`. -/
noncomputable def blockDecompEquiv (q : Matrix (Fin n) (Fin n) k) :
    (Σ w : blockQuotient q, blockOfQuotient q w) ≃ Fin n where
  toFun x := x.2.1
  invFun i := ⟨blockQuotientMk q i, ⟨i, (mem_blockOfQuotient_iff q).mpr rfl⟩⟩
  left_inv x := by
    rcases x with ⟨w, ⟨i, hi⟩⟩
    have hw : blockQuotientMk q i = w := (mem_blockOfQuotient_iff q).mp hi
    subst hw
    rfl
  right_inv _ := rfl

@[simp, grind =]
theorem blockDecompEquiv_apply (q : Matrix (Fin n) (Fin n) k)
    (x : Σ w : blockQuotient q, blockOfQuotient q w) :
    blockDecompEquiv q x = x.2.1 := by rfl

@[simp, grind =]
theorem blockDecompEquiv_symm_apply_fst (q : Matrix (Fin n) (Fin n) k) (i : Fin n) :
    ((blockDecompEquiv q).symm i).1 = blockQuotientMk q i := by rfl

@[simp, grind =]
theorem blockDecompEquiv_symm_apply_snd_val (q : Matrix (Fin n) (Fin n) k) (i : Fin n) :
    ((blockDecompEquiv q).symm i).2.1 = i := by rfl

/-- If `q` has all diagonal entries equal to `1`, then `q i j = 1` whenever `i` and `j` lie in the
same block. -/
theorem entry_eq_one_of_block_eq [One k] {q : Matrix (Fin n) (Fin n) k} (hdiag : ∀ a, q a a = 1)
    {i j : Fin n} (h : block q i = block q j) : q i j = 1 :=
  (block_eq_block_iff.mp h j).trans (hdiag j)

/-- If `q` satisfies `q a b * q b a = 1` for all `a, b` in a monoid `k`, then indices in the same
block also have identical columns in `q`. -/
theorem col_eq_of_block_eq [Monoid k] {q : Matrix (Fin n) (Fin n) k}
    (hmul : ∀ a b, q a b * q b a = 1) {i j : Fin n} (h : block q i = block q j) (s : Fin n) :
    q s i = q s j := by
  have hrow : q i s = q j s := block_eq_block_iff.mp h s
  calc
    q s i = q s i * 1 := (mul_one _).symm
    _ = q s i * (q j s * q s j) := by rw [hmul j s]
    _ = q s i * (q i s * q s j) := by rw [hrow]
    _ = (q s i * q i s) * q s j := (mul_assoc _ _ _).symm
    _ = 1 * q s j := by rw [hmul s i]
    _ = q s j := one_mul _

/-- If `q` satisfies `q a b * q b a = 1` for all `a, b` in a monoid `k`, then any permutation
fixing every block of `q` is automatically compatible with `q`. -/
theorem mem_compatiblePermSubgroup_of_forall_block_eq [Monoid k] {q : Matrix (Fin n) (Fin n) k}
    (hmul : ∀ a b, q a b * q b a = 1) {π : Equiv.Perm (Fin n)}
    (hπ : ∀ i : Fin n, block q (π i) = block q i) :
    π ∈ compatiblePermSubgroup q := by
  rw [mem_compatiblePermSubgroup_iff]
  intro i j
  calc
    q (π i) (π j) = q i (π j) := block_eq_block_iff.mp (hπ i) (π j)
    _ = q i j := col_eq_of_block_eq hmul (hπ j) i

end BlockDecomposition

section BlockAction

variable {n : ℕ} {k : Type*}

/-- A compatible permutation preserves and reflects block equality. -/
theorem block_perm_eq_iff {q : Matrix (Fin n) (Fin n) k} {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ compatiblePermSubgroup q) (i j : Fin n) :
    block q (π i) = block q (π j) ↔ block q i = block q j := by
  simp only [block_eq_block_iff]
  refine ⟨fun h s ↦ ?_, fun h s ↦ ?_⟩
  · calc
      q i s = q (π i) (π s) := (mem_compatiblePermSubgroup_iff.mp hπ i s).symm
      _ = q (π j) (π s) := h (π s)
      _ = q j s := mem_compatiblePermSubgroup_iff.mp hπ j s
  · calc
      q (π i) s = q i (π⁻¹ s) := (apply_inv_right_of_mem_compatiblePermSubgroup hπ i s).symm
      _ = q j (π⁻¹ s) := h (π⁻¹ s)
      _ = q (π j) s := apply_inv_right_of_mem_compatiblePermSubgroup hπ j s

/-- Three-way characterization of block equality via compatible permutations:
`block q i = block q j` holds if and only if `block q (π i) = block q (π j)` for all compatible
`π`, if and only if `block q (π i) = block q (π j)` for some compatible `π`. -/
theorem block_eq_tfae (q : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    List.TFAE
      [ block q i = block q j,
        ∀ π ∈ compatiblePermSubgroup q, block q (π i) = block q (π j),
        ∃ π ∈ compatiblePermSubgroup q, block q (π i) = block q (π j) ] := by
  tfae_have 1 → 2 := fun h π hπ ↦ (block_perm_eq_iff hπ i j).mpr h
  tfae_have 2 → 3 := fun h ↦
    ⟨1, (compatiblePermSubgroup q).one_mem, h 1 (compatiblePermSubgroup q).one_mem⟩
  tfae_have 3 → 1 := fun ⟨_, hπ, h⟩ ↦ (block_perm_eq_iff hπ i j).mp h
  tfae_finish

/-- Every compatible permutation maps each block `block q i` onto `block q (π i)`. -/
theorem image_block_eq_block_apply {q : Matrix (Fin n) (Fin n) k} {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ compatiblePermSubgroup q) (i : Fin n) :
    (block q i).image π = block q (π i) := by
  ext s
  simp only [Finset.mem_image, mem_block_iff_block_eq]
  refine ⟨fun ⟨t, ht, hts⟩ ↦ hts ▸ (block_perm_eq_iff hπ t i).mpr ht, fun hs ↦ ?_⟩
  refine ⟨π⁻¹ s, ?_, π.apply_symm_apply s⟩
  exact (block_perm_eq_iff hπ (π⁻¹ s) i).mp (by
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hs)

/-- Applying a compatible permutation preserves block cardinality. -/
theorem card_block_apply {q : Matrix (Fin n) (Fin n) k} {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ compatiblePermSubgroup q) (i : Fin n) :
    (block q (π i)).card = (block q i).card := by
  rw [← image_block_eq_block_apply hπ i, Finset.card_image_of_injective _ π.injective]

/-- The group homomorphism induced by the action of `compatiblePermSubgroup q` on the quotient of
blocks `blockQuotient q`. -/
def compatiblePermToBlockQuotientPerm (q : Matrix (Fin n) (Fin n) k) :
    compatiblePermSubgroup q →* Equiv.Perm (blockQuotient q) where
  toFun π :=
    { toFun := Quotient.map π.1 fun i j h ↦ (block_perm_eq_iff π.2 i j).mpr h
      invFun := Quotient.map (π.1⁻¹ : Equiv.Perm (Fin n)) fun i j h ↦
        (block_perm_eq_iff ((compatiblePermSubgroup q).inv_mem π.2) i j).mpr h
      left_inv := fun w ↦ by
        induction w using blockQuotient_ind with
        | h i => exact congr_arg (blockQuotientMk q) (π.1.symm_apply_apply i)
      right_inv := fun w ↦ by
        induction w using blockQuotient_ind with
        | h i => exact congr_arg (blockQuotientMk q) (π.1.apply_symm_apply i) }
  map_one' := Equiv.ext fun w ↦ by induction w using blockQuotient_ind with | h _ => rfl
  map_mul' _ _ := Equiv.ext fun w ↦ by induction w using blockQuotient_ind with | h _ => rfl

@[simp, grind =]
theorem compatiblePermToBlockQuotientPerm_apply_mk (q : Matrix (Fin n) (Fin n) k)
    (π : compatiblePermSubgroup q) (i : Fin n) :
    compatiblePermToBlockQuotientPerm q π (blockQuotientMk q i) = blockQuotientMk q (π.1 i) := by
  rfl

theorem compatiblePermToBlockQuotientPerm_symm_apply_mk (q : Matrix (Fin n) (Fin n) k)
    (π : compatiblePermSubgroup q) (i : Fin n) :
    (compatiblePermToBlockQuotientPerm q π).symm (blockQuotientMk q i) =
      blockQuotientMk q (π.1⁻¹ i) := by rfl

/-- The image of a quotient block `blockOfQuotient q w` under a compatible permutation `π` is the
block associated to the transported class `compatiblePermToBlockQuotientPerm q π w`. -/
theorem image_blockOfQuotient_eq (q : Matrix (Fin n) (Fin n) k)
    (π : compatiblePermSubgroup q) (w : blockQuotient q) :
    (blockOfQuotient q w).image π.1 =
      blockOfQuotient q (compatiblePermToBlockQuotientPerm q π w) := by
  induction w using blockQuotient_ind with
  | h i =>
    rw [blockOfQuotient_mk, compatiblePermToBlockQuotientPerm_apply_mk, blockOfQuotient_mk,
      image_block_eq_block_apply π.2 i]

/-- Applying `compatiblePermToBlockQuotientPerm q π` preserves block cardinalities. -/
theorem card_blockOfQuotient_compatiblePerm (q : Matrix (Fin n) (Fin n) k)
    (π : compatiblePermSubgroup q) (w : blockQuotient q) :
    (blockOfQuotient q (compatiblePermToBlockQuotientPerm q π w)).card =
      (blockOfQuotient q w).card := by
  rw [← image_blockOfQuotient_eq q π w, Finset.card_image_of_injective _ π.1.injective]

/-- The bijection between a block `blockOfQuotient q w` and its image block induced by a compatible
permutation `π`. -/
noncomputable def blockEquivOfCompatiblePerm (q : Matrix (Fin n) (Fin n) k)
    (π : compatiblePermSubgroup q) (w : blockQuotient q) :
    blockOfQuotient q w ≃ blockOfQuotient q (compatiblePermToBlockQuotientPerm q π w) where
  toFun x :=
    ⟨π.1 x.1, by
      rw [← image_blockOfQuotient_eq q π w]
      exact Finset.mem_image_of_mem π.1 x.2⟩
  invFun y :=
    ⟨π.1⁻¹ y.1, by
      rcases y with ⟨y, hy⟩
      rw [← image_blockOfQuotient_eq q π w, Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using hx⟩
  left_inv x := Subtype.ext (π.1.symm_apply_apply x.1)
  right_inv y := Subtype.ext (π.1.apply_symm_apply y.1)

@[simp, grind =]
theorem blockEquivOfCompatiblePerm_apply_val (q : Matrix (Fin n) (Fin n) k)
    (π : compatiblePermSubgroup q) (w : blockQuotient q) (x : blockOfQuotient q w) :
    (blockEquivOfCompatiblePerm q π w x).1 = π.1 x.1 := by rfl

@[simp, grind =]
theorem blockEquivOfCompatiblePerm_symm_apply_val (q : Matrix (Fin n) (Fin n) k)
    (π : compatiblePermSubgroup q) (w : blockQuotient q)
    (y : blockOfQuotient q (compatiblePermToBlockQuotientPerm q π w)) :
    ((blockEquivOfCompatiblePerm q π w).symm y).1 = π.1⁻¹ y.1 := by rfl

end BlockAction

section InvariantPerm

variable {n : ℕ} {k : Type*}

/-- A permutation `π : Equiv.Perm (Fin n)` is an invariant compatible permutation of `q` if it is
compatible with `q` and preserves every block `block q i` setwise. -/
def IsInvariantCompatiblePerm (q : Matrix (Fin n) (Fin n) k) (π : Equiv.Perm (Fin n)) : Prop :=
  π ∈ compatiblePermSubgroup q ∧ ∀ i : Fin n, (block q i).image π = block q i

@[simp, grind =]
theorem isInvariantCompatiblePerm_iff {q : Matrix (Fin n) (Fin n) k} {π : Equiv.Perm (Fin n)} :
    IsInvariantCompatiblePerm q π ↔
      π ∈ compatiblePermSubgroup q ∧ ∀ i : Fin n, (block q i).image π = block q i := by rfl

/-- A permutation `π` is invariant compatible if and only if it is compatible and sends every index
into its own block. -/
theorem isInvariantCompatiblePerm_iff_block_apply {q : Matrix (Fin n) (Fin n) k}
    {π : Equiv.Perm (Fin n)} :
    IsInvariantCompatiblePerm q π ↔
      π ∈ compatiblePermSubgroup q ∧ ∀ i : Fin n, block q (π i) = block q i := by
  rw [isInvariantCompatiblePerm_iff]
  exact and_congr_right fun hπ ↦ forall_congr' fun i ↦ by rw [image_block_eq_block_apply hπ i]

/-- A permutation `π` is invariant compatible if and only if it is compatible and preserves every
row of `q` entrywise. -/
theorem isInvariantCompatiblePerm_iff_row {q : Matrix (Fin n) (Fin n) k}
    {π : Equiv.Perm (Fin n)} :
    IsInvariantCompatiblePerm q π ↔
      π ∈ compatiblePermSubgroup q ∧ ∀ i j : Fin n, q (π i) j = q i j := by
  rw [isInvariantCompatiblePerm_iff_block_apply]
  simp only [block_eq_block_iff]

/-- The subgroup `invariantPermSubgroup q` of `compatiblePermSubgroup q` consisting of all
invariant compatible permutations of `q`. -/
def invariantPermSubgroup (q : Matrix (Fin n) (Fin n) k) : Subgroup (compatiblePermSubgroup q) where
  carrier := {π | ∀ i : Fin n, (block q i).image π.1 = block q i}
  one_mem' i := by simp
  mul_mem' {π σ} hπ hσ i := by
    change (block q i).image (π.1 ∘ σ.1) = block q i
    rw [← Finset.image_image, hσ i, hπ i]
  inv_mem' {π} hπ i := by
    have h2 : block q (π.1 i) = block q i := (image_block_eq_block_apply π.2 i).symm.trans (hπ i)
    have h3 : block q (π.1⁻¹ i) = block q i :=
      (block_perm_eq_iff π.2 (π.1⁻¹ i) i).mp (by
        simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using h2.symm)
    exact (image_block_eq_block_apply ((compatiblePermSubgroup q).inv_mem π.2) i).trans h3

@[simp, grind =]
theorem mem_invariantPermSubgroup_iff {q : Matrix (Fin n) (Fin n) k}
    {π : compatiblePermSubgroup q} :
    π ∈ invariantPermSubgroup q ↔ ∀ i : Fin n, (block q i).image π.1 = block q i := by rfl

theorem mem_invariantPermSubgroup_iff_block_apply {q : Matrix (Fin n) (Fin n) k}
    {π : compatiblePermSubgroup q} :
    π ∈ invariantPermSubgroup q ↔ ∀ i : Fin n, block q (π.1 i) = block q i := by
  rw [mem_invariantPermSubgroup_iff]
  exact forall_congr' fun i ↦ by rw [image_block_eq_block_apply π.2 i]

theorem mem_invariantPermSubgroup_iff_row {q : Matrix (Fin n) (Fin n) k}
    {π : compatiblePermSubgroup q} :
    π ∈ invariantPermSubgroup q ↔ ∀ i j : Fin n, q (π.1 i) j = q i j := by
  rw [mem_invariantPermSubgroup_iff_block_apply]
  simp only [block_eq_block_iff]

theorem mem_invariantPermSubgroup_iff_isInvariantCompatiblePerm {q : Matrix (Fin n) (Fin n) k}
    {π : compatiblePermSubgroup q} :
    π ∈ invariantPermSubgroup q ↔ IsInvariantCompatiblePerm q π.1 := by
  rw [mem_invariantPermSubgroup_iff, isInvariantCompatiblePerm_iff]
  exact ⟨fun h ↦ ⟨π.2, h⟩, fun h ↦ h.2⟩

/-- `invariantPermSubgroup q` is the kernel of the induced action of `compatiblePermSubgroup q` on
`blockQuotient q`. -/
theorem invariantPermSubgroup_eq_ker (q : Matrix (Fin n) (Fin n) k) :
    invariantPermSubgroup q = (compatiblePermToBlockQuotientPerm q).ker := by
  ext π
  rw [mem_invariantPermSubgroup_iff_block_apply, MonoidHom.mem_ker, Equiv.Perm.ext_iff]
  refine ⟨fun h w ↦ ?_, fun h i ↦ ?_⟩
  · induction w using blockQuotient_ind with
    | h i =>
      rw [compatiblePermToBlockQuotientPerm_apply_mk, Equiv.Perm.one_apply,
        blockQuotientMk_eq_iff]
      exact h i
  · have hi := h (blockQuotientMk q i)
    rwa [compatiblePermToBlockQuotientPerm_apply_mk, Equiv.Perm.one_apply,
      blockQuotientMk_eq_iff] at hi

/-- The invariant compatible permutations form a normal subgroup of `compatiblePermSubgroup q`. -/
instance instNormalInvariantPermSubgroup (q : Matrix (Fin n) (Fin n) k) :
    (invariantPermSubgroup q).Normal := by
  rw [invariantPermSubgroup_eq_ker]
  infer_instance

/-- The faithful homomorphism from the quotient
`compatiblePermSubgroup q ⧸ invariantPermSubgroup q` into `Equiv.Perm (blockQuotient q)`. -/
def quotientInvariantPermToBlockQuotientPerm (q : Matrix (Fin n) (Fin n) k) :
    (compatiblePermSubgroup q ⧸ invariantPermSubgroup q) →* Equiv.Perm (blockQuotient q) :=
  QuotientGroup.lift (invariantPermSubgroup q) (compatiblePermToBlockQuotientPerm q) fun π hπ ↦ by
    rwa [invariantPermSubgroup_eq_ker, MonoidHom.mem_ker] at hπ

@[simp, grind =]
theorem quotientInvariantPermToBlockQuotientPerm_mk (q : Matrix (Fin n) (Fin n) k)
    (π : compatiblePermSubgroup q) :
    quotientInvariantPermToBlockQuotientPerm q (QuotientGroup.mk π) =
      compatiblePermToBlockQuotientPerm q π := by rfl

/-- The induced action of `compatiblePermSubgroup q ⧸ invariantPermSubgroup q` on
`blockQuotient q` is injective. -/
theorem quotientInvariantPermToBlockQuotientPerm_injective (q : Matrix (Fin n) (Fin n) k) :
    Function.Injective (quotientInvariantPermToBlockQuotientPerm q) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  induction x using QuotientGroup.induction_on with
  | H π =>
    rw [quotientInvariantPermToBlockQuotientPerm_mk] at hx
    rwa [QuotientGroup.eq_one_iff, invariantPermSubgroup_eq_ker, MonoidHom.mem_ker]

/-- If all rows of `q` are pairwise distinct, then `invariantPermSubgroup q` is trivial. -/
theorem invariantPermSubgroup_eq_bot_of_row_injective {q : Matrix (Fin n) (Fin n) k}
    (hq : Function.Injective q) : invariantPermSubgroup q = ⊥ := by
  ext π
  rw [mem_invariantPermSubgroup_iff_block_apply, Subgroup.mem_bot, Subtype.ext_iff,
    Equiv.Perm.ext_iff]
  simp only [block_eq_block_iff_row, hq.eq_iff, Subgroup.coe_one, Equiv.Perm.one_apply]

end InvariantPerm

section Examples

variable {k : Type*} [Field k]

/-- The `3 × 3` parameter matrix `q₁` with rows `(1, -1, a)`, `(-1, 1, a)`, `(a⁻¹, a⁻¹, 1)`. -/
def exampleMatrixQ1 (a : k) : Matrix (Fin 3) (Fin 3) k :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => a
    | 1, 0 => -1 | 1, 1 => 1 | 1, 2 => a
    | 2, 0 => a⁻¹ | 2, 1 => a⁻¹ | 2, 2 => 1

/-- Unfolding lemma for `exampleMatrixQ1`. -/
theorem exampleMatrixQ1_def (a : k) :
    exampleMatrixQ1 a = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => a
      | 1, 0 => -1 | 1, 1 => 1 | 1, 2 => a
      | 2, 0 => a⁻¹ | 2, 1 => a⁻¹ | 2, 2 => 1 := by rfl

@[simp, grind =]
theorem exampleMatrixQ1_apply (a : k) (i j : Fin 3) :
    exampleMatrixQ1 a i j = match i, j with
      | 0, 0 => 1 | 0, 1 => -1 | 0, 2 => a
      | 1, 0 => -1 | 1, 1 => 1 | 1, 2 => a
      | 2, 0 => a⁻¹ | 2, 1 => a⁻¹ | 2, 2 => 1 := by rfl

/-- The `3 × 3` parameter matrix `q₂` with rows `(1, a, a⁻¹)`, `(a⁻¹, 1, a)`, `(a, a⁻¹, 1)`. -/
def exampleMatrixQ2 (a : k) : Matrix (Fin 3) (Fin 3) k :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => a | 0, 2 => a⁻¹
    | 1, 0 => a⁻¹ | 1, 1 => 1 | 1, 2 => a
    | 2, 0 => a | 2, 1 => a⁻¹ | 2, 2 => 1

/-- Unfolding lemma for `exampleMatrixQ2`. -/
theorem exampleMatrixQ2_def (a : k) :
    exampleMatrixQ2 a = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => a | 0, 2 => a⁻¹
      | 1, 0 => a⁻¹ | 1, 1 => 1 | 1, 2 => a
      | 2, 0 => a | 2, 1 => a⁻¹ | 2, 2 => 1 := by rfl

@[simp, grind =]
theorem exampleMatrixQ2_apply (a : k) (i j : Fin 3) :
    exampleMatrixQ2 a i j = match i, j with
      | 0, 0 => 1 | 0, 1 => a | 0, 2 => a⁻¹
      | 1, 0 => a⁻¹ | 1, 1 => 1 | 1, 2 => a
      | 2, 0 => a | 2, 1 => a⁻¹ | 2, 2 => 1 := by rfl

private lemma inv_ne_self_of_ne {a : k} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (haneg1 : a ≠ -1) :
    a⁻¹ ≠ a := fun h ↦ by
  have hsq : a * a = 1 := by simpa [mul_inv_cancel₀ ha0] using (congr_arg (a * ·) h).symm
  rcases mul_self_eq_one_iff.mp hsq with rfl | rfl
  · exact ha1 rfl
  · exact haneg1 rfl

/-- Over any field `k` and any `a ∈ k` with `a ≠ 0`, `a ≠ 1`, `a ≠ -1`, the compatible
permutation group of `exampleMatrixQ1 a` is `{1, Equiv.swap 0 1}`. -/
theorem compatiblePermSubgroup_exampleMatrixQ1 {a : k} (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (haneg1 : a ≠ -1) :
    (compatiblePermSubgroup (exampleMatrixQ1 a) : Set (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1} := by
  have hainv : a⁻¹ ≠ a := inv_ne_self_of_ne ha0 ha1 haneg1
  have hainv1 : a⁻¹ ≠ 1 := fun h ↦ ha1 (by simpa using congr_arg Inv.inv h)
  have hainvneg1 : a⁻¹ ≠ -1 := fun h ↦ haneg1 (by simpa using congr_arg Inv.inv h)
  ext π
  simp only [SetLike.mem_coe, mem_compatiblePermSubgroup_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hπ
    have h2 : π 2 = 2 := by
      have h20 : exampleMatrixQ1 a (π 2) (π 0) = a⁻¹ := hπ 2 0
      by_contra hne
      have hπ2 : π 2 = 0 ∨ π 2 = 1 := by omega
      generalize h0 : π 0 = y at h20
      rcases hπ2 with h2' | h2' <;> rw [h2'] at h20 <;>
        (fin_cases y <;> simp only [exampleMatrixQ1, Matrix.of_apply] at h20)
      all_goals first | exact hainv1 h20.symm | exact hainvneg1 h20.symm | exact hainv h20.symm
    have h01 : (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by
      have h0ne2 : π 0 ≠ 2 := fun h ↦ absurd (π.injective (h.trans h2.symm)) (by decide)
      have h1ne2 : π 1 ≠ 2 := fun h ↦ absurd (π.injective (h.trans h2.symm)) (by decide)
      have h0ne1 : π 0 ≠ π 1 := fun h ↦ absurd (π.injective h) (by decide)
      omega
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; refine Equiv.ext fun i ↦ ?_; fin_cases i <;> simp [h0, h1, h2]
    · right; refine Equiv.ext fun i ↦ ?_; fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_def]
  · rintro (rfl | rfl)
    · intro _ _; rfl
    · intro i j; fin_cases i <;> fin_cases j <;> simp [exampleMatrixQ1, Equiv.swap_apply_def]

/-- Over any field `k` and any `a ∈ k` with `a ≠ 0`, `a ≠ 1`, `a ≠ -1`, the compatible
permutation group of `exampleMatrixQ2 a` is the cyclic subgroup of order `3` generated by the
`3`-cycle `0 ↦ 1 ↦ 2 ↦ 0`. -/
theorem compatiblePermSubgroup_exampleMatrixQ2 {a : k} (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (haneg1 : a ≠ -1) :
    (compatiblePermSubgroup (exampleMatrixQ2 a) : Set (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
  have hainv : a⁻¹ ≠ a := inv_ne_self_of_ne ha0 ha1 haneg1
  ext π
  simp only [SetLike.mem_coe, mem_compatiblePermSubgroup_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hπ
    have h01 : exampleMatrixQ2 a (π 0) (π 1) = a := hπ 0 1
    have h12 : exampleMatrixQ2 a (π 1) (π 2) = a := hπ 1 2
    generalize h0 : π 0 = x0 at h01
    generalize h1 : π 1 = x1 at h01 h12
    generalize h2 : π 2 = x2 at h12
    fin_cases x0 <;> fin_cases x1 <;> fin_cases x2
    all_goals
      simp only [exampleMatrixQ2, Matrix.of_apply] at h01 h12
      try (exfalso; first | exact ha1 h01.symm | exact hainv h01 | exact ha1 h12.symm |
        exact hainv h12)
    · left; refine Equiv.ext fun i ↦ ?_; fin_cases i <;> simp [h0, h1, h2]
    · right; left; refine Equiv.ext fun i ↦ ?_
      fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_def]
    · right; right; refine Equiv.ext fun i ↦ ?_
      fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_def]
  · rintro (rfl | rfl | rfl)
    · intro _ _; rfl
    · intro i j; fin_cases i <;> fin_cases j <;> simp [exampleMatrixQ2, Equiv.swap_apply_def]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [exampleMatrixQ2, Equiv.swap_apply_def]

end Examples

end QuantumAffineSpace
