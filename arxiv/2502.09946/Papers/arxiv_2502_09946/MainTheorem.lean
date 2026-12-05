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

public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2502_09946.AutMatrix
public import Papers.arxiv_2502_09946.BlockDiagonal

/-!
# Main Structure Theorem for Graded Automorphisms of Quantum Affine Spaces

This module establishes the semidirect product decomposition of the graded automorphism group
$\mathrm{Aut}_{\mathrm{gr}}(\mathcal{O}_{\mathbf{q}}(k^n))$ of an arbitrary multi-parameter
quantum affine space over a field $k$, together with its commutative and distinct-row
specializations.

For a multiplicatively antisymmetric parameter matrix `q : Matrix (Fin n) (Fin n) k` over a field
`k`, `block_eq_of_mem_skeletonSet_mul_ne_zero` and `permMatrixGL_inv_mul_mem_blockDiagSubgroup`
show that every matrix `m ∈ autMatrixSubgroup q` factors as `permMatrixGL k π * g` with
`π ∈ skeletonSet m.val` and `g ∈ blockDiagSubgroup q`. Consequently, `blockDiagSubgroup q` is a
normal subgroup of `autMatrixSubgroup q` (`blockDiagSubgroup_le_autMatrixSubgroup`,
`normal_blockDiagAutSubgroup`), and assigning each `m ∈ autMatrixSubgroup q` the coset of any of
its skeleton permutations defines a surjective group homomorphism `autMatrixToQuotientPerm hq` onto
`compatiblePermSubgroup q ⧸ invariantPermSubgroup q` with kernel `blockDiagAutSubgroup q`.

Combining the quotient isomorphism `autMatrixQuotientMulEquiv hq` with the canonical
order-preserving section `autMatrixPermSection hq` yields the semidirect product decompositions
`autMatrixMulEquivSemidirect hq`, `gradedAutMulEquivSemidirect hq`, and
`gradedAutMulEquivSemidirectIdx hq`, realizing
$\mathrm{Aut}_{\mathrm{gr}}(\mathcal{O}_{\mathbf{q}}(k^n)) \cong
\left(\prod_{1 \le i \le m} \mathrm{GL}_{|B_i|}(k)\right) \rtimes
(\mathcal{P}_{\mathbf{q}} / \mathcal{I}_{\mathbf{q}})$.

Finally, we specialize to the commutative case (`allOnesMatrix k n`), recovering
`gradedAutAllOnesMulEquivGL : GradedAut (allOnesMatrix k n) ≃* GL (Fin n) k`, and to parameter
matrices with pairwise distinct rows (in particular, off-diagonal entries distinct from `1`),
yielding `gradedAutMulEquivTorusSemidirect` and `gradedAutMulEquivTorusSemidirectOfOffDiagNeOne`
with `(Fin n → kˣ) ⋊[torusPermAction q] compatiblePermSubgroup q`.

## Main declarations

* `QuantumAffineSpace.block_eq_of_mem_skeletonSet_mul_ne_zero`,
  `QuantumAffineSpace.permMatrixGL_inv_mul_mem_blockDiagSubgroup`,
  `QuantumAffineSpace.eq_permMatrixGL_mul_blockDiag`: skeleton-permutation block criterion and
  block-diagonal factorization of matrices in `autMatrixSubgroup q`.
* `QuantumAffineSpace.blockDiagSubgroup_le_autMatrixSubgroup`,
  `QuantumAffineSpace.blockDiagAutSubgroup`, `QuantumAffineSpace.blockDiagAutSubgroupMulEquiv`,
  `QuantumAffineSpace.normal_blockDiagAutSubgroup`: normality of the block-diagonal subgroup inside
  `autMatrixSubgroup q`.
* `QuantumAffineSpace.skeleton_block_eq_of_mul_blockDiag`,
  `QuantumAffineSpace.skeleton_block_eq_of_mul`, `QuantumAffineSpace.autMatrixToQuotientPerm`,
  `QuantumAffineSpace.ker_autMatrixToQuotientPerm`,
  `QuantumAffineSpace.autMatrixToQuotientPerm_surjective`,
  `QuantumAffineSpace.autMatrixQuotientMulEquiv`, `QuantumAffineSpace.autMatrixPermSection`:
  canonical quotient homomorphism, kernel, surjectivity, quotient isomorphism, and splitting
  section.
* `QuantumAffineSpace.autMatrixMulEquivSemidirect`,
  `QuantumAffineSpace.gradedAutMulEquivSemidirect`,
  `QuantumAffineSpace.gradedAutMulEquivSemidirectIdx`: semidirect product decompositions of
  `autMatrixSubgroup q` and `GradedAut q`.
* `QuantumAffineSpace.allOnesMatrix`, `QuantumAffineSpace.compatiblePermSubgroup_allOnes`,
  `QuantumAffineSpace.invariantPermSubgroup_allOnes`, `QuantumAffineSpace.blockCount_allOnes`,
  `QuantumAffineSpace.autMatrixSubgroup_allOnes`,
  `QuantumAffineSpace.gradedAutAllOnesMulEquivGL`: commutative specialization.
* `QuantumAffineSpace.block_eq_singleton_of_row_injective`,
  `QuantumAffineSpace.blockCount_of_row_injective`, `QuantumAffineSpace.torusPermAction`,
  `QuantumAffineSpace.gradedAutMulEquivTorusSemidirect`,
  `QuantumAffineSpace.row_injective_of_offDiag_ne_one`,
  `QuantumAffineSpace.gradedAutMulEquivTorusSemidirectOfOffDiagNeOne`: distinct-row and
  off-diagonal-non-unit torus semidirect product specializations.

## Source correspondence

* `\label{lemskel}`: `QuantumAffineSpace.block_eq_of_mem_skeletonSet_mul_ne_zero`,
  `QuantumAffineSpace.permMatrixGL_inv_mul_mem_blockDiagSubgroup`,
  `QuantumAffineSpace.eq_permMatrixGL_mul_blockDiag`.
* `\label{lemmaPhi2}`: `QuantumAffineSpace.blockDiagSubgroup_le_autMatrixSubgroup`,
  `QuantumAffineSpace.blockDiagAutSubgroup`, `QuantumAffineSpace.normal_blockDiagAutSubgroup`.
* `\label{theoremmain}`: `QuantumAffineSpace.autMatrixToQuotientPerm`,
  `QuantumAffineSpace.autMatrixQuotientMulEquiv`, `QuantumAffineSpace.autMatrixPermSection`,
  `QuantumAffineSpace.autMatrixMulEquivSemidirect`,
  `QuantumAffineSpace.gradedAutMulEquivSemidirect`,
  `QuantumAffineSpace.gradedAutMulEquivSemidirectIdx`.
* Section 4 (commutative specialization): `QuantumAffineSpace.allOnesMatrix`,
  `QuantumAffineSpace.compatiblePermSubgroup_allOnes`,
  `QuantumAffineSpace.invariantPermSubgroup_allOnes`, `QuantumAffineSpace.blockCount_allOnes`,
  `QuantumAffineSpace.autMatrixSubgroup_allOnes`,
  `QuantumAffineSpace.gradedAutAllOnesMulEquivGL`.
* Section 4 (distinct-row corollary) and Section 1 (off-diagonal `q i j ≠ 1` specialization):
  `QuantumAffineSpace.block_eq_singleton_of_row_injective`,
  `QuantumAffineSpace.blockCount_of_row_injective`, `QuantumAffineSpace.torusPermAction`,
  `QuantumAffineSpace.gradedAutMulEquivTorusSemidirect`,
  `QuantumAffineSpace.row_injective_of_offDiag_ne_one`,
  `QuantumAffineSpace.gradedAutMulEquivTorusSemidirectOfOffDiagNeOne`.

## Formalization Notes

In `\label{lemskel}` part (2), the source states `r_π m ∈ Im Φ` under its matrix convention
`(r_π)_{ij} = δ_{i, π(j)}`, asserting `(r_π m)_{ij} = m_{π(i)j}`. Under `(r_π)_{ij} = δ_{i, π(j)}`,
left multiplication gives `(r_π m)_{ij} = m_{π⁻¹(i)j}` whereas `(r_{π⁻¹} m)_{ij} = m_{π(i)j}`, so
the correct statement is `r_{π⁻¹} m ∈ Im Φ` (equivalently `m = r_π g` with `g ∈ Im Φ`). The same
sign convention propagates to the proofs of `\label{lemmaPhi2}` and `\label{theoremmain}`, while
the statements of `\label{lemmaPhi2}`, and its corollaries hold unchanged.
-/

public section

open scoped Matrix

namespace QuantumAffineSpace

/-! ### 1. Skeleton-permutation block criterion and factorization -/

section SkeletonFactorization

variable {n : ℕ} {k : Type*} [Field k]

/-- If `m ∈ autMatrixSubgroup q` for a multiplicatively antisymmetric `q` over a field `k`,
`π ∈ skeletonSet m.val`, and `m.val (π i) j ≠ 0`, then `i` and `j` lie in the same block of `q`. -/
theorem block_eq_of_mem_skeletonSet_mul_ne_zero {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) {m : GL (Fin n) k} (hm : m ∈ autMatrixSubgroup q)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ skeletonSet m.val) {i j : Fin n}
    (hij : m.val (π i) j ≠ 0) :
    block q i = block q j := by
  have hπ_compat : π ∈ compatiblePermSubgroup q :=
    skeletonSet_subset_compatiblePermSubgroup hq hm hπ
  rw [block_eq_block_iff]
  intro s
  have h0 := (mem_autMatrixSubgroup_iff hq m).mp hm (π i) (π s) j s
  have hps : m.val (π s) s ≠ 0 := mem_skeletonSet_iff.mp hπ s
  have hprod : m.val (π i) j * m.val (π s) s ≠ 0 := mul_ne_zero hij hps
  have hsub : q (π i) (π s) - q j s = 0 := by
    by_contra hne
    exact mul_ne_zero hne hprod (by rw [← mul_assoc]; exact h0)
  have hqeq : q (π i) (π s) = q j s := sub_eq_zero.mp hsub
  exact (mem_compatiblePermSubgroup_iff.mp hπ_compat i s).symm.trans hqeq

/-- For `m ∈ autMatrixSubgroup q` and `π ∈ skeletonSet m.val`, left multiplication by
`permMatrixGL k π⁻¹` lands in `blockDiagSubgroup q`. -/
theorem permMatrixGL_inv_mul_mem_blockDiagSubgroup {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) {m : GL (Fin n) k} (hm : m ∈ autMatrixSubgroup q)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ skeletonSet m.val) :
    permMatrixGL k π⁻¹ * m ∈ blockDiagSubgroup q := by
  rw [mem_blockDiagSubgroup_iff]
  intro i j hij
  have hentry : (permMatrixGL k π⁻¹ * m).val i j = m.val (π i) j := by
    simpa only [Units.val_mul, coe_permMatrixGL] using
      permMatrix_inv_mul_matrix_apply (k := k) π m.val i j
  rw [hentry]
  by_contra hne
  exact hij (block_eq_of_mem_skeletonSet_mul_ne_zero hq hm hπ hne)

/-- Factorization of `m ∈ autMatrixSubgroup q` via any skeleton permutation `π ∈ skeletonSet m.val`:
there exists `g ∈ blockDiagSubgroup q` with `m = permMatrixGL k π * g`. -/
theorem eq_permMatrixGL_mul_blockDiag {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) {m : GL (Fin n) k} (hm : m ∈ autMatrixSubgroup q)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ skeletonSet m.val) :
    ∃ g ∈ blockDiagSubgroup q, m = permMatrixGL k π * g := by
  refine ⟨permMatrixGL k π⁻¹ * m, permMatrixGL_inv_mul_mem_blockDiagSubgroup hq hm hπ, ?_⟩
  rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

end SkeletonFactorization

/-! ### 2. Normality of the block-diagonal subgroup inside `autMatrixSubgroup q` -/

section NormalBlockDiag

variable {n : ℕ} {k : Type*} [Field k]

/-- For a multiplicatively antisymmetric parameter matrix `q` over a field `k`, every block-diagonal
invertible matrix lies in `autMatrixSubgroup q`. -/
theorem blockDiagSubgroup_le_autMatrixSubgroup {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    blockDiagSubgroup q ≤ autMatrixSubgroup q := by
  intro m hm
  rw [mem_autMatrixSubgroup_iff hq]
  intro i j s t
  by_cases his : block q i = block q s
  · by_cases hjt : block q j = block q t
    · have hqeq : q i j = q s t := by
        calc
          q i j = q s j := block_eq_block_iff.mp his j
          _ = q s t := col_eq_of_block_eq hq.mul_swap hjt s
      rw [hqeq, sub_self, zero_mul, zero_mul]
    · have h0 : m.val j t = 0 := (mem_blockDiagSubgroup_iff.mp hm) j t hjt
      rw [h0, mul_zero]
  · have h0 : m.val i s = 0 := (mem_blockDiagSubgroup_iff.mp hm) i s his
    rw [h0, mul_zero, zero_mul]

/-- The block-diagonal subgroup viewed as a subgroup of `autMatrixSubgroup q`. -/
noncomputable def blockDiagAutSubgroup (q : Matrix (Fin n) (Fin n) k) :
    Subgroup (autMatrixSubgroup q) :=
  (blockDiagSubgroup q).subgroupOf (autMatrixSubgroup q)

theorem blockDiagAutSubgroup_def (q : Matrix (Fin n) (Fin n) k) :
    blockDiagAutSubgroup q = (blockDiagSubgroup q).subgroupOf (autMatrixSubgroup q) := by rfl

@[simp, grind =]
theorem mem_blockDiagAutSubgroup_iff {q : Matrix (Fin n) (Fin n) k} {g : autMatrixSubgroup q} :
    g ∈ blockDiagAutSubgroup q ↔ g.1 ∈ blockDiagSubgroup q := by rfl

/-- When `q` is multiplicatively antisymmetric over a field `k`, `blockDiagAutSubgroup q` is
canonically isomorphic to `blockDiagSubgroup q`. -/
noncomputable def blockDiagAutSubgroupMulEquiv {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    blockDiagAutSubgroup q ≃* blockDiagSubgroup q where
  toFun g := ⟨g.1.1, g.2⟩
  invFun g := ⟨⟨g.1, blockDiagSubgroup_le_autMatrixSubgroup hq g.2⟩, g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem coe_blockDiagAutSubgroupMulEquiv_apply {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (g : blockDiagAutSubgroup q) :
    ((blockDiagAutSubgroupMulEquiv hq g : blockDiagSubgroup q) : GL (Fin n) k) = g.1.1 := by rfl

@[simp, grind =]
theorem coe_blockDiagAutSubgroupMulEquiv_symm_apply {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (g : blockDiagSubgroup q) :
    (((blockDiagAutSubgroupMulEquiv hq).symm g : blockDiagAutSubgroup q) :
      autMatrixSubgroup q).1 = g.1 := by rfl

/-- For a multiplicatively antisymmetric parameter matrix `q` over a field `k`,
`blockDiagAutSubgroup q` is a normal subgroup of `autMatrixSubgroup q`. -/
theorem normal_blockDiagAutSubgroup {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    (blockDiagAutSubgroup q).Normal := by
  refine ⟨fun m hm a ↦ ?_⟩
  rw [mem_blockDiagAutSubgroup_iff] at hm ⊢
  obtain ⟨σ, hσ⟩ := exists_mem_skeletonSet a.1
  have hσ_compat : σ ∈ compatiblePermSubgroup q :=
    skeletonSet_subset_compatiblePermSubgroup hq a.2 hσ
  have hg : permMatrixGL k σ⁻¹ * a.1 ∈ blockDiagSubgroup q :=
    permMatrixGL_inv_mul_mem_blockDiagSubgroup hq a.2 hσ
  have hconj_inner :
      (permMatrixGL k σ⁻¹ * a.1) * m.1 * (permMatrixGL k σ⁻¹ * a.1)⁻¹ ∈ blockDiagSubgroup q :=
    (blockDiagSubgroup q).mul_mem ((blockDiagSubgroup q).mul_mem hg hm)
      ((blockDiagSubgroup q).inv_mem hg)
  have hconj := permMatrixGL_conj_mem_blockDiagSubgroup hconj_inner hσ_compat
  have heq :
      permMatrixGL k σ * ((permMatrixGL k σ⁻¹ * a.1) * m.1 * (permMatrixGL k σ⁻¹ * a.1)⁻¹) *
        permMatrixGL k σ⁻¹ = a.1 * m.1 * a.1⁻¹ := by
    have hinv : (permMatrixGL k σ⁻¹ * a.1)⁻¹ = a.1⁻¹ * permMatrixGL k σ := by
      rw [mul_inv_rev, ← map_inv, inv_inv]
    rw [hinv]
    have h1 : permMatrixGL k σ * permMatrixGL k σ⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    calc
      permMatrixGL k σ * ((permMatrixGL k σ⁻¹ * a.1) * m.1 * (a.1⁻¹ * permMatrixGL k σ)) *
          permMatrixGL k σ⁻¹
          = (permMatrixGL k σ * permMatrixGL k σ⁻¹) * (a.1 * m.1 * a.1⁻¹) *
              (permMatrixGL k σ * permMatrixGL k σ⁻¹) := by group
      _ = a.1 * m.1 * a.1⁻¹ := by rw [h1, one_mul, mul_one]
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, heq] using hconj

end NormalBlockDiag

/-! ### 3. Quotient homomorphism, section, and semidirect product decomposition -/

section MainTheorem

variable {n : ℕ} {k : Type*} [Field k]

/-- Multiplying `m ∈ autMatrixSubgroup q` on the right by `g ∈ blockDiagSubgroup q` changes any
skeleton permutation only by an invariant compatible permutation: `π⁻¹ * σ` preserves every block
of `q`. -/
theorem skeleton_block_eq_of_mul_blockDiag {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) {m g : GL (Fin n) k} (hm : m ∈ autMatrixSubgroup q)
    (hg : g ∈ blockDiagSubgroup q) {π σ : Equiv.Perm (Fin n)} (hπ : π ∈ skeletonSet m.val)
    (hσ : σ ∈ skeletonSet (m * g).val) (i : Fin n) :
    block q (π⁻¹ (σ i)) = block q i := by
  have hne : (m * g).val (σ i) i ≠ 0 := mem_skeletonSet_iff.mp hσ i
  have hsum : (∑ l : Fin n, m.val (σ i) l * g.val l i) ≠ 0 := by
    simpa only [Units.val_mul, Matrix.mul_apply] using hne
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hm_ne : m.val (σ i) l ≠ 0 := left_ne_zero_of_mul hl
  have hg_ne : g.val l i ≠ 0 := right_ne_zero_of_mul hl
  have hbl : block q l = block q i := by
    by_contra hbl_ne
    exact hg_ne ((mem_blockDiagSubgroup_iff.mp hg) l i hbl_ne)
  have hm_ne' : m.val (π (π⁻¹ (σ i))) l ≠ 0 := by
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hm_ne
  have hbp : block q (π⁻¹ (σ i)) = block q l :=
    block_eq_of_mem_skeletonSet_mul_ne_zero hq hm hπ hm_ne'
  exact hbp.trans hbl

/-- For `m₁, m₂ ∈ autMatrixSubgroup q` with skeleton permutations `π, σ` and `τ` a skeleton
permutation of `m₁ * m₂`, `π⁻¹ (τ i)` and `σ i` lie in the same block for every `i : Fin n`. -/
theorem skeleton_block_eq_of_mul {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) {m₁ m₂ : GL (Fin n) k} (hm₁ : m₁ ∈ autMatrixSubgroup q)
    (hm₂ : m₂ ∈ autMatrixSubgroup q) {π σ τ : Equiv.Perm (Fin n)}
    (hπ : π ∈ skeletonSet m₁.val) (hσ : σ ∈ skeletonSet m₂.val)
    (hτ : τ ∈ skeletonSet (m₁ * m₂).val) (i : Fin n) :
    block q (π⁻¹ (τ i)) = block q (σ i) := by
  have hne : (m₁ * m₂).val (τ i) i ≠ 0 := mem_skeletonSet_iff.mp hτ i
  have hsum : (∑ l : Fin n, m₁.val (τ i) l * m₂.val l i) ≠ 0 := by
    simpa only [Units.val_mul, Matrix.mul_apply] using hne
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hm₁_ne : m₁.val (τ i) l ≠ 0 := left_ne_zero_of_mul hl
  have hm₂_ne : m₂.val l i ≠ 0 := right_ne_zero_of_mul hl
  have hm₁_ne' : m₁.val (π (π⁻¹ (τ i))) l ≠ 0 := by
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hm₁_ne
  have hbp : block q (π⁻¹ (τ i)) = block q l :=
    block_eq_of_mem_skeletonSet_mul_ne_zero hq hm₁ hπ hm₁_ne'
  have hm₂_ne' : m₂.val (σ (σ⁻¹ l)) i ≠ 0 := by
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hm₂_ne
  have hbs_inv : block q (σ⁻¹ l) = block q i :=
    block_eq_of_mem_skeletonSet_mul_ne_zero hq hm₂ hσ hm₂_ne'
  have hσ_compat : σ ∈ compatiblePermSubgroup q :=
    skeletonSet_subset_compatiblePermSubgroup hq hm₂ hσ
  have hbs : block q l = block q (σ i) := by
    have h := (block_perm_eq_iff hσ_compat (σ⁻¹ l) i).mpr hbs_inv
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using h
  exact hbp.trans hbs

private lemma quotientMk_eq_of_skeleton_mul_blockDiag {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) {m g : GL (Fin n) k} (hm : m ∈ autMatrixSubgroup q)
    (hg : g ∈ blockDiagSubgroup q) {π σ : Equiv.Perm (Fin n)} (hπ : π ∈ skeletonSet m.val)
    (hσ : σ ∈ skeletonSet (m * g).val) :
    (QuotientGroup.mk
        (⟨π, skeletonSet_subset_compatiblePermSubgroup hq hm hπ⟩ : compatiblePermSubgroup q) :
      compatiblePermSubgroup q ⧸ invariantPermSubgroup q) =
      QuotientGroup.mk
        ⟨σ, skeletonSet_subset_compatiblePermSubgroup hq
          ((autMatrixSubgroup q).mul_mem hm
            (blockDiagSubgroup_le_autMatrixSubgroup hq hg)) hσ⟩ := by
  rw [QuotientGroup.eq, mem_invariantPermSubgroup_iff_block_apply]
  intro i
  exact skeleton_block_eq_of_mul_blockDiag hq hm hg hπ hσ i

private lemma quotientMk_eq_of_skeleton_same {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) {m : GL (Fin n) k} (hm : m ∈ autMatrixSubgroup q)
    {π σ : Equiv.Perm (Fin n)} (hπ : π ∈ skeletonSet m.val) (hσ : σ ∈ skeletonSet m.val) :
    (QuotientGroup.mk
        (⟨π, skeletonSet_subset_compatiblePermSubgroup hq hm hπ⟩ : compatiblePermSubgroup q) :
      compatiblePermSubgroup q ⧸ invariantPermSubgroup q) =
      QuotientGroup.mk
        ⟨σ, skeletonSet_subset_compatiblePermSubgroup hq hm hσ⟩ := by
  have hσ' : σ ∈ skeletonSet (m * (1 : GL (Fin n) k)).val := by simpa only [mul_one] using hσ
  exact quotientMk_eq_of_skeleton_mul_blockDiag hq hm (blockDiagSubgroup q).one_mem hπ hσ'

/-- The canonical group homomorphism
`autMatrixSubgroup q →* compatiblePermSubgroup q ⧸ invariantPermSubgroup q` sending a matrix `m`
to the coset of any of its skeleton permutations. -/
noncomputable def autMatrixToQuotientPerm {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    autMatrixSubgroup q →* (compatiblePermSubgroup q ⧸ invariantPermSubgroup q) where
  toFun m :=
    QuotientGroup.mk
      ⟨(exists_mem_skeletonSet m.1).choose,
        skeletonSet_subset_compatiblePermSubgroup hq m.2 (exists_mem_skeletonSet m.1).choose_spec⟩
  map_one' := by
    have h1 : (1 : Equiv.Perm (Fin n)) ∈ skeletonSet ((1 : autMatrixSubgroup q).1).val := by
      have h : (1 : Equiv.Perm (Fin n)) ∈ skeletonSet (permMatrix k (1 : Equiv.Perm (Fin n))) := by
        rw [skeletonSet_permMatrix]
        exact Set.mem_singleton _
      simpa only [permMatrix_one, Subgroup.coe_one, Units.val_one] using h
    have heq := quotientMk_eq_of_skeleton_same hq (1 : autMatrixSubgroup q).2
      (exists_mem_skeletonSet (1 : autMatrixSubgroup q).1).choose_spec h1
    exact heq.trans (QuotientGroup.mk_one _)
  map_mul' m₁ m₂ := by
    set π := (exists_mem_skeletonSet m₁.1).choose
    have hπ : π ∈ skeletonSet m₁.1.val := (exists_mem_skeletonSet m₁.1).choose_spec
    set σ := (exists_mem_skeletonSet m₂.1).choose
    have hσ : σ ∈ skeletonSet m₂.1.val := (exists_mem_skeletonSet m₂.1).choose_spec
    set τ := (exists_mem_skeletonSet (m₁ * m₂).1).choose
    have hτ : τ ∈ skeletonSet (m₁.1 * m₂.1).val := (exists_mem_skeletonSet (m₁ * m₂).1).choose_spec
    have hπ_compat : π ∈ compatiblePermSubgroup q :=
      skeletonSet_subset_compatiblePermSubgroup hq m₁.2 hπ
    have hσ_compat : σ ∈ compatiblePermSubgroup q :=
      skeletonSet_subset_compatiblePermSubgroup hq m₂.2 hσ
    have hτ_compat : τ ∈ compatiblePermSubgroup q :=
      skeletonSet_subset_compatiblePermSubgroup hq (m₁ * m₂).2 hτ
    change (QuotientGroup.mk ⟨τ, hτ_compat⟩ :
        compatiblePermSubgroup q ⧸ invariantPermSubgroup q) =
      QuotientGroup.mk ⟨π, hπ_compat⟩ * QuotientGroup.mk ⟨σ, hσ_compat⟩
    rw [← QuotientGroup.mk_mul, Eq.comm, QuotientGroup.eq,
      mem_invariantPermSubgroup_iff_block_apply]
    intro i
    have hmul_eq : block q (π⁻¹ (τ i)) = block q (σ i) :=
      skeleton_block_eq_of_mul hq m₁.2 m₂.2 hπ hσ hτ i
    have h := (block_perm_eq_iff ((compatiblePermSubgroup q).inv_mem hσ_compat)
      (π⁻¹ (τ i)) (σ i)).mpr hmul_eq
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h

theorem autMatrixToQuotientPerm_def {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (m : autMatrixSubgroup q) :
    autMatrixToQuotientPerm hq m =
      QuotientGroup.mk
        ⟨(exists_mem_skeletonSet m.1).choose,
          skeletonSet_subset_compatiblePermSubgroup hq m.2
            (exists_mem_skeletonSet m.1).choose_spec⟩ := by rfl

/-- Evaluation of `autMatrixToQuotientPerm hq` on any skeleton permutation
`π ∈ skeletonSet m.1.val`. -/
theorem autMatrixToQuotientPerm_apply_of_mem_skeletonSet {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) {m : autMatrixSubgroup q} {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ skeletonSet m.1.val) :
    autMatrixToQuotientPerm hq m =
      QuotientGroup.mk ⟨π, skeletonSet_subset_compatiblePermSubgroup hq m.2 hπ⟩ :=
  quotientMk_eq_of_skeleton_same hq m.2 (exists_mem_skeletonSet m.1).choose_spec hπ

/-- On a compatible permutation matrix `permMatrixGL k π.1`, `autMatrixToQuotientPerm hq` evaluates
to the coset `QuotientGroup.mk π`. -/
@[simp, grind =]
theorem autMatrixToQuotientPerm_permMatrixGL {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (π : compatiblePermSubgroup q) :
    autMatrixToQuotientPerm hq
        ⟨permMatrixGL k π.1, permMatrixGL_mem_autMatrixSubgroup hq π.2⟩ =
      QuotientGroup.mk π := by
  have hπ : π.1 ∈ skeletonSet (permMatrixGL k π.1).val := by
    rw [coe_permMatrixGL, skeletonSet_permMatrix]
    exact Set.mem_singleton _
  exact autMatrixToQuotientPerm_apply_of_mem_skeletonSet hq hπ

/-- The kernel of `autMatrixToQuotientPerm hq` is `blockDiagAutSubgroup q`. -/
theorem ker_autMatrixToQuotientPerm {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    (autMatrixToQuotientPerm hq).ker = blockDiagAutSubgroup q := by
  ext m
  rw [MonoidHom.mem_ker, mem_blockDiagAutSubgroup_iff]
  obtain ⟨π, hπ⟩ := exists_mem_skeletonSet m.1
  rw [autMatrixToQuotientPerm_apply_of_mem_skeletonSet hq hπ, QuotientGroup.eq_one_iff]
  constructor
  · intro hπ_inv
    have hrπ : permMatrixGL k π ∈ blockDiagSubgroup q :=
      permMatrixGL_mem_blockDiagSubgroup_of_mem_invariantPermSubgroup hπ_inv
    have hrm : permMatrixGL k π⁻¹ * m.1 ∈ blockDiagSubgroup q :=
      permMatrixGL_inv_mul_mem_blockDiagSubgroup hq m.2 hπ
    have hm_eq : permMatrixGL k π * (permMatrixGL k π⁻¹ * m.1) = m.1 := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rw [← hm_eq]
    exact (blockDiagSubgroup q).mul_mem hrπ hrm
  · intro hm_bd
    rw [mem_invariantPermSubgroup_iff_block_apply]
    intro i
    by_contra hne
    exact mem_skeletonSet_iff.mp hπ i ((mem_blockDiagSubgroup_iff.mp hm_bd) (π i) i hne)

/-- `autMatrixToQuotientPerm hq` is surjective onto
`compatiblePermSubgroup q ⧸ invariantPermSubgroup q`. -/
theorem autMatrixToQuotientPerm_surjective {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    Function.Surjective (autMatrixToQuotientPerm hq) := by
  intro x
  induction x using QuotientGroup.induction_on with
  | H π =>
    exact ⟨⟨permMatrixGL k π.1, permMatrixGL_mem_autMatrixSubgroup hq π.2⟩,
      autMatrixToQuotientPerm_permMatrixGL hq π⟩

/-- The canonical quotient isomorphism
`autMatrixSubgroup q ⧸ blockDiagAutSubgroup q ≃* compatiblePermSubgroup q ⧸ invariantPermSubgroup q`
induced by `autMatrixToQuotientPerm hq`. -/
noncomputable def autMatrixQuotientMulEquiv {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    let _ := normal_blockDiagAutSubgroup hq
    (autMatrixSubgroup q ⧸ blockDiagAutSubgroup q) ≃*
      (compatiblePermSubgroup q ⧸ invariantPermSubgroup q) :=
  let _ := normal_blockDiagAutSubgroup hq
  (QuotientGroup.quotientMulEquivOfEq (ker_autMatrixToQuotientPerm hq).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (autMatrixToQuotientPerm hq)
      (autMatrixToQuotientPerm_surjective hq))

theorem autMatrixQuotientMulEquiv_def {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    autMatrixQuotientMulEquiv hq =
      let _ := normal_blockDiagAutSubgroup hq
      (QuotientGroup.quotientMulEquivOfEq (ker_autMatrixToQuotientPerm hq).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective (autMatrixToQuotientPerm hq)
          (autMatrixToQuotientPerm_surjective hq)) := by rfl

theorem autMatrixQuotientMulEquiv_mk {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (m : autMatrixSubgroup q) :
    let _ := normal_blockDiagAutSubgroup hq
    autMatrixQuotientMulEquiv hq (QuotientGroup.mk m) = autMatrixToQuotientPerm hq m := by
  rfl

theorem autMatrixQuotientMulEquiv_symm_mk {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (π : compatiblePermSubgroup q) :
    let _ := normal_blockDiagAutSubgroup hq
    (autMatrixQuotientMulEquiv hq).symm (QuotientGroup.mk π) =
      QuotientGroup.mk
        ⟨permMatrixGL k π.1, permMatrixGL_mem_autMatrixSubgroup hq π.2⟩ := by
  let _ := normal_blockDiagAutSubgroup hq
  apply (autMatrixQuotientMulEquiv hq).injective
  rw [MulEquiv.apply_symm_apply, autMatrixQuotientMulEquiv_mk,
    autMatrixToQuotientPerm_permMatrixGL]

/-- The canonical order-preserving splitting section
`compatiblePermSubgroup q ⧸ invariantPermSubgroup q →* autMatrixSubgroup q` obtained by restricting
the codomain of `blockPermMatrixSection hq.mul_swap`. -/
noncomputable def autMatrixPermSection {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    (compatiblePermSubgroup q ⧸ invariantPermSubgroup q) →* autMatrixSubgroup q where
  toFun x :=
    ⟨blockPermMatrixSection hq.mul_swap x, by
      rw [blockPermMatrixSection_def, MonoidHom.comp_apply, MonoidHom.comp_apply,
        Subgroup.coe_subtype]
      exact permMatrixGL_mem_autMatrixSubgroup hq (blockPermSection hq.mul_swap x).2⟩
  map_one' := Subtype.ext (map_one (blockPermMatrixSection hq.mul_swap))
  map_mul' x y := Subtype.ext (map_mul (blockPermMatrixSection hq.mul_swap) x y)

@[simp, grind =]
theorem coe_autMatrixPermSection_apply {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (x : compatiblePermSubgroup q ⧸ invariantPermSubgroup q) :
    ((autMatrixPermSection hq x : autMatrixSubgroup q) : GL (Fin n) k) =
      blockPermMatrixSection hq.mul_swap x := by rfl

/-- `autMatrixPermSection hq` is a right inverse to `autMatrixToQuotientPerm hq`. -/
@[simp]
theorem autMatrixToQuotientPerm_comp_section {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    (autMatrixToQuotientPerm hq).comp (autMatrixPermSection hq) = MonoidHom.id _ := by
  refine MonoidHom.ext fun x ↦ ?_
  rw [MonoidHom.comp_apply, MonoidHom.id_apply]
  have hsec : autMatrixPermSection hq x =
      ⟨permMatrixGL k (blockPermSection hq.mul_swap x).1,
        permMatrixGL_mem_autMatrixSubgroup hq (blockPermSection hq.mul_swap x).2⟩ := by
    apply Subtype.ext
    rw [coe_autMatrixPermSection_apply, blockPermMatrixSection_def]
    rfl
  rw [hsec, autMatrixToQuotientPerm_permMatrixGL hq]
  exact quotientMk_blockPermSection hq.mul_swap x

private noncomputable def blockDiagFinToAut {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    (∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) →* autMatrixSubgroup q :=
  (blockDiagAutSubgroup q).subtype.comp
    ((blockDiagAutSubgroupMulEquiv hq).symm.toMonoidHom.comp
      (blockDiagFinMulEquivRange q).toMonoidHom)

private lemma coe_blockDiagFinToAut {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric)
    (M : ∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) :
    ((blockDiagFinToAut hq M : autMatrixSubgroup q) : GL (Fin n) k) =
      blockDiagFinEmbedding q M := by
  simp only [blockDiagFinToAut, MonoidHom.comp_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom, coe_blockDiagAutSubgroupMulEquiv_symm_apply,
    coe_blockDiagFinMulEquivRange]

private noncomputable def semidirectToAutMatrix {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    ((∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) ⋊[
        blockPermFinConjAction hq.mul_swap]
      (compatiblePermSubgroup q ⧸ invariantPermSubgroup q)) →* autMatrixSubgroup q :=
  SemidirectProduct.lift (blockDiagFinToAut hq) (autMatrixPermSection hq) fun x ↦
    MonoidHom.ext fun M ↦ Subtype.ext <| by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        Subgroup.coe_mul, Subgroup.coe_inv, coe_blockDiagFinToAut, coe_autMatrixPermSection_apply]
      exact blockDiagFinEmbedding_blockPermFinConjAction hq.mul_swap x M

private lemma semidirectToAutMatrix_apply {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric)
    (p : (∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) ⋊[
        blockPermFinConjAction hq.mul_swap]
      (compatiblePermSubgroup q ⧸ invariantPermSubgroup q)) :
    semidirectToAutMatrix hq p = blockDiagFinToAut hq p.left * autMatrixPermSection hq p.right := by
  rfl

/-- Semidirect product decomposition of `autMatrixSubgroup q` over `blockQuotient q`. -/
noncomputable def autMatrixMulEquivSemidirect {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    autMatrixSubgroup q ≃*
      (∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) ⋊[
        blockPermFinConjAction hq.mul_swap]
      (compatiblePermSubgroup q ⧸ invariantPermSubgroup q) :=
  (MulEquiv.ofBijective (semidirectToAutMatrix hq)
    (by
      constructor
      · rw [injective_iff_map_eq_one]
        rintro ⟨M, x⟩ hMx
        rw [semidirectToAutMatrix_apply] at hMx
        have hval : blockDiagFinEmbedding q M * blockPermMatrixSection hq.mul_swap x = 1 := by
          simpa only [Subgroup.coe_mul, Subgroup.coe_one, coe_blockDiagFinToAut,
            coe_autMatrixPermSection_apply] using congr_arg Subtype.val hMx
        have hx : x = 1 := by
          have hmap := congr_arg (autMatrixToQuotientPerm hq) hMx
          rw [map_mul, map_one] at hmap
          have hM_ker : autMatrixToQuotientPerm hq (blockDiagFinToAut hq M) = 1 := by
            rw [← MonoidHom.mem_ker, ker_autMatrixToQuotientPerm hq, mem_blockDiagAutSubgroup_iff,
              coe_blockDiagFinToAut, ← range_blockDiagFinEmbedding q]
            exact ⟨M, rfl⟩
          rw [hM_ker, one_mul] at hmap
          have hsec : autMatrixToQuotientPerm hq (autMatrixPermSection hq x) = x :=
            DFunLike.congr_fun (autMatrixToQuotientPerm_comp_section hq) x
          exact hsec.symm.trans hmap
        subst hx
        rw [map_one, mul_one] at hval
        have hM : M = 1 := by
          apply blockDiagFinEmbedding_injective q
          rw [hval, map_one]
        subst hM
        rfl
      · intro m
        set x := autMatrixToQuotientPerm hq m
        have hg_ker : m * (autMatrixPermSection hq x)⁻¹ ∈ (autMatrixToQuotientPerm hq).ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv]
          have hsec : autMatrixToQuotientPerm hq (autMatrixPermSection hq x) = x :=
            DFunLike.congr_fun (autMatrixToQuotientPerm_comp_section hq) x
          rw [hsec, mul_inv_cancel]
        rw [ker_autMatrixToQuotientPerm hq, mem_blockDiagAutSubgroup_iff] at hg_ker
        let M :=
          (blockDiagFinMulEquivRange q).symm ⟨(m * (autMatrixPermSection hq x)⁻¹).1, hg_ker⟩
        refine ⟨⟨M, x⟩, Subtype.ext ?_⟩
        have hM_eq :
            blockDiagFinEmbedding q M = m.1 * (blockPermMatrixSection hq.mul_swap x)⁻¹ := by
          have h : ((blockDiagFinMulEquivRange q M : blockDiagSubgroup q) : GL (Fin n) k) =
              (m * (autMatrixPermSection hq x)⁻¹).1 :=
            congr_arg Subtype.val ((blockDiagFinMulEquivRange q).apply_symm_apply
              ⟨(m * (autMatrixPermSection hq x)⁻¹).1, hg_ker⟩)
          simpa only [coe_blockDiagFinMulEquivRange, Subgroup.coe_mul, Subgroup.coe_inv,
            coe_autMatrixPermSection_apply] using h
        rw [semidirectToAutMatrix_apply, Subgroup.coe_mul, coe_blockDiagFinToAut,
          coe_autMatrixPermSection_apply, hM_eq, inv_mul_cancel_right])).symm

/-- Evaluation of the inverse of `autMatrixMulEquivSemidirect hq` on a semidirect product element
`(M, x)` equals `blockDiagFinEmbedding q M * blockPermMatrixSection hq.mul_swap x`. -/
@[simp, grind =]
theorem coe_autMatrixMulEquivSemidirect_symm_apply {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric)
    (p : (∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) ⋊[
        blockPermFinConjAction hq.mul_swap]
      (compatiblePermSubgroup q ⧸ invariantPermSubgroup q)) :
    (((autMatrixMulEquivSemidirect hq).symm p : autMatrixSubgroup q) : GL (Fin n) k) =
      blockDiagFinEmbedding q p.left * blockPermMatrixSection hq.mul_swap p.right := by
  change (semidirectToAutMatrix hq p : GL (Fin n) k) = _
  rw [semidirectToAutMatrix_apply, Subgroup.coe_mul, coe_blockDiagFinToAut,
    coe_autMatrixPermSection_apply]

@[simp, grind =]
theorem autMatrixMulEquivSemidirect_apply_right {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (m : autMatrixSubgroup q) :
    (autMatrixMulEquivSemidirect hq m).right = autMatrixToQuotientPerm hq m := by
  have h := congr_arg SemidirectProduct.right ((autMatrixMulEquivSemidirect hq).apply_symm_apply
    (autMatrixMulEquivSemidirect hq m))
  have hm := congr_arg (fun a : autMatrixSubgroup q ↦ autMatrixToQuotientPerm hq a)
    ((autMatrixMulEquivSemidirect hq).symm_apply_apply m)
  set p := autMatrixMulEquivSemidirect hq m
  have hp : ((autMatrixMulEquivSemidirect hq).symm p) =
      blockDiagFinToAut hq p.left * autMatrixPermSection hq p.right := rfl
  rw [hp, map_mul] at hm
  have hM_ker : autMatrixToQuotientPerm hq (blockDiagFinToAut hq p.left) = 1 := by
    rw [← MonoidHom.mem_ker, ker_autMatrixToQuotientPerm hq, mem_blockDiagAutSubgroup_iff,
      coe_blockDiagFinToAut, ← range_blockDiagFinEmbedding q]
    exact ⟨p.left, rfl⟩
  rw [hM_ker, one_mul] at hm
  have hsec : autMatrixToQuotientPerm hq (autMatrixPermSection hq p.right) = p.right :=
    DFunLike.congr_fun (autMatrixToQuotientPerm_comp_section hq) p.right
  exact (hsec.symm.trans hm)

@[simp, grind =]
theorem blockDiagFinEmbedding_autMatrixMulEquivSemidirect_apply_left
    {q : Matrix (Fin n) (Fin n) k} (hq : q.IsMultAntisymmetric) (m : autMatrixSubgroup q) :
    blockDiagFinEmbedding q (autMatrixMulEquivSemidirect hq m).left =
      m.1 * (blockPermMatrixSection hq.mul_swap (autMatrixToQuotientPerm hq m))⁻¹ := by
  have h := congr_arg Subtype.val ((autMatrixMulEquivSemidirect hq).symm_apply_apply m)
  rw [coe_autMatrixMulEquivSemidirect_symm_apply, autMatrixMulEquivSemidirect_apply_right] at h
  exact eq_mul_inv_of_mul_eq h

/-- Semidirect product decomposition of `GradedAut q` indexed by `blockQuotient q`. -/
noncomputable def gradedAutMulEquivSemidirect {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    GradedAut q ≃*
      (∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) ⋊[
        blockPermFinConjAction hq.mul_swap]
      (compatiblePermSubgroup q ⧸ invariantPermSubgroup q) :=
  (gradedAutMulEquivAutMatrix q).trans (autMatrixMulEquivSemidirect hq)

theorem gradedAutMulEquivSemidirect_def {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    gradedAutMulEquivSemidirect hq =
      (gradedAutMulEquivAutMatrix q).trans (autMatrixMulEquivSemidirect hq) := by rfl

@[simp, grind =]
theorem autMatrix_gradedAutMulEquivSemidirect_symm {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric)
    (p : (∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) ⋊[
        blockPermFinConjAction hq.mul_swap]
      (compatiblePermSubgroup q ⧸ invariantPermSubgroup q)) :
    autMatrix q ((gradedAutMulEquivSemidirect hq).symm p) =
      blockDiagFinEmbedding q p.left * blockPermMatrixSection hq.mul_swap p.right := by
  rw [← gradedAutRep_apply]
  simp only [gradedAutMulEquivSemidirect_def, MulEquiv.symm_trans_apply,
    gradedAutRep_gradedAutMulEquivAutMatrix_symm, coe_autMatrixMulEquivSemidirect_symm_apply]

@[simp, grind =]
theorem gradedAutMulEquivSemidirect_apply_right {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (f : GradedAut q) :
    (gradedAutMulEquivSemidirect hq f).right =
      autMatrixToQuotientPerm hq (gradedAutMulEquivAutMatrix q f) := by
  simp only [gradedAutMulEquivSemidirect_def, MulEquiv.trans_apply,
    autMatrixMulEquivSemidirect_apply_right]

@[simp, grind =]
theorem blockDiagFinEmbedding_gradedAutMulEquivSemidirect_apply_left
    {q : Matrix (Fin n) (Fin n) k} (hq : q.IsMultAntisymmetric) (f : GradedAut q) :
    blockDiagFinEmbedding q (gradedAutMulEquivSemidirect hq f).left =
      autMatrix q f *
        (blockPermMatrixSection hq.mul_swap
          (autMatrixToQuotientPerm hq (gradedAutMulEquivAutMatrix q f)))⁻¹ := by
  rw [← gradedAutRep_apply]
  simp only [gradedAutMulEquivSemidirect_def, MulEquiv.trans_apply,
    blockDiagFinEmbedding_autMatrixMulEquivSemidirect_apply_left,
    coe_gradedAutMulEquivAutMatrix_apply]

/-- Canonical isomorphism between the `Fin (blockCount q)`-indexed and `blockQuotient q`-indexed
semidirect products. -/
noncomputable def semidirectIdxToFinEquiv {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    (∀ i : Fin (blockCount q), GL (Fin (blockByIdx q i).card) k) ⋊[
        blockPermIdxConjAction hq.mul_swap]
      (compatiblePermSubgroup q ⧸ invariantPermSubgroup q) ≃*
    (∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) ⋊[
        blockPermFinConjAction hq.mul_swap]
      (compatiblePermSubgroup q ⧸ invariantPermSubgroup q) where
  toFun p := ⟨blockDiagIdxEquiv q p.left, p.right⟩
  invFun p := ⟨(blockDiagIdxEquiv q).symm p.left, p.right⟩
  left_inv p := by
    cases p
    simp
  right_inv p := by
    cases p
    simp
  map_mul' p₁ p₂ := by
    cases p₁ with | mk M₁ x₁ =>
    cases p₂ with | mk M₂ x₂ =>
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, map_mul]
      congr 1
      apply blockDiagFinEmbedding_injective q
      rw [← blockDiagIdxEmbedding_apply,
        blockDiagIdxEmbedding_blockPermIdxConjAction hq.mul_swap x₁ M₂,
        blockDiagFinEmbedding_blockPermFinConjAction hq.mul_swap x₁ (blockDiagIdxEquiv q M₂),
        blockDiagIdxEmbedding_apply]
    · rfl

@[simp, grind =]
theorem semidirectIdxToFinEquiv_apply_left {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric)
    (p : (∀ i : Fin (blockCount q), GL (Fin (blockByIdx q i).card) k) ⋊[
        blockPermIdxConjAction hq.mul_swap]
      (compatiblePermSubgroup q ⧸ invariantPermSubgroup q)) :
    (semidirectIdxToFinEquiv hq p).left = blockDiagIdxEquiv q p.left := by rfl

@[simp, grind =]
theorem semidirectIdxToFinEquiv_apply_right {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric)
    (p : (∀ i : Fin (blockCount q), GL (Fin (blockByIdx q i).card) k) ⋊[
        blockPermIdxConjAction hq.mul_swap]
      (compatiblePermSubgroup q ⧸ invariantPermSubgroup q)) :
    (semidirectIdxToFinEquiv hq p).right = p.right := by rfl

/-- Semidirect product decomposition of `GradedAut q` indexed by `Fin (blockCount q)`, realizing
$\mathrm{Aut}_{\mathrm{gr}}(\mathcal{O}_{\mathbf{q}}(k^n)) \cong
\left(\prod_{1 \le i \le m} \mathrm{GL}_{|B_i|}(k)\right) \rtimes
(\mathcal{P}_{\mathbf{q}} / \mathcal{I}_{\mathbf{q}})$. -/
noncomputable def gradedAutMulEquivSemidirectIdx {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    GradedAut q ≃*
      (∀ i : Fin (blockCount q), GL (Fin (blockByIdx q i).card) k) ⋊[
        blockPermIdxConjAction hq.mul_swap]
      (compatiblePermSubgroup q ⧸ invariantPermSubgroup q) :=
  (gradedAutMulEquivSemidirect hq).trans (semidirectIdxToFinEquiv hq).symm

theorem gradedAutMulEquivSemidirectIdx_def {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    gradedAutMulEquivSemidirectIdx hq =
      (gradedAutMulEquivSemidirect hq).trans (semidirectIdxToFinEquiv hq).symm := by rfl

@[simp, grind =]
theorem autMatrix_gradedAutMulEquivSemidirectIdx_symm {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric)
    (p : (∀ i : Fin (blockCount q), GL (Fin (blockByIdx q i).card) k) ⋊[
        blockPermIdxConjAction hq.mul_swap]
      (compatiblePermSubgroup q ⧸ invariantPermSubgroup q)) :
    autMatrix q ((gradedAutMulEquivSemidirectIdx hq).symm p) =
      blockDiagIdxEmbedding q p.left * blockPermMatrixSection hq.mul_swap p.right := by
  simp only [gradedAutMulEquivSemidirectIdx_def, MulEquiv.symm_trans_apply,
    autMatrix_gradedAutMulEquivSemidirect_symm]
  rw [MulEquiv.symm_symm, semidirectIdxToFinEquiv_apply_left, semidirectIdxToFinEquiv_apply_right,
    ← blockDiagIdxEmbedding_apply]

@[simp, grind =]
theorem gradedAutMulEquivSemidirectIdx_apply_right {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (f : GradedAut q) :
    (gradedAutMulEquivSemidirectIdx hq f).right =
      autMatrixToQuotientPerm hq (gradedAutMulEquivAutMatrix q f) := by
  change ((semidirectIdxToFinEquiv hq).symm (gradedAutMulEquivSemidirect hq f)).right = _
  rw [← gradedAutMulEquivSemidirect_apply_right hq f]
  rfl

end MainTheorem

/-! ### 4. Commutative specialization (all-ones parameter matrix) -/

section CommutativeSpecialization

variable {n : ℕ}

/-- The `n × n` all-ones matrix corresponding to the commutative polynomial ring
$k[x_1, \dots, x_n]$. -/
def allOnesMatrix (k : Type*) [One k] (n : ℕ) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def (k : Type*) [One k] (n : ℕ) :
    allOnesMatrix k n = Matrix.of fun _ _ ↦ (1 : k) := by rfl

@[simp, grind =]
theorem allOnesMatrix_apply (k : Type*) [One k] (n : ℕ) (i j : Fin n) :
    allOnesMatrix k n i j = 1 := by rfl

/-- The all-ones matrix is multiplicatively antisymmetric over any monoid. -/
theorem isMultAntisymmetric_allOnesMatrix (k : Type*) [Monoid k] (n : ℕ) :
    (allOnesMatrix k n).IsMultAntisymmetric :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ mul_one 1⟩

/-- Every permutation of `Fin n` is compatible with the all-ones matrix. -/
@[simp]
theorem compatiblePermSubgroup_allOnes (k : Type*) [One k] (n : ℕ) :
    compatiblePermSubgroup (allOnesMatrix k n) = ⊤ := by
  ext π
  simp

/-- Every compatible permutation of the all-ones matrix is invariant. -/
@[simp]
theorem invariantPermSubgroup_allOnes (k : Type*) [One k] (n : ℕ) :
    invariantPermSubgroup (allOnesMatrix k n) = ⊤ := by
  ext π
  rw [mem_invariantPermSubgroup_iff_row]
  exact ⟨fun _ ↦ Subgroup.mem_top π, fun _ _ _ ↦ rfl⟩

/-- For `n > 0`, the all-ones matrix has a single block. -/
theorem blockCount_allOnes (k : Type*) [One k] {n : ℕ} (hn : 0 < n) :
    blockCount (allOnesMatrix k n) = 1 := by
  have : Subsingleton (blockQuotient (allOnesMatrix k n)) := by
    refine ⟨fun w₁ w₂ ↦ ?_⟩
    induction w₁ using blockQuotient_ind with
    | h i =>
      induction w₂ using blockQuotient_ind with
      | h j =>
        rw [blockQuotientMk_eq_iff, block_eq_block_iff]
        intro s
        rfl
  have : Nonempty (blockQuotient (allOnesMatrix k n)) :=
    ⟨blockQuotientMk (allOnesMatrix k n) ⟨0, hn⟩⟩
  rw [blockCount_def, Fintype.card_eq_one_iff]
  exact ⟨blockQuotientMk (allOnesMatrix k n) ⟨0, hn⟩, fun w ↦ Subsingleton.elim w _⟩

/-- In the commutative case over a field `k`, every invertible `n × n` matrix belongs to
`autMatrixSubgroup (allOnesMatrix k n)`. -/
@[simp]
theorem autMatrixSubgroup_allOnes (k : Type*) [Field k] (n : ℕ) :
    autMatrixSubgroup (allOnesMatrix k n) = ⊤ := by
  ext m
  simp only [Subgroup.mem_top, iff_true]
  rw [mem_autMatrixSubgroup_iff (isMultAntisymmetric_allOnesMatrix k n)]
  intro i j s t
  simp

/-- Graded automorphism group of the commutative polynomial algebra
$\mathcal{O}_{\mathbf{1}}(k^n) = k[x_1, \dots, x_n]$ over a field `k`:
`GradedAut (allOnesMatrix k n) ≃* GL (Fin n) k`. -/
noncomputable def gradedAutAllOnesMulEquivGL (k : Type*) [Field k] (n : ℕ) :
    GradedAut (allOnesMatrix k n) ≃* GL (Fin n) k :=
  (gradedAutMulEquivAutMatrix (allOnesMatrix k n)).trans
    ((MulEquiv.subgroupCongr (autMatrixSubgroup_allOnes k n)).trans Subgroup.topEquiv)

@[simp, grind =]
theorem gradedAutAllOnesMulEquivGL_apply (k : Type*) [Field k] (n : ℕ)
    (f : GradedAut (allOnesMatrix k n)) :
    gradedAutAllOnesMulEquivGL k n f = gradedAutRep (allOnesMatrix k n) f := by
  simp only [gradedAutAllOnesMulEquivGL, MulEquiv.trans_apply, Subgroup.topEquiv_apply,
    MulEquiv.subgroupCongr_apply, coe_gradedAutMulEquivAutMatrix_apply]

end CommutativeSpecialization

/-! ### 5. Distinct-row specialization (torus semidirect product) -/

section DistinctRows

variable {n : ℕ} {k : Type*}

/-- If the rows of `q` are pairwise distinct, every block `block q i` is the singleton `{i}`. -/
theorem block_eq_singleton_of_row_injective {q : Matrix (Fin n) (Fin n) k}
    (hrow : Function.Injective fun i ↦ q i) (i : Fin n) :
    block q i = {i} := by
  ext j
  rw [mem_block_iff_row, Finset.mem_singleton, hrow.eq_iff]

/-- If the rows of `q` are pairwise distinct, `q` has exactly `n` blocks. -/
theorem blockCount_of_row_injective {q : Matrix (Fin n) (Fin n) k}
    (hrow : Function.Injective fun i ↦ q i) :
    blockCount q = n := by
  have hinj : Function.Injective (blockQuotientMk q) := by
    intro i j hij
    rw [blockQuotientMk_eq_iff, block_eq_block_iff_row] at hij
    exact hrow hij
  have hbij : Function.Bijective (blockQuotientMk q) :=
    ⟨hinj, blockQuotientMk_surjective q⟩
  calc
    blockCount q = Fintype.card (blockQuotient q) := blockCount_def q
    _ = Fintype.card (Fin n) := (Fintype.card_of_bijective hbij).symm
    _ = n := Fintype.card_fin n

/-- The left permutation action of `compatiblePermSubgroup q` on the algebraic torus
`Fin n → kˣ`, given by `(torusPermAction q π d) i = d (π.1⁻¹ i)`. -/
def torusPermAction [Monoid k] (q : Matrix (Fin n) (Fin n) k) :
    compatiblePermSubgroup q →* MulAut (Fin n → kˣ) where
  toFun π :=
    { toFun := fun d i ↦ d (π.1⁻¹ i)
      invFun := fun d i ↦ d (π.1 i)
      left_inv := fun d ↦ funext fun i ↦ by
        simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      right_inv := fun d ↦ funext fun i ↦ by
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      map_mul' := fun _ _ ↦ rfl }
  map_one' := MulEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := MulEquiv.ext fun _ ↦ funext fun _ ↦ rfl

@[simp, grind =]
theorem torusPermAction_apply [Monoid k] (q : Matrix (Fin n) (Fin n) k)
    (π : compatiblePermSubgroup q) (d : Fin n → kˣ) (i : Fin n) :
    torusPermAction q π d i = d (π.1⁻¹ i) := by rfl

/-- If `q` is multiplicatively antisymmetric over a monoid `k` and all off-diagonal entries of `q`
are distinct from `1`, then the rows of `q` are pairwise distinct. -/
theorem row_injective_of_offDiag_ne_one [Monoid k] {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (hoff : ∀ i j : Fin n, i ≠ j → q i j ≠ 1) :
    Function.Injective fun i ↦ q i := by
  intro i j hij
  by_contra hne
  have hentry : q i j = q j j := congr_fun hij j
  rw [hq.diag j] at hentry
  exact hoff i j hne hentry

section FieldDistinctRows

variable [Field k]

private def diagGL (d : Fin n → kˣ) : GL (Fin n) k where
  val := Matrix.diagonal fun i ↦ (d i : k)
  inv := Matrix.diagonal fun i ↦ ((d i)⁻¹ : kˣ)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin n ↦ (d i : k) * ((d i)⁻¹ : kˣ)) = fun _ ↦ (1 : k) := by
      funext i
      exact Units.mul_inv (d i)
    rw [h, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin n ↦ ((d i)⁻¹ : kˣ) * (d i : k)) = fun _ ↦ (1 : k) := by
      funext i
      exact Units.inv_mul (d i)
    rw [h, Matrix.diagonal_one]

private def diagGLHom : (Fin n → kˣ) →* GL (Fin n) k where
  toFun := diagGL
  map_one' := Units.ext Matrix.diagonal_one
  map_mul' _ _ := Units.ext (Matrix.diagonal_mul_diagonal _ _).symm

private lemma diagGL_mem_blockDiagSubgroup {q : Matrix (Fin n) (Fin n) k} (d : Fin n → kˣ) :
    diagGL d ∈ blockDiagSubgroup q := by
  rw [mem_blockDiagSubgroup_iff]
  intro i j hij
  have hne : i ≠ j := fun h ↦ hij (congr_arg (block q) h)
  exact Matrix.diagonal_apply_ne _ hne

private lemma diagGL_conj_permMatrixGL (π : Equiv.Perm (Fin n)) (d : Fin n → kˣ) :
    permMatrixGL k π * diagGL d * (permMatrixGL k π)⁻¹ =
      diagGL fun i ↦ d (π⁻¹ i) := by
  apply Units.ext
  ext i j
  have hval :
      (permMatrixGL k π * diagGL d * (permMatrixGL k π)⁻¹).val i j =
        (diagGL d).val (π⁻¹ i) (π⁻¹ j) := by
    rw [← map_inv]
    simpa only [Units.val_mul, coe_permMatrixGL] using
      permMatrix_mul_matrix_mul_permMatrix_inv_apply (k := k) π (diagGL d).val i j
  rw [hval]
  change Matrix.diagonal (fun a ↦ (d a : k)) (π⁻¹ i) (π⁻¹ j) =
    Matrix.diagonal (fun a ↦ (d (π⁻¹ a) : k)) i j
  by_cases hij : i = j
  · subst hij
    simp
  · have hinv_ne : π⁻¹ i ≠ π⁻¹ j := fun h ↦ hij (π⁻¹.injective h)
    rw [Matrix.diagonal_apply_ne _ hinv_ne, Matrix.diagonal_apply_ne _ hij]

private lemma diagGL_injective : Function.Injective (diagGL (n := n) (k := k)) := by
  intro d₁ d₂ h
  funext i
  apply Units.ext
  have hmat : (Matrix.diagonal fun j ↦ (d₁ j : k)) = Matrix.diagonal fun j ↦ (d₂ j : k) :=
    congr_arg Units.val h
  have hi := congr_fun (congr_fun hmat i) i
  simpa only [Matrix.diagonal_apply_eq] using hi

private noncomputable def diagGLToAut {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    (Fin n → kˣ) →* autMatrixSubgroup q where
  toFun d :=
    ⟨diagGL d, blockDiagSubgroup_le_autMatrixSubgroup hq (diagGL_mem_blockDiagSubgroup d)⟩
  map_one' := Subtype.ext (map_one diagGLHom)
  map_mul' d₁ d₂ := Subtype.ext (map_mul diagGLHom d₁ d₂)

private noncomputable def permToAut {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    compatiblePermSubgroup q →* autMatrixSubgroup q where
  toFun π := ⟨permMatrixGL k π.1, permMatrixGL_mem_autMatrixSubgroup hq π.2⟩
  map_one' := Subtype.ext (map_one (permMatrixGL k))
  map_mul' π₁ π₂ := Subtype.ext (map_mul (permMatrixGL k) π₁.1 π₂.1)

private noncomputable def torusSemidirectToAut {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) :
    ((Fin n → kˣ) ⋊[torusPermAction q] compatiblePermSubgroup q) →* autMatrixSubgroup q :=
  SemidirectProduct.lift (diagGLToAut hq) (permToAut hq) fun π ↦
    MonoidHom.ext fun d ↦ Subtype.ext (diagGL_conj_permMatrixGL π.1 d).symm

private lemma torusSemidirectToAut_apply {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric)
    (p : (Fin n → kˣ) ⋊[torusPermAction q] compatiblePermSubgroup q) :
    torusSemidirectToAut hq p = diagGLToAut hq p.left * permToAut hq p.right := by
  rfl

private lemma torusSemidirectToAut_bijective {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (hrow : Function.Injective fun i ↦ q i) :
    Function.Bijective (torusSemidirectToAut hq) := by
  have hbot : invariantPermSubgroup q = ⊥ :=
    invariantPermSubgroup_eq_bot_of_row_injective hrow
  constructor
  · rw [injective_iff_map_eq_one]
    rintro ⟨d, π⟩ hdπ
    rw [torusSemidirectToAut_apply] at hdπ
    have hval : diagGL d * permMatrixGL k π.1 = 1 := congr_arg Subtype.val hdπ
    have hπ_one : π = 1 := by
      have hmap := congr_arg (autMatrixToQuotientPerm hq) hdπ
      rw [map_mul, map_one] at hmap
      have hd_ker : autMatrixToQuotientPerm hq (diagGLToAut hq d) = 1 := by
        rw [← MonoidHom.mem_ker, ker_autMatrixToQuotientPerm hq,
          mem_blockDiagAutSubgroup_iff]
        exact diagGL_mem_blockDiagSubgroup d
      rw [hd_ker, one_mul] at hmap
      have hperm : autMatrixToQuotientPerm hq (permToAut hq π) = QuotientGroup.mk π :=
        autMatrixToQuotientPerm_permMatrixGL hq π
      rw [hperm, QuotientGroup.eq_one_iff, hbot, Subgroup.mem_bot] at hmap
      exact hmap
    subst hπ_one
    rw [Subgroup.coe_one, map_one, mul_one] at hval
    have hd_one : d = 1 := diagGL_injective (hval.trans (map_one diagGLHom).symm)
    subst hd_one
    rfl
  · intro m
    obtain ⟨π, hπ⟩ := exists_mem_skeletonSet m.1
    have hπ_compat : π ∈ compatiblePermSubgroup q :=
      skeletonSet_subset_compatiblePermSubgroup hq m.2 hπ
    have hg_bd : permMatrixGL k π⁻¹ * m.1 ∈ blockDiagSubgroup q :=
      permMatrixGL_inv_mul_mem_blockDiagSubgroup hq m.2 hπ
    have hconj_bd :
        m.1 * permMatrixGL k π⁻¹ ∈ blockDiagSubgroup q := by
      have hconj := permMatrixGL_conj_mem_blockDiagSubgroup hg_bd hπ_compat
      have heq :
          permMatrixGL k π * (permMatrixGL k π⁻¹ * m.1) * permMatrixGL k π⁻¹ =
            m.1 * permMatrixGL k π⁻¹ := by
        rw [← mul_assoc (permMatrixGL k π), ← map_mul, mul_inv_cancel, map_one, one_mul]
      rwa [heq] at hconj
    have hdiag_entry : ∀ i j : Fin n, i ≠ j → (m.1 * permMatrixGL k π⁻¹).val i j = 0 := by
      intro i j hij
      refine (mem_blockDiagSubgroup_iff.mp hconj_bd) i j ?_
      rw [block_eq_singleton_of_row_injective hrow i,
        block_eq_singleton_of_row_injective hrow j]
      exact fun h ↦ hij (Finset.singleton_injective h)
    have hdiag_ne : ∀ i : Fin n, (m.1 * permMatrixGL k π⁻¹).val i i ≠ 0 := by
      intro i
      have hentry : (m.1 * permMatrixGL k π⁻¹).val i i = m.1.val i (π⁻¹ i) := by
        simpa only [Units.val_mul, coe_permMatrixGL] using
          matrix_mul_permMatrix_inv_apply (k := k) m.1.val π i i
      rw [hentry]
      have hsk := mem_skeletonSet_iff.mp hπ (π⁻¹ i)
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using hsk
    let d : Fin n → kˣ :=
      fun i ↦ Units.mk0 ((m.1 * permMatrixGL k π⁻¹).val i i) (hdiag_ne i)
    have hdiag_eq : diagGL d = m.1 * permMatrixGL k π⁻¹ := by
      apply Units.ext
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [diagGL, d]
      · rw [hdiag_entry i j hij]
        exact Matrix.diagonal_apply_ne _ hij
    refine ⟨⟨d, ⟨π, hπ_compat⟩⟩, Subtype.ext ?_⟩
    rw [torusSemidirectToAut_apply]
    change diagGL d * permMatrixGL k π = m.1
    rw [hdiag_eq, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- When `q` is multiplicatively antisymmetric over a field `k` and has pairwise distinct rows,
`GradedAut q` is isomorphic to the semidirect product
`(Fin n → kˣ) ⋊[torusPermAction q] compatiblePermSubgroup q`. -/
noncomputable def gradedAutMulEquivTorusSemidirect {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (hrow : Function.Injective fun i ↦ q i) :
    GradedAut q ≃* (Fin n → kˣ) ⋊[torusPermAction q] compatiblePermSubgroup q :=
  (gradedAutMulEquivAutMatrix q).trans <|
    (MulEquiv.ofBijective (torusSemidirectToAut hq) (torusSemidirectToAut_bijective hq hrow)).symm

@[simp, grind =]
theorem autMatrix_gradedAutMulEquivTorusSemidirect_symm {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (hrow : Function.Injective fun i ↦ q i)
    (p : (Fin n → kˣ) ⋊[torusPermAction q] compatiblePermSubgroup q) :
    (autMatrix q ((gradedAutMulEquivTorusSemidirect hq hrow).symm p)).val =
      (Matrix.diagonal fun i ↦ (p.left i : k)) * permMatrix k p.right.1 := by
  have h1 : (gradedAutMulEquivAutMatrix q) ((gradedAutMulEquivTorusSemidirect hq hrow).symm p) =
      torusSemidirectToAut hq p := by
    change (gradedAutMulEquivAutMatrix q)
      (((gradedAutMulEquivAutMatrix q).trans
        (MulEquiv.ofBijective (torusSemidirectToAut hq)
          (torusSemidirectToAut_bijective hq hrow)).symm).symm p) = _
    rw [MulEquiv.symm_trans_apply, MulEquiv.symm_symm, MulEquiv.apply_symm_apply]
    rfl
  have h2 : (((gradedAutMulEquivAutMatrix q)
      ((gradedAutMulEquivTorusSemidirect hq hrow).symm p) : autMatrixSubgroup q) : GL (Fin n) k) =
      (torusSemidirectToAut hq p).1 := congr_arg Subtype.val h1
  rw [coe_gradedAutMulEquivAutMatrix_apply, gradedAutRep_apply] at h2
  rw [h2, torusSemidirectToAut_apply, Subgroup.coe_mul, Units.val_mul]
  change (diagGL p.left).val * (permMatrixGL k p.right.1).val = _
  rw [coe_permMatrixGL]
  rfl

@[simp, grind =]
theorem gradedAutMulEquivTorusSemidirect_symm_apply_gen {q : Matrix (Fin n) (Fin n) k}
    (hq : q.IsMultAntisymmetric) (hrow : Function.Injective fun i ↦ q i)
    (p : (Fin n → kˣ) ⋊[torusPermAction q] compatiblePermSubgroup q) (i : Fin n) :
    (gradedAutMulEquivTorusSemidirect hq hrow).symm p (gen i) =
      (p.left (p.right.1 i) : k) • (gen (p.right.1 i) : QuantumAffineSpace q) := by
  rw [gradedAutRep_apply_gen, gradedAutRep_apply]
  have hmat : (autMatrix q ((gradedAutMulEquivTorusSemidirect hq hrow).symm p)).val =
      (Matrix.diagonal fun a ↦ (p.left a : k)) * permMatrix k p.right.1 :=
    autMatrix_gradedAutMulEquivTorusSemidirect_symm hq hrow p
  simp only [hmat, matrix_mul_permMatrix_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (p.right.1 i)]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

/-- Specialization when every off-diagonal entry of a multiplicatively antisymmetric matrix `q`
is distinct from `1`: `GradedAut q ≃* (Fin n → kˣ) ⋊[torusPermAction q] compatiblePermSubgroup q`.
-/
noncomputable def gradedAutMulEquivTorusSemidirectOfOffDiagNeOne
    {q : Matrix (Fin n) (Fin n) k} (hq : q.IsMultAntisymmetric)
    (hoff : ∀ i j : Fin n, i ≠ j → q i j ≠ 1) :
    GradedAut q ≃* (Fin n → kˣ) ⋊[torusPermAction q] compatiblePermSubgroup q :=
  gradedAutMulEquivTorusSemidirect hq (row_injective_of_offDiag_ne_one hq hoff)

theorem gradedAutMulEquivTorusSemidirectOfOffDiagNeOne_def
    {q : Matrix (Fin n) (Fin n) k} (hq : q.IsMultAntisymmetric)
    (hoff : ∀ i j : Fin n, i ≠ j → q i j ≠ 1) :
    gradedAutMulEquivTorusSemidirectOfOffDiagNeOne hq hoff =
      gradedAutMulEquivTorusSemidirect hq (row_injective_of_offDiag_ne_one hq hoff) := by rfl

@[simp, grind =]
theorem gradedAutMulEquivTorusSemidirectOfOffDiagNeOne_apply
    {q : Matrix (Fin n) (Fin n) k} (hq : q.IsMultAntisymmetric)
    (hoff : ∀ i j : Fin n, i ≠ j → q i j ≠ 1) (f : GradedAut q) :
    gradedAutMulEquivTorusSemidirectOfOffDiagNeOne hq hoff f =
      gradedAutMulEquivTorusSemidirect hq (row_injective_of_offDiag_ne_one hq hoff) f := by rfl

@[simp, grind =]
theorem gradedAutMulEquivTorusSemidirectOfOffDiagNeOne_symm_apply
    {q : Matrix (Fin n) (Fin n) k} (hq : q.IsMultAntisymmetric)
    (hoff : ∀ i j : Fin n, i ≠ j → q i j ≠ 1)
    (p : (Fin n → kˣ) ⋊[torusPermAction q] compatiblePermSubgroup q) :
    (gradedAutMulEquivTorusSemidirectOfOffDiagNeOne hq hoff).symm p =
      (gradedAutMulEquivTorusSemidirect hq (row_injective_of_offDiag_ne_one hq hoff)).symm p := by
  rfl

end FieldDistinctRows

end DistinctRows

end QuantumAffineSpace
