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

public import Papers.arxiv_2502_09946.CompatiblePermutations

/-!
# Block-Diagonal Embeddings and Canonical Sections

This module formalizes the block-diagonal embedding `Φ` associated to the row-equality block
decomposition of a parameter matrix `q : Matrix (Fin n) (Fin n) k`, the characterization of its
image, conjugation invariance under compatible permutation matrices, and the canonical
order-preserving splitting section of `compatiblePermSubgroup q →* Equiv.Perm (blockQuotient q)`.

For `q : Matrix (Fin n) (Fin n) k` over a semiring `k`, `blockDiagEmbedding q` embeds
`∀ w : blockQuotient q, GL (blockOfQuotient q w) k` into `GL (Fin n) k` via `Matrix.blockDiagonal'`
and `blockDecompEquiv q`. Using the canonical order isomorphisms `blockOrderIsoFin q w`, this
identifies with `blockDiagFinEmbedding q` on
`∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k` and, via an indexing of
`blockQuotient q` by `Fin (blockCount q)`, with `blockDiagIdxEmbedding q` on
`∀ i : Fin (blockCount q), GL (Fin (blockByIdx q i).card) k`. All three embeddings are injective
with common range `blockDiagSubgroup q`.

Over a commutative ring `k`, `mem_blockDiagSubgroup_iff` characterizes `blockDiagSubgroup q` as the
invertible `n × n` matrices whose `(i, j)`-entry vanishes whenever `block q i ≠ block q j`.
Moreover, `permMatrixGL_conj_mem_blockDiagSubgroup` shows that conjugation by `permMatrixGL k π`
for any `π ∈ compatiblePermSubgroup q` preserves `blockDiagSubgroup q`, and
`permMatrixGL_mem_blockDiagSubgroup_of_mem_invariantPermSubgroup` shows that permutation matrices
of invariant compatible permutations lie in `blockDiagSubgroup q`.

Finally, for every `π : compatiblePermSubgroup q`, `ordRep q π : Equiv.Perm (Fin n)` maps each
block `blockOfQuotient q w` to its image block by the unique strictly increasing bijection. When
`q` satisfies `∀ i j, q i j * q j i = 1`, `ordRep` descends to a group homomorphism section
`blockPermSection` of the quotient projection
`compatiblePermSubgroup q →* compatiblePermSubgroup q ⧸ invariantPermSubgroup q`, inducing both
`blockPermMatrixSection` into `GL (Fin n) k` and conjugation actions `blockPermConjAction`,
`blockPermFinConjAction`, and `blockPermIdxConjAction` on the block-diagonal groups.

## Main declarations

* `QuantumAffineSpace.blockDiagMatrix`, `QuantumAffineSpace.blockDiagEmbedding`,
  `QuantumAffineSpace.blockDiagSubgroup`: block-diagonal embedding on
  `∀ w : blockQuotient q, GL (blockOfQuotient q w) k` and its range in `GL (Fin n) k`.
* `QuantumAffineSpace.blockOrderIsoFin`, `QuantumAffineSpace.blockDiagFinEquiv`,
  `QuantumAffineSpace.blockDiagFinEmbedding`, `QuantumAffineSpace.blockDiagFinMulEquivRange`:
  order-indexed block-diagonal embedding on
  `∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k`.
* `QuantumAffineSpace.blockQuotientEquivFin`, `QuantumAffineSpace.blockByIdx`,
  `QuantumAffineSpace.blockDiagIdxEmbedding`, `QuantumAffineSpace.blockDiagIdxMulEquivRange`:
  `Fin (blockCount q)`-indexed block-diagonal embedding matching
  `∏_{1 ≤ i ≤ m} GL_{|B_i|}(k)`.
* `QuantumAffineSpace.mem_blockDiagSubgroup_iff`: block-vanishing characterization of
  `blockDiagSubgroup q` over any commutative ring.
* `QuantumAffineSpace.permMatrixGL_conj_mem_blockDiagSubgroup`,
  `QuantumAffineSpace.permMatrixGL_mem_blockDiagSubgroup_of_mem_invariantPermSubgroup`:
  conjugation invariance under compatible permutation matrices and inclusion of invariant
  compatible permutation matrices.
* `QuantumAffineSpace.ordRep`, `QuantumAffineSpace.blockPermSection`,
  `QuantumAffineSpace.blockPermMatrixSection`, `QuantumAffineSpace.blockPermConjAction`,
  `QuantumAffineSpace.blockPermFinConjAction`, `QuantumAffineSpace.blockPermIdxConjAction`:
  canonical order-preserving section and induced conjugation actions on the block-diagonal groups.

## Source correspondence

* Section 4 (definition and injectivity of `Φ`): `QuantumAffineSpace.blockDiagEmbedding`,
  `QuantumAffineSpace.blockDiagFinEmbedding`, `QuantumAffineSpace.blockDiagIdxEmbedding`,
  `QuantumAffineSpace.blockDiagEmbedding_injective`,
  `QuantumAffineSpace.blockDiagFinEmbedding_injective`,
  `QuantumAffineSpace.blockDiagIdxEmbedding_injective`,
  `QuantumAffineSpace.blockDiagFinMulEquivRange`,
  `QuantumAffineSpace.blockDiagIdxMulEquivRange`.
* `\label{lemmaimphi}`: `QuantumAffineSpace.mem_blockDiagSubgroup_iff`.
* `\label{lemmaPhi0}`: `QuantumAffineSpace.permMatrixGL_conj_mem_blockDiagSubgroup`.
* `\label{theoremmain}` (auxiliary inclusion `r_π ∈ Im Φ` for `π ∈ I_q` and semidirect splitting):
  `QuantumAffineSpace.permMatrixGL_mem_blockDiagSubgroup_of_mem_invariantPermSubgroup`,
  `QuantumAffineSpace.blockPermSection`, `QuantumAffineSpace.blockPermMatrixSection`,
  `QuantumAffineSpace.blockPermConjAction`, `QuantumAffineSpace.blockPermFinConjAction`,
  `QuantumAffineSpace.blockPermIdxConjAction`.

## Formalization Notes

In the proof of `\label{lemmaPhi0}`, the source writes `(r_π m r_{π⁻¹})_{ij} = m_{π(i)π(j)}`
whereas the matrix convention `(r_π)_{ij} = δ_{i, π(j)}` gives
`(r_π m r_{π⁻¹})_{ij} = m_{π⁻¹(i)π⁻¹(j)}`. The statement of `\label{lemmaPhi0}` holds as written
because `π⁻¹ ∈ compatiblePermSubgroup q` whenever `π ∈ compatiblePermSubgroup q`.
-/

public section

open scoped Matrix

namespace QuantumAffineSpace

section BlockIndexing

variable {n : ℕ} {k : Type*}

/-- The canonical order isomorphism `Fin (blockOfQuotient q w).card ≃o blockOfQuotient q w`
enumerating a block in strictly increasing order. -/
noncomputable def blockOrderIsoFin (q : Matrix (Fin n) (Fin n) k) (w : blockQuotient q) :
    Fin (blockOfQuotient q w).card ≃o blockOfQuotient q w :=
  (blockOfQuotient q w).orderIsoOfFin rfl

theorem blockOrderIsoFin_def (q : Matrix (Fin n) (Fin n) k) (w : blockQuotient q) :
    blockOrderIsoFin q w = (blockOfQuotient q w).orderIsoOfFin rfl := by rfl

/-- A chosen enumeration of `blockQuotient q` by `Fin (blockCount q)`. -/
noncomputable def blockQuotientEquivFin (q : Matrix (Fin n) (Fin n) k) :
    blockQuotient q ≃ Fin (blockCount q) :=
  (Fintype.equivFin (blockQuotient q)).trans (Equiv.cast (congr_arg Fin (blockCount_def q).symm))

theorem blockQuotientEquivFin_def (q : Matrix (Fin n) (Fin n) k) :
    blockQuotientEquivFin q =
      (Fintype.equivFin (blockQuotient q)).trans
        (Equiv.cast (congr_arg Fin (blockCount_def q).symm)) := by rfl

/-- The `i`-th block `B_i` of `q` under `blockQuotientEquivFin q`. -/
noncomputable def blockByIdx (q : Matrix (Fin n) (Fin n) k) (i : Fin (blockCount q)) :
    Finset (Fin n) :=
  blockOfQuotient q ((blockQuotientEquivFin q).symm i)

theorem blockByIdx_def (q : Matrix (Fin n) (Fin n) k) (i : Fin (blockCount q)) :
    blockByIdx q i = blockOfQuotient q ((blockQuotientEquivFin q).symm i) := by rfl

theorem card_blockByIdx_equiv (q : Matrix (Fin n) (Fin n) k) (w : blockQuotient q) :
    (blockByIdx q (blockQuotientEquivFin q w)).card = (blockOfQuotient q w).card :=
  congr_arg Finset.card (by rw [blockByIdx_def, Equiv.symm_apply_apply])

theorem card_blockByIdx_symm (q : Matrix (Fin n) (Fin n) k) (i : Fin (blockCount q)) :
    (blockByIdx q i).card = (blockOfQuotient q ((blockQuotientEquivFin q).symm i)).card :=
  congr_arg Finset.card (blockByIdx_def q i)

end BlockIndexing

section BlockDiagEmbedding

variable {n : ℕ} {k : Type*}

/-- The `n × n` block-diagonal matrix assembled from a family of square matrices indexed by
`blockQuotient q`, placing each block along its rows and columns via `blockDecompEquiv q`. -/
noncomputable def blockDiagMatrix [Zero k] (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ w : blockQuotient q, Matrix (blockOfQuotient q w) (blockOfQuotient q w) k) :
    Matrix (Fin n) (Fin n) k :=
  Matrix.reindex (blockDecompEquiv q) (blockDecompEquiv q) (Matrix.blockDiagonal' M)

theorem blockDiagMatrix_def [Zero k] (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ w : blockQuotient q, Matrix (blockOfQuotient q w) (blockOfQuotient q w) k) :
    blockDiagMatrix q M =
      Matrix.reindex (blockDecompEquiv q) (blockDecompEquiv q) (Matrix.blockDiagonal' M) := by
  rfl

@[simp, grind =]
theorem blockDiagMatrix_apply_of_block_eq [Zero k] (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ w : blockQuotient q, Matrix (blockOfQuotient q w) (blockOfQuotient q w) k)
    {w : blockQuotient q} (a b : blockOfQuotient q w) :
    blockDiagMatrix q M a.1 b.1 = M w a b := by
  have ha : (blockDecompEquiv q).symm a.1 = ⟨w, a⟩ :=
    (blockDecompEquiv q).symm_apply_eq.mpr (blockDecompEquiv_apply q ⟨w, a⟩).symm
  have hb : (blockDecompEquiv q).symm b.1 = ⟨w, b⟩ :=
    (blockDecompEquiv q).symm_apply_eq.mpr (blockDecompEquiv_apply q ⟨w, b⟩).symm
  rw [blockDiagMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, ha, hb,
    Matrix.blockDiagonal'_apply_eq]

@[simp, grind =]
theorem blockDiagMatrix_apply_of_block_ne [Zero k] (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ w : blockQuotient q, Matrix (blockOfQuotient q w) (blockOfQuotient q w) k)
    {i j : Fin n} (h : block q i ≠ block q j) :
    blockDiagMatrix q M i j = 0 := by
  rw [blockDiagMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.blockDiagonal'_apply]
  refine dite_eq_right ?_
  rw [blockDecompEquiv_symm_apply_fst, blockDecompEquiv_symm_apply_fst, blockQuotientMk_eq_iff]
  exact h

theorem blockDiagMatrix_apply [Zero k] (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ w : blockQuotient q, Matrix (blockOfQuotient q w) (blockOfQuotient q w) k)
    (i j : Fin n) :
    blockDiagMatrix q M i j =
      if h : blockQuotientMk q i = blockQuotientMk q j then
        M (blockQuotientMk q i) ⟨i, (mem_blockOfQuotient_iff q).mpr rfl⟩
          ⟨j, (mem_blockOfQuotient_iff q).mpr h.symm⟩
      else 0 := by
  split_ifs with h
  · exact blockDiagMatrix_apply_of_block_eq q M
      ⟨i, (mem_blockOfQuotient_iff q).mpr rfl⟩ ⟨j, (mem_blockOfQuotient_iff q).mpr h.symm⟩
  · exact blockDiagMatrix_apply_of_block_ne q M (mt blockQuotientMk_eq_iff.mpr h)

/-- `blockDiagMatrix q` is injective on block-matrix families. -/
theorem blockDiagMatrix_injective [Zero k] (q : Matrix (Fin n) (Fin n) k) :
    Function.Injective (blockDiagMatrix q) := by
  intro M N h
  funext w
  ext a b
  have hab := congr_fun (congr_fun h a.1) b.1
  simpa only [blockDiagMatrix_apply_of_block_eq] using hab

section Semiring

variable [Semiring k]

/-- `blockDiagMatrix q` bundled as a ring homomorphism from the product of block matrix rings to
`Matrix (Fin n) (Fin n) k`. -/
noncomputable def blockDiagRingHom (q : Matrix (Fin n) (Fin n) k) :
    (∀ w : blockQuotient q, Matrix (blockOfQuotient q w) (blockOfQuotient q w) k) →+*
      Matrix (Fin n) (Fin n) k :=
  (Matrix.reindexRingEquiv k (blockDecompEquiv q)).toRingHom.comp
    (Matrix.blockDiagonal'RingHom (fun w ↦ ↥(blockOfQuotient q w)) k)

theorem blockDiagRingHom_def (q : Matrix (Fin n) (Fin n) k) :
    blockDiagRingHom q =
      (Matrix.reindexRingEquiv k (blockDecompEquiv q)).toRingHom.comp
        (Matrix.blockDiagonal'RingHom (fun w ↦ ↥(blockOfQuotient q w)) k) := by rfl

@[simp, grind =]
theorem blockDiagRingHom_apply (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ w : blockQuotient q, Matrix (blockOfQuotient q w) (blockOfQuotient q w) k) :
    blockDiagRingHom q M = blockDiagMatrix q M := by rfl

/-- The block-diagonal group homomorphism from
`∀ w : blockQuotient q, GL (blockOfQuotient q w) k` into `GL (Fin n) k`. -/
noncomputable def blockDiagEmbedding (q : Matrix (Fin n) (Fin n) k) :
    (∀ w : blockQuotient q, GL (blockOfQuotient q w) k) →* GL (Fin n) k where
  toFun M :=
    { val := blockDiagRingHom q fun w ↦ (M w).val
      inv := blockDiagRingHom q fun w ↦ (M w).inv
      val_inv := by
        rw [← map_mul, ← map_one (blockDiagRingHom q)]
        congr 1
        funext w
        exact (M w).val_inv
      inv_val := by
        rw [← map_mul, ← map_one (blockDiagRingHom q)]
        congr 1
        funext w
        exact (M w).inv_val }
  map_one' := Units.ext <| by
    exact map_one (blockDiagRingHom q)
  map_mul' M N := Units.ext <| by
    exact map_mul (blockDiagRingHom q) (fun w ↦ (M w).val) (fun w ↦ (N w).val)

@[simp, grind =]
theorem coe_blockDiagEmbedding (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ w : blockQuotient q, GL (blockOfQuotient q w) k) :
    (blockDiagEmbedding q M : Matrix (Fin n) (Fin n) k) =
      blockDiagMatrix q fun w ↦ (M w : Matrix (blockOfQuotient q w) (blockOfQuotient q w) k) := by
  rfl

theorem blockDiagEmbedding_apply_of_block_eq (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ w : blockQuotient q, GL (blockOfQuotient q w) k)
    {w : blockQuotient q} (a b : blockOfQuotient q w) :
    (blockDiagEmbedding q M).val a.1 b.1 = (M w).val a b := by
  rw [coe_blockDiagEmbedding, blockDiagMatrix_apply_of_block_eq]

theorem blockDiagEmbedding_apply_of_block_ne (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ w : blockQuotient q, GL (blockOfQuotient q w) k)
    {i j : Fin n} (h : block q i ≠ block q j) :
    (blockDiagEmbedding q M).val i j = 0 := by
  rw [coe_blockDiagEmbedding, blockDiagMatrix_apply_of_block_ne _ _ h]

/-- The block-diagonal embedding `blockDiagEmbedding q` is injective. -/
theorem blockDiagEmbedding_injective (q : Matrix (Fin n) (Fin n) k) :
    Function.Injective (blockDiagEmbedding q) := by
  intro M N h
  funext w
  apply Units.ext
  ext a b
  have hval : (blockDiagEmbedding q M : Matrix (Fin n) (Fin n) k) =
      (blockDiagEmbedding q N : Matrix (Fin n) (Fin n) k) := congr_arg Units.val h
  have hab : (blockDiagEmbedding q M).val a.1 b.1 = (blockDiagEmbedding q N).val a.1 b.1 :=
    congr_fun (congr_fun hval a.1) b.1
  simpa only [blockDiagEmbedding_apply_of_block_eq] using hab

/-- The subgroup of `GL (Fin n) k` consisting of block-diagonal invertible matrices with respect to
the block decomposition of `q`. -/
noncomputable def blockDiagSubgroup (q : Matrix (Fin n) (Fin n) k) : Subgroup (GL (Fin n) k) :=
  (blockDiagEmbedding q).range

theorem blockDiagSubgroup_def (q : Matrix (Fin n) (Fin n) k) :
    blockDiagSubgroup q = (blockDiagEmbedding q).range := by rfl

/-- The group isomorphism between `∀ w : blockQuotient q, GL (blockOfQuotient q w) k` and
`blockDiagSubgroup q`. -/
noncomputable def blockDiagMulEquivRange (q : Matrix (Fin n) (Fin n) k) :
    (∀ w : blockQuotient q, GL (blockOfQuotient q w) k) ≃* blockDiagSubgroup q :=
  MulEquiv.ofBijective (blockDiagEmbedding q).rangeRestrict
    ⟨fun _ _ h ↦ blockDiagEmbedding_injective q (congr_arg Subtype.val h),
      (blockDiagEmbedding q).rangeRestrict_surjective⟩

@[simp, grind =]
theorem coe_blockDiagMulEquivRange (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ w : blockQuotient q, GL (blockOfQuotient q w) k) :
    ((blockDiagMulEquivRange q M : blockDiagSubgroup q) : GL (Fin n) k) =
      blockDiagEmbedding q M := by rfl

@[simp, grind =]
theorem blockDiagEmbedding_blockDiagMulEquivRange_symm (q : Matrix (Fin n) (Fin n) k)
    (m : blockDiagSubgroup q) :
    blockDiagEmbedding q ((blockDiagMulEquivRange q).symm m) = m.1 := by
  have h := congr_arg Subtype.val ((blockDiagMulEquivRange q).apply_symm_apply m)
  simpa only [coe_blockDiagMulEquivRange] using h

/-- The group isomorphism reindexing each block `GL (Fin (blockOfQuotient q w).card) k` onto
`GL (blockOfQuotient q w) k` via `blockOrderIsoFin q w`. -/
noncomputable def blockDiagFinEquiv (q : Matrix (Fin n) (Fin n) k) :
    (∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) ≃*
      (∀ w : blockQuotient q, GL (blockOfQuotient q w) k) :=
  MulEquiv.piCongrRight fun w ↦
    Units.mapEquiv (Matrix.reindexRingEquiv k (blockOrderIsoFin q w).toEquiv).toMulEquiv

@[simp, grind =]
theorem blockDiagFinEquiv_apply_val (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k)
    (w : blockQuotient q) (a b : blockOfQuotient q w) :
    (blockDiagFinEquiv q M w).val a b =
      (M w).val ((blockOrderIsoFin q w).symm a) ((blockOrderIsoFin q w).symm b) := by rfl

@[simp, grind =]
theorem blockDiagFinEquiv_symm_apply_val (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ w : blockQuotient q, GL (blockOfQuotient q w) k)
    (w : blockQuotient q) (r s : Fin (blockOfQuotient q w).card) :
    ((blockDiagFinEquiv q).symm M w).val r s =
      (M w).val (blockOrderIsoFin q w r) (blockOrderIsoFin q w s) := by rfl

/-- The block-diagonal embedding `Φ` from
`∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k` into `GL (Fin n) k`. -/
noncomputable def blockDiagFinEmbedding (q : Matrix (Fin n) (Fin n) k) :
    (∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) →* GL (Fin n) k :=
  (blockDiagEmbedding q).comp (blockDiagFinEquiv q).toMonoidHom

theorem blockDiagFinEmbedding_def (q : Matrix (Fin n) (Fin n) k) :
    blockDiagFinEmbedding q = (blockDiagEmbedding q).comp (blockDiagFinEquiv q).toMonoidHom := by
  rfl

@[grind =]
theorem blockDiagFinEmbedding_apply (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) :
    blockDiagFinEmbedding q M = blockDiagEmbedding q (blockDiagFinEquiv q M) := by rfl

/-- The embedding `blockDiagFinEmbedding q` is injective. -/
theorem blockDiagFinEmbedding_injective (q : Matrix (Fin n) (Fin n) k) :
    Function.Injective (blockDiagFinEmbedding q) :=
  (blockDiagEmbedding_injective q).comp (blockDiagFinEquiv q).injective

/-- The range of `blockDiagFinEmbedding q` coincides with `blockDiagSubgroup q`. -/
@[simp]
theorem range_blockDiagFinEmbedding (q : Matrix (Fin n) (Fin n) k) :
    (blockDiagFinEmbedding q).range = blockDiagSubgroup q := by
  ext m
  simp only [blockDiagSubgroup_def, MonoidHom.mem_range, blockDiagFinEmbedding_apply]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨blockDiagFinEquiv q M, hM⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  exact ⟨(blockDiagFinEquiv q).symm M, by simpa only [MulEquiv.apply_symm_apply] using hM⟩

/-- The group isomorphism between
`∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k` and `blockDiagSubgroup q`. -/
noncomputable def blockDiagFinMulEquivRange (q : Matrix (Fin n) (Fin n) k) :
    (∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) ≃* blockDiagSubgroup q :=
  (blockDiagFinEquiv q).trans (blockDiagMulEquivRange q)

theorem blockDiagFinMulEquivRange_def (q : Matrix (Fin n) (Fin n) k) :
    blockDiagFinMulEquivRange q = (blockDiagFinEquiv q).trans (blockDiagMulEquivRange q) := by rfl

@[simp, grind =]
theorem coe_blockDiagFinMulEquivRange (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) :
    ((blockDiagFinMulEquivRange q M : blockDiagSubgroup q) : GL (Fin n) k) =
      blockDiagFinEmbedding q M := by rfl

@[simp, grind =]
theorem blockDiagFinEmbedding_blockDiagFinMulEquivRange_symm (q : Matrix (Fin n) (Fin n) k)
    (m : blockDiagSubgroup q) :
    blockDiagFinEmbedding q ((blockDiagFinMulEquivRange q).symm m) = m.1 := by
  have h := congr_arg Subtype.val ((blockDiagFinMulEquivRange q).apply_symm_apply m)
  simpa only [coe_blockDiagFinMulEquivRange] using h

private noncomputable def blockDiagIdxEntryEquiv (q : Matrix (Fin n) (Fin n) k)
    (w : blockQuotient q) :
    GL (Fin (blockByIdx q (blockQuotientEquivFin q w)).card) k ≃*
      GL (Fin (blockOfQuotient q w).card) k :=
  Units.mapEquiv
    (Matrix.reindexRingEquiv k (Fin.castOrderIso (card_blockByIdx_equiv q w)).toEquiv).toMulEquiv

private noncomputable def blockDiagIdxSymmEntryEquiv (q : Matrix (Fin n) (Fin n) k)
    (i : Fin (blockCount q)) :
    GL (Fin (blockOfQuotient q ((blockQuotientEquivFin q).symm i)).card) k ≃*
      GL (Fin (blockByIdx q i).card) k :=
  Units.mapEquiv
    (Matrix.reindexRingEquiv k
      (Fin.castOrderIso (card_blockByIdx_symm q i).symm).toEquiv).toMulEquiv

private lemma fin_cast_gl_eq {α : Type*} {f : α → ℕ} (M : ∀ a, GL (Fin (f a)) k) {a b : α}
    (hab : a = b) {m : ℕ} (h1 : m = f a) (h2 : f b = m) (r s : Fin (f b)) :
    (M a).val (Fin.cast h1 (Fin.cast h2 r)) (Fin.cast h1 (Fin.cast h2 s)) = (M b).val r s := by
  subst hab
  have hc : ∀ x : Fin (f a), Fin.cast h1 (Fin.cast h2 x) = x := fun _ ↦ Fin.ext rfl
  rw [hc r, hc s]

/-- The group isomorphism reindexing the product of block general linear groups from
`Fin (blockCount q)` to `blockQuotient q`. -/
noncomputable def blockDiagIdxEquiv (q : Matrix (Fin n) (Fin n) k) :
    (∀ i : Fin (blockCount q), GL (Fin (blockByIdx q i).card) k) ≃*
      (∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) where
  toFun M w := blockDiagIdxEntryEquiv q w (M (blockQuotientEquivFin q w))
  invFun M i := blockDiagIdxSymmEntryEquiv q i (M ((blockQuotientEquivFin q).symm i))
  left_inv M := funext fun i ↦ Units.ext <| Matrix.ext fun r s ↦
    fin_cast_gl_eq M (Equiv.apply_symm_apply (blockQuotientEquivFin q) i)
      (card_blockByIdx_equiv q ((blockQuotientEquivFin q).symm i)).symm
      (card_blockByIdx_symm q i) r s
  right_inv M := funext fun w ↦ Units.ext <| Matrix.ext fun r s ↦
    fin_cast_gl_eq M (Equiv.symm_apply_apply (blockQuotientEquivFin q) w)
      (card_blockByIdx_symm q (blockQuotientEquivFin q w))
      (card_blockByIdx_equiv q w).symm r s
  map_mul' M N := funext fun w ↦
    map_mul (blockDiagIdxEntryEquiv q w)
      (M (blockQuotientEquivFin q w)) (N (blockQuotientEquivFin q w))

@[simp, grind =]
theorem blockDiagIdxEquiv_apply_val (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ i : Fin (blockCount q), GL (Fin (blockByIdx q i).card) k)
    (w : blockQuotient q) (r s : Fin (blockOfQuotient q w).card) :
    (blockDiagIdxEquiv q M w).val r s =
      (M (blockQuotientEquivFin q w)).val
        (Fin.cast (card_blockByIdx_equiv q w).symm r)
        (Fin.cast (card_blockByIdx_equiv q w).symm s) := by rfl

@[simp, grind =]
theorem blockDiagIdxEquiv_symm_apply_val (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k)
    (i : Fin (blockCount q)) (r s : Fin (blockByIdx q i).card) :
    ((blockDiagIdxEquiv q).symm M i).val r s =
      (M ((blockQuotientEquivFin q).symm i)).val
        (Fin.cast (card_blockByIdx_symm q i) r)
        (Fin.cast (card_blockByIdx_symm q i) s) := by rfl

/-- The `Fin (blockCount q)`-indexed block-diagonal embedding
`∏_{i : Fin (blockCount q)} GL (Fin (blockByIdx q i).card) k →* GL (Fin n) k`. -/
noncomputable def blockDiagIdxEmbedding (q : Matrix (Fin n) (Fin n) k) :
    (∀ i : Fin (blockCount q), GL (Fin (blockByIdx q i).card) k) →* GL (Fin n) k :=
  (blockDiagFinEmbedding q).comp (blockDiagIdxEquiv q).toMonoidHom

theorem blockDiagIdxEmbedding_def (q : Matrix (Fin n) (Fin n) k) :
    blockDiagIdxEmbedding q = (blockDiagFinEmbedding q).comp (blockDiagIdxEquiv q).toMonoidHom := by
  rfl

@[grind =]
theorem blockDiagIdxEmbedding_apply (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ i : Fin (blockCount q), GL (Fin (blockByIdx q i).card) k) :
    blockDiagIdxEmbedding q M = blockDiagFinEmbedding q (blockDiagIdxEquiv q M) := by rfl

/-- The `Fin (blockCount q)`-indexed block-diagonal embedding is injective. -/
theorem blockDiagIdxEmbedding_injective (q : Matrix (Fin n) (Fin n) k) :
    Function.Injective (blockDiagIdxEmbedding q) :=
  (blockDiagFinEmbedding_injective q).comp (blockDiagIdxEquiv q).injective

/-- The range of `blockDiagIdxEmbedding q` coincides with `blockDiagSubgroup q`. -/
@[simp]
theorem range_blockDiagIdxEmbedding (q : Matrix (Fin n) (Fin n) k) :
    (blockDiagIdxEmbedding q).range = blockDiagSubgroup q := by
  ext m
  rw [← range_blockDiagFinEmbedding q]
  simp only [MonoidHom.mem_range, blockDiagIdxEmbedding_apply]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨blockDiagIdxEquiv q M, hM⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  exact ⟨(blockDiagIdxEquiv q).symm M, by simpa only [MulEquiv.apply_symm_apply] using hM⟩

/-- The group isomorphism between
`∀ i : Fin (blockCount q), GL (Fin (blockByIdx q i).card) k` and `blockDiagSubgroup q`. -/
noncomputable def blockDiagIdxMulEquivRange (q : Matrix (Fin n) (Fin n) k) :
    (∀ i : Fin (blockCount q), GL (Fin (blockByIdx q i).card) k) ≃* blockDiagSubgroup q :=
  (blockDiagIdxEquiv q).trans (blockDiagFinMulEquivRange q)

theorem blockDiagIdxMulEquivRange_def (q : Matrix (Fin n) (Fin n) k) :
    blockDiagIdxMulEquivRange q = (blockDiagIdxEquiv q).trans (blockDiagFinMulEquivRange q) := by
  rfl

@[simp, grind =]
theorem coe_blockDiagIdxMulEquivRange (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ i : Fin (blockCount q), GL (Fin (blockByIdx q i).card) k) :
    ((blockDiagIdxMulEquivRange q M : blockDiagSubgroup q) : GL (Fin n) k) =
      blockDiagIdxEmbedding q M := by rfl

@[simp, grind =]
theorem blockDiagIdxEmbedding_blockDiagIdxMulEquivRange_symm (q : Matrix (Fin n) (Fin n) k)
    (m : blockDiagSubgroup q) :
    blockDiagIdxEmbedding q ((blockDiagIdxMulEquivRange q).symm m) = m.1 := by
  have h := congr_arg Subtype.val ((blockDiagIdxMulEquivRange q).apply_symm_apply m)
  simpa only [coe_blockDiagIdxMulEquivRange] using h

end Semiring

end BlockDiagEmbedding

section Characterization

variable {n : ℕ} {k : Type*} [CommRing k]

private lemma det_blockDiagMatrix (q : Matrix (Fin n) (Fin n) k)
    (M : ∀ w : blockQuotient q, Matrix (blockOfQuotient q w) (blockOfQuotient q w) k) :
    (blockDiagMatrix q M).det = ∏ w : blockQuotient q, (M w).det := by
  let e := blockQuotientEquivFin q
  have hbt : (Matrix.blockDiagonal' M).BlockTriangular (fun x ↦ e x.1) := by
    rintro ⟨w₁, a⟩ ⟨w₂, b⟩ hlt
    exact Matrix.blockDiagonal'_apply_ne M a b fun h ↦ ne_of_lt hlt (congr_arg e h.symm)
  rw [blockDiagMatrix_def, Matrix.det_reindex_self, hbt.det_fintype]
  refine (Fintype.prod_equiv e (fun w ↦ (M w).det)
    (fun i ↦ ((Matrix.blockDiagonal' M).toSquareBlock (fun x ↦ e x.1) i).det) fun w ↦ ?_).symm
  let eqv : {x : Σ u : blockQuotient q, blockOfQuotient q u // e x.1 = e w} ≃
      blockOfQuotient q w :=
    { toFun := fun ⟨⟨u, a⟩, hu⟩ ↦
        ⟨a.1, (e.injective hu).symm ▸ a.2⟩
      invFun := fun a ↦ ⟨⟨w, a⟩, rfl⟩
      left_inv := fun ⟨⟨u, a⟩, hu⟩ ↦ by
        obtain rfl : u = w := e.injective hu
        rfl
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.det_reindex_self eqv.symm (M w)]
  congr 1
  ext ⟨⟨u₁, a₁⟩, hu₁⟩ ⟨⟨u₂, a₂⟩, hu₂⟩
  have h1 : u₁ = w := e.injective hu₁
  have h2 : u₂ = w := e.injective hu₂
  subst h1
  subst h2
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.blockDiagonal'_apply_eq]
  rfl

/-- An invertible matrix `m : GL (Fin n) k` over a commutative ring lies in `blockDiagSubgroup q`
if and only if `m.val i j = 0` whenever `block q i ≠ block q j`. -/
theorem mem_blockDiagSubgroup_iff {q : Matrix (Fin n) (Fin n) k} {m : GL (Fin n) k} :
    m ∈ blockDiagSubgroup q ↔ ∀ i j : Fin n, block q i ≠ block q j → m.val i j = 0 := by
  constructor
  · rintro ⟨M, rfl⟩ i j hij
    exact blockDiagEmbedding_apply_of_block_ne q M hij
  · intro hm
    let B : ∀ w : blockQuotient q, Matrix (blockOfQuotient q w) (blockOfQuotient q w) k :=
      fun _ a b ↦ m.val a.1 b.1
    have hB : blockDiagMatrix q B = m.val := by
      ext i j
      by_cases hij : block q i = block q j
      · have hmk : blockQuotientMk q i = blockQuotientMk q j := blockQuotientMk_eq_iff.mpr hij
        have hi : i ∈ blockOfQuotient q (blockQuotientMk q i) :=
          (mem_blockOfQuotient_iff q).mpr rfl
        have hj : j ∈ blockOfQuotient q (blockQuotientMk q i) :=
          (mem_blockOfQuotient_iff q).mpr hmk.symm
        exact blockDiagMatrix_apply_of_block_eq q B ⟨i, hi⟩ ⟨j, hj⟩
      · rw [blockDiagMatrix_apply_of_block_ne q B hij, hm i j hij]
    have hdet : IsUnit (∏ w : blockQuotient q, (B w).det) := by
      rw [← det_blockDiagMatrix q B, hB]
      exact (Matrix.isUnit_iff_isUnit_det m.val).mp m.isUnit
    have hunit : ∀ w : blockQuotient q, IsUnit (B w) := fun w ↦ by
      rw [Matrix.isUnit_iff_isUnit_det]
      exact isUnit_of_mul_isUnit_left
        (by rwa [Finset.mul_prod_erase Finset.univ (fun u ↦ (B u).det) (Finset.mem_univ w)])
    refine ⟨fun w ↦ (hunit w).unit, Units.ext ?_⟩
    simpa only [coe_blockDiagEmbedding, IsUnit.unit_spec] using hB

/-- Conjugating a matrix in `blockDiagSubgroup q` by the permutation matrix of a compatible
permutation yields a matrix in `blockDiagSubgroup q`. -/
theorem permMatrixGL_conj_mem_blockDiagSubgroup {q : Matrix (Fin n) (Fin n) k}
    {m : GL (Fin n) k} (hm : m ∈ blockDiagSubgroup q) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ compatiblePermSubgroup q) :
    permMatrixGL k π * m * permMatrixGL k π⁻¹ ∈ blockDiagSubgroup q := by
  rw [mem_blockDiagSubgroup_iff] at hm ⊢
  intro i j hij
  have hval : (permMatrixGL k π * m * permMatrixGL k π⁻¹).val i j = m.val (π⁻¹ i) (π⁻¹ j) := by
    simpa only [Units.val_mul, coe_permMatrixGL] using
      permMatrix_mul_matrix_mul_permMatrix_inv_apply (k := k) π m.val i j
  rw [hval]
  exact hm (π⁻¹ i) (π⁻¹ j)
    (mt (block_perm_eq_iff ((compatiblePermSubgroup q).inv_mem hπ) i j).mp hij)

/-- The permutation matrix of any invariant compatible permutation lies in `blockDiagSubgroup q`. -/
theorem permMatrixGL_mem_blockDiagSubgroup_of_mem_invariantPermSubgroup
    {q : Matrix (Fin n) (Fin n) k} {π : compatiblePermSubgroup q}
    (hπ : π ∈ invariantPermSubgroup q) :
    permMatrixGL k π.1 ∈ blockDiagSubgroup q := by
  rw [mem_blockDiagSubgroup_iff]
  intro i j hij
  rw [coe_permMatrixGL, permMatrix_apply]
  refine ite_eq_right fun h ↦ absurd ?_ hij
  have hbj : block q (π.1 j) = block q j :=
    (mem_invariantPermSubgroup_iff_block_apply.mp hπ) j
  exact h.symm ▸ hbj

end Characterization

section CanonicalSection

variable {n : ℕ} {k : Type*}

/-- The unique strictly increasing bijection from `blockOfQuotient q w` to
`blockOfQuotient q (compatiblePermToBlockQuotientPerm q π w)`. -/
noncomputable def blockOrderIsoOfCompatiblePerm (q : Matrix (Fin n) (Fin n) k)
    (π : compatiblePermSubgroup q) (w : blockQuotient q) :
    blockOfQuotient q w ≃o blockOfQuotient q (compatiblePermToBlockQuotientPerm q π w) :=
  ((blockOfQuotient q w).orderIsoOfFin rfl).symm.trans
    ((blockOfQuotient q (compatiblePermToBlockQuotientPerm q π w)).orderIsoOfFin
      (card_blockOfQuotient_compatiblePerm q π w))

theorem blockOrderIsoOfCompatiblePerm_def (q : Matrix (Fin n) (Fin n) k)
    (π : compatiblePermSubgroup q) (w : blockQuotient q) :
    blockOrderIsoOfCompatiblePerm q π w =
      ((blockOfQuotient q w).orderIsoOfFin rfl).symm.trans
        ((blockOfQuotient q (compatiblePermToBlockQuotientPerm q π w)).orderIsoOfFin
          (card_blockOfQuotient_compatiblePerm q π w)) := by
  rfl

@[simp, grind =]
theorem blockOrderIsoOfCompatiblePerm_apply_blockOrderIsoFin (q : Matrix (Fin n) (Fin n) k)
    (π : compatiblePermSubgroup q) (w : blockQuotient q) (r : Fin (blockOfQuotient q w).card) :
    (blockOrderIsoOfCompatiblePerm q π w (blockOrderIsoFin q w r)).1 =
      (blockOrderIsoFin q (compatiblePermToBlockQuotientPerm q π w)
        (Fin.cast (card_blockOfQuotient_compatiblePerm q π w).symm r)).1 := by
  rw [blockOrderIsoOfCompatiblePerm_def, OrderIso.trans_apply, blockOrderIsoFin_def,
    OrderIso.symm_apply_apply]
  simp only [Finset.coe_orderIsoOfFin_apply]
  have hcast : ∀ {a b : ℕ} (h : a = b) (s : Finset (Fin n)) (hs : s.card = a) (x : Fin a),
      s.orderEmbOfFin hs x = s.orderEmbOfFin (hs.trans h) (Fin.cast h x) := by
    intro a b h; cases h; intro _ _ _; rfl
  exact hcast (card_blockOfQuotient_compatiblePerm q π w).symm _ _ r

private lemma orderIsoOfFin_unique_val {s t : Finset (Fin n)} (h : t.card = s.card)
    (f : s ≃o t) (x : s) :
    (f x).1 = (((s.orderIsoOfFin rfl).symm.trans (t.orderIsoOfFin h)) x).1 := by
  have hmono : StrictMono (fun r : Fin s.card ↦ (f (s.orderIsoOfFin rfl r) : Fin n)) :=
    fun r₁ r₂ hr ↦ f.strictMono ((s.orderIsoOfFin rfl).strictMono hr)
  have hfun : (fun r : Fin s.card ↦ (f (s.orderIsoOfFin rfl r) : Fin n)) = t.orderEmbOfFin h :=
    Finset.orderEmbOfFin_unique h (fun r ↦ (f (s.orderIsoOfFin rfl r)).2) hmono
  have hx := congr_fun hfun ((s.orderIsoOfFin rfl).symm x)
  simpa only [OrderIso.apply_symm_apply, OrderIso.trans_apply, Finset.coe_orderIsoOfFin_apply]
    using hx

private lemma orderIsoOfFin_val_congr {s₁ s₂ : Finset (Fin n)} (hs : s₁ = s₂) {m : ℕ}
    (h₁ : s₁.card = m) (h₂ : s₂.card = m) (r : Fin m) :
    (s₁.orderIsoOfFin h₁ r).1 = (s₂.orderIsoOfFin h₂ r).1 := by
  subst hs
  rfl

private lemma blockOrderIsoOfCompatiblePerm_congr {q : Matrix (Fin n) (Fin n) k}
    {π σ : compatiblePermSubgroup q}
    (h : compatiblePermToBlockQuotientPerm q π = compatiblePermToBlockQuotientPerm q σ)
    (w : blockQuotient q) (a : blockOfQuotient q w) :
    (blockOrderIsoOfCompatiblePerm q π w a).1 = (blockOrderIsoOfCompatiblePerm q σ w a).1 :=
  orderIsoOfFin_val_congr
    (congr_arg (blockOfQuotient q) (congr_fun (congr_arg DFunLike.coe h) w))
    (card_blockOfQuotient_compatiblePerm q π w) (card_blockOfQuotient_compatiblePerm q σ w) _

/-- The canonical order-preserving permutation of `Fin n` associated to a compatible permutation
`π`, mapping each block `blockOfQuotient q w` to its image block by the unique strictly increasing
bijection. -/
noncomputable def ordRep (q : Matrix (Fin n) (Fin n) k) (π : compatiblePermSubgroup q) :
    Equiv.Perm (Fin n) :=
  ((blockDecompEquiv q).symm.trans
    (Equiv.sigmaCongr (compatiblePermToBlockQuotientPerm q π)
      fun w ↦ (blockOrderIsoOfCompatiblePerm q π w).toEquiv)).trans (blockDecompEquiv q)

theorem ordRep_def (q : Matrix (Fin n) (Fin n) k) (π : compatiblePermSubgroup q) :
    ordRep q π =
      ((blockDecompEquiv q).symm.trans
        (Equiv.sigmaCongr (compatiblePermToBlockQuotientPerm q π)
          fun w ↦ (blockOrderIsoOfCompatiblePerm q π w).toEquiv)).trans
        (blockDecompEquiv q) := by
  rfl

@[simp, grind =]
theorem ordRep_apply_block (q : Matrix (Fin n) (Fin n) k) (π : compatiblePermSubgroup q)
    {w : blockQuotient q} (a : blockOfQuotient q w) :
    ordRep q π a.1 = (blockOrderIsoOfCompatiblePerm q π w a).1 := by
  have ha : (blockDecompEquiv q).symm a.1 = ⟨w, a⟩ :=
    (blockDecompEquiv q).symm_apply_eq.mpr (blockDecompEquiv_apply q ⟨w, a⟩).symm
  rw [ordRep_def, Equiv.trans_apply, Equiv.trans_apply, ha, blockDecompEquiv_apply]
  rfl

theorem ordRep_apply_blockOrderIsoFin (q : Matrix (Fin n) (Fin n) k) (π : compatiblePermSubgroup q)
    (w : blockQuotient q) (r : Fin (blockOfQuotient q w).card) :
    ordRep q π (blockOrderIsoFin q w r).1 =
      (blockOrderIsoFin q (compatiblePermToBlockQuotientPerm q π w)
        (Fin.cast (card_blockOfQuotient_compatiblePerm q π w).symm r)).1 := by
  rw [ordRep_apply_block, blockOrderIsoOfCompatiblePerm_def, OrderIso.trans_apply,
    blockOrderIsoFin_def, OrderIso.symm_apply_apply]
  simp only [Finset.coe_orderIsoOfFin_apply]
  have hcast : ∀ {a b : ℕ} (h : a = b) (s : Finset (Fin n)) (hs : s.card = a) (x : Fin a),
      s.orderEmbOfFin hs x = s.orderEmbOfFin (hs.trans h) (Fin.cast h x) := by
    intro a b h; cases h; intro _ _ _; rfl
  exact hcast (card_blockOfQuotient_compatiblePerm q π w).symm _ _ r

/-- `ordRep q π` sends every index `i` into the same block as `π.1 i`. -/
theorem block_ordRep_eq (q : Matrix (Fin n) (Fin n) k) (π : compatiblePermSubgroup q) (i : Fin n) :
    block q (ordRep q π i) = block q (π.1 i) := by
  have hi : i ∈ blockOfQuotient q (blockQuotientMk q i) := (mem_blockOfQuotient_iff q).mpr rfl
  have hmem := (blockOrderIsoOfCompatiblePerm q π (blockQuotientMk q i) ⟨i, hi⟩).2
  rwa [← ordRep_apply_block q π ⟨i, hi⟩, mem_blockOfQuotient_iff,
    compatiblePermToBlockQuotientPerm_apply_mk, blockQuotientMk_eq_iff] at hmem

/-- `ordRep q π` depends only on the induced block permutation
`compatiblePermToBlockQuotientPerm q π`. -/
theorem ordRep_congr {q : Matrix (Fin n) (Fin n) k} {π σ : compatiblePermSubgroup q}
    (h : compatiblePermToBlockQuotientPerm q π = compatiblePermToBlockQuotientPerm q σ) :
    ordRep q π = ordRep q σ := by
  ext i
  have hi : i ∈ blockOfQuotient q (blockQuotientMk q i) := (mem_blockOfQuotient_iff q).mpr rfl
  rw [ordRep_apply_block q π ⟨i, hi⟩, ordRep_apply_block q σ ⟨i, hi⟩]
  exact congr_arg Fin.val (blockOrderIsoOfCompatiblePerm_congr h (blockQuotientMk q i) ⟨i, hi⟩)

/-- `ordRep q 1` is the identity permutation. -/
@[simp]
theorem ordRep_one (q : Matrix (Fin n) (Fin n) k) : ordRep q 1 = 1 := by
  ext i
  have hi : i ∈ blockOfQuotient q (blockQuotientMk q i) := (mem_blockOfQuotient_iff q).mpr rfl
  rw [ordRep_apply_block q 1 ⟨i, hi⟩, Equiv.Perm.one_apply]
  have h1 : blockOfQuotient q (compatiblePermToBlockQuotientPerm q 1 (blockQuotientMk q i)) =
      blockOfQuotient q (blockQuotientMk q i) := by
    rw [map_one, Equiv.Perm.one_apply]
  have hval := orderIsoOfFin_val_congr h1 (card_blockOfQuotient_compatiblePerm q 1 _) rfl
    (((blockOfQuotient q (blockQuotientMk q i)).orderIsoOfFin rfl).symm ⟨i, hi⟩)
  rw [OrderIso.apply_symm_apply] at hval
  exact congr_arg Fin.val hval

/-- `ordRep q` preserves multiplication of compatible permutations. -/
@[simp]
theorem ordRep_mul (q : Matrix (Fin n) (Fin n) k) (π σ : compatiblePermSubgroup q) :
    ordRep q (π * σ) = ordRep q π * ordRep q σ := by
  ext i
  have hi : i ∈ blockOfQuotient q (blockQuotientMk q i) := (mem_blockOfQuotient_iff q).mpr rfl
  set w := blockQuotientMk q i
  set u := compatiblePermToBlockQuotientPerm q σ w
  have hmul : compatiblePermToBlockQuotientPerm q (π * σ) w =
      compatiblePermToBlockQuotientPerm q π u := by
    rw [map_mul, Equiv.Perm.mul_apply]
  have hcomp_val :
      ((blockOrderIsoOfCompatiblePerm q (π * σ) w) ⟨i, hi⟩).1 =
        (blockOrderIsoOfCompatiblePerm q π u (blockOrderIsoOfCompatiblePerm q σ w ⟨i, hi⟩)).1 := by
    let f : blockOfQuotient q w ≃o blockOfQuotient q (compatiblePermToBlockQuotientPerm q π u) :=
      (blockOrderIsoOfCompatiblePerm q σ w).trans (blockOrderIsoOfCompatiblePerm q π u)
    have hf := orderIsoOfFin_unique_val
      (hmul ▸ card_blockOfQuotient_compatiblePerm q (π * σ) w) f ⟨i, hi⟩
    have hc := orderIsoOfFin_val_congr (congr_arg (blockOfQuotient q) hmul)
      (card_blockOfQuotient_compatiblePerm q (π * σ) w)
      (hmul ▸ card_blockOfQuotient_compatiblePerm q (π * σ) w)
      (((blockOfQuotient q w).orderIsoOfFin rfl).symm ⟨i, hi⟩)
    exact hc.trans hf.symm
  rw [Equiv.Perm.mul_apply, ordRep_apply_block q (π * σ) ⟨i, hi⟩, ordRep_apply_block q σ ⟨i, hi⟩,
    ordRep_apply_block q π (blockOrderIsoOfCompatiblePerm q σ w ⟨i, hi⟩)]
  exact congr_arg Fin.val hcomp_val

/-- `ordRep q` bundled as a group homomorphism `compatiblePermSubgroup q →* Equiv.Perm (Fin n)`. -/
noncomputable def ordRepHom (q : Matrix (Fin n) (Fin n) k) :
    compatiblePermSubgroup q →* Equiv.Perm (Fin n) where
  toFun := ordRep q
  map_one' := ordRep_one q
  map_mul' := ordRep_mul q

@[simp, grind =]
theorem ordRepHom_apply (q : Matrix (Fin n) (Fin n) k) (π : compatiblePermSubgroup q) :
    ordRepHom q π = ordRep q π := by rfl

section Monoid

variable [Monoid k]

/-- When `q` satisfies `∀ a b, q a b * q b a = 1`, `ordRep q π` is itself a compatible
permutation of `q`. -/
theorem ordRep_mem_compatiblePermSubgroup {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) (π : compatiblePermSubgroup q) :
    ordRep q π ∈ compatiblePermSubgroup q := by
  rw [mem_compatiblePermSubgroup_iff]
  intro i j
  calc
    q (ordRep q π i) (ordRep q π j)
        = q (π.1 i) (ordRep q π j) := block_eq_block_iff.mp (block_ordRep_eq q π i) (ordRep q π j)
    _ = q (π.1 i) (π.1 j) := col_eq_of_block_eq hq (block_ordRep_eq q π j) (π.1 i)
    _ = q i j := mem_compatiblePermSubgroup_iff.mp π.2 i j

/-- The canonical order-preserving homomorphism
`compatiblePermSubgroup q →* compatiblePermSubgroup q` induced by `ordRep q`. -/
noncomputable def ordRepSubgroupHom {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) :
    compatiblePermSubgroup q →* compatiblePermSubgroup q where
  toFun π := ⟨ordRep q π, ordRep_mem_compatiblePermSubgroup hq π⟩
  map_one' := Subtype.ext (ordRep_one q)
  map_mul' π σ := Subtype.ext (ordRep_mul q π σ)

@[simp, grind =]
theorem coe_ordRepSubgroupHom {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) (π : compatiblePermSubgroup q) :
    (ordRepSubgroupHom hq π : Equiv.Perm (Fin n)) = ordRep q π := by rfl

/-- `ordRepSubgroupHom hq π` induces the same permutation of `blockQuotient q` as `π`. -/
@[simp]
theorem compatiblePermToBlockQuotientPerm_ordRepSubgroupHom {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) (π : compatiblePermSubgroup q) :
    compatiblePermToBlockQuotientPerm q (ordRepSubgroupHom hq π) =
      compatiblePermToBlockQuotientPerm q π := by
  ext w
  induction w using blockQuotient_ind with
  | h i =>
    rw [compatiblePermToBlockQuotientPerm_apply_mk, compatiblePermToBlockQuotientPerm_apply_mk,
      coe_ordRepSubgroupHom, blockQuotientMk_eq_iff]
    exact block_ordRep_eq q π i

/-- The canonical group homomorphism section
`compatiblePermSubgroup q ⧸ invariantPermSubgroup q →* compatiblePermSubgroup q` sending each
coset to its unique block-wise order-preserving compatible permutation. -/
noncomputable def blockPermSection {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) :
    (compatiblePermSubgroup q ⧸ invariantPermSubgroup q) →* compatiblePermSubgroup q :=
  QuotientGroup.lift (invariantPermSubgroup q) (ordRepSubgroupHom hq) fun π hπ ↦ by
    apply Subtype.ext
    rw [coe_ordRepSubgroupHom, Subgroup.coe_one, ← ordRep_one q]
    refine ordRep_congr ?_
    rw [map_one]
    rwa [invariantPermSubgroup_eq_ker, MonoidHom.mem_ker] at hπ

@[simp, grind =]
theorem blockPermSection_mk {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) (π : compatiblePermSubgroup q) :
    blockPermSection hq (QuotientGroup.mk π) = ordRepSubgroupHom hq π := by rfl

/-- `blockPermSection hq` is a right inverse to the quotient homomorphism
`QuotientGroup.mk' (invariantPermSubgroup q)`. -/
@[simp]
theorem quotientMk_blockPermSection {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1)
    (x : compatiblePermSubgroup q ⧸ invariantPermSubgroup q) :
    (blockPermSection hq x : compatiblePermSubgroup q ⧸ invariantPermSubgroup q) = x := by
  induction x using QuotientGroup.induction_on with
  | H π =>
    apply quotientInvariantPermToBlockQuotientPerm_injective q
    rw [blockPermSection_mk, quotientInvariantPermToBlockQuotientPerm_mk,
      quotientInvariantPermToBlockQuotientPerm_mk]
    exact compatiblePermToBlockQuotientPerm_ordRepSubgroupHom hq π

/-- `blockPermSection hq` is injective. -/
theorem blockPermSection_injective {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) :
    Function.Injective (blockPermSection hq) :=
  Function.RightInverse.injective (quotientMk_blockPermSection hq)

end Monoid

section SemiringAction

variable [Semiring k]

/-- The group homomorphism embedding `compatiblePermSubgroup q ⧸ invariantPermSubgroup q` into
`GL (Fin n) k` via `permMatrixGL k` and `blockPermSection hq`. -/
noncomputable def blockPermMatrixSection {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) :
    (compatiblePermSubgroup q ⧸ invariantPermSubgroup q) →* GL (Fin n) k :=
  (permMatrixGL k).comp ((compatiblePermSubgroup q).subtype.comp (blockPermSection hq))

theorem blockPermMatrixSection_def {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) :
    blockPermMatrixSection hq =
      (permMatrixGL k).comp ((compatiblePermSubgroup q).subtype.comp (blockPermSection hq)) := by
  rfl

@[simp, grind =]
theorem blockPermMatrixSection_mk {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) (π : compatiblePermSubgroup q) :
    blockPermMatrixSection hq (QuotientGroup.mk π) = permMatrixGL k (ordRep q π) := by rfl

/-- Over a nontrivial semiring, `blockPermMatrixSection hq` is injective. -/
theorem blockPermMatrixSection_injective [Nontrivial k] {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) :
    Function.Injective (blockPermMatrixSection hq) :=
  (permMatrixGL_injective (k := k)).comp
    (Subtype.coe_injective.comp (blockPermSection_injective hq))

end SemiringAction

section CommRingAction

variable [CommRing k]

private lemma blockPermMatrixSection_conj_mem {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1)
    (x : compatiblePermSubgroup q ⧸ invariantPermSubgroup q) {m : GL (Fin n) k}
    (hm : m ∈ blockDiagSubgroup q) :
    blockPermMatrixSection hq x * m * blockPermMatrixSection hq x⁻¹ ∈ blockDiagSubgroup q := by
  have hpos : blockPermMatrixSection hq x = permMatrixGL k (blockPermSection hq x).1 := rfl
  have hinv : blockPermMatrixSection hq x⁻¹ = permMatrixGL k (blockPermSection hq x).1⁻¹ := by
    rw [map_inv, hpos, map_inv]
  rw [hpos, hinv]
  exact permMatrixGL_conj_mem_blockDiagSubgroup hm (blockPermSection hq x).2

/-- The conjugation action of `compatiblePermSubgroup q ⧸ invariantPermSubgroup q` on
`blockDiagSubgroup q` induced by `blockPermMatrixSection hq`. -/
noncomputable def blockPermConjAction {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) :
    (compatiblePermSubgroup q ⧸ invariantPermSubgroup q) →* MulAut (blockDiagSubgroup q) where
  toFun x :=
    { toFun := fun m ↦
        ⟨blockPermMatrixSection hq x * m.1 * blockPermMatrixSection hq x⁻¹,
          blockPermMatrixSection_conj_mem hq x m.2⟩
      invFun := fun m ↦
        ⟨blockPermMatrixSection hq x⁻¹ * m.1 * blockPermMatrixSection hq x, by
          simpa only [inv_inv] using blockPermMatrixSection_conj_mem hq x⁻¹ m.2⟩
      left_inv := fun m ↦ Subtype.ext <| by
        simp only [map_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
      right_inv := fun m ↦ Subtype.ext <| by
        simp only [map_inv, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
      map_mul' := fun m₁ m₂ ↦ Subtype.ext <| by
        simp only [Subgroup.coe_mul, map_inv, mul_assoc, inv_mul_cancel_left] }
  map_one' := MulEquiv.ext fun m ↦ Subtype.ext <| by
    change blockPermMatrixSection hq 1 * m.1 * blockPermMatrixSection hq 1⁻¹ = m.1
    simp only [inv_one, map_one, one_mul, mul_one]
  map_mul' x y := MulEquiv.ext fun m ↦ Subtype.ext <| by
    simp only [MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.mul_apply, map_mul, map_inv, mul_inv_rev,
      mul_assoc]

@[simp, grind =]
theorem coe_blockPermConjAction_apply {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1)
    (x : compatiblePermSubgroup q ⧸ invariantPermSubgroup q) (m : blockDiagSubgroup q) :
    ((blockPermConjAction hq x m : blockDiagSubgroup q) : GL (Fin n) k) =
      blockPermMatrixSection hq x * m.1 * (blockPermMatrixSection hq x)⁻¹ := by
  change blockPermMatrixSection hq x * m.1 * blockPermMatrixSection hq x⁻¹ = _
  rw [map_inv]

/-- The transported conjugation action of `compatiblePermSubgroup q ⧸ invariantPermSubgroup q` on
`∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k`. -/
noncomputable def blockPermFinConjAction {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) :
    (compatiblePermSubgroup q ⧸ invariantPermSubgroup q) →*
      MulAut (∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) where
  toFun x :=
    ((blockDiagFinMulEquivRange q).trans (blockPermConjAction hq x)).trans
      (blockDiagFinMulEquivRange q).symm
  map_one' := MulEquiv.ext fun M ↦ by
    simp only [MulEquiv.trans_apply, map_one, MulAut.one_apply, MulEquiv.symm_apply_apply]
  map_mul' x y := MulEquiv.ext fun M ↦ by
    simp only [MulEquiv.trans_apply, map_mul, MulAut.mul_apply, MulEquiv.apply_symm_apply]

theorem blockPermFinConjAction_def {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) (x : compatiblePermSubgroup q ⧸ invariantPermSubgroup q) :
    blockPermFinConjAction hq x =
      ((blockDiagFinMulEquivRange q).trans (blockPermConjAction hq x)).trans
        (blockDiagFinMulEquivRange q).symm := by rfl

/-- `blockDiagFinEmbedding q` intertwines `blockPermFinConjAction hq` with conjugation by
`blockPermMatrixSection hq`. -/
@[simp, grind =]
theorem blockDiagFinEmbedding_blockPermFinConjAction {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1)
    (x : compatiblePermSubgroup q ⧸ invariantPermSubgroup q)
    (M : ∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k) :
    blockDiagFinEmbedding q (blockPermFinConjAction hq x M) =
      blockPermMatrixSection hq x * blockDiagFinEmbedding q M *
        (blockPermMatrixSection hq x)⁻¹ := by
  have h := congr_arg Subtype.val
    ((blockDiagFinMulEquivRange q).apply_symm_apply
      (blockPermConjAction hq x (blockDiagFinMulEquivRange q M)))
  simpa only [blockPermFinConjAction, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.trans_apply,
    coe_blockDiagFinMulEquivRange, coe_blockPermConjAction_apply] using h

/-- Explicit block-factor formula for `blockPermFinConjAction hq`: the action of the coset of `π`
permutes the block factors by `compatiblePermToBlockQuotientPerm q π⁻¹`, reindexing each block
matrix by equality of block cardinalities. -/
theorem blockPermFinConjAction_mk_apply_val {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) (π : compatiblePermSubgroup q)
    (M : ∀ w : blockQuotient q, GL (Fin (blockOfQuotient q w).card) k)
    (w : blockQuotient q) (r s : Fin (blockOfQuotient q w).card) :
    (blockPermFinConjAction hq (QuotientGroup.mk π) M w).val r s =
      (M (compatiblePermToBlockQuotientPerm q π⁻¹ w)).val
        (Fin.cast (card_blockOfQuotient_compatiblePerm q π⁻¹ w).symm r)
        (Fin.cast (card_blockOfQuotient_compatiblePerm q π⁻¹ w).symm s) := by
  have hconj_mat :
      (blockDiagFinEmbedding q (blockPermFinConjAction hq (QuotientGroup.mk π) M) :
        Matrix (Fin n) (Fin n) k) =
      ((blockPermMatrixSection hq (QuotientGroup.mk π) * blockDiagFinEmbedding q M *
        (blockPermMatrixSection hq (QuotientGroup.mk π))⁻¹ : GL (Fin n) k) :
        Matrix (Fin n) (Fin n) k) :=
    congr_arg Units.val (blockDiagFinEmbedding_blockPermFinConjAction hq (QuotientGroup.mk π) M)
  have hconj :
      (blockDiagFinEmbedding q (blockPermFinConjAction hq (QuotientGroup.mk π) M)).val
        (blockOrderIsoFin q w r).1 (blockOrderIsoFin q w s).1 =
      (blockPermMatrixSection hq (QuotientGroup.mk π) * blockDiagFinEmbedding q M *
        (blockPermMatrixSection hq (QuotientGroup.mk π))⁻¹).val
        (blockOrderIsoFin q w r).1 (blockOrderIsoFin q w s).1 :=
    congr_fun (congr_fun hconj_mat (blockOrderIsoFin q w r).1) (blockOrderIsoFin q w s).1
  have hlhs : (blockDiagFinEmbedding q (blockPermFinConjAction hq (QuotientGroup.mk π) M)).val
      (blockOrderIsoFin q w r).1 (blockOrderIsoFin q w s).1 =
      (blockPermFinConjAction hq (QuotientGroup.mk π) M w).val r s := by
    rw [blockDiagFinEmbedding_apply,
      blockDiagEmbedding_apply_of_block_eq q _ (blockOrderIsoFin q w r) (blockOrderIsoFin q w s),
      blockDiagFinEquiv_apply_val, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
  have hinv_ord : (ordRep q π)⁻¹ = ordRep q π⁻¹ := by
    rw [← ordRepHom_apply, ← map_inv, ordRepHom_apply]
  have hrhs : (blockPermMatrixSection hq (QuotientGroup.mk π) * blockDiagFinEmbedding q M *
      (blockPermMatrixSection hq (QuotientGroup.mk π))⁻¹).val
      (blockOrderIsoFin q w r).1 (blockOrderIsoFin q w s).1 =
      (blockDiagFinEmbedding q M).val
        (ordRep q π⁻¹ (blockOrderIsoFin q w r).1)
        (ordRep q π⁻¹ (blockOrderIsoFin q w s).1) := by
    rw [blockPermMatrixSection_mk, ← map_inv, hinv_ord]
    simpa only [Units.val_mul, coe_permMatrixGL, hinv_ord] using
      permMatrix_mul_matrix_mul_permMatrix_inv_apply (k := k) (ordRep q π)
        (blockDiagFinEmbedding q M).val (blockOrderIsoFin q w r).1 (blockOrderIsoFin q w s).1
  rw [hlhs, hrhs, ordRep_apply_blockOrderIsoFin, ordRep_apply_blockOrderIsoFin,
    blockDiagFinEmbedding_apply, blockDiagEmbedding_apply_of_block_eq,
    blockDiagFinEquiv_apply_val, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply] at hconj
  exact hconj

/-- The transported conjugation action of `compatiblePermSubgroup q ⧸ invariantPermSubgroup q` on
`∀ i : Fin (blockCount q), GL (Fin (blockByIdx q i).card) k`. -/
noncomputable def blockPermIdxConjAction {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) :
    (compatiblePermSubgroup q ⧸ invariantPermSubgroup q) →*
      MulAut (∀ i : Fin (blockCount q), GL (Fin (blockByIdx q i).card) k) where
  toFun x :=
    ((blockDiagIdxMulEquivRange q).trans (blockPermConjAction hq x)).trans
      (blockDiagIdxMulEquivRange q).symm
  map_one' := MulEquiv.ext fun M ↦ by
    simp only [MulEquiv.trans_apply, map_one, MulAut.one_apply, MulEquiv.symm_apply_apply]
  map_mul' x y := MulEquiv.ext fun M ↦ by
    simp only [MulEquiv.trans_apply, map_mul, MulAut.mul_apply, MulEquiv.apply_symm_apply]

theorem blockPermIdxConjAction_def {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1) (x : compatiblePermSubgroup q ⧸ invariantPermSubgroup q) :
    blockPermIdxConjAction hq x =
      ((blockDiagIdxMulEquivRange q).trans (blockPermConjAction hq x)).trans
        (blockDiagIdxMulEquivRange q).symm := by rfl

/-- `blockDiagIdxEmbedding q` intertwines `blockPermIdxConjAction hq` with conjugation by
`blockPermMatrixSection hq`. -/
@[simp, grind =]
theorem blockDiagIdxEmbedding_blockPermIdxConjAction {q : Matrix (Fin n) (Fin n) k}
    (hq : ∀ a b, q a b * q b a = 1)
    (x : compatiblePermSubgroup q ⧸ invariantPermSubgroup q)
    (M : ∀ i : Fin (blockCount q), GL (Fin (blockByIdx q i).card) k) :
    blockDiagIdxEmbedding q (blockPermIdxConjAction hq x M) =
      blockPermMatrixSection hq x * blockDiagIdxEmbedding q M *
        (blockPermMatrixSection hq x)⁻¹ := by
  have h := congr_arg Subtype.val
    ((blockDiagIdxMulEquivRange q).apply_symm_apply
      (blockPermConjAction hq x (blockDiagIdxMulEquivRange q M)))
  simpa only [blockPermIdxConjAction, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.trans_apply,
    coe_blockDiagIdxMulEquivRange, coe_blockPermConjAction_apply] using h

end CommRingAction

end CanonicalSection

end QuantumAffineSpace
