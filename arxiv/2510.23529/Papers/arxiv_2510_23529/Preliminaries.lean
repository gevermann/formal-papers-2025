module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cláudia Mendes Araújo, Faustino A. Maciala,
   and Pedro Patrício, "On generalized inverses of matrices associated with certain graph
   classes", arXiv:2510.23529 (arXiv:2510.23529v1), https://arxiv.org/abs/2510.23529v1, DOI:
   https://doi.org/10.1007/s00009-026-03059-6. Original paper copyright (c) 2025 Cláudia Mendes
   Araújo, Faustino A. Maciala, and Pedro Patrício, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC
   BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
   affiliation with the original authors or copyright holders is implied. See
   Papers/arxiv_2510_23529/README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.LinearAlgebra.Matrix.Drazin
public import PaperLib.LinearAlgebra.Matrix.MoorePenrose

/-!
# Preliminaries and Digraph-Matrix Realizations for `arXiv:2510.23529v1`

Foundational definitions, invariance lemmas, full-rank factorizations, and matrix–digraph
realizations for `arXiv:2510.23529v1` (*On generalized inverses of matrices associated with
certain graph classes*, Cláudia Mendes Araújo, Faustino A. Maciala, and Pedro Patrício).

## Main declarations

- **Section A**: `IsStrictlyNonzero`, `isStrictlyNonzero_def`, `isStrictlyNonzero_iff`,
  `IsStrictlyNonzero.ne_zero`, `IsStrictlyNonzero.apply_ne_zero`, `IsStrictlyNonzero.nonempty`,
  `isStrictlyNonzero_of_forall_ne_zero`, `IsStrictlyNonzero.exists_left_inv_replicateCol`,
  `IsStrictlyNonzero.exists_right_inv_replicateRow`, `rank_replicateCol_of_ne_zero`,
  `rank_replicateRow_of_ne_zero`, `drazinIndex_eq_iff_isGroupInvertible_pow_of_not_isUnit`,
  `erratum_lemagi_unit_counterexample`, `IsPermSimilar`, `isPermSimilar_def`, `isPermSimilar_iff`,
  `IsPermSimilar.refl`, `IsPermSimilar.symm`, `IsPermSimilar.trans`, `IsPermSimilar.isUnit_iff`,
  `IsPermSimilar.isDrazinInvertible_iff`, `IsPermSimilar.isGroupInvertible_iff`,
  `IsPermSimilar.drazinIndex_eq`, `IsPermSimilar.drazinInverse`,
  `IsPermSimilar.exists_isMoorePenroseInverse_iff`, `adjMatrix_submatrix_of_iso`,
  `isPermSimilar_adjMatrix_of_iso`, `digraph_adjMatrix_submatrix_of_iso`,
  `isPermSimilar_digraph_adjMatrix_of_iso`.
- **Section B**: `DoubleStarIdx`, `scalarMat1`, `doubleStarMatrix`,
  `doubleStarMatrix_submatrix_sumComm`, `doubleStarFactorL`, `doubleStarFactorR`,
  `doubleStarFactorL_mul_doubleStarFactorR`, `doubleStarFactorR_mul_doubleStarFactorL`,
  `exists_left_inv_doubleStarFactorL`, `rank_doubleStarFactorL`,
  `exists_right_inv_doubleStarFactorR`, `rank_doubleStarFactorR`, `doubleStarIdxEquivOption`,
  `matrixDigraphDoubleStarIso`, `matrixDigraphDoubleStarIso_apply`,
  `matrixDigraphDoubleStarIso_symm_apply`, `exists_doubleStarMatrix_of_iso_doubleStarDigraph`,
  `exists_isPermSimilar_doubleStarMatrix_of_iso_doubleStarDigraph`.
- **Section C**: `linkedStarsDigraph`, `linkedDiagRow`, `linkedDiagCol`,
  `linkedDiagRow_mul_linkedDiagCol`, `conjTranspose_linkedDiagCol_mul_linkedDiagCol`,
  `linkedDiagRow_mul_conjTranspose_linkedDiagRow`, `exists_right_inv_linkedDiagRow`,
  `exists_left_inv_linkedDiagCol`, `rank_linkedDiagRow`, `rank_linkedDiagCol`,
  `linkedStarsBlockMatrix`, `linkedStarsFactorL`, `linkedStarsFactorR`,
  `linkedStarsFactorL_mul_linkedStarsFactorR`, `linkedStarsFactorR_mul_linkedStarsFactorL`,
  `exists_left_inv_linkedStarsFactorL`, `rank_linkedStarsFactorL`,
  `exists_right_inv_linkedStarsFactorR`, `rank_linkedStarsFactorR`,
  `matrixDigraph_linkedStarsBlockMatrix_eq`,
  `exists_linkedStarsBlockMatrix_of_iso_linkedStarsDigraph`,
  `exists_isPermSimilar_linkedStarsBlockMatrix_of_iso_linkedStarsDigraph`,
  `doubleStarDigraphLinkedStarsIso`, `doubleStarDigraphLinkedStarsIso_symm_apply_inl_zero`,
  `doubleStarDigraphLinkedStarsIso_symm_apply_inl_one`,
  `doubleStarDigraphLinkedStarsIso_symm_apply_inr_zero`,
  `doubleStarDigraphLinkedStarsIso_symm_apply_inr_one`.

## Source correspondence

-  (`generalized_inverses.tex`,
  `arXiv:2510.23529v1`, lines 220–322): `drazinIndex_eq_iff_isGroupInvertible_pow_of_not_isUnit`
  (repaired ), `IsPermSimilar`, `adjMatrix_submatrix_of_iso`,
  `digraph_adjMatrix_submatrix_of_iso`; Cline's Theorem, MacDuffee's Lemma,
  and Schur block inversion come from `PaperLib.LinearAlgebra.Matrix`.
-  (`\eqref{matdsg}`, `\eqref{fullrank}`): `DoubleStarIdx`,
  `doubleStarMatrix`, `doubleStarFactorL`, `doubleStarFactorR`,
  `matrixDigraphDoubleStarIso`, `exists_doubleStarMatrix_of_iso_doubleStarDigraph`.
-  (`\eqref{matgls}`, `\eqref{fullrankgls}`): `linkedStarsDigraph`,
  `linkedDiagRow`, `linkedDiagCol`, `linkedStarsBlockMatrix`, `linkedStarsFactorL`,
  `linkedStarsFactorR`, `matrixDigraph_linkedStarsBlockMatrix_eq`,
  `exists_linkedStarsBlockMatrix_of_iso_linkedStarsDigraph`,
  `doubleStarDigraphLinkedStarsIso`.

## Formalization Notes

- **Discrepancy 1**: the standalone lemma statement omits the singularity
  assumption `¬ IsUnit A` from the preceding paragraph; over `ℚ`, both `1 : Matrix (Fin 1) (Fin 1)
  ℚ` and the `2 × 2` adjacency matrix of $K_2$ satisfy the positive-power criterion for `k = 1`
  while having Drazin index `0 ≠ 1` (`erratum_lemagi_unit_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2510_23529

open Matrix

/-! ### Section A: Strictly nonzero vectors, Section 2 preliminaries, and permutation similarity -/

section StrictlyNonzero

section Base
variable {ι K : Type*} [Zero K]

/-- `v : ι → K` is strictly nonzero if `v ≠ 0` (forcing `Nonempty ι`) and `∀ i, v i ≠ 0`. -/
def IsStrictlyNonzero (v : ι → K) : Prop := v ≠ 0 ∧ ∀ i, v i ≠ 0
theorem isStrictlyNonzero_def (v : ι → K) : IsStrictlyNonzero v = (v ≠ 0 ∧ ∀ i, v i ≠ 0) := rfl
@[simp, grind =] theorem isStrictlyNonzero_iff {v : ι → K} :
    IsStrictlyNonzero v ↔ v ≠ 0 ∧ ∀ i, v i ≠ 0 := Iff.rfl
/-- A strictly nonzero vector is nonzero. -/
theorem IsStrictlyNonzero.ne_zero {v : ι → K} (hv : IsStrictlyNonzero v) : v ≠ 0 := hv.1
/-- Every entry of a strictly nonzero vector is nonzero. -/
theorem IsStrictlyNonzero.apply_ne_zero {v : ι → K} (hv : IsStrictlyNonzero v) (i : ι) :
    v i ≠ 0 := hv.2 i
/-- A strictly nonzero vector has a nonempty index type. -/
theorem IsStrictlyNonzero.nonempty {v : ι → K} (hv : IsStrictlyNonzero v) : Nonempty ι := by
  by_contra h; rw [not_nonempty_iff] at h
  exact hv.1 (funext fun i ↦ IsEmpty.elim' h i)
/-- On a nonempty index type, an entrywise nonzero vector is strictly nonzero. -/
theorem isStrictlyNonzero_of_forall_ne_zero [Nonempty ι] {v : ι → K} (hv : ∀ i, v i ≠ 0) :
    IsStrictlyNonzero v :=
  ⟨fun h ↦ let ⟨i⟩ := ‹Nonempty ι›; hv i (congrFun h i), hv⟩
end Base

section OneSidedInv
variable {α K : Type*} [DivisionRing K] [Fintype α]

/-- Any nonzero `y : α → K` yields a left inverse for `Matrix.replicateCol (Fin 1) y`. -/
theorem exists_left_inv_replicateCol_of_ne_zero {y : α → K} (hy : y ≠ 0) :
    ∃ L : Matrix (Fin 1) α K, L * Matrix.replicateCol (Fin 1) y = 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  refine ⟨Matrix.of fun _ i ↦ if i = i₀ then (y i₀)⁻¹ else 0, ?_⟩
  ext a b; fin_cases a; fin_cases b
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.replicateCol_apply, Matrix.one_apply_eq]
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (fun hi ↦ (hi (Finset.mem_univ _)).elim)]
  simp [inv_mul_cancel₀ hi₀]
/-- A strictly nonzero `y` yields a left inverse for `Matrix.replicateCol (Fin 1) y`. -/
theorem IsStrictlyNonzero.exists_left_inv_replicateCol {y : α → K} (hy : IsStrictlyNonzero y) :
    ∃ L : Matrix (Fin 1) α K, L * Matrix.replicateCol (Fin 1) y = 1 :=
  exists_left_inv_replicateCol_of_ne_zero hy.ne_zero
/-- Any nonzero `x : α → K` yields a right inverse for `Matrix.replicateRow (Fin 1) x`. -/
theorem exists_right_inv_replicateRow_of_ne_zero {x : α → K} (hx : x ≠ 0) :
    ∃ R₀ : Matrix α (Fin 1) K, Matrix.replicateRow (Fin 1) x * R₀ = 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  refine ⟨Matrix.of fun i _ ↦ if i = i₀ then (x i₀)⁻¹ else 0, ?_⟩
  ext a b; fin_cases a; fin_cases b
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.of_apply, Matrix.one_apply_eq]
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (fun hi ↦ (hi (Finset.mem_univ _)).elim)]
  simp [mul_inv_cancel₀ hi₀]
/-- A strictly nonzero `x` yields a right inverse for `Matrix.replicateRow (Fin 1) x`. -/
theorem IsStrictlyNonzero.exists_right_inv_replicateRow {x : α → K} (hx : IsStrictlyNonzero x) :
    ∃ R₀ : Matrix α (Fin 1) K, Matrix.replicateRow (Fin 1) x * R₀ = 1 :=
  exists_right_inv_replicateRow_of_ne_zero hx.ne_zero
end OneSidedInv

/-- Over a field `K`, nonzero `y : α → K` gives `(Matrix.replicateCol (Fin 1) y).rank = 1`. -/
theorem rank_replicateCol_of_ne_zero {α K : Type*} [Field K] {y : α → K} (hy : y ≠ 0) :
    (Matrix.replicateCol (Fin 1) y).rank = 1 := by
  refine le_antisymm ((Matrix.replicateCol (Fin 1) y).rank_le_card_width.trans_eq
    (Fintype.card_fin 1)) ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have hdet : ((Matrix.replicateCol (Fin 1) y).submatrix (fun _ : Fin 1 ↦ i₀) id).det ≠ 0 := by
    simpa [Matrix.det_fin_one] using hi₀
  have h1 : ((Matrix.replicateCol (Fin 1) y).submatrix (fun _ : Fin 1 ↦ i₀) id).rank = 1 := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  calc 1 = ((Matrix.replicateCol (Fin 1) y).submatrix (fun _ : Fin 1 ↦ i₀) id).rank := h1.symm
    _ ≤ (Matrix.replicateCol (Fin 1) y).rank := Matrix.rank_submatrix_le _ _ _

/-- Over a field `K`, nonzero `x : α → K` gives `(Matrix.replicateRow (Fin 1) x).rank = 1`. -/
theorem rank_replicateRow_of_ne_zero {α K : Type*} [Field K] [Fintype α] {x : α → K}
    (hx : x ≠ 0) : (Matrix.replicateRow (Fin 1) x).rank = 1 := by
  refine le_antisymm ((Matrix.replicateRow (Fin 1) x).rank_le_card_height.trans_eq
    (Fintype.card_fin 1)) ?_
  obtain ⟨R₀, hR⟩ := exists_right_inv_replicateRow_of_ne_zero hx
  calc 1 = (1 : Matrix (Fin 1) (Fin 1) K).rank := by rw [Matrix.rank_one, Fintype.card_fin]
    _ = (Matrix.replicateRow (Fin 1) x * R₀).rank := by rw [hR]
    _ ≤ (Matrix.replicateRow (Fin 1) x).rank := Matrix.rank_mul_le_left _ _

end StrictlyNonzero

section DrazinPreliminaries
/-- Repaired index-power characterization for non-invertible matrices over a field `K`. -/
theorem drazinIndex_eq_iff_isGroupInvertible_pow_of_not_isUnit {K n : Type*} [Field K]
    [Fintype n] [DecidableEq n] {A : Matrix n n K} (hnu : ¬ IsUnit A) {k : ℕ} :
    drazinIndex A = k ↔
      0 < k ∧ IsGroupInvertible (A ^ k) ∧ ∀ i, 0 < i → i < k → ¬ IsGroupInvertible (A ^ i) :=
  Matrix.drazinIndex_eq_iff_isGroupInvertible_pow hnu

/-- **Discrepancy 1 counterexample**: over `ℚ`, the `2 × 2` adjacency matrix
`A = (⊤ : SimpleGraph (Fin 2)).adjMatrix ℚ = !![0, 1; 1, 0]` of $K_2$ (which equals
`doubleStarMatrix 1 1 ![] ![] ![] ![]`) is a graph adjacency matrix satisfying all hypotheses of
the unguarded index-power criterion for `k = 1`, yet `drazinIndex A = 0 ≠ 1`. -/
theorem erratum_lemagi_unit_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℚ := (⊤ : SimpleGraph (Fin 2)).adjMatrix ℚ
    IsUnit A ∧ 0 < 1 ∧ IsGroupInvertible (A ^ 1) ∧
      (∀ i, 0 < i → i < 1 → ¬ IsGroupInvertible (A ^ i)) ∧
      drazinIndex A = 0 ∧ drazinIndex A ≠ 1 := by
  intro A
  have hA2 : A * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hunit : IsUnit A := ⟨⟨A, A, hA2, hA2⟩, rfl⟩
  refine ⟨hunit, Nat.one_pos, ?_, fun i hi hlt ↦ by omega, hunit.drazinIndex_eq_zero, ?_⟩
  · rw [pow_one]; exact hunit.isGroupInvertible
  · rw [hunit.drazinIndex_eq_zero]; exact zero_ne_one
end DrazinPreliminaries

section PermutationSimilarity
variable {n R : Type*} [Semiring R] [Fintype n] [DecidableEq n]

/-- `A` and `B` are permutation similar if `A = σ.permMatrix R * B * σ⁻¹.permMatrix R`. -/
def IsPermSimilar (A B : Matrix n n R) : Prop :=
  ∃ σ : Equiv.Perm n, A = σ.permMatrix R * B * σ⁻¹.permMatrix R
theorem isPermSimilar_def (A B : Matrix n n R) :
    IsPermSimilar A B = ∃ σ : Equiv.Perm n, A = σ.permMatrix R * B * σ⁻¹.permMatrix R := rfl
@[simp, grind =] theorem isPermSimilar_iff {A B : Matrix n n R} :
    IsPermSimilar A B ↔ ∃ σ : Equiv.Perm n, A = σ.permMatrix R * B * σ⁻¹.permMatrix R := Iff.rfl

private lemma permMatrix_mul_mul_inv_permMatrix (σ : Equiv.Perm n) (B : Matrix n n R) :
    σ.permMatrix R * B * σ⁻¹.permMatrix R = B.submatrix σ σ := by
  rw [Matrix.mul_assoc, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    Matrix.submatrix_submatrix]
  rfl

/-- Permutation similarity is equivalent to simultaneous row-column reindexing by a permutation. -/
theorem isPermSimilar_iff_exists_submatrix {A B : Matrix n n R} :
    IsPermSimilar A B ↔ ∃ σ : Equiv.Perm n, A = B.submatrix σ σ := by
  simp only [isPermSimilar_iff, permMatrix_mul_mul_inv_permMatrix]
/-- If `A.submatrix σ σ = B` for a permutation `σ`, then `IsPermSimilar A B`. -/
theorem isPermSimilar_of_submatrix {A B : Matrix n n R} (σ : Equiv.Perm n)
    (h : A.submatrix σ σ = B) : IsPermSimilar A B := by
  refine isPermSimilar_iff_exists_submatrix.mpr ⟨σ⁻¹, ?_⟩
  rw [← h, Matrix.submatrix_submatrix]; simp
/-- Permutation similarity is reflexive. -/
theorem IsPermSimilar.refl (A : Matrix n n R) : IsPermSimilar A A :=
  isPermSimilar_iff_exists_submatrix.mpr ⟨1, by simp⟩
/-- Permutation similarity is symmetric. -/
theorem IsPermSimilar.symm {A B : Matrix n n R} (h : IsPermSimilar A B) : IsPermSimilar B A := by
  rcases isPermSimilar_iff_exists_submatrix.mp h with ⟨σ, rfl⟩
  exact isPermSimilar_of_submatrix σ rfl
/-- Permutation similarity is transitive. -/
theorem IsPermSimilar.trans {A B C : Matrix n n R}
    (h₁ : IsPermSimilar A B) (h₂ : IsPermSimilar B C) : IsPermSimilar A C := by
  rcases isPermSimilar_iff_exists_submatrix.mp h₁ with ⟨σ, rfl⟩
  rcases isPermSimilar_iff_exists_submatrix.mp h₂ with ⟨τ, rfl⟩
  exact isPermSimilar_iff_exists_submatrix.mpr ⟨τ * σ, by rw [Matrix.submatrix_submatrix]; rfl⟩
/-- Permutation similarity preserves and reflects invertibility (`IsUnit`). -/
theorem IsPermSimilar.isUnit_iff {A B : Matrix n n R} (h : IsPermSimilar A B) :
    IsUnit A ↔ IsUnit B := by
  rcases h with ⟨σ, rfl⟩
  let u : (Matrix n n R)ˣ := ⟨σ.permMatrix R, σ⁻¹.permMatrix R,
    by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
    by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩
  change IsUnit ((u : Matrix n n R) * B * (↑u⁻¹ : Matrix n n R)) ↔ IsUnit B
  refine ⟨fun hA ↦ ?_, fun hB ↦ (u.isUnit.mul hB).mul u⁻¹.isUnit⟩
  have h1 := (u⁻¹.isUnit.mul hA).mul u.isUnit
  rwa [← Matrix.mul_assoc (↑u⁻¹ : Matrix n n R), ← Matrix.mul_assoc (↑u⁻¹ : Matrix n n R),
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one] at h1
/-- Permutation similarity preserves and reflects `IsDrazinInvertible`. -/
theorem IsPermSimilar.isDrazinInvertible_iff {A B : Matrix n n R} (h : IsPermSimilar A B) :
    IsDrazinInvertible A ↔ IsDrazinInvertible B := by
  rcases h with ⟨σ, rfl⟩; exact Matrix.isDrazinInvertible_permMatrix_mul_permMatrix_iff σ B
/-- Permutation similarity preserves and reflects `IsGroupInvertible`. -/
theorem IsPermSimilar.isGroupInvertible_iff {A B : Matrix n n R} (h : IsPermSimilar A B) :
    IsGroupInvertible A ↔ IsGroupInvertible B := by
  rcases h with ⟨σ, rfl⟩; exact Matrix.isGroupInvertible_permMatrix_mul_permMatrix_iff σ B
/-- Permutation similarity preserves `drazinIndex`. -/
theorem IsPermSimilar.drazinIndex_eq {A B : Matrix n n R} (h : IsPermSimilar A B) :
    drazinIndex A = drazinIndex B := by
  rcases h with ⟨σ, rfl⟩; exact Matrix.drazinIndex_permMatrix_mul_permMatrix σ B
/-- Permutation similarity preserves `drazinInverse` up to the same permutation similarity. -/
theorem IsPermSimilar.drazinInverse {A B : Matrix n n R} (h : IsPermSimilar A B) :
    IsPermSimilar (drazinInverse A) (drazinInverse B) := by
  rcases h with ⟨σ, rfl⟩; exact ⟨σ, Matrix.drazinInverse_permMatrix_mul_permMatrix σ B⟩
/-- Permutation similarity preserves and reflects existence of a Moore–Penrose inverse. -/
theorem IsPermSimilar.exists_isMoorePenroseInverse_iff [StarRing R] {A B : Matrix n n R}
    (h : IsPermSimilar A B) :
    (∃ H : Matrix n n R, IsMoorePenroseInverse A H) ↔
      ∃ H : Matrix n n R, IsMoorePenroseInverse B H := by
  rcases h with ⟨σ, rfl⟩
  exact Matrix.exists_isMoorePenroseInverse_permMatrix_mul_permMatrix_iff σ σ⁻¹ B
end PermutationSimilarity

section GraphIsomorphismAdjMatrix
/-- `e : G₁ ≃g G₂` identifies `(G₁.adjMatrix K).submatrix e.symm e.symm` with `G₂.adjMatrix K`.
-/
theorem adjMatrix_submatrix_of_iso {V W K : Type*} [Zero K] [One K]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) : (G₁.adjMatrix K).submatrix e.symm e.symm = G₂.adjMatrix K :=
  e.reindex_adjMatrix K
/-- Isomorphic simple graphs on the same vertex type have permutation-similar adjacency matrices.
-/
theorem isPermSimilar_adjMatrix_of_iso {V K : Type*} [Semiring K]
    [Fintype V] [DecidableEq V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    IsPermSimilar (G₁.adjMatrix K) (G₂.adjMatrix K) :=
  isPermSimilar_of_submatrix e.symm.toEquiv (adjMatrix_submatrix_of_iso e)
/-- `φ : D₁.Iso D₂` identifies `(D₁.adjMatrix K).submatrix φ.symm φ.symm` with `D₂.adjMatrix K`.
-/
theorem digraph_adjMatrix_submatrix_of_iso {V W K : Type*} [Zero K] [One K]
    {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) :
    (D₁.adjMatrix K).submatrix φ.symm φ.symm = D₂.adjMatrix K := by
  classical
  ext u v; simp only [Matrix.submatrix_apply, Digraph.adjMatrix_apply, ← φ.symm.map_rel_iff]
/-- Isomorphic digraphs on the same vertex type have permutation-similar adjacency matrices. -/
theorem isPermSimilar_digraph_adjMatrix_of_iso {V K : Type*} [Semiring K]
    [Fintype V] [DecidableEq V] {D₁ D₂ : Digraph V} (φ : D₁.Iso D₂) :
    IsPermSimilar (D₁.adjMatrix K) (D₂.adjMatrix K) :=
  isPermSimilar_of_submatrix φ.symm.toEquiv (digraph_adjMatrix_submatrix_of_iso φ)
end GraphIsomorphismAdjMatrix

/-! ### Section B: Double star digraphs and block matrix -/

section DoubleStar

/-- Canonical vertex index type `(Fin 1 ⊕ α) ⊕ (Fin 1 ⊕ β)` for the double-star block matrix. -/
abbrev DoubleStarIdx (α β : Type*) := (Fin 1 ⊕ α) ⊕ (Fin 1 ⊕ β)

/-- The `1 × 1` scalar matrix with unique entry `a`. -/
def scalarMat1 {K : Type*} (a : K) : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ a
theorem scalarMat1_def {K : Type*} (a : K) : scalarMat1 a = Matrix.of fun _ _ ↦ a := rfl
@[simp, grind =] theorem scalarMat1_apply {K : Type*} (a : K) (i j : Fin 1) :
    scalarMat1 a i j = a := rfl
@[simp] theorem scalarMat1_zero {K : Type*} [Zero K] : scalarMat1 (0 : K) = 0 := rfl
@[simp] theorem scalarMat1_one {K : Type*} [Zero K] [One K] : scalarMat1 (1 : K) = 1 := by
  ext i j; fin_cases i; fin_cases j; simp
@[simp] theorem scalarMat1_add {K : Type*} [Add K] (a b : K) :
    scalarMat1 (a + b) = scalarMat1 a + scalarMat1 b := rfl
@[simp] theorem scalarMat1_neg {K : Type*} [Neg K] (a : K) :
    scalarMat1 (-a) = -scalarMat1 a := rfl
@[simp] theorem scalarMat1_sub {K : Type*} [Sub K] (a b : K) :
    scalarMat1 (a - b) = scalarMat1 a - scalarMat1 b := rfl
@[simp] theorem scalarMat1_smul {R K : Type*} [SMul R K] (r : R) (a : K) :
    scalarMat1 (r • a) = r • scalarMat1 a := rfl
@[simp] theorem scalarMat1_mul {K : Type*} [Mul K] [AddCommMonoid K] (a b : K) :
    scalarMat1 a * scalarMat1 b = scalarMat1 (a * b) := by ext i j; simp [Matrix.mul_apply]
@[simp] theorem scalarMat1_pow {K : Type*} [Semiring K] (a : K) (k : ℕ) :
    scalarMat1 a ^ k = scalarMat1 (a ^ k) := by
  induction k with | zero => simp | succ k ih => rw [pow_succ, ih, scalarMat1_mul, ← pow_succ]
@[simp] theorem scalarMat1_transpose {K : Type*} (a : K) : (scalarMat1 a)ᵀ = scalarMat1 a := rfl
@[simp] theorem scalarMat1_conjTranspose {K : Type*} [Star K] (a : K) :
    (scalarMat1 a)ᴴ = scalarMat1 (star a) := rfl
/-- `scalarMat1 a` equals `a • 1`. -/
theorem scalarMat1_eq_smul_one {K : Type*} [MulOneClass K] [Zero K] (a : K) :
    scalarMat1 a = a • (1 : Matrix (Fin 1) (Fin 1) K) := by
  ext i j; fin_cases i; fin_cases j; simp
/-- `scalarMat1` is injective. -/
theorem scalarMat1_inj {K : Type*} {a b : K} : scalarMat1 a = scalarMat1 b ↔ a = b :=
  ⟨fun h ↦ congrFun (congrFun h 0) 0, fun h ↦ h ▸ rfl⟩
/-- `scalarMat1 a` is a unit iff `a` is a unit. -/
theorem isUnit_scalarMat1_iff {K : Type*} [Semiring K] {a : K} :
    IsUnit (scalarMat1 a) ↔ IsUnit a := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨⟨a, (↑u⁻¹ : Matrix (Fin 1) (Fin 1) K) 0 0, ?_, ?_⟩, rfl⟩,
    fun ⟨u, hu⟩ ↦ hu ▸ ⟨⟨scalarMat1 u, scalarMat1 ↑u⁻¹, by simp, by simp⟩, rfl⟩⟩
  · simpa [Matrix.mul_apply] using
      congrFun (congrFun (hu ▸ u.mul_inv : scalarMat1 a * ↑u⁻¹ = 1) 0) 0
  · simpa [Matrix.mul_apply] using
      congrFun (congrFun (hu ▸ u.inv_mul : ↑u⁻¹ * scalarMat1 a = 1) 0) 0
/-- Inversion of `scalarMat1 a` over a field `K`. -/
theorem inv_scalarMat1 {K : Type*} [Field K] (a : K) : (scalarMat1 a)⁻¹ = scalarMat1 a⁻¹ := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact Matrix.inv_eq_right_inv (by rw [scalarMat1_mul, mul_inv_cancel₀ ha, scalarMat1_one])
/-- Left multiplication of a replicated row by `scalarMat1 a`. -/
theorem scalarMat1_mul_replicateRow {α K : Type*} [NonUnitalNonAssocSemiring K]
    (a : K) (x : α → K) :
    scalarMat1 a * Matrix.replicateRow (Fin 1) x = Matrix.replicateRow (Fin 1) (a • x) := by
  ext i j; simp [Matrix.mul_apply]
/-- Product of a replicated row and replicated column over `Fin 1`. -/
theorem replicateRow_mul_replicateCol_eq_scalarMat1 {α K : Type*} [Fintype α] [Mul K]
    [AddCommMonoid K] (x y : α → K) :
    Matrix.replicateRow (Fin 1) x * Matrix.replicateCol (Fin 1) y = scalarMat1 (x ⬝ᵥ y) := rfl
/-- Right multiplication of a replicated column by `scalarMat1 a`. -/
theorem replicateCol_mul_scalarMat1 {α K : Type*} [NonUnitalNonAssocSemiring K]
    (y : α → K) (a : K) :
    Matrix.replicateCol (Fin 1) y * scalarMat1 a =
      Matrix.replicateCol (Fin 1) (fun i ↦ y i * a) := by
  ext i j; simp [Matrix.mul_apply]

section DoubleStarMatrixDef
variable {α β K : Type*} [Zero K] (a b : K) (x y : α → K) (z w : β → K)

/-- The `2 × 2` block-of-blocks double-star matrix with off-diagonal scalar couplings `a, b` and
star-arm vectors `x, y, z, w`. -/
def doubleStarMatrix : Matrix (DoubleStarIdx α β) (DoubleStarIdx α β) K :=
  fromBlocks
    (fromBlocks 0 (Matrix.replicateRow (Fin 1) x) (Matrix.replicateCol (Fin 1) y) 0)
    (fromBlocks (scalarMat1 a) 0 0 0) (fromBlocks (scalarMat1 b) 0 0 0)
    (fromBlocks 0 (Matrix.replicateRow (Fin 1) z) (Matrix.replicateCol (Fin 1) w) 0)
theorem doubleStarMatrix_def :
    doubleStarMatrix a b x y z w =
      fromBlocks
        (fromBlocks 0 (Matrix.replicateRow (Fin 1) x) (Matrix.replicateCol (Fin 1) y) 0)
        (fromBlocks (scalarMat1 a) 0 0 0) (fromBlocks (scalarMat1 b) 0 0 0)
        (fromBlocks 0 (Matrix.replicateRow (Fin 1) z) (Matrix.replicateCol (Fin 1) w) 0) := rfl
@[simp, grind =] theorem toBlocks₁₁_doubleStarMatrix :
    (doubleStarMatrix a b x y z w).toBlocks₁₁ =
      fromBlocks 0 (Matrix.replicateRow (Fin 1) x) (Matrix.replicateCol (Fin 1) y) 0 := rfl
@[simp, grind =] theorem toBlocks₁₂_doubleStarMatrix :
    (doubleStarMatrix a b x y z w).toBlocks₁₂ = fromBlocks (scalarMat1 a) 0 0 0 := rfl
@[simp, grind =] theorem toBlocks₂₁_doubleStarMatrix :
    (doubleStarMatrix a b x y z w).toBlocks₂₁ = fromBlocks (scalarMat1 b) 0 0 0 := rfl
@[simp, grind =] theorem toBlocks₂₂_doubleStarMatrix :
    (doubleStarMatrix a b x y z w).toBlocks₂₂ =
      fromBlocks 0 (Matrix.replicateRow (Fin 1) z) (Matrix.replicateCol (Fin 1) w) 0 := rfl
@[simp, grind =] theorem doubleStarMatrix_apply_inl_inl (u v : Fin 1 ⊕ α) :
    doubleStarMatrix a b x y z w (.inl u) (.inl v) =
      fromBlocks 0 (Matrix.replicateRow (Fin 1) x) (Matrix.replicateCol (Fin 1) y) 0 u v := rfl
@[simp, grind =] theorem doubleStarMatrix_apply_inl_inr (u : Fin 1 ⊕ α) (v : Fin 1 ⊕ β) :
    doubleStarMatrix a b x y z w (.inl u) (.inr v) = fromBlocks (scalarMat1 a) 0 0 0 u v := rfl
@[simp, grind =] theorem doubleStarMatrix_apply_inr_inl (u : Fin 1 ⊕ β) (v : Fin 1 ⊕ α) :
    doubleStarMatrix a b x y z w (.inr u) (.inl v) = fromBlocks (scalarMat1 b) 0 0 0 u v := rfl
@[simp, grind =] theorem doubleStarMatrix_apply_inr_inr (u v : Fin 1 ⊕ β) :
    doubleStarMatrix a b x y z w (.inr u) (.inr v) =
      fromBlocks 0 (Matrix.replicateRow (Fin 1) z) (Matrix.replicateCol (Fin 1) w) 0 u v := rfl
/-- Swapping the two star halves via `Equiv.sumComm` swaps `(a, x, y)` and `(b, z, w)`. -/
theorem doubleStarMatrix_submatrix_sumComm :
    (doubleStarMatrix a b x y z w).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) =
      doubleStarMatrix b a z w x y := by
  rw [doubleStarMatrix_def, doubleStarMatrix_def]
  exact Matrix.fromBlocks_submatrix_sum_swap_sum_swap _ _ _ _
end DoubleStarMatrixDef

section DoubleStarFactorsDef
variable {α β K : Type*} [Zero K] [One K]

/-- Left rank-`4` factor `F` in the canonical full-rank factorization of `doubleStarMatrix`. -/
def doubleStarFactorL (a b : K) (y : α → K) (w : β → K) :
    Matrix (DoubleStarIdx α β) ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) K :=
  fromBlocks
    (fromBlocks 0 1 (Matrix.replicateCol (Fin 1) y) 0) (fromBlocks (scalarMat1 a) 0 0 0)
    (fromBlocks (scalarMat1 b) 0 0 0) (fromBlocks 0 1 (Matrix.replicateCol (Fin 1) w) 0)
theorem doubleStarFactorL_def (a b : K) (y : α → K) (w : β → K) :
    doubleStarFactorL a b y w =
      fromBlocks
        (fromBlocks 0 1 (Matrix.replicateCol (Fin 1) y) 0) (fromBlocks (scalarMat1 a) 0 0 0)
        (fromBlocks (scalarMat1 b) 0 0 0)
        (fromBlocks 0 1 (Matrix.replicateCol (Fin 1) w) 0) := rfl
/-- Right rank-`4` factor `G` in the canonical full-rank factorization of `doubleStarMatrix`. -/
def doubleStarFactorR (x : α → K) (z : β → K) :
    Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) (DoubleStarIdx α β) K :=
  fromBlocks
    (fromBlocks 1 0 0 (Matrix.replicateRow (Fin 1) x)) 0 0
    (fromBlocks 1 0 0 (Matrix.replicateRow (Fin 1) z))
theorem doubleStarFactorR_def (x : α → K) (z : β → K) :
    doubleStarFactorR x z =
      fromBlocks
        (fromBlocks 1 0 0 (Matrix.replicateRow (Fin 1) x)) 0 0
        (fromBlocks 1 0 0 (Matrix.replicateRow (Fin 1) z)) := rfl
end DoubleStarFactorsDef

/-- Factorization `doubleStarFactorL a b y w * doubleStarFactorR x z =
doubleStarMatrix a b x y z w`. -/
theorem doubleStarFactorL_mul_doubleStarFactorR {α β K : Type*} [Semiring K]
    (a b : K) (x y : α → K) (z w : β → K) :
    doubleStarFactorL a b y w * doubleStarFactorR x z = doubleStarMatrix a b x y z w := by
  rw [doubleStarFactorL_def, doubleStarFactorR_def, doubleStarMatrix_def,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, add_zero, zero_add]

/-- Swapped `4 × 4` block product `doubleStarFactorR x z * doubleStarFactorL a b y w`. -/
theorem doubleStarFactorR_mul_doubleStarFactorL {α β K : Type*} [Semiring K]
    [Fintype α] [Fintype β] (a b : K) (x y : α → K) (z w : β → K) :
    doubleStarFactorR x z * doubleStarFactorL a b y w =
      fromBlocks
        (fromBlocks 0 1 (scalarMat1 (x ⬝ᵥ y)) 0) (fromBlocks (scalarMat1 a) 0 0 0)
        (fromBlocks (scalarMat1 b) 0 0 0) (fromBlocks 0 1 (scalarMat1 (z ⬝ᵥ w)) 0) := by
  rw [doubleStarFactorR_def, doubleStarFactorL_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, add_zero, zero_add, replicateRow_mul_replicateCol_eq_scalarMat1]

/-- When `y ≠ 0` and `w ≠ 0`, `doubleStarFactorL a b y w` admits a left inverse. -/
theorem exists_left_inv_doubleStarFactorL {α β K : Type*} [DivisionRing K]
    [Fintype α] [Fintype β] {y : α → K} {w : β → K} (a b : K) (hy : y ≠ 0) (hw : w ≠ 0) :
    ∃ L : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) (DoubleStarIdx α β) K,
      L * doubleStarFactorL a b y w = 1 := by
  obtain ⟨L₁, hL₁⟩ := exists_left_inv_replicateCol_of_ne_zero hy
  obtain ⟨L₂, hL₂⟩ := exists_left_inv_replicateCol_of_ne_zero hw
  refine ⟨fromBlocks (fromBlocks 0 L₁ 1 0) (fromBlocks 0 0 0 (-(scalarMat1 a * L₂)))
    (fromBlocks 0 0 0 (-(scalarMat1 b * L₁))) (fromBlocks 0 L₂ 1 0), ?_⟩
  rw [doubleStarFactorL_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    ← Matrix.fromBlocks_one]
  simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.fromBlocks_zero,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul,
    Matrix.mul_assoc, hL₁, hL₂, add_zero, zero_add, add_neg_cancel, neg_add_cancel]

/-- When `y ≠ 0` and `w ≠ 0` over a field `K`, `doubleStarFactorL a b y w` has full rank `4`. -/
theorem rank_doubleStarFactorL {α β K : Type*} [Field K] [Finite α] [Finite β]
    {y : α → K} {w : β → K} (a b : K) (hy : y ≠ 0) (hw : w ≠ 0) :
    (doubleStarFactorL a b y w).rank = 4 := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have hcard : Fintype.card ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) = 4 := by simp
  refine le_antisymm ((doubleStarFactorL a b y w).rank_le_card_width.trans_eq hcard) ?_
  obtain ⟨L, hL⟩ := exists_left_inv_doubleStarFactorL a b hy hw
  simpa only [hL, Matrix.rank_one, hcard] using
    Matrix.rank_mul_le_right L (doubleStarFactorL a b y w)

/-- When `x ≠ 0` and `z ≠ 0`, `doubleStarFactorR x z` admits a right inverse. -/
theorem exists_right_inv_doubleStarFactorR {α β K : Type*} [DivisionRing K]
    [Fintype α] [Fintype β] {x : α → K} {z : β → K} (hx : x ≠ 0) (hz : z ≠ 0) :
    ∃ R₀ : Matrix (DoubleStarIdx α β) ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) K,
      doubleStarFactorR x z * R₀ = 1 := by
  obtain ⟨R₁, hR₁⟩ := exists_right_inv_replicateRow_of_ne_zero hx
  obtain ⟨R₂, hR₂⟩ := exists_right_inv_replicateRow_of_ne_zero hz
  refine ⟨fromBlocks (fromBlocks 1 0 0 R₁) 0 0 (fromBlocks 1 0 0 R₂), ?_⟩
  rw [doubleStarFactorR_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    ← Matrix.fromBlocks_one]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    hR₁, hR₂, add_zero, zero_add]

/-- When `x ≠ 0` and `z ≠ 0` over a field `K`, `doubleStarFactorR x z` has full row rank `4`. -/
theorem rank_doubleStarFactorR {α β K : Type*} [Field K] [Fintype α] [Fintype β]
    {x : α → K} {z : β → K} (hx : x ≠ 0) (hz : z ≠ 0) :
    (doubleStarFactorR x z).rank = 4 := by
  have hcard : Fintype.card ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) = 4 := by simp
  refine le_antisymm ((doubleStarFactorR x z).rank_le_card_height.trans_eq hcard) ?_
  obtain ⟨R₀, hR⟩ := exists_right_inv_doubleStarFactorR hx hz
  simpa only [hR, Matrix.rank_one, hcard] using
    Matrix.rank_mul_le_left (doubleStarFactorR x z) R₀

/-- Equivalence between `DoubleStarIdx (Fin m) (Fin n)` and `Option (Fin m) ⊕ Option (Fin n)`. -/
def doubleStarIdxEquivOption (m n : ℕ) :
    DoubleStarIdx (Fin m) (Fin n) ≃ Option (Fin m) ⊕ Option (Fin n) where
  toFun
    | .inl (.inl _) => .inl none | .inl (.inr i) => .inl (some i)
    | .inr (.inl _) => .inr none | .inr (.inr j) => .inr (some j)
  invFun
    | .inl none => .inl (.inl 0) | .inl (some i) => .inl (.inr i)
    | .inr none => .inr (.inl 0) | .inr (some j) => .inr (.inr j)
  left_inv x := by rcases x with (k | i) | (k | j) <;> first | rw [Fin.eq_zero k] | rfl
  right_inv x := by rcases x with (_ | i) | (_ | j) <;> rfl
@[simp] theorem doubleStarIdxEquivOption_apply_inl_inl (m n : ℕ) (k : Fin 1) :
    doubleStarIdxEquivOption m n (.inl (.inl k)) = .inl none := rfl
@[simp] theorem doubleStarIdxEquivOption_apply_inl_inr (m n : ℕ) (i : Fin m) :
    doubleStarIdxEquivOption m n (.inl (.inr i)) = .inl (some i) := rfl
@[simp] theorem doubleStarIdxEquivOption_apply_inr_inl (m n : ℕ) (k : Fin 1) :
    doubleStarIdxEquivOption m n (.inr (.inl k)) = .inr none := rfl
@[simp] theorem doubleStarIdxEquivOption_apply_inr_inr (m n : ℕ) (j : Fin n) :
    doubleStarIdxEquivOption m n (.inr (.inr j)) = .inr (some j) := rfl
@[simp] theorem doubleStarIdxEquivOption_symm_apply_inl_none (m n : ℕ) :
    (doubleStarIdxEquivOption m n).symm (.inl none) = .inl (.inl 0) := rfl
@[simp] theorem doubleStarIdxEquivOption_symm_apply_inl_some (m n : ℕ) (i : Fin m) :
    (doubleStarIdxEquivOption m n).symm (.inl (some i)) = .inl (.inr i) := rfl
@[simp] theorem doubleStarIdxEquivOption_symm_apply_inr_none (m n : ℕ) :
    (doubleStarIdxEquivOption m n).symm (.inr none) = .inr (.inl 0) := rfl
@[simp] theorem doubleStarIdxEquivOption_symm_apply_inr_some (m n : ℕ) (j : Fin n) :
    (doubleStarIdxEquivOption m n).symm (.inr (some j)) = .inr (.inr j) := rfl

/-- When `a, b` and all coordinates of `x, y, z, w` are nonzero, the matrix digraph of
`doubleStarMatrix a b x y z w` is isomorphic to `(SimpleGraph.doubleStar m n).toDigraph`. -/
def matrixDigraphDoubleStarIso {K : Type*} [Zero K] {m n : ℕ}
    {a b : K} {x y : Fin m → K} {z w : Fin n → K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hz : ∀ j, z j ≠ 0) (hw : ∀ j, w j ≠ 0) :
    Digraph.Iso (EvolutionAlgebra.matrixDigraph (doubleStarMatrix a b x y z w))
      (SimpleGraph.doubleStar m n).toDigraph where
  toEquiv := doubleStarIdxEquivOption m n
  map_rel_iff' {u v} := by
    rcases u with (k | i) | (k | j) <;> rcases v with (k' | i') | (k' | j') <;>
      simp [EvolutionAlgebra.matrixDigraph_adj, SimpleGraph.toDigraph_adj, ha, hb, hx, hy, hz, hw]

@[simp] theorem matrixDigraphDoubleStarIso_apply {K : Type*} [Zero K] {m n : ℕ}
    {a b : K} {x y : Fin m → K} {z w : Fin n → K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hz : ∀ j, z j ≠ 0) (hw : ∀ j, w j ≠ 0) (u : DoubleStarIdx (Fin m) (Fin n)) :
    matrixDigraphDoubleStarIso ha hb hx hy hz hw u = doubleStarIdxEquivOption m n u := rfl

@[simp] theorem matrixDigraphDoubleStarIso_symm_apply {K : Type*} [Zero K] {m n : ℕ}
    {a b : K} {x y : Fin m → K} {z w : Fin n → K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hz : ∀ j, z j ≠ 0) (hw : ∀ j, w j ≠ 0) (v : Option (Fin m) ⊕ Option (Fin n)) :
    (matrixDigraphDoubleStarIso ha hb hx hy hz hw).symm v =
      (doubleStarIdxEquivOption m n).symm v := rfl

/-- Any matrix whose digraph is isomorphic to `(SimpleGraph.doubleStar m n).toDigraph` is congruent
by an index bijection to `doubleStarMatrix a b x y z w` with nonzero parameters (and strictly
nonzero vectors when `1 ≤ m` and `1 ≤ n`). -/
theorem exists_doubleStarMatrix_of_iso_doubleStarDigraph {V K : Type*} [Zero K] {m n : ℕ}
    (A : Matrix V V K) (φ : Digraph.Iso (EvolutionAlgebra.matrixDigraph A)
      (SimpleGraph.doubleStar m n).toDigraph) :
    ∃ (e : DoubleStarIdx (Fin m) (Fin n) ≃ V) (a b : K) (x y : Fin m → K) (z w : Fin n → K),
      a ≠ 0 ∧ b ≠ 0 ∧ (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ (∀ j, z j ≠ 0) ∧ (∀ j, w j ≠ 0) ∧
      (1 ≤ m → IsStrictlyNonzero x ∧ IsStrictlyNonzero y) ∧
      (1 ≤ n → IsStrictlyNonzero z ∧ IsStrictlyNonzero w) ∧
      A.submatrix e e = doubleStarMatrix a b x y z w := by
  let e := (doubleStarIdxEquivOption m n).trans φ.symm.toEquiv
  have hadj : ∀ u v, A (e u) (e v) ≠ 0 ↔
      (SimpleGraph.doubleStar m n).Adj
        (doubleStarIdxEquivOption m n u) (doubleStarIdxEquivOption m n v) := fun u v ↦ by
    simpa [e, EvolutionAlgebra.matrixDigraph_adj, SimpleGraph.toDigraph_adj] using
      (φ.map_rel_iff (a := e u) (b := e v)).symm
  have hx : ∀ i, A (e (.inl (.inl 0))) (e (.inl (.inr i))) ≠ 0 := fun i ↦ (hadj _ _).mpr (by simp)
  have hy : ∀ i, A (e (.inl (.inr i))) (e (.inl (.inl 0))) ≠ 0 := fun i ↦ (hadj _ _).mpr (by simp)
  have hz : ∀ j, A (e (.inr (.inl 0))) (e (.inr (.inr j))) ≠ 0 := fun j ↦ (hadj _ _).mpr (by simp)
  have hw : ∀ j, A (e (.inr (.inr j))) (e (.inr (.inl 0))) ≠ 0 := fun j ↦ (hadj _ _).mpr (by simp)
  refine ⟨e, A (e (.inl (.inl 0))) (e (.inr (.inl 0))), A (e (.inr (.inl 0))) (e (.inl (.inl 0))),
    _, _, _, _, (hadj _ _).mpr (by simp), (hadj _ _).mpr (by simp), hx, hy, hz, hw,
    fun hm ↦ have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      ⟨isStrictlyNonzero_of_forall_ne_zero hx, isStrictlyNonzero_of_forall_ne_zero hy⟩,
    fun hn ↦ have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      ⟨isStrictlyNonzero_of_forall_ne_zero hz, isStrictlyNonzero_of_forall_ne_zero hw⟩, ?_⟩
  ext u v
  rcases u with (k | i) | (k | j) <;> rcases v with (k' | i') | (k' | j') <;>
    simp only [Matrix.submatrix_apply, doubleStarMatrix_apply_inl_inl,
      doubleStarMatrix_apply_inl_inr, doubleStarMatrix_apply_inr_inl,
      doubleStarMatrix_apply_inr_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      Matrix.replicateRow_apply, Matrix.replicateCol_apply, scalarMat1_apply]
  all_goals first
    | (simp only [Fin.eq_zero]; done)
    | ((try simp only [Fin.eq_zero]); rw [← not_ne_iff, hadj]; simp)

/-- On vertex type `DoubleStarIdx (Fin m) (Fin n)`, any matrix whose digraph is isomorphic to
`(SimpleGraph.doubleStar m n).toDigraph` is permutation similar to a `doubleStarMatrix`. -/
theorem exists_isPermSimilar_doubleStarMatrix_of_iso_doubleStarDigraph {K : Type*} [Semiring K]
    {m n : ℕ} (A : Matrix (DoubleStarIdx (Fin m) (Fin n)) (DoubleStarIdx (Fin m) (Fin n)) K)
    (φ : Digraph.Iso (EvolutionAlgebra.matrixDigraph A)
      (SimpleGraph.doubleStar m n).toDigraph) :
    ∃ (a b : K) (x y : Fin m → K) (z w : Fin n → K),
      a ≠ 0 ∧ b ≠ 0 ∧ (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ (∀ j, z j ≠ 0) ∧ (∀ j, w j ≠ 0) ∧
      (1 ≤ m → IsStrictlyNonzero x ∧ IsStrictlyNonzero y) ∧
      (1 ≤ n → IsStrictlyNonzero z ∧ IsStrictlyNonzero w) ∧
      IsPermSimilar A (doubleStarMatrix a b x y z w) := by
  obtain ⟨e, a, b, x, y, z, w, ha, hb, hx, hy, hz, hw, hsm, hsn, hsub⟩ :=
    exists_doubleStarMatrix_of_iso_doubleStarDigraph A φ
  exact ⟨a, b, x, y, z, w, ha, hb, hx, hy, hz, hw, hsm, hsn, isPermSimilar_of_submatrix e hsub⟩

end DoubleStar

/-! ### Section C: D-linked stars digraphs and block matrix -/

section LinkedStars

section LinkedDigraph
variable {ι : Type*} (D : Digraph ι) (ρ : ι → Type*)

/-- The `D`-linked stars digraph on `ι ⊕ Σ i : ι, ρ i`: centers `.inl i` inherit arcs from `D`,
and each center `.inl i` has bidirectional arcs to its star leaves `.inr ⟨i, r⟩`. -/
def linkedStarsDigraph : Digraph (ι ⊕ Σ i : ι, ρ i) where
  Adj
    | .inl i, .inl j => D.Adj i j | .inl i, .inr p => i = p.1
    | .inr p, .inl j => p.1 = j   | .inr _, .inr _ => False
theorem linkedStarsDigraph_def :
    linkedStarsDigraph D ρ =
      ⟨fun u v ↦ match u, v with
        | .inl i, .inl j => D.Adj i j | .inl i, .inr p => i = p.1
        | .inr p, .inl j => p.1 = j   | .inr _, .inr _ => False⟩ := rfl
@[simp, grind =] theorem linkedStarsDigraph_adj_inl_inl (i j : ι) :
    (linkedStarsDigraph D ρ).Adj (.inl i) (.inl j) ↔ D.Adj i j := Iff.rfl
@[simp, grind =] theorem linkedStarsDigraph_adj_inl_inr (i : ι) (p : Σ k : ι, ρ k) :
    (linkedStarsDigraph D ρ).Adj (.inl i) (.inr p) ↔ i = p.1 := Iff.rfl
@[simp, grind =] theorem linkedStarsDigraph_adj_inr_inl (p : Σ k : ι, ρ k) (j : ι) :
    (linkedStarsDigraph D ρ).Adj (.inr p) (.inl j) ↔ p.1 = j := Iff.rfl
@[simp, grind =] theorem linkedStarsDigraph_adj_inr_inr (p q : Σ k : ι, ρ k) :
    (linkedStarsDigraph D ρ).Adj (.inr p) (.inr q) ↔ False := Iff.rfl
end LinkedDigraph

section LinkedDiagDefs
variable {ι : Type*} {ρ : ι → Type*} {K : Type*} [Zero K] [DecidableEq ι]

/-- Block-diagonal row-vector matrix `diag(xᵢᵀ)` coupling centers to leaf vertices. -/
def linkedDiagRow (x : ∀ i : ι, ρ i → K) : Matrix ι (Σ i : ι, ρ i) K :=
  Matrix.of fun i p ↦ if i = p.1 then x p.1 p.2 else 0
theorem linkedDiagRow_def (x : ∀ i : ι, ρ i → K) :
    linkedDiagRow x = Matrix.of fun i p ↦ if i = p.1 then x p.1 p.2 else 0 := rfl
@[simp, grind =] theorem linkedDiagRow_apply (x : ∀ i : ι, ρ i → K) (i : ι) (p : Σ k : ι, ρ k) :
    linkedDiagRow x i p = if i = p.1 then x p.1 p.2 else 0 := rfl

/-- Block-diagonal column-vector matrix `diag(yᵢ)` coupling leaf vertices to centers. -/
def linkedDiagCol (y : ∀ i : ι, ρ i → K) : Matrix (Σ i : ι, ρ i) ι K :=
  Matrix.of fun p i ↦ if p.1 = i then y p.1 p.2 else 0
theorem linkedDiagCol_def (y : ∀ i : ι, ρ i → K) :
    linkedDiagCol y = Matrix.of fun p i ↦ if p.1 = i then y p.1 p.2 else 0 := rfl
@[simp, grind =] theorem linkedDiagCol_apply (y : ∀ i : ι, ρ i → K) (p : Σ k : ι, ρ k) (i : ι) :
    linkedDiagCol y p i = if p.1 = i then y p.1 p.2 else 0 := rfl

/-- Block matrix `fromBlocks A (linkedDiagRow x) (linkedDiagCol y) 0` for a `D`-linked stars
digraph with base matrix `A`. -/
def linkedStarsBlockMatrix (A : Matrix ι ι K) (x y : ∀ i : ι, ρ i → K) :
    Matrix (ι ⊕ Σ i : ι, ρ i) (ι ⊕ Σ i : ι, ρ i) K :=
  fromBlocks A (linkedDiagRow x) (linkedDiagCol y) 0
theorem linkedStarsBlockMatrix_def (A : Matrix ι ι K) (x y : ∀ i : ι, ρ i → K) :
    linkedStarsBlockMatrix A x y = fromBlocks A (linkedDiagRow x) (linkedDiagCol y) 0 := rfl
@[simp] theorem toBlocks₁₁_linkedStarsBlockMatrix (A : Matrix ι ι K) (x y : ∀ i : ι, ρ i → K) :
    (linkedStarsBlockMatrix A x y).toBlocks₁₁ = A := rfl
@[simp] theorem toBlocks₁₂_linkedStarsBlockMatrix (A : Matrix ι ι K) (x y : ∀ i : ι, ρ i → K) :
    (linkedStarsBlockMatrix A x y).toBlocks₁₂ = linkedDiagRow x := rfl
@[simp] theorem toBlocks₂₁_linkedStarsBlockMatrix (A : Matrix ι ι K) (x y : ∀ i : ι, ρ i → K) :
    (linkedStarsBlockMatrix A x y).toBlocks₂₁ = linkedDiagCol y := rfl
@[simp] theorem toBlocks₂₂_linkedStarsBlockMatrix (A : Matrix ι ι K) (x y : ∀ i : ι, ρ i → K) :
    (linkedStarsBlockMatrix A x y).toBlocks₂₂ = 0 := rfl
@[simp, grind =] theorem linkedStarsBlockMatrix_apply_inl_inl (A : Matrix ι ι K)
    (x y : ∀ i : ι, ρ i → K) (i j : ι) :
    linkedStarsBlockMatrix A x y (.inl i) (.inl j) = A i j := rfl
@[simp, grind =] theorem linkedStarsBlockMatrix_apply_inl_inr (A : Matrix ι ι K)
    (x y : ∀ i : ι, ρ i → K) (i : ι) (p : Σ k : ι, ρ k) :
    linkedStarsBlockMatrix A x y (.inl i) (.inr p) = if i = p.1 then x p.1 p.2 else 0 := rfl
@[simp, grind =] theorem linkedStarsBlockMatrix_apply_inr_inl (A : Matrix ι ι K)
    (x y : ∀ i : ι, ρ i → K) (p : Σ k : ι, ρ k) (j : ι) :
    linkedStarsBlockMatrix A x y (.inr p) (.inl j) = if p.1 = j then y p.1 p.2 else 0 := rfl
@[simp, grind =] theorem linkedStarsBlockMatrix_apply_inr_inr (A : Matrix ι ι K)
    (x y : ∀ i : ι, ρ i → K) (p q : Σ k : ι, ρ k) :
    linkedStarsBlockMatrix A x y (.inr p) (.inr q) = 0 := rfl
end LinkedDiagDefs

section LinkedDiagStar
variable {ι : Type*} {ρ : ι → Type*} {K : Type*} [AddMonoid K] [StarAddMonoid K] [DecidableEq ι]

/-- Conjugate transpose of `linkedDiagCol y` is `linkedDiagRow (fun i ↦ star (y i))`. -/
@[simp] theorem conjTranspose_linkedDiagCol (y : ∀ i : ι, ρ i → K) :
    (linkedDiagCol y)ᴴ = linkedDiagRow (fun i ↦ star (y i)) := by
  ext i p; by_cases h : p.1 = i <;> [subst h; have h' : i ≠ p.1 := fun h1 ↦ h h1.symm] <;>
    simp [Matrix.conjTranspose_apply, *]
/-- Conjugate transpose of `linkedDiagRow x` is `linkedDiagCol (fun i ↦ star (x i))`. -/
@[simp] theorem conjTranspose_linkedDiagRow (x : ∀ i : ι, ρ i → K) :
    (linkedDiagRow x)ᴴ = linkedDiagCol (fun i ↦ star (x i)) := by
  ext p i; by_cases h : i = p.1 <;> [subst h; have h' : p.1 ≠ i := fun h1 ↦ h h1.symm] <;>
    simp [Matrix.conjTranspose_apply, *]
end LinkedDiagStar

section LinkedDiagMul
variable {ι : Type*} {ρ : ι → Type*} {K : Type*} [Fintype ι] [∀ i, Fintype (ρ i)] [DecidableEq ι]

/-- Product `linkedDiagRow x * linkedDiagCol y = Matrix.diagonal fun i ↦ x i ⬝ᵥ y i`. -/
theorem linkedDiagRow_mul_linkedDiagCol [NonUnitalNonAssocSemiring K] (x y : ∀ i : ι, ρ i → K) :
    linkedDiagRow x * linkedDiagCol y = Matrix.diagonal fun i ↦ x i ⬝ᵥ y i := by
  ext i j; rw [Matrix.mul_apply, Fintype.sum_sigma]
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single i]
    · simp [dotProduct]
    · exact fun k _ hk ↦ by simp [hk]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  · rw [Matrix.diagonal_apply_ne _ hij]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hik : i = k <;> [subst hik; skip] <;> simp [*]
/-- Gram matrix `(linkedDiagCol y)ᴴ * linkedDiagCol y = Matrix.diagonal fun i ↦ star (y i) ⬝ᵥ y i`.
-/
theorem conjTranspose_linkedDiagCol_mul_linkedDiagCol [Semiring K] [StarRing K]
    (y : ∀ i : ι, ρ i → K) :
    (linkedDiagCol y)ᴴ * linkedDiagCol y = Matrix.diagonal fun i ↦ star (y i) ⬝ᵥ y i := by
  rw [conjTranspose_linkedDiagCol, linkedDiagRow_mul_linkedDiagCol]
/-- Dual Gram matrix `linkedDiagRow x * (linkedDiagRow x)ᴴ =
Matrix.diagonal fun i ↦ x i ⬝ᵥ star (x i)`. -/
theorem linkedDiagRow_mul_conjTranspose_linkedDiagRow [Semiring K] [StarRing K]
    (x : ∀ i : ι, ρ i → K) :
    linkedDiagRow x * (linkedDiagRow x)ᴴ = Matrix.diagonal fun i ↦ x i ⬝ᵥ star (x i) := by
  rw [conjTranspose_linkedDiagRow, linkedDiagRow_mul_linkedDiagCol]
/-- When `∀ i, x i ≠ 0`, `linkedDiagRow x` admits a right inverse. -/
theorem exists_right_inv_linkedDiagRow [DivisionRing K] {x : ∀ i : ι, ρ i → K}
    (hx : ∀ i, x i ≠ 0) :
    ∃ R₀ : Matrix (Σ i : ι, ρ i) ι K, linkedDiagRow x * R₀ = 1 := by
  classical
  have hex : ∀ i, ∃ r : ρ i, x i r ≠ 0 := fun i ↦ Function.ne_iff.mp (hx i)
  let r₀ : ∀ i, ρ i := fun i ↦ Classical.choose (hex i)
  refine ⟨linkedDiagCol fun i r ↦ if r = r₀ i then (x i (r₀ i))⁻¹ else 0, ?_⟩
  rw [linkedDiagRow_mul_linkedDiagCol, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  have hr₀ : x i (r₀ i) ≠ 0 := Classical.choose_spec (hex i)
  simp only [dotProduct]
  rw [Finset.sum_eq_single (r₀ i) (fun r _ hr ↦ by simp [hr])
    (fun hr ↦ (hr (Finset.mem_univ _)).elim)]
  simp [hr₀]
/-- When `∀ i, y i ≠ 0`, `linkedDiagCol y` admits a left inverse. -/
theorem exists_left_inv_linkedDiagCol [DivisionRing K] {y : ∀ i : ι, ρ i → K}
    (hy : ∀ i, y i ≠ 0) :
    ∃ L : Matrix ι (Σ i : ι, ρ i) K, L * linkedDiagCol y = 1 := by
  classical
  have hex : ∀ i, ∃ r : ρ i, y i r ≠ 0 := fun i ↦ Function.ne_iff.mp (hy i)
  let r₀ : ∀ i, ρ i := fun i ↦ Classical.choose (hex i)
  refine ⟨linkedDiagRow fun i r ↦ if r = r₀ i then (y i (r₀ i))⁻¹ else 0, ?_⟩
  rw [linkedDiagRow_mul_linkedDiagCol, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  have hr₀ : y i (r₀ i) ≠ 0 := Classical.choose_spec (hex i)
  simp only [dotProduct]
  rw [Finset.sum_eq_single (r₀ i) (fun r _ hr ↦ by simp [hr])
    (fun hr ↦ (hr (Finset.mem_univ _)).elim)]
  simp [hr₀]
/-- Over a field `K`, when `∀ i, x i ≠ 0`, `linkedDiagRow x` has full row rank `Fintype.card ι`. -/
theorem rank_linkedDiagRow [Field K] {x : ∀ i : ι, ρ i → K} (hx : ∀ i, x i ≠ 0) :
    (linkedDiagRow x).rank = Fintype.card ι := by
  refine le_antisymm (linkedDiagRow x).rank_le_card_height ?_
  obtain ⟨R₀, hR⟩ := exists_right_inv_linkedDiagRow hx
  simpa only [hR, Matrix.rank_one] using Matrix.rank_mul_le_left (linkedDiagRow x) R₀
end LinkedDiagMul

/-- Over a field `K`, when `∀ i, y i ≠ 0`, `linkedDiagCol y` has full column rank
`Fintype.card ι`. -/
theorem rank_linkedDiagCol {ι : Type*} {ρ : ι → Type*} {K : Type*}
    [Field K] [Fintype ι] [∀ i, Finite (ρ i)] [DecidableEq ι]
    {y : ∀ i : ι, ρ i → K} (hy : ∀ i, y i ≠ 0) :
    (linkedDiagCol y).rank = Fintype.card ι := by
  have : ∀ i, Fintype (ρ i) := fun i ↦ Fintype.ofFinite (ρ i)
  refine le_antisymm (linkedDiagCol y).rank_le_card_width ?_
  obtain ⟨L, hL⟩ := exists_left_inv_linkedDiagCol hy
  simpa only [hL, Matrix.rank_one] using Matrix.rank_mul_le_right L (linkedDiagCol y)

section LinkedStarsFactorsDef
variable {ι : Type*} {ρ : ι → Type*} {K : Type*} [Zero K] [One K] [DecidableEq ι]

/-- Left factor `F = fromBlocks A 1 (linkedDiagCol y) 0` in the factorization of
`linkedStarsBlockMatrix`. -/
def linkedStarsFactorL (A : Matrix ι ι K) (y : ∀ i : ι, ρ i → K) :
    Matrix (ι ⊕ Σ i : ι, ρ i) (ι ⊕ ι) K :=
  fromBlocks A 1 (linkedDiagCol y) 0
theorem linkedStarsFactorL_def (A : Matrix ι ι K) (y : ∀ i : ι, ρ i → K) :
    linkedStarsFactorL A y = fromBlocks A 1 (linkedDiagCol y) 0 := rfl
/-- Right factor `G = fromBlocks 1 0 0 (linkedDiagRow x)` in the factorization of
`linkedStarsBlockMatrix`. -/
def linkedStarsFactorR (x : ∀ i : ι, ρ i → K) : Matrix (ι ⊕ ι) (ι ⊕ Σ i : ι, ρ i) K :=
  fromBlocks 1 0 0 (linkedDiagRow x)
theorem linkedStarsFactorR_def (x : ∀ i : ι, ρ i → K) :
    linkedStarsFactorR x = fromBlocks 1 0 0 (linkedDiagRow x) := rfl
end LinkedStarsFactorsDef

/-- Factorization `linkedStarsFactorL A y * linkedStarsFactorR x = linkedStarsBlockMatrix A x y`.
-/
theorem linkedStarsFactorL_mul_linkedStarsFactorR {ι : Type*} {ρ : ι → Type*} {K : Type*}
    [Semiring K] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K) (x y : ∀ i : ι, ρ i → K) :
    linkedStarsFactorL A y * linkedStarsFactorR x = linkedStarsBlockMatrix A x y := by
  rw [linkedStarsFactorL_def, linkedStarsFactorR_def, linkedStarsBlockMatrix_def,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- Swapped product `linkedStarsFactorR x * linkedStarsFactorL A y`. -/
theorem linkedStarsFactorR_mul_linkedStarsFactorL {ι : Type*} {ρ : ι → Type*} {K : Type*}
    [Semiring K] [Fintype ι] [∀ i, Fintype (ρ i)] [DecidableEq ι]
    (A : Matrix ι ι K) (x y : ∀ i : ι, ρ i → K) :
    linkedStarsFactorR x * linkedStarsFactorL A y =
      fromBlocks A 1 (linkedDiagRow x * linkedDiagCol y) 0 := by
  rw [linkedStarsFactorR_def, linkedStarsFactorL_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- When `∀ i, y i ≠ 0`, `linkedStarsFactorL A y` admits a left inverse. -/
theorem exists_left_inv_linkedStarsFactorL {ι : Type*} {ρ : ι → Type*} {K : Type*}
    [DivisionRing K] [Fintype ι] [∀ i, Fintype (ρ i)] [DecidableEq ι]
    (A : Matrix ι ι K) {y : ∀ i : ι, ρ i → K} (hy : ∀ i, y i ≠ 0) :
    ∃ L : Matrix (ι ⊕ ι) (ι ⊕ Σ i : ι, ρ i) K, L * linkedStarsFactorL A y = 1 := by
  obtain ⟨L₀, hL₀⟩ := exists_left_inv_linkedDiagCol hy
  refine ⟨fromBlocks 0 L₀ 1 (-(A * L₀)), ?_⟩
  rw [linkedStarsFactorL_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc,
    hL₀, Matrix.mul_one, zero_add, add_zero, add_neg_cancel]

/-- Over a field `K`, when `∀ i, y i ≠ 0`, `linkedStarsFactorL A y` has full column rank
`Fintype.card (ι ⊕ ι)`. -/
theorem rank_linkedStarsFactorL {ι : Type*} {ρ : ι → Type*} {K : Type*}
    [Field K] [Fintype ι] [∀ i, Finite (ρ i)] [DecidableEq ι]
    (A : Matrix ι ι K) {y : ∀ i : ι, ρ i → K} (hy : ∀ i, y i ≠ 0) :
    (linkedStarsFactorL A y).rank = Fintype.card (ι ⊕ ι) := by
  have : ∀ i, Fintype (ρ i) := fun i ↦ Fintype.ofFinite (ρ i)
  refine le_antisymm (linkedStarsFactorL A y).rank_le_card_width ?_
  obtain ⟨L, hL⟩ := exists_left_inv_linkedStarsFactorL A hy
  simpa only [hL, Matrix.rank_one] using Matrix.rank_mul_le_right L (linkedStarsFactorL A y)

/-- When `∀ i, x i ≠ 0`, `linkedStarsFactorR x` admits a right inverse. -/
theorem exists_right_inv_linkedStarsFactorR {ι : Type*} {ρ : ι → Type*} {K : Type*}
    [DivisionRing K] [Fintype ι] [∀ i, Fintype (ρ i)] [DecidableEq ι]
    {x : ∀ i : ι, ρ i → K} (hx : ∀ i, x i ≠ 0) :
    ∃ R₀ : Matrix (ι ⊕ Σ i : ι, ρ i) (ι ⊕ ι) K, linkedStarsFactorR x * R₀ = 1 := by
  obtain ⟨R₁, hR₁⟩ := exists_right_inv_linkedDiagRow hx
  refine ⟨fromBlocks 1 0 0 R₁, ?_⟩
  rw [linkedStarsFactorR_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, hR₁, add_zero, zero_add]

/-- Over a field `K`, when `∀ i, x i ≠ 0`, `linkedStarsFactorR x` has full row rank
`Fintype.card (ι ⊕ ι)`. -/
theorem rank_linkedStarsFactorR {ι : Type*} {ρ : ι → Type*} {K : Type*}
    [Field K] [Fintype ι] [∀ i, Fintype (ρ i)] [DecidableEq ι]
    {x : ∀ i : ι, ρ i → K} (hx : ∀ i, x i ≠ 0) :
    (linkedStarsFactorR x).rank = Fintype.card (ι ⊕ ι) := by
  refine le_antisymm (linkedStarsFactorR x).rank_le_card_height ?_
  obtain ⟨R₀, hR⟩ := exists_right_inv_linkedStarsFactorR hx
  simpa only [hR, Matrix.rank_one] using Matrix.rank_mul_le_left (linkedStarsFactorR x) R₀

/-- Entrywise nonzero `x, y` identify `matrixDigraph (linkedStarsBlockMatrix A x y)` with
`linkedStarsDigraph (matrixDigraph A) ρ`. -/
theorem matrixDigraph_linkedStarsBlockMatrix_eq_of_forall_ne_zero {ι : Type*} {ρ : ι → Type*}
    {K : Type*} [Zero K] [DecidableEq ι] (A : Matrix ι ι K) {x y : ∀ i : ι, ρ i → K}
    (hx : ∀ i r, x i r ≠ 0) (hy : ∀ i r, y i r ≠ 0) :
    EvolutionAlgebra.matrixDigraph (linkedStarsBlockMatrix A x y) =
      linkedStarsDigraph (EvolutionAlgebra.matrixDigraph A) ρ := by
  ext u v
  rcases u with i | ⟨k, r⟩ <;> rcases v with j | ⟨l, s⟩
  · simp [EvolutionAlgebra.matrixDigraph_adj]
  · by_cases h : i = l <;> simp [EvolutionAlgebra.matrixDigraph_adj, h, hx l s]
  · by_cases h : k = j <;> simp [EvolutionAlgebra.matrixDigraph_adj, h, hy k r]
  · simp [EvolutionAlgebra.matrixDigraph_adj]

/-- Strictly nonzero `x i, y i` identify `matrixDigraph (linkedStarsBlockMatrix A x y)` with
`linkedStarsDigraph (matrixDigraph A) ρ`. -/
theorem matrixDigraph_linkedStarsBlockMatrix_eq {ι : Type*} {ρ : ι → Type*} {K : Type*}
    [Zero K] [DecidableEq ι] (A : Matrix ι ι K) {x y : ∀ i : ι, ρ i → K}
    (hx : ∀ i, IsStrictlyNonzero (x i)) (hy : ∀ i, IsStrictlyNonzero (y i)) :
    EvolutionAlgebra.matrixDigraph (linkedStarsBlockMatrix A x y) =
      linkedStarsDigraph (EvolutionAlgebra.matrixDigraph A) ρ :=
  matrixDigraph_linkedStarsBlockMatrix_eq_of_forall_ne_zero A
    (fun i r ↦ (hx i).apply_ne_zero r) (fun i r ↦ (hy i).apply_ne_zero r)

/-- Any matrix `M` whose digraph is isomorphic to `linkedStarsDigraph D ρ` is congruent by an index
bijection to `linkedStarsBlockMatrix A x y` with `matrixDigraph A = D` and entrywise nonzero `x, y`.
-/
theorem exists_linkedStarsBlockMatrix_of_iso_linkedStarsDigraph {V ι : Type*} {ρ : ι → Type*}
    {K : Type*} [Zero K] [DecidableEq ι] (M : Matrix V V K) (D : Digraph ι)
    (φ : Digraph.Iso (EvolutionAlgebra.matrixDigraph M) (linkedStarsDigraph D ρ)) :
    ∃ (e : (ι ⊕ Σ i : ι, ρ i) ≃ V) (A : Matrix ι ι K) (x y : ∀ i : ι, ρ i → K),
      (∀ i r, x i r ≠ 0) ∧ (∀ i r, y i r ≠ 0) ∧
      (∀ i, Nonempty (ρ i) → IsStrictlyNonzero (x i) ∧ IsStrictlyNonzero (y i)) ∧
      EvolutionAlgebra.matrixDigraph A = D ∧
      M.submatrix e e = linkedStarsBlockMatrix A x y := by
  let e := φ.symm.toEquiv
  have hadj : ∀ u v, M (e u) (e v) ≠ 0 ↔ (linkedStarsDigraph D ρ).Adj u v := fun u v ↦ by
    simpa [e, EvolutionAlgebra.matrixDigraph_adj] using (φ.map_rel_iff (a := e u) (b := e v)).symm
  have hx : ∀ i r, M (e (.inl i)) (e (.inr ⟨i, r⟩)) ≠ 0 := fun i r ↦ (hadj _ _).mpr rfl
  have hy : ∀ i r, M (e (.inr ⟨i, r⟩)) (e (.inl i)) ≠ 0 := fun i r ↦ (hadj _ _).mpr rfl
  refine ⟨e, Matrix.of fun i j ↦ M (e (.inl i)) (e (.inl j)), _, _, hx, hy, fun i _ ↦
    ⟨isStrictlyNonzero_of_forall_ne_zero (hx i), isStrictlyNonzero_of_forall_ne_zero (hy i)⟩,
    by ext i j; simpa [EvolutionAlgebra.matrixDigraph_adj] using hadj (.inl i) (.inl j), ?_⟩
  ext u v
  rcases u with i | ⟨k, r⟩ <;> rcases v with j | ⟨l, s⟩
  · rfl
  · by_cases hik : i = l
    · subst hik; simp
    · simp only [Matrix.submatrix_apply, linkedStarsBlockMatrix_apply_inl_inr, hik, ite_false]
      rw [← not_ne_iff, hadj]; simp [hik]
  · by_cases hkj : k = j
    · subst hkj; simp
    · simp only [Matrix.submatrix_apply, linkedStarsBlockMatrix_apply_inr_inl, hkj, ite_false]
      rw [← not_ne_iff, hadj]; simp [hkj]
  · simp only [Matrix.submatrix_apply, linkedStarsBlockMatrix_apply_inr_inr]
    rw [← not_ne_iff, hadj]; simp

/-- On vertex type `ι ⊕ Σ i : ι, ρ i`, any matrix whose digraph is isomorphic to
`linkedStarsDigraph D ρ` is permutation similar to `linkedStarsBlockMatrix A x y`. -/
theorem exists_isPermSimilar_linkedStarsBlockMatrix_of_iso_linkedStarsDigraph {ι : Type*}
    {ρ : ι → Type*} {K : Type*} [Semiring K] [Fintype ι] [∀ i, Fintype (ρ i)]
    [DecidableEq ι] [∀ i, DecidableEq (ρ i)]
    (M : Matrix (ι ⊕ Σ i : ι, ρ i) (ι ⊕ Σ i : ι, ρ i) K) (D : Digraph ι)
    (φ : Digraph.Iso (EvolutionAlgebra.matrixDigraph M) (linkedStarsDigraph D ρ)) :
    ∃ (A : Matrix ι ι K) (x y : ∀ i : ι, ρ i → K),
      (∀ i r, x i r ≠ 0) ∧ (∀ i r, y i r ≠ 0) ∧
      (∀ i, Nonempty (ρ i) → IsStrictlyNonzero (x i) ∧ IsStrictlyNonzero (y i)) ∧
      EvolutionAlgebra.matrixDigraph A = D ∧
      IsPermSimilar M (linkedStarsBlockMatrix A x y) := by
  obtain ⟨e, A, x, y, hx, hy, hsn, hD, hsub⟩ :=
    exists_linkedStarsBlockMatrix_of_iso_linkedStarsDigraph M D φ
  exact ⟨A, x, y, hx, hy, hsn, hD, isPermSimilar_of_submatrix e hsub⟩

/-- The double star digraph `(SimpleGraph.doubleStar m n).toDigraph` is isomorphic to the
`K₂`-linked stars digraph `linkedStarsDigraph (⊤ : SimpleGraph (Fin 2)).toDigraph
(Fin.cases (Fin m) fun _ ↦ Fin n)`. -/
def doubleStarDigraphLinkedStarsIso (m n : ℕ) :
    Digraph.Iso (SimpleGraph.doubleStar m n).toDigraph
      (linkedStarsDigraph (⊤ : SimpleGraph (Fin 2)).toDigraph
        (Fin.cases (Fin m) fun _ ↦ Fin n)) where
  toFun
    | .inl none => .inl 0 | .inl (some i) => .inr ⟨0, i⟩
    | .inr none => .inl 1 | .inr (some j) => .inr ⟨1, j⟩
  invFun
    | .inl ⟨0, _⟩ => .inl none | .inl ⟨1, _⟩ => .inr none
    | .inr ⟨⟨0, _⟩, i⟩ => .inl (some i) | .inr ⟨⟨1, _⟩, j⟩ => .inr (some j)
  left_inv x := by rcases x with (_ | i) | (_ | j) <;> rfl
  right_inv x := by rcases x with i | ⟨i, r⟩ <;> fin_cases i <;> rfl
  map_rel_iff' {u v} := by
    rcases u with (_ | i) | (_ | j) <;> rcases v with (_ | i') | (_ | j') <;>
      simp [SimpleGraph.toDigraph_adj]

@[simp] theorem doubleStarDigraphLinkedStarsIso_apply_inl_none (m n : ℕ) :
    doubleStarDigraphLinkedStarsIso m n (.inl none) = .inl 0 := rfl
@[simp] theorem doubleStarDigraphLinkedStarsIso_apply_inl_some (m n : ℕ) (i : Fin m) :
    doubleStarDigraphLinkedStarsIso m n (.inl (some i)) = .inr ⟨0, i⟩ := rfl
@[simp] theorem doubleStarDigraphLinkedStarsIso_apply_inr_none (m n : ℕ) :
    doubleStarDigraphLinkedStarsIso m n (.inr none) = .inl 1 := rfl
@[simp] theorem doubleStarDigraphLinkedStarsIso_apply_inr_some (m n : ℕ) (j : Fin n) :
    doubleStarDigraphLinkedStarsIso m n (.inr (some j)) = .inr ⟨1, j⟩ := rfl
@[simp] theorem doubleStarDigraphLinkedStarsIso_symm_apply_inl_zero (m n : ℕ) :
    (doubleStarDigraphLinkedStarsIso m n).symm (.inl 0) = .inl none := rfl
@[simp] theorem doubleStarDigraphLinkedStarsIso_symm_apply_inl_one (m n : ℕ) :
    (doubleStarDigraphLinkedStarsIso m n).symm (.inl 1) = .inr none := rfl
@[simp] theorem doubleStarDigraphLinkedStarsIso_symm_apply_inr_zero (m n : ℕ) (i : Fin m) :
    (doubleStarDigraphLinkedStarsIso m n).symm (.inr ⟨0, i⟩) = .inl (some i) := rfl
@[simp] theorem doubleStarDigraphLinkedStarsIso_symm_apply_inr_one (m n : ℕ) (j : Fin n) :
    (doubleStarDigraphLinkedStarsIso m n).symm (.inr ⟨1, j⟩) = .inr (some j) := rfl

end LinkedStars

end Papers.arxiv_2510_23529
