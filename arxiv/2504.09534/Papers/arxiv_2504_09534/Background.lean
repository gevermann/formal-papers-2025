module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily J. King, Dustin G. Mixon, "The
   impossibility of extending the Naimark complement", arXiv:2504.09534,
   https://arxiv.org/abs/2504.09534. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Switching
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Topology.Grassmannian.GapMetric
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.Matroid.Dual

import PaperLib.Combinatorics.Matroid.FrameRepresentation

/-!
# Finite Frames, Parseval Matrix Completion, Grassmannians, and Matroid Gale Duality

This module formalizes the frame-theoretic, geometric, and matroid-theoretic background under
standard Lean axioms for the Naimark complement of Parseval frames and its Gale duality properties:

1. **Finite frames, Parseval condition, and orthogonal row completion**:
   bridges between finite frames `FiniteFrame.IsFrame`, `FiniteFrame.IsTight`, and
   `FiniteFrame.IsParseval` in `EuclideanSpace ℝ (Fin d)` and column matrices
   `F : Matrix (Fin d) (Fin n) ℝ`; block-row orthogonal matrix completion `stackRows hd F G` and
   row Naimark complements `IsRowNaimarkComplement hd F G`.
2. **Stiefel orbits, Grassmannian quotients, and the Gram-matrix Naimark involution**:
   the Stiefel locus `stiefelMatrix d n` of `d × n` real matrices with orthonormal rows, its
   `O(d)`-orbit quotient `stiefelOrbitQuotient d n` and homeomorphisms to
   `TauCeti.finiteGrassmannian ℝ d n` and the rank-`d` orthogonal projection locus
   `orthProjRankSet ℝ n d`, the nontrivial proper orthogonal projection locus `orthProjSetK 𝕜 n`
   (`orthProjSet n` over `ℝ`), and the continuous Naimark involution `naimarkMapK 𝕜 n`.
3. **Column vector matroids, Gale duality, and orthogonal kernel projections**:
   the column matroid `colMatroid A`, basis axioms and Gale dual base complementation, the
   orthogonal projection `kerProj A` onto `ker A`, the Gale duality identity
   `colMatroid (kerProj A) = (colMatroid A)✶`, kernel invariance
   `colMatroid (Fᴴ * F) = colMatroid F`, and `colMatroid (naimarkMapK 𝕜 n P).1 = (colMatroid P.1)✶`.

## Main declarations

* `Papers.arxiv_2504_09534.norm_transpose_mulVec_sq_eq_sum_inner_sq`,
  `Papers.arxiv_2504_09534.isParseval_frameCol_iff_mul_transpose_eq_one`,
  `Papers.arxiv_2504_09534.isFrame_frameCol_iff_rank_eq`: column-matrix characterizations of
  finite and Parseval frames.
* `Papers.arxiv_2504_09534.stackRows`, `Papers.arxiv_2504_09534.IsRowNaimarkComplement`,
  `Papers.arxiv_2504_09534.isRowNaimarkComplement_iff_blocks`,
  `Papers.arxiv_2504_09534.isRowNaimarkComplement_iff_gram`,
  `Papers.arxiv_2504_09534.exists_isRowNaimarkComplement`: orthogonal matrix completion and row
  Naimark complements.
* `Papers.arxiv_2504_09534.stiefelMatrix`, `Papers.arxiv_2504_09534.stiefelOrbitQuotient`,
  `Papers.arxiv_2504_09534.orthProjRankSet`, `Papers.arxiv_2504_09534.orthProjSetK`,
  `Papers.arxiv_2504_09534.orthProjSet`, `Papers.arxiv_2504_09534.naimarkMapK`,
  `Papers.arxiv_2504_09534.naimarkMap`, `Papers.arxiv_2504_09534.naimarkMapHomeomorph`:
  Stiefel orbits, Grassmannian and Gram-matrix projector models, and the Naimark involution.
* `Papers.arxiv_2504_09534.colMatroid`, `Papers.arxiv_2504_09534.kerProj`,
  `Papers.arxiv_2504_09534.colMatroid_kerProj_eq_dual`,
  `Papers.arxiv_2504_09534.galeDual_eq_colMatroid_kerProj`,
  `Papers.arxiv_2504_09534.colMatroid_conjTranspose_mul_self`,
  `Papers.arxiv_2504_09534.colMatroid_naimarkMapK`: column matroids, orthogonal kernel projection,
  and Gale duality of Naimark complements.

## Source correspondence

From `NaimarkRev1.tex`:
* Section 1 (Introduction, lines 54–88, including Equation `\ref{eq.completion}`):
  `norm_transpose_mulVec_sq_eq_sum_inner_sq`, `isParseval_frameCol_iff_mul_transpose_eq_one`,
  `isFrame_frameCol_iff_rank_eq`, `stackRows`, `IsRowNaimarkComplement`,
  `isRowNaimarkComplement_iff_blocks`, `isRowNaimarkComplement_iff_gram`,
  `exists_isRowNaimarkComplement`.
* Section 2 (Background, lines 99–120):
  `stiefelMatrix`, `setOf_isRowNaimarkComplement_eq_orbit`,
  `isRowNaimarkComplement_orthogonal_mul_iff`, `stiefelOrbitHomeomorphGrassmannian`,
  `orthProjRankSet`, `orthProjRankSet_eq_gram_stiefelMatrix`, `stiefelOrbitNaimarkHomeomorph`,
  `orthProjSetK`, `orthProjSet`, `orthProjSetK_eq_biUnion`, `naimarkMapK`, `naimarkMap`,
  `naimarkMapHomeomorph`.
* Section 2 (Background, lines 123–152, including Proposition 1 `\label{prop:matroid}`):
  `colMatroid`, `colMatroid_bases_nonempty`, `colMatroid_isBase_exchange`,
  `setOf_galeDual_isBase_eq`, `colMatroid_dual_dual`, `kerProj`, `colMatroid_kerProj_eq_dual`,
  `galeDual_eq_colMatroid_kerProj`, `colMatroid_conjTranspose_mul_self`,
  `colMatroid_transpose_mul_self`, `colMatroid_naimarkMapK`, `colMatroid_naimarkMap`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Module Set Submodule Topology
open scoped InnerProductSpace ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2504_09534

/-! ### 1. Finite Frames, Parseval Condition, and Matrix Columns -/

section FramesAndColumns

/-- Over an `RCLike` scalar field `𝕜`, the squared Euclidean norm of `Fᴴ *ᵥ x` equals the sum of
squared inner-product norms `∑ i, ‖⟪Matrix.frameCol F i, x⟫_𝕜‖ ^ 2`. -/
theorem norm_conjTranspose_mulVec_sq_eq_sum_norm_inner_sq {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ}
    (F : Matrix (Fin d) (Fin n) 𝕜) (x : EuclideanSpace 𝕜 (Fin d)) :
    ‖(WithLp.toLp 2 (Fᴴ *ᵥ x.ofLp) : EuclideanSpace 𝕜 (Fin n))‖ ^ 2 =
      ∑ i : Fin n, ‖⟪Matrix.frameCol F i, x⟫_𝕜‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hentry : (Fᴴ *ᵥ x.ofLp) i = ⟪Matrix.frameCol F i, x⟫_𝕜 := by
    simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  rw [WithLp.ofLp_toLp, hentry]

/-- For `F : Matrix (Fin d) (Fin n) ℝ` and `x : EuclideanSpace ℝ (Fin d)`, the squared Euclidean
norm of `Fᵀ *ᵥ x` equals `∑ i, ⟪x, Matrix.frameCol F i⟫_ℝ ^ 2`. -/
theorem norm_transpose_mulVec_sq_eq_sum_inner_sq {d n : ℕ} (F : Matrix (Fin d) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 (Fᵀ *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      ∑ i : Fin n, ⟪x, Matrix.frameCol F i⟫_ℝ ^ 2 := by
  have h := norm_conjTranspose_mulVec_sq_eq_sum_norm_inner_sq F x
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [real_inner_comm, Real.norm_eq_abs, sq_abs]

/-- The columns of `F : Matrix (Fin d) (Fin n) 𝕜` form an `a`-tight frame if and only if `0 < a`
and `F * Fᴴ = (a : 𝕜) • 1`. -/
theorem isTight_frameCol_iff_mul_conjTranspose_eq_smul_one {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ}
    {a : ℝ} {F : Matrix (Fin d) (Fin n) 𝕜} :
    FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F) ↔
      0 < a ∧ F * Fᴴ = (a : 𝕜) • (1 : Matrix (Fin d) (Fin d) 𝕜) := by
  rw [FiniteFrame.isTight_iff_isTightFrame, Matrix.isTightFrame_frameCol_iff_isTightFrameMatrix,
    Matrix.isTightFrameMatrix_iff]

/-- The columns of `F : Matrix (Fin d) (Fin n) ℝ` form an `a`-tight frame if and only if `0 < a`
and `F * Fᵀ = a • 1`. -/
theorem isTight_frameCol_iff_mul_transpose_eq_smul_one {d n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) ℝ} :
    FiniteFrame.IsTight ℝ a (Matrix.frameCol F) ↔
      0 < a ∧ F * Fᵀ = a • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    isTight_frameCol_iff_mul_conjTranspose_eq_smul_one (𝕜 := ℝ) (a := a) (F := F)

/-- The columns of `F : Matrix (Fin d) (Fin n) 𝕜` form a Parseval frame if and only if
`F * Fᴴ = 1`. -/
theorem isParseval_frameCol_iff_mul_conjTranspose_eq_one {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ}
    {F : Matrix (Fin d) (Fin n) 𝕜} :
    FiniteFrame.IsParseval 𝕜 (Matrix.frameCol F) ↔ F * Fᴴ = 1 := by
  rw [FiniteFrame.isParseval_iff_isTight_one, isTight_frameCol_iff_mul_conjTranspose_eq_smul_one,
    RCLike.ofReal_one, one_smul, and_iff_right zero_lt_one]

/-- The columns of `F : Matrix (Fin d) (Fin n) ℝ` form a Parseval frame in
`EuclideanSpace ℝ (Fin d)` if and only if `F * Fᵀ = 1`. -/
theorem isParseval_frameCol_iff_mul_transpose_eq_one {d n : ℕ} {F : Matrix (Fin d) (Fin n) ℝ} :
    FiniteFrame.IsParseval ℝ (Matrix.frameCol F) ↔ F * Fᵀ = 1 := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    isParseval_frameCol_iff_mul_conjTranspose_eq_one (𝕜 := ℝ) (F := F)

/-- The columns of `F : Matrix (Fin d) (Fin n) ℝ` form a Parseval frame if and only if `Fᵀ` is an
isometry `‖Fᵀ x‖ ^ 2 = ‖x‖ ^ 2` for every `x : EuclideanSpace ℝ (Fin d)`. -/
theorem isParseval_frameCol_iff_forall_norm_transpose_mulVec {d n : ℕ}
    {F : Matrix (Fin d) (Fin n) ℝ} :
    FiniteFrame.IsParseval ℝ (Matrix.frameCol F) ↔
      ∀ x : EuclideanSpace ℝ (Fin d),
        ‖(WithLp.toLp 2 (Fᵀ *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [FiniteFrame.isParseval_iff]
  refine forall_congr' fun x ↦ ?_
  rw [norm_transpose_mulVec_sq_eq_sum_inner_sq]
  exact Eq.congr (Finset.sum_congr rfl fun i _ ↦ by
    rw [real_inner_comm, Real.norm_eq_abs, sq_abs]) rfl

private lemma mul_transpose_eq_one_iff_orthonormal_rows {d n : ℕ} {F : Matrix (Fin d) (Fin n) ℝ} :
    F * Fᵀ = 1 ↔
      Orthonormal ℝ (fun i : Fin d ↦ (WithLp.toLp 2 (F i) : EuclideanSpace ℝ (Fin n))) := by
  rw [orthonormal_iff_ite, ← Matrix.ext_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  have hinner : ⟪(WithLp.toLp 2 (F i) : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 (F j)⟫_ℝ =
      (F * Fᵀ) i j := by simp [PiLp.inner_apply, Matrix.mul_apply, mul_comm]
  rw [hinner, Matrix.one_apply]

/-- The columns of `F : Matrix (Fin d) (Fin n) ℝ` form a Parseval frame if and only if the rows of
`F` are orthonormal in `EuclideanSpace ℝ (Fin n)`. -/
theorem isParseval_frameCol_iff_orthonormal_rows {d n : ℕ} {F : Matrix (Fin d) (Fin n) ℝ} :
    FiniteFrame.IsParseval ℝ (Matrix.frameCol F) ↔
      Orthonormal ℝ (fun i : Fin d ↦ (WithLp.toLp 2 (F i) : EuclideanSpace ℝ (Fin n))) :=
  isParseval_frameCol_iff_mul_transpose_eq_one.trans mul_transpose_eq_one_iff_orthonormal_rows

/-- Over an `RCLike` scalar field `𝕜`, the columns of `F : Matrix (Fin d) (Fin n) 𝕜` form a frame
in `EuclideanSpace 𝕜 (Fin d)` if and only if `F.rank = d`. -/
theorem isFrame_frameCol_iff_rank_eq_of_rclike {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ}
    {F : Matrix (Fin d) (Fin n) 𝕜} :
    FiniteFrame.IsFrame 𝕜 (Matrix.frameCol F) ↔ F.rank = d := by
  rw [FiniteFrame.isFrame_iff_span_range_eq_top, Matrix.rank_eq_finrank_span_cols]
  let e := (WithLp.linearEquiv 2 𝕜 (Fin d → 𝕜)).symm
  have hmap : Submodule.span 𝕜 (Set.range (Matrix.frameCol F)) =
      (Submodule.span 𝕜 (Set.range F.col)).map e.toLinearMap := by
    rw [LinearMap.map_span, ← Set.range_comp]; rfl
  have hfinrank : finrank 𝕜 ↥(Submodule.span 𝕜 (Set.range (Matrix.frameCol F))) =
      finrank 𝕜 ↥(Submodule.span 𝕜 (Set.range F.col)) := hmap ▸ e.finrank_map_eq _
  have htop : finrank 𝕜 (EuclideanSpace 𝕜 (Fin d)) = d := finrank_euclideanSpace_fin
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.eq_top_of_finrank_eq (hfinrank.trans (h.trans htop.symm))⟩
  rw [← hfinrank, h, finrank_top, htop]

/-- The columns of `F : Matrix (Fin d) (Fin n) ℝ` form a frame in `EuclideanSpace ℝ (Fin d)` if and
only if `F.rank = d`. -/
theorem isFrame_frameCol_iff_rank_eq {d n : ℕ} {F : Matrix (Fin d) (Fin n) ℝ} :
    FiniteFrame.IsFrame ℝ (Matrix.frameCol F) ↔ F.rank = d :=
  isFrame_frameCol_iff_rank_eq_of_rclike

/-- If the `n` columns of `F : Matrix (Fin d) (Fin n) 𝕜` form a frame in `EuclideanSpace 𝕜 (Fin d)`,
then `d ≤ n`. -/
theorem le_of_isFrame_frameCol {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {F : Matrix (Fin d) (Fin n) 𝕜}
    (hF : FiniteFrame.IsFrame 𝕜 (Matrix.frameCol F)) : d ≤ n :=
  (isFrame_frameCol_iff_rank_eq_of_rclike.mp hF) ▸ F.rank_le_width

end FramesAndColumns

/-! ### 2. Orthogonal Matrix Completion and Row Naimark Complements -/

section OrthogonalCompletion

/-- Row-stacking completion augmenting `F : Matrix (Fin d) (Fin n) R` with
`G : Matrix (Fin (n - d)) (Fin n) R` for `d ≤ n` to form an `n × n` matrix `[F; G]`. -/
def stackRows {R : Type*} {d n : ℕ} (hd : d ≤ n) (F : Matrix (Fin d) (Fin n) R)
    (G : Matrix (Fin (n - d)) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (Matrix.of (Sum.elim F G)).submatrix
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))).symm id
/-- Definitional formula for `stackRows`. -/
theorem stackRows_def {R : Type*} {d n : ℕ} (hd : d ≤ n) (F : Matrix (Fin d) (Fin n) R)
    (G : Matrix (Fin (n - d)) (Fin n) R) :
    stackRows hd F G = (Matrix.of (Sum.elim F G)).submatrix
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))).symm id := by rfl

private lemma splitEquiv_inl {d n : ℕ} (hd : d ≤ n) (i : Fin d) :
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))) (Sum.inl i) = Fin.castLE hd i := by
  ext; simp
private lemma splitEquiv_inr {d n : ℕ} (hd : d ≤ n) (k : Fin (n - d)) :
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))) (Sum.inr k) =
      Fin.cast (Nat.add_sub_of_le hd) (Fin.natAdd d k) := by
  ext; simp

/-- Evaluating `stackRows hd F G` on a top-block row index `Fin.castLE hd i` recovers `F i j`. -/
@[simp, grind =] theorem stackRows_apply_castLE {R : Type*} {d n : ℕ} (hd : d ≤ n)
    (F : Matrix (Fin d) (Fin n) R) (G : Matrix (Fin (n - d)) (Fin n) R) (i : Fin d) (j : Fin n) :
    stackRows hd F G (Fin.castLE hd i) j = F i j := by
  rw [← splitEquiv_inl hd i, stackRows_def, Matrix.submatrix_apply, Equiv.symm_apply_apply]; rfl
/-- Evaluating `stackRows hd F G` on a bottom-block row index recovers `G k j`. -/
@[simp, grind =] theorem stackRows_apply_natAdd {R : Type*} {d n : ℕ} (hd : d ≤ n)
    (F : Matrix (Fin d) (Fin n) R) (G : Matrix (Fin (n - d)) (Fin n) R)
    (k : Fin (n - d)) (j : Fin n) :
    stackRows hd F G (Fin.cast (Nat.add_sub_of_le hd) (Fin.natAdd d k)) j = G k j := by
  rw [← splitEquiv_inr hd k, stackRows_def, Matrix.submatrix_apply, Equiv.symm_apply_apply]; rfl

/-- Column-Gram additive decomposition `(stackRows hd F G)ᵀ * stackRows hd F G = Fᵀ * F + Gᵀ * G`.
-/
theorem transpose_stackRows_mul_self {R : Type*} [CommSemiring R] {d n : ℕ} (hd : d ≤ n)
    (F : Matrix (Fin d) (Fin n) R) (G : Matrix (Fin (n - d)) (Fin n) R) :
    (stackRows hd F G)ᵀ * stackRows hd F G = Fᵀ * F + Gᵀ * G := by
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply]
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [splitEquiv_inl hd i, stackRows_apply_castLE hd F G i j₁,
      stackRows_apply_castLE hd F G i j₂]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [splitEquiv_inr hd k, stackRows_apply_natAdd hd F G k j₁,
      stackRows_apply_natAdd hd F G k j₂]

/-- `G : Matrix (Fin (n - d)) (Fin n) ℝ` is a row-completion Naimark complement of
`F : Matrix (Fin d) (Fin n) ℝ` (for `d ≤ n`) if the stacked matrix `stackRows hd F G` is
orthogonal. -/
def IsRowNaimarkComplement {d n : ℕ} (hd : d ≤ n) (F : Matrix (Fin d) (Fin n) ℝ)
    (G : Matrix (Fin (n - d)) (Fin n) ℝ) : Prop :=
  stackRows hd F G ∈ Matrix.orthogonalGroup (Fin n) ℝ
/-- Definitional equation for `IsRowNaimarkComplement`. -/
theorem isRowNaimarkComplement_def {d n : ℕ} (hd : d ≤ n) (F : Matrix (Fin d) (Fin n) ℝ)
    (G : Matrix (Fin (n - d)) (Fin n) ℝ) :
    IsRowNaimarkComplement hd F G = (stackRows hd F G ∈ Matrix.orthogonalGroup (Fin n) ℝ) := by
  rfl
/-- Unfolding equivalence for `IsRowNaimarkComplement`. -/
@[simp, grind =] theorem isRowNaimarkComplement_iff {d n : ℕ} {hd : d ≤ n}
    {F : Matrix (Fin d) (Fin n) ℝ} {G : Matrix (Fin (n - d)) (Fin n) ℝ} :
    IsRowNaimarkComplement hd F G ↔ stackRows hd F G ∈ Matrix.orthogonalGroup (Fin n) ℝ := by rfl

/-- Row-block characterization of `IsRowNaimarkComplement`: `F` and `G` have orthonormal rows and
mutually orthogonal row spaces (`F * Fᵀ = 1 ∧ G * Gᵀ = 1 ∧ F * Gᵀ = 0`). -/
theorem isRowNaimarkComplement_iff_blocks {d n : ℕ} {hd : d ≤ n} {F : Matrix (Fin d) (Fin n) ℝ}
    {G : Matrix (Fin (n - d)) (Fin n) ℝ} :
    IsRowNaimarkComplement hd F G ↔ F * Fᵀ = 1 ∧ G * Gᵀ = 1 ∧ F * Gᵀ = 0 := by
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))
  rw [isRowNaimarkComplement_iff, Matrix.mem_orthogonalGroup_iff, ← Matrix.ext_iff]
  have hiff : (∀ i j : Fin n, (stackRows hd F G * (stackRows hd F G)ᵀ) i j =
        (1 : Matrix (Fin n) (Fin n) ℝ) i j) ↔
      ∀ s₁ s₂ : Fin d ⊕ Fin (n - d),
        (stackRows hd F G * (stackRows hd F G)ᵀ) (e s₁) (e s₂) =
          (1 : Matrix (Fin n) (Fin n) ℝ) (e s₁) (e s₂) :=
    ⟨fun h s₁ s₂ ↦ h (e s₁) (e s₂), fun h i j ↦ by
      have hij := h (e.symm i) (e.symm j)
      rwa [e.apply_symm_apply, e.apply_symm_apply] at hij⟩
  rw [hiff]
  have h_ii (i₁ i₂ : Fin d) :
      ((stackRows hd F G * (stackRows hd F G)ᵀ) (e (Sum.inl i₁)) (e (Sum.inl i₂)) =
        (1 : Matrix (Fin n) (Fin n) ℝ) (e (Sum.inl i₁)) (e (Sum.inl i₂))) ↔
        (F * Fᵀ) i₁ i₂ = (1 : Matrix (Fin d) (Fin d) ℝ) i₁ i₂ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, e.injective.eq_iff,
      Sum.inl.injEq]
    have hsum : ∑ j, stackRows hd F G (e (Sum.inl i₁)) j * stackRows hd F G (e (Sum.inl i₂)) j =
        ∑ j, F i₁ j * F i₂ j := Finset.sum_congr rfl fun j _ ↦ by
      rw [splitEquiv_inl hd i₁, splitEquiv_inl hd i₂, stackRows_apply_castLE hd F G i₁ j,
        stackRows_apply_castLE hd F G i₂ j]
    rw [hsum]
  have h_kk (k₁ k₂ : Fin (n - d)) :
      ((stackRows hd F G * (stackRows hd F G)ᵀ) (e (Sum.inr k₁)) (e (Sum.inr k₂)) =
        (1 : Matrix (Fin n) (Fin n) ℝ) (e (Sum.inr k₁)) (e (Sum.inr k₂))) ↔
        (G * Gᵀ) k₁ k₂ = (1 : Matrix (Fin (n - d)) (Fin (n - d)) ℝ) k₁ k₂ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, e.injective.eq_iff,
      Sum.inr.injEq]
    have hsum : ∑ j, stackRows hd F G (e (Sum.inr k₁)) j * stackRows hd F G (e (Sum.inr k₂)) j =
        ∑ j, G k₁ j * G k₂ j := Finset.sum_congr rfl fun j _ ↦ by
      rw [splitEquiv_inr hd k₁, splitEquiv_inr hd k₂, stackRows_apply_natAdd hd F G k₁ j,
        stackRows_apply_natAdd hd F G k₂ j]
    rw [hsum]
  have h_ik (i₁ : Fin d) (k₂ : Fin (n - d)) :
      ((stackRows hd F G * (stackRows hd F G)ᵀ) (e (Sum.inl i₁)) (e (Sum.inr k₂)) =
        (1 : Matrix (Fin n) (Fin n) ℝ) (e (Sum.inl i₁)) (e (Sum.inr k₂))) ↔
        (F * Gᵀ) i₁ k₂ = 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, e.injective.eq_iff,
      reduceCtorEq, ↓reduceIte]
    have hsum : ∑ j, stackRows hd F G (e (Sum.inl i₁)) j * stackRows hd F G (e (Sum.inr k₂)) j =
        ∑ j, F i₁ j * G k₂ j := Finset.sum_congr rfl fun j _ ↦ by
      rw [splitEquiv_inl hd i₁, splitEquiv_inr hd k₂, stackRows_apply_castLE hd F G i₁ j,
        stackRows_apply_natAdd hd F G k₂ j]
    rw [hsum]
  have h_ki (k₁ : Fin (n - d)) (i₂ : Fin d) :
      ((stackRows hd F G * (stackRows hd F G)ᵀ) (e (Sum.inr k₁)) (e (Sum.inl i₂)) =
        (1 : Matrix (Fin n) (Fin n) ℝ) (e (Sum.inr k₁)) (e (Sum.inl i₂))) ↔
        (G * Fᵀ) k₁ i₂ = 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, e.injective.eq_iff,
      reduceCtorEq, ↓reduceIte]
    have hsum : ∑ j, stackRows hd F G (e (Sum.inr k₁)) j * stackRows hd F G (e (Sum.inl i₂)) j =
        ∑ j, G k₁ j * F i₂ j := Finset.sum_congr rfl fun j _ ↦ by
      rw [splitEquiv_inr hd k₁, splitEquiv_inl hd i₂, stackRows_apply_natAdd hd F G k₁ j,
        stackRows_apply_castLE hd F G i₂ j]
    rw [hsum]
  refine ⟨fun h ↦ ⟨Matrix.ext fun i₁ i₂ ↦ (h_ii i₁ i₂).mp (h _ _),
      Matrix.ext fun k₁ k₂ ↦ (h_kk k₁ k₂).mp (h _ _),
      Matrix.ext fun i₁ k₂ ↦ (h_ik i₁ k₂).mp (h _ _)⟩,
    fun ⟨hF, hG, hFG⟩ s₁ s₂ ↦ ?_⟩
  rcases s₁ with i₁ | k₁ <;> rcases s₂ with i₂ | k₂
  · exact (h_ii i₁ i₂).mpr (congrFun (congrFun hF i₁) i₂)
  · exact (h_ik i₁ k₂).mpr (by rw [hFG]; rfl)
  · have hGF : G * Fᵀ = 0 := by
      calc G * Fᵀ = (F * Gᵀ)ᵀ := by simp [Matrix.transpose_mul]
        _ = 0 := by rw [hFG, Matrix.transpose_zero]
    exact (h_ki k₁ i₂).mpr (by rw [hGF]; rfl)
  · exact (h_kk k₁ k₂).mpr (congrFun (congrFun hG k₁) k₂)

/-- Column-Gram sum characterization: `IsRowNaimarkComplement hd F G` holds if and only if
`Fᵀ * F + Gᵀ * G = 1`. -/
theorem isRowNaimarkComplement_iff_transpose_mul_add {d n : ℕ} {hd : d ≤ n}
    {F : Matrix (Fin d) (Fin n) ℝ} {G : Matrix (Fin (n - d)) (Fin n) ℝ} :
    IsRowNaimarkComplement hd F G ↔ Fᵀ * F + Gᵀ * G = 1 := by
  rw [isRowNaimarkComplement_iff, Matrix.mem_orthogonalGroup_iff', transpose_stackRows_mul_self]

/-- Gram-matrix characterization: `IsRowNaimarkComplement hd F G` holds if and only if
`F * Fᵀ = 1`, `G * Gᵀ = 1`, and `Matrix.IsNaimarkComplement F G 1` (`Gᵀ * G = 1 - Fᵀ * F`). -/
theorem isRowNaimarkComplement_iff_gram {d n : ℕ} {hd : d ≤ n} {F : Matrix (Fin d) (Fin n) ℝ}
    {G : Matrix (Fin (n - d)) (Fin n) ℝ} :
    IsRowNaimarkComplement hd F G ↔
      F * Fᵀ = 1 ∧ G * Gᵀ = 1 ∧ Matrix.IsNaimarkComplement F G 1 := by
  have hN : Matrix.IsNaimarkComplement F G 1 ↔ Fᵀ * F + Gᵀ * G = 1 := by
    rw [Matrix.isNaimarkComplement_iff, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_one, one_smul,
      eq_sub_iff_add_eq', add_comm]
  rw [hN]
  refine ⟨fun h ↦ ?_, fun ⟨_, _, hsum⟩ ↦ isRowNaimarkComplement_iff_transpose_mul_add.mpr hsum⟩
  have hblk := isRowNaimarkComplement_iff_blocks.mp h
  exact ⟨hblk.1, hblk.2.1, isRowNaimarkComplement_iff_transpose_mul_add.mp h⟩

/-- If `IsRowNaimarkComplement hd F G`, the columns of `stackRows hd F G` form an orthonormal
family in `EuclideanSpace ℝ (Fin n)`. -/
theorem IsRowNaimarkComplement.orthonormal_frameCol {d n : ℕ} {hd : d ≤ n}
    {F : Matrix (Fin d) (Fin n) ℝ} {G : Matrix (Fin (n - d)) (Fin n) ℝ}
    (h : IsRowNaimarkComplement hd F G) :
    Orthonormal ℝ (Matrix.frameCol (stackRows hd F G)) := by
  have hcol : (stackRows hd F G)ᵀ * stackRows hd F G = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp h
  rw [orthonormal_iff_ite]; intro j k
  have hinner := Matrix.inner_frameCol_eq_conjTranspose_mul (stackRows hd F G) j k
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hcol, Matrix.one_apply] at hinner

/-- Continuous linear orthogonal projection of `EuclideanSpace ℝ (Fin n)` onto its first `d`
coordinates (`d ≤ n`). -/
def projFirstCoords {d n : ℕ} (hd : d ≤ n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ x (Fin.castLE hd i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
/-- Coordinate formula for `projFirstCoords hd`. -/
@[simp, grind =] theorem projFirstCoords_apply {d n : ℕ} (hd : d ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin d) :
    projFirstCoords hd x i = x (Fin.castLE hd i) := by rfl
/-- Restricting the `j`-th column of `stackRows hd F G` to coordinate `Fin.castLE hd i` recovers
the `j`-th column of `F` at `i`. -/
@[grind =] theorem frameCol_stackRows_castLE {R : Type*} {d n : ℕ} (hd : d ≤ n)
    (F : Matrix (Fin d) (Fin n) R) (G : Matrix (Fin (n - d)) (Fin n) R) (j : Fin n) (i : Fin d) :
    Matrix.frameCol (stackRows hd F G) j (Fin.castLE hd i) = Matrix.frameCol F j i :=
  stackRows_apply_castLE hd F G i j
/-- Projecting the `j`-th column of `stackRows hd F G` onto the first `d` coordinates recovers
`Matrix.frameCol F j`. -/
@[simp, grind =] theorem projFirstCoords_frameCol_stackRows {d n : ℕ} (hd : d ≤ n)
    (F : Matrix (Fin d) (Fin n) ℝ) (G : Matrix (Fin (n - d)) (Fin n) ℝ) (j : Fin n) :
    projFirstCoords hd (Matrix.frameCol (stackRows hd F G) j) = Matrix.frameCol F j := by
  ext i; simp

/-- If `IsRowNaimarkComplement hd F G`, the columns of `F` form a Parseval frame in
`EuclideanSpace ℝ (Fin d)`. -/
theorem IsRowNaimarkComplement.isParseval_frameCol_left {d n : ℕ} {hd : d ≤ n}
    {F : Matrix (Fin d) (Fin n) ℝ} {G : Matrix (Fin (n - d)) (Fin n) ℝ}
    (h : IsRowNaimarkComplement hd F G) : FiniteFrame.IsParseval ℝ (Matrix.frameCol F) :=
  isParseval_frameCol_iff_mul_transpose_eq_one.mpr (isRowNaimarkComplement_iff_blocks.mp h).1
/-- If `IsRowNaimarkComplement hd F G`, the columns of `G` form a Parseval frame in
`EuclideanSpace ℝ (Fin (n - d))`. -/
theorem IsRowNaimarkComplement.isParseval_frameCol_right {d n : ℕ} {hd : d ≤ n}
    {F : Matrix (Fin d) (Fin n) ℝ} {G : Matrix (Fin (n - d)) (Fin n) ℝ}
    (h : IsRowNaimarkComplement hd F G) : FiniteFrame.IsParseval ℝ (Matrix.frameCol G) :=
  isParseval_frameCol_iff_mul_transpose_eq_one.mpr (isRowNaimarkComplement_iff_blocks.mp h).2.1

/-- Every `d × n` real Parseval frame matrix `F` (`F * Fᵀ = 1` with `d ≤ n`) can be augmented by a
row Naimark complement `G : Matrix (Fin (n - d)) (Fin n) ℝ` to an `n × n` orthogonal matrix. -/
theorem exists_isRowNaimarkComplement {d n : ℕ} (hd : d ≤ n) {F : Matrix (Fin d) (Fin n) ℝ}
    (hF : F * Fᵀ = 1) :
    ∃ G : Matrix (Fin (n - d)) (Fin n) ℝ, IsRowNaimarkComplement hd F G := by
  let f : TauCeti.finiteOrthonormalFrame ℝ d n :=
    ⟨F, mul_transpose_eq_one_iff_orthonormal_rows.mp hF⟩
  obtain ⟨U, hU⟩ := TauCeti.finiteOrthonormalFrame.unitaryMap_standard_surjective hd f
  let G : Matrix (Fin (n - d)) (Fin n) ℝ :=
    fun k j ↦ U.1 j (Fin.cast (Nat.add_sub_of_le hd) (Fin.natAdd d k))
  refine ⟨G, ?_⟩
  have htop : ∀ (i : Fin d) (j : Fin n), U.1 j (Fin.castLE hd i) = F i j := fun i j ↦ by
    simpa [TauCeti.finiteOrthonormalFrame.coe_unitaryMap,
      TauCeti.finiteOrthonormalFrame.coe_standard, Matrix.mulVec_single_one] using
      congrFun (congrFun (congrArg Subtype.val hU) i) j
  have hstack : stackRows hd F G = U.1ᵀ := by
    let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))
    ext r j; obtain ⟨s, rfl⟩ := e.surjective r; rcases s with i | k
    · rw [splitEquiv_inl hd, stackRows_apply_castLE, Matrix.transpose_apply, htop]
    · rw [splitEquiv_inr hd, stackRows_apply_natAdd, Matrix.transpose_apply]
  rw [isRowNaimarkComplement_iff, hstack, Matrix.mem_orthogonalGroup_iff,
    Matrix.transpose_transpose]
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff'.mp U.2

end OrthogonalCompletion

/-! ### 3. Stiefel Orbits, Grassmannians, Orthogonal Projections, and the Naimark Map -/

section StiefelAndGrassmannian

/-- The Stiefel manifold `St(d, n)` of `d × n` real Parseval frame matrices `{F | F * Fᵀ = 1}`. -/
def stiefelMatrix (d n : ℕ) : Set (Matrix (Fin d) (Fin n) ℝ) := {F | F * Fᵀ = 1}
/-- Definitional equation for `stiefelMatrix`. -/
theorem stiefelMatrix_def (d n : ℕ) :
    stiefelMatrix d n = {F : Matrix (Fin d) (Fin n) ℝ | F * Fᵀ = 1} := by rfl
/-- Membership in `stiefelMatrix d n` is `F * Fᵀ = 1`. -/
@[simp, grind =] theorem mem_stiefelMatrix_iff {d n : ℕ} {F : Matrix (Fin d) (Fin n) ℝ} :
    F ∈ stiefelMatrix d n ↔ F * Fᵀ = 1 := by rfl
/-- `F ∈ stiefelMatrix d n` if and only if `Matrix.frameCol F` is a Parseval frame. -/
theorem mem_stiefelMatrix_iff_isParseval {d n : ℕ} {F : Matrix (Fin d) (Fin n) ℝ} :
    F ∈ stiefelMatrix d n ↔ FiniteFrame.IsParseval ℝ (Matrix.frameCol F) :=
  isParseval_frameCol_iff_mul_transpose_eq_one.symm

/-- `stiefelMatrix d n` is nonempty if and only if `d ≤ n`. -/
theorem nonempty_stiefelMatrix_iff {d n : ℕ} : (stiefelMatrix d n).Nonempty ↔ d ≤ n := by
  refine ⟨fun ⟨F, hF⟩ ↦ le_of_isFrame_frameCol
    ((isParseval_frameCol_iff_mul_transpose_eq_one.mpr hF).isFrame), fun hd ↦ ?_⟩
  let f := TauCeti.finiteOrthonormalFrame.standard ℝ hd
  exact ⟨f.1, mul_transpose_eq_one_iff_orthonormal_rows.mpr f.2⟩

/-- Canonical homeomorphism between `stiefelMatrix d n` and `TauCeti.finiteOrthonormalFrame ℝ d n`
identifying each matrix `F` with its `d`-tuple of orthonormal rows. -/
def stiefelMatrixHomeomorphOrthonormalFrame (d n : ℕ) :
    stiefelMatrix d n ≃ₜ TauCeti.finiteOrthonormalFrame ℝ d n where
  toFun F := ⟨F.1, mul_transpose_eq_one_iff_orthonormal_rows.mp F.2⟩
  invFun f := ⟨f.1, mul_transpose_eq_one_iff_orthonormal_rows.mpr f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _
/-- Underlying row family of `stiefelMatrixHomeomorphOrthonormalFrame d n F`. -/
@[simp, grind =] theorem coe_stiefelMatrixHomeomorphOrthonormalFrame {d n : ℕ}
    (F : stiefelMatrix d n) :
    ((stiefelMatrixHomeomorphOrthonormalFrame d n F :
      TauCeti.finiteOrthonormalFrame ℝ d n) : Fin d → Fin n → ℝ) = F.1 := by rfl
/-- Underlying matrix of `(stiefelMatrixHomeomorphOrthonormalFrame d n).symm f`. -/
@[simp, grind =] theorem coe_stiefelMatrixHomeomorphOrthonormalFrame_symm {d n : ℕ}
    (f : TauCeti.finiteOrthonormalFrame ℝ d n) :
    (((stiefelMatrixHomeomorphOrthonormalFrame d n).symm f : stiefelMatrix d n) :
      Matrix (Fin d) (Fin n) ℝ) = f.1 := by rfl

private lemma orthogonal_mul_transpose {m : ℕ} (U : Matrix.orthogonalGroup (Fin m) ℝ) :
    U.1 * U.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp U.2
private lemma orthogonal_transpose_mul {m : ℕ} (U : Matrix.orthogonalGroup (Fin m) ℝ) :
    U.1ᵀ * U.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp U.2

/-- Given any row Naimark complement `G` of `F` (`d ≤ n`), the set of all row Naimark complements
of `F` equals the left `O(n - d)`-orbit `{U.1 * G | U : Matrix.orthogonalGroup (Fin (n - d)) ℝ}`.
-/
theorem setOf_isRowNaimarkComplement_eq_orbit {d n : ℕ} {hd : d ≤ n}
    {F : Matrix (Fin d) (Fin n) ℝ} {G : Matrix (Fin (n - d)) (Fin n) ℝ}
    (hFG : IsRowNaimarkComplement hd F G) :
    {G' | IsRowNaimarkComplement hd F G'} =
      {U.1 * G | U : Matrix.orthogonalGroup (Fin (n - d)) ℝ} := by
  ext G'; simp only [Set.mem_ofPred_eq]; refine ⟨fun hFG' ↦ ?_, ?_⟩
  · have hgram : Gᴴ * G = G'ᴴ * G' := by
      have hG := (isRowNaimarkComplement_iff_gram.mp hFG).2.2
      have hG' := (isRowNaimarkComplement_iff_gram.mp hFG').2.2
      rw [Matrix.isNaimarkComplement_iff] at hG hG'
      exact hG.trans hG'.symm
    obtain ⟨U, hU⟩ := Matrix.exists_unitaryGroup_mul_eq_of_gram_eq hgram
    have hUorth : U.1 ∈ Matrix.orthogonalGroup (Fin (n - d)) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp U.2
    exact ⟨⟨U.1, hUorth⟩, hU.symm⟩
  · rintro ⟨U, rfl⟩
    rw [isRowNaimarkComplement_iff_transpose_mul_add] at hFG ⊢
    have hUG : (U.1 * G)ᵀ * (U.1 * G) = Gᵀ * G := by
      calc (U.1 * G)ᵀ * (U.1 * G) = Gᵀ * (U.1ᵀ * U.1) * G := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Gᵀ * G := by rw [orthogonal_transpose_mul U, Matrix.mul_one]
    rwa [hUG]

/-- Left-multiplying `F` by `U : Matrix.orthogonalGroup (Fin d) ℝ` leaves the row Naimark
complementarity relation `IsRowNaimarkComplement hd (U.1 * F) G` unchanged. -/
theorem isRowNaimarkComplement_orthogonal_mul_iff {d n : ℕ} {hd : d ≤ n}
    (U : Matrix.orthogonalGroup (Fin d) ℝ) (F : Matrix (Fin d) (Fin n) ℝ)
    (G : Matrix (Fin (n - d)) (Fin n) ℝ) :
    IsRowNaimarkComplement hd (U.1 * F) G ↔ IsRowNaimarkComplement hd F G := by
  rw [isRowNaimarkComplement_iff_transpose_mul_add, isRowNaimarkComplement_iff_transpose_mul_add]
  have hUF : (U.1 * F)ᵀ * (U.1 * F) = Fᵀ * F := by
    calc (U.1 * F)ᵀ * (U.1 * F) = Fᵀ * (U.1ᵀ * U.1) * F := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Fᵀ * F := by rw [orthogonal_transpose_mul U, Matrix.mul_one]
  rw [hUF]

/-- Different members of the orbit `O(d) · F` have identical sets of row Naimark complements. -/
theorem setOf_isRowNaimarkComplement_orthogonal_mul {d n : ℕ} (hd : d ≤ n)
    (U : Matrix.orthogonalGroup (Fin d) ℝ) (F : Matrix (Fin d) (Fin n) ℝ) :
    {G | IsRowNaimarkComplement hd (U.1 * F) G} = {G | IsRowNaimarkComplement hd F G} :=
  Set.ext fun G ↦ isRowNaimarkComplement_orthogonal_mul_iff U F G

/-- Left multiplication action of `Matrix.orthogonalGroup (Fin d) ℝ` on `stiefelMatrix d n`. -/
instance instMulActionOrthogonalStiefel (d n : ℕ) :
    MulAction (Matrix.orthogonalGroup (Fin d) ℝ) (stiefelMatrix d n) where
  smul U F := ⟨U.1 * F.1, by
    calc (U.1 * F.1) * (U.1 * F.1)ᵀ = U.1 * (F.1 * F.1ᵀ) * U.1ᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [F.2, Matrix.mul_one, orthogonal_mul_transpose U]⟩
  one_smul F := Subtype.ext (Matrix.one_mul F.1)
  mul_smul U V F := Subtype.ext (Matrix.mul_assoc U.1 V.1 F.1)
/-- Matrix formula for the `O(d)` action on `stiefelMatrix d n`. -/
@[simp, grind =] theorem coe_orthogonal_smul_stiefelMatrix {d n : ℕ}
    (U : Matrix.orthogonalGroup (Fin d) ℝ) (F : stiefelMatrix d n) :
    ((U • F : stiefelMatrix d n) : Matrix (Fin d) (Fin n) ℝ) = U.1 * F.1 := by rfl
/-- Each orthogonal matrix in `O(d)` acts continuously on `stiefelMatrix d n`. -/
instance instContinuousConstSMulOrthogonalStiefel (d n : ℕ) :
    ContinuousConstSMul (Matrix.orthogonalGroup (Fin d) ℝ) (stiefelMatrix d n) where
  continuous_const_smul U :=
    ((continuous_const (y := U.1)).matrix_mul continuous_subtype_val).subtype_mk _

/-- The `O(d)`-orbit quotient `St(d, n) / O(d)` of `stiefelMatrix d n`. -/
abbrev stiefelOrbitQuotient (d n : ℕ) : Type :=
  MulAction.orbitRel.Quotient (Matrix.orthogonalGroup (Fin d) ℝ) (stiefelMatrix d n)

private lemma stiefelHomeomorph_orbitRel_iff {d n : ℕ} (F₁ F₂ : stiefelMatrix d n) :
    MulAction.orbitRel (Matrix.orthogonalGroup (Fin d) ℝ) (stiefelMatrix d n) F₁ F₂ ↔
      MulAction.orbitRel (Matrix.unitaryGroup (Fin d) ℝ) (TauCeti.finiteOrthonormalFrame ℝ d n)
        (stiefelMatrixHomeomorphOrthonormalFrame d n F₁)
        (stiefelMatrixHomeomorphOrthonormalFrame d n F₂) := by
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply]
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun ⟨U, hU⟩ ↦ ?_⟩
  · have hUunit : U.1 ∈ Matrix.unitaryGroup (Fin d) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp U.2
    refine ⟨⟨U.1, hUunit⟩, Subtype.ext <| funext fun i ↦ funext fun j ↦ ?_⟩
    simpa [TauCeti.finiteOrthonormalFrame.coe_smul, Matrix.mul_apply] using
      congrFun (congrFun (congrArg Subtype.val hU) i) j
  · have hUorth : U.1 ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp U.2
    refine ⟨⟨U.1, hUorth⟩, Subtype.ext <| Matrix.ext fun i j ↦ ?_⟩
    simpa [TauCeti.finiteOrthonormalFrame.coe_smul, Matrix.mul_apply] using
      congrFun (congrFun (congrArg Subtype.val hU) i) j

/-- Canonical homeomorphism `St(d, n) / O(d) ≃ₜ Gr(d, n)` between the `O(d)`-orbit quotient of
`stiefelMatrix d n` and `TauCeti.finiteGrassmannian ℝ d n`. -/
def stiefelOrbitHomeomorphGrassmannian (d n : ℕ) :
    stiefelOrbitQuotient d n ≃ₜ TauCeti.finiteGrassmannian ℝ d n :=
  (Homeomorph.Quotient.congr (stiefelMatrixHomeomorphOrthonormalFrame d n)
    stiefelHomeomorph_orbitRel_iff).trans
    (TauCeti.finiteGrassmannian.unitaryOrbitHomeomorph ℝ d n)
/-- Applying `stiefelOrbitHomeomorphGrassmannian d n` to the orbit of `F` yields the row span of
`F`. -/
@[simp, grind =] theorem stiefelOrbitHomeomorphGrassmannian_mk {d n : ℕ} (F : stiefelMatrix d n) :
    stiefelOrbitHomeomorphGrassmannian d n
      (Quotient.mk (MulAction.orbitRel (Matrix.orthogonalGroup (Fin d) ℝ) (stiefelMatrix d n)) F) =
      TauCeti.finiteGrassmannian.frameSpan
        (stiefelMatrixHomeomorphOrthonormalFrame d n F).toFullRankFrame :=
  TauCeti.finiteGrassmannian.unitaryOrbitHomeomorph_mk
    (stiefelMatrixHomeomorphOrthonormalFrame d n F)

/-- The set of rank-`d` `n × n` orthogonal projection matrices over `𝕜`. -/
def orthProjRankSet (𝕜 : Type*) [RCLike 𝕜] (n d : ℕ) : Set (Matrix (Fin n) (Fin n) 𝕜) :=
  {P | P.IsHermitian ∧ IsIdempotentElem P ∧ P.rank = d}
/-- Definitional equation for `orthProjRankSet`. -/
theorem orthProjRankSet_def (𝕜 : Type*) [RCLike 𝕜] (n d : ℕ) :
    orthProjRankSet 𝕜 n d = {P : Matrix (Fin n) (Fin n) 𝕜 |
      P.IsHermitian ∧ IsIdempotentElem P ∧ P.rank = d} := by rfl
/-- Membership characterization for `orthProjRankSet 𝕜 n d`. -/
@[simp, grind =] theorem mem_orthProjRankSet_iff {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {P : Matrix (Fin n) (Fin n) 𝕜} :
    P ∈ orthProjRankSet 𝕜 n d ↔ P.IsHermitian ∧ IsIdempotentElem P ∧ P.rank = d := by rfl

private lemma isHermitian_real_iff_isSymm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} :
    P.IsHermitian ↔ P.IsSymm := by simp [Matrix.IsHermitian, Matrix.IsSymm]

/-- Real specialization of membership in `orthProjRankSet ℝ n d` using `P.IsSymm`. -/
theorem mem_orthProjRankSet_real_iff {n d : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ orthProjRankSet ℝ n d ↔ P.IsSymm ∧ IsIdempotentElem P ∧ P.rank = d := by
  rw [mem_orthProjRankSet_iff, isHermitian_real_iff_isSymm]

private lemma posSemidef_of_isHermitian_isIdempotentElem {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) 𝕜} (hH : P.IsHermitian) (hI : IsIdempotentElem P) :
    P.PosSemidef := by
  have hmul : Pᴴ * P = P := by rw [hH.eq, hI.eq]
  exact hmul ▸ Matrix.posSemidef_conjTranspose_mul_self P

/-- Every matrix in `orthProjRankSet 𝕜 n d` is positive semidefinite. -/
theorem posSemidef_of_mem_orthProjRankSet {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {P : Matrix (Fin n) (Fin n) 𝕜} (hP : P ∈ orthProjRankSet 𝕜 n d) : P.PosSemidef :=
  posSemidef_of_isHermitian_isIdempotentElem hP.1 hP.2.1

private lemma toEuclideanCLM_mem_projectorLocus_iff {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {P : Matrix (Fin n) (Fin n) 𝕜} :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) P ∈
      TauCeti.finiteGrassmannian.projectorLocus 𝕜 d n ↔ P ∈ orthProjRankSet 𝕜 n d := by
  rw [TauCeti.finiteGrassmannian.mem_projectorLocus_iff, mem_orthProjRankSet_iff]
  have hidem : IsIdempotentElem (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) P) ↔
      IsIdempotentElem P := by simp [IsIdempotentElem, ← map_mul]
  have hsa : IsSelfAdjoint (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) P) ↔ P.IsHermitian := by
    rw [isSelfAdjoint_iff, ← map_star,
      (EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜))).eq_iff,
      Matrix.star_eq_conjTranspose, Matrix.IsHermitian]
  have hrk : finrank 𝕜 ↥(LinearMap.range
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) P).toLinearMap) = d ↔ P.rank = d := by
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  tauto

private def projectorLocusHomeomorphOrthProjRankSet (𝕜 : Type*) [RCLike 𝕜] (d n : ℕ) :
    TauCeti.finiteGrassmannian.projectorLocus 𝕜 d n ≃ₜ orthProjRankSet 𝕜 n d where
  toFun T := ⟨(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)).symm T.1,
    toEuclideanCLM_mem_projectorLocus_iff.mp (by rw [StarAlgEquiv.apply_symm_apply]; exact T.2)⟩
  invFun P := ⟨Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) P.1,
    toEuclideanCLM_mem_projectorLocus_iff.mpr P.2⟩
  left_inv T := Subtype.ext (StarAlgEquiv.apply_symm_apply _ T.1)
  right_inv P := Subtype.ext (StarAlgEquiv.symm_apply_apply _ P.1)
  continuous_toFun := (Matrix.continuous_toEuclideanCLM_symm.comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := (Matrix.continuous_toEuclideanCLM.comp
    continuous_subtype_val).subtype_mk _

/-- Canonical homeomorphism identifying `TauCeti.finiteGrassmannian 𝕜 d n` with the matrix
projection locus `orthProjRankSet 𝕜 n d`. -/
def grassmannianHomeomorphOrthProjRankSet (𝕜 : Type*) [RCLike 𝕜] (d n : ℕ) :
    TauCeti.finiteGrassmannian 𝕜 d n ≃ₜ orthProjRankSet 𝕜 n d :=
  TauCeti.finiteGrassmannian.projectorLocusHomeomorph.trans
    (projectorLocusHomeomorphOrthProjRankSet 𝕜 d n)
/-- Under `grassmannianHomeomorphOrthProjRankSet`, `V` maps to the matrix whose Euclidean operator
is `V.starProjectionMap`. -/
@[simp, grind =] theorem toEuclideanCLM_grassmannianHomeomorphOrthProjRankSet {𝕜 : Type*}
    [RCLike 𝕜] {d n : ℕ} (V : TauCeti.finiteGrassmannian 𝕜 d n) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)
      (grassmannianHomeomorphOrthProjRankSet 𝕜 d n V).1 = V.starProjectionMap := by
  simp [grassmannianHomeomorphOrthProjRankSet, projectorLocusHomeomorphOrthProjRankSet]

private lemma gram_mem_orthProjRankSet_of_stiefel {d n : ℕ} {F : Matrix (Fin d) (Fin n) ℝ}
    (hF : F ∈ stiefelMatrix d n) : Fᵀ * F ∈ orthProjRankSet ℝ n d := by
  rw [mem_orthProjRankSet_iff]
  have hH : (Fᵀ * F).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self F
  have hidem : IsIdempotentElem (Fᵀ * F) := by
    calc (Fᵀ * F) * (Fᵀ * F) = Fᵀ * (F * Fᵀ) * F := by simp [Matrix.mul_assoc]
      _ = Fᵀ * F := by rw [hF, Matrix.mul_one]
  have hrk : (Fᵀ * F).rank = d := by
    have h1 : (Fᵀ * F).rank = F.rank := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.rank_conjTranspose_mul_self F
    have h2 : (F * Fᵀ).rank = F.rank := by simp
    rw [h1, ← h2, hF, Matrix.rank_one, Fintype.card_fin]
  exact ⟨hH, hidem, hrk⟩

private lemma grassmannian_to_orthProj_stiefel {d n : ℕ} (F : stiefelMatrix d n) :
    (grassmannianHomeomorphOrthProjRankSet ℝ d n
      (stiefelOrbitHomeomorphGrassmannian d n
        (Quotient.mk
          (MulAction.orbitRel (Matrix.orthogonalGroup (Fin d) ℝ) (stiefelMatrix d n)) F))).1 =
      F.1ᵀ * F.1 := by
  let q : stiefelOrbitQuotient d n :=
    Quotient.mk (MulAction.orbitRel (Matrix.orthogonalGroup (Fin d) ℝ) (stiefelMatrix d n)) F
  let V := stiefelOrbitHomeomorphGrassmannian d n q
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
  rw [toEuclideanCLM_grassmannianHomeomorphOrthProjRankSet]
  have hPL := toEuclideanCLM_mem_projectorLocus_iff.mpr (gram_mem_orthProjRankSet_of_stiefel F.2)
  rw [TauCeti.finiteGrassmannian.mem_projectorLocus_iff] at hPL
  obtain ⟨_, hproj⟩ := isStarProjection_iff_eq_starProjection_range.mp ⟨hPL.1, hPL.2.1⟩
  have hV1 : V.1 = Submodule.span ℝ (Set.range F.1) := by
    simp [V, q, stiefelOrbitHomeomorphGrassmannian_mk]
  have hrange : LinearMap.range
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (F.1ᵀ * F.1)).toLinearMap = V.toEuclidean := by
    ext x
    rw [LinearMap.mem_range, TauCeti.finiteGrassmannian.mem_toEuclidean, hV1]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      have hy : ((F.1ᵀ * F.1) *ᵥ y.ofLp) = ∑ i : Fin d, (F.1 *ᵥ y.ofLp) i • F.1 i := by
        rw [← Matrix.mulVec_mulVec]
        ext j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      change ((F.1ᵀ * F.1) *ᵥ y.ofLp) ∈ Submodule.span ℝ (Set.range F.1)
      rw [hy]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro hx
      refine Submodule.span_induction (p := fun w _ ↦ ∃ y : EuclideanSpace ℝ (Fin n),
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (F.1ᵀ * F.1) y = WithLp.toLp 2 w)
        ?_ ⟨0, by simp⟩
        (fun a b _ _ ⟨ya, hya⟩ ⟨yb, hyb⟩ ↦ ⟨ya + yb, by rw [map_add, hya, hyb, WithLp.toLp_add]⟩)
        (fun c a _ ⟨ya, hya⟩ ↦ ⟨c • ya, by rw [map_smul, hya, WithLp.toLp_smul]⟩)
        (by simpa using hx)
      rintro _ ⟨i, rfl⟩
      have hrow : F.1 *ᵥ F.1 i = Pi.single i 1 := by
        ext k
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          Matrix.one_apply, Pi.single_apply] using congrFun (congrFun F.2 k) i
      refine ⟨WithLp.toLp 2 (F.1 i), ?_⟩
      rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        ← Matrix.mulVec_mulVec, hrow, Matrix.mulVec_single_one]
      ext j; simp
  rw [TauCeti.finiteGrassmannian.starProjectionMap_def, ← hrange]
  exact hproj.symm

/-- `orthProjRankSet ℝ n d` equals the set of Gram matrices `{Fᵀ * F | F ∈ stiefelMatrix d n}` of
`d × n` real Parseval frames. -/
theorem orthProjRankSet_eq_gram_stiefelMatrix (d n : ℕ) :
    orthProjRankSet ℝ n d = {Fᵀ * F | F ∈ stiefelMatrix d n} := by
  ext P; simp only [Set.mem_ofPred_eq]; refine ⟨fun hP ↦ ?_, ?_⟩
  · obtain ⟨q, hq⟩ := (stiefelOrbitHomeomorphGrassmannian d n).trans
      (grassmannianHomeomorphOrthProjRankSet ℝ d n) |>.surjective ⟨P, hP⟩
    obtain ⟨F, rfl⟩ := Quotient.exists_rep q
    exact ⟨F.1, F.2, (grassmannian_to_orthProj_stiefel F).symm.trans (congrArg Subtype.val hq)⟩
  · rintro ⟨F, hF, rfl⟩; exact gram_mem_orthProjRankSet_of_stiefel hF

/-- Homeomorphism `St(d, n) / O(d) ≃ₜ orthProjRankSet ℝ n d` sending the `O(d)`-orbit of `F` to its
Gram matrix `Fᵀ * F`. -/
def stiefelOrbitHomeomorphOrthProjRankSet (d n : ℕ) :
    stiefelOrbitQuotient d n ≃ₜ orthProjRankSet ℝ n d :=
  (stiefelOrbitHomeomorphGrassmannian d n).trans (grassmannianHomeomorphOrthProjRankSet ℝ d n)
/-- `stiefelOrbitHomeomorphOrthProjRankSet d n` sends `⟦F⟧` to `Fᵀ * F`. -/
@[simp, grind =] theorem coe_stiefelOrbitHomeomorphOrthProjRankSet_mk {d n : ℕ}
    (F : stiefelMatrix d n) :
    (stiefelOrbitHomeomorphOrthProjRankSet d n
      (Quotient.mk (MulAction.orbitRel (Matrix.orthogonalGroup (Fin d) ℝ) (stiefelMatrix d n)) F)).1
      = F.1ᵀ * F.1 :=
  grassmannian_to_orthProj_stiefel F

/-- Homeomorphism `St(d, n) / O(d) ≃ₜ St(n - d, n) / O(n - d)` induced by orthogonal
complementation on `Gr(d, n)` for `d ≤ n`. -/
def stiefelOrbitNaimarkHomeomorph {d n : ℕ} (hd : d ≤ n) :
    stiefelOrbitQuotient d n ≃ₜ stiefelOrbitQuotient (n - d) n :=
  (stiefelOrbitHomeomorphGrassmannian d n).trans
    ((TauCeti.finiteGrassmannian.orthogonalHomeomorph ℝ hd).trans
      (stiefelOrbitHomeomorphGrassmannian (n - d) n).symm)

/-- Two Stiefel orbits `⟦F⟧` and `⟦G⟧` correspond under `stiefelOrbitNaimarkHomeomorph hd` if and
only if `IsRowNaimarkComplement hd F.1 G.1`. -/
theorem stiefelOrbitNaimarkHomeomorph_mk_eq_mk_iff {d n : ℕ} (hd : d ≤ n)
    (F : stiefelMatrix d n) (G : stiefelMatrix (n - d) n) :
    stiefelOrbitNaimarkHomeomorph hd
        (Quotient.mk (MulAction.orbitRel (Matrix.orthogonalGroup (Fin d) ℝ)
          (stiefelMatrix d n)) F) =
      Quotient.mk (MulAction.orbitRel (Matrix.orthogonalGroup (Fin (n - d)) ℝ)
        (stiefelMatrix (n - d) n)) G ↔
      IsRowNaimarkComplement hd F.1 G.1 := by
  rw [← (stiefelOrbitHomeomorphOrthProjRankSet (n - d) n).injective.eq_iff,
    Subtype.ext_iff, coe_stiefelOrbitHomeomorphOrthProjRankSet_mk]
  have hlhs : (stiefelOrbitHomeomorphOrthProjRankSet (n - d) n
      (stiefelOrbitNaimarkHomeomorph hd
        (Quotient.mk (MulAction.orbitRel (Matrix.orthogonalGroup (Fin d) ℝ)
          (stiefelMatrix d n)) F))).1 = 1 - F.1ᵀ * F.1 := by
    apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
    simp only [stiefelOrbitHomeomorphOrthProjRankSet, stiefelOrbitNaimarkHomeomorph,
      Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
      toEuclideanCLM_grassmannianHomeomorphOrthProjRankSet,
      TauCeti.finiteGrassmannian.orthogonalHomeomorph_apply,
      TauCeti.finiteGrassmannian.starProjectionMap_orthogonal, map_sub, map_one]
    have hF := congrArg (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
      (grassmannian_to_orthProj_stiefel F)
    rw [toEuclideanCLM_grassmannianHomeomorphOrthProjRankSet] at hF
    rw [hF]
  rw [hlhs, isRowNaimarkComplement_iff_gram, and_iff_right (mem_stiefelMatrix_iff.mp F.2),
    and_iff_right (mem_stiefelMatrix_iff.mp G.2), Matrix.isNaimarkComplement_iff,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_one, one_smul, eq_comm]

/-- The set `P(n)` (over `𝕜`) of `n × n` Hermitian idempotent nonzero rank-deficient matrices, i.e.,
orthogonal projections onto nontrivial proper subspaces of `𝕜^n`. -/
def orthProjSetK (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Set (Matrix (Fin n) (Fin n) 𝕜) :=
  {P | P.IsHermitian ∧ IsIdempotentElem P ∧ P ≠ 0 ∧ P.rank < n}
/-- Definitional equation for `orthProjSetK`. -/
theorem orthProjSetK_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    orthProjSetK 𝕜 n = {P : Matrix (Fin n) (Fin n) 𝕜 |
      P.IsHermitian ∧ IsIdempotentElem P ∧ P ≠ 0 ∧ P.rank < n} := by rfl
/-- Membership characterization for `orthProjSetK 𝕜 n`. -/
@[simp, grind =] theorem mem_orthProjSetK_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) 𝕜} :
    P ∈ orthProjSetK 𝕜 n ↔ P.IsHermitian ∧ IsIdempotentElem P ∧ P ≠ 0 ∧ P.rank < n := by rfl

/-- Real orthogonal projection locus `P(n) ⊆ Matrix (Fin n) (Fin n) ℝ` of nontrivial proper
orthogonal projections. -/
abbrev orthProjSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) := orthProjSetK ℝ n
/-- Definitional equation for `orthProjSet`. -/
theorem orthProjSet_def (n : ℕ) : orthProjSet n = orthProjSetK ℝ n := by rfl
/-- Real symmetric characterization of membership in `orthProjSet n`. -/
theorem mem_orthProjSet_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} :
    P ∈ orthProjSet n ↔ P.IsSymm ∧ IsIdempotentElem P ∧ P ≠ 0 ∧ P.rank < n := by
  rw [mem_orthProjSetK_iff, isHermitian_real_iff_isSymm]
/-- Every matrix in `orthProjSetK 𝕜 n` is positive semidefinite. -/
theorem posSemidef_of_mem_orthProjSetK {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) 𝕜} (hP : P ∈ orthProjSetK 𝕜 n) : P.PosSemidef :=
  posSemidef_of_isHermitian_isIdempotentElem hP.1 hP.2.1

private lemma rank_pos_iff_ne_zero {𝕜 : Type*} [Field 𝕜] {m n : ℕ} {A : Matrix (Fin m) (Fin n) 𝕜} :
    0 < A.rank ↔ A ≠ 0 := by
  refine ⟨fun h h0 ↦ by simp [h0] at h, fun hne ↦ Nat.pos_of_ne_zero fun hr0 ↦ hne ?_⟩
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hr0
  ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (LinearMap.congr_fun hr0 (Pi.single j 1)) i

/-- Decomposition of `orthProjSetK 𝕜 n` into fixed-rank Grassmannian strata
`⋃ d ∈ Finset.Ico 1 n, orthProjRankSet 𝕜 n d`. -/
theorem orthProjSetK_eq_biUnion (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    orthProjSetK 𝕜 n = ⋃ d ∈ Finset.Ico 1 n, orthProjRankSet 𝕜 n d := by
  ext P
  simp only [mem_orthProjSetK_iff, Set.mem_iUnion, Finset.mem_Ico, mem_orthProjRankSet_iff]
  refine ⟨fun ⟨hH, hI, hne, hlt⟩ ↦ ⟨P.rank, ⟨rank_pos_iff_ne_zero.mpr hne, hlt⟩, hH, hI, rfl⟩, ?_⟩
  rintro ⟨d, ⟨hd1, hdn⟩, hH, hI, rfl⟩
  exact ⟨hH, hI, rank_pos_iff_ne_zero.mp hd1, hdn⟩

/-- The rank strata `orthProjRankSet 𝕜 n d` are pairwise disjoint. -/
theorem pairwiseDisjoint_orthProjRankSet (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.Ico 1 n) : Set ℕ) (orthProjRankSet 𝕜 n) :=
  fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.2.2.symm.trans h₂.2.2)

/-- Subspace characterization of `orthProjSetK 𝕜 n`: `P ∈ orthProjSetK 𝕜 n` if and only if
`Matrix.toEuclideanCLM P` is the orthogonal projection onto a proper nontrivial subspace
`⊥ < W ∧ W < ⊤` of `EuclideanSpace 𝕜 (Fin n)`. -/
theorem mem_orthProjSetK_iff_exists_submodule {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) 𝕜} :
    P ∈ orthProjSetK 𝕜 n ↔
      ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)),
        ⊥ < W ∧ W < ⊤ ∧ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) P = W.starProjection := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have hPL := toEuclideanCLM_mem_projectorLocus_iff.mpr ⟨hP.1, hP.2.1, rfl⟩
    rw [TauCeti.finiteGrassmannian.mem_projectorLocus_iff] at hPL
    obtain ⟨_, hproj⟩ := isStarProjection_iff_eq_starProjection_range.mp ⟨hPL.1, hPL.2.1⟩
    let W := LinearMap.range (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) P).toLinearMap
    have hfinW : finrank 𝕜 W = P.rank := hPL.2.2
    have hbot : ⊥ < W := bot_lt_iff_ne_bot.mpr fun h0 ↦ by
      rw [h0, finrank_bot] at hfinW; exact (rank_pos_iff_ne_zero.mpr hP.2.2.1).ne' hfinW.symm
    have htop : W < ⊤ := lt_top_iff_ne_top.mpr fun h1 ↦ by
      rw [h1, finrank_top, finrank_euclideanSpace_fin] at hfinW; exact hP.2.2.2.ne hfinW.symm
    exact ⟨W, hbot, htop, hproj⟩
  · rintro ⟨W, hbot, htop, hPW⟩
    have hPL : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) P ∈
        TauCeti.finiteGrassmannian.projectorLocus 𝕜 (finrank 𝕜 W) n := by
      rw [TauCeti.finiteGrassmannian.mem_projectorLocus_iff, hPW]
      exact ⟨W.isIdempotentElem_starProjection, isSelfAdjoint_starProjection W, by
        rw [W.range_starProjection]⟩
    have hmem := toEuclideanCLM_mem_projectorLocus_iff.mp hPL
    have hpos : 0 < finrank 𝕜 W :=
      Nat.pos_of_ne_zero fun h0 ↦ (bot_lt_iff_ne_bot.mp hbot) (Submodule.finrank_eq_zero.mp h0)
    have hlt : finrank 𝕜 W < n := by
      have hle : finrank 𝕜 W < finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
        Submodule.finrank_lt htop.ne
      rwa [finrank_euclideanSpace_fin] at hle
    exact ⟨hmem.1, hmem.2.1, rank_pos_iff_ne_zero.mp (hmem.2.2 ▸ hpos), hmem.2.2 ▸ hlt⟩

/-- `orthProjSetK 𝕜 n` is nonempty if and only if `2 ≤ n`. -/
theorem nonempty_orthProjSetK_iff (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    (orthProjSetK 𝕜 n).Nonempty ↔ 2 ≤ n := by
  rw [orthProjSetK_eq_biUnion]; refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun hn ↦ ?_⟩
  · rw [Set.mem_iUnion₂] at hP; obtain ⟨d, hd, _⟩ := hP; rw [Finset.mem_Ico] at hd; omega
  · obtain ⟨V⟩ := (TauCeti.finiteGrassmannian.nonempty_iff_le (𝕜 := 𝕜) (r := 1) (N := n)).mpr
      (by omega)
    exact Set.nonempty_biUnion.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩,
      ⟨(grassmannianHomeomorphOrthProjRankSet 𝕜 1 n V).1,
        (grassmannianHomeomorphOrthProjRankSet 𝕜 1 n V).2⟩⟩

/-- `orthProjSet n` equals the set of Gram matrices `Fᵀ * F` of Parseval frames consisting of
`n > d ≥ 1` vectors in `ℝ^d`. -/
theorem orthProjSet_eq_gram_parseval (n : ℕ) :
    orthProjSet n = {P | ∃ d ∈ Finset.Ico 1 n, ∃ F : Matrix (Fin d) (Fin n) ℝ,
      FiniteFrame.IsParseval ℝ (Matrix.frameCol F) ∧ P = Fᵀ * F} := by
  ext P; rw [orthProjSet_def, orthProjSetK_eq_biUnion]
  simp only [Set.mem_iUnion, orthProjRankSet_eq_gram_stiefelMatrix, Set.mem_ofPred_eq,
    mem_stiefelMatrix_iff_isParseval]
  refine ⟨?_, ?_⟩ <;> (rintro ⟨d, hd, F, hF, rfl⟩; exact ⟨d, hd, F, hF, rfl⟩)

private lemma rank_one_sub_of_isIdempotentElem {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) 𝕜} (hI : IsIdempotentElem P) :
    (1 - P).rank = n - P.rank := by
  have hrange : LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
    ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨?_, fun hx ↦ ⟨x, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hx, sub_zero]⟩⟩
    rintro ⟨y, rfl⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hI.eq,
      sub_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  rw [Module.finrank_fin_fun] at hrn; rw [Matrix.rank, hrange]
  have hPrk : finrank 𝕜 ↥(LinearMap.range P.mulVecLin) = P.rank := rfl
  omega

/-- Subtracting a rank-`d` orthogonal projection `P` from `1` yields a rank-`(n - d)` orthogonal
projection `1 - P`. -/
theorem one_sub_mem_orthProjRankSet {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {P : Matrix (Fin n) (Fin n) 𝕜} (hP : P ∈ orthProjRankSet 𝕜 n d) :
    1 - P ∈ orthProjRankSet 𝕜 n (n - d) :=
  ⟨Matrix.isHermitian_one.sub hP.1, hP.2.1.one_sub,
    (rank_one_sub_of_isIdempotentElem hP.2.1).trans (by rw [hP.2.2])⟩

/-- `orthProjSetK 𝕜 n` is closed under `P ↦ 1 - P`. -/
theorem one_sub_mem_orthProjSetK {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) 𝕜} (hP : P ∈ orthProjSetK 𝕜 n) :
    1 - P ∈ orthProjSetK 𝕜 n := by
  have hrk := rank_one_sub_of_isIdempotentElem hP.2.1
  have hposP : 0 < P.rank := rank_pos_iff_ne_zero.mpr hP.2.2.1
  have hltP : P.rank < n := hP.2.2.2
  exact ⟨Matrix.isHermitian_one.sub hP.1, hP.2.1.one_sub,
    rank_pos_iff_ne_zero.mp (by omega), by omega⟩

/-- The Naimark complement map `N : P(n) → P(n)` over `𝕜`, sending `P` to `1 - P`. -/
def naimarkMapK (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (P : orthProjSetK 𝕜 n) : orthProjSetK 𝕜 n :=
  ⟨1 - P.1, one_sub_mem_orthProjSetK P.2⟩
/-- Definitional equation for `naimarkMapK`. -/
theorem naimarkMapK_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (P : orthProjSetK 𝕜 n) :
    naimarkMapK 𝕜 n P = ⟨1 - P.1, one_sub_mem_orthProjSetK P.2⟩ := by rfl
/-- Underlying matrix of `naimarkMapK 𝕜 n P` is `1 - P.1`. -/
@[simp, grind =] theorem coe_naimarkMapK {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (P : orthProjSetK 𝕜 n) :
    (naimarkMapK 𝕜 n P : Matrix (Fin n) (Fin n) 𝕜) = 1 - P.1 := by rfl
/-- The real Naimark complement map `N : orthProjSet n → orthProjSet n` sending `P ↦ 1 - P`. -/
abbrev naimarkMap (n : ℕ) : orthProjSet n → orthProjSet n := naimarkMapK ℝ n
/-- Definitional equation for `naimarkMap`. -/
theorem naimarkMap_def (n : ℕ) : naimarkMap n = naimarkMapK ℝ n := by rfl
/-- Rank complementation formula `(naimarkMapK 𝕜 n P).1.rank = n - P.1.rank`. -/
theorem rank_naimarkMapK {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (P : orthProjSetK 𝕜 n) :
    (naimarkMapK 𝕜 n P).1.rank = n - P.1.rank := rank_one_sub_of_isIdempotentElem P.2.2.1
/-- `naimarkMapK 𝕜 n` is an involution: `N(N(P)) = P`. -/
theorem involutive_naimarkMapK (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Function.Involutive (naimarkMapK 𝕜 n) := fun P ↦ Subtype.ext (sub_sub_cancel 1 P.1)
/-- `naimarkMapK 𝕜 n` is continuous in the subspace topology on `orthProjSetK 𝕜 n`. -/
@[fun_prop] theorem continuous_naimarkMapK (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Continuous (naimarkMapK 𝕜 n) := (continuous_const.sub continuous_subtype_val).subtype_mk _

/-- The Naimark complement map packaged as a self-inverse homeomorphism
`orthProjSetK 𝕜 n ≃ₜ orthProjSetK 𝕜 n`. -/
def naimarkMapHomeomorph (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    orthProjSetK 𝕜 n ≃ₜ orthProjSetK 𝕜 n where
  toFun := naimarkMapK 𝕜 n
  invFun := naimarkMapK 𝕜 n
  left_inv := involutive_naimarkMapK 𝕜 n
  right_inv := involutive_naimarkMapK 𝕜 n
  continuous_toFun := continuous_naimarkMapK 𝕜 n
  continuous_invFun := continuous_naimarkMapK 𝕜 n
/-- Applying `naimarkMapHomeomorph 𝕜 n` evaluates `naimarkMapK 𝕜 n`. -/
@[simp, grind =] theorem naimarkMapHomeomorph_apply {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (P : orthProjSetK 𝕜 n) : naimarkMapHomeomorph 𝕜 n P = naimarkMapK 𝕜 n P := by rfl
/-- `naimarkMapHomeomorph 𝕜 n` equals its own inverse. -/
@[simp] theorem naimarkMapHomeomorph_symm (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    (naimarkMapHomeomorph 𝕜 n).symm = naimarkMapHomeomorph 𝕜 n := by rfl

end StiefelAndGrassmannian

/-! ### 4. Column Matroids, Gale Duality, Kernel Projections, and Gale Naimark Complementarity -/

section MatroidAndKerProj

/-- The matroid on column index set `n` linearly represented over `𝕜` by the column vectors of
`A : Matrix m n 𝕜`. -/
def colMatroid {𝕜 m n : Type*} [DivisionRing 𝕜] (A : Matrix m n 𝕜) : Matroid n :=
  Matroid.vectorMatroid 𝕜 (fun j i ↦ A i j) Set.univ
/-- Definitional equation for `colMatroid`. -/
theorem colMatroid_def {𝕜 m n : Type*} [DivisionRing 𝕜] (A : Matrix m n 𝕜) :
    colMatroid A = Matroid.vectorMatroid 𝕜 (fun j i ↦ A i j) Set.univ := by rfl
/-- The ground set of `colMatroid A` is `Set.univ`. -/
@[simp, grind =] theorem colMatroid_ground {𝕜 m n : Type*} [DivisionRing 𝕜] (A : Matrix m n 𝕜) :
    (colMatroid A).E = Set.univ := by rfl
/-- A column index subset `I : Set n` is independent in `colMatroid A` if and only if the indexed
columns are `𝕜`-linearly independent. -/
@[simp, grind =] theorem colMatroid_indep_iff {𝕜 m n : Type*} [DivisionRing 𝕜] {A : Matrix m n 𝕜}
    {I : Set n} : (colMatroid A).Indep I ↔ LinearIndepOn 𝕜 (fun j i ↦ A i j) I := by
  rw [colMatroid_def, Matroid.vectorMatroid_indep_iff_linearIndepOn,
    and_iff_right (Set.subset_univ I)]

/-- Over an `RCLike` field `𝕜`, `colMatroid A` agrees with the vector matroid of `Matrix.frameCol A`
in `EuclideanSpace 𝕜 m`. -/
theorem colMatroid_eq_vectorMatroid_frameCol {𝕜 m n : Type*} [RCLike 𝕜] (A : Matrix m n 𝕜) :
    colMatroid A = Matroid.vectorMatroid 𝕜 (Matrix.frameCol A) Set.univ :=
  (Matroid.vectorMatroid_comp_of_injective
    (WithLp.linearEquiv 2 𝕜 (m → 𝕜)).symm.toLinearMap
    (WithLp.linearEquiv 2 𝕜 (m → 𝕜)).symm.injective (fun j i ↦ A i j) Set.univ).symm

/-- A subset `B : Set n` is a base of `colMatroid A` if and only if it indexes a `𝕜`-linearly
independent family spanning the column space of `A`. -/
theorem colMatroid_isBase_iff {𝕜 m n : Type*} [DivisionRing 𝕜] {A : Matrix m n 𝕜} {B : Set n} :
    (colMatroid A).IsBase B ↔
      LinearIndepOn 𝕜 (fun j i ↦ A i j) B ∧
        Submodule.span 𝕜 ((fun j i ↦ A i j) '' B) =
          Submodule.span 𝕜 (Set.range fun j i ↦ A i j) := by
  refine ⟨fun hB ↦ ⟨colMatroid_indep_iff.mp hB.indep, ?_⟩, fun ⟨hli, hspan⟩ ↦ ?_⟩
  · refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    have hj : j ∈ (colMatroid A).closure B := by rw [hB.closure_eq]; exact Set.mem_univ j
    rw [colMatroid_def, Matroid.mem_vectorMatroid_closure_iff, Set.inter_univ] at hj
    exact hj.2
  · refine (colMatroid_indep_iff.mpr hli).isBase_of_forall_insert fun e he hins ↦ he.2 ?_
    exact hli.mem_span_iff.mp (hspan.symm ▸ Submodule.subset_span ⟨e, rfl⟩)
      (colMatroid_indep_iff.mp hins)

/-- For a matrix `A : Matrix m n 𝕜` over a field `𝕜` with finite column index `n`, the matroid rank
`(colMatroid A).rank` equals the matrix rank `A.rank`. -/
theorem colMatroid_rk_eq_rank {𝕜 m n : Type*} [Field 𝕜] [Fintype n] (A : Matrix m n 𝕜) :
    (colMatroid A).rank = A.rank := by
  have : Module.Finite 𝕜 ↥(Submodule.span 𝕜 ((fun j i ↦ A i j) '' (Set.univ : Set n))) := by
    rw [Set.image_univ]; exact Module.Finite.span_of_finite 𝕜 (Set.finite_range _)
  rw [colMatroid_def, Matroid.vectorMatroid_rank_eq_finrank, Set.image_univ,
    Matrix.rank_eq_finrank_span_cols]; rfl
/-- Every base of `colMatroid A` has cardinality `A.rank`. -/
theorem ncard_of_colMatroid_isBase {𝕜 m n : Type*} [Field 𝕜] [Fintype n] {A : Matrix m n 𝕜}
    {B : Set n} (hB : (colMatroid A).IsBase B) : B.ncard = A.rank :=
  hB.ncard_eq_rank.trans (colMatroid_rk_eq_rank A)

/-- For a matrix `A : Matrix m n 𝕜` over a field with `[Fintype n]`, `B` is a base of `colMatroid A`
if and only if the columns indexed by `B` are linearly independent and `B.ncard = A.rank`. -/
theorem colMatroid_isBase_iff_ncard {𝕜 m n : Type*} [Field 𝕜] [Fintype n] {A : Matrix m n 𝕜}
    {B : Set n} :
    (colMatroid A).IsBase B ↔ LinearIndepOn 𝕜 (fun j i ↦ A i j) B ∧ B.ncard = A.rank := by
  refine ⟨fun hB ↦ ⟨colMatroid_indep_iff.mp hB.indep, ncard_of_colMatroid_isBase hB⟩,
    fun ⟨hli, hcard⟩ ↦ colMatroid_isBase_iff.mpr ⟨hli, ?_⟩⟩
  let S := Submodule.span 𝕜 ((fun j i ↦ A i j) '' B)
  let T := Submodule.span 𝕜 (Set.range fun j i ↦ A i j)
  have : Module.Finite 𝕜 T := Module.Finite.span_of_finite 𝕜 (Set.finite_range _)
  have hle : S ≤ T := Submodule.span_mono (Set.image_subset_range _ _)
  have hfinS : finrank 𝕜 S = B.ncard := by
    have : Module.Finite 𝕜 ↥(Submodule.span 𝕜 ((fun j i ↦ A i j) '' (B ∩ Set.univ))) := by
      rw [Set.inter_univ]; exact Module.Finite.span_of_finite 𝕜 ((Set.toFinite B).image _)
    have hrk := Matroid.vectorMatroid_rk_eq_finrank 𝕜 (fun j i ↦ A i j) Set.univ B
    rw [Set.inter_univ] at hrk
    exact hrk.symm.trans ((colMatroid_indep_iff.mpr hli).rk_eq_ncard)
  have hfinT : finrank 𝕜 T = A.rank := (Matrix.rank_eq_finrank_span_cols A).symm
  exact Submodule.eq_of_le_of_finrank_eq hle (hfinS.trans (hcard.trans hfinT.symm))

/-- Scaling `A` by a nonzero scalar `c ≠ 0` leaves `colMatroid A` unchanged. -/
theorem colMatroid_smul_of_ne_zero {𝕜 m n : Type*} [DivisionRing 𝕜] (A : Matrix m n 𝕜)
    {c : 𝕜} (hc : c ≠ 0) : colMatroid (c • A) = colMatroid A :=
  Matroid.vectorMatroid_eq_of_exists_unit_smul fun _ _ ↦ ⟨Units.mk0 c hc, rfl⟩
/-- Nonemptiness of the set of bases of `colMatroid A`. -/
theorem colMatroid_bases_nonempty {𝕜 m n : Type*} [DivisionRing 𝕜] (A : Matrix m n 𝕜) :
    {B : Set n | (colMatroid A).IsBase B}.Nonempty := (colMatroid A).exists_isBase
/-- Basis exchange property for `colMatroid A`: if `B₁` and `B₂` are bases and `a ∈ B₁ \ B₂`, there
exists `b ∈ B₂ \ B₁` such that `(B₁ \ {a}) ∪ {b}` is a base of `colMatroid A`. -/
theorem colMatroid_isBase_exchange {𝕜 m n : Type*} [DivisionRing 𝕜] {A : Matrix m n 𝕜}
    {B₁ B₂ : Set n} (hB₁ : (colMatroid A).IsBase B₁) (hB₂ : (colMatroid A).IsBase B₂) {a : n}
    (ha : a ∈ B₁ \ B₂) : ∃ b ∈ B₂ \ B₁, (colMatroid A).IsBase ((B₁ \ {a}) ∪ {b}) := by
  obtain ⟨b, hb, hBase⟩ := hB₁.exchange hB₂ ha
  exact ⟨b, hb, by rwa [Set.union_singleton]⟩
/-- Gale dual base complementation formula for any matroid with ground set `Set.univ`. -/
theorem setOf_galeDual_isBase_eq {α : Type*} {M : Matroid α} (hE : M.E = Set.univ) :
    {B : Set α | M✶.IsBase B} = (fun B ↦ Set.univ \ B) '' {B : Set α | M.IsBase B} := by
  simpa [hE] using M.setOfPred_dual_isBase_eq
/-- Gale dual base complementation formula specialized to `colMatroid A`. -/
theorem setOf_colMatroid_dual_isBase_eq {𝕜 m n : Type*} [DivisionRing 𝕜] (A : Matrix m n 𝕜) :
    {B : Set n | (colMatroid A)✶.IsBase B} =
      (fun B ↦ Set.univ \ B) '' {B : Set n | (colMatroid A).IsBase B} :=
  setOf_galeDual_isBase_eq (colMatroid_ground A)
/-- Gale duality on column matroids is involutive (`(colMatroid A)✶✶ = colMatroid A`). -/
theorem colMatroid_dual_dual {𝕜 m n : Type*} [DivisionRing 𝕜] (A : Matrix m n 𝕜) :
    (colMatroid A)✶✶ = colMatroid A := Matroid.dual_dual _
/-- The dual of `colMatroid A` for `A : Matrix m n 𝕜` (`[Fintype n]`) has rank
`Fintype.card n - A.rank`. -/
theorem rank_colMatroid_dual {𝕜 m n : Type*} [Field 𝕜] [Fintype n] (A : Matrix m n 𝕜) :
    (colMatroid A)✶.rank = Fintype.card n - A.rank := by
  have hfin : (colMatroid A).Finite := ⟨Set.toFinite _⟩
  have hsum := (colMatroid A).rank_add_dual_rank
  rw [colMatroid_ground, Set.ncard_univ, Nat.card_eq_fintype_card, colMatroid_rk_eq_rank] at hsum
  omega

/-- The `n × n` matrix over `𝕜` representing the orthogonal projection onto `ker A` in the standard
orthonormal basis of `EuclideanSpace 𝕜 (Fin n)`. -/
def kerProj {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
    (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
    (LinearMap.ker (Matrix.toEuclideanLin A)).starProjection.toLinearMap
/-- Definitional equation for `kerProj`. -/
theorem kerProj_def {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    kerProj A = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
      (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis
      (LinearMap.ker (Matrix.toEuclideanLin A)).starProjection.toLinearMap := by rfl
/-- The Euclidean linear map induced by `kerProj A` is the orthogonal projection onto
`ker (Matrix.toEuclideanLin A)`. -/
@[simp, grind =] theorem toEuclideanLin_kerProj {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix.toEuclideanLin (kerProj A) =
      (LinearMap.ker (Matrix.toEuclideanLin A)).starProjection.toLinearMap := by
  rw [kerProj_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
/-- The continuous Euclidean operator of `kerProj A` is
`(LinearMap.ker (Matrix.toEuclideanLin A)).starProjection`. -/
@[simp, grind =] theorem toEuclideanCLM_kerProj {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (kerProj A) =
      (LinearMap.ker (Matrix.toEuclideanLin A)).starProjection := by
  ext x; rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_kerProj, ContinuousLinearMap.coe_coe]

/-- `kerProj A` is Hermitian. -/
theorem isHermitian_kerProj {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    (kerProj A).IsHermitian := by
  have hsa : IsSelfAdjoint (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (kerProj A)) := by
    rw [toEuclideanCLM_kerProj]; exact isSelfAdjoint_starProjection _
  rwa [isSelfAdjoint_iff, ← map_star,
    (EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜))).eq_iff,
    Matrix.star_eq_conjTranspose] at hsa
/-- Over `ℝ`, `kerProj A` is symmetric. -/
theorem isSymm_kerProj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (kerProj A).IsSymm :=
  isHermitian_real_iff_isSymm.mp (isHermitian_kerProj A)
/-- `kerProj A` is idempotent. -/
theorem isIdempotentElem_kerProj {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    IsIdempotentElem (kerProj A) := by
  have hidem : IsIdempotentElem (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (kerProj A)) := by
    rw [toEuclideanCLM_kerProj]; exact Submodule.isIdempotentElem_starProjection _
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (kerProj A) *
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (kerProj A) =
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (kerProj A) at hidem
  rw [← map_mul, (EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜))).eq_iff]
    at hidem
  exact hidem
/-- `kerProj A` is positive semidefinite. -/
theorem posSemidef_kerProj {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    (kerProj A).PosSemidef :=
  posSemidef_of_isHermitian_isIdempotentElem (isHermitian_kerProj A) (isIdempotentElem_kerProj A)

/-- The range of `Matrix.toEuclideanLin (kerProj A)` is `LinearMap.ker (Matrix.toEuclideanLin A)`.
-/
@[grind =] theorem range_toEuclideanLin_kerProj {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    LinearMap.range (Matrix.toEuclideanLin (kerProj A)) =
      LinearMap.ker (Matrix.toEuclideanLin A) := by
  rw [toEuclideanLin_kerProj, Submodule.range_starProjection]
/-- The kernel of `Matrix.toEuclideanLin (kerProj A)` equals the orthogonal complement
`(LinearMap.ker (Matrix.toEuclideanLin A))ᗮ`. -/
@[grind =] theorem ker_toEuclideanLin_kerProj {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    LinearMap.ker (Matrix.toEuclideanLin (kerProj A)) =
      (LinearMap.ker (Matrix.toEuclideanLin A))ᗮ := by
  rw [toEuclideanLin_kerProj, Submodule.ker_starProjection]

/-- Matrix annihilation identity `A * kerProj A = 0`. -/
@[simp] theorem mul_kerProj_eq_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    A * kerProj A = 0 := by
  apply Matrix.toEuclideanLin.injective; ext x : 1
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, map_zero, LinearMap.comp_apply,
    LinearMap.zero_apply]
  have hx : Matrix.toEuclideanLin (kerProj A) x ∈ LinearMap.ker (Matrix.toEuclideanLin A) := by
    rw [← range_toEuclideanLin_kerProj]; exact ⟨x, rfl⟩
  exact hx

/-- Rank-nullity identity `(kerProj A).rank = n - A.rank`. -/
@[simp, grind =] theorem rank_kerProj {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) : (kerProj A).rank = n - A.rank := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, range_toEuclideanLin_kerProj]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin A)
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace_fin] at hrn; omega

private lemma starProjection_congr {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {U V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))} (h : U = V) :
    U.starProjection = V.starProjection := by subst h; rfl

/-- Uniqueness characterization of `kerProj A`: `P = kerProj A` if and only if `P` is Hermitian,
idempotent, and `range (Matrix.toEuclideanLin P) = ker (Matrix.toEuclideanLin A)`. -/
theorem eq_kerProj_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {A P : Matrix (Fin n) (Fin n) 𝕜} :
    P = kerProj A ↔
      P.IsHermitian ∧ IsIdempotentElem P ∧
        LinearMap.range (Matrix.toEuclideanLin P) = LinearMap.ker (Matrix.toEuclideanLin A) := by
  refine ⟨fun h ↦ h ▸ ⟨isHermitian_kerProj A, isIdempotentElem_kerProj A,
    range_toEuclideanLin_kerProj A⟩, fun ⟨hH, hI, hR⟩ ↦ ?_⟩
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜))
  have hPL := toEuclideanCLM_mem_projectorLocus_iff.mpr ⟨hH, hI, rfl⟩
  rw [TauCeti.finiteGrassmannian.mem_projectorLocus_iff] at hPL
  obtain ⟨_, hproj⟩ := isStarProjection_iff_eq_starProjection_range.mp ⟨hPL.1, hPL.2.1⟩
  have hlin : LinearMap.range (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) P).toLinearMap =
      LinearMap.ker (Matrix.toEuclideanLin A) := by
    rwa [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact hproj.trans ((starProjection_congr hlin).trans (toEuclideanCLM_kerProj A).symm)

/-- For any rank-deficient nonzero `A : Matrix (Fin n) (Fin n) 𝕜`, `kerProj A` belongs to
`orthProjSetK 𝕜 n`. -/
theorem kerProj_mem_orthProjSetK {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA0 : A ≠ 0) (hrank : A.rank < n) : kerProj A ∈ orthProjSetK 𝕜 n := by
  have hpos : 0 < A.rank := rank_pos_iff_ne_zero.mpr hA0
  have hrk := rank_kerProj A
  exact ⟨isHermitian_kerProj A, isIdempotentElem_kerProj A,
    rank_pos_iff_ne_zero.mp (by omega), by omega⟩

/-- For any Hermitian idempotent matrix `P`, `kerProj P = 1 - P`. -/
theorem kerProj_of_isHermitian_isIdempotentElem {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) 𝕜} (hH : P.IsHermitian) (hI : IsIdempotentElem P) :
    kerProj P = 1 - P := by
  symm; rw [eq_kerProj_iff]; refine ⟨Matrix.isHermitian_one.sub hH, hI.one_sub, ?_⟩
  ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.toLpLin_apply]
  refine ⟨?_, fun hx ↦ ⟨x, ?_⟩⟩
  · rintro ⟨y, rfl⟩; ext i
    have hy : P *ᵥ ((1 - P) *ᵥ y.ofLp) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hI.eq,
        sub_self]
    exact congrFun hy i
  · ext i
    have hx' : P *ᵥ x.ofLp = 0 :=
      funext fun k ↦ congrArg (fun v : EuclideanSpace 𝕜 (Fin n) ↦ v k) hx
    simp [Matrix.sub_mulVec, Matrix.one_mulVec, hx']

/-- On `orthProjSetK 𝕜 n`, `kerProj P = 1 - P`. -/
theorem kerProj_of_mem_orthProjSetK {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {P : Matrix (Fin n) (Fin n) 𝕜}
    (hP : P ∈ orthProjSetK 𝕜 n) : kerProj P = 1 - P :=
  kerProj_of_isHermitian_isIdempotentElem hP.1 hP.2.1

private def coordSubspace (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (S : Set (Fin n)) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) where
  carrier := {x : EuclideanSpace 𝕜 (Fin n) | ∀ j ∉ S, x j = 0}
  add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hx j hj := by simp [hx j hj]
private lemma mem_coordSubspace_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {S : Set (Fin n)}
    {x : EuclideanSpace 𝕜 (Fin n)} : x ∈ coordSubspace 𝕜 S ↔ ∀ j ∉ S, x j = 0 := Iff.rfl

private lemma finrank_coordSubspace (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (S : Set (Fin n)) :
    finrank 𝕜 (coordSubspace 𝕜 S) = S.ncard := by
  classical
  let e : coordSubspace 𝕜 S ≃ₗ[𝕜] (S → 𝕜) :=
    { toFun := fun x s ↦ x.1 s.1
      invFun := fun f ↦ ⟨WithLp.toLp 2 (fun j ↦ if hj : j ∈ S then f ⟨j, hj⟩ else 0),
        fun j hj ↦ by simp [hj]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ Subtype.ext <| PiLp.ext fun j ↦ by
        by_cases hj : j ∈ S <;> simp [hj, x.2 j]
      right_inv := fun f ↦ funext fun s ↦ by simp [s.2] }
  rw [e.finrank_eq, Module.finrank_pi, Set.ncard_eq_toFinset_card', Set.toFinset_card]

private lemma coordSubspace_orthogonal (𝕜 : Type*) [RCLike 𝕜] {n : ℕ} (S : Set (Fin n)) :
    (coordSubspace 𝕜 S)ᗮ = coordSubspace 𝕜 (Set.univ \ S) := by
  ext y; rw [Submodule.mem_orthogonal, mem_coordSubspace_iff]
  refine ⟨fun hy j hj ↦ ?_, fun hy x hx ↦ ?_⟩
  · have hjS : j ∈ S := by by_contra hnot; exact hj ⟨Set.mem_univ j, hnot⟩
    have he : EuclideanSpace.single j (1 : 𝕜) ∈ coordSubspace 𝕜 S := fun k hk ↦ by
      have hkj : k ≠ j := fun h ↦ hk (h ▸ hjS)
      simp [EuclideanSpace.single, hkj]
    simpa [PiLp.inner_apply, EuclideanSpace.single, Pi.single_apply] using
      hy (EuclideanSpace.single j (1 : 𝕜)) he
  · rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjS : j ∈ S
    · simp [hy j fun h ↦ h.2 hjS]
    · simp [hx j hjS]

private lemma linearIndepOn_cols_iff_disjoint_ker_mulVecLin {𝕜 m n : Type*} [Field 𝕜] [Fintype n]
    {A : Matrix m n 𝕜} {S : Set n} :
    LinearIndepOn 𝕜 (fun j i ↦ A i j) S ↔
      ∀ x : n → 𝕜, x ∈ LinearMap.ker A.mulVecLin → (∀ j ∉ S, x j = 0) → x = 0 := by
  classical
  let _ : Fintype S := Set.toFinite S |>.fintype
  change LinearIndependent 𝕜 (fun (s : S) i ↦ A i s.1) ↔ _
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun hli x hx hsupp ↦ ?_, fun h g hg s ↦ ?_⟩
  · have hsum : ∑ s : S, x s.1 • (fun i ↦ A i s.1) = 0 := by
      ext i; have hxi := congrFun hx i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hxi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hxi, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : n ↦ j ∈ S)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : n ↦ j ∉ S), A i j * x j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hsupp j (Finset.mem_filter.mp hj).2, mul_zero]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun (s : S) _ ↦ s.1)
        (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ s.1, s.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ mul_comm _ _)
    ext j; by_cases hj : j ∈ S
    · exact hli (fun s ↦ x s.1) hsum ⟨j, hj⟩
    · exact hsupp j hj
  · let x : n → 𝕜 := fun j ↦ if hj : j ∈ S then g ⟨j, hj⟩ else 0
    have hx_ker : x ∈ LinearMap.ker A.mulVecLin := by
      ext i; have hgi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgi
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← hgi, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : n ↦ j ∈ S)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : n ↦ j ∉ S), A i j * x j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [x, (Finset.mem_filter.mp hj).2]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.mp hj).2⟩ : S))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun t _ ↦ ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ t.1, t.2⟩, rfl⟩)
        (fun j hj ↦ by simp [x, (Finset.mem_filter.mp hj).2, mul_comm])
    have hx0 := h x hx_ker fun j hj ↦ by simp [x, hj]
    simpa [x, s.2] using congrFun hx0 s.1

/-- Two matrices `A : Matrix m₁ n 𝕜` and `B : Matrix m₂ n 𝕜` over a field `𝕜` (`[Fintype n]`) with
the same right kernel `ker A.mulVecLin = ker B.mulVecLin` represent the exact same column matroid.
-/
theorem colMatroid_eq_of_ker_mulVecLin_eq {𝕜 m₁ m₂ n : Type*} [Field 𝕜] [Fintype n]
    {A : Matrix m₁ n 𝕜} {B : Matrix m₂ n 𝕜}
    (hker : LinearMap.ker A.mulVecLin = LinearMap.ker B.mulVecLin) :
    colMatroid A = colMatroid B := by
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  rw [colMatroid_indep_iff, colMatroid_indep_iff, linearIndepOn_cols_iff_disjoint_ker_mulVecLin,
    linearIndepOn_cols_iff_disjoint_ker_mulVecLin, hker]

/-- Two matrices over an `RCLike` field `𝕜` with the same Euclidean kernel represent the same
column matroid. -/
theorem colMatroid_eq_of_ker_toEuclideanLin_eq {𝕜 : Type*} [RCLike 𝕜] {m₁ m₂ n : ℕ}
    {A : Matrix (Fin m₁) (Fin n) 𝕜} {B : Matrix (Fin m₂) (Fin n) 𝕜}
    (hker : LinearMap.ker (Matrix.toEuclideanLin A) = LinearMap.ker (Matrix.toEuclideanLin B)) :
    colMatroid A = colMatroid B := by
  refine colMatroid_eq_of_ker_mulVecLin_eq ?_; ext x
  simpa [LinearMap.mem_ker, Matrix.toLpLin_apply, WithLp.toLp_eq_zero] using
    SetLike.ext_iff.mp hker (WithLp.toLp 2 x)

private lemma linearIndepOn_cols_iff_disjoint_coordSubspace {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) 𝕜} {S : Set (Fin n)} :
    LinearIndepOn 𝕜 (fun j i ↦ M i j) S ↔
      Disjoint (LinearMap.ker (Matrix.toEuclideanLin M)) (coordSubspace 𝕜 S) := by
  rw [linearIndepOn_cols_iff_disjoint_ker_mulVecLin, Submodule.disjoint_def]
  refine ⟨fun h x hxM hxS ↦ ?_, fun h x hxM hxS ↦ ?_⟩
  · have hx' : x.ofLp ∈ LinearMap.ker M.mulVecLin := by
      simpa [LinearMap.mem_ker, Matrix.toLpLin_apply, WithLp.toLp_eq_zero] using hxM
    exact PiLp.ext (congrFun (h x.ofLp hx' hxS))
  · have hx' : WithLp.toLp 2 x ∈ LinearMap.ker (Matrix.toEuclideanLin M) := by
      simpa [LinearMap.mem_ker, Matrix.toLpLin_apply, WithLp.toLp_eq_zero] using hxM
    exact congrArg WithLp.ofLp (h (WithLp.toLp 2 x) hx' hxS)

private lemma disjoint_orthogonal_of_disjoint_of_finrank_add_eq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {K C : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hdisj : Disjoint K C)
    (hsum : finrank 𝕜 K + finrank 𝕜 C = n) : Disjoint Kᗮ Cᗮ := by
  have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq K C
  rw [hdisj.eq_bot, finrank_bot, add_zero, hsum] at hsup_inf
  have hsup : K ⊔ C = ⊤ := Submodule.eq_top_of_finrank_eq
    (hsup_inf.trans (finrank_euclideanSpace_fin (𝕜 := 𝕜) (n := n)).symm)
  rw [Submodule.disjoint_def]; intro x hxK hxC
  obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : x ∈ K ⊔ C)
  have h0 : ⟪k + c, k + c⟫_𝕜 = 0 := by
    rw [inner_add_left, hxK k hk, hxC c hc, add_zero]
  exact inner_self_eq_zero.mp h0

/-- For every `n × n` matrix `A` over `𝕜` (`[RCLike 𝕜]`), the column matroid of the orthogonal
projection `kerProj A` onto `ker A` equals the Gale dual `(colMatroid A)✶` of `colMatroid A`. -/
theorem colMatroid_kerProj_eq_dual {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) : colMatroid (kerProj A) = (colMatroid A)✶ := by
  refine Matroid.ext_isBase rfl fun B _ ↦ ?_
  rw [Matroid.dual_isBase_iff (Set.subset_univ B), colMatroid_ground,
    colMatroid_isBase_iff_ncard, colMatroid_isBase_iff_ncard,
    linearIndepOn_cols_iff_disjoint_coordSubspace, linearIndepOn_cols_iff_disjoint_coordSubspace,
    ker_toEuclideanLin_kerProj, rank_kerProj]
  have hcard_split : B.ncard + (Set.univ \ B).ncard = n := by
    rw [← Set.ncard_union_eq disjoint_sdiff_right (Set.toFinite B) (Set.toFinite _),
      Set.union_sdiff_cancel (Set.subset_univ B), Set.ncard_univ, Nat.card_fin]
  have hle : A.rank ≤ n := A.rank_le_width
  have hfinK : finrank 𝕜 ↥(LinearMap.ker (Matrix.toEuclideanLin A)) = n - A.rank := by
    rw [← range_toEuclideanLin_kerProj, ← Matrix.rank_eq_finrank_range_toEuclideanLin, rank_kerProj]
  refine ⟨fun ⟨hdisj, hBcard⟩ ↦ ?_, fun ⟨hdisj, hCcard⟩ ↦ ?_⟩
  · have hfinKorth : finrank 𝕜 ↥(LinearMap.ker (Matrix.toEuclideanLin A))ᗮ = A.rank := by
      have h := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker (Matrix.toEuclideanLin A))
      rw [hfinK, finrank_euclideanSpace_fin] at h; omega
    have hd := disjoint_orthogonal_of_disjoint_of_finrank_add_eq hdisj
      (by rw [hfinKorth, finrank_coordSubspace, hBcard]; omega)
    rw [Submodule.orthogonal_orthogonal, coordSubspace_orthogonal] at hd
    exact ⟨hd, by omega⟩
  · have hd := disjoint_orthogonal_of_disjoint_of_finrank_add_eq hdisj
      (by rw [hfinK, finrank_coordSubspace, hCcard]; omega)
    rw [coordSubspace_orthogonal, Set.sdiff_sdiff_right_self, inf_eq_right.mpr (Set.subset_univ B)]
      at hd
    exact ⟨hd, by omega⟩

/-- The Naimark complement map `naimarkMapK 𝕜 n` on `orthProjSetK 𝕜 n` sends every orthogonal
projection `P` to a matrix whose column matroid is the Gale dual `(colMatroid P.1)✶`. -/
theorem colMatroid_naimarkMapK {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (P : orthProjSetK 𝕜 n) :
    colMatroid (naimarkMapK 𝕜 n P).1 = (colMatroid P.1)✶ := by
  rw [coe_naimarkMapK, ← kerProj_of_mem_orthProjSetK P.2, colMatroid_kerProj_eq_dual]
/-- The real Naimark complement map `naimarkMap n` on `orthProjSet n` is Gale: the column matroid of
`naimarkMap n P` equals `(colMatroid P.1)✶`. -/
theorem colMatroid_naimarkMap {n : ℕ} (P : orthProjSet n) :
    colMatroid (naimarkMap n P).1 = (colMatroid P.1)✶ := colMatroid_naimarkMapK P

/-- If `M` is the matroid represented by the column vectors of a rank-deficient nonzero matrix
`A : Matrix (Fin n) (Fin n) ℝ`, then its Gale dual `M✶` is represented by the column vectors of the
`n × n` orthogonal projection `kerProj A` onto `ker A`. -/
theorem galeDual_eq_colMatroid_kerProj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA0 : A ≠ 0) (hrank : A.rank < n) {M : Matroid (Fin n)} (hM : M = colMatroid A) :
    M✶ = colMatroid (kerProj A) := by
  let Q : orthProjSet n := ⟨kerProj A, kerProj_mem_orthProjSetK hA0 hrank⟩
  let P : orthProjSet n := naimarkMap n Q
  have hkerP : LinearMap.ker (Matrix.toEuclideanLin P.1) =
      LinearMap.ker (Matrix.toEuclideanLin A) := by
    have hPeq : P.1 = kerProj Q.1 := (kerProj_of_mem_orthProjSetK Q.2).symm
    rw [hPeq, ker_toEuclideanLin_kerProj, ker_toEuclideanLin_kerProj,
      Submodule.orthogonal_orthogonal]
  have hcolP : colMatroid P.1 = M :=
    (colMatroid_eq_of_ker_toEuclideanLin_eq hkerP).trans hM.symm
  have hNP : naimarkMap n P = Q := involutive_naimarkMapK ℝ n Q
  have hN := colMatroid_naimarkMap P
  rw [hNP, hcolP] at hN; exact hN.symm

/-- For any matrix `F : Matrix (Fin d) (Fin n) 𝕜` over `[RCLike 𝕜]`, `Fᴴ * F` and `F` have the same
kernel and therefore represent the same column matroid. -/
theorem colMatroid_conjTranspose_mul_self {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ}
    (F : Matrix (Fin d) (Fin n) 𝕜) : colMatroid (Fᴴ * F) = colMatroid F := by
  refine colMatroid_eq_of_ker_mulVecLin_eq ?_; ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]⟩
  have hin : ⟪Matrix.toEuclideanLin F (WithLp.toLp 2 x),
      Matrix.toEuclideanLin F (WithLp.toLp 2 x)⟫_𝕜 = 0 := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    have h0 : Matrix.toEuclideanLin (Fᴴ * F) (WithLp.toLp 2 x) = 0 := by
      ext i; exact congrFun h i
    rw [h0, inner_zero_right]
  exact congrArg WithLp.ofLp (inner_self_eq_zero.mp hin)

/-- For any real matrix `F : Matrix (Fin d) (Fin n) ℝ`, `Fᵀ * F` and `F` represent the same column
matroid. -/
theorem colMatroid_transpose_mul_self {d n : ℕ} (F : Matrix (Fin d) (Fin n) ℝ) :
    colMatroid (Fᵀ * F) = colMatroid F := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using colMatroid_conjTranspose_mul_self F

/-- Row Naimark complementary Parseval frames `F` and `G` represent Gale-dual column matroids. -/
theorem IsRowNaimarkComplement.colMatroid_eq_dual {d n : ℕ} {hd : d ≤ n}
    {F : Matrix (Fin d) (Fin n) ℝ} {G : Matrix (Fin (n - d)) (Fin n) ℝ}
    (h : IsRowNaimarkComplement hd F G) : colMatroid G = (colMatroid F)✶ := by
  obtain ⟨hF, _, hN⟩ := isRowNaimarkComplement_iff_gram.mp h
  rw [Matrix.isNaimarkComplement_iff, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_one, one_smul] at hN
  have hP := gram_mem_orthProjRankSet_of_stiefel hF
  rw [← colMatroid_transpose_mul_self G, hN,
    ← kerProj_of_isHermitian_isIdempotentElem hP.1 hP.2.1, colMatroid_kerProj_eq_dual,
    colMatroid_transpose_mul_self]

end MatroidAndKerProj

end Papers.arxiv_2504_09534
