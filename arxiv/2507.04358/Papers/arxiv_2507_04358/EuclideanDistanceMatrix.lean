module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Y. Alfakih, "A note on Global
   Positioning System (GPS) and Euclidean distance matrices", arXiv:2507.04358 (v1),
   https://arxiv.org/abs/2507.04358. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04358.Defs

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Euclidean Distance Matrices, Gale Duality, and General GPS Reductions

This module develops the Euclidean distance matrix (EDM) characterizations, centered configuration
and Moore–Penrose pseudoinverse identities, Gale space duality, and general `n`-satellite bordered
matrix and nonlinear least-squares reductions for A. Y. Alfakih, *"A Note on Global Positioning
System (GPS) and Euclidean Distance Matrices"* (`arXiv:2507.04358v1`), in Lean with standard
axioms.

## Main declarations

- `IsEDM.isSymm`, `IsEDM.diag_eq_zero`, `IsEDM.apply_nonneg`, `isEDM_reindex_iff`,
  `isEDMOfEmbeddingDim_reindex_iff`: basic structural and reindexing invariance properties of EDMs.
- `distMatrix_eq_vecMulVec_sub_two_gramMatrix`, `centeringMatrix_distMatrix_eq`,
  `embeddingDim_distMatrix`, `isEDMOfEmbeddingDim_iff_isEDM_and_embeddingDim`,
  `exists_isCenteredSpanningConfig_of_isEDMOfEmbeddingDim`, `le_pred_of_affineSpan_eq_top`,
  `isEDMOfEmbeddingDim_distMatrix_of_affineSpan_eq_top`: double centering, affine-dimension
  well-definedness, and existence of origin-centered spanning configurations in `ℝ^r`.
- `posSemidef_transpose_mul_self_iff`, `rank_transpose_mul_self`,
  `posSemidef_mul_transpose_self_iff`, `rank_mul_transpose_self`,
  `posSemidef_transpose_mul_self_iff_of_isUnit`, `rank_transpose_mul_self_of_isUnit`: orthogonal
  and nonsingular congruence invariance of positive semidefiniteness and rank.
- `isEDM_iff_posSemidef_neg_helmert`, `embeddingDim_eq_rank_neg_helmert`,
  `isEDMOfEmbeddingDim_iff_projectedGram`, `isEDMOfEmbeddingDim_augmentedEDM_iff`,
  `isEDM_augmentedEDM_iff`: Schoenberg–Young–Householder and bordered `(n + 1) × (n + 1)` EDM
  characterizations.
- `rank_configMatrix`, `posDef_transpose_mul_configMatrix`,
  `gramMatrix_eq_neg_half_centeringMatrix`, `projectedGram_distMatrix_eq`,
  `gramMatrix_eq_helmert_projectedGram`, `pinv_gramMatrix_eq_helmert`,
  `pinv_gramMatrix_eq_configMatrix`: configuration, Gram, and Moore–Penrose identities.
- `finrank_galeSpace`, `exists_isGaleMatrix`, `IsGaleMatrix.transpose_mulVec_eq_zero_iff`,
  `exists_eq_configMatrix_mulVec_add_smul_onesVec_of_card_eq`,
  `isGaleMatrix_helmert_mul_of_ker_projectedGram`,
  `IsProjectedGramEigenbasis.isGaleMatrix_helmert_mul`: Gale space dimension, column-space duality,
  and Gale matrices from the kernel of the projected Gram matrix.
- `isSelfConsistent_iff_edmBorderMatrix`, `helmertOrthogonal_conj_edmBorderMatrix_eq_raw`,
  `one_div_card_smul_distMatrix_mulVec_onesVec`, `dotProduct_onesVec_distMatrix_mulVec_onesVec_div`,
  `helmertBorderRaw_eq_helmertBorderMatrix`, `helmertOrthogonal_conj_edmBorderMatrix`,
  `isSelfConsistent_iff_helmertBorderMatrix`, `isOptimalGPS_iff_isOptimalBorderGPS`,
  `eq_of_forall_norm_sub_sq_eq`, `isSelfConsistent_distMatrix_iff_exists_point`,
  `isOptimalNLP_iff_isOptimalGPS`: general `n`-satellite Helmert-bordered reformulation, unique
  geometric range realization, and equivalence with unconstrained nonlinear least squares.

## Source correspondence

Corresponds to Sections 1, 2, and the general-`n` portion of Section 3 in
`gps.tex` (`arXiv:2507.04358v1`):
- Lines 179–188 (`\label{prob1}`, `\label{nlp}`): `eq_of_forall_norm_sub_sq_eq`,
  `isSelfConsistent_distMatrix_iff_exists_point`, `gpsObjective_toLp_norm_sub_sq_eq_nlpObjective`,
  `isOptimalNLP_iff_isOptimalGPS`.
- Lines 205–258 (`\label{defP}`, `\label{pe}`, `\label{defVQ}`, `\label{EDMthmV}`,
  `\label{EDMthmX}`): `centeringMatrix_distMatrix_eq`, `embeddingDim_distMatrix`,
  `exists_isCenteredSpanningConfig_of_isEDMOfEmbeddingDim`, `isEDM_iff_posSemidef_neg_helmert`,
  `isEDMOfEmbeddingDim_iff_projectedGram`, `isEDMOfEmbeddingDim_augmentedEDM_iff`.
- Lines 260–304 (`\label{defB}`, `\label{defBi}`, `\label{DB}`, `\label{BD}`, `\label{defZ}`,
  `\label{VU}`): `distMatrix_eq_vecMulVec_sub_two_gramMatrix`,
  `gramMatrix_eq_neg_half_centeringMatrix`, `pinv_gramMatrix_eq_helmert`,
  `pinv_gramMatrix_eq_configMatrix`, `finrank_galeSpace`,
  `IsGaleMatrix.transpose_mulVec_eq_zero_iff`, `isGaleMatrix_helmert_mul_of_ker_projectedGram`.
- Lines 308–358 (`\label{np1EDM}`, `\label{matX}`, `\label{mat1}`, `\label{mat2}`,
  `\label{prob11}`): `isSelfConsistent_iff_edmBorderMatrix`,
  `helmertOrthogonal_conj_edmBorderMatrix_eq_raw`, `one_div_card_smul_distMatrix_mulVec_onesVec`,
  `helmertOrthogonal_conj_edmBorderMatrix`, `isSelfConsistent_iff_helmertBorderMatrix`,
  `isOptimalGPS_iff_isOptimalBorderGPS`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_04358

private lemma conjTranspose_real {α β : Type*} (A : Matrix α β ℝ) : Aᴴ = Aᵀ := by ext i j; simp

private lemma helmert_one_le {n : ℕ} {V : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hV : IsHelmertSubmatrix V) : 1 ≤ n := (isHelmertSubmatrix_iff.mp hV).1

private lemma helmert_transpose_mul_centering {n : ℕ} {V : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hV : IsHelmertSubmatrix V) : Vᵀ * centeringMatrix n = Vᵀ := by
  rw [← hV.mul_transpose, ← Matrix.mul_assoc, hV.transpose_mul_self, Matrix.one_mul]

private lemma centering_mul_helmert {n : ℕ} {V : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hV : IsHelmertSubmatrix V) : centeringMatrix n * V = V := by
  rw [← hV.mul_transpose, Matrix.mul_assoc, hV.transpose_mul_self, Matrix.mul_one]

/-! ### Basic Euclidean distance matrix properties, reindexing, and double centering -/

/-- Every Euclidean distance matrix is symmetric. -/
theorem IsEDM.isSymm {ι : Type*} {D : Matrix ι ι ℝ} (hD : IsEDM D) : D.IsSymm := by
  rw [isEDM_iff] at hD; rcases hD with ⟨_, p, rfl⟩; exact isSymm_distMatrix p

/-- Every diagonal entry of a Euclidean distance matrix vanishes. -/
theorem IsEDM.diag_eq_zero {ι : Type*} {D : Matrix ι ι ℝ} (hD : IsEDM D) (i : ι) :
    D i i = 0 := by
  rw [isEDM_iff] at hD; rcases hD with ⟨_, p, rfl⟩; exact distMatrix_apply_self p i

/-- Every entry of a Euclidean distance matrix is nonnegative. -/
theorem IsEDM.apply_nonneg {ι : Type*} {D : Matrix ι ι ℝ} (hD : IsEDM D) (i j : ι) :
    0 ≤ D i j := by
  rw [isEDM_iff] at hD; rcases hD with ⟨_, p, rfl⟩; exact distMatrix_nonneg p i j

/-- Simultaneous row-and-column reindexing of `distMatrix p` along `e : ι ≃ κ` coincides with
`distMatrix (p ∘ e.symm)`. -/
theorem distMatrix_reindex {ι κ : Type*} {r : ℕ} (e : ι ≃ κ)
    (p : ι → EuclideanSpace ℝ (Fin r)) :
    Matrix.reindex e e (distMatrix p) = distMatrix (p ∘ e.symm) := by
  ext i j; simp [Function.comp_apply]

/-- Simultaneous row-and-column reindexing preserves the Euclidean distance matrix property. -/
theorem isEDM_reindex_iff {ι κ : Type*} (e : ι ≃ κ) {D : Matrix ι ι ℝ} :
    IsEDM (Matrix.reindex e e D) ↔ IsEDM D := by
  simp only [isEDM_iff]
  refine ⟨fun ⟨m, q, hq⟩ ↦ ⟨m, q ∘ e, ?_⟩,
    fun ⟨m, p, hp⟩ ↦ hp ▸ ⟨m, p ∘ e.symm, distMatrix_reindex e p⟩⟩
  ext i j
  simpa [Function.comp_apply] using congr_fun (congr_fun hq (e i)) (e j)

/-- Simultaneous row-and-column reindexing preserves the Euclidean distance matrix property and
its affine embedding dimension. -/
theorem isEDMOfEmbeddingDim_reindex_iff {ι κ : Type*} (e : ι ≃ κ) {D : Matrix ι ι ℝ} {r : ℕ} :
    IsEDMOfEmbeddingDim (Matrix.reindex e e D) r ↔ IsEDMOfEmbeddingDim D r := by
  simp only [isEDMOfEmbeddingDim_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, q, hq, hr⟩
    refine ⟨m, q ∘ e, ?_, by rwa [e.surjective.range_comp]⟩
    ext i j
    simpa [Function.comp_apply] using congr_fun (congr_fun hq (e i)) (e j)
  · rintro ⟨m, p, rfl, hr⟩
    exact ⟨m, p ∘ e.symm, distMatrix_reindex e p, by rwa [e.symm.surjective.range_comp]⟩

/-- Algebraic expansion `D = diag(B) eᵀ + e diag(B)ᵀ - 2 B` relating the squared-distance matrix
`distMatrix p` of any point configuration `p` to its Gram matrix `gramMatrix p`. -/
theorem distMatrix_eq_vecMulVec_sub_two_gramMatrix {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) :
    distMatrix p =
      Matrix.vecMulVec (Matrix.diag (gramMatrix p)) (onesVec n) +
        Matrix.vecMulVec (onesVec n) (Matrix.diag (gramMatrix p)) -
        (2 : ℝ) • gramMatrix p := by
  ext i j
  simp only [distMatrix_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    diag_gramMatrix_apply, onesVec_apply, Matrix.smul_apply, gramMatrix_apply, smul_eq_mul,
    norm_sub_sq_real]
  ring

private lemma distMatrix_sub_const {ι : Type*} {m : ℕ} (p : ι → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m)) :
    distMatrix (fun i ↦ p i - c) = distMatrix p := by
  ext i j; simp [sub_sub_sub_cancel_right]

private lemma vectorSpan_range_sub_const {ι : Type*} {m : ℕ} (p : ι → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m)) :
    vectorSpan ℝ (Set.range fun i ↦ p i - c) = vectorSpan ℝ (Set.range p) := by
  rcases isEmpty_or_nonempty ι with _ | hι
  · simp [Set.range_eq_empty]
  · exact
      match hι with
      | Nonempty.intro i₀ => by
        rw [vectorSpan_range_eq_span_range_vsub_right ℝ (fun i ↦ p i - c) i₀,
          vectorSpan_range_eq_span_range_vsub_right ℝ p i₀]
        simp [vsub_eq_sub, sub_sub_sub_cancel_right]

private lemma sum_sub_centroid_eq_zero {n m : ℕ} (hn : 1 ≤ n)
    (p : Fin n → EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin n, (p i - (1 / (n : ℝ)) • ∑ k : Fin n, p k) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hn0, one_smul, sub_self]

private lemma sum_points_eq_zero_of_configMatrix_transpose_mulVec {n m : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin m)} (hq : (configMatrix q)ᵀ *ᵥ onesVec n = 0) :
    ∑ i : Fin n, q i = 0 := by
  ext j
  have hj := congr_fun hq j
  rw [mulVec_configMatrix_transpose] at hj
  simpa [onesVec_apply] using hj

private lemma configMatrix_transpose_mulVec_of_sum_eq_zero {n m : ℕ}
    {q : Fin n → EuclideanSpace ℝ (Fin m)} (hq : ∑ i : Fin n, q i = 0) :
    (configMatrix q)ᵀ *ᵥ onesVec n = 0 := by
  ext j
  rw [mulVec_configMatrix_transpose]
  simpa [onesVec_apply] using congr_fun (congr_arg WithLp.ofLp hq) j

private lemma span_range_eq_vectorSpan_of_sum_eq_zero {n m : ℕ} (hn : 1 ≤ n)
    {q : Fin n → EuclideanSpace ℝ (Fin m)} (hq : ∑ i : Fin n, q i = 0) :
    Submodule.span ℝ (Set.range q) = vectorSpan ℝ (Set.range q) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : q i = (1 / (n : ℝ)) • ∑ k : Fin n, (q i -ᵥ q k) := by
      simp only [vsub_eq_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, hq, sub_zero]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hn0, one_smul]
    rw [hi]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
      vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self k))
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self i))
      (Submodule.subset_span (Set.mem_range_self j))

private lemma rank_configMatrix_eq_finrank_span_range {n m : ℕ}
    (q : Fin n → EuclideanSpace ℝ (Fin m)) :
    (configMatrix q).rank = Module.finrank ℝ (Submodule.span ℝ (Set.range q)) := by
  rw [(configMatrix q).rank_eq_finrank_span_row]
  let e : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] (Fin m → ℝ) := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
  have hrow : Set.range (configMatrix q).row = e.toLinearMap '' Set.range q := by
    ext v
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, funext fun j ↦ by simpa [e] using congr_fun hi j⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, funext fun j ↦ by simpa [e] using congr_fun hi j⟩⟩
  rw [hrow, ← LinearMap.map_span e.toLinearMap]
  exact LinearEquiv.finrank_map_eq e (Submodule.span ℝ (Set.range q))

private lemma rank_gramMatrix_eq_finrank_span_range {n m : ℕ}
    (q : Fin n → EuclideanSpace ℝ (Fin m)) :
    (gramMatrix q).rank = Module.finrank ℝ (Submodule.span ℝ (Set.range q)) := by
  rw [gramMatrix_def, ← conjTranspose_real, Matrix.rank_self_mul_conjTranspose,
    rank_configMatrix_eq_finrank_span_range]

/-- Double centering of a squared-distance matrix `distMatrix p` recovers the centered Gram matrix
of `i ↦ p i - c` with centroid `c = (1 / n) • ∑ k, p k`. -/
theorem centeringMatrix_distMatrix_eq {n m : ℕ} (hn : 1 ≤ n)
    (p : Fin n → EuclideanSpace ℝ (Fin m)) :
    - (1 / 2 : ℝ) • (centeringMatrix n * distMatrix p * centeringMatrix n) =
      gramMatrix (fun i ↦ p i - (1 / (n : ℝ)) • ∑ k : Fin n, p k) := by
  let c : EuclideanSpace ℝ (Fin m) := (1 / (n : ℝ)) • ∑ k : Fin n, p k
  let q : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦ p i - c
  have hPTe : (configMatrix q)ᵀ *ᵥ onesVec n = 0 :=
    configMatrix_transpose_mulVec_of_sum_eq_zero (sum_sub_centroid_eq_zero hn p)
  have hBe : gramMatrix q *ᵥ onesVec n = 0 := by
    rw [gramMatrix_def, ← Matrix.mulVec_mulVec, hPTe, Matrix.mulVec_zero]
  have hJe : centeringMatrix n *ᵥ onesVec n = 0 := centeringMatrix_mulVec_onesVec hn
  have hJsymm : (centeringMatrix n)ᵀ = centeringMatrix n := (isSymm_centeringMatrix n).eq
  have hBsymm : (gramMatrix q)ᵀ = gramMatrix q := (isSymm_gramMatrix q).eq
  have hvec_right (u : Fin n → ℝ) : Matrix.vecMulVec u (onesVec n) * centeringMatrix n = 0 := by
    ext i j
    have hj := congr_fun hJe j
    have hsum : ∑ k : Fin n, centeringMatrix n k j = 0 := by
      rw [Finset.sum_congr rfl fun k _ ↦ (isSymm_centeringMatrix n).apply j k]
      simpa [Matrix.mulVec, dotProduct] using hj
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, ← Finset.mul_sum, hsum]
  have hvec_left (u : Fin n → ℝ) : centeringMatrix n * Matrix.vecMulVec (onesVec n) u = 0 := by
    ext i j
    have hsum : ∑ k : Fin n, centeringMatrix n i k = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun hJe i
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, ← Finset.sum_mul, hsum]
  have hJB : centeringMatrix n * gramMatrix q = gramMatrix q := by
    rw [centeringMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    have heB : Matrix.vecMulVec (onesVec n) (onesVec n) * gramMatrix q = 0 := by
      ext i j
      have hsum : ∑ k : Fin n, gramMatrix q k j = 0 := by
        rw [Finset.sum_congr rfl fun k _ ↦ (isSymm_gramMatrix q).apply j k]
        simpa [Matrix.mulVec, dotProduct] using congr_fun hBe j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, onesVec_apply, one_mul, hsum,
        Matrix.zero_apply]
    rw [heB, smul_zero, sub_zero]
  have hBJ : gramMatrix q * centeringMatrix n = gramMatrix q := by
    rw [← hBsymm, ← hJsymm, ← Matrix.transpose_mul, hJB, hBsymm]
  rw [← distMatrix_sub_const p c, distMatrix_eq_vecMulVec_sub_two_gramMatrix q]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.mul_assoc (centeringMatrix n) _ (centeringMatrix n), hvec_right, Matrix.mul_zero,
    hvec_left, Matrix.zero_mul, add_zero, zero_sub, hJB, hBJ, smul_neg, smul_smul]
  have hnum : - ((- (1 / 2 : ℝ) * 2) • gramMatrix q) = gramMatrix q := by
    rw [show (- (1 / 2 : ℝ) * 2) = -1 by norm_num, neg_one_smul, neg_neg]
  exact hnum

/-- For `1 ≤ n`, the algebraic embedding dimension `embeddingDim (distMatrix p)` equals the affine
dimension `Module.finrank ℝ (vectorSpan ℝ (Set.range p))`, independent of the ambient dimension and
choice of generating points. -/
theorem embeddingDim_distMatrix {n m : ℕ} (hn : 1 ≤ n)
    (p : Fin n → EuclideanSpace ℝ (Fin m)) :
    embeddingDim (distMatrix p) = Module.finrank ℝ (vectorSpan ℝ (Set.range p)) := by
  rw [embeddingDim_def, centeringMatrix_distMatrix_eq hn p, rank_gramMatrix_eq_finrank_span_range,
    span_range_eq_vectorSpan_of_sum_eq_zero hn (sum_sub_centroid_eq_zero hn p),
    vectorSpan_range_sub_const]

/-- For `1 ≤ n`, `D` is a Euclidean distance matrix of embedding dimension `r` if and only if `D`
is an EDM and `embeddingDim D = r`. -/
theorem isEDMOfEmbeddingDim_iff_isEDM_and_embeddingDim {n r : ℕ} (hn : 1 ≤ n)
    {D : Matrix (Fin n) (Fin n) ℝ} :
    IsEDMOfEmbeddingDim D r ↔ IsEDM D ∧ embeddingDim D = r := by
  rw [isEDMOfEmbeddingDim_iff, isEDM_iff]
  exact ⟨fun ⟨m, p, hp, hr⟩ ↦ ⟨⟨m, p, hp⟩, hp ▸ (embeddingDim_distMatrix hn p).trans hr⟩,
    fun ⟨⟨m, p, hp⟩, hr⟩ ↦ ⟨m, p, hp, (embeddingDim_distMatrix hn p).symm.trans (hp ▸ hr)⟩⟩

/-- Every Euclidean distance matrix `D` of embedding dimension `r` on `Fin n` (`1 ≤ n`) admits an
origin-centered affinely spanning generating configuration `p : Fin n → EuclideanSpace ℝ (Fin r)`.
-/
theorem exists_isCenteredSpanningConfig_of_isEDMOfEmbeddingDim {n r : ℕ} (hn : 1 ≤ n)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsEDMOfEmbeddingDim D r) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin r), D = distMatrix p ∧ IsCenteredSpanningConfig p := by
  rw [isEDMOfEmbeddingDim_iff] at hD
  rcases hD with ⟨m, p₀, rfl, hfin⟩
  let c : EuclideanSpace ℝ (Fin m) := (1 / (n : ℝ)) • ∑ k : Fin n, p₀ k
  let q : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦ p₀ i - c
  have hsum : ∑ i : Fin n, q i = 0 := sum_sub_centroid_eq_zero hn p₀
  have hW_fin : Module.finrank ℝ (Submodule.span ℝ (Set.range q)) = r := by
    rwa [span_range_eq_vectorSpan_of_sum_eq_zero hn hsum, vectorSpan_range_sub_const]
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ (Set.range q)
  let φ : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr hW_fin)).repr
  let qW : Fin n → W := fun i ↦ ⟨q i, Submodule.subset_span (Set.mem_range_self i)⟩
  let p : Fin n → EuclideanSpace ℝ (Fin r) := fun i ↦ φ (qW i)
  refine ⟨p, ?_, ?_⟩
  · rw [← distMatrix_sub_const p₀ c]
    ext i j
    simp only [distMatrix_apply, p]
    rw [← map_sub, φ.norm_map]; rfl
  · rw [isCenteredSpanningConfig_iff]
    have hpsum : ∑ i : Fin n, p i = 0 := by
      have hqW_sum : ∑ i : Fin n, qW i = 0 := Subtype.ext (by simpa [qW] using hsum)
      simp only [p, ← map_sum, hqW_sum, map_zero]
    refine ⟨?_, configMatrix_transpose_mulVec_of_sum_eq_zero hpsum⟩
    have hne : (Set.range p).Nonempty := ⟨p ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hne,
      ← span_range_eq_vectorSpan_of_sum_eq_zero hn hpsum, eq_top_iff]
    intro x _
    obtain ⟨w, rfl⟩ := φ.surjective x
    have hw : w ∈ Submodule.span ℝ (Set.range qW) := by
      rcases w with ⟨u, hu⟩
      have hmap : Submodule.map W.subtype (Submodule.span ℝ (Set.range qW)) = W := by
        rw [LinearMap.map_span]; congr 1; ext v; simp [qW]
      rw [← hmap] at hu
      rcases hu with ⟨w', hw', hw'_eq⟩
      have hweq : w' = ⟨u, by rw [← hw'_eq]; exact w'.2⟩ := Subtype.ext hw'_eq
      rwa [← hweq]
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun s a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ s ha) hw
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩

/-- Any family `p : Fin n → EuclideanSpace ℝ (Fin r)` affinely spanning `ℝ^r` has `1 ≤ n`. -/
theorem pos_of_affineSpan_eq_top {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hspan : affineSpan ℝ (Set.range p) = ⊤) : 1 ≤ n := by
  have h : 0 < n := by simpa using AffineSubspace.card_pos_of_affineSpan_eq_top ℝ _ _ hspan
  omega

/-- Any family `p : Fin n → EuclideanSpace ℝ (Fin r)` affinely spanning `ℝ^r` has at least `r + 1`
points (`r + 1 ≤ n`). -/
theorem le_pred_of_affineSpan_eq_top {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hspan : affineSpan ℝ (Set.range p) = ⊤) : r + 1 ≤ n := by
  by_contra hlt
  have hle : ENat.card (Fin n) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) := by
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, finrank_euclideanSpace_fin,
       Nat.cast_le]
    omega
  exact affineSpan_range_ne_top_of_card_le_finrank ℝ hle p hspan

/-- If `p : Fin n → EuclideanSpace ℝ (Fin r)` affinely spans `ℝ^r`, then `distMatrix p` is a
Euclidean distance matrix of embedding dimension `r`. -/
theorem isEDMOfEmbeddingDim_distMatrix_of_affineSpan_eq_top {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    IsEDMOfEmbeddingDim (distMatrix p) r := by
  rw [isEDMOfEmbeddingDim_iff]
  refine ⟨r, p, rfl, ?_⟩
  rw [AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ hspan, finrank_top,
    finrank_euclideanSpace_fin]

/-! ### Orthogonal and nonsingular congruence helpers -/

/-- Right-orthogonal congruence `Lᵀ * A * L` preserves positive semidefiniteness whenever
`L * Lᵀ = 1`. -/
theorem posSemidef_transpose_mul_self_iff {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {L : Matrix α β ℝ} (hL : L * Lᵀ = 1) {A : Matrix α α ℝ} :
    (Lᵀ * A * L).PosSemidef ↔ A.PosSemidef := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.conjTranspose_mul_mul_same Lᵀ
    have hA : (Lᵀ)ᴴ * (Lᵀ * A * L) * Lᵀ = A := by
      rw [conjTranspose_real, Matrix.transpose_transpose]
      calc L * (Lᵀ * A * L) * Lᵀ = (L * Lᵀ) * A * (L * Lᵀ) := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hL, Matrix.one_mul, Matrix.mul_one]
    rwa [hA] at h'
  · have h' := h.conjTranspose_mul_mul_same L
    rwa [conjTranspose_real] at h'

/-- Congruence `Lᵀ * A * L` preserves matrix rank whenever `L * Lᵀ = 1`. -/
theorem rank_transpose_mul_self {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {L : Matrix α β ℝ} (hL : L * Lᵀ = 1) (A : Matrix α α ℝ) :
    (Lᵀ * A * L).rank = A.rank := by
  refine le_antisymm
    ((Matrix.rank_mul_le_left (Lᵀ * A) L).trans (Matrix.rank_mul_le_right Lᵀ A)) ?_
  have hA : A = L * (Lᵀ * A * L) * Lᵀ := by
    calc A = (L * Lᵀ) * A * (L * Lᵀ) := by rw [hL, Matrix.one_mul, Matrix.mul_one]
      _ = L * (Lᵀ * A * L) * Lᵀ := by simp only [Matrix.mul_assoc]
  have h2 : (L * (Lᵀ * A * L) * Lᵀ).rank ≤ (Lᵀ * A * L).rank :=
    (Matrix.rank_mul_le_left (L * (Lᵀ * A * L)) Lᵀ).trans
      (Matrix.rank_mul_le_right L (Lᵀ * A * L))
  simpa only [← hA] using h2

/-- Left-orthonormal congruence `L * B * Lᵀ` preserves positive semidefiniteness whenever
`Lᵀ * L = 1`. -/
theorem posSemidef_mul_transpose_self_iff {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {L : Matrix α β ℝ} (hL : Lᵀ * L = 1) {B : Matrix β β ℝ} :
    (L * B * Lᵀ).PosSemidef ↔ B.PosSemidef := by
  simpa using posSemidef_transpose_mul_self_iff (L := Lᵀ) (by simpa using hL) (A := B)

/-- Congruence `L * B * Lᵀ` preserves matrix rank whenever `Lᵀ * L = 1`. -/
theorem rank_mul_transpose_self {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {L : Matrix α β ℝ} (hL : Lᵀ * L = 1) (B : Matrix β β ℝ) :
    (L * B * Lᵀ).rank = B.rank := by
  simpa using rank_transpose_mul_self (L := Lᵀ) (by simpa using hL) B

/-- Congruence `Mᵀ * B * M` by a nonsingular square matrix `M` preserves positive
semidefiniteness. -/
theorem posSemidef_transpose_mul_self_iff_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsUnit M) {B : Matrix α α ℝ} :
    (Mᵀ * B * M).PosSemidef ↔ B.PosSemidef := by
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_real] using
    Matrix.IsUnit.posSemidef_star_left_conjugate_iff (x := B) hM

/-- Congruence `Mᵀ * B * M` by a nonsingular square matrix `M` preserves matrix rank. -/
theorem rank_transpose_mul_self_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsUnit M) (B : Matrix α α ℝ) :
    (Mᵀ * B * M).rank = B.rank := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hdetT : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hdet
  rw [Matrix.rank_mul_eq_left_of_isUnit_det M _ hdet,
    Matrix.rank_mul_eq_right_of_isUnit_det Mᵀ B hdetT]

/-! ### Schoenberg–Young–Householder Helmert characterization of EDMs -/

/-- Scaling `- (Vᵀ * D * V)` by `1 / 2` preserves positive semidefiniteness: `projectedGram D V`
is positive semidefinite if and only if `- (Vᵀ * D * V)` is positive semidefinite. -/
theorem posSemidef_projectedGram_iff {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) :
    (projectedGram D V).PosSemidef ↔ (- (Vᵀ * D * V)).PosSemidef := by
  have heq : projectedGram D V = (1 / 2 : ℝ) • (- (Vᵀ * D * V)) := by
    rw [projectedGram_def, smul_neg, neg_smul]
  rw [heq]
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul (by positivity)⟩
  simpa [smul_smul] using h.smul (a := (2 : ℝ)) (by positivity)

/-- The rank of `- (Vᵀ * D * V)` equals the rank of `projectedGram D V`. -/
theorem rank_neg_helmert_eq_rank_projectedGram {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) :
    (- (Vᵀ * D * V)).rank = (projectedGram D V).rank := by
  have heq : projectedGram D V = (1 / 2 : ℝ) • (- (Vᵀ * D * V)) := by
    rw [projectedGram_def, smul_neg, neg_smul]
  have hu : IsUnit (1 / 2 : ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  rw [heq, Matrix.rank_smul_of_mem_nonZeroDivisors _ hu.mem_nonZeroDivisors]

/-- **Schoenberg–Young–Householder embedding-dimension formula.** For any Helmert submatrix `V`,
`embeddingDim D` equals the rank of `- (Vᵀ * D * V)`. -/
theorem embeddingDim_eq_rank_neg_helmert {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hV : IsHelmertSubmatrix V) :
    embeddingDim D = (- (Vᵀ * D * V)).rank := by
  have hJ : - (1 / 2 : ℝ) • (centeringMatrix n * D * centeringMatrix n) =
      V * projectedGram D V * Vᵀ := by
    rw [projectedGram_def, ← hV.mul_transpose]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [embeddingDim_def, hJ, rank_mul_transpose_self hV.transpose_mul_self,
    ← rank_neg_helmert_eq_rank_projectedGram]

/-- For any Helmert submatrix `V`, `embeddingDim D` equals `(projectedGram D V).rank`. -/
theorem embeddingDim_eq_rank_projectedGram {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hV : IsHelmertSubmatrix V) :
    embeddingDim D = (projectedGram D V).rank := by
  rw [embeddingDim_eq_rank_neg_helmert D hV, rank_neg_helmert_eq_rank_projectedGram]

/-- **Schoenberg–Young–Householder EDM theorem.** Let `D` be a symmetric `n × n` matrix with zero
diagonal and let `V` be a Helmert submatrix. Then `D` is a Euclidean distance matrix if and only if
`- (Vᵀ * D * V)` is positive semidefinite. -/
theorem isEDM_iff_posSemidef_neg_helmert {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hV : IsHelmertSubmatrix V)
    (hSymm : D.IsSymm) (hDiag : ∀ i, D i i = 0) :
    IsEDM D ↔ (- (Vᵀ * D * V)).PosSemidef := by
  rw [← posSemidef_projectedGram_iff]
  refine ⟨fun hD ↦ ?_, fun hPSD ↦ ?_⟩
  · rw [isEDM_iff] at hD
    rcases hD with ⟨m, p, rfl⟩
    have hX : projectedGram (distMatrix p) V =
        Vᵀ * gramMatrix (fun i ↦ p i - (1 / (n : ℝ)) • ∑ k : Fin n, p k) * V := by
      rw [← centeringMatrix_distMatrix_eq (helmert_one_le hV) p, projectedGram_def]
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        helmert_transpose_mul_centering hV]
      simp only [Matrix.mul_assoc, centering_mul_helmert hV]
    rw [hX, ← conjTranspose_real V]
    exact (posSemidef_gramMatrix _).conjTranspose_mul_mul_same V
  · let B₀ : Matrix (Fin n) (Fin n) ℝ := V * projectedGram D V * Vᵀ
    have hB₀_psd : B₀.PosSemidef :=
      (posSemidef_mul_transpose_self_iff hV.transpose_mul_self).mpr hPSD
    obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hB₀_psd
    rw [conjTranspose_real] at hA
    let p : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (fun k ↦ A k i)
    have hgram : gramMatrix p = B₀ := by
      ext i j; rw [gramMatrix_apply, hA]; simp [p, PiLp.inner_apply, Matrix.mul_apply, mul_comm]
    have hB₀_eq : B₀ = - (1 / 2 : ℝ) • (centeringMatrix n * D * centeringMatrix n) := by
      dsimp [B₀]
      rw [projectedGram_def, ← hV.mul_transpose]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [isEDM_iff]
    refine ⟨n, p, ?_⟩
    ext i j
    rw [distMatrix_apply, norm_sub_sq_real]
    have hp_norm (k : Fin n) : ‖p k‖ ^ 2 = B₀ k k := by
      rw [← diag_gramMatrix_apply, hgram, Matrix.diag_apply]
    have hp_inner : ⟪p i, p j⟫ = B₀ i j := by rw [← gramMatrix_apply, hgram]
    rw [hp_norm i, hp_norm j, hp_inner]
    let rowAvg : Fin n → ℝ := fun a ↦ (1 / (n : ℝ)) * ∑ b : Fin n, D a b
    let totAvg : ℝ := (1 / (n : ℝ)) * (1 / (n : ℝ)) * ∑ a : Fin n, ∑ b : Fin n, D a b
    have hJDJ (a b : Fin n) :
        (centeringMatrix n * D * centeringMatrix n) a b = D a b - rowAvg a - rowAvg b + totAvg := by
      simp only [Matrix.mul_apply, centeringMatrix_apply, Matrix.one_apply]
      have hcol : ∑ k : Fin n, D k b = ∑ k : Fin n, D b k :=
        Finset.sum_congr rfl fun k _ ↦ hSymm.apply b k
      simp only [Finset.sum_mul, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul,
        zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have h2 : ∑ x : Fin n, ∑ k : Fin n, 1 / (n : ℝ) * D k x * (1 / (n : ℝ)) = totAvg := by
        simp_rw [← Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        dsimp [totAvg]; ring
      have h3 : ∑ x : Fin n, D a x * (1 / (n : ℝ)) = rowAvg a := by
        rw [← Finset.sum_mul]; dsimp [rowAvg]; ring
      have h4 : ∑ x : Fin n, 1 / (n : ℝ) * D x b = rowAvg b := by rw [← Finset.mul_sum, hcol]
      rw [h2, h3, h4]; ring
    have hB₀_val (a b : Fin n) :
        B₀ a b = - (1 / 2 : ℝ) * (D a b - rowAvg a - rowAvg b + totAvg) := by
      rw [hB₀_eq, Matrix.smul_apply, smul_eq_mul, hJDJ]
    rw [hB₀_val i i, hB₀_val j j, hB₀_val i j, hDiag i, hDiag j]; ring

/-- **Schoenberg–Young–Householder rank characterization.** For a symmetric `n × n` matrix `D` with
zero diagonal and a Helmert submatrix `V`, `D` is an EDM of embedding dimension `r` if and only if
`- (Vᵀ * D * V)` is positive semidefinite of rank `r`. -/
theorem isEDMOfEmbeddingDim_iff_neg_helmert {n r : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hV : IsHelmertSubmatrix V)
    (hSymm : D.IsSymm) (hDiag : ∀ i, D i i = 0) :
    IsEDMOfEmbeddingDim D r ↔ (- (Vᵀ * D * V)).PosSemidef ∧ (- (Vᵀ * D * V)).rank = r := by
  rw [isEDMOfEmbeddingDim_iff_isEDM_and_embeddingDim (helmert_one_le hV),
    isEDM_iff_posSemidef_neg_helmert hV hSymm hDiag, embeddingDim_eq_rank_neg_helmert D hV]

/-- **Projected Gram characterization of EDMs.** For a symmetric `n × n` matrix `D` with zero
diagonal and a Helmert submatrix `V`, `D` is an EDM of embedding dimension `r` if and only if
`projectedGram D V` is positive semidefinite of rank `r`. -/
theorem isEDMOfEmbeddingDim_iff_projectedGram {n r : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hV : IsHelmertSubmatrix V)
    (hSymm : D.IsSymm) (hDiag : ∀ i, D i i = 0) :
    IsEDMOfEmbeddingDim D r ↔ (projectedGram D V).PosSemidef ∧ (projectedGram D V).rank = r := by
  rw [isEDMOfEmbeddingDim_iff_neg_helmert hV hSymm hDiag, posSemidef_projectedGram_iff,
    rank_neg_helmert_eq_rank_projectedGram]

/-! ### Bordered `(n + 1) × (n + 1)` EDM completion characterization -/

private def borderDiffMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (-1) (fun i' ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i' j) i

private lemma neg_transpose_borderDiffMatrix_mul_augmentedEDM (n : ℕ)
    (D : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    - ((borderDiffMatrix n)ᵀ * augmentedEDM D d * borderDiffMatrix n) = edmBorderMatrix D d := by
  ext i j
  simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply,
    borderDiffMatrix, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, augmentedEDM_zero_zero,
    augmentedEDM_zero_succ, augmentedEDM_succ_zero, augmentedEDM_succ_succ, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, edmBorderMatrix_apply]
  ring

private lemma exists_isUnit_conj_augmentedEDM (n : ℕ) (D : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    let V : Matrix (Fin (n + 1)) (Fin n) ℝ := stdHelmertSubmatrix (n + 1)
    ∃ M : Matrix (Fin n) (Fin n) ℝ, IsUnit M ∧
      edmBorderMatrix D d = Mᵀ * (- (Vᵀ * augmentedEDM D d * V)) * M := by
  intro V
  have hV : IsHelmertSubmatrix V := isHelmertSubmatrix_stdHelmertSubmatrix (Nat.le_add_left 1 n)
  let L : Matrix (Fin (n + 1)) (Fin n) ℝ := borderDiffMatrix n
  have hJL : centeringMatrix (n + 1) * L = L := by
    have hcol (j : Fin n) : ∑ k : Fin (n + 1), L k j = 0 := by
      simp [L, Fin.sum_univ_succ, borderDiffMatrix, Matrix.one_apply]
    rw [centeringMatrix_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    have hzero : Matrix.vecMulVec (onesVec (n + 1)) (onesVec (n + 1)) * L = 0 := by
      ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply, hcol j]
    rw [hzero, smul_zero, sub_zero]
  let M : Matrix (Fin n) (Fin n) ℝ := Vᵀ * L
  have hVM : V * M = L := by dsimp [M]; rw [← Matrix.mul_assoc, hV.mul_transpose, hJL]
  have hM_unit : IsUnit M := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have hLx : L *ᵥ x = V *ᵥ (M *ᵥ x) := by rw [← hVM, ← Matrix.mulVec_mulVec]
    have hLy : L *ᵥ y = V *ᵥ (M *ᵥ y) := by rw [← hVM, ← Matrix.mulVec_mulVec]
    have hLxy : L *ᵥ x = L *ᵥ y := by rw [hLx, hLy, hxy]
    ext i
    simpa [L, borderDiffMatrix, Matrix.mulVec, dotProduct, Matrix.one_apply] using
      congr_fun hLxy i.succ
  refine ⟨M, hM_unit, ?_⟩
  rw [← neg_transpose_borderDiffMatrix_mul_augmentedEDM n D d]
  change - (Lᵀ * augmentedEDM D d * L) = Mᵀ * (- (Vᵀ * augmentedEDM D d * V)) * M
  rw [← hVM, Matrix.transpose_mul]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

private lemma augmentedEDM_diag_eq_zero {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hDiag : ∀ i, D i i = 0) (d : EuclideanSpace ℝ (Fin n)) (k : Fin (n + 1)) :
    augmentedEDM D d k k = 0 := by
  refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp [hDiag]

/-- **Bordered EDM rank characterization.** Let `D` be a symmetric `n × n` matrix with zero
diagonal and let `d : EuclideanSpace ℝ (Fin n)`. Then `augmentedEDM D d` is a Euclidean distance
matrix of embedding dimension `r` if and only if `edmBorderMatrix D d` is positive semidefinite of
rank `r`. -/
theorem isEDMOfEmbeddingDim_augmentedEDM_iff {n r : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : D.IsSymm) (hDiag : ∀ i, D i i = 0) (d : EuclideanSpace ℝ (Fin n)) :
    IsEDMOfEmbeddingDim (augmentedEDM D d) r ↔
      (edmBorderMatrix D d).PosSemidef ∧ (edmBorderMatrix D d).rank = r := by
  let V : Matrix (Fin (n + 1)) (Fin n) ℝ := stdHelmertSubmatrix (n + 1)
  have hV : IsHelmertSubmatrix V := isHelmertSubmatrix_stdHelmertSubmatrix (Nat.le_add_left 1 n)
  obtain ⟨M, hM, hcong⟩ := exists_isUnit_conj_augmentedEDM n D d
  rw [isEDMOfEmbeddingDim_iff_neg_helmert hV (isSymm_augmentedEDM hSymm d)
      (augmentedEDM_diag_eq_zero hDiag d), hcong,
    posSemidef_transpose_mul_self_iff_of_isUnit hM, rank_transpose_mul_self_of_isUnit hM]

/-- **Bordered EDM completion criterion.** For a symmetric `n × n` matrix `D` with zero diagonal
and `d : EuclideanSpace ℝ (Fin n)`, `augmentedEDM D d` is a Euclidean distance matrix if and only
if `edmBorderMatrix D d` is positive semidefinite. -/
theorem isEDM_augmentedEDM_iff {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : D.IsSymm) (hDiag : ∀ i, D i i = 0) (d : EuclideanSpace ℝ (Fin n)) :
    IsEDM (augmentedEDM D d) ↔ (edmBorderMatrix D d).PosSemidef := by
  let V : Matrix (Fin (n + 1)) (Fin n) ℝ := stdHelmertSubmatrix (n + 1)
  have hV : IsHelmertSubmatrix V := isHelmertSubmatrix_stdHelmertSubmatrix (Nat.le_add_left 1 n)
  obtain ⟨M, hM, hcong⟩ := exists_isUnit_conj_augmentedEDM n D d
  rw [isEDM_iff_posSemidef_neg_helmert hV (isSymm_augmentedEDM hSymm d)
      (augmentedEDM_diag_eq_zero hDiag d), hcong, posSemidef_transpose_mul_self_iff_of_isUnit hM]

/-! ### Origin-centered spanning configurations, Gram matrices, and Moore–Penrose identities -/

/-- Every origin-centered affinely spanning configuration `p : Fin n → EuclideanSpace ℝ (Fin r)`
has `1 ≤ n`. -/
theorem card_pos_of_isCenteredSpanningConfig {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p) : 1 ≤ n :=
  pos_of_affineSpan_eq_top (isCenteredSpanningConfig_iff.mp hp).1

/-- Every origin-centered affinely spanning configuration `p : Fin n → EuclideanSpace ℝ (Fin r)`
satisfies `r + 1 ≤ n`. -/
theorem rank_add_one_le_of_isCenteredSpanningConfig {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p) : r + 1 ≤ n :=
  le_pred_of_affineSpan_eq_top (isCenteredSpanningConfig_iff.mp hp).1

/-- The configuration matrix `configMatrix p` of an origin-centered affinely spanning configuration
`p : Fin n → EuclideanSpace ℝ (Fin r)` has full column rank `r`. -/
theorem rank_configMatrix {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hp : IsCenteredSpanningConfig p) : (configMatrix p).rank = r := by
  have hn : 1 ≤ n := card_pos_of_isCenteredSpanningConfig hp
  rw [isCenteredSpanningConfig_iff] at hp
  rw [rank_configMatrix_eq_finrank_span_range,
    span_range_eq_vectorSpan_of_sum_eq_zero hn
      (sum_points_eq_zero_of_configMatrix_transpose_mulVec hp.2),
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ hp.1, finrank_top,
    finrank_euclideanSpace_fin]

/-- Matrix-vector multiplication by `configMatrix p` is injective for any origin-centered affinely
spanning configuration `p`. -/
theorem mulVec_configMatrix_injective {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hp : IsCenteredSpanningConfig p) : Function.Injective (configMatrix p).mulVec := by
  rw [← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]
  exact rank_configMatrix hp

/-- For an origin-centered affinely spanning configuration `p`, the `r × r` matrix
`(configMatrix p)ᵀ * configMatrix p` is positive definite. -/
theorem posDef_transpose_mul_configMatrix {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hp : IsCenteredSpanningConfig p) : ((configMatrix p)ᵀ * configMatrix p).PosDef := by
  rw [← conjTranspose_real]
  exact Matrix.PosDef.conjTranspose_mul_self (configMatrix p) (mulVec_configMatrix_injective hp)

/-- For an origin-centered affinely spanning configuration `p`, `(configMatrix p)ᵀ * configMatrix p`
is invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_configMatrix {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hp : IsCenteredSpanningConfig p) : IsUnit ((configMatrix p)ᵀ * configMatrix p) :=
  (posDef_transpose_mul_configMatrix hp).isUnit

/-- The Gram matrix `gramMatrix p` of an origin-centered spanning configuration annihilates
`onesVec n`. -/
theorem gramMatrix_mulVec_onesVec {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hp : IsCenteredSpanningConfig p) : gramMatrix p *ᵥ onesVec n = 0 := by
  rw [gramMatrix_def, ← Matrix.mulVec_mulVec, (isCenteredSpanningConfig_iff.mp hp).2,
    Matrix.mulVec_zero]

/-- The Gram matrix `gramMatrix p` of an origin-centered affinely spanning configuration
`p : Fin n → EuclideanSpace ℝ (Fin r)` has rank `r`. -/
theorem rank_gramMatrix {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hp : IsCenteredSpanningConfig p) : (gramMatrix p).rank = r := by
  rw [gramMatrix_def, ← conjTranspose_real, Matrix.rank_self_mul_conjTranspose,
    rank_configMatrix hp]

/-- Double-centering identity `B = - (1 / 2) • (J * D * J)` for an origin-centered affinely
spanning configuration `p`. -/
theorem gramMatrix_eq_neg_half_centeringMatrix {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hp : IsCenteredSpanningConfig p) :
    gramMatrix p =
      - (1 / 2 : ℝ) • (centeringMatrix n * distMatrix p * centeringMatrix n) := by
  rw [centeringMatrix_distMatrix_eq (card_pos_of_isCenteredSpanningConfig hp) p,
    sum_points_eq_zero_of_configMatrix_transpose_mulVec (isCenteredSpanningConfig_iff.mp hp).2]
  simp

/-- For an origin-centered spanning configuration `p` and any Helmert submatrix `V`, the projected
Gram matrix satisfies `projectedGram (distMatrix p) V = Vᵀ * gramMatrix p * V`. -/
theorem projectedGram_distMatrix_eq {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hp : IsCenteredSpanningConfig p) {V : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hV : IsHelmertSubmatrix V) :
    projectedGram (distMatrix p) V = Vᵀ * gramMatrix p * V := by
  rw [gramMatrix_eq_neg_half_centeringMatrix hp, projectedGram_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
    helmert_transpose_mul_centering hV]
  simp only [Matrix.mul_assoc, centering_mul_helmert hV]

/-- For an origin-centered spanning configuration `p` and any Helmert submatrix `V`, the Gram
matrix satisfies `gramMatrix p = V * projectedGram (distMatrix p) V * Vᵀ`. -/
theorem gramMatrix_eq_helmert_projectedGram {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hp : IsCenteredSpanningConfig p) {V : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hV : IsHelmertSubmatrix V) :
    gramMatrix p = V * projectedGram (distMatrix p) V * Vᵀ := by
  rw [gramMatrix_eq_neg_half_centeringMatrix hp, projectedGram_def, ← hV.mul_transpose]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- For any point configuration `p` and Helmert submatrix `V`, `projectedGram (distMatrix p) V` is
positive semidefinite. -/
theorem posSemidef_projectedGram_distMatrix {n r : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin r))
    {V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hV : IsHelmertSubmatrix V) :
    (projectedGram (distMatrix p) V).PosSemidef := by
  rw [posSemidef_projectedGram_iff,
    ← isEDM_iff_posSemidef_neg_helmert hV (isSymm_distMatrix p) (distMatrix_apply_self p),
    isEDM_iff]
  exact ⟨r, p, rfl⟩

/-- For an origin-centered affinely spanning configuration `p : Fin n → EuclideanSpace ℝ (Fin r)`
and Helmert submatrix `V`, `projectedGram (distMatrix p) V` has rank `r`. -/
theorem rank_projectedGram_distMatrix {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hp : IsCenteredSpanningConfig p) {V : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hV : IsHelmertSubmatrix V) :
    (projectedGram (distMatrix p) V).rank = r := by
  rw [← rank_mul_transpose_self hV.transpose_mul_self, ← gramMatrix_eq_helmert_projectedGram hp hV,
    rank_gramMatrix hp]

/-- Moore–Penrose pseudoinverse Helmert relation
`(gramMatrix p).pinv = V * (projectedGram (distMatrix p) V).pinv * Vᵀ`. -/
theorem pinv_gramMatrix_eq_helmert {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hp : IsCenteredSpanningConfig p) {V : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hV : IsHelmertSubmatrix V) :
    (gramMatrix p).pinv = V * (projectedGram (distMatrix p) V).pinv * Vᵀ := by
  let X := projectedGram (distMatrix p) V
  have hB : gramMatrix p = V * X * Vᵀ := gramMatrix_eq_helmert_projectedGram hp hV
  have hVV : Vᵀ * V = 1 := hV.transpose_mul_self
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have hBG : gramMatrix p * (V * X.pinv * Vᵀ) = V * (X * X.pinv) * Vᵀ := by
    calc gramMatrix p * (V * X.pinv * Vᵀ)
        = V * (X * (Vᵀ * V) * X.pinv) * Vᵀ := by rw [hB]; simp only [Matrix.mul_assoc]
      _ = V * (X * X.pinv) * Vᵀ := by rw [hVV, Matrix.mul_one]
  have hGB : (V * X.pinv * Vᵀ) * gramMatrix p = V * (X.pinv * X) * Vᵀ := by
    calc (V * X.pinv * Vᵀ) * gramMatrix p
        = V * (X.pinv * (Vᵀ * V) * X) * Vᵀ := by rw [hB]; simp only [Matrix.mul_assoc]
      _ = V * (X.pinv * X) * Vᵀ := by rw [hVV, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc gramMatrix p * (V * X.pinv * Vᵀ) * gramMatrix p
        = V * (X * X.pinv * (Vᵀ * V) * X) * Vᵀ := by rw [hBG, hB]; simp only [Matrix.mul_assoc]
      _ = V * X * Vᵀ := by rw [hVV, Matrix.mul_one, Matrix.mul_pinv_mul_self]
      _ = gramMatrix p := hB.symm
  · calc (V * X.pinv * Vᵀ) * gramMatrix p * (V * X.pinv * Vᵀ)
        = V * (X.pinv * X * (Vᵀ * V) * X.pinv) * Vᵀ := by rw [hGB]; simp only [Matrix.mul_assoc]
      _ = V * X.pinv * Vᵀ := by rw [hVV, Matrix.mul_one, Matrix.pinv_mul_self_mul_pinv]
  · rw [hBG, ← conjTranspose_real V]
    exact Matrix.isHermitian_mul_mul_conjTranspose V (Matrix.isHermitian_mul_pinv X)
  · rw [hGB, ← conjTranspose_real V]
    exact Matrix.isHermitian_mul_mul_conjTranspose V (Matrix.isHermitian_pinv_mul X)

/-- Moore–Penrose pseudoinverse configuration formula
`(gramMatrix p).pinv = P * ((Pᵀ * P)⁻¹) ^ 2 * Pᵀ` where `P = configMatrix p`. -/
theorem pinv_gramMatrix_eq_configMatrix {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hp : IsCenteredSpanningConfig p) :
    (gramMatrix p).pinv =
      configMatrix p * (((configMatrix p)ᵀ * configMatrix p)⁻¹) ^ 2 * (configMatrix p)ᵀ := by
  have hL : (configMatrix p).rank = Fintype.card (Fin r) :=
    (rank_configMatrix hp).trans (Fintype.card_fin r).symm
  have hR₀ : (configMatrix p)ᵀ.rank = Fintype.card (Fin r) :=
    (Matrix.rank_transpose _).trans hL
  have hMP := Matrix.isMoorePenroseInverse_of_full_rank_mul (gramMatrix_def p) hL hR₀
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, sq]
  simpa [conjTranspose_real, Matrix.mul_assoc] using hMP

/-- For an origin-centered spanning configuration `p`, `(gramMatrix p).pinv` annihilates
`onesVec n`. -/
theorem pinv_gramMatrix_mulVec_onesVec {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hp : IsCenteredSpanningConfig p) : (gramMatrix p).pinv *ᵥ onesVec n = 0 := by
  rw [pinv_gramMatrix_eq_configMatrix hp, ← Matrix.mulVec_mulVec,
    (isCenteredSpanningConfig_iff.mp hp).2, Matrix.mulVec_zero]

/-- The Moore–Penrose pseudoinverse `(gramMatrix p).pinv` is symmetric for every configuration `p`.
-/
theorem isSymm_pinv_gramMatrix {n r : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin r)) :
    (gramMatrix p).pinv.IsSymm := by
  rw [Matrix.IsSymm, ← conjTranspose_real, ← Matrix.pinv_conjTranspose,
    conjTranspose_real, (isSymm_gramMatrix p).eq]

/-- The Moore–Penrose pseudoinverse `(gramMatrix p).pinv` is positive semidefinite for every
configuration `p`. -/
theorem posSemidef_pinv_gramMatrix {n r : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin r)) :
    (gramMatrix p).pinv.PosSemidef := by
  have hsymm : ((gramMatrix p).pinv)ᴴ = (gramMatrix p).pinv := by
    rw [conjTranspose_real]; exact isSymm_pinv_gramMatrix p
  have hpinv : (gramMatrix p).pinv =
      ((gramMatrix p).pinv)ᴴ * gramMatrix p * (gramMatrix p).pinv := by
    rw [hsymm, Matrix.pinv_mul_self_mul_pinv]
  rw [hpinv]
  exact (posSemidef_gramMatrix p).conjTranspose_mul_mul_same (gramMatrix p).pinv

/-! ### Gale space dimension, column-space orthogonal duality, and Gale matrices -/

/-- For an origin-centered affinely spanning configuration `p : Fin n → EuclideanSpace ℝ (Fin r)`,
the Gale space `galeSpace (configMatrix p)` has dimension `n - 1 - r`. -/
theorem finrank_galeSpace {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hp : IsCenteredSpanningConfig p) :
    Module.finrank ℝ (galeSpace (configMatrix p)) = n - 1 - r := by
  have hn0 : (n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := card_pos_of_isCenteredSpanningConfig hp; omega)
  have hinj : Function.Injective (configMatrix p).mulVec := mulVec_configMatrix_injective hp
  rw [isCenteredSpanningConfig_iff] at hp
  let P := configMatrix p
  let M : Matrix (Fin r ⊕ Fin 1) (Fin n) ℝ :=
    Matrix.fromRows Pᵀ (Matrix.replicateRow (Fin 1) (onesVec n))
  have hli : LinearIndependent ℝ M.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvec : P *ᵥ (fun j ↦ c (Sum.inl j)) + c (Sum.inr 0) • onesVec n = 0 := by
      ext i
      simpa [M, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.mulVec, dotProduct, mul_comm]
        using congr_fun hc i
    have hdot := congr_arg (dotProduct (onesVec n)) hvec
    rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hp.2,
      zero_dotProduct, zero_add, dotProduct_smul, dotProduct_onesVec_self, smul_eq_mul,
      dotProduct_zero] at hdot
    have hc0 : c (Sum.inr 0) = 0 := (mul_eq_zero.mp hdot).resolve_right hn0
    have hPx : P *ᵥ (fun j ↦ c (Sum.inl j)) = 0 := by simpa [hc0] using hvec
    have hx : (fun j ↦ c (Sum.inl j)) = 0 := hinj (hPx.trans (Matrix.mulVec_zero P).symm)
    rintro (j | j)
    · exact congr_fun hx j
    · rw [Subsingleton.elim j 0]; exact hc0
  rw [galeSpace_def]
  have hdim := Matrix.finrank_ker_mulVecLin_of_linearIndependent_rows (A := M) hli
  simpa [Fintype.card_sum, Fintype.card_fin, Nat.sub_sub, add_comm] using hdim

/-- Every origin-centered affinely spanning configuration `p : Fin n → EuclideanSpace ℝ (Fin r)`
admits an `n × (n - 1 - r)` Gale matrix `Z`. -/
theorem exists_isGaleMatrix {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hp : IsCenteredSpanningConfig p) :
    ∃ Z : Matrix (Fin n) (Fin (n - 1 - r)) ℝ, IsGaleMatrix (configMatrix p) Z := by
  let G := galeSpace (configMatrix p)
  let b : Module.Basis (Fin (n - 1 - r)) ℝ G :=
    (Module.finBasis ℝ G).reindex (finCongr (finrank_galeSpace hp))
  refine ⟨Matrix.of fun i j ↦ (b j : Fin n → ℝ) i, ?_⟩
  rw [isGaleMatrix_iff]
  have hcol : (fun j i ↦ (Matrix.of fun i j ↦ (b j : Fin n → ℝ) i) i j) = G.subtype ∘ b := rfl
  rw [hcol]
  refine ⟨b.linearIndependent.map' G.subtype G.ker_subtype, ?_⟩
  rw [Set.range_comp, ← LinearMap.map_span, b.span_eq, Submodule.map_subtype_top]

/-- **Column-space orthogonal duality for Gale matrices.** If `Z` is a Gale matrix for `P`, then a
vector `v : Fin n → ℝ` satisfies `Zᵀ *ᵥ v = 0` if and only if `v = P *ᵥ x + s • onesVec n` for some
`x : Fin r → ℝ` and `s : ℝ`. -/
theorem IsGaleMatrix.transpose_mulVec_eq_zero_iff {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {Z : Matrix (Fin n) (Fin (n - 1 - r)) ℝ} (hZ : IsGaleMatrix P Z) (v : Fin n → ℝ) :
    Zᵀ *ᵥ v = 0 ↔ ∃ (x : Fin r → ℝ) (s : ℝ), v = P *ᵥ x + s • onesVec n := by
  rw [isGaleMatrix_iff] at hZ
  let M : Matrix (Fin r ⊕ Fin 1) (Fin n) ℝ :=
    Matrix.fromRows Pᵀ (Matrix.replicateRow (Fin 1) (onesVec n))
  have hker_ortho : Zᵀ *ᵥ v = 0 ↔ ∀ z ∈ galeSpace P, dotProduct z v = 0 := by
    refine ⟨fun hZv z hz ↦ ?_, fun hortho ↦ ?_⟩
    · rw [← hZ.2] at hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [add_dotProduct, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [smul_dotProduct, ha, smul_zero]) hz
      rintro _ ⟨j, rfl⟩
      simpa [Matrix.mulVec, dotProduct] using congr_fun hZv j
    · ext j
      have hj : (fun i ↦ Z i j) ∈ galeSpace P := hZ.2 ▸ Submodule.subset_span ⟨j, rfl⟩
      simpa [Matrix.mulVec, dotProduct] using hortho _ hj
  have hrange : (∃ (x : Fin r → ℝ) (s : ℝ), v = P *ᵥ x + s • onesVec n) ↔
      v ∈ LinearMap.range Mᴴ.mulVecLin := by
    rw [conjTranspose_real]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, s, rfl⟩
      refine ⟨Sum.elim x (fun _ ↦ s), ?_⟩
      ext i; simp [M, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    · rintro ⟨w, rfl⟩
      refine ⟨fun j ↦ w (Sum.inl j), w (Sum.inr 0), ?_⟩
      ext i; simp [M, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  rw [hker_ortho, hrange]
  refine ⟨fun hortho ↦ ?_, ?_⟩
  · have hcompl := M.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose
    have hv_top : v ∈ LinearMap.ker M.mulVecLin ⊔ LinearMap.range Mᴴ.mulVecLin := by
      rw [hcompl.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hv_top
    rcases hv_top with ⟨z, hz, u, hu, hzu⟩
    have hz_gale : z ∈ galeSpace P := by rwa [galeSpace_def]
    have hzu_dot : dotProduct z u = 0 := by
      rcases hu with ⟨w, rfl⟩
      rw [Matrix.mulVecLin_apply, conjTranspose_real, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz
      rw [hz, zero_dotProduct]
    have hzz : dotProduct z z = 0 := by
      have hv0 := hortho z hz_gale
      rwa [← hzu, dotProduct_add, hzu_dot, add_zero] at hv0
    have hz0 : z = 0 := dotProduct_self_eq_zero.mp hzz
    rwa [← hzu, hz0, zero_add]
  · rintro ⟨w, rfl⟩ z hz
    rw [galeSpace_def, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz
    rw [Matrix.mulVecLin_apply, conjTranspose_real, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, hz, zero_dotProduct]

/-- When `n = r + 1` (for instance `n = 4, r = 3`), the Gale space is trivial and every vector
`v : Fin n → ℝ` lies in the column space `v = configMatrix p *ᵥ x + s • onesVec n`. -/
theorem exists_eq_configMatrix_mulVec_add_smul_onesVec_of_card_eq {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p) (hn : n = r + 1)
    (v : Fin n → ℝ) :
    ∃ (x : Fin r → ℝ) (s : ℝ), v = configMatrix p *ᵥ x + s • onesVec n := by
  obtain ⟨Z, hZ⟩ := exists_isGaleMatrix hp
  exact (hZ.transpose_mulVec_eq_zero_iff v).mp (funext fun j ↦ absurd j.isLt (by omega))

/-- If the columns of `U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ` form a basis of the kernel of
`projectedGram (distMatrix p) V` for an origin-centered spanning configuration `p` and Helmert
submatrix `V`, then `V * U` is a Gale matrix for `configMatrix p`. -/
theorem isGaleMatrix_helmert_mul_of_ker_projectedGram {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hV : IsHelmertSubmatrix V)
    {U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ}
    (hU : LinearIndependent ℝ (fun j i ↦ U i j) ∧
      Submodule.span ℝ (Set.range (fun j i ↦ U i j)) =
        LinearMap.ker (Matrix.mulVecLin (projectedGram (distMatrix p) V))) :
    IsGaleMatrix (configMatrix p) (V * U) := by
  have hX : projectedGram (distMatrix p) V =
      ((configMatrix p)ᵀ * V)ᵀ * ((configMatrix p)ᵀ * V) := by
    rw [projectedGram_distMatrix_eq hp hV, gramMatrix_def]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hV_inj : Function.Injective V.mulVecLin := fun u₁ u₂ hu ↦ by
    calc u₁ = (Vᵀ * V) *ᵥ u₁ := by rw [hV.transpose_mul_self, Matrix.one_mulVec]
      _ = Vᵀ *ᵥ (V.mulVecLin u₁) := by rw [← Matrix.mulVec_mulVec, Matrix.mulVecLin_apply]
      _ = Vᵀ *ᵥ (V.mulVecLin u₂) := by rw [hu]
      _ = (Vᵀ * V) *ᵥ u₂ := by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      _ = u₂ := by rw [hV.transpose_mul_self, Matrix.one_mulVec]
  have hcol : (fun j i ↦ (V * U) i j) = V.mulVecLin ∘ (fun j i ↦ U i j) := by
    ext j i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [isGaleMatrix_iff, hcol]
  refine ⟨hU.1.map' V.mulVecLin (LinearMap.ker_eq_bot.mpr hV_inj), ?_⟩
  rw [Set.range_comp, ← LinearMap.map_span, hU.2]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
    rw [Matrix.mulVecLin_apply, mem_galeSpace_iff]
    refine ⟨?_, ?_⟩
    · have hu' : (((configMatrix p)ᵀ * V)ᵀ * ((configMatrix p)ᵀ * V)) *ᵥ u = 0 := by rwa [← hX]
      let A := (configMatrix p)ᵀ * V
      have hdot : dotProduct (A *ᵥ u) (A *ᵥ u) = 0 := by
        calc dotProduct (A *ᵥ u) (A *ᵥ u)
            = dotProduct u (Aᵀ *ᵥ (A *ᵥ u)) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
          _ = 0 := by rw [Matrix.mulVec_mulVec, hu', dotProduct_zero]
      simpa [A, ← Matrix.mulVec_mulVec] using dotProduct_self_eq_zero.mp hdot
    · rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hV.transpose_mulVec_onesVec,
        zero_dotProduct]
  · intro z hz
    rw [mem_galeSpace_iff] at hz
    have hJz : centeringMatrix n *ᵥ z = z := by
      rw [centeringMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      have hez : Matrix.vecMulVec (onesVec n) (onesVec n) *ᵥ z = 0 := by
        ext i; have hsum := hz.2; rw [dotProduct_onesVec_left] at hsum
        simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, hsum]
      rw [hez, smul_zero, sub_zero]
    refine ⟨Vᵀ *ᵥ z, ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      calc projectedGram (distMatrix p) V *ᵥ (Vᵀ *ᵥ z)
          = (((configMatrix p)ᵀ * V)ᵀ * ((configMatrix p)ᵀ * (V * Vᵀ))) *ᵥ z := by
              rw [hX, Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
        _ = 0 := by
              rw [hV.mul_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJz, hz.1,
                Matrix.mulVec_zero]
    · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hV.mul_transpose, hJz]

/-- Given a partitioned orthogonal eigenbasis `(W, U, δ)` of `projectedGram (distMatrix p) V` for
an origin-centered spanning configuration `p` and Helmert submatrix `V`, `V * U` is a Gale matrix
for `configMatrix p`. -/
theorem IsProjectedGramEigenbasis.isGaleMatrix_helmert_mul {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hV : IsHelmertSubmatrix V)
    {W : Matrix (Fin (n - 1)) (Fin r) ℝ} {U : Matrix (Fin (n - 1)) (Fin (n - 1 - r)) ℝ}
    {δ : Fin r → ℝ} (hEig : IsProjectedGramEigenbasis (projectedGram (distMatrix p) V) W U δ) :
    IsGaleMatrix (configMatrix p) (V * U) := by
  rw [isProjectedGramEigenbasis_iff] at hEig
  rcases hEig with ⟨hr, hQ1, _, _, _, hXU⟩
  have hUTU : Uᵀ * U = 1 := by
    ext j₁ j₂; simpa [Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun hQ1 (Sum.inr j₁)) (Sum.inr j₂)
  have hU_li : LinearIndependent ℝ (fun j i ↦ U i j) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hUc : U *ᵥ c = 0 := funext fun i ↦ by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hc i
    have hc0 : (Uᵀ * U) *ᵥ c = 0 := by rw [← Matrix.mulVec_mulVec, hUc, Matrix.mulVec_zero]
    rw [hUTU, Matrix.one_mulVec] at hc0; exact congr_fun hc0
  refine isGaleMatrix_helmert_mul_of_ker_projectedGram hp hV ⟨hU_li, ?_⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    change (fun i ↦ U i j) ∈ LinearMap.ker (projectedGram (distMatrix p) V).mulVecLin
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (congr_fun hXU i) j
  · rw [finrank_span_eq_card hU_li, Fintype.card_fin]
    have h1 := (projectedGram (distMatrix p) V).mulVecLin.finrank_range_add_finrank_ker
    have h2 : Module.finrank ℝ (LinearMap.range (projectedGram (distMatrix p) V).mulVecLin) = r :=
      rank_projectedGram_distMatrix hp hV
    have h3 : Module.finrank ℝ (Fin (n - 1) → ℝ) = n - 1 := by simp
    omega

/-! ### General `n`-satellite Helmert-bordered reformulation and nonlinear least squares -/

/-- Self-consistency of `y` for `(D, r)` is equivalent to positive semidefiniteness and rank `r` of
`edmBorderMatrix D y`. -/
theorem isSelfConsistent_iff_edmBorderMatrix {n r : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : D.IsSymm) (hDiag : ∀ i, D i i = 0) (y : EuclideanSpace ℝ (Fin n)) :
    IsSelfConsistent D r y ↔
      (edmBorderMatrix D y).PosSemidef ∧ (edmBorderMatrix D y).rank = r := by
  rw [isSelfConsistent_iff, isEDMOfEmbeddingDim_augmentedEDM_iff hSymm hDiag]

/-- Conjugating `edmBorderMatrix D y` by `helmertOrthogonal V` produces `helmertBorderRaw D V y`. -/
theorem helmertOrthogonal_conj_edmBorderMatrix_eq_raw {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hV : IsHelmertSubmatrix V)
    (y : EuclideanSpace ℝ (Fin n)) :
    (helmertOrthogonal V)ᵀ * edmBorderMatrix D y * helmertOrthogonal V =
      helmertBorderRaw D V y := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (helmert_one_le hV)
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsqrt0 : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
  have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hdiv1 : (1 / √(n : ℝ)) * (n : ℝ) = √(n : ℝ) := by
    calc (1 / √(n : ℝ)) * (n : ℝ) = (1 / √(n : ℝ)) * (√(n : ℝ) * √(n : ℝ)) := by rw [hsq]
      _ = √(n : ℝ) := by rw [← mul_assoc, one_div_mul_cancel hsqrt0, one_mul]
  have hdiv2 : 1 / √(n : ℝ) = √(n : ℝ) * (1 / (n : ℝ)) := by
    calc 1 / √(n : ℝ) = (1 / √(n : ℝ)) * ((n : ℝ) * (1 / (n : ℝ))) := by
          rw [mul_one_div_cancel hn0, mul_one]
      _ = √(n : ℝ) * (1 / (n : ℝ)) := by rw [← mul_assoc, hdiv1]
  have hVcol (j : Fin (n - 1)) : ∑ k : Fin n, V k j = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congr_fun hV.transpose_mulVec_onesVec j
  ext c₁ c₂; rcases c₁ with i | i <;> rcases c₂ with j | j
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, helmertOrthogonal_apply_inl,
      edmBorderMatrix_apply, helmertBorderRaw_inl_inl]
    have hsum : ∑ x : Fin n,
        (∑ x_1 : Fin n, 1 / √(n : ℝ) * (y.ofLp x_1 + y.ofLp x - D x_1 x)) * (1 / √(n : ℝ)) =
        ((1 / √(n : ℝ)) * (1 / √(n : ℝ))) *
          ((n : ℝ) * ∑ k : Fin n, y.ofLp k + (n : ℝ) * ∑ k : Fin n, y.ofLp k -
            ∑ a : Fin n, ∑ b : Fin n, D a b) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hmid : ∑ x : Fin n, ∑ x_1 : Fin n, (y.ofLp x_1 + y.ofLp x - D x_1 x) =
          (n : ℝ) * ∑ k : Fin n, y.ofLp k + (n : ℝ) * ∑ k : Fin n, y.ofLp k -
            ∑ a : Fin n, ∑ b : Fin n, D a b := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun x x_1 ↦ D x_1 x)]
      rw [hmid]; ring
    rw [hsum, one_div_mul_one_div, hsq, dotProduct_onesVec_left, dotProduct_onesVec_left]
    have hDe : ∑ k : Fin n, (D *ᵥ onesVec n) k = ∑ a : Fin n, ∑ b : Fin n, D a b := by
      simp [Matrix.mulVec, dotProduct]
    rw [hDe]; field_simp [hn0]; ring
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, helmertOrthogonal_apply_inl,
      helmertOrthogonal_apply_inr, edmBorderMatrix_apply, helmertBorderRaw_inl_inr]
    have h1 : ∑ x : Fin n,
        (∑ x_1 : Fin n, 1 / √(n : ℝ) * (y.ofLp x_1 + y.ofLp x - D x_1 x)) * V x j =
        (1 / √(n : ℝ)) * ((∑ a : Fin n, y.ofLp a) * (∑ x : Fin n, V x j) +
          (n : ℝ) * (∑ x : Fin n, y.ofLp x * V x j) -
          ∑ x : Fin n, (∑ a : Fin n, D a x) * V x j) := by
      simp_rw [← Finset.mul_sum, mul_assoc]; rw [← Finset.mul_sum]; congr 1
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_mul, add_mul]
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [h1, hVcol j, mul_zero, zero_add]
    have hRHS : √(n : ℝ) * (Vᵀ *ᵥ (y.ofLp - (1 / (n : ℝ)) • (Dᵀ *ᵥ onesVec n))) j =
        √(n : ℝ) * ∑ x : Fin n, y.ofLp x * V x j -
          (√(n : ℝ) * (1 / (n : ℝ))) * ∑ x : Fin n, (∑ a : Fin n, D a x) * V x j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, onesVec_apply, mul_one, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · (conv_lhs => rw [Finset.mul_sum]); (conv_rhs => rw [Finset.mul_sum])
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hRHS, mul_sub, ← mul_assoc, hdiv1, hdiv2]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, helmertOrthogonal_apply_inl,
      helmertOrthogonal_apply_inr, edmBorderMatrix_apply, helmertBorderRaw_inr_inl]
    have h1 :
        ∑ x : Fin n,
          (∑ x_1 : Fin n, V x_1 i * (y.ofLp x_1 + y.ofLp x - D x_1 x)) * (1 / √(n : ℝ)) =
          (1 / √(n : ℝ)) *
            ((n : ℝ) * (∑ a : Fin n, V a i * y.ofLp a) +
              (∑ a : Fin n, V a i) * (∑ x : Fin n, y.ofLp x) -
              ∑ a : Fin n, V a i * ∑ x : Fin n, D a x) := by
      simp_rw [← Finset.sum_mul, mul_comm _ (1 / √(n : ℝ))]; congr 1
      rw [Finset.sum_comm]
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [h1, hVcol i, zero_mul, add_zero]
    have hRHS :
        √(n : ℝ) * (Vᵀ *ᵥ (y.ofLp - (1 / (n : ℝ)) • (D *ᵥ onesVec n))) i =
          √(n : ℝ) * ∑ a : Fin n, V a i * y.ofLp a -
            (√(n : ℝ) * (1 / (n : ℝ))) * ∑ a : Fin n, V a i * ∑ x : Fin n, D a x := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, onesVec_apply, mul_one, mul_sub, Finset.sum_sub_distrib]
      congr 1
      conv_lhs => rw [Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hRHS, mul_sub, ← mul_assoc, hdiv1, hdiv2]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, helmertOrthogonal_apply_inr,
      edmBorderMatrix_apply, helmertBorderRaw_inr_inr]
    have h1 :
        ∑ x : Fin n, (∑ x_1 : Fin n, V x_1 i * (y.ofLp x_1 + y.ofLp x - D x_1 x)) * V x j =
          (∑ a : Fin n, V a i * y.ofLp a) * (∑ x : Fin n, V x j) +
            (∑ a : Fin n, V a i) * (∑ x : Fin n, y.ofLp x * V x j) -
            ∑ x : Fin n, (∑ a : Fin n, V a i * D a x) * V x j := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_mul,
        add_mul, ← Finset.sum_mul]
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [h1, hVcol j, hVcol i, mul_zero, zero_mul, add_zero, zero_sub]

/-- Row-sum identity `(1 / n) • (D *ᵥ e) = diag(B) + (eᵀ diag(B) / n) • e` for an origin-centered
affinely spanning configuration `p`. -/
theorem one_div_card_smul_distMatrix_mulVec_onesVec {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p) :
    (1 / (n : ℝ)) • (distMatrix p *ᵥ onesVec n) =
      Matrix.diag (gramMatrix p) +
        (dotProduct (onesVec n) (Matrix.diag (gramMatrix p)) / (n : ℝ)) • onesVec n := by
  have hn0 : (n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := card_pos_of_isCenteredSpanningConfig hp; omega)
  let b := Matrix.diag (gramMatrix p)
  have hDe : distMatrix p *ᵥ onesVec n = (n : ℝ) • b + dotProduct (onesVec n) b • onesVec n := by
    rw [distMatrix_eq_vecMulVec_sub_two_gramMatrix p, Matrix.sub_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, gramMatrix_mulVec_onesVec hp, smul_zero, sub_zero]
    ext i; rw [dotProduct_onesVec_left]
    simp only [b, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, onesVec_apply, mul_one,
      one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hDe, smul_add, smul_smul, smul_smul, one_div_mul_cancel hn0, one_smul, one_div_mul_eq_div]

/-- Total distance-sum identity `(eᵀ D e) / n = 2 eᵀ diag(B)` for an origin-centered affinely
spanning configuration `p`. -/
theorem dotProduct_onesVec_distMatrix_mulVec_onesVec_div {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p) :
    dotProduct (onesVec n) (distMatrix p *ᵥ onesVec n) / (n : ℝ) =
      2 * dotProduct (onesVec n) (Matrix.diag (gramMatrix p)) := by
  have hn0 : (n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := card_pos_of_isCenteredSpanningConfig hp; omega)
  have h := congr_arg (dotProduct (onesVec n)) (one_div_card_smul_distMatrix_mulVec_onesVec hp)
  rw [dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_onesVec_self, smul_eq_mul,
    smul_eq_mul, one_div_mul_eq_div, div_mul_cancel₀ _ hn0] at h
  linarith

/-- For an origin-centered spanning configuration `p` and Helmert submatrix `V`,
`helmertBorderRaw (distMatrix p) V y` simplifies to
`helmertBorderMatrix (gramMatrix p) V (projectedGram (distMatrix p) V) y`. -/
theorem helmertBorderRaw_eq_helmertBorderMatrix {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hV : IsHelmertSubmatrix V)
    (y : EuclideanSpace ℝ (Fin n)) :
    helmertBorderRaw (distMatrix p) V y =
      helmertBorderMatrix (gramMatrix p) V (projectedGram (distMatrix p) V) y := by
  have hvec :
      Vᵀ *ᵥ (y.ofLp - (Matrix.diag (gramMatrix p) +
        (dotProduct (onesVec n) (Matrix.diag (gramMatrix p)) / (n : ℝ)) • onesVec n)) =
        Vᵀ *ᵥ (y.ofLp - Matrix.diag (gramMatrix p)) := by
    rw [sub_add_eq_sub_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
      hV.transpose_mulVec_onesVec, smul_zero, sub_zero]
  ext c₁ c₂
  rcases c₁ with i | i <;> rcases c₂ with j | j
  · simp only [helmertBorderRaw_inl_inl, helmertBorderMatrix_inl_inl,
      dotProduct_onesVec_distMatrix_mulVec_onesVec_div hp, dotProduct_sub]; ring
  · simp only [helmertBorderRaw_inl_inr, helmertBorderMatrix_inl_inr, (isSymm_distMatrix p).eq,
      one_div_card_smul_distMatrix_mulVec_onesVec hp, hvec]
  · simp only [helmertBorderRaw_inr_inl, helmertBorderMatrix_inr_inl,
      one_div_card_smul_distMatrix_mulVec_onesVec hp, hvec]
  · simp only [helmertBorderRaw_inr_inr, helmertBorderMatrix_inr_inr, projectedGram_apply]; ring

/-- Orthogonal Helmert conjugation identity
`Qᵀ * edmBorderMatrix D y * Q = helmertBorderMatrix B V X y` for an origin-centered spanning
configuration `p` and Helmert submatrix `V`. -/
theorem helmertOrthogonal_conj_edmBorderMatrix {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hV : IsHelmertSubmatrix V)
    (y : EuclideanSpace ℝ (Fin n)) :
    (helmertOrthogonal V)ᵀ * edmBorderMatrix (distMatrix p) y * helmertOrthogonal V =
      helmertBorderMatrix (gramMatrix p) V (projectedGram (distMatrix p) V) y :=
  (helmertOrthogonal_conj_edmBorderMatrix_eq_raw (distMatrix p) hV y).trans
    (helmertBorderRaw_eq_helmertBorderMatrix hp hV y)

/-- Self-consistency of `y` for `(distMatrix p, r)` is equivalent to positive semidefiniteness and
rank `r` of `helmertBorderMatrix (gramMatrix p) V (projectedGram (distMatrix p) V) y`. -/
theorem isSelfConsistent_iff_helmertBorderMatrix {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hV : IsHelmertSubmatrix V)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsSelfConsistent (distMatrix p) r y ↔
      (helmertBorderMatrix (gramMatrix p) V (projectedGram (distMatrix p) V) y).PosSemidef ∧
        (helmertBorderMatrix (gramMatrix p) V (projectedGram (distMatrix p) V) y).rank = r := by
  have hQ2 : helmertOrthogonal V * (helmertOrthogonal V)ᵀ = 1 := (isHelmertSubmatrix_iff.mp hV).2.2
  rw [isSelfConsistent_iff_edmBorderMatrix (isSymm_distMatrix p) (distMatrix_apply_self p),
    ← posSemidef_transpose_mul_self_iff hQ2, ← rank_transpose_mul_self hQ2,
    helmertOrthogonal_conj_edmBorderMatrix hp hV y]

/-- Equivalence between the primary EDM-constrained GPS problem `IsOptimalGPS` and its
Helmert-bordered PSD rank-`r` reformulation `IsOptimalBorderGPS`. -/
theorem isOptimalGPS_iff_isOptimalBorderGPS {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hp : IsCenteredSpanningConfig p)
    {V : Matrix (Fin n) (Fin (n - 1)) ℝ} (hV : IsHelmertSubmatrix V)
    (dm yStar : EuclideanSpace ℝ (Fin n)) :
    IsOptimalGPS (distMatrix p) r dm yStar ↔
      IsOptimalBorderGPS (gramMatrix p) V (projectedGram (distMatrix p) V) r dm yStar := by
  simp only [isOptimalGPS_iff, isOptimalBorderGPS_iff,
    isSelfConsistent_iff_helmertBorderMatrix hp hV, and_assoc]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun _ ↦ ⟨fun h h1 h2 ↦ h ⟨h1, h2⟩, fun h ⟨h1, h2⟩ ↦ h h1 h2⟩

/-! ### Geometric range realization and equivalence with unconstrained nonlinear least squares -/

/-- If `p : Fin n → EuclideanSpace ℝ (Fin r)` affinely spans `ℝ^r`, any point `q` in `ℝ^r` is
uniquely determined by its squared Euclidean distances `‖p i - q‖ ^ 2`. -/
theorem eq_of_forall_norm_sub_sq_eq {n r : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin r)}
    (hspan : affineSpan ℝ (Set.range p) = ⊤) {q₁ q₂ : EuclideanSpace ℝ (Fin r)}
    (hq : ∀ i, ‖p i - q₁‖ ^ 2 = ‖p i - q₂‖ ^ 2) : q₁ = q₂ := by
  let i₀ : Fin n := ⟨0, pos_of_affineSpan_eq_top hspan⟩
  have hortho (i : Fin n) : ⟪p i - p i₀, q₁ - q₂⟫ = 0 := by
    have hi := hq i; have hi₀ := hq i₀
    rw [norm_sub_sq_real, norm_sub_sq_real] at hi hi₀
    have hlin :
        2 * ⟪p i - p i₀, q₁ - q₂⟫ =
          (‖p i‖ ^ 2 - 2 * ⟪p i, q₂⟫ + ‖q₂‖ ^ 2 - (‖p i‖ ^ 2 - 2 * ⟪p i, q₁⟫ + ‖q₁‖ ^ 2)) -
            (‖p i₀‖ ^ 2 - 2 * ⟪p i₀, q₂⟫ + ‖q₂‖ ^ 2 -
              (‖p i₀‖ ^ 2 - 2 * ⟪p i₀, q₁⟫ + ‖q₁‖ ^ 2)) := by
      simp only [inner_sub_left, inner_sub_right]; ring
    linarith
  have hspan_v : Submodule.span ℝ (Set.range fun i ↦ p i -ᵥ p i₀) = ⊤ := by
    rw [← vectorSpan_range_eq_span_range_vsub_right ℝ p i₀,
      AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ hspan]
  have hall : ∀ w ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin r))), ⟪w, q₁ - q₂⟫ = 0 := by
    rw [← hspan_v]
    intro w hw
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, RCLike.conj_to_real, mul_zero]) hw
    rintro _ ⟨i, rfl⟩; exact hortho i
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall (q₁ - q₂) trivial))

/-- **Geometric characterization of pseudorange self-consistency.** When `p` affinely spans `ℝ^r`,
`y` is self-consistent for `(distMatrix p, r)` if and only if `y` is the exact vector of squared
distances `y_i = ‖p_i - q‖²` to some receiver position `q : EuclideanSpace ℝ (Fin r)`. -/
theorem isSelfConsistent_distMatrix_iff_exists_point {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsSelfConsistent (distMatrix p) r y ↔
      ∃ q : EuclideanSpace ℝ (Fin r), ∀ i, y.ofLp i = ‖p i - q‖ ^ 2 := by
  rw [isSelfConsistent_iff, isEDMOfEmbeddingDim_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, pAug, hAug, hdim⟩
    let i₀ : Fin n := ⟨0, pos_of_affineSpan_eq_top hspan⟩
    let v : Fin n → EuclideanSpace ℝ (Fin r) := fun i ↦ p i - p i₀
    let v' : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦ pAug i.succ - pAug i₀.succ
    have hdist (i j : Fin n) : ‖pAug i.succ - pAug j.succ‖ ^ 2 = ‖p i - p j‖ ^ 2 := by
      simpa [augmentedEDM_succ_succ, distMatrix_apply] using
        (congr_fun (congr_fun hAug i.succ) j.succ).symm
    have hinner (i j : Fin n) : ⟪v' i, v' j⟫ = ⟪v i, v j⟫ := by
      have hij : ‖v' i - v' j‖ ^ 2 = ‖v i - v j‖ ^ 2 := by
        simpa [v', v, sub_sub_sub_cancel_right] using hdist i j
      have hi : ‖v' i‖ ^ 2 = ‖v i‖ ^ 2 := hdist i i₀
      have hj : ‖v' j‖ ^ 2 = ‖v j‖ ^ 2 := hdist j i₀
      rw [norm_sub_sq_real (v' i) (v' j), norm_sub_sq_real (v i) (v j), hi, hj] at hij
      linarith
    let Φ : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
      { toFun := fun c ↦ ∑ i : Fin n, c i • v i
        map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun s a ↦ by simp [Finset.smul_sum, smul_smul] }
    let Φ' : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
      { toFun := fun c ↦ ∑ i : Fin n, c i • v' i
        map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun s a ↦ by simp [Finset.smul_sum, smul_smul] }
    have hΦ_norm (c : Fin n → ℝ) : ‖Φ' c‖ ^ 2 = ‖Φ c‖ ^ 2 := by
      simp only [Φ', Φ, LinearMap.coe_mk, AddHom.coe_mk, ← real_inner_self_eq_norm_sq,
        sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hinner]
    have hΦ_surj : Function.Surjective Φ := by
      rw [← LinearMap.range_eq_top, eq_top_iff]
      have hspan_v : Submodule.span ℝ (Set.range v) = ⊤ := by
        simpa [v] using (vectorSpan_range_eq_span_range_vsub_right ℝ p i₀).symm.trans
          (AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ hspan)
      rw [← hspan_v, Submodule.span_le]
      rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, by simp [Φ, Pi.single_apply]⟩
    obtain ⟨R, hR⟩ := Φ.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top_of_surjective Φ hΦ_surj)
    have hRx (z : EuclideanSpace ℝ (Fin r)) : Φ (R z) = z := by
      simpa using LinearMap.congr_fun hR z
    let T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := Φ'.comp R
    have hT_comp (c : Fin n → ℝ) : T (Φ c) = Φ' c := by
      have hker : Φ (R (Φ c) - c) = 0 := by rw [map_sub, hRx (Φ c), sub_self]
      have hn_zero : ‖Φ' (R (Φ c) - c)‖ ^ 2 = 0 := by rw [hΦ_norm, hker, norm_zero, sq, mul_zero]
      have hsub0 : Φ' (R (Φ c) - c) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn_zero)
      rw [map_sub] at hsub0; exact sub_eq_zero.mp hsub0
    have hT_v (i : Fin n) : T (v i) = v' i := by
      have hv_eq : Φ (Pi.single i 1) = v i := by simp [Φ, Pi.single_apply]
      have hv'_eq : Φ' (Pi.single i 1) = v' i := by simp [Φ', Pi.single_apply]
      rw [← hv_eq, hT_comp, hv'_eq]
    have hT_norm (x : EuclideanSpace ℝ (Fin r)) : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
      dsimp [T]; rw [hΦ_norm, hRx x]
    have hT_inj : Function.Injective T := fun x₁ x₂ hx ↦ by
      have hsub : T (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
      have h0 : ‖x₁ - x₂‖ ^ 2 = 0 := by rw [← hT_norm, hsub, norm_zero, sq, mul_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    have hT_le : LinearMap.range T ≤ vectorSpan ℝ (Set.range pAug) := by
      rintro _ ⟨x, rfl⟩; dsimp [T, Φ']
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (vsub_mem_vectorSpan ℝ (Set.mem_range_self i.succ) (Set.mem_range_self i₀.succ))
    have hT_range : LinearMap.range T = vectorSpan ℝ (Set.range pAug) :=
      Submodule.eq_of_le_of_finrank_eq hT_le
        (by rw [LinearMap.finrank_range_of_inj hT_inj, finrank_euclideanSpace_fin, hdim])
    have hp0_mem : pAug 0 - pAug i₀.succ ∈ LinearMap.range T := by
      rw [hT_range]; exact vsub_mem_vectorSpan ℝ (Set.mem_range_self 0) (Set.mem_range_self i₀.succ)
    rcases hp0_mem with ⟨w, hw⟩
    refine ⟨p i₀ + w, fun i ↦ ?_⟩
    have hyi : y.ofLp i = ‖pAug i.succ - pAug 0‖ ^ 2 := by
      simpa [augmentedEDM_succ_zero, distMatrix_apply] using congr_fun (congr_fun hAug i.succ) 0
    have hdiff : p i - (p i₀ + w) = v i - w := by dsimp [v]; abel
    have hv'diff : v' i - (pAug 0 - pAug i₀.succ) = pAug i.succ - pAug 0 := by dsimp [v']; abel
    rw [hyi, hdiff, ← hT_norm, map_sub, hT_v, hw, hv'diff]
  · rintro ⟨q, hq⟩
    let pAug : Fin (n + 1) → EuclideanSpace ℝ (Fin r) := Fin.cases q p
    refine ⟨r, pAug, ?_, ?_⟩
    · ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
        simp [pAug, hq, norm_sub_rev]
    · have htop : vectorSpan ℝ (Set.range pAug) = ⊤ := by
        rw [eq_top_iff, ← AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ hspan]
        exact vectorSpan_mono ℝ fun _ ⟨i, hi⟩ ↦ ⟨i.succ, hi⟩
      rw [htop, finrank_top, finrank_euclideanSpace_fin]

/-- Evaluating `gpsObjective dm` on the geometric squared-distance vector
`i ↦ ‖p i - q‖ ^ 2` reproduces the unconstrained nonlinear least-squares objective
`nlpObjective p dm q`. -/
theorem gpsObjective_toLp_norm_sub_sq_eq_nlpObjective {n r : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin r)) (dm : EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin r)) :
    gpsObjective dm (WithLp.toLp 2 (fun i ↦ ‖p i - q‖ ^ 2)) = nlpObjective p dm q := by
  rw [gpsObjective_def, nlpObjective_def, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- **Equivalence of nonlinear least squares and EDM-constrained GPS localization.** When the
satellite configuration `p` affinely spans `ℝ^r`, `qStar` minimizes the unconstrained nonlinear
least-squares objective `nlpObjective p dm` if and only if `i ↦ ‖p i - qStar‖ ^ 2` solves
`IsOptimalGPS (distMatrix p) r dm`. -/
theorem isOptimalNLP_iff_isOptimalGPS {n r : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin r)} (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (dm : EuclideanSpace ℝ (Fin n)) (qStar : EuclideanSpace ℝ (Fin r)) :
    IsOptimalNLP p dm qStar ↔
      IsOptimalGPS (distMatrix p) r dm (WithLp.toLp 2 (fun i ↦ ‖p i - qStar‖ ^ 2)) := by
  let yStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ ‖p i - qStar‖ ^ 2)
  have hyStar : IsSelfConsistent (distMatrix p) r yStar :=
    (isSelfConsistent_distMatrix_iff_exists_point hspan yStar).mpr ⟨qStar, fun _ ↦ rfl⟩
  rw [isOptimalNLP_iff, isOptimalGPS_iff]
  refine ⟨fun hNLP ↦ ⟨hyStar, fun y hy ↦ ?_⟩, fun ⟨_, hGPS⟩ q ↦ ?_⟩
  · obtain ⟨q, hq⟩ := (isSelfConsistent_distMatrix_iff_exists_point hspan y).mp hy
    have hy_eq : y = WithLp.toLp 2 (fun i ↦ ‖p i - q‖ ^ 2) := by ext i; exact hq i
    rw [hy_eq, gpsObjective_toLp_norm_sub_sq_eq_nlpObjective,
      gpsObjective_toLp_norm_sub_sq_eq_nlpObjective]
    exact hNLP q
  · let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ ‖p i - q‖ ^ 2)
    have hy : IsSelfConsistent (distMatrix p) r y :=
      (isSelfConsistent_distMatrix_iff_exists_point hspan y).mpr ⟨q, fun _ ↦ rfl⟩
    simpa [y, yStar, gpsObjective_toLp_norm_sub_sq_eq_nlpObjective] using hGPS y hy

end Papers.arxiv_2507_04358
