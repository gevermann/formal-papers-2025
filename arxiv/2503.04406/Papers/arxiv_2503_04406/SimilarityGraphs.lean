module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Seung Roh, Joo-Young Kim, Jin-Duk Park,
   Won-Yong Shin, "Training-free Adjustable Polynomial Graph Filtering for Ultra-fast Multimodal
   Recommendation", arXiv:2503.04406 (v1), https://arxiv.org/abs/2503.04406. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TotalPositivity.PosDefCriterion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Matrix.RayleighBound

/-!
# Similarity Graphs for User–Item Interactions and Multimodal Features

This module formalizes the construction and spectral analysis of item–item similarity graphs
from `arXiv:2503.04406v1` under standard Lean axioms:

1. **Asymmetric normalization & interaction similarity graph**: `rowDegree`, `colDegree`,
   `asymNorm`, `interactionRawGraph`, and the Hadamard-adjusted `interactionGraph`, with
   symmetry, Hermiticity, positive semidefiniteness of the unadjusted graph, and entrywise
   nonnegativity.
2. **Symmetric-normalization `[0, 1]` spectral enclosure**: for entrywise nonnegative rating
   matrices `R`, every eigenvalue and every point of the real spectrum of
   `interactionGraph R (1 / 2) 1` lies in `[0, 1]`.
3. **Asymmetric spectral-escape witness**: concrete rating matrix `escapeRatingMatrix` showing
   that asymmetric normalization `(α = 0, s = 1)` can produce eigenvalues strictly greater than
   `1`.
4. **Multimodal cosine similarity, top-k binarization, and modality graphs**: `cosineSimilarity`
   (connected to `EuclideanSpace ℝ D` inner products and norms, bounded by `1` in magnitude),
   order-based `topKBinary` sparsification, `modalityRawGraph`, and `modalityGraph`, together with
   its `[0, 1]` spectral enclosure under symmetric normalization.
-/

public section

namespace Papers.arxiv_2503_04406

open scoped Matrix BigOperators InnerProductSpace

/-! ### 1. Asymmetric Normalization and Interaction Similarity Graphs -/

section InteractionGraph

/-- Row degree `∑ i, R u i` of a matrix `R` at row index `u`. -/
def rowDegree {U I : Type*} [Fintype I] (R : Matrix U I ℝ) (u : U) : ℝ :=
  ∑ i : I, R u i

theorem rowDegree_def {U I : Type*} [Fintype I] (R : Matrix U I ℝ) :
    rowDegree R = fun u ↦ ∑ i : I, R u i := by
  rfl

@[simp]
theorem rowDegree_apply {U I : Type*} [Fintype I] (R : Matrix U I ℝ) (u : U) :
    rowDegree R u = ∑ i : I, R u i := by
  rfl

/-- Row degrees of an entrywise nonnegative matrix are nonnegative. -/
theorem rowDegree_nonneg {U I : Type*} [Fintype I] {R : Matrix U I ℝ}
    (hR : ∀ u i, 0 ≤ R u i) (u : U) : 0 ≤ rowDegree R u :=
  Finset.sum_nonneg fun i _ ↦ hR u i

/-- Column degree `∑ u, R u i` of a matrix `R` at column index `i`. -/
def colDegree {U I : Type*} [Fintype U] (R : Matrix U I ℝ) (i : I) : ℝ :=
  ∑ u : U, R u i

theorem colDegree_def {U I : Type*} [Fintype U] (R : Matrix U I ℝ) :
    colDegree R = fun i ↦ ∑ u : U, R u i := by
  rfl

@[simp]
theorem colDegree_apply {U I : Type*} [Fintype U] (R : Matrix U I ℝ) (i : I) :
    colDegree R i = ∑ u : U, R u i := by
  rfl

/-- Column degrees of an entrywise nonnegative matrix are nonnegative. -/
theorem colDegree_nonneg {U I : Type*} [Fintype U] {R : Matrix U I ℝ}
    (hR : ∀ u i, 0 ≤ R u i) (i : I) : 0 ≤ colDegree R i :=
  Finset.sum_nonneg fun u _ ↦ hR u i

/-- Asymmetrically degree-normalized matrix `D_r^(-α) * R * D_c^(α - 1)`. -/
noncomputable def asymNorm {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] (R : Matrix U I ℝ) (α : ℝ) : Matrix U I ℝ :=
  Matrix.diagonal (fun u ↦ (rowDegree R u) ^ (-α)) * R *
    Matrix.diagonal (fun i ↦ (colDegree R i) ^ (α - 1))

theorem asymNorm_def {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] (R : Matrix U I ℝ) (α : ℝ) :
    asymNorm R α =
      Matrix.diagonal (fun u ↦ (rowDegree R u) ^ (-α)) * R *
        Matrix.diagonal (fun i ↦ (colDegree R i) ^ (α - 1)) := by
  rfl

@[simp]
theorem asymNorm_apply {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] (R : Matrix U I ℝ) (α : ℝ) (u : U) (i : I) :
    asymNorm R α u i = (rowDegree R u) ^ (-α) * R u i * (colDegree R i) ^ (α - 1) := by
  rw [asymNorm_def]
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Asymmetric normalization preserves entrywise nonnegativity. -/
theorem asymNorm_nonneg {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (α : ℝ) (u : U) (i : I) : 0 ≤ asymNorm R α u i := by
  rw [asymNorm_apply]
  exact mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (rowDegree_nonneg hR u) _) (hR u i))
    (Real.rpow_nonneg (colDegree_nonneg hR i) _)

/-- Transpose compatibility of asymmetric degree normalization. -/
theorem asymNorm_transpose {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] (R : Matrix U I ℝ) (α : ℝ) :
    (asymNorm R α)ᵀ = asymNorm Rᵀ (1 - α) := by
  ext i u
  simp only [Matrix.transpose_apply, asymNorm_apply, rowDegree_apply, colDegree_apply]
  have hneg : -(1 - α) = α - 1 := by ring
  have hsub : 1 - α - 1 = -α := by ring
  rw [hneg, hsub]
  ring

/-- Unadjusted item–item interaction similarity graph `(asymNorm R α)ᵀ * asymNorm R α`. -/
noncomputable def interactionRawGraph {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] (R : Matrix U I ℝ) (α : ℝ) : Matrix I I ℝ :=
  (asymNorm R α)ᵀ * asymNorm R α

theorem interactionRawGraph_def {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] (R : Matrix U I ℝ) (α : ℝ) :
    interactionRawGraph R α = (asymNorm R α)ᵀ * asymNorm R α := by
  rfl

@[simp]
theorem interactionRawGraph_apply {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] (R : Matrix U I ℝ) (α : ℝ) (i j : I) :
    interactionRawGraph R α i j = ∑ u : U, asymNorm R α u i * asymNorm R α u j := by
  rw [interactionRawGraph_def]
  simp [Matrix.mul_apply]

/-- The unadjusted interaction similarity graph is symmetric. -/
theorem isSymm_interactionRawGraph {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] (R : Matrix U I ℝ) (α : ℝ) :
    (interactionRawGraph R α).IsSymm := by
  rw [Matrix.IsSymm, interactionRawGraph_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The unadjusted interaction similarity graph is Hermitian. -/
theorem isHermitian_interactionRawGraph {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] (R : Matrix U I ℝ) (α : ℝ) :
    (interactionRawGraph R α).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_interactionRawGraph R α

/-- The unadjusted interaction similarity graph is positive semidefinite. -/
theorem posSemidef_interactionRawGraph {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] (R : Matrix U I ℝ) (α : ℝ) :
    (interactionRawGraph R α).PosSemidef := by
  rw [interactionRawGraph_def]
  exact Matrix.posSemidef_transpose_mul_self (asymNorm R α)

/-- The unadjusted interaction similarity graph of a nonnegative matrix is nonnegative. -/
theorem interactionRawGraph_nonneg {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (α : ℝ) (i j : I) : 0 ≤ interactionRawGraph R α i j := by
  rw [interactionRawGraph_apply]
  exact Finset.sum_nonneg fun u _ ↦
    mul_nonneg (asymNorm_nonneg hR α u i) (asymNorm_nonneg hR α u j)

/-- Hadamard-adjusted item–item interaction similarity graph. -/
noncomputable def interactionGraph {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] (R : Matrix U I ℝ) (α s : ℝ) : Matrix I I ℝ :=
  (interactionRawGraph R α).hadamardPow s

theorem interactionGraph_def {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] (R : Matrix U I ℝ) (α s : ℝ) :
    interactionGraph R α s = (interactionRawGraph R α).hadamardPow s := by
  rfl

@[simp]
theorem interactionGraph_apply {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] (R : Matrix U I ℝ) (α s : ℝ) (i j : I) :
    interactionGraph R α s i j = (interactionRawGraph R α i j) ^ s := by
  rw [interactionGraph_def, Matrix.hadamardPow_apply]

@[simp]
theorem interactionGraph_one {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] (R : Matrix U I ℝ) (α : ℝ) :
    interactionGraph R α 1 = interactionRawGraph R α := by
  rw [interactionGraph_def, Matrix.hadamardPow_one]

/-- The Hadamard-adjusted interaction similarity graph is symmetric. -/
theorem isSymm_interactionGraph {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] (R : Matrix U I ℝ) (α s : ℝ) :
    (interactionGraph R α s).IsSymm := by
  rw [Matrix.IsSymm, interactionGraph_def, ← Matrix.hadamardPow_transpose]
  congr 1
  exact isSymm_interactionRawGraph R α

/-- The Hadamard-adjusted interaction similarity graph is Hermitian. -/
theorem isHermitian_interactionGraph {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] (R : Matrix U I ℝ) (α s : ℝ) :
    (interactionGraph R α s).IsHermitian :=
  Matrix.hadamardPow_isHermitian (isHermitian_interactionRawGraph R α) s

/-- The Hadamard-adjusted interaction similarity graph of a nonnegative matrix is nonnegative. -/
theorem interactionGraph_nonneg {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (α s : ℝ) (i j : I) : 0 ≤ interactionGraph R α s i j := by
  rw [interactionGraph_apply]
  exact Real.rpow_nonneg (interactionRawGraph_nonneg hR α i j) s

end InteractionGraph

/-! ### 2. Symmetric Normalization `[0, 1]` Spectral Enclosure -/

section SymmetricSpectralEnclosure

private lemma rpow_neg_half_sq_mul_le_one {a : ℝ} (ha : 0 ≤ a) :
    (a ^ (-(1 / 2 : ℝ))) ^ 2 * a ≤ 1 := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · have hsq : (a ^ (-(1 / 2 : ℝ))) ^ 2 = a⁻¹ := by
      rw [sq, ← Real.rpow_add ha_pos]
      norm_num [Real.rpow_neg_one]
    rw [hsq, inv_mul_cancel₀ ha_pos.ne']

/-- Quadratic form of the symmetrically normalized interaction graph satisfies `0 ≤ yᵀ P y ≤ yᵀ y`
for every entrywise nonnegative matrix `R` and vector `y`. -/
theorem dotProduct_interactionRawGraph_half_le {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (y : I → ℝ) :
    0 ≤ y ⬝ᵥ (interactionRawGraph R (1 / 2) *ᵥ y) ∧
      y ⬝ᵥ (interactionRawGraph R (1 / 2) *ᵥ y) ≤ y ⬝ᵥ y := by
  have hquad : y ⬝ᵥ (interactionRawGraph R (1 / 2) *ᵥ y) =
      ∑ u : U, (∑ i : I, asymNorm R (1 / 2) u i * y i) ^ 2 := by
    rw [interactionRawGraph_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec, sq]
  refine ⟨?_, ?_⟩
  · rw [hquad]
    exact Finset.sum_nonneg fun u _ ↦ sq_nonneg _
  · rw [hquad]
    let f : U → I → ℝ := fun u i ↦ (rowDegree R u) ^ (-(1 / 2 : ℝ)) * Real.sqrt (R u i)
    let g : U → I → ℝ := fun u i ↦ Real.sqrt (R u i) * (colDegree R i) ^ (-(1 / 2 : ℝ)) * y i
    have hfg (u : U) (i : I) : asymNorm R (1 / 2) u i * y i = f u i * g u i := by
      rw [asymNorm_apply]
      have hsub : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hsub]
      calc (rowDegree R u) ^ (-(1 / 2 : ℝ)) * R u i * (colDegree R i) ^ (-(1 / 2 : ℝ)) * y i
          = (rowDegree R u) ^ (-(1 / 2 : ℝ)) * (Real.sqrt (R u i) * Real.sqrt (R u i)) *
              (colDegree R i) ^ (-(1 / 2 : ℝ)) * y i := by
            rw [Real.mul_self_sqrt (hR u i)]
        _ = f u i * g u i := by
            dsimp only [f, g]
            ring
    have hrow (u : U) : (∑ i : I, asymNorm R (1 / 2) u i * y i) ^ 2 ≤ ∑ i : I, (g u i) ^ 2 := by
      simp_rw [hfg u]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) (f u) (g u)
      have hfnorm : ∑ i : I, (f u i) ^ 2 ≤ 1 := by
        have hsum : ∑ i : I, (f u i) ^ 2 =
            ((rowDegree R u) ^ (-(1 / 2 : ℝ))) ^ 2 * rowDegree R u := by
          simp only [f, mul_pow, Real.sq_sqrt (hR u _), ← Finset.mul_sum, rowDegree_apply]
        rw [hsum]
        exact rpow_neg_half_sq_mul_le_one (rowDegree_nonneg hR u)
      calc (∑ i : I, f u i * g u i) ^ 2
          ≤ (∑ i : I, (f u i) ^ 2) * ∑ i : I, (g u i) ^ 2 := hcs
        _ ≤ 1 * ∑ i : I, (g u i) ^ 2 :=
            mul_le_mul_of_nonneg_right hfnorm (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = ∑ i : I, (g u i) ^ 2 := one_mul _
    calc ∑ u : U, (∑ i : I, asymNorm R (1 / 2) u i * y i) ^ 2
        ≤ ∑ u : U, ∑ i : I, (g u i) ^ 2 := Finset.sum_le_sum fun u _ ↦ hrow u
      _ = ∑ i : I, ∑ u : U, (g u i) ^ 2 := Finset.sum_comm
      _ ≤ ∑ i : I, (y i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hcol : ∑ u : U, (g u i) ^ 2 =
              ((colDegree R i) ^ (-(1 / 2 : ℝ))) ^ 2 * colDegree R i * (y i) ^ 2 := by
            have hterm (u : U) :
                (g u i) ^ 2 = (((colDegree R i) ^ (-(1 / 2 : ℝ))) ^ 2 * (y i) ^ 2) * R u i := by
              dsimp only [g]
              rw [mul_pow, mul_pow, Real.sq_sqrt (hR u i)]
              ring
            simp_rw [hterm, ← Finset.mul_sum, colDegree_apply]
            ring
          rw [hcol]
          calc ((colDegree R i) ^ (-(1 / 2 : ℝ))) ^ 2 * colDegree R i * (y i) ^ 2
              ≤ 1 * (y i) ^ 2 :=
                mul_le_mul_of_nonneg_right (rpow_neg_half_sq_mul_le_one (colDegree_nonneg hR i))
                  (sq_nonneg _)
            _ = (y i) ^ 2 := one_mul _
      _ = y ⬝ᵥ y := by simp only [dotProduct, sq]

/-- Every eigenvalue of the symmetrically normalized interaction graph
`interactionGraph R (1 / 2) 1` for an entrywise nonnegative rating matrix `R` lies in `[0, 1]`. -/
theorem eigenvalues_interactionGraph_half_one_mem_Icc {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i) (i : I) :
    (isHermitian_interactionGraph R (1 / 2) 1).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  let hH := isHermitian_interactionGraph R (1 / 2) 1
  let v : I → ℝ := ⇑(hH.eigenvectorBasis i)
  have heig : hH.eigenvalues i = v ⬝ᵥ (interactionRawGraph R (1 / 2) *ᵥ v) := by
    have h1 := hH.eigenvalues_eq i
    rw [RCLike.re_to_real, star_trivial] at h1
    exact h1.trans (congrArg (fun M ↦ v ⬝ᵥ (M *ᵥ v)) (interactionGraph_one R (1 / 2)))
  have hvnorm : v ⬝ᵥ v = 1 := by
    have hunit := hH.eigenvectorBasis.orthonormal.1 i
    have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = v ⬝ᵥ v := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [← hsq, hunit, one_pow]
  have hbound := dotProduct_interactionRawGraph_half_le hR v
  rw [heig]
  exact ⟨hbound.1, hbound.2.trans_eq hvnorm⟩

/-- Sorted eigenvalue (`eigenvalues₀`) form of the `[0, 1]` spectral enclosure for
`interactionGraph R (1 / 2) 1`. -/
theorem eigenvalues₀_interactionGraph_half_one_mem_Icc {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i)
    (k : Fin (Fintype.card I)) :
    (isHermitian_interactionGraph R (1 / 2) 1).eigenvalues₀ k ∈ Set.Icc (0 : ℝ) 1 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
  have heq : (isHermitian_interactionGraph R (1 / 2) 1).eigenvalues₀ k =
      (isHermitian_interactionGraph R (1 / 2) 1).eigenvalues (e k) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [heq]
  exact eigenvalues_interactionGraph_half_one_mem_Icc hR (e k)

/-- The real spectrum of `interactionGraph R (1 / 2) 1` for an entrywise nonnegative rating matrix
`R` is contained in `[0, 1]`. -/
theorem spectrum_interactionGraph_half_one_subset_Icc {U I : Type*} [Fintype U] [Fintype I]
    [DecidableEq U] [DecidableEq I] {R : Matrix U I ℝ} (hR : ∀ u i, 0 ≤ R u i) :
    spectrum ℝ (interactionGraph R (1 / 2) 1) ⊆ Set.Icc (0 : ℝ) 1 := by
  rw [(isHermitian_interactionGraph R (1 / 2) 1).spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact eigenvalues_interactionGraph_half_one_mem_Icc hR i

end SymmetricSpectralEnclosure

/-! ### 3. Asymmetric Spectral-Escape Witness -/

section SpectralEscapeWitness

/-- Concrete `2 × 2` nonnegative rating matrix demonstrating that asymmetric normalization
`(α = 0, s = 1)` can produce eigenvalues strictly greater than `1`. -/
def escapeRatingMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![1, 0]]

theorem escapeRatingMatrix_def :
    escapeRatingMatrix = Matrix.of ![![1, 1], ![1, 0]] := by
  rfl

@[simp]
theorem escapeRatingMatrix_apply (i j : Fin 2) :
    escapeRatingMatrix i j = ![![(1 : ℝ), 1], ![1, 0]] i j := by
  rfl

/-- `escapeRatingMatrix` has nonnegative entries. -/
theorem escapeRatingMatrix_nonneg (i j : Fin 2) : 0 ≤ escapeRatingMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num

/-- Explicit entries of `interactionGraph escapeRatingMatrix 0 1`. -/
theorem interactionGraph_escapeRatingMatrix_eq :
    interactionGraph escapeRatingMatrix 0 1 = Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1]] := by
  ext i j
  rw [interactionGraph_one, interactionRawGraph_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [asymNorm_apply, Fin.sum_univ_two, Real.rpow_neg_one] <;> norm_num

/-- Asymmetric normalization at `(α = 0, s = 1)` escapes `[0, 1]`: the largest eigenvalue of
`interactionGraph escapeRatingMatrix 0 1` is strictly greater than `1`. -/
theorem one_lt_max_eigenvalue_escapeRatingMatrix :
    1 < (isHermitian_interactionGraph escapeRatingMatrix 0 1).eigenvalues₀ ⟨0, by decide⟩ := by
  let P := interactionGraph escapeRatingMatrix 0 1
  let hP := isHermitian_interactionGraph escapeRatingMatrix 0 1
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  have hray := hP.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq y
  have hnorm : ‖y‖ ^ 2 = 5 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [y]
  have hquad : ⟪y, P.toEuclideanLin y⟫_ℝ = 13 / 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hPeq : P = Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1]] :=
      interactionGraph_escapeRatingMatrix_eq
    change (P *ᵥ ![1, 2]) ⬝ᵥ ![1, 2] = 13 / 2
    rw [hPeq, dotProduct, Fin.sum_univ_two]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  rw [hquad, hnorm] at hray
  have hidx : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 2))) = ⟨0, by decide⟩ := rfl
  rw [hidx] at hray
  linarith

end SpectralEscapeWitness

/-! ### 4. Multimodal Cosine Similarity, Top-k Binarization, and Modality Graphs -/

section ModalityGraph

/-- Pairwise cosine similarity matrix of the row feature vectors of `X : Matrix I D ℝ`. -/
noncomputable def cosineSimilarity {I D : Type*} [Fintype D] (X : Matrix I D ℝ) :
    Matrix I I ℝ :=
  Matrix.of fun i j ↦ (X i ⬝ᵥ X j) / (Real.sqrt (X i ⬝ᵥ X i) * Real.sqrt (X j ⬝ᵥ X j))

theorem cosineSimilarity_def {I D : Type*} [Fintype D] (X : Matrix I D ℝ) :
    cosineSimilarity X =
      Matrix.of fun i j ↦ (X i ⬝ᵥ X j) / (Real.sqrt (X i ⬝ᵥ X i) * Real.sqrt (X j ⬝ᵥ X j)) := by
  rfl

@[simp]
theorem cosineSimilarity_apply {I D : Type*} [Fintype D] (X : Matrix I D ℝ) (i j : I) :
    cosineSimilarity X i j =
      (X i ⬝ᵥ X j) / (Real.sqrt (X i ⬝ᵥ X i) * Real.sqrt (X j ⬝ᵥ X j)) := by
  rfl

/-- Cosine similarity matrix is symmetric. -/
theorem isSymm_cosineSimilarity {I D : Type*} [Fintype D] (X : Matrix I D ℝ) :
    (cosineSimilarity X).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, cosineSimilarity_apply]
  rw [dotProduct_comm, mul_comm (Real.sqrt (X j ⬝ᵥ X j))]

/-- Cosine similarity matrix is Hermitian. -/
theorem isHermitian_cosineSimilarity {I D : Type*} [Fintype D] (X : Matrix I D ℝ) :
    (cosineSimilarity X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_cosineSimilarity X

/-- Cosine similarity equals the `EuclideanSpace ℝ D` inner product divided by the product of
Euclidean norms of the row vectors. -/
theorem cosineSimilarity_eq_inner_div_norm {I D : Type*} [Fintype D] (X : Matrix I D ℝ)
    (i j : I) :
    cosineSimilarity X i j =
      ⟪WithLp.toLp 2 (X i), WithLp.toLp 2 (X j)⟫_ℝ /
        (‖WithLp.toLp 2 (X i)‖ * ‖WithLp.toLp 2 (X j)‖) := by
  have hnorm (r : I) : ‖WithLp.toLp 2 (X r)‖ = Real.sqrt (X r ⬝ᵥ X r) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [dotProduct, sq]
  rw [cosineSimilarity_apply, EuclideanSpace.inner_toLp_toLp, star_trivial,
    dotProduct_comm (X j) (X i), hnorm i, hnorm j]

/-- Cosine similarity entries always have absolute value at most `1`. -/
theorem abs_cosineSimilarity_le_one {I D : Type*} [Fintype D] (X : Matrix I D ℝ) (i j : I) :
    |cosineSimilarity X i j| ≤ 1 := by
  rw [cosineSimilarity_eq_inner_div_norm]
  set x := WithLp.toLp 2 (X i)
  set y := WithLp.toLp 2 (X j)
  by_cases h : ‖x‖ * ‖y‖ = 0
  · simp [h]
  · have hpos : 0 < ‖x‖ * ‖y‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg x) (norm_nonneg y)) (Ne.symm h)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_real_inner_le_norm x y

/-- Diagonal cosine similarity of any nonzero row feature vector equals `1`. -/
theorem cosineSimilarity_diag_of_ne_zero {I D : Type*} [Fintype D] {X : Matrix I D ℝ}
    {i : I} (hi : X i ≠ 0) : cosineSimilarity X i i = 1 := by
  rw [cosineSimilarity_eq_inner_div_norm]
  set x := WithLp.toLp 2 (X i)
  have hx : x ≠ 0 := fun h ↦ hi (congrArg WithLp.ofLp h)
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [real_inner_self_eq_norm_sq, sq, div_self (mul_ne_zero hnorm hnorm)]

/-- Top-`k` row-wise binarized mask keeping entries strictly exceeded by fewer than `k` entries in
the same row. -/
noncomputable def topKBinary {I : Type*} [Fintype I] (S : Matrix I I ℝ) (k : ℕ) :
    Matrix I I ℝ :=
  Matrix.of fun i j ↦
    if (Finset.univ.filter fun l : I ↦ S i j < S i l).card < k then 1 else 0

theorem topKBinary_def {I : Type*} [Fintype I] (S : Matrix I I ℝ) (k : ℕ) :
    topKBinary S k =
      Matrix.of fun i j ↦
        if (Finset.univ.filter fun l : I ↦ S i j < S i l).card < k then 1 else 0 := by
  rfl

@[simp]
theorem topKBinary_apply {I : Type*} [Fintype I] (S : Matrix I I ℝ) (k : ℕ) (i j : I) :
    topKBinary S k i j =
      if (Finset.univ.filter fun l : I ↦ S i j < S i l).card < k then 1 else 0 := by
  rfl

/-- Entries of the top-`k` binary mask are nonnegative. -/
theorem topKBinary_nonneg {I : Type*} [Fintype I] (S : Matrix I I ℝ) (k : ℕ) (i j : I) :
    0 ≤ topKBinary S k i j := by
  rw [topKBinary_apply]
  split_ifs <;> norm_num

/-- Every entry of `topKBinary` is either `0` or `1`. -/
theorem topKBinary_zero_or_one {I : Type*} [Fintype I] (S : Matrix I I ℝ) (k : ℕ) (i j : I) :
    topKBinary S k i j = 0 ∨ topKBinary S k i j = 1 := by
  rw [topKBinary_apply]
  split_ifs <;> simp

/-- Top-`0` binarization yields the zero matrix. -/
@[simp]
theorem topKBinary_zero {I : Type*} [Fintype I] (S : Matrix I I ℝ) :
    topKBinary S 0 = 0 := by
  ext i j
  simp [topKBinary_apply]

/-- When `k` is at least the number of items, every entry of `topKBinary` equals `1`. -/
theorem topKBinary_of_card_le {I : Type*} [Fintype I] (S : Matrix I I ℝ) {k : ℕ}
    (hk : Fintype.card I ≤ k) :
    topKBinary S k = Matrix.of fun _ _ ↦ 1 := by
  ext i j
  rw [topKBinary_apply, Matrix.of_apply, ite_eq_left_iff.mpr]
  intro hnot
  exfalso
  apply hnot
  have hlt : (Finset.univ.filter fun l : I ↦ S i j < S i l) ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro huniv
    have hj : j ∈ (Finset.univ.filter fun l : I ↦ S i j < S i l) := by
      rw [huniv]
      exact Finset.mem_univ j
    rw [Finset.mem_filter] at hj
    exact lt_irrefl _ hj.2
  have hcard := Finset.card_lt_card hlt
  rw [Finset.card_univ] at hcard
  exact hcard.trans_le hk

/-- Unadjusted modality-specific item–item similarity graph built from cosine similarity,
top-`k` sparsification, and asymmetric degree normalization. -/
noncomputable def modalityRawGraph {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    (X : Matrix I D ℝ) (k : ℕ) (α : ℝ) : Matrix I I ℝ :=
  asymNorm (topKBinary (cosineSimilarity X) k) α *
    (asymNorm (topKBinary (cosineSimilarity X) k) α)ᵀ

theorem modalityRawGraph_def {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    (X : Matrix I D ℝ) (k : ℕ) (α : ℝ) :
    modalityRawGraph X k α =
      asymNorm (topKBinary (cosineSimilarity X) k) α *
        (asymNorm (topKBinary (cosineSimilarity X) k) α)ᵀ := by
  rfl

@[simp]
theorem modalityRawGraph_apply {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    (X : Matrix I D ℝ) (k : ℕ) (α : ℝ) (i j : I) :
    modalityRawGraph X k α i j =
      ∑ l : I,
        asymNorm (topKBinary (cosineSimilarity X) k) α i l *
          asymNorm (topKBinary (cosineSimilarity X) k) α j l := by
  rw [modalityRawGraph_def]
  simp [Matrix.mul_apply]

/-- The unadjusted modality similarity graph is symmetric. -/
theorem isSymm_modalityRawGraph {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    (X : Matrix I D ℝ) (k : ℕ) (α : ℝ) :
    (modalityRawGraph X k α).IsSymm := by
  rw [Matrix.IsSymm, modalityRawGraph_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The unadjusted modality similarity graph is Hermitian. -/
theorem isHermitian_modalityRawGraph {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    (X : Matrix I D ℝ) (k : ℕ) (α : ℝ) :
    (modalityRawGraph X k α).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_modalityRawGraph X k α

/-- The unadjusted modality similarity graph is positive semidefinite. -/
theorem posSemidef_modalityRawGraph {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    (X : Matrix I D ℝ) (k : ℕ) (α : ℝ) :
    (modalityRawGraph X k α).PosSemidef := by
  rw [modalityRawGraph_def]
  simpa only [Matrix.transpose_transpose] using
    Matrix.posSemidef_transpose_mul_self (asymNorm (topKBinary (cosineSimilarity X) k) α)ᵀ

/-- The unadjusted modality similarity graph has nonnegative entries. -/
theorem modalityRawGraph_nonneg {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    (X : Matrix I D ℝ) (k : ℕ) (α : ℝ) (i j : I) :
    0 ≤ modalityRawGraph X k α i j := by
  rw [modalityRawGraph_apply]
  have hnn := topKBinary_nonneg (cosineSimilarity X) k
  exact Finset.sum_nonneg fun l _ ↦
    mul_nonneg (asymNorm_nonneg hnn α i l) (asymNorm_nonneg hnn α j l)

/-- Hadamard-adjusted modality-specific item–item similarity graph. -/
noncomputable def modalityGraph {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    (X : Matrix I D ℝ) (k : ℕ) (α s : ℝ) : Matrix I I ℝ :=
  (modalityRawGraph X k α).hadamardPow s

theorem modalityGraph_def {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    (X : Matrix I D ℝ) (k : ℕ) (α s : ℝ) :
    modalityGraph X k α s = (modalityRawGraph X k α).hadamardPow s := by
  rfl

@[simp]
theorem modalityGraph_apply {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    (X : Matrix I D ℝ) (k : ℕ) (α s : ℝ) (i j : I) :
    modalityGraph X k α s i j = (modalityRawGraph X k α i j) ^ s := by
  rw [modalityGraph_def, Matrix.hadamardPow_apply]

@[simp]
theorem modalityGraph_one {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    (X : Matrix I D ℝ) (k : ℕ) (α : ℝ) :
    modalityGraph X k α 1 = modalityRawGraph X k α := by
  rw [modalityGraph_def, Matrix.hadamardPow_one]

/-- The Hadamard-adjusted modality similarity graph is symmetric. -/
theorem isSymm_modalityGraph {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    (X : Matrix I D ℝ) (k : ℕ) (α s : ℝ) :
    (modalityGraph X k α s).IsSymm := by
  rw [Matrix.IsSymm, modalityGraph_def, ← Matrix.hadamardPow_transpose]
  congr 1
  exact isSymm_modalityRawGraph X k α

/-- The Hadamard-adjusted modality similarity graph is Hermitian. -/
theorem isHermitian_modalityGraph {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    (X : Matrix I D ℝ) (k : ℕ) (α s : ℝ) :
    (modalityGraph X k α s).IsHermitian :=
  Matrix.hadamardPow_isHermitian (isHermitian_modalityRawGraph X k α) s

/-- The Hadamard-adjusted modality similarity graph has nonnegative entries. -/
theorem modalityGraph_nonneg {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D]
    (X : Matrix I D ℝ) (k : ℕ) (α s : ℝ) (i j : I) :
    0 ≤ modalityGraph X k α s i j := by
  rw [modalityGraph_apply]
  exact Real.rpow_nonneg (modalityRawGraph_nonneg X k α i j) s

/-- Under symmetric normalization (`α = 1 / 2`), the unadjusted modality graph equals the
interaction graph of the transposed top-`k` mask. -/
theorem modalityRawGraph_half_eq_interactionRawGraph {I D : Type*} [Fintype I] [DecidableEq I]
    [Fintype D] (X : Matrix I D ℝ) (k : ℕ) :
    modalityRawGraph X k (1 / 2) =
      interactionRawGraph (topKBinary (cosineSimilarity X) k)ᵀ (1 / 2) := by
  rw [modalityRawGraph_def, interactionRawGraph_def]
  have htr := asymNorm_transpose (topKBinary (cosineSimilarity X) k) (1 / 2)
  have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [hhalf] at htr
  rw [← htr, Matrix.transpose_transpose]

/-- Every eigenvalue of the symmetrically normalized modality graph `modalityGraph X k (1 / 2) 1`
lies in `[0, 1]`. -/
theorem eigenvalues_modalityGraph_half_one_mem_Icc {I D : Type*} [Fintype I] [DecidableEq I]
    [Fintype D] (X : Matrix I D ℝ) (k : ℕ) (i : I) :
    (isHermitian_modalityGraph X k (1 / 2) 1).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  let hH := isHermitian_modalityGraph X k (1 / 2) 1
  let v : I → ℝ := ⇑(hH.eigenvectorBasis i)
  have heig : hH.eigenvalues i =
      v ⬝ᵥ (interactionRawGraph (topKBinary (cosineSimilarity X) k)ᵀ (1 / 2) *ᵥ v) := by
    have h1 := hH.eigenvalues_eq i
    rw [RCLike.re_to_real, star_trivial] at h1
    exact h1.trans (congrArg (fun M ↦ v ⬝ᵥ (M *ᵥ v))
      ((modalityGraph_one X k (1 / 2)).trans (modalityRawGraph_half_eq_interactionRawGraph X k)))
  have hvnorm : v ⬝ᵥ v = 1 := by
    have hunit := hH.eigenvectorBasis.orthonormal.1 i
    have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = v ⬝ᵥ v := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [← hsq, hunit, one_pow]
  have hnn : ∀ j l, 0 ≤ (topKBinary (cosineSimilarity X) k)ᵀ j l := fun j l ↦
    topKBinary_nonneg (cosineSimilarity X) k l j
  have hbound := dotProduct_interactionRawGraph_half_le hnn v
  rw [heig]
  exact ⟨hbound.1, hbound.2.trans_eq hvnorm⟩

/-- The real spectrum of the symmetrically normalized modality graph `modalityGraph X k (1 / 2) 1`
is contained in `[0, 1]`. -/
theorem spectrum_modalityGraph_half_one_subset_Icc {I D : Type*} [Fintype I] [DecidableEq I]
    [Fintype D] (X : Matrix I D ℝ) (k : ℕ) :
    spectrum ℝ (modalityGraph X k (1 / 2) 1) ⊆ Set.Icc (0 : ℝ) 1 := by
  rw [(isHermitian_modalityGraph X k (1 / 2) 1).spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact eigenvalues_modalityGraph_half_one_mem_Icc X k i

end ModalityGraph

end Papers.arxiv_2503_04406
