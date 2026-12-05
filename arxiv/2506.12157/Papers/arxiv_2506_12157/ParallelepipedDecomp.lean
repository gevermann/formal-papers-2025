module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Troy Butler, John Jakeman, Michael Pilosov, Scott Walsh, and Timothy Wildey, "Optimal
Experimental Design Criteria for Data-Consistent Inversion", arXiv:2506.12157 (v1),
https://arxiv.org/abs/2506.12157v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2506_12157.ParallelepipedVolume

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Orthogonal Row Decomposition and Inductive Parallelepiped Factorization

This module formalizes Section 3.2 (`thm:fundamental_decomp`) of Butler, Jakeman, Pilosov, Walsh,
and Wildey (`arXiv:2506.12157v1`), building on `ParallelepipedVolume`:

* `otherRowSpace`, `rowProj`, and `rowPerp`: orthogonal projection of row `k` onto the span of
  the remaining rows and its orthogonal residual `j_k⊥`, together with `otherRowSpace_succAbove`,
  `rank_submatrix_succAbove_eq`, `norm_rowPerp_pos_of_fullRowRank`, and
  `rank_lt_iff_exists_rowPerp_eq_zero`.
* `thm_fundamental_decomp_at_vol`, `thm_fundamental_decomp_at`, `thm_fundamental_decomp`,
  `thm_fundamental_decomp_vol`, and `prod_singularValue_eq_norm_rowPerp_mul`: inductive volume
  and singular-value-product factorization by `‖rowPerp J k‖`.
* `witnessJ` and `witnessJ_verifies_theorems`: concrete `2 × 3` full-row-rank witness verifying
  `lem_prod_singvals_real`, `cor_cross_section_real`, and `thm_fundamental_decomp`.
-/

public section

namespace Papers.arxiv_2506_12157

open MeasureTheory
open scoped Matrix RealInnerProductSpace ENNReal ComplexOrder

/-! ### 1. Orthogonal Row Decomposition and `thm_fundamental_decomp` -/

section FundamentalDecomp

private lemma gram_rowVec {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.gram ℝ (rowVec J) = J * Jᵀ := by
  ext i l
  simp only [Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rowVec_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (J l j) (J i j)

/-- Span of all rows of `J : Matrix (Fin m) (Fin n) ℝ` except the `k`-th row. -/
noncomputable def otherRowSpace {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ {v | ∃ i ≠ k, v = rowVec J i}

/-- Definitional expansion of `otherRowSpace`. -/
theorem otherRowSpace_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    otherRowSpace J k = Submodule.span ℝ {v | ∃ i ≠ k, v = rowVec J i} := by rfl

/-- Orthogonal projection `j_k⁰` of `rowVec J k` onto `otherRowSpace J k`. -/
noncomputable def rowProj {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  (otherRowSpace J k).starProjection (rowVec J k)

/-- Definitional expansion of `rowProj`. -/
theorem rowProj_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    rowProj J k = (otherRowSpace J k).starProjection (rowVec J k) := by rfl

/-- Orthogonal residual `j_k⊥ = j_k - j_k⁰` of the `k`-th row relative to the remaining rows. -/
noncomputable def rowPerp {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  rowVec J k - rowProj J k

/-- Definitional expansion of `rowPerp`. -/
theorem rowPerp_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    rowPerp J k = rowVec J k - rowProj J k := by rfl

/-- Orthogonal decomposition `j_k = j_k⊥ + j_k⁰`. -/
theorem rowVec_eq_rowPerp_add_rowProj {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    rowVec J k = rowPerp J k + rowProj J k := by
  rw [rowPerp_def, sub_add_cancel]

/-- The projection `rowProj J k` lies in `otherRowSpace J k`. -/
theorem rowProj_mem_otherRowSpace {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    rowProj J k ∈ otherRowSpace J k :=
  (otherRowSpace J k).starProjection_apply_mem (rowVec J k)

/-- The residual `rowPerp J k` is orthogonal to `otherRowSpace J k`. -/
theorem rowPerp_mem_orthogonal {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    rowPerp J k ∈ (otherRowSpace J k)ᗮ := by
  rw [rowPerp_def, rowProj_def]
  exact Submodule.sub_starProjection_mem_orthogonal (rowVec J k)

/-- `rowPerp J k` and `rowProj J k` are orthogonal. -/
theorem inner_rowPerp_rowProj_eq_zero {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    ⟪rowPerp J k, rowProj J k⟫ = 0 := by
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp (rowPerp_mem_orthogonal J k) _
    (rowProj_mem_otherRowSpace J k)

/-- Removing row `k` turns `otherRowSpace J k` into `rowSpace (J.submatrix k.succAbove id)`. -/
theorem otherRowSpace_succAbove {m n : ℕ} (J : Matrix (Fin (m + 1)) (Fin n) ℝ)
    (k : Fin (m + 1)) :
    otherRowSpace J k = rowSpace (J.submatrix k.succAbove id) := by
  rw [otherRowSpace_def, rowSpace_def]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨i, hik, rfl⟩
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hik
    refine ⟨j, ?_⟩
    ext a
    simp [hj]
  · rintro ⟨j, rfl⟩
    refine ⟨k.succAbove j, k.succAbove_ne j, ?_⟩
    ext a
    simp

/-- Linear independence of the rows of `J` is equivalent to full row rank `J.rank = m`. -/
theorem linearIndependent_rowVec_iff_rank_eq {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    LinearIndependent ℝ (rowVec J) ↔ J.rank = m := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  change m = Module.finrank ℝ (Submodule.span ℝ (Set.range (rowVec J))) ↔ J.rank = m
  rw [← rowSpace_def, finrank_rowSpace, eq_comm]

/-- Deleting row `k` from a full-row-rank `(m + 1) × n` matrix leaves a full-row-rank `m × n`
submatrix. -/
theorem rank_submatrix_succAbove_eq {m n : ℕ} {J : Matrix (Fin (m + 1)) (Fin n) ℝ}
    (hrank : J.rank = m + 1) (k : Fin (m + 1)) :
    (J.submatrix k.succAbove id).rank = m := by
  rw [← linearIndependent_rowVec_iff_rank_eq]
  have hli : LinearIndependent ℝ (rowVec J) :=
    (linearIndependent_rowVec_iff_rank_eq J).mpr hrank
  have hcomp : rowVec (J.submatrix k.succAbove id) = rowVec J ∘ k.succAbove := by
    ext i j
    simp
  rw [hcomp]
  exact hli.comp k.succAbove (Fin.succAbove_right_injective)

/-- `rowPerp J k = 0` if and only if `rowVec J k ∈ otherRowSpace J k`. -/
theorem rowPerp_eq_zero_iff {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    rowPerp J k = 0 ↔ rowVec J k ∈ otherRowSpace J k := by
  constructor
  · intro h0
    have h := rowVec_eq_rowPerp_add_rowProj J k
    rw [h0, zero_add] at h
    rw [h]
    exact rowProj_mem_otherRowSpace J k
  · intro hmem
    have hproj : rowProj J k = rowVec J k := by
      rw [rowProj_def]
      exact Submodule.starProjection_eq_self_iff.mpr hmem
    rw [rowPerp_def, hproj, sub_self]

/-- `rowPerp J k ≠ 0` if and only if `rowVec J k ∉ otherRowSpace J k`. -/
theorem rowPerp_ne_zero_iff {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) :
    rowPerp J k ≠ 0 ↔ rowVec J k ∉ otherRowSpace J k :=
  not_congr (rowPerp_eq_zero_iff J k)

/-- For a full-row-rank matrix `J : Matrix (Fin m) (Fin n) ℝ`, every orthogonal row residual
`rowPerp J k` has strictly positive norm. -/
theorem norm_rowPerp_pos_of_fullRowRank {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    (hrank : J.rank = m) (k : Fin m) :
    0 < ‖rowPerp J k‖ := by
  rw [norm_pos_iff, ne_eq, rowPerp_eq_zero_iff]
  have hli : LinearIndependent ℝ (rowVec J) :=
    (linearIndependent_rowVec_iff_rank_eq J).mpr hrank
  rw [linearIndependent_iff_notMem_span] at hli
  have himg : {v | ∃ i ≠ k, v = rowVec J i} = rowVec J '' (Set.univ \ {k}) := by
    ext v
    simp [eq_comm]
  rw [otherRowSpace_def, himg]
  exact hli k

/-- Rank deficiency characterization: `J.rank < m` if and only if at least one orthogonal row
residual vanishes (`‖rowPerp J k‖ = 0`). -/
theorem rank_lt_iff_exists_rowPerp_eq_zero {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) :
    J.rank < m ↔ ∃ k : Fin m, ‖rowPerp J k‖ = 0 := by
  have hle : J.rank ≤ m := by
    simpa only [Fintype.card_fin] using J.rank_le_card_height
  have himg : ∀ k : Fin m, {v | ∃ i ≠ k, v = rowVec J i} = rowVec J '' (Set.univ \ {k}) := by
    intro k
    ext v
    simp [eq_comm]
  calc J.rank < m ↔ J.rank ≠ m := lt_iff_le_and_ne.trans (and_iff_right hle)
    _ ↔ ¬ LinearIndependent ℝ (rowVec J) := by rw [linearIndependent_rowVec_iff_rank_eq]
    _ ↔ ∃ k : Fin m, rowVec J k ∈ otherRowSpace J k := by
      rw [linearIndependent_iff_notMem_span, not_forall]
      refine exists_congr fun k ↦ ?_
      rw [not_not, otherRowSpace_def, himg k]
    _ ↔ ∃ k : Fin m, ‖rowPerp J k‖ = 0 := by
      refine exists_congr fun k ↦ ?_
      rw [← rowPerp_eq_zero_iff, norm_eq_zero]

private lemma exists_succAbove_equiv {m : ℕ} (k : Fin (m + 1)) :
    ∃ e : Fin 1 ⊕ Fin m ≃ Fin (m + 1),
      e (Sum.inl 0) = k ∧ ∀ i : Fin m, e (Sum.inr i) = k.succAbove i := by
  let f : Fin 1 ⊕ Fin m → Fin (m + 1) := Sum.elim (fun _ ↦ k) k.succAbove
  let g : Fin (m + 1) → Fin 1 ⊕ Fin m := fun x ↦
    if h : x = k then Sum.inl 0 else Sum.inr (Fin.exists_succAbove_eq h).choose
  refine ⟨⟨f, g, ?_, ?_⟩, rfl, fun _ ↦ rfl⟩
  · rintro (a | i)
    · have ha : a = 0 := Subsingleton.elim a 0
      subst ha
      simp [f, g]
    · have hne : k.succAbove i ≠ k := k.succAbove_ne i
      simp only [f, g, Sum.elim_inr, dite_eq_right hne]
      congr 1
      exact Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec
  · intro x
    by_cases hx : x = k
    · subst hx
      simp [f, g]
    · simp only [g, dite_eq_right hx, f, Sum.elim_inr]
      exact (Fin.exists_succAbove_eq hx).choose_spec

private lemma gram_det_succAbove {m n : ℕ} (J : Matrix (Fin (m + 1)) (Fin n) ℝ)
    (k : Fin (m + 1)) :
    (Matrix.gram ℝ (rowVec J)).det =
      ‖rowPerp J k‖ ^ 2 * (Matrix.gram ℝ (rowVec (J.submatrix k.succAbove id))).det := by
  let J₁ := J.submatrix k.succAbove id
  have hproj_mem : rowProj J k ∈ Submodule.span ℝ (Set.range (rowVec J₁)) := by
    rw [← rowSpace_def, ← otherRowSpace_succAbove]
    exact rowProj_mem_otherRowSpace J k
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hproj_mem
  obtain ⟨e, he0, hei⟩ := exists_succAbove_equiv k
  let w : Fin 1 ⊕ Fin m → EuclideanSpace ℝ (Fin n) := rowVec J ∘ e
  let w' : Fin 1 ⊕ Fin m → EuclideanSpace ℝ (Fin n) := Sum.elim (fun _ ↦ rowPerp J k) (rowVec J₁)
  have hw_inl : w (Sum.inl 0) = rowVec J k := by simp [w, he0]
  have hw_inr : ∀ i : Fin m, w (Sum.inr i) = rowVec J₁ i := fun i ↦ by
    ext a
    simp [w, hei, J₁]
  have hw'_inl : w' (Sum.inl 0) = w (Sum.inl 0) - ∑ i : Fin m, c i • w (Sum.inr i) := by
    simp only [w', Sum.elim_inl, hw_inl, rowPerp_def, ← hc]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hw_inr]
  let E : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
    Matrix.fromBlocks 1 (Matrix.of fun _ i ↦ -(c i)) 0 1
  have hE_det : E.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hleft : ∀ a b : Fin 1 ⊕ Fin m, (E * Matrix.gram ℝ w) a b = ⟪w' a, w b⟫ := by
    intro a b
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases a with a | a
    · have ha : a = 0 := Subsingleton.elim a 0
      subst ha
      simp only [E, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply,
        Matrix.of_apply, Matrix.gram_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, ↓reduceIte, one_mul, neg_mul]
      rw [hw'_inl, inner_sub_left, sum_inner, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]
    · simp [E, Matrix.gram_apply, w', hw_inr, Matrix.one_apply]
  have hconj_gram : E * Matrix.gram ℝ w * Eᵀ = Matrix.gram ℝ w' := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp_rw [hleft, Matrix.transpose_apply]
    rcases b with b | b
    · have hb : b = 0 := Subsingleton.elim b 0
      subst hb
      simp only [E, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply,
        Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte,
        mul_one, mul_neg, Matrix.gram_apply]
      rw [hw'_inl, inner_sub_right, inner_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, mul_comm]
    · simp [E, Matrix.gram_apply, w', hw_inr, Matrix.one_apply]
  have hw'_gram : Matrix.gram ℝ w' =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ ‖rowPerp J k‖ ^ 2) 0 0
        (Matrix.gram ℝ (rowVec J₁)) := by
    ext (a | a) (b | b)
    · simp [Matrix.gram_apply, w']
    · have hmem : rowVec J₁ b ∈ otherRowSpace J k := by
        rw [otherRowSpace_succAbove, rowSpace_def]
        exact Submodule.subset_span ⟨b, rfl⟩
      have h0 : ⟪rowPerp J k, rowVec J₁ b⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp (rowPerp_mem_orthogonal J k) _ hmem
      simp [Matrix.gram_apply, w', h0]
    · have hmem : rowVec J₁ a ∈ otherRowSpace J k := by
        rw [otherRowSpace_succAbove, rowSpace_def]
        exact Submodule.subset_span ⟨a, rfl⟩
      have h0 : ⟪rowVec J₁ a, rowPerp J k⟫ = 0 :=
        (Submodule.mem_orthogonal _ _).mp (rowPerp_mem_orthogonal J k) _ hmem
      simp [Matrix.gram_apply, w', h0]
    · simp [Matrix.gram_apply, w']
  have hreidx : (Matrix.gram ℝ (rowVec J)).reindex e.symm e.symm = Matrix.gram ℝ w := by
    ext a b
    simp [Matrix.gram_apply, w]
  calc (Matrix.gram ℝ (rowVec J)).det
      = (Matrix.gram ℝ w).det := by rw [← hreidx, Matrix.det_reindex_self]
    _ = (E * Matrix.gram ℝ w * Eᵀ).det := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hE_det, one_mul, mul_one]
    _ = (Matrix.gram ℝ w').det := by rw [hconj_gram]
    _ = (Matrix.of fun _ _ : Fin 1 ↦ ‖rowPerp J k‖ ^ 2).det *
          (Matrix.gram ℝ (rowVec J₁)).det := by
        rw [hw'_gram, Matrix.det_fromBlocks_zero₁₂]
    _ = ‖rowPerp J k‖ ^ 2 * (Matrix.gram ℝ (rowVec J₁)).det := by
        simp

/-- **Fundamental parallelepiped decomposition (`ℝ≥0∞` form, any row `k`)**: for a full-row-rank
`(m + 1) × n` matrix `J`, deleting row `k` factors `subspaceVol` by `‖rowPerp J k‖`. -/
theorem thm_fundamental_decomp_at_vol {m n : ℕ} {J : Matrix (Fin (m + 1)) (Fin n) ℝ}
    (hrank : J.rank = m + 1) (k : Fin (m + 1)) :
    subspaceVol (rowSpace J) (parallelepipedJ J) =
      ENNReal.ofReal ‖rowPerp J k‖ *
        subspaceVol (rowSpace (J.submatrix k.succAbove id))
          (parallelepipedJ (J.submatrix k.succAbove id)) := by
  let J₁ := J.submatrix k.succAbove id
  have hrank₁ : J₁.rank = m := rank_submatrix_succAbove_eq hrank k
  rw [subspaceVol_parallelepipedJ hrank, subspaceVol_parallelepipedJ hrank₁,
    ← gram_rowVec J, ← gram_rowVec J₁, gram_det_succAbove J k]
  have hnonneg : 0 ≤ (Matrix.gram ℝ (rowVec J₁)).det :=
    (Matrix.posSemidef_gram ℝ (rowVec J₁)).det_nonneg
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    ENNReal.ofReal_mul (norm_nonneg _)]

/-- **Fundamental parallelepiped decomposition (`ℝ` form, any row `k`)** (`thm:fundamental_decomp`,
lines 998–1014): for a full-row-rank `(m + 1) × n` matrix `J`,
`subspaceVolReal (rowSpace J) (parallelepipedJ J) = ‖rowPerp J k‖ * subspaceVolReal ...`. -/
theorem thm_fundamental_decomp_at {m n : ℕ} {J : Matrix (Fin (m + 1)) (Fin n) ℝ}
    (hrank : J.rank = m + 1) (k : Fin (m + 1)) :
    subspaceVolReal (rowSpace J) (parallelepipedJ J) =
      ‖rowPerp J k‖ *
        subspaceVolReal (rowSpace (J.submatrix k.succAbove id))
          (parallelepipedJ (J.submatrix k.succAbove id)) := by
  rw [subspaceVolReal_def, subspaceVolReal_def, thm_fundamental_decomp_at_vol hrank k,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- **Fundamental parallelepiped decomposition (`ℝ` form, first row)** (`thm:fundamental_decomp`,
lines 998–1014), matching `j₁ = rowVec J 0` and `J₁ = J.submatrix Fin.succ id`. -/
theorem thm_fundamental_decomp {m n : ℕ} {J : Matrix (Fin (m + 1)) (Fin n) ℝ}
    (hrank : J.rank = m + 1) :
    subspaceVolReal (rowSpace J) (parallelepipedJ J) =
      ‖rowPerp J 0‖ *
        subspaceVolReal (rowSpace (J.submatrix Fin.succ id))
          (parallelepipedJ (J.submatrix Fin.succ id)) := by
  simpa only [Fin.succAbove_zero] using thm_fundamental_decomp_at hrank 0

/-- **Fundamental parallelepiped decomposition (`ℝ≥0∞` form, first row)**. -/
theorem thm_fundamental_decomp_vol {m n : ℕ} {J : Matrix (Fin (m + 1)) (Fin n) ℝ}
    (hrank : J.rank = m + 1) :
    subspaceVol (rowSpace J) (parallelepipedJ J) =
      ENNReal.ofReal ‖rowPerp J 0‖ *
        subspaceVol (rowSpace (J.submatrix Fin.succ id))
          (parallelepipedJ (J.submatrix Fin.succ id)) := by
  simpa only [Fin.succAbove_zero] using thm_fundamental_decomp_at_vol hrank 0

/-- Singular-value product identity arising from `lem:prod_singvals` and `thm:fundamental_decomp`:
`∏ j, σ_j(J) = ‖rowPerp J k‖ * ∏ i, σ_i(J.submatrix k.succAbove id)`. -/
theorem prod_singularValue_eq_norm_rowPerp_mul {m n : ℕ} {J : Matrix (Fin (m + 1)) (Fin n) ℝ}
    (hrank : J.rank = m + 1) (k : Fin (m + 1)) :
    ∏ j : Fin (m + 1), J.singularValue j =
      ‖rowPerp J k‖ * ∏ i : Fin m, (J.submatrix k.succAbove id).singularValue i := by
  have hrank₁ := rank_submatrix_succAbove_eq hrank k
  rw [← lem_prod_singvals_real hrank, ← lem_prod_singvals_real hrank₁]
  exact thm_fundamental_decomp_at hrank k

end FundamentalDecomp

/-! ### 2. Concrete `2 × 3` Full-Row-Rank Witness -/

section Witness

/-- Concrete `2 × 3` full-row-rank matrix `[[2, 0, 0], [1, 1, 0]]` with non-orthogonal rows. -/
noncomputable def witnessJ : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![2, 0, 0], ![1, 1, 0]]

private lemma witnessJ_mul_transpose :
    witnessJ * witnessJᵀ = Matrix.of ![![4, 2], ![2, 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessJ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma witnessJ_rank : witnessJ.rank = 2 := by
  have hunit : IsUnit (witnessJ * witnessJᵀ).det := by
    rw [witnessJ_mul_transpose, Matrix.det_fin_two_of]
    norm_num
  have h := (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card witnessJ).mp
    ((Matrix.isUnit_iff_isUnit_det _).mpr <| by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hunit)
  simpa using h

private lemma witnessJ_rowPerp_zero :
    rowPerp witnessJ 0 = WithLp.toLp 2 ![1, -1, 0] := by
  have hJ₁ : rowVec (witnessJ.submatrix Fin.succ id) 0 = WithLp.toLp 2 ![1, 1, 0] := by
    ext j; fin_cases j <;> simp [witnessJ]
  have hmem : WithLp.toLp 2 ![(1 : ℝ), 1, 0] ∈ otherRowSpace witnessJ 0 := by
    rw [otherRowSpace_succAbove, rowSpace_def, ← hJ₁]
    exact Submodule.subset_span ⟨0, rfl⟩
  have horth :
      rowVec witnessJ 0 - WithLp.toLp 2 ![(1 : ℝ), 1, 0] ∈ (otherRowSpace witnessJ 0)ᗮ := by
    rw [otherRowSpace_succAbove, rowSpace_def, Submodule.mem_orthogonal]
    rintro u hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨i, rfl⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [Fin.succAbove_zero, hJ₁]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub,
        Pi.sub_apply, rowVec_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, witnessJ,
        Matrix.of_apply]
      norm_num
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul a _ _ hu => rw [inner_smul_left, hu, mul_zero]
  have hproj : rowProj witnessJ 0 = WithLp.toLp 2 ![1, 1, 0] := by
    rw [rowProj_def]
    exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth
  rw [rowPerp_def, hproj]
  ext j
  fin_cases j <;> simp [witnessJ]
  norm_num

private lemma witnessJ_norm_rowPerp_zero : ‖rowPerp witnessJ 0‖ = √2 := by
  rw [witnessJ_rowPerp_zero, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  norm_num

/-- Non-vacuity witness on `witnessJ : Matrix (Fin 2) (Fin 3) ℝ`: explicitly verifies
`lem_prod_singvals_real`, `cor_cross_section_real`, and `thm_fundamental_decomp`, with
`subspaceVolReal = 2`, cross-section volume `1 / 2`, and `‖rowPerp witnessJ 0‖ = √2 ≠ ‖rowVec‖`. -/
theorem witnessJ_verifies_theorems :
    witnessJ.rank = 2 ∧
    rowProj witnessJ 0 ≠ 0 ∧
    subspaceVolReal (rowSpace witnessJ) (parallelepipedJ witnessJ) = 2 ∧
    ∏ k : Fin 2, witnessJ.singularValue k = 2 ∧
    subspaceVolReal (rowSpace witnessJ.pinvᵀ) (parallelepipedJ witnessJ.pinvᵀ) = 1 / 2 ∧
    ‖rowPerp witnessJ 0‖ = √2 ∧
    subspaceVolReal (rowSpace (witnessJ.submatrix Fin.succ id))
      (parallelepipedJ (witnessJ.submatrix Fin.succ id)) = √2 ∧
    subspaceVolReal (rowSpace witnessJ) (parallelepipedJ witnessJ) =
      ‖rowPerp witnessJ 0‖ *
        subspaceVolReal (rowSpace (witnessJ.submatrix Fin.succ id))
          (parallelepipedJ (witnessJ.submatrix Fin.succ id)) := by
  have hrank := witnessJ_rank
  have hvol : subspaceVolReal (rowSpace witnessJ) (parallelepipedJ witnessJ) = 2 := by
    rw [subspaceVolReal_def, subspaceVol_parallelepipedJ hrank, witnessJ_mul_transpose,
      Matrix.det_fin_two_of]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hprod : ∏ k : Fin 2, witnessJ.singularValue k = 2 := by
    rw [← lem_prod_singvals_real hrank, hvol]
  have hcross :
      subspaceVolReal (rowSpace witnessJ.pinvᵀ) (parallelepipedJ witnessJ.pinvᵀ) = 1 / 2 := by
    rw [cor_cross_section_real hrank, hprod, one_div]
  have hproj_ne : rowProj witnessJ 0 ≠ 0 := by
    intro h0
    have hperp := witnessJ_rowPerp_zero
    rw [rowPerp_def, h0, sub_zero] at hperp
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hperp
    simp [witnessJ] at h1
  have hsub :
      subspaceVolReal (rowSpace (witnessJ.submatrix Fin.succ id))
        (parallelepipedJ (witnessJ.submatrix Fin.succ id)) = √2 := by
    have hdec := thm_fundamental_decomp hrank
    rw [hvol, witnessJ_norm_rowPerp_zero] at hdec
    have hsq2 : √2 ≠ 0 := by norm_num
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    exact mul_left_cancel₀ hsq2 (hdec.symm.trans h2.symm)
  exact ⟨hrank, hproj_ne, hvol, hprod, hcross, witnessJ_norm_rowPerp_zero, hsub,
    thm_fundamental_decomp hrank⟩

end Witness

end Papers.arxiv_2506_12157
