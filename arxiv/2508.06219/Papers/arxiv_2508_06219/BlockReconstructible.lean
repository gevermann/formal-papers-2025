/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Ramkumar, Xiangliang Kong, G.
   Yeswanth Sai, Myna Vajha, M. Nikhil Krishnan, "On MDS Convertible Codes in the Merge Regime",
   arXiv:2508.06219, https://arxiv.org/abs/2508.06219, DOI:
   https://doi.org/10.1109/tit.2026.3675319. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06219.Defs

/-!
# Row-Block Extraction and (Parallel-)Block-Reconstructible Parity Matrices

This module formalizes Section II.B (`\label{sec:pmatrix_persym_ao}`, Definition 4, Remark 2, and
Lemma 1) of Vinayak Ramkumar, Xiangliang Kong, G. Yeswanth Sai, Myna Vajha, and M. Nikhil
Krishnan, *On MDS Convertible Codes in the Merge Regime* (`arXiv:2508.06219`):

1. **Row-block extraction (`rowBlock`, `rowBlock_isSuperregular`)**: consecutive `kI`-row block
   decomposition `P([ℓ * kI : (ℓ + 1) * kI - 1], :)` of a `(lam * kI) × col` matrix `P` and
   preservation of superregularity.
2. **(Parallel-)block-reconstructible parity matrices (`IsParallelBlockReconstructible`,
   `IsBlockReconstructible`)**: parallel-column scalar-multiple reconstructibility, column-span
   vs matrix-factorization equivalence for block reconstructibility, and the implication
   `IsParallelBlockReconstructible → IsBlockReconstructible`.
3. **Systematic merge constructions (`parallelBlockConvertibleCode`,
   `blockReconstructibleConvertibleCode`)**: proof of Lemma 1 and
   Remark 2, plus a non-degenerate `ZMod 7` witness.

## Main declarations

* `Papers.arxiv_2508_06219.rowBlock_index_lt`,
  `Papers.arxiv_2508_06219.rowBlock`,
  `Papers.arxiv_2508_06219.rowBlock_isSuperregular`.
* `Papers.arxiv_2508_06219.IsParallelBlockReconstructible`,
  `Papers.arxiv_2508_06219.IsBlockReconstructible`,
  `Papers.arxiv_2508_06219.isBlockReconstructible_iff_exists_mul`,
  `Papers.arxiv_2508_06219.IsParallelBlockReconstructible.isBlockReconstructible`.
* `Papers.arxiv_2508_06219.parallelBlockConvertibleCode`,
  `Papers.arxiv_2508_06219.isPerSymbolAccessOptimal_parallelBlockConvertibleCode`,
  `Papers.arxiv_2508_06219.blockReconstructibleConvertibleCode`,
  `Papers.arxiv_2508_06219.isAccessOptimal_blockReconstructibleConvertibleCode`,
  `Papers.arxiv_2508_06219.exists_isPerSymbolAccessOptimal_zmod_seven`.

## Source correspondence

* `journal.tex`
  (`\label{sec:pmatrix_persym_ao}`, `journal.tex:396–421`):
  * Definition 4: `rowBlock`, `IsParallelBlockReconstructible`.
  * Remark 2: `IsBlockReconstructible`,
    `isBlockReconstructible_iff_exists_mul`,
    `IsParallelBlockReconstructible.isBlockReconstructible`,
    `blockReconstructibleConvertibleCode`,
    `isAccessOptimal_blockReconstructibleConvertibleCode`.
  * Lemma 1: `parallelBlockConvertibleCode`,
    `isPerSymbolAccessOptimal_parallelBlockConvertibleCode`,
    `isPerSymbolAccessOptimal_parallelBlockConvertibleCode_self`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_06219

open TauCeti Coding
open scoped Matrix

/-! ### 1. Row-block extraction and (parallel-)block-reconstructible parity matrices -/

section RowBlock

variable {R col : Type*} {kI lam : ℕ}

/-- Row-index bound `ℓ.1 * kI + t.1 < lam * kI` for the `ℓ`-th `kI`-row block. -/
theorem rowBlock_index_lt (ℓ : Fin lam) (t : Fin kI) : ℓ.1 * kI + t.1 < lam * kI :=
  calc ℓ.1 * kI + t.1 < ℓ.1 * kI + kI := Nat.add_lt_add_left t.2 _
    _ = (ℓ.1 + 1) * kI := (Nat.succ_mul ℓ.1 kI).symm
    _ ≤ lam * kI := Nat.mul_le_mul_right kI ℓ.2

/-- Extract the `ℓ`-th consecutive `kI`-row block `P([ℓ * kI : (ℓ + 1) * kI - 1], :)` of a
`(lam * kI) × col` matrix `P`. -/
def rowBlock (P : Matrix (Fin (lam * kI)) col R) (ℓ : Fin lam) : Matrix (Fin kI) col R :=
  Matrix.of fun t j ↦ P ⟨ℓ.1 * kI + t.1, rowBlock_index_lt ℓ t⟩ j

/-- Definitional unfolding of `rowBlock`. -/
theorem rowBlock_def (P : Matrix (Fin (lam * kI)) col R) (ℓ : Fin lam) :
    rowBlock P ℓ = Matrix.of fun t j ↦ P ⟨ℓ.1 * kI + t.1, rowBlock_index_lt ℓ t⟩ j := by rfl

@[simp, grind =]
theorem rowBlock_apply (P : Matrix (Fin (lam * kI)) col R) (ℓ : Fin lam) (t : Fin kI) (j : col) :
    rowBlock P ℓ t j = P ⟨ℓ.1 * kI + t.1, rowBlock_index_lt ℓ t⟩ j := by rfl

/-- Evaluating a column of `rowBlock P ℓ`. -/
theorem rowBlock_col_apply (P : Matrix (Fin (lam * kI)) col R)
    (ℓ : Fin lam) (j : col) (t : Fin kI) :
    (rowBlock P ℓ).col j t = rowBlock P ℓ t j := by rfl

/-- Indexing `P` via `finProdFinEquiv (ℓ, t)` agrees with `rowBlock P ℓ t`. -/
theorem apply_finProdFinEquiv (P : Matrix (Fin (lam * kI)) col R)
    (ℓ : Fin lam) (t : Fin kI) (j : col) :
    P (finProdFinEquiv (ℓ, t)) j = rowBlock P ℓ t j := by
  rw [rowBlock_apply]; congr 1; ext; simp [Nat.mul_comm, Nat.add_comm]

/-- Every row block `rowBlock P ℓ` of a superregular matrix `P` is superregular. -/
theorem rowBlock_isSuperregular [CommRing R]
    {P : Matrix (Fin (lam * kI)) col R} (hP : P.IsSuperregular) (ℓ : Fin lam) :
    (rowBlock P ℓ).IsSuperregular := by
  have heq : rowBlock P ℓ = P.submatrix (fun t : Fin kI ↦ finProdFinEquiv (ℓ, t)) id :=
    Matrix.ext fun t j ↦ (apply_finProdFinEquiv P ℓ t j).symm
  rw [heq]
  exact hP.submatrix
    (fun _ _ h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).2) Function.injective_id

end RowBlock

section BlockReconstructible

variable {F : Type*} [CommRing F]

/-- A `(lam * kI) × r` matrix `P` over a commutative ring `F` is
**`(kI, lam * kI, r)`-parallel-block-reconstructible** if `1 ≤ lam`, `P` is superregular, and every
column `i` of every row block `rowBlock P ℓ` is an `F`-scalar multiple of some column `i'` of the
first row block `rowBlock P ⟨0, h0⟩`. -/
def IsParallelBlockReconstructible (kI lam r : ℕ) (P : Matrix (Fin (lam * kI)) (Fin r) F) : Prop :=
  1 ≤ lam ∧ P.IsSuperregular ∧
    ∀ (h0 : 0 < lam) (ℓ : Fin lam) (i : Fin r),
      ∃ (i' : Fin r) (c : F), (rowBlock P ℓ).col i = c • (rowBlock P ⟨0, h0⟩).col i'

/-- Definitional expansion of `IsParallelBlockReconstructible`. -/
theorem isParallelBlockReconstructible_def (kI lam r : ℕ) (P : Matrix (Fin (lam * kI)) (Fin r) F) :
    IsParallelBlockReconstructible kI lam r P ↔
      1 ≤ lam ∧ P.IsSuperregular ∧
        ∀ (h0 : 0 < lam) (ℓ : Fin lam) (i : Fin r),
          ∃ (i' : Fin r) (c : F), (rowBlock P ℓ).col i = c • (rowBlock P ⟨0, h0⟩).col i' := by
  rfl

@[simp, grind =]
theorem isParallelBlockReconstructible_iff (kI lam r : ℕ) (P : Matrix (Fin (lam * kI)) (Fin r) F) :
    IsParallelBlockReconstructible kI lam r P ↔
      1 ≤ lam ∧ P.IsSuperregular ∧
        ∀ (h0 : 0 < lam) (ℓ : Fin lam) (i : Fin r),
          ∃ (i' : Fin r) (c : F), (rowBlock P ℓ).col i = c • (rowBlock P ⟨0, h0⟩).col i' := by
  rfl

/-- Entrywise criterion for `IsParallelBlockReconstructible`. -/
theorem isParallelBlockReconstructible_of_forall_entry {kI lam r : ℕ} (hlam : 1 ≤ lam)
    {P : Matrix (Fin (lam * kI)) (Fin r) F} (hP : P.IsSuperregular)
    (hcol : ∀ (ℓ : Fin lam) (i : Fin r),
      ∃ (i' : Fin r) (c : F), ∀ t : Fin kI, rowBlock P ℓ t i = c * rowBlock P ⟨0, hlam⟩ t i') :
    IsParallelBlockReconstructible kI lam r P := by
  refine ⟨hlam, hP, fun _ ℓ i ↦ ?_⟩
  obtain ⟨i', c, hc⟩ := hcol ℓ i
  exact ⟨i', c, funext fun t ↦ hc t⟩

namespace IsParallelBlockReconstructible

variable {kI lam r : ℕ} {P : Matrix (Fin (lam * kI)) (Fin r) F}

/-- Lower bound `1 ≤ lam` of a parallel-block-reconstructible matrix. -/
theorem one_le_lam (hP : IsParallelBlockReconstructible kI lam r P) : 1 ≤ lam := hP.1

/-- Positivity `0 < lam` of a parallel-block-reconstructible matrix. -/
theorem lam_pos (hP : IsParallelBlockReconstructible kI lam r P) : 0 < lam := hP.1

/-- Superregularity of a parallel-block-reconstructible matrix. -/
theorem isSuperregular (hP : IsParallelBlockReconstructible kI lam r P) : P.IsSuperregular :=
  hP.2.1

/-- Every column `i` of `rowBlock P ℓ` is a scalar multiple of a column of `rowBlock P ⟨0, _⟩`. -/
theorem exists_col_eq_smul (hP : IsParallelBlockReconstructible kI lam r P)
    (ℓ : Fin lam) (i : Fin r) :
    ∃ (i' : Fin r) (c : F), (rowBlock P ℓ).col i = c • (rowBlock P ⟨0, hP.lam_pos⟩).col i' :=
  hP.2.2 hP.lam_pos ℓ i

end IsParallelBlockReconstructible

/-- A `(lam * kI) × r` matrix `P` over a commutative ring `F` is
**`(kI, lam * kI, r)`-block-reconstructible** (in the sense of Maturana–Rashmi) if `1 ≤ lam`, `P` is
superregular, and every column of every row block `rowBlock P ℓ` lies in the `F`-span of the columns
of the first row block `rowBlock P ⟨0, h0⟩`. -/
def IsBlockReconstructible (kI lam r : ℕ) (P : Matrix (Fin (lam * kI)) (Fin r) F) : Prop :=
  1 ≤ lam ∧ P.IsSuperregular ∧
    ∀ (h0 : 0 < lam) (ℓ : Fin lam) (i : Fin r),
      (rowBlock P ℓ).col i ∈ Submodule.span F (Set.range (rowBlock P ⟨0, h0⟩).col)

/-- Definitional expansion of `IsBlockReconstructible`. -/
theorem isBlockReconstructible_def (kI lam r : ℕ) (P : Matrix (Fin (lam * kI)) (Fin r) F) :
    IsBlockReconstructible kI lam r P ↔
      1 ≤ lam ∧ P.IsSuperregular ∧
        ∀ (h0 : 0 < lam) (ℓ : Fin lam) (i : Fin r),
          (rowBlock P ℓ).col i ∈ Submodule.span F (Set.range (rowBlock P ⟨0, h0⟩).col) := by
  rfl

@[simp, grind =]
theorem isBlockReconstructible_iff (kI lam r : ℕ) (P : Matrix (Fin (lam * kI)) (Fin r) F) :
    IsBlockReconstructible kI lam r P ↔
      1 ≤ lam ∧ P.IsSuperregular ∧
        ∀ (h0 : 0 < lam) (ℓ : Fin lam) (i : Fin r),
          (rowBlock P ℓ).col i ∈ Submodule.span F (Set.range (rowBlock P ⟨0, h0⟩).col) := by
  rfl

/-- Matrix-factorization characterization of `IsBlockReconstructible`: each row block
`rowBlock P ℓ` factors on the right as `rowBlock P ⟨0, h0⟩ * T` for some `r × r` matrix `T`. -/
theorem isBlockReconstructible_iff_exists_mul (kI lam r : ℕ)
    (P : Matrix (Fin (lam * kI)) (Fin r) F) :
    IsBlockReconstructible kI lam r P ↔
      1 ≤ lam ∧ P.IsSuperregular ∧
        ∀ (h0 : 0 < lam) (ℓ : Fin lam),
          ∃ T : Matrix (Fin r) (Fin r) F, rowBlock P ℓ = rowBlock P ⟨0, h0⟩ * T := by
  rw [isBlockReconstructible_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun h0 ℓ ↦ ?_
  constructor
  · intro hspan
    have hex : ∀ i : Fin r, ∃ c : Fin r → F,
        ∑ j : Fin r, c j • (rowBlock P ⟨0, h0⟩).col j = (rowBlock P ℓ).col i := fun i ↦ by
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan i)
      exact ⟨c, by simpa [Finsupp.sum_fintype] using hc⟩
    choose c hc using hex
    refine ⟨Matrix.of fun j i ↦ c i j, Matrix.ext fun t i ↦ ?_⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.mul_apply,
      Matrix.of_apply, mul_comm] using (congrFun (hc i) t).symm
  · rintro ⟨T, hT⟩ i
    have hcol_eq : (rowBlock P ℓ).col i = ∑ j : Fin r, T j i • (rowBlock P ⟨0, h0⟩).col j := by
      ext t; simp [Matrix.col_apply, hT, Matrix.mul_apply, Finset.sum_apply, mul_comm]
    rw [hcol_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Every parallel-block-reconstructible matrix is block-reconstructible. -/
theorem IsParallelBlockReconstructible.isBlockReconstructible {kI lam r : ℕ}
    {P : Matrix (Fin (lam * kI)) (Fin r) F} (hP : IsParallelBlockReconstructible kI lam r P) :
    IsBlockReconstructible kI lam r P := by
  refine ⟨hP.one_le_lam, hP.isSuperregular, fun h0 ℓ i ↦ ?_⟩
  obtain ⟨i', c, hcol⟩ := hP.2.2 h0 ℓ i
  rw [hcol]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i', rfl⟩)

namespace IsBlockReconstructible

variable {kI lam r : ℕ} {P : Matrix (Fin (lam * kI)) (Fin r) F}

/-- Lower bound `1 ≤ lam` of a block-reconstructible matrix. -/
theorem one_le_lam (hP : IsBlockReconstructible kI lam r P) : 1 ≤ lam := hP.1

/-- Positivity `0 < lam` of a block-reconstructible matrix. -/
theorem lam_pos (hP : IsBlockReconstructible kI lam r P) : 0 < lam := hP.1

/-- Superregularity of a block-reconstructible matrix. -/
theorem isSuperregular (hP : IsBlockReconstructible kI lam r P) : P.IsSuperregular := hP.2.1

/-- Every row block `rowBlock P ℓ` factors on the right through `rowBlock P ⟨0, hP.lam_pos⟩`. -/
theorem exists_mul (hP : IsBlockReconstructible kI lam r P) (ℓ : Fin lam) :
    ∃ T : Matrix (Fin r) (Fin r) F, rowBlock P ℓ = rowBlock P ⟨0, hP.lam_pos⟩ * T :=
  ((isBlockReconstructible_iff_exists_mul kI lam r P).mp hP).2.2 hP.lam_pos ℓ

end IsBlockReconstructible

end BlockReconstructible

/-! ### 2. Systematic merge constructions from (parallel-)block-reconstructible matrices -/

section ParallelBlockConstruction

variable {F : Type*} [Field F]

/-- Systematic convertible code constructed from a
`(kI, lam * kI, r)`-parallel-block-reconstructible matrix `P` for any `rF ≤ r`, with initial parity
matrix `rowBlock P ⟨0, hP.lam_pos⟩` and final parity matrix
`P.submatrix finProdFinEquiv (Fin.castLE hrF)`. -/
def parallelBlockConvertibleCode {kI lam r rF : ℕ} (hrF : rF ≤ r)
    {P : Matrix (Fin (lam * kI)) (Fin r) F} (hP : IsParallelBlockReconstructible kI lam r P) :
    ConvertibleCode F kI r rF lam :=
  let idx : Fin rF → Fin lam → Fin r := fun j ℓ ↦
    Classical.choose (hP.exists_col_eq_smul ℓ (Fin.castLE hrF j))
  let scale : Fin rF → Fin lam → F := fun j ℓ ↦
    Classical.choose (Classical.choose_spec (hP.exists_col_eq_smul ℓ (Fin.castLE hrF j)))
  { initCode :=
      (Matrix.fromCols (1 : Matrix (Fin kI) (Fin kI) F) (rowBlock P ⟨0, hP.lam_pos⟩)).generatedBy
    finalCode :=
      (Matrix.fromCols (1 : Matrix (Fin lam × Fin kI) (Fin lam × Fin kI) F)
        (P.submatrix finProdFinEquiv (Fin.castLE hrF))).generatedBy
    readSet := fun ℓ ↦ Finset.univ.image fun j : Fin rF ↦ Sum.inr (idx j ℓ)
    reconstruct := fun rVec j ↦
      ∑ ℓ : Fin lam, scale j ℓ *
        rVec ℓ ⟨Sum.inr (idx j ℓ), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ }

@[simp, grind =]
theorem parallelBlockConvertibleCode_initCode {kI lam r rF : ℕ} (hrF : rF ≤ r)
    {P : Matrix (Fin (lam * kI)) (Fin r) F} (hP : IsParallelBlockReconstructible kI lam r P) :
    (parallelBlockConvertibleCode hrF hP).initCode =
      (Matrix.fromCols (1 : Matrix (Fin kI) (Fin kI) F)
        (rowBlock P ⟨0, hP.lam_pos⟩)).generatedBy := by rfl

@[simp, grind =]
theorem parallelBlockConvertibleCode_finalCode {kI lam r rF : ℕ} (hrF : rF ≤ r)
    {P : Matrix (Fin (lam * kI)) (Fin r) F} (hP : IsParallelBlockReconstructible kI lam r P) :
    (parallelBlockConvertibleCode hrF hP).finalCode =
      (Matrix.fromCols (1 : Matrix (Fin lam × Fin kI) (Fin lam × Fin kI) F)
        (P.submatrix finProdFinEquiv (Fin.castLE hrF))).generatedBy := by rfl

/-- For `1 ≤ kI`, `2 ≤ lam`, and any `rF ≤ r`, `parallelBlockConvertibleCode hrF hP` is an MDS
convertible code. -/
theorem isMDSConvertible_parallelBlockConvertibleCode [DecidableEq F]
    {kI lam r rF : ℕ} (hkI : 1 ≤ kI) (hlam : 2 ≤ lam) (hrF : rF ≤ r)
    {P : Matrix (Fin (lam * kI)) (Fin r) F} (hP : IsParallelBlockReconstructible kI lam r P) :
    (parallelBlockConvertibleCode hrF hP).IsMDSConvertible := by
  have _ : Nonempty (Fin kI) := ⟨⟨0, hkI⟩⟩
  have _ : Nonempty (Fin lam × Fin kI) := ⟨(⟨0, by omega⟩, ⟨0, hkI⟩)⟩
  let P_I : Matrix (Fin kI) (Fin r) F := rowBlock P ⟨0, hP.lam_pos⟩
  let P_F : Matrix (Fin lam × Fin kI) (Fin rF) F :=
    P.submatrix finProdFinEquiv (Fin.castLE hrF)
  rw [ConvertibleCode.isMDSConvertible_def]
  refine ⟨hlam, ?_, ?_, ?_, ?_, fun c ↦ ?_⟩
  · rw [parallelBlockConvertibleCode_initCode, finrank_generatedBy_one_fromCols, Fintype.card_fin]
  · rw [parallelBlockConvertibleCode_initCode]
    exact (isMDS_generatedBy_one_fromCols_iff_isSuperregular P_I).mpr
      (rowBlock_isSuperregular hP.isSuperregular ⟨0, hP.lam_pos⟩)
  · rw [parallelBlockConvertibleCode_finalCode, finrank_generatedBy_one_fromCols,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · rw [parallelBlockConvertibleCode_finalCode]
    exact (isMDS_generatedBy_one_fromCols_iff_isSuperregular P_F).mpr
      (hP.isSuperregular.submatrix finProdFinEquiv.injective (Fin.castLE_injective hrF))
  · rw [parallelBlockConvertibleCode_finalCode]
    let x : Fin lam → (Fin kI ⊕ Fin r → F) := fun ℓ ↦ (c ℓ).1
    have hx : ∀ ℓ, x ℓ ∈ (Matrix.fromCols (1 : Matrix (Fin kI) (Fin kI) F) P_I).generatedBy :=
      fun ℓ ↦ (SetLike.ext_iff.mp (parallelBlockConvertibleCode_initCode hrF hP)
        (c ℓ).1).mp (c ℓ).2
    refine Matrix.mem_generatedBy_iff.mpr ⟨fun p ↦ x p.1 (Sum.inl p.2), ?_⟩
    ext (p | j)
    · simp [x]
    · rw [ConvertibleCode.mergedWord_inr]
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, parallelBlockConvertibleCode, x]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      set idx_jℓ := Classical.choose (hP.exists_col_eq_smul ℓ (Fin.castLE hrF j))
      set scale_jℓ := Classical.choose
        (Classical.choose_spec (hP.exists_col_eq_smul ℓ (Fin.castLE hrF j)))
      have hcol : (rowBlock P ℓ).col (Fin.castLE hrF j) = scale_jℓ • P_I.col idx_jℓ :=
        Classical.choose_spec
          (Classical.choose_spec (hP.exists_col_eq_smul ℓ (Fin.castLE hrF j)))
      have hinr := congrFun (eq_vecMul_of_mem_generatedBy_one_fromCols (hx ℓ)) idx_jℓ
      simp only [Function.comp_apply, Matrix.vecMul, dotProduct] at hinr
      change ∑ t : Fin kI, x ℓ (Sum.inl t) * P (finProdFinEquiv (ℓ, t)) (Fin.castLE hrF j) =
        scale_jℓ * x ℓ (Sum.inr idx_jℓ)
      rw [← hinr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hentry : rowBlock P ℓ t (Fin.castLE hrF j) = scale_jℓ * P_I t idx_jℓ :=
        congrFun hcol t
      rw [apply_finProdFinEquiv P ℓ t (Fin.castLE hrF j), hentry]
      ring

/-- **Per-symbol access-optimality from parallel-block-reconstructible parity matrices** (general
`rF ≤ min kI r` form): if `P` is `(kI, lam * kI, r)`-parallel-block-reconstructible with `1 ≤ kI`,
`2 ≤ lam`, and `rF ≤ min kI r`, then `parallelBlockConvertibleCode` yields a per-symbol
access-optimal `(kI + r, kI; lam * kI + rF, lam * kI)` MDS convertible code. -/
theorem isPerSymbolAccessOptimal_parallelBlockConvertibleCode [DecidableEq F]
    {kI lam r rF : ℕ} (hkI : 1 ≤ kI) (hlam : 2 ≤ lam) (hrF : rF ≤ min kI r)
    {P : Matrix (Fin (lam * kI)) (Fin r) F} (hP : IsParallelBlockReconstructible kI lam r P) :
    (parallelBlockConvertibleCode (le_trans hrF (min_le_right kI r))
      hP).IsPerSymbolAccessOptimal := by
  set hrF' : rF ≤ r := le_trans hrF (min_le_right kI r)
  have hAO : (parallelBlockConvertibleCode hrF' hP).IsAccessOptimal :=
    (isMDSConvertible_parallelBlockConvertibleCode hkI hlam hrF'
      hP).isAccessOptimal_of_card_readSet_le hrF fun _ ↦ Finset.card_image_le.trans (by simp)
  rw [ConvertibleCode.isPerSymbolAccessOptimal_def]
  exact ⟨hAO, fun j ℓ ↦ Sum.inr (Classical.choose (hP.exists_col_eq_smul ℓ (Fin.castLE hrF' j))),
    fun j v ↦ ∑ ℓ : Fin lam,
      Classical.choose (Classical.choose_spec (hP.exists_col_eq_smul ℓ (Fin.castLE hrF' j))) * v ℓ,
    fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j), fun _ _ ↦ rfl⟩

/-- **Per-symbol access-optimality from parallel-block-reconstructible parity matrices** (direct
`r^F = r^I = r ≤ kI` specialization): if `P` is `(kI, lam * kI, r)`-parallel-block-reconstructible
with `1 ≤ kI`, `2 ≤ lam`, and `r ≤ kI`, then the systematic initial and final codes with parity
matrices `rowBlock P ⟨0, hP.lam_pos⟩` and `P` yield a per-symbol access-optimal
`(kI + r, kI; lam * kI + r, lam * kI)` MDS convertible code. -/
theorem isPerSymbolAccessOptimal_parallelBlockConvertibleCode_self [DecidableEq F]
    {kI lam r : ℕ} (hkI : 1 ≤ kI) (hlam : 2 ≤ lam) (hr : r ≤ kI)
    {P : Matrix (Fin (lam * kI)) (Fin r) F} (hP : IsParallelBlockReconstructible kI lam r P) :
    (parallelBlockConvertibleCode le_rfl hP).IsPerSymbolAccessOptimal :=
  isPerSymbolAccessOptimal_parallelBlockConvertibleCode hkI hlam (le_min hr le_rfl) hP

/-- Systematic convertible code constructed from a `(kI, lam * kI, r)`-block-reconstructible matrix
`P`, reading all `r` parity symbols `Finset.univ.image Sum.inr` from each of the `lam` initial
codewords and applying the right-factorization matrices `rowBlock P ℓ = rowBlock P 0 * T_ℓ`. -/
def blockReconstructibleConvertibleCode {kI lam r : ℕ} {P : Matrix (Fin (lam * kI)) (Fin r) F}
    (hP : IsBlockReconstructible kI lam r P) : ConvertibleCode F kI r r lam :=
  let T : Fin lam → Matrix (Fin r) (Fin r) F := fun ℓ ↦ Classical.choose (hP.exists_mul ℓ)
  { initCode :=
      (Matrix.fromCols (1 : Matrix (Fin kI) (Fin kI) F) (rowBlock P ⟨0, hP.lam_pos⟩)).generatedBy
    finalCode :=
      (Matrix.fromCols (1 : Matrix (Fin lam × Fin kI) (Fin lam × Fin kI) F)
        (P.submatrix finProdFinEquiv id)).generatedBy
    readSet := fun _ ↦ Finset.univ.image Sum.inr
    reconstruct := fun rVec j ↦
      ∑ ℓ : Fin lam, ∑ u : Fin r,
        rVec ℓ ⟨Sum.inr u, Finset.mem_image_of_mem Sum.inr (Finset.mem_univ u)⟩ * T ℓ u j }

@[simp, grind =]
theorem blockReconstructibleConvertibleCode_initCode {kI lam r : ℕ}
    {P : Matrix (Fin (lam * kI)) (Fin r) F} (hP : IsBlockReconstructible kI lam r P) :
    (blockReconstructibleConvertibleCode hP).initCode =
      (Matrix.fromCols (1 : Matrix (Fin kI) (Fin kI) F)
        (rowBlock P ⟨0, hP.lam_pos⟩)).generatedBy := by rfl

@[simp, grind =]
theorem blockReconstructibleConvertibleCode_finalCode {kI lam r : ℕ}
    {P : Matrix (Fin (lam * kI)) (Fin r) F} (hP : IsBlockReconstructible kI lam r P) :
    (blockReconstructibleConvertibleCode hP).finalCode =
      (Matrix.fromCols (1 : Matrix (Fin lam × Fin kI) (Fin lam × Fin kI) F)
        (P.submatrix finProdFinEquiv id)).generatedBy := by rfl

@[simp, grind =]
theorem blockReconstructibleConvertibleCode_readSet {kI lam r : ℕ}
    {P : Matrix (Fin (lam * kI)) (Fin r) F} (hP : IsBlockReconstructible kI lam r P)
    (ℓ : Fin lam) :
    (blockReconstructibleConvertibleCode hP).readSet ℓ = Finset.univ.image Sum.inr := by rfl

@[simp, grind =]
theorem blockReconstructibleConvertibleCode_readAccessCost {kI lam r : ℕ}
    {P : Matrix (Fin (lam * kI)) (Fin r) F} (hP : IsBlockReconstructible kI lam r P) :
    (blockReconstructibleConvertibleCode hP).readAccessCost = lam * r := by
  refine (blockReconstructibleConvertibleCode hP).readAccessCost_eq_mul_of_card_eq fun _ ↦ ?_
  rw [blockReconstructibleConvertibleCode_readSet,
    Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

@[simp, grind =]
theorem blockReconstructibleConvertibleCode_accessCost {kI lam r : ℕ}
    {P : Matrix (Fin (lam * kI)) (Fin r) F} (hP : IsBlockReconstructible kI lam r P) :
    (blockReconstructibleConvertibleCode hP).accessCost = lam * r + r := by
  rw [ConvertibleCode.accessCost_def, blockReconstructibleConvertibleCode_readAccessCost]

/-- **Access-optimality from block-reconstructible parity matrices**: if `P` is
`(kI, lam * kI, r)`-block-reconstructible with `1 ≤ kI`, `2 ≤ lam`, and `r ≤ kI`, then
`blockReconstructibleConvertibleCode hP` is an access-optimal `(kI + r, kI; lam * kI + r, lam * kI)`
MDS convertible code. -/
theorem isAccessOptimal_blockReconstructibleConvertibleCode [DecidableEq F]
    {kI lam r : ℕ} (hkI : 1 ≤ kI) (hlam : 2 ≤ lam) (hr : r ≤ kI)
    {P : Matrix (Fin (lam * kI)) (Fin r) F}
    (hP : IsBlockReconstructible kI lam r P) :
    (blockReconstructibleConvertibleCode hP).IsAccessOptimal := by
  have _ : Nonempty (Fin kI) := ⟨⟨0, hkI⟩⟩
  have _ : Nonempty (Fin lam × Fin kI) := ⟨(⟨0, by omega⟩, ⟨0, hkI⟩)⟩
  let P_I : Matrix (Fin kI) (Fin r) F := rowBlock P ⟨0, hP.lam_pos⟩
  let P_F : Matrix (Fin lam × Fin kI) (Fin r) F := P.submatrix finProdFinEquiv id
  rw [ConvertibleCode.isAccessOptimal_def, ConvertibleCode.isMDSConvertible_def]
  refine ⟨⟨hlam, ?_, ?_, ?_, ?_, fun c ↦ ?_⟩, le_min hr le_rfl,
    blockReconstructibleConvertibleCode_readAccessCost hP⟩
  · rw [blockReconstructibleConvertibleCode_initCode, finrank_generatedBy_one_fromCols,
      Fintype.card_fin]
  · rw [blockReconstructibleConvertibleCode_initCode]
    exact (isMDS_generatedBy_one_fromCols_iff_isSuperregular P_I).mpr
      (rowBlock_isSuperregular hP.isSuperregular ⟨0, hP.lam_pos⟩)
  · rw [blockReconstructibleConvertibleCode_finalCode, finrank_generatedBy_one_fromCols,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · rw [blockReconstructibleConvertibleCode_finalCode]
    exact (isMDS_generatedBy_one_fromCols_iff_isSuperregular P_F).mpr
      (hP.isSuperregular.submatrix finProdFinEquiv.injective Function.injective_id)
  · rw [blockReconstructibleConvertibleCode_finalCode]
    let x : Fin lam → (Fin kI ⊕ Fin r → F) := fun ℓ ↦ (c ℓ).1
    have hx : ∀ ℓ, x ℓ ∈ (Matrix.fromCols (1 : Matrix (Fin kI) (Fin kI) F) P_I).generatedBy :=
      fun ℓ ↦ (SetLike.ext_iff.mp (blockReconstructibleConvertibleCode_initCode hP)
        (c ℓ).1).mp (c ℓ).2
    refine Matrix.mem_generatedBy_iff.mpr ⟨fun p ↦ x p.1 (Sum.inl p.2), ?_⟩
    ext (p | j)
    · simp [x]
    · rw [ConvertibleCode.mergedWord_inr]
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
        blockReconstructibleConvertibleCode, x]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      set T_ℓ : Matrix (Fin r) (Fin r) F := Classical.choose (hP.exists_mul ℓ)
      have hT : rowBlock P ℓ = P_I * T_ℓ := Classical.choose_spec (hP.exists_mul ℓ)
      have hinr := eq_vecMul_of_mem_generatedBy_one_fromCols (hx ℓ)
      calc ∑ t : Fin kI, x ℓ (Sum.inl t) * P (finProdFinEquiv (ℓ, t)) j
          = ∑ t : Fin kI, x ℓ (Sum.inl t) * (P_I * T_ℓ) t j :=
            Finset.sum_congr rfl fun t _ ↦ by rw [apply_finProdFinEquiv P ℓ t j, hT]
        _ = ∑ t : Fin kI, ∑ u : Fin r, x ℓ (Sum.inl t) * P_I t u * T_ℓ u j := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Matrix.mul_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ ↦ (mul_assoc _ _ _).symm
        _ = ∑ u : Fin r, (∑ t : Fin kI, x ℓ (Sum.inl t) * P_I t u) * T_ℓ u j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ u : Fin r, x ℓ (Sum.inr u) * T_ℓ u j :=
            Finset.sum_congr rfl fun u _ ↦ by
              have hu := congrFun hinr u
              simpa only [Function.comp_apply, Matrix.vecMul, dotProduct] using
                congrArg (· * T_ℓ u j) hu

end ParallelBlockConstruction

/-! ### 3. Joint intended-domain non-vacuity witness over `ZMod 7` -/

/-- Non-degenerate `(n^I = 4, k^I = 2; n^F = 6, k^F = 4)` Cauchy subgroup benchmark over `ZMod 7`
jointly witnessing `IsParallelBlockReconstructible`, `IsBlockReconstructible`,
`IsPerSymbolAccessOptimal`, `IsAccessOptimal`, and `IsMDSConvertible` in the regime
`1 < kI`, `1 < rF`, `2 ≤ lam`. -/
theorem exists_isPerSymbolAccessOptimal_zmod_seven :
    ∃ (F : Type) (_ : Field F) (_ : DecidableEq F)
      (P : Matrix (Fin (2 * 2)) (Fin 2) F) (C : ConvertibleCode F 2 2 2 2),
      Nat.card F = 7 ∧
      IsParallelBlockReconstructible 2 2 2 P ∧
      IsBlockReconstructible 2 2 2 P ∧
      C.IsPerSymbolAccessOptimal ∧
      C.accessCost = optimalAccessCost 2 2 2 2 := by
  have hc : ∀ (i t : Fin 2),
      (![2, 3, 5, 4] : Fin (2 * 2) → ZMod 7)
          ⟨(1 : Fin 2).1 * 2 + t.1, rowBlock_index_lt (1 : Fin 2) t⟩ -
        (![1, 6] : Fin 2 → ZMod 7) i =
      -((![2, 3, 5, 4] : Fin (2 * 2) → ZMod 7)
          ⟨(0 : Fin 2).1 * 2 + t.1, rowBlock_index_lt (0 : Fin 2) t⟩ -
        (![1, 6] : Fin 2 → ZMod 7) (1 - i)) := by decide
  have hx : Function.Injective (![2, 3, 5, 4] : Fin (2 * 2) → ZMod 7) := by decide
  have hy : Function.Injective (![1, 6] : Fin 2 → ZMod 7) := by decide
  have hxy : ∀ (i : Fin (2 * 2)) (j : Fin 2), (![2, 3, 5, 4] : Fin (2 * 2) → ZMod 7) i ≠
      (![1, 6] : Fin 2 → ZMod 7) j := by decide
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hinv {a b c d : ZMod 7} (h : a - b = -(c - d)) : (a - b)⁻¹ = -1 * (c - d)⁻¹ := by
    rw [h, inv_neg, neg_one_mul]
  let P : Matrix (Fin (2 * 2)) (Fin 2) (ZMod 7) := Matrix.rectCauchySub ![2, 3, 5, 4] ![1, 6]
  have hSR : P.IsSuperregular := Matrix.isSuperregular_rectCauchySub hx hy hxy
  have hP : IsParallelBlockReconstructible 2 2 2 P := by
    refine isParallelBlockReconstructible_of_forall_entry (by omega) hSR fun ℓ i ↦ ?_
    fin_cases ℓ
    · exact ⟨i, 1, fun t ↦ by simp⟩
    · exact ⟨1 - i, -1, fun t ↦ by
        simp only [P, rowBlock_apply, Matrix.rectCauchySub_apply]; exact hinv (hc i t)⟩
  let C := parallelBlockConvertibleCode le_rfl hP
  have hC : C.IsPerSymbolAccessOptimal :=
    isPerSymbolAccessOptimal_parallelBlockConvertibleCode_self (by omega) (by omega) (by omega) hP
  exact ⟨ZMod 7, inferInstance, inferInstance, P, C, Nat.card_zmod 7, hP,
    hP.isBlockReconstructible, hC, hC.isAccessOptimal.accessCost_eq⟩

end Papers.arxiv_2508_06219
