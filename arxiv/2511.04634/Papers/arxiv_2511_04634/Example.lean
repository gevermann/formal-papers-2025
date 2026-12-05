module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koki Okada, Kenta Kasai, "Random
   Construction of Quantum LDPC Codes", arXiv:2511.04634 (v2), https://arxiv.org/abs/2511.04634.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04634.CrossSwap
public import Papers.arxiv_2511_04634.Localization
public import Papers.arxiv_2511_04634.ILPRepair
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Tactic.FinCases

/-!
# Worked 12 × 32 Local Repair Example and Rank Analysis (Section IV, Parts 1–4)

Formalizes the initial `(3, 8)`-regular CSS pair, the cross swap at `(10, 6)` and `(7, 23)`,
violation localization (`|I| = 6`, `|J| = 16`, `|K| = 6`), and the mod-`2` constraint rank analysis
from Section IV ("Example") of Okada and Kasai, *Random Construction of Quantum LDPC Codes*
(`arXiv:2511.04634v2`). The printed `Δ`, ILP repair solution, and final randomized `[[32, 8, 2]]`
CSS pair appear in `Papers.arxiv_2511_04634.ExampleRepair`.

## Main declarations

* `Papers.arxiv_2511_04634.exampleHX`, `Papers.arxiv_2511_04634.exampleHZ`,
  `Papers.arxiv_2511_04634.isCSSPair_example_init`,
  `Papers.arxiv_2511_04634.isBiregular_exampleHX`: initial `12 × 32` `(3, 8)`-regular CSS pair
  (`P = 4, d_c = 3, d_r = 8`).
* `Papers.arxiv_2511_04634.exampleHX'`, `Papers.arxiv_2511_04634.isBiregular_exampleHX'`,
  `Papers.arxiv_2511_04634.not_isCSSPair_example_swapped`: cross swap at `(10, 6)` and `(7, 23)`
  preserving `(3, 8)`-biregularity while breaking CSS orthogonality.
* `Papers.arxiv_2511_04634.exampleI`, `Papers.arxiv_2511_04634.exampleJ`,
  `Papers.arxiv_2511_04634.exampleK`, `Papers.arxiv_2511_04634.violatedRows_example_eq`,
  `Papers.arxiv_2511_04634.affectedCols_example_eq`,
  `Papers.arxiv_2511_04634.affectedChecks_example_eq`: localization sets
  (`|I| = 6, |J| = 16, |K| = 6`, `v = 96, m = 36`).
* `Papers.arxiv_2511_04634.exampleSubHX'_rank`,
  `Papers.arxiv_2511_04634.exampleCombinedGF2Matrix_finrank_ker`,
  `Papers.arxiv_2511_04634.exampleCombinedGF2Matrix_rank`,
  `Papers.arxiv_2511_04634.exampleILPParityGF2Matrix_rank`: algebraic proof of rank `31` (`65`
  DoF) for the combined mod-`2` system and rank `18` (`78` DoF) for parity alone.

## Source correspondence

* `main.tex` (`arXiv:2511.04634v2`), Section IV ("Example"):
  initial pair, cross swap, localization `I, J, K`, and rank analysis.

## Source notes

* Section IV (`arXiv:2511.04634v2`) writes that "the parity matrix has rank `31`, yielding
  `96 - 31 = 65` degrees of freedom". Over `ZMod 2`, the parity matrix `A_big` alone has rank
  `18` (`78` degrees of freedom; `exampleILPParityGF2Matrix_rank`); rank `31` (`65` degrees of
  freedom; `exampleCombinedGF2Matrix_rank`, `exampleCombinedGF2Matrix_finrank_ker`) is attained
  by the combined mod-`2` parity and signed-balance constraint matrix `exampleCombinedGF2Matrix`.
-/

public section

namespace Papers.arxiv_2511_04634

open Finset Matrix PaperLib TauCeti InformationTheory

/-! ### 1. Initial 12 × 32 Regular CSS Pair (P = 4, d_c = 3, d_r = 8) -/

section InitialPair

/-- Initial `12 × 32` binary parity-check matrix `H_X` (`4 × 4` identity blocks in a `3 × 8`
array). -/
def exampleHX : Matrix (Fin 12) (Fin 32) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.1 % 4 = j.1 % 4 then 1 else 0

/-- Initial `12 × 32` binary parity-check matrix `H_Z = H_X`. -/
def exampleHZ : Matrix (Fin 12) (Fin 32) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.1 % 4 = j.1 % 4 then 1 else 0

@[simp] theorem exampleHX_apply (i : Fin 12) (j : Fin 32) :
    exampleHX i j = if i.1 % 4 = j.1 % 4 then 1 else 0 := by rfl

@[simp] theorem exampleHZ_apply (i : Fin 12) (j : Fin 32) :
    exampleHZ i j = if i.1 % 4 = j.1 % 4 then 1 else 0 := by rfl

theorem exampleHZ_eq_exampleHX : exampleHZ = exampleHX := by rfl

/-- `exampleHX` is the reindexing of `tiledIdentityMatrix 4 3 8` via `finProdFinEquiv.symm`. -/
theorem exampleHX_eq_tiledIdentityMatrix :
    exampleHX =
      (tiledIdentityMatrix 4 3 8).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  ext i j
  simp only [exampleHX_apply, Matrix.submatrix_apply, tiledIdentityMatrix_apply_nezero,
    finProdFinEquiv_symm_apply, Fin.ext_iff]
  rfl

/-- The initial `(exampleHX, exampleHZ)` pair satisfies CSS orthogonality `H_X * H_Zᵀ = 0`. -/
theorem isCSSPair_example_init : IsCSSPair exampleHX exampleHZ := by
  rw [exampleHZ_eq_exampleHX, exampleHX_eq_tiledIdentityMatrix, isCSSPair_def,
    Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  have hcss : tiledIdentityMatrix 4 3 8 * (tiledIdentityMatrix 4 3 8)ᵀ = 0 :=
    (isCSSPair_def _ _).mp (isCSSPair_tiledIdentityMatrix_of_even 4 3 8 (by decide))
  rw [hcss]
  ext i j
  simp

/-- Every column of `exampleHX` has weight `3` and every row has weight `8`. -/
theorem isBiregular_exampleHX : Matrix.IsBiregular exampleHX 3 8 := by
  have hb := isBiregular_tiledIdentityMatrix 4 3 8
  rw [Matrix.isBiregular_def] at hb
  rw [Matrix.isBiregular_def]
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [← hb.1 ((@finProdFinEquiv 8 4).symm j)]
    refine Finset.card_equiv (@finProdFinEquiv 3 4).symm fun k ↦ ?_
    simp [Matrix.mem_varNeighbors, exampleHX_eq_tiledIdentityMatrix]
  · rw [← hb.2 ((@finProdFinEquiv 3 4).symm i)]
    refine Finset.card_equiv (@finProdFinEquiv 8 4).symm fun j ↦ ?_
    simp [Matrix.mem_checkNeighbors, exampleHX_eq_tiledIdentityMatrix]

/-- Every column of `exampleHZ` has weight `3` and every row has weight `8`. -/
theorem isBiregular_exampleHZ : Matrix.IsBiregular exampleHZ 3 8 := by
  rw [exampleHZ_eq_exampleHX]
  exact isBiregular_exampleHX

end InitialPair

/-! ### 2. Cross Swap at (10, 6) and (7, 23) -/

section CrossSwapStep

/-- `(10, 7)` and `(6, 23)` form a valid `2 × 2` cross-swap site in `exampleHX`. -/
theorem isCrossSwapSite_example : IsCrossSwapSite exampleHX 10 7 6 23 := by
  rw [isCrossSwapSite_iff]
  decide

/-- Perturbed matrix `H_X'` obtained by applying a `2 × 2` cross swap at `(10, 6)` and
`(7, 23)` to `exampleHX`. -/
def exampleHX' : Matrix (Fin 12) (Fin 32) (ZMod 2) :=
  crossSwap exampleHX 10 7 6 23

theorem exampleHX'_def : exampleHX' = crossSwap exampleHX 10 7 6 23 := by rfl

@[simp] theorem exampleHX'_apply (i : Fin 12) (j : Fin 32) :
    exampleHX' i j =
      exampleHX i j + if (i = 10 ∨ i = 7) ∧ (j = 6 ∨ j = 23) then 1 else 0 := by
  rw [exampleHX'_def, crossSwap_apply]

/-- `exampleHX'` differs structurally from `exampleHX`. -/
theorem exampleHX'_ne_exampleHX : exampleHX' ≠ exampleHX := by
  intro heq
  have h := congrArg (fun M ↦ M 10 6) heq
  rw [exampleHX'_apply] at h
  revert h
  decide

/-- `exampleHX'` preserves `(3, 8)`-biregularity. -/
theorem isBiregular_exampleHX' : Matrix.IsBiregular exampleHX' 3 8 :=
  isBiregular_crossSwap isCrossSwapSite_example isBiregular_exampleHX

theorem exampleHX'_mul_HZ_transpose_apply (k i : Fin 12) :
    (exampleHX' * exampleHZᵀ) k i =
      if k = 10 ∨ k = 7 then exampleHZ i 6 + exampleHZ i 23 else 0 := by
  have hinit : exampleHX * exampleHZᵀ = 0 := (isCSSPair_def _ _).mp isCSSPair_example_init
  have hadd : exampleHX' * exampleHZᵀ =
      exampleHX * exampleHZᵀ + crossSwapMask (10 : Fin 12) 7 (6 : Fin 32) 23 * exampleHZᵀ := by
    rw [exampleHX', crossSwap_def, Matrix.add_mul]
  rw [hadd, hinit, zero_add, Matrix.mul_apply]
  by_cases hk : k = 10 ∨ k = 7
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    have hother : ∀ j ∈ (Finset.univ : Finset (Fin 32)),
        j ∉ ({6, 23} : Finset (Fin 32)) →
          crossSwapMask 10 7 6 23 k j * exampleHZᵀ j i = 0 := by
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [crossSwapMask_apply, hj.1, hj.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({6, 23} : Finset (Fin 32))) hother,
      Finset.sum_pair (by decide : (6 : Fin 32) ≠ 23)]
    simp [crossSwapMask_apply, hk]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    push Not at hk
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [crossSwapMask_apply_eq_zero_of_not_row _ _ hk.1 hk.2, zero_mul]

/-- The cross-swapped pair `(exampleHX', exampleHZ)` violates CSS orthogonality. -/
theorem not_isCSSPair_example_swapped : ¬ IsCSSPair exampleHX' exampleHZ := by
  intro hcss
  have h0 := congrArg (fun M ↦ M 10 2) ((isCSSPair_def _ _).mp hcss)
  rw [exampleHX'_mul_HZ_transpose_apply, Matrix.zero_apply] at h0
  revert h0
  decide

end CrossSwapStep

/-! ### 3. Localization Index Sets I, J, K and Dimensions -/

section LocalizationSets

/-- Violated `H_Z` row index set `I = {2, 3, 6, 7, 10, 11}`. -/
def exampleI : Finset (Fin 12) :=
  {2, 3, 6, 7, 10, 11}

/-- Affected variable column set `J = {2, 3, 6, 7, ..., 30, 31}`. -/
def exampleJ : Finset (Fin 32) :=
  {2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31}

/-- Affected `H_X'` check row set `K = {2, 3, 6, 7, 10, 11}`. -/
def exampleK : Finset (Fin 12) :=
  {2, 3, 6, 7, 10, 11}

theorem mem_exampleI_iff (i : Fin 12) : i ∈ exampleI ↔ i.1 % 4 = 2 ∨ i.1 % 4 = 3 := by
  fin_cases i <;> decide

theorem mem_exampleJ_iff (j : Fin 32) : j ∈ exampleJ ↔ j.1 % 4 = 2 ∨ j.1 % 4 = 3 := by
  fin_cases j <;> decide

theorem mem_exampleK_iff (k : Fin 12) : k ∈ exampleK ↔ k.1 % 4 = 2 ∨ k.1 % 4 = 3 := by
  fin_cases k <;> decide

/-- `violatedRows exampleHX' exampleHZ = exampleI`. -/
theorem violatedRows_example_eq : violatedRows exampleHX' exampleHZ = exampleI := by
  ext i
  rw [mem_violatedRows, mem_exampleI_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [exampleHX'_mul_HZ_transpose_apply] at hk
    split_ifs at hk with h
    · by_contra hnot
      push Not at hnot
      have hz6 : exampleHZ i 6 = 0 := by simp [exampleHZ_apply, hnot.1]
      have hz23 : exampleHZ i 23 = 0 := by simp [exampleHZ_apply, hnot.2]
      rw [hz6, hz23, add_zero] at hk
      exact hk rfl
    · exact absurd rfl hk
  · rintro (h2 | h3)
    · refine ⟨10, ?_⟩; simp [exampleHX'_mul_HZ_transpose_apply, exampleHZ_apply, h2]
    · refine ⟨10, ?_⟩; simp [exampleHX'_mul_HZ_transpose_apply, exampleHZ_apply, h3]

/-- `affectedCols exampleHX' exampleHZ = exampleJ`. -/
theorem affectedCols_example_eq : affectedCols exampleHX' exampleHZ = exampleJ := by
  ext j
  rw [mem_affectedCols, violatedRows_example_eq, mem_exampleJ_iff]
  constructor
  · rintro ⟨i, hi, hij⟩
    rw [mem_exampleI_iff] at hi
    rw [exampleHZ_apply] at hij
    split_ifs at hij with heq
    · rwa [← heq]
    · exact absurd rfl hij
  · rintro (h2 | h3)
    · exact ⟨2, by decide, by simp [exampleHZ_apply, h2]⟩
    · exact ⟨3, by decide, by simp [exampleHZ_apply, h3]⟩

/-- `affectedChecks exampleHX' exampleHZ = exampleK`. -/
theorem affectedChecks_example_eq : affectedChecks exampleHX' exampleHZ = exampleK := by
  ext k
  rw [mem_affectedChecks, affectedCols_example_eq, mem_exampleK_iff]
  constructor
  · rintro ⟨j, hj, hkj⟩
    rw [mem_exampleJ_iff] at hj
    by_cases h10 : k = 10
    · left; subst h10; decide
    · by_cases h7 : k = 7
      · right; subst h7; decide
      · rw [exampleHX', crossSwap_apply_of_not_row _ _ _ h10 h7, exampleHX_apply] at hkj
        split_ifs at hkj with heq
        · rwa [heq]
        · exact absurd rfl hkj
  · rintro (h2 | h3)
    · refine ⟨2, by decide, ?_⟩
      rw [exampleHX', crossSwap_apply_of_not_col _ _ _ (by decide : (2 : Fin 32) ≠ 6)
        (by decide : (2 : Fin 32) ≠ 23), exampleHX_apply]
      simp [h2]
    · refine ⟨3, by decide, ?_⟩
      rw [exampleHX', crossSwap_apply_of_not_col _ _ _ (by decide : (3 : Fin 32) ≠ 6)
        (by decide : (3 : Fin 32) ≠ 23), exampleHX_apply]
      simp [h3]

theorem card_exampleI : (violatedRows exampleHX' exampleHZ).card = 6 := by
  rw [violatedRows_example_eq]; decide

theorem card_exampleJ : (affectedCols exampleHX' exampleHZ).card = 16 := by
  rw [affectedCols_example_eq]; decide

theorem card_exampleK : (affectedChecks exampleHX' exampleHZ).card = 6 := by
  rw [affectedChecks_example_eq]; decide

theorem card_example_vars :
    Fintype.card
      (violatedRows exampleHX' exampleHZ × affectedCols exampleHX' exampleHZ) = 96 := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_exampleI, card_exampleJ]

theorem card_example_eqns :
    Fintype.card
      (affectedChecks exampleHX' exampleHZ × violatedRows exampleHX' exampleHZ) = 36 := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_exampleK, card_exampleI]

end LocalizationSets

/-! ### 4. Algebraic Rank Analysis (Rank 31, 65 DoF; Parity-Only Rank 18) -/

section RankAnalysis

/-- Ordered index embedding `Fin 6 → Fin 12` enumerating `exampleI` and `exampleK`. -/
def exampleKMap : Fin 6 → Fin 12 :=
  ![2, 3, 6, 7, 10, 11]

@[simp] theorem exampleKMap_apply (r : Fin 6) :
    exampleKMap r = ![2, 3, 6, 7, 10, 11] r := by
  rfl

/-- Ordered index embedding `Fin 16 → Fin 32` enumerating `exampleJ`. -/
def exampleJMap : Fin 16 → Fin 32 :=
  ![2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31]

@[simp] theorem exampleJMap_apply (c : Fin 16) :
    exampleJMap c = ![2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31] c := by
  rfl

/-- Localized `6 × 16` submatrix `(H_X')_{K, J}` over `ZMod 2`. -/
def exampleSubHX' : Matrix (Fin 6) (Fin 16) (ZMod 2) :=
  exampleHX'.submatrix exampleKMap exampleJMap

private theorem exampleKMap_val (r : Fin 6) : (exampleKMap r).1 = 4 * (r.1 / 2) + r.1 % 2 + 2 := by
  fin_cases r <;> decide

private theorem exampleJMap_val (c : Fin 16) : (exampleJMap c).1 = 4 * (c.1 / 2) + c.1 % 2 + 2 := by
  fin_cases c <;> decide

private def fin6EquivOfEqExampleI {S : Finset (Fin 12)} (hS : S = exampleI) : Fin 6 ≃ S where
  toFun r := ⟨exampleKMap r, hS ▸ by fin_cases r <;> decide⟩
  invFun i := ⟨2 * (i.1.1 / 4) + (i.1.1 % 4 - 2), by
    have h := (mem_exampleI_iff i.1).mp (hS ▸ i.2)
    omega⟩
  left_inv r := by ext; dsimp; rw [exampleKMap_val]; omega
  right_inv i := by
    ext
    have h := (mem_exampleI_iff i.1).mp (hS ▸ i.2)
    dsimp; rw [exampleKMap_val, Fin.val_mk]; omega

/-- Canonical indexing equivalence `Fin 6 ≃ violatedRows exampleHX' exampleHZ`. -/
def exampleIEquiv : Fin 6 ≃ violatedRows exampleHX' exampleHZ :=
  fin6EquivOfEqExampleI violatedRows_example_eq

@[simp] theorem exampleIEquiv_apply (r : Fin 6) : (exampleIEquiv r).1 = exampleKMap r := by
  rfl

/-- Canonical indexing equivalence `Fin 6 ≃ affectedChecks exampleHX' exampleHZ`. -/
def exampleKEquiv : Fin 6 ≃ affectedChecks exampleHX' exampleHZ :=
  fin6EquivOfEqExampleI affectedChecks_example_eq

@[simp] theorem exampleKEquiv_apply (r : Fin 6) : (exampleKEquiv r).1 = exampleKMap r := by
  rfl

/-- Canonical indexing equivalence `Fin 16 ≃ affectedCols exampleHX' exampleHZ`. -/
def exampleJEquiv : Fin 16 ≃ affectedCols exampleHX' exampleHZ where
  toFun c := ⟨exampleJMap c, affectedCols_example_eq ▸ by fin_cases c <;> decide⟩
  invFun j := ⟨2 * (j.1.1 / 4) + (j.1.1 % 4 - 2), by
    have h := (mem_exampleJ_iff j.1).mp (affectedCols_example_eq ▸ j.2)
    omega⟩
  left_inv c := by ext; dsimp; rw [exampleJMap_val]; omega
  right_inv j := by
    ext
    have h := (mem_exampleJ_iff j.1).mp (affectedCols_example_eq ▸ j.2)
    dsimp; rw [exampleJMap_val, Fin.val_mk]; omega

@[simp] theorem exampleJEquiv_apply (c : Fin 16) : (exampleJEquiv c).1 = exampleJMap c := by
  rfl

private theorem exampleSubHX'_apply (r : Fin 6) (c : Fin 16) :
    exampleSubHX' r c =
      (if (exampleKMap r).1 % 4 = (exampleJMap c).1 % 4 then 1 else 0) +
        if (exampleKMap r = 10 ∨ exampleKMap r = 7) ∧
            (exampleJMap c = 6 ∨ exampleJMap c = 23) then 1 else 0 := by
  rw [exampleSubHX', Matrix.submatrix_apply, exampleHX'_apply, exampleHX_apply]

private theorem exampleSubHX'_row_two : exampleSubHX'.row 2 = exampleSubHX'.row 0 := by
  ext j
  simp only [Matrix.row_apply, exampleSubHX'_apply]
  fin_cases j <;> decide

private theorem exampleSubHX'_row_five : exampleSubHX'.row 5 = exampleSubHX'.row 1 := by
  ext j
  simp only [Matrix.row_apply, exampleSubHX'_apply]
  fin_cases j <;> decide

private theorem exampleSubHX'_row_four :
    exampleSubHX'.row 4 = exampleSubHX'.row 0 + exampleSubHX'.row 1 + exampleSubHX'.row 3 := by
  ext j
  simp only [Pi.add_apply, Matrix.row_apply, exampleSubHX'_apply]
  fin_cases j <;> decide

private theorem exampleSubHX'_row_zero_add_one :
    exampleSubHX'.row 0 + exampleSubHX'.row 1 = 1 := by
  ext j
  simp only [Pi.add_apply, Matrix.row_apply, Pi.one_apply, exampleSubHX'_apply]
  fin_cases j <;> decide

private theorem exampleSubHX'_mulVec_row_eq (z : Fin 16 → ZMod 2) :
    (exampleSubHX' *ᵥ z) 2 = (exampleSubHX' *ᵥ z) 0 ∧
      (exampleSubHX' *ᵥ z) 5 = (exampleSubHX' *ᵥ z) 1 ∧
      (exampleSubHX' *ᵥ z) 4 =
        (exampleSubHX' *ᵥ z) 0 + (exampleSubHX' *ᵥ z) 1 + (exampleSubHX' *ᵥ z) 3 := by
  have hr : ∀ i : Fin 6, (exampleSubHX' *ᵥ z) i = exampleSubHX'.row i ⬝ᵥ z := fun _ ↦ rfl
  exact ⟨by rw [hr 2, hr 0, exampleSubHX'_row_two],
    by rw [hr 5, hr 1, exampleSubHX'_row_five],
    by rw [hr 4, hr 0, hr 1, hr 3, exampleSubHX'_row_four, add_dotProduct, add_dotProduct]⟩

private def exampleSubHX'Preimage (v : Fin 3 → ZMod 2) : Fin 16 → ZMod 2
  | 0 => v 0 + v 1 + v 2
  | 1 => v 1
  | 2 => v 1 + v 2
  | _ => 0

private theorem exampleSubHX'_mulVec_preimage (v : Fin 3 → ZMod 2) :
    (exampleSubHX' *ᵥ exampleSubHX'Preimage v) 0 = v 0 ∧
      (exampleSubHX' *ᵥ exampleSubHX'Preimage v) 1 = v 1 ∧
      (exampleSubHX' *ᵥ exampleSubHX'Preimage v) 3 = v 2 := by
  have hsum : ∀ r : Fin 6, (exampleSubHX' *ᵥ exampleSubHX'Preimage v) r =
      exampleSubHX' r 0 * (v 0 + v 1 + v 2) + exampleSubHX' r 1 * v 1 +
        exampleSubHX' r 2 * (v 1 + v 2) := by
    intro r
    rw [Matrix.mulVec, dotProduct,
      ← Finset.sum_subset (Finset.subset_univ ({0, 1, 2} : Finset (Fin 16))) fun j _ hj ↦ by
        fin_cases j <;> simp_all [exampleSubHX'Preimage]]
    simp [exampleSubHX'Preimage, Finset.sum_insert, add_assoc]
  have h0 : exampleSubHX' 0 0 = 1 ∧ exampleSubHX' 0 1 = 0 ∧ exampleSubHX' 0 2 = 1 := by
    simp only [exampleSubHX'_apply]; decide
  have h1 : exampleSubHX' 1 0 = 0 ∧ exampleSubHX' 1 1 = 1 ∧ exampleSubHX' 1 2 = 0 := by
    simp only [exampleSubHX'_apply]; decide
  have h3 : exampleSubHX' 3 0 = 0 ∧ exampleSubHX' 3 1 = 1 ∧ exampleSubHX' 3 2 = 1 := by
    simp only [exampleSubHX'_apply]; decide
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum 0, h0.1, h0.2.1, h0.2.2, one_mul, zero_mul, add_zero, one_mul,
      add_assoc (v 0) (v 1) (v 2), add_assoc (v 0), CharTwo.add_self_eq_zero, add_zero]
  · rw [hsum 1, h1.1, h1.2.1, h1.2.2, zero_mul, one_mul, zero_mul, zero_add, add_zero]
  · rw [hsum 3, h3.1, h3.2.1, h3.2.2, zero_mul, one_mul, one_mul, zero_add, ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]

private def exampleSubHX'RangeEquiv :
    exampleSubHX'.mulVecLin.range ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun y := ![y.1 0, y.1 1, y.1 3]
  invFun v := ⟨exampleSubHX' *ᵥ exampleSubHX'Preimage v, ⟨exampleSubHX'Preimage v, rfl⟩⟩
  map_add' y₁ y₂ := by ext i; fin_cases i <;> simp
  map_smul' c y := by ext i; fin_cases i <;> simp
  left_inv y := by
    rcases y with ⟨y, x, rfl⟩
    apply Subtype.ext; ext r; dsimp only; rw [Matrix.mulVecLin_apply]
    let v : Fin 3 → ZMod 2 :=
      ![(exampleSubHX' *ᵥ x) 0, (exampleSubHX' *ᵥ x) 1, (exampleSubHX' *ᵥ x) 3]
    have hv := exampleSubHX'_mulVec_preimage v
    have hy := exampleSubHX'_mulVec_row_eq x
    have hp := exampleSubHX'_mulVec_row_eq (exampleSubHX'Preimage v)
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by fin_cases r <;> decide
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hv.1.trans rfl
    · exact hv.2.1.trans rfl
    · rw [hp.1, hv.1, hy.1]; rfl
    · exact hv.2.2.trans rfl
    · rw [hp.2.2, hv.1, hv.2.1, hv.2.2, hy.2.2]; rfl
    · rw [hp.2.1, hv.2.1, hy.2.1]; rfl
  right_inv v := by
    have hv := exampleSubHX'_mulVec_preimage v
    ext i; fin_cases i <;> simp [hv.1, hv.2.1, hv.2.2]

/-- The localized `6 × 16` matrix `exampleSubHX'` has rank `3` over `ZMod 2`. -/
theorem exampleSubHX'_rank : exampleSubHX'.rank = 3 := by
  rw [Matrix.rank, exampleSubHX'RangeEquiv.finrank_eq, Module.finrank_fin_fun]

/-- Parity equations of the local repair ILP cast modulo `2`. -/
def exampleILPParityGF2Matrix :
    Matrix (affectedChecks exampleHX' exampleHZ × violatedRows exampleHX' exampleHZ)
      (violatedRows exampleHX' exampleHZ × affectedCols exampleHX' exampleHZ) (ZMod 2) :=
  (ilpParityMatrix exampleHX' exampleHZ).map (Int.cast : ℤ → ZMod 2)

/-- Mod-`2` row-balance equations on `violatedRows exampleHX' exampleHZ`. -/
def exampleRowBalanceGF2Matrix :
    Matrix (violatedRows exampleHX' exampleHZ)
      (violatedRows exampleHX' exampleHZ × affectedCols exampleHX' exampleHZ) (ZMod 2) :=
  Matrix.of fun i ij ↦ if i = ij.1 then 1 else 0

/-- Mod-`2` column-balance equations on `affectedCols exampleHX' exampleHZ`. -/
def exampleColBalanceGF2Matrix :
    Matrix (affectedCols exampleHX' exampleHZ)
      (violatedRows exampleHX' exampleHZ × affectedCols exampleHX' exampleHZ) (ZMod 2) :=
  Matrix.of fun j ij ↦ if j = ij.2 then 1 else 0

/-- Combined mod-`2` constraint matrix stacking `exampleILPParityGF2Matrix` with the mod-`2`
row-balance and column-balance equations. -/
def exampleCombinedGF2Matrix :
    Matrix
      ((affectedChecks exampleHX' exampleHZ × violatedRows exampleHX' exampleHZ) ⊕
        violatedRows exampleHX' exampleHZ ⊕ affectedCols exampleHX' exampleHZ)
      (violatedRows exampleHX' exampleHZ × affectedCols exampleHX' exampleHZ) (ZMod 2) :=
  Matrix.fromRows exampleILPParityGF2Matrix
    (Matrix.fromRows exampleRowBalanceGF2Matrix exampleColBalanceGF2Matrix)

/-- Mod-`2` balance coefficients match `1 - 2 H_{Z, i, j}` modulo `2`. -/
theorem exampleRowBalanceGF2Matrix_apply_eq_cast (i : violatedRows exampleHX' exampleHZ)
    (ij : violatedRows exampleHX' exampleHZ × affectedCols exampleHX' exampleHZ) :
    exampleRowBalanceGF2Matrix i ij =
      if i = ij.1 then ((1 - 2 * ((exampleHZ i.1 ij.2.1).val : ℤ) : ℤ) : ZMod 2) else 0 := by
  have h1 : ((1 - 2 * ((exampleHZ i.1 ij.2.1).val : ℤ) : ℤ) : ZMod 2) = 1 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    push_cast
    rw [h2, zero_mul, sub_zero]
  rw [exampleRowBalanceGF2Matrix, Matrix.of_apply, h1]

private theorem exampleILPParityGF2Matrix_mulVec_apply
    (x : violatedRows exampleHX' exampleHZ × affectedCols exampleHX' exampleHZ → ZMod 2)
    (k i : Fin 6) :
    (exampleILPParityGF2Matrix *ᵥ x) (exampleKEquiv k, exampleIEquiv i) =
      (exampleSubHX' *ᵥ fun j : Fin 16 ↦ x (exampleIEquiv i, exampleJEquiv j)) k := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (exampleIEquiv i)]
  · rw [← Equiv.sum_comp exampleJEquiv, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [exampleILPParityGF2Matrix, Matrix.map_apply]
    rw [ilpParityMatrix_apply]
    simp only [↓reduceIte, Int.cast_natCast, ZMod.natCast_zmod_val,
      exampleKEquiv_apply, exampleJEquiv_apply, exampleSubHX', Matrix.submatrix_apply]
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp [exampleILPParityGF2Matrix, ilpParityMatrix_apply, Ne.symm hi']
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem sum_eq_zero_of_mem_exampleSubHX'_checkedBy {v : Fin 16 → ZMod 2}
    (hv : v ∈ exampleSubHX'.checkedBy) : ∑ j : Fin 16, v j = 0 := by
  rw [Matrix.mem_checkedBy_iff] at hv
  have hdot : (∑ j : Fin 16, v j) = (1 : Fin 16 → ZMod 2) ⬝ᵥ v := by simp [dotProduct]
  rw [hdot, ← exampleSubHX'_row_zero_add_one, add_dotProduct]
  have h0 : exampleSubHX'.row 0 ⬝ᵥ v = 0 := congrFun hv 0
  have h1 : exampleSubHX'.row 1 ⬝ᵥ v = 0 := congrFun hv 1
  rw [h0, h1, add_zero]

private theorem mem_ker_exampleILPParityGF2Matrix_iff
    (x : violatedRows exampleHX' exampleHZ × affectedCols exampleHX' exampleHZ → ZMod 2) :
    x ∈ LinearMap.ker exampleILPParityGF2Matrix.mulVecLin ↔
      ∀ i : Fin 6, (fun j : Fin 16 ↦ x (exampleIEquiv i, exampleJEquiv j)) ∈
        exampleSubHX'.checkedBy := by
  rw [LinearMap.mem_ker]; change exampleILPParityGF2Matrix *ᵥ x = 0 ↔ _
  constructor
  · intro h i; rw [Matrix.mem_checkedBy_iff]; ext k
    have hk := congrFun h (exampleKEquiv k, exampleIEquiv i)
    rwa [exampleILPParityGF2Matrix_mulVec_apply] at hk
  · intro h; ext ⟨k, i⟩
    obtain ⟨k', rfl⟩ := exampleKEquiv.surjective k
    obtain ⟨i', rfl⟩ := exampleIEquiv.surjective i
    rw [exampleILPParityGF2Matrix_mulVec_apply]
    exact congrFun (Matrix.mem_checkedBy_iff.mp (h i')) k'

/-- Kernel membership characterization for `exampleCombinedGF2Matrix`. -/
theorem mem_ker_exampleCombinedGF2Matrix_iff
    (x : violatedRows exampleHX' exampleHZ × affectedCols exampleHX' exampleHZ → ZMod 2) :
    x ∈ LinearMap.ker exampleCombinedGF2Matrix.mulVecLin ↔
      (∀ i : Fin 6, (fun j : Fin 16 ↦ x (exampleIEquiv i, exampleJEquiv j)) ∈
        exampleSubHX'.checkedBy) ∧
      (∀ j : Fin 16, ∑ i : Fin 6, x (exampleIEquiv i, exampleJEquiv j) = 0) := by
  rw [LinearMap.mem_ker]; change exampleCombinedGF2Matrix *ᵥ x = 0 ↔ _
  rw [exampleCombinedGF2Matrix, Matrix.fromRows_mulVec, Matrix.fromRows_mulVec]
  have hsum : (Sum.elim (exampleILPParityGF2Matrix *ᵥ x)
      (Sum.elim (exampleRowBalanceGF2Matrix *ᵥ x) (exampleColBalanceGF2Matrix *ᵥ x)) = 0) ↔
      exampleILPParityGF2Matrix *ᵥ x = 0 ∧ exampleRowBalanceGF2Matrix *ᵥ x = 0 ∧
        exampleColBalanceGF2Matrix *ᵥ x = 0 := by simp [funext_iff, Sum.forall]
  have hpar : exampleILPParityGF2Matrix *ᵥ x = 0 ↔
      ∀ i : Fin 6, (fun j : Fin 16 ↦ x (exampleIEquiv i, exampleJEquiv j)) ∈
        exampleSubHX'.checkedBy := by
    simpa [LinearMap.mem_ker] using mem_ker_exampleILPParityGF2Matrix_iff x
  have hcol_eval : ∀ j : Fin 16, (exampleColBalanceGF2Matrix *ᵥ x) (exampleJEquiv j) =
      ∑ i : Fin 6, x (exampleIEquiv i, exampleJEquiv j) := by
    intro j
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm,
      Finset.sum_eq_single (exampleJEquiv j)]
    · rw [← Equiv.sum_comp exampleIEquiv]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [exampleColBalanceGF2Matrix]
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun i _ ↦ by simp [exampleColBalanceGF2Matrix, Ne.symm hj']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hcol_iff : exampleColBalanceGF2Matrix *ᵥ x = 0 ↔
      ∀ j : Fin 16, ∑ i : Fin 6, x (exampleIEquiv i, exampleJEquiv j) = 0 :=
    ⟨fun h j ↦ by rw [← hcol_eval j, h]; rfl, fun h ↦ by
      ext j'; obtain ⟨j, rfl⟩ := exampleJEquiv.surjective j'; exact (hcol_eval j).trans (h j)⟩
  have hrow_imp : exampleILPParityGF2Matrix *ᵥ x = 0 → exampleRowBalanceGF2Matrix *ᵥ x = 0 := by
    intro hp; have hchk := hpar.mp hp
    ext i'; obtain ⟨i, rfl⟩ := exampleIEquiv.surjective i'
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (exampleIEquiv i)]
    · rw [← Equiv.sum_comp exampleJEquiv]
      exact (Finset.sum_congr rfl fun j _ ↦ by simp [exampleRowBalanceGF2Matrix]).trans
        (sum_eq_zero_of_mem_exampleSubHX'_checkedBy (hchk i))
    · intro i'' _ hi''
      exact Finset.sum_eq_zero fun j _ ↦ by simp [exampleRowBalanceGF2Matrix, Ne.symm hi'']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum, hpar, hcol_iff]
  exact ⟨fun ⟨hp, _, hc⟩ ↦ ⟨hp, hc⟩, fun ⟨hp, hc⟩ ↦ ⟨hp, hrow_imp (hpar.mpr hp), hc⟩⟩

private def exampleCombinedGF2MatrixKerEquiv :
    LinearMap.ker exampleCombinedGF2Matrix.mulVecLin ≃ₗ[ZMod 2]
      (Fin 5 → exampleSubHX'.checkedBy) where
  toFun x r := ⟨fun j ↦ x.1 (exampleIEquiv r.castSucc, exampleJEquiv j),
    ((mem_ker_exampleCombinedGF2Matrix_iff x.1).mp x.2).1 r.castSucc⟩
  invFun y :=
    ⟨fun p ↦ Fin.lastCases (∑ r : Fin 5, (y r).1) (fun r ↦ (y r).1)
        (exampleIEquiv.symm p.1) (exampleJEquiv.symm p.2),
      (mem_ker_exampleCombinedGF2Matrix_iff _).mpr ⟨fun i ↦ by
        have hslice : (fun j : Fin 16 ↦
            Fin.lastCases (∑ r : Fin 5, (y r).1) (fun r ↦ (y r).1)
              (exampleIEquiv.symm (exampleIEquiv i))
              (exampleJEquiv.symm (exampleJEquiv j))) =
            Fin.lastCases (∑ r : Fin 5, (y r).1) (fun r ↦ (y r).1) i := by
          ext j; simp
        rw [hslice]
        refine Fin.lastCases ?_ (fun r ↦ ?_) i
        · rw [Fin.lastCases_last]; exact Submodule.sum_mem _ fun r _ ↦ (y r).2
        · rw [Fin.lastCases_castSucc]; exact (y r).2, fun j ↦ by
        simp only [Equiv.symm_apply_apply]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_castSucc]
        rw [Fin.lastCases_last, Finset.sum_apply, CharTwo.add_self_eq_zero]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext ⟨i, j⟩
    obtain ⟨i', rfl⟩ := exampleIEquiv.surjective i
    obtain ⟨j', rfl⟩ := exampleJEquiv.surjective j
    simp only [Equiv.symm_apply_apply]
    refine Fin.lastCases ?_ (fun r ↦ by simp [Fin.lastCases_castSucc]) i'
    rw [Fin.lastCases_last, Finset.sum_apply]
    have hcol := ((mem_ker_exampleCombinedGF2Matrix_iff x.1).mp x.2).2 j'
    rw [Fin.sum_univ_castSucc, CharTwo.add_eq_zero] at hcol
    exact hcol
  right_inv y := by ext r j; simp [Fin.lastCases_castSucc]

private theorem finrank_example_vars_fun :
    Module.finrank (ZMod 2)
      (violatedRows exampleHX' exampleHZ × affectedCols exampleHX' exampleHZ → ZMod 2) = 96 := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, card_example_vars,
    smul_eq_mul, Module.finrank_self, mul_one]

/-- The kernel of `exampleCombinedGF2Matrix.mulVecLin` has dimension `65` over `ZMod 2`. -/
theorem exampleCombinedGF2Matrix_finrank_ker :
    Module.finrank (ZMod 2) (LinearMap.ker exampleCombinedGF2Matrix.mulVecLin) = 65 := by
  rw [exampleCombinedGF2MatrixKerEquiv.finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Matrix.finrank_checkedBy, Fintype.card_fin, exampleSubHX'_rank]

/-- The combined mod-`2` repair constraint matrix has rank `31` (`96 - 65 = 31`). -/
theorem exampleCombinedGF2Matrix_rank : exampleCombinedGF2Matrix.rank = 31 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker exampleCombinedGF2Matrix.mulVecLin
  rw [finrank_example_vars_fun, exampleCombinedGF2Matrix_finrank_ker] at hrn
  exact Nat.eq_sub_of_add_eq hrn

private def exampleILPParityGF2MatrixKerEquiv :
    LinearMap.ker exampleILPParityGF2Matrix.mulVecLin ≃ₗ[ZMod 2]
      (Fin 6 → exampleSubHX'.checkedBy) where
  toFun x i := ⟨fun j ↦ x.1 (exampleIEquiv i, exampleJEquiv j),
    (mem_ker_exampleILPParityGF2Matrix_iff x.1).mp x.2 i⟩
  invFun y :=
    ⟨fun p ↦ (y (exampleIEquiv.symm p.1)).1 (exampleJEquiv.symm p.2),
      (mem_ker_exampleILPParityGF2Matrix_iff _).mpr fun i ↦ by simpa using (y i).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext ⟨i, j⟩
    obtain ⟨i', rfl⟩ := exampleIEquiv.surjective i
    obtain ⟨j', rfl⟩ := exampleJEquiv.surjective j
    simp
  right_inv y := by ext i j; simp

/-- Without balance constraints, `ilpParityMatrix` cast to `ZMod 2` has rank `18` (`78` DoF). -/
theorem exampleILPParityGF2Matrix_rank :
    (Matrix.map (ilpParityMatrix exampleHX' exampleHZ) (Int.cast : ℤ → ZMod 2)).rank = 18 := by
  change exampleILPParityGF2Matrix.rank = 18
  have hker :
      Module.finrank (ZMod 2) (LinearMap.ker exampleILPParityGF2Matrix.mulVecLin) = 78 := by
    rw [exampleILPParityGF2MatrixKerEquiv.finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Matrix.finrank_checkedBy, Fintype.card_fin, exampleSubHX'_rank]
  have hrn := LinearMap.finrank_range_add_finrank_ker exampleILPParityGF2Matrix.mulVecLin
  rw [finrank_example_vars_fun, hker] at hrn
  exact Nat.eq_sub_of_add_eq hrn

end RankAnalysis

end Papers.arxiv_2511_04634
