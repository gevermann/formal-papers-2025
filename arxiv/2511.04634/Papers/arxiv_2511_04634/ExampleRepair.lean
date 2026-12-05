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

public import Papers.arxiv_2511_04634.Example

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Worked 12 × 32 Local Repair Solution and Randomized Pair (Section IV, Parts 5–6)

Formalizes the perturbation `Δ`, the ILP feasible solution and repaired matrix `H_Z'`, and the
final randomized `(3, 8)`-regular `[[32, 8, 2]]` CSS pair (full row rank `12`, `k = 8` logical
qubits, minimum-weight logical representatives, and exact CSS distances `d_X = 4`, `d_Z = 2`)
from Section IV ("Example") of Okada and Kasai, *Random Construction of Quantum LDPC Codes*
(`arXiv:2511.04634v2`).

## Main declarations

* `Papers.arxiv_2511_04634.exampleDelta`, `Papers.arxiv_2511_04634.examplePaperHZ'`,
  `Papers.arxiv_2511_04634.exampleHZ_add_delta_eq`,
  `Papers.arxiv_2511_04634.supportedOn_exampleDelta`,
  `Papers.arxiv_2511_04634.exampleDeltaX`, `Papers.arxiv_2511_04634.exampleDeltaSlack`,
  `Papers.arxiv_2511_04634.ilpVecToDelta_exampleDelta`,
  `Papers.arxiv_2511_04634.isLocalRepairILPFeasible_exampleDelta`,
  `Papers.arxiv_2511_04634.isCSSPair_example_paperHZ'`,
  `Papers.arxiv_2511_04634.isBiregular_example_paperHZ'`,
  `Papers.arxiv_2511_04634.examplePaperHZ'_repairedCSSCode`: printed perturbation `Δ`, ILP
  feasibility witness, and verification of `H_Z' = H_Z + Δ`.
* `Papers.arxiv_2511_04634.exampleRandomizedHX`,
  `Papers.arxiv_2511_04634.exampleRandomizedHZ`,
  `Papers.arxiv_2511_04634.isCSSPair_exampleRandomized`,
  `Papers.arxiv_2511_04634.isBiregular_exampleRandomizedHX`,
  `Papers.arxiv_2511_04634.isBiregular_exampleRandomizedHZ`,
  `Papers.arxiv_2511_04634.exampleRandomizedCSSCode`,
  `Papers.arxiv_2511_04634.exampleRandomizedHX_rank`,
  `Papers.arxiv_2511_04634.exampleRandomizedHZ_rank`,
  `Papers.arxiv_2511_04634.exampleRandomizedCSSCode_logicalQubits`,
  `Papers.arxiv_2511_04634.exampleRandomizedCSSCode_finrank_codeX`,
  `Papers.arxiv_2511_04634.exampleRandomizedCSSCode_finrank_codeZ`,
  `Papers.arxiv_2511_04634.exampleRandomizedRepX`,
  `Papers.arxiv_2511_04634.exampleRandomizedRepZ`,
  `Papers.arxiv_2511_04634.exampleRandomizedCSSCode_distX`,
  `Papers.arxiv_2511_04634.exampleRandomizedCSSCode_distZ`,
  `Papers.arxiv_2511_04634.exampleRandomizedCSSCode_minDist`: final randomized `(3, 8)`-regular
  `[[32, 8, 2]]` CSS pair with full-rank checks, logical representatives, and exact distances.

## Source correspondence

* `main.tex` (`arXiv:2511.04634v2`), Section IV ("Example"):
  perturbation `Δ`, repaired `H_Z'`, and final randomized `[[32, 8, 2]]` pair `(H_X, H_Z)`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2511_04634

open Finset Matrix PaperLib TauCeti InformationTheory

/-! ### 5. Perturbation Δ, ILP Feasibility, and Repaired Matrix H_Z' -/

section DeltaAndPaperHZ

/-- Perturbation matrix `Δ` printed in Section IV (`arXiv:2511.04634v2`). -/
def exampleDelta : Matrix (Fin 12) (Fin 32) (ZMod 2) :=
  Matrix.of ![
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,1,1,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,1,0,0,1,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,1,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,1,1,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,1,0,0,1,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  ]

/-- Repaired matrix `H_Z'` printed verbatim in Section IV (`arXiv:2511.04634v2`). -/
def examplePaperHZ' : Matrix (Fin 12) (Fin 32) (ZMod 2) :=
  Matrix.of ![
    ![1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0],
    ![0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0],
    ![0,0,1,0,0,0,0,1,0,0,0,0,0,0,1,1,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0],
    ![0,0,0,0,0,0,1,0,0,0,1,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1],
    ![1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0],
    ![0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0],
    ![0,0,1,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,1,0,0,1,0,0,0,1,0,0,0,1,0],
    ![0,0,1,1,0,0,1,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,1],
    ![1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0],
    ![0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0],
    ![0,0,0,1,0,0,0,1,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0],
    ![0,0,0,0,0,0,1,0,0,0,0,1,0,0,1,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1]
  ]

/-- `exampleHZ + exampleDelta` equals `examplePaperHZ'` verbatim. -/
theorem exampleHZ_add_delta_eq : exampleHZ + exampleDelta = examplePaperHZ' := by
  ext i j
  simp only [Matrix.add_apply, exampleHZ_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- `exampleDelta` is supported on
`violatedRows exampleHX' exampleHZ × affectedCols exampleHX' exampleHZ`. -/
theorem supportedOn_exampleDelta :
    SupportedOn exampleDelta
      (violatedRows exampleHX' exampleHZ) (affectedCols exampleHX' exampleHZ) := by
  rw [violatedRows_example_eq, affectedCols_example_eq, supportedOn_iff]
  intro i j hne
  rw [mem_exampleI_iff, mem_exampleJ_iff]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide

/-- Binary ILP decision vector corresponding to `exampleDelta`. -/
def exampleDeltaX :
    violatedRows exampleHX' exampleHZ × affectedCols exampleHX' exampleHZ → ℤ :=
  fun ij ↦ ((exampleDelta ij.1.1 ij.2.1).val : ℤ)

/-- Nonnegative integer slack vector witnessing `A_big *ᵥ exampleDeltaX - 2s = b_big`. -/
def exampleDeltaSlack :
    affectedChecks exampleHX' exampleHZ × violatedRows exampleHX' exampleHZ → ℕ :=
  fun ki ↦ if ki.1.1 = 10 then 0 else 1

private theorem isBinaryVec_exampleDeltaX : IsBinaryVec exampleDeltaX := by
  rw [isBinaryVec_iff]
  intro ij
  have hv : ∀ z : ZMod 2, (z.val : ℤ) = 0 ∨ (z.val : ℤ) = 1 := fun z ↦ by
    fin_cases z <;> decide
  exact hv (exampleDelta ij.1.1 ij.2.1)

/-- Decoding `exampleDeltaX` recovers `exampleDelta`. -/
theorem ilpVecToDelta_exampleDelta :
    ilpVecToDelta exampleHX' exampleHZ exampleDeltaX = exampleDelta := by
  ext i j
  by_cases hi : i ∈ violatedRows exampleHX' exampleHZ
  · by_cases hj : j ∈ affectedCols exampleHX' exampleHZ
    · rw [ilpVecToDelta_def, extendSubmatrix_apply_mem _ hi hj, ilpVecToSubmatrix_apply]
      dsimp only [exampleDeltaX]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · rw [ilpVecToDelta_def, extendSubmatrix_apply_notMem_right _ i hj,
        (supportedOn_exampleDelta.eq_zero_of_notMem_right i hj).symm]
  · rw [ilpVecToDelta_def, extendSubmatrix_apply_notMem_left _ hi j,
      (supportedOn_exampleDelta.eq_zero_of_notMem_left hi j).symm]

/-- `(exampleDeltaX, exampleDeltaSlack)` is feasible for the local repair ILP. -/
theorem isLocalRepairILPFeasible_exampleDelta :
    IsLocalRepairILPFeasible exampleHX' exampleHZ exampleDeltaX exampleDeltaSlack := by
  rw [isLocalRepairILPFeasible_def]
  refine ⟨isBinaryVec_exampleDeltaX, fun ⟨k, i⟩ ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨k', rfl⟩ := exampleKEquiv.surjective k
    obtain ⟨i', rfl⟩ := exampleIEquiv.surjective i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single (exampleIEquiv i')]
    · rw [← Equiv.sum_comp exampleJEquiv]
      simp only [ilpParityMatrix_apply, ilpParityRhs_apply,
        exampleHX'_mul_HZ_transpose_apply, exampleKEquiv_apply, exampleIEquiv_apply,
        exampleJEquiv_apply, exampleHX'_apply, exampleHX_apply, exampleHZ_apply,
        exampleKMap_apply, exampleJMap_apply]
      dsimp only [exampleDeltaX, exampleDeltaSlack]
      simp only [exampleIEquiv_apply, exampleKEquiv_apply, exampleJEquiv_apply,
        exampleKMap_apply, exampleJMap_apply]
      fin_cases k' <;> fin_cases i' <;> decide
    · intro i'' _ hi''
      exact Finset.sum_eq_zero fun j _ ↦ by simp [ilpParityMatrix_apply, Ne.symm hi'']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · obtain ⟨i', rfl⟩ := exampleIEquiv.surjective i
    rw [← Equiv.sum_comp exampleJEquiv]
    simp only [exampleDeltaX, exampleIEquiv_apply, exampleJEquiv_apply, exampleHZ_apply,
      exampleKMap_apply, exampleJMap_apply]
    fin_cases i' <;> decide
  · obtain ⟨j', rfl⟩ := exampleJEquiv.surjective j
    rw [← Equiv.sum_comp exampleIEquiv]
    simp only [exampleDeltaX, exampleIEquiv_apply, exampleJEquiv_apply, exampleHZ_apply,
      exampleKMap_apply, exampleJMap_apply]
    fin_cases j' <;> decide

/-- `examplePaperHZ'` restores CSS orthogonality with `exampleHX'`. -/
theorem isCSSPair_example_paperHZ' : IsCSSPair exampleHX' examplePaperHZ' := by
  have hrep := (isLocalRepairILPFeasible_iff_repair exampleHX' exampleHZ
    isBinaryVec_exampleDeltaX).mp
    ⟨exampleDeltaSlack, isLocalRepairILPFeasible_exampleDelta⟩
  rw [ilpVecToDelta_exampleDelta, exampleHZ_add_delta_eq] at hrep
  exact hrep.1

/-- `examplePaperHZ'` preserves `(3, 8)`-biregularity. -/
theorem isBiregular_example_paperHZ' : Matrix.IsBiregular examplePaperHZ' 3 8 := by
  have hrep := (isLocalRepairILPFeasible_iff_repair exampleHX' exampleHZ
    isBinaryVec_exampleDeltaX).mp
    ⟨exampleDeltaSlack, isLocalRepairILPFeasible_exampleDelta⟩
  rw [ilpVecToDelta_exampleDelta, exampleHZ_add_delta_eq] at hrep
  have hb := (isBiregular_iff_hammingNorm exampleHZ 3 8).mp isBiregular_exampleHZ
  rw [isBiregular_iff_hammingNorm]
  exact ⟨fun j ↦ (hrep.2.2 j).trans (hb.1 j), fun i ↦ (hrep.2.1 i).trans (hb.2 i)⟩

/-- Validated `TauCeti.CSSCode` formed by `(exampleHX', examplePaperHZ')` via the ILP
solution. -/
def examplePaperHZ'_repairedCSSCode : TauCeti.CSSCode (ZMod 2) (Fin 32) (Fin 12) (Fin 12) where
  checkX := exampleHX'
  checkZ := examplePaperHZ'
  comm := (isCSSPair_def _ _).mp isCSSPair_example_paperHZ'

end DeltaAndPaperHZ

/-! ### 6. Final Randomized (3, 8)-Regular [[32, 8, 2]] CSS Pair -/

section RandomizedPair

/-- Final randomized `12 × 32` parity-check matrix `H_X` from Section IV. -/
def exampleRandomizedHX : Matrix (Fin 12) (Fin 32) (ZMod 2) :=
  Matrix.of ![
    ![0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0,0,1,1,0,0,0,0,1,1],
    ![0,0,0,0,0,0,1,0,0,0,1,0,1,1,0,0,1,0,0,1,0,0,0,0,0,0,0,1,1,0,0,0],
    ![1,0,0,0,0,0,0,1,0,1,1,0,0,0,0,0,1,0,0,0,0,1,0,0,1,0,1,0,0,0,0,0],
    ![1,0,0,1,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,1,1,0,1,0,0,0,0,0],
    ![0,0,1,0,0,0,0,0,1,0,1,0,0,0,1,0,0,0,1,0,0,1,0,0,0,0,0,0,0,1,0,1],
    ![1,1,0,0,1,0,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,1,1,0,0,1,1,0,0,0,0,0,0,1,1],
    ![0,0,1,0,0,0,1,1,0,0,0,1,1,0,0,0,1,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0],
    ![0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,1,1,1,0,0],
    ![0,1,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,1,0],
    ![0,0,1,0,0,0,0,0,0,1,0,1,0,0,0,1,0,0,1,0,0,0,0,0,0,0,1,1,0,1,0,0],
    ![0,0,0,1,1,0,0,0,1,0,0,0,1,1,0,1,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0]
  ]

/-- Final randomized `12 × 32` parity-check matrix `H_Z` from Section IV. -/
def exampleRandomizedHZ : Matrix (Fin 12) (Fin 32) (ZMod 2) :=
  Matrix.of ![
    ![0,1,0,0,0,1,1,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,1,1,0],
    ![0,0,0,0,0,0,1,1,1,0,0,0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0,0,1,0,0,0],
    ![1,0,0,0,0,1,0,0,1,0,1,0,1,0,0,0,0,0,0,0,1,0,1,1,0,0,0,0,0,0,0,0],
    ![1,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,1,0,0,0,1,0,1,0,0,0,0,0,1],
    ![0,0,1,1,0,1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,1,0,0,0,0,1,0,0,0,0,1],
    ![0,0,1,0,1,0,0,0,0,0,1,1,0,0,0,1,0,0,0,0,0,0,0,0,0,1,1,0,1,0,0,0],
    ![0,0,0,0,1,0,0,0,1,1,0,0,1,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    ![0,0,0,1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,0,0,0,0,1,1,0],
    ![1,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,1,0,0,0,0,1,0,0,1,0,0,1,0,1,0,0],
    ![0,0,1,0,0,0,0,0,0,1,1,0,0,1,0,0,0,1,0,1,0,0,0,0,0,1,0,0,1,0,0,0],
    ![0,1,0,1,0,0,0,1,0,0,0,0,0,1,0,1,0,1,0,1,0,0,0,0,0,0,1,0,0,0,0,0],
    ![0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,1,0,1,1,0,0,0,1,0,0,0,1]
  ]

/-- The final randomized pair `(exampleRandomizedHX, exampleRandomizedHZ)` satisfies CSS
orthogonality `H_X * H_Zᵀ = 0`. -/
theorem isCSSPair_exampleRandomized :
    IsCSSPair exampleRandomizedHX exampleRandomizedHZ := by
  rw [isCSSPair_def]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `exampleRandomizedHX` is `(3, 8)`-biregular. -/
theorem isBiregular_exampleRandomizedHX : Matrix.IsBiregular exampleRandomizedHX 3 8 := by
  rw [Matrix.isBiregular_def]
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> decide
  · fin_cases i <;> decide

/-- `exampleRandomizedHZ` is `(3, 8)`-biregular. -/
theorem isBiregular_exampleRandomizedHZ : Matrix.IsBiregular exampleRandomizedHZ 3 8 := by
  rw [Matrix.isBiregular_def]
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j <;> decide
  · fin_cases i <;> decide

/-- The randomized matrix `exampleRandomizedHX` is structurally distinct from the initial
matrix `exampleHX`. -/
theorem exampleRandomizedHX_ne_exampleHX : exampleRandomizedHX ≠ exampleHX := by
  intro heq
  have h := congrArg (fun M ↦ M 0 0) heq
  rw [exampleHX_apply] at h
  revert h
  decide

/-- The randomized matrix `exampleRandomizedHZ` is structurally distinct from the initial
matrix `exampleHZ`. -/
theorem exampleRandomizedHZ_ne_exampleHZ : exampleRandomizedHZ ≠ exampleHZ := by
  intro heq
  have h := congrArg (fun M ↦ M 0 0) heq
  rw [exampleHZ_apply] at h
  revert h
  decide

/-- Validated `TauCeti.CSSCode` formed by the final randomized `(3, 8)`-regular `12 × 32` pair. -/
def exampleRandomizedCSSCode : TauCeti.CSSCode (ZMod 2) (Fin 32) (Fin 12) (Fin 12) where
  checkX := exampleRandomizedHX
  checkZ := exampleRandomizedHZ
  comm := (isCSSPair_def _ _).mp isCSSPair_exampleRandomized

@[simp]
theorem exampleRandomizedCSSCode_checkX :
    exampleRandomizedCSSCode.checkX = exampleRandomizedHX := by
  rfl

@[simp]
theorem exampleRandomizedCSSCode_checkZ :
    exampleRandomizedCSSCode.checkZ = exampleRandomizedHZ := by
  rfl

private theorem rank_eq_of_submatrix_mul_eq_one {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (p : Fin m → Fin n)
    (inv : Matrix (Fin m) (Fin m) (ZMod 2)) (hHB : H.submatrix id p * inv = 1) :
    H.rank = m := by
  let B : Matrix (Fin n) (Fin m) (ZMod 2) :=
    Matrix.of fun j k ↦ ∑ r : Fin m, if p r = j then inv r k else 0
  have hright : H * B = 1 := by
    ext i k
    rw [Matrix.mul_apply]
    calc ∑ j : Fin n, H i j * B j k
        = ∑ j : Fin n, H i j * ∑ r : Fin m, (if p r = j then inv r k else 0) := rfl
      _ = ∑ j : Fin n, ∑ r : Fin m, H i j * (if p r = j then inv r k else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      _ = ∑ r : Fin m, ∑ j : Fin n, H i j * (if p r = j then inv r k else 0) :=
          Finset.sum_comm
      _ = ∑ r : Fin m, H i (p r) * inv r k := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_eq_single (p r)]
          · simp
          · intro j _ hj
            simp [Ne.symm hj]
          · intro hmem
            exact absurd (Finset.mem_univ (p r)) hmem
      _ = (H.submatrix id p * inv) i k := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Matrix.submatrix_apply, id_eq]
      _ = (1 : Matrix (Fin m) (Fin m) (ZMod 2)) i k := by rw [hHB]
  have hsurj : Function.Surjective H.mulVecLin := fun y ↦
    ⟨B *ᵥ y, by
      change H *ᵥ (B *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]⟩
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]

private def exampleRandomizedHXPivots : Fin 12 → Fin 32 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14]

private def exampleRandomizedHXInv : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  Matrix.of ![
    ![0,1,1,0,0,0,0,1,0,0,1,0],
    ![0,1,1,1,0,0,0,1,1,0,1,0],
    ![1,1,1,0,1,1,1,0,1,0,0,1],
    ![1,1,1,1,0,0,0,1,0,0,1,0],
    ![1,0,0,1,0,1,1,1,0,1,1,1],
    ![1,0,0,0,0,0,0,0,0,0,0,0],
    ![1,1,0,0,0,0,1,0,1,1,0,1],
    ![1,0,1,0,1,1,1,1,1,0,0,1],
    ![1,1,1,0,0,1,0,0,1,0,0,1],
    ![1,1,1,0,1,1,1,0,1,0,1,1],
    ![1,0,0,0,0,0,1,0,1,1,0,1],
    ![0,0,0,0,0,0,1,0,0,0,0,0]
  ]

private def exampleRandomizedHZPivots : Fin 12 → Fin 32 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

private def exampleRandomizedHZInv : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  Matrix.of ![
    ![0,1,1,1,1,1,0,0,1,0,1,1],
    ![0,1,1,0,1,1,0,0,1,0,1,1],
    ![1,0,1,0,0,1,1,1,1,0,1,0],
    ![0,0,1,1,1,1,1,1,0,0,1,0],
    ![0,0,0,0,0,0,0,0,0,0,0,1],
    ![1,1,1,1,1,0,0,1,0,1,0,0],
    ![0,1,1,1,1,1,0,0,0,0,1,1],
    ![0,1,0,1,0,0,1,1,1,0,1,1],
    ![0,1,1,0,1,1,1,1,1,0,0,0],
    ![0,1,1,0,1,1,0,1,1,0,0,1],
    ![1,1,0,0,1,0,1,0,0,1,1,1],
    ![0,1,1,0,1,0,0,1,1,1,0,0]
  ]

/-- `exampleRandomizedHX` has full row rank `12` over `ZMod 2`. -/
theorem exampleRandomizedHX_rank : exampleRandomizedHX.rank = 12 := by
  refine rank_eq_of_submatrix_mul_eq_one exampleRandomizedHX
    exampleRandomizedHXPivots exampleRandomizedHXInv ?_
  ext i k
  fin_cases i <;> fin_cases k <;> decide

/-- `exampleRandomizedHZ` has full row rank `12` over `ZMod 2`. -/
theorem exampleRandomizedHZ_rank : exampleRandomizedHZ.rank = 12 := by
  refine rank_eq_of_submatrix_mul_eq_one exampleRandomizedHZ
    exampleRandomizedHZPivots exampleRandomizedHZInv ?_
  ext i k
  fin_cases i <;> fin_cases k <;> decide

/-- `exampleRandomizedCSSCode` encodes `k = 32 - 12 - 12 = 8` logical qubits. -/
theorem exampleRandomizedCSSCode_logicalQubits :
    exampleRandomizedCSSCode.logicalQubits = 8 := by
  have h := CSSCode.logicalQubits_def exampleRandomizedCSSCode
  rw [Fintype.card_fin, exampleRandomizedCSSCode_checkX, exampleRandomizedCSSCode_checkZ,
    exampleRandomizedHX_rank, exampleRandomizedHZ_rank] at h
  omega

/-- The classical X-code `ker H_Z` of `exampleRandomizedCSSCode` has dimension `20`. -/
theorem exampleRandomizedCSSCode_finrank_codeX :
    Module.finrank (ZMod 2) exampleRandomizedCSSCode.codeX = 20 := by
  have h : Module.finrank (ZMod 2) exampleRandomizedCSSCode.codeX =
      Fintype.card (Fin 32) - exampleRandomizedCSSCode.checkZ.rank := by
    rw [CSSCode.codeX_def, Matrix.finrank_checkedBy]
  rw [Fintype.card_fin, exampleRandomizedCSSCode_checkZ, exampleRandomizedHZ_rank] at h
  omega

/-- The classical Z-code `ker H_X` of `exampleRandomizedCSSCode` has dimension `20`. -/
theorem exampleRandomizedCSSCode_finrank_codeZ :
    Module.finrank (ZMod 2) exampleRandomizedCSSCode.codeZ = 20 := by
  have h : Module.finrank (ZMod 2) exampleRandomizedCSSCode.codeZ =
      Fintype.card (Fin 32) - exampleRandomizedCSSCode.checkX.rank := by
    rw [CSSCode.codeZ_def, Matrix.finrank_checkedBy]
  rw [Fintype.card_fin, exampleRandomizedCSSCode_checkX, exampleRandomizedHX_rank] at h
  omega

/-- Minimum-weight X-type logical representative supported on `{4, 5, 11, 12}`. -/
def exampleRandomizedRepX : Fin 32 → ZMod 2 :=
  fun j ↦ if j = 4 ∨ j = 5 ∨ j = 11 ∨ j = 12 then 1 else 0

theorem exampleRandomizedRepX_support :
    (Finset.univ.filter fun j ↦ exampleRandomizedRepX j ≠ 0) = {4, 5, 11, 12} := by
  ext j
  fin_cases j <;> decide

theorem exampleRandomizedRepX_mem_codeX :
    exampleRandomizedRepX ∈ exampleRandomizedCSSCode.codeX := by
  rw [CSSCode.mem_codeX_iff, exampleRandomizedCSSCode_checkZ]
  ext i
  fin_cases i <;> decide

theorem exampleRandomizedRepX_notMem_stabX :
    exampleRandomizedRepX ∉ exampleRandomizedCSSCode.stabX := by
  intro hx
  rw [CSSCode.mem_stabX_iff, exampleRandomizedCSSCode_checkX] at hx
  rcases hx with ⟨a, ha⟩
  let uX : Fin 32 → ZMod 2 :=
    fun j ↦ if j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 ∨ j = 8 ∨ j = 9 ∨ j = 13 then 1 else 0
  have huX : exampleRandomizedHX *ᵥ uX = 0 := by
    ext i
    fin_cases i <;> decide
  have hdot : exampleRandomizedRepX ⬝ᵥ uX = 1 := by decide
  have hzero : exampleRandomizedRepX ⬝ᵥ uX = 0 := by
    rw [← ha, ← Matrix.dotProduct_mulVec, huX, dotProduct_zero]
  exact one_ne_zero (hdot.symm.trans hzero)

theorem hammingNorm_exampleRandomizedRepX : hammingNorm exampleRandomizedRepX = 4 := by
  have h : hammingNorm exampleRandomizedRepX =
      (Finset.univ.filter fun j ↦ exampleRandomizedRepX j ≠ 0).card := rfl
  rw [h, exampleRandomizedRepX_support]
  decide

/-- Minimum-weight Z-type logical representative supported on `{5, 20}`. -/
def exampleRandomizedRepZ : Fin 32 → ZMod 2 :=
  fun j ↦ if j = 5 ∨ j = 20 then 1 else 0

theorem exampleRandomizedRepZ_support :
    (Finset.univ.filter fun j ↦ exampleRandomizedRepZ j ≠ 0) = {5, 20} := by
  ext j
  fin_cases j <;> decide

theorem exampleRandomizedRepZ_mem_codeZ :
    exampleRandomizedRepZ ∈ exampleRandomizedCSSCode.codeZ := by
  rw [CSSCode.mem_codeZ_iff, exampleRandomizedCSSCode_checkX]
  ext i
  fin_cases i <;> decide

theorem exampleRandomizedRepZ_notMem_stabZ :
    exampleRandomizedRepZ ∉ exampleRandomizedCSSCode.stabZ := by
  intro hz
  rw [CSSCode.mem_stabZ_iff, exampleRandomizedCSSCode_checkZ] at hz
  rcases hz with ⟨a, ha⟩
  have hX : exampleRandomizedHZ *ᵥ exampleRandomizedRepX = 0 := by
    have h := (CSSCode.mem_codeX_iff exampleRandomizedCSSCode).mp exampleRandomizedRepX_mem_codeX
    rwa [exampleRandomizedCSSCode_checkZ] at h
  have hdot : exampleRandomizedRepZ ⬝ᵥ exampleRandomizedRepX = 1 := by decide
  have hzero : exampleRandomizedRepZ ⬝ᵥ exampleRandomizedRepX = 0 := by
    rw [← ha, ← Matrix.dotProduct_mulVec, hX, dotProduct_zero]
  exact one_ne_zero (hdot.symm.trans hzero)

theorem hammingNorm_exampleRandomizedRepZ : hammingNorm exampleRandomizedRepZ = 2 := by
  have h : hammingNorm exampleRandomizedRepZ =
      (Finset.univ.filter fun j ↦ exampleRandomizedRepZ j ≠ 0).card := rfl
  rw [h, exampleRandomizedRepZ_support]
  decide

private theorem even_hammingNorm_of_mulVec_eq_zero_of_odd_col
    {H : Matrix (Fin 12) (Fin 32) (ZMod 2)}
    (hcol : ∀ j : Fin 32, hammingNorm (H.col j) = 3)
    {x : Fin 32 → ZMod 2} (hx : H *ᵥ x = 0) : Even (hammingNorm x) := by
  have hvec : (1 : Fin 12 → ZMod 2) ᵥ* H = (1 : Fin 32 → ZMod 2) := by
    ext j
    rw [Matrix.vecMul_apply, dotProduct_comm, TauCeti.dotProduct_one_eq_hammingNorm, hcol j,
      Pi.one_apply]
    decide
  have hdot : (hammingNorm x : ZMod 2) = 0 := by
    calc (hammingNorm x : ZMod 2)
        = x ⬝ᵥ (1 : Fin 32 → ZMod 2) := (TauCeti.dotProduct_one_eq_hammingNorm x).symm
      _ = (1 : Fin 32 → ZMod 2) ⬝ᵥ x := dotProduct_comm _ _
      _ = ((1 : Fin 12 → ZMod 2) ᵥ* H) ⬝ᵥ x := by rw [hvec]
      _ = (1 : Fin 12 → ZMod 2) ⬝ᵥ (H *ᵥ x) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = 0 := by rw [hx, dotProduct_zero]
  exact ZMod.natCast_eq_zero_iff_even.mp hdot

private def exampleRandomizedHZColCodes : List ℕ :=
  [268, 1033, 560, 1168, 2144, 21, 259, 1154, 70, 704, 548, 49, 2116, 1792, 74, 1120,
   328, 1538, 2065, 1544, 2054, 400, 2180, 2060, 386, 552, 1072, 2305, 546, 385, 193, 2072]

private theorem exampleRandomizedHZColCodes_length :
    exampleRandomizedHZColCodes.length = 32 :=
  rfl

private theorem exampleRandomizedHZColCodes_nodup : exampleRandomizedHZColCodes.Nodup := by
  decide

private theorem exampleRandomizedHZColCodes_eq (j : Fin 32) :
    ∑ i : Fin 12, (exampleRandomizedHZ i j).val * 2 ^ i.1 =
      exampleRandomizedHZColCodes[j.1]'(Nat.lt_of_lt_of_eq j.isLt
        exampleRandomizedHZColCodes_length.symm) := by
  fin_cases j <;> decide

private theorem exampleRandomizedHZ_col_injective :
    Function.Injective exampleRandomizedHZ.col := by
  intro j₁ j₂ hcol
  have hsum : (∑ i : Fin 12, (exampleRandomizedHZ i j₁).val * 2 ^ i.1) =
      ∑ i : Fin 12, (exampleRandomizedHZ i j₂).val * 2 ^ i.1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : exampleRandomizedHZ i j₁ = exampleRandomizedHZ i j₂ := congrFun hcol i
    rw [hi]
  rw [exampleRandomizedHZColCodes_eq j₁, exampleRandomizedHZColCodes_eq j₂] at hsum
  exact Fin.ext (exampleRandomizedHZColCodes_nodup.getElem_inj_iff.mp hsum)

private theorem exampleRandomizedHZ_mulVec_ne_zero_of_hammingNorm_eq_two
    {x : Fin 32 → ZMod 2} (hwt : hammingNorm x = 2) :
    exampleRandomizedHZ *ᵥ x ≠ 0 := by
  intro hx
  rw [hammingNorm] at hwt
  rcases Finset.card_eq_two.mp hwt with ⟨j₁, j₂, hjne, hsupp⟩
  have hz2_one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := fun a ha ↦ by
    fin_cases a
    · exact absurd rfl ha
    · rfl
  have hmem1 : j₁ ∈ Finset.univ.filter fun j ↦ x j ≠ 0 := by
    rw [hsupp]
    exact Finset.mem_insert.mpr (Or.inl rfl)
  have hmem2 : j₂ ∈ Finset.univ.filter fun j ↦ x j ≠ 0 := by
    rw [hsupp]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
  have hj1 : x j₁ = 1 := hz2_one _ (Finset.mem_filter.mp hmem1).2
  have hj2 : x j₂ = 1 := hz2_one _ (Finset.mem_filter.mp hmem2).2
  have hother : ∀ j ∉ ({j₁, j₂} : Finset (Fin 32)), x j = 0 := fun j hj ↦ by
    have hnot : j ∉ Finset.univ.filter fun j ↦ x j ≠ 0 := by
      rw [hsupp]
      exact hj
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  have hcol : exampleRandomizedHZ.col j₁ = exampleRandomizedHZ.col j₂ := by
    ext i
    have hi := congrFun hx i
    rw [Matrix.mulVec_apply_eq_sum, Pi.zero_apply] at hi
    have hsub : (∑ j : Fin 32, exampleRandomizedHZ i j * x j) =
        ∑ j ∈ ({j₁, j₂} : Finset (Fin 32)), exampleRandomizedHZ i j * x j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      rw [hother j hj, mul_zero]
    rw [hsub, Finset.sum_pair hjne, hj1, hj2, mul_one, mul_one] at hi
    exact CharTwo.add_eq_zero.mp hi
  exact hjne (exampleRandomizedHZ_col_injective hcol)

/-- The X-distance of `exampleRandomizedCSSCode` is exactly `4`. -/
theorem exampleRandomizedCSSCode_distX : exampleRandomizedCSSCode.distX = 4 := by
  have hK : 0 < exampleRandomizedCSSCode.logicalQubits := by
    rw [exampleRandomizedCSSCode_logicalQubits]
    decide
  refine le_antisymm ?_ ?_
  · exact (exampleRandomizedCSSCode.distX_le
      exampleRandomizedRepX_mem_codeX exampleRandomizedRepX_notMem_stabX).trans_eq
      hammingNorm_exampleRandomizedRepX
  · refine exampleRandomizedCSSCode.le_distX hK fun x hx hxS ↦ ?_
    rw [CSSCode.mem_codeX_iff, exampleRandomizedCSSCode_checkZ] at hx
    have hcol : ∀ j : Fin 32, hammingNorm (exampleRandomizedHZ.col j) = 3 :=
      ((isBiregular_iff_hammingNorm exampleRandomizedHZ 3 8).mp
        isBiregular_exampleRandomizedHZ).1
    rcases even_hammingNorm_of_mulVec_eq_zero_of_odd_col hcol hx with ⟨k, hk⟩
    by_contra hlt
    push Not at hlt
    have h02 : hammingNorm x = 0 ∨ hammingNorm x = 2 := by omega
    rcases h02 with h0 | h2
    · have hx0 : x = 0 := hammingNorm_eq_zero.mp h0
      rw [hx0] at hxS
      exact hxS exampleRandomizedCSSCode.stabX.zero_mem
    · exact exampleRandomizedHZ_mulVec_ne_zero_of_hammingNorm_eq_two h2 hx

/-- The Z-distance of `exampleRandomizedCSSCode` is exactly `2`. -/
theorem exampleRandomizedCSSCode_distZ : exampleRandomizedCSSCode.distZ = 2 := by
  have hK : 0 < exampleRandomizedCSSCode.logicalQubits := by
    rw [exampleRandomizedCSSCode_logicalQubits]
    decide
  refine le_antisymm ?_ ?_
  · exact (exampleRandomizedCSSCode.distZ_le
      exampleRandomizedRepZ_mem_codeZ exampleRandomizedRepZ_notMem_stabZ).trans_eq
      hammingNorm_exampleRandomizedRepZ
  · refine exampleRandomizedCSSCode.le_distZ hK fun z hz hzS ↦ ?_
    rw [CSSCode.mem_codeZ_iff, exampleRandomizedCSSCode_checkX] at hz
    have hcol : ∀ j : Fin 32, hammingNorm (exampleRandomizedHX.col j) = 3 :=
      ((isBiregular_iff_hammingNorm exampleRandomizedHX 3 8).mp
        isBiregular_exampleRandomizedHX).1
    rcases even_hammingNorm_of_mulVec_eq_zero_of_odd_col hcol hz with ⟨k, hk⟩
    have hz0 : z ≠ 0 := fun h ↦ hzS (by rw [h]; exact exampleRandomizedCSSCode.stabZ.zero_mem)
    have hpos : 0 < hammingNorm z := hammingNorm_pos_iff.mpr hz0
    omega

/-- The final randomized `12 × 32` CSS pair defines a `[[32, 8, 2]]` CSS code. -/
theorem exampleRandomizedCSSCode_minDist : exampleRandomizedCSSCode.minDist = 2 := by
  have h := CSSCode.minDist_def exampleRandomizedCSSCode
  rw [exampleRandomizedCSSCode_distX, exampleRandomizedCSSCode_distZ] at h
  exact h.trans (by decide)

end RandomizedPair

end Papers.arxiv_2511_04634
