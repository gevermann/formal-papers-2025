module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Ma, Qifu Tyler Sun, Shaoteng Liu,
   and Liyang Zhou, "Generic Construction of Optimal-Access Binary MDS Array Codes with Smaller
   Sub-packetization", arXiv:2511.09251 (v1, 2025), https://arxiv.org/abs/2511.09251.
   Original paper copyright (c) 2025 Lan Ma, Qifu Tyler Sun, Shaoteng Liu, and Liyang Zhou,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.CharP.Defs
public import Papers.arxiv_2511_09251.Construction1Access
public import Papers.arxiv_2511_09251.Construction1MDS

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases

/-!
# Concrete Examples of `(5, 3, 8m)` Binary MDS Array Codes

This module formalizes Examples 1, 2, and 3 in Section III of Lan Ma, Qifu Tyler Sun, Shaoteng
Liu, and Liyang Zhou, *"Generic Construction of Optimal-Access Binary MDS Array Codes with Smaller
Sub-packetization"* (`arXiv:2511.09251v1`), proved under standard Lean axioms:

- **Example 1 (`\label{exam:1}`, lines 318–387)**: `example1BlockEntry`,
  `code1BlockEntry_eq_example1BlockEntry`, `code1ParityBlock_eq_example1`, and
  `example1_mds_and_optimalAccess`.
- **Example 2 (`\label{exam:2}`, lines 394–484)**: `example2BlockEntry`, `tangLambda`,
  `tangLambdaBar`, `tangLambda_rank`, `tangLambdaBar_rank`, `evenoddP`, `evenoddCirculant`,
  `evenoddQ`, `evenoddBaseBlock`, `houLambda`, `houLambdaBar`, and `example1_ne_example2`.
- **Example 3 (lines 622–658)**: `example3_code1ChunkIndices`, `example3_code1HelperFinset`,
  `example3_node2_row0_eq`, `example3_node2_row1_eq`, `example3_node2_row4_eq`,
  `example3_node2_row5_eq`, `example3_node2_coeffMatrix_rank`, and
  `example3_node2_chunkPair_unique`.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2511_09251

/-! ### 1. Example 1: Explicit `(5, 3, 8m)` Parity-Check Blocks -/

section Example1

/-- For `k = 3` and `r = s = 2`, the base-`2` block-index exponent equals `3`. -/
@[simp] theorem code1Exponent_example1 : code1Exponent 3 2 2 = 3 := by rfl

/-- For `k = 3` and `r = s = 2`, each node comprises `8` chunks of length `m`. -/
@[simp] theorem code1GridLen_example1 : code1GridLen 3 2 2 = 8 := by rfl

/-- For `k = 3` and `r = s = 2`, the sub-packetization equals `m * 8`. -/
@[simp] theorem code1Subpacket_example1 (m : ℕ) : code1Subpacket 3 2 2 m = m * 8 := by rfl

/-- Explicit `8 × 8` block parity-check entry `H_{i, j}(a, b)` for the `(5, 3, 8m)` array code
generated from a `(5, 3, m)` base parity-check matrix `A` and `m × m` coefficient matrices
`Ψ₁, Ψ₂, Ψ₃, Ψ₄` at `k = 3`, `r = s = 2`. -/
def example1BlockEntry {F : Type*} [Field F] (m : ℕ)
    (A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin 2) (j : Fin 5) (a b : Fin 8) : Matrix (Fin m) (Fin m) F :=
  if j = 0 then
    if (a, b) ∈ ([(0, 0), (2, 2), (4, 4), (6, 6)] : List (Fin 8 × Fin 8)) then A i 0
    else if (a, b) ∈ ([(0, 1), (2, 3), (4, 5), (6, 7)] : List (Fin 8 × Fin 8)) then A i 1 * Ψ₄
    else if (a, b) ∈ ([(1, 1), (3, 3), (5, 5), (7, 7)] : List (Fin 8 × Fin 8)) then A i 0 * Ψ₂
    else 0
  else if j = 1 then
    if (a, b) ∈ ([(0, 0), (2, 2), (4, 4), (6, 6)] : List (Fin 8 × Fin 8)) then A i 1 * Ψ₁
    else if (a, b) ∈ ([(1, 0), (3, 2), (5, 4), (7, 6)] : List (Fin 8 × Fin 8)) then A i 0 * Ψ₃
    else if (a, b) ∈ ([(1, 1), (3, 3), (5, 5), (7, 7)] : List (Fin 8 × Fin 8)) then A i 1
    else 0
  else if j = 2 then
    if (a, b) ∈ ([(0, 0), (1, 1), (4, 4), (5, 5)] : List (Fin 8 × Fin 8)) then A i 2
    else if (a, b) ∈ ([(0, 2), (1, 3), (4, 6), (5, 7)] : List (Fin 8 × Fin 8)) then A i 3 * Ψ₄
    else if (a, b) ∈ ([(2, 2), (3, 3), (6, 6), (7, 7)] : List (Fin 8 × Fin 8)) then A i 2 * Ψ₂
    else 0
  else if j = 3 then
    if (a, b) ∈ ([(0, 0), (1, 1), (4, 4), (5, 5)] : List (Fin 8 × Fin 8)) then A i 3 * Ψ₁
    else if (a, b) ∈ ([(2, 0), (3, 1), (6, 4), (7, 5)] : List (Fin 8 × Fin 8)) then A i 2 * Ψ₃
    else if (a, b) ∈ ([(2, 2), (3, 3), (6, 6), (7, 7)] : List (Fin 8 × Fin 8)) then A i 3
    else 0
  else
    if (a, b) ∈ ([(0, 0), (1, 1), (2, 2), (3, 3)] : List (Fin 8 × Fin 8)) then A i 4
    else if (a, b) ∈ ([(0, 4), (1, 5), (2, 6), (3, 7)] : List (Fin 8 × Fin 8)) then A i 0 * Ψ₄
    else if (a, b) ∈ ([(4, 4), (5, 5), (6, 6), (7, 7)] : List (Fin 8 × Fin 8)) then A i 4 * Ψ₂
    else 0

/-- Defining formula for `example1BlockEntry`. -/
theorem example1BlockEntry_def {F : Type*} [Field F] (m : ℕ)
    (A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin 2) (j : Fin 5) (a b : Fin 8) :
    example1BlockEntry m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b =
    if j = 0 then
      if (a, b) ∈ ([(0, 0), (2, 2), (4, 4), (6, 6)] : List (Fin 8 × Fin 8)) then A i 0
      else if (a, b) ∈ ([(0, 1), (2, 3), (4, 5), (6, 7)] : List (Fin 8 × Fin 8)) then A i 1 * Ψ₄
      else if (a, b) ∈ ([(1, 1), (3, 3), (5, 5), (7, 7)] : List (Fin 8 × Fin 8)) then A i 0 * Ψ₂
      else 0
    else if j = 1 then
      if (a, b) ∈ ([(0, 0), (2, 2), (4, 4), (6, 6)] : List (Fin 8 × Fin 8)) then A i 1 * Ψ₁
      else if (a, b) ∈ ([(1, 0), (3, 2), (5, 4), (7, 6)] : List (Fin 8 × Fin 8)) then A i 0 * Ψ₃
      else if (a, b) ∈ ([(1, 1), (3, 3), (5, 5), (7, 7)] : List (Fin 8 × Fin 8)) then A i 1
      else 0
    else if j = 2 then
      if (a, b) ∈ ([(0, 0), (1, 1), (4, 4), (5, 5)] : List (Fin 8 × Fin 8)) then A i 2
      else if (a, b) ∈ ([(0, 2), (1, 3), (4, 6), (5, 7)] : List (Fin 8 × Fin 8)) then A i 3 * Ψ₄
      else if (a, b) ∈ ([(2, 2), (3, 3), (6, 6), (7, 7)] : List (Fin 8 × Fin 8)) then A i 2 * Ψ₂
      else 0
    else if j = 3 then
      if (a, b) ∈ ([(0, 0), (1, 1), (4, 4), (5, 5)] : List (Fin 8 × Fin 8)) then A i 3 * Ψ₁
      else if (a, b) ∈ ([(2, 0), (3, 1), (6, 4), (7, 5)] : List (Fin 8 × Fin 8)) then A i 2 * Ψ₃
      else if (a, b) ∈ ([(2, 2), (3, 3), (6, 6), (7, 7)] : List (Fin 8 × Fin 8)) then A i 3
      else 0
    else
      if (a, b) ∈ ([(0, 0), (1, 1), (2, 2), (3, 3)] : List (Fin 8 × Fin 8)) then A i 4
      else if (a, b) ∈ ([(0, 4), (1, 5), (2, 6), (3, 7)] : List (Fin 8 × Fin 8)) then A i 0 * Ψ₄
      else if (a, b) ∈ ([(4, 4), (5, 5), (6, 6), (7, 7)] : List (Fin 8 × Fin 8)) then A i 4 * Ψ₂
      else 0 := by rfl

private lemma code1BlockEntry_3_3_2_2_eval {F : Type*} [Field F] (m : ℕ)
    (A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin 2) (j : Fin 5) (a b : Fin (code1GridLen 3 2 2)) :
    code1BlockEntry 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b =
      let v : ℕ := j.1 / 2
      let u : ℕ := j.1 % 2
      let av : ℕ := sDigit 2 a.1 v
      if b = a then
        if av < u then A i j * Ψ₁ else if av = u then A i j else A i j * Ψ₂
      else if av = u then
        let w : ℕ := sDigit 2 b.1 v
        if b.1 = replaceDigit 2 a.1 v w then
          if w < u then A i ⟨(j.1 - u + w) % 5, Nat.mod_lt _ (by decide)⟩ * Ψ₃
          else A i ⟨(j.1 - u + w) % 5, Nat.mod_lt _ (by decide)⟩ * Ψ₄
        else 0
      else 0 := by
  have hs : 1 ≤ 2 := by decide
  have hv : j.1 / 2 < code1Exponent 3 2 2 := div_lt_code1Exponent hs j.2
  rw [code1BlockEntry_def]
  dsimp only
  by_cases hba : b = a
  · rw [ite_eq_left hba, ite_eq_left hba, dite_eq_left j.2]
  · rw [ite_eq_right hba, ite_eq_right hba]
    by_cases hav : sDigit 2 a.1 (j.1 / 2) = j.1 % 2
    · rw [ite_eq_left hav, ite_eq_left hav, dite_eq_left hs, dite_eq_left hv]
      let bRep := finReplaceDigit a ⟨j.1 / 2, hv⟩ ⟨sDigit 2 b.1 (j.1 / 2), sDigit_lt hs⟩
      have hbRep : bRep.1 = replaceDigit 2 a.1 (j.1 / 2) (sDigit 2 b.1 (j.1 / 2)) :=
        finReplaceDigit_val a ⟨j.1 / 2, hv⟩ ⟨sDigit 2 b.1 (j.1 / 2), sDigit_lt hs⟩
      have hiff : (b = bRep) ↔ b.1 = replaceDigit 2 a.1 (j.1 / 2) (sDigit 2 b.1 (j.1 / 2)) :=
        ⟨fun h ↦ (congrArg Fin.val h).trans hbRep, fun h ↦ Fin.ext (h.trans hbRep.symm)⟩
      by_cases hrep : b.1 = replaceDigit 2 a.1 (j.1 / 2) (sDigit 2 b.1 (j.1 / 2))
      · rw [ite_eq_left (hiff.mpr hrep), ite_eq_left hrep]
        by_cases hwu : sDigit 2 b.1 (j.1 / 2) < j.1 % 2
        · have hcol : j.1 - j.1 % 2 + sDigit 2 b.1 (j.1 / 2) < 5 := by
            have := j.2; have := Nat.mod_le j.1 2; omega
          rw [ite_eq_left hwu, ite_eq_left hwu, dite_eq_left hcol]
          congr 2; exact Fin.ext (Nat.mod_eq_of_lt hcol).symm
        · rw [ite_eq_right hwu, ite_eq_right hwu, dite_eq_left (Nat.mod_lt _ (by decide))]
      · rw [ite_eq_right (mt hiff.mp hrep), ite_eq_right hrep]
    · rw [ite_eq_right hav, ite_eq_right hav]

/-- Specializing `code1BlockEntry` to `K = k = 3` and `r = s = 2` reproduces the explicit
`8 × 8` block matrices `example1BlockEntry` entry by entry. -/
theorem code1BlockEntry_eq_example1BlockEntry {F : Type*} [Field F] (m : ℕ)
    (A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin 2) (j : Fin 5) (a b : Fin 8) :
    code1BlockEntry 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b =
      example1BlockEntry m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b := by
  refine (code1BlockEntry_3_3_2_2_eval m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b).trans ?_
  rw [example1BlockEntry_def]
  fin_cases j <;> fin_cases a <;> fin_cases b <;> rfl

/-- Flattened `(8m) × (8m)` parity-check block identity for `K = k = 3` and `r = s = 2`. -/
theorem code1ParityBlock_eq_example1 {F : Type*} [Field F] (m : ℕ)
    (A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F) (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F)
    (i : Fin 2) (j : Fin 5) :
    code1ParityBlock 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j =
      flattenBlockMatrix (example1BlockEntry m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j) := by
  rw [code1ParityBlock_def]; congr 1; ext a b : 2
  exact code1BlockEntry_eq_example1BlockEntry m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b

/-- When `A` defines a `(5, 3, m)` MDS base array code and `Ψ₁, Ψ₂, Ψ₃, Ψ₄` and
`psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄` have full rank, the `(5, 3, 8m)` code `code1 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄`
is simultaneously MDS, optimal-access with `d = 4` helpers, and MSR. -/
theorem example1_mds_and_optimalAccess {F : Type*} [Field F] {m : ℕ}
    {A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) 3)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    (hΨ₁ : Ψ₁.rank = m) (hΨ₂ : Ψ₂.rank = m) (hΨ₃ : Ψ₃.rank = m) (hΨ₄ : Ψ₄.rank = m)
    (hΨpair : (psiPairMatrix Ψ₁ Ψ₂ Ψ₃ Ψ₄).rank = 2 * m) :
    TauCeti.IsMDSArrayCode (code1 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) 3 ∧
      HasOptimalAccessBandwidth (code1 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) 3 4 ∧
      TauCeti.IsMSRCode (code1 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) 3 4 := by
  have hmds : TauCeti.IsMDSArrayCode (code1 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) 3 :=
    code1_isMDSArrayCode (by decide) (le_refl 3) hA hΨ₁ hΨ₂ hΨpair
  have hopt : HasOptimalAccessBandwidth (code1 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) 3 4 :=
    code1_hasOptimalAccessBandwidth (by decide) (le_refl 2) (by decide) (le_refl 3) hA
      hΨ₁ hΨ₂ hΨ₃ hΨ₄ hΨpair
  exact ⟨hmds, hopt, hopt.isMSRCode_of_full_helpers hmds rfl⟩

end Example1

/-! ### 2. Example 2: Prior `(5, 3, 8m)` Transforms and Structural Non-Coincidence -/

section Example2

/-- Explicit `8 × 8` block parity-check entry `H_{i, j}(a, b)` for the prior `(5, 3, 8m)`
base-code transforms parameterized by `m × m` coefficient matrices `Λ` and `Λbar`. -/
def example2BlockEntry {F : Type*} [Field F] (m : ℕ)
    (A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F) (Λ Λbar : Matrix (Fin m) (Fin m) F)
    (i : Fin 2) (j : Fin 5) (a b : Fin 8) : Matrix (Fin m) (Fin m) F :=
  if j = 0 then
    if (a, b) ∈ ([(0, 0), (2, 2), (4, 4), (6, 6)] : List (Fin 8 × Fin 8)) then A i 0
    else if (a, b) ∈ ([(0, 1), (2, 3), (4, 5), (6, 7)] : List (Fin 8 × Fin 8)) then A i 1 * Λ
    else if (a, b) ∈ ([(0, 3), (4, 7)] : List (Fin 8 × Fin 8)) then A i 2 * Λ
    else if (a, b) ∈ ([(1, 1), (3, 3), (5, 5), (7, 7)] : List (Fin 8 × Fin 8)) then A i 0 * Λ
    else 0
  else if j = 1 then
    if (a, b) ∈ ([(0, 0), (2, 2), (4, 4), (6, 6)] : List (Fin 8 × Fin 8)) then A i 1 * Λ
    else if (a, b) ∈ ([(0, 2), (1, 3), (4, 6), (5, 7)] : List (Fin 8 × Fin 8)) then A i 2 * Λ
    else if (a, b) ∈ ([(1, 0), (3, 2), (5, 4), (7, 6)] : List (Fin 8 × Fin 8)) then A i 0 * Λbar
    else if (a, b) ∈ ([(1, 1), (3, 3), (5, 5), (7, 7)] : List (Fin 8 × Fin 8)) then A i 1
    else 0
  else if j = 2 then
    if (a, b) ∈ ([(0, 0), (1, 1), (4, 4), (5, 5)] : List (Fin 8 × Fin 8)) then A i 2 * Λ
    else if (a, b) ∈ ([(2, 0), (3, 1), (6, 4), (7, 5)] : List (Fin 8 × Fin 8)) then A i 1 * Λbar
    else if (a, b) ∈ ([(2, 2), (3, 3), (6, 6), (7, 7)] : List (Fin 8 × Fin 8)) then A i 2
    else 0
  else if j = 3 then
    if (a, b) ∈ ([(0, 0), (1, 1), (2, 2), (3, 3)] : List (Fin 8 × Fin 8)) then A i 3
    else if (a, b) ∈ ([(0, 4), (1, 5), (2, 6), (3, 7)] : List (Fin 8 × Fin 8)) then A i 4 * Λ
    else if (a, b) ∈ ([(4, 4), (5, 5), (6, 6), (7, 7)] : List (Fin 8 × Fin 8)) then A i 3 * Λ
    else 0
  else
    if (a, b) ∈ ([(0, 0), (1, 1), (2, 2), (3, 3)] : List (Fin 8 × Fin 8)) then A i 4 * Λ
    else if (a, b) ∈ ([(4, 0), (5, 1), (6, 2), (7, 3)] : List (Fin 8 × Fin 8)) then A i 3 * Λbar
    else if (a, b) ∈ ([(4, 4), (5, 5), (6, 6), (7, 7)] : List (Fin 8 × Fin 8)) then A i 4
    else 0

/-- Defining formula for `example2BlockEntry`. -/
theorem example2BlockEntry_def {F : Type*} [Field F] (m : ℕ)
    (A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F) (Λ Λbar : Matrix (Fin m) (Fin m) F)
    (i : Fin 2) (j : Fin 5) (a b : Fin 8) :
    example2BlockEntry m A Λ Λbar i j a b =
    if j = 0 then
      if (a, b) ∈ ([(0, 0), (2, 2), (4, 4), (6, 6)] : List (Fin 8 × Fin 8)) then A i 0
      else if (a, b) ∈ ([(0, 1), (2, 3), (4, 5), (6, 7)] : List (Fin 8 × Fin 8)) then A i 1 * Λ
      else if (a, b) ∈ ([(0, 3), (4, 7)] : List (Fin 8 × Fin 8)) then A i 2 * Λ
      else if (a, b) ∈ ([(1, 1), (3, 3), (5, 5), (7, 7)] : List (Fin 8 × Fin 8)) then A i 0 * Λ
      else 0
    else if j = 1 then
      if (a, b) ∈ ([(0, 0), (2, 2), (4, 4), (6, 6)] : List (Fin 8 × Fin 8)) then A i 1 * Λ
      else if (a, b) ∈ ([(0, 2), (1, 3), (4, 6), (5, 7)] : List (Fin 8 × Fin 8)) then A i 2 * Λ
      else if (a, b) ∈ ([(1, 0), (3, 2), (5, 4), (7, 6)] : List (Fin 8 × Fin 8)) then A i 0 * Λbar
      else if (a, b) ∈ ([(1, 1), (3, 3), (5, 5), (7, 7)] : List (Fin 8 × Fin 8)) then A i 1
      else 0
    else if j = 2 then
      if (a, b) ∈ ([(0, 0), (1, 1), (4, 4), (5, 5)] : List (Fin 8 × Fin 8)) then A i 2 * Λ
      else if (a, b) ∈ ([(2, 0), (3, 1), (6, 4), (7, 5)] : List (Fin 8 × Fin 8)) then A i 1 * Λbar
      else if (a, b) ∈ ([(2, 2), (3, 3), (6, 6), (7, 7)] : List (Fin 8 × Fin 8)) then A i 2
      else 0
    else if j = 3 then
      if (a, b) ∈ ([(0, 0), (1, 1), (2, 2), (3, 3)] : List (Fin 8 × Fin 8)) then A i 3
      else if (a, b) ∈ ([(0, 4), (1, 5), (2, 6), (3, 7)] : List (Fin 8 × Fin 8)) then A i 4 * Λ
      else if (a, b) ∈ ([(4, 4), (5, 5), (6, 6), (7, 7)] : List (Fin 8 × Fin 8)) then A i 3 * Λ
      else 0
    else
      if (a, b) ∈ ([(0, 0), (1, 1), (2, 2), (3, 3)] : List (Fin 8 × Fin 8)) then A i 4 * Λ
      else if (a, b) ∈ ([(4, 0), (5, 1), (6, 2), (7, 3)] : List (Fin 8 × Fin 8)) then A i 3 * Λbar
      else if (a, b) ∈ ([(4, 4), (5, 5), (6, 6), (7, 7)] : List (Fin 8 × Fin 8)) then A i 4
      else 0 := by rfl

private lemma add_self_eq_zero_of_charTwo {R : Type*} [NonAssocRing R] [CharP R 2] (x : R) :
    x + x = 0 := by
  have h2 : (2 : R) = 0 := by simpa using (CharP.cast_eq_zero R 2)
  calc
    x + x = ((1 : R) + 1) * x := by rw [add_mul, one_mul]
    _ = (2 : R) * x := by norm_num
    _ = 0 := by rw [h2, zero_mul]

private lemma one_add_one_matrix_eq_zero {F : Type*} [Ring F] [CharP F 2] (p : ℕ) :
    (1 : Matrix (Fin p) (Fin p) F) + 1 = 0 := by
  ext r c; by_cases hrc : r = c
  · subst hrc; simpa using add_self_eq_zero_of_charTwo (1 : F)
  · simp [Matrix.one_apply_ne hrc]

/-- Even-subpacketization (`m = p + p`) block coefficient matrix `Λ = [[I_p, I_p], [I_p, 0]]`
from the Li–Tang–Hollanti transform. -/
def tangLambda {F : Type*} [Ring F] (p : ℕ) : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) F :=
  Matrix.fromBlocks 1 1 1 0

/-- Defining formula for `tangLambda`. -/
theorem tangLambda_def {F : Type*} [Ring F] (p : ℕ) :
    tangLambda (F := F) p = Matrix.fromBlocks 1 1 1 0 := by rfl

/-- Companion even-subpacketization coefficient matrix `Λbar = I + Λ` from the Li–Tang–Hollanti
transform. -/
def tangLambdaBar {F : Type*} [Ring F] (p : ℕ) : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) F :=
  1 + tangLambda p

/-- Defining formula for `tangLambdaBar`. -/
theorem tangLambdaBar_def {F : Type*} [Ring F] (p : ℕ) :
    tangLambdaBar (F := F) p = 1 + tangLambda p := by rfl

private lemma tangLambdaBar_eq_fromBlocks {F : Type*} [Ring F] [CharP F 2] (p : ℕ) :
    tangLambdaBar (F := F) p = Matrix.fromBlocks 0 1 1 1 := by
  rw [tangLambdaBar_def, tangLambda_def, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add,
    one_add_one_matrix_eq_zero, zero_add, add_zero]

private lemma tangLambda_mul_tangLambdaBar {F : Type*} [Ring F] [CharP F 2] (p : ℕ) :
    tangLambda (F := F) p * tangLambdaBar (F := F) p = 1 := by
  rw [tangLambda_def, tangLambdaBar_eq_fromBlocks, Matrix.fromBlocks_multiply]
  simp [one_add_one_matrix_eq_zero, Matrix.fromBlocks_one]

private lemma tangLambdaBar_mul_tangLambda {F : Type*} [Ring F] [CharP F 2] (p : ℕ) :
    tangLambdaBar (F := F) p * tangLambda (F := F) p = 1 := by
  rw [tangLambdaBar_eq_fromBlocks, tangLambda_def, Matrix.fromBlocks_multiply]
  simp [one_add_one_matrix_eq_zero, Matrix.fromBlocks_one]

/-- Over a field of characteristic `2`, `tangLambda p` has full rank
`Fintype.card (Fin p ⊕ Fin p)`. -/
theorem tangLambda_rank {F : Type*} [Field F] [CharP F 2] (p : ℕ) :
    (tangLambda (F := F) p).rank = Fintype.card (Fin p ⊕ Fin p) := by
  refine rank_eq_of_mulVec_eq_zero (M := tangLambda (F := F) p) fun x hx ↦ ?_
  calc x = (tangLambdaBar (F := F) p * tangLambda (F := F) p) *ᵥ x := by
          rw [tangLambdaBar_mul_tangLambda, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

/-- Over a field of characteristic `2`, `tangLambdaBar p` has full rank
`Fintype.card (Fin p ⊕ Fin p)`. -/
theorem tangLambdaBar_rank {F : Type*} [Field F] [CharP F 2] (p : ℕ) :
    (tangLambdaBar (F := F) p).rank = Fintype.card (Fin p ⊕ Fin p) := by
  refine rank_eq_of_mulVec_eq_zero (M := tangLambdaBar (F := F) p) fun x hx ↦ ?_
  calc x = (tangLambda (F := F) p * tangLambdaBar (F := F) p) *ᵥ x := by
          rw [tangLambda_mul_tangLambdaBar, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

/-- The `m × (m + 1)` EVENODD projection-adjuster matrix `P = [I_m  1]`. -/
def evenoddP {F : Type*} [Zero F] [One F] (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) F :=
  Matrix.of fun r c ↦ if c.1 = r.1 ∨ c.1 = m then 1 else 0

/-- Defining formula for `evenoddP`. -/
theorem evenoddP_def {F : Type*} [Zero F] [One F] (m : ℕ) :
    evenoddP (F := F) m = Matrix.of fun r c ↦ if c.1 = r.1 ∨ c.1 = m then 1 else 0 := by rfl

/-- Entrywise evaluation of `evenoddP`. -/
@[simp, grind =] theorem evenoddP_apply {F : Type*} [Zero F] [One F] (m : ℕ)
    (r : Fin m) (c : Fin (m + 1)) :
    evenoddP (F := F) m r c = if c.1 = r.1 ∨ c.1 = m then 1 else 0 := by rfl

/-- The `(m + 1) × (m + 1)` EVENODD circulant shift matrix `C_{m+1} = [[0, I_m], [1, 0]]`. -/
def evenoddCirculant {F : Type*} [Zero F] [One F] (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F := Matrix.of fun r c ↦
  if r.1 < m then (if c.1 = r.1 + 1 then 1 else 0) else (if c.1 = 0 then 1 else 0)

/-- Defining formula for `evenoddCirculant`. -/
theorem evenoddCirculant_def {F : Type*} [Zero F] [One F] (m : ℕ) :
    evenoddCirculant (F := F) m = Matrix.of fun r c ↦
      if r.1 < m then (if c.1 = r.1 + 1 then 1 else 0) else (if c.1 = 0 then 1 else 0) := by rfl

/-- Entrywise evaluation of `evenoddCirculant`. -/
@[simp, grind =] theorem evenoddCirculant_apply {F : Type*} [Zero F] [One F] (m : ℕ)
    (r c : Fin (m + 1)) : evenoddCirculant (F := F) m r c =
      if r.1 < m then (if c.1 = r.1 + 1 then 1 else 0) else (if c.1 = 0 then 1 else 0) := by rfl

/-- The `(m + 1) × m` EVENODD embedding matrix `Q = [I_m  0]ᵀ`. -/
def evenoddQ {F : Type*} [Zero F] [One F] (m : ℕ) : Matrix (Fin (m + 1)) (Fin m) F :=
  Matrix.of fun r c ↦ if r.1 = c.1 then 1 else 0

/-- Defining formula for `evenoddQ`. -/
theorem evenoddQ_def {F : Type*} [Zero F] [One F] (m : ℕ) :
    evenoddQ (F := F) m = Matrix.of fun r c ↦ if r.1 = c.1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `evenoddQ`. -/
@[simp, grind =] theorem evenoddQ_apply {F : Type*} [Zero F] [One F] (m : ℕ)
    (r : Fin (m + 1)) (c : Fin m) :
    evenoddQ (F := F) m r c = if r.1 = c.1 then 1 else 0 := by rfl

/-- The `2 × 5` block parity-check matrix `A = [[I_m, I_m, I_m, I_m, 0],
[I_m, P C_{m+1}^m Q, P C_{m+1}^{m-1} Q, 0, I_m]]` of the `(5, 3, m)` EVENODD base code. -/
def evenoddBaseBlock {F : Type*} [Semiring F] (m : ℕ) :
    Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F := fun i j ↦
  if i = 0 then if j = 4 then 0 else 1
  else if j = 0 then 1
  else if j = 1 then evenoddP (F := F) m * evenoddCirculant (F := F) m ^ m * evenoddQ (F := F) m
  else if j = 2 then
    evenoddP (F := F) m * evenoddCirculant (F := F) m ^ (m - 1) * evenoddQ (F := F) m
  else if j = 3 then 0 else 1

/-- Defining formula for `evenoddBaseBlock`. -/
theorem evenoddBaseBlock_def {F : Type*} [Semiring F] (m : ℕ) (i : Fin 2) (j : Fin 5) :
    evenoddBaseBlock (F := F) m i j =
      if i = 0 then if j = 4 then 0 else 1
      else if j = 0 then 1
      else if j = 1 then
        evenoddP (F := F) m * evenoddCirculant (F := F) m ^ m * evenoddQ (F := F) m
      else if j = 2 then
        evenoddP (F := F) m * evenoddCirculant (F := F) m ^ (m - 1) * evenoddQ (F := F) m
      else if j = 3 then 0 else 1 := by rfl

/-- Primary `m × m` EVENODD transform coefficient matrix `Λ = P C_{m+1} Q`. -/
def houLambda {F : Type*} [Semiring F] (m : ℕ) : Matrix (Fin m) (Fin m) F :=
  evenoddP (F := F) m * evenoddCirculant (F := F) m * evenoddQ (F := F) m

/-- Defining formula for `houLambda`. -/
theorem houLambda_def {F : Type*} [Semiring F] (m : ℕ) : houLambda (F := F) m =
    evenoddP (F := F) m * evenoddCirculant (F := F) m * evenoddQ (F := F) m := by rfl

/-- Companion `m × m` EVENODD transform coefficient matrix `Λbar = P (I_{m+1} + C_{m+1}) Q`. -/
def houLambdaBar {F : Type*} [Semiring F] (m : ℕ) : Matrix (Fin m) (Fin m) F :=
  evenoddP (F := F) m * (1 + evenoddCirculant (F := F) m) * evenoddQ (F := F) m

/-- Defining formula for `houLambdaBar`. -/
theorem houLambdaBar_def {F : Type*} [Semiring F] (m : ℕ) : houLambdaBar (F := F) m =
    evenoddP (F := F) m * (1 + evenoddCirculant (F := F) m) * evenoddQ (F := F) m := by rfl

/-- Right-inverse identity `P Q = I_m` yielding `houLambdaBar m = 1 + houLambda m`. -/
theorem houLambdaBar_eq_one_add_houLambda {F : Type*} [Semiring F] (m : ℕ) :
    houLambdaBar (F := F) m = 1 + houLambda (F := F) m := by
  have hPQ : evenoddP (F := F) m * evenoddQ (F := F) m = 1 := by
    ext r c; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castAdd 1 c)]
    · have hne : c.1 ≠ m := ne_of_lt c.2
      simp [evenoddP_apply, evenoddQ_apply, hne, Matrix.one_apply, Fin.ext_iff, eq_comm]
    · intro k _ hk
      have hne : k.1 ≠ c.1 := fun h ↦ hk (Fin.ext h)
      simp [evenoddQ_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [houLambdaBar_def, houLambda_def, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hPQ]

private lemma matrix_mul_ne_zero_of_rank_eq {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m)
    {M₁ M₂ : Matrix (Fin m) (Fin m) F} (h₁ : M₁.rank = m) (h₂ : M₂.rank = m) :
    M₁ * M₂ ≠ 0 := by
  intro hzero
  have hmul : M₁ *ᵥ (M₂ *ᵥ Pi.single ⟨0, hm⟩ (1 : F)) = 0 := by
    rw [Matrix.mulVec_mulVec, hzero, Matrix.zero_mulVec]
  have h₂0 := mulVec_eq_zero_of_rank_eq (by simpa using h₁) hmul
  have he0 := mulVec_eq_zero_of_rank_eq (by simpa using h₂) h₂0
  have h10 : (1 : F) = 0 := by simpa using congrFun he0 ⟨0, hm⟩
  exact one_ne_zero h10

/-- At `(j, a, b) = (0, 0, 3)`, `code1BlockEntry` has block entry `0`. -/
@[simp] theorem code1BlockEntry_example1_0_0_3 {F : Type*} [Field F] (m : ℕ)
    (A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (i : Fin 2) :
    code1BlockEntry 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i 0 (0 : Fin 8) (3 : Fin 8) = 0 := by
  rw [code1BlockEntry_eq_example1BlockEntry, example1BlockEntry_def]; rfl

/-- At `(j, a, b) = (0, 0, 3)`, `example2BlockEntry` has block entry `A i 2 * Λ`. -/
@[simp] theorem example2BlockEntry_0_0_3 {F : Type*} [Field F] (m : ℕ)
    (A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F) (Λ Λbar : Matrix (Fin m) (Fin m) F)
    (i : Fin 2) : example2BlockEntry m A Λ Λbar i 0 0 3 = A i 2 * Λ := by
  rw [example2BlockEntry_def]; rfl

/-- At `(j, a, b) = (2, 0, 2)`, `code1BlockEntry` has block entry `A i 3 * Ψ₄`. -/
@[simp] theorem code1BlockEntry_example1_2_0_2 {F : Type*} [Field F] (m : ℕ)
    (A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F) (i : Fin 2) :
    code1BlockEntry 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i 2 (0 : Fin 8) (2 : Fin 8) = A i 3 * Ψ₄ := by
  rw [code1BlockEntry_eq_example1BlockEntry, example1BlockEntry_def]; rfl

/-- At `(j, a, b) = (2, 0, 2)`, `example2BlockEntry` has block entry `0`. -/
@[simp] theorem example2BlockEntry_2_0_2 {F : Type*} [Field F] (m : ℕ)
    (A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F) (Λ Λbar : Matrix (Fin m) (Fin m) F)
    (i : Fin 2) : example2BlockEntry m A Λ Λbar i 2 0 2 = 0 := by
  rw [example2BlockEntry_def]; rfl

/-- Architectural non-coincidence on parity-check row `i`: whenever `1 ≤ m` and either
`(A i 2, Λ)` or `(A i 3, Ψ₄)` have full rank `m`, the `(5, 3, 8m)` block parity-check row of
`code1BlockEntry` differs from `example2BlockEntry`. -/
theorem example1_ne_example2 {F : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m)
    (A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F)
    (Ψ₁ Ψ₂ Ψ₃ Ψ₄ Λ Λbar : Matrix (Fin m) (Fin m) F) (i : Fin 2)
    (h : ((A i 2).rank = m ∧ Λ.rank = m) ∨ ((A i 3).rank = m ∧ Ψ₄.rank = m)) :
    code1BlockEntry 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i ≠ example2BlockEntry m A Λ Λbar i := by
  intro heq
  rcases h with ⟨hA2, hΛ⟩ | ⟨hA3, hΨ₄⟩
  · have h03 := congrFun (congrFun (congrFun heq 0) (0 : Fin 8)) (3 : Fin 8)
    rw [code1BlockEntry_example1_0_0_3, example2BlockEntry_0_0_3] at h03
    exact matrix_mul_ne_zero_of_rank_eq hm hA2 hΛ h03.symm
  · have h22 := congrFun (congrFun (congrFun heq 2) (0 : Fin 8)) (2 : Fin 8)
    rw [code1BlockEntry_example1_2_0_2, example2BlockEntry_2_0_2] at h22
    exact matrix_mul_ne_zero_of_rank_eq hm hA3 hΨ₄ h22

end Example2

/-! ### 3. Example 3: Explicit Node-`2` Optimal-Access Recovery (lines 622–658) -/

section Example3

private lemma mem_example3_chunks (a : Fin 8) :
    sDigit 2 a.1 1 = 0 ↔ a ∈ ({0, 1, 4, 5} : Finset (Fin 8)) := by
  fin_cases a <;> decide

/-- Accessed chunk-index set `code1ChunkIndices 3 2 2 2 = {0, 1, 4, 5}` for repairing node `2`
(`v = 1`, `u = 0`) in the `(5, 3, 8m)` code. -/
theorem example3_code1ChunkIndices :
    code1ChunkIndices 3 2 2 2 = ({0, 1, 4, 5} : Finset (Fin 8)) := by
  refine Finset.ext fun a ↦ ?_
  rw [mem_code1ChunkIndices]
  exact mem_example3_chunks a

/-- Repairing node `2` accesses exactly `4` chunks from each helper node. -/
theorem example3_card_code1ChunkIndices : (code1ChunkIndices 3 2 2 2).card = 4 := by
  rw [example3_code1ChunkIndices]; decide

/-- Node `3` is the sole designated in-group helper when repairing node `2`. -/
theorem example3_code1GroupNodes_erase :
    (code1GroupNodes 3 2 2 2).erase 2 = ({3} : Finset (Fin 5)) := by
  ext p
  simp only [Finset.mem_erase, mem_code1GroupNodes, code1GroupNode_def, Finset.mem_singleton]
  fin_cases p <;> decide

/-- Out-of-group node set `{0, 1, 4}` for node `2`. -/
theorem example3_code1OtherNodes : code1OtherNodes 3 2 2 2 = ({0, 1, 4} : Finset (Fin 5)) := by
  ext p; simp only [mem_code1OtherNodes, mem_code1GroupNodes, code1GroupNode_def]
  fin_cases p <;> decide

/-- Full `4`-helper set `{0, 1, 3, 4}` used to repair failed node `2`. -/
theorem example3_code1HelperFinset :
    code1HelperFinset 3 2 2 2 {0, 1, 4} = ({0, 1, 3, 4} : Finset (Fin 5)) := by
  rw [code1HelperFinset_def, example3_code1GroupNodes_erase]; decide

/-- Repairing node `2` connects to `d = 4` helper nodes. -/
theorem example3_card_code1HelperFinset :
    (code1HelperFinset 3 2 2 2 {0, 1, 4}).card = 4 := by
  rw [example3_code1HelperFinset]; decide

/-- Across all `4` helper nodes `{0, 1, 3, 4}`, repairing node `2` reads `16 * m` symbols. -/
theorem example3_total_accessed_symbols (m : ℕ) :
    (code1HelperFinset 3 2 2 2 {0, 1, 4}).card *
        Nat.card (code1AccessedCoords 3 2 2 m 2) = 16 * m := by
  rw [example3_card_code1HelperFinset, card_code1AccessedCoords (by decide) 2,
    code1Exponent_example1]
  ring

private lemma vec_eq_of_add_eq_zero_charTwo {F : Type*} [Field F] [CharP F 2] {m : ℕ}
    {u v : Fin m → F} (h : u + v = 0) : u = v := by
  ext p
  have hp : u p + v p = 0 := congrFun h p
  calc u p = u p + (v p + v p) := by rw [add_self_eq_zero_of_charTwo, add_zero]
    _ = v p := by rw [← add_assoc, hp, zero_add]

private lemma example1_row_parity_eq {F : Type*} [Field F] {m : ℕ}
    {A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F} {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    {c : Fin 5 → Fin (m * 8) → F} (hc : c ∈ code1 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄)
    (i : Fin 2) (a : Fin 8) :
    (∑ j : Fin 5, ∑ b : Fin 8,
      example1BlockEntry m A Ψ₁ Ψ₂ Ψ₃ Ψ₄ i j a b *ᵥ chunk m 8 (c j) b) = 0 := by
  have hmem := (mem_code1_iff (K := 3) (k := 3) (r := 2) (s := 2) A Ψ₁ Ψ₂ Ψ₃ Ψ₄ c).mp hc i a
  refine Eq.trans ?_ hmem
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun (b : Fin 8) _ ↦ ?_
  rw [← code1BlockEntry_eq_example1BlockEntry]; rfl

/-- First block-row (`a = 0`) parity-check recovery equation in characteristic `2`, expressing
`{c_{2, 0}, c_{2, 2}}` via `{c_{0, 0}, c_{0, 1}, c_{1, 0}, c_{3, 0}, c_{4, 0}, c_{4, 4}}`. -/
theorem example3_node2_row0_eq {F : Type*} [Field F] [CharP F 2] {m : ℕ}
    {A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F} {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    {c : Fin 5 → Fin (m * 8) → F} (hc : c ∈ code1 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) (i : Fin 2) :
    A i 2 *ᵥ chunk m 8 (c 2) 0 + (A i 3 * Ψ₄) *ᵥ chunk m 8 (c 2) 2 =
      A i 0 *ᵥ chunk m 8 (c 0) 0 + (A i 1 * Ψ₄) *ᵥ chunk m 8 (c 0) 1 +
        (A i 1 * Ψ₁) *ᵥ chunk m 8 (c 1) 0 + (A i 3 * Ψ₁) *ᵥ chunk m 8 (c 3) 0 +
        A i 4 *ᵥ chunk m 8 (c 4) 0 + (A i 0 * Ψ₄) *ᵥ chunk m 8 (c 4) 4 := by
  refine vec_eq_of_add_eq_zero_charTwo ?_
  suffices h : A i 0 *ᵥ chunk m 8 (c 0) 0 + (A i 1 * Ψ₄) *ᵥ chunk m 8 (c 0) 1 +
      (A i 1 * Ψ₁) *ᵥ chunk m 8 (c 1) 0 + (A i 2 *ᵥ chunk m 8 (c 2) 0 +
        (A i 3 * Ψ₄) *ᵥ chunk m 8 (c 2) 2) + (A i 3 * Ψ₁) *ᵥ chunk m 8 (c 3) 0 +
      (A i 4 *ᵥ chunk m 8 (c 4) 0 + (A i 0 * Ψ₄) *ᵥ chunk m 8 (c 4) 4) = 0 by rw [← h]; abel
  simpa [Fin.sum_univ_five, Fin.sum_univ_eight, example1BlockEntry_def] using
    example1_row_parity_eq hc i 0

/-- Second block-row (`a = 1`) parity-check recovery equation in characteristic `2`, expressing
`{c_{2, 1}, c_{2, 3}}` via `{c_{0, 1}, c_{1, 0}, c_{1, 1}, c_{3, 1}, c_{4, 1}, c_{4, 5}}`. -/
theorem example3_node2_row1_eq {F : Type*} [Field F] [CharP F 2] {m : ℕ}
    {A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F} {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    {c : Fin 5 → Fin (m * 8) → F} (hc : c ∈ code1 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) (i : Fin 2) :
    A i 2 *ᵥ chunk m 8 (c 2) 1 + (A i 3 * Ψ₄) *ᵥ chunk m 8 (c 2) 3 =
      (A i 0 * Ψ₂) *ᵥ chunk m 8 (c 0) 1 + (A i 0 * Ψ₃) *ᵥ chunk m 8 (c 1) 0 +
        A i 1 *ᵥ chunk m 8 (c 1) 1 + (A i 3 * Ψ₁) *ᵥ chunk m 8 (c 3) 1 +
        A i 4 *ᵥ chunk m 8 (c 4) 1 + (A i 0 * Ψ₄) *ᵥ chunk m 8 (c 4) 5 := by
  refine vec_eq_of_add_eq_zero_charTwo ?_
  suffices h : (A i 0 * Ψ₂) *ᵥ chunk m 8 (c 0) 1 + ((A i 0 * Ψ₃) *ᵥ chunk m 8 (c 1) 0 +
      A i 1 *ᵥ chunk m 8 (c 1) 1) + (A i 2 *ᵥ chunk m 8 (c 2) 1 +
      (A i 3 * Ψ₄) *ᵥ chunk m 8 (c 2) 3) + (A i 3 * Ψ₁) *ᵥ chunk m 8 (c 3) 1 +
      (A i 4 *ᵥ chunk m 8 (c 4) 1 + (A i 0 * Ψ₄) *ᵥ chunk m 8 (c 4) 5) = 0 by rw [← h]; abel
  simpa [Fin.sum_univ_five, Fin.sum_univ_eight, example1BlockEntry_def] using
    example1_row_parity_eq hc i 1

/-- Fifth block-row (`a = 4`) parity-check recovery equation in characteristic `2`, expressing
`{c_{2, 4}, c_{2, 6}}` via `{c_{0, 4}, c_{0, 5}, c_{1, 4}, c_{3, 4}, c_{4, 4}}`. -/
theorem example3_node2_row4_eq {F : Type*} [Field F] [CharP F 2] {m : ℕ}
    {A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F} {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    {c : Fin 5 → Fin (m * 8) → F} (hc : c ∈ code1 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) (i : Fin 2) :
    A i 2 *ᵥ chunk m 8 (c 2) 4 + (A i 3 * Ψ₄) *ᵥ chunk m 8 (c 2) 6 =
      A i 0 *ᵥ chunk m 8 (c 0) 4 + (A i 1 * Ψ₄) *ᵥ chunk m 8 (c 0) 5 +
        (A i 1 * Ψ₁) *ᵥ chunk m 8 (c 1) 4 + (A i 3 * Ψ₁) *ᵥ chunk m 8 (c 3) 4 +
        (A i 4 * Ψ₂) *ᵥ chunk m 8 (c 4) 4 := by
  refine vec_eq_of_add_eq_zero_charTwo ?_
  suffices h : A i 0 *ᵥ chunk m 8 (c 0) 4 + (A i 1 * Ψ₄) *ᵥ chunk m 8 (c 0) 5 +
      (A i 1 * Ψ₁) *ᵥ chunk m 8 (c 1) 4 + (A i 2 *ᵥ chunk m 8 (c 2) 4 +
        (A i 3 * Ψ₄) *ᵥ chunk m 8 (c 2) 6) + (A i 3 * Ψ₁) *ᵥ chunk m 8 (c 3) 4 +
      (A i 4 * Ψ₂) *ᵥ chunk m 8 (c 4) 4 = 0 by rw [← h]; abel
  simpa [Fin.sum_univ_five, Fin.sum_univ_eight, example1BlockEntry_def] using
    example1_row_parity_eq hc i 4

/-- Sixth block-row (`a = 5`) parity-check recovery equation in characteristic `2`, expressing
`{c_{2, 5}, c_{2, 7}}` via `{c_{0, 5}, c_{1, 4}, c_{1, 5}, c_{3, 5}, c_{4, 5}}`. -/
theorem example3_node2_row5_eq {F : Type*} [Field F] [CharP F 2] {m : ℕ}
    {A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F} {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F}
    {c : Fin 5 → Fin (m * 8) → F} (hc : c ∈ code1 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) (i : Fin 2) :
    A i 2 *ᵥ chunk m 8 (c 2) 5 + (A i 3 * Ψ₄) *ᵥ chunk m 8 (c 2) 7 =
      (A i 0 * Ψ₂) *ᵥ chunk m 8 (c 0) 5 + (A i 0 * Ψ₃) *ᵥ chunk m 8 (c 1) 4 +
        A i 1 *ᵥ chunk m 8 (c 1) 5 + (A i 3 * Ψ₁) *ᵥ chunk m 8 (c 3) 5 +
        (A i 4 * Ψ₂) *ᵥ chunk m 8 (c 4) 5 := by
  refine vec_eq_of_add_eq_zero_charTwo ?_
  suffices h : (A i 0 * Ψ₂) *ᵥ chunk m 8 (c 0) 5 + ((A i 0 * Ψ₃) *ᵥ chunk m 8 (c 1) 4 +
      A i 1 *ᵥ chunk m 8 (c 1) 5) + (A i 2 *ᵥ chunk m 8 (c 2) 5 +
      (A i 3 * Ψ₄) *ᵥ chunk m 8 (c 2) 7) + (A i 3 * Ψ₁) *ᵥ chunk m 8 (c 3) 5 +
      (A i 4 * Ψ₂) *ᵥ chunk m 8 (c 4) 5 = 0 by rw [← h]; abel
  simpa [Fin.sum_univ_five, Fin.sum_univ_eight, example1BlockEntry_def] using
    example1_row_parity_eq hc i 5

private lemma node2_pair_eq_zero {F : Type*} [Field F] {m : ℕ}
    {A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) 3)
    {Ψ₄ : Matrix (Fin m) (Fin m) F} (hΨ₄ : Ψ₄.rank = m) {x y : Fin m → F}
    (hsys : ∀ i : Fin 2, A i 2 *ᵥ x + (A i 3 * Ψ₄) *ᵥ y = 0) :
    x = 0 ∧ y = 0 := by
  have hcol_inj : Function.Injective (![2, 3] : Fin 2 → Fin 5) := by decide
  have hbase : ∀ i : Fin 2, ∑ p : Fin 2, A i (![2, 3] p) *ᵥ (![x, Ψ₄ *ᵥ y] p) = 0 := by
    intro i; rw [Fin.sum_univ_two]
    change A i 2 *ᵥ x + A i 3 *ᵥ (Ψ₄ *ᵥ y) = 0
    rw [Matrix.mulVec_mulVec]; exact hsys i
  have hzero := baseCode_eq_zero_of_indexed_sum_mulVec_eq_zero hA hcol_inj hbase
  exact ⟨hzero 0, mulVec_eq_zero_of_rank_eq (by simpa using hΨ₄) (hzero 1)⟩

private lemma node2_pair_eq_of_lhs_eq {F : Type*} [Field F] {m : ℕ}
    {A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) 3)
    {Ψ₄ : Matrix (Fin m) (Fin m) F} (hΨ₄ : Ψ₄.rank = m) {x₁ y₁ x₂ y₂ : Fin m → F}
    (hsys : ∀ i : Fin 2, A i 2 *ᵥ x₁ + (A i 3 * Ψ₄) *ᵥ y₁ =
      A i 2 *ᵥ x₂ + (A i 3 * Ψ₄) *ᵥ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hdiff : ∀ i : Fin 2, A i 2 *ᵥ (x₁ - x₂) + (A i 3 * Ψ₄) *ᵥ (y₁ - y₂) = 0 := by
    intro i; rw [Matrix.mulVec_sub, Matrix.mulVec_sub, ← sub_eq_zero.mpr (hsys i)]; abel
  obtain ⟨hx, hy⟩ := node2_pair_eq_zero hA hΨ₄ hdiff
  exact ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy⟩

/-- When `A` defines a `(5, 3, m)` MDS base code and `Ψ₄` has rank `m`, the `2m × 2m` node-`2`
recovery block matrix `[[A_{0, 2}, A_{0, 3} Ψ₄], [A_{1, 2}, A_{1, 3} Ψ₄]]` has full rank
`2 * m`. -/
theorem example3_node2_coeffMatrix_rank {F : Type*} [Field F] {m : ℕ}
    {A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) 3)
    {Ψ₄ : Matrix (Fin m) (Fin m) F} (hΨ₄ : Ψ₄.rank = m) :
    (Matrix.fromBlocks (A 0 2) (A 0 3 * Ψ₄) (A 1 2) (A 1 3 * Ψ₄)).rank = 2 * m := by
  have hcard : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by simp [two_mul]
  rw [← hcard]
  refine rank_eq_of_mulVec_eq_zero
      (M := Matrix.fromBlocks (A 0 2) (A 0 3 * Ψ₄) (A 1 2) (A 1 3 * Ψ₄)) fun z hz ↦ ?_
  let x : Fin m → F := fun p ↦ z (Sum.inl p)
  let y : Fin m → F := fun p ↦ z (Sum.inr p)
  have hzx : z = Sum.elim x y := by ext s; rcases s with p | p <;> rfl
  rw [hzx, Matrix.fromBlocks_mulVec] at hz
  have hsys : ∀ i : Fin 2, A i 2 *ᵥ x + (A i 3 * Ψ₄) *ᵥ y = 0 := fun i ↦ by
    fin_cases i
    · ext p; exact congrFun hz (Sum.inl p)
    · ext p; exact congrFun hz (Sum.inr p)
  obtain ⟨hx0, hy0⟩ := node2_pair_eq_zero hA hΨ₄ hsys
  ext s; rcases s with p | p
  · exact congrFun hx0 p
  · exact congrFun hy0 p

/-- When `A` defines a `(5, 3, m)` MDS base code and `Ψ₄` has rank `m`, the four parity-check
equations on rows `a ∈ {0, 1, 4, 5}` uniquely determine every chunk pair
`(chunk m 8 (c 2) a, chunk m 8 (c 2) (a + 2))` — and hence the entire failed column `c 2` — from
the `16` helper chunks indexed by `code1HelperFinset 3 2 2 2 {0, 1, 4} = {0, 1, 3, 4}` and
`code1ChunkIndices 3 2 2 2 = {0, 1, 4, 5}`. -/
theorem example3_node2_chunkPair_unique {F : Type*} [Field F] [CharP F 2] {m : ℕ}
    {A : Fin 2 → Fin 5 → Matrix (Fin m) (Fin m) F}
    (hA : TauCeti.IsMDSArrayCode (TauCeti.arrayCheckedBy (blockMatrix A)) 3)
    {Ψ₁ Ψ₂ Ψ₃ Ψ₄ : Matrix (Fin m) (Fin m) F} (hΨ₄ : Ψ₄.rank = m)
    {c₁ c₂ : Fin 5 → Fin (m * 8) → F}
    (hc₁ : c₁ ∈ code1 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄) (hc₂ : c₂ ∈ code1 3 3 2 2 m A Ψ₁ Ψ₂ Ψ₃ Ψ₄)
    (hhelp : ∀ j ∈ code1HelperFinset 3 2 2 2 {0, 1, 4},
      ∀ b ∈ code1ChunkIndices 3 2 2 2, chunk m 8 (c₁ j) b = chunk m 8 (c₂ j) b) :
    (∀ a ∈ ({0, 1, 4, 5} : Finset (Fin 8)),
      chunk m 8 (c₁ 2) a = chunk m 8 (c₂ 2) a ∧
        chunk m 8 (c₁ 2) (a + 2) = chunk m 8 (c₂ 2) (a + 2)) ∧
      c₁ 2 = c₂ 2 := by
  have hh : ∀ j ∈ ({0, 1, 3, 4} : Finset (Fin 5)),
      ∀ b ∈ ({0, 1, 4, 5} : Finset (Fin 8)), chunk m 8 (c₁ j) b = chunk m 8 (c₂ j) b :=
    fun j hj b hb ↦ hhelp j (by rwa [example3_code1HelperFinset]) b
      (by rwa [example3_code1ChunkIndices])
  have hpairs : ∀ a ∈ ({0, 1, 4, 5} : Finset (Fin 8)),
      chunk m 8 (c₁ 2) a = chunk m 8 (c₂ 2) a ∧
        chunk m 8 (c₁ 2) (a + 2) = chunk m 8 (c₂ 2) (a + 2) := by
    intro a ha
    rcases (by simpa using ha : a = 0 ∨ a = 1 ∨ a = 4 ∨ a = 5) with rfl | rfl | rfl | rfl
    · change chunk m 8 (c₁ 2) 0 = chunk m 8 (c₂ 2) 0 ∧ chunk m 8 (c₁ 2) 2 = chunk m 8 (c₂ 2) 2
      refine node2_pair_eq_of_lhs_eq hA hΨ₄ fun i ↦ ?_
      rw [example3_node2_row0_eq hc₁ i, example3_node2_row0_eq hc₂ i,
        hh 0 (by decide) 0 (by decide), hh 0 (by decide) 1 (by decide),
        hh 1 (by decide) 0 (by decide), hh 3 (by decide) 0 (by decide),
        hh 4 (by decide) 0 (by decide), hh 4 (by decide) 4 (by decide)]
    · change chunk m 8 (c₁ 2) 1 = chunk m 8 (c₂ 2) 1 ∧ chunk m 8 (c₁ 2) 3 = chunk m 8 (c₂ 2) 3
      refine node2_pair_eq_of_lhs_eq hA hΨ₄ fun i ↦ ?_
      rw [example3_node2_row1_eq hc₁ i, example3_node2_row1_eq hc₂ i,
        hh 0 (by decide) 1 (by decide), hh 1 (by decide) 0 (by decide),
        hh 1 (by decide) 1 (by decide), hh 3 (by decide) 1 (by decide),
        hh 4 (by decide) 1 (by decide), hh 4 (by decide) 5 (by decide)]
    · change chunk m 8 (c₁ 2) 4 = chunk m 8 (c₂ 2) 4 ∧ chunk m 8 (c₁ 2) 6 = chunk m 8 (c₂ 2) 6
      refine node2_pair_eq_of_lhs_eq hA hΨ₄ fun i ↦ ?_
      rw [example3_node2_row4_eq hc₁ i, example3_node2_row4_eq hc₂ i,
        hh 0 (by decide) 4 (by decide), hh 0 (by decide) 5 (by decide),
        hh 1 (by decide) 4 (by decide), hh 3 (by decide) 4 (by decide),
        hh 4 (by decide) 4 (by decide)]
    · change chunk m 8 (c₁ 2) 5 = chunk m 8 (c₂ 2) 5 ∧ chunk m 8 (c₁ 2) 7 = chunk m 8 (c₂ 2) 7
      refine node2_pair_eq_of_lhs_eq hA hΨ₄ fun i ↦ ?_
      rw [example3_node2_row5_eq hc₁ i, example3_node2_row5_eq hc₂ i,
        hh 0 (by decide) 5 (by decide), hh 1 (by decide) 4 (by decide),
        hh 1 (by decide) 5 (by decide), hh 3 (by decide) 5 (by decide),
        hh 4 (by decide) 5 (by decide)]
  refine ⟨hpairs, chunk_inj m 8 ?_⟩
  ext b p
  obtain ⟨a, ha, hb⟩ : ∃ a ∈ ({0, 1, 4, 5} : Finset (Fin 8)), b = a ∨ b = a + 2 := by
    fin_cases b <;> decide
  rcases hb with hb | hb
  · rw [hb]; exact congrFun (hpairs a ha).1 p
  · rw [hb]; exact congrFun (hpairs a ha).2 p

end Example3

end Papers.arxiv_2511_09251
