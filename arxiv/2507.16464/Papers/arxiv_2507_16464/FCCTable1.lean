module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Vizvari, Gergely Kovacs, Benedek Nagy,
   Necet Deniz Turgay, "Hilbert basis in the face-centered cubic grid -- mathematical proofs",
   arXiv:2507.16464 (v1), https://arxiv.org/abs/2507.16464v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16464.FCCGrid
public import Papers.arxiv_2507_16464.HilbertBasisGeneral

import Mathlib.Tactic.FinCases

/-!
# Table 1 Minimal Hilbert Basis Elements of the FCC Step Space and Exactness

In Lean with standard axioms, defines the eleven Table 1 representative vectors, their
octahedral `CubeSymm` orbits `fccType1Set` through `fccType11Set`, the subset `fccType179Set`
of `{0, 1}` types (`1`–`7` and `9`), and the full 151-element set `fccTable1Set`. Proves every
Table 1 element belongs to the minimal Hilbert basis `fccMinimalHilbertBasis` (exactness) and
proves pairwise disjointness of the eleven type orbits via their `(unitStepSum, diagStepSum)`
signatures.

## Main declarations

* `Papers.arxiv_2507_16464.fccType1Example` through
  `Papers.arxiv_2507_16464.fccType11Example`,
  `Papers.arxiv_2507_16464.fccType11TwinExample`,
  `Papers.arxiv_2507_16464.fccTypeExample`
* `Papers.arxiv_2507_16464.fccType1Set` through `Papers.arxiv_2507_16464.fccType11Set`,
  `Papers.arxiv_2507_16464.fccTypeSet`,
  `Papers.arxiv_2507_16464.fccType179Set`,
  `Papers.arxiv_2507_16464.fccTable1Set`
* `Papers.arxiv_2507_16464.fccTypeExample_mem_fccMinimalHilbertBasis`,
  `Papers.arxiv_2507_16464.fccTypeSet_subset_fccMinimalHilbertBasis`,
  `Papers.arxiv_2507_16464.fccType179Set_subset_fccMinimalHilbertBasis`,
  `Papers.arxiv_2507_16464.fccTable1Set_subset_fccMinimalHilbertBasis`
* `Papers.arxiv_2507_16464.pairwise_disjoint_fccTypeSet`

## Source correspondence

* Section 5 intro, Table 1 (, lines 348–380): explicit representative vectors
  `fccType1Example`–`fccType11Example` and their symmetry types `fccType1Set`–`fccType11Set`.
* Section 5.2 (lines 618–620, 679, 759): exactness `fccTable1Set ⊆ fccMinimalHilbertBasis`,
  Type 1–7 and 9 binary set `fccType179Set`, and the Type 11 twin vector `fccType11TwinExample`.

## Formalization Notes

None for Table 1 or exactness.
-/

public section

namespace Papers.arxiv_2507_16464

/-! ### Table 1 Representative Vectors -/

/-- Type 1 representative `a_1 + a_4 = 0`. -/
@[expose] def fccType1Example : Fin 18 → ℤ :=
  ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Type 2 representative `d_1 + d_4 = 0`. -/
@[expose] def fccType2Example : Fin 18 → ℤ :=
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Type 3 representative `a_1 + d_3 + d_4 = 0`. -/
@[expose] def fccType3Example : Fin 18 → ℤ :=
  ![1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Type 4 representative `d_1 + d_7 + d_{12} = 0`. -/
@[expose] def fccType4Example : Fin 18 → ℤ :=
  ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]

/-- Type 5 representative `a_1 + d_4 + d_8 + d_9 = 0`. -/
@[expose] def fccType5Example : Fin 18 → ℤ :=
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0]

/-- Type 6 representative `d_1 + d_2 + d_7 + d_8 = 0`. -/
@[expose] def fccType6Example : Fin 18 → ℤ :=
  ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]

/-- Type 7 representative `a_4 + a_5 + d_1 + d_5 + d_{10} = 0`. -/
@[expose] def fccType7Example : Fin 18 → ℤ :=
  ![0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]

/-- Type 8 representative `a_4 + a_5 + 2d_1 = 0`. -/
@[expose] def fccType8Example : Fin 18 → ℤ :=
  ![0, 0, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Type 9 representative `a_1 + a_2 + a_3 + d_4 + d_8 + d_{12} = 0`. -/
@[expose] def fccType9Example : Fin 18 → ℤ :=
  ![1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]

/-- Type 10 representative `a_1 + 2d_3 + d_{11} + d_{12} = 0`. -/
@[expose] def fccType10Example : Fin 18 → ℤ :=
  ![1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1]

/-- Type 11 representative `a_1 + a_2 + 2d_7 + 2d_{12} = 0`. -/
@[expose] def fccType11Example : Fin 18 → ℤ :=
  ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2]

/-- Type 11 twin vector `a_1 + a_2 + 2d_8 + 2d_{11} = 0`. -/
@[expose] def fccType11TwinExample : Fin 18 → ℤ :=
  ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0]

/-- Indexed family of the eleven Table 1 representatives (`0 ↦ Type 1`, …, `10 ↦ Type 11`). -/
@[expose] def fccTypeExample : Fin 11 → (Fin 18 → ℤ)
  | ⟨0, _⟩ => fccType1Example
  | ⟨1, _⟩ => fccType2Example
  | ⟨2, _⟩ => fccType3Example
  | ⟨3, _⟩ => fccType4Example
  | ⟨4, _⟩ => fccType5Example
  | ⟨5, _⟩ => fccType6Example
  | ⟨6, _⟩ => fccType7Example
  | ⟨7, _⟩ => fccType8Example
  | ⟨8, _⟩ => fccType9Example
  | ⟨9, _⟩ => fccType10Example
  | ⟨10, _⟩ => fccType11Example

lemma fccType1Example_def :
    fccType1Example = ![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

lemma fccType2Example_def :
    fccType2Example = ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

lemma fccType3Example_def :
    fccType3Example = ![1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

lemma fccType4Example_def :
    fccType4Example = ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1] := rfl

lemma fccType5Example_def :
    fccType5Example = ![1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0] := rfl

lemma fccType6Example_def :
    fccType6Example = ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0] := rfl

lemma fccType7Example_def :
    fccType7Example = ![0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0] := rfl

lemma fccType8Example_def :
    fccType8Example = ![0, 0, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

lemma fccType9Example_def :
    fccType9Example = ![1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1] := rfl

lemma fccType10Example_def :
    fccType10Example = ![1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1] := rfl

lemma fccType11Example_def :
    fccType11Example = ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2] := rfl

lemma fccType11TwinExample_def :
    fccType11TwinExample = ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0] := rfl

lemma fccType11TwinExample_eq_actStepSpace :
    fccType11TwinExample =
      ({ perm := 1, sign := ![false, false, true] } : CubeSymm).actStepSpace
        fccType11Example := by
  decide

/-- Every Table 1 representative vector is nonzero. -/
theorem fccTypeExample_ne_zero (k : Fin 11) : fccTypeExample k ≠ 0 := by
  fin_cases k <;> decide

/-- Every Table 1 representative vector belongs to `fccStepSpace`. -/
theorem fccTypeExample_mem_fccStepSpace (k : Fin 11) : fccTypeExample k ∈ fccStepSpace := by
  rw [mem_fccStepSpace_iff]
  fin_cases k <;> refine ⟨by decide, funext fun c ↦ ?_⟩ <;> fin_cases c <;> decide

/-- Table 1 unit-step counts `(# of a's)` for Types 1–11. -/
def fccTypeUnitCount : Fin 11 → ℤ := ![2, 0, 1, 0, 1, 0, 2, 2, 3, 1, 2]

/-- Table 1 diagonal-step counts `(# of d's)` for Types 1–11. -/
def fccTypeDiagCount : Fin 11 → ℤ := ![0, 2, 2, 3, 3, 4, 3, 2, 3, 4, 4]

lemma fccTypeUnitCount_def :
    fccTypeUnitCount = ![2, 0, 1, 0, 1, 0, 2, 2, 3, 1, 2] := by rfl

lemma fccTypeDiagCount_def :
    fccTypeDiagCount = ![0, 2, 2, 3, 3, 4, 3, 2, 3, 4, 4] := by rfl

/-- Each Table 1 representative satisfies its Table 1 `unitStepSum`. -/
theorem unitStepSum_fccTypeExample (k : Fin 11) :
    unitStepSum (fccTypeExample k) = fccTypeUnitCount k := by
  fin_cases k <;> decide

/-- Each Table 1 representative satisfies its Table 1 `diagStepSum`. -/
theorem diagStepSum_fccTypeExample (k : Fin 11) :
    diagStepSum (fccTypeExample k) = fccTypeDiagCount k := by
  fin_cases k <;> decide

/-- The `(unitStepSum, diagStepSum)` pairs uniquely distinguish the eleven Table 1 types. -/
theorem fccTypeCount_pair_injective :
    Function.Injective (fun k : Fin 11 ↦ (fccTypeUnitCount k, fccTypeDiagCount k)) := by
  intro k₁ k₂ h
  fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact absurd h (by decide)

/-- Every Table 1 representative in Types 1–7 and 9 is coordinatewise `≤ 1`. -/
theorem fccTypeExample_le_onesVec {k : Fin 11} (hk : k ≠ 7 ∧ k ≠ 9 ∧ k ≠ 10) :
    fccTypeExample k ≤ onesVec 18 := by
  intro j
  fin_cases k
  all_goals first
    | exact absurd rfl hk.1
    | exact absurd rfl hk.2.1
    | exact absurd rfl hk.2.2
    | (fin_cases j <;> decide)

/-! ### Indecomposability of Representatives (`exactness` of Table 1) -/

private lemma mem_hb_of_step_equations {ex : Fin 18 → ℤ}
    (hne : ex ≠ 0) (hex : ex ∈ fccStepSpace)
    (hkill : ∀ u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 : ℤ,
      0 ≤ u0 ∧ u0 ≤ ex 0 → 0 ≤ u1 ∧ u1 ≤ ex 1 → 0 ≤ u2 ∧ u2 ≤ ex 2 →
      0 ≤ u3 ∧ u3 ≤ ex 3 → 0 ≤ u4 ∧ u4 ≤ ex 4 → 0 ≤ u5 ∧ u5 ≤ ex 5 →
      0 ≤ u6 ∧ u6 ≤ ex 6 → 0 ≤ u7 ∧ u7 ≤ ex 7 → 0 ≤ u8 ∧ u8 ≤ ex 8 →
      0 ≤ u9 ∧ u9 ≤ ex 9 → 0 ≤ u10 ∧ u10 ≤ ex 10 → 0 ≤ u11 ∧ u11 ≤ ex 11 →
      0 ≤ u12 ∧ u12 ≤ ex 12 → 0 ≤ u13 ∧ u13 ≤ ex 13 → 0 ≤ u14 ∧ u14 ≤ ex 14 →
      0 ≤ u15 ∧ u15 ≤ ex 15 → 0 ≤ u16 ∧ u16 ≤ ex 16 → 0 ≤ u17 ∧ u17 ≤ ex 17 →
      2 * u0 - 2 * u3 + u6 + u7 - u8 - u9 + u10 + u11 - u12 - u13 = 0 →
      2 * u1 - 2 * u4 + u6 - u7 + u8 - u9 + u14 + u15 - u16 - u17 = 0 →
      2 * u2 - 2 * u5 + u10 - u11 + u12 - u13 + u14 - u15 + u16 - u17 = 0 →
      (u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 0 ∧ u4 = 0 ∧ u5 = 0 ∧
        u6 = 0 ∧ u7 = 0 ∧ u8 = 0 ∧ u9 = 0 ∧ u10 = 0 ∧ u11 = 0 ∧
        u12 = 0 ∧ u13 = 0 ∧ u14 = 0 ∧ u15 = 0 ∧ u16 = 0 ∧ u17 = 0) ∨
      (u0 = ex 0 ∧ u1 = ex 1 ∧ u2 = ex 2 ∧ u3 = ex 3 ∧ u4 = ex 4 ∧ u5 = ex 5 ∧
        u6 = ex 6 ∧ u7 = ex 7 ∧ u8 = ex 8 ∧ u9 = ex 9 ∧ u10 = ex 10 ∧ u11 = ex 11 ∧
        u12 = ex 12 ∧ u13 = ex 13 ∧ u14 = ex 14 ∧ u15 = ex 15 ∧ u16 = ex 16 ∧
        u17 = ex 17)) :
    ex ∈ fccMinimalHilbertBasis := by
  rw [mem_fccMinimalHilbertBasis_iff_minimal]
  refine ⟨hne, hex, fun u hu hu0 hle ↦ ?_⟩
  have hb : ∀ j : Fin 18, 0 ≤ u j ∧ u j ≤ ex j := fun j ↦ ⟨hu.1 j, hle j⟩
  have hz0 := congrFun hu.2 0
  have hz1 := congrFun hu.2 1
  have hz2 := congrFun hu.2 2
  rw [fccMatrix_mulVec_zero] at hz0
  rw [fccMatrix_mulVec_one] at hz1
  rw [fccMatrix_mulVec_two] at hz2
  have hres := hkill (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8)
    (u 9) (u 10) (u 11) (u 12) (u 13) (u 14) (u 15) (u 16) (u 17)
    (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5) (hb 6) (hb 7) (hb 8)
    (hb 9) (hb 10) (hb 11) (hb 12) (hb 13) (hb 14) (hb 15) (hb 16) (hb 17) hz0 hz1 hz2
  rcases hres with
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ |
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  · exfalso; apply hu0; ext j; fin_cases j <;> assumption
  · ext j; fin_cases j <;> assumption

/-- Type 1 representative belongs to `fccMinimalHilbertBasis`. -/
theorem fccType1Example_mem_fccMinimalHilbertBasis :
    fccType1Example ∈ fccMinimalHilbertBasis := by
  refine mem_hb_of_step_equations (fccTypeExample_ne_zero 0)
    (fccTypeExample_mem_fccStepSpace 0) fun u0 _ _ u3 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 he0 he1 he2 ↦ ?_
  dsimp [fccType1Example] at *
  rcases (by omega : u0 = 0 ∨ u0 = 1) with rfl | rfl
  · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Type 2 representative belongs to `fccMinimalHilbertBasis`. -/
theorem fccType2Example_mem_fccMinimalHilbertBasis :
    fccType2Example ∈ fccMinimalHilbertBasis := by
  refine mem_hb_of_step_equations (fccTypeExample_ne_zero 1)
    (fccTypeExample_mem_fccStepSpace 1) fun _ _ _ _ _ _ u6 _ _ u9 _ _ _ _ _ _ _ _
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 he0 he1 he2 ↦ ?_
  dsimp [fccType2Example] at *
  rcases (by omega : u6 = 0 ∨ u6 = 1) with rfl | rfl
  · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Type 3 representative belongs to `fccMinimalHilbertBasis`. -/
theorem fccType3Example_mem_fccMinimalHilbertBasis :
    fccType3Example ∈ fccMinimalHilbertBasis := by
  refine mem_hb_of_step_equations (fccTypeExample_ne_zero 2)
    (fccTypeExample_mem_fccStepSpace 2) fun u0 _ _ _ _ _ _ _ u8 u9 _ _ _ _ _ _ _ _
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 he0 he1 he2 ↦ ?_
  dsimp [fccType3Example] at *
  rcases (by omega : u0 = 0 ∨ u0 = 1) with rfl | rfl
  · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Type 4 representative belongs to `fccMinimalHilbertBasis`. -/
theorem fccType4Example_mem_fccMinimalHilbertBasis :
    fccType4Example ∈ fccMinimalHilbertBasis := by
  refine mem_hb_of_step_equations (fccTypeExample_ne_zero 3)
    (fccTypeExample_mem_fccStepSpace 3) fun _ _ _ _ _ _ u6 _ _ _ _ _ u12 _ _ _ _ u17
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 he0 he1 he2 ↦ ?_
  dsimp [fccType4Example] at *
  rcases (by omega : u6 = 0 ∨ u6 = 1) with rfl | rfl
  · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Type 5 representative belongs to `fccMinimalHilbertBasis`. -/
theorem fccType5Example_mem_fccMinimalHilbertBasis :
    fccType5Example ∈ fccMinimalHilbertBasis := by
  refine mem_hb_of_step_equations (fccTypeExample_ne_zero 4)
    (fccTypeExample_mem_fccStepSpace 4) fun u0 _ _ _ _ _ _ _ _ u9 _ _ _ u13 u14 _ _ _
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 he0 he1 he2 ↦ ?_
  dsimp [fccType5Example] at *
  rcases (by omega : u0 = 0 ∨ u0 = 1) with rfl | rfl
  · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Type 6 representative belongs to `fccMinimalHilbertBasis`. -/
theorem fccType6Example_mem_fccMinimalHilbertBasis :
    fccType6Example ∈ fccMinimalHilbertBasis := by
  refine mem_hb_of_step_equations (fccTypeExample_ne_zero 5)
    (fccTypeExample_mem_fccStepSpace 5) fun _ _ _ _ _ _ u6 u7 _ _ _ _ u12 u13 _ _ _ _
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 he0 he1 he2 ↦ ?_
  dsimp [fccType6Example] at *
  rcases (by omega : u6 = 0 ∨ u6 = 1) with rfl | rfl
  · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Type 7 representative belongs to `fccMinimalHilbertBasis`. -/
theorem fccType7Example_mem_fccMinimalHilbertBasis :
    fccType7Example ∈ fccMinimalHilbertBasis := by
  refine mem_hb_of_step_equations (fccTypeExample_ne_zero 6)
    (fccTypeExample_mem_fccStepSpace 6) fun _ _ _ u3 u4 _ u6 _ _ _ u10 _ _ _ _ u15 _ _
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 he0 he1 he2 ↦ ?_
  dsimp [fccType7Example] at *
  rcases (by omega : u3 = 0 ∨ u3 = 1) with rfl | rfl
  · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Type 8 representative belongs to `fccMinimalHilbertBasis`. -/
theorem fccType8Example_mem_fccMinimalHilbertBasis :
    fccType8Example ∈ fccMinimalHilbertBasis := by
  refine mem_hb_of_step_equations (fccTypeExample_ne_zero 7)
    (fccTypeExample_mem_fccStepSpace 7) fun _ _ _ u3 u4 _ u6 _ _ _ _ _ _ _ _ _ _ _
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 he0 he1 he2 ↦ ?_
  dsimp [fccType8Example] at *
  rcases (by omega : u3 = 0 ∨ u3 = 1) with rfl | rfl
  · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Type 9 representative belongs to `fccMinimalHilbertBasis`. -/
theorem fccType9Example_mem_fccMinimalHilbertBasis :
    fccType9Example ∈ fccMinimalHilbertBasis := by
  refine mem_hb_of_step_equations (fccTypeExample_ne_zero 8)
    (fccTypeExample_mem_fccStepSpace 8) fun u0 u1 u2 _ _ _ _ _ _ u9 _ _ _ u13 _ _ _ u17
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 he0 he1 he2 ↦ ?_
  dsimp [fccType9Example] at *
  rcases (by omega : u0 = 0 ∨ u0 = 1) with rfl | rfl
  · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Type 10 representative belongs to `fccMinimalHilbertBasis`. -/
theorem fccType10Example_mem_fccMinimalHilbertBasis :
    fccType10Example ∈ fccMinimalHilbertBasis := by
  refine mem_hb_of_step_equations (fccTypeExample_ne_zero 9)
    (fccTypeExample_mem_fccStepSpace 9) fun u0 _ _ _ _ _ _ _ u8 _ _ _ _ _ _ _ u16 u17
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 he0 he1 he2 ↦ ?_
  dsimp [fccType10Example] at *
  rcases (by omega : u0 = 0 ∨ u0 = 1) with rfl | rfl
  · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Type 11 representative belongs to `fccMinimalHilbertBasis`. -/
theorem fccType11Example_mem_fccMinimalHilbertBasis :
    fccType11Example ∈ fccMinimalHilbertBasis := by
  refine mem_hb_of_step_equations (fccTypeExample_ne_zero 10)
    (fccTypeExample_mem_fccStepSpace 10) fun u0 u1 _ _ _ _ _ _ _ _ _ _ u12 _ _ _ _ u17
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 he0 he1 he2 ↦ ?_
  dsimp [fccType11Example] at *
  rcases (by omega : u0 = 0 ∨ u0 = 1) with rfl | rfl
  · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Every Table 1 representative belongs to `fccMinimalHilbertBasis`. -/
theorem fccTypeExample_mem_fccMinimalHilbertBasis (k : Fin 11) :
    fccTypeExample k ∈ fccMinimalHilbertBasis := by
  fin_cases k
  · exact fccType1Example_mem_fccMinimalHilbertBasis
  · exact fccType2Example_mem_fccMinimalHilbertBasis
  · exact fccType3Example_mem_fccMinimalHilbertBasis
  · exact fccType4Example_mem_fccMinimalHilbertBasis
  · exact fccType5Example_mem_fccMinimalHilbertBasis
  · exact fccType6Example_mem_fccMinimalHilbertBasis
  · exact fccType7Example_mem_fccMinimalHilbertBasis
  · exact fccType8Example_mem_fccMinimalHilbertBasis
  · exact fccType9Example_mem_fccMinimalHilbertBasis
  · exact fccType10Example_mem_fccMinimalHilbertBasis
  · exact fccType11Example_mem_fccMinimalHilbertBasis

/-! ### Table 1 Orbits and Exactness -/

/-- The `CubeSymm` orbit of Type `k` (`0`-indexed `Fin 11`) in Table 1. -/
def fccTypeSet (k : Fin 11) : Finset (Fin 18 → ℤ) :=
  Finset.univ.image fun g : CubeSymm ↦ g.actStepSpace (fccTypeExample k)

lemma fccTypeSet_def (k : Fin 11) :
    fccTypeSet k = Finset.univ.image fun g : CubeSymm ↦ g.actStepSpace (fccTypeExample k) := by
  rfl

lemma mem_fccTypeSet_iff {k : Fin 11} {w : Fin 18 → ℤ} :
    w ∈ fccTypeSet k ↔ ∃ g : CubeSymm, g.actStepSpace (fccTypeExample k) = w := by
  simp [fccTypeSet]

/-- Type 1 elements of Table 1. -/
def fccType1Set : Finset (Fin 18 → ℤ) := fccTypeSet 0
/-- Type 2 elements of Table 1. -/
def fccType2Set : Finset (Fin 18 → ℤ) := fccTypeSet 1
/-- Type 3 elements of Table 1. -/
def fccType3Set : Finset (Fin 18 → ℤ) := fccTypeSet 2
/-- Type 4 elements of Table 1. -/
def fccType4Set : Finset (Fin 18 → ℤ) := fccTypeSet 3
/-- Type 5 elements of Table 1. -/
def fccType5Set : Finset (Fin 18 → ℤ) := fccTypeSet 4
/-- Type 6 elements of Table 1. -/
def fccType6Set : Finset (Fin 18 → ℤ) := fccTypeSet 5
/-- Type 7 elements of Table 1. -/
def fccType7Set : Finset (Fin 18 → ℤ) := fccTypeSet 6
/-- Type 8 elements of Table 1. -/
def fccType8Set : Finset (Fin 18 → ℤ) := fccTypeSet 7
/-- Type 9 elements of Table 1. -/
def fccType9Set : Finset (Fin 18 → ℤ) := fccTypeSet 8
/-- Type 10 elements of Table 1. -/
def fccType10Set : Finset (Fin 18 → ℤ) := fccTypeSet 9
/-- Type 11 elements of Table 1. -/
def fccType11Set : Finset (Fin 18 → ℤ) := fccTypeSet 10

lemma fccType1Set_def : fccType1Set = fccTypeSet 0 := by rfl
lemma fccType2Set_def : fccType2Set = fccTypeSet 1 := by rfl
lemma fccType3Set_def : fccType3Set = fccTypeSet 2 := by rfl
lemma fccType4Set_def : fccType4Set = fccTypeSet 3 := by rfl
lemma fccType5Set_def : fccType5Set = fccTypeSet 4 := by rfl
lemma fccType6Set_def : fccType6Set = fccTypeSet 5 := by rfl
lemma fccType7Set_def : fccType7Set = fccTypeSet 6 := by rfl
lemma fccType8Set_def : fccType8Set = fccTypeSet 7 := by rfl
lemma fccType9Set_def : fccType9Set = fccTypeSet 8 := by rfl
lemma fccType10Set_def : fccType10Set = fccTypeSet 9 := by rfl
lemma fccType11Set_def : fccType11Set = fccTypeSet 10 := by rfl

/-- The `{0, 1}`-valued Table 1 elements (Types 1–7 and 9), used for Type-179 support
inequalities. -/
def fccType179Set : Finset (Fin 18 → ℤ) :=
  fccType1Set ∪ fccType2Set ∪ fccType3Set ∪ fccType4Set ∪
    fccType5Set ∪ fccType6Set ∪ fccType7Set ∪ fccType9Set

/-- The complete union of all eleven Table 1 Hilbert basis types. -/
def fccTable1Set : Finset (Fin 18 → ℤ) :=
  (Finset.univ : Finset (Fin 11)).biUnion fccTypeSet

lemma fccType179Set_def :
    fccType179Set =
      fccType1Set ∪ fccType2Set ∪ fccType3Set ∪ fccType4Set ∪
        fccType5Set ∪ fccType6Set ∪ fccType7Set ∪ fccType9Set := by rfl

lemma fccTable1Set_def :
    fccTable1Set = (Finset.univ : Finset (Fin 11)).biUnion fccTypeSet := by rfl

lemma mem_fccTable1Set_iff {w : Fin 18 → ℤ} :
    w ∈ fccTable1Set ↔ ∃ k : Fin 11, w ∈ fccTypeSet k := by
  simp [fccTable1Set]

lemma mem_fccType179Set_iff {w : Fin 18 → ℤ} :
    w ∈ fccType179Set ↔
      w ∈ fccTypeSet 0 ∨ w ∈ fccTypeSet 1 ∨ w ∈ fccTypeSet 2 ∨ w ∈ fccTypeSet 3 ∨
        w ∈ fccTypeSet 4 ∨ w ∈ fccTypeSet 5 ∨ w ∈ fccTypeSet 6 ∨ w ∈ fccTypeSet 8 := by
  simp only [fccType179Set, fccType1Set, fccType2Set, fccType3Set, fccType4Set,
    fccType5Set, fccType6Set, fccType7Set, fccType9Set, Finset.mem_union, or_assoc]

lemma fccTypeExample_mem_fccTypeSet (k : Fin 11) : fccTypeExample k ∈ fccTypeSet k :=
  mem_fccTypeSet_iff.mpr ⟨1, CubeSymm.one_actStepSpace _⟩

lemma fccType11TwinExample_mem_fccType11Set : fccType11TwinExample ∈ fccType11Set := by
  rw [fccType11Set_def, mem_fccTypeSet_iff]
  exact ⟨⟨1, ![false, false, true]⟩, fccType11TwinExample_eq_actStepSpace.symm⟩

/-- Octahedral invariance of each Table 1 type orbit. -/
@[simp]
theorem actStepSpace_mem_fccTypeSet_iff (k : Fin 11) (g : CubeSymm) (w : Fin 18 → ℤ) :
    g.actStepSpace w ∈ fccTypeSet k ↔ w ∈ fccTypeSet k := by
  simp only [mem_fccTypeSet_iff]
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨g⁻¹ * h, ?_⟩, fun ⟨h, hh⟩ ↦ ⟨g * h, ?_⟩⟩
  · rw [CubeSymm.mul_actStepSpace, hh, ← CubeSymm.mul_actStepSpace, inv_mul_cancel,
      CubeSymm.one_actStepSpace]
  · rw [CubeSymm.mul_actStepSpace, hh]

/-- Octahedral invariance of `fccType179Set`. -/
@[simp]
theorem actStepSpace_mem_fccType179Set_iff (g : CubeSymm) (w : Fin 18 → ℤ) :
    g.actStepSpace w ∈ fccType179Set ↔ w ∈ fccType179Set := by
  simp only [mem_fccType179Set_iff, actStepSpace_mem_fccTypeSet_iff]

/-- Octahedral invariance of `fccTable1Set`. -/
@[simp]
theorem actStepSpace_mem_fccTable1Set_iff (g : CubeSymm) (w : Fin 18 → ℤ) :
    g.actStepSpace w ∈ fccTable1Set ↔ w ∈ fccTable1Set := by
  simp only [mem_fccTable1Set_iff, actStepSpace_mem_fccTypeSet_iff]

/-- Every element of `fccTypeSet k` has `unitStepSum = fccTypeUnitCount k` and
`diagStepSum = fccTypeDiagCount k`. -/
theorem stepSums_eq_of_mem_fccTypeSet {k : Fin 11} {w : Fin 18 → ℤ} (hw : w ∈ fccTypeSet k) :
    unitStepSum w = fccTypeUnitCount k ∧ diagStepSum w = fccTypeDiagCount k := by
  rcases mem_fccTypeSet_iff.mp hw with ⟨g, rfl⟩
  rw [unitStepSum_actStepSpace, diagStepSum_actStepSpace,
    unitStepSum_fccTypeExample, diagStepSum_fccTypeExample]
  exact ⟨rfl, rfl⟩

/-- The eleven Table 1 type orbits are pairwise disjoint. -/
theorem pairwise_disjoint_fccTypeSet : Pairwise (Function.onFun Disjoint fccTypeSet) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨hu₁, hd₁⟩ := stepSums_eq_of_mem_fccTypeSet hw₁
  obtain ⟨hu₂, hd₂⟩ := stepSums_eq_of_mem_fccTypeSet hw₂
  exact hne (fccTypeCount_pair_injective (Prod.ext (hu₁.symm.trans hu₂) (hd₁.symm.trans hd₂)))

/-- Every element of `fccType179Set` is coordinatewise bounded by `onesVec 18`. -/
theorem le_onesVec_of_mem_fccType179Set {w : Fin 18 → ℤ} (hw : w ∈ fccType179Set) :
    w ≤ onesVec 18 := by
  have hact : ∀ (k : Fin 11), k ≠ 7 ∧ k ≠ 9 ∧ k ≠ 10 →
      ∀ v ∈ fccTypeSet k, v ≤ onesVec 18 := by
    intro k hk v hv j
    rcases mem_fccTypeSet_iff.mp hv with ⟨g, rfl⟩
    change (fccTypeExample k) (g.stepPerm.symm j) ≤ 1
    exact fccTypeExample_le_onesVec hk _
  rcases mem_fccType179Set_iff.mp hw with h | h | h | h | h | h | h | h
  · exact hact 0 (by decide) w h
  · exact hact 1 (by decide) w h
  · exact hact 2 (by decide) w h
  · exact hact 3 (by decide) w h
  · exact hact 4 (by decide) w h
  · exact hact 5 (by decide) w h
  · exact hact 6 (by decide) w h
  · exact hact 8 (by decide) w h

/-- Every element of `fccTypeSet k` belongs to `fccMinimalHilbertBasis`. -/
theorem fccTypeSet_subset_fccMinimalHilbertBasis (k : Fin 11) :
    (fccTypeSet k : Set (Fin 18 → ℤ)) ⊆ fccMinimalHilbertBasis := by
  intro w hw
  rcases mem_fccTypeSet_iff.mp (Finset.mem_coe.mp hw) with ⟨g, rfl⟩
  rw [actStepSpace_mem_fccMinimalHilbertBasis_iff]
  exact fccTypeExample_mem_fccMinimalHilbertBasis k

/-- Every element of `fccType179Set` belongs to `fccMinimalHilbertBasis`. -/
theorem fccType179Set_subset_fccMinimalHilbertBasis :
    (fccType179Set : Set (Fin 18 → ℤ)) ⊆ fccMinimalHilbertBasis := by
  intro w hw
  rcases mem_fccType179Set_iff.mp (Finset.mem_coe.mp hw) with h | h | h | h | h | h | h | h
  · exact fccTypeSet_subset_fccMinimalHilbertBasis 0 h
  · exact fccTypeSet_subset_fccMinimalHilbertBasis 1 h
  · exact fccTypeSet_subset_fccMinimalHilbertBasis 2 h
  · exact fccTypeSet_subset_fccMinimalHilbertBasis 3 h
  · exact fccTypeSet_subset_fccMinimalHilbertBasis 4 h
  · exact fccTypeSet_subset_fccMinimalHilbertBasis 5 h
  · exact fccTypeSet_subset_fccMinimalHilbertBasis 6 h
  · exact fccTypeSet_subset_fccMinimalHilbertBasis 8 h

/-- **Exactness of Table 1**: every vector in `fccTable1Set` belongs to the unique minimal
Hilbert basis `fccMinimalHilbertBasis` of the FCC step-space cone. -/
theorem fccTable1Set_subset_fccMinimalHilbertBasis :
    (fccTable1Set : Set (Fin 18 → ℤ)) ⊆ fccMinimalHilbertBasis := by
  intro w hw
  rcases mem_fccTable1Set_iff.mp (Finset.mem_coe.mp hw) with ⟨k, hk⟩
  exact fccTypeSet_subset_fccMinimalHilbertBasis k hk

end Papers.arxiv_2507_16464
