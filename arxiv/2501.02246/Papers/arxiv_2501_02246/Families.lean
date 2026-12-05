module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Bonte, Gauvain Devillez, Valentin
   Dusollier, Alain Hertz, Hadrien Mélot, "Extremal chemical graphs of maximum degree at most 3
   for 33 degree-based topological indices", arXiv:2501.02246, https://arxiv.org/abs/2501.02246.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2501_02246.Defs

/-!
# Twelve Extremal Chemical Graph Families

Definitions, integer edge-count characterizations, membership simp rules, and graph-isomorphism
invariance for the twelve extremal chemical graph families `F₁`–`F₁₂` and the augmented Zagreb
maximizer family (`aZagrebMaxFamily`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02246.InFamilyF1Counts`–`InFamilyF12Counts`, `InAZagrebMaxCounts`,
  together with their `_def` unfolding theorems and integer-arithmetic characterizations
  `inFamilyF6Counts_iff_int`, `inFamilyF8Counts_iff_int`, and `inAZagrebMaxCounts_iff_int`.
- `Papers.arxiv_2501_02246.familyF1`–`familyF12`, `aZagrebMaxFamily`, their `_def` unfolding
  theorems, and `@[simp, grind =]` membership equivalences `mem_familyF1_iff`–`mem_familyF12_iff`,
  `mem_aZagrebMaxFamily_iff`.
- `Papers.arxiv_2501_02246.Iso.mem_familyF1_iff`–`Iso.mem_familyF12_iff` and
  `Iso.mem_aZagrebMaxFamily_iff`: invariance of all thirteen families under graph isomorphism.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.02246v1`):
- Section 3: Definitions `\label{def_F1}`, and Definition 9 (`familyF1`–`familyF5`).
- Section 5: Definitions `\label{familyF6}`–`\label{familyF12}`
  (`familyF6`–`familyF12`) and the augmented Zagreb maximizer family of `\label{thm_F82}`
  (`aZagrebMaxFamily`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_02246

/-! ### 1. Edge-Count Characterizations `InFamilyF1Counts`–`InFamilyF12Counts` -/

/-- Edge-count characterization of family `F_1`. -/
def InFamilyF1Counts (n m : ℕ) (x : EdgeCounts) : Prop :=
  if Even n then
    2 * (x.x13 : ℤ) = 3 * (n : ℤ) - 2 * (m : ℤ) ∧
    2 * (x.x33 : ℤ) = 4 * (m : ℤ) - 3 * (n : ℤ) ∧ x.x12 = 0 ∧ x.x22 = 0 ∧ x.x23 = 0
  else
    2 * (x.x13 : ℤ) = 3 * (n : ℤ) - 2 * (m : ℤ) - 1 ∧
    2 * (x.x33 : ℤ) = 4 * (m : ℤ) - 3 * (n : ℤ) - 3 ∧ x.x12 = 0 ∧ x.x22 = 0 ∧ x.x23 = 2

theorem inFamilyF1Counts_def (n m : ℕ) (x : EdgeCounts) :
    InFamilyF1Counts n m x ↔
      if Even n then
        2 * (x.x13 : ℤ) = 3 * (n : ℤ) - 2 * (m : ℤ) ∧
        2 * (x.x33 : ℤ) = 4 * (m : ℤ) - 3 * (n : ℤ) ∧ x.x12 = 0 ∧ x.x22 = 0 ∧ x.x23 = 0
      else
        2 * (x.x13 : ℤ) = 3 * (n : ℤ) - 2 * (m : ℤ) - 1 ∧
        2 * (x.x33 : ℤ) = 4 * (m : ℤ) - 3 * (n : ℤ) - 3 ∧ x.x12 = 0 ∧ x.x22 = 0 ∧ x.x23 = 2 :=
  Iff.rfl

/-- Edge-count characterization of family `F_2`. -/
def InFamilyF2Counts (n m : ℕ) (x : EdgeCounts) : Prop :=
  ((m : ℤ) = (n : ℤ) - 1 ∧ x.toIntVec = ⟨2, 0, (m : ℤ) - 2, 0, 0⟩) ∨
  (m = n ∧ x.toIntVec = ⟨0, 0, m, 0, 0⟩) ∨
  (m = n + 1 ∧ x.toIntVec = ⟨0, 0, (m : ℤ) - 5, 4, 1⟩) ∨
  (n + 1 < m ∧ 2 * m + 3 ≤ 3 * n ∧
    x.toIntVec = ⟨0, 0, 3 * (n : ℤ) - 2 * (m : ℤ) - 1, 2, 3 * (m : ℤ) - 3 * (n : ℤ) - 1⟩)

theorem inFamilyF2Counts_def (n m : ℕ) (x : EdgeCounts) :
    InFamilyF2Counts n m x ↔
      ((m : ℤ) = (n : ℤ) - 1 ∧ x.toIntVec = ⟨2, 0, (m : ℤ) - 2, 0, 0⟩) ∨
      (m = n ∧ x.toIntVec = ⟨0, 0, m, 0, 0⟩) ∨
      (m = n + 1 ∧ x.toIntVec = ⟨0, 0, (m : ℤ) - 5, 4, 1⟩) ∨
      (n + 1 < m ∧ 2 * m + 3 ≤ 3 * n ∧
        x.toIntVec = ⟨0, 0, 3 * (n : ℤ) - 2 * (m : ℤ) - 1, 2, 3 * (m : ℤ) - 3 * (n : ℤ) - 1⟩) :=
  Iff.rfl

/-- Edge-count characterization of family `F_3`. -/
def InFamilyF3Counts (n m : ℕ) (x : EdgeCounts) : Prop :=
  if Even n then
    2 * (x.x13 : ℤ) = 3 * (n : ℤ) - 2 * (m : ℤ) ∧
    2 * (x.x33 : ℤ) = 4 * (m : ℤ) - 3 * (n : ℤ) ∧ x.x12 = 0 ∧ x.x22 = 0 ∧ x.x23 = 0
  else
    2 * (x.x13 : ℤ) = 3 * (n : ℤ) - 2 * (m : ℤ) - 3 ∧
    2 * (x.x33 : ℤ) = 4 * (m : ℤ) - 3 * (n : ℤ) - 1 ∧ x.x12 = 1 ∧ x.x22 = 0 ∧ x.x23 = 1

theorem inFamilyF3Counts_def (n m : ℕ) (x : EdgeCounts) :
    InFamilyF3Counts n m x ↔
      if Even n then
        2 * (x.x13 : ℤ) = 3 * (n : ℤ) - 2 * (m : ℤ) ∧
        2 * (x.x33 : ℤ) = 4 * (m : ℤ) - 3 * (n : ℤ) ∧ x.x12 = 0 ∧ x.x22 = 0 ∧ x.x23 = 0
      else
        2 * (x.x13 : ℤ) = 3 * (n : ℤ) - 2 * (m : ℤ) - 3 ∧
        2 * (x.x33 : ℤ) = 4 * (m : ℤ) - 3 * (n : ℤ) - 1 ∧ x.x12 = 1 ∧ x.x22 = 0 ∧ x.x23 = 1 :=
  Iff.rfl

/-- Edge-count characterization of family `F_4`. -/
def InFamilyF4Counts (n m : ℕ) (x : EdgeCounts) : Prop :=
  ((m : ℤ) = (n : ℤ) - 1 ∧ x.toIntVec = ⟨2, 0, (m : ℤ) - 2, 0, 0⟩) ∨
  (n ≤ m ∧ 5 * m < 6 * n ∧
    x.toIntVec = ⟨0, 0, 6 * (n : ℤ) - 5 * (m : ℤ), 6 * (m : ℤ) - 6 * (n : ℤ), 0⟩) ∨
  (6 * n ≤ 5 * m ∧ 2 * m + 3 ≤ 3 * n ∧
    x.toIntVec = ⟨0, 0, 0, 6 * (n : ℤ) - 4 * (m : ℤ), 5 * (m : ℤ) - 6 * (n : ℤ)⟩)

theorem inFamilyF4Counts_def (n m : ℕ) (x : EdgeCounts) :
    InFamilyF4Counts n m x ↔
      ((m : ℤ) = (n : ℤ) - 1 ∧ x.toIntVec = ⟨2, 0, (m : ℤ) - 2, 0, 0⟩) ∨
      (n ≤ m ∧ 5 * m < 6 * n ∧
        x.toIntVec = ⟨0, 0, 6 * (n : ℤ) - 5 * (m : ℤ), 6 * (m : ℤ) - 6 * (n : ℤ), 0⟩) ∨
      (6 * n ≤ 5 * m ∧ 2 * m + 3 ≤ 3 * n ∧
        x.toIntVec = ⟨0, 0, 0, 6 * (n : ℤ) - 4 * (m : ℤ), 5 * (m : ℤ) - 6 * (n : ℤ)⟩) := Iff.rfl

/-- Edge-count characterization of family `F_5`. -/
def InFamilyF5Counts (n m : ℕ) (x : EdgeCounts) : Prop :=
  ((m : ℤ) = (n : ℤ) - 1 ∧ x.toIntVec = ⟨2, 0, (m : ℤ) - 2, 0, 0⟩) ∨
  (m = n ∧ x.toIntVec = ⟨0, 0, m, 0, 0⟩) ∨
  (m = n + 1 ∧ (x.toIntVec = ⟨0, 0, (m : ℤ) - 6, 6, 0⟩ ∨
    x.toIntVec = ⟨0, 0, (m : ℤ) - 5, 4, 1⟩)) ∨
  (n + 1 < m ∧ 2 * m + 3 ≤ 3 * n ∧
    ∃ a : ℤ, max 0 (6 * (n : ℤ) - 5 * (m : ℤ)) ≤ a ∧ a ≤ 3 * (n : ℤ) - 2 * (m : ℤ) - 1 ∧
      x.toIntVec = ⟨0, 0, a, 6 * (n : ℤ) - 4 * (m : ℤ) - 2 * a, 5 * (m : ℤ) - 6 * (n : ℤ) + a⟩)

theorem inFamilyF5Counts_def (n m : ℕ) (x : EdgeCounts) :
    InFamilyF5Counts n m x ↔
      ((m : ℤ) = (n : ℤ) - 1 ∧ x.toIntVec = ⟨2, 0, (m : ℤ) - 2, 0, 0⟩) ∨
      (m = n ∧ x.toIntVec = ⟨0, 0, m, 0, 0⟩) ∨
      (m = n + 1 ∧ (x.toIntVec = ⟨0, 0, (m : ℤ) - 6, 6, 0⟩ ∨
        x.toIntVec = ⟨0, 0, (m : ℤ) - 5, 4, 1⟩)) ∨
      (n + 1 < m ∧ 2 * m + 3 ≤ 3 * n ∧
        ∃ a : ℤ, max 0 (6 * (n : ℤ) - 5 * (m : ℤ)) ≤ a ∧ a ≤ 3 * (n : ℤ) - 2 * (m : ℤ) - 1 ∧
          x.toIntVec = ⟨0, 0, a, 6 * (n : ℤ) - 4 * (m : ℤ) - 2 * a,
            5 * (m : ℤ) - 6 * (n : ℤ) + a⟩) := Iff.rfl

/-- Edge-count characterization of family `F_6`. -/
def InFamilyF6Counts (n m : ℕ) (x : EdgeCounts) : Prop :=
  ∃ a : ℤ, max 0 ⌈(6 * (n : ℝ) - 5 * (m : ℝ)) / 3⌉ ≤ a ∧
    a ≤ ⌊(3 * (n : ℝ) - 2 * (m : ℝ)) / 2⌋ ∧
    x.toIntVec = ⟨0, a, 0, 6 * (n : ℤ) - 4 * (m : ℤ) - 4 * a, 5 * (m : ℤ) - 6 * (n : ℤ) + 3 * a⟩

theorem inFamilyF6Counts_def (n m : ℕ) (x : EdgeCounts) :
    InFamilyF6Counts n m x ↔
      ∃ a : ℤ, max 0 ⌈(6 * (n : ℝ) - 5 * (m : ℝ)) / 3⌉ ≤ a ∧
        a ≤ ⌊(3 * (n : ℝ) - 2 * (m : ℝ)) / 2⌋ ∧
        x.toIntVec = ⟨0, a, 0, 6 * (n : ℤ) - 4 * (m : ℤ) - 4 * a,
          5 * (m : ℤ) - 6 * (n : ℤ) + 3 * a⟩ := Iff.rfl

theorem inFamilyF6Counts_iff_int (n m : ℕ) (x : EdgeCounts) :
    InFamilyF6Counts n m x ↔
      ∃ a : ℤ, 0 ≤ a ∧ 6 * (n : ℤ) - 5 * (m : ℤ) ≤ 3 * a ∧
        2 * a ≤ 3 * (n : ℤ) - 2 * (m : ℤ) ∧
        x.toIntVec = ⟨0, a, 0, 6 * (n : ℤ) - 4 * (m : ℤ) - 4 * a,
          5 * (m : ℤ) - 6 * (n : ℤ) + 3 * a⟩ := by
  rw [inFamilyF6Counts_def]; refine exists_congr fun a ↦ ?_
  have hceil : ⌈(6 * (n : ℝ) - 5 * (m : ℝ)) / 3⌉ ≤ a ↔ 6 * (n : ℤ) - 5 * (m : ℤ) ≤ 3 * a := by
    rw [Int.ceil_le]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' : ((6 * (n : ℤ) - 5 * (m : ℤ) : ℤ) : ℝ) ≤ (3 * a : ℤ) := by push_cast; linarith
      exact_mod_cast h'
    · have h' : ((6 * (n : ℤ) - 5 * (m : ℤ) : ℤ) : ℝ) ≤ (3 * a : ℤ) := by exact_mod_cast h
      push_cast at h'; linarith
  have hfloor : a ≤ ⌊(3 * (n : ℝ) - 2 * (m : ℝ)) / 2⌋ ↔ 2 * a ≤ 3 * (n : ℤ) - 2 * (m : ℤ) := by
    rw [Int.le_floor]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' : ((2 * a : ℤ) : ℝ) ≤ (3 * (n : ℤ) - 2 * (m : ℤ) : ℤ) := by push_cast; linarith
      exact_mod_cast h'
    · have h' : ((2 * a : ℤ) : ℝ) ≤ (3 * (n : ℤ) - 2 * (m : ℤ) : ℤ) := by exact_mod_cast h
      push_cast at h'; linarith
  rw [max_le_iff, hceil, hfloor, and_assoc]

/-- Edge-count characterization of family `F_7`. -/
def InFamilyF7Counts (n m : ℕ) (x : EdgeCounts) : Prop :=
  ((m : ℤ) = (n : ℤ) - 1 ∧ x.toIntVec = ⟨2, 0, (m : ℤ) - 2, 0, 0⟩) ∨
  (m = n ∧ x.toIntVec = ⟨0, 0, m, 0, 0⟩) ∨
  (m = n + 1 ∧ (x.toIntVec = ⟨0, 0, (m : ℤ) - 5, 4, 1⟩ ∨
    x.toIntVec = ⟨1, 0, (m : ℤ) - 7, 3, 3⟩ ∨ (8 ≤ n ∧ x.toIntVec = ⟨2, 0, (m : ℤ) - 9, 2, 5⟩))) ∨
  (n + 1 < m ∧ 2 * m + 3 ≤ 3 * n ∧
    (x.toIntVec = ⟨0, 0, 3 * (n : ℤ) - 2 * (m : ℤ) - 1, 2, 3 * (m : ℤ) - 3 * (n : ℤ) - 1⟩ ∨
      x.toIntVec = ⟨1, 0, 3 * (n : ℤ) - 2 * (m : ℤ) - 3, 1, 3 * (m : ℤ) - 3 * (n : ℤ) + 1⟩))

theorem inFamilyF7Counts_def (n m : ℕ) (x : EdgeCounts) :
    InFamilyF7Counts n m x ↔
      ((m : ℤ) = (n : ℤ) - 1 ∧ x.toIntVec = ⟨2, 0, (m : ℤ) - 2, 0, 0⟩) ∨
      (m = n ∧ x.toIntVec = ⟨0, 0, m, 0, 0⟩) ∨
      (m = n + 1 ∧ (x.toIntVec = ⟨0, 0, (m : ℤ) - 5, 4, 1⟩ ∨
        x.toIntVec = ⟨1, 0, (m : ℤ) - 7, 3, 3⟩ ∨
        (8 ≤ n ∧ x.toIntVec = ⟨2, 0, (m : ℤ) - 9, 2, 5⟩))) ∨
      (n + 1 < m ∧ 2 * m + 3 ≤ 3 * n ∧
        (x.toIntVec = ⟨0, 0, 3 * (n : ℤ) - 2 * (m : ℤ) - 1, 2, 3 * (m : ℤ) - 3 * (n : ℤ) - 1⟩ ∨
          x.toIntVec =
            ⟨1, 0, 3 * (n : ℤ) - 2 * (m : ℤ) - 3, 1, 3 * (m : ℤ) - 3 * (n : ℤ) + 1⟩)) := Iff.rfl

/-- Edge-count characterization of family `F_8`. -/
def InFamilyF8Counts (n m : ℕ) (x : EdgeCounts) : Prop :=
  if m + 1 = n ∧ n ∈ ({7, 8, 9} : Set ℕ) then
    x.toIntVec = ⟨2, 0, (m : ℤ) - 2, 0, 0⟩ ∨ x.toIntVec = ⟨3, 0, (m : ℤ) - 6, 3, 0⟩
  else if m = n ∧ n ∈ ({7, 8} : Set ℕ) then
    x.toIntVec = ⟨2, 0, (m : ℤ) - 7, 4, 1⟩
  else if n = 7 ∧ m = 8 then
    x = ⟨1, 0, 1, 3, 3⟩
  else
    x.toIntVec = ⟨⌊(3 * (n : ℝ) - 2 * (m : ℝ)) / 3⌋, 0, ((m % 3 : ℕ) : ℤ),
      ⌊(3 * (n : ℝ) - 2 * (m : ℝ)) / 3⌋, ⌊(7 * (m : ℝ) - 6 * (n : ℝ)) / 3⌋⟩

theorem inFamilyF8Counts_def (n m : ℕ) (x : EdgeCounts) :
    InFamilyF8Counts n m x ↔
      if m + 1 = n ∧ n ∈ ({7, 8, 9} : Set ℕ) then
        x.toIntVec = ⟨2, 0, (m : ℤ) - 2, 0, 0⟩ ∨ x.toIntVec = ⟨3, 0, (m : ℤ) - 6, 3, 0⟩
      else if m = n ∧ n ∈ ({7, 8} : Set ℕ) then
        x.toIntVec = ⟨2, 0, (m : ℤ) - 7, 4, 1⟩
      else if n = 7 ∧ m = 8 then
        x = ⟨1, 0, 1, 3, 3⟩
      else
        x.toIntVec = ⟨⌊(3 * (n : ℝ) - 2 * (m : ℝ)) / 3⌋, 0, ((m % 3 : ℕ) : ℤ),
          ⌊(3 * (n : ℝ) - 2 * (m : ℝ)) / 3⌋, ⌊(7 * (m : ℝ) - 6 * (n : ℝ)) / 3⌋⟩ := Iff.rfl

private lemma int_floor_div_three_eq (z : ℤ) : ⌊(z : ℝ) / 3⌋ = z / 3 := by
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · have h : ((3 * (z / 3) : ℤ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 3 * (z / 3) ≤ z by omega)
    push_cast at h; linarith
  · have h : (z : ℝ) < ((3 * (z / 3 + 1) : ℤ) : ℝ) := by
      exact_mod_cast (show z < 3 * (z / 3 + 1) by omega)
    push_cast at h; linarith

theorem inFamilyF8Counts_iff_int (n m : ℕ) (x : EdgeCounts) :
    InFamilyF8Counts n m x ↔
      if m + 1 = n ∧ n ∈ ({7, 8, 9} : Set ℕ) then
        x.toIntVec = ⟨2, 0, (m : ℤ) - 2, 0, 0⟩ ∨ x.toIntVec = ⟨3, 0, (m : ℤ) - 6, 3, 0⟩
      else if m = n ∧ n ∈ ({7, 8} : Set ℕ) then
        x.toIntVec = ⟨2, 0, (m : ℤ) - 7, 4, 1⟩
      else if n = 7 ∧ m = 8 then
        x = ⟨1, 0, 1, 3, 3⟩
      else
        x.toIntVec = ⟨(3 * (n : ℤ) - 2 * (m : ℤ)) / 3, 0, ((m % 3 : ℕ) : ℤ),
          (3 * (n : ℤ) - 2 * (m : ℤ)) / 3, (7 * (m : ℤ) - 6 * (n : ℤ)) / 3⟩ := by
  rw [inFamilyF8Counts_def]
  have h1 : ⌊(3 * (n : ℝ) - 2 * (m : ℝ)) / 3⌋ = (3 * (n : ℤ) - 2 * (m : ℤ)) / 3 := by
    simpa using int_floor_div_three_eq (3 * (n : ℤ) - 2 * (m : ℤ))
  have h2 : ⌊(7 * (m : ℝ) - 6 * (n : ℝ)) / 3⌋ = (7 * (m : ℤ) - 6 * (n : ℤ)) / 3 := by
    simpa using int_floor_div_three_eq (7 * (m : ℤ) - 6 * (n : ℤ))
  rw [h1, h2]

/-- Edge-count characterization of family `F_9`. -/
def InFamilyF9Counts (n m : ℕ) (x : EdgeCounts) : Prop :=
  ((n : ℤ) - 1 ≤ (m : ℤ) ∧ 5 * m ≤ 6 * n + 2 ∧
    let r : ℤ := ((2 * m) % 3 : ℕ)
    3 * (x.x13 : ℤ) = 6 * (n : ℤ) - 5 * (m : ℤ) + r ∧
    3 * (x.x23 : ℤ) = 8 * (m : ℤ) - 6 * (n : ℤ) - 4 * r ∧
    x.x12 = 0 ∧ x.x22 = 0 ∧ x.x33 = (2 * m) % 3) ∨
  (6 * n + 3 ≤ 5 * m ∧ 2 * m + 3 ≤ 3 * n ∧
    x.toIntVec = ⟨0, 0, 0, 6 * (n : ℤ) - 4 * (m : ℤ), 5 * (m : ℤ) - 6 * (n : ℤ)⟩)

theorem inFamilyF9Counts_def (n m : ℕ) (x : EdgeCounts) :
    InFamilyF9Counts n m x ↔
      ((n : ℤ) - 1 ≤ (m : ℤ) ∧ 5 * m ≤ 6 * n + 2 ∧
        let r : ℤ := ((2 * m) % 3 : ℕ)
        3 * (x.x13 : ℤ) = 6 * (n : ℤ) - 5 * (m : ℤ) + r ∧
        3 * (x.x23 : ℤ) = 8 * (m : ℤ) - 6 * (n : ℤ) - 4 * r ∧
        x.x12 = 0 ∧ x.x22 = 0 ∧ x.x33 = (2 * m) % 3) ∨
      (6 * n + 3 ≤ 5 * m ∧ 2 * m + 3 ≤ 3 * n ∧
        x.toIntVec = ⟨0, 0, 0, 6 * (n : ℤ) - 4 * (m : ℤ), 5 * (m : ℤ) - 6 * (n : ℤ)⟩) := Iff.rfl

/-- Edge-count characterization of family `F_{10}`. -/
def InFamilyF10Counts (n m : ℕ) (x : EdgeCounts) : Prop :=
  ((n : ℤ) - 1 ≤ (m : ℤ) ∧ 5 * m + 2 ≤ 6 * n ∧ m % 3 = 0 ∧
    3 * (x.x13 : ℤ) = 6 * (n : ℤ) - 5 * (m : ℤ) ∧
    3 * (x.x23 : ℤ) = 8 * (m : ℤ) - 6 * (n : ℤ) ∧ x.x12 = 0 ∧ x.x22 = 0 ∧ x.x33 = 0) ∨
  ((n : ℤ) - 1 ≤ (m : ℤ) ∧ 5 * m + 2 ≤ 6 * n ∧ m % 3 = 1 ∧
    3 * (x.x13 : ℤ) = 6 * (n : ℤ) - 5 * (m : ℤ) - 1 ∧
    3 * (x.x23 : ℤ) = 8 * (m : ℤ) - 6 * (n : ℤ) - 2 ∧ x.x12 = 0 ∧ x.x22 = 1 ∧ x.x33 = 0) ∨
  ((n : ℤ) - 1 ≤ (m : ℤ) ∧ 5 * m + 2 ≤ 6 * n ∧ m % 3 = 2 ∧
    3 * (x.x13 : ℤ) = 6 * (n : ℤ) - 5 * (m : ℤ) + 1 ∧
    3 * (x.x23 : ℤ) = 8 * (m : ℤ) - 6 * (n : ℤ) - 4 ∧ x.x12 = 0 ∧ x.x22 = 0 ∧ x.x33 = 1) ∨
  (5 * m + 1 = 6 * n ∧ x.toIntVec = ⟨0, 0, 1, (m : ℤ) - 1, 0⟩) ∨
  (6 * n ≤ 5 * m ∧ 2 * m + 3 ≤ 3 * n ∧
    x.toIntVec = ⟨0, 0, 0, 6 * (n : ℤ) - 4 * (m : ℤ), 5 * (m : ℤ) - 6 * (n : ℤ)⟩)

theorem inFamilyF10Counts_def (n m : ℕ) (x : EdgeCounts) :
    InFamilyF10Counts n m x ↔
      ((n : ℤ) - 1 ≤ (m : ℤ) ∧ 5 * m + 2 ≤ 6 * n ∧ m % 3 = 0 ∧
        3 * (x.x13 : ℤ) = 6 * (n : ℤ) - 5 * (m : ℤ) ∧
        3 * (x.x23 : ℤ) = 8 * (m : ℤ) - 6 * (n : ℤ) ∧ x.x12 = 0 ∧ x.x22 = 0 ∧ x.x33 = 0) ∨
      ((n : ℤ) - 1 ≤ (m : ℤ) ∧ 5 * m + 2 ≤ 6 * n ∧ m % 3 = 1 ∧
        3 * (x.x13 : ℤ) = 6 * (n : ℤ) - 5 * (m : ℤ) - 1 ∧
        3 * (x.x23 : ℤ) = 8 * (m : ℤ) - 6 * (n : ℤ) - 2 ∧ x.x12 = 0 ∧ x.x22 = 1 ∧ x.x33 = 0) ∨
      ((n : ℤ) - 1 ≤ (m : ℤ) ∧ 5 * m + 2 ≤ 6 * n ∧ m % 3 = 2 ∧
        3 * (x.x13 : ℤ) = 6 * (n : ℤ) - 5 * (m : ℤ) + 1 ∧
        3 * (x.x23 : ℤ) = 8 * (m : ℤ) - 6 * (n : ℤ) - 4 ∧ x.x12 = 0 ∧ x.x22 = 0 ∧ x.x33 = 1) ∨
      (5 * m + 1 = 6 * n ∧ x.toIntVec = ⟨0, 0, 1, (m : ℤ) - 1, 0⟩) ∨
      (6 * n ≤ 5 * m ∧ 2 * m + 3 ≤ 3 * n ∧
        x.toIntVec = ⟨0, 0, 0, 6 * (n : ℤ) - 4 * (m : ℤ), 5 * (m : ℤ) - 6 * (n : ℤ)⟩) := Iff.rfl

/-- Edge-count characterization of family `F_{11}` (`F_{10}` extended with three extra rows). -/
def InFamilyF11Counts (n m : ℕ) (x : EdgeCounts) : Prop :=
  InFamilyF10Counts n m x ∨
  ((n : ℤ) - 1 ≤ (m : ℤ) ∧ 5 * m + 2 ≤ 6 * n ∧ m % 3 = 1 ∧
    ((3 * (x.x13 : ℤ) = 6 * (n : ℤ) - 5 * (m : ℤ) - 4 ∧
      3 * (x.x23 : ℤ) = 8 * (m : ℤ) - 6 * (n : ℤ) + 1 ∧ x.x12 = 1 ∧ x.x22 = 0 ∧ x.x33 = 0) ∨
     (3 * (x.x13 : ℤ) = 6 * (n : ℤ) - 5 * (m : ℤ) + 2 ∧
      3 * (x.x23 : ℤ) = 8 * (m : ℤ) - 6 * (n : ℤ) - 8 ∧ x.x12 = 0 ∧ x.x22 = 0 ∧ x.x33 = 2))) ∨
  (5 * m + 1 = 6 * n ∧ x.toIntVec = ⟨0, 1, 0, (m : ℤ) - 3, 2⟩)

theorem inFamilyF11Counts_def (n m : ℕ) (x : EdgeCounts) :
    InFamilyF11Counts n m x ↔
      InFamilyF10Counts n m x ∨
      ((n : ℤ) - 1 ≤ (m : ℤ) ∧ 5 * m + 2 ≤ 6 * n ∧ m % 3 = 1 ∧
        ((3 * (x.x13 : ℤ) = 6 * (n : ℤ) - 5 * (m : ℤ) - 4 ∧
          3 * (x.x23 : ℤ) = 8 * (m : ℤ) - 6 * (n : ℤ) + 1 ∧ x.x12 = 1 ∧ x.x22 = 0 ∧ x.x33 = 0) ∨
         (3 * (x.x13 : ℤ) = 6 * (n : ℤ) - 5 * (m : ℤ) + 2 ∧
          3 * (x.x23 : ℤ) = 8 * (m : ℤ) - 6 * (n : ℤ) - 8 ∧ x.x12 = 0 ∧ x.x22 = 0 ∧ x.x33 = 2))) ∨
      (5 * m + 1 = 6 * n ∧ x.toIntVec = ⟨0, 1, 0, (m : ℤ) - 3, 2⟩) := Iff.rfl

/-- Edge-count characterization of family `F_{12}`. -/
def InFamilyF12Counts (n m : ℕ) (x : EdgeCounts) : Prop :=
  ((m : ℤ) = (n : ℤ) - 1 ∧ x.toIntVec = ⟨2, 0, (m : ℤ) - 2, 0, 0⟩) ∨
  (m = n ∧ x.toIntVec = ⟨0, 0, m, 0, 0⟩) ∨
  (m = n + 1 ∧
    ((8 ≤ n ∧ x.toIntVec = ⟨2, 0, (m : ℤ) - 9, 2, 5⟩) ∨
      x.toIntVec = ⟨1, 1, (m : ℤ) - 8, 1, 5⟩ ∨ x.toIntVec = ⟨1, 0, (m : ℤ) - 7, 3, 3⟩ ∨
      x.toIntVec = ⟨0, 1, (m : ℤ) - 6, 2, 3⟩ ∨ x.toIntVec = ⟨0, 0, (m : ℤ) - 5, 4, 1⟩)) ∨
  (n + 1 < m ∧ 2 * m + 3 ≤ 3 * n ∧
    (x.toIntVec = ⟨0, 0, 3 * (n : ℤ) - 2 * (m : ℤ) - 1, 2, 3 * (m : ℤ) - 3 * (n : ℤ) - 1⟩ ∨
      x.toIntVec = ⟨1, 0, 3 * (n : ℤ) - 2 * (m : ℤ) - 3, 1, 3 * (m : ℤ) - 3 * (n : ℤ) + 1⟩))

theorem inFamilyF12Counts_def (n m : ℕ) (x : EdgeCounts) :
    InFamilyF12Counts n m x ↔
      ((m : ℤ) = (n : ℤ) - 1 ∧ x.toIntVec = ⟨2, 0, (m : ℤ) - 2, 0, 0⟩) ∨
      (m = n ∧ x.toIntVec = ⟨0, 0, m, 0, 0⟩) ∨
      (m = n + 1 ∧
        ((8 ≤ n ∧ x.toIntVec = ⟨2, 0, (m : ℤ) - 9, 2, 5⟩) ∨
          x.toIntVec = ⟨1, 1, (m : ℤ) - 8, 1, 5⟩ ∨ x.toIntVec = ⟨1, 0, (m : ℤ) - 7, 3, 3⟩ ∨
          x.toIntVec = ⟨0, 1, (m : ℤ) - 6, 2, 3⟩ ∨ x.toIntVec = ⟨0, 0, (m : ℤ) - 5, 4, 1⟩)) ∨
      (n + 1 < m ∧ 2 * m + 3 ≤ 3 * n ∧
        (x.toIntVec = ⟨0, 0, 3 * (n : ℤ) - 2 * (m : ℤ) - 1, 2, 3 * (m : ℤ) - 3 * (n : ℤ) - 1⟩ ∨
          x.toIntVec =
            ⟨1, 0, 3 * (n : ℤ) - 2 * (m : ℤ) - 3, 1, 3 * (m : ℤ) - 3 * (n : ℤ) + 1⟩)) := Iff.rfl

/-- Edge-count characterization of the augmented Zagreb (`aZagreb`) maximizer family (`F_8` except
at `(n, m) = (7, 8)` and `(n, m) = (8, 8)`). -/
def InAZagrebMaxCounts (n m : ℕ) (x : EdgeCounts) : Prop :=
  if n = 7 ∧ m = 8 then x = ⟨1, 1, 0, 1, 5⟩
  else if n = 8 ∧ m = 8 then x = ⟨2, 1, 0, 2, 3⟩
  else InFamilyF8Counts n m x

theorem inAZagrebMaxCounts_def (n m : ℕ) (x : EdgeCounts) :
    InAZagrebMaxCounts n m x ↔
      if n = 7 ∧ m = 8 then x = ⟨1, 1, 0, 1, 5⟩
      else if n = 8 ∧ m = 8 then x = ⟨2, 1, 0, 2, 3⟩
      else InFamilyF8Counts n m x := Iff.rfl

theorem inAZagrebMaxCounts_iff_int (n m : ℕ) (x : EdgeCounts) :
    InAZagrebMaxCounts n m x ↔
      if n = 7 ∧ m = 8 then x = ⟨1, 1, 0, 1, 5⟩
      else if n = 8 ∧ m = 8 then x = ⟨2, 1, 0, 2, 3⟩
      else if m + 1 = n ∧ n ∈ ({7, 8, 9} : Set ℕ) then
        x.toIntVec = ⟨2, 0, (m : ℤ) - 2, 0, 0⟩ ∨ x.toIntVec = ⟨3, 0, (m : ℤ) - 6, 3, 0⟩
      else if m = n ∧ n ∈ ({7, 8} : Set ℕ) then
        x.toIntVec = ⟨2, 0, (m : ℤ) - 7, 4, 1⟩
      else if n = 7 ∧ m = 8 then
        x = ⟨1, 0, 1, 3, 3⟩
      else
        x.toIntVec = ⟨(3 * (n : ℤ) - 2 * (m : ℤ)) / 3, 0, ((m % 3 : ℕ) : ℤ),
          (3 * (n : ℤ) - 2 * (m : ℤ)) / 3, (7 * (m : ℤ) - 6 * (n : ℤ)) / 3⟩ := by
  rw [inAZagrebMaxCounts_def, inFamilyF8Counts_iff_int]

/-! ### 2. Chemical Graph Families `familyF1`–`familyF12` and `aZagrebMaxFamily` -/

/-- Chemical graph family `F_1`. -/
def familyF1 (V : Type*) [Fintype V] : Set (SimpleGraph V) :=
  {G | IsChemicalGraph G ∧ InFamilyF1Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)}
/-- Chemical graph family `F_2`. -/
def familyF2 (V : Type*) [Fintype V] : Set (SimpleGraph V) :=
  {G | IsChemicalGraph G ∧ InFamilyF2Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)}
/-- Chemical graph family `F_3`. -/
def familyF3 (V : Type*) [Fintype V] : Set (SimpleGraph V) :=
  {G | IsChemicalGraph G ∧ InFamilyF3Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)}
/-- Chemical graph family `F_4`. -/
def familyF4 (V : Type*) [Fintype V] : Set (SimpleGraph V) :=
  {G | IsChemicalGraph G ∧ InFamilyF4Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)}
/-- Chemical graph family `F_5`. -/
def familyF5 (V : Type*) [Fintype V] : Set (SimpleGraph V) :=
  {G | IsChemicalGraph G ∧ InFamilyF5Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)}
/-- Chemical graph family `F_6`. -/
def familyF6 (V : Type*) [Fintype V] : Set (SimpleGraph V) :=
  {G | IsChemicalGraph G ∧ InFamilyF6Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)}
/-- Chemical graph family `F_7`. -/
def familyF7 (V : Type*) [Fintype V] : Set (SimpleGraph V) :=
  {G | IsChemicalGraph G ∧ InFamilyF7Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)}
/-- Chemical graph family `F_8`. -/
def familyF8 (V : Type*) [Fintype V] : Set (SimpleGraph V) :=
  {G | IsChemicalGraph G ∧ InFamilyF8Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)}
/-- Chemical graph family `F_9`. -/
def familyF9 (V : Type*) [Fintype V] : Set (SimpleGraph V) :=
  {G | IsChemicalGraph G ∧ InFamilyF9Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)}
/-- Chemical graph family `F_{10}`. -/
def familyF10 (V : Type*) [Fintype V] : Set (SimpleGraph V) :=
  {G | IsChemicalGraph G ∧ InFamilyF10Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)}
/-- Chemical graph family `F_{11}`. -/
def familyF11 (V : Type*) [Fintype V] : Set (SimpleGraph V) :=
  {G | IsChemicalGraph G ∧ InFamilyF11Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)}
/-- Chemical graph family `F_{12}`. -/
def familyF12 (V : Type*) [Fintype V] : Set (SimpleGraph V) :=
  {G | IsChemicalGraph G ∧ InFamilyF12Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)}
/-- Maximizer family of chemical graphs for the augmented Zagreb (`aZagreb`) topological index. -/
def aZagrebMaxFamily (V : Type*) [Fintype V] : Set (SimpleGraph V) :=
  {G | IsChemicalGraph G ∧ InAZagrebMaxCounts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)}

theorem familyF1_def (V : Type*) [Fintype V] : familyF1 V =
    {G | IsChemicalGraph G ∧ InFamilyF1Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)} :=
  rfl
theorem familyF2_def (V : Type*) [Fintype V] : familyF2 V =
    {G | IsChemicalGraph G ∧ InFamilyF2Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)} :=
  rfl
theorem familyF3_def (V : Type*) [Fintype V] : familyF3 V =
    {G | IsChemicalGraph G ∧ InFamilyF3Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)} :=
  rfl
theorem familyF4_def (V : Type*) [Fintype V] : familyF4 V =
    {G | IsChemicalGraph G ∧ InFamilyF4Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)} :=
  rfl
theorem familyF5_def (V : Type*) [Fintype V] : familyF5 V =
    {G | IsChemicalGraph G ∧ InFamilyF5Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)} :=
  rfl
theorem familyF6_def (V : Type*) [Fintype V] : familyF6 V =
    {G | IsChemicalGraph G ∧ InFamilyF6Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)} :=
  rfl
theorem familyF7_def (V : Type*) [Fintype V] : familyF7 V =
    {G | IsChemicalGraph G ∧ InFamilyF7Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)} :=
  rfl
theorem familyF8_def (V : Type*) [Fintype V] : familyF8 V =
    {G | IsChemicalGraph G ∧ InFamilyF8Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)} :=
  rfl
theorem familyF9_def (V : Type*) [Fintype V] : familyF9 V =
    {G | IsChemicalGraph G ∧ InFamilyF9Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)} :=
  rfl
theorem familyF10_def (V : Type*) [Fintype V] : familyF10 V =
    {G | IsChemicalGraph G ∧ InFamilyF10Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)} :=
  rfl
theorem familyF11_def (V : Type*) [Fintype V] : familyF11 V =
    {G | IsChemicalGraph G ∧ InFamilyF11Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)} :=
  rfl
theorem familyF12_def (V : Type*) [Fintype V] : familyF12 V =
    {G | IsChemicalGraph G ∧ InFamilyF12Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)} :=
  rfl
theorem aZagrebMaxFamily_def (V : Type*) [Fintype V] : aZagrebMaxFamily V =
    {G | IsChemicalGraph G ∧ InAZagrebMaxCounts (Fintype.card V) G.edgeSet.ncard (edgeCounts G)} :=
  rfl

@[simp, grind =] theorem mem_familyF1_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ∈ familyF1 V ↔
      IsChemicalGraph G ∧ InFamilyF1Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) :=
  Iff.rfl
@[simp, grind =] theorem mem_familyF2_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ∈ familyF2 V ↔
      IsChemicalGraph G ∧ InFamilyF2Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) :=
  Iff.rfl
@[simp, grind =] theorem mem_familyF3_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ∈ familyF3 V ↔
      IsChemicalGraph G ∧ InFamilyF3Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) :=
  Iff.rfl
@[simp, grind =] theorem mem_familyF4_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ∈ familyF4 V ↔
      IsChemicalGraph G ∧ InFamilyF4Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) :=
  Iff.rfl
@[simp, grind =] theorem mem_familyF5_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ∈ familyF5 V ↔
      IsChemicalGraph G ∧ InFamilyF5Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) :=
  Iff.rfl
@[simp, grind =] theorem mem_familyF6_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ∈ familyF6 V ↔
      IsChemicalGraph G ∧ InFamilyF6Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) :=
  Iff.rfl
@[simp, grind =] theorem mem_familyF7_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ∈ familyF7 V ↔
      IsChemicalGraph G ∧ InFamilyF7Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) :=
  Iff.rfl
@[simp, grind =] theorem mem_familyF8_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ∈ familyF8 V ↔
      IsChemicalGraph G ∧ InFamilyF8Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) :=
  Iff.rfl
@[simp, grind =] theorem mem_familyF9_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ∈ familyF9 V ↔
      IsChemicalGraph G ∧ InFamilyF9Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) :=
  Iff.rfl
@[simp, grind =] theorem mem_familyF10_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ∈ familyF10 V ↔
      IsChemicalGraph G ∧ InFamilyF10Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) :=
  Iff.rfl
@[simp, grind =] theorem mem_familyF11_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ∈ familyF11 V ↔
      IsChemicalGraph G ∧ InFamilyF11Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) :=
  Iff.rfl
@[simp, grind =] theorem mem_familyF12_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ∈ familyF12 V ↔
      IsChemicalGraph G ∧ InFamilyF12Counts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) :=
  Iff.rfl
@[simp, grind =] theorem mem_aZagrebMaxFamily_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G ∈ aZagrebMaxFamily V ↔
      IsChemicalGraph G ∧ InAZagrebMaxCounts (Fintype.card V) G.edgeSet.ncard (edgeCounts G) :=
  Iff.rfl

/-! ### 3. Graph-Isomorphism Invariance -/

/-- Graph isomorphisms preserve membership in `familyF1`. -/
theorem Iso.mem_familyF1_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G ∈ familyF1 V ↔ H ∈ familyF1 W := by
  simp only [Papers.arxiv_2501_02246.mem_familyF1_iff, Iso.isChemicalGraph_iff e,
    Fintype.card_congr e.toEquiv, Iso.ncard_edgeSet_eq e, Iso.edgeCounts_eq e]

/-- Graph isomorphisms preserve membership in `familyF2`. -/
theorem Iso.mem_familyF2_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G ∈ familyF2 V ↔ H ∈ familyF2 W := by
  simp only [Papers.arxiv_2501_02246.mem_familyF2_iff, Iso.isChemicalGraph_iff e,
    Fintype.card_congr e.toEquiv, Iso.ncard_edgeSet_eq e, Iso.edgeCounts_eq e]

/-- Graph isomorphisms preserve membership in `familyF3`. -/
theorem Iso.mem_familyF3_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G ∈ familyF3 V ↔ H ∈ familyF3 W := by
  simp only [Papers.arxiv_2501_02246.mem_familyF3_iff, Iso.isChemicalGraph_iff e,
    Fintype.card_congr e.toEquiv, Iso.ncard_edgeSet_eq e, Iso.edgeCounts_eq e]

/-- Graph isomorphisms preserve membership in `familyF4`. -/
theorem Iso.mem_familyF4_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G ∈ familyF4 V ↔ H ∈ familyF4 W := by
  simp only [Papers.arxiv_2501_02246.mem_familyF4_iff, Iso.isChemicalGraph_iff e,
    Fintype.card_congr e.toEquiv, Iso.ncard_edgeSet_eq e, Iso.edgeCounts_eq e]

/-- Graph isomorphisms preserve membership in `familyF5`. -/
theorem Iso.mem_familyF5_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G ∈ familyF5 V ↔ H ∈ familyF5 W := by
  simp only [Papers.arxiv_2501_02246.mem_familyF5_iff, Iso.isChemicalGraph_iff e,
    Fintype.card_congr e.toEquiv, Iso.ncard_edgeSet_eq e, Iso.edgeCounts_eq e]

/-- Graph isomorphisms preserve membership in `familyF6`. -/
theorem Iso.mem_familyF6_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G ∈ familyF6 V ↔ H ∈ familyF6 W := by
  simp only [Papers.arxiv_2501_02246.mem_familyF6_iff, Iso.isChemicalGraph_iff e,
    Fintype.card_congr e.toEquiv, Iso.ncard_edgeSet_eq e, Iso.edgeCounts_eq e]

/-- Graph isomorphisms preserve membership in `familyF7`. -/
theorem Iso.mem_familyF7_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G ∈ familyF7 V ↔ H ∈ familyF7 W := by
  simp only [Papers.arxiv_2501_02246.mem_familyF7_iff, Iso.isChemicalGraph_iff e,
    Fintype.card_congr e.toEquiv, Iso.ncard_edgeSet_eq e, Iso.edgeCounts_eq e]

/-- Graph isomorphisms preserve membership in `familyF8`. -/
theorem Iso.mem_familyF8_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G ∈ familyF8 V ↔ H ∈ familyF8 W := by
  simp only [Papers.arxiv_2501_02246.mem_familyF8_iff, Iso.isChemicalGraph_iff e,
    Fintype.card_congr e.toEquiv, Iso.ncard_edgeSet_eq e, Iso.edgeCounts_eq e]

/-- Graph isomorphisms preserve membership in `familyF9`. -/
theorem Iso.mem_familyF9_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G ∈ familyF9 V ↔ H ∈ familyF9 W := by
  simp only [Papers.arxiv_2501_02246.mem_familyF9_iff, Iso.isChemicalGraph_iff e,
    Fintype.card_congr e.toEquiv, Iso.ncard_edgeSet_eq e, Iso.edgeCounts_eq e]

/-- Graph isomorphisms preserve membership in `familyF10`. -/
theorem Iso.mem_familyF10_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G ∈ familyF10 V ↔ H ∈ familyF10 W := by
  simp only [Papers.arxiv_2501_02246.mem_familyF10_iff, Iso.isChemicalGraph_iff e,
    Fintype.card_congr e.toEquiv, Iso.ncard_edgeSet_eq e, Iso.edgeCounts_eq e]

/-- Graph isomorphisms preserve membership in `familyF11`. -/
theorem Iso.mem_familyF11_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G ∈ familyF11 V ↔ H ∈ familyF11 W := by
  simp only [Papers.arxiv_2501_02246.mem_familyF11_iff, Iso.isChemicalGraph_iff e,
    Fintype.card_congr e.toEquiv, Iso.ncard_edgeSet_eq e, Iso.edgeCounts_eq e]

/-- Graph isomorphisms preserve membership in `familyF12`. -/
theorem Iso.mem_familyF12_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G ∈ familyF12 V ↔ H ∈ familyF12 W := by
  simp only [Papers.arxiv_2501_02246.mem_familyF12_iff, Iso.isChemicalGraph_iff e,
    Fintype.card_congr e.toEquiv, Iso.ncard_edgeSet_eq e, Iso.edgeCounts_eq e]

/-- Graph isomorphisms preserve membership in `aZagrebMaxFamily`. -/
theorem Iso.mem_aZagrebMaxFamily_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G ∈ aZagrebMaxFamily V ↔ H ∈ aZagrebMaxFamily W := by
  simp only [Papers.arxiv_2501_02246.mem_aZagrebMaxFamily_iff, Iso.isChemicalGraph_iff e,
    Fintype.card_congr e.toEquiv, Iso.ncard_edgeSet_eq e, Iso.edgeCounts_eq e]

end Papers.arxiv_2501_02246
