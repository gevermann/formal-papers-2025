module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 321 with symmetric and minus-antipodal shadings",
   arXiv:2501.00357 (v3), https://arxiv.org/abs/2501.00357. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.MeshPattern.Symmetry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symmetric and Minus-Antipodal `(123, 321)` Mesh Pattern Pairs and Generating Polynomials

Pattern catalog, shading-class verifications, introductory witnesses, auxiliary short patterns,
truncated generating-polynomial bridges, boxed-corner conjecture identification, and small-`n`
benchmarks for Shuzhen Lv and Philip B. Zhang, *"Joint equidistributions of mesh patterns 123 and
321 with symmetric and minus-antipodal shadings"* (`arXiv:2501.00357v3`,
`mesh_pattern_123_321-v3.tex`).

## Main declarations

- `Papers.arxiv_2501_00357.introExamplePat`, `Papers.arxiv_2501_00357.pairOfBoxes`,
  `Papers.arxiv_2501_00357.symBoxes`, `Papers.arxiv_2501_00357.symPair`,
  `Papers.arxiv_2501_00357.pairS1`..`pairS22`,
  `Papers.arxiv_2501_00357.isSymmetricShading_symPair`.
- `Papers.arxiv_2501_00357.antiBoxes`, `Papers.arxiv_2501_00357.antiPair`,
  `Papers.arxiv_2501_00357.pairA1`..`pairA36`, `Papers.arxiv_2501_00357.table2Perm`,
  `Papers.arxiv_2501_00357.table2AntiPair`,
  `Papers.arxiv_2501_00357.isMinusAntipodalShading_antiPair`.
- `Papers.arxiv_2501_00357.tildePat1`, `Papers.arxiv_2501_00357.tildePat2`,
  `Papers.arxiv_2501_00357.tildePat1c`, `Papers.arxiv_2501_00357.patOneBox00`,
  `Papers.arxiv_2501_00357.patOneBoxBoth`, `Papers.arxiv_2501_00357.patOneBoxOffDiag`.
- `Papers.arxiv_2501_00357.jointOccSet`, `Papers.arxiv_2501_00357.jointPairPoly`,
  `Papers.arxiv_2501_00357.jointPairPoly_eq_jointGenPoly`,
  `Papers.arxiv_2501_00357.univarPoly`, `Papers.arxiv_2501_00357.univarPoly_eq_univarGenPoly`,
  `Papers.arxiv_2501_00357.evalYOne_jointPairPoly_eq_univarPoly`,
  `Papers.arxiv_2501_00357.boxedCornerJointConjecture_iff_pairS21_pairS22`.

## Source correspondence

Corresponds to `mesh_pattern_123_321-v3.tex` (`arXiv:2501.00357v3`):
- Section 1 (lines 139–463) and Subsection 2.1 (lines 471–510): `introExamplePat`,
  `perm23154`, `perm14325`, `introExamplePat_dihedral_chain`, `jointOccSet`, `jointPairPoly`.
- Table 1 (lines 321–378) and Conjecture 2 (lines 959–961): `pairS1`..`pairS22`, `symPair`,
  `isSymmetricShading_symPair`, `boxedCornerJointConjecture_iff_pairS21_pairS22`.
- Table 2 (lines 380–453) and Corollary 8 (lines 1476–1489): `pairA1`..`pairA36`, `antiPair`,
  `table2Perm`, `table2AntiPair`, `tildePat1`, `tildePat2`, `tildePat1c`, `univarPoly`,
  `evalYOne_jointPairPoly_eq_univarPoly`.

## Formalization Notes

None. (Table 2 permutes 12 labels among `A2`..`A16` relative to Section 3.1's column order and
repeats `(3, 2)` in `A22` and `(2, 1)` in `A35`; `antiPair` uses Section 3.1's canonical order.)
-/

public section

namespace Papers.arxiv_2501_00357

open Combinatorics

/-! ### Introductory mesh-pattern example -/

/-- Mesh pattern `(123, {(0, 0), (1, 2), (2, 1), (3, 1)})`. -/
@[expose] def introExamplePat : MeshPattern :=
  MeshPattern.ofBoxes PatternPerm.perm123 [(0, 0), (1, 2), (2, 1), (3, 1)] (by decide)
theorem introExamplePat_def : introExamplePat =
    MeshPattern.ofBoxes PatternPerm.perm123 [(0, 0), (1, 2), (2, 1), (3, 1)] (by decide) := rfl
theorem introExamplePat_eq_example123Mesh : introExamplePat = MeshPattern.example123Mesh := rfl
@[simp, grind =] theorem pattern_introExamplePat :
    introExamplePat.pattern = PatternPerm.perm123 := rfl
@[grind =] theorem size_pattern_introExamplePat : introExamplePat.pattern.size = 3 := rfl
@[simp, grind =] theorem mem_shaded_introExamplePat (c : Fin 4 × Fin 4) :
    c ∈ introExamplePat.shaded ↔
      (c.1.val, c.2.val) ∈ ([(0, 0), (1, 2), (2, 1), (3, 1)] : List (ℕ × ℕ)) :=
  MeshPattern.mem_shaded_ofBoxes PatternPerm.perm123 [(0, 0), (1, 2), (2, 1), (3, 1)]
    (by decide) c

/-- The length-`5` permutation `23154` in `Equiv.Perm (Fin 5)`. -/
@[expose] def perm23154 : Equiv.Perm (Fin 5) :=
  (PatternPerm.ofList [2, 3, 1, 5, 4] (by decide) (by decide) (by decide)).perm
/-- The length-`5` permutation `14325` in `Equiv.Perm (Fin 5)`. -/
@[expose] def perm14325 : Equiv.Perm (Fin 5) :=
  (PatternPerm.ofList [1, 4, 3, 2, 5] (by decide) (by decide) (by decide)).perm
theorem perm23154_def : perm23154 =
    (PatternPerm.ofList [2, 3, 1, 5, 4] (by decide) (by decide) (by decide)).perm := rfl
theorem perm14325_def : perm14325 =
    (PatternPerm.ofList [1, 4, 3, 2, 5] (by decide) (by decide) (by decide)).perm := rfl
/-- The permutation `23154` contains `2` occurrences of `introExamplePat`. -/
theorem meshCount_introExamplePat_perm23154 : perm23154.meshCount introExamplePat = 2 := by decide
/-- The permutation `14325` has `3` classical `123` occurrences and avoids `introExamplePat`. -/
theorem meshCount_introExamplePat_perm14325 :
    perm14325.meshCount (MeshPattern.classical PatternPerm.perm123) = 3 ∧
      perm14325.meshCount introExamplePat = 0 ∧ perm14325.AvoidsMesh introExamplePat := by decide
/-- Dihedral chain `p ↦ p^c ↦ (p^c)^r ↦ ((p^c)^r)^i` evaluated on `introExamplePat`. -/
theorem introExamplePat_dihedral_chain :
    introExamplePat.complement =
      MeshPattern.ofBoxes PatternPerm.perm321 [(0, 3), (1, 1), (2, 2), (3, 2)] (by decide) ∧
    introExamplePat.complement.reverse =
      MeshPattern.ofBoxes PatternPerm.perm123 [(0, 2), (1, 2), (2, 1), (3, 3)] (by decide) ∧
    introExamplePat.complement.reverse.inv =
      MeshPattern.ofBoxes PatternPerm.perm123 [(2, 0), (1, 2), (2, 1), (3, 3)] (by decide) := by
  have hcr : introExamplePat.complement.reverse =
      MeshPattern.ofBoxes PatternPerm.perm123 [(0, 2), (1, 2), (2, 1), (3, 3)] (by decide) :=
    MeshPattern.eq_of_pattern_eq (by decide) (by decide)
  exact ⟨by decide, hcr, by rw [hcr]; decide⟩

/-! ### Shared `(123, 321)` pair constructor -/

/-- Construct the pair `((123, R), (321, R))` of length-`3` mesh patterns sharing `boxes`. -/
@[expose] def pairOfBoxes (boxes : List (ℕ × ℕ)) (h : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3) :
    MeshPattern × MeshPattern :=
  (MeshPattern.ofBoxes PatternPerm.perm123 boxes h,
   MeshPattern.ofBoxes PatternPerm.perm321 boxes h)
theorem pairOfBoxes_def (boxes : List (ℕ × ℕ)) (h : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3) :
    pairOfBoxes boxes h = (MeshPattern.ofBoxes PatternPerm.perm123 boxes h,
      MeshPattern.ofBoxes PatternPerm.perm321 boxes h) := rfl
@[simp, grind =] theorem fst_pairOfBoxes (boxes : List (ℕ × ℕ))
    (h : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3) :
    (pairOfBoxes boxes h).1 = MeshPattern.ofBoxes PatternPerm.perm123 boxes h := rfl
@[simp, grind =] theorem snd_pairOfBoxes (boxes : List (ℕ × ℕ))
    (h : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3) :
    (pairOfBoxes boxes h).2 = MeshPattern.ofBoxes PatternPerm.perm321 boxes h := rfl
/-- Both components of `pairOfBoxes` have identical shaded-box finsets in `Fin 4 × Fin 4`. -/
theorem shaded_fst_pairOfBoxes_eq_snd (boxes : List (ℕ × ℕ))
    (h : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3) :
    (pairOfBoxes boxes h).1.shaded = (pairOfBoxes boxes h).2.shaded := rfl
@[grind =] theorem size_pattern_fst_pairOfBoxes (boxes : List (ℕ × ℕ))
    (h : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3) : (pairOfBoxes boxes h).1.pattern.size = 3 := rfl
@[grind =] theorem size_pattern_snd_pairOfBoxes (boxes : List (ℕ × ℕ))
    (h : ∀ b ∈ boxes, b.1 ≤ 3 ∧ b.2 ≤ 3) : (pairOfBoxes boxes h).2.pattern.size = 3 := rfl

/-! ### Symmetric shading pairs `pairS1`..`pairS22` and `symPair` -/

/-- 0-indexed shading box list for the `(i + 1)`-th symmetric `(123, 321)` pair `S1`..`S22`. -/
@[expose] def symBoxes (i : Fin 22) : List (ℕ × ℕ) :=
  match i.val with
  | 0 => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
          (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]
  | 1 => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 3),
          (2, 0), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]
  | 2 => [(0, 0), (0, 3), (1, 1), (1, 2), (2, 1), (2, 2), (3, 0), (3, 3)]
  | 3 => [(0, 0), (0, 3), (3, 0), (3, 3)]
  | 4 => [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3),
          (2, 0), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2)]
  | 5 => [(0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (2, 3), (3, 1), (3, 2)]
  | 6 => [(1, 1), (1, 2), (2, 1), (2, 2)]
  | 7 => []
  | 8 => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
          (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2)]
  | 9 => [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
          (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]
  | 10 => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
           (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]
  | 11 => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3),
           (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]
  | 12 => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 3),
           (2, 0), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]
  | 13 => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3),
           (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]
  | 14 => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 3),
           (2, 0), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]
  | 15 => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 3),
           (2, 0), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]
  | 16 => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 3),
           (2, 0), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2)]
  | 17 => [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 3),
           (2, 0), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]
  | 18 => [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
  | 19 => [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)]
  | 20 => [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 3)]
  | _ => [(0, 0), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)]

/-- Grid-coordinate bound `b.1 ≤ 3 ∧ b.2 ≤ 3` for every box in `symBoxes i`. -/
theorem symBoxes_bounds (i : Fin 22) : ∀ b ∈ symBoxes i, b.1 ≤ 3 ∧ b.2 ≤ 3 := by
  fin_cases i <;> decide

/-- Enumeration `Fin 22 → MeshPattern × MeshPattern` of the 22 symmetric `(123, 321)` pairs. -/
@[expose] def symPair (i : Fin 22) : MeshPattern × MeshPattern :=
  pairOfBoxes (symBoxes i) (symBoxes_bounds i)
theorem symPair_def (i : Fin 22) : symPair i = pairOfBoxes (symBoxes i) (symBoxes_bounds i) := rfl

/-- Symmetric pair `S1` (all 16 boxes). -/ @[expose] def pairS1 := symPair 0
/-- Symmetric pair `S2` (12 border boxes). -/ @[expose] def pairS2 := symPair 1
/-- Symmetric pair `S3` (4 corner and 4 central boxes). -/ @[expose] def pairS3 := symPair 2
/-- Symmetric pair `S4` (4 corner boxes). -/ @[expose] def pairS4 := symPair 3
/-- Symmetric pair `S5` (12 non-corner boxes). -/ @[expose] def pairS5 := symPair 4
/-- Symmetric pair `S6` (8 non-corner border boxes). -/ @[expose] def pairS6 := symPair 5
/-- Symmetric pair `S7` (4 central boxes). -/ @[expose] def pairS7 := symPair 6
/-- Symmetric pair `S8` (unshaded classical pair). -/ @[expose] def pairS8 := symPair 7
/-- Symmetric pair `S9` (all except `(3, 3)`). -/ @[expose] def pairS9 := symPair 8
/-- Symmetric pair `S10` (all except `(0, 0)`). -/ @[expose] def pairS10 := symPair 9
/-- Symmetric pair `S11` (all except `(2, 2)`). -/ @[expose] def pairS11 := symPair 10
/-- Symmetric pair `S12` (all except `(1, 1)`). -/ @[expose] def pairS12 := symPair 11
/-- Symmetric pair `S13` (all except `(1, 2), (2, 1)`). -/ @[expose] def pairS13 := symPair 12
/-- Symmetric pair `S14` (all except `(1, 1), (2, 2)`). -/ @[expose] def pairS14 := symPair 13
/-- Symmetric pair `S15` (13 boxes). -/ @[expose] def pairS15 := symPair 14
/-- Symmetric pair `S16` (13 boxes). -/ @[expose] def pairS16 := symPair 15
/-- Symmetric pair `S17` (13 boxes). -/ @[expose] def pairS17 := symPair 16
/-- Symmetric pair `S18` (13 boxes). -/ @[expose] def pairS18 := symPair 17
/-- Symmetric pair `S19` (`{0, 1, 2}²`). -/ @[expose] def pairS19 := symPair 18
/-- Symmetric pair `S20` (`{1, 2, 3}²`). -/ @[expose] def pairS20 := symPair 19
/-- Symmetric pair `S21` (`{0, 1, 2}² ∪ {(3, 3)}`). -/ @[expose] def pairS21 := symPair 20
/-- Symmetric pair `S22` (`{(0, 0)} ∪ {1, 2, 3}²`). -/ @[expose] def pairS22 := symPair 21

theorem pairS1_def : pairS1 = symPair 0 := rfl
theorem pairS2_def : pairS2 = symPair 1 := rfl
theorem pairS3_def : pairS3 = symPair 2 := rfl
theorem pairS4_def : pairS4 = symPair 3 := rfl
theorem pairS5_def : pairS5 = symPair 4 := rfl
theorem pairS6_def : pairS6 = symPair 5 := rfl
theorem pairS7_def : pairS7 = symPair 6 := rfl
theorem pairS8_def : pairS8 = symPair 7 := rfl
theorem pairS9_def : pairS9 = symPair 8 := rfl
theorem pairS10_def : pairS10 = symPair 9 := rfl
theorem pairS11_def : pairS11 = symPair 10 := rfl
theorem pairS12_def : pairS12 = symPair 11 := rfl
theorem pairS13_def : pairS13 = symPair 12 := rfl
theorem pairS14_def : pairS14 = symPair 13 := rfl
theorem pairS15_def : pairS15 = symPair 14 := rfl
theorem pairS16_def : pairS16 = symPair 15 := rfl
theorem pairS17_def : pairS17 = symPair 16 := rfl
theorem pairS18_def : pairS18 = symPair 17 := rfl
theorem pairS19_def : pairS19 = symPair 18 := rfl
theorem pairS20_def : pairS20 = symPair 19 := rfl
theorem pairS21_def : pairS21 = symPair 20 := rfl
theorem pairS22_def : pairS22 = symPair 21 := rfl

/-- `List.ofFn symPair` enumerates `[pairS1, ..., pairS22]` in order. -/
theorem ofFn_symPair : List.ofFn symPair =
    [pairS1, pairS2, pairS3, pairS4, pairS5, pairS6, pairS7, pairS8, pairS9, pairS10, pairS11,
     pairS12, pairS13, pairS14, pairS15, pairS16, pairS17, pairS18, pairS19, pairS20, pairS21,
     pairS22] := rfl
@[simp, grind =] theorem pattern_fst_symPair (i : Fin 22) :
    (symPair i).1.pattern = PatternPerm.perm123 := rfl
@[simp, grind =] theorem pattern_snd_symPair (i : Fin 22) :
    (symPair i).2.pattern = PatternPerm.perm321 := rfl
@[grind =] theorem size_pattern_fst_symPair (i : Fin 22) : (symPair i).1.pattern.size = 3 := rfl
@[grind =] theorem size_pattern_snd_symPair (i : Fin 22) : (symPair i).2.pattern.size = 3 := rfl
theorem shaded_fst_symPair_eq_snd (i : Fin 22) :
    (symPair i).1.shaded = (symPair i).2.shaded := rfl
@[simp, grind =] theorem mem_shaded_fst_symPair (i : Fin 22) (c : Fin 4 × Fin 4) :
    c ∈ (symPair i).1.shaded ↔ (c.1.val, c.2.val) ∈ symBoxes i :=
  MeshPattern.mem_shaded_ofBoxes PatternPerm.perm123 (symBoxes i) (symBoxes_bounds i) c
@[simp, grind =] theorem mem_shaded_snd_symPair (i : Fin 22) (c : Fin 4 × Fin 4) :
    c ∈ (symPair i).2.shaded ↔ (c.1.val, c.2.val) ∈ symBoxes i :=
  MeshPattern.mem_shaded_ofBoxes PatternPerm.perm321 (symBoxes i) (symBoxes_bounds i) c
/-- Every pair `symPair i` (`S1`..`S22`) has symmetric shading on both components. -/
theorem isSymmetricShading_symPair (i : Fin 22) :
    (symPair i).1.IsSymmetricShading ∧ (symPair i).2.IsSymmetricShading := by
  fin_cases i <;> decide
theorem isSymmetricShading_fst_symPair (i : Fin 22) : (symPair i).1.IsSymmetricShading :=
  (isSymmetricShading_symPair i).1
theorem isSymmetricShading_snd_symPair (i : Fin 22) : (symPair i).2.IsSymmetricShading :=
  (isSymmetricShading_symPair i).2

/-! ### Minus-antipodal shading pairs `pairA1`..`pairA36`, `antiPair`, and `table2AntiPair` -/

/-- 0-indexed shading box list for the `(i + 1)`-th minus-antipodal pair `A1`..`A36`. -/
@[expose] def antiBoxes (i : Fin 36) : List (ℕ × ℕ) :=
  match i.val with
  | 0 => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (3, 1), (3, 2)]
  | 1 => [(0, 1), (0, 2), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3)]
  | 2 => [(0, 0), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0)]
  | 3 => [(0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 2), (2, 3), (3, 3)]
  | 4 => [(0, 0), (0, 1), (0, 2), (0, 3), (2, 1), (2, 2), (3, 1), (3, 2)]
  | 5 => [(0, 1), (0, 2), (1, 1), (1, 2), (3, 0), (3, 1), (3, 2), (3, 3)]
  | 6 => [(0, 0), (1, 0), (1, 2), (1, 3), (2, 0), (2, 2), (2, 3), (3, 0)]
  | 7 => [(0, 3), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 3), (3, 3)]
  | 8 => [(1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 3), (3, 0), (3, 3)]
  | 9 => [(0, 0), (0, 3), (1, 0), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3)]
  | 10 => [(0, 1), (0, 2), (0, 3), (1, 1), (2, 1), (3, 1), (3, 2), (3, 3)]
  | 11 => [(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (3, 0), (3, 1), (3, 2)]
  | 12 => [(0, 0), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 3)]
  | 13 => [(1, 0), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 3)]
  | 14 => [(0, 0), (0, 1), (0, 2), (1, 1), (2, 1), (3, 0), (3, 1), (3, 2)]
  | 15 => [(0, 1), (0, 2), (0, 3), (1, 2), (2, 2), (3, 1), (3, 2), (3, 3)]
  | 16 => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (2, 1), (3, 1), (3, 2)]
  | 17 => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (2, 2), (3, 1), (3, 2)]
  | 18 => [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 3), (3, 0)]
  | 19 => [(0, 0), (1, 0), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0)]
  | 20 => [(0, 1), (0, 2), (1, 1), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3)]
  | 21 => [(0, 1), (0, 2), (1, 2), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3)]
  | 22 => [(0, 3), (1, 0), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 3)]
  | 23 => [(0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 3), (3, 3)]
  | 24 => [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (3, 0), (3, 1), (3, 2)]
  | 25 => [(1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0), (3, 3)]
  | 26 => [(0, 1), (0, 2), (0, 3), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3)]
  | 27 => [(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (3, 1), (3, 2), (3, 3)]
  | 28 => [(0, 0), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 2), (2, 3)]
  | 29 => [(0, 0), (0, 3), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 3)]
  | 30 => [(1, 0), (1, 2), (1, 3), (2, 0), (2, 2), (2, 3), (3, 0), (3, 3)]
  | 31 => [(0, 0), (0, 1), (0, 2), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)]
  | 32 => [(0, 2), (1, 0), (1, 1), (1, 2), (2, 2), (3, 0), (3, 1), (3, 2)]
  | 33 => [(0, 1), (0, 2), (0, 3), (1, 1), (2, 1), (2, 2), (2, 3), (3, 1)]
  | 34 => [(0, 1), (0, 3), (1, 1), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3)]
  | _ => [(1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 2), (3, 0), (3, 2)]

/-- Grid-coordinate bound `b.1 ≤ 3 ∧ b.2 ≤ 3` for every box in `antiBoxes i`. -/
theorem antiBoxes_bounds (i : Fin 36) : ∀ b ∈ antiBoxes i, b.1 ≤ 3 ∧ b.2 ≤ 3 := by
  fin_cases i <;> decide
/-- Enumeration `Fin 36 → MeshPattern × MeshPattern` of the 36 minus-antipodal pairs. -/
@[expose] def antiPair (i : Fin 36) : MeshPattern × MeshPattern :=
  pairOfBoxes (antiBoxes i) (antiBoxes_bounds i)
theorem antiPair_def (i : Fin 36) : antiPair i = pairOfBoxes (antiBoxes i) (antiBoxes_bounds i) :=
  rfl

/-- Minus-antipodal `(123, 321)` pair `A1`. -/ @[expose] def pairA1 := antiPair 0
/-- Minus-antipodal `(123, 321)` pair `A2`. -/ @[expose] def pairA2 := antiPair 1
/-- Minus-antipodal `(123, 321)` pair `A3`. -/ @[expose] def pairA3 := antiPair 2
/-- Minus-antipodal `(123, 321)` pair `A4`. -/ @[expose] def pairA4 := antiPair 3
/-- Minus-antipodal `(123, 321)` pair `A5`. -/ @[expose] def pairA5 := antiPair 4
/-- Minus-antipodal `(123, 321)` pair `A6`. -/ @[expose] def pairA6 := antiPair 5
/-- Minus-antipodal `(123, 321)` pair `A7`. -/ @[expose] def pairA7 := antiPair 6
/-- Minus-antipodal `(123, 321)` pair `A8`. -/ @[expose] def pairA8 := antiPair 7
/-- Minus-antipodal `(123, 321)` pair `A9`. -/ @[expose] def pairA9 := antiPair 8
/-- Minus-antipodal `(123, 321)` pair `A10`. -/ @[expose] def pairA10 := antiPair 9
/-- Minus-antipodal `(123, 321)` pair `A11`. -/ @[expose] def pairA11 := antiPair 10
/-- Minus-antipodal `(123, 321)` pair `A12`. -/ @[expose] def pairA12 := antiPair 11
/-- Minus-antipodal `(123, 321)` pair `A13`. -/ @[expose] def pairA13 := antiPair 12
/-- Minus-antipodal `(123, 321)` pair `A14`. -/ @[expose] def pairA14 := antiPair 13
/-- Minus-antipodal `(123, 321)` pair `A15`. -/ @[expose] def pairA15 := antiPair 14
/-- Minus-antipodal `(123, 321)` pair `A16`. -/ @[expose] def pairA16 := antiPair 15
/-- Minus-antipodal `(123, 321)` pair `A17`. -/ @[expose] def pairA17 := antiPair 16
/-- Minus-antipodal `(123, 321)` pair `A18`. -/ @[expose] def pairA18 := antiPair 17
/-- Minus-antipodal `(123, 321)` pair `A19`. -/ @[expose] def pairA19 := antiPair 18
/-- Minus-antipodal `(123, 321)` pair `A20`. -/ @[expose] def pairA20 := antiPair 19
/-- Minus-antipodal `(123, 321)` pair `A21`. -/ @[expose] def pairA21 := antiPair 20
/-- Minus-antipodal `(123, 321)` pair `A22`. -/ @[expose] def pairA22 := antiPair 21
/-- Minus-antipodal `(123, 321)` pair `A23`. -/ @[expose] def pairA23 := antiPair 22
/-- Minus-antipodal `(123, 321)` pair `A24`. -/ @[expose] def pairA24 := antiPair 23
/-- Minus-antipodal `(123, 321)` pair `A25`. -/ @[expose] def pairA25 := antiPair 24
/-- Minus-antipodal `(123, 321)` pair `A26`. -/ @[expose] def pairA26 := antiPair 25
/-- Minus-antipodal `(123, 321)` pair `A27`. -/ @[expose] def pairA27 := antiPair 26
/-- Minus-antipodal `(123, 321)` pair `A28`. -/ @[expose] def pairA28 := antiPair 27
/-- Minus-antipodal `(123, 321)` pair `A29`. -/ @[expose] def pairA29 := antiPair 28
/-- Minus-antipodal `(123, 321)` pair `A30`. -/ @[expose] def pairA30 := antiPair 29
/-- Minus-antipodal `(123, 321)` pair `A31`. -/ @[expose] def pairA31 := antiPair 30
/-- Minus-antipodal `(123, 321)` pair `A32`. -/ @[expose] def pairA32 := antiPair 31
/-- Minus-antipodal `(123, 321)` pair `A33`. -/ @[expose] def pairA33 := antiPair 32
/-- Minus-antipodal `(123, 321)` pair `A34`. -/ @[expose] def pairA34 := antiPair 33
/-- Minus-antipodal `(123, 321)` pair `A35`. -/ @[expose] def pairA35 := antiPair 34
/-- Minus-antipodal `(123, 321)` pair `A36`. -/ @[expose] def pairA36 := antiPair 35

theorem pairA1_def : pairA1 = antiPair 0 := rfl
theorem pairA2_def : pairA2 = antiPair 1 := rfl
theorem pairA3_def : pairA3 = antiPair 2 := rfl
theorem pairA4_def : pairA4 = antiPair 3 := rfl
theorem pairA5_def : pairA5 = antiPair 4 := rfl
theorem pairA6_def : pairA6 = antiPair 5 := rfl
theorem pairA7_def : pairA7 = antiPair 6 := rfl
theorem pairA8_def : pairA8 = antiPair 7 := rfl
theorem pairA9_def : pairA9 = antiPair 8 := rfl
theorem pairA10_def : pairA10 = antiPair 9 := rfl
theorem pairA11_def : pairA11 = antiPair 10 := rfl
theorem pairA12_def : pairA12 = antiPair 11 := rfl
theorem pairA13_def : pairA13 = antiPair 12 := rfl
theorem pairA14_def : pairA14 = antiPair 13 := rfl
theorem pairA15_def : pairA15 = antiPair 14 := rfl
theorem pairA16_def : pairA16 = antiPair 15 := rfl
theorem pairA17_def : pairA17 = antiPair 16 := rfl
theorem pairA18_def : pairA18 = antiPair 17 := rfl
theorem pairA19_def : pairA19 = antiPair 18 := rfl
theorem pairA20_def : pairA20 = antiPair 19 := rfl
theorem pairA21_def : pairA21 = antiPair 20 := rfl
theorem pairA22_def : pairA22 = antiPair 21 := rfl
theorem pairA23_def : pairA23 = antiPair 22 := rfl
theorem pairA24_def : pairA24 = antiPair 23 := rfl
theorem pairA25_def : pairA25 = antiPair 24 := rfl
theorem pairA26_def : pairA26 = antiPair 25 := rfl
theorem pairA27_def : pairA27 = antiPair 26 := rfl
theorem pairA28_def : pairA28 = antiPair 27 := rfl
theorem pairA29_def : pairA29 = antiPair 28 := rfl
theorem pairA30_def : pairA30 = antiPair 29 := rfl
theorem pairA31_def : pairA31 = antiPair 30 := rfl
theorem pairA32_def : pairA32 = antiPair 31 := rfl
theorem pairA33_def : pairA33 = antiPair 32 := rfl
theorem pairA34_def : pairA34 = antiPair 33 := rfl
theorem pairA35_def : pairA35 = antiPair 34 := rfl
theorem pairA36_def : pairA36 = antiPair 35 := rfl

/-- `List.ofFn antiPair` enumerates `[pairA1, ..., pairA36]` in canonical order. -/
theorem ofFn_antiPair : List.ofFn antiPair =
    [pairA1, pairA2, pairA3, pairA4, pairA5, pairA6, pairA7, pairA8, pairA9, pairA10, pairA11,
     pairA12, pairA13, pairA14, pairA15, pairA16, pairA17, pairA18, pairA19, pairA20, pairA21,
     pairA22, pairA23, pairA24, pairA25, pairA26, pairA27, pairA28, pairA29, pairA30, pairA31,
     pairA32, pairA33, pairA34, pairA35, pairA36] := rfl
@[simp, grind =] theorem pattern_fst_antiPair (i : Fin 36) :
    (antiPair i).1.pattern = PatternPerm.perm123 := rfl
@[simp, grind =] theorem pattern_snd_antiPair (i : Fin 36) :
    (antiPair i).2.pattern = PatternPerm.perm321 := rfl
@[grind =] theorem size_pattern_fst_antiPair (i : Fin 36) : (antiPair i).1.pattern.size = 3 := rfl
@[grind =] theorem size_pattern_snd_antiPair (i : Fin 36) : (antiPair i).2.pattern.size = 3 := rfl
theorem shaded_fst_antiPair_eq_snd (i : Fin 36) :
    (antiPair i).1.shaded = (antiPair i).2.shaded := rfl
@[simp, grind =] theorem mem_shaded_fst_antiPair (i : Fin 36) (c : Fin 4 × Fin 4) :
    c ∈ (antiPair i).1.shaded ↔ (c.1.val, c.2.val) ∈ antiBoxes i :=
  MeshPattern.mem_shaded_ofBoxes PatternPerm.perm123 (antiBoxes i) (antiBoxes_bounds i) c
@[simp, grind =] theorem mem_shaded_snd_antiPair (i : Fin 36) (c : Fin 4 × Fin 4) :
    c ∈ (antiPair i).2.shaded ↔ (c.1.val, c.2.val) ∈ antiBoxes i :=
  MeshPattern.mem_shaded_ofBoxes PatternPerm.perm321 (antiBoxes i) (antiBoxes_bounds i) c
/-- Every pair `antiPair i` (`A1`..`A36`) has minus-antipodal shading on both components. -/
theorem isMinusAntipodalShading_antiPair (i : Fin 36) :
    (antiPair i).1.IsMinusAntipodalShading ∧ (antiPair i).2.IsMinusAntipodalShading := by
  fin_cases i <;> decide
theorem isMinusAntipodalShading_fst_antiPair (i : Fin 36) :
    (antiPair i).1.IsMinusAntipodalShading := (isMinusAntipodalShading_antiPair i).1
theorem isMinusAntipodalShading_snd_antiPair (i : Fin 36) :
    (antiPair i).2.IsMinusAntipodalShading := (isMinusAntipodalShading_antiPair i).2

/-- Permutation of `Fin 36` relating the summary-table label order to `antiPair`. -/
@[expose] def table2Perm : Equiv.Perm (Fin 36) where
  toFun i := match i.val with
    | 1 => 2 | 2 => 1 | 5 => 6 | 6 => 5 | 8 => 10 | 9 => 11 | 10 => 9 | 11 => 8
    | 12 => 14 | 13 => 12 | 14 => 15 | 15 => 13 | _ => i
  invFun i := match i.val with
    | 1 => 2 | 2 => 1 | 5 => 6 | 6 => 5 | 8 => 11 | 9 => 10 | 10 => 8 | 11 => 9
    | 12 => 13 | 13 => 15 | 14 => 12 | 15 => 14 | _ => i
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
/-- Enumeration `Fin 36 → MeshPattern × MeshPattern` of `antiPair` permuted by `table2Perm`. -/
@[expose] def table2AntiPair (i : Fin 36) : MeshPattern × MeshPattern := antiPair (table2Perm i)
theorem table2AntiPair_def (i : Fin 36) : table2AntiPair i = antiPair (table2Perm i) := rfl
theorem antiPair_eq_table2AntiPair_symm (i : Fin 36) :
    antiPair i = table2AntiPair (table2Perm.symm i) := by
  rw [table2AntiPair_def, Equiv.apply_symm_apply]
/-- `table2AntiPair` and `antiPair` enumerate the exact same finite set of 36 pattern pairs. -/
theorem image_univ_table2AntiPair :
    Finset.univ.image table2AntiPair = Finset.univ.image antiPair := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, table2AntiPair_def]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨table2Perm i, hi⟩,
    fun ⟨j, hj⟩ ↦ ⟨table2Perm.symm j, by rwa [Equiv.apply_symm_apply]⟩⟩
/-- Explicit 36-element list enumerated by `table2AntiPair`. -/
theorem ofFn_table2AntiPair : List.ofFn table2AntiPair =
    [pairA1, pairA3, pairA2, pairA4, pairA5, pairA7, pairA6, pairA8, pairA11, pairA12, pairA10,
     pairA9, pairA15, pairA13, pairA16, pairA14, pairA17, pairA18, pairA19, pairA20, pairA21,
     pairA22, pairA23, pairA24, pairA25, pairA26, pairA27, pairA28, pairA29, pairA30, pairA31,
     pairA32, pairA33, pairA34, pairA35, pairA36] := rfl
/-- Every pair in `table2AntiPair` has minus-antipodal shading on both components. -/
theorem isMinusAntipodalShading_table2AntiPair (i : Fin 36) :
    (table2AntiPair i).1.IsMinusAntipodalShading ∧ (table2AntiPair i).2.IsMinusAntipodalShading :=
  isMinusAntipodalShading_antiPair (table2Perm i)

/-! ### Auxiliary short mesh patterns of lengths 1 and 2 -/

/-- Length-`2` mesh pattern `(12, {(0, 0), (1, 0), (2, 0), (2, 1)})`. -/
@[expose] def tildePat1 : MeshPattern :=
  MeshPattern.ofBoxes PatternPerm.perm12 [(0, 0), (1, 0), (2, 0), (2, 1)] (by decide)
/-- Length-`2` mesh pattern `(21, {(0, 1), (1, 1), (2, 1), (2, 2)})`. -/
@[expose] def tildePat2 : MeshPattern :=
  MeshPattern.ofBoxes PatternPerm.perm21 [(0, 1), (1, 1), (2, 1), (2, 2)] (by decide)
/-- Length-`2` mesh pattern `(12, {(0, 1), (1, 1), (2, 1), (2, 0)})`. -/
@[expose] def tildePat1c : MeshPattern :=
  MeshPattern.ofBoxes PatternPerm.perm12 [(0, 1), (1, 1), (2, 1), (2, 0)] (by decide)
/-- Length-`1` mesh pattern `(1, {(0, 0)})` (left-to-right minima). -/
@[expose] def patOneBox00 : MeshPattern :=
  MeshPattern.ofBoxes PatternPerm.perm1 [(0, 0)] (by decide)
/-- Length-`1` mesh pattern `(1, {(0, 0), (1, 1)})`. -/
@[expose] def patOneBoxBoth : MeshPattern :=
  MeshPattern.ofBoxes PatternPerm.perm1 [(0, 0), (1, 1)] (by decide)
/-- Length-`1` mesh pattern `(1, {(0, 1), (1, 0)})`. -/
@[expose] def patOneBoxOffDiag : MeshPattern :=
  MeshPattern.ofBoxes PatternPerm.perm1 [(0, 1), (1, 0)] (by decide)

theorem tildePat1_def : tildePat1 =
    MeshPattern.ofBoxes PatternPerm.perm12 [(0, 0), (1, 0), (2, 0), (2, 1)] (by decide) := rfl
theorem tildePat2_def : tildePat2 =
    MeshPattern.ofBoxes PatternPerm.perm21 [(0, 1), (1, 1), (2, 1), (2, 2)] (by decide) := rfl
theorem tildePat1c_def : tildePat1c =
    MeshPattern.ofBoxes PatternPerm.perm12 [(0, 1), (1, 1), (2, 1), (2, 0)] (by decide) := rfl
theorem patOneBox00_def :
    patOneBox00 = MeshPattern.ofBoxes PatternPerm.perm1 [(0, 0)] (by decide) := rfl
theorem patOneBoxBoth_def :
    patOneBoxBoth = MeshPattern.ofBoxes PatternPerm.perm1 [(0, 0), (1, 1)] (by decide) := rfl
theorem patOneBoxOffDiag_def :
    patOneBoxOffDiag = MeshPattern.ofBoxes PatternPerm.perm1 [(0, 1), (1, 0)] (by decide) := rfl
@[simp, grind =] theorem pattern_tildePat1 : tildePat1.pattern = PatternPerm.perm12 := rfl
@[simp, grind =] theorem pattern_tildePat2 : tildePat2.pattern = PatternPerm.perm21 := rfl
@[simp, grind =] theorem pattern_tildePat1c : tildePat1c.pattern = PatternPerm.perm12 := rfl
@[simp, grind =] theorem pattern_patOneBox00 : patOneBox00.pattern = PatternPerm.perm1 := rfl
@[simp, grind =] theorem pattern_patOneBoxBoth : patOneBoxBoth.pattern = PatternPerm.perm1 := rfl
@[simp, grind =] theorem pattern_patOneBoxOffDiag :
    patOneBoxOffDiag.pattern = PatternPerm.perm1 := rfl
@[grind =] theorem size_pattern_tildePat1 : tildePat1.pattern.size = 2 := rfl
@[grind =] theorem size_pattern_tildePat2 : tildePat2.pattern.size = 2 := rfl
@[grind =] theorem size_pattern_tildePat1c : tildePat1c.pattern.size = 2 := rfl
@[grind =] theorem size_pattern_patOneBox00 : patOneBox00.pattern.size = 1 := rfl
@[grind =] theorem size_pattern_patOneBoxBoth : patOneBoxBoth.pattern.size = 1 := rfl
@[grind =] theorem size_pattern_patOneBoxOffDiag : patOneBoxOffDiag.pattern.size = 1 := rfl
@[simp, grind =] theorem mem_shaded_tildePat1 (c : Fin 3 × Fin 3) : c ∈ tildePat1.shaded ↔
    (c.1.val, c.2.val) ∈ ([(0, 0), (1, 0), (2, 0), (2, 1)] : List (ℕ × ℕ)) :=
  MeshPattern.mem_shaded_ofBoxes PatternPerm.perm12 [(0, 0), (1, 0), (2, 0), (2, 1)] (by decide) c
@[simp, grind =] theorem mem_shaded_tildePat2 (c : Fin 3 × Fin 3) : c ∈ tildePat2.shaded ↔
    (c.1.val, c.2.val) ∈ ([(0, 1), (1, 1), (2, 1), (2, 2)] : List (ℕ × ℕ)) :=
  MeshPattern.mem_shaded_ofBoxes PatternPerm.perm21 [(0, 1), (1, 1), (2, 1), (2, 2)] (by decide) c
@[simp, grind =] theorem mem_shaded_tildePat1c (c : Fin 3 × Fin 3) : c ∈ tildePat1c.shaded ↔
    (c.1.val, c.2.val) ∈ ([(0, 1), (1, 1), (2, 1), (2, 0)] : List (ℕ × ℕ)) :=
  MeshPattern.mem_shaded_ofBoxes PatternPerm.perm12 [(0, 1), (1, 1), (2, 1), (2, 0)] (by decide) c
@[simp, grind =] theorem mem_shaded_patOneBox00 (c : Fin 2 × Fin 2) :
    c ∈ patOneBox00.shaded ↔ (c.1.val, c.2.val) ∈ ([(0, 0)] : List (ℕ × ℕ)) :=
  MeshPattern.mem_shaded_ofBoxes PatternPerm.perm1 [(0, 0)] (by decide) c
@[simp, grind =] theorem mem_shaded_patOneBoxBoth (c : Fin 2 × Fin 2) :
    c ∈ patOneBoxBoth.shaded ↔ (c.1.val, c.2.val) ∈ ([(0, 0), (1, 1)] : List (ℕ × ℕ)) :=
  MeshPattern.mem_shaded_ofBoxes PatternPerm.perm1 [(0, 0), (1, 1)] (by decide) c
@[simp, grind =] theorem mem_shaded_patOneBoxOffDiag (c : Fin 2 × Fin 2) :
    c ∈ patOneBoxOffDiag.shaded ↔ (c.1.val, c.2.val) ∈ ([(0, 1), (1, 0)] : List (ℕ × ℕ)) :=
  MeshPattern.mem_shaded_ofBoxes PatternPerm.perm1 [(0, 1), (1, 0)] (by decide) c

/-! ### Joint-occurrence sets and truncated generating polynomials -/

/-- Finite set `𝒯(n, k, ℓ)` of `n`-permutations with `k` occurrences of `p` and `ℓ` of `q`. -/
def jointOccSet (n : ℕ) (p q : MeshPattern) (k ℓ : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.meshCount p = k ∧ ω.meshCount q = ℓ
theorem jointOccSet_def (n : ℕ) (p q : MeshPattern) (k ℓ : ℕ) :
    jointOccSet n p q k ℓ =
      Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.meshCount p = k ∧ ω.meshCount q = ℓ := by
  rfl
@[simp, grind =] theorem mem_jointOccSet {n : ℕ} {p q : MeshPattern} {k ℓ : ℕ}
    {ω : Equiv.Perm (Fin n)} :
    ω ∈ jointOccSet n p q k ℓ ↔ ω.meshCount p = k ∧ ω.meshCount q = ℓ := by simp [jointOccSet_def]
/-- Cardinality `(jointOccSet n p q k ℓ).card` equals `MeshPattern.jointMeshCount n p q k ℓ`. -/
@[simp, grind =] theorem card_jointOccSet (n : ℕ) (p q : MeshPattern) (k ℓ : ℕ) :
    (jointOccSet n p q k ℓ).card = MeshPattern.jointMeshCount n p q k ℓ := by rfl

/-- Truncated bivariate generating polynomial `∑_{k=0}^{n-2} ∑_{ℓ=0}^{n-2} T_{n,k,ℓ} x^k y^ℓ` in
`MvPolynomial (Fin 2) ℤ` (`X 0 = x`, `X 1 = y`). -/
noncomputable def jointPairPoly (p q : MeshPattern) (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ k ∈ Finset.range (n - 1), ∑ ℓ ∈ Finset.range (n - 1),
    MvPolynomial.C (MeshPattern.jointMeshCount n p q k ℓ : ℤ) *
      MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ ℓ
theorem jointPairPoly_def (p q : MeshPattern) (n : ℕ) : jointPairPoly p q n =
    ∑ k ∈ Finset.range (n - 1), ∑ ℓ ∈ Finset.range (n - 1),
      MvPolynomial.C (MeshPattern.jointMeshCount n p q k ℓ : ℤ) *
        MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ ℓ := by rfl
/-- When `2 ≤ n` and every `ω ∈ S_n` has at most `n - 2` occurrences of `p` and `q`,
`jointPairPoly p q n` equals `MeshPattern.jointGenPoly p q n`. -/
theorem jointPairPoly_eq_jointGenPoly {p q : MeshPattern} {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ ω : Equiv.Perm (Fin n), ω.meshCount p ≤ n - 2 ∧ ω.meshCount q ≤ n - 2) :
    jointPairPoly p q n = MeshPattern.jointGenPoly p q n :=
  (MeshPattern.jointGenPoly_eq_sum_range p q fun ω ↦
    ⟨by have := (h ω).1; omega, by have := (h ω).2; omega⟩).symm

private lemma single_zero_add_single_one_eq_iff (k ℓ : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.single 0 k + Finsupp.single 1 ℓ = d ↔ k = d 0 ∧ ℓ = d 1 :=
  ⟨fun h ↦ by subst h; simp, fun ⟨hk, hℓ⟩ ↦ by subst hk; subst hℓ; ext i; fin_cases i <;> simp⟩
private lemma coeff_term_jointPairPoly (a : ℤ) (k ℓ : ℕ) (d : Fin 2 →₀ ℕ) :
    ((MvPolynomial.C a * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ ℓ :
      MvPolynomial (Fin 2) ℤ)).coeff d = if k = d 0 ∧ ℓ = d 1 then a else 0 := by
  rw [MvPolynomial.C_mul_X_pow_eq_monomial, ← MvPolynomial.monomial_add_single,
      MvPolynomial.coeff_monomial]
  simp only [single_zero_add_single_one_eq_iff]

/-- Coefficient extraction for `jointPairPoly`. -/
@[simp, grind =] theorem coeff_jointPairPoly (p q : MeshPattern) (n : ℕ) (d : Fin 2 →₀ ℕ) :
    (jointPairPoly p q n).coeff d =
      if d 0 < n - 1 ∧ d 1 < n - 1 then (MeshPattern.jointMeshCount n p q (d 0) (d 1) : ℤ)
      else 0 := by
  rw [jointPairPoly_def, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, coeff_term_jointPairPoly]
  have hinner : ∀ k : ℕ, (∑ x ∈ Finset.range (n - 1),
      if k = d 0 ∧ x = d 1 then (MeshPattern.jointMeshCount n p q k x : ℤ) else 0) =
      if k = d 0 then (if d 1 < n - 1 then (MeshPattern.jointMeshCount n p q k (d 1) : ℤ) else 0)
      else 0 := fun k ↦ by by_cases hk : k = d 0 <;> simp [hk, Finset.mem_range]
  simp_rw [hinner]; by_cases hd0 : d 0 < n - 1 <;> simp [hd0, Finset.mem_range]
theorem coeff_single_add_jointPairPoly (p q : MeshPattern) (n k ℓ : ℕ) :
    (jointPairPoly p q n).coeff (Finsupp.single 0 k + Finsupp.single 1 ℓ) =
      if k < n - 1 ∧ ℓ < n - 1 then (MeshPattern.jointMeshCount n p q k ℓ : ℤ) else 0 := by simp
@[simp, grind =] theorem jointPairPoly_zero (p q : MeshPattern) : jointPairPoly p q 0 = 0 := by
  simp [jointPairPoly_def]
@[simp, grind =] theorem jointPairPoly_one (p q : MeshPattern) : jointPairPoly p q 1 = 0 := by
  simp [jointPairPoly_def]
theorem jointPairPoly_two_eq_of_lt {p q : MeshPattern} (hp : 2 < p.pattern.size)
    (hq : 2 < q.pattern.size) : jointPairPoly p q 2 = 2 := by
  rw [jointPairPoly_eq_jointGenPoly (by omega) fun ω ↦
    ⟨by simp [ω.meshCount_eq_zero_of_lt p hp], by simp [ω.meshCount_eq_zero_of_lt q hq]⟩]
  exact MeshPattern.jointGenPoly_two_of_lt hp hq
/-- Base case `jointPairPoly p q 2 = 2` for any pair of length-`3` mesh patterns. -/
theorem jointPairPoly_two_eq {p q : MeshPattern} (hp : p.pattern.size = 3)
    (hq : q.pattern.size = 3) : jointPairPoly p q 2 = 2 :=
  jointPairPoly_two_eq_of_lt (by omega) (by omega)
theorem jointPairPoly_eq_of_sameJointDist {p₁ p₂ q₁ q₂ : MeshPattern}
    (h : MeshPattern.SameJointDist p₁ p₂ q₁ q₂) (n : ℕ) :
    jointPairPoly p₁ p₂ n = jointPairPoly q₁ q₂ n := by
  simp_rw [jointPairPoly_def, (MeshPattern.sameJointDist_def _ _ _ _).mp h n]
theorem jointPairPoly_comm_of_isJointEquidistributed {p q : MeshPattern}
    (h : MeshPattern.IsJointEquidistributed p q) (n : ℕ) :
    jointPairPoly p q n = jointPairPoly q p n :=
  jointPairPoly_eq_of_sameJointDist
    (MeshPattern.sameJointDist_swap_iff_isJointEquidistributed.mpr h) n

/-- Truncated univariate generating polynomial `∑_{k=0}^{n-2} T_{n,k} x^k` in `Polynomial ℤ`. -/
noncomputable def univarPoly (p : MeshPattern) (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n - 1),
    Polynomial.C (MeshPattern.meshCountDist n p k : ℤ) * Polynomial.X ^ k
theorem univarPoly_def (p : MeshPattern) (n : ℕ) : univarPoly p n =
    ∑ k ∈ Finset.range (n - 1),
      Polynomial.C (MeshPattern.meshCountDist n p k : ℤ) * Polynomial.X ^ k := by rfl
/-- When `2 ≤ n` and every `ω ∈ S_n` has at most `n - 2` occurrences of `p`, `univarPoly p n`
equals `MeshPattern.univarGenPoly p n`. -/
theorem univarPoly_eq_univarGenPoly {p : MeshPattern} {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ ω : Equiv.Perm (Fin n), ω.meshCount p ≤ n - 2) :
    univarPoly p n = MeshPattern.univarGenPoly p n :=
  (MeshPattern.univarGenPoly_eq_sum_range p fun ω ↦ by have := h ω; omega).symm
/-- Coefficient extraction for `univarPoly`. -/
@[simp, grind =] theorem coeff_univarPoly (p : MeshPattern) (n k : ℕ) :
    (univarPoly p n).coeff k =
      if k < n - 1 then (MeshPattern.meshCountDist n p k : ℤ) else 0 := by
  rw [univarPoly_def, Polynomial.finsetSum_coeff]; simp [Finset.mem_range]
@[simp, grind =] theorem univarPoly_zero (p : MeshPattern) : univarPoly p 0 = 0 := by
  simp [univarPoly_def]
@[simp, grind =] theorem univarPoly_one (p : MeshPattern) : univarPoly p 1 = 0 := by
  simp [univarPoly_def]
theorem univarPoly_two_eq_of_lt {p : MeshPattern} (hp : 2 < p.pattern.size) :
    univarPoly p 2 = 2 := by
  rw [univarPoly_eq_univarGenPoly (by omega) fun ω ↦ by simp [ω.meshCount_eq_zero_of_lt p hp]]
  exact MeshPattern.univarGenPoly_two_of_lt hp
/-- Base case `univarPoly p 2 = 2` for any length-`3` mesh pattern `p`. -/
theorem univarPoly_two_eq {p : MeshPattern} (hp : p.pattern.size = 3) : univarPoly p 2 = 2 :=
  univarPoly_two_eq_of_lt (by omega)
theorem univarPoly_eq_of_isEquidistributed {p q : MeshPattern}
    (h : MeshPattern.IsEquidistributed p q) (n : ℕ) : univarPoly p n = univarPoly q n := by
  simp_rw [univarPoly_def, (MeshPattern.isEquidistributed_def _ _).mp h n]

/-- Marginal summation over `0 ≤ ℓ ≤ n - 2` (`Finset.range (n - 1)`) recovers `meshCountDist`
whenever `2 ≤ n` and every permutation in `S_n` has at most `n - 2` occurrences of `q`. -/
theorem sum_jointMeshCount_range_sub_one (p : MeshPattern) {q : MeshPattern} {n : ℕ}
    (hn : 2 ≤ n) (h : ∀ ω : Equiv.Perm (Fin n), ω.meshCount q ≤ n - 2) (k : ℕ) :
    ∑ ℓ ∈ Finset.range (n - 1), MeshPattern.jointMeshCount n p q k ℓ =
      MeshPattern.meshCountDist n p k := by
  let S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.meshCount p = k
  have hS : S.card = ∑ ℓ ∈ Finset.range (n - 1), (S.filter fun ω ↦ ω.meshCount q = ℓ).card :=
    Finset.card_eq_sum_card_fiberwise fun ω _ ↦ Finset.mem_range.mpr (by have := h ω; omega)
  rw [MeshPattern.meshCountDist_def,
      show (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ ω.meshCount p = k) = S from rfl, hS]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [MeshPattern.jointMeshCount_def, Finset.filter_filter]

/-- Specializing `y = 1` via `MeshPattern.evalYOne` in `jointPairPoly p q n` yields
`univarPoly p n` whenever every permutation in `S_n` has at most `n - 2` occurrences of `q`. -/
theorem evalYOne_jointPairPoly_eq_univarPoly (p : MeshPattern) {q : MeshPattern} {n : ℕ}
    (h : ∀ ω : Equiv.Perm (Fin n), ω.meshCount q ≤ n - 2) :
    MeshPattern.evalYOne (jointPairPoly p q n) = univarPoly p n := by
  rw [jointPairPoly_def, univarPoly_def, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hn : 2 ≤ n := by have hk' := Finset.mem_range.mp hk; omega
  rw [map_sum]
  simp only [map_mul, map_pow, MeshPattern.evalYOne_C, MeshPattern.evalYOne_X_zero,
    MeshPattern.evalYOne_X_one, one_pow, mul_one, ← Finset.sum_mul, ← map_sum, ← Nat.cast_sum,
    sum_jointMeshCount_range_sub_one p hn h k]

/-! ### Identification with `MeshPattern.BoxedCornerJointConjecture` -/

/-- `pairS21` coincides with `(boxedLowerLeftCorner123, boxedLowerLeftCorner321)`. -/
theorem pairS21_eq_boxedLowerLeftCorner :
    pairS21 = (MeshPattern.boxedLowerLeftCorner123, MeshPattern.boxedLowerLeftCorner321) := by
  decide
/-- `pairS22` coincides with `(boxedUpperRightCorner123, boxedUpperRightCorner321)`. -/
theorem pairS22_eq_boxedUpperRightCorner :
    pairS22 = (MeshPattern.boxedUpperRightCorner123, MeshPattern.boxedUpperRightCorner321) := by
  decide
/-- Joint equidistribution of `pairS21` and `pairS22` is equivalent to
`Combinatorics.MeshPattern.BoxedCornerJointConjecture`. -/
theorem boxedCornerJointConjecture_iff_pairS21_pairS22 :
    MeshPattern.BoxedCornerJointConjecture ↔
      MeshPattern.IsJointEquidistributed pairS21.1 pairS21.2 ∧
        MeshPattern.IsJointEquidistributed pairS22.1 pairS22.2 := by
  rw [MeshPattern.boxedCornerJointConjecture_iff, pairS21_eq_boxedLowerLeftCorner,
      pairS22_eq_boxedUpperRightCorner]
/-- `BoxedCornerJointConjecture` reduces to joint equidistribution of `pairS21` alone. -/
theorem boxedCornerJointConjecture_iff_pairS21 :
    MeshPattern.BoxedCornerJointConjecture ↔
      MeshPattern.IsJointEquidistributed pairS21.1 pairS21.2 := by
  rw [MeshPattern.boxedCornerJointConjecture_iff_lowerLeft, pairS21_eq_boxedLowerLeftCorner]
/-- Symmetry of the joint occurrence counts of `pairS21` and `pairS22` for `n ≤ 4`. -/
theorem jointMeshCount_pairS21_pairS22_le_four {n : ℕ} (hn : n ≤ 4) (k ℓ : ℕ) :
    MeshPattern.jointMeshCount n pairS21.1 pairS21.2 k ℓ =
      MeshPattern.jointMeshCount n pairS21.1 pairS21.2 ℓ k ∧
    MeshPattern.jointMeshCount n pairS22.1 pairS22.2 k ℓ =
      MeshPattern.jointMeshCount n pairS22.1 pairS22.2 ℓ k := by
  rw [pairS21_eq_boxedLowerLeftCorner, pairS22_eq_boxedUpperRightCorner]
  exact MeshPattern.jointMeshCount_boxedCorner_le_four hn k ℓ

/-! ### Small-`n` sanity benchmarks -/

/-- Occurrence distributions of `tildePat1` and `tildePat2` on `S_2` (`[1, 1]`) and `S_3`
(`[2, 3, 1]`). -/
theorem meshCountDist_tildePat_small :
    (MeshPattern.meshCountDist 2 tildePat1 0 = 1 ∧ MeshPattern.meshCountDist 2 tildePat1 1 = 1 ∧
      MeshPattern.meshCountDist 2 tildePat2 0 = 1 ∧ MeshPattern.meshCountDist 2 tildePat2 1 = 1) ∧
    (MeshPattern.meshCountDist 3 tildePat1 0 = 2 ∧ MeshPattern.meshCountDist 3 tildePat1 1 = 3 ∧
      MeshPattern.meshCountDist 3 tildePat1 2 = 1 ∧ MeshPattern.meshCountDist 3 tildePat2 0 = 2 ∧
      MeshPattern.meshCountDist 3 tildePat2 1 = 3 ∧
      MeshPattern.meshCountDist 3 tildePat2 2 = 1) := by decide
/-- Exact `S_3` joint distribution of `pairA17`. -/
theorem jointMeshCount_pairA17_fin3 :
    MeshPattern.jointMeshCount 3 pairA17.1 pairA17.2 0 0 = 4 ∧
      MeshPattern.jointMeshCount 3 pairA17.1 pairA17.2 1 0 = 1 ∧
      MeshPattern.jointMeshCount 3 pairA17.1 pairA17.2 0 1 = 1 ∧
      MeshPattern.jointMeshCount 3 pairA17.1 pairA17.2 1 1 = 0 := by decide
/-- Exact `S_2` and `S_3` joint distribution of `pairA33` and univariate `S_3` counts. -/
theorem jointMeshCount_pairA33_small :
    MeshPattern.jointMeshCount 2 pairA33.1 pairA33.2 0 0 = 2 ∧
      MeshPattern.jointMeshCount 3 pairA33.1 pairA33.2 0 0 = 4 ∧
      MeshPattern.jointMeshCount 3 pairA33.1 pairA33.2 1 0 = 1 ∧
      MeshPattern.jointMeshCount 3 pairA33.1 pairA33.2 0 1 = 1 ∧
      MeshPattern.jointMeshCount 3 pairA33.1 pairA33.2 1 1 = 0 ∧
      MeshPattern.meshCountDist 3 pairA33.1 0 = 5 ∧
      MeshPattern.meshCountDist 3 pairA33.1 1 = 1 := by decide
/-- Length-`3` bivariate generating polynomial `T_3(x, y) = x + y + 4` for `pairA33`. -/
theorem jointPairPoly_pairA33_three :
    jointPairPoly pairA33.1 pairA33.2 3 = MvPolynomial.X 0 + MvPolynomial.X 1 + 4 := by
  rcases jointMeshCount_pairA33_small with ⟨_, h00, h10, h01, h11, _, _⟩; rw [jointPairPoly_def]
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, mul_one, h00, h10, h01, h11, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    map_zero, map_one, map_ofNat, zero_mul, one_mul, add_zero]; ring
/-- Length-`3` univariate generating polynomial `T_3(x) = x + 5` for `pairA33.1`. -/
theorem univarPoly_pairA33_three : univarPoly pairA33.1 3 = Polynomial.X + 5 := by
  rcases jointMeshCount_pairA33_small with ⟨_, _, _, _, _, h0, h1⟩; rw [univarPoly_def]
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, mul_one, h0, h1, Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat,
    one_mul]; ring
/-- Symmetry of the `S_4` joint occurrence counts (`0 ≤ k, ℓ ≤ 2`) for `pairS21` and `pairS22`. -/
theorem jointMeshCount_pairS21_pairS22_fin4 :
    (∀ k : Fin 3, ∀ ℓ : Fin 3, MeshPattern.jointMeshCount 4 pairS21.1 pairS21.2 k.val ℓ.val =
      MeshPattern.jointMeshCount 4 pairS21.1 pairS21.2 ℓ.val k.val) ∧
    (∀ k : Fin 3, ∀ ℓ : Fin 3, MeshPattern.jointMeshCount 4 pairS22.1 pairS22.2 k.val ℓ.val =
      MeshPattern.jointMeshCount 4 pairS22.1 pairS22.2 ℓ.val k.val) := by decide

end Papers.arxiv_2501_00357
