module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, Amadou Keita, Brett Stevens,
   "Orthogonal Latin Squares of Order Ten with Two Relations: A SAT Investigation",
   arXiv:2509.09633, https://arxiv.org/abs/2509.09633, DOI:
   https://doi.org/10.1142/S1793830925501563. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09633.Background
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Delisle's Symmetry Breaking for Two-Relation Orthogonal Latin Squares of Order 10

Formalization of Section 2.1 (Delisle's symmetry breaking) from Bright, Keita, and Stevens,
*Orthogonal Latin Squares of Order Ten with Two Relations: A SAT Investigation*
(`arXiv:2509.09633`).

## Main declarations

- `Papers.arxiv_2509_09633.rowClassCode`, `Papers.arxiv_2509_09633.colClassCode`,
  `Papers.arxiv_2509_09633.symAClassCode`, `Papers.arxiv_2509_09633.symBClassCode`,
  `Papers.arxiv_2509_09633.rowClassCode_eq_colClassCode_of_ne_case4`,
  `Papers.arxiv_2509_09633.symAClassCode_eq_symBClassCode_of_ne_case2`,
  `Papers.arxiv_2509_09633.PreservesClass`: equivalence-class labels on rows, columns,
  `A`-symbols, and `B`-symbols, explicit `[0, x)`, `[x, x + y)`, `[x + y, x + y + z)`,
  `[x + y + z, 10)` interval characterizations, and class-preserving permutations.
- `Papers.arxiv_2509_09633.CaseOpStep`, `Papers.arxiv_2509_09633.CaseEquiv`,
  `Papers.arxiv_2509_09633.ValidCaseAction`,
  `Papers.arxiv_2509_09633.caseEquiv_iff_exists_validCaseAction`: the six symmetry operations
  preserving `IsCaseMOLS`, the generated equivalence relation, and its normal-form parameterization.
- `Papers.arxiv_2509_09633.entryPosEquiv`, `Papers.arxiv_2509_09633.squareLT`,
  `Papers.arxiv_2509_09633.pairSymLT`, `Papers.arxiv_2509_09633.pairLT`,
  `Papers.arxiv_2509_09633.IsMinimalCasePair`,
  `Papers.arxiv_2509_09633.exists_isMinimalCasePair_equiv`: lexicographic ordering of Latin
  squares and orthogonal pairs along column `0` followed by row `0`, minimal orbit
  representatives, and existence of a minimal representative in every `CaseEquiv` orbit.
- `Papers.arxiv_2509_09633.prop_min_trans`, `Papers.arxiv_2509_09633.prop_min_swap`,
  `Papers.arxiv_2509_09633.prop_sort_col`, `Papers.arxiv_2509_09633.prop_sort_row`,
  `Papers.arxiv_2509_09633.prop_min_a_sym`, `Papers.arxiv_2509_09633.prop_min_b_sym`,
  `Papers.arxiv_2509_09633.prop_a00b00`, `Papers.arxiv_2509_09633.prop_min_swap_prefix3`:
  Delisle's symmetry-breaking necessary conditions on minimal pairs and the three-entry column-`0`
  prefix bound used in the Section 3.4 SAT encoding.

## Source correspondence

- Section 2.1 (`nets-arxiv.tex`, lines 210–385):
  - Lines 220–228: `rowClassCode`, `colClassCode`, `symAClassCode`, `symBClassCode`, and the
    `[0, x)`, `[x, x + y)`, `[x + y, x + y + z)`, `[x + y + z, 10)` interval characterizations.
  - Lines 229–239: `PreservesClass`, `CaseOpStep`, `CaseEquiv`, `CaseEquiv.preserves_isCaseMOLS`,
    `ValidCaseAction`, `caseEquiv_iff_exists_validCaseAction`.
  - Lines 241–257: `entryPosEquiv`, `squareLT`, `pairSymLT`, `pairLT`, `IsMinimalCasePair`,
    `exists_isMinimalCasePair_equiv`.
  - Lines 262–385: `\label{prop:min-trans}` (`prop_min_trans`), `\label{prop:min-swap}`
    (`prop_min_swap`), `\label{prop:sort-col}` (`prop_sort_col`), `\label{prop:sort-row}`
    (`prop_sort_row`), `\label{prop:min-a-sym}` (`prop_min_a_sym`), `\label{prop:min-b-sym}`
    (`prop_min_b_sym`), `\label{prop:a00b00}` (`prop_a00b00`).
- Section 3.4 (`nets-arxiv.tex`, lines 583–598): `prop_min_swap_prefix3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_09633

/-! ### Equivalence classes on rows, columns, and symbols -/

section ClassCodes

/-- Row equivalence-class label `0..3` induced by parallel class `0` of `c : TwoRelCase`. -/
def rowClassCode (c : TwoRelCase) (i : Fin 10) : Fin 4 := c.codeOf 0 i

/-- Definitional unfolding of `rowClassCode`. -/
lemma rowClassCode_def (c : TwoRelCase) : rowClassCode c = fun i ↦ c.codeOf 0 i := rfl

/-- Evaluating `rowClassCode c` at row `i` returns `c.codeOf 0 i`. -/
@[simp, grind =] lemma rowClassCode_apply (c : TwoRelCase) (i : Fin 10) :
    rowClassCode c i = c.codeOf 0 i := rfl

/-- Column equivalence-class label `0..3` induced by parallel class `1` of `c : TwoRelCase`. -/
def colClassCode (c : TwoRelCase) (j : Fin 10) : Fin 4 := c.codeOf 1 j

/-- Definitional unfolding of `colClassCode`. -/
lemma colClassCode_def (c : TwoRelCase) : colClassCode c = fun j ↦ c.codeOf 1 j := rfl

/-- Evaluating `colClassCode c` at column `j` returns `c.codeOf 1 j`. -/
@[simp, grind =] lemma colClassCode_apply (c : TwoRelCase) (j : Fin 10) :
    colClassCode c j = c.codeOf 1 j := rfl

/-- Symbol equivalence-class label `0..3` for `A` induced by parallel class `2` of
`c : TwoRelCase`. -/
def symAClassCode (c : TwoRelCase) (s : Fin 10) : Fin 4 := c.codeOf 2 s

/-- Definitional unfolding of `symAClassCode`. -/
lemma symAClassCode_def (c : TwoRelCase) : symAClassCode c = fun s ↦ c.codeOf 2 s := rfl

/-- Evaluating `symAClassCode c` at symbol `s` returns `c.codeOf 2 s`. -/
@[simp, grind =] lemma symAClassCode_apply (c : TwoRelCase) (s : Fin 10) :
    symAClassCode c s = c.codeOf 2 s := rfl

/-- Symbol equivalence-class label `0..3` for `B` induced by parallel class `3` of
`c : TwoRelCase`. -/
def symBClassCode (c : TwoRelCase) (t : Fin 10) : Fin 4 := c.codeOf 3 t

/-- Definitional unfolding of `symBClassCode`. -/
lemma symBClassCode_def (c : TwoRelCase) : symBClassCode c = fun t ↦ c.codeOf 3 t := rfl

/-- Evaluating `symBClassCode c` at symbol `t` returns `c.codeOf 3 t`. -/
@[simp, grind =] lemma symBClassCode_apply (c : TwoRelCase) (t : Fin 10) :
    symBClassCode c t = c.codeOf 3 t := rfl

private lemma classSizes_zero_eq_one {c : TwoRelCase} (hc : c ≠ .case4) :
    c.classSizes 0 = c.classSizes 1 := by
  cases c <;> first | exact absurd rfl hc | decide

private lemma classSizes_two_eq_three {c : TwoRelCase} (hc : c ≠ .case2) :
    c.classSizes 2 = c.classSizes 3 := by
  cases c <;> first | exact absurd rfl hc | decide

/-- In every case other than `case4`, rows and columns share the same equivalence-class partition.
-/
theorem rowClassCode_eq_colClassCode_of_ne_case4 {c : TwoRelCase} (hc : c ≠ .case4) :
    rowClassCode c = colClassCode c := by
  ext i
  rw [rowClassCode_apply, colClassCode_apply, TwoRelCase.codeOf_def, TwoRelCase.codeOf_def,
    classSizes_zero_eq_one hc]

/-- In every case other than `case2`, `A`-symbols and `B`-symbols share the same equivalence-class
partition. -/
theorem symAClassCode_eq_symBClassCode_of_ne_case2 {c : TwoRelCase} (hc : c ≠ .case2) :
    symAClassCode c = symBClassCode c := by
  ext s
  rw [symAClassCode_apply, symBClassCode_apply, TwoRelCase.codeOf_def, TwoRelCase.codeOf_def,
    classSizes_two_eq_three hc]

/-- Explicit `[0, x)` interval characterization for class label `0` in terms of `c.toForm`. -/
theorem TwoRelCase.codeOf_eq_zero_iff (c : TwoRelCase) (p : Fin 4) (idx : Fin 10) :
    c.codeOf p idx = 0 ↔ idx.1 ∈ Set.Ico 0 (c.toForm.x p) := by
  have hx : c.toForm.x p = (c.classSizes p).1 := rfl
  rw [Set.mem_Ico, TwoRelCase.codeOf_def, hx]
  dsimp only
  split_ifs <;> simp_all

/-- Explicit `[x, x + y)` interval characterization for class label `1` in terms of `c.toForm`. -/
theorem TwoRelCase.codeOf_eq_one_iff (c : TwoRelCase) (p : Fin 4) (idx : Fin 10) :
    c.codeOf p idx = 1 ↔ idx.1 ∈ Set.Ico (c.toForm.x p) (c.toForm.x p + c.toForm.y p) := by
  have hx : c.toForm.x p = (c.classSizes p).1 := rfl
  have hy : c.toForm.y p = (c.classSizes p).2.1 := rfl
  rw [Set.mem_Ico, TwoRelCase.codeOf_def, hx, hy]
  dsimp only
  split_ifs <;> simp_all

/-- Explicit `[x + y, x + y + z)` interval characterization for class label `2` in terms of
`c.toForm`. -/
theorem TwoRelCase.codeOf_eq_two_iff (c : TwoRelCase) (p : Fin 4) (idx : Fin 10) :
    c.codeOf p idx = 2 ↔
      idx.1 ∈ Set.Ico (c.toForm.x p + c.toForm.y p)
        (c.toForm.x p + c.toForm.y p + c.toForm.z p) := by
  have hx : c.toForm.x p = (c.classSizes p).1 := rfl
  have hy : c.toForm.y p = (c.classSizes p).2.1 := rfl
  have hz : c.toForm.z p = (c.classSizes p).2.2 := rfl
  rw [Set.mem_Ico, TwoRelCase.codeOf_def, hx, hy, hz]
  dsimp only
  split_ifs with h1 h2 h3
  · simp only [Fin.reduceEq, false_iff, not_and, not_lt]; intro; omega
  · simp only [Fin.reduceEq, false_iff, not_and, not_lt]; intro; omega
  · simp only [true_iff]; omega
  · simp only [Fin.reduceEq, false_iff, not_and, not_lt]; intro; omega

/-- Explicit `[x + y + z, 10)` interval characterization for class label `3` in terms of
`c.toForm`. -/
theorem TwoRelCase.codeOf_eq_three_iff (c : TwoRelCase) (p : Fin 4) (idx : Fin 10) :
    c.codeOf p idx = 3 ↔
      idx.1 ∈ Set.Ico (c.toForm.x p + c.toForm.y p + c.toForm.z p) 10 := by
  have hx : c.toForm.x p = (c.classSizes p).1 := rfl
  have hy : c.toForm.y p = (c.classSizes p).2.1 := rfl
  have hz : c.toForm.z p = (c.classSizes p).2.2 := rfl
  rw [Set.mem_Ico, TwoRelCase.codeOf_def, hx, hy, hz]
  have hlt : idx.1 < 10 := idx.isLt
  dsimp only
  split_ifs <;> simp_all
  all_goals omega

/-- Row index `i` has `rowClassCode c i = 0` iff `i.1 ∈ [0, x₀)`. -/
theorem rowClassCode_eq_zero_iff (c : TwoRelCase) (i : Fin 10) :
    rowClassCode c i = 0 ↔ i.1 ∈ Set.Ico 0 (c.toForm.x 0) := c.codeOf_eq_zero_iff 0 i

/-- Row index `i` has `rowClassCode c i = 1` iff `i.1 ∈ [x₀, x₀ + y₀)`. -/
theorem rowClassCode_eq_one_iff (c : TwoRelCase) (i : Fin 10) :
    rowClassCode c i = 1 ↔ i.1 ∈ Set.Ico (c.toForm.x 0) (c.toForm.x 0 + c.toForm.y 0) :=
  c.codeOf_eq_one_iff 0 i

/-- Row index `i` has `rowClassCode c i = 2` iff `i.1 ∈ [x₀ + y₀, x₀ + y₀ + z₀)`. -/
theorem rowClassCode_eq_two_iff (c : TwoRelCase) (i : Fin 10) :
    rowClassCode c i = 2 ↔
      i.1 ∈ Set.Ico (c.toForm.x 0 + c.toForm.y 0) (c.toForm.x 0 + c.toForm.y 0 + c.toForm.z 0) :=
  c.codeOf_eq_two_iff 0 i

/-- Row index `i` has `rowClassCode c i = 3` iff `i.1 ∈ [x₀ + y₀ + z₀, 10)`. -/
theorem rowClassCode_eq_three_iff (c : TwoRelCase) (i : Fin 10) :
    rowClassCode c i = 3 ↔ i.1 ∈ Set.Ico (c.toForm.x 0 + c.toForm.y 0 + c.toForm.z 0) 10 :=
  c.codeOf_eq_three_iff 0 i

/-- Column index `j` has `colClassCode c j = 0` iff `j.1 ∈ [0, x₁)`. -/
theorem colClassCode_eq_zero_iff (c : TwoRelCase) (j : Fin 10) :
    colClassCode c j = 0 ↔ j.1 ∈ Set.Ico 0 (c.toForm.x 1) := c.codeOf_eq_zero_iff 1 j

/-- Column index `j` has `colClassCode c j = 1` iff `j.1 ∈ [x₁, x₁ + y₁)`. -/
theorem colClassCode_eq_one_iff (c : TwoRelCase) (j : Fin 10) :
    colClassCode c j = 1 ↔ j.1 ∈ Set.Ico (c.toForm.x 1) (c.toForm.x 1 + c.toForm.y 1) :=
  c.codeOf_eq_one_iff 1 j

/-- Column index `j` has `colClassCode c j = 2` iff `j.1 ∈ [x₁ + y₁, x₁ + y₁ + z₁)`. -/
theorem colClassCode_eq_two_iff (c : TwoRelCase) (j : Fin 10) :
    colClassCode c j = 2 ↔
      j.1 ∈ Set.Ico (c.toForm.x 1 + c.toForm.y 1) (c.toForm.x 1 + c.toForm.y 1 + c.toForm.z 1) :=
  c.codeOf_eq_two_iff 1 j

/-- Column index `j` has `colClassCode c j = 3` iff `j.1 ∈ [x₁ + y₁ + z₁, 10)`. -/
theorem colClassCode_eq_three_iff (c : TwoRelCase) (j : Fin 10) :
    colClassCode c j = 3 ↔ j.1 ∈ Set.Ico (c.toForm.x 1 + c.toForm.y 1 + c.toForm.z 1) 10 :=
  c.codeOf_eq_three_iff 1 j

/-- `A`-symbol `s` has `symAClassCode c s = 0` iff `s.1 ∈ [0, x₂)`. -/
theorem symAClassCode_eq_zero_iff (c : TwoRelCase) (s : Fin 10) :
    symAClassCode c s = 0 ↔ s.1 ∈ Set.Ico 0 (c.toForm.x 2) := c.codeOf_eq_zero_iff 2 s

/-- `A`-symbol `s` has `symAClassCode c s = 1` iff `s.1 ∈ [x₂, x₂ + y₂)`. -/
theorem symAClassCode_eq_one_iff (c : TwoRelCase) (s : Fin 10) :
    symAClassCode c s = 1 ↔ s.1 ∈ Set.Ico (c.toForm.x 2) (c.toForm.x 2 + c.toForm.y 2) :=
  c.codeOf_eq_one_iff 2 s

/-- `A`-symbol `s` has `symAClassCode c s = 2` iff `s.1 ∈ [x₂ + y₂, x₂ + y₂ + z₂)`. -/
theorem symAClassCode_eq_two_iff (c : TwoRelCase) (s : Fin 10) :
    symAClassCode c s = 2 ↔
      s.1 ∈ Set.Ico (c.toForm.x 2 + c.toForm.y 2) (c.toForm.x 2 + c.toForm.y 2 + c.toForm.z 2) :=
  c.codeOf_eq_two_iff 2 s

/-- `A`-symbol `s` has `symAClassCode c s = 3` iff `s.1 ∈ [x₂ + y₂ + z₂, 10)`. -/
theorem symAClassCode_eq_three_iff (c : TwoRelCase) (s : Fin 10) :
    symAClassCode c s = 3 ↔ s.1 ∈ Set.Ico (c.toForm.x 2 + c.toForm.y 2 + c.toForm.z 2) 10 :=
  c.codeOf_eq_three_iff 2 s

/-- `B`-symbol `t` has `symBClassCode c t = 0` iff `t.1 ∈ [0, x₃)`. -/
theorem symBClassCode_eq_zero_iff (c : TwoRelCase) (t : Fin 10) :
    symBClassCode c t = 0 ↔ t.1 ∈ Set.Ico 0 (c.toForm.x 3) := c.codeOf_eq_zero_iff 3 t

/-- `B`-symbol `t` has `symBClassCode c t = 1` iff `t.1 ∈ [x₃, x₃ + y₃)`. -/
theorem symBClassCode_eq_one_iff (c : TwoRelCase) (t : Fin 10) :
    symBClassCode c t = 1 ↔ t.1 ∈ Set.Ico (c.toForm.x 3) (c.toForm.x 3 + c.toForm.y 3) :=
  c.codeOf_eq_one_iff 3 t

/-- `B`-symbol `t` has `symBClassCode c t = 2` iff `t.1 ∈ [x₃ + y₃, x₃ + y₃ + z₃)`. -/
theorem symBClassCode_eq_two_iff (c : TwoRelCase) (t : Fin 10) :
    symBClassCode c t = 2 ↔
      t.1 ∈ Set.Ico (c.toForm.x 3 + c.toForm.y 3) (c.toForm.x 3 + c.toForm.y 3 + c.toForm.z 3) :=
  c.codeOf_eq_two_iff 3 t

/-- `B`-symbol `t` has `symBClassCode c t = 3` iff `t.1 ∈ [x₃ + y₃ + z₃, 10)`. -/
theorem symBClassCode_eq_three_iff (c : TwoRelCase) (t : Fin 10) :
    symBClassCode c t = 3 ↔ t.1 ∈ Set.Ico (c.toForm.x 3 + c.toForm.y 3 + c.toForm.z 3) 10 :=
  c.codeOf_eq_three_iff 3 t

/-- Index `0` always belongs to class `0` in every parallel class of every `TwoRelCase`. -/
lemma TwoRelCase.codeOf_zero_eq_zero (c : TwoRelCase) (p : Fin 4) : c.codeOf p 0 = 0 := by
  cases c <;> fin_cases p <;> decide

/-- A permutation `π : Equiv.Perm (Fin 10)` preserves a class partition `code : Fin 10 → Fin 4`
when `code (π x) = code x` for every `x`. -/
def PreservesClass (code : Fin 10 → Fin 4) (π : Equiv.Perm (Fin 10)) : Prop :=
  ∀ x, code (π x) = code x

/-- Definitional unfolding of `PreservesClass`. -/
lemma preservesClass_def (code : Fin 10 → Fin 4) (π : Equiv.Perm (Fin 10)) :
    PreservesClass code π = (∀ x, code (π x) = code x) := rfl

/-- Characterization of `PreservesClass code π`. -/
@[simp, grind =] lemma preservesClass_iff (code : Fin 10 → Fin 4) (π : Equiv.Perm (Fin 10)) :
    PreservesClass code π ↔ ∀ x, code (π x) = code x := Iff.rfl

/-- The identity permutation `Equiv.refl (Fin 10)` preserves every class partition. -/
theorem PreservesClass.refl (code : Fin 10 → Fin 4) : PreservesClass code (.refl _) := fun _ ↦ rfl

/-- The group identity permutation `1 : Equiv.Perm (Fin 10)` preserves every class partition. -/
theorem PreservesClass.one (code : Fin 10 → Fin 4) : PreservesClass code 1 := fun _ ↦ rfl

/-- Class preservation passes to the inverse permutation `π.symm`. -/
theorem PreservesClass.symm {code : Fin 10 → Fin 4} {π : Equiv.Perm (Fin 10)}
    (h : PreservesClass code π) : PreservesClass code π.symm := fun x ↦ by
  simpa using (h (π.symm x)).symm

/-- Class preservation passes to the group inverse `π⁻¹`. -/
theorem PreservesClass.inv {code : Fin 10 → Fin 4} {π : Equiv.Perm (Fin 10)}
    (h : PreservesClass code π) : PreservesClass code π⁻¹ := h.symm

/-- Class preservation is closed under `Equiv.trans`. -/
theorem PreservesClass.trans {code : Fin 10 → Fin 4} {π₁ π₂ : Equiv.Perm (Fin 10)}
    (h₁ : PreservesClass code π₁) (h₂ : PreservesClass code π₂) :
    PreservesClass code (π₁.trans π₂) := fun x ↦ by
  simpa using (h₂ (π₁ x)).trans (h₁ x)

/-- Class preservation is closed under permutation multiplication `π₁ * π₂`. -/
theorem PreservesClass.mul {code : Fin 10 → Fin 4} {π₁ π₂ : Equiv.Perm (Fin 10)}
    (h₁ : PreservesClass code π₁) (h₂ : PreservesClass code π₂) :
    PreservesClass code (π₁ * π₂) := fun x ↦ by
  simpa using (h₁ (π₂ x)).trans (h₂ x)

/-- Swapping two elements with the same class code preserves the class partition. -/
theorem PreservesClass.swap_of_eq {code : Fin 10 → Fin 4} {a b : Fin 10} (h : code a = code b) :
    PreservesClass code (Equiv.swap a b) := fun x ↦ by
  by_cases ha : x = a
  · subst ha; simp [h]
  · by_cases hb : x = b
    · subst hb; simp [h]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Class preservation transfers across equal class-labeling functions. -/
theorem PreservesClass.congr_code {code₁ code₂ : Fin 10 → Fin 4} {π : Equiv.Perm (Fin 10)}
    (hc : code₁ = code₂) (h : PreservesClass code₁ π) : PreservesClass code₂ π := hc ▸ h

end ClassCodes

/-! ### The six equivalence operations, `CaseEquiv`, and `ValidCaseAction` -/

section CaseEquiv

private lemma isotopicMap_refl {α : Type*} (L : LatinSquare α) :
    L.isotopicMap (.refl _) (.refl _) (.refl _) = L := by ext i j; rfl

private lemma isotopicMap_isotopicMap {α : Type*} (L : LatinSquare α)
    (σR₁ σC₁ σS₁ σR₂ σC₂ σS₂ : Equiv.Perm α) :
    (L.isotopicMap σR₁ σC₁ σS₁).isotopicMap σR₂ σC₂ σS₂ =
      L.isotopicMap (σR₁.trans σR₂) (σC₁.trans σC₂) (σS₁.trans σS₂) := by ext i j; rfl

private lemma isotopicMap_transpose {α : Type*} (L : LatinSquare α) (σR σC σS : Equiv.Perm α) :
    L.transpose.isotopicMap σR σC σS = (L.isotopicMap σC σR σS).transpose := by ext i j; rfl

private lemma orthogonal_transpose {α : Type*} {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) :
    L₁.transpose.Orthogonal L₂.transpose := by
  have hcomp : (fun p : α × α ↦ (L₁.transpose p.1 p.2, L₂.transpose p.1 p.2)) =
      (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) ∘ Equiv.prodComm α α := rfl
  rw [LatinSquare.orthogonal_iff, hcomp]
  exact h.comp (Equiv.prodComm α α).bijective

private lemma inRel1_eq_of_codeOf (c₁ c₂ : TwoRelCase) (p₁ p₂ : Fin 4) (x₁ x₂ : Fin 10)
    (h : c₁.codeOf p₁ x₁ = c₂.codeOf p₂ x₂) : c₁.inRel1 p₁ x₁ = c₂.inRel1 p₂ x₂ := by
  rw [TwoRelCase.inRel1_def, TwoRelCase.inRel1_def, h]

private lemma inRel2_eq_of_codeOf (c₁ c₂ : TwoRelCase) (p₁ p₂ : Fin 4) (x₁ x₂ : Fin 10)
    (h : c₁.codeOf p₁ x₁ = c₂.codeOf p₂ x₂) : c₁.inRel2 p₁ x₁ = c₂.inRel2 p₂ x₂ := by
  rw [TwoRelCase.inRel2_def, TwoRelCase.inRel2_def, h]

private lemma rcCode_congr_row (c : TwoRelCase) {i₁ i₂ : Fin 10} (j : Fin 10)
    (h : rowClassCode c i₁ = rowClassCode c i₂) : rcCode c i₁ j = rcCode c i₂ j := by
  rw [rcCode_def, rcCode_def, inRel1_eq_of_codeOf c c 0 0 i₁ i₂ h,
    inRel2_eq_of_codeOf c c 0 0 i₁ i₂ h]

private lemma rcCode_congr_col (c : TwoRelCase) (i : Fin 10) {j₁ j₂ : Fin 10}
    (h : colClassCode c j₁ = colClassCode c j₂) : rcCode c i j₁ = rcCode c i j₂ := by
  rw [rcCode_def, rcCode_def, inRel1_eq_of_codeOf c c 1 1 j₁ j₂ h,
    inRel2_eq_of_codeOf c c 1 1 j₁ j₂ h]

private lemma stCode_congr_symA (c : TwoRelCase) {s₁ s₂ : Fin 10} (t : Fin 10)
    (h : symAClassCode c s₁ = symAClassCode c s₂) : stCode c s₁ t = stCode c s₂ t := by
  rw [stCode_def, stCode_def, inRel1_eq_of_codeOf c c 2 2 s₁ s₂ h,
    inRel2_eq_of_codeOf c c 2 2 s₁ s₂ h]

private lemma stCode_congr_symB (c : TwoRelCase) (s : Fin 10) {t₁ t₂ : Fin 10}
    (h : symBClassCode c t₁ = symBClassCode c t₂) : stCode c s t₁ = stCode c s t₂ := by
  rw [stCode_def, stCode_def, inRel1_eq_of_codeOf c c 3 3 t₁ t₂ h,
    inRel2_eq_of_codeOf c c 3 3 t₁ t₂ h]

private lemma bool_beq_comm (a b : Bool) : (a == b) = (b == a) := by
  cases a <;> cases b <;> rfl

private lemma fin_four_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> decide

private lemma rcCode_transpose_of_ne_case4 {c : TwoRelCase} (hc : c ≠ .case4) (i j : Fin 10) :
    rcCode c i j = rcCode c j i := by
  have hrc := rowClassCode_eq_colClassCode_of_ne_case4 hc
  rw [rcCode_def, rcCode_def,
    inRel1_eq_of_codeOf c c 0 1 j j (congrFun hrc j),
    inRel1_eq_of_codeOf c c 1 0 i i (congrFun hrc i).symm,
    inRel2_eq_of_codeOf c c 0 1 j j (congrFun hrc j),
    inRel2_eq_of_codeOf c c 1 0 i i (congrFun hrc i).symm,
    bool_beq_comm (c.inRel1 1 j), bool_beq_comm (c.inRel2 1 j)]

private lemma stCode_swap_of_ne_case2 {c : TwoRelCase} (hc : c ≠ .case2) (s t : Fin 10) :
    stCode c s t = stCode c t s := by
  have hsym := symAClassCode_eq_symBClassCode_of_ne_case2 hc
  rw [stCode_def, stCode_def,
    inRel1_eq_of_codeOf c c 2 3 t t (congrFun hsym t),
    inRel1_eq_of_codeOf c c 3 2 s s (congrFun hsym s).symm,
    inRel2_eq_of_codeOf c c 2 3 t t (congrFun hsym t),
    inRel2_eq_of_codeOf c c 3 2 s s (congrFun hsym s).symm,
    bool_beq_comm (c.inRel1 3 t), bool_beq_comm (c.inRel2 3 t)]

private lemma rcCode_zero_zero (c : TwoRelCase) : rcCode c 0 0 = 0 := by
  have h0 : c.codeOf 0 0 = c.codeOf 1 0 :=
    (c.codeOf_zero_eq_zero 0).trans (c.codeOf_zero_eq_zero 1).symm
  rw [rcCode_def, inRel1_eq_of_codeOf c c 0 1 0 0 h0,
    inRel2_eq_of_codeOf c c 0 1 0 0 h0, beq_self_eq_true, beq_self_eq_true]
  rfl

private lemma stCode_eq_zero_iff (c : TwoRelCase) (s t : Fin 10) :
    stCode c s t = 0 ↔ symAClassCode c s = symBClassCode c t := by
  rw [stCode_def, symAClassCode_apply, symBClassCode_apply,
    TwoRelCase.inRel1_def, TwoRelCase.inRel1_def, TwoRelCase.inRel2_def, TwoRelCase.inRel2_def]
  rcases fin_four_cases (c.codeOf 2 s) with h | h | h | h <;>
    rcases fin_four_cases (c.codeOf 3 t) with g | g | g | g <;> rw [h, g] <;> decide

/-- Elementary symmetry operations on pairs `(A, B)` of order-`10` Latin squares preserving the
two-relation normal form `c : TwoRelCase`. -/
inductive CaseOpStep (c : TwoRelCase) :
    (LatinSquare (Fin 10) × LatinSquare (Fin 10)) →
    (LatinSquare (Fin 10) × LatinSquare (Fin 10)) → Prop
  /-- Simultaneous permutation of the rows of `A` and `B` preserving `rowClassCode c`. -/
  | rowPerm (A B : LatinSquare (Fin 10)) (σ : Equiv.Perm (Fin 10))
      (hσ : PreservesClass (rowClassCode c) σ) :
      CaseOpStep c (A, B)
        (A.isotopicMap σ (.refl _) (.refl _), B.isotopicMap σ (.refl _) (.refl _))
  /-- Simultaneous permutation of the columns of `A` and `B` preserving `colClassCode c`. -/
  | colPerm (A B : LatinSquare (Fin 10)) (τ : Equiv.Perm (Fin 10))
      (hτ : PreservesClass (colClassCode c) τ) :
      CaseOpStep c (A, B)
        (A.isotopicMap (.refl _) τ (.refl _), B.isotopicMap (.refl _) τ (.refl _))
  /-- Permutation of the symbols of `A` preserving `symAClassCode c`. -/
  | symAPerm (A B : LatinSquare (Fin 10)) (α : Equiv.Perm (Fin 10))
      (hα : PreservesClass (symAClassCode c) α) :
      CaseOpStep c (A, B) (A.isotopicMap (.refl _) (.refl _) α, B)
  /-- Permutation of the symbols of `B` preserving `symBClassCode c`. -/
  | symBPerm (A B : LatinSquare (Fin 10)) (β : Equiv.Perm (Fin 10))
      (hβ : PreservesClass (symBClassCode c) β) :
      CaseOpStep c (A, B) (A, B.isotopicMap (.refl _) (.refl _) β)
  /-- Simultaneous transpose of `A` and `B`, permitted when `c ≠ .case4`. -/
  | transpose (A B : LatinSquare (Fin 10)) (hc : c ≠ .case4) :
      CaseOpStep c (A, B) (A.transpose, B.transpose)
  /-- Swapping `A` and `B`, permitted when `c ≠ .case2`. -/
  | swap (A B : LatinSquare (Fin 10)) (hc : c ≠ .case2) :
      CaseOpStep c (A, B) (B, A)

/-- Each elementary symmetry operation `CaseOpStep c` is invertible. -/
theorem CaseOpStep.symm {c : TwoRelCase}
    {p q : LatinSquare (Fin 10) × LatinSquare (Fin 10)} (h : CaseOpStep c p q) :
    CaseOpStep c q p := by
  cases h with
  | rowPerm A B σ hσ =>
    simpa [isotopicMap_isotopicMap, Equiv.self_trans_symm, isotopicMap_refl] using
      CaseOpStep.rowPerm (A.isotopicMap σ (.refl _) (.refl _))
        (B.isotopicMap σ (.refl _) (.refl _)) σ.symm hσ.symm
  | colPerm A B τ hτ =>
    simpa [isotopicMap_isotopicMap, Equiv.self_trans_symm, isotopicMap_refl] using
      CaseOpStep.colPerm (A.isotopicMap (.refl _) τ (.refl _))
        (B.isotopicMap (.refl _) τ (.refl _)) τ.symm hτ.symm
  | symAPerm A B α hα =>
    simpa [isotopicMap_isotopicMap, Equiv.self_trans_symm, isotopicMap_refl] using
      CaseOpStep.symAPerm (A.isotopicMap (.refl _) (.refl _) α) B α.symm hα.symm
  | symBPerm A B β hβ =>
    simpa [isotopicMap_isotopicMap, Equiv.self_trans_symm, isotopicMap_refl] using
      CaseOpStep.symBPerm A (B.isotopicMap (.refl _) (.refl _) β) β.symm hβ.symm
  | transpose A B hc => exact CaseOpStep.transpose A.transpose B.transpose hc
  | swap A B hc => exact CaseOpStep.swap B A hc

/-- Every elementary symmetry operation `CaseOpStep c` preserves `IsCaseMOLS c`. -/
theorem CaseOpStep.preserves_isCaseMOLS {c : TwoRelCase}
    {p q : LatinSquare (Fin 10) × LatinSquare (Fin 10)} (hstep : CaseOpStep c p q)
    (hmols : IsCaseMOLS c p.1 p.2) : IsCaseMOLS c q.1 q.2 := by
  have hrc := (isCaseMOLS_iff_rc_eq_st c hmols.1).mp hmols
  cases hstep with
  | rowPerm A B σ hσ =>
    rw [isCaseMOLS_iff_rc_eq_st c (hmols.1.isotopicMap σ (.refl _) (.refl _) (.refl _))]
    intro i j
    rw [LatinSquare.isotopicMap_apply, LatinSquare.isotopicMap_apply, Equiv.refl_symm,
      Equiv.refl_apply, rcCode_congr_row c j (hσ.symm i).symm]
    exact hrc (σ.symm i) j
  | colPerm A B τ hτ =>
    rw [isCaseMOLS_iff_rc_eq_st c (hmols.1.isotopicMap (.refl _) τ (.refl _) (.refl _))]
    intro i j
    rw [LatinSquare.isotopicMap_apply, LatinSquare.isotopicMap_apply, Equiv.refl_symm,
      Equiv.refl_apply, rcCode_congr_col c i (hτ.symm j).symm]
    exact hrc i (τ.symm j)
  | symAPerm A B α hα =>
    have horth : (A.isotopicMap (.refl _) (.refl _) α).Orthogonal B := by
      simpa [isotopicMap_refl] using hmols.1.isotopicMap (.refl _) (.refl _) α (.refl _)
    rw [isCaseMOLS_iff_rc_eq_st c horth]
    intro i j
    rw [LatinSquare.isotopicMap_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.refl_apply,
      stCode_congr_symA c (B i j) (hα (A i j))]
    exact hrc i j
  | symBPerm A B β hβ =>
    have horth : A.Orthogonal (B.isotopicMap (.refl _) (.refl _) β) := by
      simpa [isotopicMap_refl] using hmols.1.isotopicMap (.refl _) (.refl _) (.refl _) β
    rw [isCaseMOLS_iff_rc_eq_st c horth]
    intro i j
    rw [LatinSquare.isotopicMap_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.refl_apply,
      stCode_congr_symB c (A i j) (hβ (B i j))]
    exact hrc i j
  | transpose A B hc =>
    rw [isCaseMOLS_iff_rc_eq_st c (orthogonal_transpose hmols.1)]
    intro i j
    rw [LatinSquare.transpose_apply, LatinSquare.transpose_apply,
      rcCode_transpose_of_ne_case4 hc i j]
    exact hrc j i
  | swap A B hc =>
    rw [isCaseMOLS_iff_rc_eq_st c hmols.1.symm]
    intro i j
    rw [stCode_swap_of_ne_case2 hc (B i j) (A i j)]
    exact hrc i j

/-- Orbit equivalence relation on pairs `(A, B)` of order-`10` Latin squares generated by the six
case-preserving symmetry operations `CaseOpStep c`. -/
def CaseEquiv (c : TwoRelCase) (p q : LatinSquare (Fin 10) × LatinSquare (Fin 10)) : Prop :=
  Relation.ReflTransGen (CaseOpStep c) p q

/-- Definitional unfolding of `CaseEquiv`. -/
lemma caseEquiv_def (c : TwoRelCase) (p q : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    CaseEquiv c p q = Relation.ReflTransGen (CaseOpStep c) p q := rfl

/-- Reflexivity of `CaseEquiv`. -/
theorem CaseEquiv.refl (c : TwoRelCase) (p : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    CaseEquiv c p p := Relation.ReflTransGen.refl

/-- Single-step inclusion into `CaseEquiv`. -/
theorem CaseEquiv.step {c : TwoRelCase} {p q : LatinSquare (Fin 10) × LatinSquare (Fin 10)}
    (h : CaseOpStep c p q) : CaseEquiv c p q := Relation.ReflTransGen.single h

/-- Transitivity of `CaseEquiv`. -/
theorem CaseEquiv.trans {c : TwoRelCase}
    {p q r : LatinSquare (Fin 10) × LatinSquare (Fin 10)}
    (hpq : CaseEquiv c p q) (hqr : CaseEquiv c q r) : CaseEquiv c p r :=
  Relation.ReflTransGen.trans hpq hqr

/-- Symmetry of `CaseEquiv`. -/
theorem CaseEquiv.symm {c : TwoRelCase}
    {p q : LatinSquare (Fin 10) × LatinSquare (Fin 10)} (hpq : CaseEquiv c p q) :
    CaseEquiv c q p := by
  induction hpq with
  | refl => exact CaseEquiv.refl c p
  | tail _ hstep ih => exact CaseEquiv.trans (CaseEquiv.step hstep.symm) ih

/-- `CaseEquiv c` is an equivalence relation for every `c : TwoRelCase`. -/
theorem CaseEquiv.equivalence (c : TwoRelCase) : Equivalence (CaseEquiv c) :=
  ⟨CaseEquiv.refl c, CaseEquiv.symm, CaseEquiv.trans⟩

/-- Every orbit-equivalent pair under `CaseEquiv c` preserves `IsCaseMOLS c`. -/
theorem CaseEquiv.preserves_isCaseMOLS {c : TwoRelCase}
    {p q : LatinSquare (Fin 10) × LatinSquare (Fin 10)} (hpq : CaseEquiv c p q)
    (hmols : IsCaseMOLS c p.1 p.2) : IsCaseMOLS c q.1 q.2 := by
  induction hpq with
  | refl => exact hmols
  | tail _ hstep ih => exact hstep.preserves_isCaseMOLS ih

/-- Canonical normal-form parameterization of elements in the symmetry group generated by
`CaseOpStep c`: apply class-preserving row, column, `A`-symbol, and `B`-symbol permutations
`(rowP, colP, symAP, symBP)`, optionally swap `(A, B)`, and optionally transpose. -/
@[ext] structure ValidCaseAction (c : TwoRelCase) where
  /-- Whether to transpose both squares after permuting coordinates/symbols and optional swap. -/
  trans : Bool
  /-- Transposition is allowed only when `c ≠ .case4`. -/
  htrans : trans = true → c ≠ .case4
  /-- Whether to swap the two Latin squares after permuting coordinates and symbols. -/
  swp : Bool
  /-- Swapping the two squares is allowed only when `c ≠ .case2`. -/
  hswp : swp = true → c ≠ .case2
  /-- Row permutation preserving `rowClassCode c`. -/
  rowP : Equiv.Perm (Fin 10)
  /-- Witness that `rowP` preserves `rowClassCode c`. -/
  hrowP : PreservesClass (rowClassCode c) rowP
  /-- Column permutation preserving `colClassCode c`. -/
  colP : Equiv.Perm (Fin 10)
  /-- Witness that `colP` preserves `colClassCode c`. -/
  hcolP : PreservesClass (colClassCode c) colP
  /-- Symbol permutation for the first square preserving `symAClassCode c`. -/
  symAP : Equiv.Perm (Fin 10)
  /-- Witness that `symAP` preserves `symAClassCode c`. -/
  hsymAP : PreservesClass (symAClassCode c) symAP
  /-- Symbol permutation for the second square preserving `symBClassCode c`. -/
  symBP : Equiv.Perm (Fin 10)
  /-- Witness that `symBP` preserves `symBClassCode c`. -/
  hsymBP : PreservesClass (symBClassCode c) symBP

/-- The identity action in `ValidCaseAction c`. -/
def ValidCaseAction.id (c : TwoRelCase) : ValidCaseAction c where
  trans := false
  htrans h := Bool.noConfusion h
  swp := false
  hswp h := Bool.noConfusion h
  rowP := .refl _
  hrowP := PreservesClass.refl _
  colP := .refl _
  hcolP := PreservesClass.refl _
  symAP := .refl _
  hsymAP := PreservesClass.refl _
  symBP := .refl _
  hsymBP := PreservesClass.refl _

/-- Apply a normal-form symmetry action `act : ValidCaseAction c` to a pair `(A, B)`. -/
def ValidCaseAction.apply {c : TwoRelCase} (act : ValidCaseAction c)
    (p : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    LatinSquare (Fin 10) × LatinSquare (Fin 10) :=
  let p1 :=
    (p.1.isotopicMap act.rowP act.colP act.symAP, p.2.isotopicMap act.rowP act.colP act.symBP)
  let p2 := if act.swp then (p1.2, p1.1) else p1
  if act.trans then (p2.1.transpose, p2.2.transpose) else p2

/-- Definitional unfolding of `ValidCaseAction.apply`. -/
lemma ValidCaseAction.apply_def {c : TwoRelCase} (act : ValidCaseAction c)
    (p : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    act.apply p =
      let p1 := (p.1.isotopicMap act.rowP act.colP act.symAP,
        p.2.isotopicMap act.rowP act.colP act.symBP)
      let p2 := if act.swp then (p1.2, p1.1) else p1
      if act.trans then (p2.1.transpose, p2.2.transpose) else p2 := rfl

private def applyActionRaw (tr sw : Bool) (rowP colP symAP symBP : Equiv.Perm (Fin 10))
    (p : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    LatinSquare (Fin 10) × LatinSquare (Fin 10) :=
  let p1 := (p.1.isotopicMap rowP colP symAP, p.2.isotopicMap rowP colP symBP)
  let p2 := if sw then (p1.2, p1.1) else p1
  if tr then (p2.1.transpose, p2.2.transpose) else p2

private lemma ValidCaseAction.apply_eq_raw {c : TwoRelCase} (act : ValidCaseAction c)
    (p : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    act.apply p = applyActionRaw act.trans act.swp act.rowP act.colP act.symAP act.symBP p :=
  rfl

/-- Applying the identity action leaves every pair unchanged. -/
@[simp] theorem ValidCaseAction.apply_id (c : TwoRelCase)
    (p : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    (ValidCaseAction.id c).apply p = p := by
  ext <;> rfl

/-- Evaluating the first component of `act.apply (A, B)` at `(i, j)`. -/
theorem ValidCaseAction.apply_fst_apply {c : TwoRelCase} (act : ValidCaseAction c)
    (A B : LatinSquare (Fin 10)) (i j : Fin 10) :
    (act.apply (A, B)).1 i j =
      let r := if act.trans then j else i
      let col := if act.trans then i else j
      if act.swp then act.symBP (B (act.rowP.symm r) (act.colP.symm col))
      else act.symAP (A (act.rowP.symm r) (act.colP.symm col)) := by
  rw [ValidCaseAction.apply_def]
  cases act.trans <;> cases act.swp <;> rfl

/-- Evaluating the second component of `act.apply (A, B)` at `(i, j)`. -/
theorem ValidCaseAction.apply_snd_apply {c : TwoRelCase} (act : ValidCaseAction c)
    (A B : LatinSquare (Fin 10)) (i j : Fin 10) :
    (act.apply (A, B)).2 i j =
      let r := if act.trans then j else i
      let col := if act.trans then i else j
      if act.swp then act.symAP (A (act.rowP.symm r) (act.colP.symm col))
      else act.symBP (B (act.rowP.symm r) (act.colP.symm col)) := by
  rw [ValidCaseAction.apply_def]
  cases act.trans <;> cases act.swp <;> rfl

/-- Every normal-form action `act : ValidCaseAction c` yields a `CaseEquiv c` witness. -/
theorem ValidCaseAction.caseEquiv {c : TwoRelCase} (act : ValidCaseAction c)
    (p : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    CaseEquiv c p (act.apply p) := by
  rcases p with ⟨A, B⟩
  have h1 : CaseEquiv c (A, B)
      (A.isotopicMap act.rowP (.refl _) (.refl _), B.isotopicMap act.rowP (.refl _) (.refl _)) :=
    CaseEquiv.step (CaseOpStep.rowPerm A B act.rowP act.hrowP)
  have h2 : CaseEquiv c
      (A.isotopicMap act.rowP (.refl _) (.refl _), B.isotopicMap act.rowP (.refl _) (.refl _))
      (A.isotopicMap act.rowP act.colP (.refl _), B.isotopicMap act.rowP act.colP (.refl _)) := by
    convert CaseEquiv.step (CaseOpStep.colPerm _ _ act.colP act.hcolP) using 2
    · ext; rfl
    · ext; rfl
  have h3 : CaseEquiv c
      (A.isotopicMap act.rowP act.colP (.refl _), B.isotopicMap act.rowP act.colP (.refl _))
      (A.isotopicMap act.rowP act.colP act.symAP, B.isotopicMap act.rowP act.colP (.refl _)) := by
    convert CaseEquiv.step (CaseOpStep.symAPerm _ _ act.symAP act.hsymAP) using 2
    ext; rfl
  have h4 : CaseEquiv c
      (A.isotopicMap act.rowP act.colP act.symAP, B.isotopicMap act.rowP act.colP (.refl _))
      (A.isotopicMap act.rowP act.colP act.symAP, B.isotopicMap act.rowP act.colP act.symBP) := by
    convert CaseEquiv.step (CaseOpStep.symBPerm _ _ act.symBP act.hsymBP) using 2
    ext; rfl
  let p1 := (A.isotopicMap act.rowP act.colP act.symAP, B.isotopicMap act.rowP act.colP act.symBP)
  have hp2 : CaseEquiv c p1 (if act.swp then (p1.2, p1.1) else p1) := by
    split_ifs with hswp
    · exact CaseEquiv.step (CaseOpStep.swap p1.1 p1.2 (act.hswp hswp))
    · exact CaseEquiv.refl c p1
  let p2 := if act.swp then (p1.2, p1.1) else p1
  have hp3 : CaseEquiv c p2 (if act.trans then (p2.1.transpose, p2.2.transpose) else p2) := by
    split_ifs with htr
    · exact CaseEquiv.step (CaseOpStep.transpose p2.1 p2.2 (act.htrans htr))
    · exact CaseEquiv.refl c p2
  rw [ValidCaseAction.apply_def]
  exact ((h1.trans (h2.trans (h3.trans h4))).trans hp2).trans hp3

private lemma applyActionRaw_rowPerm (tr sw : Bool) (rowP colP symAP symBP σ : Equiv.Perm (Fin 10))
    (p : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    (let q := applyActionRaw tr sw rowP colP symAP symBP p
     (q.1.isotopicMap σ (.refl _) (.refl _), q.2.isotopicMap σ (.refl _) (.refl _))) =
      applyActionRaw tr sw (if tr then rowP else rowP.trans σ)
        (if tr then colP.trans σ else colP) symAP symBP p := by
  cases tr <;> cases sw <;>
    simp [applyActionRaw, isotopicMap_isotopicMap, isotopicMap_transpose]

private lemma applyActionRaw_colPerm (tr sw : Bool) (rowP colP symAP symBP τ : Equiv.Perm (Fin 10))
    (p : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    (let q := applyActionRaw tr sw rowP colP symAP symBP p
     (q.1.isotopicMap (.refl _) τ (.refl _), q.2.isotopicMap (.refl _) τ (.refl _))) =
      applyActionRaw tr sw (if tr then rowP.trans τ else rowP)
        (if tr then colP else colP.trans τ) symAP symBP p := by
  cases tr <;> cases sw <;>
    simp [applyActionRaw, isotopicMap_isotopicMap, isotopicMap_transpose]

private lemma applyActionRaw_symAPerm (tr sw : Bool) (rowP colP symAP symBP α : Equiv.Perm (Fin 10))
    (p : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    (let q := applyActionRaw tr sw rowP colP symAP symBP p
     (q.1.isotopicMap (.refl _) (.refl _) α, q.2)) =
      applyActionRaw tr sw rowP colP (if sw then symAP else symAP.trans α)
        (if sw then symBP.trans α else symBP) p := by
  cases tr <;> cases sw <;>
    simp [applyActionRaw, isotopicMap_isotopicMap, isotopicMap_transpose]

private lemma applyActionRaw_symBPerm (tr sw : Bool) (rowP colP symAP symBP β : Equiv.Perm (Fin 10))
    (p : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    (let q := applyActionRaw tr sw rowP colP symAP symBP p
     (q.1, q.2.isotopicMap (.refl _) (.refl _) β)) =
      applyActionRaw tr sw rowP colP (if sw then symAP.trans β else symAP)
        (if sw then symBP else symBP.trans β) p := by
  cases tr <;> cases sw <;>
    simp [applyActionRaw, isotopicMap_isotopicMap, isotopicMap_transpose]

private lemma applyActionRaw_transpose (tr sw : Bool) (rowP colP symAP symBP : Equiv.Perm (Fin 10))
    (p : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    (let q := applyActionRaw tr sw rowP colP symAP symBP p; (q.1.transpose, q.2.transpose)) =
      applyActionRaw (!tr) sw rowP colP symAP symBP p := by
  cases tr <;> cases sw <;> simp [applyActionRaw]

private lemma applyActionRaw_swap (tr sw : Bool) (rowP colP symAP symBP : Equiv.Perm (Fin 10))
    (p : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    (let q := applyActionRaw tr sw rowP colP symAP symBP p; (q.2, q.1)) =
      applyActionRaw tr (!sw) rowP colP symAP symBP p := by
  cases tr <;> cases sw <;> simp [applyActionRaw]

private def ValidCaseAction.postRowPerm {c : TwoRelCase} (act : ValidCaseAction c)
    (σ : Equiv.Perm (Fin 10)) (hσ : PreservesClass (rowClassCode c) σ) : ValidCaseAction c :=
  if htr : act.trans = true then
    { act with
      colP := act.colP.trans σ
      hcolP := act.hcolP.trans
        (hσ.congr_code (rowClassCode_eq_colClassCode_of_ne_case4 (act.htrans htr))) }
  else { act with rowP := act.rowP.trans σ, hrowP := act.hrowP.trans hσ }

private def ValidCaseAction.postColPerm {c : TwoRelCase} (act : ValidCaseAction c)
    (τ : Equiv.Perm (Fin 10)) (hτ : PreservesClass (colClassCode c) τ) : ValidCaseAction c :=
  if htr : act.trans = true then
    { act with
      rowP := act.rowP.trans τ
      hrowP := act.hrowP.trans
        (hτ.congr_code (rowClassCode_eq_colClassCode_of_ne_case4 (act.htrans htr)).symm) }
  else { act with colP := act.colP.trans τ, hcolP := act.hcolP.trans hτ }

private def ValidCaseAction.postSymAPerm {c : TwoRelCase} (act : ValidCaseAction c)
    (α : Equiv.Perm (Fin 10)) (hα : PreservesClass (symAClassCode c) α) : ValidCaseAction c :=
  if hsw : act.swp = true then
    { act with
      symBP := act.symBP.trans α
      hsymBP := act.hsymBP.trans
        (hα.congr_code (symAClassCode_eq_symBClassCode_of_ne_case2 (act.hswp hsw))) }
  else { act with symAP := act.symAP.trans α, hsymAP := act.hsymAP.trans hα }

private def ValidCaseAction.postSymBPerm {c : TwoRelCase} (act : ValidCaseAction c)
    (β : Equiv.Perm (Fin 10)) (hβ : PreservesClass (symBClassCode c) β) : ValidCaseAction c :=
  if hsw : act.swp = true then
    { act with
      symAP := act.symAP.trans β
      hsymAP := act.hsymAP.trans
        (hβ.congr_code (symAClassCode_eq_symBClassCode_of_ne_case2 (act.hswp hsw)).symm) }
  else { act with symBP := act.symBP.trans β, hsymBP := act.hsymBP.trans hβ }

private lemma ValidCaseAction.apply_postStep {c : TwoRelCase} (act : ValidCaseAction c)
    {p q r : LatinSquare (Fin 10) × LatinSquare (Fin 10)} (hq : act.apply p = q)
    (hstep : CaseOpStep c q r) : ∃ act' : ValidCaseAction c, act'.apply p = r := by
  cases hstep with
  | rowPerm A B σ hσ =>
    refine ⟨act.postRowPerm σ hσ, ?_⟩
    rw [show A = (act.apply p).1 from congrArg Prod.fst hq.symm,
      show B = (act.apply p).2 from congrArg Prod.snd hq.symm, apply_eq_raw, apply_eq_raw]
    dsimp only [postRowPerm]; by_cases htr : act.trans = true <;> simp [htr, applyActionRaw_rowPerm]
  | colPerm A B τ hτ =>
    refine ⟨act.postColPerm τ hτ, ?_⟩
    rw [show A = (act.apply p).1 from congrArg Prod.fst hq.symm,
      show B = (act.apply p).2 from congrArg Prod.snd hq.symm, apply_eq_raw, apply_eq_raw]
    dsimp only [postColPerm]; by_cases htr : act.trans = true <;> simp [htr, applyActionRaw_colPerm]
  | symAPerm A B α hα =>
    refine ⟨act.postSymAPerm α hα, ?_⟩
    rw [show A = (act.apply p).1 from congrArg Prod.fst hq.symm,
      show B = (act.apply p).2 from congrArg Prod.snd hq.symm, apply_eq_raw, apply_eq_raw]
    dsimp only [postSymAPerm]
    by_cases hsw : act.swp = true <;> simp [hsw, applyActionRaw_symAPerm]
  | symBPerm A B β hβ =>
    refine ⟨act.postSymBPerm β hβ, ?_⟩
    rw [show A = (act.apply p).1 from congrArg Prod.fst hq.symm,
      show B = (act.apply p).2 from congrArg Prod.snd hq.symm, apply_eq_raw, apply_eq_raw]
    dsimp only [postSymBPerm]
    by_cases hsw : act.swp = true <;> simp [hsw, applyActionRaw_symBPerm]
  | transpose A B hc =>
    refine ⟨{ act with trans := !act.trans, htrans := fun _ ↦ hc }, ?_⟩
    rw [show A = (act.apply p).1 from congrArg Prod.fst hq.symm,
      show B = (act.apply p).2 from congrArg Prod.snd hq.symm, apply_eq_raw, apply_eq_raw]
    exact (applyActionRaw_transpose act.trans act.swp act.rowP act.colP act.symAP
      act.symBP p).symm
  | swap A B hc =>
    refine ⟨{ act with swp := !act.swp, hswp := fun _ ↦ hc }, ?_⟩
    rw [show A = (act.apply p).1 from congrArg Prod.fst hq.symm,
      show B = (act.apply p).2 from congrArg Prod.snd hq.symm, apply_eq_raw, apply_eq_raw]
    exact (applyActionRaw_swap act.trans act.swp act.rowP act.colP act.symAP act.symBP p).symm

/-- Two pairs of order-`10` Latin squares are equivalent under `CaseEquiv c` if and only if they
are related by a canonical normal-form action `act : ValidCaseAction c`. -/
theorem caseEquiv_iff_exists_validCaseAction {c : TwoRelCase}
    {p p' : LatinSquare (Fin 10) × LatinSquare (Fin 10)} :
    CaseEquiv c p p' ↔ ∃ act : ValidCaseAction c, act.apply p = p' := by
  refine ⟨fun h ↦ ?_, fun ⟨act, h⟩ ↦ h ▸ act.caseEquiv p⟩
  induction h with
  | refl => exact ⟨ValidCaseAction.id c, ValidCaseAction.apply_id c p⟩
  | tail _ hstep ih =>
    rcases ih with ⟨act, hq⟩
    exact act.apply_postStep hq hstep

/-- Applying any `act : ValidCaseAction c` preserves `IsCaseMOLS c`. -/
theorem ValidCaseAction.preserves_isCaseMOLS {c : TwoRelCase} (act : ValidCaseAction c)
    {p : LatinSquare (Fin 10) × LatinSquare (Fin 10)} (hmols : IsCaseMOLS c p.1 p.2) :
    IsCaseMOLS c (act.apply p).1 (act.apply p).2 :=
  (act.caseEquiv p).preserves_isCaseMOLS hmols

end CaseEquiv

/-! ### Entry ordering, lexicographic square/pair orders, and minimal pairs -/

section OrderingAndMinimality

/-- Delisle's linear ordering of the `100` matrix cells `(i, j) : Fin 10 × Fin 10`: column `0`
(`(0, 0), ..., (9, 0)`) at indices `0..9`, row `0` (`(0, 1), ..., (0, 9)`) at indices `10..18`,
and the remaining `9 × 9` subsquare `(1, 1), ..., (9, 9)` in row-major order at `19..99`. -/
def entryPosEquiv : Fin 100 ≃ Fin 10 × Fin 10 where
  toFun k :=
    if hk1 : k.1 < 10 then (⟨k.1, hk1⟩, 0)
    else if hk2 : k.1 < 19 then (0, ⟨k.1 - 9, by omega⟩)
    else (⟨(k.1 - 19) / 9 + 1, by omega⟩, ⟨(k.1 - 19) % 9 + 1, by omega⟩)
  invFun p :=
    if p.2.1 = 0 then ⟨p.1.1, by omega⟩
    else if p.1.1 = 0 then ⟨9 + p.2.1, by omega⟩
    else ⟨19 + 9 * (p.1.1 - 1) + (p.2.1 - 1), by omega⟩
  left_inv k := by
    dsimp only
    by_cases hk1 : k.1 < 10
    · simp [hk1]
    · by_cases hk2 : k.1 < 19
      · have hne : k.1 - 9 ≠ 0 := by omega
        simp [hk1, hk2, hne, Fin.ext_iff]; omega
      · simp [hk1, hk2, Fin.ext_iff]
        have hdiv := Nat.div_add_mod (k.1 - 19) 9
        omega
  right_inv p := by
    dsimp only; rcases p with ⟨i, j⟩
    by_cases hj : j.1 = 0
    · simp [hj, i.isLt, Fin.ext_iff]
    · by_cases hi : i.1 = 0
      · have hjlt := j.isLt
        have hn1 : ¬ (9 + j.1 < 10) := by omega
        have h2 : 9 + j.1 < 19 := by omega
        simp [hj, hi, hn1, h2, Fin.ext_iff]
      · have hilt := i.isLt; have hjlt := j.isLt
        have hn1 : ¬ (19 + 9 * (i.1 - 1) + (j.1 - 1) < 10) := by omega
        have hn2 : ¬ (19 + 9 * (i.1 - 1) + (j.1 - 1) < 19) := by omega
        have hrem : 19 + 9 * (i.1 - 1) + (j.1 - 1) - 19 = 9 * (i.1 - 1) + (j.1 - 1) := by omega
        suffices (⟨(19 + 9 * (i.1 - 1) + (j.1 - 1) - 19) / 9 + 1, by omega⟩,
            ⟨(19 + 9 * (i.1 - 1) + (j.1 - 1) - 19) % 9 + 1, by omega⟩) = (i, j) by
          simpa [hj, hi, hn1, hn2] using this
        ext <;> dsimp
        · rw [hrem, Nat.mul_add_div (by decide : 0 < 9), Nat.div_eq_of_lt (by omega)]; omega
        · rw [hrem, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega

/-- Definitional unfolding of `entryPosEquiv`. -/
lemma entryPosEquiv_def :
    entryPosEquiv = ⟨entryPosEquiv.toFun, entryPosEquiv.invFun,
      entryPosEquiv.left_inv, entryPosEquiv.right_inv⟩ := rfl

/-- Evaluating `entryPosEquiv` at index `i.1` (`0..9`) gives `(i, 0)`. -/
lemma entryPosEquiv_col0 (i : Fin 10) : entryPosEquiv ⟨i.1, by omega⟩ = (i, 0) := by
  dsimp [entryPosEquiv]; simp [i.isLt]

/-- Evaluating `entryPosEquiv` at index `9 + j.1` (`10..18`, for `j ≠ 0`) gives `(0, j)`. -/
lemma entryPosEquiv_row0 {j : Fin 10} (hj : j ≠ 0) :
    entryPosEquiv ⟨9 + j.1, by omega⟩ = (0, j) := by
  have hj1 : j.1 ≠ 0 := Fin.val_ne_of_ne hj
  have hlt := j.isLt
  have hn1 : ¬ (9 + j.1 < 10) := by omega
  have h2 : 9 + j.1 < 19 := by omega
  dsimp [entryPosEquiv]; simp [hn1, h2]

/-- Inverse of `entryPosEquiv` at column-`0` position `(i, 0)` equals `⟨i.1, _⟩`. -/
@[simp, grind =] lemma entryPosEquiv_symm_col0 (i : Fin 10) :
    entryPosEquiv.symm (i, 0) = ⟨i.1, by omega⟩ := rfl

/-- Inverse of `entryPosEquiv` at row-`0` position `(0, j)` (`j ≠ 0`) equals `⟨9 + j.1, _⟩`. -/
lemma entryPosEquiv_symm_row0 {j : Fin 10} (hj : j ≠ 0) :
    entryPosEquiv.symm (0, j) = ⟨9 + j.1, by omega⟩ := by
  have hj1 : j.1 ≠ 0 := Fin.val_ne_of_ne hj
  dsimp [entryPosEquiv]; simp [hj1]

/-- Evaluating `entryPosEquiv` at `0` yields `(0, 0)`. -/
@[simp, grind =] lemma entryPosEquiv_zero : entryPosEquiv 0 = (0, 0) := entryPosEquiv_col0 0

/-- Evaluating `entryPosEquiv` at `1` yields `(1, 0)`. -/
@[simp, grind =] lemma entryPosEquiv_one : entryPosEquiv 1 = (1, 0) := entryPosEquiv_col0 1

/-- Evaluating `entryPosEquiv` at `2` yields `(2, 0)`. -/
@[simp, grind =] lemma entryPosEquiv_two : entryPosEquiv 2 = (2, 0) := entryPosEquiv_col0 2

/-- Evaluating `entryPosEquiv` at `10` yields `(0, 1)`. -/
@[simp, grind =] lemma entryPosEquiv_ten : entryPosEquiv 10 = (0, 1) :=
  entryPosEquiv_row0 (by decide : (1 : Fin 10) ≠ 0)

/-- Lexicographic strict order on pairs of symbols `Fin 10 × Fin 10`. -/
def pairSymLT (a b : Fin 10 × Fin 10) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- Definitional unfolding of `pairSymLT`. -/
lemma pairSymLT_def (a b : Fin 10 × Fin 10) :
    pairSymLT a b = (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) := rfl

/-- Characterization of `pairSymLT`. -/
@[simp, grind =] lemma pairSymLT_iff (a b : Fin 10 × Fin 10) :
    pairSymLT a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := Iff.rfl

/-- Decidability of `pairSymLT`. -/
instance instDecidableRelPairSymLT : DecidableRel pairSymLT := fun a b ↦
  inferInstanceAs (Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)))

/-- `pairSymLT` is irreflexive. -/
theorem pairSymLT_irrefl {a : Fin 10 × Fin 10} : ¬ pairSymLT a a := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

/-- `pairSymLT` is transitive. -/
theorem pairSymLT_trans {a b c : Fin 10 × Fin 10}
    (hab : pairSymLT a b) (hbc : pairSymLT b c) : pairSymLT a c := by
  rcases hab with h1 | ⟨e1, h1⟩ <;> rcases hbc with h2 | ⟨e2, h2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩

/-- `pairSymLT` satisfies trichotomy. -/
theorem pairSymLT_trichotomy (a b : Fin 10 × Fin 10) :
    pairSymLT a b ∨ a = b ∨ pairSymLT b a := by
  rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_trichotomy a.2 b.2 with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl h1))

private lemma lexFin100_trans {α : Type*} {r : α → α → Prop}
    (htr : ∀ {x y z}, r x y → r y z → r x z) {f g h : Fin 100 → α}
    (hfg : ∃ k : Fin 100, (∀ m : Fin 100, m < k → f m = g m) ∧ r (f k) (g k))
    (hgh : ∃ k : Fin 100, (∀ m : Fin 100, m < k → g m = h m) ∧ r (g k) (h k)) :
    ∃ k : Fin 100, (∀ m : Fin 100, m < k → f m = h m) ∧ r (f k) (h k) := by
  rcases hfg with ⟨k₁, h1eq, h1lt⟩; rcases hgh with ⟨k₂, h2eq, h2lt⟩
  rcases lt_trichotomy k₁ k₂ with hk | rfl | hk
  · exact ⟨k₁, fun m hm ↦ (h1eq m hm).trans (h2eq m (hm.trans hk)), h2eq k₁ hk ▸ h1lt⟩
  · exact ⟨k₁, fun m hm ↦ (h1eq m hm).trans (h2eq m hm), htr h1lt h2lt⟩
  · exact ⟨k₂, fun m hm ↦ (h1eq m (hm.trans hk)).trans (h2eq m hm), (h1eq k₂ hk).symm ▸ h2lt⟩

private lemma lexFin100_trichotomy {α : Type*} {r : α → α → Prop}
    (htri : ∀ x y, r x y ∨ x = y ∨ r y x) (f g : Fin 100 → α) :
    (∃ k : Fin 100, (∀ m : Fin 100, m < k → f m = g m) ∧ r (f k) (g k)) ∨ f = g ∨
    (∃ k : Fin 100, (∀ m : Fin 100, m < k → g m = f m) ∧ r (g k) (f k)) := by
  classical
  let D : Finset (Fin 100) := Finset.univ.filter fun k ↦ f k ≠ g k
  by_cases hD : D.Nonempty
  · let k := D.min' hD
    have hk_ne : f k ≠ g k := (Finset.mem_filter.mp (D.min'_mem hD)).2
    have hagree : ∀ m : Fin 100, m < k → f m = g m := fun m hm ↦ by
      by_contra hne
      exact absurd (D.min'_le m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩)) (not_le_of_gt hm)
    rcases htri (f k) (g k) with hlt | heq | hgt
    · exact Or.inl ⟨k, hagree, hlt⟩
    · exact absurd heq hk_ne
    · exact Or.inr (Or.inr ⟨k, fun m hm ↦ (hagree m hm).symm, hgt⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hD
    refine Or.inr (Or.inl (funext fun m ↦ ?_))
    by_contra hne
    have hmD : m ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩
    rw [hD] at hmD; exact Finset.notMem_empty m hmD

/-- Lexicographic strict order on `LatinSquare (Fin 10)` along `entryPosEquiv`. -/
def squareLT (A A' : LatinSquare (Fin 10)) : Prop :=
  ∃ k : Fin 100,
    (∀ m : Fin 100, m < k →
      A (entryPosEquiv m).1 (entryPosEquiv m).2 =
        A' (entryPosEquiv m).1 (entryPosEquiv m).2) ∧
    A (entryPosEquiv k).1 (entryPosEquiv k).2 <
      A' (entryPosEquiv k).1 (entryPosEquiv k).2

/-- Definitional unfolding of `squareLT`. -/
lemma squareLT_def (A A' : LatinSquare (Fin 10)) :
    squareLT A A' =
      (∃ k : Fin 100,
        (∀ m : Fin 100, m < k →
          A (entryPosEquiv m).1 (entryPosEquiv m).2 =
            A' (entryPosEquiv m).1 (entryPosEquiv m).2) ∧
        A (entryPosEquiv k).1 (entryPosEquiv k).2 <
          A' (entryPosEquiv k).1 (entryPosEquiv k).2) := rfl

/-- Characterization of `squareLT`. -/
@[simp, grind =] lemma squareLT_iff (A A' : LatinSquare (Fin 10)) :
    squareLT A A' ↔
      ∃ k : Fin 100,
        (∀ m : Fin 100, m < k →
          A (entryPosEquiv m).1 (entryPosEquiv m).2 =
            A' (entryPosEquiv m).1 (entryPosEquiv m).2) ∧
        A (entryPosEquiv k).1 (entryPosEquiv k).2 <
          A' (entryPosEquiv k).1 (entryPosEquiv k).2 := Iff.rfl

/-- `squareLT` is irreflexive. -/
theorem squareLT_irrefl {A : LatinSquare (Fin 10)} : ¬ squareLT A A := by
  rintro ⟨_, _, hk⟩; exact lt_irrefl _ hk

/-- `squareLT` is transitive. -/
theorem squareLT_trans {A B C : LatinSquare (Fin 10)}
    (hAB : squareLT A B) (hBC : squareLT B C) : squareLT A C :=
  lexFin100_trans (r := (· < ·))
    (f := fun k ↦ A (entryPosEquiv k).1 (entryPosEquiv k).2)
    (g := fun k ↦ B (entryPosEquiv k).1 (entryPosEquiv k).2)
    (h := fun k ↦ C (entryPosEquiv k).1 (entryPosEquiv k).2)
    (fun h1 h2 ↦ lt_trans h1 h2)
    ((squareLT_iff A B).mp hAB) ((squareLT_iff B C).mp hBC)

/-- `squareLT` satisfies trichotomy. -/
theorem squareLT_trichotomy (A B : LatinSquare (Fin 10)) :
    squareLT A B ∨ A = B ∨ squareLT B A := by
  rcases lexFin100_trichotomy (fun x y : Fin 10 ↦ lt_trichotomy x y)
      (fun k ↦ A (entryPosEquiv k).1 (entryPosEquiv k).2)
      (fun k ↦ B (entryPosEquiv k).1 (entryPosEquiv k).2) with h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl (LatinSquare.ext fun i j ↦ ?_))
    obtain ⟨k, hk⟩ := entryPosEquiv.surjective (i, j)
    have hfun := congrFun h k; rw [hk] at hfun; exact hfun
  · exact Or.inr (Or.inr h)

/-- Column-`0` prefix bound implied by `squareLT A B`. -/
theorem squareLT.col0_le_of_lt_eq {A B : LatinSquare (Fin 10)} (h : squareLT A B) (i : Fin 10)
    (heq : ∀ r : Fin 10, r < i → A r 0 = B r 0) : A i 0 ≤ B i 0 := by
  rcases h with ⟨k, hkeq, hklt⟩
  let ki : Fin 100 := ⟨i.1, by omega⟩
  rcases lt_trichotomy k ki with hlt | hke | hgt
  · have hkv : k.1 < i.1 := hlt
    let r : Fin 10 := ⟨k.1, lt_trans hkv i.isLt⟩
    have hr_pos : entryPosEquiv k = (r, 0) := entryPosEquiv_col0 r
    rw [hr_pos] at hklt
    exact absurd (heq r hkv) (ne_of_lt hklt)
  · rw [hke, entryPosEquiv_col0 i] at hklt; exact le_of_lt hklt
  · have hpos := hkeq ki hgt; rw [entryPosEquiv_col0 i] at hpos; exact le_of_eq hpos

/-- Lexicographic strict order on pairs of order-`10` Latin squares along `entryPosEquiv` with
`pairSymLT` on symbol pairs. -/
def pairLT (p p' : LatinSquare (Fin 10) × LatinSquare (Fin 10)) : Prop :=
  ∃ k : Fin 100,
    (∀ m : Fin 100, m < k →
      (p.1 (entryPosEquiv m).1 (entryPosEquiv m).2,
       p.2 (entryPosEquiv m).1 (entryPosEquiv m).2) =
      (p'.1 (entryPosEquiv m).1 (entryPosEquiv m).2,
       p'.2 (entryPosEquiv m).1 (entryPosEquiv m).2)) ∧
    pairSymLT
      (p.1 (entryPosEquiv k).1 (entryPosEquiv k).2,
       p.2 (entryPosEquiv k).1 (entryPosEquiv k).2)
      (p'.1 (entryPosEquiv k).1 (entryPosEquiv k).2,
       p'.2 (entryPosEquiv k).1 (entryPosEquiv k).2)

/-- Definitional unfolding of `pairLT`. -/
lemma pairLT_def (p p' : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    pairLT p p' =
      (∃ k : Fin 100,
        (∀ m : Fin 100, m < k →
          (p.1 (entryPosEquiv m).1 (entryPosEquiv m).2,
           p.2 (entryPosEquiv m).1 (entryPosEquiv m).2) =
          (p'.1 (entryPosEquiv m).1 (entryPosEquiv m).2,
           p'.2 (entryPosEquiv m).1 (entryPosEquiv m).2)) ∧
        pairSymLT
          (p.1 (entryPosEquiv k).1 (entryPosEquiv k).2,
           p.2 (entryPosEquiv k).1 (entryPosEquiv k).2)
          (p'.1 (entryPosEquiv k).1 (entryPosEquiv k).2,
           p'.2 (entryPosEquiv k).1 (entryPosEquiv k).2)) := rfl

/-- Characterization of `pairLT`. -/
@[simp, grind =] lemma pairLT_iff (p p' : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    pairLT p p' ↔
      ∃ k : Fin 100,
        (∀ m : Fin 100, m < k →
          (p.1 (entryPosEquiv m).1 (entryPosEquiv m).2,
           p.2 (entryPosEquiv m).1 (entryPosEquiv m).2) =
          (p'.1 (entryPosEquiv m).1 (entryPosEquiv m).2,
           p'.2 (entryPosEquiv m).1 (entryPosEquiv m).2)) ∧
        pairSymLT
          (p.1 (entryPosEquiv k).1 (entryPosEquiv k).2,
           p.2 (entryPosEquiv k).1 (entryPosEquiv k).2)
          (p'.1 (entryPosEquiv k).1 (entryPosEquiv k).2,
           p'.2 (entryPosEquiv k).1 (entryPosEquiv k).2) := Iff.rfl

/-- `pairLT` is irreflexive. -/
theorem pairLT_irrefl {p : LatinSquare (Fin 10) × LatinSquare (Fin 10)} : ¬ pairLT p p := by
  rintro ⟨_, _, hk⟩; exact pairSymLT_irrefl hk

/-- `pairLT` is transitive. -/
theorem pairLT_trans {p q r : LatinSquare (Fin 10) × LatinSquare (Fin 10)}
    (hpq : pairLT p q) (hqr : pairLT q r) : pairLT p r :=
  lexFin100_trans (r := pairSymLT)
    (f := fun k ↦ (p.1 (entryPosEquiv k).1 (entryPosEquiv k).2,
      p.2 (entryPosEquiv k).1 (entryPosEquiv k).2))
    (g := fun k ↦ (q.1 (entryPosEquiv k).1 (entryPosEquiv k).2,
      q.2 (entryPosEquiv k).1 (entryPosEquiv k).2))
    (h := fun k ↦ (r.1 (entryPosEquiv k).1 (entryPosEquiv k).2,
      r.2 (entryPosEquiv k).1 (entryPosEquiv k).2))
    (fun h1 h2 ↦ pairSymLT_trans h1 h2)
    ((pairLT_iff p q).mp hpq) ((pairLT_iff q r).mp hqr)

/-- `pairLT` satisfies trichotomy. -/
theorem pairLT_trichotomy (p q : LatinSquare (Fin 10) × LatinSquare (Fin 10)) :
    pairLT p q ∨ p = q ∨ pairLT q p := by
  rcases lexFin100_trichotomy pairSymLT_trichotomy
      (fun k ↦ (p.1 (entryPosEquiv k).1 (entryPosEquiv k).2,
        p.2 (entryPosEquiv k).1 (entryPosEquiv k).2))
      (fun k ↦ (q.1 (entryPosEquiv k).1 (entryPosEquiv k).2,
        q.2 (entryPosEquiv k).1 (entryPosEquiv k).2)) with h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl (Prod.ext (LatinSquare.ext fun i j ↦ ?_) (LatinSquare.ext fun i j ↦ ?_)))
    · obtain ⟨k, hk⟩ := entryPosEquiv.surjective (i, j)
      have hfun := congrArg Prod.fst (congrFun h k); rw [hk] at hfun; exact hfun
    · obtain ⟨k, hk⟩ := entryPosEquiv.surjective (i, j)
      have hfun := congrArg Prod.snd (congrFun h k); rw [hk] at hfun; exact hfun
  · exact Or.inr (Or.inr h)

/-- Swapping `(A, B)` to `(B, A)` decreases the pair under `pairLT` if and only if `squareLT B A`.
-/
theorem pairLT_swap_iff_squareLT (A B : LatinSquare (Fin 10)) :
    pairLT (B, A) (A, B) ↔ squareLT B A := by
  constructor
  · rintro ⟨k, hkeq, hklt⟩
    refine ⟨k, fun m hm ↦ (Prod.mk.inj (hkeq m hm)).1, ?_⟩
    rcases hklt with hlt | ⟨heq, hlt⟩
    · exact hlt
    · exact absurd heq (ne_of_gt hlt)
  · rintro ⟨k, hkeq, hklt⟩
    exact ⟨k, fun m hm ↦ Prod.ext (hkeq m hm) (hkeq m hm).symm, Or.inl hklt⟩

/-- Witnessing `pairLT` from the first position `k : Fin 100` where `(A', B')` and `(A, B)` differ.
-/
theorem pairLT_of_first_diff {A' B' A B : LatinSquare (Fin 10)} (k : Fin 100)
    (heq : ∀ m : Fin 100, m < k →
      (A' (entryPosEquiv m).1 (entryPosEquiv m).2,
       B' (entryPosEquiv m).1 (entryPosEquiv m).2) =
      (A (entryPosEquiv m).1 (entryPosEquiv m).2,
       B (entryPosEquiv m).1 (entryPosEquiv m).2))
    (hlt : pairSymLT
      (A' (entryPosEquiv k).1 (entryPosEquiv k).2,
       B' (entryPosEquiv k).1 (entryPosEquiv k).2)
      (A (entryPosEquiv k).1 (entryPosEquiv k).2,
       B (entryPosEquiv k).1 (entryPosEquiv k).2)) :
    pairLT (A', B') (A, B) := ⟨k, heq, hlt⟩

/-- Witnessing `pairLT` from a position `p₀ : Fin 10 × Fin 10` where earlier positions match. -/
theorem pairLT_of_first_diff_pos {A' B' A B : LatinSquare (Fin 10)} (p₀ : Fin 10 × Fin 10)
    (heq : ∀ p : Fin 10 × Fin 10, entryPosEquiv.symm p < entryPosEquiv.symm p₀ →
      (A' p.1 p.2, B' p.1 p.2) = (A p.1 p.2, B p.1 p.2))
    (hlt : pairSymLT (A' p₀.1 p₀.2, B' p₀.1 p₀.2) (A p₀.1 p₀.2, B p₀.1 p₀.2)) :
    pairLT (A', B') (A, B) := by
  refine pairLT_of_first_diff (entryPosEquiv.symm p₀) (fun m hm ↦ ?_) (by simpa using hlt)
  apply heq; simpa using hm

/-- Witnessing `pairLT` from the first discrepancy along column `0`. -/
theorem pairLT_of_col0_diff {A' B' A B : LatinSquare (Fin 10)} (i₀ : Fin 10)
    (heq : ∀ r : Fin 10, r < i₀ → A' r 0 = A r 0 ∧ B' r 0 = B r 0)
    (hlt : pairSymLT (A' i₀ 0, B' i₀ 0) (A i₀ 0, B i₀ 0)) :
    pairLT (A', B') (A, B) := by
  refine pairLT_of_first_diff ⟨i₀.1, by omega⟩ (fun m hm ↦ ?_)
    (by rw [entryPosEquiv_col0 i₀]; exact hlt)
  have hmv : m.1 < i₀.1 := hm
  let r : Fin 10 := ⟨m.1, lt_trans hmv i₀.isLt⟩
  have hr : entryPosEquiv m = (r, 0) := entryPosEquiv_col0 r
  rw [hr]
  exact Prod.ext (heq r hmv).1 (heq r hmv).2

/-- Witnessing `pairLT` from agreement on all of column `0` and a discrepancy along row `0`. -/
theorem pairLT_of_row0_diff {A' B' A B : LatinSquare (Fin 10)} (j₀ : Fin 10)
    (hcol0 : ∀ r : Fin 10, A' r 0 = A r 0 ∧ B' r 0 = B r 0)
    (hrow0 : ∀ c : Fin 10, c < j₀ → A' 0 c = A 0 c ∧ B' 0 c = B 0 c)
    (hlt : pairSymLT (A' 0 j₀, B' 0 j₀) (A 0 j₀, B 0 j₀)) :
    pairLT (A', B') (A, B) := by
  by_cases hj₀ : j₀ = 0
  · subst hj₀; rw [(hcol0 0).1, (hcol0 0).2] at hlt; exact absurd hlt pairSymLT_irrefl
  · refine pairLT_of_first_diff ⟨9 + j₀.1, by omega⟩ (fun m hm ↦ ?_)
        (by rw [entryPosEquiv_row0 hj₀]; exact hlt)
    have hmv : m.1 < 9 + j₀.1 := hm
    by_cases hm10 : m.1 < 10
    · let r : Fin 10 := ⟨m.1, hm10⟩
      rw [show entryPosEquiv m = (r, 0) from entryPosEquiv_col0 r]
      exact Prod.ext (hcol0 r).1 (hcol0 r).2
    · have hjlt := j₀.isLt
      let c : Fin 10 := ⟨m.1 - 9, by omega⟩
      have hcne : c ≠ 0 := Fin.ne_of_val_ne (by change m.1 - 9 ≠ 0; omega)
      have hc_lt : c < j₀ := Fin.mk_lt_mk.mpr (by omega)
      have hc : entryPosEquiv m = (0, c) := by
        rw [← entryPosEquiv_row0 hcne]; congr 1; ext; change m.1 = 9 + (m.1 - 9); omega
      rw [hc]; exact Prod.ext (hrow0 c hc_lt).1 (hrow0 c hc_lt).2

/-- A pair `(A, B)` of order-`10` Latin squares is minimal in its `CaseEquiv c` orbit when
`IsCaseMOLS c A B` holds and no `CaseEquiv c`-equivalent pair is strictly smaller under `pairLT`.
-/
def IsMinimalCasePair (c : TwoRelCase) (A B : LatinSquare (Fin 10)) : Prop :=
  IsCaseMOLS c A B ∧ ∀ A' B', CaseEquiv c (A, B) (A', B') → ¬ pairLT (A', B') (A, B)

/-- Definitional unfolding of `IsMinimalCasePair`. -/
lemma isMinimalCasePair_def (c : TwoRelCase) (A B : LatinSquare (Fin 10)) :
    IsMinimalCasePair c A B =
      (IsCaseMOLS c A B ∧ ∀ A' B', CaseEquiv c (A, B) (A', B') → ¬ pairLT (A', B') (A, B)) :=
  rfl

/-- Characterization of `IsMinimalCasePair`. -/
@[simp, grind =] lemma isMinimalCasePair_iff (c : TwoRelCase) (A B : LatinSquare (Fin 10)) :
    IsMinimalCasePair c A B ↔
      IsCaseMOLS c A B ∧ ∀ A' B', CaseEquiv c (A, B) (A', B') → ¬ pairLT (A', B') (A, B) :=
  Iff.rfl

/-- Characterization of `IsMinimalCasePair` via normal-form actions `ValidCaseAction c`. -/
theorem isMinimalCasePair_iff_validCaseAction (c : TwoRelCase) (A B : LatinSquare (Fin 10)) :
    IsMinimalCasePair c A B ↔
      IsCaseMOLS c A B ∧ ∀ act : ValidCaseAction c, ¬ pairLT (act.apply (A, B)) (A, B) := by
  rw [isMinimalCasePair_iff]
  refine and_congr_right fun _ ↦ ⟨fun h act ↦ h _ _ (act.caseEquiv (A, B)), fun h A' B' hce ↦ ?_⟩
  obtain ⟨act, hact⟩ := caseEquiv_iff_exists_validCaseAction.mp hce
  exact hact ▸ h act

/-- Every `IsCaseMOLS c A B` pair is `CaseEquiv c`-equivalent to a minimal pair
`IsMinimalCasePair c A' B'`. -/
theorem exists_isMinimalCasePair_equiv {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (hmols : IsCaseMOLS c A B) :
    ∃ A' B' : LatinSquare (Fin 10), CaseEquiv c (A, B) (A', B') ∧ IsMinimalCasePair c A' B' := by
  have _ : Finite (LatinSquare (Fin 10)) :=
    Finite.of_injective LatinSquare.toFun fun L₁ L₂ h ↦
      LatinSquare.ext fun i j ↦ congrFun (congrFun h i) j
  let S := {p : LatinSquare (Fin 10) × LatinSquare (Fin 10) // CaseEquiv c (A, B) p}
  let r : S → S → Prop := fun x y ↦ pairLT x.1 y.1
  have _ : IsTrans S r := ⟨fun _ _ _ hxy hyz ↦ pairLT_trans hxy hyz⟩
  have _ : Std.Irrefl r := ⟨fun _ hx ↦ pairLT_irrefl hx⟩
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  let m := hwf.min Set.univ ⟨⟨(A, B), CaseEquiv.refl c (A, B)⟩, Set.mem_univ _⟩
  refine ⟨m.1.1, m.1.2, m.2, m.2.preserves_isCaseMOLS hmols, fun A'' B'' hce hlt ↦ ?_⟩
  exact hwf.not_lt_min Set.univ (Set.mem_univ ⟨(A'', B''), m.2.trans hce⟩) hlt

end OrderingAndMinimality

/-! ### Delisle's symmetry-breaking conditions on minimal pairs -/

section SymmetryBreakingProps

/-- Transpose symmetry-breaking condition: in every case other than `case4`, a minimal pair `(A, B)`
satisfies `pairSymLT (A 1 0, B 1 0) (A 0 1, B 0 1)`. -/
theorem prop_min_trans {c : TwoRelCase} {A B : LatinSquare (Fin 10)} (hc : c ≠ .case4)
    (hmin : IsMinimalCasePair c A B) :
    pairSymLT (A 1 0, B 1 0) (A 0 1, B 0 1) := by
  have hneq : (A 1 0, B 1 0) ≠ (A 0 1, B 0 1) := fun h ↦ by
    have hcell := @Function.Bijective.injective _ _ _ hmin.1.1 (1, 0) (0, 1) h
    exact absurd (Prod.mk.inj hcell).1 (by decide)
  rcases pairSymLT_trichotomy (A 1 0, B 1 0) (A 0 1, B 0 1) with hlt | heq | hgt
  · exact hlt
  · exact absurd heq hneq
  · exfalso
    refine hmin.2 A.transpose B.transpose (CaseEquiv.step (CaseOpStep.transpose A B hc)) ?_
    refine pairLT_of_col0_diff 1 (fun r hr ↦ ?_) hgt
    have hrv : r.1 < 1 := hr
    obtain rfl : r = 0 := Fin.ext (by omega)
    exact ⟨rfl, rfl⟩

/-- Swap symmetry-breaking condition: in every case other than `case2`, a minimal pair `(A, B)`
satisfies `squareLT A B`. -/
theorem prop_min_swap {c : TwoRelCase} {A B : LatinSquare (Fin 10)} (hc : c ≠ .case2)
    (hmin : IsMinimalCasePair c A B) :
    squareLT A B := by
  have hnot_ba : ¬ squareLT B A := by
    rw [← pairLT_swap_iff_squareLT]
    exact hmin.2 B A (CaseEquiv.step (CaseOpStep.swap A B hc))
  have hne : A ≠ B := fun h ↦ LatinSquare.not_orthogonal_self A (h ▸ hmin.1.1)
  rcases squareLT_trichotomy A B with h | h | h
  · exact h
  · exact absurd h hne
  · exact absurd h hnot_ba

/-- Column-`0` sorting within row equivalence classes: for a minimal pair `(A, B)`, the entries of
column `0` of `A` appear in strictly increasing order within each row equivalence class. -/
theorem prop_sort_col {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (hmin : IsMinimalCasePair c A B) :
    ∀ i i' : Fin 10, i < i' → rowClassCode c i = rowClassCode c i' → A i 0 < A i' 0 := by
  intro i i' hii' hcls
  by_contra hnot
  have hlt : A i' 0 < A i 0 :=
    lt_of_le_of_ne (not_lt.mp hnot) ((A.col_injective 0).ne (ne_of_lt hii')).symm
  let σ : Equiv.Perm (Fin 10) := Equiv.swap i i'
  let A' := A.isotopicMap σ (.refl _) (.refl _)
  let B' := B.isotopicMap σ (.refl _) (.refl _)
  have hce : CaseEquiv c (A, B) (A', B') :=
    CaseEquiv.step (CaseOpStep.rowPerm A B σ (PreservesClass.swap_of_eq hcls))
  refine hmin.2 A' B' hce (pairLT_of_col0_diff i (fun r hr ↦ ?_) ?_)
  · have hsw : σ.symm r = r := by
      change (Equiv.swap i i').symm r = r
      rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hr) (ne_of_lt (hr.trans hii'))]
    simp [A', B', hsw]
  · have hsw : σ.symm i = i' := by
      change (Equiv.swap i i').symm i = i'; rw [Equiv.symm_swap, Equiv.swap_apply_left]
    exact Or.inl (by simpa [A', hsw] using hlt)

/-- Row-`0` sorting within column equivalence classes: for a minimal pair `(A, B)`, the entries of
row `0` of `A` appear in strictly increasing order within each column equivalence class. -/
theorem prop_sort_row {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (hmin : IsMinimalCasePair c A B) :
    ∀ j j' : Fin 10, j < j' → colClassCode c j = colClassCode c j' → A 0 j < A 0 j' := by
  intro j j' hjj' hcls
  by_contra hnot
  have hlt : A 0 j' < A 0 j :=
    lt_of_le_of_ne (not_lt.mp hnot) ((A.row_injective 0).ne (ne_of_lt hjj')).symm
  let τ : Equiv.Perm (Fin 10) := Equiv.swap j j'
  let A' := A.isotopicMap (.refl _) τ (.refl _)
  let B' := B.isotopicMap (.refl _) τ (.refl _)
  have hce : CaseEquiv c (A, B) (A', B') :=
    CaseEquiv.step (CaseOpStep.colPerm A B τ (PreservesClass.swap_of_eq hcls))
  apply hmin.2 A' B' hce
  by_cases hj0 : j = 0
  · subst hj0
    refine pairLT_of_col0_diff 0 (fun r hr ↦ absurd hr (Fin.not_lt_zero r)) ?_
    have hsw : τ.symm 0 = j' := by
      change (Equiv.swap 0 j').symm 0 = j'; rw [Equiv.symm_swap, Equiv.swap_apply_left]
    exact Or.inl (by simpa [A', hsw] using hlt)
  · have h0j' : (0 : Fin 10) ≠ j' := ne_of_lt (lt_of_le_of_lt (Fin.zero_le j) hjj')
    have hsw0 : τ.symm 0 = 0 := by
      change (Equiv.swap j j').symm 0 = 0
      rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (Ne.symm hj0) h0j']
    refine pairLT_of_row0_diff j (fun r ↦ by simp [A', B', hsw0]) (fun k hk ↦ ?_) ?_
    · have hswk : τ.symm k = k := by
        change (Equiv.swap j j').symm k = k
        rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hk) (ne_of_lt (hk.trans hjj'))]
      simp [A', B', hswk]
    · have hswj : τ.symm j = j' := by
        change (Equiv.swap j j').symm j = j'; rw [Equiv.symm_swap, Equiv.swap_apply_left]
      exact Or.inl (by simpa [A', hswj] using hlt)

/-- `A`-symbol sorting along column `0`: for a minimal pair `(A, B)`, within each `A`-symbol
equivalence class the symbols appear in strictly increasing order down column `0` of `A`. -/
theorem prop_min_a_sym {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (hmin : IsMinimalCasePair c A B) :
    ∀ i i' : Fin 10, i < i' → symAClassCode c (A i 0) = symAClassCode c (A i' 0) →
      A i 0 < A i' 0 := by
  intro i i' hii' hcls
  by_contra hnot
  have hlt : A i' 0 < A i 0 :=
    lt_of_le_of_ne (not_lt.mp hnot) ((A.col_injective 0).ne (ne_of_lt hii')).symm
  let α : Equiv.Perm (Fin 10) := Equiv.swap (A i 0) (A i' 0)
  let A' := A.isotopicMap (.refl _) (.refl _) α
  have hce : CaseEquiv c (A, B) (A', B) :=
    CaseEquiv.step (CaseOpStep.symAPerm A B α (PreservesClass.swap_of_eq hcls))
  refine hmin.2 A' B hce (pairLT_of_col0_diff i (fun r hr ↦ ⟨?_, rfl⟩) ?_)
  · change α (A r 0) = A r 0
    exact Equiv.swap_apply_of_ne_of_ne ((A.col_injective 0).ne (ne_of_lt hr))
      ((A.col_injective 0).ne (ne_of_lt (hr.trans hii')))
  · exact Or.inl (by simpa [A', α] using hlt)

/-- `B`-symbol sorting along column `0`: for a minimal pair `(A, B)`, within each `B`-symbol
equivalence class the symbols appear in strictly increasing order down column `0` of `B`. -/
theorem prop_min_b_sym {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (hmin : IsMinimalCasePair c A B) :
    ∀ i i' : Fin 10, i < i' → symBClassCode c (B i 0) = symBClassCode c (B i' 0) →
      B i 0 < B i' 0 := by
  intro i i' hii' hcls
  by_contra hnot
  have hlt : B i' 0 < B i 0 :=
    lt_of_le_of_ne (not_lt.mp hnot) ((B.col_injective 0).ne (ne_of_lt hii')).symm
  let β : Equiv.Perm (Fin 10) := Equiv.swap (B i 0) (B i' 0)
  let B' := B.isotopicMap (.refl _) (.refl _) β
  have hce : CaseEquiv c (A, B) (A, B') :=
    CaseEquiv.step (CaseOpStep.symBPerm A B β (PreservesClass.swap_of_eq hcls))
  refine hmin.2 A B' hce (pairLT_of_col0_diff i (fun r hr ↦ ⟨rfl, ?_⟩) ?_)
  · change β (B r 0) = B r 0
    exact Equiv.swap_apply_of_ne_of_ne ((B.col_injective 0).ne (ne_of_lt hr))
      ((B.col_injective 0).ne (ne_of_lt (hr.trans hii')))
  · exact Or.inr ⟨rfl, by simpa [B', β] using hlt⟩

/-- Contrapositive form of `A`-symbol sorting down column `0`: if `s < s'` lie in the same
`A`-symbol class and `A i 0 = s`, then `s'` cannot appear above row `i` in column `0`. -/
theorem prop_min_a_sym_lt {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (hmin : IsMinimalCasePair c A B) {s s' : Fin 10} (hss' : s < s')
    (hcls : symAClassCode c s = symAClassCode c s') {i i' : Fin 10}
    (hi : A i 0 = s) (hi' : i' < i) : A i' 0 ≠ s' := fun h ↦ by
  have hlt := prop_min_a_sym hmin i' i hi' (by rw [h, hi]; exact hcls.symm)
  rw [h, hi] at hlt; exact absurd hss' (not_lt_of_gt hlt)

/-- Contrapositive form of `B`-symbol sorting down column `0`: if `t < t'` lie in the same
`B`-symbol class and `B i 0 = t`, then `t'` cannot appear above row `i` in column `0`. -/
theorem prop_min_b_sym_lt {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (hmin : IsMinimalCasePair c A B) {t t' : Fin 10} (htt' : t < t')
    (hcls : symBClassCode c t = symBClassCode c t') {i i' : Fin 10}
    (hi : B i 0 = t) (hi' : i' < i) : B i' 0 ≠ t' := fun h ↦ by
  have hlt := prop_min_b_sym hmin i' i hi' (by rw [h, hi]; exact hcls.symm)
  rw [h, hi] at hlt; exact absurd htt' (not_lt_of_gt hlt)

/-- For a minimal pair `(A, B)`, `A 0 0` is minimal among all `A`-symbols in its `A`-symbol
equivalence class. -/
theorem prop_min_a_sym_zero_le {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (hmin : IsMinimalCasePair c A B) {s : Fin 10}
    (hcls : symAClassCode c s = symAClassCode c (A 0 0)) : A 0 0 ≤ s := by
  obtain ⟨i, rfl⟩ := A.col_surjective 0 s
  by_cases hi : i = 0
  · subst hi; exact le_rfl
  · exact le_of_lt (prop_min_a_sym hmin 0 i (Fin.pos_of_ne_zero hi) hcls.symm)

/-- For a minimal pair `(A, B)`, `B 0 0` is minimal among all `B`-symbols in its `B`-symbol
equivalence class. -/
theorem prop_min_b_sym_zero_le {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (hmin : IsMinimalCasePair c A B) {t : Fin 10}
    (hcls : symBClassCode c t = symBClassCode c (B 0 0)) : B 0 0 ≤ t := by
  obtain ⟨i, rfl⟩ := B.col_surjective 0 t
  by_cases hi : i = 0
  · subst hi; exact le_rfl
  · exact le_of_lt (prop_min_b_sym hmin 0 i (Fin.pos_of_ne_zero hi) hcls.symm)

/-- Equality of top-left entries: in every case other than `case2`, any minimal pair `(A, B)`
satisfies `A 0 0 = B 0 0`. -/
theorem prop_a00b00 {c : TwoRelCase} {A B : LatinSquare (Fin 10)} (hc : c ≠ .case2)
    (hmin : IsMinimalCasePair c A B) : A 0 0 = B 0 0 := by
  have hrc := (isCaseMOLS_iff_rc_eq_st c hmin.1.1).mp hmin.1 0 0
  have hst : stCode c (A 0 0) (B 0 0) = 0 := hrc.symm.trans (rcCode_zero_zero c)
  have hcls : symAClassCode c (A 0 0) = symBClassCode c (B 0 0) :=
    (stCode_eq_zero_iff c (A 0 0) (B 0 0)).mp hst
  have hsym := symAClassCode_eq_symBClassCode_of_ne_case2 hc
  have hA : A 0 0 ≤ B 0 0 := prop_min_a_sym_zero_le hmin ((congrFun hsym (B 0 0)).trans hcls.symm)
  have hB : B 0 0 ≤ A 0 0 := prop_min_b_sym_zero_le hmin ((congrFun hsym (A 0 0)).symm.trans hcls)
  exact le_antisymm hA hB

/-- Three-entry column-`0` lexicographic prefix corollary of `prop_min_swap` and `prop_a00b00`:
for every case `c ≠ .case2` and minimal pair `(A, B)`, `A 0 0 = B 0 0`, `A 1 0 ≤ B 1 0`, and
`A 1 0 = B 1 0 → A 2 0 ≤ B 2 0`. -/
theorem prop_min_swap_prefix3 {c : TwoRelCase} {A B : LatinSquare (Fin 10)} (hc : c ≠ .case2)
    (hmin : IsMinimalCasePair c A B) :
    A 0 0 = B 0 0 ∧ A 1 0 ≤ B 1 0 ∧ (A 1 0 = B 1 0 → A 2 0 ≤ B 2 0) := by
  have h0 : A 0 0 = B 0 0 := prop_a00b00 hc hmin
  have hsw : squareLT A B := prop_min_swap hc hmin
  have h1 : A 1 0 ≤ B 1 0 := hsw.col0_le_of_lt_eq 1 fun r hr ↦ by
    have hrv : r.1 < 1 := hr
    obtain rfl : r = 0 := Fin.ext (by omega)
    exact h0
  refine ⟨h0, h1, fun h1eq ↦ hsw.col0_le_of_lt_eq 2 fun r hr ↦ ?_⟩
  have hrv : r.1 < 2 := hr
  interval_cases hval : r.1
  · obtain rfl : r = 0 := Fin.ext hval; exact h0
  · obtain rfl : r = 1 := Fin.ext hval; exact h1eq

end SymmetryBreakingProps

end Papers.arxiv_2509_09633

end
