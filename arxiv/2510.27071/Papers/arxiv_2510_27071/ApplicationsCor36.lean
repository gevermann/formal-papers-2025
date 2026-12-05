module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengming Xu, Mengmeng LI, "Multilevel
   constructions of constant dimension codes based on one-factorization of complete graphs",
   arXiv:2510.27071 (v1), https://arxiv.org/abs/2510.27071v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27071.ApplicationsCor35
import Mathlib.Tactic.FinCases

/-!
# Section 3.3 Continued: Corollary 3.6 (`(19, 8, 6)`) and Table 4

This module formalizes Table 4 and Corollary 3.6 (`\label{coro1986}`, lines 978–1157) of Xu and Li
(`arXiv:2510.27071v1`), proving `maxLMRDCodeCard_19_8_6_ge`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_27071

/-! ### 1. Table 4 Identifying Vectors, Classes, and Hamming Distances -/

/-- The unique vector in $\mathcal{A}$ of Table 4 (length 19, weight 6). -/
def table4VecA : Fin 19 → Fin 2 := ![1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]

/-- The 15 vectors in $\mathcal{B}$ of Table 4 ($\nu^2_1, \dots, \nu^2_{15}$, length 19,
weight 6). -/
def table4VecB : Fin 15 → Fin 19 → Fin 2
  | 0  => ![1,1,0,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0,0]
  | 1  => ![1,1,0,0,0,0,1,1,0,0,1,1,0,0,0,0,0,0,0]
  | 2  => ![1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0,0,0]
  | 3  => ![1,1,0,0,0,0,1,1,0,0,0,0,0,0,1,1,0,0,0]
  | 4  => ![1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,1,0]
  | 5  => ![1,1,0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0,0]
  | 6  => ![1,1,0,0,0,0,0,0,1,1,0,0,1,1,0,0,0,0,0]
  | 7  => ![1,1,0,0,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0]
  | 8  => ![1,1,0,0,0,0,0,0,1,1,0,0,0,0,0,0,1,1,0]
  | 9  => ![1,1,0,0,0,0,0,0,0,0,1,1,1,1,0,0,0,0,0]
  | 10 => ![1,1,0,0,0,0,0,0,0,0,1,1,0,0,1,1,0,0,0]
  | 11 => ![1,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,1,1,0]
  | 12 => ![1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,0,0,0]
  | 13 => ![1,1,0,0,0,0,0,0,0,0,0,0,1,1,0,0,1,1,0]
  | 14 => ![1,1,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,0]

/-- Partition of `table4VecB` into 5 matching classes of size 3 (derived from the one-factorization
of $K_6$ on the 6 weight-2 blocks). -/
def table4ClassB : Fin 15 → Fin 5
  | 0 | 9  | 14 => 0
  | 1 | 7  | 13 => 1
  | 2 | 8  | 10 => 2
  | 3 | 6  | 11 => 3
  | 4 | 5  | 12 => 4

/-- The first 8 vectors in $\mathcal{C}$ of Table 4 ($\nu^3_1, \dots, \nu^3_8$, length 19,
weight 6), sharing a $2 \times 2$ quasi-pending block. -/
def table4VecC : Fin 8 → Fin 19 → Fin 2
  | 0 => ![0,0,1,1,0,0,1,0,1,0,1,0,1,0,0,0,0,0,0]
  | 1 => ![0,0,1,1,0,0,0,1,0,1,1,0,1,0,0,0,0,0,0]
  | 2 => ![0,0,1,1,0,0,0,1,1,0,1,0,0,1,0,0,0,0,0]
  | 3 => ![0,0,1,1,0,0,0,1,1,0,0,1,1,0,0,0,0,0,0]
  | 4 => ![0,0,1,1,0,0,1,0,0,1,1,0,0,1,0,0,0,0,0]
  | 5 => ![0,0,1,1,0,0,1,0,1,0,0,1,0,1,0,0,0,0,0]
  | 6 => ![0,0,1,1,0,0,1,0,0,1,0,1,1,0,0,0,0,0,0]
  | 7 => ![0,0,1,1,0,0,0,1,0,1,0,1,0,1,0,0,0,0,0]

/-- The 9th vector $\nu^3_9 = (0000111010000010100)$ in $\mathcal{C}$ of Table 4. -/
def table4Nu9 : Fin 19 → Fin 2 := ![0,0,0,0,1,1,1,0,1,0,0,0,0,0,1,0,1,0,0]

/-- The 10th vector $\nu^3_{10} = (0000110101000001010)$ in $\mathcal{C}$ of Table 4. -/
def table4Nu10 : Fin 19 → Fin 2 := ![0,0,0,0,1,1,0,1,0,1,0,0,0,0,0,1,0,1,0]

/-- FDRMC dimension exponents listed in Table 4 for `table4VecB`. -/
def table4DimB : Fin 15 → ℕ
  | 0  => 27 | 1  => 23 | 2  => 19 | 3  => 15 | 4  => 11
  | 5  => 21 | 6  => 17 | 7  => 13 | 8  => 9
  | 9  => 15 | 10 => 11 | 11 => 7
  | 12 => 7  | 13 => 4  | 14 => 0

/-- FDRMC dimension exponents listed in Table 4 for `table4VecC`. -/
def table4DimC : Fin 8 → ℕ
  | 0 => 21 | 1 => 20 | 2 => 20 | 3 => 20
  | 4 => 19 | 5 => 19 | 6 => 19 | 7 => 18

private def table4ColsB : Fin 15 → Fin 13 → ℕ
  | 0  => ![2,2,2,2,6,6,6,6,6,6,6,6,6] | 1  => ![2,2,2,2,4,4,6,6,6,6,6,6,6]
  | 2  => ![2,2,2,2,4,4,4,4,6,6,6,6,6] | 3  => ![2,2,2,2,4,4,4,4,4,4,6,6,6]
  | 4  => ![2,2,2,2,4,4,4,4,4,4,4,4,6] | 5  => ![2,2,2,2,2,2,6,6,6,6,6,6,6]
  | 6  => ![2,2,2,2,2,2,4,4,6,6,6,6,6] | 7  => ![2,2,2,2,2,2,4,4,4,4,6,6,6]
  | 8  => ![2,2,2,2,2,2,4,4,4,4,4,4,6] | 9  => ![2,2,2,2,2,2,2,2,6,6,6,6,6]
  | 10 => ![2,2,2,2,2,2,2,2,4,4,6,6,6] | 11 => ![2,2,2,2,2,2,2,2,4,4,4,4,6]
  | 12 => ![2,2,2,2,2,2,2,2,2,2,6,6,6] | 13 => ![2,2,2,2,2,2,2,2,2,2,4,4,6]
  | 14 => ![2,2,2,2,2,2,2,2,2,2,2,2,6]

private def table4ColsC : Fin 8 → Fin 13 → ℕ
  | 0 => ![0,0,2,2,3,4,5,6,6,6,6,6,6] | 1 => ![0,0,2,2,2,3,5,6,6,6,6,6,6]
  | 2 => ![0,0,2,2,2,4,5,5,6,6,6,6,6] | 3 => ![0,0,2,2,2,4,4,6,6,6,6,6,6]
  | 4 => ![0,0,2,2,3,3,5,5,6,6,6,6,6] | 5 => ![0,0,2,2,3,4,4,5,6,6,6,6,6]
  | 6 => ![0,0,2,2,3,3,4,6,6,6,6,6,6] | 7 => ![0,0,2,2,2,3,4,5,6,6,6,6,6]

private lemma binWeight_table4VecA : binWeight table4VecA = 6 := by decide
private lemma binWeight_table4VecB (i : Fin 15) : binWeight (table4VecB i) = 6 := by
  fin_cases i <;> decide
private lemma binWeight_table4VecC (m : Fin 8) : binWeight (table4VecC m) = 6 := by
  fin_cases m <;> decide
private lemma binWeight_table4Nu9 : binWeight table4Nu9 = 6 := by decide
private lemma binWeight_table4Nu10 : binWeight table4Nu10 = 6 := by decide

private lemma table4_hd_AB : ∀ i : Fin 15, 8 ≤ hammingDist table4VecA (table4VecB i) := by decide
private lemma table4_hd_AC : ∀ m : Fin 8, 8 ≤ hammingDist table4VecA (table4VecC m) := by decide
private lemma table4_hd_BC :
    ∀ (i : Fin 15) (m : Fin 8), 8 ≤ hammingDist (table4VecB i) (table4VecC m) := by decide
private lemma table4_hd_BB :
    ∀ i j : Fin 15, i ≠ j →
      if table4ClassB i = table4ClassB j then hammingDist (table4VecB i) (table4VecB j) = 8
      else 4 ≤ hammingDist (table4VecB i) (table4VecB j) := by decide
private lemma table4_hd_CC :
    ∀ m₁ m₂ : Fin 8, m₁ ≠ m₂ → 4 ≤ hammingDist (table4VecC m₁) (table4VecC m₂) := by decide
private lemma table4_hd_Nu9_10 : hammingDist table4Nu9 table4Nu10 = 8 := by decide
private lemma table4_hd_Nu9 :
    8 ≤ hammingDist table4VecA table4Nu9 ∧
    (∀ i : Fin 15, 8 ≤ hammingDist (table4VecB i) table4Nu9) ∧
    (∀ m : Fin 8, 8 ≤ hammingDist (table4VecC m) table4Nu9) := by decide
private lemma table4_hd_Nu10 :
    8 ≤ hammingDist table4VecA table4Nu10 ∧
    (∀ i : Fin 15, 8 ≤ hammingDist (table4VecB i) table4Nu10) ∧
    (∀ m : Fin 8, 8 ≤ hammingDist (table4VecC m) table4Nu10) := by decide

/-! ### 2. Column Heights, Pivots, and Quasi-Pending Compatibility for Table 4 -/

private lemma colHeight_ferrersDiagramOfVec_19_elem {v : Fin 19 → Fin 2}
    (c : Fin (19 - binWeight v)) (h : ℕ) (hlt : c.val + h < 19) (hv0 : v ⟨c.val + h, hlt⟩ = 0)
    (hpiv : ((Finset.univ.filter fun j : Fin 19 ↦ v j = 1).filter (· < ⟨c.val + h, hlt⟩)).card =
      h) :
    (ferrersDiagramOfVec v).colHeight c = h := by
  refine (nonPivotOrderEmb_and_colHeight_eq c h hlt hv0 ?_).2
  simpa [pivotFinset_def] using hpiv

private lemma pivotOrderEmb_19_elem {v : Fin 19 → Fin 2} (r : Fin (binWeight v)) (x : Fin 19)
    (hv1 : v x = 1) (hpiv : ((Finset.univ.filter fun j : Fin 19 ↦ v j = 1).filter (· < x)).card =
      r.val) :
    pivotOrderEmb v r = x := by
  refine pivotOrderEmb_eq_of_card_filter_lt r x hv1 ?_
  simpa [pivotFinset_def] using hpiv

private lemma nonPivotOrderEmb_19_elem {v : Fin 19 → Fin 2} (c : Fin (19 - binWeight v))
    (h : ℕ) (hlt : c.val + h < 19) (hv0 : v ⟨c.val + h, hlt⟩ = 0)
    (hpiv : ((Finset.univ.filter fun j : Fin 19 ↦ v j = 1).filter (· < ⟨c.val + h, hlt⟩)).card =
      h) :
    nonPivotOrderEmb v c = ⟨c.val + h, hlt⟩ := by
  refine (nonPivotOrderEmb_and_colHeight_eq c h hlt hv0 ?_).1
  simpa [pivotFinset_def] using hpiv

private lemma colHeight_ferrersDiagramOfVec_table4VecB (i : Fin 15) (c : Fin 13) :
    (ferrersDiagramOfVec (table4VecB i)).colHeight
      (Fin.cast (by rw [binWeight_table4VecB i]) c) = table4ColsB i c := by
  fin_cases i <;> fin_cases c <;>
    exact colHeight_ferrersDiagramOfVec_19_elem _ _ (by decide) (by decide) (by decide)

private lemma colHeight_ferrersDiagramOfVec_table4VecC (m : Fin 8) (c : Fin 13) :
    (ferrersDiagramOfVec (table4VecC m)).colHeight
      (Fin.cast (by rw [binWeight_table4VecC m]) c) = table4ColsC m c := by
  fin_cases m <;> fin_cases c <;>
    exact colHeight_ferrersDiagramOfVec_19_elem _ _ (by decide) (by decide) (by decide)

private lemma colHeight_ferrersDiagramOfVec_table4Nu9 (c : Fin 13) :
    (ferrersDiagramOfVec table4Nu9).colHeight (Fin.cast (by rw [binWeight_table4Nu9]) c) =
      (![0, 0, 0, 0, 3, 4, 4, 4, 4, 4, 5, 6, 6] : Fin 13 → ℕ) c := by
  fin_cases c <;>
    exact colHeight_ferrersDiagramOfVec_19_elem _ _ (by decide) (by decide) (by decide)

private lemma colHeight_ferrersDiagramOfVec_table4Nu10 (c : Fin 13) :
    (ferrersDiagramOfVec table4Nu10).colHeight (Fin.cast (by rw [binWeight_table4Nu10]) c) =
      (![0, 0, 0, 0, 2, 3, 4, 4, 4, 4, 4, 5, 6] : Fin 13 → ℕ) c := by
  fin_cases c <;>
    exact colHeight_ferrersDiagramOfVec_19_elem _ _ (by decide) (by decide) (by decide)

private lemma table4VecB_qp_pivots (i : Fin 15) :
    (∀ r : Fin 2, pivotOrderEmb (table4VecB i)
      ⟨r.val, by rw [binWeight_table4VecB]; omega⟩ = ⟨r.val, by omega⟩) ∧
    (∀ c : Fin 3, nonPivotOrderEmb (table4VecB i)
      ⟨c.val, by rw [binWeight_table4VecB]; omega⟩ = ⟨c.val + 2, by omega⟩) ∧
    (∀ c : Fin 3, (ferrersDiagramOfVec (table4VecB i)).colHeight
      ⟨c.val, by rw [binWeight_table4VecB]; omega⟩ ≤ 2) ∧
    (∀ c : Fin 3, 2 ≤ (ferrersDiagramOfVec (table4VecB i)).colHeight
      ⟨c.val, by rw [binWeight_table4VecB]; omega⟩) := by
  refine ⟨fun r ↦ ?_, fun c ↦ ?_, fun c ↦ ?_, fun c ↦ ?_⟩
  · fin_cases i <;> fin_cases r <;>
      exact pivotOrderEmb_19_elem _ _ (by decide) (by decide)
  · fin_cases i <;> fin_cases c <;>
      exact nonPivotOrderEmb_19_elem _ 2 (by decide) (by decide) (by decide)
  · have h0 := colHeight_ferrersDiagramOfVec_table4VecB i ⟨c.val, by omega⟩
    fin_cases i <;> fin_cases c <;> exact le_trans (le_of_eq h0) (by decide)
  · have h0 := colHeight_ferrersDiagramOfVec_table4VecB i ⟨c.val, by omega⟩
    fin_cases i <;> fin_cases c <;> exact le_trans (by decide) (le_of_eq h0.symm)

private lemma table4VecC_qp_pivots (m : Fin 8) :
    (∀ r : Fin 2, pivotOrderEmb (table4VecC m)
      ⟨r.val, by rw [binWeight_table4VecC]; omega⟩ = ⟨r.val + 2, by omega⟩) ∧
    (∀ c : Fin 2, nonPivotOrderEmb (table4VecC m)
      ⟨c.val + 2, by rw [binWeight_table4VecC]; omega⟩ = ⟨c.val + 4, by omega⟩) ∧
    (∀ c : Fin 2, (ferrersDiagramOfVec (table4VecC m)).colHeight
      ⟨c.val + 2, by rw [binWeight_table4VecC]; omega⟩ ≤ 2) ∧
    (∀ c : Fin 2, 2 ≤ (ferrersDiagramOfVec (table4VecC m)).colHeight
      ⟨c.val + 2, by rw [binWeight_table4VecC]; omega⟩) := by
  refine ⟨fun r ↦ ?_, fun c ↦ ?_, fun c ↦ ?_, fun c ↦ ?_⟩
  · fin_cases m <;> fin_cases r <;>
      exact pivotOrderEmb_19_elem _ _ (by decide) (by decide)
  · fin_cases m <;> fin_cases c <;>
      exact nonPivotOrderEmb_19_elem _ 2 (by decide) (by decide) (by decide)
  · have h0 := colHeight_ferrersDiagramOfVec_table4VecC m ⟨c.val + 2, by omega⟩
    fin_cases m <;> fin_cases c <;> exact le_trans (le_of_eq h0) (by decide)
  · have h0 := colHeight_ferrersDiagramOfVec_table4VecC m ⟨c.val + 2, by omega⟩
    fin_cases m <;> fin_cases c <;> exact le_trans (by decide) (le_of_eq h0.symm)

private lemma table4VecC_align (m : Fin 8) :
    (∀ c : Fin 4, nonPivotOrderEmb (table4VecC m)
      ⟨c.val, by rw [binWeight_table4VecC]; omega⟩ =
        ⟨(![0, 1, 4, 5] : Fin 4 → ℕ) c, by fin_cases c <;> decide⟩) ∧
    (∀ c : Fin 4, (ferrersDiagramOfVec (table4VecC m)).colHeight
      ⟨c.val, by rw [binWeight_table4VecC]; omega⟩ ≤ 2) := by
  refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
  · fin_cases m <;> fin_cases c
    all_goals
      first
      | exact nonPivotOrderEmb_19_elem _ 0 (by decide) (by decide) (by decide)
      | exact nonPivotOrderEmb_19_elem _ 2 (by decide) (by decide) (by decide)
  · have h0 := colHeight_ferrersDiagramOfVec_table4VecC m ⟨c.val, by omega⟩
    fin_cases m <;> fin_cases c <;> exact le_trans (le_of_eq h0) (by decide)

/-! ### 3. Existence of Optimal / Constructed FDRMCs for Table 4 -/

private def diagT4B (i : Fin 15) : RectFerrersDiagram 6 10 where
  colHeight c := table4ColsB i ⟨3 + c.val, by omega⟩
  colHeight_le c := by fin_cases i <;> fin_cases c <;> decide
  colHeight_mono a b h := by fin_cases i <;> fin_cases a <;> fin_cases b <;> revert h <;> decide

private def diagT4C (m : Fin 8) : RectFerrersDiagram 6 9 where
  colHeight c := table4ColsC m ⟨4 + c.val, by omega⟩
  colHeight_le c := by fin_cases m <;> fin_cases c <;> decide
  colHeight_mono a b h := by fin_cases m <;> fin_cases a <;> fin_cases b <;> revert h <;> decide

private def diagT4Nu9Drop4 : RectFerrersDiagram 6 9 where
  colHeight := ![3, 4, 4, 4, 4, 4, 5, 6, 6]
  colHeight_le c := by fin_cases c <;> decide
  colHeight_mono a b h := by fin_cases a <;> fin_cases b <;> revert h <;> decide

private def diagT4Nu10Drop4 : RectFerrersDiagram 6 9 where
  colHeight := ![2, 3, 4, 4, 4, 4, 4, 5, 6]
  colHeight_le c := by fin_cases c <;> decide
  colHeight_mono a b h := by fin_cases a <;> fin_cases b <;> revert h <;> decide

private lemma dropLeftCols_table4VecB_eq (i : Fin 15) :
    ((ferrersDiagramOfVec (table4VecB i)).castDim (binWeight_table4VecB i)
      (by rw [binWeight_table4VecB i])).dropLeftCols 3 = diagT4B i := by
  ext j
  rw [RectFerrersDiagram.colHeight_dropLeftCols, RectFerrersDiagram.colHeight_castDim]
  exact colHeight_ferrersDiagramOfVec_table4VecB i ⟨3 + j.val, by have := j.isLt; omega⟩

private lemma dropLeftCols_table4VecC_eq (m : Fin 8) :
    ((ferrersDiagramOfVec (table4VecC m)).castDim (binWeight_table4VecC m)
      (by rw [binWeight_table4VecC m])).dropLeftCols 4 = diagT4C m := by
  ext j
  rw [RectFerrersDiagram.colHeight_dropLeftCols, RectFerrersDiagram.colHeight_castDim]
  exact colHeight_ferrersDiagramOfVec_table4VecC m ⟨4 + j.val, by have := j.isLt; omega⟩

private lemma dropLeftCols_table4Nu9_eq :
    ((ferrersDiagramOfVec table4Nu9).castDim binWeight_table4Nu9
      (by rw [binWeight_table4Nu9])).dropLeftCols 4 = diagT4Nu9Drop4 := by
  ext j
  rw [RectFerrersDiagram.colHeight_dropLeftCols, RectFerrersDiagram.colHeight_castDim]
  have h0 := colHeight_ferrersDiagramOfVec_table4Nu9 ⟨4 + j.val, by have := j.isLt; omega⟩
  change (ferrersDiagramOfVec table4Nu9).colHeight
      (Fin.cast (by rw [binWeight_table4Nu9]) ⟨4 + j.val, by have := j.isLt; omega⟩) = _
  rw [h0]; fin_cases j <;> rfl

private lemma dropLeftCols_table4Nu10_eq :
    ((ferrersDiagramOfVec table4Nu10).castDim binWeight_table4Nu10
      (by rw [binWeight_table4Nu10])).dropLeftCols 4 = diagT4Nu10Drop4 := by
  ext j
  rw [RectFerrersDiagram.colHeight_dropLeftCols, RectFerrersDiagram.colHeight_castDim]
  have h0 := colHeight_ferrersDiagramOfVec_table4Nu10 ⟨4 + j.val, by have := j.isLt; omega⟩
  change (ferrersDiagramOfVec table4Nu10).colHeight
      (Fin.cast (by rw [binWeight_table4Nu10]) ⟨4 + j.val, by have := j.isLt; omega⟩) = _
  rw [h0]; fin_cases j <;> rfl

private lemma exists_isFDRMC_diagT4B_direct (F : Type*) [Field F] [Finite F]
    {i : Fin 15} (hi : i.val ≤ 8) :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin 10) F), IsFDRMC F (diagT4B i) (table4DimB i) 4 C := by
  rw [← exists_isFDRMC_transpose_iff (diagT4B i) (table4DimB i) 4]
  obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F (diagT4B i).transpose (by decide)
    (δ := 4) (by decide) (by decide) (fun j hj ↦ by
      fin_cases i <;>
        first | (exfalso; revert hi; decide) | (fin_cases j <;> revert hj <;> decide))
  have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.val < 6 - (4 - 1)),
      (diagT4B i).transpose.colHeight j) = table4DimB i := by
    fin_cases i <;> first | (exfalso; revert hi; decide) | decide
  rw [hsum] at hC
  exact ⟨C, hC⟩

private lemma exists_isFDRMC_diagT4B_dvd (F : Type*) [Field F] [Finite F]
    {i : Fin 15} (hi : i = 9 ∨ i = 10 ∨ i = 11) :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin 10) F), IsFDRMC F (diagT4B i) (table4DimB i) 4 C := by
  rw [← exists_isFDRMC_transpose_iff (diagT4B i) (table4DimB i) 4]
  let t : ℕ → ℕ
    | 0 => 1
    | 1 => 5
    | _ => 10
  obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_dvd_chain F (diagT4B i).transpose
    (r := 2) (δ := 4) (by decide) t rfl
    (fun k hk ↦ by interval_cases k <;> decide) (by decide)
    (fun k hk1 hk2 ↦ by interval_cases k; decide) (by decide) (by decide)
    (by decide) (by decide)
    (fun _ ↦ by
      rcases hi with rfl | rfl | rfl
      · exact (by decide : (diagT4B 9).transpose.colHeight 2 ≤ 5)
      · exact (by decide : (diagT4B 10).transpose.colHeight 2 ≤ 5)
      · exact (by decide : (diagT4B 11).transpose.colHeight 2 ≤ 5))
    (fun _ ↦ by
      rcases hi with rfl | rfl | rfl
      · exact (by decide : 5 ≤ (diagT4B 9).transpose.colHeight 3)
      · exact (by decide : 5 ≤ (diagT4B 10).transpose.colHeight 3)
      · exact (by decide : 5 ≤ (diagT4B 11).transpose.colHeight 3))
    (fun k hk1 hk2 _ ↦ by
      interval_cases k
      rcases hi with rfl | rfl | rfl
      · exact (by decide : 10 ≤ (diagT4B 9).transpose.colHeight 5)
      · exact (by decide : 10 ≤ (diagT4B 10).transpose.colHeight 5)
      · exact (by decide : 10 ≤ (diagT4B 11).transpose.colHeight 5))
  have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.val < 6 - (4 - 1)),
      (diagT4B i).transpose.colHeight j) = table4DimB i := by
    rcases hi with rfl | rfl | rfl <;> decide
  rw [hsum] at hC
  exact ⟨C, hC⟩

private lemma exists_isFDRMC_full27 (F : Type*) [Field F] [Finite F] :
    ∃ C₁ : Submodule F (Matrix (Fin 2) (Fin 7) F),
      IsFDRMC F (RectFerrersDiagram.full 2 7) 7 2 C₁ := by
  rw [← exists_isFDRMC_transpose_iff (RectFerrersDiagram.full 2 7) 7 2]
  obtain ⟨C₁, _, hC₁⟩ := exists_isOptimalFDRMC_of_colHeight_ge F
    (RectFerrersDiagram.full 2 7).transpose (by decide) (δ := 2) (by decide) (by decide)
    (fun j hj ↦ by
      have : j = 1 := Fin.ext (by have := j.isLt; omega)
      rw [this]; decide)
  have hs : (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.val < 2 - (2 - 1)),
      (RectFerrersDiagram.full 2 7).transpose.colHeight j) = 7 := by decide
  rw [hs] at hC₁
  exact ⟨C₁, hC₁⟩

private lemma exists_isFDRMC_diagT4B_12 (F : Type*) [Field F] [Finite F] :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin 10) F), IsFDRMC F (diagT4B 12) 7 4 C := by
  have h1 := exists_isFDRMC_full27 F
  have h2_full : ∃ C₂ : Submodule F (Matrix (Fin 4) (Fin 3) F),
      IsFDRMC F (RectFerrersDiagram.full 4 3) 8 2 C₂ := by
    obtain ⟨C₂, _, hC₂⟩ := exists_isOptimalFDRMC_of_colHeight_ge F (RectFerrersDiagram.full 4 3)
      (by decide) (δ := 2) (by decide) (by decide) (fun j hj ↦ by
        have : j = 2 := Fin.ext (by have := j.isLt; omega)
        rw [this]; decide)
    have hs : (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j.val < 3 - (2 - 1)),
        (RectFerrersDiagram.full 4 3).colHeight j) = 8 := by decide
    rw [hs] at hC₂
    exact ⟨C₂, hC₂⟩
  obtain ⟨C₂, hC₂⟩ := h2_full
  have h2 := hC₂.exists_of_le (by decide : 7 ≤ 8)
  obtain ⟨C, hC⟩ := exists_isFDRMC_combineDiagram (RectFerrersDiagram.full 2 7)
    (RectFerrersDiagram.full 4 3) 2 3 le_rfl le_rfl h1 h2
  have hDeq : combineDiagram (RectFerrersDiagram.full 2 7) (RectFerrersDiagram.full 4 3)
      2 3 le_rfl le_rfl = diagT4B 12 := by
    ext j; fin_cases j <;> rfl
  exact ⟨C, hDeq ▸ hC⟩

private lemma exists_isFDRMC_diagT4B_13 (F : Type*) [Field F] [Finite F] :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin 10) F), IsFDRMC F (diagT4B 13) 4 4 C := by
  obtain ⟨C₁, hC₁⟩ := exists_isFDRMC_full27 F
  have h1 := hC₁.exists_of_le (by decide : 4 ≤ 7)
  let D2 : RectFerrersDiagram 4 3 :=
    ⟨![2, 2, 4], fun j ↦ by fin_cases j <;> decide,
      fun a b h ↦ by fin_cases a <;> fin_cases b <;> revert h <;> decide⟩
  have h2 : ∃ C₂ : Submodule F (Matrix (Fin 4) (Fin 3) F), IsFDRMC F D2 4 2 C₂ := by
    obtain ⟨C₂, _, hC₂⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D2 (by decide) (δ := 2)
      (by decide) (by decide) (fun j hj ↦ by
        have : j = 2 := Fin.ext (by have := j.isLt; omega)
        rw [this]; decide)
    have hs : (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j.val < 3 - (2 - 1)),
        D2.colHeight j) = 4 := by decide
    rw [hs] at hC₂
    exact ⟨C₂, hC₂⟩
  obtain ⟨C, hC⟩ := exists_isFDRMC_combineDiagram (RectFerrersDiagram.full 2 7) D2 2 3 le_rfl le_rfl
    h1 h2
  have hDeq : combineDiagram (RectFerrersDiagram.full 2 7) D2 2 3 le_rfl le_rfl = diagT4B 13 := by
    ext j; fin_cases j <;> rfl
  exact ⟨C, hDeq ▸ hC⟩

private lemma exists_isFDRMC_table4VecB (F : Type*) [Field F] [Finite F] (i : Fin 15) :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin (19 - 6 - 3)) F),
      IsFDRMC F (((ferrersDiagramOfVec (table4VecB i)).castDim (binWeight_table4VecB i)
        (by rw [binWeight_table4VecB i])).dropLeftCols 3) (table4DimB i) 4 C := by
  rw [dropLeftCols_table4VecB_eq]
  fin_cases i
  · exact exists_isFDRMC_diagT4B_direct F (by decide)
  · exact exists_isFDRMC_diagT4B_direct F (by decide)
  · exact exists_isFDRMC_diagT4B_direct F (by decide)
  · exact exists_isFDRMC_diagT4B_direct F (by decide)
  · exact exists_isFDRMC_diagT4B_direct F (by decide)
  · exact exists_isFDRMC_diagT4B_direct F (by decide)
  · exact exists_isFDRMC_diagT4B_direct F (by decide)
  · exact exists_isFDRMC_diagT4B_direct F (by decide)
  · exact exists_isFDRMC_diagT4B_direct F (by decide)
  · exact exists_isFDRMC_diagT4B_dvd F (Or.inl rfl)
  · exact exists_isFDRMC_diagT4B_dvd F (Or.inr (Or.inl rfl))
  · exact exists_isFDRMC_diagT4B_dvd F (Or.inr (Or.inr rfl))
  · exact exists_isFDRMC_diagT4B_12 F
  · exact exists_isFDRMC_diagT4B_13 F
  · exact exists_isFDRMC_zero _

private lemma exists_isFDRMC_table4VecC (F : Type*) [Field F] [Finite F] (m : Fin 8) :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin (19 - 6 - 4)) F),
      IsFDRMC F (((ferrersDiagramOfVec (table4VecC m)).castDim (binWeight_table4VecC m)
        (by rw [binWeight_table4VecC m])).dropLeftCols 4) (table4DimC m) 4 C := by
  rw [dropLeftCols_table4VecC_eq, ← exists_isFDRMC_transpose_iff (diagT4C m) (table4DimC m) 4]
  obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F (diagT4C m).transpose (by decide)
    (δ := 4) (by decide) (by decide) (fun j hj ↦ by
      fin_cases m <;> fin_cases j <;> revert hj <;> decide)
  have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.val < 6 - (4 - 1)),
      (diagT4C m).transpose.colHeight j) = table4DimC m := by
    fin_cases m <;> decide
  rw [hsum] at hC
  exact ⟨C, hC⟩

private lemma exists_isOptimalFDRMC_table4Nu9 (F : Type*) [Field F] [Finite F] :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin 13) F),
      IsFDRMC F ((ferrersDiagramOfVec table4Nu9).castDim binWeight_table4Nu9
        (by rw [binWeight_table4Nu9])) 13 4 C := by
  refine dropLeftCols_isFDRMC_app _ 4 (by omega) ?_
  rw [dropLeftCols_table4Nu9_eq, ← exists_isFDRMC_transpose_iff diagT4Nu9Drop4 13 4]
  have hcol : ∀ j : Fin 6, 6 - (4 - 1) ≤ j.val → 6 ≤ diagT4Nu9Drop4.transpose.colHeight j := by
    intro j hj
    fin_cases j <;> revert hj <;> decide
  obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F diagT4Nu9Drop4.transpose
    (by decide) (δ := 4) (by decide) (by decide) hcol
  have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.val < 6 - (4 - 1)),
      diagT4Nu9Drop4.transpose.colHeight j) = 13 := by decide
  exact ⟨C, hsum ▸ hC⟩

private lemma exists_isOptimalFDRMC_table4Nu10 (F : Type*) [Field F] [Finite F] :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin 13) F),
      IsFDRMC F ((ferrersDiagramOfVec table4Nu10).castDim binWeight_table4Nu10
        (by rw [binWeight_table4Nu10])) 10 4 C := by
  refine dropLeftCols_isFDRMC_app _ 4 (by omega) ?_
  rw [dropLeftCols_table4Nu10_eq, ← exists_isFDRMC_transpose_iff diagT4Nu10Drop4 10 4]
  have hcol : ∀ j : Fin 6, 6 - (4 - 1) ≤ j.val → 6 ≤ diagT4Nu10Drop4.transpose.colHeight j := by
    intro j hj
    fin_cases j <;> revert hj <;> decide
  obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F diagT4Nu10Drop4.transpose
    (by decide) (δ := 4) (by decide) (by decide) hcol
  have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.val < 6 - (4 - 1)),
      diagT4Nu10Drop4.transpose.colHeight j) = 10 := by decide
  exact ⟨C, hsum ▸ hC⟩

/-! ### 4. Corollary 3.6 -/

private lemma rank_eq_of_shift_cols_19 {F : Type*} [Field F] {r₁ c₁ c₂ : ℕ} (k : ℕ)
    (hk : k + c₂ = c₁) (M₁ : Matrix (Fin r₁) (Fin c₁) F) (M₂ : Matrix (Fin r₁) (Fin c₂) F)
    (h0 : ∀ r (c : Fin c₁), c.val < k → M₁ r c = 0)
    (hshift : ∀ r (c : Fin c₂), M₁ r ⟨k + c.val, by omega⟩ = M₂ r c) : M₁.rank = M₂.rank := by
  have hrk {r c : ℕ} (M : Matrix (Fin r) (Fin c) F) :
      M.rank = Module.finrank F (LinearMap.range M.vecMulLinear) := by
    rw [← Matrix.rank_transpose]; change Module.finrank F (LinearMap.range Mᵀ.mulVecLin) = _
    rw [Matrix.mulVecLin_transpose]
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker M₁.vecMulLinear
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker M₂.vecMulLinear
  rw [← hrk] at hrn₁ hrn₂
  have hker : LinearMap.ker M₁.vecMulLinear = LinearMap.ker M₂.vecMulLinear := by
    ext u; rw [LinearMap.mem_ker, LinearMap.mem_ker]; change u ᵥ* M₁ = 0 ↔ u ᵥ* M₂ = 0
    refine ⟨fun h ↦ funext fun c ↦ by
      simpa [Matrix.vecMul, dotProduct, hshift] using congr_fun h ⟨k + c.val, by omega⟩,
      fun h ↦ funext fun c ↦ ?_⟩
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    by_cases hc : c.val < k
    · exact Finset.sum_eq_zero fun r _ ↦ by simp [h0 r c hc]
    · rw [show (∑ r : Fin r₁, u r * M₁ r c) = (u ᵥ* M₂) ⟨c.val - k, by omega⟩ by
        simp only [Matrix.vecMul, dotProduct, ← hshift]
        exact Finset.sum_congr rfl fun r _ ↦ by congr 2; ext; dsimp; omega, h, Pi.zero_apply]
  rw [hker] at hrn₁; omega

private lemma subspaceDist_quasiPending_19 {F : Type*} [Field F]
    {u v : Fin 19 → Fin 2} (hu : binWeight u = 6) (hv : binWeight v = 6)
    (d r₁ c₁ : ℕ) (hm : r₁ ≤ 6) (hd : d ≤ 13) (hc₁ : c₁ ≤ d)
    (hpiv : ∀ r : Fin r₁, pivotOrderEmb u ⟨r.val, by rw [hu]; omega⟩ =
      pivotOrderEmb v ⟨r.val, by rw [hv]; omega⟩)
    (hnon : ∀ c : Fin d, nonPivotOrderEmb u ⟨c.val, by rw [hu]; omega⟩ =
      nonPivotOrderEmb v ⟨c.val, by rw [hv]; omega⟩)
    (hcol_u : ∀ c : Fin d, (ferrersDiagramOfVec u).colHeight
      ⟨c.val, by rw [hu]; omega⟩ ≤ r₁)
    (hcol_v : ∀ c : Fin d, (ferrersDiagramOfVec v).colHeight
      ⟨c.val, by rw [hv]; omega⟩ ≤ r₁)
    {Qu Qv : Matrix (Fin r₁) (Fin c₁) F}
    {Ru : Matrix (Fin 6) (Fin (19 - 6 - d)) F}
    {Rv : Matrix (Fin 6) (Fin (19 - 6 - d)) F}
    (hRu : ((insertQuasiPending d r₁ c₁ Qu Ru).submatrix (Fin.cast hu) (Fin.cast (by rw [hu]))) ∈
      (ferrersDiagramOfVec u).matrixSpace F)
    (hRv : ((insertQuasiPending d r₁ c₁ Qv Rv).submatrix (Fin.cast hv) (Fin.cast (by rw [hv]))) ∈
      (ferrersDiagramOfVec v).matrixSpace F)
    (hdist : 8 ≤ hammingDist u v + 2 * (Qu - Qv).rank) :
    8 ≤ SubspaceCode.subspaceDist
      (echelonLift u
        ((insertQuasiPending d r₁ c₁ Qu Ru).submatrix (Fin.cast hu) (Fin.cast (by rw [hu]))))
      (echelonLift v
        ((insertQuasiPending d r₁ c₁ Qv Rv).submatrix (Fin.cast hv) (Fin.cast (by rw [hv])))) := by
  have hm_u : r₁ ≤ binWeight u := by rw [hu]; exact hm
  have hm_v : r₁ ≤ binWeight v := by rw [hv]; exact hm
  have hd_u : d ≤ 19 - binWeight u := by rw [hu]; exact hd
  have hd_v : d ≤ 19 - binWeight v := by rw [hv]; exact hd
  have hqp := hammingDist_add_two_mul_rank_quasiPendingSubmatrix_le_subspaceDist hRu hRv
    hm_u hm_v hd_u hd_v
    (fun i ↦ hpiv i) (fun c ↦ hnon c) (fun c ↦ hcol_u c) (fun c ↦ hcol_v c)
  have hrank_eq : (quasiPendingSubmatrix r₁ d
      ((insertQuasiPending d r₁ c₁ Qu Ru).submatrix
        (Fin.cast hu) (Fin.cast (show 19 - binWeight u = 19 - 6 by rw [hu]))) -
      quasiPendingSubmatrix r₁ d
      ((insertQuasiPending d r₁ c₁ Qv Rv).submatrix
        (Fin.cast hv) (Fin.cast (show 19 - binWeight v = 19 - 6 by rw [hv])))).rank =
      (Qu - Qv).rank := by
    refine rank_eq_of_shift_cols_19 (d - c₁) (by omega) _ (Qu - Qv)
      (fun r c hc ↦ ?_) (fun r c ↦ ?_)
    · rw [Matrix.sub_apply, quasiPendingSubmatrix_apply hm_u hd_u,
        quasiPendingSubmatrix_apply hm_v hd_v]
      dsimp only [Matrix.submatrix_apply, Fin.cast, Fin.castLE]
      rw [insertQuasiPending_apply, insertQuasiPending_apply]
      have hcd : c.val < d := c.isLt
      have hnot : ¬ d - c₁ ≤ c.val := by omega
      simp only [hcd, r.isLt, hnot, ↓reduceDIte, sub_self]
    · rw [Matrix.sub_apply, Matrix.sub_apply, quasiPendingSubmatrix_apply hm_u hd_u,
        quasiPendingSubmatrix_apply hm_v hd_v]
      dsimp only [Matrix.submatrix_apply, Fin.cast, Fin.castLE]
      rw [insertQuasiPending_apply, insertQuasiPending_apply]
      have hcd : d - c₁ + c.val < d := by omega
      have hge : d - c₁ ≤ d - c₁ + c.val := Nat.le_add_right _ _
      simp only [hcd, r.isLt, hge, ↓reduceDIte, Nat.add_sub_cancel_left]
  rw [hrank_eq] at hqp; exact hdist.trans hqp

private lemma ncard_biUnion_pairwise19 {α ι : Type*} (S : Finset ι) (f : ι → Set α)
    (hdisj : Pairwise fun a b ↦ Disjoint (f a) (f b)) (hfin : ∀ i ∈ S, (f i).Finite) :
    (⋃ i ∈ S, f i).ncard = ∑ i ∈ S, (f i).ncard := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hT : ∀ i ∈ T, (f i).Finite := fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hdisj_a : Disjoint (f a) (⋃ i ∈ T, f i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (fun heq ↦ ha (heq ▸ hi))
    have hfin_T : (⋃ i ∈ T, f i).Finite := T.finite_toSet.biUnion hT
    rw [Finset.set_biUnion_insert, Set.ncard_union_eq hdisj_a (hfin a (Finset.mem_insert_self a T))
      hfin_T, Finset.sum_insert ha, ih hT]

/-- Lower bound on $\overline{A}_q(19, 8, 6)$ for every finite field $F$, obtained via the
26 identifying vectors of Table 4 (`coro1986`). -/
theorem maxLMRDCodeCard_19_8_6_ge (F : Type*) [Field F] [Finite F] :
    let _ : Fintype F := Fintype.ofFinite F
    (if 3 ≤ Fintype.card F then
      Fintype.card F ^ 39 + Fintype.card F ^ 27 + Fintype.card F ^ 23 +
        2 * Fintype.card F ^ 21 + 3 * Fintype.card F ^ 20 + 4 * Fintype.card F ^ 19 +
        Fintype.card F ^ 18 + Fintype.card F ^ 17 + 2 * Fintype.card F ^ 15 +
        2 * Fintype.card F ^ 13 + 2 * Fintype.card F ^ 11 + Fintype.card F ^ 10 +
        Fintype.card F ^ 9 + 2 * Fintype.card F ^ 7 + Fintype.card F ^ 4 + 1
    else
      Fintype.card F ^ 39 + Fintype.card F ^ 27 + Fintype.card F ^ 23 +
        2 * Fintype.card F ^ 21 + 3 * Fintype.card F ^ 20 + Fintype.card F ^ 19 +
        Fintype.card F ^ 17 + 2 * Fintype.card F ^ 15 + 2 * Fintype.card F ^ 13 +
        2 * Fintype.card F ^ 11 + Fintype.card F ^ 10 + Fintype.card F ^ 9 +
        2 * Fintype.card F ^ 7 + Fintype.card F ^ 4 + 1) ≤
      maxLMRDCodeCard F 19 8 6 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card.nat_succ_le
  obtain ⟨D_A, hD_A⟩ := exists_isLinearMRDCode F 6 (19 - 6) 4 (by decide) (by decide)
  have hcardA : (liftedCode (D_A : Set (Matrix (Fin 6) (Fin (19 - 6)) F))).ncard =
      Fintype.card F ^ 39 := by
    have hL := liftedCode_of_isLinearMRDCode (F := F) (n := 19) (k := 6) (δ := 4)
      (by decide) (by decide) hD_A
    simpa using hL.2.2
  have hvecA : ∀ U ∈ liftedCode (D_A : Set (Matrix (Fin 6) (Fin (19 - 6)) F)),
      identifyingVec U = table4VecA := by
    rintro _ ⟨A, _, rfl⟩
    have hrref : IsRREF (liftMatrix (n := 19) A) (Fin.castLEOrderEmb (by decide : 6 ≤ 19)) :=
      ⟨fun i ↦ by rw [liftMatrix_apply]; simp [i.isLt],
       fun i j hj ↦ by
         have hlt : j.val < 6 := lt_trans hj i.isLt
         have hne : i.val ≠ j.val := ne_of_gt hj
         rw [liftMatrix_apply]; simp [hlt, hne],
       fun r i hne ↦ by rw [liftMatrix_apply]; simp [i.isLt, Fin.val_ne_of_ne hne]⟩
    apply binVec_ext_of_pivotFinset; rw [liftSubspace_def, hrref.pivotFinset_identifyingVec_eq]
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.castLEOrderEmb_apply,
      Fin.castLE, mem_pivotFinset_iff, table4VecA]
    refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> decide, fun hj ↦ ?_⟩
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    all_goals exact absurd hj (by decide)
  obtain ⟨M_code, hM_code⟩ := exists_isLinearMRDCode F 2 3 2 (by decide) (by decide)
  have hM_card : (M_code : Set (Matrix (Fin 2) (Fin 3) F)).ncard = Fintype.card F ^ 3 := by
    have hr := hM_code.isRankMetricCode.1
    rw [mrdBound_of_le (by decide) (by decide)] at hr; exact hr
  have h5_M : 5 ≤ Fintype.card (M_code : Set (Matrix (Fin 2) (Fin 3) F)) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hM_card
    calc 5 ≤ 2 ^ 3 := by decide
      _ ≤ Fintype.card F ^ 3 := Nat.pow_le_pow_left hq2 3
      _ = _ := hM_card.symm
  let ι_M : Fin 5 ↪ (M_code : Set (Matrix (Fin 2) (Fin 3) F)) :=
    (Fin.castLEEmb h5_M).trans (Fintype.equivFin _).symm.toEmbedding
  let M : Fin 5 → Matrix (Fin 2) (Fin 3) F := fun c ↦ (ι_M c).1
  have hM_dist : ∀ a b : Fin 5, a ≠ b → 2 ≤ (M a - M b).rank := fun a b hab ↦ by
    have hne : M a ≠ M b := fun h ↦ hab (ι_M.injective (Subtype.ext h))
    exact (isLinearMRDCode_iff.mp hM_code).2 (M a - M b)
      (M_code.sub_mem (ι_M a).2 (ι_M b).2) (sub_ne_zero.mpr hne)
  obtain ⟨N_code, hN_code⟩ := exists_isLinearMRDCode F 2 2 2 (by decide) (by decide)
  have hN_card : (N_code : Set (Matrix (Fin 2) (Fin 2) F)).ncard = Fintype.card F ^ 2 := by
    have hr := hN_code.isRankMetricCode.1
    rw [mrdBound_of_le le_rfl (by decide)] at hr; exact hr
  let C_idx : Finset (Fin 8) :=
    if 3 ≤ Fintype.card F then Finset.univ else Finset.univ.filter (fun m : Fin 8 ↦ m.val < 4)
  have hC_idx_card : C_idx.card ≤ Fintype.card (N_code : Set (Matrix (Fin 2) (Fin 2) F)) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hN_card
    by_cases h3 : 3 ≤ Fintype.card F
    · have h8 : 8 ≤ Fintype.card F ^ 2 := calc 8 ≤ 3 ^ 2 := by decide
        _ ≤ Fintype.card F ^ 2 := Nat.pow_le_pow_left h3 2
      have hc : C_idx.card ≤ 8 := (Finset.card_le_univ C_idx).trans_eq (by decide)
      omega
    · have hc : C_idx.card = 4 := by
        dsimp only [C_idx]; rw [ite_eq_right (fun h ↦ absurd h h3)]; decide
      have h4 : 4 ≤ Fintype.card F ^ 2 := calc 4 = 2 ^ 2 := by decide
        _ ≤ Fintype.card F ^ 2 := Nat.pow_le_pow_left hq2 2
      omega
  let eqC := Finset.equivFin C_idx
  let ι_N : Fin C_idx.card ↪ (N_code : Set (Matrix (Fin 2) (Fin 2) F)) :=
    (Fin.castLEEmb hC_idx_card).trans (Fintype.equivFin _).symm.toEmbedding
  let N : Fin 8 → Matrix (Fin 2) (Fin 2) F := fun m ↦
    if hm : m ∈ C_idx then (ι_N (eqC ⟨m, hm⟩)).1 else 0
  have hN_dist : ∀ m₁ ∈ C_idx, ∀ m₂ ∈ C_idx, m₁ ≠ m₂ → 2 ≤ (N m₁ - N m₂).rank := by
    intro m₁ hm₁ m₂ hm₂ hm_ne
    have hmem₁ : N m₁ ∈ N_code := by dsimp [N]; simp only [hm₁, ↓reduceDIte]; exact (ι_N _).2
    have hmem₂ : N m₂ ∈ N_code := by dsimp [N]; simp only [hm₂, ↓reduceDIte]; exact (ι_N _).2
    have hne : N m₁ ≠ N m₂ := fun h ↦ by
      dsimp [N] at h; simp only [hm₁, hm₂, ↓reduceDIte] at h
      exact hm_ne (congrArg Subtype.val (eqC.injective (ι_N.injective (Subtype.ext h))))
    exact (isLinearMRDCode_iff.mp hN_code).2 (N m₁ - N m₂)
      (N_code.sub_mem hmem₁ hmem₂) (sub_ne_zero.mpr hne)
  choose D_B hD_B using exists_isFDRMC_table4VecB F
  choose D_C hD_C using exists_isFDRMC_table4VecC F
  obtain ⟨C9, hC9⟩ := exists_isOptimalFDRMC_table4Nu9 F
  obtain ⟨C10, hC10⟩ := exists_isOptimalFDRMC_table4Nu10 F
  have hD_B_mem : ∀ (i : Fin 15) (R : Matrix (Fin 6) (Fin 10) F), R ∈ D_B i →
      ((insertQuasiPending 3 2 3 (M (table4ClassB i)) R).submatrix
        (Fin.cast (binWeight_table4VecB i)) (Fin.cast (by rw [binWeight_table4VecB i]))) ∈
        (ferrersDiagramOfVec (table4VecB i)).matrixSpace F := by
    intro i R hR
    refine insertQuasiPending_mem_matrixSpace (table4VecB i) (binWeight_table4VecB i) 3 2 3
      (fun j _ hj ↦ (table4VecB_qp_pivots i).2.2.2 ⟨j.val, hj⟩) (M (table4ClassB i)) ?_
    exact (isFDRMC_iff.mp (hD_B i)).1 hR
  have hD_C_mem : ∀ (m : Fin 8) (R : Matrix (Fin 6) (Fin 9) F), R ∈ D_C m →
      ((insertQuasiPending 4 2 2 (N m) R).submatrix
        (Fin.cast (binWeight_table4VecC m)) (Fin.cast (by rw [binWeight_table4VecC m]))) ∈
        (ferrersDiagramOfVec (table4VecC m)).matrixSpace F := by
    intro m R hR
    refine insertQuasiPending_mem_matrixSpace (table4VecC m) (binWeight_table4VecC m) 4 2 2
      (fun j hj1 hj2 ↦ by
        have hv : j.val = 2 ∨ j.val = 3 := by omega
        rcases hv with h | h
        · have hj_eq : j = ⟨0 + 2, by rw [binWeight_table4VecC]; omega⟩ := Fin.ext h
          rw [hj_eq]; exact (table4VecC_qp_pivots m).2.2.2 ⟨0, by decide⟩
        · have hj_eq : j = ⟨1 + 2, by rw [binWeight_table4VecC]; omega⟩ := Fin.ext h
          rw [hj_eq]; exact (table4VecC_qp_pivots m).2.2.2 ⟨1, by decide⟩)
      (N m) ((isFDRMC_iff.mp (hD_C m)).1 hR)
  have hw9 : binWeight table4Nu9 = 6 := binWeight_table4Nu9
  have hw10 : binWeight table4Nu10 = 6 := binWeight_table4Nu10
  let Φ9 (A : Matrix (Fin 6) (Fin 13) F) : Matrix (Fin (binWeight table4Nu9))
      (Fin (19 - binWeight table4Nu9)) F :=
    A.submatrix (Fin.cast hw9) (Fin.cast (by rw [hw9]))
  let Φ10 (A : Matrix (Fin 6) (Fin 13) F) : Matrix (Fin (binWeight table4Nu10))
      (Fin (19 - binWeight table4Nu10)) F :=
    A.submatrix (Fin.cast hw10) (Fin.cast (by rw [hw10]))
  have hΦ9_inj : Function.Injective Φ9 := fun A B h ↦ by
    ext i j; exact congr_fun (congr_fun h ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
  have hΦ10_inj : Function.Injective Φ10 := fun A B h ↦ by
    ext i j; exact congr_fun (congr_fun h ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
  have hC9_sub : ∀ A ∈ C9, Φ9 A ∈ (ferrersDiagramOfVec table4Nu9).matrixSpace F := by
    intro A hA i j hij
    exact hC9.1 hA ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by simpa [Φ9, Fin.cast] using hij)
  have hC10_sub : ∀ A ∈ C10, Φ10 A ∈ (ferrersDiagramOfVec table4Nu10).matrixSpace F := by
    intro A hA i j hij
    exact hC10.1 hA ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by simpa [Φ10, Fin.cast] using hij)
  let codeA19 := liftedCode (D_A : Set (Matrix (Fin 6) (Fin (19 - 6)) F))
  let compB : Fin 15 → Set (Submodule F (Fin 19 → F)) := fun i ↦
    componentOfVec (table4VecB i) (binWeight_table4VecB i) 3 2 3 (M (table4ClassB i)) (D_B i)
  let compC : Fin 8 → Set (Submodule F (Fin 19 → F)) := fun m ↦
    componentOfVec (table4VecC m) (binWeight_table4VecC m) 4 2 2 (N m) (D_C m)
  let codeB19 : Set (Submodule F (Fin 19 → F)) := ⋃ i : Fin 15, compB i
  let codeC19 : Set (Submodule F (Fin 19 → F)) := ⋃ m ∈ C_idx, compC m
  let S9 : Set (Submodule F (Fin 19 → F)) := echelonLiftedCode table4Nu9 (Φ9 '' (C9 : Set _))
  let S10 : Set (Submodule F (Fin 19 → F)) := echelonLiftedCode table4Nu10 (Φ10 '' (C10 : Set _))
  let D19 : Set (Submodule F (Fin 19 → F)) := codeA19 ∪ codeB19 ∪ codeC19 ∪ S9 ∪ S10
  have hmem_compB : ∀ {i : Fin 15} {U : Submodule F (Fin 19 → F)}, U ∈ compB i →
      ∃ R ∈ D_B i, echelonLift (table4VecB i)
        ((insertQuasiPending 3 2 3 (M (table4ClassB i)) R).submatrix
          (Fin.cast (binWeight_table4VecB i)) (Fin.cast (by rw [binWeight_table4VecB i]))) = U :=
    fun hU ↦ mem_componentOfVec_iff.mp hU
  have hmem_compC : ∀ {m : Fin 8} {U : Submodule F (Fin 19 → F)}, U ∈ compC m →
      ∃ R ∈ D_C m, echelonLift (table4VecC m)
        ((insertQuasiPending 4 2 2 (N m) R).submatrix
          (Fin.cast (binWeight_table4VecC m)) (Fin.cast (by rw [binWeight_table4VecC m]))) = U :=
    fun hU ↦ mem_componentOfVec_iff.mp hU
  have hidB : ∀ (i : Fin 15) (U : Submodule F (Fin 19 → F)), U ∈ compB i →
      identifyingVec U = table4VecB i := fun i _ hU ↦ by
    rcases hmem_compB hU with ⟨R, hR, rfl⟩
    exact identifyingVec_echelonLift _ (hD_B_mem i R hR)
  have hidC : ∀ (m : Fin 8) (U : Submodule F (Fin 19 → F)), U ∈ compC m →
      identifyingVec U = table4VecC m := fun m _ hU ↦ by
    rcases hmem_compC hU with ⟨R, hR, rfl⟩
    exact identifyingVec_echelonLift _ (hD_C_mem m R hR)
  have hid9 : ∀ U ∈ S9, identifyingVec U = table4Nu9 := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact identifyingVec_echelonLift _ (hC9_sub A hA)
  have hid10 : ∀ U ∈ S10, identifyingVec U = table4Nu10 := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact identifyingVec_echelonLift _ (hC10_sub A hA)
  have hdim : SubspaceCode.IsConstantDimCode 6 D19 := by
    rintro U ((((hA | hB) | hC) | h9) | h10)
    · exact isConstantDimCode_liftedCode (by decide : 6 ≤ 19) _ U hA
    · rcases Set.mem_iUnion.mp hB with ⟨i, hUi⟩
      rcases hmem_compB hUi with ⟨R, _, rfl⟩
      rw [finrank_echelonLift, binWeight_table4VecB]
    · rcases Set.mem_iUnion₂.mp hC with ⟨m, _, hUm⟩
      rcases hmem_compC hUm with ⟨R, _, rfl⟩
      rw [finrank_echelonLift, binWeight_table4VecC]
    · rcases h9 with ⟨_, ⟨A, _, rfl⟩, rfl⟩
      rw [finrank_echelonLift, binWeight_table4Nu9]
    · rcases h10 with ⟨_, ⟨A, _, rfl⟩, rfl⟩
      rw [finrank_echelonLift, binWeight_table4Nu10]
  have hdist : SubspaceCode.IsMinDistCode 8 D19 := by
    rintro U ((((hUA | hUB) | hUC) | hU9) | hU10)
      V ((((hVA | hVB) | hVC) | hV9) | hV10) hne
    · rw [show (8 : ℕ) = 2 * 4 by decide]
      exact isMinDistCode_liftedCode (by decide : 6 ≤ 19) (fun A hA B hB hneAB ↦
        (isLinearMRDCode_iff.mp hD_A).2 (A - B) (D_A.sub_mem hA hB) (sub_ne_zero.mpr hneAB))
        U hUA V hVA hne
    · rcases Set.mem_iUnion.mp hVB with ⟨j, hVj⟩
      have h8 := table4_hd_AB j
      rw [← hvecA U hUA, ← hidB j V hVj] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion₂.mp hVC with ⟨m, _, hVm⟩
      have h8 := table4_hd_AC m
      rw [← hvecA U hUA, ← hidC m V hVm] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · have h8 := table4_hd_Nu9.1
      rw [← hvecA U hUA, ← hid9 V hV9] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · have h8 := table4_hd_Nu10.1
      rw [← hvecA U hUA, ← hid10 V hV10] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion.mp hUB with ⟨i, hUi⟩
      have h8 := table4_hd_AB i
      rw [← hvecA V hVA, ← hidB i U hUi, hammingDist_comm] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion.mp hUB with ⟨i, hUi⟩
      rcases Set.mem_iUnion.mp hVB with ⟨j, hVj⟩
      rcases hmem_compB hUi with ⟨R₁, hR₁, rfl⟩
      rcases hmem_compB hVj with ⟨R₂, hR₂, rfl⟩
      by_cases hij : i = j
      · subst hij
        rw [subspaceDist_echelonLift_eq_two_mul_rankDist, rankDist_def]
        have hsub : ((insertQuasiPending 3 2 3 (M (table4ClassB i)) R₁).submatrix
              (Fin.cast (binWeight_table4VecB i)) (Fin.cast (by rw [binWeight_table4VecB i])) -
            (insertQuasiPending 3 2 3 (M (table4ClassB i)) R₂).submatrix
              (Fin.cast (binWeight_table4VecB i)) (Fin.cast (by rw [binWeight_table4VecB i]))) =
            (insertQuasiPending 3 2 3 (M (table4ClassB i)) R₁ -
              insertQuasiPending 3 2 3 (M (table4ClassB i)) R₂).submatrix
              (Fin.castOrderIso (binWeight_table4VecB i)).toEquiv
              (Fin.castOrderIso (show 19 - binWeight (table4VecB i) = 19 - 6 by
                rw [binWeight_table4VecB i])).toEquiv := by
          ext r c; rfl
        rw [hsub, Matrix.rank_submatrix,
          rank_sub_insertQuasiPending_eq_rank_sub_res (by decide)]
        have hneR : R₁ ≠ R₂ := fun h ↦ hne (by rw [h])
        have hrk := (isFDRMC_iff.mp (hD_B i)).2.2 (R₁ - R₂) ((D_B i).sub_mem hR₁ hR₂)
          (sub_ne_zero.mpr hneR)
        omega
      · refine subspaceDist_quasiPending_19 (binWeight_table4VecB i) (binWeight_table4VecB j)
          3 2 3 (by decide) (by decide) le_rfl
          (fun r ↦ (table4VecB_qp_pivots i).1 r |>.trans ((table4VecB_qp_pivots j).1 r).symm)
          (fun c ↦ (table4VecB_qp_pivots i).2.1 c |>.trans ((table4VecB_qp_pivots j).2.1 c).symm)
          (fun c ↦ (table4VecB_qp_pivots i).2.2.1 c)
          (fun c ↦ (table4VecB_qp_pivots j).2.2.1 c)
          (hD_B_mem i R₁ hR₁) (hD_B_mem j R₂ hR₂) ?_
        have hhd := table4_hd_BB i j hij
        by_cases hc : table4ClassB i = table4ClassB j
        · simp only [hc, ↓reduceIte] at hhd; omega
        · simp only [hc, ↓reduceIte] at hhd
          have hrk := hM_dist (table4ClassB i) (table4ClassB j) hc
          omega
    · rcases Set.mem_iUnion.mp hUB with ⟨i, hUi⟩
      rcases Set.mem_iUnion₂.mp hVC with ⟨m, _, hVm⟩
      have h8 := table4_hd_BC i m
      rw [← hidB i U hUi, ← hidC m V hVm] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion.mp hUB with ⟨i, hUi⟩
      have h8 := table4_hd_Nu9.2.1 i
      rw [← hidB i U hUi, ← hid9 V hV9] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion.mp hUB with ⟨i, hUi⟩
      have h8 := table4_hd_Nu10.2.1 i
      rw [← hidB i U hUi, ← hid10 V hV10] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion₂.mp hUC with ⟨m, _, hUm⟩
      have h8 := table4_hd_AC m
      rw [← hvecA V hVA, ← hidC m U hUm, hammingDist_comm] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion₂.mp hUC with ⟨m, _, hUm⟩
      rcases Set.mem_iUnion.mp hVB with ⟨j, hVj⟩
      have h8 := table4_hd_BC j m
      rw [← hidC m U hUm, ← hidB j V hVj, hammingDist_comm] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion₂.mp hUC with ⟨m₁, hm₁, hUm⟩
      rcases Set.mem_iUnion₂.mp hVC with ⟨m₂, hm₂, hVm⟩
      rcases hmem_compC hUm with ⟨R₁, hR₁, rfl⟩
      rcases hmem_compC hVm with ⟨R₂, hR₂, rfl⟩
      by_cases hm : m₁ = m₂
      · subst hm
        rw [subspaceDist_echelonLift_eq_two_mul_rankDist, rankDist_def]
        have hsub : ((insertQuasiPending 4 2 2 (N m₁) R₁).submatrix
              (Fin.cast (binWeight_table4VecC m₁)) (Fin.cast (by rw [binWeight_table4VecC m₁])) -
            (insertQuasiPending 4 2 2 (N m₁) R₂).submatrix
              (Fin.cast (binWeight_table4VecC m₁)) (Fin.cast (by rw [binWeight_table4VecC m₁]))) =
            (insertQuasiPending 4 2 2 (N m₁) R₁ -
              insertQuasiPending 4 2 2 (N m₁) R₂).submatrix
              (Fin.castOrderIso (binWeight_table4VecC m₁)).toEquiv
              (Fin.castOrderIso (show 19 - binWeight (table4VecC m₁) = 19 - 6 by
                rw [binWeight_table4VecC m₁])).toEquiv := by
          ext r c; rfl
        rw [hsub, Matrix.rank_submatrix,
          rank_sub_insertQuasiPending_eq_rank_sub_res (by decide)]
        have hneR : R₁ ≠ R₂ := fun h ↦ hne (by rw [h])
        have hrk := (isFDRMC_iff.mp (hD_C m₁)).2.2 (R₁ - R₂) ((D_C m₁).sub_mem hR₁ hR₂)
          (sub_ne_zero.mpr hneR)
        omega
      · refine subspaceDist_quasiPending_19 (binWeight_table4VecC m₁) (binWeight_table4VecC m₂)
          4 2 2 (by decide) (by decide) (by decide)
          (fun r ↦ (table4VecC_qp_pivots m₁).1 r |>.trans ((table4VecC_qp_pivots m₂).1 r).symm)
          (fun c ↦ (table4VecC_align m₁).1 c |>.trans ((table4VecC_align m₂).1 c).symm)
          (fun c ↦ (table4VecC_align m₁).2 c) (fun c ↦ (table4VecC_align m₂).2 c)
          (hD_C_mem m₁ R₁ hR₁) (hD_C_mem m₂ R₂ hR₂) ?_
        have hhd := table4_hd_CC m₁ m₂ hm
        have hrk := hN_dist m₁ hm₁ m₂ hm₂ hm
        omega
    · rcases Set.mem_iUnion₂.mp hUC with ⟨m, _, hUm⟩
      have h8 := table4_hd_Nu9.2.2 m
      rw [← hidC m U hUm, ← hid9 V hV9] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion₂.mp hUC with ⟨m, _, hUm⟩
      have h8 := table4_hd_Nu10.2.2 m
      rw [← hidC m U hUm, ← hid10 V hV10] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · have h8 := table4_hd_Nu9.1
      rw [← hvecA V hVA, ← hid9 U hU9, hammingDist_comm] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion.mp hVB with ⟨j, hVj⟩
      have h8 := table4_hd_Nu9.2.1 j
      rw [← hid9 U hU9, ← hidB j V hVj, hammingDist_comm] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion₂.mp hVC with ⟨m, _, hVm⟩
      have h8 := table4_hd_Nu9.2.2 m
      rw [← hid9 U hU9, ← hidC m V hVm, hammingDist_comm] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases hU9 with ⟨_, ⟨A, hA, rfl⟩, rfl⟩; rcases hV9 with ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      rw [subspaceDist_echelonLift_eq_two_mul_rankDist, rankDist_def]
      have hneAB : A ≠ B := fun h ↦ hne (by rw [h])
      have hrk : 4 ≤ (A - B).rank := hC9.2.2 (A - B) (C9.sub_mem hA hB) (sub_ne_zero.mpr hneAB)
      have hreq : (Φ9 A - Φ9 B).rank = (A - B).rank := by
        have hsub : Φ9 A - Φ9 B = (A - B).submatrix
            (Fin.castOrderIso binWeight_table4Nu9).toEquiv
            (Fin.castOrderIso (by rw [binWeight_table4Nu9])).toEquiv := by
          ext r c; rfl
        rw [hsub, Matrix.rank_submatrix]
      omega
    · have h8 := table4_hd_Nu9_10
      rw [← hid9 U hU9, ← hid10 V hV10] at h8
      exact h8.symm.le.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · have h8 := table4_hd_Nu10.1
      rw [← hvecA V hVA, ← hid10 U hU10, hammingDist_comm] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion.mp hVB with ⟨j, hVj⟩
      have h8 := table4_hd_Nu10.2.1 j
      rw [← hid10 U hU10, ← hidB j V hVj, hammingDist_comm] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion₂.mp hVC with ⟨m, _, hVm⟩
      have h8 := table4_hd_Nu10.2.2 m
      rw [← hid10 U hU10, ← hidC m V hVm, hammingDist_comm] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · have h8 := table4_hd_Nu9_10
      rw [← hid10 U hU10, ← hid9 V hV9, hammingDist_comm] at h8
      exact h8.symm.le.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases hU10 with ⟨_, ⟨A, hA, rfl⟩, rfl⟩; rcases hV10 with ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      rw [subspaceDist_echelonLift_eq_two_mul_rankDist, rankDist_def]
      have hneAB : A ≠ B := fun h ↦ hne (by rw [h])
      have hrk : 4 ≤ (A - B).rank := hC10.2.2 (A - B) (C10.sub_mem hA hB) (sub_ne_zero.mpr hneAB)
      have hreq : (Φ10 A - Φ10 B).rank = (A - B).rank := by
        have hsub : Φ10 A - Φ10 B = (A - B).submatrix
            (Fin.castOrderIso binWeight_table4Nu10).toEquiv
            (Fin.castOrderIso (by rw [binWeight_table4Nu10])).toEquiv := by
          ext r c; rfl
        rw [hsub, Matrix.rank_submatrix]
      omega
  have hlmrd : ContainsLiftedMRDCode F 6 4 D19 :=
    ⟨D_A, hD_A, fun U hU ↦ Or.inl (Or.inl (Or.inl (Or.inl hU)))⟩
  have hle := le_maxLMRDCodeCard (F := F) (n := 19) (d := 8) (k := 6) hdim hdist
    (by simpa using hlmrd)
  have hdisjAB : Disjoint codeA19 codeB19 := Set.disjoint_left.mpr fun U hUA hUB ↦ by
    rcases Set.mem_iUnion.mp hUB with ⟨i, hUi⟩
    have h8 := table4_hd_AB i
    rw [← hvecA U hUA, ← hidB i U hUi, hammingDist_self] at h8; omega
  have hdisjAC : Disjoint codeA19 codeC19 := Set.disjoint_left.mpr fun U hUA hUC ↦ by
    rcases Set.mem_iUnion₂.mp hUC with ⟨m, _, hUm⟩
    have h8 := table4_hd_AC m
    rw [← hvecA U hUA, ← hidC m U hUm, hammingDist_self] at h8; omega
  have hdisjBC : Disjoint codeB19 codeC19 := Set.disjoint_left.mpr fun U hUB hUC ↦ by
    rcases Set.mem_iUnion.mp hUB with ⟨i, hUi⟩
    rcases Set.mem_iUnion₂.mp hUC with ⟨m, _, hUm⟩
    have h8 := table4_hd_BC i m
    rw [← hidB i U hUi, ← hidC m U hUm, hammingDist_self] at h8; omega
  have hdisj9 : Disjoint (codeA19 ∪ codeB19 ∪ codeC19) S9 := Set.disjoint_left.mpr fun U hU hU9 ↦ by
    rcases hU with (hUA | hUB) | hUC
    · have h8 := table4_hd_Nu9.1
      rw [← hvecA U hUA, ← hid9 U hU9, hammingDist_self] at h8; omega
    · rcases Set.mem_iUnion.mp hUB with ⟨i, hUi⟩
      have h8 := table4_hd_Nu9.2.1 i
      rw [← hidB i U hUi, ← hid9 U hU9, hammingDist_self] at h8; omega
    · rcases Set.mem_iUnion₂.mp hUC with ⟨m, _, hUm⟩
      have h8 := table4_hd_Nu9.2.2 m
      rw [← hidC m U hUm, ← hid9 U hU9, hammingDist_self] at h8; omega
  have hdisj10 : Disjoint (codeA19 ∪ codeB19 ∪ codeC19 ∪ S9) S10 :=
      Set.disjoint_left.mpr fun U hU hU10 ↦ by
    rcases hU with ((hUA | hUB) | hUC) | hU9
    · have h8 := table4_hd_Nu10.1
      rw [← hvecA U hUA, ← hid10 U hU10, hammingDist_self] at h8; omega
    · rcases Set.mem_iUnion.mp hUB with ⟨i, hUi⟩
      have h8 := table4_hd_Nu10.2.1 i
      rw [← hidB i U hUi, ← hid10 U hU10, hammingDist_self] at h8; omega
    · rcases Set.mem_iUnion₂.mp hUC with ⟨m, _, hUm⟩
      have h8 := table4_hd_Nu10.2.2 m
      rw [← hidC m U hUm, ← hid10 U hU10, hammingDist_self] at h8; omega
    · have h8 := table4_hd_Nu9_10
      rw [← hid9 U hU9, ← hid10 U hU10, hammingDist_self] at h8; omega
  have hdisjB : Pairwise (fun i j : Fin 15 ↦ Disjoint (compB i) (compB j)) := by
    intro i j hij; rw [Set.disjoint_left]; intro U hUi hUj
    have hhd := table4_hd_BB i j hij
    rw [← hidB i U hUi, ← hidB j U hUj, hammingDist_self] at hhd
    split_ifs at hhd; omega
  have hdisjC : Pairwise (fun m₁ m₂ : Fin 8 ↦ Disjoint (compC m₁) (compC m₂)) := by
    intro m₁ m₂ hm; rw [Set.disjoint_left]; intro U hU1 hU2
    have hhd := table4_hd_CC m₁ m₂ hm
    rw [← hidC m₁ U hU1, ← hidC m₂ U hU2, hammingDist_self] at hhd; omega
  have hcardB : codeB19.ncard = ∑ i : Fin 15, (compB i).ncard := by
    rw [show codeB19 = ⋃ i ∈ (Finset.univ : Finset (Fin 15)), compB i by simp [codeB19]]
    exact ncard_biUnion_pairwise19 Finset.univ compB hdisjB (fun _ _ ↦ Set.toFinite _)
  have hcardB_val :
      (∑ i : Fin 15, (compB i).ncard) = ∑ i : Fin 15, Fintype.card F ^ table4DimB i :=
    Finset.sum_congr rfl fun i _ ↦ ncard_componentOfVec (binWeight_table4VecB i) 3 2 3
      (M (table4ClassB i)) (isFDRMC_iff.mp (hD_B i)).2.1
  have hcardC : codeC19.ncard = ∑ m ∈ C_idx, (compC m).ncard :=
    ncard_biUnion_pairwise19 C_idx compC hdisjC (fun _ _ ↦ Set.toFinite _)
  have hcardC_val :
      (∑ m ∈ C_idx, (compC m).ncard) = ∑ m ∈ C_idx, Fintype.card F ^ table4DimC m :=
    Finset.sum_congr rfl fun m _ ↦ ncard_componentOfVec (binWeight_table4VecC m) 4 2 2
      (N m) (isFDRMC_iff.mp (hD_C m)).2.1
  have hcard9 : S9.ncard = Fintype.card F ^ 13 := by
    rw [show S9 = echelonLiftedCode table4Nu9 (Φ9 '' (C9 : Set _)) from rfl,
      echelonLiftedCode_def, Set.ncard_image_of_injective _ (echelonLift_injective _),
      Set.ncard_image_of_injective _ hΦ9_inj, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact (Module.card_eq_pow_finrank (K := F) (V := C9)).trans (by rw [hC9.2.1])
  have hcard10 : S10.ncard = Fintype.card F ^ 10 := by
    rw [show S10 = echelonLiftedCode table4Nu10 (Φ10 '' (C10 : Set _)) from rfl,
      echelonLiftedCode_def, Set.ncard_image_of_injective _ (echelonLift_injective _),
      Set.ncard_image_of_injective _ hΦ10_inj, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact (Module.card_eq_pow_finrank (K := F) (V := C10)).trans (by rw [hC10.2.1])
  have hcardD19 : D19.ncard =
      codeA19.ncard + codeB19.ncard + codeC19.ncard + S9.ncard + S10.ncard := by
    rw [show D19 = (((codeA19 ∪ codeB19) ∪ codeC19) ∪ S9) ∪ S10 from rfl,
      Set.ncard_union_eq hdisj10 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisj9 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq (Disjoint.union_left hdisjAC hdisjBC) (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisjAB (Set.toFinite _) (Set.toFinite _)]
  rw [hcardD19, hcardA, hcardB, hcardB_val, hcardC, hcardC_val, hcard9, hcard10] at hle
  refine le_trans (le_of_eq ?_) hle
  set q := Fintype.card F
  have hsumB : (∑ i : Fin 15, q ^ table4DimB i) =
      q ^ 27 + q ^ 23 + q ^ 19 + q ^ 15 + q ^ 11 + q ^ 21 + q ^ 17 + q ^ 13 + q ^ 9 +
        q ^ 15 + q ^ 11 + q ^ 7 + q ^ 7 + q ^ 4 + q ^ 0 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_one]
    rfl
  by_cases hq3 : 3 ≤ q
  · have hq3' : 3 ≤ Fintype.card F := hq3
    have hCidx : C_idx = Finset.univ := by dsimp [C_idx]; simp only [hq3', ↓reduceIte]
    have hsumC : (∑ m ∈ C_idx, q ^ table4DimC m) =
        q ^ 21 + q ^ 20 + q ^ 20 + q ^ 20 + q ^ 19 + q ^ 19 + q ^ 19 + q ^ 18 := by
      rw [hCidx, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc, Fin.sum_univ_one]
      rfl
    simp only [hq3, ↓reduceIte]; rw [hsumB, hsumC]; ring
  · have hq3' : ¬ 3 ≤ Fintype.card F := hq3
    have hCidx : C_idx = ({0, 1, 2, 3} : Finset (Fin 8)) := by
      have h1 : C_idx = Finset.univ.filter (fun m : Fin 8 ↦ m.val < 4) := by
        dsimp [C_idx]; simp only [hq3', ↓reduceIte]
      rw [h1]; decide
    have hsumC : (∑ m ∈ C_idx, q ^ table4DimC m) = q ^ 21 + q ^ 20 + q ^ 20 + q ^ 20 := by
      rw [hCidx, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only [table4DimC]; ring
    simp only [hq3, ↓reduceIte]; rw [hsumB, hsumC]; ring

end Papers.arxiv_2510_27071
