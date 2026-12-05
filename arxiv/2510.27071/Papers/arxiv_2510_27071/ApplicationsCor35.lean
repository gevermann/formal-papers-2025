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

public import Papers.arxiv_2510_27071.ApplicationsCore
import Mathlib.Tactic.FinCases

/-!
# Section 3.3 Continued: Corollary 3.5 (`(17, 8, 6)`) and Table 3

This module formalizes Table 3 and Corollary 3.5 (`\label{coro1786}`, lines 873–976) of Xu and Li
(`arXiv:2510.27071v1`), proving `maxLMRDCodeCard_17_8_6_ge`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_27071

/-! ### 1. Table 3 Identifying Vectors, Classes, and Hamming Distances -/

/-- The unique vector in $\mathcal{A}$ of Table 3 (length 17, weight 6). -/
def table3VecA : Fin 17 → Fin 2 := ![1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0]

/-- The 10 vectors in $\mathcal{B}$ of Table 3 ($\nu^2_1, \dots, \nu^2_{10}$, length 17,
weight 6). -/
def table3VecB : Fin 10 → Fin 17 → Fin 2
  | 0 => ![1,1,0,0,0,0,1,1,1,1,0,0,0,0,0,0,0]
  | 1 => ![1,1,0,0,0,0,1,1,0,0,1,1,0,0,0,0,0]
  | 2 => ![1,1,0,0,0,0,1,1,0,0,0,0,1,1,0,0,0]
  | 3 => ![1,1,0,0,0,0,1,1,0,0,0,0,0,0,1,1,0]
  | 4 => ![1,1,0,0,0,0,0,0,1,1,1,1,0,0,0,0,0]
  | 5 => ![1,1,0,0,0,0,0,0,1,1,0,0,1,1,0,0,0]
  | 6 => ![1,1,0,0,0,0,0,0,1,1,0,0,0,0,1,1,0]
  | 7 => ![1,1,0,0,0,0,0,0,0,0,1,1,1,1,0,0,0]
  | 8 => ![1,1,0,0,0,0,0,0,0,0,1,1,0,0,1,1,0]
  | 9 => ![1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,0]

/-- Partition of `table3VecB` into 5 matching classes of size 2. -/
def table3ClassB : Fin 10 → Fin 5
  | 6 | 7 => 0
  | 1 | 9 => 1
  | 3 | 5 => 2
  | 0 | 8 => 3
  | 2 | 4 => 4

/-- The 8 vectors in $\mathcal{C}$ of Table 3 ($\nu^3_1, \dots, \nu^3_8$, length 17, weight 6). -/
def table3VecC : Fin 8 → Fin 17 → Fin 2
  | 0 => ![0,0,1,1,0,0,1,0,1,0,1,0,1,0,0,0,0]
  | 1 => ![0,0,1,1,0,0,0,1,0,1,1,0,1,0,0,0,0]
  | 2 => ![0,0,1,1,0,0,0,1,1,0,1,0,0,1,0,0,0]
  | 3 => ![0,0,1,1,0,0,0,1,1,0,0,1,1,0,0,0,0]
  | 4 => ![0,0,1,1,0,0,1,0,0,1,1,0,0,1,0,0,0]
  | 5 => ![0,0,1,1,0,0,1,0,1,0,0,1,0,1,0,0,0]
  | 6 => ![0,0,1,1,0,0,1,0,0,1,0,1,1,0,0,0,0]
  | 7 => ![0,0,1,1,0,0,0,1,0,1,0,1,0,1,0,0,0]

/-- FDRMC dimension exponents listed in Table 3 for `table3VecB`. -/
def table3DimB : Fin 10 → ℕ
  | 0 => 21 | 1 => 17 | 2 => 13 | 3 => 9 | 4 => 14
  | 5 => 10 | 6 => 6 | 7 => 6 | 8 => 4 | 9 => 0

/-- FDRMC dimension exponents listed in Table 3 for `table3VecC`. -/
def table3DimC : Fin 8 → ℕ
  | 0 => 15 | 1 => 14 | 2 => 14 | 3 => 14
  | 4 => 13 | 5 => 13 | 6 => 13 | 7 => 12

private def table3ColsB : Fin 10 → Fin 11 → ℕ
  | 0 => ![2,2,2,2,6,6,6,6,6,6,6] | 1 => ![2,2,2,2,4,4,6,6,6,6,6]
  | 2 => ![2,2,2,2,4,4,4,4,6,6,6] | 3 => ![2,2,2,2,4,4,4,4,4,4,6]
  | 4 => ![2,2,2,2,2,2,6,6,6,6,6] | 5 => ![2,2,2,2,2,2,4,4,6,6,6]
  | 6 => ![2,2,2,2,2,2,4,4,4,4,6] | 7 => ![2,2,2,2,2,2,2,2,6,6,6]
  | 8 => ![2,2,2,2,2,2,2,2,4,4,6] | 9 => ![2,2,2,2,2,2,2,2,2,2,6]

private def table3ColsC : Fin 8 → Fin 11 → ℕ
  | 0 => ![0,0,2,2,3,4,5,6,6,6,6] | 1 => ![0,0,2,2,2,3,5,6,6,6,6]
  | 2 => ![0,0,2,2,2,4,5,5,6,6,6] | 3 => ![0,0,2,2,2,4,4,6,6,6,6]
  | 4 => ![0,0,2,2,3,3,5,5,6,6,6] | 5 => ![0,0,2,2,3,4,4,5,6,6,6]
  | 6 => ![0,0,2,2,3,3,4,6,6,6,6] | 7 => ![0,0,2,2,2,3,4,5,6,6,6]

private lemma binWeight_table3VecA : binWeight table3VecA = 6 := by decide
private lemma binWeight_table3VecB (i : Fin 10) : binWeight (table3VecB i) = 6 := by
  fin_cases i <;> decide
private lemma binWeight_table3VecC (m : Fin 8) : binWeight (table3VecC m) = 6 := by
  fin_cases m <;> decide

private lemma table3_hd_props :
    (∀ i : Fin 10, 8 ≤ hammingDist table3VecA (table3VecB i)) ∧
    (∀ m : Fin 8, 8 ≤ hammingDist table3VecA (table3VecC m)) ∧
    (∀ (i : Fin 10) (m : Fin 8), 8 ≤ hammingDist (table3VecB i) (table3VecC m)) ∧
    (∀ i j : Fin 10, i ≠ j →
      if table3ClassB i = table3ClassB j then hammingDist (table3VecB i) (table3VecB j) = 8
      else 4 ≤ hammingDist (table3VecB i) (table3VecB j)) ∧
    (∀ m₁ m₂ : Fin 8, m₁ ≠ m₂ → 4 ≤ hammingDist (table3VecC m₁) (table3VecC m₂)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro m; fin_cases m <;> decide
  · intro i m; fin_cases i <;> fin_cases m <;> decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide
  · intro m₁ m₂ hm; fin_cases m₁ <;> fin_cases m₂ <;> revert hm <;> decide

/-! ### 2. Column Heights, Pivots, and Quasi-Pending Compatibility for Table 3 -/

private lemma colHeight_ferrersDiagramOfVec_17_elem {v : Fin 17 → Fin 2}
    (c : Fin (17 - binWeight v)) (h : ℕ) (hlt : c.val + h < 17) (hv0 : v ⟨c.val + h, hlt⟩ = 0)
    (hpiv : ((Finset.univ.filter fun j : Fin 17 ↦ v j = 1).filter (· < ⟨c.val + h, hlt⟩)).card =
      h) :
    (ferrersDiagramOfVec v).colHeight c = h := by
  refine (nonPivotOrderEmb_and_colHeight_eq c h hlt hv0 ?_).2
  simpa [pivotFinset_def] using hpiv

private lemma pivotOrderEmb_17_elem {v : Fin 17 → Fin 2} (r : Fin (binWeight v)) (x : Fin 17)
    (hv1 : v x = 1) (hpiv : ((Finset.univ.filter fun j : Fin 17 ↦ v j = 1).filter (· < x)).card =
      r.val) :
    pivotOrderEmb v r = x := by
  refine pivotOrderEmb_eq_of_card_filter_lt r x hv1 ?_
  simpa [pivotFinset_def] using hpiv

private lemma nonPivotOrderEmb_17_elem {v : Fin 17 → Fin 2} (c : Fin (17 - binWeight v))
    (h : ℕ) (hlt : c.val + h < 17) (hv0 : v ⟨c.val + h, hlt⟩ = 0)
    (hpiv : ((Finset.univ.filter fun j : Fin 17 ↦ v j = 1).filter (· < ⟨c.val + h, hlt⟩)).card =
      h) :
    nonPivotOrderEmb v c = ⟨c.val + h, hlt⟩ := by
  refine (nonPivotOrderEmb_and_colHeight_eq c h hlt hv0 ?_).1
  simpa [pivotFinset_def] using hpiv

private lemma colHeight_ferrersDiagramOfVec_table3VecB (i : Fin 10) (c : Fin 11) :
    (ferrersDiagramOfVec (table3VecB i)).colHeight
      (Fin.cast (by rw [binWeight_table3VecB i]) c) = table3ColsB i c := by
  fin_cases i <;> fin_cases c <;>
    exact colHeight_ferrersDiagramOfVec_17_elem _ _ (by decide) (by decide) (by decide)

private lemma colHeight_ferrersDiagramOfVec_table3VecC (m : Fin 8) (c : Fin 11) :
    (ferrersDiagramOfVec (table3VecC m)).colHeight
      (Fin.cast (by rw [binWeight_table3VecC m]) c) = table3ColsC m c := by
  fin_cases m <;> fin_cases c <;>
    exact colHeight_ferrersDiagramOfVec_17_elem _ _ (by decide) (by decide) (by decide)

private lemma table3VecB_qp_pivots (i : Fin 10) :
    (∀ r : Fin 2, pivotOrderEmb (table3VecB i)
      ⟨r.val, by rw [binWeight_table3VecB]; omega⟩ = ⟨r.val, by omega⟩) ∧
    (∀ c : Fin 4, nonPivotOrderEmb (table3VecB i)
      ⟨c.val, by rw [binWeight_table3VecB]; omega⟩ = ⟨c.val + 2, by omega⟩) ∧
    (∀ c : Fin 4, (ferrersDiagramOfVec (table3VecB i)).colHeight
      ⟨c.val, by rw [binWeight_table3VecB]; omega⟩ ≤ 2) ∧
    (∀ c : Fin 4, 2 ≤ (ferrersDiagramOfVec (table3VecB i)).colHeight
      ⟨c.val, by rw [binWeight_table3VecB]; omega⟩) := by
  have hlt (r : Fin 2) : r.val < binWeight (table3VecB i) := by rw [binWeight_table3VecB]; omega
  have hclt (c : Fin 4) : c.val < 17 - binWeight (table3VecB i) := by
    rw [binWeight_table3VecB]; omega
  refine ⟨fun r ↦ ?_, fun c ↦ ?_, fun c ↦ ?_, fun c ↦ ?_⟩
  · fin_cases i <;> fin_cases r <;>
      exact pivotOrderEmb_17_elem _ _ (by decide) (by decide)
  · fin_cases i <;> fin_cases c <;>
      exact nonPivotOrderEmb_17_elem _ 2 (by decide) (by decide) (by decide)
  · have := colHeight_ferrersDiagramOfVec_table3VecB i ⟨c.val, by omega⟩
    fin_cases i <;> fin_cases c <;>
      exact le_of_eq (this.trans (by decide))
  · have := colHeight_ferrersDiagramOfVec_table3VecB i ⟨c.val, by omega⟩
    fin_cases i <;> fin_cases c <;>
      exact le_of_eq (this.trans (by decide)).symm

private lemma table3VecC_qp_pivots (m : Fin 8) :
    (∀ r : Fin 2, pivotOrderEmb (table3VecC m)
      ⟨r.val, by rw [binWeight_table3VecC]; omega⟩ = ⟨r.val + 2, by omega⟩) ∧
    (∀ c : Fin 2, nonPivotOrderEmb (table3VecC m)
      ⟨c.val + 2, by rw [binWeight_table3VecC]; omega⟩ = ⟨c.val + 4, by omega⟩) ∧
    (∀ c : Fin 2, (ferrersDiagramOfVec (table3VecC m)).colHeight
      ⟨c.val + 2, by rw [binWeight_table3VecC]; omega⟩ ≤ 2) ∧
    (∀ c : Fin 2, 2 ≤ (ferrersDiagramOfVec (table3VecC m)).colHeight
      ⟨c.val + 2, by rw [binWeight_table3VecC]; omega⟩) := by
  refine ⟨fun r ↦ ?_, fun c ↦ ?_, fun c ↦ ?_, fun c ↦ ?_⟩
  · fin_cases m <;> fin_cases r <;>
      exact pivotOrderEmb_17_elem _ _ (by decide) (by decide)
  · fin_cases m <;> fin_cases c <;>
      exact nonPivotOrderEmb_17_elem _ 2 (by decide) (by decide) (by decide)
  · have := colHeight_ferrersDiagramOfVec_table3VecC m ⟨c.val + 2, by omega⟩
    fin_cases m <;> fin_cases c <;>
      exact le_of_eq (this.trans (by decide))
  · have := colHeight_ferrersDiagramOfVec_table3VecC m ⟨c.val + 2, by omega⟩
    fin_cases m <;> fin_cases c <;>
      exact le_of_eq (this.trans (by decide)).symm

/-! ### 3. Existence of Optimal / Constructed FDRMCs for Table 3 -/

private def diagT3B (i : Fin 10) : RectFerrersDiagram 6 7 where
  colHeight c := table3ColsB i ⟨4 + c.val, by omega⟩
  colHeight_le c := by fin_cases i <;> fin_cases c <;> decide
  colHeight_mono a b h := by fin_cases i <;> fin_cases a <;> fin_cases b <;> revert h <;> decide

private def diagT3C (m : Fin 8) : RectFerrersDiagram 6 7 where
  colHeight c := table3ColsC m ⟨4 + c.val, by omega⟩
  colHeight_le c := by fin_cases m <;> fin_cases c <;> decide
  colHeight_mono a b h := by fin_cases m <;> fin_cases a <;> fin_cases b <;> revert h <;> decide

private lemma dropLeftCols_table3VecB_eq (i : Fin 10) :
    ((ferrersDiagramOfVec (table3VecB i)).castDim (binWeight_table3VecB i)
      (by rw [binWeight_table3VecB i])).dropLeftCols 4 = diagT3B i := by
  ext j
  rw [RectFerrersDiagram.colHeight_dropLeftCols, RectFerrersDiagram.colHeight_castDim]
  exact colHeight_ferrersDiagramOfVec_table3VecB i ⟨4 + j.val, by have := j.isLt; omega⟩

private lemma dropLeftCols_table3VecC_eq (m : Fin 8) :
    ((ferrersDiagramOfVec (table3VecC m)).castDim (binWeight_table3VecC m)
      (by rw [binWeight_table3VecC m])).dropLeftCols 4 = diagT3C m := by
  ext j
  rw [RectFerrersDiagram.colHeight_dropLeftCols, RectFerrersDiagram.colHeight_castDim]
  exact colHeight_ferrersDiagramOfVec_table3VecC m ⟨4 + j.val, by have := j.isLt; omega⟩

private lemma exists_isFDRMC_diagT3B_direct (F : Type*) [Field F] [Finite F]
    {i : Fin 10} (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin 7) F), IsFDRMC F (diagT3B i) (table3DimB i) 4 C := by
  rw [← exists_isFDRMC_transpose_iff (diagT3B i) (table3DimB i) 4]
  obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F (diagT3B i).transpose (by decide)
    (δ := 4) (by decide) (by decide) (fun j hj ↦ by
      rcases hi with rfl | rfl | rfl | rfl <;> fin_cases j <;> revert hj <;> decide)
  have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.val < 6 - (4 - 1)),
      (diagT3B i).transpose.colHeight j) = table3DimB i := by
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  rw [hsum] at hC
  exact ⟨C, hC⟩

private lemma exists_isFDRMC_diagT3B_drop (F : Type*) [Field F] [Finite F]
    (i : Fin 10) (d : ℕ) (hd : d ≤ 7)
    (hcol : ∀ j : Fin (7 - d), (7 - d) - (4 - 1) ≤ j.val →
      (7 - d) ≤ ((diagT3B i).dropLeftCols d).colHeight j)
    (hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin (7 - d) ↦ j.val < (7 - d) - (4 - 1)),
      ((diagT3B i).dropLeftCols d).colHeight j) = table3DimB i)
    (hm : 7 - d ≤ 6) (hδ : 4 ≤ 7 - d) :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin 7) F), IsFDRMC F (diagT3B i) (table3DimB i) 4 C := by
  refine dropLeftCols_isFDRMC_app (diagT3B i) d hd ?_
  obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F ((diagT3B i).dropLeftCols d)
    hm (δ := 4) (by decide) hδ hcol
  rw [hsum] at hC
  exact ⟨C, hC⟩

private lemma exists_isFDRMC_diagT3B_8 (F : Type*) [Field F] [Finite F] :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin 7) F), IsFDRMC F (diagT3B 8) 4 4 C := by
  let D1t : RectFerrersDiagram 4 2 := (RectFerrersDiagram.full 2 4).transpose
  let D2 : RectFerrersDiagram 4 3 :=
    ⟨![2, 2, 4], fun j ↦ by fin_cases j <;> decide,
      fun a b h ↦ by fin_cases a <;> fin_cases b <;> revert h <;> decide⟩
  have h1t : ∃ C₁ : Submodule F (Matrix (Fin 4) (Fin 2) F), IsFDRMC F D1t 4 2 C₁ := by
    obtain ⟨C₁, _, hC₁⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D1t
      (by decide) (δ := 2) (by decide) (by decide) (fun j _ ↦ by
        have : j = 1 := Fin.ext (by have := j.isLt; omega)
        rw [this]; decide)
    have hs : (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j.val < 2 - (2 - 1)),
        D1t.colHeight j) = 4 := by decide
    rw [hs] at hC₁
    exact ⟨C₁, hC₁⟩
  have h1 : ∃ C₁ : Submodule F (Matrix (Fin 2) (Fin 4) F),
      IsFDRMC F (RectFerrersDiagram.full 2 4) 4 2 C₁ :=
    (exists_isFDRMC_transpose_iff (RectFerrersDiagram.full 2 4) 4 2).mp h1t
  have h2 : ∃ C₂ : Submodule F (Matrix (Fin 4) (Fin 3) F), IsFDRMC F D2 4 2 C₂ := by
    obtain ⟨C₂, _, hC₂⟩ := exists_isOptimalFDRMC_of_colHeight_ge F D2 (by decide) (δ := 2)
      (by decide) (by decide) (fun j hj ↦ by
        have : j = 2 := Fin.ext (by have := j.isLt; omega)
        rw [this]; decide)
    have hs : (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j.val < 3 - (2 - 1)),
        D2.colHeight j) = 4 := by decide
    rw [hs] at hC₂
    exact ⟨C₂, hC₂⟩
  obtain ⟨C, hC⟩ := exists_isFDRMC_combineDiagram (RectFerrersDiagram.full 2 4) D2 2 3 le_rfl le_rfl
    h1 h2
  have hDeq : combineDiagram (RectFerrersDiagram.full 2 4) D2 2 3 le_rfl le_rfl = diagT3B 8 := by
    ext j; fin_cases j <;> rfl
  exact ⟨C, hDeq ▸ hC⟩

private lemma exists_isFDRMC_table3VecB (F : Type*) [Field F] [Finite F] (i : Fin 10) :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin (17 - 6 - 4)) F),
      IsFDRMC F (((ferrersDiagramOfVec (table3VecB i)).castDim (binWeight_table3VecB i)
        (by rw [binWeight_table3VecB i])).dropLeftCols 4) (table3DimB i) 4 C := by
  rw [dropLeftCols_table3VecB_eq]
  fin_cases i
  · exact exists_isFDRMC_diagT3B_direct F (Or.inl rfl)
  · exact exists_isFDRMC_diagT3B_direct F (Or.inr (Or.inl rfl))
  · exact exists_isFDRMC_diagT3B_direct F (Or.inr (Or.inr (Or.inl rfl)))
  · exact exists_isFDRMC_diagT3B_direct F (Or.inr (Or.inr (Or.inr rfl)))
  · exact exists_isFDRMC_diagT3B_drop F 4 1 (by decide)
      (fun j hj ↦ by fin_cases j <;> revert hj <;> decide)
      (by decide) (by decide) (by decide)
  · exact exists_isFDRMC_diagT3B_drop F 5 1 (by decide)
      (fun j hj ↦ by fin_cases j <;> revert hj <;> decide)
      (by decide) (by decide) (by decide)
  · change ∃ C, IsFDRMC F (diagT3B 6) (table3DimB 6) 4 C
    have hD : diagT3B 6 = diag2244446 := by ext j; fin_cases j <;> rfl
    rw [hD]; exact exists_isFDRMC_2244446_six F
  · exact exists_isFDRMC_diagT3B_drop F 7 1 (by decide)
      (fun j hj ↦ by fin_cases j <;> revert hj <;> decide)
      (by decide) (by decide) (by decide)
  · change ∃ C, IsFDRMC F (diagT3B 8) (table3DimB 8) 4 C
    exact exists_isFDRMC_diagT3B_8 F
  · exact exists_isFDRMC_zero _

private lemma exists_isFDRMC_table3VecC (F : Type*) [Field F] [Finite F] (m : Fin 8) :
    ∃ C : Submodule F (Matrix (Fin 6) (Fin (17 - 6 - 4)) F),
      IsFDRMC F (((ferrersDiagramOfVec (table3VecC m)).castDim (binWeight_table3VecC m)
        (by rw [binWeight_table3VecC m])).dropLeftCols 4) (table3DimC m) 4 C := by
  rw [dropLeftCols_table3VecC_eq, ← exists_isFDRMC_transpose_iff (diagT3C m) (table3DimC m) 4]
  obtain ⟨C, _, hC⟩ := exists_isOptimalFDRMC_of_colHeight_ge F (diagT3C m).transpose (by decide)
    (δ := 4) (by decide) (by decide) (fun j hj ↦ by
      fin_cases m <;> fin_cases j <;> revert hj <;> decide)
  have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ j.val < 6 - (4 - 1)),
      (diagT3C m).transpose.colHeight j) = table3DimC m := by
    fin_cases m <;> decide
  rw [hsum] at hC
  exact ⟨C, hC⟩

/-! ### 4. Corollary 3.5 -/

private lemma rank_eq_of_shift_cols_17 {F : Type*} [Field F] {r₁ c₁ c₂ : ℕ} (k : ℕ)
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

private lemma subspaceDist_quasiPending_17 {F : Type*} [Field F]
    {u v : Fin 17 → Fin 2} (hu : binWeight u = 6) (hv : binWeight v = 6)
    (d r₁ c₁ : ℕ) (hm : r₁ ≤ 6) (hd : d ≤ 11) (hc₁ : c₁ ≤ d)
    (hpiv : ∀ r : Fin r₁, pivotOrderEmb u ⟨r.val, by rw [hu]; omega⟩ =
      pivotOrderEmb v ⟨r.val, by rw [hv]; omega⟩)
    (hnon : ∀ c : Fin d, nonPivotOrderEmb u ⟨c.val, by rw [hu]; omega⟩ =
      nonPivotOrderEmb v ⟨c.val, by rw [hv]; omega⟩)
    (hcol_u : ∀ c : Fin d, (ferrersDiagramOfVec u).colHeight
      ⟨c.val, by rw [hu]; omega⟩ ≤ r₁)
    (hcol_v : ∀ c : Fin d, (ferrersDiagramOfVec v).colHeight
      ⟨c.val, by rw [hv]; omega⟩ ≤ r₁)
    {Qu Qv : Matrix (Fin r₁) (Fin c₁) F}
    {Ru : Matrix (Fin 6) (Fin (17 - 6 - d)) F}
    {Rv : Matrix (Fin 6) (Fin (17 - 6 - d)) F}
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
  have hd_u : d ≤ 17 - binWeight u := by rw [hu]; exact hd
  have hd_v : d ≤ 17 - binWeight v := by rw [hv]; exact hd
  have hqp := hammingDist_add_two_mul_rank_quasiPendingSubmatrix_le_subspaceDist hRu hRv
    hm_u hm_v hd_u hd_v
    (fun i ↦ hpiv i) (fun c ↦ hnon c) (fun c ↦ hcol_u c) (fun c ↦ hcol_v c)
  have hrank_eq : (quasiPendingSubmatrix r₁ d
      ((insertQuasiPending d r₁ c₁ Qu Ru).submatrix
        (Fin.cast hu) (Fin.cast (show 17 - binWeight u = 17 - 6 by rw [hu]))) -
      quasiPendingSubmatrix r₁ d
      ((insertQuasiPending d r₁ c₁ Qv Rv).submatrix
        (Fin.cast hv) (Fin.cast (show 17 - binWeight v = 17 - 6 by rw [hv])))).rank =
      (Qu - Qv).rank := by
    refine rank_eq_of_shift_cols_17 (d - c₁) (by omega) _ (Qu - Qv)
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

private lemma table3VecC_align (m : Fin 8) :
    (∀ c : Fin 4, nonPivotOrderEmb (table3VecC m)
      ⟨c.val, by rw [binWeight_table3VecC]; omega⟩ =
        ⟨(![0, 1, 4, 5] : Fin 4 → ℕ) c, by fin_cases c <;> decide⟩) ∧
    (∀ c : Fin 4, (ferrersDiagramOfVec (table3VecC m)).colHeight
      ⟨c.val, by rw [binWeight_table3VecC]; omega⟩ ≤ 2) := by
  refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
  · fin_cases m <;> fin_cases c
    all_goals
      first
      | exact nonPivotOrderEmb_17_elem _ 0 (by decide) (by decide) (by decide)
      | exact nonPivotOrderEmb_17_elem _ 2 (by decide) (by decide) (by decide)
  · have h0 := colHeight_ferrersDiagramOfVec_table3VecC m ⟨c.val, by omega⟩
    fin_cases m <;> fin_cases c <;> exact le_trans (le_of_eq h0) (by decide)

private lemma table3_B_qp_full (i : Fin 10) :
    (∀ c : Fin 4, (ferrersDiagramOfVec (table3VecB i)).colHeight
      ⟨c.val, by rw [binWeight_table3VecB]; omega⟩ ≤ 2) ∧
    (∀ c : Fin 4, 2 ≤ (ferrersDiagramOfVec (table3VecB i)).colHeight
      ⟨c.val, by rw [binWeight_table3VecB]; omega⟩) :=
  ⟨(table3VecB_qp_pivots i).2.2.1, (table3VecB_qp_pivots i).2.2.2⟩

private lemma ncard_biUnion_pairwise {α : Type*} {ι : Type*} (S : Finset ι) (f : ι → Set α)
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

/-- **Corollary 3.5 (`\label{coro1786}`, lines 873–976)**: lower bound on $\overline{A}_q(17, 8, 6)$
for every finite field $F$, obtained via the 19 identifying vectors of Table 3. -/
theorem maxLMRDCodeCard_17_8_6_ge (F : Type*) [Field F] [Finite F] :
    let _ : Fintype F := Fintype.ofFinite F
    (if 3 ≤ Fintype.card F then
      Fintype.card F ^ 33 + Fintype.card F ^ 21 + Fintype.card F ^ 17 + Fintype.card F ^ 15 +
        4 * Fintype.card F ^ 14 + 4 * Fintype.card F ^ 13 + Fintype.card F ^ 12 +
        Fintype.card F ^ 10 + Fintype.card F ^ 9 + 2 * Fintype.card F ^ 6 +
        Fintype.card F ^ 4 + 1
    else
      Fintype.card F ^ 33 + Fintype.card F ^ 21 + Fintype.card F ^ 17 + Fintype.card F ^ 15 +
        4 * Fintype.card F ^ 14 + Fintype.card F ^ 13 + Fintype.card F ^ 10 +
        Fintype.card F ^ 9 + 2 * Fintype.card F ^ 6 + Fintype.card F ^ 4 + 1) ≤
      maxLMRDCodeCard F 17 8 6 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card.nat_succ_le
  obtain ⟨D_A, hD_A⟩ := exists_isLinearMRDCode F 6 (17 - 6) 4 (by decide) (by decide)
  have hcardA : (liftedCode (D_A : Set (Matrix (Fin 6) (Fin (17 - 6)) F))).ncard =
      Fintype.card F ^ 33 := by
    have hL := liftedCode_of_isLinearMRDCode (F := F) (n := 17) (k := 6) (δ := 4)
      (by decide) (by decide) hD_A
    simpa using hL.2.2
  have hvecA : ∀ U ∈ liftedCode (D_A : Set (Matrix (Fin 6) (Fin (17 - 6)) F)),
      identifyingVec U = table3VecA := by
    rintro _ ⟨A, _, rfl⟩
    have hrref : IsRREF (liftMatrix (n := 17) A) (Fin.castLEOrderEmb (by decide : 6 ≤ 17)) :=
      ⟨fun i ↦ by rw [liftMatrix_apply]; simp [i.isLt],
       fun i j hj ↦ by
         have hlt : j.val < 6 := lt_trans hj i.isLt
         have hne : i.val ≠ j.val := ne_of_gt hj
         rw [liftMatrix_apply]; simp [hlt, hne],
       fun r i hne ↦ by rw [liftMatrix_apply]; simp [i.isLt, Fin.val_ne_of_ne hne]⟩
    apply binVec_ext_of_pivotFinset; rw [liftSubspace_def, hrref.pivotFinset_identifyingVec_eq]
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.castLEOrderEmb_apply,
      Fin.castLE, mem_pivotFinset_iff, table3VecA]
    refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> decide, fun hj ↦ ?_⟩
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    all_goals exact absurd hj (by decide)
  obtain ⟨M_code, hM_code⟩ := exists_isLinearMRDCode F 2 4 2 (by decide) (by decide)
  have hM_card : (M_code : Set (Matrix (Fin 2) (Fin 4) F)).ncard = Fintype.card F ^ 4 := by
    have hr := hM_code.isRankMetricCode.1
    rw [mrdBound_of_le (by decide) (by decide)] at hr; exact hr
  have h5_M : 5 ≤ Fintype.card (M_code : Set (Matrix (Fin 2) (Fin 4) F)) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hM_card
    calc 5 ≤ 2 ^ 4 := by decide
      _ ≤ Fintype.card F ^ 4 := Nat.pow_le_pow_left hq2 4
      _ = _ := hM_card.symm
  let ι_M : Fin 5 ↪ (M_code : Set (Matrix (Fin 2) (Fin 4) F)) :=
    (Fin.castLEEmb h5_M).trans (Fintype.equivFin _).symm.toEmbedding
  let M : Fin 5 → Matrix (Fin 2) (Fin 4) F := fun c ↦ (ι_M c).1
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
  choose D_B hD_B using exists_isFDRMC_table3VecB F
  choose D_C hD_C using exists_isFDRMC_table3VecC F
  have hD_B_mem : ∀ (i : Fin 10) (R : Matrix (Fin 6) (Fin 7) F), R ∈ D_B i →
      ((insertQuasiPending 4 2 4 (M (table3ClassB i)) R).submatrix
        (Fin.cast (binWeight_table3VecB i)) (Fin.cast (by rw [binWeight_table3VecB i]))) ∈
        (ferrersDiagramOfVec (table3VecB i)).matrixSpace F := by
    intro i R hR
    refine insertQuasiPending_mem_matrixSpace (table3VecB i) (binWeight_table3VecB i) 4 2 4
      (fun j _ hj ↦ (table3_B_qp_full i).2 ⟨j.val, hj⟩) (M (table3ClassB i)) ?_
    exact (isFDRMC_iff.mp (hD_B i)).1 hR
  have hD_C_mem : ∀ (m : Fin 8) (R : Matrix (Fin 6) (Fin 7) F), R ∈ D_C m →
      ((insertQuasiPending 4 2 2 (N m) R).submatrix
        (Fin.cast (binWeight_table3VecC m)) (Fin.cast (by rw [binWeight_table3VecC m]))) ∈
        (ferrersDiagramOfVec (table3VecC m)).matrixSpace F := by
    intro m R hR
    refine insertQuasiPending_mem_matrixSpace (table3VecC m) (binWeight_table3VecC m) 4 2 2
      (fun j hj1 hj2 ↦ by
        have hv : j.val = 2 ∨ j.val = 3 := by omega
        rcases hv with h | h
        · have hj_eq : j = ⟨0 + 2, by rw [binWeight_table3VecC]; omega⟩ := Fin.ext h
          rw [hj_eq]; exact (table3VecC_qp_pivots m).2.2.2 ⟨0, by decide⟩
        · have hj_eq : j = ⟨1 + 2, by rw [binWeight_table3VecC]; omega⟩ := Fin.ext h
          rw [hj_eq]; exact (table3VecC_qp_pivots m).2.2.2 ⟨1, by decide⟩)
      (N m) ((isFDRMC_iff.mp (hD_C m)).1 hR)
  let codeA17 := liftedCode (D_A : Set (Matrix (Fin 6) (Fin (17 - 6)) F))
  let compB : Fin 10 → Set (Submodule F (Fin 17 → F)) := fun i ↦
    componentOfVec (table3VecB i) (binWeight_table3VecB i) 4 2 4 (M (table3ClassB i)) (D_B i)
  let compC : Fin 8 → Set (Submodule F (Fin 17 → F)) := fun m ↦
    componentOfVec (table3VecC m) (binWeight_table3VecC m) 4 2 2 (N m) (D_C m)
  let codeB17 : Set (Submodule F (Fin 17 → F)) := ⋃ i : Fin 10, compB i
  let codeC17 : Set (Submodule F (Fin 17 → F)) := ⋃ m ∈ C_idx, compC m
  let D17 : Set (Submodule F (Fin 17 → F)) := codeA17 ∪ codeB17 ∪ codeC17
  have hmem_compB : ∀ {i : Fin 10} {U : Submodule F (Fin 17 → F)}, U ∈ compB i →
      ∃ R ∈ D_B i, echelonLift (table3VecB i)
        ((insertQuasiPending 4 2 4 (M (table3ClassB i)) R).submatrix
          (Fin.cast (binWeight_table3VecB i)) (Fin.cast (by rw [binWeight_table3VecB i]))) = U :=
    fun hU ↦ mem_componentOfVec_iff.mp hU
  have hmem_compC : ∀ {m : Fin 8} {U : Submodule F (Fin 17 → F)}, U ∈ compC m →
      ∃ R ∈ D_C m, echelonLift (table3VecC m)
        ((insertQuasiPending 4 2 2 (N m) R).submatrix
          (Fin.cast (binWeight_table3VecC m)) (Fin.cast (by rw [binWeight_table3VecC m]))) = U :=
    fun hU ↦ mem_componentOfVec_iff.mp hU
  have hidB : ∀ (i : Fin 10) (U : Submodule F (Fin 17 → F)), U ∈ compB i →
      identifyingVec U = table3VecB i := fun i _ hU ↦ by
    rcases hmem_compB hU with ⟨R, hR, rfl⟩
    exact identifyingVec_echelonLift _ (hD_B_mem i R hR)
  have hidC : ∀ (m : Fin 8) (U : Submodule F (Fin 17 → F)), U ∈ compC m →
      identifyingVec U = table3VecC m := fun m _ hU ↦ by
    rcases hmem_compC hU with ⟨R, hR, rfl⟩
    exact identifyingVec_echelonLift _ (hD_C_mem m R hR)
  have hdim : SubspaceCode.IsConstantDimCode 6 D17 := by
    rintro U ((hA | hB) | hC)
    · exact isConstantDimCode_liftedCode (by decide : 6 ≤ 17) _ U hA
    · rcases Set.mem_iUnion.mp hB with ⟨i, hUi⟩
      rcases hmem_compB hUi with ⟨R, _, rfl⟩
      rw [finrank_echelonLift, binWeight_table3VecB]
    · rcases Set.mem_iUnion₂.mp hC with ⟨m, _, hUm⟩
      rcases hmem_compC hUm with ⟨R, _, rfl⟩
      rw [finrank_echelonLift, binWeight_table3VecC]
  have hdist : SubspaceCode.IsMinDistCode 8 D17 := by
    rintro U ((hUA | hUB) | hUC) V ((hVA | hVB) | hVC) hne
    · rw [show (8 : ℕ) = 2 * 4 by decide]
      exact isMinDistCode_liftedCode (by decide : 6 ≤ 17) (fun A hA B hB hneAB ↦
        (isLinearMRDCode_iff.mp hD_A).2 (A - B) (D_A.sub_mem hA hB) (sub_ne_zero.mpr hneAB))
        U hUA V hVA hne
    · rcases Set.mem_iUnion.mp hVB with ⟨j, hVj⟩
      have h8 := table3_hd_props.1 j
      rw [← hvecA U hUA, ← hidB j V hVj] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion₂.mp hVC with ⟨m, _, hVm⟩
      have h8 := table3_hd_props.2.1 m
      rw [← hvecA U hUA, ← hidC m V hVm] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion.mp hUB with ⟨i, hUi⟩
      have h8 := table3_hd_props.1 i
      rw [← hvecA V hVA, ← hidB i U hUi, hammingDist_comm] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion.mp hUB with ⟨i, hUi⟩
      rcases Set.mem_iUnion.mp hVB with ⟨j, hVj⟩
      rcases hmem_compB hUi with ⟨R₁, hR₁, rfl⟩
      rcases hmem_compB hVj with ⟨R₂, hR₂, rfl⟩
      by_cases hij : i = j
      · subst hij
        rw [subspaceDist_echelonLift_eq_two_mul_rankDist, rankDist_def]
        have hsub : ((insertQuasiPending 4 2 4 (M (table3ClassB i)) R₁).submatrix
              (Fin.cast (binWeight_table3VecB i)) (Fin.cast (by rw [binWeight_table3VecB i])) -
            (insertQuasiPending 4 2 4 (M (table3ClassB i)) R₂).submatrix
              (Fin.cast (binWeight_table3VecB i)) (Fin.cast (by rw [binWeight_table3VecB i]))) =
            (insertQuasiPending 4 2 4 (M (table3ClassB i)) R₁ -
              insertQuasiPending 4 2 4 (M (table3ClassB i)) R₂).submatrix
              (Fin.castOrderIso (binWeight_table3VecB i)).toEquiv
              (Fin.castOrderIso (show 17 - binWeight (table3VecB i) = 17 - 6 by
                rw [binWeight_table3VecB i])).toEquiv := by
          ext r c; rfl
        rw [hsub, Matrix.rank_submatrix,
          rank_sub_insertQuasiPending_eq_rank_sub_res (by decide)]
        have hneR : R₁ ≠ R₂ := fun h ↦ hne (by rw [h])
        have hrk := (isFDRMC_iff.mp (hD_B i)).2.2 (R₁ - R₂) ((D_B i).sub_mem hR₁ hR₂)
          (sub_ne_zero.mpr hneR)
        omega
      · refine subspaceDist_quasiPending_17 (binWeight_table3VecB i) (binWeight_table3VecB j)
          4 2 4 (by decide) (by decide) le_rfl
          (fun r ↦ (table3VecB_qp_pivots i).1 r |>.trans ((table3VecB_qp_pivots j).1 r).symm)
          (fun c ↦ (table3VecB_qp_pivots i).2.1 c |>.trans ((table3VecB_qp_pivots j).2.1 c).symm)
          (fun c ↦ (table3_B_qp_full i).1 c) (fun c ↦ (table3_B_qp_full j).1 c)
          (hD_B_mem i R₁ hR₁) (hD_B_mem j R₂ hR₂) ?_
        have hhd := table3_hd_props.2.2.2.1 i j hij
        by_cases hc : table3ClassB i = table3ClassB j
        · simp only [hc, ↓reduceIte] at hhd; omega
        · simp only [hc, ↓reduceIte] at hhd
          have hrk := hM_dist (table3ClassB i) (table3ClassB j) hc
          omega
    · rcases Set.mem_iUnion.mp hUB with ⟨i, hUi⟩
      rcases Set.mem_iUnion₂.mp hVC with ⟨m, _, hVm⟩
      have h8 := table3_hd_props.2.2.1 i m
      rw [← hidB i U hUi, ← hidC m V hVm] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion₂.mp hUC with ⟨m, _, hUm⟩
      have h8 := table3_hd_props.2.1 m
      rw [← hvecA V hVA, ← hidC m U hUm, hammingDist_comm] at h8
      exact h8.trans (hammingDist_identifyingVec_le_subspaceDist U V)
    · rcases Set.mem_iUnion₂.mp hUC with ⟨m, _, hUm⟩
      rcases Set.mem_iUnion.mp hVB with ⟨j, hVj⟩
      have h8 := table3_hd_props.2.2.1 j m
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
              (Fin.cast (binWeight_table3VecC m₁)) (Fin.cast (by rw [binWeight_table3VecC m₁])) -
            (insertQuasiPending 4 2 2 (N m₁) R₂).submatrix
              (Fin.cast (binWeight_table3VecC m₁)) (Fin.cast (by rw [binWeight_table3VecC m₁]))) =
            (insertQuasiPending 4 2 2 (N m₁) R₁ -
              insertQuasiPending 4 2 2 (N m₁) R₂).submatrix
              (Fin.castOrderIso (binWeight_table3VecC m₁)).toEquiv
              (Fin.castOrderIso (show 17 - binWeight (table3VecC m₁) = 17 - 6 by
                rw [binWeight_table3VecC m₁])).toEquiv := by
          ext r c; rfl
        rw [hsub, Matrix.rank_submatrix,
          rank_sub_insertQuasiPending_eq_rank_sub_res (by decide)]
        have hneR : R₁ ≠ R₂ := fun h ↦ hne (by rw [h])
        have hrk := (isFDRMC_iff.mp (hD_C m₁)).2.2 (R₁ - R₂) ((D_C m₁).sub_mem hR₁ hR₂)
          (sub_ne_zero.mpr hneR)
        omega
      · refine subspaceDist_quasiPending_17 (binWeight_table3VecC m₁) (binWeight_table3VecC m₂)
          4 2 2 (by decide) (by decide) (by decide)
          (fun r ↦ (table3VecC_qp_pivots m₁).1 r |>.trans ((table3VecC_qp_pivots m₂).1 r).symm)
          (fun c ↦ (table3VecC_align m₁).1 c |>.trans ((table3VecC_align m₂).1 c).symm)
          (fun c ↦ (table3VecC_align m₁).2 c) (fun c ↦ (table3VecC_align m₂).2 c)
          (hD_C_mem m₁ R₁ hR₁) (hD_C_mem m₂ R₂ hR₂) ?_
        have hhd := table3_hd_props.2.2.2.2 m₁ m₂ hm
        have hrk := hN_dist m₁ hm₁ m₂ hm₂ hm
        omega
  have hlmrd : ContainsLiftedMRDCode F 6 4 D17 := ⟨D_A, hD_A, fun U hU ↦ Or.inl (Or.inl hU)⟩
  have hle := le_maxLMRDCodeCard (F := F) (n := 17) (d := 8) (k := 6) hdim hdist
    (by simpa using hlmrd)
  have hdisjAB : Disjoint codeA17 codeB17 := Set.disjoint_left.mpr fun U hUA hUB ↦ by
    rcases Set.mem_iUnion.mp hUB with ⟨i, hUi⟩
    have h8 := table3_hd_props.1 i
    rw [← hvecA U hUA, ← hidB i U hUi, hammingDist_self] at h8; omega
  have hdisjAC : Disjoint codeA17 codeC17 := Set.disjoint_left.mpr fun U hUA hUC ↦ by
    rcases Set.mem_iUnion₂.mp hUC with ⟨m, _, hUm⟩
    have h8 := table3_hd_props.2.1 m
    rw [← hvecA U hUA, ← hidC m U hUm, hammingDist_self] at h8; omega
  have hdisjBC : Disjoint codeB17 codeC17 := Set.disjoint_left.mpr fun U hUB hUC ↦ by
    rcases Set.mem_iUnion.mp hUB with ⟨i, hUi⟩
    rcases Set.mem_iUnion₂.mp hUC with ⟨m, _, hUm⟩
    have h8 := table3_hd_props.2.2.1 i m
    rw [← hidB i U hUi, ← hidC m U hUm, hammingDist_self] at h8; omega
  have hdisjB : Pairwise (fun i j : Fin 10 ↦ Disjoint (compB i) (compB j)) := by
    intro i j hij; rw [Set.disjoint_left]; intro U hUi hUj
    have hhd := table3_hd_props.2.2.2.1 i j hij
    rw [← hidB i U hUi, ← hidB j U hUj, hammingDist_self] at hhd
    split_ifs at hhd; omega
  have hdisjC : Pairwise (fun m₁ m₂ : Fin 8 ↦ Disjoint (compC m₁) (compC m₂)) := by
    intro m₁ m₂ hm; rw [Set.disjoint_left]; intro U hU1 hU2
    have hhd := table3_hd_props.2.2.2.2 m₁ m₂ hm
    rw [← hidC m₁ U hU1, ← hidC m₂ U hU2, hammingDist_self] at hhd; omega
  have hcardB : codeB17.ncard = ∑ i : Fin 10, (compB i).ncard := by
    rw [show codeB17 = ⋃ i ∈ (Finset.univ : Finset (Fin 10)), compB i by simp [codeB17]]
    exact ncard_biUnion_pairwise Finset.univ compB hdisjB (fun _ _ ↦ Set.toFinite _)
  have hcardB_val : (∑ i : Fin 10, (compB i).ncard) = ∑ i : Fin 10, Fintype.card F ^ table3DimB i :=
    Finset.sum_congr rfl fun i _ ↦ ncard_componentOfVec (binWeight_table3VecB i) 4 2 4
      (M (table3ClassB i)) (isFDRMC_iff.mp (hD_B i)).2.1
  have hcardC : codeC17.ncard = ∑ m ∈ C_idx, (compC m).ncard :=
    ncard_biUnion_pairwise C_idx compC hdisjC (fun _ _ ↦ Set.toFinite _)
  have hcardC_val : (∑ m ∈ C_idx, (compC m).ncard) = ∑ m ∈ C_idx, Fintype.card F ^ table3DimC m :=
    Finset.sum_congr rfl fun m _ ↦ ncard_componentOfVec (binWeight_table3VecC m) 4 2 2
      (N m) (isFDRMC_iff.mp (hD_C m)).2.1
  have hcardD17 : D17.ncard = codeA17.ncard + codeB17.ncard + codeC17.ncard := by
    rw [show D17 = (codeA17 ∪ codeB17) ∪ codeC17 from rfl,
      Set.ncard_union_eq (Disjoint.union_left hdisjAC hdisjBC) (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisjAB (Set.toFinite _) (Set.toFinite _)]
  rw [hcardD17, hcardA, hcardB, hcardB_val, hcardC, hcardC_val] at hle
  refine le_trans (le_of_eq ?_) hle
  set q := Fintype.card F
  have hsumB : (∑ i : Fin 10, q ^ table3DimB i) =
      q ^ 21 + q ^ 17 + q ^ 13 + q ^ 9 + q ^ 14 + q ^ 10 + q ^ 6 + q ^ 6 + q ^ 4 + q ^ 0 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_one]
    rfl
  by_cases hq3 : 3 ≤ q
  · have hq3' : 3 ≤ Fintype.card F := hq3
    have hCidx : C_idx = Finset.univ := by dsimp [C_idx]; simp only [hq3', ↓reduceIte]
    have hsumC : (∑ m ∈ C_idx, q ^ table3DimC m) =
        q ^ 15 + q ^ 14 + q ^ 14 + q ^ 14 + q ^ 13 + q ^ 13 + q ^ 13 + q ^ 12 := by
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
    have hsumC : (∑ m ∈ C_idx, q ^ table3DimC m) = q ^ 15 + q ^ 14 + q ^ 14 + q ^ 14 := by
      rw [hCidx, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only [table3DimC]; ring
    simp only [hq3, ↓reduceIte]; rw [hsumB, hsumC]; ring

end Papers.arxiv_2510_27071
