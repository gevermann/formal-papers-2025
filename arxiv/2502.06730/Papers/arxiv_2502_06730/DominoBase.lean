module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angikar Ghosal, Andreas Karrenbauer,
   "Engineering Insights into Biclique Partitions and Fractional Binary Ranks of Matrices",
   arXiv:2502.06730, https://arxiv.org/abs/2502.06730. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06730.LowerBound

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Domino Graph, `D ⊗ D` Disproof of Multiplicativity, and Crown Graph Strictness

Proves all concrete results for the Domino matrix `D`, its Kronecker square `D ⊗ D`, its
Kronecker powers `D^{\otimes k}`, and the `5 × 5` Crown graph `\overline{I}_5`
(`arXiv:2502.06730`, Sections 2–5):

- Complete classification of the `4` inclusion-wise maximal bicliques of `D` (`main.tex:224-241`)
  and infeasibility of partitioning `D` using only maximal bicliques (`main.tex:218`).
- Exact invariants of `D`: `i(D) = bc_f(D) = bc(D) = 2`, `bp_f(D) = 5/2` (via the paper's
  `5`-biclique primal and dual `Y*`), and `bp(D) = 3` (`main.tex:370-415, 676`).
- Exact value `bp_f(D ⊗ D) = 6` via the paper's `12`-biclique decomposition (`main.tex:438-596`)
  and an explicit algebraic dual certificate `Y* = (1/2)(C ⊗ S + S ⊗ C)`, disproving
  multiplicativity of `bp_f` (`6 < 25/4 = bp_f(D)^2`) and showing `bp_f^\infty(D) < bp_f(D)`.
- Domino Kronecker-power lower bound `bp_f(D^{\otimes k})^{1/k} ≥ 2 · (5/4)^{1/k}` and
  `2 ≤ bp_f^\infty(D)` (`main.tex:678-680`), plus edge count `7^k`, maximal biclique count `4^k`,
  and existence of a `2^k × 2^k` maximal biclique (`main.tex:698`).
- Strictness witness on the Crown graph `\overline{I}_5`: `i(\overline{I}_5) = 3 < 10/3 =
  bc_f(\overline{I}_5)` (`main.tex:610`).
-/

public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2502_06730

/-! ### 0. The Domino and Crown Matrices -/

section ConcreteMatrices

/-- The `3 × 3` bipartite adjacency matrix `D` of the Domino graph (`main.tex:220-222`):
`D = [[1, 1, 0], [1, 1, 1], [0, 1, 1]]`. -/
def dominoMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 0 else 1

/-- Entrywise evaluation of `dominoMatrix`. -/
theorem dominoMatrix_apply (i j : Fin 3) :
    dominoMatrix i j = if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 0 else 1 := by rfl

/-- `dominoMatrix` is a `{0, 1}`-matrix. -/
theorem dominoMatrix_isZeroOne : IsZeroOne dominoMatrix := by
  rw [isZeroOne_iff]
  intro i j
  rw [dominoMatrix_apply]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `dominoMatrix` is symmetric (`Dᵀ = D`). -/
theorem dominoMatrix_transpose : dominoMatrixᵀ = dominoMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dominoMatrix_apply]

/-- The `5 × 5` Crown matrix `\overline{I}_5 = J_5 - I_5` (`main.tex:610`). -/
def crownMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Entrywise evaluation of `crownMatrix`. -/
theorem crownMatrix_apply (i j : Fin 5) :
    crownMatrix i j = if i = j then 0 else 1 := by rfl

/-- `crownMatrix` is a `{0, 1}`-matrix. -/
theorem crownMatrix_isZeroOne : IsZeroOne crownMatrix := by
  rw [isZeroOne_iff]
  intro i j
  rw [crownMatrix_apply]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end ConcreteMatrices

/-! ### 1. The Four Maximal Bicliques of the Domino Matrix -/

section DominoMaximal

/-- First maximal biclique `{0, 1} × {0, 1}` of `dominoMatrix` (`main.tex:226-228`). -/
def dominoMax0 : Biclique dominoMatrix where
  rows := {0, 1}
  cols := {0, 1}
  rows_nonempty := ⟨0, by simp⟩
  cols_nonempty := ⟨0, by simp⟩
  all_ones := by
    intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp [dominoMatrix_apply] at hi hj ⊢

/-- Second maximal biclique `{1, 2} × {1, 2}` of `dominoMatrix` (`main.tex:230-232`). -/
def dominoMax1 : Biclique dominoMatrix where
  rows := {1, 2}
  cols := {1, 2}
  rows_nonempty := ⟨1, by simp⟩
  cols_nonempty := ⟨1, by simp⟩
  all_ones := by
    intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp [dominoMatrix_apply] at hi hj ⊢

/-- Third maximal biclique `{0, 1, 2} × {1}` of `dominoMatrix` (`main.tex:234-236`). -/
def dominoMax2 : Biclique dominoMatrix where
  rows := {0, 1, 2}
  cols := {1}
  rows_nonempty := ⟨1, by simp⟩
  cols_nonempty := ⟨1, by simp⟩
  all_ones := by
    intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp [dominoMatrix_apply] at hi hj ⊢

/-- Fourth maximal biclique `{1} × {0, 1, 2}` of `dominoMatrix` (`main.tex:238-240`). -/
def dominoMax3 : Biclique dominoMatrix where
  rows := {1}
  cols := {0, 1, 2}
  rows_nonempty := ⟨1, by simp⟩
  cols_nonempty := ⟨1, by simp⟩
  all_ones := by
    intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp [dominoMatrix_apply] at hi hj ⊢

/-- Every biclique of `dominoMatrix` is a subbiclique of one of the four maximal bicliques
`dominoMax0`, `dominoMax1`, `dominoMax2`, `dominoMax3`. -/
theorem domino_biclique_le_maximal (B : Biclique dominoMatrix) :
    B ≤ dominoMax0 ∨ B ≤ dominoMax1 ∨ B ≤ dominoMax2 ∨ B ≤ dominoMax3 := by
  have h02 : ¬ ((0 : Fin 3) ∈ B.rows ∧ (2 : Fin 3) ∈ B.cols) := by
    rintro ⟨h0, h2⟩
    have h1 := B.all_ones h0 h2
    simp [dominoMatrix_apply] at h1
  have h20 : ¬ ((2 : Fin 3) ∈ B.rows ∧ (0 : Fin 3) ∈ B.cols) := by
    rintro ⟨h2, h0⟩
    have h1 := B.all_ones h2 h0
    simp [dominoMatrix_apply] at h1
  by_cases hr0 : (0 : Fin 3) ∈ B.rows
  · by_cases hr2 : (2 : Fin 3) ∈ B.rows
    · right; right; left
      refine Biclique.le_iff.mpr ⟨fun i _ ↦ by fin_cases i <;> simp [dominoMax2],
        fun j hj ↦ ?_⟩
      fin_cases j
      · exact False.elim (h20 ⟨hr2, hj⟩)
      · simp [dominoMax2]
      · exact False.elim (h02 ⟨hr0, hj⟩)
    · left
      refine Biclique.le_iff.mpr ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · fin_cases i
        · simp [dominoMax0]
        · simp [dominoMax0]
        · exact False.elim (hr2 hi)
      · fin_cases j
        · simp [dominoMax0]
        · simp [dominoMax0]
        · exact False.elim (h02 ⟨hr0, hj⟩)
  · by_cases hr2 : (2 : Fin 3) ∈ B.rows
    · right; left
      refine Biclique.le_iff.mpr ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · fin_cases i
        · exact False.elim (hr0 hi)
        · simp [dominoMax1]
        · simp [dominoMax1]
      · fin_cases j
        · exact False.elim (h20 ⟨hr2, hj⟩)
        · simp [dominoMax1]
        · simp [dominoMax1]
    · right; right; right
      refine Biclique.le_iff.mpr ⟨fun i hi ↦ ?_,
        fun j _ ↦ by fin_cases j <;> simp [dominoMax3]⟩
      fin_cases i
      · exact False.elim (hr0 hi)
      · simp [dominoMax3]
      · exact False.elim (hr2 hi)

private theorem not_le_dominoMax_of_ne {B₁ B₂ : Biclique dominoMatrix}
    (h1 : B₁ = dominoMax0 ∨ B₁ = dominoMax1 ∨ B₁ = dominoMax2 ∨ B₁ = dominoMax3)
    (h2 : B₂ = dominoMax0 ∨ B₂ = dominoMax1 ∨ B₂ = dominoMax2 ∨ B₂ = dominoMax3)
    (hle : B₁ ≤ B₂) : B₁ = B₂ := by
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (exfalso
       have hr := (Biclique.le_iff.mp hle).1
       have hc := (Biclique.le_iff.mp hle).2
       first
       | (have h : (0 : Fin 3) ∈ dominoMax1.rows := hr (by simp [dominoMax0])
          simp [dominoMax1] at h)
       | (have h : (0 : Fin 3) ∈ dominoMax2.cols := hc (by simp [dominoMax0])
          simp [dominoMax2] at h)
       | (have h : (0 : Fin 3) ∈ dominoMax3.rows := hr (by simp [dominoMax0])
          simp [dominoMax3] at h)
       | (have h : (2 : Fin 3) ∈ dominoMax0.rows := hr (by simp [dominoMax1])
          simp [dominoMax0] at h)
       | (have h : (2 : Fin 3) ∈ dominoMax2.cols := hc (by simp [dominoMax1])
          simp [dominoMax2] at h)
       | (have h : (2 : Fin 3) ∈ dominoMax3.rows := hr (by simp [dominoMax1])
          simp [dominoMax3] at h)
       | (have h : (2 : Fin 3) ∈ dominoMax0.rows := hr (by simp [dominoMax2])
          simp [dominoMax0] at h)
       | (have h : (0 : Fin 3) ∈ dominoMax1.rows := hr (by simp [dominoMax2])
          simp [dominoMax1] at h)
       | (have h : (0 : Fin 3) ∈ dominoMax3.rows := hr (by simp [dominoMax2])
          simp [dominoMax3] at h)
       | (have h : (2 : Fin 3) ∈ dominoMax0.cols := hc (by simp [dominoMax3])
          simp [dominoMax0] at h)
       | (have h : (0 : Fin 3) ∈ dominoMax1.cols := hc (by simp [dominoMax3])
          simp [dominoMax1] at h)
       | (have h : (0 : Fin 3) ∈ dominoMax2.cols := hc (by simp [dominoMax3])
          simp [dominoMax2] at h))

/-- Classification of the maximal bicliques of `dominoMatrix` (`main.tex:224-241`):
a biclique of `dominoMatrix` is inclusion-wise maximal iff it is one of
`dominoMax0`, `dominoMax1`, `dominoMax2`, or `dominoMax3`. -/
theorem isMaximalBiclique_domino_iff (B : Biclique dominoMatrix) :
    IsMaximalBiclique B ↔
      B = dominoMax0 ∨ B = dominoMax1 ∨ B = dominoMax2 ∨ B = dominoMax3 := by
  constructor
  · intro hmax
    rcases domino_biclique_le_maximal B with h | h | h | h
    · left; exact (hmax.eq_of_le h).symm
    · right; left; exact (hmax.eq_of_le h).symm
    · right; right; left; exact (hmax.eq_of_le h).symm
    · right; right; right; exact (hmax.eq_of_le h).symm
  · intro hB
    rw [isMaximalBiclique_iff]
    intro B' hBB'
    rcases domino_biclique_le_maximal B' with hM | hM | hM | hM
    · have heq := not_le_dominoMax_of_ne hB (Or.inl rfl) (hBB'.trans hM)
      subst heq
      exact le_antisymm hM hBB'
    · have heq := not_le_dominoMax_of_ne hB (Or.inr (Or.inl rfl)) (hBB'.trans hM)
      subst heq
      exact le_antisymm hM hBB'
    · have heq := not_le_dominoMax_of_ne hB (Or.inr (Or.inr (Or.inl rfl))) (hBB'.trans hM)
      subst heq
      exact le_antisymm hM hBB'
    · have heq := not_le_dominoMax_of_ne hB (Or.inr (Or.inr (Or.inr rfl))) (hBB'.trans hM)
      subst heq
      exact le_antisymm hM hBB'

/-- **Infeasibility of maximal-biclique partitions on the Domino graph** (`main.tex:218`):
no fractional (hence no integer) biclique partition of `dominoMatrix` can be supported solely
on inclusion-wise maximal bicliques. -/
theorem domino_not_partitionable_by_maximal (w : Biclique dominoMatrix →₀ ℝ)
    (hmax : ∀ B ∈ w.support, IsMaximalBiclique B) :
    ¬ IsFracBicliquePartition dominoMatrix w := by
  classical
  intro hw
  have hdom0_ne_1 : dominoMax0 ≠ dominoMax1 := by
    intro h
    have h0 : (0 : Fin 3) ∈ dominoMax1.rows := h ▸ (by simp [dominoMax0])
    simp [dominoMax1] at h0
  have hw0 : w dominoMax0 = 1 := by
    have h00 := hw.edgeWeight_eq_one (i := 0) (j := 0) (by simp [dominoMatrix_apply])
    rw [edgeWeight_eq_sum] at h00
    have honly : ∀ B ∈ w.support, B ≠ dominoMax0 →
        w B * B.toMatrix (K := ℝ) 0 0 = 0 := by
      intro B hB hne
      rcases (isMaximalBiclique_domino_iff B).mp (hmax B hB) with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [Biclique.toMatrix_apply_of_not_contains
          (fun hc ↦ by have h := hc.mem_rows; simp [dominoMax1] at h), mul_zero]
      · rw [Biclique.toMatrix_apply_of_not_contains
          (fun hc ↦ by have h := hc.mem_cols; simp [dominoMax2] at h), mul_zero]
      · rw [Biclique.toMatrix_apply_of_not_contains
          (fun hc ↦ by have h := hc.mem_rows; simp [dominoMax3] at h), mul_zero]
    by_cases hmem : dominoMax0 ∈ w.support
    · rw [Finset.sum_eq_single dominoMax0 (fun B hB hne ↦ honly B hB hne)
        (fun h ↦ absurd hmem h)] at h00
      rwa [dominoMax0.toMatrix_apply_of_contains
        (Biclique.contains_of_mem (by simp [dominoMax0]) (by simp [dominoMax0])), mul_one] at h00
    · have hzero : ∑ B ∈ w.support, w B * B.toMatrix (K := ℝ) 0 0 = 0 :=
        Finset.sum_eq_zero fun B hB ↦ honly B hB (fun h ↦ hmem (h ▸ hB))
      linarith
  have hw1 : w dominoMax1 = 1 := by
    have h22 := hw.edgeWeight_eq_one (i := 2) (j := 2) (by simp [dominoMatrix_apply])
    rw [edgeWeight_eq_sum] at h22
    have honly : ∀ B ∈ w.support, B ≠ dominoMax1 →
        w B * B.toMatrix (K := ℝ) 2 2 = 0 := by
      intro B hB hne
      rcases (isMaximalBiclique_domino_iff B).mp (hmax B hB) with rfl | rfl | rfl | rfl
      · rw [Biclique.toMatrix_apply_of_not_contains
          (fun hc ↦ by have h := hc.mem_rows; simp [dominoMax0] at h), mul_zero]
      · exact absurd rfl hne
      · rw [Biclique.toMatrix_apply_of_not_contains
          (fun hc ↦ by have h := hc.mem_cols; simp [dominoMax2] at h), mul_zero]
      · rw [Biclique.toMatrix_apply_of_not_contains
          (fun hc ↦ by have h := hc.mem_rows; simp [dominoMax3] at h), mul_zero]
    by_cases hmem : dominoMax1 ∈ w.support
    · rw [Finset.sum_eq_single dominoMax1 (fun B hB hne ↦ honly B hB hne)
        (fun h ↦ absurd hmem h)] at h22
      rwa [dominoMax1.toMatrix_apply_of_contains
        (Biclique.contains_of_mem (by simp [dominoMax1]) (by simp [dominoMax1])), mul_one] at h22
    · have hzero : ∑ B ∈ w.support, w B * B.toMatrix (K := ℝ) 2 2 = 0 :=
        Finset.sum_eq_zero fun B hB ↦ honly B hB (fun h ↦ hmem (h ▸ hB))
      linarith
  have hmem0 : dominoMax0 ∈ w.support := Finsupp.mem_support_iff.mpr (by linarith)
  have hmem1 : dominoMax1 ∈ w.support := Finsupp.mem_support_iff.mpr (by linarith)
  have h11 := hw.edgeWeight_eq_one (i := 1) (j := 1) (by simp [dominoMatrix_apply])
  rw [edgeWeight_eq_sum] at h11
  have hsub : ({dominoMax0, dominoMax1} : Finset (Biclique dominoMatrix)) ⊆ w.support := by
    intro B hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl <;> assumption
  have hge2 : (2 : ℝ) ≤ ∑ B ∈ w.support, w B * B.toMatrix (K := ℝ) 1 1 := by
    calc (2 : ℝ) = w dominoMax0 * dominoMax0.toMatrix (K := ℝ) 1 1 +
            w dominoMax1 * dominoMax1.toMatrix (K := ℝ) 1 1 := by
          rw [hw0, hw1,
            dominoMax0.toMatrix_apply_of_contains
              (Biclique.contains_of_mem (by simp [dominoMax0]) (by simp [dominoMax0])),
            dominoMax1.toMatrix_apply_of_contains
              (Biclique.contains_of_mem (by simp [dominoMax1]) (by simp [dominoMax1]))]
          norm_num
      _ = ∑ B ∈ ({dominoMax0, dominoMax1} : Finset _), w B * B.toMatrix (K := ℝ) 1 1 := by
          rw [Finset.sum_pair hdom0_ne_1]
      _ ≤ ∑ B ∈ w.support, w B * B.toMatrix (K := ℝ) 1 1 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun B _ _ ↦
            mul_nonneg (hw.nonneg B) ((B.isZeroOne_toMatrix (K := ℝ)).nonneg 1 1)
  linarith

end DominoMaximal

/-! ### 2. Exact Invariants of the Domino Matrix `D` -/

section DominoInvariants

/-- `bc(D) ≤ 2` via `{0, 1} × {0, 1}` and `{1, 2} × {1, 2}`. -/
theorem domino_bicliqueCoverNum_le_two : bicliqueCoverNum dominoMatrix ≤ 2 := by
  rw [bicliqueCoverNum_le_iff]
  refine ⟨![({0, 1} : Set (Fin 3)), {1, 2}], ![({0, 1} : Set (Fin 3)), {1, 2}], ?_⟩
  rw [isOnesRectCover_iff]
  refine ⟨?_, ?_⟩
  · intro l i j hi hj
    fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [dominoMatrix_apply] at hi hj ⊢
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · simp [dominoMatrix_apply] at hij
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · simp [dominoMatrix_apply] at hij
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩

/-- `2 ≤ i(D)` witnessed by the isolation set `{(0, 0), (2, 2)}`. -/
theorem two_le_domino_isolationNum : 2 ≤ isolationNum dominoMatrix := by
  let S : Finset (Fin 3 × Fin 3) := {(0, 0), (2, 2)}
  have hS : IsIsolationSet dominoMatrix S := by
    rw [isIsolationSet_iff]
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [dominoMatrix_apply]
    · intro p₁ hp₁ p₂ hp₂ hne
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
      · exact absurd rfl hne
      · left; simp [dominoMatrix_apply]
      · left; simp [dominoMatrix_apply]
      · exact absurd rfl hne
  have hcard : S.card = 2 := by decide
  exact hcard ▸ hS.card_le_isolationNum

/-- Exact isolation number of the Domino matrix: `i(D) = 2`. -/
theorem domino_isolationNum : isolationNum dominoMatrix = 2 := by
  have h1 := two_le_domino_isolationNum
  have h2 : (isolationNum dominoMatrix : ℝ) ≤ (bicliqueCoverNum dominoMatrix : ℝ) :=
    (isolationNum_le_fracBicliqueCoverNum dominoMatrix).trans
      (fracBicliqueCoverNum_le_bicliqueCoverNum dominoMatrix)
  have h3 : isolationNum dominoMatrix ≤ 2 :=
    (Nat.cast_le (α := ℝ).mp h2).trans domino_bicliqueCoverNum_le_two
  omega

/-- Exact biclique cover number of the Domino matrix: `bc(D) = 2` (`main.tex:676`). -/
theorem domino_bicliqueCoverNum : bicliqueCoverNum dominoMatrix = 2 := by
  have h1 : (2 : ℝ) ≤ (bicliqueCoverNum dominoMatrix : ℝ) := by
    calc (2 : ℝ) = (isolationNum dominoMatrix : ℝ) := by exact_mod_cast domino_isolationNum.symm
      _ ≤ fracBicliqueCoverNum dominoMatrix := isolationNum_le_fracBicliqueCoverNum dominoMatrix
      _ ≤ (bicliqueCoverNum dominoMatrix : ℝ) :=
          fracBicliqueCoverNum_le_bicliqueCoverNum dominoMatrix
  have h2 : 2 ≤ bicliqueCoverNum dominoMatrix := Nat.cast_le (α := ℝ).mp h1
  exact le_antisymm domino_bicliqueCoverNum_le_two h2

/-- Exact fractional biclique cover number of the Domino matrix: `bc_f(D) = 2` (`main.tex:676`). -/
theorem domino_fracBicliqueCoverNum : fracBicliqueCoverNum dominoMatrix = 2 := by
  apply le_antisymm
  · calc fracBicliqueCoverNum dominoMatrix
        ≤ (bicliqueCoverNum dominoMatrix : ℝ) :=
          fracBicliqueCoverNum_le_bicliqueCoverNum dominoMatrix
      _ = 2 := by exact_mod_cast domino_bicliqueCoverNum
  · calc (2 : ℝ) = (isolationNum dominoMatrix : ℝ) := by exact_mod_cast domino_isolationNum.symm
      _ ≤ fracBicliqueCoverNum dominoMatrix := isolationNum_le_fracBicliqueCoverNum dominoMatrix

private def mkDominoBiclique (r c : Finset (Fin 3))
    (hr : r.Nonempty) (hc : c.Nonempty)
    (h : ∀ i ∈ r, ∀ j ∈ c, dominoMatrix i j = 1) : Biclique dominoMatrix :=
  ⟨r, c, hr, hc, h⟩

/-- Explicit `5`-biclique fractional partition of `D` with objective `5 / 2`
(`main.tex:372-400`). -/
theorem domino_fracBicliquePartitionNum_le : fracBicliquePartitionNum dominoMatrix ≤ 5 / 2 := by
  let B₁ : Biclique dominoMatrix := dominoMax0
  let B₂ : Biclique dominoMatrix := dominoMax1
  let B₃ : Biclique dominoMatrix :=
    mkDominoBiclique {0} {0, 1} ⟨0, by simp⟩ ⟨0, by simp⟩ fun i hi j hj ↦ by
      fin_cases i <;> fin_cases j <;> simp [dominoMatrix_apply] at hi hj ⊢
  let B₄ : Biclique dominoMatrix :=
    mkDominoBiclique {1} {0, 2} ⟨1, by simp⟩ ⟨0, by simp⟩ fun i hi j hj ↦ by
      fin_cases i <;> fin_cases j <;> simp [dominoMatrix_apply] at hi hj ⊢
  let B₅ : Biclique dominoMatrix :=
    mkDominoBiclique {2} {1, 2} ⟨2, by simp⟩ ⟨1, by simp⟩ fun i hi j hj ↦ by
      fin_cases i <;> fin_cases j <;> simp [dominoMatrix_apply] at hi hj ⊢
  let w : Biclique dominoMatrix →₀ ℝ :=
    Finsupp.single B₁ (1 / 2) + Finsupp.single B₂ (1 / 2) + Finsupp.single B₃ (1 / 2) +
      Finsupp.single B₄ (1 / 2) + Finsupp.single B₅ (1 / 2)
  have hsingle_nonneg : ∀ (B : Biclique dominoMatrix) (X : Biclique dominoMatrix),
      0 ≤ (Finsupp.single B (1 / 2 : ℝ)) X := by
    intro B X
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  have hw : IsFracBicliquePartition dominoMatrix w := by
    rw [isFracBicliquePartition_iff]
    refine ⟨fun X ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [w, Finsupp.add_apply]
      have h1 := hsingle_nonneg B₁ X
      have h2 := hsingle_nonneg B₂ X
      have h3 := hsingle_nonneg B₃ X
      have h4 := hsingle_nonneg B₄ X
      have h5 := hsingle_nonneg B₅ X
      linarith
    · simp only [w, edgeWeight_add, edgeWeight_single]
      have evalB : ∀ (B : Biclique dominoMatrix) (i j : Fin 3),
          B.toMatrix (K := ℝ) i j = if i ∈ B.rows ∧ j ∈ B.cols then 1 else 0 := by
        intro B i j
        by_cases hc : i ∈ B.rows ∧ j ∈ B.cols
        · simp [hc, B.toMatrix_apply_of_contains (Biclique.contains_of_mem hc.1 hc.2)]
        · simp [hc, B.toMatrix_apply_of_not_contains (fun h ↦ hc ⟨h.mem_rows, h.mem_cols⟩)]
      simp only [evalB, B₁, B₂, B₃, B₄, B₅, dominoMax0, dominoMax1, mkDominoBiclique]
      fin_cases i <;> fin_cases j <;> simp [dominoMatrix_apply] at hij ⊢ <;> norm_num
  have htot : totalWeight w = 5 / 2 := by
    simp only [w, totalWeight_add, totalWeight_single]
    norm_num
  exact htot ▸ hw.fracBicliquePartitionNum_le

/-- Dual optimality certificate `Y*` for `bp_f(D) ≥ 5 / 2` (`main.tex:404-415`). -/
theorem domino_fracBicliquePartitionNum_ge :
    (5 / 2 : ℝ) ≤ fracBicliquePartitionNum dominoMatrix := by
  let y : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if i = 1 ∧ j = 1 then -(1 / 2)
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 0
    else 1 / 2
  have hy : ∀ B : Biclique dominoMatrix, ∑ i ∈ B.rows, ∑ j ∈ B.cols, y i j ≤ 1 := by
    intro B
    have hsum : ∑ i ∈ B.rows, ∑ j ∈ B.cols, y i j =
        ∑ i : Fin 3, ∑ j : Fin 3, if i ∈ B.rows ∧ j ∈ B.cols then y i j else 0 := by
      rw [← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (B.rows ×ˢ B.cols))]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_product] at hp
        simp [hp.1, hp.2]
      · intro p _ hp
        have hnot : ¬ (p.1 ∈ B.rows ∧ p.2 ∈ B.cols) := fun h ↦ hp (Finset.mem_product.mpr h)
        simp [hnot]
    rw [hsum]
    simp only [Fin.sum_univ_three, y]
    rcases domino_biclique_le_maximal B with hM | hM | hM | hM
    · have hr2 : (2 : Fin 3) ∉ B.rows := fun h ↦ by
        have := (Biclique.le_iff.mp hM).1 h; simp [dominoMax0] at this
      have hc2 : (2 : Fin 3) ∉ B.cols := fun h ↦ by
        have := (Biclique.le_iff.mp hM).2 h; simp [dominoMax0] at this
      by_cases r0 : (0 : Fin 3) ∈ B.rows <;> by_cases r1 : (1 : Fin 3) ∈ B.rows <;>
        by_cases c0 : (0 : Fin 3) ∈ B.cols <;> by_cases c1 : (1 : Fin 3) ∈ B.cols <;>
        simp [r0, r1, hr2, c0, c1, hc2] <;> norm_num
    · have hr0 : (0 : Fin 3) ∉ B.rows := fun h ↦ by
        have := (Biclique.le_iff.mp hM).1 h; simp [dominoMax1] at this
      have hc0 : (0 : Fin 3) ∉ B.cols := fun h ↦ by
        have := (Biclique.le_iff.mp hM).2 h; simp [dominoMax1] at this
      by_cases r1 : (1 : Fin 3) ∈ B.rows <;> by_cases r2 : (2 : Fin 3) ∈ B.rows <;>
        by_cases c1 : (1 : Fin 3) ∈ B.cols <;> by_cases c2 : (2 : Fin 3) ∈ B.cols <;>
        simp [hr0, r1, r2, hc0, c1, c2] <;> norm_num
    · have hc0 : (0 : Fin 3) ∉ B.cols := fun h ↦ by
        have := (Biclique.le_iff.mp hM).2 h; simp [dominoMax2] at this
      have hc2 : (2 : Fin 3) ∉ B.cols := fun h ↦ by
        have := (Biclique.le_iff.mp hM).2 h; simp [dominoMax2] at this
      by_cases r0 : (0 : Fin 3) ∈ B.rows <;> by_cases r1 : (1 : Fin 3) ∈ B.rows <;>
        by_cases r2 : (2 : Fin 3) ∈ B.rows <;> by_cases c1 : (1 : Fin 3) ∈ B.cols <;>
        simp [r0, r1, r2, hc0, c1, hc2] <;> norm_num
    · have hr0 : (0 : Fin 3) ∉ B.rows := fun h ↦ by
        have := (Biclique.le_iff.mp hM).1 h; simp [dominoMax3] at this
      have hr2 : (2 : Fin 3) ∉ B.rows := fun h ↦ by
        have := (Biclique.le_iff.mp hM).1 h; simp [dominoMax3] at this
      by_cases r1 : (1 : Fin 3) ∈ B.rows <;> by_cases c0 : (0 : Fin 3) ∈ B.cols <;>
        by_cases c1 : (1 : Fin 3) ∈ B.cols <;> by_cases c2 : (2 : Fin 3) ∈ B.cols <;>
        simp [hr0, r1, hr2, c0, c1, c2] <;> norm_num
  have hbound := le_fracBicliquePartitionNum_of_dual y hy
  refine le_trans ?_ hbound
  classical
  rw [dualObjective_eq_sum]
  simp only [Fin.sum_univ_three, dominoMatrix_apply, y]
  norm_num

/-- **Exact fractional biclique partition number of the Domino matrix** (`main.tex:370`):
`bp_f(D) = 5 / 2`. -/
theorem domino_fracBicliquePartitionNum : fracBicliquePartitionNum dominoMatrix = 5 / 2 :=
  le_antisymm domino_fracBicliquePartitionNum_le domino_fracBicliquePartitionNum_ge

/-- Exact biclique partition number (binary rank) of the Domino matrix: `bp(D) = 3`. -/
theorem domino_bicliquePartitionNum : bicliquePartitionNum dominoMatrix = 3 := by
  apply le_antisymm
  · rw [bicliquePartitionNum_le_iff]
    refine ⟨fun l ↦ {l}, fun l ↦ {j : Fin 3 | dominoMatrix l j = 1}, ?_⟩
    rw [isOnesRectPartition_iff]
    exact ⟨fun l i j hi hj ↦ by rwa [Set.mem_singleton_iff.mp hi],
      fun l₁ l₂ i j hi₁ _ hi₂ _ ↦ (Set.mem_singleton_iff.mp hi₁).symm.trans
        (Set.mem_singleton_iff.mp hi₂),
      fun i j hij ↦ ⟨i, rfl, hij⟩⟩
  · have hle := fracBicliquePartitionNum_le_bicliquePartitionNum dominoMatrix
    rw [domino_fracBicliquePartitionNum] at hle
    by_contra hlt
    have hle2 : (bicliquePartitionNum dominoMatrix : ℝ) ≤ 2 := by
      exact_mod_cast (show _ ≤ 2 by omega)
    linarith

/-- **Domino `k`-th root lower bound** (`main.tex:678`): for every `k ≥ 1`,
`2 · (5 / 4)^{1/k} ≤ bp_f(D^{\otimes k})^{1/k}`. -/
theorem domino_kroneckerPow_rpow_ge {k : ℕ} (hk : 1 ≤ k) :
    2 * ((5 : ℝ) / 4) ^ (k : ℝ)⁻¹ ≤
      fracBicliquePartitionNum (kroneckerPow dominoMatrix k) ^ (k : ℝ)⁻¹ := by
  have h := rpow_fracBicliquePartitionNum_kroneckerPow_ge dominoMatrix_isZeroOne
    (by rw [domino_fracBicliqueCoverNum]; norm_num) hk
  rw [domino_fracBicliqueCoverNum, domino_fracBicliquePartitionNum] at h
  norm_num at h ⊢
  exact h

/-- **Lower bound half of Theorem `thm:main` for the Domino** (`main.tex:605`):
`2 ≤ bp_f^\infty(D)`. -/
theorem domino_asympFracBicliquePartitionNum_ge :
    (2 : ℝ) ≤ asympFracBicliquePartitionNum dominoMatrix := by
  have h := fracBicliqueCoverNum_le_asympFracBicliquePartitionNum dominoMatrix_isZeroOne
  rwa [domino_fracBicliqueCoverNum] at h

/-- Number of edges of `D^{\otimes k}` equals `7 ^ k` (`main.tex:698`). -/
theorem card_edges_domino_kroneckerPow (k : ℕ) :
    Nat.card (MatrixEdge (kroneckerPow dominoMatrix k)) = 7 ^ k := by
  let e : MatrixEdge (kroneckerPow dominoMatrix k) ≃ (Fin k → MatrixEdge dominoMatrix) :=
    { toFun := fun edge t ↦
        ⟨edge.row t, edge.col t,
          (kroneckerPow_eq_one_iff dominoMatrix_isZeroOne k edge.row edge.col).mp edge.eq_one t⟩
      invFun := fun f ↦
        ⟨fun t ↦ (f t).row, fun t ↦ (f t).col,
          (kroneckerPow_eq_one_iff dominoMatrix_isZeroOne k _ _).mpr fun t ↦ (f t).eq_one⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard1 : Nat.card (MatrixEdge dominoMatrix) = 7 := by
    rw [Nat.card_congr (MatrixEdge.toSubtypeEquiv dominoMatrix)]
    have hset : ({p : Fin 3 × Fin 3 | dominoMatrix p.1 p.2 = 1} : Set (Fin 3 × Fin 3)) =
        (({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)} : Finset (Fin 3 × Fin 3)) :
          Set (Fin 3 × Fin 3)) := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [dominoMatrix_apply]
    change Nat.card ({p : Fin 3 × Fin 3 | dominoMatrix p.1 p.2 = 1} : Set (Fin 3 × Fin 3)) = 7
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  rw [Nat.card_congr e, Nat.card_fun, hcard1, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- There exists a maximal biclique of `D^{\otimes k}` of size `2^k × 2^k` (`main.tex:698`). -/
theorem exists_two_pow_biclique_domino_kroneckerPow (k : ℕ) :
    ∃ B : Biclique (kroneckerPow dominoMatrix k),
      B.rows.card = 2 ^ k ∧ B.cols.card = 2 ^ k := by
  classical
  let S : Finset (Fin k → Fin 3) := Finset.univ.filter fun u ↦ ∀ t : Fin k, u t ≠ 2
  have hS_card : S.card = 2 ^ k := by
    let e : {u : Fin k → Fin 3 // u ∈ S} ≃ (Fin k → Fin 2) :=
      { toFun := fun u t ↦ ⟨(u.1 t).1, by
          have hne := (Finset.mem_filter.mp u.2).2 t
          have hlt := (u.1 t).isLt
          have hval : (u.1 t).1 ≠ 2 := fun hv ↦ hne (Fin.ext hv)
          omega⟩
        invFun := fun f ↦ ⟨fun t ↦ ⟨(f t).1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t h ↦ by
            have hv : (f t).1 = 2 := congrArg Fin.val h
            have hlt := (f t).isLt
            omega⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ by ext t; rfl
        right_inv := fun _ ↦ by ext t; rfl }
    have hcard := Fintype.card_congr e
    simpa [Fintype.card_coe] using hcard
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hS_card]; positivity)
  refine ⟨⟨S, S, hS_ne, hS_ne, fun u hu v hv ↦ ?_⟩, hS_card, hS_card⟩
  rw [kroneckerPow_eq_one_iff dominoMatrix_isZeroOne]
  intro t
  have hu2 : u t ≠ 2 := (Finset.mem_filter.mp hu).2 t
  have hv2 : v t ≠ 2 := (Finset.mem_filter.mp hv).2 t
  simp [dominoMatrix_apply, hu2, hv2]

end DominoInvariants

/-! ### 3. Exact Value `bp_f(D ⊗ D) = 6` and Disproof of Multiplicativity -/

section DominoSquare

private def pairOfFin9 (k : Fin 9) : Fin 3 × Fin 3 :=
  (⟨k.1 / 3, by omega⟩, ⟨k.1 % 3, by omega⟩)

private def mkD2Biclique (rs cs : List (Fin 9))
    (hr : (rs.map pairOfFin9).toFinset.Nonempty)
    (hc : (cs.map pairOfFin9).toFinset.Nonempty)
    (h : ∀ p ∈ (rs.map pairOfFin9).toFinset, ∀ q ∈ (cs.map pairOfFin9).toFinset,
      (dominoMatrix ⊗ₖ dominoMatrix) p q = 1) :
    Biclique (dominoMatrix ⊗ₖ dominoMatrix) :=
  ⟨(rs.map pairOfFin9).toFinset, (cs.map pairOfFin9).toFinset, hr, hc, h⟩

private def d2BicList : List (List (Fin 9) × List (Fin 9)) :=
  [ ([0, 1, 3, 4], [0, 1, 3]),
    ([1, 2, 4, 5], [1, 2, 4, 5]),
    ([0, 1], [0, 3, 4]),
    ([1, 2], [2, 5]),
    ([4, 6, 7], [3, 4, 6]),
    ([4, 5, 7, 8], [5, 7, 8]),
    ([3, 6, 7], [3, 6, 7]),
    ([7, 8], [4, 5, 8]),
    ([3, 4], [0, 6]),
    ([4, 5], [2, 7, 8]),
    ([0, 2, 3, 5], [1, 4]),
    ([3, 6, 8], [4, 7]) ]

private def d2IsEdgeBool (p q : Fin 9) : Bool :=
  let a := p.1 / 3; let b := p.1 % 3
  let c := q.1 / 3; let d := q.1 % 3
  !((a == 0 && c == 2) || (a == 2 && c == 0)) &&
    !((b == 0 && d == 2) || (b == 2 && d == 0))

private theorem d2BicList_valid :
    d2BicList.all (fun rc ↦ !rc.1.isEmpty && !rc.2.isEmpty &&
      rc.1.all (fun p ↦ rc.2.all (fun q ↦ d2IsEdgeBool p q))) = true := by
  decide

private theorem d2BicList_covers_twice :
    (List.finRange 9).all (fun p ↦ (List.finRange 9).all (fun q ↦
      if d2IsEdgeBool p q then
        (d2BicList.countP (fun rc ↦ p ∈ rc.1 && q ∈ rc.2)) == 2
      else true)) = true := by
  decide

private theorem d2IsEdgeBool_eq_true_iff (p q : Fin 9) :
    d2IsEdgeBool p q = true ↔ (dominoMatrix ⊗ₖ dominoMatrix) (pairOfFin9 p) (pairOfFin9 q) = 1 := by
  rw [Matrix.kroneckerMap_apply,
    mul_eq_one_iff_of_isZeroOne (dominoMatrix_isZeroOne.apply _ _)
      (dominoMatrix_isZeroOne.apply _ _)]
  have hdom : ∀ a b : Fin 3, dominoMatrix a b = 1 ↔ ¬ ((a.1 = 0 ∧ b.1 = 2) ∨ (a.1 = 2 ∧ b.1 = 0)) :=
    fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [dominoMatrix_apply]
  rw [hdom, hdom]
  simp only [d2IsEdgeBool, pairOfFin9, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  tauto

private theorem fin9_equiv_prod :
    ∀ p : Fin 3 × Fin 3, ∃ k : Fin 9, pairOfFin9 k = p := by
  rintro ⟨a, b⟩
  refine ⟨⟨3 * a.1 + b.1, by omega⟩, ?_⟩
  apply Prod.ext <;> apply Fin.ext <;> dsimp [pairOfFin9] <;> omega

private theorem pairOfFin9_injective : Function.Injective pairOfFin9 := by
  intro a b h
  have h1 := congrArg (fun x : Fin 3 × Fin 3 ↦ x.1.1) h
  have h2 := congrArg (fun x : Fin 3 × Fin 3 ↦ x.2.1) h
  dsimp [pairOfFin9] at h1 h2
  exact Fin.ext (by omega)

/-- **Upper bound `bp_f(D ⊗ D) ≤ 6`** via the paper's explicit `12`-biclique decomposition
(`main.tex:438-596`), each biclique weighted by `1 / 2`. -/
theorem domino_kronecker_self_le_six :
    fracBicliquePartitionNum (dominoMatrix ⊗ₖ dominoMatrix) ≤ 6 := by
  classical
  have hvalid : ∀ rc ∈ d2BicList,
      rc.1 ≠ [] ∧ rc.2 ≠ [] ∧ ∀ p ∈ rc.1, ∀ q ∈ rc.2, d2IsEdgeBool p q = true := by
    have h := List.all_eq_true.mp d2BicList_valid
    intro rc hrc
    have h1 := h rc hrc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  let toBic : (rc : List (Fin 9) × List (Fin 9)) → rc ∈ d2BicList →
      Biclique (dominoMatrix ⊗ₖ dominoMatrix) := fun rc hrc ↦
    mkD2Biclique rc.1 rc.2
      (by
        obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil (hvalid rc hrc).1
        exact ⟨pairOfFin9 a, List.mem_toFinset.mpr (List.mem_map_of_mem (hl ▸ List.mem_cons_self))⟩)
      (by
        obtain ⟨b, l, hl⟩ := List.exists_cons_of_ne_nil (hvalid rc hrc).2.1
        exact ⟨pairOfFin9 b, List.mem_toFinset.mpr (List.mem_map_of_mem (hl ▸ List.mem_cons_self))⟩)
      (fun p hp q hq ↦ by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
        exact (d2IsEdgeBool_eq_true_iff a b).mp ((hvalid rc hrc).2.2 a ha b hb))
  let w : Biclique (dominoMatrix ⊗ₖ dominoMatrix) →₀ ℝ :=
    (d2BicList.attach.map fun rc ↦ Finsupp.single (toBic rc.1 rc.2) (1 / 2 : ℝ)).sum
  have hlist_nonneg : ∀ (l : List (Biclique (dominoMatrix ⊗ₖ dominoMatrix) →₀ ℝ)),
      (∀ f ∈ l, ∀ B, 0 ≤ f B) → ∀ B, 0 ≤ l.sum B := by
    intro l
    induction l with
    | nil => intro _ B; simp
    | cons f t ih =>
      intro hf B
      rw [List.sum_cons, Finsupp.add_apply]
      exact add_nonneg (hf f List.mem_cons_self B)
        (ih (fun g hg ↦ hf g (List.mem_cons_of_mem f hg)) B)
  have hlist_total : ∀ (l : List (Biclique (dominoMatrix ⊗ₖ dominoMatrix) →₀ ℝ)),
      totalWeight l.sum = (l.map totalWeight).sum := by
    intro l
    induction l with
    | nil => simp
    | cons f t ih => rw [List.sum_cons, List.map_cons, List.sum_cons, totalWeight_add, ih]
  have hlist_edge : ∀ (l : List (Biclique (dominoMatrix ⊗ₖ dominoMatrix) →₀ ℝ)) p q,
      edgeWeight l.sum p q = (l.map fun f ↦ edgeWeight f p q).sum := by
    intro l p q
    induction l with
    | nil => simp
    | cons f t ih => rw [List.sum_cons, List.map_cons, List.sum_cons, edgeWeight_add, ih]
  have hw : IsFracBicliquePartition (dominoMatrix ⊗ₖ dominoMatrix) w := by
    rw [isFracBicliquePartition_iff]
    refine ⟨?_, ?_⟩
    · refine hlist_nonneg _ ?_
      intro f hf B
      obtain ⟨rc, _, rfl⟩ := List.mem_map.mp hf
      rw [Finsupp.single_apply]
      split_ifs <;> norm_num
    · intro p q hpq
      obtain ⟨kp, rfl⟩ := fin9_equiv_prod p
      obtain ⟨kq, rfl⟩ := fin9_equiv_prod q
      have hedge : d2IsEdgeBool kp kq = true := (d2IsEdgeBool_eq_true_iff kp kq).mpr hpq
      have hcnt : d2BicList.countP (fun rc ↦ kp ∈ rc.1 && kq ∈ rc.2) = 2 := by
        have h := List.all_eq_true.mp d2BicList_covers_twice kp (List.mem_finRange kp)
        have h2 := List.all_eq_true.mp h kq (List.mem_finRange kq)
        simpa [hedge] using h2
      rw [hlist_edge, List.map_map]
      simp only [Function.comp_def]
      have hmap_eq :
          (d2BicList.attach.map (fun rc ↦
              edgeWeight (Finsupp.single (toBic rc.1 rc.2) (1 / 2 : ℝ))
                (pairOfFin9 kp) (pairOfFin9 kq))) =
          d2BicList.map (fun rc ↦ if (kp ∈ rc.1 && kq ∈ rc.2) then (1 / 2 : ℝ) else 0) := by
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        simp only [List.getElem_map, edgeWeight_single]
        set x := d2BicList.attach[i]'(by simpa using hi)
        have hx : x.1 = d2BicList[i]'(by simpa using hi) := by simp [x]
        rw [← hx]
        have hmem_iff : (toBic x.1 x.2).Contains (pairOfFin9 kp) (pairOfFin9 kq) ↔
            (kp ∈ x.1.1 && kq ∈ x.1.2) = true := by
          simp only [Biclique.contains_iff, toBic, mkD2Biclique, List.mem_toFinset, List.mem_map,
            Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩
            rw [pairOfFin9_injective hae] at ha
            rw [pairOfFin9_injective hbe] at hb
            exact ⟨ha, hb⟩
          · rintro ⟨ha, hb⟩
            exact ⟨⟨kp, ha, rfl⟩, ⟨kq, hb, rfl⟩⟩
        by_cases hc : (kp ∈ x.1.1 && kq ∈ x.1.2) = true
        · rw [(toBic x.1 x.2).toMatrix_apply_of_contains (hmem_iff.mpr hc), mul_one]
          simp [hc]
        · rw [(toBic x.1 x.2).toMatrix_apply_of_not_contains (fun h ↦ hc (hmem_iff.mp h)),
            mul_zero]
          simp [hc]
      rw [hmap_eq]
      have hsum_ite : ∀ (l : List (List (Fin 9) × List (Fin 9)))
          (P : List (Fin 9) × List (Fin 9) → Bool),
          (l.map fun x ↦ if P x = true then (1 / 2 : ℝ) else 0).sum =
            (l.countP P : ℝ) * (1 / 2) := by
        intro l P
        induction l with
        | nil => simp
        | cons a t ih =>
          rw [List.map_cons, List.sum_cons, List.countP_cons, ih]
          cases hPa : P a
          · simp
          · simp; ring
      rw [hsum_ite, hcnt]
      norm_num
  have htot : totalWeight w = 6 := by
    rw [hlist_total, List.map_map]
    simp only [Function.comp_def]
    have hconst : (d2BicList.attach.map (fun rc ↦
        totalWeight (Finsupp.single (toBic rc.1 rc.2) (1 / 2 : ℝ)))) =
        List.replicate d2BicList.length (1 / 2 : ℝ) := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp [totalWeight_single]
    rw [hconst, List.sum_replicate]
    have hlen : d2BicList.length = 12 := by decide
    rw [hlen]
    norm_num
  exact htot ▸ hw.fracBicliquePartitionNum_le

private def cornerC (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 1 else 0

private def signS (i j : Fin 3) : ℝ :=
  if i = 1 ∧ j = 1 then -1
  else if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then 1
  else 0

private theorem sum_signS_le_one_of_dominoMax01 {R C : Finset (Fin 3)}
    (h : (R ⊆ dominoMax0.rows ∧ C ⊆ dominoMax0.cols) ∨
      (R ⊆ dominoMax1.rows ∧ C ⊆ dominoMax1.cols)) :
    ∑ i ∈ R, ∑ j ∈ C, signS i j ≤ 1 := by
  have hsum : ∑ i ∈ R, ∑ j ∈ C, signS i j =
      ∑ i : Fin 3, ∑ j : Fin 3, if i ∈ R ∧ j ∈ C then signS i j else 0 := by
    rw [← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (R ×ˢ C))]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_product] at hp; simp [hp.1, hp.2]
    · intro p _ hp
      have hnot : ¬ (p.1 ∈ R ∧ p.2 ∈ C) := fun h' ↦ hp (Finset.mem_product.mpr h')
      simp [hnot]
  rw [hsum]
  simp only [Fin.sum_univ_three, signS]
  rcases h with ⟨hR, hC⟩ | ⟨hR, hC⟩
  · have hr2 : (2 : Fin 3) ∉ R := fun hx ↦ by have := hR hx; simp [dominoMax0] at this
    have hc2 : (2 : Fin 3) ∉ C := fun hx ↦ by have := hC hx; simp [dominoMax0] at this
    by_cases r0 : (0 : Fin 3) ∈ R <;> by_cases r1 : (1 : Fin 3) ∈ R <;>
      by_cases c0 : (0 : Fin 3) ∈ C <;> by_cases c1 : (1 : Fin 3) ∈ C <;>
      simp [r0, r1, hr2, c0, c1, hc2]
  · have hr0 : (0 : Fin 3) ∉ R := fun hx ↦ by have := hR hx; simp [dominoMax1] at this
    have hc0 : (0 : Fin 3) ∉ C := fun hx ↦ by have := hC hx; simp [dominoMax1] at this
    by_cases r1 : (1 : Fin 3) ∈ R <;> by_cases r2 : (2 : Fin 3) ∈ R <;>
      by_cases c1 : (1 : Fin 3) ∈ C <;> by_cases c2 : (2 : Fin 3) ∈ C <;>
      simp [hr0, r1, r2, hc0, c1, c2]

private theorem sum_signS_le_two (R C : Finset (Fin 3))
    (h : (R ⊆ dominoMax2.rows ∧ C ⊆ dominoMax2.cols) ∨
      (R ⊆ dominoMax3.rows ∧ C ⊆ dominoMax3.cols)) :
    ∑ i ∈ R, ∑ j ∈ C, signS i j ≤ 2 := by
  have hsum : ∑ i ∈ R, ∑ j ∈ C, signS i j =
      ∑ i : Fin 3, ∑ j : Fin 3, if i ∈ R ∧ j ∈ C then signS i j else 0 := by
    rw [← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (R ×ˢ C))]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_product] at hp; simp [hp.1, hp.2]
    · intro p _ hp
      have hnot : ¬ (p.1 ∈ R ∧ p.2 ∈ C) := fun h' ↦ hp (Finset.mem_product.mpr h')
      simp [hnot]
  rw [hsum]
  simp only [Fin.sum_univ_three, signS]
  rcases h with ⟨_, hC⟩ | ⟨hR, _⟩
  · have hc0 : (0 : Fin 3) ∉ C := fun hx ↦ by have := hC hx; simp [dominoMax2] at this
    have hc2 : (2 : Fin 3) ∉ C := fun hx ↦ by have := hC hx; simp [dominoMax2] at this
    by_cases r0 : (0 : Fin 3) ∈ R <;> by_cases r1 : (1 : Fin 3) ∈ R <;>
      by_cases r2 : (2 : Fin 3) ∈ R <;> by_cases c1 : (1 : Fin 3) ∈ C <;>
      simp [r0, r1, r2, hc0, c1, hc2] <;> norm_num
  · have hr0 : (0 : Fin 3) ∉ R := fun hx ↦ by have := hR hx; simp [dominoMax3] at this
    have hr2 : (2 : Fin 3) ∉ R := fun hx ↦ by have := hR hx; simp [dominoMax3] at this
    by_cases r1 : (1 : Fin 3) ∈ R <;> by_cases c0 : (0 : Fin 3) ∈ C <;>
      by_cases c1 : (1 : Fin 3) ∈ C <;> by_cases c2 : (2 : Fin 3) ∈ C <;>
      simp [hr0, r1, hr2, c0, c1, c2] <;> norm_num

private theorem sum_cornerC_signS_bound (R C : Finset (Fin 3 × Fin 3))
    {M₁ M₂ : Biclique dominoMatrix}
    (h1 : R.image Prod.fst ⊆ M₁.rows ∧ C.image Prod.fst ⊆ M₁.cols)
    (h2 : R.image Prod.snd ⊆ M₂.rows ∧ C.image Prod.snd ⊆ M₂.cols) :
    (M₁ = dominoMax2 ∨ M₁ = dominoMax3 →
      ∑ p ∈ R, ∑ q ∈ C, cornerC p.1 q.1 * signS p.2 q.2 = 0) ∧
    ((M₁ = dominoMax0 ∨ M₁ = dominoMax1) → (M₂ = dominoMax0 ∨ M₂ = dominoMax1) →
      ∑ p ∈ R, ∑ q ∈ C, cornerC p.1 q.1 * signS p.2 q.2 ≤ 1) ∧
    ((M₁ = dominoMax0 ∨ M₁ = dominoMax1) → (M₂ = dominoMax2 ∨ M₂ = dominoMax3) →
      ∑ p ∈ R, ∑ q ∈ C, cornerC p.1 q.1 * signS p.2 q.2 ≤ 2) := by
  classical
  have hslice : ∀ c : Fin 3,
      ∑ p ∈ R.filter (·.1 = c), ∑ q ∈ C.filter (·.1 = c), signS p.2 q.2 =
        ∑ i ∈ (R.filter (·.1 = c)).image Prod.snd,
          ∑ j ∈ (C.filter (·.1 = c)).image Prod.snd, signS i j := by
    intro c
    rw [Finset.sum_image (by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_image (by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) hab)]
  have hsub2 : ∀ c : Fin 3,
      (R.filter (·.1 = c)).image Prod.snd ⊆ M₂.rows ∧
        (C.filter (·.1 = c)).image Prod.snd ⊆ M₂.cols := fun c ↦
    ⟨(Finset.image_subset_image (Finset.filter_subset _ _)).trans h2.1,
     (Finset.image_subset_image (Finset.filter_subset _ _)).trans h2.2⟩
  have hzero_c : ∀ p ∈ R, ∀ q ∈ C, (M₁ = dominoMax2 ∨ M₁ = dominoMax3) → cornerC p.1 q.1 = 0 := by
    intro p hp q hq hM₁
    have hp1 : p.1 ∈ M₁.rows := h1.1 (Finset.mem_image_of_mem Prod.fst hp)
    have hq1 : q.1 ∈ M₁.cols := h1.2 (Finset.mem_image_of_mem Prod.fst hq)
    rcases hM₁ with rfl | rfl
    · have hq1' : q.1 = 1 := by simpa [dominoMax2] using hq1
      simp [cornerC, hq1']
    · have hp1' : p.1 = 1 := by simpa [dominoMax3] using hp1
      simp [cornerC, hp1']
  have hred01 : ∀ (c : Fin 3),
      (∀ p ∈ R, ∀ q ∈ C, cornerC p.1 q.1 = if p.1 = c ∧ q.1 = c then 1 else 0) →
      ∑ p ∈ R, ∑ q ∈ C, cornerC p.1 q.1 * signS p.2 q.2 =
        ∑ i ∈ (R.filter (·.1 = c)).image Prod.snd,
          ∑ j ∈ (C.filter (·.1 = c)).image Prod.snd, signS i j := by
    intro c hc
    rw [← hslice c]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.sum_filter]
    by_cases hp1 : p.1 = c
    · simp only [hp1, ↓reduceIte]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hcp := hc p hp q hq
      rw [hp1] at hcp
      rw [hcp]
      by_cases hq1 : q.1 = c <;> simp [hq1]
    · simp only [hp1, ↓reduceIte]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [hc p hp q hq]
      simp [hp1]
  have hc01 : (M₁ = dominoMax0 ∨ M₁ = dominoMax1) →
      ∃ c : Fin 3, ∀ p ∈ R, ∀ q ∈ C, cornerC p.1 q.1 = if p.1 = c ∧ q.1 = c then 1 else 0 := by
    rintro (rfl | rfl)
    · refine ⟨0, fun p hp q hq ↦ ?_⟩
      have hp1 := h1.1 (Finset.mem_image_of_mem Prod.fst hp)
      have hq1 := h1.2 (Finset.mem_image_of_mem Prod.fst hq)
      have hpne2 : p.1 ≠ 2 := fun h ↦ by rw [h] at hp1; simp [dominoMax0] at hp1
      simp [cornerC, hpne2]
    · refine ⟨2, fun p hp q hq ↦ ?_⟩
      have hp1 := h1.1 (Finset.mem_image_of_mem Prod.fst hp)
      have hq1 := h1.2 (Finset.mem_image_of_mem Prod.fst hq)
      have hpne0 : p.1 ≠ 0 := fun h ↦ by rw [h] at hp1; simp [dominoMax1] at hp1
      simp [cornerC, hpne0]
  refine ⟨fun hM₁ ↦ Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ by
      rw [hzero_c p hp q hq hM₁, zero_mul],
    fun hM₁ hM₂ ↦ ?_, fun hM₁ hM₂ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hc01 hM₁
    rw [hred01 c hc]
    refine sum_signS_le_one_of_dominoMax01 ?_
    rcases hM₂ with rfl | rfl
    · exact Or.inl (hsub2 c)
    · exact Or.inr (hsub2 c)
  · obtain ⟨c, hc⟩ := hc01 hM₁
    rw [hred01 c hc]
    refine sum_signS_le_two _ _ ?_
    rcases hM₂ with rfl | rfl
    · exact Or.inl (hsub2 c)
    · exact Or.inr (hsub2 c)

/-- **Dual lower bound `6 ≤ bp_f(D ⊗ D)`** (`main.tex:596`): certified by the explicit dual
matrix `Y* = (1 / 2) · (C ⊗ S + S ⊗ C)`. -/
theorem domino_kronecker_self_ge_six :
    (6 : ℝ) ≤ fracBicliquePartitionNum (dominoMatrix ⊗ₖ dominoMatrix) := by
  classical
  let y : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → ℝ := fun p q ↦
    (cornerC p.1 q.1 * signS p.2 q.2 + signS p.1 q.1 * cornerC p.2 q.2) / 2
  have hy : ∀ B : Biclique (dominoMatrix ⊗ₖ dominoMatrix),
      ∑ p ∈ B.rows, ∑ q ∈ B.cols, y p q ≤ 1 := by
    intro B
    let B₁ : Biclique dominoMatrix :=
      { rows := B.rows.image Prod.fst
        cols := B.cols.image Prod.fst
        rows_nonempty := B.rows_nonempty.image _
        cols_nonempty := B.cols_nonempty.image _
        all_ones := fun i₁ hi₁ j₁ hj₁ ↦ by
          obtain ⟨⟨_, i₂⟩, hi, rfl⟩ := Finset.mem_image.mp hi₁
          obtain ⟨⟨_, j₂⟩, hj, rfl⟩ := Finset.mem_image.mp hj₁
          exact ((mul_eq_one_iff_of_isZeroOne (dominoMatrix_isZeroOne.apply _ _)
            (dominoMatrix_isZeroOne.apply _ _)).mp (B.all_ones hi hj)).1 }
    let B₂ : Biclique dominoMatrix :=
      { rows := B.rows.image Prod.snd
        cols := B.cols.image Prod.snd
        rows_nonempty := B.rows_nonempty.image _
        cols_nonempty := B.cols_nonempty.image _
        all_ones := fun i₂ hi₂ j₂ hj₂ ↦ by
          obtain ⟨⟨i₁, _⟩, hi, rfl⟩ := Finset.mem_image.mp hi₂
          obtain ⟨⟨j₁, _⟩, hj, rfl⟩ := Finset.mem_image.mp hj₂
          exact ((mul_eq_one_iff_of_isZeroOne (dominoMatrix_isZeroOne.apply _ _)
            (dominoMatrix_isZeroOne.apply _ _)).mp (B.all_ones hi hj)).2 }
    have hsplit : ∑ p ∈ B.rows, ∑ q ∈ B.cols, y p q =
        ((∑ p ∈ B.rows, ∑ q ∈ B.cols, cornerC p.1 q.1 * signS p.2 q.2) +
         (∑ p ∈ B.rows, ∑ q ∈ B.cols, signS p.1 q.1 * cornerC p.2 q.2)) / 2 := by
      simp only [y, add_div, Finset.sum_add_distrib]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hsplit]
    have hswap : ∑ p ∈ B.rows, ∑ q ∈ B.cols, signS p.1 q.1 * cornerC p.2 q.2 =
        ∑ p ∈ B.rows.image Prod.swap, ∑ q ∈ B.cols.image Prod.swap,
          cornerC p.1 q.1 * signS p.2 q.2 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [mul_comm]
    have hM1 : ∃ M₁ : Biclique dominoMatrix,
        (M₁ = dominoMax0 ∨ M₁ = dominoMax1 ∨ M₁ = dominoMax2 ∨ M₁ = dominoMax3) ∧ B₁ ≤ M₁ := by
      rcases domino_biclique_le_maximal B₁ with h | h | h | h
      · exact ⟨dominoMax0, Or.inl rfl, h⟩
      · exact ⟨dominoMax1, Or.inr (Or.inl rfl), h⟩
      · exact ⟨dominoMax2, Or.inr (Or.inr (Or.inl rfl)), h⟩
      · exact ⟨dominoMax3, Or.inr (Or.inr (Or.inr rfl)), h⟩
    have hM2 : ∃ M₂ : Biclique dominoMatrix,
        (M₂ = dominoMax0 ∨ M₂ = dominoMax1 ∨ M₂ = dominoMax2 ∨ M₂ = dominoMax3) ∧ B₂ ≤ M₂ := by
      rcases domino_biclique_le_maximal B₂ with h | h | h | h
      · exact ⟨dominoMax0, Or.inl rfl, h⟩
      · exact ⟨dominoMax1, Or.inr (Or.inl rfl), h⟩
      · exact ⟨dominoMax2, Or.inr (Or.inr (Or.inl rfl)), h⟩
      · exact ⟨dominoMax3, Or.inr (Or.inr (Or.inr rfl)), h⟩
    obtain ⟨M₁, hM₁_cls, hB₁M₁⟩ := hM1
    obtain ⟨M₂, hM₂_cls, hB₂M₂⟩ := hM2
    have hsub₁ : B.rows.image Prod.fst ⊆ M₁.rows ∧ B.cols.image Prod.fst ⊆ M₁.cols :=
      Biclique.le_iff.mp hB₁M₁
    have hsub₂ : B.rows.image Prod.snd ⊆ M₂.rows ∧ B.cols.image Prod.snd ⊆ M₂.cols :=
      Biclique.le_iff.mp hB₂M₂
    have hsub₁_swap : (B.rows.image Prod.swap).image Prod.fst ⊆ M₂.rows ∧
        (B.cols.image Prod.swap).image Prod.fst ⊆ M₂.cols := by
      simpa [Finset.image_image, Function.comp_def] using hsub₂
    have hsub₂_swap : (B.rows.image Prod.swap).image Prod.snd ⊆ M₁.rows ∧
        (B.cols.image Prod.swap).image Prod.snd ⊆ M₁.cols := by
      simpa [Finset.image_image, Function.comp_def] using hsub₁
    have hterm1 := sum_cornerC_signS_bound B.rows B.cols hsub₁ hsub₂
    have hterm2 := sum_cornerC_signS_bound (B.rows.image Prod.swap) (B.cols.image Prod.swap)
      hsub₁_swap hsub₂_swap
    rw [hswap]
    have h1_01_or_23 :
        (M₁ = dominoMax0 ∨ M₁ = dominoMax1) ∨ (M₁ = dominoMax2 ∨ M₁ = dominoMax3) := by
      rcases hM₁_cls with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have h2_01_or_23 :
        (M₂ = dominoMax0 ∨ M₂ = dominoMax1) ∨ (M₂ = dominoMax2 ∨ M₂ = dominoMax3) := by
      rcases hM₂_cls with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    rcases h1_01_or_23 with h1a | h1b <;> rcases h2_01_or_23 with h2a | h2b
    · linarith [hterm1.2.1 h1a h2a, hterm2.2.1 h2a h1a]
    · linarith [hterm1.2.2 h1a h2b, hterm2.1 h2b]
    · linarith [hterm1.1 h1b, hterm2.2.2 h2a h1b]
    · linarith [hterm1.1 h1b, hterm2.1 h2b]
  have hbound := le_fracBicliquePartitionNum_of_dual y hy
  refine le_trans ?_ hbound
  rw [dualObjective_eq_sum]
  have hsumC : (∑ i : Fin 3, ∑ j : Fin 3, if dominoMatrix i j = 1 then cornerC i j else 0) = 2 := by
    simp only [Fin.sum_univ_three, dominoMatrix_apply, cornerC]
    norm_num
  have hsumS : (∑ i : Fin 3, ∑ j : Fin 3, if dominoMatrix i j = 1 then signS i j else 0) = 3 := by
    simp only [Fin.sum_univ_three, dominoMatrix_apply, signS]
    norm_num
  have hfact : ∀ f g : Fin 3 → Fin 3 → ℝ,
      (∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
        if (dominoMatrix ⊗ₖ dominoMatrix) p q = 1 then f p.1 q.1 * g p.2 q.2 else 0) =
      (∑ i : Fin 3, ∑ j : Fin 3, if dominoMatrix i j = 1 then f i j else 0) *
        (∑ a : Fin 3, ∑ b : Fin 3, if dominoMatrix a b = 1 then g a b else 0) := by
    intro f g
    simp only [Fintype.sum_prod_type]
    calc ∑ i : Fin 3, ∑ a : Fin 3, ∑ j : Fin 3, ∑ b : Fin 3,
            (if (dominoMatrix ⊗ₖ dominoMatrix) (i, a) (j, b) = 1 then f i j * g a b else 0)
        = ∑ i : Fin 3, ∑ a : Fin 3, ∑ j : Fin 3, ∑ b : Fin 3,
            (if dominoMatrix i j = 1 then f i j else 0) *
              (if dominoMatrix a b = 1 then g a b else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          have hiff : (dominoMatrix ⊗ₖ dominoMatrix) (i, a) (j, b) = 1 ↔
              dominoMatrix i j = 1 ∧ dominoMatrix a b = 1 := by
            rw [Matrix.kroneckerMap_apply]
            exact mul_eq_one_iff_of_isZeroOne (dominoMatrix_isZeroOne.apply i j)
              (dominoMatrix_isZeroOne.apply a b)
          by_cases h1 : dominoMatrix i j = 1 <;> by_cases h2 : dominoMatrix a b = 1
          · have h12 : (dominoMatrix ⊗ₖ dominoMatrix) (i, a) (j, b) = 1 := hiff.mpr ⟨h1, h2⟩
            simp only [h1, h2, h12, ↓reduceIte]
          · have h12 : ¬ (dominoMatrix ⊗ₖ dominoMatrix) (i, a) (j, b) = 1 :=
              fun h ↦ h2 (hiff.mp h).2
            simp only [h1, h2, h12, ↓reduceIte, mul_zero]
          · have h12 : ¬ (dominoMatrix ⊗ₖ dominoMatrix) (i, a) (j, b) = 1 :=
              fun h ↦ h1 (hiff.mp h).1
            simp only [h1, h2, h12, ↓reduceIte, zero_mul]
          · have h12 : ¬ (dominoMatrix ⊗ₖ dominoMatrix) (i, a) (j, b) = 1 :=
              fun h ↦ h1 (hiff.mp h).1
            simp only [h1, h2, h12, ↓reduceIte, zero_mul]
      _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            (if dominoMatrix i j = 1 then f i j else 0) *
              (if dominoMatrix a b = 1 then g a b else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = (∑ i : Fin 3, ∑ j : Fin 3, if dominoMatrix i j = 1 then f i j else 0) *
            (∑ a : Fin 3, ∑ b : Fin 3, if dominoMatrix a b = 1 then g a b else 0) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hval :
      (∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
        if (dominoMatrix ⊗ₖ dominoMatrix) p q = 1 then y p q else 0) = 6 := by
    have hsplit_obj :
        (∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          if (dominoMatrix ⊗ₖ dominoMatrix) p q = 1 then y p q else 0) =
        ((∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          if (dominoMatrix ⊗ₖ dominoMatrix) p q = 1 then cornerC p.1 q.1 * signS p.2 q.2 else 0) +
         (∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
          if (dominoMatrix ⊗ₖ dominoMatrix) p q = 1 then signS p.1 q.1 * cornerC p.2 q.2 else 0)) /
          2 := by
      have hite : ∀ p q : Fin 3 × Fin 3,
          (if (dominoMatrix ⊗ₖ dominoMatrix) p q = 1 then y p q else 0) =
          (if (dominoMatrix ⊗ₖ dominoMatrix) p q = 1 then cornerC p.1 q.1 * signS p.2 q.2 else 0) *
              (2 : ℝ)⁻¹ +
          (if (dominoMatrix ⊗ₖ dominoMatrix) p q = 1 then signS p.1 q.1 * cornerC p.2 q.2 else 0) *
              (2 : ℝ)⁻¹ := fun p q ↦ by
        by_cases h : (dominoMatrix ⊗ₖ dominoMatrix) p q = 1
        · simp only [h, ↓reduceIte, y]; ring
        · simp only [h, ↓reduceIte, zero_mul, add_zero]
      simp_rw [hite, Finset.sum_add_distrib, ← Finset.sum_mul, ← add_mul, div_eq_mul_inv]
    rw [hsplit_obj, hfact cornerC signS, hfact signS cornerC, hsumC, hsumS]
    norm_num
  exact hval.ge

/-- **Exact fractional biclique partition number of `D ⊗ D`** (`main.tex:596`):
`bp_f(D ⊗ D) = 6`. -/
theorem domino_kronecker_self_eq_six :
    fracBicliquePartitionNum (dominoMatrix ⊗ₖ dominoMatrix) = 6 :=
  le_antisymm domino_kronecker_self_le_six domino_kronecker_self_ge_six

/-- **Disproof of multiplicativity of fractional binary rank** (`main.tex:159, 432, 596`):
`bp_f(D ⊗ D) = 6 < 25 / 4 = bp_f(D) · bp_f(D)`. -/
theorem fracBicliquePartitionNum_not_multiplicative :
    fracBicliquePartitionNum (dominoMatrix ⊗ₖ dominoMatrix) <
      fracBicliquePartitionNum dominoMatrix * fracBicliquePartitionNum dominoMatrix := by
  rw [domino_kronecker_self_eq_six, domino_fracBicliquePartitionNum]
  norm_num

/-- **Strict separation `bp_f^\infty(D) < bp_f(D) < bp(D)`** (`main.tex:600, 610`). -/
theorem domino_strict_separation :
    asympFracBicliquePartitionNum dominoMatrix < fracBicliquePartitionNum dominoMatrix ∧
      fracBicliquePartitionNum dominoMatrix < (bicliquePartitionNum dominoMatrix : ℝ) := by
  refine ⟨?_, ?_⟩
  · have h2 := asympFracBicliquePartitionNum_le_rpow dominoMatrix_isZeroOne (k := 2) (by decide)
    rw [fracBicliquePartitionNum_kroneckerPow_two, domino_kronecker_self_eq_six] at h2
    rw [domino_fracBicliquePartitionNum]
    have hlt : (6 : ℝ) ^ ((2 : ℕ) : ℝ)⁻¹ < 5 / 2 := by
      have hsq : (6 : ℝ) < (5 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
      calc (6 : ℝ) ^ ((2 : ℕ) : ℝ)⁻¹
          < ((5 / 2 : ℝ) ^ (2 : ℕ)) ^ ((2 : ℕ) : ℝ)⁻¹ :=
            Real.rpow_lt_rpow (by norm_num) hsq (by norm_num)
        _ = 5 / 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
    exact h2.trans_lt hlt
  · rw [domino_fracBicliquePartitionNum, domino_bicliquePartitionNum]
    norm_num

end DominoSquare

/-! ### 4. Strictness Witness on the Crown Graph `\overline{I}_5` -/

section CrownGraph

/-- Exact isolation number of the `5 × 5` Crown graph `\overline{I}_5`: `i(\overline{I}_5) = 3`
(`main.tex:610`). -/
theorem crown_isolationNum : isolationNum crownMatrix = 3 := by
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_isIsolationSet_eq_isolationNum crownMatrix
    rw [← hcard]
    have hne_diag : ∀ p ∈ S, p.1 ≠ p.2 := fun p hp heq ↦ by
      have h1 := hS.apply_eq_one hp
      simp [crownMatrix_apply, heq] at h1
    have hadj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → p₁.1 = p₂.2 ∨ p₂.1 = p₁.2 := by
      intro p₁ hp₁ p₂ hp₂ hne
      rcases hS.off_diag_zero hp₁ hp₂ hne with h0 | h0
      · left; by_contra h; simp [crownMatrix_apply, h] at h0
      · right; by_contra h; simp [crownMatrix_apply, h] at h0
    have hinj1 : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.1 = p₂.1 → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ hfst
      by_contra hne
      rcases hadj p₁ hp₁ p₂ hp₂ hne with h | h
      · exact hne_diag p₂ hp₂ (hfst.symm.trans h)
      · exact hne_diag p₁ hp₁ (hfst.trans h)
    have hinj2 : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁.2 = p₂.2 → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ hsnd
      by_contra hne
      rcases hadj p₁ hp₁ p₂ hp₂ hne with h | h
      · exact hne_diag p₁ hp₁ (h.trans hsnd.symm)
      · exact hne_diag p₂ hp₂ (h.trans hsnd)
    by_contra hgt
    have h4 : 4 ≤ S.card := by omega
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    let T := S.erase p₀
    have hT3 : 3 ≤ T.card := by
      rw [Finset.card_erase_of_mem hp₀]; omega
    -- Each `q ∈ T` must satisfy `q.2 = p₀.1` or `q.1 = p₀.2`.
    -- By injectivity of `Prod.fst` and `Prod.snd` on `S`, at most one `q ∈ T` satisfies each!
    let T₁ := T.filter (fun q ↦ q.2 = p₀.1)
    let T₂ := T.filter (fun q ↦ q.1 = p₀.2)
    have hT_sub : T ⊆ T₁ ∪ T₂ := by
      intro q hq
      have hqS : q ∈ S := Finset.mem_of_mem_erase hq
      have hqne : p₀ ≠ q := (Finset.ne_of_mem_erase hq).symm
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hadj p₀ hp₀ q hqS hqne with h | h
      · exact Or.inl ⟨hq, h.symm⟩
      · exact Or.inr ⟨hq, h⟩
    have hT1_le : T₁.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      rw [Finset.mem_filter] at ha hb
      exact hinj2 a (Finset.mem_of_mem_erase ha.1) b (Finset.mem_of_mem_erase hb.1)
        (ha.2.trans hb.2.symm)
    have hT2_le : T₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      rw [Finset.mem_filter] at ha hb
      exact hinj1 a (Finset.mem_of_mem_erase ha.1) b (Finset.mem_of_mem_erase hb.1)
        (ha.2.trans hb.2.symm)
    have hT_le2 : T.card ≤ 2 :=
      (Finset.card_le_card hT_sub).trans ((Finset.card_union_le T₁ T₂).trans (by omega))
    omega
  · let S : Finset (Fin 5 × Fin 5) := {(0, 1), (1, 2), (2, 0)}
    have hS : IsIsolationSet crownMatrix S := by
      rw [isIsolationSet_iff]
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> simp [crownMatrix_apply]
      · intro p₁ hp₁ p₂ hp₂ hne
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
        rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl
        · exact absurd rfl hne
        · right; simp [crownMatrix_apply]
        · left; simp [crownMatrix_apply]
        · left; simp [crownMatrix_apply]
        · exact absurd rfl hne
        · right; simp [crownMatrix_apply]
        · right; simp [crownMatrix_apply]
        · left; simp [crownMatrix_apply]
        · exact absurd rfl hne
    have hcard : S.card = 3 := by decide
    exact hcard ▸ hS.card_le_isolationNum

/-- Exact fractional biclique cover number of `\overline{I}_5`: `bc_f(\overline{I}_5) = 10 / 3`
(`main.tex:610`). -/
theorem crown_fracBicliqueCoverNum : fracBicliqueCoverNum crownMatrix = 10 / 3 := by
  classical
  apply le_antisymm
  · let pairs : Finset (Finset (Fin 5)) := Finset.univ.powersetCard 2
    let mkCrownBic : ∀ U ∈ pairs, Biclique crownMatrix := fun U hU ↦
      { rows := U
        cols := Uᶜ
        rows_nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hU).2]; decide)
        cols_nonempty := Finset.card_pos.mp (by
          rw [Finset.card_compl, (Finset.mem_powersetCard.mp hU).2, Fintype.card_fin]; decide)
        all_ones := fun i hi j hj ↦ by
          have hne : i ≠ j := fun h ↦ (Finset.mem_compl.mp hj) (h ▸ hi)
          simp [crownMatrix_apply, hne] }
    let w : Biclique crownMatrix →₀ ℝ :=
      ∑ U ∈ pairs.attach, Finsupp.single (mkCrownBic U.1 U.2) (1 / 3 : ℝ)
    have hw : IsFracBicliqueCover crownMatrix w := by
      rw [isFracBicliqueCover_iff]
      refine ⟨fun B ↦ ?_, fun i j hij ↦ ?_⟩
      · dsimp only [w]
        induction pairs.attach using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finsupp.add_apply]
          refine add_nonneg ?_ ih
          rw [Finsupp.single_apply]
          split_ifs <;> norm_num
      · have hne : i ≠ j := fun h ↦ by simp [crownMatrix_apply, h] at hij
        rw [edgeWeight_finset_sum]
        have hsum :
            ∑ U ∈ pairs.attach,
              edgeWeight (Finsupp.single (mkCrownBic U.1 U.2) (1 / 3 : ℝ)) i j =
            (((pairs.filter fun U ↦ i ∈ U ∧ j ∉ U).card : ℝ)) * (1 / 3) := by
          calc ∑ U ∈ pairs.attach,
                edgeWeight (Finsupp.single (mkCrownBic U.1 U.2) (1 / 3 : ℝ)) i j
              = ∑ U ∈ pairs.attach, if i ∈ U.1 ∧ j ∉ U.1 then (1 / 3 : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun U _ ↦ ?_
                rw [edgeWeight_single]
                by_cases hc : i ∈ U.1 ∧ j ∉ U.1
                · rw [(mkCrownBic U.1 U.2).toMatrix_apply_of_contains
                    (Biclique.contains_of_mem hc.1 (Finset.mem_compl.mpr hc.2)), mul_one]
                  simp [hc]
                · rw [(mkCrownBic U.1 U.2).toMatrix_apply_of_not_contains
                    (fun h ↦ hc ⟨h.mem_rows, Finset.mem_compl.mp h.mem_cols⟩), mul_zero]
                  simp [hc]
            _ = ∑ U ∈ pairs, if i ∈ U ∧ j ∉ U then (1 / 3 : ℝ) else 0 :=
                Finset.sum_attach pairs (fun U ↦ if i ∈ U ∧ j ∉ U then (1 / 3 : ℝ) else 0)
            _ = (((pairs.filter fun U ↦ i ∈ U ∧ j ∉ U).card : ℝ)) * (1 / 3) := by
                rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        rw [hsum]
        have hcard3 : (pairs.filter fun U ↦ i ∈ U ∧ j ∉ U).card = 3 := by
          fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide
        rw [hcard3]
        norm_num
    calc fracBicliqueCoverNum crownMatrix
        ≤ totalWeight w := hw.fracBicliqueCoverNum_le
      _ = (pairs.card : ℝ) * (1 / 3) := by
          rw [totalWeight_finset_sum]
          simp only [totalWeight_single, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ = 10 / 3 := by
          have hp : pairs.card = 10 := by decide
          rw [hp]; norm_num
  · let y : Fin 5 → Fin 5 → ℝ := fun i j ↦ if i = j then 0 else 1 / 6
    have hy0 : ∀ i j, 0 ≤ y i j := fun i j ↦ by dsimp [y]; split_ifs <;> norm_num
    have hy : ∀ B : Biclique crownMatrix, ∑ i ∈ B.rows, ∑ j ∈ B.cols, y i j ≤ 1 := by
      intro B
      have hdisj : Disjoint B.rows B.cols := Finset.disjoint_left.mpr fun i hi hj ↦ by
        have h1 := B.all_ones hi hj
        simp [crownMatrix_apply] at h1
      have hsum_le5 : B.rows.card + B.cols.card ≤ 5 := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
      have hprod_le6 : B.rows.card * B.cols.card ≤ 6 := by
        rcases le_or_gt B.rows.card 2 with h | h
        · nlinarith
        · have : B.cols.card ≤ 2 := by omega
          nlinarith
      have hval : ∑ i ∈ B.rows, ∑ j ∈ B.cols, y i j =
          (B.rows.card * B.cols.card : ℝ) * (1 / 6) := by
        have hconst : ∀ i ∈ B.rows, ∀ j ∈ B.cols, y i j = 1 / 6 := fun i hi j hj ↦ by
          have hne : i ≠ j := fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj)
          simp [y, hne]
        calc ∑ i ∈ B.rows, ∑ j ∈ B.cols, y i j
            = ∑ i ∈ B.rows, ∑ _j ∈ B.cols, (1 / 6 : ℝ) :=
              Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hconst i hi j hj
          _ = (B.rows.card * B.cols.card : ℝ) * (1 / 6) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      rw [hval]
      have hprod_r : (B.rows.card * B.cols.card : ℝ) ≤ 6 := by exact_mod_cast hprod_le6
      linarith
    have hbound := le_fracBicliqueCoverNum_of_dual y hy0 hy
    refine le_trans ?_ hbound
    rw [dualObjective_eq_sum]
    have hval : (∑ i : Fin 5, ∑ j : Fin 5, if crownMatrix i j = 1 then y i j else 0) = 10 / 3 := by
      simp only [Fin.sum_univ_five, crownMatrix_apply, y]
      norm_num
    exact hval.ge

/-- **Strict separation on the Crown graph** (`main.tex:610`):
`i(\overline{I}_5) = 3 < 10 / 3 = bc_f(\overline{I}_5)`. -/
theorem crown_isolation_lt_fracBicliqueCoverNum :
    (isolationNum crownMatrix : ℝ) < fracBicliqueCoverNum crownMatrix := by
  rw [crown_isolationNum, crown_fracBicliqueCoverNum]
  norm_num

end CrownGraph

end Papers.arxiv_2502_06730
