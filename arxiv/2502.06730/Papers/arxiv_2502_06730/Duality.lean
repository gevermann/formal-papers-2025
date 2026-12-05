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

public import Papers.arxiv_2502_06730.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear Programming Duality, Matrix Factorizations, and Column-Generation Bounds

Develops the linear-programming formulations (Equations (1)–(5)), strong LP duality and
rationality of `bp_f(A)` and `bc_f(A)` via `CslibFrontier`, matrix-factorization
characterizations of fractional binary/Boolean ranks, subbiclique counting, maximal-biclique
sufficiency for covers, Kronecker maximal-biclique factorization, and column-generation pricing
bounds (`arXiv:2502.06730`, Sections 2 and 5).

## Main results

- `Papers.arxiv_2502_06730.le_fracBicliquePartitionNum_of_dual` and
  `le_fracBicliqueCoverNum_of_dual`: weak LP duality certificates (Eq. (5)).
- `Papers.arxiv_2502_06730.exists_primal_dual_eq_fracBicliquePartition`,
  `exists_isLeast_fracBicliquePartition`, `exists_rat_fracBicliquePartitionNum`:
  strong LP duality, attainment, and rationality (`main.tex:413, 800`).
- `Papers.arxiv_2502_06730.isolationNum_le_fracBicliqueCoverNum`,
  `fracBicliqueCoverNum_le_bicliqueCoverNum`,
  `fracBicliquePartitionNum_le_bicliquePartitionNum`: basic ordering chain (`main.tex:368`).
- `Papers.arxiv_2502_06730.bicliqueCoverNum_le_iff_exists_boolean_mul`,
  `fracBicliquePartitionNum_eq_sInf_factorization`,
  `fracBicliqueCoverNum_eq_sInf_factorization`: matrix-factorization characterizations
  (`main.tex:179, 202-209`).
- `Papers.arxiv_2502_06730.card_subbicliques`, `exists_maximal_fracBicliqueCover_le`,
  `isMaximalBiclique_kronecker_iff`, `pricing_qubo_linearization_iff`,
  `column_generation_dual_lower_bound`: combinatorics and column-generation correctness
  (`main.tex:212-216, 733-765`).
-/

public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2502_06730

/-! ### 1. Weak LP Duality and Ordering Inequalities -/

section WeakDualityAndOrdering

variable {m n R : Type*}

private theorem sum_biclique_toMatrix_mul [Fintype m] [Fintype n] [One R]
    {A : Matrix m n R} (B : Biclique A) (y : m → n → ℝ) :
    ∑ i : m, ∑ j : n, B.toMatrix (K := ℝ) i j * y i j =
      ∑ i ∈ B.rows, ∑ j ∈ B.cols, y i j := by
  calc ∑ i : m, ∑ j : n, B.toMatrix (K := ℝ) i j * y i j
      = ∑ i ∈ B.rows, ∑ j : n, B.toMatrix (K := ℝ) i j * y i j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ B.rows) fun i _ hi ↦ ?_
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [B.toMatrix_apply_of_not_contains (fun h ↦ hi h.mem_rows), zero_mul]
    _ = ∑ i ∈ B.rows, ∑ j ∈ B.cols, y i j := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ B.cols)]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [B.toMatrix_apply_of_contains (Biclique.contains_of_mem hi hj), one_mul]
        · intro j _ hj
          rw [B.toMatrix_apply_of_not_contains (fun h ↦ hj h.mem_cols), zero_mul]

/-- **Weak LP duality for `bp_f(A)`** (`main.tex`, Eq. (3) and Eq. (5)): if a dual matrix
`y : m → n → ℝ` has sum at most `1` over every biclique of `A`, then `dualObjective A y` is a
lower bound on `bp_f(A)`. -/
theorem le_fracBicliquePartitionNum_of_dual [Finite m] [Finite n] [One R]
    {A : Matrix m n R} (y : m → n → ℝ)
    (hy : ∀ B : Biclique A, ∑ i ∈ B.rows, ∑ j ∈ B.cols, y i j ≤ 1) :
    dualObjective A y ≤ fracBicliquePartitionNum A := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  refine le_fracBicliquePartitionNum fun w hw ↦ ?_
  rw [dualObjective_eq_sum]
  calc ∑ i : m, ∑ j : n, (if A i j = 1 then y i j else 0)
      = ∑ i : m, ∑ j : n,
          ∑ B ∈ w.support, w B * (B.toMatrix (K := ℝ) i j * y i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : A i j = 1
        · simp only [hij, ↓reduceIte]
          calc y i j = edgeWeight w i j * y i j := by rw [hw.edgeWeight_eq_one hij, one_mul]
            _ = ∑ B ∈ w.support, w B * (B.toMatrix (K := ℝ) i j * y i j) := by
                rw [edgeWeight_eq_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun B _ ↦ by ring
        · simp only [hij, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun B _ ↦ ?_
          have hnot : ¬ B.Contains i j := fun hc ↦ hij (B.all_ones hc.mem_rows hc.mem_cols)
          rw [B.toMatrix_apply_of_not_contains hnot, zero_mul, mul_zero]
    _ = ∑ B ∈ w.support, w B * ∑ i : m, ∑ j : n, B.toMatrix (K := ℝ) i j * y i j := by
        calc ∑ i : m, ∑ j : n, ∑ B ∈ w.support, w B * (B.toMatrix (K := ℝ) i j * y i j)
            = ∑ i : m, ∑ B ∈ w.support, ∑ j : n, w B * (B.toMatrix (K := ℝ) i j * y i j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ B ∈ w.support, ∑ i : m, ∑ j : n, w B * (B.toMatrix (K := ℝ) i j * y i j) :=
              Finset.sum_comm
          _ = ∑ B ∈ w.support, w B * ∑ i : m, ∑ j : n, B.toMatrix (K := ℝ) i j * y i j := by
              simp_rw [Finset.mul_sum]
    _ = ∑ B ∈ w.support, w B * ∑ i ∈ B.rows, ∑ j ∈ B.cols, y i j :=
        Finset.sum_congr rfl fun B _ ↦ congrArg (w B * ·) (sum_biclique_toMatrix_mul B y)
    _ ≤ ∑ B ∈ w.support, w B * 1 :=
        Finset.sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_left (hy B) (hw.nonneg B)
    _ = totalWeight w := by simp [totalWeight_eq_sum]

/-- **Weak LP duality for `bc_f(A)`** (`main.tex`, Eq. (4)): if a nonnegative dual matrix
`y : m → n → ℝ` has sum at most `1` over every biclique of `A`, then `dualObjective A y` is a
lower bound on `bc_f(A)`. -/
theorem le_fracBicliqueCoverNum_of_dual [Finite m] [Finite n] [One R]
    {A : Matrix m n R} (y : m → n → ℝ)
    (hy0 : ∀ i j, 0 ≤ y i j)
    (hy : ∀ B : Biclique A, ∑ i ∈ B.rows, ∑ j ∈ B.cols, y i j ≤ 1) :
    dualObjective A y ≤ fracBicliqueCoverNum A := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  refine le_fracBicliqueCoverNum fun w hw ↦ ?_
  rw [dualObjective_eq_sum]
  calc ∑ i : m, ∑ j : n, (if A i j = 1 then y i j else 0)
      ≤ ∑ i : m, ∑ j : n,
          ∑ B ∈ w.support, w B * (B.toMatrix (K := ℝ) i j * y i j) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hij : A i j = 1
        · simp only [hij, ↓reduceIte]
          calc y i j ≤ edgeWeight w i j * y i j := by
                simpa using mul_le_mul_of_nonneg_right (hw.one_le_edgeWeight hij) (hy0 i j)
            _ = ∑ B ∈ w.support, w B * (B.toMatrix (K := ℝ) i j * y i j) := by
                rw [edgeWeight_eq_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun B _ ↦ by ring
        · simp only [hij, ↓reduceIte]
          refine Finset.sum_nonneg fun B _ ↦ ?_
          have hnot : ¬ B.Contains i j := fun hc ↦ hij (B.all_ones hc.mem_rows hc.mem_cols)
          rw [B.toMatrix_apply_of_not_contains hnot, zero_mul, mul_zero]
    _ = ∑ B ∈ w.support, w B * ∑ i : m, ∑ j : n, B.toMatrix (K := ℝ) i j * y i j := by
        calc ∑ i : m, ∑ j : n, ∑ B ∈ w.support, w B * (B.toMatrix (K := ℝ) i j * y i j)
            = ∑ i : m, ∑ B ∈ w.support, ∑ j : n, w B * (B.toMatrix (K := ℝ) i j * y i j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ B ∈ w.support, ∑ i : m, ∑ j : n, w B * (B.toMatrix (K := ℝ) i j * y i j) :=
              Finset.sum_comm
          _ = ∑ B ∈ w.support, w B * ∑ i : m, ∑ j : n, B.toMatrix (K := ℝ) i j * y i j := by
              simp_rw [Finset.mul_sum]
    _ = ∑ B ∈ w.support, w B * ∑ i ∈ B.rows, ∑ j ∈ B.cols, y i j :=
        Finset.sum_congr rfl fun B _ ↦ congrArg (w B * ·) (sum_biclique_toMatrix_mul B y)
    _ ≤ ∑ B ∈ w.support, w B * 1 :=
        Finset.sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_left (hy B) (hw.nonneg B)
    _ = totalWeight w := by simp [totalWeight_eq_sum]

/-- Every isolation set (fooling set) `S` of `A` intersects any biclique `B` in at most one
element, giving `|S| ≤ bc_f(A)` (`main.tex:368`). -/
theorem IsIsolationSet.card_le_fracBicliqueCoverNum [Finite m] [Finite n]
    [Zero R] [One R] [NeZero (1 : R)] {A : Matrix m n R} {S : Finset (m × n)}
    (hS : IsIsolationSet A S) : (S.card : ℝ) ≤ fracBicliqueCoverNum A := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  let y : m → n → ℝ := fun i j ↦ if (i, j) ∈ S then 1 else 0
  have hy0 : ∀ i j, 0 ≤ y i j := fun i j ↦ by
    dsimp only [y]; split_ifs <;> norm_num
  have hy : ∀ B : Biclique A, ∑ i ∈ B.rows, ∑ j ∈ B.cols, y i j ≤ 1 := by
    intro B
    rw [← Finset.sum_product']
    have hcard : ((B.rows ×ˢ B.cols).filter (· ∈ S)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
      rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      by_contra hne
      rcases hS.off_diag_zero hp₁.2 hp₂.2 hne with h0 | h0
      · exact one_ne_zero ((B.all_ones hp₁.1.1 hp₂.1.2).symm.trans h0)
      · exact one_ne_zero ((B.all_ones hp₂.1.1 hp₁.1.2).symm.trans h0)
    have hsum : ∑ p ∈ B.rows ×ˢ B.cols, y p.1 p.2 =
        (((B.rows ×ˢ B.cols).filter (· ∈ S)).card : ℝ) := by
      simp [y, Finset.filter_mem_eq_inter]
    rw [hsum]
    exact_mod_cast hcard
  have hbound := le_fracBicliqueCoverNum_of_dual y hy0 hy
  refine le_trans ?_ hbound
  rw [dualObjective_eq_sum, ← Finset.sum_product', Finset.univ_product_univ]
  have hEq :
      ∑ p : m × n, (if A p.1 p.2 = 1 then y p.1 p.2 else 0) =
        ∑ p : m × n, if p ∈ S then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ S
    · simp [y, hp, hS.apply_eq_one hp]
    · simp [y, hp]
  rw [hEq]
  simp

/-- **Isolation-set lower bound** (`main.tex:368, 607`): `i(A) ≤ bc_f(A)`. -/
theorem isolationNum_le_fracBicliqueCoverNum [Finite m] [Finite n]
    [Zero R] [One R] [NeZero (1 : R)] (A : Matrix m n R) :
    (isolationNum A : ℝ) ≤ fracBicliqueCoverNum A := by
  obtain ⟨S, hS, hcard⟩ := exists_isIsolationSet_eq_isolationNum A
  rw [← hcard]
  exact hS.card_le_fracBicliqueCoverNum

private theorem sum_single_nonneg {ι : Type*} [One R] {A : Matrix m n R}
    (s : Finset ι) (f : ι → Biclique A) (c : ι → ℝ) (hc : ∀ a ∈ s, 0 ≤ c a) (B : Biclique A) :
    0 ≤ (∑ a ∈ s, Finsupp.single (f a) (c a)) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply]
    refine add_nonneg ?_ (ih fun x hx ↦ hc x (Finset.mem_insert_of_mem hx))
    rw [Finsupp.single_apply]
    split_ifs
    · exact hc a (Finset.mem_insert_self a t)
    · exact le_rfl

/-- Every integer biclique cover is a feasible fractional biclique cover:
`bc_f(A) ≤ bc(A)` (`main.tex:368`). -/
theorem fracBicliqueCoverNum_le_bicliqueCoverNum [Finite m] [Finite n] [One R]
    (A : Matrix m n R) : fracBicliqueCoverNum A ≤ (bicliqueCoverNum A : ℝ) := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  obtain ⟨U, V, hC⟩ := exists_isOnesRectCover_bicliqueCoverNum A
  let Ufin : Fin (bicliqueCoverNum A) → Finset m := fun l ↦ Finset.univ.filter (· ∈ U l)
  let Vfin : Fin (bicliqueCoverNum A) → Finset n := fun l ↦ Finset.univ.filter (· ∈ V l)
  let act : Finset (Fin (bicliqueCoverNum A)) :=
    Finset.univ.filter fun l ↦ (Ufin l).Nonempty ∧ (Vfin l).Nonempty
  let mkB : ∀ l ∈ act, Biclique A := fun l hl ↦
    { rows := Ufin l
      cols := Vfin l
      rows_nonempty := (Finset.mem_filter.mp hl).2.1
      cols_nonempty := (Finset.mem_filter.mp hl).2.2
      all_ones := fun _ hi _ hj ↦
        hC.apply_eq_one (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 }
  let w : Biclique A →₀ ℝ :=
    ∑ l ∈ act.attach, Finsupp.single (mkB l.1 l.2) (1 : ℝ)
  have hw : IsFracBicliqueCover A w := by
    rw [isFracBicliqueCover_iff]
    refine ⟨fun B ↦ sum_single_nonneg act.attach (fun l ↦ mkB l.1 l.2) (fun _ ↦ 1)
      (fun _ _ ↦ zero_le_one) B, fun i j hij ↦ ?_⟩
    obtain ⟨l, hi, hj⟩ := hC.exists_cover hij
    have hl : l ∈ act := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩,
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩⟩
    rw [edgeWeight_finset_sum]
    have hterm : edgeWeight (Finsupp.single (mkB l hl) (1 : ℝ)) i j = 1 := by
      rw [edgeWeight_single, one_mul]
      exact (mkB l hl).toMatrix_apply_of_contains (Biclique.contains_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    exact hterm.ge.trans (Finset.single_le_sum
      (f := fun a : {x // x ∈ act} ↦ edgeWeight (Finsupp.single (mkB a.1 a.2) (1 : ℝ)) i j)
      (fun a _ ↦ by
        rw [edgeWeight_single, one_mul]
        exact ((mkB a.1 a.2).isZeroOne_toMatrix (K := ℝ)).nonneg i j)
      (Finset.mem_attach _ ⟨l, hl⟩))
  calc fracBicliqueCoverNum A
      ≤ totalWeight w := hw.fracBicliqueCoverNum_le
    _ = (act.card : ℝ) := by
        rw [totalWeight_finset_sum]
        simp [totalWeight_single]
    _ ≤ (bicliqueCoverNum A : ℝ) := by
        exact_mod_cast (Finset.card_le_univ act).trans_eq (Fintype.card_fin _)

/-- Every integer biclique partition is a feasible fractional biclique partition:
`bp_f(A) ≤ bp(A)` (`main.tex:368, 607`). -/
theorem fracBicliquePartitionNum_le_bicliquePartitionNum [Finite m] [Finite n] [One R]
    (A : Matrix m n R) : fracBicliquePartitionNum A ≤ (bicliquePartitionNum A : ℝ) := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  obtain ⟨U, V, hP⟩ := exists_isOnesRectPartition_bicliquePartitionNum A
  let Ufin : Fin (bicliquePartitionNum A) → Finset m := fun l ↦ Finset.univ.filter (· ∈ U l)
  let Vfin : Fin (bicliquePartitionNum A) → Finset n := fun l ↦ Finset.univ.filter (· ∈ V l)
  let act : Finset (Fin (bicliquePartitionNum A)) :=
    Finset.univ.filter fun l ↦ (Ufin l).Nonempty ∧ (Vfin l).Nonempty
  let mkB : ∀ l ∈ act, Biclique A := fun l hl ↦
    { rows := Ufin l
      cols := Vfin l
      rows_nonempty := (Finset.mem_filter.mp hl).2.1
      cols_nonempty := (Finset.mem_filter.mp hl).2.2
      all_ones := fun _ hi _ hj ↦
        hP.apply_eq_one (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 }
  let w : Biclique A →₀ ℝ :=
    ∑ l ∈ act.attach, Finsupp.single (mkB l.1 l.2) (1 : ℝ)
  have hw : IsFracBicliquePartition A w := by
    rw [isFracBicliquePartition_iff]
    refine ⟨fun B ↦ sum_single_nonneg act.attach (fun l ↦ mkB l.1 l.2) (fun _ ↦ 1)
      (fun _ _ ↦ zero_le_one) B, fun i j hij ↦ ?_⟩
    obtain ⟨l, hi, hj⟩ := hP.exists_cover hij
    have hl : l ∈ act := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩,
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩⟩
    rw [edgeWeight_finset_sum]
    rw [Finset.sum_eq_single (⟨l, hl⟩ : {x // x ∈ act})]
    · rw [edgeWeight_single, one_mul]
      exact (mkB l hl).toMatrix_apply_of_contains (Biclique.contains_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    · intro a _ hne
      rw [edgeWeight_single, one_mul]
      refine (mkB a.1 a.2).toMatrix_apply_of_not_contains fun hc ↦ hne ?_
      exact Subtype.ext (hP.unique_index (Finset.mem_filter.mp hc.mem_rows).2
        (Finset.mem_filter.mp hc.mem_cols).2 hi hj)
    · intro h; exact absurd (Finset.mem_attach _ ⟨l, hl⟩) h
  calc fracBicliquePartitionNum A
      ≤ totalWeight w := hw.fracBicliquePartitionNum_le
    _ = (act.card : ℝ) := by
        rw [totalWeight_finset_sum]
        simp [totalWeight_single]
    _ ≤ (bicliquePartitionNum A : ℝ) := by
        exact_mod_cast (Finset.card_le_univ act).trans_eq (Fintype.card_fin _)

end WeakDualityAndOrdering

/-! ### 2. Strong LP Duality, Attainment, and Rationality -/

section StrongDuality

variable {m n R K : Type*}

/-- The edge-biclique incidence matrix `M_A` (`main.tex:183`), whose `(e, B)`-entry is `1` iff
biclique `B` contains edge `e`. -/
noncomputable def incidenceMatrix [One R] [Zero K] [One K] (A : Matrix m n R) :
    Matrix (MatrixEdge A) (Biclique A) K :=
  Matrix.of fun e B ↦ B.toMatrix (K := K) e.row e.col

private theorem vecMul_incidenceMatrix_transpose [Finite m] [Finite n] [One R] [CommSemiring K]
    (A : Matrix m n R) (x : Biclique A → K) :
    let _ := Fintype.ofFinite (Biclique A)
    x ᵥ* (incidenceMatrix (K := K) A)ᵀ =
      fun e : MatrixEdge A ↦ edgeWeight (Finsupp.equivFunOnFinite.symm x) e.row e.col := by
  classical
  let _ := Fintype.ofFinite (Biclique A)
  ext e
  simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply, incidenceMatrix, Matrix.of_apply,
    edgeWeight_eq_sum]
  symm
  refine (Finset.sum_subset (Finset.subset_univ _) fun B _ hB ↦ ?_).trans
    (Finset.sum_congr rfl fun B _ ↦ rfl)
  have h0 : (Finsupp.equivFunOnFinite.symm x) B = 0 := by simpa using hB
  rw [h0, zero_mul]

private theorem dotProduct_ones_eq_totalWeight [Finite m] [Finite n] [One R] [CommSemiring K]
    (A : Matrix m n R) (x : Biclique A → K) :
    let _ := Fintype.ofFinite (Biclique A)
    x ⬝ᵥ (fun _ : Biclique A ↦ (1 : K)) =
      totalWeight (Finsupp.equivFunOnFinite.symm x) := by
  classical
  let _ := Fintype.ofFinite (Biclique A)
  simp only [dotProduct, mul_one, totalWeight_eq_sum]
  symm
  refine (Finset.sum_subset (Finset.subset_univ _) fun B _ hB ↦ ?_).trans
    (Finset.sum_congr rfl fun B _ ↦ rfl)
  simpa using hB

private theorem sum_edges_mul_toMatrix_eq_biclique_sum [Finite m] [Finite n] [One R] [Semiring K]
    {A : Matrix m n R} [∀ i j, Decidable (A i j = 1)] (y : MatrixEdge A → K) (B : Biclique A) :
    let _ := Fintype.ofFinite (MatrixEdge A)
    ∑ e : MatrixEdge A, B.toMatrix (K := K) e.row e.col * y e =
      ∑ i ∈ B.rows, ∑ j ∈ B.cols,
        (if h : A i j = 1 then y ⟨i, j, h⟩ else 0) := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  let _ := Fintype.ofFinite (MatrixEdge A)
  rw [← Finset.sum_product']
  let f : m × n → K := fun p ↦
    if h : A p.1 p.2 = 1 then B.toMatrix (K := K) p.1 p.2 * y ⟨p.1, p.2, h⟩ else 0
  calc ∑ e : MatrixEdge A, B.toMatrix (K := K) e.row e.col * y e
      = ∑ p : {p : m × n // A p.1 p.2 = 1},
          B.toMatrix (K := K) p.1.1 p.1.2 * y ⟨p.1.1, p.1.2, p.2⟩ :=
        Fintype.sum_equiv (MatrixEdge.toSubtypeEquiv A) _ _ (fun _ ↦ by simp)
    _ = ∑ p ∈ (Finset.univ : Finset (m × n)).filter (fun p ↦ A p.1 p.2 = 1), f p := by
        rw [Finset.sum_subtype (p := fun p : m × n ↦ A p.1 p.2 = 1)
          ((Finset.univ : Finset (m × n)).filter (fun p ↦ A p.1 p.2 = 1))
          (fun _ ↦ by simp)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [f, p.2]
    _ = ∑ p : m × n, f p := by
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
        have hne : A p.1 p.2 ≠ 1 := fun h1 ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        simp [f, hne]
    _ = ∑ p ∈ B.rows ×ˢ B.cols,
          if h : A p.1 p.2 = 1 then y ⟨p.1, p.2, h⟩ else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (B.rows ×ˢ B.cols))]
        · refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.mem_product] at hp
          have h1 : A p.1 p.2 = 1 := B.all_ones hp.1 hp.2
          simp [f, h1, B.toMatrix_apply_of_contains (Biclique.contains_of_mem hp.1 hp.2)]
        · intro p _ hp
          have hnot : ¬ B.Contains p.1 p.2 := fun hc ↦
            hp (Finset.mem_product.mpr ⟨hc.mem_rows, hc.mem_cols⟩)
          simp [f, B.toMatrix_apply_of_not_contains hnot]

/-- **Strong LP duality for `bp_f(A)` over any linearly ordered field `K`** (`main.tex` Eqs. (3)
and (5)), proved via `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`:
there exist a primal fractional biclique partition `w` and a dual matrix `y : m → n → K` of equal
objective value. -/
theorem exists_primal_dual_eq_fracBicliquePartition [Finite m] [Finite n] [One R]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix m n R) :
    ∃ (w : Biclique A →₀ K) (y : m → n → K),
      IsFracBicliquePartition A w ∧
      (∀ B : Biclique A, ∑ i ∈ B.rows, ∑ j ∈ B.cols, y i j ≤ 1) ∧
      totalWeight w = dualObjective A y := by
  classical
  let _ := Fintype.ofFinite (MatrixEdge A)
  let _ := Fintype.ofFinite (Biclique A)
  let M : Matrix (Biclique A) (MatrixEdge A) K := (incidenceMatrix (K := K) A)ᵀ
  have hP : ∃ y : MatrixEdge A → K, M *ᵥ y ≤ (fun _ ↦ 1) :=
    ⟨0, fun _ ↦ by simp⟩
  obtain ⟨w₀, hw₀⟩ := exists_isFracBicliquePartition (K := K) A
  have hD : ∃ x : Biclique A → K, 0 ≤ x ∧ x ᵥ* M = (fun _ ↦ 1) := by
    refine ⟨w₀, fun B ↦ hw₀.nonneg B, ?_⟩
    rw [vecMul_incidenceMatrix_transpose]
    ext e
    simpa using hw₀.edgeWeight_eq_one e.eq_one
  obtain ⟨v, ⟨⟨y, hy, hyv⟩, _⟩, ⟨⟨x, ⟨hx0, hxM⟩, hxv⟩, _⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct M (fun _ ↦ (1 : K)) (fun _ ↦ (1 : K)) hP hD
  let w : Biclique A →₀ K := Finsupp.equivFunOnFinite.symm x
  let yMat : m → n → K := fun i j ↦ if h : A i j = 1 then y ⟨i, j, h⟩ else 0
  refine ⟨w, yMat, ?_, fun B ↦ ?_, ?_⟩
  · rw [isFracBicliquePartition_iff]
    refine ⟨fun B ↦ hx0 B, fun i j hij ↦ ?_⟩
    have h := congr_fun hxM ⟨i, j, hij⟩
    rw [vecMul_incidenceMatrix_transpose] at h
    exact h
  · have hB := hy B
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMatrix,
      Matrix.of_apply] at hB
    rwa [sum_edges_mul_toMatrix_eq_biclique_sum y B] at hB
  · dsimp only at hxv hyv
    rw [← dotProduct_ones_eq_totalWeight A x, hxv, ← hyv, dualObjective_eq_sum_edges]
    simp only [dotProduct, one_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [yMat, e.eq_one]

/-- **Attainment of `bp_f(A)`**: the infimum defining `fracBicliquePartitionNum A` is attained
by an optimal fractional biclique partition `w*`. -/
theorem exists_isLeast_fracBicliquePartition [Finite m] [Finite n] [One R] (A : Matrix m n R) :
    ∃ w : Biclique A →₀ ℝ,
      IsFracBicliquePartition A w ∧ totalWeight w = fracBicliquePartitionNum A := by
  obtain ⟨w, y, hw, hy, heq⟩ := exists_primal_dual_eq_fracBicliquePartition (K := ℝ) A
  refine ⟨w, hw, le_antisymm ?_ hw.fracBicliquePartitionNum_le⟩
  rw [heq]
  exact le_fracBicliquePartitionNum_of_dual y hy

/-- **Strong LP duality equation for `bp_f(A)`** (`main.tex` Eq. (5)): there exists a dual
feasible matrix `y` whose dual objective equals `bp_f(A)`. -/
theorem exists_dual_eq_fracBicliquePartitionNum [Finite m] [Finite n] [One R] (A : Matrix m n R) :
    ∃ y : m → n → ℝ,
      (∀ B : Biclique A, ∑ i ∈ B.rows, ∑ j ∈ B.cols, y i j ≤ 1) ∧
      dualObjective A y = fracBicliquePartitionNum A := by
  obtain ⟨w, y, hw, hy, heq⟩ := exists_primal_dual_eq_fracBicliquePartition (K := ℝ) A
  exact ⟨y, hy, le_antisymm (le_fracBicliquePartitionNum_of_dual y hy)
    (heq ▸ hw.fracBicliquePartitionNum_le)⟩

/-- **Rationality of `bp_f(A)`** (`main.tex:800`): for every finite matrix `A`, the fractional
biclique partition number `bp_f(A)` is a rational number. -/
theorem exists_rat_fracBicliquePartitionNum [Finite m] [Finite n] [One R] (A : Matrix m n R) :
    ∃ q : ℚ, fracBicliquePartitionNum A = (q : ℝ) := by
  obtain ⟨wQ, yQ, hwQ, hyQ, heqQ⟩ := exists_primal_dual_eq_fracBicliquePartition (K := ℚ) A
  let q : ℚ := totalWeight wQ
  refine ⟨q, le_antisymm ?_ ?_⟩
  · let wR : Biclique A →₀ ℝ := wQ.mapRange ((↑) : ℚ → ℝ) (by simp)
    have hsupp : wR.support = wQ.support := by
      ext B
      simp [wR]
    have hwR : IsFracBicliquePartition A wR := by
      rw [isFracBicliquePartition_iff]
      refine ⟨fun B ↦ ?_, fun i j hij ↦ ?_⟩
      · simpa [wR] using (Rat.cast_nonneg (K := ℝ)).mpr (hwQ.nonneg B)
      · have hcast : edgeWeight wR i j = ((edgeWeight wQ i j : ℚ) : ℝ) := by
          simp only [edgeWeight_eq_sum, hsupp, wR, Finsupp.mapRange_apply, Rat.cast_sum,
            Rat.cast_mul]
          refine Finset.sum_congr rfl fun B _ ↦ congrArg _ ?_
          by_cases hc : B.Contains i j
          · rw [B.toMatrix_apply_of_contains hc, B.toMatrix_apply_of_contains hc, Rat.cast_one]
          · rw [B.toMatrix_apply_of_not_contains hc, B.toMatrix_apply_of_not_contains hc,
              Rat.cast_zero]
        rw [hcast, hwQ.edgeWeight_eq_one hij, Rat.cast_one]
    have htot : totalWeight wR = (q : ℝ) := by
      simp [q, totalWeight_eq_sum, hsupp, wR]
    exact htot ▸ hwR.fracBicliquePartitionNum_le
  · have hyR : ∀ B : Biclique A, ∑ i ∈ B.rows, ∑ j ∈ B.cols, (yQ i j : ℝ) ≤ 1 := by
      intro B
      have h := (Rat.cast_le (K := ℝ)).mpr (hyQ B)
      simpa [Rat.cast_sum] using h
    have hdual := le_fracBicliquePartitionNum_of_dual (fun i j ↦ (yQ i j : ℝ)) hyR
    rwa [← dualObjective_ratCast, ← heqQ] at hdual

/-- **Strong LP duality for `bc_f(A)` over any linearly ordered field `K`** (`main.tex` Eq. (4)):
there exist a primal fractional biclique cover `w` and a nonnegative dual matrix `y : m → n → K`
of equal objective value. -/
theorem exists_primal_dual_eq_fracBicliqueCover [Finite m] [Finite n] [One R]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix m n R) :
    ∃ (w : Biclique A →₀ K) (y : m → n → K),
      IsFracBicliqueCover A w ∧
      (∀ i j, 0 ≤ y i j) ∧
      (∀ B : Biclique A, ∑ i ∈ B.rows, ∑ j ∈ B.cols, y i j ≤ 1) ∧
      totalWeight w = dualObjective A y := by
  classical
  let _ := Fintype.ofFinite (MatrixEdge A)
  let _ := Fintype.ofFinite (Biclique A)
  let M : Matrix (Biclique A) (MatrixEdge A) K := (incidenceMatrix (K := K) A)ᵀ
  have hP : ∃ y : MatrixEdge A → K, 0 ≤ y ∧ M *ᵥ y ≤ (fun _ ↦ 1) :=
    ⟨0, le_rfl, fun _ ↦ by simp⟩
  obtain ⟨w₀, hw₀⟩ := exists_isFracBicliquePartition (K := K) A
  have hD : ∃ x : Biclique A → K, 0 ≤ x ∧ (fun _ ↦ 1) ≤ x ᵥ* M := by
    refine ⟨w₀, fun B ↦ hw₀.nonneg B, ?_⟩
    rw [vecMul_incidenceMatrix_transpose]
    intro e
    simpa using (hw₀.edgeWeight_eq_one e.eq_one).ge
  obtain ⟨v, ⟨⟨y, ⟨hy0, hy⟩, hyv⟩, _⟩, ⟨⟨x, ⟨hx0, hxM⟩, hxv⟩, _⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg M
      (fun _ ↦ (1 : K)) (fun _ ↦ (1 : K)) hP hD
  let w : Biclique A →₀ K := Finsupp.equivFunOnFinite.symm x
  let yMat : m → n → K := fun i j ↦ if h : A i j = 1 then y ⟨i, j, h⟩ else 0
  refine ⟨w, yMat, ?_, fun i j ↦ ?_, fun B ↦ ?_, ?_⟩
  · rw [isFracBicliqueCover_iff]
    refine ⟨fun B ↦ hx0 B, fun i j hij ↦ ?_⟩
    have h := hxM ⟨i, j, hij⟩
    rw [vecMul_incidenceMatrix_transpose] at h
    exact h
  · dsimp only [yMat]
    split_ifs
    · exact hy0 _
    · exact le_rfl
  · have hB := hy B
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMatrix,
      Matrix.of_apply] at hB
    rwa [sum_edges_mul_toMatrix_eq_biclique_sum y B] at hB
  · dsimp only at hxv hyv
    rw [← dotProduct_ones_eq_totalWeight A x, hxv, ← hyv, dualObjective_eq_sum_edges]
    simp only [dotProduct, one_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [yMat, e.eq_one]

/-- **Attainment of `bc_f(A)`**: the infimum defining `fracBicliqueCoverNum A` is attained by an
optimal fractional biclique cover `w*`. -/
theorem exists_isLeast_fracBicliqueCover [Finite m] [Finite n] [One R] (A : Matrix m n R) :
    ∃ w : Biclique A →₀ ℝ,
      IsFracBicliqueCover A w ∧ totalWeight w = fracBicliqueCoverNum A := by
  obtain ⟨w, y, hw, hy0, hy, heq⟩ := exists_primal_dual_eq_fracBicliqueCover (K := ℝ) A
  refine ⟨w, hw, le_antisymm ?_ hw.fracBicliqueCoverNum_le⟩
  rw [heq]
  exact le_fracBicliqueCoverNum_of_dual y hy0 hy

end StrongDuality

/-! ### 3. Matrix Factorization Characterizations -/

section Factorizations

variable {m n R : Type*}

/-- **Boolean rank factorization characterization** (`main.tex:179`): for a `{0, 1}`-matrix `A`
over a strict ordered semiring `R`, `bc(A) ≤ r` iff there exist `{0, 1}`-matrices
`U : Matrix m (Fin r) R` and `V : Matrix (Fin r) n R` with `A ≤ U * V` and `U * V ≤ r • A`
entrywise. -/
theorem bicliqueCoverNum_le_iff_exists_boolean_mul [Finite m] [Finite n]
    [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {A : Matrix m n R} (hA : IsZeroOne A) (r : ℕ) :
    bicliqueCoverNum A ≤ r ↔
      ∃ (U : Matrix m (Fin r) R) (V : Matrix (Fin r) n R),
        IsZeroOne U ∧ IsZeroOne V ∧
        (∀ i j, A i j ≤ (U * V) i j) ∧ (∀ i j, (U * V) i j ≤ (r : R) * A i j) := by
  classical
  rw [bicliqueCoverNum_le_iff]
  constructor
  · rintro ⟨X, Y, hC⟩
    refine ⟨Matrix.of fun i l ↦ if i ∈ X l then 1 else 0,
      Matrix.of fun l j ↦ if j ∈ Y l then 1 else 0,
      isZeroOne_iff.mpr (fun i l ↦ by simp only [Matrix.of_apply]; split_ifs <;> simp),
      isZeroOne_iff.mpr (fun l j ↦ by simp only [Matrix.of_apply]; split_ifs <;> simp), ?_, ?_⟩
    · intro i j
      rcases hA.apply i j with h0 | h1
      · rw [h0, Matrix.mul_apply]
        exact Finset.sum_nonneg fun l _ ↦ by
          simp only [Matrix.of_apply]; split_ifs <;> simp
      · obtain ⟨l₀, hi₀, hj₀⟩ := hC.exists_cover h1
        rw [h1, Matrix.mul_apply]
        have hterm : (1 : R) =
            (Matrix.of fun i l ↦ if i ∈ X l then (1 : R) else 0) i l₀ *
              (Matrix.of fun l j ↦ if j ∈ Y l then (1 : R) else 0) l₀ j := by
          simp [hi₀, hj₀]
        exact hterm.le.trans (Finset.single_le_sum
          (f := fun l ↦
            (Matrix.of fun i l ↦ if i ∈ X l then (1 : R) else 0) i l *
              (Matrix.of fun l j ↦ if j ∈ Y l then (1 : R) else 0) l j)
          (fun l _ ↦ by simp only [Matrix.of_apply]; split_ifs <;> simp)
          (Finset.mem_univ l₀))
    · intro i j
      rcases hA.apply i j with h0 | h1
      · rw [h0, mul_zero, Matrix.mul_apply]
        refine le_of_eq (Finset.sum_eq_zero fun l _ ↦ ?_)
        simp only [Matrix.of_apply]
        by_cases hi : i ∈ X l
        · have hj : j ∉ Y l := fun hj ↦ zero_ne_one (h0.symm.trans (hC.apply_eq_one hi hj))
          simp [hi, hj]
        · simp [hi]
      · rw [h1, mul_one, Matrix.mul_apply]
        calc ∑ l : Fin r, (Matrix.of fun i l ↦ if i ∈ X l then (1 : R) else 0) i l *
              (Matrix.of fun l j ↦ if j ∈ Y l then (1 : R) else 0) l j
            ≤ ∑ _l : Fin r, (1 : R) := Finset.sum_le_sum fun l _ ↦ by
              simp only [Matrix.of_apply]; split_ifs <;> simp
          _ = (r : R) := by simp
  · rintro ⟨U, V, hU, hV, hlo, hhi⟩
    refine ⟨fun l ↦ {i | U i l = 1}, fun l ↦ {j | V l j = 1}, ?_⟩
    rw [isOnesRectCover_iff]
    refine ⟨?_, ?_⟩
    · intro l i j hi hj
      have hpos : (1 : R) ≤ (U * V) i j := by
        rw [Matrix.mul_apply, show (1 : R) = U i l * V l j by rw [hi, hj, mul_one]]
        exact Finset.single_le_sum
          (fun k _ ↦ mul_nonneg (hU.nonneg i k) (hV.nonneg k j)) (Finset.mem_univ l)
      rcases hA.apply i j with h0 | h1
      · exfalso
        have hle := hhi i j
        rw [h0, mul_zero] at hle
        exact not_lt_of_ge (hpos.trans hle) zero_lt_one
      · exact h1
    · intro i j hij
      by_contra hnot
      push Not at hnot
      have hle := hlo i j
      rw [hij, Matrix.mul_apply] at hle
      have h0 : ∑ l : Fin r, U i l * V l j = 0 := Finset.sum_eq_zero fun l _ ↦ by
        rcases hU.apply i l with h10 | h11
        · simp [h10]
        · rcases hV.apply l j with h20 | h21
          · simp [h20]
          · exact absurd h21 (hnot l h11)
      rw [h0] at hle
      exact not_lt_of_ge hle zero_lt_one

/-- **Fractional binary rank factorization characterization** (`main.tex:202-204`):
for any `{0, 1}`-matrix `A : Matrix m n ℝ`, `bp_f(A)` equals the infimum of `∑ k, Λ k` over all
`r : ℕ`, `{0, 1}`-matrices `U : Matrix m (Fin r) ℝ`, `V : Matrix (Fin r) n ℝ`, and diagonal
weights `Λ : Fin r → ℝ` in `[0, 1]` satisfying `U * diagonal Λ * V = A`. -/
theorem fracBicliquePartitionNum_eq_sInf_factorization [Finite m] [Finite n]
    {A : Matrix m n ℝ} (hA : IsZeroOne A) :
    fracBicliquePartitionNum A =
      sInf {v : ℝ | ∃ (r : ℕ) (U : Matrix m (Fin r) ℝ) (Λ : Fin r → ℝ) (V : Matrix (Fin r) n ℝ),
        IsZeroOne U ∧ IsZeroOne V ∧ (∀ k, 0 ≤ Λ k ∧ Λ k ≤ 1) ∧
        U * Matrix.diagonal Λ * V = A ∧ ∑ k : Fin r, Λ k = v} := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  let S := {v : ℝ | ∃ (r : ℕ) (U : Matrix m (Fin r) ℝ) (Λ : Fin r → ℝ) (V : Matrix (Fin r) n ℝ),
    IsZeroOne U ∧ IsZeroOne V ∧ (∀ k, 0 ≤ Λ k ∧ Λ k ≤ 1) ∧
    U * Matrix.diagonal Λ * V = A ∧ ∑ k : Fin r, Λ k = v}
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨_, _, Λ, _, _, _, hΛ, _, hv⟩ ↦
    hv ▸ Finset.sum_nonneg fun k _ ↦ (hΛ k).1⟩
  have hpart_to_S : ∀ w : Biclique A →₀ ℝ, IsFracBicliquePartition A w → totalWeight w ∈ S := by
    intro w hw
    let r := w.support.card
    let e : Fin r ≃ w.support := w.support.equivFin.symm
    let U : Matrix m (Fin r) ℝ := Matrix.of fun i k ↦ if i ∈ (e k).1.rows then 1 else 0
    let V : Matrix (Fin r) n ℝ := Matrix.of fun k j ↦ if j ∈ (e k).1.cols then 1 else 0
    refine ⟨r, U, fun k ↦ w (e k).1, V,
      isZeroOne_iff.mpr (fun _ _ ↦ by simp only [U, Matrix.of_apply]; split_ifs <;> simp),
      isZeroOne_iff.mpr (fun _ _ ↦ by simp only [V, Matrix.of_apply]; split_ifs <;> simp),
      fun k ↦ ⟨hw.nonneg _, ?_⟩, ?_, ?_⟩
    · obtain ⟨i₀, hi₀⟩ := (e k).1.rows_nonempty
      obtain ⟨j₀, hj₀⟩ := (e k).1.cols_nonempty
      have h1 := hw.edgeWeight_eq_one ((e k).1.all_ones hi₀ hj₀)
      rw [← h1, edgeWeight_eq_sum]
      have hterm : w (e k).1 = w (e k).1 * (e k).1.toMatrix (K := ℝ) i₀ j₀ := by
        rw [(e k).1.toMatrix_apply_of_contains (Biclique.contains_of_mem hi₀ hj₀), mul_one]
      exact hterm.le.trans (Finset.single_le_sum
        (f := fun B : Biclique A ↦ w B * B.toMatrix (K := ℝ) i₀ j₀)
        (fun B _ ↦ mul_nonneg (hw.nonneg B) ((B.isZeroOne_toMatrix (K := ℝ)).nonneg i₀ j₀)) (e k).2)
    · ext i j
      rw [Matrix.mul_apply]
      have hsum :
          ∑ k : Fin r, (U * Matrix.diagonal fun k ↦ w (e k).1) i k * V k j = edgeWeight w i j := by
        rw [edgeWeight_eq_sum, ← Finset.sum_coe_sort w.support]
        refine Fintype.sum_equiv e _ _ fun k ↦ ?_
        simp only [Matrix.mul_diagonal, U, V, Matrix.of_apply]
        by_cases hc : (e k).1.Contains i j
        · rw [(e k).1.toMatrix_apply_of_contains hc, mul_one]
          simp [hc.mem_rows, hc.mem_cols]
        · rw [(e k).1.toMatrix_apply_of_not_contains hc, mul_zero]
          by_cases hi : i ∈ (e k).1.rows
          · have hj : j ∉ (e k).1.cols := fun hj ↦ hc (Biclique.contains_of_mem hi hj)
            simp [hi, hj]
          · simp [hi]
      rw [hsum]
      rcases hA.apply i j with h0 | h1
      · rw [h0, edgeWeight_eq_sum]
        refine Finset.sum_eq_zero fun B _ ↦ ?_
        have hnot : ¬ B.Contains i j := fun hc ↦
          zero_ne_one (h0.symm.trans (B.all_ones hc.mem_rows hc.mem_cols))
        rw [B.toMatrix_apply_of_not_contains hnot, mul_zero]
      · rw [h1, hw.edgeWeight_eq_one h1]
    · rw [totalWeight_eq_sum, ← Finset.sum_coe_sort w.support]
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · obtain ⟨w, hw⟩ := exists_isFracBicliquePartition (K := ℝ) A
      exact ⟨totalWeight w, hpart_to_S w hw⟩
    · rintro v ⟨r, U, Λ, V, hU, hV, hΛ, hfac, rfl⟩
      let rows : Fin r → Finset m := fun k ↦ Finset.univ.filter (fun i ↦ U i k = 1)
      let cols : Fin r → Finset n := fun k ↦ Finset.univ.filter (fun j ↦ V k j = 1)
      let act : Finset (Fin r) :=
        Finset.univ.filter fun k ↦ 0 < Λ k ∧ (rows k).Nonempty ∧ (cols k).Nonempty
      let mkB : ∀ k ∈ act, Biclique A := fun k hk ↦
        { rows := rows k
          cols := cols k
          rows_nonempty := (Finset.mem_filter.mp hk).2.2.1
          cols_nonempty := (Finset.mem_filter.mp hk).2.2.2
          all_ones := fun i hi j hj ↦ by
            have hkpos : 0 < Λ k := (Finset.mem_filter.mp hk).2.1
            have hui : U i k = 1 := (Finset.mem_filter.mp hi).2
            have hvj : V k j = 1 := (Finset.mem_filter.mp hj).2
            have hApos : 0 < A i j := by
              rw [← hfac, Matrix.mul_apply]
              have hterm : 0 < (U * Matrix.diagonal Λ) i k * V k j := by
                simp only [Matrix.mul_diagonal, hui, hvj, one_mul, mul_one]
                exact hkpos
              exact lt_of_lt_of_le hterm (Finset.single_le_sum
                (f := fun l ↦ (U * Matrix.diagonal Λ) i l * V l j)
                (fun l _ ↦ by
                  simp only [Matrix.mul_diagonal]
                  exact mul_nonneg (mul_nonneg (hU.nonneg i l) (hΛ l).1) (hV.nonneg l j))
                (Finset.mem_univ k))
            exact (hA.apply i j).resolve_left hApos.ne' }
      let w : Biclique A →₀ ℝ :=
        ∑ k ∈ act.attach, Finsupp.single (mkB k.1 k.2) (Λ k.1)
      have hw : IsFracBicliquePartition A w := by
        rw [isFracBicliquePartition_iff]
        refine ⟨fun B ↦ sum_single_nonneg act.attach (fun k ↦ mkB k.1 k.2) (fun k ↦ Λ k.1)
          (fun k _ ↦ (hΛ k.1).1) B, fun i j hij ↦ ?_⟩
        rw [edgeWeight_finset_sum]
        have hfac_ij := congr_fun (congr_fun hfac i) j
        rw [hij, Matrix.mul_apply] at hfac_ij
        rw [← hfac_ij]
        calc ∑ k ∈ act.attach, edgeWeight (Finsupp.single (mkB k.1 k.2) (Λ k.1)) i j
            = ∑ k ∈ act, (U * Matrix.diagonal Λ) i k * V k j := by
              rw [← Finset.sum_coe_sort act]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [edgeWeight_single, Matrix.mul_diagonal]
              by_cases hc : (mkB k.1 k.2).Contains i j
              · rw [(mkB k.1 k.2).toMatrix_apply_of_contains hc, mul_one]
                have hui : U i k.1 = 1 := (Finset.mem_filter.mp hc.mem_rows).2
                have hvj : V k.1 j = 1 := (Finset.mem_filter.mp hc.mem_cols).2
                rw [hui, hvj, one_mul, mul_one]
              · rw [(mkB k.1 k.2).toMatrix_apply_of_not_contains hc, mul_zero]
                rcases hU.apply i k.1 with h0 | h1
                · simp [h0]
                · rcases hV.apply k.1 j with h0' | h1'
                  · simp [h0']
                  · exact absurd (Biclique.contains_of_mem
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1'⟩)) hc
          _ = ∑ k : Fin r, (U * Matrix.diagonal Λ) i k * V k j := by
              refine Finset.sum_subset (Finset.subset_univ act) fun k _ hk ↦ ?_
              simp only [Matrix.mul_diagonal]
              by_cases hpos : 0 < Λ k
              · by_cases hui : U i k = 1
                · by_cases hvj : V k j = 1
                  · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos,
                      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩⟩,
                      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩⟩⟩) hk
                  · rw [(hV.apply k j).resolve_right hvj, mul_zero]
                · rw [(hU.apply i k).resolve_right hui, zero_mul, zero_mul]
              · have h0 : Λ k = 0 := le_antisymm (le_of_not_gt hpos) (hΛ k).1
                simp [h0]
      calc fracBicliquePartitionNum A
          ≤ totalWeight w := hw.fracBicliquePartitionNum_le
        _ = ∑ k ∈ act, Λ k := by
            rw [totalWeight_finset_sum]
            simp only [totalWeight_single]
            exact Finset.sum_attach act Λ
        _ ≤ ∑ k : Fin r, Λ k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ act) fun k _ _ ↦ (hΛ k).1
  · exact le_fracBicliquePartitionNum fun w hw ↦ csInf_le hS_bdd (hpart_to_S w hw)

/-- **Fractional Boolean rank factorization characterization** (`main.tex:207-209`):
for any `{0, 1}`-matrix `A : Matrix m n ℝ`, `bc_f(A)` equals the infimum of `∑ k, Λ k` over all
`r : ℕ`, `{0, 1}`-matrices `U : Matrix m (Fin r) ℝ`, `V : Matrix (Fin r) n ℝ`, and diagonal
weights `Λ : Fin r → ℝ` in `[0, 1]` satisfying `A ≤ U * diagonal Λ * V ≤ r • A` entrywise. -/
theorem fracBicliqueCoverNum_eq_sInf_factorization [Finite m] [Finite n]
    {A : Matrix m n ℝ} (hA : IsZeroOne A) :
    fracBicliqueCoverNum A =
      sInf {v : ℝ | ∃ (r : ℕ) (U : Matrix m (Fin r) ℝ) (Λ : Fin r → ℝ) (V : Matrix (Fin r) n ℝ),
        IsZeroOne U ∧ IsZeroOne V ∧ (∀ k, 0 ≤ Λ k ∧ Λ k ≤ 1) ∧
        (∀ i j, A i j ≤ (U * Matrix.diagonal Λ * V) i j) ∧
        (∀ i j, (U * Matrix.diagonal Λ * V) i j ≤ (r : ℝ) * A i j) ∧
        ∑ k : Fin r, Λ k = v} := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  let S := {v : ℝ | ∃ (r : ℕ) (U : Matrix m (Fin r) ℝ) (Λ : Fin r → ℝ) (V : Matrix (Fin r) n ℝ),
    IsZeroOne U ∧ IsZeroOne V ∧ (∀ k, 0 ≤ Λ k ∧ Λ k ≤ 1) ∧
    (∀ i j, A i j ≤ (U * Matrix.diagonal Λ * V) i j) ∧
    (∀ i j, (U * Matrix.diagonal Λ * V) i j ≤ (r : ℝ) * A i j) ∧
    ∑ k : Fin r, Λ k = v}
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨_, _, Λ, _, _, _, hΛ, _, _, hv⟩ ↦
    hv ▸ Finset.sum_nonneg fun k _ ↦ (hΛ k).1⟩
  have hcov_to_S : ∀ w : Biclique A →₀ ℝ, IsFracBicliqueCover A w →
      ∃ v ∈ S, v ≤ totalWeight w := by
    intro w hw
    let r := w.support.card
    let e : Fin r ≃ w.support := w.support.equivFin.symm
    let Λ : Fin r → ℝ := fun k ↦ min (w (e k).1) 1
    let U : Matrix m (Fin r) ℝ := Matrix.of fun i k ↦ if i ∈ (e k).1.rows then 1 else 0
    let V : Matrix (Fin r) n ℝ := Matrix.of fun k j ↦ if j ∈ (e k).1.cols then 1 else 0
    refine ⟨∑ k : Fin r, Λ k, ⟨r, U, Λ, V,
      isZeroOne_iff.mpr (fun _ _ ↦ by simp only [U, Matrix.of_apply]; split_ifs <;> simp),
      isZeroOne_iff.mpr (fun _ _ ↦ by simp only [V, Matrix.of_apply]; split_ifs <;> simp),
      fun k ↦ ⟨le_min (hw.nonneg _) zero_le_one, min_le_right _ _⟩,
      ?_, ?_, rfl⟩, ?_⟩
    · intro i j
      rw [Matrix.mul_apply]
      rcases hA.apply i j with h0 | h1
      · rw [h0]
        exact Finset.sum_nonneg fun k _ ↦ by
          simp only [Matrix.mul_diagonal, U, V, Matrix.of_apply]
          have hΛ0 : 0 ≤ Λ k := le_min (hw.nonneg _) zero_le_one
          split_ifs <;> nlinarith
      · rw [h1]
        by_cases hbig : ∃ k : Fin r, i ∈ (e k).1.rows ∧ j ∈ (e k).1.cols ∧ 1 ≤ w (e k).1
        · obtain ⟨k₀, hi₀, hj₀, hwk₀⟩ := hbig
          have hterm : (1 : ℝ) = (U * Matrix.diagonal Λ) i k₀ * V k₀ j := by
            simp [U, V, Matrix.mul_diagonal, Λ, hi₀, hj₀, min_eq_right hwk₀]
          rw [hterm]
          exact Finset.single_le_sum
            (f := fun k ↦ (U * Matrix.diagonal Λ) i k * V k j)
            (fun k _ ↦ by
              simp only [Matrix.mul_diagonal, U, V, Matrix.of_apply]
              have hΛ0 : 0 ≤ Λ k := le_min (hw.nonneg _) zero_le_one
              split_ifs <;> nlinarith)
            (Finset.mem_univ k₀)
        · push Not at hbig
          have hsum : ∑ k : Fin r, (U * Matrix.diagonal Λ) i k * V k j = edgeWeight w i j := by
            rw [edgeWeight_eq_sum, ← Finset.sum_coe_sort w.support]
            refine Fintype.sum_equiv e _ _ fun k ↦ ?_
            simp only [Matrix.mul_diagonal, U, V, Matrix.of_apply]
            by_cases hc : (e k).1.Contains i j
            · have hlt : w (e k).1 < 1 := hbig k hc.mem_rows hc.mem_cols
              rw [(e k).1.toMatrix_apply_of_contains hc, mul_one]
              simp [Λ, hc.mem_rows, hc.mem_cols, min_eq_left hlt.le]
            · rw [(e k).1.toMatrix_apply_of_not_contains hc, mul_zero]
              by_cases hi : i ∈ (e k).1.rows
              · have hj : j ∉ (e k).1.cols := fun hj ↦ hc (Biclique.contains_of_mem hi hj)
                simp [hi, hj]
              · simp [hi]
          rw [hsum]
          exact hw.one_le_edgeWeight h1
    · intro i j
      rw [Matrix.mul_apply]
      rcases hA.apply i j with h0 | h1
      · rw [h0, mul_zero]
        refine le_of_eq (Finset.sum_eq_zero fun k _ ↦ ?_)
        simp only [Matrix.mul_diagonal, U, V, Matrix.of_apply]
        by_cases hi : i ∈ (e k).1.rows
        · have hj : j ∉ (e k).1.cols := fun hj ↦
            zero_ne_one (h0.symm.trans ((e k).1.all_ones hi hj))
          simp [hi, hj]
        · simp [hi]
      · rw [h1, mul_one]
        calc ∑ k : Fin r, (U * Matrix.diagonal Λ) i k * V k j
            ≤ ∑ _k : Fin r, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
              simp only [Matrix.mul_diagonal, U, V, Matrix.of_apply]
              have hΛ0 : 0 ≤ Λ k := le_min (hw.nonneg _) zero_le_one
              have hΛ1 : Λ k ≤ 1 := min_le_right _ _
              split_ifs <;> linarith
          _ = (r : ℝ) := by simp
    · calc ∑ k : Fin r, Λ k
          ≤ ∑ k : Fin r, w (e k).1 := Finset.sum_le_sum fun k _ ↦ min_le_left _ _
        _ = totalWeight w := by
            rw [totalWeight_eq_sum, ← Finset.sum_coe_sort w.support]
            exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · obtain ⟨w, hw⟩ := exists_isFracBicliquePartition (K := ℝ) A
      obtain ⟨v, hvS, _⟩ := hcov_to_S w hw.isFracBicliqueCover
      exact ⟨v, hvS⟩
    · rintro v ⟨r, U, Λ, V, hU, hV, hΛ, hlo, hhi, rfl⟩
      let rows : Fin r → Finset m := fun k ↦ Finset.univ.filter (fun i ↦ U i k = 1)
      let cols : Fin r → Finset n := fun k ↦ Finset.univ.filter (fun j ↦ V k j = 1)
      let act : Finset (Fin r) :=
        Finset.univ.filter fun k ↦ 0 < Λ k ∧ (rows k).Nonempty ∧ (cols k).Nonempty
      let mkB : ∀ k ∈ act, Biclique A := fun k hk ↦
        { rows := rows k
          cols := cols k
          rows_nonempty := (Finset.mem_filter.mp hk).2.2.1
          cols_nonempty := (Finset.mem_filter.mp hk).2.2.2
          all_ones := fun i hi j hj ↦ by
            have hkpos : 0 < Λ k := (Finset.mem_filter.mp hk).2.1
            have hui : U i k = 1 := (Finset.mem_filter.mp hi).2
            have hvj : V k j = 1 := (Finset.mem_filter.mp hj).2
            have hpos : 0 < (U * Matrix.diagonal Λ * V) i j := by
              rw [Matrix.mul_apply]
              have hterm : 0 < (U * Matrix.diagonal Λ) i k * V k j := by
                simp only [Matrix.mul_diagonal, hui, hvj, one_mul, mul_one]
                exact hkpos
              exact lt_of_lt_of_le hterm (Finset.single_le_sum
                (f := fun l ↦ (U * Matrix.diagonal Λ) i l * V l j)
                (fun l _ ↦ by
                  simp only [Matrix.mul_diagonal]
                  exact mul_nonneg (mul_nonneg (hU.nonneg i l) (hΛ l).1) (hV.nonneg l j))
                (Finset.mem_univ k))
            rcases hA.apply i j with h0 | h1
            · exfalso
              have hle := hhi i j
              rw [h0, mul_zero] at hle
              linarith
            · exact h1 }
      let w : Biclique A →₀ ℝ :=
        ∑ k ∈ act.attach, Finsupp.single (mkB k.1 k.2) (Λ k.1)
      have hw : IsFracBicliqueCover A w := by
        rw [isFracBicliqueCover_iff]
        refine ⟨fun B ↦ sum_single_nonneg act.attach (fun k ↦ mkB k.1 k.2) (fun k ↦ Λ k.1)
          (fun k _ ↦ (hΛ k.1).1) B, fun i j hij ↦ ?_⟩
        have hlo_ij := hlo i j
        rw [hij, Matrix.mul_apply] at hlo_ij
        refine hlo_ij.trans_eq ?_
        rw [edgeWeight_finset_sum]
        symm
        calc ∑ k ∈ act.attach, edgeWeight (Finsupp.single (mkB k.1 k.2) (Λ k.1)) i j
            = ∑ k ∈ act, (U * Matrix.diagonal Λ) i k * V k j := by
              rw [← Finset.sum_coe_sort act]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [edgeWeight_single, Matrix.mul_diagonal]
              by_cases hc : (mkB k.1 k.2).Contains i j
              · rw [(mkB k.1 k.2).toMatrix_apply_of_contains hc, mul_one]
                have hui : U i k.1 = 1 := (Finset.mem_filter.mp hc.mem_rows).2
                have hvj : V k.1 j = 1 := (Finset.mem_filter.mp hc.mem_cols).2
                rw [hui, hvj, one_mul, mul_one]
              · rw [(mkB k.1 k.2).toMatrix_apply_of_not_contains hc, mul_zero]
                rcases hU.apply i k.1 with h0 | h1
                · simp [h0]
                · rcases hV.apply k.1 j with h0' | h1'
                  · simp [h0']
                  · exact absurd (Biclique.contains_of_mem
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1'⟩)) hc
          _ = ∑ k : Fin r, (U * Matrix.diagonal Λ) i k * V k j := by
              refine Finset.sum_subset (Finset.subset_univ act) fun k _ hk ↦ ?_
              simp only [Matrix.mul_diagonal]
              by_cases hpos : 0 < Λ k
              · by_cases hui : U i k = 1
                · by_cases hvj : V k j = 1
                  · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos,
                      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩⟩,
                      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩⟩⟩) hk
                  · rw [(hV.apply k j).resolve_right hvj, mul_zero]
                · rw [(hU.apply i k).resolve_right hui, zero_mul, zero_mul]
              · have h0 : Λ k = 0 := le_antisymm (le_of_not_gt hpos) (hΛ k).1
                simp [h0]
      calc fracBicliqueCoverNum A
          ≤ totalWeight w := hw.fracBicliqueCoverNum_le
        _ = ∑ k ∈ act, Λ k := by
            rw [totalWeight_finset_sum]
            simp only [totalWeight_single]
            exact Finset.sum_attach act Λ
        _ ≤ ∑ k : Fin r, Λ k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ act) fun k _ _ ↦ (hΛ k).1
  · refine le_fracBicliqueCoverNum fun w hw ↦ ?_
    obtain ⟨v, hvS, hvle⟩ := hcov_to_S w hw
    exact (csInf_le hS_bdd hvS).trans hvle

end Factorizations

/-! ### 4. Subbiclique Counting, Maximal Bicliques, and Column-Generation Bounds -/

section CombinatoricsAndPricing

variable {m n m' n' R : Type*}

/-- **Subbiclique counting formula** (`main.tex:212`): a biclique `B` with `m*` rows and `n*`
columns contains exactly `(2 ^ m* - 1) * (2 ^ n* - 1)` nonempty subbicliques. -/
theorem card_subbicliques [One R] {A : Matrix m n R} (B : Biclique A) :
    Nat.card {B' : Biclique A // B' ≤ B} = (2 ^ B.rows.card - 1) * (2 ^ B.cols.card - 1) := by
  classical
  let e : {B' : Biclique A // B' ≤ B} ≃
      {U : Finset m // U ∈ B.rows.powerset.erase ∅} ×
      {V : Finset n // V ∈ B.cols.powerset.erase ∅} :=
    { toFun := fun ⟨B', hB'⟩ ↦
        (⟨B'.rows, Finset.mem_erase.mpr
            ⟨B'.rows_nonempty.ne_empty, Finset.mem_powerset.mpr hB'.1⟩⟩,
         ⟨B'.cols, Finset.mem_erase.mpr
            ⟨B'.cols_nonempty.ne_empty, Finset.mem_powerset.mpr hB'.2⟩⟩)
      invFun := fun ⟨⟨U, hU⟩, ⟨V, hV⟩⟩ ↦
        ⟨{ rows := U
           cols := V
           rows_nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1
           cols_nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hV).1
           all_ones := fun _ hi _ hj ↦
             B.all_ones (Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2 hi)
               (Finset.mem_powerset.mp (Finset.mem_erase.mp hV).2 hj) },
          ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2,
           Finset.mem_powerset.mp (Finset.mem_erase.mp hV).2⟩⟩
      left_inv := fun ⟨B', _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.empty_mem_powerset B.rows),
    Finset.card_erase_of_mem (Finset.empty_mem_powerset B.cols),
    Finset.card_powerset, Finset.card_powerset]

/-- **Maximal-biclique sufficiency for `bc_f(A)`** (`main.tex:216`): every feasible fractional
biclique cover can be replaced by one supported solely on inclusion-wise maximal bicliques with
the same total weight. -/
theorem exists_maximal_fracBicliqueCover_le [Finite m] [Finite n] [One R]
    {A : Matrix m n R} {w : Biclique A →₀ ℝ} (hw : IsFracBicliqueCover A w) :
    ∃ w' : Biclique A →₀ ℝ,
      IsFracBicliqueCover A w' ∧
      (∀ B ∈ w'.support, IsMaximalBiclique B) ∧
      totalWeight w' = totalWeight w := by
  classical
  choose maxOf hle hmax using fun B : Biclique A ↦ exists_isMaximalBiclique_ge B
  let w' : Biclique A →₀ ℝ := w.mapDomain maxOf
  refine ⟨w', ?_, fun B hB ↦ ?_, ?_⟩
  · rw [isFracBicliqueCover_iff]
    refine ⟨fun B ↦ Finsupp.mapDomain_nonneg hw.nonneg B, fun i j hij ↦ ?_⟩
    refine (hw.one_le_edgeWeight hij).trans ?_
    rw [edgeWeight_eq_sum, edgeWeight_mapDomain]
    refine Finset.sum_le_sum fun B _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg B)
    by_cases hc : B.Contains i j
    · have hc' : (maxOf B).Contains i j :=
        Biclique.contains_of_mem ((hle B).1 hc.mem_rows) ((hle B).2 hc.mem_cols)
      rw [B.toMatrix_apply_of_contains hc, (maxOf B).toMatrix_apply_of_contains hc']
    · rw [B.toMatrix_apply_of_not_contains hc]
      exact ((maxOf B).isZeroOne_toMatrix (K := ℝ)).nonneg i j
  · have hmem : B ∈ w.support.image maxOf := Finsupp.mapDomain_support hB
    obtain ⟨B₀, _, rfl⟩ := Finset.mem_image.mp hmem
    exact hmax B₀
  · exact totalWeight_mapDomain maxOf w

/-- **Maximal bicliques of a Kronecker product** (`main.tex:733`): for `{0, 1}`-matrices `A₁` and
`A₂` over a semiring with `1 ≠ 0`, a biclique `B` of `A₁ ⊗ₖ A₂` is inclusion-wise maximal iff it
is the Kronecker product `B₁.kronecker B₂` of inclusion-wise maximal bicliques of `A₁` and `A₂`. -/
theorem isMaximalBiclique_kronecker_iff [MonoidWithZero R] [NeZero (1 : R)]
    {A₁ : Matrix m n R} {A₂ : Matrix m' n' R} (hA₁ : IsZeroOne A₁) (hA₂ : IsZeroOne A₂)
    (B : Biclique (A₁ ⊗ₖ A₂)) :
    IsMaximalBiclique B ↔
      ∃ (B₁ : Biclique A₁) (B₂ : Biclique A₂),
        IsMaximalBiclique B₁ ∧ IsMaximalBiclique B₂ ∧ B = B₁.kronecker B₂ := by
  classical
  constructor
  · intro hmax
    let B₁ : Biclique A₁ :=
      { rows := B.rows.image Prod.fst
        cols := B.cols.image Prod.fst
        rows_nonempty := B.rows_nonempty.image _
        cols_nonempty := B.cols_nonempty.image _
        all_ones := by
          intro i₁ hi₁ j₁ hj₁
          obtain ⟨⟨_, i₂⟩, hi, rfl⟩ := Finset.mem_image.mp hi₁
          obtain ⟨⟨_, j₂⟩, hj, rfl⟩ := Finset.mem_image.mp hj₁
          exact ((mul_eq_one_iff_of_isZeroOne (hA₁.apply _ _) (hA₂.apply _ _)).mp
            (B.all_ones hi hj)).1 }
    let B₂ : Biclique A₂ :=
      { rows := B.rows.image Prod.snd
        cols := B.cols.image Prod.snd
        rows_nonempty := B.rows_nonempty.image _
        cols_nonempty := B.cols_nonempty.image _
        all_ones := by
          intro i₂ hi₂ j₂ hj₂
          obtain ⟨⟨i₁, _⟩, hi, rfl⟩ := Finset.mem_image.mp hi₂
          obtain ⟨⟨j₁, _⟩, hj, rfl⟩ := Finset.mem_image.mp hj₂
          exact ((mul_eq_one_iff_of_isZeroOne (hA₁.apply _ _) (hA₂.apply _ _)).mp
            (B.all_ones hi hj)).2 }
    have hle : B ≤ B₁.kronecker B₂ := by
      refine Biclique.le_iff.mpr ⟨?_, ?_⟩
      · rw [Biclique.kronecker_rows]
        exact fun ⟨i₁, i₂⟩ hi ↦ Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem Prod.fst hi, Finset.mem_image_of_mem Prod.snd hi⟩
      · rw [Biclique.kronecker_cols]
        exact fun ⟨j₁, j₂⟩ hj ↦ Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem Prod.fst hj, Finset.mem_image_of_mem Prod.snd hj⟩
    have heq : B₁.kronecker B₂ = B := hmax.eq_of_le hle
    refine ⟨B₁, B₂, ?_, ?_, heq.symm⟩
    · rw [isMaximalBiclique_iff]
      intro B₁' hB₁'
      have hle' : B ≤ B₁'.kronecker B₂ := by
        rw [← heq, Biclique.le_iff, Biclique.kronecker_rows, Biclique.kronecker_cols,
          Biclique.kronecker_rows, Biclique.kronecker_cols]
        exact ⟨Finset.product_subset_product_left (Biclique.le_iff.mp hB₁').1,
          Finset.product_subset_product_left (Biclique.le_iff.mp hB₁').2⟩
      have heq' := hmax.eq_of_le hle'
      rw [← heq] at heq'
      obtain ⟨i₂, hi₂⟩ := B₂.rows_nonempty
      obtain ⟨j₂, hj₂⟩ := B₂.cols_nonempty
      refine Biclique.ext ?_ ?_
      · ext i₁
        have hmem := congrArg (fun X : Biclique (A₁ ⊗ₖ A₂) ↦ (i₁, i₂) ∈ X.rows) heq'
        simpa [hi₂] using hmem
      · ext j₁
        have hmem := congrArg (fun X : Biclique (A₁ ⊗ₖ A₂) ↦ (j₁, j₂) ∈ X.cols) heq'
        simpa [hj₂] using hmem
    · rw [isMaximalBiclique_iff]
      intro B₂' hB₂'
      have hle' : B ≤ B₁.kronecker B₂' := by
        rw [← heq, Biclique.le_iff, Biclique.kronecker_rows, Biclique.kronecker_cols,
          Biclique.kronecker_rows, Biclique.kronecker_cols]
        exact ⟨Finset.product_subset_product_right (Biclique.le_iff.mp hB₂').1,
          Finset.product_subset_product_right (Biclique.le_iff.mp hB₂').2⟩
      have heq' := hmax.eq_of_le hle'
      rw [← heq] at heq'
      obtain ⟨i₁, hi₁⟩ := B₁.rows_nonempty
      obtain ⟨j₁, hj₁⟩ := B₁.cols_nonempty
      refine Biclique.ext ?_ ?_
      · ext i₂
        have hmem := congrArg (fun X : Biclique (A₁ ⊗ₖ A₂) ↦ (i₁, i₂) ∈ X.rows) heq'
        simpa [hi₁] using hmem
      · ext j₂
        have hmem := congrArg (fun X : Biclique (A₁ ⊗ₖ A₂) ↦ (j₁, j₂) ∈ X.cols) heq'
        simpa [hj₁] using hmem
  · rintro ⟨B₁, B₂, hmax₁, hmax₂, rfl⟩
    rw [isMaximalBiclique_iff]
    intro B' hle
    let B₁' : Biclique A₁ :=
      { rows := B'.rows.image Prod.fst
        cols := B'.cols.image Prod.fst
        rows_nonempty := B'.rows_nonempty.image _
        cols_nonempty := B'.cols_nonempty.image _
        all_ones := by
          intro i₁ hi₁ j₁ hj₁
          obtain ⟨⟨_, i₂⟩, hi, rfl⟩ := Finset.mem_image.mp hi₁
          obtain ⟨⟨_, j₂⟩, hj, rfl⟩ := Finset.mem_image.mp hj₁
          exact ((mul_eq_one_iff_of_isZeroOne (hA₁.apply _ _) (hA₂.apply _ _)).mp
            (B'.all_ones hi hj)).1 }
    let B₂' : Biclique A₂ :=
      { rows := B'.rows.image Prod.snd
        cols := B'.cols.image Prod.snd
        rows_nonempty := B'.rows_nonempty.image _
        cols_nonempty := B'.cols_nonempty.image _
        all_ones := by
          intro i₂ hi₂ j₂ hj₂
          obtain ⟨⟨i₁, _⟩, hi, rfl⟩ := Finset.mem_image.mp hi₂
          obtain ⟨⟨j₁, _⟩, hj, rfl⟩ := Finset.mem_image.mp hj₂
          exact ((mul_eq_one_iff_of_isZeroOne (hA₁.apply _ _) (hA₂.apply _ _)).mp
            (B'.all_ones hi hj)).2 }
    have h₁ : B₁ ≤ B₁' := by
      obtain ⟨i₂, hi₂⟩ := B₂.rows_nonempty
      obtain ⟨j₂, hj₂⟩ := B₂.cols_nonempty
      have hler := (Biclique.le_iff.mp hle).1
      have hlec := (Biclique.le_iff.mp hle).2
      rw [Biclique.kronecker_rows] at hler
      rw [Biclique.kronecker_cols] at hlec
      exact Biclique.le_iff.mpr
        ⟨fun i₁ hi₁ ↦ Finset.mem_image.mpr
            ⟨(i₁, i₂), hler (Finset.mem_product.mpr ⟨hi₁, hi₂⟩), rfl⟩,
         fun j₁ hj₁ ↦ Finset.mem_image.mpr
            ⟨(j₁, j₂), hlec (Finset.mem_product.mpr ⟨hj₁, hj₂⟩), rfl⟩⟩
    have h₂ : B₂ ≤ B₂' := by
      obtain ⟨i₁, hi₁⟩ := B₁.rows_nonempty
      obtain ⟨j₁, hj₁⟩ := B₁.cols_nonempty
      have hler := (Biclique.le_iff.mp hle).1
      have hlec := (Biclique.le_iff.mp hle).2
      rw [Biclique.kronecker_rows] at hler
      rw [Biclique.kronecker_cols] at hlec
      exact Biclique.le_iff.mpr
        ⟨fun i₂ hi₂ ↦ Finset.mem_image.mpr
            ⟨(i₁, i₂), hler (Finset.mem_product.mpr ⟨hi₁, hi₂⟩), rfl⟩,
         fun j₂ hj₂ ↦ Finset.mem_image.mpr
            ⟨(j₁, j₂), hlec (Finset.mem_product.mpr ⟨hj₁, hj₂⟩), rfl⟩⟩
    have heq₁ : B₁' = B₁ := hmax₁.eq_of_le h₁
    have heq₂ : B₂' = B₂ := hmax₂.eq_of_le h₂
    have hle' : B' ≤ B₁.kronecker B₂ := by
      rw [← heq₁, ← heq₂, Biclique.le_iff, Biclique.kronecker_rows, Biclique.kronecker_cols]
      exact ⟨fun ⟨i₁, i₂⟩ hi ↦ Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem Prod.fst hi, Finset.mem_image_of_mem Prod.snd hi⟩,
        fun ⟨j₁, j₂⟩ hj ↦ Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem Prod.fst hj, Finset.mem_image_of_mem Prod.snd hj⟩⟩
    exact le_antisymm hle' hle

/-- **Pricing QUBO linearization equivalence** (`main.tex:738-746`): for binary variables
`r, c, s ∈ {0, 1}`, the McCormick inequalities `s ≤ r`, `s ≤ c`, and `r + c - 1 ≤ s` uniquely
force `s = r * c`. -/
theorem pricing_qubo_linearization_iff {r c s : ℝ}
    (hr : r = 0 ∨ r = 1) (hc : c = 0 ∨ c = 1) (hs : s = 0 ∨ s = 1) :
    (s ≤ r ∧ s ≤ c ∧ r + c - 1 ≤ s) ↔ s = r * c := by
  rcases hr with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num

/-- **Column-generation scaled dual lower bound** (`main.tex:763-765`): if a dual matrix `y`
satisfies `∑_{(i,j) ∈ B} y i j ≤ α` for all bicliques `B` of `A` with `α > 0`, then
`dualObjective A y / α ≤ bp_f(A)`. -/
theorem column_generation_dual_lower_bound [Finite m] [Finite n] [One R]
    {A : Matrix m n R} (y : m → n → ℝ) {α : ℝ} (hα : 0 < α)
    (hy : ∀ B : Biclique A, ∑ i ∈ B.rows, ∑ j ∈ B.cols, y i j ≤ α) :
    dualObjective A y / α ≤ fracBicliquePartitionNum A := by
  have hscaled : ∀ B : Biclique A, ∑ i ∈ B.rows, ∑ j ∈ B.cols, (y i j / α) ≤ 1 := by
    intro B
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    exact (div_le_one hα).mpr (hy B)
  rw [← dualObjective_div]
  exact le_fracBicliquePartitionNum_of_dual (fun i j ↦ y i j / α) hscaled

end CombinatoricsAndPricing

end Papers.arxiv_2502_06730
