module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Münch, Stephen Raach, "An Exact
   Solver for Submodular Knapsack Problems", arXiv:2507.16149, https://arxiv.org/abs/2507.16149.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16149.Algorithms

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum

/-!
# Benchmark Problem Instances, Appendix Analysis of `U_dom`, and Non-Vacuity Witnesses

This module formalizes Section 4.1 (`main.tex:592-610`), the Appendix (`main.tex:1199-1283`),
and non-vacuity / sharpness witnesses for Sabine Münch and Stephen Raach, *An Exact Solver
for Maximizing a Submodular Function Subject to a Knapsack Constraint* (`arXiv:2507.16149`).

## Main definitions

- `weightedCoverageInstance`: Weighted Coverage (`COV`, `main.tex:593-597`) directly reusing
  `Cslib.Algorithms.Lean.Submodular.weightedCoverage`.
- `facilityLocationObj`, `facilityLocationInstance`: Facility Location (`LOC`,
  `main.tex:599-603`).
- `bipartiteInfluenceObj`, `bipartiteInfluenceInstance`: Bipartite Influence (`INF`,
  `main.tex:605-609`).
- `uMod`, `alg5Trace`, `alg6Trace`, `sakaueBeta`, `sakaueBetaProd`, `uDom`:
  Sakaue–Ishihata's heuristic `u_mod` / `u_dom`, Algorithm 5, and Algorithm 6
  (Appendix, `main.tex:1207-1280`).

## Main results

- `setMarginalGain_le_uMod`: upper-bound property of `u_mod(Y)` (`main.tex:1211`).
- `alg6Trace_remaining_eq_sdiff`: loop invariant of Algorithm 6 showing that the active pool
  equals `C(S) \ X_{1:i-1}` at every iteration (`main.tex:1280`).
- `alg5Loop_misses_discarded_element`: concrete 4-element instance witnessing the Appendix
  discrepancy in Sakaue–Ishihata's description of Algorithm 5 (`main.tex:1256-1259`).
- `nonvacuity_theorem_earlyPruning`, `nonvacuity_theorem_candidateReduction`,
  `exists_kv_lt_fkv`, `exists_greedyOrder_ne_lazyGreedyOrder`: unconditional non-degenerate
  joint-hypothesis and sharpness witnesses (`main.tex:286-294`, `408`, `460`, `540`).
-/

public section

namespace Papers.arxiv_2507_16149

open Cslib.Algorithms.Lean.Submodular

/-! ## Section 4.1: Benchmark Problems (`COV`, `LOC`, `INF`, `main.tex:592-610`) -/

section BenchmarkObjectives

variable {ι : Type*}

/-- Single-customer facility location utility `max_{i ∈ X} v_i` (taking value `0` on `∅`)
(`main.tex:602`). -/
noncomputable def facilityLocationCustomer (v : ι → ℝ) (X : Finset ι) : ℝ :=
  if h : X.Nonempty then X.sup' h v else 0

theorem facilityLocationCustomer_empty (v : ι → ℝ) :
    facilityLocationCustomer v ∅ = 0 := by
  simp [facilityLocationCustomer]

theorem monotone_facilityLocationCustomer {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Monotone (facilityLocationCustomer v) := by
  intro A B hAB
  unfold facilityLocationCustomer
  by_cases hA : A.Nonempty
  · have hB : B.Nonempty := hA.mono hAB
    simp only [hA, hB, ↓reduceDIte]
    exact Finset.sup'_mono v hAB hA
  · by_cases hB : B.Nonempty
    · simp only [hA, hB, ↓reduceDIte]
      obtain ⟨b, hb⟩ := hB
      exact (hv b).trans (Finset.le_sup' v hb)
    · simp only [hA, hB, ↓reduceDIte, le_rfl]

theorem isSubmodular_facilityLocationCustomer [DecidableEq ι] {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (facilityLocationCustomer v) := by
  intro A B
  have hmono := monotone_facilityLocationCustomer hv
  have hunion :
      facilityLocationCustomer v (A ∪ B) =
        max (facilityLocationCustomer v A) (facilityLocationCustomer v B) := by
    unfold facilityLocationCustomer
    by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
    · have hAB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
      simp only [hA, hB, hAB, ↓reduceDIte]
      exact Finset.sup'_union hA hB v
    · have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      subst hB0
      have hnonneg : 0 ≤ A.sup' hA v := by
        obtain ⟨a, ha⟩ := hA
        exact (hv a).trans (Finset.le_sup' v ha)
      simp only [Finset.union_empty, hA, Finset.not_nonempty_empty, ↓reduceDIte]
      exact (max_eq_left hnonneg).symm
    · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      subst hA0
      have hnonneg : 0 ≤ B.sup' hB v := by
        obtain ⟨b, hb⟩ := hB
        exact (hv b).trans (Finset.le_sup' v hb)
      simp only [Finset.empty_union, hB, Finset.not_nonempty_empty, ↓reduceDIte]
      exact (max_eq_right hnonneg).symm
    · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      have hB0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      subst hA0; subst hB0
      simp
  have hinter :
      facilityLocationCustomer v (A ∩ B) ≤
        min (facilityLocationCustomer v A) (facilityLocationCustomer v B) :=
    le_min (hmono Finset.inter_subset_left) (hmono Finset.inter_subset_right)
  rw [hunion]
  linarith [max_add_min (facilityLocationCustomer v A) (facilityLocationCustomer v B)]

/-- Facility location objective `f(X) = ∑ j ∈ M, max_{i ∈ X} v_{i,j}` (`main.tex:602`). -/
noncomputable def facilityLocationObj {μ : Type*} (M : Finset μ) (v : ι → μ → ℝ)
    (X : Finset ι) : ℝ :=
  ∑ j ∈ M, facilityLocationCustomer (fun i ↦ v i j) X

/-- Single-target activation probability `1 - ∏_{i ∈ X : adj i} (1 - p_i)` (`main.tex:608`). -/
def bipartiteInfluenceTarget (adj : ι → Bool) (p : ι → ℝ) (X : Finset ι) : ℝ :=
  1 - ∏ i ∈ X.filter (fun i ↦ adj i = true), (1 - p i)

private lemma prod_filter_eq_prod_ite (adj : ι → Bool) (p : ι → ℝ) (X : Finset ι) :
    ∏ i ∈ X.filter (fun i ↦ adj i = true), (1 - p i) =
      ∏ i ∈ X, if adj i = true then 1 - p i else 1 := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]

private lemma prod_mem_Icc_zero_one {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (X : Finset ι) :
    0 ≤ ∏ i ∈ X, q i ∧ ∏ i ∈ X, q i ≤ 1 := by
  classical
  induction X using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact ⟨mul_nonneg (hq0 a) ih.1, by nlinarith [hq0 a, hq1 a, ih.1, ih.2]⟩

private lemma prod_anti_of_Icc {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    {A B : Finset ι} (hAB : A ⊆ B) :
    ∏ i ∈ B, q i ≤ ∏ i ∈ A, q i := by
  classical
  have hsplit : ∏ i ∈ B, q i = (∏ i ∈ A, q i) * ∏ i ∈ B \ A, q i := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAB]
  rw [hsplit]
  have hA := (prod_mem_Icc_zero_one hq0 hq1 A).1
  have hBA := (prod_mem_Icc_zero_one hq0 hq1 (B \ A)).2
  nlinarith

theorem bipartiteInfluenceTarget_empty (adj : ι → Bool) (p : ι → ℝ) :
    bipartiteInfluenceTarget adj p ∅ = 0 := by
  simp [bipartiteInfluenceTarget]

theorem monotone_bipartiteInfluenceTarget (adj : ι → Bool) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    Monotone (bipartiteInfluenceTarget adj p) := by
  intro A B hAB
  simp only [bipartiteInfluenceTarget, prod_filter_eq_prod_ite]
  let q : ι → ℝ := fun i ↦ if adj i = true then 1 - p i else 1
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ by dsimp [q]; split_ifs <;> linarith [hp1 i]
  have hq1 : ∀ i, q i ≤ 1 := fun i ↦ by dsimp [q]; split_ifs <;> linarith [hp0 i]
  have hle := prod_anti_of_Icc hq0 hq1 hAB
  dsimp only [q] at hle
  linarith

theorem isSubmodular_bipartiteInfluenceTarget [DecidableEq ι] (adj : ι → Bool) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (bipartiteInfluenceTarget adj p) := by
  rw [diminishing_returns_iff]
  intro A B x hAB hxB
  have hxA : x ∉ A := fun h ↦ hxB (hAB h)
  simp only [bipartiteInfluenceTarget, prod_filter_eq_prod_ite]
  let q : ι → ℝ := fun i ↦ if adj i = true then 1 - p i else 1
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ by dsimp [q]; split_ifs <;> linarith [hp1 i]
  have hq1 : ∀ i, q i ≤ 1 := fun i ↦ by dsimp [q]; split_ifs <;> linarith [hp0 i]
  have h1 : ∏ i ∈ insert x A, q i = q x * ∏ i ∈ A, q i := Finset.prod_insert hxA
  have h2 : ∏ i ∈ insert x B, q i = q x * ∏ i ∈ B, q i := Finset.prod_insert hxB
  have hprod_le : ∏ i ∈ B, q i ≤ ∏ i ∈ A, q i := prod_anti_of_Icc hq0 hq1 hAB
  have h1q : 0 ≤ 1 - q x := sub_nonneg.mpr (hq1 x)
  have hmul : (1 - q x) * ∏ i ∈ B, q i ≤ (1 - q x) * ∏ i ∈ A, q i :=
    mul_le_mul_of_nonneg_left hprod_le h1q
  change (1 - ∏ i ∈ insert x B, q i) - (1 - ∏ i ∈ B, q i) ≤
    (1 - ∏ i ∈ insert x A, q i) - (1 - ∏ i ∈ A, q i)
  rw [h1, h2]
  linarith

/-- Bipartite influence objective `f(X) = ∑ j ∈ M, (1 - ∏_{i ∈ X : (i, j) ∈ A} (1 - p_i))`
(`main.tex:608`). -/
def bipartiteInfluenceObj {μ : Type*} (M : Finset μ) (adj : ι → μ → Bool) (p : ι → ℝ)
    (X : Finset ι) : ℝ :=
  ∑ j ∈ M, bipartiteInfluenceTarget (fun i ↦ adj i j) p X

end BenchmarkObjectives

section BenchmarkInstances

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **(a) Weighted Coverage (`COV`, `main.tex:593-597`)**: constructs an `SKMInstance ι`
directly from `Cslib.Algorithms.Lean.Submodular.weightedCoverage`. -/
def weightedCoverageInstance {ε : Type*} [DecidableEq ε]
    (cover : ι → Finset ε) (v : ε → ℝ) (hv : ∀ e, 0 ≤ v e)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (B : ℝ) (hB : 0 ≤ B) : SKMInstance ι where
  val := weightedCoverage cover v
  weight := w
  budget := B
  submodular := isSubmodular_weightedCoverage cover hv
  monotone := monotone_weightedCoverage cover hv
  normalized := weightedCoverage_empty cover v
  weight_pos := hw
  budget_nonneg := hB

@[simp]
theorem weightedCoverageInstance_val {ε : Type*} [DecidableEq ε]
    (cover : ι → Finset ε) (v : ε → ℝ) (hv : ∀ e, 0 ≤ v e)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (B : ℝ) (hB : 0 ≤ B) (X : Finset ι) :
    (weightedCoverageInstance cover v hv w hw B hB).val X = weightedCoverage cover v X := by
  rfl

@[simp]
theorem weightedCoverageInstance_weight {ε : Type*} [DecidableEq ε]
    (cover : ι → Finset ε) (v : ε → ℝ) (hv : ∀ e, 0 ≤ v e)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (B : ℝ) (hB : 0 ≤ B) (i : ι) :
    (weightedCoverageInstance cover v hv w hw B hB).weight i = w i := by
  rfl

@[simp]
theorem weightedCoverageInstance_budget {ε : Type*} [DecidableEq ε]
    (cover : ι → Finset ε) (v : ε → ℝ) (hv : ∀ e, 0 ≤ v e)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (B : ℝ) (hB : 0 ≤ B) :
    (weightedCoverageInstance cover v hv w hw B hB).budget = B := by
  rfl

/-- **(b) Facility Location (`LOC`, `main.tex:599-603`)**: constructs an `SKMInstance ι`. -/
noncomputable def facilityLocationInstance {μ : Type*} (M : Finset μ) (v : ι → μ → ℝ)
    (hv : ∀ i j, 0 ≤ v i j) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (B : ℝ) (hB : 0 ≤ B) :
    SKMInstance ι where
  val := facilityLocationObj M v
  weight := w
  budget := B
  submodular := isSubmodular_sum M fun j _ ↦
    isSubmodular_facilityLocationCustomer (fun i ↦ hv i j)
  monotone := fun _ _ hAB ↦ Finset.sum_le_sum fun j _ ↦
    monotone_facilityLocationCustomer (fun i ↦ hv i j) hAB
  normalized := by
    simp [facilityLocationObj, facilityLocationCustomer_empty]
  weight_pos := hw
  budget_nonneg := hB

@[simp]
theorem facilityLocationInstance_val {μ : Type*} (M : Finset μ) (v : ι → μ → ℝ)
    (hv : ∀ i j, 0 ≤ v i j) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (B : ℝ) (hB : 0 ≤ B)
    (X : Finset ι) :
    (facilityLocationInstance M v hv w hw B hB).val X = facilityLocationObj M v X := by
  rfl

@[simp]
theorem facilityLocationInstance_weight {μ : Type*} (M : Finset μ) (v : ι → μ → ℝ)
    (hv : ∀ i j, 0 ≤ v i j) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (B : ℝ) (hB : 0 ≤ B) (i : ι) :
    (facilityLocationInstance M v hv w hw B hB).weight i = w i := by
  rfl

@[simp]
theorem facilityLocationInstance_budget {μ : Type*} (M : Finset μ) (v : ι → μ → ℝ)
    (hv : ∀ i j, 0 ≤ v i j) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (B : ℝ) (hB : 0 ≤ B) :
    (facilityLocationInstance M v hv w hw B hB).budget = B := by
  rfl

/-- **(c) Bipartite Influence (`INF`, `main.tex:605-609`)**: constructs an `SKMInstance ι`. -/
def bipartiteInfluenceInstance {μ : Type*} (M : Finset μ) (adj : ι → μ → Bool)
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (B : ℝ) (hB : 0 ≤ B) : SKMInstance ι where
  val := bipartiteInfluenceObj M adj p
  weight := w
  budget := B
  submodular := isSubmodular_sum M fun j _ ↦
    isSubmodular_bipartiteInfluenceTarget (fun i ↦ adj i j) hp0 hp1
  monotone := fun _ _ hAB ↦ Finset.sum_le_sum fun j _ ↦
    monotone_bipartiteInfluenceTarget (fun i ↦ adj i j) hp0 hp1 hAB
  normalized := by
    simp [bipartiteInfluenceObj, bipartiteInfluenceTarget_empty]
  weight_pos := hw
  budget_nonneg := hB

@[simp]
theorem bipartiteInfluenceInstance_val {μ : Type*} (M : Finset μ) (adj : ι → μ → Bool)
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (B : ℝ) (hB : 0 ≤ B) (X : Finset ι) :
    (bipartiteInfluenceInstance M adj p hp0 hp1 w hw B hB).val X =
      bipartiteInfluenceObj M adj p X := by
  rfl

@[simp]
theorem bipartiteInfluenceInstance_weight {μ : Type*} (M : Finset μ) (adj : ι → μ → Bool)
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (B : ℝ) (hB : 0 ≤ B) (i : ι) :
    (bipartiteInfluenceInstance M adj p hp0 hp1 w hw B hB).weight i = w i := by
  rfl

@[simp]
theorem bipartiteInfluenceInstance_budget {μ : Type*} (M : Finset μ) (adj : ι → μ → Bool)
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (B : ℝ) (hB : 0 ≤ B) :
    (bipartiteInfluenceInstance M adj p hp0 hp1 w hw B hB).budget = B := by
  rfl

end BenchmarkInstances

/-! ## Appendix: Detailed Discussion of `U_dom` (`main.tex:1199-1283`) -/

section AppendixUdom

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sakaue–Ishihata's modular upper-bound heuristic `u_mod(Y)` at node `S` with candidate set `C`
(`main.tex:1207-1210`). -/
noncomputable def uMod (inst : SKMInstance ι) (S C Y : Finset ι) : ℝ :=
  fracKnapsackVal inst.weight (fun x ↦ inst.elemMarginalGain x (S ∪ Y))
    (inst.budget - inst.setWeight S) (C \ Y)

/-- Upper-bound property of `u_mod(Y)` (`main.tex:1211`): for any `X ⊆ C \ Y` with
`w(X) ≤ B - w(S)`, we have `f(X | S ∪ Y) ≤ u_mod(Y)`. -/
theorem setMarginalGain_le_uMod (inst : SKMInstance ι) {S C Y X : Finset ι}
    (hXsub : X ⊆ C \ Y) (hXwt : inst.setWeight X ≤ inst.budget - inst.setWeight S) :
    inst.setMarginalGain X (S ∪ Y) ≤ uMod inst S C Y := by
  rw [inst.setMarginalGain_eq_sub, Finset.union_comm X (S ∪ Y)]
  have h1 := inst.val_union_le_add_sum_marginalGain (S ∪ Y) X
  have h2 : ∑ x ∈ X, inst.elemMarginalGain x (S ∪ Y) ≤ uMod inst S C Y := by
    unfold uMod
    refine sum_le_fracKnapsackVal (fun x _ ↦ inst.elemMarginalGain_nonneg x (S ∪ Y)) hXsub ?_
    rwa [← inst.setWeight_eq_sum]
  linarith

omit [Fintype ι] [DecidableEq ι] in
private lemma finsetSortDesc_ne_nil_of_nonempty {key : ι → ℝ} {C : Finset ι} (hne : C.Nonempty) :
    finsetSortDesc key C ≠ [] := by
  classical
  intro hnil
  have hfin := finsetSortDesc_toFinset key C
  rw [hnil, List.toFinset_nil] at hfin
  exact hne.ne_empty hfin.symm

omit [Fintype ι] [DecidableEq ι] in
private lemma head_isMax_of_pairwise {key : ι → ℝ} :
    ∀ (l : List ι) (hlne : l ≠ []),
      (l.Pairwise fun a b ↦ key b ≤ key a) → ∀ x ∈ l, key x ≤ key (l.head hlne)
  | [], hlne, _, _, _ => absurd rfl hlne
  | a :: as, _, hpw, x, hx => by
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hx with rfl | hxas
    · exact le_rfl
    · exact hpw.1 x hxas

/-- Deterministic argmax element in a nonempty finite set `C_rem` maximizing
`f(c | S ∪ X) / w_c`, selected as the head of `finsetSortDesc`. -/
noncomputable def argmaxRelGain (inst : SKMInstance ι) (S X C_rem : Finset ι)
    (hne : C_rem.Nonempty) : ι :=
  (finsetSortDesc (fun c ↦ inst.relMarginalGain c (S ∪ X)) C_rem).head
    (finsetSortDesc_ne_nil_of_nonempty hne)

theorem argmaxRelGain_mem (inst : SKMInstance ι) (S X C_rem : Finset ι) (hne : C_rem.Nonempty) :
    argmaxRelGain inst S X C_rem hne ∈ C_rem := by
  unfold argmaxRelGain
  have hmem := List.head_mem
    (l := finsetSortDesc (fun c ↦ inst.relMarginalGain c (S ∪ X)) C_rem)
    (finsetSortDesc_ne_nil_of_nonempty hne)
  exact (finsetSortDesc_toFinset (fun c ↦ inst.relMarginalGain c (S ∪ X)) C_rem).subset
    (List.mem_toFinset.mpr hmem)

theorem argmaxRelGain_isMax (inst : SKMInstance ι) (S X C_rem : Finset ι) (hne : C_rem.Nonempty)
    {c : ι} (hc : c ∈ C_rem) :
    inst.relMarginalGain c (S ∪ X) ≤
      inst.relMarginalGain (argmaxRelGain inst S X C_rem hne) (S ∪ X) := by
  unfold argmaxRelGain
  have hpw := finsetSortDesc_pairwise (fun z ↦ inst.relMarginalGain z (S ∪ X)) C_rem
  have hfin := finsetSortDesc_toFinset (fun z ↦ inst.relMarginalGain z (S ∪ X)) C_rem
  have hcmem : c ∈ finsetSortDesc (fun z ↦ inst.relMarginalGain z (S ∪ X)) C_rem :=
    List.mem_toFinset.mp (hfin.symm ▸ hc)
  exact head_isMax_of_pairwise _ (finsetSortDesc_ne_nil_of_nonempty hne) hpw c hcmem

/-- Execution trace of **Algorithm 5** (`alg5`, `main.tex:1217-1232`): records each addition
triple `(c_i, X_{1:i-1}, C_rem_i)` in chronological order, where `C_rem_i` is the active
candidate set in the while loop at the iteration when `c_i` is added to `X`. -/
noncomputable def alg5Trace (inst : SKMInstance ι) (S : Finset ι)
    (X C_rem : Finset ι) : List (ι × Finset ι × Finset ι) :=
  if hne : C_rem.Nonempty then
    let cStar := argmaxRelGain inst S X C_rem hne
    let C_next := C_rem.erase cStar
    @ite _ (inst.setWeight (insert cStar X) ≤ inst.budget - inst.setWeight S)
      (Classical.propDecidable _)
      ((cStar, X, C_rem) :: alg5Trace inst S (insert cStar X) C_next)
      (alg5Trace inst S X C_next)
  else []
termination_by C_rem.card
decreasing_by
  all_goals exact Finset.card_erase_lt_of_mem (argmaxRelGain_mem inst S X C_rem hne)

/-- Execution trace of **Algorithm 6** (`alg6`, `main.tex:1262-1278`): terminates (`break`)
immediately on the first `c*` whose inclusion would exceed `B - w(S)`. -/
noncomputable def alg6Trace (inst : SKMInstance ι) (S : Finset ι)
    (X C_rem : Finset ι) : List (ι × Finset ι × Finset ι) :=
  if hne : C_rem.Nonempty then
    let cStar := argmaxRelGain inst S X C_rem hne
    @ite _ (inst.setWeight (insert cStar X) ≤ inst.budget - inst.setWeight S)
      (Classical.propDecidable _)
      ((cStar, X, C_rem) :: alg6Trace inst S (insert cStar X) (C_rem.erase cStar))
      []
  else []
termination_by C_rem.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (argmaxRelGain_mem inst S X C_rem hne)

/-- Final set `X_{1:k}` constructed by a greedy trace. -/
def traceSelectedSet (tr : List (ι × Finset ι × Finset ι)) : Finset ι :=
  (tr.map Prod.fst).toFinset

/-- Single-factor `β_i := 1 - f(c_i | X_{1:i-1} ∪ S) / u_mod(X_{1:i-1})`
(`main.tex:1240`). -/
noncomputable def sakaueBeta (inst : SKMInstance ι) (S C : Finset ι)
    (c : ι) (Xprev : Finset ι) : ℝ :=
  1 - inst.elemMarginalGain c (S ∪ Xprev) / uMod inst S C Xprev

/-- Product `β_{1:k}` (`main.tex:1240-1243`): `0` if `u_mod(X_{1:i}) = 0` for any prefix
`X_{1:i}`, and `∏ i, β_i` otherwise. -/
noncomputable def sakaueBetaProd (inst : SKMInstance ι) (S C : Finset ι)
    (tr : List (ι × Finset ι × Finset ι)) : ℝ := by
  classical
  exact if (∃ entry ∈ tr, uMod inst S C entry.2.1 = 0) ∨
      uMod inst S C (traceSelectedSet tr) = 0 then
    0
  else
    (tr.map fun entry ↦ sakaueBeta inst S C entry.1 entry.2.1).prod

/-- Sakaue–Ishihata's heuristic `u_dom := f(X_{1:k} | S) / (1 - β_{1:k})`
(`main.tex:1246-1249`). -/
noncomputable def uDom (inst : SKMInstance ι) (S C : Finset ι)
    (tr : List (ι × Finset ι × Finset ι)) : ℝ :=
  inst.setMarginalGain (traceSelectedSet tr) S / (1 - sakaueBetaProd inst S C tr)

/-- **Loop invariant of Algorithm 6** (`main.tex:1280`): starting from `X = ∅` and candidate
set `C`, at every recorded step `(c_i, X_{1:i-1}, C_pool)` of Algorithm 6, the active pool
equals `C \ X_{1:i-1}` exactly, so every marginal gain `f(c | S ∪ X_{1:i-1})` needed to
compute `u_mod(X_{1:i-1})` is evaluated during Algorithm 6. -/
theorem alg6Trace_remaining_eq_sdiff (inst : SKMInstance ι) (S C : Finset ι) :
    ∀ entry ∈ alg6Trace inst S ∅ C, entry.2.2 = C \ entry.2.1 := by
  have hgen : ∀ (n : ℕ) (X C_rem : Finset ι), C_rem.card = n →
      X ⊆ C → C_rem = C \ X →
      ∀ entry ∈ alg6Trace inst S X C_rem, entry.2.2 = C \ entry.2.1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X C_rem hn hXC hCeq entry hentry
      rw [alg6Trace] at hentry
      by_cases hne : C_rem.Nonempty
      · simp only [hne, ↓reduceDIte] at hentry
        set cStar := argmaxRelGain inst S X C_rem hne
        have hc_mem : cStar ∈ C_rem := argmaxRelGain_mem inst S X C_rem hne
        classical
        split_ifs at hentry with hfit
        · rcases List.mem_cons.mp hentry with rfl | htail
          · exact hCeq
          · have hcC : cStar ∈ C := (Finset.mem_sdiff.mp (hCeq ▸ hc_mem)).1
            have hX'C : insert cStar X ⊆ C := Finset.insert_subset hcC hXC
            have hC'eq : C_rem.erase cStar = C \ insert cStar X := by
              rw [hCeq]
              ext z
              simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
              tauto
            have hcard_lt : (C_rem.erase cStar).card < n :=
              hn ▸ Finset.card_erase_lt_of_mem hc_mem
            exact ih _ hcard_lt (insert cStar X) (C_rem.erase cStar) rfl hX'C hC'eq entry htail
        · cases hentry
      · simp only [hne, ↓reduceDIte] at hentry
        cases hentry
  exact hgen C.card ∅ C rfl (Finset.empty_subset C) (by simp)

end AppendixUdom

/-! ## Concrete Witnesses: Appendix Algorithm 5 Discrepancy & Non-Vacuity / Sharpness -/

section Witnesses

/-! ### 4-Element Witness for the Appendix Algorithm 5 Discrepancy (`main.tex:1256-1259`) -/

private def alg5Cover : Fin 4 → Finset (Fin 5)
  | 0 => {0}
  | 1 => {1, 2}
  | 2 => {2, 3}
  | 3 => {4}

private noncomputable def alg5ElemVal : Fin 5 → ℝ
  | 0 => 20
  | 1 => 15
  | 2 => 1
  | 3 => (5 : ℝ) / 2
  | 4 => 2

private noncomputable def alg5Weight : Fin 4 → ℝ
  | 0 => 2
  | 1 => 2
  | 2 => (1 : ℝ) / 2
  | 3 => (1 : ℝ) / 2

/-- Concrete 4-item Weighted Coverage instance demonstrating the Appendix discrepancy in
Sakaue–Ishihata's description of Algorithm 5 (`main.tex:1256-1259`). -/
noncomputable def alg5WitnessInst : SKMInstance (Fin 4) :=
  weightedCoverageInstance alg5Cover alg5ElemVal
    (fun e ↦ by fin_cases e <;> norm_num [alg5ElemVal])
    alg5Weight
    (fun i ↦ by fin_cases i <;> norm_num [alg5Weight])
    3 (by norm_num)

private lemma alg5Witness_val_singleton :
    alg5WitnessInst.val {0} = 20 ∧ alg5WitnessInst.val {1} = 16 ∧
    alg5WitnessInst.val {2} = 7 / 2 ∧ alg5WitnessInst.val {3} = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [alg5WitnessInst, weightedCoverageInstance, weightedCoverage, alg5Cover, alg5ElemVal] <;>
    norm_num

private lemma alg5Witness_gain_at_0 :
    alg5WitnessInst.elemMarginalGain 1 {0} = 16 ∧
    alg5WitnessInst.elemMarginalGain 2 {0} = 7 / 2 ∧
    alg5WitnessInst.elemMarginalGain 3 {0} = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [SKMInstance.elemMarginalGain_eq_sub, alg5WitnessInst, weightedCoverageInstance,
      weightedCoverage, alg5Cover, alg5ElemVal] <;>
    norm_num

private lemma alg5Witness_gain_1_at_02 :
    alg5WitnessInst.elemMarginalGain 1 {0, 2} = 15 := by
  simp [SKMInstance.elemMarginalGain_eq_sub, alg5WitnessInst, weightedCoverageInstance,
    weightedCoverage, alg5Cover, alg5ElemVal]
  norm_num

private lemma argmaxRelGain_eq_of_strict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inst : SKMInstance ι) (S X C_rem : Finset ι) (hne : C_rem.Nonempty) (a : ι)
    (ha : a ∈ C_rem)
    (hstrict : ∀ c ∈ C_rem, c ≠ a →
      inst.relMarginalGain c (S ∪ X) < inst.relMarginalGain a (S ∪ X)) :
    argmaxRelGain inst S X C_rem hne = a := by
  by_contra hne_a
  have hmem := argmaxRelGain_mem inst S X C_rem hne
  have hmax := argmaxRelGain_isMax inst S X C_rem hne ha
  have hlt := hstrict _ hmem hne_a
  linarith

/-- **Appendix Discrepancy Witness (`main.tex:1256-1259`)**:
On the 4-item coverage instance `alg5WitnessInst` at root `S = ∅` with candidate set
`C = Finset.univ` (where every item satisfies `w_c ≤ B = 3`), Algorithm 5 discards element `1`
before adding `2` and then `3`; consequently, at the iteration where `X_{1:2} = {0, 2}` is
extended by `3`, element `1` belongs to `C \ X_{1:2}` (so it enters `u_mod(X_{1:2})`) yet is
absent from Algorithm 5's active candidate set `C_pool`, and its marginal gain
`f(1 | {0, 2}) = 15` is strictly smaller than its marginal gain `f(1 | {0}) = 16` when it was
discarded. -/
theorem alg5Loop_misses_discarded_element :
    (∀ c : Fin 4, alg5WitnessInst.weight c ≤ alg5WitnessInst.budget) ∧
    ∃ entry ∈ alg5Trace alg5WitnessInst ∅ ∅ Finset.univ,
      ∃ c : Fin 4, c ∈ (Finset.univ : Finset (Fin 4)) \ entry.2.1 ∧
        c ∉ entry.2.2 ∧
        alg5WitnessInst.elemMarginalGain c entry.2.1 < alg5WitnessInst.elemMarginalGain c {0} := by
  refine ⟨fun c ↦ by fin_cases c <;> norm_num [alg5WitnessInst, weightedCoverageInstance,
      alg5Weight], ?_⟩
  have h0_pick : argmaxRelGain alg5WitnessInst ∅ ∅ Finset.univ Finset.univ_nonempty = 0 := by
    refine argmaxRelGain_eq_of_strict _ _ _ _ _ 0 (Finset.mem_univ 0) fun c _ hc ↦ ?_
    rw [Finset.union_empty, SKMInstance.relMarginalGain_eq_div, SKMInstance.relMarginalGain_eq_div,
      alg5WitnessInst.elemMarginalGain_empty, alg5WitnessInst.elemMarginalGain_empty]
    match c with
    | 0 => exact absurd rfl hc
    | 1 =>
      rw [alg5Witness_val_singleton.1, alg5Witness_val_singleton.2.1]
      norm_num [alg5WitnessInst, weightedCoverageInstance, alg5Weight]
    | 2 =>
      rw [alg5Witness_val_singleton.1, alg5Witness_val_singleton.2.2.1]
      norm_num [alg5WitnessInst, weightedCoverageInstance, alg5Weight]
    | 3 =>
      rw [alg5Witness_val_singleton.1, alg5Witness_val_singleton.2.2.2]
      norm_num [alg5WitnessInst, weightedCoverageInstance, alg5Weight]
  set C1 : Finset (Fin 4) := (Finset.univ : Finset (Fin 4)).erase 0
  have hC1_ne : C1.Nonempty := ⟨1, by decide⟩
  have h1_pick : argmaxRelGain alg5WitnessInst ∅ {0} C1 hC1_ne = 1 := by
    refine argmaxRelGain_eq_of_strict _ _ _ _ _ 1 (by decide) fun c hc hne ↦ ?_
    rw [Finset.empty_union, SKMInstance.relMarginalGain_eq_div, SKMInstance.relMarginalGain_eq_div]
    match c with
    | 0 => exact absurd hc (by decide)
    | 1 => exact absurd rfl hne
    | 2 =>
      rw [alg5Witness_gain_at_0.1, alg5Witness_gain_at_0.2.1]
      norm_num [alg5WitnessInst, weightedCoverageInstance, alg5Weight]
    | 3 =>
      rw [alg5Witness_gain_at_0.1, alg5Witness_gain_at_0.2.2]
      norm_num [alg5WitnessInst, weightedCoverageInstance, alg5Weight]
  set C2 : Finset (Fin 4) := C1.erase 1
  have hC2_ne : C2.Nonempty := ⟨2, by decide⟩
  have h2_pick : argmaxRelGain alg5WitnessInst ∅ {0} C2 hC2_ne = 2 := by
    refine argmaxRelGain_eq_of_strict _ _ _ _ _ 2 (by decide) fun c hc hne ↦ ?_
    rw [Finset.empty_union, SKMInstance.relMarginalGain_eq_div, SKMInstance.relMarginalGain_eq_div]
    match c with
    | 0 => exact absurd hc (by decide)
    | 1 => exact absurd hc (by decide)
    | 2 => exact absurd rfl hne
    | 3 =>
      rw [alg5Witness_gain_at_0.2.1, alg5Witness_gain_at_0.2.2]
      norm_num [alg5WitnessInst, weightedCoverageInstance, alg5Weight]
  set C3 : Finset (Fin 4) := C2.erase 2
  have hC3_eq : C3 = {3} := by decide
  have hC3_ne : C3.Nonempty := ⟨3, by decide⟩
  have h3_pick : argmaxRelGain alg5WitnessInst ∅ {0, 2} C3 hC3_ne = 3 :=
    Finset.mem_singleton.mp (hC3_eq ▸ argmaxRelGain_mem alg5WitnessInst ∅ {0, 2} C3 hC3_ne)
  have hfit0 : alg5WitnessInst.setWeight ({0} : Finset (Fin 4)) ≤
      alg5WitnessInst.budget - alg5WitnessInst.setWeight ∅ := by
    simp [SKMInstance.setWeight_eq_sum, alg5WitnessInst, weightedCoverageInstance, alg5Weight]
    norm_num
  have hnofit1 : ¬ alg5WitnessInst.setWeight (insert (1 : Fin 4) {0}) ≤
      alg5WitnessInst.budget - alg5WitnessInst.setWeight ∅ := by
    simp [SKMInstance.setWeight_eq_sum, alg5WitnessInst, weightedCoverageInstance, alg5Weight]
    norm_num
  have hfit2 : alg5WitnessInst.setWeight (insert (2 : Fin 4) {0}) ≤
      alg5WitnessInst.budget - alg5WitnessInst.setWeight ∅ := by
    simp [SKMInstance.setWeight_eq_sum, alg5WitnessInst, weightedCoverageInstance, alg5Weight]
    norm_num
  have hfit3 : alg5WitnessInst.setWeight (insert (3 : Fin 4) {0, 2}) ≤
      alg5WitnessInst.budget - alg5WitnessInst.setWeight ∅ := by
    simp [SKMInstance.setWeight_eq_sum, alg5WitnessInst, weightedCoverageInstance, alg5Weight]
    norm_num
  have htrace_step : (3, ({0, 2} : Finset (Fin 4)), C3) ∈
      alg5Trace alg5WitnessInst ∅ ∅ Finset.univ := by
    have h0_eq : insert (0 : Fin 4) (∅ : Finset (Fin 4)) = {0} := by decide
    rw [alg5Trace]
    simp only [Finset.univ_nonempty, ↓reduceDIte, h0_pick, h0_eq, hfit0, ↓reduceIte, List.mem_cons]
    right
    rw [alg5Trace]
    simp only [show ((Finset.univ : Finset (Fin 4)).erase 0) = C1 from rfl, hC1_ne, ↓reduceDIte,
      h1_pick, hnofit1, ↓reduceIte]
    rw [alg5Trace]
    simp only [show C1.erase 1 = C2 from rfl, hC2_ne, ↓reduceDIte, h2_pick, hfit2, ↓reduceIte,
      List.mem_cons]
    right
    rw [alg5Trace]
    have h02 : insert (2 : Fin 4) ({0} : Finset (Fin 4)) = {0, 2} := by decide
    simp only [show C2.erase 2 = C3 from rfl, hC3_ne, ↓reduceDIte, h02, h3_pick, hfit3,
      ↓reduceIte, List.mem_cons, true_or]
  refine ⟨(3, {0, 2}, C3), htrace_step, 1, by decide, by decide, ?_⟩
  rw [alg5Witness_gain_1_at_02, alg5Witness_gain_at_0.1]
  norm_num

/-! ### Non-Vacuity & Sharpness Witnesses (Sections 2–3) -/

private def witCover : Fin 4 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {2, 3}
  | 3 => {3}

private def witElemVal : Fin 4 → ℝ
  | 0 => 10
  | 1 => 8
  | 2 => 6
  | 3 => 2

private def witWeight : Fin 4 → ℝ
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 1

/-- Non-degenerate 4-element Weighted Coverage instance with non-unit weights and genuine
submodularity used for joint-hypothesis non-vacuity and sharpness witnesses. -/
def witnessSKMInst : SKMInstance (Fin 4) :=
  weightedCoverageInstance witCover witElemVal
    (fun e ↦ by fin_cases e <;> norm_num [witElemVal])
    witWeight
    (fun i ↦ by fin_cases i <;> norm_num [witWeight])
    5 (by norm_num)

/-- Canonical lexicographic basic search tree on `witnessSKMInst`. -/
noncomputable def witnessTree : BasicSearchTree witnessSKMInst :=
  lexSearchTree witnessSKMInst

private lemma witness_vals :
    witnessSKMInst.val {0} = 18 ∧
    witnessSKMInst.val {1} = 14 ∧
    witnessSKMInst.val {2} = 8 ∧
    witnessSKMInst.val {3} = 2 ∧
    witnessSKMInst.elemMarginalGain 1 {0} = 6 ∧
    witnessSKMInst.elemMarginalGain 2 {0} = 8 ∧
    witnessSKMInst.elemMarginalGain 3 {0} = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [SKMInstance.elemMarginalGain_eq_sub, witnessSKMInst, weightedCoverageInstance,
      weightedCoverage, witCover, witElemVal] <;>
    norm_num

private lemma witness_feas0 : witnessSKMInst.IsFeasible ({0} : Finset (Fin 4)) := by
  rw [witnessSKMInst.isFeasible_iff, witnessSKMInst.setWeight_eq_sum]
  simp [witnessSKMInst, weightedCoverageInstance, witWeight]
  norm_num

private lemma witness_arc_empty_0 : (∅, ({0} : Finset (Fin 4))) ∈ witnessTree.arcs := by
  rw [witnessTree, mem_lexSearchTree_arcs_iff]
  refine ⟨witnessSKMInst.isFeasible_empty, witness_feas0, 0, by simp, by decide⟩

private lemma witness_cand0 : witnessTree.candidateSet {0} = {1, 2, 3} := by
  ext x
  rw [witnessTree, mem_lexSearchTree_candidateSet_iff]
  match x with
  | 0 => simp
  | 1 =>
    refine iff_of_true ⟨witness_feas0, ?_, by decide⟩ (by decide)
    rw [witnessSKMInst.isFeasible_iff, witnessSKMInst.setWeight_eq_sum]
    simp [witnessSKMInst, weightedCoverageInstance, witWeight]; norm_num
  | 2 =>
    refine iff_of_true ⟨witness_feas0, ?_, by decide⟩ (by decide)
    rw [witnessSKMInst.isFeasible_iff, witnessSKMInst.setWeight_eq_sum]
    simp [witnessSKMInst, weightedCoverageInstance, witWeight]; norm_num
  | 3 =>
    refine iff_of_true ⟨witness_feas0, ?_, by decide⟩ (by decide)
    rw [witnessSKMInst.isFeasible_iff, witnessSKMInst.setWeight_eq_sum]
    simp [witnessSKMInst, weightedCoverageInstance, witWeight]; norm_num

private lemma witness_fkv_12 : witnessSKMInst.fkv {0} {1, 2} = 29 := by
  have hcap : witnessSKMInst.budget - witnessSKMInst.setWeight {0} = 3 := by
    rw [witnessSKMInst.setWeight_eq_sum]
    simp [witnessSKMInst, weightedCoverageInstance, witWeight]; norm_num
  have hgr : IsGreedyList witnessSKMInst.weight (fun x ↦ witnessSKMInst.elemMarginalGain x {0})
      [(2 : Fin 4), 1] := by
    rw [isGreedyList_iff]
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
    rw [witness_vals.2.2.2.2.1, witness_vals.2.2.2.2.2.1]
    norm_num [witnessSKMInst, weightedCoverageInstance, witWeight]
  rw [witnessSKMInst.fkv_eq_add_linRelaxVal, witnessSKMInst.linRelaxVal_eq_fracKnapsackVal,
    hcap, fracKnapsackVal_eq_greedy (l := [2, 1]) (by norm_num)
      (fun x _ ↦ witnessSKMInst.weight_pos x)
      (fun x _ ↦ witnessSKMInst.elemMarginalGain_nonneg x {0})
      (by decide) (by decide) hgr]
  have hsum :
      ∑ x ∈ ({1, 2} : Finset (Fin 4)),
        greedyFracSol witnessSKMInst.weight 3 [2, 1] x * witnessSKMInst.elemMarginalGain x {0} =
      11 := by
    rw [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
    have hp2 : greedyFracSol witnessSKMInst.weight 3 [2, 1] 2 = 1 := by
      rw [greedyFracSol_cons]
      simp [witnessSKMInst, weightedCoverageInstance, witWeight]; norm_num
    have hp1 : greedyFracSol witnessSKMInst.weight 3 [2, 1] 1 = 1 / 2 := by
      rw [greedyFracSol_cons]
      have hne12 : (1 : Fin 4) ≠ 2 := by decide
      simp only [hne12, ↓reduceIte, greedyFracSol_cons, witnessSKMInst, weightedCoverageInstance,
        witWeight]
      norm_num
    rw [hp1, hp2, witness_vals.2.2.2.2.1, witness_vals.2.2.2.2.2.1]
    norm_num
  rw [witness_vals.1, hsum]
  norm_num

private lemma witness_val_le_26 (V' : Finset (Fin 4)) :
    witnessSKMInst.val V' ≤ 26 := by
  have hmono : witnessSKMInst.val V' ≤ witnessSKMInst.val Finset.univ :=
    witnessSKMInst.monotone (Finset.subset_univ V')
  have huniv : witnessSKMInst.val Finset.univ = 26 := by
    have hcov : Finset.univ.biUnion witCover = ({0, 1, 2, 3} : Finset (Fin 4)) := by decide
    simp only [witnessSKMInst, weightedCoverageInstance_val, weightedCoverage, hcov]
    simp [witElemVal]
    norm_num
  linarith

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 1 (`th15`)**:
on the 4-element coverage instance `witnessSKMInst` and `witnessTree`, at nonempty node `S = {0}`
with strict subset `l = [2, 1]` of `C({0}) = {1, 2, 3}`, all hypotheses of `theorem_earlyPruning`
(including `k ≥ 0` and `k ≥ f` over all feasible sets) and `EarlyPruningCond` hold simultaneously
for `k _ = 29` and nontrivial feasible `X = {1, 3}`. -/
theorem nonvacuity_theorem_earlyPruning :
    ∃ (S : Finset (Fin 4)) (hS : witnessSKMInst.IsFeasible S) (hne : S.Nonempty)
      (l : List (Fin 4)) (X : Finset (Fin 4)),
      (∀ V', witnessSKMInst.IsFeasible V' → (0 : ℝ) ≤ 29 ∧ witnessSKMInst.val V' ≤ 29) ∧
      l.toFinset ⊂ witnessTree.candidateSet S ∧
      X.Nonempty ∧ X ⊆ witnessTree.candidateSet S ∧
      witnessSKMInst.setWeight X ≤ witnessSKMInst.budget - witnessSKMInst.setWeight S ∧
      EarlyPruningCond witnessTree S hS hne l 29 := by
  have hne : ({0} : Finset (Fin 4)).Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  have hpar : witnessTree.parent {0} witness_feas0 hne = ∅ :=
    (witnessTree.eq_parent_of_arc witness_feas0 hne witness_arc_empty_0).symm
  have hcap : witnessSKMInst.budget - witnessSKMInst.setWeight {0} = 3 := by
    rw [witnessSKMInst.setWeight_eq_sum]
    simp [witnessSKMInst, weightedCoverageInstance, witWeight]; norm_num
  refine ⟨{0}, witness_feas0, hne, [2, 1], {1, 3}, ?_, ?_, ⟨1, by decide⟩, ?_, ?_, ?_⟩
  · intro V' _
    exact ⟨by norm_num, (witness_val_le_26 V').trans (by norm_num)⟩
  · rw [witness_cand0]; decide
  · rw [witness_cand0]; decide
  · rw [hcap, witnessSKMInst.setWeight_eq_sum]
    simp [witnessSKMInst, weightedCoverageInstance, witWeight]; norm_num
  · rw [earlyPruningCond_iff]
    refine ⟨by decide, by rw [witness_cand0]; decide, ?_, ?_, ?_, ?_⟩
    · rw [witnessSKMInst.isGreedyListAt_iff, isGreedyList_iff]
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
      rw [witness_vals.2.2.2.2.1, witness_vals.2.2.2.2.2.1]
      norm_num [witnessSKMInst, weightedCoverageInstance, witWeight]
    · rw [hcap, witnessSKMInst.setWeight_eq_sum]
      simp [witnessSKMInst, weightedCoverageInstance, witWeight]; norm_num
    · intro hjlt c hc
      rw [witness_cand0] at hc
      have hc3 : c = 3 := by
        have hmem : c ∈ ({3} : Finset (Fin 4)) := by
          have hsdiff : ({1, 2, 3} : Finset (Fin 4)) \ ([2, 1] : List (Fin 4)).toFinset = {3} := by
            decide
          rwa [← hsdiff]
        exact Finset.mem_singleton.mp hmem
      subst hc3
      have hj : criticalIndex witnessSKMInst.weight
          (witnessSKMInst.budget - witnessSKMInst.setWeight {0}) [(2 : Fin 4), 1] = 1 := by
        rw [hcap, criticalIndex_cons]
        have h1 : ¬ (3 : ℝ) ≤ witnessSKMInst.weight 2 := by
          norm_num [witnessSKMInst, weightedCoverageInstance, witWeight]
        have h2 : (3 : ℝ) - witnessSKMInst.weight 2 ≤ witnessSKMInst.weight 1 := by
          norm_num [witnessSKMInst, weightedCoverageInstance, witWeight]
        simp only [h1, ↓reduceIte, criticalIndex_cons, h2, add_zero]
      have hget : [(2 : Fin 4), 1][criticalIndex witnessSKMInst.weight
          (witnessSKMInst.budget - witnessSKMInst.setWeight {0}) [2, 1]]'hjlt = 1 := by
        simp only [hj, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hpar, hget, SKMInstance.relMarginalGain_eq_div, SKMInstance.relMarginalGain_eq_div,
        witnessSKMInst.elemMarginalGain_empty, witness_vals.2.2.2.1, witness_vals.2.2.2.2.1]
      norm_num [witnessSKMInst, weightedCoverageInstance, witWeight]
    · have hfin : ([2, 1] : List (Fin 4)).toFinset = {1, 2} := by decide
      rw [hfin, witness_fkv_12]

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 2 (`th13`)**:
on `witnessSKMInst` and `witnessTree` with `k _ = 31` (satisfying `k ≥ 0` and `k ≥ f` over all
feasible sets), at `S = {0}` we have `3 ∈ reductionSet witnessTree k {0}` and nontrivial
`X = {2} ⊆ (C({0})).erase 3` satisfying `w(X) ≤ B - w({0, 3})`. -/
theorem nonvacuity_theorem_candidateReduction :
    ∃ (S : Finset (Fin 4)) (r : Fin 4) (X : Finset (Fin 4)),
      (∀ V', witnessSKMInst.IsFeasible V' → (0 : ℝ) ≤ 31 ∧ witnessSKMInst.val V' ≤ 31) ∧
      witnessSKMInst.IsFeasible S ∧ S.Nonempty ∧
      r ∈ reductionSet witnessTree (fun _ ↦ 31) S ∧
      X.Nonempty ∧ X ⊆ (witnessTree.candidateSet S).erase r ∧
      witnessSKMInst.setWeight X ≤ witnessSKMInst.budget - witnessSKMInst.setWeight (S ∪ {r}) := by
  refine ⟨{0}, 3, {2}, ?_, witness_feas0, ⟨0, by decide⟩, ?_, ⟨2, by decide⟩, ?_, ?_⟩
  · intro V' _
    exact ⟨by norm_num, (witness_val_le_26 V').trans (by norm_num)⟩
  · rw [mem_reductionSet_iff, witness_cand0]
    refine ⟨by decide, ?_⟩
    have her : ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2} := by decide
    rw [her, witness_vals.2.2.2.2.2.2, witness_fkv_12]
    norm_num
  · rw [witness_cand0]; decide
  · rw [witnessSKMInst.setWeight_eq_sum, witnessSKMInst.setWeight_eq_sum]
    have h03 : ({0} : Finset (Fin 4)) ∪ {3} = {0, 3} := by decide
    rw [h03]
    simp [witnessSKMInst, weightedCoverageInstance, witWeight]; norm_num

/-- **Strictness of the `KV ≤ FKV` inequality (`main.tex:286-294`)**: on `witnessSKMInst` at
`S = {0}` and `J = {1, 2}`, we have `KV({0}, {1, 2}) = 26 < 29 = FKV({0}, {1, 2})`. -/
theorem exists_kv_lt_fkv :
    witnessSKMInst.kv {0} {1, 2} < witnessSKMInst.fkv {0} {1, 2} := by
  rw [witness_fkv_12]
  have hkv_le : witnessSKMInst.kv {0} {1, 2} ≤ 26 := by
    refine witnessSKMInst.kv_le_of_forall witness_feas0 fun X hXJ hXwt ↦ ?_
    have hcap : witnessSKMInst.budget - witnessSKMInst.setWeight {0} = 3 := by
      rw [witnessSKMInst.setWeight_eq_sum]
      simp [witnessSKMInst, weightedCoverageInstance, witWeight]; norm_num
    rw [hcap] at hXwt
    have h12 : ¬ (({1, 2} : Finset (Fin 4)) ⊆ X) := by
      intro hsub
      have hm := witnessSKMInst.setWeight_mono hsub
      have hw12 : witnessSKMInst.setWeight ({1, 2} : Finset (Fin 4)) = 4 := by
        rw [witnessSKMInst.setWeight_eq_sum]
        simp [witnessSKMInst, weightedCoverageInstance, witWeight]; norm_num
      linarith
    by_cases h1 : (1 : Fin 4) ∈ X
    · have h2 : (2 : Fin 4) ∉ X := fun h2 ↦ h12 (by intro z hz; fin_cases z <;> simp_all)
      have hXeq : X = {1} := by
        ext z; constructor
        · intro hz
          have hz12 := hXJ hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz12 ⊢
          rcases hz12 with rfl | rfl
          · rfl
          · exact absurd hz h2
        · intro hz; rw [Finset.mem_singleton.mp hz]; exact h1
      rw [hXeq, Finset.sum_singleton, witness_vals.1, witness_vals.2.2.2.2.1]; norm_num
    · by_cases h2 : (2 : Fin 4) ∈ X
      · have hXeq : X = {2} := by
          ext z; constructor
          · intro hz
            have hz12 := hXJ hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz12 ⊢
            rcases hz12 with rfl | rfl
            · exact absurd hz h1
            · rfl
          · intro hz; rw [Finset.mem_singleton.mp hz]; exact h2
        rw [hXeq, Finset.sum_singleton, witness_vals.1, witness_vals.2.2.2.2.2.1]; norm_num
      · have hXeq : X = ∅ := by
          ext z; simp only [Finset.notMem_empty, iff_false]
          intro hz
          have hz12 := hXJ hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz12
          rcases hz12 with rfl | rfl
          · exact h1 hz
          · exact h2 hz
        rw [hXeq, Finset.sum_empty, witness_vals.1]; norm_num
  linarith

/-- **Disagreement between greedy orders and `u^T_S`-greedy orders (`main.tex:408`)**:
on `witnessSKMInst` and `witnessTree` at `S = {0}` with the all-`false` decision function,
every strict linear order on `C({0})` that is a greedy order w.r.t. `{0}` puts `2` before `1`,
whereas every `u^T_{0}`-greedy order puts `1` before `2`; hence no total asymmetric order can be
both simultaneously. -/
theorem exists_greedyOrder_ne_lazyGreedyOrder :
    ∃ (S : Finset (Fin 4)) (hS : witnessSKMInst.IsFeasible S)
      (π : DecisionFn witnessSKMInst) (c d : Fin 4),
      c ∈ witnessTree.candidateSet S ∧ d ∈ witnessTree.candidateSet S ∧
      witnessSKMInst.relMarginalGain c S < witnessSKMInst.relMarginalGain d S ∧
      lazyRelMarginalGain witnessTree π S hS d < lazyRelMarginalGain witnessTree π S hS c := by
  have hne : ({0} : Finset (Fin 4)).Nonempty := ⟨0, by decide⟩
  have hpar : witnessTree.parent {0} witness_feas0 hne = ∅ :=
    (witnessTree.eq_parent_of_arc witness_feas0 hne witness_arc_empty_0).symm
  let π : DecisionFn witnessSKMInst := fun _ _ _ _ ↦ false
  refine ⟨{0}, witness_feas0, π, 1, 2,
    by rw [witness_cand0]; decide, by rw [witness_cand0]; decide, ?_, ?_⟩
  · rw [SKMInstance.relMarginalGain_eq_div, SKMInstance.relMarginalGain_eq_div,
      witness_vals.2.2.2.2.1, witness_vals.2.2.2.2.2.1]
    norm_num [witnessSKMInst, weightedCoverageInstance, witWeight]
  · rw [lazyRelMarginalGain_eq_div, lazyRelMarginalGain_eq_div,
      lazyEvalScheme_nonempty witnessTree π witness_feas0 hne 1,
      lazyEvalScheme_nonempty witnessTree π witness_feas0 hne 2]
    have hp1 : lazyEvalScheme witnessTree π (witnessTree.parent {0} witness_feas0 hne)
        (witnessTree.parent_feasible witness_feas0 hne) 1 = witnessSKMInst.val {1} := by
      simp only [hpar, lazyEvalScheme_empty]
    have hp2 : lazyEvalScheme witnessTree π (witnessTree.parent {0} witness_feas0 hne)
        (witnessTree.parent_feasible witness_feas0 hne) 2 = witnessSKMInst.val {2} := by
      simp only [hpar, lazyEvalScheme_empty]
    simp only [π, Bool.false_eq_true, ↓reduceIte, zero_mul, sub_zero, one_mul, zero_add, hp1, hp2]
    rw [witness_vals.2.1, witness_vals.2.2.1]
    norm_num [witnessSKMInst, weightedCoverageInstance, witWeight]

end Witnesses

attribute [nolint defsWithUnderscore]
  facilityLocationCustomer facilityLocationObj
  bipartiteInfluenceTarget bipartiteInfluenceObj
  weightedCoverageInstance facilityLocationInstance bipartiteInfluenceInstance
  uMod argmaxRelGain alg5Trace alg6Trace traceSelectedSet
  sakaueBeta sakaueBetaProd uDom
  alg5WitnessInst witnessSKMInst witnessTree

end Papers.arxiv_2507_16149
