module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter van Melkebeek, "From Dynamic
   Programs to Greedy Algorithms", arXiv:2508.00776, https://arxiv.org/abs/2508.00776. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 3: Knapsack — From Dynamic Programming to Greedy

This file formalizes Section 3 of Dieter van Melkebeek, *From Dynamic Programs to Greedy
Algorithms* (`arXiv:2508.00776`, `main.tex`, Section 3):

- The value version of **Knapsack** (`main.tex:351-357`) and the argument version of
  **Unit-Value Knapsack** (`main.tex:381-387`) with nonnegative integer weights
  $w_i \in \mathbb{Z}_{\ge 0}$, nonnegative real values $v_i \in \mathbb{R}_{\ge 0}$, and
  capacity $W \in \mathbb{Z}_{\ge 0}$.
- Equation `\eqref{eq:ks:OPT}` (`main.tex:365`), the Bellman equations `\eqref{eq:ks:bellman}`
  (`main.tex:369-373`), bottom-up DP table evaluation, and top-down solution retrieval
  (`main.tex:374`).
- Derivation of the lightest-first greedy algorithm for unit values (`sec:ks:greed`,
  `main.tex:376-419`):
  - the repaired unit-value Bellman equation (`eq:ks:bellman:rewritten`, `main.tex:391`)
    together with a concrete counterexample (`unitKnapsack_bellman_literal_counterexample`)
    documenting the index typo `OPT(i, w - w_i)` vs `OPT(i+1, w - w_i)` in the preprint;
  - the expanded equation `\eqref{eq:ks:expanded}` (`main.tex:395`), the separate monotonicity
    properties of `OPT(i, w)` in `i` and `w` (`main.tex:399-401`), and the resulting greedy
    choice property (`main.tex:403`);
  - Algorithm 4 (`alg:uks`, `main.tex:404-414`, with the loop increment `i ← i + 1` restored),
    its optimality derived directly from the Bellman expansion, and its equivalence to the
    longest feasible prefix of the weight-sorted items (`main.tex:418`).
-/

public section

namespace Papers.arxiv_2508_00776

/-! ### Knapsack feasibility, objective values, and optimal value table `OPT(i, w)` -/

/-- A subset $S \subseteq [n]$ is feasible for capacity $W$ if $\sum_{i \in S} w_i \le W$
(`main.tex:356, 386`). -/
def IsKnapsackFeasible {n : ℕ} (w : Fin n → ℕ) (W : ℕ) (S : Finset (Fin n)) : Prop :=
  ∑ i ∈ S, w i ≤ W

/-- Total value $\sum_{i \in S} v_i$ of a knapsack selection $S$ (`main.tex:356`). -/
def knapsackValue {n : ℕ} (v : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, v i

private def ksSuffix {n : ℕ} (i : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ i.val ≤ j.val

private theorem mem_ksSuffix {n : ℕ} {i : Fin (n + 1)} {j : Fin n} :
    j ∈ ksSuffix i ↔ i.val ≤ j.val := by
  simp [ksSuffix]

private theorem ksSuffix_antitone {n : ℕ} : Antitone (@ksSuffix n) := by
  intro a b hab j hj
  simp only [mem_ksSuffix] at hj ⊢
  exact le_trans hab hj

@[simp]
theorem isKnapsackFeasible_empty {n : ℕ} (w : Fin n → ℕ) (W : ℕ) :
    IsKnapsackFeasible w W ∅ := by
  simp [IsKnapsackFeasible]

theorem IsKnapsackFeasible.subset {n : ℕ} {w : Fin n → ℕ} {W : ℕ} {S T : Finset (Fin n)}
    (hT : IsKnapsackFeasible w W T) (hST : S ⊆ T) : IsKnapsackFeasible w W S :=
  le_trans (Finset.sum_le_sum_of_subset hST) hT

theorem IsKnapsackFeasible.mono_cap {n : ℕ} {w : Fin n → ℕ} {W₁ W₂ : ℕ} {S : Finset (Fin n)}
    (hS : IsKnapsackFeasible w W₁ S) (hW : W₁ ≤ W₂) : IsKnapsackFeasible w W₂ S :=
  le_trans hS hW

@[simp]
theorem knapsackValue_empty {n : ℕ} (v : Fin n → ℝ) : knapsackValue v ∅ = 0 := by
  simp [knapsackValue]

theorem knapsackValue_insert {n : ℕ} (v : Fin n → ℝ) {i : Fin n} {S : Finset (Fin n)}
    (hi : i ∉ S) : knapsackValue v (insert i S) = v i + knapsackValue v S := by
  simp [knapsackValue, Finset.sum_insert hi]

theorem knapsackValue_ones {n : ℕ} (S : Finset (Fin n)) :
    knapsackValue (fun _ ↦ (1 : ℝ)) S = (S.card : ℝ) := by
  simp [knapsackValue]

/-- Optimal knapsack value over feasible subsets $S \subseteq J$ with capacity `cap`
(`main.tex:356`). -/
noncomputable def knapsackOptSubset {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    (J : Finset (Fin n)) (cap : ℕ) : ℝ := by
  classical
  exact (J.powerset.filter (IsKnapsackFeasible w cap)).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset J, isKnapsackFeasible_empty w cap⟩⟩
    (knapsackValue v)

/-- Optimal value `OPT(i, w)` for items $x_i, \dots, x_n$ and weight limit `cap`
(`eq:ks:OPT`, `main.tex:364-366`). -/
noncomputable def knapsackOpt {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    (i : Fin (n + 1)) (cap : ℕ) : ℝ :=
  knapsackOptSubset w v (ksSuffix i) cap

theorem knapsackOptSubset_spec {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    (J : Finset (Fin n)) (cap : ℕ) :
    IsGreatest
      ((knapsackValue v) '' {S : Finset (Fin n) | S ⊆ J ∧ IsKnapsackFeasible w cap S})
      (knapsackOptSubset w v J cap) := by
  classical
  unfold knapsackOptSubset
  set F := J.powerset.filter (IsKnapsackFeasible w cap)
  have hF : F.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset J, isKnapsackFeasible_empty w cap⟩⟩
  constructor
  · obtain ⟨S, hSF, hSval⟩ := Finset.exists_mem_eq_sup' hF (knapsackValue v)
    rw [Finset.mem_filter, Finset.mem_powerset] at hSF
    exact ⟨S, hSF, hSval.symm⟩
  · rintro _ ⟨S, ⟨hSJ, hSf⟩, rfl⟩
    exact Finset.le_sup' (knapsackValue v)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSJ, hSf⟩)

theorem knapsackValue_le_knapsackOptSubset {n : ℕ} {w : Fin n → ℕ} {v : Fin n → ℝ}
    {J S : Finset (Fin n)} {cap : ℕ} (hSJ : S ⊆ J) (hSf : IsKnapsackFeasible w cap S) :
    knapsackValue v S ≤ knapsackOptSubset w v J cap :=
  (knapsackOptSubset_spec w v J cap).2 ⟨S, ⟨hSJ, hSf⟩, rfl⟩

theorem exists_feasible_eq_knapsackOptSubset {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    (J : Finset (Fin n)) (cap : ℕ) :
    ∃ S : Finset (Fin n), S ⊆ J ∧ IsKnapsackFeasible w cap S ∧
      knapsackValue v S = knapsackOptSubset w v J cap := by
  obtain ⟨S, ⟨hSJ, hSf⟩, hval⟩ := (knapsackOptSubset_spec w v J cap).1
  exact ⟨S, hSJ, hSf, hval⟩

theorem knapsackOptSubset_nonneg {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    (J : Finset (Fin n)) (cap : ℕ) : 0 ≤ knapsackOptSubset w v J cap := by
  have h := knapsackValue_le_knapsackOptSubset (w := w) (v := v) (cap := cap)
    (Finset.empty_subset J) (isKnapsackFeasible_empty w cap)
  simpa using h

theorem knapsackOptSubset_mono_set {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    {J₁ J₂ : Finset (Fin n)} (hJ : J₁ ⊆ J₂) (cap : ℕ) :
    knapsackOptSubset w v J₁ cap ≤ knapsackOptSubset w v J₂ cap := by
  obtain ⟨S, hSJ, hSf, hval⟩ := exists_feasible_eq_knapsackOptSubset w v J₁ cap
  rw [← hval]
  exact knapsackValue_le_knapsackOptSubset (hSJ.trans hJ) hSf

theorem knapsackOptSubset_mono_cap {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    (J : Finset (Fin n)) {cap₁ cap₂ : ℕ} (hcap : cap₁ ≤ cap₂) :
    knapsackOptSubset w v J cap₁ ≤ knapsackOptSubset w v J cap₂ := by
  obtain ⟨S, hSJ, hSf, hval⟩ := exists_feasible_eq_knapsackOptSubset w v J cap₁
  rw [← hval]
  exact knapsackValue_le_knapsackOptSubset hSJ (hSf.mono_cap hcap)

@[simp]
theorem knapsackOptSubset_empty {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (cap : ℕ) :
    knapsackOptSubset w v ∅ cap = 0 := by
  obtain ⟨S, hSe, _, hval⟩ := exists_feasible_eq_knapsackOptSubset w v ∅ cap
  rw [Finset.subset_empty.mp hSe, knapsackValue_empty] at hval
  exact hval.symm

theorem knapsackOptSubset_comp_perm {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (J : Finset (Fin n)) (cap : ℕ) :
    knapsackOptSubset (w ∘ σ) (v ∘ σ) J cap = knapsackOptSubset w v (J.image σ) cap := by
  apply le_antisymm
  · obtain ⟨S, hSJ, hSf, hval⟩ := exists_feasible_eq_knapsackOptSubset (w ∘ σ) (v ∘ σ) J cap
    rw [← hval]
    have hImgSub : S.image σ ⊆ J.image σ := Finset.image_subset_image hSJ
    have hImgFeas : IsKnapsackFeasible w cap (S.image σ) := by
      unfold IsKnapsackFeasible at hSf ⊢
      rwa [Finset.sum_image (fun a _ b _ h ↦ σ.injective h)]
    have hSum : knapsackValue v (S.image σ) = knapsackValue (v ∘ σ) S := by
      simp [knapsackValue, Finset.sum_image (fun a _ b _ h ↦ σ.injective h)]
    rw [← hSum]
    exact knapsackValue_le_knapsackOptSubset hImgSub hImgFeas
  · obtain ⟨S, hSJ, hSf, hval⟩ := exists_feasible_eq_knapsackOptSubset w v (J.image σ) cap
    rw [← hval]
    set S' := S.image σ.symm
    have hSub : S' ⊆ J := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp (hSJ hx) with ⟨b, hb, rfl⟩
      simpa using hb
    have hFeas : IsKnapsackFeasible (w ∘ σ) cap S' := by
      unfold IsKnapsackFeasible at hSf ⊢
      rw [Finset.sum_image (fun a _ b _ h ↦ σ.symm.injective h)]
      simpa [Function.comp_apply] using hSf
    have hSum : knapsackValue (v ∘ σ) S' = knapsackValue v S := by
      simp only [S', knapsackValue, Function.comp_apply]
      rw [Finset.sum_image (fun a _ b _ h ↦ σ.symm.injective h)]
      refine Finset.sum_congr rfl fun x _ ↦ by simp
    rw [← hSum]
    exact knapsackValue_le_knapsackOptSubset hSub hFeas

theorem knapsackOpt_spec {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (i : Fin (n + 1)) (cap : ℕ) :
    IsGreatest
      ((knapsackValue v) ''
        {S : Finset (Fin n) | (∀ j ∈ S, i.val ≤ j.val) ∧ IsKnapsackFeasible w cap S})
      (knapsackOpt w v i cap) := by
  have hset : {S : Finset (Fin n) | (∀ j ∈ S, i.val ≤ j.val) ∧ IsKnapsackFeasible w cap S} =
      {S : Finset (Fin n) | S ⊆ ksSuffix i ∧ IsKnapsackFeasible w cap S} := by
    ext S; simp [Finset.subset_iff, mem_ksSuffix]
  rw [hset]
  exact knapsackOptSubset_spec w v (ksSuffix i) cap

theorem knapsackOpt_zero_eq_univ {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (W : ℕ) :
    knapsackOpt w v 0 W = knapsackOptSubset w v Finset.univ W := by
  unfold knapsackOpt
  have : ksSuffix (0 : Fin (n + 1)) = Finset.univ := by ext j; simp [mem_ksSuffix]
  rw [this]

@[simp]
theorem knapsackOpt_last {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (cap : ℕ) :
    knapsackOpt w v (Fin.last n) cap = 0 := by
  unfold knapsackOpt
  have : ksSuffix (Fin.last n) = ∅ := by
    ext j
    simp only [mem_ksSuffix, Fin.val_last, Finset.notMem_empty, iff_false, not_le]
    exact j.isLt
  rw [this, knapsackOptSubset_empty]

/-- `OPT(i, w)` is non-increasing in `i` (`main.tex:399`). -/
theorem knapsackOpt_antitone_idx {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (cap : ℕ) :
    Antitone (fun i : Fin (n + 1) ↦ knapsackOpt w v i cap) :=
  fun _ _ h ↦ knapsackOptSubset_mono_set w v (ksSuffix_antitone h) cap

/-- `OPT(i, w)` is non-decreasing in the weight limit `w` (`main.tex:399`). -/
theorem knapsackOpt_monotone_cap {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (i : Fin (n + 1)) :
    Monotone (knapsackOpt w v i) :=
  fun _ _ h ↦ knapsackOptSubset_mono_cap w v (ksSuffix i) h

theorem knapsackOpt_nonneg {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (i : Fin (n + 1)) (cap : ℕ) :
    0 ≤ knapsackOpt w v i cap :=
  knapsackOptSubset_nonneg w v (ksSuffix i) cap

/-! ### Section 3.1: Bellman equations, bottom-up DP, and retrieval (`main.tex:361-375`) -/

/-- Bellman equations (`eq:ks:bellman`, `main.tex:368-373`) for Knapsack:
$$\mathrm{OPT}(i, w) = \max\bigl(\mathrm{OPT}(i + 1, w), v_i + \mathrm{OPT}(i + 1, w - w_i)\bigr)$$
where the second term is considered only if $w_i \le w$. -/
theorem knapsackOpt_bellman {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    (i : Fin n) (cap : ℕ) :
    knapsackOpt w v i.castSucc cap =
      if w i ≤ cap then
        max (knapsackOpt w v i.succ cap) (v i + knapsackOpt w v i.succ (cap - w i))
      else
        knapsackOpt w v i.succ cap := by
  apply le_antisymm
  · obtain ⟨S, hSsub, hSf, hSval⟩ :=
      exists_feasible_eq_knapsackOptSubset w v (ksSuffix i.castSucc) cap
    rw [knapsackOpt, ← hSval]
    by_cases hi : i ∈ S
    · have hwi_le : w i ≤ cap :=
        le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi) hSf
      simp only [hwi_le, ↓reduceIte]
      apply le_max_of_le_right
      set S' := S.erase i
      have hS'sub : S' ⊆ ksSuffix i.succ := by
        intro j hj
        have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
        have hji : i.val ≤ j.val := mem_ksSuffix.mp (hSsub (Finset.mem_erase.mp hj).2)
        have : j.val ≠ i.val := fun h ↦ hjne (Fin.ext h)
        exact mem_ksSuffix.mpr (by simp; omega)
      have hS'f : IsKnapsackFeasible w (cap - w i) S' := by
        unfold IsKnapsackFeasible at hSf ⊢
        have hsum : w i + ∑ j ∈ S', w j = ∑ j ∈ S, w j := by
          rw [← Finset.sum_insert (Finset.notMem_erase i S), Finset.insert_erase hi]
        omega
      have hval_split : knapsackValue v S = v i + knapsackValue v S' := by
        rw [← knapsackValue_insert v (Finset.notMem_erase i S), Finset.insert_erase hi]
      rw [hval_split, knapsackOpt]
      linarith [knapsackValue_le_knapsackOptSubset (w := w) (v := v) hS'sub hS'f]
    · have hSsub' : S ⊆ ksSuffix i.succ := by
        intro j hj
        have hji : i.val ≤ j.val := mem_ksSuffix.mp (hSsub hj)
        have hjne : j ≠ i := fun h ↦ hi (h ▸ hj)
        have : j.val ≠ i.val := fun h ↦ hjne (Fin.ext h)
        exact mem_ksSuffix.mpr (by simp; omega)
      have hle := knapsackValue_le_knapsackOptSubset (w := w) (v := v) hSsub' hSf
      split_ifs
      · exact le_max_of_le_left hle
      · exact hle
  · split_ifs with hwi
    · apply max_le
      · exact knapsackOpt_antitone_idx w v cap (Fin.castSucc_le_succ i)
      · obtain ⟨S', hS'sub, hS'f, hS'val⟩ :=
          exists_feasible_eq_knapsackOptSubset w v (ksSuffix i.succ) (cap - w i)
        rw [knapsackOpt, ← hS'val]
        have hi_notmem : i ∉ S' := by
          intro hmem
          have := mem_ksSuffix.mp (hS'sub hmem)
          simp at this
        have hsub : insert i S' ⊆ ksSuffix i.castSucc := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · simp [mem_ksSuffix]
          · have := mem_ksSuffix.mp (hS'sub hj')
            simp only [Fin.val_succ] at this
            exact mem_ksSuffix.mpr (by simp; omega)
        have hfeas : IsKnapsackFeasible w cap (insert i S') := by
          unfold IsKnapsackFeasible at hS'f ⊢
          rw [Finset.sum_insert hi_notmem]
          omega
        rw [← knapsackValue_insert v hi_notmem]
        exact knapsackValue_le_knapsackOptSubset hsub hfeas
    · exact knapsackOpt_antitone_idx w v cap (Fin.castSucc_le_succ i)

/-- Bottom-up row-by-row DP table for Knapsack (`main.tex:374`). After `k` iterations from
row `n` downwards, rows `n - k, ..., n` are populated. -/
noncomputable def knapsackDPTableLoop {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) :
    ℕ → (Fin (n + 1) → ℕ → ℝ)
  | 0 => fun _ _ ↦ 0
  | k + 1 =>
    let tbl := knapsackDPTableLoop w v k
    if hk : k < n then
      let idx : Fin n := ⟨n - 1 - k, by omega⟩
      Function.update tbl idx.castSucc fun cap ↦
        if w idx ≤ cap then
          max (tbl idx.succ cap) (v idx + tbl idx.succ (cap - w idx))
        else tbl idx.succ cap
    else tbl

/-- Full bottom-up DP table for Knapsack (`main.tex:374`). -/
noncomputable def knapsackDPTable {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) :
    Fin (n + 1) → ℕ → ℝ :=
  knapsackDPTableLoop w v n

private theorem knapsackDPTableLoop_eq_opt {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    (k : ℕ) (hk : k ≤ n) :
    ∀ (i : Fin (n + 1)), n - k ≤ i.val → ∀ cap : ℕ,
      knapsackDPTableLoop w v k i cap = knapsackOpt w v i cap := by
  induction k with
  | zero =>
    intro i hi cap
    have hlast : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
    subst hlast
    simp [knapsackDPTableLoop]
  | succ k ih =>
    intro i hi cap
    have hk_lt : k < n := by omega
    set idx : Fin n := ⟨n - 1 - k, by omega⟩
    have hih := ih (Nat.le_of_succ_le hk)
    unfold knapsackDPTableLoop
    simp only [hk_lt, ↓reduceDIte]
    by_cases heq : i = idx.castSucc
    · rw [heq, Function.update_self]
      have hsucc_ge : n - k ≤ idx.succ.val := by simp [idx]; omega
      rw [hih idx.succ hsucc_ge cap, hih idx.succ hsucc_ge (cap - w idx)]
      exact (knapsackOpt_bellman w v idx cap).symm
    · rw [Function.update_of_ne heq]
      have hne_val : i.val ≠ n - 1 - k := fun h ↦ heq (Fin.ext (by simpa [idx] using h))
      exact hih i (by omega) cap

/-- Correctness of the bottom-up Knapsack DP table (`main.tex:374`). -/
theorem knapsackDPTable_eq_opt {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    (i : Fin (n + 1)) (cap : ℕ) :
    knapsackDPTable w v i cap = knapsackOpt w v i cap :=
  knapsackDPTableLoop_eq_opt w v n (le_refl n) i (by simp) cap

/-- Top-down solution retrieval from the Knapsack DP table (`main.tex:374`). -/
noncomputable def knapsackDPRetrieveAux {n : ℕ} (w : Fin n → ℕ) (tbl : Fin (n + 1) → ℕ → ℝ)
    (i : Fin (n + 1)) (cap : ℕ) : Finset (Fin n) := by
  classical
  exact if h : i.val < n then
    let idx : Fin n := ⟨i.val, h⟩
    if tbl i cap = tbl idx.succ cap then
      knapsackDPRetrieveAux w tbl idx.succ cap
    else if w idx ≤ cap then
      insert idx (knapsackDPRetrieveAux w tbl idx.succ (cap - w idx))
    else
      knapsackDPRetrieveAux w tbl idx.succ cap
  else ∅
termination_by n - i.val
decreasing_by
  · simp; omega
  · simp; omega
  · simp; omega

/-- Solution retrieval for Knapsack from the bottom-up DP table (`main.tex:374`). -/
noncomputable def knapsackDPRetrieve {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    (W : ℕ) : Finset (Fin n) :=
  knapsackDPRetrieveAux w (knapsackDPTable w v) 0 W

private theorem knapsackDPRetrieveAux_spec {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    (i : Fin (n + 1)) (cap : ℕ) :
    let S := knapsackDPRetrieveAux w (knapsackOpt w v) i cap
    S ⊆ ksSuffix i ∧ IsKnapsackFeasible w cap S ∧ knapsackValue v S = knapsackOpt w v i cap := by
  classical
  induction hd : n - i.val generalizing i cap with
  | zero =>
    have hlast : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
    subst hlast
    rw [knapsackDPRetrieveAux]
    simp
  | succ d ih =>
    have hi_lt : i.val < n := by omega
    set idx : Fin n := ⟨i.val, hi_lt⟩
    have hi_eq : i = idx.castSucc := Fin.ext rfl
    rw [knapsackDPRetrieveAux]
    simp only [hi_lt, ↓reduceDIte]
    split_ifs with heq hwi
    · have hrec := ih idx.succ cap (by simp [idx]; omega)
      have hle_i : i ≤ idx.succ := Fin.le_iff_val_le_val.mpr (by simp [idx])
      refine ⟨hrec.1.trans (ksSuffix_antitone hle_i), hrec.2.1, ?_⟩
      rw [hrec.2.2, ← heq]
    · have hwi' : w idx ≤ cap := hwi
      have hbell := knapsackOpt_bellman w v idx cap
      rw [← hi_eq] at hbell
      simp only [hwi', ↓reduceIte] at hbell
      have hval_eq : knapsackOpt w v i cap = v idx + knapsackOpt w v idx.succ (cap - w idx) := by
        rcases max_choice (knapsackOpt w v idx.succ cap)
            (v idx + knapsackOpt w v idx.succ (cap - w idx)) with hmax | hmax
        · rw [hmax] at hbell; exact absurd hbell heq
        · rw [hmax] at hbell; exact hbell
      have hrec := ih idx.succ (cap - w idx) (by simp [idx]; omega)
      set S' := knapsackDPRetrieveAux w (knapsackOpt w v) idx.succ (cap - w idx)
      have hidx_notmem : idx ∉ S' := by
        intro hmem; have := mem_ksSuffix.mp (hrec.1 hmem); simp at this
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact mem_ksSuffix.mpr (le_refl _)
        · have := mem_ksSuffix.mp (hrec.1 hj')
          simp only [Fin.val_succ, idx] at this
          exact mem_ksSuffix.mpr (by omega)
      · unfold IsKnapsackFeasible
        rw [Finset.sum_insert hidx_notmem]
        have := hrec.2.1
        unfold IsKnapsackFeasible at this
        omega
      · rw [knapsackValue_insert v hidx_notmem, hrec.2.2, hval_eq]
    · exfalso
      have hwi' : ¬ w idx ≤ cap := hwi
      have hbell := knapsackOpt_bellman w v idx cap
      rw [← hi_eq] at hbell
      simp only [hwi', ↓reduceIte] at hbell
      exact heq hbell

/-- Correctness of Knapsack top-down DP retrieval (`main.tex:374`): outputs a feasible subset
attaining `OPT(0, W)`. -/
theorem knapsackDPRetrieve_correct {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ) (W : ℕ) :
    IsKnapsackFeasible w W (knapsackDPRetrieve w v W) ∧
      knapsackValue v (knapsackDPRetrieve w v W) = knapsackOptSubset w v Finset.univ W := by
  unfold knapsackDPRetrieve
  have htbl : knapsackDPTable w v = knapsackOpt w v :=
    funext fun i ↦ funext fun cap ↦ knapsackDPTable_eq_opt w v i cap
  rw [htbl, ← knapsackOpt_zero_eq_univ]
  have h := knapsackDPRetrieveAux_spec w v 0 W
  exact ⟨h.2.1, h.2.2⟩

/-! ### Section 3.2: Deriving the unit-value greedy algorithm from Bellman equations -/

/-- Repaired unit-value Bellman equation (`eq:ks:bellman:rewritten`, `main.tex:391`, correcting
the preprint's typographical `OPT(i, w - w_i)` and `OPT(i+1)` to `OPT(i+1, w - w_i)` and
`OPT(i+1, w)`). -/
theorem unitKnapsackOpt_bellman_rewritten {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (cap : ℕ) :
    knapsackOpt w (fun _ ↦ 1) i.castSucc cap =
      if w i ≤ cap then
        max (1 + knapsackOpt w (fun _ ↦ 1) i.succ (cap - w i))
          (knapsackOpt w (fun _ ↦ 1) i.succ cap)
      else
        knapsackOpt w (fun _ ↦ 1) i.succ cap := by
  rw [knapsackOpt_bellman w (fun _ ↦ 1) i cap]
  split_ifs
  · exact max_comm _ _
  · rfl

/-- Counterexample showing that the literal typographical formula in `eq:ks:bellman:rewritten`
(`main.tex:391`), which repeats index `i` inside `1 + OPT(i, w - w_i)`, fails for a 1-item
instance with $w_0 = 1$ and $W = 2$ (LHS $= 1$, RHS $= 2$). -/
theorem unitKnapsack_bellman_literal_counterexample :
    ∃ (n : ℕ) (w : Fin n → ℕ) (i : Fin n) (cap : ℕ),
      w i ≤ cap ∧
      knapsackOpt w (fun _ ↦ 1) i.castSucc cap ≠
        max (1 + knapsackOpt w (fun _ ↦ 1) i.castSucc (cap - w i))
          (knapsackOpt w (fun _ ↦ 1) i.succ cap) := by
  refine ⟨1, fun _ ↦ 1, 0, 2, by norm_num, ?_⟩
  have hlast1 : (0 : Fin 1).succ = Fin.last 1 := rfl
  have h1 : knapsackOpt (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) (0 : Fin 1).castSucc 1 = 1 := by
    rw [knapsackOpt_bellman, hlast1, knapsackOpt_last, knapsackOpt_last]
    norm_num
  have h2 : knapsackOpt (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) (0 : Fin 1).castSucc 2 = 1 := by
    rw [knapsackOpt_bellman, hlast1, knapsackOpt_last, knapsackOpt_last]
    norm_num
  have hlast : knapsackOpt (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) (0 : Fin 1).succ 2 = 0 :=
    knapsackOpt_last _ _ _
  change knapsackOpt (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) (0 : Fin 1).castSucc 2 ≠
    max (1 + knapsackOpt (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) (0 : Fin 1).castSucc 1)
      (knapsackOpt (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) (0 : Fin 1).succ 2)
  rw [h2, h1, hlast]
  norm_num

/-- Equation `\eqref{eq:ks:expanded}` (`main.tex:395-397`), empty-set case: when no item
$j \in \{i, \dots, n\}$ has $w_j \le \mathrm{cap}$, $\mathrm{OPT}(i, \mathrm{cap}) = 0$. -/
theorem unitKnapsackOpt_expanded_empty {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (cap : ℕ)
    (hempty : ∀ j : Fin n, i ≤ j → cap < w j) :
    knapsackOpt w (fun _ ↦ 1) i.castSucc cap = 0 := by
  induction hd : n - 1 - i.val generalizing i with
  | zero =>
    have hsucc_last : i.succ = Fin.last n := Fin.ext (by simp; omega)
    have hnot : ¬ w i ≤ cap := not_le_of_gt (hempty i (le_refl i))
    rw [unitKnapsackOpt_bellman_rewritten]
    simp [hnot, hsucc_last]
  | succ d ih =>
    have hsucc_lt : i.val + 1 < n := by omega
    set i' : Fin n := ⟨i.val + 1, hsucc_lt⟩
    have hi'_cast : i'.castSucc = i.succ := Fin.ext (by simp [i'])
    have hnot : ¬ w i ≤ cap := not_le_of_gt (hempty i (le_refl i))
    rw [unitKnapsackOpt_bellman_rewritten]
    simp only [hnot, ↓reduceIte, ← hi'_cast]
    have hle_i' : i ≤ i' := Fin.mk_le_mk.mpr (by simp)
    have hi'_val : i'.val = i.val + 1 := rfl
    exact ih i' (fun j hj ↦ hempty j (le_trans hle_i' hj)) (by omega)

/-- Equation `\eqref{eq:ks:expanded}` (`main.tex:395`): when at least one item
$j \in \{i, \dots, n\}$ satisfies $w_j \le \mathrm{cap}$,
$$\mathrm{OPT}(i, w) = \max\{1 + \mathrm{OPT}(j + 1, w - w_j) :
  i \le j \le n \wedge w_j \le w\}.$$ -/
theorem unitKnapsackOpt_expanded {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (cap : ℕ)
    (hS : ((Finset.Ici i).filter fun j ↦ w j ≤ cap).Nonempty) :
    knapsackOpt w (fun _ ↦ 1) i.castSucc cap =
      ((Finset.Ici i).filter fun j ↦ w j ≤ cap).sup' hS
        fun j ↦ 1 + knapsackOpt w (fun _ ↦ 1) j.succ (cap - w j) := by
  induction hd : n - 1 - i.val generalizing i with
  | zero =>
    have hsucc_last : i.succ = Fin.last n := Fin.ext (by simp; omega)
    have hIci : Finset.Ici i = {i} := by
      ext j
      simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_iff_val_le_val]
      constructor
      · intro h; exact Fin.ext (by omega)
      · rintro rfl; exact le_refl _
    have hwi : w i ≤ cap := by
      obtain ⟨j, hj⟩ := hS
      rw [Finset.mem_filter, hIci, Finset.mem_singleton] at hj
      rw [← hj.1]
      exact hj.2
    have hfilt : (Finset.Ici i).filter (fun j ↦ w j ≤ cap) = {i} := by
      rw [hIci]
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; exact hwi
    rw [unitKnapsackOpt_bellman_rewritten]
    simp only [hwi, ↓reduceIte, hsucc_last, knapsackOpt_last, add_zero]
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
    rw [Finset.sup'_congr _ hfilt (fun _ _ ↦ rfl)]
    simp [hsucc_last]
  | succ d ih =>
    have hsucc_lt : i.val + 1 < n := by omega
    set i' : Fin n := ⟨i.val + 1, hsucc_lt⟩
    have hi'_cast : i'.castSucc = i.succ := Fin.ext (by simp [i'])
    have hIci : Finset.Ici i = insert i (Finset.Ici i') := by
      ext j
      simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_iff_val_le_val, i']
      constructor
      · intro h
        rcases eq_or_lt_of_le h with h | h
        · left; exact Fin.ext h.symm
        · right; omega
      · rintro (rfl | h)
        · exact le_refl _
        · omega
    set S' := (Finset.Ici i').filter (fun j ↦ w j ≤ cap)
    by_cases hwi : w i ≤ cap
    · rw [unitKnapsackOpt_bellman_rewritten]
      simp only [hwi, ↓reduceIte]
      by_cases hS' : S'.Nonempty
      · have hfilt : (Finset.Ici i).filter (fun j ↦ w j ≤ cap) = insert i S' := by
          rw [hIci, Finset.filter_insert]
          simp [hwi, S']
        rw [← hi'_cast, ih i' hS' (by simp [i']; omega)]
        rw [Finset.sup'_congr _ hfilt (fun _ _ ↦ rfl)]
        rw [Finset.sup'_insert (H := hS')]
        rw [hi'_cast]
      · have hempty : ∀ j : Fin n, i' ≤ j → cap < w j := by
          intro j hj
          by_contra hle
          exact hS' ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ici.mpr hj, not_lt.mp hle⟩⟩
        rw [← hi'_cast, unitKnapsackOpt_expanded_empty w i' cap hempty]
        have hge : 0 ≤ 1 + knapsackOpt w (fun _ ↦ 1) i'.castSucc (cap - w i) := by
          linarith [knapsackOpt_nonneg w (fun _ ↦ 1) i'.castSucc (cap - w i)]
        rw [max_eq_left hge, hi'_cast]
        have hS'_empty : S' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS'
        have hfilt : (Finset.Ici i).filter (fun j ↦ w j ≤ cap) = {i} := by
          rw [hIci, Finset.filter_insert]
          simp only [hwi, ↓reduceIte]
          change insert i S' = {i}
          rw [hS'_empty]
          rfl
        rw [Finset.sup'_congr _ hfilt (fun _ _ ↦ rfl)]
        simp
    · rw [unitKnapsackOpt_bellman_rewritten]
      simp only [hwi, ↓reduceIte, ← hi'_cast]
      have hfilt : (Finset.Ici i).filter (fun j ↦ w j ≤ cap) = S' := by
        rw [hIci, Finset.filter_insert]
        simp [hwi, S']
      have hS' : S'.Nonempty := by rwa [← hfilt]
      rw [ih i' hS' (by simp [i']; omega)]
      exact (Finset.sup'_congr _ hfilt (fun _ _ ↦ rfl)).symm

/-- Monotonicity chain (`main.tex:401`) at indices `i+1, j+1` (matching `\eqref{eq:ks:expanded}`):
when $i \le j$ and $w_i \le w_j$,
$$\mathrm{OPT}(i+1, w - w_i) \ge \mathrm{OPT}(i+1, w - w_j) \ge \mathrm{OPT}(j+1, w - w_j).$$ -/
theorem unitKnapsackOpt_monotone_chain_succ {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    {i j : Fin n} (hij : i ≤ j) (hw : w i ≤ w j) (cap : ℕ) :
    knapsackOpt w v j.succ (cap - w j) ≤ knapsackOpt w v i.succ (cap - w j) ∧
      knapsackOpt w v i.succ (cap - w j) ≤ knapsackOpt w v i.succ (cap - w i) :=
  ⟨knapsackOpt_antitone_idx w v (cap - w j) (Fin.succ_le_succ_iff.mpr hij),
    knapsackOpt_monotone_cap w v i.succ (Nat.sub_le_sub_left hw cap)⟩

/-- Monotonicity chain (`main.tex:401`) at indices `i, j`:
when $i \le j$ and $w_i \le w_j$,
$$\mathrm{OPT}(i, w - w_i) \ge \mathrm{OPT}(i, w - w_j) \ge \mathrm{OPT}(j, w - w_j).$$ -/
theorem unitKnapsackOpt_monotone_chain {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    {i j : Fin n} (hij : i ≤ j) (hw : w i ≤ w j) (cap : ℕ) :
    knapsackOpt w v j.castSucc (cap - w j) ≤ knapsackOpt w v i.castSucc (cap - w j) ∧
      knapsackOpt w v i.castSucc (cap - w j) ≤ knapsackOpt w v i.castSucc (cap - w i) :=
  ⟨knapsackOpt_antitone_idx w v (cap - w j) (Fin.castSucc_le_castSucc_iff.mpr hij),
    knapsackOpt_monotone_cap w v i.castSucc (Nat.sub_le_sub_left hw cap)⟩

/-- Greedy optimality step (`main.tex:403`): if $w_i$ is minimal among $w_i, \dots, w_n$ and
$w_i \le \mathrm{cap}$, then $j = i$ is always an optimal choice in `\eqref{eq:ks:expanded}`:
$$\mathrm{OPT}(i, \mathrm{cap}) = 1 + \mathrm{OPT}(i + 1, \mathrm{cap} - w_i).$$ -/
theorem unitKnapsackOpt_eq_one_add_of_min_weight {n : ℕ} (w : Fin n → ℕ)
    {i : Fin n} {cap : ℕ} (hmin : ∀ j : Fin n, i ≤ j → w i ≤ w j) (hwi : w i ≤ cap) :
    knapsackOpt w (fun _ ↦ 1) i.castSucc cap =
      1 + knapsackOpt w (fun _ ↦ 1) i.succ (cap - w i) := by
  have hi_mem : i ∈ (Finset.Ici i).filter fun j ↦ w j ≤ cap :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ici.mpr (le_refl i), hwi⟩
  rw [unitKnapsackOpt_expanded w i cap ⟨i, hi_mem⟩]
  apply le_antisymm
  · apply Finset.sup'_le
    intro j hj
    have hij : i ≤ j := Finset.mem_Ici.mp (Finset.mem_filter.mp hj).1
    have hchain := unitKnapsackOpt_monotone_chain_succ w (fun _ ↦ 1) hij (hmin j hij) cap
    linarith [hchain.1, hchain.2]
  · exact Finset.le_sup' (fun j ↦ 1 + knapsackOpt w (fun _ ↦ 1) j.succ (cap - w j)) hi_mem

/-- While-loop of Algorithm 4 (`alg:uks`, `main.tex:404-414`, with the loop increment
`i ← i + 1` restored) on weight-sorted items, starting from index `i` with remaining
capacity `cap`. -/
def greedyKnapsackSortedAux {n : ℕ} (w : Fin n → ℕ) (i : Fin (n + 1)) (cap : ℕ) :
    Finset (Fin n) :=
  if h : i.val < n then
    let idx : Fin n := ⟨i.val, h⟩
    if w idx ≤ cap then
      insert idx (greedyKnapsackSortedAux w idx.succ (cap - w idx))
    else ∅
  else ∅
termination_by n - i.val
decreasing_by
  simp; omega

/-- Algorithm 4 (`alg:uks`, `main.tex:404-414`) on weight-sorted items (`Monotone w`). -/
def greedyKnapsackSorted {n : ℕ} (w : Fin n → ℕ) (W : ℕ) : Finset (Fin n) :=
  greedyKnapsackSortedAux w 0 W

/-- Algorithm 4 (`alg:uks`, `main.tex:404-414`) on arbitrary (possibly unsorted) items:
sort lightest weight first via `Tuple.sort w`, run the greedy loop, and map back. -/
noncomputable def greedyKnapsack {n : ℕ} (w : Fin n → ℕ) (W : ℕ) : Finset (Fin n) :=
  let σ := Tuple.sort w
  (greedyKnapsackSorted (w ∘ σ) W).image σ

private theorem greedyKnapsackSortedAux_spec {n : ℕ} {w : Fin n → ℕ} (hw : Monotone w)
    (i : Fin (n + 1)) (cap : ℕ) :
    let S := greedyKnapsackSortedAux w i cap
    S ⊆ ksSuffix i ∧ IsKnapsackFeasible w cap S ∧
      (S.card : ℝ) = knapsackOpt w (fun _ ↦ 1) i cap := by
  induction hd : n - i.val generalizing i cap with
  | zero =>
    have hlast : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
    subst hlast
    rw [greedyKnapsackSortedAux]
    simp
  | succ d ih =>
    have hi_lt : i.val < n := by omega
    set idx : Fin n := ⟨i.val, hi_lt⟩
    have hi_eq : i = idx.castSucc := Fin.ext rfl
    rw [greedyKnapsackSortedAux]
    simp only [hi_lt, ↓reduceDIte]
    split_ifs with hwi
    · have hwi' : w idx ≤ cap := hwi
      have hrec := ih idx.succ (cap - w idx) (by simp [idx]; omega)
      set S' := greedyKnapsackSortedAux w idx.succ (cap - w idx)
      have hidx_notmem : idx ∉ S' := by
        intro hmem; have := mem_ksSuffix.mp (hrec.1 hmem); simp at this
      have hopt := unitKnapsackOpt_eq_one_add_of_min_weight w (fun j hj ↦ hw hj) hwi'
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact mem_ksSuffix.mpr (le_refl _)
        · have := mem_ksSuffix.mp (hrec.1 hj')
          simp only [Fin.val_succ, idx] at this
          exact mem_ksSuffix.mpr (by omega)
      · unfold IsKnapsackFeasible
        rw [Finset.sum_insert hidx_notmem]
        have := hrec.2.1
        unfold IsKnapsackFeasible at this
        omega
      · rw [Finset.card_insert_of_notMem hidx_notmem, Nat.cast_add, Nat.cast_one,
          add_comm, hrec.2.2, hi_eq, hopt]
    · have hempty : ∀ j : Fin n, idx ≤ j → cap < w j := fun j hj ↦
        lt_of_lt_of_le (not_le.mp hwi) (hw hj)
      refine ⟨Finset.empty_subset _, isKnapsackFeasible_empty w cap, ?_⟩
      rw [Finset.card_empty, Nat.cast_zero, hi_eq, unitKnapsackOpt_expanded_empty w idx cap hempty]

/-- Correctness of Algorithm 4 (`alg:uks`, `main.tex:404-414`) on weight-sorted items,
proved directly from the Bellman-equation derivation
(`unitKnapsackOpt_eq_one_add_of_min_weight`). -/
theorem greedyKnapsackSorted_correct {n : ℕ} {w : Fin n → ℕ} (hw : Monotone w) (W : ℕ) :
    IsKnapsackFeasible w W (greedyKnapsackSorted w W) ∧
      ∀ S : Finset (Fin n), IsKnapsackFeasible w W S →
        S.card ≤ (greedyKnapsackSorted w W).card := by
  obtain ⟨_, hfeas, hcard⟩ := greedyKnapsackSortedAux_spec hw 0 W
  refine ⟨hfeas, fun S hSf ↦ ?_⟩
  have hle : (S.card : ℝ) ≤ ((greedyKnapsackSorted w W).card : ℝ) := by
    rw [greedyKnapsackSorted, hcard, knapsackOpt_zero_eq_univ, ← knapsackValue_ones S]
    exact knapsackValue_le_knapsackOptSubset (Finset.subset_univ S) hSf
  exact_mod_cast hle

/-- Full correctness of Algorithm 4 (`alg:uks`, `main.tex:404-414`) on arbitrary unsorted
instances: `greedyKnapsack w W` is feasible and maximizes `|S|` over all feasible subsets. -/
theorem greedyKnapsack_correct {n : ℕ} (w : Fin n → ℕ) (W : ℕ) :
    IsKnapsackFeasible w W (greedyKnapsack w W) ∧
      ∀ S : Finset (Fin n), IsKnapsackFeasible w W S →
        S.card ≤ (greedyKnapsack w W).card := by
  unfold greedyKnapsack
  set σ := Tuple.sort w
  have hw' : Monotone (w ∘ σ) := Tuple.monotone_sort w
  obtain ⟨hfeas, hopt⟩ := greedyKnapsackSorted_correct hw' W
  refine ⟨?_, fun S hSf ↦ ?_⟩
  · unfold IsKnapsackFeasible at hfeas ⊢
    rwa [Finset.sum_image (fun a _ b _ h ↦ σ.injective h)]
  · set S' := S.image σ.symm
    have hS'f : IsKnapsackFeasible (w ∘ σ) W S' := by
      unfold IsKnapsackFeasible at hSf ⊢
      rw [Finset.sum_image (fun a _ b _ h ↦ σ.symm.injective h)]
      simpa [Function.comp_apply] using hSf
    have hcard_S' : S'.card = S.card := Finset.card_image_of_injective S σ.symm.injective
    have hcard_G : ((greedyKnapsackSorted (w ∘ σ) W).image σ).card =
        (greedyKnapsackSorted (w ∘ σ) W).card :=
      Finset.card_image_of_injective _ σ.injective
    rw [hcard_G, ← hcard_S']
    exact hopt S' hS'f

/-- Prefix `{j : Fin n | j.val < k}` of length `k ≤ n`. -/
def prefixFinset {n : ℕ} (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j.val < k

/-- Prefix characterization (`main.tex:418`): on weight-sorted items, Algorithm 4 outputs the
longest prefix of items whose total weight is at most $W$. -/
theorem greedyKnapsackSorted_eq_longest_prefix {n : ℕ} (w : Fin n → ℕ) (W : ℕ) :
    ∃ k ≤ n,
      greedyKnapsackSorted w W = prefixFinset k ∧
      IsKnapsackFeasible w W (prefixFinset k) ∧
      ∀ k' ≤ n, IsKnapsackFeasible w W (prefixFinset k') → k' ≤ k := by
  suffices h : ∀ (i : Fin (n + 1)) (cap : ℕ),
      ∃ k, i.val ≤ k ∧ k ≤ n ∧
        greedyKnapsackSortedAux w i cap =
          (Finset.univ.filter fun j : Fin n ↦ i.val ≤ j.val ∧ j.val < k) ∧
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.val ≤ j.val ∧ j.val < k), w j) ≤ cap ∧
        (k < n →
          cap < ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.val ≤ j.val ∧ j.val < k + 1), w j) by
    obtain ⟨k, _, hkn, heq, hsum, hmax⟩ := h 0 W
    have hpref : (Finset.univ.filter fun j : Fin n ↦ (0 : Fin (n + 1)).val ≤ j.val ∧ j.val < k) =
        prefixFinset (n := n) k := by
      ext j; simp [prefixFinset]
    rw [hpref] at heq hsum
    refine ⟨k, hkn, heq, hsum, fun k' hk'n hk'f ↦ ?_⟩
    by_contra hlt
    have hk_lt : k < n := by omega
    have hgt := hmax hk_lt
    have hpref' :
        (Finset.univ.filter fun j : Fin n ↦ (0 : Fin (n + 1)).val ≤ j.val ∧ j.val < k + 1) =
        prefixFinset (n := n) (k + 1) := by
      ext j; simp [prefixFinset]
    rw [hpref'] at hgt
    have hsub : prefixFinset (n := n) (k + 1) ⊆ prefixFinset (n := n) k' := by
      intro j hj
      simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    have hle : ∑ j ∈ prefixFinset (n := n) (k + 1), w j ≤ W :=
      le_trans (Finset.sum_le_sum_of_subset hsub) hk'f
    omega
  intro i cap
  induction hd : n - i.val generalizing i cap with
  | zero =>
    have hlast : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
    subst hlast
    have hemp : (Finset.univ.filter fun j : Fin n ↦ (Fin.last n).val ≤ j.val ∧ j.val < n) = ∅ := by
      ext j; simp
    refine ⟨n, le_refl n, le_refl n, ?_, ?_, fun h ↦ absurd h (lt_irrefl n)⟩
    · rw [greedyKnapsackSortedAux, hemp]; simp
    · rw [hemp]; simp
  | succ d ih =>
    have hi_lt : i.val < n := by omega
    set idx : Fin n := ⟨i.val, hi_lt⟩
    have hidx_val : idx.val = i.val := rfl
    rw [greedyKnapsackSortedAux]
    simp only [hi_lt, ↓reduceDIte]
    split_ifs with hwi
    · have hwi' : w idx ≤ cap := hwi
      obtain ⟨k, hik, hkn, heq, hsum, hmax⟩ := ih idx.succ (cap - w idx) (by simp [idx]; omega)
      have hik' : i.val + 1 ≤ k := by simpa [Fin.val_succ, hidx_val] using hik
      have hset_eq : insert idx
          (Finset.univ.filter fun j : Fin n ↦ idx.succ.val ≤ j.val ∧ j.val < k) =
          (Finset.univ.filter fun j : Fin n ↦ i.val ≤ j.val ∧ j.val < k) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.val_succ, hidx_val]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨by rw [hidx_val], by rw [hidx_val]; omega⟩
          · exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          rcases eq_or_lt_of_le h1 with h | h
          · left; exact Fin.ext (by rw [hidx_val]; exact h.symm)
          · right; exact ⟨h, h2⟩
      have hnotmem :
          idx ∉ Finset.univ.filter (fun j : Fin n ↦ idx.succ.val ≤ j.val ∧ j.val < k) := by
        simp [idx]
      refine ⟨k, by omega, hkn, by rw [heq, hset_eq], ?_, ?_⟩
      · rw [← hset_eq, Finset.sum_insert hnotmem]; omega
      · intro hkn_lt
        have hgt := hmax hkn_lt
        have hset_succ : insert idx
            (Finset.univ.filter fun j : Fin n ↦ idx.succ.val ≤ j.val ∧ j.val < k + 1) =
            (Finset.univ.filter fun j : Fin n ↦ i.val ≤ j.val ∧ j.val < k + 1) := by
          ext j
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.val_succ, hidx_val]
          constructor
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨by rw [hidx_val], by rw [hidx_val]; omega⟩
            · exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩
            rcases eq_or_lt_of_le h1 with h | h
            · left; exact Fin.ext (by rw [hidx_val]; exact h.symm)
            · right; exact ⟨h, h2⟩
        have hnotmem' :
            idx ∉ Finset.univ.filter (fun j : Fin n ↦ idx.succ.val ≤ j.val ∧ j.val < k + 1) := by
          simp [idx]
        rw [← hset_succ, Finset.sum_insert hnotmem']
        omega
    · have hwi' : ¬ w idx ≤ cap := hwi
      have hemp : (Finset.univ.filter fun j : Fin n ↦ i.val ≤ j.val ∧ j.val < i.val) = ∅ := by
        ext j; simp
      refine ⟨i.val, le_refl _, le_of_lt hi_lt, hemp.symm, by rw [hemp]; simp, ?_⟩
      intro _
      have hsing : (Finset.univ.filter fun j : Fin n ↦ i.val ≤ j.val ∧ j.val < i.val + 1) =
          {idx} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; exact Fin.ext (by rw [hidx_val]; omega)
        · rintro rfl; rw [hidx_val]; omega
      rw [hsing, Finset.sum_singleton]
      omega

/-! ### Non-vacuity witness on a non-degenerate 4-item instance -/

/-- Non-vacuity witness: a 4-item unsorted knapsack instance verifying DP retrieval and
unit-value greedy optimality. -/
theorem knapsack_nonvacuity :
    ∃ (w : Fin 4 → ℕ) (v : Fin 4 → ℝ) (W : ℕ),
      ¬ Monotone w ∧ (∀ i, 0 ≤ v i) ∧
      IsKnapsackFeasible w W (knapsackDPRetrieve w v W) ∧
      knapsackValue v (knapsackDPRetrieve w v W) = knapsackOptSubset w v Finset.univ W ∧
      IsKnapsackFeasible w W (greedyKnapsack w W) ∧
      (greedyKnapsack w W).card = 3 := by
  let w : Fin 4 → ℕ := ![5, 2, 4, 1]
  let v : Fin 4 → ℝ := ![10, 4, 7, 2]
  let W : ℕ := 7
  have hnw : ¬ Monotone w := by
    intro h
    have := h (by decide : (0 : Fin 4) ≤ 1)
    norm_num [w] at this
  have hv : ∀ i, 0 ≤ v i := by intro i; fin_cases i <;> norm_num [v]
  obtain ⟨hd_f, hd_v⟩ := knapsackDPRetrieve_correct w v W
  obtain ⟨hg_f, hg_o⟩ := greedyKnapsack_correct w W
  have h3_feas : IsKnapsackFeasible w W ({1, 2, 3} : Finset (Fin 4)) := by
    unfold IsKnapsackFeasible
    decide +kernel
  have hcard_ge : 3 ≤ (greedyKnapsack w W).card := by
    have := hg_o {1, 2, 3} h3_feas
    simpa using this
  have hcard_le : (greedyKnapsack w W).card ≤ 3 := by
    by_contra hgt
    have hle4 : (greedyKnapsack w W).card ≤ 4 := by
      simpa using Finset.card_le_univ (greedyKnapsack w W)
    have hall : greedyKnapsack w W = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp; omega)
    rw [hall] at hg_f
    have : ¬ IsKnapsackFeasible w W Finset.univ := by
      unfold IsKnapsackFeasible; decide +kernel
    exact this hg_f
  exact ⟨w, v, W, hnw, hv, hd_f, hd_v, hg_f, by omega⟩

end Papers.arxiv_2508_00776
