module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Seddighin, Saeed Seddighin,
   "Improved Weighted Maximin Share Guarantees for Indivisible Chores", arXiv:2510.10698,
   https://arxiv.org/abs/2510.10698. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2510_10698.MovingKnife

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Agent Relaxed FFD Framework and Multi-Agent Reduction

This module formalizes the multi-agent First-Fit Decreasing (FFD) reduction for symmetric
indivisible chore division ([HuangLu2021]; [HuangSegalHalevi2023]) and establishes universal
pruning, minimum-item, singleton-bin reduction, and cardinality-counting lemmas shared by the
3-agent (`15/13`-MMS) and 4-agent (`20/17`-MMS) analyses.

## Main definitions

* `Papers.arxiv_2510_10698.RelaxedFFD`: single-agent relaxed FFD configuration with `n` optimal
  bins of cost `≤ 1` and `n` FFD bins satisfying the skip inequality on every skipped chore.

## Main results

* `Papers.arxiv_2510_10698.multiAgentFFD_reduction`: reduces symmetric `n`-agent `α`-`WMMS` to
  the single-agent bound `F.cost (F.bin.bundle ⟨n - 1, _⟩) ≤ α` for all `RelaxedFFD n m α`.
* `Papers.arxiv_2510_10698.RelaxedFFD.reduce_singleton_bin`: eliminates any singleton non-last
  bin together with its matching optimal bin.
* `Papers.arxiv_2510_10698.RelaxedFFD.xmin_le_third_of_card_three`: shows `xmin ≤ 1 / 3` whenever
  the overflowing last bin has cardinality `3`.
-/

public section

namespace Papers.arxiv_2510_10698

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Single-agent Relaxed FFD structure and multi-agent reduction -/

/-- A single-agent relaxed First-Fit Decreasing (FFD) configuration for `n` bins and `m` sorted
chores (`v 0 ≥ v 1 ≥ … ≥ v (m - 1) ≥ 0`) with optimal `n`-partition `opt` (each bin `≤ 1`) and
FFD `n`-partition `bin` obeying the skip inequality for every skipped item. -/
structure RelaxedFFD (n m : ℕ) (α : ℝ) where
  /-- Nonincreasing nonnegative chore costs. -/
  v : Fin m → ℝ
  /-- Costs are nonnegative. -/
  nonneg : ∀ g : Fin m, 0 ≤ v g
  /-- Costs are sorted in nonincreasing order (`a ≤ b → v b ≤ v a`). -/
  antitone : Antitone v
  /-- Optimal complete `n`-partition witnessing `MMS ≤ 1`. -/
  opt : BundleAllocation n m
  /-- `opt` assigns every chore. -/
  opt_complete : opt.IsComplete
  /-- Every optimal bin has total cost at most `1`. -/
  opt_le_one : ∀ j : Fin n, ∑ g ∈ opt.bundle j, v g ≤ 1
  /-- FFD complete `n`-partition `(B_0, …, B_{n-1})`. -/
  bin : BundleAllocation n m
  /-- `bin` assigns every chore. -/
  bin_complete : bin.IsComplete
  /-- FFD skip property: whenever `b ∈ B_r` with `k < r`, the items of `B_k` preceding `b` plus
  `b` itself strictly exceed `α`. -/
  skip : ∀ {k r : Fin n}, k < r → ∀ b ∈ bin.bundle r,
    α < (∑ c ∈ (bin.bundle k).filter (· < b), v c) + v b

/-- Sum of `F.v` over a bundle `S`. -/
@[expose] def RelaxedFFD.cost {n m : ℕ} {α : ℝ} (F : RelaxedFFD n m α) (S : Finset (Fin m)) : ℝ :=
  ∑ g ∈ S, F.v g

theorem RelaxedFFD.cost_nonneg {n m : ℕ} {α : ℝ} (F : RelaxedFFD n m α) (S : Finset (Fin m)) :
    0 ≤ F.cost S :=
  Finset.sum_nonneg fun g _ ↦ F.nonneg g

theorem RelaxedFFD.cost_mono {n m : ℕ} {α : ℝ} (F : RelaxedFFD n m α)
    {S T : Finset (Fin m)} (hST : S ⊆ T) : F.cost S ≤ F.cost T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun g _ _ ↦ F.nonneg g

theorem RelaxedFFD.cost_union {n m : ℕ} {α : ℝ} (F : RelaxedFFD n m α)
    {S T : Finset (Fin m)} (hdisj : Disjoint S T) :
    F.cost (S ∪ T) = F.cost S + F.cost T :=
  Finset.sum_union hdisj

theorem RelaxedFFD.cost_empty {n m : ℕ} {α : ℝ} (F : RelaxedFFD n m α) :
    F.cost ∅ = 0 :=
  Finset.sum_empty

theorem RelaxedFFD.cost_singleton {n m : ℕ} {α : ℝ} (F : RelaxedFFD n m α) (g : Fin m) :
    F.cost {g} = F.v g :=
  Finset.sum_singleton _ _

theorem RelaxedFFD.cost_insert {n m : ℕ} {α : ℝ} (F : RelaxedFFD n m α)
    {g : Fin m} {S : Finset (Fin m)} (hg : g ∉ S) :
    F.cost (insert g S) = F.v g + F.cost S :=
  Finset.sum_insert hg

theorem RelaxedFFD.cost_pair {n m : ℕ} {α : ℝ} (F : RelaxedFFD n m α)
    {u v : Fin m} (huv : u ≠ v) :
    F.cost {u, v} = F.v u + F.v v :=
  Finset.sum_pair huv

theorem RelaxedFFD.cost_triple {n m : ℕ} {α : ℝ} (F : RelaxedFFD n m α)
    {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    F.cost {a, b, c} = F.v a + F.v b + F.v c := by
  have ha : a ∉ ({b, c} : Finset (Fin m)) := by simp [hab, hac]
  rw [F.cost_insert ha, F.cost_pair hbc]
  ring

theorem RelaxedFFD.cost_add_erase {n m : ℕ} {α : ℝ} (F : RelaxedFFD n m α)
    {S : Finset (Fin m)} {g : Fin m} (hg : g ∈ S) :
    F.cost S = F.v g + F.cost (S.erase g) :=
  (Finset.add_sum_erase S F.v hg).symm

theorem RelaxedFFD.v_le_one {n m : ℕ} {α : ℝ} (F : RelaxedFFD n m α) (g : Fin m) :
    F.v g ≤ 1 := by
  obtain ⟨j, hj⟩ := F.opt_complete g
  calc
    F.v g = F.cost {g} := by simp [RelaxedFFD.cost]
    _ ≤ F.cost (F.opt.bundle j) := F.cost_mono (Finset.singleton_subset_iff.2 hj)
    _ ≤ 1 := F.opt_le_one j

theorem RelaxedFFD.sum_bins_eq_sum_opt {n m : ℕ} {α : ℝ} (F : RelaxedFFD n m α) :
    ∑ k : Fin n, F.cost (F.bin.bundle k) = ∑ j : Fin n, F.cost (F.opt.bundle j) := by
  have h1 : ∑ k : Fin n, F.cost (F.bin.bundle k) = ∑ g : Fin m, F.v g := by
    simp only [RelaxedFFD.cost]
    rw [← Finset.sum_biUnion (fun a _ b _ hab ↦ F.bin.pairwiseDisjoint hab)]
    have hall : Finset.univ.biUnion F.bin.bundle = Finset.univ := by
      simpa [BundleAllocation.allocatedGoods] using
        BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 F.bin_complete
    rw [hall]
  have h2 : ∑ j : Fin n, F.cost (F.opt.bundle j) = ∑ g : Fin m, F.v g := by
    simp only [RelaxedFFD.cost]
    rw [← Finset.sum_biUnion (fun a _ b _ hab ↦ F.opt.pairwiseDisjoint hab)]
    have hall : Finset.univ.biUnion F.opt.bundle = Finset.univ := by
      simpa [BundleAllocation.allocatedGoods] using
        BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 F.opt_complete
    rw [hall]
  exact h1.trans h2.symm

theorem RelaxedFFD.sum_bins_le {n m : ℕ} {α : ℝ} (F : RelaxedFFD n m α) :
    ∑ k : Fin n, F.cost (F.bin.bundle k) ≤ (n : ℝ) := by
  rw [F.sum_bins_eq_sum_opt]
  calc
    ∑ j : Fin n, F.cost (F.opt.bundle j) ≤ ∑ _j : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ F.opt_le_one j
    _ = (n : ℝ) := by simp

theorem RelaxedFFD.skip_full {n m : ℕ} {α : ℝ} (F : RelaxedFFD n m α)
    {k r : Fin n} (hkr : k < r) {b : Fin m} (hb : b ∈ F.bin.bundle r) :
    α < F.cost (F.bin.bundle k) + F.v b := by
  have h1 : α < F.cost ((F.bin.bundle k).filter (· < b)) + F.v b := F.skip hkr b hb
  have h2 : F.cost ((F.bin.bundle k).filter (· < b)) ≤ F.cost (F.bin.bundle k) :=
    F.cost_mono (Finset.filter_subset _ _)
  linarith

theorem RelaxedFFD.sum_card_bins_eq_sum_card_opt {n m : ℕ} {α : ℝ} (F : RelaxedFFD n m α) :
    ∑ k : Fin n, (F.bin.bundle k).card = ∑ j : Fin n, (F.opt.bundle j).card := by
  have h1 : ∑ k : Fin n, (F.bin.bundle k).card = m := by
    rw [← Finset.card_biUnion (fun a _ b _ hab ↦ F.bin.pairwiseDisjoint hab)]
    have hall : Finset.univ.biUnion F.bin.bundle = Finset.univ := by
      simpa [BundleAllocation.allocatedGoods] using
        BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 F.bin_complete
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have h2 : ∑ j : Fin n, (F.opt.bundle j).card = m := by
    rw [← Finset.card_biUnion (fun a _ b _ hab ↦ F.opt.pairwiseDisjoint hab)]
    have hall : Finset.univ.biUnion F.opt.bundle = Finset.univ := by
      simpa [BundleAllocation.allocatedGoods] using
        BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 F.opt_complete
    rw [hall, Finset.card_univ, Fintype.card_fin]
  exact h1.trans h2.symm

/-! ### Multi-agent one-bin-at-a-time FFD reduction -/

/-- Fill one FFD bin across items `0, …, t - 1` among `rem` for remaining agents `active`. -/
private noncomputable def ffdScan {n m : ℕ} (V : AdditiveValuation n m ℝ) (α : ℝ)
    (rem : Finset (Fin m)) (active : Finset (Fin n)) :
    ℕ → Finset (Fin m) × Finset (Fin n)
  | 0 => (∅, active)
  | t + 1 =>
    let st := ffdScan V α rem active t
    if ht : t < m then
      let g : Fin m := ⟨t, ht⟩
      if g ∈ rem then
        let cand := st.2.filter fun i ↦ V.bundleVal i (insert g st.1) ≤ α
        if cand.Nonempty then (insert g st.1, cand) else st
      else st
    else st

private theorem ffdScan_spec {n m : ℕ} (V : AdditiveValuation n m ℝ) {α : ℝ} (hα : 0 ≤ α)
    (rem : Finset (Fin m)) (active : Finset (Fin n)) (hact : active.Nonempty) :
    ∀ t ≤ m,
      let st := ffdScan V α rem active t
      st.1 ⊆ rem ∧
      (∀ g ∈ st.1, g.val < t) ∧
      st.2 ⊆ active ∧
      st.2.Nonempty ∧
      (∀ i ∈ st.2, V.bundleVal i st.1 ≤ α) ∧
      (∀ i ∈ active, i ∉ st.2 → α < V.bundleVal i st.1) ∧
      (∀ g ∈ rem, g.val < t → g ∉ st.1 → ∀ i ∈ active,
        α < V.bundleVal i (st.1.filter (· < g)) + V.weight i g) := by
  classical
  intro t ht
  induction t with
  | zero =>
    refine ⟨Finset.empty_subset _, fun _ hg ↦ (Finset.notMem_empty _ hg).elim,
      Finset.Subset.rfl, hact, fun i _ ↦ by simpa [ffdScan] using hα,
      fun i hi hni ↦ (hni hi).elim, fun g _ hg ↦ by omega⟩
  | succ t ih =>
    obtain ⟨hBrem, hBlt, hAsub, hAne, hAle, hAout, hskip⟩ := ih (Nat.le_of_succ_le ht)
    let st := ffdScan V α rem active t
    have ht_lt : t < m := ht
    let g₀ : Fin m := ⟨t, ht_lt⟩
    have hg₀_not : g₀ ∉ st.1 := fun hm ↦ by have := hBlt g₀ hm; dsimp [g₀] at this; omega
    have hlt_eq : st.1.filter (· < g₀) = st.1 := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp, Fin.lt_def]
      intro hx
      exact hBlt x hx
    change
      let st' := ffdScan V α rem active (t + 1)
      st'.1 ⊆ rem ∧ (∀ g ∈ st'.1, g.val < t + 1) ∧ st'.2 ⊆ active ∧ st'.2.Nonempty ∧
      (∀ i ∈ st'.2, V.bundleVal i st'.1 ≤ α) ∧ (∀ i ∈ active, i ∉ st'.2 → α < V.bundleVal i st'.1) ∧
      (∀ g ∈ rem, g.val < t + 1 → g ∉ st'.1 → ∀ i ∈ active,
        α < V.bundleVal i (st'.1.filter (· < g)) + V.weight i g)
    dsimp only [ffdScan]
    rw [dite_eq_left ht_lt]
    by_cases hg₀rem : g₀ ∈ rem
    · rw [ite_eq_left hg₀rem]
      let cand := st.2.filter fun i ↦ V.bundleVal i (insert g₀ st.1) ≤ α
      by_cases hcand : cand.Nonempty
      · rw [ite_eq_left hcand]
        refine ⟨Finset.insert_subset_iff.2 ⟨hg₀rem, hBrem⟩, ?_, ?_, hcand, ?_, ?_, ?_⟩
        · intro g hg
          rcases Finset.mem_insert.1 hg with rfl | hg'
          · dsimp [g₀]; omega
          · exact Nat.lt_succ_of_lt (hBlt g hg')
        · exact (Finset.filter_subset _ _).trans hAsub
        · intro i hi
          exact (Finset.mem_filter.1 hi).2
        · intro i hi hni
          by_cases hist : i ∈ st.2
          · have hnot : ¬ V.bundleVal i (insert g₀ st.1) ≤ α :=
              fun hle ↦ hni (Finset.mem_filter.2 ⟨hist, hle⟩)
            exact lt_of_not_ge hnot
          · exact lt_of_lt_of_le (hAout i hi hist) (bundleVal_mono V i (Finset.subset_insert _ _))
        · intro g hgrem hglt hgnot i hi
          have hgne : g ≠ g₀ := fun heq ↦ hgnot (heq ▸ Finset.mem_insert_self g₀ st.1)
          have hglt' : g.val < t := by
            have : g.val ≠ t := fun h ↦ hgne (Fin.ext h)
            omega
          have hgnot' : g ∉ st.1 := fun hm ↦ hgnot (Finset.mem_insert_of_mem hm)
          have hfilt : (insert g₀ st.1).filter (· < g) = st.1.filter (· < g) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hxlt⟩
              · exfalso; have : t < g.val := hxlt; omega
              · exact ⟨hx, hxlt⟩
            · rintro ⟨hx, hxlt⟩
              exact ⟨Or.inr hx, hxlt⟩
          rw [hfilt]
          exact hskip g hgrem hglt' hgnot' i hi
      · rw [ite_eq_right hcand]
        refine ⟨hBrem, fun g hg ↦ Nat.lt_succ_of_lt (hBlt g hg), hAsub, hAne, hAle, hAout, ?_⟩
        intro g hgrem hglt hgnot i hi
        by_cases hgeq : g = g₀
        · subst hgeq
          rw [hlt_eq]
          by_cases hist : i ∈ st.2
          · have hnot : ¬ V.bundleVal i (insert g₀ st.1) ≤ α :=
              fun hle ↦ hcand ⟨i, Finset.mem_filter.2 ⟨hist, hle⟩⟩
            rw [V.bundleVal_insert hg₀_not] at hnot
            exact lt_of_not_ge hnot
          · have hgt := hAout i hi hist
            linarith [V.weight_nonneg i g₀]
        · have hglt' : g.val < t := by
            have : g.val ≠ t := fun h ↦ hgeq (Fin.ext h)
            omega
          exact hskip g hgrem hglt' hgnot i hi
    · rw [ite_eq_right hg₀rem]
      refine ⟨hBrem, fun g hg ↦ Nat.lt_succ_of_lt (hBlt g hg), hAsub, hAne, hAle, hAout, ?_⟩
      intro g hgrem hglt hgnot i hi
      have hgne : g ≠ g₀ := fun heq ↦ hg₀rem (heq ▸ hgrem)
      have hglt' : g.val < t := by
        have : g.val ≠ t := fun h ↦ hgne (Fin.ext h)
        omega
      exact hskip g hgrem hglt' hgnot i hi

/-- **Multi-agent FFD reduction** ([HuangLu2021]; [HuangSegalHalevi2023]): if for a given `n > 0`
and `α ≥ 1`, every single-agent `RelaxedFFD n m α` configuration has last-bin cost at most `α`,
then every symmetric `n`-agent chore division instance admits an `α`-`WMMS` assignment. -/
theorem multiAgentFFD_reduction {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 1 ≤ α)
    (hsingle : ∀ {m : ℕ} (F : RelaxedFFD n m α),
      F.cost (F.bin.bundle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ≤ α) :
    ∀ {m : ℕ} (V : AdditiveValuation n m ℝ),
      ∃ A : BundleAllocation n m, IsAlphaWMMS (Entitlements.uniform n hn) V α A := by
  let w := Entitlements.uniform n hn
  intro m
  -- Step 1: reduce to sorted chores (nondecreasing), then reverse to antitone (nonincreasing).
  refine lemma_sorted_chores_of_entitlements (w := w) (fun V hVsort ↦ ?_)
  -- Step 2: handle `wmms = 0` or normalize so `mms = 1` for every agent.
  by_cases hzero : ∃ i₀ : Fin n, wmms w V i₀ = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    exact exists_isAlphaWMMS_of_wmms_eq_zero (by linarith) hi₀
  push Not at hzero
  have hpos : ∀ i : Fin n, 0 < wmms w V i :=
    fun i ↦ lt_of_le_of_ne (wmms_nonneg w V i) (Ne.symm (hzero i))
  let c : Fin n → ℝ := fun i ↦ 1 / wmms w V i
  have hc_pos : ∀ i : Fin n, 0 < c i := fun i ↦ div_pos one_pos (hpos i)
  have hc_nonneg : ∀ i : Fin n, 0 ≤ c i := fun i ↦ (hc_pos i).le
  -- Reverse chore ordering so `V'` is antitone (`0` is largest chore, `m - 1` is smallest).
  let V₁ := scaleValuation V c hc_nonneg
  let revPerm : Equiv.Perm (Fin m) := Fin.revPerm
  let V₂ := permuteChoresValuation V₁ (fun _ ↦ revPerm)
  have hV₂_anti : ∀ i : Fin n, Antitone (V₂.weight i) := by
    intro i a b hab
    simp only [V₂, V₁, permuteChoresValuation_weight, scaleValuation_weight]
    refine mul_le_mul_of_nonneg_left ((isSortedChores_iff.1 hVsort) i ?_) (hc_nonneg i)
    exact Fin.rev_le_rev.2 hab
  have hV₂_mms : ∀ i : Fin n, mms hn V₂ i = 1 := by
    intro i
    rw [← wmms_uniform_eq_mms hn V₂ i]
    change wmms w V₂ i = 1
    rw [wmms_permuteChoresValuation, wmms_scaleValuation]
    dsimp [c]
    exact one_div_mul_cancel (hpos i).ne'
  -- Step 3: construct `n` bins by running `ffdScan` inductively for `k = 0, …, n - 1`.
  have hbuild : ∀ k ≤ n, ∃ (ord : Fin k → Fin n) (B : Fin k → Finset (Fin m)),
      Function.Injective ord ∧
      (∀ a b : Fin k, a ≠ b → Disjoint (B a) (B b)) ∧
      (∀ a : Fin k, a.val + 1 < n → V₂.bundleVal (ord a) (B a) ≤ α) ∧
      (k = n → Finset.univ.biUnion B = Finset.univ) ∧
      (∀ (a : Fin k), a.val + 1 < n →
        ∀ g : Fin m, (∀ b : Fin k, b ≤ a → g ∉ B b) →
          ∀ i : Fin n, (∀ b : Fin k, b < a → ord b ≠ i) →
            α < V₂.bundleVal i ((B a).filter (· < g)) + V₂.weight i g) := by
    classical
    intro k hk
    induction k with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a,
        fun a ↦ Fin.elim0 a, fun h ↦ by omega, fun a ↦ Fin.elim0 a⟩
    | succ k ih =>
      obtain ⟨ord, B, hord_inj, hB_disj, hB_le, _, hB_skip⟩ := ih (Nat.le_of_succ_le hk)
      let usedAgents : Finset (Fin n) := Finset.univ.image ord
      let active : Finset (Fin n) := Finset.univ \ usedAgents
      let usedChores : Finset (Fin m) := Finset.univ.biUnion B
      let rem : Finset (Fin m) := Finset.univ \ usedChores
      have hcard_used : usedAgents.card = k := by
        rw [Finset.card_image_of_injective _ hord_inj, Finset.card_univ, Fintype.card_fin]
      have hact_ne : active.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin n)) ⊆ usedAgents :=
          Finset.sdiff_eq_empty_iff_subset.1 hemp
        have := Finset.card_le_card hsub
        simp only [Finset.card_univ, Fintype.card_fin, hcard_used] at this
        omega
      by_cases hlast : k + 1 = n
      · -- Final bin: assign all remaining chores `rem` to the unique remaining agent.
        obtain ⟨i_last, hi_last⟩ := hact_ne
        let ord' : Fin (k + 1) → Fin n := fun r ↦
          if hr : r.val < k then ord ⟨r.val, hr⟩ else i_last
        let B' : Fin (k + 1) → Finset (Fin m) := fun r ↦
          if hr : r.val < k then B ⟨r.val, hr⟩ else rem
        have hord'_inj : Function.Injective ord' := by
          intro a b hab
          by_cases ha : a.val < k <;> by_cases hb : b.val < k
          · simp only [ord', dite_eq_left ha, dite_eq_left hb] at hab
            exact Fin.ext (by simpa using congrArg Fin.val (hord_inj hab))
          · simp only [ord', dite_eq_left ha, dite_eq_right hb] at hab
            exact ((Finset.mem_sdiff.1 hi_last).2
              (Finset.mem_image.2 ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩)).elim
          · simp only [ord', dite_eq_right ha, dite_eq_left hb] at hab
            exact ((Finset.mem_sdiff.1 hi_last).2
              (Finset.mem_image.2 ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩)).elim
          · exact Fin.ext (by omega)
        refine ⟨ord', B', hord'_inj, ?_, ?_, ?_, ?_⟩
        · intro a b hab
          by_cases ha : a.val < k <;> by_cases hb : b.val < k
          · simp only [B', dite_eq_left ha, dite_eq_left hb]
            exact hB_disj _ _ (fun h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h)))
          · simp only [B', dite_eq_left ha, dite_eq_right hb]
            exact Finset.disjoint_sdiff.mono_left
              (Finset.subset_biUnion_of_mem B (Finset.mem_univ (⟨a.val, ha⟩ : Fin k)))
          · simp only [B', dite_eq_right ha, dite_eq_left hb]
            exact (Finset.disjoint_sdiff.mono_left
              (Finset.subset_biUnion_of_mem B (Finset.mem_univ (⟨b.val, hb⟩ : Fin k)))).symm
          · exact (hab (Fin.ext (by omega))).elim
        · intro a ha
          have hak : a.val < k := by omega
          simp only [ord', B', dite_eq_left hak]
          exact hB_le ⟨a.val, hak⟩ (by dsimp; omega)
        · intro _
          ext g
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          by_cases hg : g ∈ usedChores
          · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 hg
            exact ⟨⟨r.val, Nat.lt_succ_of_lt r.isLt⟩, by simp [B', dite_eq_left r.isLt, hr]⟩
          · exact ⟨⟨k, Nat.lt_succ_self k⟩, by simp [B', rem, hg]⟩
        · intro a ha g hgnot i hi
          have hak : a.val < k := by omega
          simp only [B', dite_eq_left hak]
          refine hB_skip ⟨a.val, hak⟩ (by dsimp; omega) g (fun b hb ↦ ?_) i (fun b hb ↦ ?_)
          · have h1 := hgnot ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ (by exact hb)
            simpa [B', dite_eq_left b.isLt] using h1
          · have h1 := hi ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ (by exact hb)
            simpa [ord', dite_eq_left b.isLt] using h1
      · -- Non-final bin `k < n - 1`: run `ffdScan` over all `m` chores!
        have hscan := ffdScan_spec V₂ (by linarith) rem active hact_ne m le_rfl
        let st := ffdScan V₂ α rem active m
        obtain ⟨i_new, hi_new⟩ := hscan.2.2.2.1
        have hi_act : i_new ∈ active := hscan.2.2.1 hi_new
        have hcost_new : V₂.bundleVal i_new st.1 ≤ α := hscan.2.2.2.2.1 i_new hi_new
        let ord' : Fin (k + 1) → Fin n := fun r ↦
          if hr : r.val < k then ord ⟨r.val, hr⟩ else i_new
        let B' : Fin (k + 1) → Finset (Fin m) := fun r ↦
          if hr : r.val < k then B ⟨r.val, hr⟩ else st.1
        have hord'_inj : Function.Injective ord' := by
          intro a b hab
          by_cases ha : a.val < k <;> by_cases hb : b.val < k
          · simp only [ord', dite_eq_left ha, dite_eq_left hb] at hab
            exact Fin.ext (by simpa using congrArg Fin.val (hord_inj hab))
          · simp only [ord', dite_eq_left ha, dite_eq_right hb] at hab
            exact ((Finset.mem_sdiff.1 hi_act).2
              (Finset.mem_image.2 ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩)).elim
          · simp only [ord', dite_eq_right ha, dite_eq_left hb] at hab
            exact ((Finset.mem_sdiff.1 hi_act).2
              (Finset.mem_image.2 ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩)).elim
          · exact Fin.ext (by omega)
        refine ⟨ord', B', hord'_inj, ?_, ?_, fun h ↦ (hlast h).elim, ?_⟩
        · intro a b hab
          by_cases ha : a.val < k <;> by_cases hb : b.val < k
          · simp only [B', dite_eq_left ha, dite_eq_left hb]
            exact hB_disj _ _ (fun h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h)))
          · simp only [B', dite_eq_left ha, dite_eq_right hb]
            exact (Finset.disjoint_sdiff.mono_left
              (Finset.subset_biUnion_of_mem B
                (Finset.mem_univ (⟨a.val, ha⟩ : Fin k)))).mono_right hscan.1
          · simp only [B', dite_eq_right ha, dite_eq_left hb]
            exact ((Finset.disjoint_sdiff.mono_left
              (Finset.subset_biUnion_of_mem B
                (Finset.mem_univ (⟨b.val, hb⟩ : Fin k)))).mono_right
              hscan.1).symm
          · exact (hab (Fin.ext (by omega))).elim
        · intro a ha
          by_cases hak : a.val < k
          · simp only [ord', B', dite_eq_left hak]
            exact hB_le ⟨a.val, hak⟩ (by dsimp; omega)
          · simp only [ord', B', dite_eq_right hak]
            exact hcost_new
        · intro a ha g hgnot i hi
          by_cases hak : a.val < k
          · simp only [B', dite_eq_left hak]
            refine hB_skip ⟨a.val, hak⟩ (by dsimp; omega) g (fun b hb ↦ ?_) i (fun b hb ↦ ?_)
            · have h1 := hgnot ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ (by exact hb)
              simpa [B', dite_eq_left b.isLt] using h1
            · have h1 := hi ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ (by exact hb)
              simpa [ord', dite_eq_left b.isLt] using h1
          · have hak_eq : a.val = k := by omega
            simp only [B', dite_eq_right hak]
            have hg_rem : g ∈ rem := by
              refine Finset.mem_sdiff.2 ⟨Finset.mem_univ g, ?_⟩
              intro hmem
              obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.1 hmem
              have hnot := hgnot ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ (by
                change b.val ≤ a.val; omega)
              simp only [B', dite_eq_left b.isLt] at hnot
              exact hnot hb
            have hg_not_st : g ∉ st.1 := by
              have hnot := hgnot a le_rfl
              simpa [B', dite_eq_right hak] using hnot
            have hi_act' : i ∈ active := by
              refine Finset.mem_sdiff.2 ⟨Finset.mem_univ i, ?_⟩
              intro hmem
              obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hmem
              have hne := hi ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ (by
                change b.val < a.val; omega)
              simp only [ord', dite_eq_left b.isLt] at hne
              exact hne hb
            exact hscan.2.2.2.2.2.2 g hg_rem g.isLt hg_not_st i hi_act'
  obtain ⟨ord, B, hord_inj, hB_disj, hB_le, hB_univ, hB_skip⟩ := hbuild n le_rfl
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let iLast : Fin n := ord lastIdx
  -- Construct `RelaxedFFD n m α` for the last agent `iLast`!
  obtain ⟨O, hOcomp, hOeq⟩ := exists_isComplete_mms_eq hn V₂ iLast
  have hOle1 : ∀ j : Fin n, ∑ g ∈ O.bundle j, V₂.weight iLast g ≤ 1 := by
    intro j
    have h1 := bundleVal_le_maxBundleCost hn V₂ iLast O j
    rw [hOeq, hV₂_mms iLast] at h1
    exact h1
  let BAlloc : BundleAllocation n m :=
    { bundle := B
      pairwiseDisjoint := fun a b hab ↦ hB_disj a b hab }
  have hBAlloc_comp : BAlloc.IsComplete := by
    rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ]
    exact hB_univ rfl
  let F : RelaxedFFD n m α :=
    { v := V₂.weight iLast
      nonneg := V₂.weight_nonneg iLast
      antitone := hV₂_anti iLast
      opt := O
      opt_complete := hOcomp
      opt_le_one := hOle1
      bin := BAlloc
      bin_complete := hBAlloc_comp
      skip := fun {k r} hkr b hb ↦ by
        have hklt : k.val + 1 < n := by omega
        refine hB_skip k hklt b (fun c hck hcb ↦ ?_) iLast (fun c hck hce ↦ ?_)
        · have hcr : c ≠ r := fun heq ↦ by subst heq; exact not_le_of_gt hkr hck
          exact Finset.disjoint_left.1 (hB_disj c r hcr) hcb hb
        · have hcl : c = lastIdx := hord_inj hce
          have : c.val < k.val := hck
          have : c.val = n - 1 := congrArg Fin.val hcl
          omega }
  have hlast_le : V₂.bundleVal iLast (B lastIdx) ≤ α := hsingle F
  -- Map `BAlloc` via `ord` back to `Fin n` and pull back along `revPerm` and scaling `c`.
  let eOrd : Equiv.Perm (Fin n) := Equiv.ofBijective ord (Finite.injective_iff_bijective.1 hord_inj)
  let A₂ : BundleAllocation n m := BAlloc.relabel eOrd.symm
  have hA₂_comp : A₂.IsComplete := (BundleAllocation.isComplete_relabel eOrd.symm).2 hBAlloc_comp
  have hA₂_bound : ∀ i : Fin n, V₂.bundleVal i (A₂.bundle i) ≤ α := by
    intro i
    let k := eOrd.symm i
    have hik : ord k = i := by
      have : eOrd k = i := eOrd.apply_symm_apply i
      simpa [eOrd] using this
    change V₂.bundleVal i (B k) ≤ α
    rw [← hik]
    by_cases hk : k.val + 1 < n
    · exact hB_le k hk
    · have hk_last : k = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
      rw [hk_last]
      exact hlast_le
  -- Pull back along `revPerm` and undo scaling `c`.
  let A : BundleAllocation n m := permuteChoresAlloc A₂ revPerm
  refine ⟨A, isAlphaWMMS_iff.2 ⟨isComplete_permuteChoresAlloc revPerm hA₂_comp, fun i ↦ ?_⟩⟩
  have h1 : V₁.bundleVal i (A.bundle i) = V₂.bundleVal i (A₂.bundle i) := by
    simp only [A, permuteChoresAlloc_bundle, V₂, permuteChoresValuation_bundleVal]
  have h2 := hA₂_bound i
  rw [← h1, scaleValuation_bundleVal] at h2
  dsimp [c] at h2
  have h3 : V.bundleVal i (A.bundle i) / wmms w V i ≤ α := by
    rw [div_eq_inv_mul]
    simpa [one_div] using h2
  exact (div_le_iff₀ (hpos i)).1 h3

/-! ### Universal Relaxed FFD Lemmas (shared by `n = 3` and `n = 4`) -/

/-- Prune all chores strictly after `g₀` (i.e. with index `> g₀`) from a `RelaxedFFD n m α`
instance, yielding a `RelaxedFFD n (g₀.val + 1) α` where every item has index `≤ g₀` (hence cost
`≥ F.v g₀`) and every bundle is restricted to `{ g | g ≤ g₀ }`. -/
def RelaxedFFD.prune {n m : ℕ} {α : ℝ} (F : RelaxedFFD n m α) (g₀ : Fin m) :
    RelaxedFFD n (g₀.val + 1) α where
  v x := F.v ⟨x.val, Nat.lt_of_lt_of_le x.isLt g₀.isLt⟩
  nonneg x := F.nonneg _
  antitone a b hab := F.antitone (Fin.le_def.2 hab)
  opt :=
    { bundle j := (Finset.univ : Finset (Fin (g₀.val + 1))).filter fun x ↦
        (⟨x.val, Nat.lt_of_lt_of_le x.isLt g₀.isLt⟩ : Fin m) ∈ F.opt.bundle j
      pairwiseDisjoint i j hij := by
        refine Finset.disjoint_left.2 fun x hxi hxj ↦ ?_
        exact Finset.disjoint_left.1 (F.opt.pairwiseDisjoint hij)
          (Finset.mem_filter.1 hxi).2 (Finset.mem_filter.1 hxj).2 }
  opt_complete x := by
    obtain ⟨j, hj⟩ := F.opt_complete ⟨x.val, Nat.lt_of_lt_of_le x.isLt g₀.isLt⟩
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ x, hj⟩⟩
  opt_le_one j := by
    let emb : Fin (g₀.val + 1) → Fin m := fun x ↦ ⟨x.val, Nat.lt_of_lt_of_le x.isLt g₀.isLt⟩
    have hinj : Function.Injective emb :=
      fun a b h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)
    have hsub : ((Finset.univ : Finset (Fin (g₀.val + 1))).filter fun x ↦
        emb x ∈ F.opt.bundle j).image emb ⊆ F.opt.bundle j := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact (Finset.mem_filter.1 hx).2
    calc
      ∑ x ∈ (Finset.univ : Finset (Fin (g₀.val + 1))).filter (fun x ↦ emb x ∈ F.opt.bundle j),
          F.v (emb x)
          = ∑ y ∈ ((Finset.univ : Finset (Fin (g₀.val + 1))).filter
              (fun x ↦ emb x ∈ F.opt.bundle j)).image emb, F.v y :=
            (Finset.sum_image fun _ _ _ _ h ↦ hinj h).symm
      _ ≤ ∑ y ∈ F.opt.bundle j, F.v y := F.cost_mono hsub
      _ ≤ 1 := F.opt_le_one j
  bin :=
    { bundle k := (Finset.univ : Finset (Fin (g₀.val + 1))).filter fun x ↦
        (⟨x.val, Nat.lt_of_lt_of_le x.isLt g₀.isLt⟩ : Fin m) ∈ F.bin.bundle k
      pairwiseDisjoint i j hij := by
        refine Finset.disjoint_left.2 fun x hxi hxj ↦ ?_
        exact Finset.disjoint_left.1 (F.bin.pairwiseDisjoint hij)
          (Finset.mem_filter.1 hxi).2 (Finset.mem_filter.1 hxj).2 }
  bin_complete x := by
    obtain ⟨k, hk⟩ := F.bin_complete ⟨x.val, Nat.lt_of_lt_of_le x.isLt g₀.isLt⟩
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ x, hk⟩⟩
  skip {k r} hkr b hb := by
    let emb : Fin (g₀.val + 1) → Fin m := fun x ↦ ⟨x.val, Nat.lt_of_lt_of_le x.isLt g₀.isLt⟩
    have hinj : Function.Injective emb :=
      fun a b h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)
    have hb' : emb b ∈ F.bin.bundle r := (Finset.mem_filter.1 hb).2
    have h1 := F.skip hkr (emb b) hb'
    have hfilt : (((Finset.univ : Finset (Fin (g₀.val + 1))).filter
        (fun x ↦ emb x ∈ F.bin.bundle k)).filter (· < b)).image emb =
        (F.bin.bundle k).filter (· < emb b) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, ⟨hxk, hxlt⟩, rfl⟩
        exact ⟨hxk, hxlt⟩
      · rintro ⟨hyk, hylt⟩
        have hylt' : y.val < g₀.val + 1 := by
          have : y.val < b.val := hylt
          have : b.val < g₀.val + 1 := b.isLt
          omega
        exact ⟨⟨y.val, hylt'⟩, ⟨hyk, hylt⟩, Fin.ext rfl⟩
    have hsum : ∑ c ∈ ((Finset.univ : Finset (Fin (g₀.val + 1))).filter
        (fun x ↦ emb x ∈ F.bin.bundle k)).filter (· < b), F.v (emb c) =
        ∑ y ∈ (F.bin.bundle k).filter (· < emb b), F.v y := by
      rw [← hfilt, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    rw [hsum]
    exact h1

/-- If `F` has overflowing last bin `F.cost (F.bin.bundle last) > α > 1`, then pruning at the
largest index `g₀` in `F.bin.bundle last` produces a `RelaxedFFD` where `g₀` is the smallest-value
item of the ENTIRE instance and `F.bin.bundle last` is unchanged. -/
theorem RelaxedFFD.exists_pruned_overflow {n m : ℕ} {α : ℝ} (hn : 0 < n) (hα : 1 < α)
    (F : RelaxedFFD n m α)
    (hover : α < F.cost (F.bin.bundle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) :
    ∃ (m' : ℕ) (F' : RelaxedFFD n m' α) (hm' : 0 < m'),
      let xmin := F'.v ⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩
      (⟨m' - 1, Nat.sub_lt hm' Nat.one_pos⟩ ∈ F'.bin.bundle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∧
      (∀ g : Fin m', xmin ≤ F'.v g) ∧
      α < F'.cost (F'.bin.bundle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hne : (F.bin.bundle last).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp] at hover
    simp [RelaxedFFD.cost] at hover
    linarith
  let g₀ : Fin m := (F.bin.bundle last).max' hne
  have hg₀_mem : g₀ ∈ F.bin.bundle last := Finset.max'_mem _ hne
  let F' := F.prune g₀
  refine ⟨g₀.val + 1, F', Nat.succ_pos _, ?_, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simpa [g₀] using hg₀_mem
  · intro g
    exact F'.antitone (Nat.le_sub_one_of_lt g.isLt)
  · let emb : Fin (g₀.val + 1) → Fin m := fun x ↦ ⟨x.val, Nat.lt_of_lt_of_le x.isLt g₀.isLt⟩
    have hinj : Function.Injective emb := fun a b h ↦
      Fin.ext (by simpa [emb] using congrArg Fin.val h)
    have himg : (F'.bin.bundle last).image emb = F.bin.bundle last := by
      ext y
      simp only [F', RelaxedFFD.prune, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy
        have hle : y ≤ g₀ := Finset.le_max' _ y hy
        exact ⟨⟨y.val, Nat.lt_succ_of_le hle⟩, hy, Fin.ext rfl⟩
    have hcost_eq : F'.cost (F'.bin.bundle last) = F.cost (F.bin.bundle last) := by
      simp only [RelaxedFFD.cost]
      rw [← himg, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
      rfl
    rw [hcost_eq]
    exact hover

/-- Universal `|B_{n-1}| ≠ 0, 1, 2` lemma (works for ALL `n > 0` and ALL `α > 1`!). -/
theorem RelaxedFFD.three_le_card_last {n m : ℕ} {α : ℝ} (hn : 0 < n) (hα : 1 < α)
    (F : RelaxedFFD n m α)
    (hover : α < F.cost (F.bin.bundle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) :
    3 ≤ (F.bin.bundle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).card := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  by_contra hlt
  change ¬ 3 ≤ (F.bin.bundle last).card at hlt
  have hle2 : (F.bin.bundle last).card ≤ 2 := by omega
  rcases (by omega : (F.bin.bundle last).card = 2 ∨ (F.bin.bundle last).card ≤ 1) with h2 | hle1
  · -- `|B_{n-1}| = 2`: `B_{n-1} = {x₁, x₂}` with `x₁ < x₂` (so `v x₁ ≥ v x₂`).
    obtain ⟨x₁, x₂, hne, hpair⟩ := Finset.card_eq_two.1 h2
    -- WLOG `x₁ < x₂` (so `F.v x₂ ≤ F.v x₁`).
    wlog hxlt : x₁ < x₂ generalizing x₁ x₂
    · exact this x₂ x₁ hne.symm (by rw [hpair,
      Finset.pair_comm]) (lt_of_le_of_ne (le_of_not_gt hxlt) hne.symm)
    have hx1_ge : F.v x₂ ≤ F.v x₁ := F.antitone hxlt.le
    have hsum12 : α < F.v x₁ + F.v x₂ := by
      rw [hpair] at hover
      simpa [RelaxedFFD.cost, Finset.sum_pair hne] using hover
    have hx1_half : (1 : ℝ) / 2 < F.v x₁ := by linarith
    -- Every bin `k < last` must contain an item `a_k < x₁` (hence `F.v a_k ≥ F.v x₁ > 1/2`).
    have hex_big : ∀ k : Fin n, k < last → ∃ a ∈ F.bin.bundle k, a < x₁ := by
      intro k hk
      by_contra hnone
      push Not at hnone
      have hemp : (F.bin.bundle k).filter (· < x₁) = ∅ := by
        ext c
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hck, hclt⟩
        exact not_lt_of_ge (hnone c hck) hclt
      have hsk := F.skip hk x₁ (by rw [hpair]; exact Finset.mem_insert_self _ _)
      rw [hemp, Finset.sum_empty, zero_add] at hsk
      linarith [F.v_le_one x₁]
    classical
    let rep : Fin n → Fin m := fun k ↦
      if hk : k < last then Classical.choose (hex_big k hk) else x₁
    have hrep_bin : ∀ k : Fin n, rep k ∈ F.bin.bundle k := by
      intro k
      by_cases hk : k < last
      · simp only [rep, dite_eq_left hk]
        exact (Classical.choose_spec (hex_big k hk)).1
      · have hkeq : k = last := by
          have hk_ge : n - 1 ≤ k.val := not_lt.1 hk
          have := k.isLt
          exact Fin.ext (by dsimp [last]; omega)
        subst hkeq
        simp only [rep, dite_eq_right hk, hpair, Finset.mem_insert, true_or]
    have hrep_ge : ∀ k : Fin n, F.v x₁ ≤ F.v (rep k) := by
      intro k
      by_cases hk : k < last
      · simp only [rep, dite_eq_left hk]
        exact F.antitone (Classical.choose_spec (hex_big k hk)).2.le
      · simp only [rep, dite_eq_right hk, le_rfl]
    have hrep_inj : Function.Injective rep := fun a b hab ↦
      F.bin.eq_of_mem_bundle (hrep_bin a) (hab ▸ hrep_bin b)
    -- Map each `k : Fin n` to the unique optimal bin `optIdx k` containing `rep k`.
    let optIdx : Fin n → Fin n := fun k ↦ Classical.choose (F.opt_complete (rep k))
    have hoptIdx_mem : ∀ k : Fin n, rep k ∈ F.opt.bundle (optIdx k) :=
      fun k ↦ Classical.choose_spec (F.opt_complete (rep k))
    have hoptIdx_inj : Function.Injective optIdx := by
      intro a b hab
      by_contra hne_ab
      have hne_rep : rep a ≠ rep b := fun h ↦ hne_ab (hrep_inj h)
      have hsub : ({rep a, rep b} : Finset (Fin m)) ⊆ F.opt.bundle (optIdx a) := by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact hoptIdx_mem a
        · rw [Finset.mem_singleton.1 hy', hab]
          exact hoptIdx_mem b
      have h1 : F.v (rep a) + F.v (rep b) ≤ 1 := by
        calc
          F.v (rep a) + F.v (rep b) = F.cost {rep a, rep b} := by
            simp [RelaxedFFD.cost, Finset.sum_pair hne_rep]
          _ ≤ F.cost (F.opt.bundle (optIdx a)) := F.cost_mono hsub
          _ ≤ 1 := F.opt_le_one (optIdx a)
      linarith [hrep_ge a, hrep_ge b]
    -- `optIdx` is bijective, so `x₂`'s optimal bin also contains some `rep k` (distinct from
    -- `x₂`!).
    obtain ⟨j₂, hj₂⟩ := F.opt_complete x₂
    obtain ⟨k, hk⟩ := (Finite.injective_iff_bijective.1 hoptIdx_inj).2 j₂
    have hne_kx2 : rep k ≠ x₂ := by
      intro heq
      have h1 : x₂ ∈ F.bin.bundle k := heq ▸ hrep_bin k
      have h2 : x₂ ∈ F.bin.bundle last := by rw [hpair]; simp
      have hkl : k = last := F.bin.eq_of_mem_bundle h1 h2
      subst hkl
      simp only [rep, lt_irrefl, dite_false] at heq
      exact hne heq
    have hsub2 : ({rep k, x₂} : Finset (Fin m)) ⊆ F.opt.bundle j₂ := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact hk ▸ hoptIdx_mem k
      · exact (Finset.mem_singleton.1 hy') ▸ hj₂
    have hle1 : F.v (rep k) + F.v x₂ ≤ 1 := by
      calc
        F.v (rep k) + F.v x₂ = F.cost {rep k, x₂} := by
          simp [RelaxedFFD.cost, Finset.sum_pair hne_kx2]
        _ ≤ F.cost (F.opt.bundle j₂) := F.cost_mono hsub2
        _ ≤ 1 := F.opt_le_one j₂
    linarith [hrep_ge k]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle1 with h0 | h1
    · rw [Finset.card_eq_zero.1 h0] at hover
      simp [RelaxedFFD.cost] at hover
      linarith
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
      rw [hx] at hover
      simp [RelaxedFFD.cost] at hover
      linarith [F.v_le_one x]

/-- Universal lower bound on `xmin`: if every item has `F.v g ≥ xmin`, `g_min ∈ B_{n-1}`, and
`α < F.cost (B_{n-1})`, then `((n : ℝ) * α - n) / (n - 1) < xmin`. -/
theorem RelaxedFFD.xmin_gt {n m : ℕ} {α : ℝ} (hn : 1 < n)
    (F : RelaxedFFD n m α) {gmin : Fin m}
    (hgmin : gmin ∈ F.bin.bundle ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
    (hover : α < F.cost (F.bin.bundle ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)) :
    ((n : ℝ) * α - (n : ℝ)) < ((n - 1 : ℕ) : ℝ) * F.v gmin := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  have hsum_le : ∑ k : Fin n, F.cost (F.bin.bundle k) ≤ (n : ℝ) := F.sum_bins_le
  have hsplit : ∑ k : Fin n, F.cost (F.bin.bundle k) =
      (∑ k ∈ Finset.univ.erase last, F.cost (F.bin.bundle k)) + F.cost (F.bin.bundle last) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ last)).symm.trans (add_comm _ _)
  have hcard_erase : (Finset.univ.erase last).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin]
  have hne_erase : (Finset.univ.erase last).Nonempty := Finset.card_pos.1 (by omega)
  have hlt_erase : ((n - 1 : ℕ) : ℝ) * (α - F.v gmin) <
      ∑ k ∈ Finset.univ.erase last, F.cost (F.bin.bundle k) := by
    have hlt := Finset.sum_lt_sum_of_nonempty hne_erase (f := fun _ ↦ α - F.v gmin)
      (g := fun k ↦ F.cost (F.bin.bundle k)) fun k hk ↦ by
        have hkne : k ≠ last := Finset.ne_of_mem_erase hk
        have hklt : k < last := Fin.lt_def.2 (by
          have h1 := k.isLt; have h2 : k.val ≠ n - 1 :=
            fun h ↦ hkne (Fin.ext h); dsimp [last]; omega)
        linarith [F.skip_full hklt hgmin]
    rw [Finset.sum_const, hcard_erase, nsmul_eq_mul] at hlt
    exact hlt
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hmul : ((n - 1 : ℕ) : ℝ) * α + α = (n : ℝ) * α := by
    rw [← hcast]
    ring
  linarith

/-- Deleting a singleton bin `B_{k₀} = {a}` (with `a + xmin > α > 1`, so `a` is alone in its
optimal bin!) reduces `RelaxedFFD (n + 1) m α` to `RelaxedFFD n m' α` while preserving `last`! -/
theorem RelaxedFFD.reduce_singleton_bin {n m : ℕ} {α : ℝ} (hn : 0 < n) (hα : 1 < α)
    (F : RelaxedFFD (n + 1) m α) {gmin : Fin m}
    (hmin : ∀ g : Fin m, F.v gmin ≤ F.v g)
    (hgmin : gmin ∈ F.bin.bundle ⟨n, Nat.lt_succ_self n⟩)
    {k₀ : Fin (n + 1)} (hk₀ : k₀ < ⟨n, Nat.lt_succ_self n⟩)
    (hcard1 : (F.bin.bundle k₀).card = 1) :
    ∃ (m' : ℕ) (F' : RelaxedFFD n m' α),
      F'.cost (F'.bin.bundle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) =
        F.cost (F.bin.bundle ⟨n, Nat.lt_succ_self n⟩) := by
  classical
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hcard1
  have ha_sum : α < F.v a + F.v gmin := by
    have h1 := F.skip_full hk₀ hgmin
    rw [ha_eq] at h1
    simpa [RelaxedFFD.cost] using h1
  -- `a` is ALONE in its optimal bin `j₀` (since for any other `g`, `F.v a + F.v g ≥ F.v a + F.v
  -- gmin > α > 1`)!
  obtain ⟨j₀, hj₀⟩ := F.opt_complete a
  have hopt_j₀ : F.opt.bundle j₀ = {a} := by
    ext g
    simp only [Finset.mem_singleton]
    constructor
    · intro hg
      by_contra hga
      have hsub : ({a, g} : Finset (Fin m)) ⊆ F.opt.bundle j₀ := by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact hj₀
        · exact (Finset.mem_singleton.1 hy') ▸ hg
      have hle : F.v a + F.v g ≤ 1 := by
        calc
          F.v a + F.v g = F.cost {a, g} := by simp [RelaxedFFD.cost, Finset.sum_pair (Ne.symm hga)]
          _ ≤ F.cost (F.opt.bundle j₀) := F.cost_mono hsub
          _ ≤ 1 := F.opt_le_one j₀
      linarith [hmin g]
    · rintro rfl; exact hj₀
  -- Remove `a` from chores (`Fin (m - 1)` via `a.succAbove`), `k₀` from FFD bins (`k₀.succAbove`),
  -- and `j₀` from optimal bins (`j₀.succAbove`).
  have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  let m' := m - 1
  have hm_eq : m' + 1 = m := Nat.sub_add_cancel hm_pos
  let castM : Fin (m' + 1) ≃o Fin m := Fin.castOrderIso hm_eq
  let a' : Fin (m' + 1) := castM.symm a
  let embM : Fin m' ↪o Fin m := (Fin.succAboveOrderEmb a').trans castM.toOrderEmbedding
  have hembM_ne : ∀ x : Fin m', embM x ≠ a := fun x heq ↦ by
    have : a'.succAbove x = a' := castM.injective (by simpa [embM, a'] using heq)
    exact Fin.succAbove_ne a' x this
  have hembM_surj : ∀ g : Fin m, g ≠ a → ∃ x : Fin m', embM x = g := fun g hga ↦ by
    have hne' : castM.symm g ≠ a' := fun h ↦ hga (castM.symm.injective h)
    obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hne'
    exact ⟨x, by simp [embM, hx]⟩
  let embK : Fin n ↪o Fin (n + 1) := Fin.succAboveOrderEmb k₀
  let embJ : Fin n ↪o Fin (n + 1) := Fin.succAboveOrderEmb j₀
  have hlast_embK : embK ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = ⟨n, Nat.lt_succ_self n⟩ := by
    have hlt : k₀.val < n := hk₀
    have hcast : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).castSucc ≥ k₀ := by
      change k₀.val ≤ n - 1
      omega
    simp only [embK, Fin.succAboveOrderEmb_apply, Fin.succAbove]
    rw [ite_eq_right (not_lt.2 hcast)]
    exact Fin.ext (by dsimp; omega)
  let F' : RelaxedFFD n m' α :=
    { v := fun x ↦ F.v (embM x)
      nonneg := fun x ↦ F.nonneg (embM x)
      antitone := fun x y hxy ↦ F.antitone (embM.monotone hxy)
      opt :=
        { bundle := fun j ↦ Finset.univ.filter fun x : Fin m' ↦ embM x ∈ F.opt.bundle (embJ j)
          pairwiseDisjoint := fun i j hij ↦ Finset.disjoint_left.2 fun x hxi hxj ↦
            Finset.disjoint_left.1 (F.opt.pairwiseDisjoint (embJ.injective.ne hij))
              (Finset.mem_filter.1 hxi).2 (Finset.mem_filter.1 hxj).2 }
      opt_complete := fun x ↦ by
        obtain ⟨j, hj⟩ := F.opt_complete (embM x)
        have hne : j ≠ j₀ := by
          intro heq; subst heq; rw [hopt_j₀, Finset.mem_singleton] at hj
          exact hembM_ne x hj
        obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ x, hj⟩⟩
      opt_le_one := fun j ↦ by
        have hsub : (Finset.univ.filter fun x : Fin m' ↦ embM x ∈ F.opt.bundle (embJ j)).image embM
            ⊆ F.opt.bundle (embJ j) := by
          intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact (Finset.mem_filter.1 hx).2
        calc
          ∑ x ∈ Finset.univ.filter (fun x : Fin m' ↦ embM x ∈ F.opt.bundle (embJ j)), F.v (embM x)
              = ∑ y ∈ (Finset.univ.filter (fun x : Fin m' ↦
                  embM x ∈ F.opt.bundle (embJ j))).image embM, F.v y :=
                (Finset.sum_image fun _ _ _ _ h ↦ embM.injective h).symm
          _ ≤ F.cost (F.opt.bundle (embJ j)) := F.cost_mono hsub
          _ ≤ 1 := F.opt_le_one (embJ j)
      bin :=
        { bundle := fun k ↦ Finset.univ.filter fun x : Fin m' ↦ embM x ∈ F.bin.bundle (embK k)
          pairwiseDisjoint := fun i j hij ↦ Finset.disjoint_left.2 fun x hxi hxj ↦
            Finset.disjoint_left.1 (F.bin.pairwiseDisjoint (embK.injective.ne hij))
              (Finset.mem_filter.1 hxi).2 (Finset.mem_filter.1 hxj).2 }
      bin_complete := fun x ↦ by
        obtain ⟨k, hk⟩ := F.bin_complete (embM x)
        have hne : k ≠ k₀ := by
          intro heq; subst heq; rw [ha_eq, Finset.mem_singleton] at hk
          exact hembM_ne x hk
        obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨k', Finset.mem_filter.2 ⟨Finset.mem_univ x, hk⟩⟩
      skip := fun {k r} hkr b hb ↦ by
        have hkr' : embK k < embK r := embK.strictMono hkr
        have hb' : embM b ∈ F.bin.bundle (embK r) := (Finset.mem_filter.1 hb).2
        have hsk := F.skip hkr' (embM b) hb'
        have himg : ((Finset.univ.filter fun x : Fin m' ↦ embM x ∈ F.bin.bundle (embK k)).filter
            (· < b)).image embM = (F.bin.bundle (embK k)).filter (· < embM b) := by
          ext y
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, ⟨hxk, hxlt⟩, rfl⟩
            exact ⟨hxk, embM.strictMono hxlt⟩
          · rintro ⟨hyk, hylt⟩
            have hyne : y ≠ a := fun heq ↦ by
              have hkne : embK k ≠ k₀ := Fin.succAbove_ne k₀ k
              exact Finset.disjoint_left.1 (F.bin.pairwiseDisjoint hkne) hyk
                (by rw [ha_eq, heq]; exact Finset.mem_singleton_self a)
            obtain ⟨x, rfl⟩ := hembM_surj y hyne
            exact ⟨x, ⟨hyk, embM.lt_iff_lt.1 hylt⟩, rfl⟩
        have hsum : ∑ c ∈ (Finset.univ.filter fun x : Fin m' ↦
            embM x ∈ F.bin.bundle (embK k)).filter (· < b), F.v (embM c) =
            ∑ y ∈ (F.bin.bundle (embK k)).filter (· < embM b), F.v y := by
          rw [← himg, Finset.sum_image fun _ _ _ _ h ↦ embM.injective h]
        rw [hsum]
        exact hsk }
  refine ⟨m', F', ?_⟩
  have himg_last : (F'.bin.bundle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).image embM =
      F.bin.bundle ⟨n, Nat.lt_succ_self n⟩ := by
    ext y
    simp only [F', hlast_embK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      have hyne : y ≠ a := fun heq ↦ by
        exact Finset.disjoint_left.1 (F.bin.pairwiseDisjoint hk₀.ne') hy
          (by rw [ha_eq, heq]; exact Finset.mem_singleton_self a)
      obtain ⟨x, rfl⟩ := hembM_surj y hyne
      exact ⟨x, hy, rfl⟩
  simp only [RelaxedFFD.cost, F']
  rw [← himg_last, Finset.sum_image fun _ _ _ _ h ↦ embM.injective h]

/-- General Counting Lemma for `|B_{n-1}| = 3`: if every item has `v g ≥ xmin`, `gmin ∈ B_{n-1}`,
and `|B_{n-1}| = 3` with `1 < α`, then `xmin ≤ 1 / 3`. -/
theorem RelaxedFFD.xmin_le_third_of_card_three {n m : ℕ} {α : ℝ} (hn : 0 < n) (hα : 1 < α)
    (F : RelaxedFFD n m α) {gmin : Fin m}
    (hmin : ∀ g : Fin m, F.v gmin ≤ F.v g)
    (hgmin : gmin ∈ F.bin.bundle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    (hcard3 : (F.bin.bundle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).card = 3) :
    F.v gmin ≤ 1 / 3 := by
  classical
  by_contra hgt
  push Not at hgt
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  -- Every non-last bin has `card ≥ 1`; let `S1` be the set of non-last bins of size `1`.
  have hge1 : ∀ k : Fin n, k ≠ last → 1 ≤ (F.bin.bundle k).card := by
    intro k hkne
    by_contra h0
    have hemp : F.bin.bundle k = ∅ := Finset.card_eq_zero.1 (by omega)
    have hklt : k < last := Fin.lt_def.2 (by
      have := k.isLt; have : k.val ≠ n - 1 := fun h ↦ hkne (Fin.ext h); dsimp [last]; omega)
    have hsk := F.skip_full hklt hgmin
    rw [hemp] at hsk
    simp [RelaxedFFD.cost] at hsk
    linarith [F.v_le_one gmin]
  let S1 : Finset (Fin n) := (Finset.univ.erase last).filter fun k ↦ (F.bin.bundle k).card = 1
  -- Each bin in `S1` contains a single item `a_k` with `a_k + gmin > α > 1`, so `a_k` is alone in
  -- its optimal bin!
  have hS1_opt : ∀ k ∈ S1, ∃ j : Fin n, F.opt.bundle j = F.bin.bundle k := by
    intro k hk
    have hk1 : (F.bin.bundle k).card = 1 := (Finset.mem_filter.1 hk).2
    have hkne : k ≠ last := Finset.ne_of_mem_erase (Finset.mem_filter.1 hk).1
    have hklt : k < last := Fin.lt_def.2 (by
      have := k.isLt; have : k.val ≠ n - 1 := fun h ↦ hkne (Fin.ext h); dsimp [last]; omega)
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hk1
    have hsk := F.skip_full hklt hgmin
    rw [ha_eq] at hsk
    simp [RelaxedFFD.cost] at hsk
    obtain ⟨j, hj⟩ := F.opt_complete a
    refine ⟨j, ?_⟩
    rw [ha_eq]
    ext g
    simp only [Finset.mem_singleton]
    constructor
    · intro hg
      by_contra hga
      have hsub : ({a, g} : Finset (Fin m)) ⊆ F.opt.bundle j := by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact hj
        · exact (Finset.mem_singleton.1 hy') ▸ hg
      have hle : F.v a + F.v g ≤ 1 := by
        calc
          F.v a + F.v g = F.cost {a, g} := by simp [RelaxedFFD.cost, Finset.sum_pair (Ne.symm hga)]
          _ ≤ F.cost (F.opt.bundle j) := F.cost_mono hsub
          _ ≤ 1 := F.opt_le_one j
      linarith [hmin g]
    · rintro rfl; exact hj
  -- Every optimal bin holds at most 2 items (since every item `> 1/3`), and the `S1.card` optimal
  -- bins from `S1` each hold only 1 item!
  have hopt_le2 : ∀ j : Fin n, (F.opt.bundle j).card ≤ 2 := by
    intro j
    by_contra h3
    have hge3 : (3 : ℝ) ≤ ((F.opt.bundle j).card : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ (F.opt.bundle j).card)
    have hsum : ((F.opt.bundle j).card : ℝ) * F.v gmin ≤ F.cost (F.opt.bundle j) := by
      calc
        ((F.opt.bundle j).card : ℝ) * F.v gmin = ∑ _g ∈ F.opt.bundle j, F.v gmin := by simp
        _ ≤ ∑ g ∈ F.opt.bundle j, F.v g := Finset.sum_le_sum fun g _ ↦ hmin g
        _ = F.cost (F.opt.bundle j) := rfl
    have h1 : F.cost (F.opt.bundle j) ≤ 1 := F.opt_le_one j
    nlinarith
  let optS1 : Finset (Fin n) := S1.image fun k ↦
    if hk : k ∈ S1 then Classical.choose (hS1_opt k hk) else last
  have hoptS1_card : optS1.card = S1.card := by
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    have ha' : a ∈ S1 := ha
    have hb' : b ∈ S1 := hb
    simp only [dite_eq_left ha', dite_eq_left hb'] at hab
    have h1 := Classical.choose_spec (hS1_opt a ha')
    have h2 := Classical.choose_spec (hS1_opt b hb')
    rw [hab] at h1
    have heq : F.bin.bundle a = F.bin.bundle b := h1.symm.trans h2
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 ha').2
    exact F.bin.eq_of_mem_bundle (g := x) (by rw [hx]; simp) (by rw [← heq, hx]; simp)
  have hoptS1_card1 : ∀ j ∈ optS1, (F.opt.bundle j).card = 1 := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
    simp only [dite_eq_left hk]
    rw [Classical.choose_spec (hS1_opt k hk)]
    exact (Finset.mem_filter.1 hk).2
  -- Upper bound total items from optimal bins: `≤ 2 * n - S1.card`.
  have htot_upper : ∑ j : Fin n, (F.opt.bundle j).card ≤ 2 * n - S1.card := by
    have hsplit : ∑ j : Fin n, (F.opt.bundle j).card =
        (∑ j ∈ optS1, (F.opt.bundle j).card) +
        (∑ j ∈ Finset.univ \ optS1, (F.opt.bundle j).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have h1 : ∑ j ∈ optS1, (F.opt.bundle j).card = S1.card := by
      rw [Finset.sum_congr rfl hoptS1_card1, Finset.sum_const, smul_eq_mul, mul_one, hoptS1_card]
    have h2 : ∑ j ∈ Finset.univ \ optS1, (F.opt.bundle j).card ≤ 2 * (n - S1.card) := by
      calc
        ∑ j ∈ Finset.univ \ optS1, (F.opt.bundle j).card
            ≤ ∑ _j ∈ Finset.univ \ optS1, 2 := Finset.sum_le_sum fun j _ ↦ hopt_le2 j
        _ = (Finset.univ \ optS1).card * 2 := by simp
        _ = 2 * (n - S1.card) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin,
            hoptS1_card, mul_comm]
    have hle_n : S1.card ≤ n := by
      calc S1.card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
    omega
  -- Lower bound total items from FFD bins: `≥ S1.card + 2 * (n - 1 - S1.card) + 3 = 2 * n + 1 -
  -- S1.card`!
  have htot_lower : 2 * n + 1 - S1.card ≤ ∑ k : Fin n, (F.bin.bundle k).card := by
    change (F.bin.bundle last).card = 3 at hcard3
    have hsplit : ∑ k : Fin n, (F.bin.bundle k).card =
        (∑ k ∈ Finset.univ.erase last, (F.bin.bundle k).card) + (F.bin.bundle last).card :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ last)).symm.trans (add_comm _ _)
    have hS1_sub : S1 ⊆ Finset.univ.erase last := Finset.filter_subset _ _
    have hsplit2 : ∑ k ∈ Finset.univ.erase last, (F.bin.bundle k).card =
        (∑ k ∈ S1, (F.bin.bundle k).card) +
        (∑ k ∈ (Finset.univ.erase last) \ S1, (F.bin.bundle k).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS1_sub]
    have h1 : ∑ k ∈ S1, (F.bin.bundle k).card = S1.card := by
      rw [Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.1 hk).2, Finset.sum_const,
        smul_eq_mul, mul_one]
    have h2 : 2 * (n - 1 - S1.card) ≤
      ∑ k ∈ (Finset.univ.erase last) \ S1, (F.bin.bundle k).card := by
      calc
        2 * (n - 1 - S1.card)
            = ((Finset.univ.erase last) \ S1).card * 2 := by
              rw [Finset.card_sdiff_of_subset hS1_sub, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, mul_comm]
        _ = ∑ _k ∈ (Finset.univ.erase last) \ S1, 2 := by simp
        _ ≤ ∑ k ∈ (Finset.univ.erase last) \ S1, (F.bin.bundle k).card := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            obtain ⟨hke, hnotS1⟩ := Finset.mem_sdiff.1 hk
            have hge := hge1 k (Finset.ne_of_mem_erase hke)
            have hne1 : (F.bin.bundle k).card ≠ 1 := fun h1 ↦
              hnotS1 (Finset.mem_filter.2 ⟨hke, h1⟩)
            omega
    have hS1_le : S1.card ≤ n - 1 := by
      calc S1.card ≤ (Finset.univ.erase last).card := Finset.card_le_card hS1_sub
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    omega
  rw [F.sum_card_bins_eq_sum_card_opt] at htot_lower
  have hS1_le : S1.card ≤ n - 1 := by
    calc S1.card ≤ (Finset.univ.erase last).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  omega


end Papers.arxiv_2510_10698
