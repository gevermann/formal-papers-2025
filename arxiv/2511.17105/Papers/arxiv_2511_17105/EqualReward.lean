module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Agnetis, Roel Leus, Emmeline
   Perneel, Ilaria Salvadori, "The Unreliable Job Selection and Sequencing Problem",
   arXiv:2511.17105, https://arxiv.org/abs/2511.17105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17105.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Identical Rewards, Equal Expected Rewards (Lemma 1), and Examples 1–2

This module formalizes the second half of Section 3.3 of `arXiv:2511.17105`:

* **Example 1 (`ex:1`, Table 1)**: a 3-job instance with identical unit rewards `r_j = 1` on
  which Algorithm 1 uniquely returns `{0, 1}` (profit `0.103`) while `{0, 2}` achieves the
  strictly higher optimal profit `0.113`.
* **Lemma 1 (`lem:eqer`)**: necessary cost-inclusion conditions for any nonempty optimal subset
  `S` when all jobs share the same expected reward `π_j r_j = k > 0`, proved both in the sharp
  general form and under strict cost minimizers, together with compiling counterexamples for the
  omitted `S ≠ ∅` (`lemma1_empty_counterexample`) and cost-tie (`lemma1_tie_counterexample`) edge
  cases.
* **Corollaries of Lemma 1 (line 318)**: under equal expected rewards `π_j r_j = k > 0`,
  Algorithm 1 is optimal whenever an optimal solution has cardinality `≤ 2` or `n ≤ 3`.
* **Example 2 (`ex:2`, Table 2)**: a 4-job instance with `π_j r_j = 80` on which Algorithm 1
  uniquely returns `{0, 1, 2}` (profit `80.6`) while `{0, 2, 3}` achieves the strictly higher
  optimal profit `82.8`.
-/

public section

namespace Papers.arxiv_2511_17105

open Finset Cslib.Algorithms.Lean.Submodular

/-! ## Lemma 1 (`lem:eqer`): Equal Expected Rewards `π_j r_j = k > 0` -/

section EqualExpectedReward

/-- Under equal expected rewards `π_j r_j = k`, replacing the last job `jLast = max S` of a
nonempty `S` with any job `j ∉ S` (while executing `j` last, then `Z`-reordering) yields
`z((S \ {jLast}) ∪ {j}) ≥ z(S) + (c_{jLast} - c_j)`. -/
theorem eq_expected_reward_replace_last_ge {n : ℕ} (inst : UJSSPInstance n)
    (hz : inst.IsZOrdered) {k : ℝ} (hk : ∀ j, inst.prob j * inst.reward j = k)
    {S : Finset (Fin n)} (hS : S.Nonempty) {j : Fin n} (hj : j ∉ S) :
    subsetNetProfit inst S + (inst.cost (S.max' hS) - inst.cost j) ≤
      subsetNetProfit inst (insert j (S.erase (S.max' hS))) := by
  let jLast := S.max' hS
  have hjLast : jLast ∈ S := S.max'_mem hS
  let S0 := S.erase jLast
  have hjLast_not : jLast ∉ S0 := Finset.notMem_erase jLast S
  have hj_not_S0 : j ∉ S0 := fun h => hj (Finset.mem_of_mem_erase h)
  have hS_eq : S = insert jLast S0 := (Finset.insert_erase hjLast).symm
  have hS0_lt : ∀ x ∈ S0, x < jLast := fun x hx =>
    lt_of_le_of_ne (S.le_max' x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
  -- Execute `S0` in canonical order followed by `j` at the end.
  let σ : List (Fin n) := subsetSeq S0 ++ [j]
  have hσ_nd : σ.Nodup := by
    rw [List.nodup_append]
    refine ⟨subsetSeq_nodup S0, List.nodup_singleton j, fun x hx y hy hxy => ?_⟩
    rw [List.mem_singleton.mp hy] at hxy
    exact hj_not_S0 (hxy ▸ mem_subsetSeq.mp hx)
  have hσ_fin : σ.toFinset = insert j S0 := by
    ext x
    simp [σ, mem_subsetSeq]
  have hrew_eq : seqReward inst σ = subsetReward inst S := by
    rw [hS_eq, subsetReward_insert_gt inst hS0_lt]
    simp only [σ, seqReward_append, seqReward_singleton, map_prob_prod_subsetSeq,
      ← subsetReward_eq_seqReward, hk j, hk jLast]
  have hrew_le : subsetReward inst S ≤ subsetReward inst (insert j S0) := by
    rw [← hrew_eq, ← hσ_fin]
    exact seqReward_le_subsetReward inst hz hσ_nd
  have hcost_S : subsetCost inst S = inst.cost jLast + subsetCost inst S0 := by
    rw [hS_eq, subsetCost_insert inst hjLast_not]
  have hcost_S' : subsetCost inst (insert j S0) = inst.cost j + subsetCost inst S0 :=
    subsetCost_insert inst hj_not_S0
  rw [subsetNetProfit_eq, subsetNetProfit_eq, hcost_S, hcost_S']
  linarith

/-- **Core inequality of Lemma 1 (`lem:eqer`)**: if `π_j r_j = k` for all `j` and `S` is a
nonempty optimal subset with last element `jLast = max S`, then every job strictly cheaper than
`jLast` belongs to `S`. -/
theorem lemma1_mem_of_cost_lt_last {n : ℕ} (inst : UJSSPInstance n)
    (hz : inst.IsZOrdered) {k : ℝ} (hk : ∀ j, inst.prob j * inst.reward j = k)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hopt : IsOptimalSubset inst S)
    {j : Fin n} (hc : inst.cost j < inst.cost (S.max' hS)) :
    j ∈ S := by
  by_contra hj
  have hge := eq_expected_reward_replace_last_ge inst hz hk hS hj
  have hle := (isOptimalSubset_iff inst S).mp hopt (insert j (S.erase (S.max' hS)))
  linarith

/-- **Lemma 1 (`lem:eqer`), unique-minimizer form**: under `π_j r_j = k` and `S` nonempty optimal:
(1) the unique global minimum-cost job lies in `S`;
(2) for every `jᵢ ∈ S` strictly before `max S`, the unique minimum-cost job among `{j | jᵢ < j}`
lies in `S`. -/
theorem lemma1_equal_expected_reward {n : ℕ} (inst : UJSSPInstance n)
    (hz : inst.IsZOrdered) {k : ℝ} (hk : ∀ j, inst.prob j * inst.reward j = k)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hopt : IsOptimalSubset inst S) :
    (∀ jMin : Fin n, (∀ j, j ≠ jMin → inst.cost jMin < inst.cost j) → jMin ∈ S) ∧
    (∀ jᵢ ∈ S, jᵢ < S.max' hS →
      ∀ jMin : Fin n, jᵢ < jMin →
        (∀ j, jᵢ < j → j ≠ jMin → inst.cost jMin < inst.cost j) → jMin ∈ S) := by
  constructor
  · intro jMin hstrict
    by_cases heq : S.max' hS = jMin
    · exact heq ▸ S.max'_mem hS
    · exact lemma1_mem_of_cost_lt_last inst hz hk hS hopt (hstrict (S.max' hS) heq)
  · intro jᵢ _ hjᵢ_lt jMin hjMin_gt hstrict
    by_cases heq : S.max' hS = jMin
    · exact heq ▸ S.max'_mem hS
    · exact lemma1_mem_of_cost_lt_last inst hz hk hS hopt (hstrict (S.max' hS) hjᵢ_lt heq)

/-- **Lemma 1 (`lem:eqer`), tie-safe form**: even when costs may tie, any nonempty optimal `S`
contains at least one global minimum-cost job and, for each `jᵢ ∈ S` with `jᵢ < max S`, at least
one minimum-cost job in `{j | jᵢ < j}`. -/
theorem lemma1_exists_min_cost_mem {n : ℕ} (inst : UJSSPInstance n)
    (hz : inst.IsZOrdered) {k : ℝ} (hk : ∀ j, inst.prob j * inst.reward j = k)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hopt : IsOptimalSubset inst S) :
    (∃ jMin ∈ S, ∀ j, inst.cost jMin ≤ inst.cost j) ∧
    (∀ jᵢ ∈ S, jᵢ < S.max' hS →
      ∃ jMin ∈ S, jᵢ < jMin ∧ ∀ j, jᵢ < j → inst.cost jMin ≤ inst.cost j) := by
  constructor
  · obtain ⟨jMin, _, hjMin⟩ :=
      Finset.exists_min_image Finset.univ inst.cost ⟨S.max' hS, Finset.mem_univ _⟩
    by_cases hmem : jMin ∈ S
    · exact ⟨jMin, hmem, fun j => hjMin j (Finset.mem_univ j)⟩
    · have hle : inst.cost (S.max' hS) ≤ inst.cost jMin := by
        by_contra hlt
        exact hmem (lemma1_mem_of_cost_lt_last inst hz hk hS hopt (lt_of_not_ge hlt))
      exact ⟨S.max' hS, S.max'_mem hS, fun j => hle.trans (hjMin j (Finset.mem_univ j))⟩
  · intro jᵢ _ hjᵢ_lt
    let U := Finset.univ.filter (jᵢ < ·)
    have hUne : U.Nonempty := ⟨S.max' hS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjᵢ_lt⟩⟩
    obtain ⟨jMin, hjMinU, hjMin⟩ := Finset.exists_min_image U inst.cost hUne
    have hjMin_gt : jᵢ < jMin := (Finset.mem_filter.mp hjMinU).2
    by_cases hmem : jMin ∈ S
    · exact ⟨jMin, hmem, hjMin_gt, fun j hj =>
        hjMin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩
    · have hle : inst.cost (S.max' hS) ≤ inst.cost jMin := by
        by_contra hlt
        exact hmem (lemma1_mem_of_cost_lt_last inst hz hk hS hopt (lt_of_not_ge hlt))
      exact ⟨S.max' hS, S.max'_mem hS, hjᵢ_lt, fun j hj =>
        hle.trans (hjMin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))⟩

/-- **Counterexample to Lemma 1 when `S = ∅` is allowed** (1-job instance with `π₀ r₀ = 1 > 0`
and `c₀ = 2 > 1`): `S = ∅` is the unique optimal solution, yet excludes the minimum-cost job `0`. -/
theorem lemma1_empty_counterexample :
    ∃ (inst : UJSSPInstance 1),
      inst.IsZOrdered ∧
      (∀ j, inst.prob j * inst.reward j = 1) ∧
      IsOptimalSubset inst ∅ ∧
      (0 : Fin 1) ∉ (∅ : Finset (Fin 1)) ∧
      (∀ j : Fin 1, j ≠ 0 → inst.cost 0 < inst.cost j) := by
  let inst : UJSSPInstance 1 :=
    { prob := fun _ => 1 / 2
      reward := fun _ => 2
      cost := fun _ => 2
      prob_nonneg := fun _ => by norm_num
      prob_le_one := fun _ => by norm_num
      reward_nonneg := fun _ => by norm_num
      cost_nonneg := fun _ => by norm_num }
  refine ⟨inst, ?_, fun _ => by norm_num [inst], ?_, Finset.notMem_empty 0,
    fun j hj => absurd (Fin.eq_zero j) hj⟩
  · rw [UJSSPInstance.isZOrdered_iff]
    intro i j _
    simp [inst]
  · rw [isOptimalSubset_iff]
    intro T
    by_cases h0 : (0 : Fin 1) ∈ T
    · have hT : T = {0} := by ext x; simp [Fin.eq_zero x, h0]
      rw [hT, subsetNetProfit_singleton, subsetNetProfit_empty]
      norm_num [inst]
    · have hT : T = ∅ := by ext x; simp [Fin.eq_zero x, h0]
      rw [hT]

/-- **Counterexample to Lemma 1 under cost ties** (2-job instance with `π_j r_j = 8`,
`c₀ = c₁ = 7`): `{0}` is optimal (`z({0}) = 1 = z({1}) > z({0, 1}) = 0.4`), yet excludes the
tied minimum-cost job `1`. -/
theorem lemma1_tie_counterexample :
    ∃ (inst : UJSSPInstance 2),
      inst.IsZOrdered ∧
      (∀ j, inst.prob j * inst.reward j = 8) ∧
      inst.cost 0 = inst.cost 1 ∧
      IsOptimalSubset inst {0} ∧
      (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by
  let inst : UJSSPInstance 2 :=
    { prob := fun j => if j = 0 then 4 / 5 else 1 / 2
      reward := fun j => if j = 0 then 10 else 16
      cost := fun _ => 7
      prob_nonneg := fun j => by fin_cases j <;> norm_num
      prob_le_one := fun j => by fin_cases j <;> norm_num
      reward_nonneg := fun j => by fin_cases j <;> norm_num
      cost_nonneg := fun j => by fin_cases j <;> norm_num }
  refine ⟨inst, ?_, fun j => by fin_cases j <;> norm_num [inst], by norm_num [inst], ?_,
    by decide⟩
  · rw [UJSSPInstance.isZOrdered_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [inst]; norm_num
  · rw [isOptimalSubset_iff]
    intro T
    have h01 : subsetNetProfit inst {0, 1} = 2 / 5 := by
      rw [subsetNetProfit_eq,
        subsetReward_insert_lt inst (j := 0) (S := {1}) (by simp),
        subsetReward_singleton, subsetCost_insert inst (by decide), subsetCost_singleton]
      norm_num [inst]
    have h0 : subsetNetProfit inst {0} = 1 := by
      rw [subsetNetProfit_singleton]; norm_num [inst]
    have h1 : subsetNetProfit inst {1} = 1 := by
      rw [subsetNetProfit_singleton]; norm_num [inst]
    by_cases hm0 : (0 : Fin 2) ∈ T <;> by_cases hm1 : (1 : Fin 2) ∈ T
    · have hT : T = {0, 1} := by ext x; fin_cases x <;> simp [hm0, hm1]
      rw [hT, h01, h0]; norm_num
    · have hT : T = {0} := by ext x; fin_cases x <;> simp [hm0, hm1]
      rw [hT]
    · have hT : T = {1} := by ext x; fin_cases x <;> simp [hm0, hm1]
      rw [hT, h1, h0]
    · have hT : T = ∅ := by ext x; fin_cases x <;> simp [hm0, hm1]
      rw [hT, subsetNetProfit_empty, h0]; norm_num

/-- **Corollary of Lemma 1 (line 318)**: under equal expected rewards `π_j r_j = k`, if there
exists an optimal subset `S*` with `|S*| ≤ 2`, then every output of Algorithm 1 (`alg:ga`) is
globally optimal. -/
theorem greedy_optimal_of_eq_expected_reward_card_le_two {n : ℕ} (inst : UJSSPInstance n)
    (hz : inst.IsZOrdered) {k : ℝ} (hk : ∀ j, inst.prob j * inst.reward j = k)
    {Sopt : Finset (Fin n)} (hopt : IsOptimalSubset inst Sopt) (hcard : Sopt.card ≤ 2)
    {S : Finset (Fin n)} (hgreedy : IsGreedyOutput (subsetNetProfit inst) S) :
    IsOptimalSubset inst S := by
  obtain ⟨hreach, hterm⟩ := isGreedyOutput_iff.mp hgreedy
  have hterm' := isGreedyTerminal_iff.mp hterm
  have hopt' := (isOptimalSubset_iff inst Sopt).mp hopt
  -- It suffices to prove `z(Sopt) ≤ z(S)`.
  rw [isOptimalSubset_iff]
  suffices hle : subsetNetProfit inst Sopt ≤ subsetNetProfit inst S from
    fun T => (hopt' T).trans hle
  -- Extract the first greedy step if `S ≠ ∅`, plus monotonicity along the greedy trace.
  have hzero_le : 0 ≤ subsetNetProfit inst S := by
    have haux : ∀ U, IsGreedyReachable (subsetNetProfit inst) U → 0 ≤ subsetNetProfit inst U := by
      intro U hU
      induction hU with
      | empty => simp
      | @step A a _ hstep ih => exact ih.trans (isGreedyStep_iff.mp hstep).2.1.le
    exact haux S hreach
  by_cases hS0 : S = ∅
  · subst hS0
    have hsub := subsetNetProfit_isSubmodular inst hz
    have hle_sum : subsetNetProfit inst Sopt ≤ ∑ j ∈ Sopt, subsetNetProfit inst {j} := by
      have hdm := hsub.sub_le_sum_marginalGain_sdiff ∅ Sopt
      have hins : ∀ x : Fin n, insert x (∅ : Finset (Fin n)) = {x} := fun _ => by ext; simp
      simp only [Finset.empty_union, subsetNetProfit_empty, sub_zero, Finset.sdiff_empty,
        marginalGain, hins] at hdm
      exact hdm
    have hnonpos : ∑ j ∈ Sopt, subsetNetProfit inst {j} ≤ 0 :=
      Finset.sum_nonpos fun j _ => by
        have := hterm' j (Finset.notMem_empty j)
        simpa only [show insert j (∅ : Finset (Fin n)) = {j} from rfl, subsetNetProfit_empty]
          using this
    rw [subsetNetProfit_empty]
    linarith
  · have hfirst : ∃ j₁ : Fin n,
        (∀ j, subsetNetProfit inst {j} ≤ subsetNetProfit inst {j₁}) ∧
        (∀ j, j ≠ j₁ → subsetNetProfit inst {j₁, j} ≤ subsetNetProfit inst S) ∧
        subsetNetProfit inst {j₁} ≤ subsetNetProfit inst S := by
      have haux : ∀ U : Finset (Fin n), IsGreedyReachable (subsetNetProfit inst) U → U.Nonempty →
          ∃ j₁ : Fin n,
            (∀ j, subsetNetProfit inst {j} ≤ subsetNetProfit inst {j₁}) ∧
            subsetNetProfit inst {j₁} ≤ subsetNetProfit inst U ∧
            (U = {j₁} ∨ ∀ j, j ≠ j₁ → subsetNetProfit inst {j₁, j} ≤ subsetNetProfit inst U) := by
        intro U hU
        induction hU with
        | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
        | @step A a hA hstep ih =>
          intro _
          obtain ⟨haA, halt, hamax⟩ := isGreedyStep_iff.mp hstep
          by_cases hAne : A.Nonempty
          · obtain ⟨j₁, hj₁max, hj₁le, hdisj⟩ := ih hAne
            refine ⟨j₁, hj₁max, hj₁le.trans halt.le, Or.inr ?_⟩
            rcases hdisj with rfl | h2
            · intro j hj
              have h := hamax j (by simpa [Finset.mem_singleton] using hj)
              rwa [Finset.pair_comm] at h
            · intro j hj
              exact (h2 j hj).trans halt.le
          · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
            subst hA0
            refine ⟨a, fun j => ?_, le_rfl, Or.inl rfl⟩
            have h := hamax j (Finset.notMem_empty j)
            simpa only [show insert j (∅ : Finset (Fin n)) = {j} from rfl,
              show insert a (∅ : Finset (Fin n)) = {a} from rfl] using h
      obtain ⟨j₁, hj₁max, hj₁le, hdisj⟩ := haux S hreach (Finset.nonempty_iff_ne_empty.mpr hS0)
      refine ⟨j₁, hj₁max, ?_, hj₁le⟩
      rcases hdisj with rfl | h2
      · intro j hj
        have h := hterm' j (by simpa [Finset.mem_singleton] using hj)
        rwa [Finset.pair_comm] at h
      · exact h2
    obtain ⟨j₁, hj₁max, h2le, h1le⟩ := hfirst
    have hcmin : ∀ j, inst.cost j₁ ≤ inst.cost j := fun j => by
      have h := hj₁max j
      rw [subsetNetProfit_singleton, subsetNetProfit_singleton, hk j, hk j₁] at h
      linarith
    have hcard_cases : Sopt.card = 0 ∨ Sopt.card = 1 ∨ Sopt.card = 2 := by omega
    rcases hcard_cases with hc0 | hc1 | hc2
    · rw [Finset.card_eq_zero.mp hc0, subsetNetProfit_empty]
      exact hzero_le
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
      exact (hj₁max a).trans h1le
    · have hSopt_ne : Sopt.Nonempty := Finset.card_pos.mp (by omega)
      by_cases hj₁_mem : j₁ ∈ Sopt
      · obtain ⟨b, hb_ne, hSeq⟩ : ∃ b, b ≠ j₁ ∧ Sopt = {j₁, b} := by
          have h1 : (Sopt.erase j₁).card = 1 := by rw [Finset.card_erase_of_mem hj₁_mem]; omega
          obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
          have hbj₁ : b ≠ j₁ := fun heq => by
            have : j₁ ∈ Sopt.erase j₁ := by rw [hb, heq]; exact Finset.mem_singleton_self j₁
            exact Finset.notMem_erase j₁ Sopt this
          refine ⟨b, hbj₁, ?_⟩
          rw [← Finset.insert_erase hj₁_mem, hb]
        rw [hSeq]
        exact h2le b hb_ne
      · -- Replace `max Sopt` by `j₁`; the resulting size-2 set `{a, j₁}` beats `Sopt`.
        have hge := eq_expected_reward_replace_last_ge inst hz hk hSopt_ne hj₁_mem
        have hcost_diff : 0 ≤ inst.cost (Sopt.max' hSopt_ne) - inst.cost j₁ :=
          sub_nonneg.mpr (hcmin _)
        have h1 : (Sopt.erase (Sopt.max' hSopt_ne)).card = 1 := by
          rw [Finset.card_erase_of_mem (Sopt.max'_mem hSopt_ne)]; omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        have haj₁ : a ≠ j₁ := fun heq => by
          have : j₁ ∈ Sopt.erase (Sopt.max' hSopt_ne) := by
            rw [ha, heq]; exact Finset.mem_singleton_self j₁
          exact hj₁_mem (Finset.mem_of_mem_erase this)
        rw [ha] at hge
        have hpair : insert j₁ ({a} : Finset (Fin n)) = {j₁, a} := rfl
        rw [hpair] at hge
        linarith [h2le a haj₁]

/-- **Corollary of Lemma 1 (line 318)**: under equal expected rewards `π_j r_j = k`, if `n ≤ 3`,
then every output of Algorithm 1 (`alg:ga`) is globally optimal. -/
theorem greedy_optimal_of_eq_expected_reward_n_le_three {n : ℕ} (inst : UJSSPInstance n)
    (hz : inst.IsZOrdered) {k : ℝ} (hk : ∀ j, inst.prob j * inst.reward j = k) (hn : n ≤ 3)
    {S : Finset (Fin n)} (hgreedy : IsGreedyOutput (subsetNetProfit inst) S) :
    IsOptimalSubset inst S := by
  -- Pick a globally optimal subset `Sopt`.
  obtain ⟨Sopt, _, hSopt_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)).powerset (subsetNetProfit inst)
      ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hopt : IsOptimalSubset inst Sopt := by
    rw [isOptimalSubset_iff]
    exact fun T => hSopt_max T (Finset.mem_powerset.mpr (Finset.subset_univ T))
  have hSopt_card : Sopt.card ≤ 3 :=
    (Sopt.card_le_univ.trans_eq (Fintype.card_fin n)).trans hn
  by_cases hle2 : Sopt.card ≤ 2
  · exact greedy_optimal_of_eq_expected_reward_card_le_two inst hz hk hopt hle2 hgreedy
  · -- `|Sopt| = 3 = n`, so `Sopt = univ`. If `S ≠ univ`, submodularity guarantees a strict
    -- improving step from `S`, contradicting `IsGreedyTerminal`.
    have hcard3 : Sopt.card = 3 := by omega
    have hn3 : n = 3 := by
      have := Sopt.card_le_univ.trans_eq (Fintype.card_fin n)
      omega
    have hSopt_univ : Sopt = Finset.univ :=
      Finset.eq_univ_of_card Sopt (by rw [Fintype.card_fin, hcard3, hn3])
    obtain ⟨_, hterm⟩ := isGreedyOutput_iff.mp hgreedy
    have hterm' := isGreedyTerminal_iff.mp hterm
    have hsub := subsetNetProfit_isSubmodular inst hz
    have hdm := hsub.sub_le_sum_marginalGain_sdiff S Finset.univ
    rw [Finset.union_eq_right.mpr (Finset.subset_univ S)] at hdm
    have hnonpos : ∑ x ∈ Finset.univ \ S, marginalGain (subsetNetProfit inst) S x ≤ 0 :=
      Finset.sum_nonpos fun x hx => by
        rw [marginalGain]
        linarith [hterm' x (Finset.mem_sdiff.mp hx).2]
    rw [isOptimalSubset_iff]
    intro T
    have hTle : subsetNetProfit inst T ≤ subsetNetProfit inst Finset.univ :=
      hSopt_univ ▸ (isOptimalSubset_iff inst Sopt).mp hopt T
    linarith

end EqualExpectedReward

/-! ## Example 1 (`ex:1`, Table 1): Unit Rewards Where Greedy Is Suboptimal -/

section Examples

/-- The 3-job unit-reward instance of Example 1 (`ex:1`, Table 1):
`π = (0.9, 0.87, 0.67)`, `c = (0.81, 0.77, 0.58)`, `r = (1, 1, 1)`. -/
noncomputable def example1Inst : UJSSPInstance 3 where
  prob
    | 0 => 9 / 10
    | 1 => 87 / 100
    | 2 => 67 / 100
  reward _ := 1
  cost
    | 0 => 81 / 100
    | 1 => 77 / 100
    | 2 => 58 / 100
  prob_nonneg j := by fin_cases j <;> norm_num
  prob_le_one j := by fin_cases j <;> norm_num
  reward_nonneg j := by fin_cases j <;> norm_num
  cost_nonneg j := by fin_cases j <;> norm_num

theorem example1Inst_isZOrdered : example1Inst.IsZOrdered := by
  rw [UJSSPInstance.isZOrdered_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [example1Inst] <;> norm_num

theorem example1Inst_unit_rewards : ∀ j, example1Inst.reward j = 1 := fun j => by
  fin_cases j <;> rfl

private theorem example1_val_0 : subsetNetProfit example1Inst {0} = 9 / 100 := by
  rw [subsetNetProfit_singleton]; norm_num [example1Inst]

private theorem example1_val_1 : subsetNetProfit example1Inst {1} = 1 / 10 := by
  rw [subsetNetProfit_singleton]; norm_num [example1Inst]

private theorem example1_val_2 : subsetNetProfit example1Inst {2} = 9 / 100 := by
  rw [subsetNetProfit_singleton]; norm_num [example1Inst]

private theorem example1_val_01 : subsetNetProfit example1Inst {0, 1} = 103 / 1000 := by
  rw [subsetNetProfit_eq, subsetReward_insert_lt example1Inst (j := 0) (S := {1}) (by simp),
    subsetReward_singleton, subsetCost_insert example1Inst (by decide), subsetCost_singleton]
  norm_num [example1Inst]

private theorem example1_val_12 : subsetNetProfit example1Inst {1, 2} = 1029 / 10000 := by
  rw [subsetNetProfit_eq, subsetReward_insert_lt example1Inst (j := 1) (S := {2}) (by simp),
    subsetReward_singleton, subsetCost_insert example1Inst (by decide), subsetCost_singleton]
  norm_num [example1Inst]

private theorem example1_val_02 : subsetNetProfit example1Inst {0, 2} = 113 / 1000 := by
  rw [subsetNetProfit_eq, subsetReward_insert_lt example1Inst (j := 0) (S := {2}) (by simp),
    subsetReward_singleton, subsetCost_insert example1Inst (by decide), subsetCost_singleton]
  norm_num [example1Inst]

private theorem example1_val_012 : subsetNetProfit example1Inst {0, 1, 2} = 4761 / 100000 := by
  rw [subsetNetProfit_eq,
    subsetReward_insert_lt example1Inst (j := 0) (S := {1, 2}) (by decide),
    subsetReward_insert_lt example1Inst (j := 1) (S := {2}) (by decide),
    subsetReward_singleton,
    subsetCost_insert example1Inst (by decide),
    subsetCost_insert example1Inst (by decide), subsetCost_singleton]
  norm_num [example1Inst]

/-- **Example 1 (`ex:1`)**: every greedy run of Algorithm 1 on `example1Inst` uniquely outputs
`{0, 1}` (jobs 1 and 2, profit `0.103`), which is strictly suboptimal because `{0, 2}` (jobs 1
and 3) achieves profit `0.113` (globally optimal). -/
theorem example1_greedy_suboptimal {S : Finset (Fin 3)}
    (hgreedy : IsGreedyOutput (subsetNetProfit example1Inst) S) :
    S = {0, 1} ∧
    subsetNetProfit example1Inst S = 103 / 1000 ∧
    subsetNetProfit example1Inst {0, 2} = 113 / 1000 ∧
    subsetNetProfit example1Inst S < subsetNetProfit example1Inst {0, 2} ∧
    IsOptimalSubset example1Inst {0, 2} := by
  obtain ⟨hreach, hterm⟩ := isGreedyOutput_iff.mp hgreedy
  have hterm' := isGreedyTerminal_iff.mp hterm
  have hins3 : ∀ x : Fin 3, insert x (∅ : Finset (Fin 3)) = {x} := fun x => by ext; simp
  have hreach_cases : S = ∅ ∨ S = {1} ∨ S = {0, 1} := by
    have haux : ∀ U, IsGreedyReachable (subsetNetProfit example1Inst) U →
        U = ∅ ∨ U = {1} ∨ U = {0, 1} := by
      intro U hU
      induction hU with
      | empty => exact Or.inl rfl
      | @step A k _ hstep ih =>
        obtain ⟨hkA, hklt, hkmax⟩ := isGreedyStep_iff.mp hstep
        rcases ih with rfl | rfl | rfl
        · have hk1 : k = 1 := by
            fin_cases k
            · have h := hkmax 1 (by decide)
              change subsetNetProfit example1Inst (insert 1 ∅) ≤
                subsetNetProfit example1Inst (insert 0 ∅) at h
              rw [hins3 0, hins3 1, example1_val_0, example1_val_1] at h
              norm_num at h
            · rfl
            · have h := hkmax 1 (by decide)
              change subsetNetProfit example1Inst (insert 1 ∅) ≤
                subsetNetProfit example1Inst (insert 2 ∅) at h
              rw [hins3 2, hins3 1, example1_val_2, example1_val_1] at h
              norm_num at h
          exact Or.inr (Or.inl (by rw [hk1, hins3 1]))
        · have hk0 : k = 0 := by
            fin_cases k
            · rfl
            · exact absurd (Finset.mem_singleton_self (1 : Fin 3)) hkA
            · have h := hkmax 0 (by decide)
              have h21 : insert (2 : Fin 3) ({1} : Finset (Fin 3)) = {1, 2} := by decide
              have h01 : insert (0 : Fin 3) ({1} : Finset (Fin 3)) = {0, 1} := by decide
              change subsetNetProfit example1Inst (insert 0 {1}) ≤
                subsetNetProfit example1Inst (insert 2 {1}) at h
              rw [h21, h01, example1_val_12, example1_val_01] at h
              norm_num at h
          exact Or.inr (Or.inr (by rw [hk0]))
        · fin_cases k
          · exact absurd (by decide) hkA
          · exact absurd (by decide) hkA
          · have h201 : insert (2 : Fin 3) ({0, 1} : Finset (Fin 3)) = {0, 1, 2} := by decide
            change subsetNetProfit example1Inst {0, 1} <
              subsetNetProfit example1Inst (insert 2 {0, 1}) at hklt
            rw [h201, example1_val_012, example1_val_01] at hklt
            norm_num at hklt
    exact haux S hreach
  have hSeq : S = {0, 1} := by
    rcases hreach_cases with rfl | rfl | rfl
    · have h := hterm' 1 (by decide)
      rw [hins3 1, example1_val_1, subsetNetProfit_empty] at h
      norm_num at h
    · have h := hterm' 0 (by decide)
      have h01 : insert (0 : Fin 3) ({1} : Finset (Fin 3)) = {0, 1} := by decide
      rw [h01, example1_val_01, example1_val_1] at h
      norm_num at h
    · rfl
  refine ⟨hSeq, hSeq ▸ example1_val_01, example1_val_02,
    by rw [hSeq, example1_val_01, example1_val_02]; norm_num, ?_⟩
  rw [isOptimalSubset_iff]
  intro T
  by_cases h0 : (0 : Fin 3) ∈ T <;> by_cases h1 : (1 : Fin 3) ∈ T <;> by_cases h2 : (2 : Fin 3) ∈ T
  · have hT : T = {0, 1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    rw [hT, example1_val_012, example1_val_02]; norm_num
  · have hT : T = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    rw [hT, example1_val_01, example1_val_02]; norm_num
  · have hT : T = {0, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    rw [hT]
  · have hT : T = {0} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    rw [hT, example1_val_0, example1_val_02]; norm_num
  · have hT : T = {1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    rw [hT, example1_val_12, example1_val_02]; norm_num
  · have hT : T = {1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    rw [hT, example1_val_1, example1_val_02]; norm_num
  · have hT : T = {2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    rw [hT, example1_val_2, example1_val_02]; norm_num
  · have hT : T = ∅ := by ext x; fin_cases x <;> simp [h0, h1, h2]
    rw [hT, subsetNetProfit_empty, example1_val_02]; norm_num

/-! ## Example 2 (`ex:2`, Table 2): Equal Expected Rewards (`n = 4`) Where Greedy Is Suboptimal -/

/-- The 4-job equal-expected-reward instance of Example 2 (`ex:2`, Table 2):
`π = (0.8, 0.4, 0.2, 0.1)`, `c = (57, 24, 8, 9)`, `r = (100, 200, 400, 800)` (`π_j r_j = 80`). -/
noncomputable def example2Inst : UJSSPInstance 4 where
  prob
    | 0 => 4 / 5
    | 1 => 2 / 5
    | 2 => 1 / 5
    | 3 => 1 / 10
  reward
    | 0 => 100
    | 1 => 200
    | 2 => 400
    | 3 => 800
  cost
    | 0 => 57
    | 1 => 24
    | 2 => 8
    | 3 => 9
  prob_nonneg j := by fin_cases j <;> norm_num
  prob_le_one j := by fin_cases j <;> norm_num
  reward_nonneg j := by fin_cases j <;> norm_num
  cost_nonneg j := by fin_cases j <;> norm_num

theorem example2Inst_isZOrdered : example2Inst.IsZOrdered := by
  rw [UJSSPInstance.isZOrdered_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [example2Inst] <;> norm_num

theorem example2Inst_eq_expected_reward :
    ∀ j, example2Inst.prob j * example2Inst.reward j = 80 := fun j => by
  fin_cases j <;> norm_num [example2Inst]

private theorem example2_val_0 : subsetNetProfit example2Inst {0} = 23 := by
  rw [subsetNetProfit_singleton]; norm_num [example2Inst]

private theorem example2_val_1 : subsetNetProfit example2Inst {1} = 56 := by
  rw [subsetNetProfit_singleton]; norm_num [example2Inst]

private theorem example2_val_2 : subsetNetProfit example2Inst {2} = 72 := by
  rw [subsetNetProfit_singleton]; norm_num [example2Inst]

private theorem example2_val_3 : subsetNetProfit example2Inst {3} = 71 := by
  rw [subsetNetProfit_singleton]; norm_num [example2Inst]

private theorem example2_val_02 : subsetNetProfit example2Inst {0, 2} = 79 := by
  rw [subsetNetProfit_eq, subsetReward_insert_lt example2Inst (j := 0) (S := {2}) (by decide),
    subsetReward_singleton, subsetCost_insert example2Inst (by decide), subsetCost_singleton]
  norm_num [example2Inst]

private theorem example2_val_12 : subsetNetProfit example2Inst {1, 2} = 80 := by
  rw [subsetNetProfit_eq, subsetReward_insert_lt example2Inst (j := 1) (S := {2}) (by decide),
    subsetReward_singleton, subsetCost_insert example2Inst (by decide), subsetCost_singleton]
  norm_num [example2Inst]

private theorem example2_val_23 : subsetNetProfit example2Inst {2, 3} = 79 := by
  rw [subsetNetProfit_eq, subsetReward_insert_lt example2Inst (j := 2) (S := {3}) (by decide),
    subsetReward_singleton, subsetCost_insert example2Inst (by decide), subsetCost_singleton]
  norm_num [example2Inst]

private theorem example2_val_012 : subsetNetProfit example2Inst {0, 1, 2} = 403 / 5 := by
  rw [subsetNetProfit_eq,
    subsetReward_insert_lt example2Inst (j := 0) (S := {1, 2}) (by decide),
    subsetReward_insert_lt example2Inst (j := 1) (S := {2}) (by decide),
    subsetReward_singleton,
    subsetCost_insert example2Inst (by decide),
    subsetCost_insert example2Inst (by decide), subsetCost_singleton]
  norm_num [example2Inst]

private theorem example2_val_123 : subsetNetProfit example2Inst {1, 2, 3} = 387 / 5 := by
  rw [subsetNetProfit_eq,
    subsetReward_insert_lt example2Inst (j := 1) (S := {2, 3}) (by decide),
    subsetReward_insert_lt example2Inst (j := 2) (S := {3}) (by decide),
    subsetReward_singleton,
    subsetCost_insert example2Inst (by decide),
    subsetCost_insert example2Inst (by decide), subsetCost_singleton]
  norm_num [example2Inst]

private theorem example2_val_023 : subsetNetProfit example2Inst {0, 2, 3} = 414 / 5 := by
  rw [subsetNetProfit_eq,
    subsetReward_insert_lt example2Inst (j := 0) (S := {2, 3}) (by decide),
    subsetReward_insert_lt example2Inst (j := 2) (S := {3}) (by decide),
    subsetReward_singleton,
    subsetCost_insert example2Inst (by decide),
    subsetCost_insert example2Inst (by decide), subsetCost_singleton]
  norm_num [example2Inst]

private theorem example2_val_0123 : subsetNetProfit example2Inst {0, 1, 2, 3} = 1918 / 25 := by
  rw [subsetNetProfit_eq,
    subsetReward_insert_lt example2Inst (j := 0) (S := {1, 2, 3}) (by decide),
    subsetReward_insert_lt example2Inst (j := 1) (S := {2, 3}) (by decide),
    subsetReward_insert_lt example2Inst (j := 2) (S := {3}) (by decide),
    subsetReward_singleton,
    subsetCost_insert example2Inst (by decide),
    subsetCost_insert example2Inst (by decide),
    subsetCost_insert example2Inst (by decide), subsetCost_singleton]
  norm_num [example2Inst]

/-- **Example 2 (`ex:2`)**: every greedy run of Algorithm 1 on `example2Inst` uniquely outputs
`{0, 1, 2}` (jobs 1, 2, 3, profit `80.6 = 403 / 5`), which is strictly suboptimal because
`{0, 2, 3}` (jobs 1, 3, 4) achieves profit `82.8 = 414 / 5` (globally optimal). -/
theorem example2_greedy_suboptimal {S : Finset (Fin 4)}
    (hgreedy : IsGreedyOutput (subsetNetProfit example2Inst) S) :
    S = {0, 1, 2} ∧
    subsetNetProfit example2Inst S = 403 / 5 ∧
    subsetNetProfit example2Inst {0, 2, 3} = 414 / 5 ∧
    subsetNetProfit example2Inst S < subsetNetProfit example2Inst {0, 2, 3} ∧
    IsOptimalSubset example2Inst {0, 2, 3} := by
  obtain ⟨hreach, hterm⟩ := isGreedyOutput_iff.mp hgreedy
  have hterm' := isGreedyTerminal_iff.mp hterm
  have hins4 : ∀ x : Fin 4, insert x (∅ : Finset (Fin 4)) = {x} := fun x => by ext; simp
  have hreach_cases : S = ∅ ∨ S = {2} ∨ S = {1, 2} ∨ S = {0, 1, 2} := by
    have haux : ∀ U, IsGreedyReachable (subsetNetProfit example2Inst) U →
        U = ∅ ∨ U = {2} ∨ U = {1, 2} ∨ U = {0, 1, 2} := by
      intro U hU
      induction hU with
      | empty => exact Or.inl rfl
      | @step A k _ hstep ih =>
        obtain ⟨hkA, hklt, hkmax⟩ := isGreedyStep_iff.mp hstep
        rcases ih with rfl | rfl | rfl | rfl
        · have hk2 : k = 2 := by
            fin_cases k
            · have h := hkmax 2 (by decide)
              change subsetNetProfit example2Inst (insert 2 ∅) ≤
                subsetNetProfit example2Inst (insert 0 ∅) at h
              rw [hins4 0, hins4 2, example2_val_0, example2_val_2] at h
              norm_num at h
            · have h := hkmax 2 (by decide)
              change subsetNetProfit example2Inst (insert 2 ∅) ≤
                subsetNetProfit example2Inst (insert 1 ∅) at h
              rw [hins4 1, hins4 2, example2_val_1, example2_val_2] at h
              norm_num at h
            · rfl
            · have h := hkmax 2 (by decide)
              change subsetNetProfit example2Inst (insert 2 ∅) ≤
                subsetNetProfit example2Inst (insert 3 ∅) at h
              rw [hins4 3, hins4 2, example2_val_3, example2_val_2] at h
              norm_num at h
          exact Or.inr (Or.inl (by rw [hk2, hins4 2]))
        · have hk1 : k = 1 := by
            fin_cases k
            · have h := hkmax 1 (by decide)
              have h02 : insert (0 : Fin 4) ({2} : Finset (Fin 4)) = {0, 2} := by decide
              have h12 : insert (1 : Fin 4) ({2} : Finset (Fin 4)) = {1, 2} := by decide
              change subsetNetProfit example2Inst (insert 1 {2}) ≤
                subsetNetProfit example2Inst (insert 0 {2}) at h
              rw [h02, h12, example2_val_02, example2_val_12] at h
              norm_num at h
            · rfl
            · exact absurd (Finset.mem_singleton_self (2 : Fin 4)) hkA
            · have h := hkmax 1 (by decide)
              have h32 : insert (3 : Fin 4) ({2} : Finset (Fin 4)) = {2, 3} := by decide
              have h12 : insert (1 : Fin 4) ({2} : Finset (Fin 4)) = {1, 2} := by decide
              change subsetNetProfit example2Inst (insert 1 {2}) ≤
                subsetNetProfit example2Inst (insert 3 {2}) at h
              rw [h32, h12, example2_val_23, example2_val_12] at h
              norm_num at h
          exact Or.inr (Or.inr (Or.inl (by rw [hk1])))
        · have hk0 : k = 0 := by
            fin_cases k
            · rfl
            · exact absurd (by decide) hkA
            · exact absurd (by decide) hkA
            · have h := hkmax 0 (by decide)
              have h312 : insert (3 : Fin 4) ({1, 2} : Finset (Fin 4)) = {1, 2, 3} := by decide
              have h012 : insert (0 : Fin 4) ({1, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
              change subsetNetProfit example2Inst (insert 0 {1, 2}) ≤
                subsetNetProfit example2Inst (insert 3 {1, 2}) at h
              rw [h312, h012, example2_val_123, example2_val_012] at h
              norm_num at h
          exact Or.inr (Or.inr (Or.inr (by rw [hk0])))
        · fin_cases k
          · exact absurd (by decide) hkA
          · exact absurd (by decide) hkA
          · exact absurd (by decide) hkA
          · have h3012 : insert (3 : Fin 4) ({0, 1, 2} : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
            change subsetNetProfit example2Inst {0, 1, 2} <
              subsetNetProfit example2Inst (insert 3 {0, 1, 2}) at hklt
            rw [h3012, example2_val_0123, example2_val_012] at hklt
            norm_num at hklt
    exact haux S hreach
  have hSeq : S = {0, 1, 2} := by
    rcases hreach_cases with rfl | rfl | rfl | rfl
    · have h := hterm' 2 (by decide)
      rw [hins4 2, example2_val_2, subsetNetProfit_empty] at h
      norm_num at h
    · have h := hterm' 1 (by decide)
      have h12 : insert (1 : Fin 4) ({2} : Finset (Fin 4)) = {1, 2} := by decide
      rw [h12, example2_val_12, example2_val_2] at h
      norm_num at h
    · have h := hterm' 0 (by decide)
      have h012 : insert (0 : Fin 4) ({1, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
      rw [h012, example2_val_012, example2_val_12] at h
      norm_num at h
    · rfl
  refine ⟨hSeq, hSeq ▸ example2_val_012, example2_val_023,
    by rw [hSeq, example2_val_012, example2_val_023]; norm_num, ?_⟩
  rw [isOptimalSubset_iff]
  intro T
  by_cases h0 : (0 : Fin 4) ∈ T <;> by_cases h1 : (1 : Fin 4) ∈ T <;>
    by_cases h2 : (2 : Fin 4) ∈ T <;> by_cases h3 : (3 : Fin 4) ∈ T
  · have hT : T = {0, 1, 2, 3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hT, example2_val_0123, example2_val_023]; norm_num
  · have hT : T = {0, 1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hT, example2_val_012, example2_val_023]; norm_num
  · have hT : T = {0, 1, 3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hT, subsetNetProfit_eq,
      subsetReward_insert_lt example2Inst (j := 0) (S := {1, 3}) (by decide),
      subsetReward_insert_lt example2Inst (j := 1) (S := {3}) (by decide),
      subsetReward_singleton, subsetCost_insert example2Inst (by decide),
      subsetCost_insert example2Inst (by decide), subsetCost_singleton, example2_val_023]
    norm_num [example2Inst]
  · have hT : T = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hT, subsetNetProfit_eq,
      subsetReward_insert_lt example2Inst (j := 0) (S := {1}) (by decide),
      subsetReward_singleton, subsetCost_insert example2Inst (by decide), subsetCost_singleton,
      example2_val_023]
    norm_num [example2Inst]
  · have hT : T = {0, 2, 3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hT]
  · have hT : T = {0, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hT, example2_val_02, example2_val_023]; norm_num
  · have hT : T = {0, 3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hT, subsetNetProfit_eq,
      subsetReward_insert_lt example2Inst (j := 0) (S := {3}) (by decide),
      subsetReward_singleton, subsetCost_insert example2Inst (by decide), subsetCost_singleton,
      example2_val_023]
    norm_num [example2Inst]
  · have hT : T = {0} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hT, example2_val_0, example2_val_023]; norm_num
  · have hT : T = {1, 2, 3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hT, example2_val_123, example2_val_023]; norm_num
  · have hT : T = {1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hT, example2_val_12, example2_val_023]; norm_num
  · have hT : T = {1, 3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hT, subsetNetProfit_eq,
      subsetReward_insert_lt example2Inst (j := 1) (S := {3}) (by decide),
      subsetReward_singleton, subsetCost_insert example2Inst (by decide), subsetCost_singleton,
      example2_val_023]
    norm_num [example2Inst]
  · have hT : T = {1} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hT, example2_val_1, example2_val_023]; norm_num
  · have hT : T = {2, 3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hT, example2_val_23, example2_val_023]; norm_num
  · have hT : T = {2} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hT, example2_val_2, example2_val_023]; norm_num
  · have hT : T = {3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hT, example2_val_3, example2_val_023]; norm_num
  · have hT : T = ∅ := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hT, subsetNetProfit_empty, example2_val_023]; norm_num

end Examples

end Papers.arxiv_2511_17105
