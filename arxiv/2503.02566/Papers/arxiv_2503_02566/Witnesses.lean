module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Jaehn, Niklas Jost, "Approximation
   guarantees for Hub Covering Problems", arXiv:2503.02566, https://arxiv.org/abs/2503.02566.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_02566/README.md.
-/

public import Papers.arxiv_2503_02566.CapacitatedHardness
public import Papers.arxiv_2503_02566.SA2Hardness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Paper Examples and Joint Non-Vacuity Witnesses

Provides concrete, non-degenerate ground witnesses (`|B| ≥ 2`, `|H| ≥ 2`, `opt ≥ 2`, strict metrics,
non-constant weights on weighted problems) demonstrating joint non-vacuity of all 12 `MinOptProblem`
instances, both decision languages, and the real-valued `MetricHCPInstance` model, together with
verified formalizations of the concrete figure examples from Florian Jaehn and Niklas Jost,
*Approximation guarantees for Hub Covering Problems* (`arXiv:2503.02566`):

* **Figures 3–7 (`\label{figure7}`–`\label{ex4}`, `main.tex:445–659`)**: the four tour cases of
  Lemma 2's Variant 2 → Variant 1 metric construction (`α = 1/2`, `φ = 11/4`).
* **Figures 12–13 (`\label{figure77}`, `main.tex:816–905`)**: the 3-branch,
  3-hub cyclic SA/MA 3 instance mapped into SA 2 / MA 2 via `sama3ToHCP2`.
* **Figures 14–15 (`\label{xxx}`, `main.tex:935–993`)**: the 4-branch,
  3-hub path SA/MA 3 instance mapped into Set Cover via `sama3ToSetCover`, with exact evaluation
  of `greedySAMA3`.
* **Joint non-vacuity (`witness_all_minOptProblems`)**: simultaneous non-degenerate witnesses for
  all 12 `MinOptProblem`s (`minSAMA3`, `minUnweightedSAMA3`, `minCapSAMA3`, `minMA2`, `minCapMA2`,
  `minSA2`, `minCapSA2`, `minMA1`, `minUnweightedMA1`, `minCapMA1`, `minSA1`, `minCapSA1`).

## Main definitions

* `Papers.arxiv_2503_02566.fig12SAMA3`, `Papers.arxiv_2503_02566.fig12WeightedSAMA3`:
  Figure 12 cyclic 3-branch, 3-hub instances (unweighted and weighted).
* `Papers.arxiv_2503_02566.fig14SAMA3`: Figure 14 4-branch, 3-hub path instance.
* `Papers.arxiv_2503_02566.fig3HCP2`: Variant 2 instance exhibiting all four Figure 4–7 tours.

## Main results

* `Papers.arxiv_2503_02566.fig3_four_tours_verified`: verifies all four tours of Figures 4–7
  in both `HCP1Instance` and the real-valued `variant2MetricSpace`.
* `Papers.arxiv_2503_02566.fig12_opt_and_reduction`: verifies `opt = 2` on Figure 12 and
  preservation under `sama3ToHCP2` (Figure 13).
* `Papers.arxiv_2503_02566.fig14_setCover_and_greedy`: verifies `sama3ToSetCover` (Figure 15),
  `opt = 2`, and exact optimality of `greedySAMA3` on Figure 14.
* `Papers.arxiv_2503_02566.witness_all_minOptProblems`,
  `Papers.arxiv_2503_02566.witness_metricHCPInstance`: non-degenerate joint non-vacuity
  witnesses for all 12 optimization problems and the real-valued metric/ILP model.
-/

public section

namespace Papers.arxiv_2503_02566

open Cslib.Complexity

/-! ### Part 1: Figures 3–7 — Variant 2 → Variant 1 Four Tour Cases (`main.tex:445–659`) -/

/-- Variant 2 instance with 2 branches and 3 hubs exhibiting all four tour types from Figures 4–7
(`main.tex:445–659`):
- `(b0, h0, h1, b1)` has all three edges present (length `1 + 0.5·1 + 1 = 2.5 ≤ 2.75`, Figure 4),
- `(b0, h0, h0, b0)` uses a single hub `h0` (length `1 + 0 + 1 = 2 ≤ 2.75`, Figure 5),
- `(b0, h1, h0, b0)` misses branch-hub edge `(b0, h1)` (length `2 + 0.5·1 + 1 = 3.5 > 2.75`,
  Figure 6),
- `(b0, h0, h2, b1)` misses hub-hub edge `(h0, h2)` (length `1 + 0.5·2 + 1 = 3 > 2.75`,
  Figure 7). -/
@[expose] def fig3HCP2 : HCP2Instance where
  numBranches := 2
  hubCosts := [2, 3, 4]
  bhEdges := [(0, 0), (1, 1), (1, 2)]
  hhEdges := [(0, 1)]
  tasks := [(0, 1), (0, 0), (1, 1)]

/-- **Figures 4–7 (`\label{ex1}`–`\label{ex4}`, `main.tex:445–659`)**: all four tour cases match
the exact validity thresholds in `hcp2ToHCP1 fig3HCP2` (which is a strict metric with
`α = 1/2`, `φ = 11/4`). -/
theorem fig3_four_tours_verified :
    (hcp2ToHCP1 fig3HCP2).IsMetric ∧
    (hcp2ToHCP1 fig3HCP2).tourValidBool 0 0 1 1 = true ∧
    (hcp2ToHCP1 fig3HCP2).tourValidBool 0 0 0 0 = true ∧
    (hcp2ToHCP1 fig3HCP2).tourValidBool 0 1 0 0 = false ∧
    (hcp2ToHCP1 fig3HCP2).tourValidBool 0 0 2 1 = false := by
  refine ⟨hcp2ToHCP1_isMetric fig3HCP2, ?_, ?_, ?_, ?_⟩
  · rw [hcp2ToHCP1_tourValidBool_eq fig3HCP2 (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [hcp2ToHCP1_tourValidBool_eq fig3HCP2 (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [hcp2ToHCP1_tourValidBool_eq fig3HCP2 (by decide) (by decide) (by decide) (by decide)]
    decide
  · rw [hcp2ToHCP1_tourValidBool_eq fig3HCP2 (by decide) (by decide) (by decide) (by decide)]
    decide

/-! ### Part 2: Figures 12–13 — Cyclic 3-Branch, 3-Hub Instance (`main.tex:816–905`) -/

/-- Unweighted 3-branch, 3-hub cyclic SA/MA 3 instance from Figure 12 (`\label{figure77}`,
`main.tex:816–859`): each hub covers two consecutive branches around a 3-cycle. -/
@[expose] def fig12SAMA3 : SAMA3Instance where
  numBranches := 3
  hubCosts := [1, 1, 1]
  bhEdges := [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (0, 2)]

/-- Weighted variant of Figure 12 with distinct hub costs `[2, 3, 5]`. -/
@[expose] def fig12WeightedSAMA3 : SAMA3Instance where
  numBranches := 3
  hubCosts := [2, 3, 5]
  bhEdges := [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (0, 2)]

private theorem fig12_no_single_hub_cover (costs : List ℕ) (hlen : costs.length = 3)
    (C : Finset (Fin costs.length))
    (hC : SAMA3Instance.IsMA3Cover
      ⟨3, costs, [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (0, 2)]⟩ C) :
    2 ≤ C.card := by
  have : Nonempty (Fin costs.length) := ⟨⟨0, by omega⟩⟩
  by_contra hlt
  have hle : C.card ≤ 1 := by omega
  rcases Finset.card_le_one_iff_subset_singleton.1 hle with ⟨h, hsub⟩
  have h0 := hC ⟨0, by simp⟩
  have h1 := hC ⟨1, by simp⟩
  have h2 := hC ⟨2, by simp⟩
  obtain ⟨h0', hh0C, he0⟩ := h0
  obtain ⟨h1', hh1C, he1⟩ := h1
  obtain ⟨h2', hh2C, he2⟩ := h2
  have e0 : h0' = h := Finset.mem_singleton.1 (hsub hh0C)
  have e1 : h1' = h := Finset.mem_singleton.1 (hsub hh1C)
  have e2 : h2' = h := Finset.mem_singleton.1 (hsub hh2C)
  rw [e0] at he0
  rw [e1] at he1
  rw [e2] at he2
  have hlt3 : h.1 < 3 := hlen ▸ h.isLt
  interval_cases h.1 <;> simp at he0 he1 he2

/-- **Figures 12–13 (`\label{figure77}`, `main.tex:816–905`)**:
`fig12SAMA3` is unweighted and feasible with `opt = 2` (attained by `{0, 1}`), and its
`sama3ToHCP2` image preserves `optMA2 = optSA2 = 2` and `capOptMA2 2 = capOptSA2 2 = 2`. -/
theorem fig12_opt_and_reduction :
    IsUnweighted fig12SAMA3.hubCosts ∧
    fig12SAMA3.Feasible ∧
    fig12SAMA3.optCost = 2 ∧
    (sama3ToHCP2 fig12SAMA3).optMA2 = 2 ∧
    (sama3ToHCP2 fig12SAMA3).optSA2 = 2 ∧
    (sama3ToHCP2 fig12SAMA3).capOptMA2 2 = 2 ∧
    (sama3ToHCP2 fig12SAMA3).capOptSA2 2 = 2 := by
  have hU : IsUnweighted fig12SAMA3.hubCosts := fun c hc => by
    simpa [fig12SAMA3] using hc
  let C01 : Finset (Fin fig12SAMA3.hubCosts.length) := {⟨0, by decide⟩, ⟨1, by decide⟩}
  have hC01_card : C01.card = 2 := by decide
  have hC01 : fig12SAMA3.IsMA3Cover C01 := by
    intro b
    fin_cases b
    · exact ⟨⟨0, by decide⟩, by simp [C01], by decide⟩
    · exact ⟨⟨0, by decide⟩, by simp [C01], by decide⟩
    · exact ⟨⟨1, by decide⟩, by simp [C01], by decide⟩
  have hF : fig12SAMA3.Feasible := ⟨C01, hC01⟩
  have hopt : fig12SAMA3.optCost = 2 := by
    refine le_antisymm ?_ ?_
    · have hle := SAMA3Instance.optCost_le hC01
      rw [hubSetCost_eq_card_of_unweighted hU C01, hC01_card] at hle
      exact hle
    · obtain ⟨C, hC, hcost⟩ := SAMA3Instance.exists_optCost hF
      rw [← hcost, hubSetCost_eq_card_of_unweighted hU C]
      exact fig12_no_single_hub_cover fig12SAMA3.hubCosts rfl C hC
  have hcap : fig12SAMA3.capOptCost 2 = 2 := by
    refine le_antisymm ?_ ?_
    · have hle := SAMA3Instance.capOptCost_le hC01 hC01_card.le
      rw [hubSetCost_eq_card_of_unweighted hU C01, hC01_card] at hle
      exact hle
    · obtain ⟨C, hC, _, hcost⟩ := SAMA3Instance.exists_capOptCost ⟨C01, hC01, hC01_card.le⟩
      rw [← hcost, hubSetCost_eq_card_of_unweighted hU C]
      exact fig12_no_single_hub_cover fig12SAMA3.hubCosts rfl C hC
  refine ⟨hU, hF, hopt, ?_, ?_, ?_, ?_⟩
  · rw [sama3ToHCP2_optMA2_eq, hopt]
  · rw [sama3ToHCP2_optSA2_eq, hopt]
  · rw [sama3ToHCP2_capOptMA2_eq, hcap]
  · rw [sama3ToHCP2_capOptSA2_eq, hcap]

/-- Exact optimum `5` on the weighted non-constant-cost Figure 12 instance (`costs = [2, 3, 5]`),
both uncapacitated and with hub budget `p = 2`. -/
theorem fig12Weighted_opt :
    fig12WeightedSAMA3.Feasible ∧
    fig12WeightedSAMA3.CapFeasible 2 ∧
    fig12WeightedSAMA3.optCost = 5 ∧
    fig12WeightedSAMA3.capOptCost 2 = 5 := by
  let C01 : Finset (Fin fig12WeightedSAMA3.hubCosts.length) := {⟨0, by decide⟩, ⟨1, by decide⟩}
  have hC01_card : C01.card = 2 := by decide
  have hC01 : fig12WeightedSAMA3.IsMA3Cover C01 := by
    intro b
    fin_cases b
    · exact ⟨⟨0, by decide⟩, by simp [C01], by decide⟩
    · exact ⟨⟨0, by decide⟩, by simp [C01], by decide⟩
    · exact ⟨⟨1, by decide⟩, by simp [C01], by decide⟩
  have hcost01 : hubSetCost fig12WeightedSAMA3.hubCosts C01 = 5 := by decide
  have hlb : ∀ C : Finset (Fin fig12WeightedSAMA3.hubCosts.length),
      fig12WeightedSAMA3.IsMA3Cover C → 5 ≤ hubSetCost fig12WeightedSAMA3.hubCosts C := by
    intro C hC
    have hcard := fig12_no_single_hub_cover fig12WeightedSAMA3.hubCosts rfl C hC
    let i0 : Fin fig12WeightedSAMA3.hubCosts.length := ⟨0, by decide⟩
    let i1 : Fin fig12WeightedSAMA3.hubCosts.length := ⟨1, by decide⟩
    let i2 : Fin fig12WeightedSAMA3.hubCosts.length := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset (Fin fig12WeightedSAMA3.hubCosts.length)) =
        {i0, i1, i2} := by decide
    have hsum_univ : ∀ f : Fin fig12WeightedSAMA3.hubCosts.length → ℕ,
        ∑ x ∈ (Finset.univ : Finset (Fin fig12WeightedSAMA3.hubCosts.length)), f x =
          f i0 + f i1 + f i2 := by
      intro f
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      omega
    have hsum : hubSetCost fig12WeightedSAMA3.hubCosts C =
        (if i0 ∈ C then 2 else 0) + (if i1 ∈ C then 3 else 0) + (if i2 ∈ C then 5 else 0) := by
      rw [hubSetCost_eq_sum_ite, hsum_univ]
      rfl
    have hcard_eq : C.card =
        (if i0 ∈ C then 1 else 0) + (if i1 ∈ C then 1 else 0) + (if i2 ∈ C then 1 else 0) := by
      have hsub : Finset.univ.filter (· ∈ C) = C := by ext x; simp
      calc C.card = (Finset.univ.filter (· ∈ C)).card := by rw [hsub]
        _ = ∑ x : Fin fig12WeightedSAMA3.hubCosts.length, if x ∈ C then 1 else 0 :=
              Finset.card_filter ..
        _ = (if i0 ∈ C then 1 else 0) + (if i1 ∈ C then 1 else 0) +
              (if i2 ∈ C then 1 else 0) := hsum_univ _
    rw [hsum]
    rw [hcard_eq] at hcard
    by_cases h0 : i0 ∈ C <;> by_cases h1 : i1 ∈ C <;> by_cases h2 : i2 ∈ C <;>
      simp [h0, h1, h2] at hcard ⊢
  have hF : fig12WeightedSAMA3.Feasible := ⟨C01, hC01⟩
  have hCap : fig12WeightedSAMA3.CapFeasible 2 := ⟨C01, hC01, hC01_card.le⟩
  have hopt : fig12WeightedSAMA3.optCost = 5 := by
    refine le_antisymm ((SAMA3Instance.optCost_le hC01).trans_eq hcost01) ?_
    obtain ⟨C, hC, hcost⟩ := SAMA3Instance.exists_optCost hF
    exact hcost ▸ hlb C hC
  have hcapOpt : fig12WeightedSAMA3.capOptCost 2 = 5 := by
    refine le_antisymm ((SAMA3Instance.capOptCost_le hC01 hC01_card.le).trans_eq hcost01) ?_
    obtain ⟨C, hC, _, hcost⟩ := SAMA3Instance.exists_capOptCost hCap
    exact hcost ▸ hlb C hC
  exact ⟨hF, hCap, hopt, hcapOpt⟩

/-! ### Part 3: Figures 14–15 — 4-Branch, 3-Hub Set Cover Equivalence (`main.tex:935–993`) -/

/-- Sample SA/MA 3 instance from Figure 14 (`\label{xxx}`, `main.tex:935–961`):
4 branches `B_1..B_4` (`0..3`) and 3 hubs `H_1 = {0, 1}`, `H_2 = {1, 2}`, `H_3 = {2, 3}`. -/
@[expose] def fig14SAMA3 : SAMA3Instance where
  numBranches := 4
  hubCosts := [1, 1, 1]
  bhEdges := [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2)]

/-- **Figures 14–15 (`\label{xxx}`, `main.tex:935–993`)**:
`sama3ToSetCover fig14SAMA3` has ground `[0, 1, 2, 3]` and sets `[[0, 1], [1, 2], [2, 3]]`,
optimum `2`, and `greedySAMA3 fig14SAMA3` computes a feasible optimal cover of cost `2`. -/
theorem fig14_setCover_and_greedy :
    sama3ToSetCover fig14SAMA3 = ⟨[0, 1, 2, 3], [[0, 1], [1, 2], [2, 3]]⟩ ∧
    fig14SAMA3.optCost = 2 ∧
    fig14SAMA3.isFeasibleList (greedySAMA3 fig14SAMA3) = true ∧
    hubListCost fig14SAMA3.hubCosts (greedySAMA3 fig14SAMA3) = 2 := by
  have hU : IsUnweighted fig14SAMA3.hubCosts := fun c hc => by
    simpa [fig14SAMA3] using hc
  let C02 : Finset (Fin fig14SAMA3.hubCosts.length) := {⟨0, by decide⟩, ⟨2, by decide⟩}
  have hC02_card : C02.card = 2 := by decide
  have hC02 : fig14SAMA3.IsMA3Cover C02 := by
    intro b
    fin_cases b
    · exact ⟨⟨0, by decide⟩, by simp [C02], by decide⟩
    · exact ⟨⟨0, by decide⟩, by simp [C02], by decide⟩
    · exact ⟨⟨2, by decide⟩, by simp [C02], by decide⟩
    · exact ⟨⟨2, by decide⟩, by simp [C02], by decide⟩
  have hopt : fig14SAMA3.optCost = 2 := by
    refine le_antisymm ?_ ?_
    · have hle := SAMA3Instance.optCost_le hC02
      rw [hubSetCost_eq_card_of_unweighted hU C02, hC02_card] at hle
      exact hle
    · obtain ⟨C, hC, hcost⟩ := SAMA3Instance.exists_optCost ⟨C02, hC02⟩
      rw [← hcost, hubSetCost_eq_card_of_unweighted hU C]
      obtain ⟨h0, hh0, he0⟩ := hC ⟨0, by decide⟩
      obtain ⟨h3, hh3, he3⟩ := hC ⟨3, by decide⟩
      have hne : h0 ≠ h3 := by
        intro e; subst e
        have hlt : h0.1 < 3 := h0.isLt
        interval_cases h0.1 <;> simp [fig14SAMA3] at he0 he3
      have hsub : ({h0, h3} : Finset _) ⊆ C := by
        intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hh0
        · exact (Finset.mem_singleton.1 hx) ▸ hh3
      exact (by rw [Finset.card_pair hne] : 2 = ({h0, h3} : Finset _).card).le.trans
        (Finset.card_le_card hsub)
  refine ⟨rfl, hopt, by decide, by decide⟩

/-! ### Part 4: Joint Non-Vacuity of All 12 `MinOptProblem`s and `MetricHCPInstance` -/

/-- **Joint non-vacuity of all 12 `MinOptProblem`s**: every optimization problem formalized in
this package admits a genuinely non-degenerate valid instance (`|B| ≥ 3`, `|H| ≥ 3`, `opt ≥ 2`,
strict metric for Variant 1, distinct non-constant hub costs `[2, 3, 5]` for all weighted
variants). -/
theorem witness_all_minOptProblems :
    let w3 := fig12WeightedSAMA3
    let u3 := fig12SAMA3
    let w2 := sama3ToHCP2 w3
    let w1 := hcp2ToHCP1 w2
    let u1 := hcp2ToHCP1 (sama3ToHCP2 u3)
    (minSAMA3.IsValid w3 ∧ minSAMA3.opt w3 = 5) ∧
    (minUnweightedSAMA3.IsValid u3 ∧ minUnweightedSAMA3.opt u3 = 2) ∧
    (minCapSAMA3.IsValid (w3, 2) ∧ minCapSAMA3.opt (w3, 2) = 5) ∧
    (minMA2.IsValid w2 ∧ minMA2.opt w2 = 5) ∧
    (minCapMA2.IsValid (w2, 2) ∧ minCapMA2.opt (w2, 2) = 5) ∧
    (minSA2.IsValid w2 ∧ minSA2.opt w2 = 5) ∧
    (minCapSA2.IsValid (w2, 2) ∧ minCapSA2.opt (w2, 2) = 5) ∧
    (minMA1.IsValid w1 ∧ w1.IsMetric ∧ minMA1.opt w1 = 5) ∧
    (minUnweightedMA1.IsValid u1 ∧ u1.IsMetric ∧ minUnweightedMA1.opt u1 = 2) ∧
    (minCapMA1.IsValid (w1, 2) ∧ minCapMA1.opt (w1, 2) = 5) ∧
    (minSA1.IsValid w1 ∧ minSA1.opt w1 = 5) ∧
    (minCapSA1.IsValid (w1, 2) ∧ minCapSA1.opt (w1, 2) = 5) := by
  obtain ⟨hFw3, hCapw3, hOptw3, hCapOptw3⟩ := fig12Weighted_opt
  obtain ⟨hUu3, hFu3, hOptu3, -, -, -, -⟩ := fig12_opt_and_reduction
  have hTw2 : (sama3ToHCP2 fig12WeightedSAMA3).TasksInRange := sama3ToHCP2_tasksInRange _
  have hEw2 : (sama3ToHCP2 fig12WeightedSAMA3).EveryBranchInTask := sama3ToHCP2_everyBranchInTask _
  have hTu2 : (sama3ToHCP2 fig12SAMA3).TasksInRange := sama3ToHCP2_tasksInRange _
  have hMA2w : (sama3ToHCP2 fig12WeightedSAMA3).MA2Feasible := by
    obtain ⟨C, hC⟩ := hFw3; exact ⟨C, (sama3ToHCP2_isMA2Cover_iff _ C).2 hC⟩
  have hCapMA2w : (sama3ToHCP2 fig12WeightedSAMA3).CapMA2Feasible 2 := by
    obtain ⟨C, hC, hc⟩ := hCapw3; exact ⟨C, (sama3ToHCP2_isMA2Cover_iff _ C).2 hC, hc⟩
  have hSA2w : (sama3ToHCP2 fig12WeightedSAMA3).SA2Feasible := by
    obtain ⟨C, hC⟩ := hFw3
    obtain ⟨a, ha⟩ := (sama3ToHCP2_isSA2Solution_iff _ C).2 hC
    exact ⟨C, a, ha⟩
  have hCapSA2w : (sama3ToHCP2 fig12WeightedSAMA3).CapSA2Feasible 2 := by
    obtain ⟨C, hC, hc⟩ := hCapw3
    obtain ⟨a, ha⟩ := (sama3ToHCP2_isSA2Solution_iff _ C).2 hC
    exact ⟨C, a, ha, hc⟩
  have hMA1w : (hcp2ToHCP1 (sama3ToHCP2 fig12WeightedSAMA3)).MA1Feasible := by
    obtain ⟨C, hC⟩ := hMA2w; exact ⟨C, (hcp2ToHCP1_isMA1Cover_iff hTw2 C).2 hC⟩
  have hCapMA1w : (hcp2ToHCP1 (sama3ToHCP2 fig12WeightedSAMA3)).CapMA1Feasible 2 := by
    obtain ⟨C, hC, hc⟩ := hCapMA2w; exact ⟨C, (hcp2ToHCP1_isMA1Cover_iff hTw2 C).2 hC, hc⟩
  have hSA1w : (hcp2ToHCP1 (sama3ToHCP2 fig12WeightedSAMA3)).SA1Feasible := by
    obtain ⟨C, a, ha⟩ := hSA2w; exact ⟨C, a, (hcp2ToHCP1_isSA1Solution_iff hTw2 hEw2 C a).2 ha⟩
  have hCapSA1w : (hcp2ToHCP1 (sama3ToHCP2 fig12WeightedSAMA3)).CapSA1Feasible 2 := by
    obtain ⟨C, a, ha, hc⟩ := hCapSA2w
    exact ⟨C, a, (hcp2ToHCP1_isSA1Solution_iff hTw2 hEw2 C a).2 ha, hc⟩
  have hMA1u : (hcp2ToHCP1 (sama3ToHCP2 fig12SAMA3)).MA1Feasible := by
    obtain ⟨C, hC⟩ := hFu3
    exact ⟨C, (hcp2ToHCP1_isMA1Cover_iff hTu2 C).2 ((sama3ToHCP2_isMA2Cover_iff _ C).2 hC)⟩
  have hOptMA2w : (sama3ToHCP2 fig12WeightedSAMA3).optMA2 = 5 := by
    rw [sama3ToHCP2_optMA2_eq, hOptw3]
  have hCapOptMA2w : (sama3ToHCP2 fig12WeightedSAMA3).capOptMA2 2 = 5 := by
    rw [sama3ToHCP2_capOptMA2_eq, hCapOptw3]
  have hOptSA2w : (sama3ToHCP2 fig12WeightedSAMA3).optSA2 = 5 := by
    rw [sama3ToHCP2_optSA2_eq, hOptw3]
  have hCapOptSA2w : (sama3ToHCP2 fig12WeightedSAMA3).capOptSA2 2 = 5 := by
    rw [sama3ToHCP2_capOptSA2_eq, hCapOptw3]
  have hOptMA1w : (hcp2ToHCP1 (sama3ToHCP2 fig12WeightedSAMA3)).optMA1 = 5 := by
    rw [hcp2ToHCP1_optMA1_eq hTw2, hOptMA2w]
  have hCapOptMA1w : (hcp2ToHCP1 (sama3ToHCP2 fig12WeightedSAMA3)).capOptMA1 2 = 5 := by
    rw [hcp2ToHCP1_capOptMA1_eq hTw2, hCapOptMA2w]
  have hOptSA1w : (hcp2ToHCP1 (sama3ToHCP2 fig12WeightedSAMA3)).optSA1 = 5 := by
    rw [hcp2ToHCP1_optSA1_eq hTw2 hEw2, hOptSA2w]
  have hCapOptSA1w : (hcp2ToHCP1 (sama3ToHCP2 fig12WeightedSAMA3)).capOptSA1 2 = 5 := by
    rw [hcp2ToHCP1_capOptSA1_eq hTw2 hEw2, hCapOptSA2w]
  have hOptMA1u : (hcp2ToHCP1 (sama3ToHCP2 fig12SAMA3)).optMA1 = 2 := by
    rw [hcp2ToHCP1_optMA1_eq hTu2, sama3ToHCP2_optMA2_eq, hOptu3]
  refine ⟨⟨hFw3, by simp [hOptw3]⟩,
    ⟨⟨hUu3, hFu3⟩, by simp [hOptu3]⟩,
    ⟨hCapw3, by simp [hCapOptw3]⟩,
    ⟨⟨hTw2, hMA2w⟩, by simp [hOptMA2w]⟩,
    ⟨⟨hTw2, hCapMA2w⟩, by simp [hCapOptMA2w]⟩,
    ⟨⟨hTw2, hEw2, hSA2w⟩, by simp [hOptSA2w]⟩,
    ⟨⟨hTw2, hEw2, hCapSA2w⟩, by simp [hCapOptSA2w]⟩,
    ⟨⟨hcp2ToHCP1_wellFormed hTw2, hMA1w⟩, hcp2ToHCP1_isMetric _, by simp [hOptMA1w]⟩,
    ⟨⟨hcp2ToHCP1_wellFormed hTu2, hUu3, hMA1u⟩, hcp2ToHCP1_isMetric _,
      by simp [hOptMA1u]⟩,
    ⟨⟨hcp2ToHCP1_wellFormed hTw2, hCapMA1w⟩, by simp [hCapOptMA1w]⟩,
    ⟨⟨hcp2ToHCP1_wellFormed hTw2, hEw2, hSA1w⟩, by simp [hOptSA1w]⟩,
    ⟨⟨hcp2ToHCP1_wellFormed hTw2, hEw2, hCapSA1w⟩, by simp [hCapOptSA1w]⟩⟩

/-- **Joint non-vacuity of the real-valued `MetricHCPInstance` and 0–1 ILP models**:
constructs a genuine `MetricSpace (Fin 3 ⊕ Fin 3)` via `variant2MetricSpace` with `α = 1/2`,
`φ = 11/4`, distinct real hub costs `[2, 3, 5]`, and verifies an explicit 0–1 ILP feasible
solution for both SA 1 and MA 1. -/
theorem witness_metricHCPInstance :
    ∃ (I : MetricHCPInstance (Fin 3) (Fin 3)),
      (∃ C a, I.SA1CombFeasible C a) ∧ (∃ C, I.MA1CombFeasible C) ∧
      (∃ Y X, I.SA1ILPFeasible Y X ∧ I.ilpObjective Y = 5) ∧
      (∃ Y X, I.MA1ILPFeasible Y X ∧ I.ilpObjective Y = 5) := by
  let bh : Fin 3 → Fin 3 → Bool := fun b h =>
    (b == 0 && h == 0) || (b == 1 && h == 0) || (b == 1 && h == 1) ||
    (b == 2 && h == 1) || (b == 2 && h == 2) || (b == 0 && h == 2)
  let hh : Fin 3 → Fin 3 → Bool := fun _ _ => true
  let I : MetricHCPInstance (Fin 3) (Fin 3) :=
    { metric := (variant2MetricSpace bh hh (fun _ _ => rfl)).toPseudoMetricSpace
      cost := ![2, 3, 5]
      cost_nonneg := fun h => by fin_cases h <;> norm_num
      tasks := {(0, 0), (1, 0), (2, 0)}
      alpha := 1 / 2
      alpha_nonneg := by norm_num
      alpha_le_one := by norm_num
      phi := 11 / 4
      phi_nonneg := by norm_num }
  let C : Finset (Fin 3) := {0, 1}
  let a : Fin 3 → Fin 3 := ![0, 0, 1]
  have hSA : I.SA1CombFeasible C a := by
    refine ⟨fun b => by fin_cases b <;> simp [C, a], fun p _ => ?_⟩
    have hbh : ∀ b : Fin 3, bh b (a b) = true := fun b => by fin_cases b <;> decide
    have htour := (variant2Dist_tour_iff bh hh p.1 p.2 (a p.1) (a p.2)).2
      ⟨hbh p.1, hbh p.2, Or.inr rfl⟩
    exact htour
  have hMA : I.MA1CombFeasible C := I.sa1_implies_ma1 hSA
  have hcost : I.openCost C = 5 := by
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    rw [I.openCost_pair h01]
    simp [I]
    norm_num
  obtain ⟨X_sa, hILP_sa⟩ := (I.sa1_ilp_iff_comb C).2 ⟨a, hSA⟩
  obtain ⟨X_ma, hILP_ma⟩ := (I.ma1_ilp_iff_comb C).2 hMA
  exact ⟨I, ⟨C, a, hSA⟩, ⟨C, hMA⟩,
    ⟨fun h => if h ∈ C then 1 else 0, X_sa, hILP_sa, by rw [I.ilpObjective_indicator, hcost]⟩,
    ⟨fun h => if h ∈ C then 1 else 0, X_ma, hILP_ma, by rw [I.ilpObjective_indicator, hcost]⟩⟩

end Papers.arxiv_2503_02566
