module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csongor Beke, Anqi Li, Julian Sahasrabudhe,
   "The multicolour size Ramsey number of a path", arXiv:2511.16656,
   https://arxiv.org/abs/2511.16656v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16656.BipartiteBlocks
public import Papers.arxiv_2511_16656.BallsBinsBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Vertex-Split Helper and Bipartite Subgraph Finding Lemma (`obs:H`, `lem:bipartite-finding`)

This module formalizes the deterministic vertex-split lemma and the bipartite subgraph finding
lemma (`lem:bipartite-finding`) from Sections 3 and 4 of `arXiv:2511.16656` (v2), building on the
bipartite block construction and Chernoff concentration bound in `BipartiteBlocks` and the unified
balls-and-bins lower bound in `BallsBinsBounds`, under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2511_16656.exists_crossGraph_card_ge_half`: deterministic partition `A ⊆ V'`
  of size `⌈|V'| / 2⌉` with `e(A, V \ A) ≥ e(G) / 2`.
* `Papers.arxiv_2511_16656.observation_H_expected_edges_W0` (`obs:H`): lower bound
  `e(A, B) * W_0(q, Δ) ≤ 𝔼[e(H)]` combining `observation_H_expected_edges` with
  `lemma_balls_unified`.
* `Papers.arxiv_2511_16656.lemma_bipartite_finding` (`lem:bipartite-finding`): extraction of a
  `P_k`-free subgraph `H ≤ G` of a bipartite graph `G` without isolated vertices with
  `e(H) ≥ (2 * e(G) / 3) * W_0(q, Δ)` for `q = ⌊10 |A| / k⌋`.
-/

namespace Papers.arxiv_2511_16656

public section

open Finset SimpleGraph

/-! ### 1. Deterministic Vertex-Split Helpers -/

section VertexSplit

private lemma card_powersetCard_filter_mem {V : Type*} [DecidableEq V]
    (S : Finset V) {u : V} (hu : u ∈ S) {m : ℕ} (hm : 1 ≤ m) :
    ((S.powersetCard m).filter fun A ↦ u ∈ A).card = (S.card - 1).choose (m - 1) := by
  have hcard : ((S.powersetCard m).filter fun A ↦ u ∈ A).card =
      ((S.erase u).powersetCard (m - 1)).card := by
    refine Finset.card_bij (fun A _ ↦ A.erase u) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1
      have huA : u ∈ A := (Finset.mem_filter.mp hA).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase u hA_sub,
        by rw [Finset.card_erase_of_mem huA, hA_card]⟩
    · intro A₁ hA₁ A₂ hA₂ hEq
      have hu₁ : u ∈ A₁ := (Finset.mem_filter.mp hA₁).2
      have hu₂ : u ∈ A₂ := (Finset.mem_filter.mp hA₂).2
      rw [← Finset.insert_erase hu₁, ← Finset.insert_erase hu₂, hEq]
    · intro B hB
      obtain ⟨hB_sub, hB_card⟩ := Finset.mem_powersetCard.mp hB
      have huB : u ∉ B := fun h ↦ Finset.notMem_erase u S (hB_sub h)
      refine ⟨insert u B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hu, hB_sub.trans (Finset.erase_subset u S)⟩,
          by rw [Finset.card_insert_of_notMem huB, hB_card]; omega⟩,
        Finset.mem_insert_self u B⟩, Finset.erase_insert huB⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_erase_of_mem hu]

private lemma choose_le_two_mul_pred {n m : ℕ} (hm : 1 ≤ m) (hle : n ≤ 2 * m) :
    n.choose m ≤ 2 * (n - 1).choose (m - 1) := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [Nat.choose_eq_zero_of_lt hm]
    exact Nat.zero_le _
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    by_cases hmn : m ≤ n
    · apply Nat.le_of_mul_le_mul_left _ hm
      have hid : m * n.choose m = n * (n - 1).choose (m - 1) := by
        have h := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
        have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
        have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
        rw [hn1, hm1] at h
        linarith
      rw [hid]
      calc
        n * (n - 1).choose (m - 1) ≤ (2 * m) * (n - 1).choose (m - 1) :=
          Nat.mul_le_mul_right _ hle
        _ = m * (2 * (n - 1).choose (m - 1)) := by ring
    · have : n.choose m = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hmn)
      omega

private lemma choose_le_four_mul_pred_pred {n : ℕ} (hn : 2 ≤ n) :
    let m := (n + 1) / 2
    n.choose m ≤ 4 * (n - 2).choose (m - 1) := by
  intro m
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hmn : m ≤ n - 1 := by dsimp [m]; omega
  have hnm : 1 ≤ n - m := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hm1 hnm)
  have hid1 : m * n.choose m = n * (n - 1).choose (m - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel hm1] at h
    linarith
  have hid2 : (n - m) * (n - 1).choose (m - 1) = (n - 1) * (n - 2).choose (m - 1) := by
    have h := Nat.choose_mul_succ_eq (n - 2) (m - 1)
    rw [show n - 2 + 1 = n - 1 by omega, show n - 1 - (m - 1) = n - m by omega] at h
    linarith
  have hquad : n * (n - 1) ≤ 4 * (m * (n - m)) := by
    have h2m : n ≤ 2 * m ∧ 2 * m ≤ n + 1 := by dsimp [m]; omega
    zify [show m ≤ n by omega, show 1 ≤ n by omega] at h2m ⊢
    nlinarith
  calc
    m * (n - m) * n.choose m = (n - m) * (m * n.choose m) := by ring
    _ = n * ((n - m) * (n - 1).choose (m - 1)) := by rw [hid1]; ring
    _ = n * (n - 1) * (n - 2).choose (m - 1) := by rw [hid2]; ring
    _ ≤ (4 * (m * (n - m))) * (n - 2).choose (m - 1) := Nat.mul_le_mul_right _ hquad
    _ = m * (n - m) * (4 * (n - 2).choose (m - 1)) := by ring

/-- Deterministic vertex-split helper: given a partition `V' ∪ U = univ` with `U` independent in
`G`, there exists `A ⊆ V'` of size `⌈|V'| / 2⌉` such that `crossGraph G A (univ \ A)` contains
at least half of the edges of `G`. -/
theorem exists_crossGraph_card_ge_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V' U : Finset V)
    (hdisj : Disjoint V' U) (huniv : V' ∪ U = Finset.univ) (hU : G.IsIndepSet (U : Set V)) :
    ∃ A ⊆ V', A.card = (V'.card + 1) / 2 ∧
      (#G.edgeFinset : ℝ) / 2 ≤ (#(crossGraph G A (Finset.univ \ A)).edgeFinset : ℝ) := by
  let m : ℕ := (V'.card + 1) / 2
  have hnat : ∃ A ⊆ V', A.card = m ∧
      #G.edgeFinset ≤ 2 * #(crossGraph G A (Finset.univ \ A)).edgeFinset := by
    by_cases hV'0 : V'.card = 0
    · have hV'empty : V' = ∅ := Finset.card_eq_zero.mp hV'0
      have hUuniv : U = Finset.univ := by simpa [hV'empty] using huniv
      have hGempty : G.edgeFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with | _ u v =>
        rw [mem_edgeFinset, mem_edgeSet] at he
        have huU : u ∈ (U : Set V) := by rw [hUuniv]; simp
        have hvU : v ∈ (U : Set V) := by rw [hUuniv]; simp
        exact hU huU hvU he.ne he
      refine ⟨∅, Finset.empty_subset V', by simp [m, hV'0], by simp [hGempty]⟩
    · by_cases hV'1 : V'.card = 1
      · have hcross_eq : crossGraph G V' (Finset.univ \ V') = G := by
          ext u v
          simp only [crossGraph_adj, Finset.mem_sdiff, Finset.mem_univ, true_and,
            and_iff_left_iff_imp]
          intro hadj
          have hu_mem : u ∈ V' ∨ u ∈ U := Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ u)
          have hv_mem : v ∈ V' ∨ v ∈ U := Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ v)
          rcases hu_mem with huV' | huU <;> rcases hv_mem with hvV' | hvU
          · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hV'1
            simp only [Finset.mem_singleton] at huV' hvV'
            exact absurd (huV'.trans hvV'.symm) hadj.ne
          · exact Or.inl ⟨huV', fun hvV' ↦ Finset.disjoint_left.mp hdisj hvV' hvU⟩
          · exact Or.inr ⟨hvV', fun huV' ↦ Finset.disjoint_left.mp hdisj huV' huU⟩
          · exact absurd hadj (hU huU hvU hadj.ne)
        have hedge : (crossGraph G V' (Finset.univ \ V')).edgeFinset = G.edgeFinset := by
          ext e
          induction e using Sym2.ind with | _ u v =>
          simp [mem_edgeFinset, mem_edgeSet, hcross_eq]
        refine ⟨V', Subset.rfl, by simp [m, hV'1], ?_⟩
        rw [hedge]
        omega
      · have hV'2 : 2 ≤ V'.card := by omega
        have hm1 : 1 ≤ m := by dsimp [m]; omega
        have hmle : m ≤ V'.card := by dsimp [m]; omega
        let P := V'.powersetCard m
        have hP_ne : P.Nonempty := by
          rw [← Finset.card_pos, Finset.card_powersetCard]
          exact Nat.choose_pos hmle
        have hsum_edge :
            ∀ e ∈ G.edgeFinset,
              V'.card.choose m ≤
                2 * (P.filter fun A ↦ e ∈ (crossGraph G A (Finset.univ \ A)).edgeFinset).card := by
          intro e he
          induction e using Sym2.ind with | _ u v =>
          rw [mem_edgeFinset, mem_edgeSet] at he
          have hmem_iff : ∀ A : Finset V,
              s(u, v) ∈ (crossGraph G A (Finset.univ \ A)).edgeFinset ↔
                (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A) := by
            intro A
            simp [mem_edgeFinset, mem_edgeSet, crossGraph_adj, he]
          have hswap : (P.filter fun A ↦ s(u, v) ∈ (crossGraph G A (Finset.univ \ A)).edgeFinset) =
              P.filter fun A ↦ (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A) := by
            ext A
            simp only [Finset.mem_filter, hmem_iff]
          rw [hswap]
          have hu_mem : u ∈ V' ∨ u ∈ U := Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ u)
          have hv_mem : v ∈ V' ∨ v ∈ U := Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ v)
          rcases hu_mem with huV' | huU <;> rcases hv_mem with hvV' | hvU
          · let P₁ := (V'.erase v).powersetCard m |>.filter fun A ↦ u ∈ A
            let P₂ := (V'.erase u).powersetCard m |>.filter fun A ↦ v ∈ A
            have hfilter_eq :
                (P.filter fun A ↦ (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A)) = P₁ ∪ P₂ := by
              ext A
              simp only [P, P₁, P₂, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
                Finset.subset_erase]
              tauto
            have hdisjP : Disjoint P₁ P₂ := by
              rw [Finset.disjoint_left]
              intro A hA₁ hA₂
              simp only [P₁, P₂, Finset.mem_filter, Finset.mem_powersetCard,
                Finset.subset_erase] at hA₁ hA₂
              exact hA₁.1.1.2 hA₂.2
            have hu_erase : u ∈ V'.erase v := Finset.mem_erase.mpr ⟨he.ne, huV'⟩
            have hv_erase : v ∈ V'.erase u := Finset.mem_erase.mpr ⟨he.ne.symm, hvV'⟩
            have hP₁ : P₁.card = (V'.card - 2).choose (m - 1) := by
              rw [card_powersetCard_filter_mem (V'.erase v) hu_erase hm1,
                Finset.card_erase_of_mem hvV']
              rfl
            have hP₂ : P₂.card = (V'.card - 2).choose (m - 1) := by
              rw [card_powersetCard_filter_mem (V'.erase u) hv_erase hm1,
                Finset.card_erase_of_mem huV']
              rfl
            rw [hfilter_eq, Finset.card_union_of_disjoint hdisjP, hP₁, hP₂]
            have hch := choose_le_four_mul_pred_pred hV'2
            dsimp [m] at hch ⊢
            omega
          · have hfilter_eq :
                (P.filter fun A ↦ (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A)) =
                  P.filter fun A ↦ u ∈ A := by
              ext A
              simp only [P, Finset.mem_filter, Finset.mem_powersetCard]
              refine ⟨?_, ?_⟩
              · rintro ⟨⟨hAV', hAc⟩, ⟨huA, _⟩ | ⟨hvA, _⟩⟩
                · exact ⟨⟨hAV', hAc⟩, huA⟩
                · exact absurd hvU (Finset.disjoint_left.mp hdisj (hAV' hvA))
              · rintro ⟨⟨hAV', hAc⟩, huA⟩
                exact ⟨⟨hAV', hAc⟩, Or.inl ⟨huA, fun hvA ↦ Finset.disjoint_left.mp hdisj
                  (hAV' hvA) hvU⟩⟩
            rw [hfilter_eq, card_powersetCard_filter_mem V' huV' hm1]
            exact choose_le_two_mul_pred hm1 (by dsimp [m]; omega)
          · have hfilter_eq :
                (P.filter fun A ↦ (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A)) =
                  P.filter fun A ↦ v ∈ A := by
              ext A
              simp only [P, Finset.mem_filter, Finset.mem_powersetCard]
              refine ⟨?_, ?_⟩
              · rintro ⟨⟨hAV', hAc⟩, ⟨huA, _⟩ | ⟨hvA, _⟩⟩
                · exact absurd huU (Finset.disjoint_left.mp hdisj (hAV' huA))
                · exact ⟨⟨hAV', hAc⟩, hvA⟩
              · rintro ⟨⟨hAV', hAc⟩, hvA⟩
                exact ⟨⟨hAV', hAc⟩, Or.inr ⟨hvA, fun huA ↦ Finset.disjoint_left.mp hdisj
                  (hAV' huA) huU⟩⟩
            rw [hfilter_eq, card_powersetCard_filter_mem V' hvV' hm1]
            exact choose_le_two_mul_pred hm1 (by dsimp [m]; omega)
          · exact absurd he (hU huU hvU he.ne)
        have hsum_total :
            #G.edgeFinset * P.card ≤
              2 * ∑ A ∈ P, #(crossGraph G A (Finset.univ \ A)).edgeFinset := by
          have hdouble :
              ∑ A ∈ P, #(crossGraph G A (Finset.univ \ A)).edgeFinset =
                ∑ e ∈ G.edgeFinset,
                  (P.filter fun A ↦ e ∈ (crossGraph G A (Finset.univ \ A)).edgeFinset).card := by
            have hcross_eq : ∀ A ∈ P,
                #(crossGraph G A (Finset.univ \ A)).edgeFinset =
                  ∑ e ∈ G.edgeFinset,
                    if e ∈ (crossGraph G A (Finset.univ \ A)).edgeFinset then 1 else 0 := by
              intro A _
              rw [← Finset.card_filter]
              congr 1
              ext e
              induction e using Sym2.ind with | _ u v =>
              simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, iff_and_self]
              exact fun he ↦ crossGraph_le G A (Finset.univ \ A) he
            rw [Finset.sum_congr rfl hcross_eq, Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.card_filter]
          rw [hdouble, Finset.mul_sum, Finset.card_powersetCard]
          calc
            #G.edgeFinset * V'.card.choose m
              = ∑ _e ∈ G.edgeFinset, V'.card.choose m := by simp [Finset.sum_const]
            _ ≤ ∑ e ∈ G.edgeFinset,
                2 * (P.filter fun A ↦ e ∈ (crossGraph G A (Finset.univ \ A)).edgeFinset).card :=
              Finset.sum_le_sum hsum_edge
        have hex : ∃ A ∈ P, #G.edgeFinset ≤ 2 * #(crossGraph G A (Finset.univ \ A)).edgeFinset := by
          by_contra hno
          push Not at hno
          have hlt : ∑ A ∈ P, 2 * #(crossGraph G A (Finset.univ \ A)).edgeFinset <
              ∑ _A ∈ P, #G.edgeFinset := Finset.sum_lt_sum_of_nonempty hP_ne hno
          rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
            mul_comm P.card (#G.edgeFinset)] at hlt
          omega
        obtain ⟨A, hAP, hA_edge⟩ := hex
        obtain ⟨hAV', hAc⟩ := Finset.mem_powersetCard.mp hAP
        exact ⟨A, hAV', hAc, hA_edge⟩
  obtain ⟨A, hAV', hAc, hA_edge⟩ := hnat
  refine ⟨A, hAV', hAc, ?_⟩
  have hcast : (#G.edgeFinset : ℝ) ≤ 2 * (#(crossGraph G A (Finset.univ \ A)).edgeFinset : ℝ) := by
    exact_mod_cast hA_edge
  linarith

end VertexSplit

/-! ### 2. Bipartite Subgraph Finding (`obs:H`, `lem:bipartite-finding`) -/

section BipartiteFinding

-- Source correspondence: `obs:H` (`main.tex:387-389`)
/-- Expected edge lower bound in terms of the continuous approximation `W_0(q, Δ)`: when `A` and
`B` are disjoint, `1 ≤ q`, `1 ≤ Δ`, and every vertex `v ∈ B` has at most `Δ` neighbors in `A`,
the expected number of edges in `bipartiteBlockGraph G A B q hq c` over a uniformly random
assignment `c : A → Fin q` is at least `e(A, B) * W_0(q, Δ)`. -/
theorem observation_H_expected_edges_W0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    {q Δ : ℕ} (hq : 1 ≤ q) (hΔ : 1 ≤ Δ) (hdisj : Disjoint A B)
    (hdeg : ∀ v ∈ B, (G.neighborFinset v ∩ A).card ≤ Δ) :
    (#(crossGraph G A B).edgeFinset : ℝ) * ballsBinsApprox q Δ ≤
      (∑ c : A → Fin q, (#(bipartiteBlockGraph G A B q hq c).edgeFinset : ℝ)) /
        (q : ℝ) ^ A.card := by
  calc
    (#(crossGraph G A B).edgeFinset : ℝ) * ballsBinsApprox q Δ
      ≤ (#(crossGraph G A B).edgeFinset : ℝ) * ballsBinsNormalized q Δ :=
        mul_le_mul_of_nonneg_left (lemma_balls_unified hq hΔ) (Nat.cast_nonneg _)
    _ ≤ (∑ c : A → Fin q, (#(bipartiteBlockGraph G A B q hq c).edgeFinset : ℝ)) /
          (q : ℝ) ^ A.card :=
        observation_H_expected_edges G A B hq hdisj hdeg

private lemma log_thousand_gt : (6.9 : ℝ) < Real.log (1000 : ℕ) := by
  have h1000 : ((1000 : ℕ) : ℝ) = (2 * 5) ^ (3 : ℕ) := by norm_num
  rw [h1000, Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]

private lemma log_pow_four_le {r : ℕ} (hr : 1 ≤ r) :
    (Real.log r) ^ 4 ≤ 256 * (r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr_one : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have hlog_nonneg : 0 ≤ Real.log r := Real.log_nonneg hr_one
  set t : ℝ := Real.exp (Real.log r / 4)
  have hlog_le_4t : Real.log r ≤ 4 * t := by
    have h1 : Real.log r / 4 + 1 ≤ t := Real.add_one_le_exp (Real.log r / 4)
    linarith
  have ht4 : t ^ 4 = r := by
    dsimp [t]
    rw [← Real.exp_nat_mul]
    have harg : ((4 : ℕ) : ℝ) * (Real.log r / 4) = Real.log r := by push_cast; ring
    rw [harg, Real.exp_log hr_pos]
  calc
    (Real.log r) ^ 4 ≤ (4 * t) ^ 4 := pow_le_pow_left₀ hlog_nonneg hlog_le_4t 4
    _ = 256 * t ^ 4 := by ring
    _ = 256 * (r : ℝ) := by rw [ht4]

private lemma thirty_mul_sq_le_exp_div {r k q : ℕ} (hr : 2000 ≤ r)
    (hk : 200 * Real.log r ≤ (k : ℝ)) (hq : (q : ℝ) ≤ 10 * (r : ℝ) ^ 2 * Real.log r) :
    30 * (q : ℝ) ^ 2 ≤ Real.exp ((k : ℝ) / 30) := by
  have hr1 : 1 ≤ r := by omega
  have hr_real : (2000 : ℝ) ≤ r := Nat.cast_le.mpr hr
  have hr_pos : (0 : ℝ) < r := by linarith
  have hlog_nonneg : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hlog4 := log_pow_four_le hr1
  have hq2 : 30 * (q : ℝ) ^ 2 ≤ 3000 * (r : ℝ) ^ 4 * (Real.log r) ^ 2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg q) hq 2
    nlinarith
  have hsq2 : (30 * (q : ℝ) ^ 2) ^ 2 ≤ (r : ℝ) ^ 12 := by
    have h1 : (30 * (q : ℝ) ^ 2) ^ 2 ≤ (3000 * (r : ℝ) ^ 4 * (Real.log r) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq2 2
    have hcoeff : (3000 ^ 2 * 256 : ℝ) ≤ (r : ℝ) ^ 3 := by
      have h2000 : (3000 ^ 2 * 256 : ℝ) ≤ (2000 : ℝ) ^ 3 := by norm_num
      exact h2000.trans (pow_le_pow_left₀ (by norm_num) hr_real 3)
    calc
      (30 * (q : ℝ) ^ 2) ^ 2 ≤ (3000 * (r : ℝ) ^ 4 * (Real.log r) ^ 2) ^ 2 := h1
      _ = 3000 ^ 2 * (r : ℝ) ^ 8 * (Real.log r) ^ 4 := by ring
      _ ≤ 3000 ^ 2 * (r : ℝ) ^ 8 * (256 * (r : ℝ)) := by gcongr
      _ = (3000 ^ 2 * 256 : ℝ) * (r : ℝ) ^ 9 := by ring
      _ ≤ (r : ℝ) ^ 3 * (r : ℝ) ^ 9 := by gcongr
      _ = (r : ℝ) ^ 12 := by ring
  have hpow30 : (30 * (q : ℝ) ^ 2) ^ 30 ≤ (Real.exp ((k : ℝ) / 30)) ^ 30 := by
    have hr1_real : (1 : ℝ) ≤ r := by linarith
    have hr_pow_le : (r : ℝ) ^ 180 ≤ (r : ℝ) ^ 200 :=
      pow_le_pow_right₀ hr1_real (by omega)
    have hr_200 : (r : ℝ) ^ 200 = Real.exp (200 * Real.log r) := by
      conv_lhs => rw [← Real.exp_log hr_pos]
      rw [← Real.exp_nat_mul]
      congr 1
    have hexp_le : Real.exp (200 * Real.log r) ≤ Real.exp (k : ℝ) :=
      Real.exp_le_exp.mpr hk
    have hexp_30 : Real.exp (k : ℝ) = (Real.exp ((k : ℝ) / 30)) ^ 30 := by
      rw [← Real.exp_nat_mul, show ((30 : ℕ) : ℝ) * ((k : ℝ) / 30) = (k : ℝ) by
        push_cast; ring]
    calc
      (30 * (q : ℝ) ^ 2) ^ 30 = ((30 * (q : ℝ) ^ 2) ^ 2) ^ 15 := by ring
      _ ≤ ((r : ℝ) ^ 12) ^ 15 := pow_le_pow_left₀ (by positivity) hsq2 15
      _ = (r : ℝ) ^ 180 := by ring
      _ ≤ (r : ℝ) ^ 200 := hr_pow_le
      _ = Real.exp (200 * Real.log r) := hr_200
      _ ≤ Real.exp (k : ℝ) := hexp_le
      _ = (Real.exp ((k : ℝ) / 30)) ^ 30 := hexp_30
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le hpow30

private lemma card_part_le_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B))
    (hdeg_pos : ∀ v : V, 0 < G.degree v) :
    A.card ≤ #G.edgeFinset := by
  classical
  have hcross_eq : crossGraph G B A = G := by
    ext u v
    simp only [crossGraph_adj, and_iff_left_iff_imp]
    intro hadj
    exact (hbip u v hadj).elim (fun h ↦ Or.inr h.symm) (fun h ↦ Or.inl h.symm)
  have hedge : #G.edgeFinset = ∑ a ∈ A, (G.neighborFinset a ∩ B).card := by
    have h1 := card_edgeFinset_crossGraph G hdisj.symm
    have h2 : #(crossGraph G B A).edgeFinset = #G.edgeFinset := by
      congr 1
      ext e
      induction e using Sym2.ind with | _ u v =>
      simp [mem_edgeFinset, mem_edgeSet, hcross_eq]
    rw [← h2, h1]
  rw [hedge]
  calc
    A.card = ∑ _a ∈ A, 1 := by simp [Finset.sum_const]
    _ ≤ ∑ a ∈ A, (G.neighborFinset a ∩ B).card := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have hinter : G.neighborFinset a ∩ B = G.neighborFinset a := by
        ext u
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
        intro hau
        rcases hbip a u hau with ⟨_, huB⟩ | ⟨_, haB⟩
        · exact huB
        · exact absurd haB (Finset.disjoint_left.mp hdisj ha)
      rw [hinter, G.card_neighborFinset_eq_degree]
      exact hdeg_pos a

private lemma card_bad_coloring_div_le {V : Type*} [DecidableEq V] (A : Finset V)
    {q k : ℕ} (hq1 : 1 ≤ q)
    (hthresh : (1 + (1 : ℝ)) * ((1 / (q : ℝ)) * A.card) < (k : ℝ) / 2 - 1)
    (hexp_bnd : (k : ℝ) / 30 ≤ ((1 / (q : ℝ)) * A.card) * (1 : ℝ) ^ 2 / 3) :
    ((Finset.univ.filter fun c : A → Fin q ↦
        ∃ i : Fin q, (k : ℝ) / 2 - 1 ≤ ((partA A c i).card : ℝ)).card : ℝ) /
        (q : ℝ) ^ A.card ≤
      (q : ℝ) * Real.exp (-((k : ℝ) / 30)) := by
  let Bad : Finset (A → Fin q) := Finset.univ.filter fun c ↦
    ∃ i : Fin q, (k : ℝ) / 2 - 1 ≤ ((partA A c i).card : ℝ)
  let BadI : Fin q → Finset (A → Fin q) := fun i ↦
    Finset.univ.filter fun c : A → Fin q ↦ (k : ℝ) / 2 - 1 ≤ ((partA A c i).card : ℝ)
  have hBad_sub : Bad ⊆ (Finset.univ : Finset (Fin q)).biUnion BadI := by
    intro c hc
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hc).2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, hi⟩⟩
  have hBad_le_sum : (Bad.card : ℝ) ≤ ∑ i : Fin q, ((BadI i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
  have hBadI_prob : ∀ i : Fin q,
      ((BadI i).card : ℝ) / (q : ℝ) ^ A.card ≤ Real.exp (-((k : ℝ) / 30)) := fun i ↦ by
    have hsub : BadI i ⊆ Finset.univ.filter fun c : A → Fin q ↦
        (1 + (1 : ℝ)) * ((1 / (q : ℝ)) * A.card) ≤ ((partA A c i).card : ℝ) := fun c hc ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ c,
        hthresh.le.trans (Finset.mem_filter.mp hc).2⟩
    have hcard_le : ((BadI i).card : ℝ) ≤
        ((Finset.univ.filter fun c : A → Fin q ↦
          (1 + (1 : ℝ)) * ((1 / (q : ℝ)) * A.card) ≤ ((partA A c i).card : ℝ)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hle1 : ((BadI i).card : ℝ) / (q : ℝ) ^ A.card ≤
        Real.exp (-(((1 / (q : ℝ)) * A.card) * (1 : ℝ) ^ 2 / 3)) :=
      (div_le_div_of_nonneg_right hcard_le (by positivity)).trans
        (card_filter_partA_ge_le A hq1 i (by norm_num) (by norm_num))
    exact hle1.trans (Real.exp_le_exp.mpr (by linarith))
  calc
    (Bad.card : ℝ) / (q : ℝ) ^ A.card
      ≤ (∑ i : Fin q, ((BadI i).card : ℝ)) / (q : ℝ) ^ A.card :=
        div_le_div_of_nonneg_right hBad_le_sum (by positivity)
    _ = ∑ i : Fin q, ((BadI i).card : ℝ) / (q : ℝ) ^ A.card := Finset.sum_div _ _ _
    _ ≤ ∑ _i : Fin q, Real.exp (-((k : ℝ) / 30)) :=
      Finset.sum_le_sum fun i _ ↦ hBadI_prob i
    _ = (q : ℝ) * Real.exp (-((k : ℝ) / 30)) := by
      simp [Finset.sum_const, nsmul_eq_mul]

private lemma exists_good_bipartiteBlockGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} {q Δ k : ℕ}
    (hq1 : 1 ≤ q) (hΔ1 : 1 ≤ Δ) (hk2 : 2 ≤ k) (hdisj : Disjoint A B)
    (hbip : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B))
    (hB_deg : ∀ v ∈ B, (G.neighborFinset v ∩ A).card ≤ Δ)
    (hBad_W :
      ((Finset.univ.filter fun c : A → Fin q ↦
          ∃ i : Fin q, (k : ℝ) / 2 - 1 ≤ ((partA A c i).card : ℝ)).card : ℝ) /
          (q : ℝ) ^ A.card ≤
        ballsBinsApprox q Δ / 3) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ ¬ (SimpleGraph.pathGraph k ⊑ H) ∧
        (2 * (#G.edgeFinset : ℝ) / 3) * ballsBinsApprox q Δ ≤ (#H.edgeFinset : ℝ) := by
  let Bad : Finset (A → Fin q) := Finset.univ.filter fun c ↦
    ∃ i : Fin q, (k : ℝ) / 2 - 1 ≤ ((partA A c i).card : ℝ)
  let Good : Finset (A → Fin q) := Finset.univ \ Bad
  have hGood_ne : Good.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have hGood0 : Good.card = 0 := by omega
    have hBad_all : Bad.card = Fintype.card (A → Fin q) := by
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Bad)
      change Good.card + Bad.card = (Finset.univ : Finset (A → Fin q)).card at hadd
      rw [hGood0, zero_add, Finset.card_univ] at hadd
      exact hadd
    have hBad1 : (Bad.card : ℝ) / (q : ℝ) ^ A.card = 1 := by
      rw [hBad_all, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      push_cast
      exact div_self (by positivity)
    have hW_ub : ballsBinsApprox q Δ ≤ 1 / 10 := ballsBinsApprox_le_one_tenth hq1 hΔ1
    linarith
  have hcross_eq : crossGraph G A B = G := by
    ext u v
    simp only [crossGraph_adj, and_iff_left_iff_imp]
    exact hbip u v
  have hcross_edges : #(crossGraph G A B).edgeFinset = #G.edgeFinset := by
    congr 1
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp [mem_edgeFinset, mem_edgeSet, hcross_eq]
  let E : ℝ := (#G.edgeFinset : ℝ)
  have hE_nonneg : 0 ≤ E := Nat.cast_nonneg _
  have hsplit_sum :
      ∑ c : A → Fin q, (#(bipartiteBlockGraph G A B q hq1 c).edgeFinset : ℝ) ≤
        (∑ c ∈ Good, (#(bipartiteBlockGraph G A B q hq1 c).edgeFinset : ℝ)) +
          (Bad.card : ℝ) * E := by
    have huniv_sum :
        ∑ c : A → Fin q, (#(bipartiteBlockGraph G A B q hq1 c).edgeFinset : ℝ) =
          (∑ c ∈ Good, (#(bipartiteBlockGraph G A B q hq1 c).edgeFinset : ℝ)) +
            (∑ c ∈ Bad, (#(bipartiteBlockGraph G A B q hq1 c).edgeFinset : ℝ)) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ Bad), add_comm]
    rw [huniv_sum]
    gcongr
    calc
      ∑ c ∈ Bad, (#(bipartiteBlockGraph G A B q hq1 c).edgeFinset : ℝ)
        ≤ ∑ _c ∈ Bad, E := Finset.sum_le_sum fun c _ ↦ Nat.cast_le.mpr
            (Finset.card_le_card (edgeFinset_mono (bipartiteBlockGraph_le_graph G A B q hq1 c)))
      _ = (Bad.card : ℝ) * E := by simp [Finset.sum_const, nsmul_eq_mul]
  have hobs : E * ballsBinsApprox q Δ ≤
      (∑ c : A → Fin q, (#(bipartiteBlockGraph G A B q hq1 c).edgeFinset : ℝ)) /
        (q : ℝ) ^ A.card := by
    have h := observation_H_expected_edges_W0 G A B hq1 hΔ1 hdisj hB_deg
    rwa [hcross_edges] at h
  have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ A.card := by positivity
  have hGood_sum :
      (2 * E / 3) * ballsBinsApprox q Δ * (q : ℝ) ^ A.card ≤
        ∑ c ∈ Good, (#(bipartiteBlockGraph G A B q hq1 c).edgeFinset : ℝ) := by
    have h1 : E * ballsBinsApprox q Δ ≤
        (∑ c ∈ Good, (#(bipartiteBlockGraph G A B q hq1 c).edgeFinset : ℝ)) /
          (q : ℝ) ^ A.card +
          ((Bad.card : ℝ) / (q : ℝ) ^ A.card) * E := by
      calc
        E * ballsBinsApprox q Δ
          ≤ (∑ c : A → Fin q,
              (#(bipartiteBlockGraph G A B q hq1 c).edgeFinset : ℝ)) /
              (q : ℝ) ^ A.card := hobs
        _ ≤ ((∑ c ∈ Good, (#(bipartiteBlockGraph G A B q hq1 c).edgeFinset : ℝ)) +
              (Bad.card : ℝ) * E) / (q : ℝ) ^ A.card :=
          div_le_div_of_nonneg_right hsplit_sum hqpow_pos.le
        _ = (∑ c ∈ Good, (#(bipartiteBlockGraph G A B q hq1 c).edgeFinset : ℝ)) /
              (q : ℝ) ^ A.card +
            ((Bad.card : ℝ) / (q : ℝ) ^ A.card) * E := by
          rw [add_div, mul_div_right_comm]
    have h2 : ((Bad.card : ℝ) / (q : ℝ) ^ A.card) * E ≤
        (ballsBinsApprox q Δ / 3) * E :=
      mul_le_mul_of_nonneg_right hBad_W hE_nonneg
    have h3 : (2 * E / 3) * ballsBinsApprox q Δ ≤
        (∑ c ∈ Good, (#(bipartiteBlockGraph G A B q hq1 c).edgeFinset : ℝ)) /
          (q : ℝ) ^ A.card := by linarith
    exact (le_div_iff₀ hqpow_pos).mp h3
  have hGood_le_pow : (Good.card : ℝ) ≤ (q : ℝ) ^ A.card := by
    have hle : Good.card ≤ Fintype.card (A → Fin q) := Finset.card_le_univ Good
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hle
    exact_mod_cast hle
  have hGood_mul :
      (Good.card : ℝ) * ((2 * E / 3) * ballsBinsApprox q Δ) ≤
        ∑ c ∈ Good, (#(bipartiteBlockGraph G A B q hq1 c).edgeFinset : ℝ) := by
    have hnonneg : 0 ≤ (2 * E / 3) * ballsBinsApprox q Δ :=
      mul_nonneg (by positivity) (ballsBinsApprox_nonneg q Δ)
    calc
      (Good.card : ℝ) * ((2 * E / 3) * ballsBinsApprox q Δ)
        ≤ (q : ℝ) ^ A.card * ((2 * E / 3) * ballsBinsApprox q Δ) :=
          mul_le_mul_of_nonneg_right hGood_le_pow hnonneg
      _ ≤ ∑ c ∈ Good, (#(bipartiteBlockGraph G A B q hq1 c).edgeFinset : ℝ) := by
        linarith [hGood_sum]
  have hex_c : ∃ c ∈ Good, (2 * E / 3) * ballsBinsApprox q Δ ≤
      (#(bipartiteBlockGraph G A B q hq1 c).edgeFinset : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt := Finset.sum_lt_sum_of_nonempty hGood_ne hno
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨c, hcGood, hcEdges⟩ := hex_c
  have hc_notBad : c ∉ Bad := (Finset.mem_sdiff.mp hcGood).2
  have hc_card : ∀ i : Fin q, ((partA A c i).card : ℝ) < (k : ℝ) / 2 - 1 := fun i ↦ by
    by_contra hle
    push Not at hle
    exact hc_notBad (Finset.mem_filter.mpr ⟨Finset.mem_univ c, i, hle⟩)
  exact ⟨bipartiteBlockGraph G A B q hq1 c, inferInstance,
    bipartiteBlockGraph_le_graph G A B q hq1 c,
    not_pathGraph_isContained_bipartiteBlockGraph G hdisj hq1 hk2 c hc_card, hcEdges⟩

-- Source correspondence: `lem:bipartite-finding` (`main.tex:454-478`)
/-- Bipartite subgraph finding lemma: for sufficiently large `r`, `k ≥ 200 log r`, and any
bipartite graph `G` on `A ∪ B` without isolated vertices satisfying `e(G) ≤ r^2 (log r) k` and
`1 ≤ ⌊10 |A| / k⌋`, there exists a `P_k`-free subgraph `H ≤ G` with
`e(H) ≥ (2 * e(G) / 3) * W_0(q, Δ)` where `q = ⌊10 |A| / k⌋` and `Δ = max_{v ∈ B} deg(v)`. -/
theorem lemma_bipartite_finding :
    ∃ R₁ : ℕ, 2 ≤ R₁ ∧
      ∀ r : ℕ, R₁ ≤ r → ∀ k : ℕ, 200 * Real.log r ≤ (k : ℝ) →
        ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
          (A B : Finset V),
          Disjoint A B → A ∪ B = Finset.univ →
          (∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B)) →
          (∀ v : V, 0 < G.degree v) →
          (#G.edgeFinset : ℝ) ≤ (r : ℝ) ^ 2 * Real.log r * k →
          1 ≤ (10 * A.card) / k →
          let Δ := B.sup (fun v ↦ G.degree v)
          let q := (10 * A.card) / k
          ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
            H ≤ G ∧ ¬ (SimpleGraph.pathGraph k ⊑ H) ∧
              (2 * (#G.edgeFinset : ℝ) / 3) * ballsBinsApprox q Δ ≤ (#H.edgeFinset : ℝ) := by
  refine ⟨2000, by decide, fun r hr k hk V _ _ G _ A B hdisj _ hbip hdeg_pos hG_edges hq1 ↦ ?_⟩
  dsimp only
  set Δ : ℕ := B.sup (fun v ↦ G.degree v)
  set q : ℕ := (10 * A.card) / k
  have hlogr_gt : (6.9 : ℝ) < Real.log r :=
    log_thousand_gt.trans_le (Real.log_le_log (by norm_num) (Nat.cast_le.mpr (by omega)))
  have hk_ge : 1381 ≤ k := by
    by_contra hlt
    have hk_nat : k ≤ 1380 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
    have hk_le : (k : ℝ) ≤ 1380 := by exact_mod_cast hk_nat
    linarith
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by positivity
  have hA_ne : A.Nonempty := by
    rw [← Finset.card_pos]
    have h1 : 1 * k ≤ 10 * A.card := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hq1
    omega
  have hΔ1 : 1 ≤ Δ := by
    obtain ⟨a, haA⟩ := hA_ne
    have hne : (G.neighborFinset a).Nonempty := by
      rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]
      exact hdeg_pos a
    obtain ⟨b, hb⟩ := hne
    have hab : G.Adj a b := (G.mem_neighborFinset a b).mp hb
    have hbB : b ∈ B := by
      rcases hbip a b hab with ⟨_, hbB⟩ | ⟨_, haB⟩
      · exact hbB
      · exact absurd haB (Finset.disjoint_left.mp hdisj haA)
    exact (hdeg_pos b).trans_le (Finset.le_sup (f := fun v ↦ G.degree v) hbB)
  by_cases hq_eq1 : q = 1
  · have hA_lt_div : 10 * A.card < 2 * k := by
      have : (10 * A.card) / k < 2 := by change q < 2; omega
      exact Nat.lt_mul_of_div_lt this (by omega : 0 < k)
    have hA_real : (A.card : ℝ) < (k : ℝ) / 2 - 1 := by
      have h10 : (10 * A.card : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hA_lt_div
      have hk1381 : (1381 : ℝ) ≤ k := Nat.cast_le.mpr hk_ge
      linarith
    refine ⟨G, inferInstance, le_rfl,
      not_pathGraph_isContained_of_bipartite_disjoint_card_lt_real hdisj hbip hA_real, ?_⟩
    rw [hq_eq1, ballsBinsApprox_one_left hΔ1]
    have hG0 : (0 : ℝ) ≤ (#G.edgeFinset : ℝ) := Nat.cast_nonneg _
    linarith
  · have hq2 : 2 ≤ q := by omega
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have hA_le_G : A.card ≤ #G.edgeFinset :=
      card_part_le_card_edgeFinset G hdisj hbip hdeg_pos
    have hqk_lo : q * k ≤ 10 * A.card := Nat.div_mul_le_self (10 * A.card) k
    have hqk_hi : 10 * A.card < (q + 1) * k := by
      have : (10 * A.card) / k < q + 1 := by change q < q + 1; omega
      exact Nat.lt_mul_of_div_lt this (by omega : 0 < k)
    have hqk_lo_r : (q : ℝ) * k ≤ 10 * (A.card : ℝ) := by exact_mod_cast hqk_lo
    have hqk_hi_r : 10 * (A.card : ℝ) < ((q : ℝ) + 1) * k := by exact_mod_cast hqk_hi
    have hq_upper : (q : ℝ) ≤ 10 * (r : ℝ) ^ 2 * Real.log r := by
      have h1 : (q : ℝ) * k ≤ 10 * (#G.edgeFinset : ℝ) := by
        have hAG : (A.card : ℝ) ≤ (#G.edgeFinset : ℝ) := by exact_mod_cast hA_le_G
        linarith
      have h2 : (q : ℝ) * k ≤ 10 * (r : ℝ) ^ 2 * Real.log r * k := by linarith
      exact le_of_mul_le_mul_right h2 hk_pos
    have hthresh : (1 + (1 : ℝ)) * ((1 / (q : ℝ)) * A.card) < (k : ℝ) / 2 - 1 := by
      have hq2_r : (2 : ℝ) ≤ q := by exact_mod_cast hq2
      have hk1381 : (1381 : ℝ) ≤ k := Nat.cast_le.mpr hk_ge
      have hmul : (q : ℝ) * ((1 + (1 : ℝ)) * ((1 / (q : ℝ)) * A.card)) = 2 * (A.card : ℝ) := by
        field_simp [hq_pos.ne']
        ring
      have hbound : 2 * (A.card : ℝ) < (q : ℝ) * ((k : ℝ) / 2 - 1) := by
        have hstep1 : 20 * (A.card : ℝ) < 2 * ((q : ℝ) + 1) * k := by linarith
        have hstep2 : 2 * ((q : ℝ) + 1) * k ≤ 3 * (q : ℝ) * k := by
          have : 2 * ((q : ℝ) + 1) ≤ 3 * (q : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_right this hk_pos.le
        have hstep3 : 3 * (q : ℝ) * k ≤ 10 * ((q : ℝ) * ((k : ℝ) / 2 - 1)) := by
          have hlin : 3 * (k : ℝ) ≤ 10 * ((k : ℝ) / 2 - 1) := by linarith
          have hmulq := mul_le_mul_of_nonneg_left hlin hq_pos.le
          linarith
        linarith
      exact lt_of_mul_lt_mul_left (hmul.trans_lt hbound) hq_pos.le
    have hexp_bnd : (k : ℝ) / 30 ≤ ((1 / (q : ℝ)) * A.card) * (1 : ℝ) ^ 2 / 3 := by
      have hA_div_lo : (k : ℝ) / 10 ≤ (1 / (q : ℝ)) * A.card := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hq_pos]
        linarith
      linarith
    have hBad_prob := card_bad_coloring_div_le A hq1 hthresh hexp_bnd
    have hBad_W :
        ((Finset.univ.filter fun c : A → Fin q ↦
            ∃ i : Fin q, (k : ℝ) / 2 - 1 ≤ ((partA A c i).card : ℝ)).card : ℝ) /
            (q : ℝ) ^ A.card ≤
          ballsBinsApprox q Δ / 3 := by
      have h30q2 := thirty_mul_sq_le_exp_div hr hk hq_upper
      have hq_exp : (q : ℝ) * Real.exp (-((k : ℝ) / 30)) ≤ (1 / (10 * (q : ℝ))) / 3 := by
        have h1 : (q : ℝ) * Real.exp (-((k : ℝ) / 30)) ≤ 1 / (30 * (q : ℝ)) := by
          rw [Real.exp_neg, le_div_iff₀ (by positivity)]
          calc
            (q : ℝ) * (Real.exp ((k : ℝ) / 30))⁻¹ * (30 * (q : ℝ))
              = (30 * (q : ℝ) ^ 2) * (Real.exp ((k : ℝ) / 30))⁻¹ := by ring
            _ ≤ Real.exp ((k : ℝ) / 30) * (Real.exp ((k : ℝ) / 30))⁻¹ :=
              mul_le_mul_of_nonneg_right h30q2 (by positivity)
            _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
        exact h1.trans_eq (by ring)
      have hW_lb : 1 / (10 * (q : ℝ)) ≤ ballsBinsApprox q Δ :=
        (inv_ten_mul_lt_ballsBinsApprox hq2 hΔ1).le
      calc
        ((Finset.univ.filter fun c : A → Fin q ↦
            ∃ i : Fin q, (k : ℝ) / 2 - 1 ≤ ((partA A c i).card : ℝ)).card : ℝ) /
            (q : ℝ) ^ A.card
          ≤ (q : ℝ) * Real.exp (-((k : ℝ) / 30)) := hBad_prob
        _ ≤ (1 / (10 * (q : ℝ))) / 3 := hq_exp
        _ ≤ ballsBinsApprox q Δ / 3 := div_le_div_of_nonneg_right hW_lb (by norm_num)
    have hB_deg : ∀ v ∈ B, (G.neighborFinset v ∩ A).card ≤ Δ := fun v hv ↦
      (Finset.card_le_card Finset.inter_subset_left).trans
        ((G.card_neighborFinset_eq_degree v).symm ▸ Finset.le_sup (f := fun v ↦ G.degree v) hv)
    exact exists_good_bipartiteBlockGraph G hq1 hΔ1 hk2 hdisj hbip hB_deg hBad_W

end BipartiteFinding

end

end Papers.arxiv_2511_16656
