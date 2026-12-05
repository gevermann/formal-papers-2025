module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Samuel Schneider, Torsten Ueckerdt,
"Number of Edges in 3-Connected Graphs with Cyclic Neighborhoods", arXiv:2511.10717 (v1),
https://arxiv.org/abs/2511.10717. Original paper copyright (c) 2025 Samuel Schneider,
Torsten Ueckerdt, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2511_10717.DegreeThreeReduction

import Mathlib.Tactic.Linarith

/-!
# Edge Lower Bound and Classification for 3-Connected Graphs with Cyclic Neighborhoods

This module completes the proof under standard Lean axioms of `\label{thm:upper_bound}` from Samuel
Schneider and Torsten Ueckerdt, *Number of Edges in 3-Connected Graphs with Cyclic Neighborhoods*
(`arXiv:2511.10717v1`), establishing the distinct-neighborhood double-counting inequalities
`\label{eq:1}` and `\label{eq:2}`, the complete all-$n$ classification accounting for $K_4$
($n = 4$) and $K_5 - e$ ($n = 5$), and the sharp edge lower bound $|E(G)| \ge \frac{15}{8} n$ for
all $n \ge 6$.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2511_10717`:

- **Distinct-neighborhood degree bounds and double counting**:
  - `three_le_ncard_neighborSet_diff_degThreeSet`,
    `three_add_ncard_inter_degThreeSet_le`
  - `three_mul_natCard_add_three_mul_degThree_le_two_mul_edges`
  - `four_mul_natCard_le_two_mul_edges_add_degThree`,
    `four_mul_natCard_sub_degThree_le_two_mul_edges`,
    `four_mul_natCard_sub_degThree_le_two_mul_edges_int`
  - `fifteen_mul_natCard_le_eight_mul_edges_of_injOn`
- **All-$n$ classification and sharp $n \ge 6$ edge lower bounds**:
  - `fifteen_mul_natCard_le_or_iso_k4_or_iso_k5MinusEdge`,
    `ncard_edgeSet_ge_fifteen_eighths_or_iso_k4_or_iso_k5MinusEdge`,
    `ncard_edgeSet_ge_fifteen_eighths_of_not_iso`
  - `fifteen_mul_natCard_le_eight_mul_ncard_edgeSet_of_not_isAcyclic`,
    `fifteen_mul_natCard_le_eight_mul_ncard_edgeSet`,
    `ncard_edgeSet_ge_fifteen_eighths_natCard`,
    `ncard_edgeSet_ge_fifteen_eighths_natCard_real`,
    `card_edgeFinset_ge_fifteen_eighths_card`,
    `card_edgeFinset_ge_fifteen_eighths_card_real`

## Source correspondence

- `\label{thm:upper_bound}` and its distinct-neighborhood double-counting proof
  (`main.tex`, lines 85–90 and 125–146 of `arXiv:2511.10717v1`,
  including `\label{eq:1}` at line 136 and `\label{eq:2}` at line 140).

## Formalization Notes

In `arXiv:2511.10717v1`, `\label{thm:upper_bound}` (`main.tex`, lines 85–88) states
$|E(G)| \ge \frac{15}{8} n$ without excluding $n \in \{4, 5\}$. As verified in
`Papers/arxiv_2511_10717/DegreeThreeReduction.lean` (`counterexample_completeGraph_fin4`,
`counterexample_k5MinusEdge`) and classified completely here
(`fifteen_mul_natCard_le_or_iso_k4_or_iso_k5MinusEdge`), $K_4$ ($6 < 15/2$) and $K_5 - e$
($9 < 75/8$) are the unique exceptions across all finite orders, and $|E(G)| \ge \frac{15}{8} n$
holds unconditionally for every $n \ge 6$ (`ncard_edgeSet_ge_fifteen_eighths_natCard`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_10717

open SimpleGraph
open scoped Finset

/-! ### 1. Distinct-neighborhood case and double counting -/

/-- When all open neighborhoods are non-acyclic, `degThreeSet G` is independent, and
`G.neighborSet` is injective on `degThreeSet G`, every vertex `v ∈ degAtLeastFourSet G` has at
least `3` neighbors outside `degThreeSet G`. -/
theorem three_le_ncard_neighborSet_diff_degThreeSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {v : V} (hcyc : ∀ w : V, ¬ (G.induce (G.neighborSet w)).IsAcyclic)
    (hIndep : G.IsIndepSet (degThreeSet G))
    (hInj : Set.InjOn G.neighborSet (degThreeSet G))
    (hv : v ∈ degAtLeastFourSet G) :
    3 ≤ (G.neighborSet v \ degThreeSet G).ncard := by
  by_cases hle1 : (G.neighborSet v ∩ degThreeSet G).ncard ≤ 1
  · have hpart : G.neighborSet v \ degThreeSet G ∪ G.neighborSet v ∩ degThreeSet G =
        G.neighborSet v := Set.sdiff_union_inter _ _
    have hdisj : Disjoint (G.neighborSet v \ degThreeSet G) (G.neighborSet v ∩ degThreeSet G) :=
      Set.disjoint_sdiff_inter
    have hsum := Set.ncard_union_eq hdisj
    rw [hpart] at hsum
    have hv4 : 4 ≤ (G.neighborSet v).ncard := mem_degAtLeastFourSet_iff.mp hv
    omega
  · push Not at hle1
    obtain ⟨u, u', huA, hu'A, huu'⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp hle1
    have hu3 : (G.neighborSet u).ncard = 3 := mem_degThreeSet_iff.mp huA.2
    have hu'3 : (G.neighborSet u').ncard = 3 := mem_degThreeSet_iff.mp hu'A.2
    have hclq_u : G.IsClique (G.neighborSet u) :=
      isClique_neighborSet_of_ncard_eq_three hu3 (hcyc u)
    have hclq_u' : G.IsClique (G.neighborSet u') :=
      isClique_neighborSet_of_ncard_eq_three hu'3 (hcyc u')
    have hsub :
        (G.neighborSet u ∪ G.neighborSet u') \ {v} ⊆ G.neighborSet v \ degThreeSet G := by
      rintro w ⟨hw_union, hwv⟩
      have hwv' : v ≠ w := fun h ↦ hwv h.symm
      rcases hw_union with hwu | hwu'
      · refine ⟨hclq_u huA.1.symm hwu hwv', fun hw3 ↦ ?_⟩
        exact hIndep huA.2 hw3 (G.adj_symm hwu).ne.symm hwu
      · refine ⟨hclq_u' hu'A.1.symm hwu' hwv', fun hw3 ↦ ?_⟩
        exact hIndep hu'A.2 hw3 (G.adj_symm hwu').ne.symm hwu'
    have hN_ne : G.neighborSet u ≠ G.neighborSet u' :=
      fun heq ↦ huu' (hInj huA.2 hu'A.2 heq)
    have hnot_sub : ¬ (G.neighborSet u' ⊆ G.neighborSet u) := by
      intro hsub_u'
      exact hN_ne (Set.eq_of_subset_of_ncard_le hsub_u' (by omega)).symm
    obtain ⟨z, hzu', hz_not_u⟩ := Set.not_subset.mp hnot_sub
    have hins_sub : insert z (G.neighborSet u) ⊆ G.neighborSet u ∪ G.neighborSet u' :=
      Set.insert_subset (.inr hzu') Set.subset_union_left
    have h4 : 4 ≤ (G.neighborSet u ∪ G.neighborSet u').ncard := by
      have hcard_ins : (insert z (G.neighborSet u)).ncard = 4 := by
        rw [Set.ncard_insert_of_notMem hz_not_u, hu3]
      have hle := Set.ncard_le_ncard hins_sub
      omega
    have hdiff_ge : 3 ≤ ((G.neighborSet u ∪ G.neighborSet u') \ {v}).ncard := by
      have hins_union : G.neighborSet u ∪ G.neighborSet u' ⊆
          insert v ((G.neighborSet u ∪ G.neighborSet u') \ {v}) := by
        intro x hx
        by_cases hxv : x = v <;> simp [hxv, hx]
      have hle := (Set.ncard_le_ncard hins_union).trans (Set.ncard_insert_le _ _)
      omega
    exact hdiff_ge.trans (Set.ncard_le_ncard hsub)

/-- Under the hypotheses of `three_le_ncard_neighborSet_diff_degThreeSet`, every vertex
`v ∈ degAtLeastFourSet G` satisfies `3 + |N(v) ∩ V_3| ≤ |N(v)|`. -/
theorem three_add_ncard_inter_degThreeSet_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {v : V} (hcyc : ∀ w : V, ¬ (G.induce (G.neighborSet w)).IsAcyclic)
    (hIndep : G.IsIndepSet (degThreeSet G))
    (hInj : Set.InjOn G.neighborSet (degThreeSet G))
    (hv : v ∈ degAtLeastFourSet G) :
    3 + (G.neighborSet v ∩ degThreeSet G).ncard ≤ (G.neighborSet v).ncard := by
  have h3 := three_le_ncard_neighborSet_diff_degThreeSet hcyc hIndep hInj hv
  have hpart : G.neighborSet v \ degThreeSet G ∪ G.neighborSet v ∩ degThreeSet G =
      G.neighborSet v := Set.sdiff_union_inter _ _
  have hdisj : Disjoint (G.neighborSet v \ degThreeSet G) (G.neighborSet v ∩ degThreeSet G) :=
    Set.disjoint_sdiff_inter
  have hsum := Set.ncard_union_eq hdisj
  rw [hpart] at hsum
  omega

/-- First degree-sum inequality (`3n + 3|V_3| ≤ 2|E|`) when `degThreeSet G` is independent and
`G.neighborSet` is injective on `degThreeSet G`. -/
theorem three_mul_natCard_add_three_mul_degThree_le_two_mul_edges {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 3)
    (hcyc : ∀ w : V, ¬ (G.induce (G.neighborSet w)).IsAcyclic)
    (hIndep : G.IsIndepSet (degThreeSet G))
    (hInj : Set.InjOn G.neighborSet (degThreeSet G)) :
    3 * Nat.card V + 3 * (degThreeSet G).ncard ≤ 2 * G.edgeSet.ncard := by
  classical
  cases nonempty_fintype V
  let V3 : Finset V := (degThreeSet G).toFinset
  let V4 : Finset V := (degAtLeastFourSet G).toFinset
  have hdisj : Disjoint V3 V4 :=
    Set.disjoint_toFinset.mpr (disjoint_degThreeSet_degAtLeastFourSet G)
  have hunion : V3 ∪ V4 = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true, V3, V4]
    have hu : x ∈ degThreeSet G ∪ degAtLeastFourSet G :=
      (degThreeSet_union_degAtLeastFourSet_eq_univ hconn).symm ▸ Set.mem_univ x
    exact (Set.mem_union x _ _).mp hu
  have hcard_sum : V3.card + V4.card = Nat.card V := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hunion,
      Finset.card_union_of_disjoint hdisj]
  have hV3_card : V3.card = (degThreeSet G).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hedges : 2 * G.edgeSet.ncard = (∑ u ∈ V3, G.degree u) + (∑ v ∈ V4, G.degree v) := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges, ← hunion,
      Finset.sum_union hdisj]
  have hdeg_ncard : ∀ x : V, G.degree x = (G.neighborSet x).ncard := by
    intro x
    rw [degree, ← Set.ncard_coe_finset (G.neighborFinset x), coe_neighborFinset]
  have hsum_V3 : ∑ u ∈ V3, G.degree u = 3 * V3.card := by
    have heq : ∀ u ∈ V3, G.degree u = 3 := by
      intro u hu
      rw [hdeg_ncard u]
      exact mem_degThreeSet_iff.mp (Set.mem_toFinset.mp hu)
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_V4_lb :
      3 * V4.card + ∑ v ∈ V4, #(G.neighborFinset v ∩ V3) ≤ ∑ v ∈ V4, G.degree v := by
    have hpt : ∀ v ∈ V4, 3 + #(G.neighborFinset v ∩ V3) ≤ G.degree v := by
      intro v hv
      rw [hdeg_ncard v]
      have hcoe : ((G.neighborFinset v ∩ V3 : Finset V) : Set V) =
          G.neighborSet v ∩ degThreeSet G := by
        ext x
        simp [V3, coe_neighborFinset]
      rw [← Set.ncard_coe_finset, hcoe]
      exact three_add_ncard_inter_degThreeSet_le hcyc hIndep hInj (Set.mem_toFinset.mp hv)
    have hsum_le := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm _ 3] at hsum_le
    exact hsum_le
  have hbip : ∑ v ∈ V4, #(G.neighborFinset v ∩ V3) = 3 * V3.card := by
    have hlhs : ∀ v ∈ V4, #(G.neighborFinset v ∩ V3) =
        ∑ u ∈ V3, (if G.Adj u v then 1 else 0) := by
      intro v _
      have hinter : G.neighborFinset v ∩ V3 = V3.filter (fun u ↦ G.Adj u v) := by
        ext u
        simp [mem_neighborFinset, adj_comm, and_comm]
      rw [hinter, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
    have hrhs : ∀ u ∈ V3, (∑ v ∈ V4, if G.Adj u v then 1 else 0) = 3 := by
      intro u hu
      have hu3 : u ∈ degThreeSet G := Set.mem_toFinset.mp hu
      have hsub : G.neighborFinset u ⊆ V4 := by
        intro w hw
        have hadj : G.Adj u w := by rwa [mem_neighborFinset] at hw
        have hw_not_V3 : w ∉ V3 := by
          intro hwV3
          exact hIndep hu3 (Set.mem_toFinset.mp hwV3) hadj.ne hadj
        have hw_univ : w ∈ V3 ∪ V4 := hunion.symm ▸ Finset.mem_univ w
        exact (Finset.mem_union.mp hw_univ).resolve_left hw_not_V3
      have hfilt : V4.filter (G.Adj u) = G.neighborFinset u := by
        ext w
        simp only [Finset.mem_filter, mem_neighborFinset]
        refine ⟨And.right, fun h ↦ ⟨hsub ?_, h⟩⟩
        rwa [mem_neighborFinset]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul, mul_one]
      change G.degree u = 3
      rw [hdeg_ncard u]
      exact mem_degThreeSet_iff.mp hu3
    rw [Finset.sum_congr rfl hrhs, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Second degree-sum inequality (`4n ≤ 2|E| + |V_3|`) in any finite `3`-vertex-connected simple
graph. -/
theorem four_mul_natCard_le_two_mul_edges_add_degThree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 3) :
    4 * Nat.card V ≤ 2 * G.edgeSet.ncard + (degThreeSet G).ncard := by
  classical
  cases nonempty_fintype V
  let V3 : Finset V := (degThreeSet G).toFinset
  let V4 : Finset V := (degAtLeastFourSet G).toFinset
  have hdisj : Disjoint V3 V4 :=
    Set.disjoint_toFinset.mpr (disjoint_degThreeSet_degAtLeastFourSet G)
  have hunion : V3 ∪ V4 = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true, V3, V4]
    have hu : x ∈ degThreeSet G ∪ degAtLeastFourSet G :=
      (degThreeSet_union_degAtLeastFourSet_eq_univ hconn).symm ▸ Set.mem_univ x
    exact (Set.mem_union x _ _).mp hu
  have hcard_sum : V3.card + V4.card = Nat.card V := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hunion,
      Finset.card_union_of_disjoint hdisj]
  have hV3_card : V3.card = (degThreeSet G).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hedges : 2 * G.edgeSet.ncard = (∑ u ∈ V3, G.degree u) + (∑ v ∈ V4, G.degree v) := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges, ← hunion,
      Finset.sum_union hdisj]
  have hdeg_ncard : ∀ x : V, G.degree x = (G.neighborSet x).ncard := by
    intro x
    rw [degree, ← Set.ncard_coe_finset (G.neighborFinset x), coe_neighborFinset]
  have hsum_V3 : ∑ u ∈ V3, G.degree u = 3 * V3.card := by
    have heq : ∀ u ∈ V3, G.degree u = 3 := fun u hu ↦
      (hdeg_ncard u).trans (mem_degThreeSet_iff.mp (Set.mem_toFinset.mp hu))
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_V4 : 4 * V4.card ≤ ∑ v ∈ V4, G.degree v := by
    have hpt : ∀ v ∈ V4, 4 ≤ G.degree v := by
      intro v hv
      rw [hdeg_ncard v]
      exact mem_degAtLeastFourSet_iff.mp (Set.mem_toFinset.mp hv)
    have hle := Finset.sum_le_sum hpt
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle
    exact hle
  omega

/-- Subtracted natural-number form `4n - |V_3| ≤ 2|E|` of the second degree-sum inequality (note
that `|V_3| ≤ n ≤ 4n` always holds). -/
theorem four_mul_natCard_sub_degThree_le_two_mul_edges {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 3) :
    4 * Nat.card V - (degThreeSet G).ncard ≤ 2 * G.edgeSet.ncard := by
  have h := four_mul_natCard_le_two_mul_edges_add_degThree hconn
  omega

/-- Integer-valued form `4n - |V_3| ≤ 2|E|` of the second degree-sum inequality. -/
theorem four_mul_natCard_sub_degThree_le_two_mul_edges_int {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 3) :
    4 * (Nat.card V : ℤ) - ((degThreeSet G).ncard : ℤ) ≤ 2 * (G.edgeSet.ncard : ℤ) := by
  have h := four_mul_natCard_le_two_mul_edges_add_degThree hconn
  omega

/-- Combining the first degree-sum inequality and three times the second gives
`15 * Nat.card V ≤ 8 * G.edgeSet.ncard` whenever `degThreeSet G` is independent and
`G.neighborSet` is injective on `degThreeSet G`. -/
theorem fifteen_mul_natCard_le_eight_mul_edges_of_injOn {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 3)
    (hcyc : ∀ w : V, ¬ (G.induce (G.neighborSet w)).IsAcyclic)
    (hIndep : G.IsIndepSet (degThreeSet G))
    (hInj : Set.InjOn G.neighborSet (degThreeSet G)) :
    15 * Nat.card V ≤ 8 * G.edgeSet.ncard := by
  have h1 := three_mul_natCard_add_three_mul_degThree_le_two_mul_edges hconn hcyc hIndep hInj
  have h2 := four_mul_natCard_le_two_mul_edges_add_degThree hconn
  omega

/-! ### 2. All-$n$ classification and sharp $n \ge 6$ edge lower bounds -/

private lemma ncard_edgeSet_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

private lemma natCard_compl_singleton_add_one {V : Type*} [Finite V] (u : V) :
    Nat.card ↑({u}ᶜ : Set V) + 1 = Nat.card V := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  have huniv : insert u ({u}ᶜ : Set V) = Set.univ := by
    ext x
    by_cases hxu : x = u <;> simp [hxu]
  rw [← huniv, Set.ncard_insert_of_notMem (by simp)]

private theorem trichotomy_aux :
    ∀ (n : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V),
      Nat.card V = n →
      G.IsVertexConnected 3 →
      (∀ v : V, ¬ (G.induce (G.neighborSet v)).IsAcyclic) →
      15 * Nat.card V ≤ 8 * G.edgeSet.ncard ∨
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) ∨
        Nonempty (G ≃g k5MinusEdge) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hn hconn hcyc
    have h4_le : 4 ≤ n := hn ▸ hconn.add_one_le_natCard
    rcases eq_or_lt_of_le h4_le with rfl | h5_le_lt
    · exact .inr (.inl (iso_completeGraph_fin4_of_natCard_eq_four hconn hn))
    · have h5_le : 5 ≤ Nat.card V := by omega
      have hIndep : G.IsIndepSet (degThreeSet G) :=
        isIndepSet_degThreeSet_of_five_le_natCard hconn hcyc h5_le
      by_cases hInj : Set.InjOn G.neighborSet (degThreeSet G)
      · exact .inl (fifteen_mul_natCard_le_eight_mul_edges_of_injOn hconn hcyc hIndep hInj)
      · simp only [Set.InjOn, not_forall] at hInj
        obtain ⟨u, hu, v, _, hN, huv⟩ := hInj
        rcases eq_or_lt_of_le (show 5 ≤ n by omega) with rfl | h6_lt
        · exact .inr (.inr (iso_k5MinusEdge_of_natCard_eq_five_of_eq_neighborSet
            hcyc hn hu huv hN))
        · let G' := G.induce ({u}ᶜ : Set V)
          have hcard' : Nat.card ↑({u}ᶜ : Set V) + 1 = n :=
            (natCard_compl_singleton_add_one u).trans hn
          have hconn' : G'.IsVertexConnected 3 :=
            isVertexConnected_three_induce_compl_singleton_of_eq_neighborSet hconn hcyc hu huv hN
          have hcyc' : ∀ w : ↑({u}ᶜ : Set V), ¬ (G'.induce (G'.neighborSet w)).IsAcyclic :=
            not_isAcyclic_neighborSet_induce_compl_singleton_of_eq_neighborSet hcyc hu huv hN
          have hedges : G.edgeSet.ncard = G'.edgeSet.ncard + 3 :=
            ncard_edgeSet_eq_induce_compl_singleton_add_three hu
          rcases ih (n - 1) (by omega) G' (by omega) hconn' hcyc' with
            hbound' | ⟨⟨ek4⟩⟩ | ⟨⟨ek5⟩⟩
          · left
            omega
          · have hk4_card : Nat.card ↑({u}ᶜ : Set V) = 4 := by
              rw [Nat.card_congr ek4.toEquiv, Nat.card_fin]
            omega
          · left
            have hk5_card : Nat.card ↑({u}ᶜ : Set V) = 5 := by
              rw [Nat.card_congr ek5.toEquiv, Nat.card_fin]
            have hk5_edges : G'.edgeSet.ncard = 9 := by
              rw [ncard_edgeSet_congr ek5, ncard_edgeSet_k5MinusEdge]
            omega

/-- Every finite `3`-vertex-connected simple graph whose open neighborhoods each contain a cycle
either satisfies `15 * Nat.card V ≤ 8 * G.edgeSet.ncard`, is isomorphic to $K_4$
(`⊤ : SimpleGraph (Fin 4)`), or is isomorphic to $K_5 - e$ (`k5MinusEdge`). -/
theorem fifteen_mul_natCard_le_or_iso_k4_or_iso_k5MinusEdge {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 3)
    (hcyc : ∀ v : V, ∃ (u : G.neighborSet v)
      (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle) :
    15 * Nat.card V ≤ 8 * G.edgeSet.ncard ∨
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) ∨
      Nonempty (G ≃g k5MinusEdge) :=
  trichotomy_aux (Nat.card V) G rfl hconn
    (fun v ↦ not_isAcyclic_iff_exists_isCycle.mpr (hcyc v))

/-- Rational-inequality form of the all-$n$ classification for finite `3`-vertex-connected simple
graphs whose open neighborhoods each contain a cycle. -/
theorem ncard_edgeSet_ge_fifteen_eighths_or_iso_k4_or_iso_k5MinusEdge {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 3)
    (hcyc : ∀ v : V, ∃ (u : G.neighborSet v)
      (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle) :
    (15 / 8 : ℚ) * (Nat.card V : ℚ) ≤ (G.edgeSet.ncard : ℚ) ∨
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) ∨
      Nonempty (G ≃g k5MinusEdge) := by
  rcases fifteen_mul_natCard_le_or_iso_k4_or_iso_k5MinusEdge hconn hcyc with h | h | h
  · left
    have hq : (15 : ℚ) * (Nat.card V : ℚ) ≤ 8 * (G.edgeSet.ncard : ℚ) := by exact_mod_cast h
    linarith
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- Every finite `3`-vertex-connected simple graph not isomorphic to $K_4$ or $K_5 - e$ whose open
neighborhoods each contain a cycle satisfies `(15 / 8 : ℚ) * Nat.card V ≤ G.edgeSet.ncard`. -/
theorem ncard_edgeSet_ge_fifteen_eighths_of_not_iso {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 3)
    (hcyc : ∀ v : V, ∃ (u : G.neighborSet v)
      (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle)
    (hnotK4 : IsEmpty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    (hnotK5e : IsEmpty (G ≃g k5MinusEdge)) :
    (15 / 8 : ℚ) * (Nat.card V : ℚ) ≤ (G.edgeSet.ncard : ℚ) := by
  rcases ncard_edgeSet_ge_fifteen_eighths_or_iso_k4_or_iso_k5MinusEdge hconn hcyc with
    h | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact h
  · exact (hnotK4.false e).elim
  · exact (hnotK5e.false e).elim

/-- Every finite `3`-vertex-connected simple graph on at least `6` vertices whose open
neighborhoods are all non-acyclic satisfies `15 * Nat.card V ≤ 8 * G.edgeSet.ncard`. -/
theorem fifteen_mul_natCard_le_eight_mul_ncard_edgeSet_of_not_isAcyclic {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 3)
    (hcyc : ∀ v : V, ¬ (G.induce (G.neighborSet v)).IsAcyclic)
    (hcard : 6 ≤ Nat.card V) :
    15 * Nat.card V ≤ 8 * G.edgeSet.ncard := by
  rcases trichotomy_aux (Nat.card V) G rfl hconn hcyc with h | ⟨⟨ek4⟩⟩ | ⟨⟨ek5⟩⟩
  · exact h
  · have hc4 : Nat.card V = 4 := by rw [Nat.card_congr ek4.toEquiv, Nat.card_fin]
    omega
  · have hc5 : Nat.card V = 5 := by rw [Nat.card_congr ek5.toEquiv, Nat.card_fin]
    omega

/-- Every finite `3`-vertex-connected simple graph on at least `6` vertices whose open
neighborhoods each contain a cycle satisfies `15 * Nat.card V ≤ 8 * G.edgeSet.ncard`. -/
theorem fifteen_mul_natCard_le_eight_mul_ncard_edgeSet {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 3)
    (hcyc : ∀ v : V, ∃ (u : G.neighborSet v)
      (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle)
    (hcard : 6 ≤ Nat.card V) :
    15 * Nat.card V ≤ 8 * G.edgeSet.ncard :=
  fifteen_mul_natCard_le_eight_mul_ncard_edgeSet_of_not_isAcyclic hconn
    (fun v ↦ not_isAcyclic_iff_exists_isCycle.mpr (hcyc v)) hcard

/-- Every finite `3`-vertex-connected simple graph on at least `6` vertices whose open
neighborhoods each contain a cycle has at least `(15 / 8) * Nat.card V` edges (over `ℚ`). -/
theorem ncard_edgeSet_ge_fifteen_eighths_natCard {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 3)
    (hcyc : ∀ v : V, ∃ (u : G.neighborSet v)
      (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle)
    (hcard : 6 ≤ Nat.card V) :
    (15 / 8 : ℚ) * (Nat.card V : ℚ) ≤ (G.edgeSet.ncard : ℚ) := by
  have h := fifteen_mul_natCard_le_eight_mul_ncard_edgeSet hconn hcyc hcard
  have hq : (15 : ℚ) * (Nat.card V : ℚ) ≤ 8 * (G.edgeSet.ncard : ℚ) := by exact_mod_cast h
  linarith

/-- Real-valued edge-count lower bound `(15 / 8 : ℝ) * Nat.card V ≤ G.edgeSet.ncard` for any finite
`3`-vertex-connected simple graph on at least `6` vertices whose open neighborhoods each contain a
cycle. -/
theorem ncard_edgeSet_ge_fifteen_eighths_natCard_real {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.IsVertexConnected 3)
    (hcyc : ∀ v : V, ∃ (u : G.neighborSet v)
      (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle)
    (hcard : 6 ≤ Nat.card V) :
    (15 / 8 : ℝ) * (Nat.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
  have h := fifteen_mul_natCard_le_eight_mul_ncard_edgeSet hconn hcyc hcard
  have hr : (15 : ℝ) * (Nat.card V : ℝ) ≤ 8 * (G.edgeSet.ncard : ℝ) := by exact_mod_cast h
  linarith

/-- On a `Fintype` vertex carrier with decidable adjacency and at least `6` vertices, every
`3`-vertex-connected simple graph whose open neighborhoods each contain a cycle satisfies
`(15 / 8 : ℚ) * Fintype.card V ≤ #G.edgeFinset`. -/
theorem card_edgeFinset_ge_fifteen_eighths_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.IsVertexConnected 3)
    (hcyc : ∀ v : V, ∃ (u : G.neighborSet v)
      (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle)
    (hcard : 6 ≤ Fintype.card V) :
    (15 / 8 : ℚ) * (Fintype.card V : ℚ) ≤ (#G.edgeFinset : ℚ) := by
  have hcard' : 6 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
  have h := ncard_edgeSet_ge_fifteen_eighths_natCard hconn hcyc hcard'
  rwa [Nat.card_eq_fintype_card, ← coe_edgeFinset, Set.ncard_coe_finset] at h

/-- Real-valued edge-count lower bound `(15 / 8 : ℝ) * Fintype.card V ≤ #G.edgeFinset` for
`3`-vertex-connected simple graphs on at least `6` vertices whose open neighborhoods each contain
a cycle. -/
theorem card_edgeFinset_ge_fifteen_eighths_card_real {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.IsVertexConnected 3)
    (hcyc : ∀ v : V, ∃ (u : G.neighborSet v)
      (c : (G.induce (G.neighborSet v)).Walk u u), c.IsCycle)
    (hcard : 6 ≤ Fintype.card V) :
    (15 / 8 : ℝ) * (Fintype.card V : ℝ) ≤ (#G.edgeFinset : ℝ) := by
  have hcard' : 6 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
  have h := ncard_edgeSet_ge_fifteen_eighths_natCard_real hconn hcyc hcard'
  rwa [Nat.card_eq_fintype_card, ← coe_edgeFinset, Set.ncard_coe_finset] at h

end Papers.arxiv_2511_10717
