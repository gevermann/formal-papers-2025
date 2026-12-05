module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Vertex-Based Localization of Erdős-Gallai Theorems for Paths and Cycles", arXiv:2504.01501,
   https://arxiv.org/abs/2504.01501. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Vertex-Based Localization of Erdos-Gallai Theorems for Paths and Cycles
Authors: Rajat Adak, L. Sunil Chandran
Source: arXiv:2504.01501, https://arxiv.org/abs/2504.01501
Copyright: Copyright (c) 2025 Rajat Adak, L. Sunil Chandran (retained under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
         https://creativecommons.org/licenses/by/4.0/
         Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: Provided "as is" without warranties or conditions of any kind
                     (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from arXiv:2504.01501.
Non-endorsement: The original authors and licensors do not endorse this adapted work.
-/

public import Papers.arxiv_2504_01501.Pivots
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Incident Edge Counts and Local Cycle Weight Bounds (Section 2.2.3)

This module formalizes the local edge-counting identities and inequalities of Section 2.2.3 of
Adak and Chandran (`arXiv:2504.01501`):

- `incidentEdges` (`E*(S)`): edges having at least one endpoint in `S`;
- `card_edgeFinset_eq_card_incidentEdges_add_induce` (Equation `eq:(8)`):
  `|E(G)| = |E*(S)| + |E(G \ S)|`;
- `two_mul_card_incidentEdges_eq_sum` (Equation `eq:1`):
  `2 * |E*(S)| = ∑ v ∈ S, (d(v) + |N(v) \ S|)`;
- `card_extNeighbors_le` (Equation `eq:2` and `c = l + s`):
  `|S_v| ≤ c(v) - |L(G, P, v₀)|`, with equality characterization;
- `degree_le_card_terminalSet` (Equation `eq:3` and `eq:9`):
  `d(v) ≤ |L(G, P, v₀)|`, with equality characterization;
- `two_mul_card_incidentEdges_extTerminalSet_le` (Equation `eq:4`):
  `2 * |E*(L*)| ≤ ∑ v ∈ L*, c(v)` and its equality characterization;
- `start_not_mem_extTerminalSet`: `v₀ ∉ L*(G, P, v₀)` whenever `2 ≤ P.length`.
-/

namespace Papers.arxiv_2504_01501

open SimpleGraph Finset

@[expose] public section

section IncidentEdgesAndLocalBound

variable {V : Type*}

/-- The finset `E*(S)` of edges of `G` having at least one endpoint in `S`. -/
noncomputable def incidentEdges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦ ∃ v ∈ S, v ∈ e

/-- Membership characterization of `incidentEdges G S`. -/
theorem mem_incidentEdges_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (e : Sym2 V) :
    e ∈ incidentEdges G S ↔ e ∈ G.edgeFinset ∧ ∃ v ∈ S, v ∈ e := by
  classical
  simp [incidentEdges]

/-- Edge partition of `G.edgeFinset` into `incidentEdges G S` and edges inside `Sᶜ`. -/
theorem card_edgeFinset_eq_card_incidentEdges_add_induce [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.edgeFinset.card =
      (incidentEdges G S).card + (G.induce {v : V | v ∉ S}).edgeFinset.card := by
  classical
  let T : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ¬ ∃ v ∈ S, v ∈ e
  have hT_eq : T = G.edgeFinset \ incidentEdges G S := by
    ext e
    simp only [T, incidentEdges, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h ↦ ⟨h.1, fun h' ↦ h.2 h'.2⟩, fun h ↦ ⟨h.1, fun h' ↦ h.2 ⟨h.1, h'⟩⟩⟩
  have hsub_inc : incidentEdges G S ⊆ G.edgeFinset := by
    intro e he
    simp only [incidentEdges, Finset.mem_filter] at he
    exact he.1
  have hpart : G.edgeFinset.card = (incidentEdges G S).card + T.card := by
    rw [hT_eq, Nat.add_comm]
    exact (Finset.card_sdiff_add_card_eq_card hsub_inc).symm
  rw [hpart]
  congr 1
  refine (Finset.card_bij
    (fun (e : Sym2 {v : V | v ∉ S}) (_ : e ∈ (G.induce {v : V | v ∉ S}).edgeFinset) ↦
      e.map Subtype.val)
    ?_ ?_ ?_).symm
  · intro e he
    simp only [mem_edgeFinset] at he
    simp only [T, Finset.mem_filter, mem_edgeFinset, Sym2.mem_map]
    refine ⟨?_, ?_⟩
    · induction e using Sym2.ind with
      | _ a b => exact he
    · rintro ⟨v, hvS, x, _, rfl⟩
      exact x.2 hvS
  · intro e₁ _ e₂ _ hmap
    exact Sym2.map.injective Subtype.val_injective hmap
  · intro e he
    simp only [T, Finset.mem_filter, mem_edgeFinset] at he
    obtain ⟨hedge, hnot⟩ := he
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ∉ S := fun haS ↦ hnot ⟨a, haS, Sym2.mem_mk_left a b⟩
      have hb : b ∉ S := fun hbS ↦ hnot ⟨b, hbS, Sym2.mem_mk_right a b⟩
      refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
      simpa [mem_edgeFinset] using hedge

/-- Doubled handshake identity for incident edges: for any `S : Finset V`,
`2 * |E*(S)| = ∑ v ∈ S, (d(v) + |N(v) \ S|)`. -/
theorem two_mul_card_incidentEdges_eq_sum [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (incidentEdges G S).card =
      ∑ v ∈ S, (G.degree v + (G.neighborFinset v \ S).card) := by
  classical
  have hhand_G : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hhand_H : ∑ x : {v : V | v ∉ S}, (G.induce {v : V | v ∉ S}).degree x =
      2 * (G.induce {v : V | v ∉ S}).edgeFinset.card :=
    (G.induce {v : V | v ∉ S}).sum_degrees_eq_twice_card_edges
  have hsplit_deg : ∑ v : V, G.degree v =
      (∑ v ∈ S, G.degree v) + ∑ v ∈ Finset.univ \ S, G.degree v := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), Nat.add_comm]
  have hdeg_outside : ∑ v ∈ Finset.univ \ S, G.degree v =
      (∑ x : {v : V | v ∉ S}, (G.induce {v : V | v ∉ S}).degree x) +
        ∑ v ∈ Finset.univ \ S, (G.neighborFinset v ∩ S).card := by
    have hbij : ∑ x : {v : V | v ∉ S}, (G.induce {v : V | v ∉ S}).degree x =
        ∑ v ∈ Finset.univ \ S, (G.neighborFinset v \ S).card := by
      refine Finset.sum_bij
        (fun (x : {v : V | v ∉ S}) (_ : x ∈ Finset.univ) ↦ (x : V))
        (fun x _ ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, (Finset.mem_sdiff.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ ↦ ?_)
      simp only [degree, neighborFinset]
      refine Finset.card_bij
        (fun (y : {v : V | v ∉ S}) (_ : y ∈ (G.induce {v : V | v ∉ S}).neighborFinset x) ↦ (y : V))
        (fun y hy ↦ by
          simp only [Set.mem_toFinset, mem_neighborSet, comap_adj, Function.Embedding.coe_subtype]
            at hy
          simp only [Finset.mem_sdiff, Set.mem_toFinset, mem_neighborSet]
          exact ⟨hy, y.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ by
          simp only [Finset.mem_sdiff, Set.mem_toFinset, mem_neighborSet] at hy
          exact ⟨⟨y, hy.2⟩, by
            simp only [Set.mem_toFinset, mem_neighborSet, comap_adj, Function.Embedding.coe_subtype]
            exact hy.1, rfl⟩)
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hpart_nb : (G.neighborFinset v ∩ S).card + (G.neighborFinset v \ S).card =
        (G.neighborFinset v).card :=
      Finset.card_inter_add_card_sdiff (G.neighborFinset v) S
    rw [← G.card_neighborFinset_eq_degree, ← hpart_nb, Nat.add_comm]
  have hcross : ∑ v ∈ Finset.univ \ S, (G.neighborFinset v ∩ S).card =
      ∑ v ∈ S, (G.neighborFinset v \ S).card := by
    have h1 : ∀ v ∈ Finset.univ \ S,
        (G.neighborFinset v ∩ S).card = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
      intro v _
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext w
      simp [mem_neighborFinset, and_comm]
    have h2 : ∀ w ∈ S,
        (G.neighborFinset w \ S).card = ∑ v ∈ Finset.univ \ S, if G.Adj v w then 1 else 0 := by
      intro w _
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext v
      simp [mem_neighborFinset, G.adj_comm, and_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  have hpart_E := card_edgeFinset_eq_card_incidentEdges_add_induce G S
  rw [Finset.sum_add_distrib]
  omega

/-- For all `v ∈ L*(G, P, v₀)` and `Q ∈ 𝒯_v`, `|S_v| ≤ c(v) - |L(G, P, v₀)|`, with equality if and
only if every vertex in `Back*(Q)` is either adjacent to `v` or in `L*(G, P, v₀)`. -/
theorem card_extNeighbors_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ : V} {P : List V} (hP : IsLongestStartPath G v₀ P)
    (hP2 : 2 ≤ P.length) {v : V} (hv : v ∈ extTerminalSet G P) {Q : List V}
    (hQ : isTerminalPath G P v Q) :
    (extNeighbors G P v).card ≤ vertexCycleWeight G v - (terminalSet G P).card ∧
      ((extNeighbors G P v).card = vertexCycleWeight G v - (terminalSet G P).card ↔
        ∀ x ∈ backStarList G P v Q, G.Adj v x ∨ x ∈ extTerminalSet G P) := by
  classical
  obtain ⟨hQ_long, hlen_Q, _⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
  have hbackStar_nodup : (backStarList G P v Q).Nodup :=
    hQ_long.1.2.1.sublist (List.drop_sublist _ Q)
  have hbackStar_card : (backStarList G P v Q).toFinset.card = vertexCycleWeight G v := by
    rw [List.toFinset_card_of_nodup hbackStar_nodup]
    exact length_backStarList hP hP2 hv hQ
  have hinter_eq : extTerminalSet G P ∩ (backStarList G P v Q).toFinset =
      extTerminalSet G P ∩ (backList G P v Q).toFinset := by
    rw [backStarList_eq_cons hP hP2 hv hQ, List.toFinset_cons]
    have hpiv_not_ext : pivotVertex G P v Q ∉ extTerminalSet G P := by
      have hdisj := disjoint_extTerminalSet_frontStar hP hP2 hv hQ
      intro hmem
      apply Finset.disjoint_left.mp hdisj hmem
      rw [frontStarList_eq_append hP hP2 hv hQ, List.toFinset_append, Finset.mem_union]
      exact Or.inr (List.mem_toFinset.mpr (by simp))
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    refine ⟨fun ⟨hx_ext, hx⟩ ↦ ⟨hx_ext, hx.resolve_left fun h ↦ hpiv_not_ext (h ▸ hx_ext)⟩,
      fun ⟨hx_ext, hx⟩ ↦ ⟨hx_ext, Or.inr hx⟩⟩
  have hinter_card : (extTerminalSet G P ∩ (backStarList G P v Q).toFinset).card =
      (terminalSet G P).card := by
    rw [hinter_eq]
    exact card_extTerminalSet_inter_backList hP hP2 hv hQ
  have hsdiff_card :
      ((backStarList G P v Q).toFinset \ extTerminalSet G P).card =
        vertexCycleWeight G v - (terminalSet G P).card := by
    have hpart := Finset.card_sdiff_add_card_inter
      (backStarList G P v Q).toFinset (extTerminalSet G P)
    rw [Finset.inter_comm, hinter_card, hbackStar_card] at hpart
    omega
  have hsub : extNeighbors G P v ⊆ (backStarList G P v Q).toFinset \ extTerminalSet G P := by
    rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv]
    intro x hx
    simp only [Finset.mem_sdiff, mem_neighborFinset, List.mem_toFinset] at hx ⊢
    exact ⟨mem_backStarList_of_adj hP hP2 hv hQ hx.1, hx.2⟩
  rw [← hsdiff_card]
  refine ⟨Finset.card_le_card hsub, ?_⟩
  constructor
  · intro hcard x hx_bs
    have heq : extNeighbors G P v = (backStarList G P v Q).toFinset \ extTerminalSet G P :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    by_cases hx_ext : x ∈ extTerminalSet G P
    · exact Or.inr hx_ext
    · left
      have hx_mem : x ∈ extNeighbors G P v := by
        rw [heq, Finset.mem_sdiff, List.mem_toFinset]
        exact ⟨hx_bs, hx_ext⟩
      rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv, Finset.mem_sdiff,
        mem_neighborFinset] at hx_mem
      exact hx_mem.1
  · intro hall
    have heq : extNeighbors G P v = (backStarList G P v Q).toFinset \ extTerminalSet G P := by
      apply Finset.Subset.antisymm hsub
      rw [← sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv]
      intro x hx
      simp only [Finset.mem_sdiff, List.mem_toFinset, mem_neighborFinset] at hx ⊢
      exact ⟨(hall x hx.1).resolve_right hx.2, hx.2⟩
    rw [heq]

/-- If `Q` is transform-reachable from `P`, then for every index `m < Q.length - 1` such that the
endpoint of `Q` is adjacent to `Q[m]`, the successor `Q[m + 1]` belongs to `terminalSet G P`. -/
theorem getElem_succ_mem_terminalSet_of_adj [Fintype V] {G : SimpleGraph V} {v₀ : V}
    {P : List V} (hP : IsLongestStartPath G v₀ P) {Q : List V} (htr : TransformRel G P Q)
    {m : ℕ} (hm : m + 1 < Q.length) (hadj : G.Adj (Q[Q.length - 1]'(by omega)) (Q[m]'(by omega))) :
    Q[m + 1]'hm ∈ terminalSet G P := by
  classical
  have hQ_long := htr.isLongestStartPath hP
  rw [mem_terminalSet_iff]
  by_cases hm_last : m + 1 = Q.length - 1
  · refine ⟨Q, htr, ?_⟩
    have h1 := List.getLast?_eq_some_getLast hQ_long.1.1
    rw [List.getLast_eq_getElem hQ_long.1.1] at h1
    rw [h1]
    congr 2
    exact hm_last.symm
  · have hj : m + 2 < Q.length := by omega
    let Q' := simpleTransformList Q m
    have hstep : IsSimpleTransform G Q Q' := ⟨hQ_long.1, m, hj, hadj, rfl⟩
    refine ⟨Q', htr.trans (Relation.ReflTransGen.single hstep), ?_⟩
    have hQ'_ne : Q' ≠ [] := (isGraphPath_simpleTransformList hQ_long.1 hj hadj).1
    rw [List.getLast?_eq_some_getLast hQ'_ne, Option.some.injEq, List.getLast_eq_getElem hQ'_ne]
    simp only [Q', simpleTransformList_def]
    rw [List.getElem_append_right (by
      simp only [List.length_append, List.length_take, List.length_reverse, List.length_drop,
        Nat.min_eq_left (by omega : m + 1 ≤ Q.length)]
      omega)]
    simp only [List.length_append, List.length_take, Nat.min_eq_left (by omega : m + 1 ≤ Q.length),
      List.getElem_reverse, List.length_reverse, List.length_drop, List.getElem_drop]
    congr 1
    omega

/-- For all `v ∈ L*(G, P, v₀)` and `Q ∈ 𝒯_v`, `d(v) ≤ |L(G, P, v₀)|`, with equality if and only if
for every vertex `y ∈ L*(G, P, v₀) ∩ V(Back(Q))` (at index `m + 1`), its predecessor `Q[m]` is
adjacent to `v`. -/
theorem degree_le_card_terminalSet [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ : V} {P : List V} (hP : IsLongestStartPath G v₀ P)
    (hP2 : 2 ≤ P.length) {v : V} (hv : v ∈ extTerminalSet G P) {Q : List V}
    (hQ : isTerminalPath G P v Q) :
    G.degree v ≤ (terminalSet G P).card ∧
      (G.degree v = (terminalSet G P).card ↔
        ∀ (m : ℕ) (hm : m + 1 < Q.length),
          Q[m + 1]'hm ∈ extTerminalSet G P ∩ (backList G P v Q).toFinset →
            G.Adj v (Q[m]'(by omega))) := by
  classical
  obtain ⟨hQ_long, hlen_Q, hlast_Q⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
  have hv_last : Q[Q.length - 1]'(by omega) = v := by
    rw [← List.getLast_eq_getElem hQ_long.1.1]
    have := List.getLast?_eq_some_getLast hQ_long.1.1
    rw [hlast_Q, Option.some.injEq] at this
    exact this.symm
  have hsucc_mem : ∀ x ∈ G.neighborFinset v,
      ∃ (m : ℕ) (hm : m + 1 < Q.length),
        Q[m]'(by omega) = x ∧ Q[m + 1]'hm ∈ extTerminalSet G P ∩ (backList G P v Q).toFinset := by
    intro x hx
    rw [mem_neighborFinset] at hx
    have hx_bs : x ∈ backStarList G P v Q := mem_backStarList_of_adj hP hP2 hv hQ hx
    rw [backStarList_def, List.mem_iff_getElem] at hx_bs
    obtain ⟨d, hd_lt, hd_eq⟩ := hx_bs
    simp only [List.length_drop] at hd_lt
    rw [List.getElem_drop] at hd_eq
    let m := pivotIndex G P v + d
    have hm_lt : m < Q.length := by omega
    have hm_ne_last : m ≠ Q.length - 1 := by
      intro heq
      have hxv : x = v := by
        rw [← hd_eq]
        convert hv_last using 2
      exact G.loopless.irrefl v (hxv ▸ hx)
    have hm1_lt : m + 1 < Q.length := by omega
    have hQm1_back : Q[m + 1]'hm1_lt ∈ backList G P v Q := by
      rw [backList_def, List.mem_iff_getElem]
      refine ⟨d, by simp only [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop]
      congr 1
      omega
    have hQm1_ext : Q[m + 1]'hm1_lt ∈ extTerminalSet G P := by
      rcases hQ with ⟨hvL, htr, hlast⟩ | ⟨hv0, Q₀, htr, hlast₀, hQ_eq⟩
      · apply Finset.mem_union_left
        have hadj' : G.Adj (Q[Q.length - 1]'(by omega)) (Q[m]'(by omega)) := by
          rw [hv_last, hd_eq]; exact hx
        exact getElem_succ_mem_terminalSet_of_adj hP htr hm1_lt hadj'
      · obtain ⟨htwL, hnb⟩ := twinVertex_spec hv0
        have hlen₀ : Q₀.length = P.length := htr.length_eq
        have hQ₀_long := htr.isLongestStartPath hP
        have htw_last : Q₀[Q₀.length - 1]'(by omega) = twinVertex G P v := by
          rw [← List.getLast_eq_getElem hQ₀_long.1.1]
          have := List.getLast?_eq_some_getLast hQ₀_long.1.1
          rw [hlast₀, Option.some.injEq] at this
          exact this.symm
        by_cases hm1_end : m + 1 = Q.length - 1
        · have hQm1_v : Q[m + 1]'hm1_lt = v := by
            convert hv_last using 2
          rw [hQm1_v]
          exact Finset.mem_union_right _ hv0
        · apply Finset.mem_union_left
          have hm1_Q₀ : m + 1 < Q₀.length := by omega
          have hQm_eq : Q[m]'(by omega) = Q₀[m]'(by omega) := by
            simp only [hQ_eq]
            rw [List.getElem_append_left (by simp [hlen₀]; omega), List.getElem_dropLast]
          have hQm1_eq : Q[m + 1]'hm1_lt = Q₀[m + 1]'hm1_Q₀ := by
            simp only [hQ_eq]
            rw [List.getElem_append_left (by simp [hlen₀]; omega), List.getElem_dropLast]
          rw [hQm1_eq]
          have hadj_tw : G.Adj (Q₀[Q₀.length - 1]'(by omega)) (Q₀[m]'(by omega)) := by
            rw [htw_last, ← hQm_eq, hd_eq]
            have hmem : x ∈ G.neighborSet v := hx
            rw [hnb] at hmem
            exact hmem
          exact getElem_succ_mem_terminalSet_of_adj hP htr hm1_Q₀ hadj_tw
    exact ⟨m, hm1_lt, hd_eq, Finset.mem_inter.mpr ⟨hQm1_ext, List.mem_toFinset.mpr hQm1_back⟩⟩
  let T := extTerminalSet G P ∩ (backList G P v Q).toFinset
  have hT_card : T.card = (terminalSet G P).card := card_extTerminalSet_inter_backList hP hP2 hv hQ
  let f : V → V := fun x ↦
    if hx : x ∈ G.neighborFinset v then
      Q[(hsucc_mem x hx).choose + 1]'(hsucc_mem x hx).choose_spec.choose
    else x
  have hf_mem : Set.MapsTo f (G.neighborFinset v) T := by
    intro x hx
    simp only [Finset.mem_coe] at hx ⊢
    simp only [f, hx, ↓reduceDIte]
    exact (hsucc_mem x hx).choose_spec.choose_spec.2
  have hf_inj : Set.InjOn f (G.neighborFinset v) := by
    intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_coe] at hx₁ hx₂
    simp only [f, hx₁, hx₂, ↓reduceDIte] at heq
    have h1 := (hsucc_mem x₁ hx₁).choose_spec
    have h2 := (hsucc_mem x₂ hx₂).choose_spec
    have hidx := (List.nodup_iff_injective_getElem.mp hQ_long.1.2.1)
      (a₁ := ⟨(hsucc_mem x₁ hx₁).choose + 1, h1.choose⟩)
      (a₂ := ⟨(hsucc_mem x₂ hx₂).choose + 1, h2.choose⟩)
      (by simpa using heq)
    have hmeq : (hsucc_mem x₁ hx₁).choose = (hsucc_mem x₂ hx₂).choose := by
      have := Fin.mk.inj hidx
      omega
    rw [← h1.choose_spec.1, ← h2.choose_spec.1]
    congr 1
  rw [← G.card_neighborFinset_eq_degree, ← hT_card]
  refine ⟨Finset.card_le_card_of_injOn f hf_mem hf_inj, ?_⟩
  constructor
  · intro hcard m hm hyT
    have himg_eq : (G.neighborFinset v).image f = T :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hf_mem)
        (by rw [Finset.card_image_of_injOn hf_inj]; omega)
    change Q[m + 1]'hm ∈ T at hyT
    rw [← himg_eq, Finset.mem_image] at hyT
    obtain ⟨x, hx_nb, hx_img⟩ := hyT
    simp only [f, hx_nb, ↓reduceDIte] at hx_img
    have h1 := (hsucc_mem x hx_nb).choose_spec
    have hidx := (List.nodup_iff_injective_getElem.mp hQ_long.1.2.1)
      (a₁ := ⟨(hsucc_mem x hx_nb).choose + 1, h1.choose⟩)
      (a₂ := ⟨m + 1, hm⟩)
      (by simpa using hx_img)
    have hmeq : (hsucc_mem x hx_nb).choose = m := by
      have := Fin.mk.inj hidx
      omega
    have hQm_eq : Q[m]'(by omega) = x := by
      have hcongr : Q[m]'(by omega) = Q[(hsucc_mem x hx_nb).choose]'(by omega) := by
        congr 1
        exact hmeq.symm
      exact hcongr.trans h1.choose_spec.1
    rw [hQm_eq]
    simpa [mem_neighborFinset] using hx_nb
  · intro hall
    apply le_antisymm (Finset.card_le_card_of_injOn f hf_mem hf_inj)
    have hsub : T ⊆ (G.neighborFinset v).image f := by
      intro y hyT
      have hy_back : y ∈ backList G P v Q := List.mem_toFinset.mp (Finset.mem_inter.mp hyT).2
      rw [backList_def, List.mem_iff_getElem] at hy_back
      obtain ⟨d, hd_lt, hd_eq⟩ := hy_back
      simp only [List.length_drop] at hd_lt
      rw [List.getElem_drop] at hd_eq
      let m := pivotIndex G P v + d
      have hm1_lt : m + 1 < Q.length := by omega
      have hQm1_eq : Q[m + 1]'hm1_lt = y := by
        rw [← hd_eq]
        congr 1
        omega
      have hadj_m : G.Adj v (Q[m]'(by omega)) := hall m hm1_lt (hQm1_eq.symm ▸ hyT)
      have hQm_nb : Q[m]'(by omega) ∈ G.neighborFinset v := by
        simpa [mem_neighborFinset] using hadj_m
      rw [Finset.mem_image]
      refine ⟨Q[m]'(by omega), hQm_nb, ?_⟩
      simp only [f, hQm_nb, ↓reduceDIte]
      have h1 := (hsucc_mem _ hQm_nb).choose_spec
      have h1_lt : (hsucc_mem _ hQm_nb).choose + 1 < Q.length := h1.choose
      have hidx := (List.nodup_iff_injective_getElem.mp hQ_long.1.2.1)
        (a₁ := ⟨(hsucc_mem _ hQm_nb).choose, by omega⟩)
        (a₂ := ⟨m, by omega⟩)
        (by simpa using h1.choose_spec.1)
      have hmeq : (hsucc_mem _ hQm_nb).choose = m := Fin.mk.inj hidx
      rw [← hQm1_eq]
      congr 1
      omega
    calc T.card ≤ ((G.neighborFinset v).image f).card := Finset.card_le_card hsub
      _ ≤ (G.neighborFinset v).card := Finset.card_image_le

/-- Single-step incident edge bound: `2 * |E*(L*)| ≤ ∑ v ∈ L*, c(v)`, with equality if and only
if `c(v) = |L(G, P, v₀)| + |S_v|` and `d(v) = |L(G, P, v₀)|` hold for every
`v ∈ L*(G, P, v₀)`. -/
theorem two_mul_card_incidentEdges_extTerminalSet_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V} {P : List V}
    (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length) :
    2 * (incidentEdges G (extTerminalSet G P)).card ≤
      ∑ v ∈ extTerminalSet G P, vertexCycleWeight G v ∧
    (2 * (incidentEdges G (extTerminalSet G P)).card =
        ∑ v ∈ extTerminalSet G P, vertexCycleWeight G v ↔
      ∀ v ∈ extTerminalSet G P,
        vertexCycleWeight G v = (terminalSet G P).card + (extNeighbors G P v).card ∧
          G.degree v = (terminalSet G P).card) := by
  classical
  have hterm : ∀ v ∈ extTerminalSet G P,
      G.degree v + (G.neighborFinset v \ extTerminalSet G P).card ≤ vertexCycleWeight G v ∧
        (G.degree v + (G.neighborFinset v \ extTerminalSet G P).card = vertexCycleWeight G v ↔
          vertexCycleWeight G v = (terminalSet G P).card + (extNeighbors G P v).card ∧
            G.degree v = (terminalSet G P).card) := by
    intro v hv
    obtain ⟨Q, hQ⟩ := exists_isTerminalPath hv
    rw [sdiff_extTerminalSet_eq_extNeighbors hP hP2 hv]
    have h2 := (card_extNeighbors_le hP hP2 hv hQ).1
    have h3 := (degree_le_card_terminalSet hP hP2 hv hQ).1
    have hL_le : (terminalSet G P).card ≤ vertexCycleWeight G v := by
      calc (terminalSet G P).card
          = (extTerminalSet G P ∩ (backList G P v Q).toFinset).card :=
            (card_extTerminalSet_inter_backList hP hP2 hv hQ).symm
        _ ≤ (backList G P v Q).toFinset.card := Finset.card_le_card Finset.inter_subset_right
        _ ≤ (backList G P v Q).length := List.toFinset_card_le _
        _ = vertexCycleWeight G v - 1 := length_backList hP hP2 hv hQ
        _ ≤ vertexCycleWeight G v := Nat.sub_le _ _
    refine ⟨by omega, ?_⟩
    constructor
    · intro heq
      exact ⟨by omega, by omega⟩
    · rintro ⟨hc, hd⟩
      omega
  rw [two_mul_card_incidentEdges_eq_sum]
  refine ⟨Finset.sum_le_sum fun v hv ↦ (hterm v hv).1, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le fun v hv ↦ (hterm v hv).1]
  refine ⟨fun h v hv ↦ ((hterm v hv).2).mp (h v hv), fun h v hv ↦ ((hterm v hv).2).mpr (h v hv)⟩

/-- The starting vertex `v₀` never belongs to `extTerminalSet G P` when `2 ≤ P.length`. -/
theorem start_not_mem_extTerminalSet [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    {P : List V} (hP : IsLongestStartPath G v₀ P) (hP2 : 2 ≤ P.length) :
    v₀ ∉ extTerminalSet G P := by
  intro hv₀
  obtain ⟨Q, hQ⟩ := exists_isTerminalPath hv₀
  obtain ⟨hQ_long, hlen_Q, hlast_Q⟩ := isLongestStartPath_of_isTerminalPath hP hP2 hQ
  have h0 : Q[0]'(by omega) = v₀ := by
    rw [← List.head_eq_getElem hQ_long.1.1]
    exact Option.some.inj ((List.head?_eq_some_head hQ_long.1.1).symm.trans hQ_long.2.1)
  have hlast : Q[Q.length - 1]'(by omega) = v₀ := by
    rw [← List.getLast_eq_getElem hQ_long.1.1]
    have := List.getLast?_eq_some_getLast hQ_long.1.1
    rw [hlast_Q, Option.some.injEq] at this
    exact this.symm
  have hidx := (List.nodup_iff_injective_getElem.mp hQ_long.1.2.1)
    (a₁ := ⟨0, by omega⟩) (a₂ := ⟨Q.length - 1, by omega⟩) (by simpa using h0.trans hlast.symm)
  have hfin := Fin.mk.inj hidx
  omega

end IncidentEdgesAndLocalBound

end

end Papers.arxiv_2504_01501
