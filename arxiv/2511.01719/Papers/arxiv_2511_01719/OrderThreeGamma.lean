module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Garrison Koch and Darren Narayan,
"Maximal bipartite graphs with a unique minimum dominating set", arXiv:2511.01719 (v1),
https://arxiv.org/abs/2511.01719v1. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2511_01719.Bound
public import PaperLib.Combinatorics.Domination.Unique

/-!
# Bipartite Unique-Domination Edge Bound for Order $n = 3\gamma$

Formalization of Section 2.3 (`\label{sect:n3g}`, Theorem 12 `\label{thm:n=3g}`) of Garrison Koch
and Darren Narayan, *Maximal bipartite graphs with a unique minimum dominating set*
(`arXiv:2511.01719v1`, `PaperDraft.tex`): every finite bipartite
graph $G$ without isolated vertices, with a unique minimum dominating set $D$ of size $\gamma$
and order $|V(G)| = 3\gamma$, satisfies
$$|E(G)| \le 2\gamma + 2\lceil\gamma/2\rceil\lfloor\gamma/2\rfloor = m(3\gamma, \gamma).$$

## Main declarations

All declarations reside in `namespace Papers.arxiv_2511_01719`:

- **Exterior private-neighbor packet partition**:
  `card_extPrivateNeighborFinset_eq_two_of_card_eq_three_mul`,
  `biUnion_insert_extPrivateNeighborFinset_eq_univ`.
- **Balanced-split arithmetic bound**:
  `mul_le_ceilHalf_mul_div_two`.
- **Main theorem (`n = 3γ` bipartite edge bound)**:
  `edgeSet_ncard_le_of_isBipartite_of_hasUniqueMinDominatingSet_of_card_eq_three_mul`,
  `edgeSet_ncard_le_bipartiteDomBound_of_card_eq_three_mul`,
  `edgeSet_ncard_le_of_isBipartite_of_hasUniqueMinDominatingSet_of_eq`,
  `edgeSet_ncard_le_bipartiteDomBound_of_eq`.

## Source correspondence

Corresponds to `PaperDraft.tex`, Section 2.3 (`\label{sect:n3g}`,
lines 678–1030):
- Theorem 12:
  `edgeSet_ncard_le_of_isBipartite_of_hasUniqueMinDominatingSet_of_card_eq_three_mul`,
  `edgeSet_ncard_le_bipartiteDomBound_of_card_eq_three_mul`, and their explicit-$\gamma$ forms.

## Formalization Notes

Unlike Conjecture 1, Theorem 2, Theorem 4, Definition 6, Corollary 7, Lemma 8, the
$\gamma = 2$ theorem, and Theorem 13, the statement of Theorem 12 (`\label{thm:n=3g}`,
lines 680–682) omits the hypothesis that $G$ has no isolated vertices (even though its proof on
line 726 invokes Theorem 2 `\label{thm:2privateneighbs}`, which requires no isolated vertices).
Without excluding isolated vertices, the disjoint union $K_1 \sqcup B_{8,2}$ on
$(n, \gamma) = (9, 3)$ has $12 > 10 = m(9, 3)$ edges (formalized in
`Papers/arxiv_2511_01719/Errata.lean` as
`exists_bipartite_card_eq_three_mul_dominationNumber_gt_bound`). The formalized statements here
include the hypothesis `∀ v, ∃ u, G.Adj v u` explicitly.
-/

@[expose] public section

namespace Papers.arxiv_2511_01719

open SimpleGraph

/-! ### 1. Exterior Private-Neighbor Packet Partition -/

section PacketPartition

variable {V : Type*}

/-- The three-vertex packet `{d} ∪ epn_G(d, D)` associated to a dominator `d ∈ D`. -/
private noncomputable def domPacket [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) (d : V) : Finset V :=
  insert d (G.extPrivateNeighborFinset d D)

private lemma mem_domPacket [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) (d u : V) :
    u ∈ domPacket G D d ↔ u = d ∨ u ∈ G.extPrivateNeighborFinset d D := by
  simp [domPacket]

private lemma domPacket_pairwiseDisjoint [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) :
    (D : Set V).PairwiseDisjoint (domPacket G D) := by
  intro d₁ hd₁ d₂ hd₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_domPacket] at hu₁ hu₂
  rcases hu₁ with rfl | hu₁ <;> rcases hu₂ with rfl | hu₂
  · exact hne rfl
  · exact Finset.disjoint_left.mp (G.extPrivateNeighborFinset_disjoint_self d₂ D) hu₂ hd₁
  · exact Finset.disjoint_left.mp (G.extPrivateNeighborFinset_disjoint_self d₁ D) hu₁ hd₂
  · exact Finset.disjoint_left.mp (G.extPrivateNeighborFinset_disjoint_of_ne D hd₁ hne) hu₁ hu₂

private lemma card_domPacket [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) {d : V} (hd : d ∈ D) :
    (domPacket G D d).card = (G.extPrivateNeighborFinset d D).card + 1 := by
  have hnotMem : d ∉ G.extPrivateNeighborFinset d D := fun h ↦
    Finset.disjoint_left.mp (G.extPrivateNeighborFinset_disjoint_self d D) h hd
  exact Finset.card_insert_of_notMem hnotMem

/-- When `G` has no isolated vertices, a unique minimum dominating set `D`, and
`Fintype.card V = 3 * G.dominationNumber`, every vertex `d ∈ D` has exactly two exterior private
neighbors relative to `D`. -/
theorem card_extPrivateNeighborFinset_eq_two_of_card_eq_three_mul [Fintype V]
    {G : SimpleGraph V} {D : Finset V}
    (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hD : G.IsUniqueMinDominatingSet D)
    (hn : Fintype.card V = 3 * G.dominationNumber)
    {d : V} (hd : d ∈ D) :
    (G.extPrivateNeighborFinset d D).card = 2 := by
  classical
  have hge : ∀ x ∈ D, 3 ≤ (domPacket G D x).card := fun x hx ↦ by
    rw [card_domPacket G D hx]
    have h2 := two_le_card_extPrivateNeighborFinset_of_isUniqueMinDominatingSet hnoiso hD hx
    omega
  have hsum_eq : ∑ x ∈ D, (domPacket G D x).card = ∑ _x ∈ D, 3 := by
    refine le_antisymm ?_ (Finset.sum_le_sum hge)
    calc ∑ x ∈ D, (domPacket G D x).card
        = (D.biUnion (domPacket G D)).card :=
          (Finset.card_biUnion (domPacket_pairwiseDisjoint G D)).symm
      _ ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
      _ = 3 * D.card := by rw [Finset.card_univ, hn, hD.isMinDominatingSet.card_eq]
      _ = ∑ _x ∈ D, 3 := by simp [mul_comm]
  have hd_le : (domPacket G D d).card ≤ 3 := by
    by_contra hgt
    have hlt := Finset.sum_lt_sum hge ⟨d, hd, by omega⟩
    omega
  have hd_eq : (domPacket G D d).card = 3 := le_antisymm hd_le (hge d hd)
  rw [card_domPacket G D hd] at hd_eq
  omega

/-- Under the hypotheses of Theorem 12 (`|V| = 3γ`), the sets `{d} ∪ epn_G(d, D)` for `d ∈ D`
cover `V` (and hence partition `V`). -/
theorem biUnion_insert_extPrivateNeighborFinset_eq_univ [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : Finset V}
    (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hD : G.IsUniqueMinDominatingSet D)
    (hn : Fintype.card V = 3 * G.dominationNumber) :
    D.biUnion (fun d ↦ insert d (G.extPrivateNeighborFinset d D)) = Finset.univ := by
  refine Finset.eq_univ_of_card (D.biUnion (domPacket G D)) ?_
  rw [Finset.card_biUnion (domPacket_pairwiseDisjoint G D)]
  have h3 : ∀ d ∈ D, (domPacket G D d).card = 3 := fun d hd ↦ by
    rw [card_domPacket G D hd,
      card_extPrivateNeighborFinset_eq_two_of_card_eq_three_mul hnoiso hD hn hd]
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm,
    hD.isMinDominatingSet.card_eq, hn]

private lemma mem_biUnion_domPacket [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : Finset V}
    (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hD : G.IsUniqueMinDominatingSet D)
    (hn : Fintype.card V = 3 * G.dominationNumber) (v : V) :
    ∃ d ∈ D, v ∈ domPacket G D d := by
  have hv : v ∈ D.biUnion (domPacket G D) := by
    change v ∈ D.biUnion (fun d ↦ insert d (G.extPrivateNeighborFinset d D))
    rw [biUnion_insert_extPrivateNeighborFinset_eq_univ hnoiso hD hn]
    exact Finset.mem_univ v
  exact Finset.mem_biUnion.mp hv

private lemma exists_mem_extPrivateNeighborFinset_of_notMem [Fintype V]
    {G : SimpleGraph V} {D : Finset V}
    (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hD : G.IsUniqueMinDominatingSet D)
    (hn : Fintype.card V = 3 * G.dominationNumber) {v : V} (hv : v ∉ D) :
    ∃ d ∈ D, v ∈ G.extPrivateNeighborFinset d D := by
  classical
  obtain ⟨d, hd, hmem⟩ := mem_biUnion_domPacket hnoiso hD hn v
  rw [mem_domPacket] at hmem
  rcases hmem with rfl | hepn
  · exact absurd hd hv
  · exact ⟨d, hd, hepn⟩

end PacketPartition

/-! ### 2. Intra-Packet and Inter-Packet Ordered Adjacency Bounds -/

section PacketEdgeCounts

variable {V : Type*}

private lemma intra_domPacket_orderedAdj_eq_four [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V} (col : G.Coloring (Fin 2))
    {d : V} (hd : d ∈ D) (hcard2 : (G.extPrivateNeighborFinset d D).card = 2) :
    ∑ u ∈ domPacket G D d, ∑ v ∈ domPacket G D d, (if G.Adj u v then (1 : ℕ) else 0) = 4 := by
  obtain ⟨p₁, p₂, hpne, hepn⟩ := Finset.card_eq_two.mp hcard2
  have hp₁_mem : p₁ ∈ G.extPrivateNeighborFinset d D := by rw [hepn]; simp
  have hp₂_mem : p₂ ∈ G.extPrivateNeighborFinset d D := by rw [hepn]; simp
  have hp₁_spec := (G.mem_extPrivateNeighborFinset d D p₁).mp hp₁_mem
  have hp₂_spec := (G.mem_extPrivateNeighborFinset d D p₂).mp hp₂_mem
  have hdp₁ : d ≠ p₁ := fun h ↦ hp₁_spec.1 (h ▸ hd)
  have hdp₂ : d ≠ p₂ := fun h ↦ hp₂_spec.1 (h ▸ hd)
  have hp₁p₂_nadj : ¬ G.Adj p₁ p₂ := by
    intro hadj
    have hcd1 : col p₁ ≠ col d := col.valid hp₁_spec.2.1.symm
    have hcd2 : col p₂ ≠ col d := col.valid hp₂_spec.2.1.symm
    have hc12 : col p₁ ≠ col p₂ := col.valid hadj
    omega
  have hpack : domPacket G D d = insert d {p₁, p₂} := by
    rw [domPacket, hepn]
  have hd_not : d ∉ ({p₁, p₂} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hdp₁, hdp₂⟩
  have hrow : ∀ u : V,
      ∑ v ∈ insert d ({p₁, p₂} : Finset V), (if G.Adj u v then (1 : ℕ) else 0) =
        (if G.Adj u d then 1 else 0) +
          ((if G.Adj u p₁ then 1 else 0) + (if G.Adj u p₂ then 1 else 0)) := fun u ↦ by
    rw [Finset.sum_insert hd_not, Finset.sum_pair hpne]
  have hp₂p₁_nadj : ¬ G.Adj p₂ p₁ := fun h ↦ hp₁p₂_nadj h.symm
  rw [hpack, Finset.sum_insert hd_not, Finset.sum_pair hpne, hrow d, hrow p₁, hrow p₂]
  simp [hp₁_spec.2.1, hp₁_spec.2.1.symm, hp₂_spec.2.1, hp₂_spec.2.1.symm,
    hp₁p₂_nadj, hp₂p₁_nadj]

private lemma same_color_domPacket_orderedAdj_eq_zero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V} (col : G.Coloring (Fin 2))
    {d₁ d₂ : V} (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D) (hne : d₁ ≠ d₂) (hcol : col d₁ = col d₂) :
    ∑ u ∈ domPacket G D d₁, ∑ v ∈ domPacket G D d₂, (if G.Adj u v then (1 : ℕ) else 0) = 0 := by
  refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
  have hnadj : ¬ G.Adj u v := by
    intro hadj
    rw [mem_domPacket, mem_extPrivateNeighborFinset] at hu hv
    rcases hu with rfl | ⟨_, hu_adj, hu_uniq⟩ <;>
      rcases hv with rfl | ⟨_, hv_adj, hv_uniq⟩
    · exact col.valid hadj hcol
    · exact hv_uniq u hd₁ hne hadj
    · exact hu_uniq v hd₂ hne.symm hadj.symm
    · have hcu : col u ≠ col d₁ := col.valid hu_adj.symm
      have hcv : col v ≠ col d₂ := col.valid hv_adj.symm
      have hcuv : col u ≠ col v := col.valid hadj
      omega
  simp [hnadj]

private lemma mem_dom_of_pair_dominates_two_packets [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : Finset V}
    (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hD : G.IsUniqueMinDominatingSet D)
    (hn : Fintype.card V = 3 * G.dominationNumber)
    {x y u w : V} (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y)
    (huK : u ∈ domPacket G D x ∪ domPacket G D y)
    (hwK : w ∈ domPacket G D x ∪ domPacket G D y)
    (hcov : ∀ z ∈ domPacket G D x ∪ domPacket G D y,
      z = u ∨ z = w ∨ G.Adj z u ∨ G.Adj z w) :
    u ∈ D ∧ w ∈ D := by
  let K : Finset V := domPacket G D x ∪ domPacket G D y
  let D' : Finset V := (D \ {x, y}) ∪ {u, w}
  have hD'dom : G.IsDominatingSet (D' : Set V) := by
    intro z hzD'
    simp only [D', Finset.coe_union, Finset.coe_sdiff, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hzD'
    by_cases hzK : z ∈ K
    · rcases hcov z hzK with rfl | rfl | hzu | hzw
      · exact absurd rfl hzD'.2.1
      · exact absurd rfl hzD'.2.2
      · exact ⟨u, by simp [D'], hzu⟩
      · exact ⟨w, by simp [D'], hzw⟩
    · have hzD : z ∉ D := fun hz_in ↦ by
        have hzx : z ≠ x := fun h ↦ hzK (Finset.mem_union_left _
          ((mem_domPacket G D x z).mpr (Or.inl h)))
        have hzy : z ≠ y := fun h ↦ hzK (Finset.mem_union_right _
          ((mem_domPacket G D y z).mpr (Or.inl h)))
        exact hzD'.1 ⟨hz_in, hzx, hzy⟩
      obtain ⟨d, hdD, hzepn⟩ := exists_mem_extPrivateNeighborFinset_of_notMem hnoiso hD hn hzD
      have hdx : d ≠ x := fun h ↦ hzK (Finset.mem_union_left _
        ((mem_domPacket G D x z).mpr (Or.inr (h ▸ hzepn))))
      have hdy : d ≠ y := fun h ↦ hzK (Finset.mem_union_right _
        ((mem_domPacket G D y z).mpr (Or.inr (h ▸ hzepn))))
      have hdD' : d ∈ D' := by
        simp only [D', Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl ⟨hdD, by simp [hdx, hdy]⟩
      exact ⟨d, hdD', ((G.mem_extPrivateNeighborFinset d D z).mp hzepn).2.1.symm⟩
  have hsub_xy : ({x, y} : Finset V) ⊆ D := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard_sdiff : (D \ {x, y}).card = D.card - 2 := by
    rw [Finset.card_sdiff_of_subset hsub_xy, Finset.card_pair hxy]
  have hcard_D'_le : D'.card ≤ D.card := by
    have h2le : 2 ≤ D.card := by
      have := Finset.card_le_card hsub_xy
      rw [Finset.card_pair hxy] at this
      exact this
    calc D'.card ≤ (D \ {x, y}).card + ({u, w} : Finset V).card := Finset.card_union_le _ _
      _ ≤ (D.card - 2) + 2 := Nat.add_le_add (le_of_eq hcard_sdiff) Finset.card_le_two
      _ = D.card := Nat.sub_add_cancel h2le
  have hcard_D'_eq : D'.card = G.dominationNumber :=
    le_antisymm (hcard_D'_le.trans_eq hD.isMinDominatingSet.card_eq)
      (G.dominationNumber_le_of_isDominatingSet hD'dom)
  have hD'_eq : D' = D := hD.unique ⟨hD'dom, hcard_D'_eq⟩
  have huD' : u ∈ D' := by simp [D']
  have hwD' : w ∈ D' := by simp [D']
  exact ⟨hD'_eq ▸ huD', hD'_eq ▸ hwD'⟩

private lemma bool_five_edge_cap (p0 p11 p12 p21 p22 : Prop)
    [Decidable p0] [Decidable p11] [Decidable p12] [Decidable p21] [Decidable p22]
    (h11_22 : ¬ (p11 ∧ p22)) (h12_21 : ¬ (p12 ∧ p21))
    (h0_11_12 : ¬ (p0 ∧ p11 ∧ p12)) (h0_21_22 : ¬ (p0 ∧ p21 ∧ p22))
    (h0_11_21 : ¬ (p0 ∧ p11 ∧ p21)) (h0_12_22 : ¬ (p0 ∧ p12 ∧ p22)) :
    (if p0 then 1 else 0) + (if p11 then 1 else 0) + (if p12 then 1 else 0) +
      (if p21 then 1 else 0) + (if p22 then 1 else 0) ≤ 2 := by
  by_cases h0 : p0 <;> by_cases h11 : p11 <;> by_cases h12 : p12 <;>
    by_cases h21 : p21 <;> by_cases h22 : p22 <;> simp_all

private lemma opp_color_domPacket_orderedAdj_le_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V} (col : G.Coloring (Fin 2))
    (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hD : G.IsUniqueMinDominatingSet D)
    (hn : Fintype.card V = 3 * G.dominationNumber)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) (hx0 : col x = 0) (hy1 : col y = 1) :
    ∑ u ∈ domPacket G D x, ∑ v ∈ domPacket G D y, (if G.Adj u v then (1 : ℕ) else 0) ≤ 2 := by
  have hxy : x ≠ y := fun h ↦ by rw [h, hy1] at hx0; omega
  have hcard_x : (G.extPrivateNeighborFinset x D).card = 2 :=
    card_extPrivateNeighborFinset_eq_two_of_card_eq_three_mul hnoiso hD hn hx
  have hcard_y : (G.extPrivateNeighborFinset y D).card = 2 :=
    card_extPrivateNeighborFinset_eq_two_of_card_eq_three_mul hnoiso hD hn hy
  obtain ⟨b₁, b₂, hbne, hepn_x⟩ := Finset.card_eq_two.mp hcard_x
  obtain ⟨a₁, a₂, hane, hepn_y⟩ := Finset.card_eq_two.mp hcard_y
  have hb₁_mem : b₁ ∈ G.extPrivateNeighborFinset x D := by rw [hepn_x]; simp
  have hb₂_mem : b₂ ∈ G.extPrivateNeighborFinset x D := by rw [hepn_x]; simp
  have ha₁_mem : a₁ ∈ G.extPrivateNeighborFinset y D := by rw [hepn_y]; simp
  have ha₂_mem : a₂ ∈ G.extPrivateNeighborFinset y D := by rw [hepn_y]; simp
  have hb₁ := (G.mem_extPrivateNeighborFinset x D b₁).mp hb₁_mem
  have hb₂ := (G.mem_extPrivateNeighborFinset x D b₂).mp hb₂_mem
  have ha₁ := (G.mem_extPrivateNeighborFinset y D a₁).mp ha₁_mem
  have ha₂ := (G.mem_extPrivateNeighborFinset y D a₂).mp ha₂_mem
  have hxb₁ : x ≠ b₁ := fun h ↦ hb₁.1 (h ▸ hx)
  have hxb₂ : x ≠ b₂ := fun h ↦ hb₂.1 (h ▸ hx)
  have hya₁ : y ≠ a₁ := fun h ↦ ha₁.1 (h ▸ hy)
  have hya₂ : y ≠ a₂ := fun h ↦ ha₂.1 (h ▸ hy)
  have hxa₁_nadj : ¬ G.Adj x a₁ := ha₁.2.2 x hx hxy
  have hxa₂_nadj : ¬ G.Adj x a₂ := ha₂.2.2 x hx hxy
  have hb₁y_nadj : ¬ G.Adj b₁ y := fun h ↦ hb₁.2.2 y hy hxy.symm h.symm
  have hb₂y_nadj : ¬ G.Adj b₂ y := fun h ↦ hb₂.2.2 y hy hxy.symm h.symm
  have hpack_x : domPacket G D x = insert x {b₁, b₂} := by rw [domPacket, hepn_x]
  have hpack_y : domPacket G D y = insert y {a₁, a₂} := by rw [domPacket, hepn_y]
  have hx_not : x ∉ ({b₁, b₂} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxb₁, hxb₂⟩
  have hy_not : y ∉ ({a₁, a₂} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hya₁, hya₂⟩
  have hrow : ∀ u : V,
      ∑ v ∈ insert y ({a₁, a₂} : Finset V), (if G.Adj u v then (1 : ℕ) else 0) =
        (if G.Adj u y then 1 else 0) +
          ((if G.Adj u a₁ then 1 else 0) + (if G.Adj u a₂ then 1 else 0)) := fun u ↦ by
    rw [Finset.sum_insert hy_not, Finset.sum_pair hane]
  have hsum_eq :
      ∑ u ∈ domPacket G D x, ∑ v ∈ domPacket G D y, (if G.Adj u v then (1 : ℕ) else 0) =
        (if G.Adj x y then 1 else 0) +
          (if G.Adj b₁ a₁ then 1 else 0) + (if G.Adj b₁ a₂ then 1 else 0) +
          (if G.Adj b₂ a₁ then 1 else 0) + (if G.Adj b₂ a₂ then 1 else 0) := by
    rw [hpack_x, hpack_y, Finset.sum_insert hx_not, Finset.sum_pair hbne,
      hrow x, hrow b₁, hrow b₂]
    simp only [hxa₁_nadj, hxa₂_nadj, hb₁y_nadj, hb₂y_nadj, ↓reduceIte]
    omega
  have hmemK : ∀ z ∈ ({x, b₁, b₂, y, a₁, a₂} : Finset V),
      z ∈ domPacket G D x ∪ domPacket G D y := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [hpack_x, hpack_y]
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hforbid_a₁_b₂ : ¬ (G.Adj b₁ a₁ ∧ G.Adj b₂ a₂) := fun ⟨h11, h22⟩ ↦ by
    have hdom := mem_dom_of_pair_dominates_two_packets hnoiso hD hn hx hy hxy
      (hmemK a₁ (by simp)) (hmemK b₂ (by simp)) fun z hz ↦ by
        rw [hpack_x, hpack_y] at hz
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr hb₂.2.1))
        · exact Or.inr (Or.inr (Or.inl h11))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ha₁.2.1))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr h22.symm))
    exact ha₁.1 hdom.1
  have hforbid_a₁_b₁ : ¬ (G.Adj b₁ a₂ ∧ G.Adj b₂ a₁) := fun ⟨h12, h21⟩ ↦ by
    have hdom := mem_dom_of_pair_dominates_two_packets hnoiso hD hn hx hy hxy
      (hmemK a₁ (by simp)) (hmemK b₁ (by simp)) fun z hz ↦ by
        rw [hpack_x, hpack_y] at hz
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr hb₁.2.1))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl h21))
        · exact Or.inr (Or.inr (Or.inl ha₁.2.1))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr h12.symm))
    exact ha₁.1 hdom.1
  have hforbid_a₁_y : ¬ (G.Adj x y ∧ G.Adj b₁ a₁ ∧ G.Adj b₂ a₁) := fun ⟨hadj_xy, h11, h21⟩ ↦ by
    have hdom := mem_dom_of_pair_dominates_two_packets hnoiso hD hn hx hy hxy
      (hmemK a₁ (by simp)) (hmemK y (by simp)) fun z hz ↦ by
        rw [hpack_x, hpack_y] at hz
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr hadj_xy))
        · exact Or.inr (Or.inr (Or.inl h11))
        · exact Or.inr (Or.inr (Or.inl h21))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr ha₂.2.1.symm))
    exact ha₁.1 hdom.1
  have hforbid_a₂_y : ¬ (G.Adj x y ∧ G.Adj b₁ a₂ ∧ G.Adj b₂ a₂) := fun ⟨hadj_xy, h12, h22⟩ ↦ by
    have hdom := mem_dom_of_pair_dominates_two_packets hnoiso hD hn hx hy hxy
      (hmemK a₂ (by simp)) (hmemK y (by simp)) fun z hz ↦ by
        rw [hpack_x, hpack_y] at hz
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inr hadj_xy))
        · exact Or.inr (Or.inr (Or.inl h12))
        · exact Or.inr (Or.inr (Or.inl h22))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ha₁.2.1.symm))
        · exact Or.inl rfl
    exact ha₂.1 hdom.1
  have hforbid_b₁_x : ¬ (G.Adj x y ∧ G.Adj b₁ a₁ ∧ G.Adj b₁ a₂) := fun ⟨hadj_xy, h11, h12⟩ ↦ by
    have hdom := mem_dom_of_pair_dominates_two_packets hnoiso hD hn hx hy hxy
      (hmemK b₁ (by simp)) (hmemK x (by simp)) fun z hz ↦ by
        rw [hpack_x, hpack_y] at hz
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr hb₂.2.1.symm))
        · exact Or.inr (Or.inr (Or.inr hadj_xy.symm))
        · exact Or.inr (Or.inr (Or.inl h11.symm))
        · exact Or.inr (Or.inr (Or.inl h12.symm))
    exact hb₁.1 hdom.1
  have hforbid_b₂_x : ¬ (G.Adj x y ∧ G.Adj b₂ a₁ ∧ G.Adj b₂ a₂) := fun ⟨hadj_xy, h21, h22⟩ ↦ by
    have hdom := mem_dom_of_pair_dominates_two_packets hnoiso hD hn hx hy hxy
      (hmemK b₂ (by simp)) (hmemK x (by simp)) fun z hz ↦ by
        rw [hpack_x, hpack_y] at hz
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr hb₁.2.1.symm))
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr hadj_xy.symm))
        · exact Or.inr (Or.inr (Or.inl h21.symm))
        · exact Or.inr (Or.inr (Or.inl h22.symm))
    exact hb₂.1 hdom.1
  rw [hsum_eq]
  exact bool_five_edge_cap (G.Adj x y) (G.Adj b₁ a₁) (G.Adj b₁ a₂) (G.Adj b₂ a₁) (G.Adj b₂ a₂)
    hforbid_a₁_b₂ hforbid_a₁_b₁ hforbid_b₁_x hforbid_b₂_x hforbid_a₁_y hforbid_a₂_y

end PacketEdgeCounts

/-! ### 3. Arithmetic Product Bound and Main Theorem (`n = 3γ`) -/

section MainTheorem

/-- For any two natural numbers `a` and `b` summing to `g`, their product is bounded above by
$\lceil g / 2 \rceil \lfloor g / 2 \rfloor = ((g + 1) / 2) * (g / 2)$. -/
theorem mul_le_ceilHalf_mul_div_two {a b g : ℕ} (hab : a + b = g) :
    a * b ≤ ((g + 1) / 2) * (g / 2) := by
  have h4 : 4 * (a * b) ≤ (a + b) ^ 2 := by
    have hsq : 4 * ((a : ℤ) * b) ≤ ((a + b : ℤ)) ^ 2 := by
      have : 0 ≤ ((a : ℤ) - b) ^ 2 := sq_nonneg _
      linarith
    exact_mod_cast hsq
  rw [hab] at h4
  rcases Nat.even_or_odd g with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k + 1) / 2 = k := by omega
    have h2 : (k + k) / 2 = k := by omega
    rw [h1, h2]
    nlinarith
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    rw [h1, h2]
    nlinarith

private lemma sum_orderedAdj_eq_twice_edgeSet_ncard {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u : V, ∑ v : V, (if G.Adj u v then (1 : ℕ) else 0) = 2 * G.edgeSet.ncard := by
  classical
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have hdeg : ∀ u : V, ∑ v : V, (if G.Adj u v then (1 : ℕ) else 0) = G.degree u := fun u ↦ by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
  rw [hncard, ← G.sum_degrees_eq_twice_card_edges]
  exact Finset.sum_congr rfl fun u _ ↦ hdeg u

/-- **Theorem 12**: every finite bipartite graph `G` without isolated
vertices, with a unique minimum dominating set and order `Fintype.card V = 3 * G.dominationNumber`,
has at most $2\gamma + 2\lceil\gamma/2\rceil\lfloor\gamma/2\rfloor$ edges. -/
theorem edgeSet_ncard_le_of_isBipartite_of_hasUniqueMinDominatingSet_of_card_eq_three_mul
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hU : G.HasUniqueMinDominatingSet)
    (hn : Fintype.card V = 3 * G.dominationNumber) :
    G.edgeSet.ncard ≤
      2 * G.dominationNumber + 2 * ((G.dominationNumber + 1) / 2) * (G.dominationNumber / 2) := by
  classical
  obtain ⟨col⟩ := hbip
  obtain ⟨D, hD⟩ := (G.hasUniqueMinDominatingSet_iff_exists_isUniqueMinDominatingSet).mp hU
  let S : V → V → ℕ := fun d₁ d₂ ↦
    ∑ u ∈ domPacket G D d₁, ∑ v ∈ domPacket G D d₂, (if G.Adj u v then (1 : ℕ) else 0)
  have hdisj := domPacket_pairwiseDisjoint G D
  have huniv : D.biUnion (domPacket G D) = Finset.univ :=
    biUnion_insert_extPrivateNeighborFinset_eq_univ hnoiso hD hn
  have htotal : 2 * G.edgeSet.ncard = ∑ d₁ ∈ D, ∑ d₂ ∈ D, S d₁ d₂ := by
    rw [← sum_orderedAdj_eq_twice_edgeSet_ncard]
    calc ∑ u : V, ∑ v : V, (if G.Adj u v then (1 : ℕ) else 0)
        = ∑ u ∈ D.biUnion (domPacket G D), ∑ v ∈ D.biUnion (domPacket G D),
            (if G.Adj u v then (1 : ℕ) else 0) := by rw [huniv]
      _ = ∑ d₁ ∈ D, ∑ u ∈ domPacket G D d₁, ∑ v ∈ D.biUnion (domPacket G D),
            (if G.Adj u v then (1 : ℕ) else 0) := Finset.sum_biUnion hdisj
      _ = ∑ d₁ ∈ D, ∑ u ∈ domPacket G D d₁, ∑ d₂ ∈ D, ∑ v ∈ domPacket G D d₂,
            (if G.Adj u v then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          exact Finset.sum_biUnion hdisj
      _ = ∑ d₁ ∈ D, ∑ d₂ ∈ D, S d₁ d₂ := by
          refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
          exact Finset.sum_comm
  let D₀ : Finset V := D.filter fun d ↦ col d = 0
  let D₁ : Finset V := D.filter fun d ↦ col d = 1
  have hD_split : ∀ (f : V → ℕ), ∑ d ∈ D, f d = (∑ d ∈ D₀, f d) + (∑ d ∈ D₁, f d) := fun f ↦ by
    have h1 : ∀ d ∈ D, (col d = 0 ↔ ¬ col d = 1) := fun d _ ↦ by
      have hc : (col d).val < 2 := (col d).isLt
      constructor
      · intro h0 h1; rw [h0] at h1; omega
      · intro hn1; ext; omega
    have hD₁ : D₁ = D.filter fun d ↦ ¬ col d = 0 := by
      ext d
      simp only [D₁, Finset.mem_filter]
      refine and_congr_right fun hd ↦ ?_
      have := h1 d hd
      tauto
    rw [hD₁]
    exact (Finset.sum_filter_add_sum_filter_not D (fun d ↦ col d = 0) f).symm
  have hsum_same0 : ∑ x ∈ D₀, ∑ x' ∈ D₀, S x x' = 4 * D₀.card := by
    have hinner : ∀ x ∈ D₀, ∑ x' ∈ D₀, S x x' = 4 := fun x hx ↦ by
      have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
      have hx0 : col x = 0 := (Finset.mem_filter.mp hx).2
      rw [← Finset.sum_erase_add D₀ (fun x' ↦ S x x') hx]
      have hrest : ∑ x' ∈ D₀.erase x, S x x' = 0 := by
        refine Finset.sum_eq_zero fun x' hx' ↦ ?_
        have hne : x ≠ x' := (Finset.ne_of_mem_erase hx').symm
        have hx'mem := Finset.mem_of_mem_erase hx'
        have hx'D : x' ∈ D := (Finset.mem_filter.mp hx'mem).1
        have hx'0 : col x' = 0 := (Finset.mem_filter.mp hx'mem).2
        exact same_color_domPacket_orderedAdj_eq_zero col hxD hx'D hne (hx0.trans hx'0.symm)
      rw [hrest, zero_add]
      exact intra_domPacket_orderedAdj_eq_four col hxD
        (card_extPrivateNeighborFinset_eq_two_of_card_eq_three_mul hnoiso hD hn hxD)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_same1 : ∑ y ∈ D₁, ∑ y' ∈ D₁, S y y' = 4 * D₁.card := by
    have hinner : ∀ y ∈ D₁, ∑ y' ∈ D₁, S y y' = 4 := fun y hy ↦ by
      have hyD : y ∈ D := (Finset.mem_filter.mp hy).1
      have hy1 : col y = 1 := (Finset.mem_filter.mp hy).2
      rw [← Finset.sum_erase_add D₁ (fun y' ↦ S y y') hy]
      have hrest : ∑ y' ∈ D₁.erase y, S y y' = 0 := by
        refine Finset.sum_eq_zero fun y' hy' ↦ ?_
        have hne : y ≠ y' := (Finset.ne_of_mem_erase hy').symm
        have hy'mem := Finset.mem_of_mem_erase hy'
        have hy'D : y' ∈ D := (Finset.mem_filter.mp hy'mem).1
        have hy'1 : col y' = 1 := (Finset.mem_filter.mp hy'mem).2
        exact same_color_domPacket_orderedAdj_eq_zero col hyD hy'D hne (hy1.trans hy'1.symm)
      rw [hrest, zero_add]
      exact intra_domPacket_orderedAdj_eq_four col hyD
        (card_extPrivateNeighborFinset_eq_two_of_card_eq_three_mul hnoiso hD hn hyD)
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_cross01 : ∑ x ∈ D₀, ∑ y ∈ D₁, S x y ≤ 2 * (D₀.card * D₁.card) := by
    calc ∑ x ∈ D₀, ∑ y ∈ D₁, S x y
        ≤ ∑ _x ∈ D₀, ∑ _y ∈ D₁, 2 := by
          refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
          exact opp_color_domPacket_orderedAdj_le_two col hnoiso hD hn
            (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
            (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      _ = 2 * (D₀.card * D₁.card) := by
          simp only [Finset.sum_const, smul_eq_mul]
          ring
  have hsum_cross10 : ∑ y ∈ D₁, ∑ x ∈ D₀, S y x ≤ 2 * (D₀.card * D₁.card) := by
    have hsymm : ∀ y x : V, S y x = S x y := fun y x ↦ by
      dsimp only [S]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp [adj_comm]
    calc ∑ y ∈ D₁, ∑ x ∈ D₀, S y x
        = ∑ x ∈ D₀, ∑ y ∈ D₁, S x y := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hsymm y x
      _ ≤ 2 * (D₀.card * D₁.card) := hsum_cross01
  have hsum_all : ∑ d₁ ∈ D, ∑ d₂ ∈ D, S d₁ d₂ ≤ 4 * D.card + 4 * (D₀.card * D₁.card) := by
    have hcard_split : D₀.card + D₁.card = D.card := by
      have h1 : (∑ _d ∈ D₀, (1 : ℕ)) + (∑ _d ∈ D₁, (1 : ℕ)) = ∑ _d ∈ D, (1 : ℕ) :=
        (hD_split fun _ ↦ 1).symm
      simpa using h1
    rw [hD_split fun d₁ ↦ ∑ d₂ ∈ D, S d₁ d₂,
      Finset.sum_congr rfl fun x _ ↦ hD_split fun d₂ ↦ S x d₂,
      Finset.sum_congr rfl fun y _ ↦ hD_split fun d₂ ↦ S y d₂,
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      hsum_same0, hsum_same1]
    omega
  have hprod : D₀.card * D₁.card ≤ ((G.dominationNumber + 1) / 2) * (G.dominationNumber / 2) := by
    refine mul_le_ceilHalf_mul_div_two ?_
    have h1 : (∑ _d ∈ D₀, (1 : ℕ)) + (∑ _d ∈ D₁, (1 : ℕ)) = ∑ _d ∈ D, (1 : ℕ) :=
      (hD_split fun _ ↦ 1).symm
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact h1.trans hD.isMinDominatingSet.card_eq
  rw [← htotal, hD.isMinDominatingSet.card_eq] at hsum_all
  rw [mul_assoc 2 ((G.dominationNumber + 1) / 2) (G.dominationNumber / 2)]
  omega

/-- **Theorem 12 (`\label{thm:n=3g}`, `bipartiteDomBound` form)**: every finite bipartite graph
`G` without isolated vertices, with a unique minimum dominating set and order
`Fintype.card V = 3 * G.dominationNumber`, satisfies
`G.edgeSet.ncard ≤ bipartiteDomBound (Fintype.card V) G.dominationNumber`. -/
theorem edgeSet_ncard_le_bipartiteDomBound_of_card_eq_three_mul
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hU : G.HasUniqueMinDominatingSet)
    (hn : Fintype.card V = 3 * G.dominationNumber) :
    G.edgeSet.ncard ≤ bipartiteDomBound (Fintype.card V) G.dominationNumber := by
  rw [hn, bipartiteDomBound_three_mul]
  exact edgeSet_ncard_le_of_isBipartite_of_hasUniqueMinDominatingSet_of_card_eq_three_mul
    hbip hnoiso hU hn

/-- Explicit-`γ` variant of Theorem 12: when `G.dominationNumber = γ` and
`Fintype.card V = 3 * γ`, `G.edgeSet.ncard ≤ 2 * γ + 2 * ((γ + 1) / 2) * (γ / 2)`. -/
theorem edgeSet_ncard_le_of_isBipartite_of_hasUniqueMinDominatingSet_of_eq
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hU : G.HasUniqueMinDominatingSet)
    (γ : ℕ) (hdom : G.dominationNumber = γ) (hn : Fintype.card V = 3 * γ) :
    G.edgeSet.ncard ≤ 2 * γ + 2 * ((γ + 1) / 2) * (γ / 2) := by
  subst hdom
  exact edgeSet_ncard_le_of_isBipartite_of_hasUniqueMinDominatingSet_of_card_eq_three_mul
    hbip hnoiso hU hn

/-- Explicit-`γ` variant of Theorem 12 in terms of `bipartiteDomBound`:
when `G.dominationNumber = γ` and `Fintype.card V = 3 * γ`,
`G.edgeSet.ncard ≤ bipartiteDomBound (Fintype.card V) γ`. -/
theorem edgeSet_ncard_le_bipartiteDomBound_of_eq
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hnoiso : ∀ v, ∃ u, G.Adj v u)
    (hU : G.HasUniqueMinDominatingSet)
    (γ : ℕ) (hdom : G.dominationNumber = γ) (hn : Fintype.card V = 3 * γ) :
    G.edgeSet.ncard ≤ bipartiteDomBound (Fintype.card V) γ := by
  subst hdom
  exact edgeSet_ncard_le_bipartiteDomBound_of_card_eq_three_mul hbip hnoiso hU hn

end MainTheorem

end Papers.arxiv_2511_01719
