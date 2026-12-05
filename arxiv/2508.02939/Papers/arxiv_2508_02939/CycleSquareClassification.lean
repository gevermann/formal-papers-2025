module
/- Source paper attribution (adapted work):
   Adapted from: Rachel Galindo, Jessica McDonald, and Songling Shan,
   "Cliques and High Odd Holes in Graphs with Chromatic Number Equal to Maximum Degree",
   arXiv:2508.02939v2 (2025-08-13), https://arxiv.org/abs/2508.02939.
   Copyright (c) 2025 Rachel Galindo, Jessica McDonald, and Songling Shan; retained under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 disclaimer of warranties). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied.
-/
public import PaperLib.Combinatorics.SimpleGraph.DistancePower

import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Classification of Connected Four-Regular Locally-$P_4$ Graphs

This module formalizes, under standard Lean axioms, the $\Delta = 4$ structural classification of
connected $4$-regular simple graphs whose open neighborhoods induce the $4$-vertex path $P_4$,
from Section 2 of Rachel Galindo, Jessica McDonald, and Songling Shan, *Cliques and High Odd Holes
in Graphs with Chromatic Number Equal to Maximum Degree* (`arXiv:2508.02939v2`):

- `Papers.«arxiv-2508.02939».exists_iso_cycleGraph_graphPower_two_of_four_regular_path_nbhd`:
  every finite connected $4$-regular simple graph whose open neighborhoods all induce $P_4$ has
  at least $7$ vertices and is isomorphic to `(cycleGraph (Fintype.card V)).graphPower 2`.

Every declaration is placed inside `namespace Papers.«arxiv-2508.02939»`.
-/

public section

namespace Papers.arxiv_2508_02939

open SimpleGraph

/-! ### 1. Distance-Two Adjacency Helper -/

private lemma graphPower_two_adj_iff {V : Type*} {H : SimpleGraph V} {u v : V} :
    (H.graphPower 2).Adj u v ↔ H.Adj u v ∨ (u ≠ v ∧ (H.commonNeighbors u v).Nonempty) := by
  rw [graphPower_adj]
  constructor
  · rintro ⟨hne, hle⟩
    by_cases hadj : H.Adj u v
    · exact Or.inl hadj
    · refine Or.inr ⟨hne, Set.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_⟩
      exact (two_lt_edist_iff.mpr ⟨hne, hadj, hemp⟩).not_ge hle
  · rintro (hadj | ⟨hne, hcn⟩)
    · exact ⟨hadj.ne, (edist_eq_one_iff_adj.mpr hadj).trans_le (by decide)⟩
    · by_cases hadj : H.Adj u v
      · exact ⟨hne, (edist_eq_one_iff_adj.mpr hadj).trans_le (by decide)⟩
      · exact ⟨hne, (edist_eq_two_iff.mpr ⟨hne, hadj, hcn⟩).le⟩

/-! ### 2. Classification of Connected `4`-Regular Locally-$P_4$ Graphs -/

section FourRegularPathNbhd

private def IsPathFourNbhdAt {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v a₁ b₁ b₂ a₂ : V) : Prop :=
  a₁ ∈ G.neighborFinset v ∧ b₁ ∈ G.neighborFinset v ∧
    b₂ ∈ G.neighborFinset v ∧ a₂ ∈ G.neighborFinset v ∧
    a₁ ≠ b₁ ∧ a₁ ≠ b₂ ∧ a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₂ ≠ a₂ ∧
    G.Adj a₁ b₁ ∧ G.Adj b₁ b₂ ∧ G.Adj b₂ a₂ ∧
    ¬ G.Adj a₁ a₂ ∧ ¬ G.Adj a₁ b₂ ∧ ¬ G.Adj b₁ a₂

private lemma IsPathFourNbhdAt.symm_ends {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v a₁ b₁ b₂ a₂ : V} (h : IsPathFourNbhdAt G v a₁ b₁ b₂ a₂) :
    IsPathFourNbhdAt G v a₂ b₂ b₁ a₁ := by
  rcases h with ⟨ha₁, hb₁, hb₂, ha₂, h12, h13, h14, h23, h24, h34,
    hab₁, hbb, hba₂, hnaa, hnab₂, hnba₂⟩
  exact ⟨ha₂, hb₂, hb₁, ha₁, h34.symm, h24.symm, h14.symm, h23.symm, h13.symm, h12.symm,
    hba₂.symm, hbb.symm, hab₁.symm, fun h' ↦ hnaa h'.symm,
    fun h' ↦ hnba₂ h'.symm, fun h' ↦ hnab₂ h'.symm⟩

private lemma IsPathFourNbhdAt.neighborFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    {v a₁ b₁ b₂ a₂ : V} (h : IsPathFourNbhdAt G v a₁ b₁ b₂ a₂) :
    G.neighborFinset v = {a₁, b₁, b₂, a₂} := by
  rcases h with ⟨ha₁, hb₁, hb₂, ha₂, h12, h13, h14, h23, h24, h34, -⟩
  have hsub : ({a₁, b₁, b₂, a₂} : Finset V) ⊆ G.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a₁, b₁, b₂, a₂} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
    · simp [h23, h24]
    · simp [h12, h13, h14]
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [card_neighborFinset_eq_degree, hreg v, hcard])).symm

private lemma IsPathFourNbhdAt.inter_end_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    {v a₁ b₁ b₂ a₂ : V} (h : IsPathFourNbhdAt G v a₁ b₁ b₂ a₂) :
    G.neighborFinset v ∩ G.neighborFinset a₁ = {b₁} := by
  have hnb := h.neighborFinset_eq hreg
  rcases h with ⟨-, -, -, -, -, -, -, -, -, -, hab₁, -, -, hnaa, hnab₂, -⟩
  ext w
  simp only [Finset.mem_inter, hnb, Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hw⟩
    · exact absurd hw (G.loopless.irrefl _)
    · rfl
    · exact absurd hw hnab₂
    · exact absurd hw hnaa
  · rintro rfl
    exact ⟨Or.inr (Or.inl rfl), hab₁⟩

private lemma IsPathFourNbhdAt.inter_mid_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    {v a₁ b₁ b₂ a₂ : V} (h : IsPathFourNbhdAt G v a₁ b₁ b₂ a₂) :
    G.neighborFinset v ∩ G.neighborFinset b₁ = {a₁, b₂} := by
  have hnb := h.neighborFinset_eq hreg
  rcases h with ⟨-, -, -, -, -, -, -, -, -, -, hab₁, hbb, -, -, -, hnba₂⟩
  ext w
  simp only [Finset.mem_inter, hnb, Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hw⟩
    · exact Or.inl rfl
    · exact absurd hw (G.loopless.irrefl _)
    · exact Or.inr rfl
    · exact absurd hw hnba₂
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, hab₁.symm⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hbb⟩

private lemma IsPathFourNbhdAt.not_cut_pair {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    {u c₁ d₁ d₂ c₂ p q : V} (h : IsPathFourNbhdAt G u c₁ d₁ d₂ c₂)
    (hp : p ∈ G.neighborFinset u) (hq : q ∈ G.neighborFinset u) (hpq : p ≠ q)
    (hcut : ∀ z ∈ G.neighborFinset u, z ≠ p → z ≠ q → ¬ G.Adj p z ∧ ¬ G.Adj q z) :
    False := by
  classical
  have hnb := h.neighborFinset_eq hreg
  rw [hnb] at hp hq hcut
  rcases h with ⟨-, -, -, -, hc₁d₁, hc₁d₂, -, hd₁d₂, -, -, hadj₁, hadj₂, -, -, -, -⟩
  by_cases hd₁ : d₁ = p ∨ d₁ = q
  · by_cases hc₁ : c₁ = p ∨ c₁ = q
    · by_cases hd₂ : d₂ = p ∨ d₂ = q
      · rcases hd₁ with hd₁p | hd₁q
        · rcases hc₁ with hc₁p | hc₁q
          · exact hc₁d₁ (hc₁p.trans hd₁p.symm)
          · rcases hd₂ with hd₂p | hd₂q
            · exact hd₁d₂ (hd₁p.trans hd₂p.symm)
            · exact hc₁d₂ (hc₁q.trans hd₂q.symm)
        · rcases hc₁ with hc₁p | hc₁q
          · rcases hd₂ with hd₂p | hd₂q
            · exact hc₁d₂ (hc₁p.trans hd₂p.symm)
            · exact hd₁d₂ (hd₁q.trans hd₂q.symm)
          · exact hc₁d₁ (hc₁q.trans hd₁q.symm)
      · push Not at hd₂
        have hc := hcut d₂ (by simp) hd₂.1 hd₂.2
        rcases hd₁ with rfl | rfl
        · exact hc.1 hadj₂
        · exact hc.2 hadj₂
    · push Not at hc₁
      have hc := hcut c₁ (by simp) hc₁.1 hc₁.2
      rcases hd₁ with rfl | rfl
      · exact hc.1 hadj₁.symm
      · exact hc.2 hadj₁.symm
  · push Not at hd₁
    have hc := hcut d₁ (by simp) hd₁.1 hd₁.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl
    · exact hc.1 hadj₁
    · exact hd₁.1 rfl
    · exact hc.1 hadj₂.symm
    · rcases hq with rfl | rfl | rfl | rfl
      · exact hc.2 hadj₁
      · exact hd₁.2 rfl
      · exact hc.2 hadj₂.symm
      · exact hpq rfl

private def distOneSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (G.neighborFinset u ∩ G.neighborFinset v).card = 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

private instance instDecidableRelDistOneSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (distOneSubgraph G).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (G.Adj u v ∧ (G.neighborFinset u ∩ G.neighborFinset v).card = 2))

private lemma IsPathFourNbhdAt.neighborFinset_distOneSubgraph {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    {v a₁ b₁ b₂ a₂ : V} (h : IsPathFourNbhdAt G v a₁ b₁ b₂ a₂) :
    (distOneSubgraph G).neighborFinset v = {b₁, b₂} := by
  have hnb := h.neighborFinset_eq hreg
  have hi_a₁ := h.inter_end_left hreg
  have hi_b₁ := h.inter_mid_left hreg
  have hi_a₂ := h.symm_ends.inter_end_left hreg
  have hi_b₂ := h.symm_ends.inter_mid_left hreg
  rcases h with ⟨-, hb₁, hb₂, -, -, h13, -, -, h24, -, -, -, -, -, -, -⟩
  ext w
  rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  change G.Adj v w ∧ (G.neighborFinset v ∩ G.neighborFinset w).card = 2 ↔ w = b₁ ∨ w = b₂
  constructor
  · rintro ⟨hadj, hcard⟩
    have hw : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hadj
    rw [hnb] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rw [hi_a₁, Finset.card_singleton] at hcard; omega
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [hi_a₂, Finset.card_singleton] at hcard; omega
  · rintro (hwb₁ | hwb₂)
    · subst w
      exact ⟨(mem_neighborFinset G v b₁).mp hb₁, by rw [hi_b₁, Finset.card_pair h13]⟩
    · subst w
      exact ⟨(mem_neighborFinset G v b₂).mp hb₂, by rw [hi_b₂, Finset.card_pair h24.symm]⟩

private lemma IsPathFourNbhdAt.distOneSubgraph_adj_mid_end {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    (hpath : ∀ u : V, ∃ c₁ d₁ d₂ c₂ : V, IsPathFourNbhdAt G u c₁ d₁ d₂ c₂)
    {v a₁ b₁ b₂ a₂ : V} (h : IsPathFourNbhdAt G v a₁ b₁ b₂ a₂) :
    (distOneSubgraph G).Adj b₁ a₁ := by
  have hnb_v := h.neighborFinset_eq hreg
  have hi_va₁ := h.inter_end_left hreg
  rcases h with ⟨ha₁_mem, hb₁_mem, hb₂_mem, -, -, h13, -, -, -, -,
    hab₁, hbb, -, -, hnab₂, hnba₂⟩
  have hva₁ : G.Adj v a₁ := (mem_neighborFinset G v a₁).mp ha₁_mem
  have hvb₁ : G.Adj v b₁ := (mem_neighborFinset G v b₁).mp hb₁_mem
  have hvb₂ : G.Adj v b₂ := (mem_neighborFinset G v b₂).mp hb₂_mem
  have h3_sub : ({v, a₁, b₂} : Finset V) ⊆ G.neighborFinset b₁ := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact (mem_neighborFinset G b₁ w).mpr hvb₁.symm
    · exact (mem_neighborFinset G b₁ w).mpr hab₁.symm
    · exact (mem_neighborFinset G b₁ w).mpr hbb
  have h3_card : ({v, a₁, b₂} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h13]
    simp [hva₁.ne, hvb₂.ne]
  have hsdiff_card : (G.neighborFinset b₁ \ {v, a₁, b₂}).card = 1 := by
    rw [Finset.card_sdiff_of_subset h3_sub, card_neighborFinset_eq_degree, hreg b₁, h3_card]
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hx_mem_sdiff : x ∈ G.neighborFinset b₁ \ {v, a₁, b₂} := hx_eq ▸ Finset.mem_singleton_self x
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx_mem_sdiff
  rcases hx_mem_sdiff with ⟨hx_nb, hnot3⟩
  push Not at hnot3
  rcases hnot3 with ⟨hxv, hxa₁, hxb₂⟩
  have hb₁x : G.Adj b₁ x := (mem_neighborFinset G b₁ x).mp hx_nb
  have hnb_b₁ : G.neighborFinset b₁ = {v, a₁, b₂, x} := by
    ext w
    constructor
    · intro hw
      by_cases hw3 : w ∈ ({v, a₁, b₂} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw3 ⊢
        tauto
      · have hw_x : w ∈ ({x} : Finset V) := hx_eq ▸ Finset.mem_sdiff.mpr ⟨hw, hw3⟩
        simp only [Finset.mem_singleton] at hw_x
        simp [hw_x]
    · intro hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact h3_sub (by simp)
      · exact h3_sub (by simp)
      · exact h3_sub (by simp)
      · exact hx_nb
  have ha₁x : G.Adj a₁ x := by
    by_contra hnax
    obtain ⟨c₁, d₁, d₂, c₂, hp_a₁⟩ := hpath a₁
    refine hp_a₁.not_cut_pair hreg
      ((mem_neighborFinset G a₁ v).mpr hva₁.symm)
      ((mem_neighborFinset G a₁ b₁).mpr hab₁) hvb₁.ne fun z hz hzv hzb₁ ↦ ⟨?_, ?_⟩
    · intro hvz
      have hz_inter : z ∈ G.neighborFinset v ∩ G.neighborFinset a₁ :=
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G v z).mpr hvz, hz⟩
      rw [hi_va₁, Finset.mem_singleton] at hz_inter
      exact hzb₁ hz_inter
    · intro hb₁z
      have hz_b₁ : z ∈ G.neighborFinset b₁ := (mem_neighborFinset G b₁ z).mpr hb₁z
      rw [hnb_b₁] at hz_b₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_b₁
      have ha₁z : G.Adj a₁ z := (mem_neighborFinset G a₁ z).mp hz
      rcases hz_b₁ with rfl | rfl | rfl | rfl
      · exact hzv rfl
      · exact G.loopless.irrefl _ ha₁z
      · exact hnab₂ ha₁z
      · exact hnax ha₁z
  refine ⟨hab₁.symm, ?_⟩
  have hinter : G.neighborFinset b₁ ∩ G.neighborFinset a₁ = {v, x} := by
    ext w
    rw [Finset.mem_inter, hnb_b₁]
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hw⟩
      · exact Or.inl rfl
      · exact absurd hw (G.loopless.irrefl _)
      · exact absurd hw hnab₂
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hva₁.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), ha₁x⟩
  rw [hinter, Finset.card_pair hxv.symm]

/-- **Classification of connected `4`-regular locally-$P_4$ graphs**: every finite connected
`4`-regular simple graph `G` in which the open neighborhood `G.neighborFinset v` of every vertex
`v` induces a `4`-vertex path $P_4$ has at least `7` vertices and is isomorphic to the cycle square
`(cycleGraph (Fintype.card V)).graphPower 2`. -/
theorem exists_iso_cycleGraph_graphPower_two_of_four_regular_path_nbhd
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 4)
    (hpath : ∀ v : V, ∃ a₁ b₁ b₂ a₂ : V,
      a₁ ∈ G.neighborFinset v ∧ b₁ ∈ G.neighborFinset v ∧
      b₂ ∈ G.neighborFinset v ∧ a₂ ∈ G.neighborFinset v ∧
      a₁ ≠ b₁ ∧ a₁ ≠ b₂ ∧ a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₂ ≠ a₂ ∧
      G.Adj a₁ b₁ ∧ G.Adj b₁ b₂ ∧ G.Adj b₂ a₂ ∧
      ¬ G.Adj a₁ a₂ ∧ ¬ G.Adj a₁ b₂ ∧ ¬ G.Adj b₁ a₂) :
    7 ≤ Fintype.card V ∧ Nonempty (G ≃g (cycleGraph (Fintype.card V)).graphPower 2) := by
  classical
  have hpath' : ∀ v : V, ∃ a₁ b₁ b₂ a₂ : V, IsPathFourNbhdAt G v a₁ b₁ b₂ a₂ := hpath
  have hcard7 : 7 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨a₁, b₁, b₂, a₂, hp₀⟩ := hpath' v₀
    rcases hp₀ with ⟨-, -, -, -, -, h13, h14, -, -, h34, -, -, -, hnaa, hnab₂, -⟩
    have hdisj : Disjoint (G.neighborFinset a₁) ({a₁, b₂, a₂} : Finset V) := by
      rw [Finset.disjoint_right]
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl | rfl
      · exact G.loopless.irrefl _
      · exact hnab₂
      · exact hnaa
    have h3 : ({a₁, b₂, a₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h34]
      simp [h13, h14]
    have hunion : (G.neighborFinset a₁ ∪ {a₁, b₂, a₂}).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree, hreg a₁, h3] at hunion
    exact hunion
  let H₁ := distOneSubgraph G
  have hH₁_reg : H₁.IsRegularOfDegree 2 := by
    intro v
    obtain ⟨a₁, b₁, b₂, a₂, hp⟩ := hpath' v
    rw [← card_neighborFinset_eq_degree, hp.neighborFinset_distOneSubgraph hreg,
      Finset.card_pair hp.2.2.2.2.2.2.2.1]
  have hG_eq : G = H₁.graphPower 2 := by
    ext u w
    rw [graphPower_two_adj_iff]
    constructor
    · intro huw
      obtain ⟨a₁, b₁, b₂, a₂, hp⟩ := hpath' u
      have hw_nb : w ∈ G.neighborFinset u := (mem_neighborFinset G u w).mpr huw
      rw [hp.neighborFinset_eq hreg] at hw_nb
      have hub₁_H : H₁.Adj u b₁ := by
        have hm : b₁ ∈ H₁.neighborFinset u := by
          rw [hp.neighborFinset_distOneSubgraph hreg]; simp
        exact (mem_neighborFinset H₁ u b₁).mp hm
      have hub₂_H : H₁.Adj u b₂ := by
        have hm : b₂ ∈ H₁.neighborFinset u := by
          rw [hp.neighborFinset_distOneSubgraph hreg]; simp
        exact (mem_neighborFinset H₁ u b₂).mp hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_nb
      rcases hw_nb with rfl | rfl | rfl | rfl
      · refine Or.inr ⟨huw.ne, b₁, H₁.mem_commonNeighbors.mpr ⟨hub₁_H, ?_⟩⟩
        exact (hp.distOneSubgraph_adj_mid_end hreg hpath').symm
      · exact Or.inl hub₁_H
      · exact Or.inl hub₂_H
      · refine Or.inr ⟨huw.ne, b₂, H₁.mem_commonNeighbors.mpr ⟨hub₂_H, ?_⟩⟩
        exact (hp.symm_ends.distOneSubgraph_adj_mid_end hreg hpath').symm
    · rintro (huw_H | ⟨hne, m, hm⟩)
      · exact huw_H.1
      · rw [H₁.mem_commonNeighbors] at hm
        obtain ⟨a₁, b₁, b₂, a₂, hp⟩ := hpath' u
        have hm_nb : m ∈ H₁.neighborFinset u := (mem_neighborFinset H₁ u m).mpr hm.1
        rw [hp.neighborFinset_distOneSubgraph hreg] at hm_nb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm_nb
        rcases hm_nb with hmb₁ | hmb₂
        · subst m
          have hb₁a₁ : H₁.Adj b₁ a₁ := hp.distOneSubgraph_adj_mid_end hreg hpath'
          have hua₁ : G.Adj u a₁ := (mem_neighborFinset G u a₁).mp hp.1
          have hsub : ({u, a₁} : Finset V) ⊆ H₁.neighborFinset b₁ := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact (mem_neighborFinset H₁ b₁ z).mpr hm.1.symm
            · exact (mem_neighborFinset H₁ b₁ z).mpr hb₁a₁
          have hnb_b₁ := Finset.eq_of_subset_of_card_le hsub
            (by rw [card_neighborFinset_eq_degree, hH₁_reg b₁, Finset.card_pair hua₁.ne])
          have hw_mem : w ∈ ({u, a₁} : Finset V) :=
            hnb_b₁.symm ▸ (mem_neighborFinset H₁ b₁ w).mpr hm.2.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
          rcases hw_mem with rfl | rfl
          · exact absurd rfl hne
          · exact hua₁
        · subst m
          have hb₂a₂ : H₁.Adj b₂ a₂ := hp.symm_ends.distOneSubgraph_adj_mid_end hreg hpath'
          have hua₂ : G.Adj u a₂ := (mem_neighborFinset G u a₂).mp hp.2.2.2.1
          have hsub : ({u, a₂} : Finset V) ⊆ H₁.neighborFinset b₂ := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact (mem_neighborFinset H₁ b₂ z).mpr hm.1.symm
            · exact (mem_neighborFinset H₁ b₂ z).mpr hb₂a₂
          have hnb_b₂ := Finset.eq_of_subset_of_card_le hsub
            (by rw [card_neighborFinset_eq_degree, hH₁_reg b₂, Finset.card_pair hua₂.ne])
          have hw_mem : w ∈ ({u, a₂} : Finset V) :=
            hnb_b₂.symm ▸ (mem_neighborFinset H₁ b₂ w).mpr hm.2.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
          rcases hw_mem with rfl | rfl
          · exact absurd rfl hne
          · exact hua₂
  have hH₁_conn : H₁.Connected := by
    have : Nonempty V := hconn.nonempty
    refine Connected.mk fun u w ↦ ?_
    obtain ⟨p⟩ := hconn u w
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c hab _ ih =>
      have hab' : (H₁.graphPower 2).Adj a b := hG_eq ▸ hab
      have hreach_ab : H₁.Reachable a b :=
        reachable_of_edist_ne_top (ne_top_of_le_ne_top (by decide) (graphPower_adj.mp hab').2)
      exact hreach_ab.trans ih
  obtain ⟨_, ⟨e⟩⟩ := nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hH₁_conn hH₁_reg
  have eG : G ≃g H₁.graphPower 2 :=
    { toEquiv := Equiv.refl V
      map_rel_iff' := fun {u w} ↦ by simp [hG_eq] }
  exact ⟨hcard7, ⟨eG.trans (e.graphPower 2)⟩⟩

end FourRegularPathNbhd

end Papers.arxiv_2508_02939
