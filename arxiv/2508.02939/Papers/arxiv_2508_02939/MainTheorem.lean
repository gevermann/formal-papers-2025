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
public import Papers.arxiv_2508_02939.CycleSquareModThree
public import Papers.arxiv_2508_02939.Defs

import PaperLib.Combinatorics.SimpleGraph.Brooks
import PaperLib.Combinatorics.SimpleGraph.DistancePower
import PaperLib.Combinatorics.SimpleGraph.VertexCritical
import Papers.arxiv_2508_02939.CycleSquareClassification
import Papers.arxiv_2508_02939.IntroAndWitnesses
import Papers.arxiv_2508_02939.KempeClaims
import Papers.arxiv_2508_02939.NeighborhoodStructure
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Main Classification Theorems and Joint-Hypothesis Witnesses

This module completes the formalization, under standard Lean axioms, of the main classification
theorems of Rachel Galindo, Jessica McDonald, and Songling Shan, *Cliques and High Odd Holes in
Graphs with Chromatic Number Equal to Maximum Degree* (`arXiv:2508.02939v2`, `2025-08-13`),
without invoking the Strong Perfect Graph Theorem:

1. **Connected classification (`exists_isNClique_or_hasHighOddHole_of_connected`,
   `not_cliqueFree_or_hasHighOddHole_of_connected`)**: every connected finite simple graph `G`
   satisfying `G.chromaticNumber = G.maxDegree` that is not isomorphic to `(cycleGraph 7)ᶜ`
   contains either a `G.maxDegree`-clique or a high odd hole (`\label{thm: main}`).
2. **Uniqueness of `(cycleGraph 7)ᶜ`
   (`nonempty_iso_compl_cycleGraph_seven_iff_cliqueFree_and_not_hasHighOddHole`)**: among connected
   finite simple graphs with `G.chromaticNumber = G.maxDegree`, `(cycleGraph 7)ᶜ` is up to
   isomorphism the unique graph that is `G.maxDegree`-clique-free and contains no high odd hole.
3. **Disconnected generalization for $\Delta(G) \ge 5$ and $\Delta(G) \ge 7$
   (`exists_isNClique_or_hasHighOddHole_of_five_le`,
   `exists_isNClique_or_hasHighOddHole_of_seven_le`)**: every finite simple graph (not necessarily
   connected) with `G.chromaticNumber = G.maxDegree` and `5 ≤ G.maxDegree` (in particular
   `7 ≤ G.maxDegree`, `\label{thm: ChenLanLinZhou}`) contains either a `G.maxDegree`-clique or a
   high odd hole.
4. **Joint-hypothesis non-vacuity witnesses**: explicit certified realizations of the clique branch
   (`k4WithLeaf`), the high-odd-hole branch (`cycleEightSquare`), the unique connected exception
   `(cycleGraph 7)ᶜ`, disconnected $\Delta \ge 7$ graphs
   (`cliqueWithLeaf 7 ⊕g (⊥ : SimpleGraph Unit)`), and the Borodin–Kostochka premise
   (`cliqueWithLeaf 9`).

Every declaration is in `namespace Papers.«arxiv-2508.02939»` under standard Lean axioms.
-/

public section

open SimpleGraph
open scoped Finset

namespace Papers.arxiv_2508_02939

/-! ### 1. Private Induced-Subgraph and Embedding Helpers -/

section Helpers

private lemma isNClique_map_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {n : ℕ} {s : Finset V} (hs : G.IsNClique n s) :
    H.IsNClique n (s.map f.toEmbedding) := by
  refine ⟨?_, by rw [Finset.card_map, hs.card_eq]⟩
  rw [Finset.coe_map]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
  exact f.map_adj_iff.mpr (hs.isClique ha hb (f.injective.ne_iff.mp hne))

private lemma degree_induce_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj] (v : S) :
    (G.induce S).degree v ≤ G.degree v.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun w hw ↦ Finset.mem_coe.mpr
      ((mem_neighborFinset G v.1 w.1).mpr ((mem_neighborFinset (G.induce S) v w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h)

end Helpers

/-! ### 2. Connected Classification and Uniqueness of `(cycleGraph 7)ᶜ` -/

section ConnectedMainTheorem

/-- **Main Connected Dichotomy (Theorem 2, `\label{thm: main}`)**: every connected finite simple
graph `G` with `G.chromaticNumber = G.maxDegree` that is not isomorphic to `(cycleGraph 7)ᶜ`
contains either a clique of size `G.maxDegree` or a high odd hole. -/
theorem exists_isNClique_or_hasHighOddHole_of_connected
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hchi : G.chromaticNumber = G.maxDegree)
    (hne : ¬ Nonempty (G ≃g (cycleGraph 7)ᶜ)) :
    (∃ s : Finset V, G.IsNClique G.maxDegree s) ∨ HasHighOddHole G := by
  classical
  by_cases hΔ3 : G.maxDegree ≤ 3
  · exact exists_isNClique_or_hasHighOddHole_of_maxDegree_le_three hchi hΔ3
  · have hΔ : 4 ≤ G.maxDegree := by omega
    by_contra hnot
    have hcl : G.CliqueFree G.maxDegree := fun s hs ↦ hnot (.inl ⟨s, hs⟩)
    have hno_hole : ¬ HasHighOddHole G := fun h ↦ hnot (.inr h)
    have hΔ4 : G.maxDegree = 4 :=
      maxDegree_eq_four_of_no_clique_no_highOddHole hconn hchi hΔ hcl hno_hole
    obtain ⟨hcrit, hreg⟩ :=
      isVertexCritical_and_isRegularOfDegree_of_no_clique_no_highOddHole hconn hchi hΔ hcl hno_hole
    have hcrit4 : G.IsVertexCritical 4 := hΔ4 ▸ hcrit
    have hreg4 : G.IsRegularOfDegree 4 := hΔ4 ▸ hreg
    obtain ⟨hcard7, ⟨e⟩⟩ :=
      exists_iso_cycleGraph_graphPower_two_of_four_regular_path_nbhd hconn hreg4
        (exists_four_neighbors_induce_path hconn hchi hΔ hcl hno_hole)
    set n := Fintype.card V
    have hmod_cases : n % 3 = 0 ∨ n % 3 = 2 ∨ n % 3 = 1 := by omega
    rcases hmod_cases with hmod0 | hmod2 | hmod1
    · have hcol3 : ((cycleGraph n).graphPower 2).Colorable 3 :=
        colorable_three_cycleGraph_graphPower_two_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod0)
      exact (isVertexCritical_succ_iff_colorable.mp hcrit4).1 (hcol3.of_hom e.toHom)
    · exact not_isVertexCritical_four_cycleGraph_graphPower_two_of_mod_eq_two hcard7 hmod2
        (hcrit4.of_iso e)
    · set k := n / 3
      have hn_eq : n = 3 * k + 1 := by omega
      by_cases hk2 : k = 2
      · have hn7 : n = 7 := by omega
        have e7 : G ≃g (cycleGraph 7).graphPower 2 := hn7 ▸ e
        exact hne ⟨e7.trans cycleGraphSevenGraphPowerTwoIsoCompl⟩
      · have hk3 : 3 ≤ k := by omega
        have hodd_pow : ((cycleGraph n).graphPower 2).HasOddHole :=
          hn_eq ▸ hasOddHole_cycleGraph_graphPower_two_of_three_mul_add_one hk3
        obtain ⟨m, hm_odd, hm5, ⟨f⟩⟩ := hasOddHole_iff.mp (e.hasOddHole_iff.mpr hodd_pow)
        exact hno_hole (hasHighOddHole_iff.mpr
          ⟨m, hm_odd, hm5, f, fun i ↦ by rw [hΔ4, hreg4 (f i)]; decide⟩)

/-- Clique-freeness formulation of `exists_isNClique_or_hasHighOddHole_of_connected`: every
connected finite simple graph `G` with `G.chromaticNumber = G.maxDegree` not isomorphic to
`(cycleGraph 7)ᶜ` satisfies `¬ G.CliqueFree G.maxDegree` or `HasHighOddHole G`. -/
theorem not_cliqueFree_or_hasHighOddHole_of_connected
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hchi : G.chromaticNumber = G.maxDegree)
    (hne : ¬ Nonempty (G ≃g (cycleGraph 7)ᶜ)) :
    ¬ G.CliqueFree G.maxDegree ∨ HasHighOddHole G := by
  rcases exists_isNClique_or_hasHighOddHole_of_connected hconn hchi hne with ⟨s, hs⟩ | hhole
  · exact .inl fun hcf ↦ hcf s hs
  · exact .inr hhole

/-- Uniqueness of `(cycleGraph 7)ᶜ`: a connected finite simple graph `G` satisfying
`G.chromaticNumber = G.maxDegree` is isomorphic to `(cycleGraph 7)ᶜ` if and only if `G` is
`G.maxDegree`-clique-free and contains no high odd hole. -/
theorem nonempty_iso_compl_cycleGraph_seven_iff_cliqueFree_and_not_hasHighOddHole
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hchi : G.chromaticNumber = G.maxDegree) :
    Nonempty (G ≃g (cycleGraph 7)ᶜ) ↔ G.CliqueFree G.maxDegree ∧ ¬ HasHighOddHole G := by
  refine ⟨?_, fun ⟨hcl, hno_hole⟩ ↦ ?_⟩
  · rintro ⟨e⟩
    have hmax : G.maxDegree = 4 := e.maxDegree_eq.trans maxDegree_compl_cycleGraph_seven
    refine ⟨hmax ▸ fun s hs ↦
      cliqueFree_four_compl_cycleGraph_seven _ (isNClique_map_embedding e.toEmbedding hs),
      fun h ↦ not_hasHighOddHole_compl_cycleGraph_seven ((iso_hasHighOddHole_iff e).mp h)⟩
  · by_contra hne
    rcases exists_isNClique_or_hasHighOddHole_of_connected hconn hchi hne with ⟨s, hs⟩ | hhole
    · exact hcl s hs
    · exact hno_hole hhole

end ConnectedMainTheorem

/-! ### 3. Disconnected Generalization for $\Delta(G) \ge 5$ and $\Delta(G) \ge 7$ -/

section DisconnectedGeneralization

/-- Every finite simple graph (not necessarily connected) satisfying
`G.chromaticNumber = G.maxDegree` and `5 ≤ G.maxDegree` contains either a clique of size
`G.maxDegree` or a high odd hole. -/
theorem exists_isNClique_or_hasHighOddHole_of_five_le
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchi : G.chromaticNumber = G.maxDegree) (hΔ : 5 ≤ G.maxDegree) :
    (∃ s : Finset V, G.IsNClique G.maxDegree s) ∨ HasHighOddHole G := by
  classical
  set k := G.maxDegree - 1
  have hsucc : k + 1 = G.maxDegree := by omega
  have hchi_succ : G.chromaticNumber = (k : ℕ) + 1 := by
    rw [hchi, ← hsucc, Nat.cast_add_one]
  obtain ⟨hG_col, hG_ncol⟩ := chromaticNumber_eq_iff_colorable_not_colorable.mp hchi_succ
  rw [colorable_iff_forall_connectedComponent] at hG_ncol
  push Not at hG_ncol
  obtain ⟨C, hC_ncol⟩ := hG_ncol
  let H := G.induce C.supp
  have hH_ncol : ¬ H.Colorable k := hC_ncol
  have hH_conn : H.Connected := C.connected_toSimpleGraph
  have hH_col : H.Colorable (k + 1) := hG_col.of_hom (Embedding.induce C.supp).toHom
  have hH_chi : H.chromaticNumber = G.maxDegree := by
    have h1 : H.chromaticNumber = (k : ℕ) + 1 :=
      chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨hH_col, hH_ncol⟩
    rwa [← Nat.cast_add_one, hsucc] at h1
  have hH_max_le : H.maxDegree ≤ G.maxDegree :=
    maxDegree_le_of_forall_degree_le H G.maxDegree fun v ↦
      (degree_induce_le_degree v).trans (G.degree_le_maxDegree v.1)
  rcases eq_or_lt_of_le hH_max_le with hH_max_eq | hH_max_lt
  · have hH_not_c7 : ¬ Nonempty (H ≃g (cycleGraph 7)ᶜ) := by
      rintro ⟨e⟩
      have h4 : H.maxDegree = 4 := e.maxDegree_eq.trans maxDegree_compl_cycleGraph_seven
      omega
    rcases exists_isNClique_or_hasHighOddHole_of_connected hH_conn
      (hH_max_eq ▸ hH_chi) hH_not_c7 with ⟨s, hs⟩ | hH_hole
    · exact .inl ⟨_, isNClique_map_embedding (Embedding.induce C.supp) (hH_max_eq ▸ hs)⟩
    · obtain ⟨n, hn_odd, hn5, f, hdeg⟩ := hasHighOddHole_iff.mp hH_hole
      refine .inr (hasHighOddHole_iff.mpr ⟨n, hn_odd, hn5, (Embedding.induce C.supp).comp f,
        fun i ↦ ?_⟩)
      have hge := hdeg i
      rw [hH_max_eq] at hge
      exact hge.trans (degree_induce_le_degree (f i))
  · have hH_le_k : H.maxDegree ≤ k := by omega
    by_cases hcf : H.CliqueFree (k + 1)
    · exact absurd (colorable_of_maxDegree_le_of_cliqueFree (by omega) hH_le_k hcf) hH_ncol
    · obtain ⟨s, hs⟩ : ∃ s : Finset C.supp, H.IsNClique (k + 1) s := by
        by_contra! hall
        exact hcf hall
      exact .inl ⟨_, isNClique_map_embedding (Embedding.induce C.supp) (hsucc ▸ hs)⟩

/-- **Chen–Lan–Lin–Zhou Theorem (Theorem 1, `\label{thm: ChenLanLinZhou}`)**: every finite simple
graph (not necessarily connected) satisfying `G.chromaticNumber = G.maxDegree` and `7 ≤ G.maxDegree`
contains either a clique of size `G.maxDegree` or a high odd hole. -/
theorem exists_isNClique_or_hasHighOddHole_of_seven_le
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchi : G.chromaticNumber = G.maxDegree) (hΔ : 7 ≤ G.maxDegree) :
    (∃ s : Finset V, G.IsNClique G.maxDegree s) ∨ HasHighOddHole G :=
  exists_isNClique_or_hasHighOddHole_of_five_le hchi (by omega)

/-- Clique-freeness formulation of `exists_isNClique_or_hasHighOddHole_of_five_le`. -/
theorem not_cliqueFree_or_hasHighOddHole_of_five_le
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchi : G.chromaticNumber = G.maxDegree) (hΔ : 5 ≤ G.maxDegree) :
    ¬ G.CliqueFree G.maxDegree ∨ HasHighOddHole G := by
  rcases exists_isNClique_or_hasHighOddHole_of_five_le hchi hΔ with ⟨s, hs⟩ | hhole
  · exact .inl fun hcf ↦ hcf s hs
  · exact .inr hhole

/-- Clique-freeness formulation of `exists_isNClique_or_hasHighOddHole_of_seven_le` (Theorem 1). -/
theorem not_cliqueFree_or_hasHighOddHole_of_seven_le
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchi : G.chromaticNumber = G.maxDegree) (hΔ : 7 ≤ G.maxDegree) :
    ¬ G.CliqueFree G.maxDegree ∨ HasHighOddHole G :=
  not_cliqueFree_or_hasHighOddHole_of_five_le hchi (by omega)

end DisconnectedGeneralization

/-! ### 4. Joint-Hypothesis Non-Vacuity Witnesses -/

section JointHypothesisWitnesses

/-- Joint-hypothesis non-vacuity witness for the clique branch of Theorem 2
(`exists_isNClique_or_hasHighOddHole_of_connected`): `k4WithLeaf` is connected, satisfies
`χ = Δ = 4`, is not isomorphic to `(cycleGraph 7)ᶜ`, contains a `4`-clique, and has no high odd
hole. -/
theorem witness_connected_clique_branch :
    k4WithLeaf.Connected ∧
      k4WithLeaf.chromaticNumber = k4WithLeaf.maxDegree ∧
      ¬ Nonempty (k4WithLeaf ≃g (cycleGraph 7)ᶜ) ∧
      (∃ s : Finset (Fin 5), k4WithLeaf.IsNClique k4WithLeaf.maxDegree s) ∧
      ¬ HasHighOddHole k4WithLeaf :=
  ⟨connected_k4WithLeaf, chromaticNumber_eq_maxDegree_k4WithLeaf,
    not_nonempty_iso_k4WithLeaf_compl_cycleGraph_seven,
    maxDegree_k4WithLeaf ▸ exists_isNClique_four_k4WithLeaf, not_hasHighOddHole_k4WithLeaf⟩

/-- Joint-hypothesis non-vacuity witness for the high-odd-hole branch of Theorem 2
(`exists_isNClique_or_hasHighOddHole_of_connected`): `cycleEightSquare` ($C_8^2$) is connected,
satisfies `χ = Δ = 4`, is not isomorphic to `(cycleGraph 7)ᶜ`, is `4`-clique-free, and contains a
high odd hole. -/
theorem witness_connected_highOddHole_branch :
    cycleEightSquare.Connected ∧
      cycleEightSquare.chromaticNumber = cycleEightSquare.maxDegree ∧
      ¬ Nonempty (cycleEightSquare ≃g (cycleGraph 7)ᶜ) ∧
      cycleEightSquare.CliqueFree cycleEightSquare.maxDegree ∧
      HasHighOddHole cycleEightSquare :=
  ⟨connected_cycleEightSquare, chromaticNumber_eq_maxDegree_cycleEightSquare,
    not_nonempty_iso_cycleEightSquare_compl_cycleGraph_seven,
    maxDegree_cycleEightSquare ▸ cliqueFree_four_cycleEightSquare, hasHighOddHole_cycleEightSquare⟩

/-- Joint-hypothesis non-vacuity witness for the unique exception `(cycleGraph 7)ᶜ`
($\overline{C_7}$): connected, `χ = Δ = 4`, `4`-clique-free, and containing no high odd hole. -/
theorem witness_connected_exceptional_compl_cycleGraph_seven :
    (cycleGraph 7)ᶜ.Connected ∧
      (cycleGraph 7)ᶜ.chromaticNumber = (cycleGraph 7)ᶜ.maxDegree ∧
      (cycleGraph 7)ᶜ.CliqueFree (cycleGraph 7)ᶜ.maxDegree ∧
      ¬ HasHighOddHole (cycleGraph 7)ᶜ :=
  ⟨connected_compl_cycleGraph_seven, chromaticNumber_eq_maxDegree_compl_cycleGraph_seven,
    maxDegree_compl_cycleGraph_seven ▸ cliqueFree_four_compl_cycleGraph_seven,
    not_hasHighOddHole_compl_cycleGraph_seven⟩

/-- Explicit disconnected `9`-vertex graph `cliqueWithLeaf 7 ⊕g (⊥ : SimpleGraph Unit)` with
`χ = Δ = 7`. -/
@[expose] def disconnectedSevenWitness : SimpleGraph (Fin 8 ⊕ Unit) :=
  cliqueWithLeaf 7 ⊕g (⊥ : SimpleGraph Unit)

/-- Constructive decidability of adjacency in `disconnectedSevenWitness`. -/
instance instDecidableRelDisconnectedSevenWitness :
    DecidableRel disconnectedSevenWitness.Adj := by
  rintro (a | _) (b | _)
  · exact inferInstanceAs (Decidable ((cliqueWithLeaf 7).Adj a b))
  · exact isFalse (by simp [disconnectedSevenWitness])
  · exact isFalse (by simp [disconnectedSevenWitness])
  · exact isFalse (by simp [disconnectedSevenWitness])

/-- Joint-hypothesis non-vacuity witness on a genuinely disconnected graph for Theorem 1
(`exists_isNClique_or_hasHighOddHole_of_seven_le` and
`exists_isNClique_or_hasHighOddHole_of_five_le`): `disconnectedSevenWitness` is disconnected and
satisfies `χ = Δ = 7`. -/
theorem witness_disconnected_seven_le :
    ¬ disconnectedSevenWitness.Connected ∧
      disconnectedSevenWitness.chromaticNumber = disconnectedSevenWitness.maxDegree ∧
      7 ≤ disconnectedSevenWitness.maxDegree := by
  have hnot_conn : ¬ disconnectedSevenWitness.Connected := fun hconn ↦ by
    obtain ⟨p⟩ := hconn (Sum.inl 0) (Sum.inr ())
    have hreach : ∀ {u v : Fin 8 ⊕ Unit}, disconnectedSevenWitness.Walk u v →
        (∃ a, u = Sum.inl a) → (∃ b, v = Sum.inl b) := fun q hu ↦ by
      induction q with
      | nil => exact hu
      | @cons x y z hxy _ ih =>
        obtain ⟨a, rfl⟩ := hu
        rcases y with b | b
        · exact ih ⟨b, rfl⟩
        · exact absurd hxy (by simp [disconnectedSevenWitness])
    obtain ⟨b, hb⟩ := hreach p ⟨0, rfl⟩
    exact absurd hb (by simp)
  have hdeg_inl : ∀ a : Fin 8,
      disconnectedSevenWitness.degree (Sum.inl a) = (cliqueWithLeaf 7).degree a := fun a ↦ by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ match w with
      | Sum.inl b => b
      | Sum.inr _ => a) ?_ ?_ ?_
    · rintro (b | b) hb
      · rw [mem_neighborFinset] at hb ⊢
        simpa [disconnectedSevenWitness] using hb
      · rw [mem_neighborFinset] at hb
        exact absurd hb (by simp [disconnectedSevenWitness])
    · rintro (b₁ | b₁) hb₁ (b₂ | b₂) hb₂ h
      · exact congrArg Sum.inl h
      · rw [mem_neighborFinset] at hb₂
        exact absurd hb₂ (by simp [disconnectedSevenWitness])
      · rw [mem_neighborFinset] at hb₁
        exact absurd hb₁ (by simp [disconnectedSevenWitness])
      · exact absurd ((mem_neighborFinset disconnectedSevenWitness _ _).mp hb₁)
          (by simp [disconnectedSevenWitness])
    · intro b hb
      exact ⟨Sum.inl b, (mem_neighborFinset disconnectedSevenWitness _ _).mpr
        (by simpa [disconnectedSevenWitness] using hb), rfl⟩
  have hdeg_inr : ∀ u : Unit, disconnectedSevenWitness.degree (Sum.inr u) = 0 := fun u ↦ by
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro (a | a) ha <;>
      exact absurd ((mem_neighborFinset disconnectedSevenWitness _ _).mp ha)
        (by simp [disconnectedSevenWitness])
  have hmax : disconnectedSevenWitness.maxDegree = 7 := by
    refine le_antisymm ?_ ?_
    · refine maxDegree_le_of_forall_degree_le _ _ ?_
      rintro (a | u)
      · rw [hdeg_inl a]
        exact ((cliqueWithLeaf 7).degree_le_maxDegree a).trans
          (maxDegree_cliqueWithLeaf (n := 7) (by decide)).le
      · rw [hdeg_inr u]; omega
    · rw [← maxDegree_cliqueWithLeaf (n := 7) (by decide)]
      obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
        (fun x ↦ (cliqueWithLeaf 7).degree x) Finset.univ_nonempty
      have hle : (cliqueWithLeaf 7).maxDegree ≤ (cliqueWithLeaf 7).degree a :=
        maxDegree_le_of_forall_degree_le _ _ fun x ↦ ha x (Finset.mem_univ x)
      exact hle.trans (by
        rw [← hdeg_inl a]; exact disconnectedSevenWitness.degree_le_maxDegree (Sum.inl a))
  have hchi : disconnectedSevenWitness.chromaticNumber = 7 := by
    refine le_antisymm ?_ ?_
    · have hcol : (cliqueWithLeaf 7).Colorable 7 :=
        chromaticNumber_le_iff_colorable.mp (by rw [chromaticNumber_cliqueWithLeaf (by decide)])
      obtain ⟨c⟩ := hcol
      refine chromaticNumber_le_iff_colorable.mpr ⟨Coloring.mk
        (fun x ↦ match x with
          | Sum.inl a => c a
          | Sum.inr _ => 0) ?_⟩
      rintro (a | u) (b | v) hab
      · exact c.valid (by simpa [disconnectedSevenWitness] using hab)
      · exact absurd hab (by simp [disconnectedSevenWitness])
      · exact absurd hab (by simp [disconnectedSevenWitness])
      · exact absurd hab (by simp [disconnectedSevenWitness])
    · obtain ⟨s, hs⟩ := exists_isNClique_cliqueWithLeaf (n := 7)
      let emb : cliqueWithLeaf 7 ↪g disconnectedSevenWitness :=
        { toFun := Sum.inl
          inj' := Sum.inl_injective
          map_rel_iff' := by simp [disconnectedSevenWitness] }
      have hsG := isNClique_map_embedding emb hs
      have hle : 7 ≤ disconnectedSevenWitness.cliqueNum :=
        hsG.card_eq ▸ hsG.isClique.card_le_cliqueNum
      exact (Nat.cast_le.mpr hle).trans disconnectedSevenWitness.cliqueNum_le_chromaticNumber
  exact ⟨hnot_conn, by rw [hchi, hmax]; rfl, by omega⟩

/-- Joint-hypothesis non-vacuity witness for `exists_isNClique_of_borodinKostochkaConjecture`:
`cliqueWithLeaf 9` satisfies `9 ≤ maxDegree` and `chromaticNumber = maxDegree`. -/
theorem witness_borodinKostochka_premise :
    9 ≤ (cliqueWithLeaf 9).maxDegree ∧
      (cliqueWithLeaf 9).chromaticNumber = (cliqueWithLeaf 9).maxDegree :=
  ⟨by rw [maxDegree_cliqueWithLeaf (by decide)],
    chromaticNumber_eq_maxDegree_cliqueWithLeaf (by decide)⟩

end JointHypothesisWitnesses

end Papers.arxiv_2508_02939
