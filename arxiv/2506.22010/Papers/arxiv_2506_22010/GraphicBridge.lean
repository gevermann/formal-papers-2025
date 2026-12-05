module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Petr A.
   Golovach, Laure Morelle, "Fault-Tolerant Matroid Bases", arXiv:2506.22010,
   https://arxiv.org/abs/2506.22010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22010.Defs
public import PaperLib.Combinatorics.Graph.CycleMatroid
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian

import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# Graphic Matroids: Edge-Connectivity Bridge and Fernandes's `k = 1` Characterization

Bridge between `k`-fault-tolerant bases of graphic cycle matroids and `(k + 1)`-edge-connected
spanning subgraphs, together with Fernandes's `k = 1` Hamiltonian cycle equivalence (`main.tex`
L269–271, L310) for Matthias Bentert, Fedor V. Fomin, Petr A. Golovach, and Laure Morelle,
*Fault-Tolerant Matroid Bases* (`arXiv:2506.22010`).

## Main definitions

- `simpleGraphCycleMatroid`: graphic cycle matroid `(_root_.Graph.ofSimpleGraph G).cycleMatroid`
  of a `SimpleGraph V`.
- `GraphicFTB k`: decision language of pairs `(G, b)` with `b ≥ 1` such that
  `simpleGraphCycleMatroid G.induced` has a `k`-fault-tolerant basis of size at most `b`.
- `encGraphicFTBInstance`: canonical encoding `encPair encGraph encNat`.

## Main results

- `isEdgeConnected_iff_cut_card`: cut-size characterization of `m`-edge-connectivity.
- `cycleMatroid_isFaultTolerantSpanning_iff_isEdgeConnected`: `B` is `k`-fault-tolerant spanning
  in `simpleGraphCycleMatroid G` iff the spanning subgraph on `B` is `(k + 1)`-edge-connected.
- `twoEdgeConnected_card_le_iff_hamCycle`, `graphicFTB_one_iff_hamCycle`: Fernandes's `k = 1`
  Hamiltonian cycle characterization.
-/

public section

open Set Function SimpleGraph Cslib.Complexity Turing.MultiTapeTM
open scoped Matroid

namespace Papers.arxiv_2506_22010

section GraphicConnectivityBridge

variable {V W : Type*}

/-- Graphic cycle matroid of a simple graph `G : SimpleGraph V`, defined via
`Graph.cycleMatroid` on `Graph.ofSimpleGraph G`. -/
noncomputable abbrev simpleGraphCycleMatroid (G : SimpleGraph V) : Matroid (Sym2 V) :=
  (_root_.Graph.ofSimpleGraph G).cycleMatroid

/-- Ground set of `simpleGraphCycleMatroid G`. -/
theorem simpleGraphCycleMatroid_ground (G : SimpleGraph V) :
    (simpleGraphCycleMatroid G).E = G.edgeSet := by
  rw [simpleGraphCycleMatroid, _root_.Graph.cycleMatroid_ground,
    _root_.Graph.edgeSet_ofSimpleGraph]

/-- Rank formula for `simpleGraphCycleMatroid G` on a finite vertex type. -/
theorem simpleGraphCycleMatroid_rank_eq [Finite V] (G : SimpleGraph V) :
    (simpleGraphCycleMatroid G).rank = Nat.card V - Nat.card G.ConnectedComponent := by
  have h := (_root_.Graph.ofSimpleGraph G).cycleMatroid_rank_add_componentCount
  rw [_root_.Graph.componentCount_ofSimpleGraph, _root_.Graph.vertexSet_ofSimpleGraph,
    Set.ncard_univ] at h
  change (simpleGraphCycleMatroid G).rank + Nat.card G.ConnectedComponent = Nat.card V at h
  omega

/-- Deleting edges `D` from a simple graph deletes `D` from its cycle matroid. -/
theorem simpleGraphCycleMatroid_deleteEdges (G : SimpleGraph V) (D : Set (Sym2 V)) :
    simpleGraphCycleMatroid (G.deleteEdges D) = (simpleGraphCycleMatroid G) ＼ D := by
  have hEq : _root_.Graph.ofSimpleGraph (G.deleteEdges D) =
      (_root_.Graph.ofSimpleGraph G).deleteEdges D := by
    refine _root_.Graph.ext (by simp) fun e x y ↦ ?_
    simp only [_root_.Graph.ofSimpleGraph_isLink, _root_.Graph.deleteEdges_isLink,
      SimpleGraph.edgeSet_deleteEdges, mem_sdiff]
    tauto
  rw [simpleGraphCycleMatroid, hEq, _root_.Graph.cycleMatroid_deleteEdges]

/-- Cut-size characterization of `m`-edge-connectivity on a finite simple graph: `H` is
`m`-edge-connected iff every proper nonempty vertex cut `S` has at least `m` crossing edges. -/
theorem isEdgeConnected_iff_cut_card [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (m : ℕ) :
    H.IsEdgeConnected m ↔
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        m ≤ (H.edgeFinset.filter fun e ↦ ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)).card := by
  classical
  rw [SimpleGraph.isEdgeConnected_iff]
  constructor
  · intro hconn S hSne hSuniv
    obtain ⟨u₀, hu₀⟩ := hSne
    have hcomp : ∃ v₀ : V, v₀ ∉ S := by
      by_contra hall
      push Not at hall
      exact hSuniv (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨v₀, hv₀⟩ := hcomp
    let cutF : Finset (Sym2 V) := H.edgeFinset.filter fun e ↦ ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)
    by_contra hlt
    push Not at hlt
    have hcard_lt : (cutF : Set (Sym2 V)).encard < (m : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hlt
    obtain ⟨w⟩ := hconn hcard_lt u₀ v₀
    have hstep : ∀ {a b : V} (p : (H.deleteEdges (cutF : Set (Sym2 V))).Walk a b),
        a ∈ S → b ∉ S → False := by
      intro a b p
      induction p with
      | nil => intro ha hna; exact hna ha
      | @cons x y z hadj p ih =>
        intro hx hz
        by_cases hy : y ∈ S
        · exact ih hy hz
        · rw [SimpleGraph.deleteEdges_adj] at hadj
          have hmem : s(x, y) ∈ cutF := by
            rw [Finset.mem_filter]
            exact ⟨SimpleGraph.mem_edgeFinset.mpr hadj.1, x, hx, y, hy, rfl⟩
          exact hadj.2 hmem
    exact hstep w hu₀ hv₀
  · intro hcut F hFlt u v
    by_contra hnot
    let S : Finset V := Finset.univ.filter fun w ↦ (H.deleteEdges F).Reachable u w
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩
    have hvS : v ∉ S := fun hv ↦ hnot (Finset.mem_filter.mp hv).2
    have hSuniv : S ≠ Finset.univ := fun h ↦ hvS (h ▸ Finset.mem_univ v)
    let cutF : Finset (Sym2 V) := H.edgeFinset.filter fun e ↦ ∃ a ∈ S, ∃ b ∉ S, e = s(a, b)
    have hsub : (cutF : Set (Sym2 V)) ⊆ F := by
      intro e he
      obtain ⟨heH, a, haS, b, hbS, rfl⟩ := Finset.mem_filter.mp he
      by_contra hneF
      have hadj : (H.deleteEdges F).Adj a b :=
        SimpleGraph.deleteEdges_adj.mpr ⟨SimpleGraph.mem_edgeFinset.mp heH, hneF⟩
      have hreach_a : (H.deleteEdges F).Reachable u a := (Finset.mem_filter.mp haS).2
      exact hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hreach_a.trans hadj.reachable⟩)
    have hle : (m : ℕ∞) ≤ F.encard := calc
      (m : ℕ∞) ≤ (cutF.card : ℕ∞) := by exact_mod_cast hcut S ⟨u, huS⟩ hSuniv
      _ = (cutF : Set (Sym2 V)).encard := (Set.encard_coe_eq_coe_finsetCard cutF).symm
      _ ≤ F.encard := Set.encard_le_encard hsub
    exact not_lt.mpr hle hFlt

/-- Rank-preservation in the cycle matroid of a finite connected simple graph is equivalent to
connectedness of the corresponding spanning subgraph. -/
theorem cycleMatroid_eRk_eq_eRank_iff_connected [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) :
    (simpleGraphCycleMatroid G).eRk S = (simpleGraphCycleMatroid G).eRank ↔
      (G.deleteEdges (G.edgeSet \ S)).Connected := by
  have : Nonempty V := hG.nonempty
  have hsub_eq : G.edgeSet \ (G.edgeSet \ S) = S := by
    ext e; simp only [mem_sdiff]; exact ⟨fun ⟨_, h⟩ ↦ by tauto, fun he ↦ ⟨hS he, fun h ↦ h.2 he⟩⟩
  let H := G.deleteEdges (G.edgeSet \ S)
  have hHmat : simpleGraphCycleMatroid H = (simpleGraphCycleMatroid G) ＼ (G.edgeSet \ S) :=
    simpleGraphCycleMatroid_deleteEdges G (G.edgeSet \ S)
  have hHeRk : (simpleGraphCycleMatroid H).eRank = (simpleGraphCycleMatroid G).eRk S := by
    rw [hHmat, Matroid.eRank_def, Matroid.delete_ground, simpleGraphCycleMatroid_ground,
      hsub_eq, Matroid.delete_eRk_eq]
    congr 1
    ext e; simp only [mem_sdiff]; exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, fun h ↦ h.2 he⟩⟩
  have hGcc : Nat.card G.ConnectedComponent = 1 := by
    have : Unique G.ConnectedComponent :=
      ⟨⟨G.connectedComponentMk (Classical.arbitrary V)⟩, fun c ↦ by
        obtain ⟨x, rfl⟩ := c.exists_rep
        exact SimpleGraph.ConnectedComponent.sound (hG.preconnected _ _)⟩
    exact Nat.card_unique
  have hGrank : (simpleGraphCycleMatroid G).rank = Nat.card V - 1 := by
    rw [simpleGraphCycleMatroid_rank_eq, hGcc]
  have hHrank : (simpleGraphCycleMatroid H).rank = Nat.card V - Nat.card H.ConnectedComponent :=
    simpleGraphCycleMatroid_rank_eq H
  have hVpos : 1 ≤ Nat.card V := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  have hHcc_le : Nat.card H.ConnectedComponent ≤ Nat.card V := by
    have hsurj : Function.Surjective H.connectedComponentMk := fun c ↦ c.exists_rep
    exact Nat.card_le_card_of_surjective H.connectedComponentMk hsurj
  have hHcc_pos : 1 ≤ Nat.card H.ConnectedComponent := by
    have : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk (Classical.arbitrary V)⟩
    exact Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  rw [← hHeRk, ← (simpleGraphCycleMatroid H).cast_rank_eq,
    ← (simpleGraphCycleMatroid G).cast_rank_eq, Nat.cast_inj, hHrank, hGrank]
  have hnat_iff : Nat.card V - Nat.card H.ConnectedComponent = Nat.card V - 1 ↔
      Nat.card H.ConnectedComponent = 1 := by omega
  rw [hnat_iff]
  constructor
  · intro h1
    have hsub : Subsingleton H.ConnectedComponent :=
      Finite.card_le_one_iff_subsingleton.mp h1.le
    exact ⟨fun u v ↦ SimpleGraph.ConnectedComponent.exact (hsub.elim _ _)⟩
  · intro hH
    have : Unique H.ConnectedComponent :=
      ⟨⟨H.connectedComponentMk (Classical.arbitrary V)⟩, fun c ↦ by
        obtain ⟨x, rfl⟩ := c.exists_rep
        exact SimpleGraph.ConnectedComponent.sound (hH.preconnected _ _)⟩
    exact Nat.card_unique

/-- **Graphic Matroid Bridge**: On a finite connected simple graph `G`, `B` is `k`-fault-tolerant
spanning in `simpleGraphCycleMatroid G` iff `B ⊆ G.edgeSet` and the spanning subgraph on `B` is
`(k + 1)`-edge-connected. -/
theorem cycleMatroid_isFaultTolerantSpanning_iff_isEdgeConnected [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (k : ℕ) (B : Set (Sym2 V)) :
    IsFaultTolerantSpanning (simpleGraphCycleMatroid G) k B ↔
      B ⊆ G.edgeSet ∧ (G.deleteEdges (G.edgeSet \ B)).IsEdgeConnected (k + 1 : ℕ) := by
  have : Nonempty V := hG.nonempty
  rw [isFaultTolerantSpanning_iff, simpleGraphCycleMatroid_ground, SimpleGraph.isEdgeConnected_iff]
  refine and_congr_right fun hBG ↦ ?_
  constructor
  · intro hF s hs
    have hs_le : s.encard ≤ (k : ℕ∞) := ENat.lt_natCast_add_one_iff.mp hs
    have hF_sub : s ∩ B ⊆ B := inter_subset_right
    have hF_card : (s ∩ B).encard ≤ (k : ℕ∞) := (Set.encard_le_encard inter_subset_left).trans hs_le
    have heRk := hF (s ∩ B) hF_sub hF_card
    have hconn := (cycleMatroid_eRk_eq_eRank_iff_connected hG
      (sdiff_subset.trans hBG)).mp heRk
    have hdel_eq : (G.deleteEdges (G.edgeSet \ B)).deleteEdges s =
        G.deleteEdges (G.edgeSet \ (B \ (s ∩ B))) := by
      rw [SimpleGraph.deleteEdges_deleteEdges]
      ext u v
      simp only [SimpleGraph.deleteEdges_adj, mem_union, mem_sdiff, mem_inter_iff]
      constructor
      · rintro ⟨hadj, hnot⟩
        refine ⟨hadj, fun ⟨_, hn⟩ ↦ hnot ?_⟩
        by_cases hB : s(u, v) ∈ B
        · by_cases hs' : s(u, v) ∈ s
          · exact Or.inr hs'
          · exact absurd ⟨hB, fun h ↦ hs' h.1⟩ hn
        · exact Or.inl ⟨hadj, hB⟩
      · rintro ⟨hadj, hnot⟩
        refine ⟨hadj, fun h ↦ hnot ⟨hadj, ?_⟩⟩
        rintro ⟨hB, hn⟩
        rcases h with ⟨_, hnB⟩ | hs'
        · exact hnB hB
        · exact hn ⟨hs', hB⟩
    rw [hdel_eq]
    exact hconn.preconnected
  · intro hconn F hFB hFk
    have hFlt : F.encard < ((k + 1 : ℕ) : ℕ∞) := ENat.lt_natCast_add_one_iff.mpr hFk
    have hpre := hconn hFlt
    have hdel_eq : G.deleteEdges (G.edgeSet \ (B \ F)) =
        (G.deleteEdges (G.edgeSet \ B)).deleteEdges F := by
      rw [SimpleGraph.deleteEdges_deleteEdges]
      ext u v
      simp only [SimpleGraph.deleteEdges_adj, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hadj, hnot⟩
        refine ⟨hadj, fun h ↦ hnot ⟨hadj, ?_⟩⟩
        rintro ⟨hB, hnF⟩
        rcases h with ⟨_, hnB⟩ | hF'
        · exact hnB hB
        · exact hnF hF'
      · rintro ⟨hadj, hnot⟩
        refine ⟨hadj, fun ⟨_, hn⟩ ↦ hnot ?_⟩
        by_cases hB : s(u, v) ∈ B
        · by_cases hF' : s(u, v) ∈ F
          · exact Or.inr hF'
          · exact absurd ⟨hB, hF'⟩ hn
        · exact Or.inl ⟨hadj, hB⟩
    exact (cycleMatroid_eRk_eq_eRank_iff_connected hG (sdiff_subset.trans hBG)).mpr
      (hdel_eq ▸ ⟨hpre⟩)

/-- Existence of a `k`-fault-tolerant basis of size at most `b` in `simpleGraphCycleMatroid G`
is equivalent to existence of a `(k + 1)`-edge-connected spanning subgraph with at most `b`
edges. -/
theorem cycleMatroid_hasFTB_le_iff_exists_isEdgeConnected [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (k b : ℕ) :
    (∃ B, IsFaultTolerantBasis (simpleGraphCycleMatroid G) k B ∧ B.encard ≤ b) ↔
      ∃ B ⊆ G.edgeSet, (G.deleteEdges (G.edgeSet \ B)).IsEdgeConnected (k + 1 : ℕ) ∧
        B.encard ≤ b := by
  have : (simpleGraphCycleMatroid G).Finite :=
    ⟨(Set.toFinite G.edgeSet).subset (by rw [simpleGraphCycleMatroid_ground])⟩
  constructor
  · rintro ⟨B, hB, hcard⟩
    obtain ⟨hBG, hconn⟩ :=
      (cycleMatroid_isFaultTolerantSpanning_iff_isEdgeConnected hG k B).mp hB.spanning
    exact ⟨B, hBG, hconn, hcard⟩
  · rintro ⟨B, hBG, hconn, hcard⟩
    have hsp : IsFaultTolerantSpanning (simpleGraphCycleMatroid G) k B :=
      (cycleMatroid_isFaultTolerantSpanning_iff_isEdgeConnected hG k B).mpr ⟨hBG, hconn⟩
    have hex : HasFaultTolerantBasis (simpleGraphCycleMatroid G) k :=
      (hasFaultTolerantBasis_iff_exists_spanning (M := simpleGraphCycleMatroid G) (k := k)).mpr
        ⟨B, hsp⟩
    obtain ⟨B₀, hB₀⟩ := hasFaultTolerantBasis_iff.mp hex
    exact ⟨B₀, hB₀, ((isFaultTolerantBasis_iff.mp hB₀).2 B hsp).trans hcard⟩

/-- One direction of transporting `(k + 1)`-edge-connected spanning subgraphs across a graph
isomorphism. -/
private theorem iso_exists_isEdgeConnected_mp {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (k b : ℕ) :
    (∃ S ⊆ G.edgeSet, (G.deleteEdges (G.edgeSet \ S)).IsEdgeConnected (k + 1 : ℕ) ∧
        S.encard ≤ b) →
      (∃ S ⊆ H.edgeSet, (H.deleteEdges (H.edgeSet \ S)).IsEdgeConnected (k + 1 : ℕ) ∧
        S.encard ≤ b) := by
  rintro ⟨S, hSG, hconn, hcard⟩
  let S' : Set (Sym2 W) := Sym2.map f '' S
  have hS'G : S' ⊆ H.edgeSet := by
    rintro _ ⟨x, hxS, rfl⟩
    induction x using Sym2.ind with
    | _ u v =>
      change H.Adj (f u) (f v)
      exact f.map_rel_iff.mpr (hSG hxS)
  have hcard' : S'.encard ≤ b := (Set.encard_image_le (Sym2.map f) S).trans hcard
  have hiso : (G.deleteEdges (G.edgeSet \ S)) ≃g (H.deleteEdges (H.edgeSet \ S')) :=
    { toEquiv := f.toEquiv
      map_rel_iff' := by
        intro u v
        simp only [SimpleGraph.deleteEdges_adj, mem_sdiff, SimpleGraph.mem_edgeSet]
        have hmem : s(f u, f v) ∈ S' ↔ s(u, v) ∈ S := by
          constructor
          · rintro ⟨x, hxS, hfx⟩
            have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
            have : x = s(u, v) := hinj (hfx.trans rfl)
            exact this ▸ hxS
          · intro h; exact ⟨s(u, v), h, rfl⟩
        simp [hmem, f.map_rel_iff] }
  have hconn' : (H.deleteEdges (H.edgeSet \ S')).IsEdgeConnected (k + 1 : ℕ) := by
    intro x y
    have hxy := hconn (hiso.symm x) (hiso.symm y)
    rw [← hiso.apply_symm_apply x, ← hiso.apply_symm_apply y]
    exact (SimpleGraph.Iso.isEdgeReachable_iff hiso (hiso.symm x) (hiso.symm y)).mpr hxy
  exact ⟨S', hS'G, hconn', hcard'⟩

/-- Graph isomorphisms preserve existence of `(k + 1)`-edge-connected spanning subgraphs of size
at most `b`. -/
theorem iso_exists_isEdgeConnected_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k b : ℕ) :
    (∃ B ⊆ G.edgeSet, (G.deleteEdges (G.edgeSet \ B)).IsEdgeConnected (k + 1 : ℕ) ∧
        B.encard ≤ b) ↔
      (∃ B ⊆ H.edgeSet, (H.deleteEdges (H.edgeSet \ B)).IsEdgeConnected (k + 1 : ℕ) ∧
        B.encard ≤ b) :=
  ⟨iso_exists_isEdgeConnected_mp e k b, iso_exists_isEdgeConnected_mp e.symm k b⟩

/-- Decision language for Observation 1 (`obs:hard-k`): pairs `(G, b)` with `b ≥ 1` such that
the graphic matroid `simpleGraphCycleMatroid G.induced` has a `k`-fault-tolerant basis of size at
most `b`. -/
def GraphicFTB (k : ℕ) : Set (Cslib.Complexity.Graph × ℕ) :=
  { inst | 1 ≤ inst.2 ∧
    ∃ B, IsFaultTolerantBasis (simpleGraphCycleMatroid inst.1.induced) k B ∧ B.encard ≤ inst.2 }

/-- Canonical polynomial-time encoding of `GraphicFTB` instances. -/
abbrev encGraphicFTBInstance : Cslib.Complexity.Graph × ℕ ↪ List Bool :=
  encPair encGraph encNat

/-- Membership characterization for `GraphicFTB`. -/
theorem mem_graphicFTB_iff (k : ℕ) (inst : Cslib.Complexity.Graph × ℕ) :
    inst ∈ GraphicFTB k ↔
      1 ≤ inst.2 ∧
        ∃ B, IsFaultTolerantBasis (simpleGraphCycleMatroid inst.1.induced) k B ∧
          B.encard ≤ inst.2 := by
  rfl

end GraphicConnectivityBridge

section FernandesHamCycle

variable {V : Type*}

/-- Helper: every finite connected `2`-regular simple graph on `n ≥ 3` vertices admits a
Hamiltonian cycle. -/
private theorem exists_hamCycle_of_connected_two_regular [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn : H.Connected)
    (hreg : ∀ v : V, H.degree v = 2) :
    ∃ c : List V, c.Nodup ∧ (∀ v, v ∈ c) ∧ (c : Cycle V).Chain H.Adj := by
  classical
  have hother : ∀ u p : V, H.Adj u p → ∃ q : V, q ≠ p ∧ H.Adj u q ∧
      ∀ w : V, H.Adj u w → w = p ∨ w = q := by
    intro u p hup
    have hcard : (H.neighborFinset u).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    have hp : p ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u p).mpr hup
    have h1 : ((H.neighborFinset u).erase p).card = 1 := by
      rw [Finset.card_erase_of_mem hp, hcard]
    obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp h1
    have hqmem : q ∈ (H.neighborFinset u).erase p := hqeq ▸ Finset.mem_singleton_self q
    obtain ⟨hqp, hqu⟩ := Finset.mem_erase.mp hqmem
    refine ⟨q, hqp, (SimpleGraph.mem_neighborFinset H u q).mp hqu, fun w hwu ↦ ?_⟩
    by_cases hwp : w = p
    · exact Or.inl hwp
    · have hwmem : w ∈ (H.neighborFinset u).erase p :=
        Finset.mem_erase.mpr ⟨hwp, (SimpleGraph.mem_neighborFinset H u w).mpr hwu⟩
      rw [hqeq, Finset.mem_singleton] at hwmem
      exact Or.inr hwmem
  have hex_len : ∃ m : ℕ, ∃ p : List V, p.Nodup ∧ p.IsChain H.Adj ∧ p.length = m ∧ 2 ≤ m := by
    obtain ⟨u₀⟩ := hconn.nonempty
    have hpos : 0 < (H.neighborFinset u₀).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u₀]; omega
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hpos
    have hadj : H.Adj u₀ u₁ := (SimpleGraph.mem_neighborFinset H u₀ u₁).mp hu₁
    exact ⟨2, [u₀, u₁], by simp [hadj.ne], by simp [hadj], rfl, le_rfl⟩
  let Pset : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun m ↦
    ∃ p : List V, p.Nodup ∧ p.IsChain H.Adj ∧ p.length = m ∧ 2 ≤ m
  have hPne : Pset.Nonempty := by
    obtain ⟨m, p, hnd, hch, hlen, h2⟩ := hex_len
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, p, hnd, hch, hlen, h2⟩⟩
    have hle : p.length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
    omega
  have hmax_mem : Pset.max' hPne ∈ Pset := Finset.max'_mem Pset hPne
  obtain ⟨p, hpnd, hpch, hplen, hp2⟩ := (Finset.mem_filter.mp hmax_mem).2
  have hp_max : ∀ q : List V, q.Nodup → q.IsChain H.Adj → 2 ≤ q.length → q.length ≤ p.length := by
    intro q hqnd hqch hq2
    have hle : q.length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hqnd]; exact Finset.card_le_univ _
    have hmem : q.length ∈ Pset :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), q, hqnd, hqch, rfl, hq2⟩
    rw [hplen]
    exact Finset.le_max' Pset q.length hmem
  have hne_nil : p ≠ [] := by intro h; rw [h, List.length_nil] at hplen; omega
  let v₀ := p[0]'(by omega)
  let v_last := p[p.length - 1]'(by omega)
  have hlast_prev : H.Adj v_last (p[p.length - 2]'(by omega)) := by
    have h := List.isChain_iff_getElem.mp hpch (p.length - 2) (by omega)
    have hidx : p.length - 2 + 1 = p.length - 1 := by omega
    simp only [hidx] at h
    exact h.symm
  obtain ⟨q, hqne, hqadj, _⟩ := hother v_last (p[p.length - 2]'(by omega)) hlast_prev
  have hq_in_p : q ∈ p := by
    by_contra hqnot
    have hnd' : (p ++ [q]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hpnd, List.nodup_singleton q, fun a ha b hb ↦ by
        rw [List.mem_singleton.mp hb]; exact fun h ↦ hqnot (h ▸ ha)⟩
    have hch' : (p ++ [q]).IsChain H.Adj := by
      rw [List.isChain_append]
      refine ⟨hpch, List.isChain_singleton q, fun x hx y hy ↦ ?_⟩
      rw [List.getLast?_eq_some_getLast hne_nil, Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy, List.getLast_eq_getElem]
      exact hqadj
    have hle := hp_max (p ++ [q]) hnd' hch' (by simp; omega)
    simp at hle
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hq_in_p
  have hq_eq_v₀ : q = v₀ := by
    by_contra hne0
    have hidx_pos : 0 < idx := by
      by_contra h0
      have hi0 : idx = 0 := by omega
      subst hi0; exact hne0 hidx_eq.symm
    have hidx_lt_last : idx < p.length - 1 := by
      by_contra hge
      have hil : idx = p.length - 1 := by omega
      subst hil
      exact hqadj.ne hidx_eq
    have ha1 : H.Adj q (p[idx - 1]'(by omega)) := by
      rw [← hidx_eq]
      have h := List.isChain_iff_getElem.mp hpch (idx - 1) (by omega)
      have h1 : idx - 1 + 1 = idx := by omega
      simp only [h1] at h
      exact h.symm
    have ha2 : H.Adj q (p[idx + 1]'(by omega)) := by
      rw [← hidx_eq]
      exact List.isChain_iff_getElem.mp hpch idx (by omega)
    have hne12 : p[idx - 1]'(by omega) ≠ p[idx + 1]'(by omega) := fun heq ↦ by
      have := (hpnd.getElem_inj_iff (i := idx - 1) (j := idx + 1) (hi := by omega)
        (hj := by omega)).mp heq
      omega
    obtain ⟨w', _, _, hwall⟩ := hother q (p[idx - 1]'(by omega)) ha1
    have hw'eq : w' = p[idx + 1]'(by omega) :=
      (hwall _ ha2).resolve_left hne12.symm |>.symm
    have hvl_mem := hwall v_last hqadj.symm
    rw [hw'eq] at hvl_mem
    rcases hvl_mem with h1 | h2
    · have := (hpnd.getElem_inj_iff (i := p.length - 1) (j := idx - 1) (hi := by omega)
        (hj := by omega)).mp h1
      omega
    · have h2' := (hpnd.getElem_inj_iff (i := p.length - 1) (j := idx + 1) (hi := by omega)
        (hj := by omega)).mp h2
      have hidx_eq' : idx = p.length - 2 := by omega
      subst hidx_eq'
      exact hqne hidx_eq.symm
  have hclose : H.Adj v_last v₀ := hq_eq_v₀ ▸ hqadj
  have hcyc : (p : Cycle V).Chain H.Adj := by
    rw [Cycle.chain_coe_iff_isChain_append_take_one]
    have htake : p.take 1 = [v₀] := by
      cases p with
      | nil => exact absurd rfl hne_nil
      | cons a tl => rfl
    rw [htake, List.isChain_append]
    refine ⟨hpch, List.isChain_singleton v₀, fun x hx y hy ↦ ?_⟩
    rw [List.getLast?_eq_some_getLast hne_nil, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy, List.getLast_eq_getElem]
    exact hclose
  have hp3 : 3 ≤ p.length := by
    by_contra hlt
    have h2 : p.length = 2 := by omega
    have : v₀ = p[p.length - 2]'(by omega) := by dsimp only [v₀]; congr 1; omega
    exact hqne (hq_eq_v₀.trans this)
  have hclosed_nbhd : ∀ u ∈ p, ∀ w : V, H.Adj u w → w ∈ p := by
    intro u hu w huw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    let prev := p[if i = 0 then p.length - 1 else i - 1]'(by split_ifs <;> omega)
    let next := p[if i + 1 = p.length then 0 else i + 1]'(by split_ifs <;> omega)
    have hprev_adj : H.Adj p[i] prev := by
      dsimp only [prev]
      split_ifs with hi0
      · subst hi0; exact hclose.symm
      · have h := List.isChain_iff_getElem.mp hpch (i - 1) (by omega)
        have h1 : i - 1 + 1 = i := by omega
        simp only [h1] at h
        exact h.symm
    have hnext_adj : H.Adj p[i] next := by
      dsimp only [next]
      split_ifs with hil
      · have hi' : i = p.length - 1 := by omega
        subst hi'; exact hclose
      · exact List.isChain_iff_getElem.mp hpch i (by omega)
    have hpn_ne : prev ≠ next := by
      intro heq
      have hidx := (hpnd.getElem_inj_iff
        (i := if i = 0 then p.length - 1 else i - 1)
        (j := if i + 1 = p.length then 0 else i + 1)
        (hi := by split_ifs <;> omega) (hj := by split_ifs <;> omega)).mp heq
      split_ifs at hidx <;> omega
    obtain ⟨w', _, _, hwall⟩ := hother p[i] prev hprev_adj
    have hw'eq : w' = next := (hwall next hnext_adj).resolve_left hpn_ne.symm |>.symm
    rcases (hw'eq ▸ hwall w huw) with rfl | rfl
    · exact List.getElem_mem _
    · exact List.getElem_mem _
  have hall : ∀ v : V, v ∈ p := by
    intro v
    obtain ⟨walk⟩ := hconn.preconnected v₀ v
    have hreach : ∀ {a b : V} (q : H.Walk a b), a ∈ p → b ∈ p := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hclosed_nbhd _ ha _ hadj)
    exact hreach walk (List.getElem_mem _)
  exact ⟨p, hpnd, hall, hcyc⟩

/-- **Fernandes (1998) `k = 1` Equivalence (`main.tex` L310)**: On a finite connected simple graph
`G` with `n ≥ 3` vertices, `simpleGraphCycleMatroid G` has a `1`-fault-tolerant basis of size at
most `n` if and only if `G` has a Hamiltonian cycle. -/
theorem twoEdgeConnected_card_le_iff_hamCycle [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (∃ B, IsFaultTolerantBasis (simpleGraphCycleMatroid G) 1 B ∧ B.encard ≤ Fintype.card V) ↔
      ∃ c : List V, c.Nodup ∧ (∀ v, v ∈ c) ∧ (c : Cycle V).Chain G.Adj := by
  classical
  rw [cycleMatroid_hasFTB_le_iff_exists_isEdgeConnected hG 1 (Fintype.card V)]
  constructor
  · rintro ⟨B, hBG, hconn2, hcard⟩
    let H := G.deleteEdges (G.edgeSet \ B)
    have hHedge : H.edgeSet = B := by
      ext e
      simp only [H, SimpleGraph.edgeSet_deleteEdges, mem_sdiff]
      exact ⟨fun ⟨heG, h⟩ ↦ by by_contra hnB; exact h ⟨heG, hnB⟩,
        fun heB ↦ ⟨hBG heB, fun h ↦ h.2 heB⟩⟩
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hdeg_ge : ∀ v : V, 2 ≤ H.degree v := fun v ↦ by
      have := hconn2.le_degree (u := v)
      exact_mod_cast this
    have hcard_le : H.edgeFinset.card ≤ Fintype.card V := by
      rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard,
        SimpleGraph.coe_edgeFinset, hHedge]
      exact hcard
    have hsum : ∑ v : V, H.degree v = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
    have hreg : ∀ v : V, H.degree v = 2 := by
      intro v
      by_contra hne
      have hgt : 3 ≤ H.degree v := by have := hdeg_ge v; omega
      have hsum_gt : 2 * Fintype.card V < ∑ u : V, H.degree u := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun u : V ↦ H.degree u) (Finset.mem_univ v)
        have hrest : 2 * (Fintype.card V - 1) ≤ ∑ u ∈ Finset.univ.erase v, H.degree u := by
          calc 2 * (Fintype.card V - 1)
              = ∑ _u ∈ Finset.univ.erase v, 2 := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ v), Nat.mul_comm]
            _ ≤ ∑ u ∈ Finset.univ.erase v, H.degree u := Finset.sum_le_sum fun u _ ↦ hdeg_ge u
        omega
      omega
    have hHconn : H.Connected := by
      have : Nonempty V := hG.nonempty
      exact hconn2.connected (by decide)
    obtain ⟨c, hcnd, hcall, hccyc⟩ := exists_hamCycle_of_connected_two_regular hHconn hreg
    refine ⟨c, hcnd, hcall, ?_⟩
    rw [Cycle.chain_coe_iff_isChain_append_take_one] at hccyc ⊢
    exact hccyc.imp fun _ _ h ↦ (SimpleGraph.deleteEdges_adj.mp h).1
  · rintro ⟨c, hcnd, hcall, hccyc⟩
    have hclen : c.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hcnd]
      congr 1; ext v; simp [hcall v]
    have hch := Cycle.chain_coe_iff_isChain_append_take_one.mp hccyc
    let c' := c ++ c.take 1
    have hc'len : c'.length = c.length + 1 := by
      simp only [c', List.length_append, List.length_take]
      omega
    let eOf : Fin c.length → Sym2 V := fun i ↦
      s(c[i.1], c[(i.1 + 1) % c.length]'(Nat.mod_lt _ (by omega)))
    have heOf_adj : ∀ i : Fin c.length,
        G.Adj c[i.1] (c[(i.1 + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
      intro ⟨i, hi⟩
      have hstep := List.isChain_iff_getElem.mp hch i (by
        change i + 1 < c'.length; omega)
      have hl : (c ++ c.take 1)[i]'(by change i < c'.length; omega) = c[i] :=
        List.getElem_append_left hi
      have hr : (c ++ c.take 1)[i + 1]'(by change i + 1 < c'.length; omega) =
          c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)) := by
        by_cases hlast : i + 1 < c.length
        · rw [List.getElem_append_left hlast]
          congr 1
          exact (Nat.mod_eq_of_lt hlast).symm
        · have hi_eq : i + 1 = c.length := by omega
          rw [List.getElem_append_right (by omega)]
          have h0 : i + 1 - c.length = 0 := by omega
          have hm : (i + 1) % c.length = 0 := by rw [hi_eq, Nat.mod_self]
          simp only [h0, hm, List.getElem_take]
      rwa [hl, hr] at hstep
    let Bfin : Finset (Sym2 V) := Finset.univ.image eOf
    let B : Set (Sym2 V) := (Bfin : Set (Sym2 V))
    have hBG : B ⊆ G.edgeSet := by
      intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact heOf_adj i
    have hBcard : B.encard ≤ Fintype.card V := by
      rw [Set.encard_coe_eq_coe_finsetCard, ← hclen]
      exact_mod_cast (Finset.card_image_le.trans (by simp))
    let H := G.deleteEdges (G.edgeSet \ B)
    have hH_adj : ∀ i : Fin c.length,
        H.Adj c[i.1] (c[(i.1 + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
      intro i
      refine SimpleGraph.deleteEdges_adj.mpr ⟨heOf_adj i, fun h ↦ h.2 ?_⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hconn2 : H.IsEdgeConnected (1 + 1 : ℕ) := by
      rw [isEdgeConnected_iff_cut_card]
      intro S hSne hSuniv
      obtain ⟨u, huS⟩ := hSne
      have hcomp : ∃ v : V, v ∉ S := by
        by_contra hall; push Not at hall; exact hSuniv (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨v, hvS⟩ := hcomp
      obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp (hcall u)
      obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp (hcall v)
      have hcross : ∀ (P : V → Prop) (a b : ℕ) (ha : a < c.length) (hb : b < c.length),
          P c[a] → ¬ P c[b] →
          ∃ i : Fin c.length, P c[i.1] ∧
            ¬ P (c[(i.1 + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
        intro P a b ha hb hPa hPb
        let dist := (b + c.length - a) % c.length
        have hwalk : ∀ d : ℕ, ∀ x : ℕ, (hx : x < c.length) → P c[x] →
            ¬ P (c[(x + d) % c.length]'(Nat.mod_lt _ (by omega))) →
            ∃ i : Fin c.length, P c[i.1] ∧
              ¬ P (c[(i.1 + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
          intro d
          induction d with
          | zero =>
            intro x hx hPx hPnx
            have hmod : (x + 0) % c.length = x := by rw [Nat.add_zero, Nat.mod_eq_of_lt hx]
            have hEq : c[(x + 0) % c.length]'(Nat.mod_lt _ (by omega)) = c[x] := by
              congr 1
            exact absurd hPx (hEq ▸ hPnx)
          | succ d ih =>
            intro x hx hPx hPnx
            let y := (x + 1) % c.length
            have hy : y < c.length := Nat.mod_lt _ (by omega)
            by_cases hPy : P c[y]
            · apply ih y hy hPy
              have hmod : (y + d) % c.length = (x + (d + 1)) % c.length := by
                dsimp only [y]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 d]
              simpa only [hmod] using hPnx
            · exact ⟨⟨x, hx⟩, hPx, hPy⟩
        refine hwalk dist a ha hPa ?_
        have hmod : (a + dist) % c.length = b := by
          dsimp only [dist]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h1 : a + (b + c.length - a) = b + c.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
        simpa only [hmod] using hPb
      obtain ⟨i₁, hi₁S, hi₁nS⟩ := hcross (· ∈ S) iu iv hiu hiv huS hvS
      obtain ⟨i₂, hi₂nS, hi₂S⟩ := hcross (· ∉ S) iv iu hiv hiu hvS (not_not.mpr huS)
      rw [not_not] at hi₂S
      have hmem₁ : eOf i₁ ∈ H.edgeFinset.filter fun e ↦ ∃ a ∈ S, ∃ b ∉ S, e = s(a, b) := by
        rw [Finset.mem_filter]
        exact ⟨SimpleGraph.mem_edgeFinset.mpr (hH_adj i₁), c[i₁.1], hi₁S, _, hi₁nS, rfl⟩
      have hmem₂ : eOf i₂ ∈ H.edgeFinset.filter fun e ↦ ∃ a ∈ S, ∃ b ∉ S, e = s(a, b) := by
        rw [Finset.mem_filter]
        refine ⟨SimpleGraph.mem_edgeFinset.mpr (hH_adj i₂),
          c[(i₂.1 + 1) % c.length]'(Nat.mod_lt _ (by omega)), hi₂S, c[i₂.1], hi₂nS, Sym2.eq_swap⟩
      have hne_edges : eOf i₁ ≠ eOf i₂ := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hi₂nS (h1 ▸ hi₁S)
        · have hidx1 : i₁.1 = (i₂.1 + 1) % c.length :=
            (hcnd.getElem_inj_iff (hi := i₁.2) (hj := Nat.mod_lt _ (by omega))).mp h1
          have hidx2 : (i₁.1 + 1) % c.length = i₂.1 :=
            (hcnd.getElem_inj_iff (hi := Nat.mod_lt _ (by omega)) (hj := i₂.2)).mp h2
          have hmod2 : (i₂.1 + 2) % c.length = i₂.1 := by
            have : (i₁.1 + 1) % c.length = ((i₂.1 + 1) % c.length + 1) % c.length := by
              rw [hidx1]
            rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc] at hidx2
            exact hidx2
          have hlt2 : 2 < c.length := by omega
          by_cases hwrap : i₂.1 + 2 < c.length
          · rw [Nat.mod_eq_of_lt hwrap] at hmod2; omega
          · have hsub : (i₂.1 + 2) % c.length = i₂.1 + 2 - c.length := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hmod2; omega
      have htwo : ({eOf i₁, eOf i₂} : Finset (Sym2 V)) ⊆
          H.edgeFinset.filter fun e ↦ ∃ a ∈ S, ∃ b ∉ S, e = s(a, b) := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | h2
        · exact hmem₁
        · rw [Finset.mem_singleton.mp h2]; exact hmem₂
      calc 2 = ({eOf i₁, eOf i₂} : Finset (Sym2 V)).card := (Finset.card_pair hne_edges).symm
        _ ≤ _ := Finset.card_le_card htwo
    exact ⟨B, hBG, hconn2, hBcard⟩

/-- **Fernandes (1998) `k = 1` Equivalence on `Cslib.Complexity.Graph`**: A connected graph `G`
on `n ≥ 3` distinct vertices belongs to `HamCycle` iff `(G, n) ∈ GraphicFTB 1`. -/
theorem graphicFTB_one_iff_hamCycle (G : Cslib.Complexity.Graph) (hconn : G.induced.Connected)
    (hn : 3 ≤ G.vertices.toFinset.card) :
    G ∈ HamCycle ↔ (G, G.vertices.toFinset.card) ∈ GraphicFTB 1 := by
  rw [mem_graphicFTB_iff, mem_HamCycle_iff]
  have hcard : Fintype.card {v // v ∈ G.vertices} = G.vertices.toFinset.card :=
    Cslib.Complexity.Graph.card_vertexSubtype G
  rw [← hcard, twoEdgeConnected_card_le_iff_hamCycle hconn (by omega)]
  refine ⟨fun ⟨p, hpnd, hpV, hp3, hpcyc⟩ ↦ ?_, fun ⟨_, c, hcnd, hcall, hccyc⟩ ↦ ?_⟩
  · refine ⟨by omega, p.attach.map (fun x ↦ ⟨x.1, (hpV x.1).mp x.2⟩), ?_, ?_, ?_⟩
    · refine List.Nodup.map ?_ hpnd.attach
      intro a b hab
      exact Subtype.ext (congrArg (Subtype.val (p := (· ∈ G.vertices))) hab)
    · intro ⟨v, hv⟩
      exact List.mem_map.mpr ⟨⟨v, (hpV v).mpr hv⟩, List.mem_attach _ _, rfl⟩
    · rw [Cycle.chain_coe_iff_isChain_append_take_one] at hpcyc ⊢
      have hmap_eq : (p.attach.map fun x ↦ (⟨x.1, (hpV x.1).mp x.2⟩ : {v // v ∈ G.vertices})) ++
          (p.attach.map fun x ↦ (⟨x.1, (hpV x.1).mp x.2⟩ : {v // v ∈ G.vertices})).take 1 =
          (p ++ p.take 1).attach.map
            (fun x ↦ (⟨x.1, (hpV x.1).mp (by
              rcases List.mem_append.mp x.2 with h | h
              · exact h
              · exact List.mem_of_mem_take h)⟩ : {v // v ∈ G.vertices})) := by
        refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
        apply Subtype.ext
        by_cases hi : i < p.length
        · simp [List.getElem_append_left, hi]
        · simp only [List.length_map, List.length_attach, List.length_append,
            List.length_take] at h1
          have h0 : i - p.length = 0 := by omega
          rw [List.getElem_append_right (by simpa using hi)]
          simp only [List.getElem_take, List.getElem_map, List.getElem_attach]
          rw [List.getElem_append_right (by omega)]
          simp [h0, List.getElem_take]
      rw [hmap_eq]
      rw [List.isChain_iff_getElem] at hpcyc ⊢
      intro i hi
      simp only [List.length_map, List.length_attach] at hi
      simp only [List.getElem_map, List.getElem_attach]
      exact (Cslib.Complexity.Graph.induced_adj).mpr (hpcyc i hi)
  · refine ⟨c.map Subtype.val, hcnd.map Subtype.val_injective, fun v ↦ ?_, ?_, ?_⟩
    · constructor
      · rintro h
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
        exact x.2
      · intro hv
        exact List.mem_map.mpr ⟨⟨v, hv⟩, hcall ⟨v, hv⟩, rfl⟩
    · rw [List.length_map, ← List.toFinset_card_of_nodup hcnd]
      have hfull : c.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦
        List.mem_toFinset.mpr (hcall x)
      rw [hfull, Finset.card_univ, hcard]
      exact hn
    · rw [Cycle.chain_coe_iff_isChain_append_take_one] at hccyc ⊢
      rw [← List.map_take, ← List.map_append]
      rw [List.isChain_iff_getElem] at hccyc ⊢
      intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact (Cslib.Complexity.Graph.induced_adj).mp (hccyc i hi)

end FernandesHamCycle

end Papers.arxiv_2506_22010
