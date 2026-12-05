module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Eulerian
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2502_02915.Walks

import Mathlib.Tactic.TFAE
import TauCeti.Combinatorics.Graph.Serre.Path.Basic

/-!
# Eulerian Graph Characterization and Counting Reductions

Five-way homological characterization of Eulerian graphs (`P:eulerian`, `tfae_eulerian`),
undirected Eulerian cycle counting reduction (`L:eulerian`, `mul_ec_eq_circuitCountFull`,
`ec_eq_circuitCountFull_div`), and directed Eulerian cycle counting characterization for `t ≥ 3`
(`allOnesO_mem_homology₁_of_balanced`, `mul_ecDir_eq_circuitCountFull`,
`ecDir_eq_circuitCountFull_div`).

## Main declarations

* `IsBridgelessAt`, `isBridgelessAt_def`, `isBridgelessAt_iff_not_isBridge`,
  `exists_spanningTree_not_mem_of_isBridgelessAt`: edge-deletion connectivity and bridge-avoiding
  spanning trees.
* `nonempty_eulerianCircuit_iff_hasEulerianCircuit`, `tfae_eulerian`: equivalence of
  Eulerian circuits, even vertex degrees, `allOnes ∈ H₁(Γ, ZMod 2)`, `ρ_T⁻¹(𝟙_T) = 𝟙`,
  and bridgeless spanning-tree independence (`P:eulerian`).
* `eulerianCircuitEquivCircuitAllOnes`, `eulerianCircuitEquivClosedWalkAllOnes`,
  `mul_ec_eq_circuitCountFull`, `mul_ec_eq_closedWalkCountFull`, `ec_eq_circuitCountFull_div`,
  `ec_eq_closedWalkCountFull_div`: reduction `ec Γ = N_2(𝟙, m)/m = N~_2(𝟙, m)/m` (`L:eulerian`).
* `allOnesO_mem_homology₁_iff`, `allOnesO_mem_homology₁_of_balanced`, `rhoT_allOnesO`,
  `directedEulerianCircuitEquivCircuitAllOnesO`, `directedEulerianCircuitEquivClosedWalkAllOnesO`,
  `mul_ecDir_eq_circuitCountFull`, `mul_ecDir_eq_closedWalkCountFull`,
  `ecDir_eq_circuitCountFull_div`, `ecDir_eq_closedWalkCountFull_div`: directed characterization
  for `t ≥ 3`.

## Source correspondence

Source file: `CountingEuerian.tex`:
* Section 4: `tfae_eulerian`.
* Section 4: `mul_ec_eq_circuitCountFull`, `mul_ec_eq_closedWalkCountFull`,
  `ec_eq_circuitCountFull_div`, `ec_eq_closedWalkCountFull_div`.
* Section 4 (`\label{T:directed_eulerian}`, proof lines 473–476):
  `allOnesO_mem_homology₁_of_balanced`, `ecDir_eq_circuitCountFull_div`,
  `ecDir_eq_closedWalkCountFull_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02915

open Finset TauCeti TauCeti.SerreGraph

/-! ### Bridgelessness, Eulerian Characterization (`P:eulerian`), and Undirected `L:eulerian` -/

/-- Deleting the undirected edge `q` leaves `Γ` connected. -/
def IsBridgelessAt (Γ : SerreGraph) (q : Γ.Edge) : Prop :=
  (Γ.restrict {e : Γ.E | Γ.edge e ≠ q} fun e he => by simpa using he).Connected

/-- Unfolding characterization of `IsBridgelessAt`. -/
theorem isBridgelessAt_def (Γ : SerreGraph) (q : Γ.Edge) :
    IsBridgelessAt Γ q ↔
      (Γ.restrict {e : Γ.E | Γ.edge e ≠ q} fun e he => by simpa using he).Connected :=
  Iff.rfl

private theorem path_edges_toWalk {Γ : SerreGraph} {a b : Γ.V} (p : Γ.Path a b) :
    (Path.toWalk Γ p).edges = (Path.darts Γ p).map Γ.edge := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Path.edges_toWalk_cons, Path.darts_cons, List.map_append, List.map_singleton, ih]

/-- For a connected Serre graph, `IsBridgelessAt Γ q` is equivalent to `¬ Γ.toGraph.IsBridge q`. -/
theorem isBridgelessAt_iff_not_isBridge {Γ : SerreGraph} (hconn : Γ.Connected) (q : Γ.Edge) :
    IsBridgelessAt Γ q ↔ ¬ Γ.toGraph.IsBridge q := by
  let S : Set Γ.E := {e : Γ.E | Γ.edge e ≠ q}
  have hS : ∀ e ∈ S, Γ.rev e ∈ S := fun e he => by simpa [S] using he
  have hr : (Γ.restrict S hS).Connected ↔ (Γ.toGraph.deleteEdges {q}).Connected := by
    rw [connected_iff, preconnected_iff, Graph.connected_iff_forall_reachable]
    simp only [Graph.vertexSet_deleteEdges, vertexSet_toGraph, Set.mem_univ, true_implies]
    refine and_congr ⟨fun ⟨v⟩ => ⟨v, trivial⟩, fun ⟨v, _⟩ => ⟨v⟩⟩
      ⟨fun h a b => ?_, fun h a b => ?_⟩
    · obtain ⟨p⟩ := h a b
      let p' : Γ.Path a b := (Γ.restrictInclusion S hS).toPrefunctor.mapPath p
      refine Graph.reachable_deleteEdges_iff_exists_walk.mpr
        ⟨by simp, Path.toWalk Γ p', fun q' hq' => ?_⟩
      rw [path_edges_toWalk, List.mem_map] at hq'
      obtain ⟨e, he, rfl⟩ := hq'; exact Γ.mem_of_mem_darts_mapPath S hS p he
    · obtain ⟨-, w, hw⟩ := Graph.reachable_deleteEdges_iff_exists_walk.mp (@h a b)
      obtain ⟨r, hrw⟩ := Γ.exists_path_toWalk w
      have hrS : ∀ e ∈ Path.darts Γ r, e ∈ S := fun e he => hw (Γ.edge e) (by
        rw [← hrw, path_edges_toWalk]; exact List.mem_map_of_mem he)
      exact ⟨(Γ.exists_restrict_path S hS r hrS).choose⟩
  rw [isBridgelessAt_def]; change (Γ.restrict S hS).Connected ↔ _; rw [hr]
  refine ⟨fun hd hbr => ?_, fun hnb => ?_⟩
  · obtain ⟨x, y, hlink⟩ := Γ.toGraph.exists_isLink_of_mem_edgeSet hbr.mem_edgeSet
    exact hbr.not_reachable_deleteEdges hlink (hd.reachable (by simp) (by simp))
  · rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨(Γ.connected_iff.mp hconn).1.some, by simp⟩, fun {_ _} _ _ => ?_⟩
    rw [Graph.reachable_deleteEdges_iff_of_not_isBridge hnb]
    exact (Γ.connected_toGraph_iff.mpr hconn).reachable (by simp) (by simp)

/-- If `IsBridgelessAt Γ q`, there exists a spanning tree avoiding both darts of `q`. -/
theorem exists_spanningTree_not_mem_of_isBridgelessAt {Γ : SerreGraph} {q : Γ.Edge}
    (hq : IsBridgelessAt Γ q) :
    ∃ T : Γ.SpanningTree, ∀ e ∈ T.darts, Γ.edge e ≠ q := by
  let S : Set Γ.E := {e : Γ.E | Γ.edge e ≠ q}
  have hS : ∀ e ∈ S, Γ.rev e ∈ S := fun e he => by simpa [S] using he
  obtain ⟨T₀⟩ := (Γ.restrict S hS).exists_spanningTree hq
  let D : Set Γ.E := Subtype.val '' T₀.darts
  have hD : ∀ e ∈ D, Γ.rev e ∈ D := by
    rintro e ⟨⟨d, hdS⟩, hdT, rfl⟩; exact ⟨⟨Γ.rev d, hS d hdS⟩, T₀.rev_mem _ hdT, rfl⟩
  have hTree : (Γ.restrict D hD).IsTree := by
    rw [isTree_iff, connected_iff, preconnected_restrict_iff]
    refine ⟨⟨(connected_iff _).mp T₀.isTree.connected |>.1, fun a b => ?_⟩, ?_⟩
    · obtain ⟨p, hp⟩ := (preconnected_restrict_iff _ _ _).mp
        ((connected_iff _).mp T₀.isTree.connected).2 a b
      refine ⟨(Γ.restrictInclusion S hS).toPrefunctor.mapPath p, fun e he => ?_⟩
      change e ∈ Path.darts Γ ((Γ.restrictInclusion S hS).toPrefunctor.mapPath p) at he
      rw [Hom.darts_mapPath, List.mem_map] at he
      obtain ⟨d, hd, rfl⟩ := he; exact ⟨d, hp d hd, rfl⟩
    · rw [isAcyclic_restrict_iff]; intro u p hp hpD
      have hpS : ∀ e ∈ Path.darts Γ p, e ∈ S := fun e he => by
        obtain ⟨d, -, rfl⟩ := hpD e he; exact d.2
      obtain ⟨p₀, rfl⟩ := Γ.exists_restrict_path S hS p hpS
      have hp₀_red := (Γ.isReduced_restrictInclusion_mapPath_iff S hS p₀).mp hp
      have hp₀_darts : ∀ d ∈ Path.darts (Γ.restrict S hS) p₀, d ∈ T₀.darts := fun d hd => by
        have hd_mem : d.1 ∈ Path.darts Γ ((Γ.restrictInclusion S hS).toPrefunctor.mapPath p₀) := by
          rw [Hom.darts_mapPath]; exact List.mem_map_of_mem hd
        obtain ⟨d', hd', hd_eq⟩ := hpD d.1 hd_mem; exact (Subtype.ext hd_eq.symm) ▸ hd'
      have hnil := (isAcyclic_restrict_iff _ _ _).mp T₀.isTree.isAcyclic u p₀ hp₀_red hp₀_darts
      rw [hnil]; rfl
  exact ⟨⟨D, hD, hTree⟩, fun e ⟨d, _, he⟩ => he ▸ d.2⟩

private theorem pathOfClosedWalk {Γ : SerreGraph} :
    ∀ {l : ℕ} (w : ClosedWalk Γ l), ∃ p : Γ.Path w.base w.base, Path.darts Γ p = w.toList := by
  intro l w
  have aux : ∀ (k : ℕ) (hk : k ≤ l) (v : Γ.V),
      (∀ h : 0 < k, Γ.tgt (w.darts ⟨k - 1, by omega⟩) = v) →
      (k = 0 → v = w.base) → ∃ p : Γ.Path w.base v, Path.darts Γ p = w.toList.take k := by
    intro k
    induction k with
    | zero => intro _ v _ hk0; have hv := hk0 rfl; subst hv; exact ⟨.nil, by simp⟩
    | succ k ih =>
      intro hk v htgt _
      by_cases hk0 : k = 0
      · subst hk0
        let arr : @Quiver.Hom Γ.V Γ.toQuiver w.base v :=
          ⟨w.darts ⟨0, hk⟩, w.src_zero hk, htgt (Nat.succ_pos 0)⟩
        refine ⟨@Quiver.Hom.toPath Γ.V Γ.toQuiver _ _ arr, ?_⟩
        rw [Path.darts_toPath, ClosedWalk.toList_def, List.take_add_one, List.take_zero,
          List.nil_append, List.getElem?_eq_getElem (by simp; omega)]
        simp [arr]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        obtain ⟨q, hq⟩ := ih (by omega) (Γ.src (w.darts ⟨k, hk⟩)) (fun _ => by
          have := w.step (k - 1) (by omega)
          convert this using 3; ext; simp; omega) (fun h => absurd h hk0)
        let arr : @Quiver.Hom Γ.V Γ.toQuiver (Γ.src (w.darts ⟨k, hk⟩)) v :=
          ⟨w.darts ⟨k, hk⟩, rfl, htgt (Nat.succ_pos k)⟩
        refine ⟨q.cons arr, ?_⟩
        rw [Path.darts_cons, hq, ClosedWalk.toList_def, List.take_add_one,
          List.getElem?_eq_getElem (by simp; omega)]
        simp [arr]
  obtain ⟨p, hp⟩ := aux l le_rfl w.base w.tgt_last (fun _ => rfl)
  exact ⟨p, by rw [hp, ClosedWalk.toList_def, List.take_of_length_le (by simp)]⟩

private def closedWalkOfPath {Γ : SerreGraph} {v : Γ.V} (p : Γ.Path v v) :
    ClosedWalk Γ p.length :=
  have hlen : (Path.darts Γ p).length = p.length := Path.length_darts Γ p
  have hstep : ∀ (a b : Γ.V) (q : Γ.Path a b) (i : ℕ) (hi : i + 1 < q.length),
      Γ.tgt ((Path.darts Γ q)[i]'(by simp; omega)) =
        Γ.src ((Path.darts Γ q)[i + 1]'(by simp; omega)) := by
    intro a b q; induction q with
    | nil => intro _ hi; simp at hi
    | @cons b c q f ih =>
      intro i hi; simp only [Quiver.Path.length_cons] at hi
      by_cases hiq : i + 1 < q.length
      · have hL : (Path.darts Γ (q.cons f))[i]'(by simp; omega) =
            (Path.darts Γ q)[i]'(by simp; omega) := by
          simp [Path.darts_cons,
            List.getElem_append_left (by simp; omega : i < (Path.darts Γ q).length)]
        have hR : (Path.darts Γ (q.cons f))[i + 1]'(by simp; omega) =
            (Path.darts Γ q)[i + 1]'(by simp; omega) := by
          simp [Path.darts_cons,
            List.getElem_append_left (by simp; omega : i + 1 < (Path.darts Γ q).length)]
        rw [hL, hR]; exact ih i hiq
      · have hi_eq : i = q.length - 1 := by omega
        have hq_pos : 0 < q.length := by omega
        have hL : (Path.darts Γ (q.cons f))[i]'(by simp; omega) =
            (Path.darts Γ q)[q.length - 1]'(by simp; omega) := by
          simp [Path.darts_cons, hi_eq,
            List.getElem_append_left (by simp; omega : q.length - 1 < (Path.darts Γ q).length)]
        have hR : (Path.darts Γ (q.cons f))[i + 1]'(by simp; omega) = f.1 := by
          have hlq : (Path.darts Γ q).length = i + 1 := by simp [hi_eq]; omega
          simp [Path.darts_cons, hlq]
        rw [hL, hR, f.2.1]
        refine Path.tgt_eq_of_mem_getLast?_darts Γ q ?_
        rw [List.getLast?_eq_getElem?]; simp [Path.length_darts, hq_pos]
  { base := v
    darts := fun i => (Path.darts Γ p)[i.1]'(by omega)
    src_zero := fun h => Path.src_eq_of_mem_head?_darts Γ p (by
      rw [List.head?_eq_getElem?]
      simp [List.getElem?_eq_getElem (by omega : 0 < (Path.darts Γ p).length)])
    tgt_last := fun h => Path.tgt_eq_of_mem_getLast?_darts Γ p (by
      rw [List.getLast?_eq_getElem?]; simp [hlen, h])
    step := fun i hi => hstep v v p i hi }

private theorem closedWalkOfPath_toList {Γ : SerreGraph} {v : Γ.V} (p : Γ.Path v v) :
    (closedWalkOfPath p).toList = Path.darts Γ p :=
  List.ext_getElem (by simp [ClosedWalk.toList_def]) fun i hi₁ hi₂ => by
    simp [ClosedWalk.toList_def, closedWalkOfPath]

/-- Existence of an Eulerian circuit on `Γ` is equivalent to `Γ.toGraph.HasEulerianCircuit`. -/
theorem nonempty_eulerianCircuit_iff_hasEulerianCircuit (Γ : SerreGraph) [Fintype Γ.Edge] :
    Nonempty (EulerianCircuit Γ) ↔ Γ.toGraph.HasEulerianCircuit := by
  classical
  rw [Graph.hasEulerianCircuit_def]
  constructor
  · rintro ⟨c⟩
    obtain ⟨p, hp⟩ := pathOfClosedWalk c.toClosedWalk
    refine ⟨c.base, by simp, Path.toWalk Γ p, (Graph.Walk.isEulerianTrail_def _).mpr ⟨?_, ?_⟩⟩
    · rw [Graph.Walk.isTrail_def, path_edges_toWalk, hp, ClosedWalk.toList_def, List.map_ofFn]
      exact List.nodup_ofFn.mpr c.bijective_edge.injective
    · intro q _
      rw [path_edges_toWalk, hp, ClosedWalk.toList_def, List.map_ofFn, List.mem_ofFn]
      exact c.bijective_edge.surjective q
  · rintro ⟨v, _, w, hw⟩
    rw [Graph.Walk.isEulerianTrail_def] at hw
    obtain ⟨p, hp⟩ := Γ.exists_path_toWalk w
    have hnodup : w.edges.Nodup := (Graph.Walk.isTrail_def w).mp hw.1
    have hcov : ∀ q : Γ.Edge, q ∈ w.edges := fun q => hw.2 (by simp)
    have hset : w.edges.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun q =>
      List.mem_toFinset.mpr (hcov q)
    have hlen : p.length = Fintype.card Γ.Edge := by
      rw [← p.length_toWalk, hp, ← w.length_edges, ← List.toFinset_card_of_nodup hnodup, hset,
        Finset.card_univ]
    let w' := (closedWalkOfPath p).castLength hlen
    have hw' : w'.toList.map Γ.edge = w.edges := by
      rw [ClosedWalk.toList_castLength hlen, closedWalkOfPath_toList, ← path_edges_toWalk, hp]
    refine ⟨⟨w', (eulerianCircuit_iff_count_eq_one Γ w').mpr fun q => ?_⟩⟩
    rw [hw', hnodup.count (a := q), ite_eq_left (hcov q)]

/-- **Proposition `P:eulerian` (Five-Way Eulerian Characterization)**: for a finite connected
Serre graph `Γ` and any orientation `O`, the following are equivalent:
(a) `Γ` admits an Eulerian circuit; (b) every vertex has even degree;
(c) `allOnes Γ ∈ Homology₁ Γ (ZMod 2)`;
(d) `(rhoT Γ hO T (ZMod 2)).symm (allOnesT Γ O T) = allOnes Γ` for every spanning tree `T`;
(e) `Γ` is bridgeless and `(rhoT Γ hO T (ZMod 2)).symm (allOnesT Γ O T)` is independent of `T`. -/
theorem tfae_eulerian (Γ : SerreGraph) [Finite Γ.V] [Fintype Γ.E] [Fintype Γ.Edge]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (hconn : Γ.Connected) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) :
    List.TFAE
      [ Nonempty (EulerianCircuit Γ),
        ∀ v : Γ.V, Even (vertexDeg Γ v),
        allOnes Γ ∈ Homology₁ Γ (ZMod 2),
        ∀ T : Γ.SpanningTree,
          ((rhoT Γ hO T (ZMod 2)).symm (allOnesT Γ O T) : Chain₁ Γ (ZMod 2)) = allOnes Γ,
        (∀ q : Γ.Edge, IsBridgelessAt Γ q) ∧
          ∃ c₀ : Chain₁ Γ (ZMod 2), ∀ T : Γ.SpanningTree,
            ((rhoT Γ hO T (ZMod 2)).symm (allOnesT Γ O T) : Chain₁ Γ (ZMod 2)) = c₀ ] := by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  let _ : Finite Γ.toGraph.edgeSet := Finite.of_equiv Γ.Edge
    ⟨fun q => ⟨q, by simp⟩, fun q => q.1, fun _ => rfl, fun _ => rfl⟩
  tfae_have 1 ↔ 2 := by
    rw [nonempty_eulerianCircuit_iff_hasEulerianCircuit, Graph.hasEulerianCircuit_iff]
    have hg : Γ.toGraph.Connected := Γ.connected_toGraph_iff.mpr hconn
    rw [Graph.isEven_iff_forall_even_degree]
    simp only [vertexSet_toGraph, Set.mem_univ, forall_true_left, hg.isActiveConnected, true_and,
      vertexDeg_eq_toGraph_degree]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨(Γ.connected_iff.mp hconn).1.some, trivial⟩, h⟩⟩
  tfae_have 2 ↔ 3 := by
    rw [mem_homology₁_iff Γ hO (ZMod 2)]
    refine forall_congr' fun v => ?_
    simp only [chainEquivFun_allOnes, Finset.sum_const, nsmul_eq_mul, mul_one]
    have heq : ((Finset.univ.filter fun e : O => Γ.src e.1 = v).card : ZMod 2) =
        ((Finset.univ.filter fun e : O => Γ.tgt e.1 = v).card : ZMod 2) ↔
        ((vertexDeg Γ v : ℕ) : ZMod 2) = 0 := by
      rw [card_src_eq_orientation_sum Γ hO v, Nat.cast_add, ← sub_eq_zero, sub_eq_add_neg,
        CharTwo.neg_eq]
    rw [heq, ZMod.natCast_eq_zero_iff_even]
  tfae_have 3 → 4 := fun h T => by
    have hrho : rhoT Γ hO T (ZMod 2) ⟨allOnes Γ, h⟩ = allOnesT Γ O T := by
      ext e; simp [allOnesT_def]
    rw [← hrho, LinearEquiv.symm_apply_apply]
  tfae_have 4 → 3 := fun h => by
    obtain ⟨T⟩ := Γ.exists_spanningTree hconn
    rw [← h T]; exact ((rhoT Γ hO T (ZMod 2)).symm (allOnesT Γ O T)).2
  tfae_have 4 → 5 := fun h4 => by
    have hdeg := tfae_2_iff_3.mpr (tfae_4_to_3 h4)
    have heven : Γ.toGraph.IsEven := Graph.isEven_iff_forall_even_degree.mpr fun v _ => by
      simpa [vertexDeg_eq_toGraph_degree] using hdeg v
    exact ⟨fun q => (isBridgelessAt_iff_not_isBridge hconn q).mpr (heven.not_isBridge q),
      allOnes Γ, h4⟩
  tfae_have 5 → 4 := by
    rintro ⟨hbr, c₀, hc₀⟩
    have hc : c₀ = allOnes Γ := by
      apply (chainEquivFun Γ hO (ZMod 2)).injective; ext e
      obtain ⟨T, hT⟩ := exists_spanningTree_not_mem_of_isBridgelessAt (hbr (Γ.edge e.1))
      have heT : e.1 ∉ T.darts := fun h => hT e.1 h rfl
      rw [← hc₀ T, rhoT_symm_apply Γ hO T (ZMod 2) (allOnesT Γ O T) ⟨e.1, e.2, heT⟩,
        allOnesT_def, chainEquivFun_allOnes]
    exact fun T => (hc₀ T).trans hc
  tfae_finish

private theorem modCast_walkAb_eulerianCircuit (Γ : SerreGraph) [Finite Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (c : EulerianCircuit Γ) :
    modCast Γ 2 (walkAb Γ c.toList) = allOnes Γ := by
  classical
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  apply (chain₁ZModTwoEquivEdge Γ).injective; ext q
  rw [chain₁ZModTwoEquivEdge_allOnes, walkAb_toList, map_sum, map_sum, Finset.sum_apply]
  obtain ⟨i₀, hi₀_eq, hi₀⟩ := c.bijective_edge.existsUnique q
  rw [Finset.sum_eq_single i₀]
  · simp [modCast_dartChain, chain₁ZModTwoEquivEdge_dartChain, hi₀_eq]
  · intro i _ hne
    have hq : q ≠ Γ.edge (c.darts i) := fun h => hne (hi₀ i h.symm)
    simp [modCast_dartChain, chain₁ZModTwoEquivEdge_dartChain, hq]
  · simp

private theorem bijective_edge_of_modCast_walkAb_eq_allOnes (Γ : SerreGraph) [Finite Γ.E]
    [DecidableEq Γ.E] [Fintype Γ.Edge] (w : ClosedWalk Γ (Fintype.card Γ.Edge))
    (hw : modCast Γ 2 (walkAb Γ w.toList) = allOnes Γ) :
    Function.Bijective fun i => Γ.edge (w.darts i) := by
  classical
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun q => ?_, Fintype.card_fin _⟩
  have hq : chain₁ZModTwoEquivEdge Γ (modCast Γ 2 (walkAb Γ w.toList)) q = 1 := by
    rw [hw, chain₁ZModTwoEquivEdge_allOnes]
  rw [walkAb_toList, map_sum, map_sum, Finset.sum_apply] at hq
  by_contra hnot
  have hzero : (∑ i : Fin (Fintype.card Γ.Edge),
      chain₁ZModTwoEquivEdge Γ (modCast Γ 2 (dartChain Γ ℤ (w.darts i))) q) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : q ≠ Γ.edge (w.darts i) := fun h => hnot ⟨i, h.symm⟩
    simp [modCast_dartChain, chain₁ZModTwoEquivEdge_dartChain, hne]
  rw [hzero] at hq; exact zero_ne_one hq

/-- For `1 ≤ m = Fintype.card Γ.Edge`, Eulerian circuits correspond bijectively to circuits of
length `m` whose mod-2 abelianization equals `allOnes Γ`. -/
noncomputable def eulerianCircuitEquivCircuitAllOnes (Γ : SerreGraph) [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.E] (hm : 1 ≤ Fintype.card Γ.Edge) :
    EulerianCircuit Γ ≃ {c : Circuit Γ (Fintype.card Γ.Edge) //
      modCast Γ 2 (walkAb Γ c.toList) = allOnes Γ} where
  toFun c := ⟨EulerianCircuit.toCircuit Γ hm c, modCast_walkAb_eulerianCircuit Γ c⟩
  invFun p := ⟨p.1.toClosedWalk, bijective_edge_of_modCast_walkAb_eq_allOnes Γ p.1.toClosedWalk p.2⟩
  left_inv _ := EulerianCircuit.ext Γ rfl rfl
  right_inv _ := Subtype.ext (Circuit.ext rfl)

/-- For `1 ≤ m = Fintype.card Γ.Edge`, Eulerian circuits correspond bijectively to closed walks
of length `m` whose mod-2 abelianization equals `allOnes Γ`. -/
noncomputable def eulerianCircuitEquivClosedWalkAllOnes (Γ : SerreGraph)
    [Fintype Γ.E] [Fintype Γ.Edge] [DecidableEq Γ.E]
    (_ : 1 ≤ Fintype.card Γ.Edge) :
    EulerianCircuit Γ ≃ {w : ClosedWalk Γ (Fintype.card Γ.Edge) //
      modCast Γ 2 (walkAb Γ w.toList) = allOnes Γ} where
  toFun c := ⟨c.toClosedWalk, modCast_walkAb_eulerianCircuit Γ c⟩
  invFun p := ⟨p.1, bijective_edge_of_modCast_walkAb_eq_allOnes Γ p.1 p.2⟩
  left_inv _ := EulerianCircuit.ext Γ rfl rfl
  right_inv _ := Subtype.ext (ClosedWalk.ext rfl rfl)

/-- **Lemma `L:eulerian` (Circuit Form)**: `m * ec Γ = N_2(𝟙, m)` for `1 ≤ m`. -/
theorem mul_ec_eq_circuitCountFull (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] (hm : 1 ≤ Fintype.card Γ.Edge) :
    Fintype.card Γ.Edge * ec Γ = circuitCountFull Γ 2 (allOnes Γ) (Fintype.card Γ.Edge) := by
  classical
  rw [← card_eulerianCircuit_eq_card_mul_ec Γ hm,
    Fintype.card_congr (eulerianCircuitEquivCircuitAllOnes Γ hm),
    circuitCountFull_def, Fintype.card_subtype]

/-- **Lemma `L:eulerian` (Closed-Walk Form)**: `m * ec Γ = N~_2(𝟙, m)` for `1 ≤ m`. -/
theorem mul_ec_eq_closedWalkCountFull (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] (hm : 1 ≤ Fintype.card Γ.Edge) :
    Fintype.card Γ.Edge * ec Γ = closedWalkCountFull Γ 2 (allOnes Γ) (Fintype.card Γ.Edge) := by
  classical
  rw [← card_eulerianCircuit_eq_card_mul_ec Γ hm,
    Fintype.card_congr (eulerianCircuitEquivClosedWalkAllOnes Γ hm),
    closedWalkCountFull_def, Fintype.card_subtype]

/-- **Lemma `L:eulerian` (Field Division Form, Circuits)**: `ec Γ = N_2(𝟙, m) / m`. -/
theorem ec_eq_circuitCountFull_div (Γ : SerreGraph) (K : Type*) [Field K] [CharZero K]
    [Fintype Γ.V] [Fintype Γ.E] [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (hm : 1 ≤ Fintype.card Γ.Edge) :
    (ec Γ : K) =
      (circuitCountFull Γ 2 (allOnes Γ) (Fintype.card Γ.Edge) : K) /
        (Fintype.card Γ.Edge : K) := by
  have hm0 : (Fintype.card Γ.Edge : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine eq_div_of_mul_eq hm0 ?_; rw [mul_comm]
  exact_mod_cast (mul_ec_eq_circuitCountFull Γ hm)

/-- **Lemma `L:eulerian` (Field Division Form, Closed Walks)**: `ec Γ = N~_2(𝟙, m) / m`. -/
theorem ec_eq_closedWalkCountFull_div (Γ : SerreGraph) (K : Type*) [Field K] [CharZero K]
    [Fintype Γ.V] [Fintype Γ.E] [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (hm : 1 ≤ Fintype.card Γ.Edge) :
    (ec Γ : K) =
      (closedWalkCountFull Γ 2 (allOnes Γ) (Fintype.card Γ.Edge) : K) /
        (Fintype.card Γ.Edge : K) := by
  have hm0 : (Fintype.card Γ.Edge : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine eq_div_of_mul_eq hm0 ?_; rw [mul_comm]
  exact_mod_cast (mul_ec_eq_closedWalkCountFull Γ hm)

/-! ### Directed Eulerian Cycle Characterization (`T:directed_eulerian`) -/

/-- Oriented all-ones 1-chain `allOnesO Γ hO R` lies in `Homology₁ Γ R` iff out-degree and
in-degree under `O` agree in `R` at every vertex. -/
theorem allOnesO_mem_homology₁_iff (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (R : Type*) [Fintype Γ.E] [DecidableEq Γ.E] [DecidableEq Γ.V] [Ring R] [Fintype O] :
    allOnesO Γ hO R ∈ Homology₁ Γ R ↔
      ∀ v : Γ.V,
        ((#{e : O | Γ.src e.1 = v} : ℕ) : R) = ((#{e : O | Γ.tgt e.1 = v} : ℕ) : R) := by
  rw [mem_homology₁_iff Γ hO R]
  refine forall_congr' fun v => ?_
  simp only [chainEquivFun_allOnesO, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Balancing of out-degree and in-degree under `O` places `allOnesO Γ hO R` in `Homology₁ Γ R`. -/
theorem allOnesO_mem_homology₁_of_balanced (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (R : Type*) [Fintype Γ.E] [DecidableEq Γ.E] [DecidableEq Γ.V] [Ring R] [Fintype O]
    (hbal : ∀ v : Γ.V, #{e : O | Γ.src e.1 = v} = #{e : O | Γ.tgt e.1 = v}) :
    allOnesO Γ hO R ∈ Homology₁ Γ R :=
  (allOnesO_mem_homology₁_iff Γ hO R).mpr fun v => by rw [hbal v]

/-- Under spanning-tree restriction `rhoT`, `allOnesO` maps to `allOnesOT` when it lies in
`Homology₁`. -/
@[simp]
theorem rhoT_allOnesO (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (T : Γ.SpanningTree) (R : Type*) [Finite Γ.V] [Fintype Γ.E] [DecidableEq Γ.E]
    [DecidableEq Γ.V] [Ring R] (hmem : allOnesO Γ hO R ∈ Homology₁ Γ R) :
    rhoT Γ hO T R ⟨allOnesO Γ hO R, hmem⟩ = allOnesOT Γ O T R := by
  ext e; simp [allOnesOT_def]

private theorem modCast_walkAb_directedEulerianCircuit (Γ : SerreGraph) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge]
    (c : DirectedEulerianCircuit Γ O) :
    modCast Γ t (walkAb Γ c.toList) = allOnesO Γ hO (ZMod t) := by
  classical
  let _ : DecidableEq O := Classical.decEq O
  apply (chainEquivFun Γ hO (ZMod t)).injective; ext e
  rw [chainEquivFun_allOnesO, walkAb_toList, map_sum, map_sum, Finset.sum_apply]
  obtain ⟨i₀, hi₀_eq, hi₀⟩ := c.bijective_edge.existsUnique (Γ.edge e.1)
  rw [Finset.sum_eq_single i₀]
  · have hmem : c.darts i₀ ∈ O := c.mem_orientation i₀
    have hd : c.darts i₀ = e.1 := by
      rcases (Γ.edge_eq_iff (c.darts i₀) e.1).mp hi₀_eq with h | h
      · exact h
      · exact False.elim (IsOrientation.rev_notMem_of_mem Γ hO e.1 e.2 (h ▸ hmem))
    rw [modCast_dartChain, chainEquivFun_dartChain_of_mem Γ hO (ZMod t) hmem]
    simp [hd]
  · intro i _ hne
    have hne_edge : Γ.edge (c.darts i) ≠ Γ.edge e.1 := fun h => hne (hi₀ i h)
    have hne_dart : c.darts i ≠ e.1 := fun h => hne_edge (congrArg Γ.edge h)
    have hmem : c.darts i ∈ O := c.mem_orientation i
    rw [modCast_dartChain, chainEquivFun_dartChain_of_mem Γ hO (ZMod t) hmem]
    simp [Subtype.ext_iff, hne_dart.symm]
  · simp

private theorem directedEulerian_of_modCast_walkAb_eq_allOnesO (Γ : SerreGraph) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {t : ℕ} (ht : 3 ≤ t) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (w : ClosedWalk Γ (Fintype.card Γ.Edge))
    (hw : modCast Γ t (walkAb Γ w.toList) = allOnesO Γ hO (ZMod t)) :
    Function.Bijective (fun i => Γ.edge (w.darts i)) ∧
      ∀ i : Fin (Fintype.card Γ.Edge), w.darts i ∈ O := by
  classical
  let _ : DecidableEq O := Classical.decEq O
  let _ : Fintype O := Fintype.ofFinite O
  let m := Fintype.card Γ.Edge
  let nPos : O → ℕ := fun e => (#{i : Fin m | w.darts i = e.1})
  let nNeg : O → ℕ := fun e => (#{i : Fin m | w.darts i = Γ.rev e.1})
  let nEdge : O → ℕ := fun e => (#{i : Fin m | Γ.edge (w.darts i) = Γ.edge e.1})
  have hsum_pos_neg : ∀ e : O, nPos e + nNeg e = nEdge e := fun e => by
    dsimp only [nPos, nNeg, nEdge]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Γ.edge_eq_iff (w.darts i) e.1).symm
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2; exact Γ.rev_ne e.1 (h2.symm.trans h1)
  have hcoord : ∀ e : O, ((nPos e : ℕ) : ZMod t) - ((nNeg e : ℕ) : ZMod t) = (1 : ZMod t) := by
    intro e
    have he := congrArg (fun x => chainEquivFun Γ hO (ZMod t) x e) hw
    rw [chainEquivFun_allOnesO, walkAb_toList, map_sum, map_sum, Finset.sum_apply] at he
    have hterm : ∀ i : Fin m,
        chainEquivFun Γ hO (ZMod t) (modCast Γ t (dartChain Γ ℤ (w.darts i))) e =
          (if w.darts i = e.1 then (1 : ZMod t) else 0) -
            (if w.darts i = Γ.rev e.1 then (1 : ZMod t) else 0) := by
      intro i
      rw [modCast_dartChain]
      by_cases hiO : w.darts i ∈ O
      · rw [chainEquivFun_dartChain_of_mem Γ hO (ZMod t) hiO]
        have hnr : w.darts i ≠ Γ.rev e.1 := fun h =>
          IsOrientation.rev_notMem_of_mem Γ hO e.1 e.2 (h ▸ hiO)
        rw [ite_eq_right hnr, sub_zero, Pi.single_apply]
        simp [Subtype.ext_iff, eq_comm]
      · rw [chainEquivFun_dartChain_of_notMem Γ hO (ZMod t) hiO]
        have hnp : w.darts i ≠ e.1 := fun h => hiO (h ▸ e.2)
        have hrev_iff : e.1 = Γ.rev (w.darts i) ↔ w.darts i = Γ.rev e.1 :=
          ⟨fun h => by rw [h, Γ.rev_rev], fun h => by rw [h, Γ.rev_rev]⟩
        rw [ite_eq_right hnp, zero_sub, Pi.neg_apply, Pi.single_apply]
        simp [Subtype.ext_iff, hrev_iff]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole] at he
    simpa [nPos, nNeg] using he
  have hEdge_pos : ∀ e : O, 1 ≤ nEdge e := fun e => by
    have hp := hcoord e
    rw [← hsum_pos_neg e]
    by_contra hlt
    have hz1 : nPos e = 0 := by omega
    have hz2 : nNeg e = 0 := by omega
    rw [hz1, hz2, Nat.cast_zero, sub_zero] at hp
    have : Fact (1 < t) := ⟨by omega⟩
    exact zero_ne_one (α := ZMod t) hp
  have hsum_edge : ∑ e : O, nEdge e = m := by
    simp_rw [nEdge, Finset.card_filter]
    rw [Finset.sum_comm]
    have huniq : ∀ i : Fin m, (∑ e : O, if Γ.edge (w.darts i) = Γ.edge e.1 then 1 else 0) = 1 :=
      fun i => by
        let e₀ := (orientationEdgeEquiv Γ hO).symm (Γ.edge (w.darts i))
        rw [Finset.sum_eq_single e₀]
        · rw [ite_eq_left (edge_orientationEdgeEquiv_symm Γ hO (Γ.edge (w.darts i))).symm]
        · intro e _ hne
          rw [ite_eq_right]
          intro heq
          apply hne
          apply (orientationEdgeEquiv Γ hO).injective
          rw [orientationEdgeEquiv_apply, (orientationEdgeEquiv Γ hO).apply_symm_apply]
          exact heq.symm
        · simp
    simp [huniq, m]
  have hcardO : Fintype.card O = m := Fintype.card_congr (orientationEdgeEquiv Γ hO)
  have hsum_one : ∑ e : O, nEdge e = ∑ _ : O, 1 := by simpa [hcardO] using hsum_edge
  have hnEdge_one : ∀ e : O, nEdge e = 1 := fun e =>
    ((Finset.sum_eq_sum_iff_of_le fun x _ => hEdge_pos x).mp hsum_one.symm e
      (Finset.mem_univ e)).symm
  have hnPos_one : ∀ e : O, nPos e = 1 ∧ nNeg e = 0 := fun e => by
    have h1 : nPos e + nNeg e = 1 := (hsum_pos_neg e).trans (hnEdge_one e)
    have hp := hcoord e
    by_cases hneg : nNeg e = 0
    · exact ⟨by omega, hneg⟩
    · have hp0 : nPos e = 0 := by omega
      have hn1 : nNeg e = 1 := by omega
      rw [hp0, hn1, Nat.cast_zero, Nat.cast_one, zero_sub] at hp
      have htwo : ((2 : ℕ) : ZMod t) = 0 := by
        calc ((2 : ℕ) : ZMod t) = (1 : ZMod t) + (1 : ZMod t) := by norm_num
        _ = (-1 : ZMod t) + (1 : ZMod t) := congrArg (· + (1 : ZMod t)) hp.symm
        _ = 0 := neg_add_cancel (1 : ZMod t)
      have hdvd : t ∣ 2 := (ZMod.natCast_eq_zero_iff 2 t).mp htwo
      have hle : t ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
  refine ⟨?_, fun i => ?_⟩
  · rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun q => ?_, Fintype.card_fin _⟩
    let e := (orientationEdgeEquiv Γ hO).symm q
    have hpos_e : 0 < nEdge e := by rw [hnEdge_one e]; exact Nat.one_pos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos_e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i, hi.trans (edge_orientationEdgeEquiv_symm Γ hO q)⟩
  · by_contra hnot
    let e : O := ⟨Γ.rev (w.darts i), (IsOrientation.mem_rev_iff Γ hO (w.darts i)).mpr hnot⟩
    have hi_mem : i ∈ Finset.univ.filter fun j : Fin m => w.darts j = Γ.rev e.1 := by
      simp [e]
    have hpos : 0 < nNeg e := Finset.card_pos.mpr ⟨i, hi_mem⟩
    have hz : nNeg e = 0 := (hnPos_one e).2
    omega

/-- For `t ≥ 3` and `1 ≤ m = Fintype.card Γ.Edge`, directed Eulerian circuits for `O` correspond
bijectively to circuits of length `m` whose mod-`t` abelianization equals
`allOnesO Γ hO (ZMod t)`. -/
noncomputable def directedEulerianCircuitEquivCircuitAllOnesO (Γ : SerreGraph) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {t : ℕ} (ht : 3 ≤ t) [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.E] (hm : 1 ≤ Fintype.card Γ.Edge) :
    DirectedEulerianCircuit Γ O ≃ {c : Circuit Γ (Fintype.card Γ.Edge) //
      modCast Γ t (walkAb Γ c.toList) = allOnesO Γ hO (ZMod t)} where
  toFun c :=
    ⟨EulerianCircuit.toCircuit Γ hm c.toEulerianCircuit,
      modCast_walkAb_directedEulerianCircuit Γ hO t c⟩
  invFun p :=
    let h := directedEulerian_of_modCast_walkAb_eq_allOnesO Γ hO ht p.1.toClosedWalk p.2
    ⟨⟨p.1.toClosedWalk, h.1⟩, h.2⟩
  left_inv _ := DirectedEulerianCircuit.ext Γ rfl rfl
  right_inv _ := Subtype.ext (Circuit.ext rfl)

/-- For `t ≥ 3` and `1 ≤ m = Fintype.card Γ.Edge`, directed Eulerian circuits for `O` correspond
bijectively to closed walks of length `m` whose mod-`t` abelianization equals
`allOnesO Γ hO (ZMod t)`. -/
noncomputable def directedEulerianCircuitEquivClosedWalkAllOnesO (Γ : SerreGraph) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {t : ℕ} (ht : 3 ≤ t) [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.E] (_ : 1 ≤ Fintype.card Γ.Edge) :
    DirectedEulerianCircuit Γ O ≃ {w : ClosedWalk Γ (Fintype.card Γ.Edge) //
      modCast Γ t (walkAb Γ w.toList) = allOnesO Γ hO (ZMod t)} where
  toFun c := ⟨c.toClosedWalk, modCast_walkAb_directedEulerianCircuit Γ hO t c⟩
  invFun p :=
    let h := directedEulerian_of_modCast_walkAb_eq_allOnesO Γ hO ht p.1 p.2
    ⟨⟨p.1, h.1⟩, h.2⟩
  left_inv _ := DirectedEulerianCircuit.ext Γ rfl rfl
  right_inv _ := Subtype.ext (ClosedWalk.ext rfl rfl)

/-- For `t ≥ 3` and `1 ≤ m`, `m * ecDir Γ O = N_t(𝟙_o, m)`. -/
theorem mul_ecDir_eq_circuitCountFull (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    {t : ℕ} (ht : 3 ≤ t) [Fintype Γ.V] [Fintype Γ.E] [Fintype Γ.Edge]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (hm : 1 ≤ Fintype.card Γ.Edge) :
    Fintype.card Γ.Edge * ecDir Γ O =
      circuitCountFull Γ t (allOnesO Γ hO (ZMod t)) (Fintype.card Γ.Edge) := by
  classical
  rw [← card_directedEulerianCircuit_eq_card_mul_ecDir Γ O hm,
    Fintype.card_congr (directedEulerianCircuitEquivCircuitAllOnesO Γ hO ht hm),
    circuitCountFull_def, Fintype.card_subtype]

/-- For `t ≥ 3` and `1 ≤ m`, `m * ecDir Γ O = N~_t(𝟙_o, m)`. -/
theorem mul_ecDir_eq_closedWalkCountFull (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    {t : ℕ} (ht : 3 ≤ t) [Fintype Γ.V] [Fintype Γ.E] [Fintype Γ.Edge]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (hm : 1 ≤ Fintype.card Γ.Edge) :
    Fintype.card Γ.Edge * ecDir Γ O =
      closedWalkCountFull Γ t (allOnesO Γ hO (ZMod t)) (Fintype.card Γ.Edge) := by
  classical
  rw [← card_directedEulerianCircuit_eq_card_mul_ecDir Γ O hm,
    Fintype.card_congr (directedEulerianCircuitEquivClosedWalkAllOnesO Γ hO ht hm),
    closedWalkCountFull_def, Fintype.card_subtype]

/-- Field division form for directed Eulerian cycles via circuits (`t ≥ 3`, `1 ≤ m`). -/
theorem ecDir_eq_circuitCountFull_div (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    {t : ℕ} (ht : 3 ≤ t) (K : Type*) [Field K] [CharZero K] [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] (hm : 1 ≤ Fintype.card Γ.Edge) :
    (ecDir Γ O : K) =
      (circuitCountFull Γ t (allOnesO Γ hO (ZMod t)) (Fintype.card Γ.Edge) : K) /
        (Fintype.card Γ.Edge : K) := by
  have hm0 : (Fintype.card Γ.Edge : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine eq_div_of_mul_eq hm0 ?_; rw [mul_comm]
  exact_mod_cast (mul_ecDir_eq_circuitCountFull Γ hO ht hm)

/-- Field division form for directed Eulerian cycles via closed walks (`t ≥ 3`, `1 ≤ m`). -/
theorem ecDir_eq_closedWalkCountFull_div (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    {t : ℕ} (ht : 3 ≤ t) (K : Type*) [Field K] [CharZero K] [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] (hm : 1 ≤ Fintype.card Γ.Edge) :
    (ecDir Γ O : K) =
      (closedWalkCountFull Γ t (allOnesO Γ hO (ZMod t)) (Fintype.card Γ.Edge) : K) /
        (Fintype.card Γ.Edge : K) := by
  have hm0 : (Fintype.card Γ.Edge : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine eq_div_of_mul_eq hm0 ?_; rw [mul_comm]
  exact_mod_cast (mul_ecDir_eq_closedWalkCountFull Γ hO ht hm)

end Papers.arxiv_2502_02915
