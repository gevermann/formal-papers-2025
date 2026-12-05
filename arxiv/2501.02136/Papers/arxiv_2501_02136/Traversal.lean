module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Ronitt Rubinfeld, Mihir
   Singhal, "Locally computing edge orientations", arXiv:2501.02136,
   https://arxiv.org/abs/2501.02136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02136.Defs

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max

/-!
# Local DFS Component Traversal and Deterministic Tree Primitives

This module provides the local depth-first search `ProbeTree` routines and deterministic
component-level orientation and 2-coloring primitives used by Algorithms 2, 3, and 4 of
*Locally computing edge orientations* (`arXiv:2501.02136`, Sections 3.2.3, 4, and 4.2):

## Main definitions
* `filteredGraph`: subgraph selected by an edge predicate `keep` and vertex predicate `active`.
* `dfsBounded`: bounded-degree adjacency-list-only DFS returning the exact connected component
  `(V_C, E_C)` using at most `Δ * |V_C|` probes.
* `dfsThreshold`: degree-threshold DFS stopping at vertices with `deg ≥ thresh`, returning the
  exact connected component `(V_C, E_C)` using at most `1 + 2 * ∑ v ∈ V_C, deg v` probes.
* `orientByComponent`, `twoColorByComponent`: deterministic orientation toward the minimum-ID
  vertex of a tree component (out-degree `≤ 1`) and deterministic 2-coloring by distance parity
  from the minimum-ID vertex.

## Main results
* `dfsBounded_eval_eq`, `dfsBounded_probeCount_le`: exact component recovery and `≤ Δ * |C|`
  probe bound for `dfsBounded`.
* `dfsThreshold_eval_eq`, `dfsThreshold_probeCount_le`: exact component recovery and
  `≤ 1 + 2 * ∑ v ∈ C, deg v` probe bound for `dfsThreshold`.
* `card_orientByComponent_away_le_one`: orienting every edge of an acyclic graph toward the
  component minimum-ID vertex yields out-degree at most `1`.
* `twoColorByComponent_adj_ne`: coloring every vertex of an acyclic graph by distance parity from
  the component minimum-ID vertex yields a proper 2-coloring.
-/

public section

namespace Papers.arxiv_2501_02136

open SimpleGraph

/-! ### Filtered subgraphs and acyclic tree distance properties -/

/-- The subgraph of `G` keeping edges whose canonical `EdgeQuery` satisfies `keep` and whose
endpoints satisfy `active`. -/
def filteredGraph {n : ℕ} (G : SimpleGraph (Fin n)) (keep : EdgeQuery n → Bool)
    (active : Fin n → Bool) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ active u = true ∧ active v = true ∧
    ∃ h : u ≠ v, keep (EdgeQuery.ofNe h) = true
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hadj, hu, hv, hne, hk⟩
    refine ⟨hadj.symm, hv, hu, hne.symm, ?_⟩
    rwa [EdgeQuery.ofNe_symm]⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩

theorem filteredGraph_le {n : ℕ} (G : SimpleGraph (Fin n)) (keep : EdgeQuery n → Bool)
    (active : Fin n → Bool) : filteredGraph G keep active ≤ G :=
  fun _ _ h ↦ h.1

/-- Adjacency characterization for `filteredGraph`. -/
theorem filteredGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) (keep : EdgeQuery n → Bool)
    (active : Fin n → Bool) (u v : Fin n) :
    (filteredGraph G keep active).Adj u v ↔
      G.Adj u v ∧ active u = true ∧ active v = true ∧
        ∃ h : u ≠ v, keep (EdgeQuery.ofNe h) = true :=
  Iff.rfl

theorem filteredGraph_isAcyclic {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    (keep : EdgeQuery n → Bool) (active : Fin n → Bool) :
    (filteredGraph G keep active).IsAcyclic :=
  hG.anti (filteredGraph_le G keep active)

/-- The set of vertices in the connected component of `start` in `H`. -/
noncomputable def compVerts {n : ℕ} (H : SimpleGraph (Fin n)) (start : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun w ↦ H.Reachable start w

theorem mem_compVerts {n : ℕ} {H : SimpleGraph (Fin n)} {start w : Fin n} :
    w ∈ compVerts H start ↔ H.Reachable start w := by
  classical
  simp [compVerts]

theorem self_mem_compVerts {n : ℕ} (H : SimpleGraph (Fin n)) (start : Fin n) :
    start ∈ compVerts H start :=
  mem_compVerts.mpr (Reachable.refl start)

theorem compVerts_eq_of_reachable {n : ℕ} {H : SimpleGraph (Fin n)} {u v : Fin n}
    (h : H.Reachable u v) : compVerts H u = compVerts H v := by
  ext w
  simp only [mem_compVerts]
  exact ⟨fun hu ↦ h.symm.trans hu, fun hv ↦ h.trans hv⟩

/-- The `Finset` of canonical `EdgeQuery` edges of `H` inside the connected component of `start`. -/
noncomputable def compEdges {n : ℕ} (H : SimpleGraph (Fin n)) (start : Fin n) :
    Finset (EdgeQuery n) := by
  classical
  exact Finset.univ.filter fun q ↦ q.u ∈ compVerts H start ∧ H.Adj q.u q.v

theorem mem_compEdges {n : ℕ} {H : SimpleGraph (Fin n)} {start : Fin n} {q : EdgeQuery n} :
    q ∈ compEdges H start ↔ q.u ∈ compVerts H start ∧ H.Adj q.u q.v := by
  classical
  simp [compEdges]

theorem compEdges_eq_of_reachable {n : ℕ} {H : SimpleGraph (Fin n)} {u v : Fin n}
    (h : H.Reachable u v) : compEdges H u = compEdges H v := by
  ext q
  simp only [mem_compEdges, compVerts_eq_of_reachable h]

/-- Reconstruct a `SimpleGraph (Fin n)` from a `Finset (EdgeQuery n)`. -/
def graphOfEdges {n : ℕ} (E : Finset (EdgeQuery n)) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, EdgeQuery.ofNe h ∈ E
  symm := ⟨fun _ _ ⟨h, hE⟩ ↦ ⟨h.symm, by rwa [EdgeQuery.ofNe_symm]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

theorem graphOfEdges_compEdges_adj {n : ℕ} {H : SimpleGraph (Fin n)} {start u v : Fin n} :
    (graphOfEdges (compEdges H start)).Adj u v ↔
      u ∈ compVerts H start ∧ H.Adj u v := by
  constructor
  · rintro ⟨hne, hmem⟩
    rw [mem_compEdges] at hmem
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [EdgeQuery.ofNe_of_lt hlt] at hmem
      exact hmem
    · rw [EdgeQuery.ofNe_of_gt hgt] at hmem
      exact ⟨mem_compVerts.mpr ((mem_compVerts.mp hmem.1).trans hmem.2.reachable), hmem.2.symm⟩
  · rintro ⟨hu, hadj⟩
    refine ⟨hadj.ne, ?_⟩
    rw [mem_compEdges]
    rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
    · rw [EdgeQuery.ofNe_of_lt hlt]
      exact ⟨hu, hadj⟩
    · rw [EdgeQuery.ofNe_of_gt hgt]
      exact ⟨mem_compVerts.mpr ((mem_compVerts.mp hu).trans hadj.reachable), hadj.symm⟩

theorem graphOfEdges_compEdges_le {n : ℕ} (H : SimpleGraph (Fin n)) (start : Fin n) :
    graphOfEdges (compEdges H start) ≤ H :=
  fun _ _ h ↦ (graphOfEdges_compEdges_adj.mp h).2

private theorem dist_eq_path_length_of_isAcyclic {V : Type*} {H : SimpleGraph V}
    (hH : H.IsAcyclic) {r u : V} {p : H.Walk r u} (hp : p.IsPath) :
    H.dist r u = p.length := by
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have hqp : q.IsPath := q.isPath_of_length_eq_dist hq
  have heq : p = q := congrArg Subtype.val ((hH.subsingleton_path r u).elim ⟨p, hp⟩ ⟨q, hqp⟩)
  rw [heq, hq]

/-- In an acyclic graph, adjacent vertices reachable from `r` have distances from `r` differing by
exactly `1`. -/
theorem isAcyclic_dist_adj_cases {V : Type*} {H : SimpleGraph V} (hH : H.IsAcyclic)
    {r u v : V} (hru : H.Reachable r u) (huv : H.Adj u v) :
    H.dist r u + 1 = H.dist r v ∨ H.dist r v + 1 = H.dist r u := by
  classical
  obtain ⟨p⟩ := hru
  let p' := p.toPath
  have hp : p'.1.IsPath := p'.2
  have hdu : H.dist r u = p'.1.length := dist_eq_path_length_of_isAcyclic hH hp
  by_cases hv : v ∈ p'.1.support
  · right
    let q := p'.1.takeUntil v hv
    have hq : q.IsPath := hp.takeUntil hv
    have hdv : H.dist r v = q.length := dist_eq_path_length_of_isAcyclic hH hq
    have hulen : q.length < p'.1.length := by
      have hspec := congrArg Walk.length (Walk.take_spec p'.1 hv)
      rw [Walk.length_append] at hspec
      have hpos : 0 < (p'.1.dropUntil v hv).length := by
        by_contra h0
        have hnil : (p'.1.dropUntil v hv).length = 0 := by omega
        have heq : v = u := Walk.eq_of_length_eq_zero hnil
        exact huv.ne heq.symm
      change q.length + (p'.1.dropUntil v hv).length = p'.1.length at hspec
      omega
    have hu_not_mem : u ∉ q.support := by
      intro huq
      have hle : H.dist r u ≤ (q.takeUntil u huq).length := H.dist_le _
      have hspec := congrArg Walk.length (Walk.take_spec q huq)
      rw [Walk.length_append] at hspec
      omega
    have hconcat : (q.concat huv.symm).IsPath := hq.concat hu_not_mem huv.symm
    have hdu2 : H.dist r u = (q.concat huv.symm).length :=
      dist_eq_path_length_of_isAcyclic hH hconcat
    rw [Walk.length_concat] at hdu2
    omega
  · left
    have hconcat : (p'.1.concat huv).IsPath := hp.concat hv huv
    have hdv : H.dist r v = (p'.1.concat huv).length :=
      dist_eq_path_length_of_isAcyclic hH hconcat
    rw [Walk.length_concat] at hdv
    omega

/-- In an acyclic graph, a vertex `w` reachable from `r` has at most one neighbor strictly closer
to `r`. -/
theorem isAcyclic_eq_of_adj_of_dist_lt {V : Type*} {H : SimpleGraph V} (hH : H.IsAcyclic)
    {r w x y : V} (hrw : H.Reachable r w) (hx : H.Adj w x) (hy : H.Adj w y)
    (hdx : H.dist r x < H.dist r w) (hdy : H.dist r y < H.dist r w) :
    x = y := by
  classical
  have hrx : H.Reachable r x := hrw.trans hx.reachable
  have hry : H.Reachable r y := hrw.trans hy.reachable
  obtain ⟨px0⟩ := hrx
  obtain ⟨py0⟩ := hry
  let px := px0.toPath
  let py := py0.toPath
  have hpx_len : H.dist r x = px.1.length := dist_eq_path_length_of_isAcyclic hH px.2
  have hpy_len : H.dist r y = py.1.length := dist_eq_path_length_of_isAcyclic hH py.2
  have hwx : w ∉ px.1.support := by
    intro hmem
    have hle : H.dist r w ≤ (px.1.takeUntil w hmem).length := H.dist_le _
    have hspec := congrArg Walk.length (Walk.take_spec px.1 hmem)
    rw [Walk.length_append] at hspec
    omega
  have hwy : w ∉ py.1.support := by
    intro hmem
    have hle : H.dist r w ≤ (py.1.takeUntil w hmem).length := H.dist_le _
    have hspec := congrArg Walk.length (Walk.take_spec py.1 hmem)
    rw [Walk.length_append] at hspec
    omega
  have hcatx : (px.1.concat hx.symm).IsPath := px.2.concat hwx hx.symm
  have hcaty : (py.1.concat hy.symm).IsPath := py.2.concat hwy hy.symm
  have heq : px.1.concat hx.symm = py.1.concat hy.symm :=
    congrArg Subtype.val ((hH.subsingleton_path r w).elim ⟨_, hcatx⟩ ⟨_, hcaty⟩)
  have hpen := congrArg Walk.penultimate heq
  simpa [Walk.penultimate_concat] using hpen

/-- Distance in `graphOfEdges (compEdges H start)` equals distance in `H` for vertices in the
component of `start`. -/
theorem dist_graphOfEdges_compEdges_eq {n : ℕ} {H : SimpleGraph (Fin n)} {start u v : Fin n}
    (hu : u ∈ compVerts H start) :
    (graphOfEdges (compEdges H start)).dist u v = H.dist u v := by
  let HC := graphOfEdges (compEdges H start)
  have hle : HC ≤ H := graphOfEdges_compEdges_le H start
  by_cases huv : H.Reachable u v
  · have hwalk_lift : ∀ {a b : Fin n}, a ∈ compVerts H start → (p : H.Walk a b) →
        ∃ q : HC.Walk a b, q.length = p.length := by
      intro a b ha p
      induction p with
      | nil => exact ⟨.nil, rfl⟩
      | @cons x y z hxy rest ih =>
        have hxy' : HC.Adj x y := graphOfEdges_compEdges_adj.mpr ⟨ha, hxy⟩
        have hy : y ∈ compVerts H start :=
          mem_compVerts.mpr ((mem_compVerts.mp ha).trans hxy.reachable)
        obtain ⟨q, hq⟩ := ih hy
        exact ⟨.cons hxy' q, by simp [hq]⟩
    have hreachHC : HC.Reachable u v := by
      obtain ⟨p⟩ := huv
      obtain ⟨q, -⟩ := hwalk_lift hu p
      exact ⟨q⟩
    apply le_antisymm
    · obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
      obtain ⟨q, hq⟩ := hwalk_lift hu p
      exact (HC.dist_le q).trans (by omega)
    · obtain ⟨q, hq⟩ := hreachHC.exists_walk_length_eq_dist
      exact (H.dist_le (q.map (Hom.ofLE hle))).trans (by rw [Walk.length_map, hq])
  · have hnot : ¬ HC.Reachable u v := fun hr ↦ huv (hr.mono hle)
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hnot,
      SimpleGraph.dist_eq_zero_of_not_reachable huv]

/-- Canonical minimum-ID vertex of a nonempty `Finset (Fin n)`, defaulting to `fallback` if
empty. -/
def minIdOr {n : ℕ} (C : Finset (Fin n)) (fallback : Fin n) : Fin n :=
  if h : C.Nonempty then C.min' h else fallback

/-- Deterministic orientation of edge `q` computed solely from the component `(C, E)` returned by
local DFS: orient toward the endpoint strictly closer to `minIdOr C q.u` in `graphOfEdges E`. -/
noncomputable def orientByComponent {n : ℕ} (C : Finset (Fin n)) (E : Finset (EdgeQuery n))
    (q : EdgeQuery n) : EdgeDir :=
  let r := minIdOr C q.u
  let HC := graphOfEdges E
  if HC.dist r q.v < HC.dist r q.u then .forward else .backward

/-- Deterministic 2-coloring of vertex `v` computed solely from the component `(C, E)` returned by
local DFS: parity of distance from `minIdOr C v` in `graphOfEdges E`. -/
noncomputable def twoColorByComponent {n : ℕ} (C : Finset (Fin n)) (E : Finset (EdgeQuery n))
    (v : Fin n) : Fin 2 :=
  let r := minIdOr C v
  let HC := graphOfEdges E
  ⟨HC.dist r v % 2, Nat.mod_lt _ (by omega)⟩

/-- On an acyclic graph `H`, if an edge `q` of `H` is oriented via `orientByComponent` on its
component `(compVerts H q.u, compEdges H q.u)`, the resulting direction depends only on the
component and points strictly closer to the component's minimum-ID vertex. -/
theorem orientByComponent_comp_eq {n : ℕ} {H : SimpleGraph (Fin n)} (hH : H.IsAcyclic)
    {u v : Fin n} (huv : H.Adj u v) :
    let q := EdgeQuery.ofNe huv.ne
    let r := minIdOr (compVerts H u) u
    (u < v ∧ orientByComponent (compVerts H u) (compEdges H u) q = .forward →
      H.dist r v < H.dist r u) ∧
    (v < u ∧ orientByComponent (compVerts H u) (compEdges H u) q = .backward →
      H.dist r v < H.dist r u) := by
  intro q r
  have huC : u ∈ compVerts H u := self_mem_compVerts H u
  have hneC : (compVerts H u).Nonempty := ⟨u, huC⟩
  have hr_eq : ∀ x, minIdOr (compVerts H u) x = (compVerts H u).min' hneC := by
    intro x; simp [minIdOr, hneC]
  have hrC : r ∈ compVerts H u := by
    change minIdOr (compVerts H u) u ∈ compVerts H u
    rw [hr_eq]
    exact Finset.min'_mem _ hneC
  have hru : H.Reachable r u := (mem_compVerts.mp hrC).symm
  have hdist_u : (graphOfEdges (compEdges H u)).dist r u = H.dist r u :=
    dist_graphOfEdges_compEdges_eq hrC
  have hdist_v : (graphOfEdges (compEdges H u)).dist r v = H.dist r v :=
    dist_graphOfEdges_compEdges_eq hrC
  have hcases := isAcyclic_dist_adj_cases hH hru huv
  constructor
  · rintro ⟨hlt, hdir⟩
    have hq : q = ⟨u, v, hlt⟩ := EdgeQuery.ofNe_of_lt hlt
    unfold orientByComponent at hdir
    rw [hq] at hdir
    dsimp only at hdir
    change (if (graphOfEdges (compEdges H u)).dist r v < (graphOfEdges (compEdges H u)).dist r u
      then EdgeDir.forward else EdgeDir.backward) = EdgeDir.forward at hdir
    rw [hdist_u, hdist_v] at hdir
    split_ifs at hdir with h
    · exact h
  · rintro ⟨hgt, hdir⟩
    have hq : q = ⟨v, u, hgt⟩ := EdgeQuery.ofNe_of_gt hgt
    unfold orientByComponent at hdir
    rw [hq] at hdir
    dsimp only at hdir
    have hrv : minIdOr (compVerts H u) v = r := by rw [hr_eq v, ← hr_eq u]
    rw [hrv] at hdir
    rw [hdist_u, hdist_v] at hdir
    split_ifs at hdir with h
    · omega

/-- On an acyclic graph `H`, at most one incident edge of `H` at vertex `u` is oriented away from
`u` by `orientByComponent`. -/
theorem card_orientByComponent_away_le_one {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hH : H.IsAcyclic) (u : Fin n) :
    (Finset.univ.filter fun v : Fin n ↦
      ∃ h : H.Adj u v,
        (u < v ∧ orientByComponent (compVerts H u) (compEdges H u) (EdgeQuery.ofNe h.ne) =
          .forward) ∨
        (v < u ∧ orientByComponent (compVerts H u) (compEdges H u) (EdgeQuery.ofNe h.ne) =
          .backward)).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  rw [Finset.mem_filter] at hx hy
  rcases hx.2 with ⟨hux, hcx⟩
  rcases hy.2 with ⟨huy, hcy⟩
  let r := minIdOr (compVerts H u) u
  have hneC : (compVerts H u).Nonempty := ⟨u, self_mem_compVerts H u⟩
  have hrC : r ∈ compVerts H u := by
    simp only [r, minIdOr, hneC, dite_true]
    exact Finset.min'_mem _ hneC
  have hru : H.Reachable r u := (mem_compVerts.mp hrC).symm
  have hdx : H.dist r x < H.dist r u := by
    have h := orientByComponent_comp_eq hH hux
    rcases hcx with h1 | h2
    · exact h.1 h1
    · exact h.2 h2
  have hdy : H.dist r y < H.dist r u := by
    have h := orientByComponent_comp_eq hH huy
    rcases hcy with h1 | h2
    · exact h.1 h1
    · exact h.2 h2
  exact isAcyclic_eq_of_adj_of_dist_lt hH hru hux huy hdx hdy

/-- On an acyclic graph `H`, `twoColorByComponent` assigns distinct colors to any two adjacent
vertices. -/
theorem twoColorByComponent_adj_ne {n : ℕ} {H : SimpleGraph (Fin n)} (hH : H.IsAcyclic)
    {u v : Fin n} (huv : H.Adj u v) :
    twoColorByComponent (compVerts H u) (compEdges H u) u ≠
      twoColorByComponent (compVerts H v) (compEdges H v) v := by
  have hCeq : compVerts H v = compVerts H u := compVerts_eq_of_reachable huv.symm.reachable
  have hEeq : compEdges H v = compEdges H u := compEdges_eq_of_reachable huv.symm.reachable
  rw [hCeq, hEeq]
  intro hEq
  have hmod : (twoColorByComponent (compVerts H u) (compEdges H u) u).1 =
      (twoColorByComponent (compVerts H u) (compEdges H u) v).1 := congrArg Fin.val hEq
  simp only [twoColorByComponent] at hmod
  have hneC : (compVerts H u).Nonempty := ⟨u, self_mem_compVerts H u⟩
  have hru_eq : minIdOr (compVerts H u) u = (compVerts H u).min' hneC := by simp [minIdOr, hneC]
  have hrv_eq : minIdOr (compVerts H u) v = (compVerts H u).min' hneC := by simp [minIdOr, hneC]
  rw [hru_eq, hrv_eq] at hmod
  set r := (compVerts H u).min' hneC
  have hrC : r ∈ compVerts H u := Finset.min'_mem _ hneC
  rw [dist_graphOfEdges_compEdges_eq hrC, dist_graphOfEdges_compEdges_eq hrC] at hmod
  have hru : H.Reachable r u := (mem_compVerts.mp hrC).symm
  have hcases := isAcyclic_dist_adj_cases hH hru huv
  omega

/-! ### Bounded-degree list-only DFS (`alg:bdd`, `alg:color`) -/

/-- Probe adjacency-list slots `i, i + 1, ..., i + rem - 1` of vertex `v`, stopping immediately at
`none`, returning the discovered neighbors. -/
def scanNeighborsBoundedAux {n : ℕ} (v : Fin n) : ℕ → ℕ → ProbeTree n (List (Fin n))
  | _, 0 => .ret []
  | i, rem + 1 =>
      .probe (.adjList v i) fun
        | none => .ret []
        | some w => (scanNeighborsBoundedAux v (i + 1) rem).map (w :: ·)

/-- Scan all neighbors of `v` assuming `deg v ≤ Δ`, using at most `Δ` adjacency-list probes. -/
def scanNeighborsBounded {n : ℕ} (Δ : ℕ) (v : Fin n) : ProbeTree n (List (Fin n)) :=
  scanNeighborsBoundedAux v 0 Δ

theorem scanNeighborsBoundedAux_usesOnlyListAndDegree {n : ℕ} (v : Fin n) :
    ∀ i rem, (scanNeighborsBoundedAux v i rem).UsesOnlyListAndDegree
  | _, 0 => ProbeTree.usesOnlyListAndDegree_ret []
  | i, rem + 1 => by
      simp only [scanNeighborsBoundedAux]
      refine (ProbeTree.usesOnlyListAndDegree_probe_adjList v i _).mpr fun a ↦ ?_
      cases a with
      | none => exact ProbeTree.usesOnlyListAndDegree_ret []
      | some w =>
          exact ProbeTree.usesOnlyListAndDegree_map (w :: ·)
            (scanNeighborsBoundedAux_usesOnlyListAndDegree v (i + 1) rem)

theorem scanNeighborsBoundedAux_probeCount_le {n : ℕ} (G : GraphInput n) (v : Fin n) :
    ∀ i rem, (scanNeighborsBoundedAux v i rem).probeCount G ≤ rem
  | _, 0 => by simp [scanNeighborsBoundedAux]
  | i, rem + 1 => by
      simp only [scanNeighborsBoundedAux, ProbeTree.probeCount_probe, GraphInput.answer_adjList]
      cases G.adjList v i with
      | none => simp
      | some w =>
          simp only [ProbeTree.probeCount_map]
          have h := scanNeighborsBoundedAux_probeCount_le G v (i + 1) rem
          omega

theorem scanNeighborsBoundedAux_length_le {n : ℕ} (G : GraphInput n) (v : Fin n) :
    ∀ i rem, ((scanNeighborsBoundedAux v i rem).eval G).length ≤ rem
  | _, 0 => by simp [scanNeighborsBoundedAux]
  | i, rem + 1 => by
      simp only [scanNeighborsBoundedAux, ProbeTree.eval_probe, GraphInput.answer_adjList]
      cases G.adjList v i with
      | none => simp
      | some w =>
          simp only [ProbeTree.eval_map, List.length_cons]
          exact Nat.add_le_add_right (scanNeighborsBoundedAux_length_le G v (i + 1) rem) 1

theorem scanNeighborsBoundedAux_mem_eval {n : ℕ} (G : GraphInput n) (v : Fin n) :
    ∀ i rem w, w ∈ (scanNeighborsBoundedAux v i rem).eval G ↔
      ∃ j, i ≤ j ∧ j < i + rem ∧ G.adjList v j = some w
  | _, 0, w => by simp [scanNeighborsBoundedAux]; omega
  | i, rem + 1, w => by
      simp only [scanNeighborsBoundedAux, ProbeTree.eval_probe, GraphInput.answer_adjList]
      cases hcur : G.adjList v i with
      | none =>
          simp only [ProbeTree.eval_ret, List.not_mem_nil, false_iff]
          rintro ⟨j, hij, -, hj⟩
          have hge : G.deg v ≤ i := by
            by_contra hlt
            have hsome := G.adjList_isSome_of_lt (Nat.lt_of_not_ge hlt)
            rw [hcur] at hsome
            simp at hsome
          have hnone := G.adjList_none_of_ge (hge.trans hij)
          rw [hnone] at hj
          simp at hj
      | some u =>
          simp only [ProbeTree.eval_map, List.mem_cons]
          rw [scanNeighborsBoundedAux_mem_eval G v (i + 1) rem w]
          constructor
          · rintro (rfl | ⟨j, hij, hjlt, hj⟩)
            · exact ⟨i, le_rfl, by omega, hcur⟩
            · exact ⟨j, by omega, by omega, hj⟩
          · rintro ⟨j, hij, hjlt, hj⟩
            by_cases heq : j = i
            · left
              subst heq
              rw [hcur] at hj
              exact (Option.some.inj hj).symm
            · right
              exact ⟨j, by omega, by omega, hj⟩

theorem scanNeighborsBounded_mem_eval {n : ℕ} (G : GraphInput n) {Δ : ℕ} {v : Fin n}
    (hΔ : G.deg v ≤ Δ) (w : Fin n) :
    w ∈ (scanNeighborsBounded Δ v).eval G ↔ G.graph.Adj v w := by
  rw [scanNeighborsBounded, scanNeighborsBoundedAux_mem_eval]
  constructor
  · rintro ⟨j, -, -, hj⟩
    exact G.adjList_mem v j w hj
  · intro hadj
    obtain ⟨j, hjlt, hj⟩ := G.exists_adjList_eq_some hadj
    exact ⟨j, Nat.zero_le j, by omega, hj⟩

/-- Helper adding all kept incident edges of `v` from neighbor list `nbrs` into `E`. -/
private def addKeptEdges {n : ℕ} (keep : EdgeQuery n → Bool) (v : Fin n)
    (nbrs : List (Fin n)) (E : Finset (EdgeQuery n)) : Finset (EdgeQuery n) :=
  nbrs.foldl (fun acc w ↦
    if h : v ≠ w then
      let q := EdgeQuery.ofNe h
      if keep q = true then insert q acc else acc
    else acc) E

private theorem mem_addKeptEdges {n : ℕ} (keep : EdgeQuery n → Bool) (v : Fin n)
    (nbrs : List (Fin n)) (E : Finset (EdgeQuery n)) (q : EdgeQuery n) :
    q ∈ addKeptEdges keep v nbrs E ↔
      q ∈ E ∨ ∃ w ∈ nbrs, ∃ h : v ≠ w, keep (EdgeQuery.ofNe h) = true ∧ EdgeQuery.ofNe h = q := by
  induction nbrs generalizing E with
  | nil => simp [addKeptEdges]
  | cons u rest ih =>
      simp only [addKeptEdges, List.foldl_cons]
      rw [← addKeptEdges, ih]
      simp only [List.mem_cons]
      split_ifs with hvu hk
      · rw [Finset.mem_insert]
        constructor
        · rintro ((rfl | hE) | ⟨w, hw, hne, hkw, hq⟩)
          · exact Or.inr ⟨u, Or.inl rfl, hvu, hk, rfl⟩
          · exact Or.inl hE
          · exact Or.inr ⟨w, Or.inr hw, hne, hkw, hq⟩
        · rintro (hE | ⟨w, rfl | hw, hne, hkw, hq⟩)
          · exact Or.inl (Or.inr hE)
          · exact Or.inl (Or.inl hq.symm)
          · exact Or.inr ⟨w, hw, hne, hkw, hq⟩
      · constructor
        · rintro (hE | ⟨w, hw, hne, hkw, hq⟩)
          · exact Or.inl hE
          · exact Or.inr ⟨w, Or.inr hw, hne, hkw, hq⟩
        · rintro (hE | ⟨w, rfl | hw, hne, hkw, hq⟩)
          · exact Or.inl hE
          · exact absurd hkw hk
          · exact Or.inr ⟨w, hw, hne, hkw, hq⟩
      · constructor
        · rintro (hE | ⟨w, hw, hne, hkw, hq⟩)
          · exact Or.inl hE
          · exact Or.inr ⟨w, Or.inr hw, hne, hkw, hq⟩
        · rintro (hE | ⟨w, rfl | hw, hne, hkw, hq⟩)
          · exact Or.inl hE
          · exact absurd hne hvu
          · exact Or.inr ⟨w, hw, hne, hkw, hq⟩

/-- Filter neighbors `w` of `v` that are kept by `keep` and not yet in `visited`, deduplicated. -/
private def newKeptNeighbors {n : ℕ} (keep : EdgeQuery n → Bool) (v : Fin n)
    (visited : Finset (Fin n)) (nbrs : List (Fin n)) : List (Fin n) :=
  (nbrs.filter fun w ↦
    if h : v ≠ w then keep (EdgeQuery.ofNe h) && decide (w ∉ visited) else false).dedup

private theorem mem_newKeptNeighbors {n : ℕ} (keep : EdgeQuery n → Bool) (v : Fin n)
    (visited : Finset (Fin n)) (nbrs : List (Fin n)) (w : Fin n) :
    w ∈ newKeptNeighbors keep v visited nbrs ↔
      w ∈ nbrs ∧ w ∉ visited ∧ ∃ h : v ≠ w, keep (EdgeQuery.ofNe h) = true := by
  simp only [newKeptNeighbors, List.mem_dedup, List.mem_filter]
  split_ifs with hvw
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, hvw, h2⟩, fun ⟨h1, h3, _, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
  · simp only [and_false, false_iff, not_and, not_exists]
    intro _ _ h
    exact absurd h hvw

private theorem nodup_newKeptNeighbors {n : ℕ} (keep : EdgeQuery n → Bool) (v : Fin n)
    (visited : Finset (Fin n)) (nbrs : List (Fin n)) :
    (newKeptNeighbors keep v visited nbrs).Nodup :=
  List.nodup_dedup _

private theorem length_newKeptNeighbors_le {n : ℕ} (keep : EdgeQuery n → Bool) (v : Fin n)
    (visited : Finset (Fin n)) (nbrs : List (Fin n)) :
    (newKeptNeighbors keep v visited nbrs).length ≤ nbrs.length :=
  (List.Sublist.length_le (List.dedup_sublist _)).trans (List.length_filter_le _ _)

/-- A closed set containing `start` contains the entire connected component of `start`. -/
private theorem compVerts_subset_of_closed {n : ℕ} {H : SimpleGraph (Fin n)} {start : Fin n}
    {S : Finset (Fin n)} (hstart : start ∈ S)
    (hclosed : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S) :
    compVerts H start ⊆ S := by
  intro w hw
  obtain ⟨p⟩ := mem_compVerts.mp hw
  clear hw
  induction p with
  | nil => exact hstart
  | @cons a b c hab _ ih => exact ih (hclosed a hstart b hab)

/-- Bounded-degree DFS worklist loop: pops a vertex from `stack`, scans its adjacency list (up to
`Δ` probes), records kept edges and unvisited kept neighbors, and recurses. -/
def dfsBoundedLoop {n : ℕ} (Δ : ℕ) (keep : EdgeQuery n → Bool) :
    ℕ → List (Fin n) → Finset (Fin n) → Finset (EdgeQuery n) →
      ProbeTree n (Finset (Fin n) × Finset (EdgeQuery n))
  | 0, _, visited, edges => .ret (visited, edges)
  | _ + 1, [], visited, edges => .ret (visited, edges)
  | fuel + 1, v :: rest, visited, edges =>
      (scanNeighborsBounded Δ v).bind fun nbrs ↦
        let fresh := newKeptNeighbors keep v visited nbrs
        let visited' := visited ∪ fresh.toFinset
        let edges' := addKeptEdges keep v nbrs edges
        dfsBoundedLoop Δ keep fuel (fresh ++ rest) visited' edges'

/-- Run bounded-degree adjacency-list-only DFS from `start` along edges satisfying `keep`. -/
def dfsBounded {n : ℕ} (Δ : ℕ) (keep : EdgeQuery n → Bool) (start : Fin n) :
    ProbeTree n (Finset (Fin n) × Finset (EdgeQuery n)) :=
  dfsBoundedLoop Δ keep n [start] {start} ∅

theorem dfsBoundedLoop_usesOnlyListAndDegree {n : ℕ} (Δ : ℕ) (keep : EdgeQuery n → Bool) :
    ∀ fuel stack visited edges,
      (dfsBoundedLoop Δ keep fuel stack visited edges).UsesOnlyListAndDegree
  | 0, _, _, _ => ProbeTree.usesOnlyListAndDegree_ret _
  | _ + 1, [], _, _ => ProbeTree.usesOnlyListAndDegree_ret _
  | fuel + 1, v :: _, _, _ =>
      ProbeTree.usesOnlyListAndDegree_bind
        (scanNeighborsBoundedAux_usesOnlyListAndDegree v 0 Δ)
        (fun _ ↦ dfsBoundedLoop_usesOnlyListAndDegree Δ keep fuel _ _ _)

theorem dfsBounded_usesOnlyListAndDegree {n : ℕ} (Δ : ℕ) (keep : EdgeQuery n → Bool)
    (start : Fin n) : (dfsBounded Δ keep start).UsesOnlyListAndDegree :=
  dfsBoundedLoop_usesOnlyListAndDegree Δ keep n [start] {start} ∅

private theorem edges_eq_compEdges_of_visited {n : ℕ} {H : SimpleGraph (Fin n)} {start : Fin n}
    {edges : Finset (EdgeQuery n)}
    (hedges : ∀ q, q ∈ edges ↔ ∃ x ∈ compVerts H start, ∃ y, ∃ h : H.Adj x y,
      EdgeQuery.ofNe h.ne = q) :
    edges = compEdges H start := by
  ext q
  rw [hedges, mem_compEdges]
  constructor
  · rintro ⟨x, hx, y, hxy, hq⟩
    have hy : y ∈ compVerts H start :=
      mem_compVerts.mpr ((mem_compVerts.mp hx).trans hxy.reachable)
    rcases lt_or_gt_of_ne hxy.ne with hlt | hgt
    · rw [EdgeQuery.ofNe_of_lt hlt] at hq
      rw [← hq]; exact ⟨hx, hxy⟩
    · rw [EdgeQuery.ofNe_of_gt hgt] at hq
      rw [← hq]; exact ⟨hy, hxy.symm⟩
  · rintro ⟨hqu, hadj⟩
    exact ⟨q.u, hqu, q.v, hadj, EdgeQuery.ofNe_of_lt q.lt⟩

private theorem dfsBoundedLoop_spec {n : ℕ} (G : GraphInput n) {Δ : ℕ}
    (hΔ : ∀ v, G.deg v ≤ Δ) (keep : EdgeQuery n → Bool) (start : Fin n) :
    let H := filteredGraph G.graph keep (fun _ ↦ true)
    ∀ (fuel : ℕ) (stack : List (Fin n)) (visited : Finset (Fin n)) (edges : Finset (EdgeQuery n)),
      start ∈ visited →
      stack.Nodup →
      (∀ x ∈ stack, x ∈ visited) →
      visited ⊆ compVerts H start →
      (∀ x ∈ visited, x ∉ stack → ∀ y, H.Adj x y → y ∈ visited) →
      (∀ q, q ∈ edges ↔ ∃ x ∈ visited, x ∉ stack ∧ ∃ y, ∃ h : H.Adj x y,
        EdgeQuery.ofNe h.ne = q) →
      (compVerts H start).card - (visited.card - stack.length) ≤ fuel →
      (dfsBoundedLoop Δ keep fuel stack visited edges).eval G =
        (compVerts H start, compEdges H start) ∧
      (dfsBoundedLoop Δ keep fuel stack visited edges).probeCount G ≤
        Δ * ((compVerts H start).card - (visited.card - stack.length)) := by
  intro H fuel
  induction fuel with
  | zero =>
      intro stack visited edges hstart hnd hsub_sv hsub_vc hclosed hedges hfuel
      have hcard_le : visited.card ≤ (compVerts H start).card := Finset.card_le_card hsub_vc
      have hstack_le : stack.length ≤ visited.card := by
        rw [← List.toFinset_card_of_nodup hnd]
        exact Finset.card_le_card fun x hx ↦ hsub_sv x (List.mem_toFinset.mp hx)
      have hstack_nil : stack = [] := by
        cases stack with
        | nil => rfl
        | cons v rest =>
          have hpos : 0 < (v :: rest).length := by simp
          omega
      subst hstack_nil
      have hvc_eq : visited = compVerts H start :=
        Finset.eq_of_subset_of_card_le hsub_vc (by simp at hfuel; omega)
      simp only [dfsBoundedLoop, ProbeTree.eval_ret, ProbeTree.probeCount_ret, Nat.zero_le,
        and_true]
      refine Prod.ext hvc_eq ?_
      refine edges_eq_compEdges_of_visited fun q ↦ ?_
      rw [hedges, hvc_eq]
      simp
  | succ fuel ih =>
      intro stack visited edges hstart hnd hsub_sv hsub_vc hclosed hedges hfuel
      cases stack with
      | nil =>
          have hvc_eq : visited = compVerts H start :=
            Finset.Subset.antisymm hsub_vc
              (compVerts_subset_of_closed hstart fun x hx y hxy ↦ hclosed x hx (by simp) y hxy)
          simp only [dfsBoundedLoop, ProbeTree.eval_ret, ProbeTree.probeCount_ret, Nat.zero_le,
            and_true]
          refine Prod.ext hvc_eq ?_
          refine edges_eq_compEdges_of_visited fun q ↦ ?_
          rw [hedges, hvc_eq]
          simp
      | cons v rest =>
          simp only [dfsBoundedLoop, ProbeTree.eval_bind, ProbeTree.probeCount_bind]
          set nbrs := (scanNeighborsBounded Δ v).eval G
          set fresh := newKeptNeighbors keep v visited nbrs
          set visited' := visited ∪ fresh.toFinset
          set edges' := addKeptEdges keep v nbrs edges
          have hv_vis : v ∈ visited := hsub_sv v (List.mem_cons_self ..)
          have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
          have hv_not_rest : v ∉ rest := (List.nodup_cons.mp hnd).1
          have hfresh_nd : fresh.Nodup := nodup_newKeptNeighbors keep v visited nbrs
          have hfresh_disj_vis : Disjoint visited fresh.toFinset := by
            rw [Finset.disjoint_left]
            intro x hx hxf
            exact ((mem_newKeptNeighbors keep v visited nbrs x).mp (List.mem_toFinset.mp hxf)).2.1
              hx
          have hfresh_disj_rest : ∀ x ∈ fresh, x ∉ rest := fun x hxf hxr ↦
            ((mem_newKeptNeighbors keep v visited nbrs x).mp hxf).2.1
              (hsub_sv x (List.mem_cons_of_mem v hxr))
          have hnd' : (fresh ++ rest).Nodup :=
            List.nodup_append.mpr ⟨hfresh_nd, hrest_nd, fun x hxf y hyr hxy ↦
              hfresh_disj_rest x hxf (hxy ▸ hyr)⟩
          have hsub_sv' : ∀ x ∈ fresh ++ rest, x ∈ visited' := by
            intro x hx
            rw [Finset.mem_union]
            rcases List.mem_append.mp hx with hxf | hxr
            · exact Or.inr (List.mem_toFinset.mpr hxf)
            · exact Or.inl (hsub_sv x (List.mem_cons_of_mem v hxr))
          have hnbr_iff : ∀ w, w ∈ nbrs ↔ G.graph.Adj v w :=
            scanNeighborsBounded_mem_eval G (hΔ v)
          have hsub_vc' : visited' ⊆ compVerts H start := by
            intro x hx
            rw [Finset.mem_union] at hx
            rcases hx with hxv | hxf
            · exact hsub_vc hxv
            · rcases (mem_newKeptNeighbors keep v visited nbrs x).mp
                (List.mem_toFinset.mp hxf) with ⟨hxn, -, hne, hk⟩
              have hadjH : H.Adj v x := ⟨(hnbr_iff x).mp hxn, rfl, rfl, hne, hk⟩
              exact mem_compVerts.mpr ((mem_compVerts.mp (hsub_vc hv_vis)).trans hadjH.reachable)
          have hclosed' : ∀ x ∈ visited', x ∉ fresh ++ rest → ∀ y, H.Adj x y → y ∈ visited' := by
            intro x hx hnx y hxy
            rw [List.mem_append, not_or] at hnx
            rw [Finset.mem_union] at hx ⊢
            rcases hx with hxv | hxf
            · by_cases hxv' : x = v
              · subst hxv'
                by_cases hyv : y ∈ visited
                · exact Or.inl hyv
                · right
                  rw [List.mem_toFinset, mem_newKeptNeighbors]
                  exact ⟨(hnbr_iff y).mpr hxy.1, hyv, hxy.2.2.2⟩
              · exact Or.inl (hclosed x hxv (by simp [hxv', hnx.2]) y hxy)
            · exact absurd (List.mem_toFinset.mp hxf) hnx.1
          have hedges' : ∀ q, q ∈ edges' ↔ ∃ x ∈ visited', x ∉ fresh ++ rest ∧
              ∃ y, ∃ h : H.Adj x y, EdgeQuery.ofNe h.ne = q := by
            intro q
            rw [mem_addKeptEdges, hedges]
            constructor
            · rintro (⟨x, hx, hnx, y, hxy, hq⟩ | ⟨w, hw, hne, hk, hq⟩)
              · refine ⟨x, Finset.mem_union_left _ hx, ?_, y, hxy, hq⟩
                rw [List.mem_append, not_or]
                refine ⟨fun hxf ↦ ((mem_newKeptNeighbors keep v visited nbrs x).mp hxf).2.1 hx,
                  fun hxr ↦ hnx (List.mem_cons_of_mem v hxr)⟩
              · have hvwH : H.Adj v w := ⟨(hnbr_iff w).mp hw, rfl, rfl, hne, hk⟩
                refine ⟨v, Finset.mem_union_left _ hv_vis, ?_, w, hvwH, hq⟩
                rw [List.mem_append, not_or]
                exact ⟨fun hvf ↦ ((mem_newKeptNeighbors keep v visited nbrs v).mp hvf).2.1 hv_vis,
                  hv_not_rest⟩
            · rintro ⟨x, hx, hnx, y, hxy, hq⟩
              rw [List.mem_append, not_or] at hnx
              rw [Finset.mem_union] at hx
              rcases hx with hxv | hxf
              · by_cases hxv' : x = v
                · subst hxv'
                  right
                  rcases hxy.2.2.2 with ⟨hne, hk⟩
                  exact ⟨y, (hnbr_iff y).mpr hxy.1, hne, hk, hq⟩
                · left
                  exact ⟨x, hxv, by simp [hxv', hnx.2], y, hxy, hq⟩
              · exact absurd (List.mem_toFinset.mp hxf) hnx.1
          have hcard_vis' : visited'.card = visited.card + fresh.length := by
            rw [Finset.card_union_of_disjoint hfresh_disj_vis,
              List.toFinset_card_of_nodup hfresh_nd]
          have hlen_stack' : (fresh ++ rest).length = fresh.length + rest.length :=
            List.length_append
          have hstack_le : (v :: rest).length ≤ visited.card := by
            rw [← List.toFinset_card_of_nodup hnd]
            exact Finset.card_le_card fun x hx ↦ hsub_sv x (List.mem_toFinset.mp hx)
          have hcard_le : visited.card ≤ (compVerts H start).card := Finset.card_le_card hsub_vc
          have hrem_eq : (compVerts H start).card - (visited'.card - (fresh ++ rest).length) + 1 =
              (compVerts H start).card - (visited.card - (v :: rest).length) := by
            simp only [List.length_cons] at hstack_le ⊢
            omega
          have hfuel' :
              (compVerts H start).card - (visited'.card - (fresh ++ rest).length) ≤ fuel := by
            omega
          obtain ⟨heval', hprobes'⟩ := ih (fresh ++ rest) visited' edges'
            (Finset.mem_union_left _ hstart) hnd' hsub_sv' hsub_vc' hclosed' hedges' hfuel'
          refine ⟨heval', ?_⟩
          have hscan : (scanNeighborsBounded Δ v).probeCount G ≤ Δ :=
            scanNeighborsBoundedAux_probeCount_le G v 0 Δ
          calc (scanNeighborsBounded Δ v).probeCount G +
                (dfsBoundedLoop Δ keep fuel (fresh ++ rest) visited' edges').probeCount G
              ≤ Δ + Δ * ((compVerts H start).card - (visited'.card - (fresh ++ rest).length)) :=
                  Nat.add_le_add hscan hprobes'
            _ = Δ * ((compVerts H start).card - (visited'.card - (fresh ++ rest).length) + 1) := by
                  ring
            _ = Δ * ((compVerts H start).card - (visited.card - (v :: rest).length)) := by
                  rw [hrem_eq]

/-- Combined evaluation and probe-count specification of `dfsBounded`. -/
private theorem dfsBounded_spec {n : ℕ} (G : GraphInput n) {Δ : ℕ} (hΔ : ∀ v, G.deg v ≤ Δ)
    (keep : EdgeQuery n → Bool) (start : Fin n) :
    let H := filteredGraph G.graph keep (fun _ ↦ true)
    (dfsBounded Δ keep start).eval G = (compVerts H start, compEdges H start) ∧
    (dfsBounded Δ keep start).probeCount G ≤ Δ * (compVerts H start).card := by
  intro H
  have hspec := dfsBoundedLoop_spec G hΔ keep start n [start] {start} ∅
    (Finset.mem_singleton_self start) (List.nodup_singleton start)
    (by simp) (Finset.singleton_subset_iff.mpr (self_mem_compVerts H start))
    (by
      intro x hx hnx
      simp only [Finset.mem_singleton, List.mem_singleton] at hx hnx
      exact absurd hx hnx)
    (by intro q; simp)
    (by
      have hcard : (compVerts H start).card ≤ n := by
        simpa using Finset.card_le_univ (compVerts H start)
      simpa using hcard)
  exact ⟨hspec.1, by simpa [dfsBounded] using hspec.2⟩

/-- `dfsBounded` returns the exact connected component `(compVerts, compEdges)` of `start` in the
filtered subgraph `filteredGraph G.graph keep (fun _ ↦ true)`. -/
theorem dfsBounded_eval_eq {n : ℕ} (G : GraphInput n) {Δ : ℕ} (hΔ : ∀ v, G.deg v ≤ Δ)
    (keep : EdgeQuery n → Bool) (start : Fin n) :
    let H := filteredGraph G.graph keep (fun _ ↦ true)
    (dfsBounded Δ keep start).eval G = (compVerts H start, compEdges H start) :=
  (dfsBounded_spec G hΔ keep start).1

/-- `dfsBounded` uses at most `Δ * |compVerts H start|` oracle probes. -/
theorem dfsBounded_probeCount_le {n : ℕ} (G : GraphInput n) {Δ : ℕ} (hΔ : ∀ v, G.deg v ≤ Δ)
    (keep : EdgeQuery n → Bool) (start : Fin n) :
    let H := filteredGraph G.graph keep (fun _ ↦ true)
    (dfsBounded Δ keep start).probeCount G ≤ Δ * (compVerts H start).card :=
  (dfsBounded_spec G hΔ keep start).2

/-! ### Degree-threshold DFS (`alg:large-r`) -/

/-- Probe the degree of every vertex in `cands`, returning pairs `(w, deg w)` for those with
`deg w < thresh`. Uses exactly `cands.length` degree probes. -/
def filterLowDeg {n : ℕ} (thresh : ℕ) : List (Fin n) → ProbeTree n (List (Fin n × ℕ))
  | [] => .ret []
  | w :: rest =>
      .probe (.degree w) fun d ↦
        (filterLowDeg thresh rest).map fun acc ↦
          if d < thresh then (w, d) :: acc else acc

theorem filterLowDeg_usesOnlyListAndDegree {n : ℕ} (thresh : ℕ) :
    ∀ cands : List (Fin n), (filterLowDeg thresh cands).UsesOnlyListAndDegree
  | [] => ProbeTree.usesOnlyListAndDegree_ret []
  | w :: rest =>
      (ProbeTree.usesOnlyListAndDegree_probe_degree w _).mpr fun _ ↦
        ProbeTree.usesOnlyListAndDegree_map _
          (filterLowDeg_usesOnlyListAndDegree thresh rest)

theorem filterLowDeg_probeCount {n : ℕ} (G : GraphInput n) (thresh : ℕ) :
    ∀ cands : List (Fin n), (filterLowDeg thresh cands).probeCount G = cands.length
  | [] => by simp [filterLowDeg]
  | _ :: rest => by
      simp only [filterLowDeg, ProbeTree.probeCount_probe, ProbeTree.probeCount_map,
        filterLowDeg_probeCount G thresh rest, List.length_cons]
      omega

theorem filterLowDeg_mem_eval {n : ℕ} (G : GraphInput n) (thresh : ℕ) :
    ∀ (cands : List (Fin n)) (p : Fin n × ℕ),
      p ∈ (filterLowDeg thresh cands).eval G ↔
        p.1 ∈ cands ∧ p.2 = G.deg p.1 ∧ G.deg p.1 < thresh
  | [], _ => by simp [filterLowDeg]
  | w :: rest, p => by
      simp only [filterLowDeg, ProbeTree.eval_probe, GraphInput.answer_degree, ProbeTree.eval_map]
      by_cases hw : G.deg w < thresh
      · simp only [hw, ↓reduceIte, List.mem_cons, filterLowDeg_mem_eval G thresh rest p]
        constructor
        · rintro (rfl | ⟨hm, hd, hlt⟩)
          · exact ⟨Or.inl rfl, rfl, hw⟩
          · exact ⟨Or.inr hm, hd, hlt⟩
        · rintro ⟨rfl | hm, hd, hlt⟩
          · left; exact Prod.ext rfl hd
          · right; exact ⟨hm, hd, hlt⟩
      · simp only [hw, ↓reduceIte, List.mem_cons, filterLowDeg_mem_eval G thresh rest p]
        constructor
        · rintro ⟨hm, hd, hlt⟩
          exact ⟨Or.inr hm, hd, hlt⟩
        · rintro ⟨rfl | hm, hd, hlt⟩
          · exact absurd hlt hw
          · exact ⟨hm, hd, hlt⟩

theorem filterLowDeg_nodup_fst {n : ℕ} (G : GraphInput n) (thresh : ℕ) :
    ∀ {cands : List (Fin n)}, cands.Nodup →
      (((filterLowDeg thresh cands).eval G).map Prod.fst).Nodup
  | [], _ => by simp [filterLowDeg]
  | w :: rest, hnd => by
      rcases List.nodup_cons.mp hnd with ⟨hw, hrest⟩
      simp only [filterLowDeg, ProbeTree.eval_probe, GraphInput.answer_degree, ProbeTree.eval_map]
      split_ifs
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, filterLowDeg_nodup_fst G thresh hrest⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨p, hp, hpf⟩
        have := ((filterLowDeg_mem_eval G thresh rest p).mp hp).1
        exact hw (hpf ▸ this)
      · exact filterLowDeg_nodup_fst G thresh hrest

/-- Degree-threshold DFS worklist loop: each vertex `(v, d)` on `stack` is non-large (`d < thresh`),
so expanding `v` scans `d` adjacency-list slots and checks degrees of unvisited kept neighbors. -/
def dfsThresholdLoop {n : ℕ} (thresh : ℕ) (keep : EdgeQuery n → Bool) :
    ℕ → List (Fin n × ℕ) → Finset (Fin n) → Finset (EdgeQuery n) →
      ProbeTree n (Finset (Fin n) × Finset (EdgeQuery n))
  | 0, _, visited, edges => .ret (visited, edges)
  | _ + 1, [], visited, edges => .ret (visited, edges)
  | fuel + 1, (v, d) :: rest, visited, edges =>
      (scanNeighborsBounded d v).bind fun nbrs ↦
        let cands := newKeptNeighbors keep v visited nbrs
        (filterLowDeg thresh cands).bind fun fresh ↦
          let freshVerts := fresh.map Prod.fst
          let visited' := visited ∪ freshVerts.toFinset
          let activeNbrs := nbrs.filter (· ∈ visited) ++ freshVerts
          let edges' := addKeptEdges keep v activeNbrs edges
          dfsThresholdLoop thresh keep fuel (fresh ++ rest) visited' edges'

/-- Degree-threshold DFS starting from `start`, stopping at vertices with `deg ≥ thresh`. -/
def dfsThreshold {n : ℕ} (thresh : ℕ) (keep : EdgeQuery n → Bool) (start : Fin n) :
    ProbeTree n (Finset (Fin n) × Finset (EdgeQuery n)) :=
  .probe (.degree start) fun d ↦
    if d < thresh then
      dfsThresholdLoop thresh keep n [(start, d)] {start} ∅
    else
      .ret ({start}, ∅)

theorem dfsThresholdLoop_usesOnlyListAndDegree {n : ℕ} (thresh : ℕ) (keep : EdgeQuery n → Bool) :
    ∀ fuel stack visited edges,
      (dfsThresholdLoop thresh keep fuel stack visited edges).UsesOnlyListAndDegree
  | 0, _, _, _ => ProbeTree.usesOnlyListAndDegree_ret _
  | _ + 1, [], _, _ => ProbeTree.usesOnlyListAndDegree_ret _
  | fuel + 1, (v, d) :: _, visited, _ =>
      ProbeTree.usesOnlyListAndDegree_bind
        (scanNeighborsBoundedAux_usesOnlyListAndDegree v 0 d)
        (fun nbrs ↦ ProbeTree.usesOnlyListAndDegree_bind
          (filterLowDeg_usesOnlyListAndDegree thresh (newKeptNeighbors keep v visited nbrs))
          (fun _ ↦ dfsThresholdLoop_usesOnlyListAndDegree thresh keep fuel _ _ _))

theorem dfsThreshold_usesOnlyListAndDegree {n : ℕ} (thresh : ℕ) (keep : EdgeQuery n → Bool)
    (start : Fin n) : (dfsThreshold thresh keep start).UsesOnlyListAndDegree := by
  refine (ProbeTree.usesOnlyListAndDegree_probe_degree start _).mpr fun d ↦ ?_
  split_ifs
  · exact dfsThresholdLoop_usesOnlyListAndDegree thresh keep n [(start, d)] {start} ∅
  · exact ProbeTree.usesOnlyListAndDegree_ret _

private theorem dfsThresholdLoop_spec {n : ℕ} (G : GraphInput n) (thresh : ℕ)
    (keep : EdgeQuery n → Bool) (start : Fin n) :
    let active : Fin n → Bool := fun v ↦ decide (G.deg v < thresh)
    let H := filteredGraph G.graph keep active
    ∀ (fuel : ℕ) (stack : List (Fin n × ℕ)) (visited : Finset (Fin n))
      (edges : Finset (EdgeQuery n)),
      start ∈ visited →
      (stack.map Prod.fst).Nodup →
      (∀ p ∈ stack, p.1 ∈ visited ∧ p.2 = G.deg p.1 ∧ G.deg p.1 < thresh) →
      (∀ x ∈ visited, G.deg x < thresh) →
      visited ⊆ compVerts H start →
      (∀ x ∈ visited, x ∉ stack.map Prod.fst → ∀ y, H.Adj x y → y ∈ visited) →
      (∀ q, q ∈ edges ↔ ∃ x ∈ visited, x ∉ stack.map Prod.fst ∧
        ∃ y, ∃ h : H.Adj x y, EdgeQuery.ofNe h.ne = q) →
      (compVerts H start).card - (visited.card - stack.length) ≤ fuel →
      (dfsThresholdLoop thresh keep fuel stack visited edges).eval G =
        (compVerts H start, compEdges H start) ∧
      (dfsThresholdLoop thresh keep fuel stack visited edges).probeCount G ≤
        2 * ∑ x ∈ compVerts H start \ (visited \ (stack.map Prod.fst).toFinset), G.deg x := by
  intro active H fuel
  induction fuel with
  | zero =>
      intro stack visited edges hstart hnd hstack hvis_low hsub_vc hclosed hedges hfuel
      have hcard_le : visited.card ≤ (compVerts H start).card := Finset.card_le_card hsub_vc
      have hstack_le : stack.length ≤ visited.card := by
        rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hnd]
        exact Finset.card_le_card fun x hx ↦ by
          rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨p, hp, rfl⟩
          exact (hstack p hp).1
      have hstack_nil : stack = [] := by
        cases stack with
        | nil => rfl
        | cons p rest =>
          have hpos : 0 < (p :: rest).length := by simp
          omega
      subst hstack_nil
      have hvc_eq : visited = compVerts H start :=
        Finset.eq_of_subset_of_card_le hsub_vc (by simp at hfuel; omega)
      simp only [dfsThresholdLoop, ProbeTree.eval_ret, ProbeTree.probeCount_ret, Nat.zero_le,
        and_true]
      refine Prod.ext hvc_eq ?_
      refine edges_eq_compEdges_of_visited fun q ↦ ?_
      rw [hedges, hvc_eq]
      simp
  | succ fuel ih =>
      intro stack visited edges hstart hnd hstack hvis_low hsub_vc hclosed hedges hfuel
      cases stack with
      | nil =>
          have hvc_eq : visited = compVerts H start :=
            Finset.Subset.antisymm hsub_vc
              (compVerts_subset_of_closed hstart fun x hx y hxy ↦ hclosed x hx (by simp) y hxy)
          simp only [dfsThresholdLoop, ProbeTree.eval_ret, ProbeTree.probeCount_ret, Nat.zero_le,
            and_true]
          refine Prod.ext hvc_eq ?_
          refine edges_eq_compEdges_of_visited fun q ↦ ?_
          rw [hedges, hvc_eq]
          simp
      | cons vd rest =>
          rcases vd with ⟨v, d⟩
          simp only [dfsThresholdLoop, ProbeTree.eval_bind, ProbeTree.probeCount_bind]
          have hv_spec := hstack (v, d) (List.mem_cons_self ..)
          have hv_vis : v ∈ visited := hv_spec.1
          have hd_eq : d = G.deg v := hv_spec.2.1
          have hv_low : G.deg v < thresh := hv_spec.2.2
          set nbrs := (scanNeighborsBounded d v).eval G
          set cands := newKeptNeighbors keep v visited nbrs
          set fresh := (filterLowDeg thresh cands).eval G
          set freshVerts := fresh.map Prod.fst
          set visited' := visited ∪ freshVerts.toFinset
          set activeNbrs := nbrs.filter (· ∈ visited) ++ freshVerts
          set edges' := addKeptEdges keep v activeNbrs edges
          have hnbr_iff : ∀ w, w ∈ nbrs ↔ G.graph.Adj v w :=
            scanNeighborsBounded_mem_eval G (by omega)
          have hrest_nd : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
          have hv_not_rest : v ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
          have hfresh_nd : freshVerts.Nodup :=
            filterLowDeg_nodup_fst G thresh (nodup_newKeptNeighbors keep v visited nbrs)
          have hmem_freshVerts : ∀ x, x ∈ freshVerts ↔
              x ∈ nbrs ∧ x ∉ visited ∧ G.deg x < thresh ∧
              ∃ h : v ≠ x, keep (EdgeQuery.ofNe h) = true := by
            intro x
            simp only [freshVerts, List.mem_map]
            constructor
            · rintro ⟨p, hp, rfl⟩
              rcases (filterLowDeg_mem_eval G thresh cands p).mp hp with ⟨hc, -, hlt⟩
              rcases (mem_newKeptNeighbors keep v visited nbrs p.1).mp hc with ⟨hn, hnv, hne, hk⟩
              exact ⟨hn, hnv, hlt, hne, hk⟩
            · rintro ⟨hn, hnv, hlt, hne, hk⟩
              refine ⟨(x, G.deg x), ?_, rfl⟩
              rw [filterLowDeg_mem_eval]
              exact ⟨(mem_newKeptNeighbors keep v visited nbrs x).mpr ⟨hn, hnv, hne, hk⟩, rfl, hlt⟩
          have hfresh_disj_vis : Disjoint visited freshVerts.toFinset := by
            rw [Finset.disjoint_left]
            intro x hx hxf
            exact ((hmem_freshVerts x).mp (List.mem_toFinset.mp hxf)).2.1 hx
          have hfresh_disj_rest : ∀ x ∈ freshVerts, x ∉ rest.map Prod.fst := fun x hxf hxr ↦ by
            rcases List.mem_map.mp hxr with ⟨p, hp, rfl⟩
            exact ((hmem_freshVerts p.1).mp hxf).2.1 (hstack p (List.mem_cons_of_mem _ hp)).1
          have hnd' : ((fresh ++ rest).map Prod.fst).Nodup := by
            rw [List.map_append]
            exact List.nodup_append.mpr ⟨hfresh_nd, hrest_nd, fun x hxf y hyr hxy ↦
              hfresh_disj_rest x hxf (hxy ▸ hyr)⟩
          have hstack' : ∀ p ∈ fresh ++ rest, p.1 ∈ visited' ∧ p.2 = G.deg p.1 ∧
              G.deg p.1 < thresh := by
            intro p hp
            rcases List.mem_append.mp hp with hpf | hpr
            · rcases (filterLowDeg_mem_eval G thresh cands p).mp hpf with ⟨-, hd, hlt⟩
              exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr
                (List.mem_map.mpr ⟨p, hpf, rfl⟩)), hd, hlt⟩
            · rcases hstack p (List.mem_cons_of_mem _ hpr) with ⟨hvis, hd, hlt⟩
              exact ⟨Finset.mem_union_left _ hvis, hd, hlt⟩
          have hvis_low' : ∀ x ∈ visited', G.deg x < thresh := by
            intro x hx
            rw [Finset.mem_union] at hx
            rcases hx with hxv | hxf
            · exact hvis_low x hxv
            · exact ((hmem_freshVerts x).mp (List.mem_toFinset.mp hxf)).2.2.1
          have hsub_vc' : visited' ⊆ compVerts H start := by
            intro x hx
            rw [Finset.mem_union] at hx
            rcases hx with hxv | hxf
            · exact hsub_vc hxv
            · rcases (hmem_freshVerts x).mp (List.mem_toFinset.mp hxf) with ⟨hxn, -, hlt, hne, hk⟩
              have hadjH : H.Adj v x :=
                ⟨(hnbr_iff x).mp hxn, decide_eq_true hv_low, decide_eq_true hlt, hne, hk⟩
              exact mem_compVerts.mpr ((mem_compVerts.mp (hsub_vc hv_vis)).trans hadjH.reachable)
          have hclosed' : ∀ x ∈ visited', x ∉ (fresh ++ rest).map Prod.fst →
              ∀ y, H.Adj x y → y ∈ visited' := by
            intro x hx hnx y hxy
            rw [List.map_append, List.mem_append, not_or] at hnx
            rw [Finset.mem_union] at hx ⊢
            rcases hx with hxv | hxf
            · by_cases hxv' : x = v
              · subst hxv'
                by_cases hyv : y ∈ visited
                · exact Or.inl hyv
                · right
                  rw [List.mem_toFinset, hmem_freshVerts]
                  exact ⟨(hnbr_iff y).mpr hxy.1, hyv, of_decide_eq_true hxy.2.2.1, hxy.2.2.2⟩
              · exact Or.inl (hclosed x hxv (by simp [hxv', hnx.2]) y hxy)
            · exact absurd (List.mem_toFinset.mp hxf) hnx.1
          have hmem_activeNbrs : ∀ w, w ∈ activeNbrs ↔
              (w ∈ nbrs ∧ w ∈ visited) ∨ w ∈ freshVerts := by
            intro w
            simp [activeNbrs]
          have hedges' : ∀ q, q ∈ edges' ↔ ∃ x ∈ visited', x ∉ (fresh ++ rest).map Prod.fst ∧
              ∃ y, ∃ h : H.Adj x y, EdgeQuery.ofNe h.ne = q := by
            intro q
            rw [mem_addKeptEdges, hedges]
            constructor
            · rintro (⟨x, hx, hnx, y, hxy, hq⟩ | ⟨w, hw, hne, hk, hq⟩)
              · refine ⟨x, Finset.mem_union_left _ hx, ?_, y, hxy, hq⟩
                rw [List.map_append, List.mem_append, not_or]
                refine ⟨fun hxf ↦ ((hmem_freshVerts x).mp hxf).2.1 hx,
                  fun hxr ↦ hnx (List.mem_cons_of_mem v hxr)⟩
              · rcases (hmem_activeNbrs w).mp hw with ⟨hwn, hwv⟩ | hwf
                · have hvwH : H.Adj v w :=
                    ⟨(hnbr_iff w).mp hwn, decide_eq_true hv_low,
                      decide_eq_true (hvis_low w hwv), hne, hk⟩
                  refine ⟨v, Finset.mem_union_left _ hv_vis, ?_, w, hvwH, hq⟩
                  rw [List.map_append, List.mem_append, not_or]
                  exact ⟨fun hvf ↦ ((hmem_freshVerts v).mp hvf).2.1 hv_vis, hv_not_rest⟩
                · rcases (hmem_freshVerts w).mp hwf with ⟨hwn, -, hlt, -, -⟩
                  have hvwH : H.Adj v w :=
                    ⟨(hnbr_iff w).mp hwn, decide_eq_true hv_low, decide_eq_true hlt, hne, hk⟩
                  refine ⟨v, Finset.mem_union_left _ hv_vis, ?_, w, hvwH, hq⟩
                  rw [List.map_append, List.mem_append, not_or]
                  exact ⟨fun hvf ↦ ((hmem_freshVerts v).mp hvf).2.1 hv_vis, hv_not_rest⟩
            · rintro ⟨x, hx, hnx, y, hxy, hq⟩
              rw [List.map_append, List.mem_append, not_or] at hnx
              rw [Finset.mem_union] at hx
              rcases hx with hxv | hxf
              · by_cases hxv' : x = v
                · subst hxv'
                  right
                  rcases hxy.2.2.2 with ⟨hne, hk⟩
                  refine ⟨y, ?_, hne, hk, hq⟩
                  rw [hmem_activeNbrs]
                  by_cases hyv : y ∈ visited
                  · exact Or.inl ⟨(hnbr_iff y).mpr hxy.1, hyv⟩
                  · exact Or.inr ((hmem_freshVerts y).mpr
                      ⟨(hnbr_iff y).mpr hxy.1, hyv, of_decide_eq_true hxy.2.2.1, hne, hk⟩)
                · left
                  exact ⟨x, hxv, by simp [hxv', hnx.2], y, hxy, hq⟩
              · exact absurd (List.mem_toFinset.mp hxf) hnx.1
          have hcard_vis' : visited'.card = visited.card + fresh.length := by
            rw [Finset.card_union_of_disjoint hfresh_disj_vis,
              List.toFinset_card_of_nodup hfresh_nd, List.length_map]
          have hstack_le : ((v, d) :: rest).length ≤ visited.card := by
            rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hnd]
            exact Finset.card_le_card fun x hx ↦ by
              rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨p, hp, rfl⟩
              exact (hstack p hp).1
          have hcard_le : visited.card ≤ (compVerts H start).card := Finset.card_le_card hsub_vc
          have hfuel' : (compVerts H start).card - (visited'.card - (fresh ++ rest).length) ≤
              fuel := by
            simp only [List.length_append, List.length_cons] at hstack_le hfuel ⊢
            omega
          obtain ⟨heval', hprobes'⟩ := ih (fresh ++ rest) visited' edges'
            (Finset.mem_union_left _ hstart) hnd' hstack' hvis_low' hsub_vc' hclosed' hedges' hfuel'
          refine ⟨heval', ?_⟩
          have hscan : (scanNeighborsBounded d v).probeCount G ≤ G.deg v := by
            rw [← hd_eq]
            exact scanNeighborsBoundedAux_probeCount_le G v 0 d
          have hfilt : (filterLowDeg thresh cands).probeCount G ≤ G.deg v := by
            rw [filterLowDeg_probeCount]
            calc cands.length
                ≤ nbrs.length := length_newKeptNeighbors_le keep v visited nbrs
              _ ≤ d := scanNeighborsBoundedAux_length_le G v 0 d
              _ = G.deg v := hd_eq
          set E_old := visited \ (((v, d) :: rest).map Prod.fst).toFinset
          set E_new := visited' \ ((fresh ++ rest).map Prod.fst).toFinset
          have hE_eq : E_new = insert v E_old := by
            ext x
            simp only [E_new, E_old, visited', Finset.mem_sdiff, Finset.mem_union,
              Finset.mem_insert, List.map_append, List.map_cons, List.toFinset_append,
              List.toFinset_cons, Finset.mem_union, Finset.mem_insert, not_or]
            constructor
            · rintro ⟨hxv | hxf, hnf, hnr⟩
              · by_cases hxv' : x = v
                · exact Or.inl hxv'
                · exact Or.inr ⟨hxv, hxv', hnr⟩
              · exact absurd hxf hnf
            · rintro (hxv | ⟨hxv, hnv, hnr⟩)
              · subst hxv
                refine ⟨Or.inl hv_vis, ?_, ?_⟩
                · intro hvf
                  exact ((hmem_freshVerts x).mp (List.mem_toFinset.mp hvf)).2.1 hv_vis
                · exact fun hvr ↦ hv_not_rest (List.mem_toFinset.mp hvr)
              · refine ⟨Or.inl hxv, ?_, hnr⟩
                intro hxf
                exact ((hmem_freshVerts x).mp (List.mem_toFinset.mp hxf)).2.1 hxv
          have hv_mem_rem : v ∈ compVerts H start \ E_old := by
            rw [Finset.mem_sdiff]
            refine ⟨hsub_vc hv_vis, ?_⟩
            simp [E_old]
          have hrem_split : compVerts H start \ E_new = (compVerts H start \ E_old).erase v := by
            ext x
            rw [hE_eq]
            simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
            tauto
          have hsum_split : ∑ x ∈ compVerts H start \ E_old, G.deg x =
              G.deg v + ∑ x ∈ compVerts H start \ E_new, G.deg x := by
            rw [hrem_split]
            exact (Finset.add_sum_erase _ _ hv_mem_rem).symm
          have htotal : (scanNeighborsBounded d v).probeCount G +
              ((filterLowDeg thresh cands).probeCount G +
                (dfsThresholdLoop thresh keep fuel (fresh ++ rest) visited' edges').probeCount G) ≤
              2 * ∑ x ∈ compVerts H start \ E_old, G.deg x := by
            rw [hsum_split]
            omega
          exact htotal

/-- Combined evaluation and probe-count specification of `dfsThreshold` when
`G.deg start < thresh`. -/
private theorem dfsThreshold_spec {n : ℕ} (G : GraphInput n) (thresh : ℕ)
    (keep : EdgeQuery n → Bool) {start : Fin n} (hlow : G.deg start < thresh) :
    let H := filteredGraph G.graph keep (fun v ↦ decide (G.deg v < thresh))
    (dfsThreshold thresh keep start).eval G = (compVerts H start, compEdges H start) ∧
    (dfsThreshold thresh keep start).probeCount G ≤
      1 + 2 * ∑ x ∈ compVerts H start, G.deg x := by
  intro H
  have hspec := dfsThresholdLoop_spec G thresh keep start n [(start, G.deg start)] {start} ∅
    (Finset.mem_singleton_self start) (by simp)
    (by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨Finset.mem_singleton_self _, rfl, hlow⟩)
    (by
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      exact hlow)
    (Finset.singleton_subset_iff.mpr (self_mem_compVerts H start))
    (by
      intro x hx hnx
      simp only [Finset.mem_singleton, List.map_cons, List.map_nil, List.mem_singleton] at hx hnx
      exact absurd hx hnx)
    (by intro q; simp)
    (by
      have hcard : (compVerts H start).card ≤ n := by
        simpa using Finset.card_le_univ (compVerts H start)
      simpa using hcard)
  refine ⟨?_, ?_⟩
  · simp only [dfsThreshold, ProbeTree.eval_probe, GraphInput.answer_degree, hlow, ↓reduceIte]
    exact hspec.1
  · simp only [dfsThreshold, ProbeTree.probeCount_probe, GraphInput.answer_degree, hlow, ↓reduceIte]
    have hclean :
        ({start} : Finset (Fin n)) \ ([(start, G.deg start)].map Prod.fst).toFinset = ∅ := by
      simp
    have hle := hspec.2
    rw [hclean, Finset.sdiff_empty] at hle
    exact Nat.add_le_add_left hle 1

/-- When `G.deg start < thresh`, `dfsThreshold` returns the exact connected component
`(compVerts, compEdges)` of `start` in the non-large filtered subgraph. -/
theorem dfsThreshold_eval_eq {n : ℕ} (G : GraphInput n) (thresh : ℕ)
    (keep : EdgeQuery n → Bool) {start : Fin n} (hlow : G.deg start < thresh) :
    let H := filteredGraph G.graph keep (fun v ↦ decide (G.deg v < thresh))
    (dfsThreshold thresh keep start).eval G = (compVerts H start, compEdges H start) :=
  (dfsThreshold_spec G thresh keep hlow).1

/-- `dfsThreshold` uses at most `1 + 2 * ∑ x ∈ compVerts H start, G.deg x` probes when
`G.deg start < thresh`. -/
theorem dfsThreshold_probeCount_le {n : ℕ} (G : GraphInput n) (thresh : ℕ)
    (keep : EdgeQuery n → Bool) {start : Fin n} (hlow : G.deg start < thresh) :
    let H := filteredGraph G.graph keep (fun v ↦ decide (G.deg v < thresh))
    (dfsThreshold thresh keep start).probeCount G ≤
      1 + 2 * ∑ x ∈ compVerts H start, G.deg x :=
  (dfsThreshold_spec G thresh keep hlow).2

end Papers.arxiv_2501_02136
