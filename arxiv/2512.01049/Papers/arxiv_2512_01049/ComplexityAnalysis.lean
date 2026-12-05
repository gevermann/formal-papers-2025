module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heman Shakeri, Torben Amtoft, Behnaz
   Moradi-Jamei, Nathan Albin, Pietro Poggi-Corradini, "A Fast Algorithm for Finding Minimum
   Weight Cycles in Mining Cyclic Graph Topologies", arXiv:2512.01049 (v1),
   https://arxiv.org/abs/2512.01049. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01049.OuterLoopAndCorrectness
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Section 3: Complexity Analysis, Rooted Girth Algorithm, and Canonical Examples

This module formalizes Section 3 of H. Shakeri, T. Amtoft,
B. Moradi-Jamei, N. Albin, and P. Poggi-Corradini, *A Fast Algorithm for Finding Minimum Weight
Cycles in Mining Cyclic Graph Topologies* (`arXiv:2512.01049v1`).

## Main declarations

- **Section 3.1 (`\label{subsec:worst_case}`, Equation (17) `\label{eq:F_term}`)**:
  `activeDegreeSum`, `activeDegreeSum_eq_two_mul_sum_card_edges`,
  `activeEdgeCard_mono_of_subset`, `activeEdgeCard_le_card_edgeFinset`,
  `activeDegreeSum_le_two_mul_length_mul_card_edges`,
  `activeDegreeSum_le_two_mul_card_verts_mul_card_edges`.
- **Section 3.3 (`\label{subsec:rooted_girth}`, Comparison Point: The Rooted Girth Algorithm)**:
  `rootedGirthCycle`, `rootedGirthCycle_length`, `SimpleCycle.exists_deleteEdges_isPath`,
  `rootedGirthLengths`, `rootedGirth_eq_mwcLength`, `rootedGirthDistTop`,
  `rootedGirthDistTop_eq_mwcLength`, `nonvacuity_rootedGirth_k3`.
- **Section 3.4 (`\label{subsec:example_grid}`, Example 1: Grid Graph with a Localized Short
  Cycle)**:
  `gridGraph`, `gridLastVertex`, `gridHopDistFromLast`, `gridHopDistFromLast_eq_dist`,
  `gridHopDistFromLast_eq_sub`, `gridExpWeight`, `isPosEdgeWeight_gridExpWeight`,
  `four_le_gridGraph_simpleCycle_length`, `six_le_gridGraph_simpleCycle_length`,
  `cornerSquareCycle`, `cornerSquareCycle_length_and_isMWC`,
  `cornerSquareCycle_unique_of_isMWC`, `nonvacuity_gridGraph_five`.
- **Section 3.5 (`\label{subsec:example_spanning_tree}`, Example 2: Light Cycle on a Spanning
  Tree)**:
  `spanningTreeLightCycle`, `SimpleCycle.exists_edge_not_mem_acyclic`,
  `spanningTreeLightCycle_isMWC`, `spanningTreeLightCycle_unique_of_isMWC`,
  `nonvacuity_spanningTreeLightCycle`.
-/

@[expose] public section

namespace Papers.arxiv_2512_01049

open SimpleGraph

variable {V : Type*}

/-! ### Section 3.1: Active Degree Sum Factor $F$ (Equation (17)) -/

/-- Equation (17): the total active degree sum
$F = \sum_{i=1}^k \sum_{j \in V_i} \deg_{G_i}(j)$ across a sequence of active vertex sets
$V_1, \dots, V_k$, where $G_i = G[V_i]$ is the induced active subgraph at outer-loop
iteration $i$. -/
def activeDegreeSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (activeSeq : List (Finset V)) : ℕ :=
  (activeSeq.map fun V_i : Finset V ↦
    ∑ j ∈ (Finset.univ : Finset V_i), (G.induce (V_i : Set V)).degree j).sum

lemma activeDegreeSum_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (activeSeq : List (Finset V)) :
    activeDegreeSum G activeSeq =
      (activeSeq.map fun V_i : Finset V ↦
        ∑ j ∈ (Finset.univ : Finset V_i), (G.induce (V_i : Set V)).degree j).sum := rfl

/-- **Equation (17) Handshaking Identity (`\label{eq:F_term}`, line 455)**: on every induced active
subgraph $G_i = G[V_i]$, $\sum_{j \in V_i} \deg_{G_i}(j) = 2 |E_i|$, so the edge-relaxation factor
$F$ satisfies the exact identity $F = \sum_i 2 |E_i|$. -/
theorem activeDegreeSum_eq_two_mul_sum_card_edges (G : SimpleGraph V)
    [DecidableRel G.Adj] (activeSeq : List (Finset V)) :
    activeDegreeSum G activeSeq =
      (activeSeq.map fun V_i : Finset V ↦
        2 * (G.induce (V_i : Set V)).edgeFinset.card).sum := by
  unfold activeDegreeSum
  congr 1
  refine List.map_congr_left fun V_i _ ↦ ?_
  exact (G.induce (V_i : Set V)).sum_degrees_eq_twice_card_edges

/-- Monotonicity of active edge count under vertex discarding: when $U \subseteq W$,
the number of active edges $|E(G[U])|$ is at most $|E(G[W])|$. -/
theorem activeEdgeCard_mono_of_subset (G : SimpleGraph V)
    [DecidableRel G.Adj] {U W : Finset V} (hUW : U ⊆ W) :
    (G.induce (U : Set V)).edgeFinset.card ≤ (G.induce (W : Set V)).edgeFinset.card := by
  let f : (G.induce (U : Set V)).edgeFinset → (G.induce (W : Set V)).edgeFinset :=
    fun e ↦ ⟨e.1.map (fun x : U ↦ (⟨x.1, hUW x.2⟩ : W)), by
      rcases e with ⟨e_val, he⟩
      induction e_val using Sym2.ind with
      | _ a b =>
        simp only [mem_edgeFinset, mem_edgeSet, comap_adj,
          Function.Embedding.coe_subtype] at he ⊢
        exact he⟩
  have hf : Function.Injective f := by
    rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
    apply Subtype.ext
    have hmap : e₁.map (fun x : U ↦ (⟨x.1, hUW x.2⟩ : W)) =
        e₂.map (fun x : U ↦ (⟨x.1, hUW x.2⟩ : W)) := congrArg Subtype.val h
    refine Sym2.map.injective (fun a b hab ↦ ?_) hmap
    exact Subtype.ext (congrArg (Subtype.val : W → V) hab)
  exact Finset.card_le_card_of_injective hf

/-- For any active vertex subset $V_i \subseteq V$ on a finite graph $G$, the active edge count
$|E(G[V_i])|$ is at most the total edge count $|E(G)|$. -/
theorem activeEdgeCard_le_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (V_i : Finset V) :
    (G.induce (V_i : Set V)).edgeFinset.card ≤ G.edgeFinset.card := by
  let f : (G.induce (V_i : Set V)).edgeFinset → G.edgeFinset :=
    fun e ↦ ⟨e.1.map Subtype.val, by
      rcases e with ⟨e_val, he⟩
      induction e_val using Sym2.ind with
      | _ a b =>
        simp only [mem_edgeFinset, mem_edgeSet, comap_adj,
          Function.Embedding.coe_subtype] at he ⊢
        exact he⟩
  have hf : Function.Injective f := by
    rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
    apply Subtype.ext
    have hmap : e₁.map Subtype.val = e₂.map Subtype.val := congrArg Subtype.val h
    exact Sym2.map.injective Subtype.val_injective hmap
  exact Finset.card_le_card_of_injective hf

/-- **Worst-Case Upper Bound on $F$ (Section 3.1, line 457)**: over any sequence `activeSeq` of
outer-loop active vertex sets, $F \le \mathrm{activeSeq.length} \cdot 2 |E(G)|$. -/
theorem activeDegreeSum_le_two_mul_length_mul_card_edges [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (activeSeq : List (Finset V)) :
    activeDegreeSum G activeSeq ≤ activeSeq.length * (2 * G.edgeFinset.card) := by
  rw [activeDegreeSum_eq_two_mul_sum_card_edges]
  induction activeSeq with
  | nil => simp
  | cons V_i rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hle := Nat.mul_le_mul_left 2 (activeEdgeCard_le_card_edgeFinset G V_i)
    linarith

/-- **Naive Worst-Case Upper Bound on $F$ (Section 3.1, line 457)**: whenever the outer loop
runs at most $|V|$ iterations (`activeSeq.length ≤ Fintype.card V`),
$F \le |V| \cdot (2 |E(G)|)$. -/
theorem activeDegreeSum_le_two_mul_card_verts_mul_card_edges [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (activeSeq : List (Finset V))
    (hlen : activeSeq.length ≤ Fintype.card V) :
    activeDegreeSum G activeSeq ≤ Fintype.card V * (2 * G.edgeFinset.card) :=
  (activeDegreeSum_le_two_mul_length_mul_card_edges G activeSeq).trans
    (Nat.mul_le_mul_right _ hlen)

/-! ### Section 3.3: Comparison Point — The Rooted Girth Algorithm -/

private lemma walk_map_transfer_ofLE {G H : SimpleGraph V} (hle : H ≤ G)
    {u v : V} (p : G.Walk u v) (hp : ∀ e ∈ p.edges, e ∈ H.edgeSet) :
    (p.transfer H hp).map (Hom.ofLE hle) = p := by
  apply Walk.ext_support
  rw [Walk.support_map, Walk.support_transfer]
  exact List.map_id p.support

/-- Given an edge `hadj : G.Adj u v` and a simple path `p : (G.deleteEdges {s(u, v)}).Walk v u` in
the edge-deleted graph $G \setminus \{e\}$, prepending the edge $(u, v)$ to the lift of $p$ in $G$
forms a simple cycle in $G$ (Rooted Girth Algorithm, Section 1 line 90 & Section 3.3 line 504). -/
def rootedGirthCycle {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    (p : (G.deleteEdges {s(u, v)}).Walk v u) (hp : p.IsPath) : SimpleCycle G :=
  SimpleGraph.SimpleCycle.ofWalk
    (Walk.cons hadj (p.map (Hom.ofLE (deleteEdges_le {s(u, v)}))))
    (by
      let pG : G.Walk v u := p.map (Hom.ofLE (deleteEdges_le {s(u, v)}))
      have hpG : pG.IsPath := by
        rw [Walk.isPath_def]
        simpa [pG] using hp.support_nodup
      have hnot : s(u, v) ∉ pG.edges := by
        have hp_edges : pG.edges = p.edges := by simp [pG]
        rw [hp_edges]
        intro hmem
        have hedge := p.edges_subset_edgeSet hmem
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hedge
        exact hedge.2 rfl
      exact Path.cons_isCycle ⟨pG, hpG⟩ hadj hnot)

/-- The length of `rootedGirthCycle hadj p hp` equals $w(u, v)$ plus the weight of $p$. -/
theorem rootedGirthCycle_length {G : SimpleGraph V} (w : V → V → ℝ)
    (hw_symm : ∀ a b, w a b = w b a) {u v : V}
    (hadj : G.Adj u v) (p : (G.deleteEdges {s(u, v)}).Walk v u) (hp : p.IsPath) :
    cycleLength w (rootedGirthCycle hadj p hp) =
      w u v + (p.map (Hom.ofLE (deleteEdges_le {s(u, v)}))).weight w := by
  rw [rootedGirthCycle, cycleLength_ofWalk hw_symm, Walk.weight_cons]

/-- Conversely, every simple cycle $C \in \mathscr{C}$ decomposes at its first edge into an edge
`hadj : G.Adj u v` and a simple path $p$ from $v$ to $u$ in $G \setminus \{s(u, v)\}$ such that
$\ell(C) = w(u, v) + \ell(p)$. -/
theorem SimpleCycle.exists_deleteEdges_isPath {G : SimpleGraph V} (w : V → V → ℝ)
    (hw_symm : ∀ a b, w a b = w b a) (C : SimpleCycle G) :
    ∃ (u v : V), G.Adj u v ∧ ∃ (p : (G.deleteEdges {s(u, v)}).Walk v u),
      p.IsPath ∧
      cycleLength w C = w u v + (p.map (Hom.ofLE (deleteEdges_le {s(u, v)}))).weight w := by
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  rw [cycleLength_ofWalk hw_symm]
  cases c with
  | nil => exact absurd Walk.Nil.nil hc.not_nil
  | @cons u v _ hadj q =>
    have hq_path : q.IsPath := (Walk.cons_isCycle_iff q hadj).mp hc |>.1
    have hnot_mem : s(u, v) ∉ q.edges := (Walk.cons_isCycle_iff q hadj).mp hc |>.2
    have hq_edges : ∀ e ∈ q.edges, e ∈ (G.deleteEdges {s(u, v)}).edgeSet := by
      intro e he
      rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨q.edges_subset_edgeSet he, fun h ↦ hnot_mem (h ▸ he)⟩
    let p : (G.deleteEdges {s(u, v)}).Walk v u := q.transfer (G.deleteEdges {s(u, v)}) hq_edges
    have hp_map : p.map (Hom.ofLE (deleteEdges_le {s(u, v)})) = q :=
      walk_map_transfer_ofLE (deleteEdges_le {s(u, v)}) q hq_edges
    have hp_path : p.IsPath := by
      rw [Walk.isPath_def, Walk.support_transfer]
      exact hq_path.support_nodup
    refine ⟨u, v, hadj, p, hp_path, ?_⟩
    rw [Walk.weight_cons, hp_map]

/-- Set of all edge-rooted cycle candidate lengths $d_{G \setminus e}(\pi) + w(e)$ considered by the
Rooted Girth Algorithm (Section 1 line 90 & Section 3.3 lines 504–506). -/
def rootedGirthLengths (G : SimpleGraph V) (w : V → V → ℝ) : Set ℝ :=
  {r : ℝ | ∃ (u v : V), G.Adj u v ∧ ∃ (p : (G.deleteEdges {s(u, v)}).Walk v u),
    p.IsPath ∧ r = w u v + (p.map (Hom.ofLE (deleteEdges_le {s(u, v)}))).weight w}

/-- **Rooted Girth Algorithm Equivalence (Section 1 line 90 & Section 3.3 lines 504–506)**:
the set of edge-rooted path-plus-edge lengths $\{w(e) + \ell_{G \setminus e}(\pi)\}$ coincides with
the set of all simple cycle lengths $\{\ell(c) \mid c \in \mathscr{C}\}$, and its infimum equals
the Minimum Weight Cycle length $\mathrm{mwcLength}(G, w)$. -/
theorem rootedGirth_eq_mwcLength (G : SimpleGraph V) (w : V → V → ℝ)
    (hw_symm : ∀ a b, w a b = w b a) :
    rootedGirthLengths G w = Set.range (cycleLength w : SimpleCycle G → ℝ) ∧
    sInf (rootedGirthLengths G w) = mwcLength G w := by
  have hset : rootedGirthLengths G w =
      Set.range (cycleLength w : SimpleCycle G → ℝ) := by
    ext r
    dsimp only [rootedGirthLengths]
    simp only [Set.mem_range]
    constructor
    · rintro ⟨u, v, hadj, p, hp, rfl⟩
      exact ⟨rootedGirthCycle hadj p hp, rootedGirthCycle_length w hw_symm hadj p hp⟩
    · rintro ⟨C, rfl⟩
      exact SimpleCycle.exists_deleteEdges_isPath w hw_symm C
  exact ⟨hset, by rw [hset, mwcLength_def]⟩

private lemma walk_map_ofLE_weight {G H : SimpleGraph V} (hle : H ≤ G)
    (w : V → V → ℝ) {u v : V} (p : H.Walk u v) :
    (p.map (Hom.ofLE hle)).weight w = p.weight w := by
  induction p with
  | nil => simp
  | @cons a b c _ q ih =>
    rw [Walk.map_cons, Walk.weight_cons, Walk.weight_cons, ih]
    rfl

/-- Edge-rooted cycle candidate length in `WithTop ℝ` for an edge `(u, v)`:
the shortest-path distance between `u` and `v` in `G.deleteEdges {s(u, v)}` plus `w u v`
(equals `⊤` when `u` and `v` are disconnected in `G.deleteEdges {s(u, v)}`). -/
noncomputable def rootedGirthDistTop (G : SimpleGraph V) (w : V → V → ℝ) (u v : V) : WithTop ℝ :=
  distTop (G.deleteEdges {s(u, v)}) w u v + ↑(w u v)

/-- Definitional unfolding of `rootedGirthDistTop`. -/
lemma rootedGirthDistTop_def (G : SimpleGraph V) (w : V → V → ℝ) (u v : V) :
    rootedGirthDistTop G w u v = distTop (G.deleteEdges {s(u, v)}) w u v + ↑(w u v) := rfl

/-- **Rooted Girth Shortest-Path Infimum Identity**: on a finite graph `G` containing at least one
simple cycle with nonnegative symmetric edge weights `w`, the infimum of all finite edge-rooted
values `d_{G \setminus \{e\}}(u, v) + w(u, v)` over edges `G.Adj u v` equals `mwcLength G w`. -/
theorem rootedGirthDistTop_eq_mwcLength [Finite V] {G : SimpleGraph V}
    (hne : Nonempty (SimpleCycle G)) (w : V → V → ℝ)
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w a b) (hw_symm : ∀ a b, w a b = w b a) :
    sInf {r : ℝ | ∃ (u v : V), G.Adj u v ∧ rootedGirthDistTop G w u v = ↑r} =
      mwcLength G w := by
  classical
  let S : Set ℝ := {r : ℝ | ∃ (u v : V), G.Adj u v ∧ rootedGirthDistTop G w u v = ↑r}
  have hw_del : ∀ {u v : V} ⦃a b : V⦄, (G.deleteEdges {s(u, v)}).Adj a b → 0 ≤ w a b :=
    fun h ↦ hw (deleteEdges_le _ h)
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨u, v, hadj, hr⟩
    have hne : distTop (G.deleteEdges {s(u, v)}) w u v ≠ ⊤ := by
      intro htop
      rw [rootedGirthDistTop, htop, WithTop.top_add] at hr
      exact WithTop.top_ne_coe hr
    have hreach := (distTop_ne_top_iff w).mp hne
    rw [rootedGirthDistTop, distTop_of_reachable w hreach, ← WithTop.coe_add,
      WithTop.coe_inj] at hr
    rw [← hr]
    exact add_nonneg ((G.deleteEdges {s(u, v)}).weightedDist_nonneg hw_del u v) (hw hadj)
  obtain ⟨c_star, hc_star⟩ := exists_isMWC (G := G) hne w
  obtain ⟨u₀, v₀, hadj₀, p₀, hp₀, hlen₀⟩ :=
    SimpleCycle.exists_deleteEdges_isPath w hw_symm c_star
  have hreach₀ : (G.deleteEdges {s(u₀, v₀)}).Reachable u₀ v₀ := ⟨p₀.reverse⟩
  let r₀ : ℝ := (G.deleteEdges {s(u₀, v₀)}).weightedDist w u₀ v₀ + w u₀ v₀
  have hr₀_mem : r₀ ∈ S := by
    refine ⟨u₀, v₀, hadj₀, ?_⟩
    rw [rootedGirthDistTop, distTop_of_reachable w hreach₀, ← WithTop.coe_add]
  have hr₀_le : r₀ ≤ mwcLength G w := by
    have hdist_le : (G.deleteEdges {s(u₀, v₀)}).weightedDist w u₀ v₀ ≤ p₀.weight w := by
      rw [(G.deleteEdges {s(u₀, v₀)}).weightedDist_symm hw_symm u₀ v₀]
      exact (G.deleteEdges {s(u₀, v₀)}).weightedDist_le_weight hw_del p₀
    have hwt : (p₀.map (Hom.ofLE (deleteEdges_le {s(u₀, v₀)}))).weight w = p₀.weight w :=
      walk_map_ofLE_weight (deleteEdges_le {s(u₀, v₀)}) w p₀
    rw [← hc_star.length_eq_mwcLength hw, hlen₀, hwt]
    dsimp only [r₀]
    linarith
  refine le_antisymm ((csInf_le hS_bdd hr₀_mem).trans hr₀_le) ?_
  refine le_csInf ⟨r₀, hr₀_mem⟩ ?_
  rintro r ⟨u, v, hadj, hr⟩
  have hne : distTop (G.deleteEdges {s(u, v)}) w u v ≠ ⊤ := by
    intro htop
    rw [rootedGirthDistTop, htop, WithTop.top_add] at hr
    exact WithTop.top_ne_coe hr
  have hreach : (G.deleteEdges {s(u, v)}).Reachable u v := (distTop_ne_top_iff w).mp hne
  rw [rootedGirthDistTop, distTop_of_reachable w hreach, ← WithTop.coe_add,
    WithTop.coe_inj] at hr
  rw [← hr, (G.deleteEdges {s(u, v)}).weightedDist_symm hw_symm u v,
    weightedDist_eq_sInf_isPath hw_del v u]
  obtain ⟨q₀⟩ := hreach.symm
  have hP_ne : {t : ℝ | ∃ p : (G.deleteEdges {s(u, v)}).Walk v u,
      p.IsPath ∧ p.weight w = t}.Nonempty :=
    ⟨q₀.bypass.weight w, q₀.bypass, q₀.bypass_isPath, rfl⟩
  have hR_bdd : BddBelow (rootedGirthLengths G w) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, b, hab, p, _, rfl⟩
    exact add_nonneg (hw hab)
      ((p.map (Hom.ofLE (deleteEdges_le {s(a, b)}))).weight_nonneg hw)
  have hle_sub : mwcLength G w - w u v ≤
      sInf {t : ℝ | ∃ p : (G.deleteEdges {s(u, v)}).Walk v u, p.IsPath ∧ p.weight w = t} := by
    refine le_csInf hP_ne ?_
    rintro t ⟨p, hp, rfl⟩
    have hmem : w u v + p.weight w ∈ rootedGirthLengths G w :=
      ⟨u, v, hadj, p, hp, by rw [walk_map_ofLE_weight]⟩
    have hmwc_le : mwcLength G w ≤ w u v + p.weight w := by
      rw [← (rootedGirth_eq_mwcLength G w hw_symm).2]
      exact csInf_le hR_bdd hmem
    linarith
  linarith

/-- Concrete non-vacuity witness for the Rooted Girth equivalence on the unit-weighted triangle
$K_3$ (`(⊤ : SimpleGraph (Fin 3))` with edge weights `fun _ _ ↦ (1 : ℝ)`):
`mwcLength (⊤ : SimpleGraph (Fin 3)) (fun _ _ ↦ 1) = 3` and
`sInf (rootedGirthLengths (⊤ : SimpleGraph (Fin 3)) (fun _ _ ↦ 1)) = 3`. -/
theorem nonvacuity_rootedGirth_k3 :
    mwcLength (⊤ : SimpleGraph (Fin 3)) (fun _ _ ↦ 1) = 3 ∧
    sInf (rootedGirthLengths (⊤ : SimpleGraph (Fin 3)) (fun _ _ ↦ 1)) = 3 := by
  let G : SimpleGraph (Fin 3) := ⊤
  let w : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
  have hw_weight : ∀ {a b : Fin 3} (p : G.Walk a b), p.weight w = (p.length : ℝ) := by
    intro a b p
    induction p with
    | nil => simp
    | cons _ _ ih =>
      rw [Walk.weight_cons, Walk.length_cons, ih]
      simp [w]
      ring
  have h01 : G.Adj 0 1 := by decide
  have h12 : G.Adj 1 2 := by decide
  have h20 : G.Adj 2 0 := by decide
  let c₀ : G.Walk 0 0 := Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))
  have hc₀ : c₀.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    simp [Walk.isPath_def]
  let C₀ : SimpleCycle G := SimpleCycle.ofWalk c₀ hc₀
  have hlen₀ : cycleLength w C₀ = 3 := by
    rw [cycleLength_ofWalk (fun _ _ ↦ rfl), hw_weight]
    simp [c₀]
  have hmwc : IsMWC G w C₀ := by
    rw [isMWC_iff]
    intro C
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    rw [hlen₀, cycleLength_ofWalk (fun _ _ ↦ rfl), hw_weight]
    exact_mod_cast hc.three_le_length
  have hmwc_eq : mwcLength G w = 3 :=
    (hmwc.length_eq_mwcLength fun _ _ _ ↦ zero_le_one).symm.trans hlen₀
  exact ⟨hmwc_eq, (rootedGirth_eq_mwcLength G w fun _ _ ↦ rfl).2.trans hmwc_eq⟩

/-! ### Section 3.4: Example 1 — Grid Graph with a Localized Short Cycle -/

/-- The $d \times d$ 2D grid graph on `Fin d × Fin d` (Section 3.4),
defined via `Combinatorics.Grid.rectGridGraph d d`. -/
abbrev gridGraph (d : ℕ) : SimpleGraph (Fin d × Fin d) :=
  Combinatorics.Grid.rectGridGraph d d

/-- The highest-labeled corner vertex $v_{\mathrm{last}} = (d - 1, d - 1)$ of the $d \times d$ grid
graph ($d \ge 1$). -/
def gridLastVertex (d : ℕ) (hd : 1 ≤ d) : Fin d × Fin d :=
  (⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩, ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩)

/-- Hop distance of a grid vertex $u$ from $v_{\mathrm{last}} = (d - 1, d - 1)$, expressed via
`Combinatorics.Grid.rectGridDist`. -/
def gridHopDistFromLast (d : ℕ) (u : Fin d × Fin d) : ℕ :=
  if hd : 1 ≤ d then Combinatorics.Grid.rectGridDist u (gridLastVertex d hd) else 0

/-- `gridHopDistFromLast d u` equals the shortest-path graph distance in `gridGraph d` from `u` to
`gridLastVertex d hd`. -/
theorem gridHopDistFromLast_eq_dist {d : ℕ} (hd : 1 ≤ d) (u : Fin d × Fin d) :
    gridHopDistFromLast d u = (gridGraph d).dist u (gridLastVertex d hd) := by
  simp [gridHopDistFromLast, hd, gridGraph, Combinatorics.Grid.rectGridGraph_dist]

/-- Coordinate subtraction formula for `gridHopDistFromLast d u` when `1 ≤ d`. -/
theorem gridHopDistFromLast_eq_sub {d : ℕ} (hd : 1 ≤ d) (u : Fin d × Fin d) :
    gridHopDistFromLast d u = (d - 1 - u.1.val) + (d - 1 - u.2.val) := by
  rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  simp only [gridHopDistFromLast, hd, ↓reduceDIte, Combinatorics.Grid.rectGridDist_def,
    gridLastVertex]
  omega

/-- Exponential edge weight function $w(u, v) = 2^{\min(h(u), h(v))}$ on the $d \times d$ grid
graph (Section 3.4: edges incident to $v_{\mathrm{last}}$ have weight $2^0 = 1$, and edges incident
to vertices at hop distance $h$ from $v_{\mathrm{last}}$ have weight $2^h$). -/
def gridExpWeight (d : ℕ) (u v : Fin d × Fin d) : ℝ :=
  (2 : ℝ) ^ min (gridHopDistFromLast d u) (gridHopDistFromLast d v)

/-- `gridExpWeight d` is a positive symmetric edge weight on `gridGraph d`. -/
theorem isPosEdgeWeight_gridExpWeight (d : ℕ) :
    (gridGraph d).IsPosEdgeWeight (gridExpWeight d) := by
  refine ⟨fun u v _ ↦ by unfold gridExpWeight; positivity, fun u v ↦ ?_⟩
  simp [gridExpWeight, min_comm]

/-- A grid vertex $u$ has hop distance $0$ from $v_{\mathrm{last}}$ if and only if
$u = v_{\mathrm{last}}$. -/
theorem gridHopDistFromLast_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) (u : Fin d × Fin d) :
    gridHopDistFromLast d u = 0 ↔ u = gridLastVertex d hd := by
  simp [gridHopDistFromLast, hd]

/-- Because `gridGraph d` is bipartite, every simple cycle $C$ in `gridGraph d` has even length and
therefore satisfies $4 \le C.\mathrm{length}$. -/
theorem four_le_gridGraph_simpleCycle_length {d : ℕ} (C : SimpleCycle (gridGraph d)) :
    4 ≤ C.length := by
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk]
  have h3 : 3 ≤ c.length := hc.three_le_length
  obtain ⟨k, hk⟩ := Combinatorics.Grid.even_length_of_closed_walk c
  omega

/-- Pointwise edge-weight lower bound on `gridGraph d`: every edge $(u, v)$ has weight at least $2$,
unless one of its endpoints is $v_{\mathrm{last}}$ (in which case its weight is $1 = 2 - 1$). -/
private lemma gridExpWeight_ge_two_sub_indicator {d : ℕ} (hd : 1 ≤ d)
    {u v : Fin d × Fin d} (hadj : (gridGraph d).Adj u v) :
    (2 : ℝ) - (if u = gridLastVertex d hd then 1 else 0) -
      (if v = gridLastVertex d hd then 1 else 0) ≤ gridExpWeight d u v := by
  classical
  have hne : u ≠ v := hadj.ne
  have h0_last : gridHopDistFromLast d (gridLastVertex d hd) = 0 :=
    (gridHopDistFromLast_eq_zero_iff hd _).mpr rfl
  by_cases hu : u = gridLastVertex d hd
  · have hv : v ≠ gridLastVertex d hd := fun h ↦ hne (hu.trans h.symm)
    simp only [hu, hv, ↓reduceIte]
    rw [gridExpWeight, h0_last, Nat.zero_min, pow_zero]
    norm_num
  · by_cases hv : v = gridLastVertex d hd
    · simp only [hu, hv, ↓reduceIte]
      rw [gridExpWeight, h0_last, Nat.min_zero, pow_zero]
      norm_num
    · simp only [hu, hv, ↓reduceIte]
      have hu_pos : 1 ≤ gridHopDistFromLast d u := by
        have h0 := (gridHopDistFromLast_eq_zero_iff hd u).not.mpr hu
        omega
      have hv_pos : 1 ≤ gridHopDistFromLast d v := by
        have h0 := (gridHopDistFromLast_eq_zero_iff hd v).not.mpr hv
        omega
      have hmin : 1 ≤ min (gridHopDistFromLast d u) (gridHopDistFromLast d v) :=
        le_min hu_pos hv_pos
      unfold gridExpWeight
      have hpow : (2 : ℝ) ^ 1 ≤
          (2 : ℝ) ^ min (gridHopDistFromLast d u) (gridHopDistFromLast d v) :=
        pow_le_pow_right₀ (by norm_num) hmin
      linarith

private lemma gridExpWeight_walk_lower_bound {d : ℕ} (hd : 1 ≤ d)
    {u v : Fin d × Fin d} (p : (gridGraph d).Walk u v) :
    2 * (p.length : ℝ) - (if u = gridLastVertex d hd then 1 else 0) +
      (if v = gridLastVertex d hd then 1 else 0) -
      2 * ((p.support.tail.count (gridLastVertex d hd) : ℕ) : ℝ) ≤
      p.weight (gridExpWeight d) := by
  classical
  induction p with
  | nil =>
    simp
  | @cons a b c hadj q ih =>
    have hstep := gridExpWeight_ge_two_sub_indicator hd hadj
    have htail : (Walk.cons hadj q).support.tail = b :: q.support.tail := by
      cases q <;> rfl
    rw [Walk.length_cons, Walk.weight_cons, htail, List.count_cons]
    simp only [beq_iff_eq]
    push_cast
    split_ifs at hstep ih ⊢ <;> linarith

private lemma list_nodup_count_le_one {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (x : α) : l.count x ≤ 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.count_cons]
    simp only [beq_iff_eq]
    split_ifs with h
    · subst h
      rw [List.count_eq_zero.mpr hl.1]
    · exact ih hl.2

/-- **Lower Bound of $6$ on All Simple Cycles in `gridGraph d` (Section 3.4)**:
every simple cycle $C$ in the exponentially weighted $d \times d$ grid graph (`gridGraph d`,
`gridExpWeight d`) has weight at least $6$. -/
theorem six_le_gridGraph_simpleCycle_length {d : ℕ} (hd : 1 ≤ d)
    (C : SimpleCycle (gridGraph d)) :
    6 ≤ cycleLength (gridExpWeight d) C := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  rw [cycleLength_ofWalk (isPosEdgeWeight_gridExpWeight d).symm]
  have hwalk := gridExpWeight_walk_lower_bound hd c
  have h4 : (4 : ℝ) ≤ (c.length : ℝ) := by
    have h4' := four_le_gridGraph_simpleCycle_length (SimpleCycle.ofWalk c hc)
    rw [SimpleCycle.length_ofWalk] at h4'
    exact_mod_cast h4'
  have hcnt_nat : c.support.tail.count (gridLastVertex d hd) ≤ 1 :=
    list_nodup_count_le_one hc.support_nodup (gridLastVertex d hd)
  have hcnt : ((c.support.tail.count (gridLastVertex d hd) : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast hcnt_nat
  linarith

/-- The localized $2 \times 2$ square cycle incident to $v_{\mathrm{last}} = (d - 1, d - 1)$ in
`gridGraph d` ($d \ge 2$) visiting
$(d-1, d-1) \to (d-2, d-1) \to (d-2, d-2) \to (d-1, d-2) \to (d-1, d-1)$
(Section 3.4). -/
def cornerSquareCycle (d : ℕ) (hd : 2 ≤ d) : SimpleCycle (gridGraph d) :=
  let a : Fin d := ⟨d - 1, by omega⟩
  let b : Fin d := ⟨d - 2, by omega⟩
  let v₀ : Fin d × Fin d := (a, a)
  let v₁ : Fin d × Fin d := (b, a)
  let v₂ : Fin d × Fin d := (b, b)
  let v₃ : Fin d × Fin d := (a, b)
  have h₀₁ : (gridGraph d).Adj v₀ v₁ := by
    rw [Combinatorics.Grid.rectGridGraph_adj_iff]
    exact Or.inr ⟨rfl, Or.inr (by dsimp [v₀, v₁, a, b]; omega)⟩
  have h₁₂ : (gridGraph d).Adj v₁ v₂ := by
    rw [Combinatorics.Grid.rectGridGraph_adj_iff]
    exact Or.inl ⟨rfl, Or.inr (by dsimp [v₁, v₂, a, b]; omega)⟩
  have h₂₃ : (gridGraph d).Adj v₂ v₃ := by
    rw [Combinatorics.Grid.rectGridGraph_adj_iff]
    exact Or.inr ⟨rfl, Or.inl (by dsimp [v₂, v₃, a, b]; omega)⟩
  have h₃₀ : (gridGraph d).Adj v₃ v₀ := by
    rw [Combinatorics.Grid.rectGridGraph_adj_iff]
    exact Or.inl ⟨rfl, Or.inl (by dsimp [v₃, v₀, a, b]; omega)⟩
  SimpleGraph.SimpleCycle.ofWalk
    (Walk.cons h₀₁ (Walk.cons h₁₂ (Walk.cons h₂₃ (Walk.cons h₃₀ Walk.nil))))
    (by
      have hab : a ≠ b := by
        intro h
        have hval := congrArg Fin.val h
        dsimp [a, b] at hval
        omega
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · simp [Walk.isPath_def, v₀, v₁, v₂, v₃, hab, hab.symm]
      · simp [v₀, v₁, v₂, v₃, hab, hab.symm])

/-- **Example 1**: the $2 \times 2$ square cycle
`cornerSquareCycle d hd` incident to $v_{\mathrm{last}}$ has weight $1 + 2 + 2 + 1 = 6$, is a
Minimum Weight Cycle of `(gridGraph d, gridExpWeight d)`, and the MWC length of `gridGraph d` is
$6$. -/
theorem cornerSquareCycle_length_and_isMWC (d : ℕ) (hd : 2 ≤ d) :
    cycleLength (gridExpWeight d) (cornerSquareCycle d hd) = 6 ∧
    IsMWC (gridGraph d) (gridExpWeight d) (cornerSquareCycle d hd) ∧
    mwcLength (gridGraph d) (gridExpWeight d) = 6 := by
  have hd1 : 1 ≤ d := by omega
  have hlen : cycleLength (gridExpWeight d) (cornerSquareCycle d hd) = 6 := by
    have hsub1 : d - 1 - (d - 1) = 0 := Nat.sub_self (d - 1)
    have hsub2 : d - 1 - (d - 2) = 1 := by omega
    rw [cornerSquareCycle, cycleLength_ofWalk (isPosEdgeWeight_gridExpWeight d).symm]
    simp only [Walk.weight_cons, Walk.weight_nil, add_zero, gridExpWeight,
      gridHopDistFromLast_eq_sub hd1, hsub1, hsub2]
    norm_num
  have hmwc : IsMWC (gridGraph d) (gridExpWeight d) (cornerSquareCycle d hd) := by
    rw [isMWC_iff]
    intro C
    rw [hlen]
    exact six_le_gridGraph_simpleCycle_length hd1 C
  have hw_nn : ∀ ⦃u v : Fin d × Fin d⦄, (gridGraph d).Adj u v → 0 ≤ gridExpWeight d u v :=
    fun _ _ h ↦ (isPosEdgeWeight_gridExpWeight d).nonneg h
  exact ⟨hlen, hmwc, (hmwc.length_eq_mwcLength hw_nn).symm.trans hlen⟩

private lemma simpleCycle_vertices_eq_of_edges_eq {G : SimpleGraph V}
    {C₁ C₂ : SimpleCycle G} (he : C₁.edges = C₂.edges) :
    cycleVertices C₁ = cycleVertices C₂ := by
  ext x
  simp only [mem_cycleVertices_iff, he]

/-- Uniqueness of the Minimum Weight Cycle in the exponentially weighted $d \times d$ grid graph
(`gridGraph d`, `gridExpWeight d`) for $d \ge 2$: every MWC equals `cornerSquareCycle d hd` and
therefore has the exact same vertex set and edge set. -/
theorem cornerSquareCycle_unique_of_isMWC (d : ℕ) (hd : 2 ≤ d)
    {C : SimpleCycle (gridGraph d)}
    (hC : IsMWC (gridGraph d) (gridExpWeight d) C) :
    C = cornerSquareCycle d hd ∧
    cycleVertices C = cycleVertices (cornerSquareCycle d hd) ∧
    C.edges = (cornerSquareCycle d hd).edges := by
  rw [isMWC_iff] at hC
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have hd1 : 1 ≤ d := by omega
  let a : Fin d := ⟨d - 1, by omega⟩; let b : Fin d := ⟨d - 2, by omega⟩
  let v₀ : Fin d × Fin d := (a, a); let v₁ : Fin d × Fin d := (b, a)
  let v₂ : Fin d × Fin d := (b, b); let v₃ : Fin d × Fin d := (a, b)
  have hlen_le : c.weight (gridExpWeight d) ≤ 6 := by
    rw [← cycleLength_ofWalk (isPosEdgeWeight_gridExpWeight d).symm c hc]
    exact (hC (cornerSquareCycle d hd)).trans_eq (cornerSquareCycle_length_and_isMWC d hd).1
  have hwalk := gridExpWeight_walk_lower_bound hd1 c
  have h4_nat : 4 ≤ c.length := by
    have h4' := four_le_gridGraph_simpleCycle_length (SimpleCycle.ofWalk c hc)
    rwa [SimpleCycle.length_ofWalk] at h4'
  have hcnt_nat : c.support.tail.count (gridLastVertex d hd1) ≤ 1 :=
    list_nodup_count_le_one hc.support_nodup (gridLastVertex d hd1)
  have hlen4 : c.length = 4 := by
    have hcnt : ((c.support.tail.count (gridLastVertex d hd1) : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast hcnt_nat
    have hle_nat : c.length ≤ 4 := by exact_mod_cast (by linarith : (c.length : ℝ) ≤ 4)
    omega
  have hv₀_mem : v₀ ∈ c.support := by
    have hcnt_pos : (0 : ℝ) < ((c.support.tail.count (gridLastVertex d hd1) : ℕ) : ℝ) := by
      rw [hlen4] at hwalk; norm_num at hwalk; linarith
    exact List.mem_of_mem_tail (List.count_pos_iff.mp (by exact_mod_cast hcnt_pos))
  have hr_cyc : (c.rotate v₀ hv₀_mem).IsCycle := hc.rotate hv₀_mem
  have hr_len : (c.rotate v₀ hv₀_mem).length = 4 :=
    (c.length_rotate v₀ hv₀_mem).trans hlen4
  have hr_edges : c.edges.toFinset = (c.rotate v₀ hv₀_mem).edges.toFinset := by
    ext e; simpa only [List.mem_toFinset] using (c.rotate_edges v₀ hv₀_mem).mem_iff.symm
  have hnbr_v₀ : ∀ w, (gridGraph d).Adj v₀ w → w = v₁ ∨ w = v₃ := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hadj
    rw [Combinatorics.Grid.rectGridGraph_adj_iff] at hadj
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
    · exfalso; dsimp [v₀, a] at h2; omega
    · right
      refine Prod.ext h1.symm (Fin.ext ?_)
      dsimp [v₀, v₃, a, b] at h2 ⊢; omega
    · exfalso; dsimp [v₀, a] at h1; omega
    · left
      refine Prod.ext (Fin.ext ?_) h2.symm
      dsimp [v₀, v₁, a, b] at h1 ⊢; omega
  have hcommon : ∀ w, (gridGraph d).Adj v₁ w → (gridGraph d).Adj v₃ w → w ≠ v₀ → w = v₂ := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ h1 h3 hne
    rw [Combinatorics.Grid.rectGridGraph_adj_iff] at h1 h3
    have hne' : ¬ (i = d - 1 ∧ j = d - 1) := by rintro ⟨rfl, rfl⟩; exact hne rfl
    have hij : i = d - 2 ∧ j = d - 2 := by
      rcases h1 with ⟨h1a, h1b | h1b⟩ | ⟨h1b, h1a | h1a⟩ <;>
        rcases h3 with ⟨h3a, h3b | h3b⟩ | ⟨h3b, h3a | h3a⟩ <;>
        simp only [Fin.ext_iff, v₁, v₃, a, b] at h1a h1b h3a h3b <;> omega
    exact Prod.ext (Fin.ext hij.1) (Fin.ext hij.2)
  have hedges : (SimpleCycle.ofWalk c hc).edges = (cornerSquareCycle d hd).edges := by
    rw [SimpleCycle.edges_ofWalk_eq_toFinset c hc, hr_edges, cornerSquareCycle,
      SimpleCycle.edges_ofWalk_eq_toFinset]
    generalize hr_eq : c.rotate v₀ hv₀_mem = r at hr_cyc hr_len ⊢
    rcases r with _ | ⟨h01, _ | ⟨h12, _ | ⟨h23, _ | ⟨h30, _ | _⟩⟩⟩⟩
    · simp at hr_len
    · simp at hr_len
    · simp at hr_len
    · simp at hr_len
    · have hnd := hr_cyc.support_nodup
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      rcases hnbr_v₀ _ h01 with rfl | rfl <;> rcases hnbr_v₀ _ h30.symm with rfl | rfl
      · exact absurd rfl hnd.1.2.1
      · obtain rfl : _ = v₂ := hcommon _ h12 h23.symm hnd.2.1.2
        rfl
      · obtain rfl : _ = v₂ := hcommon _ h23.symm h12 hnd.2.1.2
        ext e
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_toFinset,
          List.mem_cons, List.not_mem_nil, or_false]
        constructor <;> rintro (rfl | rfl | rfl | rfl) <;>
          simp [v₀, v₁, v₂, v₃, a, b, Sym2.eq_swap]
      · exact absurd rfl hnd.1.2.1
    · simp at hr_len
  exact ⟨SimpleGraph.SimpleCycle.ext hedges, simpleCycle_vertices_eq_of_edges_eq hedges, hedges⟩

/-- Concrete non-vacuity witness for Example 1 on the $5 \times 5$ exponentially weighted grid
graph: `gridGraph 5` is connected, `gridExpWeight 5` is a positive symmetric edge weight,
`cornerSquareCycle 5` has length $6$ and is a Minimum Weight Cycle, and
`mwcLength (gridGraph 5) (gridExpWeight 5) = 6`. -/
theorem nonvacuity_gridGraph_five :
    (gridGraph 5).Connected ∧
    (gridGraph 5).IsPosEdgeWeight (gridExpWeight 5) ∧
    cycleLength (gridExpWeight 5) (cornerSquareCycle 5 (by decide)) = 6 ∧
    IsMWC (gridGraph 5) (gridExpWeight 5) (cornerSquareCycle 5 (by decide)) ∧
    mwcLength (gridGraph 5) (gridExpWeight 5) = 6 := by
  obtain ⟨hlen, hmwc, hmwc_len⟩ := cornerSquareCycle_length_and_isMWC 5 (by decide)
  exact ⟨Combinatorics.Grid.connected_rectGridGraph, isPosEdgeWeight_gridExpWeight 5,
    hlen, hmwc, hmwc_len⟩

/-! ### Section 3.5: Example 2 — Light Cycle on a Spanning Tree -/

/-- Fundamental simple cycle formed by adding a non-tree edge `hadjG : G.Adj u v` (`¬ T.Adj u v`) to
the unique simple path between $u$ and $v$ in a spanning tree $T \le G$
(Section 3.5), constructed via
`SimpleGraph.coTree`, `SimpleGraph.fundamentalCycle`, and `SimpleGraph.fundamentalCycle_isCycle`. -/
noncomputable def spanningTreeLightCycle {G T : SimpleGraph V} (hT : T.IsTree) (hTG : T ≤ G)
    {u v : V} (hadjG : G.Adj u v) (hnotT : ¬ T.Adj u v) : SimpleCycle G :=
  SimpleGraph.SimpleCycle.ofWalk
    (SimpleGraph.fundamentalCycle hTG hT ((G.coTree_adj T u v).mpr ⟨hadjG, hnotT⟩))
    (SimpleGraph.fundamentalCycle_isCycle hTG hT ((G.coTree_adj T u v).mpr ⟨hadjG, hnotT⟩))

/-- Every simple cycle $C$ in $G$ contains at least one edge not in an acyclic subgraph
$T \le G$. -/
theorem SimpleCycle.exists_edge_not_mem_acyclic {G T : SimpleGraph V}
    (hT : T.IsAcyclic) (C : SimpleCycle G) :
    ∃ e ∈ C.edges, e ∉ T.edgeSet := by
  obtain ⟨r, c, hc, rfl⟩ := C.exists_ofWalk_eq
  by_contra! hall
  have hall' : ∀ e ∈ c.edges, e ∈ T.edgeSet := fun e he ↦
    hall e ((SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr he)
  let pT : T.Walk r r := c.transfer T hall'
  have hlen : pT.length = c.length := by
    rw [← Walk.length_edges, ← Walk.length_edges, Walk.edges_transfer]
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hpT_cyc : pT.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_transfer, Walk.support_transfer]
    exact ⟨hc.isTrail.edges_nodup,
      fun hnil ↦ by rw [hnil, Walk.length_nil] at hlen; omega,
      hc.support_nodup⟩
  exact hT pT hpT_cyc

private lemma exists_split_walk_of_mem_edges_with_list {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_symm : ∀ a b, w a b = w b a) {u v y z : V} (p : G.Walk u v)
    (he : s(y, z) ∈ p.edges) :
    ∃ (a b : V) (p₁ : G.Walk u a) (p₂ : G.Walk b v),
      ((a = y ∧ b = z) ∨ (a = z ∧ b = y)) ∧
      p.weight w = p₁.weight w + w y z + p₂.weight w ∧
      p.edges = p₁.edges ++ (s(y, z) :: p₂.edges) := by
  induction p with
  | nil => simp at he
  | @cons u u' v hadj q ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with hhead | htail
    · rw [Sym2.eq_iff] at hhead
      refine ⟨u, u', Walk.nil, q, ?_, ?_, ?_⟩
      · rcases hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · rw [Walk.weight_cons, Walk.weight_nil, zero_add]
        rcases hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rw [hw_symm]
      · rw [Walk.edges_cons, Walk.edges_nil, List.nil_append]
        rcases hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rw [Sym2.eq_swap]
    · obtain ⟨a, b, q₁, q₂, hab, hwt, hedges⟩ := ih htail
      refine ⟨a, b, Walk.cons hadj q₁, q₂, hab, ?_, ?_⟩
      · rw [Walk.weight_cons, Walk.weight_cons, hwt]
        ring
      · rw [Walk.edges_cons, Walk.edges_cons, hedges, List.cons_append]

private lemma tree_walk_weight_eq_length {G T : SimpleGraph V} (hTG : T ≤ G)
    {w : V → V → ℝ} (hw_tree : ∀ ⦃a b : V⦄, T.Adj a b → w a b = 1)
    {a b : V} (p : T.Walk a b) :
    (p.map (Hom.ofLE hTG)).weight w = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons x y z hadjT q ih =>
    rw [Walk.map_cons, Walk.weight_cons, Walk.length_cons, ih]
    dsimp only [Hom.ofLE_apply]
    rw [hw_tree hadjT]
    push_cast
    ring

private lemma exists_heavy_edge_le_length {G T : SimpleGraph V} {u v : V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {C : SimpleCycle G}
    {e : Sym2 V} (he_mem : e ∈ C.edges) (he_notT : e ∉ T.edgeSet) (he_ne : e ≠ s(u, v)) :
    ∃ a b : V, G.Adj a b ∧ ¬ T.Adj a b ∧ s(a, b) ≠ s(u, v) ∧ w a b ≤ cycleLength w C := by
  obtain ⟨r, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have he_c : e ∈ c.edges := (SimpleCycle.mem_edges_ofWalk_iff c hc e).mp he_mem
  rw [cycleLength_ofWalk hw.symm c hc]
  induction e using Sym2.ind with
  | _ a b =>
    have hadj_ab : G.Adj a b := G.mem_edgeSet.mp (c.edges_subset_edgeSet he_c)
    have hnotT_ab : ¬ T.Adj a b := fun h ↦ he_notT (T.mem_edgeSet.mpr h)
    obtain ⟨_, _, p₁, p₂, _, hwt, _⟩ :=
      exists_split_walk_of_mem_edges_with_list hw.symm c he_c
    have hw_nn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y := fun _ _ h ↦ hw.nonneg h
    refine ⟨a, b, hadj_ab, hnotT_ab, he_ne, ?_⟩
    have h1 := p₁.weight_nonneg hw_nn
    have h2 := p₂.weight_nonneg hw_nn
    rw [hwt]
    linarith

private lemma spanningTree_cycle_decomp {G T : SimpleGraph V} (hT : T.IsTree) (hTG : T ≤ G)
    {u v : V} (hadjG : G.Adj u v) (hnotT : ¬ T.Adj u v)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (hw_tree : ∀ ⦃a b : V⦄, T.Adj a b → w a b = 1) (hw_nt : w u v = 1)
    {C : SimpleCycle G} (hno_heavy : ∀ e ∈ C.edges, e ∉ T.edgeSet → e = s(u, v)) :
    ((hT.uniquePath v u).length : ℝ) + 1 ≤ cycleLength w C ∧
    (cycleLength w C = ((hT.uniquePath v u).length : ℝ) + 1 →
      C.edges = (spanningTreeLightCycle hT hTG hadjG hnotT).edges) := by
  classical
  obtain ⟨r, c, hc, rfl⟩ := C.exists_ofWalk_eq
  rw [cycleLength_ofWalk hw.symm c hc]
  have hno_heavy_c : ∀ e ∈ c.edges, e ∉ T.edgeSet → e = s(u, v) := fun e he ↦
    hno_heavy e ((SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr he)
  obtain ⟨e, he_mem, he_notT⟩ :=
    SimpleCycle.exists_edge_not_mem_acyclic hT.isAcyclic (SimpleCycle.ofWalk c hc)
  have he_c : e ∈ c.edges := (SimpleCycle.mem_edges_ofWalk_iff c hc e).mp he_mem
  rw [hno_heavy_c e he_c he_notT] at he_c
  obtain ⟨a, b, p₁, p₂, hab, hwt, hedges⟩ :=
    exists_split_walk_of_mem_edges_with_list hw.symm c he_c
  have hnd : (p₁.edges ++ (s(u, v) :: p₂.edges)).Nodup := hedges ▸ hc.isTrail.edges_nodup
  obtain ⟨_, hnd_right, hdisj⟩ := List.nodup_append.mp hnd
  have hnot₂ : s(u, v) ∉ p₂.edges := (List.nodup_cons.mp hnd_right).1
  have hnot₁ : s(u, v) ∉ p₁.edges :=
    fun h1 ↦ hdisj s(u, v) h1 s(u, v) List.mem_cons_self rfl
  let qG : G.Walk b a := p₂.append p₁
  have hq_edges_T : ∀ e' ∈ qG.edges, e' ∈ T.edgeSet := by
    intro e' he'
    rw [Walk.edges_append, List.mem_append] at he'
    have he'_C : e' ∈ c.edges := by
      rw [hedges, List.mem_append, List.mem_cons]
      rcases he' with h2 | h1
      · exact Or.inr (Or.inr h2)
      · exact Or.inl h1
    have hne_uv : e' ≠ s(u, v) := by
      rintro rfl
      rcases he' with h2 | h1
      · exact hnot₂ h2
      · exact hnot₁ h1
    by_contra hnotT'
    exact hne_uv (hno_heavy_c e' he'_C hnotT')
  let qT : T.Walk b a := qG.transfer T hq_edges_T
  have hqG_wt : qG.weight w = (qT.length : ℝ) := by
    rw [← walk_map_transfer_ofLE hTG qG hq_edges_T, tree_walk_weight_eq_length hTG hw_tree]
  have hqG_sum : qG.weight w = p₂.weight w + p₁.weight w := Walk.weight_append w p₂ p₁
  have hbyp_eq : qT.bypass = hT.uniquePath b a := hT.uniquePath_eq_of_isPath qT.bypass_isPath
  have hlen_ba : (hT.uniquePath b a).length = (hT.uniquePath v u).length := by
    rcases hab with ⟨hab1, hab2⟩ | ⟨hab1, hab2⟩
    · rw [hab1, hab2]
    · rw [hab1, hab2, ← hT.uniquePath_reverse v u, Walk.length_reverse]
  refine ⟨?_, fun hC_len ↦ ?_⟩
  · have hnat : (hT.uniquePath v u).length ≤ qT.length :=
      hlen_ba ▸ hbyp_eq ▸ qT.length_bypass_le_length
    have hreal : ((hT.uniquePath v u).length : ℝ) ≤ (qT.length : ℝ) := by exact_mod_cast hnat
    rw [hwt, hw_nt]
    linarith
  · have hqT_len : qT.length = (hT.uniquePath v u).length := by
      rw [hwt, hw_nt] at hC_len
      have hreal : (qT.length : ℝ) = ((hT.uniquePath v u).length : ℝ) := by linarith
      exact_mod_cast hreal
    have hqT_eq : qT = hT.uniquePath b a := by
      have hle : qT.length ≤ qT.bypass.length := by rw [hbyp_eq, hlen_ba, hqT_len]
      exact ((Walk.length_le_bypass_length_iff qT).mp hle).symm.trans hbyp_eq
    have hqG_mem : ∀ e', e' ∈ qG.edges ↔ e' ∈ (hT.uniquePath v u).edges := by
      intro e'
      rw [← Walk.edges_transfer qG hq_edges_T, show qG.transfer T hq_edges_T = qT from rfl, hqT_eq]
      rcases hab with ⟨hab1, hab2⟩ | ⟨hab1, hab2⟩
      · rw [hab1, hab2]
      · rw [hab1, hab2, ← hT.uniquePath_reverse v u, Walk.edges_reverse, List.mem_reverse]
    ext e'
    rw [SimpleCycle.mem_edges_ofWalk_iff c hc e', spanningTreeLightCycle,
      SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.mem_fundamentalCycle_edges_iff]
    have hqG_mem' := hqG_mem e'
    rw [Walk.edges_append, List.mem_append] at hqG_mem'
    have hrev_mem : e' ∈ (hT.uniquePath u v).edges ↔ e' ∈ (hT.uniquePath v u).edges := by
      rw [← hT.uniquePath_reverse v u, Walk.edges_reverse, List.mem_reverse]
    simp only [hedges, List.mem_append, List.mem_cons, hrev_mem]
    tauto

/-- **Example 2**: let $T \le G$ be a
spanning tree of $G$, $e_{\mathrm{NT}} = s(u, v)$ be a non-tree edge (`G.Adj u v`, `¬ T.Adj u v`),
and $w : V \to V \to \mathbb{R}$ be a positive symmetric edge weight such that:
- $w(a, b) = 1$ on all tree edges $T.\mathrm{Adj}\ a\ b$,
- $w(u, v) = 1$ on the light non-tree edge $e_{\mathrm{NT}}$, and
- $w(a, b) \ge L$ on all other non-tree edges $s(a, b) \notin T.\mathrm{edgeSet} \cup \{s(u, v)\}$,
  where $L = (hT.\mathrm{uniquePath}\ v\ u).\mathrm{length} + 1$.
Then `spanningTreeLightCycle hT hTG hadjG hnotT` has weight $L$ and is a Minimum Weight Cycle of
$(G, w)$. -/
theorem spanningTreeLightCycle_isMWC {G T : SimpleGraph V} (hT : T.IsTree) (hTG : T ≤ G)
    {u v : V} (hadjG : G.Adj u v) (hnotT : ¬ T.Adj u v)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (hw_tree : ∀ ⦃a b : V⦄, T.Adj a b → w a b = 1)
    (hw_nt : w u v = 1)
    (hw_heavy : ∀ ⦃a b : V⦄, G.Adj a b → ¬ T.Adj a b → s(a, b) ≠ s(u, v) →
      ((hT.uniquePath v u).length : ℝ) + 1 ≤ w a b) :
    cycleLength w (spanningTreeLightCycle hT hTG hadjG hnotT) =
      ((hT.uniquePath v u).length : ℝ) + 1 ∧
    IsMWC G w (spanningTreeLightCycle hT hTG hadjG hnotT) := by
  have hlen : cycleLength w (spanningTreeLightCycle hT hTG hadjG hnotT) =
      ((hT.uniquePath v u).length : ℝ) + 1 := by
    rw [spanningTreeLightCycle, cycleLength_ofWalk hw.symm, SimpleGraph.fundamentalCycle_def,
      Walk.weight_cons, hw.symm v u, hw_nt]
    have hmap : ((hT.uniquePath u v).mapLe hTG).weight w = ((hT.uniquePath u v).length : ℝ) :=
      tree_walk_weight_eq_length hTG hw_tree (hT.uniquePath u v)
    have hlen_eq : (hT.uniquePath u v).length = (hT.uniquePath v u).length := by
      rw [← hT.uniquePath_reverse v u, Walk.length_reverse]
    rw [hmap, hlen_eq]
    ring
  refine ⟨hlen, ?_⟩
  rw [isMWC_iff]
  intro C
  rw [hlen]
  by_cases hheavy : ∃ e ∈ C.edges, e ∉ T.edgeSet ∧ e ≠ s(u, v)
  · obtain ⟨e, he_mem, he_notT, he_ne⟩ := hheavy
    obtain ⟨a, b, hadj_ab, hnotT_ab, hne_ab, hle⟩ :=
      exists_heavy_edge_le_length hw he_mem he_notT he_ne
    exact (hw_heavy hadj_ab hnotT_ab hne_ab).trans hle
  · push Not at hheavy
    exact (spanningTree_cycle_decomp hT hTG hadjG hnotT hw hw_tree hw_nt hheavy).1

/-- Uniqueness of the Minimum Weight Cycle in the spanning-tree construction: if every non-tree edge
other than $e_{\mathrm{NT}} = s(u, v)$ has weight strictly exceeding
$(hT.\mathrm{uniquePath}\ v\ u).\mathrm{length} + 1$, then every MWC of $(G, w)$ equals
`spanningTreeLightCycle hT hTG hadjG hnotT` and therefore has the exact same vertex set and edge
set. -/
theorem spanningTreeLightCycle_unique_of_isMWC {G T : SimpleGraph V}
    (hT : T.IsTree) (hTG : T ≤ G) {u v : V} (hadjG : G.Adj u v) (hnotT : ¬ T.Adj u v)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w)
    (hw_tree : ∀ ⦃a b : V⦄, T.Adj a b → w a b = 1)
    (hw_nt : w u v = 1)
    (hw_heavy : ∀ ⦃a b : V⦄, G.Adj a b → ¬ T.Adj a b → s(a, b) ≠ s(u, v) →
      ((hT.uniquePath v u).length : ℝ) + 1 < w a b)
    {C : SimpleCycle G} (hC : IsMWC G w C) :
    C = spanningTreeLightCycle hT hTG hadjG hnotT ∧
    cycleVertices C = cycleVertices (spanningTreeLightCycle hT hTG hadjG hnotT) ∧
    C.edges = (spanningTreeLightCycle hT hTG hadjG hnotT).edges := by
  rw [isMWC_iff] at hC
  have ⟨hC₀_len, hC₀_mwc⟩ := spanningTreeLightCycle_isMWC hT hTG hadjG hnotT hw hw_tree hw_nt
    (fun _ _ h1 h2 h3 ↦ (hw_heavy h1 h2 h3).le)
  rw [isMWC_iff] at hC₀_mwc
  have hC_len : cycleLength w C = ((hT.uniquePath v u).length : ℝ) + 1 :=
    le_antisymm ((hC _).trans_eq hC₀_len) (hC₀_len ▸ hC₀_mwc C)
  have hno_heavy : ∀ e ∈ C.edges, e ∉ T.edgeSet → e = s(u, v) := by
    intro e he_mem he_notT
    by_contra he_ne
    obtain ⟨a, b, hadj_ab, hnotT_ab, hne_ab, hle⟩ :=
      exists_heavy_edge_le_length hw he_mem he_notT he_ne
    linarith [hw_heavy hadj_ab hnotT_ab hne_ab]
  have hedges :=
    (spanningTree_cycle_decomp hT hTG hadjG hnotT hw hw_tree hw_nt hno_heavy).2 hC_len
  exact ⟨SimpleGraph.SimpleCycle.ext hedges, simpleCycle_vertices_eq_of_edges_eq hedges, hedges⟩

/-- Concrete non-vacuity witness for Example 2 on `Fin 4`: starting from `SimpleGraph.pawGraph`
and its spanning tree `SimpleGraph.pawSpanningTree`, adjoining a heavy non-tree edge `s(0, 3)` of
weight $10$ alongside the light non-tree edge `s(0, 2)` of weight $1$ produces a graph satisfying
every hypothesis of `spanningTreeLightCycle_isMWC` and `spanningTreeLightCycle_unique_of_isMWC`
(including a genuine heavy co-tree chord), with unique MWC of weight $3$. -/
theorem nonvacuity_spanningTreeLightCycle :
    let G : SimpleGraph (Fin 4) := pawGraph ⊔ fromEdgeSet {s((0 : Fin 4), 3)}
    let T : SimpleGraph (Fin 4) := pawSpanningTree
    let w : Fin 4 → Fin 4 → ℝ := fun a b ↦ if s(a, b) = s(0, 3) then 10 else 1
    let hT : T.IsTree := isTree_pawSpanningTree
    let hTG : T ≤ G := pawSpanningTree_le_pawGraph.trans le_sup_left
    ∃ (hadjG : G.Adj 0 2) (hnotT : ¬ T.Adj 0 2),
      G.IsPosEdgeWeight w ∧
      (∀ ⦃a b : Fin 4⦄, T.Adj a b → w a b = 1) ∧
      w 0 2 = 1 ∧
      (G.Adj 0 3 ∧ ¬ T.Adj 0 3 ∧ s((0 : Fin 4), 3) ≠ s(0, 2)) ∧
      (∀ ⦃a b : Fin 4⦄, G.Adj a b → ¬ T.Adj a b → s(a, b) ≠ s(0, 2) →
        ((hT.uniquePath 2 0).length : ℝ) + 1 < w a b) ∧
      cycleLength w (spanningTreeLightCycle hT hTG hadjG hnotT) = 3 ∧
      IsMWC G w (spanningTreeLightCycle hT hTG hadjG hnotT) ∧
      mwcLength G w = 3 := by
  intro G T w hT hTG
  have hadj02 : G.Adj 0 2 := Or.inl (by simp [pawGraph_adj])
  have hnotT02 : ¬ T.Adj 0 2 := by simp [T, pawSpanningTree_adj]
  have hadj03 : G.Adj 0 3 := Or.inr (by simp [fromEdgeSet_adj])
  have hnotT03 : ¬ T.Adj 0 3 := by simp [T, pawSpanningTree_adj]
  have hne03 : s((0 : Fin 4), 3) ≠ s(0, 2) := by decide
  have hw_pos : G.IsPosEdgeWeight w := by
    refine ⟨fun a b _ ↦ ?_, fun a b ↦ ?_⟩
    · dsimp only [w]; split_ifs <;> norm_num
    · dsimp only [w]; rw [Sym2.eq_swap]
  have hw_tree : ∀ ⦃a b : Fin 4⦄, T.Adj a b → w a b = 1 := by
    intro a b hab
    have hne : s(a, b) ≠ s((0 : Fin 4), 3) := by
      simp only [T, pawSpanningTree_adj] at hab
      fin_cases a <;> fin_cases b <;> simp_all
    simp only [w, hne, ↓reduceIte]
  have hw_nt : w 0 2 = 1 := by simp [w]
  have hpath_len : (hT.uniquePath 2 0).length = 2 := by
    have h21 : T.Adj 2 1 := by simp [T, pawSpanningTree_adj]
    have h10 : T.Adj 1 0 := by simp [T, pawSpanningTree_adj]
    let p : T.Walk 2 0 := Walk.cons h21 (Walk.cons h10 Walk.nil)
    have hp : p.IsPath := by rw [Walk.isPath_def]; simp [p]
    rw [← hT.uniquePath_eq_of_isPath hp]
    rfl
  have hw_heavy : ∀ ⦃a b : Fin 4⦄, G.Adj a b → ¬ T.Adj a b → s(a, b) ≠ s(0, 2) →
      ((hT.uniquePath 2 0).length : ℝ) + 1 < w a b := by
    intro a b hab hnotT_ab hne_ab
    have heq : s(a, b) = s((0 : Fin 4), 3) := by
      rcases hab with hpaw | hnew
      · rw [pawGraph_adj] at hpaw
        simp only [T, pawSpanningTree_adj] at hnotT_ab
        fin_cases a <;> fin_cases b <;> simp_all
      · rw [fromEdgeSet_adj] at hnew
        exact Set.mem_singleton_iff.mp hnew.1
    rw [hpath_len]
    simp only [w, heq, ↓reduceIte]
    norm_num
  have ⟨hlen, hmwc⟩ := spanningTreeLightCycle_isMWC hT hTG hadj02 hnotT02 hw_pos hw_tree hw_nt
    (fun _ _ h1 h2 h3 ↦ (hw_heavy h1 h2 h3).le)
  have hlen3 : cycleLength w (spanningTreeLightCycle hT hTG hadj02 hnotT02) = 3 := by
    rw [hlen, hpath_len]; norm_num
  have hmwc_len : mwcLength G w = 3 :=
    (hmwc.length_eq_mwcLength fun _ _ h ↦ hw_pos.nonneg h).symm.trans hlen3
  exact ⟨hadj02, hnotT02, hw_pos, hw_tree, hw_nt, ⟨hadj03, hnotT03, hne03⟩,
    hw_heavy, hlen3, hmwc, hmwc_len⟩

end Papers.arxiv_2512_01049
