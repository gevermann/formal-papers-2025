module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Exploring Temporal Graphs
   with Frequent and Regular Edges", arXiv:2505.14046, https://arxiv.org/abs/2505.14046.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14046.Defs
public import Papers.arxiv_2505_14046.TreeWalk
public import Papers.arxiv_2505_14046.Algorithms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: Exploring Temporal Graphs with Frequent and Regular Edges

This module formalizes all results of Section 3 of Duncan Adamson, *"Exploring Temporal Graphs with
Frequent and Regular Edges"* (`arXiv:2505.14046`):

## Main results

- `frequent_exploration` & `frequent_exploration_alg`: **Theorem `thm:frequent_exploration`**
  — every connected temporal graph can be explored from any starting vertex in at most `2 * F`
  timesteps, where `F` is the weight of a minimum-weight spanning tree of `FW(G)`, computed in
  `O(T · |E|)` time via Algorithm 1, Word-RAM Kruskal (`CslibFrontier`), `O(n)` tree DFS, and
  Algorithm 2.
- `weakly_f_frequent_exploration` & `weakly_f_frequent_exploration_alg`:
  **Lemma `lem:weakly_f_frequent`** — exploration in `f * (2 * n - 3)` timesteps in
  `O(|E| · (log |V| + T))` time.
- `weakly_f_symmetric_directed_exploration` & `weakly_f_symmetric_directed_exploration_alg`:
  **Corollary `col:weakly_f_symetric_frequent`** — symmetric directed counterpart in
  `f * (2 * n - 3)` timesteps and `O(|E| · (log |V| + T))` time.
- `regular_exploration`, `regular_exploration_of_localThreePointRegular`, and
  `regular_symmetric_directed_exploration`: **Corollary `col:regular_edges`** and its symmetric
  directed corollary (`r * (2 * n - 3)` timesteps).
- `localThreePointRegular_frequency_counterexample`: concrete witnesses showing why the local
  three-point regularity condition (`t ∈ [r + 1, T - r]`) requires `3 * r ≤ T` to imply `f_e ≤ r`.
- `regular_lower_bound` & `frequent_lower_bound`: **Lower Bound Theorem** and **Corollary**
  on the `r`-regular star temporal graph requiring `r * (2 * n - 5) + 1` timesteps (with matching
  tightness construction).
-/

namespace Papers.arxiv_2505_14046

public section

/-! ### Bridging Edge-List Walks to `TemporalWalk` and `DirTemporalWalk` -/

/-- Helper: on a duplicate-free list `l`, `(l.map f).sum = ∑ x ∈ l.toFinset, f x`. -/
private theorem list_sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ {l : List α}, l.Nodup → (l.map f).sum = ∑ x ∈ l.toFinset, f x
  | [], _ => by simp
  | a :: tl, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1),
      list_sum_map_eq_sum_toFinset f hnd.2]

/-- Any duplicate-free list of directed edges of a finite graph `T` has total undirected weight
at most `2 * T.edgeWeightSum wt`. -/
theorem edgeList_weight_sum_le_two_mul {V : Type*} [Finite V] (T : SimpleGraph V)
    (wt : Sym2 V → ℕ) (edges : List (V × V)) (hnd : edges.Nodup)
    (hadj : ∀ e ∈ edges, T.Adj e.1 e.2) :
    (edges.map (fun e => wt s(e.1, e.2))).sum ≤ 2 * T.edgeWeightSum wt := by
  cases nonempty_fintype V
  classical
  have hdart_sum : (∑ d : T.Dart, wt d.edge) = 2 * T.edgeWeightSum wt :=
    sum_dart_edge_weight_eq_two_mul T wt
  rw [← hdart_sum]
  let darts : List T.Dart := edges.attach.map (fun x => ⟨x.1, hadj x.1 x.2⟩)
  have hdarts_nd : darts.Nodup := by
    refine (List.nodup_attach.mpr hnd).map ?_
    intro ⟨e₁, _⟩ ⟨e₂, _⟩ hEq
    exact Subtype.ext (congrArg SimpleGraph.Dart.toProd hEq)
  have hmap : edges.map (fun e => wt s(e.1, e.2)) = darts.map (fun d : T.Dart => wt d.edge) := by
    have haux : ∀ (l : List (V × V)) (h : ∀ e ∈ l, T.Adj e.1 e.2),
        l.map (fun e => wt s(e.1, e.2)) =
          (l.attach.map (fun x => (⟨x.1, h x.1 x.2⟩ : T.Dart))).map (fun d => wt d.edge) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons e tl ih =>
        intro h
        simp only [List.map_cons, List.attach_cons, List.map_map]
        congr 1
        rw [ih (fun e' he' => h e' (List.mem_cons_of_mem e he'))]
        simp [List.map_map, Function.comp_def]
    exact haux edges hadj
  rw [hmap, list_sum_map_eq_sum_toFinset _ hdarts_nd]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- Every vertex pair in an `IsEdgeListWalk` is adjacent in `G`. -/
private theorem adj_of_isEdgeListWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {u w : V} {edges : List (V × V)}, IsEdgeListWalk G u w edges →
      ∀ e ∈ edges, G.Adj e.1 e.2
  | _, _, [], _, _, h => by simp at h
  | _, _, (_, _) :: _, ⟨_, hadj, hrest⟩, e, he => by
    simp only [List.mem_cons] at he
    rcases he with rfl | hmem
    · exact hadj
    · exact adj_of_isEdgeListWalk hrest e hmem

/-- `IsEdgeListWalk` is monotone in the underlying graph. -/
private theorem isEdgeListWalk_mono {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) :
    ∀ {u w : V} {edges : List (V × V)}, IsEdgeListWalk G u w edges → IsEdgeListWalk H u w edges
  | _, _, [], h => h
  | _, _, (_, _) :: _, ⟨h1, hadj, hrest⟩ => ⟨h1, hle hadj, isEdgeListWalk_mono hle hrest⟩

/-- An `IsEdgeListWalk` has head starting at `start`. -/
private theorem head_eq_of_isEdgeListWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {u w : V} {edges : List (V × V)}, IsEdgeListWalk G u w edges →
      ∀ e ∈ edges.head?, e.1 = u
  | _, _, [], _, _, h => by simp at h
  | _, _, (_, _) :: _, ⟨h1, _, _⟩, e, he => by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he
    subst he
    exact h1

/-- An `IsEdgeListWalk` forms an endpoint-matching chain. -/
private theorem isChain_of_isEdgeListWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {u w : V} {edges : List (V × V)}, IsEdgeListWalk G u w edges →
      edges.IsChain (fun e₁ e₂ => e₁.2 = e₂.1)
  | _, _, [], _ => List.isChain_nil
  | _, _, [_], _ => List.isChain_singleton _
  | _, _, (_, _) :: (_, _) :: _, ⟨_, _, hrest⟩ => by
    rw [List.isChain_cons_cons]
    exact ⟨hrest.1.symm, isChain_of_isEdgeListWalk hrest⟩

/-- Lifts a static covering edge-list walk in `U(G)` via Algorithm 2 (`liftWalkFromM`) to an
exploring `TemporalWalk G start` whose length is at most the sum of edge frequencies along the
walk. -/
theorem liftWalk_of_edgeListWalk {V : Type*} (G : TemporalGraph V)
    [∀ t, DecidableRel (G.snapshot t).Adj] {start stop : V} (edges : List (V × V))
    (hwalk : IsEdgeListWalk G.underlyingGraph start stop edges)
    (hcov : ∀ x : V, x = start ∨ ∃ e ∈ edges, e.1 = x ∨ e.2 = x)
    (hsum : (edges.map (fun e => G.edgeFrequency s(e.1, e.2))).sum ≤ G.lifetime) :
    ∃ w : TemporalWalk G start,
      (liftWalkFromM G edges 0).ret = some w.steps ∧
      w.Explores ∧
      w.length ≤ (edges.map (fun e => G.edgeFrequency s(e.1, e.2))).sum := by
  obtain ⟨steps, hret, hmap, hchain, hhead, hact, hlast⟩ :=
    liftWalkFromM_spec G edges start stop 0 hwalk (by simpa using hsum)
  let w : TemporalWalk G start := {
    steps := steps
    chain := hchain
    start_eq := fun s hs => (hhead s hs).1
    active := hact
  }
  refine ⟨w, hret, ?_, ?_⟩
  · intro x
    rcases hcov x with rfl | ⟨e, he, hxe⟩
    · exact Or.inl rfl
    · right
      rw [← hmap, List.mem_map] at he
      obtain ⟨s, hs, rfl⟩ := he
      exact ⟨s, hs, hxe⟩
  · cases h : steps.getLast? with
    | none =>
      rw [w.length_eq_zero_of_getLast?_eq_none h]
      exact Nat.zero_le _
    | some s =>
      simp only [h, Nat.zero_add] at hlast
      rw [w.length_eq_of_getLast?_eq_some h]
      exact hlast

/-- Directed counterpart of `liftWalk_of_edgeListWalk` using `liftDirWalkFromM`. -/
theorem liftDirWalk_of_edgeListWalk {V : Type*} (G : DirTemporalGraph V)
    [∀ t, DecidableRel (G.snapshot t).Adj] {start stop : V} (edges : List (V × V))
    (hwalk : IsEdgeListWalk G.underlyingSimpleGraph start stop edges)
    (hcov : ∀ x : V, x = start ∨ ∃ e ∈ edges, e.1 = x ∨ e.2 = x)
    (hsum : (edges.map (fun e => G.arcFrequency e.1 e.2)).sum ≤ G.lifetime) :
    ∃ w : DirTemporalWalk G start,
      (liftDirWalkFromM G edges 0).ret = some w.steps ∧
      w.Explores ∧
      w.length ≤ (edges.map (fun e => G.arcFrequency e.1 e.2)).sum := by
  have hadj_all : ∀ e ∈ edges, G.underlyingGraph.Adj e.1 e.2 :=
    fun e he => (adj_of_isEdgeListWalk hwalk e he).2.1
  obtain ⟨steps, hret, hmap, hchain, hhead, hact, hlast⟩ :=
    liftDirWalkFromM_spec G edges start 0 hadj_all
      (head_eq_of_isEdgeListWalk hwalk) (isChain_of_isEdgeListWalk hwalk) (by simpa using hsum)
  let w : DirTemporalWalk G start := {
    steps := steps
    chain := hchain
    start_eq := fun s hs => (hhead s hs).1
    active := hact
  }
  refine ⟨w, hret, ?_, ?_⟩
  · intro x
    rcases hcov x with rfl | ⟨e, he, hxe⟩
    · exact Or.inl rfl
    · right
      rw [← hmap, List.mem_map] at he
      obtain ⟨s, hs, rfl⟩ := he
      exact ⟨s, hs, hxe⟩
  · cases h : steps.getLast? with
    | none =>
      rw [w.length_eq_zero_of_getLast?_eq_none h]
      exact Nat.zero_le _
    | some s =>
      simp only [h, Nat.zero_add] at hlast
      rw [w.length_eq_of_getLast?_eq_some h]
      exact hlast

/-! ### Theorem `thm:frequent_exploration` (Section 3, Theorem 1) -/

/-- Every connected finite temporal graph admits a minimum-weight spanning tree of `FW(G)`. -/
theorem exists_frequencyMST {V : Type*} [Finite V] (G : TemporalGraph V)
    (hconn : G.underlyingGraph.Connected) :
    ∃ T : SimpleGraph V, G.IsFrequencyMST T := by
  cases nonempty_fintype V
  exact SimpleGraph.exists_isMST hconn G.edgeFrequency

/-- **Theorem `thm:frequent_exploration`** (exploration length bound):
Given a temporal graph `G` with a minimum-weight spanning tree `T` of `FW(G)` of total weight
`F = T.edgeWeightSum G.edgeFrequency` and lifetime `2 * F ≤ G.lifetime`, `G` can be explored from
any starting vertex `v` in at most `2 * F` timesteps. -/
theorem frequent_exploration {V : Type*} [Finite V] (G : TemporalGraph V)
    {T : SimpleGraph V} (hT : G.IsFrequencyMST T)
    (hlife : 2 * T.edgeWeightSum G.edgeFrequency ≤ G.lifetime) (v : V) :
    HasExplorationWithin G v (2 * T.edgeWeightSum G.edgeFrequency) := by
  cases nonempty_fintype V
  classical
  obtain ⟨⟨stop, hwalk⟩, hcov, hnd, _, _⟩ := treeExploreWalkM_spec hT.1.2 v
  set edges := (treeExploreWalkM T v).ret
  have hsum_le : (edges.map (fun e => G.edgeFrequency s(e.1, e.2))).sum ≤
      2 * T.edgeWeightSum G.edgeFrequency :=
    edgeList_weight_sum_le_two_mul T G.edgeFrequency edges hnd (adj_of_isEdgeListWalk hwalk)
  obtain ⟨w, _, hexp, hlen⟩ := liftWalk_of_edgeListWalk G edges
    (isEdgeListWalk_mono hT.1.1 hwalk) hcov (le_trans hsum_le hlife)
  exact ⟨w, hexp, le_trans hlen hsum_le⟩

/-- On a connected graph on `n ≥ 2` vertices, any spanning tree of `FW(G)` has frequency weight
at least `n - 1`, so `n ≤ 2 * F`. -/
private theorem card_le_two_mul_mst_weight {V : Type*} [Fintype V] (G : TemporalGraph V)
    {T : SimpleGraph V} (hT : G.underlyingGraph.IsSpanningTree T) (hn : 2 ≤ Fintype.card V) :
    Fintype.card V ≤ 2 * T.edgeWeightSum G.edgeFrequency := by
  classical
  have hge1 : ∀ e ∈ T.edgeFinset, 1 ≤ G.edgeFrequency e := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    exact G.one_le_edgeFrequency (SimpleGraph.edgeSet_mono hT.1 he)
  have hsum_ge : T.edgeFinset.card ≤ T.edgeWeightSum G.edgeFrequency := by
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    calc
      T.edgeFinset.card = ∑ _e ∈ T.edgeFinset, 1 := by simp
      _ ≤ ∑ e ∈ T.edgeFinset, G.edgeFrequency e := Finset.sum_le_sum hge1
  have hnc := hT.2.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hnc
  omega

/-- Auxiliary arithmetic bound `Nat.clog 2 n ≤ n` for all `n : ℕ`. -/
private theorem clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  by_cases h0 : n = 0
  · subst h0; simp
  · rw [Nat.clog_le_iff_le_pow (by omega)]
    exact le_of_lt (Nat.lt_two_pow_self)

/-- **Theorem `thm:frequent_exploration`** (full algorithmic & complexity statement):
On any connected temporal graph `G` on `Fin n` (`2 ≤ n`) with lifetime `2 * F ≤ T`, running
Algorithm 1 (`computeAllFrequenciesM`), Word-RAM Kruskal (`kruskalProgram`), `O(n)` tree DFS
(`treeExploreWalkM`), and Algorithm 2 (`liftWalkFromM`) produces an exploring temporal walk of
length at most `2 * F` in total work bounded by both `120 * |E| * (log₂ n + T) + 122 * |E|` and
`243 * (T * |E|)` (`O(T · |E|)` time). -/
theorem frequent_exploration_alg {w n : ℕ} (G : TemporalGraph (Fin n))
    [∀ t, DecidableRel (G.snapshot t).Adj] [DecidableRel G.underlyingGraph.Adj]
    (hconn : G.underlyingGraph.Connected) (hn : 2 ≤ n)
    (hfit : Cslib.WordRAM.Fits w (9 * G.underlyingGraph.edgeFinset.card + 2 * n + 4))
    (hlife :
      2 * (Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
        (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G.underlyingGraph
          G.edgeFrequency)).edgeWeightSum G.edgeFrequency ≤ G.lifetime)
    (v : Fin n) :
    let T := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
      (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G.underlyingGraph G.edgeFrequency)
    G.IsFrequencyMST T ∧
    ∃ (edges_all : List (Sym2 (Fin n))) (steps_kruskal : ℕ) (walk : TemporalWalk G v),
      (computeAllFrequenciesM G edges_all).ret =
        edges_all.map (fun e => (e, G.edgeFrequency e)) ∧
      Cslib.WordRAM.ExecutesList w Cslib.Algorithms.WordRAM.Kruskal.kruskalProgram
        (.init (Cslib.Algorithms.WordRAM.Kruskal.encode
          (Cslib.Algorithms.Lean.Kruskal.graphEdges G.underlyingGraph G.edgeFrequency)))
        (Cslib.Algorithms.WordRAM.Kruskal.encodeEdges
          (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G.underlyingGraph G.edgeFrequency))
        steps_kruskal ∧
      (liftWalkFromM G (treeExploreWalkM T v).ret 0).ret = some walk.steps ∧
      walk.Explores ∧
      walk.length ≤ 2 * T.edgeWeightSum G.edgeFrequency ∧
      (computeAllFrequenciesM G edges_all).time + steps_kruskal +
        (treeExploreWalkM T v).time + (liftWalkFromM G (treeExploreWalkM T v).ret 0).time ≤
        243 * (G.lifetime * G.underlyingGraph.edgeFinset.card) := by
  classical
  set T := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
    (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G.underlyingGraph G.edgeFrequency)
  have hTmst : G.IsFrequencyMST T :=
    computing_spanning_tree_isMST hconn G.edgeFrequency
  refine ⟨hTmst, ?_⟩
  obtain ⟨edges_all, _, _, hfreq_ret, hfreq_time⟩ := finding_the_total_frequency G
  obtain ⟨steps_kruskal, hexec, hkruskal_le, _⟩ :=
    computing_spanning_tree_wordram hconn hn G.edgeFrequency hfit
  obtain ⟨⟨stop, hwalk⟩, hcov, hnd, _, ht_dfs⟩ := treeExploreWalkM_spec hTmst.1.2 v
  have hsum_le : ((treeExploreWalkM T v).ret.map (fun e => G.edgeFrequency s(e.1, e.2))).sum ≤
      2 * T.edgeWeightSum G.edgeFrequency :=
    edgeList_weight_sum_le_two_mul T G.edgeFrequency _ hnd (adj_of_isEdgeListWalk hwalk)
  obtain ⟨walk, hlift_ret, hexp, hlen⟩ := liftWalk_of_edgeListWalk G (treeExploreWalkM T v).ret
    (isEdgeListWalk_mono hTmst.1.1 hwalk) hcov (le_trans hsum_le hlife)
  have ht_lift : (liftWalkFromM G (treeExploreWalkM T v).ret 0).time ≤ G.lifetime := by
    simpa using liftWalkFromM_time_le G (treeExploreWalkM T v).ret 0
  have hE_ge : n - 1 ≤ G.underlyingGraph.edgeFinset.card :=
    (card_edgeFinset_bounds_of_connected hconn).1
  have hE_pos : 1 ≤ G.underlyingGraph.edgeFinset.card := by omega
  have hn_le_T : n ≤ G.lifetime := by
    have := card_le_two_mul_mst_weight G hTmst.1 (by simpa using hn)
    rw [Fintype.card_fin] at this
    exact le_trans this hlife
  have hclog_le_T : Nat.clog 2 n ≤ G.lifetime := le_trans (clog_two_le_self n) hn_le_T
  have hT_pos : 1 ≤ G.lifetime := by omega
  have h1 : G.underlyingGraph.edgeFinset.card * Nat.clog 2 n ≤
      G.underlyingGraph.edgeFinset.card * G.lifetime := Nat.mul_le_mul_left _ hclog_le_T
  have h2 : G.underlyingGraph.edgeFinset.card ≤ G.underlyingGraph.edgeFinset.card * G.lifetime :=
    Nat.le_mul_of_pos_right _ hT_pos
  have h3 : G.lifetime ≤ G.underlyingGraph.edgeFinset.card * G.lifetime :=
    Nat.le_mul_of_pos_left _ hE_pos
  have h4 : 1 ≤ G.underlyingGraph.edgeFinset.card * G.lifetime := by nlinarith
  have hcomm : G.underlyingGraph.edgeFinset.card * G.lifetime =
      G.lifetime * G.underlyingGraph.edgeFinset.card := Nat.mul_comm _ _
  refine ⟨edges_all, steps_kruskal, walk, hfreq_ret, hexec, hlift_ret, hexp,
    le_trans hlen hsum_le, ?_⟩
  rw [Fintype.card_fin] at ht_dfs
  rw [hfreq_time]
  nlinarith

/-! ### Lemma `lem:weakly_f_frequent` and Corollary `col:weakly_f_symetric_frequent` -/

/-- **Lemma `lem:weakly_f_frequent`** (exploration length bound):
Any `f`-frequent temporal graph `G` with connected underlying graph on `n` vertices and lifetime
`f * (2 * n - 3) ≤ G.lifetime` can be explored from any vertex `v` in at most `f * (2 * n - 3)`
timesteps. -/
theorem weakly_f_frequent_exploration {V : Type*} [Fintype V] (G : TemporalGraph V) {f : ℕ}
    (hconn : G.underlyingGraph.Connected) (hfreq : G.IsFrequent f)
    (hlife : f * (2 * Fintype.card V - 3) ≤ G.lifetime) (v : V) :
    HasExplorationWithin G v (f * (2 * Fintype.card V - 3)) := by
  classical
  obtain ⟨T, hTmst⟩ := SimpleGraph.exists_isMST hconn (fun _ => (1 : ℕ))
  obtain ⟨⟨stop, hwalk⟩, hcov, _, hlen_le, _⟩ := treeExploreWalkM_spec hTmst.1.2 v
  set edges := (treeExploreWalkM T v).ret
  have hsum_le : (edges.map (fun e => G.edgeFrequency s(e.1, e.2))).sum ≤
      f * (2 * Fintype.card V - 3) := by
    have h1 : (edges.map (fun e => G.edgeFrequency s(e.1, e.2))).sum ≤ edges.length * f := by
      have hbd : ∀ x ∈ edges.map (fun e => G.edgeFrequency s(e.1, e.2)), x ≤ f := by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨e, he, rfl⟩ := hx
        exact hfreq s(e.1, e.2) ((SimpleGraph.mem_edgeSet _).mpr
          (hTmst.1.1 (adj_of_isEdgeListWalk hwalk e he)))
      have := List.sum_le_length_nsmul (edges.map (fun e => G.edgeFrequency s(e.1, e.2))) f hbd
      simpa [List.length_map, smul_eq_mul] using this
    calc
      (edges.map (fun e => G.edgeFrequency s(e.1, e.2))).sum ≤ edges.length * f := h1
      _ = f * edges.length := Nat.mul_comm _ _
      _ ≤ f * (2 * Fintype.card V - 3) := Nat.mul_le_mul_left f hlen_le
  obtain ⟨w, _, hexp, hlen⟩ := liftWalk_of_edgeListWalk G edges
    (isEdgeListWalk_mono hTmst.1.1 hwalk) hcov (le_trans hsum_le hlife)
  exact ⟨w, hexp, le_trans hlen hsum_le⟩

/-- **Lemma `lem:weakly_f_frequent`** (algorithmic `O(|E| · (log |V| + T))` bound):
On any `f`-frequent connected temporal graph on `Fin n` (`2 ≤ n`), Algorithm 1 + Word-RAM Kruskal +
`O(n)` tree DFS + Algorithm 2 produces an exploring temporal walk of length at most
`f * (2 * n - 3)` in total work at most `120 * |E| * (Nat.clog 2 n + T) + 122 * |E|`. -/
theorem weakly_f_frequent_exploration_alg {w n f : ℕ} (G : TemporalGraph (Fin n))
    [∀ t, DecidableRel (G.snapshot t).Adj] [DecidableRel G.underlyingGraph.Adj]
    (hconn : G.underlyingGraph.Connected) (hn : 2 ≤ n) (hfreq : G.IsFrequent f)
    (hfit : Cslib.WordRAM.Fits w (9 * G.underlyingGraph.edgeFinset.card + 2 * n + 4))
    (hlife : f * (2 * n - 3) ≤ G.lifetime) (v : Fin n) :
    let T := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
      (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G.underlyingGraph G.edgeFrequency)
    ∃ (edges_all : List (Sym2 (Fin n))) (steps_kruskal : ℕ) (walk : TemporalWalk G v),
      (computeAllFrequenciesM G edges_all).ret =
        edges_all.map (fun e => (e, G.edgeFrequency e)) ∧
      Cslib.WordRAM.ExecutesList w Cslib.Algorithms.WordRAM.Kruskal.kruskalProgram
        (.init (Cslib.Algorithms.WordRAM.Kruskal.encode
          (Cslib.Algorithms.Lean.Kruskal.graphEdges G.underlyingGraph G.edgeFrequency)))
        (Cslib.Algorithms.WordRAM.Kruskal.encodeEdges
          (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G.underlyingGraph G.edgeFrequency))
        steps_kruskal ∧
      (liftWalkFromM G (treeExploreWalkM T v).ret 0).ret = some walk.steps ∧
      walk.Explores ∧
      walk.length ≤ f * (2 * n - 3) ∧
      (computeAllFrequenciesM G edges_all).time + steps_kruskal +
        (treeExploreWalkM T v).time + (liftWalkFromM G (treeExploreWalkM T v).ret 0).time ≤
        120 * G.underlyingGraph.edgeFinset.card * (Nat.clog 2 n + G.lifetime) +
          122 * G.underlyingGraph.edgeFinset.card := by
  classical
  set T := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
    (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G.underlyingGraph G.edgeFrequency)
  have hTmst : G.IsFrequencyMST T :=
    computing_spanning_tree_isMST hconn G.edgeFrequency
  obtain ⟨edges_all, _, _, hfreq_ret, hfreq_time⟩ := finding_the_total_frequency G
  obtain ⟨steps_kruskal, hexec, hkruskal_le, _⟩ :=
    computing_spanning_tree_wordram hconn hn G.edgeFrequency hfit
  obtain ⟨⟨stop, hwalk⟩, hcov, _, hlen_le, ht_dfs⟩ := treeExploreWalkM_spec hTmst.1.2 v
  rw [Fintype.card_fin] at hlen_le ht_dfs
  have hsum_le : ((treeExploreWalkM T v).ret.map (fun e => G.edgeFrequency s(e.1, e.2))).sum ≤
      f * (2 * n - 3) := by
    have hbd : ∀ x ∈ (treeExploreWalkM T v).ret.map (fun e => G.edgeFrequency s(e.1, e.2)),
        x ≤ f := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      exact hfreq s(e.1, e.2) ((SimpleGraph.mem_edgeSet _).mpr
        (hTmst.1.1 (adj_of_isEdgeListWalk hwalk e he)))
    have h1 := List.sum_le_length_nsmul
      ((treeExploreWalkM T v).ret.map (fun e => G.edgeFrequency s(e.1, e.2))) f hbd
    simp only [List.length_map, smul_eq_mul] at h1
    calc
      _ ≤ (treeExploreWalkM T v).ret.length * f := h1
      _ = f * (treeExploreWalkM T v).ret.length := Nat.mul_comm _ _
      _ ≤ f * (2 * n - 3) := Nat.mul_le_mul_left f hlen_le
  obtain ⟨walk, hlift_ret, hexp, hlen⟩ := liftWalk_of_edgeListWalk G (treeExploreWalkM T v).ret
    (isEdgeListWalk_mono hTmst.1.1 hwalk) hcov (le_trans hsum_le hlife)
  have ht_lift : (liftWalkFromM G (treeExploreWalkM T v).ret 0).time ≤ G.lifetime := by
    simpa using liftWalkFromM_time_le G (treeExploreWalkM T v).ret 0
  have hE_ge : n - 1 ≤ G.underlyingGraph.edgeFinset.card :=
    (card_edgeFinset_bounds_of_connected hconn).1
  have hE_pos : 1 ≤ G.underlyingGraph.edgeFinset.card := by omega
  have hT_le : G.lifetime ≤ G.underlyingGraph.edgeFinset.card * G.lifetime :=
    Nat.le_mul_of_pos_left _ hE_pos
  refine ⟨edges_all, steps_kruskal, walk, hfreq_ret, hexec, hlift_ret, hexp,
    le_trans hlen hsum_le, ?_⟩
  rw [hfreq_time]
  nlinarith

/-- **Corollary `col:weakly_f_symetric_frequent`** (exploration length bound):
Any `f`-frequent symmetric directed temporal graph `G` whose underlying simple graph is connected
on `n` vertices and whose lifetime satisfies `f * (2 * n - 3) ≤ G.lifetime` can be explored from
any starting vertex `v` in at most `f * (2 * n - 3)` timesteps. -/
theorem weakly_f_symmetric_directed_exploration {V : Type*} [Fintype V] (G : DirTemporalGraph V)
    {f : ℕ} (_hsymm : G.IsSymmetric) (hconn : G.underlyingSimpleGraph.Connected)
    (hfreq : G.IsFrequent f) (hlife : f * (2 * Fintype.card V - 3) ≤ G.lifetime) (v : V) :
    DirHasExplorationWithin G v (f * (2 * Fintype.card V - 3)) := by
  classical
  obtain ⟨T, hTmst⟩ := SimpleGraph.exists_isMST hconn (fun _ => (1 : ℕ))
  obtain ⟨⟨stop, hwalk⟩, hcov, _, hlen_le, _⟩ := treeExploreWalkM_spec hTmst.1.2 v
  set edges := (treeExploreWalkM T v).ret
  have hsum_le : (edges.map (fun e => G.arcFrequency e.1 e.2)).sum ≤
      f * (2 * Fintype.card V - 3) := by
    have hbd : ∀ x ∈ edges.map (fun e => G.arcFrequency e.1 e.2), x ≤ f := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      exact hfreq e.1 e.2 (hTmst.1.1 (adj_of_isEdgeListWalk hwalk e he)).2.1
    have h1 := List.sum_le_length_nsmul (edges.map (fun e => G.arcFrequency e.1 e.2)) f hbd
    simp only [List.length_map, smul_eq_mul] at h1
    calc
      _ ≤ edges.length * f := h1
      _ = f * edges.length := Nat.mul_comm _ _
      _ ≤ f * (2 * Fintype.card V - 3) := Nat.mul_le_mul_left f hlen_le
  obtain ⟨w, _, hexp, hlen⟩ := liftDirWalk_of_edgeListWalk G edges
    (isEdgeListWalk_mono hTmst.1.1 hwalk) hcov (le_trans hsum_le hlife)
  exact ⟨w, hexp, le_trans hlen hsum_le⟩

/-- **Corollary `col:weakly_f_symetric_frequent`** (algorithmic `O(|E| · (log |V| + T))` bound):
On any `f`-frequent symmetric directed temporal graph `G` on `Fin n` (`2 ≤ n`), Word-RAM Kruskal on
`G.underlyingSimpleGraph`, `O(n)` tree DFS, and directed Algorithm 2 (`liftDirWalkFromM`) construct
an exploring directed temporal walk of length at most `f * (2 * n - 3)` in total work at most
`120 * |E| * (Nat.clog 2 n + T) + 122 * |E|`. -/
theorem weakly_f_symmetric_directed_exploration_alg {w n f : ℕ} (G : DirTemporalGraph (Fin n))
    [∀ t, DecidableRel (G.snapshot t).Adj] [DecidableRel G.underlyingSimpleGraph.Adj]
    (_hsymm : G.IsSymmetric) (hconn : G.underlyingSimpleGraph.Connected) (hn : 2 ≤ n)
    (hfreq : G.IsFrequent f)
    (hfit : Cslib.WordRAM.Fits w (9 * G.underlyingSimpleGraph.edgeFinset.card + 2 * n + 4))
    (hlife : f * (2 * n - 3) ≤ G.lifetime) (v : Fin n) :
    let T := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
      (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G.underlyingSimpleGraph (fun _ => 1))
    ∃ (steps_kruskal : ℕ) (walk : DirTemporalWalk G v),
      Cslib.WordRAM.ExecutesList w Cslib.Algorithms.WordRAM.Kruskal.kruskalProgram
        (.init (Cslib.Algorithms.WordRAM.Kruskal.encode
          (Cslib.Algorithms.Lean.Kruskal.graphEdges G.underlyingSimpleGraph (fun _ => 1))))
        (Cslib.Algorithms.WordRAM.Kruskal.encodeEdges
          (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G.underlyingSimpleGraph (fun _ => 1)))
        steps_kruskal ∧
      (liftDirWalkFromM G (treeExploreWalkM T v).ret 0).ret = some walk.steps ∧
      walk.Explores ∧
      walk.length ≤ f * (2 * n - 3) ∧
      steps_kruskal + (treeExploreWalkM T v).time +
        (liftDirWalkFromM G (treeExploreWalkM T v).ret 0).time ≤
        120 * G.underlyingSimpleGraph.edgeFinset.card * (Nat.clog 2 n + G.lifetime) +
          122 * G.underlyingSimpleGraph.edgeFinset.card := by
  classical
  set T := Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
    (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G.underlyingSimpleGraph (fun _ => 1))
  have hTmst := computing_spanning_tree_isMST hconn (fun _ => 1)
  obtain ⟨steps_kruskal, hexec, hkruskal_le, _⟩ :=
    computing_spanning_tree_wordram hconn hn (fun _ => 1) hfit
  obtain ⟨⟨stop, hwalk⟩, hcov, _, hlen_le, ht_dfs⟩ := treeExploreWalkM_spec hTmst.1.2 v
  rw [Fintype.card_fin] at hlen_le ht_dfs
  have hsum_le : ((treeExploreWalkM T v).ret.map (fun e => G.arcFrequency e.1 e.2)).sum ≤
      f * (2 * n - 3) := by
    have hbd : ∀ x ∈ (treeExploreWalkM T v).ret.map (fun e => G.arcFrequency e.1 e.2), x ≤ f := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      exact hfreq e.1 e.2 (hTmst.1.1 (adj_of_isEdgeListWalk hwalk e he)).2.1
    have h1 := List.sum_le_length_nsmul
      ((treeExploreWalkM T v).ret.map (fun e => G.arcFrequency e.1 e.2)) f hbd
    simp only [List.length_map, smul_eq_mul] at h1
    calc
      _ ≤ (treeExploreWalkM T v).ret.length * f := h1
      _ = f * (treeExploreWalkM T v).ret.length := Nat.mul_comm _ _
      _ ≤ f * (2 * n - 3) := Nat.mul_le_mul_left f hlen_le
  obtain ⟨walk, hlift_ret, hexp, hlen⟩ := liftDirWalk_of_edgeListWalk G (treeExploreWalkM T v).ret
    (isEdgeListWalk_mono hTmst.1.1 hwalk) hcov (le_trans hsum_le hlife)
  have ht_lift : (liftDirWalkFromM G (treeExploreWalkM T v).ret 0).time ≤ G.lifetime := by
    simpa using liftDirWalkFromM_time_le G (treeExploreWalkM T v).ret 0
  have hE_ge : n - 1 ≤ G.underlyingSimpleGraph.edgeFinset.card :=
    (card_edgeFinset_bounds_of_connected hconn).1
  have hE_pos : 1 ≤ G.underlyingSimpleGraph.edgeFinset.card := by omega
  have hT_le : G.lifetime ≤ G.underlyingSimpleGraph.edgeFinset.card * G.lifetime :=
    Nat.le_mul_of_pos_left _ hE_pos
  refine ⟨steps_kruskal, walk, hexec, hlift_ret, hexp, le_trans hlen hsum_le, ?_⟩
  nlinarith

/-! ### Corollaries for Regular Temporal Graphs (`col:regular_edges` & Directed Counterpart) -/

/-- **Corollary `col:regular_edges`**: Any `r`-regular temporal graph with connected underlying
graph on `n` vertices and lifetime `r * (2 * n - 3) ≤ G.lifetime` can be explored from any starting
vertex in at most `r * (2 * n - 3)` timesteps. -/
theorem regular_exploration {V : Type*} [Fintype V] (G : TemporalGraph V) {r : ℕ}
    (hconn : G.underlyingGraph.Connected) (hreg : G.IsRegular r)
    (hlife : r * (2 * Fintype.card V - 3) ≤ G.lifetime) (v : V) :
    HasExplorationWithin G v (r * (2 * Fintype.card V - 3)) :=
  weakly_f_frequent_exploration G hconn hreg.isFrequent hlife v

/-- Corollary `col:regular_edges` under the local three-point regularity definition from Section 2
(`t ∈ [r + 1, T - r]`), valid whenever `3 * r ≤ G.lifetime`. -/
theorem regular_exploration_of_localThreePointRegular {V : Type*} [Fintype V]
    (G : TemporalGraph V) {r : ℕ} (hconn : G.underlyingGraph.Connected)
    (hreg : ∀ e ∈ G.underlyingGraph.edgeSet, G.IsLocalThreePointRegular e r)
    (h3r : 3 * r ≤ G.lifetime) (hlife : r * (2 * Fintype.card V - 3) ≤ G.lifetime) (v : V) :
    HasExplorationWithin G v (r * (2 * Fintype.card V - 3)) := by
  have hfreq : G.IsFrequent r := by
    intro e he
    have hreg_e : G.IsEdgeRegular e r :=
      (G.isLocalThreePointRegular_iff_isEdgeRegular h3r).mp (hreg e he)
    have hle_reg : G.edgeRegularity e ≤ r :=
      G.edgeRegularity_le_of_isEdgeRegular he hreg_e
    exact le_trans (G.edgeFrequency_le_edgeRegularity he) hle_reg
  exact weakly_f_frequent_exploration G hconn hfreq hlife v

/-- **Symmetric directed corollary (Section 3)**: Any `r`-regular symmetric directed temporal graph
with connected underlying simple graph on `n` vertices and lifetime `r * (2 * n - 3) ≤ G.lifetime`
can be explored from any starting vertex in at most `r * (2 * n - 3)` timesteps. -/
theorem regular_symmetric_directed_exploration {V : Type*} [Fintype V] (G : DirTemporalGraph V)
    {r : ℕ} (hsymm : G.IsSymmetric) (hconn : G.underlyingSimpleGraph.Connected)
    (hreg : G.IsRegular r) (hlife : r * (2 * Fintype.card V - 3) ≤ G.lifetime) (v : V) :
    DirHasExplorationWithin G v (r * (2 * Fintype.card V - 3)) :=
  weakly_f_symmetric_directed_exploration G hsymm hconn hreg.isFrequent hlife v

/-- Concrete counterexamples showing why Section 2's three-point local regularity condition
(`∀ t ∈ [r + 1, T - r], E_{t - r}, E_t, E_{t + r}` agree) does not imply `f_e ≤ r` or
`r * (2 * n - 3)` explorability when `T < 3 * r`:
1. At `T = 7, r = 3`, an edge active only at timestep `2` (0-based `1`) is three-point `3`-regular
   yet has frequency `6 > 3`.
2. At `n = 2, T = 4, r = 2`, a single edge active only at timestep `4` (0-based `3`) is connected
   and three-point `2`-regular with `r * (2 * n - 3) = 2 ≤ 4 = T`, yet every exploring walk has
   length `4 > 2`. -/
theorem localThreePointRegular_frequency_counterexample :
    (∃ (G : TemporalGraph (Fin 2)),
      G.lifetime = 7 ∧
      G.underlyingGraph.Connected ∧
      (∀ e ∈ G.underlyingGraph.edgeSet, G.IsLocalThreePointRegular e 3) ∧
      3 < G.edgeFrequency s((0 : Fin 2), (1 : Fin 2))) ∧
    (∃ (G : TemporalGraph (Fin 2)),
      G.lifetime = 4 ∧
      G.underlyingGraph.Connected ∧
      (∀ e ∈ G.underlyingGraph.edgeSet, G.IsLocalThreePointRegular e 2) ∧
      2 * (2 * Fintype.card (Fin 2) - 3) ≤ G.lifetime ∧
      ∀ w : TemporalWalk G 0, w.Explores → 2 * (2 * Fintype.card (Fin 2) - 3) < w.length) := by
  constructor
  · let G₁ : TemporalGraph (Fin 2) := {
      lifetime := 7
      snapshot := fun t => if t.val = 1 then ⊤ else ⊥
    }
    have hmem01 : s((0 : Fin 2), (1 : Fin 2)) ∈ G₁.underlyingGraph.edgeSet := by
      rw [G₁.mem_underlyingGraph_edgeSet_iff]
      refine ⟨⟨1, by dsimp [G₁]; omega⟩, ?_⟩
      simp [G₁]
    refine ⟨G₁, rfl, ?_, ?_, ?_⟩
    · refine ⟨fun a b => ?_⟩
      by_cases hab : a = b
      · subst hab; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨⟨1, by dsimp [G₁]; omega⟩, by simp [G₁, hab]⟩
    · intro e _
      refine ⟨by omega, fun t₁ t₂ t₃ h12 h23 => ?_⟩
      have hlt3 : t₃.val < 7 := t₃.isLt
      have ht1 : t₁.val ≠ 1 := by omega
      have ht2 : t₂.val ≠ 1 := by omega
      have ht3 : t₃.val ≠ 1 := by omega
      simp [G₁, ht1, ht2, ht3]
    · have hrun : HasInactiveRun (fun t : Fin G₁.lifetime =>
          s((0 : Fin 2), (1 : Fin 2)) ∈ (G₁.snapshot t).edgeSet) 5 := by
        refine ⟨2, by dsimp [G₁]; omega, fun i h1 h2 hact => ?_⟩
        have hne : i.val ≠ 1 := by omega
        simp [G₁, hne] at hact
      have hge := add_one_le_scheduleFrequency_of_hasInactiveRun
        ((G₁.mem_underlyingGraph_edgeSet_iff _).mp hmem01) hrun
      rw [G₁.edgeFrequency_eq_scheduleFrequency]
      omega
  · let G₂ : TemporalGraph (Fin 2) := {
      lifetime := 4
      snapshot := fun t => if t.val = 3 then ⊤ else ⊥
    }
    refine ⟨G₂, rfl, ?_, ?_, by simp [G₂], ?_⟩
    · refine ⟨fun a b => ?_⟩
      by_cases hab : a = b
      · subst hab; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨⟨3, by dsimp [G₂]; omega⟩, by simp [G₂, hab]⟩
    · intro e _
      refine ⟨by omega, fun t₁ t₂ t₃ h12 h23 => ?_⟩
      have hlt3 : t₃.val < 4 := t₃.isLt
      omega
    · intro w hw
      have hvis : w.Visited 1 := hw 1
      rcases hvis with h01 | ⟨s, hs, hsrc | hdst⟩
      · exact absurd h01 (by decide)
      · have hact := w.active s hs
        have ht3 : s.time.val = 3 := by
          by_contra hne
          simp [G₂, hne] at hact
        have hle := w.time_succ_le_length hs
        simp only [Fintype.card_fin]
        omega
      · have hact := w.active s hs
        have ht3 : s.time.val = 3 := by
          by_contra hne
          simp [G₂, hne] at hact
        have hle := w.time_succ_le_length hs
        simp only [Fintype.card_fin]
        omega

/-! ### Lower Bound Theorem and Corollary (Section 3, `r * (2 * n - 5) + 1`) -/

/-- The static star graph `S_n` on `Fin n` with center `0` and leaves `1, ..., n - 1`. -/
def starSimpleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- The `r`-regular temporal star graph `S_{n, r}` of lifetime `r * (2 * n - 1)` from the Section 3
lower bound proof: at timesteps `i` with `i % r = 0` (1-indexed `t ≡ 1 mod r`), all star edges are
active; at all other timesteps, only the edge `{0, 1}` is active. -/
@[expose] def starRegularGraph (n r : ℕ) : TemporalGraph (Fin n) where
  lifetime := r * (2 * n - 1)
  snapshot i :=
    { Adj := fun u v =>
        if i.val % r = 0 then
          (starSimpleGraph n).Adj u v
        else
          (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)
      symm := ⟨fun u v h => by
        split_ifs at h ⊢
        · exact h.symm
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩⟩
      loopless := ⟨fun u h => by
        split_ifs at h
        · exact (starSimpleGraph n).loopless.irrefl u h
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }

/-- Every snapshot of `starRegularGraph n r` contains `{0, 1}` when `3 ≤ n` and `1 ≤ r`. -/
theorem starRegularGraph_hasNonemptySnapshots {n r : ℕ} (hn : 3 ≤ n) (_hr : 1 ≤ r) :
    (starRegularGraph n r).HasNonemptySnapshots := by
  intro i
  refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  rw [SimpleGraph.mem_edgeSet]
  change if i.val % r = 0 then (starSimpleGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩
    else ((0 = 0 ∧ 1 = 1) ∨ (0 = 1 ∧ 1 = 0))
  split_ifs
  · exact Or.inl ⟨rfl, Nat.one_ne_zero⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- The underlying graph of `starRegularGraph n r` is `starSimpleGraph n` for `3 ≤ n`, `1 ≤ r`. -/
theorem starRegularGraph_underlyingGraph {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    (starRegularGraph n r).underlyingGraph = starSimpleGraph n := by
  ext u v
  constructor
  · rintro ⟨i, hi⟩
    change (if i.val % r = 0 then (starSimpleGraph n).Adj u v
      else (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)) at hi
    split_ifs at hi
    · exact hi
    · rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr ⟨h2, by omega⟩
  · intro huv
    have h0 : 0 < r * (2 * n - 1) := by
      have : 1 ≤ 2 * n - 1 := by omega
      exact Nat.mul_pos hr this
    refine ⟨⟨0, h0⟩, ?_⟩
    change if 0 % r = 0 then (starSimpleGraph n).Adj u v
      else (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)
    simp [huv]

/-- The underlying graph of `starRegularGraph n r` is connected for `3 ≤ n`, `1 ≤ r`. -/
theorem starRegularGraph_connected {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    (starRegularGraph n r).underlyingGraph.Connected := by
  rw [starRegularGraph_underlyingGraph hn hr]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v => ?_⟩
  have h0u : (starSimpleGraph n).Reachable ⟨0, by omega⟩ u := by
    by_cases hu : u.val = 0
    · rw [show u = ⟨0, by omega⟩ from Fin.ext hu]
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hu⟩)
  have h0v : (starSimpleGraph n).Reachable ⟨0, by omega⟩ v := by
    by_cases hv : v.val = 0
    · rw [show v = ⟨0, by omega⟩ from Fin.ext hv]
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hv⟩)
  exact h0u.symm.trans h0v

/-- `starRegularGraph n r` is `r`-regular (and hence also three-point `r`-regular) for `1 ≤ r`. -/
theorem starRegularGraph_isRegular {n r : ℕ} (hr : 1 ≤ r) :
    (starRegularGraph n r).IsRegular r := by
  intro e he
  have hreg : (starRegularGraph n r).IsEdgeRegular e r := by
    refine ⟨hr, fun t₁ t₂ h12 => ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet]
      change (if t₁.val % r = 0 then (starSimpleGraph n).Adj u v
        else (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)) ↔
        (if t₂.val % r = 0 then (starSimpleGraph n).Adj u v
          else (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))
      rw [← h12, Nat.add_mod_right]
  exact (starRegularGraph n r).edgeRegularity_le_of_isEdgeRegular he hreg

/-- Auxiliary list lemma: a strictly increasing list of positive natural numbers has every
element (and in particular its last element) at least its length. -/
private theorem le_last_of_pairwise_lt_pos :
    ∀ (l : List ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, 1 ≤ x) →
      ∀ (hne : l ≠ []), l.length ≤ l.getLast hne
  | [], _, _, hne => absurd rfl hne
  | [a], _, hpos, _ => by simpa using hpos a (by simp)
  | a :: b :: tl, hpw, hpos, _ => by
    rw [List.pairwise_cons] at hpw
    have hab : a < b := hpw.1 b (List.mem_cons_self ..)
    have hpos_a : 1 ≤ a := hpos a (List.mem_cons_self ..)
    have hih : ∀ (k : ℕ) (xs : List ℕ), xs.Pairwise (· < ·) → (∀ x ∈ xs, k ≤ x) →
        ∀ (hne : xs ≠ []), k + (xs.length - 1) ≤ xs.getLast hne := by
      intro k xs
      induction xs generalizing k with
      | nil => intro _ _ hne; exact absurd rfl hne
      | cons x rest ihr =>
        intro hp hk _
        cases rest with
        | nil => simpa using hk x (List.mem_cons_self ..)
        | cons y ys =>
          rw [List.pairwise_cons] at hp
          have hxy : x < y := hp.1 y (List.mem_cons_self ..)
          have hkx : k ≤ x := hk x (List.mem_cons_self ..)
          have hy_ge : ∀ z ∈ y :: ys, k + 1 ≤ z := by
            intro z hz
            have hxz : x < z := hp.1 z hz
            omega
          have hlast := ihr (k + 1) hp.2 hy_ge (List.cons_ne_nil y ys)
          simp only [List.getLast_cons (List.cons_ne_nil y ys), List.length_cons] at hlast ⊢
          omega
    have hres := hih 1 (a :: b :: tl) (List.pairwise_cons.mpr hpw) hpos
      (List.cons_ne_nil a (b :: tl))
    simp only [List.length_cons] at hres ⊢
    omega

/-- **Lower bound on `starRegularGraph n r`**: Every temporal walk exploring `starRegularGraph n r`
starting from leaf `1` has length at least `r * (2 * n - 5) + 1` (for `3 ≤ n`, `1 ≤ r`). -/
theorem starRegularGraph_exploration_lower_bound {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r)
    (w : TemporalWalk (starRegularGraph n r) ⟨1, by omega⟩) (hexp : w.Explores) :
    r * (2 * n - 5) + 1 ≤ w.length := by
  classical
  -- Every step of `w` is a star edge (one endpoint is `0`, the other is nonzero).
  have hstep_star : ∀ s ∈ w.steps,
      (s.src.val = 0 ∧ s.dst.val ≠ 0) ∨ (s.dst.val = 0 ∧ s.src.val ≠ 0) := by
    intro s hs
    have hact := w.active s hs
    have hu : (starRegularGraph n r).underlyingGraph.Adj s.src s.dst := ⟨s.time, hact⟩
    rw [starRegularGraph_underlyingGraph hn hr] at hu
    exact hu
  -- Every step touching a leaf `≥ 2` must occur at a timestep `i` with `i.val % r = 0`.
  have hmod_zero : ∀ s ∈ w.steps, (2 ≤ s.src.val ∨ 2 ≤ s.dst.val) → s.time.val % r = 0 := by
    intro s hs hge2
    have hact := w.active s hs
    change (if s.time.val % r = 0 then _ else
      (s.src.val = 0 ∧ s.dst.val = 1) ∨ (s.src.val = 1 ∧ s.dst.val = 0)) at hact
    by_contra hne
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hact
    rcases hact with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  -- `w.steps` is nonempty since `2` is visited and `2 ≠ 1`.
  have hsteps_ne : w.steps ≠ [] := by
    intro hnil
    have hvis2 : w.Visited ⟨2, by omega⟩ := hexp ⟨2, by omega⟩
    rcases hvis2 with hEq | ⟨s, hs, _⟩
    · have := congrArg Fin.val hEq; dsimp only at this; omega
    · simp [hnil] at hs
  -- Step 0 starts at vertex `1`, hence its edge is `{1, 0}` and does not touch any leaf `≥ 2`.
  have hpos_len : 0 < w.steps.length := List.length_pos_of_ne_nil hsteps_ne
  let s₀ := w.steps[0]'hpos_len
  have hs0_mem : s₀ ∈ w.steps := List.getElem_mem hpos_len
  have hs0_src : s₀.src.val = 1 := by
    have hhead : s₀ ∈ w.steps.head? := by
      cases hs : w.steps with
      | nil => exact absurd hs hsteps_ne
      | cons a tl =>
        simp only [s₀, hs, List.getElem_cons_zero, List.head?_cons, Option.mem_def]
    exact congrArg Fin.val (w.start_eq s₀ hhead)
  have hs0_dst : s₀.dst.val = 0 := by
    rcases hstep_star s₀ hs0_mem with ⟨h1, _⟩ | ⟨h2, _⟩
    · omega
    · exact h2
  -- Therefore any step `s ∈ w.steps` touching a leaf `≥ 2` occurs at index `≥ 1`, so `s.time ≥ 1`.
  have htime_pos : ∀ s ∈ w.steps, (2 ≤ s.src.val ∨ 2 ≤ s.dst.val) → 1 ≤ s.time.val := by
    intro s hs hge2
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
    have hk_ne0 : k ≠ 0 := by
      intro h0
      subst h0
      change 2 ≤ s₀.src.val ∨ 2 ≤ s₀.dst.val at hge2
      omega
    have hlt := List.pairwise_iff_getElem.mp w.pairwise_time_lt 0 k hpos_len hk (by omega)
    have : s₀.time.val < w.steps[k].time.val := hlt
    omega
  -- Filter `w.steps` into entering-leaf steps (`2 ≤ s.dst.val`) and exiting-leaf steps
  -- (`2 ≤ s.src.val`); these are disjoint because every step has one endpoint equal to `0`.
  let S_other := w.steps.filter (fun s => decide (2 ≤ s.src.val ∨ 2 ≤ s.dst.val))
  let S_in := w.steps.filter (fun s => decide (2 ≤ s.dst.val))
  let S_out := w.steps.filter (fun s => decide (2 ≤ s.src.val))
  have hS_other_len : S_in.length + S_out.length ≤ S_other.length := by
    have haux : ∀ l : List (TemporalStep (Fin n) (r * (2 * n - 1))),
        (∀ s ∈ l, (s.src.val = 0 ∧ s.dst.val ≠ 0) ∨ (s.dst.val = 0 ∧ s.src.val ≠ 0)) →
        (l.filter (fun s => decide (2 ≤ s.dst.val))).length +
          (l.filter (fun s => decide (2 ≤ s.src.val))).length =
        (l.filter (fun s => decide (2 ≤ s.src.val ∨ 2 ≤ s.dst.val))).length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons s tl ih =>
        intro hstar
        have htl := ih (fun x hx => hstar x (List.mem_cons_of_mem s hx))
        have hs := hstar s (List.mem_cons_self ..)
        simp only [List.filter_cons]
        by_cases h1 : 2 ≤ s.dst.val
        · have h2 : ¬ (2 ≤ s.src.val) := by omega
          simp only [decide_eq_true h1, decide_eq_false h2, decide_eq_true (Or.inr h1),
            Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · by_cases h2 : 2 ≤ s.src.val
          · simp only [decide_eq_false h1, decide_eq_true h2, decide_eq_true (Or.inl h2),
              Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
          · have h12 : ¬ (2 ≤ s.src.val ∨ 2 ≤ s.dst.val) := by omega
            simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_false h12,
              Bool.false_eq_true, ↓reduceIte]
            exact htl
    exact le_of_eq (haux w.steps hstep_star)
  -- Let `L` be the set of leaves `x : Fin n` with `2 ≤ x.val` (`L.card = n - 2`).
  let L : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => 2 ≤ x.val)
  have hL_card : L.card = n - 2 := by
    have hcompl : (Finset.univ.filter (fun x : Fin n => x.val < 2)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    have hdisj : Disjoint L (Finset.univ.filter (fun x : Fin n => x.val < 2)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      omega
    have hunion : L ∪ (Finset.univ.filter (fun x : Fin n => x.val < 2)) = Finset.univ := by
      ext x
      simp only [L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hcard_u := Finset.card_union_of_disjoint hdisj
    have h01_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcompl, Finset.card_pair h01_ne] at hcard_u
    omega
  -- For every `x ∈ L`, `x` appears as `s.dst` for some `s ∈ w.steps` (the first step visiting `x`).
  have hex_in : ∀ x ∈ L, ∃ k : Fin w.steps.length, (w.steps[k.val]).dst = x := by
    intro x hx
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hvis : w.Visited x := hexp x
    have hne1 : x ≠ ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    rcases hvis with rfl | ⟨s, hs, hsrc | hdst⟩
    · exact absurd rfl hne1
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
      have hk_ne0 : k ≠ 0 := by
        intro h0; subst h0; change s₀.src = x at hsrc
        have := congrArg Fin.val hsrc; omega
      have hch := List.isChain_iff_getElem.mp w.chain (k - 1) (by omega)
      refine ⟨⟨k - 1, by omega⟩, ?_⟩
      have heq : k - 1 + 1 = k := by omega
      have hdst_eq : (w.steps[k - 1]'(by omega)).dst = (w.steps[k]'hk).src := by
        simpa only [heq] using hch.1
      exact hdst_eq.trans hsrc
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
      exact ⟨⟨k, hk⟩, hdst⟩
  -- Count `S_in.length ≥ L.card = n - 2`.
  have hS_in_ge : n - 2 ≤ S_in.length := by
    have hsub : L ⊆ (S_in.map (fun s => s.dst)).toFinset := by
      intro x hx
      obtain ⟨k, hk⟩ := hex_in x hx
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨w.steps[k.val], ?_, hk⟩
      rw [List.mem_filter]
      refine ⟨List.getElem_mem k.isLt, decide_eq_true ?_⟩
      rw [hk]
      exact (Finset.mem_filter.mp hx).2
    calc
      n - 2 = L.card := hL_card.symm
      _ ≤ (S_in.map (fun s => s.dst)).toFinset.card := Finset.card_le_card hsub
      _ ≤ (S_in.map (fun s => s.dst)).length := List.toFinset_card_le _
      _ = S_in.length := List.length_map _
  -- For each `x ∈ L`, let `firstIn x` be the minimum index `k` with `w.steps[k].dst = x`.
  let firstIn : Fin n → ℕ := fun x =>
    if hx : x ∈ L then
      Nat.find (show ∃ k : ℕ, ∃ hk : k < w.steps.length, (w.steps[k]'hk).dst = x by
        obtain ⟨⟨k, hk⟩, heq⟩ := hex_in x hx; exact ⟨k, hk, heq⟩)
    else 0
  have hfirstIn_spec : ∀ x ∈ L,
      ∃ hk : firstIn x < w.steps.length, (w.steps[firstIn x]'hk).dst = x := by
    intro x hx
    simp only [firstIn, dite_eq_left_of_eq_true (eq_true hx)]
    exact Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < w.steps.length, (w.steps[k]'hk).dst = x by
      obtain ⟨⟨k, hk⟩, heq⟩ := hex_in x hx; exact ⟨k, hk, heq⟩)
  -- `firstIn` is injective on `L`.
  have hfirstIn_inj : ∀ x ∈ L, ∀ y ∈ L, firstIn x = firstIn y → x = y := by
    intro x hx y hy hEq
    obtain ⟨hkx, hdx⟩ := hfirstIn_spec x hx
    obtain ⟨hky, hdy⟩ := hfirstIn_spec y hy
    rw [← hdx, ← hdy]
    congr 1
    simp [hEq]
  -- Pick `x_max ∈ L` maximizing `firstIn`; every `x ∈ L \ {x_max}` has `firstIn x < firstIn x_max`,
  -- so step `firstIn x + 1` exists and starts at `x` (thus belongs to `S_out`)!
  have hL_ne : L.Nonempty := by
    refine ⟨⟨2, by omega⟩, ?_⟩
    simp [L]
  obtain ⟨x_max, hx_max_mem, hx_max_ge⟩ := Finset.exists_max_image L firstIn hL_ne
  have hS_out_ge : n - 3 ≤ S_out.length := by
    have hsub : L.erase x_max ⊆ (S_out.map (fun s => s.src)).toFinset := by
      intro x hx
      rw [Finset.mem_erase] at hx
      obtain ⟨hne_max, hxL⟩ := hx
      obtain ⟨hkx, hdx⟩ := hfirstIn_spec x hxL
      obtain ⟨hkm, _⟩ := hfirstIn_spec x_max hx_max_mem
      have hle := hx_max_ge x hxL
      have hne_idx : firstIn x ≠ firstIn x_max :=
        fun hEq => hne_max (hfirstIn_inj x hxL x_max hx_max_mem hEq)
      have hlt_idx : firstIn x + 1 < w.steps.length := by omega
      have hch := List.isChain_iff_getElem.mp w.chain (firstIn x) hlt_idx
      have hsrc_x : (w.steps[firstIn x + 1]'hlt_idx).src = x := hch.1.symm.trans hdx
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨w.steps[firstIn x + 1]'hlt_idx, ?_, hsrc_x⟩
      rw [List.mem_filter]
      refine ⟨List.getElem_mem hlt_idx, decide_eq_true ?_⟩
      rw [hsrc_x]
      exact (Finset.mem_filter.mp hxL).2
    calc
      n - 3 = L.card - 1 := by omega
      _ = (L.erase x_max).card := (Finset.card_erase_of_mem hx_max_mem).symm
      _ ≤ (S_out.map (fun s => s.src)).toFinset.card := Finset.card_le_card hsub
      _ ≤ (S_out.map (fun s => s.src)).length := List.toFinset_card_le _
      _ = S_out.length := List.length_map _
  -- Now map `S_other` to the strictly increasing positive quotients `s.time.val / r`.
  have hS_other_ge : 2 * n - 5 ≤ S_other.length := by omega
  let qs : List ℕ := S_other.map (fun s => s.time.val / r)
  have hqs_ne : qs ≠ [] := by
    intro h0
    have : qs.length = 0 := by simp [h0]
    simp only [qs, List.length_map] at this
    omega
  have hS_other_ne : S_other ≠ [] := by
    intro h0
    have : S_other.length = 0 := by simp [h0]
    omega
  have hqs_pos : ∀ q ∈ qs, 1 ≤ q := by
    intro q hq
    rw [List.mem_map] at hq
    obtain ⟨s, hs, rfl⟩ := hq
    rw [List.mem_filter] at hs
    have hge2 : 2 ≤ s.src.val ∨ 2 ≤ s.dst.val := of_decide_eq_true hs.2
    have htp := htime_pos s hs.1 hge2
    have hmod := hmod_zero s hs.1 hge2
    have hmul : r * (s.time.val / r) = s.time.val := by
      have := Nat.div_add_mod s.time.val r
      omega
    have hq_ne0 : s.time.val / r ≠ 0 := by
      intro hq0
      rw [hq0, Nat.mul_zero] at hmul
      omega
    exact Nat.pos_of_ne_zero hq_ne0
  have hqs_pw : qs.Pairwise (· < ·) := by
    have hpw_S : S_other.Pairwise (fun s₁ s₂ => s₁.time < s₂.time) :=
      w.pairwise_time_lt.filter _
    have hpw_full : S_other.Pairwise
        (fun s₁ s₂ => s₁.time < s₂.time ∧ s₁.time.val % r = 0 ∧ s₂.time.val % r = 0) := by
      refine List.pairwise_iff_getElem.mpr ?_
      intro i j hi hj hij
      have hlt := List.pairwise_iff_getElem.mp hpw_S i j hi hj hij
      have hmi := List.mem_filter.mp (List.getElem_mem hi)
      have hmj := List.mem_filter.mp (List.getElem_mem hj)
      exact ⟨hlt, hmod_zero _ hmi.1 (of_decide_eq_true hmi.2),
        hmod_zero _ hmj.1 (of_decide_eq_true hmj.2)⟩
    rw [List.pairwise_map]
    refine hpw_full.imp ?_
    intro s₁ s₂ ⟨hlt, hm1, hm2⟩
    have h1 : r * (s₁.time.val / r) = s₁.time.val := by
      have := Nat.div_add_mod s₁.time.val r; omega
    have h2 : r * (s₂.time.val / r) = s₂.time.val := by
      have := Nat.div_add_mod s₂.time.val r; omega
    have hltv : s₁.time.val < s₂.time.val := hlt
    nlinarith
  have hlast_ge : qs.length ≤ qs.getLast hqs_ne :=
    le_last_of_pairwise_lt_pos qs hqs_pw hqs_pos hqs_ne
  let s_last := S_other.getLast hS_other_ne
  have hs_last_mem : s_last ∈ w.steps := (List.mem_filter.mp (List.getLast_mem hS_other_ne)).1
  have hs_last_ge2 : 2 ≤ s_last.src.val ∨ 2 ≤ s_last.dst.val :=
    of_decide_eq_true (List.mem_filter.mp (List.getLast_mem hS_other_ne)).2
  have hlast_eq : qs.getLast hqs_ne = s_last.time.val / r := by
    simp [qs, s_last]
  have hmod_last : s_last.time.val % r = 0 := hmod_zero s_last hs_last_mem hs_last_ge2
  have hmul_last : r * (s_last.time.val / r) = s_last.time.val := by
    have := Nat.div_add_mod s_last.time.val r
    omega
  have hlen_qs : 2 * n - 5 ≤ s_last.time.val / r := by
    rw [← hlast_eq]
    calc
      2 * n - 5 ≤ S_other.length := hS_other_ge
      _ = qs.length := (List.length_map _).symm
      _ ≤ qs.getLast hqs_ne := hlast_ge
  have htime_last_ge : r * (2 * n - 5) ≤ s_last.time.val := by
    calc
      r * (2 * n - 5) ≤ r * (s_last.time.val / r) := Nat.mul_le_mul_left r hlen_qs
      _ = s_last.time.val := hmul_last
  have hle_w := w.time_succ_le_length hs_last_mem
  omega

/-- Auxiliary builder for the middle back-and-forth pairs `0 → (k + 2) → 0` (`0 ≤ k < j`) in the
tight optimal walk on `starRegularGraph n r`. -/
private def starMiddleSteps (n r : ℕ) (hn : 3 ≤ n) (hr : 1 ≤ r) :
    (j : ℕ) → j ≤ n - 3 → List (TemporalStep (Fin n) (r * (2 * n - 1)))
  | 0, _ => []
  | j + 1, hj =>
    starMiddleSteps n r hn hr j (Nat.le_of_succ_le hj) ++
      [⟨⟨0, by omega⟩, ⟨j + 2, by omega⟩, ⟨r * (2 * j + 1), by
          have : 2 * j + 1 < 2 * n - 1 := by omega
          exact Nat.mul_lt_mul_of_pos_left this hr⟩⟩,
       ⟨⟨j + 2, by omega⟩, ⟨0, by omega⟩, ⟨r * (2 * j + 2), by
          have : 2 * j + 2 < 2 * n - 1 := by omega
          exact Nat.mul_lt_mul_of_pos_left this hr⟩⟩]

private theorem starMiddleSteps_spec (n r : ℕ) (hn : 3 ≤ n) (hr : 1 ≤ r) :
    ∀ (j : ℕ) (hj : j ≤ n - 3),
      let l := starMiddleSteps n r hn hr j hj
      l.IsChain (fun s₁ s₂ => s₁.dst = s₂.src ∧ s₁.time < s₂.time) ∧
      (∀ s ∈ l.head?, s.src.val = 0 ∧ 1 ≤ s.time.val) ∧
      (∀ s ∈ l.getLast?, s.dst.val = 0 ∧ s.time.val = r * (2 * j)) ∧
      (∀ s ∈ l, ((starRegularGraph n r).snapshot s.time).Adj s.src s.dst) ∧
      (∀ k : ℕ, k < j → ∃ s ∈ l, s.dst.val = k + 2) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨List.isChain_nil, by simp [starMiddleSteps], by simp [starMiddleSteps],
      by simp [starMiddleSteps], fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ j ih =>
    intro hj
    obtain ⟨hch, hhd, hlt, hact, hcov⟩ := ih (Nat.le_of_succ_le hj)
    set prev := starMiddleSteps n r hn hr j (Nat.le_of_succ_le hj)
    let s₁ : TemporalStep (Fin n) (r * (2 * n - 1)) :=
      ⟨⟨0, by omega⟩, ⟨j + 2, by omega⟩, ⟨r * (2 * j + 1), by
        have : 2 * j + 1 < 2 * n - 1 := by omega
        exact Nat.mul_lt_mul_of_pos_left this hr⟩⟩
    let s₂ : TemporalStep (Fin n) (r * (2 * n - 1)) :=
      ⟨⟨j + 2, by omega⟩, ⟨0, by omega⟩, ⟨r * (2 * j + 2), by
        have : 2 * j + 2 < 2 * n - 1 := by omega
        exact Nat.mul_lt_mul_of_pos_left this hr⟩⟩
    have hpair_ch : [s₁, s₂].IsChain (fun a b => a.dst = b.src ∧ a.time < b.time) := by
      rw [List.isChain_cons_cons]
      refine ⟨⟨rfl, Fin.mk_lt_mk.mpr ?_⟩, List.isChain_singleton _⟩
      exact Nat.mul_lt_mul_of_pos_left (by omega) hr
    have hs1_act : ((starRegularGraph n r).snapshot s₁.time).Adj s₁.src s₁.dst := by
      change if (r * (2 * j + 1)) % r = 0 then (starSimpleGraph n).Adj s₁.src s₁.dst else _
      rw [Nat.mul_mod_right, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      exact Or.inl ⟨rfl, by dsimp only [s₁]; omega⟩
    have hs2_act : ((starRegularGraph n r).snapshot s₂.time).Adj s₂.src s₂.dst := by
      change if (r * (2 * j + 2)) % r = 0 then (starSimpleGraph n).Adj s₂.src s₂.dst else _
      rw [Nat.mul_mod_right, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      exact Or.inr ⟨rfl, by dsimp only [s₂]; omega⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (prev ++ [s₁, s₂]).IsChain _
      rw [List.isChain_append]
      refine ⟨hch, hpair_ch, fun a ha b hb => ?_⟩
      obtain ⟨ha_dst, ha_time⟩ := hlt a ha
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      refine ⟨Fin.ext ha_dst, Fin.mk_lt_mk.mpr ?_⟩
      rw [ha_time]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hr
    · intro s hs
      cases hprev : prev with
      | nil =>
        simp only [starMiddleSteps, prev, hprev, List.nil_append, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hs
        subst hs
        refine ⟨rfl, ?_⟩
        change 1 ≤ r * (2 * j + 1)
        nlinarith
      | cons a tl =>
        have hs' : s ∈ prev.head? := by
          simpa [starMiddleSteps, prev, hprev] using hs
        exact hhd s hs'
    · intro s hs
      change s ∈ (prev ++ [s₁, s₂]).getLast? at hs
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil s₁ [s₂])] at hs
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at hs
      subst hs
      exact ⟨rfl, rfl⟩
    · intro s hs
      change s ∈ prev ++ [s₁, s₂] at hs
      rw [List.mem_append, List.mem_cons, List.mem_singleton] at hs
      rcases hs with hp | rfl | rfl
      · exact hact s hp
      · exact hs1_act
      · exact hs2_act
    · intro k hk
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt_j
      · exact ⟨s₁, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
      · obtain ⟨s, hs, hds⟩ := hcov k hlt_j
        exact ⟨s, List.mem_append_left _ hs, hds⟩

/-- **Tightness witness**: `starRegularGraph n r` admits an exploring temporal walk from leaf `1`
of exact length `r * (2 * n - 5) + 1`. -/
theorem starRegularGraph_has_exploration {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    ∃ w : TemporalWalk (starRegularGraph n r) ⟨1, by omega⟩,
      w.Explores ∧ w.length = r * (2 * n - 5) + 1 := by
  let s_start : TemporalStep (Fin n) (r * (2 * n - 1)) :=
    ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, Nat.mul_pos hr (by omega)⟩⟩
  let s_end : TemporalStep (Fin n) (r * (2 * n - 1)) :=
    ⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, ⟨r * (2 * n - 5),
      Nat.mul_lt_mul_of_pos_left (by omega) hr⟩⟩
  set mid := starMiddleSteps n r hn hr (n - 3) (le_refl _)
  obtain ⟨hmid_ch, hmid_hd, hmid_lt, hmid_act, hmid_cov⟩ :=
    starMiddleSteps_spec n r hn hr (n - 3) (le_refl _)
  have hstart_act : ((starRegularGraph n r).snapshot s_start.time).Adj s_start.src s_start.dst := by
    change if 0 % r = 0 then (starSimpleGraph n).Adj s_start.src s_start.dst else
      (s_start.src.val = 0 ∧ s_start.dst.val = 1) ∨ (s_start.src.val = 1 ∧ s_start.dst.val = 0)
    simp [starSimpleGraph, s_start]
  have hend_act : ((starRegularGraph n r).snapshot s_end.time).Adj s_end.src s_end.dst := by
    change if (r * (2 * n - 5)) % r = 0 then (starSimpleGraph n).Adj s_end.src s_end.dst else _
    rw [Nat.mul_mod_right, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    exact Or.inl ⟨rfl, by dsimp only [s_end]; omega⟩
  have hmid_end_ch : (mid ++ [s_end]).IsChain (fun a b => a.dst = b.src ∧ a.time < b.time) := by
    rw [List.isChain_append]
    refine ⟨hmid_ch, List.isChain_singleton _, fun a ha b hb => ?_⟩
    obtain ⟨ha_dst, ha_time⟩ := hmid_lt a ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    refine ⟨Fin.ext ha_dst, Fin.mk_lt_mk.mpr ?_⟩
    rw [ha_time]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hr
  have hfull_ch : (s_start :: (mid ++ [s_end])).IsChain
      (fun a b => a.dst = b.src ∧ a.time < b.time) := by
    cases hmid : mid with
    | nil =>
      rw [List.nil_append, List.isChain_cons_cons]
      refine ⟨⟨rfl, Fin.mk_lt_mk.mpr ?_⟩, List.isChain_singleton _⟩
      exact Nat.mul_pos hr (by omega)
    | cons a tl =>
      rw [List.cons_append, List.isChain_cons_cons]
      have ha : a ∈ mid.head? := by simp [hmid]
      obtain ⟨ha_src, ha_time⟩ := hmid_hd a ha
      refine ⟨⟨Fin.ext ha_src.symm, ?_⟩, ?_⟩
      · change (0 : ℕ) < a.time.val; omega
      · simpa [hmid] using hmid_end_ch
  let w : TemporalWalk (starRegularGraph n r) ⟨1, by omega⟩ := {
    steps := s_start :: (mid ++ [s_end])
    chain := hfull_ch
    start_eq := fun (s : TemporalStep (Fin n) (r * (2 * n - 1)))
        (hs : s ∈ (s_start :: (mid ++ [s_end])).head?) => by
      rw [List.head?_cons, Option.mem_some_iff] at hs
      subst hs; rfl
    active := fun (s : TemporalStep (Fin n) (r * (2 * n - 1)))
        (hs : s ∈ s_start :: (mid ++ [s_end])) => by
      rw [List.mem_cons, List.mem_append, List.mem_singleton] at hs
      rcases hs with rfl | hm | rfl
      · exact hstart_act
      · exact hmid_act s hm
      · exact hend_act
  }
  refine ⟨w, ?_, ?_⟩
  · intro x
    by_cases hx0 : x.val = 0
    · right
      exact ⟨s_start, List.mem_cons_self .., Or.inr (Fin.ext hx0.symm)⟩
    · by_cases hx1 : x.val = 1
      · exact Or.inl (Fin.ext hx1)
      · by_cases hxlast : x.val = n - 1
        · right
          refine ⟨s_end, List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_singleton_self _)),
            Or.inr (Fin.ext hxlast.symm)⟩
        · right
          obtain ⟨s, hs, hds⟩ := hmid_cov (x.val - 2) (by omega)
          refine ⟨s, List.mem_cons_of_mem _ (List.mem_append_left _ hs), Or.inr (Fin.ext ?_)⟩
          omega
  · have hlast : (s_start :: (mid ++ [s_end])).getLast? = some s_end := by
      have : (s_start :: mid) ++ [s_end] = s_start :: (mid ++ [s_end]) := rfl
      rw [← this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil s_end [])]
      rfl
    exact w.length_eq_of_getLast?_eq_some hlast

/-- **Lower Bound Theorem (Section 3)**: For any regularity `r ≥ 1` and number of vertices `n ≥ 3`,
there exists a connected `r`-regular temporal graph `G` with nonempty snapshots and a starting
vertex `v` that is explorable in `r * (2 * n - 5) + 1` timesteps and cannot be explored in fewer
than `r * (2 * n - 5) + 1` timesteps. -/
theorem regular_lower_bound {r n : ℕ} (hr : 1 ≤ r) (hn : 3 ≤ n) :
    ∃ (G : TemporalGraph (Fin n)) (v : Fin n),
      G.HasNonemptySnapshots ∧
      G.underlyingGraph.Connected ∧
      G.IsRegular r ∧
      (∃ w : TemporalWalk G v, w.Explores ∧ w.length = r * (2 * n - 5) + 1) ∧
      ∀ w : TemporalWalk G v, w.Explores → r * (2 * n - 5) + 1 ≤ w.length :=
  ⟨starRegularGraph n r, ⟨1, by omega⟩,
    starRegularGraph_hasNonemptySnapshots hn hr,
    starRegularGraph_connected hn hr,
    starRegularGraph_isRegular hr,
    starRegularGraph_has_exploration hn hr,
    starRegularGraph_exploration_lower_bound hn hr⟩

/-- **Lower Bound Corollary (Section 3)**: For any frequency `f ≥ 1` and number of vertices
`n ≥ 3`, there exists a connected `f`-frequent temporal graph `G` with nonempty snapshots and a
starting vertex `v` requiring at least `f * (2 * n - 5) + 1` timesteps to explore (tightly). -/
theorem frequent_lower_bound {f n : ℕ} (hf : 1 ≤ f) (hn : 3 ≤ n) :
    ∃ (G : TemporalGraph (Fin n)) (v : Fin n),
      G.HasNonemptySnapshots ∧
      G.underlyingGraph.Connected ∧
      G.IsFrequent f ∧
      (∃ w : TemporalWalk G v, w.Explores ∧ w.length = f * (2 * n - 5) + 1) ∧
      ∀ w : TemporalWalk G v, w.Explores → f * (2 * n - 5) + 1 ≤ w.length := by
  obtain ⟨G, v, hne, hconn, hreg, htight, hlb⟩ := regular_lower_bound hf hn
  exact ⟨G, v, hne, hconn, hreg.isFrequent, htight, hlb⟩

/-! ### Non-Vacuity Witness for Section 3 Headline Theorems -/

/-- Joint non-degenerate witness on `Fin 4` (`n = 4`, `r = 2`, `T = 14`, connected, nonempty
snapshots) satisfying the hypotheses of `frequent_exploration`, `weakly_f_frequent_exploration`,
and `regular_exploration`. -/
theorem section3_hypotheses_nonvacuous :
    ∃ (G : TemporalGraph (Fin 4)) (T : SimpleGraph (Fin 4)),
      G.HasNonemptySnapshots ∧
      G.underlyingGraph.Connected ∧
      G.IsFrequencyMST T ∧
      G.IsRegular 2 ∧
      2 * T.edgeWeightSum G.edgeFrequency ≤ G.lifetime ∧
      2 * (2 * Fintype.card (Fin 4) - 3) ≤ G.lifetime := by
  let G := starRegularGraph 4 2
  have hconn : G.underlyingGraph.Connected := starRegularGraph_connected (by omega) (by omega)
  obtain ⟨T, hTmst⟩ := exists_frequencyMST G hconn
  have hreg : G.IsRegular 2 := starRegularGraph_isRegular (by omega)
  have hfreq : G.IsFrequent 2 := hreg.isFrequent
  have hwt : T.edgeWeightSum G.edgeFrequency ≤ 6 := by
    classical
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    have hcard : T.edgeFinset.card = 3 := by
      have hnc := hTmst.1.2.ncard_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← SimpleGraph.coe_edgeFinset,
        Set.ncard_coe_finset] at hnc
      omega
    calc
      ∑ e ∈ T.edgeFinset, G.edgeFrequency e
        ≤ ∑ _e ∈ T.edgeFinset, 2 := Finset.sum_le_sum fun e he =>
          hfreq e (SimpleGraph.edgeSet_mono hTmst.1.1 (SimpleGraph.mem_edgeFinset.mp he))
      _ = 6 := by simp [hcard]
  refine ⟨G, T, starRegularGraph_hasNonemptySnapshots (by omega) (by omega), hconn, hTmst, hreg,
    ?_, ?_⟩
  · change 2 * T.edgeWeightSum G.edgeFrequency ≤ 2 * (2 * 4 - 1)
    omega
  · change 2 * (2 * Fintype.card (Fin 4) - 3) ≤ 2 * (2 * 4 - 1)
    simp

end

end Papers.arxiv_2505_14046
