module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2505_11947.Level
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Constructive O(n + |E|) Tarjan DFS Bridge-Finding

Adjacency-list representation `SimpleAdjList` of a finite simple graph on `Fin n`, constructive
fuel-bounded Tarjan depth-first search (`tarjanBridges`) tracking discovery times `tin`, lowlink
values `low`, DFS parents, and explicit step counts, and proof of correctness and `O(n + |E|)`
complexity for `arXiv:2505.11947v1` (Appendix A.3).

## Main declarations

- `Papers.arxiv_2505_11947.SimpleAdjList`: adjacency-list representation on `Fin n`
- `Papers.arxiv_2505_11947.SimpleAdjList.sum_length_eq_two_mul_card_edgeFinset`:
  handshaking identity `∑ u : Fin n, (L.adj[u]).length = 2 * Γ.edgeFinset.card`
- `Papers.arxiv_2505_11947.TarjanDFSState`: mutable-style state for Tarjan DFS
- `Papers.arxiv_2505_11947.tarjanBridges`: constructive `O(n + |E|)` bridge-finding pass
- `Papers.arxiv_2505_11947.isTarjanBridge`: bridge predicate from `tin`, `low`, and `parent`
- `Papers.arxiv_2505_11947.isTarjanBridge_tarjanBridges_iff`: equivalence with `Γ.IsBridge`
- `Papers.arxiv_2505_11947.steps_tarjanBridges_le`: explicit `O(n + |E|)` step bound
-/

public section

namespace Papers.arxiv_2505_11947

open SimpleGraph Finset

/-! ### 1. Simple Graph Adjacency Lists and Handshaking -/

section AdjList

/-- Adjacency-list representation of a finite simple graph `Γ` on `Fin n`. -/
structure SimpleAdjList {n : ℕ} (Γ : SimpleGraph (Fin n)) where
  /-- List of neighbors of each vertex `u : Fin n`. -/
  adj : Vector (List (Fin n)) n
  /-- Each adjacency list has no duplicate entries. -/
  nodup : ∀ u : Fin n, (adj[u]).Nodup
  /-- Membership in `adj[u]` characterizes adjacency in `Γ`. -/
  mem_adj_iff : ∀ u v : Fin n, v ∈ adj[u] ↔ Γ.Adj u v

/-- The length of `L.adj[u]` equals the graph degree `Γ.degree u`. -/
theorem SimpleAdjList.length_adj_eq_degree {n : ℕ} {Γ : SimpleGraph (Fin n)} [DecidableRel Γ.Adj]
    (L : SimpleAdjList Γ) (u : Fin n) : (L.adj[u]).length = Γ.degree u := by
  rw [← List.toFinset_card_of_nodup (L.nodup u), ← Γ.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp only [List.mem_toFinset, mem_neighborFinset]
  exact L.mem_adj_iff u v

/-- Handshaking sum of adjacency-list lengths equals `2 * Γ.edgeFinset.card`. -/
theorem SimpleAdjList.sum_length_eq_two_mul_card_edgeFinset {n : ℕ} {Γ : SimpleGraph (Fin n)}
    [Fintype Γ.edgeSet] (L : SimpleAdjList Γ) :
    ∑ u : Fin n, (L.adj[u]).length = 2 * Γ.edgeFinset.card := by
  have hcl : ∑ u : Fin n, (L.adj[u]).length = 2 * Nat.card Γ.edgeSet := by
    classical
    have hdeg : ∑ u : Fin n, (L.adj[u]).length = ∑ u : Fin n, Γ.degree u :=
      Finset.sum_congr rfl fun u _ ↦ L.length_adj_eq_degree u
    rw [hdeg, sum_degrees_eq_twice_card_edges, @edgeFinset_card _ Γ Γ.fintypeEdgeSet]
    exact congrArg (2 * ·) (@Nat.card_eq_fintype_card _ Γ.fintypeEdgeSet).symm
  rw [hcl, edgeFinset_card, Nat.card_eq_fintype_card]

end AdjList

/-! ### 2. Constructive Tarjan DFS Algorithm -/

section Algorithm

/-- State maintained during Tarjan's DFS bridge-finding traversal on `n` vertices. -/
structure TarjanDFSState (n : ℕ) where
  /-- Whether each vertex has been discovered. -/
  visited : Vector Bool n
  /-- Whether each vertex has finished scanning its adjacency list. -/
  finished : Vector Bool n
  /-- Discovery timestamp of each vertex. -/
  tin : Vector ℕ n
  /-- Lowlink value of each vertex. -/
  low : Vector ℕ n
  /-- DFS tree parent of each vertex (`none` for DFS roots). -/
  parent : Vector (Option (Fin n)) n
  /-- Next available discovery timestamp. -/
  timer : ℕ
  /-- Cumulative work counter tracking vertex visits and adjacency scans. -/
  steps : ℕ

/-- Initial state before running Tarjan's DFS on `n` vertices. -/
def TarjanDFSState.init (n : ℕ) : TarjanDFSState n :=
  { visited := Vector.replicate n false, finished := Vector.replicate n false,
    tin := Vector.replicate n 0, low := Vector.replicate n 0,
    parent := Vector.replicate n none, timer := 0, steps := 0 }

/-- Definitional equation for `TarjanDFSState.init`. -/
lemma tarjanDFSState_init_def (n : ℕ) :
    TarjanDFSState.init n =
      ⟨Vector.replicate n false, Vector.replicate n false, Vector.replicate n 0,
        Vector.replicate n 0, Vector.replicate n none, 0, 0⟩ := by rfl

/-- Initial `visited` entries are `false`. -/
@[simp] theorem visited_init {n : ℕ} (i : ℕ) (hi : i < n) :
    (TarjanDFSState.init n).visited[i] = false := by simp [tarjanDFSState_init_def]

/-- Initial `finished` entries are `false`. -/
@[simp] theorem finished_init {n : ℕ} (i : ℕ) (hi : i < n) :
    (TarjanDFSState.init n).finished[i] = false := by simp [tarjanDFSState_init_def]

/-- Initial `parent` entries are `none`. -/
@[simp] theorem parent_init {n : ℕ} (i : ℕ) (hi : i < n) :
    (TarjanDFSState.init n).parent[i] = none := by simp [tarjanDFSState_init_def]

/-- Initial discovery `timer` is `0`. -/
@[simp] theorem timer_init (n : ℕ) : (TarjanDFSState.init n).timer = 0 := by rfl

/-- Initial work counter `steps` is `0`. -/
@[simp] theorem steps_init (n : ℕ) : (TarjanDFSState.init n).steps = 0 := by rfl

/-- Scan the adjacency list of `u` starting from DFS state `s`, calling `visit` on unvisited
neighbors. -/
private def tarjanScan {n : ℕ} (adj : Vector (List (Fin n)) n)
    (visit : Fin n → Option (Fin n) → TarjanDFSState n → TarjanDFSState n)
    (u : Fin n) : List (Fin n) → TarjanDFSState n → TarjanDFSState n
  | [], s => { s with finished := s.finished.set u.1 true }
  | v :: vs, s =>
    let sNext :=
      if !s.visited[v.1] then
        let sAfter := visit v (some u) s
        { sAfter with
          low := sAfter.low.set u.1 (min sAfter.low[u.1] sAfter.low[v.1])
          steps := sAfter.steps + 1 }
      else if some v != s.parent[u.1] then
        { s with
          low := s.low.set u.1 (min s.low[u.1] s.tin[v.1])
          steps := s.steps + 1 }
      else
        { s with steps := s.steps + 1 }
    tarjanScan adj visit u vs sNext

/-- Fuel-bounded recursive Tarjan DFS visit from vertex `u` with parent `p`. -/
def tarjanDFS {n : ℕ} (adj : Vector (List (Fin n)) n) :
    ℕ → Fin n → Option (Fin n) → TarjanDFSState n → TarjanDFSState n
  | 0, _, _, s => s
  | fuel + 1, u, p, s =>
    if s.visited[u.1] then s
    else
      let s₁ : TarjanDFSState n :=
        { visited := s.visited.set u.1 true, finished := s.finished,
          tin := s.tin.set u.1 s.timer, low := s.low.set u.1 s.timer,
          parent := s.parent.set u.1 p, timer := s.timer + 1, steps := s.steps + 1 }
      tarjanScan adj (tarjanDFS adj fuel) u adj[u.1] s₁

/-- Definitional equation for `tarjanDFS` at zero fuel. -/
@[simp] lemma tarjanDFS_zero {n : ℕ} (adj : Vector (List (Fin n)) n) (u : Fin n)
    (p : Option (Fin n)) (s : TarjanDFSState n) :
    tarjanDFS adj 0 u p s = s := by rfl

/-- Run Tarjan's DFS bridge-finding pass across all connected components of `adj`. -/
def tarjanBridges {n : ℕ} (adj : Vector (List (Fin n)) n) : TarjanDFSState n :=
  (List.finRange n).foldl
    (fun s u ↦
      let sStep := { s with steps := s.steps + 1 }
      if !sStep.visited[u.1] then tarjanDFS adj n u none sStep else sStep)
    (TarjanDFSState.init n)

/-- Definitional equation for `tarjanBridges`. -/
lemma tarjanBridges_def {n : ℕ} (adj : Vector (List (Fin n)) n) :
    tarjanBridges adj =
      (List.finRange n).foldl
        (fun s u ↦
          let sStep := { s with steps := s.steps + 1 }
          if !sStep.visited[u.1] then tarjanDFS adj n u none sStep else sStep)
        (TarjanDFSState.init n) := by rfl

/-- Bridge decision predicate on two endpoints `u` and `y` from the final `TarjanDFSState`. -/
def isTarjanBridge {n : ℕ} (s : TarjanDFSState n) (u y : Fin n) : Bool :=
  (s.parent[y.1] == some u && s.tin[u.1] < s.low[y.1]) ||
    (s.parent[u.1] == some y && s.tin[y.1] < s.low[u.1])

/-- Definitional equation for `isTarjanBridge`. -/
lemma isTarjanBridge_def {n : ℕ} (s : TarjanDFSState n) (u y : Fin n) :
    isTarjanBridge s u y =
      ((s.parent[y.1] == some u && s.tin[u.1] < s.low[y.1]) ||
        (s.parent[u.1] == some y && s.tin[y.1] < s.low[u.1])) := by rfl

/-- Boolean symmetry of `isTarjanBridge`. -/
theorem isTarjanBridge_symm {n : ℕ} (s : TarjanDFSState n) (u y : Fin n) :
    isTarjanBridge s u y = isTarjanBridge s y u := by
  simp only [isTarjanBridge_def, Bool.or_comm]

/-- Characterization of `isTarjanBridge s u y = true`. -/
@[simp, grind =] theorem isTarjanBridge_eq_true_iff {n : ℕ} (s : TarjanDFSState n) (u y : Fin n) :
    isTarjanBridge s u y = true ↔
      (s.parent[y.1] = some u ∧ s.tin[u.1] < s.low[y.1]) ∨
        (s.parent[u.1] = some y ∧ s.tin[y.1] < s.low[u.1]) := by
  simp [isTarjanBridge_def]

end Algorithm

/-! ### 3. Invariants, Correctness, and Complexity Bounds -/

section Verification

private lemma fin_val_ne {n : ℕ} {a b : Fin n} (h : a ≠ b) : b.1 ≠ a.1 :=
  fun he ↦ h (Fin.ext he.symm)

/-- Number of unvisited vertices in `s`. -/
private def unvisitedCount {n : ℕ} (s : TarjanDFSState n) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ !s.visited[v.1]).card

private lemma visited_eq_true_of_unvisitedCount_eq_zero {n : ℕ} {s : TarjanDFSState n}
    (h0 : unvisitedCount s = 0) (v : Fin n) : s.visited[v.1] = true := by
  have hmem : v ∉ Finset.univ.filter (fun w : Fin n ↦ !s.visited[w.1]) := by
    rw [Finset.card_eq_zero.mp h0]; simp
  simpa using hmem

private lemma unvisitedCount_mono {n : ℕ} {s₁ s₂ : TarjanDFSState n}
    (h : ∀ v : Fin n, s₁.visited[v.1] = true → s₂.visited[v.1] = true) :
    unvisitedCount s₂ ≤ unvisitedCount s₁ := by
  refine Finset.card_le_card fun v hv ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hv ⊢
  by_contra h1
  exact Bool.false_ne_true (hv.symm.trans (h v (Bool.eq_true_of_not_eq_false h1)))

private lemma unvisitedCount_set_true {n : ℕ} {s : TarjanDFSState n} {u : Fin n}
    (hu : s.visited[u.1] = false) :
    (Finset.univ.filter fun v : Fin n ↦ !(s.visited.set u.1 true)[v.1]).card + 1 =
      unvisitedCount s := by
  have hfilt : (Finset.univ.filter fun v : Fin n ↦ !(s.visited.set u.1 true)[v.1]) =
      (Finset.univ.filter fun v : Fin n ↦ !s.visited[v.1]).erase u := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Bool.not_eq_true']
    by_cases hv : v = u
    · subst hv; simp
    · simp [Vector.getElem_set_ne _ _ (fin_val_ne hv), hv]
  rw [hfilt, unvisitedCount]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp [hu]⟩)

/-- Reachability along DFS tree parent-to-child links (`parent[y.1] = some x`). -/
private def TreeReach {n : ℕ} (parent : Vector (Option (Fin n)) n) (a b : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y ↦ parent[y.1] = some x) a b

private lemma treeReach_single {n : ℕ} {p : Vector (Option (Fin n)) n} {a b : Fin n}
    (h : p[b.1] = some a) : TreeReach p a b :=
  Relation.ReflTransGen.single h

private lemma treeReach_mono {n : ℕ} {p₁ p₂ : Vector (Option (Fin n)) n}
    (hp : ∀ x y : Fin n, p₁[y.1] = some x → p₂[y.1] = some x)
    {a b : Fin n} (h : TreeReach p₁ a b) : TreeReach p₂ a b := by
  induction h with
  | refl => exact .refl
  | @tail _ _ _ hcd ih => exact ih.tail (hp _ _ hcd)

private lemma treeReach_tin_le {n : ℕ} {s : TarjanDFSState n}
    (hlt : ∀ v p : Fin n, s.parent[v.1] = some p → s.tin[p.1] < s.tin[v.1])
    {a b : Fin n} (h : TreeReach s.parent a b) : s.tin[a.1] ≤ s.tin[b.1] := by
  induction h with
  | refl => exact le_rfl
  | @tail c _ _ hcd ih => exact ih.trans (hlt _ c hcd).le

private lemma treeReach_reachable_deleteEdges_of_bounds {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {s : TarjanDFSState n}
    (hpar : ∀ v p : Fin n, s.parent[v.1] = some p → Γ.Adj p v ∧ s.tin[p.1] < s.tin[v.1])
    {a b u y : Fin n} (h : TreeReach s.parent a b) (huy : s.tin[u.1] < s.tin[y.1])
    (hb : s.tin[y.1] ≤ s.tin[a.1] ∨ s.tin[b.1] ≤ s.tin[u.1]) :
    (Γ.deleteEdges {s(u, y)}).Reachable a b := by
  induction h with
  | refl => exact .rfl
  | @tail c d hac hcd ih =>
    have hcd' := hpar d c hcd
    have hca : s.tin[a.1] ≤ s.tin[c.1] := treeReach_tin_le (fun v p hp ↦ (hpar v p hp).2) hac
    have hne : s(c, d) ≠ s(u, y) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have ih' : (Γ.deleteEdges {s(u, y)}).Reachable a c := by
      rcases hb with h1 | h2
      · exact ih (.inl h1)
      · exact ih (.inr (hcd'.2.le.trans h2))
    exact ih'.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hcd'.1, hne⟩))

private lemma treeReach_reachable_deleteEdges_of_ne_parent {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {s : TarjanDFSState n}
    (hpar : ∀ v p : Fin n, s.parent[v.1] = some p → Γ.Adj p v ∧ s.tin[p.1] < s.tin[v.1])
    {u y : Fin n} (h : TreeReach s.parent u y) (huy : s.tin[u.1] < s.tin[y.1])
    (hne_p : s.parent[y.1] ≠ some u) :
    (Γ.deleteEdges {s(u, y)}).Reachable u y := by
  have haux : ∀ {a b : Fin n}, TreeReach s.parent a b → s.tin[u.1] ≤ s.tin[a.1] →
      s.tin[b.1] ≤ s.tin[y.1] → (Γ.deleteEdges {s(u, y)}).Reachable a b := by
    intro a b hab ha hb
    induction hab with
    | refl => exact .rfl
    | @tail c d hac hcd ih =>
      have hcd' := hpar d c hcd
      have hca : s.tin[a.1] ≤ s.tin[c.1] :=
        treeReach_tin_le (fun v p hp ↦ (hpar v p hp).2) hac
      have hne : s(c, d) ≠ s(u, y) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne_p hcd
        · omega
      exact (ih (hcd'.2.le.trans hb)).trans (Adj.reachable (deleteEdges_adj.mpr ⟨hcd'.1, hne⟩))
  exact haux h le_rfl le_rfl

/-- Core structural and interval invariant maintained throughout Tarjan's DFS. -/
private structure BaseInv {n : ℕ} (Γ : SimpleGraph (Fin n))
    (s : TarjanDFSState n) (tout : Fin n → ℕ) : Prop where
  visited_tin_lt : ∀ v : Fin n, s.visited[v.1] = true → s.tin[v.1] < s.timer
  tin_inj : ∀ u v : Fin n, s.visited[u.1] = true → s.visited[v.1] = true →
    s.tin[u.1] = s.tin[v.1] → u = v
  not_visited_props : ∀ v : Fin n, s.visited[v.1] = false →
    s.finished[v.1] = false ∧ s.parent[v.1] = none
  parent_props : ∀ v p : Fin n, s.parent[v.1] = some p →
    s.visited[v.1] = true ∧ s.visited[p.1] = true ∧ Γ.Adj p v ∧ s.tin[p.1] < s.tin[v.1]
  finished_imp_visited : ∀ v : Fin n, s.finished[v.1] = true → s.visited[v.1] = true
  finished_child : ∀ v p : Fin n, s.finished[p.1] = true → s.parent[v.1] = some p →
    s.finished[v.1] = true
  low_le_tin : ∀ v : Fin n, s.visited[v.1] = true → s.low[v.1] ≤ s.tin[v.1]
  low_witness : ∀ v : Fin n, s.visited[v.1] = true →
    s.low[v.1] = s.tin[v.1] ∨
      ∃ w z : Fin n, TreeReach s.parent v w ∧ Γ.Adj w z ∧ some z ≠ s.parent[w.1] ∧
        s.visited[z.1] = true ∧ s.low[v.1] = s.tin[z.1]
  low_le_child : ∀ u v : Fin n, s.finished[u.1] = true → s.parent[v.1] = some u →
    s.low[u.1] ≤ s.low[v.1]
  low_le_back : ∀ u z : Fin n, s.finished[u.1] = true → Γ.Adj u z →
    some z ≠ s.parent[u.1] → s.low[u.1] ≤ s.tin[z.1]
  tout_bounds : ∀ v : Fin n, s.finished[v.1] = true → s.tin[v.1] < tout v ∧ tout v ≤ s.timer
  treeReach_iff_interval : ∀ v w : Fin n, s.finished[v.1] = true → s.visited[w.1] = true →
    (TreeReach s.parent v w ↔ s.tin[v.1] ≤ s.tin[w.1] ∧ s.tin[w.1] < tout v)
  finished_adj_lt_tout : ∀ v w : Fin n, s.finished[v.1] = true → Γ.Adj v w →
    s.visited[w.1] = true ∧ s.tin[w.1] < tout v
  tout_mono : ∀ a b : Fin n, s.finished[a.1] = true → s.finished[b.1] = true →
    TreeReach s.parent a b → tout b ≤ tout a

private lemma baseInv_init {n : ℕ} (Γ : SimpleGraph (Fin n)) :
    BaseInv Γ (TarjanDFSState.init n) (fun _ ↦ 0) :=
  ⟨fun _ hv ↦ by simp at hv, fun _ _ hu ↦ by simp at hu, fun _ _ ↦ by simp,
    fun _ _ hp ↦ by simp at hp, fun _ hv ↦ by simp at hv, fun _ _ hp ↦ by simp at hp,
    fun _ hv ↦ by simp at hv, fun _ hv ↦ by simp at hv, fun _ _ hu ↦ by simp at hu,
    fun _ _ hu ↦ by simp at hu, fun _ hv ↦ by simp at hv, fun _ _ hv ↦ by simp at hv,
    fun _ _ hv ↦ by simp at hv, fun _ _ ha ↦ by simp at ha⟩

private lemma baseInv_inc_steps {n : ℕ} {Γ : SimpleGraph (Fin n)} {s : TarjanDFSState n}
    {tout : Fin n → ℕ} (hb : BaseInv Γ s tout) (k : ℕ) :
    BaseInv Γ { s with steps := k } tout :=
  ⟨hb.1, hb.2, hb.3, hb.4, hb.5, hb.6, hb.7, hb.8, hb.9, hb.10, hb.11, hb.12, hb.13, hb.14⟩

/-- Frame relation recording preserved entries of visited vertices and timer monotonicity. -/
private structure DFSFrame {n : ℕ} (s₁ s₂ : TarjanDFSState n) : Prop where
  timer_le : s₁.timer ≤ s₂.timer
  preserve_visited : ∀ x : Fin n, s₁.visited[x.1] = true →
    s₂.visited[x.1] = true ∧ s₂.finished[x.1] = s₁.finished[x.1] ∧
      s₂.tin[x.1] = s₁.tin[x.1] ∧ s₂.low[x.1] = s₁.low[x.1] ∧
      s₂.parent[x.1] = s₁.parent[x.1]

private lemma dfsFrame_refl {n : ℕ} (s : TarjanDFSState n) : DFSFrame s s :=
  ⟨le_rfl, fun _ hx ↦ ⟨hx, rfl, rfl, rfl, rfl⟩⟩

private lemma baseInv_enter {n : ℕ} {Γ : SimpleGraph (Fin n)} {s : TarjanDFSState n}
    {tout : Fin n → ℕ} (hb : BaseInv Γ s tout) {u : Fin n} (hu : s.visited[u.1] = false)
    {p : Option (Fin n)}
    (hp : ∀ q : Fin n, p = some q →
      s.visited[q.1] = true ∧ s.finished[q.1] = false ∧ Γ.Adj q u ∧ s.tin[q.1] < s.timer) :
    BaseInv Γ
      { visited := s.visited.set u.1 true, finished := s.finished,
        tin := s.tin.set u.1 s.timer, low := s.low.set u.1 s.timer,
        parent := s.parent.set u.1 p, timer := s.timer + 1, steps := s.steps + 1 } tout := by
  let p₁ := s.parent.set u.1 p
  have hne_u : ∀ {v : Fin n}, s.visited[v.1] = true → u.1 ≠ v.1 := fun {v} hv h ↦ by
    rw [show v = u from Fin.ext h.symm, hu] at hv; cases hv
  have htr : ∀ a b : Fin n, TreeReach s.parent a b → TreeReach p₁ a b := fun a b hab ↦
    treeReach_mono (fun x y hxy ↦ by
      simpa [p₁, Vector.getElem_set_ne _ _ (hne_u (hb.parent_props y x hxy).1)] using hxy) hab
  have htr_back : ∀ {v w : Fin n}, s.finished[v.1] = true → TreeReach p₁ v w →
      TreeReach s.parent v w ∧ s.finished[w.1] = true := by
    intro v w hv htw
    induction htw with
    | refl => exact ⟨.refl, hv⟩
    | @tail c d _ hcd ih =>
      obtain ⟨htc', hc_fin⟩ := ih
      have hdu : d ≠ u := fun h ↦ by
        rw [h] at hcd
        simp only [p₁, Vector.getElem_set_self] at hcd
        exact absurd hc_fin (by simp [(hp c hcd).2.1])
      simp only [p₁, Vector.getElem_set_ne _ _ (fin_val_ne hdu)] at hcd
      exact ⟨htc'.tail hcd, hb.finished_child d c hc_fin hcd⟩
  refine
    { visited_tin_lt := fun v hv ↦ by
        by_cases hvu : v = u
        · rw [hvu]; simp
        · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hvu)] at hv ⊢
          exact (hb.visited_tin_lt v hv).trans (Nat.lt_succ_self _)
      tin_inj := fun a b ha_vis hb_vis heq ↦ by
        by_cases hau : a = u <;> by_cases hbu : b = u
        · exact hau.trans hbu.symm
        · rw [hau] at heq
          simp only [Vector.getElem_set_self,
            Vector.getElem_set_ne _ _ (fin_val_ne hbu)] at hb_vis heq
          exact absurd heq.symm (hb.visited_tin_lt b hb_vis).ne
        · rw [hbu] at heq
          simp only [Vector.getElem_set_self,
            Vector.getElem_set_ne _ _ (fin_val_ne hau)] at ha_vis heq
          exact absurd heq (hb.visited_tin_lt a ha_vis).ne
        · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hau),
            Vector.getElem_set_ne _ _ (fin_val_ne hbu)] at ha_vis hb_vis heq
          exact hb.tin_inj a b ha_vis hb_vis heq
      not_visited_props := fun v hv ↦ by
        by_cases hvu : v = u
        · rw [hvu] at hv; simp at hv
        · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hvu)] at hv ⊢
          exact hb.not_visited_props v hv
      parent_props := fun v q hq ↦ by
        by_cases hvu : v = u
        · rw [hvu] at hq ⊢
          simp only [Vector.getElem_set_self] at hq
          obtain ⟨hqv, _, hqu, hqt⟩ := hp q hq
          simp only [Vector.getElem_set_self, Vector.getElem_set_ne _ _ (hne_u hqv)]
          exact ⟨trivial, hqv, hqu, hqt⟩
        · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hvu)] at hq
          obtain ⟨hv, hqv, hqv_adj, hlt⟩ := hb.parent_props v q hq
          simp only [Vector.getElem_set_ne _ _ (fin_val_ne hvu),
            Vector.getElem_set_ne _ _ (hne_u hqv)]
          exact ⟨hv, hqv, hqv_adj, hlt⟩
      finished_imp_visited := fun v hv ↦ by
        have hv' := hb.finished_imp_visited v hv
        simpa [Vector.getElem_set_ne _ _ (hne_u hv')] using hv'
      finished_child := fun v q hq hvq ↦ by
        by_cases hvu : v = u
        · rw [hvu] at hvq; simp only [Vector.getElem_set_self] at hvq
          exact absurd hq (by simp [(hp q hvq).2.1])
        · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hvu)] at hvq
          exact hb.finished_child v q hq hvq
      low_le_tin := fun v hv ↦ by
        by_cases hvu : v = u
        · rw [hvu]; simp
        · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hvu)] at hv ⊢
          exact hb.low_le_tin v hv
      low_witness := fun v hv ↦ by
        by_cases hvu : v = u
        · rw [hvu]; simp
        · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hvu)] at hv ⊢
          rcases hb.low_witness v hv with heq | ⟨w, z, hw, hadj, hzp, hzvis, hlow⟩
          · exact .inl heq
          · have hwu : u.1 ≠ w.1 := hne_u (by
              cases hw with
              | refl => exact hv
              | @tail a _ _ haw => exact (hb.parent_props w a haw).1)
            have hzu := hne_u hzvis
            exact .inr ⟨w, z, htr v w hw, hadj,
              by simpa [Vector.getElem_set_ne _ _ hwu] using hzp,
              by simpa [Vector.getElem_set_ne _ _ hzu] using hzvis,
              by simpa [Vector.getElem_set_ne _ _ hzu] using hlow⟩
      low_le_child := fun a b ha_fin hba ↦ by
        have hna := hne_u (hb.finished_imp_visited a ha_fin)
        by_cases hbu : b = u
        · rw [hbu] at hba; simp only [Vector.getElem_set_self] at hba
          exact absurd ha_fin (by simp [(hp a hba).2.1])
        · simp only [Vector.getElem_set_ne _ _ hna,
            Vector.getElem_set_ne _ _ (fin_val_ne hbu)] at hba ⊢
          exact hb.low_le_child a b ha_fin hba
      low_le_back := fun a z ha_fin haz hzp ↦ by
        have hna := hne_u (hb.finished_imp_visited a ha_fin)
        have hnz := hne_u (hb.finished_adj_lt_tout a z ha_fin haz).1
        simp only [Vector.getElem_set_ne _ _ hna, Vector.getElem_set_ne _ _ hnz] at hzp ⊢
        exact hb.low_le_back a z ha_fin haz hzp
      tout_bounds := fun v hv ↦ by
        have hnv := hne_u (hb.finished_imp_visited v hv)
        have htb := hb.tout_bounds v hv
        simp only [Vector.getElem_set_ne _ _ hnv]
        exact ⟨htb.1, htb.2.trans (Nat.le_succ _)⟩
      treeReach_iff_interval := fun v w hv hw ↦ by
        have hnv := hne_u (hb.finished_imp_visited v hv)
        by_cases hwu : w = u
        · rw [hwu]; simp only [Vector.getElem_set_self]
          refine ⟨fun htw ↦ ?_, fun ⟨_, hlt⟩ ↦ ?_⟩
          · have := hb.finished_imp_visited u (htr_back hv htw).2
            rw [hu] at this; cases this
          · have := (hb.tout_bounds v hv).2; omega
        · have hnw := fin_val_ne hwu
          simp only [Vector.getElem_set_ne _ _ hnw] at hw
          simp only [Vector.getElem_set_ne _ _ hnv, Vector.getElem_set_ne _ _ hnw]
          exact ⟨fun htw ↦ (hb.treeReach_iff_interval v w hv hw).mp (htr_back hv htw).1,
            fun hbox ↦ htr v w ((hb.treeReach_iff_interval v w hv hw).mpr hbox)⟩
      finished_adj_lt_tout := fun v w hv hvw ↦ by
        obtain ⟨hw, hlt⟩ := hb.finished_adj_lt_tout v w hv hvw
        simp only [Vector.getElem_set_ne _ _ (hne_u hw)]
        exact ⟨hw, hlt⟩
      tout_mono := fun a b ha_fin hb_fin hab ↦
        hb.tout_mono a b ha_fin hb_fin (htr_back ha_fin hab).1 }

private lemma baseInv_set_low {n : ℕ} {Γ : SimpleGraph (Fin n)} {s : TarjanDFSState n}
    {tout : Fin n → ℕ} (hb : BaseInv Γ s tout) {u : Fin n} (hu_vis : s.visited[u.1] = true)
    (hu_fin : s.finished[u.1] = false) {newLow newSteps : ℕ} (hle : newLow ≤ s.low[u.1])
    (hwit : newLow = s.low[u.1] ∨
      ∃ w z : Fin n, TreeReach s.parent u w ∧ Γ.Adj w z ∧ some z ≠ s.parent[w.1] ∧
        s.visited[z.1] = true ∧ newLow = s.tin[z.1]) :
    BaseInv Γ { s with low := s.low.set u.1 newLow, steps := newSteps } tout :=
  { visited_tin_lt := hb.visited_tin_lt, tin_inj := hb.tin_inj,
    not_visited_props := hb.not_visited_props, parent_props := hb.parent_props,
    finished_imp_visited := hb.finished_imp_visited, finished_child := hb.finished_child,
    tout_bounds := hb.tout_bounds, treeReach_iff_interval := hb.treeReach_iff_interval,
    finished_adj_lt_tout := hb.finished_adj_lt_tout, tout_mono := hb.tout_mono
    low_le_tin := fun v hv ↦ by
      by_cases hvu : v = u
      · rw [hvu]; simp only [Vector.getElem_set_self]; exact hle.trans (hb.low_le_tin u hu_vis)
      · simpa [Vector.getElem_set_ne _ _ (fin_val_ne hvu)] using hb.low_le_tin v hv
    low_witness := fun v hv ↦ by
      by_cases hvu : v = u
      · rw [hvu]
        simp only [Vector.getElem_set_self]
        rcases hwit with heq | ⟨w, z, hw, hadj, hzp, hzvis, hlow⟩
        · rw [heq]; exact hb.low_witness u hu_vis
        · exact .inr ⟨w, z, hw, hadj, hzp, hzvis, hlow⟩
      · simpa [Vector.getElem_set_ne _ _ (fin_val_ne hvu)] using hb.low_witness v hv
    low_le_child := fun a b ha hba ↦ by
      have hau : a ≠ u := fun h ↦ by rw [h, hu_fin] at ha; cases ha
      have hbu : b ≠ u := fun h ↦ by
        have hbf := hb.finished_child b a ha hba
        rw [h, hu_fin] at hbf; cases hbf
      simpa [Vector.getElem_set_ne _ _ (fin_val_ne hau),
        Vector.getElem_set_ne _ _ (fin_val_ne hbu)] using hb.low_le_child a b ha hba
    low_le_back := fun a z ha haz hzp ↦ by
      have hau : a ≠ u := fun h ↦ by rw [h, hu_fin] at ha; cases ha
      simpa [Vector.getElem_set_ne _ _ (fin_val_ne hau)] using hb.low_le_back a z ha haz hzp }

private structure ScanInv {n : ℕ} {Γ : SimpleGraph (Fin n)} (L : SimpleAdjList Γ)
    (s₀ : TarjanDFSState n) (u : Fin n) (vs : List (Fin n)) (s : TarjanDFSState n)
    (tout : Fin n → ℕ) : Prop where
  base : BaseInv Γ s tout
  frame0 : ∀ x : Fin n, s₀.visited[x.1] = true →
    s.visited[x.1] = true ∧ s.finished[x.1] = s₀.finished[x.1] ∧
      s.tin[x.1] = s₀.tin[x.1] ∧ s.low[x.1] = s₀.low[x.1] ∧
      s.parent[x.1] = s₀.parent[x.1]
  timer0_le : s₀.timer ≤ s.timer
  visited_u : s.visited[u.1] = true
  finished_u : s.finished[u.1] = false
  tin_u : s.tin[u.1] = s₀.timer
  newly_visited : ∀ w : Fin n, s₀.visited[w.1] = false → s.visited[w.1] = true →
    s₀.timer ≤ s.tin[w.1] ∧ TreeReach s.parent u w ∧ (w = u ∨ s.finished[w.1] = true) ∧
      (∀ q : Fin n, w ≠ u → s.parent[w.1] = some q → s₀.visited[q.1] = false)
  children_u : ∀ x : Fin n, s.parent[x.1] = some u →
    s.finished[x.1] = true ∧ s.low[u.1] ≤ s.low[x.1]
  scanned_nbrs : ∀ w : Fin n, Γ.Adj u w → w ∉ vs →
    s.visited[w.1] = true ∧ (some w ≠ s.parent[u.1] → s.low[u.1] ≤ s.tin[w.1])

private lemma baseInv_finish {n : ℕ} {Γ : SimpleGraph (Fin n)} {L : SimpleAdjList Γ}
    {s₀ : TarjanDFSState n} {tout₀ : Fin n → ℕ} (hb₀ : BaseInv Γ s₀ tout₀)
    {u : Fin n} {s : TarjanDFSState n} {tout : Fin n → ℕ} (hs : ScanInv L s₀ u [] s tout) :
    BaseInv Γ { s with finished := s.finished.set u.1 true } (Function.update tout u s.timer) := by
  let hb := hs.base
  refine
    { visited_tin_lt := hb.visited_tin_lt
      tin_inj := hb.tin_inj
      not_visited_props := fun v hv ↦ by
        have hvu : v ≠ u := fun h ↦ by rw [h, hs.visited_u] at hv; cases hv
        simpa [Vector.getElem_set_ne _ _ (fin_val_ne hvu)] using hb.not_visited_props v hv
      parent_props := hb.parent_props
      finished_imp_visited := fun v hv ↦ by
        by_cases hvu : v = u
        · rw [hvu]; exact hs.visited_u
        · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hvu)] at hv
          exact hb.finished_imp_visited v hv
      finished_child := fun v q hq hvq ↦ by
        by_cases hvu : v = u
        · rw [hvu]; simp
        · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hvu)]
          by_cases hqu : q = u
          · rw [hqu] at hvq; exact (hs.children_u v hvq).1
          · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hqu)] at hq
            exact hb.finished_child v q hq hvq
      low_le_tin := hb.low_le_tin
      low_witness := hb.low_witness
      low_le_child := fun a b ha hba ↦ by
        by_cases hau : a = u
        · rw [hau] at hba ⊢; exact (hs.children_u b hba).2
        · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hau)] at ha
          exact hb.low_le_child a b ha hba
      low_le_back := fun a z ha haz hzp ↦ by
        by_cases hau : a = u
        · rw [hau] at haz hzp ⊢; exact (hs.scanned_nbrs z haz (by simp)).2 hzp
        · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hau)] at ha
          exact hb.low_le_back a z ha haz hzp
      tout_bounds := fun v hv ↦ by
        by_cases hvu : v = u
        · rw [hvu, Function.update_self, hs.tin_u]
          exact ⟨hs.tin_u ▸ hb.visited_tin_lt u hs.visited_u, le_rfl⟩
        · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hvu)] at hv
          rw [Function.update_of_ne hvu]
          exact hb.tout_bounds v hv
      treeReach_iff_interval := fun v w hv hw ↦ by
        by_cases hvu : v = u
        · rw [hvu, Function.update_self]
          refine ⟨fun htw ↦ ⟨treeReach_tin_le (fun a p hp ↦ (hb.parent_props a p hp).2.2.2) htw,
            hb.visited_tin_lt w hw⟩, fun ⟨hle, _⟩ ↦ ?_⟩
          have hw0 : s₀.visited[w.1] = false := by
            by_contra hw1
            have hw1t := Bool.eq_true_of_not_eq_false hw1
            have hlt := hb₀.visited_tin_lt w hw1t
            have hteq := (hs.frame0 w hw1t).2.2.1
            have htu := hs.tin_u
            dsimp only at hle
            omega
          exact (hs.newly_visited w hw0 hw).2.1
        · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hvu)] at hv
          rw [Function.update_of_ne hvu]
          exact hb.treeReach_iff_interval v w hv hw
      finished_adj_lt_tout := fun v w hv hvw ↦ by
        by_cases hvu : v = u
        · rw [hvu, Function.update_self]
          have hwv := (hs.scanned_nbrs w (hvu ▸ hvw) (by simp)).1
          exact ⟨hwv, hb.visited_tin_lt w hwv⟩
        · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hvu)] at hv
          rw [Function.update_of_ne hvu]
          exact hb.finished_adj_lt_tout v w hv hvw
      tout_mono := fun a b ha_fin hb_fin hab ↦ by
        by_cases hau : a = u <;> by_cases hbu : b = u
        · rw [hau, hbu]
        · rw [hau, Function.update_self, Function.update_of_ne hbu]
          simp only [Vector.getElem_set_ne _ _ (fin_val_ne hbu)] at hb_fin
          exact (hb.tout_bounds b hb_fin).2
        · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hau)] at ha_fin
          have hfin_tr : ∀ x y : Fin n, TreeReach s.parent x y →
              s.finished[x.1] = true → s.finished[y.1] = true := by
            intro x y hxy hx
            induction hxy with
            | refl => exact hx
            | @tail c d _ hcd ih => exact hb.finished_child d c ih hcd
          have hfin_u := hfin_tr a b hab ha_fin
          rw [hbu, hs.finished_u] at hfin_u
          cases hfin_u
        · simp only [Vector.getElem_set_ne _ _ (fin_val_ne hau),
            Vector.getElem_set_ne _ _ (fin_val_ne hbu)] at ha_fin hb_fin
          rw [Function.update_of_ne hau, Function.update_of_ne hbu]
          exact hb.tout_mono a b ha_fin hb_fin hab }

private def VisitSpec {n : ℕ} {Γ : SimpleGraph (Fin n)} (L : SimpleAdjList Γ) (fuel : ℕ)
    (visit : Fin n → Option (Fin n) → TarjanDFSState n → TarjanDFSState n) : Prop :=
  ∀ (u : Fin n) (p : Option (Fin n)) (s : TarjanDFSState n) (tout : Fin n → ℕ),
    BaseInv Γ s tout → unvisitedCount s ≤ fuel →
    (∀ q : Fin n, p = some q →
      s.visited[q.1] = true ∧ s.finished[q.1] = false ∧ Γ.Adj q u ∧ s.tin[q.1] < s.timer) →
    let s' := visit u p s
    DFSFrame s s' ∧
    (∀ w : Fin n, s.visited[w.1] = false → s'.visited[w.1] = true →
      s.timer ≤ s'.tin[w.1] ∧ TreeReach s'.parent u w ∧ s'.finished[w.1] = true ∧
        (∀ q : Fin n, w ≠ u → s'.parent[w.1] = some q → s.visited[q.1] = false)) ∧
    (s.visited[u.1] = false →
      s'.visited[u.1] = true ∧ s'.finished[u.1] = true ∧
        s'.parent[u.1] = p ∧ s'.tin[u.1] = s.timer) ∧
    (∃ tout', BaseInv Γ s' tout') ∧
    s'.steps = s.steps + ∑ w : Fin n,
      if !s.visited[w.1] && s'.visited[w.1] then 1 + (L.adj[w.1]).length else 0

private lemma indicator_sum_split {n : ℕ} {s₁ s₂ s₃ : TarjanDFSState n}
    (h₁₂ : ∀ w : Fin n, s₁.visited[w.1] = true → s₂.visited[w.1] = true)
    (h₂₃ : ∀ w : Fin n, s₂.visited[w.1] = true → s₃.visited[w.1] = true) (f : Fin n → ℕ) :
    (∑ w : Fin n, if !s₁.visited[w.1] && s₂.visited[w.1] then f w else 0) +
      (∑ w : Fin n, if !s₂.visited[w.1] && s₃.visited[w.1] then f w else 0) =
    ∑ w : Fin n, if !s₁.visited[w.1] && s₃.visited[w.1] then f w else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  cases h1 : s₁.visited[w.1] <;> cases h2 : s₂.visited[w.1] <;> cases h3 : s₃.visited[w.1]
  all_goals first | (simp; done) | exact absurd (h₂₃ w h2) (by simp [h3]) |
    exact absurd (h₁₂ w h1) (by simp [h2])

private lemma tarjanScan_spec {n : ℕ} {Γ : SimpleGraph (Fin n)} (L : SimpleAdjList Γ)
    {fuel : ℕ} {visit : Fin n → Option (Fin n) → TarjanDFSState n → TarjanDFSState n}
    (hvisit : VisitSpec L fuel visit) {s₀ : TarjanDFSState n} {tout₀ : Fin n → ℕ}
    (hb₀ : BaseInv Γ s₀ tout₀) {u : Fin n} (hu0 : s₀.visited[u.1] = false)
    (vs : List (Fin n)) (hvs : ∀ w ∈ vs, Γ.Adj u w) (s : TarjanDFSState n) (tout : Fin n → ℕ)
    (hinv : ScanInv L s₀ u vs s tout) (hfuel : unvisitedCount s ≤ fuel) :
    let s' := tarjanScan L.adj visit u vs s
    DFSFrame s₀ s' ∧
    (∀ x : Fin n, s.visited[x.1] = true → s'.visited[x.1] = true) ∧
    (∀ w : Fin n, s₀.visited[w.1] = false → s'.visited[w.1] = true →
      s₀.timer ≤ s'.tin[w.1] ∧ TreeReach s'.parent u w ∧ s'.finished[w.1] = true ∧
        (∀ q : Fin n, w ≠ u → s'.parent[w.1] = some q → s₀.visited[q.1] = false)) ∧
    (s'.visited[u.1] = true ∧ s'.finished[u.1] = true ∧
      s'.parent[u.1] = s.parent[u.1] ∧ s'.tin[u.1] = s₀.timer) ∧
    (∃ tout', BaseInv Γ s' tout') ∧
    s'.steps = s.steps + vs.length + ∑ w : Fin n,
      if !s.visited[w.1] && s'.visited[w.1] then 1 + (L.adj[w.1]).length else 0 := by
  induction vs generalizing s tout with
  | nil =>
    refine ⟨⟨hinv.timer0_le, fun x hx ↦ ?_⟩, fun x hx ↦ hx, fun w hw0 hw' ↦ ?_, ?_,
      ⟨Function.update tout u s.timer, baseInv_finish hb₀ hinv⟩, by simp [tarjanScan]⟩
    · have hxu : x ≠ u := fun h ↦ by rw [h, hu0] at hx; cases hx
      simpa [tarjanScan, Vector.getElem_set_ne _ _ (fin_val_ne hxu)] using hinv.frame0 x hx
    · have hnw := hinv.newly_visited w hw0 (by simpa [tarjanScan] using hw')
      refine ⟨hnw.1, hnw.2.1, ?_, hnw.2.2.2⟩
      by_cases hwu : w = u
      · simp [tarjanScan, hwu]
      · simpa [tarjanScan, Vector.getElem_set_ne _ _ (fin_val_ne hwu)] using
          hnw.2.2.1.resolve_left hwu
    · refine ⟨hinv.visited_u, by simp [tarjanScan], rfl, hinv.tin_u⟩
  | @cons v vs ih =>
    have huv : Γ.Adj u v := hvs v (by simp)
    have hvs' : ∀ w ∈ vs, Γ.Adj u w := fun w hw ↦ hvs w (by simp [hw])
    by_cases hv : s.visited[v.1] = false
    · let sAfter := visit v (some u) s
      have hspec := hvisit v (some u) s tout hinv.base hfuel fun q hq ↦ by
        rw [Option.some.inj hq.symm]
        exact ⟨hinv.visited_u, hinv.finished_u, huv, hinv.base.visited_tin_lt u hinv.visited_u⟩
      rcases hspec with ⟨hframe_a, hnew_a, hv_a, ⟨toutAfter, hb_a⟩, hsteps_a⟩
      have hvu_ne : v ≠ u := fun h ↦ by rw [h, hinv.visited_u] at hv; cases hv
      have hv_props := hv_a hv
      have hu_frame := hframe_a.preserve_visited u hinv.visited_u
      let newLow := min sAfter.low[u.1] sAfter.low[v.1]
      let sNext : TarjanDFSState n :=
        { sAfter with low := sAfter.low.set u.1 newLow, steps := sAfter.steps + 1 }
      have hle_low : newLow ≤ sAfter.low[u.1] := Nat.min_le_left _ _
      have hwit_low : newLow = sAfter.low[u.1] ∨
          ∃ w z : Fin n, TreeReach sAfter.parent u w ∧ Γ.Adj w z ∧
            some z ≠ sAfter.parent[w.1] ∧ sAfter.visited[z.1] = true ∧
            newLow = sAfter.tin[z.1] := by
        by_cases hmin : sAfter.low[u.1] ≤ sAfter.low[v.1]
        · exact .inl (Nat.min_eq_left hmin)
        · have hlt : sAfter.low[v.1] < sAfter.low[u.1] := Nat.lt_of_not_le hmin
          have hv_tin := (hb_a.parent_props v u hv_props.2.2.1).2.2.2
          have hle_u := hb_a.low_le_tin u hu_frame.1
          rcases hb_a.low_witness v hv_props.1 with hveq | ⟨w, z, hw, hadj, hzp, hzvis, hlow⟩
          · dsimp only [sAfter] at hlt hveq hv_tin hle_u; omega
          · exact .inr ⟨w, z, (treeReach_single hv_props.2.2.1).trans hw, hadj, hzp,
              hzvis, (Nat.min_eq_right hlt.le).trans hlow⟩
      have hb_next : BaseInv Γ sNext toutAfter :=
        baseInv_set_low hb_a hu_frame.1 (hu_frame.2.1.trans hinv.finished_u) hle_low hwit_low
      have hscan_next : ScanInv L s₀ u vs sNext toutAfter :=
        { base := hb_next
          frame0 := fun x hx ↦ by
            have hx_s := hinv.frame0 x hx
            have hx_a := hframe_a.preserve_visited x hx_s.1
            have hxu : x ≠ u := fun h ↦ by rw [h, hu0] at hx; cases hx
            simp only [sNext, Vector.getElem_set_ne _ _ (fin_val_ne hxu)]
            exact ⟨hx_a.1, hx_a.2.1.trans hx_s.2.1, hx_a.2.2.1.trans hx_s.2.2.1,
              hx_a.2.2.2.1.trans hx_s.2.2.2.1, hx_a.2.2.2.2.trans hx_s.2.2.2.2⟩
          timer0_le := hinv.timer0_le.trans hframe_a.timer_le, visited_u := hu_frame.1,
          finished_u := hu_frame.2.1.trans hinv.finished_u,
          tin_u := hu_frame.2.2.1.trans hinv.tin_u
          newly_visited := fun w hw0 hw_vis ↦ by
            by_cases hws : s.visited[w.1] = true
            · have hnw := hinv.newly_visited w hw0 hws
              have hw_a := hframe_a.preserve_visited w hws
              refine ⟨hw_a.2.2.1.symm ▸ hnw.1, ?_, hnw.2.2.1.imp id fun h ↦ hw_a.2.1.trans h,
                fun q hwu hq ↦ hnw.2.2.2 q hwu (hw_a.2.2.2.2 ▸ hq)⟩
              exact treeReach_mono (fun a b hab ↦
                (hframe_a.preserve_visited b (hinv.base.parent_props b a hab).1).2.2.2.2.trans
                  hab) hnw.2.1
            · have hna := hnew_a w (Bool.eq_false_iff.mpr hws) hw_vis
              refine ⟨hinv.timer0_le.trans hna.1,
                (treeReach_single hv_props.2.2.1).trans hna.2.1, .inr hna.2.2.1,
                fun q _ hq ↦ ?_⟩
              by_cases hwv : w = v
              · rw [hwv, hv_props.2.2.1] at hq
                rw [Option.some.inj hq.symm]; exact hu0
              · have hqs := hna.2.2.2 q hwv hq
                by_contra hq0
                rw [(hinv.frame0 q (Bool.eq_true_of_not_eq_false hq0)).1] at hqs
                cases hqs
          children_u := fun x hx ↦ by
            by_cases hxs : s.visited[x.1] = true
            · have hx_a := hframe_a.preserve_visited x hxs
              have hch := hinv.children_u x (hx_a.2.2.2.2 ▸ hx)
              have hxu : x ≠ u := fun h ↦ by
                rw [h] at hch; exact absurd hch.1 (by simp [hinv.finished_u])
              simp only [sNext, Vector.getElem_set_ne _ _ (fin_val_ne hxu),
                Vector.getElem_set_self]
              exact ⟨hx_a.2.1.trans hch.1, hle_low.trans (hu_frame.2.2.2.1.symm ▸ hch.2 |>.trans
                hx_a.2.2.2.1.symm.le)⟩
            · have hx_a_vis : sAfter.visited[x.1] = true := (hb_a.parent_props x u hx).1
              by_cases hxv : x = v
              · rw [hxv]
                simp only [sNext, Vector.getElem_set_ne _ _ (fin_val_ne hvu_ne),
                  Vector.getElem_set_self]
                exact ⟨hv_props.2.1, Nat.min_le_right _ _⟩
              · have hu_f := (hnew_a x (Bool.eq_false_iff.mpr hxs) hx_a_vis).2.2.2 u hxv hx
                rw [hinv.visited_u] at hu_f; cases hu_f
          scanned_nbrs := fun w haw hw_not ↦ by
            by_cases hwv : w = v
            · rw [hwv]; refine ⟨hv_props.1, fun _ ↦ ?_⟩
              simp only [sNext, Vector.getElem_set_self]
              exact (Nat.min_le_right _ _).trans (hb_a.low_le_tin v hv_props.1)
            · have hsn := hinv.scanned_nbrs w haw (by simp [hwv, hw_not])
              have hw_a := hframe_a.preserve_visited w hsn.1
              refine ⟨hw_a.1, fun hwp ↦ ?_⟩
              simp only [sNext, Vector.getElem_set_self]
              exact hle_low.trans ((hu_frame.2.2.2.1.symm ▸ hsn.2 (hu_frame.2.2.2.2 ▸ hwp)).trans
                hw_a.2.2.1.symm.le) }
      have hfuel' : unvisitedCount sNext ≤ fuel :=
        (unvisitedCount_mono fun x hx ↦ (hframe_a.preserve_visited x hx).1).trans hfuel
      rcases ih hvs' sNext toutAfter hscan_next hfuel' with
        ⟨hframe_f, hvis_f, hnew_f, hu_f, ⟨tout_f, hb_f⟩, hsteps_f⟩
      have hscan_eq : tarjanScan L.adj visit u (v :: vs) s =
          tarjanScan L.adj visit u vs sNext := by
        simp [tarjanScan, hv, sAfter, sNext, newLow]
      rw [hscan_eq]
      refine ⟨hframe_f, fun x hx ↦ hvis_f x (hframe_a.preserve_visited x hx).1, hnew_f,
        ⟨hu_f.1, hu_f.2.1, hu_f.2.2.1.trans hu_frame.2.2.2.2, hu_f.2.2.2⟩, ⟨tout_f, hb_f⟩, ?_⟩
      rw [hsteps_f, show sNext.steps = sAfter.steps + 1 from rfl, hsteps_a]
      have hsplit := indicator_sum_split (s₁ := s) (s₂ := sAfter)
        (s₃ := tarjanScan L.adj visit u vs sNext)
        (fun x hx ↦ (hframe_a.preserve_visited x hx).1) hvis_f
        (fun w ↦ 1 + (L.adj[w.1]).length)
      rw [show sNext.visited = sAfter.visited from rfl]; simp only [List.length_cons]; omega
    · have hv_true : s.visited[v.1] = true := Bool.eq_true_of_not_eq_false hv
      by_cases hback : some v = s.parent[u.1]
      · let sNext : TarjanDFSState n := { s with steps := s.steps + 1 }
        have hscan_next : ScanInv L s₀ u vs sNext tout :=
          { base := baseInv_inc_steps hinv.base (s.steps + 1), frame0 := hinv.frame0,
            timer0_le := hinv.timer0_le, visited_u := hinv.visited_u,
            finished_u := hinv.finished_u, tin_u := hinv.tin_u,
            newly_visited := hinv.newly_visited, children_u := hinv.children_u,
            scanned_nbrs := fun w haw hw_not ↦ by
              by_cases hwv : w = v
              · rw [hwv]; exact ⟨hv_true, fun hne ↦ (hne hback).elim⟩
              · exact hinv.scanned_nbrs w haw (by simp [hwv, hw_not]) }
        rcases ih hvs' sNext tout hscan_next hfuel with
          ⟨hframe_f, hvis_f, hnew_f, hu_f, ⟨tout_f, hb_f⟩, hsteps_f⟩
        have hscan_eq : tarjanScan L.adj visit u (v :: vs) s =
            tarjanScan L.adj visit u vs sNext := by
          simp [tarjanScan, hv_true, hback, sNext]
        rw [hscan_eq]
        refine ⟨hframe_f, hvis_f, hnew_f, hu_f, ⟨tout_f, hb_f⟩, ?_⟩
        rw [hsteps_f, show sNext.steps = s.steps + 1 from rfl]
        rw [show sNext.visited = s.visited from rfl]; simp only [List.length_cons]; omega
      · let newLow := min s.low[u.1] s.tin[v.1]
        let sNext : TarjanDFSState n :=
          { s with low := s.low.set u.1 newLow, steps := s.steps + 1 }
        have hle_low : newLow ≤ s.low[u.1] := Nat.min_le_left _ _
        have hwit_low : newLow = s.low[u.1] ∨
            ∃ w z : Fin n, TreeReach s.parent u w ∧ Γ.Adj w z ∧ some z ≠ s.parent[w.1] ∧
              s.visited[z.1] = true ∧ newLow = s.tin[z.1] := by
          by_cases hmin : s.low[u.1] ≤ s.tin[v.1]
          · exact .inl (Nat.min_eq_left hmin)
          · exact .inr ⟨u, v, .refl, huv, hback, hv_true, Nat.min_eq_right (Nat.le_of_not_le hmin)⟩
        have hb_next : BaseInv Γ sNext tout :=
          baseInv_set_low hinv.base hinv.visited_u hinv.finished_u hle_low hwit_low
        have hscan_next : ScanInv L s₀ u vs sNext tout :=
          { base := hb_next
            frame0 := fun x hx ↦ by
              have hxu : x ≠ u := fun h ↦ by rw [h, hu0] at hx; cases hx
              simpa [sNext, Vector.getElem_set_ne _ _ (fin_val_ne hxu)] using hinv.frame0 x hx
            timer0_le := hinv.timer0_le, visited_u := hinv.visited_u,
            finished_u := hinv.finished_u, tin_u := hinv.tin_u,
            newly_visited := hinv.newly_visited
            children_u := fun x hx ↦ by
              have hch := hinv.children_u x hx
              have hxu : x ≠ u := fun h ↦ by
                rw [h] at hch; exact absurd hch.1 (by simp [hinv.finished_u])
              simp only [sNext, Vector.getElem_set_ne _ _ (fin_val_ne hxu),
                Vector.getElem_set_self]
              exact ⟨hch.1, hle_low.trans hch.2⟩
            scanned_nbrs := fun w haw hw_not ↦ by
              by_cases hwv : w = v
              · rw [hwv]; refine ⟨hv_true, fun _ ↦ ?_⟩
                simp only [sNext, Vector.getElem_set_self]; exact Nat.min_le_right _ _
              · have hsn := hinv.scanned_nbrs w haw (by simp [hwv, hw_not])
                refine ⟨hsn.1, fun hwp ↦ ?_⟩
                simp only [sNext, Vector.getElem_set_self]; exact hle_low.trans (hsn.2 hwp) }
        rcases ih hvs' sNext tout hscan_next hfuel with
          ⟨hframe_f, hvis_f, hnew_f, hu_f, ⟨tout_f, hb_f⟩, hsteps_f⟩
        have hscan_eq : tarjanScan L.adj visit u (v :: vs) s =
            tarjanScan L.adj visit u vs sNext := by
          simp [tarjanScan, hv_true, hback, sNext, newLow]
        rw [hscan_eq]
        refine ⟨hframe_f, hvis_f, hnew_f, hu_f, ⟨tout_f, hb_f⟩, ?_⟩
        rw [hsteps_f, show sNext.steps = s.steps + 1 from rfl]
        rw [show sNext.visited = s.visited from rfl]; simp only [List.length_cons]; omega

private lemma tarjanDFS_spec {n : ℕ} {Γ : SimpleGraph (Fin n)} (L : SimpleAdjList Γ)
    (fuel : ℕ) : VisitSpec L fuel (tarjanDFS L.adj fuel) := by
  induction fuel with
  | zero =>
    intro u p s tout hb hfuel _
    have hvis := visited_eq_true_of_unvisitedCount_eq_zero (Nat.eq_zero_of_le_zero hfuel)
    refine ⟨dfsFrame_refl s, fun w hw0 hw1 ↦ absurd hw1 (by simp [hw0]),
      fun hu0 ↦ absurd (hvis u) (by simp [hu0]), ⟨tout, hb⟩, ?_⟩
    simp [hvis]
  | succ fuel ih =>
    intro u p s tout hb hfuel hp
    by_cases hu : s.visited[u.1] = true
    · have hdfs : tarjanDFS L.adj (fuel + 1) u p s = s := by simp [tarjanDFS, hu]
      rw [hdfs]
      refine ⟨dfsFrame_refl s, fun w hw0 hw1 ↦ by simp [hw0] at hw1,
        fun hu0 ↦ by simp [hu] at hu0, ⟨tout, hb⟩, by simp⟩
    · have hu_false : s.visited[u.1] = false := Bool.eq_false_iff.mpr hu
      let s₁ : TarjanDFSState n :=
        { visited := s.visited.set u.1 true, finished := s.finished,
          tin := s.tin.set u.1 s.timer, low := s.low.set u.1 s.timer,
          parent := s.parent.set u.1 p, timer := s.timer + 1, steps := s.steps + 1 }
      have hne_u : ∀ {v : Fin n}, s.visited[v.1] = true → u.1 ≠ v.1 := fun {v} hv h ↦ by
        rw [show v = u from Fin.ext h.symm, hu_false] at hv; cases hv
      have hscan₁ : ScanInv L s u (L.adj[u.1]) s₁ tout :=
        { base := baseInv_enter hb hu_false hp
          frame0 := fun x hx ↦ by simp [s₁, Vector.getElem_set_ne _ _ (hne_u hx), hx]
          timer0_le := Nat.le_succ _
          visited_u := by simp [s₁]
          finished_u := (hb.not_visited_props u hu_false).1
          tin_u := by simp [s₁]
          newly_visited := fun w hw0 hw₁ ↦ by
            have hwu : w = u := by
              by_contra hne
              simp only [s₁, Vector.getElem_set_ne _ _ (fin_val_ne hne)] at hw₁
              rw [hw₁] at hw0; cases hw0
            rw [hwu]
            exact ⟨by simp [s₁], .refl, .inl rfl, fun _ hne _ ↦ (hne rfl).elim⟩
          children_u := fun x hx ↦ by
            by_cases hxu : x = u
            · rw [hxu] at hx; simp only [s₁, Vector.getElem_set_self] at hx
              have := (hp u hx).1; rw [hu_false] at this; cases this
            · simp only [s₁, Vector.getElem_set_ne _ _ (fin_val_ne hxu)] at hx
              have := (hb.parent_props x u hx).2.1; rw [hu_false] at this; cases this
          scanned_nbrs := fun w haw hw_not ↦ absurd ((L.mem_adj_iff u w).mpr haw) hw_not }
      have hfuel₁ : unvisitedCount s₁ ≤ fuel := by
        have huc := unvisitedCount_set_true hu_false
        change unvisitedCount s₁ + 1 = unvisitedCount s at huc
        omega
      have hvs : ∀ w ∈ L.adj[u.1], Γ.Adj u w := fun w hw ↦ (L.mem_adj_iff u w).mp hw
      rcases tarjanScan_spec L ih hb hu_false (L.adj[u.1]) hvs s₁ tout hscan₁ hfuel₁ with
        ⟨hframe_f, hvis_f, hnew_f, hu_f, ⟨tout_f, hb_f⟩, hsteps_f⟩
      have hdfs_eq : tarjanDFS L.adj (fuel + 1) u p s =
          tarjanScan L.adj (tarjanDFS L.adj fuel) u L.adj[u.1] s₁ := by
        simp [tarjanDFS, hu_false, s₁]
      rw [hdfs_eq]
      refine ⟨hframe_f, hnew_f, fun _ ↦ ⟨hu_f.1, hu_f.2.1, hu_f.2.2.1.trans (by simp [s₁]),
        hu_f.2.2.2⟩, ⟨tout_f, hb_f⟩, ?_⟩
      rw [hsteps_f, show s₁.steps = s.steps + 1 from rfl]
      have hsplit := indicator_sum_split (s₁ := s) (s₂ := s₁)
        (s₃ := tarjanScan L.adj (tarjanDFS L.adj fuel) u L.adj[u.1] s₁)
        (fun x hx ↦ by simp [s₁, Vector.getElem_set_ne _ _ (hne_u hx), hx])
        hvis_f (fun w ↦ 1 + (L.adj[w.1]).length)
      have hsum_s₁ : (∑ w : Fin n,
          if !s.visited[w.1] && s₁.visited[w.1] then 1 + (L.adj[w.1]).length else 0) =
          1 + (L.adj[u.1]).length := by
        have hsingle : ∀ w : Fin n,
            (if !s.visited[w.1] && s₁.visited[w.1] then 1 + (L.adj[w.1]).length else 0) =
            if w = u then 1 + (L.adj[u.1]).length else 0 := fun w ↦ by
          by_cases hwu : w = u
          · subst hwu; simp [s₁, hu_false]
          · simp [s₁, Vector.getElem_set_ne _ _ (fin_val_ne hwu), hwu]
        simp_rw [hsingle]; simp
      rw [← hsplit, hsum_s₁]
      omega

private lemma tarjanBridges_spec {n : ℕ} {Γ : SimpleGraph (Fin n)} (L : SimpleAdjList Γ) :
    let s := tarjanBridges L.adj
    (∀ v : Fin n, s.visited[v.1] = true) ∧
    (∀ v : Fin n, s.finished[v.1] = true) ∧
    (∃ tout, BaseInv Γ s tout) ∧
    s.steps = 2 * n + ∑ u : Fin n, (L.adj[u]).length := by
  let step : TarjanDFSState n → Fin n → TarjanDFSState n := fun s u ↦
    let sStep := { s with steps := s.steps + 1 }
    if !sStep.visited[u.1] then tarjanDFS L.adj n u none sStep else sStep
  have hfold : ∀ (us : List (Fin n)) (s : TarjanDFSState n) (tout : Fin n → ℕ),
      BaseInv Γ s tout →
      (∀ v : Fin n, s.visited[v.1] = true → s.finished[v.1] = true) →
      let s' := us.foldl step s
      (∀ v : Fin n, s.visited[v.1] = true → s'.visited[v.1] = true) ∧
      (∀ v ∈ us, s'.visited[v.1] = true) ∧
      (∀ v : Fin n, s'.visited[v.1] = true → s'.finished[v.1] = true) ∧
      (∃ tout', BaseInv Γ s' tout') ∧
      s'.steps = s.steps + us.length + ∑ w : Fin n,
        if !s.visited[w.1] && s'.visited[w.1] then 1 + (L.adj[w.1]).length else 0 := by
    intro us
    induction us with
    | nil =>
      intro s tout hb hvf
      exact ⟨fun _ h ↦ h, fun _ h ↦ by simp at h, hvf, ⟨tout, hb⟩, by simp⟩
    | @cons u us ih =>
      intro s tout hb hvf
      let sStep : TarjanDFSState n := { s with steps := s.steps + 1 }
      have hb_step := baseInv_inc_steps hb (s.steps + 1)
      let sNext := step s u
      have hnext : (∀ v : Fin n, s.visited[v.1] = true → sNext.visited[v.1] = true) ∧
          sNext.visited[u.1] = true ∧
          (∀ v : Fin n, sNext.visited[v.1] = true → sNext.finished[v.1] = true) ∧
          (∃ tout₁, BaseInv Γ sNext tout₁) ∧
          sNext.steps = s.steps + 1 + ∑ w : Fin n,
            if !s.visited[w.1] && sNext.visited[w.1] then 1 + (L.adj[w.1]).length else 0 := by
        by_cases hu : s.visited[u.1] = false
        · have huc : unvisitedCount sStep ≤ n := (Finset.card_le_univ _).trans (by simp)
          rcases tarjanDFS_spec L n u none sStep tout hb_step huc (fun _ h ↦ by simp at h) with
            ⟨hfr, hnew, hu_p, ⟨tout₁, hb₁⟩, hst⟩
          have hsn_eq : sNext = tarjanDFS L.adj n u none sStep := by
            simp [sNext, step, sStep, hu]
          rw [hsn_eq]
          refine ⟨fun v hv ↦ (hfr.preserve_visited v hv).1, (hu_p hu).1, fun v hv ↦ ?_,
            ⟨tout₁, hb₁⟩, by rw [hst]⟩
          by_cases hvs : sStep.visited[v.1] = true
          · exact (hfr.preserve_visited v hvs).2.1.trans (hvf v hvs)
          · exact (hnew v (Bool.eq_false_iff.mpr hvs) hv).2.2.1
        · have hu_t : s.visited[u.1] = true := Bool.eq_true_of_not_eq_false hu
          have hsn_eq : sNext = sStep := by simp [sNext, step, sStep, hu_t]
          rw [hsn_eq]
          exact ⟨fun _ h ↦ h, hu_t, hvf, ⟨tout, hb_step⟩, by simp [sStep]⟩
      rcases hnext with ⟨hvis_n, hu_n, hvf_n, ⟨tout₁, hb₁⟩, hst_n⟩
      rcases ih sNext tout₁ hb₁ hvf_n with ⟨hvis_f, hmem_f, hvf_f, ⟨tout_f, hb_f⟩, hst_f⟩
      refine ⟨fun v hv ↦ hvis_f v (hvis_n v hv), fun v hv ↦ ?_, hvf_f, ⟨tout_f, hb_f⟩, ?_⟩
      · rw [List.foldl_cons, show step s u = sNext from rfl]
        rcases List.mem_cons.mp hv with hvu | hmem
        · exact hvu ▸ hvis_f u hu_n
        · exact hmem_f v hmem
      · rw [List.foldl_cons, show step s u = sNext from rfl, hst_f, hst_n]
        have hsplit := indicator_sum_split (s₁ := s) (s₂ := sNext) (s₃ := us.foldl step sNext)
          hvis_n hvis_f (fun w ↦ 1 + (L.adj[w.1]).length)
        simp only [List.length_cons]
        omega
  have hres := hfold (List.finRange n) (TarjanDFSState.init n) (fun _ ↦ 0)
    (baseInv_init Γ) (fun v hv ↦ by simp at hv)
  have hvis_all : ∀ v : Fin n, (tarjanBridges L.adj).visited[v.1] = true := fun v ↦
    hres.2.1 v (List.mem_finRange v)
  have hfin_all : ∀ v : Fin n, (tarjanBridges L.adj).finished[v.1] = true := fun v ↦
    hres.2.2.1 v (hvis_all v)
  refine ⟨hvis_all, hfin_all, hres.2.2.2.1, ?_⟩
  have hst := hres.2.2.2.2
  change (tarjanBridges L.adj).steps = _ at hst
  rw [hst, show (List.finRange n).foldl step (TarjanDFSState.init n) =
    tarjanBridges L.adj from rfl]
  have hsum_eq : (∑ w : Fin n,
      if !(TarjanDFSState.init n).visited[w.1] && (tarjanBridges L.adj).visited[w.1]
      then 1 + (L.adj[w.1]).length else 0) =
      n + ∑ w : Fin n, (L.adj[w]).length := by
    have h1 : ∀ w : Fin n,
        (if !(TarjanDFSState.init n).visited[w.1] && (tarjanBridges L.adj).visited[w.1]
        then 1 + (L.adj[w.1]).length else 0) = 1 + (L.adj[w]).length := fun w ↦ by
      simp [hvis_all w]
    simp_rw [h1]
    simp [Finset.sum_add_distrib]
  simp only [steps_init, List.length_finRange]
  rw [hsum_eq]
  omega

/-- Every vertex is marked visited by `tarjanBridges`. -/
theorem visited_tarjanBridges {n : ℕ} {Γ : SimpleGraph (Fin n)} (L : SimpleAdjList Γ)
    (v : Fin n) : (tarjanBridges L.adj).visited[v.1] = true :=
  (tarjanBridges_spec L).1 v

/-- Every vertex is marked finished by `tarjanBridges`. -/
theorem finished_tarjanBridges {n : ℕ} {Γ : SimpleGraph (Fin n)} (L : SimpleAdjList Γ)
    (v : Fin n) : (tarjanBridges L.adj).finished[v.1] = true :=
  (tarjanBridges_spec L).2.1 v

/-- Explicit `O(n + |E|)` step-count bound for `tarjanBridges`: at most `2 * (n + |E(Γ)|)`. -/
theorem steps_tarjanBridges_le {n : ℕ} {Γ : SimpleGraph (Fin n)} [Fintype Γ.edgeSet]
    (L : SimpleAdjList Γ) :
    (tarjanBridges L.adj).steps ≤ 2 * (n + Γ.edgeFinset.card) := by
  have hst := (tarjanBridges_spec L).2.2.2
  rw [L.sum_length_eq_two_mul_card_edgeFinset] at hst
  omega

private lemma exists_cross_edge_of_walk {n : ℕ} {Γ : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    (P : Fin n → Prop) {a b : Fin n} (p : (Γ.deleteEdges {e}).Walk a b)
    (ha : P a) (hb : ¬ P b) :
    ∃ w z : Fin n, P w ∧ ¬ P z ∧ Γ.Adj w z ∧ s(w, z) ≠ e := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons x y _ hadj _ ih =>
    by_cases hy : P y
    · exact ih hy hb
    · rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
      exact ⟨x, y, ha, hy, hadj.1, hadj.2⟩

private lemma treeReach_low_le {n : ℕ} {Γ : SimpleGraph (Fin n)} {s : TarjanDFSState n}
    {tout : Fin n → ℕ} (hb : BaseInv Γ s tout) (hfin : ∀ v : Fin n, s.finished[v.1] = true)
    {y w : Fin n} (hyw : TreeReach s.parent y w) : s.low[y.1] ≤ s.low[w.1] := by
  induction hyw with
  | refl => exact le_rfl
  | @tail a b _ hab ih => exact ih.trans (hb.low_le_child a b (hfin a) hab)

private lemma isTarjanBridge_iff_of_tin_lt {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {s : TarjanDFSState n} {tout : Fin n → ℕ} (hb : BaseInv Γ s tout)
    (hvis : ∀ v : Fin n, s.visited[v.1] = true)
    (hfin : ∀ v : Fin n, s.finished[v.1] = true)
    {u y : Fin n} (huy_adj : Γ.Adj u y) (huy_tin : s.tin[u.1] < s.tin[y.1]) :
    isTarjanBridge s u y = true ↔ Γ.IsBridge s(u, y) := by
  have hp_u : s.parent[u.1] ≠ some y := fun h ↦ by
    have := (hb.parent_props u y h).2.2.2; omega
  by_cases hp_y : s.parent[y.1] = some u
  · have hbr_iff : isTarjanBridge s u y = true ↔ s.tin[u.1] < s.low[y.1] := by
      simp [isTarjanBridge_eq_true_iff, hp_y, hp_u]
    rw [hbr_iff, isBridge_iff, ← not_le]
    refine not_congr ?_
    constructor
    · intro hlow_le
      have hne_tin : s.low[y.1] ≠ s.tin[y.1] := by omega
      rcases (hb.low_witness y (hvis y)).resolve_left hne_tin with
        ⟨w, z, hyw, hwz_adj, hzp, _, hlow_z⟩
      have hyw_tin : s.tin[y.1] ≤ s.tin[w.1] :=
        (hb.treeReach_iff_interval y w (hfin y) (hvis w)).mp hyw |>.1
      have hzw_tin : s.tin[w.1] < tout z :=
        (hb.finished_adj_lt_tout z w (hfin z) hwz_adj.symm).2
      have hzu : TreeReach s.parent z u :=
        (hb.treeReach_iff_interval z u (hfin z) (hvis u)).mpr ⟨by omega, by omega⟩
      have hpar_sub : ∀ v p : Fin n, s.parent[v.1] = some p →
          Γ.Adj p v ∧ s.tin[p.1] < s.tin[v.1] :=
        fun a p hp ↦ ⟨(hb.parent_props a p hp).2.2.1, (hb.parent_props a p hp).2.2.2⟩
      have hr_uz :=
        (treeReach_reachable_deleteEdges_of_bounds hpar_sub hzu huy_tin (.inr le_rfl)).symm
      have hne_zw : s(z, w) ≠ s(u, y) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hzp hp_y.symm
        · omega
      have hr_zw : (Γ.deleteEdges {s(u, y)}).Reachable z w :=
        Adj.reachable (deleteEdges_adj.mpr ⟨hwz_adj.symm, hne_zw⟩)
      have hr_wy :=
        (treeReach_reachable_deleteEdges_of_bounds hpar_sub hyw huy_tin (.inl le_rfl)).symm
      exact hr_uz.trans (hr_zw.trans hr_wy)
    · rintro ⟨p⟩
      have hnot_u : ¬ TreeReach s.parent y u := fun h ↦ by
        have := treeReach_tin_le (fun a p hp ↦ (hb.parent_props a p hp).2.2.2) h
        omega
      obtain ⟨w, z, hyw, hnz, hwz_adj, hne_e⟩ :=
        exists_cross_edge_of_walk (TreeReach s.parent y) p.reverse .refl hnot_u
      have hzp : some z ≠ s.parent[w.1] := fun hp_w ↦ by
        by_cases hwy : w = y
        · rw [hwy, hp_y] at hp_w
          rw [Option.some.inj hp_w] at hne_e
          exact hne_e (by simp [hwy])
        · cases hyw with
          | refl => exact hwy rfl
          | @tail a _ hya haw =>
            exact hnz ((Option.some.inj (haw.symm.trans hp_w.symm)) ▸ hya)
      have hlow_yw : s.low[y.1] ≤ s.low[w.1] := treeReach_low_le hb hfin hyw
      have hlow_wz : s.low[w.1] ≤ s.tin[z.1] := hb.low_le_back w z (hfin w) hwz_adj hzp
      have htz_tw : s.tin[z.1] < tout w := (hb.finished_adj_lt_tout w z (hfin w) hwz_adj).2
      have htw_ty : tout w ≤ tout y := hb.tout_mono y w (hfin y) (hfin w) hyw
      have hzy_tin : s.tin[z.1] < s.tin[y.1] := by
        by_contra hge
        exact hnz ((hb.treeReach_iff_interval y z (hfin y) (hvis z)).mpr ⟨by omega, by omega⟩)
      have hzu_tin : s.tin[z.1] ≤ s.tin[u.1] := by
        by_contra hlt_u
        have htw_tz := (hb.finished_adj_lt_tout z w (hfin z) hwz_adj.symm).2
        have hyw_tin := (hb.treeReach_iff_interval y w (hfin y) (hvis w)).mp hyw |>.1
        have hzy : TreeReach s.parent z y :=
          (hb.treeReach_iff_interval z y (hfin z) (hvis y)).mpr ⟨by omega, by omega⟩
        cases hzy with
        | refl => omega
        | @tail a _ hza hay =>
          have hau : a = u := Option.some.inj (hay.symm.trans hp_y)
          have := treeReach_tin_le (fun c p hp ↦ (hb.parent_props c p hp).2.2.2) (hau ▸ hza)
          omega
      exact hlow_yw.trans (hlow_wz.trans hzu_tin)
  · have hnot_br : isTarjanBridge s u y ≠ true := by
      simp [isTarjanBridge_eq_true_iff, hp_y, hp_u]
    refine iff_of_false hnot_br fun hbr ↦ ?_
    have hy_lt : s.tin[y.1] < tout u := (hb.finished_adj_lt_tout u y (hfin u) huy_adj).2
    have huy_tr : TreeReach s.parent u y :=
      (hb.treeReach_iff_interval u y (hfin u) (hvis y)).mpr ⟨huy_tin.le, hy_lt⟩
    exact isBridge_iff.mp hbr (treeReach_reachable_deleteEdges_of_ne_parent
      (fun a p hp ↦ ⟨(hb.parent_props a p hp).2.2.1, (hb.parent_props a p hp).2.2.2⟩)
      huy_tr huy_tin hp_y)

/-- Correctness of Tarjan's DFS bridge-finding pass: for any edge `(u, y)` of `Γ`,
`isTarjanBridge (tarjanBridges L.adj) u y = true` if and only if `Γ.IsBridge s(u, y)`. -/
theorem isTarjanBridge_tarjanBridges_iff {n : ℕ} {Γ : SimpleGraph (Fin n)} (L : SimpleAdjList Γ)
    {u y : Fin n} (h : Γ.Adj u y) :
    isTarjanBridge (tarjanBridges L.adj) u y = true ↔ Γ.IsBridge s(u, y) := by
  rcases tarjanBridges_spec L with ⟨hvis, hfin, ⟨tout, hb⟩, _⟩
  have hne : u ≠ y := Γ.ne_of_adj h
  have htin_ne : (tarjanBridges L.adj).tin[u.1] ≠ (tarjanBridges L.adj).tin[y.1] :=
    fun heq ↦ hne (hb.tin_inj u y (hvis u) (hvis y) heq)
  rcases Nat.lt_or_gt_of_ne htin_ne with hlt | hgt
  · exact isTarjanBridge_iff_of_tin_lt hb hvis hfin h hlt
  · rw [isTarjanBridge_symm, Sym2.eq_swap]
    exact isTarjanBridge_iff_of_tin_lt hb hvis hfin h.symm hgt

end Verification

end Papers.arxiv_2505_11947
