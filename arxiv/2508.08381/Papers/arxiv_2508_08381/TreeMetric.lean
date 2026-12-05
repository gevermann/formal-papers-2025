module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Arndt, Benjamin Moseley, Kirk
   Pruhs, Marc Uetz, "Competitive Online Transportation Simplified", arXiv:2508.08381,
   https://arxiv.org/abs/2508.08381. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2508_08381.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Count
import Mathlib.Data.List.Sublists
import Mathlib.Data.Set.Card
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Weighted Trees, Power-of-Two Tree Metrics, DFS/Eulerian Tours, and MST Cycle Property

Tree-metric infrastructure for Section 2 of Arndt, Moseley, Pruhs, and Uetz,
*Competitive Online Transportation Simplified* (`arXiv:2508.08381`):

## Main definitions

* `Papers.arxiv_2508_08381.WeightedTree`: a tree on `Fin m` with nonnegative edge weights,
  unique simple paths (`uniquePath`), tree metric distance (`treeDist`), bottleneck distance
  (`bottleDist`), and optimal bottleneck matching cost (`bottleOpt`).
* `Papers.arxiv_2508_08381.TreeMetricPoint`: metric-space wrapper on `Fin m` induced by a
  strictly positive weighted tree (avoiding orphan instances on `Fin m`).
* `Papers.arxiv_2508_08381.PowerOfTwoTree`: a tree whose edge weights are integer powers of two
  `2 ^ exp e` (`main.tex`, Section 2.1), with level-`j` threshold subgraph `levelGraph T j`.
* `Papers.arxiv_2508_08381.IsEulerianTreeTour`, `TourFamily`: closed DFS/Eulerian walks on
  each connected component of `levelGraph T j` traversing every component edge exactly twice.

## Main results

* `Papers.arxiv_2508_08381.PowerOfTwoTree.bottleDist_lt_two_pow_iff`: the bottleneck distance
  in `T` is `< 2^j` if and only if the endpoints are reachable in `T.levelGraph j`.
* `Papers.arxiv_2508_08381.PowerOfTwoTree.bottleDist_eq_sum_levelWeight`: exact telescoping
  decomposition of power-of-two bottleneck distances into level indicators.
* `Papers.arxiv_2508_08381.exists_eulerianTreeTour`: every finite acyclic graph admits a closed
  Eulerian/DFS tree tour around every root traversing each component edge exactly twice.
* `Papers.arxiv_2508_08381.isMST_weight_le_of_mem_uniquePath`: the cycle property of minimum
  spanning trees (`SimpleGraph.IsMST` from `CslibFrontier`), proving that every edge on the
  unique tree path between `u` and `v` has weight at most `w s(u, v)`.
-/

public section

namespace Papers.arxiv_2508_08381

/-! ### Weighted Trees, Unique Paths, Tree Distance, and Bottleneck Distance -/

/-- A tree on `Fin m` equipped with nonnegative symmetric edge weights. -/
@[ext]
structure WeightedTree (m : ℕ) where
  /-- Underlying simple graph on the `m` garages. -/
  graph : SimpleGraph (Fin m)
  /-- Proof that `graph` is a tree. -/
  isTree : graph.IsTree
  /-- Edge weight function on unordered vertex pairs. -/
  weight : Sym2 (Fin m) → ℝ
  /-- All edge weights are nonnegative. -/
  weight_nonneg : ∀ e : Sym2 (Fin m), 0 ≤ weight e

namespace WeightedTree

variable {m : ℕ} (T : WeightedTree m)

/-- The unique simple path between `u` and `v` in `T.graph`. -/
noncomputable def uniquePath (u v : Fin m) : T.graph.Walk u v :=
  (T.isTree.existsUnique_path u v).choose

lemma uniquePath_isPath (u v : Fin m) : (T.uniquePath u v).IsPath :=
  (T.isTree.existsUnique_path u v).choose_spec.1

lemma eq_uniquePath_of_isPath {u v : Fin m} {p : T.graph.Walk u v} (hp : p.IsPath) :
    p = T.uniquePath u v :=
  (T.isTree.existsUnique_path u v).choose_spec.2 p hp

lemma uniquePath_self (u : Fin m) : T.uniquePath u u = SimpleGraph.Walk.nil :=
  (T.eq_uniquePath_of_isPath SimpleGraph.Walk.IsPath.nil).symm

lemma uniquePath_reverse (u v : Fin m) : (T.uniquePath u v).reverse = T.uniquePath v u :=
  T.eq_uniquePath_of_isPath (T.uniquePath_isPath u v).reverse

lemma uniquePath_adj {u v : Fin m} (h : T.graph.Adj u v) :
    T.uniquePath u v = SimpleGraph.Walk.cons h SimpleGraph.Walk.nil := by
  symm
  apply T.eq_uniquePath_of_isPath
  exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [h.ne])

/-- Total edge weight of a walk `p` in `T.graph`. -/
def walkWeight {u v : Fin m} (p : T.graph.Walk u v) : ℝ :=
  (p.edges.map T.weight).sum

lemma walkWeight_nil (u : Fin m) : T.walkWeight (SimpleGraph.Walk.nil (u := u)) = 0 := by
  simp [walkWeight]

lemma walkWeight_cons {u v w : Fin m} (h : T.graph.Adj u v) (p : T.graph.Walk v w) :
    T.walkWeight (SimpleGraph.Walk.cons h p) = T.weight s(u, v) + T.walkWeight p := by
  simp [walkWeight]

lemma walkWeight_append {u v w : Fin m} (p : T.graph.Walk u v) (q : T.graph.Walk v w) :
    T.walkWeight (p.append q) = T.walkWeight p + T.walkWeight q := by
  simp [walkWeight]

lemma walkWeight_reverse {u v : Fin m} (p : T.graph.Walk u v) :
    T.walkWeight p.reverse = T.walkWeight p := by
  simp [walkWeight, SimpleGraph.Walk.edges_reverse]

lemma walkWeight_nonneg {u v : Fin m} (p : T.graph.Walk u v) : 0 ≤ T.walkWeight p := by
  apply List.sum_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
  exact T.weight_nonneg e

/-- Tree distance between `u` and `v`: total edge weight along the unique simple path in `T`. -/
noncomputable def treeDist (u v : Fin m) : ℝ :=
  T.walkWeight (T.uniquePath u v)

lemma treeDist_eq_walkWeight (u v : Fin m) : T.treeDist u v = T.walkWeight (T.uniquePath u v) := by
  rfl

lemma treeDist_nonneg (u v : Fin m) : 0 ≤ T.treeDist u v :=
  T.walkWeight_nonneg _

lemma treeDist_self (u : Fin m) : T.treeDist u u = 0 := by
  simp [treeDist, uniquePath_self, walkWeight_nil]

lemma treeDist_symm (u v : Fin m) : T.treeDist u v = T.treeDist v u := by
  rw [treeDist, treeDist, ← T.uniquePath_reverse u v, walkWeight_reverse]

lemma treeDist_adj {u v : Fin m} (h : T.graph.Adj u v) : T.treeDist u v = T.weight s(u, v) := by
  simp [treeDist, T.uniquePath_adj h, walkWeight_cons, walkWeight_nil]

private lemma list_sum_le_of_sublist {l₁ l₂ : List ℝ} (hsub : l₁.Sublist l₂)
    (hnn : ∀ x ∈ l₂, 0 ≤ x) : l₁.sum ≤ l₂.sum := by
  induction hsub with
  | slnil => exact le_rfl
  | cons a _ ih =>
    have ha : 0 ≤ a := hnn a List.mem_cons_self
    have hrest := ih fun x hx ↦ hnn x (List.mem_cons_of_mem a hx)
    simp only [List.sum_cons]
    linarith
  | cons_cons a _ ih =>
    have hrest := ih fun x hx ↦ hnn x (List.mem_cons_of_mem a hx)
    simp only [List.sum_cons]
    linarith

lemma treeDist_le_walkWeight {u v : Fin m} (p : T.graph.Walk u v) :
    T.treeDist u v ≤ T.walkWeight p := by
  classical
  have hpath : p.bypass.IsPath := p.bypass_isPath
  have heq : p.bypass = T.uniquePath u v := T.eq_uniquePath_of_isPath hpath
  rw [treeDist, ← heq, walkWeight, walkWeight]
  apply list_sum_le_of_sublist
  · exact p.edges_bypass_sublist_edges.map T.weight
  · intro x hx
    rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
    exact T.weight_nonneg e

lemma treeDist_triangle (u v w : Fin m) : T.treeDist u w ≤ T.treeDist u v + T.treeDist v w := by
  calc
    T.treeDist u w ≤ T.walkWeight ((T.uniquePath u v).append (T.uniquePath v w)) :=
      T.treeDist_le_walkWeight _
    _ = T.treeDist u v + T.treeDist v w := T.walkWeight_append _ _

lemma treeDist_eq_zero_iff (hpos : ∀ e ∈ T.graph.edgeSet, 0 < T.weight e) (u v : Fin m) :
    T.treeDist u v = 0 ↔ u = v := by
  constructor
  · intro hzero
    by_contra hne
    cases hp : T.uniquePath u v with
    | nil => exact hne rfl
    | @cons _ w _ hadj rest =>
      have he : s(u, w) ∈ T.graph.edgeSet := T.graph.mem_edgeSet.mpr hadj
      have hpos_e : 0 < T.weight s(u, w) := hpos _ he
      have hnn : 0 ≤ T.walkWeight rest := T.walkWeight_nonneg rest
      have hval : T.treeDist u v = T.weight s(u, w) + T.walkWeight rest := by
        rw [treeDist, hp, walkWeight_cons]
      linarith
  · rintro rfl
    exact T.treeDist_self u

/-- Bottleneck distance between `u` and `v` in `T`: maximum weight of an edge on the unique
path between `u` and `v` (and `0` when `u = v`, `main.tex`, Section 2.2). -/
noncomputable def bottleDist (u v : Fin m) : ℝ :=
  ((T.uniquePath u v).edges.map T.weight).foldr max 0

private lemma foldr_max_nonneg (l : List ℝ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => exact le_rfl
  | cons a tl ih =>
    simp only [List.foldr_cons]
    exact le_trans ih (le_max_right a _)

private lemma foldr_max_le_iff (l : List ℝ) {r : ℝ} (hr : 0 ≤ r) :
    l.foldr max 0 ≤ r ↔ ∀ x ∈ l, x ≤ r := by
  induction l with
  | nil => simp [hr]
  | cons a tl ih =>
    simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

private lemma foldr_max_lt_iff (l : List ℝ) {r : ℝ} (hr : 0 < r) :
    l.foldr max 0 < r ↔ ∀ x ∈ l, x < r := by
  induction l with
  | nil => simp [hr]
  | cons a tl ih =>
    simp only [List.foldr_cons, max_lt_iff, List.mem_cons, forall_eq_or_imp, ih]

private lemma foldr_max_eq_zero_or_mem (l : List ℝ) :
    l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l := by
  induction l with
  | nil => left; rfl
  | cons a tl ih =>
    simp only [List.foldr_cons]
    rcases le_total a (tl.foldr max 0) with h | h
    · rw [max_eq_right h]
      rcases ih with h0 | hmem
      · left; exact h0
      · right; exact List.mem_cons_of_mem a hmem
    · rw [max_eq_left h]
      right
      exact List.mem_cons_self

lemma bottleDist_nonneg (u v : Fin m) : 0 ≤ T.bottleDist u v :=
  foldr_max_nonneg _

lemma bottleDist_self (u : Fin m) : T.bottleDist u u = 0 := by
  simp [bottleDist, uniquePath_self]

lemma bottleDist_le_iff {u v : Fin m} {r : ℝ} (hr : 0 ≤ r) :
    T.bottleDist u v ≤ r ↔ ∀ e ∈ (T.uniquePath u v).edges, T.weight e ≤ r := by
  rw [bottleDist, foldr_max_le_iff _ hr]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

lemma bottleDist_lt_iff {u v : Fin m} {r : ℝ} (hr : 0 < r) :
    T.bottleDist u v < r ↔ ∀ e ∈ (T.uniquePath u v).edges, T.weight e < r := by
  rw [bottleDist, foldr_max_lt_iff _ hr]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

lemma bottleDist_eq_zero_or_exists_edge (u v : Fin m) :
    T.bottleDist u v = 0 ∨
      ∃ e ∈ (T.uniquePath u v).edges, T.bottleDist u v = T.weight e := by
  rcases foldr_max_eq_zero_or_mem ((T.uniquePath u v).edges.map T.weight) with h0 | hmem
  · left; exact h0
  · right
    rcases List.mem_map.mp hmem with ⟨e, he, hwe⟩
    exact ⟨e, he, hwe.symm⟩

lemma bottleDist_le_mul_of_le_weight {T₁ T₂ : WeightedTree m} (hG : T₁.graph = T₂.graph)
    {c : ℝ} (hc : 0 ≤ c) (hw : ∀ e ∈ T₁.graph.edgeSet, T₁.weight e ≤ c * T₂.weight e)
    (u v : Fin m) :
    T₁.bottleDist u v ≤ c * T₂.bottleDist u v := by
  cases T₁ with | mk G₁ hT₁ w₁ hw₁ =>
  cases T₂ with | mk G₂ hT₂ w₂ hw₂ =>
  dsimp only at hG hw
  subst hG
  rw [bottleDist_le_iff _ (mul_nonneg hc (bottleDist_nonneg _ u v))]
  intro e he
  have hp_eq : (WeightedTree.mk G₁ hT₁ w₁ hw₁).uniquePath u v =
      (WeightedTree.mk G₁ hT₂ w₂ hw₂).uniquePath u v :=
    (WeightedTree.mk G₁ hT₂ w₂ hw₂).eq_uniquePath_of_isPath
      ((WeightedTree.mk G₁ hT₁ w₁ hw₁).uniquePath_isPath u v)
  have he₂ : e ∈ ((WeightedTree.mk G₁ hT₂ w₂ hw₂).uniquePath u v).edges := hp_eq ▸ he
  have hmem : e ∈ G₁.edgeSet :=
    ((WeightedTree.mk G₁ hT₁ w₁ hw₁).uniquePath u v).edges_subset_edgeSet he
  have hle₂ : w₂ e ≤ (WeightedTree.mk G₁ hT₂ w₂ hw₂).bottleDist u v :=
    (bottleDist_le_iff _ (bottleDist_nonneg _ u v)).mp le_rfl e he₂
  calc
    w₁ e ≤ c * w₂ e := hw e hmem
    _ ≤ c * (WeightedTree.mk G₁ hT₂ w₂ hw₂).bottleDist u v :=
      mul_le_mul_of_nonneg_left hle₂ hc

/-- Aggregate bottleneck cost of an assignment `assign` for garage-level arrivals `arr`. -/
noncomputable def bottleCost (arr : List (Fin m)) (assign : Fin arr.length → Fin m) : ℝ :=
  ∑ t : Fin arr.length, T.bottleDist (arr.get t) (assign t)

lemma bottleCost_eq_sum (arr : List (Fin m)) (assign : Fin arr.length → Fin m) :
    T.bottleCost arr assign = ∑ t : Fin arr.length, T.bottleDist (arr.get t) (assign t) := by
  rfl

lemma bottleCost_nonneg (arr : List (Fin m)) (assign : Fin arr.length → Fin m) :
    0 ≤ T.bottleCost arr assign :=
  Finset.sum_nonneg fun _ _ ↦ T.bottleDist_nonneg _ _

/-- Optimal bottleneck matching cost `BottleOpt(J, T)` (`main.tex`, Section 2.2). -/
noncomputable def bottleOpt (cap : Fin m → ℕ) (arr : List (Fin m)) : ℝ :=
  sInf { c : ℝ | ∃ assign : Fin arr.length → Fin m,
    IsCapFeasible cap assign ∧ c = T.bottleCost arr assign }

lemma bottleOpt_le (cap : Fin m → ℕ) (arr : List (Fin m))
    {assign : Fin arr.length → Fin m} (hfeas : IsCapFeasible cap assign) :
    T.bottleOpt cap arr ≤ T.bottleCost arr assign := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨a, _, rfl⟩
    exact T.bottleCost_nonneg arr a
  · exact ⟨assign, hfeas, rfl⟩

lemma bottleOpt_nonneg (cap : Fin m → ℕ) (arr : List (Fin m)) :
    0 ≤ T.bottleOpt cap arr := by
  by_cases hne : { c : ℝ | ∃ assign : Fin arr.length → Fin m,
      IsCapFeasible cap assign ∧ c = T.bottleCost arr assign }.Nonempty
  · exact le_csInf hne fun c ⟨a, _, hc⟩ ↦ hc ▸ T.bottleCost_nonneg arr a
  · rw [bottleOpt, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

theorem exists_optBottleAssignment (cap : Fin m → ℕ) (arr : List (Fin m))
    (hlen : arr.length ≤ ∑ i : Fin m, cap i) :
    ∃ assign : Fin arr.length → Fin m,
      IsCapFeasible cap assign ∧ T.bottleCost arr assign = T.bottleOpt cap arr := by
  classical
  let S : Finset (Fin arr.length → Fin m) := Finset.univ.filter (IsCapFeasible cap)
  obtain ⟨a₀, ha₀⟩ := exists_isCapFeasible cap hlen
  have hne : S.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
  obtain ⟨a, haS, hmin⟩ := Finset.exists_min_image S (T.bottleCost arr) hne
  have ha_feas : IsCapFeasible cap a := (Finset.mem_filter.mp haS).2
  refine ⟨a, ha_feas, le_antisymm ?_ (T.bottleOpt_le cap arr ha_feas)⟩
  apply le_csInf
  · exact ⟨T.bottleCost arr a, a, ha_feas, rfl⟩
  · rintro c ⟨b, hb_feas, rfl⟩
    exact hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_feas⟩)

theorem bottleOpt_le_mul_of_le_weight {T₁ T₂ : WeightedTree m} (hG : T₁.graph = T₂.graph)
    {c : ℝ} (hc : 0 ≤ c) (hw : ∀ e ∈ T₁.graph.edgeSet, T₁.weight e ≤ c * T₂.weight e)
    (cap : Fin m → ℕ) (arr : List (Fin m)) (hlen : arr.length ≤ ∑ i : Fin m, cap i) :
    T₁.bottleOpt cap arr ≤ c * T₂.bottleOpt cap arr := by
  obtain ⟨assign, hfeas, hopt⟩ := T₂.exists_optBottleAssignment cap arr hlen
  calc
    T₁.bottleOpt cap arr ≤ T₁.bottleCost arr assign := T₁.bottleOpt_le cap arr hfeas
    _ ≤ ∑ t : Fin arr.length, c * T₂.bottleDist (arr.get t) (assign t) :=
      Finset.sum_le_sum fun t _ ↦ bottleDist_le_mul_of_le_weight hG hc hw _ _
    _ = c * T₂.bottleCost arr assign := by rw [bottleCost, ← Finset.mul_sum]
    _ = c * T₂.bottleOpt cap arr := by rw [hopt]

end WeightedTree

/-! ### Metric Space Wrapper for Strictly Positive Weighted Trees -/

/-- Carrier wrapping vertices of a strictly positive weighted tree as a `MetricSpace`. -/
@[ext]
structure TreeMetricPoint {m : ℕ} (T : WeightedTree m)
    (_hpos : ∀ e ∈ T.graph.edgeSet, 0 < T.weight e) where
  /-- Underlying vertex index in `Fin m`. -/
  val : Fin m

noncomputable instance instMetricSpaceTreeMetricPoint {m : ℕ} (T : WeightedTree m)
    (hpos : ∀ e ∈ T.graph.edgeSet, 0 < T.weight e) :
    MetricSpace (TreeMetricPoint T hpos) where
  dist x y := T.treeDist x.val y.val
  dist_self x := T.treeDist_self x.val
  dist_comm x y := T.treeDist_symm x.val y.val
  dist_triangle x y z := T.treeDist_triangle x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := by
    apply TreeMetricPoint.ext
    exact (T.treeDist_eq_zero_iff hpos x.val y.val).mp h

/-! ### Power-of-Two Tree Metrics and Level Subgraphs -/

/-- A power-of-two tree metric (`main.tex`, Section 2.1): a tree on `Fin m` where every edge `e`
has weight `2 ^ exp e` for a natural number `exp e`. -/
@[ext]
structure PowerOfTwoTree (m : ℕ) where
  /-- Underlying tree graph on the `m` garages. -/
  graph : SimpleGraph (Fin m)
  /-- Proof that `graph` is a tree. -/
  isTree : graph.IsTree
  /-- Nonnegative integer exponent `j` giving edge weight `2 ^ j`. -/
  exp : Sym2 (Fin m) → ℕ

namespace PowerOfTwoTree

variable {m : ℕ} (T : PowerOfTwoTree m)

/-- Real-valued edge weight `2 ^ exp e`. -/
def edgeWeight (e : Sym2 (Fin m)) : ℝ :=
  (2 : ℝ) ^ T.exp e

lemma edgeWeight_eq (e : Sym2 (Fin m)) : T.edgeWeight e = (2 : ℝ) ^ T.exp e := by
  rfl

lemma edgeWeight_pos (e : Sym2 (Fin m)) : 0 < T.edgeWeight e := by
  unfold edgeWeight
  positivity

/-- View `T` as a `WeightedTree m` with weights `2 ^ exp e`. -/
@[expose] def toWeightedTree : WeightedTree m where
  graph := T.graph
  isTree := T.isTree
  weight := T.edgeWeight
  weight_nonneg e := le_of_lt (T.edgeWeight_pos e)

/-- Maximum edge exponent over all pairs (upper bound on exponents of all tree edges). -/
def maxExp : ℕ :=
  Finset.univ.sup T.exp

lemma exp_le_maxExp (e : Sym2 (Fin m)) : T.exp e ≤ T.maxExp :=
  Finset.le_sup (Finset.mem_univ e)

/-- Maximum level index `maxExp + 1` at which `levelGraph` equals the full tree `T.graph`. -/
def maxLevel : ℕ :=
  T.maxExp + 1

lemma maxLevel_eq : T.maxLevel = T.maxExp + 1 := by
  rfl

/-- The level-`j` threshold subgraph `T_{< 2^j}` obtained from `T` by retaining only edges of
weight strictly less than `2 ^ j` (i.e. `exp e < j`, `main.tex`, Section 2.1). -/
def levelGraph (j : ℕ) : SimpleGraph (Fin m) where
  Adj u v := T.graph.Adj u v ∧ T.exp s(u, v) < j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ T.graph.loopless.irrefl _ h.1⟩

lemma levelGraph_adj (j : ℕ) (u v : Fin m) :
    (T.levelGraph j).Adj u v ↔ T.graph.Adj u v ∧ T.exp s(u, v) < j := by
  rfl

lemma levelGraph_le (j : ℕ) : T.levelGraph j ≤ T.graph :=
  fun _ _ h ↦ h.1

lemma levelGraph_isAcyclic (j : ℕ) : (T.levelGraph j).IsAcyclic :=
  T.isTree.isAcyclic.anti (T.levelGraph_le j)

lemma levelGraph_mono {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : T.levelGraph j₁ ≤ T.levelGraph j₂ :=
  fun _ _ hadj ↦ ⟨hadj.1, lt_of_lt_of_le hadj.2 h⟩

lemma levelGraph_zero : T.levelGraph 0 = ⊥ := by
  ext u v
  simp [levelGraph_adj]

lemma levelGraph_eq_graph_of_maxExp_lt {j : ℕ} (hj : T.maxExp < j) :
    T.levelGraph j = T.graph := by
  ext u v
  simp only [levelGraph_adj, and_iff_left_iff_imp]
  intro _
  exact lt_of_le_of_lt (T.exp_le_maxExp s(u, v)) hj

lemma levelGraph_maxLevel : T.levelGraph T.maxLevel = T.graph :=
  T.levelGraph_eq_graph_of_maxExp_lt (Nat.lt_succ_self _)

lemma levelGraph_reachable_of_le {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) {u v : Fin m}
    (hr : (T.levelGraph j₁).Reachable u v) : (T.levelGraph j₂).Reachable u v :=
  hr.mono (T.levelGraph_mono h)

lemma levelGraph_reachable_maxLevel (u v : Fin m) :
    (T.levelGraph T.maxLevel).Reachable u v := by
  rw [T.levelGraph_maxLevel]
  exact T.isTree.connected u v

lemma levelGraph_reachable_zero_iff (u v : Fin m) :
    (T.levelGraph 0).Reachable u v ↔ u = v := by
  rw [T.levelGraph_zero]
  constructor
  · intro hr
    obtain ⟨w⟩ := hr
    cases w with
    | nil => rfl
    | cons h _ => cases h
  · rintro rfl
    exact SimpleGraph.Reachable.refl u

/-- Bottleneck distance in `T` is strictly less than `2 ^ j` if and only if `u` and `v` lie in
the same connected component of `levelGraph T j`. -/
theorem bottleDist_lt_two_pow_iff (j : ℕ) (u v : Fin m) :
    T.toWeightedTree.bottleDist u v < (2 : ℝ) ^ j ↔ (T.levelGraph j).Reachable u v := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rw [T.toWeightedTree.bottleDist_lt_iff hpos]
  constructor
  · intro hall
    have hrec : ∀ {a b : Fin m} (p : T.graph.Walk a b),
        (∀ e ∈ p.edges, T.toWeightedTree.weight e < (2 : ℝ) ^ j) →
        (T.levelGraph j).Reachable a b := by
      intro a b p hp
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hadj rest ih =>
        have hlt : (2 : ℝ) ^ T.exp s(x, y) < (2 : ℝ) ^ j :=
          hp s(x, y) (by simp)
        have hexp : T.exp s(x, y) < j := by
          by_contra hge
          push Not at hge
          have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ T.exp s(x, y) :=
            pow_le_pow_right₀ (by norm_num) hge
          linarith
        have hstep : (T.levelGraph j).Adj x y := ⟨hadj, hexp⟩
        exact hstep.reachable.trans (ih fun e he ↦ hp e (by simp [he]))
    exact hrec (T.toWeightedTree.uniquePath u v) hall
  · intro hreach
    classical
    obtain ⟨w⟩ := hreach
    let p : (T.levelGraph j).Walk u v := w.bypass
    have hp_path : p.IsPath := w.bypass_isPath
    let q : T.graph.Walk u v := p.map (SimpleGraph.Hom.ofLE (T.levelGraph_le j))
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      simpa using hp_path.support_nodup
    have hq_eq : q = T.toWeightedTree.uniquePath u v :=
      T.toWeightedTree.eq_uniquePath_of_isPath hq_path
    intro e he
    rw [← hq_eq] at he
    have hq_edges : q.edges = p.edges := by
      simp [q, SimpleGraph.Walk.edges_map]
    have he_p : e ∈ p.edges := hq_edges ▸ he
    have he_mem : e ∈ (T.levelGraph j).edgeSet := p.edges_subset_edgeSet he_p
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (T.levelGraph j).Adj x y := (T.levelGraph j).mem_edgeSet.mp he_mem
      have hexp : T.exp s(x, y) < j := hadj.2
      change (2 : ℝ) ^ T.exp s(x, y) < (2 : ℝ) ^ j
      exact pow_lt_pow_right₀ (by norm_num) hexp

/-- Bottleneck distance in `T` is at least `2 ^ j` if and only if `u` and `v` lie in different
connected components of `levelGraph T j`. -/
theorem two_pow_le_bottleDist_iff (j : ℕ) (u v : Fin m) :
    (2 : ℝ) ^ j ≤ T.toWeightedTree.bottleDist u v ↔ ¬ (T.levelGraph j).Reachable u v := by
  rw [← not_lt, T.bottleDist_lt_two_pow_iff]

/-- Telescoping weight for level `j`: `1` at `j = 0`, and `2 ^ (j - 1)` for `j ≥ 1`. -/
def levelWeight (j : ℕ) : ℝ :=
  if j = 0 then 1 else (2 : ℝ) ^ (j - 1)

lemma levelWeight_pos (j : ℕ) : 0 < levelWeight j := by
  unfold levelWeight
  split_ifs <;> positivity

lemma sum_levelWeight_range (ℓ : ℕ) :
    ∑ j ∈ Finset.range ℓ, levelWeight j = if ℓ = 0 then 0 else (2 : ℝ) ^ (ℓ - 1) := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    cases k with
    | zero => simp [levelWeight]
    | succ r =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, levelWeight]
      ring

lemma sum_levelWeight_ite_le {ℓ N : ℕ} (hN : ℓ ≤ N) :
    ∑ j ∈ Finset.range N, (if j + 1 ≤ ℓ then levelWeight j else 0) =
      if ℓ = 0 then 0 else (2 : ℝ) ^ (ℓ - 1) := by
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range N).filter (fun j ↦ j + 1 ≤ ℓ) = Finset.range ℓ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt, sum_levelWeight_range]

/-- Telescoping identity expressing `bottleDist u v` as a weighted sum of threshold indicators
over levels `0 ≤ j < maxLevel`. -/
theorem bottleDist_eq_sum_levelWeight (u v : Fin m) :
    T.toWeightedTree.bottleDist u v =
      ∑ j ∈ Finset.range T.maxLevel,
        if (2 : ℝ) ^ j ≤ T.toWeightedTree.bottleDist u v then levelWeight j else 0 := by
  rcases T.toWeightedTree.bottleDist_eq_zero_or_exists_edge u v with h0 | ⟨e, _, he⟩
  · rw [h0]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    simp [not_le.mpr hpos]
  · rw [he]
    have hle : T.exp e + 1 ≤ T.maxLevel := Nat.succ_le_succ (T.exp_le_maxExp e)
    have hiff : ∀ j : ℕ, (2 : ℝ) ^ j ≤ T.toWeightedTree.weight e ↔ j + 1 ≤ T.exp e + 1 := by
      intro j
      change (2 : ℝ) ^ j ≤ (2 : ℝ) ^ T.exp e ↔ j + 1 ≤ T.exp e + 1
      constructor
      · intro hpow
        have hj : j ≤ T.exp e := by
          by_contra hgt
          push Not at hgt
          have : (2 : ℝ) ^ T.exp e < (2 : ℝ) ^ j := pow_lt_pow_right₀ (by norm_num) hgt
          linarith
        omega
      · intro hle'
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hsum :
        (∑ j ∈ Finset.range T.maxLevel,
          if (2 : ℝ) ^ j ≤ T.toWeightedTree.weight e then levelWeight j else 0) =
        ∑ j ∈ Finset.range T.maxLevel,
          if j + 1 ≤ T.exp e + 1 then levelWeight j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      simp [hiff j]
    rw [hsum, sum_levelWeight_ite_le hle]
    simp [toWeightedTree, edgeWeight]

end PowerOfTwoTree

/-! ### DFS / Eulerian Tree Tours on Acyclic Subgraphs -/

/-- A closed walk `w` in `H` starting and ending at `root` is an Eulerian/DFS tree tour of
`root`'s connected component when it visits every vertex reachable from `root` and traverses
every edge in that component exactly twice (once in each direction, `main.tex`, Section 2.1). -/
def IsEulerianTreeTour {m : ℕ} (H : SimpleGraph (Fin m)) (root : Fin m)
    (w : H.Walk root root) : Prop :=
  (∀ v : Fin m, H.Reachable root v ↔ v ∈ w.support) ∧
  (∀ e : Sym2 (Fin m),
    (e ∈ H.edgeSet ∧ ∃ u ∈ e, H.Reachable root u) → w.edges.count e = 2) ∧
  (∀ e : Sym2 (Fin m),
    ¬ (e ∈ H.edgeSet ∧ ∃ u ∈ e, H.Reachable root u) → w.edges.count e = 0)

lemma IsEulerianTreeTour.reachable_iff_mem_support {m : ℕ} {H : SimpleGraph (Fin m)}
    {root : Fin m} {w : H.Walk root root} (hw : IsEulerianTreeTour H root w) (v : Fin m) :
    H.Reachable root v ↔ v ∈ w.support :=
  hw.1 v

lemma isEulerianTreeTour_iff {m : ℕ} {H : SimpleGraph (Fin m)} {root : Fin m}
    {w : H.Walk root root} :
    IsEulerianTreeTour H root w ↔
      (∀ v : Fin m, H.Reachable root v ↔ v ∈ w.support) ∧
      (∀ e : Sym2 (Fin m),
        (e ∈ H.edgeSet ∧ ∃ u ∈ e, H.Reachable root u) → w.edges.count e = 2) ∧
      (∀ e : Sym2 (Fin m),
        ¬ (e ∈ H.edgeSet ∧ ∃ u ∈ e, H.Reachable root u) → w.edges.count e = 0) := by
  rfl

private lemma reachable_of_mem_support {m : ℕ} {H : SimpleGraph (Fin m)} {u v : Fin m}
    (w : H.Walk u v) {x : Fin m} (hx : x ∈ w.support) : H.Reachable u x := by
  induction w with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact SimpleGraph.Reachable.refl _
  | cons hadj rest ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hrest
    · exact SimpleGraph.Reachable.refl _
    · exact hadj.reachable.trans (ih hrest)

private lemma exists_eulerianTreeTour_aux {m : ℕ} :
    ∀ (n : ℕ) (H : SimpleGraph (Fin m)) (_hacyc : H.IsAcyclic) (root : Fin m),
      { v : Fin m | H.Reachable root v }.ncard ≤ n →
      ∃ w : H.Walk root root, IsEulerianTreeTour H root w := by
  intro n
  induction n with
  | zero =>
    intro H _ root hcard
    have hmem : root ∈ { v : Fin m | H.Reachable root v } := SimpleGraph.Reachable.refl root
    have hpos : 0 < { v : Fin m | H.Reachable root v }.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨root, hmem⟩
    omega
  | succ n ih =>
    intro H hacyc root hcard
    classical
    let incEdges : Set (Sym2 (Fin m)) := { e | root ∈ e }
    let H' : SimpleGraph (Fin m) := H.deleteEdges incEdges
    have hH'_le : H' ≤ H := SimpleGraph.deleteEdges_le incEdges
    have hH'_acyc : H'.IsAcyclic := hacyc.anti hH'_le
    have hH'_adj : ∀ a b : Fin m, H'.Adj a b ↔ H.Adj a b ∧ a ≠ root ∧ b ≠ root := by
      intro a b
      simp only [H', SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq, incEdges, Sym2.mem_iff,
        not_or]
      tauto
    have hnot_reach_root : ∀ u : Fin m, u ≠ root → ¬ H'.Reachable u root := by
      intro u hne hr
      obtain ⟨p⟩ := hr
      have hne_end : ∀ {x y : Fin m} (q : H'.Walk x y), x ≠ root → y ≠ root := by
        intro x y q
        induction q with
        | nil => exact id
        | cons h _ ihq => exact fun _ ↦ ihq ((hH'_adj _ _).mp h).2.2
      exact hne_end p hne rfl
    have hcomp_lt : ∀ u : Fin m, H.Adj root u →
        { v : Fin m | H'.Reachable u v }.ncard ≤ n := by
      intro u hadj
      have hsub : { v : Fin m | H'.Reachable u v } ⊂ { v : Fin m | H.Reachable root v } := by
        rw [Set.ssubset_iff_of_subset]
        · refine ⟨root, SimpleGraph.Reachable.refl root, ?_⟩
          exact hnot_reach_root u hadj.ne.symm
        · intro v hv
          exact hadj.reachable.trans (hv.mono hH'_le)
      have hlt := Set.ncard_lt_ncard hsub
      omega
    have hdisj : ∀ u₁ u₂ : Fin m, H.Adj root u₁ → H.Adj root u₂ → u₁ ≠ u₂ →
        ∀ v : Fin m, ¬ (H'.Reachable u₁ v ∧ H'.Reachable u₂ v) := by
      intro u₁ u₂ h₁ h₂ hne v ⟨r₁, r₂⟩
      have r₁₂ : H'.Reachable u₁ u₂ := r₁.trans r₂.symm
      obtain ⟨p, hp⟩ := r₁₂.exists_isPath
      let pH : H.Walk u₁ u₂ := p.map (SimpleGraph.Hom.ofLE hH'_le)
      have hpH : pH.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
        simpa using hp.support_nodup
      have hnot_root : root ∉ pH.support := by
        intro hmem
        have hmem' : root ∈ p.support := by simpa [pH, SimpleGraph.Walk.support_map] using hmem
        exact hnot_reach_root u₁ h₁.ne.symm (reachable_of_mem_support p hmem')
      have hcyc_walk : (SimpleGraph.Walk.cons h₁ (pH.concat h₂.symm)).IsCycle := by
        have hpath2 : (pH.concat h₂.symm).IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
          refine ⟨hpH.support_nodup, List.nodup_singleton root, ?_⟩
          intro x hx y hy
          simp only [List.mem_singleton] at hy
          subst hy
          intro hxy
          subst hxy
          exact hnot_root hx
        have hadj_not_mem : s(root, u₁) ∉ (pH.concat h₂.symm).edges := by
          intro hmem
          rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
            List.mem_singleton] at hmem
          rcases hmem with hmem_p | heq
          · have hmem_p' : s(root, u₁) ∈ p.edges := by
              simpa only [pH, SimpleGraph.Walk.edges_map, SimpleGraph.Hom.coe_ofLE, Sym2.map_id,
                List.map_id_fun, id_eq] using hmem_p
            have hadj' : H'.Adj root u₁ := H'.mem_edgeSet.mp (p.edges_subset_edgeSet hmem_p')
            exact ((hH'_adj root u₁).mp hadj').2.1 rfl
          · rcases Sym2.eq_iff.mp heq with ⟨_, hEq⟩ | ⟨_, hEq⟩
            · exact h₁.ne hEq.symm
            · exact hne hEq
        exact SimpleGraph.Path.cons_isCycle ⟨pH.concat h₂.symm, hpath2⟩ h₁ hadj_not_mem
      exact hacyc _ hcyc_walk
    let nbrs : List (Fin m) := (H.neighborFinset root).toList
    have hnbrs_nodup : nbrs.Nodup := Finset.nodup_toList _
    have hnbrs_mem : ∀ u, u ∈ nbrs ↔ H.Adj root u := by
      intro u
      simp [nbrs, SimpleGraph.mem_neighborFinset]
    have hloop_exists : ∀ u : Fin m, H.Adj root u →
        ∃ w : H.Walk root root,
          (∀ v : Fin m, v ∈ w.support ↔ v = root ∨ H'.Reachable u v) ∧
          (∀ e : Sym2 (Fin m), w.edges.count e =
            (if e = s(root, u) then 2 else 0) +
            (if (e ∈ H'.edgeSet ∧ ∃ x ∈ e, H'.Reachable u x) then 2 else 0)) := by
      intro u hadj
      obtain ⟨wu, hwu_supp, hwu_pos, hwu_zero⟩ := ih H' hH'_acyc u (hcomp_lt u hadj)
      let wuH : H.Walk u u := wu.map (SimpleGraph.Hom.ofLE hH'_le)
      let loop : H.Walk root root := SimpleGraph.Walk.cons hadj (wuH.concat hadj.symm)
      refine ⟨loop, ?_, ?_⟩
      · intro v
        have hwuH_supp : wuH.support = wu.support := by
          simp [wuH, SimpleGraph.Walk.support_map]
        simp only [loop, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
          hwuH_supp, List.mem_cons, List.mem_append, ← hwu_supp]
        tauto
      · intro e
        have hmap_edges : wuH.edges = wu.edges := by
          simp [wuH, SimpleGraph.Walk.edges_map]
        have hcnt : loop.edges.count e =
            (if s(root, u) = e then 1 else 0) +
            (if s(u, root) = e then 1 else 0) +
            wu.edges.count e := by
          simp only [loop, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat,
            List.concat_eq_append, List.count_cons, List.count_append, List.count_nil,
            hmap_edges, beq_iff_eq]
          omega
        have hwu_e : wu.edges.count e =
            if (e ∈ H'.edgeSet ∧ ∃ x ∈ e, H'.Reachable u x) then 2 else 0 := by
          by_cases hc : e ∈ H'.edgeSet ∧ ∃ x ∈ e, H'.Reachable u x
          · simp [hc, hwu_pos e hc]
          · simp [hc, hwu_zero e hc]
        rw [hcnt, hwu_e, Sym2.eq_swap (a := u) (b := root)]
        by_cases heq : e = s(root, u)
        · subst heq
          simp
        · have heq' : s(root, u) ≠ e := Ne.symm heq
          simp [heq, heq']
    have hite_two_add : ∀ {P Q : Prop} [Decidable P] [Decidable Q], ¬ (P ∧ Q) →
        (if P then (2 : ℕ) else 0) + (if Q then 2 else 0) = if P ∨ Q then 2 else 0 := by
      intro P Q _ _ hdisjPQ
      by_cases hP : P <;> by_cases hQ : Q
      · exact absurd ⟨hP, hQ⟩ hdisjPQ
      · simp [hP, hQ]
      · simp [hP, hQ]
      · simp [hP, hQ]
    have hfold : ∀ L : List (Fin m), L.Nodup → (∀ u ∈ L, H.Adj root u) →
        ∃ w : H.Walk root root,
          (∀ v : Fin m, v ∈ w.support ↔ v = root ∨ ∃ u ∈ L, H'.Reachable u v) ∧
          (∀ e : Sym2 (Fin m), w.edges.count e =
            (if ∃ u ∈ L, e = s(root, u) then 2 else 0) +
            (if ∃ u ∈ L, e ∈ H'.edgeSet ∧ ∃ x ∈ e, H'.Reachable u x then 2 else 0)) := by
      intro L
      induction L with
      | nil =>
        intro _ _
        refine ⟨SimpleGraph.Walk.nil, ?_, ?_⟩
        · intro v; simp
        · intro e; simp
      | cons u rest ihL =>
        intro hnd hsub
        rw [List.nodup_cons] at hnd
        have hu_adj : H.Adj root u := hsub u List.mem_cons_self
        obtain ⟨wu, hwu_s, hwu_c⟩ := hloop_exists u hu_adj
        obtain ⟨wr, hwr_s, hwr_c⟩ :=
          ihL hnd.2 (fun x hx ↦ hsub x (List.mem_cons_of_mem u hx))
        refine ⟨wu.append wr, ?_, ?_⟩
        · intro v
          rw [SimpleGraph.Walk.support_append, List.mem_append]
          constructor
          · intro hmem
            rcases hmem with hmem_u | hmem_r
            · rcases (hwu_s v).mp hmem_u with hv | hr
              · left; exact hv
              · right; exact ⟨u, List.mem_cons_self, hr⟩
            · have hmem_r' : v ∈ wr.support := List.mem_of_mem_tail hmem_r
              rcases (hwr_s v).mp hmem_r' with hv | ⟨u', hu', hr⟩
              · left; exact hv
              · right; exact ⟨u', List.mem_cons_of_mem u hu', hr⟩
          · intro h
            rcases h with hv | ⟨u', hu', hr⟩
            · rw [hv]
              left
              exact (hwu_s root).mpr (.inl rfl)
            · simp only [List.mem_cons] at hu'
              rcases hu' with rfl | hu'_rest
              · left
                exact (hwu_s v).mpr (.inr hr)
              · by_cases hv : v = root
                · rw [hv]
                  left
                  exact (hwu_s root).mpr (.inl rfl)
                · right
                  have hmem_r : v ∈ wr.support := (hwr_s v).mpr (.inr ⟨u', hu'_rest, hr⟩)
                  cases hsupp : wr.support with
                  | nil => exact absurd hsupp (SimpleGraph.Walk.support_ne_nil wr)
                  | cons hd tl =>
                    have hhd : hd = root := by
                      have hhead := SimpleGraph.Walk.head_support wr
                      simpa [hsupp] using hhead
                    rw [hsupp] at hmem_r
                    simp only [List.mem_cons] at hmem_r
                    rcases hmem_r with hvhd | htl
                    · exact absurd (hvhd.trans hhd) hv
                    · simpa [hsupp] using htl
        · intro e
          rw [SimpleGraph.Walk.edges_append, List.count_append, hwu_c e, hwr_c e]
          have hstar_disj : ¬ (e = s(root, u) ∧ ∃ u' ∈ rest, e = s(root, u')) := by
            rintro ⟨rfl, u', hu', heq⟩
            rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hru, _⟩
            · exact hnd.1 hu'
            · exact (hsub u' (List.mem_cons_of_mem u hu')).ne hru
          have hcomp_disj : ¬ ((e ∈ H'.edgeSet ∧ ∃ x ∈ e, H'.Reachable u x) ∧
              ∃ u' ∈ rest, e ∈ H'.edgeSet ∧ ∃ x ∈ e, H'.Reachable u' x) := by
            rintro ⟨⟨he', x, hxe, hrx⟩, u', hu', _, y, hye, hry⟩
            have hu'_adj : H.Adj root u' := hsub u' (List.mem_cons_of_mem u hu')
            have hu_ne : u ≠ u' := fun h ↦ hnd.1 (h ▸ hu')
            have hrxy : H'.Reachable x y := by
              induction e using Sym2.ind with
              | _ a b =>
                have hadj' : H'.Adj a b := H'.mem_edgeSet.mp he'
                simp only [Sym2.mem_iff] at hxe hye
                rcases hxe with rfl | rfl <;> rcases hye with rfl | rfl
                · exact SimpleGraph.Reachable.refl _
                · exact hadj'.reachable
                · exact hadj'.symm.reachable
                · exact SimpleGraph.Reachable.refl _
            exact hdisj u u' hu_adj hu'_adj hu_ne y ⟨hrx.trans hrxy, hry⟩
          have hA : (if e = s(root, u) ∨ ∃ u' ∈ rest, e = s(root, u') then (2 : ℕ) else 0) =
              if ∃ u' ∈ u :: rest, e = s(root, u') then 2 else 0 := by
            congr 1; simp
          have hB : (if (e ∈ H'.edgeSet ∧ ∃ x ∈ e, H'.Reachable u x) ∨
                ∃ u' ∈ rest, e ∈ H'.edgeSet ∧ ∃ x ∈ e, H'.Reachable u' x then (2 : ℕ) else 0) =
              if ∃ u' ∈ u :: rest, e ∈ H'.edgeSet ∧ ∃ x ∈ e, H'.Reachable u' x then 2 else 0 := by
            congr 1; simp
          have h1 := hite_two_add hstar_disj
          have h2 := hite_two_add hcomp_disj
          omega
    obtain ⟨w, hw_s, hw_c⟩ := hfold nbrs hnbrs_nodup (fun u hu ↦ (hnbrs_mem u).mp hu)
    have hreach_iff : ∀ v : Fin m,
        H.Reachable root v ↔ v = root ∨ ∃ u ∈ nbrs, H'.Reachable u v := by
      intro v
      constructor
      · intro hr
        obtain ⟨p, hp⟩ := hr.exists_isPath
        cases p with
        | nil => left; rfl
        | @cons _ u _ hadj rest =>
          right
          refine ⟨u, (hnbrs_mem u).mpr hadj, ?_⟩
          have hnot_root : root ∉ rest.support := by
            have hnd := hp.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1
          have hrec : ∀ {a b : Fin m} (q : H.Walk a b), root ∉ q.support → H'.Reachable a b := by
            intro a b q hnr
            induction q with
            | nil => exact SimpleGraph.Reachable.refl _
            | @cons x y z hxy r ihr =>
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hnr
              have hy_ne : y ≠ root := by
                intro hy
                apply hnr.2
                rw [← hy]
                exact SimpleGraph.Walk.start_mem_support r
              have hxy' : H'.Adj x y := (hH'_adj x y).mpr ⟨hxy, Ne.symm hnr.1, hy_ne⟩
              exact hxy'.reachable.trans (ihr hnr.2)
          exact hrec rest hnot_root
      · intro h
        rcases h with hv | ⟨u, hu, hr⟩
        · rw [hv]
        · exact ((hnbrs_mem u).mp hu).reachable.trans (hr.mono hH'_le)
    have hdisj_inc : ∀ e : Sym2 (Fin m), ¬ ((∃ u ∈ nbrs, e = s(root, u)) ∧
        (∃ u ∈ nbrs, e ∈ H'.edgeSet ∧ ∃ x ∈ e, H'.Reachable u x)) := by
      rintro e ⟨⟨u, _, rfl⟩, ⟨_, _, hmem', _⟩⟩
      have hadj' : H'.Adj root u := H'.mem_edgeSet.mp hmem'
      exact ((hH'_adj root u).mp hadj').2.1 rfl
    have hor_iff : ∀ e : Sym2 (Fin m),
        (e ∈ H.edgeSet ∧ ∃ x ∈ e, H.Reachable root x) ↔
          (∃ u ∈ nbrs, e = s(root, u)) ∨
          (∃ u ∈ nbrs, e ∈ H'.edgeSet ∧ ∃ x ∈ e, H'.Reachable u x) := by
      intro e
      constructor
      · rintro ⟨hmemH, x, hxe, hrx⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : H.Adj a b := H.mem_edgeSet.mp hmemH
          by_cases ha : a = root
          · subst ha
            left
            exact ⟨b, (hnbrs_mem b).mpr hab, rfl⟩
          · by_cases hb : b = root
            · subst hb
              left
              exact ⟨a, (hnbrs_mem a).mpr hab.symm, Sym2.eq_swap⟩
            · right
              have hab' : H'.Adj a b := (hH'_adj a b).mpr ⟨hab, ha, hb⟩
              have hx_ne : x ≠ root := by
                simp only [Sym2.mem_iff] at hxe
                rcases hxe with rfl | rfl <;> assumption
              rcases (hreach_iff x).mp hrx with rfl | ⟨u, hu, hrux⟩
              · exact absurd rfl hx_ne
              · exact ⟨u, hu, H'.mem_edgeSet.mpr hab', x, hxe, hrux⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, hmem', x, hxe, hrux⟩)
        · exact ⟨H.mem_edgeSet.mpr ((hnbrs_mem u).mp hu), root, Sym2.mem_mk_left _ _,
            SimpleGraph.Reachable.refl root⟩
        · exact ⟨SimpleGraph.edgeSet_mono hH'_le hmem', x, hxe,
            ((hnbrs_mem u).mp hu).reachable.trans (hrux.mono hH'_le)⟩
    refine ⟨w, ?_, ?_, ?_⟩
    · intro v
      rw [hreach_iff v, hw_s v]
    · intro e he
      rw [hw_c e]
      rcases (hor_iff e).mp he with h1 | h2
      · have hnot2 : ¬ ∃ u ∈ nbrs, e ∈ H'.edgeSet ∧ ∃ x ∈ e, H'.Reachable u x :=
          fun h2 ↦ hdisj_inc e ⟨h1, h2⟩
        simp [h1, hnot2]
      · have hnot1 : ¬ ∃ u ∈ nbrs, e = s(root, u) := fun h1 ↦ hdisj_inc e ⟨h1, h2⟩
        simp [hnot1, h2]
    · intro e hne
      rw [hw_c e]
      have hnot1 : ¬ ∃ u ∈ nbrs, e = s(root, u) :=
        fun h1 ↦ hne ((hor_iff e).mpr (.inl h1))
      have hnot2 : ¬ ∃ u ∈ nbrs, e ∈ H'.edgeSet ∧ ∃ x ∈ e, H'.Reachable u x :=
        fun h2 ↦ hne ((hor_iff e).mpr (.inr h2))
      simp [hnot1, hnot2]

/-- Every finite acyclic simple graph admits a closed Eulerian/DFS tree tour starting and ending
at any root vertex, visiting all vertices in its connected component and traversing every edge
of that component exactly twice (`main.tex`, Section 2.1). -/
theorem exists_eulerianTreeTour {m : ℕ} (H : SimpleGraph (Fin m)) (hacyc : H.IsAcyclic)
    (root : Fin m) :
    ∃ w : H.Walk root root, IsEulerianTreeTour H root w :=
  exists_eulerianTreeTour_aux m H hacyc root (by
    calc
      { v : Fin m | H.Reachable root v }.ncard ≤ (Set.univ : Set (Fin m)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _)
      _ = m := by simp)

/-- A choice of level-`j` DFS/Eulerian walks `W_j(i)` for every level `j` and every garage `i`
in a power-of-two tree `T` (`main.tex`, Section 2.1). -/
structure TourFamily {m : ℕ} (T : PowerOfTwoTree m) where
  /-- Level-`j` closed walk starting and ending at garage `i` inside `T.levelGraph j`. -/
  walk : (j : ℕ) → (i : Fin m) → (T.levelGraph j).Walk i i
  /-- Each walk `walk j i` is a valid Eulerian/DFS tree tour of the component of `i`. -/
  isEulerian : ∀ j i, IsEulerianTreeTour (T.levelGraph j) i (walk j i)

/-- Every power-of-two tree admits a valid `TourFamily`. -/
theorem exists_tourFamily {m : ℕ} (T : PowerOfTwoTree m) : Nonempty (TourFamily T) := by
  classical
  refine ⟨⟨fun j i ↦ (exists_eulerianTreeTour (T.levelGraph j) (T.levelGraph_isAcyclic j) i).choose,
    fun j i ↦ (exists_eulerianTreeTour (T.levelGraph j) (T.levelGraph_isAcyclic j) i).choose_spec⟩⟩

/-- Set of edges in the level-`j` subtree `T_j(i)` reachable from garage `i` without traversing
edges of weight `≥ 2 ^ j`. -/
noncomputable def PowerOfTwoTree.levelEdges {m : ℕ} (T : PowerOfTwoTree m) (j : ℕ) (i : Fin m) :
    Finset (Sym2 (Fin m)) := by
  classical
  exact Finset.univ.filter (fun e ↦
    e ∈ (T.levelGraph j).edgeSet ∧ ∃ u ∈ e, (T.levelGraph j).Reachable i u)

lemma PowerOfTwoTree.mem_levelEdges {m : ℕ} (T : PowerOfTwoTree m) (j : ℕ) (i : Fin m)
    (e : Sym2 (Fin m)) :
    e ∈ T.levelEdges j i ↔
      e ∈ (T.levelGraph j).edgeSet ∧ ∃ u ∈ e, (T.levelGraph j).Reachable i u := by
  classical
  simp [levelEdges]

lemma PowerOfTwoTree.levelEdges_subset_edgeFinset {m : ℕ} (T : PowerOfTwoTree m)
    (j : ℕ) (i : Fin m) [Fintype T.graph.edgeSet] :
    T.levelEdges j i ⊆ T.graph.edgeFinset := by
  intro e he
  rw [T.mem_levelEdges] at he
  exact T.graph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono (T.levelGraph_le j) he.1)

lemma PowerOfTwoTree.levelEdges_mono {m : ℕ} (T : PowerOfTwoTree m)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) (i : Fin m) :
    T.levelEdges j₁ i ⊆ T.levelEdges j₂ i := by
  intro e he
  rw [T.mem_levelEdges] at he ⊢
  obtain ⟨hmem, u, hue, hru⟩ := he
  exact ⟨SimpleGraph.edgeSet_mono (T.levelGraph_mono h) hmem,
    u, hue, T.levelGraph_reachable_of_le h hru⟩

lemma PowerOfTwoTree.exp_lt_of_mem_levelEdges {m : ℕ} (T : PowerOfTwoTree m)
    {j : ℕ} {i : Fin m} {e : Sym2 (Fin m)} (he : e ∈ T.levelEdges j i) :
    T.exp e < j := by
  rw [T.mem_levelEdges] at he
  induction e using Sym2.ind with
  | _ u v =>
    exact ((T.levelGraph j).mem_edgeSet.mp he.1).2

/-- Total tree weight of a level-`j` Eulerian/DFS walk `w` equals twice the sum of weights of
edges in `T_j(i)`. -/
theorem PowerOfTwoTree.walkWeight_eulerianTour {m : ℕ} (T : PowerOfTwoTree m)
    (j : ℕ) (i : Fin m) (w : (T.levelGraph j).Walk i i)
    (hw : IsEulerianTreeTour (T.levelGraph j) i w) :
    (w.edges.map T.edgeWeight).sum = 2 * ∑ e ∈ T.levelEdges j i, T.edgeWeight e := by
  classical
  have hsum_count : ∀ l : List (Sym2 (Fin m)),
      (l.map T.edgeWeight).sum = ∑ e : Sym2 (Fin m), (l.count e : ℝ) * T.edgeWeight e := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]
      have hite : ∀ e : Sym2 (Fin m),
          ((tl.count e + if a = e then 1 else 0 : ℕ) : ℝ) * T.edgeWeight e =
            (tl.count e : ℝ) * T.edgeWeight e +
              if a = e then T.edgeWeight e else 0 := by
        intro e
        split_ifs <;> push_cast <;> ring
      simp_rw [hite]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ a]
      simp [add_comm]
  rw [hsum_count w.edges]
  have hterm : ∀ e : Sym2 (Fin m),
      (w.edges.count e : ℝ) * T.edgeWeight e =
        if e ∈ T.levelEdges j i then 2 * T.edgeWeight e else 0 := by
    intro e
    by_cases he : e ∈ T.levelEdges j i
    · have hcnt := hw.2.1 e ((T.mem_levelEdges j i e).mp he)
      simp [he, hcnt]
    · have hcnt := hw.2.2 e (fun h ↦ he ((T.mem_levelEdges j i e).mpr h))
      simp [he, hcnt]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]

/-! ### Cycle Property of Minimum Spanning Trees (via `CslibFrontier`) -/

/-- **Cycle property of Minimum Spanning Trees** (`main.tex`, Lemma 4 / `lem:bottle4`): if `S` is
an MST of the complete graph `⊤` on `Fin m` with respect to edge weights `w`, then every edge
`e'` on the unique path between `u` and `v` in `S` has weight at most `w s(u, v)`. -/
theorem isMST_weight_le_of_mem_uniquePath {m : ℕ} {S : SimpleGraph (Fin m)}
    {w : Sym2 (Fin m) → ℝ} (hMST : SimpleGraph.IsMST (⊤ : SimpleGraph (Fin m)) w S)
    (u v : Fin m) {e' : Sym2 (Fin m)}
    (he' : e' ∈ ((hMST.1.2.existsUnique_path u v).choose).edges) :
    w e' ≤ w s(u, v) := by
  classical
  have hTree : S.IsTree := hMST.1.2
  let p : S.Walk u v := (hTree.existsUnique_path u v).choose
  have hp : p.IsPath := (hTree.existsUnique_path u v).choose_spec.1
  have he'p : e' ∈ p.edges := he'
  by_cases huv : u = v
  · subst huv
    have hp_nil : p = SimpleGraph.Walk.nil :=
      (hTree.existsUnique_path u u).choose_spec.2 SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil
        |>.symm
    rw [hp_nil] at he'p
    simp at he'p
  · by_cases hmem : s(u, v) ∈ S.edgeSet
    · have hadj : S.Adj u v := S.mem_edgeSet.mp hmem
      have hp_one : p = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil := by
        symm
        apply (hTree.existsUnique_path u v).choose_spec.2
        exact SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv])
      rw [hp_one] at he'p
      simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton]
        at he'p
      rw [he'p]
    · let Ssup : SimpleGraph (Fin m) := S ⊔ SimpleGraph.edge u v
      let S' : SimpleGraph (Fin m) := Ssup.deleteEdges {e'}
      have he'S : e' ∈ S.edgeSet := p.edges_subset_edgeSet he'p
      have hne_e : e' ≠ s(u, v) := fun h ↦ hmem (h ▸ he'S)
      have hadj_vu : Ssup.Adj v u :=
        (SimpleGraph.sup_adj S (SimpleGraph.edge u v) v u).mpr
          (.inr ((SimpleGraph.edge_adj u v v u).mpr ⟨.inr ⟨rfl, rfl⟩, Ne.symm huv⟩))
      let p_sup : Ssup.Walk u v := p.map (SimpleGraph.Hom.ofLE le_sup_left)
      have hp_sup : p_sup.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
        simpa using hp.support_nodup
      have hnot_p : s(v, u) ∉ p_sup.edges := by
        rw [SimpleGraph.Walk.edges_map, SimpleGraph.Hom.coe_ofLE, Sym2.map_id,
          List.map_id_fun, id_eq, Sym2.eq_swap]
        exact fun hm ↦ hmem (p.edges_subset_edgeSet hm)
      have hcyc : (SimpleGraph.Walk.cons hadj_vu p_sup).IsCycle :=
        SimpleGraph.Path.cons_isCycle ⟨p_sup, hp_sup⟩ hadj_vu hnot_p
      have he'_cyc : e' ∈ (SimpleGraph.Walk.cons hadj_vu p_sup).edges := by
        rw [SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_of_mem _ (by simpa [p_sup] using he'p)
      have hnot_bridge : ¬ Ssup.IsBridge e' := fun hb ↦
        hb.notMem_edges_of_isCycle hcyc he'_cyc
      have hconn_sup : Ssup.Connected := hTree.connected.mono le_sup_left
      have hconn' : S'.Connected :=
        hconn_sup.preconnected.connected_deleteEdges_of_not_isBridge hnot_bridge
      have hedge_fin : S'.edgeFinset = (insert s(u, v) S.edgeFinset).erase e' := by
        ext z
        have hdiag : z = s(u, v) → z ∉ Sym2.diagSet := by rintro rfl; simpa using huv
        simp only [S', Ssup, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
          SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge, Set.mem_sdiff, Set.mem_union,
          Set.mem_singleton_iff, Finset.mem_erase, Finset.mem_insert]
        tauto
      have he'_ins : e' ∈ insert s(u, v) S.edgeFinset :=
        Finset.mem_insert_of_mem (S.mem_edgeFinset.mpr he'S)
      have hnot_fin : s(u, v) ∉ S.edgeFinset := S.mem_edgeFinset.not.mpr hmem
      have hcard' : S'.edgeFinset.card + 1 = Fintype.card (Fin m) := by
        rw [hedge_fin, Finset.card_erase_of_mem he'_ins, Finset.card_insert_of_notMem hnot_fin,
          Nat.add_sub_cancel, hTree.card_edgeFinset]
      have htree' : S'.IsTree := by
        rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
        exact ⟨hconn', hcard'⟩
      have hST' : SimpleGraph.IsSpanningTree (⊤ : SimpleGraph (Fin m)) S' := ⟨le_top, htree'⟩
      have hsum : SimpleGraph.edgeWeightSum S' w + w e' =
          SimpleGraph.edgeWeightSum S w + w s(u, v) := by
        rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
          SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, hedge_fin,
          Finset.sum_erase_add _ _ he'_ins, Finset.sum_insert hnot_fin, add_comm (w s(u, v))]
      have hopt : SimpleGraph.edgeWeightSum S w ≤ SimpleGraph.edgeWeightSum S' w := hMST.2 S' hST'
      linarith

/-- Consequence of the MST cycle property: the bottleneck distance between `u` and `v` in an
MST `S` is at most the direct edge weight `w s(u, v)`. -/
theorem isMST_bottleDist_le_weight {m : ℕ} {S : SimpleGraph (Fin m)}
    {w : Sym2 (Fin m) → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hMST : SimpleGraph.IsMST (⊤ : SimpleGraph (Fin m)) w S) (u v : Fin m) :
    (WeightedTree.mk S hMST.1.2 w hw).bottleDist u v ≤ w s(u, v) := by
  rw [WeightedTree.bottleDist_le_iff _ (hw s(u, v))]
  intro e he
  exact isMST_weight_le_of_mem_uniquePath hMST u v he

end Papers.arxiv_2508_08381
