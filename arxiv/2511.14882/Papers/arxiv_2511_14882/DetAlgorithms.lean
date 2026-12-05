module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. Goodrich, Songyu Liu, Ioannis
   Panageas, "Exact Learning of Weighted Graphs Using Composite Queries", arXiv:2511.14882,
   https://arxiv.org/abs/2511.14882, DOI: https://doi.org/10.1007/978-3-031-98740-3_8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Papers.arxiv_2511_14882.Defs
import CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Query Subroutines for Weighted Graph Reconstruction

Deterministic `Cslib.FreeM` query subroutines from Michael T. Goodrich, Songyu Liu, and Ioannis
Panageas, *"Exact Learning of Weighted Graphs Using Composite Queries"* (`arXiv:2511.14882`).

## Main definitions

* `emptyEdgeMap`, `mergeEdgeMap`, `IsSubEdgeMap`: reconstructed weighted edge maps.
* `exhaustiveQuery`, `exhaustiveQueryNT`: `EXHAUSTIVE-QUERY(S, W_thr)` (§1.1, §3).
* `findConnectedComponents`: Algorithm 2 (`FIND-CONNECTED-COMPONENTS`, `alg:components`,
  `main.tex:566-584`) via binary search (`Cslib.Query.lowerBoundBy`).
* `findNeighbors`: Algorithm 3 (`FIND-NEIGHBORS`, `alg:neighbors`, `main.tex:587-601`).
* `queryDistProduct`, `queryDistFromSet`, `countCloserSamples`: distance-table and sample-counting
  subroutines used by Algorithms 4–5 and `NT-RS`.

## Main results

* `eval_exhaustiveQuery`, `countQueries_exhaustiveQuery`: exact edge discovery in `|S|^2` queries.
* `findConnectedComponents_correct`, `findConnectedComponents_countQueries_le`: exact component
  partition in `≤ n (⌊log₂ n⌋ + 2) = Õ(n)` queries (`main.tex:667`).
* `findNeighbors_eq_twoHopNeighborhood`, `findNeighbors_countQueries_le`: exact `N_2(a)` recovery
  in `≤ (1 + D) |S|` queries.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2511_14882

/-! ### List Cartesian-product helpers -/

private theorem length_list_product {α β : Type*} (l₁ : List α) (l₂ : List β) :
    (l₁.product l₂).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [List.product]
  | cons hd tl ih =>
    simp [List.product, List.length_append, Nat.add_mul, Nat.add_comm]

private theorem mem_list_product {α β : Type*} {l₁ : List α} {l₂ : List β} {a : α} {b : β} :
    (a, b) ∈ l₁.product l₂ ↔ a ∈ l₁ ∧ b ∈ l₂ := by
  induction l₁ with
  | nil => simp [List.product]
  | cons hd tl ih =>
    simp only [List.product, List.flatMap_cons, List.mem_append, List.mem_map, List.mem_cons]
    constructor
    · rintro (⟨y, hy, hpair⟩ | htl)
      · cases hpair; exact ⟨Or.inl rfl, hy⟩
      · have h := ih.mp htl; exact ⟨Or.inr h.1, h.2⟩
    · rintro ⟨rfl | htl, hb⟩
      · exact Or.inl ⟨b, hb, rfl⟩
      · exact Or.inr (ih.mpr ⟨htl, hb⟩)

/-! ### Edge-weight maps and `EXHAUSTIVE-QUERY` -/

/-- Empty reconstructed edge-weight map assigning `0` to every pair. -/
public def emptyEdgeMap {V : Type} : Sym2 V → ℝ := fun _ => 0

/-- Union of two reconstructed weighted edge maps (pointwise `max`). -/
public def mergeEdgeMap {V : Type} (e₁ e₂ : Sym2 V → ℝ) : Sym2 V → ℝ :=
  fun e => max (e₁ e) (e₂ e)

/-- Soundness predicate: an edge map `E` never hallucinates false edges or wrong weights. -/
public def IsSubEdgeMap {V : Type} (G : WeightedSimpleGraph V) (E : Sym2 V → ℝ) : Prop :=
  ∀ e : Sym2 V, E e = 0 ∨ E e = G.weight e

/-- `emptyEdgeMap` is a sound sub-edge map of every weighted graph. -/
public theorem isSubEdgeMap_empty {V : Type} (G : WeightedSimpleGraph V) :
    IsSubEdgeMap G emptyEdgeMap :=
  fun _ => Or.inl rfl

/-- `mergeEdgeMap` preserves `IsSubEdgeMap`. -/
public theorem isSubEdgeMap_merge {V : Type} {G : WeightedSimpleGraph V}
    {E₁ E₂ : Sym2 V → ℝ} (h₁ : IsSubEdgeMap G E₁) (h₂ : IsSubEdgeMap G E₂) :
    IsSubEdgeMap G (mergeEdgeMap E₁ E₂) := by
  intro e
  induction e using Sym2.ind with
  | _ u v =>
    have hnn : 0 ≤ G.weight s(u, v) := G.weight_nonneg u v
    rcases h₁ s(u, v) with h1 | h1 <;> rcases h₂ s(u, v) with h2 | h2
    · left; simp [mergeEdgeMap, h1, h2]
    · right; simp [mergeEdgeMap, h1, h2, hnn]
    · right; simp [mergeEdgeMap, h1, h2, hnn]
    · right; simp [mergeEdgeMap, h1, h2]

/-- If `E₁` contains edge `uv` with exact weight (and `E₂` is sound), so does `mergeEdgeMap`. -/
public theorem mergeEdgeMap_eq_weight_of_left {V : Type} {G : WeightedSimpleGraph V}
    {E₁ E₂ : Sym2 V → ℝ} (h₂ : IsSubEdgeMap G E₂) {u v : V} (h₁ : E₁ s(u, v) = G.weight s(u, v)) :
    mergeEdgeMap E₁ E₂ s(u, v) = G.weight s(u, v) := by
  rcases h₂ s(u, v) with h | h
  · simp [mergeEdgeMap, h₁, h, G.weight_nonneg u v]
  · simp [mergeEdgeMap, h₁, h]

/-- Right-side version of `mergeEdgeMap_eq_weight_of_left`. -/
public theorem mergeEdgeMap_eq_weight_of_right {V : Type} {G : WeightedSimpleGraph V}
    {E₁ E₂ : Sym2 V → ℝ} (h₁ : IsSubEdgeMap G E₁) {u v : V} (h₂ : E₂ s(u, v) = G.weight s(u, v)) :
    mergeEdgeMap E₁ E₂ s(u, v) = G.weight s(u, v) := by
  rcases h₁ s(u, v) with h | h
  · simp [mergeEdgeMap, h₂, h, G.weight_nonneg u v]
  · simp [mergeEdgeMap, h₂, h]

/-- A sound sub-edge map discovering every edge of `G` equals `G.weight` everywhere. -/
public theorem eq_weight_of_isSubEdgeMap_of_covers {V : Type} {G : WeightedSimpleGraph V}
    {E : Sym2 V → ℝ} (hsub : IsSubEdgeMap G E)
    (hcov : ∀ u v : V, G.graph.Adj u v → E s(u, v) = G.weight s(u, v)) :
    E = G.weight := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    by_cases h : G.graph.Adj u v
    · exact hcov u v h
    · rcases hsub s(u, v) with h0 | hw
      · rw [h0, G.weight_zero_of_not_adj h]
      · exact hw

/-- Generic pairwise edge-weight query loop over a list of vertex pairs. -/
public def queryEdgePairs {V : Type} {Q : Type → Type} [DecidableEq V]
    (askW : V → V → Q ℝ) (pairs : List (V × V)) : Cslib.FreeM Q (Sym2 V → ℝ) :=
  pairs.foldlM (fun acc p => do
    let w ← Cslib.FreeM.lift (askW p.1 p.2)
    pure (mergeEdgeMap acc (fun e => if e = s(p.1, p.2) then w else 0))) emptyEdgeMap

/-- Exact query count of `queryEdgePairs`: one edge-weight query per pair. -/
public theorem countQueries_queryEdgePairs {V : Type} {Q : Type → Type} [DecidableEq V]
    (askW : V → V → Q ℝ) (oracle : {ι : Type} → Q ι → ι) (pairs : List (V × V)) :
    (queryEdgePairs askW pairs).countQueries oracle = pairs.length := by
  unfold queryEdgePairs
  rw [Cslib.FreeM.countQueries_eq_cost_one]
  have hstep : ∀ (b : Sym2 V → ℝ) (p : V × V),
      (Cslib.FreeM.lift (askW p.1 p.2) >>= fun w =>
        pure (mergeEdgeMap b (fun e => if e = s(p.1, p.2) then w else 0))).cost oracle
        (fun _ => (1 : ℕ)) = 1 := by
    intro b p
    rw [Cslib.FreeM.cost_liftBind, Cslib.FreeM.cost_pure, add_zero]
  rw [Cslib.FreeM.cost_foldlM oracle (fun _ => 1) _ 1 hstep]
  simp

/-- Exact evaluation of `queryEdgePairs` on a graph oracle with threshold `thr`. -/
public theorem eval_queryEdgePairs {V : Type} {Q : Type → Type} [DecidableEq V]
    (askW : V → V → Q ℝ) (oracle : {ι : Type} → Q ι → ι)
    (G : WeightedSimpleGraph V) (thr : ℝ)
    (horacle : ∀ u v, oracle (askW u v) = G.compositeOracle (.edgeWeight u v thr))
    (pairs : List (V × V)) :
    IsSubEdgeMap G ((queryEdgePairs askW pairs).eval oracle) ∧
      ∀ p ∈ pairs, (G.layer thr).Adj p.1 p.2 →
        (queryEdgePairs askW pairs).eval oracle s(p.1, p.2) = G.weight s(p.1, p.2) := by
  unfold queryEdgePairs
  let stepFn : (Sym2 V → ℝ) → V × V → Sym2 V → ℝ :=
    fun acc p => mergeEdgeMap acc (fun e => if e = s(p.1, p.2) then oracle (askW p.1 p.2) else 0)
  have hstep : ∀ (acc : Sym2 V → ℝ) (p : V × V),
      (Cslib.FreeM.lift (askW p.1 p.2) >>= fun w =>
        pure (mergeEdgeMap acc (fun e => if e = s(p.1, p.2) then w else 0))).eval oracle =
        stepFn acc p := by
    intro acc p
    rw [Cslib.FreeM.eval_liftBind, Cslib.FreeM.eval_pure]
  rw [Cslib.FreeM.eval_foldlM oracle _ stepFn hstep]
  have haux : ∀ (l : List (V × V)) (acc : Sym2 V → ℝ),
      IsSubEdgeMap G acc →
        IsSubEdgeMap G (l.foldl stepFn acc) ∧
        (∀ u v, acc s(u, v) = G.weight s(u, v) →
          l.foldl stepFn acc s(u, v) = G.weight s(u, v)) ∧
        (∀ p ∈ l, (G.layer thr).Adj p.1 p.2 →
          l.foldl stepFn acc s(p.1, p.2) = G.weight s(p.1, p.2)) := by
    intro l
    induction l with
    | nil =>
      intro acc hacc
      exact ⟨hacc, fun _ _ h => h, fun _ hp => absurd hp List.not_mem_nil⟩
    | cons hd tl ih =>
      intro acc hacc
      have hsingle : IsSubEdgeMap G
          (fun e => if e = s(hd.1, hd.2) then oracle (askW hd.1 hd.2) else 0) := by
        intro e
        by_cases he : e = s(hd.1, hd.2)
        · subst he
          simp only [↓reduceIte, horacle]
          by_cases hadj : (G.layer thr).Adj hd.1 hd.2
          · exact Or.inr (G.compositeOracle_edgeWeight_of_adj hadj)
          · exact Or.inl (G.compositeOracle_edgeWeight_of_not_adj hadj)
        · left; simp [he]
      have hacc' : IsSubEdgeMap G (stepFn acc hd) := isSubEdgeMap_merge hacc hsingle
      obtain ⟨hsub, hpres, htl⟩ := ih (stepFn acc hd) hacc'
      refine ⟨hsub, fun u v huv => hpres u v (mergeEdgeMap_eq_weight_of_left hsingle huv), ?_⟩
      intro p hp hadj
      rcases List.mem_cons.mp hp with rfl | hmem
      · refine hpres p.1 p.2 (mergeEdgeMap_eq_weight_of_right hacc ?_)
        simp only [↓reduceIte, horacle]
        exact G.compositeOracle_edgeWeight_of_adj hadj
      · exact htl p hmem hadj
  have hres := haux pairs emptyEdgeMap (isSubEdgeMap_empty G)
  exact ⟨hres.1, hres.2.2⟩

/-- `EXHAUSTIVE-QUERY(S, W_thr)`: queries `q_w(u, v, W_thr)` for every pair `(u, v) ∈ S × S`
(`main.tex:317, 326`). -/
public def exhaustiveQuery {V : Type} [LinearOrder V] (S : Finset V) (thr : ℝ) :
    Cslib.FreeM (CompositeQuery V) (Sym2 V → ℝ) :=
  let ls := S.sort (· ≤ ·)
  queryEdgePairs (fun u v => CompositeQuery.edgeWeight u v thr) (ls.product ls)

/-- `EXHAUSTIVE-QUERY(S, 1)` over the no-threshold query signature `NoThresholdQuery V` (§A). -/
public def exhaustiveQueryNT {V : Type} [LinearOrder V] (S : Finset V) :
    Cslib.FreeM (NoThresholdQuery V) (Sym2 V → ℝ) :=
  let ls := S.sort (· ≤ ·)
  queryEdgePairs NoThresholdQuery.edgeWeight (ls.product ls)

/-- `EXHAUSTIVE-QUERY(S, thr)` makes exactly `|S|^2` queries. -/
public theorem countQueries_exhaustiveQuery {V : Type} [LinearOrder V]
    (oracle : {ι : Type} → CompositeQuery V ι → ι) (S : Finset V) (thr : ℝ) :
    (exhaustiveQuery S thr).countQueries oracle = S.card * S.card := by
  unfold exhaustiveQuery
  rw [countQueries_queryEdgePairs, length_list_product, Finset.length_sort]

/-- `EXHAUSTIVE-QUERY(S, 1)` on `NoThresholdQuery` makes exactly `|S|^2` queries. -/
public theorem countQueries_exhaustiveQueryNT {V : Type} [LinearOrder V]
    (oracle : {ι : Type} → NoThresholdQuery V ι → ι) (S : Finset V) :
    (exhaustiveQueryNT S).countQueries oracle = S.card * S.card := by
  unfold exhaustiveQueryNT
  rw [countQueries_queryEdgePairs, length_list_product, Finset.length_sort]

/-- `EXHAUSTIVE-QUERY(S, thr)` is sound and discovers all edges of `G[w ≥ thr]` inside `S`. -/
public theorem eval_exhaustiveQuery {V : Type} [LinearOrder V]
    (G : WeightedSimpleGraph V) (S : Finset V) (thr : ℝ) :
    IsSubEdgeMap G ((exhaustiveQuery S thr).eval G.compositeOracle) ∧
      ∀ u ∈ S, ∀ v ∈ S, (G.layer thr).Adj u v →
        (exhaustiveQuery S thr).eval G.compositeOracle s(u, v) = G.weight s(u, v) := by
  unfold exhaustiveQuery
  have h := eval_queryEdgePairs (fun u v => CompositeQuery.edgeWeight u v thr)
    G.compositeOracle G thr (fun _ _ => rfl) ((S.sort (· ≤ ·)).product (S.sort (· ≤ ·)))
  refine ⟨h.1, fun u hu v hv hadj => h.2 (u, v) ?_ hadj⟩
  rw [mem_list_product]
  exact ⟨(Finset.mem_sort (· ≤ ·)).mpr hu, (Finset.mem_sort (· ≤ ·)).mpr hv⟩

/-- `EXHAUSTIVE-QUERY(S, 1)` on `NoThresholdQuery` is sound and discovers all edges of `G[S]`. -/
public theorem eval_exhaustiveQueryNT {V : Type} [LinearOrder V]
    (G : WeightedSimpleGraph V) (S : Finset V) :
    IsSubEdgeMap G ((exhaustiveQueryNT S).eval G.noThresholdOracle) ∧
      ∀ u ∈ S, ∀ v ∈ S, G.graph.Adj u v →
        (exhaustiveQueryNT S).eval G.noThresholdOracle s(u, v) = G.weight s(u, v) := by
  unfold exhaustiveQueryNT
  have h := eval_queryEdgePairs NoThresholdQuery.edgeWeight
    G.noThresholdOracle G 1 (fun u v => G.noThresholdOracle_edgeWeight u v)
    ((S.sort (· ≤ ·)).product (S.sort (· ≤ ·)))
  refine ⟨h.1, fun u hu v hv hadj => h.2 (u, v) ?_ (by rwa [G.layer_one])⟩
  rw [mem_list_product]
  exact ⟨(Finset.mem_sort (· ≤ ·)).mpr hu, (Finset.mem_sort (· ≤ ·)).mpr hv⟩

/-! ### Algorithm 2: `FIND-CONNECTED-COMPONENTS` (`alg:components`, `main.tex:566-584`) -/

/-- Union of a list of finite vertex sets. -/
public def unionList {V : Type} [DecidableEq V] (cs : List (Finset V)) : Finset V :=
  cs.foldr (· ∪ ·) ∅

/-- Membership in `unionList cs`. -/
public theorem mem_unionList {V : Type} [DecidableEq V] {cs : List (Finset V)} {v : V} :
    v ∈ unionList cs ↔ ∃ c ∈ cs, v ∈ c := by
  induction cs with
  | nil => simp [unionList]
  | cons hd tl ih =>
    change v ∈ hd ∪ unionList tl ↔ _
    rw [Finset.mem_union, ih]
    simp

/-- Insert vertex `v` into the `j`-th component of `cs`. -/
public def insertAtComponent {V : Type} [DecidableEq V] (cs : List (Finset V)) (j : ℕ) (v : V) :
    List (Finset V) :=
  cs.modify j (insert v)

/-- One step of Algorithm 2 (`FIND-CONNECTED-COMPONENTS`, `main.tex:572-580`). -/
public def findConnectedComponentsStep {V : Type} [DecidableEq V] (thr : ℝ)
    (cs : List (Finset V)) (v : V) : Cslib.FreeM (CompositeQuery V) (List (Finset V)) := do
  let hit ← Cslib.FreeM.lift (CompositeQuery.comp v (unionList cs) thr)
  if !hit then
    pure (cs ++ [{v}])
  else
    let askPrefix : ℕ → Cslib.FreeM (CompositeQuery V) Bool := fun m =>
      (! ·) <$> Cslib.FreeM.lift (CompositeQuery.comp v (unionList (cs.take (m + 1))) thr)
    let j ← Cslib.Query.lowerBoundBy askPrefix 0 cs.length
    pure (insertAtComponent cs j v)

/-- **Algorithm 2 (`FIND-CONNECTED-COMPONENTS`, `alg:components`, `main.tex:566-584`)**: partitions
`V` into the connected components of `G[w ≥ thr]` using component queries and binary search. -/
public def findConnectedComponents {V : Type} [Fintype V] [LinearOrder V] (thr : ℝ) :
    Cslib.FreeM (CompositeQuery V) (List (Finset V)) :=
  match (Finset.univ : Finset V).sort (· ≤ ·) with
  | [] => pure []
  | v₁ :: rest => rest.foldlM (findConnectedComponentsStep thr) [{v₁}]

/-- Invariant for a partial connected-component partition of a vertex subset `seen`. -/
private def IsComponentPartition {V : Type} (H : SimpleGraph V) (seen : Finset V)
    (cs : List (Finset V)) : Prop :=
  (∀ c ∈ cs, c.Nonempty) ∧
  (∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j →
    ∀ u ∈ cs[i], ∀ w ∈ cs[j], ¬ H.Reachable u w) ∧
  (∀ c ∈ cs, ∀ u ∈ c, ∀ w ∈ c, H.Reachable u w) ∧
  (∀ v, v ∈ seen ↔ ∃ c ∈ cs, v ∈ c)

private theorem countQueries_findConnectedComponentsStep_le {V : Type} [DecidableEq V]
    (oracle : {ι : Type} → CompositeQuery V ι → ι) (thr : ℝ)
    (cs : List (Finset V)) (v : V) :
    (findConnectedComponentsStep thr cs v).countQueries oracle ≤ Nat.log 2 cs.length + 2 := by
  unfold findConnectedComponentsStep
  rw [Cslib.FreeM.countQueries_liftBind]
  split_ifs with h
  · rw [Cslib.FreeM.countQueries_pure]
    omega
  · rw [Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_pure, add_zero]
    have h1 : ∀ m, 0 ≤ m → m < cs.length →
        ((! ·) <$> Cslib.FreeM.lift (CompositeQuery.comp v
          (unionList (cs.take (m + 1))) thr)).countQueries oracle ≤ 1 := by
      intro m _ _
      rw [Cslib.FreeM.countQueries_map, Cslib.FreeM.countQueries_lift]
    have hlb := Cslib.Query.countQueries_lowerBoundBy_le oracle _ (c := 1) h1
    simp only [Nat.sub_zero, one_mul] at hlb
    omega

private theorem length_eval_findConnectedComponentsStep_le {V : Type} [DecidableEq V]
    (oracle : {ι : Type} → CompositeQuery V ι → ι) (thr : ℝ)
    (cs : List (Finset V)) (v : V) :
    ((findConnectedComponentsStep thr cs v).eval oracle).length ≤ cs.length + 1 := by
  unfold findConnectedComponentsStep
  rw [Cslib.FreeM.eval_liftBind]
  split_ifs
  · rw [Cslib.FreeM.eval_pure]; simp
  · rw [Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure]; simp [insertAtComponent]

/-- **Query complexity of Algorithm 2 (`main.tex:667`)**: `FIND-CONNECTED-COMPONENTS` uses at most
`n (⌊log₂ n⌋ + 2) = O(n log n) = Õ(n)` component queries. -/
public theorem findConnectedComponents_countQueries_le {V : Type} [Fintype V] [LinearOrder V]
    (oracle : {ι : Type} → CompositeQuery V ι → ι) (thr : ℝ) :
    (findConnectedComponents (V := V) thr).countQueries oracle ≤
      Fintype.card V * (Nat.log 2 (Fintype.card V) + 2) := by
  unfold findConnectedComponents
  have hlen : ((Finset.univ : Finset V).sort (· ≤ ·)).length = Fintype.card V := by
    rw [Finset.length_sort, Finset.card_univ]
  cases hsort : (Finset.univ : Finset V).sort (· ≤ ·) with
  | nil =>
    rw [Cslib.FreeM.countQueries_pure]
    exact Nat.zero_le _
  | cons v₁ rest =>
    rw [hsort, List.length_cons] at hlen
    have hfold : ∀ (l : List V) (cs : List (Finset V)),
        cs.length + l.length ≤ Fintype.card V →
        (l.foldlM (findConnectedComponentsStep thr) cs).countQueries oracle ≤
          l.length * (Nat.log 2 (Fintype.card V) + 2) := by
      intro l
      induction l with
      | nil =>
        intro cs _
        simp only [List.foldlM_nil, List.length_nil, zero_mul]
        rw [Cslib.FreeM.countQueries_pure]
      | cons x xs ih =>
        intro cs hbound
        simp only [List.foldlM_cons]
        rw [Cslib.FreeM.countQueries_bind]
        have hstep := countQueries_findConnectedComponentsStep_le oracle thr cs x
        have hcs_le : cs.length ≤ Fintype.card V := by
          simp only [List.length_cons] at hbound; omega
        have hlog : Nat.log 2 cs.length ≤ Nat.log 2 (Fintype.card V) :=
          Nat.log_mono_right hcs_le
        have hlen' : ((findConnectedComponentsStep thr cs x).eval oracle).length + xs.length ≤
            Fintype.card V := by
          have := length_eval_findConnectedComponentsStep_le oracle thr cs x
          simp only [List.length_cons] at hbound
          omega
        have hrest := ih _ hlen'
        rw [List.length_cons, Nat.add_mul, one_mul]
        omega
    have hres := hfold rest [{v₁}] (by simp; omega)
    calc (rest.foldlM (findConnectedComponentsStep thr) [{v₁}]).countQueries oracle
        ≤ rest.length * (Nat.log 2 (Fintype.card V) + 2) := hres
      _ ≤ Fintype.card V * (Nat.log 2 (Fintype.card V) + 2) :=
          Nat.mul_le_mul_right _ (by omega)

private theorem findConnectedComponentsStep_correct {V : Type} [DecidableEq V]
    (G : WeightedSimpleGraph V) (thr : ℝ) (seen : Finset V) (cs : List (Finset V)) (v : V)
    (hinv : IsComponentPartition (G.layer thr) seen cs) :
    IsComponentPartition (G.layer thr) (insert v seen)
      ((findConnectedComponentsStep thr cs v).eval G.compositeOracle) := by
  classical
  obtain ⟨hne, hdisj, hsame, hcov⟩ := hinv
  unfold findConnectedComponentsStep
  rw [Cslib.FreeM.eval_liftBind]
  split_ifs with hhit
  · rw [Cslib.FreeM.eval_pure]
    have hno : ∀ u ∈ unionList cs, ¬ (G.layer thr).Reachable v u := by
      intro u hu hr
      have htrue : G.compositeOracle (.comp v (unionList cs) thr) = true :=
        (G.compositeOracle_comp_eq_true_iff v (unionList cs) thr).mpr ⟨u, hu, hr⟩
      simp [htrue] at hhit
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hne c hc
      · simp only [List.mem_singleton] at hc; subst hc; exact Finset.singleton_nonempty v
    · intro i j hi hj hij u hu w hw
      rw [List.length_append, List.length_singleton] at hi hj
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi' | rfl
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
        · rw [List.getElem_append_left hi'] at hu
          rw [List.getElem_append_left hj'] at hw
          exact hdisj i j hi' hj' hij u hu w hw
        · rw [List.getElem_append_left hi'] at hu
          rw [List.getElem_append_right (le_refl _)] at hw
          simp only [Nat.sub_self, List.getElem_singleton, Finset.mem_singleton] at hw
          subst hw
          intro hru
          exact hno u (mem_unionList.mpr ⟨cs[i], List.getElem_mem hi', hu⟩) hru.symm
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | hj_eq
        · rw [List.getElem_append_right (le_refl _)] at hu
          simp only [Nat.sub_self, List.getElem_singleton, Finset.mem_singleton] at hu
          subst hu
          rw [List.getElem_append_left hj'] at hw
          exact hno w (mem_unionList.mpr ⟨cs[j], List.getElem_mem hj', hw⟩)
        · exact absurd hj_eq.symm hij
    · intro c hc u hu w hw
      rcases List.mem_append.mp hc with hc | hc
      · exact hsame c hc u hu w hw
      · simp only [List.mem_singleton] at hc; subst hc
        simp only [Finset.mem_singleton] at hu hw
        subst hu; subst hw; exact SimpleGraph.Reachable.refl _
    · intro x
      simp only [Finset.mem_insert, List.mem_append, List.mem_singleton, hcov]
      constructor
      · rintro (rfl | ⟨c, hc, hx⟩)
        · exact ⟨{x}, Or.inr rfl, Finset.mem_singleton_self x⟩
        · exact ⟨c, Or.inl hc, hx⟩
      · rintro ⟨c, hc | rfl, hx⟩
        · exact Or.inr ⟨c, hc, hx⟩
        · exact Or.inl (Finset.mem_singleton.mp hx)
  · rw [Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure]
    have hhit_true : G.compositeOracle (.comp v (unionList cs) thr) = true := by
      simpa using hhit
    obtain ⟨u₀, hu₀, hvu₀⟩ :=
      (G.compositeOracle_comp_eq_true_iff v (unionList cs) thr).mp hhit_true
    obtain ⟨c₀, hc₀, hu₀c₀⟩ := mem_unionList.mp hu₀
    obtain ⟨j₀, hj₀, hcj₀⟩ := List.mem_iff_getElem.mp hc₀
    let t : ℕ → Bool := fun m =>
      ! G.compositeOracle (.comp v (unionList (cs.take (m + 1))) thr)
    have ht_eval : (Cslib.Query.lowerBoundBy
        (fun m => (! ·) <$> Cslib.FreeM.lift (CompositeQuery.comp v
          (unionList (cs.take (m + 1))) thr)) 0 cs.length).eval G.compositeOracle =
        Cslib.Algorithms.Lean.lowerBound t 0 cs.length := by
      rw [Cslib.Query.eval_lowerBoundBy]
      refine congrArg (fun f => Cslib.Algorithms.Lean.lowerBound f 0 cs.length) (funext fun m => ?_)
      rw [Cslib.FreeM.eval_map, Cslib.FreeM.eval_lift]
    have ht_mono : ∀ m m', 0 ≤ m → m ≤ m' → m' < cs.length → t m' = true → t m = true := by
      intro m m' _ hle _ hm'
      simp only [t, Bool.not_eq_true'] at hm' ⊢
      by_contra hne
      have htrue : G.compositeOracle (.comp v (unionList (cs.take (m + 1))) thr) = true := by
        cases hq : G.compositeOracle (.comp v (unionList (cs.take (m + 1))) thr) <;>
          simp_all
      obtain ⟨w, hw, hvw⟩ := (G.compositeOracle_comp_eq_true_iff ..).mp htrue
      obtain ⟨c, hc, hwc⟩ := mem_unionList.mp hw
      have hc' : c ∈ cs.take (m' + 1) := by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
        rw [List.length_take] at hk
        rw [List.getElem_take]
        have hk' : k < (cs.take (m' + 1)).length := by rw [List.length_take]; omega
        rw [← List.getElem_take (i := k) (h := hk')]
        exact List.getElem_mem hk'
      have htrue' : G.compositeOracle (.comp v (unionList (cs.take (m' + 1))) thr) = true :=
        (G.compositeOracle_comp_eq_true_iff ..).mpr ⟨w, mem_unionList.mpr ⟨c, hc', hwc⟩, hvw⟩
      rw [htrue'] at hm'
      simp at hm'
    have hspec := Cslib.Algorithms.Lean.lowerBound_spec t ht_mono
    set j := Cslib.Algorithms.Lean.lowerBound t 0 cs.length
    have hj_false : t j₀ = false := by
      simp only [t, Bool.not_eq_false']
      have hc₀_take : cs[j₀] ∈ cs.take (j₀ + 1) := by
        have hlt : j₀ < (cs.take (j₀ + 1)).length := by rw [List.length_take]; omega
        rw [← List.getElem_take (i := j₀) (h := hlt)]
        exact List.getElem_mem hlt
      exact (G.compositeOracle_comp_eq_true_iff ..).mpr
        ⟨u₀, mem_unionList.mpr ⟨cs[j₀], hc₀_take, hcj₀ ▸ hu₀c₀⟩, hvu₀⟩
    have hj_lt : j < cs.length := by
      by_contra hge
      have hge' : cs.length ≤ j := not_lt.mp hge
      have ht_true := hspec.2.2.1 j₀ (Nat.zero_le _) (lt_of_lt_of_le hj₀ hge')
      rw [hj_false] at ht_true
      exact Bool.false_ne_true ht_true
    have hj_eq_j₀ : j = j₀ := by
      have hfj := hspec.2.2.2 j le_rfl hj_lt
      simp only [t, Bool.not_eq_false'] at hfj
      obtain ⟨w, hw, hvw⟩ := (G.compositeOracle_comp_eq_true_iff ..).mp hfj
      obtain ⟨c, hc, hwc⟩ := mem_unionList.mp hw
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      have hk_le : k ≤ j := by rw [List.length_take] at hk; omega
      have hk_lt : k < cs.length := lt_of_le_of_lt hk_le hj_lt
      rw [List.getElem_take] at hwc
      have hk_eq : k = j₀ := by
        by_contra hne_kj
        exact hdisj k j₀ hk_lt hj₀ hne_kj w hwc u₀ (hcj₀ ▸ hu₀c₀) (hvw.symm.trans hvu₀)
      subst hk_eq
      rcases lt_or_eq_of_le hk_le with hlt | heq
      · exfalso
        have htrue := hspec.2.2.1 k (Nat.zero_le _) hlt
        rw [hj_false] at htrue
        exact Bool.false_ne_true htrue
      · exact heq.symm
    rw [ht_eval]
    change IsComponentPartition (G.layer thr) (insert v seen) (insertAtComponent cs j v)
    subst hj_eq_j₀
    have hlen_mod : (insertAtComponent cs j v).length = cs.length := by
      simp [insertAtComponent]
    have hget : ∀ k (hk : k < (insertAtComponent cs j v).length),
        (insertAtComponent cs j v)[k] =
          if k = j then insert v cs[j] else cs[k]'(hlen_mod ▸ hk) := by
      intro k hk
      have hk' : k < (cs.modify j (insert v)).length := hk
      change (cs.modify j (insert v))[k]'hk' = _
      rw [List.getElem_modify]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj, Ne.symm hkj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      rw [hget k hk]
      split_ifs
      · exact Finset.insert_nonempty v _
      · exact hne _ (List.getElem_mem _)
    · intro i k hi hk hik u hu w hw
      rw [hget i hi] at hu
      rw [hget k hk] at hw
      have hi' : i < cs.length := hlen_mod ▸ hi
      have hk' : k < cs.length := hlen_mod ▸ hk
      split_ifs at hu with h1 <;> split_ifs at hw with h2
      · exact absurd (h1.trans h2.symm) hik
      · subst h1
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · intro hr
          exact hdisj j k hi' hk' hik u₀ (hcj₀ ▸ hu₀c₀) w hw (hvu₀.symm.trans hr)
        · exact hdisj j k hi' hk' hik u hu' w hw
      · subst h2
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · intro hr
          exact hdisj i j hi' hk' hik u hu u₀ (hcj₀ ▸ hu₀c₀) (hr.trans hvu₀)
        · exact hdisj i j hi' hk' hik u hu w hw'
      · exact hdisj i k hi' hk' hik u hu w hw
    · intro c hc u hu w hw
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      rw [hget k hk] at hu hw
      split_ifs at hu hw with hkj
      · subst hkj
        have hreach_v : ∀ x ∈ insert v cs[j], (G.layer thr).Reachable v x := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact SimpleGraph.Reachable.refl _
          · exact hvu₀.trans (hsame cs[j] (List.getElem_mem hj₀) u₀ (hcj₀ ▸ hu₀c₀) x hx')
        exact (hreach_v u hu).symm.trans (hreach_v w hw)
      · exact hsame cs[k] (List.getElem_mem _) u hu w hw
    · intro x
      rw [Finset.mem_insert, hcov]
      constructor
      · rintro (hxv | ⟨c, hc, hx⟩)
        · subst hxv
          refine ⟨insert x cs[j], ?_, Finset.mem_insert_self x _⟩
          have hj_m : j < (insertAtComponent cs j x).length := hlen_mod.symm ▸ hj₀
          have heq := hget j hj_m
          simp only [↓reduceIte] at heq
          rw [← heq]
          exact List.getElem_mem hj_m
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
          have hk_m : k < (insertAtComponent cs j v).length := hlen_mod.symm ▸ hk
          refine ⟨(insertAtComponent cs j v)[k], List.getElem_mem hk_m, ?_⟩
          rw [hget k hk_m]
          split_ifs
          · subst ‹k = j›; exact Finset.mem_insert_of_mem hx
          · exact hx
      · rintro ⟨c, hc, hx⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
        rw [hget k hk] at hx
        split_ifs at hx with hkj
        · rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr ⟨cs[j], List.getElem_mem hj₀, hx'⟩
        · exact Or.inr ⟨cs[k], List.getElem_mem _, hx⟩

/-- **Correctness of Algorithm 2 (`FIND-CONNECTED-COMPONENTS`, `alg:components`)**: partitions `V`
into the exact connected components of `G[w ≥ thr]`. -/
public theorem findConnectedComponents_correct {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (thr : ℝ) :
    let cs := (findConnectedComponents (V := V) thr).eval G.compositeOracle
    (∀ c ∈ cs, c.Nonempty) ∧
    (∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j → Disjoint cs[i] cs[j]) ∧
    (∀ v : V, ∃ c ∈ cs, v ∈ c) ∧
    (∀ c ∈ cs, ∀ u ∈ c, ∀ w : V, w ∈ c ↔ (G.layer thr).Reachable u w) := by
  classical
  have hpart : IsComponentPartition (G.layer thr) Finset.univ
      ((findConnectedComponents (V := V) thr).eval G.compositeOracle) := by
    unfold findConnectedComponents
    have hfold : ∀ (l : List V) (seen : Finset V) (cs : List (Finset V)),
        IsComponentPartition (G.layer thr) seen cs →
        IsComponentPartition (G.layer thr) (seen ∪ l.toFinset)
          ((l.foldlM (findConnectedComponentsStep thr) cs).eval G.compositeOracle) := by
      intro l
      induction l with
      | nil =>
        intro seen cs hinv
        simpa [Cslib.FreeM.eval_pure] using hinv
      | cons x xs ih =>
        intro seen cs hinv
        simp only [List.foldlM_cons]
        rw [Cslib.FreeM.eval_bind]
        have hstep := findConnectedComponentsStep_correct G thr seen cs x hinv
        have hset : seen ∪ (x :: xs).toFinset = insert x seen ∪ xs.toFinset := by
          ext y; simp
        rw [hset]
        exact ih (insert x seen) _ hstep
    cases hsort : (Finset.univ : Finset V).sort (· ≤ ·) with
    | nil =>
      have hemp : (Finset.univ : Finset V) = ∅ := by
        ext v
        have hmem : v ∈ (Finset.univ : Finset V).sort (· ≤ ·) :=
          (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ v)
        rw [hsort] at hmem
        exact absurd hmem List.not_mem_nil
      rw [hemp, Cslib.FreeM.eval_pure]
      exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ hi => absurd hi (by simp),
        fun _ h => absurd h List.not_mem_nil, fun _ => by simp⟩
    | cons v₁ rest =>
      have hbase : IsComponentPartition (G.layer thr) {v₁} [{v₁}] := by
        refine ⟨fun c hc => ?_, fun i j hi hj hij => ?_, fun c hc u hu w hw => ?_, fun v => ?_⟩
        · simp only [List.mem_singleton] at hc; subst hc; exact Finset.singleton_nonempty v₁
        · simp only [List.length_singleton] at hi hj; omega
        · simp only [List.mem_singleton] at hc; subst hc
          simp only [Finset.mem_singleton] at hu hw; subst hu; subst hw
          exact SimpleGraph.Reachable.refl _
        · simp
      have huniv : ({v₁} : Finset V) ∪ rest.toFinset = Finset.univ := by
        ext v
        simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, Finset.mem_univ,
          iff_true]
        have hmem : v ∈ (Finset.univ : Finset V).sort (· ≤ ·) :=
          (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ v)
        rw [hsort, List.mem_cons] at hmem
        exact hmem
      rw [← huniv]
      exact hfold rest {v₁} [{v₁}] hbase
  obtain ⟨hne, hdisj, hsame, hcov⟩ := hpart
  refine ⟨hne, ?_, fun v => (hcov v).mp (Finset.mem_univ v), ?_⟩
  · intro i j hi hj hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hdisj i j hi hj hij v hvi v hvj (SimpleGraph.Reachable.refl v)
  · intro c hc u hu w
    constructor
    · exact fun hw => hsame c hc u hu w hw
    · intro hr
      obtain ⟨c', hc', hwc'⟩ := (hcov w).mp (Finset.mem_univ w)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
      by_cases hij : i = j
      · subst hij; exact hwc'
      · exact absurd hr (hdisj i j hi hj hij u hu w hwc')

/-- Sum of component cardinalities returned by `FIND-CONNECTED-COMPONENTS` equals `|V|`. -/
public theorem findConnectedComponents_sum_card {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (thr : ℝ) :
    (((findConnectedComponents (V := V) thr).eval G.compositeOracle).map Finset.card).sum =
      Fintype.card V := by
  classical
  set cs := (findConnectedComponents (V := V) thr).eval G.compositeOracle
  obtain ⟨-, hdisj, hcov, -⟩ := findConnectedComponents_correct G thr
  have hpw : cs.Pairwise Disjoint := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    exact hdisj i j hi hj (Nat.ne_of_lt hlt)
  have hunion : unionList cs = Finset.univ := by
    ext v
    simp only [mem_unionList, Finset.mem_univ, iff_true]
    exact hcov v
  have hcard_union : ∀ (l : List (Finset V)), l.Pairwise Disjoint →
      (unionList l).card = (l.map Finset.card).sum := by
    intro l
    induction l with
    | nil => intro _; simp [unionList]
    | cons hd tl ih =>
      intro hpw'
      rw [List.pairwise_cons] at hpw'
      have hdisj_hd : Disjoint hd (unionList tl) := by
        rw [Finset.disjoint_left]
        intro x hxhd hxtl
        obtain ⟨c, hc, hxc⟩ := mem_unionList.mp hxtl
        exact Finset.disjoint_left.mp (hpw'.1 c hc) hxhd hxc
      change (hd ∪ unionList tl).card = hd.card + (tl.map Finset.card).sum
      rw [Finset.card_union_of_disjoint hdisj_hd, ih hpw'.2]
  rw [← hcard_union cs hpw, hunion, Finset.card_univ]

/-! ### Algorithm 3: `FIND-NEIGHBORS` (`alg:neighbors`, `main.tex:587-601`) -/

/-- Query open neighbors of a vertex `v` inside a candidate list `ls` via `q_w(v, ·, thr)`. -/
private noncomputable def queryNeighborsInList {V : Type} [DecidableEq V] (ls : List V)
    (v : V) (thr : ℝ) : Cslib.FreeM (CompositeQuery V) (Finset V) :=
  ls.foldlM (fun acc u => do
    let w ← Cslib.FreeM.lift (CompositeQuery.edgeWeight v u thr)
    pure (if w ≠ 0 then insert u acc else acc)) ∅

private theorem countQueries_queryNeighborsInList {V : Type} [DecidableEq V]
    (oracle : {ι : Type} → CompositeQuery V ι → ι) (ls : List V) (v : V) (thr : ℝ) :
    (queryNeighborsInList ls v thr).countQueries oracle = ls.length := by
  unfold queryNeighborsInList
  rw [Cslib.FreeM.countQueries_eq_cost_one]
  have hstep : ∀ (b : Finset V) (u : V),
      (Cslib.FreeM.lift (CompositeQuery.edgeWeight v u thr) >>= fun w =>
        pure (if w ≠ 0 then insert u b else b)).cost oracle (fun _ => (1 : ℕ)) = 1 := by
    intro b u
    rw [Cslib.FreeM.cost_liftBind, Cslib.FreeM.cost_pure, add_zero]
  rw [Cslib.FreeM.cost_foldlM oracle (fun _ => 1) _ 1 hstep]
  simp

private theorem eval_queryNeighborsInList {V : Type} [DecidableEq V]
    (G : WeightedSimpleGraph V) (ls : List V) (v : V) (thr : ℝ) :
    ∀ u : V, u ∈ (queryNeighborsInList ls v thr).eval G.compositeOracle ↔
      u ∈ ls ∧ (G.layer thr).Adj v u := by
  unfold queryNeighborsInList
  let stepFn : Finset V → V → Finset V := fun acc u =>
    if G.compositeOracle (.edgeWeight v u thr) ≠ 0 then insert u acc else acc
  have hstep : ∀ (b : Finset V) (u : V),
      (Cslib.FreeM.lift (CompositeQuery.edgeWeight v u thr) >>= fun w =>
        pure (if w ≠ 0 then insert u b else b)).eval G.compositeOracle = stepFn b u := by
    intro b u
    rw [Cslib.FreeM.eval_liftBind, Cslib.FreeM.eval_pure]
  rw [Cslib.FreeM.eval_foldlM G.compositeOracle _ stepFn hstep]
  have haux : ∀ (l : List V) (acc : Finset V) (u : V),
      u ∈ l.foldl stepFn acc ↔ u ∈ acc ∨ (u ∈ l ∧ (G.layer thr).Adj v u) := by
    intro l
    induction l with
    | nil => intro acc u; simp
    | cons hd tl ih =>
      intro acc u
      rw [List.foldl_cons, ih]
      have hne0 : G.compositeOracle (.edgeWeight v hd thr) ≠ 0 ↔ (G.layer thr).Adj v hd :=
        G.compositeOracle_edgeWeight_ne_zero_iff v hd thr
      simp only [stepFn, List.mem_cons]
      by_cases h : (G.layer thr).Adj v hd
      · rw [ite_eq_left (hne0.mpr h), Finset.mem_insert]
        constructor
        · rintro ((rfl | hu) | ⟨hutl, hadj⟩)
          · exact Or.inr ⟨Or.inl rfl, h⟩
          · exact Or.inl hu
          · exact Or.inr ⟨Or.inr hutl, hadj⟩
        · rintro (hu | ⟨rfl | hutl, hadj⟩)
          · exact Or.inl (Or.inr hu)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hutl, hadj⟩
      · rw [ite_eq_right (mt hne0.mp h)]
        constructor
        · rintro (hu | ⟨hutl, hadj⟩)
          · exact Or.inl hu
          · exact Or.inr ⟨Or.inr hutl, hadj⟩
        · rintro (hu | ⟨rfl | hutl, hadj⟩)
          · exact Or.inl hu
          · exact absurd hadj h
          · exact Or.inr ⟨hutl, hadj⟩
  intro u
  simpa using haux ls ∅ u

/-- **Algorithm 3 (`FIND-NEIGHBORS`, `alg:neighbors`, `main.tex:587-601`)**: finds all 1-hop and
2-hop neighbors of `a` inside `S` in `G[w ≥ thr]` using `(1 + deg(a)) |S|` edge-weight queries. -/
public noncomputable def findNeighbors {V : Type} [LinearOrder V] (S : Finset V) (a : V)
    (thr : ℝ) : Cslib.FreeM (CompositeQuery V) (Finset V) := do
  let ls := S.sort (· ≤ ·)
  let N1 ← queryNeighborsInList ls a thr
  (N1.sort (· ≤ ·)).foldlM (fun acc v => do
    let Nv ← queryNeighborsInList ls v thr
    pure (acc ∪ Nv)) N1

/-- Query count bound for `FIND-NEIGHBORS(S, a, thr)`: at most `(1 + D) |S|` queries whenever
`G.graph.degree a ≤ D`. -/
public theorem findNeighbors_countQueries_le {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) [DecidableRel G.graph.Adj]
    (S : Finset V) (a : V) (thr : ℝ) {D : ℕ} (hD : G.graph.degree a ≤ D) :
    (findNeighbors S a thr).countQueries G.compositeOracle ≤ (1 + D) * S.card := by
  unfold findNeighbors
  rw [Cslib.FreeM.countQueries_bind, countQueries_queryNeighborsInList, Finset.length_sort]
  rw [Cslib.FreeM.countQueries_eq_cost_one]
  have hstep : ∀ (b : Finset V) (v : V),
      (queryNeighborsInList (S.sort (· ≤ ·)) v thr >>= fun Nv => pure (b ∪ Nv)).cost
        G.compositeOracle (fun _ => (1 : ℕ)) = S.card := by
    intro b v
    rw [Cslib.FreeM.cost_bind, Cslib.FreeM.cost_pure, add_zero,
      ← Cslib.FreeM.countQueries_eq_cost_one, countQueries_queryNeighborsInList, Finset.length_sort]
  rw [Cslib.FreeM.cost_foldlM G.compositeOracle (fun _ => 1) _ S.card hstep, Finset.length_sort]
  have hN1_sub : (queryNeighborsInList (S.sort (· ≤ ·)) a thr).eval G.compositeOracle ⊆
      G.graph.neighborFinset a := by
    intro v hv
    have hadj := ((eval_queryNeighborsInList G (S.sort (· ≤ ·)) a thr v).mp hv).2
    exact (G.graph.mem_neighborFinset a v).mpr (G.layer_le thr hadj)
  have hN1_le : ((queryNeighborsInList (S.sort (· ≤ ·)) a thr).eval G.compositeOracle).card ≤ D :=
    (Finset.card_le_card hN1_sub).trans ((G.graph.card_neighborFinset_eq_degree a).trans_le hD)
  calc S.card + ((queryNeighborsInList (S.sort (· ≤ ·)) a thr).eval G.compositeOracle).card *
          S.card
      = (1 + ((queryNeighborsInList (S.sort (· ≤ ·)) a thr).eval G.compositeOracle).card) *
          S.card := by ring
    _ ≤ (1 + D) * S.card := Nat.mul_le_mul_right S.card (Nat.add_le_add_left hN1_le 1)

/-- **Correctness of Algorithm 3 (`FIND-NEIGHBORS`)**: on any connected component `S` of
`G[w ≥ thr]` with `a ∈ S` and `2 ≤ |S|`, `findNeighbors S a thr` returns the exact closed 2-hop
neighborhood `N_2(a)` in `G[w ≥ thr]`. -/
public theorem findNeighbors_eq_twoHopNeighborhood {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (S : Finset V) (a : V) (thr : ℝ)
    (ha : a ∈ S) (hcard : 2 ≤ S.card)
    (hcomp : ∀ u ∈ S, ∀ w : V, w ∈ S ↔ (G.layer thr).Reachable u w) :
    (findNeighbors S a thr).eval G.compositeOracle = twoHopNeighborhood (G.layer thr) a := by
  classical
  unfold findNeighbors
  rw [Cslib.FreeM.eval_bind]
  set N1 := (queryNeighborsInList (S.sort (· ≤ ·)) a thr).eval G.compositeOracle
  have hN1_mem : ∀ v, v ∈ N1 ↔ v ∈ S ∧ (G.layer thr).Adj a v := by
    intro v
    rw [eval_queryNeighborsInList, Finset.mem_sort]
  let stepFn : Finset V → V → Finset V :=
    fun acc v => acc ∪ (queryNeighborsInList (S.sort (· ≤ ·)) v thr).eval G.compositeOracle
  have hstep : ∀ (b : Finset V) (v : V),
      (queryNeighborsInList (S.sort (· ≤ ·)) v thr >>= fun Nv => pure (b ∪ Nv)).eval
        G.compositeOracle = stepFn b v := by
    intro b v
    rw [Cslib.FreeM.eval_bind, Cslib.FreeM.eval_pure]
  rw [Cslib.FreeM.eval_foldlM G.compositeOracle _ stepFn hstep]
  have hfold : ∀ (l : List V) (acc : Finset V) (u : V),
      u ∈ l.foldl stepFn acc ↔
        u ∈ acc ∨ ∃ v ∈ l, u ∈ S ∧ (G.layer thr).Adj v u := by
    intro l
    induction l with
    | nil => intro acc u; simp
    | cons hd tl ih =>
      intro acc u
      rw [List.foldl_cons, ih]
      simp only [stepFn, Finset.mem_union, eval_queryNeighborsInList, Finset.mem_sort,
        List.mem_cons]
      constructor
      · rintro ((hu | ⟨huS, hadj⟩) | ⟨v, hvtl, huS, hadj⟩)
        · exact Or.inl hu
        · exact Or.inr ⟨hd, Or.inl rfl, huS, hadj⟩
        · exact Or.inr ⟨v, Or.inr hvtl, huS, hadj⟩
      · rintro (hu | ⟨v, rfl | hvtl, huS, hadj⟩)
        · exact Or.inl (Or.inl hu)
        · exact Or.inl (Or.inr ⟨huS, hadj⟩)
        · exact Or.inr ⟨v, hvtl, huS, hadj⟩
  have hex_adj : ∃ v ∈ S, (G.layer thr).Adj a v := by
    obtain ⟨x, hxS, y, hyS, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have ⟨b, hbS, hba⟩ : ∃ b ∈ S, b ≠ a := by
      by_cases hxa : x = a
      · exact ⟨y, hyS, fun h => hxy (hxa.trans h.symm)⟩
      · exact ⟨x, hxS, hxa⟩
    obtain ⟨p⟩ := (hcomp a ha b).mp hbS
    cases p with
    | nil => exact absurd rfl hba
    | cons hadj _ =>
      exact ⟨_, (hcomp a ha _).mpr hadj.reachable, hadj⟩
  ext u
  rw [hfold, mem_twoHopNeighborhood_iff]
  constructor
  · rintro (hu1 | ⟨v, hv1, _, huv⟩)
    · exact (mem_twoHopNeighborhood_iff _ _ _).mp
        (adj_mem_twoHopNeighborhood ((hN1_mem u).mp hu1).2)
    · have hav := ((hN1_mem v).mp ((Finset.mem_sort (· ≤ ·)).mp hv1)).2
      exact (mem_twoHopNeighborhood_iff _ _ _).mp (two_step_mem_twoHopNeighborhood hav huv)
  · intro hed
    have hne_top : (G.layer thr).edist a u ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
    have hlen : p.length ≤ 2 := by
      rw [← hp] at hed
      exact_mod_cast hed
    cases p with
    | nil =>
      obtain ⟨v, hvS, hav⟩ := hex_adj
      right
      exact ⟨v, (Finset.mem_sort (· ≤ ·)).mpr ((hN1_mem v).mpr ⟨hvS, hav⟩), ha, hav.symm⟩
    | cons haw q =>
      cases q with
      | nil =>
        left
        exact (hN1_mem _).mpr ⟨(hcomp a ha _).mpr haw.reachable, haw⟩
      | cons hwz q2 =>
        cases q2 with
        | nil =>
          right
          exact ⟨_, (Finset.mem_sort (· ≤ ·)).mpr
            ((hN1_mem _).mpr ⟨(hcomp a ha _).mpr haw.reachable, haw⟩),
            (hcomp a ha _).mpr (haw.reachable.trans hwz.reachable), hwz⟩
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen
          omega

/-! ### Distance-table and closer-sample counting subroutines -/

/-- Query distances `q_d(a, v)` for all `(a, v) ∈ A' × c`, updating `dA` and `distTable`. -/
public def queryDistProduct {V : Type} {Q : Type → Type} [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (A' c : Finset V)
    (dA : V → WithTop ℝ) (distTable : V → V → WithTop ℝ) :
    Cslib.FreeM Q ((V → WithTop ℝ) × (V → V → WithTop ℝ)) :=
  ((A'.sort (· ≤ ·)).product (c.sort (· ≤ ·))).foldlM
    (fun st p => do
      let d ← Cslib.FreeM.lift (askD p.1 p.2)
      pure (fun v => if v = p.2 then min (st.1 v) d else st.1 v,
        fun a v => if a = p.1 ∧ v = p.2 then d else st.2 a v))
    (dA, distTable)

/-- Query count of `queryDistProduct`: exactly `|A'| * |c|`. -/
public theorem countQueries_queryDistProduct {V : Type} {Q : Type → Type} [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι)
    (A' c : Finset V) (dA : V → WithTop ℝ) (distTable : V → V → WithTop ℝ) :
    (queryDistProduct askD A' c dA distTable).countQueries oracle = A'.card * c.card := by
  unfold queryDistProduct
  rw [Cslib.FreeM.countQueries_eq_cost_one]
  have hstep : ∀ (st : (V → WithTop ℝ) × (V → V → WithTop ℝ)) (p : V × V),
      (Cslib.FreeM.lift (askD p.1 p.2) >>= fun d =>
        pure (fun v => if v = p.2 then min (st.1 v) d else st.1 v,
          fun a v => if a = p.1 ∧ v = p.2 then d else st.2 a v)).cost oracle
        (fun _ => (1 : ℕ)) = 1 := by
    intro st p
    rw [Cslib.FreeM.cost_liftBind, Cslib.FreeM.cost_pure, add_zero]
  rw [Cslib.FreeM.cost_foldlM oracle (fun _ => 1) _ 1 hstep]
  rw [length_list_product, Finset.length_sort, Finset.length_sort, smul_eq_mul, mul_one]

/-- Exact evaluation of `queryDistProduct`: updates `dA v` to `d(A ∪ A', v)` and records
`distTable a v = d(a, v)` for all `a ∈ A ∪ A', v ∈ c`. -/
public theorem eval_queryDistProduct {V : Type} {Q : Type → Type} [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι)
    (G : WeightedSimpleGraph V) (thr : ℝ)
    (horacle : ∀ u v, oracle (askD u v) = G.layerDist thr u v)
    (A A' c : Finset V) (dA : V → WithTop ℝ) (distTable : V → V → WithTop ℝ)
    (hdA : ∀ v ∈ c, dA v = G.layerDistSet thr A v)
    (hdt : ∀ a ∈ A, ∀ v ∈ c, distTable a v = G.layerDist thr a v) :
    let res := (queryDistProduct askD A' c dA distTable).eval oracle
    (∀ v ∈ c, res.1 v = G.layerDistSet thr (A ∪ A') v) ∧
    (∀ a ∈ A ∪ A', ∀ v ∈ c, res.2 a v = G.layerDist thr a v) := by
  classical
  unfold queryDistProduct
  let stepFn : ((V → WithTop ℝ) × (V → V → WithTop ℝ)) → V × V →
      ((V → WithTop ℝ) × (V → V → WithTop ℝ)) :=
    fun st p =>
      (fun v => if v = p.2 then min (st.1 v) (oracle (askD p.1 p.2)) else st.1 v,
       fun a v => if a = p.1 ∧ v = p.2 then oracle (askD p.1 p.2) else st.2 a v)
  have hstep : ∀ st p,
      (Cslib.FreeM.lift (askD p.1 p.2) >>= fun d =>
        pure (fun v => if v = p.2 then min (st.1 v) d else st.1 v,
          fun a v => if a = p.1 ∧ v = p.2 then d else st.2 a v)).eval oracle = stepFn st p := by
    intro st p
    rw [Cslib.FreeM.eval_liftBind, Cslib.FreeM.eval_pure]
  rw [Cslib.FreeM.eval_foldlM oracle _ stepFn hstep]
  have hfold : ∀ (l : List (V × V)) (st : (V → WithTop ℝ) × (V → V → WithTop ℝ)),
      (∀ v, (l.foldl stepFn st).1 v =
        min (st.1 v) (((l.filter (fun p => p.2 = v)).map (fun p => oracle (askD p.1 p.2))).foldr
          min ⊤)) ∧
      (∀ a v, (l.foldl stepFn st).2 a v =
        if (a, v) ∈ l then oracle (askD a v) else st.2 a v) := by
    intro l
    induction l with
    | nil =>
      intro st
      exact ⟨fun v => by simp, fun a v => by simp⟩
    | cons hd tl ih =>
      intro st
      obtain ⟨h1, h2⟩ := ih (stepFn st hd)
      refine ⟨fun v => ?_, fun a v => ?_⟩
      · rw [List.foldl_cons, h1 v]
        simp only [stepFn, List.filter_cons]
        by_cases hv : hd.2 = v
        · subst hv
          simp [min_assoc]
        · have hv' : v ≠ hd.2 := Ne.symm hv
          simp [hv, hv']
      · rw [List.foldl_cons, h2 a v]
        by_cases htl : (a, v) ∈ tl
        · simp [htl]
        · simp only [htl, ↓reduceIte, List.mem_cons, or_false, stepFn]
          by_cases hhd : (a, v) = hd
          · subst hhd; simp
          · have hneq : ¬ (a = hd.1 ∧ v = hd.2) := fun ⟨h1', h2'⟩ => hhd (Prod.ext h1' h2')
            simp [hhd, hneq]
  obtain ⟨h1, h2⟩ := hfold ((A'.sort (· ≤ ·)).product (c.sort (· ≤ ·))) (dA, distTable)
  refine ⟨fun v hv => ?_, fun a ha v hv => ?_⟩
  · rw [h1 v]
    dsimp only
    rw [hdA v hv, G.layerDistSet_union thr A A' v]
    congr 1
    have hfoldr_inf : ∀ (l : List (V × V)),
        (l.map (fun p => oracle (askD p.1 p.2))).foldr min ⊤ =
          l.toFinset.inf (fun p => oracle (askD p.1 p.2)) := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih => simp [ih]
    rw [hfoldr_inf]
    apply le_antisymm
    · by_cases hA'ne : A'.Nonempty
      · obtain ⟨a', ha', heq⟩ := G.exists_layerDist_eq_layerDistSet thr hA'ne v
        rw [← heq]
        have hmem : (a', v) ∈ (((A'.sort (· ≤ ·)).product (c.sort (· ≤ ·))).filter
            (fun p => p.2 = v)).toFinset := by
          simp only [List.mem_toFinset, List.mem_filter, mem_list_product, decide_eq_true_eq]
          exact ⟨⟨(Finset.mem_sort (· ≤ ·)).mpr ha', (Finset.mem_sort (· ≤ ·)).mpr hv⟩, trivial⟩
        exact (Finset.inf_le hmem).trans_eq (horacle a' v)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hA'ne, G.layerDistSet_empty]
        exact le_top
    · refine Finset.le_inf fun p hp => ?_
      rcases p with ⟨p1, p2⟩
      simp only [List.mem_toFinset, List.mem_filter, mem_list_product, decide_eq_true_eq] at hp
      obtain ⟨⟨hp1, _⟩, rfl⟩ := hp
      rw [horacle]
      exact G.layerDistSet_le thr ((Finset.mem_sort (· ≤ ·)).mp hp1) p2
  · rw [h2 a v]
    by_cases ha' : a ∈ A'
    · have hmem : (a, v) ∈ (A'.sort (· ≤ ·)).product (c.sort (· ≤ ·)) := by
        rw [mem_list_product]
        exact ⟨(Finset.mem_sort (· ≤ ·)).mpr ha', (Finset.mem_sort (· ≤ ·)).mpr hv⟩
      rw [ite_eq_left hmem, horacle]
    · have hnot : (a, v) ∉ (A'.sort (· ≤ ·)).product (c.sort (· ≤ ·)) := by
        rw [mem_list_product]
        intro h; exact ha' ((Finset.mem_sort (· ≤ ·)).mp h.1)
      rw [ite_eq_right hnot]
      have haA : a ∈ A := (Finset.mem_union.mp ha).resolve_right ha'
      exact hdt a haA v hv

/-- Query distances `q_d(b, v)` for all `(b, v) ∈ B × c`, returning `b ↦ v ↦ d(b, v)`. -/
public def queryDistFromSet {V : Type} {Q : Type → Type} [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (B c : Finset V) :
    Cslib.FreeM Q (V → V → WithTop ℝ) :=
  ((B.sort (· ≤ ·)).product (c.sort (· ≤ ·))).foldlM
    (fun tbl p => do
      let d ← Cslib.FreeM.lift (askD p.1 p.2)
      pure (fun b v => if b = p.1 ∧ v = p.2 then d else tbl b v))
    (fun _ _ => ⊤)

/-- `queryDistFromSet B c` issues exactly `|B| * |c|` queries. -/
public theorem countQueries_queryDistFromSet {V : Type} {Q : Type → Type} [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι) (B c : Finset V) :
    (queryDistFromSet askD B c).countQueries oracle = B.card * c.card := by
  unfold queryDistFromSet
  rw [Cslib.FreeM.countQueries_eq_cost_one]
  have hstep : ∀ (tbl : V → V → WithTop ℝ) (p : V × V),
      (Cslib.FreeM.lift (askD p.1 p.2) >>= fun d =>
        pure (fun b v => if b = p.1 ∧ v = p.2 then d else tbl b v)).cost oracle
        (fun _ => (1 : ℕ)) = 1 := by
    intro tbl p
    rw [Cslib.FreeM.cost_liftBind, Cslib.FreeM.cost_pure, add_zero]
  rw [Cslib.FreeM.cost_foldlM oracle (fun _ => 1) _ 1 hstep]
  rw [length_list_product, Finset.length_sort, Finset.length_sort, smul_eq_mul, mul_one]

/-- Exact evaluation of `queryDistFromSet B c`: returns `oracle (askD b v)` on `B × c`. -/
public theorem eval_queryDistFromSet {V : Type} {Q : Type → Type} [LinearOrder V]
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι) (B c : Finset V) :
    ∀ b ∈ B, ∀ v ∈ c, (queryDistFromSet askD B c).eval oracle b v = oracle (askD b v) := by
  classical
  unfold queryDistFromSet
  let stepFn : (V → V → WithTop ℝ) → V × V → V → V → WithTop ℝ :=
    fun tbl p b v => if b = p.1 ∧ v = p.2 then oracle (askD p.1 p.2) else tbl b v
  have hstep : ∀ tbl p,
      (Cslib.FreeM.lift (askD p.1 p.2) >>= fun d =>
        pure (fun b v => if b = p.1 ∧ v = p.2 then d else tbl b v)).eval oracle = stepFn tbl p :=
    by
      intro tbl p
      rw [Cslib.FreeM.eval_liftBind, Cslib.FreeM.eval_pure]
  rw [Cslib.FreeM.eval_foldlM oracle _ stepFn hstep]
  have hfold : ∀ (l : List (V × V)) (tbl : V → V → WithTop ℝ) (b v : V),
      l.foldl stepFn tbl b v = if (b, v) ∈ l then oracle (askD b v) else tbl b v := by
    intro l
    induction l with
    | nil => intro tbl b v; simp
    | cons hd tl ih =>
      intro tbl b v
      rw [List.foldl_cons, ih]
      by_cases htl : (b, v) ∈ tl
      · simp [htl]
      · simp only [htl, ↓reduceIte, List.mem_cons, or_false, stepFn]
        by_cases hhd : (b, v) = hd
        · subst hhd; simp
        · have hneq : ¬ (b = hd.1 ∧ v = hd.2) := fun ⟨h1, h2⟩ => hhd (Prod.ext h1 h2)
          simp [hhd, hneq]
  intro b hb v hv
  rw [hfold]
  have hmem : (b, v) ∈ (B.sort (· ≤ ·)).product (c.sort (· ≤ ·)) := by
    rw [mem_list_product]
    exact ⟨(Finset.mem_sort (· ≤ ·)).mpr hb, (Finset.mem_sort (· ≤ ·)).mpr hv⟩
  rw [ite_eq_left hmem]

/-- Query distances `q_d(X i, w)` for `i : Fin T` and count how many satisfy
`q_d(X i, w) < dA (X i)` (`main.tex:616-617`). -/
public noncomputable def countCloserSamples {V : Type} {Q : Type → Type}
    (askD : V → V → Q (WithTop ℝ)) (dA : V → WithTop ℝ) (w : V) {T : ℕ}
    (X : Fin T → V) : Cslib.FreeM Q ℕ :=
  (List.finRange T).foldlM (fun acc i => do
    let d ← Cslib.FreeM.lift (askD (X i) w)
    pure (if d < dA (X i) then acc + 1 else acc)) 0

/-- `countCloserSamples` issues exactly `T` distance queries. -/
public theorem countQueries_countCloserSamples {V : Type} {Q : Type → Type}
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι)
    (dA : V → WithTop ℝ) (w : V) {T : ℕ} (X : Fin T → V) :
    (countCloserSamples askD dA w X).countQueries oracle = T := by
  unfold countCloserSamples
  rw [Cslib.FreeM.countQueries_eq_cost_one]
  have hstep : ∀ (b : ℕ) (i : Fin T),
      (Cslib.FreeM.lift (askD (X i) w) >>= fun d =>
        pure (if d < dA (X i) then b + 1 else b)).cost oracle (fun _ => (1 : ℕ)) = 1 := by
    intro b i
    rw [Cslib.FreeM.cost_liftBind, Cslib.FreeM.cost_pure, add_zero]
  rw [Cslib.FreeM.cost_foldlM oracle (fun _ => 1) _ 1 hstep]
  simp

/-- Exact evaluation of `countCloserSamples`: equals `|{i : Fin T | d(X i, w) < dA (X i)}|`. -/
public theorem eval_countCloserSamples {V : Type} {Q : Type → Type}
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι)
    (dA : V → WithTop ℝ) (w : V) {T : ℕ} (X : Fin T → V) :
    (countCloserSamples askD dA w X).eval oracle =
      (Finset.univ.filter (fun i : Fin T => oracle (askD (X i) w) < dA (X i))).card := by
  classical
  unfold countCloserSamples
  let stepFn : ℕ → Fin T → ℕ :=
    fun acc i => if oracle (askD (X i) w) < dA (X i) then acc + 1 else acc
  have hstep : ∀ (b : ℕ) (i : Fin T),
      (Cslib.FreeM.lift (askD (X i) w) >>= fun d =>
        pure (if d < dA (X i) then b + 1 else b)).eval oracle = stepFn b i := by
    intro b i
    rw [Cslib.FreeM.eval_liftBind, Cslib.FreeM.eval_pure]
  rw [Cslib.FreeM.eval_foldlM oracle _ stepFn hstep]
  have hfold : ∀ (l : List (Fin T)) (acc : ℕ),
      l.foldl stepFn acc = acc + (l.countP (fun i => decide (oracle (askD (X i) w) < dA (X i)))) :=
    by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons hd tl ih =>
        intro acc
        simp only [List.foldl_cons, ih, stepFn, List.countP_cons]
        by_cases h : oracle (askD (X hd) w) < dA (X hd)
        · simp only [h, ↓reduceIte, decide_true]; omega
        · simp [h]
  rw [hfold, zero_add]
  have hcp : ((List.finRange T).countP (fun i => decide (oracle (askD (X i) w) < dA (X i)))) =
      (Finset.univ.filter (fun i : Fin T => oracle (askD (X i) w) < dA (X i))).card := by
    rw [List.countP_eq_length_filter]
    have hnodup : (List.finRange T).Nodup := List.nodup_finRange T
    have hnd := hnodup.filter (fun i => decide (oracle (askD (X i) w) < dA (X i)))
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i
    simp
  exact hcp

end Papers.arxiv_2511_14882
