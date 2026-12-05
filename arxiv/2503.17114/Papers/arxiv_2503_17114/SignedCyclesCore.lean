module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Core Graph Representation, Paths, Cycles, and Rotation for Signed Bipartite Graphs

This module provides the data representations, graph invariants, simple path/cycle weight lemmas,
cycle rotation invariance, and basic polynomial-time graph operations used across
`SignedCyclesBFS.lean`, `SignedCyclesMenger.lean`, and `SignedCycles.lean`.

## Main definitions

* `Papers.arxiv_2503_17114.WEdge`, `WGraph`, `encWGraph`: explicit list-encoded simple
  bipartite `{1, 3}`-weighted graphs (`Bool` weight `true ↔ 1`, `false ↔ 3`).
* `Papers.arxiv_2503_17114.ValidWGraph`, `ValidDense`: structural and density invariants
  (`2 ≤ |V| ∧ 3 * |V| < 2 * |E| + 4`).
* `Papers.arxiv_2503_17114.IsSimplePath`, `IsSimpleCycle`, `IsZeroMod4Cycle`, `pathWeight`,
  `cycleWeight`: simple paths, simple cycles, and their weights modulo `4`.
* `Papers.arxiv_2503_17114.rotateLeft`, `rotateTo`, `indexOfNat`, `takeUpTo`: cyclic rotation
  and subpath-slicing helpers together with polynomial-time computability certificates.
-/

public section

namespace Papers.arxiv_2503_17114

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Weighted Simple Bipartite Graph Representation -/

/-- An undirected `{1, 3}`-weighted edge `(u, v, pos)` with canonical orientation `u < v`.
Weight is `1` when `pos = true` and `3` when `pos = false`. -/
abbrev WEdge := ℕ × ℕ × Bool

/-- A simple bipartite `{1, 3}`-weighted graph `(verts, color, edges)`. -/
abbrev WGraph := List ℕ × List Bool × List WEdge

/-- Encoding of `WEdge` for multi-tape Turing machines. -/
@[expose]
def encWEdge : WEdge ↪ List Bool :=
  encPair encNat (encPair encNat encBool)

/-- Length formula for `encWEdge`. -/
theorem length_encWEdge (e : WEdge) :
    (encWEdge e).length = 2 * (encNat e.1).length + 1 + (2 * (encNat e.2.1).length + 2) := by
  simp only [encWEdge, length_encPair, encBool_apply, List.length_singleton]

/-- Encoding of `WGraph` for multi-tape Turing machines. -/
@[expose]
def encWGraph : WGraph ↪ List Bool :=
  encPair (encList encNat) (encPair (encList encBool) (encList encWEdge))

/-- Length formula for `encWGraph`. -/
theorem length_encWGraph (G : WGraph) :
    (encWGraph G).length = 2 * (encList encNat G.1).length + 1 +
      (2 * (encList encBool G.2.1).length + 1 + (encList encWEdge G.2.2).length) := by
  simp only [encWGraph, length_encPair]

/-- Weight modulo `4` of a boolean edge sign (`true ↦ 1`, `false ↦ 3`). -/
@[expose]
def boolWeight (b : Bool) : ℕ := if b then 1 else 3

/-- Weight of a positive sign (`true`). -/
@[simp] theorem boolWeight_true : boolWeight true = 1 := rfl

/-- Weight of a negative sign (`false`). -/
@[simp] theorem boolWeight_false : boolWeight false = 3 := rfl

/-- Canonical undirected endpoints match `(a, b)`. -/
@[expose]
def edgeMatches (a b : ℕ) (e : WEdge) : Bool :=
  (e.1 == a && e.2.1 == b) || (e.1 == b && e.2.1 == a)

/-- Characterization of `edgeMatches a b e = true`. -/
theorem edgeMatches_eq_true_iff (a b : ℕ) (e : WEdge) :
    edgeMatches a b e = true ↔ (e.1 = a ∧ e.2.1 = b) ∨ (e.1 = b ∧ e.2.1 = a) := by
  simp [edgeMatches]

/-- Decidable adjacency test in an edge list. -/
@[expose]
def hasEdge (edges : List WEdge) (a b : ℕ) : Bool :=
  edges.any (edgeMatches a b)

/-- Weight of edge `{a, b}` in `edges` (returns `0` if absent). -/
@[expose]
def edgeWeightOf (edges : List WEdge) (a b : ℕ) : ℕ :=
  (edges.find? (edgeMatches a b)).elim 0 fun e => boolWeight e.2.2

/-- Degree of vertex `v` in `edges`. -/
@[expose]
def vertDeg (edges : List WEdge) (v : ℕ) : ℕ :=
  (edges.filter fun e => e.1 == v || e.2.1 == v).length

/-- Filter-length expression for `vertDeg`. -/
theorem vertDeg_eq_filter_length (edges : List WEdge) (v : ℕ) :
    vertDeg edges v = (edges.filter fun e => e.1 == v || e.2.1 == v).length := rfl

/-- Induced edge list on a vertex subset `vs`. -/
@[expose]
def inducedEdges (edges : List WEdge) (vs : List ℕ) : List WEdge :=
  edges.filter fun e => vs.contains e.1 && vs.contains e.2.1

/-- `inducedEdges` on the empty edge list is empty. -/
@[simp] theorem inducedEdges_nil (vs : List ℕ) : inducedEdges [] vs = [] := rfl

/-- `inducedEdges` on a cons edge list. -/
theorem inducedEdges_cons (e : WEdge) (es : List WEdge) (vs : List ℕ) :
    inducedEdges (e :: es) vs =
      if vs.contains e.1 && vs.contains e.2.1 then e :: inducedEdges es vs
      else inducedEdges es vs := by
  simp [inducedEdges, List.filter_cons]

/-- Canonicalized edge `(min a b, max a b, pos)`. -/
@[expose]
def mkWEdge (a b : ℕ) (pos : Bool) : WEdge :=
  if a < b then (a, b, pos) else (b, a, pos)

/-- Branch expansion of `mkWEdge`. -/
theorem mkWEdge_eq_ite (a b : ℕ) (pos : Bool) :
    mkWEdge a b pos = if a < b then (a, b, pos) else (b, a, pos) := rfl

/-- Validity invariant for a simple bipartite `{1, 3}`-weighted graph. -/
@[expose]
def ValidWGraph (G : WGraph) : Prop :=
  G.1.Nodup ∧
  (∀ v ∈ G.1, v < G.2.1.length) ∧
  (G.2.2.map fun e => (e.1, e.2.1)).Nodup ∧
  ∀ e ∈ G.2.2,
    e.1 < e.2.1 ∧ e.1 ∈ G.1 ∧ e.2.1 ∈ G.1 ∧
      G.2.1.getD e.1 false ≠ G.2.1.getD e.2.1 false

/-- Density invariant preserved across all forward reduction steps. -/
@[expose]
def ValidDense (G : WGraph) : Prop :=
  ValidWGraph G ∧ 2 ≤ G.1.length ∧ 3 * G.1.length < 2 * G.2.2.length + 4

theorem edgeMatches_comm (a b : ℕ) (e : WEdge) : edgeMatches a b e = edgeMatches b a e := by
  simp only [edgeMatches, Bool.or_comm]

theorem hasEdge_comm (edges : List WEdge) (a b : ℕ) : hasEdge edges a b = hasEdge edges b a := by
  unfold hasEdge
  congr 1; funext e; exact edgeMatches_comm a b e

theorem edgeWeightOf_comm (edges : List WEdge) (a b : ℕ) :
    edgeWeightOf edges a b = edgeWeightOf edges b a := by
  unfold edgeWeightOf
  congr 1; congr 1; funext e; exact edgeMatches_comm a b e

theorem hasEdge_iff {edges : List WEdge} {a b : ℕ} :
    hasEdge edges a b = true ↔
      ∃ e ∈ edges, (e.1 = a ∧ e.2.1 = b) ∨ (e.1 = b ∧ e.2.1 = a) := by
  simp [hasEdge, edgeMatches]

theorem hasEdge_irrefl {G : WGraph} (hG : ValidWGraph G) (v : ℕ) :
    hasEdge G.2.2 v v = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hasEdge_iff.mp h
  · have := (hG.2.2.2 e he).1; omega
  · have := (hG.2.2.2 e he).1; omega

theorem edge_eq_of_endpoints_eq {G : WGraph} (hG : ValidWGraph G) {e₁ e₂ : WEdge}
    (h1 : e₁ ∈ G.2.2) (h2 : e₂ ∈ G.2.2) (hp : (e₁.1, e₁.2.1) = (e₂.1, e₂.2.1)) :
    e₁ = e₂ := by
  have hndE : G.2.2.Nodup := List.Nodup.of_map _ hG.2.2.1
  exact (List.nodup_map_iff_inj_on hndE).mp hG.2.2.1 e₁ h1 e₂ h2 hp

theorem edgeWeightOf_of_mem {G : WGraph} (hG : ValidWGraph G) {e : WEdge} (he : e ∈ G.2.2) :
    edgeWeightOf G.2.2 e.1 e.2.1 = boolWeight e.2.2 := by
  unfold edgeWeightOf
  have hmatch : edgeMatches e.1 e.2.1 e = true := by simp [edgeMatches]
  cases hf : G.2.2.find? (edgeMatches e.1 e.2.1) with
  | none =>
    exact absurd hmatch (by simpa using List.find?_eq_none.mp hf e he)
  | some e' =>
    have he'_mem := List.mem_of_find?_eq_some hf
    have he'_m := List.find?_some hf
    have hlt := (hG.2.2.2 e he).1
    have hlt' := (hG.2.2.2 e' he'_mem).1
    simp only [edgeMatches, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he'_m
    have hp : (e'.1, e'.2.1) = (e.1, e.2.1) := by
      rcases he'_m with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · omega
    exact congrArg (fun x : WEdge => boolWeight x.2.2) (edge_eq_of_endpoints_eq hG he'_mem he hp)

theorem edgeWeightOf_odd {edges : List WEdge} {a b : ℕ} (h : hasEdge edges a b = true) :
    edgeWeightOf edges a b = 1 ∨ edgeWeightOf edges a b = 3 := by
  obtain ⟨e, he, h0⟩ := hasEdge_iff.mp h
  unfold edgeWeightOf
  cases hf : edges.find? (edgeMatches a b) with
  | none =>
    have hm : edgeMatches a b e = true := by simp [edgeMatches, h0]
    exact absurd hm (by simpa using List.find?_eq_none.mp hf e he)
  | some e' =>
    cases e'.2.2 <;> simp [boolWeight]

theorem color_ne_of_hasEdge {G : WGraph} (hG : ValidWGraph G) {a b : ℕ}
    (h : hasEdge G.2.2 a b = true) :
    G.2.1.getD a false ≠ G.2.1.getD b false := by
  obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hasEdge_iff.mp h
  · exact (hG.2.2.2 e he).2.2.2
  · exact (hG.2.2.2 e he).2.2.2.symm

theorem validWGraph_induced {G : WGraph} (hG : ValidWGraph G) {vs : List ℕ}
    (hnd : vs.Nodup) (hsub : ∀ v ∈ vs, v ∈ G.1) :
    ValidWGraph (vs, G.2.1, inducedEdges G.2.2 vs) := by
  refine ⟨hnd, fun v hv => hG.2.1 v (hsub v hv), ?_, ?_⟩
  · have hsubl : (inducedEdges G.2.2 vs).Sublist G.2.2 := List.filter_sublist
    exact hG.2.2.1.sublist (hsubl.map _)
  · intro e he
    simp only [inducedEdges, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at he
    have heG := hG.2.2.2 e he.1
    exact ⟨heG.1, he.2.1, he.2.2, heG.2.2.2⟩

/-- In any valid simple bipartite graph on `n` vertices, `4 * |E| ≤ n ^ 2`. -/
theorem four_mul_edges_le_sq {G : WGraph} (hG : ValidWGraph G) :
    4 * G.2.2.length ≤ G.1.length ^ 2 := by
  let L := G.1.filter fun v => decide (G.2.1.getD v false = false)
  let R := G.1.filter fun v => decide (G.2.1.getD v false = true)
  have hLR_len : L.length + R.length = G.1.length := by
    have h : ∀ l : List ℕ,
        (l.filter fun v => decide (G.2.1.getD v false = false)).length +
          (l.filter fun v => decide (G.2.1.getD v false = true)).length = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        cases hca : G.2.1.getD a false
        · simp only [List.filter_cons, hca, decide_true, ↓reduceIte, Bool.false_eq_true,
            decide_false, List.length_cons]
          omega
        · simp only [List.filter_cons, hca, Bool.true_eq_false, decide_false, Bool.false_eq_true,
            ↓reduceIte, decide_true, List.length_cons]
          omega
    exact h G.1
  let mapPair : WEdge → ℕ × ℕ := fun e =>
    if G.2.1.getD e.1 false = false then (e.1, e.2.1) else (e.2.1, e.1)
  have hmem : ∀ e ∈ G.2.2, mapPair e ∈ L.product R := by
    intro e he
    have heG := hG.2.2.2 e he
    dsimp only [L, R, mapPair]
    cases hc1 : G.2.1.getD e.1 false <;> cases hc2 : G.2.1.getD e.2.1 false
    · exact absurd (hc1.trans hc2.symm) heG.2.2.2
    · simp only [↓reduceIte]
      exact List.mem_product.mpr ⟨List.mem_filter.mpr ⟨heG.2.1, by rw [hc1]; rfl⟩,
        List.mem_filter.mpr ⟨heG.2.2.1, by rw [hc2]; rfl⟩⟩
    · simp only [Bool.true_eq_false, ↓reduceIte]
      exact List.mem_product.mpr ⟨List.mem_filter.mpr ⟨heG.2.2.1, by rw [hc2]; rfl⟩,
        List.mem_filter.mpr ⟨heG.2.1, by rw [hc1]; rfl⟩⟩
    · exact absurd (hc1.trans hc2.symm) heG.2.2.2
  have hnodup : (G.2.2.map mapPair).Nodup := by
    have hndE : G.2.2.Nodup := List.Nodup.of_map _ hG.2.2.1
    rw [List.nodup_map_iff_inj_on hndE]
    intro e₁ he1 e₂ he2 hEq
    have h1 := (hG.2.2.2 e₁ he1).1
    have h2 := (hG.2.2.2 e₂ he2).1
    dsimp only [mapPair] at hEq
    have hp : (e₁.1, e₁.2.1) = (e₂.1, e₂.2.1) := by
      split_ifs at hEq
      · exact hEq
      · simp only [Prod.mk.injEq] at hEq; omega
      · simp only [Prod.mk.injEq] at hEq; omega
      · simp only [Prod.mk.injEq] at hEq; exact Prod.ext hEq.2 hEq.1
    exact edge_eq_of_endpoints_eq hG he1 he2 hp
  have hsub : (G.2.2.map mapPair).length ≤ (L.product R).length :=
    List.Nodup.length_le_of_subset hnodup (fun p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      exact hmem e he)
  have hprod_len : (L.product R).length = L.length * R.length := by
    simp [List.product]
  rw [List.length_map, hprod_len] at hsub
  have hsq : 4 * (L.length * R.length) ≤ (L.length + R.length) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((L.length : ℤ) - R.length)]
  rw [hLR_len] at hsq
  omega

/-- Every `ValidDense` graph has at least `5` vertices. -/
theorem five_le_verts_of_validDense {G : WGraph} (hG : ValidDense G) : 5 ≤ G.1.length := by
  have h4 := four_mul_edges_le_sq hG.1
  have h2 := hG.2.1
  have hd := hG.2.2
  by_contra hlt
  have hle : G.1.length ≤ 4 := by omega
  interval_cases h : G.1.length <;> omega

/-! ### 2. Simple Paths, Simple Cycles, Rotation, and Weight Modulo 4 -/

/-- Adjacent pairs along a vertex list `[v_0, v_1, ..., v_k]`. -/
@[expose]
def pathAdjPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: pathAdjPairs (b :: rest)

/-- `pathAdjPairs` of the empty list is empty. -/
@[simp] theorem pathAdjPairs_nil : pathAdjPairs [] = [] := rfl

/-- `pathAdjPairs` of a singleton list is empty. -/
@[simp] theorem pathAdjPairs_singleton (a : ℕ) : pathAdjPairs [a] = [] := rfl

/-- `pathAdjPairs` on a list of length at least `2`. -/
@[simp] theorem pathAdjPairs_cons_cons (a b : ℕ) (rest : List ℕ) :
    pathAdjPairs (a :: b :: rest) = (a, b) :: pathAdjPairs (b :: rest) := rfl

/-- Total weight of a path `p` in `edges`. -/
@[expose]
def pathWeight (edges : List WEdge) (p : List ℕ) : ℕ :=
  (pathAdjPairs p).foldl (fun acc uv => acc + edgeWeightOf edges uv.1 uv.2) 0

/-- Fold formula for `pathWeight`. -/
theorem pathWeight_eq_foldl (edges : List WEdge) (p : List ℕ) :
    pathWeight edges p =
      (pathAdjPairs p).foldl (fun acc uv => acc + edgeWeightOf edges uv.1 uv.2) 0 := rfl

/-- `IsSimplePath vs edges p a b` holds when `p` is a nonempty duplicate-free path in `(vs, edges)`
from `a` to `b`. -/
@[expose]
def IsSimplePath (vs : List ℕ) (edges : List WEdge) (p : List ℕ) (a b : ℕ) : Prop :=
  p.Nodup ∧
  p.head? = some a ∧
  p.getLast? = some b ∧
  (∀ v ∈ p, v ∈ vs) ∧
  ∀ uv ∈ pathAdjPairs p, hasEdge edges uv.1 uv.2 = true

/-- Cyclic adjacent pairs along a vertex list `[c_0, ..., c_{k-1}]`. -/
@[expose]
def cycleAdjPairs (c : List ℕ) : List (ℕ × ℕ) :=
  match c with
  | [] => []
  | a :: _ => pathAdjPairs (c ++ [a])

/-- `cycleAdjPairs` of the empty list is empty. -/
@[simp] theorem cycleAdjPairs_nil : cycleAdjPairs [] = [] := rfl

/-- `cycleAdjPairs` of a nonempty list appends its head to close the cycle. -/
@[simp] theorem cycleAdjPairs_cons (a : ℕ) (rest : List ℕ) :
    cycleAdjPairs (a :: rest) = pathAdjPairs ((a :: rest) ++ [a]) := rfl

/-- Total weight of a cycle `c` in `edges`. -/
@[expose]
def cycleWeight (edges : List WEdge) (c : List ℕ) : ℕ :=
  (cycleAdjPairs c).foldl (fun acc uv => acc + edgeWeightOf edges uv.1 uv.2) 0

/-- Fold formula for `cycleWeight`. -/
theorem cycleWeight_eq_foldl (edges : List WEdge) (c : List ℕ) :
    cycleWeight edges c =
      (cycleAdjPairs c).foldl (fun acc uv => acc + edgeWeightOf edges uv.1 uv.2) 0 := rfl

/-- `IsSimpleCycle G c` holds when `c` is a valid simple cycle of length `≥ 3` in `G`. -/
@[expose]
def IsSimpleCycle (G : WGraph) (c : List ℕ) : Prop :=
  3 ≤ c.length ∧
  c.Nodup ∧
  (∀ v ∈ c, v ∈ G.1) ∧
  ∀ uv ∈ cycleAdjPairs c, hasEdge G.2.2 uv.1 uv.2 = true

/-- `IsZeroMod4Cycle G c` is a valid simple cycle of length `≥ 4` and weight `≡ 0 (mod 4)`. -/
@[expose]
def IsZeroMod4Cycle (G : WGraph) (c : List ℕ) : Prop :=
  IsSimpleCycle G c ∧ 4 ≤ c.length ∧ cycleWeight G.2.2 c % 4 = 0

theorem pathAdjPairs_append (p q : List ℕ) (x : ℕ) (hp : p.getLast? = some x)
    (hq : q.head? = some x) :
    pathAdjPairs (p ++ q.tail) = pathAdjPairs p ++ pathAdjPairs q := by
  induction p with
  | nil => simp at hp
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hp
      subst hp
      cases q with
      | nil => simp at hq
      | cons b r =>
        simp only [List.head?_cons, Option.some.injEq] at hq
        subst hq
        simp [pathAdjPairs]
    | cons b r =>
      have hlast : (b :: r).getLast? = some x := by simpa using hp
      have ih' := ih hlast
      simp only [List.cons_append, pathAdjPairs, List.cons.injEq, true_and]
      exact ih'

theorem pathAdjPairs_reverse (p : List ℕ) :
    pathAdjPairs p.reverse = (pathAdjPairs p).reverse.map Prod.swap := by
  induction p with
  | nil => simp [pathAdjPairs]
  | cons a t ih =>
    cases t with
    | nil => simp [pathAdjPairs]
    | cons b r =>
      have hlast : (b :: r).reverse.getLast? = some b := by simp
      have hhead : [b, a].head? = some b := rfl
      have h1 : (a :: b :: r).reverse = (b :: r).reverse ++ [b, a].tail := by
        simp [List.reverse_cons]
      rw [h1, pathAdjPairs_append _ _ b hlast hhead, ih]
      simp [pathAdjPairs, List.reverse_cons, List.map_append]

theorem foldl_add_weight (edges : List WEdge) (l : List (ℕ × ℕ)) (init : ℕ) :
    l.foldl (fun acc uv => acc + edgeWeightOf edges uv.1 uv.2) init =
      init + l.foldl (fun acc uv => acc + edgeWeightOf edges uv.1 uv.2) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + edgeWeightOf edges a.1 a.2), ih (edgeWeightOf edges a.1 a.2)]
    omega

theorem pathWeight_append (edges : List WEdge) (p q : List ℕ) (x : ℕ)
    (hp : p.getLast? = some x) (hq : q.head? = some x) :
    pathWeight edges (p ++ q.tail) = pathWeight edges p + pathWeight edges q := by
  unfold pathWeight
  rw [pathAdjPairs_append p q x hp hq, List.foldl_append, foldl_add_weight]

theorem pathWeight_reverse (edges : List WEdge) (p : List ℕ) :
    pathWeight edges p.reverse = pathWeight edges p := by
  unfold pathWeight
  rw [pathAdjPairs_reverse]
  have hrev : ∀ l : List (ℕ × ℕ),
      (l.reverse.map Prod.swap).foldl (fun acc uv => acc + edgeWeightOf edges uv.1 uv.2) 0 =
        l.foldl (fun acc uv => acc + edgeWeightOf edges uv.1 uv.2) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rcases a with ⟨u, v⟩
      simp only [List.reverse_cons, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil, Prod.swap_prod_mk, edgeWeightOf_comm, Nat.zero_add]
      rw [ih, foldl_add_weight edges t (edgeWeightOf edges u v)]
      omega
  exact hrev (pathAdjPairs p)

theorem IsSimplePath.reverse {vs : List ℕ} {edges : List WEdge} {p : List ℕ} {a b : ℕ}
    (hp : IsSimplePath vs edges p a b) :
    IsSimplePath vs edges p.reverse b a := by
  obtain ⟨hnd, hh, hl, hmem, hadj⟩ := hp
  refine ⟨List.nodup_reverse.mpr hnd, by simpa [List.head?_reverse] using hl,
    by simpa [List.getLast?_reverse] using hh, fun v hv => hmem v (List.mem_reverse.mp hv), ?_⟩
  intro uv huv
  rw [pathAdjPairs_reverse, List.mem_map] at huv
  obtain ⟨pq, hpq, rfl⟩ := huv
  rw [Prod.swap_prod_mk, hasEdge_comm]
  exact hadj pq (List.mem_reverse.mp hpq)

theorem IsSimplePath.append {vs : List ℕ} {edges : List WEdge} {p q : List ℕ} {a x b : ℕ}
    (hp : IsSimplePath vs edges p a x) (hq : IsSimplePath vs edges q x b)
    (hdisj : ∀ v ∈ p, v ∈ q → v = x) :
    IsSimplePath vs edges (p ++ q.tail) a b := by
  obtain ⟨hpnd, hph, hpl, hpm, hpa⟩ := hp
  obtain ⟨hqnd, hqh, hql, hqm, hqa⟩ := hq
  cases q with
  | nil => simp at hqh
  | cons y r =>
    simp only [List.head?_cons, Option.some.injEq] at hqh
    subst y
    have hnd_r : r.Nodup := (List.nodup_cons.mp hqnd).2
    have hnot_x : x ∉ r := (List.nodup_cons.mp hqnd).1
    have hnd : (p ++ r).Nodup := List.nodup_append.mpr ⟨hpnd, hnd_r, fun u hu v hv huv => by
      subst huv
      have hux := hdisj u hu (List.mem_cons_of_mem x hv)
      subst hux; exact hnot_x hv⟩
    have hhead : (p ++ r).head? = some a := by
      cases p with
      | nil => simp at hph
      | cons c s => simpa using hph
    have hlast : (p ++ r).getLast? = some b := by
      cases r with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hql
        subst hql; simpa using hpl
      | cons z s =>
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z s)]
        simpa using hql
    refine ⟨hnd, hhead, hlast, fun v hv => ?_, fun uv huv => ?_⟩
    · rcases List.mem_append.mp hv with hv | hv
      · exact hpm v hv
      · exact hqm v (List.mem_cons_of_mem x hv)
    · rw [pathAdjPairs_append p (x :: r) x hpl rfl] at huv
      rcases List.mem_append.mp huv with huv | huv
      · exact hpa uv huv
      · exact hqa uv huv

/-- Combining two internally disjoint `a`-to-`b` simple paths (not both length `2`) gives a simple
cycle whose weight equals the sum of their weights. -/
theorem isSimpleCycle_of_two_paths {G : WGraph} {p q : List ℕ} {a b : ℕ}
    (hp : IsSimplePath G.1 G.2.2 p a b) (hq : IsSimplePath G.1 G.2.2 q a b)
    (hab : a ≠ b) (hlen : 3 ≤ p.length ∨ 3 ≤ q.length)
    (hdisj : ∀ v ∈ p, v ∈ q → v = a ∨ v = b) :
    let c := p.dropLast ++ q.reverse.dropLast
    IsSimpleCycle G c ∧
      cycleWeight G.2.2 c = pathWeight G.2.2 p + pathWeight G.2.2 q := by
  intro c
  have hqr := hq.reverse
  obtain ⟨hpnd, hph, hpl, hpm, hpa⟩ := hp
  obtain ⟨hqnd, hqh, hql, hqm, hqa⟩ := hqr
  have hp_ne : p ≠ [] := fun h => by simp [h] at hph
  have hq_ne : q.reverse ≠ [] := fun h => by simp [h] at hqh
  have hp_eq : p.dropLast ++ [b] = p := by
    have := List.dropLast_append_getLast hp_ne
    have hgb : p.getLast hp_ne = b := by
      have h1 := List.getLast?_eq_some_getLast hp_ne
      rw [hpl, Option.some.injEq] at h1; exact h1.symm
    rwa [hgb] at this
  have hqr_eq : q.reverse.dropLast ++ [a] = q.reverse := by
    have := List.dropLast_append_getLast hq_ne
    have hga : q.reverse.getLast hq_ne = a := by
      have h1 := List.getLast?_eq_some_getLast hq_ne
      rw [hql, Option.some.injEq] at h1; exact h1.symm
    rwa [hga] at this
  have hp2 : 2 ≤ p.length := by
    cases p with
    | nil => simp at hph
    | cons x t =>
      cases t with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hph
        simp only [List.getLast?_singleton, Option.some.injEq] at hpl
        exact absurd (hph.symm.trans hpl) hab
      | cons _ _ => simp
  have hq2 : 2 ≤ q.length := by
    have : 2 ≤ q.reverse.length := by
      cases hqr_eq' : q.reverse with
      | nil => simp [hqr_eq'] at hqh
      | cons x t =>
        cases t with
        | nil =>
          rw [hqr_eq'] at hqh hql
          simp only [List.head?_cons, Option.some.injEq] at hqh
          simp only [List.getLast?_singleton, Option.some.injEq] at hql
          exact absurd (hql.symm.trans hqh) hab
        | cons _ _ => simp
    simpa using this
  have hc_len : 3 ≤ c.length := by
    dsimp only [c]
    rw [List.length_append, List.length_dropLast, List.length_dropLast, List.length_reverse]
    rcases hlen with h | h <;> omega
  have hp_dl_nd : p.dropLast.Nodup := hpnd.sublist (List.dropLast_sublist p)
  have hqr_dl_nd : q.reverse.dropLast.Nodup := hqnd.sublist (List.dropLast_sublist q.reverse)
  have hb_not_pdl : b ∉ p.dropLast := by
    intro hb
    have := List.nodup_append.mp (hp_eq ▸ hpnd)
    exact this.2.2 b hb b (List.mem_singleton.mpr rfl) rfl
  have ha_not_qdl : a ∉ q.reverse.dropLast := by
    intro ha
    have := List.nodup_append.mp (hqr_eq ▸ hqnd)
    exact this.2.2 a ha a (List.mem_singleton.mpr rfl) rfl
  have hc_nd : c.Nodup := by
    refine List.nodup_append.mpr ⟨hp_dl_nd, hqr_dl_nd, fun u hu v hv huv => ?_⟩
    subst huv
    have hup : u ∈ p := List.mem_of_mem_dropLast hu
    have huq : u ∈ q := List.mem_reverse.mp (List.mem_of_mem_dropLast hv)
    rcases hdisj u hup huq with rfl | rfl
    · exact ha_not_qdl hv
    · exact hb_not_pdl hu
  have hc_head : c.head? = some a := by
    have hpdl_ne : p.dropLast ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [List.length_dropLast, List.length_nil] at this; omega
    dsimp only [c]
    rw [List.head?_append_of_ne_nil _ hpdl_ne]
    cases hpdl : p.dropLast with
    | nil => exact absurd hpdl hpdl_ne
    | cons x s =>
      rw [hpdl] at hp_eq
      have : p.head? = some x := by rw [← hp_eq]; simp
      rw [hph] at this; exact this.symm
  have hc_app : c ++ [a] = p ++ q.reverse.tail := by
    dsimp only [c]
    have hqr_head : q.reverse = b :: q.reverse.tail := by
      cases h : q.reverse with
      | nil => simp [h] at hqh
      | cons x t =>
        rw [h] at hqh; simp only [List.head?_cons, Option.some.injEq] at hqh
        subst hqh; rfl
    calc
      p.dropLast ++ q.reverse.dropLast ++ [a]
        = p.dropLast ++ (q.reverse.dropLast ++ [a]) := List.append_assoc _ _ _
      _ = p.dropLast ++ q.reverse := by rw [hqr_eq]
      _ = p.dropLast ++ (b :: q.reverse.tail) := by rw [← hqr_head]
      _ = (p.dropLast ++ [b]) ++ q.reverse.tail := by simp [List.append_assoc]
      _ = p ++ q.reverse.tail := by rw [hp_eq]
  have hc_adj_eq : cycleAdjPairs c = pathAdjPairs p ++ pathAdjPairs q.reverse := by
    cases hc_eq : c with
    | nil => simp [hc_eq] at hc_head
    | cons x s =>
      rw [hc_eq] at hc_head
      simp only [List.head?_cons, Option.some.injEq] at hc_head
      subst hc_head
      simp only [cycleAdjPairs]
      rw [← hc_eq, hc_app]
      exact pathAdjPairs_append p q.reverse b hpl hqh
  refine ⟨⟨hc_len, hc_nd, fun v hv => ?_, fun uv huv => ?_⟩, ?_⟩
  · rcases List.mem_append.mp hv with hv | hv
    · exact hpm v (List.mem_of_mem_dropLast hv)
    · exact hqm v (List.mem_of_mem_dropLast hv)
  · rw [hc_adj_eq] at huv
    rcases List.mem_append.mp huv with huv | huv
    · exact hpa uv huv
    · exact hqa uv huv
  · unfold cycleWeight
    rw [hc_adj_eq, List.foldl_append, foldl_add_weight, ← pathWeight, ← pathWeight,
      pathWeight_reverse]

private theorem pathWeight_parity_aux {G : WGraph} (hG : ValidWGraph G) (p : List ℕ) (a b : ℕ)
    (hhead : p.head? = some a) (hlast : p.getLast? = some b)
    (hadj : ∀ uv ∈ pathAdjPairs p, hasEdge G.2.2 uv.1 uv.2 = true) :
    pathWeight G.2.2 p % 2 = (p.length - 1) % 2 ∧
      ((G.2.1.getD a false == G.2.1.getD b false) = decide (p.length % 2 = 1)) := by
  induction p generalizing a with
  | nil => simp at hhead
  | cons u t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [pathWeight, pathAdjPairs]
    | cons v r =>
      have huv : hasEdge G.2.2 u v = true := hadj (u, v) (by simp [pathAdjPairs])
      have hne := color_ne_of_hasEdge hG huv
      have hodd := edgeWeightOf_odd huv
      have hlast' : (v :: r).getLast? = some b := by simpa using hlast
      have hadj' : ∀ uv ∈ pathAdjPairs (v :: r), hasEdge G.2.2 uv.1 uv.2 = true :=
        fun uv huv' => hadj uv (List.mem_cons_of_mem _ huv')
      obtain ⟨hih1, hih2⟩ := ih v rfl hlast' hadj'
      have hpw : pathWeight G.2.2 (u :: v :: r) =
          edgeWeightOf G.2.2 u v + pathWeight G.2.2 (v :: r) := by
        unfold pathWeight
        simp only [pathAdjPairs, List.foldl_cons, Nat.zero_add]
        exact foldl_add_weight G.2.2 (pathAdjPairs (v :: r)) _
      constructor
      · rw [hpw]
        simp only [List.length_cons] at hih1 ⊢
        rcases hodd with hw | hw <;> omega
      · simp only [List.length_cons] at hih2 ⊢
        cases hcu : G.2.1.getD u false <;> cases hcv : G.2.1.getD v false <;>
          cases hcb : G.2.1.getD b false <;> simp_all <;> omega

/-- Along any valid path in a bipartite graph, the path parity determines endpoint color equality
and equals the parity of `pathWeight`. -/
theorem pathWeight_parity {G : WGraph} (hG : ValidWGraph G) {p : List ℕ} {a b : ℕ}
    (hp : IsSimplePath G.1 G.2.2 p a b) :
    pathWeight G.2.2 p % 2 = (p.length - 1) % 2 ∧
      ((G.2.1.getD a false == G.2.1.getD b false) = decide (p.length % 2 = 1)) :=
  pathWeight_parity_aux hG p a b hp.2.1 hp.2.2.1 hp.2.2.2.2

/-- Every simple cycle in a bipartite graph has even length `≥ 4` and even total weight. -/
theorem cycleWeight_even {G : WGraph} (hG : ValidWGraph G) {c : List ℕ} (hc : IsSimpleCycle G c) :
    4 ≤ c.length ∧ c.length % 2 = 0 ∧ cycleWeight G.2.2 c % 2 = 0 := by
  obtain ⟨hlen, hnd, hmem, hadj⟩ := hc
  cases c with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      have hlast : (a :: b :: r).getLast? = some ((a :: b :: r).getLast (by simp)) :=
        List.getLast?_eq_some_getLast (by simp)
      set last := (a :: b :: r).getLast (by simp)
      have hpa : pathAdjPairs ((a :: b :: r) ++ [a]) =
          pathAdjPairs (a :: b :: r) ++ [(last, a)] := by
        have h := pathAdjPairs_append (a :: b :: r) [last, a] last hlast rfl
        simpa [pathAdjPairs] using h
      have hp : IsSimplePath G.1 G.2.2 (a :: b :: r) a last :=
        ⟨hnd, rfl, hlast, hmem, fun uv huv => hadj uv (by
          simp only [cycleAdjPairs, hpa]; exact List.mem_append_left _ huv)⟩
      have hclose : hasEdge G.2.2 last a = true := hadj (last, a) (by
        simp only [cycleAdjPairs, hpa]; exact List.mem_append_right _ (by simp))
      obtain ⟨hpar1, hpar2⟩ := pathWeight_parity hG hp
      have hne := color_ne_of_hasEdge hG hclose
      have hodd := edgeWeightOf_odd hclose
      have hlen_even : (a :: b :: r).length % 2 = 0 := by
        cases hca : G.2.1.getD a false <;> cases hcl : G.2.1.getD last false <;>
          simp_all
      have hcw : cycleWeight G.2.2 (a :: b :: r) =
          pathWeight G.2.2 (a :: b :: r) + edgeWeightOf G.2.2 last a := by
        unfold cycleWeight pathWeight
        simp only [cycleAdjPairs, hpa, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by omega, hlen_even, ?_⟩
      rw [hcw]
      rcases hodd with hw | hw <;> omega

/-- Rotate a list left by `k` positions. -/
@[expose]
def rotateLeft (c : List ℕ) (k : ℕ) : List ℕ :=
  c.drop k ++ c.take k

/-- Index of the first occurrence of `x` in `l` (returns `l.length` if absent). -/
@[expose]
def indexOfNat (l : List ℕ) (x : ℕ) : ℕ :=
  l.idxOf x

/-- Rotate a cycle so vertex `u` appears at index `0` (unchanged if `u ∉ c`). -/
@[expose]
def rotateTo (u : ℕ) (c : List ℕ) : List ℕ :=
  rotateLeft c (indexOfNat c u)

/-- Prefix of `p` up to and including the first occurrence of `w`. -/
@[expose]
def takeUpTo (p : List ℕ) (w : ℕ) : List ℕ :=
  p.take (indexOfNat p w + 1)

theorem indexOfNat_eq_idxOf (l : List ℕ) (x : ℕ) : indexOfNat l x = l.idxOf x := rfl

/-- Rotating left by `0` leaves a list unchanged. -/
@[simp] theorem rotateLeft_zero (c : List ℕ) : rotateLeft c 0 = c := by
  simp [rotateLeft]

/-- Rotating the empty list returns the empty list. -/
@[simp] theorem rotateLeft_nil (k : ℕ) : rotateLeft [] k = [] := by
  simp [rotateLeft]

/-- Rotating a cons list left by `1` moves its head to the end. -/
theorem rotateLeft_one_cons (a : ℕ) (rest : List ℕ) : rotateLeft (a :: rest) 1 = rest ++ [a] := rfl

/-- Drop-append-take formula for `rotateLeft`. -/
theorem rotateLeft_eq_drop_append_take (c : List ℕ) (k : ℕ) :
    rotateLeft c k = c.drop k ++ c.take k := rfl

/-- `rotateLeft` preserves list length. -/
@[simp] theorem length_rotateLeft (c : List ℕ) (k : ℕ) : (rotateLeft c k).length = c.length := by
  simp [rotateLeft]; omega

/-- `rotateLeft` preserves list membership. -/
theorem mem_rotateLeft_iff {c : List ℕ} {k x : ℕ} : x ∈ rotateLeft c k ↔ x ∈ c := by
  rw [rotateLeft, List.mem_append]
  constructor
  · rintro (h | h)
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h
  · intro hx
    have hsplit := List.take_append_drop k c
    rw [← hsplit, List.mem_append] at hx
    exact hx.symm

/-- `rotateTo` in terms of `rotateLeft` and `indexOfNat`. -/
theorem rotateTo_eq_rotateLeft (u : ℕ) (c : List ℕ) :
    rotateTo u c = rotateLeft c (indexOfNat c u) := rfl

/-- `rotateTo` preserves list length. -/
@[simp] theorem length_rotateTo (u : ℕ) (c : List ℕ) : (rotateTo u c).length = c.length :=
  length_rotateLeft c (indexOfNat c u)

/-- `rotateTo` preserves list membership. -/
theorem mem_rotateTo_iff {u x : ℕ} {c : List ℕ} : x ∈ rotateTo u c ↔ x ∈ c :=
  mem_rotateLeft_iff

/-- Prefix formula for `takeUpTo`. -/
theorem takeUpTo_eq_take (p : List ℕ) (w : ℕ) :
    takeUpTo p w = p.take (indexOfNat p w + 1) := rfl

theorem rotateLeft_one_cycleAdjPairs (a b : ℕ) (r : List ℕ) :
    cycleAdjPairs ((b :: r) ++ [a]) = (cycleAdjPairs (a :: b :: r)).drop 1 ++ [(a, b)] := by
  have h1 : cycleAdjPairs (a :: b :: r) = (a, b) :: pathAdjPairs ((b :: r) ++ [a]) := by
    simp [cycleAdjPairs]
  have h2 : cycleAdjPairs ((b :: r) ++ [a]) = pathAdjPairs ((b :: r) ++ [a]) ++ [(a, b)] := by
    simp only [cycleAdjPairs, List.cons_append]
    have hlast : ((b :: r) ++ [a]).getLast? = some a := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a [])]; rfl
    have h := pathAdjPairs_append ((b :: r) ++ [a]) [a, b] a hlast rfl
    simpa [pathAdjPairs, List.append_assoc] using h
  rw [h1, h2]
  simp

theorem rotateLeft_succ (c : List ℕ) (k : ℕ) (hk : k < c.length) :
    rotateLeft c (k + 1) = rotateLeft (rotateLeft c k) 1 := by
  have hdrop : c.drop k = c[k] :: c.drop (k + 1) := (List.cons_getElem_drop_succ (h := hk)).symm
  have htake : c.take (k + 1) = c.take k ++ [c[k]] := List.take_succ_eq_append_getElem hk
  simp only [rotateLeft, hdrop, htake, List.cons_append, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.append_assoc]

theorem isSimpleCycle_rotateLeft {G : WGraph} {c : List ℕ} (hc : IsSimpleCycle G c) (k : ℕ)
    (hk : k ≤ c.length) :
    IsSimpleCycle G (rotateLeft c k) ∧
      cycleWeight G.2.2 (rotateLeft c k) = cycleWeight G.2.2 c := by
  induction k with
  | zero =>
    simp only [rotateLeft, List.drop_zero, List.take_zero, List.append_nil]
    exact ⟨hc, trivial⟩
  | succ k ih =>
    obtain ⟨hc', hw'⟩ := ih (by omega)
    rw [rotateLeft_succ c k (by omega)]
    cases hd : rotateLeft c k with
    | nil => rw [hd] at hc'; have := hc'.1; simp at this
    | cons a t =>
      cases t with
      | nil => rw [hd] at hc'; have := hc'.1; simp at this
      | cons b r =>
        rw [hd] at hc' hw'
        obtain ⟨hdlen, hdnd, hdmem, hdadj⟩ := hc'
        have hrot : rotateLeft (a :: b :: r) 1 = (b :: r) ++ [a] := by simp [rotateLeft]
        rw [hrot]
        have hcap := rotateLeft_one_cycleAdjPairs a b r
        have hcap1 : cycleAdjPairs (a :: b :: r) =
            (a, b) :: (cycleAdjPairs (a :: b :: r)).drop 1 := by
          simp [cycleAdjPairs]
        refine ⟨⟨by simpa using hdlen, ?_, ?_, ?_⟩, ?_⟩
        · have hnd' := List.nodup_cons.mp hdnd
          exact List.nodup_append.mpr ⟨hnd'.2, List.nodup_singleton a, fun x hx y hy hxy => by
            simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact hnd'.1 hx⟩
        · intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact hdmem v (List.mem_cons_of_mem a hv)
          · simp only [List.mem_singleton] at hv; subst v; exact hdmem a (by simp)
        · intro uv huv
          rw [hcap] at huv
          rcases List.mem_append.mp huv with huv | huv
          · exact hdadj uv (by rw [hcap1]; exact List.mem_cons_of_mem _ huv)
          · simp only [List.mem_singleton] at huv; subst huv
            exact hdadj (a, b) (by rw [hcap1]; exact List.mem_cons_self)
        · rw [← hw']
          unfold cycleWeight
          rw [hcap, List.foldl_append, List.foldl_cons, List.foldl_nil]
          conv_rhs => rw [hcap1]
          simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_add_weight G.2.2 ((cycleAdjPairs (a :: b :: r)).drop 1)
            (edgeWeightOf G.2.2 a b)]
          omega

theorem rotateTo_head {c : List ℕ} {u : ℕ} (hu : u ∈ c) :
    (rotateTo u c).head? = some u := by
  unfold rotateTo rotateLeft indexOfNat
  have hlt : c.idxOf u < c.length := List.idxOf_lt_length_iff.mpr hu
  rw [← List.cons_getElem_drop_succ (h := hlt), List.getElem_idxOf hlt]
  rfl

theorem isSimpleCycle_rotateTo {G : WGraph} {c : List ℕ} (hc : IsSimpleCycle G c) (u : ℕ) :
    IsSimpleCycle G (rotateTo u c) ∧ cycleWeight G.2.2 (rotateTo u c) = cycleWeight G.2.2 c := by
  unfold rotateTo indexOfNat
  exact isSimpleCycle_rotateLeft hc _ List.idxOf_le_length

/-! ### 3. Polynomial-Time Computability Helpers for Graph Operations -/

@[fun_prop]
theorem computableInPolyTime_edgeMatches :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × WEdge => edgeMatches p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encWEdge) encBool := by
  have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × WEdge => p.1.1)
      (encPair (encPair encNat encNat) encWEdge) encNat :=
    (fst encNat encNat).comp (fst _ _)
  have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × WEdge => p.1.2)
      (encPair (encPair encNat encNat) encWEdge) encNat :=
    (snd encNat encNat).comp (fst _ _)
  have he1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × WEdge => p.2.1)
      (encPair (encPair encNat encNat) encWEdge) encNat :=
    (fst encNat (encPair encNat encBool)).comp (snd _ _)
  have he2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × WEdge => p.2.2.1)
      (encPair (encPair encNat encNat) encWEdge) encNat :=
    (fst encNat encBool).comp ((snd encNat (encPair encNat encBool)).comp (snd _ _))
  unfold edgeMatches
  exact bool_or' (bool_and' (he1.beq ha) (he2.beq hb)) (bool_and' (he1.beq hb) (he2.beq ha))

@[fun_prop]
theorem computableInPolyTime_hasEdge :
    ComputableInPolyTime (fun p : List WEdge × (ℕ × ℕ) => hasEdge p.1 p.2.1 p.2.2)
      (encPair (encList encWEdge) (encPair encNat encNat)) encBool := by
  unfold hasEdge
  refine anyWithInput (fst _ _) ?_
  exact computableInPolyTime_edgeMatches.comp
    (((snd (encList encWEdge) (encPair encNat encNat)).comp (fst _ _)).prod (snd _ _))

@[fun_prop]
theorem computableInPolyTime_edgeWeightOf :
    ComputableInPolyTime (fun p : List WEdge × (ℕ × ℕ) => edgeWeightOf p.1 p.2.1 p.2.2)
      (encPair (encList encWEdge) (encPair encNat encNat)) encNat := by
  unfold edgeWeightOf boolWeight
  have hfind : ComputableInPolyTime
      (fun p : List WEdge × (ℕ × ℕ) => p.1.find? (edgeMatches p.2.1 p.2.2))
      (encPair (encList encWEdge) (encPair encNat encNat)) (encOption encWEdge) := by
    refine findWithInput (fst _ _) ?_
    exact computableInPolyTime_edgeMatches.comp
      (((snd (encList encWEdge) (encPair encNat encNat)).comp (fst _ _)).prod (snd _ _))
  exact optionElimWithInput hfind (const 0)
    (((snd encNat encBool).comp ((snd encNat (encPair encNat encBool)).comp (snd _ _))).ite
      (const 1) (const 3))

@[fun_prop]
theorem computableInPolyTime_indexOfNat :
    ComputableInPolyTime (fun p : List ℕ × ℕ => indexOfNat p.1 p.2)
      (encPair (encList encNat) encNat) encUnary := by
  unfold indexOfNat
  exact idxOfWithInput (fst _ _) (snd _ _)

@[fun_prop]
theorem computableInPolyTime_rotateLeft :
    ComputableInPolyTime (fun p : List ℕ × ℕ => rotateLeft p.1 p.2)
      (encPair (encList encNat) encUnary) (encList encNat) := by
  unfold rotateLeft
  exact (listAppend encNat).comp
    ((listDropWithInput (fst _ _) (snd _ _)).prod (listTakeWithInput (fst _ _) (snd _ _)))

@[fun_prop]
theorem computableInPolyTime_rotateTo :
    ComputableInPolyTime (fun p : ℕ × List ℕ => rotateTo p.1 p.2)
      (encPair encNat (encList encNat)) (encList encNat) := by
  unfold rotateTo
  exact computableInPolyTime_rotateLeft.comp
    ((snd encNat (encList encNat)).prod
      (computableInPolyTime_indexOfNat.comp ((snd _ _).prod (fst _ _))))

@[fun_prop]
theorem computableInPolyTime_takeUpTo :
    ComputableInPolyTime (fun p : List ℕ × ℕ => takeUpTo p.1 p.2)
      (encPair (encList encNat) encNat) (encList encNat) := by
  unfold takeUpTo
  exact listTakeWithInput (fst _ _) (unary_succ.comp computableInPolyTime_indexOfNat)

@[fun_prop]
theorem computableInPolyTime_pathWeight :
    ComputableInPolyTime (fun p : List WEdge × List ℕ => pathWeight p.1 p.2)
      (encPair (encList encWEdge) (encList encNat)) encNat := by
  have hrewrite : ∀ (edges : List WEdge) (p : List ℕ),
      pathWeight edges p =
        (p.foldl (fun (st : Option ℕ × ℕ) v =>
          st.1.elim (some v, st.2) fun u => (some v, st.2 + edgeWeightOf edges u v))
          (none, 0)).2 := by
    intro edges p
    have haux : ∀ (l : List ℕ) (u acc : ℕ),
        (l.foldl (fun (st : Option ℕ × ℕ) v =>
          st.1.elim (some v, st.2) fun prev => (some v, st.2 + edgeWeightOf edges prev v))
          (some u, acc)).2 = acc + pathWeight edges (u :: l) := by
      intro l
      induction l with
      | nil => intro u acc; simp [pathWeight, pathAdjPairs]
      | cons v r ih =>
        intro u acc
        simp only [List.foldl_cons, Option.elim_some]
        rw [ih v (acc + edgeWeightOf edges u v)]
        unfold pathWeight
        simp only [pathAdjPairs, List.foldl_cons, Nat.zero_add]
        rw [foldl_add_weight edges (pathAdjPairs (v :: r)) (edgeWeightOf edges u v)]
        omega
    cases p with
    | nil => simp [pathWeight, pathAdjPairs]
    | cons u r =>
      simp only [List.foldl_cons, Option.elim_none]
      simpa using (haux r u 0).symm
  have heq_fn : (fun p : List WEdge × List ℕ => pathWeight p.1 p.2) =
      (fun p : List WEdge × List ℕ =>
        (p.2.foldl (fun (st : Option ℕ × ℕ) v =>
          st.1.elim (some v, st.2) fun u => (some v, st.2 + edgeWeightOf p.1 u v))
          (none, 0)).2) := by
    funext p; exact hrewrite p.1 p.2
  rw [heq_fn]
  have hstep : ComputableInPolyTime
      (fun q : (List WEdge × (Option ℕ × ℕ)) × ℕ =>
        q.1.2.1.elim (some q.2, q.1.2.2) fun u => (some q.2, q.1.2.2 + edgeWeightOf q.1.1 u q.2))
      (encPair (encPair (encList encWEdge) (encPair (encOption encNat) encNat)) encNat)
      (encPair (encOption encNat) encNat) := by
    let encQ := encPair (encPair (encList encWEdge) (encPair (encOption encNat) encNat)) encNat
    have hedges : ComputableInPolyTime (fun q : (List WEdge × (Option ℕ × ℕ)) × ℕ => q.1.1)
        encQ (encList encWEdge) := (fst _ _).comp (fst _ _)
    have hopt : ComputableInPolyTime (fun q : (List WEdge × (Option ℕ × ℕ)) × ℕ => q.1.2.1)
        encQ (encOption encNat) := (fst _ _).comp ((snd _ _).comp (fst _ _))
    have hacc : ComputableInPolyTime (fun q : (List WEdge × (Option ℕ × ℕ)) × ℕ => q.1.2.2)
        encQ encNat := (snd _ _).comp ((snd _ _).comp (fst _ _))
    have hv : ComputableInPolyTime (fun q : (List WEdge × (Option ℕ × ℕ)) × ℕ => q.2)
        encQ encNat := snd _ _
    have hnone := ((optionSome encNat).comp hv).prod hacc
    have hsome : ComputableInPolyTime
        (fun r : ((List WEdge × (Option ℕ × ℕ)) × ℕ) × ℕ =>
          (some r.1.2, r.1.1.2.2 + edgeWeightOf r.1.1.1 r.2 r.1.2))
        (encPair encQ encNat) (encPair (encOption encNat) encNat) := by
      have hr1 := fst encQ encNat
      have hw := computableInPolyTime_edgeWeightOf.comp
        ((hedges.comp hr1).prod ((snd _ _).prod (hv.comp hr1)))
      exact ((optionSome encNat).comp (hv.comp hr1)).prod (binary_add' (hacc.comp hr1) hw)
    exact optionElimWithInput hopt hnone hsome
  have hfold : ComputableInPolyTime
      (fun p : List WEdge × List ℕ =>
        p.2.foldl (fun (st : Option ℕ × ℕ) v =>
          st.1.elim (some v, st.2) fun u => (some v, st.2 + edgeWeightOf p.1 u v)) (none, 0))
      (encPair (encList encWEdge) (encList encNat)) (encPair (encOption encNat) encNat) := by
    refine (foldlWith_spec (par := Prod.fst) (list := Prod.snd) (init := fun _ => (none, 0))
      (step := fun edges (st : Option ℕ × ℕ) v =>
        st.1.elim (some v, st.2) fun u => (some v, st.2 + edgeWeightOf edges u v))
      (fst _ _) (snd _ _) (const (none, 0)) hstep
      (fun p consumed st =>
        (∀ u, st.1 = some u → u ∈ p.2) ∧ st.2 ≤ 3 * consumed.length)
      (fun p => ⟨fun _ h => by simp at h, by simp⟩)
      (fun p consumed st v hpref hinv => by
        have hv_mem : v ∈ p.2 := hpref.subset (by simp)
        have hstep_w : ∀ u, edgeWeightOf p.1 u v ≤ 3 := fun u => by
          unfold edgeWeightOf
          cases p.1.find? (edgeMatches u v) with
          | none => simp
          | some e =>
            simp only [Option.elim_some, boolWeight]
            split_ifs <;> omega
        cases hopt : st.1 with
        | none =>
          simp only [Option.elim_none]
          refine ⟨fun u hu => by simp only [Option.some.injEq] at hu; subst hu; exact hv_mem, ?_⟩
          simp only [List.length_append, List.length_singleton]; omega
        | some u =>
          simp only [Option.elim_some]
          refine ⟨fun w hw => by simp only [Option.some.injEq] at hw; subst hw; exact hv_mem, ?_⟩
          have := hstep_w u
          simp only [List.length_append, List.length_singleton]; omega)
      (size := fun p =>
        2 * ((encList encNat p.2).length + 2) + 1 + (3 * (encList encNat p.2).length + 2))
      (by
        have hL : PolyBounded (fun p : List WEdge × List ℕ =>
            (encPair (encList encWEdge) (encList encNat) p).length)
            (fun p => (encList encNat p.2).length) :=
          (snd (encList encWEdge) (encList encNat)).polyBounded_length
        exact (((PolyBounded.const 2).mul (hL.add (.const 2))).add (.const 1)).add
          (((PolyBounded.const 3).mul hL).add (.const 2)))
      (fun p consumed st hpref hinv => by
        have hopt_le : (encOption encNat st.1).length ≤ (encList encNat p.2).length + 2 := by
          cases h : st.1 with
          | none => simp [encOption_none]
          | some u =>
            have hu : u ∈ p.2 := hinv.1 u h
            have hle := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
              p.2 u hu
            simp only [encOption_some, List.length_cons]
            omega
        have hclen : consumed.length ≤ (encList encNat p.2).length :=
          hpref.length_le.trans
            (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) p.2)
        have hacc_le : (encNat st.2).length ≤ 3 * (encList encNat p.2).length + 2 := by
          have := length_encNat_le_self st.2
          omega
        simp only [length_encPair]
        omega)).1
  exact (snd (encOption encNat) encNat).comp hfold

end Papers.arxiv_2503_17114
