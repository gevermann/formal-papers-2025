module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Sievers, George Skretas, Georg
   Tennigkeit, "Temporal Graph Reconfiguration for Always-Connected Graphs", arXiv:2510.15593,
   https://arxiv.org/abs/2510.15593. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15593.ReachabilityPartition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 4 Combinatorial Gadget Reduction (`VC ⇔ LCSR` for `T = 2`)

Combinatorial core of Section 4 (`sec:hardness`, `main.tex:384-471`) of Sievers, Skretas, and
Tennigkeit, *Temporal Graph Reconfiguration for Always-Connected Graphs* (`arXiv:2510.15593`).

Given a nonempty simple graph `G` on `Fin n` presented by a duplicate-free list of ordered edges
`(u, v)` (`u < v`) of length `m`, we construct the two always-connected temporal graphs `𝒢₁` and
`𝒢₂` of lifetime `T = 2` (Items 1–5 of `main.tex:405-415`) on `3 n + 7 m` vertices and prove that
`G` admits a vertex cover of size at most `k` if and only if there exists a valid reconfiguration
sequence from `𝒢₁` to `𝒢₂` of length at most `2 k + 4 m`.

## Main definitions

* `NormalizedGraph`: nonempty simple graph on `Fin n` with duplicate-free ordered edge list.
* `GadgetVertex`, `gadgetVertexEquiv`: the `3 n + 7 m` gadget vertices (`v₁, v₂, v₃`,
  `e_{uv}, e_{uv}¹, e_{uv}²`, `v_u, v_u'`) and their canonical bijection with `Fin (3 n + 7 m)`.
* `NormalizedGraph.gadgetGraph₁`, `NormalizedGraph.gadgetGraph₂`: the temporal graphs `𝒢₁` and
  `𝒢₂` of lifetime `2` (snapshot `0` corresponds to paper label `1`; snapshot `1` to label `2`).

## Main results

* `NormalizedGraph.gadgetGraph₁_alwaysConnected`, `NormalizedGraph.gadgetGraph₂_alwaysConnected`:
  standing always-connected property of the reduction.
* `NormalizedGraph.exists_validReconfSeq_of_vertexCover`: forward direction (`VC ⇒ LCSR`),
  producing a valid reconfiguration sequence of length at most `2 |C| + 4 m`.
-/

public section

namespace Papers.arxiv_2510_15593

open TemporalGraph

/-! ### Normalized Finite Graph and Gadget Vertex Type -/

/-- A nonempty simple graph on `Fin n` presented by a duplicate-free list of strictly ordered
undirected edges `(u, v)` with `u < v`. -/
structure NormalizedGraph where
  /-- Number of vertices `n > 0`. -/
  n : ℕ
  /-- Positivity of vertex count. -/
  hn : 0 < n
  /-- Duplicate-free list of edges `(u, v)` with `u < v`. -/
  edges : List (Fin n × Fin n)
  /-- Every listed edge satisfies `u < v`. -/
  edges_lt : ∀ e ∈ edges, e.1 < e.2
  /-- The edge list has no duplicates. -/
  edges_nodup : edges.Nodup

/-- The vertex type of the Section 4 gadget for `n` original vertices and `m` edges:
`v₁, v₂, v₃` per vertex `v : Fin n`, plus `e_{uv}, e_{uv}¹, e_{uv}²` and `u_v, u_v', v_u, v_u'`
per edge `j : Fin m`. -/
inductive GadgetVertex (n m : ℕ) where
  /-- Vertex `v₁` of vertex gadget `v`. -/
  | v1 (v : Fin n)
  /-- Vertex `v₂` of vertex gadget `v`. -/
  | v2 (v : Fin n)
  /-- Vertex `v₃` of vertex gadget `v` (on the `*`-spine). -/
  | v3 (v : Fin n)
  /-- Vertex `e_{uv}` of edge gadget `j` (on the `*`-spine). -/
  | e0 (j : Fin m)
  /-- Vertex `e_{uv}¹` of edge gadget `j`. -/
  | e1 (j : Fin m)
  /-- Vertex `e_{uv}²` of edge gadget `j`. -/
  | e2 (j : Fin m)
  /-- Transition vertex `u_v` (`b = false`) or `v_u` (`b = true`) for edge `j`. -/
  | ep (j : Fin m) (b : Bool)
  /-- Transition vertex `u_v'` (`b = false`) or `v_u'` (`b = true`) for edge `j`. -/
  | ep' (j : Fin m) (b : Bool)
  deriving DecidableEq

/-- Canonical integer code of a `GadgetVertex n m` in `{0, …, 3 n + 7 m - 1}`. -/
@[expose] def gadgetVertexCode {n m : ℕ} : GadgetVertex n m → ℕ
  | .v1 v => 3 * v.val
  | .v2 v => 3 * v.val + 1
  | .v3 v => 3 * v.val + 2
  | .e0 j => 3 * n + 7 * j.val
  | .e1 j => 3 * n + 7 * j.val + 1
  | .e2 j => 3 * n + 7 * j.val + 2
  | .ep j false => 3 * n + 7 * j.val + 3
  | .ep' j false => 3 * n + 7 * j.val + 4
  | .ep j true => 3 * n + 7 * j.val + 5
  | .ep' j true => 3 * n + 7 * j.val + 6

/-- Every `gadgetVertexCode` is strictly less than `3 * n + 7 * m`. -/
theorem gadgetVertexCode_lt {n m : ℕ} (x : GadgetVertex n m) :
    gadgetVertexCode x < 3 * n + 7 * m := by
  cases x with
  | v1 v => dsimp [gadgetVertexCode]; omega
  | v2 v => dsimp [gadgetVertexCode]; omega
  | v3 v => dsimp [gadgetVertexCode]; omega
  | e0 j => dsimp [gadgetVertexCode]; omega
  | e1 j => dsimp [gadgetVertexCode]; omega
  | e2 j => dsimp [gadgetVertexCode]; omega
  | ep j b => cases b <;> dsimp [gadgetVertexCode] <;> omega
  | ep' j b => cases b <;> dsimp [gadgetVertexCode] <;> omega

/-- Inverse decoder from `Fin (3 * n + 7 * m)` to `GadgetVertex n m`. -/
def gadgetVertexDecode {n m : ℕ} (idx : Fin (3 * n + 7 * m)) : GadgetVertex n m :=
  if h : idx.val < 3 * n then
    let v : Fin n := ⟨idx.val / 3, by omega⟩
    match idx.val % 3 with
    | 0 => .v1 v
    | 1 => .v2 v
    | _ => .v3 v
  else
    let off := idx.val - 3 * n
    let j : Fin m := ⟨off / 7, by omega⟩
    match off % 7 with
    | 0 => .e0 j
    | 1 => .e1 j
    | 2 => .e2 j
    | 3 => .ep j false
    | 4 => .ep' j false
    | 5 => .ep j true
    | _ => .ep' j true

/-- Canonical bijection `GadgetVertex n m ≃ Fin (3 * n + 7 * m)`. -/
def gadgetVertexEquiv (n m : ℕ) : GadgetVertex n m ≃ Fin (3 * n + 7 * m) where
  toFun x := ⟨gadgetVertexCode x, gadgetVertexCode_lt x⟩
  invFun := gadgetVertexDecode
  left_inv x := by
    cases x with
    | v1 v =>
      have hv := v.2
      simp only [gadgetVertexDecode, gadgetVertexCode, show 3 * v.val < 3 * n by omega, ↓reduceDIte,
        Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 3), Fin.eta]
    | v2 v =>
      have hv := v.2
      simp only [gadgetVertexDecode, gadgetVertexCode, show 3 * v.val + 1 < 3 * n by omega,
        ↓reduceDIte, show (3 * v.val + 1) % 3 = 1 by omega,
        show (3 * v.val + 1) / 3 = v.val by omega, Fin.eta]
    | v3 v =>
      have hv := v.2
      simp only [gadgetVertexDecode, gadgetVertexCode, show 3 * v.val + 2 < 3 * n by omega,
        ↓reduceDIte, show (3 * v.val + 2) % 3 = 2 by omega,
        show (3 * v.val + 2) / 3 = v.val by omega, Fin.eta]
    | e0 j =>
      have hj := j.2
      simp only [gadgetVertexDecode, gadgetVertexCode, show ¬(3 * n + 7 * j.val < 3 * n) by omega,
        ↓reduceDIte, show 3 * n + 7 * j.val - 3 * n = 7 * j.val by omega,
        show (7 * j.val) % 7 = 0 by omega, show (7 * j.val) / 7 = j.val by omega, Fin.eta]
    | e1 j =>
      have hj := j.2
      simp only [gadgetVertexDecode, gadgetVertexCode,
        show ¬(3 * n + 7 * j.val + 1 < 3 * n) by omega, ↓reduceDIte,
        show 3 * n + 7 * j.val + 1 - 3 * n = 7 * j.val + 1 by omega,
        show (7 * j.val + 1) % 7 = 1 by omega, show (7 * j.val + 1) / 7 = j.val by omega, Fin.eta]
    | e2 j =>
      have hj := j.2
      simp only [gadgetVertexDecode, gadgetVertexCode,
        show ¬(3 * n + 7 * j.val + 2 < 3 * n) by omega, ↓reduceDIte,
        show 3 * n + 7 * j.val + 2 - 3 * n = 7 * j.val + 2 by omega,
        show (7 * j.val + 2) % 7 = 2 by omega, show (7 * j.val + 2) / 7 = j.val by omega, Fin.eta]
    | ep j b =>
      have hj := j.2
      cases b
      · simp only [gadgetVertexDecode, gadgetVertexCode,
          show ¬(3 * n + 7 * j.val + 3 < 3 * n) by omega, ↓reduceDIte,
          show 3 * n + 7 * j.val + 3 - 3 * n = 7 * j.val + 3 by omega,
          show (7 * j.val + 3) % 7 = 3 by omega, show (7 * j.val + 3) / 7 = j.val by omega,
          Fin.eta]
      · simp only [gadgetVertexDecode, gadgetVertexCode,
          show ¬(3 * n + 7 * j.val + 5 < 3 * n) by omega, ↓reduceDIte,
          show 3 * n + 7 * j.val + 5 - 3 * n = 7 * j.val + 5 by omega,
          show (7 * j.val + 5) % 7 = 5 by omega, show (7 * j.val + 5) / 7 = j.val by omega,
          Fin.eta]
    | ep' j b =>
      have hj := j.2
      cases b
      · simp only [gadgetVertexDecode, gadgetVertexCode,
          show ¬(3 * n + 7 * j.val + 4 < 3 * n) by omega, ↓reduceDIte,
          show 3 * n + 7 * j.val + 4 - 3 * n = 7 * j.val + 4 by omega,
          show (7 * j.val + 4) % 7 = 4 by omega, show (7 * j.val + 4) / 7 = j.val by omega,
          Fin.eta]
      · simp only [gadgetVertexDecode, gadgetVertexCode,
          show ¬(3 * n + 7 * j.val + 6 < 3 * n) by omega, ↓reduceDIte,
          show 3 * n + 7 * j.val + 6 - 3 * n = 7 * j.val + 6 by omega,
          show (7 * j.val + 6) % 7 = 6 by omega, show (7 * j.val + 6) / 7 = j.val by omega,
          Fin.eta]
  right_inv idx := by
    apply Fin.ext
    dsimp only [gadgetVertexDecode]
    split_ifs with h
    · have hmod : idx.val % 3 = 0 ∨ idx.val % 3 = 1 ∨ idx.val % 3 = 2 := by omega
      rcases hmod with hm | hm | hm <;> simp only [hm, gadgetVertexCode] <;> omega
    · have hmod : (idx.val - 3 * n) % 7 = 0 ∨ (idx.val - 3 * n) % 7 = 1 ∨
          (idx.val - 3 * n) % 7 = 2 ∨ (idx.val - 3 * n) % 7 = 3 ∨
          (idx.val - 3 * n) % 7 = 4 ∨ (idx.val - 3 * n) % 7 = 5 ∨
          (idx.val - 3 * n) % 7 = 6 := by omega
      rcases hmod with hm | hm | hm | hm | hm | hm | hm <;>
        simp only [hm, gadgetVertexCode] <;> omega

/-- `Fintype` instance on `GadgetVertex n m` inherited from `Fin (3 * n + 7 * m)`. -/
instance instFintypeGadgetVertex (n m : ℕ) : Fintype (GadgetVertex n m) :=
  Fintype.ofEquiv (Fin (3 * n + 7 * m)) (gadgetVertexEquiv n m).symm

/-- `gadgetVertexCode` is injective. -/
theorem gadgetVertexCode_injective {n m : ℕ} :
    Function.Injective (gadgetVertexCode (n := n) (m := m)) := fun _ _ h =>
  (gadgetVertexEquiv n m).injective (Fin.ext h)

/-- Value of `gadgetVertexEquiv n m x`. -/
@[simp] theorem gadgetVertexEquiv_val {n m : ℕ} (x : GadgetVertex n m) :
    (gadgetVertexEquiv n m x).val = gadgetVertexCode x := by rfl

/-! ### Consecutive Pairs in a Path and General Cut Criterion -/

/-- Consecutive pairs `(a, b)` along a list `l`. -/
def consecPairs {α : Type*} (l : List α) : List (α × α) :=
  l.zip l.tail

/-- `consecPairs` of the empty list is empty. -/
@[simp] theorem consecPairs_nil {α : Type*} : consecPairs ([] : List α) = [] := by rfl

/-- `consecPairs` of a singleton list is empty. -/
@[simp] theorem consecPairs_singleton {α : Type*} (a : α) : consecPairs [a] = [] := by rfl

/-- `consecPairs` on a list of length at least `2`. -/
@[simp] theorem consecPairs_cons_cons {α : Type*} (a b : α) (l : List α) :
    consecPairs (a :: b :: l) = (a, b) :: consecPairs (b :: l) := by rfl

/-- Membership in `consecPairs l` corresponds to adjacent indices `i` and `i + 1`. -/
theorem mem_consecPairs_iff {α : Type*} {l : List α} {a b : α} :
    (a, b) ∈ consecPairs l ↔
      ∃ i, ∃ hi : i + 1 < l.length, l[i]'(by omega) = a ∧ l[i + 1]'hi = b := by
  unfold consecPairs
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, heq⟩
    simp only [List.length_zip, List.length_tail] at hi
    have hi1 : i + 1 < l.length := by omega
    simp only [List.getElem_zip, List.getElem_tail] at heq
    rcases Prod.mk.inj heq with ⟨ha, hb⟩
    exact ⟨i, hi1, ha, hb⟩
  · rintro ⟨i, hi, ha, hb⟩
    refine ⟨i, ?_, ?_⟩
    · simp only [List.length_zip, List.length_tail]; omega
    · simp only [List.getElem_zip, List.getElem_tail, ha, hb]

/-- Cut criterion for exact reachability in a simple graph: if `S` is closed under adjacency in `H`
and every vertex of `S` is reachable from `u ∈ S`, then `H.Reachable u x ↔ x ∈ S`. -/
theorem reachable_iff_mem_of_closed {α : Type*} {H : SimpleGraph α} {S : Set α} {u : α}
    (hu : u ∈ S) (hclosed : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S)
    (hconn : ∀ x ∈ S, H.Reachable u x) (x : α) :
    H.Reachable u x ↔ x ∈ S := by
  have hfwd : ∀ {a b}, H.Walk a b → a ∈ S → b ∈ S := fun w => by
    induction w with
    | nil => exact id
    | @cons a b c hab _ ih => exact fun ha => ih (hclosed a ha b hab)
  exact ⟨fun ⟨w⟩ => hfwd w hu, hconn x⟩

/-- Walking along consecutive edges of a list `l` connects `l[i]` to `l[j]` for `i ≤ j`. -/
theorem reachable_of_path_segment {α : Type*} {H : SimpleGraph α} {l : List α}
    {i j : ℕ} (hij : i ≤ j) (hj : j < l.length)
    (hstep : ∀ r (hr : r + 1 < l.length), i ≤ r → r < j → H.Adj (l[r]'(by omega)) (l[r + 1]'hr)) :
    H.Reachable (l[i]'(by omega)) (l[j]'hj) := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0
    exact SimpleGraph.Reachable.refl _
  | succ r ih =>
    by_cases hir : i ≤ r
    · have hr1 := ih hir (by omega) fun k hk h1 h2 => hstep k hk h1 (by omega)
      have hadj := hstep r hj hir (Nat.lt_succ_self r)
      exact hr1.trans hadj.reachable
    · have hieq : i = r + 1 := by omega
      subst hieq
      exact SimpleGraph.Reachable.refl _

/-! ### Section 4 Gadget Construction -/

namespace NormalizedGraph

variable (G : NormalizedGraph)

/-- The `b`-endpoint (`false` = first, `true` = second) of edge `j` in `G`. -/
def endpoint (j : Fin G.edges.length) (b : Bool) : Fin G.n :=
  if b then G.edges[j.val].2 else G.edges[j.val].1

/-- First endpoint of edge `j`. -/
@[simp] theorem endpoint_false (j : Fin G.edges.length) :
    G.endpoint j false = G.edges[j.val].1 := by rfl

/-- Second endpoint of edge `j`. -/
@[simp] theorem endpoint_true (j : Fin G.edges.length) :
    G.endpoint j true = G.edges[j.val].2 := by rfl

/-- The two endpoints of every edge in `G` are distinct. -/
theorem endpoint_false_ne_true (j : Fin G.edges.length) :
    G.endpoint j false ≠ G.endpoint j true := by
  have hlt := G.edges_lt G.edges[j.val] (List.getElem_mem j.2)
  exact ne_of_lt hlt

/-- Ordered list of edge-endpoint incidences `(j, b)` incident to vertex `v : Fin G.n`. -/
def incList (v : Fin G.n) : List (Fin G.edges.length × Bool) :=
  ((List.finRange G.edges.length).flatMap fun j => [(j, false), (j, true)]).filter fun p =>
    decide (G.endpoint p.1 p.2 = v)

/-- Unfolding characterization of `G.incList v`. -/
theorem incList_eq (v : Fin G.n) :
    G.incList v =
      ((List.finRange G.edges.length).flatMap fun j => [(j, false), (j, true)]).filter fun p =>
        decide (G.endpoint p.1 p.2 = v) := by
  rfl

/-- Membership in `G.incList v`. -/
theorem mem_incList_iff {v : Fin G.n} {p : Fin G.edges.length × Bool} :
    p ∈ G.incList v ↔ G.endpoint p.1 p.2 = v := by
  rcases p with ⟨j, b⟩
  simp only [incList, List.mem_filter, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq, and_iff_right_iff_imp]
  intro _
  cases b
  · exact ⟨j, Or.inl rfl⟩
  · exact ⟨j, Or.inr rfl⟩

/-- `G.incList v` has no duplicate entries. -/
theorem nodup_incList (v : Fin G.n) : (G.incList v).Nodup := by
  apply List.Nodup.filter
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => by simp, ?_⟩
  refine (List.nodup_finRange G.edges.length).imp ?_
  intro j₁ j₂ hne
  simp only [List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl) (h | h) <;> exact hne (Prod.mk.inj h).1

/-- The vertex sequence of the 1-transition path of `v : Fin G.n` from `v₁` to `v₂`
(`main.tex:410`). -/
def pathVerts (v : Fin G.n) : List (GadgetVertex G.n G.edges.length) :=
  .v1 v :: ((G.incList v).flatMap (fun p => [.ep p.1 p.2, .ep' p.1 p.2]) ++ [.v2 v])

/-- Unfolding characterization of `G.pathVerts v`. -/
theorem pathVerts_eq (v : Fin G.n) :
    G.pathVerts v =
      .v1 v :: ((G.incList v).flatMap (fun p => [.ep p.1 p.2, .ep' p.1 p.2]) ++ [.v2 v]) := by
  rfl

/-- The first vertex of `G.pathVerts v` is `v₁`. -/
theorem pathVerts_getElem_zero (v : Fin G.n) (h : 0 < (G.pathVerts v).length) :
    (G.pathVerts v)[0]'h = .v1 v := by
  rfl

/-- `G.pathVerts v` has no duplicate vertices. -/
theorem nodup_pathVerts (v : Fin G.n) : (G.pathVerts v).Nodup := by
  unfold pathVerts
  have hmid : ((G.incList v).flatMap fun p =>
      ([GadgetVertex.ep p.1 p.2, GadgetVertex.ep' p.1 p.2] :
        List (GadgetVertex G.n G.edges.length))).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun p _ => by simp, ?_⟩
    refine (G.nodup_incList v).imp ?_
    rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ hne
    simp only [List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) (h | h) <;> simp_all
  have h1 : (GadgetVertex.v1 v : GadgetVertex G.n G.edges.length) ∉
      ((G.incList v).flatMap fun p => [.ep p.1 p.2, .ep' p.1 p.2]) ++ [.v2 v] := by
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_exists, not_and]
    exact ⟨fun p _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩, (fun h => by cases h)⟩
  have h2 : (GadgetVertex.v2 v : GadgetVertex G.n G.edges.length) ∉
      ((G.incList v).flatMap fun p => [.ep p.1 p.2, .ep' p.1 p.2]) := by
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, not_exists, not_and]
    intro p _
    rintro (h | h) <;> cases h
  rw [List.nodup_cons]
  refine ⟨h1, ?_⟩
  rw [List.nodup_append]
  refine ⟨hmid, List.nodup_singleton _, fun x hx y hy => ?_⟩
  rw [List.mem_singleton] at hy
  subst hy
  intro heq
  subst heq
  exact h2 hx

/-- The `*`-spine vertex sequence `v₃(0), …, v₃(n-1), e₀(0), …, e₀(m-1)` (`main.tex:414`). -/
def spineVerts : List (GadgetVertex G.n G.edges.length) :=
  (List.finRange G.n).map .v3 ++ (List.finRange G.edges.length).map .e0

/-- Characterization of `G.spineVerts`. -/
theorem spineVerts_eq :
    G.spineVerts = (List.finRange G.n).map .v3 ++ (List.finRange G.edges.length).map .e0 := by
  rfl

/-- Whether a static edge `e` is a 1-transition edge of vertex `v` (`main.tex:410`). -/
def IsTrans1Edge (v : Fin G.n) (e : Sym2 (GadgetVertex G.n G.edges.length)) : Prop :=
  ∃ p ∈ consecPairs (G.pathVerts v), e = s(p.1, p.2)

/-- Characterization of `G.IsTrans1Edge`. -/
theorem isTrans1Edge_iff (v : Fin G.n) (e : Sym2 (GadgetVertex G.n G.edges.length)) :
    G.IsTrans1Edge v e ↔ ∃ p ∈ consecPairs (G.pathVerts v), e = s(p.1, p.2) :=
  Iff.rfl

/-- Whether a static edge `e` is an activation edge of vertex `v` (`main.tex:406`):
`{v₁, v₂}` or `{v₂, v₃}`. -/
def IsActEdge (v : Fin G.n) (e : Sym2 (GadgetVertex G.n G.edges.length)) : Prop :=
  e = s(.v1 v, .v2 v) ∨ e = s(.v2 v, .v3 v)

/-- Characterization of `G.IsActEdge`. -/
theorem isActEdge_iff (v : Fin G.n) (e : Sym2 (GadgetVertex G.n G.edges.length)) :
    G.IsActEdge v e ↔ e = s(.v1 v, .v2 v) ∨ e = s(.v2 v, .v3 v) :=
  Iff.rfl

/-- Whether a static edge `e` is a 2-transition edge of vertex `v` (`main.tex:412`):
`{e_{uv}, v_u}` or `{e_{uv}², v_u'}` for some edge `{u, v}` incident to `v`. -/
def IsTrans2Edge (v : Fin G.n) (e : Sym2 (GadgetVertex G.n G.edges.length)) : Prop :=
  ∃ j b, G.endpoint j b = v ∧ (e = s(.e0 j, .ep j b) ∨ e = s(.e2 j, .ep' j b))

/-- Characterization of `G.IsTrans2Edge`. -/
theorem isTrans2Edge_iff (v : Fin G.n) (e : Sym2 (GadgetVertex G.n G.edges.length)) :
    G.IsTrans2Edge v e ↔
      ∃ j b, G.endpoint j b = v ∧ (e = s(.e0 j, .ep j b) ∨ e = s(.e2 j, .ep' j b)) :=
  Iff.rfl

/-- Whether a static edge `e` is a spine edge (`main.tex:414`). -/
def IsSpineEdge (e : Sym2 (GadgetVertex G.n G.edges.length)) : Prop :=
  ∃ p ∈ consecPairs G.spineVerts, e = s(p.1, p.2)

/-- Characterization of `G.IsSpineEdge`. -/
theorem isSpineEdge_iff (e : Sym2 (GadgetVertex G.n G.edges.length)) :
    G.IsSpineEdge e ↔ ∃ p ∈ consecPairs G.spineVerts, e = s(p.1, p.2) :=
  Iff.rfl

/-- Whether a static edge `e` is one of the two flipped edge-gadget edges of edge `j`
(`{e_{uv}, e_{uv}¹}` or `{e_{uv}, e_{uv}²}`). -/
def IsEdgeGadgetEdge (j : Fin G.edges.length) (e : Sym2 (GadgetVertex G.n G.edges.length)) : Prop :=
  e = s(.e0 j, .e1 j) ∨ e = s(.e0 j, .e2 j)

/-- Characterization of `G.IsEdgeGadgetEdge`. -/
theorem isEdgeGadgetEdge_iff (j : Fin G.edges.length)
    (e : Sym2 (GadgetVertex G.n G.edges.length)) :
    G.IsEdgeGadgetEdge j e ↔ e = s(.e0 j, .e1 j) ∨ e = s(.e0 j, .e2 j) :=
  Iff.rfl

/-- The temporal edge predicate of the Section 4 gadget parameterized by the set `Done` of edges
whose edge-gadget has been flipped from `𝒢₁` to `𝒢₂`:
- `Done = ∅` gives `𝒢₁`,
- `Done = Finset.univ` gives `𝒢₂`. -/
def gadgetEdgePred (Done : Finset (Fin G.edges.length))
    (e : Sym2 (GadgetVertex G.n G.edges.length)) (t : Fin 2) : Prop :=
  -- Item 1: vertex gadgets
  (∃ v, e = s(.v3 v, .v1 v)) ∨
  (t = 1 ∧ ∃ v, G.IsActEdge v e) ∨
  -- Item 2: edge gadgets (flipped for j ∈ Done)
  (∃ j, e = s(.e1 j, .e2 j)) ∨
  (∃ j, e = s(.e0 j, .e1 j) ∧ (t = 0 ↔ j ∉ Done)) ∨
  (∃ j, e = s(.e0 j, .e2 j) ∧ (t = 1 ↔ j ∉ Done)) ∨
  -- Item 3: 1-transition paths (label 1, i.e., t = 0)
  (t = 0 ∧ ∃ v, G.IsTrans1Edge v e) ∨
  -- Item 4: 2-transition edges (label 2, i.e., t = 1)
  (t = 1 ∧ ∃ v, G.IsTrans2Edge v e) ∨
  -- Item 5: `*`-spine
  G.IsSpineEdge e

/-- Characterization of `G.gadgetEdgePred`. -/
theorem gadgetEdgePred_iff (Done : Finset (Fin G.edges.length))
    (e : Sym2 (GadgetVertex G.n G.edges.length)) (t : Fin 2) :
    G.gadgetEdgePred Done e t ↔
      (∃ v, e = s(.v3 v, .v1 v)) ∨
      (t = 1 ∧ ∃ v, G.IsActEdge v e) ∨
      (∃ j, e = s(.e1 j, .e2 j)) ∨
      (∃ j, e = s(.e0 j, .e1 j) ∧ (t = 0 ↔ j ∉ Done)) ∨
      (∃ j, e = s(.e0 j, .e2 j) ∧ (t = 1 ↔ j ∉ Done)) ∨
      (t = 0 ∧ ∃ v, G.IsTrans1Edge v e) ∨
      (t = 1 ∧ ∃ v, G.IsTrans2Edge v e) ∨
      G.IsSpineEdge e :=
  Iff.rfl

/-- The intermediate temporal graph `H(Done)` of the Section 4 gadget with lifetime `2`. -/
def gadgetGraphWithDone (Done : Finset (Fin G.edges.length)) :
    TemporalGraph (GadgetVertex G.n G.edges.length) 2 :=
  TemporalGraph.ofEdgeSet {p | G.gadgetEdgePred Done p.1 p.2}

/-- The starting temporal graph `𝒢₁` of the Section 4 reduction (`Done = ∅`). -/
def gadgetGraph₁ : TemporalGraph (GadgetVertex G.n G.edges.length) 2 :=
  G.gadgetGraphWithDone ∅

/-- The target temporal graph `𝒢₂` of the Section 4 reduction (`Done = Finset.univ`). -/
def gadgetGraph₂ : TemporalGraph (GadgetVertex G.n G.edges.length) 2 :=
  G.gadgetGraphWithDone Finset.univ

/-! ### Basic Non-Diagonal & Adjacency Lemmas for `gadgetGraphWithDone` -/

private theorem not_isDiag_of_gadgetEdgePred {Done : Finset (Fin G.edges.length)}
    {e : Sym2 (GadgetVertex G.n G.edges.length)} {t : Fin 2}
    (h : G.gadgetEdgePred Done e t) : ¬e.IsDiag := by
  rcases h with ⟨v, rfl⟩ | ⟨_, v, rfl | rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl, _⟩ | ⟨j, rfl, _⟩ |
      ⟨_, v, p, hp, rfl⟩ | ⟨_, v, j, b, _, rfl | rfl⟩ | ⟨p, hp, rfl⟩
  · simp [Sym2.mk_isDiag_iff]
  · simp [Sym2.mk_isDiag_iff]
  · simp [Sym2.mk_isDiag_iff]
  · simp [Sym2.mk_isDiag_iff]
  · simp [Sym2.mk_isDiag_iff]
  · simp [Sym2.mk_isDiag_iff]
  · rw [Sym2.mk_isDiag_iff]
    obtain ⟨i, hi, h1, h2⟩ := mem_consecPairs_iff.mp hp
    intro heq
    have hinj :=
      (List.Nodup.getElem_inj_iff (G.nodup_pathVerts v)).mp (h1.trans (heq.trans h2.symm))
    omega
  · simp [Sym2.mk_isDiag_iff]
  · simp [Sym2.mk_isDiag_iff]
  · rw [Sym2.mk_isDiag_iff]
    obtain ⟨i, hi, h1, h2⟩ := mem_consecPairs_iff.mp hp
    have hnd : G.spineVerts.Nodup := by
      unfold spineVerts
      rw [List.nodup_append]
      refine ⟨(List.nodup_finRange G.n).map (fun _ _ h => by cases h; rfl),
        (List.nodup_finRange G.edges.length).map (fun _ _ h => by cases h; rfl), ?_⟩
      intro x hx y hy heq
      subst heq
      rw [List.mem_map] at hx hy
      rcases hx with ⟨v, _, rfl⟩
      rcases hy with ⟨j, _, h⟩
      cases h
    intro heq
    have hinj := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans (heq.trans h2.symm))
    omega

/-- Exact edge membership in `G.gadgetGraphWithDone Done`. -/
theorem mem_edges_gadgetGraphWithDone {Done : Finset (Fin G.edges.length)}
    {e : Sym2 (GadgetVertex G.n G.edges.length)} {t : Fin 2} :
    (e, t) ∈ (G.gadgetGraphWithDone Done).edges ↔ G.gadgetEdgePred Done e t := by
  rw [gadgetGraphWithDone, mem_edges_ofEdgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, G.not_isDiag_of_gadgetEdgePred h⟩⟩

/-- Adjacency in `G.gadgetGraphWithDone Done` at snapshot `t`. -/
theorem adj_gadgetGraphWithDone {Done : Finset (Fin G.edges.length)}
    {t : Fin 2} {x y : GadgetVertex G.n G.edges.length} :
    ((G.gadgetGraphWithDone Done).snapshot t).Adj x y ↔ G.gadgetEdgePred Done s(x, y) t := by
  rw [← SimpleGraph.mem_edgeSet, ← mem_edges_iff, G.mem_edges_gadgetGraphWithDone]

/-- Exact edge membership in `G.gadgetGraph₁`. -/
theorem mem_edges_gadgetGraph₁ {e : Sym2 (GadgetVertex G.n G.edges.length)} {t : Fin 2} :
    (e, t) ∈ G.gadgetGraph₁.edges ↔ G.gadgetEdgePred ∅ e t :=
  G.mem_edges_gadgetGraphWithDone

/-- Exact edge membership in `G.gadgetGraph₂`. -/
theorem mem_edges_gadgetGraph₂ {e : Sym2 (GadgetVertex G.n G.edges.length)} {t : Fin 2} :
    (e, t) ∈ G.gadgetGraph₂.edges ↔ G.gadgetEdgePred Finset.univ e t :=
  G.mem_edges_gadgetGraphWithDone

/-- Adjacency in `G.gadgetGraph₁` at snapshot `t`. -/
theorem adj_gadgetGraph₁ {t : Fin 2} {x y : GadgetVertex G.n G.edges.length} :
    (G.gadgetGraph₁.snapshot t).Adj x y ↔ G.gadgetEdgePred ∅ s(x, y) t :=
  G.adj_gadgetGraphWithDone

/-- Adjacency in `G.gadgetGraph₂` at snapshot `t`. -/
theorem adj_gadgetGraph₂ {t : Fin 2} {x y : GadgetVertex G.n G.edges.length} :
    (G.gadgetGraph₂.snapshot t).Adj x y ↔ G.gadgetEdgePred Finset.univ s(x, y) t :=
  G.adj_gadgetGraphWithDone

/-! ### Standing Properties: Always-Connected & Equal Multiplicities -/

/-- Every `G.gadgetGraphWithDone Done` is always-connected. -/
theorem gadgetGraphWithDone_alwaysConnected (Done : Finset (Fin G.edges.length)) :
    (G.gadgetGraphWithDone Done).AlwaysConnected := by
  rw [alwaysConnected_iff]
  intro t
  let root : GadgetVertex G.n G.edges.length := .v3 ⟨0, G.hn⟩
  have hspine_adj : ∀ r (hr : r + 1 < G.spineVerts.length),
      ((G.gadgetGraphWithDone Done).snapshot t).Adj (G.spineVerts[r]'(by omega))
        (G.spineVerts[r + 1]'hr) := by
    intro r hr
    rw [G.adj_gadgetGraphWithDone]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨(_, _), mem_consecPairs_iff.mpr ⟨r, hr, rfl, rfl⟩, rfl⟩))))))
  have hlen_sp : G.spineVerts.length = G.n + G.edges.length := by
    simp [spineVerts]
  have hhn := G.hn
  have hspine_reach : ∀ r (hr : r < G.spineVerts.length),
      ((G.gadgetGraphWithDone Done).snapshot t).Reachable root (G.spineVerts[r]'hr) := by
    intro r hr
    have h0 : G.spineVerts[0]'(by omega) = root := by
      simp only [spineVerts]
      rw [List.getElem_append_left (by simp [G.hn])]
      simp [root]
    rw [← h0]
    exact reachable_of_path_segment (Nat.zero_le r) hr fun k hk _ _ => hspine_adj k hk
  have hv3_reach : ∀ v : Fin G.n,
      ((G.gadgetGraphWithDone Done).snapshot t).Reachable root (.v3 v) := by
    intro v
    have hv_lt : v.val < G.spineVerts.length := by omega
    have hv_eq : G.spineVerts[v.val]'hv_lt = .v3 v := by
      simp only [spineVerts]
      rw [List.getElem_append_left (by simp [v.2])]
      simp
    rw [← hv_eq]
    exact hspine_reach v.val hv_lt
  have he0_reach : ∀ j : Fin G.edges.length,
      ((G.gadgetGraphWithDone Done).snapshot t).Reachable root (.e0 j) := by
    intro j
    have hj_lt : G.n + j.val < G.spineVerts.length := by omega
    have hj_eq : G.spineVerts[G.n + j.val]'hj_lt = .e0 j := by
      simp only [spineVerts]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [← hj_eq]
    exact hspine_reach (G.n + j.val) hj_lt
  have hreach_all : ∀ x : GadgetVertex G.n G.edges.length,
      ((G.gadgetGraphWithDone Done).snapshot t).Reachable root x := by
    intro x
    fin_cases t
    · -- t = 0 (label 1)
      have hpath_reach : ∀ v (r : ℕ) (hr : r < (G.pathVerts v).length),
          ((G.gadgetGraphWithDone Done).snapshot 0).Reachable root ((G.pathVerts v)[r]'hr) := by
        intro v r hr
        have h0_eq : (G.pathVerts v)[0]'(by simp [pathVerts]) = .v1 v := by simp [pathVerts]
        have hv1 : ((G.gadgetGraphWithDone Done).snapshot 0).Reachable root (.v1 v) :=
          (hv3_reach v).trans (SimpleGraph.Adj.reachable (G.adj_gadgetGraphWithDone.mpr
            (Or.inl ⟨v, rfl⟩)))
        have hseg := reachable_of_path_segment (H := (G.gadgetGraphWithDone Done).snapshot 0)
          (l := G.pathVerts v) (Nat.zero_le r) hr fun k hk _ _ =>
            G.adj_gadgetGraphWithDone.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨rfl, v, _, mem_consecPairs_iff.mpr ⟨k, hk, rfl, rfl⟩, rfl⟩))))))
        rw [h0_eq] at hseg
        exact hv1.trans hseg
      have hmem_path : ∀ v y, y ∈ G.pathVerts v →
          ((G.gadgetGraphWithDone Done).snapshot 0).Reachable root y := by
        intro v y hy
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hy
        exact hpath_reach v r hr
      cases x with
      | v3 v => exact hv3_reach v
      | v1 v =>
        exact (hv3_reach v).trans (SimpleGraph.Adj.reachable (G.adj_gadgetGraphWithDone.mpr
          (Or.inl ⟨v, rfl⟩)))
      | v2 v =>
        exact hmem_path v (.v2 v) (by simp [pathVerts])
      | e0 j => exact he0_reach j
      | e1 j =>
        by_cases hj : j ∈ Done
        · have h02 : ((G.gadgetGraphWithDone Done).snapshot 0).Adj (.e0 j) (.e2 j) :=
            G.adj_gadgetGraphWithDone.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, by simp [hj]⟩)))))
          have h21 : ((G.gadgetGraphWithDone Done).snapshot 0).Adj (.e2 j) (.e1 j) :=
            G.adj_gadgetGraphWithDone.mpr
              (Or.inr (Or.inr (Or.inl ⟨j, Sym2.eq_swap⟩)))
          exact (he0_reach j).trans (h02.reachable.trans h21.reachable)
        · have h01 : ((G.gadgetGraphWithDone Done).snapshot 0).Adj (.e0 j) (.e1 j) :=
            G.adj_gadgetGraphWithDone.mpr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, by simp [hj]⟩))))
          exact (he0_reach j).trans h01.reachable
      | e2 j =>
        by_cases hj : j ∈ Done
        · have h02 : ((G.gadgetGraphWithDone Done).snapshot 0).Adj (.e0 j) (.e2 j) :=
            G.adj_gadgetGraphWithDone.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, by simp [hj]⟩)))))
          exact (he0_reach j).trans h02.reachable
        · have h01 : ((G.gadgetGraphWithDone Done).snapshot 0).Adj (.e0 j) (.e1 j) :=
            G.adj_gadgetGraphWithDone.mpr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, by simp [hj]⟩))))
          have h12 : ((G.gadgetGraphWithDone Done).snapshot 0).Adj (.e1 j) (.e2 j) :=
            G.adj_gadgetGraphWithDone.mpr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))
          exact (he0_reach j).trans (h01.reachable.trans h12.reachable)
      | ep j b =>
        refine hmem_path (G.endpoint j b) (.ep j b) ?_
        simp only [pathVerts, List.mem_cons, List.mem_append, List.mem_flatMap,
          List.not_mem_nil, or_false]
        exact Or.inr (Or.inl ⟨(j, b), G.mem_incList_iff.mpr rfl, Or.inl rfl⟩)
      | ep' j b =>
        refine hmem_path (G.endpoint j b) (.ep' j b) ?_
        simp only [pathVerts, List.mem_cons, List.mem_append, List.mem_flatMap,
          List.not_mem_nil, or_false]
        exact Or.inr (Or.inl ⟨(j, b), G.mem_incList_iff.mpr rfl, Or.inr rfl⟩)
    · -- t = 1 (label 2)
      have he2_reach : ∀ j : Fin G.edges.length,
          ((G.gadgetGraphWithDone Done).snapshot 1).Reachable root (.e2 j) := by
        intro j
        by_cases hj : j ∈ Done
        · have h01 : ((G.gadgetGraphWithDone Done).snapshot 1).Adj (.e0 j) (.e1 j) :=
            G.adj_gadgetGraphWithDone.mpr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, by simp [hj]⟩))))
          have h12 : ((G.gadgetGraphWithDone Done).snapshot 1).Adj (.e1 j) (.e2 j) :=
            G.adj_gadgetGraphWithDone.mpr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))
          exact (he0_reach j).trans (h01.reachable.trans h12.reachable)
        · have h02 : ((G.gadgetGraphWithDone Done).snapshot 1).Adj (.e0 j) (.e2 j) :=
            G.adj_gadgetGraphWithDone.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, by simp [hj]⟩)))))
          exact (he0_reach j).trans h02.reachable
      cases x with
      | v3 v => exact hv3_reach v
      | v1 v =>
        exact (hv3_reach v).trans (SimpleGraph.Adj.reachable (G.adj_gadgetGraphWithDone.mpr
          (Or.inl ⟨v, rfl⟩)))
      | v2 v =>
        have h32 : ((G.gadgetGraphWithDone Done).snapshot 1).Adj (.v3 v) (.v2 v) :=
          G.adj_gadgetGraphWithDone.mpr (Or.inr (Or.inl ⟨rfl, v, Or.inr Sym2.eq_swap⟩))
        exact (hv3_reach v).trans h32.reachable
      | e0 j => exact he0_reach j
      | e2 j => exact he2_reach j
      | e1 j =>
        have h21 : ((G.gadgetGraphWithDone Done).snapshot 1).Adj (.e2 j) (.e1 j) :=
          G.adj_gadgetGraphWithDone.mpr (Or.inr (Or.inr (Or.inl ⟨j, Sym2.eq_swap⟩)))
        exact (he2_reach j).trans h21.reachable
      | ep j b =>
        have h0ep : ((G.gadgetGraphWithDone Done).snapshot 1).Adj (.e0 j) (.ep j b) :=
          G.adj_gadgetGraphWithDone.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, G.endpoint j b, j, b, rfl, Or.inl rfl⟩)))))))
        exact (he0_reach j).trans h0ep.reachable
      | ep' j b =>
        have h2ep' : ((G.gadgetGraphWithDone Done).snapshot 1).Adj (.e2 j) (.ep' j b) :=
          G.adj_gadgetGraphWithDone.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, G.endpoint j b, j, b, rfl, Or.inr rfl⟩)))))))
        exact (he2_reach j).trans h2ep'.reachable
  exact { preconnected := fun a b => (hreach_all a).symm.trans (hreach_all b), nonempty := ⟨root⟩ }

/-- `G.gadgetGraph₁` is always-connected. -/
theorem gadgetGraph₁_alwaysConnected : G.gadgetGraph₁.AlwaysConnected :=
  G.gadgetGraphWithDone_alwaysConnected ∅

/-- `G.gadgetGraph₂` is always-connected. -/
theorem gadgetGraph₂_alwaysConnected : G.gadgetGraph₂.AlwaysConnected :=
  G.gadgetGraphWithDone_alwaysConnected Finset.univ

/-! ### Helper Classification of Static Edges in `G.gadgetGraphWithDone` -/

/-- No 1-transition edge is incident to an edge-gadget vertex `e₀, e₁, e₂`. -/
theorem not_trans1_of_e0_or_e1_or_e2 (v : Fin G.n)
    {x y : GadgetVertex G.n G.edges.length}
    (hx : (∃ j, x = .e0 j) ∨ (∃ j, x = .e1 j) ∨ (∃ j, x = .e2 j)) :
    ¬G.IsTrans1Edge v s(x, y) := by
  rintro ⟨p, hp, heq⟩
  obtain ⟨i, hi, h1, h2⟩ := mem_consecPairs_iff.mp hp
  have hxmem : x ∈ G.pathVerts v := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← h1]; exact List.getElem_mem _
    · rw [← h2]; exact List.getElem_mem _
  simp only [pathVerts, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.not_mem_nil, or_false] at hxmem
  rcases hx with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rcases hxmem with h | ⟨q, _, h | h⟩ | h <;> cases h
  · rcases hxmem with h | ⟨q, _, h | h⟩ | h <;> cases h
  · rcases hxmem with h | ⟨q, _, h | h⟩ | h <;> cases h

/-- No spine edge is incident to a vertex outside `{v₃ v} ∪ {e₀ j}`. -/
theorem not_spine_of_not_v3_e0 {x y : GadgetVertex G.n G.edges.length}
    (hx : (∀ v, x ≠ .v3 v) ∧ (∀ j, x ≠ .e0 j)) :
    ¬G.IsSpineEdge s(x, y) := by
  rintro ⟨p, hp, heq⟩
  obtain ⟨i, hi, h1, h2⟩ := mem_consecPairs_iff.mp hp
  have hmem : x ∈ G.spineVerts := by
    rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
    · rw [ha, ← h1]; exact List.getElem_mem _
    · rw [ha, ← h2]; exact List.getElem_mem _
  simp only [spineVerts, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hmem
  rcases hmem with ⟨v, hv⟩ | ⟨j, hj⟩
  · exact hx.1 v hv.symm
  · exact hx.2 j hj.symm

/-- `{v₁, v₂}` is a 1-transition edge of `v` iff `v` is isolated (`incList v = []`). -/
theorem isTrans1Edge_v1_v2_iff {v : Fin G.n} :
    G.IsTrans1Edge v s(.v1 v, .v2 v) ↔ G.incList v = [] := by
  constructor
  · rintro ⟨p, hp, heq⟩
    by_contra hne
    obtain ⟨q, rest, hq⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨i, hi, h1, h2⟩ := mem_consecPairs_iff.mp hp
    have hlen : (G.pathVerts v).length = 2 * (G.incList v).length + 2 := by
      simp only [pathVerts, List.length_cons, List.length_append, List.length_flatMap,
        List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
      omega
    have hfirst : (G.pathVerts v)[0]'(by omega) = .v1 v := by simp [pathVerts]
    have hlast : (G.pathVerts v)[(G.pathVerts v).length - 1]'(by omega) = .v2 v := by
      have hge := List.getLast_eq_getElem (l := G.pathVerts v) (by simp [pathVerts])
      rw [← hge]
      simp [pathVerts]
    have hnd := G.nodup_pathVerts v
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hi0 : i = 0 := (List.Nodup.getElem_inj_iff hnd).mp (h1.trans (ha.symm.trans hfirst.symm))
      have hi1 : i + 1 = (G.pathVerts v).length - 1 :=
        (List.Nodup.getElem_inj_iff hnd).mp (h2.trans (hb.symm.trans hlast.symm))
      rw [hq] at hlen
      simp only [List.length_cons] at hlen
      omega
    · have hi0 : i + 1 = 0 :=
        (List.Nodup.getElem_inj_iff hnd).mp (h2.trans (ha.symm.trans hfirst.symm))
      omega
  · intro hemp
    refine ⟨(.v1 v, .v2 v), ?_, rfl⟩
    simp [pathVerts, hemp, consecPairs]

/-- Each `(ep j b, ep' j b)` pair is a 1-transition edge of vertex `endpoint j b`. -/
theorem isTrans1Edge_ep_ep' {j : Fin G.edges.length} {b : Bool} :
    G.IsTrans1Edge (G.endpoint j b) s(.ep j b, .ep' j b) := by
  have hmem : (j, b) ∈ G.incList (G.endpoint j b) := G.mem_incList_iff.mpr rfl
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  refine ⟨(.ep j b, .ep' j b), ?_, rfl⟩
  rw [mem_consecPairs_iff]
  let pre : List (GadgetVertex G.n G.edges.length) :=
    .v1 (G.endpoint j b) :: l₁.flatMap (fun p => [.ep p.1 p.2, .ep' p.1 p.2])
  let suf : List (GadgetVertex G.n G.edges.length) :=
    .ep j b :: .ep' j b :: (l₂.flatMap (fun p => [.ep p.1 p.2, .ep' p.1 p.2]) ++
      [.v2 (G.endpoint j b)])
  have hpath : G.pathVerts (G.endpoint j b) = pre ++ suf := by
    simp [pre, suf, pathVerts, hl]
  have htail : 1 < suf.length := by simp [suf]
  have hlen_lt : pre.length + 1 < (G.pathVerts (G.endpoint j b)).length := by
    rw [hpath, List.length_append]
    omega
  refine ⟨pre.length, hlen_lt, ?_, ?_⟩
  · simp only [hpath, List.getElem_append_right (le_refl _), Nat.sub_self, suf,
      List.getElem_cons_zero]
  · simp only [hpath]
    rw [List.getElem_append_right (Nat.le_succ _)]
    have hsub : pre.length + 1 - pre.length = 1 := by omega
    simp only [hsub, suf, List.getElem_cons_succ, List.getElem_cons_zero]

/-! ### Forward Direction (`VC ⇒ LCSR`, `main.tex:421-445`) -/

/-- Forward step on a single edge `j` using an activated vertex `v = endpoint j b`:
reconfigures edge-gadget `j` from `𝒢₁`-state to `𝒢₂`-state in `4` valid steps while keeping
`{v₁, v₂}` at snapshot `0`. -/
private theorem forward_edge_four_steps {Done : Finset (Fin G.edges.length)}
    {j : Fin G.edges.length} {b : Bool} (hj : j ∉ Done) :
    let v := G.endpoint j b
    let H₀ := (G.gadgetGraphWithDone Done).relabelEdge s(.v1 v, .v2 v) 1 0
    let H₁ := (G.gadgetGraphWithDone (insert j Done)).relabelEdge s(.v1 v, .v2 v) 1 0
    H₀.AlwaysConnected →
    ∃ seq, ValidReconfSeq H₀ H₁ seq ∧ seqLength seq = 4 := by
  intro v H₀ H₁ hH₀
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hinc_ne : G.incList v ≠ [] := by
    intro hemp
    have hmem : (j, b) ∈ G.incList v := G.mem_incList_iff.mpr rfl
    rw [hemp] at hmem
    exact List.not_mem_nil hmem
  let e_ep : Sym2 (GadgetVertex G.n G.edges.length) := s(.ep j b, .ep' j b)
  let e_02 : Sym2 (GadgetVertex G.n G.edges.length) := s(.e0 j, .e2 j)
  let e_01 : Sym2 (GadgetVertex G.n G.edges.length) := s(.e0 j, .e1 j)
  let e_act : Sym2 (GadgetVertex G.n G.edges.length) := s(.v1 v, .v2 v)
  let Ha := H₀.relabelEdge e_ep 0 1
  let Hb := Ha.relabelEdge e_02 1 0
  let Hc := Hb.relabelEdge e_01 0 1
  let Hd := Hc.relabelEdge e_ep 1 0
  have hne_ep_act : e_ep ≠ e_act := by simp [e_ep, e_act]
  have hne_02_act : e_02 ≠ e_act := by simp [e_02, e_act]
  have hne_01_act : e_01 ≠ e_act := by simp [e_01, e_act]
  have hne_02_ep : e_02 ≠ e_ep := by simp [e_02, e_ep]
  have hne_01_ep : e_01 ≠ e_ep := by simp [e_01, e_ep]
  have hne_01_02 : e_01 ≠ e_02 := by simp [e_01, e_02]
  have hnot_ep_1 : ∀ D : Finset (Fin G.edges.length),
      (e_ep, (1 : Fin 2)) ∉ (G.gadgetGraphWithDone D).edges := by
    intro D
    rw [G.mem_edges_gadgetGraphWithDone]
    rintro (⟨w, h⟩ | ⟨_, w, h | h⟩ | ⟨j', h⟩ | ⟨j', h, _⟩ | ⟨j', h, _⟩ |
      ⟨h0, _⟩ | ⟨_, w, j', b', _, h | h⟩ | hsp)
    · simp [e_ep] at h
    · simp [e_ep] at h
    · simp [e_ep] at h
    · simp [e_ep] at h
    · simp [e_ep] at h
    · simp [e_ep] at h
    · exact h10 h0
    · simp [e_ep] at h
    · simp [e_ep] at h
    · exact G.not_spine_of_not_v3_e0 ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩ hsp
  have hnot_02 : ∀ {D : Finset (Fin G.edges.length)} {t : Fin 2},
      (t = 1 → j ∈ D) → (t = 0 → j ∉ D) →
      (e_02, t) ∉ (G.gadgetGraphWithDone D).edges := by
    intro D t ht1 ht0
    rw [G.mem_edges_gadgetGraphWithDone]
    rintro (⟨w, h⟩ | ⟨_, w, h | h⟩ | ⟨j', h⟩ | ⟨j', h, _⟩ | ⟨j', h, hiff⟩ |
      ⟨_, w, ht⟩ | ⟨_, w, j', b', _, h | h⟩ | hsp)
    · simp [e_02] at h
    · simp [e_02] at h
    · simp [e_02] at h
    · simp [e_02] at h
    · simp [e_02] at h
    · have hj' : j' = j := by simp [e_02] at h; exact h.symm
      subst hj'
      fin_cases t
      · exact h01 (hiff.mpr (ht0 rfl))
      · exact (hiff.mp rfl) (ht1 rfl)
    · exact G.not_trans1_of_e0_or_e1_or_e2 w (Or.inl ⟨j, rfl⟩) ht
    · simp [e_02] at h
    · simp [e_02] at h
    · exact G.not_spine_of_not_v3_e0 (x := .e2 j) (y := .e0 j)
        ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩ (by simpa only [Sym2.eq_swap] using hsp)
  have hnot_01 : ∀ {D : Finset (Fin G.edges.length)} {t : Fin 2},
      (t = 0 → j ∈ D) → (t = 1 → j ∉ D) →
      (e_01, t) ∉ (G.gadgetGraphWithDone D).edges := by
    intro D t ht0 ht1
    rw [G.mem_edges_gadgetGraphWithDone]
    rintro (⟨w, h⟩ | ⟨_, w, h | h⟩ | ⟨j', h⟩ | ⟨j', h, hiff⟩ | ⟨j', h, _⟩ |
      ⟨_, w, ht⟩ | ⟨_, w, j', b', _, h | h⟩ | hsp)
    · simp [e_01] at h
    · simp [e_01] at h
    · simp [e_01] at h
    · simp [e_01] at h
    · have hj' : j' = j := by simp [e_01] at h; exact h.symm
      subst hj'
      fin_cases t
      · exact (hiff.mp rfl) (ht0 rfl)
      · exact h10 (hiff.mpr (ht1 rfl))
    · simp [e_01] at h
    · exact G.not_trans1_of_e0_or_e1_or_e2 w (Or.inl ⟨j, rfl⟩) ht
    · simp [e_01] at h
    · simp [e_01] at h
    · exact G.not_spine_of_not_v3_e0 (x := .e1 j) (y := .e0 j)
        ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩ (by simpa only [Sym2.eq_swap] using hsp)
  have hact_in_1 : ∀ D : Finset (Fin G.edges.length),
      (e_act, (1 : Fin 2)) ∈ (G.gadgetGraphWithDone D).edges := fun D =>
    G.mem_edges_gadgetGraphWithDone.mpr (Or.inr (Or.inl ⟨rfl, v, Or.inl rfl⟩))
  have hact_not_0 : ∀ D : Finset (Fin G.edges.length),
      (e_act, (0 : Fin 2)) ∉ (G.gadgetGraphWithDone D).edges := by
    intro D
    rw [G.mem_edges_gadgetGraphWithDone]
    rintro (⟨w, h⟩ | ⟨h1, _⟩ | ⟨j', h⟩ | ⟨j', h, _⟩ | ⟨j', h, _⟩ |
      ⟨_, w, ht1⟩ | ⟨h1, _⟩ | hsp)
    · simp [e_act] at h
    · exact h01 h1
    · simp [e_act] at h
    · simp [e_act] at h
    · simp [e_act] at h
    · have hvw : w = v := by
        obtain ⟨p, hp, heq⟩ := ht1
        obtain ⟨i, hi, h1, h2⟩ := mem_consecPairs_iff.mp hp
        have hv1 : GadgetVertex.v1 v ∈ G.pathVerts w := by
          rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
          · rw [ha, ← h1]; exact List.getElem_mem _
          · rw [ha, ← h2]; exact List.getElem_mem _
        simp only [pathVerts, List.mem_cons, List.mem_append, List.mem_flatMap,
          List.not_mem_nil, or_false] at hv1
        rcases hv1 with h | ⟨q, _, h | h⟩ | h
        · cases h; rfl
        · cases h
        · cases h
        · cases h
      subst hvw
      exact hinc_ne (G.isTrans1Edge_v1_v2_iff.mp ht1)
    · exact h01 h1
    · exact G.not_spine_of_not_v3_e0 ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩ hsp
  have hrel_act : RelabelStep (G.gadgetGraphWithDone Done) H₀ e_act 1 0 :=
    relabelStep_iff.mpr ⟨hact_in_1 Done, hact_not_0 Done, rfl⟩
  -- Step (a): flip e_ep from 0 to 1
  have hep_in_H0 : (e_ep, (0 : Fin 2)) ∈ H₀.edges := by
    rw [hrel_act.edges_eq]
    refine Set.mem_insert_of_mem _ ⟨?_, fun h => hne_ep_act (Prod.mk.inj h).1⟩
    exact G.mem_edges_gadgetGraphWithDone.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, v, G.isTrans1Edge_ep_ep'⟩))))))
  have hep_not_H0_1 : (e_ep, (1 : Fin 2)) ∉ H₀.edges := by
    rw [hrel_act.edges_eq]
    rintro (h | ⟨hm, _⟩)
    · exact hne_ep_act (Prod.mk.inj h).1
    · exact hnot_ep_1 Done hm
  have hrel_a : RelabelStep H₀ Ha e_ep 0 1 :=
    relabelStep_iff.mpr ⟨hep_in_H0, hep_not_H0_1, rfl⟩
  have hnb_a : H₀.IsNonBridge e_ep 0 := by
    rw [isNonBridge_iff]
    refine ⟨hep_in_H0, ?_⟩
    rw [SimpleGraph.isBridge_iff, not_not]
    have hmem_inc : (j, b) ∈ G.incList v := G.mem_incList_iff.mpr rfl
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem_inc
    let pre : List (GadgetVertex G.n G.edges.length) :=
      .v1 v :: l₁.flatMap (fun p => [.ep p.1 p.2, .ep' p.1 p.2])
    let suf : List (GadgetVertex G.n G.edges.length) :=
      .ep j b :: .ep' j b ::
        (l₂.flatMap (fun p => [.ep p.1 p.2, .ep' p.1 p.2]) ++ [.v2 v])
    have hpath : G.pathVerts v = pre ++ suf := by
      simp [pre, suf, pathVerts, hl]
    have hnd := G.nodup_pathVerts v
    have htail : 1 < suf.length := by simp [suf]
    have hpre_lt : pre.length + 1 < (G.pathVerts v).length := by
      rw [hpath, List.length_append]
      omega
    have hv1_idx : (G.pathVerts v)[0]'(by omega) = .v1 v := by simp [pathVerts]
    have hep_idx : (G.pathVerts v)[pre.length]'(by omega) = .ep j b := by
      simp only [hpath, List.getElem_append_right (le_refl _), Nat.sub_self, suf,
        List.getElem_cons_zero]
    have hep'_idx : (G.pathVerts v)[pre.length + 1]'hpre_lt = .ep' j b := by
      simp only [hpath]
      rw [List.getElem_append_right (Nat.le_succ _)]
      have hsub : pre.length + 1 - pre.length = 1 := by omega
      simp only [hsub, suf, List.getElem_cons_succ, List.getElem_cons_zero]
    have hv2_idx : (G.pathVerts v)[(G.pathVerts v).length - 1]'(by omega) = .v2 v := by
      have hge := List.getLast_eq_getElem (l := G.pathVerts v) (by simp [pathVerts])
      rw [← hge]
      simp [pathVerts]
    have hedge_del : ∀ r (hr : r + 1 < (G.pathVerts v).length), r ≠ pre.length →
        ((H₀.snapshot 0).deleteEdges {e_ep}).Adj ((G.pathVerts v)[r]'(by omega))
          ((G.pathVerts v)[r + 1]'hr) := by
      intro r hr hne_r
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rw [← SimpleGraph.mem_edgeSet, ← mem_edges_iff, hrel_act.edges_eq]
        refine Set.mem_insert_of_mem _ ⟨G.mem_edges_gadgetGraphWithDone.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, v, _,
            mem_consecPairs_iff.mpr ⟨r, hr, rfl, rfl⟩, rfl⟩)))))), fun h => h01 (Prod.mk.inj h).2⟩
      · intro heq
        rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, hb⟩
        · have := (List.Nodup.getElem_inj_iff hnd).mp (ha.trans hep_idx.symm)
          exact hne_r this
        · have h1 := (List.Nodup.getElem_inj_iff hnd).mp (ha.trans hep'_idx.symm)
          have h2 := (List.Nodup.getElem_inj_iff hnd).mp (hb.trans hep_idx.symm)
          omega
    have hreach1 : ((H₀.snapshot 0).deleteEdges {e_ep}).Reachable (.v1 v) (.ep j b) := by
      rw [← hv1_idx, ← hep_idx]
      exact reachable_of_path_segment (Nat.zero_le _) (by omega) fun r hr _ hlt =>
        hedge_del r hr (by omega)
    have hreach2 : ((H₀.snapshot 0).deleteEdges {e_ep}).Reachable (.ep' j b) (.v2 v) := by
      rw [← hep'_idx, ← hv2_idx]
      exact reachable_of_path_segment (by omega) (by omega) fun r hr hge _ =>
        hedge_del r hr (by omega)
    have hadj_act : ((H₀.snapshot 0).deleteEdges {e_ep}).Adj (.v1 v) (.v2 v) := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨?_, hne_ep_act.symm⟩
      rw [← SimpleGraph.mem_edgeSet, ← mem_edges_iff, hrel_act.edges_eq]
      exact Set.mem_insert _ _
    exact hreach1.symm.trans (hadj_act.reachable.trans hreach2.symm)
  have hstep_a : ValidStep H₀ Ha :=
    validStep_iff_nonBridge.mpr ⟨hH₀, e_ep, 0, 1, hrel_a, hnb_a⟩
  -- Step (b): flip e_02 from 1 to 0
  have h02_in_Ha : (e_02, (1 : Fin 2)) ∈ Ha.edges := by
    rw [hrel_a.edges_eq, hrel_act.edges_eq]
    refine Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ ⟨?_,
      fun h => hne_02_act (Prod.mk.inj h).1⟩, fun h => hne_02_ep (Prod.mk.inj h).1⟩
    exact G.mem_edges_gadgetGraphWithDone.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, by simp [hj]⟩)))))
  have h02_not_Ha_0 : (e_02, (0 : Fin 2)) ∉ Ha.edges := by
    rw [hrel_a.edges_eq, hrel_act.edges_eq]
    rintro (h | ⟨h | ⟨hm, _⟩, _⟩)
    · exact hne_02_ep (Prod.mk.inj h).1
    · exact hne_02_act (Prod.mk.inj h).1
    · exact hnot_02 (fun h1 => (h01 h1).elim) (fun _ => hj) hm
  have hrel_b : RelabelStep Ha Hb e_02 1 0 :=
    relabelStep_iff.mpr ⟨h02_in_Ha, h02_not_Ha_0, rfl⟩
  have hnb_b : Ha.IsNonBridge e_02 1 := by
    rw [isNonBridge_iff]
    refine ⟨h02_in_Ha, ?_⟩
    rw [SimpleGraph.isBridge_iff, not_not]
    have h1 : ((Ha.snapshot 1).deleteEdges {e_02}).Adj (.e0 j) (.ep j b) := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨?_, by simp [e_02]⟩
      rw [← SimpleGraph.mem_edgeSet, ← mem_edges_iff, hrel_a.edges_eq, hrel_act.edges_eq]
      refine Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ ⟨G.mem_edges_gadgetGraphWithDone.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨rfl, v, j, b, rfl, Or.inl rfl⟩))))))),
        by simp [e_act]⟩, fun h => h10 (Prod.mk.inj h).2⟩
    have h2 : ((Ha.snapshot 1).deleteEdges {e_02}).Adj (.ep j b) (.ep' j b) := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨?_, hne_02_ep.symm⟩
      rw [← SimpleGraph.mem_edgeSet, ← mem_edges_iff, hrel_a.edges_eq]
      exact Set.mem_insert _ _
    have h3 : ((Ha.snapshot 1).deleteEdges {e_02}).Adj (.ep' j b) (.e2 j) := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨?_, by simp [e_02]⟩
      rw [← SimpleGraph.mem_edgeSet, ← mem_edges_iff, hrel_a.edges_eq, hrel_act.edges_eq]
      refine Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ ⟨G.mem_edges_gadgetGraphWithDone.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨rfl, v, j, b, rfl, Or.inr Sym2.eq_swap⟩))))))),
        by simp [e_act]⟩, fun h => h10 (Prod.mk.inj h).2⟩
    exact h1.reachable.trans (h2.reachable.trans h3.reachable)
  have hstep_b : ValidStep Ha Hb :=
    validStep_iff_nonBridge.mpr ⟨hstep_a.alwaysConnected_dst, e_02, 1, 0, hrel_b, hnb_b⟩
  -- Step (c): flip e_01 from 0 to 1
  have h01_in_Hb : (e_01, (0 : Fin 2)) ∈ Hb.edges := by
    rw [hrel_b.edges_eq, hrel_a.edges_eq, hrel_act.edges_eq]
    refine Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ ⟨?_,
      fun h => hne_01_act (Prod.mk.inj h).1⟩, fun h => hne_01_ep (Prod.mk.inj h).1⟩,
      fun h => hne_01_02 (Prod.mk.inj h).1⟩
    exact G.mem_edges_gadgetGraphWithDone.mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, by simp [hj]⟩))))
  have h01_not_Hb_1 : (e_01, (1 : Fin 2)) ∉ Hb.edges := by
    rw [hrel_b.edges_eq, hrel_a.edges_eq, hrel_act.edges_eq]
    rintro (h | ⟨h | ⟨h | ⟨hm, _⟩, _⟩, _⟩)
    · exact hne_01_02 (Prod.mk.inj h).1
    · exact hne_01_ep (Prod.mk.inj h).1
    · exact hne_01_act (Prod.mk.inj h).1
    · exact hnot_01 (fun h0 => (h10 h0).elim) (fun _ => hj) hm
  have hrel_c : RelabelStep Hb Hc e_01 0 1 :=
    relabelStep_iff.mpr ⟨h01_in_Hb, h01_not_Hb_1, rfl⟩
  have hnb_c : Hb.IsNonBridge e_01 0 := by
    rw [isNonBridge_iff]
    refine ⟨h01_in_Hb, ?_⟩
    rw [SimpleGraph.isBridge_iff, not_not]
    have h1 : ((Hb.snapshot 0).deleteEdges {e_01}).Adj (.e0 j) (.e2 j) := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨?_, hne_01_02.symm⟩
      rw [← SimpleGraph.mem_edgeSet, ← mem_edges_iff, hrel_b.edges_eq]
      exact Set.mem_insert _ _
    have h2 : ((Hb.snapshot 0).deleteEdges {e_01}).Adj (.e2 j) (.e1 j) := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨?_, by simp [e_01]⟩
      rw [← SimpleGraph.mem_edgeSet, ← mem_edges_iff, hrel_b.edges_eq, hrel_a.edges_eq,
        hrel_act.edges_eq]
      refine Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _
        ⟨G.mem_edges_gadgetGraphWithDone.mpr (Or.inr (Or.inr (Or.inl ⟨j, Sym2.eq_swap⟩))),
          fun h => h01 (Prod.mk.inj h).2⟩, by simp [e_ep]⟩,
        fun h => h01 (Prod.mk.inj h).2⟩
    exact h1.reachable.trans h2.reachable
  have hstep_c : ValidStep Hb Hc :=
    validStep_iff_nonBridge.mpr ⟨hstep_b.alwaysConnected_dst, e_01, 0, 1, hrel_c, hnb_c⟩
  -- Step (d): flip e_ep back from 1 to 0
  have hep_in_Hc : (e_ep, (1 : Fin 2)) ∈ Hc.edges := by
    rw [hrel_c.edges_eq, hrel_b.edges_eq, hrel_a.edges_eq]
    refine Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ ⟨Set.mem_insert _ _,
      fun h => hne_02_ep (Prod.mk.inj h).1.symm⟩, fun h => hne_01_ep (Prod.mk.inj h).1.symm⟩
  have hep_not_Hc_0 : (e_ep, (0 : Fin 2)) ∉ Hc.edges := by
    rw [hrel_c.edges_eq, hrel_b.edges_eq, hrel_a.edges_eq]
    rintro (h | ⟨h | ⟨h | ⟨_, hne⟩, _⟩, _⟩)
    · exact hne_01_ep (Prod.mk.inj h).1.symm
    · exact hne_02_ep (Prod.mk.inj h).1.symm
    · exact h01 (Prod.mk.inj h).2
    · exact hne rfl
  have hrel_d : RelabelStep Hc Hd e_ep 1 0 :=
    relabelStep_iff.mpr ⟨hep_in_Hc, hep_not_Hc_0, rfl⟩
  have hnb_d : Hc.IsNonBridge e_ep 1 := by
    rw [isNonBridge_iff]
    refine ⟨hep_in_Hc, ?_⟩
    rw [SimpleGraph.isBridge_iff, not_not]
    have h1 : ((Hc.snapshot 1).deleteEdges {e_ep}).Adj (.ep j b) (.e0 j) := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨?_, by simp [e_ep]⟩
      rw [← SimpleGraph.mem_edgeSet, ← mem_edges_iff, hrel_c.edges_eq, hrel_b.edges_eq,
        hrel_a.edges_eq, hrel_act.edges_eq]
      refine Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _
        ⟨Set.mem_insert_of_mem _ ⟨G.mem_edges_gadgetGraphWithDone.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, v, j, b, rfl, Or.inl Sym2.eq_swap⟩))))))),
          by simp [e_act]⟩, fun h => h10 (Prod.mk.inj h).2⟩,
        by simp [e_02]⟩, fun h => h10 (Prod.mk.inj h).2⟩
    have h2 : ((Hc.snapshot 1).deleteEdges {e_ep}).Adj (.e0 j) (.e1 j) := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨?_, hne_01_ep⟩
      rw [← SimpleGraph.mem_edgeSet, ← mem_edges_iff, hrel_c.edges_eq]
      exact Set.mem_insert _ _
    have h3 : ((Hc.snapshot 1).deleteEdges {e_ep}).Adj (.e1 j) (.e2 j) := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨?_, by simp [e_ep]⟩
      rw [← SimpleGraph.mem_edgeSet, ← mem_edges_iff, hrel_c.edges_eq, hrel_b.edges_eq,
        hrel_a.edges_eq, hrel_act.edges_eq]
      refine Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _
        ⟨Set.mem_insert_of_mem _ ⟨G.mem_edges_gadgetGraphWithDone.mpr
          (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))),
          by simp [e_act]⟩, fun h => h10 (Prod.mk.inj h).2⟩,
        by simp [e_02]⟩, fun h => h10 (Prod.mk.inj h).2⟩
    have h4 : ((Hc.snapshot 1).deleteEdges {e_ep}).Adj (.e2 j) (.ep' j b) := by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨?_, by simp [e_ep]⟩
      rw [← SimpleGraph.mem_edgeSet, ← mem_edges_iff, hrel_c.edges_eq, hrel_b.edges_eq,
        hrel_a.edges_eq, hrel_act.edges_eq]
      refine Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _
        ⟨Set.mem_insert_of_mem _ ⟨G.mem_edges_gadgetGraphWithDone.mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, v, j, b, rfl, Or.inr rfl⟩))))))),
          by simp [e_act]⟩, fun h => h10 (Prod.mk.inj h).2⟩,
        by simp [e_02]⟩, fun h => h10 (Prod.mk.inj h).2⟩
    exact h1.reachable.trans (h2.reachable.trans (h3.reachable.trans h4.reachable))
  have hstep_d : ValidStep Hc Hd :=
    validStep_iff_nonBridge.mpr ⟨hstep_c.alwaysConnected_dst, e_ep, 1, 0, hrel_d, hnb_d⟩
  -- Verify Hd = H₁
  have hHd_eq : Hd = H₁ := by
    have hrel_act_ins : RelabelStep (G.gadgetGraphWithDone (insert j Done)) H₁ e_act 1 0 :=
      relabelStep_iff.mpr ⟨hact_in_1 (insert j Done), hact_not_0 (insert j Done), rfl⟩
    rw [eq_iff_edges_eq]
    ext ⟨e, t⟩
    rw [hrel_d.edges_eq, hrel_c.edges_eq, hrel_b.edges_eq, hrel_a.edges_eq, hrel_act.edges_eq,
      hrel_act_ins.edges_eq]
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq,
      G.mem_edges_gadgetGraphWithDone]
    by_cases he_ep : e = e_ep
    · subst he_ep
      have h0_pred' : G.gadgetEdgePred (insert j Done) e_ep 0 :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, v, G.isTrans1Edge_ep_ep'⟩)))))
      have h1_pred' : ¬G.gadgetEdgePred (insert j Done) e_ep 1 := fun h =>
        hnot_ep_1 (insert j Done) (G.mem_edges_gadgetGraphWithDone.mpr h)
      fin_cases t <;> simp [hne_ep_act, hne_01_ep.symm, hne_02_ep.symm, h0_pred', h1_pred']
    · by_cases he_01 : e = e_01
      · subst he_01
        have h0_not_ins : ¬G.gadgetEdgePred (insert j Done) e_01 0 := fun h =>
          hnot_01 (fun _ => Finset.mem_insert_self _ _) (fun h1 => (h01 h1).elim)
            (G.mem_edges_gadgetGraphWithDone.mpr h)
        have h1_ins : G.gadgetEdgePred (insert j Done) e_01 1 :=
          Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, by simp⟩)))
        fin_cases t <;> simp [hne_01_ep, hne_01_02, hne_01_act, h0_not_ins, h1_ins]
      · by_cases he_02 : e = e_02
        · subst he_02
          have h0_ins : G.gadgetEdgePred (insert j Done) e_02 0 :=
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, by simp⟩))))
          have h1_not_ins : ¬G.gadgetEdgePred (insert j Done) e_02 1 := fun h =>
            hnot_02 (fun _ => Finset.mem_insert_self _ _) (fun h0 => (h10 h0).elim)
              (G.mem_edges_gadgetGraphWithDone.mpr h)
          fin_cases t <;> simp [hne_02_ep, hne_01_02.symm, hne_02_act, h0_ins, h1_not_ins]
        · have hpred_iff : G.gadgetEdgePred Done e t ↔ G.gadgetEdgePred (insert j Done) e t := by
            unfold gadgetEdgePred
            have h1 : (∃ j', e = s(.e0 j', .e1 j') ∧ (t = 0 ↔ j' ∉ Done)) ↔
                (∃ j', e = s(.e0 j', .e1 j') ∧ (t = 0 ↔ j' ∉ insert j Done)) := by
              constructor <;> rintro ⟨j', rfl, hiff⟩ <;> refine ⟨j', rfl, ?_⟩
              · have hne : j' ≠ j := fun h => he_01 (h ▸ rfl)
                simpa only [Finset.mem_insert, hne, false_or] using hiff
              · have hne : j' ≠ j := fun h => he_01 (h ▸ rfl)
                simpa only [Finset.mem_insert, hne, false_or] using hiff
            have h2 : (∃ j', e = s(.e0 j', .e2 j') ∧ (t = 1 ↔ j' ∉ Done)) ↔
                (∃ j', e = s(.e0 j', .e2 j') ∧ (t = 1 ↔ j' ∉ insert j Done)) := by
              constructor <;> rintro ⟨j', rfl, hiff⟩ <;> refine ⟨j', rfl, ?_⟩
              · have hne : j' ≠ j := fun h => he_02 (h ▸ rfl)
                simpa only [Finset.mem_insert, hne, false_or] using hiff
              · have hne : j' ≠ j := fun h => he_02 (h ▸ rfl)
                simpa only [Finset.mem_insert, hne, false_or] using hiff
            simp only [h1, h2]
          simp [he_ep, he_01, he_02, hpred_iff]
  rw [← hHd_eq]
  have h12 := (validReconfSeq_pair hstep_a).append (validReconfSeq_pair hstep_b)
  have h13 := h12.append (validReconfSeq_pair hstep_c)
  have h14 := h13.append (validReconfSeq_pair hstep_d)
  refine ⟨_, h14, ?_⟩
  rw [seqLength_append_tail h13 (validReconfSeq_pair hstep_d),
    seqLength_append_tail h12 (validReconfSeq_pair hstep_c),
    seqLength_append_tail (validReconfSeq_pair hstep_a) (validReconfSeq_pair hstep_b)]
  simp only [seqLength_eq, List.length_cons, List.length_nil]

/-- Forward step on one vertex `v`: given a duplicate-free list `js` of edges incident to `v` and
outside `Done`, flips all edge-gadgets in `js` in at most `2 + 4 * js.length` steps. -/
private theorem forward_vertex_steps (v : Fin G.n)
    (Done : Finset (Fin G.edges.length)) (js : List (Fin G.edges.length × Bool))
    (hnd : (js.map Prod.fst).Nodup)
    (hinc : ∀ p ∈ js, G.endpoint p.1 p.2 = v)
    (hdisj : ∀ p ∈ js, p.1 ∉ Done) :
    ∃ seq, ValidReconfSeq (G.gadgetGraphWithDone Done)
        (G.gadgetGraphWithDone (Done ∪ (js.map Prod.fst).toFinset)) seq ∧
      seqLength seq ≤ 2 + 4 * js.length := by
  cases js with
  | nil =>
    simp only [List.map_nil, List.toFinset_nil, Finset.union_empty, List.length_nil, mul_zero,
      add_zero]
    exact ⟨[G.gadgetGraphWithDone Done],
      validReconfSeq_singleton (G.gadgetGraphWithDone_alwaysConnected Done),
      by simp [seqLength_singleton]⟩
  | cons p₀ rest =>
    let js := p₀ :: rest
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hinc_ne : G.incList v ≠ [] := by
      intro hemp
      have hmem : p₀ ∈ G.incList v := G.mem_incList_iff.mpr (hinc p₀ List.mem_cons_self)
      rw [hemp] at hmem
      exact List.not_mem_nil hmem
    let e_act : Sym2 (GadgetVertex G.n G.edges.length) := s(.v1 v, .v2 v)
    have hact_not_0 : ∀ D : Finset (Fin G.edges.length),
        (e_act, (0 : Fin 2)) ∉ (G.gadgetGraphWithDone D).edges := by
      intro D
      rw [G.mem_edges_gadgetGraphWithDone]
      rintro (⟨w, h⟩ | ⟨h1, _⟩ | ⟨j', h⟩ | ⟨j', h, _⟩ | ⟨j', h, _⟩ |
        ⟨_, w, ht1⟩ | ⟨h1, _⟩ | hsp)
      · simp [e_act] at h
      · exact h01 h1
      · simp [e_act] at h
      · simp [e_act] at h
      · simp [e_act] at h
      · have hvw : w = v := by
          obtain ⟨q, hq, heq⟩ := ht1
          obtain ⟨i, hi, h1, h2⟩ := mem_consecPairs_iff.mp hq
          have hv1 : GadgetVertex.v1 v ∈ G.pathVerts w := by
            rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
            · rw [ha, ← h1]; exact List.getElem_mem _
            · rw [ha, ← h2]; exact List.getElem_mem _
          simp only [pathVerts, List.mem_cons, List.mem_append, List.mem_flatMap,
            List.not_mem_nil, or_false] at hv1
          rcases hv1 with h | ⟨q', _, h | h⟩ | h
          · cases h; rfl
          · cases h
          · cases h
          · cases h
        subst hvw
        exact hinc_ne (G.isTrans1Edge_v1_v2_iff.mp ht1)
      · exact h01 h1
      · exact G.not_spine_of_not_v3_e0 ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩ hsp
    have hrel_open : ∀ D : Finset (Fin G.edges.length),
        RelabelStep (G.gadgetGraphWithDone D)
          ((G.gadgetGraphWithDone D).relabelEdge e_act 1 0) e_act 1 0 := fun D =>
      relabelStep_iff.mpr ⟨G.mem_edges_gadgetGraphWithDone.mpr
        (Or.inr (Or.inl ⟨rfl, v, Or.inl rfl⟩)), hact_not_0 D, rfl⟩
    have hstep_open : ∀ D : Finset (Fin G.edges.length),
        ValidStep (G.gadgetGraphWithDone D) ((G.gadgetGraphWithDone D).relabelEdge e_act 1 0) := by
      intro D
      refine validStep_iff_nonBridge.mpr ⟨G.gadgetGraphWithDone_alwaysConnected D, e_act, 1, 0,
        hrel_open D, ?_⟩
      rw [isNonBridge_iff]
      refine ⟨G.mem_edges_gadgetGraphWithDone.mpr (Or.inr (Or.inl ⟨rfl, v, Or.inl rfl⟩)), ?_⟩
      rw [SimpleGraph.isBridge_iff, not_not]
      have h13 :
          (((G.gadgetGraphWithDone D).snapshot 1).deleteEdges {e_act}).Adj (.v1 v) (.v3 v) := by
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, G.adj_gadgetGraphWithDone]
        exact ⟨Or.inl ⟨v, Sym2.eq_swap⟩, by simp [e_act]⟩
      have h32 :
          (((G.gadgetGraphWithDone D).snapshot 1).deleteEdges {e_act}).Adj (.v3 v) (.v2 v) := by
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, G.adj_gadgetGraphWithDone]
        exact ⟨Or.inr (Or.inl ⟨rfl, v, Or.inr Sym2.eq_swap⟩), by simp [e_act]⟩
      exact h13.reachable.trans h32.reachable
    have hinner : ∀ (l : List (Fin G.edges.length × Bool)) (D : Finset (Fin G.edges.length)),
        (l.map Prod.fst).Nodup →
        (∀ p ∈ l, G.endpoint p.1 p.2 = v) →
        (∀ p ∈ l, p.1 ∉ D) →
        ∃ seq, ValidReconfSeq ((G.gadgetGraphWithDone D).relabelEdge e_act 1 0)
            ((G.gadgetGraphWithDone (D ∪ (l.map Prod.fst).toFinset)).relabelEdge e_act 1 0) seq ∧
          seqLength seq = 4 * l.length := by
      intro l
      induction l with
      | nil =>
        intro D _ _ _
        simp only [List.map_nil, List.toFinset_nil, Finset.union_empty, List.length_nil, mul_zero]
        exact ⟨_, validReconfSeq_singleton (hstep_open D).alwaysConnected_dst,
          seqLength_singleton _⟩
      | cons p tl ih =>
        intro D hnd_l hinc_l hdisj_l
        rw [List.map_cons, List.nodup_cons] at hnd_l
        have hp_end : G.endpoint p.1 p.2 = v := hinc_l p List.mem_cons_self
        have hp_notD : p.1 ∉ D := hdisj_l p List.mem_cons_self
        have hstep4 := G.forward_edge_four_steps (Done := D) (j := p.1) (b := p.2) hp_notD
        rw [hp_end] at hstep4
        obtain ⟨s1, hs1, hlen1⟩ := hstep4 (hstep_open D).alwaysConnected_dst
        have hdisj_tl : ∀ q ∈ tl, q.1 ∉ insert p.1 D := by
          intro q hq hmem
          rcases Finset.mem_insert.mp hmem with heq | hD
          · exact hnd_l.1 (heq ▸ List.mem_map_of_mem hq)
          · exact hdisj_l q (List.mem_cons_of_mem _ hq) hD
        obtain ⟨s2, hs2, hlen2⟩ := ih (insert p.1 D) hnd_l.2
          (fun q hq => hinc_l q (List.mem_cons_of_mem _ hq)) hdisj_tl
        have hunion : insert p.1 D ∪ (tl.map Prod.fst).toFinset =
            D ∪ ((p :: tl).map Prod.fst).toFinset := by
          ext j
          simp only [Finset.mem_union, Finset.mem_insert, List.map_cons, List.toFinset_cons]
          tauto
        rw [hunion] at hs2
        refine ⟨s1 ++ s2.tail, hs1.append hs2, ?_⟩
        rw [seqLength_append_tail hs1 hs2, hlen1, hlen2, List.length_cons]
        omega
    obtain ⟨smid, hsmid, hlen_mid⟩ := hinner js Done hnd hinc hdisj
    set Dfinal := Done ∪ (js.map Prod.fst).toFinset
    have hstep_close : ValidStep ((G.gadgetGraphWithDone Dfinal).relabelEdge e_act 1 0)
        (G.gadgetGraphWithDone Dfinal) := (hstep_open Dfinal).symm
    have h12 := (validReconfSeq_pair (hstep_open Done)).append hsmid
    have h13 := h12.append (validReconfSeq_pair hstep_close)
    refine ⟨_, h13, ?_⟩
    rw [seqLength_append_tail h12 (validReconfSeq_pair hstep_close),
      seqLength_append_tail (validReconfSeq_pair (hstep_open Done)) hsmid, hlen_mid]
    simp only [seqLength_eq, List.length_cons, List.length_nil, js]
    omega

/-- **Forward direction (`VC ⇒ LCSR`, `main.tex:421-445`):**
if `C : Finset (Fin G.n)` is a vertex cover of `G`, then there is a valid reconfiguration sequence
from `G.gadgetGraph₁` to `G.gadgetGraph₂` of length at most `2 * C.card + 4 * G.edges.length`. -/
theorem exists_validReconfSeq_of_vertexCover {C : Finset (Fin G.n)}
    (hC : ∀ j : Fin G.edges.length, G.edges[j.val].1 ∈ C ∨ G.edges[j.val].2 ∈ C) :
    ∃ seq, ValidReconfSeq G.gadgetGraph₁ G.gadgetGraph₂ seq ∧
      seqLength seq ≤ 2 * C.card + 4 * G.edges.length := by
  classical
  -- Assign each edge j to a unique covering vertex owner j ∈ C
  let owner : Fin G.edges.length → Fin G.n := fun j =>
    if G.edges[j.val].1 ∈ C then G.edges[j.val].1 else G.edges[j.val].2
  let ownerSide : Fin G.edges.length → Bool := fun j =>
    if G.edges[j.val].1 ∈ C then false else true
  have howner_mem : ∀ j, owner j ∈ C := fun j => by
    dsimp only [owner]
    split_ifs with h
    · exact h
    · exact (hC j).resolve_left h
  have howner_end : ∀ j, G.endpoint j (ownerSide j) = owner j := fun j => by
    by_cases h : G.edges[j.val].1 ∈ C <;> simp [owner, ownerSide, endpoint, h]
  let ownedBy : Fin G.n → List (Fin G.edges.length × Bool) := fun v =>
    ((List.finRange G.edges.length).filter fun j => decide (owner j = v)).map fun j =>
      (j, ownerSide j)
  have howned_nodup : ∀ v, ((ownedBy v).map Prod.fst).Nodup := fun v => by
    have hmap : (ownedBy v).map Prod.fst =
        (List.finRange G.edges.length).filter fun j => decide (owner j = v) := by
      simp [ownedBy, List.map_map, Function.comp_def]
    rw [hmap]
    exact (List.nodup_finRange _).filter _
  have howned_inc : ∀ v p, p ∈ ownedBy v → G.endpoint p.1 p.2 = v := by
    intro v p hp
    simp only [ownedBy, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [howner_end j, hj]
  have hmem_owned : ∀ v j, j ∈ (ownedBy v).map Prod.fst ↔ owner j = v := by
    intro v j
    simp [ownedBy]
  -- Fold over C.toList
  have hloop : ∀ (vs : List (Fin G.n)) (Done : Finset (Fin G.edges.length)),
      vs.Nodup →
      (∀ v ∈ vs, ∀ j, owner j = v → j ∉ Done) →
      ∃ seq, ValidReconfSeq (G.gadgetGraphWithDone Done)
          (G.gadgetGraphWithDone (Done ∪ Finset.univ.filter fun j => owner j ∈ vs)) seq ∧
        seqLength seq ≤ 2 * vs.length + 4 * (vs.map fun v => (ownedBy v).length).sum := by
    intro vs
    induction vs with
    | nil =>
      intro Done _ _
      have hemp :
          (Finset.univ.filter fun j : Fin G.edges.length => owner j ∈ ([] : List _)) = ∅ := by
        ext j; simp
      rw [hemp, Finset.union_empty]
      exact ⟨[G.gadgetGraphWithDone Done],
        validReconfSeq_singleton (G.gadgetGraphWithDone_alwaysConnected Done),
        by simp [seqLength_singleton]⟩
    | cons v rest ih =>
      intro Done hnd hdisj
      rw [List.nodup_cons] at hnd
      obtain ⟨s1, hs1, hlen1⟩ := G.forward_vertex_steps v Done (ownedBy v) (howned_nodup v)
        (howned_inc v) (fun p hp => hdisj v List.mem_cons_self p.1 ((hmem_owned v p.1).mp
          (List.mem_map_of_mem hp)))
      set D1 := Done ∪ ((ownedBy v).map Prod.fst).toFinset
      have hdisj_rest : ∀ w ∈ rest, ∀ j, owner j = w → j ∉ D1 := by
        intro w hw j hj hmem
        rcases Finset.mem_union.mp hmem with hD | hown
        · exact hdisj w (List.mem_cons_of_mem _ hw) j hj hD
        · rw [List.mem_toFinset, hmem_owned] at hown
          have heq : v = w := hown.symm.trans hj
          exact hnd.1 (heq ▸ hw)
      obtain ⟨s2, hs2, hlen2⟩ := ih D1 hnd.2 hdisj_rest
      have hunion : D1 ∪ Finset.univ.filter (fun j => owner j ∈ rest) =
          Done ∪ Finset.univ.filter (fun j => owner j ∈ v :: rest) := by
        ext j
        simp only [D1, Finset.mem_union, List.mem_toFinset, hmem_owned, Finset.mem_filter,
          Finset.mem_univ, true_and, List.mem_cons]
        tauto
      rw [hunion] at hs2
      refine ⟨s1 ++ s2.tail, hs1.append hs2, ?_⟩
      rw [seqLength_append_tail hs1 hs2, List.length_cons, List.map_cons, List.sum_cons]
      omega
  obtain ⟨seq, hseq, hlen⟩ :=
    hloop C.toList ∅ (Finset.nodup_toList C) (fun _ _ _ _ => Finset.notMem_empty _)
  have hfinal : (∅ ∪ Finset.univ.filter fun j : Fin G.edges.length => owner j ∈ C.toList) =
      Finset.univ := by
    ext j
    simp only [Finset.empty_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_toList,
      iff_true]
    exact howner_mem j
  rw [hfinal] at hseq
  have hsum_owned : (C.toList.map fun v => (ownedBy v).length).sum = G.edges.length := by
    have h1 : (C.toList.map fun v => (ownedBy v).length).sum =
        ∑ v ∈ C, (Finset.univ.filter fun j : Fin G.edges.length => owner j = v).card := by
      have hms : (C.toList.map fun v => (ownedBy v).length).sum =
          ∑ v ∈ C, (ownedBy v).length := by
        rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList C, Multiset.map_coe, Multiset.sum_coe]
      rw [hms]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hlen_o : (ownedBy v).length =
          ((List.finRange G.edges.length).filter fun j => decide (owner j = v)).length := by
        simp [ownedBy]
      rw [hlen_o, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1
      ext j
      simp
    rw [h1, ← Finset.card_biUnion]
    · have hbi : C.biUnion (fun v => Finset.univ.filter fun j : Fin G.edges.length => owner j = v) =
          Finset.univ := by
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨owner j, howner_mem j, rfl⟩
      rw [hbi, Finset.card_univ, Fintype.card_fin]
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hab (ha.symm.trans hb)
  refine ⟨seq, hseq, ?_⟩
  rw [Finset.length_toList, hsum_owned] at hlen
  exact hlen

end NormalizedGraph

end Papers.arxiv_2510_15593
