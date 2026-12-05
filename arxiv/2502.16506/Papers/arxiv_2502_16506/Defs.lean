module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiu Yuan, Youhuan Li, Lei Zou, Linglin
   Yang, "ShareDP: Finding k Disjoint Paths for Multiple Vertex Pairs", arXiv:2502.16506,
   https://arxiv.org/abs/2502.16506. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup

/-!
# ShareDP: Core Definitions for Batch $k$-Disjoint Paths and Split-Graphs

This module formalizes the foundational graph-theoretic notions from Sections 2 and 4 of
Zhiqiu Yuan, Youhuan Li, Lei Zou, and Linglin Yang,
*"ShareDP: Finding k Disjoint Paths for Multiple Vertex Pairs"* (`arXiv:2502.16506`):

* Preliminaries (`sec:problemdef`, `main.tex:226-241`): intermediate vertices, $P$-inner vertices,
  vertex/edge sets of a path family, internally vertex-disjoint simple directed paths, and the
  `batch-$k$DP` problem specification.
* Split-graph representation (`sec:splitgraph`, `main.tex:278-292`): `SplitVertex`
  ($v^{\mathrm{in}}$ and $v^{\mathrm{out}}$), the unit-capacity vertex-split flow network
  `unitSplitNetwork`, the edge-set path-flow invariant `IsUnitVertexFlow`, the residual
  split-graph `fullSplitDigraph`, the paper's collapsed split-graph `collapsedSplitDigraph`
  (splitting only $P$-inner vertices), and the single-query edge-cancellation update `toggleEdge`
  (`main.tex:643`).

All definitions reuse canonical `Mathlib` (`Digraph`) and `CslibFrontier` (`Digraph.IsDipath`,
`Digraph.InternallyDisjoint`, `Digraph.ArcDisjoint`, `Cslib.Algorithms.Lean.MaxFlow.Network`,
`Cslib.Algorithms.Lean.MaxFlow.pathArcs`) carriers.
-/

public section

namespace Papers.arxiv_2502_16506

open Cslib.Algorithms.Lean.MaxFlow

section Preliminaries

variable {V : Type*}

/-- A vertex `v` is *intermediate* in a path `p` from `s` to `t` if it appears in `p` and is
neither `s` nor `t` (Section 2, `main.tex:230`). -/
@[expose] def IsIntermediate (s t : V) (p : List V) (v : V) : Prop :=
  v ∈ p ∧ v ≠ s ∧ v ≠ t

/-- A vertex `v` is *$P$-inner* for a set of `s`–`t` paths `P` if it is intermediate in at least
one path in `P` (Section 2, `main.tex:230`). -/
@[expose] def IsPInner (s t : V) (P : Finset (List V)) (v : V) : Prop :=
  ∃ p ∈ P, IsIntermediate s t p v

/-- The set `V(P)` of vertices appearing in at least one path of `P`
(Section 2, `main.tex:232`). -/
@[expose] def pathSetVertices (P : Finset (List V)) : Set V :=
  {v | ∃ p ∈ P, v ∈ p}

/-- The set `E(P)` of directed edges appearing in at least one path of `P`
(Section 2, `main.tex:232`). -/
@[expose] def pathSetEdges (P : Finset (List V)) : Set (V × V) :=
  {e | ∃ p ∈ P, e ∈ pathArcs p}

/-- A family `P : Fin k → List V` constitutes `k` distinct, pairwise internally vertex-disjoint
simple directed `s`–`t` paths in `G` (Section 2, `main.tex:235-240`). -/
@[expose] def IsKDisjointPaths (G : Digraph V) (s t : V) (k : ℕ) (P : Fin k → List V) : Prop :=
  Function.Injective P ∧ (∀ i, G.IsDipath s t (P i)) ∧ Digraph.InternallyDisjoint s t P

/-- Predicate asserting that `G` admits `k` distinct, pairwise internally vertex-disjoint simple
directed `s`–`t` paths (Section 2, `main.tex:238-240`). -/
@[expose] def HasKDisjointPaths (G : Digraph V) (s t : V) (k : ℕ) : Prop :=
  ∃ P : Fin k → List V, IsKDisjointPaths G s t k P

/-- A single `k`DP query pairing a source vertex `src` with a target vertex `tgt`
(Section 2, `main.tex:239`). -/
@[ext]
structure BatchQuery (V : Type*) where
  /-- Source vertex `s`. -/
  src : V
  /-- Target vertex `t`. -/
  tgt : V
  deriving DecidableEq, Repr

/-- Specification of a sound and complete `batch-$k$DP` output on graph `G`, parameter `k`, and
query family `qs`: for each query `q`, `res q` is a list of distinct, pairwise internally
vertex-disjoint simple `(qs q).src`–`(qs q).tgt` paths in `G` of length at most `k`, achieving
length `k` if and only if `k` such paths exist (and maximizing the path count up to `k`). -/
@[expose] def IsBatchKDPResult (G : Digraph V) (k : ℕ) {Q : Type*} (qs : Q → BatchQuery V)
    (res : Q → List (List V)) : Prop :=
  ∀ q : Q,
    IsKDisjointPaths G (qs q).src (qs q).tgt (res q).length (fun i => (res q)[i.1]) ∧
    (res q).length ≤ k ∧
    ∀ m ≤ k, m ≤ (res q).length ↔ HasKDisjointPaths G (qs q).src (qs q).tgt m

private theorem pathArcs_eq_zip_tail : ∀ p : List V, pathArcs p = p.zip p.tail
  | [] => rfl
  | [_] => rfl
  | _ :: v :: rest => by
    simp only [pathArcs_cons_cons, List.tail_cons, List.zip_cons_cons]
    congr 1
    exact pathArcs_eq_zip_tail (v :: rest)

/-- In a simple `s`–`t` path, no arc starts at `t`. -/
theorem not_mem_pathArcs_of_fst_eq_last {p : List V} {t v : V} (hp : p.Nodup)
    (ht : p.getLast? = some t) : (t, v) ∉ pathArcs p := by
  induction p with
  | nil => simp
  | cons a rest ih =>
    rcases rest with _ | ⟨b, rest'⟩
    · simp
    · intro hmem
      simp only [pathArcs_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      obtain ⟨ha, hnd⟩ := List.nodup_cons.mp hp
      have ht' : (b :: rest').getLast? = some t := by simpa using ht
      rcases hmem with ⟨rfl, rfl⟩ | htail
      · exact ha (List.mem_of_getLast? ht')
      · exact ih hnd ht' htail

/-- If a simple `s`–`t` path contains the direct arc `(s, t)`, then the path equals `[s, t]`. -/
theorem eq_pair_of_mem_pathArcs_src_tgt {p : List V} {s t : V} (hp : p.Nodup)
    (hs : p.head? = some s) (ht : p.getLast? = some t) (hmem : (s, t) ∈ pathArcs p) :
    p = [s, t] := by
  rcases p with _ | ⟨a, rest⟩
  · simp at hs
  · simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    rcases rest with _ | ⟨b, rest'⟩
    · simp at hmem
    · obtain ⟨ha, hnd⟩ := List.nodup_cons.mp hp
      simp only [pathArcs_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl⟩ | htail
      · rcases rest' with _ | ⟨c, rest''⟩
        · rfl
        · exfalso
          have hlast : (c :: rest'').getLast? = some t := by simpa using ht
          exact (List.nodup_cons.mp hnd).1 (List.mem_of_getLast? hlast)
      · exact absurd (fst_mem_of_mem_pathArcs htail) ha

/-- For `s ≠ t`, a family of simple directed `s`–`t` paths is injective and internally
vertex-disjoint if and only if it is internally vertex-disjoint and arc-disjoint. -/
theorem isKDisjointPaths_iff_internallyDisjoint_and_arcDisjoint {G : Digraph V} {s t : V}
    (hst : s ≠ t) {k : ℕ} {P : Fin k → List V} :
    IsKDisjointPaths G s t k P ↔
      (∀ i, G.IsDipath s t (P i)) ∧ Digraph.InternallyDisjoint s t P ∧ Digraph.ArcDisjoint P := by
  constructor
  · rintro ⟨hinj, hdi, hint⟩
    refine ⟨hdi, hint, fun i j hij e hei hej => ?_⟩
    rcases e with ⟨u, v⟩
    rw [← pathArcs_eq_zip_tail] at hei hej
    have hu1 : u ∈ P i := fst_mem_of_mem_pathArcs hei
    have hv1 : v ∈ P i := snd_mem_of_mem_pathArcs hei
    have hu2 : u ∈ P j := fst_mem_of_mem_pathArcs hej
    have hv2 : v ∈ P j := snd_mem_of_mem_pathArcs hej
    have hne : u ≠ v := ne_of_mem_pathArcs (hdi i).1 hei
    have hno_t : u ≠ t := fun h =>
      not_mem_pathArcs_of_fst_eq_last (hdi i).1 (hdi i).2.2.1 (h ▸ hei)
    rcases hint hij u hu1 hu2 with rfl | rfl
    · rcases hint hij v hv1 hv2 with rfl | rfl
      · exact hne rfl
      · have hpi := eq_pair_of_mem_pathArcs_src_tgt (hdi i).1 (hdi i).2.1 (hdi i).2.2.1 hei
        have hpj := eq_pair_of_mem_pathArcs_src_tgt (hdi j).1 (hdi j).2.1 (hdi j).2.2.1 hej
        exact hij (hinj (hpi.trans hpj.symm))
    · exact hno_t rfl
  · rintro ⟨hdi, hint, harc⟩
    refine ⟨fun i j hEq => ?_, hdi, hint⟩
    by_contra hij
    have hne := pathArcs_ne_nil_of_head?_ne_getLast? hst (hdi i).2.1 (hdi i).2.2.1
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    have he1 : e ∈ (P i).zip (P i).tail := pathArcs_eq_zip_tail (P i) ▸ he
    exact harc hij e he1 (hEq ▸ he1)

/-- Monotonicity of `HasKDisjointPaths` in the path count `k`. -/
theorem hasKDisjointPaths_of_le {G : Digraph V} {s t : V} {m k : ℕ} (hmk : m ≤ k)
    (h : HasKDisjointPaths G s t k) : HasKDisjointPaths G s t m := by
  obtain ⟨P, hinj, hdi, hint⟩ := h
  refine ⟨fun i => P (Fin.castLE hmk i), ?_, fun i => hdi _, fun i j hij =>
    hint (fun hEq => hij (Fin.castLE_injective hmk hEq))⟩
  intro i j hEq
  exact Fin.castLE_injective hmk (hinj hEq)

end Preliminaries

section SplitGraphDefs

variable {V : Type*}

/-- A vertex of the vertex-split graph: each vertex `v : V` has an incoming copy `inV v`
($v^{\mathrm{in}}$) and an outgoing copy `outV v` ($v^{\mathrm{out}}$)
(Section 4, `main.tex:290`). -/
inductive SplitVertex (V : Type*) where
  /-- Incoming copy `v^{in}` of vertex `v`. -/
  | inV (v : V)
  /-- Outgoing copy `v^{out}` of vertex `v`. -/
  | outV (v : V)
  deriving DecidableEq, Repr

/-- Underlying original graph vertex of a `SplitVertex`. -/
@[expose] def SplitVertex.base : SplitVertex V → V
  | .inV v => v
  | .outV v => v

/-- Equivalence between `SplitVertex V` and `V × Bool` (`false` = `inV`, `true` = `outV`). -/
@[expose] def SplitVertex.equivProdBool : SplitVertex V ≃ V × Bool where
  toFun
    | .inV v => (v, false)
    | .outV v => (v, true)
  invFun
    | (v, false) => .inV v
    | (v, true) => .outV v
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨v, b⟩; cases b <;> rfl

instance [Fintype V] : Fintype (SplitVertex V) :=
  Fintype.ofEquiv (V × Bool) SplitVertex.equivProdBool.symm

/-- Cardinality of `SplitVertex V` is `2 * Fintype.card V`. -/
theorem card_splitVertex [Fintype V] :
    Fintype.card (SplitVertex V) = 2 * Fintype.card V := by
  rw [Fintype.card_congr SplitVertex.equivProdBool, Fintype.card_prod, Fintype.card_bool,
    Nat.mul_comm]

/-- Unit-capacity vertex-split flow network on `SplitVertex V`: non-loop arcs of `G` avoiding
entering `s` or leaving `t` connect `outV u → inV v` with capacity `1`, and every intermediate
vertex `v ≠ s, t` has internal arc `inV v → outV v` with capacity `1`. -/
@[expose] def unitSplitNetwork [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (s t : V) : Network (SplitVertex V) where
  cap x y :=
    match x, y with
    | .outV u, .inV v => if u ≠ v ∧ u ≠ t ∧ v ≠ s ∧ G.Adj u v then 1 else 0
    | .inV v, .outV w => if v = w ∧ v ≠ s ∧ v ≠ t then 1 else 0
    | _, _ => 0
  s := .outV s
  t := .inV t

@[simp]
theorem unitSplitNetwork_s [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (s t : V) :
    (unitSplitNetwork G s t).s = .outV s := rfl

@[simp]
theorem unitSplitNetwork_t [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (s t : V) :
    (unitSplitNetwork G s t).t = .inV t := rfl

theorem unitSplitNetwork_cap_outV_inV [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (s t u v : V) :
    (unitSplitNetwork G s t).cap (.outV u) (.inV v) =
      if u ≠ v ∧ u ≠ t ∧ v ≠ s ∧ G.Adj u v then 1 else 0 := rfl

theorem unitSplitNetwork_cap_inV_outV [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (s t v w : V) :
    (unitSplitNetwork G s t).cap (.inV v) (.outV w) =
      if v = w ∧ v ≠ s ∧ v ≠ t then 1 else 0 := rfl

@[simp]
theorem unitSplitNetwork_cap_inV_inV [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (s t u v : V) : (unitSplitNetwork G s t).cap (.inV u) (.inV v) = 0 := rfl

@[simp]
theorem unitSplitNetwork_cap_outV_outV [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (s t u v : V) : (unitSplitNetwork G s t).cap (.outV u) (.outV v) = 0 := rfl

/-- Outgoing neighbors of `u` in an edge set `F : Finset (V × V)`. -/
@[expose] def outVerts [DecidableEq V] (F : Finset (V × V)) (u : V) : Finset V :=
  (F.filter fun e => e.1 = u).image Prod.snd

/-- Incoming neighbors of `v` in an edge set `F : Finset (V × V)`. -/
@[expose] def inVerts [DecidableEq V] (F : Finset (V × V)) (v : V) : Finset V :=
  (F.filter fun e => e.2 = v).image Prod.fst

/-- Membership characterization for `outVerts`. -/
@[simp]
theorem mem_outVerts [DecidableEq V] {F : Finset (V × V)} {u v : V} :
    v ∈ outVerts F u ↔ (u, v) ∈ F := by
  simp only [outVerts, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
    exact hab
  · intro h
    exact ⟨u, v, ⟨h, rfl⟩, rfl⟩

/-- Membership characterization for `inVerts`. -/
@[simp]
theorem mem_inVerts [DecidableEq V] {F : Finset (V × V)} {u v : V} :
    u ∈ inVerts F v ↔ (u, v) ∈ F := by
  simp only [inVerts, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
    exact hab
  · intro h
    exact ⟨u, v, ⟨h, rfl⟩, rfl⟩

/-- Number of outgoing edges from `s` in `F` (the flow value for a valid path-flow state). -/
@[expose] def flowValue [DecidableEq V] (s : V) (F : Finset (V × V)) : ℕ :=
  (outVerts F s).card

@[simp]
theorem outVerts_empty [DecidableEq V] (u : V) : outVerts (∅ : Finset (V × V)) u = ∅ := by
  ext v; simp

@[simp]
theorem flowValue_empty [DecidableEq V] (s : V) : flowValue s (∅ : Finset (V × V)) = 0 := by
  simp [flowValue]

/-- Cardinality of `outVerts F s` equals `flowValue s F`. -/
theorem card_outVerts_eq_flowValue [DecidableEq V] (s : V) (F : Finset (V × V)) :
    (outVerts F s).card = flowValue s F := rfl

/-- Set of `$P$-inner` vertices in an edge set `F`: vertices `v ≠ s, t` with an outgoing arc
in `F`. Under `IsUnitVertexFlow`, this coincides with having an incoming arc in `F`. -/
@[expose] def innerVerts [DecidableEq V] (s t : V) (F : Finset (V × V)) : Finset V :=
  (F.image Prod.fst).filter fun v => v ≠ s ∧ v ≠ t

/-- Membership characterization for `innerVerts`. -/
theorem mem_innerVerts_iff [DecidableEq V] {s t : V} {F : Finset (V × V)} {v : V} :
    v ∈ innerVerts s t F ↔ v ≠ s ∧ v ≠ t ∧ ∃ w, (v, w) ∈ F := by
  simp only [innerVerts, Finset.mem_filter, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨⟨a, b, hab, rfl⟩, hvs, hvt⟩
    exact ⟨hvs, hvt, b, hab⟩
  · rintro ⟨hvs, hvt, w, hw⟩
    exact ⟨⟨v, w, hw, rfl⟩, hvs, hvt⟩

/-- `s` is never in `innerVerts s t F`. -/
@[simp]
theorem src_not_mem_innerVerts [DecidableEq V] {s t : V} {F : Finset (V × V)} :
    s ∉ innerVerts s t F := by
  simp [mem_innerVerts_iff]

/-- `t` is never in `innerVerts s t F`. -/
@[simp]
theorem tgt_not_mem_innerVerts [DecidableEq V] {s t : V} {F : Finset (V × V)} :
    t ∉ innerVerts s t F := by
  simp [mem_innerVerts_iff]

/-- Edge-set invariant for a feasible unit-vertex-capacity `s`–`t` flow on `G` without
antiparallel pairs: every edge is a non-loop arc of `G`, no antiparallel pair exists, no edge
enters `s` or leaves `t`, and every intermediate vertex `v ≠ s, t` has equal in-degree and
out-degree at most `1`. -/
structure IsUnitVertexFlow [DecidableEq V] (G : Digraph V) (s t : V)
    (F : Finset (V × V)) : Prop where
  /-- Every edge in `F` is a non-loop arc of `G`. -/
  mem_adj : ∀ ⦃u v : V⦄, (u, v) ∈ F → u ≠ v ∧ G.Adj u v
  /-- `F` has no antiparallel edges. -/
  no_antiparallel : ∀ ⦃u v : V⦄, (u, v) ∈ F → (v, u) ∉ F
  /-- No edge enters `s`. -/
  no_in_src : ∀ u : V, (u, s) ∉ F
  /-- No edge leaves `t`. -/
  no_out_tgt : ∀ v : V, (t, v) ∉ F
  /-- Flow conservation at every intermediate vertex `v ≠ s, t`. -/
  conserve : ∀ v : V, v ≠ s → v ≠ t → (inVerts F v).card = (outVerts F v).card
  /-- Unit vertex capacity at every intermediate vertex `v ≠ s, t`. -/
  unit_cap : ∀ v : V, v ≠ s → v ≠ t → (outVerts F v).card ≤ 1

/-- The empty edge set satisfies `IsUnitVertexFlow` with flow value `0`. -/
theorem isUnitVertexFlow_empty [DecidableEq V] (G : Digraph V) (s t : V) :
    IsUnitVertexFlow G s t ∅ where
  mem_adj _ _ h := by simp at h
  no_antiparallel _ _ h := by simp at h
  no_in_src _ := by simp
  no_out_tgt _ := by simp
  conserve _ _ _ := by simp [inVerts, outVerts]
  unit_cap _ _ _ := by simp [outVerts]

/-- Under `IsUnitVertexFlow`, `v ∈ innerVerts s t F` iff `v ≠ s, t` and some arc enters `v`. -/
theorem IsUnitVertexFlow.mem_innerVerts_iff_exists_in [DecidableEq V] {G : Digraph V} {s t : V}
    {F : Finset (V × V)} (hF : IsUnitVertexFlow G s t F) {v : V} :
    v ∈ innerVerts s t F ↔ v ≠ s ∧ v ≠ t ∧ ∃ u, (u, v) ∈ F := by
  rw [mem_innerVerts_iff]
  constructor
  · rintro ⟨hvs, hvt, w, hw⟩
    refine ⟨hvs, hvt, ?_⟩
    have hpos : 0 < (outVerts F v).card := Finset.card_pos.mpr ⟨w, mem_outVerts.mpr hw⟩
    rw [← hF.conserve v hvs hvt] at hpos
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, mem_inVerts.mp hu⟩
  · rintro ⟨hvs, hvt, u, hu⟩
    refine ⟨hvs, hvt, ?_⟩
    have hpos : 0 < (inVerts F v).card := Finset.card_pos.mpr ⟨u, mem_inVerts.mpr hu⟩
    rw [hF.conserve v hvs hvt] at hpos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, mem_outVerts.mp hw⟩

/-- Under `IsUnitVertexFlow`, any edge `(u, v) ∈ F` has `u ≠ t` and `v ≠ s`. -/
theorem IsUnitVertexFlow.ne_tgt_and_ne_src [DecidableEq V] {G : Digraph V} {s t : V}
    {F : Finset (V × V)} (hF : IsUnitVertexFlow G s t F) {u v : V} (h : (u, v) ∈ F) :
    u ≠ t ∧ v ≠ s :=
  ⟨fun hu => hF.no_out_tgt v (hu ▸ h), fun hv => hF.no_in_src u (hv ▸ h)⟩

/-- Under `IsUnitVertexFlow`, every intermediate vertex has at most one predecessor in `F`. -/
theorem IsUnitVertexFlow.in_unique [DecidableEq V] {G : Digraph V} {s t : V}
    {F : Finset (V × V)} (hF : IsUnitVertexFlow G s t F) {v u₁ u₂ : V}
    (hvs : v ≠ s) (hvt : v ≠ t) (h1 : (u₁, v) ∈ F) (h2 : (u₂, v) ∈ F) : u₁ = u₂ := by
  have hle : (inVerts F v).card ≤ 1 := by
    rw [hF.conserve v hvs hvt]
    exact hF.unit_cap v hvs hvt
  exact Finset.card_le_one.mp hle u₁ (mem_inVerts.mpr h1) u₂ (mem_inVerts.mpr h2)

/-- Under `IsUnitVertexFlow`, every intermediate vertex has at most one successor in `F`. -/
theorem IsUnitVertexFlow.out_unique [DecidableEq V] {G : Digraph V} {s t : V}
    {F : Finset (V × V)} (hF : IsUnitVertexFlow G s t F) {v w₁ w₂ : V}
    (hvs : v ≠ s) (hvt : v ≠ t) (h1 : (v, w₁) ∈ F) (h2 : (v, w₂) ∈ F) : w₁ = w₂ :=
  Finset.card_le_one.mp (hF.unit_cap v hvs hvt) w₁ (mem_outVerts.mpr h1) w₂ (mem_outVerts.mpr h2)

/-- Residual split-graph on `SplitVertex V` induced by `G`, terminals `s, t`, and edge set `F`:
unused non-loop arcs go `outV u → inV v`, used arcs reverse to `inV v → outV u`, non-`$P$-inner`
intermediate vertices have `inV v → outV v`, and `$P$-inner` vertices have reversed internal
arcs `outV v → inV v`. -/
@[expose] def fullSplitDigraph [DecidableEq V] (G : Digraph V) (s t : V)
    (F : Finset (V × V)) : Digraph (SplitVertex V) where
  Adj x y :=
    match x, y with
    | .outV u, .inV v =>
      (u ≠ v ∧ u ≠ t ∧ v ≠ s ∧ G.Adj u v ∧ (u, v) ∉ F) ∨ (u = v ∧ u ∈ innerVerts s t F)
    | .inV v, .outV u =>
      (v = u ∧ v ≠ s ∧ v ≠ t ∧ v ∉ innerVerts s t F) ∨ (u, v) ∈ F
    | _, _ => False

instance instDecidableRelFullSplitDigraph [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (s t : V) (F : Finset (V × V)) : DecidableRel (fullSplitDigraph G s t F).Adj := by
  intro x y
  cases x <;> cases y <;> simp only [fullSplitDigraph] <;> infer_instance

theorem fullSplitDigraph_adj_outV_inV [DecidableEq V] {G : Digraph V} {s t : V}
    {F : Finset (V × V)} {u v : V} :
    (fullSplitDigraph G s t F).Adj (.outV u) (.inV v) ↔
      (u ≠ v ∧ u ≠ t ∧ v ≠ s ∧ G.Adj u v ∧ (u, v) ∉ F) ∨ (u = v ∧ u ∈ innerVerts s t F) :=
  Iff.rfl

theorem fullSplitDigraph_adj_inV_outV [DecidableEq V] {G : Digraph V} {s t : V}
    {F : Finset (V × V)} {v u : V} :
    (fullSplitDigraph G s t F).Adj (.inV v) (.outV u) ↔
      (v = u ∧ v ≠ s ∧ v ≠ t ∧ v ∉ innerVerts s t F) ∨ (u, v) ∈ F :=
  Iff.rfl

@[simp]
theorem fullSplitDigraph_adj_inV_inV [DecidableEq V] {G : Digraph V} {s t : V}
    {F : Finset (V × V)} {u v : V} :
    ¬ (fullSplitDigraph G s t F).Adj (.inV u) (.inV v) :=
  not_false

@[simp]
theorem fullSplitDigraph_adj_outV_outV [DecidableEq V] {G : Digraph V} {s t : V}
    {F : Finset (V × V)} {u v : V} :
    ¬ (fullSplitDigraph G s t F).Adj (.outV u) (.outV v) :=
  not_false

/-- Entry node of vertex `v` in the collapsed split-graph: `inV v` if `v` is `$P$-inner`,
and unsplit `outV v` otherwise (Section 4, `main.tex:290`). -/
@[expose] def enterNode [DecidableEq V] (s t : V) (F : Finset (V × V)) (v : V) :
    SplitVertex V :=
  if v ∈ innerVerts s t F then .inV v else .outV v

theorem enterNode_of_mem [DecidableEq V] {s t : V} {F : Finset (V × V)} {v : V}
    (hv : v ∈ innerVerts s t F) : enterNode s t F v = .inV v := by
  simp [enterNode, hv]

theorem enterNode_of_not_mem [DecidableEq V] {s t : V} {F : Finset (V × V)} {v : V}
    (hv : v ∉ innerVerts s t F) : enterNode s t F v = .outV v := by
  simp [enterNode, hv]

/-- The paper's exact split-graph `𝒢_{G, P}` (Section 4, `main.tex:286-291`): only `$P$-inner`
vertices `v ∈ innerVerts s t F` are split into `inV v` and `outV v` (connected by the reversed
internal arc `outV v → inV v`); non-`$P$-inner` vertices remain unsplit at `outV v`; unused arcs
of `G` connect `outV u → enterNode s t F v`; and path edges `(u, v) ∈ F` are reversed to
`enterNode s t F v → outV u`. -/
@[expose] def collapsedSplitDigraph [DecidableEq V] (G : Digraph V) (s t : V)
    (F : Finset (V × V)) : Digraph (SplitVertex V) where
  Adj x y :=
    match x, y with
    | .outV u, .inV v =>
      v ∈ innerVerts s t F ∧
        ((u ≠ v ∧ u ≠ t ∧ v ≠ s ∧ G.Adj u v ∧ (u, v) ∉ F) ∨ u = v)
    | .outV u, .outV v =>
      (v ∉ innerVerts s t F ∧ u ≠ v ∧ u ≠ t ∧ v ≠ s ∧ G.Adj u v ∧ (u, v) ∉ F) ∨
        (u ∉ innerVerts s t F ∧ (v, u) ∈ F)
    | .inV v, .outV u => v ∈ innerVerts s t F ∧ (u, v) ∈ F
    | .inV _, .inV _ => False

instance instDecidableRelCollapsedSplitDigraph [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (s t : V) (F : Finset (V × V)) :
    DecidableRel (collapsedSplitDigraph G s t F).Adj := by
  intro x y
  cases x <;> cases y <;> simp only [collapsedSplitDigraph] <;> infer_instance

theorem collapsedSplitDigraph_adj_outV_inV [DecidableEq V] {G : Digraph V} {s t : V}
    {F : Finset (V × V)} {u v : V} :
    (collapsedSplitDigraph G s t F).Adj (.outV u) (.inV v) ↔
      v ∈ innerVerts s t F ∧ ((u ≠ v ∧ u ≠ t ∧ v ≠ s ∧ G.Adj u v ∧ (u, v) ∉ F) ∨ u = v) :=
  Iff.rfl

theorem collapsedSplitDigraph_adj_outV_outV [DecidableEq V] {G : Digraph V} {s t : V}
    {F : Finset (V × V)} {u v : V} :
    (collapsedSplitDigraph G s t F).Adj (.outV u) (.outV v) ↔
      (v ∉ innerVerts s t F ∧ u ≠ v ∧ u ≠ t ∧ v ≠ s ∧ G.Adj u v ∧ (u, v) ∉ F) ∨
        (u ∉ innerVerts s t F ∧ (v, u) ∈ F) :=
  Iff.rfl

theorem collapsedSplitDigraph_adj_inV_outV [DecidableEq V] {G : Digraph V} {s t : V}
    {F : Finset (V × V)} {v u : V} :
    (collapsedSplitDigraph G s t F).Adj (.inV v) (.outV u) ↔
      v ∈ innerVerts s t F ∧ (u, v) ∈ F :=
  Iff.rfl

@[simp]
theorem collapsedSplitDigraph_adj_inV_inV [DecidableEq V] {G : Digraph V} {s t : V}
    {F : Finset (V × V)} {u v : V} :
    ¬ (collapsedSplitDigraph G s t F).Adj (.inV u) (.inV v) :=
  not_false

/-- Single-query edge-cancellation update (Appendix A, `main.tex:643`): to add directed edge
`(u, v)`, cancel `(v, u)` if already present in `F`, otherwise insert `(u, v)`. -/
@[expose] def toggleEdge [DecidableEq V] (F : Finset (V × V)) (u v : V) : Finset (V × V) :=
  if (v, u) ∈ F then F.erase (v, u) else insert (u, v) F

theorem toggleEdge_of_mem [DecidableEq V] {F : Finset (V × V)} {u v : V} (h : (v, u) ∈ F) :
    toggleEdge F u v = F.erase (v, u) := by
  simp [toggleEdge, h]

theorem toggleEdge_of_not_mem [DecidableEq V] {F : Finset (V × V)} {u v : V} (h : (v, u) ∉ F) :
    toggleEdge F u v = insert (u, v) F := by
  simp [toggleEdge, h]

/-- Extract the projected cross-vertex directed edge `(u, v)` from a step in `fullSplitDigraph`
(returning `none` for internal split arcs `inV v ↔ outV v`). -/
@[expose] def crossStep : SplitVertex V × SplitVertex V → Option (V × V)
  | (.outV u, .inV v) => some (u, v)
  | (.inV v, .outV u) => some (v, u)
  | _ => none

@[simp]
theorem crossStep_outV_inV (u v : V) : crossStep (.outV u, .inV v) = some (u, v) := rfl

@[simp]
theorem crossStep_inV_outV (v u : V) : crossStep (.inV v, .outV u) = some (v, u) := rfl

@[simp]
theorem crossStep_inV_inV (u v : V) : crossStep (.inV u, .inV v) = none := rfl

@[simp]
theorem crossStep_outV_outV (u v : V) : crossStep (.outV u, .outV v) = none := rfl

/-- Directed non-loop cross-vertex edges `(a, b)` traversed by a split-graph path `π`:
forward non-path arc `outV u → inV v` (`u ≠ v`) yields `(u, v)`, reverse path arc
`inV v → outV u` (`u ≠ v`) yields `(v, u)` (which cancels `(u, v)` via `toggleEdge`), and
internal arcs `outV v ↔ inV v` are skipped. -/
@[expose] def crossArcs [DecidableEq V] (π : List (SplitVertex V)) : List (V × V) :=
  (pathArcs π).filterMap fun e =>
    match crossStep e with
    | some (a, b) => if a ≠ b then some (a, b) else none
    | none => none

/-- Every directed pair in `crossArcs π` is a non-loop (`e.1 ≠ e.2`). -/
theorem crossArcs_ne [DecidableEq V] {π : List (SplitVertex V)} {e : V × V}
    (he : e ∈ crossArcs π) : e.1 ≠ e.2 := by
  simp only [crossArcs, List.mem_filterMap] at he
  obtain ⟨p, _, hp⟩ := he
  cases hcs : crossStep p with
  | none => rw [hcs] at hp; simp at hp
  | some ab =>
    rcases ab with ⟨a, b⟩
    rw [hcs] at hp
    dsimp only at hp
    split_ifs at hp with hab
    cases hp
    exact hab

/-- Sequential edge-cancellation augmentation of `F` along a split-graph augmenting path `π`
(Appendix A, `main.tex:643`). -/
@[expose] def augmentEdges [DecidableEq V] (F : Finset (V × V))
    (π : List (SplitVertex V)) : Finset (V × V) :=
  (crossArcs π).foldl (fun acc e => toggleEdge acc e.1 e.2) F

end SplitGraphDefs

end Papers.arxiv_2502_16506
