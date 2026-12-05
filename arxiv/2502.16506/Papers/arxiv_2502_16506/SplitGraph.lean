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
public import Papers.arxiv_2502_16506.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Single-Query Split-Graph Equivalence and Flow Bridge

This module establishes the flow-network bridge and split-graph equivalence for Section 4
(`sec:splitgraph`, `main.tex:278-330`) of
*ShareDP: Finding k Disjoint Paths for Multiple Vertex Pairs* (`arXiv:2502.16506`):

* Exact correspondence between `IsUnitVertexFlow G s t F` and unit flows `toSplitFlow hF` on
  `unitSplitNetwork G s t`, identifying `fullSplitDigraph G s t F` with the residual digraph.
* Constructive equivalence (`expandCollapsedPath` / `collapseFullPath`) between the paper's
  split-graph `collapsedSplitDigraph G s t F` (splitting only `$P$-inner` vertices,
  `main.tex:286-291`) and `fullSplitDigraph G s t F`.
-/

public section

namespace Papers.arxiv_2502_16506

open Cslib.Algorithms.Lean.MaxFlow

section FlowBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Decompose a sum over `SplitVertex V` into sums over `inV` and `outV` copies. -/
theorem sum_splitVertex {M : Type*} [AddCommMonoid M] (g : SplitVertex V → M) :
    ∑ x : SplitVertex V, g x = ∑ v : V, g (.inV v) + ∑ v : V, g (.outV v) := by
  rw [Fintype.sum_equiv SplitVertex.equivProdBool (fun x => g x)
    (fun p => g (SplitVertex.equivProdBool.symm p)) (fun x => by simp)]
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

/-- Indicator sum of outgoing edges from `u` in `F` equals `(outVerts F u).card`. -/
theorem sum_ite_mem_eq_card_outVerts (F : Finset (V × V)) (u : V) :
    (∑ v : V, if (u, v) ∈ F then (1 : ℕ) else 0) = (outVerts F u).card := by
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext v
  simp

/-- Indicator sum of incoming edges to `v` in `F` equals `(inVerts F v).card`. -/
theorem sum_ite_mem_eq_card_inVerts (F : Finset (V × V)) (v : V) :
    (∑ u : V, if (u, v) ∈ F then (1 : ℕ) else 0) = (inVerts F v).card := by
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext u
  simp

omit [Fintype V] in
private theorem card_outVerts_eq_ite_inner {G : Digraph V} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) {v : V} (hvs : v ≠ s) (hvt : v ≠ t) :
    (outVerts F v).card = if v ∈ innerVerts s t F then 1 else 0 := by
  have hle := hF.unit_cap v hvs hvt
  by_cases hv : v ∈ innerVerts s t F
  · simp only [hv, ↓reduceIte]
    obtain ⟨_, _, w, hw⟩ := mem_innerVerts_iff.mp hv
    have hpos : 0 < (outVerts F v).card := Finset.card_pos.mpr ⟨w, mem_outVerts.mpr hw⟩
    omega
  · simp only [hv, ↓reduceIte]
    by_contra hne
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    exact hv (mem_innerVerts_iff.mpr ⟨hvs, hvt, w, mem_outVerts.mp hw⟩)

omit [Fintype V] in
private theorem card_inVerts_eq_ite_inner {G : Digraph V} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) {v : V} (hvs : v ≠ s) (hvt : v ≠ t) :
    (inVerts F v).card = if v ∈ innerVerts s t F then 1 else 0 := by
  rw [hF.conserve v hvs hvt, card_outVerts_eq_ite_inner hF hvs hvt]

/-- Feasible integral flow on `unitSplitNetwork G s t` induced by a valid unit-vertex-capacity
edge set `F`. -/
def toSplitFlow {G : Digraph V} [DecidableRel G.Adj] {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) : (unitSplitNetwork G s t).Flow where
  toFun x y :=
    match x, y with
    | .outV u, .inV v => if (u, v) ∈ F then 1 else 0
    | .inV v, .outV w => if v = w ∧ v ∈ innerVerts s t F then 1 else 0
    | _, _ => 0
  le_cap x y := by
    cases x <;> cases y
    · exact Nat.zero_le _
    · rename_i v w
      dsimp only
      rw [unitSplitNetwork_cap_inV_outV]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        obtain ⟨rfl, hv⟩ := h1
        obtain ⟨hvs, hvt, _⟩ := mem_innerVerts_iff.mp hv
        exact h2 ⟨rfl, hvs, hvt⟩
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    · rename_i u v
      dsimp only
      rw [unitSplitNetwork_cap_outV_inV]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        obtain ⟨hne, hadj⟩ := hF.mem_adj h1
        obtain ⟨hut, hvs⟩ := hF.ne_tgt_and_ne_src h1
        exact h2 ⟨hne, hut, hvs, hadj⟩
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  conserve x hs ht := by
    cases x with
    | inV v =>
      have hvt : v ≠ t := fun h => ht (by rw [h]; rfl)
      simp only [sum_splitVertex, Finset.sum_const_zero, zero_add]
      rw [sum_ite_mem_eq_card_inVerts]
      have hright : (∑ w : V, if v = w ∧ v ∈ innerVerts s t F then (1 : ℕ) else 0) =
          if v ∈ innerVerts s t F then 1 else 0 := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hw
          simp [hw.symm]
        · intro hv
          exact absurd (Finset.mem_univ v) hv
      rw [hright]
      by_cases hvs : v = s
      · subst hvs
        have hemp : inVerts F v = ∅ := by
          ext u
          simp [hF.no_in_src u]
        simp [hemp]
      · exact card_inVerts_eq_ite_inner hF hvs hvt
    | outV v =>
      have hvs : v ≠ s := fun h => hs (by rw [h]; rfl)
      simp only [sum_splitVertex, Finset.sum_const_zero, add_zero]
      rw [sum_ite_mem_eq_card_outVerts]
      have hleft : (∑ u : V, if u = v ∧ u ∈ innerVerts s t F then (1 : ℕ) else 0) =
          if v ∈ innerVerts s t F then 1 else 0 := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ hu
          simp [hu]
        · intro hv
          exact absurd (Finset.mem_univ v) hv
      rw [hleft]
      by_cases hvt : v = t
      · subst hvt
        have hemp : outVerts F v = ∅ := by
          ext w
          simp [hF.no_out_tgt w]
        simp [hemp]
      · exact (card_outVerts_eq_ite_inner hF hvs hvt).symm

@[simp]
theorem toSplitFlow_outV_inV {G : Digraph V} [DecidableRel G.Adj] {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) (u v : V) :
    toSplitFlow hF (.outV u) (.inV v) = if (u, v) ∈ F then 1 else 0 := by rfl

@[simp]
theorem toSplitFlow_inV_outV {G : Digraph V} [DecidableRel G.Adj] {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) (v w : V) :
    toSplitFlow hF (.inV v) (.outV w) = if v = w ∧ v ∈ innerVerts s t F then 1 else 0 := by rfl

@[simp]
theorem toSplitFlow_inV_inV {G : Digraph V} [DecidableRel G.Adj] {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) (u v : V) :
    toSplitFlow hF (.inV u) (.inV v) = 0 := by rfl

@[simp]
theorem toSplitFlow_outV_outV {G : Digraph V} [DecidableRel G.Adj] {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) (u v : V) :
    toSplitFlow hF (.outV u) (.outV v) = 0 := by rfl

/-- The flow value of `toSplitFlow hF` equals `flowValue s F`. -/
theorem toSplitFlow_value {G : Digraph V} [DecidableRel G.Adj] {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) :
    (toSplitFlow hF).value = (flowValue s F : ℤ) := by
  rw [Network.Flow.value, Network.Flow.netOut, ← Nat.cast_sum, ← Nat.cast_sum]
  change ((∑ y : SplitVertex V, toSplitFlow hF (.outV s) y : ℕ) : ℤ) -
    ((∑ x : SplitVertex V, toSplitFlow hF x (.outV s) : ℕ) : ℤ) = _
  rw [sum_splitVertex, sum_splitVertex]
  simp only [toSplitFlow_outV_inV, toSplitFlow_outV_outV, toSplitFlow_inV_outV,
    Finset.sum_const_zero, add_zero, sum_ite_mem_eq_card_outVerts]
  have hin : (∑ u : V, if u = s ∧ u ∈ innerVerts s t F then (1 : ℕ) else 0) = 0 :=
    Finset.sum_eq_zero fun u _ => by
      split_ifs with h
      · exact absurd (h.1 ▸ h.2) src_not_mem_innerVerts
      · rfl
  rw [hin, card_outVerts_eq_flowValue]
  simp

/-- Every residual capacity of `toSplitFlow hF` is at most `1`. -/
theorem resCap_toSplitFlow_le_one {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {F : Finset (V × V)} (hF : IsUnitVertexFlow G s t F) (x y : SplitVertex V) :
    (toSplitFlow hF).resCap x y ≤ 1 := by
  change ((unitSplitNetwork G s t).cap x y - toSplitFlow hF x y) + toSplitFlow hF y x ≤ 1
  cases x <;> cases y
  · simp
  · rename_i v u
    simp only [unitSplitNetwork_cap_inV_outV, toSplitFlow_inV_outV, toSplitFlow_outV_inV]
    by_cases hvu : v = u
    · subst hvu
      have hnl : (v, v) ∉ F := fun h => (hF.mem_adj h).1 rfl
      simp only [hnl, ↓reduceIte, add_zero]
      split_ifs <;> omega
    · simp only [hvu, false_and, ↓reduceIte, Nat.zero_sub, zero_add]
      split_ifs <;> omega
  · rename_i u v
    simp only [unitSplitNetwork_cap_outV_inV, toSplitFlow_outV_inV, toSplitFlow_inV_outV]
    by_cases huv : u = v
    · subst huv
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Nat.zero_sub, zero_add]
      split_ifs <;> omega
    · have hvu : v ≠ u := Ne.symm huv
      simp only [hvu, false_and, ↓reduceIte, add_zero]
      split_ifs <;> omega
  · simp

/-- The residual digraph of `toSplitFlow hF` coincides with `fullSplitDigraph G s t F`. -/
theorem fullSplitDigraph_adj_iff_resCap_pos {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {F : Finset (V × V)} (hF : IsUnitVertexFlow G s t F) (x y : SplitVertex V) :
    (fullSplitDigraph G s t F).Adj x y ↔ 0 < (toSplitFlow hF).resCap x y := by
  change _ ↔ 0 < ((unitSplitNetwork G s t).cap x y - toSplitFlow hF x y) + toSplitFlow hF y x
  cases x <;> cases y
  · simp
  · rename_i v u
    simp only [fullSplitDigraph_adj_inV_outV, unitSplitNetwork_cap_inV_outV, toSplitFlow_inV_outV,
      toSplitFlow_outV_inV]
    by_cases hvu : v = u
    · subst hvu
      have hnl : (v, v) ∉ F := fun h => (hF.mem_adj h).1 rfl
      simp only [hnl, or_false, true_and, ↓reduceIte, add_zero]
      by_cases h1 : v ≠ s ∧ v ≠ t
      · by_cases h2 : v ∈ innerVerts s t F <;> simp [h1.1, h1.2, h2]
      · have h2 : v ∉ innerVerts s t F := fun hv =>
          h1 ⟨(mem_innerVerts_iff.mp hv).1, (mem_innerVerts_iff.mp hv).2.1⟩
        simp only [h1, h2, ↓reduceIte, Nat.sub_zero, lt_self_iff_false, iff_false]
        intro ⟨hvs, hvt, _⟩
        exact h1 ⟨hvs, hvt⟩
    · simp only [hvu, false_and, false_or, ↓reduceIte, Nat.zero_sub, zero_add]
      split_ifs with h <;> simp [h]
  · rename_i u v
    simp only [fullSplitDigraph_adj_outV_inV, unitSplitNetwork_cap_outV_inV, toSplitFlow_outV_inV,
      toSplitFlow_inV_outV]
    by_cases huv : u = v
    · subst huv
      have hnl : (u, u) ∉ F := fun h => (hF.mem_adj h).1 rfl
      simp only [ne_eq, not_true_eq_false, false_and, false_or, true_and, hnl, ↓reduceIte,
        Nat.zero_sub, zero_add]
      split_ifs with h <;> simp [h]
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, hvu, false_and, or_false, ↓reduceIte, add_zero]
      by_cases h1 : u ≠ v ∧ u ≠ t ∧ v ≠ s ∧ G.Adj u v
      · by_cases h2 : (u, v) ∈ F <;> simp [huv, h1.2.1, h1.2.2.1, h1.2.2.2, h2]
      · have h2 : (u, v) ∉ F := fun hmem =>
          h1 ⟨huv, (hF.ne_tgt_and_ne_src hmem).1, (hF.ne_tgt_and_ne_src hmem).2,
            (hF.mem_adj hmem).2⟩
        simp only [h1, h2, ↓reduceIte, Nat.sub_zero, lt_self_iff_false, iff_false]
        intro ⟨_, hut, hvs, hadj, _⟩
        exact h1 ⟨huv, hut, hvs, hadj⟩
  · simp

/-- Simple `outV s`–`inV t` paths in `fullSplitDigraph G s t F` are precisely the augmenting
paths of `toSplitFlow hF` in `unitSplitNetwork G s t`. -/
theorem isDipath_fullSplitDigraph_iff_isAugmentingPath {G : Digraph V} [DecidableRel G.Adj]
    {s t : V} {F : Finset (V × V)} (hF : IsUnitVertexFlow G s t F) (π : List (SplitVertex V)) :
    (fullSplitDigraph G s t F).IsDipath (.outV s) (.inV t) π ↔
      (toSplitFlow hF).IsAugmentingPath π := by
  simp only [Digraph.IsDipath, Network.Flow.IsAugmentingPath, unitSplitNetwork_s,
    unitSplitNetwork_t, ← forall_mem_pathArcs_iff_isChain,
    fullSplitDigraph_adj_iff_resCap_pos hF]

end FlowBridge

section CollapsedEquivalence

variable {V : Type*} [DecidableEq V]

/-- Expand the tail (after the source `outV s`) of a `collapsedSplitDigraph` path into a
`fullSplitDigraph` path by inserting `inV v` before non-`$P$-inner` intermediate `outV v`
nodes and replacing the final `outV t` by `inV t`. -/
@[expose] def expandCollapsedTail (s t : V) (F : Finset (V × V)) :
    List (SplitVertex V) → List (SplitVertex V)
  | [] => []
  | [x] =>
    match x with
    | .outV v => [.inV v]
    | .inV v => [.inV v]
  | x :: y :: rest =>
    match x with
    | .inV v => .inV v :: expandCollapsedTail s t F (y :: rest)
    | .outV v =>
      if v ∈ innerVerts s t F then
        .outV v :: expandCollapsedTail s t F (y :: rest)
      else
        .inV v :: .outV v :: expandCollapsedTail s t F (y :: rest)

/-- Expand a simple `outV s`–`outV t` path in `collapsedSplitDigraph G s t F` to a simple
`outV s`–`inV t` path in `fullSplitDigraph G s t F`. -/
@[expose] def expandCollapsedPath (s t : V) (F : Finset (V × V)) :
    List (SplitVertex V) → List (SplitVertex V)
  | [] => []
  | x :: rest => x :: expandCollapsedTail s t F rest

/-- Collapse a simple `outV s`–`inV t` path in `fullSplitDigraph G s t F` to a simple
`outV s`–`outV t` path in `collapsedSplitDigraph G s t F` by dropping non-`$P$-inner`
intermediate `inV v` copies and mapping the final `inV t` to `outV t`. -/
@[expose] def collapseFullPath (s t : V) (F : Finset (V × V)) :
    List (SplitVertex V) → List (SplitVertex V)
  | [] => []
  | .inV v :: rest =>
    if v = t then .outV t :: collapseFullPath s t F rest
    else if v ∈ innerVerts s t F then .inV v :: collapseFullPath s t F rest
    else collapseFullPath s t F rest
  | .outV v :: rest => .outV v :: collapseFullPath s t F rest

private theorem not_adj_inV_of_not_inner {G : Digraph V} {s t : V} {F : Finset (V × V)}
    {v : V} (hv : v ∉ innerVerts s t F) (y : SplitVertex V) :
    ¬ (collapsedSplitDigraph G s t F).Adj (.inV v) y ∧
    ¬ (collapsedSplitDigraph G s t F).Adj y (.inV v) := by
  constructor <;> cases y <;>
    simp [collapsedSplitDigraph_adj_inV_outV, collapsedSplitDigraph_adj_outV_inV, hv]

private theorem mem_inner_of_inV_mem_collapsed {G : Digraph V} {s t : V} {F : Finset (V × V)}
    {p : List (SplitVertex V)} (hch : p.IsChain (collapsedSplitDigraph G s t F).Adj)
    (hlen : 2 ≤ p.length) {v : V} (hmem : .inV v ∈ p) : v ∈ innerVerts s t F := by
  by_contra hv
  rcases p with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · have hstep : ∀ l : List (SplitVertex V),
        l.IsChain (collapsedSplitDigraph G s t F).Adj → 2 ≤ l.length →
        .inV v ∈ l → False := by
      intro l
      induction l with
      | nil => intro _ h _; simp at h
      | cons x xs ih =>
        intro hch' hlen' hmem'
        rcases xs with _ | ⟨y, ys⟩
        · simp at hlen'
        · rw [List.isChain_cons_cons] at hch'
          rcases List.mem_cons.mp hmem' with rfl | hmem''
          · exact (not_adj_inV_of_not_inner (G := G) hv y).1 hch'.1
          · rcases List.mem_cons.mp hmem'' with rfl | hmem'''
            · exact (not_adj_inV_of_not_inner (G := G) hv x).2 hch'.1
            · rcases ys with _ | ⟨z, zs⟩
              · simp at hmem'''
              · exact ih hch'.2 (by simp) (List.mem_cons_of_mem y hmem''')
    exact hstep (a :: b :: rest) hch hlen hmem

private theorem expandCollapsedTail_getLast? {s t : V} {F : Finset (V × V)} :
    ∀ {l : List (SplitVertex V)}, l.getLast? = some (.outV t) →
      (expandCollapsedTail s t F l).getLast? = some (.inV t)
  | [], h => by simp at h
  | [x], h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    rfl
  | x :: y :: rest, h => by
    have h' : (y :: rest).getLast? = some (.outV t) := by simpa using h
    have ih := expandCollapsedTail_getLast? (s := s) (F := F) h'
    have hne : expandCollapsedTail s t F (y :: rest) ≠ [] := by
      intro heq
      rw [heq] at ih
      simp at ih
    cases x with
    | inV v =>
      simp only [expandCollapsedTail]
      rw [List.getLast?_cons_of_ne_nil hne]
      exact ih
    | outV v =>
      simp only [expandCollapsedTail]
      split_ifs
      · rw [List.getLast?_cons_of_ne_nil hne]
        exact ih
      · rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _),
          List.getLast?_cons_of_ne_nil hne]
        exact ih

private theorem mem_expandCollapsedTail {s t : V} {F : Finset (V × V)} :
    ∀ {l : List (SplitVertex V)}, l.getLast? = some (.outV t) →
      ∀ {x : SplitVertex V}, x ∈ expandCollapsedTail s t F l →
      x ∈ l ∨ ∃ v, x = .inV v ∧ v ∉ innerVerts s t F ∧ .outV v ∈ l
  | [], h, _, _ => by simp at h
  | [a], h, x, hx => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    simp only [expandCollapsedTail, List.mem_singleton] at hx
    exact Or.inr ⟨t, hx, tgt_not_mem_innerVerts, by simp⟩
  | a :: b :: rest, h, x, hx => by
    have h' : (b :: rest).getLast? = some (.outV t) := by simpa using h
    cases a with
    | inV v =>
      simp only [expandCollapsedTail, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact Or.inl List.mem_cons_self
      · rcases mem_expandCollapsedTail h' hx' with hm | ⟨w, rfl, hw, hm⟩
        · exact Or.inl (List.mem_cons_of_mem _ hm)
        · exact Or.inr ⟨w, rfl, hw, List.mem_cons_of_mem _ hm⟩
    | outV v =>
      simp only [expandCollapsedTail] at hx
      split_ifs at hx with hv
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl List.mem_cons_self
        · rcases mem_expandCollapsedTail h' hx' with hm | ⟨w, rfl, hw, hm⟩
          · exact Or.inl (List.mem_cons_of_mem _ hm)
          · exact Or.inr ⟨w, rfl, hw, List.mem_cons_of_mem _ hm⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr ⟨v, rfl, hv, List.mem_cons_self⟩
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact Or.inl List.mem_cons_self
          · rcases mem_expandCollapsedTail h' hx'' with hm | ⟨w, rfl, hw, hm⟩
            · exact Or.inl (List.mem_cons_of_mem _ hm)
            · exact Or.inr ⟨w, rfl, hw, List.mem_cons_of_mem _ hm⟩

private theorem expandCollapsedTail_nodup {s t : V} {F : Finset (V × V)} :
    ∀ {l : List (SplitVertex V)}, l.Nodup → l.getLast? = some (.outV t) →
      (∀ v, .inV v ∈ l → v ∈ innerVerts s t F) →
      (expandCollapsedTail s t F l).Nodup
  | [], _, h, _ => by simp at h
  | [a], _, h, _ => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    simp [expandCollapsedTail]
  | a :: b :: rest, hnd, hlast, hin => by
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    have hlast' : (b :: rest).getLast? = some (.outV t) := by simpa using hlast
    have hin' : ∀ v, .inV v ∈ b :: rest → v ∈ innerVerts s t F :=
      fun v hv => hin v (List.mem_cons_of_mem _ hv)
    have ih := expandCollapsedTail_nodup hnd' hlast' hin'
    cases a with
    | inV v =>
      simp only [expandCollapsedTail, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih⟩
      rcases mem_expandCollapsedTail hlast' hmem with h1 | ⟨w, hw1, hw2, _⟩
      · exact ha h1
      · cases hw1
        exact hw2 (hin v List.mem_cons_self)
    | outV v =>
      simp only [expandCollapsedTail]
      split_ifs with hv
      · rw [List.nodup_cons]
        refine ⟨fun hmem => ?_, ih⟩
        rcases mem_expandCollapsedTail hlast' hmem with h1 | ⟨w, hw1, _, _⟩
        · exact ha h1
        · cases hw1
      · rw [List.nodup_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, fun hmem => ?_, ih⟩
        · rcases List.mem_cons.mp hmem with hEq | hmem'
          · cases hEq
          · rcases mem_expandCollapsedTail hlast' hmem' with h1 | ⟨w, hw1, _, h2⟩
            · exact hv (hin' v h1)
            · cases hw1
              exact ha h2
        · rcases mem_expandCollapsedTail hlast' hmem with h1 | ⟨w, hw1, _, _⟩
          · exact ha h1
          · cases hw1

private theorem expandCollapsedTail_head_adj {G : Digraph V} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) {a : SplitVertex V} {l : List (SplitVertex V)}
    (hnd : (a :: l).Nodup) (hlast : l.getLast? = some (.outV t))
    (hs_not : .outV s ∉ l)
    (hch : (a :: l).IsChain (collapsedSplitDigraph G s t F).Adj) :
    match expandCollapsedTail s t F l with
    | [] => False
    | h :: _ => (fullSplitDigraph G s t F).Adj a h := by
  rcases l with _ | ⟨b, rest⟩
  · simp at hlast
  · rw [List.isChain_cons_cons] at hch
    have hadj := hch.1
    have ha_ne_t : a ≠ .outV t := by
      intro hEq
      subst hEq
      exact (List.nodup_cons.mp hnd).1 (List.mem_of_getLast? hlast)
    rcases rest with _ | ⟨c, rest'⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp only [expandCollapsedTail]
      cases a with
      | inV v =>
        rw [collapsedSplitDigraph_adj_inV_outV] at hadj
        exact absurd hadj.2 (hF.no_out_tgt v)
      | outV u =>
        rw [collapsedSplitDigraph_adj_outV_outV] at hadj
        rw [fullSplitDigraph_adj_outV_inV]
        rcases hadj with ⟨_, h1, h2, h3, h4, h5⟩ | ⟨_, hvu⟩
        · exact Or.inl ⟨h1, h2, h3, h4, h5⟩
        · exact absurd hvu (hF.no_out_tgt u)
    · have hlast' : (c :: rest').getLast? = some (.outV t) := by simpa using hlast
      cases b with
      | inV v =>
        simp only [expandCollapsedTail]
        cases a with
        | inV _ => exact absurd hadj collapsedSplitDigraph_adj_inV_inV
        | outV u =>
          rw [collapsedSplitDigraph_adj_outV_inV] at hadj
          rw [fullSplitDigraph_adj_outV_inV]
          rcases hadj.2 with h1 | rfl
          · exact Or.inl h1
          · exact Or.inr ⟨rfl, hadj.1⟩
      | outV v =>
        simp only [expandCollapsedTail]
        split_ifs with hv
        · cases a with
          | inV u =>
            rw [collapsedSplitDigraph_adj_inV_outV] at hadj
            dsimp only
            rw [fullSplitDigraph_adj_inV_outV]
            exact Or.inr hadj.2
          | outV u =>
            rw [collapsedSplitDigraph_adj_outV_outV] at hadj
            rcases hadj with ⟨hvn, _⟩ | ⟨hun, hvu⟩
            · exact absurd hv hvn
            · exfalso
              have hus : u ≠ s := (hF.ne_tgt_and_ne_src hvu).2
              have hut : u ≠ t := fun h => ha_ne_t (by rw [h])
              exact hun ((hF.mem_innerVerts_iff_exists_in).mpr ⟨hus, hut, v, hvu⟩)
        · cases a with
          | inV u =>
            rw [collapsedSplitDigraph_adj_inV_outV] at hadj
            exfalso
            have hvs : v ≠ s := fun h => hs_not (by rw [← h]; exact List.mem_cons_self)
            have hvt : v ≠ t := (hF.ne_tgt_and_ne_src hadj.2).1
            exact hv (mem_innerVerts_iff.mpr ⟨hvs, hvt, u, hadj.2⟩)
          | outV u =>
            rw [collapsedSplitDigraph_adj_outV_outV] at hadj
            dsimp only
            rw [fullSplitDigraph_adj_outV_inV]
            rcases hadj with ⟨_, h1, h2, h3, h4, h5⟩ | ⟨hun, hvu⟩
            · exact Or.inl ⟨h1, h2, h3, h4, h5⟩
            · exfalso
              have hus : u ≠ s := (hF.ne_tgt_and_ne_src hvu).2
              have hut : u ≠ t := fun h => ha_ne_t (by rw [h])
              exact hun ((hF.mem_innerVerts_iff_exists_in).mpr ⟨hus, hut, v, hvu⟩)

private theorem expandCollapsedTail_isChain {G : Digraph V} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) :
    ∀ {l : List (SplitVertex V)}, l.Nodup → l.getLast? = some (.outV t) →
      .outV s ∉ l → l.IsChain (collapsedSplitDigraph G s t F).Adj →
      (expandCollapsedTail s t F l).IsChain (fullSplitDigraph G s t F).Adj
  | [], _, h, _, _ => by simp at h
  | [x], _, h, _, _ => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    simp [expandCollapsedTail]
  | a :: b :: rest, hnd, hlast, hs_not, hch => by
    have hlast' : (b :: rest).getLast? = some (.outV t) := by simpa using hlast
    have hnd' : (b :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hs_not' : .outV s ∉ b :: rest := fun h => hs_not (List.mem_cons_of_mem _ h)
    have hch' : (b :: rest).IsChain (collapsedSplitDigraph G s t F).Adj :=
      (List.isChain_cons_cons.mp hch).2
    have ih := expandCollapsedTail_isChain hF hnd' hlast' hs_not' hch'
    have hstep := expandCollapsedTail_head_adj hF hnd hlast' hs_not' hch
    cases a with
    | inV v =>
      simp only [expandCollapsedTail]
      rcases htail : expandCollapsedTail s t F (b :: rest) with _ | ⟨h, hs⟩
      · rw [htail] at hstep; exact hstep.elim
      · rw [htail] at hstep ih
        exact List.isChain_cons_cons.mpr ⟨hstep, ih⟩
    | outV v =>
      simp only [expandCollapsedTail]
      split_ifs with hv
      · rcases htail : expandCollapsedTail s t F (b :: rest) with _ | ⟨h, hs⟩
        · rw [htail] at hstep; exact hstep.elim
        · rw [htail] at hstep ih
          exact List.isChain_cons_cons.mpr ⟨hstep, ih⟩
      · have hvs : v ≠ s := fun h => hs_not (by rw [h]; exact List.mem_cons_self)
        have hvt : v ≠ t := fun h =>
          (List.nodup_cons.mp hnd).1 (h ▸ List.mem_of_getLast? hlast')
        have hin_out : (fullSplitDigraph G s t F).Adj (.inV v) (.outV v) :=
          fullSplitDigraph_adj_inV_outV.mpr (Or.inl ⟨rfl, hvs, hvt, hv⟩)
        rcases htail : expandCollapsedTail s t F (b :: rest) with _ | ⟨h, hs⟩
        · rw [htail] at hstep; exact hstep.elim
        · rw [htail] at hstep ih
          exact List.isChain_cons_cons.mpr ⟨hin_out, List.isChain_cons_cons.mpr ⟨hstep, ih⟩⟩

/-- Expanding a simple `outV s`–`outV t` path in the paper's collapsed split-graph
`collapsedSplitDigraph G s t F` yields a simple `outV s`–`inV t` path in
`fullSplitDigraph G s t F`. -/
theorem expandCollapsedPath_isDipath {G : Digraph V} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) (hst : s ≠ t) {p : List (SplitVertex V)}
    (hp : (collapsedSplitDigraph G s t F).IsDipath (.outV s) (.outV t) p) :
    (fullSplitDigraph G s t F).IsDipath (.outV s) (.inV t) (expandCollapsedPath s t F p) := by
  obtain ⟨hnd, hhead, hlast, hch⟩ := hp
  rcases p with _ | ⟨a, rest⟩
  · simp at hhead
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rcases rest with _ | ⟨b, rest'⟩
    · simp only [List.getLast?_singleton, Option.some.injEq, SplitVertex.outV.injEq] at hlast
      exact absurd hlast hst
    · have hlast' : (b :: rest').getLast? = some (.outV t) := by simpa using hlast
      obtain ⟨hs_not, hnd'⟩ := List.nodup_cons.mp hnd
      have hin : ∀ v, .inV v ∈ b :: rest' → v ∈ innerVerts s t F := fun v hv =>
        mem_inner_of_inV_mem_collapsed hch (by simp) (List.mem_cons_of_mem _ hv)
      refine ⟨?_, rfl, ?_, ?_⟩
      · simp only [expandCollapsedPath, List.nodup_cons]
        refine ⟨fun hmem => ?_, expandCollapsedTail_nodup hnd' hlast' hin⟩
        rcases mem_expandCollapsedTail hlast' hmem with h1 | ⟨w, hw1, _, _⟩
        · exact hs_not h1
        · cases hw1
      · simp only [expandCollapsedPath]
        have hgl := expandCollapsedTail_getLast? (s := s) (t := t) (F := F) hlast'
        have hne : expandCollapsedTail s t F (b :: rest') ≠ [] := by
          intro hEq; rw [hEq] at hgl; simp at hgl
        rw [List.getLast?_cons_of_ne_nil hne]
        exact hgl
      · simp only [expandCollapsedPath]
        have hch' : (b :: rest').IsChain (collapsedSplitDigraph G s t F).Adj :=
          (List.isChain_cons_cons.mp hch).2
        have htail_ch := expandCollapsedTail_isChain hF hnd' hlast' hs_not hch'
        have hstep := expandCollapsedTail_head_adj hF hnd hlast' hs_not hch
        rcases htail : expandCollapsedTail s t F (b :: rest') with _ | ⟨h, hs⟩
        · rw [htail] at hstep; exact hstep.elim
        · rw [htail] at hstep htail_ch
          exact List.isChain_cons_cons.mpr ⟨hstep, htail_ch⟩

private theorem not_mem_inV_src_full {G : Digraph V} {s t : V} {F : Finset (V × V)}
    {π : List (SplitVertex V)} (hhead : π.head? = some (.outV s))
    (hch : π.IsChain (fullSplitDigraph G s t F).Adj) : .inV s ∉ π := by
  intro hmem
  obtain ⟨u, hu⟩ := exists_mem_pathArcs_snd_eq hmem (by rw [hhead]; simp)
  have hadj := (forall_mem_pathArcs_iff_isChain.mpr hch) (u, .inV s) hu
  cases u with
  | inV _ => exact absurd hadj fullSplitDigraph_adj_inV_inV
  | outV w =>
    rw [fullSplitDigraph_adj_outV_inV] at hadj
    simp only [ne_eq, not_true_eq_false, false_and, and_false, false_or] at hadj
    exact src_not_mem_innerVerts (hadj.1 ▸ hadj.2)

private theorem not_mem_outV_tgt_full {G : Digraph V} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) (hst : s ≠ t) {π : List (SplitVertex V)}
    (hhead : π.head? = some (.outV s))
    (hch : π.IsChain (fullSplitDigraph G s t F).Adj) : .outV t ∉ π := by
  intro hmem
  obtain ⟨u, hu⟩ := exists_mem_pathArcs_snd_eq hmem (by rw [hhead]; simp [hst])
  have hadj := (forall_mem_pathArcs_iff_isChain.mpr hch) (u, .outV t) hu
  cases u with
  | outV _ => exact absurd hadj fullSplitDigraph_adj_outV_outV
  | inV w =>
    rw [fullSplitDigraph_adj_inV_outV] at hadj
    simp only [hF.no_out_tgt w, or_false] at hadj
    exact hadj.2.2.1 hadj.1

private theorem mem_collapseFullPath {s t : V} {F : Finset (V × V)} :
    ∀ {l : List (SplitVertex V)} {x : SplitVertex V},
      x ∈ collapseFullPath s t F l → x ∈ l ∨ (x = .outV t ∧ .inV t ∈ l)
  | [], _, hx => by simp [collapseFullPath] at hx
  | .outV v :: rest, x, hx => by
    simp only [collapseFullPath, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact Or.inl List.mem_cons_self
    · rcases mem_collapseFullPath hx' with h1 | ⟨rfl, h2⟩
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ h2⟩
  | .inV v :: rest, x, hx => by
    simp only [collapseFullPath] at hx
    split_ifs at hx with hvt hvin
    · subst hvt
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr ⟨rfl, List.mem_cons_self⟩
      · rcases mem_collapseFullPath hx' with h1 | ⟨rfl, h2⟩
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ h2⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl List.mem_cons_self
      · rcases mem_collapseFullPath hx' with h1 | ⟨rfl, h2⟩
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ h2⟩
    · rcases mem_collapseFullPath hx with h1 | ⟨rfl, h2⟩
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr ⟨rfl, List.mem_cons_of_mem _ h2⟩

private theorem collapseFullPath_nodup {s t : V} {F : Finset (V × V)} :
    ∀ {l : List (SplitVertex V)}, l.Nodup → .outV t ∉ l → (collapseFullPath s t F l).Nodup
  | [], _, _ => by simp [collapseFullPath]
  | .outV v :: rest, hnd, ht => by
    obtain ⟨hv, hnd'⟩ := List.nodup_cons.mp hnd
    have ht' : .outV t ∉ rest := fun h => ht (List.mem_cons_of_mem _ h)
    have hvt : v ≠ t := fun h => ht (by rw [h]; exact List.mem_cons_self)
    simp only [collapseFullPath, List.nodup_cons]
    refine ⟨fun hmem => ?_, collapseFullPath_nodup hnd' ht'⟩
    rcases mem_collapseFullPath hmem with h1 | ⟨hEq, _⟩
    · exact hv h1
    · exact hvt (SplitVertex.outV.inj hEq)
  | .inV v :: rest, hnd, ht => by
    obtain ⟨hv, hnd'⟩ := List.nodup_cons.mp hnd
    have ht' : .outV t ∉ rest := fun h => ht (List.mem_cons_of_mem _ h)
    simp only [collapseFullPath]
    split_ifs with hvt hvin
    · subst hvt
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, collapseFullPath_nodup hnd' ht'⟩
      rcases mem_collapseFullPath hmem with h1 | ⟨_, h2⟩
      · exact ht' h1
      · exact hv h2
    · rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, collapseFullPath_nodup hnd' ht'⟩
      rcases mem_collapseFullPath hmem with h1 | ⟨hEq, _⟩
      · exact hv h1
      · cases hEq
    · exact collapseFullPath_nodup hnd' ht'

private theorem collapseFullPath_getLast? {s t : V} {F : Finset (V × V)} :
    ∀ {l : List (SplitVertex V)}, l.getLast? = some (.inV t) →
      (collapseFullPath s t F l).getLast? = some (.outV t)
  | [], h => by simp at h
  | [x], h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    simp [collapseFullPath]
  | x :: y :: rest, h => by
    have h' : (y :: rest).getLast? = some (.inV t) := by simpa using h
    have ih := collapseFullPath_getLast? (s := s) (F := F) h'
    have hne : collapseFullPath s t F (y :: rest) ≠ [] := by
      intro hEq; rw [hEq] at ih; simp at ih
    cases x with
    | outV v =>
      simp only [collapseFullPath]
      rw [List.getLast?_cons_of_ne_nil hne]
      exact ih
    | inV v =>
      simp only [collapseFullPath]
      split_ifs
      · rw [List.getLast?_cons_of_ne_nil hne]
        exact ih
      · rw [List.getLast?_cons_of_ne_nil hne]
        exact ih
      · exact ih

private theorem collapseFullPath_isChain {G : Digraph V} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) :
    ∀ {l : List (SplitVertex V)}, l.getLast? = some (.inV t) →
      .inV s ∉ l → l.IsChain (fullSplitDigraph G s t F).Adj →
      (collapseFullPath s t F l).IsChain (collapsedSplitDigraph G s t F).Adj
  | [], h, _, _ => by simp at h
  | [x], h, _, _ => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    simp [collapseFullPath]
  | a :: b :: rest, hlast, hs, hch => by
    have hlast' : (b :: rest).getLast? = some (.inV t) := by simpa using hlast
    have hs' : .inV s ∉ b :: rest := fun h => hs (List.mem_cons_of_mem _ h)
    rw [List.isChain_cons_cons] at hch
    obtain ⟨hab, hch'⟩ := hch
    have ih := collapseFullPath_isChain hF hlast' hs' hch'
    cases a with
    | inV v =>
      cases b with
      | inV _ => exact absurd hab fullSplitDigraph_adj_inV_inV
      | outV u =>
        simp only [collapseFullPath]
        split_ifs with hvt hvin
        · subst hvt
          rw [fullSplitDigraph_adj_inV_outV] at hab
          rcases hab with ⟨rfl, _, hne, _⟩ | hmem
          · exact absurd rfl hne
          · refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
            exact collapsedSplitDigraph_adj_outV_outV.mpr (Or.inr ⟨tgt_not_mem_innerVerts, hmem⟩)
        · rw [fullSplitDigraph_adj_inV_outV] at hab
          rcases hab with ⟨rfl, _, _, hvn⟩ | hmem
          · exact absurd hvin hvn
          · refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
            exact collapsedSplitDigraph_adj_inV_outV.mpr ⟨hvin, hmem⟩
        · exact ih
    | outV u =>
      cases b with
      | outV _ => exact absurd hab fullSplitDigraph_adj_outV_outV
      | inV v =>
        simp only [collapseFullPath]
        by_cases hvt : v = t
        · subst hvt
          simp only [↓reduceIte]
          simp only [collapseFullPath, ↓reduceIte] at ih
          refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
          rw [fullSplitDigraph_adj_outV_inV] at hab
          rcases hab with h1 | ⟨rfl, huin⟩
          · exact collapsedSplitDigraph_adj_outV_outV.mpr (Or.inl ⟨tgt_not_mem_innerVerts, h1⟩)
          · exact absurd huin tgt_not_mem_innerVerts
        · by_cases hvin : v ∈ innerVerts s t F
          · simp only [hvt, ↓reduceIte, hvin]
            simp only [collapseFullPath, hvt, hvin, ↓reduceIte] at ih
            refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
            rw [fullSplitDigraph_adj_outV_inV] at hab
            rw [collapsedSplitDigraph_adj_outV_inV]
            exact ⟨hvin, hab.imp id fun h => h.1⟩
          · simp only [hvt, ↓reduceIte, hvin]
            rcases rest with _ | ⟨c, rest'⟩
            · simp only [List.getLast?_singleton, Option.some.injEq, SplitVertex.inV.injEq]
                at hlast'
              exact absurd hlast' hvt
            · rw [List.isChain_cons_cons] at hch'
              obtain ⟨hbc, hch''⟩ := hch'
              have hvs : v ≠ s := fun h =>
                hs (List.mem_cons_of_mem _ (by rw [h]; exact List.mem_cons_self))
              cases c with
              | inV _ => exact absurd hbc fullSplitDigraph_adj_inV_inV
              | outV w =>
                rw [fullSplitDigraph_adj_inV_outV] at hbc
                rcases hbc with ⟨rfl, _, _, _⟩ | hmem
                · simp only [collapseFullPath, hvt, hvin, ↓reduceIte] at ih ⊢
                  refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
                  rw [fullSplitDigraph_adj_outV_inV] at hab
                  rcases hab with h1 | ⟨rfl, h1⟩
                  · exact collapsedSplitDigraph_adj_outV_outV.mpr (Or.inl ⟨hvin, h1⟩)
                  · exact absurd h1 hvin
                · exfalso
                  exact hvin ((hF.mem_innerVerts_iff_exists_in).mpr ⟨hvs, hvt, w, hmem⟩)

/-- Collapsing a simple `outV s`–`inV t` path in `fullSplitDigraph G s t F` yields a simple
`outV s`–`outV t` path in the paper's collapsed split-graph `collapsedSplitDigraph G s t F`. -/
theorem collapseFullPath_isDipath {G : Digraph V} {s t : V} {F : Finset (V × V)}
    (hF : IsUnitVertexFlow G s t F) (hst : s ≠ t) {π : List (SplitVertex V)}
    (hπ : (fullSplitDigraph G s t F).IsDipath (.outV s) (.inV t) π) :
    (collapsedSplitDigraph G s t F).IsDipath (.outV s) (.outV t) (collapseFullPath s t F π) := by
  obtain ⟨hnd, hhead, hlast, hch⟩ := hπ
  have hs := not_mem_inV_src_full hhead hch
  have ht := not_mem_outV_tgt_full hF hst hhead hch
  refine ⟨collapseFullPath_nodup hnd ht, ?_, collapseFullPath_getLast? hlast,
    collapseFullPath_isChain hF hlast hs hch⟩
  rcases π with _ | ⟨a, rest⟩
  · simp at hhead
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rfl

/-- Existence of a simple augmenting path in the paper's collapsed split-graph
`collapsedSplitDigraph G s t F` (Section 4, `main.tex:286-291`) is equivalent to existence of
a simple augmenting path in `fullSplitDigraph G s t F`. -/
theorem exists_collapsedSplitDigraph_dipath_iff_fullSplitDigraph {G : Digraph V} {s t : V}
    {F : Finset (V × V)} (hF : IsUnitVertexFlow G s t F) (hst : s ≠ t) :
    (∃ p, (collapsedSplitDigraph G s t F).IsDipath (.outV s) (.outV t) p) ↔
      (∃ π, (fullSplitDigraph G s t F).IsDipath (.outV s) (.inV t) π) :=
  ⟨fun ⟨p, hp⟩ => ⟨expandCollapsedPath s t F p, expandCollapsedPath_isDipath hF hst hp⟩,
   fun ⟨π, hπ⟩ => ⟨collapseFullPath s t F π, collapseFullPath_isDipath hF hst hπ⟩⟩

end CollapsedEquivalence

end Papers.arxiv_2502_16506
