module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2510_18584.VertexRanking

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Iterative DFS Forest Construction

This module implements an iterative polynomial-time depth-first search (`runDFS`, `dfsAncestors`,
`dfsDepth`) on `Cslib.Complexity.Graph`, proving that every edge connects a vertex to an ancestor
(`runDFS_no_cross_edges`), that post-order visits children before parents, and that DFS depth
`≥ 2^k` implies `k < treedepth G.induced`.

## Main definitions

* `Papers.arxiv_2510_18584.DFSState`, `Papers.arxiv_2510_18584.runDFS`,
  `Papers.arxiv_2510_18584.dfsAncestors`, `Papers.arxiv_2510_18584.dfsDepth`

## Main results

* `Papers.arxiv_2510_18584.runDFS_no_cross_edges`
* `Papers.arxiv_2510_18584.lt_treedepth_of_two_pow_le_dfsDepth`
* `Papers.arxiv_2510_18584.computableInPolyTime_runDFS`
* `Papers.arxiv_2510_18584.computableInPolyTime_dfsAncestors`
* `Papers.arxiv_2510_18584.computableInPolyTime_dfsDepth`

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-time iterative DFS forest -/

/-- State of the iterative depth-first search on `0 .. n - 1`. -/
@[ext]
structure DFSState where
  /-- Visited flags indexed by `0 .. n - 1`. -/
  visited : List Bool
  /-- Active root-to-current-vertex stack (top at head). -/
  stack : List ℕ
  /-- Parent pointers (`n` denotes a root). -/
  parent : List ℕ
  /-- Vertices in post-order (children appear before their parent). -/
  postOrder : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `DFSState` with unary vertex indices. -/
enc_structure encDFSState : DFSState where
  visited : encBits,
  stack : (encList encUnary),
  parent : (encList encUnary),
  postOrder : (encList encUnary)

attribute [local fun_prop] encDFSState_visited_polyTime encDFSState_stack_polyTime
  encDFSState_parent_polyTime encDFSState_postOrder_polyTime encDFSState_mk_polyTime

/-- Total-length update of index `u` in a list of length `n`. -/
def listUpdate {α : Type*} (n : ℕ) (l : List α) (u : ℕ) (val defv : α) : List α :=
  (List.range n).map fun i => if i == u then val else l.getD i defv

theorem length_listUpdate {α : Type*} (n : ℕ) (l : List α) (u : ℕ) (val defv : α) :
    (listUpdate n l u val defv).length = n := by
  simp [listUpdate]

theorem getD_listUpdate {α : Type*} (n : ℕ) (l : List α) (u : ℕ) (val defv : α)
    {i : ℕ} (hi : i < n) :
    (listUpdate n l u val defv).getD i defv = if i = u then val else l.getD i defv := by
  simp [listUpdate, List.getD_eq_getElem?_getD, hi]

/-- One step of iterative DFS on graph `G` (indexed by `G.distinctVertices`). -/
def dfsStep (G : Graph) (st : DFSState) : DFSState :=
  let V := G.distinctVertices
  let n := V.length
  match st.stack with
  | [] =>
    match (List.range n).find? fun u => !(st.visited.getD u false) with
    | none => st
    | some u =>
      ⟨listUpdate n st.visited u true false, [u], listUpdate n st.parent u n n, st.postOrder⟩
  | v :: rest =>
    match (List.range n).find? fun w =>
        !(st.visited.getD w false) && G.adjBool (V.getD v 0) (V.getD w 0) with
    | none => ⟨st.visited, rest, st.parent, st.postOrder ++ [v]⟩
    | some w =>
      ⟨listUpdate n st.visited w true false, w :: v :: rest,
        listUpdate n st.parent w v n, st.postOrder⟩

/-- Initial DFS state before exploring `n` vertices. -/
def dfsInit (n : ℕ) : DFSState :=
  ⟨List.replicate n false, [], List.replicate n n, []⟩

/-- Run `2 * n` iterations of `dfsStep` to produce a complete DFS forest and post-order. -/
def runDFS (G : Graph) : DFSState :=
  let n := G.distinctVertices.length
  (List.range (2 * n)).foldl (fun st _ => dfsStep G st) (dfsInit n)

/-- Root-to-`v` ancestor list in the DFS forest described by `parent` (with `n` marking roots). -/
def dfsAncestors (parent : List ℕ) (n v : ℕ) : List ℕ :=
  ((List.range n).foldl
    (fun (st : ℕ × List ℕ) _ =>
      if decide (st.1 < n) then
        let p := parent.getD st.1 n
        if decide (p < n) then (p, p :: st.2) else (n, st.2)
      else (n, st.2))
    (v, [v])).2

/-- Maximum depth (number of vertices on a root-to-vertex path) of the DFS forest of `G`. -/
def dfsDepth (G : Graph) : ℕ :=
  let n := G.distinctVertices.length
  let par := (runDFS G).parent
  (List.range n).foldl (fun acc v => max acc (dfsAncestors par n v).length) 0

/-! ### Correctness invariants of iterative DFS -/

/-- Ancestry relation along a parent array `par` on `0 .. n - 1`: `IsAnc par n a b` means `a` is an
ancestor of `b` (possibly `a = b`). -/
def IsAnc (par : List ℕ) (n : ℕ) : ℕ → ℕ → Prop :=
  Relation.ReflTransGen fun a b => a < n ∧ b < n ∧ par.getD b n = a

theorem isAnc_iff {par : List ℕ} {n a b : ℕ} :
    IsAnc par n a b ↔ Relation.ReflTransGen (fun x y => x < n ∧ y < n ∧ par.getD y n = x) a b := by
  rfl

private theorem isAnc_refl (par : List ℕ) (n a : ℕ) : IsAnc par n a a :=
  Relation.ReflTransGen.refl

private theorem isAnc_step {par : List ℕ} {n a b : ℕ} (ha : a < n) (hb : b < n)
    (hp : par.getD b n = a) :
    IsAnc par n a b :=
  Relation.ReflTransGen.single ⟨ha, hb, hp⟩

private theorem isAnc_trans {par : List ℕ} {n a b c : ℕ}
    (h1 : IsAnc par n a b) (h2 : IsAnc par n b c) : IsAnc par n a c :=
  Relation.ReflTransGen.trans h1 h2

private structure DFSInv (G : Graph) (st : DFSState) : Prop where
  vis_len : st.visited.length = G.distinctVertices.length
  par_len : st.parent.length = G.distinctVertices.length
  par_le : ∀ i < G.distinctVertices.length, st.parent.getD i G.distinctVertices.length ≤
    G.distinctVertices.length
  stk_lt : ∀ x ∈ st.stack, x < G.distinctVertices.length
  post_lt : ∀ x ∈ st.postOrder, x < G.distinctVertices.length
  stk_nodup : st.stack.Nodup
  post_nodup : st.postOrder.Nodup
  vis_iff : ∀ x < G.distinctVertices.length,
    st.visited.getD x false = true ↔ x ∈ st.stack ∨ x ∈ st.postOrder
  disj : ∀ x ∈ st.stack, x ∉ st.postOrder
  stk_chain : ∀ (j : ℕ) (hj : j + 1 < st.stack.length),
    st.parent.getD (st.stack[j]'(Nat.lt_of_succ_lt hj)) G.distinctVertices.length =
      st.stack[j + 1]'hj
  stk_last_root : ∀ (h : st.stack ≠ []),
    st.parent.getD (st.stack.getLast h) G.distinctVertices.length = G.distinctVertices.length
  par_adj : ∀ u < G.distinctVertices.length,
    st.parent.getD u G.distinctVertices.length < G.distinctVertices.length →
    G.toSimpleGraph.Adj (G.distinctVertices.getD u 0)
      (G.distinctVertices.getD (st.parent.getD u G.distinctVertices.length) 0)
  par_vis : ∀ u < G.distinctVertices.length,
    st.parent.getD u G.distinctVertices.length < G.distinctVertices.length →
    st.visited.getD u false = true ∧
      st.visited.getD (st.parent.getD u G.distinctVertices.length) false = true
  post_adj_vis : ∀ u ∈ st.postOrder, ∀ w < G.distinctVertices.length,
    G.toSimpleGraph.Adj (G.distinctVertices.getD u 0) (G.distinctVertices.getD w 0) →
    st.visited.getD w false = true
  par_post_order : ∀ u < G.distinctVertices.length,
    ∀ v < G.distinctVertices.length,
    st.parent.getD u G.distinctVertices.length = v →
    v ∈ st.postOrder → u ∈ st.postOrder ∧ st.postOrder.idxOf u < st.postOrder.idxOf v
  post_no_cross : ∀ u ∈ st.postOrder, ∀ w < G.distinctVertices.length,
    G.toSimpleGraph.Adj (G.distinctVertices.getD u 0) (G.distinctVertices.getD w 0) →
    (w ∈ st.stack → IsAnc st.parent G.distinctVertices.length w u) ∧
    (w ∈ st.postOrder →
      IsAnc st.parent G.distinctVertices.length w u ∨
      IsAnc st.parent G.distinctVertices.length u w)

private theorem isAnc_of_mem_stack {G : Graph} {st : DFSState} (hinv : DFSInv G st)
    {v : ℕ} {rest : List ℕ} (hstk : st.stack = v :: rest) {w : ℕ} (hw : w ∈ rest) :
    IsAnc st.parent G.distinctVertices.length w v := by
  set n := G.distinctVertices.length
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hw
  have haux : ∀ m : ℕ, (hm : m ≤ k) →
      IsAnc st.parent n (rest[m]'(Nat.lt_of_le_of_lt hm hk)) v := by
    intro m hm
    induction m with
    | zero =>
      have h0 : 0 + 1 < st.stack.length := by rw [hstk]; simp; omega
      have hch := hinv.stk_chain 0 h0
      simp only [hstk, List.getElem_cons_zero, List.getElem_cons_succ] at hch
      have hv_lt : v < n := hinv.stk_lt v (by rw [hstk]; exact List.mem_cons_self ..)
      have hr0_lt : rest[0]'(by omega) < n :=
        hinv.stk_lt _ (by rw [hstk]; exact List.mem_cons_of_mem _ (List.getElem_mem _))
      exact isAnc_step hr0_lt hv_lt hch
    | succ j ih =>
      have hj_lt : j < rest.length := by omega
      have h1 : j + 1 < rest.length := by omega
      have hstep_idx : (j + 1) + 1 < st.stack.length := by rw [hstk]; simp; omega
      have hch := hinv.stk_chain (j + 1) hstep_idx
      simp only [hstk, List.getElem_cons_succ] at hch
      have hlt_j : rest[j]'hj_lt < n :=
        hinv.stk_lt _ (by rw [hstk]; exact List.mem_cons_of_mem _ (List.getElem_mem hj_lt))
      have hlt_j1 : rest[j + 1]'h1 < n :=
        hinv.stk_lt _ (by rw [hstk]; exact List.mem_cons_of_mem _ (List.getElem_mem h1))
      exact isAnc_trans (isAnc_step hlt_j1 hlt_j hch) (ih (by omega))
  simpa [hget] using haux k le_rfl

private theorem isAnc_preserve_update {G : Graph} {st : DFSState} (hinv : DFSInv G st)
    {w p a b : ℕ} (hw_unvis : st.visited.getD w false = false)
    (hb_vis : st.visited.getD b false = true)
    (h : IsAnc st.parent G.distinctVertices.length a b) :
    IsAnc (listUpdate G.distinctVertices.length st.parent w p G.distinctVertices.length)
      G.distinctVertices.length a b := by
  set n := G.distinctVertices.length
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z hay hyz ih =>
    have hz_ne : z ≠ w := by
      intro heq; rw [heq, hw_unvis] at hb_vis; cases hb_vis
    have hpar_eq : (listUpdate n st.parent w p n).getD z n = y := by
      rw [getD_listUpdate n st.parent w p n hyz.2.1,
        ite_eq_right_iff.mpr (fun h => False.elim (hz_ne h)), hyz.2.2]
    have hstep := Relation.ReflTransGen.single (r := fun x y' =>
      x < n ∧ y' < n ∧ (listUpdate n st.parent w p n).getD y' n = x) ⟨hyz.1, hyz.2.1, hpar_eq⟩
    have hpar_lt : st.parent.getD z n < n := by rw [hyz.2.2]; exact hyz.1
    have hy_vis : st.visited.getD y false = true := by
      have h' := (hinv.par_vis z hyz.2.1 hpar_lt).2
      rwa [hyz.2.2] at h'
    exact (ih hy_vis).trans hstep

private theorem dfsInit_inv (G : Graph) : DFSInv G (dfsInit G.distinctVertices.length) := by
  refine ⟨by simp [dfsInit], by simp [dfsInit], ?_, ?_, ?_, List.nodup_nil, List.nodup_nil,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; simp [dfsInit, List.getD_eq_getElem?_getD, hi]
  · intro x hx; cases hx
  · intro x hx; cases hx
  · intro x hx; simp [dfsInit, List.getD_eq_getElem?_getD, hx]
  · intro x hx; cases hx
  · intro j hj; simp [dfsInit] at hj
  · intro h; exact False.elim (h rfl)
  · intro u hu hlt; simp [dfsInit, List.getD_eq_getElem?_getD, hu] at hlt
  · intro u hu hlt; simp [dfsInit, List.getD_eq_getElem?_getD, hu] at hlt
  · intro u hu; cases hu
  · intro _ _ _ _ _ hv; cases hv
  · intro u hu; cases hu

private theorem dfsStep_inv {G : Graph} {st : DFSState} (hinv : DFSInv G st) :
    DFSInv G (dfsStep G st) := by
  unfold dfsStep
  dsimp only
  set n := G.distinctVertices.length
  cases hstk : st.stack with
  | nil =>
    dsimp only
    cases hfind : (List.range n).find? (fun u => !(st.visited.getD u false)) with
    | none => dsimp only; exact hinv
    | some u =>
      dsimp only
      have hu_mem : u ∈ List.range n := List.mem_of_find?_eq_some hfind
      have hu_lt : u < n := List.mem_range.mp hu_mem
      have hu_pred := List.find?_some hfind
      have hu_unvis : st.visited.getD u false = false := by
        simpa [Bool.not_eq_true'] using hu_pred
      have hu_not_post : u ∉ st.postOrder := fun h => by
        have h1 := (hinv.vis_iff u hu_lt).mpr (Or.inr h)
        rw [hu_unvis] at h1; cases h1
      have hvis_u : ∀ x < n, (listUpdate n st.visited u true false).getD x false = true ↔
          x = u ∨ st.visited.getD x false = true := by
        intro x hx
        rw [getD_listUpdate n st.visited u true false hx]
        split_ifs with hxu
        · simp [hxu]
        · simp [hxu]
      refine ⟨length_listUpdate .., length_listUpdate .., ?_, ?_, hinv.post_lt,
        List.nodup_singleton u, hinv.post_nodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [getD_listUpdate n st.parent u n n hi]
        split_ifs
        · exact le_rfl
        · exact hinv.par_le i hi
      · intro x hx; rw [List.mem_singleton] at hx; exact hx ▸ hu_lt
      · intro x hx
        rw [hvis_u x hx, hinv.vis_iff x hx, hstk]
        simp
      · intro x hx; rw [List.mem_singleton] at hx; exact hx ▸ hu_not_post
      · intro j hj; simp at hj
      · intro _
        simp only [List.getLast_singleton]
        rw [getD_listUpdate n st.parent u n n hu_lt]
        simp only [↓reduceIte]
        rfl
      · intro x hx hlt
        rw [getD_listUpdate n st.parent u n n hx] at hlt ⊢
        split_ifs at hlt ⊢
        · omega
        · exact hinv.par_adj x hx hlt
      · intro x hx hlt
        rw [getD_listUpdate n st.parent u n n hx] at hlt ⊢
        split_ifs at hlt ⊢
        · omega
        · have h1 := hinv.par_vis x hx hlt
          exact ⟨(hvis_u x hx).mpr (Or.inr h1.1), (hvis_u _ hlt).mpr (Or.inr h1.2)⟩
      · intro x hx w hw hadj
        exact (hvis_u w hw).mpr (Or.inr (hinv.post_adj_vis x hx w hw hadj))
      · intro x hx v hv hp hvpost
        rw [getD_listUpdate n st.parent u n n hx] at hp
        split_ifs at hp
        · omega
        · exact hinv.par_post_order x hx v hv hp hvpost
      · intro x hx w hw hadj
        have hw_vis : st.visited.getD w false = true := hinv.post_adj_vis x hx w hw hadj
        have hw_ne_u : w ≠ u := fun h => by rw [h, hu_unvis] at hw_vis; cases hw_vis
        have hx_vis : st.visited.getD x false = true :=
          (hinv.vis_iff x (hinv.post_lt x hx)).mpr (Or.inr hx)
        constructor
        · intro hwu; rw [List.mem_singleton] at hwu; exact False.elim (hw_ne_u hwu)
        · intro hwpost
          rcases (hinv.post_no_cross x hx w hw hadj).2 hwpost with h | h
          · exact Or.inl (isAnc_preserve_update hinv hu_unvis hx_vis h)
          · exact Or.inr (isAnc_preserve_update hinv hu_unvis hw_vis h)
  | cons v rest =>
    dsimp only
    have hv_stk : v ∈ st.stack := by rw [hstk]; exact List.mem_cons_self ..
    have hv_lt : v < n := hinv.stk_lt v hv_stk
    have hv_vis : st.visited.getD v false = true := (hinv.vis_iff v hv_lt).mpr (Or.inl hv_stk)
    have hv_not_post : v ∉ st.postOrder := hinv.disj v hv_stk
    have hv_not_rest : v ∉ rest := by
      have hnd := hinv.stk_nodup; rw [hstk, List.nodup_cons] at hnd; exact hnd.1
    cases hfind : (List.range n).find? (fun w => !(st.visited.getD w false) &&
        G.adjBool (G.distinctVertices.getD v 0) (G.distinctVertices.getD w 0)) with
    | none =>
      dsimp only
      have hv_adj_vis : ∀ w < n,
          G.toSimpleGraph.Adj (G.distinctVertices.getD v 0) (G.distinctVertices.getD w 0) →
          st.visited.getD w false = true := by
        intro w hw hadj
        have hfalse := List.find?_eq_none.mp hfind w (List.mem_range.mpr hw)
        have hadjB : G.adjBool (G.distinctVertices.getD v 0) (G.distinctVertices.getD w 0) = true :=
          (Graph.adjBool_eq_true_iff G _ _).mpr hadj
        cases hv : st.visited.getD w false
        · rw [hv, hadjB] at hfalse; exact False.elim (hfalse (by simp))
        · rfl
      refine ⟨hinv.vis_len, hinv.par_len, hinv.par_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        hinv.par_adj, hinv.par_vis, ?_, ?_, ?_⟩
      · intro x hx; exact hinv.stk_lt x (by rw [hstk]; exact List.mem_cons_of_mem _ hx)
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hinv.post_lt x h
        · rw [List.mem_singleton] at h; exact h ▸ hv_lt
      · have hnd := hinv.stk_nodup; rw [hstk, List.nodup_cons] at hnd; exact hnd.2
      · rw [List.nodup_append]
        refine ⟨hinv.post_nodup, List.nodup_singleton v, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        exact fun h => hv_not_post (h ▸ ha)
      · intro x hx
        rw [hinv.vis_iff x hx, hstk]
        simp only [List.mem_cons, List.mem_append]
        tauto
      · intro x hx hmem
        rcases List.mem_append.mp hmem with h | h
        · exact hinv.disj x (by rw [hstk]; exact List.mem_cons_of_mem _ hx) h
        · rw [List.mem_singleton] at h; exact hv_not_rest (h ▸ hx)
      · intro j hj
        have h1 : (j + 1) + 1 < st.stack.length := by rw [hstk]; simp; omega
        have hch := hinv.stk_chain (j + 1) h1
        simpa [hstk] using hch
      · intro hrest_ne
        dsimp only at hrest_ne
        have hstk_ne : st.stack ≠ [] := by rw [hstk]; exact List.cons_ne_nil _ _
        have hlast := hinv.stk_last_root hstk_ne
        have heq : st.stack.getLast hstk_ne = rest.getLast hrest_ne := by
          simp only [hstk]; exact List.getLast_cons hrest_ne
        rwa [← heq]
      · intro u hu w hw hadj
        rcases List.mem_append.mp hu with h | h
        · exact hinv.post_adj_vis u h w hw hadj
        · rw [List.mem_singleton] at h; subst h; exact hv_adj_vis w hw hadj
      · intro u hu z hz hp hzpost
        dsimp only at hp hzpost
        rcases List.mem_append.mp hzpost with h | h
        · obtain ⟨hu_post, hidx⟩ := hinv.par_post_order u hu z hz hp h
          refine ⟨List.mem_append_left _ hu_post, ?_⟩
          rw [List.idxOf_append_of_mem hu_post, List.idxOf_append_of_mem h]
          exact hidx
        · rw [List.mem_singleton] at h
          rw [h] at hp ⊢
          have hu_vis : st.visited.getD u false = true :=
            (hinv.par_vis u hu (by omega)).1
          have hu_not_v : u ≠ v := by
            intro heq; subst heq
            have hadj := hinv.par_adj u hu (by omega)
            rw [hp] at hadj; exact hadj.ne rfl
          have hu_not_rest : u ∉ rest := by
            intro hurest
            obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hurest
            by_cases hlast : k + 1 < rest.length
            · have hch := hinv.stk_chain (k + 1) (by rw [hstk]; simp; omega)
              simp only [hstk, List.getElem_cons_succ, hget] at hch
              have hvmem : v ∈ rest := by rw [← hp, hch]; exact List.getElem_mem hlast
              exact hv_not_rest hvmem
            · have hrest_ne : rest ≠ [] := List.ne_nil_of_mem hurest
              have hstk_ne : st.stack ≠ [] := by rw [hstk]; exact List.cons_ne_nil _ _
              have hgl : st.stack.getLast hstk_ne = u := by
                rw [show st.stack.getLast hstk_ne = rest.getLast hrest_ne by
                    simp only [hstk]; exact List.getLast_cons hrest_ne,
                  List.getLast_eq_getElem]
                have hk_eq : rest.length - 1 = k := by omega
                simpa [hk_eq] using hget
              have hroot := hinv.stk_last_root hstk_ne
              rw [hgl, hp] at hroot
              omega
          have hu_post : u ∈ st.postOrder := by
            rcases (hinv.vis_iff u hu).mp hu_vis with h1 | h1
            · rw [hstk, List.mem_cons] at h1
              rcases h1 with rfl | hrest
              · exact False.elim (hu_not_v rfl)
              · exact False.elim (hu_not_rest hrest)
            · exact h1
          refine ⟨List.mem_append_left _ hu_post, ?_⟩
          rw [List.idxOf_append_of_mem hu_post, List.idxOf_append_of_notMem hv_not_post]
          have hlt := List.idxOf_lt_length_iff.mpr hu_post
          simp only [List.idxOf_cons_self, Nat.add_zero]
          exact hlt
      · intro u hu w hw hadj
        dsimp only at hu
        rcases List.mem_append.mp hu with hu_old | hu_v
        · constructor
          · intro hw_rest
            exact (hinv.post_no_cross u hu_old w hw hadj).1
              (by rw [hstk]; exact List.mem_cons_of_mem _ hw_rest)
          · intro hw_new
            rcases List.mem_append.mp hw_new with hw_old | hw_v
            · exact (hinv.post_no_cross u hu_old w hw hadj).2 hw_old
            · rw [List.mem_singleton] at hw_v; subst hw_v
              exact Or.inl ((hinv.post_no_cross u hu_old w hw hadj).1 hv_stk)
        · rw [List.mem_singleton] at hu_v
          subst u
          constructor
          · intro hw_rest
            exact isAnc_of_mem_stack hinv hstk hw_rest
          · intro hw_new
            rcases List.mem_append.mp hw_new with hw_old | hw_v
            · exact Or.inr ((hinv.post_no_cross w hw_old v hv_lt hadj.symm).1 hv_stk)
            · rw [List.mem_singleton] at hw_v; subst hw_v
              exact False.elim (hadj.ne rfl)
    | some w =>
      dsimp only
      have hw_mem : w ∈ List.range n := List.mem_of_find?_eq_some hfind
      have hw_lt : w < n := List.mem_range.mp hw_mem
      have hw_pred := List.find?_some hfind
      simp only [Bool.and_eq_true, Bool.not_eq_true', Graph.adjBool_eq_true_iff] at hw_pred
      rcases hw_pred with ⟨hw_unvis, hadj_vw⟩
      have hw_not_stk : w ∉ st.stack := fun h => by
        have h1 := (hinv.vis_iff w hw_lt).mpr (Or.inl h)
        rw [hw_unvis] at h1; cases h1
      have hw_not_post : w ∉ st.postOrder := fun h => by
        have h1 := (hinv.vis_iff w hw_lt).mpr (Or.inr h)
        rw [hw_unvis] at h1; cases h1
      have hvis_w : ∀ x < n, (listUpdate n st.visited w true false).getD x false = true ↔
          x = w ∨ st.visited.getD x false = true := by
        intro x hx
        rw [getD_listUpdate n st.visited w true false hx]
        split_ifs with hxw <;> simp [hxw]
      refine ⟨length_listUpdate .., length_listUpdate .., ?_, ?_, hinv.post_lt,
        ?_, hinv.post_nodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [getD_listUpdate n st.parent w v n hi]
        split_ifs
        · exact Nat.le_of_lt hv_lt
        · exact hinv.par_le i hi
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h1
        · exact hw_lt
        · exact hinv.stk_lt x (by rw [hstk]; exact h1)
      · rw [List.nodup_cons]
        exact ⟨by rwa [← hstk], by rw [← hstk]; exact hinv.stk_nodup⟩
      · intro x hx
        rw [hvis_w x hx, hinv.vis_iff x hx, hstk]
        simp only [List.mem_cons]
        tauto
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h1
        · exact hw_not_post
        · exact hinv.disj x (by rw [hstk]; exact h1)
      · intro j hj
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          rw [getD_listUpdate n st.parent w v n hw_lt]
          simp
        | succ j' =>
          have hj' : j' + 1 < st.stack.length := by rw [hstk]; simpa using hj
          have hmem : st.stack[j']'(Nat.lt_of_succ_lt hj') ∈ st.stack := List.getElem_mem _
          have hlt : st.stack[j']'(Nat.lt_of_succ_lt hj') < n := hinv.stk_lt _ hmem
          have hne : st.stack[j']'(Nat.lt_of_succ_lt hj') ≠ w := fun h => hw_not_stk (h ▸ hmem)
          have hch := hinv.stk_chain j' hj'
          simp only [List.getElem_cons_succ]
          have hget1 : (v :: rest)[j']'(by simpa [hstk] using Nat.lt_of_succ_lt hj') =
              st.stack[j']'(Nat.lt_of_succ_lt hj') := by simp [hstk]
          have hget2 : rest[j']'(by simpa [hstk] using hj') =
              st.stack[j' + 1]'hj' := by simp [hstk]
          rw [hget1, hget2, getD_listUpdate n st.parent w v n hlt,
            ite_eq_right_iff.mpr fun h => False.elim (hne h), hch]
      · intro _
        have hstk_ne : st.stack ≠ [] := by rw [hstk]; exact List.cons_ne_nil _ _
        have hgl : (w :: v :: rest).getLast (List.cons_ne_nil _ _) = st.stack.getLast hstk_ne := by
          simp [hstk]
        rw [hgl]
        have hmem : st.stack.getLast hstk_ne ∈ st.stack := List.getLast_mem hstk_ne
        have hlt : st.stack.getLast hstk_ne < n := hinv.stk_lt _ hmem
        have hne : st.stack.getLast hstk_ne ≠ w := fun h => hw_not_stk (h ▸ hmem)
        rw [getD_listUpdate n st.parent w v n hlt,
          ite_eq_right_iff.mpr fun h => False.elim (hne h), hinv.stk_last_root hstk_ne]
      · intro x hx hlt
        rw [getD_listUpdate n st.parent w v n hx] at hlt ⊢
        split_ifs at hlt ⊢ with hxw
        · subst hxw; exact hadj_vw.symm
        · exact hinv.par_adj x hx hlt
      · intro x hx hlt
        rw [getD_listUpdate n st.parent w v n hx] at hlt ⊢
        split_ifs at hlt ⊢ with hxw
        · subst hxw
          exact ⟨(hvis_w x hx).mpr (Or.inl rfl), (hvis_w v hv_lt).mpr (Or.inr hv_vis)⟩
        · have h1 := hinv.par_vis x hx hlt
          exact ⟨(hvis_w x hx).mpr (Or.inr h1.1), (hvis_w _ hlt).mpr (Or.inr h1.2)⟩
      · intro u hu z hz hadj
        exact (hvis_w z hz).mpr (Or.inr (hinv.post_adj_vis u hu z hz hadj))
      · intro u hu z hz hp hzpost
        rw [getD_listUpdate n st.parent w v n hu] at hp
        split_ifs at hp with huw
        · subst huw; subst hp; exact False.elim (hv_not_post hzpost)
        · exact hinv.par_post_order u hu z hz hp hzpost
      · intro u hu z hz hadj
        have hz_vis : st.visited.getD z false = true := hinv.post_adj_vis u hu z hz hadj
        have hz_ne_w : z ≠ w := fun h => by rw [h, hw_unvis] at hz_vis; cases hz_vis
        have hu_vis : st.visited.getD u false = true :=
          (hinv.vis_iff u (hinv.post_lt u hu)).mpr (Or.inr hu)
        constructor
        · intro hz_stk
          rcases List.mem_cons.mp hz_stk with rfl | hz_old
          · exact False.elim (hz_ne_w rfl)
          · exact isAnc_preserve_update hinv hw_unvis hu_vis
              ((hinv.post_no_cross u hu z hz hadj).1 (by rw [hstk]; exact hz_old))
        · intro hz_post
          rcases (hinv.post_no_cross u hu z hz hadj).2 hz_post with h | h
          · exact Or.inl (isAnc_preserve_update hinv hw_unvis hu_vis h)
          · exact Or.inr (isAnc_preserve_update hinv hw_unvis hz_vis h)

private def dfsProgress (st : DFSState) : ℕ :=
  st.stack.length + 2 * st.postOrder.length

private theorem dfsProgress_le {G : Graph} {st : DFSState} (hinv : DFSInv G st) :
    st.stack.length + st.postOrder.length ≤ G.distinctVertices.length := by
  have hdisj : Disjoint st.stack.toFinset st.postOrder.toFinset :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      hinv.disj x (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
  have hsub : st.stack.toFinset ∪ st.postOrder.toFinset ⊆
      Finset.range G.distinctVertices.length := by
    intro x hx
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hx with h | h
    · exact hinv.stk_lt x (List.mem_toFinset.mp h)
    · exact hinv.post_lt x (List.mem_toFinset.mp h)
  calc st.stack.length + st.postOrder.length
      = st.stack.toFinset.card + st.postOrder.toFinset.card := by
        rw [List.toFinset_card_of_nodup hinv.stk_nodup,
          List.toFinset_card_of_nodup hinv.post_nodup]
    _ = (st.stack.toFinset ∪ st.postOrder.toFinset).card :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.range G.distinctVertices.length).card := Finset.card_le_card hsub
    _ = G.distinctVertices.length := Finset.card_range _

private theorem dfsProgress_step {G : Graph} {st : DFSState} (hinv : DFSInv G st) :
    dfsProgress (dfsStep G st) = min (dfsProgress st + 1) (2 * G.distinctVertices.length) := by
  have hsum := dfsProgress_le hinv
  unfold dfsStep dfsProgress
  dsimp only
  set n := G.distinctVertices.length
  cases hstk : st.stack with
  | nil =>
    dsimp only
    cases hfind : (List.range n).find? (fun u => !(st.visited.getD u false)) with
    | none =>
      dsimp only
      have hall : ∀ u < n, u ∈ st.postOrder := by
        intro u hu
        have hfalse := List.find?_eq_none.mp hfind u (List.mem_range.mpr hu)
        have hvis : st.visited.getD u false = true := by
          cases h : st.visited.getD u false
          · rw [h] at hfalse; exact False.elim (hfalse (by simp))
          · rfl
        rcases (hinv.vis_iff u hu).mp hvis with h1 | h1
        · rw [hstk] at h1; cases h1
        · exact h1
      have hge : n ≤ st.postOrder.length := by
        have hsub : Finset.range n ⊆ st.postOrder.toFinset := fun u hu =>
          List.mem_toFinset.mpr (hall u (Finset.mem_range.mp hu))
        calc n = (Finset.range n).card := (Finset.card_range n).symm
          _ ≤ st.postOrder.toFinset.card := Finset.card_le_card hsub
          _ = st.postOrder.length := List.toFinset_card_of_nodup hinv.post_nodup
      simp only [hstk, List.length_nil] at hsum ⊢
      omega
    | some u =>
      dsimp only
      have hu_lt : u < n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hu_unvis : st.visited.getD u false = false := by
        simpa [Bool.not_eq_true'] using List.find?_some hfind
      have hu_not_post : u ∉ st.postOrder := fun h => by
        have h1 := (hinv.vis_iff u hu_lt).mpr (Or.inr h)
        rw [hu_unvis] at h1; cases h1
      have hlt : st.postOrder.length < n := by
        have hssub : st.postOrder.toFinset ⊂ Finset.range n := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => Finset.mem_range.mpr (hinv.post_lt x (List.mem_toFinset.mp hx)),
            fun heq => hu_not_post (List.mem_toFinset.mp (heq ▸ Finset.mem_range.mpr hu_lt))⟩
        calc st.postOrder.length = st.postOrder.toFinset.card :=
              (List.toFinset_card_of_nodup hinv.post_nodup).symm
          _ < (Finset.range n).card := Finset.card_lt_card hssub
          _ = n := Finset.card_range n
      simp only [hstk, List.length_nil, List.length_singleton] at hsum ⊢
      omega
  | cons v rest =>
    dsimp only
    cases hfind : (List.range n).find?
        (fun w => !(st.visited.getD w false) && G.adjBool (G.distinctVertices.getD v 0)
          (G.distinctVertices.getD w 0)) with
    | none =>
      dsimp only
      simp only [hstk, List.length_cons, List.length_append, List.length_nil] at hsum ⊢
      omega
    | some w =>
      dsimp only
      have hw_lt : w < n := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hw_pred := List.find?_some hfind
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw_pred
      have hw_not_stk : w ∉ st.stack := fun h => by
        have h1 := (hinv.vis_iff w hw_lt).mpr (Or.inl h)
        rw [hw_pred.1] at h1; cases h1
      have hw_not_post : w ∉ st.postOrder := fun h => by
        have h1 := (hinv.vis_iff w hw_lt).mpr (Or.inr h)
        rw [hw_pred.1] at h1; cases h1
      have hdisj : Disjoint st.stack.toFinset st.postOrder.toFinset :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          hinv.disj x (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
      have hlt : st.stack.length + st.postOrder.length < n := by
        have hssub : st.stack.toFinset ∪ st.postOrder.toFinset ⊂ Finset.range n := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => Finset.mem_range.mpr (by
              rcases Finset.mem_union.mp hx with h | h
              · exact hinv.stk_lt x (List.mem_toFinset.mp h)
              · exact hinv.post_lt x (List.mem_toFinset.mp h)),
            fun heq => by
              have hw_in : w ∈ st.stack.toFinset ∪ st.postOrder.toFinset :=
                heq ▸ Finset.mem_range.mpr hw_lt
              rcases Finset.mem_union.mp hw_in with h | h
              · exact hw_not_stk (List.mem_toFinset.mp h)
              · exact hw_not_post (List.mem_toFinset.mp h)⟩
        calc st.stack.length + st.postOrder.length
            = (st.stack.toFinset ∪ st.postOrder.toFinset).card := by
              rw [Finset.card_union_of_disjoint hdisj,
                List.toFinset_card_of_nodup hinv.stk_nodup,
                List.toFinset_card_of_nodup hinv.post_nodup]
          _ < (Finset.range n).card := Finset.card_lt_card hssub
          _ = n := Finset.card_range n
      simp only [hstk, List.length_cons] at hlt ⊢
      omega

private theorem runDFS_prefix_inv (G : Graph) (t : ℕ) :
    let st := (List.range t).foldl (fun st _ => dfsStep G st) (dfsInit G.distinctVertices.length)
    DFSInv G st ∧ dfsProgress st = min t (2 * G.distinctVertices.length) := by
  induction t with
  | zero => exact ⟨dfsInit_inv G, by simp [dfsInit, dfsProgress]⟩
  | succ t ih =>
    rcases ih with ⟨hinv, hprog⟩
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨dfsStep_inv hinv, ?_⟩
    rw [dfsProgress_step hinv, hprog]
    omega

private theorem dfsInv_runDFS (G : Graph) : DFSInv G (runDFS G) :=
  (runDFS_prefix_inv G (2 * G.distinctVertices.length)).1

theorem runDFS_stack_nil (G : Graph) : (runDFS G).stack = [] := by
  have ⟨hinv, hprog⟩ := runDFS_prefix_inv G (2 * G.distinctVertices.length)
  have hsum := dfsProgress_le hinv
  change dfsProgress (runDFS G) = min (2 * G.distinctVertices.length)
    (2 * G.distinctVertices.length) at hprog
  rw [min_self] at hprog
  unfold dfsProgress at hprog
  change (runDFS G).stack.length + (runDFS G).postOrder.length ≤ G.distinctVertices.length at hsum
  have hlen0 : (runDFS G).stack.length = 0 := by omega
  exact List.eq_nil_of_length_eq_zero hlen0

theorem runDFS_postOrder_nodup (G : Graph) : (runDFS G).postOrder.Nodup :=
  (dfsInv_runDFS G).post_nodup

theorem runDFS_postOrder_length (G : Graph) :
    (runDFS G).postOrder.length = G.distinctVertices.length := by
  obtain ⟨-, hprog⟩ := runDFS_prefix_inv G (2 * G.distinctVertices.length)
  have hstk := runDFS_stack_nil G
  change dfsProgress (runDFS G) = min _ _ at hprog
  rw [min_self] at hprog
  unfold dfsProgress at hprog
  rw [hstk, List.length_nil] at hprog
  omega

theorem runDFS_mem_postOrder_iff (G : Graph) {u : ℕ} :
    u ∈ (runDFS G).postOrder ↔ u < G.distinctVertices.length := by
  have hinv := dfsInv_runDFS G
  constructor
  · exact hinv.post_lt u
  · intro hu
    have hsub : (runDFS G).postOrder.toFinset ⊆ Finset.range G.distinctVertices.length :=
      fun x hx => Finset.mem_range.mpr (hinv.post_lt x (List.mem_toFinset.mp hx))
    have hcard : (runDFS G).postOrder.toFinset.card =
        (Finset.range G.distinctVertices.length).card := by
      rw [List.toFinset_card_of_nodup hinv.post_nodup, runDFS_postOrder_length, Finset.card_range]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    exact List.mem_toFinset.mp (heq.symm ▸ Finset.mem_range.mpr hu)

theorem runDFS_parent_le (G : Graph) {u : ℕ} (hu : u < G.distinctVertices.length) :
    (runDFS G).parent.getD u G.distinctVertices.length ≤ G.distinctVertices.length :=
  (dfsInv_runDFS G).par_le u hu

theorem runDFS_parent_adj (G : Graph) {u : ℕ} (hu : u < G.distinctVertices.length)
    (hlt : (runDFS G).parent.getD u G.distinctVertices.length < G.distinctVertices.length) :
    G.toSimpleGraph.Adj (G.distinctVertices.getD u 0)
      (G.distinctVertices.getD ((runDFS G).parent.getD u G.distinctVertices.length) 0) :=
  (dfsInv_runDFS G).par_adj u hu hlt

theorem runDFS_parent_idxOf_lt (G : Graph) {u v : ℕ} (hu : u < G.distinctVertices.length)
    (hv : v < G.distinctVertices.length)
    (hp : (runDFS G).parent.getD u G.distinctVertices.length = v) :
    (runDFS G).postOrder.idxOf u < (runDFS G).postOrder.idxOf v :=
  ((dfsInv_runDFS G).par_post_order u hu v hv hp ((runDFS_mem_postOrder_iff G).mpr hv)).2

theorem runDFS_no_cross_edges_isAnc (G : Graph) {u v : ℕ}
    (hu : u < G.distinctVertices.length) (hv : v < G.distinctVertices.length)
    (hadj : G.toSimpleGraph.Adj (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0)) :
    IsAnc (runDFS G).parent G.distinctVertices.length v u ∨
      IsAnc (runDFS G).parent G.distinctVertices.length u v :=
  ((dfsInv_runDFS G).post_no_cross u ((runDFS_mem_postOrder_iff G).mpr hu) v hv hadj).2
    ((runDFS_mem_postOrder_iff G).mpr hv)

/-! ### Exact properties of `dfsAncestors` and `dfsDepth` -/

private def ancStep (par : List ℕ) (n : ℕ) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  if decide (st.1 < n) then
    let p := par.getD st.1 n
    if decide (p < n) then (p, p :: st.2) else (n, st.2)
  else (n, st.2)

private theorem ancFold_append (par : List ℕ) (n : ℕ) (l : List ℕ)
    (cur : ℕ) (acc suf : List ℕ) :
    (l.foldl (fun st _ => ancStep par n st) (cur, acc ++ suf)).2 =
      (l.foldl (fun st _ => ancStep par n st) (cur, acc)).2 ++ suf := by
  induction l generalizing cur acc with
  | nil => rfl
  | cons _ rest ih =>
    simp only [List.foldl_cons]
    have hstep : ∀ a, ancStep par n (cur, a) =
        if decide (cur < n) then
          let p := par.getD cur n
          if decide (p < n) then (p, p :: a) else (n, a)
        else (n, a) := fun _ => rfl
    rw [hstep, hstep]
    dsimp only
    split_ifs
    · simpa only [List.cons_append] using ih (par.getD cur n) (par.getD cur n :: acc)
    · exact ih n acc
    · exact ih n acc

private theorem ancFold_done (par : List ℕ) (n : ℕ) (l : List ℕ) (acc : List ℕ) :
    (l.foldl (fun st _ => ancStep par n st) (n, acc)).2 = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons _ rest ih =>
    simp only [List.foldl_cons, ancStep, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ih acc

private theorem ancFold_eq_of_ge (G : Graph) :
    ∀ (m : ℕ) (v k : ℕ), v < G.distinctVertices.length →
      G.distinctVertices.length - (runDFS G).postOrder.idxOf v ≤ m →
      m ≤ G.distinctVertices.length →
      m ≤ k →
      ((List.range k).foldl (fun st _ => ancStep (runDFS G).parent G.distinctVertices.length st)
        (v, [v])).2 =
      if (runDFS G).parent.getD v G.distinctVertices.length < G.distinctVertices.length then
        dfsAncestors (runDFS G).parent G.distinctVertices.length
          ((runDFS G).parent.getD v G.distinctVertices.length) ++ [v]
      else [v] := by
  intro m
  induction m with
  | zero =>
    intro v k hv hidx _ _
    have hlt : (runDFS G).postOrder.idxOf v < G.distinctVertices.length := by
      rw [← runDFS_postOrder_length G]
      exact List.idxOf_lt_length_iff.mpr ((runDFS_mem_postOrder_iff G).mpr hv)
    omega
  | succ m ih =>
    intro v k hv hidx hmn hmk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hfold_succ : ∀ (l_len : ℕ) (st0 : ℕ × List ℕ),
        ((List.range (l_len + 1)).foldl
          (fun st _ => ancStep (runDFS G).parent G.distinctVertices.length st) st0) =
        ((List.range l_len).foldl
          (fun st _ => ancStep (runDFS G).parent G.distinctVertices.length st)
          (ancStep (runDFS G).parent G.distinctVertices.length st0)) := by
      intro l_len st0
      have hlen : (List.range (l_len + 1)).length = (0 :: List.range l_len).length := by simp
      have hgen : ∀ (l₁ l₂ : List ℕ), l₁.length = l₂.length →
          ∀ s, l₁.foldl (fun st _ => ancStep (runDFS G).parent G.distinctVertices.length st) s =
            l₂.foldl (fun st _ => ancStep (runDFS G).parent G.distinctVertices.length st) s := by
        intro l₁ l₂ hlen'
        induction l₁ generalizing l₂ with
        | nil =>
          cases l₂ with
          | nil => intro _; rfl
          | cons _ _ => simp at hlen'
        | cons _ t₁ ih₁ =>
          cases l₂ with
          | nil => simp at hlen'
          | cons _ t₂ =>
            intro s; simp only [List.foldl_cons]
            exact ih₁ t₂ (by simpa using hlen') _
      rw [hgen _ (0 :: List.range l_len) hlen st0, List.foldl_cons]
    rw [hfold_succ]
    have hstep0 : ancStep (runDFS G).parent G.distinctVertices.length (v, [v]) =
        let p := (runDFS G).parent.getD v G.distinctVertices.length
        if decide (p < G.distinctVertices.length) then (p, [p, v])
        else (G.distinctVertices.length, [v]) := by
      unfold ancStep
      simp only [hv, decide_true, ↓reduceIte]
    rw [hstep0]
    dsimp only
    by_cases hp : (runDFS G).parent.getD v G.distinctVertices.length < G.distinctVertices.length
    · simp only [hp, decide_true, ↓reduceIte]
      set p := (runDFS G).parent.getD v G.distinctVertices.length
      have hlt_idx : (runDFS G).postOrder.idxOf v < (runDFS G).postOrder.idxOf p :=
        runDFS_parent_idxOf_lt G hv hp rfl
      have hidx_p : G.distinctVertices.length - (runDFS G).postOrder.idxOf p ≤ m := by omega
      have hmn' : m ≤ G.distinctVertices.length := by omega
      have hmk' : m ≤ k' := by omega
      have hstep := ih p k' hp hidx_p hmn' hmk'
      have hstep_n := ih p G.distinctVertices.length hp hidx_p hmn' hmn'
      have happ := ancFold_append (runDFS G).parent G.distinctVertices.length (List.range k')
        p [p] [v]
      simp only [List.singleton_append] at happ
      have hdef_p : dfsAncestors (runDFS G).parent G.distinctVertices.length p =
          ((List.range G.distinctVertices.length).foldl
            (fun st _ => ancStep (runDFS G).parent G.distinctVertices.length st) (p, [p])).2 := rfl
      rw [happ, hstep, hdef_p, hstep_n]
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ancFold_done (runDFS G).parent G.distinctVertices.length (List.range k') [v]

theorem dfsAncestors_eq_root (G : Graph) {v : ℕ} (hv : v < G.distinctVertices.length)
    (hroot : ¬ (runDFS G).parent.getD v G.distinctVertices.length < G.distinctVertices.length) :
    dfsAncestors (runDFS G).parent G.distinctVertices.length v = [v] := by
  have h := ancFold_eq_of_ge G G.distinctVertices.length v G.distinctVertices.length hv
    (by omega) le_rfl le_rfl
  change dfsAncestors (runDFS G).parent G.distinctVertices.length v = _ at h
  rw [h, ite_eq_right_iff.mpr (fun hp => False.elim (hroot hp))]

theorem dfsAncestors_eq_child (G : Graph) {v : ℕ} (hv : v < G.distinctVertices.length)
    (hlt : (runDFS G).parent.getD v G.distinctVertices.length < G.distinctVertices.length) :
    dfsAncestors (runDFS G).parent G.distinctVertices.length v =
      dfsAncestors (runDFS G).parent G.distinctVertices.length
        ((runDFS G).parent.getD v G.distinctVertices.length) ++ [v] := by
  have h := ancFold_eq_of_ge G G.distinctVertices.length v G.distinctVertices.length hv
    (by omega) le_rfl le_rfl
  change dfsAncestors (runDFS G).parent G.distinctVertices.length v = _ at h
  rw [h, ite_eq_left_iff.mpr (fun hp => False.elim (hp hlt))]

private theorem dfsAncestors_props (G : Graph) :
    ∀ (m v : ℕ), v < G.distinctVertices.length →
      G.distinctVertices.length - (runDFS G).postOrder.idxOf v ≤ m →
      (∀ x ∈ dfsAncestors (runDFS G).parent G.distinctVertices.length v,
        x < G.distinctVertices.length ∧
          (x = v ∨ (runDFS G).postOrder.idxOf v < (runDFS G).postOrder.idxOf x)) ∧
      (dfsAncestors (runDFS G).parent G.distinctVertices.length v).Nodup ∧
      (∀ a, a ∈ dfsAncestors (runDFS G).parent G.distinctVertices.length v ↔
        IsAnc (runDFS G).parent G.distinctVertices.length a v) ∧
      (∀ (j : ℕ) (hj : j + 1 < (dfsAncestors (runDFS G).parent G.distinctVertices.length v).length),
        G.toSimpleGraph.Adj
          (G.distinctVertices.getD
            ((dfsAncestors (runDFS G).parent G.distinctVertices.length v)[j]'(Nat.lt_of_succ_lt hj))
            0)
          (G.distinctVertices.getD
            ((dfsAncestors (runDFS G).parent G.distinctVertices.length v)[j + 1]'hj) 0)) ∧
      (∃ (h : dfsAncestors (runDFS G).parent G.distinctVertices.length v ≠ []),
        (dfsAncestors (runDFS G).parent G.distinctVertices.length v).getLast h = v) := by
  set n := G.distinctVertices.length
  set par := (runDFS G).parent
  intro m
  induction m with
  | zero =>
    intro v hv hidx
    have hlt : (runDFS G).postOrder.idxOf v < G.distinctVertices.length := by
      rw [← runDFS_postOrder_length G]
      exact List.idxOf_lt_length_iff.mpr ((runDFS_mem_postOrder_iff G).mpr hv)
    omega
  | succ m ih =>
    intro v hv hidx
    by_cases hp : par.getD v n < n
    · set p := par.getD v n
      have hidx_lt : (runDFS G).postOrder.idxOf v < (runDFS G).postOrder.idxOf p :=
        runDFS_parent_idxOf_lt G hv hp rfl
      obtain ⟨hmem_p, hnd_p, hanc_p, hadj_p, ⟨hne_p, hlast_p⟩⟩ := ih p hp (by omega)
      have heq := dfsAncestors_eq_child G hv hp
      rw [heq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · obtain ⟨hxlt, hord⟩ := hmem_p x h
          refine ⟨hxlt, Or.inr ?_⟩
          rcases hord with rfl | hlt'
          · exact hidx_lt
          · exact lt_trans hidx_lt hlt'
        · rw [List.mem_singleton] at h; subst h; exact ⟨hv, Or.inl rfl⟩
      · rw [List.nodup_append]
        refine ⟨hnd_p, List.nodup_singleton v, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        intro heq_av; subst heq_av
        rcases (hmem_p a ha).2 with h1 | h1
        · exact lt_irrefl _ (h1 ▸ hidx_lt)
        · exact lt_asymm hidx_lt h1
      · intro a
        rw [List.mem_append, List.mem_singleton, hanc_p a]
        constructor
        · rintro (h | rfl)
          · exact isAnc_trans h (isAnc_step hp hv rfl)
          · exact isAnc_refl par n a
        · intro h
          cases h with
          | refl => exact Or.inr rfl
          | tail hay hzv =>
            have hzp : _ = p := hzv.2.2.symm
            rw [← hzp]
            exact Or.inl hay
      · intro j hj
        change j + 1 < (dfsAncestors par n p ++ [v]).length at hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hj' : j + 1 < (dfsAncestors par n p).length
        · have hj1 : j < (dfsAncestors par n p).length := Nat.lt_of_succ_lt hj'
          rw [List.getElem_append_left hj1, List.getElem_append_left hj']
          exact hadj_p j hj'
        · have hpos : 0 < (dfsAncestors par n p).length := List.length_pos_of_ne_nil hne_p
          have hjeq : j = (dfsAncestors par n p).length - 1 := by omega
          have hj1 : j < (dfsAncestors par n p).length := by omega
          have hj2 : (dfsAncestors par n p).length ≤ j + 1 := by omega
          rw [List.getElem_append_left hj1, List.getElem_append_right hj2]
          have hget_last : (dfsAncestors par n p)[j]'hj1 = p := by
            calc (dfsAncestors par n p)[j]'hj1
                = (dfsAncestors par n p)[(dfsAncestors par n p).length - 1]'(by omega) := by
                  congr 1
              _ = (dfsAncestors par n p).getLast hne_p := (List.getLast_eq_getElem hne_p).symm
              _ = p := hlast_p
          have hsub0 : j + 1 - (dfsAncestors par n p).length = 0 := by omega
          simp only [hget_last, hsub0, List.getElem_singleton]
          exact (runDFS_parent_adj G hv hp).symm
      · refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩
        simp
    · have heq := dfsAncestors_eq_root G hv hp
      rw [heq]
      refine ⟨?_, List.nodup_singleton v, ?_, ?_, ⟨List.cons_ne_nil _ _, by simp⟩⟩
      · intro x hx; rw [List.mem_singleton] at hx; subst hx; exact ⟨hv, Or.inl rfl⟩
      · intro a
        rw [List.mem_singleton]
        constructor
        · rintro rfl; exact isAnc_refl par n a
        · intro h
          cases h with
          | refl => rfl
          | tail _ hyz =>
            exact False.elim (hp (hyz.2.2.symm ▸ hyz.1))
      · intro j hj; simp at hj

theorem dfsAncestors_mem_iff (G : Graph) {v a : ℕ} (hv : v < G.distinctVertices.length) :
    a ∈ dfsAncestors (runDFS G).parent G.distinctVertices.length v ↔
      IsAnc (runDFS G).parent G.distinctVertices.length a v :=
  (dfsAncestors_props G G.distinctVertices.length v hv (by omega)).2.2.1 a

theorem dfsAncestors_nodup (G : Graph) {v : ℕ} (hv : v < G.distinctVertices.length) :
    (dfsAncestors (runDFS G).parent G.distinctVertices.length v).Nodup :=
  (dfsAncestors_props G G.distinctVertices.length v hv (by omega)).2.1

theorem dfsAncestors_lt (G : Graph) {v x : ℕ} (hv : v < G.distinctVertices.length)
    (hx : x ∈ dfsAncestors (runDFS G).parent G.distinctVertices.length v) :
    x < G.distinctVertices.length :=
  ((dfsAncestors_props G G.distinctVertices.length v hv (by omega)).1 x hx).1

theorem dfsAncestors_adj (G : Graph) {v : ℕ} (hv : v < G.distinctVertices.length)
    (j : ℕ) (hj : j + 1 < (dfsAncestors (runDFS G).parent G.distinctVertices.length v).length) :
    G.toSimpleGraph.Adj
      (G.distinctVertices.getD
        ((dfsAncestors (runDFS G).parent G.distinctVertices.length v)[j]'(Nat.lt_of_succ_lt hj)) 0)
      (G.distinctVertices.getD
        ((dfsAncestors (runDFS G).parent G.distinctVertices.length v)[j + 1]'hj) 0) :=
  (dfsAncestors_props G G.distinctVertices.length v hv (by omega)).2.2.2.1 j hj

theorem dfsAncestors_length_le_dfsDepth (G : Graph) {v : ℕ} (hv : v < G.distinctVertices.length) :
    (dfsAncestors (runDFS G).parent G.distinctVertices.length v).length ≤ dfsDepth G := by
  unfold dfsDepth
  dsimp only
  have hgen : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl
      (fun a u => max a (dfsAncestors (runDFS G).parent G.distinctVertices.length u).length) acc ∧
      ∀ u ∈ l, (dfsAncestors (runDFS G).parent G.distinctVertices.length u).length ≤
        l.foldl (fun a u => max a
          (dfsAncestors (runDFS G).parent G.distinctVertices.length u).length) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      have h2 := ih (max acc
        (dfsAncestors (runDFS G).parent G.distinctVertices.length x).length)
      refine ⟨(le_max_left _ _).trans h2.1, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | huxs
      · exact (le_max_right _ _).trans h2.1
      · exact h2.2 u huxs
  exact (hgen (List.range G.distinctVertices.length) 0).2 v (List.mem_range.mpr hv)

theorem exists_dfsAncestors_length_eq_dfsDepth (G : Graph) (hpos : 0 < dfsDepth G) :
    ∃ v < G.distinctVertices.length,
      (dfsAncestors (runDFS G).parent G.distinctVertices.length v).length = dfsDepth G := by
  unfold dfsDepth at hpos ⊢
  dsimp only at hpos ⊢
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun a u => max a
        (dfsAncestors (runDFS G).parent G.distinctVertices.length u).length) acc = acc ∨
      ∃ v ∈ l, (dfsAncestors (runDFS G).parent G.distinctVertices.length v).length =
        l.foldl (fun a u => max a
          (dfsAncestors (runDFS G).parent G.distinctVertices.length u).length) acc := by
    intro l
    induction l with
    | nil => intro acc; exact Or.inl rfl
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      rcases ih (max acc (dfsAncestors (runDFS G).parent G.distinctVertices.length x).length) with
        heq | ⟨v, hv, hveq⟩
      · rw [heq]
        rcases le_total acc (dfsAncestors (runDFS G).parent G.distinctVertices.length x).length with
          hle | hle
        · exact Or.inr ⟨x, List.mem_cons_self .., (max_eq_right hle).symm⟩
        · exact Or.inl (max_eq_left hle)
      · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, hveq⟩
  rcases hgen (List.range G.distinctVertices.length) 0 with h0 | ⟨v, hv, hveq⟩
  · omega
  · exact ⟨v, List.mem_range.mp hv, hveq⟩

/-- **DFS forest no-cross-edges theorem**: every edge of `G` connects a vertex to one of its
ancestors in `runDFS G`. -/
theorem runDFS_no_cross_edges (G : Graph) {u v : ℕ}
    (hu : u < G.distinctVertices.length) (hv : v < G.distinctVertices.length)
    (hadj : G.toSimpleGraph.Adj (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0)) :
    v ∈ dfsAncestors (runDFS G).parent G.distinctVertices.length u ∨
      u ∈ dfsAncestors (runDFS G).parent G.distinctVertices.length v := by
  rcases runDFS_no_cross_edges_isAnc G hu hv hadj with h | h
  · exact Or.inl ((dfsAncestors_mem_iff G hu).mpr h)
  · exact Or.inr ((dfsAncestors_mem_iff G hv).mpr h)

/-- If the DFS forest of `G` has depth at least `2^k`, then `G` contains a path on `2^k` vertices
and therefore has treedepth strictly greater than `k`. -/
theorem lt_treedepth_of_two_pow_le_dfsDepth (G : Graph) {k : ℕ} (h : 2 ^ k ≤ dfsDepth G) :
    k < treedepth G.induced := by
  have hpos : 0 < dfsDepth G := lt_of_lt_of_le (by positivity) h
  obtain ⟨v, hv, hlen⟩ := exists_dfsAncestors_length_eq_dfsDepth G hpos
  set L := dfsAncestors (runDFS G).parent G.distinctVertices.length v
  have h2k_le : 2 ^ k ≤ L.length := hlen.symm ▸ h
  let e : Fin G.distinctVertices.length ≃ {x // x ∈ G.vertices} := G.vertexEquiv
  let f : Fin (2 ^ k) → {x // x ∈ G.vertices} := fun i =>
    e ⟨L[i.1]'(Nat.lt_of_lt_of_le i.2 h2k_le),
      dfsAncestors_lt G hv (List.getElem_mem (Nat.lt_of_lt_of_le i.2 h2k_le))⟩
  have hf_inj : Function.Injective f := fun i j hij => by
    have h1 := congrArg Fin.val (e.injective hij)
    exact Fin.ext ((List.Nodup.getElem_inj_iff (dfsAncestors_nodup G hv)).mp h1)
  have hf_adj : ∀ (i : ℕ) (hi : i + 1 < 2 ^ k),
      G.induced.Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩) := fun i hi => by
    change G.toSimpleGraph.Adj (e _ : ℕ) (e _ : ℕ)
    rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
    exact dfsAncestors_adj G hv i (Nat.lt_of_lt_of_le hi h2k_le)
  exact path_treedepth_lower_bound G.induced k f hf_inj hf_adj

/-! ### Polynomial-time computability of `runDFS`, `dfsAncestors`, and `dfsDepth` -/

theorem computableInPolyTime_listUpdate {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {n : γ → ℕ} {l : γ → List α} {u : γ → ℕ} {val : γ → α} (defv : α)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hval : ComputableInPolyTime val encIn encA) :
    ComputableInPolyTime (fun x => listUpdate (n x) (l x) (u x) (val x) defv)
      encIn (encList encA) := by
  unfold listUpdate
  refine mapWithInput (range.comp hn) ?_
  have hx := fst encIn encUnary
  have hi := snd encIn encUnary
  have hcond := unary_beq hi (hu.comp hx)
  have hget := (listGetD (encA := encA) defv).comp ((hl.comp hx).prod hi)
  exact hcond.ite' (hval.comp hx) hget

private theorem computableInPolyTime_listUpdateBool {γ : Type}
    {encIn : γ ↪ List Bool} {n : γ → ℕ} {l : γ → List Bool} {u : γ → ℕ} {val : γ → Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hl : ComputableInPolyTime l encIn encBits)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hval : ComputableInPolyTime val encIn encBool) :
    ComputableInPolyTime (fun x => listUpdate (n x) (l x) (u x) (val x) false)
      encIn encBits := by
  have hl' : ComputableInPolyTime l encIn (encList encBool) :=
    (bits_encList_polyTime encBool).1.comp hl
  have h1 := computableInPolyTime_listUpdate false hn hl' hu hval
  exact (bits_encList_polyTime encBool).2.comp h1

private theorem computableInPolyTime_listGetDComputed {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {l : γ → List α} {i : γ → ℕ} {d : γ → α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hd : ComputableInPolyTime d encIn encA) :
    ComputableInPolyTime (fun x => (l x).getD (i x) (d x)) encIn encA := by
  exact (optionGetDWithInput (getElem? hl hi) hd).of_enc_eq fun x => by
    simp only [List.getD_eq_getElem?_getD]

private theorem computableInPolyTime_dfsStep_nil :
    ComputableInPolyTime
      (fun p : Graph × DFSState =>
        match (List.range p.1.distinctVertices.length).find? fun u =>
            !(p.2.visited.getD u false) with
        | none => p.2
        | some u =>
          ⟨listUpdate p.1.distinctVertices.length p.2.visited u true false, [u],
            listUpdate p.1.distinctVertices.length p.2.parent u
              p.1.distinctVertices.length p.1.distinctVertices.length,
            p.2.postOrder⟩)
      (encPair encGraph encDFSState) encDFSState := by
  set encP := encPair encGraph encDFSState
  have hG : ComputableInPolyTime (fun p : Graph × DFSState => p.1) encP encGraph := fst _ _
  have hst : ComputableInPolyTime (fun p : Graph × DFSState => p.2) encP encDFSState := snd _ _
  have hn := (length encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hvis := encDFSState_visited_polyTime hst
  have hpar := encDFSState_parent_polyTime hst
  have hpost := encDFSState_postOrder_polyTime hst
  have hfind1 : ComputableInPolyTime
      (fun p : Graph × DFSState =>
        (List.range p.1.distinctVertices.length).find? fun u => !(p.2.visited.getD u false))
      encP (encOption encUnary) := by
    refine findWithInput (range.comp hn) ?_
    exact bool_not.comp
      (bitsGetDWithInput (hvis.comp (fst encP encUnary)) (snd encP encUnary) false)
  have hsome : ComputableInPolyTime
      (fun q : (Graph × DFSState) × ℕ =>
        (⟨listUpdate q.1.1.distinctVertices.length q.1.2.visited q.2 true false, [q.2],
          listUpdate q.1.1.distinctVertices.length q.1.2.parent q.2
            q.1.1.distinctVertices.length q.1.1.distinctVertices.length,
          q.1.2.postOrder⟩ : DFSState))
      (encPair encP encUnary) encDFSState := by
    have hp := fst encP encUnary
    have hu := snd encP encUnary
    have hn' := hn.comp hp
    have hv' := computableInPolyTime_listUpdateBool hn' (hvis.comp hp) hu (const true)
    have hs' := (cons encUnary).comp (hu.prod (const []))
    have hpar_upd : ComputableInPolyTime
        (fun q : (Graph × DFSState) × ℕ =>
          listUpdate q.1.1.distinctVertices.length q.1.2.parent q.2
            q.1.1.distinctVertices.length q.1.1.distinctVertices.length)
        (encPair encP encUnary) (encList encUnary) := by
      unfold listUpdate
      refine mapWithInput (range.comp hn') ?_
      have hq := fst (encPair encP encUnary) encUnary
      have hi := snd (encPair encP encUnary) encUnary
      have hcond := unary_beq hi (hu.comp hq)
      have hget := computableInPolyTime_listGetDComputed (hpar.comp (hp.comp hq)) hi (hn'.comp hq)
      exact hcond.ite' (hn'.comp hq) hget
    exact encDFSState_mk_polyTime hv' hs' hpar_upd (hpost.comp hp)
  have hisSome := optionIsSome hfind1
  have hu := (optionGetD encUnary).comp (hfind1.prod (const 0))
  convert hisSome.ite' (hsome.comp (id'.prod hu)) hst using 1
  funext p
  dsimp only [Function.comp_apply]
  cases ((List.range p.1.distinctVertices.length).find? fun u => !(p.2.visited.getD u false)) <;>
    rfl

private theorem computableInPolyTime_dfsStep_cons :
    ComputableInPolyTime
      (fun p : Graph × DFSState =>
        match (List.range p.1.distinctVertices.length).find? fun w =>
            !(p.2.visited.getD w false) &&
              p.1.adjBool (p.1.distinctVertices.getD (p.2.stack.headD 0) 0)
                (p.1.distinctVertices.getD w 0) with
        | none => ⟨p.2.visited, p.2.stack.tail, p.2.parent, p.2.postOrder ++ [p.2.stack.headD 0]⟩
        | some w =>
          ⟨listUpdate p.1.distinctVertices.length p.2.visited w true false, w :: p.2.stack,
            listUpdate p.1.distinctVertices.length p.2.parent w (p.2.stack.headD 0)
              p.1.distinctVertices.length,
            p.2.postOrder⟩)
      (encPair encGraph encDFSState) encDFSState := by
  set encP := encPair encGraph encDFSState
  have hG : ComputableInPolyTime (fun p : Graph × DFSState => p.1) encP encGraph := fst _ _
  have hst : ComputableInPolyTime (fun p : Graph × DFSState => p.2) encP encDFSState := snd _ _
  have hV := Graph.computableInPolyTime_distinctVertices.comp hG
  have hn := (length encNat).comp hV
  have hvis := encDFSState_visited_polyTime hst
  have hstk := encDFSState_stack_polyTime hst
  have hpar := encDFSState_parent_polyTime hst
  have hpost := encDFSState_postOrder_polyTime hst
  have hhead : ComputableInPolyTime (fun p : Graph × DFSState => p.2.stack.headD 0)
      encP encUnary := (headD 0).comp hstk
  have htail : ComputableInPolyTime (fun p : Graph × DFSState => p.2.stack.tail)
      encP (encList encUnary) := (listTail encUnary).comp hstk
  have hfind2 : ComputableInPolyTime
      (fun p : Graph × DFSState =>
        (List.range p.1.distinctVertices.length).find? fun w =>
          !(p.2.visited.getD w false) &&
            p.1.adjBool (p.1.distinctVertices.getD (p.2.stack.headD 0) 0)
              (p.1.distinctVertices.getD w 0))
      encP (encOption encUnary) := by
    refine findWithInput (range.comp hn) ?_
    have hp := fst encP encUnary
    have hw := snd encP encUnary
    have h1 := bool_not.comp (bitsGetDWithInput (hvis.comp hp) hw false)
    have hV' := hV.comp hp
    have hvv := (listGetD (encA := encNat) 0).comp (hV'.prod (hhead.comp hp))
    have hvw := (listGetD (encA := encNat) 0).comp (hV'.prod hw)
    exact bool_and.comp (h1.prod (Graph.computableInPolyTime_adjBool_comp (hG.comp hp) hvv hvw))
  have hnone : ComputableInPolyTime
      (fun p : Graph × DFSState =>
        (⟨p.2.visited, p.2.stack.tail, p.2.parent,
          p.2.postOrder ++ [p.2.stack.headD 0]⟩ : DFSState))
      encP encDFSState :=
    encDFSState_mk_polyTime hvis htail hpar
      ((listAppend encUnary).comp (hpost.prod ((cons encUnary).comp (hhead.prod (const [])))))
  have hsome : ComputableInPolyTime
      (fun q : (Graph × DFSState) × ℕ =>
        (⟨listUpdate q.1.1.distinctVertices.length q.1.2.visited q.2 true false,
          q.2 :: q.1.2.stack,
          listUpdate q.1.1.distinctVertices.length q.1.2.parent q.2 (q.1.2.stack.headD 0)
            q.1.1.distinctVertices.length,
          q.1.2.postOrder⟩ : DFSState))
      (encPair encP encUnary) encDFSState := by
    have hp := fst encP encUnary
    have hw := snd encP encUnary
    have hn' := hn.comp hp
    have hv' := computableInPolyTime_listUpdateBool hn' (hvis.comp hp) hw (const true)
    have hs' := (cons encUnary).comp (hw.prod (hstk.comp hp))
    have hpar_upd : ComputableInPolyTime
        (fun q : (Graph × DFSState) × ℕ =>
          listUpdate q.1.1.distinctVertices.length q.1.2.parent q.2 (q.1.2.stack.headD 0)
            q.1.1.distinctVertices.length)
        (encPair encP encUnary) (encList encUnary) := by
      unfold listUpdate
      refine mapWithInput (range.comp hn') ?_
      have hq := fst (encPair encP encUnary) encUnary
      have hi := snd (encPair encP encUnary) encUnary
      have hget := computableInPolyTime_listGetDComputed (hpar.comp (hp.comp hq)) hi (hn'.comp hq)
      exact (unary_beq hi (hw.comp hq)).ite' (hhead.comp (hp.comp hq)) hget
    exact encDFSState_mk_polyTime hv' hs' hpar_upd (hpost.comp hp)
  convert (optionIsSome hfind2).ite'
    (hsome.comp (id'.prod ((optionGetD encUnary).comp (hfind2.prod (const 0))))) hnone using 1
  funext p; dsimp only [Function.comp_apply]
  cases ((List.range p.1.distinctVertices.length).find? fun w => !(p.2.visited.getD w false) &&
    p.1.adjBool (p.1.distinctVertices.getD (p.2.stack.headD 0) 0)
      (p.1.distinctVertices.getD w 0)) <;> rfl

private theorem computableInPolyTime_dfsStep :
    ComputableInPolyTime (fun p : Graph × DFSState => dfsStep p.1 p.2)
      (encPair encGraph encDFSState) encDFSState := by
  have hisEmpty :=
    (listIsEmpty' encUnary).comp (encDFSState_stack_polyTime (snd encGraph encDFSState))
  refine (hisEmpty.ite' computableInPolyTime_dfsStep_nil
    computableInPolyTime_dfsStep_cons).of_enc_eq fun p => ?_
  unfold dfsStep; cases h : p.2.stack <;> simp [h]

theorem computableInPolyTime_runDFS :
    ComputableInPolyTime runDFS encGraph encDFSState := by
  unfold runDFS
  have hV := Graph.computableInPolyTime_distinctVertices
  have hn := (length encNat).comp hV
  have h2n := unary_mul' (const 2) hn
  have hinit : ComputableInPolyTime (fun G : Graph => dfsInit G.distinctVertices.length)
      encGraph encDFSState := by
    unfold dfsInit
    have hvis : ComputableInPolyTime
        (fun G : Graph => List.replicate G.distinctVertices.length false) encGraph encBits :=
      (bits_encList_polyTime encBool).2.comp (replicate hn (const false))
    have hpar := replicate hn hn
    exact encDFSState_mk_polyTime hvis (const []) hpar (const [])
  have hstep : ComputableInPolyTime (fun q : (Graph × DFSState) × ℕ => dfsStep q.1.1 q.1.2)
      (encPair (encPair encGraph encDFSState) encUnary) encDFSState :=
    computableInPolyTime_dfsStep.comp (fst _ _)
  refine foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encGraph)
    (encB := encDFSState)
    (par := id) (list := fun G => List.range (2 * G.distinctVertices.length))
    (step := fun G st _ => dfsStep G st)
    id' (range.comp h2n) hinit hstep
    (B := fun G => 20 * (G.distinctVertices.length + 1) ^ 2 + 20) ?_ ?_
  · have hpoly : Cslib.PolynomiallyBounded (fun m => 20 * (m + 1) ^ 2 + 20) := by fun_prop
    obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hpoly
    exact PolyBounded.of_forall_le c d fun G =>
      (by
        have hlen := G.length_distinctVertices_le
        have h1 : (G.distinctVertices.length + 1) ^ 2 ≤ ((encGraph G).length + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        omega : 20 * (G.distinctVertices.length + 1) ^ 2 + 20 ≤
          20 * ((encGraph G).length + 1) ^ 2 + 20).trans (hcd (encGraph G).length)
  · intro G i hi
    have htake : (List.range (2 * G.distinctVertices.length)).take i = List.range i := by
      rw [List.take_range, Nat.min_eq_left (by simpa using hi)]
    rw [htake]
    have hinv := (runDFS_prefix_inv G i).1
    set st := (List.range i).foldl (fun st _ => dfsStep G st) (dfsInit G.distinctVertices.length)
    set n := G.distinctVertices.length
    have hsum : st.stack.length + st.postOrder.length ≤ n := dfsProgress_le hinv
    have hstk_len : (encList encUnary st.stack).length ≤ 2 * n * n + n := by
      have h := length_encList_le encUnary st.stack fun a ha => by
        simp only [encUnary_apply, List.length_replicate]
        exact Nat.le_of_lt (hinv.stk_lt a ha)
      nlinarith
    have hpar_len : (encList encUnary st.parent).length ≤ 2 * n * n + n := by
      have h := length_encList_le encUnary st.parent fun a ha => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
        have hj' : j < G.distinctVertices.length := by rw [← hinv.par_len]; exact hj
        have hle := hinv.par_le j hj'
        have hget : st.parent.getD j G.distinctVertices.length = st.parent[j]'hj := by
          simp [List.getD_eq_getElem?_getD, hj]
        simp only [encUnary_apply, List.length_replicate]
        change st.parent[j] ≤ n
        omega
      have hplen : st.parent.length = n := hinv.par_len
      rw [hplen] at h
      nlinarith
    have hpost_len : (encList encUnary st.postOrder).length ≤ 2 * n * n + n := by
      have h := length_encList_le encUnary st.postOrder fun a ha => by
        simp only [encUnary_apply, List.length_replicate]
        exact Nat.le_of_lt (hinv.post_lt a ha)
      nlinarith
    have hvis_len : (encBits st.visited).length = n := by
      change st.visited.length = n
      exact hinv.vis_len
    have henc : (encDFSState st).length ≤ 2 * (encBits st.visited).length +
        2 * (encList encUnary st.stack).length + 2 * (encList encUnary st.parent).length +
        (encList encUnary st.postOrder).length + 12 := by
      enc_len [encDFSState_apply]
    dsimp only [id_eq]
    nlinarith

theorem computableInPolyTime_dfsAncestors :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => dfsAncestors p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) encUnary) encUnary) (encList encUnary) := by
  unfold dfsAncestors
  set encP := encPair (encPair (encList encUnary) encUnary) encUnary
  have hpar : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1) encP (encList encUnary) :=
    (fst _ _).comp (fst _ _)
  have hn : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2) encP encUnary :=
    (snd _ _).comp (fst _ _)
  have hv : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.2) encP encUnary := snd _ _
  have hinit : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => (p.2, [p.2]))
      encP (encPair encUnary (encList encUnary)) :=
    hv.prod ((cons encUnary).comp (hv.prod (const [])))
  have hstep : ComputableInPolyTime
      (fun q : (((List ℕ × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ =>
        let p := q.1.1
        let st := q.1.2
        if decide (st.1 < p.1.2) then
          let par := p.1.1.getD st.1 p.1.2
          if decide (par < p.1.2) then (par, par :: st.2) else (p.1.2, st.2)
        else (p.1.2, st.2))
      (encPair (encPair encP (encPair encUnary (encList encUnary))) encUnary)
      (encPair encUnary (encList encUnary)) := by
    have hq1 := fst (encPair encP (encPair encUnary (encList encUnary))) encUnary
    have hp := (fst _ _).comp hq1
    have hst := (snd _ _).comp hq1
    have hcur := (fst encUnary (encList encUnary)).comp hst
    have hacc := (snd encUnary (encList encUnary)).comp hst
    have hn' := hn.comp hp
    have hpar' := hpar.comp hp
    have hget := computableInPolyTime_listGetDComputed hpar' hcur hn'
    have hc1 := unary_lt' hcur hn'
    have hc2 := unary_lt' hget hn'
    have hbr_t := hget.prod ((cons encUnary).comp (hget.prod hacc))
    have hbr_f := hn'.prod hacc
    exact hc1.ite' (hc2.ite' hbr_t hbr_f) hbr_f
  have hfold := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encP := encP) (encB := encPair encUnary (encList encUnary))
    (par := id) (list := fun p => List.range p.1.2)
    (step := fun p st _ =>
      if decide (st.1 < p.1.2) then
        let par := p.1.1.getD st.1 p.1.2
        if decide (par < p.1.2) then (par, par :: st.2) else (p.1.2, st.2)
      else (p.1.2, st.2))
    id' (range.comp hn) hinit hstep
    (growth := fun p => 4 * p.1.2 + 10)
    (by
      have hpoly : Cslib.PolynomiallyBounded (fun m => 4 * m + 10) := by fun_prop
      obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hpoly
      exact PolyBounded.of_forall_le c d fun p =>
        (by
          have h1 : p.1.2 ≤ (encP p).length := by enc_len [encP]
          omega : 4 * p.1.2 + 10 ≤ 4 * (encP p).length + 10).trans (hcd (encP p).length))
    (fun p st _ _ => by
      have hst_enc : ∀ (a : ℕ) (l : List ℕ),
          (encPair encUnary (encList encUnary) (a, l)).length =
            2 * a + 1 + (encList encUnary l).length := by
        intro a l
        simp only [length_encPair, encUnary_apply, List.length_replicate]
      dsimp only [id_eq]
      split_ifs with h1 h2
      · rw [hst_enc, hst_enc, encList_cons, List.length_append, length_frame,
          encUnary_apply, List.length_replicate]
        simp only [decide_eq_true_eq] at h1 h2
        omega
      · rw [hst_enc, hst_enc]; omega
      · rw [hst_enc, hst_enc]; omega)
  exact (snd encUnary (encList encUnary)).comp hfold

theorem computableInPolyTime_dfsDepth :
    ComputableInPolyTime dfsDepth encGraph encUnary := by
  unfold dfsDepth
  have hn := (length encNat).comp Graph.computableInPolyTime_distinctVertices
  have hpar := encDFSState_parent_polyTime computableInPolyTime_runDFS
  have hstep : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        max q.1.2 (dfsAncestors (runDFS q.1.1).parent q.1.1.distinctVertices.length q.2).length)
      (encPair (encPair encGraph encUnary) encUnary) encUnary := by
    have hq1 := fst (encPair encGraph encUnary) encUnary
    have hG := (fst encGraph encUnary).comp hq1
    have hanc := computableInPolyTime_dfsAncestors.comp
      (((hpar.comp hG).prod (hn.comp hG)).prod (snd _ _))
    exact unary_max.comp (((snd encGraph encUnary).comp hq1).prod ((length encUnary).comp hanc))
  exact foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encGraph)
    (encB := encUnary) (par := id) (list := fun G => List.range G.distinctVertices.length)
    (step := fun G acc v =>
      max acc (dfsAncestors (runDFS G).parent G.distinctVertices.length v).length)
    id' (range.comp hn) (const 0) hstep (B := fun G => G.distinctVertices.length + 1)
    (PolyBounded.of_forall_le 1 1 fun G => by
      have h := G.length_distinctVertices_le; simp only [pow_one, one_mul]; omega)
    (fun G i _ => by
      simp only [encUnary_apply, List.length_replicate]
      have hgen : ∀ (l : List ℕ) (acc : ℕ), acc ≤ G.distinctVertices.length + 1 →
          (∀ v ∈ l, (dfsAncestors (runDFS G).parent G.distinctVertices.length v).length ≤
            G.distinctVertices.length + 1) →
          l.foldl (fun a v => max a
            (dfsAncestors (runDFS G).parent G.distinctVertices.length v).length) acc ≤
            G.distinctVertices.length + 1 := by
        intro l; induction l with
        | nil => intro acc hacc _; exact hacc
        | cons x xs ih =>
          intro acc hacc hl; simp only [List.foldl_cons]
          exact ih _ (max_le hacc (hl x (List.mem_cons_self ..)))
            (fun v hv => hl v (List.mem_cons_of_mem _ hv))
      refine hgen _ 0 (Nat.zero_le _) fun v _ => ?_
      have hlen_step : ∀ (l : List ℕ) (st : ℕ × List ℕ),
          (l.foldl (fun s _ => ancStep (runDFS G).parent G.distinctVertices.length s) st).2.length ≤
            st.2.length + l.length := by
        intro l; induction l with
        | nil => intro st; simp
        | cons _ xs ih =>
          intro st; simp only [List.foldl_cons, List.length_cons]
          have h1 : (ancStep (runDFS G).parent G.distinctVertices.length st).2.length ≤
              st.2.length + 1 := by unfold ancStep; dsimp only; split_ifs <;> simp
          have h2 := ih (ancStep (runDFS G).parent G.distinctVertices.length st); omega
      have h := hlen_step (List.range G.distinctVertices.length) (v, [v])
      simp only [List.length_singleton, List.length_range] at h
      change ((List.range G.distinctVertices.length).foldl
        (fun s _ => ancStep (runDFS G).parent G.distinctVertices.length s) (v, [v])).2.length ≤
          G.distinctVertices.length + 1
      omega)

end Papers.arxiv_2510_18584
