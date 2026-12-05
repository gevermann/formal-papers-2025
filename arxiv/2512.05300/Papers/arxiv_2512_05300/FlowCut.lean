module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonggang Jiang, Yaowei Long, Thatchaphol
   Saranurak, Benyu Wang, "Approximating Directed Minimum Cut and Arborescence Packing via
   Directed Expander Hierarchies", arXiv:2512.05300, https://arxiv.org/abs/2512.05300. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_05300.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flow Expansion, Cut Expansion, and Directed Multicommodity Flow-Cut Gap

Formalizes Lemma 2.1 (`lemma:CutExpansion`, "Flow Expansion Implies Cut Expansion") from
`arXiv:2512.05300`, together with the unconditional converse direction (directed Leighton–Rao
flow-cut gap via `CslibFrontier`'s Farkas lemma and discrete region growing) and the 2-hop
reduction from general `d`-respecting demands to product demands.

## Main definitions

* `WeightedDigraph.induced`: induced weighted subdigraph `G[C]` on a vertex finset `C`.
* `productDemand`: the vertex-weighted product demand `D_prod(u, v) = d(u) d(v) / d(V)`.
* `IsCutExpanding`: directed `ψ`-cut-expansion on a weighted digraph with vertex weights `d`.

## Main results

* `flowExpansion_implies_cutExpansion`: Lemma 2.1 (`lemma:CutExpansion`, `main.tex:279–286`):
  `[G \ B]`-component-constrained `φ`-flow-expansion implies cut expansion
  `min {δ_G(T), ρ_G(T)} ≥ φ · vol_{E*}(C ∩ T)` whenever `vol_{E*}(C ∩ T) ≤ vol_{E*}(C) / 2`.
* `productDemand_canRoute_of_cutExpanding`: on any strongly connected `ψ`-cut-expanding weighted
  digraph, the product demand can be routed with congestion `(18 · ln(1 + n) + 8) / ψ`.
* `flowExpanding_of_scc_cutExpanding`: if every SCC `C ∈ [G \ B]` induces a `ψ`-cut-expanding
  subgraph `G[C]` with respect to `deg_{E*}`, then `E*` is `[G \ B]`-component-constrained
  `φ`-flow-expanding in `G` for `φ = ψ / (36 · ln(1 + n) + 16)`.
-/

public section

namespace Papers.arxiv_2512_05300

open Cslib.Algorithms.Lean.MaxFlow Matrix

/-! ### Path Concatenation, Loop Erasure, and Induced Subdigraphs -/

section PathHelpers

variable {V : Type*}

private theorem pathArcs_append_tail {p₁ p₂ : List V} (h₁ : p₁ ≠ []) (h₂ : p₂ ≠ [])
    (hjoin : p₁.getLast h₁ = p₂.head h₂) :
    pathArcs (p₁ ++ p₂.tail) = pathArcs p₁ ++ pathArcs p₂ := by
  induction p₁ with
  | nil => exact absurd rfl h₁
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases p₂ with
      | nil => exact absurd rfl h₂
      | cons b bs =>
        simp only [List.getLast_singleton, List.head_cons] at hjoin
        subst hjoin
        simp [pathArcs]
    | cons b rest' =>
      have hne : b :: rest' ≠ [] := List.cons_ne_nil b rest'
      have hj : (b :: rest').getLast hne = p₂.head h₂ := by simpa using hjoin
      simp only [List.cons_append, pathArcs_cons_cons]
      congr 1
      exact ih hne hj

private theorem head?_append_tail {p₁ p₂ : List V} (h₁ : p₁ ≠ []) :
    (p₁ ++ p₂.tail).head? = p₁.head? := by
  cases p₁ with
  | nil => exact absurd rfl h₁
  | cons a rest => rfl

private theorem getLast?_append_tail {p₁ p₂ : List V} (h₁ : p₁ ≠ []) (h₂ : p₂ ≠ [])
    (hjoin : p₁.getLast h₁ = p₂.head h₂) :
    (p₁ ++ p₂.tail).getLast? = p₂.getLast? := by
  cases p₂ with
  | nil => exact absurd rfl h₂
  | cons b bs =>
    cases bs with
    | nil =>
      simp only [List.tail_cons, List.append_nil, List.getLast?_singleton]
      rw [List.getLast?_eq_some_getLast h₁]
      simpa using hjoin
    | cons c cs =>
      simp only [List.tail_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c cs),
        List.getLast?_cons_cons]

/-- Concatenate two simple paths `p₁` (`u ↝ w`) and `p₂` (`w ↝ v`) and erase loops to obtain a
simple path from `u` to `v` whose arcs are a subset of `pathArcs p₁ ∪ pathArcs p₂`. -/
def SimplePath.concat [DecidableEq V] {G : Digraph V} (p₁ p₂ : SimplePath G)
    (hjoin : p₁.finish = p₂.start) : SimplePath G where
  vertices := loopErase (p₁.vertices ++ p₂.vertices.tail)
  nodup := nodup_loopErase _
  nonempty := by
    intro hnil
    have hh := head?_loopErase (p₁.vertices ++ p₂.vertices.tail)
    rw [hnil, List.head?_nil, head?_append_tail p₁.nonempty,
      List.head?_eq_some_head p₁.nonempty] at hh
    simp at hh
  adj e he := by
    have hmem := mem_pathArcs_loopErase he
    have hj : p₁.vertices.getLast p₁.nonempty = p₂.vertices.head p₂.nonempty := by
      rw [← p₁.finish_eq_getLast, ← p₂.start_eq_head]; exact hjoin
    rw [pathArcs_append_tail p₁.nonempty p₂.nonempty hj, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact p₁.adj e h1
    · exact p₂.adj e h2

theorem SimplePath.concat_start [DecidableEq V] {G : Digraph V} (p₁ p₂ : SimplePath G)
    (hjoin : p₁.finish = p₂.start) : (p₁.concat p₂ hjoin).start = p₁.start := by
  have h1 := (p₁.concat p₂ hjoin).head?_eq_some_start
  have h2 : (p₁.concat p₂ hjoin).vertices.head? = some p₁.start := by
    unfold concat
    rw [head?_loopErase, head?_append_tail p₁.nonempty, p₁.head?_eq_some_start]
  exact Option.some.inj (h1.symm.trans h2)

theorem SimplePath.concat_finish [DecidableEq V] {G : Digraph V} (p₁ p₂ : SimplePath G)
    (hjoin : p₁.finish = p₂.start) : (p₁.concat p₂ hjoin).finish = p₂.finish := by
  have h1 := (p₁.concat p₂ hjoin).getLast?_eq_some_finish
  have hj : p₁.vertices.getLast p₁.nonempty = p₂.vertices.head p₂.nonempty := by
    rw [← p₁.finish_eq_getLast, ← p₂.start_eq_head]; exact hjoin
  have h2 : (p₁.concat p₂ hjoin).vertices.getLast? = some p₂.finish := by
    unfold concat
    rw [getLast?_loopErase, getLast?_append_tail p₁.nonempty p₂.nonempty hj,
      p₂.getLast?_eq_some_finish]
  exact Option.some.inj (h1.symm.trans h2)

theorem SimplePath.mem_pathArcs_concat [DecidableEq V] {G : Digraph V} (p₁ p₂ : SimplePath G)
    (hjoin : p₁.finish = p₂.start) {e : V × V}
    (he : e ∈ pathArcs (p₁.concat p₂ hjoin).vertices) :
    e ∈ pathArcs p₁.vertices ∨ e ∈ pathArcs p₂.vertices := by
  have hmem := mem_pathArcs_loopErase he
  have hj : p₁.vertices.getLast p₁.nonempty = p₂.vertices.head p₂.nonempty := by
    rw [← p₁.finish_eq_getLast, ← p₂.start_eq_head]; exact hjoin
  rwa [pathArcs_append_tail p₁.nonempty p₂.nonempty hj, List.mem_append] at hmem

/-- Induced weighted subdigraph `G[C]` on vertex finset `C` (carrier subtype `{ v // v ∈ C }`). -/
def WeightedDigraph.induced (G : WeightedDigraph V) (C : Finset V) :
    WeightedDigraph { v : V // v ∈ C } where
  digraph := ⟨fun u v ↦ G.digraph.Adj u.1 v.1⟩
  cap u v := G.cap u.1 v.1
  maxCap := G.maxCap
  loopless v := G.loopless v.1
  cap_pos_iff u v := G.cap_pos_iff u.1 v.1
  cap_le u v := G.cap_le u.1 v.1

@[simp]
theorem WeightedDigraph.induced_adj (G : WeightedDigraph V) (C : Finset V)
    (u v : { x : V // x ∈ C }) : (G.induced C).digraph.Adj u v ↔ G.digraph.Adj u.1 v.1 := by
  unfold induced; rfl

@[simp]
theorem WeightedDigraph.induced_cap (G : WeightedDigraph V) (C : Finset V)
    (u v : { x : V // x ∈ C }) : (G.induced C).cap u v = G.cap u.1 v.1 := by
  unfold induced; rfl

/-- Embed a simple path in `G[C]` into `G`. -/
def SimplePath.liftInduced {G : WeightedDigraph V} {C : Finset V}
    (p : SimplePath (G.induced C).digraph) : SimplePath G.digraph where
  vertices := p.vertices.map Subtype.val
  nodup := p.nodup.map Subtype.val_injective
  nonempty := fun h ↦ p.nonempty (List.map_eq_nil_iff.mp h)
  adj e he := by
    have hmap : ∀ l : List { x : V // x ∈ C },
        pathArcs (l.map Subtype.val) = (pathArcs l).map fun a ↦ (a.1.1, a.2.1) := by
      intro l
      induction l with
      | nil => rfl
      | cons x rest ih =>
        cases rest with
        | nil => rfl
        | cons y rest' =>
          change pathArcs (x.1 :: y.1 :: rest'.map Subtype.val) =
            (x.1, y.1) :: (pathArcs (y :: rest')).map fun a ↦ (a.1.1, a.2.1)
          rw [pathArcs_cons_cons, ← List.map_cons, ih]
    rw [hmap, List.mem_map] at he
    obtain ⟨a, ha, rfl⟩ := he
    exact (G.induced_adj C a.1 a.2).mp (p.adj a ha)

theorem SimplePath.liftInduced_start {G : WeightedDigraph V} {C : Finset V}
    (p : SimplePath (G.induced C).digraph) : p.liftInduced.start = p.start.1 := by
  rw [SimplePath.start_eq_head, SimplePath.start_eq_head]
  unfold liftInduced
  exact List.head_map _

theorem SimplePath.liftInduced_finish {G : WeightedDigraph V} {C : Finset V}
    (p : SimplePath (G.induced C).digraph) : p.liftInduced.finish = p.finish.1 := by
  rw [SimplePath.finish_eq_getLast, SimplePath.finish_eq_getLast]
  unfold liftInduced
  exact List.getLast_map _

theorem SimplePath.liftInduced_injective {G : WeightedDigraph V} {C : Finset V} :
    Function.Injective (SimplePath.liftInduced (G := G) (C := C)) := by
  intro p q hpq
  apply SimplePath.ext
  have hv : p.vertices.map Subtype.val = q.vertices.map Subtype.val :=
    congrArg SimplePath.vertices hpq
  exact List.map_injective_iff.mpr Subtype.val_injective hv

theorem SimplePath.mem_pathArcs_liftInduced {G : WeightedDigraph V} {C : Finset V}
    (p : SimplePath (G.induced C).digraph) (u v : V) :
    (u, v) ∈ pathArcs p.liftInduced.vertices ↔
      ∃ (hu : u ∈ C) (hv : v ∈ C), (⟨u, hu⟩, ⟨v, hv⟩) ∈ pathArcs p.vertices := by
  have hmap : ∀ l : List { x : V // x ∈ C },
      pathArcs (l.map Subtype.val) = (pathArcs l).map fun a ↦ (a.1.1, a.2.1) := by
    intro l
    induction l with
    | nil => rfl
    | cons x rest ih =>
      cases rest with
      | nil => rfl
      | cons y rest' =>
        change pathArcs (x.1 :: y.1 :: rest'.map Subtype.val) =
          (x.1, y.1) :: (pathArcs (y :: rest')).map fun a ↦ (a.1.1, a.2.1)
        rw [pathArcs_cons_cons, ← List.map_cons, ih]
  change (u, v) ∈ pathArcs (p.vertices.map Subtype.val) ↔ _
  rw [hmap, List.mem_map]
  constructor
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨ha, hb, hmem⟩
  · rintro ⟨hu, hv, hmem⟩
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), hmem, rfl⟩

/-- Every SCC `C ∈ [G \ B]` induces a strongly connected subdigraph `G[C]`. -/
theorem induced_stronglyConnected [Fintype V] {G : WeightedDigraph V} {B : Finset (V × V)}
    {C : Finset V} (hC : C ∈ sccs (deleteEdges G.digraph B)) :
    ∀ u v : { x : V // x ∈ C }, Relation.ReflTransGen (G.induced C).digraph.Adj u v := by
  intro u v
  have hsame : SameSCC (deleteEdges G.digraph B) u.1 v.1 := by
    have h1 := sccOf_eq_of_mem_sccs hC u.2
    exact (mem_sccOf_iff _ u.1 v.1).mp (by rw [h1]; exact v.2)
  obtain ⟨p, hhead, hlast, harcs⟩ := exists_list_of_reflTransGen hsame.reach
  have hallC : ∀ x ∈ p, x ∈ C := by
    intro x hx
    obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hx
    have hreach_ux : Relation.ReflTransGen (deleteEdges G.digraph B).Adj u.1 x := by
      have hp_pre : (pre ++ [x]).head? = some u.1 := by
        cases pre with
        | nil => simpa [hsplit] using hhead
        | cons a as => simpa [hsplit] using hhead
      have hp_last : (pre ++ [x]).getLast? = some x := by simp
      refine reflTransGen_of_pathArcs hp_pre hp_last fun e he ↦ harcs e ?_
      rw [hsplit]
      have hsub : ∀ l₁ l₂ : List V, e ∈ pathArcs l₁ → e ∈ pathArcs (l₁ ++ l₂) := by
        intro l₁ l₂ h
        induction l₁ with
        | nil => simp at h
        | cons a rest ih =>
          cases rest with
          | nil => simp at h
          | cons b rest' =>
            simp only [pathArcs_cons_cons, List.mem_cons] at h
            simp only [List.cons_append, pathArcs_cons_cons, List.mem_cons]
            rcases h with rfl | h'
            · exact Or.inl rfl
            · exact Or.inr (ih h')
      have : pre ++ x :: suf = (pre ++ [x]) ++ suf := by simp
      rw [this]
      exact hsub _ _ he
    have hreach_xv : Relation.ReflTransGen (deleteEdges G.digraph B).Adj x v.1 := by
      have hp_last : (x :: suf).getLast? = some v.1 := by
        have := List.getLast?_append_of_ne_nil pre (List.cons_ne_nil x suf)
        rw [← hsplit] at this
        exact this.symm.trans hlast
      refine reflTransGen_of_pathArcs rfl hp_last fun e he ↦ harcs e ?_
      rw [hsplit]
      have hsub : ∀ l₁ l₂ : List V, e ∈ pathArcs l₂ → e ∈ pathArcs (l₁ ++ l₂) := by
        intro l₁ l₂ h
        induction l₁ with
        | nil => exact h
        | cons a rest ih =>
          cases hrest : rest ++ l₂ with
          | nil =>
            have : l₂ = [] := (List.append_eq_nil_iff.mp hrest).2
            subst this; simp at h
          | cons b bs =>
            simp only [List.cons_append, hrest, pathArcs_cons_cons, List.mem_cons]
            exact Or.inr (hrest ▸ ih)
      exact hsub _ _ he
    have hsame_ux : SameSCC (deleteEdges G.digraph B) u.1 x :=
      (sameSCC_iff _ u.1 x).mpr ⟨hreach_ux, hreach_xv.trans hsame.reach_symm⟩
    have h1 := sccOf_eq_of_mem_sccs hC u.2
    rw [← h1, mem_sccOf_iff]
    exact hsame_ux
  let p' : List { x : V // x ∈ C } := p.pmap Subtype.mk hallC
  have hmap : p'.map Subtype.val = p := by
    simp only [p', List.map_pmap, List.pmap_eq_map, List.map_id']
  refine reflTransGen_of_pathArcs (p := p') ?_ ?_ ?_
  · cases p with
    | nil => simp at hhead
    | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      simp [p']
  · have hne : p ≠ [] := by intro h; simp [h] at hhead
    have hne' : p' ≠ [] := by
      intro h
      rw [h, List.map_nil] at hmap
      exact hne hmap.symm
    have hlast_map : (p'.map Subtype.val).getLast? = p'.getLast?.map Subtype.val :=
      List.getLast?_map
    rw [hmap, hlast, List.getLast?_eq_some_getLast hne'] at hlast_map
    simp only [Option.map_some, Option.some.injEq] at hlast_map
    rw [List.getLast?_eq_some_getLast hne']
    exact congrArg some (Subtype.ext hlast_map.symm)
  · intro e he
    have hmem_map : ∀ (l : List { x : V // x ∈ C }),
        e ∈ pathArcs l → (e.1.1, e.2.1) ∈ pathArcs (l.map Subtype.val) := by
      intro l hl
      induction l with
      | nil => simp at hl
      | cons x rest ih =>
        cases rest with
        | nil => simp at hl
        | cons y rest' =>
          simp only [pathArcs_cons_cons, List.mem_cons] at hl
          simp only [List.map_cons, pathArcs_cons_cons, List.mem_cons]
          rcases hl with rfl | h'
          · exact Or.inl rfl
          · exact Or.inr (ih h')
    have hmem : (e.1.1, e.2.1) ∈ pathArcs p := hmap ▸ hmem_map p' he
    exact ((deleteEdges_adj _ _ _ _).mp (harcs _ hmem)).1

end PathHelpers

/-! ### Lemma 2.1: Flow Expansion Implies Cut Expansion (`lemma:CutExpansion`) -/

section CutExpansion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: every edge-indicator sum of a routing over a cut bounds the routed demand across it. -/
private theorem demand_crossing_le_cut_mul_congestion {G : WeightedDigraph V}
    {R : Routing G.digraph} {D : Demand V} {γ : ℝ}
    (hroutes : R.Routes D) (hcong : R.HasCongestion G γ) (T : Finset V) :
    (∑ u ∈ T, ∑ v ∈ Tᶜ, D.val u v) ≤ γ * (G.outCutSize T : ℝ) := by
  classical
  have : Fintype (SimplePath G.digraph) := Fintype.ofFinite _
  have hroutes_sum : ∀ u v, (∑ p : SimplePath G.digraph,
      if p.start = u ∧ p.finish = v then R.val p else 0) = D.val u v := fun u v ↦ by
    have h := (Routing.routes_iff R D).mp hroutes u v
    rw [finsum_eq_sum_of_fintype] at h
    rw [← h]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> rfl
  have hcong_sum : ∀ u v, G.digraph.Adj u v →
      (∑ p : SimplePath G.digraph, if (u, v) ∈ pathArcs p.vertices then R.val p else 0) ≤
        γ * (G.cap u v : ℝ) := fun u v hadj ↦ by
    have h := (Routing.hasCongestion_iff G γ R).mp hcong u v hadj
    rw [finsum_eq_sum_of_fintype] at h
    refine le_trans (le_of_eq ?_) h
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> rfl
  have hstep1 : (∑ u ∈ T, ∑ v ∈ Tᶜ, D.val u v) =
      ∑ p : SimplePath G.digraph, if p.start ∈ T ∧ p.finish ∉ T then R.val p else 0 := by
    simp_rw [← hroutes_sum]
    have hinner : ∀ u ∈ T,
        (∑ v ∈ Tᶜ, ∑ p : SimplePath G.digraph,
            if p.start = u ∧ p.finish = v then R.val p else 0) =
        ∑ p : SimplePath G.digraph, if p.start = u ∧ p.finish ∉ T then R.val p else 0 := by
      intro u _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hpu : p.start = u
      · by_cases hpf : p.finish ∉ T
        · have hmem : p.finish ∈ Tᶜ := Finset.mem_compl.mpr hpf
          simp [hpu, hpf, hmem]
        · have hmem : p.finish ∉ Tᶜ := by simpa using hpf
          simp [hpu, hpf, hmem]
      · simp [hpu]
    calc ∑ u ∈ T, ∑ v ∈ Tᶜ,
            ∑ p : SimplePath G.digraph, (if p.start = u ∧ p.finish = v then R.val p else 0)
        = ∑ u ∈ T, ∑ p : SimplePath G.digraph,
            (if p.start = u ∧ p.finish ∉ T then R.val p else 0) :=
          Finset.sum_congr rfl hinner
      _ = ∑ p : SimplePath G.digraph, ∑ u ∈ T,
            (if p.start = u ∧ p.finish ∉ T then R.val p else 0) := Finset.sum_comm
      _ = ∑ p : SimplePath G.digraph, if p.start ∈ T ∧ p.finish ∉ T then R.val p else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hpf : p.finish ∉ T
          · by_cases hps : p.start ∈ T <;> simp [hpf, hps]
          · simp [hpf]
  have hstep2 : (∑ p : SimplePath G.digraph, if p.start ∈ T ∧ p.finish ∉ T then R.val p else 0) ≤
      ∑ e ∈ G.outEdges T,
        ∑ p : SimplePath G.digraph, if e ∈ pathArcs p.vertices then R.val p else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    split_ifs with hcross
    · obtain ⟨e, he, h1, h2⟩ := exists_mem_pathArcs_boundary (fun x ↦ x ∈ T)
        p.head?_eq_some_start p.getLast?_eq_some_finish hcross.1 hcross.2
      have heOut : e ∈ G.outEdges T := (G.mem_outEdges T e).mpr ⟨p.adj e he, h1, h2⟩
      have hle := Finset.single_le_sum
        (f := fun e' : V × V ↦ if e' ∈ pathArcs p.vertices then R.val p else 0)
        (fun e' _ ↦ by split_ifs <;> [exact R.nonneg p; exact le_rfl]) heOut
      simpa [he] using hle
    · exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact R.nonneg p; exact le_rfl]
  have hstep3 : (∑ e ∈ G.outEdges T,
      ∑ p : SimplePath G.digraph, if e ∈ pathArcs p.vertices then R.val p else 0) ≤
      γ * (G.outCutSize T : ℝ) := by
    rw [G.outCutSize_eq, G.edgeWeight_eq_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    exact hcong_sum e.1 e.2 ((G.mem_outEdges T e).mp he).1
  linarith

/-- **Lemma 2.1 (`lemma:CutExpansion`, `main.tex:279–286`) — Flow Expansion Implies Cut Expansion**:
If `E*` is `[G \ B]`-component-constrained `φ`-expanding in `G`, then for every SCC
`C ∈ [G \ B]` and every cut `(V \ T, T)` satisfying `vol_{E*}(C ∩ T) ≤ vol_{E*}(C) / 2`, we have
`φ · vol_{E*}(C ∩ T) ≤ min {δ_G(T), ρ_G(T)}`. -/
theorem flowExpansion_implies_cutExpansion {G : WeightedDigraph V} {E_star B : Finset (V × V)}
    {φ : ℝ} (hexp : IsFlowExpanding G E_star B φ)
    {C : Finset V} (hC : C ∈ sccs (deleteEdges G.digraph B))
    (T : Finset V) (hvol : (G.vol E_star (C ∩ T) : ℝ) ≤ (G.vol E_star C : ℝ) / 2) :
    φ * (G.vol E_star (C ∩ T) : ℝ) ≤ min (G.outCutSize T : ℝ) (G.inCutSize T : ℝ) := by
  have hphi : 0 < φ := hexp.phi_pos
  let A : Finset V := C ∩ T
  let B' : Finset V := C \ T
  have hdisj : Disjoint A B' := Finset.disjoint_left.mpr fun x hxA hxB ↦
    (Finset.mem_sdiff.mp hxB).2 (Finset.mem_inter.mp hxA).2
  have hunion : A ∪ B' = C := by
    ext x; simp only [A, B', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hsum_vol : (G.vol E_star A : ℝ) + (G.vol E_star B' : ℝ) = (G.vol E_star C : ℝ) := by
    have hnat : G.vol E_star A + G.vol E_star B' = G.vol E_star C := by
      rw [← G.vol_union_of_disjoint E_star hdisj, hunion]
    exact_mod_cast hnat
  have hAB : (G.vol E_star A : ℝ) ≤ (G.vol E_star B' : ℝ) := by linarith
  by_cases hB0 : G.vol E_star B' = 0
  · have hA0 : (G.vol E_star A : ℝ) = 0 := by
      have hnonneg : (0 : ℝ) ≤ (G.vol E_star A : ℝ) := Nat.cast_nonneg _
      have hB0r : (G.vol E_star B' : ℝ) = 0 := by exact_mod_cast hB0
      linarith
    rw [hA0, mul_zero]
    exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have hBpos : (0 : ℝ) < (G.vol E_star B' : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
    have hvol_eq : ∀ S : Finset V, (∑ v ∈ S, (G.deg E_star v : ℝ)) = (G.vol E_star S : ℝ) :=
      fun S ↦ by rw [G.vol_eq_sum, Nat.cast_sum]
    -- Out-cut bound: route demand from A ⊆ T to B' ⊆ Tᶜ
    let D_out : Demand V :=
      { val := fun u v ↦ if u ∈ A ∧ v ∈ B' then
            (G.deg E_star u : ℝ) * (G.deg E_star v : ℝ) / (G.vol E_star B' : ℝ)
          else 0
        nonneg := fun u v ↦ by split_ifs <;> positivity }
    have hcc_out : D_out.IsComponentConstrained G.digraph B := by
      rw [Demand.isComponentConstrained_iff]
      intro u v hnot
      change (if u ∈ A ∧ v ∈ B' then _ else 0) = 0
      split_ifs with huv
      · exfalso
        have huC : u ∈ C := (Finset.mem_inter.mp huv.1).1
        have hvC : v ∈ C := (Finset.mem_sdiff.mp huv.2).1
        have h1 := sccOf_eq_of_mem_sccs hC huC
        exact hnot ((mem_sccOf_iff _ u v).mp (by rw [h1]; exact hvC))
      · rfl
    have hresp_out : D_out.IsRespecting (fun v ↦ (G.deg E_star v : ℝ)) := by
      rw [Demand.isRespecting_iff]
      intro v
      by_cases hvA : v ∈ A
      · have hvB : v ∉ B' := Finset.disjoint_left.mp hdisj hvA
        have hsum : (∑ u : V, (D_out.val u v + D_out.val v u)) = (G.deg E_star v : ℝ) := by
          have h1 : ∀ u : V, D_out.val u v = 0 := fun u ↦ by simp [D_out, hvB]
          simp_rw [h1, zero_add]
          calc ∑ u : V, D_out.val v u
              = ∑ u ∈ B', (G.deg E_star v : ℝ) * (G.deg E_star u : ℝ) /
                  (G.vol E_star B' : ℝ) := by
                rw [← Finset.sum_filter]
                refine Finset.sum_congr (by ext x; simp [hvA]) fun _ _ ↦ rfl
            _ = (G.deg E_star v : ℝ) * (∑ u ∈ B', (G.deg E_star u : ℝ)) /
                  (G.vol E_star B' : ℝ) := by
                rw [← Finset.sum_div, ← Finset.mul_sum]
            _ = (G.deg E_star v : ℝ) := by
                rw [hvol_eq B', mul_div_cancel_right₀ _ (ne_of_gt hBpos)]
        linarith
      · by_cases hvB : v ∈ B'
        · have hsum : (∑ u : V, (D_out.val u v + D_out.val v u)) =
              (G.deg E_star v : ℝ) * ((G.vol E_star A : ℝ) / (G.vol E_star B' : ℝ)) := by
            have h2 : ∀ u : V, D_out.val v u = 0 := fun u ↦ by simp [D_out, hvA]
            simp_rw [h2, add_zero]
            calc ∑ u : V, D_out.val u v
                = ∑ u ∈ A, (G.deg E_star u : ℝ) * (G.deg E_star v : ℝ) /
                    (G.vol E_star B' : ℝ) := by
                  rw [← Finset.sum_filter]
                  refine Finset.sum_congr (by ext x; simp [hvB]) fun _ _ ↦ rfl
              _ = (G.deg E_star v : ℝ) * ((∑ u ∈ A, (G.deg E_star u : ℝ)) /
                    (G.vol E_star B' : ℝ)) := by
                  rw [← Finset.sum_div, ← Finset.sum_mul]
                  ring
              _ = (G.deg E_star v : ℝ) * ((G.vol E_star A : ℝ) / (G.vol E_star B' : ℝ)) := by
                  rw [hvol_eq A]
          rw [hsum]
          have hrat : (G.vol E_star A : ℝ) / (G.vol E_star B' : ℝ) ≤ 1 :=
            (div_le_one hBpos).mpr hAB
          calc (G.deg E_star v : ℝ) * ((G.vol E_star A : ℝ) / (G.vol E_star B' : ℝ))
              ≤ (G.deg E_star v : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hrat (Nat.cast_nonneg _)
            _ = (G.deg E_star v : ℝ) := mul_one _
        · have h0 : ∀ u : V, D_out.val u v + D_out.val v u = 0 := fun u ↦ by
            simp [D_out, hvA, hvB]
          simp [h0]
    obtain ⟨R_out, hR_out, hC_out⟩ := (canRoute_iff _ _ _).mp (hexp.canRoute hcc_out hresp_out)
    have hcross_out := demand_crossing_le_cut_mul_congestion hR_out hC_out T
    have hdem_out : (∑ u ∈ T, ∑ v ∈ Tᶜ, D_out.val u v) = (G.vol E_star A : ℝ) := by
      have hAT : A ⊆ T := Finset.inter_subset_right
      have hBT : B' ⊆ Tᶜ := fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
      calc ∑ u ∈ T, ∑ v ∈ Tᶜ, D_out.val u v
          = ∑ u ∈ A, ∑ v ∈ Tᶜ, D_out.val u v := by
            symm; refine Finset.sum_subset hAT fun u _ huA ↦ ?_
            exact Finset.sum_eq_zero fun v _ ↦ by simp [D_out, huA]
        _ = ∑ u ∈ A, ∑ v ∈ B', D_out.val u v := by
            refine Finset.sum_congr rfl fun u huA ↦ ?_
            symm; refine Finset.sum_subset hBT fun v _ hvB ↦ ?_
            simp [D_out, hvB]
        _ = ∑ u ∈ A, ∑ v ∈ B',
              (G.deg E_star u : ℝ) * (G.deg E_star v : ℝ) / (G.vol E_star B' : ℝ) := by
            refine Finset.sum_congr rfl fun u huA ↦ Finset.sum_congr rfl fun v hvB ↦ ?_
            simp [D_out, huA, hvB]
        _ = (∑ u ∈ A, (G.deg E_star u : ℝ)) * (∑ v ∈ B', (G.deg E_star v : ℝ)) /
              (G.vol E_star B' : ℝ) := by
            simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = (G.vol E_star A : ℝ) := by
            rw [hvol_eq A, hvol_eq B', mul_div_cancel_right₀ _ (ne_of_gt hBpos)]
    have hdelta : φ * (G.vol E_star A : ℝ) ≤ (G.outCutSize T : ℝ) := by
      rw [hdem_out] at hcross_out
      have := mul_le_mul_of_nonneg_left hcross_out (le_of_lt hphi)
      field_simp at this
      linarith
    -- In-cut bound: route transposed demand from B' ⊆ Tᶜ to A ⊆ T
    let D_in : Demand V :=
      { val := fun u v ↦ D_out.val v u
        nonneg := fun u v ↦ D_out.nonneg v u }
    have hcc_in : D_in.IsComponentConstrained G.digraph B := by
      rw [Demand.isComponentConstrained_iff]
      intro u v hnot
      exact (Demand.isComponentConstrained_iff _ _ _).mp hcc_out v u fun hs ↦ hnot (sameSCC_symm hs)
    have hresp_in : D_in.IsRespecting (fun v ↦ (G.deg E_star v : ℝ)) := by
      rw [Demand.isRespecting_iff]
      intro v
      have := (Demand.isRespecting_iff _ _).mp hresp_out v
      simpa [D_in, add_comm] using this
    obtain ⟨R_in, hR_in, hC_in⟩ := (canRoute_iff _ _ _).mp (hexp.canRoute hcc_in hresp_in)
    have hcross_in := demand_crossing_le_cut_mul_congestion hR_in hC_in Tᶜ
    rw [← G.inCutSize_eq_outCutSize_compl T, compl_compl] at hcross_in
    have hdem_in : (∑ u ∈ Tᶜ, ∑ v ∈ T, D_in.val u v) = (G.vol E_star A : ℝ) := by
      rw [Finset.sum_comm]
      exact hdem_out
    have hrho : φ * (G.vol E_star A : ℝ) ≤ (G.inCutSize T : ℝ) := by
      rw [hdem_in] at hcross_in
      have := mul_le_mul_of_nonneg_left hcross_in (le_of_lt hphi)
      field_simp at this
      linarith
    exact le_min hdelta hrho

end CutExpansion

/-! ### Directed Cut-Expansion, Product Demand, LP Duality, and Region Growing -/

section DirectedLeightonRao

/-- Directed `ψ`-cut-expansion on a weighted digraph `H` with vertex weights `d : U → ℝ`. -/
structure IsCutExpanding {U : Type*} [Fintype U] [DecidableEq U] (H : WeightedDigraph U)
    (d : U → ℝ) (ψ : ℝ) : Prop where
  /-- Expansion parameter is strictly positive. -/
  psi_pos : 0 < ψ
  /-- Vertex weights are nonnegative. -/
  weight_nonneg : ∀ u, 0 ≤ d u
  /-- Every cut side of at most half the total weight expands by factor `ψ`. -/
  cut_ge : ∀ S : Finset U, (∑ u ∈ S, d u) ≤ (∑ u : U, d u) / 2 →
    ψ * (∑ u ∈ S, d u) ≤ min (H.outCutSize S : ℝ) (H.inCutSize S : ℝ)

/-- The `d`-weighted product demand `D_prod(u, v) = d(u) · d(v) / d(U)` on `U`. -/
noncomputable def productDemand {U : Type*} [Fintype U] (d : U → ℝ) (hd : ∀ u, 0 ≤ d u) :
    Demand U where
  val u v := if 0 < ∑ w : U, d w then d u * d v / ∑ w : U, d w else 0
  nonneg u v := by
    split_ifs with h
    · exact div_nonneg (mul_nonneg (hd u) (hd v)) (le_of_lt h)
    · exact le_rfl

/-- Evaluation formula for `productDemand`. -/
theorem productDemand_val {U : Type*} [Fintype U] (d : U → ℝ) (hd : ∀ u, 0 ≤ d u) (u v : U) :
    (productDemand d hd).val u v =
      if 0 < ∑ w : U, d w then d u * d v / ∑ w : U, d w else 0 := by
  unfold productDemand; rfl

/-- Total edge-length along a vertex list `p` with respect to edge weights `ℓ`. -/
def pathLength {U : Type*} (ℓ : U → U → ℝ) (p : List U) : ℝ :=
  ((pathArcs p).map fun e ↦ ℓ e.1 e.2).sum

/-- Formula for `pathLength` as a list sum. -/
theorem pathLength_eq_sum {U : Type*} (ℓ : U → U → ℝ) (p : List U) :
    pathLength ℓ p = ((pathArcs p).map fun e ↦ ℓ e.1 e.2).sum := by
  unfold pathLength; rfl

/-- Path length is nonnegative for nonnegative edge weights. -/
theorem pathLength_nonneg {U : Type*} {ℓ : U → U → ℝ} (hℓ : ∀ u v, 0 ≤ ℓ u v)
    (p : List U) : 0 ≤ pathLength ℓ p := by
  unfold pathLength
  exact List.sum_nonneg fun x hx ↦ by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact hℓ e.1 e.2

/-- Path length of a trivial single-vertex path is `0`. -/
theorem pathLength_singleton {U : Type*} (ℓ : U → U → ℝ) (u : U) :
    pathLength ℓ [u] = 0 := by
  simp [pathLength]

/-- Monotonicity of path length under arc subset on duplicate-free paths. -/
theorem pathLength_le_of_subset {U : Type*} {ℓ : U → U → ℝ}
    (hℓ : ∀ u v, 0 ≤ ℓ u v) {p q : List U} (hp : p.Nodup)
    (hsub : ∀ e ∈ pathArcs p, e ∈ pathArcs q) :
    pathLength ℓ p ≤ pathLength ℓ q := by
  classical
  unfold pathLength
  have hnodup : (pathArcs p).Nodup := nodup_pathArcs hp
  calc ((pathArcs p).map fun e ↦ ℓ e.1 e.2).sum
      = ∑ e ∈ (pathArcs p).toFinset, ℓ e.1 e.2 := (List.sum_toFinset _ hnodup).symm
    _ ≤ ∑ e ∈ (pathArcs q).toFinset, ℓ e.1 e.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ ↦ hℓ e.1 e.2
        intro e he
        exact List.mem_toFinset.mpr (hsub e (List.mem_toFinset.mp he))
    _ ≤ ((pathArcs q).map fun e ↦ ℓ e.1 e.2).sum := by
        clear hsub hnodup hp p
        induction pathArcs q with
        | nil => simp
        | cons a as ih =>
          simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
          by_cases ha : a ∈ as.toFinset
          · rw [Finset.insert_eq_of_mem ha]
            linarith [hℓ a.1 a.2]
          · rw [Finset.sum_insert ha]
            linarith

/-- Appending one arc adds its edge weight to `pathLength`. -/
theorem pathLength_append_singleton {U : Type*} (ℓ : U → U → ℝ) {p : List U} {x y : U}
    (hp : p ≠ []) (hlast : p.getLast? = some x) :
    pathLength ℓ (p ++ [y]) = pathLength ℓ p + ℓ x y := by
  unfold pathLength
  rw [Cslib.Algorithms.Lean.MaxFlow.pathArcs_append_singleton hp hlast, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]

/-- Loop-erased concatenation has length at most the sum of lengths. -/
theorem pathLength_concat_le {U : Type*} [DecidableEq U] {G : Digraph U}
    {ℓ : U → U → ℝ} (hℓ : ∀ u v, 0 ≤ ℓ u v) (p₁ p₂ : SimplePath G)
    (hjoin : p₁.finish = p₂.start) :
    pathLength ℓ (p₁.concat p₂ hjoin).vertices ≤
      pathLength ℓ p₁.vertices + pathLength ℓ p₂.vertices := by
  have hsub : ∀ e ∈ pathArcs (p₁.concat p₂ hjoin).vertices,
      e ∈ pathArcs (p₁.vertices ++ p₂.vertices.tail) := fun e he ↦ mem_pathArcs_loopErase he
  have hj : p₁.vertices.getLast p₁.nonempty = p₂.vertices.head p₂.nonempty := by
    rw [← p₁.finish_eq_getLast, ← p₂.start_eq_head]; exact hjoin
  calc pathLength ℓ (p₁.concat p₂ hjoin).vertices
      ≤ pathLength ℓ (p₁.vertices ++ p₂.vertices.tail) :=
        pathLength_le_of_subset hℓ (p₁.concat p₂ hjoin).nodup hsub
    _ = pathLength ℓ p₁.vertices + pathLength ℓ p₂.vertices := by
        unfold pathLength
        rw [pathArcs_append_tail p₁.nonempty p₂.nonempty hj, List.map_append, List.sum_append]

private noncomputable def simplePathsBetween {U : Type*} [Fintype U] [DecidableEq U]
    (H : WeightedDigraph U) (u v : U) : Finset (SimplePath H.digraph) := by
  classical
  have : Fintype (SimplePath H.digraph) := Fintype.ofFinite _
  exact Finset.univ.filter fun p ↦ p.start = u ∧ p.finish = v

private theorem mem_simplePathsBetween {U : Type*} [Fintype U] [DecidableEq U]
    (H : WeightedDigraph U) (u v : U) (p : SimplePath H.digraph) :
    p ∈ simplePathsBetween H u v ↔ p.start = u ∧ p.finish = v := by
  classical
  simp [simplePathsBetween]

private theorem simplePathsBetween_nonempty {U : Type*} [Fintype U] [DecidableEq U]
    (H : WeightedDigraph U) (hsc : ∀ u v, Relation.ReflTransGen H.digraph.Adj u v) (u v : U) :
    (simplePathsBetween H u v).Nonempty := by
  obtain ⟨l, hnodup, hhead, hlast, harcs⟩ := exists_nodup_list_of_reflTransGen (hsc u v)
  have hlne : l ≠ [] := by intro h; simp [h] at hhead
  let p : SimplePath H.digraph := ⟨l, hnodup, hlne, harcs⟩
  have hps : p.start = u := Option.some.inj (p.head?_eq_some_start.symm.trans hhead)
  have hpf : p.finish = v := Option.some.inj (p.getLast?_eq_some_finish.symm.trans hlast)
  exact ⟨p, (mem_simplePathsBetween H u v p).mpr ⟨hps, hpf⟩⟩

/-- Shortest-path distance `dist_ℓ(u, v)` in a strongly connected digraph `H`. -/
noncomputable def shortestDist {U : Type*} [Fintype U] [DecidableEq U]
    (H : WeightedDigraph U) (hsc : ∀ u v, Relation.ReflTransGen H.digraph.Adj u v)
    (ℓ : U → U → ℝ) (u v : U) : ℝ :=
  (simplePathsBetween H u v).inf' (simplePathsBetween_nonempty H hsc u v)
    fun p ↦ pathLength ℓ p.vertices

/-- Shortest-path distance is bounded by any simple path's length. -/
theorem shortestDist_le {U : Type*} [Fintype U] [DecidableEq U]
    (H : WeightedDigraph U) (hsc : ∀ u v, Relation.ReflTransGen H.digraph.Adj u v)
    (ℓ : U → U → ℝ) (p : SimplePath H.digraph) :
    shortestDist H hsc ℓ p.start p.finish ≤ pathLength ℓ p.vertices :=
  Finset.inf'_le (f := fun q : SimplePath H.digraph ↦ pathLength ℓ q.vertices)
    ((mem_simplePathsBetween H p.start p.finish p).mpr ⟨rfl, rfl⟩)

/-- Shortest-path distance is attained by a simple path. -/
theorem exists_shortestDist_path {U : Type*} [Fintype U] [DecidableEq U]
    (H : WeightedDigraph U) (hsc : ∀ u v, Relation.ReflTransGen H.digraph.Adj u v)
    (ℓ : U → U → ℝ) (u v : U) :
    ∃ p : SimplePath H.digraph, p.start = u ∧ p.finish = v ∧
      pathLength ℓ p.vertices = shortestDist H hsc ℓ u v := by
  obtain ⟨p, hp, hEq⟩ := Finset.exists_mem_eq_inf' (simplePathsBetween_nonempty H hsc u v)
    (fun p : SimplePath H.digraph ↦ pathLength ℓ p.vertices)
  obtain ⟨hps, hpf⟩ := (mem_simplePathsBetween H u v p).mp hp
  exact ⟨p, hps, hpf, hEq.symm⟩

/-- Shortest-path distance is nonnegative. -/
theorem shortestDist_nonneg {U : Type*} [Fintype U] [DecidableEq U]
    (H : WeightedDigraph U) (hsc : ∀ u v, Relation.ReflTransGen H.digraph.Adj u v)
    {ℓ : U → U → ℝ} (hℓ : ∀ u v, 0 ≤ ℓ u v) (u v : U) :
    0 ≤ shortestDist H hsc ℓ u v := by
  obtain ⟨p, _, _, hEq⟩ := exists_shortestDist_path H hsc ℓ u v
  rw [← hEq]
  exact pathLength_nonneg hℓ p.vertices

/-- Shortest-path distance from a vertex to itself is `0`. -/
theorem shortestDist_self {U : Type*} [Fintype U] [DecidableEq U]
    (H : WeightedDigraph U) (hsc : ∀ u v, Relation.ReflTransGen H.digraph.Adj u v)
    {ℓ : U → U → ℝ} (hℓ : ∀ u v, 0 ≤ ℓ u v) (u : U) :
    shortestDist H hsc ℓ u u = 0 := by
  apply le_antisymm
  · have h := shortestDist_le H hsc ℓ (SimplePath.trivial H.digraph u)
    simpa [pathLength_singleton] using h
  · exact shortestDist_nonneg H hsc hℓ u u

/-- Triangle inequality for shortest-path distance. -/
theorem shortestDist_triangle {U : Type*} [Fintype U] [DecidableEq U]
    (H : WeightedDigraph U) (hsc : ∀ u v, Relation.ReflTransGen H.digraph.Adj u v)
    {ℓ : U → U → ℝ} (hℓ : ∀ u v, 0 ≤ ℓ u v) (u v w : U) :
    shortestDist H hsc ℓ u w ≤ shortestDist H hsc ℓ u v + shortestDist H hsc ℓ v w := by
  obtain ⟨p₁, hs₁, hf₁, hl₁⟩ := exists_shortestDist_path H hsc ℓ u v
  obtain ⟨p₂, hs₂, hf₂, hl₂⟩ := exists_shortestDist_path H hsc ℓ v w
  have hjoin : p₁.finish = p₂.start := hf₁.trans hs₂.symm
  let q := p₁.concat p₂ hjoin
  have hqs : q.start = u := (p₁.concat_start p₂ hjoin).trans hs₁
  have hqf : q.finish = w := (p₁.concat_finish p₂ hjoin).trans hf₂
  calc shortestDist H hsc ℓ u w
      ≤ pathLength ℓ q.vertices := by rw [← hqs, ← hqf]; exact shortestDist_le H hsc ℓ q
    _ ≤ pathLength ℓ p₁.vertices + pathLength ℓ p₂.vertices :=
        pathLength_concat_le hℓ p₁ p₂ hjoin
    _ = shortestDist H hsc ℓ u v + shortestDist H hsc ℓ v w := by rw [hl₁, hl₂]

/-- Shortest-path distance across an arc is at most the arc length. -/
theorem shortestDist_le_edge {U : Type*} [Fintype U] [DecidableEq U]
    (H : WeightedDigraph U) (hsc : ∀ u v, Relation.ReflTransGen H.digraph.Adj u v)
    {x y : U} (hxy : H.digraph.Adj x y) (ℓ : U → U → ℝ) :
    shortestDist H hsc ℓ x y ≤ ℓ x y := by
  have hne : x ≠ y := H.ne_of_adj hxy
  let p : SimplePath H.digraph :=
    { vertices := [x, y]
      nodup := by simp [hne]
      nonempty := List.cons_ne_nil _ _
      adj := fun e he ↦ by simp only [pathArcs_cons_cons, pathArcs_singleton,
        List.mem_singleton] at he; rwa [he] }
  have h := shortestDist_le H hsc ℓ p
  have hps : p.start = x := by rw [SimplePath.start_eq_head]; rfl
  have hpf : p.finish = y := by rw [SimplePath.finish_eq_getLast]; rfl
  have hlen : pathLength ℓ p.vertices = ℓ x y := by simp [p, pathLength]
  rwa [hps, hpf, hlen] at h

/-- **LP Duality via `CslibFrontier` Farkas Lemma**: if demand `D` cannot be routed in strongly
connected `H` with congestion `γ`, then there exist nonnegative edge lengths `ℓ` whose shortest-path
weighted demand exceeds `γ` times the total edge length volume `∑_e c(e) ℓ(e)`. -/
theorem exists_metric_of_not_canRoute {U : Type*} [Fintype U] [DecidableEq U]
    (H : WeightedDigraph U) (hsc : ∀ u v, Relation.ReflTransGen H.digraph.Adj u v)
    (D : Demand U) (γ : ℝ) (hnot : ¬ CanRoute H D γ) :
    ∃ ℓ : U → U → ℝ, (∀ u v, 0 ≤ ℓ u v) ∧
      γ * (∑ e ∈ H.edgeFinset, (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) <
        ∑ u : U, ∑ v : U, D.val u v * shortestDist H hsc ℓ u v := by
  classical
  have : Fintype (SimplePath H.digraph) := Fintype.ofFinite _
  -- Linear system A * x = b, x ≥ 0:
  -- rows ι = (U × U) ⊕ { e // e ∈ H.edgeFinset }
  -- cols κ = SimplePath H.digraph ⊕ { e // e ∈ H.edgeFinset } (path flows + edge slacks)
  let EdgeT := { e : U × U // e ∈ H.edgeFinset }
  let A : Matrix ((U × U) ⊕ EdgeT) (SimplePath H.digraph ⊕ EdgeT) ℝ := fun r c ↦
    match r, c with
    | Sum.inl uv, Sum.inl p => if p.start = uv.1 ∧ p.finish = uv.2 then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr e, Sum.inl p => if e.1 ∈ pathArcs p.vertices then 1 else 0
    | Sum.inr e₁, Sum.inr e₂ => if e₁ = e₂ then 1 else 0
  let b : ((U × U) ⊕ EdgeT) → ℝ := fun r ↦
    match r with
    | Sum.inl uv => D.val uv.1 uv.2
    | Sum.inr e => γ * (H.cap e.1.1 e.1.2 : ℝ)
  have hnoSol : ¬ ∃ x : SimplePath H.digraph ⊕ EdgeT → ℝ, 0 ≤ x ∧ A *ᵥ x = b := by
    rintro ⟨x, hx0, hAx⟩
    apply hnot
    rw [canRoute_iff]
    refine ⟨⟨fun p ↦ x (Sum.inl p), fun p ↦ hx0 (Sum.inl p)⟩, ?_, ?_⟩
    · rw [Routing.routes_iff]
      intro u v
      rw [finsum_eq_sum_of_fintype]
      have hrow := congrFun hAx (Sum.inl (u, v))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, zero_mul,
        Finset.sum_const_zero, add_zero, ite_mul, one_mul] at hrow
      rw [← hrow]
      exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> rfl
    · rw [Routing.hasCongestion_iff]
      intro u v hadj
      rw [finsum_eq_sum_of_fintype]
      let e : EdgeT := ⟨(u, v), (H.mem_edgeFinset (u, v)).mpr hadj⟩
      have hrow := congrFun hAx (Sum.inr e)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hrow
      have hslack : 0 ≤ x (Sum.inr e) := hx0 (Sum.inr e)
      have hsum : (∑ p : SimplePath H.digraph,
          if (u, v) ∈ pathArcs p.vertices then x (Sum.inl p) else 0) + x (Sum.inr e) =
          γ * (H.cap u v : ℝ) := hrow
      have hconv : (∑ p : SimplePath H.digraph,
          @ite ℝ ((u, v) ∈ pathArcs p.vertices) (Classical.propDecidable _)
            (x (Sum.inl p)) 0) =
          ∑ p : SimplePath H.digraph,
            if (u, v) ∈ pathArcs p.vertices then x (Sum.inl p) else 0 := by
        refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> rfl
      linarith
  obtain ⟨y, hyA, hyb⟩ := (Matrix.not_exists_nonneg_mulVec_eq_iff A b).mp hnoSol
  -- Extract ℓ(u, v) = y(inr ⟨(u, v), _⟩) if (u, v) ∈ E(H), else 0
  let ℓ : U → U → ℝ := fun u v ↦
    if h : (u, v) ∈ H.edgeFinset then y (Sum.inr ⟨(u, v), h⟩) else 0
  have hℓ0 : ∀ u v, 0 ≤ ℓ u v := by
    intro u v
    dsimp only [ℓ]
    split_ifs with h
    · have hc := hyA (Sum.inr ⟨(u, v), h⟩)
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, mul_zero,
        Finset.sum_const_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hc
      exact hc
    · exact le_rfl
  have halpha_le : ∀ u v, -y (Sum.inl (u, v)) ≤ shortestDist H hsc ℓ u v := by
    intro u v
    obtain ⟨p, hps, hpf, hplen⟩ := exists_shortestDist_path H hsc ℓ u v
    rw [← hplen]
    have hc := hyA (Sum.inl p)
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, mul_ite, mul_one, mul_zero] at hc
    have h1 : (∑ uv : U × U, if p.start = uv.1 ∧ p.finish = uv.2 then y (Sum.inl uv) else 0) =
        y (Sum.inl (u, v)) := by
      have : (∑ uv : U × U, if uv = (u, v) then y (Sum.inl uv) else 0) = y (Sum.inl (u, v)) := by
        simp
      rw [← this]
      refine Finset.sum_congr rfl fun uv _ ↦ ?_
      have hiff : (p.start = uv.1 ∧ p.finish = uv.2) ↔ uv = (u, v) := by
        rw [hps, hpf, Prod.ext_iff]; tauto
      simp [hiff]
    have h2 : (∑ e : EdgeT, if e.1 ∈ pathArcs p.vertices then y (Sum.inr e) else 0) =
        pathLength ℓ p.vertices := by
      have hnodup : (pathArcs p.vertices).Nodup := nodup_pathArcs p.nodup
      unfold pathLength
      rw [← List.sum_toFinset _ hnodup]
      calc ∑ e : EdgeT, (if e.1 ∈ pathArcs p.vertices then y (Sum.inr e) else 0)
          = ∑ e ∈ H.edgeFinset.attach,
              (if e.1 ∈ pathArcs p.vertices then y (Sum.inr e) else 0) := rfl
        _ = ∑ e ∈ H.edgeFinset, if e ∈ pathArcs p.vertices then ℓ e.1 e.2 else 0 := by
            rw [← Finset.sum_attach H.edgeFinset]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            have he_adj : H.digraph.Adj e.1.1 e.1.2 := (H.mem_edgeFinset e.1).mp e.2
            simp [ℓ, he_adj]
        _ = ∑ e ∈ (pathArcs p.vertices).toFinset, ℓ e.1 e.2 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext e
            simp only [Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
            intro he
            exact (H.mem_edgeFinset e).mpr (p.adj e he)
    rw [h1, h2] at hc
    simp only [Pi.zero_apply] at hc
    linarith
  refine ⟨ℓ, hℓ0, ?_⟩
  simp only [dotProduct, Fintype.sum_sum_type, b] at hyb
  have hsumE : (∑ e : EdgeT, y (Sum.inr e) * (γ * (H.cap e.1.1 e.1.2 : ℝ))) =
      γ * (∑ e ∈ H.edgeFinset, (H.cap e.1 e.2 : ℝ) * ℓ e.1 e.2) := by
    rw [Finset.mul_sum, ← Finset.sum_attach H.edgeFinset]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [ℓ, e.2, ↓reduceDIte]
    ring
  have hsumD : (∑ uv : U × U, (-y (Sum.inl uv)) * D.val uv.1 uv.2) ≤
      ∑ u : U, ∑ v : U, D.val u v * shortestDist H hsc ℓ u v := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    rw [mul_comm (D.val u v)]
    exact mul_le_mul_of_nonneg_right (halpha_le u v) (D.nonneg u v)
  have hneg : -(∑ uv : U × U, y (Sum.inl uv) * D.val uv.1 uv.2) =
      ∑ uv : U × U, (-y (Sum.inl uv)) * D.val uv.1 uv.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun uv _ ↦ by ring
  linarith


end DirectedLeightonRao

end Papers.arxiv_2512_05300
