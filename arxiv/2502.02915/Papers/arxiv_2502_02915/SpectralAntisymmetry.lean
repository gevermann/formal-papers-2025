module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Bipartite
public import Papers.arxiv_2502_02915.TraceFormula

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.TFAE
import TauCeti.Combinatorics.Graph.Serre.Path.Basic
import TauCeti.Combinatorics.Quiver.Symmetric
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Spectral Antisymmetry of Twisted Graph Adjacency and Half-Sum Reduction

Formalizes `γ_T ∈ M_2(E^c(T))` (`canonicalElem`), `coTreeSupport`, `L:bipartite`,
`L:max_bipartite`, `L:parity`, `L:antisymmetry`, `T:red_anti`, the hyperplane partition lemma,
and a bowtie counterexample to the literal one-way partition condition in `T:red_anti`.

## Source correspondence

Source file: `CountingEuerian.tex`, Section 6.1 (lines 637–720):
* Lines 640–642 & 657: `canonicalElem`, `coTreeSupport`.
* `\label{T:red_anti}` (lines 648–655): `ec_eq_trace_half_sum_edge`,
  `ec_eq_trace_half_sum_vertex`, `counterexample_red_anti_oneWay_partition`.
* `\label{L:bipartite}` & `\label{L:max_bipartite}` (lines 659–677):
  `tfae_canonicalElem_bipartite`, `isBipartite_deleteEdges_coTreeSupport_canonicalElem`,
  `le_deleteEdges_coTreeSupport_of_isBipartite`, `isBipartite_deleteEdges_coTree_iff`.
* `\label{L:parity}` & `\label{L:antisymmetry}` (lines 679–700):
  `even_card_coTreeSupport_canonicalElem_iff`, `sigmaZModTwo_canonicalElem`,
  `roots_charpoly_twistedEdgeAdjZModTwo_add_canonicalElem`,
  `roots_charpoly_twistedVertexAdjZModTwo_add_canonicalElem`,
  `trace_pow_twistedEdgeAdjZModTwo_add_canonicalElem`,
  `trace_pow_twistedVertexAdjZModTwo_add_canonicalElem`.
* Unlabelled partition lemma (lines 714–719): `partition_coTree_of_mem_support`.

## Formalization Notes

In `arXiv:2502.02915` (`2026-08-19`), Section 6.1, Theorem 6.2 (`\label{T:red_anti}`, lines
648–655), the partition condition `"if γ ∈ S₁, then γ + γ_T ∈ S₂"` is stated one-sidedly. On
the connected simple non-bipartite Eulerian bowtie graph (`5` vertices, `6` edges, `g = 2`),
`counterexample_red_anti_oneWay_partition` shows that `|S₁| = 1`, `|S₂| = 3` satisfies the
one-sided condition yet falsifies both formulas for both `W_{1,γ}` and `A_γ`. Strengthening to
`∀ γ, γ ∈ S₁ ↔ γ + γ_T ∈ S₂` (matching `"and vice versa"` on line 704) restores both formulas.
-/

public section

namespace Papers.arxiv_2502_02915

open Complex Finset Matrix Polynomial TauCeti TauCeti.SerreGraph

/-- Scoped classical decidable equality on `edgeSubmodChain Γ S`. -/
noncomputable scoped instance instDecidableEqEdgeSubmodChain (Γ : SerreGraph) [DecidableEq Γ.E]
    (S : Set Γ.Edge) : DecidableEq (edgeSubmodChain Γ S) := Classical.decEq _

private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
private theorem toGraph_isLink_of_dart (Γ : SerreGraph) (d : Γ.E) :
    Γ.toGraph.IsLink (Γ.edge d) (Γ.src d) (Γ.tgt d) :=
  Γ.toGraph_isLink_edge (⟨d, rfl, rfl⟩ : @Quiver.Hom Γ.V Γ.toQuiver (Γ.src d) (Γ.tgt d))

/-! ### Canonical Element `γ_T` and Co-Tree Support `supp(γ)` -/

section CanonicalElem
variable (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge] (T : Γ.SpanningTree)

/-- Canonical element `γ_T ∈ M_2(E^c(T))`: `1` on even-length tree-path co-tree edges, else `0`. -/
noncomputable def canonicalElem : edgeSubmodChain Γ (coTreeEdges Γ T) :=
  (edgeSubmodChainEquivFun Γ (coTreeEdges Γ T)).symm fun q =>
    if Even (T.path (Γ.src (edgeRep Γ q.1)) (Γ.tgt (edgeRep Γ q.1))).length then 1 else 0

/-- Unfolding characterization of `canonicalElem`. -/
theorem canonicalElem_def : canonicalElem Γ T =
    (edgeSubmodChainEquivFun Γ (coTreeEdges Γ T)).symm fun q =>
      if Even (T.path (Γ.src (edgeRep Γ q.1)) (Γ.tgt (edgeRep Γ q.1))).length then 1 else 0 := (rfl)

/-- Co-tree coordinate formula for `canonicalElem Γ T`. -/
@[simp] theorem chain₁ZModTwoEquivEdge_canonicalElem_coTree (q : ↥(coTreeEdges Γ T)) :
    chain₁ZModTwoEquivEdge Γ (canonicalElem Γ T).1 q.1 =
      if Even (T.path (Γ.src (edgeRep Γ q.1)) (Γ.tgt (edgeRep Γ q.1))).length then 1 else 0 := by
  rw [← edgeSubmodChainEquivFun_apply Γ (coTreeEdges Γ T) (canonicalElem Γ T) q,
    canonicalElem_def, LinearEquiv.apply_symm_apply]

/-- Dart-representative-independent coordinate formula for `canonicalElem Γ T` on any dart `d`. -/
@[simp] theorem chain₁ZModTwoEquivEdge_canonicalElem_edge (d : Γ.E) :
    chain₁ZModTwoEquivEdge Γ (canonicalElem Γ T).1 (Γ.edge d) =
      if Even (T.path (Γ.src d) (Γ.tgt d)).length then 1 else 0 := by
  by_cases hd : d ∈ T.darts
  · rw [(mem_edgeSubmodChain_iff Γ (coTreeEdges Γ T) (canonicalElem Γ T).1).mp
      (canonicalElem Γ T).2 (Γ.edge d) (by simp [hd]), T.path_src_tgt hd]; simp [Quiver.Hom.toPath]
  · have hco := chain₁ZModTwoEquivEdge_canonicalElem_coTree Γ T
      ⟨Γ.edge d, (mem_coTreeEdges_edge_iff Γ T d).mpr hd⟩
    change chain₁ZModTwoEquivEdge Γ (canonicalElem Γ T).1 (Γ.edge d) = _ at hco; rw [hco]
    rcases (Γ.edge_eq_iff (edgeRep Γ (Γ.edge d)) d).mp (edge_edgeRep Γ (Γ.edge d)) with h | h
    · rw [h]
    · rw [h, Γ.src_rev, Γ.tgt_rev, ← T.reverse_path (Γ.src d) (Γ.tgt d), Quiver.Path.length_reverse]

/-- Co-tree dart coordinate formula for `canonicalElem Γ T` when `d ∉ T.darts`. -/
theorem chain₁ZModTwoEquivEdge_canonicalElem_of_notMem {d : Γ.E} (_ : d ∉ T.darts) :
    chain₁ZModTwoEquivEdge Γ (canonicalElem Γ T).1 (Γ.edge d) =
      if Even (T.path (Γ.src d) (Γ.tgt d)).length then 1 else 0 :=
  chain₁ZModTwoEquivEdge_canonicalElem_edge Γ T d

/-- Tree dart coordinate formula for `canonicalElem Γ T` when `d ∈ T.darts`. -/
theorem chain₁ZModTwoEquivEdge_canonicalElem_of_mem {d : Γ.E} (hd : d ∈ T.darts) :
    chain₁ZModTwoEquivEdge Γ (canonicalElem Γ T).1 (Γ.edge d) = 0 :=
  (mem_edgeSubmodChain_iff Γ (coTreeEdges Γ T) (canonicalElem Γ T).1).mp
    (canonicalElem Γ T).2 (Γ.edge d) (by simp [hd])

/-- The support `supp(γ) = {q ∈ E^c(T) | γ_q = 1}` of `γ ∈ M_2(E^c(T))`. -/
def coTreeSupport (γ : edgeSubmodChain Γ (coTreeEdges Γ T)) : Set Γ.Edge :=
  {q ∈ coTreeEdges Γ T | chain₁ZModTwoEquivEdge Γ γ.1 q = 1}

/-- Unfolding characterization of `coTreeSupport`. -/
theorem coTreeSupport_def (γ : edgeSubmodChain Γ (coTreeEdges Γ T)) :
    coTreeSupport Γ T γ = {q ∈ coTreeEdges Γ T | chain₁ZModTwoEquivEdge Γ γ.1 q = 1} := (rfl)

/-- Membership characterization for `coTreeSupport`. -/
@[simp] theorem mem_coTreeSupport_iff (γ : edgeSubmodChain Γ (coTreeEdges Γ T)) (q : Γ.Edge) :
    q ∈ coTreeSupport Γ T γ ↔ q ∈ coTreeEdges Γ T ∧ chain₁ZModTwoEquivEdge Γ γ.1 q = 1 := Iff.rfl

/-- `Γ.edge d ∈ coTreeSupport Γ T (canonicalElem Γ T)` iff `T.path (Γ.src d) (Γ.tgt d)` is even. -/
theorem edge_mem_coTreeSupport_canonicalElem_iff (d : Γ.E) :
    Γ.edge d ∈ coTreeSupport Γ T (canonicalElem Γ T) ↔
      Even (T.path (Γ.src d) (Γ.tgt d)).length := by
  rw [mem_coTreeSupport_iff, mem_coTreeEdges_edge_iff, chain₁ZModTwoEquivEdge_canonicalElem_edge]
  refine ⟨fun ⟨_, h⟩ => ?_, fun hev => ⟨fun hd => ?_, ite_eq_left_iff.mpr fun h => (h hev).elim⟩⟩
  · by_contra hne; exact zero_ne_one ((ite_eq_right_iff.mpr fun hp => (hne hp).elim).symm.trans h)
  · rw [T.path_src_tgt hd] at hev; simp [Quiver.Hom.toPath] at hev

/-- For `γ ∈ M_2(E^c(T))`, `coTreeSupport Γ T γ = ∅` if and only if `γ = 0`. -/
theorem coTreeSupport_eq_empty_iff (γ : edgeSubmodChain Γ (coTreeEdges Γ T)) :
    coTreeSupport Γ T γ = ∅ ↔ γ = 0 := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h => (edgeSubmodChainEquivFun Γ (coTreeEdges Γ T)).injective (funext fun q => ?_),
    fun h q hq => by subst h; simp at hq⟩
  rw [edgeSubmodChainEquivFun_apply, map_zero, Pi.zero_apply]
  exact (zmod_two_eq_zero_or_one _).resolve_right fun h1 => h q.1 ⟨q.2, h1⟩

end CanonicalElem

/-! ### Tree Bipartition, `L:max_bipartite`, and `L:bipartite` -/

/-- Traversing any tree dart `d ∈ T.darts` flips the parity of `(T.path v₀ ·).length`. -/
theorem even_length_path_tgt_iff (Γ : SerreGraph) (T : Γ.SpanningTree) (v₀ : Γ.V) {d : Γ.E}
    (hd : d ∈ T.darts) :
    Even (T.path v₀ (Γ.tgt d)).length ↔ ¬Even (T.path v₀ (Γ.src d)).length := by
  suffices aux : ∀ (u : Γ.V) (p : Γ.Path v₀ u), p = T.path v₀ u →
      ∀ e ∈ T.darts, Γ.src e = u → (Even (T.path v₀ (Γ.tgt e)).length ↔ ¬Even p.length) from
    aux (Γ.src d) (T.path v₀ (Γ.src d)) rfl d hd rfl
  intro u p hp e he hsrc; cases p with
  | nil => subst hsrc; rw [T.path_src_tgt he]; simp [Quiver.Hom.toPath]
  | @cons x u q f =>
    have hred : Path.IsReduced Γ (q.cons f) := hp ▸ T.isReduced_path v₀ u
    have hmem : ∀ g ∈ Path.darts Γ (q.cons f), g ∈ T.darts :=
      fun g hg => T.mem_of_mem_darts_path (hp ▸ hg)
    by_cases hrev : e = Γ.rev f.1
    · rw [show Γ.tgt e = x by rw [hrev, Γ.tgt_rev, f.2.1],
        ← T.eq_path (hred.of_cons Γ) fun g hg => hmem g (by simp [hg]),
        Quiver.Path.length_cons, Nat.even_add_one]; tauto
    · let arr : @Quiver.Hom Γ.V Γ.toQuiver u (Γ.tgt e) := ⟨e, hsrc, rfl⟩
      have hmem_ext : ∀ g ∈ Path.darts Γ ((q.cons f).cons arr), g ∈ T.darts := fun g hg => by
        simp only [Path.darts_cons, List.mem_append, List.mem_singleton] at hg
        exact hg.elim (fun hgq => hmem g (by simp [hgq])) (· ▸ he)
      rw [← T.eq_path ((Path.isReduced_cons_cons Γ q f arr).mpr ⟨hred, hrev⟩) hmem_ext,
        Quiver.Path.length_cons, Nat.even_add_one]

/-- `T.path u w` has even length iff `T.path v₀ u` and `T.path v₀ w` have the same parity. -/
theorem even_length_path_iff (Γ : SerreGraph) (T : Γ.SpanningTree) (v₀ u w : Γ.V) :
    Even (T.path u w).length ↔ (Even (T.path v₀ u).length ↔ Even (T.path v₀ w).length) := by
  suffices aux : ∀ {a b : Γ.V} (p : Γ.Path a b), (∀ e ∈ Path.darts Γ p, e ∈ T.darts) →
      (Even p.length ↔ (Even (T.path v₀ a).length ↔ Even (T.path v₀ b).length)) from
    aux (T.path u w) fun _ hd => T.mem_of_mem_darts_path hd
  intro a b p hp; induction p with
  | nil => simp
  | @cons x y q f ih =>
    have hstep := even_length_path_tgt_iff Γ T v₀ (hp f.1 (by simp))
    rw [f.2.1, f.2.2] at hstep
    rw [Quiver.Path.length_cons, Nat.even_add_one, ih fun e he => hp e (by simp [he])]; tauto

private theorem walk_of_tree_path {Γ : SerreGraph} {H : Graph Γ.V Γ.Edge} (T : Γ.SpanningTree)
    (hT : ∀ d ∈ T.darts, H.IsLink (Γ.edge d) (Γ.src d) (Γ.tgt d)) :
    ∀ {u w : Γ.V} (p : Γ.Path u w), (∀ d ∈ Path.darts Γ p, d ∈ T.darts) →
      ∃ wp : H.Walk u w, wp.length = p.length := by
  intro u w p hp; induction p with
  | nil => exact ⟨.nil, by simp⟩
  | @cons x y q f ih =>
    obtain ⟨wq, hwq⟩ := ih fun d hd => hp d (by simp [hd])
    exact ⟨wq.append (by simpa [f.2.1, f.2.2] using hT f.1 (hp f.1 (by simp)) :
      H.IsLink (Γ.edge f.1) x y).toWalk, by simp [hwq]⟩

section Bipartite
variable (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge] (T : Γ.SpanningTree)

private theorem isBipartiteWith_deleteEdges_coTreeSupport (v₀ : Γ.V) :
    (Γ.toGraph.deleteEdges (coTreeSupport Γ T (canonicalElem Γ T))).IsBipartiteWith
      {v : Γ.V | Even (T.path v₀ v).length} {v : Γ.V | ¬Even (T.path v₀ v).length} where
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => h2 h1
  vertexSet_subset x _ := em (Even (T.path v₀ x).length)
  mem_of_isLink _ x y hlink := by
    rw [Graph.deleteEdges_isLink] at hlink
    obtain ⟨e, rfl⟩ := Γ.exists_hom_of_toGraph_isLink hlink.1
    have hnotS := hlink.2
    rw [edge_mem_coTreeSupport_canonicalElem_iff, e.2.1, e.2.2,
      even_length_path_iff Γ T v₀ x y] at hnotS
    change (Even (T.path v₀ x).length ∧ ¬Even (T.path v₀ y).length) ∨
      (¬Even (T.path v₀ x).length ∧ Even (T.path v₀ y).length)
    by_cases hx : Even (T.path v₀ x).length
    · exact Or.inl ⟨hx, fun hy => hnotS ⟨fun _ => hy, fun _ => hx⟩⟩
    · exact Or.inr ⟨hx, by by_contra hy; exact hnotS ⟨fun h => (hx h).elim, fun h => (hy h).elim⟩⟩

/-- Deleting `coTreeSupport Γ T (canonicalElem Γ T)` from `Γ.toGraph` yields a bipartite graph. -/
theorem isBipartite_deleteEdges_coTreeSupport_canonicalElem :
    (Γ.toGraph.deleteEdges (coTreeSupport Γ T (canonicalElem Γ T))).IsBipartite :=
  (isBipartiteWith_deleteEdges_coTreeSupport Γ T
    (Γ.connected_iff.mp (Γ.nonempty_spanningTree_iff.mp ⟨T⟩)).1.some).isBipartite

/-- Every dart `d ∈ T.darts` remains a link after deleting `supp(γ_T)` (`L:max_bipartite`). -/
theorem isLink_deleteEdges_coTreeSupport_of_mem_tree {d : Γ.E} (hd : d ∈ T.darts) :
    (Γ.toGraph.deleteEdges (coTreeSupport Γ T (canonicalElem Γ T))).IsLink
      (Γ.edge d) (Γ.src d) (Γ.tgt d) := by
  rw [Graph.deleteEdges_isLink]
  exact ⟨toGraph_isLink_of_dart Γ d, fun hmem => (mem_coTreeEdges_edge_iff Γ T d).mp hmem.1 hd⟩

/-- **Lemma `L:max_bipartite` (Maximality)**: any bipartite `H ≤ Γ.toGraph` containing `T` lies in
`Γ.toGraph.deleteEdges (coTreeSupport Γ T (canonicalElem Γ T))`. -/
theorem le_deleteEdges_coTreeSupport_of_isBipartite {H : Graph Γ.V Γ.Edge} (hHG : H ≤ Γ.toGraph)
    (hH : H.IsBipartite) (hT : ∀ d ∈ T.darts, H.IsLink (Γ.edge d) (Γ.src d) (Γ.tgt d)) :
    H ≤ Γ.toGraph.deleteEdges (coTreeSupport Γ T (canonicalElem Γ T)) := by
  refine ⟨by simp, fun q x y hlink => ?_⟩
  rw [Graph.deleteEdges_isLink]; refine ⟨hlink.mono hHG, fun hsupp => ?_⟩
  obtain ⟨e, rfl⟩ := Γ.exists_hom_of_toGraph_isLink (hlink.mono hHG)
  rw [edge_mem_coTreeSupport_canonicalElem_iff, e.2.1, e.2.2] at hsupp
  obtain ⟨w, hw⟩ := walk_of_tree_path T hT (T.path x y) fun _ hd => T.mem_of_mem_darts_path hd
  have hclosed := hH.even_length_closed_walk (w.append hlink.symm.toWalk)
  simp only [Graph.Walk.length_append, Graph.IsLink.length_toWalk, hw, Nat.even_add_one] at hclosed
  exact hclosed hsupp

/-- For `S ⊆ coTreeEdges Γ T`, `(Γ.toGraph.deleteEdges S).IsBipartite ↔ supp(γ_T) ⊆ S`. -/
theorem isBipartite_deleteEdges_coTree_iff {S : Set Γ.Edge} (hS : S ⊆ coTreeEdges Γ T) :
    (Γ.toGraph.deleteEdges S).IsBipartite ↔ coTreeSupport Γ T (canonicalElem Γ T) ⊆ S := by
  refine ⟨fun hbip q hq => ?_, fun hsub => ?_⟩
  · have hT : ∀ d ∈ T.darts, (Γ.toGraph.deleteEdges S).IsLink (Γ.edge d) (Γ.src d) (Γ.tgt d) := by
      intro d hd; rw [Graph.deleteEdges_isLink]
      exact ⟨toGraph_isLink_of_dart Γ d, fun hdS => (mem_coTreeEdges_edge_iff Γ T d).mp (hS hdS) hd⟩
    have hle := le_deleteEdges_coTreeSupport_of_isBipartite Γ T Graph.deleteEdges_le hbip hT
    by_contra hqS; let d := edgeRep Γ q
    have hlinkS : (Γ.toGraph.deleteEdges S).IsLink q (Γ.src d) (Γ.tgt d) := by
      rw [Graph.deleteEdges_isLink]
      exact ⟨by simpa [d, edge_edgeRep] using toGraph_isLink_of_dart Γ d, hqS⟩
    have hlinkC := hlinkS.mono hle; rw [Graph.deleteEdges_isLink] at hlinkC; exact hlinkC.2 hq
  · refine (isBipartite_deleteEdges_coTreeSupport_canonicalElem Γ T).anti
      ⟨by simp, fun q x y h => ?_⟩
    rw [Graph.deleteEdges_isLink] at h ⊢; exact ⟨h.1, fun hc => h.2 (hsub hc)⟩

/-- **Lemma `L:bipartite`**: `γ_T = 0`, `supp(γ_T) = ∅`, and `Γ.toGraph.IsBipartite` are TFAE. -/
theorem tfae_canonicalElem_bipartite : List.TFAE
    [canonicalElem Γ T = 0, coTreeSupport Γ T (canonicalElem Γ T) = ∅, Γ.toGraph.IsBipartite] := by
  tfae_have 1 ↔ 2 := (coTreeSupport_eq_empty_iff Γ T (canonicalElem Γ T)).symm
  tfae_have 2 ↔ 3 := by
    simpa [Set.subset_empty_iff] using
      (isBipartite_deleteEdges_coTree_iff Γ T (Set.empty_subset (coTreeEdges Γ T))).symm
  tfae_finish

end Bipartite

/-! ### Support Cardinality Parity on Eulerian Graphs (`L:parity`) -/

private theorem finite_vertex_of_spanningTree (Γ : SerreGraph) [Finite Γ.E]
    (T : Γ.SpanningTree) : Finite Γ.V := by
  let v₀ : Γ.V := (Γ.connected_iff.mp (Γ.nonempty_spanningTree_iff.mp ⟨T⟩)).1.some
  refine Finite.of_surjective (fun o : Option Γ.E => o.elim v₀ Γ.tgt) fun v => ?_
  rcases T.path v₀ v with _ | ⟨_, f⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some f.1, f.2.2⟩

private theorem sum_filter_card_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (P : β → Prop) [DecidablePred P] (g : α → β) :
    (∑ v ∈ Finset.univ.filter P, (#{e : α | g e = v} : ZMod 2)) =
      ∑ e : α, if P (g e) then (1 : ZMod 2) else 0 := by
  simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hp : P (g e) <;> simp [hp]

/-- For any `γ ∈ M_2(E^c(T))`, `sigmaZModTwo Γ γ.1` equals `#(coTreeSupport Γ T γ)` in `ZMod 2`. -/
theorem sigmaZModTwo_eq_card_coTreeSupport (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (T : Γ.SpanningTree) (γ : edgeSubmodChain Γ (coTreeEdges Γ T))
    [Fintype ↥(coTreeSupport Γ T γ)] :
    sigmaZModTwo Γ γ.1 = (Fintype.card ↥(coTreeSupport Γ T γ) : ZMod 2) := by
  classical
  let _ : Fintype ↥(coTreeEdges Γ T) := Fintype.ofFinite _
  rw [sigmaZModTwo_coTree Γ T γ.2]
  have hterm : ∀ q : ↥(coTreeEdges Γ T), chain₁ZModTwoEquivEdge Γ γ.1 q.1 =
      if q.1 ∈ coTreeSupport Γ T γ then (1 : ZMod 2) else 0 := fun q => by
    rcases zmod_two_eq_zero_or_one (chain₁ZModTwoEquivEdge Γ γ.1 q.1) with h0 | h1
    · simp [mem_coTreeSupport_iff, h0]
    · simp [mem_coTreeSupport_iff, h1, q.2]
  simp_rw [hterm, Finset.sum_boole]; congr 1; rw [← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl), right_inv := fun _ => Subtype.ext rfl }

/-- **Lemma `L:parity` (`ZMod 2` Form)**: `sigmaZModTwo Γ (canonicalElem Γ T).1 = #Γ.Edge` on
Eulerian `Γ`. -/
theorem sigmaZModTwo_canonicalElem (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (heul : Nonempty (EulerianCircuit Γ)) (T : Γ.SpanningTree) :
    sigmaZModTwo Γ (canonicalElem Γ T).1 = (Fintype.card Γ.Edge : ZMod 2) := by
  classical
  have _ : Finite Γ.V := finite_vertex_of_spanningTree Γ T
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  have hconn : Γ.Connected := Γ.nonempty_spanningTree_iff.mp ⟨T⟩
  let v₀ : Γ.V := (Γ.connected_iff.mp hconn).1.some
  obtain ⟨O, hO⟩ := exists_isOrientation Γ
  let _ : Fintype O := Fintype.ofFinite O
  have heven : ∀ v : Γ.V, Even (vertexDeg Γ v) := ((tfae_eulerian Γ hconn hO).out 1 2).mp heul
  let P : Γ.V → Prop := fun v => Even (T.path v₀ v).length
  have hzero : (∑ v ∈ Finset.univ.filter P, (vertexDeg Γ v : ZMod 2)) = 0 :=
    Finset.sum_eq_zero fun v _ => ZMod.natCast_eq_zero_iff_even.mpr (heven v)
  have hsum : (∑ e : O, ((if P (Γ.src e.1) then (1 : ZMod 2) else 0) +
      (if P (Γ.tgt e.1) then (1 : ZMod 2) else 0))) = 0 := by
    rw [Finset.sum_add_distrib, ← sum_filter_card_eq P (fun e : O => Γ.src e.1),
      ← sum_filter_card_eq P (fun e : O => Γ.tgt e.1), ← Finset.sum_add_distrib]
    simpa [card_src_eq_orientation_sum Γ hO, Nat.cast_add] using hzero
  have hedge : ∀ e : O, (if P (Γ.src e.1) then (1 : ZMod 2) else 0) +
      (if P (Γ.tgt e.1) then (1 : ZMod 2) else 0) =
      1 + chain₁ZModTwoEquivEdge Γ (canonicalElem Γ T).1 (Γ.edge e.1) := fun e => by
    rw [chain₁ZModTwoEquivEdge_canonicalElem_edge,
      if_congr (even_length_path_iff Γ T v₀ (Γ.src e.1) (Γ.tgt e.1)) rfl rfl]
    dsimp only [P]; split_ifs <;> tauto
  simp_rw [hedge] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_congr (orientationEdgeEquiv Γ hO), nsmul_eq_mul, mul_one] at hsum
  have hsig : (∑ e : O, chain₁ZModTwoEquivEdge Γ (canonicalElem Γ T).1 (Γ.edge e.1)) =
      sigmaZModTwo Γ (canonicalElem Γ T).1 := by
    rw [sigmaZModTwo_def, ← Equiv.sum_comp (orientationEdgeEquiv Γ hO)]
    simp [orientationEdgeEquiv_apply]
  rw [hsig] at hsum; exact (CharTwo.add_eq_zero.mp hsum).symm

/-- **Lemma `L:parity`**: `#supp(γ_T)` and `#Γ.Edge` have the same parity on Eulerian `Γ`. -/
theorem even_card_coTreeSupport_canonicalElem_iff (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (heul : Nonempty (EulerianCircuit Γ)) (T : Γ.SpanningTree)
    [Fintype ↥(coTreeSupport Γ T (canonicalElem Γ T))] :
    Even (Fintype.card ↥(coTreeSupport Γ T (canonicalElem Γ T))) ↔ Even (Fintype.card Γ.Edge) := by
  rw [← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even,
    ← sigmaZModTwo_eq_card_coTreeSupport Γ T (canonicalElem Γ T),
    sigmaZModTwo_canonicalElem Γ heul T]

/-! ### Spectral Antisymmetry (`L:antisymmetry`) -/

/-- Diagonal vertex sign matrix `D_V` associated to `(T, v₀)`. -/
noncomputable def vertexSignDiag (Γ : SerreGraph) [DecidableEq Γ.V] (T : Γ.SpanningTree)
    (v₀ : Γ.V) : Matrix Γ.V Γ.V ℂ :=
  Matrix.diagonal fun v : Γ.V => if Even (T.path v₀ v).length then (1 : ℂ) else -1

/-- Unfolding characterization of `vertexSignDiag`. -/
theorem vertexSignDiag_def (Γ : SerreGraph) [DecidableEq Γ.V] (T : Γ.SpanningTree) (v₀ : Γ.V) :
    vertexSignDiag Γ T v₀ =
      Matrix.diagonal fun v : Γ.V => if Even (T.path v₀ v).length then (1 : ℂ) else -1 := (rfl)

/-- Diagonal dart sign matrix `D_E` associated to `(T, v₀)`. -/
noncomputable def edgeSignDiag (Γ : SerreGraph) [DecidableEq Γ.E] (T : Γ.SpanningTree)
    (v₀ : Γ.V) : Matrix Γ.E Γ.E ℂ :=
  Matrix.diagonal fun d : Γ.E => if Even (T.path v₀ (Γ.src d)).length then (1 : ℂ) else -1

/-- Unfolding characterization of `edgeSignDiag`. -/
theorem edgeSignDiag_def (Γ : SerreGraph) [DecidableEq Γ.E] (T : Γ.SpanningTree) (v₀ : Γ.V) :
    edgeSignDiag Γ T v₀ =
      Matrix.diagonal fun d : Γ.E => if Even (T.path v₀ (Γ.src d)).length then (1 : ℂ) else -1 :=
  (rfl)

private theorem chainPair_dartChain_eq_equivEdge (Γ : SerreGraph) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge]
    (α : Chain₁ Γ (ZMod 2)) (d : Γ.E) :
    chainPair Γ hO (ZMod 2) α (dartChain Γ (ZMod 2) d) =
      chain₁ZModTwoEquivEdge Γ α (Γ.edge d) := by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  rw [chainPair_apply]
  by_cases hdO : d ∈ O
  · rw [chainEquivFun_dartChain_of_mem Γ hO (ZMod 2) hdO]
    simp [Pi.single_apply, ← chain₁ZModTwoEquivEdge_edge_eq_chainEquivFun Γ hO]
  · rw [chainEquivFun_dartChain_of_notMem Γ hO (ZMod 2) hdO]
    have hrev : Γ.rev d ∈ O := (IsOrientation.mem_rev_iff Γ hO d).mpr hdO
    simp [Pi.single_apply, CharTwo.neg_eq,
      ← chain₁ZModTwoEquivEdge_edge_eq_chainEquivFun Γ hO _ ⟨Γ.rev d, hrev⟩, Γ.edge_rev]

private theorem sign_mul_sign_eq_neg_twistChar_canonicalElem (Γ : SerreGraph) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge]
    (T : Γ.SpanningTree) (v₀ : Γ.V) (d : Γ.E) :
    (if Even (T.path v₀ (Γ.src d)).length then (1 : ℂ) else -1) *
        (if Even (T.path v₀ (Γ.tgt d)).length then (1 : ℂ) else -1) =
      -twistChar Γ hO 2 (canonicalElem Γ T).1 (dartChain Γ (ZMod 2) d) := by
  rw [twistChar_two, chainPair_dartChain_eq_equivEdge Γ hO,
    chain₁ZModTwoEquivEdge_canonicalElem_edge,
    if_congr (even_length_path_iff Γ T v₀ (Γ.src d) (Γ.tgt d)) rfl rfl]
  have hval1 : (1 : ZMod 2).val = 1 := by decide
  by_cases hs : Even (T.path v₀ (Γ.src d)).length <;>
    by_cases ht : Even (T.path v₀ (Γ.tgt d)).length <;> simp [hs, ht, hval1]

private theorem isSimilar_of_signDiag_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Prop) [DecidablePred s] {A B : Matrix ι ι ℂ}
    (hconj : Matrix.diagonal (fun i => if s i then (1 : ℂ) else -1) * A *
      Matrix.diagonal (fun i => if s i then (1 : ℂ) else -1) = -B) : B.IsSimilar (-A) := by
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i => if s i then (1 : ℂ) else -1
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun i : ι => (if s i then (1 : ℂ) else -1) * (if s i then 1 else -1)) = fun _ => 1 by
        ext i; split_ifs <;> norm_num, Matrix.diagonal_one]
  refine Matrix.IsSimilar.symm (Matrix.isSimilar_iff.mpr ⟨⟨D, D, hDD, hDD⟩, ?_⟩)
  change D * (-A) * D = B; rw [Matrix.mul_neg, Matrix.neg_mul, hconj, neg_neg]

private theorem roots_charpoly_of_isSimilar_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hsim : B.IsSimilar (-A)) :
    B.charpoly.roots = A.charpoly.roots.map Neg.neg := by
  rw [hsim.charpoly_eq]
  have hcp := Matrix.charpoly_aeval_eq_prod_roots_charpoly_of_splits
    (IsAlgClosed.splits A.charpoly) (-Polynomial.X : ℂ[X])
  rw [show Polynomial.aeval A (-Polynomial.X : ℂ[X]) = -A by simp] at hcp
  rw [hcp, show (A.charpoly.roots.map fun μ : ℂ => X - C ((-Polynomial.X : ℂ[X]).eval μ)) =
      (A.charpoly.roots.map Neg.neg).map (fun a : ℂ => X - C a) by simp [Multiset.map_map],
    Polynomial.roots_multiset_prod_X_sub_C]

private theorem trace_pow_of_roots_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hroots : B.charpoly.roots = A.charpoly.roots.map Neg.neg) (l : ℕ) :
    (B ^ l).trace = (-1 : ℂ) ^ l * (A ^ l).trace := by
  rw [trace_pow_eq_sum_roots_charpoly B l, trace_pow_eq_sum_roots_charpoly A l, hroots,
    Multiset.map_map, show ((· ^ l) ∘ (Neg.neg : ℂ → ℂ)) = fun x : ℂ => (-1 : ℂ) ^ l * x ^ l by
      ext x; rw [Function.comp_apply, neg_eq_neg_one_mul x, mul_pow], Multiset.sum_map_mul_left]

private theorem sign_sigmaZModTwo_add_canonicalElem (Γ : SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.E] [Fintype Γ.Edge] (heul : Nonempty (EulerianCircuit Γ))
    (T : Γ.SpanningTree) (γ : Chain₁ Γ (ZMod 2)) :
    (-1 : ℂ) ^ (sigmaZModTwo Γ (γ + (canonicalElem Γ T).1)).val =
      (-1 : ℂ) ^ (sigmaZModTwo Γ γ).val * (-1 : ℂ) ^ Fintype.card Γ.Edge := by
  rw [← rootPow_two, sigmaZModTwo_add, rootPow_add, sigmaZModTwo_canonicalElem Γ heul T,
    rootPow_two, rootPow_natCast]
  have hr2 := rootPow_two (1 : ZMod 2)
  rw [rootPow_def, show (1 : ZMod 2).val = 1 by decide, pow_one, pow_one] at hr2; rw [hr2]

section EdgeAntisymmetry
variable (Γ : SerreGraph) [Fintype Γ.E] [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E]

/-- Conjugating `W_{1,γ}` by `edgeSignDiag Γ T v₀` yields `-W_{1,γ + γ_T}` for all `γ`. -/
theorem edgeSignDiag_mul_twistedEdgeAdjZModTwo (T : Γ.SpanningTree) (v₀ : Γ.V)
    (γ : Chain₁ Γ (ZMod 2)) :
    edgeSignDiag Γ T v₀ * twistedEdgeAdjZModTwo Γ γ * edgeSignDiag Γ T v₀ =
      -twistedEdgeAdjZModTwo Γ (γ + (canonicalElem Γ T).1) := by
  obtain ⟨O, hO⟩ := exists_isOrientation Γ
  rw [← twistedEdgeAdjMatrix_two_eq Γ hO γ, ← twistedEdgeAdjMatrix_two_eq Γ hO]; ext d₁ d₂
  simp only [edgeSignDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply,
    twistedEdgeAdjMatrix_apply]
  by_cases hf : FeedsInto Γ d₁ d₂
  · rw [ite_eq_left_iff.mpr fun h => (h hf).elim, ite_eq_left_iff.mpr fun h => (h hf).elim,
      ← ((feedsInto_def Γ d₁ d₂).mp hf).2, twistChar_add_left]
    linear_combination twistChar Γ hO 2 γ (dartChain Γ (ZMod 2) d₁) *
      sign_mul_sign_eq_neg_twistChar_canonicalElem Γ hO T v₀ d₁
  · rw [ite_eq_right_iff.mpr fun h => (hf h).elim, ite_eq_right_iff.mpr fun h => (hf h).elim]; ring

/-- `W_{1,γ + γ_T}` is similar to `-W_{1,γ}` for every `γ : Chain₁ Γ (ZMod 2)`. -/
theorem isSimilar_twistedEdgeAdjZModTwo_add_canonicalElem (T : Γ.SpanningTree)
    (γ : Chain₁ Γ (ZMod 2)) :
    (twistedEdgeAdjZModTwo Γ (γ + (canonicalElem Γ T).1)).IsSimilar
      (-twistedEdgeAdjZModTwo Γ γ) :=
  let v₀ := (Γ.connected_iff.mp (Γ.nonempty_spanningTree_iff.mp ⟨T⟩)).1.some
  isSimilar_of_signDiag_conj (fun d => Even (T.path v₀ (Γ.src d)).length)
    (edgeSignDiag_mul_twistedEdgeAdjZModTwo Γ T v₀ γ)

/-- **Lemma `L:antisymmetry` (i, Edge Spectrum)**: `spec W_{1,γ + γ_T} = -spec W_{1,γ}`. -/
theorem roots_charpoly_twistedEdgeAdjZModTwo_add_canonicalElem (T : Γ.SpanningTree)
    (γ : Chain₁ Γ (ZMod 2)) :
    (twistedEdgeAdjZModTwo Γ (γ + (canonicalElem Γ T).1)).charpoly.roots =
      (twistedEdgeAdjZModTwo Γ γ).charpoly.roots.map Neg.neg :=
  roots_charpoly_of_isSimilar_neg (isSimilar_twistedEdgeAdjZModTwo_add_canonicalElem Γ T γ)

/-- **Lemma `L:antisymmetry` (ii, Edge Trace Powers)**:
`Tr(W_{1,γ + γ_T}^l) = (-1)^l Tr(W_{1,γ}^l)`. -/
theorem trace_pow_twistedEdgeAdjZModTwo_add_canonicalElem (T : Γ.SpanningTree)
    (γ : Chain₁ Γ (ZMod 2)) (l : ℕ) :
    ((twistedEdgeAdjZModTwo Γ (γ + (canonicalElem Γ T).1)) ^ l).trace =
      (-1 : ℂ) ^ l * ((twistedEdgeAdjZModTwo Γ γ) ^ l).trace :=
  trace_pow_of_roots_neg (roots_charpoly_twistedEdgeAdjZModTwo_add_canonicalElem Γ T γ) l

/-- On an Eulerian graph `Γ`, shifting `γ` by `γ_T` preserves `(-1)^{σ(γ)} Tr(W_{1,γ}^m)`. -/
theorem signed_trace_add_canonicalElem_edge (heul : Nonempty (EulerianCircuit Γ))
    (T : Γ.SpanningTree) (γ : Chain₁ Γ (ZMod 2)) :
    (-1 : ℂ) ^ (sigmaZModTwo Γ (γ + (canonicalElem Γ T).1)).val *
        ((twistedEdgeAdjZModTwo Γ (γ + (canonicalElem Γ T).1)) ^ Fintype.card Γ.Edge).trace =
      (-1 : ℂ) ^ (sigmaZModTwo Γ γ).val *
        ((twistedEdgeAdjZModTwo Γ γ) ^ Fintype.card Γ.Edge).trace := by
  rw [sign_sigmaZModTwo_add_canonicalElem Γ heul T γ,
    trace_pow_twistedEdgeAdjZModTwo_add_canonicalElem Γ T γ]
  have hsq : (-1 : ℂ) ^ Fintype.card Γ.Edge * (-1 : ℂ) ^ Fintype.card Γ.Edge = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (-1 : ℂ) ^ (sigmaZModTwo Γ γ).val *
    ((twistedEdgeAdjZModTwo Γ γ) ^ Fintype.card Γ.Edge).trace * hsq

end EdgeAntisymmetry

section VertexAntisymmetry
variable (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E] [Fintype Γ.Edge]
  [DecidableEq Γ.V] [DecidableEq Γ.E]

/-- Conjugating `A_γ` by `vertexSignDiag Γ T v₀` yields `-A_{γ + γ_T}` for all `γ`. -/
theorem vertexSignDiag_mul_twistedVertexAdjZModTwo (T : Γ.SpanningTree) (v₀ : Γ.V)
    (γ : Chain₁ Γ (ZMod 2)) :
    vertexSignDiag Γ T v₀ * twistedVertexAdjZModTwo Γ γ * vertexSignDiag Γ T v₀ =
      -twistedVertexAdjZModTwo Γ (γ + (canonicalElem Γ T).1) := by
  obtain ⟨O, hO⟩ := exists_isOrientation Γ
  rw [← twistedVertexAdjMatrix_two_eq Γ hO γ, ← twistedVertexAdjMatrix_two_eq Γ hO]; ext u v
  simp only [vertexSignDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply,
    twistedVertexAdjMatrix_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨hsrc, htgt⟩ := (Finset.mem_filter.mp hd).2
  rw [← hsrc, ← htgt, twistChar_add_left]
  linear_combination twistChar Γ hO 2 γ (dartChain Γ (ZMod 2) d) *
    sign_mul_sign_eq_neg_twistChar_canonicalElem Γ hO T v₀ d

/-- `A_{γ + γ_T}` is similar to `-A_γ` for every `γ : Chain₁ Γ (ZMod 2)`. -/
theorem isSimilar_twistedVertexAdjZModTwo_add_canonicalElem (T : Γ.SpanningTree)
    (γ : Chain₁ Γ (ZMod 2)) :
    (twistedVertexAdjZModTwo Γ (γ + (canonicalElem Γ T).1)).IsSimilar
      (-twistedVertexAdjZModTwo Γ γ) :=
  let v₀ := (Γ.connected_iff.mp (Γ.nonempty_spanningTree_iff.mp ⟨T⟩)).1.some
  isSimilar_of_signDiag_conj (fun v => Even (T.path v₀ v).length)
    (vertexSignDiag_mul_twistedVertexAdjZModTwo Γ T v₀ γ)

/-- **Lemma `L:antisymmetry` (i, Vertex Spectrum)**: `spec A_{γ + γ_T} = -spec A_γ`. -/
theorem roots_charpoly_twistedVertexAdjZModTwo_add_canonicalElem (T : Γ.SpanningTree)
    (γ : Chain₁ Γ (ZMod 2)) :
    (twistedVertexAdjZModTwo Γ (γ + (canonicalElem Γ T).1)).charpoly.roots =
      (twistedVertexAdjZModTwo Γ γ).charpoly.roots.map Neg.neg :=
  roots_charpoly_of_isSimilar_neg (isSimilar_twistedVertexAdjZModTwo_add_canonicalElem Γ T γ)

/-- **Lemma `L:antisymmetry` (ii, Vertex Trace Powers)**: `Tr(A_{γ+γ_T}^l) = (-1)^l Tr(A_γ^l)`. -/
theorem trace_pow_twistedVertexAdjZModTwo_add_canonicalElem (T : Γ.SpanningTree)
    (γ : Chain₁ Γ (ZMod 2)) (l : ℕ) :
    ((twistedVertexAdjZModTwo Γ (γ + (canonicalElem Γ T).1)) ^ l).trace =
      (-1 : ℂ) ^ l * ((twistedVertexAdjZModTwo Γ γ) ^ l).trace :=
  trace_pow_of_roots_neg (roots_charpoly_twistedVertexAdjZModTwo_add_canonicalElem Γ T γ) l

/-- On an Eulerian graph `Γ`, shifting `γ` by `γ_T` preserves `(-1)^{σ(γ)} Tr(A_γ^m)`. -/
theorem signed_trace_add_canonicalElem_vertex (heul : Nonempty (EulerianCircuit Γ))
    (T : Γ.SpanningTree) (γ : Chain₁ Γ (ZMod 2)) :
    (-1 : ℂ) ^ (sigmaZModTwo Γ (γ + (canonicalElem Γ T).1)).val *
        ((twistedVertexAdjZModTwo Γ (γ + (canonicalElem Γ T).1)) ^ Fintype.card Γ.Edge).trace =
      (-1 : ℂ) ^ (sigmaZModTwo Γ γ).val *
        ((twistedVertexAdjZModTwo Γ γ) ^ Fintype.card Γ.Edge).trace := by
  rw [sign_sigmaZModTwo_add_canonicalElem Γ heul T γ,
    trace_pow_twistedVertexAdjZModTwo_add_canonicalElem Γ T γ]
  have hsq : (-1 : ℂ) ^ Fintype.card Γ.Edge * (-1 : ℂ) ^ Fintype.card Γ.Edge = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (-1 : ℂ) ^ (sigmaZModTwo Γ γ).val *
    ((twistedVertexAdjZModTwo Γ γ) ^ Fintype.card Γ.Edge).trace * hsq

end VertexAntisymmetry

/-! ### Half-Sum Reduction (`T:red_anti`), Hyperplane Partition, and Bowtie Counterexample -/

/-- A non-bipartite finite connected Serre graph has positive genus `1 ≤ genus Γ`. -/
theorem genus_pos_of_not_isBipartite (Γ : SerreGraph) [Fintype Γ.V] [Finite Γ.E] [Fintype Γ.Edge]
    (hconn : Γ.Connected) (hnbip : ¬Γ.toGraph.IsBipartite) : 1 ≤ genus Γ := by
  classical
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  obtain ⟨T⟩ := Γ.exists_spanningTree hconn
  let _ : Fintype ↥(coTreeEdges Γ T) := Fintype.ofFinite _
  obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr fun hempty =>
    hnbip (((tfae_canonicalElem_bipartite Γ T).out 2 3).mp hempty)
  have _ : Nonempty ↥(coTreeEdges Γ T) := ⟨⟨q, hq.1⟩⟩
  rw [← card_coTreeEdges_eq_genus Γ T]; exact Fintype.card_pos

private theorem add_self_edgeSubmodChain (Γ : SerreGraph) [DecidableEq Γ.E] (S : Set Γ.Edge)
    (x : edgeSubmodChain Γ S) : x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul, show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]

private theorem half_sum_of_canonicalElem_partition (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.E] (hnbip : ¬Γ.toGraph.IsBipartite) (T : Γ.SpanningTree)
    {S₁ S₂ : Finset (edgeSubmodChain Γ (coTreeEdges Γ T))} (hdisj : Disjoint S₁ S₂)
    (huniv : S₁ ∪ S₂ = Finset.univ)
    (hpart : ∀ γ : edgeSubmodChain Γ (coTreeEdges Γ T), γ ∈ S₁ ↔ γ + canonicalElem Γ T ∈ S₂)
    (f : edgeSubmodChain Γ (coTreeEdges Γ T) → ℂ) (hf : ∀ γ, f (γ + canonicalElem Γ T) = f γ) :
    1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ genus Γ) *
        (∑ γ : edgeSubmodChain Γ (coTreeEdges Γ T), f γ) =
      1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ (genus Γ - 1)) * ∑ γ ∈ S₁, f γ ∧
    1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ genus Γ) *
        (∑ γ : edgeSubmodChain Γ (coTreeEdges Γ T), f γ) =
      1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ (genus Γ - 1)) * ∑ γ ∈ S₂, f γ := by
  have hinv : ∀ γ, γ + canonicalElem Γ T + canonicalElem Γ T = γ := fun γ => by
    rw [add_assoc, add_self_edgeSubmodChain, add_zero]
  have hS12 : ∑ γ ∈ S₁, f γ = ∑ δ ∈ S₂, f δ :=
    Finset.sum_bij (fun γ _ => γ + canonicalElem Γ T) (fun γ hγ => (hpart γ).mp hγ)
      (fun _ _ _ _ h => add_right_cancel h)
      (fun δ hδ => ⟨δ + canonicalElem Γ T, (hpart _).mpr (by rwa [hinv]), hinv δ⟩)
      (fun γ _ => (hf γ).symm)
  have hg := genus_pos_of_not_isBipartite Γ (Γ.nonempty_spanningTree_iff.mp ⟨T⟩) hnbip
  have hpow : (2 : ℂ) ^ genus Γ = (2 : ℂ) ^ (genus Γ - 1) * 2 := by
    conv_lhs => rw [show genus Γ = (genus Γ - 1) + 1 by omega]; rw [pow_succ]
  rw [show (∑ γ : edgeSubmodChain Γ (coTreeEdges Γ T), f γ) = ∑ γ ∈ S₁, f γ + ∑ δ ∈ S₂, f δ by
    rw [← huniv, Finset.sum_union hdisj], hpow]
  exact ⟨by rw [← hS12]; ring, by rw [hS12]; ring⟩

/-- **Theorem `T:red_anti` (Edge Adjacency Form)**: half-sum formula for `ec(Γ)` via `W_{1,γ}`. -/
theorem ec_eq_trace_half_sum_edge (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E] [Fintype Γ.Edge]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (hnbip : ¬Γ.toGraph.IsBipartite)
    (heul : Nonempty (EulerianCircuit Γ)) (hm : 1 ≤ Fintype.card Γ.Edge) (T : Γ.SpanningTree)
    {S₁ S₂ : Finset (edgeSubmodChain Γ (coTreeEdges Γ T))} (hdisj : Disjoint S₁ S₂)
    (huniv : S₁ ∪ S₂ = Finset.univ)
    (hpart : ∀ γ : edgeSubmodChain Γ (coTreeEdges Γ T), γ ∈ S₁ ↔ γ + canonicalElem Γ T ∈ S₂) :
    (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ (genus Γ - 1)) *
        ∑ γ ∈ S₁, (-1 : ℂ) ^ (sigmaZModTwo Γ γ.1).val *
          ((twistedEdgeAdjZModTwo Γ γ.1) ^ Fintype.card Γ.Edge).trace ∧
      (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ (genus Γ - 1)) *
        ∑ γ ∈ S₂, (-1 : ℂ) ^ (sigmaZModTwo Γ γ.1).val *
          ((twistedEdgeAdjZModTwo Γ γ.1) ^ Fintype.card Γ.Edge).trace := by
  rw [ec_eq_trace_twistedEdgeAdjZModTwo Γ heul hm T]
  exact half_sum_of_canonicalElem_partition Γ hnbip T hdisj huniv hpart _
    fun γ => signed_trace_add_canonicalElem_edge Γ heul T γ.1

/-- **Theorem `T:red_anti` (Vertex Adjacency Form)**: half-sum formula for `ec(Γ)` via `A_γ`. -/
theorem ec_eq_trace_half_sum_vertex (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E] [Fintype Γ.Edge]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (hnbip : ¬Γ.toGraph.IsBipartite)
    (heul : Nonempty (EulerianCircuit Γ)) (hm : 1 ≤ Fintype.card Γ.Edge) (T : Γ.SpanningTree)
    {S₁ S₂ : Finset (edgeSubmodChain Γ (coTreeEdges Γ T))} (hdisj : Disjoint S₁ S₂)
    (huniv : S₁ ∪ S₂ = Finset.univ)
    (hpart : ∀ γ : edgeSubmodChain Γ (coTreeEdges Γ T), γ ∈ S₁ ↔ γ + canonicalElem Γ T ∈ S₂) :
    (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ (genus Γ - 1)) *
        ∑ γ ∈ S₁, (-1 : ℂ) ^ (sigmaZModTwo Γ γ.1).val *
          ((twistedVertexAdjZModTwo Γ γ.1) ^ Fintype.card Γ.Edge).trace ∧
      (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ (genus Γ - 1)) *
        ∑ γ ∈ S₂, (-1 : ℂ) ^ (sigmaZModTwo Γ γ.1).val *
          ((twistedVertexAdjZModTwo Γ γ.1) ^ Fintype.card Γ.Edge).trace := by
  rw [ec_eq_trace_twistedVertexAdjZModTwo Γ heul hm T]
  exact half_sum_of_canonicalElem_partition Γ hnbip T hdisj huniv hpart _
    fun γ => signed_trace_add_canonicalElem_vertex Γ heul T γ.1

/-- On a non-bipartite Serre graph, `coTreeSupport Γ T (canonicalElem Γ T)` is nonempty. -/
theorem nonempty_coTreeSupport_of_not_isBipartite (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (T : Γ.SpanningTree) (hnbip : ¬Γ.toGraph.IsBipartite) :
    (coTreeSupport Γ T (canonicalElem Γ T)).Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun hempty =>
    hnbip (((tfae_canonicalElem_bipartite Γ T).out 2 3).mp hempty)

/-- **Hyperplane Partition Lemma (Section 6.1, lines 714–719)**: for `q₀ ∈ supp(γ_T)`,
`S₁ = {γ | γ_{q₀} = 0}` and `S₂ = univ \ S₁` partition `M_2(E^c(T))` under `+ γ_T`. -/
theorem partition_coTree_of_mem_support (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (T : Γ.SpanningTree) {q₀ : Γ.Edge}
    (hq₀ : q₀ ∈ coTreeSupport Γ T (canonicalElem Γ T)) :
    let S₁ : Finset (edgeSubmodChain Γ (coTreeEdges Γ T)) :=
      Finset.univ.filter fun γ => chain₁ZModTwoEquivEdge Γ γ.1 q₀ = 0
    let S₂ : Finset (edgeSubmodChain Γ (coTreeEdges Γ T)) := Finset.univ \ S₁
    Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = Finset.univ ∧
      S₂ = S₁.image (· + canonicalElem Γ T) ∧ S₁ = S₂.image (· + canonicalElem Γ T) ∧
      ∀ γ : edgeSubmodChain Γ (coTreeEdges Γ T), γ ∈ S₁ ↔ γ + canonicalElem Γ T ∈ S₂ := by
  intro S₁ S₂
  have hinv : ∀ γ : edgeSubmodChain Γ (coTreeEdges Γ T),
      γ + canonicalElem Γ T + canonicalElem Γ T = γ := fun γ => by
    rw [add_assoc, add_self_edgeSubmodChain, add_zero]
  have hiff : ∀ γ : edgeSubmodChain Γ (coTreeEdges Γ T),
      γ ∈ S₁ ↔ γ + canonicalElem Γ T ∈ S₂ := fun γ => by
    simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Submodule.coe_add, map_add, Pi.add_apply, hq₀.2]
    rcases zmod_two_eq_zero_or_one (chain₁ZModTwoEquivEdge Γ γ.1 q₀) with h0 | h1 <;>
      (first | simp only [h0] | simp only [h1]) <;> decide
  refine ⟨Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ S₁),
    ?_, ?_, hiff⟩
  · ext δ; simp only [Finset.mem_image]
    exact ⟨fun hδ => ⟨δ + canonicalElem Γ T, (hiff _).mpr (by rwa [hinv]), hinv δ⟩,
      by rintro ⟨γ, hγ, rfl⟩; exact (hiff γ).mp hγ⟩
  · ext γ; simp only [Finset.mem_image]
    exact ⟨fun hγ => ⟨γ + canonicalElem Γ T, (hiff γ).mp hγ, hinv γ⟩,
      by rintro ⟨δ, hδ, rfl⟩; exact (hiff _).mpr (by rwa [hinv])⟩

/-! ### Bowtie Counterexample to the One-Way Partition Condition in `T:red_anti` -/

/-- Bowtie Serre graph on `Fin 5` (`0-1-2` and `0-3-4`) with `Fin 12` darts (`6..11` reverses). -/
@[expose] def bowtieGraph : SerreGraph where
  V := Fin 5
  E := Fin 12
  src := ![0, 2, 0, 4, 1, 3, 1, 0, 3, 0, 2, 4]
  rev := ![6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5]
  rev_rev d := by fin_cases d <;> decide
  rev_ne d := by fin_cases d <;> decide

/-- Scoped finiteness of vertices of `bowtieGraph`. -/
scoped instance instFintypeBowtieV : Fintype bowtieGraph.V := inferInstanceAs (Fintype (Fin 5))

/-- Scoped decidable equality on vertices of `bowtieGraph`. -/
scoped instance instDecidableEqBowtieV : DecidableEq bowtieGraph.V :=
  inferInstanceAs (DecidableEq (Fin 5))

/-- Scoped finiteness of darts of `bowtieGraph`. -/
scoped instance instFintypeBowtieE : Fintype bowtieGraph.E := inferInstanceAs (Fintype (Fin 12))

/-- Scoped decidable equality on darts of `bowtieGraph`. -/
scoped instance instDecidableEqBowtieE : DecidableEq bowtieGraph.E :=
  inferInstanceAs (DecidableEq (Fin 12))

/-- Scoped finiteness of undirected edges of `bowtieGraph`. -/
noncomputable scoped instance instFintypeBowtieEdge : Fintype bowtieGraph.Edge :=
  instFintypeEdge bowtieGraph

section BowtieCounterexample

open scoped Papers.arxiv_2502_02915

private def bv (i : Fin 5) : bowtieGraph.V := i
private def bd (k : Fin 12) : bowtieGraph.E := k
private def bh {u v : bowtieGraph.V} (d : bowtieGraph.E) (hs : bowtieGraph.src d = u := by decide)
    (ht : bowtieGraph.tgt d = v := by decide) :
    @Quiver.Hom bowtieGraph.V bowtieGraph.toQuiver u v := ⟨d, hs, ht⟩
private def bowtieTreeFinset : Finset bowtieGraph.E := ({0, 1, 2, 3, 6, 7, 8, 9} : Finset (Fin 12))
private theorem bowtieTree_rev_mem : ∀ e ∈ (bowtieTreeFinset : Set bowtieGraph.E),
    bowtieGraph.rev e ∈ (bowtieTreeFinset : Set bowtieGraph.E) := by
  change ∀ e ∈ bowtieTreeFinset, bowtieGraph.rev e ∈ bowtieTreeFinset; decide

/-- Star spanning tree `{01, 02, 03, 04}` centered at vertex `0` of `bowtieGraph`. -/
def bowtieSpanningTree : bowtieGraph.SpanningTree where
  darts := (bowtieTreeFinset : Set bowtieGraph.E)
  rev_mem := bowtieTree_rev_mem
  isTree := by
    rw [isTree_iff, connected_iff, preconnected_restrict_iff, isAcyclic_restrict_iff]
    refine ⟨⟨⟨bv 0⟩, fun a b => ?_⟩, fun u p hp hpD => ?_⟩
    · have hnil : ∃ q : bowtieGraph.Path (bv 0) (bv 0),
          ∀ e ∈ Path.darts bowtieGraph q, e ∈ bowtieTreeFinset := ⟨.nil, by simp⟩
      have h1 (u : bowtieGraph.V) (d : bowtieGraph.E) (hd : d ∈ bowtieTreeFinset)
          (f : @Quiver.Hom bowtieGraph.V bowtieGraph.toQuiver (bv 0) u) (hf : f.1 = d) :
          ∃ q : bowtieGraph.Path (bv 0) u, ∀ e ∈ Path.darts bowtieGraph q, e ∈ bowtieTreeFinset :=
        ⟨f.toPath, by simp [Path.darts_toPath, hf, hd]⟩
      have h0 : ∀ v : bowtieGraph.V, ∃ q : bowtieGraph.Path (bv 0) v,
          ∀ e ∈ Path.darts bowtieGraph q, e ∈ bowtieTreeFinset := fun v => by
        fin_cases v
        · exact hnil
        · exact h1 (bv 1) (bd 0) (by decide) (bh (bd 0)) rfl
        · exact h1 (bv 2) (bd 7) (by decide) (bh (bd 7)) rfl
        · exact h1 (bv 3) (bd 2) (by decide) (bh (bd 2)) rfl
        · exact h1 (bv 4) (bd 9) (by decide) (bh (bd 9)) rfl
      obtain ⟨qa, hqa⟩ := h0 a; obtain ⟨qb, hqb⟩ := h0 b
      refine ⟨qa.reverse.comp qb, fun e he => ?_⟩
      rw [Path.darts_comp, Path.darts_reverse, List.mem_append, List.mem_map] at he
      exact he.elim
        (fun ⟨d, hd, hde⟩ => hde ▸ bowtieTree_rev_mem d (hqa d (List.mem_reverse.mp hd))) (hqb e)
    · rcases p with _ | @⟨_, _, p₁, g⟩; · rfl
      have hgD : g.1 ∈ bowtieTreeFinset := hpD g.1 (by simp [Path.darts_cons])
      rcases p₁ with _ | @⟨_, _, p₂, f⟩
      · exact ((by decide : ∀ x ∈ bowtieTreeFinset, bowtieGraph.src x ≠ bowtieGraph.tgt x)
          g.1 hgD (g.2.1.trans g.2.2.symm)).elim
      rw [Path.isReduced_cons_cons] at hp
      have hfD : f.1 ∈ bowtieTreeFinset := hpD f.1 (by simp [Path.darts_cons])
      rcases p₂ with _ | @⟨_, _, _, e⟩
      · exact ((by decide : ∀ x ∈ bowtieTreeFinset, ∀ y ∈ bowtieTreeFinset,
          bowtieGraph.tgt x = bowtieGraph.src y → bowtieGraph.src x = bowtieGraph.tgt y →
          y ≠ bowtieGraph.rev x → False) f.1 hfD g.1 hgD
          (f.2.2.trans g.2.1.symm) (f.2.1.trans g.2.2.symm) hp.2).elim
      · have hp1 := (Path.isReduced_cons_cons _ _ _ _).mp hp.1
        have heD : e.1 ∈ bowtieTreeFinset := hpD e.1 (by simp [Path.darts_cons])
        exact ((by decide : ∀ x ∈ bowtieTreeFinset, ∀ y ∈ bowtieTreeFinset, ∀ z ∈ bowtieTreeFinset,
          bowtieGraph.tgt x = bowtieGraph.src y → bowtieGraph.tgt y = bowtieGraph.src z →
          y ≠ bowtieGraph.rev x → z ≠ bowtieGraph.rev y → False) e.1 heD f.1 hfD g.1 hgD
          (e.2.2.trans f.2.1.symm) (f.2.2.trans g.2.1.symm) hp1.2 hp.2).elim

private theorem isOrientation_bowtieOrient :
    bowtieGraph.IsOrientation {d : bowtieGraph.E | (d : Fin 12).1 < 6} := by
  rw [isOrientation_iff]
  exact (by decide : ∀ d : bowtieGraph.E, (d : Fin 12).1 < 6 ↔ ¬(bowtieGraph.rev d : Fin 12).1 < 6)

private theorem trace_pow_six_eq_of_int {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (MZ : Matrix ι ι ℤ) (hM : M = MZ.map (Int.castRingHom ℂ)) :
    (M ^ 6).trace = ((((MZ * MZ) * (MZ * MZ) * (MZ * MZ)).trace : ℤ) : ℂ) := by
  have hp6 : MZ ^ 6 = (MZ * MZ) * (MZ * MZ) * (MZ * MZ) := by
    simp [pow_succ, pow_zero, Matrix.mul_assoc]
  rw [hM, ← Matrix.map_pow, hp6]; simp [Matrix.trace, Matrix.diag]

/-- **Counterexample to the One-Way Partition Condition in `T:red_anti`**: on `bowtieGraph` with
`bowtieSpanningTree`, `S₁ = {e_{12}}` and `S₂ = univ \ S₁` satisfy all literal hypotheses of lines
649–650, yet both the `S₁` and `S₂` formulas fail for both `W_{1,γ}` and `A_γ`. -/
theorem counterexample_red_anti_oneWay_partition :
    let d4 : bowtieGraph.E := (4 : Fin 12)
    let e12 : edgeSubmodChain bowtieGraph (coTreeEdges bowtieGraph bowtieSpanningTree) :=
      ⟨edgeDartChain bowtieGraph (bowtieGraph.edge d4), by
        rw [edgeSubmodChain_def]
        exact Submodule.subset_span ⟨bowtieGraph.edge d4,
          (mem_coTreeEdges_edge_iff bowtieGraph bowtieSpanningTree d4).mpr
            ((by decide : ∀ x : bowtieGraph.E, Fin.val x = 4 → x ∉ bowtieTreeFinset) d4 rfl),
          rfl⟩⟩
    let S₁ : Finset (edgeSubmodChain bowtieGraph (coTreeEdges bowtieGraph bowtieSpanningTree)) :=
      {e12}
    let S₂ : Finset (edgeSubmodChain bowtieGraph (coTreeEdges bowtieGraph bowtieSpanningTree)) :=
      Finset.univ \ S₁
    bowtieGraph.Connected ∧ bowtieGraph.toGraph.Simple ∧ ¬bowtieGraph.toGraph.IsBipartite ∧
      Nonempty (EulerianCircuit bowtieGraph) ∧ Fintype.card bowtieGraph.Edge = 6 ∧
      genus bowtieGraph = 2 ∧ Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = Finset.univ ∧
      S₁.Nonempty ∧ S₂.Nonempty ∧
      (∀ γ : edgeSubmodChain bowtieGraph (coTreeEdges bowtieGraph bowtieSpanningTree),
        γ ≠ γ + canonicalElem bowtieGraph bowtieSpanningTree) ∧
      (∀ γ ∈ S₁, γ + canonicalElem bowtieGraph bowtieSpanningTree ∈ S₂) ∧
      (ec bowtieGraph : ℂ) ≠
        1 / ((Fintype.card bowtieGraph.Edge : ℂ) * (2 : ℂ) ^ (genus bowtieGraph - 1)) *
          ∑ γ ∈ S₁, (-1 : ℂ) ^ (sigmaZModTwo bowtieGraph γ.1).val *
            ((twistedEdgeAdjZModTwo bowtieGraph γ.1) ^ Fintype.card bowtieGraph.Edge).trace ∧
      (ec bowtieGraph : ℂ) ≠
        1 / ((Fintype.card bowtieGraph.Edge : ℂ) * (2 : ℂ) ^ (genus bowtieGraph - 1)) *
          ∑ γ ∈ S₂, (-1 : ℂ) ^ (sigmaZModTwo bowtieGraph γ.1).val *
            ((twistedEdgeAdjZModTwo bowtieGraph γ.1) ^ Fintype.card bowtieGraph.Edge).trace ∧
      (ec bowtieGraph : ℂ) ≠
        1 / ((Fintype.card bowtieGraph.Edge : ℂ) * (2 : ℂ) ^ (genus bowtieGraph - 1)) *
          ∑ γ ∈ S₁, (-1 : ℂ) ^ (sigmaZModTwo bowtieGraph γ.1).val *
            ((twistedVertexAdjZModTwo bowtieGraph γ.1) ^ Fintype.card bowtieGraph.Edge).trace ∧
      (ec bowtieGraph : ℂ) ≠
        1 / ((Fintype.card bowtieGraph.Edge : ℂ) * (2 : ℂ) ^ (genus bowtieGraph - 1)) *
          ∑ γ ∈ S₂, (-1 : ℂ) ^ (sigmaZModTwo bowtieGraph γ.1).val *
            ((twistedVertexAdjZModTwo bowtieGraph γ.1) ^ Fintype.card bowtieGraph.Edge).trace := by
  intro d4 e12 S₁ S₂; let T := bowtieSpanningTree
  have hO := isOrientation_bowtieOrient
  have hconn : bowtieGraph.Connected := bowtieGraph.nonempty_spanningTree_iff.mp ⟨T⟩
  have hcardE : Fintype.card bowtieGraph.Edge = 6 := by
    have h := card_darts_eq_two_mul_card_edge bowtieGraph
    have hd : Fintype.card bowtieGraph.E = 12 := Fintype.card_fin 12
    omega
  have hgenus : genus bowtieGraph = 2 := by
    rw [genus_def, hcardE, show Fintype.card bowtieGraph.V = 5 from Fintype.card_fin 5]
  have hsimple : bowtieGraph.toGraph.Simple :=
    { not_isLoopAt := fun _ _ hloop => by
        obtain ⟨d, rfl⟩ := bowtieGraph.exists_hom_of_toGraph_isLink hloop
        exact (by decide : ∀ k : bowtieGraph.E, bowtieGraph.src k ≠ bowtieGraph.tgt k) d.1
          (d.2.1.trans d.2.2.symm)
      eq_of_isLink := fun _ _ _ _ h₁ h₂ => by
        obtain ⟨d₁, rfl⟩ := bowtieGraph.exists_hom_of_toGraph_isLink h₁
        obtain ⟨d₂, rfl⟩ := bowtieGraph.exists_hom_of_toGraph_isLink h₂
        exact (bowtieGraph.edge_eq_iff d₁.1 d₂.1).mpr ((by decide : ∀ a b : bowtieGraph.E,
          bowtieGraph.src a = bowtieGraph.src b → bowtieGraph.tgt a = bowtieGraph.tgt b →
          a = b ∨ a = bowtieGraph.rev b) d₁.1 d₂.1 (d₁.2.1.trans d₂.2.1.symm)
          (d₁.2.2.trans d₂.2.2.symm)) }
  have hsupp_of (k d₁ d₂ : bowtieGraph.E) (hs : bowtieGraph.src k = bowtieGraph.src d₁)
      (ht : bowtieGraph.tgt k = bowtieGraph.tgt d₂) (hm : bowtieGraph.tgt d₁ = bowtieGraph.src d₂)
      (hnr : d₂ ≠ bowtieGraph.rev d₁) (h1 : d₁ ∈ bowtieTreeFinset) (h2 : d₂ ∈ bowtieTreeFinset) :
      bowtieGraph.edge k ∈ coTreeSupport bowtieGraph T (canonicalElem bowtieGraph T) := by
    rw [edge_mem_coTreeSupport_canonicalElem_iff, hs, ht]
    let f₁ : @Quiver.Hom _ bowtieGraph.toQuiver (bowtieGraph.src d₁) (bowtieGraph.tgt d₁) :=
      ⟨d₁, rfl, rfl⟩
    let f₂ : @Quiver.Hom _ bowtieGraph.toQuiver (bowtieGraph.tgt d₁) (bowtieGraph.tgt d₂) :=
      ⟨d₂, hm.symm, rfl⟩
    have hp : f₁.toPath.cons f₂ = T.path (bowtieGraph.src d₁) (bowtieGraph.tgt d₂) :=
      T.eq_path ((Path.isReduced_cons_cons _ .nil _ _).mpr ⟨Path.isReduced_toPath _ _, hnr⟩)
        fun d hd => by
          rw [Path.darts_cons, Path.darts_toPath] at hd
          exact (List.mem_append.mp hd).elim (fun h => List.mem_singleton.mp h ▸ h1)
            (fun h => List.mem_singleton.mp h ▸ h2)
    rw [← hp]; change Even 2; decide
  have hsupp4 := hsupp_of (bd 4) (bd 6) (bd 7) rfl rfl rfl (by decide) (by decide) (by decide)
  have hsupp5 := hsupp_of (bd 5) (bd 8) (bd 9) rfl rfl rfl (by decide) (by decide) (by decide)
  have hnbip : ¬bowtieGraph.toGraph.IsBipartite := fun hbip => by
    have h := ((tfae_canonicalElem_bipartite bowtieGraph T).out 3 2).mp hbip
    rw [h] at hsupp4; exact hsupp4
  have heul : Nonempty (EulerianCircuit bowtieGraph) :=
    ((tfae_eulerian bowtieGraph hconn hO).out 2 1).mp fun v => by
      rw [vertexDeg_def]; fin_cases v <;> decide
  have h45_ne : bowtieGraph.edge (bd 4) ≠ bowtieGraph.edge (bd 5) := by
    rw [ne_eq, bowtieGraph.edge_eq_iff]; decide
  have he12_eq : e12.1 = edgeDartChain bowtieGraph (bowtieGraph.edge (bd 4)) := rfl
  have he12_ne_zero : e12 ≠ 0 := fun h0 => by
    have h := congrArg (fun x : edgeSubmodChain bowtieGraph _ =>
      chain₁ZModTwoEquivEdge bowtieGraph x.1 (bowtieGraph.edge (bd 4))) h0; simp [he12_eq] at h
  have hγT_ne_zero : canonicalElem bowtieGraph T ≠ 0 :=
    fun h0 => hnbip (((tfae_canonicalElem_bipartite bowtieGraph T).out 1 3).mp h0)
  have hshift_ne : ∀ γ : edgeSubmodChain bowtieGraph (coTreeEdges bowtieGraph T),
      γ ≠ γ + canonicalElem bowtieGraph T := fun _ heq => hγT_ne_zero (by simpa using heq.symm)
  have honeWay : ∀ γ ∈ S₁, γ + canonicalElem bowtieGraph T ∈ S₂ := fun γ hγ => by
    rw [Finset.mem_singleton.mp hγ]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr (hshift_ne e12).symm⟩
  have hsig_e12 : sigmaZModTwo bowtieGraph e12.1 = 1 := by
    rw [sigmaZModTwo_def, he12_eq]; simp [edgeDartChain_edge, Pi.single_apply]
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  have htwist_e12 : ∀ d : bowtieGraph.E,
      twistChar bowtieGraph hO 2 e12.1 (dartChain bowtieGraph (ZMod 2) d) =
        if d = bd 4 ∨ d = bd 10 then (-1 : ℂ) else 1 := fun d => by
    rw [twistChar_two, chainPair_dartChain_eq_equivEdge bowtieGraph hO, he12_eq]
    simp only [edgeDartChain_edge, chain₁ZModTwoEquivEdge_dartChain, Pi.single_apply,
      bowtieGraph.edge_eq_iff, show bowtieGraph.rev (bd 4) = bd 10 by decide]
    by_cases hd : d = bd 4 ∨ d = bd 10 <;> simp [hd, hv1]
  let W0Z : Matrix bowtieGraph.E bowtieGraph.E ℤ :=
    Matrix.of fun d₁ d₂ => if FeedsInto bowtieGraph d₁ d₂ then 1 else 0
  let We12Z : Matrix bowtieGraph.E bowtieGraph.E ℤ := Matrix.of fun d₁ d₂ =>
    if FeedsInto bowtieGraph d₁ d₂ then (if d₁ = bd 4 ∨ d₁ = bd 10 then -1 else 1) else 0
  let Ae12Z : Matrix bowtieGraph.V bowtieGraph.V ℤ := Matrix.of fun u v =>
    ∑ d ∈ Finset.univ.filter (fun d : bowtieGraph.E =>
      bowtieGraph.src d = u ∧ bowtieGraph.tgt d = v), if d = bd 4 ∨ d = bd 10 then (-1 : ℤ) else 1
  have htr_W0 : ((twistedEdgeAdjZModTwo bowtieGraph 0) ^ 6).trace = 36 := by
    rw [trace_pow_six_eq_of_int _ W0Z (by
      rw [← twistedEdgeAdjMatrix_two_eq bowtieGraph hO]; ext d₁ d₂
      simp [twistedEdgeAdjMatrix_apply, W0Z]),
      (by decide : ((W0Z * W0Z) * (W0Z * W0Z) * (W0Z * W0Z)).trace = 36)]; norm_num
  have htr_We12 : ((twistedEdgeAdjZModTwo bowtieGraph e12.1) ^ 6).trace = -12 := by
    rw [trace_pow_six_eq_of_int _ We12Z (by
      rw [← twistedEdgeAdjMatrix_two_eq bowtieGraph hO]; ext d₁ d₂
      simp only [twistedEdgeAdjMatrix_apply, We12Z, Matrix.map_apply, Matrix.of_apply,
        Int.coe_castRingHom, htwist_e12]; split_ifs <;> norm_num),
      (by decide : ((We12Z * We12Z) * (We12Z * We12Z) * (We12Z * We12Z)).trace = -12)]; norm_num
  have htr_Ae12 : ((twistedVertexAdjZModTwo bowtieGraph e12.1) ^ 6).trace = 252 := by
    rw [trace_pow_six_eq_of_int _ Ae12Z (by
      rw [← twistedVertexAdjMatrix_two_eq bowtieGraph hO]; ext u v
      simp only [twistedVertexAdjMatrix_apply, Ae12Z, Matrix.map_apply, Matrix.of_apply,
        Int.coe_castRingHom, Int.cast_sum, htwist_e12]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> norm_num),
      (by decide : ((Ae12Z * Ae12Z) * (Ae12Z * Ae12Z) * (Ae12Z * Ae12Z)).trace = 252)]; norm_num
  let fW : edgeSubmodChain bowtieGraph (coTreeEdges bowtieGraph T) → ℂ := fun γ =>
    (-1 : ℂ) ^ (sigmaZModTwo bowtieGraph γ.1).val *
      ((twistedEdgeAdjZModTwo bowtieGraph γ.1) ^ 6).trace
  let fA : edgeSubmodChain bowtieGraph (coTreeEdges bowtieGraph T) → ℂ := fun γ =>
    (-1 : ℂ) ^ (sigmaZModTwo bowtieGraph γ.1).val *
      ((twistedVertexAdjZModTwo bowtieGraph γ.1) ^ 6).trace
  have hfW_0 : fW 0 = 36 := by simp [fW, htr_W0]
  have hfW_e12 : fW e12 = 12 := by simp [fW, hsig_e12, htr_We12, hv1]
  have hfA_e12 : fA e12 = -252 := by simp [fA, hsig_e12, htr_Ae12, hv1]
  let e34 := e12 + canonicalElem bowtieGraph T
  have hfW_e34 : fW e34 = 12 := by
    have h := signed_trace_add_canonicalElem_edge bowtieGraph heul T e12.1
    rw [hcardE] at h; exact h.trans hfW_e12
  have h0_34 : (0 : edgeSubmodChain bowtieGraph (coTreeEdges bowtieGraph T)) ≠ e34 := fun h0 => by
    have h := congrArg (fun x : edgeSubmodChain bowtieGraph _ =>
      chain₁ZModTwoEquivEdge bowtieGraph x.1 (bowtieGraph.edge (bd 5))) h0
    simp [e34, he12_eq, edgeDartChain_edge, h45_ne.symm, hsupp5.2] at h
  let H₀ : Finset (edgeSubmodChain bowtieGraph (coTreeEdges bowtieGraph T)) :=
    Finset.univ.filter fun γ => chain₁ZModTwoEquivEdge bowtieGraph γ.1 (bowtieGraph.edge (bd 4)) = 0
  let P₀ : Finset (edgeSubmodChain bowtieGraph (coTreeEdges bowtieGraph T)) := {0, e34}
  obtain ⟨hHdisj, hHuniv, hHimg, _, hHpart⟩ := partition_coTree_of_mem_support bowtieGraph T hsupp4
  have hH0_eq : H₀ = P₀ := by
    have hsub : P₀ ⊆ H₀ := fun x hx => by
      simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl
      · simp [H₀]
      · simp only [H₀, e34, Finset.mem_filter, Finset.mem_univ, true_and, Submodule.coe_add,
          map_add, Pi.add_apply, he12_eq, edgeDartChain_edge, chain₁ZModTwoEquivEdge_dartChain,
          Pi.single_eq_same, hsupp4.2]; decide
    have hH1_card : (Finset.univ \ H₀).card = H₀.card := by
      rw [hHimg, Finset.card_image_of_injective _ fun _ _ h => add_right_cancel h]
    have hsum4 : H₀.card + (Finset.univ \ H₀).card = 4 := by
      rw [← Finset.card_union_of_disjoint hHdisj, hHuniv, Finset.card_univ,
        card_edgeSubmodChain_coTree bowtieGraph T, hgenus]; rfl
    have hcard2 : P₀.card = 2 := Finset.card_pair h0_34
    exact (Finset.eq_of_subset_of_card_le hsub (by linarith [hH1_card, hsum4, hcard2])).symm
  have hm : 1 ≤ Fintype.card bowtieGraph.Edge := by linarith [hcardE]
  have hec4 : (ec bowtieGraph : ℂ) = 4 := by
    have hhalf := (ec_eq_trace_half_sum_edge bowtieGraph hnbip heul hm T hHdisj hHuniv hHpart).1
    simp only [hcardE, hgenus] at hhalf
    change (ec bowtieGraph : ℂ) = 1 / ((6 : ℕ) * (2 : ℂ) ^ (2 - 1)) * ∑ γ ∈ H₀, fW γ at hhalf
    rw [hhalf, hH0_eq, Finset.sum_pair h0_34, hfW_0, hfW_e34]; norm_num
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
  have huniv : S₁ ∪ S₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S₁)
  have hfull (f : edgeSubmodChain bowtieGraph (coTreeEdges bowtieGraph T) → ℂ)
      (hmain : (ec bowtieGraph : ℂ) = 1 / ((Fintype.card bowtieGraph.Edge : ℂ) *
        (2 : ℂ) ^ genus bowtieGraph) * ∑ γ : edgeSubmodChain bowtieGraph _, f γ) :
      ∑ γ ∈ S₁, f γ + ∑ γ ∈ S₂, f γ = 96 := by
    rw [← Finset.sum_union hdisj, huniv]; simp only [hcardE, hgenus, hec4] at hmain
    linear_combination -24 * hmain
  have hfullW : ∑ γ ∈ S₁, fW γ + ∑ γ ∈ S₂, fW γ = 96 := by
    refine hfull fW ?_; have hm' := ec_eq_trace_twistedEdgeAdjZModTwo bowtieGraph heul hm T
    simpa only [hcardE, fW] using hm'
  have hfullA : ∑ γ ∈ S₁, fA γ + ∑ γ ∈ S₂, fA γ = 96 := by
    refine hfull fA ?_; have hm' := ec_eq_trace_twistedVertexAdjZModTwo bowtieGraph heul hm T
    simpa only [hcardE, fA] using hm'
  have hsumW_S1 : ∑ γ ∈ S₁, fW γ = 12 := by rw [Finset.sum_singleton, hfW_e12]
  have hsumW_S2 : ∑ γ ∈ S₂, fW γ = 84 := by linear_combination hfullW - hsumW_S1
  have hsumA_S1 : ∑ γ ∈ S₁, fA γ = -252 := by rw [Finset.sum_singleton, hfA_e12]
  have hsumA_S2 : ∑ γ ∈ S₂, fA γ = 348 := by linear_combination hfullA - hsumA_S1
  refine ⟨hconn, hsimple, hnbip, heul, hcardE, hgenus, hdisj, huniv,
    Finset.singleton_nonempty e12,
    ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr he12_ne_zero.symm⟩⟩,
    hshift_ne, honeWay, ?_, ?_, ?_, ?_⟩
  · simp only [hcardE, hgenus]
    change (ec bowtieGraph : ℂ) ≠ 1 / ((6 : ℕ) * (2 : ℂ) ^ (2 - 1)) * ∑ γ ∈ S₁, fW γ
    rw [hec4, hsumW_S1]; norm_num
  · simp only [hcardE, hgenus]
    change (ec bowtieGraph : ℂ) ≠ 1 / ((6 : ℕ) * (2 : ℂ) ^ (2 - 1)) * ∑ γ ∈ S₂, fW γ
    rw [hec4, hsumW_S2]; norm_num
  · simp only [hcardE, hgenus]
    change (ec bowtieGraph : ℂ) ≠ 1 / ((6 : ℕ) * (2 : ℂ) ^ (2 - 1)) * ∑ γ ∈ S₁, fA γ
    rw [hec4, hsumA_S1]; norm_num
  · simp only [hcardE, hgenus]
    change (ec bowtieGraph : ℂ) ≠ 1 / ((6 : ℕ) * (2 : ℂ) ^ (2 - 1)) * ∑ γ ∈ S₂, fA γ
    rw [hec4, hsumA_S2]; norm_num

end BowtieCounterexample

end Papers.arxiv_2502_02915
