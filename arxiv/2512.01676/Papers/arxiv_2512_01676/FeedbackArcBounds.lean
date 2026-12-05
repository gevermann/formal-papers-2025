module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Xiangzhou Liu,
   Anders Yeo, Yacong Zhou, "Feedback vertex sets of digraphs with bounded maximum degree",
   arXiv:2512.01676 (v1), https://arxiv.org/abs/2512.01676. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.FeedbackVertexSet
public import PaperLib.Combinatorics.Digraph.FeedbackArcSet
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Bipartite
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import Mathlib.Tactic.Linarith

/-!
# Feedback Arc Set Bounds on Feedback Vertex Numbers for Bounded Maximum Degree

This module formalizes Subsections 2.2, 3.1, and 3.2 of `arXiv:2512.01676v1`, establishing sharp
upper bounds on the feedback vertex number `fvs(D)` via minimum feedback arc sets:

1. **Connected digraphs with `Δ(D) ≤ 4`**: every connected loopless digraph `D` with
   `D.maxTotalDegree ≤ 4` satisfies `fvs(D) ≤ |V| / 2`, unless `D` belongs to `InClassCo`.
2. **Oriented graphs with `Δ(D) ≤ 5`**: every finite oriented graph `D` with
   `D.maxTotalDegree ≤ 5` admits a feedback arc set `F` whose underlying simple graph is bipartite
   (generalizing the connected statement), yielding `fvs(D) ≤ |V| / 2`.
3. **Arbitrary loopless digraphs with `Δ(D) ≤ 5`**: every finite loopless digraph `D` with
   `D.maxTotalDegree ≤ 5` satisfies `fvs(D) ≤ 2 |V| / 3`.

## Main declarations

- `Papers.arxiv_2512_01676.InClassCo`, `inClassCo_def`, `inClassCo_iff`, `inClassCo_of_iso`,
  `InClassCo.isLoopless`, `InClassCo.isSymmetric`, `InClassCo.connected`,
  `InClassCo.maxTotalDegree_eq_four`
- `Papers.arxiv_2512_01676.oddCycleComponentCount`, `oddCycleComponentCount_def`,
  `oddCycleComponentCount_eq_zero_iff`, `oddCycleComponentCount_reverse`,
  `isBipartite_toSimpleGraphInclusive_iff_exists_isBipartiteWith`
- `Papers.arxiv_2512_01676.claim1`, `claim41`, `claim2`
- `Papers.arxiv_2512_01676.thm_fvs4di_nat`, `thm_fvs4di`
- `Papers.arxiv_2512_01676.lemma1`, `thm_fvs5o_nat`, `thm_fvs5o`
- `Papers.arxiv_2512_01676.thm_fvs5di_nat`, `thm_fvs5di`

## Source correspondence

- `main-2.tex` (`arXiv:2512.01676v1`):
  - `\label{4direct}` (Subsection 2.2): `InClassCo`, `oddCycleComponentCount`, `claim41`,
    `claim2`, `thm_fvs4di_nat`, `thm_fvs4di`.
  - `\label{sec:5or}` (Subsection 3.1): `claim1`, `lemma1` (`\label{lemma1}`,
    generalized by omitting the unused connectivity hypothesis), `thm_fvs5o_nat`, `thm_fvs5o`.
  - `\label{sec:5di}` (Subsection 3.2): `thm_fvs5di_nat`, `thm_fvs5di`.

## Formalization notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2512_01676

/-! ### Private Combinatorial Helpers -/

section Helpers

variable {V : Type*}

private lemma ncard_neighborSet_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : (G.neighborSet v).ncard = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
    SimpleGraph.coe_neighborFinset]

private lemma two_le_ncard_of_mem_pair [Finite V] {S : Set V} {a b : V} (hne : a ≠ b)
    (ha : a ∈ S) (hb : b ∈ S) : 2 ≤ S.ncard := by
  rw [← Set.ncard_pair hne]
  exact Set.ncard_le_ncard (fun _ hz ↦ hz.elim (· ▸ ha) (· ▸ hb)) (Set.toFinite S)

private lemma eq_pair_of_mem_of_ncard_eq_two [Finite V] {S : Set V} {a b : V} (hne : a ≠ b)
    (ha : a ∈ S) (hb : b ∈ S) (hcard : S.ncard = 2) : S = {a, b} := by
  refine (Set.eq_of_subset_of_ncard_le (fun z (hz : z ∈ ({a, b} : Set V)) ↦
    hz.elim (· ▸ ha) (· ▸ hb)) ?_ (Set.toFinite S)).symm
  rw [hcard, Set.ncard_pair hne]

private lemma exists_mem_ne_of_ncard_eq_two [Finite V] {S : Set V} {x : V} (hcard : S.ncard = 2) :
    ∃ w ∈ S, w ≠ x := by
  by_contra hno; push Not at hno
  have hle : S.ncard ≤ 1 := by
    rw [← Set.ncard_singleton x]
    exact Set.ncard_le_ncard (fun z hz ↦ hno z hz) (Set.toFinite _)
  omega

private lemma ncard_swap_preimage (F : Set (V × V)) : (Prod.swap ⁻¹' F).ncard = F.ncard := by
  rw [← Set.ncard_image_of_injective _ Prod.swap_injective,
    Set.image_preimage_eq_iff.mpr (by simp [Prod.swap_surjective.range_eq])]

private lemma fin_val_one_odd (k : ℕ) : (1 : Fin (2 * k + 3)).val = 1 := by
  change 1 % (2 * k + 3) = 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_pred_ne_succ {k : ℕ} (i : Fin (2 * k + 3)) : i - 1 ≠ i + 1 := by
  intro h
  have h2 : (1 + 1 : Fin (2 * k + 3)) = 0 := by
    calc (1 + 1 : Fin (2 * k + 3)) = (i + 1) - (i - 1) := by abel
      _ = 0 := sub_eq_zero.mpr h.symm
  have hval := congrArg Fin.val h2
  rw [Fin.val_add, fin_val_one_odd k, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma fin_cycleGraph_adj_iff {k : ℕ} {i j : Fin (2 * k + 3)} :
    (SimpleGraph.cycleGraph (2 * k + 3)).Adj i j ↔ j = i - 1 ∨ j = i + 1 := by
  rw [SimpleGraph.cycleGraph_adj]
  refine ⟨fun h ↦ h.imp (fun h1 ↦ ?_) (fun h2 ↦ ?_), fun h ↦ h.imp (fun h1 ↦ ?_) (fun h2 ↦ ?_)⟩
  · calc j = i - (i - j) := by abel
      _ = i - 1 := by rw [h1]
  · calc j = i + (j - i) := by abel
      _ = i + 1 := by rw [h2]
  · rw [h1]; abel
  · rw [h2]; abel

private lemma fin_val_nsmul_one {k : ℕ} (x : Fin (2 * k + 3)) :
    x.val • (1 : Fin (2 * k + 3)) = x := by
  have haux : ∀ n : ℕ, n < 2 * k + 3 → (n • (1 : Fin (2 * k + 3))).val = n := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [succ_nsmul, Fin.val_add, ih (by omega), fin_val_one_odd k, Nat.mod_eq_of_lt hn]
  exact Fin.ext (haux x.val x.isLt)

end Helpers

/-! ### Section 1: The Class `InClassCo` of Bidirected Odd Cycles -/

section ClassCo

variable {V W : Type*}

/-- The class of digraphs obtained from an undirected odd cycle `C_{2k+3}` by replacing each edge
with a directed 2-cycle (pair of opposite arcs). -/
def InClassCo (D : Digraph V) : Prop :=
  ∃ k : ℕ, Nonempty (D.Iso (SimpleGraph.cycleGraph (2 * k + 3)).toDigraph)

/-- Definitional unfolding of `InClassCo`. -/
lemma inClassCo_def (D : Digraph V) :
    InClassCo D = ∃ k : ℕ, Nonempty (D.Iso (SimpleGraph.cycleGraph (2 * k + 3)).toDigraph) := by
  rfl

/-- Characterization of `InClassCo`. -/
@[simp, grind =] theorem inClassCo_iff {D : Digraph V} :
    InClassCo D ↔ ∃ k : ℕ, Nonempty (D.Iso (SimpleGraph.cycleGraph (2 * k + 3)).toDigraph) := by
  rfl

/-- Membership in `InClassCo` is preserved by digraph isomorphisms. -/
theorem inClassCo_of_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (hD : InClassCo D) :
    InClassCo E := by
  obtain ⟨k, ⟨ψ⟩⟩ := hD; exact ⟨k, ⟨φ.symm.trans ψ⟩⟩

/-- Every digraph in `InClassCo` is loopless. -/
theorem InClassCo.isLoopless {D : Digraph V} (hD : InClassCo D) : D.IsLoopless := by
  obtain ⟨k, ⟨φ⟩⟩ := hD
  exact φ.isLoopless_iff.mpr (SimpleGraph.cycleGraph (2 * k + 3)).isLoopless_toDigraph

/-- Every digraph in `InClassCo` is symmetric. -/
theorem InClassCo.isSymmetric {D : Digraph V} (hD : InClassCo D) : D.IsSymmetric := by
  obtain ⟨k, ⟨φ⟩⟩ := hD
  exact fun _ _ huv ↦ φ.map_rel_iff.mp
    ((SimpleGraph.cycleGraph (2 * k + 3)).isSymmetric_toDigraph (φ.map_rel_iff.mpr huv))

/-- Every digraph in `InClassCo` has a connected inclusive underlying simple graph. -/
theorem InClassCo.connected {D : Digraph V} (hD : InClassCo D) :
    D.toSimpleGraphInclusive.Connected := by
  obtain ⟨k, ⟨φ⟩⟩ := hD
  let G := SimpleGraph.cycleGraph (2 * k + 3)
  have hGconn : G.Connected := SimpleGraph.connected_cycleGraph_add_one
  have : Nonempty V := ⟨φ.symm 0⟩
  let e : D.toSimpleGraphInclusive ≃g G :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        simpa [G] using φ.toSimpleGraphInclusive_adj_iff (u := u) (v := v) }
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := hGconn.preconnected (e u) (e v)
  exact ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩

/-- Every finite digraph in `InClassCo` has maximum total degree `4`. -/
theorem InClassCo.maxTotalDegree_eq_four [Fintype V] {D : Digraph V} (hD : InClassCo D) :
    D.maxTotalDegree = 4 := by
  classical
  obtain ⟨k, ⟨φ⟩⟩ := hD
  let G := SimpleGraph.cycleGraph (2 * k + 3)
  have hdeg : ∀ v : Fin (2 * k + 3), G.toDigraph.totalDegree v = 4 := fun v ↦ by
    have hGdeg : G.degree v = 2 := SimpleGraph.cycleGraph_degree_three_le
    have hout : G.toDigraph.outDegree v = 2 := by
      rw [Digraph.outDegree_eq_ncard]; exact (ncard_neighborSet_eq_degree G v).trans hGdeg
    have hin : G.toDigraph.inDegree v = 2 := by
      rw [Digraph.inDegree_eq_ncard,
        (show G.toDigraph.inNeighborSet v = G.neighborSet v by ext u; exact G.adj_comm u v)]
      exact (ncard_neighborSet_eq_degree G v).trans hGdeg
    rw [Digraph.totalDegree_def, hout, hin]
  rw [← φ.maxTotalDegree_eq]
  exact le_antisymm (Digraph.maxTotalDegree_le_iff.mpr fun v ↦ (hdeg v).le)
    ((hdeg 0).symm.le.trans (G.toDigraph.totalDegree_le_maxTotalDegree 0))

end ClassCo

/-! ### Section 2: Odd-Cycle Component Count and Bipartiteness Bridge -/

section OddCycleComponents

variable {V : Type*}

/-- For an arc set `F ⊆ V × V`, the number of non-bipartite connected components of the inclusive
underlying simple graph `(Digraph.ofArcSet F).toSimpleGraphInclusive`. When `Digraph.ofArcSet F`
is oriented with maximum total degree at most `2`, these components are precisely the odd cycles of
`Digraph.ofArcSet F`. -/
noncomputable def oddCycleComponentCount (F : Set (V × V)) : ℕ :=
  {C : (Digraph.ofArcSet F).toSimpleGraphInclusive.ConnectedComponent |
    ¬ ((Digraph.ofArcSet F).toSimpleGraphInclusive.induce C.supp).IsBipartite}.ncard

/-- Definitional unfolding of `oddCycleComponentCount`. -/
lemma oddCycleComponentCount_def (F : Set (V × V)) :
    oddCycleComponentCount F =
      {C : (Digraph.ofArcSet F).toSimpleGraphInclusive.ConnectedComponent |
        ¬ ((Digraph.ofArcSet F).toSimpleGraphInclusive.induce C.supp).IsBipartite}.ncard := by
  rfl

private lemma oddCycleComponentCount_eq_of_graph_eq {F₁ F₂ : Set (V × V)}
    (h : (Digraph.ofArcSet F₁).toSimpleGraphInclusive =
      (Digraph.ofArcSet F₂).toSimpleGraphInclusive) :
    oddCycleComponentCount F₁ = oddCycleComponentCount F₂ := by
  rw [oddCycleComponentCount_def, oddCycleComponentCount_def]
  generalize (Digraph.ofArcSet F₁).toSimpleGraphInclusive = G₁ at h ⊢
  subst h; rfl

private lemma isBipartite_iff_forall_connectedComponent (G : SimpleGraph V) :
    G.IsBipartite ↔ ∀ C : G.ConnectedComponent, (G.induce C.supp).IsBipartite := by
  classical
  constructor
  · intro hG C
    rw [SimpleGraph.isBipartite_iff_not_exists_odd_isCycle] at hG ⊢
    rintro ⟨a, c, hc, hodd⟩
    exact hG ⟨a.1, c.map (SimpleGraph.Embedding.induce C.supp).toHom,
      hc.map Subtype.val_injective, by convert hodd using 1; exact c.length_map _⟩
  · intro hall
    rw [SimpleGraph.isBipartite_iff_not_exists_odd_isCycle]
    rintro ⟨a, c, hc, hodd⟩
    let C := G.connectedComponentMk a
    have hmem : ∀ x ∈ c.support, x ∈ C.supp := fun x hx ↦
      (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mpr
        (SimpleGraph.ConnectedComponent.sound (c.takeUntil x hx).reachable).symm
    let c' : (G.induce C.supp).Walk ⟨a, by simp [C]⟩ ⟨a, by simp [C]⟩ := c.induce C.supp hmem
    have hmap : c'.map (SimpleGraph.Embedding.induce C.supp).toHom = c := by simp [c']
    have hc' : c'.IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective Subtype.val_injective).mp (hmap.symm ▸ hc)
    have hlen : c'.length = c.length :=
      (SimpleGraph.Walk.length_map _ c').symm.trans (congrArg SimpleGraph.Walk.length hmap)
    exact (SimpleGraph.isBipartite_iff_not_exists_odd_isCycle.mp (hall C))
      ⟨⟨a, by simp [C]⟩, c', hc', hlen ▸ hodd⟩

/-- On a finite vertex type, `oddCycleComponentCount F = 0` if and only if the underlying simple
graph of `Digraph.ofArcSet F` is bipartite. -/
theorem oddCycleComponentCount_eq_zero_iff [Finite V] {F : Set (V × V)} :
    oddCycleComponentCount F = 0 ↔ (Digraph.ofArcSet F).toSimpleGraphInclusive.IsBipartite := by
  rw [oddCycleComponentCount_def, Set.ncard_eq_zero (Set.toFinite _),
    Set.eq_empty_iff_forall_notMem, isBipartite_iff_forall_connectedComponent]
  simp

/-- Reversing all arcs in `F` leaves `oddCycleComponentCount F` unchanged. -/
@[simp] theorem oddCycleComponentCount_reverse (F : Set (V × V)) :
    oddCycleComponentCount (Prod.swap ⁻¹' F) = oddCycleComponentCount F :=
  oddCycleComponentCount_eq_of_graph_eq <| by
    change (Digraph.ofArcSet F).reverse.toSimpleGraphInclusive = _
    exact Digraph.toSimpleGraphInclusive_reverse _

/-- For a loopless digraph `H`, bipartiteness of `H.toSimpleGraphInclusive` is equivalent to the
existence of a bipartition `H.IsBipartiteWith U W`. -/
theorem isBipartite_toSimpleGraphInclusive_iff_exists_isBipartiteWith {H : Digraph V}
    (hH : H.IsLoopless) :
    H.toSimpleGraphInclusive.IsBipartite ↔ ∃ U W : Set V, H.IsBipartiteWith U W := by
  constructor
  · intro hbip
    obtain ⟨U, W, hUW⟩ := hbip.exists_isBipartiteWith
    refine ⟨U, Uᶜ, disjoint_compl_right, Set.union_compl_self U, fun u v huv ↦ ?_⟩
    rcases hUW.mem_of_adj ⟨hH.ne_of_adj huv, .inl huv⟩ with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact .inl ⟨hu, Set.disjoint_right.mp hUW.disjoint hv⟩
    · exact .inr ⟨Set.disjoint_right.mp hUW.disjoint hu, hv⟩
  · rintro ⟨_, _, hUW⟩; exact hUW.isBipartite

private lemma two_mul_fvs_le_card_of_bipartite_feedbackArcSet [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {F : Set (V × V)} (hF : D.IsFeedbackArcSet F)
    (hbip : (Digraph.ofArcSet F).toSimpleGraphInclusive.IsBipartite) :
    2 * D.feedbackVertexNumber ≤ Fintype.card V := by
  obtain ⟨U, W, hUW⟩ := hbip.exists_isBipartiteWith
  have hfvsU := Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet
    (Digraph.IsFeedbackVertexSet.of_feedbackArcSet_vertexCover hD hF fun _ _ huv ↦
      (hUW.mem_of_adj huv).elim (fun h ↦ .inl h.1) (fun h ↦ .inr h.2))
  have hfvsW := Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet
    (Digraph.IsFeedbackVertexSet.of_feedbackArcSet_vertexCover hD hF fun _ _ huv ↦
      (hUW.mem_of_adj huv).elim (fun h ↦ .inr h.2) (fun h ↦ .inl h.1))
  have hsum : U.ncard + W.ncard ≤ Fintype.card V := by
    rw [← Set.ncard_union_eq hUW.disjoint (Set.toFinite U) (Set.toFinite W)]
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ (U ∪ W)) Set.finite_univ
  omega

end OddCycleComponents

/-! ### Section 3: Minimum Feedback Arc Sets and Local Arc Replacements -/

section MinFeedbackArcSet

variable {V : Type*}

private lemma isOriented_ofArcSet_of_min_feedbackArcSet [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {F : Set (V × V)} (hF : D.IsFeedbackArcSet F)
    (hmin : F.ncard = D.feedbackArcNumber) : (Digraph.ofArcSet F).IsOriented := by
  intro u v huv hvu
  obtain ⟨l, hl⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp hF.isAcyclic_sdiff
  have hdrop : ∀ {a b : V}, (a, b) ∈ F → @LT.lt V l.toLT a b → False := fun {a b} hab hlt ↦ by
    let F' : Set (V × V) := F \ {(a, b)}
    have hF' : D.IsFeedbackArcSet F' := by
      refine ⟨Set.sdiff_subset.trans hF.subset_arcSet,
        Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨l, fun x y hxy ↦ ?_⟩⟩
      by_cases hmem : (x, y) ∈ F
      · rcases Prod.mk.inj (by_contra fun hneq ↦ hxy.2 ⟨hmem, hneq⟩ : (x, y) = (a, b)) with
          ⟨rfl, rfl⟩
        exact hlt
      · exact hl ⟨hxy.1, hmem⟩
    have hle := Digraph.feedbackArcNumber_le_of_isFeedbackArcSet hF'
    have hcard : F'.ncard + 1 = F.ncard := by
      rw [← Set.ncard_insert_of_notMem (a := (a, b)) (by simp [F']) (Set.toFinite F'),
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem hab]
    omega
  rcases @lt_or_gt_of_ne V l u v (hD.ne_of_adj (hF.subset_arcSet huv)) with hlt | hgt
  · exact hdrop huv hlt
  · exact hdrop hvu hgt

private lemma totalDegree_eq_simpleGraph_degree [Fintype V] {H : Digraph V} (hH : H.IsOriented)
    [DecidableRel H.toSimpleGraphInclusive.Adj] (v : V) :
    H.totalDegree v = H.toSimpleGraphInclusive.degree v := by
  rw [Digraph.totalDegree_def]
  exact Digraph.IsOrientationOf.outDegree_add_inDegree ⟨hH, rfl⟩ v

private lemma isFeedbackArcSet_replace_out_with_in {D : Digraph V} {F : Set (V × V)}
    (hF : D.IsFeedbackArcSet F) (v : V) :
    D.IsFeedbackArcSet ((F \ {e : V × V | e.1 = v}) ∪ {e : V × V | D.Adj e.1 e.2 ∧ e.2 = v}) := by
  let F' := (F \ {e : V × V | e.1 = v}) ∪ {e : V × V | D.Adj e.1 e.2 ∧ e.2 = v}
  refine ⟨Set.union_subset (Set.sdiff_subset.trans hF.subset_arcSet) (fun _ hp ↦ hp.1), ?_⟩
  let H' := D \ Digraph.ofArcSet F'
  let H := D \ Digraph.ofArcSet F
  have hne_end : ∀ {a b : V}, TransGen H'.Adj a b → b ≠ v := fun hab ↦ by
    induction hab with
    | single h => exact fun hb ↦ h.2 (Or.inr ⟨h.1, hb⟩)
    | tail _ h _ => exact fun hb ↦ h.2 (Or.inr ⟨h.1, hb⟩)
  have hstep : ∀ {a b : V}, a ≠ v → H'.Adj a b → H.Adj a b := fun ha hab ↦
    ⟨hab.1, fun hmem ↦ hab.2 (Or.inl ⟨hmem, ha⟩)⟩
  have hlift : ∀ {a b : V}, TransGen H'.Adj a b → a ≠ v → TransGen H.Adj a b := fun hab ha ↦ by
    induction hab with
    | single h => exact .single (hstep ha h)
    | tail h1 h2 ih => exact ih.tail (hstep (hne_end h1) h2)
  exact fun x hxx ↦ hF.isAcyclic_sdiff x (hlift hxx (hne_end hxx))

private lemma ncard_arcs_fst [Fintype V] (H : Digraph V) (v : V) :
    ({e : V × V | H.Adj e.1 e.2 ∧ e.1 = v}).ncard = H.outDegree v := by
  rw [Digraph.outDegree_eq_ncard]
  have himg : {e : V × V | H.Adj e.1 e.2 ∧ e.1 = v} = (fun w ↦ (v, w)) '' H.outNeighborSet v := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Digraph.mem_outNeighborSet_iff, Prod.mk.injEq]
    exact ⟨fun ⟨h, ha⟩ ↦ ⟨b, ha ▸ h, ha.symm, rfl⟩,
      fun ⟨_, hw, ha, hb⟩ ↦ ⟨ha ▸ hb ▸ hw, ha.symm⟩⟩
  rw [himg, Set.ncard_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]

private lemma ncard_arcs_snd [Fintype V] (H : Digraph V) (v : V) :
    ({e : V × V | H.Adj e.1 e.2 ∧ e.2 = v}).ncard = H.inDegree v := by
  rw [Digraph.inDegree_eq_ncard]
  have himg : {e : V × V | H.Adj e.1 e.2 ∧ e.2 = v} = (fun u ↦ (u, v)) '' H.inNeighborSet v := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Digraph.mem_inNeighborSet_iff, Prod.mk.injEq]
    exact ⟨fun ⟨h, hb⟩ ↦ ⟨a, hb ▸ h, rfl, hb.symm⟩,
      fun ⟨_, hu, ha, hb⟩ ↦ ⟨ha ▸ hb ▸ hu, hb.symm⟩⟩
  rw [himg, Set.ncard_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1]

private lemma ncard_replace_out_with_in_add_totalDegree [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {F : Set (V × V)} (hF : D.IsFeedbackArcSet F) (v : V) :
    ((F \ {e : V × V | e.1 = v}) ∪ {e : V × V | D.Adj e.1 e.2 ∧ e.2 = v}).ncard +
      (Digraph.ofArcSet F).totalDegree v = F.ncard + D.inDegree v := by
  let Fout : Set (V × V) := {e : V × V | (Digraph.ofArcSet F).Adj e.1 e.2 ∧ e.1 = v}
  let Fin_ : Set (V × V) := {e : V × V | (Digraph.ofArcSet F).Adj e.1 e.2 ∧ e.2 = v}
  let Foth : Set (V × V) := {e ∈ F | e.1 ≠ v ∧ e.2 ≠ v}
  let Din : Set (V × V) := {e : V × V | D.Adj e.1 e.2 ∧ e.2 = v}
  have hF_split : F = Foth ∪ (Fout ∪ Fin_) := by
    ext ⟨a, b⟩
    simp only [Foth, Fout, Fin_, Digraph.ofArcSet_adj, Set.mem_union, Set.mem_ofPred_eq]
    by_cases ha : a = v <;> by_cases hb : b = v <;> tauto
  have hdisj_oi : Disjoint Fout Fin_ := Set.disjoint_left.mpr fun e h1 h2 ↦
    hD.ne_of_adj (hF.subset_arcSet h1.1) (h1.2.trans h2.2.symm)
  have hdisj_oth : Disjoint Foth (Fout ∪ Fin_) := Set.disjoint_left.mpr fun _ h1 h2 ↦
    h2.elim (fun h ↦ h1.2.1 h.2) (fun h ↦ h1.2.2 h.2)
  have hdisj_F' : Disjoint Foth Din := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2 h2.2
  have hF'_eq : (F \ {e : V × V | e.1 = v}) ∪ Din = Foth ∪ Din := by
    ext ⟨a, b⟩
    simp only [Foth, Din, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hmem, hne⟩ | ⟨hadj, hb⟩)
      · by_cases hb : b = v
        · exact Or.inr ⟨hF.subset_arcSet hmem, hb⟩
        · exact Or.inl ⟨hmem, hne, hb⟩
      · exact Or.inr ⟨hadj, hb⟩
    · rintro (⟨hmem, ha, _⟩ | ⟨hadj, hb⟩)
      exacts [Or.inl ⟨hmem, ha⟩, Or.inr ⟨hadj, hb⟩]
  have hF_card : F.ncard = Foth.ncard + (Digraph.ofArcSet F).totalDegree v := by
    conv_lhs => rw [hF_split]
    rw [Set.ncard_union_eq hdisj_oth (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisj_oi (Set.toFinite _) (Set.toFinite _),
      ncard_arcs_fst, ncard_arcs_snd, Digraph.totalDegree_def]
  have hF'_card : ((F \ {e : V × V | e.1 = v}) ∪ Din).ncard = Foth.ncard + D.inDegree v := by
    rw [hF'_eq, Set.ncard_union_eq hdisj_F' (Set.toFinite _) (Set.toFinite _), ncard_arcs_snd]
  change ((F \ {e : V × V | e.1 = v}) ∪ Din).ncard + (Digraph.ofArcSet F).totalDegree v = _
  omega

private lemma totalDegree_le_inDegree_of_min_feedbackArcSet [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {F : Set (V × V)} (hF : D.IsFeedbackArcSet F)
    (hmin : F.ncard = D.feedbackArcNumber) (v : V) :
    (Digraph.ofArcSet F).totalDegree v ≤ D.inDegree v := by
  have hle := Digraph.feedbackArcNumber_le_of_isFeedbackArcSet
    (isFeedbackArcSet_replace_out_with_in hF v)
  have heq := ncard_replace_out_with_in_add_totalDegree hD hF v
  omega

private lemma totalDegree_le_outDegree_of_min_feedbackArcSet [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {F : Set (V × V)} (hF : D.IsFeedbackArcSet F)
    (hmin : F.ncard = D.feedbackArcNumber) (v : V) :
    (Digraph.ofArcSet F).totalDegree v ≤ D.outDegree v := by
  have hrev := totalDegree_le_inDegree_of_min_feedbackArcSet (D := D.reverse)
    (Digraph.isLoopless_reverse_iff.mpr hD) (Digraph.isFeedbackArcSet_reverse_iff.mpr hF)
    (by rw [ncard_swap_preimage, hmin, Digraph.feedbackArcNumber_reverse]) v
  change (Digraph.ofArcSet F).reverse.totalDegree v ≤ D.reverse.inDegree v at hrev
  simpa [Digraph.totalDegree_reverse, Digraph.inDegree_reverse] using hrev

/-- Every minimum feedback arc set `F` of a finite loopless digraph `D` with `Δ(D) ≤ 5` induces a
subdigraph of maximum total degree at most `2`. -/
theorem claim1 [Fintype V] {D : Digraph V} (hD : D.IsLoopless) (hΔ : D.maxTotalDegree ≤ 5)
    {F : Set (V × V)} (hF : D.IsFeedbackArcSet F) (hmin : F.ncard = D.feedbackArcNumber) :
    (Digraph.ofArcSet F).maxTotalDegree ≤ 2 := by
  rw [Digraph.maxTotalDegree_le_iff]; intro v
  have hin := totalDegree_le_inDegree_of_min_feedbackArcSet hD hF hmin v
  have hout := totalDegree_le_outDegree_of_min_feedbackArcSet hD hF hmin v
  have htot : D.outDegree v + D.inDegree v ≤ 5 := by
    rw [← Digraph.totalDegree_def]; exact (D.totalDegree_le_maxTotalDegree v).trans hΔ
  omega

/-- Every minimum feedback arc set `F` of a finite loopless digraph `D` with `Δ(D) ≤ 4` satisfies
`Δ(D[F]) ≤ 2`, and every vertex of total degree `2` in `D[F]` has `d^+_D(v) = d^-_D(v) = 2`. -/
theorem claim41 [Fintype V] {D : Digraph V} (hD : D.IsLoopless) (hΔ : D.maxTotalDegree ≤ 4)
    {F : Set (V × V)} (hF : D.IsFeedbackArcSet F) (hmin : F.ncard = D.feedbackArcNumber) :
    (Digraph.ofArcSet F).maxTotalDegree ≤ 2 ∧
      ∀ v : V, (Digraph.ofArcSet F).totalDegree v = 2 → D.outDegree v = 2 ∧ D.inDegree v = 2 := by
  refine ⟨claim1 hD (hΔ.trans (by decide)) hF hmin, fun v hv ↦ ?_⟩
  have hin := totalDegree_le_inDegree_of_min_feedbackArcSet hD hF hmin v
  have hout := totalDegree_le_outDegree_of_min_feedbackArcSet hD hF hmin v
  have htot : D.outDegree v + D.inDegree v ≤ 4 := by
    rw [← Digraph.totalDegree_def]; exact (D.totalDegree_le_maxTotalDegree v).trans hΔ
  omega

private lemma isFeedbackArcSet_single_replace_in [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    {F : Set (V × V)} (hF : D.IsFeedbackArcSet F) (hmin : F.ncard = D.feedbackArcNumber)
    {v x u w : V} (hinF : (Digraph.ofArcSet F).inDegree v = 1)
    (houtF : (Digraph.ofArcSet F).outDegree v = 1) (hinD : D.inDegree v = 2)
    (hxv : (x, v) ∈ F) (hvu : (v, u) ∈ F) (hwv : D.Adj w v) (hwx : w ≠ x) :
    D.IsFeedbackArcSet (insert (w, v) (F \ {(v, u)})) ∧
      (insert (w, v) (F \ {(v, u)})).ncard = D.feedbackArcNumber := by
  have hout_eq : (Digraph.ofArcSet F).outNeighborSet v = {u} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨hvu, fun y hy ↦ by_contra fun hne ↦ ?_⟩
    have : 2 ≤ (Digraph.ofArcSet F).outDegree v := by
      rw [Digraph.outDegree_eq_ncard]; exact two_le_ncard_of_mem_pair hne hy hvu
    omega
  have hinD_eq : D.inNeighborSet v = {x, w} :=
    eq_pair_of_mem_of_ncard_eq_two hwx.symm (hF.subset_arcSet hxv) hwv
      (by rw [← Digraph.inDegree_eq_ncard, hinD])
  have hrep_eq :
      (F \ {e : V × V | e.1 = v}) ∪ {e : V × V | D.Adj e.1 e.2 ∧ e.2 = v} =
        insert (w, v) (F \ {(v, u)}) := by
    ext ⟨a, b⟩
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro (⟨hmem, ha⟩ | ⟨hadj, hb⟩)
      · exact Or.inr ⟨hmem, fun ⟨h1, _⟩ ↦ ha h1⟩
      · subst hb
        have ha : a ∈ ({x, w} : Set V) := hinD_eq ▸ hadj
        rcases ha with rfl | rfl
        · exact Or.inr ⟨hxv, fun ⟨h1, _⟩ ↦ hD.ne_of_adj (hF.subset_arcSet hxv) h1⟩
        · exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hmem, hne⟩)
      · exact Or.inr ⟨hwv, rfl⟩
      · by_cases ha : a = v
        · subst ha
          have hb : b = u := Set.mem_singleton_iff.mp (hout_eq ▸ hmem)
          exact (hne ⟨rfl, hb⟩).elim
        · exact Or.inl ⟨hmem, ha⟩
  have hF' := isFeedbackArcSet_replace_out_with_in hF v
  have heq := ncard_replace_out_with_in_add_totalDegree hD hF v
  rw [hrep_eq] at hF' heq
  have htotF : (Digraph.ofArcSet F).totalDegree v = 2 := by
    rw [Digraph.totalDegree_def, houtF, hinF]
  exact ⟨hF', by omega⟩

end MinFeedbackArcSet

/-! ### Section 4: Odd Cycles and Arc Swaps in Maximum-Degree-2 Subgraphs -/

section DegreeTwoCycles

variable {V : Type*}

private lemma cycle_degree_two_and_supp_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ z : V, G.degree z ≤ 2) {a : V} {c : G.Walk a a} (hc : c.IsCycle) :
    (∀ z ∈ c.support, G.degree z = 2 ∧ ∀ y : V, G.Adj z y → y ∈ c.support) ∧
      (G.connectedComponentMk a).supp = {z : V | z ∈ c.support} := by
  classical
  have hlocal : ∀ z ∈ c.support, G.degree z = 2 ∧ ∀ y : V, G.Adj z y → y ∈ c.support := by
    intro z hz
    let c' : G.Walk z z := c.rotate z hz
    have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hz).mpr hc
    have hge : 2 ≤ G.degree z := by
      rw [← ncard_neighborSet_eq_degree]
      exact two_le_ncard_of_mem_pair hc'.snd_ne_penultimate
        (c'.adj_snd hc'.not_nil) (c'.adj_penultimate hc'.not_nil).symm
    have heq2 : G.degree z = 2 := le_antisymm (hdeg z) hge
    have hnb_eq : G.neighborSet z = {c'.snd, c'.penultimate} :=
      eq_pair_of_mem_of_ncard_eq_two hc'.snd_ne_penultimate
        (c'.adj_snd hc'.not_nil) (c'.adj_penultimate hc'.not_nil).symm
        ((ncard_neighborSet_eq_degree G z).trans heq2)
    refine ⟨heq2, fun y hy ↦ ?_⟩
    have hy' : y ∈ ({c'.snd, c'.penultimate} : Set V) := hnb_eq ▸ hy
    have hrot : ∀ w, w ∈ c'.support ↔ w ∈ c.support := fun _ ↦
      SimpleGraph.Walk.mem_support_rotate_iff c z hz
    rcases hy' with rfl | rfl
    · exact (hrot c'.snd).mp (c'.getVert_mem_support 1)
    · exact (hrot c'.penultimate).mp
        (List.mem_of_mem_dropLast (SimpleGraph.Walk.penultimate_mem_dropLast_support hc'.not_nil))
  refine ⟨hlocal, ?_⟩
  ext z
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_ofPred_eq,
    SimpleGraph.ConnectedComponent.eq]
  refine ⟨fun ⟨p⟩ ↦ ?_, fun hz ↦ (c.takeUntil z hz).reachable.symm⟩
  have hwalk : ∀ {x y : V}, G.Walk x y → x ∈ c.support → y ∈ c.support := by
    intro x y q hx; induction q with
    | nil => exact hx
    | cons hadj _ ih => exact ih ((hlocal _ hx).2 _ hadj)
  exact hwalk p.reverse c.start_mem_support

private lemma degree_eq_two_of_mem_nonBipartite_supp [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ z : V, G.degree z ≤ 2) {C : G.ConnectedComponent}
    (hnb : ¬ (G.induce C.supp).IsBipartite) :
    ∀ z ∈ C.supp, G.degree z = 2 := by
  rw [SimpleGraph.isBipartite_iff_not_exists_odd_isCycle] at hnb
  push Not at hnb
  obtain ⟨a, c, hc, _⟩ := hnb
  have hcmap : (c.map (SimpleGraph.Embedding.induce C.supp).toHom).IsCycle :=
    hc.map Subtype.val_injective
  have hCeq : G.connectedComponentMk a.1 = C :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff C a.1).mp a.2
  have ⟨hloc, hsupp⟩ := cycle_degree_two_and_supp_eq hdeg hcmap
  change (G.connectedComponentMk a.1).supp = _ at hsupp
  intro z hz
  rw [← hCeq, hsupp] at hz
  exact (hloc z hz).1

private lemma exists_inDeg_one_outDeg_one_of_nonBipartite_component [Fintype V] {H : Digraph V}
    (hH : H.IsOriented) (hΔ : H.maxTotalDegree ≤ 2)
    {C : H.toSimpleGraphInclusive.ConnectedComponent}
    (hnb : ¬ (H.toSimpleGraphInclusive.induce C.supp).IsBipartite) :
    ∃ v ∈ C.supp, H.inDegree v = 1 ∧ H.outDegree v = 1 := by
  classical
  have hdeg : ∀ z : V, H.toSimpleGraphInclusive.degree z ≤ 2 := fun z ↦ by
    rw [← totalDegree_eq_simpleGraph_degree hH z]
    exact (H.totalDegree_le_maxTotalDegree z).trans hΔ
  have hdeg2 : ∀ z ∈ C.supp, H.totalDegree z = 2 := fun z hz ↦ by
    rw [totalDegree_eq_simpleGraph_degree hH z]
    exact degree_eq_two_of_mem_nonBipartite_supp hdeg hnb z hz
  by_contra hno; push Not at hno
  have hor0 : ∀ z ∈ C.supp, H.inDegree z = 0 ∨ H.outDegree z = 0 := fun z hz ↦ by
    have htot := hdeg2 z hz; rw [Digraph.totalDegree_def] at htot; have := hno z hz; omega
  let U : Set C.supp := {z : C.supp | H.inDegree z.1 = 0}
  let W : Set C.supp := {z : C.supp | H.outDegree z.1 = 0}
  have hbip : (H.toSimpleGraphInclusive.induce C.supp).IsBipartiteWith U W := by
    refine ⟨Set.disjoint_left.mpr fun z hzU hzW ↦ ?_, fun u v huv ↦ ?_⟩
    · have htot := hdeg2 z.1 z.2; rw [Digraph.totalDegree_def] at htot
      change H.inDegree z.1 = 0 at hzU; change H.outDegree z.1 = 0 at hzW; omega
    · rcases huv.2 with hadj | hadj
      · exact Or.inl
          ⟨(hor0 u.1 u.2).resolve_right (Nat.ne_of_gt (Digraph.outDegree_pos_iff.mpr ⟨v.1, hadj⟩)),
           (hor0 v.1 v.2).resolve_left (Nat.ne_of_gt (Digraph.inDegree_pos_iff.mpr ⟨u.1, hadj⟩))⟩
      · exact Or.inr
          ⟨(hor0 u.1 u.2).resolve_left (Nat.ne_of_gt (Digraph.inDegree_pos_iff.mpr ⟨v.1, hadj⟩)),
           (hor0 v.1 v.2).resolve_right (Nat.ne_of_gt (Digraph.outDegree_pos_iff.mpr ⟨u.1, hadj⟩))⟩
  exact hnb hbip.isBipartite

private lemma reachable_of_delete_cycle_edge [Fintype V] {G G' : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ z : V, G.degree z ≤ 2) {a v u : V} {c : G.Walk a a}
    (hc : c.IsCycle) (hv : v ∈ c.support) (hvu : G.Adj v u)
    (hkeep : ∀ x y : V, G.Adj x y → s(x, y) ≠ s(v, u) → G'.Adj x y) :
    ∀ z ∈ c.support, G'.Reachable u z := by
  classical
  let c₁ : G.Walk v v := c.rotate v hv
  have hc₁ : c₁.IsCycle := (SimpleGraph.Walk.isCycle_rotate hv).mpr hc
  have hrot_supp : ∀ z, z ∈ c₁.support ↔ z ∈ c.support := fun _ ↦
    SimpleGraph.Walk.mem_support_rotate_iff c v hv
  have hnb_eq : G.neighborSet v = {c₁.snd, c₁.penultimate} :=
    eq_pair_of_mem_of_ncard_eq_two hc₁.snd_ne_penultimate
      (c₁.adj_snd hc₁.not_nil) (c₁.adj_penultimate hc₁.not_nil).symm
      ((ncard_neighborSet_eq_degree G v).trans ((cycle_degree_two_and_supp_eq hdeg hc).1 v hv).1)
  have hu_or : u = c₁.snd ∨ u = c₁.penultimate := by
    have hu : u ∈ G.neighborSet v := hvu; rwa [hnb_eq] at hu
  have hpath : ∀ (c₂ : G.Walk v v), c₂.IsCycle → c₂.snd = u →
      (∀ z, z ∈ c₂.support ↔ z ∈ c.support) → ∀ z ∈ c.support, G'.Reachable u z := by
    intro c₂ hc₂ hsnd hsupp z hz
    cases c₂ with
    | nil => exact (hc₂.ne_nil rfl).elim
    | @cons _ w _ hvw p =>
      have hw : w = u := by simpa [SimpleGraph.Walk.snd] using hsnd
      subst hw
      have hne_edge : s(v, w) ∉ p.edges := (List.nodup_cons.mp hc₂.edges_nodup).1
      have htrans : ∀ e ∈ p.edges, e ∈ G'.edgeSet := fun e he ↦ by
        have heG : e ∈ G.edgeSet := p.edges_subset_edgeSet he
        induction e using Sym2.ind with
        | _ x y => exact hkeep x y heG (fun heq ↦ hne_edge (heq ▸ he))
      let p' : G'.Walk w v := p.transfer G' htrans
      have hz' : z ∈ p'.support := by
        rw [SimpleGraph.Walk.support_transfer]
        have hz2 : z ∈ (SimpleGraph.Walk.cons hvw p).support := (hsupp z).mpr hz
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz2
        exact hz2.elim (fun h ↦ h ▸ p.end_mem_support) id
      exact (p'.takeUntil z hz').reachable
  rcases hu_or with hu1 | hu2
  · exact hpath c₁ hc₁ hu1.symm hrot_supp
  · refine hpath c₁.reverse hc₁.reverse ?_ (fun z ↦ ?_)
    · rw [← SimpleGraph.Walk.penultimate_reverse, SimpleGraph.Walk.reverse_reverse]; exact hu2.symm
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, hrot_supp]

private lemma replace_arc_graph_props [Fintype V] {F : Set (V × V)} {v x u w : V}
    (horF : (Digraph.ofArcSet F).IsOriented)
    (hinF : (Digraph.ofArcSet F).inDegree v = 1) (houtF : (Digraph.ofArcSet F).outDegree v = 1)
    (hxv : (x, v) ∈ F) (hvu : (v, u) ∈ F) (hwv : w ≠ v) (hwx : w ≠ x) (hwu : w ≠ u) :
    let G := (Digraph.ofArcSet F).toSimpleGraphInclusive
    let G' := (Digraph.ofArcSet (insert (w, v) (F \ {(v, u)}))).toSimpleGraphInclusive
    (∀ a b : V, G'.Adj a b ↔ (G.Adj a b ∧ s(a, b) ≠ s(v, u)) ∨ s(a, b) = s(w, v)) ∧
      (G'.neighborSet w).ncard = (G.neighborSet w).ncard + 1 ∧
      (G'.neighborSet u).ncard + 1 = (G.neighborSet u).ncard := by
  intro G G'
  have huv_ne : v ≠ u := horF.isLoopless.ne_of_adj hvu
  have hnot_uv : (u, v) ∉ F := horF.not_adj_symm hvu
  have hnot_wv : (w, v) ∉ F := fun h ↦ by
    have : 2 ≤ (Digraph.ofArcSet F).inDegree v := by
      rw [Digraph.inDegree_eq_ncard]; exact two_le_ncard_of_mem_pair hwx.symm hxv h
    omega
  have hnot_vw : (v, w) ∉ F := fun h ↦ by
    have : 2 ≤ (Digraph.ofArcSet F).outDegree v := by
      rw [Digraph.outDegree_eq_ncard]; exact two_le_ncard_of_mem_pair hwu.symm hvu h
    omega
  have hadj : ∀ a b : V, G'.Adj a b ↔ (G.Adj a b ∧ s(a, b) ≠ s(v, u)) ∨ s(a, b) = s(w, v) := by
    intro a b
    constructor
    · rintro ⟨hab, (⟨rfl, rfl⟩ | ⟨hmem, hne⟩) | (⟨rfl, rfl⟩ | ⟨hmem, hne⟩)⟩
      · exact Or.inr rfl
      · refine Or.inl ⟨⟨hab, Or.inl hmem⟩, fun heq ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hne rfl, hnot_uv hmem]
      · exact Or.inr Sym2.eq_swap
      · refine Or.inl ⟨⟨hab, Or.inr hmem⟩, fun heq ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hnot_uv hmem, hne rfl]
    · rintro (⟨⟨hab, hor⟩, hne⟩ | heq)
      · refine ⟨hab, hor.imp (fun hmem ↦ Or.inr ⟨hmem, fun h ↦ ?_⟩)
          (fun hmem ↦ Or.inr ⟨hmem, fun h ↦ ?_⟩)⟩
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hne rfl
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hne Sym2.eq_swap
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hwv, Or.inl (Or.inl rfl)⟩, ⟨hwv.symm, Or.inr (Or.inl rfl)⟩]
  have hnb_w : G'.neighborSet w = insert v (G.neighborSet w) := by
    ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, hadj]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr h1.1) fun heq ↦ ?_,
      fun h ↦ h.elim (fun h1 ↦ Or.inr (h1 ▸ rfl)) fun h2 ↦ Or.inl ⟨h2, fun heq ↦ ?_⟩⟩
    · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, _⟩
      exacts [Or.inl rfl, (hwv h1).elim]
    · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      exacts [hwv h1, hwu h1]
  have hnb_u : G.neighborSet u = insert v (G'.neighborSet u) := by
    ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, hadj]
    constructor
    · intro h; by_cases hzv : z = v
      · exact Or.inl hzv
      · refine Or.inr (Or.inl ⟨h, fun heq ↦ ?_⟩)
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        exacts [huv_ne h1.symm, hzv h2]
    · rintro (rfl | ⟨h, _⟩ | heq)
      · exact ⟨huv_ne.symm, Or.inr hvu⟩
      · exact h
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        exacts [(hwu h1.symm).elim, (huv_ne h1.symm).elim]
  have hnot_Gwv : v ∉ G.neighborSet w := fun ⟨_, h⟩ ↦ h.elim hnot_wv hnot_vw
  have hnot_G'uv : v ∉ G'.neighborSet u := by
    change ¬ G'.Adj u v; rw [hadj]
    rintro (⟨_, hne⟩ | heq)
    · exact hne Sym2.eq_swap
    · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      exacts [hwu h1.symm, huv_ne h1.symm]
  exact ⟨hadj, by rw [hnb_w, Set.ncard_insert_of_notMem hnot_Gwv (Set.toFinite _)],
    by rw [hnb_u, Set.ncard_insert_of_notMem hnot_G'uv (Set.toFinite _)]⟩

private lemma oddCycleComponentCount_lt_of_replace_arc [Fintype V] {F : Set (V × V)}
    {v x u w : V}
    (horF : (Digraph.ofArcSet F).IsOriented) (hΔF : (Digraph.ofArcSet F).maxTotalDegree ≤ 2)
    (horF' : (Digraph.ofArcSet (insert (w, v) (F \ {(v, u)}))).IsOriented)
    (hΔF' : (Digraph.ofArcSet (insert (w, v) (F \ {(v, u)}))).maxTotalDegree ≤ 2)
    (hinF : (Digraph.ofArcSet F).inDegree v = 1) (houtF : (Digraph.ofArcSet F).outDegree v = 1)
    (hxv : (x, v) ∈ F) (hvu : (v, u) ∈ F) (hwv : w ≠ v) (hwx : w ≠ x) (hwu : w ≠ u)
    {C : (Digraph.ofArcSet F).toSimpleGraphInclusive.ConnectedComponent}
    (hnb : ¬ ((Digraph.ofArcSet F).toSimpleGraphInclusive.induce C.supp).IsBipartite)
    (hvC : v ∈ C.supp) :
    oddCycleComponentCount (insert (w, v) (F \ {(v, u)})) < oddCycleComponentCount F := by
  classical
  let F' : Set (V × V) := insert (w, v) (F \ {(v, u)})
  let G : SimpleGraph V := (Digraph.ofArcSet F).toSimpleGraphInclusive
  let G' : SimpleGraph V := (Digraph.ofArcSet F').toSimpleGraphInclusive
  have hdegG : ∀ z : V, G.degree z ≤ 2 := fun z ↦ by
    rw [← totalDegree_eq_simpleGraph_degree horF z]
    exact ((Digraph.ofArcSet F).totalDegree_le_maxTotalDegree z).trans hΔF
  have hdegG' : ∀ z : V, G'.degree z ≤ 2 := fun z ↦ by
    rw [← totalDegree_eq_simpleGraph_degree horF' z]
    exact ((Digraph.ofArcSet F').totalDegree_le_maxTotalDegree z).trans hΔF'
  have ⟨hG'_adj, hdw, hdu⟩ := replace_arc_graph_props horF hinF houtF hxv hvu hwv hwx hwu
  change (G'.neighborSet w).ncard = (G.neighborSet w).ncard + 1 at hdw
  change (G'.neighborSet u).ncard + 1 = (G.neighborSet u).ncard at hdu
  rw [ncard_neighborSet_eq_degree G' w, ncard_neighborSet_eq_degree G w] at hdw
  rw [ncard_neighborSet_eq_degree G' u, ncard_neighborSet_eq_degree G u] at hdu
  have hG_vu : G.Adj v u := ⟨horF.isLoopless.ne_of_adj hvu, .inl hvu⟩
  have huC : u ∈ C.supp := SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp C hvC hG_vu
  have hdegG'_u : G'.degree u = 1 := by
    have := degree_eq_two_of_mem_nonBipartite_supp hdegG hnb u huC; omega
  have hw_notC : w ∉ C.supp := fun hwC ↦ by
    have := degree_eq_two_of_mem_nonBipartite_supp hdegG hnb w hwC
    have := hdegG' w; omega
  let K : G.ConnectedComponent := G.connectedComponentMk w
  have hwK : w ∈ K.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff K w).mpr rfl
  have hCK_disj : Disjoint C.supp K.supp := Set.disjoint_left.mpr fun z hzC hzK ↦
    hw_notC ((((SimpleGraph.ConnectedComponent.mem_supp_iff C z).mp hzC).symm.trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff K z).mp hzK)) ▸ hwK)
  have hnb_ex := hnb
  rw [SimpleGraph.isBipartite_iff_not_exists_odd_isCycle] at hnb_ex
  push Not at hnb_ex
  obtain ⟨a, c, hc, _⟩ := hnb_ex
  have hcmap : (c.map (SimpleGraph.Embedding.induce C.supp).toHom).IsCycle :=
    hc.map Subtype.val_injective
  have hC_eq_supp :
      C.supp = {z : V | z ∈ (c.map (SimpleGraph.Embedding.induce C.supp).toHom).support} :=
    (congrArg SimpleGraph.ConnectedComponent.supp
      ((SimpleGraph.ConnectedComponent.mem_supp_iff C a.1).mp a.2).symm).trans
      (cycle_degree_two_and_supp_eq hdegG hcmap).2
  have hmemC : ∀ z, z ∈ C.supp → z ∈ (c.map (SimpleGraph.Embedding.induce C.supp).toHom).support :=
    fun z hz ↦ by
      have hz' : z ∈ {z : V | z ∈ (c.map (SimpleGraph.Embedding.induce C.supp).toHom).support} :=
        hC_eq_supp ▸ hz
      exact hz'
  have hC_reach : ∀ z ∈ C.supp, G'.Reachable u z := fun z hz ↦
    reachable_of_delete_cycle_edge hdegG hcmap (hmemC v hvC) hG_vu
      (fun x y hxy hne ↦ (hG'_adj x y).mpr (Or.inl ⟨hxy, hne⟩)) z (hmemC z hz)
  have huw_reach : G'.Reachable u w :=
    (hC_reach v hvC).trans ((hG'_adj v w).mpr (Or.inr Sym2.eq_swap)).reachable
  have hK_reach : ∀ z ∈ K.supp, G'.Reachable u z := fun z hz ↦ by
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp
      ((SimpleGraph.ConnectedComponent.mem_supp_iff K z).mp hz).symm
    have hlift : ∀ {x y : V}, G.Walk x y → x ∈ K.supp → G'.Reachable x y := by
      intro x y q hxK; induction q with
      | nil => exact .refl _
      | @cons x₁ x₂ _ hadj _ ih =>
        have hne_vu : s(x₁, x₂) ≠ s(v, u) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          exacts [Set.disjoint_left.mp hCK_disj hvC hxK, Set.disjoint_left.mp hCK_disj huC hxK]
        exact ((hG'_adj x₁ x₂).mpr (Or.inl ⟨hadj, hne_vu⟩)).reachable.trans
          (ih (SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp K hxK hadj))
    exact huw_reach.trans (hlift p hwK)
  have hCK_sub_u : C.supp ∪ K.supp ⊆ (G'.connectedComponentMk u).supp := fun z hz ↦
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ z).mpr
      (SimpleGraph.ConnectedComponent.eq.mpr (hz.elim (hC_reach z) (hK_reach z)).symm)
  have hadj_out : ∀ {a b : V}, a ∉ C.supp ∪ K.supp → (G'.Adj a b ↔ G.Adj a b) := fun ha ↦ by
    rw [hG'_adj]
    refine ⟨fun h ↦ h.elim And.left fun heq ↦ ?_, fun h ↦ Or.inl ⟨h, fun heq ↦ ?_⟩⟩
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [(ha (Or.inr hwK)).elim, (ha (Or.inl hvC)).elim]
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [ha (Or.inl hvC), ha (Or.inl huC)]
  have hclosed_out : ∀ {a b : V}, a ∉ C.supp ∪ K.supp → G.Adj a b → b ∉ C.supp ∪ K.supp :=
    fun ha hadj hb ↦ hb.elim
      (fun hbC ↦ ha (Or.inl
        (SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp C hbC hadj.symm)))
      (fun hbK ↦ ha (Or.inr
        (SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp K hbK hadj.symm)))
  have hreach_out : ∀ {a b : V}, a ∉ C.supp ∪ K.supp → (G'.Reachable a b ↔ G.Reachable a b) := by
    intro a b ha; constructor <;> rintro ⟨p⟩
    · have : ∀ {x y : V}, G'.Walk x y → x ∉ C.supp ∪ K.supp → G.Reachable x y := by
        intro x y q hx; induction q with
        | nil => exact .refl _
        | cons h _ ih =>
          have hG := (hadj_out hx).mp h; exact hG.reachable.trans (ih (hclosed_out hx hG))
      exact this p ha
    · have : ∀ {x y : V}, G.Walk x y → x ∉ C.supp ∪ K.supp → G'.Reachable x y := by
        intro x y q hx; induction q with
        | nil => exact .refl _
        | cons h _ ih => exact ((hadj_out hx).mpr h).reachable.trans (ih (hclosed_out hx h))
      exact this p ha
  let S : Set (Set V) := SimpleGraph.ConnectedComponent.supp ''
    {M : G.ConnectedComponent | ¬ (G.induce M.supp).IsBipartite}
  let S' : Set (Set V) := SimpleGraph.ConnectedComponent.supp ''
    {M' : G'.ConnectedComponent | ¬ (G'.induce M'.supp).IsBipartite}
  have hsub_S : S' ⊆ S \ {C.supp} := by
    rintro _ ⟨M', hM'nb, rfl⟩
    have hM'_ne_u : M' ≠ G'.connectedComponentMk u := fun heq ↦ by
      have := degree_eq_two_of_mem_nonBipartite_supp hdegG' hM'nb u
        (heq ▸ (SimpleGraph.ConnectedComponent.mem_supp_iff _ u).mpr rfl)
      omega
    obtain ⟨z, hzM'⟩ := M'.nonempty_supp
    have hdisj_M' : ∀ x ∈ M'.supp, x ∉ C.supp ∪ K.supp := fun x hxM' hxCK ↦
      hM'_ne_u (((SimpleGraph.ConnectedComponent.mem_supp_iff M' x).mp hxM').symm.trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ x).mp (hCK_sub_u hxCK)))
    let M : G.ConnectedComponent := G.connectedComponentMk z
    have hsupp_eq : M'.supp = M.supp := by
      ext y
      have hM'z := (SimpleGraph.ConnectedComponent.mem_supp_iff M' z).mp hzM'
      rw [← hM'z, SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq,
        SimpleGraph.reachable_comm, SimpleGraph.reachable_comm (u := y)]
      exact hreach_out (hdisj_M' z hzM')
    have hMnb : ¬ (G.induce M.supp).IsBipartite := fun hMbip ↦ hM'nb <|
      hMbip.elim fun col ↦ ⟨col.comp
        { toFun := fun x ↦ ⟨x.1, hsupp_eq ▸ x.2⟩
          map_rel' := fun {x y} hadj ↦ (hadj_out (hdisj_M' x.1 x.2)).mp hadj }⟩
    exact ⟨⟨M, hMnb, hsupp_eq.symm⟩, fun heq ↦ hdisj_M' z hzM' (Or.inl (heq ▸ hzM'))⟩
  have hlt : S'.ncard < S.ncard := by
    have hle := Set.ncard_le_ncard hsub_S (Set.toFinite _)
    have hdiff : (S \ {C.supp}).ncard + 1 = S.ncard := by
      rw [← Set.ncard_insert_of_notMem (a := C.supp) (by simp) (Set.toFinite _),
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem (⟨C, hnb, rfl⟩ : C.supp ∈ S)]
    omega
  rw [oddCycleComponentCount_def, oddCycleComponentCount_def,
    ← Set.ncard_image_of_injective _ SimpleGraph.ConnectedComponent.supp_injective,
    ← Set.ncard_image_of_injective _ SimpleGraph.ConnectedComponent.supp_injective]
  exact hlt

end DegreeTwoCycles

/-! ### Section 5: Connected Digraphs with `Δ(D) ≤ 4` -/

section DeltaFourDigraphs

variable {V : Type*}

private lemma cycle_indexing_iso [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ z : V, G.degree z ≤ 2) {a : V} {c : G.Walk a a} (hc : c.IsCycle)
    (hodd : Odd c.length) :
    ∃ (k : ℕ) (f : Fin (2 * k + 3) → V),
      Function.Injective f ∧
      Set.range f = {z : V | z ∈ c.support} ∧
      ∀ i j : Fin (2 * k + 3),
        G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph (2 * k + 3)).Adj i j := by
  have h3 : 3 ≤ c.length := (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp hc).2
  obtain ⟨r, hr⟩ := hodd
  let k : ℕ := r - 1
  have hlen : c.length = 2 * k + 3 := by omega
  let f : Fin (2 * k + 3) → V := fun i ↦ c.getVert i.1
  have hfinj : Function.Injective f := fun i j hij ↦ by
    have hi : i.1 ≤ c.length - 1 := Nat.le_sub_one_of_lt (hlen.symm ▸ i.isLt)
    have hj : j.1 ≤ c.length - 1 := Nat.le_sub_one_of_lt (hlen.symm ▸ j.isLt)
    exact Fin.ext (hc.getVert_injOn' hi hj hij)
  have hfrange : Set.range f = {z : V | z ∈ c.support} := by
    ext z; simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ c.getVert_mem_support i.1, fun hz ↦ ?_⟩
    obtain ⟨j, rfl, hjle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
    by_cases hj : j < 2 * k + 3
    · exact ⟨⟨j, hj⟩, rfl⟩
    · refine ⟨0, ?_⟩
      have hjeq : j = c.length := by omega
      simp [f, hjeq, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
  have hadj_succ : ∀ i : Fin (2 * k + 3), G.Adj (f i) (f (i + 1)) := fun i ↦ by
    have hstep : G.Adj (c.getVert i.1) (c.getVert (i.1 + 1)) :=
      c.adj_getVert_succ (by omega : i.1 < c.length)
    have hmod : (i + 1 : Fin (2 * k + 3)).1 = (i.1 + 1) % (2 * k + 3) := by
      rw [Fin.val_add, fin_val_one_odd k]
    by_cases hlt : i.1 + 1 < 2 * k + 3
    · have hval : (i + 1 : Fin (2 * k + 3)).1 = i.1 + 1 := hmod.trans (Nat.mod_eq_of_lt hlt)
      simpa [f, hval] using hstep
    · have hend : i.1 + 1 = 2 * k + 3 := by omega
      have hval : (i + 1 : Fin (2 * k + 3)).1 = 0 := by rw [hmod, hend, Nat.mod_self]
      have h0 : f (i + 1) = c.getVert (i.1 + 1) := by simp [f, hval, hend, ← hlen]
      simpa [f, h0] using hstep
  refine ⟨k, f, hfinj, hfrange, fun i j ↦ ?_⟩
  rw [fin_cycleGraph_adj_iff]
  have hpred : G.Adj (f i) (f (i - 1)) := by
    have h := hadj_succ (i - 1); simpa [sub_add_cancel] using h.symm
  refine ⟨fun hij ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ hpred) (fun h2 ↦ h2 ▸ hadj_succ i)⟩
  have hnb_eq : G.neighborSet (f i) = {f (i - 1), f (i + 1)} :=
    eq_pair_of_mem_of_ncard_eq_two (hfinj.ne (fin_pred_ne_succ i)) hpred (hadj_succ i)
      ((ncard_neighborSet_eq_degree G (f i)).trans
        ((cycle_degree_two_and_supp_eq hdeg hc).1 (f i) (c.getVert_mem_support i.1)).1)
  have hj_mem : f j ∈ ({f (i - 1), f (i + 1)} : Set V) := hnb_eq ▸ hij
  exact hj_mem.imp (fun h ↦ hfinj h) (fun h ↦ hfinj h)

private lemma local_two_cycle_and_flip [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    (hΔ : D.maxTotalDegree ≤ 4) {F₀ : Set (V × V)} (hF₀ : D.IsFeedbackArcSet F₀)
    (hcard : F₀.ncard = D.feedbackArcNumber)
    (hmin : ∀ F' : Set (V × V), D.IsFeedbackArcSet F' → F'.ncard = D.feedbackArcNumber →
      oddCycleComponentCount F₀ ≤ oddCycleComponentCount F')
    {C : (Digraph.ofArcSet F₀).toSimpleGraphInclusive.ConnectedComponent}
    (hnb : ¬ ((Digraph.ofArcSet F₀).toSimpleGraphInclusive.induce C.supp).IsBipartite)
    {v x u : V} (hvC : v ∈ C.supp)
    (hinF : (Digraph.ofArcSet F₀).inDegree v = 1) (houtF : (Digraph.ofArcSet F₀).outDegree v = 1)
    (hxv : (x, v) ∈ F₀) (hvu : (v, u) ∈ F₀) :
    D.Adj u v ∧
      D.IsFeedbackArcSet (insert (u, v) (F₀ \ {(v, u)})) ∧
      (insert (u, v) (F₀ \ {(v, u)})).ncard = D.feedbackArcNumber ∧
      (Digraph.ofArcSet (insert (u, v) (F₀ \ {(v, u)}))).toSimpleGraphInclusive =
        (Digraph.ofArcSet F₀).toSimpleGraphInclusive := by
  have horF₀ := isOriented_ofArcSet_of_min_feedbackArcSet hD hF₀ hcard
  have ⟨hΔF₀, hdeg4⟩ := claim41 hD hΔ hF₀ hcard
  have hinD : D.inDegree v = 2 := (hdeg4 v (by rw [Digraph.totalDegree_def, houtF, hinF])).2
  obtain ⟨w, hwv, hwx⟩ := exists_mem_ne_of_ncard_eq_two (x := x)
    (by rw [← Digraph.inDegree_eq_ncard, hinD])
  have hw_eq_u : w = u := by_contra fun hwu ↦ by
    have ⟨hF', hcard'⟩ :=
      isFeedbackArcSet_single_replace_in hD hF₀ hcard hinF houtF hinD hxv hvu hwv hwx
    have hlt := oddCycleComponentCount_lt_of_replace_arc horF₀ hΔF₀
      (isOriented_ofArcSet_of_min_feedbackArcSet hD hF' hcard') (claim41 hD hΔ hF' hcard').1
      hinF houtF hxv hvu (hD.ne_of_adj hwv) hwx hwu hnb hvC
    have := hmin _ hF' hcard'; omega
  subst hw_eq_u
  have ⟨hF₁, hcard₁⟩ :=
    isFeedbackArcSet_single_replace_in hD hF₀ hcard hinF houtF hinD hxv hvu hwv hwx
  have hG_eq : (Digraph.ofArcSet (insert (w, v) (F₀ \ {(v, w)}))).toSimpleGraphInclusive =
      (Digraph.ofArcSet F₀).toSimpleGraphInclusive := by
    ext a b
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Digraph.ofArcSet_adj,
      Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, (⟨rfl, rfl⟩ | ⟨h, _⟩) | (⟨rfl, rfl⟩ | ⟨h, _⟩)⟩
      exacts [⟨hab, Or.inr hvu⟩, ⟨hab, Or.inl h⟩, ⟨hab, Or.inl hvu⟩, ⟨hab, Or.inr h⟩]
    · rintro ⟨hab, h | h⟩
      · by_cases heq : a = v ∧ b = w
        · rcases heq with ⟨rfl, rfl⟩; exact ⟨hab, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨hab, Or.inl (Or.inr ⟨h, heq⟩)⟩
      · by_cases heq : b = v ∧ a = w
        · rcases heq with ⟨rfl, rfl⟩; exact ⟨hab, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨hab, Or.inr (Or.inr ⟨h, heq⟩)⟩
  exact ⟨hwv, hF₁, hcard₁, hG_eq⟩

private lemma local_two_cycle_and_flip_rev [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    (hΔ : D.maxTotalDegree ≤ 4) {F₀ : Set (V × V)} (hF₀ : D.IsFeedbackArcSet F₀)
    (hcard : F₀.ncard = D.feedbackArcNumber)
    (hmin : ∀ F' : Set (V × V), D.IsFeedbackArcSet F' → F'.ncard = D.feedbackArcNumber →
      oddCycleComponentCount F₀ ≤ oddCycleComponentCount F')
    {C : (Digraph.ofArcSet F₀).toSimpleGraphInclusive.ConnectedComponent}
    (hnb : ¬ ((Digraph.ofArcSet F₀).toSimpleGraphInclusive.induce C.supp).IsBipartite)
    {v x u : V} (hvC : v ∈ C.supp)
    (hinF : (Digraph.ofArcSet F₀).inDegree v = 1) (houtF : (Digraph.ofArcSet F₀).outDegree v = 1)
    (hxv : (x, v) ∈ F₀) (hvu : (v, u) ∈ F₀) :
    D.Adj v x ∧
      D.IsFeedbackArcSet (insert (v, x) (F₀ \ {(x, v)})) ∧
      (insert (v, x) (F₀ \ {(x, v)})).ncard = D.feedbackArcNumber ∧
      (Digraph.ofArcSet (insert (v, x) (F₀ \ {(x, v)}))).toSimpleGraphInclusive =
        (Digraph.ofArcSet F₀).toSimpleGraphInclusive := by
  let F₀r : Set (V × V) := Prod.swap ⁻¹' F₀
  have hGr : (Digraph.ofArcSet F₀r).toSimpleGraphInclusive =
      (Digraph.ofArcSet F₀).toSimpleGraphInclusive := by
    change (Digraph.ofArcSet F₀).reverse.toSimpleGraphInclusive = _
    exact Digraph.toSimpleGraphInclusive_reverse _
  have hminr : ∀ F' : Set (V × V), D.reverse.IsFeedbackArcSet F' →
      F'.ncard = D.reverse.feedbackArcNumber →
      oddCycleComponentCount F₀r ≤ oddCycleComponentCount F' := fun F' hF' hcard' ↦ by
    rw [oddCycleComponentCount_reverse, ← oddCycleComponentCount_reverse F']
    refine hmin _ ?_ (by rw [ncard_swap_preimage, hcard', Digraph.feedbackArcNumber_reverse])
    rw [← Digraph.reverse_reverse D]; exact Digraph.isFeedbackArcSet_reverse_iff.mpr hF'
  have hCr : ∃ Cr : (Digraph.ofArcSet F₀r).toSimpleGraphInclusive.ConnectedComponent,
      ¬ ((Digraph.ofArcSet F₀r).toSimpleGraphInclusive.induce Cr.supp).IsBipartite ∧
        v ∈ Cr.supp := hGr.symm ▸ ⟨C, hnb, hvC⟩
  obtain ⟨Cr, hCrnb, hvCr⟩ := hCr
  have ⟨hadj, hF₁r, hcard₁r, hG₁r⟩ :=
    local_two_cycle_and_flip (D := D.reverse) (Digraph.isLoopless_reverse_iff.mpr hD)
      (by rw [Digraph.maxTotalDegree_reverse]; exact hΔ)
      (Digraph.isFeedbackArcSet_reverse_iff.mpr hF₀)
      (by rw [ncard_swap_preimage, hcard, Digraph.feedbackArcNumber_reverse]) hminr hCrnb hvCr
      (by change (Digraph.ofArcSet F₀).reverse.inDegree v = 1
          rw [Digraph.inDegree_reverse]; exact houtF)
      (by change (Digraph.ofArcSet F₀).reverse.outDegree v = 1
          rw [Digraph.outDegree_reverse]; exact hinF) hvu hxv
  have hswap : Prod.swap ⁻¹' (insert (x, v) (F₀r \ {(v, x)})) = insert (v, x) (F₀ \ {(x, v)}) := by
    ext ⟨p, q⟩; simp [F₀r, Prod.swap, and_comm]
  refine ⟨hadj, ?_, ?_, ?_⟩
  · rw [← hswap, ← Digraph.reverse_reverse D]; exact Digraph.isFeedbackArcSet_reverse_iff.mpr hF₁r
  · rw [← hswap, ncard_swap_preimage, hcard₁r, Digraph.feedbackArcNumber_reverse]
  · rw [← hswap]
    have hrev : Digraph.ofArcSet (Prod.swap ⁻¹' insert (x, v) (F₀r \ {(v, x)})) =
        (Digraph.ofArcSet (insert (x, v) (F₀r \ {(v, x)}))).reverse := rfl
    rw [hrev, Digraph.toSimpleGraphInclusive_reverse, hG₁r, hGr]

/-- In a connected loopless digraph `D` with `Δ(D) ≤ 4` and `D ∉ InClassCo`, any minimum feedback
arc set `F` minimizing `oddCycleComponentCount F` induces a bipartite underlying simple graph. -/
theorem claim2 [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    (hconn : D.toSimpleGraphInclusive.Connected) (hΔ : D.maxTotalDegree ≤ 4)
    (hnotCo : ¬ InClassCo D) {F : Set (V × V)} (hF : D.IsFeedbackArcSet F)
    (hFcard : F.ncard = D.feedbackArcNumber)
    (hFmin : ∀ F' : Set (V × V), D.IsFeedbackArcSet F' → F'.ncard = D.feedbackArcNumber →
      oddCycleComponentCount F ≤ oddCycleComponentCount F') :
    (Digraph.ofArcSet F).toSimpleGraphInclusive.IsBipartite := by
  classical
  by_contra hnotbip
  let G : SimpleGraph V := (Digraph.ofArcSet F).toSimpleGraphInclusive
  have horF := isOriented_ofArcSet_of_min_feedbackArcSet hD hF hFcard
  have hΔF := (claim41 hD hΔ hF hFcard).1
  have hdegG : ∀ z : V, G.degree z ≤ 2 := fun z ↦ by
    rw [← totalDegree_eq_simpleGraph_degree horF z]
    exact ((Digraph.ofArcSet F).totalDegree_le_maxTotalDegree z).trans hΔF
  have hexC : ∃ C : G.ConnectedComponent, ¬ (G.induce C.supp).IsBipartite := by
    by_contra hall; push Not at hall
    exact hnotbip ((isBipartite_iff_forall_connectedComponent G).mpr hall)
  obtain ⟨C, hCnb⟩ := hexC
  have hCnb_ex := hCnb
  rw [SimpleGraph.isBipartite_iff_not_exists_odd_isCycle] at hCnb_ex
  push Not at hCnb_ex
  obtain ⟨a₀, c₀, hc₀, hodd₀⟩ := hCnb_ex
  have hcmap : (c₀.map (SimpleGraph.Embedding.induce C.supp).toHom).IsCycle :=
    hc₀.map Subtype.val_injective
  have hC_supp :
      C.supp = {z : V | z ∈ (c₀.map (SimpleGraph.Embedding.induce C.supp).toHom).support} :=
    (congrArg SimpleGraph.ConnectedComponent.supp
      ((SimpleGraph.ConnectedComponent.mem_supp_iff C a₀.1).mp a₀.2).symm).trans
      (cycle_degree_two_and_supp_eq hdegG hcmap).2
  obtain ⟨k, f, hfinj, hfrange, hfadj⟩ :=
    cycle_indexing_iso hdegG hcmap (by rw [SimpleGraph.Walk.length_map]; exact hodd₀)
  have hfrangeC : Set.range f = C.supp := hfrange.trans hC_supp.symm
  have hf_memC : ∀ i : Fin (2 * k + 3), f i ∈ C.supp := fun i ↦ hfrangeC ▸ ⟨i, rfl⟩
  let Good (i : Fin (2 * k + 3)) : Prop :=
    ∃ F₀ : Set (V × V),
      D.IsFeedbackArcSet F₀ ∧ F₀.ncard = D.feedbackArcNumber ∧
      (Digraph.ofArcSet F₀).toSimpleGraphInclusive = G ∧
      (Digraph.ofArcSet F₀).inDegree (f i) = 1 ∧ (Digraph.ofArcSet F₀).outDegree (f i) = 1
  have hF₀_info : ∀ {F₀ : Set (V × V)},
      D.IsFeedbackArcSet F₀ → F₀.ncard = D.feedbackArcNumber →
      (Digraph.ofArcSet F₀).toSimpleGraphInclusive = G → ∀ i : Fin (2 * k + 3),
        ((f (i - 1), f i) ∈ F₀ ∨ (f i, f (i - 1)) ∈ F₀) ∧
        ((f i, f (i + 1)) ∈ F₀ ∨ (f (i + 1), f i) ∈ F₀) ∧
        (Digraph.ofArcSet F₀).totalDegree (f i) = 2 := by
    intro F₀ hF₀ hcard₀ hG₀ i
    have hor₀ := isOriented_ofArcSet_of_min_feedbackArcSet hD hF₀ hcard₀
    have h1 : (Digraph.ofArcSet F₀).toSimpleGraphInclusive.Adj (f (i - 1)) (f i) :=
      hG₀.symm ▸ ((hfadj i (i - 1)).mpr (fin_cycleGraph_adj_iff.mpr (Or.inl rfl))).symm
    have h2 : (Digraph.ofArcSet F₀).toSimpleGraphInclusive.Adj (f i) (f (i + 1)) :=
      hG₀.symm ▸ (hfadj i (i + 1)).mpr (fin_cycleGraph_adj_iff.mpr (Or.inr rfl))
    have htot : (Digraph.ofArcSet F₀).totalDegree (f i) = 2 := by
      rw [totalDegree_eq_simpleGraph_degree hor₀ (f i), hG₀]
      exact degree_eq_two_of_mem_nonBipartite_supp hdegG hCnb (f i) (hf_memC i)
    exact ⟨h1.2, h2.2, htot⟩
  have hmin_of_G : ∀ {F₀ : Set (V × V)}, (Digraph.ofArcSet F₀).toSimpleGraphInclusive = G →
      ∀ F' : Set (V × V), D.IsFeedbackArcSet F' → F'.ncard = D.feedbackArcNumber →
        oddCycleComponentCount F₀ ≤ oddCycleComponentCount F' := fun hG₀ F' hF' hcard' ↦ by
    rw [oddCycleComponentCount_eq_of_graph_eq hG₀]; exact hFmin F' hF' hcard'
  have hGood_bidir : ∀ i : Fin (2 * k + 3), Good i →
      D.Adj (f i) (f (i + 1)) ∧ D.Adj (f (i + 1)) (f i) ∧
      D.Adj (f i) (f (i - 1)) ∧ D.Adj (f (i - 1)) (f i) := by
    intro i ⟨F₀, hF₀, hcard₀, hG₀, hin₀, hout₀⟩
    have ⟨hpred, hsucc, _⟩ := hF₀_info hF₀ hcard₀ hG₀ i
    have hC₀ : ∃ C₀ : (Digraph.ofArcSet F₀).toSimpleGraphInclusive.ConnectedComponent,
        ¬ ((Digraph.ofArcSet F₀).toSimpleGraphInclusive.induce C₀.supp).IsBipartite ∧
          f i ∈ C₀.supp := hG₀.symm ▸ ⟨C, hCnb, hf_memC i⟩
    obtain ⟨C₀, hC₀nb, hfiC₀⟩ := hC₀
    rcases hpred with hpi | hip <;> rcases hsucc with his | hsi
    · exact ⟨hF₀.subset_arcSet his,
        (local_two_cycle_and_flip hD hΔ hF₀ hcard₀ (hmin_of_G hG₀) hC₀nb hfiC₀
          hin₀ hout₀ hpi his).1,
        (local_two_cycle_and_flip_rev hD hΔ hF₀ hcard₀ (hmin_of_G hG₀) hC₀nb hfiC₀
          hin₀ hout₀ hpi his).1,
        hF₀.subset_arcSet hpi⟩
    · have : 2 ≤ (Digraph.ofArcSet F₀).inDegree (f i) := by
        rw [Digraph.inDegree_eq_ncard]
        exact two_le_ncard_of_mem_pair (hfinj.ne (fin_pred_ne_succ i)) hpi hsi
      omega
    · have : 2 ≤ (Digraph.ofArcSet F₀).outDegree (f i) := by
        rw [Digraph.outDegree_eq_ncard]
        exact two_le_ncard_of_mem_pair (hfinj.ne (fin_pred_ne_succ i)) hip his
      omega
    · exact
        ⟨(local_two_cycle_and_flip_rev hD hΔ hF₀ hcard₀ (hmin_of_G hG₀) hC₀nb hfiC₀
            hin₀ hout₀ hsi hip).1,
        hF₀.subset_arcSet hsi, hF₀.subset_arcSet hip,
        (local_two_cycle_and_flip hD hΔ hF₀ hcard₀ (hmin_of_G hG₀) hC₀nb hfiC₀
          hin₀ hout₀ hsi hip).1⟩
  have hGood_step : ∀ i : Fin (2 * k + 3), Good i → Good (i + 1) := by
    intro i ⟨F₀, hF₀, hcard₀, hG₀, hin₀, hout₀⟩
    by_cases hnext :
        (Digraph.ofArcSet F₀).inDegree (f (i + 1)) = 1 ∧
          (Digraph.ofArcSet F₀).outDegree (f (i + 1)) = 1
    · exact ⟨F₀, hF₀, hcard₀, hG₀, hnext.1, hnext.2⟩
    · have ⟨hpred_i, hsucc_i, _⟩ := hF₀_info hF₀ hcard₀ hG₀ i
      have ⟨_, hsucc_i1, htot_i1⟩ := hF₀_info hF₀ hcard₀ hG₀ (i + 1)
      have hC₀ : ∃ C₀ : (Digraph.ofArcSet F₀).toSimpleGraphInclusive.ConnectedComponent,
          ¬ ((Digraph.ofArcSet F₀).toSimpleGraphInclusive.induce C₀.supp).IsBipartite ∧
            f i ∈ C₀.supp := hG₀.symm ▸ ⟨C, hCnb, hf_memC i⟩
      obtain ⟨C₀, hC₀nb, hfiC₀⟩ := hC₀
      have hne_i_i2 : f i ≠ f (i + 1 + 1) := by
        have := fin_pred_ne_succ (i + 1); rw [add_sub_cancel_right] at this; exact hfinj.ne this
      have hsplit : ∀ {F₁ : Set (V × V)} {u₁ u₂ : V},
          (Digraph.ofArcSet F₁).totalDegree (f (i + 1)) = 2 →
          (u₁, f (i + 1)) ∈ F₁ → (f (i + 1), u₂) ∈ F₁ →
          (Digraph.ofArcSet F₁).inDegree (f (i + 1)) = 1 ∧
            (Digraph.ofArcSet F₁).outDegree (f (i + 1)) = 1 := by
        intro F₁ u₁ u₂ htot hu₁ hu₂
        have h1 := Digraph.inDegree_pos_iff.mpr ⟨u₁, (Digraph.ofArcSet_adj F₁ _ _).mpr hu₁⟩
        have h2 := Digraph.outDegree_pos_iff.mpr ⟨u₂, (Digraph.ofArcSet_adj F₁ _ _).mpr hu₂⟩
        rw [Digraph.totalDegree_def] at htot; omega
      rcases hsucc_i with his | hsi
      · have hpi : (f (i - 1), f i) ∈ F₀ := hpred_i.resolve_right fun hip ↦ by
          have : 2 ≤ (Digraph.ofArcSet F₀).outDegree (f i) := by
            rw [Digraph.outDegree_eq_ncard]
            exact two_le_ncard_of_mem_pair (hfinj.ne (fin_pred_ne_succ i)) hip his
          omega
        have hi2 : (f (i + 1 + 1), f (i + 1)) ∈ F₀ :=
          hsucc_i1.resolve_left fun h ↦ hnext (hsplit htot_i1 his h)
        have ⟨_, hF₁, hcard₁, hG₁⟩ := local_two_cycle_and_flip hD hΔ hF₀ hcard₀
          (hmin_of_G hG₀) hC₀nb hfiC₀ hin₀ hout₀ hpi his
        have ⟨_, _, htot₁⟩ := hF₀_info hF₁ hcard₁ (hG₁.trans hG₀) (i + 1)
        have ⟨hin₁, hout₁⟩ := hsplit htot₁
          (Or.inr ⟨hi2, fun h ↦ hne_i_i2 (Prod.mk.inj h).1.symm⟩) (Or.inl rfl)
        exact ⟨_, hF₁, hcard₁, hG₁.trans hG₀, hin₁, hout₁⟩
      · have hip : (f i, f (i - 1)) ∈ F₀ := hpred_i.resolve_left fun hpi ↦ by
          have : 2 ≤ (Digraph.ofArcSet F₀).inDegree (f i) := by
            rw [Digraph.inDegree_eq_ncard]
            exact two_le_ncard_of_mem_pair (hfinj.ne (fin_pred_ne_succ i)) hpi hsi
          omega
        have hi2 : (f (i + 1), f (i + 1 + 1)) ∈ F₀ :=
          hsucc_i1.resolve_right fun h ↦ hnext (hsplit htot_i1 h hsi)
        have ⟨_, hF₁, hcard₁, hG₁⟩ := local_two_cycle_and_flip_rev hD hΔ hF₀ hcard₀
          (hmin_of_G hG₀) hC₀nb hfiC₀ hin₀ hout₀ hsi hip
        have ⟨_, _, htot₁⟩ := hF₀_info hF₁ hcard₁ (hG₁.trans hG₀) (i + 1)
        have ⟨hin₁, hout₁⟩ := hsplit htot₁ (Or.inl rfl)
          (Or.inr ⟨hi2, fun h ↦ hne_i_i2 (Prod.mk.inj h).2.symm⟩)
        exact ⟨_, hF₁, hcard₁, hG₁.trans hG₀, hin₁, hout₁⟩
  obtain ⟨v₀, hv₀C, hin₀, hout₀⟩ :=
    exists_inDeg_one_outDeg_one_of_nonBipartite_component horF hΔF hCnb
  obtain ⟨i₀, hi₀⟩ : v₀ ∈ Set.range f := hfrangeC.symm ▸ hv₀C
  have hGood_i₀ : Good i₀ := ⟨F, hF, hFcard, rfl, hi₀.symm ▸ hin₀, hi₀.symm ▸ hout₀⟩
  have hGood_add : ∀ n : ℕ, Good (i₀ + n • (1 : Fin (2 * k + 3))) := fun n ↦ by
    induction n with
    | zero => simpa only [zero_smul, add_zero] using hGood_i₀
    | succ n ih =>
      have : i₀ + (n + 1) • (1 : Fin (2 * k + 3)) = (i₀ + n • (1 : Fin (2 * k + 3))) + 1 := by
        rw [succ_nsmul]; abel
      rw [this]; exact hGood_step _ ih
  have hGood_all : ∀ j : Fin (2 * k + 3), Good j := fun j ↦ by
    have h := hGood_add (j - i₀).1
    rw [fin_val_nsmul_one] at h
    have : i₀ + (j - i₀) = j := by abel
    rwa [this] at h
  have hnb_D : ∀ j : Fin (2 * k + 3),
      D.outNeighborSet (f j) = {f (j - 1), f (j + 1)} ∧
        D.inNeighborSet (f j) = {f (j - 1), f (j + 1)} := fun j ↦ by
    have ⟨hs1, hs2, hp1, hp2⟩ := hGood_bidir j (hGood_all j)
    have hout_ge : 2 ≤ D.outDegree (f j) := by
      rw [Digraph.outDegree_eq_ncard]
      exact two_le_ncard_of_mem_pair (hfinj.ne (fin_pred_ne_succ j)) hp1 hs1
    have hin_ge : 2 ≤ D.inDegree (f j) := by
      rw [Digraph.inDegree_eq_ncard]
      exact two_le_ncard_of_mem_pair (hfinj.ne (fin_pred_ne_succ j)) hp2 hs2
    have htot_le : D.outDegree (f j) + D.inDegree (f j) ≤ 4 := by
      rw [← Digraph.totalDegree_def]; exact (D.totalDegree_le_maxTotalDegree (f j)).trans hΔ
    exact ⟨eq_pair_of_mem_of_ncard_eq_two (hfinj.ne (fin_pred_ne_succ j)) hp1 hs1
        (by rw [← Digraph.outDegree_eq_ncard]; omega),
      eq_pair_of_mem_of_ncard_eq_two (hfinj.ne (fin_pred_ne_succ j)) hp2 hs2
        (by rw [← Digraph.inDegree_eq_ncard]; omega)⟩
  have hfsurj : Function.Surjective f := by
    rw [← Set.range_eq_univ]
    by_contra hne_univ
    obtain ⟨_, ⟨j, rfl⟩, v, hv, hadj⟩ := Digraph.exists_adj_mem_notMem_of_preconnected
      hconn.preconnected ⟨f 0, Set.mem_range_self 0⟩ hne_univ
    rcases hadj with huv | hvu
    · rcases ((hnb_D j).1 ▸ huv : v ∈ ({f (j - 1), f (j + 1)} : Set V)) with rfl | rfl <;>
        exact hv (Set.mem_range_self _)
    · rcases ((hnb_D j).2 ▸ hvu : v ∈ ({f (j - 1), f (j + 1)} : Set V)) with rfl | rfl <;>
        exact hv (Set.mem_range_self _)
  let e : Fin (2 * k + 3) ≃ V := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  have hmap : ∀ i j : Fin (2 * k + 3),
      D.Adj (e i) (e j) ↔ (SimpleGraph.cycleGraph (2 * k + 3)).toDigraph.Adj i j := fun i j ↦ by
    change f j ∈ D.outNeighborSet (f i) ↔ (SimpleGraph.cycleGraph (2 * k + 3)).Adj i j
    rw [(hnb_D i).1, fin_cycleGraph_adj_iff]
    simp [hfinj.eq_iff]
  let φ : D.Iso (SimpleGraph.cycleGraph (2 * k + 3)).toDigraph :=
    { toEquiv := e.symm
      map_rel_iff' := fun {u v} ↦ by simpa using (hmap (e.symm u) (e.symm v)).symm }
  exact hnotCo ⟨k, ⟨φ⟩⟩

/-- Every finite connected loopless digraph `D` with `Δ(D) ≤ 4` and `D ∉ InClassCo` satisfies
`2 * fvs(D) ≤ |V|`. -/
theorem thm_fvs4di_nat [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    (hconn : D.toSimpleGraphInclusive.Connected) (hΔ : D.maxTotalDegree ≤ 4)
    (hnotCo : ¬ InClassCo D) :
    2 * D.feedbackVertexNumber ≤ Fintype.card V := by
  let S : Set ℕ := {k : ℕ | ∃ F : Set (V × V),
    D.IsFeedbackArcSet F ∧ F.ncard = D.feedbackArcNumber ∧ oddCycleComponentCount F = k}
  have hSne : S.Nonempty := by
    obtain ⟨F, hF, hcard⟩ := D.exists_isFeedbackArcSet_ncard_eq_feedbackArcNumber
    exact ⟨oddCycleComponentCount F, F, hF, hcard, rfl⟩
  obtain ⟨F, hF, hFcard, hFc⟩ := Nat.sInf_mem hSne
  exact two_mul_fvs_le_card_of_bipartite_feedbackArcSet hD hF <|
    claim2 hD hconn hΔ hnotCo hF hFcard fun F' hF' hcard' ↦
      hFc.symm ▸ Nat.sInf_le ⟨F', hF', hcard', rfl⟩

/-- Every finite connected loopless digraph `D` with `Δ(D) ≤ 4` and `D ∉ InClassCo` satisfies
`fvs(D) ≤ |V| / 2`. -/
theorem thm_fvs4di [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    (hconn : D.toSimpleGraphInclusive.Connected) (hΔ : D.maxTotalDegree ≤ 4)
    (hnotCo : ¬ InClassCo D) :
    (D.feedbackVertexNumber : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
  have hnat : (2 * D.feedbackVertexNumber : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast thm_fvs4di_nat hD hconn hΔ hnotCo
  linarith

end DeltaFourDigraphs

/-! ### Section 6: Oriented Graphs with `Δ(D) ≤ 5` -/

section DeltaFiveOriented

variable {V : Type*}

private lemma exists_smaller_oddCycleComponentCount_of_oriented_inDeg_two [Fintype V]
    {D : Digraph V} (hD : D.IsOriented) (hΔ : D.maxTotalDegree ≤ 5)
    {F : Set (V × V)} (hF : D.IsFeedbackArcSet F) (hFcard : F.ncard = D.feedbackArcNumber)
    {C : (Digraph.ofArcSet F).toSimpleGraphInclusive.ConnectedComponent}
    (hnb : ¬ ((Digraph.ofArcSet F).toSimpleGraphInclusive.induce C.supp).IsBipartite)
    {v : V} (hvC : v ∈ C.supp)
    (hinF : (Digraph.ofArcSet F).inDegree v = 1) (houtF : (Digraph.ofArcSet F).outDegree v = 1)
    (hinD : D.inDegree v = 2) :
    ∃ F' : Set (V × V), D.IsFeedbackArcSet F' ∧ F'.ncard = D.feedbackArcNumber ∧
      oddCycleComponentCount F' < oddCycleComponentCount F := by
  have horF := isOriented_ofArcSet_of_min_feedbackArcSet hD.isLoopless hF hFcard
  have hΔF := claim1 hD.isLoopless hΔ hF hFcard
  obtain ⟨x, hxv⟩ := Digraph.inDegree_pos_iff.mp (by omega : 0 < (Digraph.ofArcSet F).inDegree v)
  obtain ⟨u, hvu⟩ := Digraph.outDegree_pos_iff.mp (by omega : 0 < (Digraph.ofArcSet F).outDegree v)
  obtain ⟨w, hwv, hwx⟩ := exists_mem_ne_of_ncard_eq_two (x := x)
    (by rw [← Digraph.inDegree_eq_ncard, hinD])
  have hwu : w ≠ u := fun heq ↦ hD.not_adj_symm (hF.subset_arcSet hvu) (heq ▸ hwv)
  have ⟨hF', hcard'⟩ :=
    isFeedbackArcSet_single_replace_in hD.isLoopless hF hFcard hinF houtF hinD hxv hvu hwv hwx
  exact ⟨_, hF', hcard', oddCycleComponentCount_lt_of_replace_arc horF hΔF
    (isOriented_ofArcSet_of_min_feedbackArcSet hD.isLoopless hF' hcard')
    (claim1 hD.isLoopless hΔ hF' hcard') hinF houtF hxv hvu
    (hD.isLoopless.ne_of_adj hwv) hwx hwu hnb hvC⟩

/-- Every finite oriented graph `D` with `Δ(D) ≤ 5` admits a feedback arc set `F` whose underlying
simple graph `(Digraph.ofArcSet F).toSimpleGraphInclusive` is bipartite (generalizing the
connected-graph statement by omitting the unused connectivity hypothesis). -/
theorem lemma1 [Fintype V] {D : Digraph V} (hD : D.IsOriented) (hΔ : D.maxTotalDegree ≤ 5) :
    ∃ F : Set (V × V),
      D.IsFeedbackArcSet F ∧ (Digraph.ofArcSet F).toSimpleGraphInclusive.IsBipartite := by
  let S : Set ℕ := {k : ℕ | ∃ F : Set (V × V),
    D.IsFeedbackArcSet F ∧ F.ncard = D.feedbackArcNumber ∧ oddCycleComponentCount F = k}
  have hSne : S.Nonempty := by
    obtain ⟨F, hF, hcard⟩ := D.exists_isFeedbackArcSet_ncard_eq_feedbackArcNumber
    exact ⟨oddCycleComponentCount F, F, hF, hcard, rfl⟩
  obtain ⟨F, hF, hFcard, hFc⟩ := Nat.sInf_mem hSne
  have hFmin : ∀ F' : Set (V × V), D.IsFeedbackArcSet F' → F'.ncard = D.feedbackArcNumber →
      oddCycleComponentCount F ≤ oddCycleComponentCount F' := fun F' hF' hcard' ↦
    hFc.symm ▸ Nat.sInf_le ⟨F', hF', hcard', rfl⟩
  refine ⟨F, hF, ?_⟩
  by_contra hnotbip
  have horF := isOriented_ofArcSet_of_min_feedbackArcSet hD.isLoopless hF hFcard
  have hΔF := claim1 hD.isLoopless hΔ hF hFcard
  have hexC : ∃ C : (Digraph.ofArcSet F).toSimpleGraphInclusive.ConnectedComponent,
      ¬ ((Digraph.ofArcSet F).toSimpleGraphInclusive.induce C.supp).IsBipartite := by
    by_contra hall; push Not at hall
    exact hnotbip ((isBipartite_iff_forall_connectedComponent _).mpr hall)
  obtain ⟨C, hCnb⟩ := hexC
  obtain ⟨v, hvC, hinF, houtF⟩ :=
    exists_inDeg_one_outDeg_one_of_nonBipartite_component horF hΔF hCnb
  have htotF : (Digraph.ofArcSet F).totalDegree v = 2 := by
    rw [Digraph.totalDegree_def, houtF, hinF]
  have hle_in := totalDegree_le_inDegree_of_min_feedbackArcSet hD.isLoopless hF hFcard v
  have hle_out := totalDegree_le_outDegree_of_min_feedbackArcSet hD.isLoopless hF hFcard v
  have htotD : D.outDegree v + D.inDegree v ≤ 5 := by
    rw [← Digraph.totalDegree_def]; exact (D.totalDegree_le_maxTotalDegree v).trans hΔ
  rcases le_total (D.inDegree v) (D.outDegree v) with hle | hle
  · obtain ⟨F', hF', hcard', hlt⟩ := exists_smaller_oddCycleComponentCount_of_oriented_inDeg_two
      hD hΔ hF hFcard hCnb hvC hinF houtF (by omega)
    have := hFmin F' hF' hcard'; omega
  · let Fr : Set (V × V) := Prod.swap ⁻¹' F
    have hGr : (Digraph.ofArcSet Fr).toSimpleGraphInclusive =
        (Digraph.ofArcSet F).toSimpleGraphInclusive := by
      change (Digraph.ofArcSet F).reverse.toSimpleGraphInclusive = _
      exact Digraph.toSimpleGraphInclusive_reverse _
    have hCr : ∃ Cr : (Digraph.ofArcSet Fr).toSimpleGraphInclusive.ConnectedComponent,
        ¬ ((Digraph.ofArcSet Fr).toSimpleGraphInclusive.induce Cr.supp).IsBipartite ∧
          v ∈ Cr.supp := hGr.symm ▸ ⟨C, hCnb, hvC⟩
    obtain ⟨Cr, hCrnb, hvCr⟩ := hCr
    obtain ⟨F'r, hF'r, hcard'r, hlt⟩ :=
      exists_smaller_oddCycleComponentCount_of_oriented_inDeg_two
        (Digraph.isOriented_reverse_iff.mpr hD)
        (by rw [Digraph.maxTotalDegree_reverse]; exact hΔ)
        (Digraph.isFeedbackArcSet_reverse_iff.mpr hF)
        (by rw [ncard_swap_preimage, hFcard, Digraph.feedbackArcNumber_reverse]) hCrnb hvCr
        (by change (Digraph.ofArcSet F).reverse.inDegree v = 1
            rw [Digraph.inDegree_reverse]; exact houtF)
        (by change (Digraph.ofArcSet F).reverse.outDegree v = 1
            rw [Digraph.outDegree_reverse]; exact hinF)
        (by rw [Digraph.inDegree_reverse]; omega)
    have hF' : D.IsFeedbackArcSet (Prod.swap ⁻¹' F'r) := by
      rw [← Digraph.reverse_reverse D]; exact Digraph.isFeedbackArcSet_reverse_iff.mpr hF'r
    have hle' := hFmin _ hF'
      (by rw [ncard_swap_preimage, hcard'r, Digraph.feedbackArcNumber_reverse])
    rw [oddCycleComponentCount_reverse] at hle' hlt
    omega

/-- Every finite oriented graph `D` with `Δ(D) ≤ 5` satisfies `2 * fvs(D) ≤ |V|`. -/
theorem thm_fvs5o_nat [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hΔ : D.maxTotalDegree ≤ 5) :
    2 * D.feedbackVertexNumber ≤ Fintype.card V := by
  obtain ⟨F, hF, hbip⟩ := lemma1 hD hΔ
  exact two_mul_fvs_le_card_of_bipartite_feedbackArcSet hD.isLoopless hF hbip

/-- Every finite oriented graph `D` with `Δ(D) ≤ 5` satisfies `fvs(D) ≤ |V| / 2`. -/
theorem thm_fvs5o [Fintype V] {D : Digraph V} (hD : D.IsOriented)
    (hΔ : D.maxTotalDegree ≤ 5) :
    (D.feedbackVertexNumber : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
  have hnat : (2 * D.feedbackVertexNumber : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast thm_fvs5o_nat hD hΔ
  linarith

end DeltaFiveOriented

/-! ### Section 7: Loopless Digraphs with `Δ(D) ≤ 5` -/

section DeltaFiveDigraphs

universe u

private lemma exists_isIndepSet_card_le_three_mul :
    ∀ (n : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → (∀ v : V, G.degree v ≤ 2) →
      ∃ I : Set V, G.IsIndepSet I ∧ Fintype.card V ≤ 3 * I.ncard := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hcard hdeg
    classical
    by_cases hempty : IsEmpty V
    · exact ⟨∅, by simp [SimpleGraph.IsIndepSet], by simp [Fintype.card_eq_zero]⟩
    · obtain ⟨v⟩ := not_isEmpty_iff.mp hempty
      let R : Set V := insert v (G.neighborSet v)
      let G' : SimpleGraph (Rᶜ : Set V) := G.induce Rᶜ
      have hR_le : R.ncard ≤ 3 := by
        have hle := Set.ncard_insert_le v (G.neighborSet v)
        rw [ncard_neighborSet_eq_degree G v] at hle
        have := hdeg v; dsimp only [R]; omega
      have hR_pos : 1 ≤ R.ncard := (Set.ncard_pos (Set.toFinite R)).mpr ⟨v, Set.mem_insert v _⟩
      have hcard_split : Fintype.card (Rᶜ : Set V) + R.ncard = Fintype.card V := by
        have h1 : Fintype.card (Rᶜ : Set V) = Rᶜ.ncard := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        rw [h1, ← Set.ncard_union_eq disjoint_compl_left (Set.toFinite _) (Set.toFinite _),
          Set.compl_union_self, Set.ncard_univ, Nat.card_eq_fintype_card]
      have hdeg' : ∀ x : (Rᶜ : Set V), G'.degree x ≤ 2 := fun x ↦ by
        have hle : G'.degree x ≤ G.degree x.1 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_le_card_of_injOn Subtype.val
            (fun y hy ↦ by
              simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy ⊢; exact hy)
            (fun _ _ _ _ h ↦ Subtype.ext h)
        exact hle.trans (hdeg x.1)
      obtain ⟨I', hI'ind, hI'card⟩ := ih (Fintype.card (Rᶜ : Set V)) (by omega) G' rfl hdeg'
      let I : Set V := insert v (Subtype.val '' I')
      have hv_not_img : v ∉ Subtype.val '' I' := fun ⟨x, _, hxv⟩ ↦
        x.2 (hxv ▸ Set.mem_insert v _)
      have hI_ind : G.IsIndepSet I := by
        intro a ha b hb hne hadj
        rcases ha with ha | ⟨x, hx, rfl⟩ <;> rcases hb with hb | ⟨y, hy, rfl⟩
        · exact hne (ha.trans hb.symm)
        · exact y.2 (Set.mem_insert_of_mem v (ha ▸ hadj))
        · exact x.2 (Set.mem_insert_of_mem v (hb ▸ hadj.symm))
        · exact hI'ind hx hy (fun hxy ↦ hne (congrArg Subtype.val hxy)) hadj
      have hI_card : I.ncard = I'.ncard + 1 := by
        rw [Set.ncard_insert_of_notMem hv_not_img (Set.toFinite _),
          Set.ncard_image_of_injective I' Subtype.val_injective]
      exact ⟨I, hI_ind, by omega⟩

private lemma exists_isVertexCover_three_mul_le_two_mul_card {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 2) :
    ∃ S : Set V, G.IsVertexCover S ∧ 3 * S.ncard ≤ 2 * Fintype.card V := by
  obtain ⟨I, hIind, hIcard⟩ := exists_isIndepSet_card_le_three_mul (Fintype.card V) G rfl hdeg
  refine ⟨Iᶜ, SimpleGraph.isVertexCover_compl.mpr hIind, ?_⟩
  have hsum : Iᶜ.ncard + I.ncard = Fintype.card V := by
    rw [← Set.ncard_union_eq disjoint_compl_left (Set.toFinite _) (Set.toFinite _),
      Set.compl_union_self, Set.ncard_univ, Nat.card_eq_fintype_card]
  omega

/-- Every finite loopless digraph `D` with `Δ(D) ≤ 5` satisfies `3 * fvs(D) ≤ 2 * |V|`. -/
theorem thm_fvs5di_nat {V : Type*} [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    (hΔ : D.maxTotalDegree ≤ 5) :
    3 * D.feedbackVertexNumber ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨F, hF, hFcard⟩ := D.exists_isFeedbackArcSet_ncard_eq_feedbackArcNumber
  have horF := isOriented_ofArcSet_of_min_feedbackArcSet hD hF hFcard
  have hΔF := claim1 hD hΔ hF hFcard
  have hdeg : ∀ v : V, (Digraph.ofArcSet F).toSimpleGraphInclusive.degree v ≤ 2 := fun v ↦ by
    rw [← totalDegree_eq_simpleGraph_degree horF v]
    exact ((Digraph.ofArcSet F).totalDegree_le_maxTotalDegree v).trans hΔF
  obtain ⟨S, hScov, hScard⟩ :=
    exists_isVertexCover_three_mul_le_two_mul_card (Digraph.ofArcSet F).toSimpleGraphInclusive hdeg
  have hfvs := Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet
    (Digraph.IsFeedbackVertexSet.of_feedbackArcSet_vertexCover hD hF hScov)
  omega

/-- Every finite loopless digraph `D` with `Δ(D) ≤ 5` satisfies `fvs(D) ≤ 2 * |V| / 3`. -/
theorem thm_fvs5di {V : Type*} [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    (hΔ : D.maxTotalDegree ≤ 5) :
    (D.feedbackVertexNumber : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 := by
  have hnat : (3 * D.feedbackVertexNumber : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by
    exact_mod_cast thm_fvs5di_nat hD hΔ
  linarith

end DeltaFiveDigraphs

end Papers.arxiv_2512_01676
