module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Berend, Michael D. Boshernitzan, "A
   cop-robber game on metric graphs", arXiv:2512.18468, https://arxiv.org/abs/2512.18468v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel Berend and Michael D. Boshernitzan,
"A cop-robber game on metric graphs", arXiv:2512.18468 (v1), https://arxiv.org/abs/2512.18468v1.
Original paper copyright (c) 2025 Daniel Berend and Michael D. Boshernitzan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2512_18468/README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import PaperLib.Analysis.MetricGraph.MetricTree
public import Papers.arxiv_2512_18468.Defs

/-!
# Double-Tree Closed Covering Walks and Trajectories on Compact Metric Graphs

This module formalizes the combinatorial and continuous covering-walk constructions on compact
connected metric multigraphs from Daniel Berend and Michael D. Boshernitzan (`arXiv:2512.18468v1`,
Section 5) under standard Lean axioms:

1. **Total bounded-edge length**: `totalEdgeLength` ($\Lambda = \sum_{e \in E(G)} \ell_e$), defined
   via a finite-support sum so that public theorems require no auxiliary `Fintype` assumptions.
2. **Walk incidence, loop splicing, and double-tree covering walk**: `Walk.visitsVertex`,
   `Walk.usesEdge`, `Walk.spliceAt`, and `exists_covering_closed_walk`, constructing from any root
   vertex $v_0$ a closed combinatorial walk of length $2\Lambda$ visiting every vertex and
   traversing every bounded edge (allowing self-loops, parallel edges, and edgeless graphs).
3. **Continuous walk parameterizations and arbitrary-start covering curves**: `walkUnitCurve`,
   `walkCurve`, linear bounded-edge sweep intervals `exists_subinterval_walkCurve_sweep`, and
   `exists_covering_curve_from` producing a unit-speed closed trajectory of length at most
   $2\Lambda$ starting and ending at any given point $x \in G.\mathrm{Point}$ and visiting all of
   $G.\mathrm{Point}$.

## Main declarations

- `totalEdgeLength`, `totalEdgeLength_nonneg`, `totalEdgeLength_eq_sum`: total bounded-edge length
  $\Lambda$ of a metric multigraph.
- `Walk.visitsVertex`, `Walk.usesEdge`, `Walk.spliceAt`, `exists_covering_closed_walk`: vertex/edge
  incidence predicates, first-visit loop splicing, and double-tree closed covering walk.
- `walkUnitCurve`, `walkCurve`, `lipschitzWith_walkCurve`, `exists_subinterval_walkCurve_sweep`,
  `exists_covering_curve_from`: continuous constant-speed walk trajectories and arbitrary-start
  surjective closed covering curves of length at most $2\Lambda$.

## Source correspondence

- `arXiv:2512.18468v1`, Section 5 (proof of `\label{finiteness-of-critical-speed}`, double-tree
  covering walk of length $L = 2\Lambda$): `totalEdgeLength`, `exists_covering_closed_walk`,
  `walkCurve`, `exists_covering_curve_from`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_18468

open MetricGraph
open scoped Papers.arxiv_2512_18468

/-! ### 1. Total Bounded-Edge Length -/

section TotalEdgeLength

/-- Total bounded-edge length $\Lambda = \sum_{e} \ell_e$ of a metric multigraph `G`, defined via a
finite-support sum so that signatures require no `Fintype` assumption on `BEdge`. -/
noncomputable def totalEdgeLength {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) : ℝ :=
  ∑ᶠ e : BEdge, G.edgeLen e

/-- Definitional unfolding of `totalEdgeLength G` as `∑ᶠ e, G.edgeLen e`. -/
lemma totalEdgeLength_def {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) :
    totalEdgeLength G = ∑ᶠ e : BEdge, G.edgeLen e := by rfl

/-- On a finite bounded-edge type, `totalEdgeLength G` equals the `Finset.univ` sum of edge
lengths. -/
theorem totalEdgeLength_eq_sum {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    [Fintype BEdge] : totalEdgeLength G = ∑ e : BEdge, G.edgeLen e := by
  rw [totalEdgeLength_def, finsum_eq_sum_of_fintype]

/-- The total bounded-edge length `totalEdgeLength G` is always nonnegative. -/
theorem totalEdgeLength_nonneg {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) :
    0 ≤ totalEdgeLength G := by
  rw [totalEdgeLength_def]
  by_cases hfin : (Function.support G.edgeLen).Finite
  · rw [finsum_eq_sum _ hfin]
    exact Finset.sum_nonneg fun e _ ↦ G.edgeLen_nonneg e
  · rw [finsum_of_infinite_support hfin]

/-- When `BEdge` is empty, `totalEdgeLength G` vanishes. -/
@[simp] theorem totalEdgeLength_eq_zero_of_isEmpty {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [IsEmpty BEdge] : totalEdgeLength G = 0 := by
  let _ : Fintype BEdge := Fintype.ofIsEmpty
  rw [totalEdgeLength_eq_sum]
  simp

end TotalEdgeLength

/-! ### 2. Combinatorial Walk Incidence, Loop Splicing, and Double-Tree Covering Walk -/

section CoveringWalk

/-- Predicate asserting that combinatorial walk `p` visits vertex `w`. -/
def Walk.visitsVertex {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} (w : V) :
    ∀ {u v : V}, G.Walk u v → Prop
  | u, _, .nil _ => u = w
  | u, _, .consFwd _ _ _ p | u, _, .consBwd _ _ _ p => u = w ∨ Walk.visitsVertex w p

/-- `Walk.nil u` visits `w` if and only if `u = w`. -/
@[simp] lemma Walk.visitsVertex_nil {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (w u : V) : Walk.visitsVertex w (Walk.nil (G := G) u) ↔ u = w := Iff.rfl

/-- `Walk.consFwd` visits `w` if and only if its start vertex equals `w` or its tail visits `w`. -/
@[simp] lemma Walk.visitsVertex_consFwd {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (w : V) {u v z : V} (e : BEdge) (hs : G.src e = u) (ht : G.tgt e = v) (p : G.Walk v z) :
    Walk.visitsVertex w (Walk.consFwd e hs ht p) ↔ u = w ∨ Walk.visitsVertex w p := Iff.rfl

/-- `Walk.consBwd` visits `w` if and only if its start vertex equals `w` or its tail visits `w`. -/
@[simp] lemma Walk.visitsVertex_consBwd {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (w : V) {u v z : V} (e : BEdge) (ht : G.tgt e = u) (hs : G.src e = v) (p : G.Walk v z) :
    Walk.visitsVertex w (Walk.consBwd e ht hs p) ↔ u = w ∨ Walk.visitsVertex w p := Iff.rfl

/-- Every combinatorial walk `p : G.Walk u v` visits its starting vertex `u`. -/
lemma Walk.visitsVertex_left {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v : V} (p : G.Walk u v) : Walk.visitsVertex u p := by
  cases p <;> simp

/-- Every combinatorial walk `p : G.Walk u v` visits its ending vertex `v`. -/
lemma Walk.visitsVertex_right {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v : V} (p : G.Walk u v) : Walk.visitsVertex v p := by
  induction p with
  | nil _ => rfl
  | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => exact Or.inr ih

/-- A concatenated walk `p.append q` visits `w` if and only if `p` or `q` visits `w`. -/
@[simp] lemma Walk.visitsVertex_append {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (w : V) {u v z : V} (p : G.Walk u v) (q : G.Walk v z) :
    Walk.visitsVertex w (p.append q) ↔ Walk.visitsVertex w p ∨ Walk.visitsVertex w q := by
  induction p with
  | nil _ =>
    simp only [Walk.nil_append, Walk.visitsVertex_nil]
    exact ⟨Or.inr, fun h ↦ h.elim (fun heq ↦ heq ▸ Walk.visitsVertex_left q) id⟩
  | consFwd _ _ _ _ ih => simp [ih, or_assoc]
  | consBwd _ _ _ _ ih => simp [ih, or_assoc]

/-- Predicate asserting that combinatorial walk `p` traverses bounded edge `e`. -/
def Walk.usesEdge {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} (e : BEdge) :
    ∀ {u v : V}, G.Walk u v → Prop
  | _, _, .nil _ => False
  | _, _, .consFwd e' _ _ p | _, _, .consBwd e' _ _ p => e' = e ∨ Walk.usesEdge e p

/-- `Walk.nil u` traverses no bounded edges. -/
@[simp] lemma Walk.usesEdge_nil {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (e : BEdge) (u : V) : Walk.usesEdge e (Walk.nil (G := G) u) ↔ False := Iff.rfl

/-- `Walk.consFwd e' ... p` traverses `e` if and only if `e' = e` or `p` traverses `e`. -/
@[simp] lemma Walk.usesEdge_consFwd {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (e : BEdge) {u v z : V} (e' : BEdge) (hs : G.src e' = u) (ht : G.tgt e' = v)
    (p : G.Walk v z) :
    Walk.usesEdge e (Walk.consFwd e' hs ht p) ↔ e' = e ∨ Walk.usesEdge e p := Iff.rfl

/-- `Walk.consBwd e' ... p` traverses `e` if and only if `e' = e` or `p` traverses `e`. -/
@[simp] lemma Walk.usesEdge_consBwd {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (e : BEdge) {u v z : V} (e' : BEdge) (ht : G.tgt e' = u) (hs : G.src e' = v)
    (p : G.Walk v z) :
    Walk.usesEdge e (Walk.consBwd e' ht hs p) ↔ e' = e ∨ Walk.usesEdge e p := Iff.rfl

/-- A concatenated walk `p.append q` traverses `e` if and only if `p` or `q` traverses `e`. -/
@[simp] lemma Walk.usesEdge_append {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (e : BEdge) {u v z : V} (p : G.Walk u v) (q : G.Walk v z) :
    Walk.usesEdge e (p.append q) ↔ Walk.usesEdge e p ∨ Walk.usesEdge e q := by
  induction p with
  | nil _ => simp
  | consFwd _ _ _ _ ih => simp [ih, or_assoc]
  | consBwd _ _ _ _ ih => simp [ih, or_assoc]

/-- Splice closed walk `loop : G.Walk w w` into `p` at the first vertex equal to `w`. -/
noncomputable def Walk.spliceAt {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} (w : V)
    (loop : G.Walk w w) : ∀ {u v : V}, G.Walk u v → G.Walk u v
  | u, _, .nil _ => by
    classical
    exact if h : w = u then h ▸ loop else .nil u
  | u, _, .consFwd e hs ht p => by
    classical
    exact if h : w = u then (h ▸ loop).append (.consFwd e hs ht p)
      else .consFwd e hs ht (Walk.spliceAt w loop p)
  | u, _, .consBwd e ht hs p => by
    classical
    exact if h : w = u then (h ▸ loop).append (.consBwd e ht hs p)
      else .consBwd e ht hs (Walk.spliceAt w loop p)

/-- Splicing `loop : G.Walk w w` into a walk `p` that visits `w` increases the length of `p` by
`loop.length`. -/
theorem Walk.length_spliceAt_of_visitsVertex {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v w : V} (loop : G.Walk w w) {p : G.Walk u v} (hw : Walk.visitsVertex w p) :
    (Walk.spliceAt w loop p).length = p.length + loop.length := by
  classical
  induction p with
  | nil u =>
    have hwu : w = u := hw.symm
    subst hwu
    simp [Walk.spliceAt]
  | consFwd e hs ht q ih =>
    dsimp only [Walk.spliceAt]
    split_ifs with hwu
    · subst hwu
      rw [Walk.length_append, add_comm]
    · rcases hw with rfl | hwq
      · exact absurd rfl hwu
      · rw [Walk.length_consFwd, Walk.length_consFwd, ih hwq, add_assoc]
  | consBwd e ht hs q ih =>
    dsimp only [Walk.spliceAt]
    split_ifs with hwu
    · subst hwu
      rw [Walk.length_append, add_comm]
    · rcases hw with rfl | hwq
      · exact absurd rfl hwu
      · rw [Walk.length_consBwd, Walk.length_consBwd, ih hwq, add_assoc]

/-- Splicing `loop : G.Walk w w` into a walk `p` that visits `w` visits `z` if and only if `p` or
`loop` visits `z`. -/
theorem Walk.visitsVertex_spliceAt_of_visitsVertex {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} {u v w z : V} (loop : G.Walk w w) {p : G.Walk u v}
    (hw : Walk.visitsVertex w p) :
    Walk.visitsVertex z (Walk.spliceAt w loop p) ↔
      Walk.visitsVertex z p ∨ Walk.visitsVertex z loop := by
  classical
  induction p with
  | nil u =>
    have hwu : w = u := hw.symm
    subst hwu
    simp only [Walk.spliceAt, ↓reduceDIte, Walk.visitsVertex_nil]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hzu ↦ hzu ▸ Walk.visitsVertex_left loop) id⟩
  | consFwd e hs ht q ih =>
    dsimp only [Walk.spliceAt]
    split_ifs with hwu
    · subst hwu
      rw [Walk.visitsVertex_append, or_comm]
    · rcases hw with rfl | hwq
      · exact absurd rfl hwu
      · rw [Walk.visitsVertex_consFwd, Walk.visitsVertex_consFwd, ih hwq, or_assoc]
  | consBwd e ht hs q ih =>
    dsimp only [Walk.spliceAt]
    split_ifs with hwu
    · subst hwu
      rw [Walk.visitsVertex_append, or_comm]
    · rcases hw with rfl | hwq
      · exact absurd rfl hwu
      · rw [Walk.visitsVertex_consBwd, Walk.visitsVertex_consBwd, ih hwq, or_assoc]

/-- Splicing `loop : G.Walk w w` into a walk `p` that visits `w` traverses `e₀` if and only if `p`
or `loop` traverses `e₀`. -/
theorem Walk.usesEdge_spliceAt_of_visitsVertex {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} {u v w : V} {e₀ : BEdge} (loop : G.Walk w w) {p : G.Walk u v}
    (hw : Walk.visitsVertex w p) :
    Walk.usesEdge e₀ (Walk.spliceAt w loop p) ↔
      Walk.usesEdge e₀ p ∨ Walk.usesEdge e₀ loop := by
  classical
  induction p with
  | nil u =>
    have hwu : w = u := hw.symm
    subst hwu
    simp [Walk.spliceAt]
  | consFwd e hs ht q ih =>
    dsimp only [Walk.spliceAt]
    split_ifs with hwu
    · subst hwu
      rw [Walk.usesEdge_append, or_comm]
    · rcases hw with rfl | hwq
      · exact absurd rfl hwu
      · rw [Walk.usesEdge_consFwd, Walk.usesEdge_consFwd, ih hwq, or_assoc]
  | consBwd e ht hs q ih =>
    dsimp only [Walk.spliceAt]
    split_ifs with hwu
    · subst hwu
      rw [Walk.usesEdge_append, or_comm]
    · rcases hw with rfl | hwq
      · exact absurd rfl hwu
      · rw [Walk.usesEdge_consBwd, Walk.usesEdge_consBwd, ih hwq, or_assoc]

private def edgeDetourSrc {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) (e : BEdge) :
    G.Walk (G.src e) (G.src e) :=
  .consFwd e rfl rfl (.consBwd e rfl rfl (.nil _))

private def edgeDetourTgt {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray) (e : BEdge) :
    G.Walk (G.tgt e) (G.tgt e) :=
  .consBwd e rfl rfl (.consFwd e rfl rfl (.nil _))

private lemma length_edgeDetourSrc {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (e : BEdge) : (edgeDetourSrc G e).length = 2 * G.edgeLen e := by
  simp only [edgeDetourSrc, Walk.length_consFwd, Walk.length_consBwd, Walk.length_nil]
  ring

private lemma length_edgeDetourTgt {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (e : BEdge) : (edgeDetourTgt G e).length = 2 * G.edgeLen e := by
  simp only [edgeDetourTgt, Walk.length_consBwd, Walk.length_consFwd, Walk.length_nil]
  ring

private lemma visitsVertex_edgeDetourSrc {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (e : BEdge) (z : V) :
    Walk.visitsVertex z (edgeDetourSrc G e) ↔ G.src e = z ∨ G.tgt e = z := by
  simp only [edgeDetourSrc, Walk.visitsVertex_consFwd, Walk.visitsVertex_consBwd,
    Walk.visitsVertex_nil]
  tauto

private lemma visitsVertex_edgeDetourTgt {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (e : BEdge) (z : V) :
    Walk.visitsVertex z (edgeDetourTgt G e) ↔ G.tgt e = z ∨ G.src e = z := by
  simp only [edgeDetourTgt, Walk.visitsVertex_consBwd, Walk.visitsVertex_consFwd,
    Walk.visitsVertex_nil]
  tauto

private lemma usesEdge_edgeDetourSrc {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (e e₀ : BEdge) : Walk.usesEdge e₀ (edgeDetourSrc G e) ↔ e = e₀ := by
  simp [edgeDetourSrc]

private lemma usesEdge_edgeDetourTgt {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (e e₀ : BEdge) : Walk.usesEdge e₀ (edgeDetourTgt G e) ↔ e = e₀ := by
  simp [edgeDetourTgt]

private lemma exists_cut_edge_of_walk {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (U : Set V) {u w : V} (hu : u ∈ U) (hw : w ∉ U) (q : G.Walk u w) :
    ∃ e : BEdge, (G.src e ∈ U ∧ G.tgt e ∉ U) ∨ (G.tgt e ∈ U ∧ G.src e ∉ U) := by
  induction q with
  | nil z => exact absurd hu hw
  | @consFwd a b _ e hs ht r ih =>
    by_cases hb : b ∈ U
    · exact ih hb hw
    · exact ⟨e, Or.inl ⟨hs.symm ▸ hu, ht.symm ▸ hb⟩⟩
  | @consBwd a b _ e ht hs r ih =>
    by_cases hb : b ∈ U
    · exact ih hb hw
    · exact ⟨e, Or.inr ⟨ht.symm ▸ hu, hs.symm ▸ hb⟩⟩

private lemma exists_spanning_tree_walk_aux {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fintype V]
    (hpre : G.IsPreconnected) (v₀ : V) :
    ∀ (k : ℕ) (U : Finset V) (T : Finset BEdge) (p : G.Walk v₀ v₀),
      Fintype.card V - U.card ≤ k →
      v₀ ∈ U →
      (∀ u ∈ U, Walk.visitsVertex u p) →
      (∀ e ∈ T, G.src e ∈ U ∧ G.tgt e ∈ U) →
      (∀ e ∈ T, Walk.usesEdge e p) →
      p.length = 2 * ∑ e ∈ T, G.edgeLen e →
      ∃ (T' : Finset BEdge) (p' : G.Walk v₀ v₀),
        (∀ v : V, Walk.visitsVertex v p') ∧
        (∀ e ∈ T', Walk.usesEdge e p') ∧
        p'.length = 2 * ∑ e ∈ T', G.edgeLen e
  | 0, U, T, p, hk, _, hvis, _, huse, hlen => by
    have hcard : U.card = Fintype.card V := le_antisymm (Finset.card_le_univ U) (by omega)
    have hU : U = Finset.univ := Finset.eq_univ_of_card U hcard
    exact ⟨T, p, fun v ↦ hvis v (hU ▸ Finset.mem_univ v), huse, hlen⟩
  | k + 1, U, T, p, hk, hv₀, hvis, hT_end, huse, hlen => by
    classical
    by_cases hall : ∀ v : V, v ∈ U
    · exact ⟨T, p, fun v ↦ hvis v (hall v), huse, hlen⟩
    · push Not at hall
      obtain ⟨w, hw⟩ := hall
      obtain ⟨q⟩ := hpre v₀ w
      obtain ⟨e, he_cut⟩ := exists_cut_edge_of_walk (U : Set V) hv₀ hw q
      have he_not_T : e ∉ T := fun heT ↦ by
        rcases he_cut with ⟨_, hnot⟩ | ⟨_, hnot⟩
        · exact hnot (hT_end e heT).2
        · exact hnot (hT_end e heT).1
      rcases he_cut with ⟨hsU, htU⟩ | ⟨htU, hsU⟩
      · let U' := insert (G.tgt e) U
        let T' := insert e T
        let p' := Walk.spliceAt (G.src e) (edgeDetourSrc G e) p
        have hcard_U' : U'.card = U.card + 1 := Finset.card_insert_of_notMem htU
        have hlt_univ : U.card < Fintype.card V := by
          by_contra! hge
          have heq := Finset.eq_univ_of_card U (le_antisymm (Finset.card_le_univ U) hge)
          exact hw (heq ▸ Finset.mem_univ w)
        have hsrc_vis : Walk.visitsVertex (G.src e) p := hvis _ hsU
        refine exists_spanning_tree_walk_aux G hpre v₀ k U' T' p' (by omega)
          (Finset.mem_insert_of_mem hv₀) ?_ ?_ ?_ ?_
        · intro z hz
          rw [Walk.visitsVertex_spliceAt_of_visitsVertex _ hsrc_vis, visitsVertex_edgeDetourSrc]
          rcases Finset.mem_insert.mp hz with rfl | hzU
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (hvis z hzU)
        · intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | he'T
          · exact ⟨Finset.mem_insert_of_mem hsU, Finset.mem_insert_self _ _⟩
          · exact ⟨Finset.mem_insert_of_mem (hT_end e' he'T).1,
              Finset.mem_insert_of_mem (hT_end e' he'T).2⟩
        · intro e' he'
          rw [Walk.usesEdge_spliceAt_of_visitsVertex _ hsrc_vis, usesEdge_edgeDetourSrc]
          rcases Finset.mem_insert.mp he' with rfl | he'T
          · exact Or.inr rfl
          · exact Or.inl (huse e' he'T)
        · rw [Walk.length_spliceAt_of_visitsVertex _ hsrc_vis, hlen, length_edgeDetourSrc,
            Finset.sum_insert he_not_T]
          ring
      · let U' := insert (G.src e) U
        let T' := insert e T
        let p' := Walk.spliceAt (G.tgt e) (edgeDetourTgt G e) p
        have hcard_U' : U'.card = U.card + 1 := Finset.card_insert_of_notMem hsU
        have hlt_univ : U.card < Fintype.card V := by
          by_contra! hge
          have heq := Finset.eq_univ_of_card U (le_antisymm (Finset.card_le_univ U) hge)
          exact hw (heq ▸ Finset.mem_univ w)
        have htgt_vis : Walk.visitsVertex (G.tgt e) p := hvis _ htU
        refine exists_spanning_tree_walk_aux G hpre v₀ k U' T' p' (by omega)
          (Finset.mem_insert_of_mem hv₀) ?_ ?_ ?_ ?_
        · intro z hz
          rw [Walk.visitsVertex_spliceAt_of_visitsVertex _ htgt_vis, visitsVertex_edgeDetourTgt]
          rcases Finset.mem_insert.mp hz with rfl | hzU
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (hvis z hzU)
        · intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | he'T
          · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem htU⟩
          · exact ⟨Finset.mem_insert_of_mem (hT_end e' he'T).1,
              Finset.mem_insert_of_mem (hT_end e' he'T).2⟩
        · intro e' he'
          rw [Walk.usesEdge_spliceAt_of_visitsVertex _ htgt_vis, usesEdge_edgeDetourTgt]
          rcases Finset.mem_insert.mp he' with rfl | he'T
          · exact Or.inr rfl
          · exact Or.inl (huse e' he'T)
        · rw [Walk.length_spliceAt_of_visitsVertex _ htgt_vis, hlen, length_edgeDetourTgt,
            Finset.sum_insert he_not_T]
          ring

private lemma splice_remaining_edges_aux {V BEdge Ray : Type*} (G : MetricGraph V BEdge Ray)
    (v₀ : V) (R : Finset BEdge) (p : G.Walk v₀ v₀)
    (hvis : ∀ v : V, Walk.visitsVertex v p) :
    ∃ p' : G.Walk v₀ v₀,
      (∀ v : V, Walk.visitsVertex v p') ∧
      (∀ e : BEdge, Walk.usesEdge e p → Walk.usesEdge e p') ∧
      (∀ e ∈ R, Walk.usesEdge e p') ∧
      p'.length = p.length + 2 * ∑ e ∈ R, G.edgeLen e := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    exact ⟨p, hvis, fun _ h ↦ h, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
  | @insert e₀ S he₀ ih =>
    obtain ⟨p₁, hvis₁, hmono₁, hS₁, hlen₁⟩ := ih
    let p₂ := Walk.spliceAt (G.src e₀) (edgeDetourSrc G e₀) p₁
    have hs_vis : Walk.visitsVertex (G.src e₀) p₁ := hvis₁ (G.src e₀)
    refine ⟨p₂, ?_, ?_, ?_, ?_⟩
    · intro v
      rw [Walk.visitsVertex_spliceAt_of_visitsVertex _ hs_vis]
      exact Or.inl (hvis₁ v)
    · intro e he
      rw [Walk.usesEdge_spliceAt_of_visitsVertex _ hs_vis]
      exact Or.inl (hmono₁ e he)
    · intro e he
      rw [Walk.usesEdge_spliceAt_of_visitsVertex _ hs_vis, usesEdge_edgeDetourSrc]
      rcases Finset.mem_insert.mp he with rfl | heS
      · exact Or.inr rfl
      · exact Or.inl (hS₁ e heS)
    · rw [Walk.length_spliceAt_of_visitsVertex _ hs_vis, hlen₁, length_edgeDetourSrc,
        Finset.sum_insert he₀]
      ring

/-- **Double-tree closed covering walk**: on any connected, combinatorially compact metric
multigraph `G` and root vertex `v₀ : V`, there exists a closed combinatorial walk `p : G.Walk v₀ v₀`
that visits every vertex, traverses every bounded edge, and has exact length
`2 * totalEdgeLength G` (hence at most `2 * totalEdgeLength G`). -/
theorem exists_covering_closed_walk {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsConnected] [Fact G.IsCompactGraph] (v₀ : V) :
    ∃ p : G.Walk v₀ v₀,
      (∀ v : V, Walk.visitsVertex v p) ∧
      (∀ e : BEdge, Walk.usesEdge e p) ∧
      p.length = 2 * totalEdgeLength G ∧
      p.length ≤ 2 * totalEdgeLength G := by
  classical
  have hconn : G.IsConnected := Fact.out
  have : Finite BEdge := (G.isCompactGraph_iff.mp Fact.out).1
  have : Finite V := hconn.finite_of_finite_edges
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype BEdge := Fintype.ofFinite BEdge
  obtain ⟨T, p₁, hvis₁, huse₁, hlen₁⟩ :=
    exists_spanning_tree_walk_aux G hconn.isPreconnected v₀ (Fintype.card V) {v₀} ∅ (.nil v₀)
      (Nat.sub_le _ _) (Finset.mem_singleton_self v₀)
      (fun u hu ↦ by rw [Finset.mem_singleton.mp hu]; exact Walk.visitsVertex_left _)
      (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (by simp)
  obtain ⟨p₂, hvis₂, hmono₂, hrem₂, hlen₂⟩ :=
    splice_remaining_edges_aux G v₀ (Finset.univ \ T) p₁ hvis₁
  have hsum : (∑ e ∈ T, G.edgeLen e) + ∑ e ∈ Finset.univ \ T, G.edgeLen e =
      totalEdgeLength G := by
    rw [totalEdgeLength_eq_sum, add_comm, Finset.sum_sdiff (Finset.subset_univ T)]
  have hlen_eq : p₂.length = 2 * totalEdgeLength G := by
    rw [hlen₂, hlen₁, ← mul_add, hsum]
  refine ⟨p₂, hvis₂, fun e ↦ ?_, hlen_eq, hlen_eq.le⟩
  by_cases heT : e ∈ T
  · exact hmono₂ e (huse₁ e heT)
  · exact hrem₂ e (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heT⟩)

end CoveringWalk

/-! ### 3. Continuous Walk Parameterizations and Arbitrary-Start Covering Curves -/

section WalkParameterization

/-- Unit-speed continuous parameterization of a combinatorial walk `p : G.Walk u v`, clamped to
`.vertex u` for `t ≤ 0` and to `.vertex v` for `t ≥ p.length`. -/
noncomputable def walkUnitCurve {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray} :
    ∀ {u v : V}, G.Walk u v → ℝ → G.Point
  | u, _, .nil _ => fun _ ↦ .vertex u
  | _, _, .consFwd e _ _ q => fun t ↦
    if t ≤ G.edgeLen e then G.edgeMap e t else walkUnitCurve q (t - G.edgeLen e)
  | _, _, .consBwd e _ _ q => fun t ↦
    if t ≤ G.edgeLen e then G.edgeMap e (G.edgeLen e - t) else walkUnitCurve q (t - G.edgeLen e)

/-- Definitional unfolding of `walkUnitCurve` on `Walk.nil`. -/
@[simp] lemma walkUnitCurve_nil {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    (u : V) (t : ℝ) : walkUnitCurve (Walk.nil (G := G) u) t = .vertex u := by rfl

/-- Definitional unfolding of `walkUnitCurve` on `Walk.consFwd`. -/
lemma walkUnitCurve_consFwd {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v w : V} (e : BEdge) (hs : G.src e = u) (ht : G.tgt e = v) (q : G.Walk v w) (t : ℝ) :
    walkUnitCurve (Walk.consFwd e hs ht q) t =
      if t ≤ G.edgeLen e then G.edgeMap e t else walkUnitCurve q (t - G.edgeLen e) := by rfl

/-- Definitional unfolding of `walkUnitCurve` on `Walk.consBwd`. -/
lemma walkUnitCurve_consBwd {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v w : V} (e : BEdge) (ht : G.tgt e = u) (hs : G.src e = v) (q : G.Walk v w) (t : ℝ) :
    walkUnitCurve (Walk.consBwd e ht hs q) t =
      if t ≤ G.edgeLen e then G.edgeMap e (G.edgeLen e - t)
      else walkUnitCurve q (t - G.edgeLen e) := by rfl

/-- For `t ≤ 0`, `walkUnitCurve p t` equals the starting vertex `.vertex u`. -/
theorem walkUnitCurve_of_nonpos {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v : V} (p : G.Walk u v) {t : ℝ} (ht : t ≤ 0) : walkUnitCurve p t = .vertex u := by
  cases p with
  | nil u => rfl
  | consFwd e hs _ q =>
    rw [walkUnitCurve_consFwd, ite_eq_left_iff.mpr fun h ↦ absurd (ht.trans (G.edgeLen_nonneg e)) h,
      G.edgeMap_of_le_zero e ht, hs]
  | consBwd e htgt _ q =>
    rw [walkUnitCurve_consBwd, ite_eq_left_iff.mpr fun h ↦ absurd (ht.trans (G.edgeLen_nonneg e)) h,
      G.edgeMap_of_ge_edgeLen e (by linarith), htgt]

/-- At `t = 0`, `walkUnitCurve p 0` equals `.vertex u`. -/
@[simp] theorem walkUnitCurve_zero {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v : V} (p : G.Walk u v) : walkUnitCurve p 0 = .vertex u :=
  walkUnitCurve_of_nonpos p le_rfl

/-- Shift identity along `Walk.consFwd` for nonnegative tail parameter `τ ≥ 0`. -/
theorem walkUnitCurve_consFwd_add {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v w : V} (e : BEdge) (hs : G.src e = u) (ht : G.tgt e = v) (q : G.Walk v w)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    walkUnitCurve (Walk.consFwd e hs ht q) (G.edgeLen e + τ) = walkUnitCurve q τ := by
  rw [walkUnitCurve_consFwd]
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · rw [add_zero, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, G.edgeMap_edgeLen, ht,
      walkUnitCurve_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith), add_sub_cancel_left]

/-- Shift identity along `Walk.consBwd` for nonnegative tail parameter `τ ≥ 0`. -/
theorem walkUnitCurve_consBwd_add {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v w : V} (e : BEdge) (ht : G.tgt e = u) (hs : G.src e = v) (q : G.Walk v w)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    walkUnitCurve (Walk.consBwd e ht hs q) (G.edgeLen e + τ) = walkUnitCurve q τ := by
  rw [walkUnitCurve_consBwd]
  rcases eq_or_lt_of_le hτ with rfl | hpos
  · rw [add_zero, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, sub_self, G.edgeMap_zero, hs,
      walkUnitCurve_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith), add_sub_cancel_left]

/-- For `t ≥ p.length`, `walkUnitCurve p t` equals the ending vertex `.vertex v`. -/
theorem walkUnitCurve_of_ge_length {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v : V} (p : G.Walk u v) {t : ℝ} (ht : p.length ≤ t) : walkUnitCurve p t = .vertex v := by
  induction p generalizing t with
  | nil u => rfl
  | consFwd e hs htgt q ih =>
    rw [Walk.length_consFwd] at ht
    have hτ : 0 ≤ t - G.edgeLen e := by linarith [q.length_nonneg]
    rw [show t = G.edgeLen e + (t - G.edgeLen e) by ring, walkUnitCurve_consFwd_add e hs htgt q hτ]
    exact ih (by linarith)
  | consBwd e htgt hs q ih =>
    rw [Walk.length_consBwd] at ht
    have hτ : 0 ≤ t - G.edgeLen e := by linarith [q.length_nonneg]
    rw [show t = G.edgeLen e + (t - G.edgeLen e) by ring, walkUnitCurve_consBwd_add e htgt hs q hτ]
    exact ih (by linarith)

/-- At `t = p.length`, `walkUnitCurve p p.length` equals `.vertex v`. -/
@[simp] theorem walkUnitCurve_length {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v : V} (p : G.Walk u v) : walkUnitCurve p p.length = .vertex v :=
  walkUnitCurve_of_ge_length p le_rfl

private lemma dist_walkUnitCurve_le_of_le {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    [Fact G.IsPreconnected] {u v : V} (p : G.Walk u v) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    dist (walkUnitCurve p t₁) (walkUnitCurve p t₂) ≤ t₂ - t₁ := by
  induction p generalizing t₁ t₂ with
  | nil u =>
    rw [walkUnitCurve_nil, walkUnitCurve_nil, dist_self]
    linarith
  | @consFwd u y w e hs ht q ih =>
    by_cases h₂ : t₂ ≤ G.edgeLen e
    · have h₁ : t₁ ≤ G.edgeLen e := hle.trans h₂
      rw [walkUnitCurve_consFwd, walkUnitCurve_consFwd]
      simp only [h₁, h₂, ↓reduceIte]
      exact (G.dist_edgeMap_le e t₁ t₂).trans_eq (abs_of_nonneg (sub_nonneg.mpr hle))
    · by_cases h₁ : G.edgeLen e < t₁
      · rw [walkUnitCurve_consFwd, walkUnitCurve_consFwd,
          ite_eq_right_iff.mpr fun h ↦ absurd h h₁.not_ge,
          ite_eq_right_iff.mpr fun h ↦ absurd h h₂]
        exact (ih (by linarith)).trans_eq (by ring)
      · have h₁_le : t₁ ≤ G.edgeLen e := not_lt.mp h₁
        have h₂_gt : G.edgeLen e < t₂ := not_le.mp h₂
        calc dist (walkUnitCurve (Walk.consFwd e hs ht q) t₁)
                  (walkUnitCurve (Walk.consFwd e hs ht q) t₂)
            ≤ dist (walkUnitCurve (Walk.consFwd e hs ht q) t₁) (.vertex y) +
                dist (.vertex y) (walkUnitCurve (Walk.consFwd e hs ht q) t₂) :=
              dist_triangle _ _ _
          _ ≤ (G.edgeLen e - t₁) + (t₂ - G.edgeLen e) := by
            refine add_le_add ?_ ?_
            · rw [walkUnitCurve_consFwd, ite_eq_left_iff.mpr fun h ↦ absurd h₁_le h, ← ht,
                ← G.edgeMap_edgeLen e]
              exact (G.dist_edgeMap_le e t₁ (G.edgeLen e)).trans_eq
                (abs_of_nonneg (sub_nonneg.mpr h₁_le))
            · rw [← walkUnitCurve_zero q, walkUnitCurve_consFwd,
                ite_eq_right_iff.mpr fun h ↦ absurd h h₂]
              exact (ih (by linarith)).trans_eq (sub_zero _)
          _ = t₂ - t₁ := by ring
  | @consBwd u y w e ht hs q ih =>
    by_cases h₂ : t₂ ≤ G.edgeLen e
    · have h₁ : t₁ ≤ G.edgeLen e := hle.trans h₂
      rw [walkUnitCurve_consBwd, walkUnitCurve_consBwd]
      simp only [h₁, h₂, ↓reduceIte]
      calc dist (G.edgeMap e (G.edgeLen e - t₁)) (G.edgeMap e (G.edgeLen e - t₂))
          ≤ |(G.edgeLen e - t₂) - (G.edgeLen e - t₁)| := G.dist_edgeMap_le e _ _
        _ = t₂ - t₁ := by
          rw [show (G.edgeLen e - t₂) - (G.edgeLen e - t₁) = -(t₂ - t₁) by ring, abs_neg,
            abs_of_nonneg (sub_nonneg.mpr hle)]
    · by_cases h₁ : G.edgeLen e < t₁
      · rw [walkUnitCurve_consBwd, walkUnitCurve_consBwd,
          ite_eq_right_iff.mpr fun h ↦ absurd h h₁.not_ge,
          ite_eq_right_iff.mpr fun h ↦ absurd h h₂]
        exact (ih (by linarith)).trans_eq (by ring)
      · have h₁_le : t₁ ≤ G.edgeLen e := not_lt.mp h₁
        have h₂_gt : G.edgeLen e < t₂ := not_le.mp h₂
        calc dist (walkUnitCurve (Walk.consBwd e ht hs q) t₁)
                  (walkUnitCurve (Walk.consBwd e ht hs q) t₂)
            ≤ dist (walkUnitCurve (Walk.consBwd e ht hs q) t₁) (.vertex y) +
                dist (.vertex y) (walkUnitCurve (Walk.consBwd e ht hs q) t₂) :=
              dist_triangle _ _ _
          _ ≤ (G.edgeLen e - t₁) + (t₂ - G.edgeLen e) := by
            refine add_le_add ?_ ?_
            · rw [walkUnitCurve_consBwd, ite_eq_left_iff.mpr fun h ↦ absurd h₁_le h, ← hs,
                ← G.edgeMap_zero e]
              calc dist (G.edgeMap e (G.edgeLen e - t₁)) (G.edgeMap e 0)
                  ≤ |0 - (G.edgeLen e - t₁)| := G.dist_edgeMap_le e _ _
                _ = G.edgeLen e - t₁ := by
                  rw [zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr h₁_le)]
            · rw [← walkUnitCurve_zero q, walkUnitCurve_consBwd,
                ite_eq_right_iff.mpr fun h ↦ absurd h h₂]
              exact (ih (by linarith)).trans_eq (sub_zero _)
          _ = t₂ - t₁ := by ring

/-- `walkUnitCurve p` is globally $1$-Lipschitz on `ℝ`. -/
theorem lipschitzWith_one_walkUnitCurve {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    [Fact G.IsPreconnected] {u v : V} (p : G.Walk u v) : LipschitzWith 1 (walkUnitCurve p) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total t₁ t₂ with hle | hle
  · simpa [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle)] using
      dist_walkUnitCurve_le_of_le p hle
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact dist_walkUnitCurve_le_of_le p hle

/-- If `p` visits vertex `w`, then `walkUnitCurve p` hits `.vertex w` on `[0, p.length]`. -/
theorem exists_mem_Icc_walkUnitCurve_eq_vertex {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} {u v w : V} {p : G.Walk u v} (hw : Walk.visitsVertex w p) :
    ∃ t ∈ Set.Icc 0 p.length, walkUnitCurve p t = .vertex w := by
  induction p with
  | nil u =>
    subst hw
    exact ⟨0, ⟨le_rfl, le_rfl⟩, rfl⟩
  | consFwd e hs ht q ih =>
    rcases hw with rfl | hwq
    · exact ⟨0, ⟨le_rfl, (Walk.consFwd e hs ht q).length_nonneg⟩, walkUnitCurve_zero _⟩
    · obtain ⟨τ, hτ, heq⟩ := ih hwq
      refine ⟨G.edgeLen e + τ, ⟨by linarith [G.edgeLen_nonneg e, hτ.1], ?_⟩, ?_⟩
      · rw [Walk.length_consFwd]; linarith [hτ.2]
      · rw [walkUnitCurve_consFwd_add e hs ht q hτ.1, heq]
  | consBwd e ht hs q ih =>
    rcases hw with rfl | hwq
    · exact ⟨0, ⟨le_rfl, (Walk.consBwd e ht hs q).length_nonneg⟩, walkUnitCurve_zero _⟩
    · obtain ⟨τ, hτ, heq⟩ := ih hwq
      refine ⟨G.edgeLen e + τ, ⟨by linarith [G.edgeLen_nonneg e, hτ.1], ?_⟩, ?_⟩
      · rw [Walk.length_consBwd]; linarith [hτ.2]
      · rw [walkUnitCurve_consBwd_add e ht hs q hτ.1, heq]

/-- If `p` traverses bounded edge `e`, then `walkUnitCurve p` linearly sweeps `e` (forward or
backward) on a subinterval `[a, a + G.edgeLen e] ⊆ [0, p.length]`. -/
theorem exists_subinterval_walkUnitCurve_sweep {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} {u v : V} {e : BEdge} {p : G.Walk u v}
    (he : Walk.usesEdge e p) :
    ∃ a : ℝ, 0 ≤ a ∧ a + G.edgeLen e ≤ p.length ∧
      ((∀ τ ∈ Set.Icc 0 (G.edgeLen e), walkUnitCurve p (a + τ) = G.edgeMap e τ) ∨
       (∀ τ ∈ Set.Icc 0 (G.edgeLen e),
         walkUnitCurve p (a + τ) = G.edgeMap e (G.edgeLen e - τ))) := by
  induction p with
  | nil _ => exact absurd he id
  | consFwd e' hs ht q ih =>
    rcases he with rfl | heq
    · refine ⟨0, le_rfl, ?_, Or.inl fun τ hτ ↦ ?_⟩
      · rw [zero_add, Walk.length_consFwd]; linarith [q.length_nonneg]
      · rw [zero_add, walkUnitCurve_consFwd, ite_eq_left_iff.mpr fun h ↦ absurd hτ.2 h]
    · obtain ⟨a, ha0, halen, hsweep⟩ := ih heq
      refine ⟨G.edgeLen e' + a, by linarith [G.edgeLen_nonneg e'], ?_, ?_⟩
      · rw [Walk.length_consFwd]; linarith
      · rcases hsweep with hfwd | hbwd
        · refine Or.inl fun τ hτ ↦ ?_
          rw [add_assoc, walkUnitCurve_consFwd_add e' hs ht q (by linarith [hτ.1]), hfwd τ hτ]
        · refine Or.inr fun τ hτ ↦ ?_
          rw [add_assoc, walkUnitCurve_consFwd_add e' hs ht q (by linarith [hτ.1]), hbwd τ hτ]
  | consBwd e' ht hs q ih =>
    rcases he with rfl | heq
    · refine ⟨0, le_rfl, ?_, Or.inr fun τ hτ ↦ ?_⟩
      · rw [zero_add, Walk.length_consBwd]; linarith [q.length_nonneg]
      · rw [zero_add, walkUnitCurve_consBwd, ite_eq_left_iff.mpr fun h ↦ absurd hτ.2 h]
    · obtain ⟨a, ha0, halen, hsweep⟩ := ih heq
      refine ⟨G.edgeLen e' + a, by linarith [G.edgeLen_nonneg e'], ?_, ?_⟩
      · rw [Walk.length_consBwd]; linarith
      · rcases hsweep with hfwd | hbwd
        · refine Or.inl fun τ hτ ↦ ?_
          rw [add_assoc, walkUnitCurve_consBwd_add e' ht hs q (by linarith [hτ.1]), hfwd τ hτ]
        · refine Or.inr fun τ hτ ↦ ?_
          rw [add_assoc, walkUnitCurve_consBwd_add e' ht hs q (by linarith [hτ.1]), hbwd τ hτ]

/-- On a rayless graph, if `p` visits all vertices and traverses all bounded edges, then
`walkUnitCurve p` visits every point `y : G.Point` during `[0, p.length]`. -/
theorem exists_mem_Icc_walkUnitCurve_eq_point {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} [IsEmpty Ray] {u v : V} {p : G.Walk u v}
    (hvis : ∀ w : V, Walk.visitsVertex w p) (huse : ∀ e : BEdge, Walk.usesEdge e p)
    (y : G.Point) : ∃ t ∈ Set.Icc 0 p.length, walkUnitCurve p t = y := by
  cases y with
  | vertex w => exact exists_mem_Icc_walkUnitCurve_eq_vertex (hvis w)
  | edge e r =>
    obtain ⟨a, ha0, halen, hsweep⟩ := exists_subinterval_walkUnitCurve_sweep (huse e)
    rcases hsweep with hfwd | hbwd
    · refine ⟨a + r.1, ⟨by linarith [r.2.1], by linarith [r.2.2]⟩, ?_⟩
      rw [hfwd r.1 ⟨r.2.1.le, r.2.2.le⟩, G.edgeMap_coe_Ioo e r]
    · refine ⟨a + (G.edgeLen e - r.1), ⟨by linarith [r.2.2], by linarith [r.2.1]⟩, ?_⟩
      rw [hbwd (G.edgeLen e - r.1) ⟨by linarith [r.2.2], by linarith [r.2.1]⟩,
        sub_sub_cancel, G.edgeMap_coe_Ioo e r]
  | ray r _ => exact isEmptyElim r

/-- Speed-`s` continuous parameterization of a combinatorial walk `p : G.Walk u v`, traversing `p`
over `[0, p.length / s]` when `s > 0`. -/
noncomputable def walkCurve {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v : V} (p : G.Walk u v) (s t : ℝ) : G.Point :=
  walkUnitCurve p (s * t)

/-- Definitional unfolding of `walkCurve p s`. -/
lemma walkCurve_def {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v : V} (p : G.Walk u v) (s t : ℝ) : walkCurve p s t = walkUnitCurve p (s * t) := by rfl

/-- Pointwise evaluation of `walkCurve p s t` as `walkUnitCurve p (s * t)`. -/
@[simp] lemma walkCurve_apply {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v : V} (p : G.Walk u v) (s t : ℝ) : walkCurve p s t = walkUnitCurve p (s * t) := by rfl

/-- At `t = 0`, `walkCurve p s 0` equals `.vertex u`. -/
theorem walkCurve_zero {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v : V} (p : G.Walk u v) (s : ℝ) : walkCurve p s 0 = .vertex u := by
  rw [walkCurve_def, mul_zero, walkUnitCurve_zero]

/-- For `s > 0`, `walkCurve p s (p.length / s)` equals `.vertex v`. -/
theorem walkCurve_div_speed {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    {u v : V} (p : G.Walk u v) {s : ℝ} (hs : 0 < s) :
    walkCurve p s (p.length / s) = .vertex v := by
  rw [walkCurve_def, mul_div_cancel₀ _ hs.ne', walkUnitCurve_length]

/-- For `s ≥ 0`, `walkCurve p s` is globally `s.toNNReal`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_walkCurve {V BEdge Ray : Type*} {G : MetricGraph V BEdge Ray}
    [Fact G.IsPreconnected] {u v : V} (p : G.Walk u v) {s : ℝ} (hs : 0 ≤ s) :
    LipschitzWith s.toNNReal (walkCurve p s) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [Real.coe_toNNReal s hs, Real.dist_eq, walkCurve_def, walkCurve_def]
  have h := (lipschitzWith_one_walkUnitCurve p).dist_le_mul (s * t₁) (s * t₂)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hs] at h
  exact h

/-- If `p` traverses bounded edge `e` and `s > 0`, then `walkCurve p s` linearly sweeps `e` at
speed `s` on a subinterval `[a, b] ⊆ [0, p.length / s]` of duration `G.edgeLen e / s`. -/
theorem exists_subinterval_walkCurve_sweep {V BEdge Ray : Type*}
    {G : MetricGraph V BEdge Ray} {u v : V} {e : BEdge} {p : G.Walk u v}
    (he : Walk.usesEdge e p) {s : ℝ} (hs : 0 < s) :
    ∃ a b : ℝ, 0 ≤ a ∧ b ≤ p.length / s ∧ b - a = G.edgeLen e / s ∧
      ((∀ t ∈ Set.Icc a b, walkCurve p s t = G.edgeMap e (s * (t - a))) ∨
       (∀ t ∈ Set.Icc a b, walkCurve p s t = G.edgeMap e (G.edgeLen e - s * (t - a)))) := by
  obtain ⟨a₀, ha₀0, ha₀len, hsweep⟩ := exists_subinterval_walkUnitCurve_sweep he
  refine ⟨a₀ / s, (a₀ + G.edgeLen e) / s, div_nonneg ha₀0 hs.le,
    div_le_div_of_nonneg_right ha₀len hs.le, by ring, ?_⟩
  have hmem : ∀ {t : ℝ}, t ∈ Set.Icc (a₀ / s) ((a₀ + G.edgeLen e) / s) →
      s * (t - a₀ / s) ∈ Set.Icc 0 (G.edgeLen e) ∧ s * t = a₀ + s * (t - a₀ / s) := by
    intro t ht
    refine ⟨⟨mul_nonneg hs.le (sub_nonneg.mpr ht.1), ?_⟩, ?_⟩
    · have hmul : s * t ≤ a₀ + G.edgeLen e := by
        have := mul_le_mul_of_nonneg_left ht.2 hs.le
        rwa [mul_div_cancel₀ _ hs.ne'] at this
      have : s * (a₀ / s) = a₀ := mul_div_cancel₀ _ hs.ne'
      linarith [mul_sub s t (a₀ / s)]
    · rw [mul_sub, mul_div_cancel₀ _ hs.ne']; ring
  rcases hsweep with hfwd | hbwd
  · refine Or.inl fun t ht ↦ ?_
    obtain ⟨hτ, hst⟩ := hmem ht
    rw [walkCurve_def, hst, hfwd _ hτ]
  · refine Or.inr fun t ht ↦ ?_
    obtain ⟨hτ, hst⟩ := hmem ht
    rw [walkCurve_def, hst, hbwd _ hτ]

/-- **Arbitrary-start covering curve**: from any starting point `x : G.Point` on a connected,
combinatorially compact metric multigraph `G`, there exist `L : ℝ` and a globally $1$-Lipschitz
curve `γ : ℝ → G.Point` such that `0 ≤ L`, `L ≤ 2 * totalEdgeLength G`, `γ` is $1$-Lipschitz on
`Set.Icc 0 L`, `γ 0 = x`, `γ L = x`, and every point `y : G.Point` is visited by `γ` on
`Set.Icc 0 L`. -/
theorem exists_covering_curve_from {V BEdge Ray : Type*}
    (G : MetricGraph V BEdge Ray) [Fact G.IsConnected] [Fact G.IsCompactGraph] (x : G.Point) :
    ∃ (L : ℝ) (γ : ℝ → G.Point),
      0 ≤ L ∧
      L ≤ 2 * totalEdgeLength G ∧
      LipschitzOnWith 1 γ (Set.Icc 0 L) ∧
      γ 0 = x ∧
      γ L = x ∧
      ∀ y : G.Point, ∃ t ∈ Set.Icc 0 L, γ t = y := by
  have hconn : G.IsConnected := Fact.out
  have : IsEmpty Ray := (G.isCompactGraph_iff.mp Fact.out).2
  let v₀ : V := hconn.nonempty.some
  obtain ⟨p, hvis, huse, _, hlen_le⟩ := exists_covering_closed_walk G v₀
  let L : ℝ := p.length
  let γ₀ : ℝ → G.Point := walkUnitCurve p
  obtain ⟨u₀, hu₀, hγ₀_u₀⟩ := exists_mem_Icc_walkUnitCurve_eq_point hvis huse x
  let c : ℝ := L - u₀
  have hc0 : 0 ≤ c := sub_nonneg.mpr hu₀.2
  let γ : ℝ → G.Point := fun t ↦ if t ≤ c then γ₀ (t + u₀) else γ₀ (t - c)
  have hγ₀_0 : γ₀ 0 = .vertex v₀ := walkUnitCurve_zero p
  have hγ₀_L : γ₀ L = .vertex v₀ := walkUnitCurve_length p
  have hdist_ord : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ → dist (γ t₁) (γ t₂) ≤ t₂ - t₁ := by
    intro t₁ t₂ hle
    have hlip₀ := lipschitzWith_one_walkUnitCurve p
    have hd₀ : ∀ a b : ℝ, dist (γ₀ a) (γ₀ b) ≤ |a - b| := fun a b ↦ by
      simpa [Real.dist_eq] using hlip₀.dist_le_mul a b
    by_cases h₂ : t₂ ≤ c
    · have h₁ : t₁ ≤ c := hle.trans h₂
      dsimp only [γ]; simp only [h₁, h₂, ↓reduceIte]
      exact (hd₀ _ _).trans_eq (by
        rw [show (t₁ + u₀) - (t₂ + u₀) = -(t₂ - t₁) by ring, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr hle)])
    · by_cases h₁ : c < t₁
      · dsimp only [γ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h₁.not_ge,
          ite_eq_right_iff.mpr fun h ↦ absurd h h₂]
        exact (hd₀ _ _).trans_eq (by
          rw [show (t₁ - c) - (t₂ - c) = -(t₂ - t₁) by ring, abs_neg,
            abs_of_nonneg (sub_nonneg.mpr hle)])
      · have h₁_le : t₁ ≤ c := not_lt.mp h₁
        have h₂_gt : c < t₂ := not_le.mp h₂
        dsimp only [γ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h₁_le h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h₂]
        calc dist (γ₀ (t₁ + u₀)) (γ₀ (t₂ - c))
            ≤ dist (γ₀ (t₁ + u₀)) (.vertex v₀) + dist (.vertex v₀) (γ₀ (t₂ - c)) :=
              dist_triangle _ _ _
          _ ≤ (c - t₁) + (t₂ - c) := by
            refine add_le_add ?_ ?_
            · rw [← hγ₀_L]
              exact (hd₀ _ _).trans_eq (by
                have hsub : (t₁ + u₀) - L = -(c - t₁) := by dsimp only [c]; ring
                rw [hsub, abs_neg, abs_of_nonneg (sub_nonneg.mpr h₁_le)])
            · rw [← hγ₀_0]
              exact (hd₀ _ _).trans_eq (by
                rw [zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr h₂_gt.le)])
          _ = t₂ - t₁ := by ring
  have hlip : LipschitzWith 1 γ := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total t₁ t₂ with hle | hle
    · simpa [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle)] using hdist_ord hle
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hdist_ord hle
  refine ⟨L, γ, p.length_nonneg, hlen_le, hlip.lipschitzOnWith, ?_, ?_, ?_⟩
  · dsimp only [γ]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hc0 h, zero_add]
    exact hγ₀_u₀
  · dsimp only [γ]
    rcases eq_or_lt_of_le hu₀.1 with hu0 | hu_pos
    · have hcL : c = L := by dsimp only [c]; linarith
      rw [hcL, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, ← hu0, add_zero, hγ₀_L, ← hγ₀_0, hu0]
      exact hγ₀_u₀
    · have hnot : ¬ (L ≤ c) := by dsimp only [c]; linarith
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, show L - c = u₀ by dsimp only [c]; ring]
      exact hγ₀_u₀
  · intro y
    obtain ⟨u, hu, hγ₀_u⟩ := exists_mem_Icc_walkUnitCurve_eq_point hvis huse y
    by_cases hle : u₀ ≤ u
    · refine ⟨u - u₀, ⟨sub_nonneg.mpr hle, by linarith [hu.2, hu₀.1]⟩, ?_⟩
      dsimp only [γ]
      have hsub_le : u - u₀ ≤ c := by dsimp only [c]; linarith [hu.2]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub_le h, sub_add_cancel]
      exact hγ₀_u
    · rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · refine ⟨c, ⟨hc0, by dsimp only [c]; linarith [hu₀.1]⟩, ?_⟩
        dsimp only [γ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, show c + u₀ = L by dsimp only [c]; ring,
          hγ₀_L, ← hγ₀_0]
        exact hγ₀_u
      · refine ⟨u + c, ⟨by linarith, by dsimp only [c]; linarith⟩, ?_⟩
        dsimp only [γ]
        have hnot : ¬ (u + c ≤ c) := by linarith
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, add_sub_cancel_right]
        exact hγ₀_u

end WalkParameterization

end Papers.arxiv_2512_18468
