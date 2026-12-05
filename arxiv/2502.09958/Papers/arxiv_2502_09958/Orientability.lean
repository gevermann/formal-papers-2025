module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Prishlyak, "Algorithms and
   topological invariants for dynamic systems. III. Algorithms for Recognition and
   Classification of 2-Dimensional Surfaces", arXiv:2502.09958 (v1),
   https://arxiv.org/abs/2502.09958v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Surface.PolygonalModel
public import Papers.arxiv_2502_09958.LocalPlanarity

import Mathlib.Tactic.FinCases

/-!
# Orientability Algorithms for 2-Dimensional Complexes

Formalization of Section 3 of Alexandr Prishlyak, *"Algorithms and topological invariants for
dynamic systems. III. Algorithms for Recognition and Classification of 2-Dimensional Surfaces"*
(`arXiv:2502.09958v1`, `atids3.tex:169-208`).

## Main declarations

* `Papers.arxiv_2502_09958.IsConsistentOrientation`: edge-compatibility predicate for a face
  orientation assignment `σ : C.Face → Bool` on a `TauCeti.PolygonalComplex`.
* `Papers.arxiv_2502_09958.faceDualGraph`: the dual adjacency `SimpleGraph` on `C.Face` joining
  distinct faces that share a geometric edge.
* `Papers.arxiv_2502_09958.surfaceModel_faceDualGraph_connected`: connectedness of
  `faceDualGraph S.toPolygonalComplex` for every `TauCeti.SurfaceModel S`.
* `Papers.arxiv_2502_09958.propagateOrientation`,
  `Papers.arxiv_2502_09958.isOrientable_iff_propagateOrientation_consistent`: the Section 3 greedy
  orientation-propagation algorithm and its soundness/completeness theorem.
* `Papers.arxiv_2502_09958.OrientedTriangle`, `Papers.arxiv_2502_09958.AreTrianglesConsistent`,
  `Papers.arxiv_2502_09958.IsSimplicial2DOrientable`: simplicial 2-complex orientation
  consistency.
* `Papers.arxiv_2502_09958.exampleKSec3Faces`: worked Example 1 (tetrahedron boundary
  `⟨{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}⟩`, proved orientable via
  `{0,1,2}, {1,0,3}, {0,2,3}, {2,1,3}`).
* `Papers.arxiv_2502_09958.rccSec3Example2`: worked Example 2 (3-quadrilateral Möbius band
  `⟨[0,1,2,3], [2,3,4,5], [0,1,4,5]⟩`, proved non-orientable).

## Source correspondence

* `atids3.tex`, Section 3
  (`\section{Algorithm for Checking the Orientability of Surfaces}`):
  - Consistent face orientations (`atids3.tex:171`): `IsConsistentOrientation`,
    `isOrientable_iff_exists_isConsistentOrientation`.
  - Greedy propagation algorithm (`atids3.tex:174`): `faceDualGraph`, `propagateOrientation`,
    `eq_of_isConsistentOrientation_of_reachable`,
    `isOrientable_iff_propagateOrientation_consistent`.
  - Worked Example 1 (`atids3.tex:177-189`): `OrientedTriangle`, `AreTrianglesConsistent`,
    `IsSimplicial2DOrientable`, `exampleKSec3Faces`, `exampleKSec3_isSimplicial2DOrientable`.
  - Worked Example 2 (`atids3.tex:194-202`): `rccSec3Example2`,
    `not_isOrientable_rccSec3Example2`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2502_09958

open Finset Set SimpleGraph TauCeti TauCeti.PolygonalComplex

/-! ### 1. Consistent Face Orientations & Transition Signs (`atids3.tex:171`) -/

section PolygonalOrientability

/-- **Section 3 Orientation Consistency (`atids3.tex:171`)**: A face orientation assignment
`σ : C.Face → Bool` on a polygonal complex `C` is *consistent* if any two distinct side occurrences
along the same geometric edge induce opposite orientations on that edge. -/
def IsConsistentOrientation (C : PolygonalComplex.{u, v, w}) (σ : C.Face → Bool) : Prop :=
  ∀ c₁ c₂ : C.Corner, c₁ ≠ c₂ →
    C.graph.toGeomEdge (C.outgoing c₁) = C.graph.toGeomEdge (C.outgoing c₂) →
      C.orientedSide σ c₂ = C.graph.rev (C.orientedSide σ c₁)

/-- `C.IsOrientable` holds if and only if there exists a consistent face orientation assignment. -/
theorem isOrientable_iff_exists_isConsistentOrientation (C : PolygonalComplex.{u, v, w}) :
    C.IsOrientable ↔ ∃ σ : C.Face → Bool, IsConsistentOrientation C σ :=
  C.isOrientable_iff

/-- Local transition rule along a shared geometric edge: if `c₁` and `c₂` lie on the same geometric
edge and `σ` is consistent at `(c₁, c₂)`, then `σ c₂.1` is uniquely determined by `σ c₁.1` and
whether `C.outgoing c₁ = C.outgoing c₂`. -/
theorem orientedSide_rev_iff_xor {C : PolygonalComplex.{u, v, w}} [DecidableEq C.graph.E]
    {σ : C.Face → Bool} {c₁ c₂ : C.Corner}
    (hgeom : C.graph.toGeomEdge (C.outgoing c₁) = C.graph.toGeomEdge (C.outgoing c₂)) :
    C.orientedSide σ c₂ = C.graph.rev (C.orientedSide σ c₁) ↔
      σ c₂.1 = Bool.xor (σ c₁.1) (decide (C.outgoing c₁ = C.outgoing c₂)) := by
  rcases C.graph.toGeomEdge_eq_toGeomEdge_iff.mp hgeom with heq | hrev
  · have hdec : decide (C.outgoing c₁ = C.outgoing c₂) = true := decide_eq_true heq.symm
    rw [hdec]
    cases h₁ : σ c₁.1 <;> cases h₂ : σ c₂.1 <;>
      simp only [h₁, h₂, orientedSide_of_eq_true, orientedSide_of_eq_false, heq,
        C.graph.rev_rev, Bool.xor_true]
    · exact ⟨fun h ↦ absurd h (C.graph.rev_ne _), fun h ↦ by cases h⟩
    · simp
    · simp
    · exact ⟨fun h ↦ absurd h.symm (C.graph.rev_ne _), fun h ↦ by cases h⟩
  · have hne : C.outgoing c₁ ≠ C.outgoing c₂ := fun h ↦
      C.graph.rev_ne (C.outgoing c₁) (hrev.symm.trans h.symm)
    have hdec : decide (C.outgoing c₁ = C.outgoing c₂) = false := decide_eq_false hne
    rw [hdec]
    cases h₁ : σ c₁.1 <;> cases h₂ : σ c₂.1 <;>
      simp only [h₁, h₂, orientedSide_of_eq_true, orientedSide_of_eq_false, hrev,
        C.graph.rev_rev, Bool.xor_false]
    · simp [C.graph.rev_ne]
    · simp [Ne.symm (C.graph.rev_ne _)]

/-- The dual adjacency `SimpleGraph` on `C.Face`: two distinct faces are adjacent when they share
a geometric edge. -/
def faceDualGraph (C : PolygonalComplex.{u, v, w}) : SimpleGraph C.Face where
  Adj f₁ f₂ := f₁ ≠ f₂ ∧ ∃ c₁ c₂ : C.Corner, c₁.1 = f₁ ∧ c₂.1 = f₂ ∧
    C.graph.toGeomEdge (C.outgoing c₁) = C.graph.toGeomEdge (C.outgoing c₂)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨c₁, c₂, h1, h2, hg⟩ := h.2; ⟨c₂, c₁, h2, h1, hg.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- On any `TauCeti.SurfaceModel S`, the dual face graph `faceDualGraph S.toPolygonalComplex` is
connected. -/
theorem surfaceModel_faceDualGraph_connected (S : SurfaceModel.{u, v, w}) :
    (faceDualGraph S.toPolygonalComplex).Connected := by
  have hF_ne : Nonempty S.Face := by
    obtain ⟨⟨v⟩, _⟩ := S.graph.connected_iff.mp S.connected
    obtain ⟨_, hconn, _⟩ := (S.hasSurfaceLink_iff v).mp (S.hasSurfaceLink v)
    obtain ⟨⟨⟨e, _⟩⟩, _⟩ := (S.vertexLink v).connected_iff.mp hconn
    obtain ⟨c, _⟩ := S.exists_outgoing_eq e
    exact ⟨c.1⟩
  have hreach_geom : ∀ c₁ c₂ : S.Corner,
      S.graph.toGeomEdge (S.outgoing c₁) = S.graph.toGeomEdge (S.outgoing c₂) →
        (faceDualGraph S.toPolygonalComplex).Reachable c₁.1 c₂.1 := by
    intro c₁ c₂ hgeom
    by_cases hf : c₁.1 = c₂.1
    · exact hf ▸ Reachable.refl _
    · exact Adj.reachable ⟨hf, c₁, c₂, rfl, rfl, hgeom⟩
  have hreach_vtx : ∀ (v : S.graph.V) (c₁ c₂ : S.Corner),
      S.cornerVertex c₁ = v → S.cornerVertex c₂ = v →
        (faceDualGraph S.toPolygonalComplex).Reachable c₁.1 c₂.1 := by
    intro v c₁ c₂ hv₁ hv₂
    obtain ⟨_, hconn, _⟩ := (S.hasSurfaceLink_iff v).mp (S.hasSurfaceLink v)
    obtain ⟨_, hpre⟩ := (S.vertexLink v).connected_iff.mp hconn
    obtain ⟨p⟩ := (S.vertexLink v).preconnected_iff.mp hpre
      ⟨S.outgoing c₁, (S.src_outgoing c₁).trans hv₁⟩
      ⟨S.outgoing c₂, (S.src_outgoing c₂).trans hv₂⟩
    have hwalk : ∀ (a b : (S.vertexLink v).V) (q : (S.vertexLink v).Path a b)
        (ca cb : S.Corner),
        S.graph.toGeomEdge (S.outgoing ca) = S.graph.toGeomEdge a.1 →
        S.graph.toGeomEdge (S.outgoing cb) = S.graph.toGeomEdge b.1 →
          (faceDualGraph S.toPolygonalComplex).Reachable ca.1 cb.1 := by
      intro a b q
      induction q with
      | nil =>
        intro ca cb ha hb
        exact hreach_geom ca cb (ha.trans hb.symm)
      | @cons x y q d ih =>
        intro ca cb ha hb
        obtain ⟨⟨⟨k, hk⟩, b₀⟩, hsrc, htgt⟩ := d
        have hsrc' : ((S.vertexLink v).src (⟨k, hk⟩, b₀)).1 = x.1 := congrArg Subtype.val hsrc
        have htgt' : ((S.vertexLink v).src (⟨k, hk⟩, !b₀)).1 = y.1 := congrArg Subtype.val htgt
        have hk_same : (faceDualGraph S.toPolygonalComplex).Reachable k.1 (S.prevCorner k).1 :=
          (S.prevCorner_fst k).symm ▸ Reachable.refl _
        cases b₀
        · simp only [vertexLink_src_false, Bool.not_false, vertexLink_src_true] at hsrc' htgt'
          have h1 := ih ca (S.prevCorner k) ha (by
            rw [← S.incoming_eq_outgoing_prevCorner, ← S.graph.toGeomEdge_rev, hsrc'])
          have h2 := hreach_geom k cb ((congrArg S.graph.toGeomEdge htgt').trans hb.symm)
          exact h1.trans (hk_same.symm.trans h2)
        · simp only [vertexLink_src_true, Bool.not_true, vertexLink_src_false] at hsrc' htgt'
          have h1 := ih ca k ha (congrArg S.graph.toGeomEdge hsrc')
          have h2 := hreach_geom (S.prevCorner k) cb (by
            rw [← S.incoming_eq_outgoing_prevCorner, ← S.graph.toGeomEdge_rev, htgt', hb])
          exact h1.trans (hk_same.trans h2)
    exact hwalk _ _ p c₁ c₂ rfl rfl
  refine ⟨fun f₁ f₂ ↦ ?_⟩
  let c₁ : S.Corner := ⟨f₁, ⟨0, S.sides_pos f₁⟩⟩
  let c₂ : S.Corner := ⟨f₂, ⟨0, S.sides_pos f₂⟩⟩
  obtain ⟨_, hpreV⟩ := S.graph.connected_iff.mp S.connected
  obtain ⟨pV⟩ := S.graph.preconnected_iff.mp hpreV (S.cornerVertex c₁) (S.cornerVertex c₂)
  have hVwalk : ∀ (u w : S.graph.V) (q : S.graph.Path u w) (cu cw : S.Corner),
      S.cornerVertex cu = u → S.cornerVertex cw = w →
        (faceDualGraph S.toPolygonalComplex).Reachable cu.1 cw.1 := by
    intro u w q
    induction q with
    | nil =>
      intro cu cw hu hw
      exact hreach_vtx u cu cw hu hw
    | @cons x y q d ih =>
      intro cu cw hu hw
      obtain ⟨e, he_src, he_tgt⟩ := d
      obtain ⟨ce, hce⟩ := S.exists_outgoing_eq e
      rcases hce with hce_eq | hce_rev
      · have hce_src : S.cornerVertex ce = x := by rw [← S.src_outgoing, hce_eq, he_src]
        have hce_nxt : S.cornerVertex (S.nextCorner ce) = y := by
          rw [← S.tgt_outgoing, hce_eq, he_tgt]
        have hce_face : (faceDualGraph S.toPolygonalComplex).Reachable ce.1 (S.nextCorner ce).1 :=
          (S.nextCorner_fst ce).symm ▸ Reachable.refl _
        exact (ih cu ce hu hce_src).trans (hce_face.trans (hreach_vtx y _ cw hce_nxt hw))
      · have hce_src : S.cornerVertex ce = y := by
          rw [← S.src_outgoing, hce_rev, S.graph.src_rev, he_tgt]
        have hce_nxt : S.cornerVertex (S.nextCorner ce) = x := by
          rw [← S.tgt_outgoing, hce_rev, S.graph.tgt_rev, he_src]
        have hce_face : (faceDualGraph S.toPolygonalComplex).Reachable (S.nextCorner ce).1 ce.1 :=
          (S.nextCorner_fst ce) ▸ Reachable.refl _
        exact (ih cu (S.nextCorner ce) hu hce_nxt).trans
          (hce_face.trans (hreach_vtx y ce cw hce_src hw))
  exact hVwalk _ _ pV c₁ c₂ rfl rfl

end PolygonalOrientability

/-! ### 2. Greedy Orientation Propagation Algorithm (`atids3.tex:174`) -/

section PropagationAlgorithm

/-- Transporting a Boolean orientation along a single dual-graph adjacency step. -/
noncomputable def stepOrientation (C : PolygonalComplex.{u, v, w})
    {f₁ f₂ : C.Face} (hadj : (faceDualGraph C).Adj f₁ f₂) (b : Bool) : Bool := by
  classical
  let c₁ := hadj.2.choose
  let c₂ := hadj.2.choose_spec.choose
  exact Bool.xor b (decide (C.outgoing c₁ = C.outgoing c₂))

/-- Transporting an initial orientation `b₀` at `f₀` along a dual walk
`p : (faceDualGraph C).Walk f₀ f`. -/
noncomputable def walkOrientation (C : PolygonalComplex.{u, v, w}) :
    ∀ {f₀ f : C.Face}, (faceDualGraph C).Walk f₀ f → Bool → Bool
  | _, _, .nil, b => b
  | _, _, .cons hadj p, b => walkOrientation C p (stepOrientation C hadj b)

/-- **Section 3 Orientation Propagation (`atids3.tex:174`)**: Given a base face `f₀` with fixed
orientation `b₀ : Bool`, propagate orientations along a spanning walk in `faceDualGraph C` to every
reachable face (defaulting to `b₀` off the component of `f₀`). -/
noncomputable def propagateOrientation (C : PolygonalComplex.{u, v, w})
    (f₀ : C.Face) (b₀ : Bool) (f : C.Face) : Bool := by
  classical
  exact if h : (faceDualGraph C).Reachable f₀ f then
    walkOrientation C h.some b₀
  else
    b₀

/-- Any consistent orientation agrees with `stepOrientation` across every dual edge. -/
theorem isConsistentOrientation_step {C : PolygonalComplex.{u, v, w}} {σ : C.Face → Bool}
    (hσ : IsConsistentOrientation C σ) {f₁ f₂ : C.Face}
    (hadj : (faceDualGraph C).Adj f₁ f₂) :
    σ f₂ = stepOrientation C hadj (σ f₁) := by
  classical
  dsimp only [stepOrientation]
  let c₁ := hadj.2.choose
  let c₂ := hadj.2.choose_spec.choose
  have hc₁ : c₁.1 = f₁ := hadj.2.choose_spec.choose_spec.1
  have hc₂ : c₂.1 = f₂ := hadj.2.choose_spec.choose_spec.2.1
  have hgeom : C.graph.toGeomEdge (C.outgoing c₁) = C.graph.toGeomEdge (C.outgoing c₂) :=
    hadj.2.choose_spec.choose_spec.2.2
  have hne : c₁ ≠ c₂ := fun h ↦ hadj.1 (hc₁.symm.trans ((congrArg Sigma.fst h).trans hc₂))
  have hside := hσ c₁ c₂ hne hgeom
  have hxor := (orientedSide_rev_iff_xor hgeom).mp hside
  rw [hc₁, hc₂] at hxor
  exact hxor

/-- **Uniqueness along reachable faces (`atids3.tex:174`)**: if `σ` is consistent, then its value on
every face reachable from `f₀` is uniquely forced by `σ f₀` via `walkOrientation`. -/
theorem isConsistentOrientation_walk {C : PolygonalComplex.{u, v, w}} {σ : C.Face → Bool}
    (hσ : IsConsistentOrientation C σ) {f₀ f : C.Face} (p : (faceDualGraph C).Walk f₀ f) :
    σ f = walkOrientation C p (σ f₀) := by
  induction p with
  | nil => rfl
  | @cons a b c hadj q ih =>
    rw [walkOrientation, ← isConsistentOrientation_step hσ hadj]
    exact ih

/-- Any two consistent orientations that agree at `f₀` agree on every face reachable from `f₀`. -/
theorem eq_of_isConsistentOrientation_of_reachable {C : PolygonalComplex.{u, v, w}}
    {σ₁ σ₂ : C.Face → Bool} (h₁ : IsConsistentOrientation C σ₁)
    (h₂ : IsConsistentOrientation C σ₂) {f₀ f : C.Face}
    (hreach : (faceDualGraph C).Reachable f₀ f) (heq : σ₁ f₀ = σ₂ f₀) :
    σ₁ f = σ₂ f := by
  obtain ⟨p⟩ := hreach
  rw [isConsistentOrientation_walk h₁ p, isConsistentOrientation_walk h₂ p, heq]

/-- **Correctness of the Section 3 Orientability Algorithm (`atids3.tex:174`)**: when the dual face
graph is connected (in particular for every `TauCeti.SurfaceModel`), `C` is orientable if and only
if the greedily propagated assignment `propagateOrientation C f₀ true` is consistent across all
shared edges. -/
theorem isOrientable_iff_propagateOrientation_consistent {C : PolygonalComplex.{u, v, w}}
    (hconn : (faceDualGraph C).Connected) (f₀ : C.Face) :
    C.IsOrientable ↔ IsConsistentOrientation C (propagateOrientation C f₀ true) := by
  rw [isOrientable_iff_exists_isConsistentOrientation]
  constructor
  · rintro ⟨σ, hσ⟩
    let σ' : C.Face → Bool := fun f ↦ Bool.xor (σ f) (!σ f₀)
    have hσ' : IsConsistentOrientation C σ' := by
      cases hb : σ f₀
      · have hflip : ∀ c : C.Corner, C.orientedSide σ' c = C.graph.rev (C.orientedSide σ c) := by
          intro c
          cases hc : σ c.1 <;>
            simp [σ', hb, hc, orientedSide_of_eq_true, orientedSide_of_eq_false]
        intro c₁ c₂ hne hgeom
        rw [hflip c₂, hflip c₁, hσ c₁ c₂ hne hgeom]
      · have heqσ : σ' = σ := funext fun f ↦ by simp [σ', hb]
        rwa [heqσ]
    have hσ'f₀ : σ' f₀ = true := by cases σ f₀ <;> simp [σ']
    have heq : propagateOrientation C f₀ true = σ' := by
      ext f
      have hreach := hconn.preconnected f₀ f
      rw [propagateOrientation, dite_eq_left_of_eq_true (eq_true hreach)]
      rw [← hσ'f₀, ← isConsistentOrientation_walk hσ' hreach.some]
    rwa [heq]
  · intro hprop
    exact ⟨propagateOrientation C f₀ true, hprop⟩

end PropagationAlgorithm

/-! ### 3. Simplicial 2-Complex Orientations & Worked Example 1 (`atids3.tex:171, 177-189`) -/

section SimplicialOrientability

/-- An oriented 2-simplex `(v₀, v₁, v₂)` with three distinct vertices (`atids3.tex:171`). -/
structure OrientedTriangle (ι : Type*) where
  /-- First vertex in the cyclic orientation. -/
  v₀ : ι
  /-- Second vertex in the cyclic orientation. -/
  v₁ : ι
  /-- Third vertex in the cyclic orientation. -/
  v₂ : ι
  /-- Distinctness of the three vertices. -/
  nodup : v₀ ≠ v₁ ∧ v₁ ≠ v₂ ∧ v₂ ≠ v₀

/-- The unordered 3-element vertex set `{v₀, v₁, v₂}` of an oriented triangle. -/
def OrientedTriangle.support {ι : Type*} [DecidableEq ι] (T : OrientedTriangle ι) : Finset ι :=
  {T.v₀, T.v₁, T.v₂}

/-- The three directed boundary edges `[(v₀, v₁), (v₁, v₂), (v₂, v₀)]` induced by `T`
(`atids3.tex:171`). -/
def OrientedTriangle.directedEdges {ι : Type*} (T : OrientedTriangle ι) : List (ι × ι) :=
  [(T.v₀, T.v₁), (T.v₁, T.v₂), (T.v₂, T.v₀)]

/-- **Section 3 Simplicial Edge Consistency (`atids3.tex:171`)**: Two oriented triangles have
consistent orientations if they never traverse a common edge in the same direction (equivalently,
any shared directed edge `(a, b)` of `T₁` appears reversed as `(b, a)` in `T₂`). -/
def AreTrianglesConsistent {ι : Type*} (T₁ T₂ : OrientedTriangle ι) : Prop :=
  ∀ p ∈ T₁.directedEdges, p ∉ T₂.directedEdges

/-- A family of 2-simplices is orientable if each 2-simplex can be assigned an `OrientedTriangle`
on the same vertex set such that any two distinct 2-simplices have consistent orientations. -/
def IsSimplicial2DOrientable {ι : Type*} [DecidableEq ι] (faces : Finset (Finset ι)) : Prop :=
  ∃ orient : { s // s ∈ faces } → OrientedTriangle ι,
    (∀ s, (orient s).support = s.1) ∧
    (∀ s₁ s₂, s₁ ≠ s₂ → AreTrianglesConsistent (orient s₁) (orient s₂))

/-- **Section 3 Worked Example 1 (`atids3.tex:177`)**: The boundary of the tetrahedron
`K = ⟨{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}⟩` on `Fin 4`. -/
def exampleKSec3Faces : Finset (Finset (Fin 4)) :=
  { {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3} }

/-- The four oriented triangles `{0,1,2}`, `{1,0,3}`, `{0,2,3}`, `{2,1,3}` constructed by the
Section 3 algorithm on `exampleKSec3Faces` (`atids3.tex:179-189`). -/
def exampleKSec3Orient : Fin 4 → OrientedTriangle (Fin 4)
  | 0 => ⟨0, 1, 2, by decide⟩
  | 1 => ⟨1, 0, 3, by decide⟩
  | 2 => ⟨0, 2, 3, by decide⟩
  | 3 => ⟨2, 1, 3, by decide⟩

/-- The four oriented triangles `{0,1,2}`, `{1,0,3}`, `{0,2,3}`, `{2,1,3}` are pairwise consistent
on all shared edges (`atids3.tex:179-188`). -/
theorem exampleKSec3Orient_pairwise_consistent :
    ∀ i j : Fin 4, i ≠ j →
      AreTrianglesConsistent (exampleKSec3Orient i) (exampleKSec3Orient j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [AreTrianglesConsistent, OrientedTriangle.directedEdges, exampleKSec3Orient]

/-- **Section 3 Worked Example 1 (`atids3.tex:189`)**: The tetrahedral 2-complex `exampleKSec3Faces`
is orientable. -/
theorem exampleKSec3_isSimplicial2DOrientable :
    IsSimplicial2DOrientable exampleKSec3Faces := by
  let idx : { s // s ∈ exampleKSec3Faces } → Fin 4 := fun s ↦
    if (3 : Fin 4) ∉ s.1 then 0
    else if (2 : Fin 4) ∉ s.1 then 1
    else if (1 : Fin 4) ∉ s.1 then 2
    else 3
  have h012 : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) := by decide
  have h013 : (3 : Fin 4) ∈ ({0, 1, 3} : Finset (Fin 4)) ∧
      (2 : Fin 4) ∉ ({0, 1, 3} : Finset (Fin 4)) := by decide
  have h023 : (3 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) ∧
      (2 : Fin 4) ∈ ({0, 2, 3} : Finset (Fin 4)) ∧
      (1 : Fin 4) ∉ ({0, 2, 3} : Finset (Fin 4)) := by decide
  have h123 : (3 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) ∧
      (2 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) ∧
      (1 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
  refine ⟨fun s ↦ exampleKSec3Orient (idx s), fun s ↦ ?_, fun s₁ s₂ hne ↦ ?_⟩
  · obtain ⟨s, hs⟩ := s
    simp only [exampleKSec3Faces, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · simp only [idx, h012, not_false_eq_true, ↓reduceIte, exampleKSec3Orient,
        OrientedTriangle.support]
    · simp only [idx, h013.1, h013.2, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        exampleKSec3Orient, OrientedTriangle.support]
      ext x; fin_cases x <;> simp
    · simp only [idx, h023.1, h023.2.1, h023.2.2, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        exampleKSec3Orient, OrientedTriangle.support]
    · simp only [idx, h123.1, h123.2.1, h123.2.2, not_true_eq_false, ↓reduceIte,
        exampleKSec3Orient, OrientedTriangle.support]
      ext x; fin_cases x <;> simp
  · refine exampleKSec3Orient_pairwise_consistent (idx s₁) (idx s₂) fun heq ↦ hne ?_
    obtain ⟨s₁, hs₁⟩ := s₁
    obtain ⟨s₂, hs₂⟩ := s₂
    simp only [exampleKSec3Faces, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
    rcases hs₁ with rfl | rfl | rfl | rfl <;>
      rcases hs₂ with rfl | rfl | rfl | rfl <;>
      simp only [idx, h012, h013.1, h013.2, h023.1, h023.2.1, h023.2.2,
        h123.1, h123.2.1, h123.2.2, not_true_eq_false, not_false_eq_true, ↓reduceIte] at heq <;>
      first | rfl | exact absurd heq (by decide)

end SimplicialOrientability

/-! ### 4. Worked Example 2: Non-Orientable Regular Cell Complex (`atids3.tex:194-202`) -/

section WorkedExample2Sec3

/-- The 9-edge Serre graph on `Fin 6` for Section 3 Example 2 (`RCC = ⟨[0,1,2,3], [2,3,4,5],
[0,1,4,5]⟩`): darts `(i, true)` for `i : Fin 9` represent the directed edges
`0→1, 1→2, 2→3, 3→0, 3→4, 4→5, 5→2, 1→4, 5→0`, and `(i, false)` their reverses. -/
def rccSec3Edges : Fin 9 → Fin 6 × Fin 6
  | 0 => (0, 1)
  | 1 => (1, 2)
  | 2 => (2, 3)
  | 3 => (3, 0)
  | 4 => (3, 4)
  | 5 => (4, 5)
  | 6 => (5, 2)
  | 7 => (1, 4)
  | 8 => (5, 0)

/-- The 1-skeleton `SerreGraph` of `rccSec3Example2`. -/
def rccSec3Graph : SerreGraph.{0, 0} where
  V := Fin 6
  E := Fin 9 × Bool
  src d := cond d.2 (rccSec3Edges d.1).1 (rccSec3Edges d.1).2
  rev d := (d.1, !d.2)
  rev_rev d := by simp
  rev_ne d := by simp [Prod.ext_iff]

/-- The 3 quadrilateral faces of `RCC = ⟨[0,1,2,3], [2,3,4,5], [0,1,4,5]⟩` (`atids3.tex:195`):
- Face 0 (`[0,1,2,3]`): `(0→1), (1→2), (2→3), (3→0)`
- Face 1 (`[2,3,4,5]`): `(2→3), (3→4), (4→5), (5→2)`
- Face 2 (`[0,1,4,5]`): `(0→1), (1→4), (4→5), (5→0)` -/
def rccSec3FaceSide : Fin 3 → Fin 4 → rccSec3Graph.E
  | 0, 0 => (0, true)
  | 0, 1 => (1, true)
  | 0, 2 => (2, true)
  | 0, 3 => (3, true)
  | 1, 0 => (2, true)
  | 1, 1 => (4, true)
  | 1, 2 => (5, true)
  | 1, 3 => (6, true)
  | 2, 0 => (0, true)
  | 2, 1 => (7, true)
  | 2, 2 => (5, true)
  | 2, 3 => (8, true)

/-- **Section 3 Worked Example 2 (`atids3.tex:195`)**: The regular cell complex
`RCC = ⟨[0,1,2,3], [2,3,4,5], [0,1,4,5]⟩` (a 3-quadrilateral Möbius band). -/
abbrev rccSec3Example2 : PolygonalComplex.{0, 0, 0} where
  graph := rccSec3Graph
  Face := Fin 3
  sides _ := 4
  sides_pos _ := by decide
  side := rccSec3FaceSide
  tgt_side f i := by fin_cases f <;> fin_cases i <;> rfl

/-- **Section 3 Worked Example 2 (`atids3.tex:197-202`)**: `RCC = ⟨[0,1,2,3], [2,3,4,5],
[0,1,4,5]⟩` is non-orientable: aligning faces 0 and 1 on edge `{2, 3}` and faces 0 and 2 on edge
`{0, 1}` forces faces 1 and 2 to induce the same orientation on their common edge `{4, 5}`. -/
theorem not_isOrientable_rccSec3Example2 : ¬ rccSec3Example2.IsOrientable := by
  rw [isOrientable_iff_exists_isConsistentOrientation]
  rintro ⟨σ, hσ⟩
  have h01 : rccSec3Example2.orientedSide σ ⟨1, 0⟩ =
      rccSec3Example2.graph.rev (rccSec3Example2.orientedSide σ ⟨0, 2⟩) :=
    hσ ⟨0, 2⟩ ⟨1, 0⟩ (by decide)
      (congrArg rccSec3Example2.graph.toGeomEdge (by rw [outgoing_def, outgoing_def]; rfl))
  have h02 : rccSec3Example2.orientedSide σ ⟨2, 0⟩ =
      rccSec3Example2.graph.rev (rccSec3Example2.orientedSide σ ⟨0, 0⟩) :=
    hσ ⟨0, 0⟩ ⟨2, 0⟩ (by decide)
      (congrArg rccSec3Example2.graph.toGeomEdge (by rw [outgoing_def, outgoing_def]; rfl))
  have h12 : rccSec3Example2.orientedSide σ ⟨2, 2⟩ =
      rccSec3Example2.graph.rev (rccSec3Example2.orientedSide σ ⟨1, 2⟩) :=
    hσ ⟨1, 2⟩ ⟨2, 2⟩ (by decide)
      (congrArg rccSec3Example2.graph.toGeomEdge (by rw [outgoing_def, outgoing_def]; rfl))
  cases hs0 : σ 0 <;> cases hs1 : σ 1 <;> cases hs2 : σ 2 <;>
    simp [hs0, hs1, hs2, rccSec3FaceSide, rccSec3Graph, outgoing_def] at h01 h02 h12

end WorkedExample2Sec3

end Papers.arxiv_2502_09958
