module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Huszár, Clément Maria, "On Sparse
   Representations of 3-Manifolds", arXiv:2512.05779 (v2), https://arxiv.org/abs/2512.05779,
   DOI: https://doi.org/10.4230/LIPIcs.SoCG.2026.58. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2512_05779.ModelSimplex

/-!
# Closed Orientable 3-Manifold Triangulations, Cyclic Edge Links, and Valence Identities

This module formalizes Section 2.2 (`prelims.tex`) and Appendix C.2
(`app-retriangulate.tex`) of Kristóf Huszár and Clément Maria,
*On Sparse Representations of 3-Manifolds* (`arXiv:2512.05779v2`), under standard Lean axioms:

1. **Closed orientable 3-manifold triangulations (`Triangulation3D`, `BundledTriangulation3D`)**:
   quotient simplices `Vertex`, `Edge`, `DirectedEdge`, `Triangle`, orientation-reversing face
   gluings, no edge fold, and 2-sphere vertex-link Euler characteristic.
2. **Cyclic edge orbits and dual graphs**: 2-to-1 projection `directedEdgeQuotToEdge`, cyclic
   bijection `edgeCycleEquiv` of period $\mathrm{val}(e)$, 4-regular `dualMultigraph`, simple
   `dualGraph`, `treewidth`, and $\mathrm{tw}(\mathcal{T}) = 0 \implies \Delta \le 6$.
3. **Appendix C.2 valence identities**: $|\mathcal{T}(2)| = 2n$, $e = v + n$, $\chi(\mathcal{T})
= 0$,
   $v \le 2n$, $e \le 3n$, $\sum_e \mathrm{val}(e) = 6n = 3|\mathcal{T}(2)|$, $2 \le \Delta$, and
   $\sum_e \sqrt{\mathrm{val}(e)} \le \sqrt{6}(n + \mathbf{v})$.
4. **Concrete $S^3$ triangulations**: `oneTetTriangulation`, `twoTetTriangulation`, and
   `tenTetHighValenceS3` ($n = 10, v = 8, e = 18, \Delta = 10 > 9$).
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_05779

/-! ### 1. Closed Orientable 3-Manifold Triangulation Carrier -/

/-- Vertex-identification graph on `Tet × Fin 4` induced by `faceGluing` and `gluingPerm`. -/
def triVertexGraph {Tet : Type*} (fg : Tet × Fin 4 ≃ Tet × Fin 4) (hfg : Function.Involutive fg)
    (gp : Tet × Fin 4 → Equiv.Perm (Fin 4)) (hgp_f : ∀ p, gp p p.2 = (fg p).2)
    (hgp_s : ∀ p, gp (fg p) = (gp p).symm) : SimpleGraph (Tet × Fin 4) where
  Adj x y := x ≠ y ∧ ∃ f : Fin 4, f ≠ x.2 ∧ (fg (x.1, f)).1 = y.1 ∧ gp (x.1, f) x.2 = y.2
  symm := ⟨fun x y ⟨hne, f, hfx, hσ, hv⟩ ↦ ⟨hne.symm, (fg (x.1, f)).2,
    by rw [← hgp_f (x.1, f), ← hv]; exact (gp (x.1, f)).injective.ne hfx,
    by rw [← hσ, Prod.eta, hfg],
    by rw [← hσ, Prod.eta, hgp_s, ← hv, Equiv.symm_apply_apply]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =] theorem triVertexGraph_adj_iff {Tet : Type*} {fg : Tet × Fin 4 ≃ Tet × Fin 4}
    {hfg : Function.Involutive fg} {gp : Tet × Fin 4 → Equiv.Perm (Fin 4)}
    {hgp_f : ∀ p, gp p p.2 = (fg p).2} {hgp_s : ∀ p, gp (fg p) = (gp p).symm} {x y : Tet × Fin 4} :
    (triVertexGraph fg hfg gp hgp_f hgp_s).Adj x y ↔
      x ≠ y ∧ ∃ f : Fin 4, f ≠ x.2 ∧ (fg (x.1, f)).1 = y.1 ∧ gp (x.1, f) x.2 = y.2 := by
  unfold triVertexGraph; rfl

instance instDecidableRelTriVertexGraphAdj {Tet : Type*} [DecidableEq Tet]
    (fg : Tet × Fin 4 ≃ Tet × Fin 4) (hfg : Function.Involutive fg)
    (gp : Tet × Fin 4 → Equiv.Perm (Fin 4)) (hgp_f : ∀ p, gp p p.2 = (fg p).2)
    (hgp_s : ∀ p, gp (fg p) = (gp p).symm) :
    DecidableRel (triVertexGraph fg hfg gp hgp_f hgp_s).Adj :=
  fun _ _ ↦ decidable_of_iff _ triVertexGraph_adj_iff.symm

/-- Right-hand cyclic successor permutation on `Tet × DirectedModelEdge` stepping across
`rightHandOutFace` (with inverse stepping across `rightHandInFace` by orientation reversal). -/
@[expose] def triNextDirectedEdge {Tet : Type*} (fg : Tet × Fin 4 ≃ Tet × Fin 4)
    (hfg : Function.Involutive fg) (gp : Tet × Fin 4 → Equiv.Perm (Fin 4))
    (hgp_f : ∀ p, gp p p.2 = (fg p).2) (hgp_s : ∀ p, gp (fg p) = (gp p).symm)
    (hgp_sgn : ∀ p, Equiv.Perm.sign (gp p) = -1) :
    Tet × DirectedModelEdge ≃ Tet × DirectedModelEdge where
  toFun x :=
    let f := rightHandOutFace x.2.src x.2.dst x.2.src_ne_dst
    ((fg (x.1, f)).1, x.2.mapPerm (gp (x.1, f)))
  invFun x :=
    let f := rightHandInFace x.2.src x.2.dst x.2.src_ne_dst
    ((fg (x.1, f)).1, x.2.mapPerm (gp (x.1, f)))
  left_inv := fun ⟨σ, d⟩ ↦ by
    set f := rightHandOutFace d.src d.dst d.src_ne_dst
    have hfin := (apply_rightHandOutFace_of_sign_eq_neg_one (hgp_sgn (σ, f)) d.src d.dst
      d.src_ne_dst).symm.trans (hgp_f (σ, f))
    dsimp only [DirectedModelEdge.src_mapPerm, DirectedModelEdge.dst_mapPerm]
    rw [hfin, Prod.eta, hfg, hgp_s]; ext <;> simp
  right_inv := fun ⟨σ, d⟩ ↦ by
    set f := rightHandInFace d.src d.dst d.src_ne_dst
    have hfout := (apply_rightHandInFace_of_sign_eq_neg_one (hgp_sgn (σ, f)) d.src d.dst
      d.src_ne_dst).symm.trans (hgp_f (σ, f))
    dsimp only [DirectedModelEdge.src_mapPerm, DirectedModelEdge.dst_mapPerm]
    rw [hfout, Prod.eta, hfg, hgp_s]; ext <;> simp

/-- Source quotient vertex in `(triVertexGraph ...).ConnectedComponent` of a directed-edge cycle. -/
def triDirectedEdgeSrcVertex {Tet : Type*} (fg : Tet × Fin 4 ≃ Tet × Fin 4)
    (hfg : Function.Involutive fg) (gp : Tet × Fin 4 → Equiv.Perm (Fin 4))
    (hgp_f : ∀ p, gp p p.2 = (fg p).2) (hgp_s : ∀ p, gp (fg p) = (gp p).symm)
    (hgp_sgn : ∀ p, Equiv.Perm.sign (gp p) = -1) :
    (permOrbitGraph (triNextDirectedEdge fg hfg gp hgp_f hgp_s hgp_sgn)).ConnectedComponent →
      (triVertexGraph fg hfg gp hgp_f hgp_s).ConnectedComponent :=
  let GV := triVertexGraph fg hfg gp hgp_f hgp_s
  let next := triNextDirectedEdge fg hfg gp hgp_f hgp_s hgp_sgn
  ConnectedComponent.lift (fun z ↦ GV.connectedComponentMk (z.1, z.2.src)) fun _ _ p hp ↦ by
    classical
    have hstep : ∀ z, GV.connectedComponentMk (z.1, z.2.src) =
        GV.connectedComponentMk ((next z).1, (next z).2.src) := fun z ↦
      if hEq : (z.1, z.2.src) = ((next z).1, (next z).2.src) then hEq ▸ rfl
      else ConnectedComponent.connectedComponentMk_eq_of_adj (triVertexGraph_adj_iff.mpr
        ⟨hEq, _, rightHandOutFace_ne_left z.2.src z.2.dst z.2.src_ne_dst, rfl, rfl⟩)
    induction p with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      have ih' := ih hp.of_cons
      rcases (permOrbitGraph_adj_iff.mp hadj).2 with h | h
      · rw [h] at ih'; exact (hstep a).trans ih'
      · rw [h]; exact (hstep b).symm.trans ih'

/-- Closed, orientable 3-manifold triangulation $\mathcal{T} = \Sigma / \Phi$ on finite tetrahedron
type `Tet`, with orientation-reversing face gluings, no edge fold, and 2-sphere vertex links. -/
@[ext]
structure Triangulation3D (Tet : Type*) [Fintype Tet] [DecidableEq Tet] where
  /-- Fixed-point-free face-pairing involution $\Phi$ on `Tet × Fin 4`. -/
  faceGluing : Tet × Fin 4 ≃ Tet × Fin 4
  /-- `faceGluing` is an involution. -/
  faceGluing_involutive : Function.Involutive faceGluing
  /-- Every model triangular face is paired with a distinct model triangular face. -/
  faceGluing_ne : ∀ p : Tet × Fin 4, faceGluing p ≠ p
  /-- Simplicial vertex permutation extending `faceGluing` on each face. -/
  gluingPerm : Tet × Fin 4 → Equiv.Perm (Fin 4)
  /-- `gluingPerm (σ, f)` maps the opposite vertex `f` to `(faceGluing (σ, f)).2`. -/
  gluingPerm_face : ∀ p : Tet × Fin 4, gluingPerm p p.2 = (faceGluing p).2
  /-- Paired faces carry mutually inverse vertex permutations. -/
  gluingPerm_symm : ∀ p : Tet × Fin 4, gluingPerm (faceGluing p) = (gluingPerm p).symm
  /-- Every face-gluing permutation reverses orientation on `Fin 4`. -/
  gluingPerm_sign : ∀ p : Tet × Fin 4, Equiv.Perm.sign (gluingPerm p) = -1
  /-- No edge is glued onto itself with reversed orientation. -/
  no_edge_fold : ∀ (σ : Tet) (d : DirectedModelEdge),
    (permOrbitGraph (triNextDirectedEdge faceGluing faceGluing_involutive gluingPerm
      gluingPerm_face gluingPerm_symm gluingPerm_sign)).connectedComponentMk (σ, d) ≠
    (permOrbitGraph (triNextDirectedEdge faceGluing faceGluing_involutive gluingPerm
      gluingPerm_face gluingPerm_symm gluingPerm_sign)).connectedComponentMk (σ, d.rev)
  /-- Every vertex link has $\chi = 2$: $2 v_0(\mathrm{lk}(a)) = v_2(\mathrm{lk}(a)) + 4$. -/
  link_euler : ∀ a : (triVertexGraph faceGluing faceGluing_involutive gluingPerm
      gluingPerm_face gluingPerm_symm).ConnectedComponent,
    2 * {dc | triDirectedEdgeSrcVertex faceGluing faceGluing_involutive gluingPerm
      gluingPerm_face gluingPerm_symm gluingPerm_sign dc = a}.ncard = a.supp.ncard + 4

/-! ### 2. Quotient Simplices, Cyclic Edge Orbits, Euler Characteristic, and Valence Bounds -/

namespace Triangulation3D
variable {Tet : Type*} [Fintype Tet] [DecidableEq Tet] (T : Triangulation3D Tet)

/-- Vertex-identification graph of `T` on `Tet × Fin 4`. -/
@[expose] def vertexGraph : SimpleGraph (Tet × Fin 4) :=
  triVertexGraph T.faceGluing T.faceGluing_involutive T.gluingPerm T.gluingPerm_face
    T.gluingPerm_symm
instance instDecidableRelVertexGraphAdj : DecidableRel T.vertexGraph.Adj :=
  instDecidableRelTriVertexGraphAdj _ _ _ _ _

/-- Undirected edge-identification graph of `T` on `Tet × ModelEdge`. -/
def edgeGraph : SimpleGraph (Tet × ModelEdge) where
  Adj x y := x ≠ y ∧ ∃ f : Fin 4, f ∉ x.2.1 ∧ (T.faceGluing (x.1, f)).1 = y.1 ∧
    x.2.1.map (T.gluingPerm (x.1, f)).toEmbedding = y.2.1
  symm := ⟨fun x y ⟨hne, f, hfx, hσ, he⟩ ↦ ⟨hne.symm, (T.faceGluing (x.1, f)).2,
    by rw [← T.gluingPerm_face (x.1, f), ← he, Finset.mem_map_equiv]; simpa using hfx,
    by rw [← hσ, Prod.eta, T.faceGluing_involutive],
    by rw [← hσ, Prod.eta, T.gluingPerm_symm, ← he]; ext; simp⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
@[simp, grind =] theorem edgeGraph_adj_iff {x y : Tet × ModelEdge} :
    T.edgeGraph.Adj x y ↔ x ≠ y ∧ ∃ f : Fin 4, f ∉ x.2.1 ∧ (T.faceGluing (x.1, f)).1 = y.1 ∧
      x.2.1.map (T.gluingPerm (x.1, f)).toEmbedding = y.2.1 := by unfold edgeGraph; rfl
instance instDecidableRelEdgeGraphAdj : DecidableRel T.edgeGraph.Adj :=
  fun _ _ ↦ decidable_of_iff _ T.edgeGraph_adj_iff.symm

/-- Right-hand cyclic successor equivalence around directed edges of `T`. -/
@[expose] def nextDirectedEdge : Tet × DirectedModelEdge ≃ Tet × DirectedModelEdge :=
  triNextDirectedEdge T.faceGluing T.faceGluing_involutive T.gluingPerm T.gluingPerm_face
    T.gluingPerm_symm T.gluingPerm_sign
/-- Directed edge-identification graph of `T` on `Tet × DirectedModelEdge`. -/
@[expose] def directedEdgeGraph : SimpleGraph (Tet × DirectedModelEdge) :=
  permOrbitGraph T.nextDirectedEdge
instance instDecidableRelDirectedEdgeGraphAdj : DecidableRel T.directedEdgeGraph.Adj :=
  instDecidableRelPermOrbitGraphAdj T.nextDirectedEdge

/-- Quotient vertex type $\mathcal{T}(0) = \pi_0(\mathrm{vertexGraph})$. -/
abbrev Vertex : Type _ := T.vertexGraph.ConnectedComponent
/-- Surjective quotient map `Tet × Fin 4 → T.Vertex`. -/
@[expose] def vertexQuot (x : Tet × Fin 4) : T.Vertex := T.vertexGraph.connectedComponentMk x
theorem vertexQuot_surjective : Function.Surjective T.vertexQuot := Quot.mk_surjective
/-- Quotient edge type $\mathcal{T}(1) = \pi_0(\mathrm{edgeGraph})$. -/
abbrev Edge : Type _ := T.edgeGraph.ConnectedComponent
/-- Surjective quotient map `Tet × ModelEdge → T.Edge`. -/
@[expose] def edgeQuot (x : Tet × ModelEdge) : T.Edge := T.edgeGraph.connectedComponentMk x
theorem edgeQuot_surjective : Function.Surjective T.edgeQuot := Quot.mk_surjective
/-- Quotient directed-edge type $\pi_0(\mathrm{directedEdgeGraph})$. -/
abbrev DirectedEdge : Type _ := T.directedEdgeGraph.ConnectedComponent
/-- Surjective quotient map `Tet × DirectedModelEdge → T.DirectedEdge`. -/
@[expose] def directedEdgeQuot (x : Tet × DirectedModelEdge) : T.DirectedEdge :=
  T.directedEdgeGraph.connectedComponentMk x
theorem directedEdgeQuot_surjective : Function.Surjective T.directedEdgeQuot := Quot.mk_surjective

/-- Source vertex in `T.Vertex` of a directed quotient edge. -/
def directedEdgeSrc (dc : T.DirectedEdge) : T.Vertex :=
  triDirectedEdgeSrcVertex T.faceGluing T.faceGluing_involutive T.gluingPerm T.gluingPerm_face
    T.gluingPerm_symm T.gluingPerm_sign dc
@[simp] lemma directedEdgeSrc_mk (σ : Tet) (d : DirectedModelEdge) :
    T.directedEdgeSrc (T.directedEdgeQuot (σ, d)) = T.vertexQuot (σ, d.src) := by
  unfold directedEdgeSrc triDirectedEdgeSrcVertex; rfl

private lemma directedEdgeGraph_reachable_rev {x y : Tet × DirectedModelEdge}
    (h : T.directedEdgeGraph.Reachable x y) :
    T.directedEdgeGraph.Reachable (x.1, x.2.rev) (y.1, y.2.rev) := by
  rcases h with ⟨p⟩; induction p with
  | nil => exact Reachable.rfl
  | @cons a b _ hadj _ ih =>
    rcases permOrbitGraph_adj_iff.mp hadj with ⟨hne, hstep⟩
    have hne' : (a.1, a.2.rev) ≠ (b.1, b.2.rev) := fun hEq ↦ hne (Prod.ext (Prod.mk.inj hEq).1
      (by rw [← a.2.rev_rev, (Prod.mk.inj hEq).2, b.2.rev_rev]))
    have hstep' : (b.1, b.2.rev) = T.nextDirectedEdge (a.1, a.2.rev) ∨
        (a.1, a.2.rev) = T.nextDirectedEdge (b.1, b.2.rev) := hstep.elim
      (fun h1 ↦ Or.inr (congrArg (fun z ↦ (z.1, z.2.rev))
        (T.nextDirectedEdge.symm_apply_eq.mpr h1)).symm)
      (fun h2 ↦ Or.inl (congrArg (fun z ↦ (z.1, z.2.rev))
        (T.nextDirectedEdge.symm_apply_eq.mpr h2)).symm)
    exact (Adj.reachable (permOrbitGraph_adj_iff.mpr ⟨hne', hstep'⟩)).trans ih

/-- Orientation-reversal involution on `T.DirectedEdge`. -/
def directedEdgeRev : T.DirectedEdge ≃ T.DirectedEdge :=
  let f : T.DirectedEdge → T.DirectedEdge := ConnectedComponent.lift
    (fun x ↦ T.directedEdgeQuot (x.1, x.2.rev))
    (fun _ _ p _ ↦ ConnectedComponent.eq.mpr (directedEdgeGraph_reachable_rev T p.reachable))
  ⟨f, f, ConnectedComponent.ind fun _ ↦ rfl, ConnectedComponent.ind fun _ ↦ rfl⟩
@[simp] lemma directedEdgeRev_mk (σ : Tet) (d : DirectedModelEdge) :
    T.directedEdgeRev (T.directedEdgeQuot (σ, d)) = T.directedEdgeQuot (σ, d.rev) := by
  unfold directedEdgeRev; rfl
@[simp] theorem directedEdgeRev_rev (dc : T.DirectedEdge) :
    T.directedEdgeRev (T.directedEdgeRev dc) = dc := T.directedEdgeRev.left_inv dc
theorem directedEdgeRev_ne (dc : T.DirectedEdge) : T.directedEdgeRev dc ≠ dc :=
  ConnectedComponent.ind (fun ⟨σ, d⟩ h ↦ T.no_edge_fold σ d
    ((T.directedEdgeRev_mk σ d).symm.trans h).symm) dc

/-- Destination vertex in `T.Vertex` of a directed quotient edge. -/
def directedEdgeDst (dc : T.DirectedEdge) : T.Vertex := T.directedEdgeSrc (T.directedEdgeRev dc)
lemma directedEdgeDst_def (dc : T.DirectedEdge) :
    T.directedEdgeDst dc = T.directedEdgeSrc (T.directedEdgeRev dc) := by
  unfold directedEdgeDst; rfl
@[simp] lemma directedEdgeDst_mk (σ : Tet) (d : DirectedModelEdge) :
    T.directedEdgeDst (T.directedEdgeQuot (σ, d)) = T.vertexQuot (σ, d.dst) := by
  rw [directedEdgeDst_def, directedEdgeRev_mk, directedEdgeSrc_mk]; rfl
@[simp] theorem directedEdgeDst_rev (dc : T.DirectedEdge) :
    T.directedEdgeDst (T.directedEdgeRev dc) = T.directedEdgeSrc dc := by
  rw [directedEdgeDst_def, directedEdgeRev_rev]

/-- Quotient triangle type $\mathcal{T}(2) = \mathrm{OrbitQuot}\ \mathrm{faceGluing}$. -/
abbrev Triangle : Type _ := OrbitQuot T.faceGluing T.faceGluing_involutive
/-- Quotient map `Tet × Fin 4 → T.Triangle`. -/
@[expose] def triangleQuot (p : Tet × Fin 4) : T.Triangle :=
  toOrbitQuot T.faceGluing T.faceGluing_involutive p
lemma triangleQuot_def (p : Tet × Fin 4) :
    T.triangleQuot p = toOrbitQuot T.faceGluing T.faceGluing_involutive p := rfl
@[simp] theorem triangleQuot_faceGluing (p : Tet × Fin 4) :
    T.triangleQuot (T.faceGluing p) = T.triangleQuot p :=
  toOrbitQuot_apply_self T.faceGluing T.faceGluing_involutive p

/-- Canonical simplicial flag-gluing involution on `Tet × TetFlag`. -/
def flagGluing : Tet × TetFlag ≃ Tet × TetFlag :=
  let f : Tet × TetFlag → Tet × TetFlag := fun ⟨σ, p⟩ ↦
    let q := T.faceGluing (σ, p.1.1)
    (q.1, ⟨(q.2, T.gluingPerm (σ, p.1.1) p.1.2), by
      rw [← T.gluingPerm_face (σ, p.1.1)]; exact (T.gluingPerm (σ, p.1.1)).injective.ne p.2⟩)
  have hinv : Function.Involutive f := fun ⟨σ, p⟩ ↦ Prod.ext
    (by dsimp only [f]; rw [Prod.eta]; exact congrArg Prod.fst (T.faceGluing_involutive (σ, p.1.1)))
    (Subtype.ext (Prod.ext
      (by dsimp only [f]; rw [Prod.eta]; exact congrArg Prod.snd (T.faceGluing_involutive _))
      (by dsimp only [f]; rw [Prod.eta, T.gluingPerm_symm, Equiv.symm_apply_apply])))
  ⟨f, f, hinv, hinv⟩
theorem flagGluing_involutive : Function.Involutive T.flagGluing := T.flagGluing.left_inv
@[simp] lemma flagGluing_fst (σ : Tet) (p : TetFlag) :
    (T.flagGluing (σ, p)).1 = (T.faceGluing (σ, p.face)).1 := by unfold flagGluing; rfl
@[simp] lemma flagGluing_face_eq (σ : Tet) (p : TetFlag) :
    (T.flagGluing (σ, p)).2.face = (T.faceGluing (σ, p.face)).2 := by unfold flagGluing; rfl
@[simp] lemma flagGluing_opp (σ : Tet) (p : TetFlag) :
    (T.flagGluing (σ, p)).2.opp = T.gluingPerm (σ, p.face) p.opp := by unfold flagGluing; rfl
theorem flagGluing_face (σ : Tet) (p : TetFlag) :
    ((T.flagGluing (σ, p)).1, (T.flagGluing (σ, p)).2.face) = T.faceGluing (σ, p.face) := by
  rw [flagGluing_fst, flagGluing_face_eq, Prod.eta]
theorem flagGluing_ne (x : Tet × TetFlag) : T.flagGluing x ≠ x := fun h ↦
  T.faceGluing_ne (x.1, x.2.face)
    (by have hf := T.flagGluing_face x.1 x.2; rw [h] at hf; exact hf.symm)

theorem edgeQuot_flagGluing (σ : Tet) (p : TetFlag) :
    T.edgeQuot ((T.flagGluing (σ, p)).1, (T.flagGluing (σ, p)).2.toModelEdge) =
      T.edgeQuot (σ, p.toModelEdge) := by
  by_cases hEq : (σ, p.toModelEdge) =
      ((T.flagGluing (σ, p)).1, (T.flagGluing (σ, p)).2.toModelEdge)
  · rw [hEq]
  · refine (ConnectedComponent.connectedComponentMk_eq_of_adj (G := T.edgeGraph)
      (T.edgeGraph_adj_iff.mpr ⟨hEq, p.face, by simp, (T.flagGluing_fst σ p).symm, ?_⟩)).symm
    ext x; simp only [Finset.mem_map_equiv, TetFlag.mem_toModelEdge_iff, flagGluing_face_eq,
      flagGluing_opp]
    rw [← T.gluingPerm_face (σ, p.face)]; simp [Equiv.symm_apply_eq]

private lemma edgeQuot_nextDirectedEdge (x : Tet × DirectedModelEdge) :
    T.edgeQuot ((T.nextDirectedEdge x).1, (T.nextDirectedEdge x).2.toModelEdge) =
      T.edgeQuot (x.1, x.2.toModelEdge) := by
  by_cases hEq : (x.1, x.2.toModelEdge) =
      ((T.nextDirectedEdge x).1, (T.nextDirectedEdge x).2.toModelEdge)
  · rw [← hEq]
  · exact (ConnectedComponent.connectedComponentMk_eq_of_adj (G := T.edgeGraph)
      (T.edgeGraph_adj_iff.mpr ⟨hEq, rightHandOutFace x.2.src x.2.dst x.2.src_ne_dst,
        by simp [rightHandOutFace_ne_left, rightHandOutFace_ne_right], rfl,
        (DirectedModelEdge.toModelEdge_mapPerm _ _).symm⟩)).symm

/-- Canonical 2-to-1 projection `T.DirectedEdge → T.Edge` forgetting edge orientation. -/
def directedEdgeQuotToEdge (dc : T.DirectedEdge) : T.Edge :=
  ConnectedComponent.lift (fun x ↦ T.edgeQuot (x.1, x.2.toModelEdge)) (fun _ _ p hp ↦ by
    induction p with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      have ih' := ih hp.of_cons
      rcases (permOrbitGraph_adj_iff.mp hadj).2 with h | h
      · rw [h] at ih'; exact (edgeQuot_nextDirectedEdge T a).symm.trans ih'
      · rw [h]; exact (edgeQuot_nextDirectedEdge T b).trans ih') dc
@[simp] theorem directedEdgeQuotToEdge_mk (σ : Tet) (d : DirectedModelEdge) :
    T.directedEdgeQuotToEdge (T.directedEdgeQuot (σ, d)) = T.edgeQuot (σ, d.toModelEdge) := by
  unfold directedEdgeQuotToEdge; rfl
@[simp] theorem directedEdgeQuotToEdge_rev (dc : T.DirectedEdge) :
    T.directedEdgeQuotToEdge (T.directedEdgeRev dc) = T.directedEdgeQuotToEdge dc :=
  ConnectedComponent.ind (fun ⟨σ, d⟩ ↦ by
    change T.directedEdgeQuotToEdge (T.directedEdgeRev (T.directedEdgeQuot (σ, d))) =
      T.directedEdgeQuotToEdge (T.directedEdgeQuot (σ, d))
    rw [directedEdgeRev_mk, directedEdgeQuotToEdge_mk, directedEdgeQuotToEdge_mk,
      d.toModelEdge_rev]) dc

private lemma step_nextDirectedEdge {σa σb : Tet} {d : DirectedModelEdge}
    (hσ : (T.faceGluing (σa, rightHandOutFace d.src d.dst d.src_ne_dst)).1 = σb) :
    T.directedEdgeGraph.Reachable (σa, d)
      (σb, d.mapPerm (T.gluingPerm (σa, rightHandOutFace d.src d.dst d.src_ne_dst))) :=
  let nextPt := (σb, d.mapPerm (T.gluingPerm (σa, rightHandOutFace d.src d.dst d.src_ne_dst)))
  have hnext : T.nextDirectedEdge (σa, d) = nextPt := Prod.ext hσ rfl
  if hEq : (σa, d) = nextPt then hEq ▸ Reachable.rfl
  else Adj.reachable (permOrbitGraph_adj_iff.mpr ⟨hEq, Or.inl hnext.symm⟩)

private lemma lift_edgeGraph_reachable {x y : Tet × ModelEdge} (hr : T.edgeGraph.Reachable x y)
    (d₁ : DirectedModelEdge) (hd₁ : d₁.toModelEdge = x.2) :
    ∃ d₂ : DirectedModelEdge, d₂.toModelEdge = y.2 ∧
      T.directedEdgeGraph.Reachable (x.1, d₁) (y.1, d₂) := by
  rcases hr with ⟨p⟩; induction p generalizing d₁ with
  | nil => exact ⟨d₁, hd₁, Reachable.rfl⟩
  | @cons a b _ hadj _ ih =>
    rcases T.edgeGraph_adj_iff.mp hadj with ⟨_, f, hfa, hσ, hmap⟩
    rcases fin4_eq_or_rightHand d₁.src d₁.dst d₁.src_ne_dst f with rfl | rfl | rfl | rfl
    · exact absurd (by rw [← hd₁]; simp) hfa
    · exact absurd (by rw [← hd₁]; simp) hfa
    · have hrr := directedEdgeGraph_reachable_rev T (step_nextDirectedEdge T (d := d₁.rev) hσ)
      rw [d₁.rev_rev, d₁.mapPerm_rev, (d₁.mapPerm _).rev_rev] at hrr
      obtain ⟨dc, hdc, hrc⟩ := ih _ (Subtype.ext (by
        rw [DirectedModelEdge.toModelEdge_mapPerm, hd₁, hmap]))
      exact ⟨dc, hdc, hrr.trans hrc⟩
    · obtain ⟨dc, hdc, hrc⟩ := ih _ (Subtype.ext (by
        rw [DirectedModelEdge.toModelEdge_mapPerm, hd₁, hmap]))
      exact ⟨dc, hdc, (step_nextDirectedEdge T hσ).trans hrc⟩

theorem filter_directedEdgeQuotToEdge_eq_pair (σ : Tet) (d : DirectedModelEdge) :
    Finset.univ.filter
        (fun dc : T.DirectedEdge ↦ T.directedEdgeQuotToEdge dc = T.edgeQuot (σ, d.toModelEdge)) =
      {T.directedEdgeQuot (σ, d), T.directedEdgeQuot (σ, d.rev)} := by
  ext dc; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ConnectedComponent.ind (fun ⟨τ, d'⟩ ↦ ?_) dc
  change T.directedEdgeQuotToEdge (T.directedEdgeQuot (τ, d')) =
    T.edgeQuot (σ, d.toModelEdge) ↔ _
  rw [T.directedEdgeQuotToEdge_mk]
  refine ⟨fun hEq ↦ ?_, by
    rintro (h | h)
    · have h' : T.directedEdgeQuot (τ, d') = T.directedEdgeQuot (σ, d) := h
      have hc := congrArg T.directedEdgeQuotToEdge h'
      rwa [T.directedEdgeQuotToEdge_mk, T.directedEdgeQuotToEdge_mk] at hc
    · have h' : T.directedEdgeQuot (τ, d') = T.directedEdgeQuot (σ, d.rev) := h
      have hc := congrArg T.directedEdgeQuotToEdge h'
      rwa [T.directedEdgeQuotToEdge_mk, T.directedEdgeQuotToEdge_mk, d.toModelEdge_rev] at hc⟩
  obtain ⟨d₂, hd₂, hrd⟩ := lift_edgeGraph_reachable T (ConnectedComponent.exact hEq.symm) d rfl
  rcases DirectedModelEdge.toModelEdge_eq_iff.mp hd₂ with rfl | rfl
  · exact Or.inl (ConnectedComponent.sound hrd.symm)
  · refine Or.inr (ConnectedComponent.sound ?_)
    simpa using directedEdgeGraph_reachable_rev T hrd.symm

@[simp] theorem card_directedEdges_over_edge (e : T.Edge) :
    (Finset.univ.filter (fun dc : T.DirectedEdge ↦ T.directedEdgeQuotToEdge dc = e)).card = 2 :=
  ConnectedComponent.ind (fun ⟨σ, m⟩ ↦ by
    change (Finset.univ.filter
      (fun dc : T.DirectedEdge ↦ T.directedEdgeQuotToEdge dc = T.edgeQuot (σ, m))).card = 2
    rw [← toModelEdge_modelEdgeToDirected m, T.filter_directedEdgeQuotToEdge_eq_pair]
    exact Finset.card_pair (T.no_edge_fold σ _)) e

/-- Number of tetrahedra $n = |\mathcal{T}(3)|$. -/
@[expose, nolint unusedArguments] def numTetrahedra (_ : Triangulation3D Tet) : ℕ :=
  Fintype.card Tet
lemma numTetrahedra_def : T.numTetrahedra = Fintype.card Tet := rfl
/-- Number of triangles $f = |\mathcal{T}(2)|$. -/
@[expose] def numTriangles : ℕ := Fintype.card T.Triangle
lemma numTriangles_def : T.numTriangles = Fintype.card T.Triangle := rfl
/-- Number of edges $e = |\mathcal{T}(1)|$. -/
@[expose] def numEdges : ℕ := Fintype.card T.Edge
lemma numEdges_def : T.numEdges = Fintype.card T.Edge := rfl
/-- Number of vertices $\mathbf{v} = |\mathcal{T}(0)|$. -/
@[expose] def numVertices : ℕ := Fintype.card T.Vertex
lemma numVertices_def : T.numVertices = Fintype.card T.Vertex := rfl

theorem card_directedEdge_eq_two_mul_numEdges : Fintype.card T.DirectedEdge = 2 * T.numEdges := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := T.directedEdgeQuotToEdge)
    (fun _ _ ↦ Finset.mem_univ _),
    Finset.sum_congr rfl (fun e _ ↦ T.card_directedEdges_over_edge e),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, numEdges_def]

@[simp] theorem numTriangles_eq_two_mul_numTetrahedra : T.numTriangles = 2 * T.numTetrahedra := by
  have h := two_mul_card_orbitQuot_eq_card T.faceGluing T.faceGluing_involutive T.faceGluing_ne
  rw [Fintype.card_prod, Fintype.card_fin] at h; unfold numTriangles numTetrahedra Triangle; omega

theorem two_mul_card_linkDirectedEdges_eq (a : T.Vertex) :
    2 * (Finset.univ.filter (fun dc : T.DirectedEdge ↦ T.directedEdgeSrc dc = a)).card =
      (Finset.univ.filter (fun x : Tet × Fin 4 ↦ T.vertexQuot x = a)).card + 4 := by
  have h := T.link_euler a
  have h1 : {dc : T.DirectedEdge | T.directedEdgeSrc dc = a}.ncard =
      (Finset.univ.filter (fun dc : T.DirectedEdge ↦ T.directedEdgeSrc dc = a)).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
  have h2 : a.supp.ncard =
      (Finset.univ.filter (fun x : Tet × Fin 4 ↦ T.vertexQuot x = a)).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]; rfl
  unfold directedEdgeSrc at h1 ⊢; rw [← h1, ← h2]; exact h

/-- Summing $\chi(\mathrm{lk}(a)) = 2$ over all vertices yields $e = v + n$ (Lemma 24). -/
theorem numEdges_eq_numVertices_add_numTetrahedra :
    T.numEdges = T.numVertices + T.numTetrahedra := by
  have hlhs : ∑ a : T.Vertex,
      2 * (Finset.univ.filter (fun dc : T.DirectedEdge ↦ T.directedEdgeSrc dc = a)).card =
      2 * Fintype.card T.DirectedEdge := by
    rw [← Finset.mul_sum, ← Finset.card_eq_sum_card_fiberwise (f := T.directedEdgeSrc)
      (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ]
  have hrhs : ∑ a : T.Vertex,
      ((Finset.univ.filter (fun x : Tet × Fin 4 ↦ T.vertexQuot x = a)).card + 4) =
      4 * T.numTetrahedra + 4 * T.numVertices := by
    rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_card_fiberwise (f := T.vertexQuot)
      (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, numTetrahedra_def, numVertices_def]; ring
  have heq := Finset.sum_congr (s₁ := (Finset.univ : Finset T.Vertex)) rfl
    (fun a _ ↦ T.two_mul_card_linkDirectedEdges_eq a)
  rw [hlhs, hrhs, T.card_directedEdge_eq_two_mul_numEdges] at heq; omega

theorem eulerChar_eq_zero :
    (T.numVertices : ℤ) - (T.numEdges : ℤ) + (T.numTriangles : ℤ) - (T.numTetrahedra : ℤ) = 0 := by
  have := T.numEdges_eq_numVertices_add_numTetrahedra
  have := T.numTriangles_eq_two_mul_numTetrahedra; omega

theorem numVertices_le_two_mul_numTetrahedra : T.numVertices ≤ 2 * T.numTetrahedra := by
  have hge2 : ∀ a : T.Vertex, 2 ≤ a.supp.ncard := fun a ↦ by
    have hpos : 0 < a.supp.ncard := (Set.ncard_pos (Set.toFinite _)).mpr a.nonempty_supp
    have heul : 2 * {dc | triDirectedEdgeSrcVertex T.faceGluing T.faceGluing_involutive T.gluingPerm
        T.gluingPerm_face T.gluingPerm_symm T.gluingPerm_sign dc = a}.ncard = a.supp.ncard + 4 :=
      T.link_euler a
    omega
  have hle := Finset.sum_le_sum (s := (Finset.univ : Finset T.Vertex)) (fun a _ ↦ hge2 a)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    T.vertexGraph.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin] at hle
  unfold numVertices numTetrahedra; omega

theorem numEdges_le_three_mul_numTetrahedra : T.numEdges ≤ 3 * T.numTetrahedra := by
  have := T.numEdges_eq_numVertices_add_numTetrahedra
  have := T.numVertices_le_two_mul_numTetrahedra; omega

/-- Fiber of model edges `Tet × ModelEdge` mapping to $e \in \mathcal{T}(1)$. -/
@[expose] def edgeFiber (e : T.Edge) : Finset (Tet × ModelEdge) :=
  Finset.univ.filter (fun p ↦ T.edgeQuot p = e)
lemma edgeFiber_def (e : T.Edge) :
    T.edgeFiber e = Finset.univ.filter (fun p ↦ T.edgeQuot p = e) := rfl
@[simp, grind =] lemma mem_edgeFiber_iff {e : T.Edge} {p : Tet × ModelEdge} :
    p ∈ T.edgeFiber e ↔ T.edgeQuot p = e := by simp [edgeFiber]
/-- Edge valence $\mathrm{val}(e)$, the number of model tetrahedron edges identified with $e$. -/
@[expose] def valence (e : T.Edge) : ℕ := (T.edgeFiber e).card
lemma valence_def (e : T.Edge) : T.valence e = (T.edgeFiber e).card := rfl
theorem valence_pos (e : T.Edge) : 0 < T.valence e :=
  let ⟨p, hp⟩ := T.edgeQuot_surjective e; Finset.card_pos.mpr ⟨p, T.mem_edgeFiber_iff.mpr hp⟩

theorem ncard_supp_directedEdge_eq_valence (dc : T.DirectedEdge) :
    dc.supp.ncard = T.valence (T.directedEdgeQuotToEdge dc) := by
  refine ConnectedComponent.ind (fun ⟨σ, d⟩ ↦ ?_) dc
  set e := T.edgeQuot (σ, d.toModelEdge); set dc₀ : T.DirectedEdge := T.directedEdgeQuot (σ, d)
  have hbij : (Finset.univ.filter (fun x : Tet × DirectedModelEdge ↦ x ∈ dc₀.supp)).card =
      (T.edgeFiber e).card := Finset.card_bij (fun (x : Tet × DirectedModelEdge) _ ↦
      (x.1, x.2.toModelEdge))
    (fun x hx ↦ by
      have hx' : T.directedEdgeQuot x = T.directedEdgeQuot (σ, d) := (Finset.mem_filter.mp hx).2
      have hq := congrArg T.directedEdgeQuotToEdge hx'
      rw [T.directedEdgeQuotToEdge_mk, T.directedEdgeQuotToEdge_mk] at hq
      exact T.mem_edgeFiber_iff.mpr hq)
    (by rintro ⟨σ₁, d₁⟩ hx₁ ⟨σ₂, d₂⟩ hx₂ hEq
        rcases Prod.mk.inj hEq with ⟨rfl, hm⟩
        exact (DirectedModelEdge.toModelEdge_eq_iff.mp hm).elim (congrArg _) fun hrev ↦ by
          have h1 : T.directedEdgeQuot (σ₁, d₁) = dc₀ := (Finset.mem_filter.mp hx₁).2
          have h2 : T.directedEdgeQuot (σ₁, d₂) = dc₀ := (Finset.mem_filter.mp hx₂).2
          have hfold : T.directedEdgeQuot (σ₁, d₂) ≠ T.directedEdgeQuot (σ₁, d₂.rev) :=
            T.no_edge_fold σ₁ d₂
          have hrev' : d₁ = d₂.rev := hrev
          rw [hrev'] at h1
          exact False.elim (hfold (h2.trans h1.symm)))
    (by rintro ⟨τ, m⟩ hm
        obtain ⟨d₂, hd₂, hrd⟩ := lift_edgeGraph_reachable T
          (ConnectedComponent.exact (T.mem_edgeFiber_iff.mp hm).symm) d rfl
        exact ⟨(τ, d₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ConnectedComponent.sound hrd.symm⟩, Prod.ext rfl hd₂⟩)
  change dc₀.supp.ncard = T.valence (T.directedEdgeQuotToEdge dc₀)
  rw [T.directedEdgeQuotToEdge_mk]; change dc₀.supp.ncard = (T.edgeFiber e).card
  rw [← hbij, ← Set.ncard_coe_finset]; congr 1; ext; simp

theorem minimalPeriod_nextDirectedEdge (x : Tet × DirectedModelEdge) :
    Function.minimalPeriod T.nextDirectedEdge x =
      T.valence (T.edgeQuot (x.1, x.2.toModelEdge)) := by
  rw [← permOrbitGraph_supp_ncard_eq_minimalPeriod T.nextDirectedEdge x]
  have h := T.ncard_supp_directedEdge_eq_valence (T.directedEdgeQuot x)
  rwa [T.directedEdgeQuotToEdge_mk] at h

/-- Canonical representative `(σ, d) : Tet × DirectedModelEdge` over `e : T.Edge`. -/
noncomputable def edgeCycleRep (e : T.Edge) : Tet × DirectedModelEdge :=
  (e.out.1, modelEdgeToDirected e.out.2)
@[simp] theorem edgeQuot_edgeCycleRep (e : T.Edge) :
    T.edgeQuot ((T.edgeCycleRep e).1, (T.edgeCycleRep e).2.toModelEdge) = e := by
  unfold edgeCycleRep; rw [toModelEdge_modelEdgeToDirected]; exact Quot.out_eq e
@[simp] theorem minimalPeriod_edgeCycleRep (e : T.Edge) :
    Function.minimalPeriod T.nextDirectedEdge (T.edgeCycleRep e) = T.valence e := by
  rw [T.minimalPeriod_nextDirectedEdge, T.edgeQuot_edgeCycleRep]

/-- The $i$-th directed model edge in cyclic right-hand order around `e : T.Edge`. -/
noncomputable def edgeCycleStep (e : T.Edge) (i : Fin (T.valence e)) : Tet × DirectedModelEdge :=
  (T.nextDirectedEdge^[i.val]) (T.edgeCycleRep e)
lemma edgeCycleStep_def (e : T.Edge) (i : Fin (T.valence e)) :
    T.edgeCycleStep e i = (T.nextDirectedEdge^[i.val]) (T.edgeCycleRep e) := by
  unfold edgeCycleStep; rfl
@[simp] theorem edgeQuot_edgeCycleStep (e : T.Edge) (i : Fin (T.valence e)) :
    T.edgeQuot ((T.edgeCycleStep e i).1, (T.edgeCycleStep e i).2.toModelEdge) = e := by
  have hmk : T.directedEdgeQuot (T.edgeCycleStep e i) = T.directedEdgeQuot (T.edgeCycleRep e) :=
    T.edgeCycleStep_def e i ▸ ConnectedComponent.sound (permOrbitGraph_reachable_iterate _ _ _).symm
  have hq := congrArg T.directedEdgeQuotToEdge hmk
  rwa [T.directedEdgeQuotToEdge_mk, T.directedEdgeQuotToEdge_mk, T.edgeQuot_edgeCycleRep] at hq
theorem edgeCycleStep_succ_mod (e : T.Edge) (i j : Fin (T.valence e))
    (hj : j.val = (i.val + 1) % T.valence e) :
    T.edgeCycleStep e j = T.nextDirectedEdge (T.edgeCycleStep e i) := by
  rw [T.edgeCycleStep_def, T.edgeCycleStep_def, hj,
    ← Function.iterate_succ_apply' (f := T.nextDirectedEdge)]
  have h := Function.iterate_mod_minimalPeriod_eq (f := T.nextDirectedEdge)
    (x := T.edgeCycleRep e) (n := i.val + 1)
  rwa [T.minimalPeriod_edgeCycleRep e] at h

/-- Exact cyclic bijection `Fin (T.valence e) ≃ T.edgeFiber e` induced by `T.edgeCycleStep`. -/
noncomputable def edgeCycleEquiv (e : T.Edge) : Fin (T.valence e) ≃ T.edgeFiber e := by
  refine Equiv.ofBijective (fun i ↦ ⟨((T.edgeCycleStep e i).1, (T.edgeCycleStep e i).2.toModelEdge),
    T.mem_edgeFiber_iff.mpr (T.edgeQuot_edgeCycleStep e i)⟩) ?_
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, Fintype.card_coe, ← valence_def]
  refine ⟨fun i₁ i₂ hEq ↦ ?_, rfl⟩
  rcases Prod.mk.inj (Subtype.mk.inj hEq) with ⟨hσ, hm⟩
  rcases DirectedModelEdge.toModelEdge_eq_iff.mp hm with hd | hrev
  · refine Fin.ext (Function.iterate_injOn_Iio_minimalPeriod
      (f := T.nextDirectedEdge) (x := T.edgeCycleRep e) ?_ ?_ (Prod.ext hσ hd))
    · rw [T.minimalPeriod_edgeCycleRep e]; exact i₁.isLt
    · rw [T.minimalPeriod_edgeCycleRep e]; exact i₂.isLt
  · exfalso
    have h1 : T.directedEdgeQuot (T.edgeCycleStep e i₁) = T.directedEdgeQuot (T.edgeCycleRep e) :=
      T.edgeCycleStep_def e i₁ ▸
        ConnectedComponent.sound (permOrbitGraph_reachable_iterate _ _ _).symm
    have h2 : T.directedEdgeQuot (T.edgeCycleStep e i₂) = T.directedEdgeQuot (T.edgeCycleRep e) :=
      T.edgeCycleStep_def e i₂ ▸
        ConnectedComponent.sound (permOrbitGraph_reachable_iterate _ _ _).symm
    rw [show T.edgeCycleStep e i₁ = (_, (T.edgeCycleStep e i₂).2.rev) from Prod.ext hσ hrev] at h1
    exact T.no_edge_fold _ _ (h2.trans h1.symm)

/-- Corollary 25: $\sum_{e \in \mathcal{T}(1)} \mathrm{val}(e) = 6n$. -/
@[simp] theorem sum_valence_eq_six_mul_numTetrahedra :
    ∑ e : T.Edge, T.valence e = 6 * T.numTetrahedra := by
  simp only [valence, edgeFiber]
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Tet × ModelEdge)))
    (t := Finset.univ) (f := T.edgeQuot) (fun x _ ↦ Finset.mem_univ (T.edgeQuot x))
  rw [Finset.card_univ, Fintype.card_prod, card_modelEdge, mul_comm] at h; exact h.symm
theorem sum_valence_eq_three_mul_numTriangles :
    ∑ e : T.Edge, T.valence e = 3 * T.numTriangles := by
  rw [T.sum_valence_eq_six_mul_numTetrahedra, T.numTriangles_eq_two_mul_numTetrahedra]; ring

/-- Lemma 26: $\sum_e \sqrt{\mathrm{val}(e)} \le \sqrt{6}(n + v)$. -/
theorem sum_sqrt_valence_le :
    ∑ e : T.Edge, Real.sqrt (T.valence e : ℝ) ≤
      Real.sqrt 6 * ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ)) := by
  have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset T.Edge) (f := fun _ ↦ (1 : ℝ))
    (g := fun e ↦ (T.valence e : ℝ)) (fun _ ↦ zero_le_one) (fun _ ↦ Nat.cast_nonneg _)
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hcs
  have hsum : (∑ x : T.Edge, (T.valence x : ℝ)) = 6 * (T.numTetrahedra : ℝ) := by
    exact_mod_cast T.sum_valence_eq_six_mul_numTetrahedra
  have hedges : (Fintype.card T.Edge : ℝ) = (T.numTetrahedra : ℝ) + (T.numVertices : ℝ) := by
    have he : (T.numEdges : ℝ) = (T.numVertices : ℝ) + (T.numTetrahedra : ℝ) := by
      exact_mod_cast T.numEdges_eq_numVertices_add_numTetrahedra
    simpa [numEdges_def, add_comm] using he
  rw [hsum, hedges, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)] at hcs
  have hnv : (0 : ℝ) ≤ (T.numTetrahedra : ℝ) + (T.numVertices : ℝ) := by positivity
  have hle : Real.sqrt (T.numTetrahedra : ℝ) ≤
      Real.sqrt ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ)) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hstep : Real.sqrt ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ)) *
        (Real.sqrt 6 * Real.sqrt (T.numTetrahedra : ℝ)) ≤
      Real.sqrt ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ)) *
        (Real.sqrt 6 * Real.sqrt ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ))) := by gcongr
  refine (hcs.trans hstep).trans_eq ?_
  rw [show Real.sqrt ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ)) *
        (Real.sqrt 6 * Real.sqrt ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ))) =
      Real.sqrt 6 * (Real.sqrt ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ)) *
        Real.sqrt ((T.numTetrahedra : ℝ) + (T.numVertices : ℝ))) by ring, Real.mul_self_sqrt hnv]

/-- Maximum edge valence $\Delta(\mathcal{T}) = \max_{e \in \mathcal{T}(1)} \mathrm{val}(e)$. -/
@[expose] def maxValence : ℕ := Finset.univ.sup T.valence
lemma maxValence_def : T.maxValence = Finset.univ.sup T.valence := rfl
theorem valence_le_maxValence (e : T.Edge) : T.valence e ≤ T.maxValence :=
  Finset.le_sup (Finset.mem_univ e)
theorem exists_valence_eq_maxValence [Nonempty T.Edge] :
    ∃ e : T.Edge, T.valence e = T.maxValence :=
  let ⟨e, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty T.valence; ⟨e, h.2.symm⟩
theorem maxValence_pos [Nonempty T.Edge] : 0 < T.maxValence :=
  let ⟨e, he⟩ := T.exists_valence_eq_maxValence; he ▸ T.valence_pos e
theorem two_le_maxValence [Nonempty Tet] : 2 ≤ T.maxValence := by
  have hn : 1 ≤ T.numTetrahedra := Fintype.card_pos
  have hsum : 6 * T.numTetrahedra ≤ T.numEdges * T.maxValence := by
    rw [← T.sum_valence_eq_six_mul_numTetrahedra]
    exact (Finset.sum_le_sum fun e _ ↦ T.valence_le_maxValence e).trans
      (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, numEdges_def])
  have hmul := Nat.mul_le_mul_right T.maxValence T.numEdges_le_three_mul_numTetrahedra; nlinarith

/-- Dual multigraph of `T` with vertices `Tet` and edge set `T.Triangle`. -/
def dualMultigraph : Multigraph Tet T.Triangle where
  ends := Quotient.lift (fun p : Tet × Fin 4 ↦ s(p.1, (T.faceGluing p).1))
    (by rintro p q (rfl | rfl); exacts [rfl, by rw [T.faceGluing_involutive, Sym2.eq_swap]])
@[simp] lemma dualMultigraph_ends_mk (p : Tet × Fin 4) :
    T.dualMultigraph.ends (T.triangleQuot p) = s(p.1, (T.faceGluing p).1) := by
  unfold dualMultigraph; rfl

@[simp] theorem dualMultigraph_degree (σ : Tet) : T.dualMultigraph.vertexDegree σ = 4 := by
  rw [Combinatorics.Multigraph.vertexDegree_def]
  have hterm : ∀ t : T.Triangle, T.dualMultigraph.edgeIncidenceCount σ t =
      (Finset.univ.filter (fun p : Tet × Fin 4 ↦ p.1 = σ ∧ T.triangleQuot p = t)).card :=
    Quotient.ind fun p ↦ by
      change T.dualMultigraph.edgeIncidenceCount σ (T.triangleQuot p) =
        (Finset.univ.filter
          (fun x : Tet × Fin 4 ↦ x.1 = σ ∧ T.triangleQuot x = T.triangleQuot p)).card
      have hlink : T.dualMultigraph.IsLink (T.triangleQuot p) p.1 (T.faceGluing p).1 :=
        T.dualMultigraph.isLink_iff.mpr (T.dualMultigraph_ends_mk p)
      rw [T.dualMultigraph.edgeIncidenceCount_of_isLink hlink σ]
      have hpair : Finset.univ.filter (fun x : Tet × Fin 4 ↦ T.triangleQuot x = T.triangleQuot p) =
          {p, T.faceGluing p} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, triangleQuot_def,
          toOrbitQuot_eq_iff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | h); exacts [Or.inl rfl,
            Or.inr (by rw [h, T.faceGluing_involutive])],
          by rintro (rfl | rfl); exacts [Or.inl rfl, Or.inr (T.faceGluing_involutive p).symm]⟩
      have hfilt : Finset.univ.filter
          (fun x : Tet × Fin 4 ↦ x.1 = σ ∧ T.triangleQuot x = T.triangleQuot p) =
          ({p, T.faceGluing p} : Finset (Tet × Fin 4)).filter (fun x ↦ x.1 = σ) := by
        rw [← hpair, Finset.filter_filter]; congr 1; ext x; exact and_comm
      rw [hfilt, Finset.filter_insert, Finset.filter_singleton]
      have hne : p ≠ T.faceGluing p := (T.faceGluing_ne p).symm
      by_cases hp1 : p.1 = σ <;> by_cases hp2 : (T.faceGluing p).1 = σ
      · subst hp1; rw [hp2]; simp [hne]
      · subst hp1; simp [hp2]
      · subst hp2; simp [hp1]
      · simp [hp1, hp2]
  rw [Finset.sum_congr rfl (fun t _ ↦ hterm t)]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun p : Tet × Fin 4 ↦ p.1 = σ))
    (t := (Finset.univ : Finset T.Triangle)) (f := T.triangleQuot) (fun _ _ ↦ Finset.mem_univ _)
  simp only [Finset.filter_filter] at hpart; rw [← hpart]
  have himg : Finset.univ.filter (fun p : Tet × Fin 4 ↦ p.1 = σ) =
      (Finset.univ : Finset (Fin 4)).image (fun f ↦ (σ, f)) := by ext ⟨τ, f⟩; simp [eq_comm]
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    Finset.card_univ, Fintype.card_fin]

theorem isRegular_dualMultigraph : Multigraph.IsRegular T.dualMultigraph 4 :=
  (Multigraph.isRegular_iff T.dualMultigraph).mpr T.dualMultigraph_degree

/-- Simple dual graph (face-pairing graph) $\Gamma(\mathcal{T})$ of `T`. -/
@[expose] def dualGraph : SimpleGraph Tet where
  Adj σ₁ σ₂ := σ₁ ≠ σ₂ ∧ ∃ (f₁ f₂ : Fin 4), T.faceGluing (σ₁, f₁) = (σ₂, f₂)
  symm := ⟨fun _ _ ⟨hne, f₁, f₂, hfg⟩ ↦ ⟨hne.symm, f₂, f₁, by rw [← hfg, T.faceGluing_involutive]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
@[simp, grind =] theorem dualGraph_adj_iff {σ₁ σ₂ : Tet} :
    T.dualGraph.Adj σ₁ σ₂ ↔ σ₁ ≠ σ₂ ∧ ∃ (f₁ f₂ : Fin 4), T.faceGluing (σ₁, f₁) = (σ₂, f₂) := Iff.rfl

@[simp] theorem dualMultigraph_toSimpleGraph : T.dualMultigraph.toSimpleGraph = T.dualGraph := by
  ext σ₁ σ₂; simp only [Combinatorics.Multigraph.toSimpleGraph_adj,
    Combinatorics.Multigraph.adj_iff, dualGraph_adj_iff, and_congr_right_iff]
  refine fun _ ↦ ⟨?_, fun ⟨f₁, f₂, hfg⟩ ↦
    ⟨T.triangleQuot (σ₁, f₁), by rw [T.dualMultigraph_ends_mk, hfg]⟩⟩
  rintro ⟨t, ht⟩; refine Quotient.inductionOn t (fun ⟨τ, f⟩ ht' ↦ ?_) ht
  change T.dualMultigraph.ends (T.triangleQuot (τ, f)) = _ at ht'
  rw [T.dualMultigraph_ends_mk] at ht'
  rcases Sym2.eq_iff.mp ht' with ⟨rfl, h2⟩ | ⟨h1, h2⟩
  · exact ⟨f, (T.faceGluing (τ, f)).2, by rw [← h2]⟩
  · subst h2; exact ⟨(T.faceGluing (τ, f)).2, f, by rw [← h1, Prod.eta, T.faceGluing_involutive]⟩

theorem eq_or_dualGraph_adj_of_faceGluing {σ₁ σ₂ : Tet} {f₁ f₂ : Fin 4}
    (h : T.faceGluing (σ₁, f₁) = (σ₂, f₂)) : σ₁ = σ₂ ∨ T.dualGraph.Adj σ₁ σ₂ :=
  if hEq : σ₁ = σ₂ then Or.inl hEq else Or.inr ⟨hEq, f₁, f₂, h⟩

theorem eq_or_dualGraph_adj_edgeCycleStep (e : T.Edge) (i j : Fin (T.valence e))
    (hj : j.val = (i.val + 1) % T.valence e) :
    (T.edgeCycleStep e i).1 = (T.edgeCycleStep e j).1 ∨
      T.dualGraph.Adj (T.edgeCycleStep e i).1 (T.edgeCycleStep e j).1 := by
  rw [T.edgeCycleStep_succ_mod e i j hj]
  exact T.eq_or_dualGraph_adj_of_faceGluing (Prod.eta _).symm

/-- Treewidth $\mathrm{tw}(\mathcal{T}) = \mathrm{tw}(\Gamma(\mathcal{T}))$ of a triangulation. -/
@[expose] noncomputable def treewidth : ℕ := T.dualGraph.treewidth
lemma treewidth_def : T.treewidth = T.dualGraph.treewidth := rfl
theorem dualMultigraph_treewidth : Multigraph.treewidth T.dualMultigraph = T.treewidth := by
  rw [Multigraph.treewidth_eq_toSimpleGraph, T.dualMultigraph_toSimpleGraph, treewidth_def]

theorem maxValence_le_six_of_treewidth_eq_zero (htw : T.treewidth = 0) : T.maxValence ≤ 6 := by
  have hbot : T.dualGraph = ⊥ := SimpleGraph.treewidth_eq_zero_iff.mp htw
  have hsame : ∀ {x y : Tet × ModelEdge}, T.edgeGraph.Reachable x y → x.1 = y.1 := by
    rintro x y ⟨p⟩; induction p with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      refine (by_contra fun hne ↦ ?_ : a.1 = b.1).trans ih
      rcases T.edgeGraph_adj_iff.mp hadj with ⟨_, f, _, hσ, _⟩
      have hadj' : T.dualGraph.Adj a.1 b.1 := ⟨hne, f, _, by rw [← hσ, Prod.eta]⟩
      rw [hbot] at hadj'; exact hadj'
  refine Finset.sup_le fun e _ ↦ ?_
  obtain ⟨⟨σ₀, m₀⟩, rfl⟩ := T.edgeQuot_surjective e
  have hinj : Set.InjOn Prod.snd (T.edgeFiber (T.edgeQuot (σ₀, m₀)) : Set (Tet × ModelEdge)) :=
    fun x hx y hy hs ↦ Prod.ext
      ((hsame (ConnectedComponent.exact (T.mem_edgeFiber_iff.mp hx))).trans
        (hsame (ConnectedComponent.exact (T.mem_edgeFiber_iff.mp hy))).symm) hs
  exact (Finset.card_image_of_injOn hinj).symm.le.trans
    ((Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, card_modelEdge]))

end Triangulation3D

/-- Bundled closed, orientable 3-manifold triangulation packaging `Tet : Type`. -/
structure BundledTriangulation3D : Type 1 where
  /-- Finite tetrahedron index type. -/
  Tet : Type
  /-- Finiteness of `Tet`. -/
  [instFintypeTet : Fintype Tet]
  /-- Decidable equality on `Tet`. -/
  [instDecidableEqTet : DecidableEq Tet]
  /-- Underlying 3-manifold triangulation on `Tet`. -/
  tri : Triangulation3D Tet
instance BundledTriangulation3D.instFintypeTet' (B : BundledTriangulation3D) : Fintype B.Tet :=
  B.instFintypeTet
instance BundledTriangulation3D.instDecidableEqTet' (B : BundledTriangulation3D) :
    DecidableEq B.Tet := B.instDecidableEqTet

namespace BundledTriangulation3D
/-- Number of tetrahedra of a bundled triangulation. -/
@[expose] def numTetrahedra (B : BundledTriangulation3D) : ℕ := B.tri.numTetrahedra
/-- Number of vertices of a bundled triangulation. -/
@[expose] def numVertices (B : BundledTriangulation3D) : ℕ := B.tri.numVertices
/-- Number of edges of a bundled triangulation. -/
@[expose] def numEdges (B : BundledTriangulation3D) : ℕ := B.tri.numEdges
/-- Number of triangles of a bundled triangulation. -/
@[expose] def numTriangles (B : BundledTriangulation3D) : ℕ := B.tri.numTriangles
/-- Maximum edge valence of a bundled triangulation. -/
@[expose] def maxValence (B : BundledTriangulation3D) : ℕ := B.tri.maxValence
/-- Treewidth of a bundled triangulation. -/
@[expose] noncomputable def treewidth (B : BundledTriangulation3D) : ℕ := B.tri.treewidth
end BundledTriangulation3D

/-! ### 3. Concrete Closed Orientable $S^3$ Triangulations -/

section Examples

private lemma maxValence_eq_of_orbitLen {n : ℕ} (T : Triangulation3D (Fin n)) (K M : ℕ)
    (hper : ∀ y : Fin n × DirectedModelEdge,
      (T.nextDirectedEdge^[orbitLen K T.nextDirectedEdge y]) y = y)
    (hle : ∀ y : Fin n × DirectedModelEdge, orbitLen K T.nextDirectedEdge y ≤ M)
    (hattain : ∃ y : Fin n × DirectedModelEdge, orbitLen K T.nextDirectedEdge y = M) :
    T.maxValence = M := by
  have hmp : ∀ y, Function.minimalPeriod T.nextDirectedEdge y = orbitLen K T.nextDirectedEdge y :=
    fun y ↦ minimalPeriod_eq_orbitLen T.nextDirectedEdge K y (hper y)
  refine le_antisymm (Finset.sup_le fun e _ ↦ ?_) ?_
  · obtain ⟨⟨σ, m⟩, rfl⟩ := T.edgeQuot_surjective e
    rw [← toModelEdge_modelEdgeToDirected m,
      ← T.minimalPeriod_nextDirectedEdge (σ, modelEdgeToDirected m), hmp]; exact hle _
  · obtain ⟨y, hy⟩ := hattain
    exact (hy.symm.trans (hmp y).symm).le.trans
      ((T.minimalPeriod_nextDirectedEdge y).le.trans (T.valence_le_maxValence _))

private abbrev triOrbitRep {n : ℕ} (K : ℕ) (fg : Fin n × Fin 4 ≃ Fin n × Fin 4)
    (hfg : Function.Involutive fg) (gp : Fin n × Fin 4 → Equiv.Perm (Fin 4))
    (hgp_f : ∀ p, gp p p.2 = (fg p).2) (hgp_s : ∀ p, gp (fg p) = (gp p).symm)
    (hgp_sgn : ∀ p, Equiv.Perm.sign (gp p) = -1) :=
  orbitRep K (triNextDirectedEdge fg hfg gp hgp_f hgp_s hgp_sgn)

private def mkTriangulationOfEquiv {n v K : ℕ}
    (fg : Fin n × Fin 4 ≃ Fin n × Fin 4) (hfg : Function.Involutive fg) (hne : ∀ p, fg p ≠ p)
    (gp : Fin n × Fin 4 → Equiv.Perm (Fin 4)) (hgp_f : ∀ p, gp p p.2 = (fg p).2)
    (hgp_s : ∀ p, gp (fg p) = (gp p).symm) (hgp_sgn : ∀ p, Equiv.Perm.sign (gp p) = -1)
    (cV : Fin n × Fin 4 → Fin v)
    (eV : (triVertexGraph fg hfg gp hgp_f hgp_s).ConnectedComponent ≃ Fin v)
    (heV : ∀ x, eV ((triVertexGraph fg hfg gp hgp_f hgp_s).connectedComponentMk x) = cV x)
    (hoR_idem : ∀ y, triOrbitRep K fg hfg gp hgp_f hgp_s hgp_sgn
      (triOrbitRep K fg hfg gp hgp_f hgp_s hgp_sgn y) =
      triOrbitRep K fg hfg gp hgp_f hgp_s hgp_sgn y)
    (hoR_next : ∀ y, triOrbitRep K fg hfg gp hgp_f hgp_s hgp_sgn
      (triNextDirectedEdge fg hfg gp hgp_f hgp_s hgp_sgn y) =
      triOrbitRep K fg hfg gp hgp_f hgp_s hgp_sgn y)
    (hoR_reach : ∀ y, reachesIn (triNextDirectedEdge fg hfg gp hgp_f hgp_s hgp_sgn) K y
      (triOrbitRep K fg hfg gp hgp_f hgp_s hgp_sgn y) = true)
    (hnofold : ∀ (σ : Fin n) (d : DirectedModelEdge),
      triOrbitRep K fg hfg gp hgp_f hgp_s hgp_sgn (σ, d) ≠
        triOrbitRep K fg hfg gp hgp_f hgp_s hgp_sgn (σ, d.rev))
    (heuler : ∀ q : Fin v, 2 * (Finset.univ.filter (fun y : Fin n × DirectedModelEdge ↦
        triOrbitRep K fg hfg gp hgp_f hgp_s hgp_sgn y = y ∧ cV (y.1, y.2.src) = q)).card =
      (Finset.univ.filter (fun x : Fin n × Fin 4 ↦ cV x = q)).card + 4) :
    Triangulation3D (Fin n) where
  faceGluing := fg
  faceGluing_involutive := hfg
  faceGluing_ne := hne
  gluingPerm := gp
  gluingPerm_face := hgp_f
  gluingPerm_symm := hgp_s
  gluingPerm_sign := hgp_sgn
  no_edge_fold σ d h := hnofold σ d (congrArg Subtype.val
    (congrArg (orbitRepEquiv K _ hoR_idem hoR_next hoR_reach) h))
  link_euler a := by
    let eDE := orbitRepEquiv K _ hoR_idem hoR_next hoR_reach
    have hmk : ∀ z : {y // triOrbitRep K fg hfg gp hgp_f hgp_s hgp_sgn y = y},
        triDirectedEdgeSrcVertex fg hfg gp hgp_f hgp_s hgp_sgn (eDE.symm z) =
          (triVertexGraph fg hfg gp hgp_f hgp_s).connectedComponentMk (z.1.1, z.1.2.src) :=
      fun _ ↦ by unfold triDirectedEdgeSrcVertex; rfl
    have h1 : {dc | triDirectedEdgeSrcVertex fg hfg gp hgp_f hgp_s hgp_sgn dc = a}.ncard =
        (Finset.univ.filter (fun y : Fin n × DirectedModelEdge ↦
          triOrbitRep K fg hfg gp hgp_f hgp_s hgp_sgn y = y ∧ cV (y.1, y.2.src) = eV a)).card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun dc _ ↦ (eDE dc).1) (fun dc hdc ↦ ?_)
        (fun _ _ _ _ h ↦ eDE.injective (Subtype.ext h)) (fun y hy ↦ ?_)
      · have hsrc : triDirectedEdgeSrcVertex fg hfg gp hgp_f hgp_s hgp_sgn (eDE.symm (eDE dc)) =
            a := by simpa using hdc
        rw [hmk] at hsrc
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eDE dc).2,
          (heV _).symm.trans (congrArg eV hsrc)⟩)
      · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hy) with ⟨_, ho, hq⟩
        exact ⟨eDE.symm ⟨y, ho⟩, (hmk ⟨y, ho⟩).trans (eV.injective ((heV _).trans hq)), by simp⟩
    have h2 : a.supp.ncard = (Finset.univ.filter (fun x : Fin n × Fin 4 ↦ cV x = eV a)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext x
      simp only [ConnectedComponent.mem_supp_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun h ↦ (heV x).symm.trans (congrArg eV h), fun h ↦ eV.injective ((heV x).trans h)⟩
    rw [h1, h2, heuler (eV a)]

private lemma counts_of_equivV {n f e v K M : ℕ} (T : Triangulation3D (Fin n))
    (eV : T.Vertex ≃ Fin v) (hf : 2 * n = f) (he : v + n = e)
    (hper : ∀ y, (T.nextDirectedEdge^[orbitLen K T.nextDirectedEdge y]) y = y)
    (hle : ∀ y, orbitLen K T.nextDirectedEdge y ≤ M)
    (hattain : ∃ y, orbitLen K T.nextDirectedEdge y = M) :
    T.numTetrahedra = n ∧ T.numTriangles = f ∧ T.numEdges = e ∧ T.numVertices = v ∧
      T.maxValence = M := by
  have hv : T.numVertices = v := (Fintype.card_congr eV).trans (Fintype.card_fin v)
  refine ⟨Fintype.card_fin n, T.numTriangles_eq_two_mul_numTetrahedra.trans
      ((congrArg (2 * ·) (Fintype.card_fin n)).trans hf),
    T.numEdges_eq_numVertices_add_numTetrahedra.trans (by rw [hv, Triangulation3D.numTetrahedra_def,
      Fintype.card_fin, he]), hv, maxValence_eq_of_orbitLen T K M hper hle hattain⟩

/-! #### 3.1 One-Tetrahedron $S^3$ (`n = 1, v = 1, e = 2, Δ = 5, tw = 0`) -/

private def oneTetFaceEquiv : Fin 1 × Fin 4 ≃ Fin 1 × Fin 4 :=
  let f : Fin 1 × Fin 4 → Fin 1 × Fin 4 := fun p ↦
    (p.1, match p.2 with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0)
  ⟨f, f, by decide, by decide⟩
private lemma oneTet_fg_inv : Function.Involutive oneTetFaceEquiv := oneTetFaceEquiv.left_inv
private def cyc0123 : Equiv.Perm (Fin 4) :=
  ⟨fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0, fun | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2,
    by decide, by decide⟩
private def oneTetGluingPerm (p : Fin 1 × Fin 4) : Equiv.Perm (Fin 4) :=
  match p.2 with | 3 => cyc0123 | 0 => cyc0123.symm | _ => Equiv.swap 1 2
private lemma oneTet_gp_f : ∀ p, oneTetGluingPerm p p.2 = (oneTetFaceEquiv p).2 := by decide
private lemma oneTet_gp_s :
    ∀ p, oneTetGluingPerm (oneTetFaceEquiv p) = (oneTetGluingPerm p).symm := by decide
private lemma oneTet_gp_sgn : ∀ p, Equiv.Perm.sign (oneTetGluingPerm p) = -1 := by decide
private def oneTetEquivV :
    (triVertexGraph oneTetFaceEquiv oneTet_fg_inv oneTetGluingPerm
      oneTet_gp_f oneTet_gp_s).ConnectedComponent ≃ Fin 1 :=
  connectedComponentEquivOfReaches _ (fun _ ↦ 0) (fun _ ↦ (0, 0))
    (fun x ↦ if x = (0, 0) then x else (0, x.2 - 1)) 3
    (fun _ _ _ ↦ rfl) (fun q ↦ Subsingleton.elim _ q) (by decide) (by decide)

/-- Classical 1-tetrahedron closed orientable triangulation of $S^3$
($\Delta = 5, \mathrm{tw} = 0$). -/
def oneTetTriangulation : Triangulation3D (Fin 1) :=
  mkTriangulationOfEquiv (K := 5) oneTetFaceEquiv oneTet_fg_inv (by decide)
    oneTetGluingPerm oneTet_gp_f oneTet_gp_s oneTet_gp_sgn (fun _ ↦ 0) oneTetEquivV (fun _ ↦ rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)

@[simp] theorem oneTetTriangulation_counts :
    oneTetTriangulation.numTetrahedra = 1 ∧ oneTetTriangulation.numTriangles = 2 ∧
      oneTetTriangulation.numEdges = 2 ∧ oneTetTriangulation.numVertices = 1 ∧
      oneTetTriangulation.maxValence = 5 :=
  counts_of_equivV oneTetTriangulation oneTetEquivV rfl rfl (K := 5)
    (by decide) (by decide) ⟨(0, ⟨0, 1, by decide⟩), by decide⟩

@[simp] theorem oneTetTriangulation_treewidth : oneTetTriangulation.treewidth = 0 := by
  have hbot : oneTetTriangulation.dualGraph = (⊥ : SimpleGraph (Fin 1)) := by
    ext u v; fin_cases u; fin_cases v; simp
  rw [Triangulation3D.treewidth_def, hbot, SimpleGraph.treewidth_bot]

/-! #### 3.2 Two-Tetrahedron $S^3$ (`n = 2, v = 4, e = 6, Δ = 2, tw = 1`) -/

private def twoTetFaceEquiv : Fin 2 × Fin 4 ≃ Fin 2 × Fin 4 :=
  ⟨fun p ↦ (1 - p.1, Equiv.swap 0 1 p.2), fun p ↦ (1 - p.1, Equiv.swap 0 1 p.2),
    by decide, by decide⟩
private lemma twoTet_fg_inv : Function.Involutive twoTetFaceEquiv := twoTetFaceEquiv.left_inv
private def twoTetGluingPerm (_ : Fin 2 × Fin 4) : Equiv.Perm (Fin 4) := Equiv.swap 0 1
private lemma twoTet_gp_f : ∀ p, twoTetGluingPerm p p.2 = (twoTetFaceEquiv p).2 := by decide
private lemma twoTet_gp_s :
    ∀ p, twoTetGluingPerm (twoTetFaceEquiv p) = (twoTetGluingPerm p).symm := by decide
private lemma twoTet_gp_sgn : ∀ p, Equiv.Perm.sign (twoTetGluingPerm p) = -1 := by decide
private def twoTetCV (x : Fin 2 × Fin 4) : Fin 4 := if x.1 = 0 then x.2 else Equiv.swap 0 1 x.2
private def twoTetEquivV :
    (triVertexGraph twoTetFaceEquiv twoTet_fg_inv twoTetGluingPerm
      twoTet_gp_f twoTet_gp_s).ConnectedComponent ≃ Fin 4 :=
  connectedComponentEquivOfReaches _ twoTetCV (fun q ↦ (0, q))
    (fun x ↦ if x.1 = 0 then x else (0, Equiv.swap 0 1 x.2)) 1
    (by rintro x ⟨σ₂, v₂⟩ hadj; rcases triVertexGraph_adj_iff.mp hadj with ⟨_, f, hfx, hσ, hv⟩
        subst hσ; subst hv; revert x f hfx; decide)
    (by decide) (by decide) (by decide)

/-- Double-tetrahedron closed orientable triangulation of $S^3$ ($\Delta = 2, \mathrm{tw} = 1$). -/
def twoTetTriangulation : Triangulation3D (Fin 2) :=
  mkTriangulationOfEquiv (K := 2) twoTetFaceEquiv twoTet_fg_inv (by decide)
    twoTetGluingPerm twoTet_gp_f twoTet_gp_s twoTet_gp_sgn twoTetCV twoTetEquivV (fun _ ↦ rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)

@[simp] theorem twoTetTriangulation_counts :
    twoTetTriangulation.numTetrahedra = 2 ∧ twoTetTriangulation.numTriangles = 4 ∧
      twoTetTriangulation.numEdges = 6 ∧ twoTetTriangulation.numVertices = 4 ∧
      twoTetTriangulation.maxValence = 2 :=
  counts_of_equivV twoTetTriangulation twoTetEquivV rfl rfl (K := 2)
    (by decide) (by decide) ⟨(0, ⟨0, 1, by decide⟩), by decide⟩

theorem twoTetTriangulation_dualGraph_adj : twoTetTriangulation.dualGraph.Adj 0 1 :=
  ⟨by decide, 0, 1, by decide⟩

@[simp] theorem twoTetTriangulation_treewidth : twoTetTriangulation.treewidth = 1 := by
  have htop : twoTetTriangulation.dualGraph = (⊤ : SimpleGraph (Fin 2)) := by
    ext u v; fin_cases u <;> fin_cases v
    exacts [by simp, ⟨fun _ ↦ by decide, fun _ ↦ twoTetTriangulation_dualGraph_adj⟩,
      ⟨fun _ ↦ by decide, fun _ ↦ twoTetTriangulation_dualGraph_adj.symm⟩, by simp]
  rw [Triangulation3D.treewidth_def, htop, SimpleGraph.treewidth_completeGraph_fin]

/-! #### 3.3 Ten-Tetrahedron High-Valence $S^3$ (`n = 10, v = 8, e = 18, Δ = 10 > 9`) -/

private def tenTetFaceFun (p : Fin 10 × Fin 4) : Fin 10 × Fin 4 :=
  if p.2 = 0 then (⟨9 - p.1.val, by omega⟩, 0)
  else if p.2 = 1 then (⟨9 - p.1.val, by omega⟩, 1)
  else if p.2 = 2 then (⟨(p.1.val + 1) % 10, by omega⟩, 3)
  else (⟨(p.1.val + 9) % 10, by omega⟩, 2)

private def tenTetFaceEquiv : Fin 10 × Fin 4 ≃ Fin 10 × Fin 4 :=
  ⟨tenTetFaceFun, tenTetFaceFun,
    by rintro ⟨i, f⟩; fin_cases i <;> revert f <;> decide,
    by rintro ⟨i, f⟩; fin_cases i <;> revert f <;> decide⟩
private lemma tenTet_fg_inv : Function.Involutive tenTetFaceEquiv := tenTetFaceEquiv.left_inv
private def tenTetGluingPerm (_ : Fin 10 × Fin 4) : Equiv.Perm (Fin 4) := Equiv.swap 2 3
private lemma tenTet_gp_f : ∀ p, tenTetGluingPerm p p.2 = (tenTetFaceEquiv p).2 := by
  rintro ⟨i, f⟩; fin_cases i <;> revert f <;> decide
private lemma tenTet_gp_s :
    ∀ p, tenTetGluingPerm (tenTetFaceEquiv p) = (tenTetGluingPerm p).symm := by
  rintro ⟨i, f⟩; fin_cases i <;> revert f <;> decide
private lemma tenTet_gp_sgn : ∀ p, Equiv.Perm.sign (tenTetGluingPerm p) = -1 := by
  rintro ⟨i, f⟩; fin_cases i <;> revert f <;> decide

private def tenTetCV (x : Fin 10 × Fin 4) : Fin 8 :=
  if x.2 = 0 then 0 else if x.2 = 1 then 1
  else let i' := if x.2 = 2 then x.1.val else (x.1.val + 1) % 10
       ⟨min i' ((10 - i') % 10) + 2, by omega⟩
private def tenTetRepV (q : Fin 8) : Fin 10 × Fin 4 :=
  if q.val = 0 then (0, 0) else if q.val = 1 then (0, 1) else (⟨q.val - 2, by omega⟩, 2)
private def tenTetStepV (x : Fin 10 × Fin 4) : Fin 10 × Fin 4 :=
  if x = tenTetRepV (tenTetCV x) then x
  else if x.2 = 0 then (⟨(x.1.val + 9) % 10, by omega⟩, 0)
  else if x.2 = 1 then (⟨(x.1.val + 9) % 10, by omega⟩, 1)
  else if x.2 = 3 then (⟨(x.1.val + 1) % 10, by omega⟩, 2)
  else (⟨9 - x.1.val, by omega⟩, 3)

private def tenTetEquivV :
    (triVertexGraph tenTetFaceEquiv tenTet_fg_inv tenTetGluingPerm
      tenTet_gp_f tenTet_gp_s).ConnectedComponent ≃ Fin 8 :=
  connectedComponentEquivOfReaches _ tenTetCV tenTetRepV tenTetStepV 9
    (by rintro ⟨σ₁, v₁⟩ ⟨σ₂, v₂⟩ hadj
        rcases triVertexGraph_adj_iff.mp hadj with ⟨_, f, hfx, hσ, hv⟩
        subst hσ; subst hv; fin_cases σ₁ <;> revert v₁ f hfx <;> decide)
    (by decide) (by rintro ⟨σ, v⟩; fin_cases σ <;> revert v <;> decide)
    (by rintro ⟨σ, v⟩; fin_cases σ <;> revert v <;> decide)

private abbrev tenTetNext : Fin 10 × DirectedModelEdge ≃ Fin 10 × DirectedModelEdge :=
  triNextDirectedEdge tenTetFaceEquiv tenTet_fg_inv tenTetGluingPerm
    tenTet_gp_f tenTet_gp_s tenTet_gp_sgn
private def tenTetIsRep (y : Fin 10 × DirectedModelEdge) : Bool :=
  y.1.val == 0 || (y.1.val ≤ 4 && (y.2.src == 3 || y.2.dst == 3))
private lemma tenTet_orbitRep_isRep (y : Fin 10 × DirectedModelEdge) :
    tenTetIsRep (orbitRep 10 tenTetNext y) = true := by
  rcases y with ⟨σ, d⟩; fin_cases σ <;> revert d <;> decide
private lemma tenTet_orbitRep_of_isRep {y : Fin 10 × DirectedModelEdge}
    (hy : tenTetIsRep y = true) : orbitRep 10 tenTetNext y = y := by
  revert hy; rcases y with ⟨σ, d⟩; fin_cases σ <;> revert d <;> decide
private lemma tenTet_orbitRep_eq_self_iff (y : Fin 10 × DirectedModelEdge) :
    orbitRep 10 tenTetNext y = y ↔ tenTetIsRep y = true :=
  ⟨fun h ↦ h ▸ tenTet_orbitRep_isRep y, tenTet_orbitRep_of_isRep⟩

/-- Closed orientable 10-tetrahedron triangulation of $S^3$ with $\Delta = 10 > 9$. -/
def tenTetHighValenceS3 : Triangulation3D (Fin 10) :=
  mkTriangulationOfEquiv (K := 10) tenTetFaceEquiv tenTet_fg_inv
    (by rintro ⟨σ, f⟩; fin_cases σ <;> revert f <;> decide)
    tenTetGluingPerm tenTet_gp_f tenTet_gp_s tenTet_gp_sgn tenTetCV tenTetEquivV (fun _ ↦ rfl)
    (fun y ↦ tenTet_orbitRep_of_isRep (tenTet_orbitRep_isRep y))
    (by rintro ⟨σ, d⟩; fin_cases σ <;> revert d <;> decide)
    (by rintro ⟨σ, d⟩; fin_cases σ <;> revert d <;> decide)
    (by intro σ d; fin_cases σ <;> revert d <;> decide)
    (by
      have hcard : ∀ q : Fin 8,
          (Finset.univ.filter (fun y : Fin 10 × DirectedModelEdge ↦
            orbitRep 10 tenTetNext y = y ∧ tenTetCV (y.1, y.2.src) = q)).card =
          ∑ σ : Fin 10, (Finset.univ.filter (fun d : DirectedModelEdge ↦
            tenTetIsRep (σ, d) = true ∧ tenTetCV (σ, d.src) = q)).card := fun q ↦ by
        simp_rw [tenTet_orbitRep_eq_self_iff]
        rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
        simp_rw [Finset.card_filter]
      intro q; rw [hcard q]; fin_cases q <;> decide)

@[simp] theorem tenTetHighValenceS3_counts :
    tenTetHighValenceS3.numTetrahedra = 10 ∧ tenTetHighValenceS3.numTriangles = 20 ∧
      tenTetHighValenceS3.numEdges = 18 ∧ tenTetHighValenceS3.numVertices = 8 ∧
      tenTetHighValenceS3.maxValence = 10 :=
  counts_of_equivV tenTetHighValenceS3 tenTetEquivV rfl rfl (K := 10)
    (by rintro ⟨σ, d⟩; fin_cases σ <;> revert d <;> decide)
    (by rintro ⟨σ, d⟩; fin_cases σ <;> revert d <;> decide)
    ⟨(0, ⟨0, 1, by decide⟩), by decide⟩

end Examples

end Papers.arxiv_2512_05779
