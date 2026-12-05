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

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Papers.arxiv_2512_05779.KuperbergGraph
public import Papers.arxiv_2512_05779.TensorNetwork

/-!
# Kuperberg Tensor Network Construction, Cyclic Diagrams, and Congestion Bounds

This module formalizes the closed tensor network construction $\mathcal{K}(\vec{\mathcal{D}})$
of Section 5 (`tensor.tex`, lines 104–225) and Appendix E (`app-kuperberg.tex`) of Kristóf Huszár
and Clément Maria, *On Sparse Representations of 3-Manifolds* (`arXiv:2512.05779v2`), under standard
Lean axioms:

1. **`CyclicOrientedHeegaardDiagram`**: extends `OrientedHeegaardDiagram` with cyclic traversal
   permutations `alphaNext` and `betaNext` along the oriented $\alpha$- and $\beta$-curves.
2. **Canonical instances**:
   - `CyclicOrientedHeegaardDiagram.ofRegionSystem`: from any `TauCeti.HeegaardRegionSystem`.
   - `Triangulation3D.inducedCyclicOrientedHeegaardDiagram`: from any closed orientable
     3-manifold triangulation `T : Triangulation3D Tet`, using exact cyclic edge-star and
     triangle-boundary bijections (`T.alphaCrossingEquiv`, `T.betaCrossingEquiv`).
3. **Kuperberg's closed tensor network `D.kuperbergTensorNetwork 𝔽 H`**:
   wires $\mathsf{M}$-coupons (`bilinearMapTensor (LinearMap.mul 𝔽 H)`), $\mathsf{\Delta}$-coupons
   (`comulTensor (Coalgebra.comul)`), and interposed $\mathsf{S}$-coupons
   (`linearMapTensor (HopfAlgebra.antipode 𝔽)`) along `alphaNext`, `betaNext`, and crossing wires,
   and establishes `networkGraph ≤ kuperbergFullGraph`, `wireMultiplicity ≤ 2`, `maxDegree ≤ 3`,
   `treewidth ≤ 2 * tw(D) + 1`, `wireCongestion ≤ 9 * (tw(D) + 1)`, and the triangulation bounds
   `|Coupon| ≤ 18n`, `tw ≤ 24t + 23`, and `wireCongestion ≤ 108(t + 1)`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_05779

/-! ### 1. Cyclic Oriented Heegaard Diagrams -/

/-- A cyclic oriented Heegaard diagram $\vec{\mathcal{D}}$, extending `OrientedHeegaardDiagram`
with cyclic successor permutations `alphaNext` and `betaNext` along the oriented $\alpha$- and
$\beta$-curves (`tensor.tex`, lines 118–119). -/
@[ext]
structure CyclicOrientedHeegaardDiagram (Crossing AlphaCurve BetaCurve : Type*)
    [Fintype Crossing] [DecidableEq Crossing]
    [Fintype AlphaCurve] [DecidableEq AlphaCurve]
    [Fintype BetaCurve] [DecidableEq BetaCurve]
    extends OrientedHeegaardDiagram Crossing AlphaCurve BetaCurve where
  /-- Cyclic successor permutation along the oriented $\alpha$-curves. -/
  alphaNext : Equiv.Perm Crossing
  /-- Cyclic successor permutation along the oriented $\beta$-curves. -/
  betaNext : Equiv.Perm Crossing
  /-- Stepping along an $\alpha$-curve stays on the same $\alpha$-curve. -/
  alphaNext_same_curve : ∀ c : Crossing, alphaOf (alphaNext c) = alphaOf c
  /-- Stepping along a $\beta$-curve stays on the same $\beta$-curve. -/
  betaNext_same_curve : ∀ c : Crossing, betaOf (betaNext c) = betaOf c
  /-- Every non-trivial $\alpha$-step is an edge of `alphaGraph`. -/
  alphaNext_adj : ∀ ⦃c : Crossing⦄, c ≠ alphaNext c → alphaGraph.Adj c (alphaNext c)
  /-- Every non-trivial $\beta$-step is an edge of `betaGraph`. -/
  betaNext_adj : ∀ ⦃c : Crossing⦄, c ≠ betaNext c → betaGraph.Adj c (betaNext c)

namespace CyclicOrientedHeegaardDiagram

variable {Crossing AlphaCurve BetaCurve : Type*}
  [Fintype Crossing] [DecidableEq Crossing]
  [Fintype AlphaCurve] [DecidableEq AlphaCurve]
  [Fintype BetaCurve] [DecidableEq BetaCurve]
  (D : CyclicOrientedHeegaardDiagram Crossing AlphaCurve BetaCurve)

@[simp]
theorem alphaNext_symm_same_curve (c : Crossing) :
    D.alphaOf (D.alphaNext.symm c) = D.alphaOf c := by
  have h := D.alphaNext_same_curve (D.alphaNext.symm c)
  simpa using h.symm

@[simp]
theorem betaNext_symm_same_curve (c : Crossing) :
    D.betaOf (D.betaNext.symm c) = D.betaOf c := by
  have h := D.betaNext_same_curve (D.betaNext.symm c)
  simpa using h.symm

theorem alphaNext_symm_adj {c : Crossing} (h : c ≠ D.alphaNext.symm c) :
    D.alphaGraph.Adj c (D.alphaNext.symm c) := by
  have h' : D.alphaNext.symm c ≠ D.alphaNext (D.alphaNext.symm c) := by
    simpa using h.symm
  have hadj := D.alphaNext_adj h'
  simpa using hadj.symm

theorem betaNext_symm_adj {c : Crossing} (h : c ≠ D.betaNext.symm c) :
    D.betaGraph.Adj c (D.betaNext.symm c) := by
  have h' : D.betaNext.symm c ≠ D.betaNext (D.betaNext.symm c) := by
    simpa using h.symm
  have hadj := D.betaNext_adj h'
  simpa using hadj.symm

/-- Canonical `CyclicOrientedHeegaardDiagram` induced by a `TauCeti.HeegaardRegionSystem`. -/
@[expose] def ofRegionSystem {n : ℕ} {Point Region Basepoint : Type*}
    [Fintype Point] [DecidableEq Point]
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
    (signs : Point → Bool) :
    CyclicOrientedHeegaardDiagram Point (Fin n) (Fin n) where
  toOrientedHeegaardDiagram := OrientedHeegaardDiagram.ofRegionSystem H signs
  alphaNext := H.alphaNext
  betaNext := H.betaNext
  alphaNext_same_curve := H.alpha_alphaNext
  betaNext_same_curve := H.beta_betaNext
  alphaNext_adj _ hne := regionSystemAlphaGraph_adj_iff.mpr ⟨hne, Or.inl rfl⟩
  betaNext_adj _ hne := regionSystemBetaGraph_adj_iff.mpr ⟨hne, Or.inl rfl⟩

@[simp]
lemma toOrientedHeegaardDiagram_ofRegionSystem {n : ℕ} {Point Region Basepoint : Type*}
    [Fintype Point] [DecidableEq Point]
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) (signs : Point → Bool) :
    (ofRegionSystem H signs).toOrientedHeegaardDiagram =
      OrientedHeegaardDiagram.ofRegionSystem H signs := rfl

lemma toHeegaardDiagram_ofRegionSystem {n : ℕ} {Point Region Basepoint : Type*}
    [Fintype Point] [DecidableEq Point]
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) (signs : Point → Bool) :
    (ofRegionSystem H signs).toHeegaardDiagram = HeegaardDiagram.ofRegionSystem H := rfl

@[simp]
lemma alphaNext_ofRegionSystem {n : ℕ} {Point Region Basepoint : Type*}
    [Fintype Point] [DecidableEq Point]
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) (signs : Point → Bool) :
    (ofRegionSystem H signs).alphaNext = H.alphaNext := rfl

@[simp]
lemma betaNext_ofRegionSystem {n : ℕ} {Point Region Basepoint : Type*}
    [Fintype Point] [DecidableEq Point]
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) (signs : Point → Bool) :
    (ofRegionSystem H signs).betaNext = H.betaNext := rfl

end CyclicOrientedHeegaardDiagram

/-! ### 2. Induced Cyclic Oriented Heegaard Diagram of a 3-Manifold Triangulation -/

/-- Incoming right-hand flag `(f_in, f_out)` of a directed model edge `d`. -/
@[expose] def flagIn (d : DirectedModelEdge) : TetFlag :=
  ⟨(rightHandInFace d.src d.dst d.src_ne_dst, rightHandOutFace d.src d.dst d.src_ne_dst),
    rightHandInFace_ne_rightHandOutFace d.src d.dst d.src_ne_dst⟩

/-- Outgoing right-hand flag `(f_out, f_in)` of a directed model edge `d`. -/
@[expose] def flagOut (d : DirectedModelEdge) : TetFlag :=
  (flagIn d).edgeFlip

@[simp]
lemma flagIn_face (d : DirectedModelEdge) :
    (flagIn d).face = rightHandInFace d.src d.dst d.src_ne_dst := rfl

@[simp]
lemma flagIn_opp (d : DirectedModelEdge) :
    (flagIn d).opp = rightHandOutFace d.src d.dst d.src_ne_dst := rfl

@[simp]
lemma flagOut_face (d : DirectedModelEdge) :
    (flagOut d).face = rightHandOutFace d.src d.dst d.src_ne_dst := rfl

@[simp]
lemma flagOut_opp (d : DirectedModelEdge) :
    (flagOut d).opp = rightHandInFace d.src d.dst d.src_ne_dst := rfl

@[simp]
lemma toModelEdge_flagIn (d : DirectedModelEdge) :
    (flagIn d).toModelEdge = d.toModelEdge := by
  revert d; decide

@[simp]
lemma toModelEdge_flagOut (d : DirectedModelEdge) :
    (flagOut d).toModelEdge = d.toModelEdge := by
  rw [flagOut, TetFlag.toModelEdge_edgeFlip, toModelEdge_flagIn]

@[simp]
lemma flagIn_rev (d : DirectedModelEdge) : flagIn d.rev = flagOut d := by
  revert d; decide

@[simp]
lemma flagOut_rev (d : DirectedModelEdge) : flagOut d.rev = flagIn d := by
  revert d; decide

theorem flagIn_injective : Function.Injective flagIn := by
  intro d₁ d₂ h; revert d₁ d₂ h; decide

private def finCycleNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩

private def finCyclePrev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.1 = 0 then n - 1 else i.1 - 1, by
    split_ifs with h
    · have := i.pos; omega
    · omega⟩

private def finCyclePerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := finCycleNext
  invFun := finCyclePrev
  left_inv i := by
    apply Fin.ext
    change (if (i.1 + 1) % n = 0 then n - 1 else (i.1 + 1) % n - 1) = i.1
    split_ifs with h
    · have hle : i.1 + 1 ≤ n := i.isLt
      by_cases hlt : i.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · omega
    · have hlt : i.1 + 1 < n := by
        by_contra hge
        have heq : i.1 + 1 = n := by omega
        exact h (by rw [heq, Nat.mod_self])
      rw [Nat.mod_eq_of_lt hlt]; omega
  right_inv i := by
    apply Fin.ext
    change ((if i.1 = 0 then n - 1 else i.1 - 1) + 1) % n = i.1
    split_ifs with h
    · have hpos : 0 < n := i.pos
      rw [Nat.sub_add_cancel hpos, Nat.mod_self, h]
    · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h), Nat.mod_eq_of_lt i.isLt]

private def faceVertexNext (f : Fin 4) :
    Equiv.Perm {v : Fin 4 // v ≠ f} where
  toFun v := ⟨rightHandOutFace f v.1 v.2.symm, rightHandOutFace_ne_left f v.1 v.2.symm⟩
  invFun v := ⟨rightHandInFace f v.1 v.2.symm, rightHandInFace_ne_left f v.1 v.2.symm⟩
  left_inv v := by
    rcases v with ⟨v, hv⟩
    apply Subtype.ext
    revert f v hv; decide
  right_inv v := by
    rcases v with ⟨v, hv⟩
    apply Subtype.ext
    revert f v hv; decide

private lemma card_subtype_ne_fin4 (f : Fin 4) :
    Fintype.card {v : Fin 4 // v ≠ f} = 3 := by
  revert f; decide

namespace Triangulation3D

variable {Tet : Type*} [Fintype Tet] [DecidableEq Tet] (T : Triangulation3D Tet)

/-- Gluing `(σ, flagOut d)` across `rightHandOutFace` lands on `flagIn` of `T.nextDirectedEdge`.
-/
theorem flagGluing_flagOut (σ : Tet) (d : DirectedModelEdge) :
    T.flagGluing (σ, flagOut d) =
      ((T.nextDirectedEdge (σ, d)).1, flagIn (T.nextDirectedEdge (σ, d)).2) := by
  set f := rightHandOutFace d.src d.dst d.src_ne_dst
  set π := T.gluingPerm (σ, f)
  have hsgn : Equiv.Perm.sign π = -1 := T.gluingPerm_sign (σ, f)
  apply Prod.ext
  · exact T.flagGluing_fst σ (flagOut d)
  · apply Subtype.ext
    apply Prod.ext
    · change (T.flagGluing (σ, flagOut d)).2.face =
        rightHandInFace (π d.src) (π d.dst) (π.injective.ne d.src_ne_dst)
      rw [T.flagGluing_face_eq, flagOut_face, ← T.gluingPerm_face (σ, f)]
      exact apply_rightHandOutFace_of_sign_eq_neg_one hsgn d.src d.dst d.src_ne_dst
    · change (T.flagGluing (σ, flagOut d)).2.opp =
        rightHandOutFace (π d.src) (π d.dst) (π.injective.ne d.src_ne_dst)
      rw [T.flagGluing_opp, flagOut_face, flagOut_opp]
      exact apply_rightHandInFace_of_sign_eq_neg_one hsgn d.src d.dst d.src_ne_dst

/-- Exact bijection between cyclic edge-star steps `(Σ e : T.Edge, Fin (T.valence e))` and
`T.Crossing` via `flagIn`. -/
noncomputable def alphaCrossingEquiv :
    (Σ e : T.Edge, Fin (T.valence e)) ≃ T.Crossing := by
  let F : (Σ e : T.Edge, Fin (T.valence e)) → T.Crossing :=
    fun ⟨e, i⟩ ↦ T.crossingQuot ((T.edgeCycleStep e i).1, flagIn (T.edgeCycleStep e i).2)
  refine Equiv.ofBijective F ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ hEq
    have he : e₁ = e₂ := by
      have hα := congrArg T.crossingAlpha hEq
      simpa [F] using hα
    subst he
    have hq := T.crossingQuot_eq_iff.mp hEq
    rcases hq with hsame | hglue
    · rcases Prod.mk.inj hsame with ⟨hσ, hfl⟩
      have hstep : T.edgeCycleStep e₁ i₁ = T.edgeCycleStep e₁ i₂ :=
        Prod.ext hσ (flagIn_injective hfl)
      rw [T.edgeCycleStep_def, T.edgeCycleStep_def] at hstep
      have hi : i₁ = i₂ := Fin.ext (Function.iterate_injOn_Iio_minimalPeriod
        (f := T.nextDirectedEdge) (x := T.edgeCycleRep e₁)
        (by rw [T.minimalPeriod_edgeCycleRep e₁]; exact i₁.isLt)
        (by rw [T.minimalPeriod_edgeCycleRep e₁]; exact i₂.isLt) hstep)
      exact Sigma.ext rfl (heq_of_eq hi)
    · exfalso
      set x₁ := T.edgeCycleStep e₁ i₁
      set x₂ := T.edgeCycleStep e₁ i₂
      have hgl : T.flagGluing (x₁.1, flagIn x₁.2) =
          ((T.nextDirectedEdge (x₁.1, x₁.2.rev)).1,
            flagIn (T.nextDirectedEdge (x₁.1, x₁.2.rev)).2) := by
        rw [← flagOut_rev x₁.2]
        exact T.flagGluing_flagOut x₁.1 x₁.2.rev
      rw [hgl] at hglue
      rcases Prod.mk.inj hglue with ⟨hσ, hfl⟩
      have hx2 : x₂ = T.nextDirectedEdge (x₁.1, x₁.2.rev) :=
        Prod.ext hσ (flagIn_injective hfl)
      have hdir1 : T.directedEdgeQuot x₁ = T.directedEdgeQuot (T.edgeCycleRep e₁) := by
        change T.directedEdgeQuot (T.edgeCycleStep e₁ i₁) = _
        rw [T.edgeCycleStep_def e₁ i₁]
        exact ConnectedComponent.sound (permOrbitGraph_reachable_iterate _ _ _).symm
      have hdir2 : T.directedEdgeQuot x₂ = T.directedEdgeQuot (T.edgeCycleRep e₁) := by
        change T.directedEdgeQuot (T.edgeCycleStep e₁ i₂) = _
        rw [T.edgeCycleStep_def e₁ i₂]
        exact ConnectedComponent.sound (permOrbitGraph_reachable_iterate _ _ _).symm
      have hstep : T.directedEdgeQuot (T.nextDirectedEdge (x₁.1, x₁.2.rev)) =
          T.directedEdgeQuot (x₁.1, x₁.2.rev) :=
        ConnectedComponent.sound (permOrbitGraph_reachable_iterate _ _ 1).symm
      rw [hx2, hstep] at hdir2
      exact T.no_edge_fold x₁.1 x₁.2 (hdir1.trans hdir2.symm)
  · rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [T.sum_valence_eq_six_mul_numTetrahedra, ← T.numVertices_inducedHeegaardDiagram]
    rfl

@[simp]
theorem alphaCrossingEquiv_apply (e : T.Edge) (i : Fin (T.valence e)) :
    T.alphaCrossingEquiv ⟨e, i⟩ =
      T.crossingQuot ((T.edgeCycleStep e i).1, flagIn (T.edgeCycleStep e i).2) := by
  unfold alphaCrossingEquiv; rfl

/-- Cyclic successor permutation along the oriented $\alpha$-curves of $\mathcal{D}(\mathcal{T})$.
-/
noncomputable def heegaardAlphaNext : Equiv.Perm T.Crossing :=
  T.alphaCrossingEquiv.symm.trans
    ((Equiv.sigmaCongrRight (fun e ↦ finCyclePerm (T.valence e))).trans T.alphaCrossingEquiv)

theorem heegaardAlphaNext_apply_alphaCrossingEquiv (e : T.Edge) (i : Fin (T.valence e)) :
    T.heegaardAlphaNext (T.alphaCrossingEquiv ⟨e, i⟩) =
      T.alphaCrossingEquiv ⟨e, ⟨(i.1 + 1) % T.valence e, Nat.mod_lt _ i.pos⟩⟩ := by
  dsimp only [heegaardAlphaNext, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl

theorem crossingAlpha_heegaardAlphaNext (c : T.Crossing) :
    T.crossingAlpha (T.heegaardAlphaNext c) = T.crossingAlpha c := by
  obtain ⟨⟨e, i⟩, rfl⟩ := T.alphaCrossingEquiv.surjective c
  rw [T.heegaardAlphaNext_apply_alphaCrossingEquiv]
  simp

theorem heegaardAlphaNext_adj {c : T.Crossing} (hne : c ≠ T.heegaardAlphaNext c) :
    T.heegaardAlphaGraph.Adj c (T.heegaardAlphaNext c) := by
  obtain ⟨⟨e, i⟩, rfl⟩ := T.alphaCrossingEquiv.surjective c
  rw [T.heegaardAlphaNext_apply_alphaCrossingEquiv] at hne ⊢
  refine T.heegaardAlphaGraph_adj_iff.mpr ⟨hne, (T.edgeCycleStep e i).1,
    flagIn (T.edgeCycleStep e i).2, rfl, ?_⟩
  let j : Fin (T.valence e) := ⟨(i.1 + 1) % T.valence e, Nat.mod_lt _ i.pos⟩
  have hstep := T.edgeCycleStep_succ_mod e i j rfl
  rw [T.alphaCrossingEquiv_apply, hstep]
  have hgl := T.flagGluing_flagOut (T.edgeCycleStep e i).1 (T.edgeCycleStep e i).2
  change T.crossingQuot ((T.edgeCycleStep e i).1, flagOut (T.edgeCycleStep e i).2) = _
  rw [← T.crossingQuot_flagGluing, hgl]

/-- Exact bijection between triangle-corner pairs `(Σ t : T.Triangle, {v : Fin 4 // v ≠ t.out.2})`
and `T.Crossing`. -/
noncomputable def betaCrossingEquiv :
    (Σ t : T.Triangle, {v : Fin 4 // v ≠ t.out.2}) ≃ T.Crossing := by
  let G : (Σ t : T.Triangle, {v : Fin 4 // v ≠ t.out.2}) → T.Crossing :=
    fun ⟨t, v⟩ ↦ T.crossingQuot (t.out.1, ⟨(t.out.2, v.1), v.2.symm⟩)
  refine Equiv.ofBijective G ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨t₁, v₁⟩ ⟨t₂, v₂⟩ hEq
    have ht : t₁ = t₂ := by
      have hβ := congrArg T.crossingBeta hEq
      have h1 : T.triangleQuot (t₁.out.1, t₁.out.2) = t₁ := Quotient.out_eq t₁
      have h2 : T.triangleQuot (t₂.out.1, t₂.out.2) = t₂ := Quotient.out_eq t₂
      simpa [G, h1, h2] using hβ
    subst ht
    rcases T.crossingQuot_eq_iff.mp hEq with hsame | hglue
    · have hv : v₁ = v₂ := by
        apply Subtype.ext
        exact congrArg (fun x : Tet × TetFlag ↦ x.2.opp) hsame
      exact Sigma.ext rfl (heq_of_eq hv)
    · exfalso
      have hface := T.flagGluing_face t₁.out.1 ⟨(t₁.out.2, v₁.1), v₁.2.symm⟩
      rw [← hglue] at hface
      exact T.faceGluing_ne t₁.out hface.symm
  · rw [Fintype.card_sigma]
    simp_rw [card_subtype_ne_fin4]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← T.numTriangles_def,
      T.numTriangles_eq_two_mul_numTetrahedra]
    have hcard : Fintype.card T.Crossing = 6 * T.numTetrahedra :=
      T.numVertices_inducedHeegaardDiagram
    rw [hcard]
    ring

@[simp]
theorem betaCrossingEquiv_apply (t : T.Triangle) (v : {v : Fin 4 // v ≠ t.out.2}) :
    T.betaCrossingEquiv ⟨t, v⟩ =
      T.crossingQuot (t.out.1, ⟨(t.out.2, v.1), v.2.symm⟩) := by
  unfold betaCrossingEquiv; rfl

/-- Cyclic successor permutation along the oriented $\beta$-curves of $\mathcal{D}(\mathcal{T})$.
-/
noncomputable def heegaardBetaNext : Equiv.Perm T.Crossing :=
  T.betaCrossingEquiv.symm.trans
    ((Equiv.sigmaCongrRight (fun (t : T.Triangle) ↦ faceVertexNext t.out.2)).trans
      T.betaCrossingEquiv)

theorem heegaardBetaNext_apply_betaCrossingEquiv (t : T.Triangle)
    (v : {v : Fin 4 // v ≠ t.out.2}) :
    T.heegaardBetaNext (T.betaCrossingEquiv ⟨t, v⟩) =
      T.betaCrossingEquiv ⟨t, ⟨rightHandOutFace t.out.2 v.1 v.2.symm,
        rightHandOutFace_ne_left t.out.2 v.1 v.2.symm⟩⟩ := by
  dsimp only [heegaardBetaNext, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl

theorem crossingBeta_heegaardBetaNext (c : T.Crossing) :
    T.crossingBeta (T.heegaardBetaNext c) = T.crossingBeta c := by
  obtain ⟨⟨t, v⟩, rfl⟩ := T.betaCrossingEquiv.surjective c
  rw [T.heegaardBetaNext_apply_betaCrossingEquiv]
  simp

theorem heegaardBetaNext_adj {c : T.Crossing} (hne : c ≠ T.heegaardBetaNext c) :
    T.heegaardBetaGraph.Adj c (T.heegaardBetaNext c) := by
  obtain ⟨⟨t, v⟩, rfl⟩ := T.betaCrossingEquiv.surjective c
  rw [T.heegaardBetaNext_apply_betaCrossingEquiv] at hne ⊢
  exact T.heegaardBetaGraph_adj_iff.mpr ⟨hne, t.out.1,
    ⟨(t.out.2, v.1), v.2.symm⟩,
    ⟨(t.out.2, rightHandOutFace t.out.2 v.1 v.2.symm),
      (rightHandOutFace_ne_left t.out.2 v.1 v.2.symm).symm⟩,
    rfl, rfl, rfl⟩

/-- Canonical `CyclicOrientedHeegaardDiagram` induced by a closed orientable 3-manifold
triangulation `T` and crossing orientation signs `signs`. -/
@[expose] noncomputable def inducedCyclicOrientedHeegaardDiagram (signs : T.Crossing → Bool) :
    CyclicOrientedHeegaardDiagram T.Crossing T.Edge T.Triangle where
  toOrientedHeegaardDiagram := T.inducedOrientedHeegaardDiagram signs
  alphaNext := T.heegaardAlphaNext
  betaNext := T.heegaardBetaNext
  alphaNext_same_curve := T.crossingAlpha_heegaardAlphaNext
  betaNext_same_curve := T.crossingBeta_heegaardBetaNext
  alphaNext_adj := fun _ hne ↦ T.heegaardAlphaNext_adj hne
  betaNext_adj := fun _ hne ↦ T.heegaardBetaNext_adj hne

@[simp]
lemma toOrientedHeegaardDiagram_inducedCyclicOrientedHeegaardDiagram (signs : T.Crossing → Bool) :
    (T.inducedCyclicOrientedHeegaardDiagram signs).toOrientedHeegaardDiagram =
      T.inducedOrientedHeegaardDiagram signs := rfl

@[simp]
lemma toHeegaardDiagram_inducedCyclicOrientedHeegaardDiagram (signs : T.Crossing → Bool) :
    (T.inducedCyclicOrientedHeegaardDiagram signs).toHeegaardDiagram =
      T.inducedHeegaardDiagram := rfl

/-- Canonical geometric crossing sign on `T.inducedHeegaardDiagram` induced by the orientation of
`T` (`gluingPerm_sign = -1`) together with the chosen curve orientations `T.heegaardAlphaNext`
and `T.heegaardBetaNext`: a crossing `c` is negative (`true`) iff the $\alpha$-curve entry flag
`((T.edgeCycleStep e i).1, flagIn (T.edgeCycleStep e i).2)` lies on the opposite side of the
triangle `t` from the chosen $\beta$-curve orientation representative `t.out`. -/
noncomputable def inducedCrossingSign (c : T.Crossing) : Bool :=
  let a := T.alphaCrossingEquiv.symm c
  let b := T.betaCrossingEquiv.symm c
  let xα : Tet × TetFlag := ((T.edgeCycleStep a.1 a.2).1, flagIn (T.edgeCycleStep a.1 a.2).2)
  let xβ : Tet × TetFlag := (b.1.out.1, ⟨(b.1.out.2, b.2.1), b.2.2.symm⟩)
  decide (xα ≠ xβ)

lemma inducedCrossingSign_def (c : T.Crossing) :
    T.inducedCrossingSign c =
      decide (((T.edgeCycleStep (T.alphaCrossingEquiv.symm c).1
          (T.alphaCrossingEquiv.symm c).2).1,
        flagIn (T.edgeCycleStep (T.alphaCrossingEquiv.symm c).1
          (T.alphaCrossingEquiv.symm c).2).2) ≠
      ((T.betaCrossingEquiv.symm c).1.out.1,
        ⟨((T.betaCrossingEquiv.symm c).1.out.2, (T.betaCrossingEquiv.symm c).2.1),
          (T.betaCrossingEquiv.symm c).2.2.symm⟩)) := by
  unfold inducedCrossingSign; rfl

/-- The canonical cyclic oriented Heegaard diagram $\vec{\mathcal{D}}(\vec{\mathcal{T}})$ induced
by an oriented 3-manifold triangulation `T`, with crossing signs determined by `T`'s orientation
and the curve orientations `heegaardAlphaNext` and `heegaardBetaNext`. -/
@[expose] noncomputable def canonicalInducedCyclicDiagram :
    CyclicOrientedHeegaardDiagram T.Crossing T.Edge T.Triangle :=
  T.inducedCyclicOrientedHeegaardDiagram T.inducedCrossingSign

end Triangulation3D

/-! ### 3. Kuperberg's Closed Tensor Network `kuperbergTensorNetwork` -/

namespace CyclicOrientedHeegaardDiagram

variable {Crossing AlphaCurve BetaCurve : Type*}
  [Fintype Crossing] [DecidableEq Crossing]
  [Fintype AlphaCurve] [DecidableEq AlphaCurve]
  [Fintype BetaCurve] [DecidableEq BetaCurve]
  (D : CyclicOrientedHeegaardDiagram Crossing AlphaCurve BetaCurve)

/-- Port index type of each coupon in Kuperberg's tensor network: `Fin 3` for $\mathsf{M}$ and
$\mathsf{\Delta}$ coupons, `Fin 2` for $\mathsf{S}$ coupons. -/
abbrev kuperbergPort : D.KuperbergCoupon → Type
  | .inl _ => Fin 3
  | .inr _ => Fin 2

instance instFintypeKuperbergPort : ∀ c : D.KuperbergCoupon, Fintype (D.kuperbergPort c)
  | .inl _ => inferInstanceAs (Fintype (Fin 3))
  | .inr _ => inferInstanceAs (Fintype (Fin 2))

instance instDecidableEqKuperbergPort : ∀ c : D.KuperbergCoupon, DecidableEq (D.kuperbergPort c)
  | .inl _ => inferInstanceAs (DecidableEq (Fin 3))
  | .inr _ => inferInstanceAs (DecidableEq (Fin 2))

/-- Port direction signature of each coupon in Kuperberg's tensor network:
`dir12` (`[.out, .inn, .inn]`) for $\mathsf{M}$, `dir21` (`[.out, .out, .inn]`) for
$\mathsf{\Delta}$, and `dir11` (`[.out, .inn]`) for $\mathsf{S}$. -/
abbrev kuperbergDir : (c : D.KuperbergCoupon) → D.kuperbergPort c → PortDir
  | .inl (_, false) => dir12
  | .inl (_, true) => dir21
  | .inr _ => dir11

private def kuperbergWireToFun :
    {p : Σ c : D.KuperbergCoupon, D.kuperbergPort c // D.kuperbergDir p.1 p.2 = .out} →
      {p : Σ c : D.KuperbergCoupon, D.kuperbergPort c // D.kuperbergDir p.1 p.2 = .inn}
  | ⟨⟨.inl (c, false), ⟨0, _⟩⟩, _⟩ => ⟨⟨.inl (D.alphaNext c, false), 2⟩, rfl⟩
  | ⟨⟨.inl (_, false), ⟨1, _⟩⟩, h⟩ => by cases h
  | ⟨⟨.inl (_, false), ⟨2, _⟩⟩, h⟩ => by cases h
  | ⟨⟨.inl (c, true), ⟨0, _⟩⟩, _⟩ => ⟨⟨.inl (D.betaNext c, true), 2⟩, rfl⟩
  | ⟨⟨.inl (c, true), ⟨1, _⟩⟩, _⟩ =>
      if hc : D.isNegativeCrossing c = true then ⟨⟨.inr ⟨c, hc⟩, 1⟩, rfl⟩
      else ⟨⟨.inl (c, false), 1⟩, rfl⟩
  | ⟨⟨.inl (_, true), ⟨2, _⟩⟩, h⟩ => by cases h
  | ⟨⟨.inr ⟨c, _⟩, ⟨0, _⟩⟩, _⟩ => ⟨⟨.inl (c, false), 1⟩, rfl⟩
  | ⟨⟨.inr _, ⟨1, _⟩⟩, h⟩ => by cases h

private def kuperbergWireInvFun :
    {p : Σ c : D.KuperbergCoupon, D.kuperbergPort c // D.kuperbergDir p.1 p.2 = .inn} →
      {p : Σ c : D.KuperbergCoupon, D.kuperbergPort c // D.kuperbergDir p.1 p.2 = .out}
  | ⟨⟨.inl (_, false), ⟨0, _⟩⟩, h⟩ => by cases h
  | ⟨⟨.inl (c, false), ⟨1, _⟩⟩, _⟩ =>
      if hc : D.isNegativeCrossing c = true then ⟨⟨.inr ⟨c, hc⟩, 0⟩, rfl⟩
      else ⟨⟨.inl (c, true), 1⟩, rfl⟩
  | ⟨⟨.inl (c, false), ⟨2, _⟩⟩, _⟩ => ⟨⟨.inl (D.alphaNext.symm c, false), 0⟩, rfl⟩
  | ⟨⟨.inl (_, true), ⟨0, _⟩⟩, h⟩ => by cases h
  | ⟨⟨.inl (_, true), ⟨1, _⟩⟩, h⟩ => by cases h
  | ⟨⟨.inl (c, true), ⟨2, _⟩⟩, _⟩ => ⟨⟨.inl (D.betaNext.symm c, true), 0⟩, rfl⟩
  | ⟨⟨.inr _, ⟨0, _⟩⟩, h⟩ => by cases h
  | ⟨⟨.inr ⟨c, _⟩, ⟨1, _⟩⟩, _⟩ => ⟨⟨.inl (c, true), 1⟩, rfl⟩

/-- The wiring bijection of Kuperberg's tensor network (`tensor.tex`, lines 118–119 and
Figure `fig:contracting`). -/
def kuperbergWire :
    {p : Σ c : D.KuperbergCoupon, D.kuperbergPort c // D.kuperbergDir p.1 p.2 = .out} ≃
      {p : Σ c : D.KuperbergCoupon, D.kuperbergPort c // D.kuperbergDir p.1 p.2 = .inn} where
  toFun := D.kuperbergWireToFun
  invFun := D.kuperbergWireInvFun
  left_inv x := by
    rcases x with ⟨⟨⟨c, false | true⟩ | ⟨c, hc⟩, ⟨i, hi⟩⟩, h⟩
    · interval_cases i
      · simp [kuperbergWireToFun, kuperbergWireInvFun]
      · cases h
      · cases h
    · interval_cases i
      · simp [kuperbergWireToFun, kuperbergWireInvFun]
      · dsimp only [kuperbergWireToFun]
        split_ifs with hneg
        · rfl
        · simp [kuperbergWireInvFun, hneg]
      · cases h
    · interval_cases i
      · simp [kuperbergWireToFun, kuperbergWireInvFun, hc]
      · cases h
  right_inv x := by
    rcases x with ⟨⟨⟨c, false | true⟩ | ⟨c, hc⟩, ⟨i, hi⟩⟩, h⟩
    · interval_cases i
      · cases h
      · dsimp only [kuperbergWireInvFun]
        split_ifs with hneg
        · rfl
        · simp [kuperbergWireToFun, hneg]
      · simp [kuperbergWireToFun, kuperbergWireInvFun]
    · interval_cases i
      · cases h
      · cases h
      · simp [kuperbergWireToFun, kuperbergWireInvFun]
    · interval_cases i
      · cases h
      · simp [kuperbergWireToFun, kuperbergWireInvFun, hc]

@[simp]
lemma kuperbergWire_mul_out (c : Crossing) :
    D.kuperbergWire ⟨⟨.inl (c, false), 0⟩, rfl⟩ =
      ⟨⟨.inl (D.alphaNext c, false), 2⟩, rfl⟩ := by
  unfold kuperbergWire kuperbergWireToFun; rfl

@[simp]
lemma kuperbergWire_comul_beta (c : Crossing) :
    D.kuperbergWire ⟨⟨.inl (c, true), 0⟩, rfl⟩ =
      ⟨⟨.inl (D.betaNext c, true), 2⟩, rfl⟩ := by
  unfold kuperbergWire kuperbergWireToFun; rfl

@[simp]
lemma kuperbergWire_comul_cross_neg {c : Crossing} (hc : D.isNegativeCrossing c = true) :
    D.kuperbergWire ⟨⟨.inl (c, true), 1⟩, rfl⟩ = ⟨⟨.inr ⟨c, hc⟩, 1⟩, rfl⟩ := by
  change D.kuperbergWireToFun ⟨⟨.inl (c, true), 1⟩, rfl⟩ = _
  simp [kuperbergWireToFun, hc]

@[simp]
lemma kuperbergWire_comul_cross_pos {c : Crossing} (hc : D.isNegativeCrossing c = false) :
    D.kuperbergWire ⟨⟨.inl (c, true), 1⟩, rfl⟩ = ⟨⟨.inl (c, false), 1⟩, rfl⟩ := by
  change D.kuperbergWireToFun ⟨⟨.inl (c, true), 1⟩, rfl⟩ = _
  simp [kuperbergWireToFun, hc]

@[simp]
lemma kuperbergWire_antipode_out (s : D.SCoupon) :
    D.kuperbergWire ⟨⟨.inr s, 0⟩, rfl⟩ = ⟨⟨.inl (s.1, false), 1⟩, rfl⟩ := by
  unfold kuperbergWire kuperbergWireToFun; rfl

@[simp]
lemma kuperbergWire_symm_mul_alpha (c : Crossing) :
    D.kuperbergWire.symm ⟨⟨.inl (c, false), 2⟩, rfl⟩ =
      ⟨⟨.inl (D.alphaNext.symm c, false), 0⟩, rfl⟩ := by
  unfold kuperbergWire kuperbergWireInvFun; rfl

@[simp]
lemma kuperbergWire_symm_comul_beta (c : Crossing) :
    D.kuperbergWire.symm ⟨⟨.inl (c, true), 2⟩, rfl⟩ =
      ⟨⟨.inl (D.betaNext.symm c, true), 0⟩, rfl⟩ := by
  unfold kuperbergWire kuperbergWireInvFun; rfl

@[simp]
lemma kuperbergWire_symm_antipode_inn (s : D.SCoupon) :
    D.kuperbergWire.symm ⟨⟨.inr s, 1⟩, rfl⟩ = ⟨⟨.inl (s.1, true), 1⟩, rfl⟩ := by
  unfold kuperbergWire kuperbergWireInvFun; rfl

@[simp]
lemma kuperbergWire_symm_mul_cross_neg {c : Crossing} (hc : D.isNegativeCrossing c = true) :
    D.kuperbergWire.symm ⟨⟨.inl (c, false), 1⟩, rfl⟩ = ⟨⟨.inr ⟨c, hc⟩, 0⟩, rfl⟩ := by
  change D.kuperbergWireInvFun ⟨⟨.inl (c, false), 1⟩, rfl⟩ = _
  simp [kuperbergWireInvFun, hc]

@[simp]
lemma kuperbergWire_symm_mul_cross_pos {c : Crossing} (hc : D.isNegativeCrossing c = false) :
    D.kuperbergWire.symm ⟨⟨.inl (c, false), 1⟩, rfl⟩ = ⟨⟨.inl (c, true), 1⟩, rfl⟩ := by
  change D.kuperbergWireInvFun ⟨⟨.inl (c, false), 1⟩, rfl⟩ = _
  simp [kuperbergWireInvFun, hc]

/-- Kuperberg's closed tensor network $\mathcal{K}(\vec{\mathcal{D}}, \mathcal{H})$ built from
the multiplication, comultiplication, and antipode structure tensors of a Hopf algebra `H` over
`𝔽` (`tensor.tex`, lines 109–128). -/
@[expose] def kuperbergTensorNetwork (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H] :
    TensorNetwork 𝔽 H where
  Coupon := D.KuperbergCoupon
  Port := D.kuperbergPort
  dir := D.kuperbergDir
  tensor
    | .inl (_, false) => bilinearMapTensor (LinearMap.mul 𝔽 H)
    | .inl (_, true) => comulTensor (Coalgebra.comul (R := 𝔽))
    | .inr _ => linearMapTensor (HopfAlgebra.antipode 𝔽)
  wire := D.kuperbergWire

/-! ### 4. Graph Inclusion, Multiplicity, Subcubic Degree, Treewidth, and Congestion -/

section Bounds

variable (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]

private lemma kuperbergWire_adj_fullGraph
    (e : (D.kuperbergTensorNetwork 𝔽 H).OutPort)
    (hne : (D.kuperbergTensorNetwork 𝔽 H).wireSrc e ≠
      (D.kuperbergTensorNetwork 𝔽 H).wireDst e) :
    D.kuperbergFullGraph.Adj ((D.kuperbergTensorNetwork 𝔽 H).wireSrc e)
      ((D.kuperbergTensorNetwork 𝔽 H).wireDst e) := by
  rcases e with ⟨⟨⟨c, false | true⟩ | ⟨c, hc⟩, ⟨i, hi⟩⟩, h⟩
  · interval_cases i
    · have hα : c ≠ D.alphaNext c := fun hEq ↦ hne (by
        change Sum.inl (c, false) = (D.kuperbergWire ⟨⟨.inl (c, false), 0⟩, rfl⟩).1.1
        rw [D.kuperbergWire_mul_out]
        exact congrArg (fun x ↦ Sum.inl (x, false)) hEq)
      change D.kuperbergFullGraph.Adj (.inl (c, false)) (.inl (D.alphaNext c, false))
      rw [D.kuperbergFullGraph_adj_iff]
      exact Or.inr (Or.inl ⟨rfl, rfl, D.alphaNext_adj hα⟩)
    · cases h
    · cases h
  · interval_cases i
    · have hβ : c ≠ D.betaNext c := fun hEq ↦ hne (by
        change Sum.inl (c, true) = (D.kuperbergWire ⟨⟨.inl (c, true), 0⟩, rfl⟩).1.1
        rw [D.kuperbergWire_comul_beta]
        exact congrArg (fun x ↦ Sum.inl (x, true)) hEq)
      change D.kuperbergFullGraph.Adj (.inl (c, true)) (.inl (D.betaNext c, true))
      rw [D.kuperbergFullGraph_adj_iff]
      exact Or.inr (Or.inr ⟨rfl, rfl, D.betaNext_adj hβ⟩)
    · by_cases hneg : D.isNegativeCrossing c = true
      · change D.kuperbergFullGraph.Adj (.inl (c, true))
          (D.kuperbergWire ⟨⟨.inl (c, true), 1⟩, rfl⟩).1.1
        rw [D.kuperbergWire_comul_cross_neg hneg, D.kuperbergFullGraph_adj_iff]
      · have hpos : D.isNegativeCrossing c = false := Bool.eq_false_iff.mpr hneg
        change D.kuperbergFullGraph.Adj (.inl (c, true))
          (D.kuperbergWire ⟨⟨.inl (c, true), 1⟩, rfl⟩).1.1
        rw [D.kuperbergWire_comul_cross_pos hpos, D.kuperbergFullGraph_adj_iff]
        exact Or.inl ⟨rfl, Bool.false_ne_true.symm, hpos⟩
    · cases h
  · interval_cases i
    · change D.kuperbergFullGraph.Adj (.inr ⟨c, hc⟩) (.inl (c, false))
      rw [D.kuperbergFullGraph_adj_iff]
    · cases h

/-- The underlying simple graph of `D.kuperbergTensorNetwork 𝔽 H` is a subgraph of
`D.kuperbergFullGraph`. -/
theorem networkGraph_kuperbergTensorNetwork_le :
    (D.kuperbergTensorNetwork 𝔽 H).networkGraph ≤ D.kuperbergFullGraph := by
  intro u v hadj
  rcases (D.kuperbergTensorNetwork 𝔽 H).networkGraph_adj_iff.mp hadj with
    ⟨hne, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact D.kuperbergWire_adj_fullGraph 𝔽 H e hne
  · exact (D.kuperbergWire_adj_fullGraph 𝔽 H e hne.symm).symm

private lemma wireSrcDst_injective :
    Function.Injective (fun e : (D.kuperbergTensorNetwork 𝔽 H).OutPort ↦
      ((D.kuperbergTensorNetwork 𝔽 H).wireSrc e,
        (D.kuperbergTensorNetwork 𝔽 H).wireDst e)) := by
  rintro ⟨⟨u₁, p₁⟩, h₁⟩ ⟨⟨u₂, p₂⟩, h₂⟩ hEq
  rcases Prod.mk.inj hEq with ⟨hsrc, hdst⟩
  rw [TensorNetwork.wireSrc_def, TensorNetwork.wireSrc_def] at hsrc
  subst hsrc
  rcases u₁ with ⟨c₁, false | true⟩ | s₁
  · rcases p₁ with ⟨i₁, hi₁⟩; rcases p₂ with ⟨i₂, hi₂⟩
    interval_cases i₁
    · interval_cases i₂
      · rfl
      · cases h₂
      · cases h₂
    · cases h₁
    · cases h₁
  · rcases p₁ with ⟨i₁, hi₁⟩; rcases p₂ with ⟨i₂, hi₂⟩
    interval_cases i₁
    · interval_cases i₂
      · rfl
      · exfalso
        change (D.kuperbergWire ⟨⟨.inl (c₁, true), 0⟩, rfl⟩).1.1 =
          (D.kuperbergWire ⟨⟨.inl (c₁, true), 1⟩, rfl⟩).1.1 at hdst
        rw [D.kuperbergWire_comul_beta] at hdst
        by_cases hneg : D.isNegativeCrossing c₁ = true
        · rw [D.kuperbergWire_comul_cross_neg hneg] at hdst; cases hdst
        · rw [D.kuperbergWire_comul_cross_pos (Bool.eq_false_iff.mpr hneg)] at hdst
          have hbool := congrArg (fun x : Crossing × Bool ↦ x.2) (Sum.inl.inj hdst)
          cases hbool
      · cases h₂
    · interval_cases i₂
      · exfalso
        change (D.kuperbergWire ⟨⟨.inl (c₁, true), 1⟩, rfl⟩).1.1 =
          (D.kuperbergWire ⟨⟨.inl (c₁, true), 0⟩, rfl⟩).1.1 at hdst
        rw [D.kuperbergWire_comul_beta] at hdst
        by_cases hneg : D.isNegativeCrossing c₁ = true
        · rw [D.kuperbergWire_comul_cross_neg hneg] at hdst; cases hdst
        · rw [D.kuperbergWire_comul_cross_pos (Bool.eq_false_iff.mpr hneg)] at hdst
          have hbool := congrArg (fun x : Crossing × Bool ↦ x.2) (Sum.inl.inj hdst)
          cases hbool
      · rfl
      · cases h₂
    · cases h₁
  · rcases p₁ with ⟨i₁, hi₁⟩; rcases p₂ with ⟨i₂, hi₂⟩
    interval_cases i₁
    · interval_cases i₂
      · rfl
      · cases h₂
    · cases h₁

/-- Every pair of distinct coupons in `D.kuperbergTensorNetwork 𝔽 H` is joined by at most $2$
parallel wires (`wireMultiplicity ≤ 2`). -/
theorem wireMultiplicity_kuperbergTensorNetwork_le_two :
    (D.kuperbergTensorNetwork 𝔽 H).wireMultiplicity ≤ 2 := by
  let N := D.kuperbergTensorNetwork 𝔽 H
  refine N.wireMultiplicity_le fun u v _ ↦ ?_
  rw [N.pairWireCount_def]
  let f : N.OutPort → N.Coupon × N.Coupon := fun e ↦ (N.wireSrc e, N.wireDst e)
  have hsub : (Finset.univ.filter (fun e : N.OutPort ↦
      s(N.wireSrc e, N.wireDst e) = s(u, v))).image f ⊆ {(u, v), (v, u)} := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
    have hs := (Finset.mem_filter.mp he).2
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [f, h1, h2]
    · simp [f, h1, h2]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (D.wireSrcDst_injective 𝔽 H)] at hcard
  exact hcard.trans (Finset.card_insert_le _ _)

/-- Every coupon of `D.kuperbergTensorNetwork 𝔽 H` has degree at most $3$ in `networkGraph`,
unconditionally without `HasArcDegLeTwo`. -/
theorem degree_kuperbergTensorNetwork_le_three (u : (D.kuperbergTensorNetwork 𝔽 H).Coupon) :
    (D.kuperbergTensorNetwork 𝔽 H).networkGraph.degree u ≤ 3 := by
  let N := D.kuperbergTensorNetwork 𝔽 H
  let adjPort : N.Port u → N.Coupon := fun p ↦
    if h : N.dir u p = .out then N.wireDst ⟨⟨u, p⟩, h⟩
    else N.wireSrc (N.wire.symm ⟨⟨u, p⟩, by cases hd : N.dir u p <;> simp_all⟩)
  have hsub : N.networkGraph.neighborFinset u ⊆ Finset.univ.image adjPort := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset, N.networkGraph_adj_iff] at hv
    rcases hv with ⟨-, ⟨⟨w, p⟩, hp⟩, ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩⟩
    · rw [TensorNetwork.wireSrc_def] at hsrc
      subst hsrc
      refine Finset.mem_image.mpr ⟨p, Finset.mem_univ p, ?_⟩
      simp [adjPort, hp, hdst]
    · rw [TensorNetwork.wireDst_def] at hdst
      set q := (N.wire ⟨⟨w, p⟩, hp⟩).1
      have hq1 : q.1 = u := hdst
      have hq2 : N.dir q.1 q.2 = .inn := (N.wire ⟨⟨w, p⟩, hp⟩).2
      have hq_out : N.dir u (hq1 ▸ q.2) ≠ .out := by
        cases hq1; rw [hq2]; decide
      refine Finset.mem_image.mpr ⟨hq1 ▸ q.2, Finset.mem_univ _, ?_⟩
      dsimp only [adjPort]
      simp only [hq_out, ↓reduceDIte]
      have hpair : (⟨⟨u, hq1 ▸ q.2⟩, by cases hq1; exact hq2⟩ : N.InPort) =
          N.wire ⟨⟨w, p⟩, hp⟩ := by
        apply Subtype.ext
        cases hq1
        rfl
      rw [hpair, Equiv.symm_apply_apply]
      exact hsrc
  have hcard : (N.networkGraph.neighborFinset u).card ≤ Fintype.card (N.Port u) :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_univ]))
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
  have hport : Fintype.card (N.Port u) ≤ 3 := by
    cases u with
    | inl _ => change Fintype.card (Fin 3) ≤ 3; rw [Fintype.card_fin]
    | inr _ => change Fintype.card (Fin 2) ≤ 3; rw [Fintype.card_fin]; decide
  exact hcard.trans hport

/-- The maximum degree of `D.kuperbergTensorNetwork 𝔽 H` is at most $3$. -/
theorem maxDegree_kuperbergTensorNetwork_le_three :
    (D.kuperbergTensorNetwork 𝔽 H).networkGraph.maxDegree ≤ 3 :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ _ (D.degree_kuperbergTensorNetwork_le_three 𝔽 H)

/-- Treewidth bound for the Kuperberg tensor network:
$\mathrm{tw}(\mathcal{K}(\vec{\mathcal{D}})) \le 2\,\mathrm{tw}(\vec{\mathcal{D}}) + 1$. -/
theorem treewidth_kuperbergTensorNetwork_le :
    (D.kuperbergTensorNetwork 𝔽 H).networkGraph.treewidth ≤ 2 * D.treewidth + 1 :=
  (SimpleGraph.treewidth_mono (D.networkGraph_kuperbergTensorNetwork_le 𝔽 H)).trans
    D.treewidth_kuperbergFullGraph_le

/-- Rational Bienstock congestion bound for `D.kuperbergTensorNetwork 𝔽 H`:
$\mathrm{vc}(\mathcal{K}) \le 9(\mathrm{tw}(\vec{\mathcal{D}}) + 1)$. -/
theorem wireCongestion_kuperbergTensorNetwork_le_rat :
    ((D.kuperbergTensorNetwork 𝔽 H).wireCongestion : ℚ) ≤ 9 * ((D.treewidth : ℚ) + 1) := by
  let N := D.kuperbergTensorNetwork 𝔽 H
  rw [N.wireCongestion_def]
  have hvc := SimpleGraph.treeVertexCongestion_le_three_halves_maxDegree_mul_treewidth_add_one
    (K := ℚ) N.networkGraph
  have hdegQ : (N.networkGraph.maxDegree : ℚ) ≤ 3 :=
    Nat.cast_le.mpr (D.maxDegree_kuperbergTensorNetwork_le_three 𝔽 H)
  have htwQ : (N.networkGraph.treewidth : ℚ) ≤ 2 * (D.treewidth : ℚ) + 1 := by
    exact_mod_cast D.treewidth_kuperbergTensorNetwork_le 𝔽 H
  have hnn : (0 : ℚ) ≤ (N.networkGraph.treewidth : ℚ) + 1 := by positivity
  have h1 : (N.networkGraph.treeVertexCongestion : ℚ) ≤
      (9 / 2 : ℚ) * ((N.networkGraph.treewidth : ℚ) + 1) := by
    calc (N.networkGraph.treeVertexCongestion : ℚ)
        ≤ (3 / 2 : ℚ) * (N.networkGraph.maxDegree : ℚ) *
            ((N.networkGraph.treewidth : ℚ) + 1) := hvc
      _ ≤ (3 / 2 : ℚ) * 3 * ((N.networkGraph.treewidth : ℚ) + 1) := by gcongr
      _ = (9 / 2 : ℚ) * ((N.networkGraph.treewidth : ℚ) + 1) := by ring
  linarith

/-- Natural-number Bienstock congestion bound for `D.kuperbergTensorNetwork 𝔽 H`:
$\mathrm{vc}(\mathcal{K}) \le 9(\mathrm{tw}(\vec{\mathcal{D}}) + 1)$. -/
theorem wireCongestion_kuperbergTensorNetwork_le :
    (D.kuperbergTensorNetwork 𝔽 H).wireCongestion ≤ 9 * (D.treewidth + 1) := by
  exact_mod_cast D.wireCongestion_kuperbergTensorNetwork_le_rat 𝔽 H

end Bounds

end CyclicOrientedHeegaardDiagram

/-! ### 5. Triangulation Network Bounds (`thm:kuperberg-fpt`) -/

namespace Triangulation3D

variable {Tet : Type*} [Fintype Tet] [DecidableEq Tet] (T : Triangulation3D Tet)

/-- Coupon-count bound for the Kuperberg tensor network induced by a triangulation:
$|V(\mathcal{K}(\mathcal{T}))| \le 18n$. -/
theorem card_coupon_kuperbergTensorNetwork_le (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    (signs : T.Crossing → Bool) :
    Fintype.card ((T.inducedCyclicOrientedHeegaardDiagram signs).kuperbergTensorNetwork 𝔽 H).Coupon
      ≤ 18 * T.numTetrahedra :=
  T.numCoupons_inducedOrientedHeegaardDiagram_le signs

/-- Treewidth bound for the Kuperberg tensor network induced by a triangulation:
$\mathrm{tw}(\mathcal{K}(\mathcal{T})) \le 24\,\mathrm{tw}(\mathcal{T}) + 23$. -/
theorem treewidth_kuperbergTensorNetwork_le (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    (signs : T.Crossing → Bool) :
    let N := (T.inducedCyclicOrientedHeegaardDiagram signs).kuperbergTensorNetwork 𝔽 H
    N.networkGraph.treewidth ≤ 24 * T.treewidth + 23 := by
  have h1 := (T.inducedCyclicOrientedHeegaardDiagram signs).treewidth_kuperbergTensorNetwork_le 𝔽 H
  have h2 : (T.inducedCyclicOrientedHeegaardDiagram signs).treewidth ≤
      12 * T.treewidth + 11 := T.treewidth_inducedHeegaardDiagram_le
  omega

/-- Congestion bound for the Kuperberg tensor network induced by a triangulation:
$\mathrm{vc}(\mathcal{K}(\mathcal{T})) \le 108(\mathrm{tw}(\mathcal{T}) + 1)$. -/
theorem wireCongestion_kuperbergTensorNetwork_le (𝔽 H : Type*) [Field 𝔽] [Ring H] [HopfAlgebra 𝔽 H]
    (signs : T.Crossing → Bool) :
    ((T.inducedCyclicOrientedHeegaardDiagram signs).kuperbergTensorNetwork 𝔽 H).wireCongestion
      ≤ 108 * (T.treewidth + 1) := by
  have h1 :=
    (T.inducedCyclicOrientedHeegaardDiagram signs).wireCongestion_kuperbergTensorNetwork_le 𝔽 H
  have h2 : (T.inducedCyclicOrientedHeegaardDiagram signs).treewidth ≤
      12 * T.treewidth + 11 := T.treewidth_inducedHeegaardDiagram_le
  omega

end Triangulation3D

end Papers.arxiv_2512_05779
