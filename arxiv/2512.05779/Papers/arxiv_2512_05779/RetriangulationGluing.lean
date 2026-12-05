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

public import Papers.arxiv_2512_05779.SpineFaceGraph
public import Papers.arxiv_2512_05779.Triangulation

/-!
# Retriangulation Tetrahedra, Face Gluings, Slot Vertices, and No-Edge-Fold

This module constructs the combinatorial 3-dimensional gluing data for the retriangulation
$\mathcal{T}^\ast$ of a closed orientable 3-manifold triangulation `T : Triangulation3D Tet`
(`retriangulate.tex`, Section 4, lines 55–90):

1. **Tetrahedra and vertex slots (`Triangulation3D.RetriTet`, `Triangulation3D.RetriVert`)**:
   each tetrahedron `⟨e, side, t⟩` pairs a transverse edge `e : T.Edge`, a side `side : Fin 2`
   (`0` for `directedEdgeSrc`, `1` for `directedEdgeDst` of `T.edgeCycleRep e`), and a spine
   2-face triangle `t : SpineFaceTri (T.valence e)`. Slot `0` cones to the apex in
   $\mathcal{T}(0)$ and slots `Fin.succ c` map to `t.verts (sideTriVert side c)`.
2. **Face gluings and permutations (`retriFaceGluing`, `retriGluingPerm`)**:
   `face = 0` swaps `side ↔ 1 - side` via `Equiv.swap 2 3`; interior `face = Fin.succ c` pairs via
   `interiorSidePartner`; boundary `face = 1` (`t = .bdryTri i`) glues via `retriBdryPartner` and
   `Equiv.swap 2 3`.
3. **Consistency and no-edge-fold**: proves `retriSlotVertex_faceGluing` (slot vertex
   identification invariance) and `retri_no_edge_fold` (no directed edge of $\mathcal{T}^\ast$
   folds onto its reverse).

## Main declarations

* `Papers.arxiv_2512_05779.Triangulation3D.RetriTet`,
  `Papers.arxiv_2512_05779.Triangulation3D.card_retriTet_eq_sum`:
  tetrahedra of $\mathcal{T}^\ast$ and exact count
  $\sum_{e \in \mathcal{T}(1)} (2\,\mathrm{val}(e) + 4 m_e)$.
* `Papers.arxiv_2512_05779.RetriVertexType`,
  `Papers.arxiv_2512_05779.Triangulation3D.RetriVert`,
  `Papers.arxiv_2512_05779.Triangulation3D.retriVertEquiv`:
  Definition 8 vertex types and canonical vertex carrier `T.RetriVert`.
* `Papers.arxiv_2512_05779.Triangulation3D.retriFaceGluing`,
  `Papers.arxiv_2512_05779.Triangulation3D.retriGluingPerm`,
  `Papers.arxiv_2512_05779.Triangulation3D.retri_no_edge_fold`:
  fixed-point-free orientation-reversing gluing data and no-edge-fold theorem.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_05779

/-! ### 1. Slot and Permutation Helpers (`Fin 2`, `Fin 3`, `Fin 4`) -/

/-- Orientation switch on `Fin 3`: `id` for `side = 0`, `Equiv.swap 1 2` for `side = 1`. -/
def sideTriVert (side : Fin 2) : Fin 3 ≃ Fin 3 :=
  if side = 0 then Equiv.refl _ else Equiv.swap 1 2

lemma sideTriVert_def (side : Fin 2) :
    sideTriVert side = if side = 0 then Equiv.refl _ else Equiv.swap 1 2 := by
  unfold sideTriVert; rfl

@[simp] lemma sideTriVert_zero_eq : sideTriVert 0 = Equiv.refl (Fin 3) := by
  unfold sideTriVert; rfl
@[simp] lemma sideTriVert_one_eq : sideTriVert 1 = Equiv.swap 1 2 := by
  unfold sideTriVert; rfl
lemma sideTriVert_zero (c : Fin 3) : sideTriVert 0 c = c := by simp
lemma sideTriVert_one (c : Fin 3) : sideTriVert 1 c = Equiv.swap 1 2 c := by simp
@[simp] lemma sideTriVert_symm (side : Fin 2) : (sideTriVert side).symm = sideTriVert side := by
  fin_cases side <;> simp
@[simp] lemma sideTriVert_apply_apply (side : Fin 2) (c : Fin 3) :
    sideTriVert side (sideTriVert side c) = c := by
  unfold sideTriVert; revert side c; decide
@[simp] lemma sideTriVert_apply_zero (side : Fin 2) : sideTriVert side 0 = 0 := by
  unfold sideTriVert; revert side; decide
@[simp] lemma sideTriVert_eq_zero_iff (side : Fin 2) (c : Fin 3) :
    sideTriVert side c = 0 ↔ c = 0 := by
  unfold sideTriVert; revert side c; decide
@[simp] lemma sideTriVert_one_minus (side : Fin 2) (c : Fin 3) :
    sideTriVert (1 - side) (Equiv.swap (1 : Fin 3) 2 c) = sideTriVert side c := by
  unfold sideTriVert; revert side c; decide

lemma swap_two_three_succ (c : Fin 3) :
    Equiv.swap (2 : Fin 4) 3 (Fin.succ c) = Fin.succ (Equiv.swap (1 : Fin 3) 2 c) := by
  fin_cases c <;> decide

/-- Explicit cyclic successor on `Fin 3` (`0 ↦ 1 ↦ 2 ↦ 0`). -/
def fin3Next : Fin 3 → Fin 3 | 0 => 1 | 1 => 2 | 2 => 0
/-- Explicit cyclic predecessor on `Fin 3` (`0 ↦ 2 ↦ 1 ↦ 0`). -/
def fin3Prev : Fin 3 → Fin 3 | 0 => 2 | 1 => 0 | 2 => 1
lemma spineNextFin_eq_fin3Next (s : Fin 3) : spineNextFin s = fin3Next s := by
  fin_cases s <;> simp [fin3Next]
lemma spinePrevFin_eq_fin3Prev (s : Fin 3) : spinePrevFin s = fin3Prev s := by
  fin_cases s <;> simp [fin3Prev]

/-- Frame permutation in `Fin 4` aligning `1, 2, 3` with `(s, next s, prev s)` on `side`. -/
def faceFrame (side : Fin 2) (s : Fin 3) : Equiv.Perm (Fin 4) where
  toFun
    | 0 => 0 | 1 => Fin.succ (sideTriVert side s)
    | 2 => Fin.succ (sideTriVert side (fin3Next s))
    | 3 => Fin.succ (sideTriVert side (fin3Prev s))
  invFun
    | 0 => 0
    | ⟨n + 1, _⟩ =>
      let s' := sideTriVert side ⟨n, by omega⟩
      if s' = s then 1 else if s' = fin3Next s then 2 else 3
  left_inv := by intro x; unfold sideTriVert; revert side s x; decide
  right_inv := by intro x; unfold sideTriVert; revert side s x; decide

lemma faceFrame_interior_zero (side : Fin 2) (s s' : Fin 3) :
    (faceFrame side s' * Equiv.swap (2 : Fin 4) 3 * (faceFrame side s).symm) 0 = 0 := by
  unfold faceFrame sideTriVert; revert side s s'; decide

lemma faceFrame_interior_face (side : Fin 2) (s s' : Fin 3) :
    (faceFrame side s' * Equiv.swap (2 : Fin 4) 3 * (faceFrame side s).symm)
        (Fin.succ (sideTriVert side s)) = Fin.succ (sideTriVert side s') := by
  unfold faceFrame sideTriVert; revert side s s'; decide

lemma faceFrame_interior_next (side : Fin 2) (s s' : Fin 3) :
    (faceFrame side s' * Equiv.swap (2 : Fin 4) 3 * (faceFrame side s).symm)
        (Fin.succ (sideTriVert side (spineNextFin s))) =
      Fin.succ (sideTriVert side (spinePrevFin s')) := by
  rw [spineNextFin_eq_fin3Next, spinePrevFin_eq_fin3Prev]
  unfold faceFrame sideTriVert; revert side s s'; decide

lemma faceFrame_interior_prev (side : Fin 2) (s s' : Fin 3) :
    (faceFrame side s' * Equiv.swap (2 : Fin 4) 3 * (faceFrame side s).symm)
        (Fin.succ (sideTriVert side (spinePrevFin s))) =
      Fin.succ (sideTriVert side (spineNextFin s')) := by
  rw [spinePrevFin_eq_fin3Prev, spineNextFin_eq_fin3Next]
  unfold faceFrame sideTriVert; revert side s s'; decide

lemma sign_faceFrame_interior (side : Fin 2) (s s' : Fin 3) :
    Equiv.Perm.sign
      (faceFrame side s' * Equiv.swap (2 : Fin 4) 3 * (faceFrame side s).symm) = -1 := by
  unfold faceFrame sideTriVert; revert side s s'; decide

/-- Third distinct element of `Fin 3` given two distinct elements `a, b : Fin 3`. -/
def thirdFin3 (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

lemma thirdFin3_swap (a b : Fin 3) : thirdFin3 a b = thirdFin3 b a := by revert a b; decide

lemma thirdFin3_next_prev (s : Fin 3) :
    thirdFin3 (spineNextFin s) (spinePrevFin s) = s := by
  rw [spineNextFin_eq_fin3Next, spinePrevFin_eq_fin3Prev]; revert s; decide

lemma thirdFin3_ne_left {a b : Fin 3} (h : a ≠ b) : thirdFin3 a b ≠ a := by revert a b h; decide

lemma thirdFin3_ne_right {a b : Fin 3} (h : a ≠ b) : thirdFin3 a b ≠ b := by revert a b h; decide

lemma rightHandOutFace_zero_succ (c : Fin 3) :
    rightHandOutFace 0 (Fin.succ c) (Fin.succ_ne_zero c).symm = Fin.succ (spinePrevFin c) := by
  rw [spinePrevFin_eq_fin3Prev]; revert c; decide

lemma rightHandOutFace_succ_succ {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂) :
    rightHandOutFace (Fin.succ c₁) (Fin.succ c₂) (fun h ↦ hc (Fin.succ_inj.mp h)) =
      if c₂ = spineNextFin c₁ then Fin.succ (thirdFin3 c₁ c₂) else 0 := by
  rw [spineNextFin_eq_fin3Next]; revert c₁ c₂ hc; decide

lemma thirdFin3_eq_zero_iff {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂)
    (hnext : c₂ = spineNextFin c₁) : thirdFin3 c₁ c₂ = 0 ↔ c₁ = 1 ∧ c₂ = 2 := by
  rw [spineNextFin_eq_fin3Next] at hnext; revert c₁ c₂ hc hnext; decide

lemma exists_rightHandOutFace_eq (v f : Fin 4) (hvf : v ≠ f) :
    ∃ u : Fin 4, ∃ huv : v ≠ u, rightHandOutFace v u huv = f := by revert v f hvf; decide

private lemma perm_fix_fourth {π : Equiv.Perm (Fin 4)} {a b c f : Fin 4}
    (h1 : π a ≠ f) (h2 : π b ≠ f) (h3 : π c ≠ f)
    (hcov : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = f) : π f = f := by
  by_contra hne
  rcases hcov (π.symm f) with h | h | h | h
  · exact h1 (by rw [← h, π.apply_symm_apply])
  · exact h2 (by rw [← h, π.apply_symm_apply])
  · exact h3 (by rw [← h, π.apply_symm_apply])
  · exact hne (π.symm_apply_eq.mp h).symm

/-! ### 2. `edgeCycleStep` Helpers and `RetriTet` -/

namespace Triangulation3D

variable {Tet : Type*} [Fintype Tet] [DecidableEq Tet] (T : Triangulation3D Tet)

lemma edgeCycleStep_spineNextFin (e : T.Edge) (i : Fin (T.valence e)) :
    T.edgeCycleStep e (spineNextFin i) = T.nextDirectedEdge (T.edgeCycleStep e i) :=
  T.edgeCycleStep_succ_mod e i (spineNextFin i) (val_spineNextFin i)

lemma edgeCycleStep_spinePrevFin (e : T.Edge) (i : Fin (T.valence e)) :
    T.edgeCycleStep e (spinePrevFin i) = T.nextDirectedEdge.symm (T.edgeCycleStep e i) := by
  have h := T.edgeCycleStep_spineNextFin e (spinePrevFin i)
  rw [spineNextFin_spinePrevFin] at h; exact (T.nextDirectedEdge.symm_apply_eq.mpr h).symm

lemma directedEdgeQuot_edgeCycleStep (e : T.Edge) (i : Fin (T.valence e)) :
    T.directedEdgeQuot (T.edgeCycleStep e i) = T.directedEdgeQuot (T.edgeCycleRep e) :=
  T.edgeCycleStep_def e i ▸
    ConnectedComponent.sound (permOrbitGraph_reachable_iterate T.nextDirectedEdge _ i.1).symm

lemma directedEdgeSrc_edgeCycleStep (e : T.Edge) (i : Fin (T.valence e)) :
    T.vertexQuot ((T.edgeCycleStep e i).1, (T.edgeCycleStep e i).2.src) =
      T.directedEdgeSrc (T.directedEdgeQuot (T.edgeCycleRep e)) := by
  rw [← T.directedEdgeSrc_mk, T.directedEdgeQuot_edgeCycleStep]

lemma directedEdgeDst_edgeCycleStep (e : T.Edge) (i : Fin (T.valence e)) :
    T.vertexQuot ((T.edgeCycleStep e i).1, (T.edgeCycleStep e i).2.dst) =
      T.directedEdgeDst (T.directedEdgeQuot (T.edgeCycleRep e)) := by
  rw [← T.directedEdgeDst_mk, T.directedEdgeQuot_edgeCycleStep]

private lemma nextDirectedEdge_fst (σ : Tet) (d : DirectedModelEdge) :
    (T.nextDirectedEdge (σ, d)).1 =
      (T.faceGluing (σ, rightHandOutFace d.src d.dst d.src_ne_dst)).1 := rfl

private lemma nextDirectedEdge_symm_eq (σ : Tet) (d : DirectedModelEdge) :
    T.nextDirectedEdge.symm (σ, d) =
      ((T.faceGluing (σ, rightHandInFace d.src d.dst d.src_ne_dst)).1,
        d.mapPerm (T.gluingPerm (σ, rightHandInFace d.src d.dst d.src_ne_dst))) := rfl

/-- Cyclic bijection `Fin (T.valence e) ≃ T.edgeFiber e` via `T.edgeCycleStep`. -/
noncomputable def edgeCycleSlotEquiv (e : T.Edge) :
    Fin (T.valence e) ≃ T.edgeFiber e := by
  refine Equiv.ofBijective
    (fun i ↦ ⟨((T.edgeCycleStep e i).1, (T.edgeCycleStep e i).2.toModelEdge),
      T.mem_edgeFiber_iff.mpr (T.edgeQuot_edgeCycleStep e i)⟩) ?_
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, Fintype.card_coe,
    ← T.valence_def]
  refine ⟨fun i₁ i₂ hEq ↦ ?_, rfl⟩
  rcases Prod.mk.inj (Subtype.mk.inj hEq) with ⟨hσ, hm⟩
  rcases DirectedModelEdge.toModelEdge_eq_iff.mp hm with hd | hrev
  · exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := T.nextDirectedEdge)
      (x := T.edgeCycleRep e) (by rw [T.minimalPeriod_edgeCycleRep]; exact i₁.isLt)
      (by rw [T.minimalPeriod_edgeCycleRep]; exact i₂.isLt)
      (by simpa only [← T.edgeCycleStep_def] using Prod.ext hσ hd))
  · exfalso
    have h1 := T.directedEdgeQuot_edgeCycleStep e i₁
    have h2 := T.directedEdgeQuot_edgeCycleStep e i₂
    rw [show T.edgeCycleStep e i₁ =
        ((T.edgeCycleStep e i₂).1, (T.edgeCycleStep e i₂).2.rev) from Prod.ext hσ hrev] at h1
    exact T.no_edge_fold _ _ (h2.trans h1.symm)

lemma edgeCycleSlotEquiv_symm_eq_iff (e : T.Edge) (x : T.edgeFiber e)
    (i : Fin (T.valence e)) :
    (T.edgeCycleSlotEquiv e).symm x = i ↔
      ((T.edgeCycleStep e i).1, (T.edgeCycleStep e i).2.toModelEdge) = x.1 := by
  rw [(T.edgeCycleSlotEquiv e).symm_apply_eq, Subtype.ext_iff, eq_comm]; rfl

/-- Unique `(e, i)` slot of `(σ, m) : Tet × ModelEdge` along `T.edgeCycleStep`. -/
noncomputable def edgeSlotOf (σ : Tet) (m : ModelEdge) : Σ e : T.Edge, Fin (T.valence e) :=
  let e := T.edgeQuot (σ, m)
  ⟨e, (T.edgeCycleSlotEquiv e).symm ⟨(σ, m), T.mem_edgeFiber_iff.mpr rfl⟩⟩

lemma edgeSlotOf_fst (σ : Tet) (m : ModelEdge) :
    (T.edgeSlotOf σ m).1 = T.edgeQuot (σ, m) := by unfold edgeSlotOf; rfl

lemma edgeSlotOf_step (σ : Tet) (m : ModelEdge) :
    let slot := T.edgeSlotOf σ m
    (T.edgeCycleStep slot.1 slot.2).1 = σ ∧
      (T.edgeCycleStep slot.1 slot.2).2.toModelEdge = m := by
  have heq := (T.edgeCycleSlotEquiv_symm_eq_iff (T.edgeQuot (σ, m))
    ⟨(σ, m), T.mem_edgeFiber_iff.mpr rfl⟩
    ((T.edgeCycleSlotEquiv (T.edgeQuot (σ, m))).symm
      ⟨(σ, m), T.mem_edgeFiber_iff.mpr rfl⟩)).mp rfl
  exact Prod.mk.inj heq

lemma edgeSlotOf_step_dir (σ : Tet) (d : DirectedModelEdge) :
    let slot := T.edgeSlotOf σ d.toModelEdge
    (T.edgeCycleStep slot.1 slot.2).1 = σ ∧
      ((T.edgeCycleStep slot.1 slot.2).2 = d ∨
        (T.edgeCycleStep slot.1 slot.2).2 = d.rev) := by
  have h := T.edgeSlotOf_step σ d.toModelEdge
  exact ⟨h.1, DirectedModelEdge.toModelEdge_eq_iff.mp h.2⟩

lemma edgeSlotOf_eq_of_step {e : T.Edge} {i : Fin (T.valence e)}
    {σ : Tet} {m : ModelEdge} (hσ : (T.edgeCycleStep e i).1 = σ)
    (hm : (T.edgeCycleStep e i).2.toModelEdge = m) :
    T.edgeSlotOf σ m = ⟨e, i⟩ := by
  have hq : T.edgeQuot (σ, m) = e := by rw [← hσ, ← hm]; exact T.edgeQuot_edgeCycleStep e i
  dsimp only [edgeSlotOf]; subst hq
  exact Sigma.ext rfl (heq_of_eq ((T.edgeCycleSlotEquiv_symm_eq_iff _ _ i).mpr (Prod.ext hσ hm)))

lemma edgeSlotOf_eq_iff {σ : Tet} {m : ModelEdge} {e : T.Edge} {i : Fin (T.valence e)} :
    T.edgeSlotOf σ m = ⟨e, i⟩ ↔
      (T.edgeCycleStep e i).1 = σ ∧ (T.edgeCycleStep e i).2.toModelEdge = m := by
  refine ⟨fun h ↦ ?_, fun ⟨hσ, hm⟩ ↦ T.edgeSlotOf_eq_of_step hσ hm⟩
  have hs := T.edgeSlotOf_step σ m
  rw [h] at hs; exact hs

/-- Tetrahedra of the retriangulation $\mathcal{T}^\ast$ (`retriangulate.tex`, lines 55–57). -/
structure RetriTet : Type _ where
  /-- Transverse edge $e \in \mathcal{T}(1)$ of the spine 2-face $F_e$. -/
  edge : T.Edge
  /-- Side `0` (source apex) or `1` (destination apex) of the 2-face $F_e$. -/
  side : Fin 2
  /-- Triangle $t$ in the triangulated $k_e$-gon spine 2-face $F_e$. -/
  tri : SpineFaceTri (T.valence edge)

lemma retriTet_eq_iff {x y : T.RetriTet} :
    x = y ↔ x.edge = y.edge ∧ x.side = y.side ∧ HEq x.tri y.tri := by
  cases x; cases y; simp [RetriTet.mk.injEq]

/-- Canonical equivalence
`T.RetriTet ≃ Σ e : T.Edge, Fin 2 × SpineFaceTri (T.valence e)`. -/
def retriTetEquiv :
    T.RetriTet ≃ Σ e : T.Edge, Fin 2 × SpineFaceTri (T.valence e) where
  toFun τ := ⟨τ.edge, τ.side, τ.tri⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEqRetriTet : DecidableEq T.RetriTet := Equiv.decidableEq T.retriTetEquiv
instance instFintypeRetriTet : Fintype T.RetriTet := Fintype.ofEquiv _ T.retriTetEquiv.symm

/-- Exact count of retriangulation tetrahedra:
`∑ e : T.Edge, (2 * T.valence e + 4 * spineRingCount (T.valence e))`. -/
theorem card_retriTet_eq_sum :
    Fintype.card T.RetriTet =
      ∑ e : T.Edge, (2 * T.valence e + 4 * spineRingCount (T.valence e)) := by
  rw [Fintype.card_congr T.retriTetEquiv, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_fin, card_spineFaceTri]; ring

/-! ### 3. Boundary Gluing Partner, Face Gluing, and Permutations -/

/-- Candidate adjacent directed model edge in the same triangle of `T` around the
vertex shared by the boundary face `1` on `side`. -/
def candDirEdge (d : DirectedModelEdge) (side : Fin 2) : DirectedModelEdge :=
  let w := rightHandInFace d.src d.dst d.src_ne_dst
  if side = 0 then ⟨w, d.src, rightHandInFace_ne_left _ _ _⟩
  else ⟨d.dst, w, (rightHandInFace_ne_right _ _ _).symm⟩

lemma candDirEdge_def (d : DirectedModelEdge) (side : Fin 2) :
    candDirEdge d side =
      let w := rightHandInFace d.src d.dst d.src_ne_dst
      if side = 0 then ⟨w, d.src, rightHandInFace_ne_left _ _ _⟩
      else ⟨d.dst, w, (rightHandInFace_ne_right _ _ _).symm⟩ := by
  unfold candDirEdge; rfl

@[simp] lemma candDirEdge_zero (d : DirectedModelEdge) :
    candDirEdge d 0 = ⟨rightHandInFace d.src d.dst d.src_ne_dst, d.src,
      rightHandInFace_ne_left _ _ _⟩ := by
  unfold candDirEdge; simp

@[simp] lemma candDirEdge_one (d : DirectedModelEdge) :
    candDirEdge d 1 = ⟨d.dst, rightHandInFace d.src d.dst d.src_ne_dst,
      (rightHandInFace_ne_right _ _ _).symm⟩ := by
  unfold candDirEdge; simp

lemma candDirEdge_invol (d : DirectedModelEdge) (side : Fin 2) :
    candDirEdge (candDirEdge d side) (1 - side) = d := by
  unfold candDirEdge; revert d side; decide

private lemma rightHandOutFace_congr {u₁ u₂ v₁ v₂ : Fin 4} (hu : u₁ = u₂) (hv : v₁ = v₂)
    {h₁ : u₁ ≠ v₁} {h₂ : u₂ ≠ v₂} :
    rightHandOutFace u₁ v₁ h₁ = rightHandOutFace u₂ v₂ h₂ := by subst hu hv; rfl

lemma candDirEdge_rightHand (d : DirectedModelEdge) (side : Fin 2) :
    let dc := candDirEdge d side; let f := rightHandOutFace d.src d.dst d.src_ne_dst
    rightHandOutFace dc.src dc.dst dc.src_ne_dst = f ∧
      rightHandInFace dc.src dc.dst dc.src_ne_dst = (if side = 0 then d.dst else d.src) ∧
      rightHandInFace dc.rev.src dc.rev.dst dc.rev.src_ne_dst = f ∧
      rightHandOutFace dc.rev.src dc.rev.dst dc.rev.src_ne_dst =
        (if side = 0 then d.dst else d.src) := by
  unfold candDirEdge; revert d side; decide

lemma candDirEdge_rev_mapPerm (d : DirectedModelEdge) (side : Fin 2)
    {π : Equiv.Perm (Fin 4)} (hπ : Equiv.Perm.sign π = -1) :
    candDirEdge ((candDirEdge d side).rev.mapPerm π) side = (d.mapPerm π).rev := by
  set dc := candDirEdge d side
  have hw : rightHandInFace (π dc.rev.src) (π dc.rev.dst) (π.injective.ne dc.rev.src_ne_dst) =
      π (if side = 0 then d.dst else d.src) :=
    (apply_rightHandOutFace_of_sign_eq_neg_one hπ dc.rev.src dc.rev.dst
      dc.rev.src_ne_dst).symm.trans (congrArg π (candDirEdge_rightHand d side).2.2.2)
  fin_cases side
  · exact DirectedModelEdge.ext hw (by simp [dc])
  · exact DirectedModelEdge.ext (by simp [dc]) hw

private noncomputable def retriBdryPartnerOfCand (σ : Tet) (dc : DirectedModelEdge)
    (side : Fin 2) : T.RetriTet :=
  let slot := T.edgeSlotOf σ dc.toModelEdge
  ⟨slot.1, if (T.edgeCycleStep slot.1 slot.2).2 = dc then 1 - side else side,
    .bdryTri (if (T.edgeCycleStep slot.1 slot.2).2 = dc then slot.2 else spinePrevFin slot.2)⟩

/-- Target tetrahedron across face `1` of `⟨e, side, .bdryTri i⟩`. -/
noncomputable def retriBdryPartner (e : T.Edge) (side : Fin 2) (i : Fin (T.valence e)) :
    T.RetriTet :=
  let p := T.edgeCycleStep e i
  T.retriBdryPartnerOfCand p.1 (candDirEdge p.2 side) side

lemma retriBdryPartner_step_next_prev (e : T.Edge) (side : Fin 2)
    (i : Fin (T.valence e)) {e' : T.Edge} {side' : Fin 2} {i' : Fin (T.valence e')}
    (h : T.retriBdryPartner e side i = ⟨e', side', .bdryTri i'⟩) :
    let p := T.edgeCycleStep e i; let f := rightHandOutFace p.2.src p.2.dst p.2.src_ne_dst
    let π := T.gluingPerm (p.1, f)
    (side' = 1 - side ∧ T.edgeCycleStep e' i' = (p.1, candDirEdge p.2 side)) ∨
      (side' = side ∧ T.edgeCycleStep e' i' =
          ((T.faceGluing (p.1, f)).1, (candDirEdge p.2 side).rev.mapPerm π) ∧
        T.edgeCycleStep e' (spineNextFin i') = (p.1, (candDirEdge p.2 side).rev)) := by
  set p := T.edgeCycleStep e i; set dc := candDirEdge p.2 side
  set slot := T.edgeSlotOf p.1 dc.toModelEdge
  dsimp only [retriBdryPartner, retriBdryPartnerOfCand] at h
  rcases T.retriTet_eq_iff.mp h with ⟨he_eq, hside_eq, htri_eq⟩
  change slot.1 = e' at he_eq
  change (if (T.edgeCycleStep slot.1 slot.2).2 = dc then 1 - side else side) = side' at hside_eq
  change HEq (SpineFaceTri.bdryTri
    (if (T.edgeCycleStep slot.1 slot.2).2 = dc then slot.2 else spinePrevFin slot.2))
    (SpineFaceTri.bdryTri i') at htri_eq
  have hstep := T.edgeSlotOf_step_dir p.1 dc
  by_cases hc : (T.edgeCycleStep slot.1 slot.2).2 = dc
  · simp only [hc, ↓reduceIte] at hside_eq htri_eq
    subst he_eq
    have hi_eq : slot.2 = i' := by cases eq_of_heq htri_eq; rfl
    subst hi_eq
    exact Or.inl ⟨hside_eq.symm, Prod.ext hstep.1 hc⟩
  · have hrev := hstep.2.resolve_left hc
    simp only [hc, ↓reduceIte] at hside_eq htri_eq
    subst he_eq
    have hi_eq : spinePrevFin slot.2 = i' := by cases eq_of_heq htri_eq; rfl
    subst hi_eq
    have hstep_j : T.edgeCycleStep slot.1 slot.2 = (p.1, dc.rev) := Prod.ext hstep.1 hrev
    have hprev := T.edgeCycleStep_spinePrevFin slot.1 slot.2; rw [hstep_j] at hprev
    have h1 : T.nextDirectedEdge.symm (p.1, dc.rev) =
        ((T.faceGluing (p.1, rightHandOutFace p.2.src p.2.dst p.2.src_ne_dst)).1,
          dc.rev.mapPerm
            (T.gluingPerm (p.1, rightHandOutFace p.2.src p.2.dst p.2.src_ne_dst))) := by
      rw [T.nextDirectedEdge_symm_eq, (candDirEdge_rightHand p.2 side).2.2.1]
    rw [spineNextFin_spinePrevFin]
    exact Or.inr ⟨hside_eq.symm, hprev.trans h1, hstep_j⟩

lemma retriBdryPartner_isBdry (e : T.Edge) (side : Fin 2) (i : Fin (T.valence e)) :
    ∃ e' side' i', T.retriBdryPartner e side i = ⟨e', side', .bdryTri i'⟩ := ⟨_, _, _, rfl⟩

lemma eq_or_dualGraph_adj_of_retriBdryPartner (e : T.Edge) (side : Fin 2)
    (i : Fin (T.valence e)) {e' : T.Edge} {side' : Fin 2} {i' : Fin (T.valence e')}
    (h : T.retriBdryPartner e side i = ⟨e', side', .bdryTri i'⟩) :
    (T.edgeCycleStep e i).1 = (T.edgeCycleStep e' i').1 ∨
      T.dualGraph.Adj (T.edgeCycleStep e i).1 (T.edgeCycleStep e' i').1 := by
  rcases T.retriBdryPartner_step_next_prev e side i h with ⟨_, hst⟩ | ⟨_, hst, _⟩
  · exact Or.inl (congrArg Prod.fst hst).symm
  · rw [congrArg Prod.fst hst]; exact T.eq_or_dualGraph_adj_of_faceGluing (Prod.eta _).symm

private lemma retriBdryPartnerOfCand_of_step {σ : Tet} {dc : DirectedModelEdge}
    (side : Fin 2) {e : T.Edge} {j : Fin (T.valence e)} (hσ : (T.edgeCycleStep e j).1 = σ)
    (hm : (T.edgeCycleStep e j).2.toModelEdge = dc.toModelEdge) :
    T.retriBdryPartnerOfCand σ dc side =
      ⟨e, if (T.edgeCycleStep e j).2 = dc then 1 - side else side,
        .bdryTri (if (T.edgeCycleStep e j).2 = dc then j else spinePrevFin j)⟩ := by
  dsimp only [retriBdryPartnerOfCand]; rw [T.edgeSlotOf_eq_of_step hσ hm]

private lemma retriBdryPartner_involutive_aux (e : T.Edge) (side : Fin 2)
    (i : Fin (T.valence e)) {e' : T.Edge} {side' : Fin 2} {i' : Fin (T.valence e')}
    (h : T.retriBdryPartner e side i = ⟨e', side', .bdryTri i'⟩) :
    T.retriBdryPartner e' side' i' = ⟨e, side, .bdryTri i⟩ := by
  set p := T.edgeCycleStep e i; set σ := p.1; set d := p.2
  set f := rightHandOutFace d.src d.dst d.src_ne_dst; set π := T.gluingPerm (σ, f)
  rcases T.retriBdryPartner_step_next_prev e side i h with ⟨hside', hstep⟩ | ⟨hside', hstep, _⟩
  · change T.retriBdryPartnerOfCand (T.edgeCycleStep e' i').1
      (candDirEdge (T.edgeCycleStep e' i').2 side') side' = _
    rw [congrArg Prod.fst hstep, congrArg Prod.snd hstep, hside', candDirEdge_invol,
      T.retriBdryPartnerOfCand_of_step (1 - side) (e := e) (j := i) rfl rfl]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), retriTet_eq_iff]
    exact ⟨rfl, by fin_cases side <;> rfl, HEq.rfl⟩
  · set σ' := (T.faceGluing (σ, f)).1
    have hnext_i : T.edgeCycleStep e (spineNextFin i) = (σ', d.mapPerm π) := by
      rw [T.edgeCycleStep_spineNextFin]; rfl
    change T.retriBdryPartnerOfCand (T.edgeCycleStep e' i').1
      (candDirEdge (T.edgeCycleStep e' i').2 side') side' = _
    rw [congrArg Prod.fst hstep, congrArg Prod.snd hstep, hside',
      candDirEdge_rev_mapPerm d side (T.gluingPerm_sign (σ, f)),
      T.retriBdryPartnerOfCand_of_step side (e := e) (j := spineNextFin i)
        (congrArg Prod.fst hnext_i)
        (by rw [congrArg Prod.snd hnext_i, DirectedModelEdge.toModelEdge_rev])]
    have hne : (T.edgeCycleStep e (spineNextFin i)).2 ≠ (d.mapPerm π).rev := by
      rw [hnext_i]; exact (DirectedModelEdge.rev_ne _).symm
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), spinePrevFin_spineNextFin]

private lemma retriBdryPartner_ne (e : T.Edge) (side : Fin 2) (i : Fin (T.valence e)) :
    T.retriBdryPartner e side i ≠ ⟨e, side, .bdryTri i⟩ := by
  intro h; set p := T.edgeCycleStep e i; set σ := p.1; set d := p.2
  set dc := candDirEdge d side; set f := rightHandOutFace d.src d.dst d.src_ne_dst
  set π := T.gluingPerm (σ, f)
  rcases T.retriBdryPartner_step_next_prev e side i h with ⟨hs, _⟩ | ⟨_, _, hnext⟩
  · exact (by fin_cases side <;> decide : side ≠ 1 - side) hs
  · rw [T.edgeCycleStep_spineNextFin] at hnext
    have hσ_eq : (T.faceGluing (σ, f)).1 = σ := congrArg Prod.fst hnext
    have hd_eq : d.mapPerm π = dc.rev := congrArg Prod.snd hnext
    have hs := congrArg DirectedModelEdge.src hd_eq
    have hd' := congrArg DirectedModelEdge.dst hd_eq
    simp only [DirectedModelEdge.src_mapPerm, DirectedModelEdge.dst_mapPerm] at hs hd'
    have hw0 := (apply_rightHandInFace_of_sign_eq_neg_one (T.gluingPerm_sign (σ, f))
      d.src d.dst d.src_ne_dst).trans (rightHandOutFace_congr hs hd' (h₂ := dc.rev.src_ne_dst))
    rw [rightHandOutFace_swap (u := dc.rev.dst) (v := dc.rev.src) dc.rev.src_ne_dst.symm] at hw0
    have hxs : π d.src ≠ f ∧ π d.dst ≠ f ∧ π (rightHandInFace d.src d.dst d.src_ne_dst) ≠ f := by
      fin_cases side
      · have hw' : π (rightHandInFace d.src d.dst d.src_ne_dst) = d.dst :=
          hw0.trans (by simp [dc])
        rw [hs, hd', hw']
        exact ⟨(rightHandOutFace_ne_left _ _ _).symm, rightHandInFace_ne_rightHandOutFace _ _ _,
          (rightHandOutFace_ne_right _ _ _).symm⟩
      · have hw' : π (rightHandInFace d.src d.dst d.src_ne_dst) = d.src :=
          hw0.trans (by simp [dc])
        rw [hs, hd', hw']
        exact ⟨rightHandInFace_ne_rightHandOutFace _ _ _, (rightHandOutFace_ne_right _ _ _).symm,
          (rightHandOutFace_ne_left _ _ _).symm⟩
    exact T.faceGluing_ne (σ, f) (Prod.ext hσ_eq ((T.gluingPerm_face (σ, f)).symm.trans
      (perm_fix_fourth hxs.1 hxs.2.1 hxs.2.2 (fin4_eq_or_rightHand d.src d.dst d.src_ne_dst))))

private noncomputable def retriFaceGluingFun (p : T.RetriTet × Fin 4) : T.RetriTet × Fin 4 :=
  Fin.cases (⟨p.1.1, 1 - p.1.2, p.1.3⟩, 0)
    (fun c ↦
      let s := sideTriVert p.1.2 c
      if hb : IsBdrySide p.1.3 s then
        match htri : p.1.3 with
        | .bdryTri i => (T.retriBdryPartner p.1.1 p.1.2 i, 1)
        | .transTri l => absurd (htri ▸ hb) (not_isBdrySide_transTri l s)
        | .wheelTri l => absurd (htri ▸ hb) (not_isBdrySide_wheelTri l s)
      else
        let q := interiorSidePartner ⟨(p.1.3, s), hb⟩
        (⟨p.1.1, p.1.2, q.1.1⟩, Fin.succ (sideTriVert p.1.2 q.1.2))) p.2

private lemma retriFaceGluingFun_zero (τ : T.RetriTet) :
    T.retriFaceGluingFun (τ, 0) = (⟨τ.edge, 1 - τ.side, τ.tri⟩, 0) := by
  unfold retriFaceGluingFun; rw [Fin.cases_zero]

private lemma retriFaceGluingFun_succ_bdry (e : T.Edge) (side : Fin 2)
    (i : Fin (T.valence e)) {c : Fin 3} (hc : sideTriVert side c = 0) :
    T.retriFaceGluingFun (⟨e, side, .bdryTri i⟩, Fin.succ c) =
      (T.retriBdryPartner e side i, 1) := by
  have hc0 : c = 0 := (sideTriVert_eq_zero_iff side c).mp hc; subst hc0
  rw [retriFaceGluingFun, Fin.cases_succ]; simp

private lemma retriFaceGluingFun_succ_interior (e : T.Edge) (side : Fin 2)
    (t : SpineFaceTri (T.valence e)) {c : Fin 3} (hb : ¬ IsBdrySide t (sideTriVert side c)) :
    T.retriFaceGluingFun (⟨e, side, t⟩, Fin.succ c) =
      let q := interiorSidePartner ⟨(t, sideTriVert side c), hb⟩
      (⟨e, side, q.1.1⟩, Fin.succ (sideTriVert side q.1.2)) := by
  rw [retriFaceGluingFun, Fin.cases_succ]; simp [hb]

private lemma retriFaceGluingFun_involutive : Function.Involutive T.retriFaceGluingFun := by
  rintro ⟨⟨e, side, t⟩, f⟩
  cases f using Fin.cases with
  | zero => simp [retriFaceGluingFun_zero]
  | succ c =>
    by_cases hb : IsBdrySide t (sideTriVert side c)
    · rw [isBdrySide_def] at hb; rcases hb with ⟨i, rfl, hs⟩
      have hc0 : c = 0 := (sideTriVert_eq_zero_iff side c).mp hs; subst hc0
      rcases T.retriBdryPartner_isBdry e side i with ⟨e', side', i', heq⟩
      rw [T.retriFaceGluingFun_succ_bdry e side i (sideTriVert_apply_zero side), heq,
        show (1 : Fin 4) = Fin.succ 0 by decide,
        T.retriFaceGluingFun_succ_bdry e' side' i' (sideTriVert_apply_zero side')]
      exact Prod.ext (T.retriBdryPartner_involutive_aux e side i heq) rfl
    · set q := interiorSidePartner ⟨(t, sideTriVert side c), hb⟩
      have hnot : ¬ IsBdrySide q.1.1 (sideTriVert side (sideTriVert side q.1.2)) := by
        rw [sideTriVert_apply_apply]; exact q.2
      rw [T.retriFaceGluingFun_succ_interior e side t hb]; dsimp only
      rw [T.retriFaceGluingFun_succ_interior e side q.1.1 hnot]; dsimp only
      have hq_sub : (⟨(q.1.1, sideTriVert side (sideTriVert side q.1.2)), hnot⟩ :
          SpineFaceInteriorSide (T.valence e)) = q := Subtype.ext (by simp)
      rw [hq_sub, interiorSidePartner_apply_apply]
      exact Prod.ext rfl (congrArg Fin.succ (sideTriVert_apply_apply side c))

/-- Fixed-point-free face-pairing involution on `T.RetriTet × Fin 4`. -/
noncomputable def retriFaceGluing : T.RetriTet × Fin 4 ≃ T.RetriTet × Fin 4 :=
  T.retriFaceGluingFun_involutive.toPerm

lemma retriFaceGluing_involutive : Function.Involutive T.retriFaceGluing :=
  T.retriFaceGluingFun_involutive

@[simp] lemma retriFaceGluing_zero (τ : T.RetriTet) :
    T.retriFaceGluing (τ, 0) = (⟨τ.edge, 1 - τ.side, τ.tri⟩, 0) := by
  unfold retriFaceGluing; exact T.retriFaceGluingFun_zero τ

@[simp] lemma retriFaceGluing_succ_bdry (e : T.Edge) (side : Fin 2)
    (i : Fin (T.valence e)) {c : Fin 3} (hc : sideTriVert side c = 0) :
    T.retriFaceGluing (⟨e, side, .bdryTri i⟩, Fin.succ c) = (T.retriBdryPartner e side i, 1) := by
  unfold retriFaceGluing; exact T.retriFaceGluingFun_succ_bdry e side i hc

@[simp] lemma retriFaceGluing_one_bdry (e : T.Edge) (side : Fin 2)
    (i : Fin (T.valence e)) :
    T.retriFaceGluing (⟨e, side, .bdryTri i⟩, 1) = (T.retriBdryPartner e side i, 1) := by
  rw [show (1 : Fin 4) = Fin.succ 0 by decide]
  exact T.retriFaceGluing_succ_bdry e side i (sideTriVert_apply_zero side)

@[simp] lemma retriFaceGluing_succ_interior (e : T.Edge) (side : Fin 2)
    (t : SpineFaceTri (T.valence e)) {c : Fin 3} (hb : ¬ IsBdrySide t (sideTriVert side c)) :
    T.retriFaceGluing (⟨e, side, t⟩, Fin.succ c) =
      let q := interiorSidePartner ⟨(t, sideTriVert side c), hb⟩
      (⟨e, side, q.1.1⟩, Fin.succ (sideTriVert side q.1.2)) := by
  unfold retriFaceGluing; exact T.retriFaceGluingFun_succ_interior e side t hb

lemma retriFaceGluing_ne (p : T.RetriTet × Fin 4) : T.retriFaceGluing p ≠ p := by
  rcases p with ⟨⟨e, side, t⟩, f⟩; intro h
  cases f using Fin.cases with
  | zero =>
    simp only [retriFaceGluing_zero, Prod.mk.injEq, retriTet_eq_iff] at h
    exact (by fin_cases side <;> decide : (1 - side : Fin 2) ≠ side) h.1.2.1
  | succ c =>
    by_cases hb : IsBdrySide t (sideTriVert side c)
    · rw [isBdrySide_def] at hb; rcases hb with ⟨i, rfl, hs⟩
      rw [T.retriFaceGluing_succ_bdry e side i hs] at h
      exact T.retriBdryPartner_ne e side i (congrArg Prod.fst h)
    · rw [T.retriFaceGluing_succ_interior e side t hb] at h
      set q := interiorSidePartner ⟨(t, sideTriVert side c), hb⟩
      have htri : q.1.1 = t := eq_of_heq (T.retriTet_eq_iff.mp (congrArg Prod.fst h)).2.2
      have hs : q.1.2 = sideTriVert side c := by
        simpa [sideTriVert_apply_apply] using
          congrArg (sideTriVert side) (Fin.succ_inj.mp (congrArg Prod.snd h))
      exact interiorSidePartner_ne ⟨(t, sideTriVert side c), hb⟩ (Subtype.ext (Prod.ext htri hs))

/-- Simplicial orientation-reversing gluing permutations on `T.RetriTet × Fin 4`. -/
noncomputable def retriGluingPerm (p : T.RetriTet × Fin 4) : Equiv.Perm (Fin 4) :=
  Fin.cases (Equiv.swap 2 3)
    (fun c ↦
      let s := sideTriVert p.1.2 c
      if hb : IsBdrySide p.1.3 s then Equiv.swap 2 3
      else
        let q := interiorSidePartner ⟨(p.1.3, s), hb⟩
        faceFrame p.1.2 q.1.2 * Equiv.swap (2 : Fin 4) 3 * (faceFrame p.1.2 s).symm) p.2

@[simp] lemma retriGluingPerm_zero (τ : T.RetriTet) :
    T.retriGluingPerm (τ, 0) = Equiv.swap 2 3 := by unfold retriGluingPerm; rfl

@[simp] lemma retriGluingPerm_succ_bdry (τ : T.RetriTet) {c : Fin 3}
    (hb : IsBdrySide τ.tri (sideTriVert τ.side c)) :
    T.retriGluingPerm (τ, Fin.succ c) = Equiv.swap 2 3 := by unfold retriGluingPerm; simp [hb]

@[simp] lemma retriGluingPerm_one_bdry (e : T.Edge) (side : Fin 2)
    (i : Fin (T.valence e)) :
    T.retriGluingPerm (⟨e, side, .bdryTri i⟩, 1) = Equiv.swap 2 3 := by
  rw [show (1 : Fin 4) = Fin.succ 0 by decide]
  exact T.retriGluingPerm_succ_bdry _ (by simp [sideTriVert_apply_zero])

@[simp] lemma retriGluingPerm_succ_interior (τ : T.RetriTet) {c : Fin 3}
    (hb : ¬ IsBdrySide τ.tri (sideTriVert τ.side c)) :
    T.retriGluingPerm (τ, Fin.succ c) =
      let s := sideTriVert τ.side c; let q := interiorSidePartner ⟨(τ.tri, s), hb⟩
      faceFrame τ.side q.1.2 * Equiv.swap (2 : Fin 4) 3 * (faceFrame τ.side s).symm := by
  unfold retriGluingPerm; simp [hb]

lemma retriGluingPerm_apply_zero (p : T.RetriTet × Fin 4) :
    T.retriGluingPerm p 0 = 0 := by
  rcases p with ⟨τ, f⟩
  cases f using Fin.cases with
  | zero => rw [T.retriGluingPerm_zero]; decide
  | succ c =>
    by_cases hb : IsBdrySide τ.tri (sideTriVert τ.side c)
    · rw [T.retriGluingPerm_succ_bdry _ hb]; decide
    · rw [T.retriGluingPerm_succ_interior _ hb]; exact faceFrame_interior_zero _ _ _

lemma retriGluingPerm_face (p : T.RetriTet × Fin 4) :
    T.retriGluingPerm p p.2 = (T.retriFaceGluing p).2 := by
  rcases p with ⟨⟨e, side, t⟩, f⟩
  cases f using Fin.cases with
  | zero => rw [T.retriFaceGluing_zero, T.retriGluingPerm_zero]; dsimp only; decide
  | succ c =>
    by_cases hb : IsBdrySide t (sideTriVert side c)
    · rw [isBdrySide_def] at hb; rcases hb with ⟨i, rfl, hs⟩
      have hc0 : c = 0 := (sideTriVert_eq_zero_iff side c).mp hs; subst hc0
      rw [T.retriGluingPerm_succ_bdry _ (by simp [hs]),
        T.retriFaceGluing_succ_bdry _ _ _ hs]
      dsimp only; decide
    · rw [T.retriGluingPerm_succ_interior _ hb, T.retriFaceGluing_succ_interior _ _ _ hb]
      dsimp only
      have h := faceFrame_interior_face side (sideTriVert side c)
        (interiorSidePartner ⟨(t, sideTriVert side c), hb⟩).1.2
      rwa [sideTriVert_apply_apply] at h

lemma retriGluingPerm_symm (p : T.RetriTet × Fin 4) :
    T.retriGluingPerm (T.retriFaceGluing p) = (T.retriGluingPerm p).symm := by
  rcases p with ⟨⟨e, side, t⟩, f⟩
  cases f using Fin.cases with
  | zero => simp
  | succ c =>
    by_cases hb : IsBdrySide t (sideTriVert side c)
    · rw [isBdrySide_def] at hb; rcases hb with ⟨i, rfl, hs⟩
      have hc0 : c = 0 := (sideTriVert_eq_zero_iff side c).mp hs; subst hc0
      rcases T.retriBdryPartner_isBdry e side i with ⟨e', side', i', heq⟩
      rw [T.retriFaceGluing_succ_bdry _ _ _ hs, heq, T.retriGluingPerm_succ_bdry _ (by simp),
        show (1 : Fin 4) = Fin.succ 0 by decide,
        T.retriGluingPerm_succ_bdry _ (by simp [sideTriVert_apply_zero])]
      simp
    · set q := interiorSidePartner ⟨(t, sideTriVert side c), hb⟩
      have hnot : ¬ IsBdrySide q.1.1 (sideTriVert side (sideTriVert side q.1.2)) := by
        rw [sideTriVert_apply_apply]; exact q.2
      rw [T.retriFaceGluing_succ_interior _ _ _ hb]; dsimp only
      rw [T.retriGluingPerm_succ_interior _ hnot, T.retriGluingPerm_succ_interior _ hb]
      dsimp only
      have hq_sub : (⟨(q.1.1, sideTriVert side (sideTriVert side q.1.2)), hnot⟩ :
          SpineFaceInteriorSide (T.valence e)) = q := Subtype.ext (by simp)
      rw [hq_sub, interiorSidePartner_apply_apply]
      simp only [sideTriVert_apply_apply, ← Equiv.Perm.inv_def, mul_inv_rev, inv_inv,
        show (Equiv.swap (2 : Fin 4) 3)⁻¹ = Equiv.swap 2 3 by decide, mul_assoc]

lemma retriGluingPerm_sign (p : T.RetriTet × Fin 4) :
    Equiv.Perm.sign (T.retriGluingPerm p) = -1 := by
  rcases p with ⟨⟨e, side, t⟩, f⟩
  cases f using Fin.cases with
  | zero => rw [T.retriGluingPerm_zero]; decide
  | succ c =>
    by_cases hb : IsBdrySide t (sideTriVert side c)
    · rw [T.retriGluingPerm_succ_bdry _ hb]; decide
    · rw [T.retriGluingPerm_succ_interior _ hb]; exact sign_faceFrame_interior _ _ _

end Triangulation3D

/-! ### 4. Vertex Classification, Slot Vertex Invariance, and `retri_no_edge_fold` -/

/-- Definition 8 (`retriangulate.tex`, lines 63–69): the 3 vertex types of $\mathcal{T}^\ast$. -/
inductive RetriVertexType : Type
  | origVertex | spineBoundary | spineInterior
  deriving DecidableEq

/-- Canonical equivalence `RetriVertexType ≃ Fin 3`. -/
def retriVertexTypeEquiv : RetriVertexType ≃ Fin 3 where
  toFun | .origVertex => 0 | .spineBoundary => 1 | .spineInterior => 2
  invFun | 0 => .origVertex | 1 => .spineBoundary | 2 => .spineInterior
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeRetriVertexType : Fintype RetriVertexType :=
  Fintype.ofEquiv _ retriVertexTypeEquiv.symm

namespace Triangulation3D

variable {Tet : Type*} [Fintype Tet] [DecidableEq Tet] (T : Triangulation3D Tet)

/-- Classification of the vertices of $\mathcal{T}^\ast$ (`retriangulate.tex`, Definition 8 and
Lemma 14). -/
inductive RetriVert : Type _
  | orig (a : T.Vertex)
  | boundary (σ : Tet)
  | faceRing (e : T.Edge) (ℓ : Fin (spineRingCount (T.valence e)))
  | faceCenter (e : T.Edge)

/-- Definition 8 type of a vertex in `T.RetriVert`. -/
def retriVertexType : T.RetriVert → RetriVertexType
  | .orig _ => .origVertex | .boundary _ => .spineBoundary
  | .faceRing _ _ => .spineInterior | .faceCenter _ => .spineInterior

/-- Sum equivalence
`(T.Vertex ⊕ Tet) ⊕ (Σ e : T.Edge, Option (Fin (spineRingCount (T.valence e)))) ≃ T.RetriVert`. -/
def retriVertEquiv :
    (T.Vertex ⊕ Tet) ⊕ (Σ e : T.Edge, Option (Fin (spineRingCount (T.valence e)))) ≃
      T.RetriVert where
  toFun
    | .inl (.inl a) => .orig a | .inl (.inr σ) => .boundary σ
    | .inr ⟨e, some ℓ⟩ => .faceRing e ℓ | .inr ⟨e, none⟩ => .faceCenter e
  invFun
    | .orig a => .inl (.inl a) | .boundary σ => .inl (.inr σ)
    | .faceRing e ℓ => .inr ⟨e, some ℓ⟩ | .faceCenter e => .inr ⟨e, none⟩
  left_inv := by rintro ((a | σ) | ⟨e, (_ | ℓ)⟩) <;> rfl
  right_inv := by rintro (a | σ | ⟨e, ℓ⟩ | e) <;> rfl

instance instDecidableEqRetriVert : DecidableEq T.RetriVert := by
  let _ := instDecidableEqConnectedComponent T.vertexGraph
  let _ := instDecidableEqConnectedComponent T.edgeGraph
  exact Equiv.decidableEq T.retriVertEquiv.symm

instance instFintypeRetriVert : Fintype T.RetriVert := Fintype.ofEquiv _ T.retriVertEquiv

/-- Map from spine 2-face vertices of `F_e` to `T.RetriVert`. -/
noncomputable def retriSpineVert (e : T.Edge) : SpineFaceVert (T.valence e) → T.RetriVert
  | .center => .faceCenter e | .ring ℓ => .faceRing e ℓ
  | .bdry i => .boundary (T.edgeCycleStep e i).1

@[simp] lemma retriSpineVert_center (e : T.Edge) :
    T.retriSpineVert e .center = .faceCenter e := by unfold retriSpineVert; rfl
@[simp] lemma retriSpineVert_ring (e : T.Edge) (ℓ : Fin (spineRingCount (T.valence e))) :
    T.retriSpineVert e (.ring ℓ) = .faceRing e ℓ := by unfold retriSpineVert; rfl
@[simp] lemma retriSpineVert_bdry (e : T.Edge) (i : Fin (T.valence e)) :
    T.retriSpineVert e (.bdry i) = .boundary (T.edgeCycleStep e i).1 := by
  unfold retriSpineVert; rfl

/-- Target vertex in `T.RetriVert` of a model tetrahedron corner `(τ, f) : T.RetriTet × Fin 4`. -/
noncomputable def retriSlotVertex (p : T.RetriTet × Fin 4) : T.RetriVert :=
  Fin.cases
    (.orig (if p.1.side = 0 then T.directedEdgeSrc (T.directedEdgeQuot (T.edgeCycleRep p.1.edge))
            else T.directedEdgeDst (T.directedEdgeQuot (T.edgeCycleRep p.1.edge))))
    (fun c ↦ T.retriSpineVert p.1.edge (p.1.tri.verts (sideTriVert p.1.side c))) p.2

@[simp] lemma retriSlotVertex_zero (τ : T.RetriTet) :
    T.retriSlotVertex (τ, 0) =
      .orig (if τ.side = 0 then T.directedEdgeSrc (T.directedEdgeQuot (T.edgeCycleRep τ.edge))
             else T.directedEdgeDst (T.directedEdgeQuot (T.edgeCycleRep τ.edge))) := by
  unfold retriSlotVertex; rfl

@[simp] lemma retriSlotVertex_succ (τ : T.RetriTet) (c : Fin 3) :
    T.retriSlotVertex (τ, Fin.succ c) =
      T.retriSpineVert τ.edge (τ.tri.verts (sideTriVert τ.side c)) := by
  rw [retriSlotVertex, Fin.cases_succ]

lemma faceFrame_interior_succ_verts {k : ℕ} (side : Fin 2) (t : SpineFaceTri k)
    (s : Fin 3) (hb : ¬ IsBdrySide t s) (cx : Fin 3) (hcx : sideTriVert side cx ≠ s) :
    let q := interiorSidePartner ⟨(t, s), hb⟩
    ∃ cy : Fin 3,
      (faceFrame side q.1.2 * Equiv.swap (2 : Fin 4) 3 * (faceFrame side s).symm) (Fin.succ cx) =
        Fin.succ cy ∧ q.1.1.verts (sideTriVert side cy) = t.verts (sideTriVert side cx) := by
  dsimp only; set q := interiorSidePartner ⟨(t, s), hb⟩
  have hv := interiorSidePartner_verts ⟨(t, s), hb⟩
  have hne : sideTriVert side cx = spineNextFin s ∨ sideTriVert side cx = spinePrevFin s := by
    rw [spineNextFin_eq_fin3Next, spinePrevFin_eq_fin3Prev]; clear t hb q hv
    unfold sideTriVert; revert side cx s hcx; decide
  rcases hne with hnext | hprev
  · refine ⟨sideTriVert side (spinePrevFin q.1.2), ?_, ?_⟩
    · rw [show cx = sideTriVert side (spineNextFin s) by rw [← hnext, sideTriVert_apply_apply]]
      exact faceFrame_interior_next side s q.1.2
    · rw [sideTriVert_apply_apply, hnext]; exact hv.2
  · refine ⟨sideTriVert side (spineNextFin q.1.2), ?_, ?_⟩
    · rw [show cx = sideTriVert side (spinePrevFin s) by rw [← hprev, sideTriVert_apply_apply]]
      exact faceFrame_interior_prev side s q.1.2
    · rw [sideTriVert_apply_apply, hprev]; exact hv.1

private lemma retriSlotVertex_bdryPartner (e : T.Edge) (side : Fin 2) (i : Fin (T.valence e)) :
    T.retriSlotVertex (T.retriBdryPartner e side i, 0) =
      T.retriSlotVertex (⟨e, side, .bdryTri i⟩, 0) ∧
    T.retriSlotVertex (T.retriBdryPartner e side i, 3) =
      T.retriSlotVertex (⟨e, side, .bdryTri i⟩, 2) ∧
    T.retriSlotVertex (T.retriBdryPartner e side i, 2) =
      T.retriSlotVertex (⟨e, side, .bdryTri i⟩, 3) := by
  rcases T.retriBdryPartner_isBdry e side i with ⟨e', side', i', heq⟩; rw [heq]
  set p := T.edgeCycleStep e i
  rcases T.retriBdryPartner_step_next_prev e side i heq with
    ⟨hside', hstep⟩ | ⟨hside', hstep, hnext⟩
  · have hσ' : (T.edgeCycleStep e' i').1 = p.1 := by rw [hstep]
    have hσn : (T.edgeCycleStep e' (spineNextFin i')).1 =
        (T.edgeCycleStep e (spineNextFin i)).1 := by
      rw [T.edgeCycleStep_spineNextFin, hstep, T.edgeCycleStep_spineNextFin,
        T.nextDirectedEdge_fst, T.nextDirectedEdge_fst, (candDirEdge_rightHand p.2 side).1]
    refine ⟨?_, ?_, ?_⟩
    · simp only [retriSlotVertex_zero, hside']; fin_cases side
      · simp [← T.directedEdgeDst_edgeCycleStep e' i', hstep,
          ← T.directedEdgeSrc_edgeCycleStep e i]
      · simp [← T.directedEdgeSrc_edgeCycleStep e' i', hstep,
          ← T.directedEdgeDst_edgeCycleStep e i]
    all_goals
      simp only [show (3 : Fin 4) = Fin.succ 2 by decide, show (2 : Fin 4) = Fin.succ 1 by decide,
        retriSlotVertex_succ, hside']; fin_cases side <;> simp [hσ', hσn, p]
  · have hσ' : (T.edgeCycleStep e' i').1 = (T.edgeCycleStep e (spineNextFin i)).1 := by
      rw [hstep, T.edgeCycleStep_spineNextFin, T.nextDirectedEdge_fst]
    have hσn : (T.edgeCycleStep e' (spineNextFin i')).1 = p.1 := by rw [hnext]
    refine ⟨?_, ?_, ?_⟩
    · simp only [retriSlotVertex_zero, hside']; fin_cases side
      · simp [← T.directedEdgeSrc_edgeCycleStep e' (spineNextFin i'), hnext,
          ← T.directedEdgeSrc_edgeCycleStep e i]
      · simp [← T.directedEdgeDst_edgeCycleStep e' (spineNextFin i'), hnext,
          ← T.directedEdgeDst_edgeCycleStep e i]
    all_goals
      simp only [show (3 : Fin 4) = Fin.succ 2 by decide, show (2 : Fin 4) = Fin.succ 1 by decide,
        retriSlotVertex_succ, hside']; fin_cases side <;> simp [hσ', hσn, p]

lemma retriSlotVertex_faceGluing (p : T.RetriTet × Fin 4) {x : Fin 4} (hx : x ≠ p.2) :
    T.retriSlotVertex ((T.retriFaceGluing p).1, T.retriGluingPerm p x) =
      T.retriSlotVertex (p.1, x) := by
  rcases p with ⟨⟨e, side, t⟩, f⟩
  cases f using Fin.cases with
  | zero =>
    cases x using Fin.cases with
    | zero => exact absurd rfl hx
    | succ cx =>
      rw [T.retriFaceGluing_zero, T.retriGluingPerm_zero, swap_two_three_succ]
      simp [sideTriVert_one_minus]
  | succ c =>
    by_cases hb : IsBdrySide t (sideTriVert side c)
    · rw [isBdrySide_def] at hb; rcases hb with ⟨i, rfl, hs⟩
      have hc0 : c = 0 := (sideTriVert_eq_zero_iff side c).mp hs; subst hc0
      rw [T.retriFaceGluing_succ_bdry _ _ _ hs, T.retriGluingPerm_succ_bdry _ (by simp)]
      fin_cases x
      · exact (T.retriSlotVertex_bdryPartner e side i).1
      · exact absurd rfl hx
      · exact (T.retriSlotVertex_bdryPartner e side i).2.1
      · exact (T.retriSlotVertex_bdryPartner e side i).2.2
    · rw [T.retriFaceGluing_succ_interior _ _ _ hb, T.retriGluingPerm_succ_interior _ hb]
      dsimp only
      cases x using Fin.cases with
      | zero => simp [faceFrame_interior_zero]
      | succ cx =>
        have hcx : sideTriVert side cx ≠ sideTriVert side c := fun heq ↦
          hx (congrArg Fin.succ ((sideTriVert side).injective heq))
        obtain ⟨cy, hperm, hvert⟩ :=
          faceFrame_interior_succ_verts side t (sideTriVert side c) hb cx hcx
        rw [hperm]; simp only [retriSlotVertex_succ, hvert]

/-- Right-hand cyclic successor equivalence around directed edges of `T.retriangulate`. -/
noncomputable def retriNext : T.RetriTet × DirectedModelEdge ≃ T.RetriTet × DirectedModelEdge :=
  triNextDirectedEdge T.retriFaceGluing T.retriFaceGluing_involutive T.retriGluingPerm
    T.retriGluingPerm_face T.retriGluingPerm_symm T.retriGluingPerm_sign

lemma retriNext_def :
    T.retriNext = triNextDirectedEdge T.retriFaceGluing T.retriFaceGluing_involutive
      T.retriGluingPerm T.retriGluingPerm_face T.retriGluingPerm_symm
      T.retriGluingPerm_sign := by rfl

/-- Directed edge-identification graph of `T.retriangulate`. -/
noncomputable def retriDG : SimpleGraph (T.RetriTet × DirectedModelEdge) :=
  permOrbitGraph T.retriNext

lemma retriDG_def : T.retriDG = permOrbitGraph T.retriNext := by rfl

lemma retriNext_fst (τ : T.RetriTet) (d : DirectedModelEdge) :
    (T.retriNext (τ, d)).1 =
      (T.retriFaceGluing (τ, rightHandOutFace d.src d.dst d.src_ne_dst)).1 := by rfl

lemma retriNext_snd (τ : T.RetriTet) (d : DirectedModelEdge) :
    (T.retriNext (τ, d)).2 =
      d.mapPerm (T.retriGluingPerm (τ, rightHandOutFace d.src d.dst d.src_ne_dst)) := by rfl

lemma retriNext_symm_eq (τ : T.RetriTet) (d : DirectedModelEdge) :
    T.retriNext.symm (τ, d) =
      ((T.retriFaceGluing (τ, rightHandInFace d.src d.dst d.src_ne_dst)).1,
        d.mapPerm (T.retriGluingPerm (τ, rightHandInFace d.src d.dst d.src_ne_dst))) := by rfl

private inductive RetriEdgeInvariant (T : Triangulation3D Tet) : Type _
  | srcZero
  | dstZero
  | innerVert (e : T.Edge) (v₁ v₂ : SpineFaceVert (T.valence e))
  | bdryOuter (q : Tet × Fin 4)

lemma fin3_cases_eq (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;> simp

/-- Predecessor `c - 1` in `Fin 3` for a nonzero vertex `c ≠ 0` of `Fin 4`. -/
def fin4Pred {c : Fin 4} (_hc : c ≠ 0) : Fin 3 := ⟨c.1 - 1, by omega⟩

lemma val_fin4Pred {c : Fin 4} (hc : c ≠ 0) : (fin4Pred hc).1 = c.1 - 1 := by rfl

@[simp] lemma fin_succ_fin4Pred {c : Fin 4} (hc : c ≠ 0) : Fin.succ (fin4Pred hc) = c := by
  ext; simp [fin4Pred]; omega

@[simp] lemma fin4Pred_succ (c : Fin 3) (h : Fin.succ c ≠ 0 := Fin.succ_ne_zero c) :
    fin4Pred h = c := by
  ext; simp [val_fin4Pred]

lemma fin4Pred_inj {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    fin4Pred ha ≠ fin4Pred hb := fun h ↦
  hab ((fin_succ_fin4Pred ha).symm.trans ((congrArg Fin.succ h).trans (fin_succ_fin4Pred hb)))

private noncomputable def retriEdgeInvariant (x : T.RetriTet × DirectedModelEdge) :
    RetriEdgeInvariant T :=
  if hs : x.2.src = 0 then .srcZero
  else if hd : x.2.dst = 0 then .dstZero
  else
    match x.1.tri with
    | .bdryTri i =>
      if (x.2.src = 2 ∧ x.2.dst = 3) ∨ (x.2.src = 3 ∧ x.2.dst = 2) then
        let p := T.edgeCycleStep x.1.edge i
        let f := rightHandOutFace p.2.src p.2.dst p.2.src_ne_dst
        if decide ((x.1.side = 0) ↔ (x.2.src = 2)) then .bdryOuter (p.1, f)
        else .bdryOuter (T.faceGluing (p.1, f))
      else
        .innerVert x.1.edge
          ((SpineFaceTri.bdryTri i).verts (sideTriVert x.1.side (fin4Pred hs)))
          ((SpineFaceTri.bdryTri i).verts (sideTriVert x.1.side (fin4Pred hd)))
    | .transTri l =>
      .innerVert x.1.edge
        ((SpineFaceTri.transTri l).verts (sideTriVert x.1.side (fin4Pred hs)))
        ((SpineFaceTri.transTri l).verts (sideTriVert x.1.side (fin4Pred hd)))
    | .wheelTri l =>
      .innerVert x.1.edge
        ((SpineFaceTri.wheelTri l).verts (sideTriVert x.1.side (fin4Pred hs)))
        ((SpineFaceTri.wheelTri l).verts (sideTriVert x.1.side (fin4Pred hd)))

private lemma retriEdgeInvariant_innerVert {τ : T.RetriTet} {d : DirectedModelEdge}
    (hs : d.src ≠ 0) (hd : d.dst ≠ 0)
    (hno : ¬ (∃ i, τ.tri = .bdryTri i ∧
      ((d.src = 2 ∧ d.dst = 3) ∨ (d.src = 3 ∧ d.dst = 2)))) :
    T.retriEdgeInvariant (τ, d) =
      .innerVert τ.edge
        (τ.tri.verts (sideTriVert τ.side (fin4Pred hs)))
        (τ.tri.verts (sideTriVert τ.side (fin4Pred hd))) := by
  simp only [retriEdgeInvariant, hs, hd, ↓reduceDIte]
  cases htri : τ.tri with
  | bdryTri i =>
    have hnot : ¬ ((d.src = 2 ∧ d.dst = 3) ∨ (d.src = 3 ∧ d.dst = 2)) :=
      fun h ↦ hno ⟨i, htri, h⟩
    simp only [hnot, ↓reduceIte]
  | transTri _ => rfl
  | wheelTri _ => rfl

private lemma retriEdgeInvariant_bdryOuter {e : T.Edge} {side : Fin 2}
    {i : Fin (T.valence e)} {d : DirectedModelEdge}
    (hs : d.src ≠ 0) (hd : d.dst ≠ 0)
    (hb : (d.src = 2 ∧ d.dst = 3) ∨ (d.src = 3 ∧ d.dst = 2)) :
    T.retriEdgeInvariant (⟨e, side, .bdryTri i⟩, d) =
      let p := T.edgeCycleStep e i
      let f := rightHandOutFace p.2.src p.2.dst p.2.src_ne_dst
      if decide ((side = 0) ↔ (d.src = 2)) then .bdryOuter (p.1, f)
      else .bdryOuter (T.faceGluing (p.1, f)) := by
  simp only [retriEdgeInvariant, hs, hd, hb, ↓reduceDIte, ↓reduceIte]

private lemma decide_side_flip_eq_32 (side : Fin 2) :
    decide ((1 - side = 0) ↔ ((3 : Fin 4) = 2)) =
      decide ((side = 0) ↔ ((2 : Fin 4) = 2)) := by
  revert side; decide

private lemma decide_side_flip_eq_23 (side : Fin 2) :
    decide ((1 - side = 0) ↔ ((2 : Fin 4) = 2)) =
      decide ((side = 0) ↔ ((3 : Fin 4) = 2)) := by
  revert side; decide

private lemma decide_side_swap23 (side : Fin 2) :
    decide ((side = 0) ↔ ((3 : Fin 4) = 2)) = !decide ((side = 0) ↔ ((2 : Fin 4) = 2)) := by
  revert side; decide

private lemma decide_side_swap32 (side : Fin 2) :
    decide ((side = 0) ↔ ((2 : Fin 4) = 2)) = !decide ((side = 0) ↔ ((3 : Fin 4) = 2)) := by
  revert side; decide

private lemma thirdFin3_ne (a b : Fin 3) (hab : a ≠ b) (h : b = fin3Next a) :
    thirdFin3 a b ≠ a ∧ thirdFin3 a b ≠ b := by
  revert a b hab h; decide

private lemma sideTriVert_one_or_two (side : Fin 2) {s : Fin 3} (hs : s = 1 ∨ s = 2) :
    sideTriVert side s = 1 ∨ sideTriVert side s = 2 := by
  rcases hs with rfl | rfl <;> unfold sideTriVert <;> revert side <;> decide

private lemma fin3_zero_of_ne_one_or_two {a b s : Fin 3} (hs : s = 1 ∨ s = 2)
    (ha : a ≠ s) (hb : b ≠ s) (hab : a ≠ b) : a = 0 ∨ b = 0 := by
  rcases hs with rfl | rfl <;> revert a b ha hb hab <;> decide

private lemma swap12_eq_two_three_cases {a b : Fin 3}
    (h : (Fin.succ (Equiv.swap (1 : Fin 3) 2 a) = 2 ∧
        Fin.succ (Equiv.swap (1 : Fin 3) 2 b) = 3) ∨
      (Fin.succ (Equiv.swap (1 : Fin 3) 2 a) = 3 ∧
        Fin.succ (Equiv.swap (1 : Fin 3) 2 b) = 2)) :
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
  revert a b h; decide

private lemma retriNext_retriEdgeInvariant (x : T.RetriTet × DirectedModelEdge) :
    T.retriEdgeInvariant (T.retriNext x) = T.retriEdgeInvariant x := by
  rcases x with ⟨⟨e, side, t⟩, d⟩
  have hsrc0 : (T.retriNext (⟨e, side, t⟩, d)).2.src = 0 ↔ d.src = 0 := by
    rw [retriNext_snd, DirectedModelEdge.src_mapPerm]
    nth_rw 1 [← T.retriGluingPerm_apply_zero
      (⟨e, side, t⟩, rightHandOutFace d.src d.dst d.src_ne_dst)]
    exact (T.retriGluingPerm _).injective.eq_iff
  have hdst0 : (T.retriNext (⟨e, side, t⟩, d)).2.dst = 0 ↔ d.dst = 0 := by
    rw [retriNext_snd, DirectedModelEdge.dst_mapPerm]
    nth_rw 1 [← T.retriGluingPerm_apply_zero
      (⟨e, side, t⟩, rightHandOutFace d.src d.dst d.src_ne_dst)]
    exact (T.retriGluingPerm _).injective.eq_iff
  by_cases hs : d.src = 0
  · have hs' : (T.retriNext (⟨e, side, t⟩, d)).2.src = 0 := hsrc0.mpr hs
    simp only [retriEdgeInvariant, hs, hs', ↓reduceDIte]
  · by_cases hd : d.dst = 0
    · have hs' : (T.retriNext (⟨e, side, t⟩, d)).2.src ≠ 0 := mt hsrc0.mp hs
      have hd' : (T.retriNext (⟨e, side, t⟩, d)).2.dst = 0 := hdst0.mpr hd
      simp only [retriEdgeInvariant, hs, hs', hd, hd', ↓reduceDIte]
    · have hs' : (T.retriNext (⟨e, side, t⟩, d)).2.src ≠ 0 := mt hsrc0.mp hs
      have hd' : (T.retriNext (⟨e, side, t⟩, d)).2.dst ≠ 0 := mt hdst0.mp hd
      let c₁ := fin4Pred hs; let c₂ := fin4Pred hd
      have hc₁ : Fin.succ c₁ = d.src := fin_succ_fin4Pred hs
      have hc₂ : Fin.succ c₂ = d.dst := fin_succ_fin4Pred hd
      have hne : c₁ ≠ c₂ := fin4Pred_inj hs hd d.src_ne_dst
      by_cases hbo : ∃ i, t = .bdryTri i ∧
          ((d.src = 2 ∧ d.dst = 3) ∨ (d.src = 3 ∧ d.dst = 2))
      · rcases hbo with ⟨i, rfl, h23⟩
        rw [T.retriEdgeInvariant_bdryOuter hs hd h23]
        rcases h23 with ⟨hs2, hd3⟩ | ⟨hs3, hd2⟩
        · have hf : rightHandOutFace d.src d.dst d.src_ne_dst = 1 := by
            rw [show d = ⟨2, 3, by decide⟩ from DirectedModelEdge.ext hs2 hd3]; decide
          have hr_fst : (T.retriNext (⟨e, side, .bdryTri i⟩, d)).1 =
              T.retriBdryPartner e side i := by
            rw [retriNext_fst, hf, show (1 : Fin 4) = Fin.succ 0 by decide,
              T.retriFaceGluing_succ_bdry e side i (sideTriVert_apply_zero side)]
          have hr_snd : (T.retriNext (⟨e, side, .bdryTri i⟩, d)).2 = ⟨3, 2, by decide⟩ := by
            ext <;> rw [retriNext_snd, hf, show (1 : Fin 4) = Fin.succ 0 by decide,
              T.retriGluingPerm_succ_bdry _ (by simp [sideTriVert_apply_zero])]
            · simp [hs2]
            · simp [hd3]
          rcases T.retriBdryPartner_isBdry e side i with ⟨e', side', i', heq⟩
          have hη : T.retriNext (⟨e, side, .bdryTri i⟩, d) =
              (⟨e', side', .bdryTri i'⟩, ⟨3, 2, by decide⟩) :=
            Prod.ext (hr_fst.trans heq) hr_snd
          rw [hη, T.retriEdgeInvariant_bdryOuter (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩)]
          dsimp only
          rcases T.retriBdryPartner_step_next_prev e side i heq with
            ⟨hside', hstep⟩ | ⟨hside', hstep, _⟩
          · have hp_fst : (T.edgeCycleStep e' i').1 = (T.edgeCycleStep e i).1 := by
              rw [hstep]
            have hf_eq' : rightHandOutFace (T.edgeCycleStep e' i').2.src
                (T.edgeCycleStep e' i').2.dst (T.edgeCycleStep e' i').2.src_ne_dst =
                rightHandOutFace (T.edgeCycleStep e i).2.src (T.edgeCycleStep e i).2.dst
                  (T.edgeCycleStep e i).2.src_ne_dst := by
              rw [congrArg Prod.snd hstep]
              exact (candDirEdge_rightHand (T.edgeCycleStep e i).2 side).1
            have hb_eq : decide ((side' = 0) ↔ ((3 : Fin 4) = 2)) =
                decide ((side = 0) ↔ (d.src = 2)) := by
              rw [hside', hs2]; exact decide_side_flip_eq_32 side
            rw [hb_eq, hp_fst, hf_eq']
          · have hf' : rightHandOutFace (T.edgeCycleStep e' i').2.src
                (T.edgeCycleStep e' i').2.dst (T.edgeCycleStep e' i').2.src_ne_dst =
                (T.faceGluing ((T.edgeCycleStep e i).1,
                  rightHandOutFace (T.edgeCycleStep e i).2.src (T.edgeCycleStep e i).2.dst
                    (T.edgeCycleStep e i).2.src_ne_dst)).2 := by
              rw [congrArg Prod.snd hstep]
              refine (apply_rightHandInFace_of_sign_eq_neg_one
                (T.gluingPerm_sign ((T.edgeCycleStep e i).1,
                  rightHandOutFace (T.edgeCycleStep e i).2.src (T.edgeCycleStep e i).2.dst
                    (T.edgeCycleStep e i).2.src_ne_dst))
                (candDirEdge (T.edgeCycleStep e i).2 side).rev.src
                (candDirEdge (T.edgeCycleStep e i).2 side).rev.dst
                (candDirEdge (T.edgeCycleStep e i).2 side).rev.src_ne_dst).symm.trans ?_
              rw [(candDirEdge_rightHand (T.edgeCycleStep e i).2 side).2.2.1]
              exact T.gluingPerm_face ((T.edgeCycleStep e i).1,
                rightHandOutFace (T.edgeCycleStep e i).2.src (T.edgeCycleStep e i).2.dst
                  (T.edgeCycleStep e i).2.src_ne_dst)
            have hfg' : ((T.edgeCycleStep e' i').1,
                rightHandOutFace (T.edgeCycleStep e' i').2.src (T.edgeCycleStep e' i').2.dst
                  (T.edgeCycleStep e' i').2.src_ne_dst) =
                T.faceGluing ((T.edgeCycleStep e i).1,
                  rightHandOutFace (T.edgeCycleStep e i).2.src (T.edgeCycleStep e i).2.dst
                    (T.edgeCycleStep e i).2.src_ne_dst) :=
              Prod.ext (by rw [hstep]) hf'
            rw [hfg', T.faceGluing_involutive, hside', hs2]
            fin_cases side <;> simp
        · have hf : rightHandOutFace d.src d.dst d.src_ne_dst = 0 := by
            rw [show d = ⟨3, 2, by decide⟩ from DirectedModelEdge.ext hs3 hd2]; decide
          have hr_fst : (T.retriNext (⟨e, side, .bdryTri i⟩, d)).1 =
              ⟨e, 1 - side, .bdryTri i⟩ := by rw [retriNext_fst, hf, T.retriFaceGluing_zero]
          have hr_snd : (T.retriNext (⟨e, side, .bdryTri i⟩, d)).2 = ⟨2, 3, by decide⟩ := by
            ext <;> rw [retriNext_snd, hf, T.retriGluingPerm_zero]
            · simp [hs3]
            · simp [hd2]
          have hη : T.retriNext (⟨e, side, .bdryTri i⟩, d) =
              (⟨e, 1 - side, .bdryTri i⟩, ⟨2, 3, by decide⟩) := Prod.ext hr_fst hr_snd
          rw [hη, T.retriEdgeInvariant_bdryOuter (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)]
          dsimp only
          have hb_eq : decide ((1 - side = 0) ↔ ((2 : Fin 4) = 2)) =
              decide ((side = 0) ↔ (d.src = 2)) := by
            rw [hs3]; exact decide_side_flip_eq_23 side
          rw [hb_eq]
      · rw [T.retriEdgeInvariant_innerVert hs hd hbo]
        have hf_eq : rightHandOutFace d.src d.dst d.src_ne_dst =
            if c₂ = spineNextFin c₁ then Fin.succ (thirdFin3 c₁ c₂) else 0 := by
          rw [show rightHandOutFace d.src d.dst d.src_ne_dst =
            rightHandOutFace (Fin.succ c₁) (Fin.succ c₂) (fun h ↦ hne (Fin.succ_inj.mp h)) by
            exact rightHandOutFace_congr hc₁.symm hc₂.symm]
          exact rightHandOutFace_succ_succ hne
        by_cases hnext : c₂ = spineNextFin c₁
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnext h)] at hf_eq
          set c₃ := thirdFin3 c₁ c₂
          have hnext3 : c₂ = fin3Next c₁ := by rwa [← spineNextFin_eq_fin3Next]
          have hc₃_1 : c₃ ≠ c₁ := (thirdFin3_ne c₁ c₂ hne hnext3).1
          have hc₃_2 : c₃ ≠ c₂ := (thirdFin3_ne c₁ c₂ hne hnext3).2
          have hb3 : ¬ IsBdrySide t (sideTriVert side c₃) := by
            intro hb_contra; rw [isBdrySide_def] at hb_contra
            rcases hb_contra with ⟨i, rfl, h0⟩
            have hc30 : c₃ = 0 := (sideTriVert_eq_zero_iff side c₃).mp h0
            rcases (thirdFin3_eq_zero_iff hne hnext).mp hc30 with ⟨hc1_0, hc2_0⟩
            exact hbo ⟨i, rfl, Or.inl ⟨hc₁.symm.trans (congrArg Fin.succ hc1_0),
              hc₂.symm.trans (congrArg Fin.succ hc2_0)⟩⟩
          set q := interiorSidePartner ⟨(t, sideTriVert side c₃), hb3⟩
          have hr_fst : (T.retriNext (⟨e, side, t⟩, d)).1 = ⟨e, side, q.1.1⟩ := by
            rw [retriNext_fst, hf_eq, T.retriFaceGluing_succ_interior _ _ _ hb3]
          obtain ⟨cy₁, hperm₁, hvert₁⟩ := faceFrame_interior_succ_verts side t
            (sideTriVert side c₃) hb3 c₁ (fun heq ↦ hc₃_1 ((sideTriVert side).injective heq).symm)
          obtain ⟨cy₂, hperm₂, hvert₂⟩ := faceFrame_interior_succ_verts side t
            (sideTriVert side c₃) hb3 c₂ (fun heq ↦ hc₃_2 ((sideTriVert side).injective heq).symm)
          have hsrc_cy : (T.retriNext (⟨e, side, t⟩, d)).2.src = Fin.succ cy₁ := by
            rw [retriNext_snd, DirectedModelEdge.src_mapPerm, hf_eq,
              T.retriGluingPerm_succ_interior _ hb3, ← hc₁]; exact hperm₁
          have hdst_cy : (T.retriNext (⟨e, side, t⟩, d)).2.dst = Fin.succ cy₂ := by
            rw [retriNext_snd, DirectedModelEdge.dst_mapPerm, hf_eq,
              T.retriGluingPerm_succ_interior _ hb3, ← hc₂]; exact hperm₂
          have hno' : ¬ (∃ i, q.1.1 = .bdryTri i ∧
              (((T.retriNext (⟨e, side, t⟩, d)).2.src = 2 ∧
                (T.retriNext (⟨e, side, t⟩, d)).2.dst = 3) ∨
               ((T.retriNext (⟨e, side, t⟩, d)).2.src = 3 ∧
                (T.retriNext (⟨e, side, t⟩, d)).2.dst = 2))) := by
            rintro ⟨i, hqt, h23⟩
            have hq2 := q.2; rw [hqt, isBdrySide_def] at hq2
            have hq12 : q.1.2 ≠ 0 := fun h0 ↦ hq2 ⟨i, rfl, h0⟩
            have hcy_nz : sideTriVert side cy₁ ≠ q.1.2 ∧ sideTriVert side cy₂ ≠ q.1.2 := by
              have h1 : (faceFrame side q.1.2 * Equiv.swap (2 : Fin 4) 3 *
                  (faceFrame side (sideTriVert side c₃)).symm)
                  (Fin.succ (sideTriVert side (sideTriVert side c₃))) =
                  Fin.succ (sideTriVert side q.1.2) := faceFrame_interior_face _ _ _
              have hp1 : Fin.succ cy₁ ≠ Fin.succ (sideTriVert side q.1.2) := by
                rw [← hperm₁, ← h1]; apply (Equiv.injective _).ne
                intro heq; have heq' := Fin.succ_inj.mp heq
                rw [sideTriVert_apply_apply] at heq'; exact hc₃_1 heq'.symm
              have hp2 : Fin.succ cy₂ ≠ Fin.succ (sideTriVert side q.1.2) := by
                rw [← hperm₂, ← h1]; apply (Equiv.injective _).ne
                intro heq; have heq' := Fin.succ_inj.mp heq
                rw [sideTriVert_apply_apply] at heq'; exact hc₃_2 heq'.symm
              exact ⟨fun h ↦ hp1 (congrArg Fin.succ (by rw [← h, sideTriVert_apply_apply])),
                fun h ↦ hp2 (congrArg Fin.succ (by rw [← h, sideTriVert_apply_apply]))⟩
            have hcy_ne0 : cy₁ = 0 ∨ cy₂ = 0 := by
              have hq12' : q.1.2 = 1 ∨ q.1.2 = 2 := by
                rcases fin3_cases_eq q.1.2 with h0 | h1 | h2
                · exact absurd h0 hq12
                · exact Or.inl h1
                · exact Or.inr h2
              have hcy1 : cy₁ ≠ sideTriVert side q.1.2 :=
                fun h ↦ hcy_nz.1 (by rw [h, sideTriVert_apply_apply])
              have hcy2 : cy₂ ≠ sideTriVert side q.1.2 :=
                fun h ↦ hcy_nz.2 (by rw [h, sideTriVert_apply_apply])
              have hcy_ne : cy₁ ≠ cy₂ := fun h ↦
                (T.retriNext (⟨e, side, t⟩, d)).2.src_ne_dst
                  (hsrc_cy.trans ((congrArg Fin.succ h).trans hdst_cy.symm))
              have hs0 : sideTriVert side q.1.2 = 1 ∨ sideTriVert side q.1.2 = 2 :=
                sideTriVert_one_or_two side hq12'
              exact fin3_zero_of_ne_one_or_two hs0 hcy1 hcy2 hcy_ne
            rw [hsrc_cy, hdst_cy] at h23
            rcases hcy_ne0 with h0 | h0 <;> rw [h0] at h23 <;> rcases h23 with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · exact absurd hA (by decide)
            · exact absurd hA (by decide)
            · exact absurd hB (by decide)
            · exact absurd hB (by decide)
          have hη : T.retriNext (⟨e, side, t⟩, d) =
              (⟨e, side, q.1.1⟩, (T.retriNext (⟨e, side, t⟩, d)).2) := Prod.ext hr_fst rfl
          rw [hη, T.retriEdgeInvariant_innerVert hs' hd' hno']
          have hfin1 : fin4Pred hs' = cy₁ :=
            Fin.succ_inj.mp ((fin_succ_fin4Pred hs').trans hsrc_cy)
          have hfin2 : fin4Pred hd' = cy₂ :=
            Fin.succ_inj.mp ((fin_succ_fin4Pred hd').trans hdst_cy)
          rw [hfin1, hfin2, hvert₁, hvert₂]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnext)] at hf_eq
          have hr_fst : (T.retriNext (⟨e, side, t⟩, d)).1 = ⟨e, 1 - side, t⟩ := by
            rw [retriNext_fst, hf_eq, T.retriFaceGluing_zero]
          have hsrc_sw : (T.retriNext (⟨e, side, t⟩, d)).2.src =
              Fin.succ (Equiv.swap (1 : Fin 3) 2 c₁) := by
            rw [retriNext_snd, DirectedModelEdge.src_mapPerm, hf_eq, T.retriGluingPerm_zero,
              ← hc₁, swap_two_three_succ]
          have hdst_sw : (T.retriNext (⟨e, side, t⟩, d)).2.dst =
              Fin.succ (Equiv.swap (1 : Fin 3) 2 c₂) := by
            rw [retriNext_snd, DirectedModelEdge.dst_mapPerm, hf_eq, T.retriGluingPerm_zero,
              ← hc₂, swap_two_three_succ]
          have hno' : ¬ (∃ i, t = .bdryTri i ∧
              (((T.retriNext (⟨e, side, t⟩, d)).2.src = 2 ∧
                (T.retriNext (⟨e, side, t⟩, d)).2.dst = 3) ∨
               ((T.retriNext (⟨e, side, t⟩, d)).2.src = 3 ∧
                (T.retriNext (⟨e, side, t⟩, d)).2.dst = 2))) := by
            rintro ⟨i, rfl, h23⟩
            rw [hsrc_sw, hdst_sw] at h23
            have hc12 : (c₁ = 1 ∧ c₂ = 2) ∨ (c₁ = 2 ∧ c₂ = 1) := swap12_eq_two_three_cases h23
            rw [← hc₁, ← hc₂] at hbo
            rcases hc12 with ⟨hc1_eq, hc2_eq⟩ | ⟨hc1_eq, hc2_eq⟩
            · exact hbo ⟨i, rfl, Or.inl ⟨congrArg Fin.succ hc1_eq, congrArg Fin.succ hc2_eq⟩⟩
            · exact hbo ⟨i, rfl, Or.inr ⟨congrArg Fin.succ hc1_eq, congrArg Fin.succ hc2_eq⟩⟩
          have hη : T.retriNext (⟨e, side, t⟩, d) =
              (⟨e, 1 - side, t⟩, (T.retriNext (⟨e, side, t⟩, d)).2) := Prod.ext hr_fst rfl
          rw [hη, T.retriEdgeInvariant_innerVert hs' hd' hno']
          have hfin1 : fin4Pred hs' = Equiv.swap (1 : Fin 3) 2 c₁ :=
            Fin.succ_inj.mp ((fin_succ_fin4Pred hs').trans hsrc_sw)
          have hfin2 : fin4Pred hd' = Equiv.swap (1 : Fin 3) 2 c₂ :=
            Fin.succ_inj.mp ((fin_succ_fin4Pred hd').trans hdst_sw)
          rw [hfin1, hfin2, sideTriVert_one_minus, sideTriVert_one_minus]

private lemma retriEdgeInvariant_of_reachable {x y : T.RetriTet × DirectedModelEdge}
    (h : T.retriDG.Reachable x y) :
    T.retriEdgeInvariant x = T.retriEdgeInvariant y := by
  rcases h with ⟨p⟩; induction p with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    rcases (permOrbitGraph_adj_iff.mp hadj).2 with rfl | rfl
    · exact (T.retriNext_retriEdgeInvariant a).symm.trans ih
    · exact (T.retriNext_retriEdgeInvariant b).trans ih

/-- **No-edge-fold theorem for $\mathcal{T}^\ast$**:
no directed edge of `T.retriDG` lies in the same connected component as its reversal. -/
theorem retri_no_edge_fold (τ : T.RetriTet) (d : DirectedModelEdge) :
    T.retriDG.connectedComponentMk (τ, d) ≠ T.retriDG.connectedComponentMk (τ, d.rev) := by
  intro hEq
  have hinv := T.retriEdgeInvariant_of_reachable (ConnectedComponent.exact hEq)
  by_cases hs : d.src = 0
  · have hd : d.dst ≠ 0 := fun h0 ↦ d.src_ne_dst (hs.trans h0.symm)
    have h1 : T.retriEdgeInvariant (τ, d) = .srcZero := by
      simp only [retriEdgeInvariant, hs, ↓reduceDIte]
    have h2 : T.retriEdgeInvariant (τ, d.rev) = .dstZero := by
      have hs_rev : d.rev.src ≠ 0 := hd
      have hd_rev : d.rev.dst = 0 := hs
      simp only [retriEdgeInvariant, hs_rev, hd_rev, ↓reduceDIte]
    rw [h1, h2] at hinv; cases hinv
  · by_cases hd : d.dst = 0
    · have h1 : T.retriEdgeInvariant (τ, d) = .dstZero := by
        simp only [retriEdgeInvariant, hs, hd, ↓reduceDIte]
      have h2 : T.retriEdgeInvariant (τ, d.rev) = .srcZero := by
        have hs_rev : d.rev.src = 0 := hd
        simp only [retriEdgeInvariant, hs_rev, ↓reduceDIte]
      rw [h1, h2] at hinv; cases hinv
    · by_cases hbo : ∃ i, τ.tri = .bdryTri i ∧
          ((d.src = 2 ∧ d.dst = 3) ∨ (d.src = 3 ∧ d.dst = 2))
      · rcases hbo with ⟨i, htri, h23⟩
        rcases τ with ⟨e, side, t⟩; dsimp only at htri
        have hτ : (⟨e, side, t⟩ : T.RetriTet) = ⟨e, side, .bdryTri i⟩ :=
          T.retriTet_eq_iff.mpr ⟨rfl, rfl, heq_of_eq htri⟩
        rw [hτ] at hinv
        have h23_rev : (d.rev.src = 2 ∧ d.rev.dst = 3) ∨ (d.rev.src = 3 ∧ d.rev.dst = 2) :=
          h23.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
        rw [T.retriEdgeInvariant_bdryOuter hs hd h23,
          T.retriEdgeInvariant_bdryOuter hd hs h23_rev] at hinv
        have hflip : decide ((side = 0) ↔ (d.rev.src = 2)) =
            !decide ((side = 0) ↔ (d.src = 2)) := by
          rcases h23 with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · change decide ((side = 0) ↔ (d.dst = 2)) = _; rw [hB, hA]
            exact decide_side_swap23 side
          · change decide ((side = 0) ↔ (d.dst = 2)) = _; rw [hB, hA]
            exact decide_side_swap32 side
        rw [hflip] at hinv
        cases hdec : decide ((side = 0) ↔ (d.src = 2)) <;>
          simp only [hdec, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            RetriEdgeInvariant.bdryOuter.injEq] at hinv
        · exact T.faceGluing_ne _ hinv
        · exact T.faceGluing_ne _ hinv.symm
      · have hbo_rev : ¬ (∃ i, τ.tri = .bdryTri i ∧
            ((d.rev.src = 2 ∧ d.rev.dst = 3) ∨ (d.rev.src = 3 ∧ d.rev.dst = 2))) := by
          rintro ⟨i, htri, h23⟩; apply hbo ⟨i, htri, ?_⟩
          exact h23.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
        rw [T.retriEdgeInvariant_innerVert hs hd hbo,
          T.retriEdgeInvariant_innerVert hd hs hbo_rev] at hinv
        have heq_v := (RetriEdgeInvariant.innerVert.inj hinv).2.1
        have hne_c : fin4Pred hs ≠ fin4Pred hd := fin4Pred_inj hs hd d.src_ne_dst
        by_cases hk : 9 < T.valence τ.edge
        · have hinj := SpineFaceTri.verts_injective (by omega : 2 ≤ T.valence τ.edge) τ.tri
          exact hne_c ((sideTriVert τ.side).injective (hinj (eq_of_heq heq_v)))
        · have hne0 : (sideTriVert τ.side (fin4Pred hs) = 0 ∧
              sideTriVert τ.side (fin4Pred hd) ≠ 0) ∨
              (sideTriVert τ.side (fin4Pred hs) ≠ 0 ∧
              sideTriVert τ.side (fin4Pred hd) = 0) := by
            have hnot12 : ¬ ((fin4Pred hs = 1 ∧ fin4Pred hd = 2) ∨
                (fin4Pred hs = 2 ∧ fin4Pred hd = 1)) := by
              rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · cases htri : τ.tri with
                | bdryTri i =>
                  apply hbo ⟨i, htri, Or.inl ?_⟩
                  exact ⟨(fin_succ_fin4Pred hs).symm.trans (congrArg Fin.succ h1),
                    (fin_succ_fin4Pred hd).symm.trans (congrArg Fin.succ h2)⟩
                | transTri l => exact absurd (nine_lt_of_spineRingCount_pos l.pos) hk
                | wheelTri l => exact absurd (nine_lt_of_spineRingCount_pos l.pos) hk
              · cases htri : τ.tri with
                | bdryTri i =>
                  apply hbo ⟨i, htri, Or.inr ?_⟩
                  exact ⟨(fin_succ_fin4Pred hs).symm.trans (congrArg Fin.succ h1),
                    (fin_succ_fin4Pred hd).symm.trans (congrArg Fin.succ h2)⟩
                | transTri l => exact absurd (nine_lt_of_spineRingCount_pos l.pos) hk
                | wheelTri l => exact absurd (nine_lt_of_spineRingCount_pos l.pos) hk
            have hz : fin4Pred hs = 0 ∨ fin4Pred hd = 0 := by
              rcases fin3_cases_eq (fin4Pred hs) with ha | ha | ha <;>
                rcases fin3_cases_eq (fin4Pred hd) with hb | hb | hb
              · exact Or.inl ha
              · exact Or.inl ha
              · exact Or.inl ha
              · exact Or.inr hb
              · exact absurd (ha.trans hb.symm) hne_c
              · exact absurd (Or.inl ⟨ha, hb⟩) hnot12
              · exact Or.inr hb
              · exact absurd (Or.inr ⟨ha, hb⟩) hnot12
              · exact absurd (ha.trans hb.symm) hne_c
            rcases hz with h0 | h0
            · left; exact ⟨by rw [h0, sideTriVert_apply_zero],
                fun h ↦ hne_c (h0.trans ((sideTriVert_eq_zero_iff _ _).mp h).symm)⟩
            · right; exact ⟨fun h ↦ hne_c (((sideTriVert_eq_zero_iff _ _).mp h).trans h0.symm),
                by rw [h0, sideTriVert_apply_zero]⟩
          cases htri : τ.tri with
          | transTri l => exact absurd (nine_lt_of_spineRingCount_pos l.pos) hk
          | wheelTri l => exact absurd (nine_lt_of_spineRingCount_pos l.pos) hk
          | bdryTri i =>
            have heq_v' : (SpineFaceTri.bdryTri i).verts (sideTriVert τ.side (fin4Pred hs)) =
                (SpineFaceTri.bdryTri i).verts (sideTriVert τ.side (fin4Pred hd)) := by
              have := eq_of_heq heq_v; rwa [htri] at this
            have hk9 : T.valence τ.edge ≤ 9 := Nat.le_of_not_lt hk
            rcases hne0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, SpineFaceTri.verts_bdryTri_zero_of_le_nine hk9] at heq_v'
              rcases fin3_cases_eq (sideTriVert τ.side (fin4Pred hd)) with h0 | h1' | h2'
              · exact h2 h0
              · rw [h1', SpineFaceTri.verts_bdryTri_one] at heq_v'; cases heq_v'
              · rw [h2', SpineFaceTri.verts_bdryTri_two] at heq_v'; cases heq_v'
            · rw [h2, SpineFaceTri.verts_bdryTri_zero_of_le_nine hk9] at heq_v'
              rcases fin3_cases_eq (sideTriVert τ.side (fin4Pred hs)) with h0 | h1' | h2'
              · exact h1 h0
              · rw [h1', SpineFaceTri.verts_bdryTri_one] at heq_v'; cases heq_v'
              · rw [h2', SpineFaceTri.verts_bdryTri_two] at heq_v'; cases heq_v'

end Triangulation3D

end Papers.arxiv_2512_05779
