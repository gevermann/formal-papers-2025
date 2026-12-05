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

public import Papers.arxiv_2512_05779.RetriangulationMesh
public import Papers.arxiv_2512_05779.RetriangulationTreewidth

import all Papers.arxiv_2512_05779.RetriangulationGluing
import all Papers.arxiv_2512_05779.RetriangulationMesh
import all Papers.arxiv_2512_05779.Triangulation

/-!
# The Retriangulation $\mathcal{T}^\ast$: Euler Characteristic, Counts, and Edge Valences

This module completes `T.retriangulate : Triangulation3D T.RetriTet` (`retriangulate.tex`,
Section 4, lines 55–90) of Huszár and Maria (`arXiv:2512.05779v2`), under standard Lean axioms:
1. `Triangulation3D.retri_link_euler`: $2 v_0(\mathrm{lk}(a)) = v_2(\mathrm{lk}(a)) + 4$.
2. `Triangulation3D.retriangulate` & dual graph: transfers Lemma 10 treewidth bounds.
3. Exact counts & Definition 8 (`retriangulateVertexType_classification`).
4. Edge valences, Lemma 9, and `retriangulate.tex:86` / `tw = 0` witnesses.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_05779

namespace Triangulation3D

variable {Tet : Type*} [Fintype Tet] [DecidableEq Tet] (T : Triangulation3D Tet)

/-! ### 1. Counting Helpers and Vertex-Link Euler Characteristic (`retri_link_euler`) -/

private lemma not_isBdrySide_prev_of_ne_bdry {k : ℕ} {t : SpineFaceTri k} {c : Fin 3}
    {v : SpineFaceVert k} (hc : t.verts c = v) (hv : ∀ j : Fin k, v ≠ .bdry j) :
    ¬ IsBdrySide t (spinePrevFin c) := by
  intro hb; rw [isBdrySide_def] at hb; rcases hb with ⟨i, rfl, h0⟩
  have hc1 : c = 1 := by simpa using congrArg spineNextFin h0
  rw [hc1, SpineFaceTri.verts_bdryTri_one] at hc; exact hv i hc.symm

private noncomputable def edgeSideToDirectedEdge : T.Edge × Fin 2 ≃ T.DirectedEdge where
  toFun p :=
    if p.2 = 0 then T.directedEdgeQuot (T.edgeCycleRep p.1)
    else T.directedEdgeRev (T.directedEdgeQuot (T.edgeCycleRep p.1))
  invFun dc :=
    let e := T.directedEdgeQuotToEdge dc
    (e, if dc = T.directedEdgeQuot (T.edgeCycleRep e) then 0 else 1)
  left_inv p := by
    rcases p with ⟨e, side⟩
    have hq : T.directedEdgeQuotToEdge (T.directedEdgeQuot (T.edgeCycleRep e)) = e := by
      rw [T.directedEdgeQuotToEdge_mk, T.edgeQuot_edgeCycleRep]
    rcases fin2_cases side with rfl | rfl
    · simp [hq]
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, directedEdgeQuotToEdge_rev, hq]
      exact Prod.ext rfl (ite_eq_right_iff.mpr fun h ↦ absurd h (T.directedEdgeRev_ne _))
  right_inv dc := by
    set e := T.directedEdgeQuotToEdge dc
    have hq : T.directedEdgeQuotToEdge (T.directedEdgeQuot (T.edgeCycleRep e)) = e := by
      rw [T.directedEdgeQuotToEdge_mk, T.edgeQuot_edgeCycleRep]
    have hmem : dc ∈ Finset.univ.filter (fun dc' ↦ T.directedEdgeQuotToEdge dc' = e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hpair := T.filter_directedEdgeQuotToEdge_eq_pair (T.edgeCycleRep e).1 (T.edgeCycleRep e).2
    rw [T.edgeQuot_edgeCycleRep] at hpair
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · have h' : dc = T.directedEdgeQuot (T.edgeCycleRep e) := h
      rw [h']; dsimp only
      rw [hq, ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0),
        ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0)]
    · rw [h.trans (T.directedEdgeRev_mk _ _).symm]; dsimp only
      rw [T.directedEdgeQuotToEdge_rev, hq,
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (T.directedEdgeRev_ne _))]
      simp

private lemma directedEdgeSrc_edgeSideToDirectedEdge (e : T.Edge) (side : Fin 2) :
    T.directedEdgeSrc (edgeSideToDirectedEdge T (e, side)) = T.apexVertex e side := by
  rcases fin2_cases side with rfl | rfl <;>
    simp [edgeSideToDirectedEdge, apexVertex, T.directedEdgeDst_def]

private abbrev TetSlot (σ : Tet) : Type _ :=
  {p : Σ e : T.Edge, Fin (T.valence e) // (T.edgeCycleStep p.1 p.2).1 = σ}

private noncomputable def edgeSlotAtTetEquiv (σ : Tet) : TetSlot T σ ≃ ModelEdge where
  toFun x := (T.edgeCycleStep x.1.1 x.1.2).2.toModelEdge
  invFun m := ⟨T.edgeSlotOf σ m, (T.edgeSlotOf_step σ m).1⟩
  left_inv x := Subtype.ext (T.edgeSlotOf_eq_of_step x.2 rfl)
  right_inv m := (T.edgeSlotOf_step σ m).2

private noncomputable def retriStepToDirEdgeEquiv :
    (Σ e : T.Edge, Fin 2 × Fin (T.valence e)) ≃ Tet × DirectedModelEdge where
  toFun x :=
    let p := T.edgeCycleStep x.1 x.2.2
    (p.1, if x.2.1 = 0 then p.2 else p.2.rev)
  invFun q :=
    let slot := T.edgeSlotOf q.1 q.2.toModelEdge
    ⟨slot.1, (if (T.edgeCycleStep slot.1 slot.2).2 = q.2 then 0 else 1, slot.2)⟩
  left_inv x := by
    rcases x with ⟨e, side, i⟩; set p := T.edgeCycleStep e i
    have hm : p.2.toModelEdge = (if side = 0 then p.2 else p.2.rev).toModelEdge := by
      rcases fin2_cases side with rfl | rfl <;> simp
    have hslot := T.edgeSlotOf_eq_of_step (e := e) (i := i) rfl hm
    have hfn : ∀ s : Σ e : T.Edge, Fin (T.valence e), s = ⟨e, i⟩ →
        (⟨s.1, (if (T.edgeCycleStep s.1 s.2).2 = (if side = 0 then p.2 else p.2.rev) then 0 else 1,
          s.2)⟩ : Σ e : T.Edge, Fin 2 × Fin (T.valence e)) = ⟨e, (side, i)⟩ := by
      rintro _ rfl; rcases fin2_cases side with rfl | rfl <;>
        simp [p, (DirectedModelEdge.rev_ne p.2).symm]
    exact hfn _ hslot
  right_inv q := by
    rcases q with ⟨σ, d⟩; obtain ⟨hσ, hd⟩ := T.edgeSlotOf_step_dir σ d
    set slot := T.edgeSlotOf σ d.toModelEdge
    by_cases hs : (T.edgeCycleStep slot.1 slot.2).2 = d
    · exact Prod.ext hσ (by simp [slot, hs])
    · exact Prod.ext hσ (by simp [slot, hd.resolve_left hs])

private lemma vertexQuot_retriStepToDirEdgeEquiv (x : Σ e : T.Edge, Fin 2 × Fin (T.valence e)) :
    T.vertexQuot ((retriStepToDirEdgeEquiv T x).1, (retriStepToDirEdgeEquiv T x).2.src) =
      T.apexVertex x.1 x.2.1 := by
  rcases x with ⟨e, side, i⟩; rcases fin2_cases side with rfl | rfl
  · simpa [retriStepToDirEdgeEquiv, apexVertex] using T.directedEdgeSrc_edgeCycleStep e i
  · simpa [retriStepToDirEdgeEquiv, apexVertex] using T.directedEdgeDst_edgeCycleStep e i

private noncomputable def vertFin3ToDirectedModelEdge : Fin 4 × Fin 3 ≃ DirectedModelEdge :=
  Equiv.ofBijective (fun p ↦ ⟨p.1, Fin.succAbove p.1 p.2, (Fin.succAbove_ne p.1 p.2).symm⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨v₁, _⟩ ⟨v₂, _⟩ h ↦ by
      obtain rfl : v₁ = v₂ := congrArg DirectedModelEdge.src h
      exact Prod.ext rfl (Fin.succAbove_right_injective (congrArg DirectedModelEdge.dst h)),
        by simp⟩)

private noncomputable def dirEdgeCount (v : T.RetriVert) : ℕ :=
  (Finset.univ.filter (fun k : RetriDirKey T ↦ T.retriDirKeySrc k = v)).card

private noncomputable def slotVertCount (v : T.RetriVert) : ℕ :=
  (Finset.univ.filter (fun p : T.RetriTet × Fin 4 ↦ T.retriSlotVertex p = v)).card

private lemma card_filter_eq_card_subtype {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] : (Finset.univ.filter P).card = Fintype.card {x : α // P x} :=
  (Fintype.card_subtype P).symm

private lemma sum_subtype_eq_sum_ite {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℕ) : (∑ x : {x : α // P x}, f x.1) = ∑ x : α, if P x then f x else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun x _ ↦ x.1)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_edge_fin2_ite {γ : T.Edge → Type*} [∀ e, Fintype (γ e)] (a : T.Vertex) :
    Fintype.card {p : Σ e : T.Edge, Fin 2 × γ e // T.apexVertex p.1 p.2.1 = a} =
      ∑ e : T.Edge, ∑ side : Fin 2, if T.apexVertex e side = a then Fintype.card (γ e) else 0 := by
  classical
  let e1 : {p : Σ e : T.Edge, Fin 2 × γ e // T.apexVertex p.1 p.2.1 = a} ≃
      Σ x : {x : Σ e : T.Edge, Fin 2 // T.apexVertex x.1 x.2 = a}, γ x.1.1 :=
    { toFun := fun ⟨⟨e, side, y⟩, h⟩ ↦ ⟨⟨⟨e, side⟩, h⟩, y⟩
      invFun := fun ⟨⟨⟨e, side⟩, h⟩, y⟩ ↦ ⟨⟨e, side, y⟩, h⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl }
  rw [Fintype.card_congr e1, Fintype.card_sigma,
    sum_subtype_eq_sum_ite (fun x : Σ e : T.Edge, Fin 2 ↦ T.apexVertex x.1 x.2 = a)
      (fun x ↦ Fintype.card (γ x.1)), Fintype.sum_sigma]

private lemma retriSpineVert_eq_of_ne_bdry {e₁ e₂ : T.Edge}
    {w₁ : SpineFaceVert (T.valence e₁)} {w₂ : SpineFaceVert (T.valence e₂)}
    (hw₂ : ∀ j : Fin (T.valence e₂), w₂ ≠ .bdry j)
    (h : T.retriSpineVert e₁ w₁ = T.retriSpineVert e₂ w₂) :
    ∃ he : e₁ = e₂, (he ▸ w₁) = w₂ := by
  cases w₂ with
  | bdry j => exact absurd rfl (hw₂ j)
  | center => cases w₁ with
    | center => simp only [retriSpineVert_center,
      RetriVert.faceCenter.injEq] at h; subst h; exact ⟨rfl, rfl⟩
    | ring _ | bdry _ => cases h
  | ring l => cases w₁ with
    | center | bdry _ => cases h
    | ring l' =>
      simp only [retriSpineVert_ring, RetriVert.faceRing.injEq] at h
      rcases h with ⟨rfl, hl⟩; cases eq_of_heq hl; exact ⟨rfl, rfl⟩

private lemma slotVertCount_interiorSpine (e : T.Edge) (w : SpineFaceVert (T.valence e))
    (hw : ∀ j : Fin (T.valence e), w ≠ .bdry j) :
    slotVertCount T (T.retriSpineVert e w) =
      2 * Fintype.card (SpineFaceCornerAt (k := T.valence e) w) := by
  classical
  let toCorner : ∀ (τ : T.RetriTet) (f : Fin 4),
      T.retriSlotVertex (τ, f) = T.retriSpineVert e w →
        Fin 2 × SpineFaceCornerAt (k := T.valence e) w :=
    fun ⟨e', side, t⟩ f hf ↦ Fin.cases
      (fun hf0 ↦ False.elim (by rw [retriSlotVertex_zero] at hf0; cases w <;> cases hf0))
      (fun c hfc ↦
        have hf' : T.retriSpineVert e' (t.verts (sideTriVert side c)) = T.retriSpineVert e w := by
          simpa only [retriSlotVertex_succ] using hfc
        let hve := retriSpineVert_eq_of_ne_bdry T hw hf'
        (side, ⟨(hve.choose ▸ t, sideTriVert side c), by
          have hs := hve.choose_spec; cases hve.choose; exact hs⟩))
      f hf
  let e1 : {p : T.RetriTet × Fin 4 // T.retriSlotVertex p = T.retriSpineVert e w} ≃
      Fin 2 × SpineFaceCornerAt (k := T.valence e) w :=
    { toFun := fun ⟨⟨τ, f⟩, hf⟩ ↦ toCorner τ f hf
      invFun := fun ⟨side, ⟨⟨t, s⟩, hs⟩⟩ ↦
        ⟨(⟨e, side, t⟩, Fin.succ (sideTriVert side s)), by simp [retriSlotVertex_succ, hs]⟩
      left_inv := fun ⟨⟨⟨e', side, t⟩, f⟩, hf⟩ ↦ by
        cases f using Fin.cases with
        | zero => rw [retriSlotVertex_zero] at hf; cases w <;> cases hf
        | succ c =>
          have hf' : T.retriSpineVert e' (t.verts (sideTriVert side c)) = T.retriSpineVert e w := by
            simpa only [retriSlotVertex_succ] using hf
          have he : e' = e := (retriSpineVert_eq_of_ne_bdry T hw hf').choose
          subst he; apply Subtype.ext; dsimp only [toCorner]; rw [Fin.cases_succ]; simp
      right_inv := fun ⟨side, ⟨⟨t, s⟩, hs⟩⟩ ↦ by dsimp only [toCorner]; rw [Fin.cases_succ]; simp }
  rw [slotVertCount, card_filter_eq_card_subtype, Fintype.card_congr e1, Fintype.card_prod,
    Fintype.card_fin]

private def apexKeyOfInterior (e : T.Edge) (side : Fin 2) :
    (w : SpineFaceVert (T.valence e)) → (∀ j, w ≠ .bdry j) → RetriDirKey T
  | .center, _ => .centerToApex e side
  | .ring l, _ => .ringToApex e side l
  | .bdry j, hw => absurd rfl (hw j)

private lemma retriDirKeySrc_apexKeyOfInterior (e : T.Edge) (side : Fin 2)
    (w : SpineFaceVert (T.valence e)) (hw : ∀ j, w ≠ .bdry j) :
    T.retriDirKeySrc (apexKeyOfInterior T e side w hw) = T.retriSpineVert e w := by
  cases w with | center => rfl | ring _ => rfl | bdry j => exact absurd rfl (hw j)

private lemma retriDirKeySrc_ringToApex (e : T.Edge) (side : Fin 2)
    (l : Fin (spineRingCount (T.valence e))) :
    T.retriDirKeySrc (.ringToApex e side l) = .faceRing e l := rfl

private lemma retriDirKeySrc_spineInt (e : T.Edge) (q : SpineFaceInteriorSide (T.valence e)) :
    T.retriDirKeySrc (.spineInt e q) =
      T.retriSpineVert e (q.1.1.verts (spineNextFin q.1.2)) := rfl

private lemma dirEdgeCount_interiorSpine (e : T.Edge) (w : SpineFaceVert (T.valence e))
    (hw : ∀ j : Fin (T.valence e), w ≠ .bdry j) :
    dirEdgeCount T (T.retriSpineVert e w) =
      2 + Fintype.card (SpineFaceCornerAt (k := T.valence e) w) := by
  classical
  let e1 : {k : RetriDirKey T // T.retriDirKeySrc k = T.retriSpineVert e w} ≃
      Fin 2 ⊕ SpineFaceCornerAt (k := T.valence e) w :=
    { toFun := fun ⟨k, hk⟩ ↦ match k, hk with
        | .centerToApex _ side, _ | .ringToApex _ side _, _ => .inl side
        | .spineInt _ q, hk =>
          have hve := retriSpineVert_eq_of_ne_bdry T hw hk
          .inr ⟨(hve.choose ▸ q.1.1, spineNextFin q.1.2), by
            have hs := hve.choose_spec; cases hve.choose; exact hs⟩
        | .apexToCenter _ _, hk | .apexToRing _ _ _, hk
        | .apexToBdry _ _, hk => by cases w <;> cases hk
        | .bdryToApex _ _, hk | .bdryOuter _ _, hk => by
          cases w with | bdry j => exact absurd rfl (hw j) | _ => cases hk
      invFun := fun
        | .inl side => ⟨apexKeyOfInterior T e side w hw,
          retriDirKeySrc_apexKeyOfInterior T e side w hw⟩
        | .inr ⟨⟨t, c⟩, hc⟩ =>
          ⟨.spineInt e ⟨(t, spinePrevFin c), not_isBdrySide_prev_of_ne_bdry hc hw⟩,
            by rw [retriDirKeySrc_spineInt, spineNextFin_spinePrevFin, hc]⟩
      left_inv := fun ⟨k, hk⟩ ↦ by
        cases k with
        | centerToApex e' side => cases w with
          | center => have he : e' = e := RetriVert.faceCenter.inj hk; subst he; rfl
          | ring _ => cases hk | bdry j => exact absurd rfl (hw j)
        | ringToApex e' side l' => cases w with
          | center => cases hk | bdry j => exact absurd rfl (hw j)
          | ring _ =>
            rw [retriDirKeySrc_ringToApex, retriSpineVert_ring, RetriVert.faceRing.injEq] at hk
            rcases hk with ⟨rfl, hl⟩; cases eq_of_heq hl; rfl
        | spineInt e' q =>
          have he : e' = e := (retriSpineVert_eq_of_ne_bdry T hw hk).choose
          subst he; apply Subtype.ext; simp [spinePrevFin_spineNextFin]
        | apexToCenter _ _ | apexToRing _ _ _ | apexToBdry _ _ => cases w <;> cases hk
        | bdryToApex _ _ | bdryOuter _ _ =>
          cases w with | bdry j => exact absurd rfl (hw j) | _ => cases hk
      right_inv := fun
        | .inl _ => by cases w <;> [exact absurd rfl (hw _); rfl; rfl]
        | .inr ⟨⟨_, _⟩, _⟩ => by apply congrArg Sum.inr; apply Subtype.ext; simp }
  rw [dirEdgeCount, card_filter_eq_card_subtype, Fintype.card_congr e1, Fintype.card_sum,
    Fintype.card_fin]

private lemma spineVert_eq_boundary_elim (e : T.Edge) (v : SpineFaceVert (T.valence e)) (σ : Tet)
    (h : T.retriSpineVert e v = .boundary σ) :
    ∃ i : Fin (T.valence e), v = .bdry i ∧ (T.edgeCycleStep e i).1 = σ := by
  cases v with
  | center | ring _ => cases h
  | bdry i => simp only [retriSpineVert_bdry, RetriVert.boundary.injEq] at h; exact ⟨i, rfl, h⟩

private lemma card_cornerAt_bdry_eq_of_slot_eq {e₁ e₂ : T.Edge}
    {i₁ : Fin (T.valence e₁)} {i₂ : Fin (T.valence e₂)}
    (h : (⟨e₁, i₁⟩ : Σ e : T.Edge, Fin (T.valence e)) = ⟨e₂, i₂⟩) :
    Fintype.card (SpineFaceCornerAt (k := T.valence e₁) (.bdry i₁)) =
      Fintype.card (SpineFaceCornerAt (k := T.valence e₂) (.bdry i₂)) := by cases h; rfl

private lemma bdry_slot_sigma_ext {σ : Tet} {e : T.Edge} {i₁ i₂ : Fin (T.valence e)}
    (hi : i₁ = i₂) {h₁ : (T.edgeCycleStep e i₁).1 = σ} {h₂ : (T.edgeCycleStep e i₂).1 = σ}
    {s₁ : Fin 2 × SpineFaceCornerAt (k := T.valence e) (.bdry i₁)}
    {s₂ : Fin 2 × SpineFaceCornerAt (k := T.valence e) (.bdry i₂)}
    (hs1 : s₁.1 = s₂.1) (hs2 : s₁.2.1 = s₂.2.1) :
    (⟨⟨⟨e, i₁⟩, h₁⟩, s₁⟩ :
      Σ p : TetSlot T σ, Fin 2 × SpineFaceCornerAt (k := T.valence p.1.1) (.bdry p.1.2)) =
    ⟨⟨⟨e, i₂⟩, h₂⟩, s₂⟩ := by
  subst hi; rcases s₁ with ⟨_, ⟨⟨_, _⟩, _⟩⟩; rcases s₂ with ⟨_, ⟨⟨_, _⟩, _⟩⟩
  dsimp only at hs1 hs2; subst hs1; rcases Prod.mk.inj hs2 with ⟨rfl, rfl⟩; rfl

private lemma bdry_dir_sigma_ext {σ : Tet} {e : T.Edge} {i₁ i₂ : Fin (T.valence e)}
    (hi : i₁ = i₂) {h₁ : (T.edgeCycleStep e i₁).1 = σ} {h₂ : (T.edgeCycleStep e i₂).1 = σ}
    {q₁ : {q : SpineFaceInteriorSide (T.valence e) // q.1.1.verts (spineNextFin q.1.2) = .bdry i₁}}
    {q₂ : {q : SpineFaceInteriorSide (T.valence e) // q.1.1.verts (spineNextFin q.1.2) = .bdry i₂}}
    (hq : q₁.1 = q₂.1) :
    (⟨⟨⟨e, i₁⟩, h₁⟩, q₁⟩ : Σ p : TetSlot T σ,
      {q : SpineFaceInteriorSide (T.valence p.1.1) //
        q.1.1.verts (spineNextFin q.1.2) = .bdry p.1.2}) = ⟨⟨⟨e, i₂⟩, h₂⟩, q₂⟩ := by
  subst hi; rcases q₁ with ⟨_, _⟩; rcases q₂ with ⟨_, _⟩; dsimp only at hq; subst hq; rfl

private lemma slotVertCount_boundary (σ : Tet) :
    slotVertCount T (.boundary σ) = ∑ m : ModelEdge,
      2 * Fintype.card (SpineFaceCornerAt (k := T.valence (T.edgeSlotOf σ m).1)
        (.bdry (T.edgeSlotOf σ m).2)) := by
  classical
  let toBdry : ∀ (τ : T.RetriTet) (f : Fin 4), T.retriSlotVertex (τ, f) = .boundary σ →
      Σ p : TetSlot T σ, Fin 2 × SpineFaceCornerAt (k := T.valence p.1.1) (.bdry p.1.2) :=
    fun ⟨e, side, t⟩ f hf ↦ Fin.cases
      (fun hf0 ↦ False.elim (by rw [retriSlotVertex_zero] at hf0; cases hf0))
      (fun c hfc ↦
        have hf' : T.retriSpineVert e (t.verts (sideTriVert side c)) = .boundary σ := by
          simpa only [retriSlotVertex_succ] using hfc
        let hbi := spineVert_eq_boundary_elim T e _ σ hf'
        ⟨⟨⟨e, hbi.choose⟩, hbi.choose_spec.2⟩, (side, ⟨(t, sideTriVert side c),
          hbi.choose_spec.1⟩)⟩) f hf
  let e1 : {p : T.RetriTet × Fin 4 // T.retriSlotVertex p = .boundary σ} ≃
      Σ p : TetSlot T σ, Fin 2 × SpineFaceCornerAt (k := T.valence p.1.1) (.bdry p.1.2) :=
    { toFun := fun ⟨⟨τ, f⟩, hf⟩ ↦ toBdry τ f hf
      invFun := fun ⟨⟨⟨e, i⟩, hσ⟩, (side, ⟨⟨t, s⟩, hs⟩)⟩ ↦
        ⟨(⟨e, side, t⟩, Fin.succ (sideTriVert side s)), by simp [retriSlotVertex_succ, hs, hσ]⟩
      left_inv := fun ⟨⟨⟨e, side, t⟩, f⟩, hf⟩ ↦ by
        cases f using Fin.cases with
        | zero => rw [retriSlotVertex_zero] at hf; cases hf
        | succ c => apply Subtype.ext; dsimp only [toBdry]; rw [Fin.cases_succ]; simp
      right_inv := fun ⟨⟨⟨e, i⟩, hσ⟩, (side, ⟨⟨t, s⟩, hs⟩)⟩ ↦ by
        dsimp only [toBdry]; rw [Fin.cases_succ]
        have hf' : T.retriSpineVert e (t.verts (sideTriVert side (sideTriVert side s))) =
            .boundary σ := by simp [hs, hσ]
        let hbi := spineVert_eq_boundary_elim T e _ σ hf'
        exact bdry_slot_sigma_ext T
          (SpineFaceVert.bdry.inj
            (hbi.choose_spec.1.symm.trans (by simpa using hs))) rfl (by simp) }
  rw [slotVertCount, card_filter_eq_card_subtype, Fintype.card_congr e1, Fintype.card_sigma]
  refine Fintype.sum_equiv (edgeSlotAtTetEquiv T σ) _ _ fun ⟨⟨e, i⟩, hσ⟩ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  exact congrArg (2 * ·) (T.card_cornerAt_bdry_eq_of_slot_eq (T.edgeSlotOf_eq_of_step hσ rfl).symm)

private noncomputable def bdryInteriorInCornerEquiv {k : ℕ} (i : Fin k) :
    {q : SpineFaceInteriorSide k // q.1.1.verts (spineNextFin q.1.2) = .bdry i} ≃
      {x : SpineFaceCornerAt (k := k) (.bdry i) // x.1 ≠ (.bdryTri i, 1)} where
  toFun q := ⟨⟨(q.1.1.1, spineNextFin q.1.1.2), q.2⟩, fun h ↦ by
    have h' := (isBdrySide_prev_iff_bdryCorner_start i ⟨(q.1.1.1, spineNextFin q.1.1.2), q.2⟩).mpr h
    rw [spinePrevFin_spineNextFin] at h'; exact q.1.2 h'⟩
  invFun x :=
    ⟨⟨(x.1.1.1, spinePrevFin x.1.1.2), mt (isBdrySide_prev_iff_bdryCorner_start i x.1).mp x.2⟩,
      by simp [spineNextFin_spinePrevFin, x.1.2]⟩
  left_inv _ := by apply Subtype.ext; apply Subtype.ext; simp
  right_inv _ := by apply Subtype.ext; apply Subtype.ext; simp

private lemma card_bdryInteriorInCorner {k : ℕ} (i : Fin k) :
    1 ≤ Fintype.card (SpineFaceCornerAt (k := k) (.bdry i)) ∧
      Fintype.card {q : SpineFaceInteriorSide k // q.1.1.verts (spineNextFin q.1.2) = .bdry i} =
        Fintype.card (SpineFaceCornerAt (k := k) (.bdry i)) - 1 := by
  classical
  have h1 : 1 ≤ Fintype.card (SpineFaceCornerAt (k := k) (.bdry i)) :=
    Fintype.card_pos_iff.mpr ⟨⟨(.bdryTri i, 1), by simp⟩⟩
  rw [Fintype.card_congr (bdryInteriorInCornerEquiv i)]
  have hsplit := Fintype.card_subtype_compl (fun x : SpineFaceCornerAt (k := k) (.bdry i) ↦
    x.1 = (.bdryTri i, 1))
  have hsub : Fintype.card {x : SpineFaceCornerAt (k :=
    k) (.bdry i) // x.1 = (.bdryTri i, 1)} = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨⟨(.bdryTri i, 1), by simp⟩, rfl⟩, fun y ↦ Subtype.ext (Subtype.ext y.2)⟩
  simp only [ne_eq] at *; rw [hsub] at hsplit; exact ⟨h1, by omega⟩

private lemma dirEdgeCount_boundary (σ : Tet) :
    dirEdgeCount T (.boundary σ) = 4 + 4 + ∑ m : ModelEdge,
      (Fintype.card (SpineFaceCornerAt (k := T.valence (T.edgeSlotOf σ m).1)
        (.bdry (T.edgeSlotOf σ m).2)) - 1) := by
  classical
  let e1 : {k : RetriDirKey T // T.retriDirKeySrc k = .boundary σ} ≃ (Fin 4 ⊕ Fin 4) ⊕
      Σ p : TetSlot T σ, {q : SpineFaceInteriorSide (T.valence p.1.1) //
        q.1.1.verts (spineNextFin q.1.2) = .bdry p.1.2} :=
    { toFun := fun ⟨k, hk⟩ ↦ match k, hk with
        | .bdryToApex _ v, _ => .inl (.inl v) | .bdryOuter _ f, _ => .inl (.inr f)
        | .spineInt e q, hk => let hbi := spineVert_eq_boundary_elim T e _ σ hk
          .inr ⟨⟨⟨e, hbi.choose⟩, hbi.choose_spec.2⟩, ⟨q, hbi.choose_spec.1⟩⟩
        | .apexToCenter _ _, hk | .centerToApex _ _, hk | .apexToRing _ _ _, hk
        | .ringToApex _ _ _, hk | .apexToBdry _ _, hk => by cases hk
      invFun := fun
        | .inl (.inl v) => ⟨.bdryToApex σ v, rfl⟩ | .inl (.inr f) => ⟨.bdryOuter σ f, rfl⟩
        | .inr ⟨⟨⟨e, i⟩, hσ⟩, ⟨q, hq⟩⟩ =>
          ⟨.spineInt e q, by rw [retriDirKeySrc_spineInt, hq, retriSpineVert_bdry, hσ]⟩
      left_inv := fun ⟨k, hk⟩ ↦ by
        cases k with
        | bdryToApex σ' _ | bdryOuter σ' _ =>
          have hk' : RetriVert.boundary σ' = .boundary σ :=
            hk; cases RetriVert.boundary.inj hk'; rfl
        | spineInt _ _ => rfl
        | apexToCenter _ _ | centerToApex _ _ | apexToRing _ _ _ | ringToApex _ _ _
        | apexToBdry _ _ => cases hk
      right_inv := fun
        | .inl (.inl _) | .inl (.inr _) => rfl
        | .inr ⟨⟨⟨e, i⟩, hσ⟩, ⟨q, hq⟩⟩ => by
          dsimp only
          have hk' : T.retriDirKeySrc (.spineInt e q) = .boundary σ := by
            rw [retriDirKeySrc_spineInt, hq, retriSpineVert_bdry, hσ]
          let hbi := spineVert_eq_boundary_elim T e _ σ hk'
          exact congrArg Sum.inr (bdry_dir_sigma_ext T
            (SpineFaceVert.bdry.inj (hbi.choose_spec.1.symm.trans hq)) rfl) }
  rw [dirEdgeCount, card_filter_eq_card_subtype, Fintype.card_congr e1, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  congr 1
  refine Fintype.sum_equiv (edgeSlotAtTetEquiv T σ) _ _ fun ⟨⟨e, i⟩, hσ⟩ ↦ ?_
  rw [(card_bdryInteriorInCorner i).2]
  exact congrArg (· - 1) (T.card_cornerAt_bdry_eq_of_slot_eq (T.edgeSlotOf_eq_of_step hσ rfl).symm)

private lemma retriSlotVertex_succ_ne_orig (τ : T.RetriTet) (c : Fin 3) (a : T.Vertex) :
    T.retriSlotVertex (τ, Fin.succ c) ≠ .orig a := by
  rw [retriSlotVertex_succ]; cases τ.tri.verts (sideTriVert τ.side c) <;> simp

private lemma slotVertCount_orig (a : T.Vertex) :
    slotVertCount T (.orig a) =
      3 * (Finset.univ.filter (fun x : Tet × Fin 4 ↦ T.vertexQuot x = a)).card +
      2 * ∑ e : T.Edge, ∑ side : Fin 2,
        (if T.apexVertex e side = a then spineRingCount (T.valence e) else 0) := by
  classical
  let e1 : {p : T.RetriTet × Fin 4 // T.retriSlotVertex p = .orig a} ≃
      {τ : T.RetriTet // T.apexVertex τ.edge τ.side = a} :=
    { toFun := fun ⟨⟨τ, f⟩, hf⟩ ↦ Fin.cases
        (fun hf0 ↦ ⟨τ, RetriVert.orig.inj (by rw [retriSlotVertex_zero] at hf0; exact hf0)⟩)
        (fun c hfc ↦ False.elim (retriSlotVertex_succ_ne_orig T τ c a hfc)) f hf
      invFun := fun ⟨τ, hτ⟩ ↦ ⟨(τ, 0),
        by rw [retriSlotVertex_zero]; exact congrArg RetriVert.orig hτ⟩
      left_inv := fun ⟨⟨τ, f⟩, hf⟩ ↦ by
        cases f using Fin.cases with
        | zero => rfl | succ c => exact False.elim (retriSlotVertex_succ_ne_orig T τ c a hf)
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hpart : Fintype.card {τ : T.RetriTet // T.apexVertex τ.edge τ.side = a} =
      ∑ e : T.Edge, ∑ side : Fin 2,
        if T.apexVertex e side = a then T.valence e + 2 * spineRingCount (T.valence e) else 0 := by
    let e2 : {τ : T.RetriTet // T.apexVertex τ.edge τ.side = a} ≃
        {p : Σ e : T.Edge, Fin 2 × SpineFaceTri (T.valence e) // T.apexVertex p.1 p.2.1 = a} :=
      { toFun := fun ⟨⟨e, side, t⟩, h⟩ ↦ ⟨⟨e, side, t⟩, h⟩, invFun :=
        fun ⟨⟨e, side, t⟩, h⟩ ↦ ⟨⟨e, side, t⟩, h⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
    rw [Fintype.card_congr e2, sum_edge_fin2_ite (γ := fun e ↦ SpineFaceTri (T.valence e))]
    simp_rw [card_spineFaceTri]
  have hval : (∑ e : T.Edge, ∑ side : Fin 2, if T.apexVertex e side = a then T.valence e else 0) =
      3 * (Finset.univ.filter (fun x : Tet × Fin 4 ↦ T.vertexQuot x = a)).card := by
    let e3 : {p : Σ e : T.Edge, Fin 2 × Fin (T.valence e) // T.apexVertex p.1 p.2.1 = a} ≃
        {x : Tet × Fin 4 // T.vertexQuot x = a} × Fin 3 :=
      { toFun := fun ⟨p, hp⟩ ↦ let q := retriStepToDirEdgeEquiv T p
          (⟨(q.1, q.2.src), (vertexQuot_retriStepToDirEdgeEquiv T p).trans hp⟩,
            (vertFin3ToDirectedModelEdge.symm q.2).2)
        invFun := fun ⟨⟨⟨σ, v⟩, hv⟩, c⟩ ↦
          let p := (retriStepToDirEdgeEquiv T).symm (σ, vertFin3ToDirectedModelEdge (v, c))
          ⟨p, by rw [← vertexQuot_retriStepToDirEdgeEquiv T p,
            (retriStepToDirEdgeEquiv T).apply_symm_apply]; exact hv⟩
        left_inv := fun ⟨p, _⟩ ↦ by
          apply Subtype.ext; dsimp only; set q := retriStepToDirEdgeEquiv T p
          have hsrc : (vertFin3ToDirectedModelEdge.symm q.2).1 = q.2.src :=
            congrArg DirectedModelEdge.src (vertFin3ToDirectedModelEdge.apply_symm_apply q.2)
          have hd : vertFin3ToDirectedModelEdge (q.2.src,
            (vertFin3ToDirectedModelEdge.symm q.2).2) = q.2 := by
            rw [← hsrc]; exact vertFin3ToDirectedModelEdge.apply_symm_apply q.2
          rw [hd, Prod.mk.eta]; exact (retriStepToDirEdgeEquiv T).symm_apply_apply p
        right_inv := fun ⟨⟨⟨σ, v⟩, hv⟩, c⟩ ↦ by
          dsimp only; have hq :=
            (retriStepToDirEdgeEquiv T).apply_symm_apply (σ, vertFin3ToDirectedModelEdge (v, c))
          refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
          · dsimp only; exact congrArg Prod.fst hq
          · exact congrArg (fun z : Tet × DirectedModelEdge ↦ z.2.src) hq
          · exact (congrArg (fun z : Tet × DirectedModelEdge ↦
              (vertFin3ToDirectedModelEdge.symm z.2).2) hq).trans
              (congrArg Prod.snd (vertFin3ToDirectedModelEdge.symm_apply_apply (v, c))) }
    have hcard :
        (∑ e : T.Edge, ∑ side : Fin 2, if T.apexVertex e side = a then T.valence e else 0) =
        ∑ e : T.Edge, ∑ side : Fin 2,
          if T.apexVertex e side = a then Fintype.card (Fin (T.valence e)) else 0 :=
      Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun side _ ↦ by rw [Fintype.card_fin]
    rw [hcard, ← sum_edge_fin2_ite (γ := fun e ↦ Fin (T.valence e)),
      Fintype.card_congr e3, Fintype.card_prod, Fintype.card_fin, mul_comm,
        card_filter_eq_card_subtype]
  have hsplit : (∑ e : T.Edge, ∑ side : Fin 2,
        if T.apexVertex e side = a then T.valence e + 2 * spineRingCount (T.valence e) else 0) =
      (∑ e : T.Edge, ∑ side : Fin 2, if T.apexVertex e side = a then T.valence e else 0) +
      2 * ∑ e : T.Edge, ∑ side : Fin 2,
        if T.apexVertex e side = a then spineRingCount (T.valence e) else 0 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> omega
  rw [slotVertCount, card_filter_eq_card_subtype, Fintype.card_congr e1, hpart, hsplit, hval]

private lemma retriDirKeySrc_spineInt_ne_orig (e : T.Edge)
    (q : SpineFaceInteriorSide (T.valence e)) (a : T.Vertex) :
    T.retriDirKeySrc (.spineInt e q) ≠ .orig a := by
  rw [retriDirKeySrc_spineInt]; cases q.1.1.verts (spineNextFin q.1.2) <;> simp

private lemma dirEdgeCount_orig (a : T.Vertex) :
    dirEdgeCount T (.orig a) =
      (Finset.univ.filter (fun dc : T.DirectedEdge ↦ T.directedEdgeSrc dc = a)).card +
      (Finset.univ.filter (fun x : Tet × Fin 4 ↦ T.vertexQuot x = a)).card +
      ∑ e : T.Edge, ∑ side : Fin 2,
        if T.apexVertex e side = a then spineRingCount (T.valence e) else 0 := by
  classical
  let e1 : {k : RetriDirKey T // T.retriDirKeySrc k = .orig a} ≃
      {dc : T.DirectedEdge // T.directedEdgeSrc dc = a} ⊕ {x : Tet × Fin 4 // T.vertexQuot x = a} ⊕
      {p : Σ e : T.Edge, Fin 2 × Fin (spineRingCount (T.valence e)) //
        T.apexVertex p.1 p.2.1 = a} :=
    { toFun := fun ⟨k, hk⟩ ↦ match k, hk with
        | .apexToCenter e side, hk => .inl ⟨edgeSideToDirectedEdge T (e, side),
            (directedEdgeSrc_edgeSideToDirectedEdge T e side).trans (RetriVert.orig.inj hk)⟩
        | .apexToBdry σ v, hk => .inr (.inl ⟨(σ, v), RetriVert.orig.inj hk⟩)
        | .apexToRing e side l, hk => .inr (.inr ⟨⟨e, (side, l)⟩, RetriVert.orig.inj hk⟩)
        | .centerToApex _ _, hk | .ringToApex _ _ _, hk | .bdryToApex _ _, hk
        | .bdryOuter _ _, hk => by cases hk
        | .spineInt _ q, hk => False.elim (retriDirKeySrc_spineInt_ne_orig T _ q a hk)
      invFun := fun
        | .inl ⟨dc, hdc⟩ => let p := (edgeSideToDirectedEdge T).symm dc
          ⟨.apexToCenter p.1 p.2, by
            change RetriVert.orig (T.apexVertex p.1 p.2) = _
            rw [← directedEdgeSrc_edgeSideToDirectedEdge T p.1 p.2, Prod.mk.eta,
              (edgeSideToDirectedEdge T).apply_symm_apply, hdc]⟩
        | .inr (.inl ⟨⟨σ, v⟩, hv⟩) => ⟨.apexToBdry σ v, congrArg RetriVert.orig hv⟩
        | .inr (.inr ⟨⟨e, side, l⟩, ha⟩) => ⟨.apexToRing e side l, congrArg RetriVert.orig ha⟩
      left_inv := fun ⟨k, hk⟩ ↦ by
        cases k with
        | apexToCenter e side =>
          apply Subtype.ext; dsimp only
          rw [(edgeSideToDirectedEdge T).symm_apply_apply (e, side)]
        | apexToBdry _ _ | apexToRing _ _ _ => rfl
        | centerToApex _ _ | ringToApex _ _ _ | bdryToApex _ _ | bdryOuter _ _ => cases hk
        | spineInt _ q => exact False.elim (retriDirKeySrc_spineInt_ne_orig T _ q a hk)
      right_inv := fun
        | .inl ⟨dc, _⟩ =>
          congrArg Sum.inl (Subtype.ext ((edgeSideToDirectedEdge T).apply_symm_apply dc))
        | .inr (.inl ⟨⟨_, _⟩, _⟩) | .inr (.inr ⟨⟨_, _, _⟩, _⟩) => rfl }
  have hring : Fintype.card
      {p : Σ e : T.Edge, Fin 2 × Fin (spineRingCount (T.valence e)) // T.apexVertex p.1 p.2.1 = a} =
      ∑ e : T.Edge, ∑ side : Fin 2, if T.apexVertex e side =
        a then spineRingCount (T.valence e) else 0 := by
    rw [sum_edge_fin2_ite (γ :=
      fun e ↦ Fin (spineRingCount (T.valence e)))]; simp_rw [Fintype.card_fin]
  rw [dirEdgeCount, card_filter_eq_card_subtype, Fintype.card_congr e1, Fintype.card_sum,
    Fintype.card_sum, card_filter_eq_card_subtype, card_filter_eq_card_subtype, hring, add_assoc]

private lemma two_mul_dirEdgeCount_eq_slotVertCount_add_four (v : T.RetriVert) :
    2 * dirEdgeCount T v = slotVertCount T v + 4 := by
  cases v with
  | faceCenter e =>
    have h1 := dirEdgeCount_interiorSpine T e .center (fun _ h ↦ by cases h)
    have h2 := slotVertCount_interiorSpine T e .center (fun _ h ↦ by cases h)
    rw [retriSpineVert_center] at h1 h2; rw [h1, h2]; ring
  | faceRing e l =>
    have h1 := dirEdgeCount_interiorSpine T e (.ring l) (fun _ h ↦ by cases h)
    have h2 := slotVertCount_interiorSpine T e (.ring l) (fun _ h ↦ by cases h)
    rw [retriSpineVert_ring] at h1 h2; rw [h1, h2]; ring
  | boundary σ =>
    rw [dirEdgeCount_boundary, slotVertCount_boundary]
    have hsum : ∑ m : ModelEdge, 2 * Fintype.card (SpineFaceCornerAt
          (k := T.valence (T.edgeSlotOf σ m).1) (.bdry (T.edgeSlotOf σ m).2)) =
        ∑ m : ModelEdge, (2 * (Fintype.card (SpineFaceCornerAt
          (k := T.valence (T.edgeSlotOf σ m).1) (.bdry (T.edgeSlotOf σ m).2)) - 1) + 2) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have h1 := (card_bdryInteriorInCorner (k :=
        T.valence (T.edgeSlotOf σ m).1) (T.edgeSlotOf σ m).2).1
      omega
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_modelEdge,
      smul_eq_mul, ← Finset.mul_sum]; omega
  | orig a => rw [dirEdgeCount_orig, slotVertCount_orig]; have :=
    T.two_mul_card_linkDirectedEdges_eq a; omega

private lemma retriVGEquiv_triDirectedEdgeSrcVertex (dc : T.retriDG.ConnectedComponent) :
    T.retriVGEquiv (triDirectedEdgeSrcVertex T.retriFaceGluing T.retriFaceGluing_involutive
      T.retriGluingPerm T.retriGluingPerm_face T.retriGluingPerm_symm T.retriGluingPerm_sign dc) =
      T.retriDirKeySrc (T.retriDGEquiv dc) := by
  refine ConnectedComponent.ind (fun x ↦ ?_) dc
  change T.retriVGEquiv (T.retriVG.connectedComponentMk (x.1, x.2.src)) =
    T.retriDirKeySrc (T.retriDirKey x)
  rw [T.retriVGEquiv_mk, T.retriDirKeySrc_eq]

/-- **Vertex-link Euler characteristic for $\mathcal{T}^\ast$**:
$2 v_0(\mathrm{lk}(a)) = v_2(\mathrm{lk}(a)) + 4$ for every vertex link of `T.retriFaceGluing`. -/
theorem retri_link_euler
    (a : (triVertexGraph T.retriFaceGluing T.retriFaceGluing_involutive T.retriGluingPerm
      T.retriGluingPerm_face T.retriGluingPerm_symm).ConnectedComponent) :
    2 * {dc | triDirectedEdgeSrcVertex T.retriFaceGluing T.retriFaceGluing_involutive
      T.retriGluingPerm T.retriGluingPerm_face T.retriGluingPerm_symm T.retriGluingPerm_sign dc =
      a}.ncard = a.supp.ncard + 4 := by
  classical
  set v := T.retriVGEquiv a
  have h1 : {dc | triDirectedEdgeSrcVertex T.retriFaceGluing T.retriFaceGluing_involutive
      T.retriGluingPerm T.retriGluingPerm_face T.retriGluingPerm_symm T.retriGluingPerm_sign dc =
      a}.ncard = dirEdgeCount T v := by
    rw [dirEdgeCount, ← Set.ncard_coe_finset, Finset.coe_filter_univ]
    refine Set.ncard_congr (fun dc _ ↦ T.retriDGEquiv dc)
      (fun dc hdc ↦ by rw [Set.mem_ofPred_eq, ← T.retriVGEquiv_triDirectedEdgeSrcVertex dc, hdc])
      (fun _ _ _ _ h ↦ T.retriDGEquiv.injective h)
      (fun k hk ↦ ⟨T.retriDGEquiv.symm k, T.retriVGEquiv.injective (by
        rw [T.retriVGEquiv_triDirectedEdgeSrcVertex, T.retriDGEquiv.apply_symm_apply, hk]),
        T.retriDGEquiv.apply_symm_apply k⟩)
  have h2 : a.supp.ncard = slotVertCount T v := by
    rw [slotVertCount, ← Set.ncard_coe_finset, Finset.coe_filter_univ]
    congr 1; ext p; simp only [ConnectedComponent.mem_supp_iff, Set.mem_ofPred_eq, v]
    exact ⟨fun hp ↦ by rw [← hp, T.retriVGEquiv_mk],
      fun hp ↦ T.retriVGEquiv.injective (by rw [T.retriVGEquiv_mk, hp])⟩
  rw [h1, h2]; exact T.two_mul_dirEdgeCount_eq_slotVertCount_add_four v

/-! ### 2. The Retriangulation `T.retriangulate : Triangulation3D T.RetriTet` -/

/-- The retriangulation $\mathcal{T}^\ast$ of `T : Triangulation3D Tet` (`retriangulate.tex`,
Section 4, lines 55–90), packaged as a `Triangulation3D T.RetriTet`. -/
noncomputable def retriangulate : Triangulation3D T.RetriTet where
  faceGluing := T.retriFaceGluing
  faceGluing_involutive := T.retriFaceGluing_involutive
  faceGluing_ne := T.retriFaceGluing_ne
  gluingPerm := T.retriGluingPerm
  gluingPerm_face := T.retriGluingPerm_face
  gluingPerm_symm := T.retriGluingPerm_symm
  gluingPerm_sign := T.retriGluingPerm_sign
  no_edge_fold := T.retri_no_edge_fold
  link_euler := T.retri_link_euler

@[simp] theorem retriangulate_faceGluing :
    T.retriangulate.faceGluing = T.retriFaceGluing := by unfold retriangulate; rfl

@[simp] theorem retriangulate_gluingPerm :
    T.retriangulate.gluingPerm = T.retriGluingPerm := by unfold retriangulate; rfl

/-- The dual graph of `T.retriangulate` agrees with `T.retriDualGraph`. -/
theorem retriangulate_dualGraph : T.retriangulate.dualGraph = T.retriDualGraph := by
  ext τ₁ τ₂
  simp only [Triangulation3D.dualGraph_adj_iff, retriDualGraph_adj_iff, retriangulate_faceGluing,
    and_congr_right_iff]
  intro _
  exact ⟨fun ⟨f₁, _, hf⟩ ↦ ⟨f₁, congrArg Prod.fst hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f, (T.retriFaceGluing (τ₁, f)).2, Prod.ext hf rfl⟩⟩

/-- Strict treewidth bound (Lemma 10):
$\mathrm{tw}(\mathcal{T}^\ast) < 36\,(\mathrm{tw}(\mathcal{T}) + 1)$. -/
theorem treewidth_retriangulate_lt : T.retriangulate.treewidth < 36 * (T.treewidth + 1) := by
  rw [Triangulation3D.treewidth_def, T.retriangulate_dualGraph]; exact T.treewidth_retriDualGraph_lt

/-- Linear treewidth bound (Appendix B, Claim 12):
$\mathrm{tw}(\mathcal{T}^\ast) \le 36\,\mathrm{tw}(\mathcal{T}) + 35$. -/
theorem treewidth_retriangulate_le : T.retriangulate.treewidth ≤ 36 * T.treewidth + 35 := by
  rw [Triangulation3D.treewidth_def, T.retriangulate_dualGraph]; exact T.treewidth_retriDualGraph_le

private lemma retriangulate_vertexGraph_eq : T.retriangulate.vertexGraph = T.retriVG := by
  unfold retriangulate; rfl

private lemma retriangulate_directedEdgeGraph_eq : T.retriangulate.directedEdgeGraph =
    T.retriDG := by
  unfold retriangulate; rfl

/-- Canonical equivalence classifying the vertices of `T.retriangulate` via `T.RetriVert`. -/
noncomputable def retriVertexEquiv : T.retriangulate.Vertex ≃ T.RetriVert :=
  (Equiv.cast (congrArg SimpleGraph.ConnectedComponent T.retriangulate_vertexGraph_eq)).trans
    T.retriVGEquiv

@[simp] theorem retriVertexEquiv_mk (x : T.RetriTet × Fin 4) :
    T.retriVertexEquiv (T.retriangulate.vertexQuot x) = T.retriSlotVertex x := by
  unfold retriVertexEquiv; dsimp only [Equiv.trans_apply, Equiv.cast_apply]
  have hmk : cast (congrArg SimpleGraph.ConnectedComponent T.retriangulate_vertexGraph_eq)
      (T.retriangulate.vertexQuot x) = T.retriVG.connectedComponentMk x := by
    cases T.retriangulate_vertexGraph_eq; rfl
  rw [hmk, T.retriVGEquiv_mk]

/-- Canonical equivalence classifying directed edges of `T.retriangulate` via `RetriDirKey T`. -/
noncomputable def retriDirectedEdgeEquiv : T.retriangulate.DirectedEdge ≃ RetriDirKey T :=
  (Equiv.cast (congrArg SimpleGraph.ConnectedComponent T.retriangulate_directedEdgeGraph_eq)).trans
    T.retriDGEquiv

@[simp] theorem retriDirectedEdgeEquiv_mk (x : T.RetriTet × DirectedModelEdge) :
    T.retriDirectedEdgeEquiv (T.retriangulate.directedEdgeQuot x) = T.retriDirKey x := by
  unfold retriDirectedEdgeEquiv; dsimp only [Equiv.trans_apply, Equiv.cast_apply]
  have hmk : cast (congrArg SimpleGraph.ConnectedComponent T.retriangulate_directedEdgeGraph_eq)
      (T.retriangulate.directedEdgeQuot x) = T.retriDG.connectedComponentMk x := by
    cases T.retriangulate_directedEdgeGraph_eq; rfl
  rw [hmk, T.retriDGEquiv_mk]

@[simp] theorem retriDirectedEdgeEquiv_symm_apply (k : RetriDirKey T) :
    T.retriDirectedEdgeEquiv.symm k = T.retriangulate.directedEdgeQuot (T.retriDirRep k) := by
  unfold retriDirectedEdgeEquiv; dsimp only [Equiv.symm_trans_apply, Equiv.cast_symm,
    Equiv.cast_apply]
  rw [T.retriDGEquiv_symm_apply]
  cases T.retriangulate_directedEdgeGraph_eq; rfl

/-! ### 3. Exact Counts and Definition 8 (`retriangulate.tex:63–69`) -/

/-- Exact tetrahedron count:
$|\mathcal{T}^\ast(3)| = \sum_{e \in \mathcal{T}(1)} 2\,(\mathrm{val}(e) + 2 m_e)$. -/
theorem numTetrahedra_retriangulate :
    T.retriangulate.numTetrahedra =
      ∑ e : T.Edge, 2 * (T.valence e + 2 * spineRingCount (T.valence e)) := by
  rw [Triangulation3D.numTetrahedra_def,
    T.card_retriTet_eq_sum]; exact Finset.sum_congr rfl fun e _ ↦ by ring

/-- Exact vertex count:
$|\mathcal{T}^\ast(0)| = \mathbf{v} + n + \sum_{e \in \mathcal{T}(1)} (m_e + 1)$. -/
theorem numVertices_retriangulate :
    T.retriangulate.numVertices =
      T.numVertices + T.numTetrahedra + ∑ e : T.Edge, (spineRingCount (T.valence e) + 1) := by
  rw [Triangulation3D.numVertices_def, Fintype.card_congr T.retriVertexEquiv,
    ← Fintype.card_congr T.retriVertEquiv, Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma]
  simp_rw [Fintype.card_option, Fintype.card_fin]; rfl

/-- Definition 8 (`retriangulate.tex`, lines 63–69) vertex type of `v : T.retriangulate.Vertex`. -/
noncomputable def retriangulateVertexType (v : T.retriangulate.Vertex) : RetriVertexType :=
  T.retriVertexType (T.retriVertexEquiv v)

private noncomputable def subtypeMapEquiv {α β : Type*} (e : α ≃ β) (P : α → Prop)
    (Q : β → Prop) (hPQ : ∀ x, P x ↔ Q (e x)) : {x : α // P x} ≃ {y : β // Q y} where
  toFun x := ⟨e x.1, (hPQ x.1).mp x.2⟩
  invFun y := ⟨e.symm y.1, (hPQ (e.symm y.1)).mpr (by simpa using y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- **Definition 8 (`retriangulate.tex`, lines 63–69)**: every vertex of `T.retriangulate` has type
`.origVertex`, `.spineBoundary`, or `.spineInterior`, bijecting with `T.Vertex`, `Tet`, and
`Σ e : T.Edge, Option (Fin (spineRingCount (T.valence e)))`. -/
theorem retriangulateVertexType_classification :
    (∀ v : T.retriangulate.Vertex,
      T.retriangulateVertexType v = .origVertex ∨ T.retriangulateVertexType v = .spineBoundary ∨
        T.retriangulateVertexType v = .spineInterior) ∧
    Nonempty ({v : T.retriangulate.Vertex // T.retriangulateVertexType v =
      .origVertex} ≃ T.Vertex) ∧
    Nonempty ({v : T.retriangulate.Vertex // T.retriangulateVertexType v = .spineBoundary} ≃ Tet) ∧
    Nonempty ({v : T.retriangulate.Vertex // T.retriangulateVertexType v = .spineInterior} ≃
      Σ e : T.Edge, Option (Fin (spineRingCount (T.valence e)))) := by
  let eAll := T.retriVertexEquiv.trans T.retriVertEquiv.symm
  let sumTy : (T.Vertex ⊕ Tet) ⊕ (Σ e : T.Edge, Option (Fin (spineRingCount (T.valence e)))) →
    RetriVertexType
    | .inl (.inl _) => .origVertex | .inl (.inr _) => .spineBoundary | .inr _ => .spineInterior
  have htype : ∀ v, T.retriangulateVertexType v = sumTy (eAll v) := fun v ↦ by
    unfold retriangulateVertexType
    have hv : T.retriVertexEquiv v = T.retriVertEquiv (eAll v) :=
      (T.retriVertEquiv.apply_symm_apply _).symm
    rw [hv]; rcases eAll v with (_ | _) | ⟨_, _ | _⟩ <;> rfl
  refine ⟨fun v ↦ ?_,
    ⟨(subtypeMapEquiv eAll _ (fun s ↦ sumTy s = .origVertex) (fun v ↦ by rw [htype v])).trans
      { toFun := fun ⟨s, hs⟩ ↦ match s, hs with | .inl (.inl a), _ => a
        invFun := fun a ↦ ⟨.inl (.inl a), rfl⟩
        left_inv := fun ⟨s, hs⟩ ↦ by rcases s with (_ | _) | _ <;> [rfl; cases hs; cases hs]
        right_inv := fun _ ↦ rfl }⟩,
    ⟨(subtypeMapEquiv eAll _ (fun s ↦ sumTy s = .spineBoundary) (fun v ↦ by rw [htype v])).trans
      { toFun := fun ⟨s, hs⟩ ↦ match s, hs with | .inl (.inr σ), _ => σ
        invFun := fun σ ↦ ⟨.inl (.inr σ), rfl⟩
        left_inv := fun ⟨s, hs⟩ ↦ by rcases s with (_ | _) | _ <;> [cases hs; rfl; cases hs]
        right_inv := fun _ ↦ rfl }⟩,
    ⟨(subtypeMapEquiv eAll _ (fun s ↦ sumTy s = .spineInterior) (fun v ↦ by rw [htype v])).trans
      { toFun := fun ⟨s, hs⟩ ↦ match s, hs with | .inr x, _ => x
        invFun := fun x ↦ ⟨.inr x, rfl⟩
        left_inv := fun ⟨s, hs⟩ ↦ by rcases s with (_ | _) | _ <;> [cases hs; cases hs; rfl]
        right_inv := fun _ ↦ rfl }⟩⟩
  rw [htype v]; rcases eAll v with (_ | _) | _ <;> simp [sumTy]

/-! ### 4. Exact Edge Valences and Lemma 9 (`\label{lem:valence}`, `retriangulate.tex:73–90`) -/

private noncomputable def dirKeyFiberCard (k : RetriDirKey T) : ℕ :=
  (Finset.univ.filter (fun x : T.RetriTet × DirectedModelEdge ↦ T.retriDirKey x = k)).card

/-- The valence of the undirected edge corresponding to `k : RetriDirKey T` equals the size of the
`T.retriDirKey`-fiber over `k`. -/
theorem valence_retriangulate_eq_card_filter_retriDirKey (k : RetriDirKey T) :
    T.retriangulate.valence
        (T.retriangulate.directedEdgeQuotToEdge (T.retriDirectedEdgeEquiv.symm k)) =
      (Finset.univ.filter (fun x : T.RetriTet × DirectedModelEdge ↦ T.retriDirKey x = k)).card := by
  classical
  set dc := T.retriDirectedEdgeEquiv.symm k
  rw [← T.retriangulate.ncard_supp_directedEdge_eq_valence dc, ← Set.ncard_coe_finset,
    Finset.coe_filter_univ]
  congr 1; ext x; simp only [ConnectedComponent.mem_supp_iff, Set.mem_ofPred_eq]
  change T.retriangulate.directedEdgeQuot x = dc ↔ T.retriDirKey x = k
  exact ⟨fun hx ↦ by simpa [dc] using congrArg T.retriDirectedEdgeEquiv hx,
    fun hx ↦ T.retriDirectedEdgeEquiv.injective (by simpa [dc] using hx)⟩

private lemma dirKeyFiberCard_revDirKey (k : RetriDirKey T) :
    dirKeyFiberCard T (T.revDirKey k) = dirKeyFiberCard T k := by
  classical
  rw [dirKeyFiberCard, dirKeyFiberCard, card_filter_eq_card_subtype, card_filter_eq_card_subtype]
  exact Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨(x.1, x.2.rev), by rw [T.retriDirKey_rev, hx, T.revDirKey_revDirKey]⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨(x.1, x.2.rev), by rw [T.retriDirKey_rev, hx]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }

private lemma apexDirKey_isApex (e : T.Edge) (side : Fin 2)
    (t : SpineFaceTri (T.valence e)) (c : Fin 3) :
    (∃ e' s', T.apexDirKey e side t c = .apexToCenter e' s') ∨
    (∃ e' s' l', T.apexDirKey e side t c = .apexToRing e' s' l') ∨
    (∃ σ v, T.apexDirKey e side t c = .apexToBdry σ v) := by
  dsimp only [apexDirKey]
  cases hv : t.verts (sideTriVert side c) with
  | center => exact Or.inl ⟨e, side, rfl⟩
  | ring l => exact Or.inr (Or.inl ⟨e, side, l, rfl⟩)
  | bdry _ => exact Or.inr (Or.inr ⟨_, _, rfl⟩)

private lemma bdryOuterDirKey_isBdryOuter (e : T.Edge) (side : Fin 2) (i : Fin (T.valence e))
    (b : Bool) :
    ∃ σ f, T.bdryOuterDirKey e side i b = .bdryOuter σ f := by
  dsimp only [bdryOuterDirKey]; split_ifs <;> exact ⟨_, _, rfl⟩

private lemma spineIntDirKey_isSpineInt (e : T.Edge) (t : SpineFaceTri (T.valence e))
    (s₁ s₂ : Fin 3) (hnb : ¬ IsBdrySide t (thirdFin3 s₁ s₂)) :
    ∃ e' q', T.spineIntDirKey e t s₁ s₂ hnb = .spineInt e' q' := by
  dsimp only [spineIntDirKey]; split_ifs <;> exact ⟨_, _, rfl⟩

private lemma retriDirKey_src_dst_ne_zero_of_bdryOuter_or_spineInt
    {x : T.RetriTet × DirectedModelEdge}
    (h : (∃ σ f, T.retriDirKey x = .bdryOuter σ f) ∨ (∃ e q, T.retriDirKey x = .spineInt e q)) :
    x.2.src ≠ 0 ∧ x.2.dst ≠ 0 := by
  refine ⟨fun hs ↦ ?_, fun hd ↦ ?_⟩
  · rw [retriDirKey_src_zero T hs] at h
    obtain ⟨_, _, ha⟩ | ⟨_, _, _, ha⟩ | ⟨_, _, ha⟩ := apexDirKey_isApex T _ _ _ _
    all_goals rw [ha] at h; rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · by_cases hs : x.2.src = 0
    · rw [retriDirKey_src_zero T hs] at h
      obtain ⟨_, _, ha⟩ | ⟨_, _, _, ha⟩ | ⟨_, _, ha⟩ := apexDirKey_isApex T _ _ _ _
      all_goals rw [ha] at h; rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · rw [retriDirKey_dst_zero T hd hs] at h
      obtain ⟨_, _, ha⟩ | ⟨_, _, _, ha⟩ | ⟨_, _, ha⟩ := apexDirKey_isApex T _ _ _ _
      all_goals rw [ha] at h; rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

private lemma src_eq_zero_of_retriDirKey_apex (x : T.RetriTet × DirectedModelEdge)
    (h : (∃ e side, T.retriDirKey x = .apexToCenter e side) ∨
      (∃ e side l, T.retriDirKey x = .apexToRing e side l) ∨
        (∃ σ v, T.retriDirKey x = .apexToBdry σ v)) :
    x.2.src = 0 := by
  by_contra hs
  by_cases hd : x.2.dst = 0
  · rw [retriDirKey_dst_zero T hd hs] at h
    obtain ⟨_, _, ha⟩ | ⟨_, _, _, ha⟩ | ⟨_, _, ha⟩ := apexDirKey_isApex T _ _ _ _
    all_goals rw [ha] at h; rcases h with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · by_cases hbo : ∃ i, x.1.tri = .bdryTri i ∧
        ((x.2.src = 2 ∧ x.2.dst = 3) ∨ (x.2.src = 3 ∧ x.2.dst = 2))
    · rcases hbo with ⟨i, htri, h23⟩; rcases x with ⟨⟨e', side', t'⟩, d'⟩
      dsimp only at htri hs hd h23
      have hτ : (⟨e', side', t'⟩ : T.RetriTet) = ⟨e', side', .bdryTri i⟩ :=
        T.retriTet_eq_iff.mpr ⟨rfl, rfl, heq_of_eq htri⟩
      rw [hτ, retriDirKey_bdryOuter T hs hd h23] at h
      obtain ⟨_, _, hb⟩ := bdryOuterDirKey_isBdryOuter T e' side' i (decide (d'.src = 2))
      rw [hb] at h; rcases h with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · rw [retriDirKey_spineInt T hs hd hbo] at h
      obtain ⟨_, _, hsp⟩ := spineIntDirKey_isSpineInt T _ _ _ _ _
      rw [hsp] at h; rcases h with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h

private lemma apexCornerPt_of_src_zero (x : T.RetriTet × DirectedModelEdge) (hs : x.2.src = 0) :
    let hd : x.2.dst ≠ 0 := fun h ↦ x.2.src_ne_dst (hs.trans h.symm)
    x = apexCornerPt T x.1.edge x.1.side x.1.tri (sideTriVert x.1.side (fin4Pred hd)) := by
  rcases x with ⟨⟨e, side, t⟩, d⟩; dsimp only [apexCornerPt] at hs ⊢
  refine Prod.ext rfl (DirectedModelEdge.ext hs ?_); simp [sideTriVert_apply_apply]

private lemma retriDirKey_apexCornerPt_cases (e : T.Edge) (side : Fin 2)
    (t : SpineFaceTri (T.valence e)) (s : Fin 3) :
    T.retriDirKey (apexCornerPt T e side t s) = match t.verts s with
      | .center => .apexToCenter e side
      | .ring l => .apexToRing e side l
      | .bdry i => let p :=
        T.edgeCycleStep e i; .apexToBdry p.1 (if side = 0 then p.2.src else p.2.dst) := by
  rw [retriDirKey_apexCornerPt]; simp only [apexDirKey, sideTriVert_apply_apply]; rfl

private abbrev ApexCornerTriple (T : Triangulation3D Tet) : Type _ :=
  Σ e : T.Edge, Fin 2 × SpineFaceTri (T.valence e) × Fin 3

private noncomputable def apexTripleKey : ApexCornerTriple T → RetriDirKey T
  | ⟨e, side, t, s⟩ => T.retriDirKey (apexCornerPt T e side t s)

private noncomputable def apexSrcZeroEquiv :
    {x : T.RetriTet × DirectedModelEdge // x.2.src = 0} ≃ ApexCornerTriple T where
  toFun x := let hd : x.1.2.dst ≠ 0 := fun h ↦ x.1.2.src_ne_dst (x.2.trans h.symm)
    ⟨x.1.1.edge, (x.1.1.side, x.1.1.tri, sideTriVert x.1.1.side (fin4Pred hd))⟩
  invFun p := ⟨apexCornerPt T p.1 p.2.1 p.2.2.1 p.2.2.2, rfl⟩
  left_inv x := Subtype.ext (apexCornerPt_of_src_zero T x.1 x.2).symm
  right_inv p := by rcases p with ⟨_, _, _, _⟩; simp [apexCornerPt]

private lemma card_fiber_apexKey (k : RetriDirKey T)
    (hk : ∀ x : T.RetriTet × DirectedModelEdge, T.retriDirKey x = k → x.2.src = 0) :
    dirKeyFiberCard T k = Fintype.card {p : ApexCornerTriple T // apexTripleKey T p = k} := by
  classical
  rw [dirKeyFiberCard, card_filter_eq_card_subtype]
  let e0 : {x : T.RetriTet × DirectedModelEdge // T.retriDirKey x = k} ≃
      {x : {x : T.RetriTet × DirectedModelEdge // x.2.src = 0} // T.retriDirKey x.1 = k} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, hk x hx⟩, hx⟩, invFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, hx⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  refine Fintype.card_congr (e0.trans (subtypeMapEquiv (apexSrcZeroEquiv T) _
    (fun p ↦ apexTripleKey T p = k) fun x ↦ ?_))
  exact iff_of_eq (congrArg (fun z ↦ T.retriDirKey z = k) (apexCornerPt_of_src_zero T x.1 x.2))

private def apexToInteriorKey (e : T.Edge) (side : Fin 2) :
    (w : SpineFaceVert (T.valence e)) → (∀ j, w ≠ .bdry j) → RetriDirKey T
  | .center, _ => .apexToCenter e side | .ring l, _ => .apexToRing e side l | .bdry j,
    hw => absurd rfl (hw j)

private lemma apexTriple_interior_elim {e : T.Edge} {side : Fin 2}
    {w : SpineFaceVert (T.valence e)} (hw : ∀ j, w ≠ .bdry j)
    {e' : T.Edge} {side' : Fin 2} {t : SpineFaceTri (T.valence e')} {s : Fin 3}
    (hp : apexTripleKey T ⟨e', side', t, s⟩ = apexToInteriorKey T e side w hw) :
    ∃ (he : e' = e), side' = side ∧ (he ▸ t.verts s) = w := by
  rw [apexTripleKey, retriDirKey_apexCornerPt_cases] at hp
  cases hv : t.verts s with
  | bdry _ => rw [hv] at hp; cases w with
    | center => cases hp | ring _ => cases hp | bdry j => exact absurd rfl (hw j)
  | center => rw [hv] at hp; cases w with
    | center => rcases RetriDirKey.apexToCenter.inj hp with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    | ring _ => cases hp | bdry j => exact absurd rfl (hw j)
  | ring _ => rw [hv] at hp; cases w with
    | center => cases hp | bdry j => exact absurd rfl (hw j)
    | ring _ =>
      rcases RetriDirKey.apexToRing.inj hp with ⟨rfl, rfl, hl⟩
      cases eq_of_heq hl; exact ⟨rfl, rfl, rfl⟩

private lemma card_apexToInterior (e : T.Edge) (side : Fin 2)
    (w : SpineFaceVert (T.valence e)) (hw : ∀ j, w ≠ .bdry j)
    (hk : ∀ x : T.RetriTet × DirectedModelEdge, T.retriDirKey x = apexToInteriorKey T e side w hw →
      x.2.src = 0) :
    dirKeyFiberCard T (apexToInteriorKey T e side w hw) =
      Fintype.card (SpineFaceCornerAt (k := T.valence e) w) := by
  classical
  rw [card_fiber_apexKey T _ hk]
  let e1 : {p : ApexCornerTriple T // apexTripleKey T p = apexToInteriorKey T e side w hw} ≃
      SpineFaceCornerAt (k := T.valence e) w :=
    { toFun := fun ⟨⟨e', side', t, s⟩, hp⟩ ↦
        have hel := apexTriple_interior_elim T hw hp
        ⟨(hel.choose ▸ t, s), by have hts := hel.choose_spec.2; cases hel.choose; exact hts⟩
      invFun := fun ⟨⟨t, s⟩, hs⟩ ↦ ⟨⟨e, side, t, s⟩, by
        rw [apexTripleKey, retriDirKey_apexCornerPt_cases, hs]
        cases w with | center => rfl | ring _ => rfl | bdry j => exact absurd rfl (hw j)⟩
      left_inv := fun ⟨⟨e', side', t, s⟩, hp⟩ ↦ by
        apply Subtype.ext; dsimp only
        rcases apexTriple_interior_elim T hw hp with ⟨rfl, rfl, _⟩; rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext rfl }
  exact Fintype.card_congr e1

private lemma valence_revDirKey (k : RetriDirKey T) :
    T.retriangulate.valence
        (T.retriangulate.directedEdgeQuotToEdge (T.retriDirectedEdgeEquiv.symm (T.revDirKey k))) =
      T.retriangulate.valence
        (T.retriangulate.directedEdgeQuotToEdge (T.retriDirectedEdgeEquiv.symm k)) := by
  rw [valence_retriangulate_eq_card_filter_retriDirKey,
    valence_retriangulate_eq_card_filter_retriDirKey]
  exact dirKeyFiberCard_revDirKey T k

/-- **Lemma 9, Type `{a, w}`**: exact valence of `.apexToCenter e side`. -/
theorem valence_apexToCenter (e : T.Edge) (side : Fin 2) :
    T.retriangulate.valence
        (T.retriangulate.directedEdgeQuotToEdge
          (T.retriDirectedEdgeEquiv.symm (.apexToCenter e side))) =
      if T.valence e ≤ 9 then T.valence e else spineRingCount (T.valence e) := by
  have : NeZero (T.valence e) := ⟨(T.valence_pos e).ne'⟩
  rw [valence_retriangulate_eq_card_filter_retriDirKey]
  change dirKeyFiberCard T (apexToInteriorKey T e side .center (fun _ h ↦ by cases h)) = _
  rw [card_apexToInterior T e side .center _ (fun x hx ↦
    src_eq_zero_of_retriDirKey_apex T x (Or.inl ⟨e, side, hx⟩)), card_spineFaceCornerAt_center]

/-- **Lemma 9, Type `{a, w}` (reversed)**: exact valence of `.centerToApex e side`. -/
theorem valence_centerToApex (e : T.Edge) (side : Fin 2) :
    T.retriangulate.valence
        (T.retriangulate.directedEdgeQuotToEdge
          (T.retriDirectedEdgeEquiv.symm (.centerToApex e side))) =
      if T.valence e ≤ 9 then T.valence e else spineRingCount (T.valence e) :=
  (T.valence_revDirKey (.apexToCenter e side)).trans (T.valence_apexToCenter e side)

/-- **Lemma 9, Type `{a, v_ℓ}`**: exact valence of `.apexToRing e side l`. -/
theorem valence_apexToRing (e : T.Edge) (side : Fin 2) (l : Fin (spineRingCount (T.valence e))) :
    T.retriangulate.valence
        (T.retriangulate.directedEdgeQuotToEdge
          (T.retriDirectedEdgeEquiv.symm (.apexToRing e side l))) =
      Fintype.card (SpineFaceCornerAt (k := T.valence e) (.ring l)) := by
  rw [valence_retriangulate_eq_card_filter_retriDirKey]
  change dirKeyFiberCard T (apexToInteriorKey T e side (.ring l) (fun _ h ↦ by cases h)) = _
  exact card_apexToInterior T e side (.ring l) _
    (fun x hx ↦ src_eq_zero_of_retriDirKey_apex T x (Or.inr (Or.inl ⟨e, side, l, hx⟩)))

/-- **Lemma 9, Type `{a, v_ℓ}` (reversed)**: exact valence of `.ringToApex e side l`. -/
theorem valence_ringToApex (e : T.Edge) (side : Fin 2) (l : Fin (spineRingCount (T.valence e))) :
    T.retriangulate.valence
        (T.retriangulate.directedEdgeQuotToEdge
          (T.retriDirectedEdgeEquiv.symm (.ringToApex e side l))) =
      Fintype.card (SpineFaceCornerAt (k := T.valence e) (.ring l)) :=
  (T.valence_revDirKey (.apexToRing e side l)).trans (T.valence_apexToRing e side l)

theorem valence_apexToRing_le (e : T.Edge) (side : Fin 2) (l : Fin (spineRingCount (T.valence e))) :
    T.retriangulate.valence
        (T.retriangulate.directedEdgeQuotToEdge
          (T.retriDirectedEdgeEquiv.symm (.apexToRing e side l))) ≤
      spineDegreeParam (T.valence e) + 3 := by
  rw [T.valence_apexToRing e side l]
  exact card_spineFaceCornerAt_ring_le (nine_lt_of_spineRingCount_pos l.pos) l

private abbrev BdrySlotAt (σ : Tet) (v : Fin 4) : Type _ :=
  {sl : Σ e : T.Edge, Fin (T.valence e) //
    (T.edgeCycleStep sl.1 sl.2).1 = σ ∧ v ∈ (T.edgeCycleStep sl.1 sl.2).2.toModelEdge.1}

private noncomputable def bdrySlotAtEquiv (σ : Tet) (v : Fin 4) :
    BdrySlotAt T σ v ≃ {m : ModelEdge // v ∈ m.1} where
  toFun x := ⟨(T.edgeCycleStep x.1.1 x.1.2).2.toModelEdge, x.2.2⟩
  invFun m := ⟨T.edgeSlotOf σ m.1, (T.edgeSlotOf_step σ m.1).1,
    by rw [(T.edgeSlotOf_step σ m.1).2]; exact m.2⟩
  left_inv x := Subtype.ext (T.edgeSlotOf_eq_of_step x.2.1 rfl)
  right_inv m := Subtype.ext (T.edgeSlotOf_step σ m.1).2

private lemma apexTriple_bdry_elim {σ : Tet} {v : Fin 4} {e : T.Edge} {side : Fin 2}
    {t : SpineFaceTri (T.valence e)} {s : Fin 3} (hp : apexTripleKey T ⟨e, side, t, s⟩ =
      .apexToBdry σ v) :
    ∃ i : Fin (T.valence e), t.verts s = .bdry i ∧ (T.edgeCycleStep e i).1 = σ ∧
      (if side = 0 then (T.edgeCycleStep e i).2.src else (T.edgeCycleStep e i).2.dst) = v := by
  rw [apexTripleKey, retriDirKey_apexCornerPt_cases] at hp
  cases hv : t.verts s with
  | center | ring _ => rw [hv] at hp; cases hp
  | bdry i => rw [hv] at hp; exact ⟨i, rfl, RetriDirKey.apexToBdry.inj hp⟩

private lemma bdrySlot_corner_sigma_ext {σ : Tet} {v : Fin 4} {e : T.Edge}
    {i₁ i₂ : Fin (T.valence e)} (hi : i₁ = i₂)
    {h₁ : (T.edgeCycleStep e i₁).1 = σ ∧ v ∈ (T.edgeCycleStep e i₁).2.toModelEdge.1}
    {h₂ : (T.edgeCycleStep e i₂).1 = σ ∧ v ∈ (T.edgeCycleStep e i₂).2.toModelEdge.1}
    {c₁ : SpineFaceCornerAt (k := T.valence e) (.bdry i₁)}
    {c₂ : SpineFaceCornerAt (k := T.valence e) (.bdry i₂)} (hc : c₁.1 = c₂.1) :
    (⟨⟨⟨e, i₁⟩, h₁⟩, c₁⟩ :
      Σ sl : BdrySlotAt T σ v, SpineFaceCornerAt (k := T.valence sl.1.1) (.bdry sl.1.2)) =
    ⟨⟨⟨e, i₂⟩, h₂⟩, c₂⟩ := by
  subst hi; rcases c₁ with ⟨_, _⟩; rcases c₂ with ⟨_, _⟩; dsimp only at hc; subst hc; rfl

private lemma apexBdryInvKey {σ : Tet} {v : Fin 4} {e : T.Edge} {i : Fin (T.valence e)}
    (hσ : (T.edgeCycleStep e i).1 = σ) (hm : v ∈ (T.edgeCycleStep e i).2.toModelEdge.1)
    {t : SpineFaceTri (T.valence e)} {s : Fin 3} (hs : t.verts s = .bdry i) :
    apexTripleKey T ⟨e, (if (T.edgeCycleStep e i).2.src = v then 0 else 1, t, s)⟩ =
      .apexToBdry σ v := by
  rw [apexTripleKey, retriDirKey_apexCornerPt_cases, hs]
  refine congrArg₂ RetriDirKey.apexToBdry hσ ?_
  rw [DirectedModelEdge.mem_toModelEdge_iff] at hm
  by_cases h : (T.edgeCycleStep e i).2.src = v
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, Fin.isValue,
    one_ne_zero]; exact (hm.resolve_left (fun h0 ↦ h h0.symm)).symm

/-- **Lemma 9, Type `{a, u_i}`**: exact valence of `.apexToBdry σ v`, bounded by `9`. -/
theorem valence_apexToBdry (σ : Tet) (v : Fin 4) :
    T.retriangulate.valence
        (T.retriangulate.directedEdgeQuotToEdge
          (T.retriDirectedEdgeEquiv.symm (.apexToBdry σ v))) =
      ∑ m ∈ Finset.univ.filter (fun m : ModelEdge ↦ v ∈ m.1),
        Fintype.card
          (SpineFaceCornerAt (k := T.valence (T.edgeSlotOf σ m).1)
            (.bdry (T.edgeSlotOf σ m).2)) := by
  classical
  rw [valence_retriangulate_eq_card_filter_retriDirKey, ← dirKeyFiberCard]
  rw [card_fiber_apexKey T (.apexToBdry σ v)
    (fun x hx ↦ src_eq_zero_of_retriDirKey_apex T x (Or.inr (Or.inr ⟨σ, v, hx⟩)))]
  let e1 : {p : ApexCornerTriple T // apexTripleKey T p = .apexToBdry σ v} ≃
      Σ sl : BdrySlotAt T σ v, SpineFaceCornerAt (k := T.valence sl.1.1) (.bdry sl.1.2) :=
    { toFun := fun ⟨⟨e, side, t, s⟩, hp⟩ ↦
        let hbi := apexTriple_bdry_elim T hp
        have hm : v ∈ (T.edgeCycleStep e hbi.choose).2.toModelEdge.1 := by
          rw [DirectedModelEdge.mem_toModelEdge_iff]
          rcases fin2_cases side with rfl | rfl
          · exact Or.inl hbi.choose_spec.2.2.symm
          · exact Or.inr hbi.choose_spec.2.2.symm
        ⟨⟨⟨e, hbi.choose⟩, hbi.choose_spec.2.1, hm⟩, ⟨(t, s), hbi.choose_spec.1⟩⟩
      invFun := fun ⟨⟨⟨e, i⟩, hσ, hm⟩, ⟨⟨t, s⟩, hs⟩⟩ ↦
        ⟨⟨e, (if (T.edgeCycleStep e i).2.src = v then 0 else 1, t, s)⟩,
          apexBdryInvKey T hσ hm hs⟩
      left_inv := fun ⟨⟨e, side, t, s⟩, hp⟩ ↦ by
        apply Subtype.ext; dsimp only
        have hv := (apexTriple_bdry_elim T hp).choose_spec.2.2
        have hside :
            (if (T.edgeCycleStep e (apexTriple_bdry_elim T hp).choose).2.src = v
              then (0 : Fin 2) else 1) = side := by
          rcases fin2_cases side with rfl | rfl
          · simp only [↓reduceIte] at hv; simp [hv]
          · simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hv
            have hne : (T.edgeCycleStep e (apexTriple_bdry_elim T hp).choose).2.src ≠ v :=
              fun hs' ↦ (T.edgeCycleStep e _).2.src_ne_dst (hs'.trans hv.symm)
            simp [hne]
        rw [hside]
      right_inv := fun ⟨sl, c⟩ ↦ by
        rcases sl with ⟨⟨e, i⟩, hσ, hm⟩; dsimp only at c ⊢; rcases c with ⟨⟨t, s⟩, hs⟩
        refine bdrySlot_corner_sigma_ext T ?_ rfl
        exact SpineFaceVert.bdry.inj
          ((apexTriple_bdry_elim T (apexBdryInvKey T hσ hm hs)).choose_spec.1.symm.trans hs) }
  rw [Fintype.card_congr e1, Fintype.card_sigma]
  refine (Fintype.sum_equiv (bdrySlotAtEquiv T σ v) _ _ fun sl ↦ ?_).trans
    ((sum_subtype_eq_sum_ite (fun m : ModelEdge ↦ v ∈ m.1) _).trans (Finset.sum_filter _ _).symm)
  dsimp only [bdrySlotAtEquiv]
  exact T.card_cornerAt_bdry_eq_of_slot_eq (T.edgeSlotOf_eq_of_step sl.2.1 rfl).symm

/-- **Lemma 9, Type `{a, u_i}` (reversed)**: exact valence of `.bdryToApex σ v`. -/
theorem valence_bdryToApex (σ : Tet) (v : Fin 4) :
    T.retriangulate.valence
        (T.retriangulate.directedEdgeQuotToEdge
          (T.retriDirectedEdgeEquiv.symm (.bdryToApex σ v))) =
      ∑ m ∈ Finset.univ.filter (fun m : ModelEdge ↦ v ∈ m.1),
        Fintype.card
          (SpineFaceCornerAt (k := T.valence (T.edgeSlotOf σ m).1) (.bdry (T.edgeSlotOf σ m).2)) :=
  (T.valence_revDirKey (.apexToBdry σ v)).trans (T.valence_apexToBdry σ v)

theorem valence_apexToBdry_le (σ : Tet) (v : Fin 4) :
    T.retriangulate.valence
        (T.retriangulate.directedEdgeQuotToEdge
          (T.retriDirectedEdgeEquiv.symm (.apexToBdry σ v))) ≤ 9 := by
  rw [T.valence_apexToBdry σ v]
  have hcard3 : (Finset.univ.filter (fun m : ModelEdge ↦ v ∈ m.1)).card = 3 := by revert v; decide
  calc ∑ m ∈ Finset.univ.filter (fun m : ModelEdge ↦ v ∈ m.1),
        Fintype.card
          (SpineFaceCornerAt (k := T.valence (T.edgeSlotOf σ m).1) (.bdry (T.edgeSlotOf σ m).2))
      ≤ ∑ _m ∈ Finset.univ.filter (fun m : ModelEdge ↦ v ∈ m.1), 3 :=
        Finset.sum_le_sum fun _ _ ↦ card_spineFaceCornerAt_bdry_le _
    _ = 9 := by rw [Finset.sum_const, hcard3]; rfl

private lemma spineInt_branch_of_retriDirKey {e : T.Edge}
    {q : SpineFaceInteriorSide (T.valence e)} {x : T.RetriTet × DirectedModelEdge}
    (hx : T.retriDirKey x = .spineInt e q) :
    x.2.src ≠ 0 ∧ x.2.dst ≠ 0 ∧
      ¬ (∃ i, x.1.tri = .bdryTri i ∧ ((x.2.src = 2 ∧ x.2.dst = 3) ∨ (x.2.src = 3 ∧
        x.2.dst = 2))) := by
  obtain ⟨hs, hd⟩ := retriDirKey_src_dst_ne_zero_of_bdryOuter_or_spineInt T (Or.inr ⟨e, q, hx⟩)
  refine ⟨hs, hd, ?_⟩
  rintro ⟨i, htri, h23⟩; rcases x with ⟨⟨e', side', t'⟩, d'⟩; dsimp only at htri hs hd h23
  have hτ : (⟨e', side', t'⟩ : T.RetriTet) = ⟨e', side', .bdryTri i⟩ :=
    T.retriTet_eq_iff.mpr ⟨rfl, rfl, heq_of_eq htri⟩
  rw [hτ, retriDirKey_bdryOuter T hs hd h23] at hx
  obtain ⟨_, _, hb⟩ := bdryOuterDirKey_isBdryOuter T e' side' i (decide (d'.src = 2))
  rw [hb] at hx; cases hx

private lemma sideTriVert_fin4Pred_eq {side : Fin 2} {c : Fin 4} {s : Fin 3}
    (hc : c = (sideTriVert side s).succ) (h : c ≠ 0) : sideTriVert side (fin4Pred h) = s := by
  subst hc; have h1 : fin4Pred h = sideTriVert side s := Fin.ext (by rw [val_fin4Pred]; simp)
  rw [h1, sideTriVert_apply_apply]

/-- **Lemma 9, Types `{w, v_ℓ}` and `{v_ℓ, u_i}`**: exact valence `4` for `.spineInt e q`. -/
theorem valence_spineInt (e : T.Edge) (q : SpineFaceInteriorSide (T.valence e)) :
    T.retriangulate.valence
        (T.retriangulate.directedEdgeQuotToEdge
          (T.retriDirectedEdgeEquiv.symm (.spineInt e q))) = 4 := by
  classical
  rw [valence_retriangulate_eq_card_filter_retriDirKey, card_filter_eq_card_subtype]
  let p := interiorSidePartner q
  let pt : Fin 2 → Bool → T.RetriTet × DirectedModelEdge := fun side pos ↦
    if pos then spineIntPt T e side q.1.1 (spineNextFin q.1.2) (spinePrevFin q.1.2)
      (spineNextFin_ne_spinePrevFin (by decide) q.1.2)
    else spineIntPt T e side p.1.1 (spinePrevFin p.1.2) (spineNextFin p.1.2)
      (spineNextFin_ne_spinePrevFin (by decide) p.1.2).symm
  have hpt_key : ∀ side pos, T.retriDirKey (pt side pos) = .spineInt e q := fun side pos ↦ by
    cases pos <;> simp only [pt, ↓reduceIte, Bool.false_eq_true]
    · rw [retriDirKey_spineIntPt_neg]; simp [p]
    · exact retriDirKey_spineIntPt_pos T e side q
  let e1 : {x : T.RetriTet × DirectedModelEdge // T.retriDirKey x = .spineInt e q} ≃ Fin 2 × Bool :=
    { toFun := fun ⟨x, hx⟩ ↦
        let hbr := spineInt_branch_of_retriDirKey T hx
        let s₁ := sideTriVert x.1.side (fin4Pred hbr.1)
        let s₂ := sideTriVert x.1.side (fin4Pred hbr.2.1)
        (x.1.side, decide (s₁ = spineNextFin (thirdFin3 s₁ s₂)))
      invFun := fun ⟨side, pos⟩ ↦ ⟨pt side pos, hpt_key side pos⟩
      left_inv := fun ⟨⟨⟨e', side, t⟩, d⟩, hx⟩ ↦ by
        apply Subtype.ext; dsimp only
        have hbr := spineInt_branch_of_retriDirKey T hx
        rcases spineIntPt_of_dir T e' side t hbr.1 hbr.2.1 hbr.2.2 with ⟨r, hr | hr⟩
        · have hkr : RetriDirKey.spineInt e' r = .spineInt e q :=
            (retriDirKey_spineIntPt_pos T e' side r).symm.trans (by rw [← hr]; exact hx)
          obtain ⟨rfl, hrq⟩ := RetriDirKey.spineInt.inj hkr; obtain rfl : r = q := eq_of_heq hrq
          have h1 := sideTriVert_fin4Pred_eq (congrArg (fun z ↦ z.2.src) hr) hbr.1
          have h2 := sideTriVert_fin4Pred_eq (congrArg (fun z ↦ z.2.dst) hr) hbr.2.1
          have hnext : decide (sideTriVert side (fin4Pred hbr.1) = spineNextFin (thirdFin3
              (sideTriVert side (fin4Pred hbr.1)) (sideTriVert side (fin4Pred hbr.2.1)))) =
                true := by
            rw [h1, h2, thirdFin3_next_prev, decide_eq_true_eq]
          dsimp only [pt]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnext h)]; exact hr.symm
        · have hkr : RetriDirKey.spineInt e' (interiorSidePartner r) = .spineInt e q :=
            (retriDirKey_spineIntPt_neg T e' side r).symm.trans (by rw [← hr]; exact hx)
          obtain ⟨rfl, hq'⟩ := RetriDirKey.spineInt.inj hkr
          obtain rfl : r = p := by
            have hq'' : interiorSidePartner r = q := eq_of_heq hq'
            dsimp only [p]; rw [← hq'', interiorSidePartner_apply_apply]
          have h1 := sideTriVert_fin4Pred_eq (congrArg (fun z ↦ z.2.src) hr) hbr.1
          have h2 := sideTriVert_fin4Pred_eq (congrArg (fun z ↦ z.2.dst) hr) hbr.2.1
          have hnot : decide (sideTriVert side (fin4Pred hbr.1) = spineNextFin (thirdFin3
              (sideTriVert side (fin4Pred hbr.1)) (sideTriVert side (fin4Pred hbr.2.1)))) ≠
                true := by
            rw [h1, h2, thirdFin3_spineNext_spinePrev_swap, ne_eq, decide_eq_true_eq]
            exact (spineNextFin_ne_spinePrevFin (by decide) p.1.2).symm
          dsimp only [pt]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]; exact hr.symm
      right_inv := fun ⟨side, pos⟩ ↦ by
        cases pos <;> simp only [pt, Bool.false_eq_true, ↓reduceIte, spineIntPt]
        · refine Prod.ext rfl ?_
          rw [sideTriVert_fin4Pred_eq rfl, sideTriVert_fin4Pred_eq rfl,
            thirdFin3_spineNext_spinePrev_swap]
          exact decide_eq_false (spineNextFin_ne_spinePrevFin (by decide) p.1.2).symm
        · refine Prod.ext rfl ?_
          rw [sideTriVert_fin4Pred_eq rfl, sideTriVert_fin4Pred_eq rfl, thirdFin3_next_prev]; simp }
  rw [Fintype.card_congr e1, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]

private lemma bdryOuter_branch_of_retriDirKey {σ : Tet} {f : Fin 4}
    {x : T.RetriTet × DirectedModelEdge} (hx : T.retriDirKey x = .bdryOuter σ f) :
    x.2.src ≠ 0 ∧ x.2.dst ≠ 0 ∧ ∃ i : Fin (T.valence x.1.edge), x.1.tri = .bdryTri i ∧
      ((x.2.src = 2 ∧ x.2.dst = 3) ∨ (x.2.src = 3 ∧ x.2.dst = 2)) := by
  obtain ⟨hs, hd⟩ := retriDirKey_src_dst_ne_zero_of_bdryOuter_or_spineInt T (Or.inl ⟨σ, f, hx⟩)
  refine ⟨hs, hd, ?_⟩
  by_contra hno; rw [retriDirKey_spineInt T hs hd hno] at hx
  obtain ⟨_, _, hsp⟩ := spineIntDirKey_isSpineInt T _ _ _ _ _; rw [hsp] at hx; cases hx

private lemma rightHandOutFace_next_rev {σ : Tet} {f : Fin 4} {p : Tet × DirectedModelEdge}
    (hfg : T.faceGluing (p.1, rightHandOutFace p.2.src p.2.dst p.2.src_ne_dst) = (σ, f)) :
    let d := (T.nextDirectedEdge p).2.rev; rightHandOutFace d.src d.dst d.src_ne_dst = f := by
  dsimp only; set fp := rightHandOutFace p.2.src p.2.dst p.2.src_ne_dst
  have hsrc : (T.nextDirectedEdge p).2.rev.src = T.gluingPerm (p.1, fp) p.2.dst := rfl
  have hdst : (T.nextDirectedEdge p).2.rev.dst = T.gluingPerm (p.1, fp) p.2.src := rfl
  have hcon := rightHandOutFace_congr hsrc hdst (h₁ := (T.nextDirectedEdge p).2.rev.src_ne_dst)
    (h₂ := (T.gluingPerm (p.1, fp)).injective.ne p.2.src_ne_dst.symm)
  rw [hcon, rightHandOutFace_swap _ _ ((T.gluingPerm (p.1, fp)).injective.ne p.2.src_ne_dst),
    ← apply_rightHandOutFace_of_sign_eq_neg_one (T.gluingPerm_sign (p.1, fp)) _ _ p.2.src_ne_dst,
    T.gluingPerm_face]
  exact congrArg Prod.snd hfg

private noncomputable def bdryOuterPt (σ : Tet) (d₀ : DirectedModelEdge) (b : Bool) :
    T.RetriTet × DirectedModelEdge :=
  let τ := (bdryOuterAnchor T σ d₀).1
  if b then (τ, ⟨2, 3, by decide⟩) else (⟨τ.edge, 1 - τ.side, τ.tri⟩, ⟨3, 2, by decide⟩)

private lemma retriDirKey_bdryOuterPt (σ : Tet) (f : Fin 4) {d₀ : DirectedModelEdge}
    (hd₀ : rightHandOutFace d₀.src d₀.dst d₀.src_ne_dst = f) (b : Bool) :
    T.retriDirKey (bdryOuterPt T σ d₀ b) = .bdryOuter σ f := by
  cases b
  · have hnext : T.retriNext (bdryOuterPt T σ d₀ false) = bdryOuterAnchor T σ d₀ := by
      dsimp only [bdryOuterPt]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true)]
      dsimp only [bdryOuterAnchor]
      by_cases h :
          (T.edgeCycleStep (T.edgeSlotOf σ d₀.toModelEdge).1
            (T.edgeSlotOf σ d₀.toModelEdge).2).2 = d₀
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
        dsimp only; rw [retriNext_bdryOuter_32]; rfl
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
        dsimp only; rw [retriNext_bdryOuter_32]; rfl
    rw [← T.retriNext_retriDirKey, hnext, retriDirKey_bdryOuterAnchor T σ f d₀ hd₀]
  · have h2 : (bdryOuterAnchor T σ d₀).2 = ⟨2, 3, by decide⟩ := by
      dsimp only [bdryOuterAnchor]; split_ifs <;> rfl
    rw [show bdryOuterPt T σ d₀ true = bdryOuterAnchor T σ d₀ from Prod.ext rfl h2.symm,
      retriDirKey_bdryOuterAnchor T σ f d₀ hd₀]

private lemma bdryOuterAnchor_eq_pos {σ : Tet} {e : T.Edge} {i : Fin (T.valence e)}
    (hσ : (T.edgeCycleStep e i).1 = σ) :
    bdryOuterAnchor T σ (T.edgeCycleStep e i).2 = (⟨e, 0, .bdryTri i⟩, ⟨2, 3, by decide⟩) := by
  dsimp only [bdryOuterAnchor]
  have hfn : ∀ sl : Σ e : T.Edge, Fin (T.valence e), sl = ⟨e, i⟩ →
      (if (T.edgeCycleStep sl.1 sl.2).2 = (T.edgeCycleStep e i).2 then
        (⟨sl.1, 0, .bdryTri sl.2⟩, ⟨2, 3, by decide⟩)
      else (⟨sl.1, 1, .bdryTri (spinePrevFin sl.2)⟩, ⟨2, 3, by decide⟩) :
        T.RetriTet × DirectedModelEdge) = (⟨e, 0, .bdryTri i⟩, ⟨2, 3, by decide⟩) := by
          rintro _ rfl; simp
  exact hfn _ (T.edgeSlotOf_eq_of_step hσ rfl)

private lemma bdryOuterAnchor_eq_neg {σ : Tet} {e : T.Edge} {i : Fin (T.valence e)}
    (hσ : (T.nextDirectedEdge (T.edgeCycleStep e i)).1 = σ) :
    bdryOuterAnchor T σ (T.nextDirectedEdge (T.edgeCycleStep e i)).2.rev =
      (⟨e, 1, .bdryTri i⟩, ⟨2, 3, by decide⟩) := by
  dsimp only [bdryOuterAnchor]; set p := T.nextDirectedEdge (T.edgeCycleStep e i)
  have hnx : T.edgeCycleStep e (spineNextFin i) = p := T.edgeCycleStep_spineNextFin e i
  have hfn : ∀ sl : Σ e : T.Edge, Fin (T.valence e), sl = ⟨e, spineNextFin i⟩ →
      (if (T.edgeCycleStep sl.1 sl.2).2 = p.2.rev then
        (⟨sl.1, 0, .bdryTri sl.2⟩, ⟨2, 3, by decide⟩)
      else (⟨sl.1, 1, .bdryTri (spinePrevFin sl.2)⟩, ⟨2, 3, by decide⟩) :
        T.RetriTet × DirectedModelEdge) = (⟨e, 1, .bdryTri i⟩, ⟨2, 3, by decide⟩) := by
    rintro _ rfl
    rw [hnx, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (DirectedModelEdge.rev_ne _)),
      spinePrevFin_spineNextFin]
  exact hfn _ (T.edgeSlotOf_eq_of_step (by rw [hnx]; exact hσ) (by rw [hnx]; simp))

private lemma retriDirKey_bdryOuter_of_eq {τ : T.RetriTet} {d : DirectedModelEdge}
    {i : Fin (T.valence τ.edge)} (htri : τ.tri = .bdryTri i) (hs : d.src ≠ 0) (hd : d.dst ≠ 0)
    (h23 : (d.src = 2 ∧ d.dst = 3) ∨ (d.src = 3 ∧ d.dst = 2)) :
    T.retriDirKey (τ, d) = T.bdryOuterDirKey τ.edge τ.side i (decide (d.src = 2)) := by
  rcases τ with ⟨e', side', t'⟩; dsimp only at htri ⊢
  have hτ : (⟨e', side', t'⟩ : T.RetriTet) = ⟨e', side', .bdryTri i⟩ :=
    T.retriTet_eq_iff.mpr ⟨rfl, rfl, heq_of_eq htri⟩
  rw [hτ, retriDirKey_bdryOuter T hs hd h23]

private noncomputable def bdryOuterToDirBool (σ : Tet) (f : Fin 4)
    (x : T.RetriTet × DirectedModelEdge) (hx : T.retriDirKey x = .bdryOuter σ f) :
    {d₀ : DirectedModelEdge // rightHandOutFace d₀.src d₀.dst d₀.src_ne_dst = f} × Bool :=
  let hbr := bdryOuter_branch_of_retriDirKey T hx
  let i := hbr.2.2.choose; let b := decide (x.2.src = 2); let p := T.edgeCycleStep x.1.edge i
  have hx' : bdryOuterDirKey T x.1.edge x.1.side i b = .bdryOuter σ f := by
    rw [← hx, retriDirKey_bdryOuter_of_eq T hbr.2.2.choose_spec.1 hbr.1 hbr.2.1
      hbr.2.2.choose_spec.2]
  if hdec : decide ((x.1.side = 0) ↔ b = true) = true then
    (⟨p.2, by
      dsimp only [bdryOuterDirKey] at hx'; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdec h)] at hx'
      exact (RetriDirKey.bdryOuter.inj hx').2⟩, b)
  else
    (⟨(T.nextDirectedEdge p).2.rev, by
      dsimp only [bdryOuterDirKey] at hx'; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdec)] at hx'
      exact rightHandOutFace_next_rev T
        (Prod.ext (RetriDirKey.bdryOuter.inj hx').1 (RetriDirKey.bdryOuter.inj hx').2)⟩, b)

private lemma bdryOuterToDirBool_congr {σ : Tet} {f : Fin 4} {x y : T.RetriTet × DirectedModelEdge}
    (hxy : x = y) (hx : T.retriDirKey x = .bdryOuter σ f) (hy : T.retriDirKey y = .bdryOuter σ f) :
    bdryOuterToDirBool T σ f x hx = bdryOuterToDirBool T σ f y hy := by subst hxy; rfl

private lemma bdryOuterToDirBool_bdryTri {σ : Tet} {f : Fin 4} {e : T.Edge} {side : Fin 2}
    {i : Fin (T.valence e)} {d : DirectedModelEdge} (hx : T.retriDirKey (⟨e, side, .bdryTri i⟩, d) =
      .bdryOuter σ f) :
    (bdryOuterToDirBool T σ f (⟨e, side, .bdryTri i⟩, d) hx).1.1 =
      (if decide ((side = 0) ↔ decide (d.src = 2) = true) = true then (T.edgeCycleStep e i).2
        else (T.nextDirectedEdge (T.edgeCycleStep e i)).2.rev) ∧
    (bdryOuterToDirBool T σ f (⟨e, side, .bdryTri i⟩, d) hx).2 = decide (d.src = 2) := by
  have hi : (bdryOuter_branch_of_retriDirKey T hx).2.2.choose = i :=
    SpineFaceTri.bdryTri.inj (bdryOuter_branch_of_retriDirKey T hx).2.2.choose_spec.1.symm
  dsimp only [bdryOuterToDirBool]; split_ifs
  · exact ⟨congrArg (fun j ↦ (T.edgeCycleStep e j).2) hi, rfl⟩
  · exact ⟨congrArg (fun j ↦ (T.nextDirectedEdge (T.edgeCycleStep e j)).2.rev) hi, rfl⟩

/-- **Lemma 9, Type `{u_i, u_{i+1}}` and `retriangulate.tex:86` counterexample**:
every outer boundary edge `.bdryOuter σ f` of $\mathcal{T}^\ast$ has exact valence `6`. -/
theorem valence_bdryOuter_eq_six (σ : Tet) (f : Fin 4) :
    T.retriangulate.valence (T.retriangulate.directedEdgeQuotToEdge
        (T.retriDirectedEdgeEquiv.symm (.bdryOuter σ f))) = 6 := by
  classical
  rw [valence_retriangulate_eq_card_filter_retriDirKey, card_filter_eq_card_subtype]
  let e1 : {x : T.RetriTet × DirectedModelEdge // T.retriDirKey x = .bdryOuter σ f} ≃
      {d₀ : DirectedModelEdge // rightHandOutFace d₀.src d₀.dst d₀.src_ne_dst = f} × Bool :=
    { toFun := fun ⟨x, hx⟩ ↦ bdryOuterToDirBool T σ f x hx
      invFun := fun ⟨⟨d₀, hd₀⟩, b⟩ ↦ ⟨bdryOuterPt T σ d₀ b, retriDirKey_bdryOuterPt T σ f hd₀ b⟩
      left_inv := fun ⟨⟨⟨e', side', t'⟩, d'⟩, hx⟩ ↦ by
        apply Subtype.ext; dsimp only
        have hbr := bdryOuter_branch_of_retriDirKey T hx
        set i := hbr.2.2.choose; have htri : t' = .bdryTri i := hbr.2.2.choose_spec.1
        have h23 := hbr.2.2.choose_spec.2
        have hpt : ((⟨e', side', t'⟩ : T.RetriTet), d') = (⟨e', side', .bdryTri i⟩, d') :=
          Prod.ext (T.retriTet_eq_iff.mpr ⟨rfl, rfl, heq_of_eq htri⟩) rfl
        have hx_pt : T.retriDirKey (⟨e', side', .bdryTri i⟩, d') = .bdryOuter σ f := hpt ▸ hx
        have hdb := bdryOuterToDirBool_bdryTri T hx_pt
        rw [bdryOuterToDirBool_congr T hpt hx hx_pt]
        have hx' : bdryOuterDirKey T e' side' i (decide (d'.src = 2)) = .bdryOuter σ f := by
          rw [← hx_pt, retriDirKey_bdryOuter T hbr.1 hbr.2.1 h23]
        by_cases hdec : decide ((side' = 0) ↔ decide (d'.src = 2) = true) = true
        · have h1 : (bdryOuterToDirBool T σ f _ hx_pt).1.1 = (T.edgeCycleStep e' i).2 := by
            rw [hdb.1, ite_eq_left_iff.mpr (fun h ↦ absurd hdec h)]
          dsimp only [bdryOuterPt]; rw [h1, hdb.2]; dsimp only [bdryOuterDirKey] at hx'
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdec h)] at hx'
          rw [bdryOuterAnchor_eq_pos T (RetriDirKey.bdryOuter.inj hx').1]
          rcases h23 with ⟨hs2, hd3⟩ | ⟨hs3, hd2⟩
          · obtain rfl : d' = ⟨2, 3, by decide⟩ := DirectedModelEdge.ext hs2 hd3
            obtain rfl : side' = 0 := by
              revert hdec; rcases fin2_cases side' with rfl | rfl <;> decide
            simp [htri]
          · obtain rfl : d' = ⟨3, 2, by decide⟩ := DirectedModelEdge.ext hs3 hd2
            obtain rfl : side' = 1 := by
              revert hdec; rcases fin2_cases side' with rfl | rfl <;> decide
            simp [htri]
        · have h1 : (bdryOuterToDirBool T σ f _ hx_pt).1.1 =
              (T.nextDirectedEdge (T.edgeCycleStep e' i)).2.rev := by
            rw [hdb.1, ite_eq_right_iff.mpr (fun h ↦ absurd h hdec)]
          dsimp only [bdryOuterPt]; rw [h1, hdb.2]; dsimp only [bdryOuterDirKey] at hx'
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdec)] at hx'
          rw [bdryOuterAnchor_eq_neg T (RetriDirKey.bdryOuter.inj hx').1]
          rcases h23 with ⟨hs2, hd3⟩ | ⟨hs3, hd2⟩
          · obtain rfl : d' = ⟨2, 3, by decide⟩ := DirectedModelEdge.ext hs2 hd3
            obtain rfl : side' = 1 := by
              revert hdec; rcases fin2_cases side' with rfl | rfl <;> decide
            simp [htri]
          · obtain rfl : d' = ⟨3, 2, by decide⟩ := DirectedModelEdge.ext hs3 hd2
            obtain rfl : side' = 0 := by
              revert hdec; rcases fin2_cases side' with rfl | rfl <;> decide
            simp [htri]
      right_inv := fun ⟨⟨d₀, hd₀⟩, b⟩ ↦ by
        dsimp only; set slot := T.edgeSlotOf σ d₀.toModelEdge
        obtain ⟨hσ, hm⟩ := T.edgeSlotOf_step_dir σ d₀
        by_cases hs : (T.edgeCycleStep slot.1 slot.2).2 = d₀
        · have hanc : bdryOuterAnchor T σ d₀ = (⟨slot.1, 0, .bdryTri slot.2⟩, ⟨2, 3, by decide⟩) :=
            hs ▸ bdryOuterAnchor_eq_pos T hσ
          have hb : bdryOuterPt T σ d₀ b = (⟨slot.1, if b then 0 else 1, .bdryTri slot.2⟩,
              if b then ⟨2, 3, by decide⟩ else ⟨3, 2, by decide⟩) := by
            dsimp only [bdryOuterPt]; rw [hanc]; cases b <;> rfl
          rw [bdryOuterToDirBool_congr T hb _ (hb ▸ retriDirKey_bdryOuterPt T σ f hd₀ b)]
          have hdb := bdryOuterToDirBool_bdryTri T (hb ▸ retriDirKey_bdryOuterPt T σ f hd₀ b)
          apply Prod.ext (Subtype.ext (hdb.1.trans ?_))
            (hdb.2.trans (by cases b <;> rfl)); cases b <;> simp [hs]
        · have hrev : (T.edgeCycleStep slot.1 slot.2).2 = d₀.rev := hm.resolve_left hs
          have hanc : bdryOuterAnchor T σ d₀ =
            (⟨slot.1, 1, .bdryTri (spinePrevFin slot.2)⟩, ⟨2, 3, by decide⟩) := by
            dsimp only [bdryOuterAnchor]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs)]
          have hnx : (T.nextDirectedEdge (T.edgeCycleStep slot.1 (spinePrevFin slot.2))).2.rev =
            d₀ := by
            rw [← T.edgeCycleStep_spineNextFin, spineNextFin_spinePrevFin, hrev,
              DirectedModelEdge.rev_rev]
          have hb : bdryOuterPt T σ d₀ b =
            (⟨slot.1, if b then 1 else 0, .bdryTri (spinePrevFin slot.2)⟩,
              if b then ⟨2, 3, by decide⟩ else ⟨3, 2, by decide⟩) := by
            dsimp only [bdryOuterPt]; rw [hanc]; cases b <;> rfl
          rw [bdryOuterToDirBool_congr T hb _ (hb ▸ retriDirKey_bdryOuterPt T σ f hd₀ b)]
          have hdb := bdryOuterToDirBool_bdryTri T (hb ▸ retriDirKey_bdryOuterPt T σ f hd₀ b)
          apply Prod.ext (Subtype.ext (hdb.1.trans ?_))
            (hdb.2.trans (by cases b <;> rfl)); cases b <;> simp [hnx] }
  have hcard3 :
      Fintype.card {d₀ : DirectedModelEdge // rightHandOutFace d₀.src d₀.dst d₀.src_ne_dst = f} =
        3 := by
    revert f; decide
  rw [Fintype.card_congr e1, Fintype.card_prod, hcard3, Fintype.card_bool]

/-- **Lemma 9 (`\label{lem:valence}`, `retriangulate.tex:73–90`)**:
$\Delta(\mathcal{T}^\ast) \le \max_{e \in \mathcal{T}(1)} \max\{d_e + 3, m_e, 9\}$. -/
theorem maxValence_retriangulate_le :
    T.retriangulate.maxValence ≤ Finset.univ.sup (fun e : T.Edge ↦
      max (spineDegreeParam (T.valence e) + 3) (max (spineRingCount (T.valence e)) 9)) := by
  let fsup : T.Edge → ℕ := fun e ↦
    max (spineDegreeParam (T.valence e) + 3) (max (spineRingCount (T.valence e)) 9)
  change T.retriangulate.maxValence ≤ Finset.univ.sup fsup
  refine Finset.sup_le fun e_retri _ ↦ ?_
  obtain ⟨⟨τ, m⟩, rfl⟩ := T.retriangulate.edgeQuot_surjective e_retri
  let dc := T.retriangulate.directedEdgeQuot (τ, modelEdgeToDirected m)
  have hproj : T.retriangulate.directedEdgeQuotToEdge dc = T.retriangulate.edgeQuot (τ, m) := by
    change T.retriangulate.directedEdgeQuotToEdge (T.retriangulate.directedEdgeQuot (τ,
      modelEdgeToDirected m)) = _
    rw [T.retriangulate.directedEdgeQuotToEdge_mk, toModelEdge_modelEdgeToDirected]
  let k := T.retriDirectedEdgeEquiv dc
  rw [← hproj, show dc =
    T.retriDirectedEdgeEquiv.symm k from (T.retriDirectedEdgeEquiv.symm_apply_apply dc).symm]
  have hnine : ∀ σ : Tet, 9 ≤ Finset.univ.sup fsup := fun σ ↦
    le_trans (by dsimp only [fsup]; omega)
      (Finset.le_sup (f := fsup) (Finset.mem_univ (T.edgeQuot (σ, ⟨{0, 1}, by decide⟩))))
  cases k with
  | apexToCenter e side =>
    rw [T.valence_apexToCenter e side]
    exact le_trans (by dsimp only [fsup]; split_ifs <;> omega)
      (Finset.le_sup (f := fsup) (Finset.mem_univ e))
  | centerToApex e side =>
    rw [T.valence_centerToApex e side]
    exact le_trans (by dsimp only [fsup]; split_ifs <;> omega)
      (Finset.le_sup (f := fsup) (Finset.mem_univ e))
  | apexToRing e side l =>
    exact (T.valence_apexToRing_le e side l).trans
      ((le_max_left _ _).trans (Finset.le_sup (f := fsup) (Finset.mem_univ e)))
  | ringToApex e side l =>
    rw [T.valence_ringToApex e side l, ← T.valence_apexToRing e side l]
    exact (T.valence_apexToRing_le e side l).trans
      ((le_max_left _ _).trans (Finset.le_sup (f := fsup) (Finset.mem_univ e)))
  | apexToBdry σ v => exact (T.valence_apexToBdry_le σ v).trans (hnine σ)
  | bdryToApex σ v =>
    rw [T.valence_bdryToApex σ v, ← T.valence_apexToBdry σ v]
    exact (T.valence_apexToBdry_le σ v).trans (hnine σ)
  | bdryOuter σ f => rw [T.valence_bdryOuter_eq_six σ f]; exact (by decide : 6 ≤ 9).trans (hnine σ)
  | spineInt e q =>
    rw [T.valence_spineInt e q]
    exact (by dsimp only [fsup]; omega : 4 ≤ fsup e).trans
      (Finset.le_sup (f := fsup) (Finset.mem_univ e))

/-- **Corollary of Lemma 9 for Theorem 6**:
$\Delta(\mathcal{T}^\ast) \le \mathrm{discreteRadicalStep}(\Delta(\mathcal{T})) =
\max\{\lfloor\sqrt{\Delta(\mathcal{T})}\rfloor + 4, 9\}$. -/
theorem maxValence_retriangulate_le_discreteRadicalStep :
    T.retriangulate.maxValence ≤ discreteRadicalStep T.maxValence := by
  refine T.maxValence_retriangulate_le.trans (Finset.sup_le fun e _ ↦ ?_)
  refine (max_spineDegreeParam_spineRingCount_le_discreteRadicalStep (T.valence e)).trans ?_
  rw [discreteRadicalStep_def, discreteRadicalStep_def]
  have hsq : Nat.sqrt (T.valence e) ≤ Nat.sqrt T.maxValence :=
    Nat.sqrt_le_sqrt (T.valence_le_maxValence e)
  omega

end Triangulation3D

/-! ### 5. Concrete Discrepancy Witnesses on `oneTetTriangulation` -/

/-- Discrepancy witness for `retriangulate.tex:86` (which claims $\mathrm{val}(\{u_i, u_{i+1}\})
\le 3$): on `oneTetTriangulation.retriangulate`, every outer boundary edge has valence `6`. -/
theorem oneTetTriangulation_bdryOuter_valence_eq_six :
    ∃ e : oneTetTriangulation.retriangulate.Edge, oneTetTriangulation.retriangulate.valence e = 6 :=
  ⟨_, oneTetTriangulation.valence_bdryOuter_eq_six 0 0⟩

/-- Negation of the `retriangulate.tex:86` bound $\mathrm{val}(\{u_i, u_{i+1}\}) \le 3$ on
`oneTetTriangulation.retriangulate`. -/
theorem not_oneTetTriangulation_bdryOuter_valence_le_three :
    ¬ ∀ e : oneTetTriangulation.retriangulate.Edge, oneTetTriangulation.retriangulate.valence e ≤
      3 := by
  intro h; obtain ⟨e, he⟩ := oneTetTriangulation_bdryOuter_valence_eq_six; have := h e; omega

/-- Concrete $\mathrm{tw} = 0$ witness on `oneTetTriangulation.retriangulate`:
$\neg(\mathrm{tw}(\mathcal{T}^\ast) \le 36\,\mathrm{tw}(\mathcal{T}))$, whereas
$\mathrm{tw}(\mathcal{T}^\ast) < 36\,(\mathrm{tw}(\mathcal{T}) + 1)$ holds. -/
theorem not_oneTetTriangulation_retriangulate_treewidth_le_36_mul :
    ¬ (oneTetTriangulation.retriangulate.treewidth ≤ 36 * oneTetTriangulation.treewidth) := by
  rw [Triangulation3D.treewidth_def, oneTetTriangulation.retriangulate_dualGraph]
  exact not_oneTetTriangulation_retriDualGraph_treewidth_le_36_mul

end Papers.arxiv_2512_05779
