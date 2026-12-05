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

public import Papers.arxiv_2512_05779.IteratedRadicals
public import Papers.arxiv_2512_05779.RetriangulationOrbits
public import Papers.arxiv_2512_05779.SpineFaceGraph

import all Papers.arxiv_2512_05779.Triangulation

/-!
# Retriangulation Directed-Edge Orbit Classification `T.retriDGEquiv`

This module defines the canonical orbit key `T.RetriDirKey`, the orbit invariant `T.retriDirKey`,
and the explicit equivalence `T.retriDGEquiv : T.retriDG.ConnectedComponent ≃ T.RetriDirKey`
classifying the directed-edge orbits of $\mathcal{T}^\ast$, together with the source-vertex map
`T.retriDirKeySrc` and `Fintype` / `DecidableEq` instances under standard Lean axioms.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_05779

namespace Triangulation3D

variable {Tet : Type*} [Fintype Tet] [DecidableEq Tet] (T : Triangulation3D Tet)

/-! ### 1. Directed-Edge Orbit Classification `T.retriDGEquiv` -/

private noncomputable def apexVertex (e : T.Edge) (side : Fin 2) : T.Vertex :=
  if side = 0 then T.directedEdgeSrc (T.directedEdgeQuot (T.edgeCycleRep e))
  else T.directedEdgeDst (T.directedEdgeQuot (T.edgeCycleRep e))

private lemma retriSlotVertex_zero_eq (τ : T.RetriTet) :
    T.retriSlotVertex (τ, 0) = .orig (apexVertex T τ.edge τ.side) := by
  rw [retriSlotVertex_zero]; rfl

private lemma apexVertex_edgeCycleStep {e : T.Edge} {i : Fin (T.valence e)} (side : Fin 2) :
    T.vertexQuot ((T.edgeCycleStep e i).1,
      if side = 0 then (T.edgeCycleStep e i).2.src else (T.edgeCycleStep e i).2.dst) =
      apexVertex T e side := by
  rcases fin2_cases side with rfl | rfl
  · simp [apexVertex, T.directedEdgeSrc_edgeCycleStep]
  · simp [apexVertex, T.directedEdgeDst_edgeCycleStep]

private lemma rightHandOutFace_congr {u₁ u₂ v₁ v₂ : Fin 4} (hu : u₁ = u₂) (hv : v₁ = v₂)
    {h₁ : u₁ ≠ v₁} {h₂ : u₂ ≠ v₂} :
    rightHandOutFace u₁ v₁ h₁ = rightHandOutFace u₂ v₂ h₂ := by
  subst hu hv; rfl

private lemma thirdFin3_01 : thirdFin3 (0 : Fin 3) 1 = 2 := by simpa using thirdFin3_next_prev 2
private lemma thirdFin3_10 : thirdFin3 (1 : Fin 3) 0 = 2 := (thirdFin3_swap 1 0).trans thirdFin3_01
private lemma thirdFin3_12 : thirdFin3 (1 : Fin 3) 2 = 0 := by simpa using thirdFin3_next_prev 0
private lemma thirdFin3_21 : thirdFin3 (2 : Fin 3) 1 = 0 := (thirdFin3_swap 2 1).trans thirdFin3_12
private lemma thirdFin3_20 : thirdFin3 (2 : Fin 3) 0 = 1 := by simpa using thirdFin3_next_prev 1
private lemma thirdFin3_02 : thirdFin3 (0 : Fin 3) 2 = 1 := (thirdFin3_swap 0 2).trans thirdFin3_20

private lemma swap12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
private lemma swap12_1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
private lemma swap12_2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide

private lemma thirdFin3_unique {a b c : Fin 3} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    thirdFin3 a b = c := by
  have h1 := thirdFin3_ne_left hab; have h2 := thirdFin3_ne_right hab
  generalize thirdFin3 a b = t at h1 h2; revert a b c t hab hca hcb h1 h2; decide

private lemma thirdFin3_sideTriVert_eq_zero (side : Fin 2) {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂)
    (h0 : thirdFin3 (sideTriVert side c₁) (sideTriVert side c₂) = 0) :
    (c₁ = 1 ∧ c₂ = 2) ∨ (c₁ = 2 ∧ c₂ = 1) := by
  rcases fin2_cases side with rfl | rfl <;>
    rcases fin3_cases_eq c₁ with rfl | rfl | rfl <;>
    rcases fin3_cases_eq c₂ with rfl | rfl | rfl <;>
    simp_all [thirdFin3_01, thirdFin3_10, thirdFin3_12, thirdFin3_21, thirdFin3_20, thirdFin3_02,
      swap12_0]

private lemma thirdFin3_sideTriVert (side : Fin 2) {a b : Fin 3} (hab : a ≠ b) :
    thirdFin3 (sideTriVert side a) (sideTriVert side b) = sideTriVert side (thirdFin3 a b) :=
  thirdFin3_unique ((sideTriVert side).injective.ne hab)
    ((sideTriVert side).injective.ne (thirdFin3_ne_left hab))
    ((sideTriVert side).injective.ne (thirdFin3_ne_right hab))

private lemma sideTriVert_spineNext_spinePrev {s₁ s₂ : Fin 3} (hne : s₁ ≠ s₂) :
    let s₃ := thirdFin3 s₁ s₂
    (s₁ = spineNextFin s₃ ∧ s₂ = spinePrevFin s₃) ∨
      (s₁ = spinePrevFin s₃ ∧ s₂ = spineNextFin s₃) := by
  dsimp only
  rcases fin3_cases_eq s₁ with rfl | rfl | rfl <;>
    rcases fin3_cases_eq s₂ with rfl | rfl | rfl <;>
    simp_all [thirdFin3_01, thirdFin3_10, thirdFin3_12, thirdFin3_21, thirdFin3_20, thirdFin3_02]

private lemma thirdFin3_spineNext_spinePrev_swap (s : Fin 3) :
    thirdFin3 (spinePrevFin s) (spineNextFin s) = s := by rw [thirdFin3_swap, thirdFin3_next_prev]

private lemma eq_spineNextFin_thirdFin3 {c₁ c₂ : Fin 3} (_hne : c₁ ≠ c₂)
    (hnext : c₂ = spineNextFin c₁) : c₁ = spineNextFin (thirdFin3 c₁ c₂) := by
  subst hnext
  rcases fin3_cases_eq c₁ with rfl | rfl | rfl <;>
    simp only [spineNextFin_fin3_zero, spineNextFin_fin3_one, spineNextFin_fin3_two,
      thirdFin3_01, thirdFin3_12, thirdFin3_20]

private lemma eq_spinePrevFin_thirdFin3 {c₁ c₂ : Fin 3} (_hne : c₁ ≠ c₂)
    (hnext : c₂ = spineNextFin c₁) : c₂ = spinePrevFin (thirdFin3 c₁ c₂) := by
  subst hnext
  rcases fin3_cases_eq c₁ with rfl | rfl | rfl <;>
    simp only [spineNextFin_fin3_zero, spineNextFin_fin3_one, spineNextFin_fin3_two,
      thirdFin3_01, thirdFin3_12, thirdFin3_20, spinePrevFin_fin3_zero, spinePrevFin_fin3_one,
      spinePrevFin_fin3_two]

private lemma sideTriVert_one_spineNextFin (s : Fin 3) :
    sideTriVert 1 (spineNextFin s) = spinePrevFin (sideTriVert 1 s) := by
  rw [sideTriVert_one, sideTriVert_one]; rcases fin3_cases_eq s with rfl | rfl | rfl <;>
    simp only [spineNextFin_fin3_zero, spineNextFin_fin3_one, spineNextFin_fin3_two,
      swap12_0, swap12_1, swap12_2, spinePrevFin_fin3_zero, spinePrevFin_fin3_one,
      spinePrevFin_fin3_two]

private lemma sideTriVert_one_spinePrevFin (s : Fin 3) :
    sideTriVert 1 (spinePrevFin s) = spineNextFin (sideTriVert 1 s) := by
  rw [sideTriVert_one, sideTriVert_one]; rcases fin3_cases_eq s with rfl | rfl | rfl <;>
    simp only [spinePrevFin_fin3_zero, spinePrevFin_fin3_one, spinePrevFin_fin3_two,
      swap12_0, swap12_1, swap12_2, spineNextFin_fin3_zero, spineNextFin_fin3_one,
      spineNextFin_fin3_two]

private lemma not_isBdrySide_of_not_bdry23 {e : T.Edge} {t : SpineFaceTri (T.valence e)}
    {side : Fin 2} {d : DirectedModelEdge} (hs : d.src ≠ 0) (hd : d.dst ≠ 0)
    (hno : ¬ (∃ i, t = .bdryTri i ∧ ((d.src = 2 ∧ d.dst = 3) ∨ (d.src = 3 ∧ d.dst = 2)))) :
    ¬ IsBdrySide t
      (thirdFin3 (sideTriVert side (fin4Pred hs)) (sideTriVert side (fin4Pred hd))) := by
  intro hb; rw [isBdrySide_def] at hb; rcases hb with ⟨i, rfl, h0⟩
  rcases thirdFin3_sideTriVert_eq_zero side (fin4Pred_inj hs hd d.src_ne_dst) h0 with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hno ⟨i, rfl, Or.inl ⟨(fin_succ_fin4Pred hs).symm.trans (congrArg Fin.succ h1),
      (fin_succ_fin4Pred hd).symm.trans (congrArg Fin.succ h2)⟩⟩
  · exact hno ⟨i, rfl, Or.inr ⟨(fin_succ_fin4Pred hs).symm.trans (congrArg Fin.succ h1),
      (fin_succ_fin4Pred hd).symm.trans (congrArg Fin.succ h2)⟩⟩

private lemma faceFrame_interior_pair (side : Fin 2) {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂)
    (hnext : c₂ = spineNextFin c₁) (q : Fin 3) :
    let s₃ := sideTriVert side (thirdFin3 c₁ c₂)
    let perm := faceFrame side q * Equiv.swap (2 : Fin 4) 3 * (faceFrame side s₃).symm
    perm (Fin.succ c₁) =
        Fin.succ (sideTriVert side (if side = 0 then spinePrevFin q else spineNextFin q)) ∧
      perm (Fin.succ c₂) =
        Fin.succ (sideTriVert side (if side = 0 then spineNextFin q else spinePrevFin q)) := by
  dsimp only
  have hc1 := eq_spineNextFin_thirdFin3 hne hnext; have hc2 := eq_spinePrevFin_thirdFin3 hne hnext
  rcases fin2_cases side with rfl | rfl
  · have h1 := faceFrame_interior_next 0 (thirdFin3 c₁ c₂) q
    have h2 := faceFrame_interior_prev 0 (thirdFin3 c₁ c₂) q
    simp only [sideTriVert_zero, ↓reduceIte] at h1 h2 ⊢
    rw [← hc1] at h1; rw [← hc2] at h2; exact ⟨h1, h2⟩
  · set s₃ := sideTriVert 1 (thirdFin3 c₁ c₂)
    have h1 : c₁ = sideTriVert 1 (spinePrevFin s₃) := by
      rw [← sideTriVert_one_spineNextFin, sideTriVert_apply_apply]; exact hc1
    have h2 : c₂ = sideTriVert 1 (spineNextFin s₃) := by
      rw [← sideTriVert_one_spinePrevFin, sideTriVert_apply_apply]; exact hc2
    have hp1 := faceFrame_interior_prev 1 s₃ q; have hp2 := faceFrame_interior_next 1 s₃ q
    rw [← h1] at hp1; rw [← h2] at hp2; exact ⟨hp1, hp2⟩

/-- Canonical classification of directed-edge orbits of the retriangulation $\mathcal{T}^\ast$. -/
inductive RetriDirKey (T : Triangulation3D Tet) : Type _
  | apexToCenter (e : T.Edge) (side : Fin 2)
  | centerToApex (e : T.Edge) (side : Fin 2)
  | apexToRing (e : T.Edge) (side : Fin 2) (l : Fin (spineRingCount (T.valence e)))
  | ringToApex (e : T.Edge) (side : Fin 2) (l : Fin (spineRingCount (T.valence e)))
  | apexToBdry (σ : Tet) (v : Fin 4)
  | bdryToApex (σ : Tet) (v : Fin 4)
  | bdryOuter (σ : Tet) (f : Fin 4)
  | spineInt (e : T.Edge) (x : SpineFaceInteriorSide (T.valence e))

/-- Orientation-reversal involution on `T.RetriDirKey`. -/
noncomputable def revDirKey : RetriDirKey T → RetriDirKey T
  | .apexToCenter e s => .centerToApex e s
  | .centerToApex e s => .apexToCenter e s
  | .apexToRing e s l => .ringToApex e s l
  | .ringToApex e s l => .apexToRing e s l
  | .apexToBdry σ v => .bdryToApex σ v
  | .bdryToApex σ v => .apexToBdry σ v
  | .bdryOuter σ f => .bdryOuter (T.faceGluing (σ, f)).1 (T.faceGluing (σ, f)).2
  | .spineInt e x => .spineInt e (interiorSidePartner x)

@[simp]
lemma revDirKey_revDirKey (k : RetriDirKey T) : T.revDirKey (T.revDirKey k) = k := by
  cases k with
  | bdryOuter σ f =>
    simp only [revDirKey]
    have h := T.faceGluing_involutive (σ, f); rw [congrArg Prod.fst h, congrArg Prod.snd h]
  | spineInt e x => simp [revDirKey]
  | _ => rfl

lemma revDirKey_injective : Function.Injective (T.revDirKey) :=
  Function.LeftInverse.injective T.revDirKey_revDirKey

private noncomputable def apexDirKey (e : T.Edge) (side : Fin 2)
    (t : SpineFaceTri (T.valence e)) (c : Fin 3) : RetriDirKey T :=
  match t.verts (sideTriVert side c) with
  | .center => .apexToCenter e side
  | .ring l => .apexToRing e side l
  | .bdry i =>
    let p := T.edgeCycleStep e i
    .apexToBdry p.1 (if side = 0 then p.2.src else p.2.dst)

private noncomputable def bdryOuterDirKey (e : T.Edge) (side : Fin 2)
    (i : Fin (T.valence e)) (isSrc2 : Bool) : RetriDirKey T :=
  let p := T.edgeCycleStep e i
  let f := rightHandOutFace p.2.src p.2.dst p.2.src_ne_dst
  if decide ((side = 0) ↔ isSrc2 = true) then .bdryOuter p.1 f
  else .bdryOuter (T.faceGluing (p.1, f)).1 (T.faceGluing (p.1, f)).2

private noncomputable def spineIntDirKey (e : T.Edge) (t : SpineFaceTri (T.valence e))
    (s₁ s₂ : Fin 3) (hnb : ¬ IsBdrySide t (thirdFin3 s₁ s₂)) : RetriDirKey T :=
  let q : SpineFaceInteriorSide (T.valence e) := ⟨(t, thirdFin3 s₁ s₂), hnb⟩
  if s₁ = spineNextFin (thirdFin3 s₁ s₂) then .spineInt e q
  else .spineInt e (interiorSidePartner q)

private lemma spineIntDirKey_congr {e : T.Edge} {t : SpineFaceTri (T.valence e)}
    {s₁ s₂ s₁' s₂' : Fin 3} (h1 : s₁ = s₁') (h2 : s₂ = s₂')
    (hp1 : ¬ IsBdrySide t (thirdFin3 s₁ s₂)) (hp2 : ¬ IsBdrySide t (thirdFin3 s₁' s₂')) :
    spineIntDirKey T e t s₁ s₂ hp1 = spineIntDirKey T e t s₁' s₂' hp2 := by subst h1 h2; rfl

/-- Orbit invariant mapping every directed model edge of $\mathcal{T}^\ast$ to its canonical
key in `T.RetriDirKey`. -/
noncomputable def retriDirKey (x : T.RetriTet × DirectedModelEdge) : RetriDirKey T :=
  if hs : x.2.src = 0 then
    apexDirKey T x.1.edge x.1.side x.1.tri (fin4Pred (fun h ↦ x.2.src_ne_dst (hs.trans h.symm)))
  else if hd : x.2.dst = 0 then
    T.revDirKey (apexDirKey T x.1.edge x.1.side x.1.tri (fin4Pred hs))
  else
    if hbo : ∃ i, x.1.tri = .bdryTri i ∧
        ((x.2.src = 2 ∧ x.2.dst = 3) ∨ (x.2.src = 3 ∧ x.2.dst = 2)) then
      bdryOuterDirKey T x.1.edge x.1.side (Classical.choose hbo) (decide (x.2.src = 2))
    else
      let s₁ := sideTriVert x.1.side (fin4Pred hs)
      let s₂ := sideTriVert x.1.side (fin4Pred hd)
      spineIntDirKey T x.1.edge x.1.tri s₁ s₂ (not_isBdrySide_of_not_bdry23 T hs hd hbo)

private lemma retriDirKey_src_zero {τ : T.RetriTet} {d : DirectedModelEdge} (hs : d.src = 0)
    (hd : d.dst ≠ 0 := fun h ↦ d.src_ne_dst (hs.trans h.symm)) :
    T.retriDirKey (τ, d) = apexDirKey T τ.edge τ.side τ.tri (fin4Pred hd) := by
  simp only [retriDirKey, hs, ↓reduceDIte]

private lemma retriDirKey_dst_zero {τ : T.RetriTet} {d : DirectedModelEdge} (hd : d.dst = 0)
    (hs : d.src ≠ 0 := fun h ↦ d.src_ne_dst (h.trans hd.symm)) :
    T.retriDirKey (τ, d) = T.revDirKey (apexDirKey T τ.edge τ.side τ.tri (fin4Pred hs)) := by
  simp only [retriDirKey, hs, hd, ↓reduceDIte]

private lemma retriDirKey_bdryOuter {e : T.Edge} {side : Fin 2} {i : Fin (T.valence e)}
    {d : DirectedModelEdge} (hs : d.src ≠ 0) (hd : d.dst ≠ 0)
    (hb : (d.src = 2 ∧ d.dst = 3) ∨ (d.src = 3 ∧ d.dst = 2)) :
    T.retriDirKey (⟨e, side, .bdryTri i⟩, d) =
      bdryOuterDirKey T e side i (decide (d.src = 2)) := by
  have hbo : ∃ j, SpineFaceTri.bdryTri i = .bdryTri j ∧
      ((d.src = 2 ∧ d.dst = 3) ∨ (d.src = 3 ∧ d.dst = 2)) := ⟨i, rfl, hb⟩
  simp only [retriDirKey, hs, hd, hbo, ↓reduceDIte]
  rw [SpineFaceTri.bdryTri.inj (Classical.choose_spec hbo).1.symm]

private lemma retriDirKey_spineInt {τ : T.RetriTet} {d : DirectedModelEdge}
    (hs : d.src ≠ 0) (hd : d.dst ≠ 0)
    (hno : ¬ (∃ i, τ.tri = .bdryTri i ∧
      ((d.src = 2 ∧ d.dst = 3) ∨ (d.src = 3 ∧ d.dst = 2)))) :
    let s₁ := sideTriVert τ.side (fin4Pred hs)
    let s₂ := sideTriVert τ.side (fin4Pred hd)
    T.retriDirKey (τ, d) =
      spineIntDirKey T τ.edge τ.tri s₁ s₂ (not_isBdrySide_of_not_bdry23 T hs hd hno) := by
  simp only [retriDirKey, hs, hd, hno, ↓reduceDIte]

private lemma rightHandInFace_eq_out_rev (u v : Fin 4) (h : u ≠ v) :
    rightHandInFace u v h = rightHandOutFace v u h.symm := by revert u v h; decide

private lemma retriNext_bdryOuter_23 (e : T.Edge) (side : Fin 2) (i : Fin (T.valence e)) :
    T.retriNext (⟨e, side, .bdryTri i⟩, ⟨2, 3, by decide⟩) =
      (T.retriBdryPartner e side i, ⟨3, 2, by decide⟩) := by
  have hf : rightHandOutFace (2 : Fin 4) 3 (by decide) = 1 := by decide
  refine Prod.ext (by rw [retriNext_fst, hf, T.retriFaceGluing_one_bdry])
    (DirectedModelEdge.ext
      (by rw [retriNext_snd, DirectedModelEdge.src_mapPerm, hf, T.retriGluingPerm_one_bdry]; rfl)
      (by rw [retriNext_snd, DirectedModelEdge.dst_mapPerm, hf, T.retriGluingPerm_one_bdry]; rfl))

private lemma retriNext_bdryOuter_32 (e : T.Edge) (side : Fin 2) (i : Fin (T.valence e)) :
    T.retriNext (⟨e, side, .bdryTri i⟩, ⟨3, 2, by decide⟩) =
      (⟨e, 1 - side, .bdryTri i⟩, ⟨2, 3, by decide⟩) := by
  have hf : rightHandOutFace (3 : Fin 4) 2 (by decide) = 0 := by decide
  refine Prod.ext (by rw [retriNext_fst, hf, T.retriFaceGluing_zero])
    (DirectedModelEdge.ext
      (by rw [retriNext_snd, DirectedModelEdge.src_mapPerm, hf, T.retriGluingPerm_zero]; rfl)
      (by rw [retriNext_snd, DirectedModelEdge.dst_mapPerm, hf, T.retriGluingPerm_zero]; rfl))

private def spineIntPt (e : T.Edge) (side : Fin 2) (t : SpineFaceTri (T.valence e))
    (s₁ s₂ : Fin 3) (hne : s₁ ≠ s₂) : T.RetriTet × DirectedModelEdge :=
  (⟨e, side, t⟩, ⟨Fin.succ (sideTriVert side s₁), Fin.succ (sideTriVert side s₂),
    fun h ↦ (sideTriVert side).injective.ne hne (Fin.succ_inj.mp h)⟩)

private lemma spineIntPt_congr (e : T.Edge) (side : Fin 2) (t : SpineFaceTri (T.valence e))
    {s₁ s₂ s₁' s₂' : Fin 3} (h1 : s₁ = s₁') (h2 : s₂ = s₂') (hne : s₁ ≠ s₂) (hne' : s₁' ≠ s₂') :
    spineIntPt T e side t s₁ s₂ hne = spineIntPt T e side t s₁' s₂' hne' := by subst h1 h2; rfl

private lemma succ_sideTriVert_of_fin4Pred {side : Fin 2} {x : Fin 4} (hx : x ≠ 0) :
    Fin.succ (sideTriVert side (sideTriVert side (fin4Pred hx))) = x := by
  rw [sideTriVert_apply_apply, fin_succ_fin4Pred]

private lemma spineIntPt_eq_of_dir {e : T.Edge} {side : Fin 2} {t : SpineFaceTri (T.valence e)}
    {d : DirectedModelEdge} (hs : d.src ≠ 0) (hd : d.dst ≠ 0) :
    let s₁ := sideTriVert side (fin4Pred hs)
    let s₂ := sideTriVert side (fin4Pred hd)
    (⟨e, side, t⟩, d) = spineIntPt T e side t s₁ s₂
      ((sideTriVert side).injective.ne (fin4Pred_inj hs hd d.src_ne_dst)) :=
  Prod.ext rfl (DirectedModelEdge.ext
    (succ_sideTriVert_of_fin4Pred hs).symm (succ_sideTriVert_of_fin4Pred hd).symm)

private lemma not_bdry23_spineIntPt (e : T.Edge) (side : Fin 2)
    (q : SpineFaceInteriorSide (T.valence e)) {a b : Fin 3} (hab : a ≠ b)
    (h3 : thirdFin3 a b = q.1.2) :
    ¬ (∃ i, q.1.1 = .bdryTri i ∧
      ((Fin.succ (sideTriVert side a) = 2 ∧ Fin.succ (sideTriVert side b) = 3) ∨
       (Fin.succ (sideTriVert side a) = 3 ∧ Fin.succ (sideTriVert side b) = 2))) := by
  rintro ⟨i, hqt, h23⟩
  have h0 : thirdFin3 (sideTriVert side a) (sideTriVert side b) = 0 := by
    rcases h23 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : sideTriVert side a = 1 := Fin.succ_inj.mp h1
      have hb : sideTriVert side b = 2 := Fin.succ_inj.mp h2
      rw [ha, hb]; exact thirdFin3_12
    · have ha : sideTriVert side a = 2 := Fin.succ_inj.mp h1
      have hb : sideTriVert side b = 1 := Fin.succ_inj.mp h2
      rw [ha, hb]; exact thirdFin3_21
  rw [thirdFin3_sideTriVert side hab, h3] at h0
  exact q.2 (by rw [hqt, isBdrySide_def]; exact ⟨i, rfl, (sideTriVert_eq_zero_iff side _).mp h0⟩)

private lemma retriDirKey_spineIntPt (e : T.Edge) (side : Fin 2)
    (q : SpineFaceInteriorSide (T.valence e)) {a b : Fin 3} (hab : a ≠ b)
    (h3 : thirdFin3 a b = q.1.2) :
    T.retriDirKey (spineIntPt T e side q.1.1 a b hab) =
      if a = spineNextFin q.1.2 then .spineInt e q
      else .spineInt e (interiorSidePartner q) := by
  dsimp only [spineIntPt]
  have hs : Fin.succ (sideTriVert side a) ≠ 0 := Fin.succ_ne_zero _
  have hd : Fin.succ (sideTriVert side b) ≠ 0 := Fin.succ_ne_zero _
  rw [retriDirKey_spineInt T hs hd (not_bdry23_spineIntPt T e side q hab h3)]
  have h1 : sideTriVert side (fin4Pred hs) = a := by
    rw [Fin.succ_inj.mp (fin_succ_fin4Pred hs), sideTriVert_apply_apply]
  have h2 : sideTriVert side (fin4Pred hd) = b := by
    rw [Fin.succ_inj.mp (fin_succ_fin4Pred hd), sideTriVert_apply_apply]
  have hnb : ¬ IsBdrySide q.1.1 (thirdFin3 a b) := by rw [h3]; exact q.2
  rw [spineIntDirKey_congr T h1 h2 _ hnb]; dsimp only [spineIntDirKey]
  rw [show (⟨(q.1.1, thirdFin3 a b), hnb⟩ : SpineFaceInteriorSide (T.valence e)) = q from
    Subtype.ext (Prod.ext rfl h3), h3]

private lemma retriDirKey_spineIntPt_pos (e : T.Edge) (side : Fin 2)
    (q : SpineFaceInteriorSide (T.valence e)) :
    T.retriDirKey (spineIntPt T e side q.1.1 (spineNextFin q.1.2) (spinePrevFin q.1.2)
      (spineNextFin_ne_spinePrevFin (by decide) q.1.2)) = .spineInt e q := by
  rw [retriDirKey_spineIntPt T e side q _ (thirdFin3_next_prev q.1.2)]; simp only [↓reduceIte]

private lemma retriDirKey_spineIntPt_neg (e : T.Edge) (side : Fin 2)
    (q : SpineFaceInteriorSide (T.valence e)) :
    T.retriDirKey (spineIntPt T e side q.1.1 (spinePrevFin q.1.2) (spineNextFin q.1.2)
      (spineNextFin_ne_spinePrevFin (by decide) q.1.2).symm) =
      .spineInt e (interiorSidePartner q) := by
  rw [retriDirKey_spineIntPt T e side q _ (thirdFin3_spineNext_spinePrev_swap q.1.2),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (spineNextFin_ne_spinePrevFin (by decide) q.1.2).symm)]

private lemma spineIntPt_of_dir (e : T.Edge) (side : Fin 2) (t : SpineFaceTri (T.valence e))
    {d : DirectedModelEdge} (hs : d.src ≠ 0) (hd : d.dst ≠ 0)
    (hno : ¬ (∃ i, t = .bdryTri i ∧ ((d.src = 2 ∧ d.dst = 3) ∨ (d.src = 3 ∧ d.dst = 2)))) :
    ∃ q : SpineFaceInteriorSide (T.valence e),
      ((⟨e, side, t⟩, d) = spineIntPt T e side q.1.1 (spineNextFin q.1.2) (spinePrevFin q.1.2)
        (spineNextFin_ne_spinePrevFin (by decide) q.1.2)) ∨
      ((⟨e, side, t⟩, d) = spineIntPt T e side q.1.1 (spinePrevFin q.1.2) (spineNextFin q.1.2)
        (spineNextFin_ne_spinePrevFin (by decide) q.1.2).symm) := by
  set s₁ := sideTriVert side (fin4Pred hs); set s₂ := sideTriVert side (fin4Pred hd)
  have hne : s₁ ≠ s₂ := (sideTriVert side).injective.ne (fin4Pred_inj hs hd d.src_ne_dst)
  let q : SpineFaceInteriorSide (T.valence e) :=
    ⟨(t, thirdFin3 s₁ s₂), not_isBdrySide_of_not_bdry23 T hs hd hno⟩
  have hpt : (⟨e, side, t⟩, d) = spineIntPt T e side t s₁ s₂ hne := spineIntPt_eq_of_dir T hs hd
  rcases sideTriVert_spineNext_spinePrev hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨q, Or.inl (hpt.trans (spineIntPt_congr T e side t h1 h2 hne _))⟩
  · exact ⟨q, Or.inr (hpt.trans (spineIntPt_congr T e side t h1 h2 hne _))⟩

lemma retriDirKey_rev (x : T.RetriTet × DirectedModelEdge) :
    T.retriDirKey (x.1, x.2.rev) = T.revDirKey (T.retriDirKey x) := by
  rcases x with ⟨τ, d⟩
  by_cases hs : d.src = 0
  · have hd : d.dst ≠ 0 := fun h ↦ d.src_ne_dst (hs.trans h.symm)
    rw [retriDirKey_src_zero T hs hd, retriDirKey_dst_zero T (d := d.rev) hs hd]; rfl
  · by_cases hd : d.dst = 0
    · rw [retriDirKey_dst_zero T hd hs, retriDirKey_src_zero T (d := d.rev) hd hs,
        T.revDirKey_revDirKey]; rfl
    · by_cases hbo : ∃ i, τ.tri = .bdryTri i ∧
          ((d.src = 2 ∧ d.dst = 3) ∨ (d.src = 3 ∧ d.dst = 2))
      · rcases hbo with ⟨i, htri, h23⟩
        have hτ : τ = ⟨τ.edge, τ.side, .bdryTri i⟩ :=
          T.retriTet_eq_iff.mpr ⟨rfl, rfl, heq_of_eq htri⟩
        have h23' : (d.rev.src = 2 ∧ d.rev.dst = 3) ∨ (d.rev.src = 3 ∧ d.rev.dst = 2) :=
          h23.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)
        dsimp only; rw [hτ, retriDirKey_bdryOuter T hs hd h23, retriDirKey_bdryOuter T hd hs h23']
        dsimp only [bdryOuterDirKey]
        have hflip : decide ((τ.side = 0) ↔ decide (d.rev.src = 2) = true) =
            !decide ((τ.side = 0) ↔ decide (d.src = 2) = true) := by
          change decide ((τ.side = 0) ↔ decide (d.dst = 2) = true) = _
          rcases h23 with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            rcases fin2_cases τ.side with hside | hside <;> simp only [hside, hA, hB] <;> decide
        rw [hflip]; cases decide ((τ.side = 0) ↔ decide (d.src = 2) = true) with
        | true => simp [revDirKey]
        | false =>
          set q := ((T.edgeCycleStep τ.edge i).1,
            rightHandOutFace (T.edgeCycleStep τ.edge i).2.src (T.edgeCycleStep τ.edge i).2.dst
              (T.edgeCycleStep τ.edge i).2.src_ne_dst)
          have hinv := T.faceGluing_involutive q
          exact congrArg₂ RetriDirKey.bdryOuter
            (congrArg Prod.fst hinv).symm (congrArg Prod.snd hinv).symm
      · rcases τ with ⟨e, side, t⟩
        rcases spineIntPt_of_dir T e side t hs hd hbo with ⟨q, hpt | hpt⟩
        · rcases Prod.mk.inj hpt with ⟨h1, h2⟩
          have hpt_rev : (⟨e, side, t⟩, d.rev) = spineIntPt T e side q.1.1 (spinePrevFin q.1.2)
              (spineNextFin q.1.2) (spineNextFin_ne_spinePrevFin (by decide) q.1.2).symm :=
            Prod.ext h1 (congrArg DirectedModelEdge.rev h2)
          dsimp only; rw [hpt, hpt_rev, retriDirKey_spineIntPt_pos, retriDirKey_spineIntPt_neg]; rfl
        · rcases Prod.mk.inj hpt with ⟨h1, h2⟩
          have hpt_rev : (⟨e, side, t⟩, d.rev) = spineIntPt T e side q.1.1 (spineNextFin q.1.2)
              (spinePrevFin q.1.2) (spineNextFin_ne_spinePrevFin (by decide) q.1.2) :=
            Prod.ext h1 (congrArg DirectedModelEdge.rev h2)
          dsimp only; rw [hpt, hpt_rev, retriDirKey_spineIntPt_neg, retriDirKey_spineIntPt_pos]
          dsimp only [revDirKey]; rw [interiorSidePartner_apply_apply]

private lemma retriNext_rev (x : T.RetriTet × DirectedModelEdge) :
    T.retriNext (x.1, x.2.rev) = ((T.retriNext.symm x).1, (T.retriNext.symm x).2.rev) := by
  rcases x with ⟨τ, d⟩
  refine Prod.ext (by rw [retriNext_fst, retriNext_symm_eq]; rfl)
    (by rw [retriNext_snd, retriNext_symm_eq]; rfl)

private lemma retriDG_reachable_rev {x y : T.RetriTet × DirectedModelEdge}
    (h : T.retriDG.Reachable x y) : T.retriDG.Reachable (x.1, x.2.rev) (y.1, y.2.rev) := by
  rw [retriDG_def] at h ⊢; rcases h with ⟨p⟩; induction p with
  | nil => exact Reachable.rfl
  | @cons a b _ hadj _ ih =>
    rcases permOrbitGraph_adj_iff.mp hadj with ⟨hne, hstep⟩
    have hne' : (a.1, a.2.rev) ≠ (b.1, b.2.rev) := fun hEq ↦ hne (Prod.ext (Prod.mk.inj hEq).1
      (by rw [← a.2.rev_rev, (Prod.mk.inj hEq).2, b.2.rev_rev]))
    have hstep' : (b.1, b.2.rev) = T.retriNext (a.1, a.2.rev) ∨
        (a.1, a.2.rev) = T.retriNext (b.1, b.2.rev) := by
      rcases hstep with h1 | h2
      · right; rw [retriNext_rev T, (T.retriNext.symm_apply_eq.mpr h1).symm]
      · left; rw [retriNext_rev T, (T.retriNext.symm_apply_eq.mpr h2).symm]
    exact (Adj.reachable (permOrbitGraph_adj_iff.mpr ⟨hne', hstep'⟩)).trans ih

private lemma spineNextFin_fin3_next (s : Fin 3) :
    spineNextFin (spineNextFin s) = spinePrevFin s := by
  rcases fin3_cases_eq s with rfl | rfl | rfl <;>
    simp only [spineNextFin_fin3_zero, spineNextFin_fin3_one, spineNextFin_fin3_two,
      spinePrevFin_fin3_zero, spinePrevFin_fin3_one, spinePrevFin_fin3_two]

private lemma retriNext_spineInt_0_false (e : T.Edge) (t : SpineFaceTri (T.valence e))
    (s : Fin 3) :
    T.retriNext (spineIntPt T e 0 t (spinePrevFin s) (spineNextFin s)
      (spineNextFin_ne_spinePrevFin (by decide) s).symm) =
      spineIntPt T e 1 t (spinePrevFin s) (spineNextFin s)
        (spineNextFin_ne_spinePrevFin (by decide) s).symm := by
  dsimp only [spineIntPt]
  have hne : sideTriVert 0 (spinePrevFin s) ≠ sideTriVert 0 (spineNextFin s) :=
    (sideTriVert 0).injective.ne (spineNextFin_ne_spinePrevFin (by decide) s).symm
  have hnot : sideTriVert 0 (spineNextFin s) ≠ spineNextFin (sideTriVert 0 (spinePrevFin s)) := by
    simp only [sideTriVert_zero, spineNextFin_spinePrevFin]
    exact spineNextFin_ne_self (n := 3) (by decide) s
  have hf : rightHandOutFace (Fin.succ (sideTriVert 0 (spinePrevFin s)))
      (Fin.succ (sideTriVert 0 (spineNextFin s))) (fun h ↦ hne (Fin.succ_inj.mp h)) = 0 := by
    rw [rightHandOutFace_succ_succ hne, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  refine Prod.ext (by rw [retriNext_fst, hf, T.retriFaceGluing_zero]; rfl)
    (DirectedModelEdge.ext ?_ ?_)
  · dsimp only; rw [retriNext_snd, DirectedModelEdge.src_mapPerm, hf, T.retriGluingPerm_zero,
      swap_two_three_succ, sideTriVert_zero, ← sideTriVert_one]
  · dsimp only; rw [retriNext_snd, DirectedModelEdge.dst_mapPerm, hf, T.retriGluingPerm_zero,
      swap_two_three_succ, sideTriVert_zero, ← sideTriVert_one]

private lemma retriNext_spineInt_0_true (e : T.Edge) (q : SpineFaceInteriorSide (T.valence e)) :
    let p := interiorSidePartner q
    T.retriNext (spineIntPt T e 0 q.1.1 (spineNextFin q.1.2) (spinePrevFin q.1.2)
      (spineNextFin_ne_spinePrevFin (by decide) q.1.2)) =
      spineIntPt T e 0 p.1.1 (spinePrevFin p.1.2) (spineNextFin p.1.2)
        (spineNextFin_ne_spinePrevFin (by decide) p.1.2).symm := by
  dsimp only [spineIntPt]
  set s₁ := spineNextFin q.1.2; set s₂ := spinePrevFin q.1.2
  have hne : s₁ ≠ s₂ := spineNextFin_ne_spinePrevFin (by decide) q.1.2
  have hc₁ : sideTriVert 0 s₁ = s₁ := sideTriVert_zero s₁
  have hc₂ : sideTriVert 0 s₂ = s₂ := sideTriVert_zero s₂
  have hnext : s₂ = spineNextFin s₁ := (spineNextFin_fin3_next q.1.2).symm
  have h3 : thirdFin3 s₁ s₂ = q.1.2 := thirdFin3_next_prev q.1.2
  have hf : rightHandOutFace (Fin.succ (sideTriVert 0 s₁)) (Fin.succ (sideTriVert 0 s₂))
      (fun h ↦ (sideTriVert 0).injective.ne hne (Fin.succ_inj.mp h)) = Fin.succ q.1.2 := by
    rw [rightHandOutFace_succ_succ ((sideTriVert 0).injective.ne hne),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by simpa [hc₁, hc₂] using hnext) h), hc₁, hc₂, h3]
  have hnb' : ¬ IsBdrySide q.1.1 (sideTriVert 0 q.1.2) := by rw [sideTriVert_zero]; exact q.2
  have hsub : (⟨(q.1.1, sideTriVert 0 q.1.2), hnb'⟩ : SpineFaceInteriorSide _) = q :=
    Subtype.ext (Prod.ext rfl (sideTriVert_zero _))
  set p := interiorSidePartner q
  have hpair := faceFrame_interior_pair 0 hne hnext p.1.2; rw [h3] at hpair
  refine Prod.ext (by rw [retriNext_fst, hf, T.retriFaceGluing_succ_interior _ _ _ hnb', hsub])
    (DirectedModelEdge.ext ?_ ?_)
  · rw [retriNext_snd, DirectedModelEdge.src_mapPerm, hf, T.retriGluingPerm_succ_interior _ hnb']
    dsimp only; rw [hsub, hc₁]; simpa [sideTriVert_zero] using hpair.1
  · rw [retriNext_snd, DirectedModelEdge.dst_mapPerm, hf, T.retriGluingPerm_succ_interior _ hnb']
    dsimp only; rw [hsub, hc₂]; simpa [sideTriVert_zero] using hpair.2

private lemma retriNext_spineInt_1_false (e : T.Edge) (p : SpineFaceInteriorSide (T.valence e)) :
    let q := interiorSidePartner p
    T.retriNext (spineIntPt T e 1 p.1.1 (spinePrevFin p.1.2) (spineNextFin p.1.2)
      (spineNextFin_ne_spinePrevFin (by decide) p.1.2).symm) =
      spineIntPt T e 1 q.1.1 (spineNextFin q.1.2) (spinePrevFin q.1.2)
        (spineNextFin_ne_spinePrevFin (by decide) q.1.2) := by
  dsimp only [spineIntPt]
  set s₁ := spinePrevFin p.1.2; set s₂ := spineNextFin p.1.2
  have hne : s₁ ≠ s₂ := (spineNextFin_ne_spinePrevFin (by decide) p.1.2).symm
  set c₁ := sideTriVert 1 s₁; set c₂ := sideTriVert 1 s₂
  have hne_c : c₁ ≠ c₂ := (sideTriVert 1).injective.ne hne
  have hc₁ : c₁ = spineNextFin (sideTriVert 1 p.1.2) := sideTriVert_one_spinePrevFin p.1.2
  have hc₂ : c₂ = spinePrevFin (sideTriVert 1 p.1.2) := sideTriVert_one_spineNextFin p.1.2
  have hnext : c₂ = spineNextFin c₁ := by rw [hc₁, hc₂, spineNextFin_fin3_next]
  have h3c : thirdFin3 c₁ c₂ = sideTriVert 1 p.1.2 := by
    rw [thirdFin3_sideTriVert 1 hne, thirdFin3_spineNext_spinePrev_swap]
  have hf : rightHandOutFace (Fin.succ c₁) (Fin.succ c₂) (fun h ↦ hne_c (Fin.succ_inj.mp h)) =
      Fin.succ (sideTriVert 1 p.1.2) := by
    rw [rightHandOutFace_succ_succ hne_c, ite_eq_left_iff.mpr (fun h ↦ absurd hnext h), h3c]
  have hnb' : ¬ IsBdrySide p.1.1 (sideTriVert 1 (sideTriVert 1 p.1.2)) := by
    rw [sideTriVert_apply_apply]; exact p.2
  have hsub : (⟨(p.1.1, sideTriVert 1 (sideTriVert 1 p.1.2)), hnb'⟩ :
      SpineFaceInteriorSide _) = p := Subtype.ext (Prod.ext rfl (sideTriVert_apply_apply 1 _))
  set q := interiorSidePartner p
  have hpair := faceFrame_interior_pair 1 hne_c hnext q.1.2
  rw [h3c, sideTriVert_apply_apply] at hpair
  refine Prod.ext (by rw [retriNext_fst, hf, T.retriFaceGluing_succ_interior _ _ _ hnb', hsub])
    (DirectedModelEdge.ext ?_ ?_)
  · rw [retriNext_snd, DirectedModelEdge.src_mapPerm, hf, T.retriGluingPerm_succ_interior _ hnb']
    dsimp only; rw [hsub]; simpa [q, c₁, sideTriVert_one] using hpair.1
  · rw [retriNext_snd, DirectedModelEdge.dst_mapPerm, hf, T.retriGluingPerm_succ_interior _ hnb']
    dsimp only; rw [hsub]; simpa [q, c₂, sideTriVert_one] using hpair.2

private lemma retriNext_spineInt_1_true (e : T.Edge) (q : SpineFaceInteriorSide (T.valence e)) :
    T.retriNext (spineIntPt T e 1 q.1.1 (spineNextFin q.1.2) (spinePrevFin q.1.2)
      (spineNextFin_ne_spinePrevFin (by decide) q.1.2)) =
      spineIntPt T e 0 q.1.1 (spineNextFin q.1.2) (spinePrevFin q.1.2)
        (spineNextFin_ne_spinePrevFin (by decide) q.1.2) := by
  dsimp only [spineIntPt]
  set c₁ := sideTriVert 1 (spineNextFin q.1.2); set c₂ := sideTriVert 1 (spinePrevFin q.1.2)
  have hne : c₁ ≠ c₂ :=
    (sideTriVert 1).injective.ne (spineNextFin_ne_spinePrevFin (by decide) q.1.2)
  have hnot : c₂ ≠ spineNextFin c₁ := by
    simp only [c₁, c₂, sideTriVert_one_spineNextFin, sideTriVert_one_spinePrevFin,
      spineNextFin_spinePrevFin]
    exact spineNextFin_ne_self (n := 3) (by decide) (sideTriVert 1 q.1.2)
  have hf : rightHandOutFace (Fin.succ c₁) (Fin.succ c₂) (fun h ↦ hne (Fin.succ_inj.mp h)) = 0 := by
    rw [rightHandOutFace_succ_succ hne, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  refine Prod.ext (by rw [retriNext_fst, hf, T.retriFaceGluing_zero]; rfl)
    (DirectedModelEdge.ext ?_ ?_)
  · dsimp only; rw [retriNext_snd, DirectedModelEdge.src_mapPerm, hf, T.retriGluingPerm_zero,
      swap_two_three_succ, ← sideTriVert_one, sideTriVert_apply_apply, sideTriVert_zero]
  · dsimp only; rw [retriNext_snd, DirectedModelEdge.dst_mapPerm, hf, T.retriGluingPerm_zero,
      swap_two_three_succ, ← sideTriVert_one, sideTriVert_apply_apply, sideTriVert_zero]

private lemma nextDirectedEdge_candDirEdge_one (σ : Tet) (d : DirectedModelEdge) :
    T.nextDirectedEdge (σ, candDirEdge d 1) =
      ((T.faceGluing (σ, rightHandOutFace d.src d.dst d.src_ne_dst)).1,
       (candDirEdge d 1).mapPerm (T.gluingPerm (σ,
         rightHandOutFace d.src d.dst d.src_ne_dst))) := by
  change ((T.faceGluing (σ, rightHandOutFace (candDirEdge d 1).src
      (candDirEdge d 1).dst _)).1, _) = _
  rw [(candDirEdge_rightHand d 1).1]

private lemma retriNext_retriDirKey_of_dst_ne_zero {x : T.RetriTet × DirectedModelEdge}
    (hd : x.2.dst ≠ 0) : T.retriDirKey (T.retriNext x) = T.retriDirKey x := by
  rcases x with ⟨⟨e, side, t⟩, d⟩; dsimp only at hd
  have hdst0 : (T.retriNext (⟨e, side, t⟩, d)).2.dst ≠ 0 := by
    rw [retriNext_snd, DirectedModelEdge.dst_mapPerm]
    nth_rw 1 [← T.retriGluingPerm_apply_zero
      (⟨e, side, t⟩, rightHandOutFace d.src d.dst d.src_ne_dst)]
    exact (T.retriGluingPerm _).injective.ne hd
  by_cases hs : d.src = 0
  · have hs' : (T.retriNext (⟨e, side, t⟩, d)).2.src = 0 := by
      rw [retriNext_snd, DirectedModelEdge.src_mapPerm]
      nth_rw 2 [hs]; exact T.retriGluingPerm_apply_zero _
    rw [retriDirKey_src_zero T hs hd, retriDirKey_src_zero T hs' hdst0]
    set c := fin4Pred hd; have hc : Fin.succ c = d.dst := fin_succ_fin4Pred hd
    have hf : rightHandOutFace d.src d.dst d.src_ne_dst = Fin.succ (spinePrevFin c) := by
      rw [rightHandOutFace_congr hs hc.symm]; exact rightHandOutFace_zero_succ c
    by_cases hnb : IsBdrySide t (sideTriVert side (spinePrevFin c))
    · rw [isBdrySide_def] at hnb; rcases hnb with ⟨i, rfl, h0⟩
      have hc1 : c = 1 := by
        simpa using congrArg spineNextFin ((sideTriVert_eq_zero_iff side _).mp h0)
      have hd2 : d = ⟨0, 2, by decide⟩ :=
        DirectedModelEdge.ext hs (hc.symm.trans (by rw [hc1]; rfl))
      have hfst : (T.retriNext (⟨e, side, .bdryTri i⟩, d)).1 = T.retriBdryPartner e side i := by
        rw [retriNext_fst, hf, hc1, spinePrevFin_fin3_one,
          show (Fin.succ 0 : Fin 4) = 1 by rfl, T.retriFaceGluing_one_bdry]
      have hd' : (T.retriNext (⟨e, side, .bdryTri i⟩, d)).2 = ⟨0, 3, by decide⟩ := by
        rw [retriNext_snd, hf, hc1, spinePrevFin_fin3_one,
          show (Fin.succ 0 : Fin 4) = 1 by rfl, T.retriGluingPerm_one_bdry, hd2]; decide
      have hpred' : fin4Pred hdst0 = 2 := by ext; simp [val_fin4Pred, hd']
      rcases T.retriBdryPartner_isBdry e side i with ⟨e', side', i', heq⟩
      rw [hfst, heq, hpred', hc1]; dsimp only [apexDirKey]
      rcases T.retriBdryPartner_step_next_prev e side i heq with
        ⟨hside', hst⟩ | ⟨hside', hst, hnx⟩
      · rcases fin2_cases side with rfl | rfl <;> rw [hside']
        · rw [show (1 - 0 : Fin 2) = 1 by decide]
          simp only [sideTriVert_one, sideTriVert_zero, Equiv.swap_apply_right,
            SpineFaceTri.verts_bdryTri_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
            hst, candDirEdge_zero]
        · rw [show (1 - 1 : Fin 2) = 0 by decide]
          simp only [sideTriVert_zero, sideTriVert_one, swap12_1,
            SpineFaceTri.verts_bdryTri_two, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
            T.edgeCycleStep_spineNextFin, hst]
          set p := T.edgeCycleStep e i
          change RetriDirKey.apexToBdry (T.nextDirectedEdge (p.1, candDirEdge p.2 1)).1
              (T.nextDirectedEdge (p.1, candDirEdge p.2 1)).2.src =
            RetriDirKey.apexToBdry (T.nextDirectedEdge p).1 (T.nextDirectedEdge p).2.dst
          rw [nextDirectedEdge_candDirEdge_one]
          simp only [DirectedModelEdge.src_mapPerm, candDirEdge_one]; rfl
      · rcases fin2_cases side with rfl | rfl <;> rw [hside']
        · simp only [sideTriVert_zero, SpineFaceTri.verts_bdryTri_two,
            SpineFaceTri.verts_bdryTri_one, ↓reduceIte, hnx, candDirEdge_zero,
            DirectedModelEdge.src_rev]
        · simp only [sideTriVert_one, Equiv.swap_apply_right, Equiv.swap_apply_left,
            SpineFaceTri.verts_bdryTri_one, SpineFaceTri.verts_bdryTri_two,
            show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hst, T.edgeCycleStep_spineNextFin,
            candDirEdge_one, DirectedModelEdge.dst_rev, DirectedModelEdge.dst_mapPerm]; rfl
    · have hf1 : (T.retriNext (⟨e, side, t⟩, d)).1 =
          ⟨e, side, (interiorSidePartner ⟨(t, sideTriVert side (spinePrevFin c)), hnb⟩).1.1⟩ := by
        rw [retriNext_fst, hf, T.retriFaceGluing_succ_interior _ _ _ hnb]
      have hcx : sideTriVert side c ≠ sideTriVert side (spinePrevFin c) :=
        (sideTriVert side).injective.ne (spinePrevFin_ne_self (by decide) c).symm
      obtain ⟨cy, hperm, hvert⟩ :=
        faceFrame_interior_succ_verts side t (sideTriVert side (spinePrevFin c)) hnb c hcx
      have hdst_eq : (T.retriNext (⟨e, side, t⟩, d)).2.dst = Fin.succ cy := by
        rw [retriNext_snd, DirectedModelEdge.dst_mapPerm, hf, T.retriGluingPerm_succ_interior _ hnb,
          ← hc]; exact hperm
      rw [hf1, show fin4Pred hdst0 = cy from
        Fin.succ_inj.mp ((fin_succ_fin4Pred hdst0).trans hdst_eq)]
      simp only [apexDirKey, hvert]
  · by_cases hbo : ∃ i, t = .bdryTri i ∧
        ((d.src = 2 ∧ d.dst = 3) ∨ (d.src = 3 ∧ d.dst = 2))
    · rcases hbo with ⟨i, rfl, h23⟩
      rw [retriDirKey_bdryOuter T hs hd h23]
      rcases h23 with ⟨hs2, hd3⟩ | ⟨hs3, hd2⟩
      · obtain rfl : d = ⟨2, 3, by decide⟩ := DirectedModelEdge.ext hs2 hd3
        rcases T.retriBdryPartner_isBdry e side i with ⟨e', side', i', heq⟩
        have hη : T.retriNext (⟨e, side, .bdryTri i⟩, ⟨2, 3, by decide⟩) =
            (⟨e', side', .bdryTri i'⟩, ⟨3, 2, by decide⟩) :=
          (retriNext_bdryOuter_23 T e side i).trans (Prod.ext heq rfl)
        rw [hη, retriDirKey_bdryOuter T (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩)]
        dsimp only [bdryOuterDirKey]
        rcases T.retriBdryPartner_step_next_prev e side i heq with
          ⟨hside', hstep⟩ | ⟨hside', hstep, _⟩
        · have hf_eq' : rightHandOutFace (T.edgeCycleStep e' i').2.src
              (T.edgeCycleStep e' i').2.dst (T.edgeCycleStep e' i').2.src_ne_dst =
              rightHandOutFace (T.edgeCycleStep e i).2.src (T.edgeCycleStep e i).2.dst
                (T.edgeCycleStep e i).2.src_ne_dst := by
            rw [congrArg Prod.snd hstep]
            exact (candDirEdge_rightHand (T.edgeCycleStep e i).2 side).1
          rw [hside', show (T.edgeCycleStep e' i').1 = (T.edgeCycleStep e i).1 by rw [hstep],
            hf_eq']
          rcases fin2_cases side with rfl | rfl <;> simp
        · set p := T.edgeCycleStep e i; set f := rightHandOutFace p.2.src p.2.dst p.2.src_ne_dst
          have hf' : rightHandOutFace (T.edgeCycleStep e' i').2.src
              (T.edgeCycleStep e' i').2.dst (T.edgeCycleStep e' i').2.src_ne_dst =
              (T.faceGluing (p.1, f)).2 := by
            rw [congrArg Prod.snd hstep]
            refine (apply_rightHandInFace_of_sign_eq_neg_one (T.gluingPerm_sign (p.1, f)) _ _
              (candDirEdge p.2 side).rev.src_ne_dst).symm.trans ?_
            rw [(candDirEdge_rightHand p.2 side).2.2.1]; exact T.gluingPerm_face _
          have hfg' : ((T.edgeCycleStep e' i').1,
              rightHandOutFace (T.edgeCycleStep e' i').2.src (T.edgeCycleStep e' i').2.dst
                (T.edgeCycleStep e' i').2.src_ne_dst) = T.faceGluing (p.1, f) :=
            Prod.ext (by rw [hstep]) hf'
          have h1 : (T.edgeCycleStep e' i').1 = (T.faceGluing (p.1, f)).1 :=
            congrArg Prod.fst hfg'
          rw [hfg', T.faceGluing_involutive, h1, hf', hside']
          rcases fin2_cases side with rfl | rfl <;> simp [p, f]
      · obtain rfl : d = ⟨3, 2, by decide⟩ := DirectedModelEdge.ext hs3 hd2
        rw [retriNext_bdryOuter_32 T e side i,
          retriDirKey_bdryOuter T (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)]
        dsimp only [bdryOuterDirKey]; rcases fin2_cases side with rfl | rfl <;> simp
    · rcases spineIntPt_of_dir T e side t hs hd hbo with ⟨q, hpt | hpt⟩
      · rw [hpt, retriDirKey_spineIntPt_pos]
        rcases fin2_cases side with rfl | rfl
        · rw [retriNext_spineInt_0_true, retriDirKey_spineIntPt_neg,
            interiorSidePartner_apply_apply]
        · rw [retriNext_spineInt_1_true, retriDirKey_spineIntPt_pos]
      · rw [hpt, retriDirKey_spineIntPt_neg]
        rcases fin2_cases side with rfl | rfl
        · rw [retriNext_spineInt_0_false, retriDirKey_spineIntPt_neg]
        · rw [retriNext_spineInt_1_false, retriDirKey_spineIntPt_pos]

lemma retriNext_retriDirKey (x : T.RetriTet × DirectedModelEdge) :
    T.retriDirKey (T.retriNext x) = T.retriDirKey x := by
  by_cases hd : x.2.dst ≠ 0
  · exact retriNext_retriDirKey_of_dst_ne_zero T hd
  · push Not at hd
    have hrev_dst : (x.1, x.2.rev).2.dst ≠ 0 := hd ▸ x.2.src_ne_dst
    let y := T.retriNext.symm (x.1, x.2.rev)
    have hy_next : T.retriNext y = (x.1, x.2.rev) := T.retriNext.apply_symm_apply _
    have hy_dst : y.2.dst ≠ 0 := fun h0 ↦ hrev_dst (by
      rw [← congrArg (fun z ↦ z.2.dst) hy_next, retriNext_snd, DirectedModelEdge.dst_mapPerm]
      nth_rw 2 [h0]; exact T.retriGluingPerm_apply_zero _)
    have hx_next : T.retriNext x = (y.1, y.2.rev) := by
      have h := retriNext_rev T (x.1, x.2.rev); simpa [y] using h
    rw [hx_next, T.retriDirKey_rev, ← retriNext_retriDirKey_of_dst_ne_zero T hy_dst, hy_next,
      T.retriDirKey_rev, T.revDirKey_revDirKey]

lemma retriDirKey_of_reachable {x y : T.RetriTet × DirectedModelEdge}
    (h : T.retriDG.Reachable x y) : T.retriDirKey x = T.retriDirKey y := by
  rw [retriDG_def] at h; rcases h with ⟨p⟩; induction p with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    rcases (permOrbitGraph_adj_iff.mp hadj).2 with rfl | rfl
    · exact (T.retriNext_retriDirKey a).symm.trans ih
    · exact (T.retriNext_retriDirKey b).trans ih

private lemma retriDG_reachable_of_next {x y : T.RetriTet × DirectedModelEdge}
    (h : T.retriNext x = y) : T.retriDG.Reachable x y := by
  rw [retriDG_def]
  exact if hEq : x = y then hEq ▸ Reachable.rfl
    else Adj.reachable (permOrbitGraph_adj_iff.mpr ⟨hEq, Or.inl h.symm⟩)

private def apexCornerPt (e : T.Edge) (side : Fin 2) (t : SpineFaceTri (T.valence e))
    (s : Fin 3) : T.RetriTet × DirectedModelEdge :=
  (⟨e, side, t⟩, ⟨0, Fin.succ (sideTriVert side s), (Fin.succ_ne_zero _).symm⟩)

private lemma retriNext_apexCornerPt_one (e : T.Edge) (t : SpineFaceTri (T.valence e))
    (s : Fin 3) (hnb : ¬ IsBdrySide t (spineNextFin s)) :
    T.retriNext (apexCornerPt T e 1 t s) =
      apexCornerPt T e 1 (cornerStepNext t s hnb).1 (cornerStepNext t s hnb).2 := by
  set c := sideTriVert 1 s
  have hf : rightHandOutFace (0 : Fin 4) (Fin.succ c) (Fin.succ_ne_zero c).symm =
      Fin.succ (spinePrevFin c) := rightHandOutFace_zero_succ c
  have hsp : sideTriVert 1 (spinePrevFin c) = spineNextFin s := by
    rw [sideTriVert_one_spinePrevFin, sideTriVert_apply_apply]
  have hnb' : ¬ IsBdrySide t (sideTriVert 1 (spinePrevFin c)) := by rwa [hsp]
  set q := interiorSidePartner ⟨(t, spineNextFin s), hnb⟩
  have hsub : (⟨(t, sideTriVert 1 (spinePrevFin c)), hnb'⟩ : SpineFaceInteriorSide _) =
      ⟨(t, spineNextFin s), hnb⟩ := Subtype.ext (Prod.ext rfl hsp)
  dsimp only [apexCornerPt]
  refine Prod.ext ?_ (DirectedModelEdge.ext ?_ ?_)
  · rw [retriNext_fst, hf, T.retriFaceGluing_succ_interior _ _ _ hnb', hsub, cornerStepNext_def]
  · rw [retriNext_snd, DirectedModelEdge.src_mapPerm]; exact T.retriGluingPerm_apply_zero _
  · rw [retriNext_snd, DirectedModelEdge.dst_mapPerm, hf, T.retriGluingPerm_succ_interior _ hnb']
    dsimp only; rw [hsub]
    have hp := faceFrame_interior_prev 1 (spineNextFin s) q.1.2
    rw [← hsp, show spinePrevFin (sideTriVert 1 (spinePrevFin c)) = s by
      rw [hsp, spinePrevFin_spineNextFin]] at hp
    rw [hp, cornerStepNext_def]

private lemma retriNext_apexCornerPt_zero (e : T.Edge) (t : SpineFaceTri (T.valence e))
    (s : Fin 3) (hnb : ¬ IsBdrySide t (spineNextFin s)) :
    T.retriNext (apexCornerPt T e 0 (cornerStepNext t s hnb).1 (cornerStepNext t s hnb).2) =
      apexCornerPt T e 0 t s := by
  set q := interiorSidePartner ⟨(t, spineNextFin s), hnb⟩
  rw [show (cornerStepNext t s hnb).1 = q.1.1 by rw [cornerStepNext_def],
    show (cornerStepNext t s hnb).2 = spineNextFin q.1.2 by rw [cornerStepNext_def]]
  dsimp only [apexCornerPt]
  have hf : rightHandOutFace (0 : Fin 4) (Fin.succ (sideTriVert 0 (spineNextFin q.1.2)))
      (Fin.succ_ne_zero _).symm = Fin.succ q.1.2 := by
    rw [sideTriVert_zero, rightHandOutFace_zero_succ, spinePrevFin_spineNextFin]
  have hnb' : ¬ IsBdrySide q.1.1 (sideTriVert 0 q.1.2) := by rw [sideTriVert_zero]; exact q.2
  have hsub : (⟨(q.1.1, sideTriVert 0 q.1.2), hnb'⟩ : SpineFaceInteriorSide _) = q :=
    Subtype.ext (Prod.ext rfl (sideTriVert_zero _))
  have hinv : interiorSidePartner q = ⟨(t, spineNextFin s), hnb⟩ :=
    interiorSidePartner_involutive ⟨(t, spineNextFin s), hnb⟩
  refine Prod.ext (by rw [retriNext_fst, hf, T.retriFaceGluing_succ_interior _ _ _ hnb', hsub,
    hinv])
    (DirectedModelEdge.ext
      (by rw [retriNext_snd, DirectedModelEdge.src_mapPerm]; exact T.retriGluingPerm_apply_zero _)
      (by rw [retriNext_snd, DirectedModelEdge.dst_mapPerm, hf,
        T.retriGluingPerm_succ_interior _ hnb']
          dsimp only; rw [hsub, hinv]
          have hn := faceFrame_interior_next 0 q.1.2 (spineNextFin s)
          simp only [sideTriVert_zero, spinePrevFin_spineNextFin] at hn ⊢; exact hn))

private lemma retriDG_reachable_apexCornerStep (e : T.Edge) (side : Fin 2)
    (t : SpineFaceTri (T.valence e)) (s : Fin 3) (hnb : ¬ IsBdrySide t (spineNextFin s)) :
    T.retriDG.Reachable (apexCornerPt T e side t s)
      (apexCornerPt T e side (cornerStepNext t s hnb).1 (cornerStepNext t s hnb).2) := by
  rcases fin2_cases side with rfl | rfl
  · exact (retriDG_reachable_of_next T (retriNext_apexCornerPt_zero T e t s hnb)).symm
  · exact retriDG_reachable_of_next T (retriNext_apexCornerPt_one T e t s hnb)

private lemma retriDG_reachable_apexCorner_orbit (e : T.Edge) (side : Fin 2)
    {v : SpineFaceVert (T.valence e)} (hv : ∀ j, v ≠ .bdry j)
    (step : SpineFaceCornerAt v → SpineFaceCornerAt v)
    (hstep : ∀ q (hnb : ¬ IsBdrySide q.1.1 (spineNextFin q.1.2)),
      (step q).1 = cornerStepNext q.1.1 q.1.2 hnb)
    (horb : ∃ c₀, ∀ x : SpineFaceCornerAt v,
      ∃ r < Fintype.card (SpineFaceCornerAt v), (step^[r]) c₀ = x)
    (q₁ q₂ : SpineFaceCornerAt v) :
    T.retriDG.Reachable (apexCornerPt T e side q₁.1.1 q₁.1.2)
      (apexCornerPt T e side q₂.1.1 q₂.1.2) := by
  have h1 : ∀ q : SpineFaceCornerAt v,
      T.retriDG.Reachable (apexCornerPt T e side q.1.1 q.1.2)
        (apexCornerPt T e side (step q).1.1 (step q).1.2) := fun q ↦ by
    have hnb := spineFaceCorner_not_isBdry_next hv q
    have hr := retriDG_reachable_apexCornerStep T e side q.1.1 q.1.2 hnb
    rwa [← hstep q hnb] at hr
  obtain ⟨c₀, hc₀⟩ := horb; obtain ⟨r₁, _, hr₁⟩ := hc₀ q₁; obtain ⟨r₂, _, hr₂⟩ := hc₀ q₂
  let g : SpineFaceCornerAt v → T.RetriTet × DirectedModelEdge :=
    fun q ↦ apexCornerPt T e side q.1.1 q.1.2
  exact (hr₁ ▸ reachable_iterate (G := T.retriDG) step g h1 r₁ c₀).symm.trans
    (hr₂ ▸ reachable_iterate (G := T.retriDG) step g h1 r₂ c₀)

private lemma retriDG_reachable_apexBdryCorner (e : T.Edge) (side : Fin 2)
    (i : Fin (T.valence e)) (t : SpineFaceTri (T.valence e)) (s : Fin 3)
    (hv : t.verts s = .bdry i) :
    T.retriDG.Reachable (apexCornerPt T e side t s) (apexCornerPt T e side (.bdryTri i) 1) := by
  have s1 := retriDG_reachable_apexCornerStep T e side (.bdryTri i) 1 (by simp)
  have h12 : T.retriDG.Reachable (apexCornerPt T e side (.bdryTri i) 1)
      (apexCornerPt T e side (.bdryTri (spinePrevFin i)) 2) := by
    have hc := (bdryCorner_chain i).2; split_ifs at hc with hk htr
    · have s2 := retriDG_reachable_apexCornerStep T e side
        (.transTri (spineSectorOf hk (spinePrevFin i))) 1 (by simp)
      rw [hc.1] at s1; rw [hc.2] at s2; exact s1.trans s2
    · rw [hc] at s1; exact s1
    · rw [hc] at s1; exact s1
  rcases (bdryCorner_chain i).1 ⟨(t, s), hv⟩ with heq | heq | ⟨hk, _, heq⟩
  · cases Prod.mk.inj heq |>.1; cases Prod.mk.inj heq |>.2; exact Reachable.rfl
  · cases Prod.mk.inj heq |>.1; cases Prod.mk.inj heq |>.2; exact h12.symm
  · have hc := (bdryCorner_chain i).2; split_ifs at hc; rw [hc.1] at s1
    have hheq : (t, s) = (.transTri (spineSectorOf hk (spinePrevFin i)), 1) := heq
    cases Prod.mk.inj hheq |>.1; cases Prod.mk.inj hheq |>.2; exact s1.symm

private def dirFromVert : Fin 4 → DirectedModelEdge
  | 0 => ⟨0, 1, by decide⟩ | 1 => ⟨1, 2, by decide⟩
  | 2 => ⟨2, 3, by decide⟩ | 3 => ⟨3, 0, by decide⟩

private lemma dirFromVert_src (v : Fin 4) : (dirFromVert v).src = v := by fin_cases v <;> rfl

private noncomputable def apexBdryAnchor (σ : Tet) (d : DirectedModelEdge) :
    T.RetriTet × DirectedModelEdge :=
  let slot := T.edgeSlotOf σ d.toModelEdge
  let side : Fin 2 := if (T.edgeCycleStep slot.1 slot.2).2 = d then 0 else 1
  apexCornerPt T slot.1 side (.bdryTri slot.2) 1

private lemma apexBdryAnchor_of_step_zero {e : T.Edge} {i : Fin (T.valence e)} {σ : Tet}
    {d : DirectedModelEdge} (hstep : T.edgeCycleStep e i = (σ, d)) :
    apexBdryAnchor T σ d = apexCornerPt T e 0 (.bdryTri i) 1 := by
  dsimp only [apexBdryAnchor]
  rw [T.edgeSlotOf_eq_of_step (congrArg Prod.fst hstep) (by rw [congrArg Prod.snd hstep])]
  simp [hstep]

private lemma apexBdryAnchor_of_step_one {e : T.Edge} {i : Fin (T.valence e)} {σ : Tet}
    {d : DirectedModelEdge} (hstep : T.edgeCycleStep e i = (σ, d.rev)) :
    apexBdryAnchor T σ d = apexCornerPt T e 1 (.bdryTri i) 1 := by
  dsimp only [apexBdryAnchor]
  rw [T.edgeSlotOf_eq_of_step (congrArg Prod.fst hstep) (by rw [congrArg Prod.snd hstep]; simp)]
  simp [hstep, DirectedModelEdge.rev_ne d]

private lemma retriNext_apexCorner_bdry (e : T.Edge) (side : Fin 2) (i : Fin (T.valence e)) :
    T.retriNext (⟨e, side, .bdryTri i⟩, ⟨0, 2, by decide⟩) =
      (T.retriBdryPartner e side i, ⟨0, 3, by decide⟩) := by
  have hf : rightHandOutFace (0 : Fin 4) 2 (by decide) = 1 := by decide
  refine Prod.ext (by rw [retriNext_fst, hf, T.retriFaceGluing_one_bdry])
    (DirectedModelEdge.ext
      (by rw [retriNext_snd, DirectedModelEdge.src_mapPerm, hf, T.retriGluingPerm_one_bdry]; rfl)
      (by rw [retriNext_snd, DirectedModelEdge.dst_mapPerm, hf, T.retriGluingPerm_one_bdry]; rfl))

private noncomputable def nextApexBdryDir (σ : Tet) (d : DirectedModelEdge) : DirectedModelEdge :=
  let slot := T.edgeSlotOf σ d.toModelEdge
  if (T.edgeCycleStep slot.1 slot.2).2 = d then (candDirEdge d 0).rev
  else
    let p₀ := T.edgeCycleStep slot.1 (spinePrevFin slot.2)
    (candDirEdge p₀.2 1).mapPerm
      (T.gluingPerm (p₀.1, rightHandOutFace p₀.2.src p₀.2.dst p₀.2.src_ne_dst))

private lemma nextApexBdryDir_props (σ : Tet) (d : DirectedModelEdge) :
    (nextApexBdryDir T σ d).src = d.src ∧ (nextApexBdryDir T σ d).dst ≠ d.dst ∧
      T.retriDG.Reachable (apexBdryAnchor T σ d)
        (apexBdryAnchor T σ (nextApexBdryDir T σ d)) := by
  set slot := T.edgeSlotOf σ d.toModelEdge; obtain ⟨hσ, hm⟩ := T.edgeSlotOf_step_dir σ d
  by_cases hs : (T.edgeCycleStep slot.1 slot.2).2 = d
  · have hnd : nextApexBdryDir T σ d = (candDirEdge d 0).rev := by
      simp only [nextApexBdryDir, slot, hs, ↓reduceIte]
    rw [hnd]
    refine ⟨by simp [candDirEdge_zero], by simp [candDirEdge_zero, rightHandInFace_ne_right], ?_⟩
    have hpt0 : apexCornerPt T slot.1 0 (.bdryTri slot.2) 1 =
        (⟨slot.1, 0, .bdryTri slot.2⟩, ⟨0, 2, by decide⟩) := by simp [apexCornerPt]
    rw [apexBdryAnchor_of_step_zero T (Prod.ext hσ hs), hpt0]
    rcases T.retriBdryPartner_isBdry slot.1 0 slot.2 with ⟨e', side', i', heq⟩
    have hnext := retriNext_apexCorner_bdry T slot.1 0 slot.2; rw [heq] at hnext
    have hstep1 := retriDG_reachable_of_next T hnext
    rcases T.retriBdryPartner_step_next_prev slot.1 0 slot.2 heq with
      ⟨hside', hst⟩ | ⟨hside', _, hnx⟩
    · obtain rfl : side' = 1 := by rw [hside']; decide
      have hpt' : (⟨e', 1, .bdryTri i'⟩, ⟨0, 3, by decide⟩) =
          apexCornerPt T e' 1 (.bdryTri i') 1 := by
        simp only [apexCornerPt, sideTriVert_one, swap12_1]; rfl
      rw [hpt', ← apexBdryAnchor_of_step_one T (d := (candDirEdge d 0).rev)
        (by rw [hst, hσ, hs, DirectedModelEdge.rev_rev])] at hstep1
      exact hstep1
    · obtain rfl : side' = 0 := hside'
      have hpt' : (⟨e', 0, .bdryTri i'⟩, ⟨0, 3, by decide⟩) =
          apexCornerPt T e' 0 (.bdryTri i') 2 := by simp only [apexCornerPt, sideTriVert_zero]; rfl
      have h21 := retriDG_reachable_apexBdryCorner T e' 0 (spineNextFin i')
        (.bdryTri i') 2 (by simp)
      rw [hpt'] at hstep1; rw [← apexBdryAnchor_of_step_zero T (by rw [hnx, hσ, hs])] at h21
      exact hstep1.trans h21
  · have hrev : (T.edgeCycleStep slot.1 slot.2).2 = d.rev := hm.resolve_left hs
    set i₀ := spinePrevFin slot.2; set p₀ := T.edgeCycleStep slot.1 i₀
    set f₀ := rightHandOutFace p₀.2.src p₀.2.dst p₀.2.src_ne_dst; set π := T.gluingPerm (p₀.1, f₀)
    have hnd : nextApexBdryDir T σ d = (candDirEdge p₀.2 1).mapPerm π := by
      simp only [nextApexBdryDir, slot, hs, ↓reduceIte]; rfl
    rw [hnd]
    have hp_eq : ((T.faceGluing (p₀.1, f₀)).1, p₀.2.mapPerm π) = (σ, d.rev) := by
      have h := T.edgeCycleStep_spineNextFin slot.1 i₀
      rw [spineNextFin_spinePrevFin slot.2] at h; exact h.symm.trans (Prod.ext hσ hrev)
    have hσ₀ : (T.faceGluing (p₀.1, f₀)).1 = σ := congrArg Prod.fst hp_eq
    have hd₀ : p₀.2.mapPerm π = d.rev := congrArg Prod.snd hp_eq
    have hdst_eq : d.dst = π p₀.2.src := (congrArg DirectedModelEdge.src hd₀).symm
    refine ⟨by rw [DirectedModelEdge.src_mapPerm, candDirEdge_one, ← DirectedModelEdge.dst_mapPerm,
        hd₀, DirectedModelEdge.dst_rev],
      by rw [DirectedModelEdge.dst_mapPerm, candDirEdge_one, hdst_eq]; dsimp only
         exact π.injective.ne (rightHandInFace_ne_left _ _ _), ?_⟩
    have h12 := (retriDG_reachable_apexBdryCorner T slot.1 1 slot.2 (.bdryTri i₀) 2
      (by simp [i₀, spineNextFin_spinePrevFin])).symm
    have hpt2 : apexCornerPt T slot.1 1 (.bdryTri i₀) 2 =
        (⟨slot.1, 1, .bdryTri i₀⟩, ⟨0, 2, by decide⟩) := by
      simp only [apexCornerPt, sideTriVert_one, swap12_2]; rfl
    rcases T.retriBdryPartner_isBdry slot.1 1 i₀ with ⟨e', side', i', heq⟩
    have hnext := retriNext_apexCorner_bdry T slot.1 1 i₀; rw [heq] at hnext
    have hstep1 := retriDG_reachable_of_next T hnext
    rw [apexBdryAnchor_of_step_one T (Prod.ext hσ hrev)]; refine h12.trans (hpt2 ▸ ?_)
    rcases T.retriBdryPartner_step_next_prev slot.1 1 i₀ heq with
      ⟨hside', hst⟩ | ⟨hside', hst, _⟩
    · obtain rfl : side' = 0 := by rw [hside']; decide
      have hpt' : (⟨e', 0, .bdryTri i'⟩, ⟨0, 3, by decide⟩) =
          apexCornerPt T e' 0 (.bdryTri i') 2 := by simp only [apexCornerPt, sideTriVert_zero]; rfl
      have h21 := retriDG_reachable_apexBdryCorner T e' 0 (spineNextFin i')
        (.bdryTri i') 2 (by simp)
      have hanc' : T.edgeCycleStep e' (spineNextFin i') =
          (σ, (candDirEdge p₀.2 1).mapPerm π) := by
        rw [T.edgeCycleStep_spineNextFin, hst, nextDirectedEdge_candDirEdge_one, hσ₀]
      rw [hpt'] at hstep1; rw [← apexBdryAnchor_of_step_zero T hanc'] at h21
      exact hstep1.trans h21
    · obtain rfl : side' = 1 := hside'
      have hpt' : (⟨e', 1, .bdryTri i'⟩, ⟨0, 3, by decide⟩) =
          apexCornerPt T e' 1 (.bdryTri i') 1 := by
        simp only [apexCornerPt, sideTriVert_one, swap12_1]; rfl
      have hanc' : T.edgeCycleStep e' i' = (σ, ((candDirEdge p₀.2 1).mapPerm π).rev) := by
        rw [hst, hσ₀]; rfl
      rw [hpt', ← apexBdryAnchor_of_step_one T hanc'] at hstep1; exact hstep1

private lemma retriDG_reachable_apexBdry_same_src (σ : Tet) {d₁ d₂ : DirectedModelEdge}
    (hsrc : d₁.src = d₂.src) :
    T.retriDG.Reachable (apexBdryAnchor T σ d₁) (apexBdryAnchor T σ d₂) := by
  set u := d₁.src; let S := {v : Fin 4 // u ≠ v}
  have hcard : Fintype.card S = 3 :=
    (by decide : ∀ x : Fin 4, Fintype.card {v : Fin 4 // x ≠ v} = 3) u
  let f : S → S := fun v ↦ ⟨(nextApexBdryDir T σ ⟨u, v.1, v.2⟩).dst,
    fun h ↦ (nextApexBdryDir T σ ⟨u, v.1, v.2⟩).src_ne_dst
      ((nextApexBdryDir_props T σ ⟨u, v.1, v.2⟩).1.trans h)⟩
  have hr : ∀ a b : S, Relation.EqvGen (fun x y ↦ y = f x) a b →
      T.retriDG.Reachable (apexBdryAnchor T σ ⟨u, a.1, a.2⟩)
        (apexBdryAnchor T σ ⟨u, b.1, b.2⟩) := fun a b hr ↦ by
    induction hr with
    | rel a b hab =>
      have hst := (nextApexBdryDir_props T σ ⟨u, a.1, a.2⟩).2.2
      rwa [show nextApexBdryDir T σ ⟨u, a.1, a.2⟩ = ⟨u, b.1, b.2⟩ from DirectedModelEdge.ext
        (nextApexBdryDir_props T σ ⟨u, a.1, a.2⟩).1 (congrArg Subtype.val hab).symm] at hst
    | refl _ => exact Reachable.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hres := hr ⟨d₁.dst, d₁.src_ne_dst⟩ ⟨d₂.dst, hsrc ▸ d₂.src_ne_dst⟩
    (eqvGen_of_ne_of_card_eq_three hcard f
      (fun v h ↦ (nextApexBdryDir_props T σ ⟨u, v.1, v.2⟩).2.1 (congrArg Subtype.val h)) _ _)
  rwa [show (⟨u, d₁.dst, d₁.src_ne_dst⟩ : DirectedModelEdge) = d₁ from rfl,
    show (⟨u, d₂.dst, hsrc ▸ d₂.src_ne_dst⟩ : DirectedModelEdge) = d₂ from
      DirectedModelEdge.ext hsrc rfl] at hres

private lemma candDirEdge_one_mapPerm_rev {u d : DirectedModelEdge} {π : Equiv.Perm (Fin 4)}
    (hπ : Equiv.Perm.sign π = -1) (hu : u.mapPerm π = d.rev) :
    ((candDirEdge u 1).mapPerm π).rev = candDirEdge d 0 := by
  refine DirectedModelEdge.ext ?_ ?_
  · simp only [DirectedModelEdge.src_rev, DirectedModelEdge.dst_mapPerm, candDirEdge_one,
      candDirEdge_zero]
    rw [apply_rightHandInFace_of_sign_eq_neg_one hπ, rightHandInFace_eq_out_rev]
    exact rightHandOutFace_congr (congrArg DirectedModelEdge.src hu)
      (congrArg DirectedModelEdge.dst hu)
  · simp only [DirectedModelEdge.dst_rev, DirectedModelEdge.src_mapPerm, candDirEdge_one,
      candDirEdge_zero]
    exact congrArg DirectedModelEdge.dst hu

private def faceDirEdge : Fin 4 → DirectedModelEdge
  | 0 => ⟨2, 1, by decide⟩ | 1 => ⟨3, 0, by decide⟩
  | 2 => ⟨0, 3, by decide⟩ | 3 => ⟨1, 2, by decide⟩

private lemma rightHandOutFace_faceDirEdge (f : Fin 4) :
    rightHandOutFace (faceDirEdge f).src (faceDirEdge f).dst (faceDirEdge f).src_ne_dst = f := by
  fin_cases f <;> decide

private noncomputable def bdryOuterAnchor (σ : Tet) (d : DirectedModelEdge) :
    T.RetriTet × DirectedModelEdge :=
  let slot := T.edgeSlotOf σ d.toModelEdge
  if (T.edgeCycleStep slot.1 slot.2).2 = d then
    (⟨slot.1, 0, .bdryTri slot.2⟩, ⟨2, 3, by decide⟩)
  else (⟨slot.1, 1, .bdryTri (spinePrevFin slot.2)⟩, ⟨2, 3, by decide⟩)

private lemma bdryOuterAnchor_of_step_zero {e : T.Edge} {i : Fin (T.valence e)} {σ : Tet}
    {d : DirectedModelEdge} (hstep : T.edgeCycleStep e i = (σ, d)) :
    bdryOuterAnchor T σ d = (⟨e, 0, .bdryTri i⟩, ⟨2, 3, by decide⟩) := by
  dsimp only [bdryOuterAnchor]
  rw [T.edgeSlotOf_eq_of_step (congrArg Prod.fst hstep) (by rw [congrArg Prod.snd hstep])]
  simp [hstep]

private lemma bdryOuterAnchor_of_step_one {e : T.Edge} {i : Fin (T.valence e)} {σ : Tet}
    {d : DirectedModelEdge} (hstep : T.edgeCycleStep e (spineNextFin i) = (σ, d.rev)) :
    bdryOuterAnchor T σ d = (⟨e, 1, .bdryTri i⟩, ⟨2, 3, by decide⟩) := by
  dsimp only [bdryOuterAnchor]
  rw [T.edgeSlotOf_eq_of_step (congrArg Prod.fst hstep)
    (by rw [congrArg Prod.snd hstep]; simp)]
  simp [hstep, DirectedModelEdge.rev_ne d, spinePrevFin_spineNextFin]

private lemma bdryOuterDirKey_one_eq {e : T.Edge} {i : Fin (T.valence e)} {σ : Tet}
    {d : DirectedModelEdge} (hstep : T.edgeCycleStep e (spineNextFin i) = (σ, d.rev)) :
    bdryOuterDirKey T e 1 i true =
      .bdryOuter σ (rightHandOutFace d.src d.dst d.src_ne_dst) := by
  dsimp only [bdryOuterDirKey]
  set p₀ := T.edgeCycleStep e i; set f₀ := rightHandOutFace p₀.2.src p₀.2.dst p₀.2.src_ne_dst
  set π := T.gluingPerm (p₀.1, f₀)
  have hp_eq : ((T.faceGluing (p₀.1, f₀)).1, p₀.2.mapPerm π) = (σ, d.rev) :=
    (T.edgeCycleStep_spineNextFin e i).symm.trans hstep
  have hd₀ : p₀.2.mapPerm π = d.rev := congrArg Prod.snd hp_eq
  have hf₀ : (T.faceGluing (p₀.1, f₀)).2 = rightHandOutFace d.src d.dst d.src_ne_dst := by
    rw [← T.gluingPerm_face (p₀.1, f₀)]; change π f₀ = _
    rw [apply_rightHandOutFace_of_sign_eq_neg_one (T.gluingPerm_sign (p₀.1, f₀)),
      rightHandInFace_eq_out_rev]
    exact rightHandOutFace_congr (congrArg DirectedModelEdge.dst hd₀)
      (congrArg DirectedModelEdge.src hd₀)
  rw [congrArg Prod.fst hp_eq, hf₀]; rfl

private lemma bdryOuterAnchor_step (σ : Tet) (d : DirectedModelEdge) :
    T.retriDG.Reachable (bdryOuterAnchor T σ d) (bdryOuterAnchor T σ (candDirEdge d 0)) := by
  set slot := T.edgeSlotOf σ d.toModelEdge; obtain ⟨hσ, hm⟩ := T.edgeSlotOf_step_dir σ d
  by_cases hs : (T.edgeCycleStep slot.1 slot.2).2 = d
  · rw [bdryOuterAnchor_of_step_zero T (Prod.ext hσ hs)]
    rcases T.retriBdryPartner_isBdry slot.1 0 slot.2 with ⟨e', side', i', heq⟩
    have hn1 := retriNext_bdryOuter_23 T slot.1 0 slot.2; rw [heq] at hn1
    refine (retriDG_reachable_of_next T hn1).trans
      ((retriDG_reachable_of_next T (retriNext_bdryOuter_32 T e' side' i')).trans ?_)
    rcases T.retriBdryPartner_step_next_prev slot.1 0 slot.2 heq with
      ⟨hside', hst⟩ | ⟨hside', _, hnx⟩
    · obtain rfl : side' = 1 := by rw [hside']; decide
      rw [show (1 - 1 : Fin 2) = 0 by decide,
        bdryOuterAnchor_of_step_zero T (by rw [hst, hσ, hs])]
    · obtain rfl : side' = 0 := hside'
      rw [show (1 - 0 : Fin 2) = 1 by decide,
        bdryOuterAnchor_of_step_one T (by rw [hnx, hσ, hs])]
  · have hrev : (T.edgeCycleStep slot.1 slot.2).2 = d.rev := hm.resolve_left hs
    set i₀ := spinePrevFin slot.2; have hsn := spineNextFin_spinePrevFin slot.2
    rw [bdryOuterAnchor_of_step_one T (i := i₀) (by rw [hsn]; exact Prod.ext hσ hrev)]
    set p₀ := T.edgeCycleStep slot.1 i₀
    set f₀ := rightHandOutFace p₀.2.src p₀.2.dst p₀.2.src_ne_dst; set π := T.gluingPerm (p₀.1, f₀)
    have hp_eq : ((T.faceGluing (p₀.1, f₀)).1, p₀.2.mapPerm π) = (σ, d.rev) := by
      have h := T.edgeCycleStep_spineNextFin slot.1 i₀
      rw [hsn] at h; exact h.symm.trans (Prod.ext hσ hrev)
    have hσ₀ : (T.faceGluing (p₀.1, f₀)).1 = σ := congrArg Prod.fst hp_eq
    have hcand := candDirEdge_one_mapPerm_rev (T.gluingPerm_sign (p₀.1, f₀))
      (congrArg Prod.snd hp_eq)
    rcases T.retriBdryPartner_isBdry slot.1 1 i₀ with ⟨e', side', i', heq⟩
    have hn1 := retriNext_bdryOuter_23 T slot.1 1 i₀; rw [heq] at hn1
    refine (retriDG_reachable_of_next T hn1).trans
      ((retriDG_reachable_of_next T (retriNext_bdryOuter_32 T e' side' i')).trans ?_)
    rcases T.retriBdryPartner_step_next_prev slot.1 1 i₀ heq with
      ⟨hside', hst⟩ | ⟨hside', hst, _⟩
    · obtain rfl : side' = 0 := by rw [hside']; decide
      rw [show (1 - 0 : Fin 2) = 1 by decide]
      have hanc' : T.edgeCycleStep e' (spineNextFin i') = (σ, (candDirEdge d 0).rev) := by
        rw [T.edgeCycleStep_spineNextFin, hst, nextDirectedEdge_candDirEdge_one, hσ₀, ← hcand,
          DirectedModelEdge.rev_rev]
      rw [bdryOuterAnchor_of_step_one T hanc']
    · obtain rfl : side' = 1 := hside'
      rw [show (1 - 1 : Fin 2) = 0 by decide,
        bdryOuterAnchor_of_step_zero T (by rw [hst, hσ₀]; exact Prod.ext rfl hcand)]

private lemma retriDG_reachable_bdryOuter_same_face (σ : Tet) (f : Fin 4)
    {d₁ d₂ : DirectedModelEdge}
    (hd₁ : rightHandOutFace d₁.src d₁.dst d₁.src_ne_dst = f)
    (hd₂ : rightHandOutFace d₂.src d₂.dst d₂.src_ne_dst = f) :
    T.retriDG.Reachable (bdryOuterAnchor T σ d₁) (bdryOuterAnchor T σ d₂) := by
  let S := {d : DirectedModelEdge // rightHandOutFace d.src d.dst d.src_ne_dst = f}
  have hcard : Fintype.card S = 3 := (by decide : ∀ x : Fin 4,
    Fintype.card {d : DirectedModelEdge // rightHandOutFace d.src d.dst d.src_ne_dst = x} = 3) f
  let step : S → S := fun d ↦ ⟨candDirEdge d.1 0, (candDirEdge_rightHand d.1 0).1.trans d.2⟩
  have hr : ∀ a b : S, Relation.EqvGen (fun x y ↦ y = step x) a b →
      T.retriDG.Reachable (bdryOuterAnchor T σ a.1) (bdryOuterAnchor T σ b.1) := fun a b hr ↦ by
    induction hr with
    | rel a b hab => subst hab; exact bdryOuterAnchor_step T σ a.1
    | refl _ => exact Reachable.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hne : ∀ d : S, step d ≠ d := fun d h ↦ by
    have hsrc := congrArg (fun x : S ↦ x.1.src) h
    simp only [step, candDirEdge_zero] at hsrc; exact rightHandInFace_ne_left _ _ _ hsrc
  exact hr ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ (eqvGen_of_ne_of_card_eq_three hcard step hne _ _)

private lemma retriDG_reachable_spineInt_orbit (e : T.Edge)
    (q : SpineFaceInteriorSide (T.valence e)) (side : Fin 2) (pos : Bool) :
    let p := interiorSidePartner q
    let pt := if pos then spineIntPt T e side q.1.1 (spineNextFin q.1.2) (spinePrevFin q.1.2)
        (spineNextFin_ne_spinePrevFin (by decide) q.1.2)
      else spineIntPt T e side p.1.1 (spinePrevFin p.1.2) (spineNextFin p.1.2)
        (spineNextFin_ne_spinePrevFin (by decide) p.1.2).symm
    T.retriDG.Reachable pt (spineIntPt T e 0 q.1.1 (spineNextFin q.1.2) (spinePrevFin q.1.2)
      (spineNextFin_ne_spinePrevFin (by decide) q.1.2)) := by
  dsimp only; set p := interiorSidePartner q
  have h0t_0f := retriDG_reachable_of_next T (retriNext_spineInt_0_true T e q)
  have h0f_1f := retriDG_reachable_of_next T (retriNext_spineInt_0_false T e p.1.1 p.1.2)
  have h1f_1t := retriDG_reachable_of_next T (retriNext_spineInt_1_false T e p)
  rw [interiorSidePartner_apply_apply] at h1f_1t
  have h1t_0t := h1f_1t.symm.trans (h0f_1f.symm.trans h0t_0f.symm)
  rcases fin2_cases side with rfl | rfl <;> cases pos
  · exact h0f_1f.trans (h1f_1t.trans h1t_0t)
  · exact Reachable.rfl
  · exact h1f_1t.trans h1t_0t
  · exact h1t_0t

private noncomputable def apexCenterRep (e : T.Edge) (side : Fin 2) :
    T.RetriTet × DirectedModelEdge :=
  if hk : T.valence e ≤ 9 then
    apexCornerPt T e side (.bdryTri ⟨0, T.valence_pos e⟩) 0
  else
    apexCornerPt T e side
      (.wheelTri ⟨0, by linarith [four_le_spineRingCount (Nat.lt_of_not_ge hk)]⟩) 0

/-- Canonical orbit representative in `T.RetriTet × DirectedModelEdge` for each key in
`T.RetriDirKey`. -/
noncomputable def retriDirRep : RetriDirKey T → T.RetriTet × DirectedModelEdge
  | .apexToCenter e side => apexCenterRep T e side
  | .centerToApex e side => ((apexCenterRep T e side).1, (apexCenterRep T e side).2.rev)
  | .apexToRing e side l => apexCornerPt T e side (.wheelTri l) 1
  | .ringToApex e side l =>
    ((apexCornerPt T e side (.wheelTri l) 1).1, (apexCornerPt T e side (.wheelTri l) 1).2.rev)
  | .apexToBdry σ v => apexBdryAnchor T σ (dirFromVert v)
  | .bdryToApex σ v =>
    ((apexBdryAnchor T σ (dirFromVert v)).1, (apexBdryAnchor T σ (dirFromVert v)).2.rev)
  | .bdryOuter σ f => bdryOuterAnchor T σ (faceDirEdge f)
  | .spineInt e q =>
    spineIntPt T e 0 q.1.1 (spineNextFin q.1.2) (spinePrevFin q.1.2)
      (spineNextFin_ne_spinePrevFin (by decide) q.1.2)

private lemma retriDirRep_rev_apexDirKey (e : T.Edge) (side : Fin 2)
    (t : SpineFaceTri (T.valence e)) (c : Fin 3) :
    T.retriDirRep (T.revDirKey (apexDirKey T e side t c)) =
      ((T.retriDirRep (apexDirKey T e side t c)).1,
       (T.retriDirRep (apexDirKey T e side t c)).2.rev) := by
  dsimp only [apexDirKey]; cases t.verts (sideTriVert side c) <;> rfl

private lemma retriDirKey_apexCornerPt {e : T.Edge} {side : Fin 2}
    {t : SpineFaceTri (T.valence e)} {s : Fin 3} :
    T.retriDirKey (apexCornerPt T e side t s) = apexDirKey T e side t (sideTriVert side s) := by
  dsimp only [apexCornerPt]
  rw [retriDirKey_src_zero T rfl (Fin.succ_ne_zero (sideTriVert side s))]
  congr 1; exact Fin.succ_inj.mp (fin_succ_fin4Pred _)

private lemma retriDirKey_apexToCenter (e : T.Edge) (side : Fin 2) :
    T.retriDirKey (T.retriDirRep (.apexToCenter e side)) = .apexToCenter e side := by
  dsimp only [retriDirRep, apexCenterRep]
  split_ifs with hk <;>
  · rw [retriDirKey_apexCornerPt]; dsimp only [apexDirKey]
    rw [sideTriVert_apply_apply]; simp [hk]

private lemma retriDirKey_apexToRing (e : T.Edge) (side : Fin 2)
    (l : Fin (spineRingCount (T.valence e))) :
    T.retriDirKey (T.retriDirRep (.apexToRing e side l)) = .apexToRing e side l := by
  dsimp only [retriDirRep]
  rw [retriDirKey_apexCornerPt]; dsimp only [apexDirKey]; rw [sideTriVert_apply_apply]; simp

private lemma retriDirKey_apexToBdry (σ : Tet) (v : Fin 4) :
    T.retriDirKey (T.retriDirRep (.apexToBdry σ v)) = .apexToBdry σ v := by
  dsimp only [retriDirRep, apexBdryAnchor]
  rw [retriDirKey_apexCornerPt]; dsimp only [apexDirKey]
  rw [sideTriVert_apply_apply, SpineFaceTri.verts_bdryTri_one]; dsimp only
  obtain ⟨hσ, hm⟩ := T.edgeSlotOf_step_dir σ (dirFromVert v); rw [hσ]
  by_cases hs : (T.edgeCycleStep (T.edgeSlotOf σ (dirFromVert v).toModelEdge).1
      (T.edgeSlotOf σ (dirFromVert v).toModelEdge).2).2 = dirFromVert v
  · simp [hs, dirFromVert_src]
  · simp [hm.resolve_left hs, DirectedModelEdge.rev_ne, dirFromVert_src]

private lemma retriDirKey_bdryOuterAnchor (σ : Tet) (f : Fin 4) (d : DirectedModelEdge)
    (hd : rightHandOutFace d.src d.dst d.src_ne_dst = f) :
    T.retriDirKey (bdryOuterAnchor T σ d) = .bdryOuter σ f := by
  set slot := T.edgeSlotOf σ d.toModelEdge; obtain ⟨hσ, hm⟩ := T.edgeSlotOf_step_dir σ d
  by_cases hs : (T.edgeCycleStep slot.1 slot.2).2 = d
  · rw [bdryOuterAnchor_of_step_zero T (Prod.ext hσ hs),
      retriDirKey_bdryOuter T (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)]
    rw [show bdryOuterDirKey T slot.1 0 slot.2 (decide ((2 : Fin 4) = 2)) =
      .bdryOuter (T.edgeCycleStep slot.1 slot.2).1
        (rightHandOutFace (T.edgeCycleStep slot.1 slot.2).2.src
          (T.edgeCycleStep slot.1 slot.2).2.dst
          (T.edgeCycleStep slot.1 slot.2).2.src_ne_dst) from rfl, hσ, hs, hd]
  · set i₀ := spinePrevFin slot.2
    have hstep : T.edgeCycleStep slot.1 (spineNextFin i₀) = (σ, d.rev) := by
      rw [spineNextFin_spinePrevFin]; exact Prod.ext hσ (hm.resolve_left hs)
    rw [bdryOuterAnchor_of_step_one T hstep,
      retriDirKey_bdryOuter T (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)]
    exact (bdryOuterDirKey_one_eq T hstep).trans (by rw [hd])

private lemma retriDirKey_spineInt_rep (e : T.Edge) (q : SpineFaceInteriorSide (T.valence e)) :
    T.retriDirKey (T.retriDirRep (.spineInt e q)) = .spineInt e q :=
  retriDirKey_spineIntPt_pos T e 0 q

@[simp]
lemma retriDirKey_retriDirRep (k : RetriDirKey T) :
    T.retriDirKey (T.retriDirRep k) = k := by
  cases k with
  | apexToCenter e side => exact retriDirKey_apexToCenter T e side
  | centerToApex e side =>
    rw [show T.retriDirRep (.centerToApex e side) = ((T.retriDirRep (.apexToCenter e side)).1,
      (T.retriDirRep (.apexToCenter e side)).2.rev) from rfl,
      retriDirKey_rev, retriDirKey_apexToCenter]; rfl
  | apexToRing e side l => exact retriDirKey_apexToRing T e side l
  | ringToApex e side l =>
    rw [show T.retriDirRep (.ringToApex e side l) = ((T.retriDirRep (.apexToRing e side l)).1,
      (T.retriDirRep (.apexToRing e side l)).2.rev) from rfl,
      retriDirKey_rev, retriDirKey_apexToRing]; rfl
  | apexToBdry σ v => exact retriDirKey_apexToBdry T σ v
  | bdryToApex σ v =>
    rw [show T.retriDirRep (.bdryToApex σ v) = ((T.retriDirRep (.apexToBdry σ v)).1,
      (T.retriDirRep (.apexToBdry σ v)).2.rev) from rfl,
      retriDirKey_rev, retriDirKey_apexToBdry]; rfl
  | bdryOuter σ f =>
    exact retriDirKey_bdryOuterAnchor T σ f (faceDirEdge f) (rightHandOutFace_faceDirEdge f)
  | spineInt e q => exact retriDirKey_spineInt_rep T e q

private lemma retriDG_reachable_apex {e : T.Edge} {side : Fin 2}
    {t : SpineFaceTri (T.valence e)} {d : DirectedModelEdge} (hs : d.src = 0) :
    T.retriDG.Reachable (⟨e, side, t⟩, d)
      (T.retriDirRep (T.retriDirKey (⟨e, side, t⟩, d))) := by
  have hd : d.dst ≠ 0 := fun h ↦ d.src_ne_dst (hs.trans h.symm)
  rw [retriDirKey_src_zero T hs hd]
  set s := sideTriVert side (fin4Pred hd)
  have hpt : (⟨e, side, t⟩, d) = apexCornerPt T e side t s :=
    Prod.ext rfl (DirectedModelEdge.ext hs (succ_sideTriVert_of_fin4Pred hd).symm)
  rw [hpt]; dsimp only [apexDirKey]
  cases hv : t.verts s with
  | center =>
    have : NeZero (T.valence e) := ⟨(T.valence_pos e).ne'⟩
    have hnv : ∀ j : Fin (T.valence e),
        (SpineFaceVert.center : SpineFaceVert (T.valence e)) ≠ .bdry j := fun _ h ↦ by cases h
    dsimp only [retriDirRep, apexCenterRep]; split_ifs with hk9
    · exact retriDG_reachable_apexCorner_orbit T e side hnv centerCornerStep
        centerCornerStep_val exists_iterate_centerCornerStep
        ⟨(t, s), hv⟩ ⟨(.bdryTri ⟨0, T.valence_pos e⟩, 0), by simp [hk9]⟩
    · have hm_pos : 0 < spineRingCount (T.valence e) :=
        by linarith [four_le_spineRingCount (Nat.lt_of_not_ge hk9)]
      exact retriDG_reachable_apexCorner_orbit T e side hnv centerCornerStep
        centerCornerStep_val exists_iterate_centerCornerStep
        ⟨(t, s), hv⟩ ⟨(.wheelTri ⟨0, hm_pos⟩, 0), by simp⟩
  | ring l =>
    have hnv : ∀ j, (SpineFaceVert.ring l : SpineFaceVert (T.valence e)) ≠ .bdry j :=
      fun _ h ↦ by cases h
    exact retriDG_reachable_apexCorner_orbit T e side hnv (ringCornerStep l)
      (ringCornerStep_val l) (exists_iterate_ringCornerStep (nine_lt_of_spineRingCount_pos l.pos) l)
      ⟨(t, s), hv⟩ ⟨(.wheelTri l, 1), by simp⟩
  | bdry i =>
    have r1 := retriDG_reachable_apexBdryCorner T e side i t s hv
    set p := T.edgeCycleStep e i; rcases fin2_cases side with rfl | rfl
    · rw [← apexBdryAnchor_of_step_zero T (Prod.eta p)] at r1
      exact r1.trans (retriDG_reachable_apexBdry_same_src T p.1 (dirFromVert_src p.2.src).symm)
    · have hst : T.edgeCycleStep e i = (p.1, p.2.rev.rev) := by rw [DirectedModelEdge.rev_rev]
      rw [← apexBdryAnchor_of_step_one T hst] at r1
      exact r1.trans (retriDG_reachable_apexBdry_same_src T p.1 (dirFromVert_src p.2.dst).symm)

private lemma retriDG_reachable_spineInt_pos (e : T.Edge)
    (q : SpineFaceInteriorSide (T.valence e)) (side : Fin 2) :
    T.retriDG.Reachable
      (spineIntPt T e side q.1.1 (spineNextFin q.1.2) (spinePrevFin q.1.2)
        (spineNextFin_ne_spinePrevFin (by decide) q.1.2))
      (T.retriDirRep (.spineInt e q)) := by
  have h := retriDG_reachable_spineInt_orbit T e q side true
  dsimp only at h; simp only [↓reduceIte] at h; exact h

private lemma retriDG_reachable_spineInt_neg (e : T.Edge)
    (q : SpineFaceInteriorSide (T.valence e)) (side : Fin 2) :
    T.retriDG.Reachable
      (spineIntPt T e side q.1.1 (spinePrevFin q.1.2) (spineNextFin q.1.2)
        (spineNextFin_ne_spinePrevFin (by decide) q.1.2).symm)
      (T.retriDirRep (.spineInt e (interiorSidePartner q))) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = interiorSidePartner p :=
    ⟨interiorSidePartner q, (interiorSidePartner_apply_apply q).symm⟩
  have h := retriDG_reachable_spineInt_orbit T e p side false
  dsimp only at h
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 Bool.false_ne_true)] at h
  rwa [interiorSidePartner_apply_apply]

/-- Every directed model edge `x` of $\mathcal{T}^\ast$ lies in the same `T.retriDG` connected
component as `T.retriDirRep (T.retriDirKey x)`. -/
lemma retriDG_reachable_retriDirRep (x : T.RetriTet × DirectedModelEdge) :
    T.retriDG.Reachable x (T.retriDirRep (T.retriDirKey x)) := by
  rcases x with ⟨⟨e, side, t⟩, d⟩
  by_cases hs : d.src = 0
  · exact retriDG_reachable_apex T hs
  · by_cases hd : d.dst = 0
    · rw [retriDirKey_dst_zero T hd hs, retriDirRep_rev_apexDirKey]
      have hr := retriDG_reachable_rev T
        (retriDG_reachable_apex T (e := e) (side := side) (t := t) (d := d.rev) hd)
      rw [retriDirKey_src_zero T hd hs] at hr
      dsimp only at hr; rw [d.rev_rev] at hr; exact hr
    · by_cases hbo : ∃ i, t = .bdryTri i ∧
          ((d.src = 2 ∧ d.dst = 3) ∨ (d.src = 3 ∧ d.dst = 2))
      · rcases hbo with ⟨i, rfl, h23⟩
        have h23_reach : ∀ side',
            T.retriDG.Reachable (⟨e, side', .bdryTri i⟩, ⟨2, 3, by decide⟩)
              (T.retriDirRep (T.retriDirKey (⟨e, side', .bdryTri i⟩, ⟨2, 3, by decide⟩))) := by
          intro side'
          rw [retriDirKey_bdryOuter T (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)]
          set p := T.edgeCycleStep e i; set f_p := rightHandOutFace p.2.src p.2.dst p.2.src_ne_dst
          rcases fin2_cases side' with rfl | rfl
          · rw [show bdryOuterDirKey T e 0 i (decide ((2 : Fin 4) = 2)) = .bdryOuter p.1 f_p
                from rfl, ← bdryOuterAnchor_of_step_zero T (Prod.eta p)]
            exact retriDG_reachable_bdryOuter_same_face T p.1 f_p rfl
              (rightHandOutFace_faceDirEdge f_p)
          · set d₁ := (p.2.mapPerm (T.gluingPerm (p.1, f_p))).rev
            have hst : T.edgeCycleStep e (spineNextFin i) =
                ((T.faceGluing (p.1, f_p)).1, d₁.rev) := by
              rw [T.edgeCycleStep_spineNextFin, DirectedModelEdge.rev_rev]; rfl
            rw [show decide ((2 : Fin 4) = 2) = true by decide,
              ← bdryOuterAnchor_of_step_one T hst, bdryOuterDirKey_one_eq T hst]
            exact retriDG_reachable_bdryOuter_same_face T _ _ rfl (rightHandOutFace_faceDirEdge _)
        rcases h23 with ⟨hs2, hd3⟩ | ⟨hs3, hd2⟩
        · obtain rfl : d = ⟨2, 3, by decide⟩ := DirectedModelEdge.ext hs2 hd3; exact h23_reach side
        · obtain rfl : d = ⟨3, 2, by decide⟩ := DirectedModelEdge.ext hs3 hd2
          have r1 := retriDG_reachable_of_next T (retriNext_bdryOuter_32 T e side i)
          have hk' : T.retriDirKey (⟨e, 1 - side, .bdryTri i⟩, ⟨2, 3, by decide⟩) =
              T.retriDirKey (⟨e, side, .bdryTri i⟩, ⟨3, 2, by decide⟩) := by
            rw [← retriNext_bdryOuter_32 T e side i, T.retriNext_retriDirKey]
          exact r1.trans (hk' ▸ h23_reach (1 - side))
      · rcases spineIntPt_of_dir T e side t hs hd hbo with ⟨q, hpt | hpt⟩
        · rw [hpt, retriDirKey_spineIntPt_pos]; exact retriDG_reachable_spineInt_pos T e q side
        · rw [hpt, retriDirKey_spineIntPt_neg]; exact retriDG_reachable_spineInt_neg T e q side

/-- Two directed model edges of $\mathcal{T}^\ast$ lie in the same `T.retriDG` connected component
if and only if they have the same `T.retriDirKey`. -/
lemma retriDirKey_reachable {x y : T.RetriTet × DirectedModelEdge}
    (h : T.retriDirKey x = T.retriDirKey y) : T.retriDG.Reachable x y :=
  (T.retriDG_reachable_retriDirRep x).trans (h ▸ (T.retriDG_reachable_retriDirRep y).symm)

/-- Canonical bijection `T.retriDG.ConnectedComponent ≃ T.RetriDirKey` classifying the
directed-edge orbits of $\mathcal{T}^\ast$. -/
noncomputable def retriDGEquiv : T.retriDG.ConnectedComponent ≃ RetriDirKey T where
  toFun := ConnectedComponent.lift T.retriDirKey
    (fun _ _ p _ ↦ T.retriDirKey_of_reachable p.reachable)
  invFun k := T.retriDG.connectedComponentMk (T.retriDirRep k)
  left_inv := ConnectedComponent.ind fun x ↦
    ConnectedComponent.sound (T.retriDG_reachable_retriDirRep x).symm
  right_inv := T.retriDirKey_retriDirRep

@[simp]
lemma retriDGEquiv_mk (x : T.RetriTet × DirectedModelEdge) :
    T.retriDGEquiv (T.retriDG.connectedComponentMk x) = T.retriDirKey x := by rfl

@[simp]
lemma retriDGEquiv_symm_apply (k : RetriDirKey T) :
    T.retriDGEquiv.symm k = T.retriDG.connectedComponentMk (T.retriDirRep k) := by rfl

private lemma retriSlotVertex_src_of_reachable {x y : T.RetriTet × DirectedModelEdge}
    (h : T.retriDG.Reachable x y) :
    T.retriSlotVertex (x.1, x.2.src) = T.retriSlotVertex (y.1, y.2.src) := by
  have step : ∀ z : T.RetriTet × DirectedModelEdge,
      T.retriSlotVertex ((T.retriNext z).1, (T.retriNext z).2.src) =
        T.retriSlotVertex (z.1, z.2.src) := fun z ↦ by
    rw [retriNext_fst, retriNext_snd, DirectedModelEdge.src_mapPerm]
    exact T.retriSlotVertex_faceGluing (z.1, rightHandOutFace z.2.src z.2.dst z.2.src_ne_dst)
      (rightHandOutFace_ne_left _ _ _).symm
  rw [retriDG_def] at h; rcases h with ⟨p⟩; induction p with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    rcases (permOrbitGraph_adj_iff.mp hadj).2 with rfl | rfl
    · exact (step a).symm.trans ih
    · exact (step b).trans ih

/-- Source vertex in `T.RetriVert` of every directed edge in the orbit `k : T.RetriDirKey`. -/
noncomputable def retriDirKeySrc : RetriDirKey T → T.RetriVert
  | .apexToCenter e side => .orig (apexVertex T e side)
  | .centerToApex e _ => .faceCenter e
  | .apexToRing e side _ => .orig (apexVertex T e side)
  | .ringToApex e _ l => .faceRing e l
  | .apexToBdry σ v => .orig (T.vertexQuot (σ, v))
  | .bdryToApex σ _ => .boundary σ
  | .bdryOuter σ _ => .boundary σ
  | .spineInt e q => T.retriSpineVert e (q.1.1.verts (spineNextFin q.1.2))

private lemma retriDirKeySrc_retriDirRep (k : RetriDirKey T) :
    T.retriDirKeySrc k = T.retriSlotVertex ((T.retriDirRep k).1, (T.retriDirRep k).2.src) := by
  cases k with
  | apexToCenter e side =>
    dsimp only [retriDirKeySrc, retriDirRep, apexCenterRep, apexCornerPt]
    split_ifs <;> rw [retriSlotVertex_zero_eq]
  | centerToApex e side =>
    dsimp only [retriDirKeySrc, retriDirRep, apexCenterRep]
    rw [DirectedModelEdge.src_rev]; dsimp only [apexCornerPt]; split_ifs with hk
    · rw [retriSlotVertex_succ, sideTriVert_apply_apply, SpineFaceTri.verts_bdryTri_zero,
        dite_eq_left hk, retriSpineVert_center]
    · rw [retriSlotVertex_succ, sideTriVert_apply_apply, SpineFaceTri.verts_wheelTri_zero,
        retriSpineVert_center]
  | apexToRing e side l =>
    dsimp only [retriDirKeySrc, retriDirRep, apexCornerPt]; rw [retriSlotVertex_zero_eq]
  | ringToApex e side l =>
    dsimp only [retriDirKeySrc,
      retriDirRep]; rw [DirectedModelEdge.src_rev]; dsimp only [apexCornerPt]
    rw [retriSlotVertex_succ, sideTriVert_apply_apply, SpineFaceTri.verts_wheelTri_one,
      retriSpineVert_ring]
  | apexToBdry σ v =>
    dsimp only [retriDirKeySrc, retriDirRep, apexBdryAnchor, apexCornerPt]
    rw [retriSlotVertex_zero_eq]; set slot := T.edgeSlotOf σ (dirFromVert v).toModelEdge
    obtain ⟨hσ, hm⟩ := T.edgeSlotOf_step_dir σ (dirFromVert v); congr 1; split_ifs with hs
    · rw [← apexVertex_edgeCycleStep T (e := slot.1) (i := slot.2) 0, hσ, hs, dirFromVert_src]; rfl
    · rw [← apexVertex_edgeCycleStep T (e := slot.1) (i := slot.2) 1, hσ, hm.resolve_left hs]
      simp [dirFromVert_src]
  | bdryToApex σ v =>
    dsimp only [retriDirKeySrc, retriDirRep, apexBdryAnchor]
    rw [DirectedModelEdge.src_rev]; dsimp only [apexCornerPt]
    rw [retriSlotVertex_succ, sideTriVert_apply_apply, SpineFaceTri.verts_bdryTri_one,
      retriSpineVert_bdry, (T.edgeSlotOf_step_dir σ (dirFromVert v)).1]
  | bdryOuter σ f =>
    dsimp only [retriDirKeySrc, retriDirRep, bdryOuterAnchor]
    have hσ := (T.edgeSlotOf_step_dir σ (faceDirEdge f)).1
    split_ifs <;> dsimp only
    · rw [show (2 : Fin 4) = Fin.succ 1 from rfl, retriSlotVertex_succ, sideTriVert_zero,
        SpineFaceTri.verts_bdryTri_one, retriSpineVert_bdry, hσ]
    · rw [show (2 : Fin 4) = Fin.succ 1 from rfl, retriSlotVertex_succ, sideTriVert_one,
        swap12_1, SpineFaceTri.verts_bdryTri_two, spineNextFin_spinePrevFin,
        retriSpineVert_bdry, hσ]
  | spineInt e q =>
    dsimp only [retriDirKeySrc, retriDirRep, spineIntPt]; rw [retriSlotVertex_succ]
    simp only [sideTriVert_zero]

/-- For every directed model edge `x` of $\mathcal{T}^\ast$, `T.retriDirKeySrc (T.retriDirKey x)`
equals the source vertex `T.retriSlotVertex (x.1, x.2.src)`. -/
lemma retriDirKeySrc_eq (x : T.RetriTet × DirectedModelEdge) :
    T.retriDirKeySrc (T.retriDirKey x) = T.retriSlotVertex (x.1, x.2.src) :=
  (retriDirKeySrc_retriDirRep T (T.retriDirKey x)).trans
    (retriSlotVertex_src_of_reachable T (T.retriDG_reachable_retriDirRep x)).symm

/-- Concrete sum-sigma representation type equivalent to `T.RetriDirKey`. -/
abbrev RetriDirKeyRep (T : Triangulation3D Tet) : Type _ :=
  ((T.Edge × Fin 2) ⊕ (T.Edge × Fin 2)) ⊕
    ((Σ e : T.Edge, Fin 2 × Fin (spineRingCount (T.valence e))) ⊕
     (Σ e : T.Edge, Fin 2 × Fin (spineRingCount (T.valence e)))) ⊕
    ((Tet × Fin 4) ⊕ (Tet × Fin 4) ⊕ (Tet × Fin 4)) ⊕
    (Σ e : T.Edge, SpineFaceInteriorSide (T.valence e))

/-- Explicit equivalence between `T.RetriDirKey` and a concrete sum-sigma type over `T.Edge`,
`Tet`, and `SpineFaceInteriorSide`. -/
def retriDirKeyEquiv : RetriDirKeyRep T ≃ RetriDirKey T where
  toFun
    | .inl (.inl (e, s)) => .apexToCenter e s
    | .inl (.inr (e, s)) => .centerToApex e s
    | .inr (.inl (.inl ⟨e, s, l⟩)) => .apexToRing e s l
    | .inr (.inl (.inr ⟨e, s, l⟩)) => .ringToApex e s l
    | .inr (.inr (.inl (.inl (σ, v)))) => .apexToBdry σ v
    | .inr (.inr (.inl (.inr (.inl (σ, v))))) => .bdryToApex σ v
    | .inr (.inr (.inl (.inr (.inr (σ, f))))) => .bdryOuter σ f
    | .inr (.inr (.inr ⟨e, q⟩)) => .spineInt e q
  invFun
    | .apexToCenter e s => .inl (.inl (e, s))
    | .centerToApex e s => .inl (.inr (e, s))
    | .apexToRing e s l => .inr (.inl (.inl ⟨e, s, l⟩))
    | .ringToApex e s l => .inr (.inl (.inr ⟨e, s, l⟩))
    | .apexToBdry σ v => .inr (.inr (.inl (.inl (σ, v))))
    | .bdryToApex σ v => .inr (.inr (.inl (.inr (.inl (σ, v)))))
    | .bdryOuter σ f => .inr (.inr (.inl (.inr (.inr (σ, f)))))
    | .spineInt e q => .inr (.inr (.inr ⟨e, q⟩))
  left_inv x := by
    rcases x with (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _, _⟩ | ⟨_, _, _⟩) |
      (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;> rfl
  right_inv x := by cases x <;> rfl

noncomputable instance instDecidableEqRetriDirKey : DecidableEq (RetriDirKey T) :=
  Classical.decEq _

noncomputable instance instFintypeRetriDirKey : Fintype (RetriDirKey T) :=
  let _ : Fintype (RetriDirKeyRep T) := Fintype.ofFinite _
  Fintype.ofEquiv (RetriDirKeyRep T) T.retriDirKeyEquiv

end Triangulation3D
end Papers.arxiv_2512_05779
