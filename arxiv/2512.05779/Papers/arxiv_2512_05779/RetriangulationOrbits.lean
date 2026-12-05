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

public import Papers.arxiv_2512_05779.RetriangulationGluing

/-!
# Vertex Orbit Equivalences for the Retriangulation Mesh

This module classifies the connected components of the vertex-identification graph `T.retriVG`
of the retriangulation $\mathcal{T}^\ast$ (`retriangulate.tex`, Section 4, Definition 8) and
constructs the canonical bijection `T.retriVGEquiv : T.retriVG.ConnectedComponent ≃ T.RetriVert`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_05779.Triangulation3D.retriVG`:
  vertex-identification graph of $\mathcal{T}^\ast$ on `T.RetriTet × Fin 4`.
* `Papers.arxiv_2512_05779.Triangulation3D.retriVGEquiv`:
  bijection `T.retriVG.ConnectedComponent ≃ T.RetriVert` identifying vertex orbits with
  original vertices, boundary vertices, inner-ring vertices, and face centers.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_05779

/-- On a 3-element type, any fixed-point-free endofunction generates a single equivalence class. -/
lemma eqvGen_of_ne_of_card_eq_three {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 3) (f : α → α) (hf : ∀ x, f x ≠ x) (a b : α) :
    Relation.EqvGen (fun x y ↦ y = f x) a b := by
  classical
  by_cases hab : a = b
  · exact hab ▸ Relation.EqvGen.refl _
  by_cases hfa : f a = b
  · exact Relation.EqvGen.rel a b hfa.symm
  by_cases hfb : f b = a
  · exact (Relation.EqvGen.rel b a hfb.symm).symm
  have hmem : ({a, b, f a} : Finset α) = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_insert_of_notMem (by simp [hab, (hf a).symm]),
      Finset.card_pair (Ne.symm hfa), hcard])
  have hfb_mem : f b ∈ ({a, b, f a} : Finset α) := hmem.symm ▸ Finset.mem_univ _
  have hfab : f a = f b := by simp only [Finset.mem_insert, Finset.mem_singleton] at hfb_mem; tauto
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel a (f a) rfl)
    (Relation.EqvGen.rel b (f a) hfab).symm

/-- Case split on `Fin 2` into `0` or `1`. -/
lemma fin2_cases (s : Fin 2) : s = 0 ∨ s = 1 := by
  rcases s with ⟨_ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Iterated reachability along a step function `step : α → α` pushed forward by `f : α → β`. -/
lemma reachable_iterate {α β : Type*} {G : SimpleGraph β} (step : α → α) (f : α → β)
    (hstep : ∀ x, G.Reachable (f x) (f (step x))) :
    ∀ n x, G.Reachable (f x) (f ((step^[n]) x))
  | 0, _ => Reachable.rfl
  | n + 1, x => (hstep x).trans (reachable_iterate step f hstep n (step x))

/-- Iterating `spineNextFin` `n - i.1` times from `i : Fin n` lands at `0`. -/
lemma spineNextFin_iterate_zero {n : ℕ} [NeZero n] (i : Fin n) :
    (spineNextFin^[n - i.1]) i = ⟨0, NeZero.pos n⟩ := by
  have h : ∀ m (j : Fin n), ((spineNextFin^[m]) j).1 = (j.1 + m) % n := by
    intro m; induction m with
    | zero => intro j; simp [Nat.mod_eq_of_lt j.2]
    | succ m ih =>
      intro j
      rw [Function.iterate_succ_apply', val_spineNextFin, ih, Nat.mod_add_mod, add_assoc]
  ext; rw [h, show i.1 + (n - i.1) = n by omega, Nat.mod_self]

/-- At a non-boundary spine-face vertex `v`, the side `spineNextFin q.1.2` of any corner `q` is an
interior side. -/
lemma spineFaceCorner_not_isBdry_next {k : ℕ} {v : SpineFaceVert k}
    (hv : ∀ j : Fin k, v ≠ .bdry j) (q : SpineFaceCornerAt v) :
    ¬ IsBdrySide q.1.1 (spineNextFin q.1.2) := by
  intro hb; rw [isBdrySide_def] at hb; rcases hb with ⟨i, ht, hs⟩
  have hq := q.2; rw [ht] at hq
  have h0 : q.1.2 = 2 := by simpa using congrArg spinePrevFin hs
  rw [h0] at hq; simp only [SpineFaceTri.verts_bdryTri_two] at hq; exact hv _ hq.symm

namespace Triangulation3D

variable {Tet : Type*} [Fintype Tet] [DecidableEq Tet] (T : Triangulation3D Tet)

/-- Vertex-identification graph of the retriangulation $\mathcal{T}^\ast$ on
`T.RetriTet × Fin 4`. -/
noncomputable abbrev retriVG :=
  triVertexGraph T.retriFaceGluing T.retriFaceGluing_involutive T.retriGluingPerm
    T.retriGluingPerm_face T.retriGluingPerm_symm

lemma retriSlotVertex_of_reachable {x y : T.RetriTet × Fin 4}
    (h : T.retriVG.Reachable x y) : T.retriSlotVertex x = T.retriSlotVertex y := by
  rcases h with ⟨p⟩; induction p with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    rcases triVertexGraph_adj_iff.mp hadj with ⟨_, f, hfa, h1, h2⟩
    have heq := T.retriSlotVertex_faceGluing (a.1, f) hfa.symm
    rw [h1, h2] at heq; exact heq.symm.trans ih

private lemma retriVG_adj_or_eq (p : T.RetriTet × Fin 4) (x : Fin 4) (hx : x ≠ p.2) :
    T.retriVG.Reachable (p.1, x) ((T.retriFaceGluing p).1, T.retriGluingPerm p x) :=
  if hEq : (p.1, x) = ((T.retriFaceGluing p).1, T.retriGluingPerm p x) then hEq ▸ Reachable.rfl
  else Adj.reachable (triVertexGraph_adj_iff.mpr ⟨hEq, p.2, hx.symm, rfl, rfl⟩)

private lemma retriVG_reachable_slot0_interior (e : T.Edge) (side : Fin 2)
    (t : SpineFaceTri (T.valence e)) (s : Fin 3) (hb : ¬ IsBdrySide t s) :
    T.retriVG.Reachable (⟨e, side, t⟩, 0)
      (⟨e, side, (interiorSidePartner ⟨(t, s), hb⟩).1.1⟩, 0) := by
  have h := T.retriVG_adj_or_eq (⟨e, side, t⟩, Fin.succ (sideTriVert side s)) 0
    (Fin.succ_ne_zero _).symm
  have hb' : ¬ IsBdrySide t (sideTriVert side (sideTriVert side s)) := by
    rw [sideTriVert_apply_apply]; exact hb
  rw [T.retriFaceGluing_succ_interior _ _ _ hb', T.retriGluingPerm_succ_interior _ hb'] at h
  dsimp only at h; rw [faceFrame_interior_zero] at h
  have hsub : (⟨(t, sideTriVert side (sideTriVert side s)), hb'⟩ :
      SpineFaceInteriorSide (T.valence e)) = ⟨(t, s), hb⟩ := Subtype.ext (by simp)
  rwa [hsub] at h

lemma retriVG_reachable_slot0_all (e : T.Edge) (side : Fin 2)
    (t₁ t₂ : SpineFaceTri (T.valence e)) :
    T.retriVG.Reachable (⟨e, side, t₁⟩, 0) (⟨e, side, t₂⟩, 0) := by
  have hbase : ∃ t₀, ∀ t, T.retriVG.Reachable (⟨e, side, t⟩, 0) (⟨e, side, t₀⟩, 0) := by
    by_cases hk : T.valence e ≤ 9
    · have : NeZero (T.valence e) := ⟨(T.valence_pos e).ne'⟩
      refine ⟨.bdryTri 0, fun t ↦ ?_⟩
      cases t with
      | bdryTri i =>
        have hstep : ∀ j, T.retriVG.Reachable (⟨e, side, .bdryTri j⟩, 0)
            (⟨e, side, .bdryTri (spineNextFin j)⟩, 0) := fun j ↦ by
          simpa [interiorSidePartner_val_bdryTri_one_of_le_nine hk] using
            T.retriVG_reachable_slot0_interior e side (.bdryTri j) 1 (by simp)
        simpa [spineNextFin_iterate_zero] using reachable_iterate (G := T.retriVG) spineNextFin
          (fun j ↦ (⟨e, side, .bdryTri j⟩, 0)) hstep (T.valence e - i.1) i
      | transTri l => exact absurd (nine_lt_of_spineRingCount_pos l.pos) (by omega)
      | wheelTri l => exact absurd (nine_lt_of_spineRingCount_pos l.pos) (by omega)
    · have hk9 : 9 < T.valence e := Nat.lt_of_not_ge hk
      have hm4 := four_le_spineRingCount hk9
      have : NeZero (spineRingCount (T.valence e)) := ⟨by omega⟩
      refine ⟨.wheelTri ⟨0, by omega⟩, fun t ↦ ?_⟩
      have hwheel : ∀ l : Fin (spineRingCount (T.valence e)),
          T.retriVG.Reachable (⟨e, side, .wheelTri l⟩, 0)
            (⟨e, side, .wheelTri ⟨0, by omega⟩⟩, 0) := fun l ↦ by
        have hstep : ∀ q, T.retriVG.Reachable (⟨e, side, .wheelTri q⟩, 0)
            (⟨e, side, .wheelTri (spineNextFin q)⟩, 0) := fun q ↦ by
          simpa using T.retriVG_reachable_slot0_interior e side (.wheelTri q) 1 (by simp)
        simpa [spineNextFin_iterate_zero] using reachable_iterate (G := T.retriVG) spineNextFin
          (fun q ↦ (⟨e, side, .wheelTri q⟩, 0)) hstep (spineRingCount (T.valence e) - l.1) l
      cases t with
      | wheelTri l => exact hwheel l
      | transTri l =>
        have h := T.retriVG_reachable_slot0_interior e side (.transTri l) 1 (by simp)
        rw [interiorSidePartner_val_transTri_one] at h; exact h.trans (hwheel l)
      | bdryTri i =>
        let l := spineSectorOf hk9 i; obtain ⟨c₀, hc₀⟩ := exists_iterate_ringCornerStep hk9 l
        have hstep : ∀ x : SpineFaceCornerAt (.ring l), T.retriVG.Reachable (⟨e, side, x.1.1⟩, 0)
            (⟨e, side, (ringCornerStep l x).1.1⟩, 0) := fun x ↦ by
          have hnb := spineFaceCorner_not_isBdry_next (v := .ring l) (fun _ h ↦ by cases h) x
          rw [ringCornerStep_val l x hnb, cornerStepNext_def]
          exact T.retriVG_reachable_slot0_interior e side x.1.1 (spineNextFin x.1.2) hnb
        obtain ⟨r₁, _, hr₁⟩ := hc₀ ⟨(.bdryTri i, 0),
          by simp [SpineFaceTri.verts_bdryTri_zero_of_gt_nine hk9, l]⟩
        obtain ⟨r₂, _, hr₂⟩ := hc₀ ⟨(.wheelTri l, 1), by simp⟩
        have h1 := reachable_iterate (G := T.retriVG) (ringCornerStep l)
          (fun x ↦ (⟨e, side, x.1.1⟩, 0)) hstep r₁ c₀
        have h2 := reachable_iterate (G := T.retriVG) (ringCornerStep l)
          (fun x ↦ (⟨e, side, x.1.1⟩, 0)) hstep r₂ c₀
        rw [hr₁] at h1; rw [hr₂] at h2; exact (h1.symm.trans h2).trans (hwheel l)
  rcases hbase with ⟨t₀, ht₀⟩; exact (ht₀ t₁).trans (ht₀ t₂).symm

private lemma retriVG_adj_slot0_bdryPartner (e : T.Edge) (side : Fin 2) (i : Fin (T.valence e)) :
    T.retriVG.Reachable (⟨e, side, .bdryTri i⟩, 0) (T.retriBdryPartner e side i, 0) := by
  have h := T.retriVG_adj_or_eq (⟨e, side, .bdryTri i⟩, 1) 0 (Fin.succ_ne_zero 0).symm
  rwa [show (1 : Fin 4) = Fin.succ 0 by decide,
    T.retriFaceGluing_succ_bdry _ _ _ (sideTriVert_apply_zero side),
    T.retriGluingPerm_succ_bdry _ (by simp)] at h

private noncomputable def anchorDirEdge (σ : Tet) (d : DirectedModelEdge) : T.RetriTet × Fin 4 :=
  let slot := T.edgeSlotOf σ d.toModelEdge
  (⟨slot.1, if (T.edgeCycleStep slot.1 slot.2).2 = d then 0 else 1, .bdryTri slot.2⟩, 0)

private lemma anchorDirEdge_of_step {e : T.Edge} {side : Fin 2} {i : Fin (T.valence e)}
    {σ : Tet} {d : DirectedModelEdge}
    (hstep : T.edgeCycleStep e i = (σ, if side = 0 then d else d.rev)) :
    T.anchorDirEdge σ d = (⟨e, side, .bdryTri i⟩, 0) := by
  have hm : (T.edgeCycleStep e i).2.toModelEdge = d.toModelEdge := by
    rw [congrArg Prod.snd hstep]; split_ifs <;> simp
  dsimp only [anchorDirEdge]; rw [T.edgeSlotOf_eq_of_step (congrArg Prod.fst hstep) hm]
  congr 1; rw [retriTet_eq_iff]; refine ⟨rfl, ?_, HEq.rfl⟩
  rcases fin2_cases side with rfl | rfl
  · simp [hstep]
  · simp [hstep, DirectedModelEdge.rev_ne d]

private noncomputable def nextAnchorDir (σ : Tet) (d : DirectedModelEdge) : DirectedModelEdge :=
  let slot := T.edgeSlotOf σ d.toModelEdge
  if (T.edgeCycleStep slot.1 slot.2).2 = d then (candDirEdge d 0).rev else candDirEdge d.rev 1

private lemma nextAnchorDir_props (σ : Tet) (d : DirectedModelEdge) :
    (T.nextAnchorDir σ d).src = d.src ∧ (T.nextAnchorDir σ d).dst ≠ d.dst ∧
      T.retriVG.Reachable (T.anchorDirEdge σ d) (T.anchorDirEdge σ (T.nextAnchorDir σ d)) := by
  set slot := T.edgeSlotOf σ d.toModelEdge
  obtain ⟨hσ, hm⟩ := T.edgeSlotOf_step_dir σ d
  set side : Fin 2 := if (T.edgeCycleStep slot.1 slot.2).2 = d then 0 else 1
  have hnext_anc :
      (if side = 0 then (T.nextAnchorDir σ d).rev else T.nextAnchorDir σ d) =
      candDirEdge (T.edgeCycleStep slot.1 slot.2).2 side := by
    dsimp only [nextAnchorDir]
    by_cases hs : (T.edgeCycleStep slot.1 slot.2).2 = d
    · simp [side, slot, hs]
    · simp [side, slot, hm.resolve_left hs, DirectedModelEdge.rev_ne d]
  refine ⟨by dsimp only [nextAnchorDir]; split_ifs <;> simp [candDirEdge_zero, candDirEdge_one],
    ?_, ?_⟩
  · dsimp only [nextAnchorDir]; split_ifs
    · simp only [DirectedModelEdge.dst_rev, candDirEdge_zero]
      exact rightHandInFace_ne_right _ _ _
    · simp only [candDirEdge_one]
      exact rightHandInFace_ne_left _ _ _
  · rcases T.retriBdryPartner_isBdry slot.1 side slot.2 with ⟨e', side', i', heq⟩
    have hadj := T.retriVG_adj_slot0_bdryPartner slot.1 side slot.2; rw [heq] at hadj
    rcases T.retriBdryPartner_step_next_prev slot.1 side slot.2 heq with
      ⟨hside', hstep⟩ | ⟨hside', _, hnext⟩
    · have hanc' : T.edgeCycleStep e' i' =
          (σ, if side' = 0 then T.nextAnchorDir σ d else (T.nextAnchorDir σ d).rev) := by
        rw [hstep, hσ, hside']; refine Prod.ext rfl ?_
        rcases fin2_cases side with hs0 | hs1
        · rw [hs0] at hnext_anc ⊢
          simp only [show (1 - (0 : Fin 2)) ≠ 0 from by decide, ↓reduceIte] at hnext_anc ⊢
          exact hnext_anc.symm
        · rw [hs1] at hnext_anc ⊢
          simp only [show (1 : Fin 2) ≠ 0 from by decide,
            show (1 - (1 : Fin 2)) = 0 from by decide, ↓reduceIte] at hnext_anc ⊢
          exact hnext_anc.symm
      exact hadj.trans (by rw [T.anchorDirEdge_of_step hanc'])
    · have hanc' : T.edgeCycleStep e' (spineNextFin i') =
          (σ, if side' = 0 then T.nextAnchorDir σ d else (T.nextAnchorDir σ d).rev) := by
        rw [hnext, hσ, hside']; refine Prod.ext rfl ?_
        rcases fin2_cases side with hs0 | hs1
        · rw [hs0] at hnext_anc ⊢
          simp only [↓reduceIte] at hnext_anc ⊢
          rw [← hnext_anc, DirectedModelEdge.rev_rev]
        · rw [hs1] at hnext_anc ⊢
          simp only [show (1 : Fin 2) ≠ 0 from by decide, ↓reduceIte] at hnext_anc ⊢
          exact congrArg DirectedModelEdge.rev hnext_anc.symm
      exact hadj.trans ((T.retriVG_reachable_slot0_all e' side' _ _).trans
        (by rw [T.anchorDirEdge_of_step hanc']))

private lemma retriVG_reachable_anchor_same_src (σ : Tet) {d₁ d₂ : DirectedModelEdge}
    (hsrc : d₁.src = d₂.src) :
    T.retriVG.Reachable (T.anchorDirEdge σ d₁) (T.anchorDirEdge σ d₂) := by
  set u := d₁.src; let S := {v : Fin 4 // u ≠ v}
  have hcard : Fintype.card S = 3 :=
    (by decide : ∀ x : Fin 4, Fintype.card {v : Fin 4 // x ≠ v} = 3) u
  let f : S → S := fun v ↦ ⟨(T.nextAnchorDir σ ⟨u, v.1, v.2⟩).dst,
    fun h ↦ (T.nextAnchorDir σ ⟨u, v.1, v.2⟩).src_ne_dst
      ((T.nextAnchorDir_props σ ⟨u, v.1, v.2⟩).1.trans h)⟩
  have hr : ∀ a b : S, Relation.EqvGen (fun x y ↦ y = f x) a b →
      T.retriVG.Reachable (T.anchorDirEdge σ ⟨u, a.1, a.2⟩)
        (T.anchorDirEdge σ ⟨u, b.1, b.2⟩) := fun a b hr ↦ by
    induction hr with
    | rel a b hab =>
      have hst := (T.nextAnchorDir_props σ ⟨u, a.1, a.2⟩).2.2
      rwa [show T.nextAnchorDir σ ⟨u, a.1, a.2⟩ = ⟨u, b.1, b.2⟩ from DirectedModelEdge.ext
        (T.nextAnchorDir_props σ ⟨u, a.1, a.2⟩).1 (congrArg Subtype.val hab).symm] at hst
    | refl _ => exact Reachable.rfl | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hres := hr ⟨d₁.dst, d₁.src_ne_dst⟩ ⟨d₂.dst, hsrc ▸ d₂.src_ne_dst⟩
    (eqvGen_of_ne_of_card_eq_three hcard f
      (fun v h ↦ (T.nextAnchorDir_props σ ⟨u, v.1, v.2⟩).2.1 (congrArg Subtype.val h)) _ _)
  rwa [show (⟨u, d₁.dst, d₁.src_ne_dst⟩ : DirectedModelEdge) = d₁ from rfl,
    show (⟨u, d₂.dst, hsrc ▸ d₂.src_ne_dst⟩ : DirectedModelEdge) = d₂ from
      DirectedModelEdge.ext hsrc rfl] at hres

private lemma retriVG_reachable_anchor_vertexQuot {x y : Tet × Fin 4}
    (h : T.vertexQuot x = T.vertexQuot y) {d₁ d₂ : DirectedModelEdge}
    (hd₁ : d₁.src = x.2) (hd₂ : d₂.src = y.2) :
    T.retriVG.Reachable (T.anchorDirEdge x.1 d₁) (T.anchorDirEdge y.1 d₂) := by
  rcases (ConnectedComponent.exact h : T.vertexGraph.Reachable x y) with ⟨p⟩
  induction p generalizing d₁ with
  | nil => exact T.retriVG_reachable_anchor_same_src _ (hd₁.trans hd₂.symm)
  | @cons a b _ hadj _ ih =>
    rcases triVertexGraph_adj_iff.mp hadj with ⟨_, f, hfa, hσ, hv⟩
    obtain ⟨u, hau, hfu⟩ := exists_rightHandOutFace_eq a.2 f hfa.symm
    let da : DirectedModelEdge := ⟨a.2, u, hau⟩; let π := T.gluingPerm (a.1, f)
    let db : DirectedModelEdge := da.mapPerm π
    have step1 := T.retriVG_reachable_anchor_same_src a.1 hd₁ (d₂ := da)
    have step2 : T.retriVG.Reachable (T.anchorDirEdge a.1 da) (T.anchorDirEdge b.1 db) := by
      set slot := T.edgeSlotOf a.1 da.toModelEdge
      obtain ⟨hσa, hda⟩ := T.edgeSlotOf_step_dir a.1 da
      by_cases hsa : (T.edgeCycleStep slot.1 slot.2).2 = da
      · have hst : T.edgeCycleStep slot.1 slot.2 = (a.1, da) := Prod.ext hσa hsa
        have ha0 := T.anchorDirEdge_of_step (e := slot.1) (side := 0) (i := slot.2) (d := da)
          (Prod.ext hσa (by simp [hsa]))
        have hb0 := T.anchorDirEdge_of_step (e := slot.1) (side := 0) (i := spineNextFin slot.2)
          (d := db) (by
            rw [T.edgeCycleStep_spineNextFin, hst]
            change ((T.faceGluing (a.1, rightHandOutFace da.src da.dst _)).1,
              da.mapPerm (T.gluingPerm (a.1, rightHandOutFace da.src da.dst _))) = (b.1, db)
            have hfu' : rightHandOutFace da.src da.dst da.src_ne_dst = f := hfu
            rw [hfu']; exact Prod.ext hσ rfl)
        rw [ha0, hb0]; exact T.retriVG_reachable_slot0_all slot.1 0 _ _
      · have hdrev := hda.resolve_left hsa
        have hst : T.edgeCycleStep slot.1 slot.2 = (a.1, da.rev) := Prod.ext hσa hdrev
        have ha1 := T.anchorDirEdge_of_step (e := slot.1) (side := 1) (i := slot.2) (d := da)
          (Prod.ext hσa (by simpa using hdrev))
        have hb1 := T.anchorDirEdge_of_step (e := slot.1) (side := 1) (i := spinePrevFin slot.2)
          (d := db) (by
            rw [T.edgeCycleStep_spinePrevFin, hst]
            change ((T.faceGluing (a.1, rightHandInFace da.rev.src da.rev.dst _)).1,
              da.rev.mapPerm (T.gluingPerm (a.1, rightHandInFace da.rev.src da.rev.dst _))) =
              (b.1, db.rev)
            have hfin : rightHandInFace da.rev.src da.rev.dst da.rev.src_ne_dst = f := hfu
            rw [hfin]; exact Prod.ext hσ rfl)
        rw [ha1, hb1]; exact T.retriVG_reachable_slot0_all slot.1 1 _ _
    exact (step1.trans step2).trans
      (ih ((ConnectedComponent.sound hadj.reachable).symm.trans h) (show db.src = b.2 from hv) hd₂)

private lemma retriVG_reachable_face_zero (e : T.Edge) (side : Fin 2)
    (t : SpineFaceTri (T.valence e)) (c : Fin 3) :
    T.retriVG.Reachable (⟨e, side, t⟩, Fin.succ c)
      (⟨e, 0, t⟩, Fin.succ (sideTriVert side c)) := by
  rcases fin2_cases side with rfl | rfl
  · simp only [sideTriVert_zero]; exact Reachable.rfl
  · have h := T.retriVG_adj_or_eq (⟨e, 1, t⟩, 0) (Fin.succ c) (Fin.succ_ne_zero c)
    rw [T.retriFaceGluing_zero, T.retriGluingPerm_zero, swap_two_three_succ] at h
    simpa [sideTriVert_one] using h

private lemma retriVG_reachable_cornerStepNext (e : T.Edge) (t : SpineFaceTri (T.valence e))
    (s : Fin 3) (hnb : ¬ IsBdrySide t (spineNextFin s)) :
    T.retriVG.Reachable (⟨e, 0, t⟩, Fin.succ s)
      (⟨e, 0, (cornerStepNext t s hnb).1⟩, Fin.succ (cornerStepNext t s hnb).2) := by
  have h := T.retriVG_adj_or_eq (⟨e, 0, t⟩, Fin.succ (spineNextFin s)) (Fin.succ s)
    (fun heq ↦ spineNextFin_ne_self (by decide) s (Fin.succ_inj.mp heq).symm)
  have hnb' : ¬ IsBdrySide t (sideTriVert 0 (spineNextFin s)) := by simpa using hnb
  rw [T.retriFaceGluing_succ_interior _ _ _ hnb', T.retriGluingPerm_succ_interior _ hnb'] at h
  dsimp only at h
  have hperm := faceFrame_interior_prev 0 (spineNextFin s)
    (interiorSidePartner ⟨(t, sideTriVert 0 (spineNextFin s)), hnb'⟩).1.2
  simp only [sideTriVert_zero, spinePrevFin_spineNextFin] at hperm h
  have hsub : (⟨(t, sideTriVert 0 (spineNextFin s)), hnb'⟩ : SpineFaceInteriorSide _) =
      ⟨(t, spineNextFin s), hnb⟩ := Subtype.ext (by simp)
  rw [hperm] at h
  simpa only [cornerStepNext_def] using h

private lemma retriVG_reachable_bdryCorner (e : T.Edge) (i : Fin (T.valence e))
    (t : SpineFaceTri (T.valence e)) (s : Fin 3) (hv : t.verts s = .bdry i) :
    T.retriVG.Reachable (⟨e, 0, t⟩, Fin.succ s) (⟨e, 0, .bdryTri i⟩, 2) := by
  have h12 : T.retriVG.Reachable (⟨e, 0, .bdryTri i⟩, 2)
      (⟨e, 0, .bdryTri (spinePrevFin i)⟩, 3) := by
    have hc := (bdryCorner_chain i).2; split_ifs at hc with hk htr
    · have s1 := T.retriVG_reachable_cornerStepNext e (.bdryTri i) 1 (by simp)
      have s2 := T.retriVG_reachable_cornerStepNext e
        (.transTri (spineSectorOf hk (spinePrevFin i))) 1 (by simp)
      rw [hc.1] at s1; rw [hc.2] at s2; exact s1.trans s2
    · have s1 := T.retriVG_reachable_cornerStepNext e (.bdryTri i) 1 (by simp)
      rw [hc] at s1; exact s1
    · have s1 := T.retriVG_reachable_cornerStepNext e (.bdryTri i) 1 (by simp)
      rw [hc] at s1; exact s1
  rcases (bdryCorner_chain i).1 ⟨(t, s), hv⟩ with heq | heq | ⟨hk, htr, heq⟩
  · cases Prod.mk.inj heq |>.1; cases Prod.mk.inj heq |>.2; exact Reachable.rfl
  · cases Prod.mk.inj heq |>.1; cases Prod.mk.inj heq |>.2; exact h12.symm
  · have hc := (bdryCorner_chain i).2
    split_ifs at hc
    have s1 := T.retriVG_reachable_cornerStepNext e (.bdryTri i) 1 (by simp)
    rw [hc.1] at s1
    have hheq : (t, s) = (.transTri (spineSectorOf hk (spinePrevFin i)), 1) := heq
    cases Prod.mk.inj hheq |>.1; cases Prod.mk.inj hheq |>.2; exact s1.symm

private noncomputable def anchorBdryEdge (σ : Tet) (m : ModelEdge) : T.RetriTet × Fin 4 :=
  let slot := T.edgeSlotOf σ m
  (⟨slot.1, 0, .bdryTri slot.2⟩, 2)

private lemma anchorBdryEdge_of_step {e : T.Edge} {i : Fin (T.valence e)} {σ : Tet}
    {m : ModelEdge} (hσ : (T.edgeCycleStep e i).1 = σ)
    (hm : (T.edgeCycleStep e i).2.toModelEdge = m) :
    T.anchorBdryEdge σ m = (⟨e, 0, .bdryTri i⟩, 2) := by
  dsimp only [anchorBdryEdge]; rw [T.edgeSlotOf_eq_of_step hσ hm]

private lemma modelEdge_triangle_conn (w : ModelEdge → Fin 4) (hw : ∀ m, w m ∉ m.1)
    (m₁ m₂ : ModelEdge) :
    Relation.EqvGen (fun a b : ModelEdge ↦
      b.1 = {w a, (modelEdgeToDirected a).src} ∨
      b.1 = {w a, (modelEdgeToDirected a).dst}) m₁ m₂ := by
  let R := Relation.EqvGen (fun a b : ModelEdge ↦
    b.1 = {w a, (modelEdgeToDirected a).src} ∨ b.1 = {w a, (modelEdgeToDirected a).dst})
  have hstep : ∀ m : ModelEdge, ∀ x ∈ m.1, ∃ m' : ModelEdge, m'.1 = {w m, x} ∧ R m m' :=
    fun m x hx ↦ ⟨⟨{w m, x}, Finset.card_pair fun h ↦ hw m (h ▸ hx)⟩, rfl,
      Relation.EqvGen.rel _ _ (by
        rw [← toModelEdge_modelEdgeToDirected m, DirectedModelEdge.mem_toModelEdge_iff] at hx
        rcases hx with rfl | rfl <;> simp)⟩
  let m₀ : ModelEdge := ⟨{0, 1}, by decide⟩; let w₀ := w m₀
  obtain ⟨m0w, hm0w, r0w⟩ := hstep m₀ 0 (by simp [m₀])
  obtain ⟨m1w, hm1w, r1w⟩ := hstep m₀ 1 (by simp [m₀])
  obtain ⟨r, hr⟩ : ∃ r : Fin 4, r ∉ ({0, 1, w₀} : Finset (Fin 4)) := by
    by_contra h; push Not at h
    have hc := Finset.card_le_card (show Finset.univ ⊆ ({0, 1, w₀} : Finset (Fin 4)) from
      fun x _ ↦ h x)
    have h3 : ({0, 1, w₀} : Finset (Fin 4)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    simp at hc; omega
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = w₀ ∨ x = r := fun x ↦ by
    have h01w : w₀ ≠ 0 ∧ w₀ ≠ 1 := by
      have h0 : (0 : Fin 4) ∈ m₀.1 := by simp [m₀]
      have h1 : (1 : Fin 4) ∈ m₀.1 := by simp [m₀]
      exact ⟨fun h ↦ hw m₀ (by simpa [w₀, h] using h0),
        fun h ↦ hw m₀ (by simpa [w₀, h] using h1)⟩
    have hr' : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ w₀ := by
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hr
    have hcard4 : ({0, 1, w₀, r} : Finset (Fin 4)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01w.1.symm, hr'.1.symm]),
        Finset.card_insert_of_notMem (by simp [h01w.2.symm, hr'.2.1.symm]),
        Finset.card_pair hr'.2.2.symm]
    have huniv : ({0, 1, w₀, r} : Finset (Fin 4)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [hcard4])
    have hx : x ∈ ({0, 1, w₀, r} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  have hT : ∀ m : ModelEdge, r ∉ m.1 → R m₀ m := fun m hmr ↦ by
    obtain ⟨a, b, hab, hmab⟩ := Finset.card_eq_two.mp m.2
    have ha : a = 0 ∨ a = 1 ∨ a = w₀ := (hfin4 a).elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inl)
      fun h ↦ h.elim (Or.inr ∘ Or.inr) fun h' ↦ absurd (hmab ▸ h' ▸ by simp) hmr
    have hb : b = 0 ∨ b = 1 ∨ b = w₀ := (hfin4 b).elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inl)
      fun h ↦ h.elim (Or.inr ∘ Or.inr) fun h' ↦ absurd (hmab ▸ h' ▸ by simp) hmr
    have hm_of : ∀ {k : ModelEdge}, m.1 = k.1 → R m₀ k → R m₀ m := fun {k} heq hrk ↦ by
      have hmm : m = k := Subtype.ext heq; rwa [hmm]
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact hm_of hmab (Relation.EqvGen.refl m₀)
    · exact hm_of (by rw [hmab, hm0w]; ext x; simp [w₀, or_comm]) r0w
    · exact hm_of (by rw [hmab]; ext x; simp [m₀, or_comm]) (Relation.EqvGen.refl m₀)
    · exact absurd rfl hab
    · exact hm_of (by rw [hmab, hm1w]; ext x; simp [w₀, or_comm]) r1w
    · exact hm_of (by rw [hmab, hm0w]) r0w
    · exact hm_of (by rw [hmab, hm1w]) r1w
    · exact absurd rfl hab
  have hconn0 : ∀ m : ModelEdge, R m₀ m := fun m ↦ by
    by_cases hmr : r ∈ m.1
    · obtain ⟨t, htm, htr⟩ : ∃ t ∈ m.1, t ≠ r := by
        have hne : (m.1.erase r).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hmr, m.2]; decide)
        exact let ⟨t, ht⟩ := hne; ⟨t, Finset.mem_of_mem_erase ht, (Finset.mem_erase.mp ht).1⟩
      obtain ⟨m', hm', hrm'⟩ := hstep m t htm
      have hrm'_not : r ∉ m'.1 := by
        rw [hm']; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hw m (h ▸ hmr), htr.symm⟩
      exact Relation.EqvGen.trans _ _ _ (hT m' hrm'_not) hrm'.symm
    · exact hT m hmr
  exact Relation.EqvGen.trans _ _ _ (hconn0 m₁).symm (hconn0 m₂)

private lemma retriVG_reachable_anchorBdry (σ : Tet) (m₁ m₂ : ModelEdge) :
    T.retriVG.Reachable (T.anchorBdryEdge σ m₁) (T.anchorBdryEdge σ m₂) := by
  let stepE (m : ModelEdge) (side : Fin 2) : ModelEdge :=
    let slot := T.edgeSlotOf σ m; (candDirEdge (T.edgeCycleStep slot.1 slot.2).2 side).toModelEdge
  let w : ModelEdge → Fin 4 := fun m ↦
    let slot := T.edgeSlotOf σ m; let d₀ := (T.edgeCycleStep slot.1 slot.2).2
    rightHandInFace d₀.src d₀.dst d₀.src_ne_dst
  have hw : ∀ m, w m ∉ m.1 := fun m ↦ by
    set slot := T.edgeSlotOf σ m; set d₀ := (T.edgeCycleStep slot.1 slot.2).2
    change rightHandInFace d₀.src d₀.dst d₀.src_ne_dst ∉ m.1
    rw [← (T.edgeSlotOf_step σ m).2, DirectedModelEdge.mem_toModelEdge_iff]
    rintro (h | h)
    · exact rightHandInFace_ne_left _ _ _ h
    · exact rightHandInFace_ne_right _ _ _ h
  have hadj : ∀ m side, T.retriVG.Reachable (T.anchorBdryEdge σ m)
      (T.anchorBdryEdge σ (stepE m side)) := fun m side ↦ by
    set slot := T.edgeSlotOf σ m; have he_σ := (T.edgeSlotOf_step σ m).1
    have hs0 : T.retriVG.Reachable (⟨slot.1, 0, .bdryTri slot.2⟩, 2)
        (⟨slot.1, side, .bdryTri slot.2⟩, if side = 0 then 2 else 3) := by
      rcases fin2_cases side with rfl | rfl
      · exact Reachable.rfl
      · simpa using (T.retriVG_reachable_face_zero slot.1 1 (.bdryTri slot.2) 2).symm
    have hs1 : T.retriVG.Reachable (⟨slot.1, side, .bdryTri slot.2⟩, if side = 0 then 2 else 3)
        (T.retriBdryPartner slot.1 side slot.2, if side = 0 then 3 else 2) := by
      rcases fin2_cases side with rfl | rfl
      · have h := T.retriVG_adj_or_eq (⟨slot.1, 0, .bdryTri slot.2⟩, 1) 2
          (show (2 : Fin 4) ≠ 1 from by decide)
        rwa [show (1 : Fin 4) = Fin.succ 0 by decide,
          T.retriFaceGluing_succ_bdry _ _ _ (sideTriVert_apply_zero 0),
          T.retriGluingPerm_succ_bdry _
            ((isBdrySide_bdryTri_iff _ _).mpr (sideTriVert_apply_zero 0))] at h
      · have h := T.retriVG_adj_or_eq (⟨slot.1, 1, .bdryTri slot.2⟩, 1) 3
          (show (3 : Fin 4) ≠ 1 from by decide)
        rwa [show (1 : Fin 4) = Fin.succ 0 by decide,
          T.retriFaceGluing_succ_bdry _ _ _ (sideTriVert_apply_zero 1),
          T.retriGluingPerm_succ_bdry _
            ((isBdrySide_bdryTri_iff _ _).mpr (sideTriVert_apply_zero 1))] at h
    rcases T.retriBdryPartner_isBdry slot.1 side slot.2 with ⟨e', side', i', heq⟩
    have hs2 : T.retriVG.Reachable (⟨e', side', .bdryTri i'⟩, if side = 0 then 3 else 2)
        (T.anchorBdryEdge σ (stepE m side)) := by
      rcases T.retriBdryPartner_step_next_prev slot.1 side slot.2 heq with
        ⟨hside', hst⟩ | ⟨hside', _, hnx⟩
      · rw [T.anchorBdryEdge_of_step (e := e') (i := i') (by rw [hst, he_σ]) (by rw [hst])]
        rcases fin2_cases side with rfl | rfl <;> rw [hside']
        · simpa using T.retriVG_reachable_face_zero e' 1 (.bdryTri i') 2
        · exact Reachable.rfl
      · rw [T.anchorBdryEdge_of_step (e := e') (i := spineNextFin i')
          (by rw [hnx, he_σ]) (by rw [hnx, DirectedModelEdge.toModelEdge_rev])]
        have hcor : T.retriVG.Reachable (⟨e', 0, .bdryTri i'⟩, 3)
            (⟨e', 0, .bdryTri (spineNextFin i')⟩, 2) := by
          simpa using
            T.retriVG_reachable_bdryCorner e' (spineNextFin i') (.bdryTri i') 2 (by simp)
        rcases fin2_cases side with rfl | rfl <;> rw [hside']
        · exact hcor
        · have hf0 : T.retriVG.Reachable (⟨e', 1, .bdryTri i'⟩, 2)
              (⟨e', 0, .bdryTri i'⟩, 3) := by
            simpa [sideTriVert_one] using T.retriVG_reachable_face_zero e' 1 (.bdryTri i') 1
          exact hf0.trans hcor
    exact hs0.trans (hs1.trans (heq ▸ hs2))
  have hrel : ∀ a b : ModelEdge,
      (b.1 = {w a, (modelEdgeToDirected a).src} ∨ b.1 = {w a, (modelEdgeToDirected a).dst}) →
      T.retriVG.Reachable (T.anchorBdryEdge σ a) (T.anchorBdryEdge σ b) := fun a b hab ↦ by
    set slot := T.edgeSlotOf σ a
    have hda := DirectedModelEdge.toModelEdge_eq_iff.mp
      ((T.edgeSlotOf_step σ a).2.trans (toModelEdge_modelEdgeToDirected a).symm)
    have hpair : b = stepE a 0 ∨ b = stepE a 1 := by
      rcases hab with hb | hb <;> rcases hda with hc | hc
      · left; apply Subtype.ext; rw [hb]; dsimp only [stepE, w]
        change _ = (candDirEdge (T.edgeCycleStep slot.1 slot.2).2 0).toModelEdge.1
        rw [hc]; ext x; simp [candDirEdge_zero, or_comm]
      · right; apply Subtype.ext; rw [hb]; dsimp only [stepE, w]
        change _ = (candDirEdge (T.edgeCycleStep slot.1 slot.2).2 1).toModelEdge.1
        rw [hc]; ext x; simp [candDirEdge_one, or_comm]
      · right; apply Subtype.ext; rw [hb]; dsimp only [stepE, w]
        change _ = (candDirEdge (T.edgeCycleStep slot.1 slot.2).2 1).toModelEdge.1
        rw [hc]; ext x; simp [candDirEdge_one, or_comm]
      · left; apply Subtype.ext; rw [hb]; dsimp only [stepE, w]
        change _ = (candDirEdge (T.edgeCycleStep slot.1 slot.2).2 0).toModelEdge.1
        rw [hc]; ext x; simp [candDirEdge_zero, or_comm]
    rcases hpair with rfl | rfl <;> exact hadj a _
  induction modelEdge_triangle_conn w hw m₁ m₂ with
  | rel _ _ hr => exact hrel _ _ hr
  | refl _ => exact Reachable.rfl | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private def dirEdgeFrom (v : Fin 4) : DirectedModelEdge :=
  ⟨v, if v = 0 then 1 else 0, by revert v; decide⟩

/-- Canonical representative in `T.RetriTet × Fin 4` for each retriangulation vertex
`v : T.RetriVert`. -/
noncomputable def retriVertRep : T.RetriVert → T.RetriTet × Fin 4
  | .orig a => T.anchorDirEdge a.out.1 (dirEdgeFrom a.out.2)
  | .boundary σ => T.anchorBdryEdge σ ⟨{0, 1}, by decide⟩
  | .faceRing e ℓ => (⟨e, 0, .wheelTri ℓ⟩, 2)
  | .faceCenter e =>
    if hk : T.valence e ≤ 9 then (⟨e, 0, .bdryTri ⟨0, T.valence_pos e⟩⟩, 1)
    else (⟨e, 0, .wheelTri ⟨0, by linarith [four_le_spineRingCount (Nat.lt_of_not_ge hk)]⟩⟩, 1)

private lemma retriSlotVertex_anchorDirEdge (σ : Tet) (d : DirectedModelEdge) :
    T.retriSlotVertex (T.anchorDirEdge σ d) = .orig (T.vertexQuot (σ, d.src)) := by
  dsimp only [anchorDirEdge]; rw [retriSlotVertex_zero]; congr 1
  obtain ⟨hσ, hm⟩ := T.edgeSlotOf_step_dir σ d
  set slot := T.edgeSlotOf σ d.toModelEdge
  by_cases hs : (T.edgeCycleStep slot.1 slot.2).2 = d
  · simp only [hs, ↓reduceIte]
    rw [← T.directedEdgeSrc_edgeCycleStep slot.1 slot.2, hσ, hs]
  · simp only [hs, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    rw [← T.directedEdgeDst_edgeCycleStep slot.1 slot.2, hσ, hm.resolve_left hs]; rfl

@[simp]
lemma retriSlotVertex_retriVertRep (v : T.RetriVert) :
    T.retriSlotVertex (T.retriVertRep v) = v := by
  cases v with
  | orig a =>
    dsimp only [retriVertRep]; rw [T.retriSlotVertex_anchorDirEdge]; congr 1; exact Quot.out_eq a
  | boundary σ =>
    dsimp only [retriVertRep, anchorBdryEdge]
    rw [show (2 : Fin 4) = Fin.succ 1 by decide, retriSlotVertex_succ]
    simp only [sideTriVert_zero, SpineFaceTri.verts_bdryTri_one, retriSpineVert_bdry,
      RetriVert.boundary.injEq]
    exact (T.edgeSlotOf_step σ ⟨{0, 1}, by decide⟩).1
  | faceRing e ℓ =>
    dsimp only [retriVertRep]; rw [show (2 : Fin 4) = Fin.succ 1 by decide, retriSlotVertex_succ]
    simp
  | faceCenter e =>
    dsimp only [retriVertRep]; split_ifs with hk <;>
    · rw [show (1 : Fin 4) = Fin.succ 0 by decide, retriSlotVertex_succ]; simp [hk]

private lemma retriVG_reachable_corner_orbit (e : T.Edge) {v : SpineFaceVert (T.valence e)}
    (hv : ∀ j, v ≠ .bdry j) (step : SpineFaceCornerAt v → SpineFaceCornerAt v)
    (hstep : ∀ q (hnb : ¬ IsBdrySide q.1.1 (spineNextFin q.1.2)),
      (step q).1 = cornerStepNext q.1.1 q.1.2 hnb)
    (horb : ∃ c₀, ∀ x : SpineFaceCornerAt v,
      ∃ r < Fintype.card (SpineFaceCornerAt v), (step^[r]) c₀ = x)
    (q₁ q₂ : SpineFaceCornerAt v) :
    T.retriVG.Reachable (⟨e, 0, q₁.1.1⟩, Fin.succ q₁.1.2)
      (⟨e, 0, q₂.1.1⟩, Fin.succ q₂.1.2) := by
  have h1 : ∀ q : SpineFaceCornerAt v,
      T.retriVG.Reachable (⟨e, 0, q.1.1⟩, Fin.succ q.1.2)
        (⟨e, 0, (step q).1.1⟩, Fin.succ (step q).1.2) := fun q ↦ by
    have hnb := spineFaceCorner_not_isBdry_next hv q
    simpa [← hstep q hnb] using T.retriVG_reachable_cornerStepNext e q.1.1 q.1.2 hnb
  obtain ⟨c₀, hc₀⟩ := horb; obtain ⟨r₁, _, hr₁⟩ := hc₀ q₁; obtain ⟨r₂, _, hr₂⟩ := hc₀ q₂
  let g : SpineFaceCornerAt v → T.RetriTet × Fin 4 := fun q ↦ (⟨e, 0, q.1.1⟩, Fin.succ q.1.2)
  have hr1 := reachable_iterate (G := T.retriVG) step g h1 r₁ c₀
  have hr2 := reachable_iterate (G := T.retriVG) step g h1 r₂ c₀
  rw [hr₁] at hr1; rw [hr₂] at hr2; exact hr1.symm.trans hr2

lemma retriVG_reachable_retriVertRep (x : T.RetriTet × Fin 4) :
    T.retriVG.Reachable x (T.retriVertRep (T.retriSlotVertex x)) := by
  rcases x with ⟨⟨e, side, t⟩, f⟩
  cases f using Fin.cases with
  | zero =>
    rw [retriSlotVertex_zero]
    have : NeZero (T.valence e) := ⟨(T.valence_pos e).ne'⟩
    let p₀ := T.edgeCycleStep e 0; let d₀ := if side = 0 then p₀.2 else p₀.2.rev
    have h0 := T.retriVG_reachable_slot0_all e side t (.bdryTri 0)
    have hanc := T.anchorDirEdge_of_step (e := e) (side := side) (i := 0) (σ := p₀.1) (d := d₀)
      (by rcases fin2_cases side with rfl | rfl <;> simp [d₀, p₀])
    let a := if side = 0 then T.directedEdgeSrc (T.directedEdgeQuot (T.edgeCycleRep e))
      else T.directedEdgeDst (T.directedEdgeQuot (T.edgeCycleRep e))
    have hq : T.vertexQuot (p₀.1, d₀.src) = T.vertexQuot a.out := by
      rw [show T.vertexQuot a.out = a from Quot.out_eq a]
      rcases fin2_cases side with rfl | rfl
      · simp only [d₀, a, ↓reduceIte]; exact T.directedEdgeSrc_edgeCycleStep e 0
      · simp only [d₀, a, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, DirectedModelEdge.src_rev]
        exact T.directedEdgeDst_edgeCycleStep e 0
    exact (hanc ▸ h0).trans (T.retriVG_reachable_anchor_vertexQuot hq rfl rfl)
  | succ c =>
    have hf0 := T.retriVG_reachable_face_zero e side t c; rw [retriSlotVertex_succ]
    cases hv : t.verts (sideTriVert side c) with
    | center =>
      simp only [retriSpineVert_center, retriVertRep]
      have : NeZero (T.valence e) := ⟨(T.valence_pos e).ne'⟩
      have hnv : ∀ j : Fin (T.valence e),
          (SpineFaceVert.center : SpineFaceVert (T.valence e)) ≠ .bdry j := fun _ h ↦ by cases h
      by_cases hk : T.valence e ≤ 9
      · simp only [hk, ↓reduceDIte]
        exact hf0.trans (T.retriVG_reachable_corner_orbit e hnv centerCornerStep
          (fun q hnb ↦ centerCornerStep_val q hnb) exists_iterate_centerCornerStep
          ⟨(t, sideTriVert side c), hv⟩ ⟨(.bdryTri ⟨0, T.valence_pos e⟩, 0), by simp [hk]⟩)
      · have hm_pos : 0 < spineRingCount (T.valence e) :=
          by linarith [four_le_spineRingCount (Nat.lt_of_not_ge hk)]
        simp only [hk, ↓reduceDIte]
        exact hf0.trans (T.retriVG_reachable_corner_orbit e hnv centerCornerStep
          (fun q hnb ↦ centerCornerStep_val q hnb) exists_iterate_centerCornerStep
          ⟨(t, sideTriVert side c), hv⟩ ⟨(.wheelTri ⟨0, hm_pos⟩, 0), by simp⟩)
    | ring ℓ =>
      simp only [retriSpineVert_ring, retriVertRep]
      have hnv : ∀ j, (SpineFaceVert.ring ℓ : SpineFaceVert (T.valence e)) ≠ .bdry j :=
        fun _ h ↦ by cases h
      exact hf0.trans (T.retriVG_reachable_corner_orbit e hnv (ringCornerStep ℓ)
        (fun q hnb ↦ ringCornerStep_val ℓ q hnb)
        (exists_iterate_ringCornerStep (nine_lt_of_spineRingCount_pos ℓ.pos) ℓ)
        ⟨(t, sideTriVert side c), hv⟩ ⟨(.wheelTri ℓ, 1), by simp⟩)
    | bdry i =>
      simp only [retriSpineVert_bdry, retriVertRep]
      have ha := hf0.trans (T.retriVG_reachable_bdryCorner e i t (sideTriVert side c) hv)
      rw [← T.anchorBdryEdge_of_step rfl rfl] at ha
      exact ha.trans (T.retriVG_reachable_anchorBdry _ _ _)

lemma retriSlotVertex_reachable {x y : T.RetriTet × Fin 4}
    (h : T.retriSlotVertex x = T.retriSlotVertex y) : T.retriVG.Reachable x y :=
  (T.retriVG_reachable_retriVertRep x).trans (h ▸ (T.retriVG_reachable_retriVertRep y).symm)

/-- Canonical bijection `T.retriVG.ConnectedComponent ≃ T.RetriVert`. -/
noncomputable def retriVGEquiv : T.retriVG.ConnectedComponent ≃ T.RetriVert where
  toFun := ConnectedComponent.lift T.retriSlotVertex
    (fun _ _ p _ ↦ T.retriSlotVertex_of_reachable p.reachable)
  invFun v := T.retriVG.connectedComponentMk (T.retriVertRep v)
  left_inv := ConnectedComponent.ind fun x ↦
    ConnectedComponent.sound (T.retriVG_reachable_retriVertRep x).symm
  right_inv := T.retriSlotVertex_retriVertRep

@[simp]
lemma retriVGEquiv_mk (x : T.RetriTet × Fin 4) :
    T.retriVGEquiv (T.retriVG.connectedComponentMk x) = T.retriSlotVertex x := by rfl

@[simp]
lemma retriVGEquiv_symm_apply (v : T.RetriVert) :
    T.retriVGEquiv.symm v = T.retriVG.connectedComponentMk (T.retriVertRep v) := by rfl

end Triangulation3D
end Papers.arxiv_2512_05779
