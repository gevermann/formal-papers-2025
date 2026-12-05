module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20771.StretchDisplayFwd

import Mathlib.Tactic.Linarith

/-!
# Display Preservation Under Network Stretching (Lemmas 11 and 7)

This module establishes the main display-invariance theorems for stretched networks:
* **Lemma 11 (`lem:strfdiffoutfd`, `main.tex:1434-1486`)**: For any network `N`, stretched network
  `N_str` (`IsStretched N_str N`), and tree `T`, `N_str` firmly displays `T` if and only if some
  binary out-resolution of `N` firmly displays `T`
  (`firmlyDisplays_stretch_iff_exists_binaryOutResolution`).
* **Lemma 7 (`lem:strsd`, `main.tex:1051-1053, 1488-1511`)**: For any network `N`, stretched
  network `N_str` (`IsStretched N_str N`), and tree `T`, `N` softly displays `T` if and only if
  `N_str` softly displays `T` (`softlyDisplays_iff_of_isStretched`,
  `softlyDisplays_iff_stretchNetwork`).
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

variable {V : Type*} [DecidableEq V]

/-! ### Pulling Back Out-Splits at a Specific Vertex -/

/-- Pull back a single `IsOutSplitStepAt v` across a leaf-respecting isomorphism fixing `v`. -/
private theorem IsLeafRespectingIso.pullback_outSplitStepAt [Infinite V]
    {D₁ D₂ D₂' : FinDigraph V} {ι : V → V} {v : V}
    (hι : IsLeafRespectingIso D₁ D₂ ι) (hv₁ : v ∈ D₁.verts) (hιv : ι v = v)
    (hs : IsOutSplitStepAt v D₂ D₂') :
    ∃ (D₁' : FinDigraph V) (ι' : V → V),
      IsOutSplitStepAt v D₁ D₁' ∧ IsLeafRespectingIso D₁' D₂' ι' ∧ ι' v = v ∧
      ∀ x ∈ D₁.verts, ι' x = ι x := by
  obtain ⟨D₁', ι', hstep1, hι', hagree⟩ := hι.pullback_outSplitStep hs.toStep
  obtain ⟨v₁, u₁, w₁, x₁, hv₁', hd₁, hvu₁, hvw₁, huw₁, hx₁, hv₁eq, ha₁eq⟩ := hstep1
  obtain ⟨u₂, w₂, x₂, hv₂, hd₂, hvu₂, hvw₂, huw₂, hx₂, hv₂eq, ha₂eq⟩ := hs
  have hpres1 := IsOutSplitStep.preserves hv₁' hd₁ hvu₁ hvw₁ huw₁ hx₁ hv₁eq ha₁eq
  have hpres2 := IsOutSplitStep.preserves hv₂ hd₂ hvu₂ hvw₂ huw₂ hx₂ hv₂eq ha₂eq
  have hv₁_eq : v₁ = v := by
    by_contra hne
    have hιv₁_ne : ι v₁ ≠ v := fun h => hne (hι.injOn hv₁' hv₁ (h.trans hιv.symm))
    have hdeg_D₁' : D₂'.outDeg (ι' v₁) = D₁'.outDeg v₁ :=
      hι'.outDeg_eq (hv₁eq ▸ Finset.mem_insert_of_mem hv₁')
    rw [hagree v₁ hv₁'] at hdeg_D₁'
    have hdeg_D₂' : D₂'.outDeg (ι v₁) = D₂.outDeg (ι v₁) :=
      (hpres2.2.2.2.2.1 (ι v₁) (hι.mapsTo v₁ hv₁') hιv₁_ne).2
    have hdeg_D₁ : D₂.outDeg (ι v₁) = D₁.outDeg v₁ := hι.outDeg_eq hv₁'
    omega
  subst v₁
  exact ⟨D₁', ι', ⟨u₁, w₁, x₁, hv₁', hd₁, hvu₁, hvw₁, huw₁, hx₁, hv₁eq, ha₁eq⟩,
    hι', (hagree v hv₁).trans hιv, hagree⟩

/-- Pull back a sequence of `IsOutSplitStepAt v` steps across a leaf-respecting isomorphism fixing
`v`. -/
private theorem IsLeafRespectingIso.pullback_outSplitsAt [Infinite V]
    {D₁ D₂ M₂ : FinDigraph V} {ι : V → V} {v : V}
    (hι : IsLeafRespectingIso D₁ D₂ ι) (hv₁ : v ∈ D₁.verts) (hιv : ι v = v)
    (hsteps : Relation.ReflTransGen (IsOutSplitStepAt v) D₂ M₂) :
    ∃ (M₁ : FinDigraph V) (ι' : V → V),
      Relation.ReflTransGen (IsOutSplitStepAt v) D₁ M₁ ∧
      IsLeafRespectingIso M₁ M₂ ι' ∧ ι' v = v := by
  induction hsteps with
  | refl => exact ⟨D₁, ι, .refl, hι, hιv⟩
  | tail hprev hstep ih =>
    obtain ⟨M₁, ι₁, hst₁, hι₁, hι₁v⟩ := ih
    have hvM₁ : v ∈ M₁.verts := by
      clear hstep hι₁ hι₁v hprev
      induction hst₁ with
      | refl => exact hv₁
      | tail _ hs' ih' =>
        obtain ⟨_, _, _, _, _, _, _, _, _, hmv, _⟩ := hs'
        exact hmv ▸ Finset.mem_insert_of_mem ih'
    obtain ⟨M₁', ι₂, hs₁, hι₂, hι₂v, _⟩ := hι₁.pullback_outSplitStepAt hvM₁ hι₁v hstep
    exact ⟨M₁', ι₂, hst₁.tail hs₁, hι₂, hι₂v⟩

/-! ### Lemma 11 (`lem:strfdiffoutfd`): Stretched Firm Display = Binary Out-Resolution Display -/

/-- Single-step induction helper for Lemma 11: stretching one vertex `hs : StretchStep P P'`
preserves the existence of a binary out-resolution firmly displaying `T`. -/
private theorem exists_binaryOutResolution_firmlyDisplays_iff_of_stretchStep [Infinite V]
    {P P' T : FinDigraph V} (hP : P.IsNetwork) (hs : StretchStep P P') (hT : T.IsTree) :
    (∃ M' : FinDigraph V, IsBinaryOutResolution M' P' ∧ FirmlyDisplays M' T) ↔
    (∃ M : FinDigraph V, IsBinaryOutResolution M P ∧ FirmlyDisplays M T) := by
  have houtSplits_net : ∀ {A B : FinDigraph V}, A.IsNetwork →
      Relation.ReflTransGen IsOutSplitStep A B → B.IsNetwork := by
    intro A B hA h
    induction h with
    | refl => exact hA
    | tail _ hstep ih => exact (hstep.isNetwork ih).1
  have houtSplits_ne_lift : ∀ {v : V} {A B : FinDigraph V},
      Relation.ReflTransGen (fun X Y => ∃ w ≠ v, IsOutSplitStepAt w X Y) A B →
      Relation.ReflTransGen IsOutSplitStep A B := by
    intro v A B h
    induction h with
    | refl => exact .refl
    | tail _ hst ih => obtain ⟨_, _, ho⟩ := hst; exact ih.tail ho.toStep
  have houtSplitsAt_lift : ∀ {v : V} {A B : FinDigraph V},
      Relation.ReflTransGen (IsOutSplitStepAt v) A B →
      Relation.ReflTransGen IsOutSplitStep A B := by
    intro v A B h
    induction h with
    | refl => exact .refl
    | tail _ ho ih => exact ih.tail ho.toStep
  constructor
  · -- `→`: pull back `IsBinaryOutResolution M' P'` across `hs` via `stretchStep_outSplits_bwd`.
    rintro ⟨M', hM'res, hM'fd⟩
    obtain ⟨Q, hPQ, hsQ, _⟩ := stretchStep_outSplits_bwd hs hM'res.steps
    have hQ_net : Q.IsNetwork := houtSplits_net hP (houtSplits_ne_lift hPQ)
    obtain ⟨M, hQM, hMv, hMfd⟩ :=
      exists_outSplitsAt_firmlyDisplays_of_stretchStep hQ_net hsQ hT hM'fd
    have hPM : Relation.ReflTransGen IsOutSplitStep P M :=
      (houtSplits_ne_lift hPQ).trans (houtSplitsAt_lift hQM)
    have hQ_other_le : ∀ z ∈ Q.verts, z ≠ hsQ.v → Q.outDeg z ≤ 2 := by
      intro z hz hzv
      have hpres := hsQ.preserves
      have hzM' : z ∈ M'.verts := by
        have h := congrArg FinDigraph.verts hsQ.eq; rw [stretchVertexWith_verts] at h
        rw [h]; exact Finset.mem_union_left _ hz
      rw [← (hpres.2.2.1 z hz hzv).2]
      exact (outDeg_le_maxOutDeg hzM').trans hM'res.maxOutDeg_le
    have hM_other_le : ∀ z ∈ M.verts, z ≠ hsQ.v → M.outDeg z ≤ 2 := by
      clear hMfd hMv hPM hPQ hP
      induction hQM with
      | refl => exact hQ_other_le
      | tail _ hstep ih =>
        obtain ⟨u, w, x, hv', hd', hvu, hvw, huw, hx', hvv', haa'⟩ := hstep
        have hpres := IsOutSplitStep.preserves hv' hd' hvu hvw huw hx' hvv' haa'
        intro z hz hzv
        rcases Finset.mem_insert.mp (hvv' ▸ hz) with rfl | hz1
        · rw [hpres.2.1]
        · rw [(hpres.2.2.2.2.1 z hz1 hzv).2]; exact ih z hz1 hzv
    have hM_maxOut : M.maxOutDeg ≤ 2 := by
      refine Finset.sup_le fun z hz => ?_
      by_cases hzv : z = hsQ.v
      · rw [hzv, hMv]
      · exact hM_other_le z hz hzv
    exact ⟨M, ⟨hPM, hM_maxOut⟩, hMfd⟩
  · -- `←`: reorder `IsBinaryOutResolution M P` so splits at `hs.v` come last, then push forward!
    rintro ⟨M, hMres, hMfd⟩
    obtain ⟨Q, hPQ, hQM⟩ := reorder_outSplits_last hs.v hMres.steps
    have hQ_degv_ge3 : 3 ≤ Q.outDeg hs.v ∧ hs.v ∈ Q.verts := by
      have hdP : 3 ≤ P.outDeg hs.v := by
        have hcard : (P.outNeighbors hs.v).card = hs.d := by
          have hEq : P.outNeighbors hs.v = Finset.univ.image hs.child := by
            ext z; simp [hs.child_range]
          rw [hEq, Finset.card_image_of_injective _ hs.child_inj, Finset.card_fin]
        have := hs.hd; rw [outDeg, hcard]; omega
      clear hQM hMfd hMres
      induction hPQ with
      | refl => exact ⟨hdP, hs.hv⟩
      | tail _ hstep ih =>
        obtain ⟨w, hwv, u, y, x, hw1, hd1, hwu, hwy, huy, hx1, hvv1, haa1⟩ := hstep
        have hpres := IsOutSplitStep.preserves hw1 hd1 hwu hwy huy hx1 hvv1 haa1
        exact ⟨(hpres.2.2.2.2.1 hs.v ih.2 hwv.symm).2 ▸ ih.1,
          hvv1 ▸ Finset.mem_insert_of_mem ih.2⟩
    have hM_degv_ge2 : 2 ≤ M.outDeg hs.v ∧ hs.v ∈ M.verts := by
      have haux : ∀ {A B : FinDigraph V}, Relation.ReflTransGen (IsOutSplitStepAt hs.v) A B →
          2 ≤ A.outDeg hs.v → hs.v ∈ A.verts → 2 ≤ B.outDeg hs.v ∧ hs.v ∈ B.verts := by
        intro A B h
        induction h with
        | refl => intro h1 h2; exact ⟨h1, h2⟩
        | tail _ hstep ih =>
          intro h1 h2
          obtain ⟨u, w, x, hv', hd', hvu, hvw, huw, hx', hvv', haa'⟩ := hstep
          have hpres := IsOutSplitStep.preserves hv' hd' hvu hvw huw hx' hvv' haa'
          have := hpres.2.2.2.1
          exact ⟨by omega, hvv' ▸ Finset.mem_insert_of_mem (ih h1 h2).2⟩
      exact haux hQM (by omega) hQ_degv_ge3.2
    have hM_degv : M.outDeg hs.v = 2 := by
      have hle := (outDeg_le_maxOutDeg hM_degv_ge2.2).trans hMres.maxOutDeg_le
      omega
    obtain ⟨Q_iso, Q', ι, hι, hιv, hP'Q', hsQ, hvQ⟩ := stretchStep_outSplits_fwd hs hPQ
    obtain ⟨M_iso, ιM, hQ_iso_M, hιM, hιMv⟩ :=
      hι.pullback_outSplitsAt (hvQ ▸ hsQ.hv) hιv hQM
    have hQ_net : Q.IsNetwork := houtSplits_net hP (houtSplits_ne_lift hPQ)
    have hQ_iso_net : Q_iso.IsNetwork := by
      have hQ_dag : Q_iso.IsDAG := by
        refine ⟨⟨hs.v, hvQ ▸ hsQ.hv⟩, fun x hx => ?_⟩
        have hlift : ∀ {a b}, Relation.TransGen Q_iso.toDigraph.Adj a b →
            Relation.TransGen Q.toDigraph.Adj (ι a) (ι b) := by
          intro a b hab
          induction hab with
          | single h =>
            exact Relation.TransGen.single
              ((hι.map_arc_iff _ (Q_iso.fst_mem_verts h) _ (Q_iso.snd_mem_verts h)).mpr h)
          | tail _ h2 ih =>
            exact ih.tail
              ((hι.map_arc_iff _ (Q_iso.fst_mem_verts h2) _ (Q_iso.snd_mem_verts h2)).mpr h2)
        exact hQ_net.isDAG.acyclic (ι x) (hlift hx)
      obtain ⟨r_iso, hr_iso, hιr⟩ := hι.surjOn (Q.root_mem_verts hQ_net.isRooted)
      have hQ_rooted : Q_iso.IsRooted := by
        refine ⟨r_iso, ⟨hr_iso, by rw [← hι.inDeg_eq hr_iso, hιr]; exact Q.inDeg_root _⟩,
          fun r' ⟨hr', hrin'⟩ => ?_⟩
        rw [← hι.inDeg_eq hr'] at hrin'
        have hEq := Q.eq_root_of_isRoot hQ_net.isRooted ⟨hι.mapsTo r' hr', hrin'⟩
        exact hι.injOn hr' hr_iso (hEq.trans hιr.symm)
      have hr_eq : Q_iso.root hQ_rooted = r_iso :=
        (Q_iso.eq_root_of_isRoot hQ_rooted ⟨hr_iso, by
          rw [← hι.inDeg_eq hr_iso, hιr]; exact Q.inDeg_root _⟩).symm
      refine ⟨hQ_dag, hQ_rooted, ?_, ?_⟩
      · rw [hr_eq, ← hι.outDeg_eq hr_iso, hιr]; exact hQ_net.root_outDeg
      · intro z hz hzr
        rw [← hι.inDeg_eq hz, ← hι.outDeg_eq hz]
        have hιz_ner : ι z ≠ Q.root hQ_net.isRooted := fun h =>
          hzr (hr_eq.symm ▸ hι.injOn hz hr_iso (h.trans hιr.symm))
        exact hQ_net.nonroot_deg (ι z) (hι.mapsTo z hz) hιz_ner
    have hvM_iso : hs.v ∈ M_iso.verts := by
      clear hιM hιMv hM_degv hQ_iso_net hP'Q' hι hιv
      induction hQ_iso_M with
      | refl => exact hvQ ▸ hsQ.hv
      | tail _ hs' ih =>
        obtain ⟨_, _, _, _, _, _, _, _, _, hmv, _⟩ := hs'
        exact hmv ▸ Finset.mem_insert_of_mem ih
    have hM_iso_degv : M_iso.outDeg hsQ.v = 2 := by
      rw [hvQ, ← hιM.outDeg_eq hvM_iso, hιMv, hM_degv]
    have hM_iso_fd : FirmlyDisplays M_iso T := hιM.firmlyDisplays_iff.mpr hMfd
    have hQ'_fd : FirmlyDisplays Q' T :=
      firmlyDisplays_stretchStep_of_outSplitsAt hQ_iso_net hsQ hT (hvQ.symm ▸ hQ_iso_M)
        hM_iso_degv hM_iso_fd
    -- Verify `Q'.maxOutDeg ≤ 2`.
    have hQ_other_le : ∀ z ∈ Q.verts, z ≠ hs.v → Q.outDeg z ≤ 2 := by
      intro z hz hzv
      have hpres_deg : ∀ {A B : FinDigraph V}, Relation.ReflTransGen (IsOutSplitStepAt hs.v) A B →
          ∀ y ∈ A.verts, y ≠ hs.v → y ∈ B.verts ∧ B.outDeg y = A.outDeg y := by
        intro A B h
        induction h with
        | refl => intro y hy _; exact ⟨hy, rfl⟩
        | tail _ hst ih =>
          intro y hy hyv
          obtain ⟨hy1, hdeg1⟩ := ih y hy hyv
          obtain ⟨u, w, x, hv', hd', hvu, hvw, huw, hx', hvv', haa'⟩ := hst
          have hpres := IsOutSplitStep.preserves hv' hd' hvu hvw huw hx' hvv' haa'
          exact ⟨hvv' ▸ Finset.mem_insert_of_mem hy1,
            (hpres.2.2.2.2.1 y hy1 hyv).2.trans hdeg1⟩
      obtain ⟨hzM, hdegM⟩ := hpres_deg hQM z hz hzv
      rw [← hdegM]
      exact (outDeg_le_maxOutDeg hzM).trans hMres.maxOutDeg_le
    have hQ'_maxOut : Q'.maxOutDeg ≤ 2 := by
      have hpres := hsQ.preserves
      have hQ'v : Q'.verts = Q_iso.verts ∪ ((gadgetVertList hsQ.d).map hsQ.alloc).toFinset := by
        have h := congrArg FinDigraph.verts hsQ.eq; rwa [stretchVertexWith_verts] at h
      refine Finset.sup_le fun z hz => ?_
      rw [hQ'v, Finset.mem_union] at hz
      rcases hz with hzQ | hzG
      · by_cases hzv : z = hsQ.v
        · rw [hzv, hpres.1]
        · rw [(hpres.2.2.1 z hzQ hzv).2, ← hι.outDeg_eq hzQ]
          have hιz_nev : ι z ≠ hs.v := fun h =>
            hzv (hvQ.symm ▸ hι.injOn hzQ (hvQ ▸ hsQ.hv) (h.trans hιv.symm))
          exact hQ_other_le (ι z) (hι.mapsTo z hzQ) hιz_nev
      · simp only [List.mem_toFinset, List.mem_map] at hzG
        obtain ⟨g, hg, rfl⟩ := hzG
        rcases hpres.2.2.2.1 g ((mem_gadgetVertList_iff hsQ.hd).mp hg) with ⟨_, ho⟩ | ⟨_, ho⟩ <;>
          omega
    exact ⟨Q', ⟨hP'Q', hQ'_maxOut⟩, hQ'_fd⟩

/-- **Lemma 11 (`lem:strfdiffoutfd`, `main.tex:1434-1486`)**: For any network `N`, stretched network
`N_str` (`IsStretched N_str N`), and tree `T`, `N_str` firmly displays `T` if and only if there is
a binary out-resolution of `N` that firmly displays `T`. -/
theorem firmlyDisplays_stretch_iff_exists_binaryOutResolution [Infinite V]
    {N N_str T : FinDigraph V} (hN : N.IsNetwork) (hstr : IsStretched N_str N) (hT : T.IsTree) :
    FirmlyDisplays N_str T ↔
      ∃ M : FinDigraph V, IsBinaryOutResolution M N ∧ FirmlyDisplays M T := by
  have hsteps_iff : ∀ {A B : FinDigraph V}, A.IsNetwork →
      Relation.ReflTransGen IsStretchStep A B →
      ((∃ M' : FinDigraph V, IsBinaryOutResolution M' B ∧ FirmlyDisplays M' T) ↔
       (∃ M : FinDigraph V, IsBinaryOutResolution M A ∧ FirmlyDisplays M T)) := by
    intro A B hA h
    induction h with
    | refl => exact Iff.rfl
    | @tail P P' h1 hstep_ne ih =>
      have hP_net : P.IsNetwork := by
        clear ih hstep_ne
        induction h1 with
        | refl => exact hA
        | tail _ hs_ne ih' => exact (hs_ne.isNetwork ih').1
      obtain ⟨hs⟩ := hstep_ne
      exact (exists_binaryOutResolution_firmlyDisplays_iff_of_stretchStep hP_net hs hT).trans ih
  have hN_str_iff :
      FirmlyDisplays N_str T ↔
        ∃ M' : FinDigraph V, IsBinaryOutResolution M' N_str ∧ FirmlyDisplays M' T := by
    constructor
    · intro hfd; exact ⟨N_str, ⟨.refl, hstr.maxOutDeg_le⟩, hfd⟩
    · rintro ⟨M', hM'res, hfd⟩
      have hEq : M' = N_str := by
        cases hM'res.steps using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head hstep _ _ =>
          obtain ⟨v, _, _, _, hv, hd, _⟩ := hstep
          have := (outDeg_le_maxOutDeg hv).trans hstr.maxOutDeg_le
          omega
      rwa [← hEq]
  exact hN_str_iff.trans (hsteps_iff hN hstr.steps)

/-! ### Lemma 7 (`lem:strsd`): Stretching Preserves Soft Display -/

/-- **Lemma 7 (`lem:strsd`, `main.tex:1051-1053, 1488-1511`)**: For any network `N`, stretched
network `N_str` (`IsStretched N_str N`), and tree `T`, `N` softly displays `T` if and only if
`N_str` softly displays `T`. -/
theorem softlyDisplays_iff_of_isStretched [Infinite V] {N N_str T : FinDigraph V}
    (hN : N.IsNetwork) (hstr : IsStretched N_str N) (hT : T.IsTree) :
    SoftlyDisplays N T ↔ SoftlyDisplays N_str T := by
  obtain ⟨hN_str_net, _, hN_str_maxOut⟩ := hstr.isNetwork hN
  constructor
  · -- `→`: `N` softly displays `T` → `N_str` softly displays `T`.
    rintro ⟨N'', T', ⟨N_in, hN_in, hN''_out⟩, hTres, hfd⟩
    obtain ⟨hT'_tree, _, _⟩ := hTres.isTree hT
    obtain ⟨N_in', K, ι, hN_in', hι, hK_in, hK_str⟩ := exists_common_stretch_inRes hN hstr hN_in
    obtain ⟨hN_in'_net, _, _⟩ := hN_in'.isNetwork hN
    obtain ⟨N''_iso, ι', hN''_iso_out, hι'⟩ := hι.pullback_binaryOutResolution hN''_out
    have hfd_iso : FirmlyDisplays N''_iso T' := hι'.firmlyDisplays_iff.mpr hfd
    have hK_fd : FirmlyDisplays K T' :=
      (firmlyDisplays_stretch_iff_exists_binaryOutResolution hN_in'_net hK_str hT'_tree).mpr
        ⟨N''_iso, hN''_iso_out, hfd_iso⟩
    exact ⟨K, T', ⟨K, hK_in, ⟨.refl, hK_str.maxOutDeg_le⟩⟩, hTres, hK_fd⟩
  · -- `←`: `N_str` softly displays `T` → `N` softly displays `T`.
    intro hsd
    obtain ⟨N_in, hN_in⟩ := exists_binaryInResolution N
    obtain ⟨N_in', K, _, hN_in', _, hK_in, hK_str⟩ := exists_common_stretch_inRes hN hstr hN_in
    obtain ⟨hN_in'_net, _, _⟩ := hN_in'.isNetwork hN
    have hK_sd : SoftlyDisplays K T :=
      (softlyDisplays_iff_of_binaryInResolution hN_str_net hN_str_maxOut hT hK_in).mp hsd
    have hK_bin : K.IsBinary := ⟨hK_in.maxInDeg_le, hK_str.maxOutDeg_le⟩
    obtain ⟨K', T', hK'_res, hTres, hK'_fd⟩ := hK_sd
    have hK'_eq : K' = K := (isBinaryResolution_iff_eq_of_isBinary hK_bin).mp hK'_res
    subst hK'_eq
    obtain ⟨hT'_tree, _, _⟩ := hTres.isTree hT
    obtain ⟨N'', hN''_out, hN''_fd⟩ :=
      (firmlyDisplays_stretch_iff_exists_binaryOutResolution hN_in'_net hK_str hT'_tree).mp hK'_fd
    exact ⟨N'', T', ⟨N_in', hN_in', hN''_out⟩, hTres, hN''_fd⟩

/-- **Lemma 7 (`lem:strsd`)** specialized to the canonical stretched network `stretchNetwork N`. -/
theorem softlyDisplays_iff_stretchNetwork [Infinite V] {N T : FinDigraph V}
    (hN : N.IsNetwork) (hT : T.IsTree) :
    SoftlyDisplays N T ↔ SoftlyDisplays (stretchNetwork N) T :=
  softlyDisplays_iff_of_isStretched hN (isStretched_stretchNetwork N) hT

end Papers.arxiv_2511_20771
