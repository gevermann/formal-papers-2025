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

public import Papers.arxiv_2511_20771.StretchGadget

import Mathlib.Tactic.Linarith

/-!
# Commutation of Stretching and In-Splitting

This module proves that stretching (`IsStretchStep`) and in-splitting (`IsInSplitStep`) commute
when their freshly introduced vertices are disjoint (`stretchStep_inSplitStep_diamond`), yielding
`exists_common_stretch_inRes`: for any network `N`, stretched network `N_str`, and binary
in-resolution `N_in` of `N`, there exist a renamed binary in-resolution `N_in'` isomorphic to
`N_in` and a common refinement `K` satisfying both `IsBinaryInResolution K N_str` and
`IsStretched K N_in'`.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

variable {V : Type*} [DecidableEq V]

/-- Single-step commutation: a stretching step `N → M` and an in-splitting step `N → N₁` on a
network `N` whose newly introduced vertices are disjoint complete to a literal diamond `K` with
`IsInSplitStep M K` and `StretchStep N₁ K`. -/
theorem stretchStep_inSplitStep_diamond {N M N₁ : FinDigraph V} (hN : N.IsNetwork)
    (hs : StretchStep N M) (hi : IsInSplitStep N N₁)
    (hdisj : ∀ g, IsGadgetVert hs.d g → hs.alloc g ∈ N₁.verts → False) :
    ∃ K : FinDigraph V, IsInSplitStep M K ∧ Nonempty (StretchStep N₁ K) ∧
      K.verts = M.verts ∪ N₁.verts := by
  obtain ⟨z, a, b, x, hz, hdz, haz, hbz, hab, hxN, hN₁v, hN₁a⟩ := hi
  have hxM : x ∉ M.verts := by
    rw [hs.eq, stretchVertexWith_verts, Finset.mem_union]
    rintro (h1 | h2)
    · exact hxN h1
    · simp only [List.mem_toFinset, List.mem_map] at h2
      obtain ⟨g, hg, rfl⟩ := h2
      exact hdisj g ((mem_gadgetVertList_iff hs.hd).mp hg) (hN₁v ▸ Finset.mem_insert_self _ _)
  have hchild_mem : ∀ m : Fin hs.d, (hs.v, hs.child m) ∈ N.arcs :=
    fun m => mem_outNeighbors.mp ((hs.child_range (hs.child m)).mpr ⟨m, rfl⟩)
  have hv_ne_z : hs.v ≠ z := by
    rintro rfl
    have h1 := hs.d_eq_outDeg; have h2 := hs.hd
    by_cases hr : hs.v = N.root hN.isRooted
    · have := N.inDeg_root hN.isRooted; rw [← hr] at this; omega
    · rcases hN.nonroot_deg hs.v hs.hv hr with ⟨hi1, _⟩ | ⟨ho1, _⟩ <;> omega
  let mapParent : V → V := fun p =>
    if h : p = hs.v ∧ z ∈ N.outNeighbors hs.v then
      let m := ((hs.child_range z).mp h.2).choose
      let g := if m.1 < hs.d - 1 then GadgetVert.w (hs.d - 1) (m.1 + 1) 3
               else GadgetVert.w (hs.d - 1) (hs.d - 1) 4
      hs.alloc g
    else p
  have hmap_pos : ∀ {p}, p = hs.v → (hz_out : z ∈ N.outNeighbors hs.v) →
      mapParent p =
        let m := ((hs.child_range z).mp hz_out).choose
        hs.alloc (if m.1 < hs.d - 1 then GadgetVert.w (hs.d - 1) (m.1 + 1) 3
                  else GadgetVert.w (hs.d - 1) (hs.d - 1) 4) := by
    intro p hp hz_out
    dsimp only [mapParent]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hp, hz_out⟩)]
  have hmap_neg : ∀ {p}, p ≠ hs.v → mapParent p = p := by
    intro p hp
    dsimp only [mapParent]
    rw [dite_eq_right_of_eq_false (eq_false fun h => hp h.1)]
  have hmap_arc : ∀ p, (p, z) ∈ N.arcs → (mapParent p, z) ∈ M.arcs := by
    intro p hpz
    rw [hs.eq, stretchVertexWith_arcs, Finset.mem_union, mem_stretchGadgetArcs_iff]
    by_cases hpv : p = hs.v
    · subst hpv
      have hz_out : z ∈ N.outNeighbors hs.v := mem_outNeighbors.mpr hpz
      rw [hmap_pos rfl hz_out]
      set m := ((hs.child_range z).mp hz_out).choose
      have hm_eq : hs.child m = z := ((hs.child_range z).mp hz_out).choose_spec
      right
      dsimp only
      split_ifs with hmlt
      · refine ⟨.inr (.w (hs.d - 1) (m.1 + 1) 3), .inr m, ?_, ?_, Prod.ext rfl hm_eq.symm⟩
        · simp only [isValidSrc_inr, isGadgetVert_w]; have := hs.hd; omega
        · simp only [stretchSucc_w]
          have h1 : ¬ (3 = 1 ∨ 3 = 2) := by omega
          have h2 : ¬ hs.d - 1 < hs.d - 1 := Nat.lt_irrefl _
          have h3 : m.1 + 1 - 1 < hs.d := by omega
          simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte, List.mem_singleton, Sum.inr.injEq,
            Fin.ext_iff]
          omega
      · refine ⟨.inr (.w (hs.d - 1) (hs.d - 1) 4), .inr m, ?_, ?_, Prod.ext rfl hm_eq.symm⟩
        · simp only [isValidSrc_inr, isGadgetVert_w]; have := hs.hd; omega
        · simp only [stretchSucc_w]
          have h1 : ¬ (4 = 1 ∨ 4 = 2) := by omega
          have h2 : ¬ (4 = 3) := by omega
          have h3 : ¬ hs.d - 1 < hs.d - 1 := Nat.lt_irrefl _
          simp only [h1, h2, h3, ↓reduceIte, List.mem_singleton, Sum.inr.injEq, Fin.ext_iff]
          omega
    · rw [hmap_neg hpv]
      exact Or.inl (Finset.mem_sdiff.mpr ⟨hpz, fun h => hpv (mem_outArcs.mp h).2⟩)
  have hmap_ne : mapParent a ≠ mapParent b := by
    intro hEq
    by_cases ha : a = hs.v
    · have hb : b ≠ hs.v := fun h => hab (ha.trans h.symm)
      have hz_out : z ∈ N.outNeighbors hs.v := mem_outNeighbors.mpr (ha ▸ haz)
      rw [hmap_pos ha hz_out, hmap_neg hb] at hEq
      have hbN : b ∈ N.verts := N.fst_mem_verts hbz
      have hm := ((hs.child_range z).mp hz_out).choose.2
      dsimp only at hEq
      split_ifs at hEq with hlt
      · exact hs.alloc_fresh _ (by simp only [isGadgetVert_w]; have := hs.hd; omega)
          (hEq.symm ▸ hbN)
      · exact hs.alloc_fresh _ (by simp only [isGadgetVert_w]; have := hs.hd; omega)
          (hEq.symm ▸ hbN)
    · by_cases hb : b = hs.v
      · have hz_out : z ∈ N.outNeighbors hs.v := mem_outNeighbors.mpr (hb ▸ hbz)
        rw [hmap_neg ha, hmap_pos hb hz_out] at hEq
        have haN : a ∈ N.verts := N.fst_mem_verts haz
        have hm := ((hs.child_range z).mp hz_out).choose.2
        dsimp only at hEq
        split_ifs at hEq with hlt
        · exact hs.alloc_fresh _ (by simp only [isGadgetVert_w]; have := hs.hd; omega)
            (hEq ▸ haN)
        · exact hs.alloc_fresh _ (by simp only [isGadgetVert_w]; have := hs.hd; omega)
            (hEq ▸ haN)
      · rw [hmap_neg ha, hmap_neg hb] at hEq
        exact hab hEq
  let child₁ : Fin hs.d → V := fun m =>
    if (hs.v = a ∨ hs.v = b) ∧ hs.child m = z then x else hs.child m
  have hchild₁_inj : Function.Injective child₁ := by
    intro m₁ m₂ hEq
    dsimp only [child₁] at hEq
    split_ifs at hEq with h1 h2 h3
    · exact hs.child_inj (h1.2.trans h2.2.symm)
    · exact absurd (hEq ▸ N.snd_mem_verts (hchild_mem m₂)) hxN
    · exact absurd (hEq.symm ▸ N.snd_mem_verts (hchild_mem m₁)) hxN
    · exact hs.child_inj hEq
  have hchild₁_range : ∀ w, w ∈ N₁.outNeighbors hs.v ↔ ∃ m : Fin hs.d, child₁ m = w := by
    intro w
    rw [mem_outNeighbors, hN₁a]
    simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, _⟩ | ⟨hne1, hne2, hN⟩)
      · obtain ⟨m, hm⟩ := (hs.child_range z).mp (mem_outNeighbors.mpr (h1 ▸ haz))
        refine ⟨m, ?_⟩; simp only [child₁, h1, true_or, hm, and_self, ↓reduceIte]
      · obtain ⟨m, hm⟩ := (hs.child_range z).mp (mem_outNeighbors.mpr (h1 ▸ hbz))
        refine ⟨m, ?_⟩; simp only [child₁, h1, or_true, hm, and_self, ↓reduceIte]
      · exact absurd h1 (fun h => hxN (h ▸ hs.hv))
      · obtain ⟨m, hm⟩ := (hs.child_range w).mp (mem_outNeighbors.mpr hN)
        refine ⟨m, ?_⟩
        have hno : ¬ ((hs.v = a ∨ hs.v = b) ∧ hs.child m = z) := by
          rintro ⟨hva | hvb, hmz⟩
          · exact hne2 ⟨hva, hm.symm.trans hmz⟩
          · exact hne1 ⟨hvb, hm.symm.trans hmz⟩
        simp only [child₁, hno, ↓reduceIte]; exact hm
    · rintro ⟨m, rfl⟩
      dsimp only [child₁]
      split_ifs with hc
      · rcases hc.1 with h1 | h1
        · exact Or.inl ⟨h1, rfl⟩
        · exact Or.inr (Or.inl ⟨h1, rfl⟩)
      · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, hchild_mem m⟩))
        · rintro ⟨h1, h2⟩; exact hc ⟨Or.inr h1, h2⟩
        · rintro ⟨h1, h2⟩; exact hc ⟨Or.inl h1, h2⟩
  have halloc_fresh₁ : ∀ g, IsGadgetVert hs.d g → hs.alloc g ∉ N₁.verts := hdisj
  have hv₁ : hs.v ∈ N₁.verts := hN₁v ▸ Finset.mem_insert_of_mem hs.hv
  let K : FinDigraph V := stretchVertexWith N₁ hs.v hs.hd hv₁ child₁
    (fun m => mem_outNeighbors.mp ((hchild₁_range (child₁ m)).mpr ⟨m, rfl⟩))
    hs.alloc halloc_fresh₁ hs.alloc_inj
  let hK_str : StretchStep N₁ K :=
    ⟨hs.v, hv₁, hs.d, hs.hd, child₁, hchild₁_inj, hchild₁_range, hs.alloc,
      halloc_fresh₁, hs.alloc_inj, rfl⟩
  have hM_pres := hs.preserves
  have hM_z : z ∈ M.verts := by
    rw [hs.eq, stretchVertexWith_verts]; exact Finset.mem_union_left _ hz
  have hM_indeg : 3 ≤ M.inDeg z := by rw [(hM_pres.2.2.1 z hz hv_ne_z.symm).1]; exact hdz
  have hKv : K.verts = insert x M.verts := by
    have hK0 : K.verts = N₁.verts ∪ ((gadgetVertList hs.d).map hs.alloc).toFinset :=
      stretchVertexWith_verts ..
    have hM0 : M.verts = N.verts ∪ ((gadgetVertList hs.d).map hs.alloc).toFinset := by
      conv_lhs => rw [hs.eq, stretchVertexWith_verts]
    rw [hK0, hM0, hN₁v, Finset.insert_union]
  have hKv_union : K.verts = M.verts ∪ N₁.verts := by
    have hM0 : M.verts = N.verts ∪ ((gadgetVertList hs.d).map hs.alloc).toFinset := by
      conv_lhs => rw [hs.eq, stretchVertexWith_verts]
    rw [hKv, hN₁v, hM0]; ext w; simp only [Finset.mem_insert, Finset.mem_union]; tauto
  have hmap_exit : ∀ {g : GadgetVert} {m : Fin hs.d}, IsGadgetVert hs.d g →
      Sum.inr m ∈ stretchSucc hs.d hs.hd (.inr g) → hs.child m = z →
      (hs.v = a ∨ hs.v = b) →
      (hs.v = a → hs.alloc g = mapParent a) ∧ (hs.v = b → hs.alloc g = mapParent b) := by
    intro g m hg hsucc hmz _
    have hpred : Sum.inr g ∈ stretchPred hs.d (.inr m) :=
      (mem_stretchSucc_iff_mem_stretchPred hs.hd (x := .inr g) (y := .inr m) hg trivial).mp hsucc
    have hge : ∀ p, p = hs.v → hs.alloc g = mapParent p := by
      rintro _ rfl
      have hz_out : z ∈ N.outNeighbors hs.v := (hs.child_range z).mpr ⟨m, hmz⟩
      rw [hmap_pos rfl hz_out]
      have hm_eq : ((hs.child_range z).mp hz_out).choose = m :=
        hs.child_inj (((hs.child_range z).mp hz_out).choose_spec.trans hmz.symm)
      dsimp only; rw [hm_eq]
      simp only [stretchPred_child] at hpred
      split_ifs at hpred ⊢ <;> simp only [List.mem_singleton, Sum.inr.injEq] at hpred <;>
        exact congrArg hs.alloc hpred
    exact ⟨fun h => hge a h.symm, fun h => hge b h.symm⟩
  have hKa : K.arcs = insert (mapParent a, x) (insert (mapParent b, x) (insert (x, z)
      ((M.arcs.erase (mapParent a, z)).erase (mapParent b, z)))) := by
    ext ⟨p, q⟩
    have hK_eq : (p, q) ∈ K.arcs ↔ (p, q) ∈ (N₁.arcs \ N₁.outArcs hs.v) ∪
        stretchGadgetArcs hs.v hs.hd child₁ hs.alloc := by
      conv_lhs => rw [hK_str.eq, stretchVertexWith_arcs]
    have hM_eq : ∀ e, e ∈ M.arcs ↔ e ∈ (N.arcs \ N.outArcs hs.v) ∪
        stretchGadgetArcs hs.v hs.hd hs.child hs.alloc := fun e => by
      conv_lhs => rw [hs.eq, stretchVertexWith_arcs]
    rw [hK_eq, Finset.mem_union, Finset.mem_sdiff, mem_outArcs, mem_stretchGadgetArcs_iff]
    simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq, hM_eq,
      Finset.mem_union, Finset.mem_sdiff, mem_outArcs, mem_stretchGadgetArcs_iff]
    constructor
    · rintro (⟨h1, hno⟩ | ⟨sx, ty, hsx, hty, hEq⟩)
      · have hp_ne_v : p ≠ hs.v := fun hpv => hno ⟨h1, hpv⟩
        rw [hN₁a] at h1
        rcases Finset.mem_insert.mp h1 with h2 | h3
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          have hc : ¬ (p = hs.v ∧ z ∈ N.outNeighbors hs.v) := fun h => hp_ne_v h.1
          left; exact ⟨by simp [mapParent, hc], rfl⟩
        · rcases Finset.mem_insert.mp h3 with h4 | h5
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
            have hc : ¬ (p = hs.v ∧ z ∈ N.outNeighbors hs.v) := fun h => hp_ne_v h.1
            right; left; exact ⟨by simp [mapParent, hc], rfl⟩
          · rcases Finset.mem_insert.mp h5 with h6 | h7
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6; right; right; left; exact ⟨rfl, rfl⟩
            · obtain ⟨hne_bz, h7'⟩ := Finset.mem_erase.mp h7
              obtain ⟨hne_az, hN⟩ := Finset.mem_erase.mp h7'
              right; right; right
              refine ⟨?_, ?_, Or.inl ⟨hN, fun h => hp_ne_v h.2⟩⟩
              · rintro ⟨hp_eq, rfl⟩
                have hnb : b ≠ hs.v := by
                  intro hbv
                  have hz_out : q ∈ N.outNeighbors hs.v := mem_outNeighbors.mpr (hbv ▸ hbz)
                  rw [hmap_pos hbv hz_out] at hp_eq
                  have hm := ((hs.child_range q).mp hz_out).choose.2
                  dsimp only at hp_eq
                  split_ifs at hp_eq <;>
                    exact hs.alloc_fresh _ (by simp only [isGadgetVert_w]; have := hs.hd; omega)
                      (hp_eq ▸ N.fst_mem_verts hN)
                rw [hmap_neg hnb] at hp_eq
                exact hne_bz (Prod.ext hp_eq rfl)
              · rintro ⟨hp_eq, rfl⟩
                have hna : a ≠ hs.v := by
                  intro hav
                  have hz_out : q ∈ N.outNeighbors hs.v := mem_outNeighbors.mpr (hav ▸ haz)
                  rw [hmap_pos hav hz_out] at hp_eq
                  have hm := ((hs.child_range q).mp hz_out).choose.2
                  dsimp only at hp_eq
                  split_ifs at hp_eq <;>
                    exact hs.alloc_fresh _ (by simp only [isGadgetVert_w]; have := hs.hd; omega)
                      (hp_eq ▸ N.fst_mem_verts hN)
                rw [hmap_neg hna] at hp_eq
                exact hne_az (Prod.ext hp_eq rfl)
      · obtain ⟨hp_eq, hq_eq⟩ := hEq
        subst hp_eq; subst hq_eq
        rcases ty with g' | m
        · right; right; right
          have hg' := stretchSucc_valid hs.hd hsx hty
          have hne_z : hs.alloc g' ≠ z := fun h => hs.alloc_fresh g' hg' (h ▸ hz)
          exact ⟨fun ⟨_, h⟩ => hne_z h, fun ⟨_, h⟩ => hne_z h,
            Or.inr ⟨sx, .inl g', hsx, hty, rfl, rfl⟩⟩
        · simp only [mapTgt_inr, child₁]
          split_ifs with hc
          · rcases sx with ⟨⟩ | g
            · exfalso; simp [stretchSucc_root] at hty
            · have hme := hmap_exit hsx hty hc.2 hc.1
              rcases hc.1 with hva | hvb
              · exact Or.inl ⟨hme.1 hva, rfl⟩
              · exact Or.inr (Or.inl ⟨hme.2 hvb, rfl⟩)
          · right; right; right
            refine ⟨?_, ?_, Or.inr ⟨sx, .inr m, hsx, hty, rfl, rfl⟩⟩
            · rintro ⟨h1, hmz⟩
              rcases sx with ⟨⟩ | g
              · simp [stretchSucc_root] at hty
              · by_cases hvb : hs.v = b
                · exact hc ⟨Or.inr hvb, hmz⟩
                · simp only [mapSrc_inr] at h1
                  rw [hmap_neg (Ne.symm hvb)] at h1
                  exact hs.alloc_fresh g hsx (h1.symm ▸ N.fst_mem_verts hbz)
            · rintro ⟨h1, hmz⟩
              rcases sx with ⟨⟩ | g
              · simp [stretchSucc_root] at hty
              · by_cases hva : hs.v = a
                · exact hc ⟨Or.inl hva, hmz⟩
                · simp only [mapSrc_inr] at h1
                  rw [hmap_neg (Ne.symm hva)] at h1
                  exact hs.alloc_fresh g hsx (h1.symm ▸ N.fst_mem_verts haz)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨hne_b, hne_a, ⟨hN, hno⟩ | ⟨sx, ty, hsx, hty, hEq⟩⟩)
      · by_cases hav : a = hs.v
        · subst hav
          have hz_out : z ∈ N.outNeighbors hs.v := mem_outNeighbors.mpr haz
          rw [hmap_pos rfl hz_out]
          set m := ((hs.child_range z).mp hz_out).choose
          have hmz : hs.child m = z := ((hs.child_range z).mp hz_out).choose_spec
          have hch1 : child₁ m = q := by simp [child₁, hmz]
          right
          dsimp only
          split_ifs with hmlt
          · refine ⟨.inr (.w (hs.d - 1) (m.1 + 1) 3), .inr m,
              by simp only [isValidSrc_inr, isGadgetVert_w]; have := hs.hd; omega, ?_,
              rfl, hch1.symm⟩
            simp only [stretchSucc_w]
            have h1 : ¬ (3 = 1 ∨ 3 = 2) := by omega
            have h2 : ¬ hs.d - 1 < hs.d - 1 := Nat.lt_irrefl _
            have h3 : m.1 + 1 - 1 < hs.d := by omega
            simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte, List.mem_singleton, Sum.inr.injEq,
              Fin.ext_iff]; omega
          · refine ⟨.inr (.w (hs.d - 1) (hs.d - 1) 4), .inr m,
              by simp only [isValidSrc_inr, isGadgetVert_w]; have := hs.hd; omega, ?_,
              rfl, hch1.symm⟩
            simp only [stretchSucc_w]
            have h1 : ¬ (4 = 1 ∨ 4 = 2) := by omega
            have h2 : ¬ (4 = 3) := by omega
            have h3 : ¬ hs.d - 1 < hs.d - 1 := Nat.lt_irrefl _
            simp only [h1, h2, h3, ↓reduceIte, List.mem_singleton, Sum.inr.injEq, Fin.ext_iff]
            omega
        · rw [hmap_neg hav]
          exact Or.inl ⟨hN₁a ▸ Finset.mem_insert_self _ _, fun h => hav h.2⟩
      · by_cases hbv : b = hs.v
        · subst hbv
          have hz_out : z ∈ N.outNeighbors hs.v := mem_outNeighbors.mpr hbz
          rw [hmap_pos rfl hz_out]
          set m := ((hs.child_range z).mp hz_out).choose
          have hmz : hs.child m = z := ((hs.child_range z).mp hz_out).choose_spec
          have hch1 : child₁ m = q := by simp [child₁, hmz]
          right
          dsimp only
          split_ifs with hmlt
          · refine ⟨.inr (.w (hs.d - 1) (m.1 + 1) 3), .inr m,
              by simp only [isValidSrc_inr, isGadgetVert_w]; have := hs.hd; omega, ?_,
              rfl, hch1.symm⟩
            simp only [stretchSucc_w]
            have h1 : ¬ (3 = 1 ∨ 3 = 2) := by omega
            have h2 : ¬ hs.d - 1 < hs.d - 1 := Nat.lt_irrefl _
            have h3 : m.1 + 1 - 1 < hs.d := by omega
            simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte, List.mem_singleton, Sum.inr.injEq,
              Fin.ext_iff]; omega
          · refine ⟨.inr (.w (hs.d - 1) (hs.d - 1) 4), .inr m,
              by simp only [isValidSrc_inr, isGadgetVert_w]; have := hs.hd; omega, ?_,
              rfl, hch1.symm⟩
            simp only [stretchSucc_w]
            have h1 : ¬ (4 = 1 ∨ 4 = 2) := by omega
            have h2 : ¬ (4 = 3) := by omega
            have h3 : ¬ hs.d - 1 < hs.d - 1 := Nat.lt_irrefl _
            simp only [h1, h2, h3, ↓reduceIte, List.mem_singleton, Sum.inr.injEq, Fin.ext_iff]
            omega
        · rw [hmap_neg hbv]
          exact Or.inl ⟨hN₁a ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            fun h => hbv h.2⟩
      · exact Or.inl ⟨hN₁a ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_self _ _)), fun h => hxN (h.2 ▸ hs.hv)⟩
      · have hp_ne_v : p ≠ hs.v := fun hpv => hno ⟨hN, hpv⟩
        have hne1 : (p, q) ≠ (b, z) := fun h => by
          obtain ⟨hpb, hqz⟩ := Prod.mk.inj h
          subst hpb; subst hqz
          exact hne_b ⟨(hmap_neg hp_ne_v).symm, rfl⟩
        have hne2 : (p, q) ≠ (a, z) := fun h => by
          obtain ⟨hpa, hqz⟩ := Prod.mk.inj h
          subst hpa; subst hqz
          exact hne_a ⟨(hmap_neg hp_ne_v).symm, rfl⟩
        exact Or.inl ⟨hN₁a ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨hne1, Finset.mem_erase.mpr ⟨hne2, hN⟩⟩))), fun h => hp_ne_v h.2⟩
      · obtain ⟨hp_eq, hq_eq⟩ := hEq
        subst hp_eq; subst hq_eq
        right
        rcases ty with g' | m
        · exact ⟨sx, .inl g', hsx, hty, rfl, rfl⟩
        · have hno_c : ¬ ((hs.v = a ∨ hs.v = b) ∧ hs.child m = z) := by
            rintro ⟨hvab, hmz⟩
            rcases sx with ⟨⟩ | g
            · simp [stretchSucc_root] at hty
            · have hme := hmap_exit hsx hty hmz hvab
              rcases hvab with hva | hvb
              · exact hne_a ⟨hme.1 hva, hmz⟩
              · exact hne_b ⟨hme.2 hvb, hmz⟩
          exact ⟨sx, .inr m, hsx, hty, rfl, by simp [mapTgt_inr, child₁, hno_c]⟩
  exact ⟨K, ⟨z, mapParent a, mapParent b, x, hM_z, hM_indeg,
    hmap_arc a haz, hmap_arc b hbz, hmap_ne, hxM, hKv, hKa⟩, ⟨hK_str⟩, hKv_union⟩

/-- Pull back a single in-splitting step across a leaf-respecting isomorphism with fresh vertex
avoiding a forbidden finset `F`. -/
theorem IsLeafRespectingIso.pullback_inSplitStep_disjoint [Infinite V] {D₁ D₂ D₂' : FinDigraph V}
    {ι : V → V} (hι : IsLeafRespectingIso D₁ D₂ ι) (hs : IsInSplitStep D₂ D₂') (F : Finset V) :
    ∃ (D₁' : FinDigraph V) (ι' : V → V),
      IsInSplitStep D₁ D₁' ∧ IsLeafRespectingIso D₁' D₂' ι' ∧
      Disjoint (D₁'.verts \ D₁.verts) F := by
  obtain ⟨v₂, u₂, w₂, x₂, hv₂, hd₂, hu₂v₂, hw₂v₂, huw₂, hx₂, hv₂', ha₂'⟩ := hs
  obtain ⟨v₁, hv₁, rfl⟩ := hι.surjOn hv₂
  obtain ⟨u₁, hu₁, rfl⟩ := hι.surjOn (D₂.fst_mem_verts hu₂v₂)
  obtain ⟨w₁, hw₁, rfl⟩ := hι.surjOn (D₂.fst_mem_verts hw₂v₂)
  have hu₁v₁ : (u₁, v₁) ∈ D₁.arcs := (hι.map_arc_iff u₁ hu₁ v₁ hv₁).mp hu₂v₂
  have hw₁v₁ : (w₁, v₁) ∈ D₁.arcs := (hι.map_arc_iff w₁ hw₁ v₁ hv₁).mp hw₂v₂
  have huw₁ : u₁ ≠ w₁ := fun h => huw₂ (h ▸ rfl)
  have hd₁ : 3 ≤ D₁.inDeg v₁ := by rwa [← hι.inDeg_eq hv₁]
  obtain ⟨x₁, hx₁F⟩ := Infinite.exists_notMem_finset (D₁.verts ∪ F)
  have hx₁ : x₁ ∉ D₁.verts := fun h => hx₁F (Finset.mem_union_left _ h)
  let D₁' : FinDigraph V :=
    { verts := insert x₁ D₁.verts
      arcs := insert (u₁, x₁) (insert (w₁, x₁) (insert (x₁, v₁)
        ((D₁.arcs.erase (u₁, v₁)).erase (w₁, v₁))))
      fst_mem_verts := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h1 | h2
        · cases h1; exact Finset.mem_insert_of_mem hu₁
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3; exact Finset.mem_insert_of_mem hw₁
          · rcases Finset.mem_insert.mp h4 with h5 | h6
            · cases h5; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (D₁.fst_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2)
      snd_mem_verts := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h1 | h2
        · cases h1; exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3; exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp h4 with h5 | h6
            · cases h5; exact Finset.mem_insert_of_mem hv₁
            · exact Finset.mem_insert_of_mem
                (D₁.snd_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2)
      loopless := by
        intro a b hab
        rcases Finset.mem_insert.mp hab with h1 | h2
        · cases h1; exact fun h => hx₁ (h ▸ hu₁)
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3; exact fun h => hx₁ (h ▸ hw₁)
          · rcases Finset.mem_insert.mp h4 with h5 | h6
            · cases h5; exact fun h => hx₁ (h ▸ hv₁)
            · exact D₁.loopless (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2 }
  let ι' : V → V := fun z => if z = x₁ then x₂ else ι z
  have hstep1 : IsInSplitStep D₁ D₁' :=
    ⟨v₁, u₁, w₁, x₁, hv₁, hd₁, hu₁v₁, hw₁v₁, huw₁, hx₁, rfl, rfl⟩
  have hL1 : D₁'.leaves = D₁.leaves :=
    (IsInSplitStep.preserves hv₁ hd₁ hu₁v₁ hw₁v₁ huw₁ hx₁ rfl rfl).2.2.2.2.2.1
  have hL2 : D₂'.leaves = D₂.leaves :=
    (IsInSplitStep.preserves hv₂ hd₂ hu₂v₂ hw₂v₂ huw₂ hx₂ hv₂' ha₂').2.2.2.2.2.1
  have hagree : ∀ z ∈ D₁.verts, ι' z = ι z := fun z hz => by
    have hzx : z ≠ x₁ := fun h => hx₁ (h ▸ hz)
    simp [ι', hzx]
  refine ⟨D₁', ι', hstep1, ⟨by rw [hL1, hL2, hι.leaves_eq], ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz1
    · simp only [ι', ↓reduceIte]; exact hv₂' ▸ Finset.mem_insert_self _ _
    · rw [hagree z hz1]; exact hv₂' ▸ Finset.mem_insert_of_mem (hι.mapsTo z hz1)
  · intro a ha b hb hEq
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with haeq | ha1 <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with hbeq | hb1
    · exact haeq.trans hbeq.symm
    · rw [haeq, hagree b hb1] at hEq; simp only [ι', ↓reduceIte] at hEq
      exact absurd (hEq ▸ hι.mapsTo b hb1) hx₂
    · rw [hbeq, hagree a ha1] at hEq; simp only [ι', ↓reduceIte] at hEq
      exact absurd (hEq.symm ▸ hι.mapsTo a ha1) hx₂
    · rw [hagree a ha1, hagree b hb1] at hEq; exact hι.injOn ha1 hb1 hEq
  · intro y hy
    rw [Finset.mem_coe, hv₂', Finset.mem_insert] at hy
    rcases hy with rfl | hy2
    · exact ⟨x₁, Finset.mem_insert_self _ _, by simp [ι']⟩
    · obtain ⟨z, hz, rfl⟩ := hι.surjOn hy2
      exact ⟨z, Finset.mem_insert_of_mem hz, hagree z hz⟩
  · intro a ha b hb
    rw [ha₂', Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_erase, Finset.mem_erase]
    simp only [D₁', Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    rcases Finset.mem_insert.mp ha with haeq | ha1 <;>
      rcases Finset.mem_insert.mp hb with hbeq | hb1
    · rw [haeq, hbeq]; simp only [ι', ↓reduceIte]
      have h1 : x₂ ≠ ι v₁ := fun h => hx₂ (h ▸ hv₂)
      have h2 : x₂ ≠ ι u₁ := fun h => hx₂ (h ▸ hι.mapsTo u₁ hu₁)
      have h3 : x₂ ≠ ι w₁ := fun h => hx₂ (h ▸ hι.mapsTo w₁ hw₁)
      have h4 : (x₂, x₂) ∉ D₂.arcs := fun h => hx₂ (D₂.fst_mem_verts h)
      have h5 : x₁ ≠ v₁ := fun h => hx₁ (h ▸ hv₁)
      have h6 : x₁ ≠ u₁ := fun h => hx₁ (h ▸ hu₁)
      have h7 : x₁ ≠ w₁ := fun h => hx₁ (h ▸ hw₁)
      have h8 : (x₁, x₁) ∉ D₁.arcs := fun h => hx₁ (D₁.fst_mem_verts h)
      simp [h1, h2, h3, h4, h5, h6, h7, h8]
    · rw [haeq]; simp only [ι', ↓reduceIte, hagree b hb1]
      have h1 : x₂ ≠ ι u₁ := fun h => hx₂ (h ▸ hι.mapsTo u₁ hu₁)
      have h2 : x₂ ≠ ι w₁ := fun h => hx₂ (h ▸ hι.mapsTo w₁ hw₁)
      have h3 : x₁ ≠ u₁ := fun h => hx₁ (h ▸ hu₁)
      have h4 : x₁ ≠ w₁ := fun h => hx₁ (h ▸ hw₁)
      have h5 : (x₂, ι b) ∉ D₂.arcs := fun h => hx₂ (D₂.fst_mem_verts h)
      have h6 : (x₁, b) ∉ D₁.arcs := fun h => hx₁ (D₁.fst_mem_verts h)
      simp only [h1, h2, h3, h4, h5, h6, false_and, and_false, false_or, or_false, true_and]
      exact ⟨fun h => hι.injOn hb1 hv₁ h, fun h => h ▸ rfl⟩
    · rw [hbeq]; simp only [ι', ↓reduceIte, hagree a ha1]
      have h1 : x₂ ≠ ι v₁ := fun h => hx₂ (h ▸ hv₂)
      have h2 : x₁ ≠ v₁ := fun h => hx₁ (h ▸ hv₁)
      have h3 : (ι a, x₂) ∉ D₂.arcs := fun h => hx₂ (D₂.snd_mem_verts h)
      have h4 : (a, x₁) ∉ D₁.arcs := fun h => hx₁ (D₁.snd_mem_verts h)
      simp only [h1, h2, h3, h4, and_false, or_false, and_true]
      exact ⟨fun h => h.imp (hι.injOn ha1 hu₁) (hι.injOn ha1 hw₁),
        fun h => h.imp (fun (e : a = u₁) => e ▸ rfl) (fun (e : a = w₁) => e ▸ rfl)⟩
    · rw [hagree a ha1, hagree b hb1]
      have h1 : ι a ≠ x₂ := fun h => hx₂ (h ▸ hι.mapsTo a ha1)
      have h2 : ι b ≠ x₂ := fun h => hx₂ (h ▸ hι.mapsTo b hb1)
      have h3 : a ≠ x₁ := fun h => hx₁ (h ▸ ha1)
      have h4 : b ≠ x₁ := fun h => hx₁ (h ▸ hb1)
      simp only [h1, h2, h3, h4, false_and, and_false, false_or]
      constructor
      · rintro ⟨hne1, hne2, hab⟩
        exact ⟨fun ⟨ha', hb'⟩ => hne1 ⟨ha' ▸ rfl, hb' ▸ rfl⟩,
          fun ⟨ha', hb'⟩ => hne2 ⟨ha' ▸ rfl, hb' ▸ rfl⟩, (hι.map_arc_iff a ha1 b hb1).mp hab⟩
      · rintro ⟨hne1, hne2, hab⟩
        exact ⟨fun ⟨ha', hb'⟩ => hne1 ⟨hι.injOn ha1 hw₁ ha', hι.injOn hb1 hv₁ hb'⟩,
          fun ⟨ha', hb'⟩ => hne2 ⟨hι.injOn ha1 hu₁ ha', hι.injOn hb1 hv₁ hb'⟩,
          (hι.map_arc_iff a ha1 b hb1).mpr hab⟩
  · intro ℓ hℓ; rw [hL1] at hℓ; rw [hagree ℓ (mem_leaves.mp hℓ).1, hι.leaf_id ℓ hℓ]
  · rw [Finset.disjoint_left]
    intro z hz hzF
    obtain ⟨hz1, hznot⟩ := Finset.mem_sdiff.mp hz
    rcases Finset.mem_insert.mp hz1 with rfl | hmem
    · exact hx₁F (Finset.mem_union_right _ hzF)
    · exact hznot hmem

/-- Given a network `N`, a stretched network `N_str` (`IsStretched N_str N`), and any binary
in-resolution `N_in` of `N`, there exist a renamed binary in-resolution `N_in'` isomorphic to
`N_in` and a common refinement `K` which is simultaneously `IsBinaryInResolution K N_str` and
`IsStretched K N_in'`. -/
theorem exists_common_stretch_inRes [Infinite V] {N N_str N_in : FinDigraph V}
    (hN : N.IsNetwork) (hstr : IsStretched N_str N) (hin : IsBinaryInResolution N_in N) :
    ∃ (N_in' K : FinDigraph V) (ι : V → V),
      IsBinaryInResolution N_in' N ∧ IsLeafRespectingIso N_in' N_in ι ∧
      IsBinaryInResolution K N_str ∧ IsStretched K N_in' := by
  have hpull : ∀ {A B : FinDigraph V}, Relation.ReflTransGen IsInSplitStep A B →
      ∀ {A' : FinDigraph V} {f : V → V}, IsLeafRespectingIso A' A f →
      ∃ (B' : FinDigraph V) (f' : V → V),
        Relation.ReflTransGen IsInSplitStep A' B' ∧ IsLeafRespectingIso B' B f' ∧
        Disjoint (B'.verts \ A'.verts) N_str.verts := by
    intro A B hsteps
    induction hsteps with
    | refl => intro A' f hf; exact ⟨A', f, .refl, hf, by simp⟩
    | tail _ hstep ih =>
      intro A' f hf
      obtain ⟨M', fM, hstM, hfM, hdisjM⟩ := ih hf
      obtain ⟨B', f', hs1, hf', hdisj1⟩ := hfM.pullback_inSplitStep_disjoint hstep N_str.verts
      refine ⟨B', f', hstM.tail hs1, hf', ?_⟩
      rw [Finset.disjoint_left]
      intro z hz hzS
      obtain ⟨hzB, hzNotA⟩ := Finset.mem_sdiff.mp hz
      by_cases hzM : z ∈ M'.verts
      · exact Finset.disjoint_left.mp hdisjM (Finset.mem_sdiff.mpr ⟨hzM, hzNotA⟩) hzS
      · exact Finset.disjoint_left.mp hdisj1 (Finset.mem_sdiff.mpr ⟨hzB, hzM⟩) hzS
  obtain ⟨N_in', ι, hsteps_in, hι, hdisj_in⟩ := hpull hin.steps (isLeafRespectingIso_refl N)
  have hmaxIn' : N_in'.maxInDeg ≤ 2 := by
    refine Finset.sup_le fun v hv => ?_
    rw [← hι.inDeg_eq hv]
    exact (inDeg_le_maxInDeg (hι.mapsTo v hv)).trans hin.maxInDeg_le
  have hin' : IsBinaryInResolution N_in' N := ⟨hsteps_in, hmaxIn'⟩
  have hstrip : ∀ {A B : FinDigraph V}, A.IsNetwork →
      Relation.ReflTransGen IsStretchStep A B → B.verts ⊆ N_str.verts →
      ∀ {C : FinDigraph V}, Relation.ReflTransGen IsInSplitStep A C →
      Disjoint (C.verts \ A.verts) N_str.verts →
      ∃ K : FinDigraph V,
        Relation.ReflTransGen IsInSplitStep B K ∧
        Relation.ReflTransGen IsStretchStep C K ∧
        K.verts = B.verts ∪ C.verts := by
    intro A B hA hS
    induction hS with
    | refl =>
      intro _ C hI hdisj0
      refine ⟨C, hI, .refl, ?_⟩
      have hsub : A.verts ⊆ C.verts := by
        clear hA hdisj0
        induction hI with
        | refl => exact Finset.Subset.refl _
        | tail _ hs ih =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hCv, _⟩ := hs
          exact Finset.Subset.trans ih (fun z hz => hCv ▸ Finset.mem_insert_of_mem hz)
      exact (Finset.union_eq_right.mpr hsub).symm
    | @tail B₁ B₂ hS₁ hstepS_ne ih =>
      intro hB₂sub C hI hdisj
      obtain ⟨hstepS⟩ := hstepS_ne
      have hB₁_net : B₁.IsNetwork := by
        clear ih hstepS hB₂sub C hI hdisj
        induction hS₁ with
        | refl => exact hA
        | tail _ hs ih1 => exact (hs.isNetwork ih1).1
      have hB₁sub : B₁.verts ⊆ N_str.verts := fun z hz => hB₂sub (by
        rw [hstepS.eq, stretchVertexWith_verts]; exact Finset.mem_union_left _ hz)
      obtain ⟨K₁, hB₁K₁, hCK₁, hK₁v⟩ := ih hB₁sub hI hdisj
      have hcomm1 : ∀ {P Q : FinDigraph V}, P.IsNetwork →
          Relation.ReflTransGen IsInSplitStep P Q →
          ∀ {P' : FinDigraph V}, (hs : StretchStep P P') →
          (∀ g, IsGadgetVert hs.d g → hs.alloc g ∈ Q.verts → False) →
          ∃ Q' : FinDigraph V,
            Relation.ReflTransGen IsInSplitStep P' Q' ∧ IsStretchStep Q Q' ∧
            Q'.verts = P'.verts ∪ Q.verts := by
        intro P Q hP hPQ
        induction hPQ with
        | refl =>
          intro P' hs _
          refine ⟨P', .refl, ⟨hs⟩, ?_⟩
          rw [hs.eq, stretchVertexWith_verts]
          ext z; simp
        | @tail Q₁ Q₂ hPQ₁ hstepI ih1 =>
          intro P' hs hfresh
          have hQ₁_net : Q₁.IsNetwork := by
            clear ih1 hstepI hfresh P' hs
            induction hPQ₁ with
            | refl => exact hP
            | tail _ hi1 ih2 => exact (hi1.isNetwork ih2).1
          have hP_sub_Q₁ : P.verts ⊆ Q₁.verts := by
            clear ih1 hstepI hfresh P' hs hQ₁_net
            induction hPQ₁ with
            | refl => exact Finset.Subset.refl _
            | tail _ hi2 ih2 =>
              obtain ⟨_, _, _, _, _, _, _, _, _, _, hQv, _⟩ := hi2
              exact Finset.Subset.trans ih2 (fun z hz => hQv ▸ Finset.mem_insert_of_mem hz)
          have hQ₁sub : Q₁.verts ⊆ Q₂.verts := by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, hQ₂v, _⟩ := hstepI
            exact fun z hz => hQ₂v ▸ Finset.mem_insert_of_mem hz
          obtain ⟨Q₁', hP'Q₁', ⟨hQ₁Q₁'⟩, hQ₁'v⟩ :=
            ih1 hs (fun g hg hmem => hfresh g hg (hQ₁sub hmem))
          have hQ₁'_fresh : ∀ g, IsGadgetVert hQ₁Q₁'.d g → hQ₁Q₁'.alloc g ∈ Q₂.verts → False := by
            intro g hg hmem
            have hmemQ₁' : hQ₁Q₁'.alloc g ∈ Q₁'.verts := by
              conv_lhs => rw [hQ₁Q₁'.eq, stretchVertexWith_verts]
              exact Finset.mem_union_right _
                (List.mem_toFinset.mpr (List.mem_map.mpr
                  ⟨g, (mem_gadgetVertList_iff hQ₁Q₁'.hd).mpr hg, rfl⟩))
            rw [hQ₁'v, Finset.mem_union] at hmemQ₁'
            rcases hmemQ₁' with hP' | hQ₁
            · rw [hs.eq, stretchVertexWith_verts, Finset.mem_union] at hP'
              rcases hP' with hPmem | hPg
              · exact hQ₁Q₁'.alloc_fresh g hg (hP_sub_Q₁ hPmem)
              · simp only [List.mem_toFinset, List.mem_map] at hPg
                obtain ⟨g₀, hg₀, hEq⟩ := hPg
                exact hfresh g₀ ((mem_gadgetVertList_iff hs.hd).mp hg₀) (hEq ▸ hmem)
            · exact hQ₁Q₁'.alloc_fresh g hg hQ₁
          obtain ⟨Q₂', hI', hS', hQ₂'v⟩ :=
            stretchStep_inSplitStep_diamond hQ₁_net hQ₁Q₁' hstepI hQ₁'_fresh
          refine ⟨Q₂', hP'Q₁'.tail hI', hS', ?_⟩
          rw [hQ₂'v, hQ₁'v]
          ext z; simp only [Finset.mem_union]; exact ⟨fun h => by
            rcases h with (h1 | h2) | h3
            · exact Or.inl h1
            · exact Or.inr (hQ₁sub h2)
            · exact Or.inr h3, fun h => by tauto⟩
      have hA_sub_B₁ : A.verts ⊆ B₁.verts := by
        clear ih hstepS hB₂sub C hI hdisj hB₁_net hB₁sub K₁ hB₁K₁ hCK₁ hK₁v hcomm1
        induction hS₁ with
        | refl => exact Finset.Subset.refl _
        | tail _ hs_ne ih' =>
          obtain ⟨hs'⟩ := hs_ne
          exact Finset.Subset.trans ih' fun z hz => by
            rw [hs'.eq, stretchVertexWith_verts]; exact Finset.mem_union_left _ hz
      have hfresh_B₂ : ∀ g, IsGadgetVert hstepS.d g → hstepS.alloc g ∈ K₁.verts → False := by
        intro g hg hmem
        rw [hK₁v, Finset.mem_union] at hmem
        rcases hmem with h1 | h2
        · exact hstepS.alloc_fresh g hg h1
        · have hnotA : hstepS.alloc g ∉ A.verts := fun hA_mem =>
            hstepS.alloc_fresh g hg (hA_sub_B₁ hA_mem)
          have hmemS : hstepS.alloc g ∈ N_str.verts := hB₂sub (by
            conv_lhs => rw [hstepS.eq, stretchVertexWith_verts]
            exact Finset.mem_union_right _
              (List.mem_toFinset.mpr (List.mem_map.mpr
                ⟨g, (mem_gadgetVertList_iff hstepS.hd).mpr hg, rfl⟩)))
          exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨h2, hnotA⟩) hmemS
      obtain ⟨K₂, hB₂K₂, hK₁K₂, hK₂v⟩ := hcomm1 hB₁_net hB₁K₁ hstepS hfresh_B₂
      refine ⟨K₂, hB₂K₂, hCK₁.tail hK₁K₂, ?_⟩
      rw [hK₂v, hK₁v]
      have hB₁B₂ : B₁.verts ⊆ B₂.verts := fun z hz => by
        rw [hstepS.eq, stretchVertexWith_verts]; exact Finset.mem_union_left _ hz
      ext z; simp only [Finset.mem_union]; exact ⟨fun h => by tauto, fun h => by tauto⟩
  obtain ⟨K, hK_in_steps, hK_str_steps, _⟩ :=
    hstrip hN hstr.steps (Finset.Subset.refl _) hsteps_in hdisj_in
  have hK_maxOut : K.maxOutDeg ≤ 2 := by
    have hN_str_net := (hstr.isNetwork hN).1
    have haux : ∀ {A B : FinDigraph V}, A.IsNetwork → Relation.ReflTransGen IsInSplitStep A B →
        B.IsNetwork ∧ B.maxOutDeg = A.maxOutDeg := by
      intro A B hA h
      induction h with
      | refl => exact ⟨hA, rfl⟩
      | tail _ hi ih =>
        obtain ⟨h1, hm1⟩ := ih
        obtain ⟨h2, _, hm2⟩ := hi.isNetwork h1
        exact ⟨h2, hm2.trans hm1⟩
    rw [(haux hN_str_net hK_in_steps).2]
    exact hstr.maxOutDeg_le
  have hK_maxIn : K.maxInDeg ≤ 2 := by
    have haux : ∀ {A B : FinDigraph V}, Relation.ReflTransGen IsStretchStep A B →
        A.maxInDeg ≤ 2 → B.maxInDeg ≤ 2 := by
      intro A B h hle
      induction h with
      | refl => exact hle
      | @tail P Q _ hstep_ne ih =>
        obtain ⟨hstep⟩ := hstep_ne
        have hP := ih
        have ⟨_, hinv, hother, hg_deg, _, _⟩ := hstep.preserves
        refine Finset.sup_le fun z hz => ?_
        rw [hstep.eq, stretchVertexWith_verts, Finset.mem_union] at hz
        rcases hz with hzP | hzg
        · by_cases hzv : z = hstep.v
          · rw [hzv, hinv]; exact (inDeg_le_maxInDeg hstep.hv).trans hP
          · rw [(hother z hzP hzv).1]; exact (inDeg_le_maxInDeg hzP).trans hP
        · simp only [List.mem_toFinset, List.mem_map] at hzg
          obtain ⟨g, hg, rfl⟩ := hzg
          rcases hg_deg g ((mem_gadgetVertList_iff hstep.hd).mp hg) with ⟨hi, _⟩ | ⟨hi, _⟩ <;> omega
    exact haux hK_str_steps hmaxIn'
  exact ⟨N_in', K, ι, hin', hι, ⟨hK_in_steps, hK_maxIn⟩, ⟨hK_str_steps, hK_maxOut⟩⟩

end Papers.arxiv_2511_20771
