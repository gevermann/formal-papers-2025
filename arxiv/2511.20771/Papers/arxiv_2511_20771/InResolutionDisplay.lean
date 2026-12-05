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

public import Papers.arxiv_2511_20771.InResolution

import Mathlib.Tactic.Linarith

/-!
# In-Splitting Invariance of Firm and Soft Display (Lemma 8 / Gunawan Prop. 3.9)

This module proves:
* Suppression of degree-`(1, 1)` subdivision vertices preserves `IsSubdivisionOf`
  (`IsSubdivisionOf.suppress_subdiv_vert`) and pulls back across leaf-respecting isomorphisms
  (`IsLeafRespectingIso.pullback_suppress`).
* **Lemma 8 — "Firmly" part (`lem:binressd`, Gunawan Prop. 3.9)**: For any network `N`,
  binary in-resolution `N'` of `N`, and tree `T`, `FirmlyDisplays N T ↔ FirmlyDisplays N' T`
  (`firmlyDisplays_iff_of_binaryInResolution`).
* **Lemma 8 — "Softly" part (`lem:binressd`, `main.tex:1054-1060, 1513-1533`)**: For any network
  `N` with `Δ⁺(N) ≤ 2`, binary in-resolution `N'` of `N`, and tree `T`,
  `SoftlyDisplays N T ↔ SoftlyDisplays N' T` (`softlyDisplays_iff_of_binaryInResolution`).
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

variable {V : Type*} [DecidableEq V]

/-! ### Suppressing Degree-`(1, 1)` Vertices in Subdivisions -/

/-- A single subdivision step is determined by the inserted vertex: suppressing `z` after
subdividing with `z` recovers the original digraph. -/
private theorem eq_of_isSubdivStep_same_vert {D₁ D₂ D : FinDigraph V} {z : V}
    (h1 : IsSubdivStep D₁ D) (h2 : IsSubdivStep D₂ D)
    (hz1 : D.verts = insert z D₁.verts)
    (hz2 : D.verts = insert z D₂.verts) : D₁ = D₂ := by
  obtain ⟨u₁, v₁, w₁, huv₁, hw₁, hvd₁, had₁⟩ := h1
  obtain ⟨u₂, v₂, w₂, huv₂, hw₂, hvd₂, had₂⟩ := h2
  have hw₁_eq : w₁ = z := by
    have hm : w₁ ∈ insert z D₁.verts := hz1 ▸ hvd₁ ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hm).resolve_right hw₁
  have hw₂_eq : w₂ = z := by
    have hm : w₂ ∈ insert z D₂.verts := hz2 ▸ hvd₂ ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hm).resolve_right hw₂
  subst w₁; subst w₂
  have hin1 : D.inNeighbors z = {u₁} := by
    ext a
    simp only [mem_inNeighbors, had₁, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
      ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩)
      · rfl
      · exact absurd h2 (fun h => hw₁ (h ▸ D₁.snd_mem_verts huv₁))
      · exact absurd (D₁.snd_mem_verts h3) hw₁
    · rintro rfl; exact Or.inl ⟨rfl, trivial⟩
  have hin2 : D.inNeighbors z = {u₂} := by
    ext a
    simp only [mem_inNeighbors, had₂, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
      ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩)
      · rfl
      · exact absurd h2 (fun h => hw₂ (h ▸ D₂.snd_mem_verts huv₂))
      · exact absurd (D₂.snd_mem_verts h3) hw₂
    · rintro rfl; exact Or.inl ⟨rfl, trivial⟩
  have hout1 : D.outNeighbors z = {v₁} := by
    ext a
    simp only [mem_outNeighbors, had₁, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
      ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨_, h3⟩)
      · exact absurd h1 (fun h => hw₁ (h ▸ D₁.fst_mem_verts huv₁))
      · rfl
      · exact absurd (D₁.fst_mem_verts h3) hw₁
    · rintro rfl; exact Or.inr (Or.inl ⟨trivial, rfl⟩)
  have hout2 : D.outNeighbors z = {v₂} := by
    ext a
    simp only [mem_outNeighbors, had₂, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
      ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨_, h3⟩)
      · exact absurd h1 (fun h => hw₂ (h ▸ D₂.fst_mem_verts huv₂))
      · rfl
      · exact absurd (D₂.fst_mem_verts h3) hw₂
    · rintro rfl; exact Or.inr (Or.inl ⟨trivial, rfl⟩)
  have hu_eq : u₁ = u₂ := Finset.singleton_injective (hin1.symm.trans hin2)
  have hv_eq : v₁ = v₂ := Finset.singleton_injective (hout1.symm.trans hout2)
  subst u₂; subst v₂
  apply FinDigraph.ext
  · calc D₁.verts = (insert z D₁.verts).erase z := (Finset.erase_insert hw₁).symm
      _ = (insert z D₂.verts).erase z := by rw [← hvd₁, hvd₂]
      _ = D₂.verts := Finset.erase_insert hw₂
  · have hno1 : (u₁, z) ∉ D₁.arcs := fun h => hw₁ (D₁.snd_mem_verts h)
    have hno2 : (z, v₁) ∉ D₁.arcs := fun h => hw₁ (D₁.fst_mem_verts h)
    have hno3 : (u₁, z) ∉ D₂.arcs := fun h => hw₂ (D₂.snd_mem_verts h)
    have hno4 : (z, v₁) ∉ D₂.arcs := fun h => hw₂ (D₂.fst_mem_verts h)
    have hne_uw_wv : (u₁, z) ≠ (z, v₁) := fun h => by
      cases h; exact hw₁ (D₁.fst_mem_verts huv₁)
    have her : D₁.arcs.erase (u₁, v₁) = D₂.arcs.erase (u₁, v₁) := by
      calc D₁.arcs.erase (u₁, v₁)
          = ((insert (u₁, z) (insert (z, v₁) (D₁.arcs.erase (u₁, v₁)))).erase (u₁, z)).erase
              (z, v₁) := by
            rw [Finset.erase_insert (by
                  simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
                  exact ⟨hne_uw_wv, fun _ => hno1⟩),
                Finset.erase_insert (fun h => hno2 (Finset.mem_erase.mp h).2)]
        _ = ((insert (u₁, z) (insert (z, v₁) (D₂.arcs.erase (u₁, v₁)))).erase (u₁, z)).erase
              (z, v₁) := by rw [← had₁, had₂]
        _ = D₂.arcs.erase (u₁, v₁) := by
            rw [Finset.erase_insert (by
                  simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
                  exact ⟨hne_uw_wv, fun _ => hno3⟩),
                Finset.erase_insert (fun h => hno4 (Finset.mem_erase.mp h).2)]
    rw [← Finset.insert_erase huv₁, ← Finset.insert_erase huv₂, her]

/-- Suppressing any subdivision vertex `z ∉ V(A)` of a subdivision `B` of an out-tree `A` yields a
subdivision of `A`. -/
theorem IsSubdivisionOf.suppress_subdiv_vert {A B B' : FinDigraph V} (hA : A.IsOutTree)
    (hsub : IsSubdivisionOf B A) {z : V} (hzA : z ∉ A.verts)
    (hsup : IsSubdivStep B' B) (hBv : B.verts = insert z B'.verts) (hzB' : z ∉ B'.verts) :
    IsSubdivisionOf B' A := by
  induction hsub generalizing B' with
  | refl =>
    have hz_mem : z ∈ A.verts := hBv ▸ Finset.mem_insert_self _ _
    exact absurd hz_mem hzA
  | @tail B₁ B hsub₁ hstep₁ ih =>
    have hB₁_ot : B₁.IsOutTree := (IsSubdivisionOf.isOutTree hsub₁ hA).1
    obtain ⟨a, b, w, hab, hw, hBv₁, hBa₁⟩ := hstep₁
    by_cases hzw : z = w
    · subst w
      have hEq : B' = B₁ := eq_of_isSubdivStep_same_vert hsup
        ⟨a, b, z, hab, hw, hBv₁, hBa₁⟩ hBv hBv₁
      exact hEq ▸ hsub₁
    · have hzB₁ : z ∈ B₁.verts := by
        have hm : z ∈ insert w B₁.verts := hBv₁ ▸ hBv ▸ Finset.mem_insert_self _ _
        exact (Finset.mem_insert.mp hm).resolve_left hzw
      have ⟨_, _, hdeg₁, _⟩ := IsSubdivStep.degrees hab hw hBv₁ hBa₁
      obtain ⟨p, q, z', hpq, hz', hBv', hBa'⟩ := hsup
      have hz'_eq : z' = z := by
        have hm : z' ∈ insert z B'.verts := hBv ▸ hBv' ▸ Finset.mem_insert_self _ _
        exact (Finset.mem_insert.mp hm).resolve_right hz'
      subst z'
      have ⟨hinz, houtz, _, _⟩ := IsSubdivStep.degrees hpq hz' hBv' hBa'
      have hinz₁ : B₁.inDeg z = 1 := (hdeg₁ z hzB₁).1.symm.trans hinz
      have houtz₁ : B₁.outDeg z = 1 := (hdeg₁ z hzB₁).2.symm.trans houtz
      obtain ⟨B₁', hsup₁, hB₁'v⟩ := exists_suppress_of_deg_one_one hB₁_ot hzB₁ hinz₁ houtz₁
      have hB₁v_ins : B₁.verts = insert z B₁'.verts := by
        rw [hB₁'v, Finset.insert_erase hzB₁]
      have hzB₁' : z ∉ B₁'.verts := hB₁'v ▸ Finset.notMem_erase z B₁.verts
      have hsub₁' : IsSubdivisionOf B₁' A := ih hsup₁ hB₁v_ins hzB₁'
      obtain ⟨p₁, q₁, z₁, hp₁q₁, hz₁, hB₁v', hB₁a'⟩ := hsup₁
      have hz₁_eq : z₁ = z := by
        have hm : z₁ ∈ insert z B₁'.verts := hB₁v_ins ▸ hB₁v' ▸ Finset.mem_insert_self _ _
        exact (Finset.mem_insert.mp hm).resolve_right hz₁
      subst z₁
      have hwB₁' : w ∉ B₁'.verts := fun h => hw (hB₁v' ▸ Finset.mem_insert_of_mem h)
      have hB'v_eq : B'.verts = insert w B₁'.verts := by
        calc B'.verts = (insert z B'.verts).erase z := (Finset.erase_insert hzB').symm
          _ = (insert w B₁.verts).erase z := by rw [← hBv, hBv₁]
          _ = insert w (B₁.verts.erase z) := Finset.erase_insert_of_ne (Ne.symm hzw)
          _ = insert w B₁'.verts := by rw [hB₁'v]
      have hB₁_p₁z : (p₁, z) ∈ B₁.arcs := hB₁a' ▸ Finset.mem_insert_self _ _
      have hB₁_zq₁ : (z, q₁) ∈ B₁.arcs :=
        hB₁a' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hp₁_ne_z : p₁ ≠ z := B₁.loopless hB₁_p₁z
      have hq₁_ne_z : q₁ ≠ z := (B₁.loopless hB₁_zq₁).symm
      have hp₁_ne_w : p₁ ≠ w := fun h => hw (h ▸ B₁.fst_mem_verts hB₁_p₁z)
      have hq₁_ne_w : q₁ ≠ w := fun h => hw (h ▸ B₁.snd_mem_verts hB₁_zq₁)
      by_cases hab1 : (a, b) = (p₁, z)
      · obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj hab1
        subst a; subst b
        have hstep' : IsSubdivStep B₁' B' := by
          refine ⟨p₁, q₁, w, hp₁q₁, hwB₁', hB'v_eq, ?_⟩
          have hB_in_z : B.inNeighbors z = {w} := by
            ext u
            simp only [mem_inNeighbors, hBa₁, Finset.mem_insert, Finset.mem_erase,
              Finset.mem_singleton, ne_eq, Prod.mk.injEq]
            constructor
            · rintro (⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨hne, h3⟩)
              · exact absurd h2 hzw
              · rfl
              · rw [hB₁a'] at h3
                rcases Finset.mem_insert.mp h3 with h4 | h5
                · exact absurd ⟨congrArg Prod.fst h4, trivial⟩ hne
                · rcases Finset.mem_insert.mp h5 with h6 | h7
                  · exact absurd (congrArg Prod.snd h6) hq₁_ne_z.symm
                  · exact absurd (B₁'.snd_mem_verts (Finset.mem_erase.mp h7).2) hz₁
            · rintro rfl; exact Or.inr (Or.inl ⟨rfl, trivial⟩)
          have hB_out_z : B.outNeighbors z = {q₁} := by
            ext u
            simp only [mem_outNeighbors, hBa₁, Finset.mem_insert, Finset.mem_erase,
              Finset.mem_singleton, ne_eq, Prod.mk.injEq]
            constructor
            · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h3⟩)
              · exact absurd h1 hp₁_ne_z.symm
              · exact absurd h1 hzw
              · rw [hB₁a'] at h3
                rcases Finset.mem_insert.mp h3 with h4 | h5
                · exact absurd (congrArg Prod.fst h4) hp₁_ne_z.symm
                · rcases Finset.mem_insert.mp h5 with h6 | h7
                  · exact congrArg Prod.snd h6
                  · exact absurd (B₁'.fst_mem_verts (Finset.mem_erase.mp h7).2) hz₁
            · rintro rfl
              exact Or.inr (Or.inr ⟨fun ⟨h, _⟩ => hp₁_ne_z.symm h, hB₁_zq₁⟩)
          have hp_eq : p = w := by
            have hm : p ∈ B.inNeighbors z :=
              mem_inNeighbors.mpr (hBa' ▸ Finset.mem_insert_self _ _)
            rw [hB_in_z, Finset.mem_singleton] at hm; exact hm
          have hq_eq : q = q₁ := by
            have hm : q ∈ B.outNeighbors z :=
              mem_outNeighbors.mpr (hBa' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            rw [hB_out_z, Finset.mem_singleton] at hm; exact hm
          subst p; subst q
          ext ⟨x, y⟩
          have hB'iff : (x, y) ∈ B'.arcs ↔
              (x, y) = (w, q₁) ∨ ((x, y) ∈ B.arcs ∧ (x, y) ≠ (w, z) ∧ (x, y) ≠ (z, q₁)) := by
            constructor
            · intro hxy
              by_cases h1 : (x, y) = (w, q₁)
              · exact Or.inl h1
              · refine Or.inr ⟨hBa' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨h1, hxy⟩)),
                  fun h => by cases h; exact hz' (B'.snd_mem_verts hxy),
                  fun h => by cases h; exact hz' (B'.fst_mem_verts hxy)⟩
            · rintro (h | ⟨hxy, h1, h2⟩)
              · exact h ▸ hpq
              · rw [hBa'] at hxy
                rcases Finset.mem_insert.mp hxy with h3 | h4
                · exact absurd h3 h1
                · rcases Finset.mem_insert.mp h4 with h5 | h6
                  · exact absurd h5 h2
                  · exact (Finset.mem_erase.mp h6).2
          rw [hB'iff, hBa₁, hB₁a']
          simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨hne1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne2, hmem⟩⟩, hne3, hne4⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact absurd ⟨rfl, rfl⟩ hne3
            · exact absurd ⟨rfl, rfl⟩ hne1
            · exact absurd ⟨rfl, rfl⟩ hne4
            · exact Or.inr (Or.inr ⟨hne2, hmem⟩)
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne, hmem⟩)
            · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩,
                fun ⟨h, _⟩ => hp₁_ne_w h, fun ⟨_, h⟩ => hq₁_ne_w h.symm⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · refine Or.inr ⟨Or.inr (Or.inr ⟨fun ⟨_, h⟩ => hz₁ (h ▸ B₁'.snd_mem_verts hmem),
                Or.inr (Or.inr ⟨hne, hmem⟩)⟩),
                fun ⟨h, _⟩ => hwB₁' (h ▸ B₁'.fst_mem_verts hmem),
                fun ⟨h, _⟩ => hz₁ (h ▸ B₁'.fst_mem_verts hmem)⟩
        exact hsub₁'.tail hstep'
      · by_cases hab2 : (a, b) = (z, q₁)
        · obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj hab2
          subst a; subst b
          have hstep' : IsSubdivStep B₁' B' := by
            refine ⟨p₁, q₁, w, hp₁q₁, hwB₁', hB'v_eq, ?_⟩
            have hB_in_z : B.inNeighbors z = {p₁} := by
              ext u
              simp only [mem_inNeighbors, hBa₁, Finset.mem_insert, Finset.mem_erase,
                Finset.mem_singleton, ne_eq, Prod.mk.injEq]
              constructor
              · rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h3⟩)
                · exact absurd h2 hzw
                · exact absurd h2 hq₁_ne_z.symm
                · rw [hB₁a'] at h3
                  rcases Finset.mem_insert.mp h3 with h4 | h5
                  · exact congrArg Prod.fst h4
                  · rcases Finset.mem_insert.mp h5 with h6 | h7
                    · exact absurd (congrArg Prod.snd h6) hq₁_ne_z.symm
                    · exact absurd (B₁'.snd_mem_verts (Finset.mem_erase.mp h7).2) hz₁
              · rintro rfl
                exact Or.inr (Or.inr ⟨fun ⟨h, _⟩ => hp₁_ne_z h, hB₁_p₁z⟩)
            have hB_out_z : B.outNeighbors z = {w} := by
              ext u
              simp only [mem_outNeighbors, hBa₁, Finset.mem_insert, Finset.mem_erase,
                Finset.mem_singleton, ne_eq, Prod.mk.injEq]
              constructor
              · rintro (⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨hne, h3⟩)
                · rfl
                · exact absurd h1 hzw
                · rw [hB₁a'] at h3
                  rcases Finset.mem_insert.mp h3 with h4 | h5
                  · exact absurd (congrArg Prod.fst h4) hp₁_ne_z.symm
                  · rcases Finset.mem_insert.mp h5 with h6 | h7
                    · exact absurd ⟨trivial, congrArg Prod.snd h6⟩ hne
                    · exact absurd (B₁'.fst_mem_verts (Finset.mem_erase.mp h7).2) hz₁
              · rintro rfl; exact Or.inl ⟨trivial, rfl⟩
            have hp_eq : p = p₁ := by
              have hm : p ∈ B.inNeighbors z :=
                mem_inNeighbors.mpr (hBa' ▸ Finset.mem_insert_self _ _)
              rw [hB_in_z, Finset.mem_singleton] at hm; exact hm
            have hq_eq : q = w := by
              have hm : q ∈ B.outNeighbors z :=
                mem_outNeighbors.mpr (hBa' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              rw [hB_out_z, Finset.mem_singleton] at hm; exact hm
            subst p; subst q
            ext ⟨x, y⟩
            have hB'iff : (x, y) ∈ B'.arcs ↔
                (x, y) = (p₁, w) ∨ ((x, y) ∈ B.arcs ∧ (x, y) ≠ (p₁, z) ∧ (x, y) ≠ (z, w)) := by
              constructor
              · intro hxy
                by_cases h1 : (x, y) = (p₁, w)
                · exact Or.inl h1
                · refine Or.inr ⟨hBa' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_erase.mpr ⟨h1, hxy⟩)),
                    fun h => by cases h; exact hz' (B'.snd_mem_verts hxy),
                    fun h => by cases h; exact hz' (B'.fst_mem_verts hxy)⟩
              · rintro (h | ⟨hxy, h1, h2⟩)
                · exact h ▸ hpq
                · rw [hBa'] at hxy
                  rcases Finset.mem_insert.mp hxy with h3 | h4
                  · exact absurd h3 h1
                  · rcases Finset.mem_insert.mp h4 with h5 | h6
                    · exact absurd h5 h2
                    · exact (Finset.mem_erase.mp h6).2
            rw [hB'iff, hBa₁, hB₁a']
            simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
            constructor
            · rintro (⟨rfl, rfl⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨hne1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne2, hmem⟩⟩, hne3, hne4⟩)
              · exact Or.inl ⟨rfl, rfl⟩
              · exact absurd ⟨rfl, rfl⟩ hne4
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact absurd ⟨rfl, rfl⟩ hne3
              · exact absurd ⟨rfl, rfl⟩ hne1
              · exact Or.inr (Or.inr ⟨hne2, hmem⟩)
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne, hmem⟩)
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩),
                  fun ⟨h, _⟩ => hp₁_ne_w h.symm, fun ⟨h, _⟩ => hzw h.symm⟩
              · refine Or.inr ⟨Or.inr (Or.inr ⟨fun ⟨h, _⟩ => hz₁ (h ▸ B₁'.fst_mem_verts hmem),
                  Or.inr (Or.inr ⟨hne, hmem⟩)⟩),
                  fun ⟨_, h⟩ => hz₁ (h ▸ B₁'.snd_mem_verts hmem),
                  fun ⟨h, _⟩ => hz₁ (h ▸ B₁'.fst_mem_verts hmem)⟩
          exact hsub₁'.tail hstep'
        · have hab_B₁' : (a, b) ∈ B₁'.arcs ∧ (a, b) ≠ (p₁, q₁) := by
            rw [hB₁a'] at hab
            rcases Finset.mem_insert.mp hab with h1 | h2
            · exact absurd h1 hab1
            · rcases Finset.mem_insert.mp h2 with h3 | h4
              · exact absurd h3 hab2
              · exact (Finset.mem_erase.mp h4).symm
          have ha_ne_z : a ≠ z := fun h => hz₁ (h ▸ B₁'.fst_mem_verts hab_B₁'.1)
          have hb_ne_z : b ≠ z := fun h => hz₁ (h ▸ B₁'.snd_mem_verts hab_B₁'.1)
          have hB_in_z : B.inNeighbors z = {p₁} := by
            ext u
            simp only [mem_inNeighbors, hBa₁, Finset.mem_insert, Finset.mem_erase,
              Finset.mem_singleton, ne_eq, Prod.mk.injEq]
            constructor
            · rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h3⟩)
              · exact absurd h2 hzw
              · exact absurd h2 hb_ne_z.symm
              · rw [hB₁a'] at h3
                rcases Finset.mem_insert.mp h3 with h4 | h5
                · exact congrArg Prod.fst h4
                · rcases Finset.mem_insert.mp h5 with h6 | h7
                  · exact absurd (congrArg Prod.snd h6) hq₁_ne_z.symm
                  · exact absurd (B₁'.snd_mem_verts (Finset.mem_erase.mp h7).2) hz₁
            · rintro rfl
              exact Or.inr (Or.inr ⟨fun ⟨h1, h2⟩ => hab1 (Prod.ext h1.symm h2.symm), hB₁_p₁z⟩)
          have hB_out_z : B.outNeighbors z = {q₁} := by
            ext u
            simp only [mem_outNeighbors, hBa₁, Finset.mem_insert, Finset.mem_erase,
              Finset.mem_singleton, ne_eq, Prod.mk.injEq]
            constructor
            · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h3⟩)
              · exact absurd h1 ha_ne_z.symm
              · exact absurd h1 hzw
              · rw [hB₁a'] at h3
                rcases Finset.mem_insert.mp h3 with h4 | h5
                · exact absurd (congrArg Prod.fst h4) hp₁_ne_z.symm
                · rcases Finset.mem_insert.mp h5 with h6 | h7
                  · exact congrArg Prod.snd h6
                  · exact absurd (B₁'.fst_mem_verts (Finset.mem_erase.mp h7).2) hz₁
            · rintro rfl
              exact Or.inr (Or.inr ⟨fun ⟨h1, h2⟩ => hab2 (Prod.ext h1.symm h2.symm), hB₁_zq₁⟩)
          have hp_eq : p = p₁ := by
            have hm : p ∈ B.inNeighbors z :=
              mem_inNeighbors.mpr (hBa' ▸ Finset.mem_insert_self _ _)
            rw [hB_in_z, Finset.mem_singleton] at hm; exact hm
          have hq_eq : q = q₁ := by
            have hm : q ∈ B.outNeighbors z :=
              mem_outNeighbors.mpr (hBa' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            rw [hB_out_z, Finset.mem_singleton] at hm; exact hm
          subst p; subst q
          have hstep' : IsSubdivStep B₁' B' := by
            refine ⟨a, b, w, hab_B₁'.1, hwB₁', hB'v_eq, ?_⟩
            ext ⟨x, y⟩
            have hB'iff : (x, y) ∈ B'.arcs ↔
                (x, y) = (p₁, q₁) ∨ ((x, y) ∈ B.arcs ∧ (x, y) ≠ (p₁, z) ∧ (x, y) ≠ (z, q₁)) := by
              constructor
              · intro hxy
                by_cases h1 : (x, y) = (p₁, q₁)
                · exact Or.inl h1
                · refine Or.inr ⟨hBa' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_erase.mpr ⟨h1, hxy⟩)),
                    fun h => by cases h; exact hz' (B'.snd_mem_verts hxy),
                    fun h => by cases h; exact hz' (B'.fst_mem_verts hxy)⟩
              · rintro (h | ⟨hxy, h1, h2⟩)
                · exact h ▸ hpq
                · rw [hBa'] at hxy
                  rcases Finset.mem_insert.mp hxy with h3 | h4
                  · exact absurd h3 h1
                  · rcases Finset.mem_insert.mp h4 with h5 | h6
                    · exact absurd h5 h2
                    · exact (Finset.mem_erase.mp h6).2
            rw [hB'iff, hBa₁, hB₁a']
            simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
            constructor
            · rintro (⟨rfl, rfl⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨hne1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne2, hmem⟩⟩, hne3, hne4⟩)
              · exact Or.inr (Or.inr ⟨fun ⟨h1, h2⟩ => hab_B₁'.2 (Prod.ext h1.symm h2.symm), hp₁q₁⟩)
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact absurd ⟨rfl, rfl⟩ hne3
              · exact absurd ⟨rfl, rfl⟩ hne4
              · exact Or.inr (Or.inr ⟨hne1, hmem⟩)
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne, hmem⟩)
              · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩,
                  fun ⟨_, h⟩ => hzw h.symm, fun ⟨h, _⟩ => ha_ne_z h⟩
              · exact Or.inr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩),
                  fun ⟨_, h⟩ => hb_ne_z h, fun ⟨h, _⟩ => hzw h.symm⟩
              · by_cases hpq' : x = p₁ ∧ y = q₁
                · exact Or.inl hpq'
                · refine Or.inr ⟨Or.inr (Or.inr ⟨hne, Or.inr (Or.inr ⟨hpq', hmem⟩)⟩),
                    fun ⟨_, h⟩ => hz₁ (h ▸ B₁'.snd_mem_verts hmem),
                    fun ⟨h, _⟩ => hz₁ (h ▸ B₁'.fst_mem_verts hmem)⟩
          exact hsub₁'.tail hstep'

/-- Suppressing a degree-`(1, 1)` vertex `x` in `D₂` pulls back across a leaf-respecting
isomorphism `ι : D₁ ≃ D₂` to suppressing `ι⁻¹(x)` in `D₁`. -/
theorem IsLeafRespectingIso.pullback_suppress {D₁ D₂ D₂' : FinDigraph V} {ι : V → V}
    (hι : IsLeafRespectingIso D₁ D₂ ι) (hD₁ : D₁.IsOutTree)
    {x : V} (hx : x ∈ D₂.verts) (hsup : IsSubdivStep D₂' D₂)
    (hD₂v : D₂.verts = insert x D₂'.verts) (hxD₂' : x ∉ D₂'.verts) :
    ∃ (D₁' : FinDigraph V) (z : V),
      z ∈ D₁.verts ∧ ι z = x ∧
      IsSubdivStep D₁' D₁ ∧ D₁.verts = insert z D₁'.verts ∧ z ∉ D₁'.verts ∧
      IsLeafRespectingIso D₁' D₂' ι := by
  obtain ⟨u₂, v₂, w₂, hu₂v₂, hw₂, hD₂v', hD₂a'⟩ := hsup
  have hw₂_eq : w₂ = x := by
    have hm : w₂ ∈ insert x D₂'.verts := hD₂v ▸ hD₂v' ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hm).resolve_right hw₂
  subst w₂
  obtain ⟨z, hz, hιz⟩ := hι.surjOn hx
  have ⟨hinx, houtx, _, hL2⟩ := IsSubdivStep.degrees hu₂v₂ hw₂ hD₂v' hD₂a'
  have hinz : D₁.inDeg z = 1 := by rw [← hι.inDeg_eq hz, hιz, hinx]
  have houtz : D₁.outDeg z = 1 := by rw [← hι.outDeg_eq hz, hιz, houtx]
  obtain ⟨D₁', hsup₁, hD₁'v⟩ := exists_suppress_of_deg_one_one hD₁ hz hinz houtz
  have hD₁v_ins : D₁.verts = insert z D₁'.verts := by rw [hD₁'v, Finset.insert_erase hz]
  have hzD₁' : z ∉ D₁'.verts := hD₁'v ▸ Finset.notMem_erase z D₁.verts
  obtain ⟨u₁, v₁, w₁, hu₁v₁, hw₁, hD₁v', hD₁a'⟩ := hsup₁
  have hw₁_eq : w₁ = z := by
    have hm : w₁ ∈ insert z D₁'.verts := hD₁v_ins ▸ hD₁v' ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hm).resolve_right hw₁
  subst w₁
  have ⟨_, _, _, hL1⟩ := IsSubdivStep.degrees hu₁v₁ hw₁ hD₁v' hD₁a'
  have hιu₁ : ι u₁ = u₂ := by
    have hu₁z : (u₁, z) ∈ D₁.arcs := hD₁a' ▸ Finset.mem_insert_self _ _
    have hmem : (ι u₁, x) ∈ D₂.arcs :=
      hιz ▸ (hι.map_arc_iff u₁ (D₁.fst_mem_verts hu₁z) z hz).mpr hu₁z
    rw [hD₂a'] at hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact congrArg Prod.fst h1
    · rcases Finset.mem_insert.mp h2 with h3 | h4
      · cases h3; exact absurd (D₂'.snd_mem_verts hu₂v₂) hw₂
      · exact absurd (D₂'.snd_mem_verts (Finset.mem_erase.mp h4).2) hw₂
  have hιv₁ : ι v₁ = v₂ := by
    have hz_v₁ : (z, v₁) ∈ D₁.arcs :=
      hD₁a' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hmem : (x, ι v₁) ∈ D₂.arcs :=
      hιz ▸ (hι.map_arc_iff z hz v₁ (D₁.snd_mem_verts hz_v₁)).mpr hz_v₁
    rw [hD₂a'] at hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · cases h1; exact absurd (D₂'.fst_mem_verts hu₂v₂) hw₂
    · rcases Finset.mem_insert.mp h2 with h3 | h4
      · exact congrArg Prod.snd h3
      · exact absurd (D₂'.fst_mem_verts (Finset.mem_erase.mp h4).2) hw₂
  have hsub₁_sub : D₁'.verts ⊆ D₁.verts := fun a ha => hD₁v' ▸ Finset.mem_insert_of_mem ha
  refine ⟨D₁', z, hz, hιz, ⟨u₁, v₁, z, hu₁v₁, hw₁, hD₁v', hD₁a'⟩, hD₁v_ins, hzD₁', ?_⟩
  refine ⟨by rw [← hL1, ← hL2, hι.leaves_eq], ?_, hι.injOn.mono (Finset.coe_subset.mpr hsub₁_sub),
    ?_, ?_, fun ℓ hℓ => hι.leaf_id ℓ (hL1.symm ▸ hℓ)⟩
  · intro a ha
    have haD₁ : a ∈ D₁.verts := hsub₁_sub ha
    have ha_ne : a ≠ z := fun h => hw₁ (h ▸ ha)
    have hne : ι a ≠ x := fun h => ha_ne (hι.injOn haD₁ hz (h.trans hιz.symm))
    exact (Finset.mem_insert.mp (hD₂v' ▸ hι.mapsTo a haD₁)).resolve_left hne
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := hι.surjOn (hD₂v' ▸ Finset.mem_insert_of_mem hy)
    have haw : a ≠ z := fun h => hw₂ (hιz ▸ h ▸ hy)
    exact ⟨a, (Finset.mem_insert.mp (hD₁v' ▸ ha)).resolve_left haw, rfl⟩
  · intro a ha b hb
    have ha_ne : a ≠ z := fun h => hw₁ (h ▸ ha)
    have hb_ne : b ≠ z := fun h => hw₁ (h ▸ hb)
    have hιa_ne : ι a ≠ x := fun h => ha_ne (hι.injOn (hsub₁_sub ha) hz (h.trans hιz.symm))
    have hιb_ne : ι b ≠ x := fun h => hb_ne (hι.injOn (hsub₁_sub hb) hz (h.trans hιz.symm))
    by_cases h1 : a = u₁ ∧ b = v₁
    · rcases h1 with ⟨rfl, rfl⟩
      rw [hιu₁, hιv₁]; exact iff_of_true hu₂v₂ hu₁v₁
    · have h2 : ¬ (ι a = u₂ ∧ ι b = v₂) := by
        rintro ⟨he1, he2⟩
        exact h1 ⟨hι.injOn (hsub₁_sub ha) (hsub₁_sub (D₁'.fst_mem_verts hu₁v₁))
            (he1.trans hιu₁.symm),
          hι.injOn (hsub₁_sub hb) (hsub₁_sub (D₁'.snd_mem_verts hu₁v₁))
            (he2.trans hιv₁.symm)⟩
      have hiff := hι.map_arc_iff a (hsub₁_sub ha) b (hsub₁_sub hb)
      rw [hD₂a', hD₁a'] at hiff
      simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq,
        hιa_ne, hιb_ne, ha_ne, hb_ne, false_and, and_false, false_or, h1, h2,
        not_false_eq_true, true_and] at hiff
      exact hiff

/-! ### Lemma 8 (`lem:binressd`): In-Splitting Preserves Firm and Soft Display -/

/-- Gunawan's Proposition 3.9 (single in-split step): for any phylogenetic network `N`, single
in-splitting step `IsInSplitStep N N'`, and phylogenetic tree `T`, `N` firmly displays `T` iff `N'`
firmly displays `T`. -/
theorem firmlyDisplays_iff_of_inSplitStep [Infinite V] {N N' T : FinDigraph V}
    (_hN : N.IsNetwork) (hT : T.IsTree) (hs : IsInSplitStep N N') :
    FirmlyDisplays N T ↔ FirmlyDisplays N' T := by
  obtain ⟨v, u, w, x, hv, hd, huv, hwv, huw, hx, hv', ha'⟩ := hs
  have ⟨_, houtx, _, _, _, hleaves, _⟩ :=
    IsInSplitStep.preserves hv hd huv hwv huw hx hv' ha'
  have hN'L : N'.leaves = N.leaves := hleaves
  have hT_no11 : ∀ z ∈ T.verts, ¬ (T.inDeg z = 1 ∧ T.outDeg z = 1) := by
    intro z hz ⟨hin1, hout1⟩
    by_cases hzr : z = T.root hT.isNetwork.isRooted
    · have := T.inDeg_root hT.isNetwork.isRooted; rw [hzr] at hin1; omega
    · rcases hT.isNetwork.nonroot_deg z hz hzr with ⟨_, hno⟩ | ⟨_, hni⟩
      · exact hno hout1
      · exact hni hin1
  constructor
  · rintro ⟨T', N₀, ι, hsub, hlm, hι⟩
    have hT'_ot : T'.IsOutTree := (hsub.isOutTree hT.isOutTree).1
    have hN₀_ot : N₀.IsOutTree := hι.isOutTree hT'_ot
    have h_not_both : ¬ ((u, v) ∈ N₀.arcs ∧ (w, v) ∈ N₀.arcs) := by
      rintro ⟨h1, h2⟩
      have hcard : 2 ≤ N₀.inDeg v := by
        rw [inDeg]
        exact (Finset.card_pair huw).symm.trans_le (Finset.card_le_card fun a ha => by
          rcases Finset.mem_insert.mp ha with rfl | h
          · exact mem_inNeighbors.mpr h1
          · exact mem_inNeighbors.mpr (Finset.mem_singleton.mp h ▸ h2))
      have := hN₀_ot.inDeg_le_one v (N₀.snd_mem_verts h1)
      omega
    have hsub_with : ∀ p : V, (p, v) ∈ N₀.arcs → (p, x) ∈ N'.arcs →
        ((u, v) ∉ N₀.arcs ∨ p = u) → ((w, v) ∉ N₀.arcs ∨ p = w) → FirmlyDisplays N' T := by
      intro p hpv hpx hnu hnw
      have hxN₀ : x ∉ N₀.verts := fun h => hx (hlm.isSubdigraph.verts_subset h)
      let N₀' : FinDigraph V := subdivArc N₀ p v x hpv hxN₀
      have hstepN : IsSubdivStep N₀ N₀' := isSubdivStep_subdivArc hpv hxN₀
      have hN₀'v : N₀'.verts = insert x N₀.verts := subdivArc_verts hpv hxN₀
      have hN₀'a : N₀'.arcs = insert (p, x) (insert (x, v) (N₀.arcs.erase (p, v))) :=
        subdivArc_arcs hpv hxN₀
      have hLN₀' : N₀'.leaves = N₀.leaves := (IsSubdivStep.degrees hpv hxN₀ hN₀'v hN₀'a).2.2.2
      have hlm' : N₀'.IsLeafMonotoneSubdigraph N' := by
        refine ⟨⟨?_, ?_⟩, by rw [hLN₀', hN'L]; exact hlm.leaves_subset⟩
        · intro a ha
          rw [hN₀'v] at ha
          rcases Finset.mem_insert.mp ha with rfl | ha0
          · exact hv' ▸ Finset.mem_insert_self _ _
          · exact hv' ▸ Finset.mem_insert_of_mem (hlm.isSubdigraph.verts_subset ha0)
        · intro e he
          rw [hN₀'a] at he
          rcases Finset.mem_insert.mp he with rfl | h2
          · exact hpx
          · rcases Finset.mem_insert.mp h2 with rfl | h4
            · exact ha' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_self _ _))
            · obtain ⟨hne, he0⟩ := Finset.mem_erase.mp h4
              have hne_u : e ≠ (u, v) := fun heq => by
                rcases hnu with hno | rfl
                · exact hno (heq ▸ he0)
                · exact hne heq
              have hne_w : e ≠ (w, v) := fun heq => by
                rcases hnw with hno | rfl
                · exact hno (heq ▸ he0)
                · exact hne heq
              exact ha' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                  ⟨hne_w, Finset.mem_erase.mpr ⟨hne_u, hlm.isSubdigraph.arcs_subset he0⟩⟩)))
      obtain ⟨T'', ι', hstepT, hι', _⟩ := hι.pullback_subdivStep hstepN
      exact ⟨T'', N₀', ι', hsub.tail hstepT, hlm', hι'⟩
    by_cases hu0 : (u, v) ∈ N₀.arcs
    · exact hsub_with u hu0 (ha' ▸ Finset.mem_insert_self _ _) (Or.inr rfl)
        (Or.inl fun hw0 => h_not_both ⟨hu0, hw0⟩)
    · by_cases hw0 : (w, v) ∈ N₀.arcs
      · exact hsub_with w hw0 (ha' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          (Or.inl hu0) (Or.inr rfl)
      · refine ⟨T', N₀, ι, hsub, ⟨⟨fun a ha => hv' ▸ Finset.mem_insert_of_mem
            (hlm.isSubdigraph.verts_subset ha), fun e he => ha' ▸ Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨fun h => hw0 (h ▸ he), Finset.mem_erase.mpr
                ⟨fun h => hu0 (h ▸ he), hlm.isSubdigraph.arcs_subset he⟩⟩)))⟩,
          hN'L.symm ▸ hlm.leaves_subset⟩, hι⟩
  · rintro ⟨T', N₀', ι, hsub, hlm, hι⟩
    obtain ⟨hT'_ot, _, hT'_root⟩ := hsub.isOutTree hT.isOutTree
    have hN₀'_ot : N₀'.IsOutTree := hι.isOutTree hT'_ot
    by_cases hx0 : x ∈ N₀'.verts
    · have hx_nl : x ∉ N₀'.leaves := fun h =>
        hx (mem_leaves.mp (hN'L ▸ hlm.leaves_subset h)).1
      have hout_pos : 0 < N₀'.outDeg x := by
        by_contra h0
        have hEq0 : N₀'.outDeg x = 0 := by omega
        exact hx_nl (mem_leaves.mpr ⟨hx0, hEq0⟩)
      have hout_le : N₀'.outDeg x ≤ 1 := by
        rw [← houtx]
        exact Finset.card_le_card fun a ha =>
          mem_outNeighbors.mpr (hlm.isSubdigraph.arcs_subset (mem_outNeighbors.mp ha))
      have hout1 : N₀'.outDeg x = 1 := by omega
      have hroot_ge2 : 2 ≤ N₀'.outDeg (N₀'.root hN₀'_ot.isRooted) := by
        obtain ⟨_, hdeg_eq⟩ := hT'_root hT'_ot.isRooted
        have hr_map : ι (T'.root hT'_ot.isRooted) = N₀'.root hN₀'_ot.isRooted := by
          refine N₀'.eq_root_of_isRoot hN₀'_ot.isRooted ⟨hι.mapsTo _ (T'.root_mem_verts _), ?_⟩
          rw [hι.inDeg_eq (T'.root_mem_verts _)]; exact T'.inDeg_root _
        rw [← hr_map, hι.outDeg_eq (T'.root_mem_verts _), hdeg_eq]
        have hrT : T.root hT.isOutTree.isRooted = T.root hT.isNetwork.isRooted :=
          T.eq_root_of_isRoot hT.isNetwork.isRooted (T.root_isRoot hT.isOutTree.isRooted)
        rw [hrT]; exact hT.isNetwork.root_outDeg
      have hx_ne_r : x ≠ N₀'.root hN₀'_ot.isRooted := fun h => by rw [h] at hout1; omega
      have hin1 : N₀'.inDeg x = 1 := hN₀'_ot.inDeg_eq_one hx0 hx_ne_r
      obtain ⟨N₀, hsupN, hN₀v⟩ := exists_suppress_of_deg_one_one hN₀'_ot hx0 hin1 hout1
      have hN₀'v : N₀'.verts = insert x N₀.verts := by rw [hN₀v, Finset.insert_erase hx0]
      have hxN₀ : x ∉ N₀.verts := hN₀v ▸ Finset.notMem_erase x N₀'.verts
      obtain ⟨T'', z, hz, hιz, hsupT, hT'v, hzT'', hι'⟩ :=
        hι.pullback_suppress hT'_ot hx0 hsupN hN₀'v hxN₀
      have hz_not_T : z ∉ T.verts := by
        intro hzT
        have hdeg_pres : ∀ {A B : FinDigraph V}, IsSubdivisionOf B A →
            ∀ y ∈ A.verts, B.inDeg y = A.inDeg y ∧ B.outDeg y = A.outDeg y := by
          intro A B hs'
          induction hs' with
          | refl => intro _ _; exact ⟨rfl, rfl⟩
          | @tail C _ h1 hstep ih =>
            intro y hy
            obtain ⟨a, b, c, hab, hc, hvc, hac⟩ := hstep
            have hmem : y ∈ C.verts := by
              have hsub_v : ∀ {P Q : FinDigraph V}, IsSubdivisionOf Q P → P.verts ⊆ Q.verts := by
                intro P Q h
                induction h with
                | refl => exact Finset.Subset.refl _
                | tail _ hs'' ih' =>
                  obtain ⟨_, _, _, _, _, hqv, _⟩ := hs''
                  exact ih'.trans (fun t ht => hqv ▸ Finset.mem_insert_of_mem ht)
              exact hsub_v h1 hy
            have hdeg := (IsSubdivStep.degrees hab hc hvc hac).2.2.1 y hmem
            exact ⟨hdeg.1.trans (ih y hy).1, hdeg.2.trans (ih y hy).2⟩
        have ⟨hi, ho⟩ := hdeg_pres hsub z hzT
        have hinz : T'.inDeg z = 1 := by rw [← hι.inDeg_eq hz, hιz, hin1]
        have houtz : T'.outDeg z = 1 := by rw [← hι.outDeg_eq hz, hιz, hout1]
        exact hT_no11 z hzT ⟨hi.symm.trans hinz, ho.symm.trans houtz⟩
      have hsub'' : IsSubdivisionOf T'' T :=
        hsub.suppress_subdiv_vert hT.isOutTree hz_not_T hsupT hT'v hzT''
      obtain ⟨p, q, x', hpq, hx', hN₀'v', hN₀'a'⟩ := hsupN
      have hx'_eq : x' = x := by
        have hm : x' ∈ insert x N₀.verts := hN₀'v ▸ hN₀'v' ▸ Finset.mem_insert_self _ _
        exact (Finset.mem_insert.mp hm).resolve_right hx'
      subst x'
      have hLN₀ : N₀.leaves = N₀'.leaves := (IsSubdivStep.degrees hpq hx' hN₀'v' hN₀'a').2.2.2.symm
      have hp_in : p = u ∨ p = w := by
        have hpx : (p, x) ∈ N'.arcs :=
          hlm.isSubdigraph.arcs_subset (hN₀'a' ▸ Finset.mem_insert_self _ _)
        rw [ha'] at hpx
        rcases Finset.mem_insert.mp hpx with h1 | h2
        · exact Or.inl (congrArg Prod.fst h1)
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · exact Or.inr (congrArg Prod.fst h3)
          · rcases Finset.mem_insert.mp h4 with h5 | h6
            · cases h5; exact absurd hv hx
            · exact absurd (N.snd_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2) hx
      have hq_eq : q = v := by
        have hxq : (x, q) ∈ N'.arcs := hlm.isSubdigraph.arcs_subset
          (hN₀'a' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        rw [ha'] at hxq
        rcases Finset.mem_insert.mp hxq with h1 | h2
        · cases h1; exact absurd (N.fst_mem_verts huv) hx
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3; exact absurd (N.fst_mem_verts hwv) hx
          · rcases Finset.mem_insert.mp h4 with h5 | h6
            · exact congrArg Prod.snd h5
            · exact absurd (N.fst_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2) hx
      have hlmN : N₀.IsLeafMonotoneSubdigraph N := by
        refine ⟨⟨?_, ?_⟩, by rw [hLN₀, ← hN'L]; exact hlm.leaves_subset⟩
        · intro a ha
          have ha_ne : a ≠ x := fun h => hx' (h ▸ ha)
          exact (Finset.mem_insert.mp (hv' ▸ hlm.isSubdigraph.verts_subset
            (hN₀'v' ▸ Finset.mem_insert_of_mem ha))).resolve_left ha_ne
        · intro e he
          by_cases hepq : e = (p, q)
          · rw [hepq, hq_eq]
            rcases hp_in with rfl | rfl
            · exact huv
            · exact hwv
          · have heN' : e ∈ N'.arcs := hlm.isSubdigraph.arcs_subset
              (hN₀'a' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hepq, he⟩)))
            have h1 : e.1 ≠ x := fun h => hx' (h ▸ N₀.fst_mem_verts he)
            have h2 : e.2 ≠ x := fun h => hx' (h ▸ N₀.snd_mem_verts he)
            rw [ha'] at heN'
            rcases Finset.mem_insert.mp heN' with h3 | h4
            · exact absurd (congrArg Prod.snd h3) h2
            · rcases Finset.mem_insert.mp h4 with h5 | h6
              · exact absurd (congrArg Prod.snd h5) h2
              · rcases Finset.mem_insert.mp h6 with h7 | h8
                · exact absurd (congrArg Prod.fst h7) h1
                · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h8).2).2
      exact ⟨T'', N₀, ι, hsub'', hlmN, hι'⟩
    · refine ⟨T', N₀', ι, hsub, ⟨⟨?_, ?_⟩, hN'L ▸ hlm.leaves_subset⟩, hι⟩
      · intro a ha
        have hne : a ≠ x := fun h => hx0 (h ▸ ha)
        exact (Finset.mem_insert.mp (hv' ▸ hlm.isSubdigraph.verts_subset ha)).resolve_left hne
      · intro e he
        have heN' : e ∈ N'.arcs := hlm.isSubdigraph.arcs_subset he
        have h1 : e.1 ≠ x := fun h => hx0 (h ▸ N₀'.fst_mem_verts he)
        have h2 : e.2 ≠ x := fun h => hx0 (h ▸ N₀'.snd_mem_verts he)
        rw [ha'] at heN'
        rcases Finset.mem_insert.mp heN' with h3 | h4
        · exact absurd (congrArg Prod.snd h3) h2
        · rcases Finset.mem_insert.mp h4 with h5 | h6
          · exact absurd (congrArg Prod.snd h5) h2
          · rcases Finset.mem_insert.mp h6 with h7 | h8
            · exact absurd (congrArg Prod.fst h7) h1
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h8).2).2

/-- A sequence of in-splitting steps preserves `FirmlyDisplays` for any tree `T`. -/
theorem firmlyDisplays_iff_of_inSplits [Infinite V] {N N' T : FinDigraph V}
    (hN : N.IsNetwork) (hT : T.IsTree) (hsteps : Relation.ReflTransGen IsInSplitStep N N') :
    FirmlyDisplays N T ↔ FirmlyDisplays N' T := by
  induction hsteps with
  | refl => exact Iff.rfl
  | @tail M₁ M₂ h1 hstep ih =>
    have hM₁ : M₁.IsNetwork := by
      clear ih hstep
      induction h1 with
      | refl => exact hN
      | tail _ hs ih1 => exact (hs.isNetwork ih1).1
    exact ih.trans (firmlyDisplays_iff_of_inSplitStep hM₁ hT hstep)

/-- **Lemma 8 — "Firmly" Part (`lem:binressd`, Gunawan Prop. 3.9, `main.tex:1054-1060`)**:
For any network `N`, binary in-resolution `N'` of `N`, and tree `T`, `N` firmly displays `T` if
and only if `N'` firmly displays `T`. -/
theorem firmlyDisplays_iff_of_binaryInResolution [Infinite V] {N N' T : FinDigraph V}
    (hN : N.IsNetwork) (hT : T.IsTree) (hres : IsBinaryInResolution N' N) :
    FirmlyDisplays N T ↔ FirmlyDisplays N' T :=
  firmlyDisplays_iff_of_inSplits hN hT hres.steps

/-- **Lemma 8 — "Softly" Part (`lem:binressd`, `main.tex:1054-1060, 1513-1533`)**: For any network
`N` with `Δ⁺(N) ≤ 2`, binary in-resolution `N'` of `N`, and tree `T`, `N` softly displays `T` if
and only if `N'` softly displays `T`. -/
theorem softlyDisplays_iff_of_binaryInResolution [Infinite V] {N N' T : FinDigraph V}
    (hN : N.IsNetwork) (hmax : N.maxOutDeg ≤ 2) (hT : T.IsTree)
    (hres : IsBinaryInResolution N' N) :
    SoftlyDisplays N T ↔ SoftlyDisplays N' T := by
  obtain ⟨hN'_net, _, hN'_maxOut⟩ := hres.isNetwork hN
  have hN'_bin : N'.IsBinary := ⟨hres.maxInDeg_le, hN'_maxOut ▸ hmax⟩
  constructor
  · rintro ⟨N'', T', ⟨M, hMin, hMout⟩, hTres, hfd⟩
    obtain ⟨_, _, hM_maxOut⟩ := hMin.isNetwork hN
    have hN''_eq_M : N'' = M := by
      cases hMout.steps using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hs _ _ =>
        obtain ⟨v, _, _, _, hv, hd, _⟩ := hs
        have := (outDeg_le_maxOutDeg hv).trans (hM_maxOut ▸ hmax)
        omega
    subst hN''_eq_M
    obtain ⟨hT'_tree, _, _⟩ := hTres.isTree hT
    have hfd_N : FirmlyDisplays N T' :=
      (firmlyDisplays_iff_of_binaryInResolution hN hT'_tree hMin).mpr hfd
    have hfd_N' : FirmlyDisplays N' T' :=
      (firmlyDisplays_iff_of_binaryInResolution hN hT'_tree hres).mp hfd_N
    exact ⟨N', T', (isBinaryResolution_iff_eq_of_isBinary hN'_bin).mpr rfl, hTres, hfd_N'⟩
  · rintro ⟨N'', T', hN''res, hTres, hfd⟩
    have hEq : N'' = N' := (isBinaryResolution_iff_eq_of_isBinary hN'_bin).mp hN''res
    subst hEq
    exact ⟨N'', T', ⟨N'', hres, ⟨.refl, hN'_bin.maxOutDeg_le⟩⟩, hTres, hfd⟩

end Papers.arxiv_2511_20771
