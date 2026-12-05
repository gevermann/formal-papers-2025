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

public import Papers.arxiv_2511_20771.StretchOutSplit
public import Papers.arxiv_2511_20771.StretchRouting

/-!
# Lifting Binary Out-Resolution Embeddings into Single-Vertex Stretch Gadgets

Proves the reverse direction (`←`) of single-vertex Lemma 11 (`lem:strfdiffoutfd`):
`firmlyDisplays_stretchStep_of_outSplitsAt`. Given a sequence of out-splits at `v` yielding `M`
with `M.outDeg v = 2`, any leaf-monotone subdigraph `D ⊆ M` witnessing `FirmlyDisplays M T` lifts
through `exists_embed_binaryTree_in_stretchGadget` to witness `FirmlyDisplays N' T` for the
single-vertex stretch `StretchStep N N'` at `v`.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

variable {V : Type*} [DecidableEq V]

/-- **Single-Vertex Lemma 11 (`←` direction)**: If `M` arises from `N` by resolving `hs.v` into a
binary out-tree (`M.outDeg hs.v = 2`) and `M` firmly displays `T`, then the single-vertex stretch
`N'` (`hs : StretchStep N N'`) firmly displays `T`. -/
theorem firmlyDisplays_stretchStep_of_outSplitsAt [Infinite V] {N N' M T : FinDigraph V}
    (hN : N.IsNetwork) (hs : StretchStep N N') (_hT : T.IsTree)
    (hsteps : Relation.ReflTransGen (IsOutSplitStepAt hs.v) N M) (hMv : M.outDeg hs.v = 2)
    (hfd : FirmlyDisplays M T) : FirmlyDisplays N' T := by
  have hdN : 3 ≤ N.outDeg hs.v := by
    have hcard : (N.outNeighbors hs.v).card = hs.d := by
      have hEq : N.outNeighbors hs.v = Finset.univ.image hs.child := by
        ext z; simp [hs.child_range]
      rw [hEq, Finset.card_image_of_injective _ hs.child_inj, Finset.card_fin]
    have := hs.hd; rw [outDeg, hcard]; omega
  obtain ⟨B, hB, hBr, hBL, hB_bin, hB_fresh, hMeq⟩ :=
    exists_binaryTree_of_outSplitsAt hN hs.hv hdN hsteps hMv
  have hBL_img : B.leaves = Finset.univ.image hs.child := by
    rw [hBL]; ext z; simp [hs.child_range]
  have halloc_fresh_B : ∀ g, IsGadgetVert hs.d g →
      hs.alloc g ≠ hs.v ∧ ∀ m : Fin hs.d, hs.alloc g ≠ hs.child m := fun g hg =>
    ⟨fun h => hs.alloc_fresh g hg (h ▸ hs.hv),
     fun m h => hs.alloc_fresh g hg
      (h ▸ N.snd_mem_verts (mem_outNeighbors.mp ((hs.child_range (hs.child m)).mpr ⟨m, rfl⟩)))⟩
  obtain ⟨B', G_B, κ, hsub_B, hGB_v, hGB_a, _, hκ_iso, hκv⟩ :=
    exists_embed_binaryTree_in_stretchGadget hs.hd hs.child_inj halloc_fresh_B hs.alloc_inj
      hB hBr hBL_img hB_bin
  have hsub_verts : ∀ {P Q : FinDigraph V}, IsSubdivisionOf Q P → P.verts ⊆ Q.verts := by
    intro P Q h
    induction h with
    | refl => exact Finset.Subset.refl _
    | tail _ hs' ih' =>
      obtain ⟨_, _, _, _, _, hqv, _⟩ := hs'
      exact ih'.trans fun x hx => hqv ▸ Finset.mem_insert_of_mem hx
  -- Rename fresh subdivision vertices of `B'` so `B''.verts \ B.verts` is disjoint from `N.verts`.
  have hren_sub : ∀ {B₁ : FinDigraph V}, IsSubdivisionOf B₁ B →
      ∃ (B₁' : FinDigraph V) (f : V → V),
        IsSubdivisionOf B₁' B ∧ IsLeafRespectingIso B₁' B₁ f ∧
        (∀ x ∈ B.verts, f x = x) ∧ Disjoint (B₁'.verts \ B.verts) N.verts := by
    intro B₁ hsub1
    induction hsub1 with
    | refl => exact ⟨B, id, .refl, isLeafRespectingIso_refl B, fun _ _ => rfl, by simp⟩
    | @tail C₁ C₂ hsub1 hstep ih =>
      obtain ⟨C₁', f, hsub1', hf, hfix, hdisj⟩ := ih
      obtain ⟨p₂, q₂, z₂, hpq₂, hz₂, hC₂v, hC₂a⟩ := hstep
      obtain ⟨p₁, hp₁, rfl⟩ := hf.surjOn (C₁.fst_mem_verts hpq₂)
      obtain ⟨q₁, hq₁, rfl⟩ := hf.surjOn (C₁.snd_mem_verts hpq₂)
      have hpq₁ : (p₁, q₁) ∈ C₁'.arcs := (hf.map_arc_iff p₁ hp₁ q₁ hq₁).mp hpq₂
      obtain ⟨z₁, hz₁_all⟩ := Infinite.exists_notMem_finset (C₁'.verts ∪ N.verts)
      have hz₁ : z₁ ∉ C₁'.verts := fun h => hz₁_all (Finset.mem_union_left _ h)
      have hz₁N : z₁ ∉ N.verts := fun h => hz₁_all (Finset.mem_union_right _ h)
      let C₂' := subdivArc C₁' p₁ q₁ z₁ hpq₁ hz₁
      have hstep' : IsSubdivStep C₁' C₂' := isSubdivStep_subdivArc hpq₁ hz₁
      have hC₂'v : C₂'.verts = insert z₁ C₁'.verts := subdivArc_verts hpq₁ hz₁
      have hC₂'a : C₂'.arcs = insert (p₁, z₁) (insert (z₁, q₁) (C₁'.arcs.erase (p₁, q₁))) :=
        subdivArc_arcs hpq₁ hz₁
      let f' : V → V := fun x => if x = z₁ then z₂ else f x
      have hagree : ∀ x ∈ C₁'.verts, f' x = f x := fun x hx => by
        have hne : x ≠ z₁ := fun h => hz₁ (h ▸ hx)
        simp [f', hne]
      have hB_sub_C₁' : B.verts ⊆ C₁'.verts := hsub_verts hsub1'
      have hL1 : C₂'.leaves = C₁'.leaves := (IsSubdivStep.degrees hpq₁ hz₁ hC₂'v hC₂'a).2.2.2
      have hL2 : C₂.leaves = C₁.leaves := (IsSubdivStep.degrees hpq₂ hz₂ hC₂v hC₂a).2.2.2
      have hf' : IsLeafRespectingIso C₂' C₂ f' := by
        refine ⟨by rw [hL1, hL2, hf.leaves_eq], ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp (hC₂'v ▸ hx) with hx_eq | hx1
          · rw [hx_eq]; simp only [f', ↓reduceIte]; exact hC₂v ▸ Finset.mem_insert_self _ _
          · rw [hagree x hx1]; exact hC₂v ▸ Finset.mem_insert_of_mem (hf.mapsTo x hx1)
        · intro a ha b hb hEq
          rcases Finset.mem_insert.mp (hC₂'v ▸ Finset.mem_coe.mp ha) with ha_eq | ha1 <;>
            rcases Finset.mem_insert.mp (hC₂'v ▸ Finset.mem_coe.mp hb) with hb_eq | hb1
          · exact ha_eq.trans hb_eq.symm
          · rw [ha_eq, hagree b hb1] at hEq; simp only [f', ↓reduceIte] at hEq
            exact absurd (hEq ▸ hf.mapsTo b hb1) hz₂
          · rw [hb_eq, hagree a ha1] at hEq; simp only [f', ↓reduceIte] at hEq
            exact absurd (hEq.symm ▸ hf.mapsTo a ha1) hz₂
          · rw [hagree a ha1, hagree b hb1] at hEq; exact hf.injOn ha1 hb1 hEq
        · intro y hy
          rw [Finset.mem_coe, hC₂v, Finset.mem_insert] at hy
          rcases hy with rfl | hy1
          · exact ⟨z₁, hC₂'v ▸ Finset.mem_insert_self _ _, by simp [f']⟩
          · obtain ⟨x, hx, rfl⟩ := hf.surjOn hy1
            exact ⟨x, hC₂'v ▸ Finset.mem_insert_of_mem hx, hagree x hx⟩
        · intro a ha b hb
          rw [hC₂a, hC₂'a]
          simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
          rcases Finset.mem_insert.mp (hC₂'v ▸ ha) with ha_eq | ha1 <;>
            rcases Finset.mem_insert.mp (hC₂'v ▸ hb) with hb_eq | hb1
          · rw [ha_eq, hb_eq]; simp only [f', ↓reduceIte]
            have h1 : z₂ ≠ f p₁ := fun h => hz₂ (h ▸ hf.mapsTo p₁ hp₁)
            have h2 : z₂ ≠ f q₁ := fun h => hz₂ (h ▸ hf.mapsTo q₁ hq₁)
            have h3 : (z₂, z₂) ∉ C₁.arcs := fun h => hz₂ (C₁.fst_mem_verts h)
            have h4 : z₁ ≠ p₁ := fun h => hz₁ (h ▸ hp₁)
            have h5 : z₁ ≠ q₁ := fun h => hz₁ (h ▸ hq₁)
            have h6 : (z₁, z₁) ∉ C₁'.arcs := fun h => hz₁ (C₁'.fst_mem_verts h)
            simp [h1, h2, h3, h4, h5, h6]
          · rw [ha_eq]; simp only [f', ↓reduceIte, hagree b hb1]
            have h1 : z₂ ≠ f p₁ := fun h => hz₂ (h ▸ hf.mapsTo p₁ hp₁)
            have h2 : z₁ ≠ p₁ := fun h => hz₁ (h ▸ hp₁)
            have h3 : (z₂, f b) ∉ C₁.arcs := fun h => hz₂ (C₁.fst_mem_verts h)
            have h4 : (z₁, b) ∉ C₁'.arcs := fun h => hz₁ (C₁'.fst_mem_verts h)
            simp only [h1, h2, h3, h4, false_and, and_false, or_false, false_or, true_and]
            exact ⟨fun h => hf.injOn hb1 hq₁ h, fun h => h ▸ rfl⟩
          · rw [hb_eq]; simp only [f', ↓reduceIte, hagree a ha1]
            have h1 : z₂ ≠ f q₁ := fun h => hz₂ (h ▸ hf.mapsTo q₁ hq₁)
            have h2 : z₁ ≠ q₁ := fun h => hz₁ (h ▸ hq₁)
            have h3 : (f a, z₂) ∉ C₁.arcs := fun h => hz₂ (C₁.snd_mem_verts h)
            have h4 : (a, z₁) ∉ C₁'.arcs := fun h => hz₁ (C₁'.snd_mem_verts h)
            simp only [h1, h2, h3, h4, and_false, or_false, and_true]
            exact ⟨fun h => hf.injOn ha1 hp₁ h, fun h => h ▸ rfl⟩
          · rw [hagree a ha1, hagree b hb1]
            have h1 : f a ≠ z₂ := fun h => hz₂ (h ▸ hf.mapsTo a ha1)
            have h2 : f b ≠ z₂ := fun h => hz₂ (h ▸ hf.mapsTo b hb1)
            have h3 : a ≠ z₁ := fun h => hz₁ (h ▸ ha1)
            have h4 : b ≠ z₁ := fun h => hz₁ (h ▸ hb1)
            simp only [h1, h2, h3, h4, false_and, and_false, false_or]
            constructor
            · rintro ⟨hne, hab⟩
              exact ⟨fun ⟨h1', h2'⟩ => hne ⟨h1' ▸ rfl, h2' ▸ rfl⟩,
                (hf.map_arc_iff a ha1 b hb1).mp hab⟩
            · rintro ⟨hne, hab⟩
              exact ⟨fun ⟨h1', h2'⟩ => hne ⟨hf.injOn ha1 hp₁ h1', hf.injOn hb1 hq₁ h2'⟩,
                (hf.map_arc_iff a ha1 b hb1).mpr hab⟩
        · intro ℓ hℓ; rw [hL1] at hℓ; rw [hagree ℓ (mem_leaves.mp hℓ).1, hf.leaf_id ℓ hℓ]
      refine ⟨C₂', f', hsub1'.tail hstep', hf',
        fun x hx => (hagree x (hB_sub_C₁' hx)).trans (hfix x hx), ?_⟩
      rw [Finset.disjoint_left]
      intro x hx hxN
      obtain ⟨hx2, hxnotB⟩ := Finset.mem_sdiff.mp hx
      rcases Finset.mem_insert.mp (hC₂'v ▸ hx2) with rfl | hx1
      · exact hz₁N hxN
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hx1, hxnotB⟩) hxN
  obtain ⟨B'', f_ren, hsub_B'', hf_iso, hf_fix, hB''_disj⟩ := hren_sub hsub_B
  have hκ'_iso : IsLeafRespectingIso B'' G_B (κ ∘ f_ren) := hf_iso.comp hκ_iso
  have hκ'_v : (κ ∘ f_ren) hs.v = hs.v := by
    simp only [Function.comp_apply, hf_fix hs.v (hBr ▸ B.root_mem_verts hB.isRooted), hκv]
  -- Obtain witness `T' ≃_L D ⊆ M` of `FirmlyDisplays M T`.
  obtain ⟨T', D, ι, hsub_T, hlm, hι⟩ := hfd
  have hML : M.leaves = N.leaves := by
    clear hMv hlm hι hMeq hB hBr hBL hB_bin hB_fresh hsub_B hGB_v hGB_a hκ_iso hκv hren_sub
      hsub_B'' hf_iso hf_fix hB''_disj hκ'_iso hκ'_v hsub_verts
    induction hsteps with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨u, w, x, hv', hd', hvu, hvw, huw, hx', hvv', haa'⟩ := hst
      exact (IsOutSplitStep.preserves hv' hd' hvu hvw huw hx' hvv' haa').2.2.2.2.2.1.trans ih
  -- Lift `hsub_B'' : IsSubdivisionOf B'' B` onto `D` via an embedding `emb : D₁ → N ∪ B₁`.
  have hlift : ∀ {B₁ : FinDigraph V}, IsSubdivisionOf B₁ B →
      Disjoint (B₁.verts \ B.verts) N.verts →
      ∃ (D₁ : FinDigraph V) (emb : V → V),
        IsSubdivisionOf D₁ D ∧
        Set.InjOn emb (D₁.verts : Set V) ∧
        (∀ x ∈ D₁.verts, emb x ∈ N.verts ∪ B₁.verts) ∧
        (∀ ℓ ∈ D₁.leaves, emb ℓ = ℓ ∧ ℓ ∈ N.leaves) ∧
        (∀ e ∈ D₁.arcs, (emb e.1, emb e.2) ∈ N.arcs \ N.outArcs hs.v ∨
          (emb e.1, emb e.2) ∈ B₁.arcs) := by
    intro B₁ hsub1
    induction hsub1 with
    | refl =>
      intro _
      refine ⟨D, id, .refl, Set.injOn_id _, fun x hx => ?_, fun ℓ hℓ => ?_, fun e he => ?_⟩
      · have := hlm.isSubdigraph.verts_subset hx; rwa [hMeq] at this
      · exact ⟨rfl, hML ▸ hlm.leaves_subset hℓ⟩
      · have := hlm.isSubdigraph.arcs_subset he; rw [hMeq] at this; exact Finset.mem_union.mp this
    | @tail B₁ B₂ hsub1 hstep ih =>
      intro hdisj2
      obtain ⟨p, q, z, hpq, hzB₁, hB₂v, hB₂a⟩ := hstep
      have hB₁_sub_B₂ : B₁.verts ⊆ B₂.verts := fun x hx => hB₂v ▸ Finset.mem_insert_of_mem hx
      have hB_sub_B₁ : B.verts ⊆ B₁.verts := hsub_verts hsub1
      have hdisj1 : Disjoint (B₁.verts \ B.verts) N.verts :=
        hdisj2.mono_left (Finset.sdiff_subset_sdiff hB₁_sub_B₂ (Finset.Subset.refl _))
      have hzN : z ∉ N.verts := Finset.disjoint_left.mp hdisj2
        (Finset.mem_sdiff.mpr ⟨hB₂v ▸ Finset.mem_insert_self _ _, fun h => hzB₁ (hB_sub_B₁ h)⟩)
      obtain ⟨D₁, emb, hsubD, hemb_inj, hemb_v, hemb_L, hemb_a⟩ := ih hdisj1
      by_cases hex : ∃ e ∈ D₁.arcs, emb e.1 = p ∧ emb e.2 = q
      · obtain ⟨⟨a, b⟩, hab, hap, hbq⟩ := hex
        obtain ⟨z', hz'⟩ := Infinite.exists_notMem_finset D₁.verts
        let D₂ := subdivArc D₁ a b z' hab hz'
        have hstepD : IsSubdivStep D₁ D₂ := isSubdivStep_subdivArc hab hz'
        have hD₂v : D₂.verts = insert z' D₁.verts := subdivArc_verts hab hz'
        have hD₂a : D₂.arcs = insert (a, z') (insert (z', b) (D₁.arcs.erase (a, b))) :=
          subdivArc_arcs hab hz'
        have hD₂L : D₂.leaves = D₁.leaves := (IsSubdivStep.degrees hab hz' hD₂v hD₂a).2.2.2
        let emb' : V → V := fun x => if x = z' then z else emb x
        have hagree : ∀ x ∈ D₁.verts, emb' x = emb x := fun x hx => by
          have hne : x ≠ z' := fun h => hz' (h ▸ hx)
          simp [emb', hne]
        refine ⟨D₂, emb', hsubD.tail hstepD, ?_, ?_, ?_, ?_⟩
        · intro x hx y hy hEq
          rcases Finset.mem_insert.mp (hD₂v ▸ Finset.mem_coe.mp hx) with rfl | hx1 <;>
            rcases Finset.mem_insert.mp (hD₂v ▸ Finset.mem_coe.mp hy) with rfl | hy1
          · rfl
          · rw [hagree y hy1] at hEq; simp only [emb', ↓reduceIte] at hEq
            rcases Finset.mem_union.mp (hemb_v y hy1) with hN1 | hB1
            · exact absurd (hEq ▸ hN1) hzN
            · exact absurd (hEq ▸ hB1) hzB₁
          · rw [hagree x hx1] at hEq; simp only [emb', ↓reduceIte] at hEq
            rcases Finset.mem_union.mp (hemb_v x hx1) with hN1 | hB1
            · exact absurd (hEq.symm ▸ hN1) hzN
            · exact absurd (hEq.symm ▸ hB1) hzB₁
          · rw [hagree x hx1, hagree y hy1] at hEq; exact hemb_inj hx1 hy1 hEq
        · intro x hx
          rcases Finset.mem_insert.mp (hD₂v ▸ hx) with rfl | hx1
          · simp only [emb', ↓reduceIte]
            exact Finset.mem_union_right _ (hB₂v ▸ Finset.mem_insert_self _ _)
          · rw [hagree x hx1]
            rcases Finset.mem_union.mp (hemb_v x hx1) with hN1 | hB1
            · exact Finset.mem_union_left _ hN1
            · exact Finset.mem_union_right _ (hB₁_sub_B₂ hB1)
        · intro ℓ hℓ
          rw [hD₂L] at hℓ
          rw [hagree ℓ (mem_leaves.mp hℓ).1]
          exact hemb_L ℓ hℓ
        · intro e he
          rw [hD₂a] at he
          rcases Finset.mem_insert.mp he with rfl | h2
          · right; rw [hagree a (D₁.fst_mem_verts hab), hap]
            simp only [emb', ↓reduceIte]
            exact hB₂a ▸ Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp h2 with rfl | h4
            · right; rw [hagree b (D₁.snd_mem_verts hab), hbq]
              simp only [emb', ↓reduceIte]
              exact hB₂a ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · obtain ⟨hne, he1⟩ := Finset.mem_erase.mp h4
              rw [hagree e.1 (D₁.fst_mem_verts he1), hagree e.2 (D₁.snd_mem_verts he1)]
              rcases hemb_a e he1 with hN1 | hB1
              · exact Or.inl hN1
              · right; rw [hB₂a]
                refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                  ⟨fun hEq => hne (Prod.ext
                    (hemb_inj (D₁.fst_mem_verts he1) (D₁.fst_mem_verts hab)
                      ((congrArg Prod.fst hEq).trans hap.symm))
                    (hemb_inj (D₁.snd_mem_verts he1) (D₁.snd_mem_verts hab)
                      ((congrArg Prod.snd hEq).trans hbq.symm))), hB1⟩))
      · refine ⟨D₁, emb, hsubD, hemb_inj, fun x hx => ?_, hemb_L, fun e he => ?_⟩
        · rcases Finset.mem_union.mp (hemb_v x hx) with h1 | h2
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ (hB₁_sub_B₂ h2)
        · rcases hemb_a e he with h1 | h2
          · exact Or.inl h1
          · right; rw [hB₂a]
            refine Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, h2⟩))
            intro hEq; exact hex ⟨e, he, congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
  obtain ⟨D', emb, hsubD, hemb_inj, hemb_v, hemb_L, hemb_a⟩ := hlift hsub_B'' hB''_disj
  -- Extend `κ ∘ f_ren : B'' ≃_L G_B` by the identity on `N.verts \ B''.verts` and compose.
  let κ_ext : V → V := fun y => if y ∈ B''.verts then (κ ∘ f_ren) y else y
  have hB''_L : B''.leaves = N.outNeighbors hs.v := ((hsub_B''.isOutTree hB).2.1).trans hBL
  have hκ_ext_N : ∀ y ∈ N.verts, κ_ext y = y := fun y hy => by
    dsimp only [κ_ext]
    split_ifs with hyB''
    · by_cases hyB : y ∈ B.verts
      · by_cases hyv : y = hs.v
        · rw [hyv]; exact hκ'_v
        · by_cases hyL : y ∈ N.outNeighbors hs.v
          · exact hκ'_iso.leaf_id y (hB''_L.symm ▸ hyL)
          · exact absurd hy (hB_fresh y hyB hyv hyL)
      · exact absurd hy (Finset.disjoint_left.mp hB''_disj (Finset.mem_sdiff.mpr ⟨hyB'', hyB⟩))
    · rfl
  have hκ_ext_inj : Set.InjOn κ_ext ((N.verts ∪ B''.verts : Finset V) : Set V) := by
    intro x hx y hy hEq
    have hmem_x : x ∈ N.verts ∪ B''.verts := hx
    have hmem_y : y ∈ N.verts ∪ B''.verts := hy
    have hnotN_img : ∀ z ∈ B''.verts, z ∉ N.verts → (κ ∘ f_ren) z ∉ N.verts := by
      intro z hz hzN hmemN
      have hGBz : (κ ∘ f_ren) z ∈ G_B.verts := hκ'_iso.mapsTo z hz
      have hsub := hGB_v hGBz
      rcases Finset.mem_insert.mp hsub with hzv | hrest
      · have hz_eq : z = hs.v := hκ'_iso.injOn hz
          (hsub_verts hsub_B'' (hBr ▸ B.root_mem_verts hB.isRooted)) (hzv.trans hκ'_v.symm)
        exact hzN (hz_eq ▸ hs.hv)
      · rcases Finset.mem_union.mp hrest with hch | hG
        · obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hch
          have hcm_L : hs.child m ∈ B''.leaves :=
            hB''_L.symm ▸ (hs.child_range (hs.child m)).mpr ⟨m, rfl⟩
          have hz_eq : z = hs.child m := hκ'_iso.injOn hz (mem_leaves.mp hcm_L).1
            (hm.symm.trans (hκ'_iso.leaf_id _ hcm_L).symm)
          exact hzN (hz_eq ▸ N.snd_mem_verts (mem_outNeighbors.mp (hB''_L ▸ hcm_L)))
        · simp only [List.mem_toFinset, List.mem_map] at hG
          obtain ⟨g, hg, hEg⟩ := hG
          exact hs.alloc_fresh g ((mem_gadgetVertList_iff hs.hd).mp hg) (hEg ▸ hmemN)
    by_cases hxN : x ∈ N.verts <;> by_cases hyN : y ∈ N.verts
    · rwa [hκ_ext_N x hxN, hκ_ext_N y hyN] at hEq
    · have hyB : y ∈ B''.verts := (Finset.mem_union.mp hmem_y).resolve_left hyN
      rw [hκ_ext_N x hxN] at hEq
      simp only [κ_ext, hyB, ↓reduceIte] at hEq
      exact absurd (hEq ▸ hxN) (hnotN_img y hyB hyN)
    · have hxB : x ∈ B''.verts := (Finset.mem_union.mp hmem_x).resolve_left hxN
      rw [hκ_ext_N y hyN] at hEq
      simp only [κ_ext, hxB, ↓reduceIte] at hEq
      exact absurd (hEq.symm ▸ hyN) (hnotN_img x hxB hxN)
    · have hxB : x ∈ B''.verts := (Finset.mem_union.mp hmem_x).resolve_left hxN
      have hyB : y ∈ B''.verts := (Finset.mem_union.mp hmem_y).resolve_left hyN
      simp only [κ_ext, hxB, hyB, ↓reduceIte] at hEq
      exact hκ'_iso.injOn hxB hyB hEq
  -- Pull back `hsubD : IsSubdivisionOf D' D` across `ι : T' ≃_L D`, getting `T'' ≃_L D'`!
  obtain ⟨T'', ι', hsub_T'', hι'⟩ := hι.pullback_subdivision hsubD
  let φ : V → V := κ_ext ∘ emb
  have hφ_inj : Set.InjOn φ (D'.verts : Set V) := fun x hx y hy hEq =>
    hemb_inj hx hy (hκ_ext_inj (hemb_v x hx) (hemb_v y hy) hEq)
  have hφ_leaf : ∀ ℓ ∈ D'.leaves, φ ℓ = ℓ := fun ℓ hℓ => by
    obtain ⟨h1, h2⟩ := hemb_L ℓ hℓ
    simp only [φ, Function.comp_apply, h1]
    exact hκ_ext_N ℓ (mem_leaves.mp h2).1
  let D_img : FinDigraph V :=
    { verts := D'.verts.image φ
      arcs := D'.arcs.image fun e => (φ e.1, φ e.2)
      fst_mem_verts {a b} h := by
        obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact Finset.mem_image_of_mem φ (D'.fst_mem_verts he)
      snd_mem_verts {a b} h := by
        obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact Finset.mem_image_of_mem φ (D'.snd_mem_verts he)
      loopless {a b} h := by
        obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        intro hloop
        exact D'.loopless he (hφ_inj (D'.fst_mem_verts he) (D'.snd_mem_verts he) hloop) }
  have hD_map_arc : ∀ u ∈ D'.verts, ∀ w ∈ D'.verts,
      (φ u, φ w) ∈ D_img.arcs ↔ (u, w) ∈ D'.arcs := by
    intro u hu w hw
    simp only [D_img, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨e, he, h1, h2⟩
      have hu' : e.1 = u := hφ_inj (D'.fst_mem_verts he) hu h1
      have hw' : e.2 = w := hφ_inj (D'.snd_mem_verts he) hw h2
      rwa [← hu', ← hw']
    · intro h; exact ⟨(u, w), h, rfl, rfl⟩
  have hD_leaves : D'.leaves = D_img.leaves := by
    ext x
    simp only [mem_leaves, outDeg_eq_zero_iff]
    constructor
    · rintro ⟨hx, hno⟩
      have hφx : φ x = x := hφ_leaf x (mem_leaves.mpr ⟨hx, outDeg_eq_zero_iff.mpr hno⟩)
      refine ⟨hφx ▸ Finset.mem_image_of_mem φ hx, fun w hw => ?_⟩
      obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp hw
      have he1 : e.1 = x :=
        hφ_inj (D'.fst_mem_verts he) hx ((congrArg Prod.fst hEq).trans hφx.symm)
      exact hno e.2 (he1 ▸ he)
    · rintro ⟨hx, hno⟩
      obtain ⟨u, hu, hφu⟩ := Finset.mem_image.mp hx
      have huL : u ∈ D'.leaves := mem_leaves.mpr ⟨hu, outDeg_eq_zero_iff.mpr fun w huw =>
        hno (φ w) (hφu ▸ (hD_map_arc u hu w (D'.snd_mem_verts huw)).mpr huw)⟩
      have hu_eq : u = x := (hφ_leaf u huL).symm.trans hφu
      exact ⟨hu_eq ▸ hu, outDeg_eq_zero_iff.mp (mem_leaves.mp (hu_eq ▸ huL)).2⟩
  have hD_iso : IsLeafRespectingIso D' D_img φ :=
    { leaves_eq := hD_leaves
      mapsTo _ hv := Finset.mem_image_of_mem φ hv
      injOn := hφ_inj
      surjOn y hy := by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact ⟨x, hx, rfl⟩
      map_arc_iff := hD_map_arc
      leaf_id := hφ_leaf }
  have hD_lm : D_img.IsLeafMonotoneSubdigraph N' := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [hs.eq, stretchVertexWith_verts]
      rcases Finset.mem_union.mp (hemb_v x hx) with hN1 | hB1
      · rw [show φ x = emb x by exact hκ_ext_N (emb x) hN1]
        exact Finset.mem_union_left _ hN1
      · have hGB := hGB_v (hκ'_iso.mapsTo (emb x) hB1)
        simp only [φ, Function.comp_apply, κ_ext, hB1, ↓reduceIte]
        rcases Finset.mem_insert.mp hGB with h1 | h2
        · exact Finset.mem_union_left _ (by rw [show κ (f_ren (emb x)) = hs.v from h1]; exact hs.hv)
        · rcases Finset.mem_union.mp h2 with hch | hG
          · obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hch
            exact Finset.mem_union_left _ (by
              rw [show κ (f_ren (emb x)) = hs.child m from hm.symm]
              exact N.snd_mem_verts (mem_outNeighbors.mp
                ((hs.child_range (hs.child m)).mpr ⟨m, rfl⟩)))
          · exact Finset.mem_union_right _ hG
    · intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      rw [hs.eq, stretchVertexWith_arcs]
      rcases hemb_a e' he' with hN1 | hB1
      · have h1 := hκ_ext_N (emb e'.1) (N.fst_mem_verts (Finset.mem_sdiff.mp hN1).1)
        have h2 := hκ_ext_N (emb e'.2) (N.snd_mem_verts (Finset.mem_sdiff.mp hN1).1)
        simp only [φ, Function.comp_apply, h1, h2]
        exact Finset.mem_union_left _ hN1
      · have h1 : emb e'.1 ∈ B''.verts := B''.fst_mem_verts hB1
        have h2 : emb e'.2 ∈ B''.verts := B''.snd_mem_verts hB1
        simp only [φ, Function.comp_apply, κ_ext, h1, h2, ↓reduceIte]
        exact Finset.mem_union_right _ (hGB_a ((hκ'_iso.map_arc_iff _ h1 _ h2).mpr hB1))
    · intro ℓ hℓ
      rw [← hD_leaves] at hℓ
      rw [hs.preserves.2.2.2.2.1]
      exact (hemb_L ℓ hℓ).2
  exact ⟨T'', D_img, φ ∘ ι', hsub_T''.trans hsub_T, hD_lm, hι'.comp hD_iso⟩

end Papers.arxiv_2511_20771
