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

public import Papers.arxiv_2511_20771.InResolutionDisplay
public import Papers.arxiv_2511_20771.StretchCommute

import Mathlib.Tactic.Linarith

/-!
# Out-Splitting Commutation and Star Replacement

Infrastructure for Lemma 11 (`lem:strfdiffoutfd`) and Lemma 7 (`lem:strsd`):
* Invariance of `FirmlyDisplays` under `IsLeafRespectingIso`
  (`IsLeafRespectingIso.firmlyDisplays_iff`).
* Exact commutation of `IsOutSplitStep` at distinct vertices (`IsOutSplitStepAt`, `outSplitAt_comm`,
  `reorder_outSplits_last`).
* Commutation of `StretchStep` at `v` with out-splits at `w ≠ v` (`stretchStep_outSplit_bwd`,
  `stretchStep_outSplit_fwd`).
* Equivalence between sequences of out-splits at a single vertex `v` and star replacement by a
  binary out-tree (`replaceStar`, `outSplitsAt_replaceStar`, `exists_binaryTree_of_outSplitsAt`).
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

variable {V : Type*} [DecidableEq V]

/-! ### Isomorphism Invariance of `FirmlyDisplays` -/

/-- Pushing a leaf-monotone subdigraph forward along a leaf-respecting isomorphism preserves
`FirmlyDisplays`. -/
theorem IsLeafRespectingIso.firmlyDisplays_mp {N₁ N₂ T : FinDigraph V} {ι : V → V}
    (hι : IsLeafRespectingIso N₁ N₂ ι) (hfd : FirmlyDisplays N₁ T) : FirmlyDisplays N₂ T := by
  obtain ⟨T', D, f, hsub, hlm, hf⟩ := hfd
  have hD_inj : Set.InjOn ι (D.verts : Set V) :=
    hι.injOn.mono fun x hx => hlm.isSubdigraph.verts_subset hx
  let D₂ : FinDigraph V :=
    { verts := D.verts.image ι
      arcs := D.arcs.image fun e => (ι e.1, ι e.2)
      fst_mem_verts {a b} h := by
        obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact Finset.mem_image_of_mem ι (D.fst_mem_verts he)
      snd_mem_verts {a b} h := by
        obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact Finset.mem_image_of_mem ι (D.snd_mem_verts he)
      loopless {a b} h := by
        obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        intro hloop
        exact D.loopless he (hD_inj (D.fst_mem_verts he) (D.snd_mem_verts he) hloop) }
  have hmap_arc : ∀ u ∈ D.verts, ∀ w ∈ D.verts, (ι u, ι w) ∈ D₂.arcs ↔ (u, w) ∈ D.arcs := by
    intro u hu w hw
    simp only [D₂, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨e, he, h1, h2⟩
      have hu' : e.1 = u := hD_inj (D.fst_mem_verts he) hu h1
      have hw' : e.2 = w := hD_inj (D.snd_mem_verts he) hw h2
      rwa [← hu', ← hw']
    · intro h; exact ⟨(u, w), h, rfl, rfl⟩
  have hD_leaf : ∀ ℓ ∈ D.leaves, ι ℓ = ℓ := fun ℓ hℓ => hι.leaf_id ℓ (hlm.leaves_subset hℓ)
  have hL_eq : D.leaves = D₂.leaves := by
    ext x
    simp only [mem_leaves, outDeg_eq_zero_iff]
    constructor
    · rintro ⟨hx, hno⟩
      have hιx : ι x = x := hD_leaf x (mem_leaves.mpr ⟨hx, outDeg_eq_zero_iff.mpr hno⟩)
      refine ⟨hιx ▸ Finset.mem_image_of_mem ι hx, fun w hw => ?_⟩
      obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp hw
      have h1 : ι e.1 = ι x := (congrArg Prod.fst hEq).trans hιx.symm
      have he1 : e.1 = x := hD_inj (D.fst_mem_verts he) hx h1
      exact hno e.2 (he1 ▸ he)
    · rintro ⟨hx, hno⟩
      obtain ⟨u, hu, hιu⟩ := Finset.mem_image.mp hx
      have huL : u ∈ D.leaves := mem_leaves.mpr ⟨hu, outDeg_eq_zero_iff.mpr fun w huw =>
        hno (ι w) (hιu ▸ (hmap_arc u hu w (D.snd_mem_verts huw)).mpr huw)⟩
      have hu_eq : u = x := (hD_leaf u huL).symm.trans hιu
      exact ⟨hu_eq ▸ hu, outDeg_eq_zero_iff.mp (mem_leaves.mp (hu_eq ▸ huL)).2⟩
  have hD_iso : IsLeafRespectingIso D D₂ ι :=
    { leaves_eq := hL_eq
      mapsTo _ hv := Finset.mem_image_of_mem ι hv
      injOn := hD_inj
      surjOn y hy := by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact ⟨x, hx, rfl⟩
      map_arc_iff := hmap_arc
      leaf_id := hD_leaf }
  have hlm₂ : D₂.IsLeafMonotoneSubdigraph N₂ := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hι.mapsTo x (hlm.isSubdigraph.verts_subset hx)
    · intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      have heN := hlm.isSubdigraph.arcs_subset he'
      exact (hι.map_arc_iff e'.1 (N₁.fst_mem_verts heN) e'.2 (N₁.snd_mem_verts heN)).mpr heN
    · rw [← hL_eq, ← hι.leaves_eq]; exact hlm.leaves_subset
  exact ⟨T', D₂, ι ∘ f, hsub, hlm₂, hf.comp hD_iso⟩

/-- `FirmlyDisplays` is invariant under leaf-respecting isomorphisms of the host digraph. -/
theorem IsLeafRespectingIso.firmlyDisplays_iff {N₁ N₂ T : FinDigraph V} {ι : V → V}
    (hι : IsLeafRespectingIso N₁ N₂ ι) : FirmlyDisplays N₁ T ↔ FirmlyDisplays N₂ T := by
  constructor
  · exact hι.firmlyDisplays_mp
  · obtain ⟨κ, hκ, _, _⟩ := hι.exists_symm
    exact hκ.firmlyDisplays_mp

/-! ### Out-Splitting at a Specific Vertex and Exact Commutation -/

/-- A single out-splitting step specifically resolving vertex `v`. -/
@[expose] def IsOutSplitStepAt (v : V) (D D' : FinDigraph V) : Prop :=
  ∃ (u w x : V),
    v ∈ D.verts ∧
    3 ≤ D.outDeg v ∧
    (v, u) ∈ D.arcs ∧
    (v, w) ∈ D.arcs ∧
    u ≠ w ∧
    x ∉ D.verts ∧
    D'.verts = insert x D.verts ∧
    D'.arcs = insert (v, x) (insert (x, u) (insert (x, w)
      ((D.arcs.erase (v, u)).erase (v, w))))

theorem IsOutSplitStepAt.toStep {v : V} {D D' : FinDigraph V} (h : IsOutSplitStepAt v D D') :
    IsOutSplitStep D D' := by
  obtain ⟨u, w, x, rest⟩ := h
  exact ⟨v, u, w, x, rest⟩

theorem isOutSplitStep_iff_exists_at {D D' : FinDigraph V} :
    IsOutSplitStep D D' ↔ ∃ v, IsOutSplitStepAt v D D' :=
  Iff.rfl

/-- Out-splitting steps at distinct vertices `w₁ ≠ w₂` commute cleanly to the exact same digraph. -/
theorem outSplitAt_comm {w₁ w₂ : V} (hne : w₁ ≠ w₂) {A B C : FinDigraph V}
    (h1 : IsOutSplitStepAt w₁ A B) (h2 : IsOutSplitStepAt w₂ B C) :
    ∃ B' : FinDigraph V, IsOutSplitStepAt w₂ A B' ∧ IsOutSplitStepAt w₁ B' C := by
  obtain ⟨u₁, v₁, x₁, hw₁A, hd₁, hwu₁, hwv₁, huv₁, hx₁A, hBv, hBa⟩ := h1
  obtain ⟨u₂, v₂, x₂, hw₂B, hd₂, hwu₂, hwv₂, huv₂, hx₂B, hCv, hCa⟩ := h2
  have h1pres := IsOutSplitStep.preserves hw₁A hd₁ hwu₁ hwv₁ huv₁ hx₁A hBv hBa
  have hx₁_ne_w₂ : w₂ ≠ x₁ := fun h => by
    have := h1pres.2.1; rw [← h] at this; omega
  have hw₂A : w₂ ∈ A.verts := (Finset.mem_insert.mp (hBv ▸ hw₂B)).resolve_left hx₁_ne_w₂
  have hd₂A : 3 ≤ A.outDeg w₂ := by
    rw [← (h1pres.2.2.2.2.1 w₂ hw₂A hne.symm).2]; exact hd₂
  have hx₂A : x₂ ∉ A.verts := fun h => hx₂B (hBv ▸ Finset.mem_insert_of_mem h)
  have hx₁_ne_x₂ : x₁ ≠ x₂ := fun h => hx₂B (h ▸ hBv ▸ Finset.mem_insert_self _ _)
  have hwu₂A : (w₂, u₂) ∈ A.arcs := by
    rw [hBa] at hwu₂
    rcases Finset.mem_insert.mp hwu₂ with h | h
    · exact absurd (congrArg Prod.fst h) hne.symm
    · rcases Finset.mem_insert.mp h with h | h
      · exact absurd (congrArg Prod.fst h) hx₁_ne_w₂
      · rcases Finset.mem_insert.mp h with h | h
        · exact absurd (congrArg Prod.fst h) hx₁_ne_w₂
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
  have hwv₂A : (w₂, v₂) ∈ A.arcs := by
    rw [hBa] at hwv₂
    rcases Finset.mem_insert.mp hwv₂ with h | h
    · exact absurd (congrArg Prod.fst h) hne.symm
    · rcases Finset.mem_insert.mp h with h | h
      · exact absurd (congrArg Prod.fst h) hx₁_ne_w₂
      · rcases Finset.mem_insert.mp h with h | h
        · exact absurd (congrArg Prod.fst h) hx₁_ne_w₂
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
  let B' : FinDigraph V :=
    { verts := insert x₂ A.verts
      arcs := insert (w₂, x₂) (insert (x₂, u₂) (insert (x₂, v₂)
        ((A.arcs.erase (w₂, u₂)).erase (w₂, v₂))))
      fst_mem_verts {a b} hab := by
        rcases Finset.mem_insert.mp hab with h | h
        · cases h; exact Finset.mem_insert_of_mem hw₂A
        · rcases Finset.mem_insert.mp h with h | h
          · cases h; exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp h with h | h
            · cases h; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (A.fst_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
      snd_mem_verts {a b} hab := by
        rcases Finset.mem_insert.mp hab with h | h
        · cases h; exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp h with h | h
          · cases h; exact Finset.mem_insert_of_mem (A.snd_mem_verts hwu₂A)
          · rcases Finset.mem_insert.mp h with h | h
            · cases h; exact Finset.mem_insert_of_mem (A.snd_mem_verts hwv₂A)
            · exact Finset.mem_insert_of_mem
                (A.snd_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
      loopless {a b} hab := by
        rcases Finset.mem_insert.mp hab with h | h
        · cases h; exact fun h' => hx₂A (h' ▸ hw₂A)
        · rcases Finset.mem_insert.mp h with h | h
          · cases h; exact fun h' => hx₂A (h' ▸ A.snd_mem_verts hwu₂A)
          · rcases Finset.mem_insert.mp h with h | h
            · cases h; exact fun h' => hx₂A (h' ▸ A.snd_mem_verts hwv₂A)
            · exact A.loopless (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2 }
  have h2A : IsOutSplitStepAt w₂ A B' :=
    ⟨u₂, v₂, x₂, hw₂A, hd₂A, hwu₂A, hwv₂A, huv₂, hx₂A, rfl, rfl⟩
  have h2Apres := IsOutSplitStep.preserves hw₂A hd₂A hwu₂A hwv₂A huv₂ hx₂A (rfl : B'.verts = _) rfl
  have hw₁B' : w₁ ∈ B'.verts := Finset.mem_insert_of_mem hw₁A
  have hd₁B' : 3 ≤ B'.outDeg w₁ := by
    rw [(h2Apres.2.2.2.2.1 w₁ hw₁A hne).2]; exact hd₁
  have hwu₁B' : (w₁, u₁) ∈ B'.arcs := by
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨fun h => hne (congrArg Prod.fst h),
        Finset.mem_erase.mpr ⟨fun h => hne (congrArg Prod.fst h), hwu₁⟩⟩)))
  have hwv₁B' : (w₁, v₁) ∈ B'.arcs := by
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨fun h => hne (congrArg Prod.fst h),
        Finset.mem_erase.mpr ⟨fun h => hne (congrArg Prod.fst h), hwv₁⟩⟩)))
  have hx₁B' : x₁ ∉ B'.verts := by
    intro h; rcases Finset.mem_insert.mp h with h | h
    · exact hx₁_ne_x₂ h
    · exact hx₁A h
  have hCv' : C.verts = insert x₁ B'.verts := by
    rw [hCv, hBv]; exact Finset.insert_comm x₂ x₁ A.verts
  have hCa' : C.arcs = insert (w₁, x₁) (insert (x₁, u₁) (insert (x₁, v₁)
      ((B'.arcs.erase (w₁, u₁)).erase (w₁, v₁)))) := by
    rw [hCa, hBa]
    have hx₁_ne_w₁ : x₁ ≠ w₁ := fun h => hx₁A (h ▸ hw₁A)
    have hx₁_ne_u₁ : x₁ ≠ u₁ := fun h => hx₁A (h ▸ A.snd_mem_verts hwu₁)
    have hx₁_ne_v₁ : x₁ ≠ v₁ := fun h => hx₁A (h ▸ A.snd_mem_verts hwv₁)
    have hx₂_ne_w₂ : x₂ ≠ w₂ := fun h => hx₂A (h ▸ hw₂A)
    have hx₂_ne_w₁ : x₂ ≠ w₁ := fun h => hx₂A (h ▸ hw₁A)
    have hx₂_ne_u₁ : x₂ ≠ u₁ := fun h => hx₂A (h ▸ A.snd_mem_verts hwu₁)
    have hx₂_ne_v₁ : x₂ ≠ v₁ := fun h => hx₂A (h ▸ A.snd_mem_verts hwv₁)
    have hx₁_ne_u₂ : x₁ ≠ u₂ := fun h => hx₁A (h ▸ A.snd_mem_verts hwu₂A)
    have hx₁_ne_v₂ : x₁ ≠ v₂ := fun h => hx₁A (h ▸ A.snd_mem_verts hwv₂A)
    ext ⟨a, b⟩
    simp only [B', Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hnev₂, hneu₂,
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hnev₁, hneu₁, hA⟩⟩)
      · right; right; right
        refine ⟨fun ⟨h, _⟩ => hne.symm h, fun ⟨h, _⟩ => hne.symm h, Or.inl ⟨rfl, rfl⟩⟩
      · right; right; right
        refine ⟨fun ⟨h, _⟩ => hx₂_ne_w₁ h, fun ⟨h, _⟩ => hx₂_ne_w₁ h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · right; right; right
        refine ⟨fun ⟨h, _⟩ => hx₂_ne_w₁ h, fun ⟨h, _⟩ => hx₂_ne_w₁ h,
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · right; right; right
        exact ⟨hnev₁, hneu₁, Or.inr (Or.inr (Or.inr ⟨hnev₂, hneu₂, hA⟩))⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hnev₁, hneu₁,
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hnev₂, hneu₂, hA⟩⟩)
      · right; right; right
        refine ⟨fun ⟨h, _⟩ => hne h, fun ⟨h, _⟩ => hne h, Or.inl ⟨rfl, rfl⟩⟩
      · right; right; right
        refine ⟨fun ⟨h, _⟩ => hx₁_ne_w₂.symm h, fun ⟨h, _⟩ => hx₁_ne_w₂.symm h,
          Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · right; right; right
        refine ⟨fun ⟨h, _⟩ => hx₁_ne_w₂.symm h, fun ⟨h, _⟩ => hx₁_ne_w₂.symm h,
          Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · right; right; right
        exact ⟨hnev₂, hneu₂, Or.inr (Or.inr (Or.inr ⟨hnev₁, hneu₁, hA⟩))⟩
  exact ⟨B', h2A, u₁, v₁, x₁, hw₁B', hd₁B', hwu₁B', hwv₁B', huv₁, hx₁B', hCv', hCa'⟩

/-- Any sequence of `IsOutSplitStep`s can be reordered so all splits at vertices `w ≠ v` occur
first, followed by all splits at `v`. -/
theorem reorder_outSplits_last (v : V) {A C : FinDigraph V}
    (h : Relation.ReflTransGen IsOutSplitStep A C) :
    ∃ B : FinDigraph V,
      Relation.ReflTransGen (fun P Q => ∃ w ≠ v, IsOutSplitStepAt w P Q) A B ∧
      Relation.ReflTransGen (IsOutSplitStepAt v) B C := by
  have hpush : ∀ {P Q R : FinDigraph V} {w : V}, w ≠ v →
      Relation.ReflTransGen (IsOutSplitStepAt v) P Q → IsOutSplitStepAt w Q R →
      ∃ Q' : FinDigraph V, IsOutSplitStepAt w P Q' ∧
        Relation.ReflTransGen (IsOutSplitStepAt v) Q' R := by
    intro P Q R w hwv hv hstep
    induction hv generalizing R with
    | refl => exact ⟨R, hstep, .refl⟩
    | tail _ h1 ih =>
      obtain ⟨M, hM1, hM2⟩ := outSplitAt_comm hwv.symm h1 hstep
      obtain ⟨Q', hQ1, hQ2⟩ := ih hM1
      exact ⟨Q', hQ1, hQ2.tail hM2⟩
  induction h with
  | refl => exact ⟨A, .refl, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨B, hAB, hBC⟩ := ih
    obtain ⟨w, hw⟩ := hstep
    by_cases hwv : w = v
    · subst hwv; exact ⟨B, hAB, hBC.tail hw⟩
    · obtain ⟨B', hB1, hB2⟩ := hpush hwv hBC hw
      exact ⟨B', hAB.tail ⟨w, hwv, hB1⟩, hB2⟩

/-! ### Commuting `StretchStep` at `v` with Out-Splits at `w ≠ v` -/

/-- Backward commutation: any `IsOutSplitStep` on the stretched digraph `P'`
(`hs : StretchStep P P'`) must act at a vertex `w ∈ P.verts` with `w ≠ hs.v`, and pulls back
directly to an `IsOutSplitStepAt w P Q` with `StretchStep Q Q'`. -/
theorem stretchStep_outSplit_bwd {P P' Q' : FinDigraph V} (hs : StretchStep P P')
    (ho : IsOutSplitStep P' Q') :
    ∃ (w : V) (Q : FinDigraph V),
      w ≠ hs.v ∧ IsOutSplitStepAt w P Q ∧ ∃ hsQ : StretchStep Q Q', hsQ.v = hs.v := by
  obtain ⟨w, u, y, x, hwP', hdw, hwu, hwy, huy, hxP', hQ'v, hQ'a⟩ := ho
  have hpres := hs.preserves
  have hP'v : P'.verts = P.verts ∪ ((gadgetVertList hs.d).map hs.alloc).toFinset := by
    have h := congrArg FinDigraph.verts hs.eq
    rwa [stretchVertexWith_verts] at h
  have hP'a : P'.arcs = (P.arcs \ P.outArcs hs.v) ∪
      stretchGadgetArcs hs.v hs.hd hs.child hs.alloc := by
    have h := congrArg FinDigraph.arcs hs.eq
    rwa [stretchVertexWith_arcs] at h
  have hPv_sub : P.verts ⊆ P'.verts := fun z hz => by
    rw [hP'v]; exact Finset.mem_union_left _ hz
  have hwP : w ∈ P.verts := by
    rw [hP'v, Finset.mem_union] at hwP'
    rcases hwP' with h | hg
    · exact h
    · simp only [List.mem_toFinset, List.mem_map] at hg
      obtain ⟨g, hg', rfl⟩ := hg
      rcases hpres.2.2.2.1 g ((mem_gadgetVertList_iff hs.hd).mp hg') with ⟨_, ho'⟩ | ⟨_, ho'⟩ <;>
        omega
  have hwv : w ≠ hs.v := fun h => by rw [h, hpres.1] at hdw; omega
  have hdwP : 3 ≤ P.outDeg w := by rw [← (hpres.2.2.1 w hwP hwv).2]; exact hdw
  have hwuP : (w, u) ∈ P.arcs := by
    rw [hP'a, Finset.mem_union] at hwu
    rcases hwu with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).1
    · rw [mem_stretchGadgetArcs_iff] at h2
      obtain ⟨s, _, hsval, _, hEq⟩ := h2
      rcases s with ⟨⟩ | g
      · have h1 : w = hs.v := congrArg Prod.fst hEq
        exact absurd h1 hwv
      · have h1 : w = hs.alloc g := congrArg Prod.fst hEq
        exact absurd (h1 ▸ hwP) (hs.alloc_fresh g hsval)
  have hwyP : (w, y) ∈ P.arcs := by
    rw [hP'a, Finset.mem_union] at hwy
    rcases hwy with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).1
    · rw [mem_stretchGadgetArcs_iff] at h2
      obtain ⟨s, _, hsval, _, hEq⟩ := h2
      rcases s with ⟨⟩ | g
      · have h1 : w = hs.v := congrArg Prod.fst hEq
        exact absurd h1 hwv
      · have h1 : w = hs.alloc g := congrArg Prod.fst hEq
        exact absurd (h1 ▸ hwP) (hs.alloc_fresh g hsval)
  have hxP : x ∉ P.verts := fun h => hxP' (hPv_sub h)
  let Q : FinDigraph V :=
    { verts := insert x P.verts
      arcs := insert (w, x) (insert (x, u) (insert (x, y)
        ((P.arcs.erase (w, u)).erase (w, y))))
      fst_mem_verts {a b} hab := by
        rcases Finset.mem_insert.mp hab with h | h
        · cases h; exact Finset.mem_insert_of_mem hwP
        · rcases Finset.mem_insert.mp h with h | h
          · cases h; exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp h with h | h
            · cases h; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (P.fst_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
      snd_mem_verts {a b} hab := by
        rcases Finset.mem_insert.mp hab with h | h
        · cases h; exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp h with h | h
          · cases h; exact Finset.mem_insert_of_mem (P.snd_mem_verts hwuP)
          · rcases Finset.mem_insert.mp h with h | h
            · cases h; exact Finset.mem_insert_of_mem (P.snd_mem_verts hwyP)
            · exact Finset.mem_insert_of_mem
                (P.snd_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
      loopless {a b} hab := by
        rcases Finset.mem_insert.mp hab with h | h
        · cases h; exact fun h' => hxP (h' ▸ hwP)
        · rcases Finset.mem_insert.mp h with h | h
          · cases h; exact fun h' => hxP (h' ▸ P.snd_mem_verts hwuP)
          · rcases Finset.mem_insert.mp h with h | h
            · cases h; exact fun h' => hxP (h' ▸ P.snd_mem_verts hwyP)
            · exact P.loopless (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2 }
  have hQ_outv : Q.outNeighbors hs.v = P.outNeighbors hs.v := by
    ext z
    simp only [Q, mem_outNeighbors, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    have hxv : hs.v ≠ x := fun h => hxP (h ▸ hs.hv)
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hP⟩)
      · exact absurd h.symm hwv
      · exact absurd h hxv
      · exact absurd h hxv
      · exact hP
    · intro hP
      exact Or.inr (Or.inr (Or.inr ⟨fun ⟨h, _⟩ => hwv h.symm, fun ⟨h, _⟩ => hwv h.symm, hP⟩))
  have halloc_freshQ : ∀ g, IsGadgetVert hs.d g → hs.alloc g ∉ Q.verts := by
    intro g hg hmem
    rcases Finset.mem_insert.mp hmem with hEq | hP
    · have hmemP' : hs.alloc g ∈ P'.verts := by
        rw [hP'v]
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨g, (mem_gadgetVertList_iff hs.hd).mpr hg, rfl⟩))
      exact hxP' (hEq ▸ hmemP')
    · exact hs.alloc_fresh g hg hP
  have hQ'_eq : Q' = stretchVertexWith Q hs.v hs.hd (Finset.mem_insert_of_mem hs.hv) hs.child
      (fun m => by rw [← mem_outNeighbors, hQ_outv, mem_outNeighbors]; exact
        mem_outNeighbors.mp ((hs.child_range (hs.child m)).mpr ⟨m, rfl⟩))
      hs.alloc halloc_freshQ hs.alloc_inj := by
    apply FinDigraph.ext
    · rw [hQ'v, hP'v, stretchVertexWith_verts]
      ext z; simp only [Q, Finset.mem_insert, Finset.mem_union]; tauto
    · rw [hQ'a, hP'a, stretchVertexWith_arcs]
      have hdisj : ∀ a b, (a, b) ∈ stretchGadgetArcs hs.v hs.hd hs.child hs.alloc → a ≠ w := by
        intro a b hab haw
        rw [mem_stretchGadgetArcs_iff] at hab
        obtain ⟨s, _, hsval, _, hEq⟩ := hab
        rcases s with ⟨⟩ | g
        · have h1 : a = hs.v := congrArg Prod.fst hEq
          exact hwv (haw.symm.trans h1)
        · have h1 : a = hs.alloc g := congrArg Prod.fst hEq
          exact hs.alloc_fresh g hsval (h1 ▸ haw ▸ hwP)
      ext ⟨a, b⟩
      simp only [Q, Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff,
        mem_outArcs, ne_eq, Prod.mk.injEq]
      have hxv : x ≠ hs.v := fun h => hxP (h ▸ hs.hv)
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hny, hnu, ⟨hP, hne⟩ | hG⟩)
        · left; exact ⟨Or.inl ⟨rfl, rfl⟩, fun ⟨_, h⟩ => hwv h⟩
        · left; exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun ⟨_, h⟩ => hxv h⟩
        · left; exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun ⟨_, h⟩ => hxv h⟩
        · left
          exact ⟨Or.inr (Or.inr (Or.inr ⟨hny, hnu, hP⟩)), fun ⟨_, h⟩ => hne ⟨hP, h⟩⟩
        · exact Or.inr hG
      · rintro (⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hny, hnu, hP⟩, hne⟩ | hG)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · right; right; right
          exact ⟨hny, hnu,
            Or.inl ⟨hP, fun ⟨_, h⟩ => hne ⟨Or.inr (Or.inr (Or.inr ⟨hny, hnu, hP⟩)), h⟩⟩⟩
        · right; right; right
          exact ⟨fun ⟨h, _⟩ => hdisj a b hG h, fun ⟨h, _⟩ => hdisj a b hG h, Or.inr hG⟩
  exact ⟨w, Q, hwv, ⟨u, y, x, hwP, hdwP, hwuP, hwyP, huy, hxP, rfl, rfl⟩,
    ⟨hs.v, Finset.mem_insert_of_mem hs.hv, hs.d, hs.hd, hs.child, hs.child_inj,
      fun z => by rw [hQ_outv]; exact hs.child_range z, hs.alloc, halloc_freshQ, hs.alloc_inj,
      hQ'_eq⟩, rfl⟩

/-- Forward commutation: an `IsOutSplitStepAt w P Q` (`w ≠ hs.v`) pushes forward across
`hs : StretchStep P P'` up to a leaf-respecting isomorphism `Q_iso ≃_L Q`. -/
theorem stretchStep_outSplit_fwd [Infinite V] {P P' Q : FinDigraph V} (hs : StretchStep P P')
    {w : V} (hwv : w ≠ hs.v) (ho : IsOutSplitStepAt w P Q) :
    ∃ (Q_iso Q' : FinDigraph V) (ι : V → V),
      IsLeafRespectingIso Q_iso Q ι ∧ IsOutSplitStepAt w P' Q' ∧
      ∃ hsQ : StretchStep Q_iso Q', hsQ.v = hs.v ∧ ι hs.v = hs.v := by
  obtain ⟨u, y, x, hwP, hdw, hwu, hwy, huy, hxP, hQv, hQa⟩ := ho
  have hpres := hs.preserves
  have hPv_sub : P.verts ⊆ P'.verts := fun z hz => by
    rw [hs.eq, stretchVertexWith_verts]; exact Finset.mem_union_left _ hz
  have hdwP' : 3 ≤ P'.outDeg w := by rw [(hpres.2.2.1 w hwP hwv).2]; exact hdw
  have hwuP' : (w, u) ∈ P'.arcs := by
    rw [hs.eq, stretchVertexWith_arcs]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwu, fun h => hwv (mem_outArcs.mp h).2⟩)
  have hwyP' : (w, y) ∈ P'.arcs := by
    rw [hs.eq, stretchVertexWith_arcs]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwy, fun h => hwv (mem_outArcs.mp h).2⟩)
  obtain ⟨x', hx'P'⟩ := Infinite.exists_notMem_finset P'.verts
  have hx'P : x' ∉ P.verts := fun h => hx'P' (hPv_sub h)
  let Q' : FinDigraph V :=
    { verts := insert x' P'.verts
      arcs := insert (w, x') (insert (x', u) (insert (x', y)
        ((P'.arcs.erase (w, u)).erase (w, y))))
      fst_mem_verts {a b} hab := by
        rcases Finset.mem_insert.mp hab with h | h
        · cases h; exact Finset.mem_insert_of_mem (hPv_sub hwP)
        · rcases Finset.mem_insert.mp h with h | h
          · cases h; exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp h with h | h
            · cases h; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (P'.fst_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
      snd_mem_verts {a b} hab := by
        rcases Finset.mem_insert.mp hab with h | h
        · cases h; exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp h with h | h
          · cases h; exact Finset.mem_insert_of_mem (P'.snd_mem_verts hwuP')
          · rcases Finset.mem_insert.mp h with h | h
            · cases h; exact Finset.mem_insert_of_mem (P'.snd_mem_verts hwyP')
            · exact Finset.mem_insert_of_mem
                (P'.snd_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
      loopless {a b} hab := by
        rcases Finset.mem_insert.mp hab with h | h
        · cases h; exact fun h' => hx'P' (h' ▸ hPv_sub hwP)
        · rcases Finset.mem_insert.mp h with h | h
          · cases h; exact fun h' => hx'P' (h' ▸ P'.snd_mem_verts hwuP')
          · rcases Finset.mem_insert.mp h with h | h
            · cases h; exact fun h' => hx'P' (h' ▸ P'.snd_mem_verts hwyP')
            · exact P'.loopless (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2 }
  have hoP' : IsOutSplitStepAt w P' Q' :=
    ⟨u, y, x', hPv_sub hwP, hdwP', hwuP', hwyP', huy, hx'P', rfl, rfl⟩
  let Q_iso : FinDigraph V :=
    { verts := insert x' P.verts
      arcs := insert (w, x') (insert (x', u) (insert (x', y)
        ((P.arcs.erase (w, u)).erase (w, y))))
      fst_mem_verts {a b} hab := by
        rcases Finset.mem_insert.mp hab with h | h
        · cases h; exact Finset.mem_insert_of_mem hwP
        · rcases Finset.mem_insert.mp h with h | h
          · cases h; exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp h with h | h
            · cases h; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (P.fst_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
      snd_mem_verts {a b} hab := by
        rcases Finset.mem_insert.mp hab with h | h
        · cases h; exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp h with h | h
          · cases h; exact Finset.mem_insert_of_mem (P.snd_mem_verts hwu)
          · rcases Finset.mem_insert.mp h with h | h
            · cases h; exact Finset.mem_insert_of_mem (P.snd_mem_verts hwy)
            · exact Finset.mem_insert_of_mem
                (P.snd_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
      loopless {a b} hab := by
        rcases Finset.mem_insert.mp hab with h | h
        · cases h; exact fun h' => hx'P (h' ▸ hwP)
        · rcases Finset.mem_insert.mp h with h | h
          · cases h; exact fun h' => hx'P (h' ▸ P.snd_mem_verts hwu)
          · rcases Finset.mem_insert.mp h with h | h
            · cases h; exact fun h' => hx'P (h' ▸ P.snd_mem_verts hwy)
            · exact P.loopless (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2 }
  have hQ_outv : Q_iso.outNeighbors hs.v = P.outNeighbors hs.v := by
    ext z
    simp only [Q_iso, mem_outNeighbors, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    have hxv : hs.v ≠ x' := fun h => hx'P (h ▸ hs.hv)
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hP⟩)
      · exact absurd h.symm hwv
      · exact absurd h hxv
      · exact absurd h hxv
      · exact hP
    · intro hP
      exact Or.inr (Or.inr (Or.inr ⟨fun ⟨h, _⟩ => hwv h.symm, fun ⟨h, _⟩ => hwv h.symm, hP⟩))
  have halloc_freshQ : ∀ g, IsGadgetVert hs.d g → hs.alloc g ∉ Q_iso.verts := by
    intro g hg hmem
    have hP'v : P'.verts = P.verts ∪ ((gadgetVertList hs.d).map hs.alloc).toFinset := by
      have h := congrArg FinDigraph.verts hs.eq
      rwa [stretchVertexWith_verts] at h
    rcases Finset.mem_insert.mp hmem with hEq | hP
    · have hmemP' : hs.alloc g ∈ P'.verts := by
        rw [hP'v]
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨g, (mem_gadgetVertList_iff hs.hd).mpr hg, rfl⟩))
      exact hx'P' (hEq ▸ hmemP')
    · exact hs.alloc_fresh g hg hP
  have hQ'_eq : Q' = stretchVertexWith Q_iso hs.v hs.hd (Finset.mem_insert_of_mem hs.hv) hs.child
      (fun m => by rw [← mem_outNeighbors, hQ_outv, mem_outNeighbors]; exact
        mem_outNeighbors.mp ((hs.child_range (hs.child m)).mpr ⟨m, rfl⟩))
      hs.alloc halloc_freshQ hs.alloc_inj := by
    have hP'v : P'.verts = P.verts ∪ ((gadgetVertList hs.d).map hs.alloc).toFinset := by
      have h := congrArg FinDigraph.verts hs.eq
      rwa [stretchVertexWith_verts] at h
    have hP'a : P'.arcs = (P.arcs \ P.outArcs hs.v) ∪
        stretchGadgetArcs hs.v hs.hd hs.child hs.alloc := by
      have h := congrArg FinDigraph.arcs hs.eq
      rwa [stretchVertexWith_arcs] at h
    apply FinDigraph.ext
    · dsimp only [Q']; rw [hP'v, stretchVertexWith_verts]
      ext z; simp only [Q_iso, Finset.mem_insert, Finset.mem_union]; tauto
    · dsimp only [Q']; rw [hP'a, stretchVertexWith_arcs]
      have hdisj : ∀ a b, (a, b) ∈ stretchGadgetArcs hs.v hs.hd hs.child hs.alloc → a ≠ w := by
        intro a b hab haw
        rw [mem_stretchGadgetArcs_iff] at hab
        obtain ⟨s, _, hsval, _, hEq⟩ := hab
        rcases s with ⟨⟩ | g
        · have h1 : a = hs.v := congrArg Prod.fst hEq
          exact hwv (haw.symm.trans h1)
        · have h1 : a = hs.alloc g := congrArg Prod.fst hEq
          exact hs.alloc_fresh g hsval (h1 ▸ haw ▸ hwP)
      ext ⟨a, b⟩
      simp only [Q_iso, Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff,
        mem_outArcs, ne_eq, Prod.mk.injEq]
      have hxv : x' ≠ hs.v := fun h => hx'P (h ▸ hs.hv)
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hny, hnu, ⟨hP, hne⟩ | hG⟩)
        · left; exact ⟨Or.inl ⟨rfl, rfl⟩, fun ⟨_, h⟩ => hwv h⟩
        · left; exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun ⟨_, h⟩ => hxv h⟩
        · left; exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun ⟨_, h⟩ => hxv h⟩
        · left
          exact ⟨Or.inr (Or.inr (Or.inr ⟨hny, hnu, hP⟩)), fun ⟨_, h⟩ => hne ⟨hP, h⟩⟩
        · exact Or.inr hG
      · rintro (⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hny, hnu, hP⟩, hne⟩ | hG)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · right; right; right
          exact ⟨hny, hnu, Or.inl ⟨hP, fun ⟨_, h⟩ =>
            hne ⟨Or.inr (Or.inr (Or.inr ⟨hny, hnu, hP⟩)), h⟩⟩⟩
        · right; right; right
          exact ⟨fun ⟨h, _⟩ => hdisj a b hG h, fun ⟨h, _⟩ => hdisj a b hG h, Or.inr hG⟩
  let ι : V → V := fun z => if z = x' then x else z
  have hL_Q : Q.leaves = P.leaves :=
    (IsOutSplitStep.preserves hwP hdw hwu hwy huy hxP hQv hQa).2.2.2.2.2.1
  have hL_Qi : Q_iso.leaves = P.leaves :=
    (IsOutSplitStep.preserves hwP hdw hwu hwy huy hx'P (rfl : Q_iso.verts = _) rfl).2.2.2.2.2.1
  have hι_iso : IsLeafRespectingIso Q_iso Q ι := by
    refine ⟨hL_Qi.trans hL_Q.symm, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with hz_eq | hzP
      · rw [hz_eq]; simp only [ι, ↓reduceIte]; exact hQv ▸ Finset.mem_insert_self _ _
      · have hne : z ≠ x' := fun h => hx'P (h ▸ hzP)
        simp only [ι, hne, ↓reduceIte]; exact hQv ▸ Finset.mem_insert_of_mem hzP
    · intro a ha b hb hEq
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with ha_eq | haP <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with hb_eq | hbP
      · exact ha_eq.trans hb_eq.symm
      · have hne : b ≠ x' := fun h => hx'P (h ▸ hbP)
        rw [ha_eq] at hEq; simp only [ι, ↓reduceIte, hne] at hEq
        exact absurd (hEq ▸ hbP) hxP
      · have hne : a ≠ x' := fun h => hx'P (h ▸ haP)
        rw [hb_eq] at hEq; simp only [ι, ↓reduceIte, hne] at hEq
        exact absurd (hEq.symm ▸ haP) hxP
      · have ha' : a ≠ x' := fun h => hx'P (h ▸ haP)
        have hb' : b ≠ x' := fun h => hx'P (h ▸ hbP)
        simpa [ι, ha', hb'] using hEq
    · intro z hz
      rw [Finset.mem_coe, hQv, Finset.mem_insert] at hz
      rcases hz with rfl | hzP
      · exact ⟨x', Finset.mem_insert_self _ _, by simp [ι]⟩
      · have hne : z ≠ x' := fun h => hx'P (h ▸ hzP)
        exact ⟨z, Finset.mem_insert_of_mem hzP, by simp [ι, hne]⟩
    · intro a ha b hb
      rw [hQa]
      simp only [Q_iso, Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
      rcases Finset.mem_insert.mp ha with ha_eq | haP <;>
        rcases Finset.mem_insert.mp hb with hb_eq | hbP
      · rw [ha_eq, hb_eq]; simp only [ι, ↓reduceIte]
        have h1 : x ≠ w := fun h => hxP (h ▸ hwP)
        have h2 : x ≠ u := fun h => hxP (h ▸ P.snd_mem_verts hwu)
        have h3 : x ≠ y := fun h => hxP (h ▸ P.snd_mem_verts hwy)
        have h4 : (x, x) ∉ P.arcs := fun h => hxP (P.fst_mem_verts h)
        have h5 : x' ≠ w := fun h => hx'P (h ▸ hwP)
        have h6 : x' ≠ u := fun h => hx'P (h ▸ P.snd_mem_verts hwu)
        have h7 : x' ≠ y := fun h => hx'P (h ▸ P.snd_mem_verts hwy)
        have h8 : (x', x') ∉ P.arcs := fun h => hx'P (P.fst_mem_verts h)
        simp [h1, h2, h3, h4, h5, h6, h7, h8]
      · rw [ha_eq]; have hb' : b ≠ x' := fun h => hx'P (h ▸ hbP)
        simp only [ι, ↓reduceIte, hb']
        have h1 : x ≠ w := fun h => hxP (h ▸ hwP)
        have h2 : x' ≠ w := fun h => hx'P (h ▸ hwP)
        have h3 : (x, b) ∉ P.arcs := fun h => hxP (P.fst_mem_verts h)
        have h4 : (x', b) ∉ P.arcs := fun h => hx'P (P.fst_mem_verts h)
        simp [h1, h2, h3, h4]
      · rw [hb_eq]; have ha' : a ≠ x' := fun h => hx'P (h ▸ haP)
        simp only [ι, ↓reduceIte, ha']
        have h1 : x ≠ u := fun h => hxP (h ▸ P.snd_mem_verts hwu)
        have h2 : x ≠ y := fun h => hxP (h ▸ P.snd_mem_verts hwy)
        have h3 : x' ≠ u := fun h => hx'P (h ▸ P.snd_mem_verts hwu)
        have h4 : x' ≠ y := fun h => hx'P (h ▸ P.snd_mem_verts hwy)
        have h5 : (a, x) ∉ P.arcs := fun h => hxP (P.snd_mem_verts h)
        have h6 : (a, x') ∉ P.arcs := fun h => hx'P (P.snd_mem_verts h)
        simp [h1, h2, h3, h4, h5, h6]
      · have ha' : a ≠ x' := fun h => hx'P (h ▸ haP)
        have hb' : b ≠ x' := fun h => hx'P (h ▸ hbP)
        simp only [ι, ↓reduceIte, ha', hb']
        have h1 : a ≠ x := fun h => hxP (h ▸ haP)
        have h2 : b ≠ x := fun h => hxP (h ▸ hbP)
        simp [h1, h2]
    · intro ℓ hℓ
      have hℓP : ℓ ∈ P.verts := (mem_leaves.mp (hL_Qi ▸ hℓ)).1
      have hne : ℓ ≠ x' := fun h => hx'P (h ▸ hℓP)
      simp [ι, hne]
  have hιv : ι hs.v = hs.v := by
    have hne : hs.v ≠ x' := fun h => hx'P (h ▸ hs.hv)
    simp [ι, hne]
  exact ⟨Q_iso, Q', ι, hι_iso, hoP',
    ⟨hs.v, Finset.mem_insert_of_mem hs.hv, hs.d, hs.hd, hs.child, hs.child_inj,
      fun z => by rw [hQ_outv]; exact hs.child_range z, hs.alloc, halloc_freshQ, hs.alloc_inj,
      hQ'_eq⟩, rfl, hιv⟩

/-- Multi-step backward commutation: any sequence of `IsOutSplitStep`s from `P'` pulls back across
`StretchStep P P'` to a sequence of out-splits from `P` at vertices `≠ hs.v` followed by a
`StretchStep` at `hs.v`. -/
theorem stretchStep_outSplits_bwd {P P' Q' : FinDigraph V} (hs : StretchStep P P')
    (hsteps : Relation.ReflTransGen IsOutSplitStep P' Q') :
    ∃ (Q : FinDigraph V),
      Relation.ReflTransGen (fun A B => ∃ w ≠ hs.v, IsOutSplitStepAt w A B) P Q ∧
      ∃ (hsQ : StretchStep Q Q'), hsQ.v = hs.v := by
  induction hsteps with
  | refl => exact ⟨P, .refl, hs, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨Q₁, hPQ₁, hsQ₁, hv₁⟩ := ih
    obtain ⟨w, Q₂, hwv, hoQ, hsQ₂, hv₂⟩ := stretchStep_outSplit_bwd hsQ₁ hstep
    exact ⟨Q₂, hPQ₁.tail ⟨w, hv₁ ▸ hwv, hoQ⟩, hsQ₂, hv₂.trans hv₁⟩

/-- Multi-step forward commutation: any sequence of out-splits from `P` at vertices `≠ hs.v`
pushes forward across `StretchStep P P'` to a sequence of out-splits from `P'`, a renamed copy
`Q_iso ≃_L Q` fixing `hs.v`, and a `StretchStep Q_iso Q'` at `hs.v`. -/
theorem stretchStep_outSplits_fwd [Infinite V] {P P' Q : FinDigraph V} (hs : StretchStep P P')
    (hsteps : Relation.ReflTransGen (fun A B => ∃ w ≠ hs.v, IsOutSplitStepAt w A B) P Q) :
    ∃ (Q_iso Q' : FinDigraph V) (ι : V → V),
      IsLeafRespectingIso Q_iso Q ι ∧ ι hs.v = hs.v ∧
      Relation.ReflTransGen IsOutSplitStep P' Q' ∧
      ∃ hsQ : StretchStep Q_iso Q', hsQ.v = hs.v := by
  induction hsteps with
  | refl => exact ⟨P, P', id, isLeafRespectingIso_refl P, rfl, .refl, hs, rfl⟩
  | @tail Q₁ Q₂ _ hstep ih =>
    obtain ⟨Q₁_iso, Q₁', ι₁, hι₁, hι₁v, hP'Q₁', hsQ₁, hv₁⟩ := ih
    obtain ⟨w, hwv, ho⟩ := hstep
    obtain ⟨Q₂_mid, ι₂, ho_iso, hι₂, hagree⟩ := hι₁.pullback_outSplitStep ho.toStep
    -- Extract the split vertex `w_iso` of `ho_iso` and check `w_iso ≠ hs.v`.
    obtain ⟨w_iso, u_i, y_i, x_i, hw_i, hd_i, hwu_i, hwy_i, huy_i, hx_i, hv_i, ha_i⟩ := ho_iso
    have hw_ne_v : w_iso ≠ hsQ₁.v := by
      rw [hv₁]
      intro hEq; subst hEq
      have hdeg1 : Q₁_iso.outDeg hs.v = Q₁.outDeg (ι₁ hs.v) := (hι₁.outDeg_eq hw_i).symm
      rw [hι₁v] at hdeg1
      obtain ⟨u, y, x, hwQ₁, hdQ₁, hwu, hwy, huy, hxQ₁, hQ₂v, hQ₂a⟩ := ho
      have hpres1 := IsOutSplitStep.preserves hwQ₁ hdQ₁ hwu hwy huy hxQ₁ hQ₂v hQ₂a
      have hpres2 := IsOutSplitStep.preserves hw_i hd_i hwu_i hwy_i huy_i hx_i hv_i ha_i
      have hEq_deg : Q₂_mid.outDeg hs.v = Q₂.outDeg hs.v := by
        have h1 := hι₂.outDeg_eq (hv_i ▸ Finset.mem_insert_of_mem hw_i)
        rw [hagree hs.v hw_i, hι₁v] at h1; exact h1.symm
      have hQ₁v : hs.v ∈ Q₁.verts := hι₁v ▸ hι₁.mapsTo hs.v hw_i
      have hQ₂_v_deg : Q₂.outDeg hs.v = Q₁.outDeg hs.v :=
        (hpres1.2.2.2.2.1 hs.v hQ₁v hwv.symm).2
      omega
    obtain ⟨Q₂_iso, Q₂', ι₃, hι₃, hoQ₁', hsQ₂, hv₂, hι₃v⟩ :=
      stretchStep_outSplit_fwd hsQ₁ hw_ne_v
        ⟨u_i, y_i, x_i, hw_i, hd_i, hwu_i, hwy_i, huy_i, hx_i, hv_i, ha_i⟩
    refine ⟨Q₂_iso, Q₂', ι₂ ∘ ι₃, hι₃.comp hι₂, ?_, hP'Q₁'.tail hoQ₁'.toStep, hsQ₂, hv₂.trans hv₁⟩
    simp only [Function.comp_apply]
    rw [← hv₁, hι₃v, hv₁, hagree hs.v (hv₁ ▸ hsQ₁.hv), hι₁v]

/-! ### Star Replacement by a Binary Out-Tree -/

/-- Replace the outgoing star of vertex `v` in `N` by an out-tree `B` rooted at `v` with leaf set
`N.outNeighbors v` and fresh internal vertices. -/
@[expose] def replaceStar (N : FinDigraph V) (v : V) (B : FinDigraph V) : FinDigraph V where
  verts := N.verts ∪ B.verts
  arcs := (N.arcs \ N.outArcs v) ∪ B.arcs
  fst_mem_verts h := by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact Finset.mem_union_left _ (N.fst_mem_verts (Finset.mem_sdiff.mp h1).1)
    · exact Finset.mem_union_right _ (B.fst_mem_verts h2)
  snd_mem_verts h := by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact Finset.mem_union_left _ (N.snd_mem_verts (Finset.mem_sdiff.mp h1).1)
    · exact Finset.mem_union_right _ (B.snd_mem_verts h2)
  loopless h := by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact N.loopless (Finset.mem_sdiff.mp h1).1
    · exact B.loopless h2

/-- Vertex set of `replaceStar`. -/
theorem replaceStar_verts (N : FinDigraph V) (v : V) (B : FinDigraph V) :
    (replaceStar N v B).verts = N.verts ∪ B.verts :=
  rfl

/-- Arc set of `replaceStar`. -/
theorem replaceStar_arcs (N : FinDigraph V) (v : V) (B : FinDigraph V) :
    (replaceStar N v B).arcs = (N.arcs \ N.outArcs v) ∪ B.arcs :=
  rfl

/-- Any out-tree `B` rooted at `v` with leaves `N.outNeighbors v`, `2 ≤ B.outDeg v`, all other
internal vertices having out-degree `2`, and fresh internal vertices arises from `N` by a sequence
of out-splits at `v`. -/
theorem outSplitsAt_replaceStar {N B : FinDigraph V} {v : V} (hv : v ∈ N.verts)
    (hB : B.IsOutTree) (hBr : B.root hB.isRooted = v)
    (hBL : B.leaves = N.outNeighbors v)
    (hv2 : 2 ≤ B.outDeg v)
    (hB_int : ∀ x ∈ B.verts, x ≠ v → x ∉ B.leaves → B.outDeg x = 2)
    (hfresh : ∀ x ∈ B.verts, x ≠ v → x ∉ N.outNeighbors v → x ∉ N.verts) :
    Relation.ReflTransGen (IsOutSplitStepAt v) N (replaceStar N v B) := by
  -- Induct on `k = (B.verts \ insert v (N.outNeighbors v)).card`.
  suffices ∀ (k : ℕ) (B : FinDigraph V) (hB : B.IsOutTree),
      B.root hB.isRooted = v → B.leaves = N.outNeighbors v →
      2 ≤ B.outDeg v → (∀ x ∈ B.verts, x ≠ v → x ∉ B.leaves → B.outDeg x = 2) →
      (∀ x ∈ B.verts, x ≠ v → x ∉ N.outNeighbors v → x ∉ N.verts) →
      (B.verts \ insert v (N.outNeighbors v)).card = k →
      Relation.ReflTransGen (IsOutSplitStepAt v) N (replaceStar N v B) by
    exact this _ B hB hBr hBL hv2 hB_int hfresh rfl
  intro k
  induction k with
  | zero =>
    intro B hB hBr hBL _ _ _ hcard
    have hsub : B.verts ⊆ insert v (N.outNeighbors v) :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
    have hEq : replaceStar N v B = N := by
      apply FinDigraph.ext
      · simp only [replaceStar]
        refine Finset.union_eq_left.mpr (hsub.trans fun x hx => ?_)
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv
        · exact N.snd_mem_verts (mem_outNeighbors.mp hx')
      · ext ⟨a, b⟩
        simp only [replaceStar, Finset.mem_union, Finset.mem_sdiff, mem_outArcs]
        constructor
        · rintro (⟨h1, _⟩ | hB_ab)
          · exact h1
          · have ha_mem := hsub (B.fst_mem_verts hB_ab)
            have ha_eq : a = v := by
              rcases Finset.mem_insert.mp ha_mem with rfl | haL
              · rfl
              · exact absurd hB_ab ((outDeg_eq_zero_iff.mp
                  (mem_leaves.mp (hBL.symm ▸ haL)).2) b)
            subst a
            have hb_mem := hsub (B.snd_mem_verts hB_ab)
            rcases Finset.mem_insert.mp hb_mem with rfl | hbL
            · exact absurd rfl (B.loopless hB_ab)
            · exact mem_outNeighbors.mp hbL
        · intro hab
          by_cases hav : a = v
          · subst a; right
            have hbL : b ∈ B.leaves := hBL.symm ▸ mem_outNeighbors.mpr hab
            have hbm : b ∈ B.verts := (mem_leaves.mp hbL).1
            have hbnr : b ≠ B.root hB.isRooted := fun hr => by
              rw [hBr] at hr; exact N.loopless hab hr.symm
            have hp := hB.parent_arc hbm hbnr
            have hp_eq : hB.parent hbm hbnr = v := by
              rcases Finset.mem_insert.mp (hsub (B.fst_mem_verts hp)) with h1 | h2
              · exact h1
              · exact absurd hp ((outDeg_eq_zero_iff.mp (mem_leaves.mp (hBL.symm ▸ h2)).2) b)
            rwa [hp_eq] at hp
          · left; exact ⟨hab, fun h => hav h.2⟩
    rw [hEq]
  | succ k' ih =>
    intro B hB hBr hBL hv2 hB_int hfresh hcard
    -- There exists a child `x` of `v` in `B` that is not a leaf (hence has `B.outDeg x = 2`).
    have hex_child : ∃ x, (v, x) ∈ B.arcs ∧ x ∉ B.leaves := by
      have hpos : 0 < (B.verts \ insert v (N.outNeighbors v)).card := by omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      obtain ⟨hyB, hyn⟩ := Finset.mem_sdiff.mp hy
      have hyv : y ≠ v := fun h => hyn (h ▸ Finset.mem_insert_self _ _)
      have hreach : B.StrictReaches v y :=
        ⟨hBr ▸ hB.isDAG.root_reaches hB.isRooted hyB, hyv.symm⟩
      obtain ⟨x, hvx, hxy⟩ := (strictReaches_iff_exists_arc_reaches hB.isDAG).mp hreach
      refine ⟨x, hvx, fun hxL => ?_⟩
      rcases eq_or_ne x y with rfl | hne
      · exact hyn (Finset.mem_insert_of_mem (hBL ▸ hxL))
      · obtain ⟨q, hxq, _⟩ := (strictReaches_iff_exists_arc_reaches hB.isDAG).mp ⟨hxy, hne⟩
        exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hxL).2) q hxq
    obtain ⟨x, hvx, hx_nl⟩ := hex_child
    have hxv : x ≠ v := (B.loopless hvx).symm
    have hxB : x ∈ B.verts := B.snd_mem_verts hvx
    have hx2 : B.outDeg x = 2 := hB_int x hxB hxv hx_nl
    have hx_notN : x ∉ N.verts := hfresh x hxB hxv (by rwa [← hBL])
    obtain ⟨B', hB'_ot, hsplitB, hB'v, hB'L, hB'deg, hB'degv⟩ :=
      exists_contractOutSplit hB hvx hv2 hx2
    have hB'r : B'.root hB'_ot.isRooted = v := by
      have hvB' : v ∈ B'.verts := hB'v ▸ Finset.mem_erase.mpr ⟨hxv.symm, B.fst_mem_verts hvx⟩
      refine (B'.eq_root_of_isRoot hB'_ot.isRooted ⟨hvB', ?_⟩).symm
      obtain ⟨w₀, u₀, y₀, x₀, hw₀, hd₀, hwu₀, hwy₀, huy₀, hx₀, hv₀, ha₀⟩ := hsplitB
      have hpres := IsOutSplitStep.preserves hw₀ hd₀ hwu₀ hwy₀ huy₀ hx₀ hv₀ ha₀
      have hrv : B.inDeg v = 0 := hBr ▸ B.inDeg_root hB.isRooted
      by_cases hvw : v = w₀
      · rw [hvw, ← hpres.2.2.1, ← hvw]; exact hrv
      · rw [← (hpres.2.2.2.2.1 v hvB' hvw).1]; exact hrv
    have hB'_int : ∀ z ∈ B'.verts, z ≠ v → z ∉ B'.leaves → B'.outDeg z = 2 := by
      intro z hz hzv hznl
      rw [hB'deg z hz hzv]
      exact hB_int z (Finset.mem_of_mem_erase (hB'v ▸ hz)) hzv (hB'L ▸ hznl)
    have hB'_fresh : ∀ z ∈ B'.verts, z ≠ v → z ∉ N.outNeighbors v → z ∉ N.verts := fun z hz =>
      hfresh z (Finset.mem_of_mem_erase (hB'v ▸ hz))
    have hcard' : (B'.verts \ insert v (N.outNeighbors v)).card = k' := by
      have hEq : B'.verts \ insert v (N.outNeighbors v) =
          (B.verts \ insert v (N.outNeighbors v)).erase x := by
        rw [hB'v]; ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hx_in : x ∈ B.verts \ insert v (N.outNeighbors v) :=
        Finset.mem_sdiff.mpr ⟨hxB, fun h => by
          rcases Finset.mem_insert.mp h with rfl | hL
          · exact hxv rfl
          · exact hx_nl (hBL.symm ▸ hL)⟩
      rw [hEq, Finset.card_erase_of_mem hx_in, hcard]; omega
    have hsteps := ih B' hB'_ot hB'r (hB'L.trans hBL) (by omega) hB'_int hB'_fresh hcard'
    -- Lift `hsplitB : IsOutSplitStep B' B` to `replaceStar N v B' → replaceStar N v B`.
    obtain ⟨w₀, u₀, y₀, x₀, hw₀, hd₀, hwu₀, hwy₀, huy₀, hx₀, hv₀, ha₀⟩ := hsplitB
    have hx₀_eq : x₀ = x := by
      have hm : x₀ ∈ insert x B'.verts := by
        rw [hB'v, Finset.insert_erase hxB, hv₀]; exact Finset.mem_insert_self _ _
      exact (Finset.mem_insert.mp hm).resolve_right hx₀
    subst x₀
    have hw₀_eq : w₀ = v := by
      have h1 : (w₀, x) ∈ B.arcs := ha₀ ▸ Finset.mem_insert_self _ _
      have hxnr : x ≠ B.root hB.isRooted := fun h => hxv (h.trans hBr)
      exact (hB.eq_parent hxB hxnr h1).trans (hB.eq_parent hxB hxnr hvx).symm
    subst w₀
    have hR_step : IsOutSplitStepAt v (replaceStar N v B') (replaceStar N v B) := by
      have hvR : v ∈ (replaceStar N v B').verts := Finset.mem_union_left _ hv
      have hR_outv : (replaceStar N v B').outNeighbors v = B'.outNeighbors v := by
        ext z
        simp only [replaceStar, mem_outNeighbors, Finset.mem_union, Finset.mem_sdiff, mem_outArcs]
        exact ⟨fun h => h.resolve_left fun h1 => h1.2 ⟨h1.1, trivial⟩, Or.inr⟩
      have hdR : 3 ≤ (replaceStar N v B').outDeg v := by
        rw [outDeg, hR_outv]; exact hd₀
      have hxR : x ∉ (replaceStar N v B').verts := fun h => by
        rcases Finset.mem_union.mp h with hN | hB'm
        · exact hx_notN hN
        · exact hx₀ hB'm
      refine ⟨u₀, y₀, x, hvR, hdR, Finset.mem_union_right _ hwu₀,
        Finset.mem_union_right _ hwy₀, huy₀, hxR, ?_, ?_⟩
      · simp only [replaceStar, hv₀]; ext z
        simp only [Finset.mem_union, Finset.mem_insert]; tauto
      · simp only [replaceStar, ha₀]
        ext ⟨a, b⟩
        simp only [Finset.mem_union, Finset.mem_sdiff, mem_outArcs, Finset.mem_insert,
          Finset.mem_erase, ne_eq, Prod.mk.injEq]
        constructor
        · rintro (⟨hN, hnev⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hny, hnu, hB'a⟩)
          · right; right; right
            refine ⟨fun ⟨h, _⟩ => hnev ⟨hN, h⟩, fun ⟨h, _⟩ => hnev ⟨hN, h⟩, Or.inl ⟨hN, hnev⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · right; right; right; exact ⟨hny, hnu, Or.inr hB'a⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hny, hnu, ⟨hN, hnev⟩ | hB'a⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · exact Or.inl ⟨hN, hnev⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hny, hnu, hB'a⟩)))
    exact hsteps.tail hR_step

/-- Conversely, any sequence of `IsOutSplitStepAt v` from `N` ending with `M.outDeg v = 2`
replaces `v`'s outgoing star by a binary out-tree `B` rooted at `v` with leaves
`N.outNeighbors v` and fresh internal vertices. -/
theorem exists_binaryTree_of_outSplitsAt {N M : FinDigraph V} {v : V}
    (_hN : N.IsNetwork) (hv : v ∈ N.verts) (hd : 3 ≤ N.outDeg v)
    (hsteps : Relation.ReflTransGen (IsOutSplitStepAt v) N M) (hMv : M.outDeg v = 2) :
    ∃ (B : FinDigraph V) (hB : B.IsOutTree),
      B.root hB.isRooted = v ∧ B.leaves = N.outNeighbors v ∧
      (∀ x ∈ B.verts, x ∉ B.leaves → B.outDeg x = 2) ∧
      (∀ x ∈ B.verts, x ≠ v → x ∉ N.outNeighbors v → x ∉ N.verts) ∧
      M = replaceStar N v B := by
  -- Prove the general invariant along `hsteps` (without `M.outDeg v = 2`) by induction on `hsteps`.
  suffices hgen : ∃ (B : FinDigraph V) (hB : B.IsOutTree),
      B.root hB.isRooted = v ∧ B.leaves = N.outNeighbors v ∧
      (∀ x ∈ B.verts, x ≠ v → x ∉ B.leaves → B.outDeg x = 2) ∧
      (∀ x ∈ B.verts, x ≠ v → x ∉ N.outNeighbors v → x ∉ N.verts) ∧
      M = replaceStar N v B by
    obtain ⟨B, hB, hBr, hBL, hBint, hBfresh, rfl⟩ := hgen
    refine ⟨B, hB, hBr, hBL, fun x hx hxnl => ?_, hBfresh, rfl⟩
    by_cases hxv : x = v
    · subst x
      have hout : (replaceStar N v B).outNeighbors v = B.outNeighbors v := by
        ext z
        simp only [replaceStar, mem_outNeighbors, Finset.mem_union, Finset.mem_sdiff, mem_outArcs]
        exact ⟨fun h => h.resolve_left fun h1 => h1.2 ⟨h1.1, trivial⟩, Or.inr⟩
      rw [← hMv, outDeg, outDeg, hout]
    · exact hBint x hx hxv hxnl
  clear hMv
  induction hsteps with
  | refl =>
    -- Star tree `B₀` rooted at `v` with leaves `N.outNeighbors v`.
    have hv_not_out : v ∉ N.outNeighbors v := fun h => N.loopless (mem_outNeighbors.mp h) rfl
    let B₀ : FinDigraph V :=
      { verts := insert v (N.outNeighbors v)
        arcs := (N.outNeighbors v).image fun c => (v, c)
        fst_mem_verts {a b} h := by
          obtain ⟨c, _, hEq⟩ := Finset.mem_image.mp h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact Finset.mem_insert_self _ _
        snd_mem_verts {a b} h := by
          obtain ⟨c, hc, hEq⟩ := Finset.mem_image.mp h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact Finset.mem_insert_of_mem hc
        loopless {a b} h := by
          obtain ⟨c, hc, hEq⟩ := Finset.mem_image.mp h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact fun heq => hv_not_out (heq ▸ hc) }
    have hB₀_dag : B₀.IsDAG := by
      refine ⟨⟨v, Finset.mem_insert_self _ _⟩, fun x hx => ?_⟩
      obtain ⟨y, hxy, hyx⟩ := Relation.TransGen.head'_iff.mp hx
      have h1 : (x, y) ∈ B₀.arcs := hxy
      obtain ⟨c, hc, hEq⟩ := Finset.mem_image.mp h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      cases hyx using Relation.ReflTransGen.head_induction_on with
      | refl => exact hv_not_out hc
      | head hyz _ _ =>
        obtain ⟨c', _, hEq'⟩ := Finset.mem_image.mp hyz
        have hcv : c = v := (congrArg Prod.fst hEq').symm
        exact hv_not_out (hcv ▸ hc)
    have hB₀_in : ∀ z ∈ B₀.verts, B₀.inNeighbors z = if z = v then ∅ else {v} := by
      intro z hz
      ext a
      simp only [B₀, mem_inNeighbors, Finset.mem_image, Prod.mk.injEq]
      split_ifs with hzv
      · subst hzv; simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
        intro c hc _ hcv; exact hv_not_out (hcv ▸ hc)
      · have hzout : z ∈ N.outNeighbors v := (Finset.mem_insert.mp hz).resolve_left hzv
        simp only [Finset.mem_singleton]
        exact ⟨fun ⟨_, _, h1, _⟩ => h1.symm, fun h => ⟨z, hzout, h.symm, rfl⟩⟩
    have hB₀_root : B₀.IsRooted := by
      refine ⟨v, ⟨Finset.mem_insert_self _ _, by
          rw [inDeg, hB₀_in v (Finset.mem_insert_self _ _)]; simp⟩, fun r ⟨hr, hrin⟩ => ?_⟩
      by_contra hrv
      rw [inDeg, hB₀_in r hr] at hrin
      simp only [hrv, ↓reduceIte, Finset.card_singleton] at hrin
      omega
    have hB₀_r : B₀.root hB₀_root = v :=
      (B₀.eq_root_of_isRoot hB₀_root ⟨Finset.mem_insert_self _ _, by
        rw [inDeg, hB₀_in v (Finset.mem_insert_self _ _)]; simp⟩).symm
    have hB₀_ot : B₀.IsOutTree :=
      ⟨hB₀_dag, hB₀_root, fun z hz => by
        rw [inDeg, hB₀_in z hz]; split_ifs <;> simp⟩
    have hB₀_L : B₀.leaves = N.outNeighbors v := by
      ext z
      simp only [mem_leaves, outDeg_eq_zero_iff, B₀, Finset.mem_insert, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | hz, hno⟩
        · have hpos : 0 < (N.outNeighbors z).card := by rw [← outDeg]; omega
          obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
          exact absurd ⟨c, hc, rfl, rfl⟩ (hno c)
        · exact hz
      · intro hz
        refine ⟨Or.inr hz, fun w ⟨c, hc, h1, _⟩ => hv_not_out (h1 ▸ hz)⟩
    have hB₀_eq : N = replaceStar N v B₀ := by
      apply FinDigraph.ext
      · symm; simp only [replaceStar, B₀]
        refine Finset.union_eq_left.mpr fun x hx => ?_
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv
        · exact N.snd_mem_verts (mem_outNeighbors.mp hx')
      · ext ⟨a, b⟩
        simp only [replaceStar, B₀, Finset.mem_union, Finset.mem_sdiff, mem_outArcs,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · intro hab
          by_cases hav : a = v
          · subst hav; right; exact ⟨b, mem_outNeighbors.mpr hab, rfl, rfl⟩
          · left; exact ⟨hab, fun h => hav h.2⟩
        · rintro (⟨hab, _⟩ | ⟨c, hc, rfl, rfl⟩)
          · exact hab
          · exact mem_outNeighbors.mp hc
    refine ⟨B₀, hB₀_ot, hB₀_r, hB₀_L, ?_, ?_, hB₀_eq⟩
    · intro x hx hxv hxnl
      exact absurd (hB₀_L.symm ▸ (Finset.mem_insert.mp hx).resolve_left hxv) hxnl
    · intro x hx hxv hxno
      exact absurd ((Finset.mem_insert.mp hx).resolve_left hxv) hxno
  | @tail M₁ M₂ _ hstep ih =>
    obtain ⟨B₁, hB₁, hB₁r, hB₁L, hB₁int, hB₁fresh, hM₁eq⟩ := ih
    subst hM₁eq
    obtain ⟨u, w, x, _, hd₁, hvu, hvw, huw, hxM₁, hM₂v, hM₂a⟩ := hstep
    have hR_outv : (replaceStar N v B₁).outNeighbors v = B₁.outNeighbors v := by
      ext z
      simp only [replaceStar, mem_outNeighbors, Finset.mem_union, Finset.mem_sdiff, mem_outArcs]
      exact ⟨fun h => h.resolve_left fun h1 => h1.2 ⟨h1.1, trivial⟩, Or.inr⟩
    have hvB₁ : v ∈ B₁.verts := hB₁r ▸ B₁.root_mem_verts hB₁.isRooted
    have hdB₁ : 3 ≤ B₁.outDeg v := by rw [outDeg, ← hR_outv]; exact hd₁
    have hvuB₁ : (v, u) ∈ B₁.arcs := by
      rw [← mem_outNeighbors, ← hR_outv, mem_outNeighbors]; exact hvu
    have hvwB₁ : (v, w) ∈ B₁.arcs := by
      rw [← mem_outNeighbors, ← hR_outv, mem_outNeighbors]; exact hvw
    have hxB₁ : x ∉ B₁.verts := fun h => hxM₁ (Finset.mem_union_right _ h)
    have hxN : x ∉ N.verts := fun h => hxM₁ (Finset.mem_union_left _ h)
    let B₂ : FinDigraph V :=
      { verts := insert x B₁.verts
        arcs := insert (v, x) (insert (x, u) (insert (x, w)
          ((B₁.arcs.erase (v, u)).erase (v, w))))
        fst_mem_verts {a b} hab := by
          rcases Finset.mem_insert.mp hab with h | h
          · cases h; exact Finset.mem_insert_of_mem hvB₁
          · rcases Finset.mem_insert.mp h with h | h
            · cases h; exact Finset.mem_insert_self _ _
            · rcases Finset.mem_insert.mp h with h | h
              · cases h; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem
                  (B₁.fst_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
        snd_mem_verts {a b} hab := by
          rcases Finset.mem_insert.mp hab with h | h
          · cases h; exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp h with h | h
            · cases h; exact Finset.mem_insert_of_mem (B₁.snd_mem_verts hvuB₁)
            · rcases Finset.mem_insert.mp h with h | h
              · cases h; exact Finset.mem_insert_of_mem (B₁.snd_mem_verts hvwB₁)
              · exact Finset.mem_insert_of_mem
                  (B₁.snd_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
        loopless {a b} hab := by
          rcases Finset.mem_insert.mp hab with h | h
          · cases h; exact fun h' => hxB₁ (h' ▸ hvB₁)
          · rcases Finset.mem_insert.mp h with h | h
            · cases h; exact fun h' => hxB₁ (h' ▸ B₁.snd_mem_verts hvuB₁)
            · rcases Finset.mem_insert.mp h with h | h
              · cases h; exact fun h' => hxB₁ (h' ▸ B₁.snd_mem_verts hvwB₁)
              · exact B₁.loopless (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2 }
    have hpres := IsOutSplitStep.preserves hvB₁ hdB₁ hvuB₁ hvwB₁ huw hxB₁ (rfl : B₂.verts = _) rfl
    have hB₂_dag : B₂.IsDAG := hpres.2.2.2.2.2.2 hB₁.isDAG
    have hB₂_root : B₂.IsRooted := by
      refine ⟨v, ⟨Finset.mem_insert_of_mem hvB₁, by
          rw [hpres.2.2.1, ← hB₁r]; exact B₁.inDeg_root hB₁.isRooted⟩, fun r ⟨hr, hrin⟩ => ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hr1
      · have := hpres.1; omega
      · by_cases hrv : r = v
        · exact hrv
        · have h1 := (hpres.2.2.2.2.1 r hr1 hrv).1
          rw [h1] at hrin
          exact (B₁.eq_root_of_isRoot hB₁.isRooted ⟨hr1, hrin⟩).trans hB₁r
    have hB₂r : B₂.root hB₂_root = v :=
      (B₂.eq_root_of_isRoot hB₂_root ⟨Finset.mem_insert_of_mem hvB₁, by
        rw [hpres.2.2.1, ← hB₁r]; exact B₁.inDeg_root hB₁.isRooted⟩).symm
    have hB₂_ot : B₂.IsOutTree := by
      refine ⟨hB₂_dag, hB₂_root, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · omega
      · by_cases hzv : z = v
        · rw [hzv, hpres.2.2.1]; exact hB₁.inDeg_le_one v hvB₁
        · rw [(hpres.2.2.2.2.1 z hz1 hzv).1]; exact hB₁.inDeg_le_one z hz1
    have hB₂L : B₂.leaves = N.outNeighbors v := hpres.2.2.2.2.2.1.trans hB₁L
    have hB₂int : ∀ z ∈ B₂.verts, z ≠ v → z ∉ B₂.leaves → B₂.outDeg z = 2 := by
      intro z hz hzv hznl
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact hpres.2.1
      · rw [(hpres.2.2.2.2.1 z hz1 hzv).2]
        exact hB₁int z hz1 hzv (hpres.2.2.2.2.2.1 ▸ hznl)
    have hB₂fresh : ∀ z ∈ B₂.verts, z ≠ v → z ∉ N.outNeighbors v → z ∉ N.verts := by
      intro z hz hzv hzno
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact hxN
      · exact hB₁fresh z hz1 hzv hzno
    have hM₂_eq : M₂ = replaceStar N v B₂ := by
      apply FinDigraph.ext
      · rw [hM₂v]; simp only [replaceStar, B₂]; ext z
        simp only [Finset.mem_insert, Finset.mem_union]; tauto
      · rw [hM₂a]; simp only [replaceStar, B₂]
        ext ⟨a, b⟩
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff,
          mem_outArcs, ne_eq, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hnw, hnu, ⟨hN1, hnev⟩ | hB₁a⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          · exact Or.inl ⟨hN1, hnev⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hnw, hnu, hB₁a⟩)))
        · rintro (⟨hN1, hnev⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hnw, hnu, hB₁a⟩)
          · right; right; right
            refine ⟨fun ⟨h, _⟩ => hnev ⟨hN1, h⟩, fun ⟨h, _⟩ => hnev ⟨hN1, h⟩, Or.inl ⟨hN1, hnev⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · right; right; right; exact ⟨hnw, hnu, Or.inr hB₁a⟩
    exact ⟨B₂, hB₂_ot, hB₂r, hB₂L, hB₂int, hB₂fresh, hM₂_eq⟩

end Papers.arxiv_2511_20771

