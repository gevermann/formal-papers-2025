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

public import Papers.arxiv_2511_20771.Resolutions
public import Papers.arxiv_2511_20771.TreeExtension

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# In-Splitting, Resolution Existence, and Scanwidth Preservation (Lemma 10)

This module proves:
* Preservation of DAGs, phylogenetic networks, leaves, and `maxOutDeg` under `IsInSplitStep`
  (and preservation of phylogenetic networks, leaves, and `maxInDeg` under `IsOutSplitStep`).
* Existence of binary in-resolutions, out-resolutions, and resolutions on infinite vertex types.
* Constructive arc subdivision `subdivArc` and its reachability characterization.
* **Lemma 10 (`lem:swin`, `main.tex:1070-1073, 1575-1603`)**: Subdividing `(parent_Γ(v), v)` in a
  tree extension `Γ` of `N` produces a tree extension `Γ'` of an in-split `N'` with
  `sw_{N'}(Γ') ≤ sw_N(Γ)`, hence `sw(N') ≤ sw(N)`.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

variable {V : Type*} [DecidableEq V]

/-! ### Preservation Under In-Splitting and Out-Splitting -/

/-- A single in-splitting step preserves `IsDAG`, `leaves`, and all degrees except `inDeg v`
(which decreases by `1`) and the fresh vertex `x` (which has `inDeg = 2, outDeg = 1`). -/
theorem IsInSplitStep.preserves {N N' : FinDigraph V} {v u w x : V}
    (hv : v ∈ N.verts) (hd : 3 ≤ N.inDeg v)
    (huv : (u, v) ∈ N.arcs) (hwv : (w, v) ∈ N.arcs) (huw : u ≠ w) (hx : x ∉ N.verts)
    (hv' : N'.verts = insert x N.verts)
    (ha' : N'.arcs = insert (u, x) (insert (w, x) (insert (x, v)
      ((N.arcs.erase (u, v)).erase (w, v))))) :
    N'.inDeg x = 2 ∧ N'.outDeg x = 1 ∧
    N'.inDeg v + 1 = N.inDeg v ∧ N'.outDeg v = N.outDeg v ∧
    (∀ z ∈ N.verts, z ≠ v → N'.inDeg z = N.inDeg z ∧ N'.outDeg z = N.outDeg z) ∧
    N'.leaves = N.leaves ∧ (N.IsDAG → N'.IsDAG) := by
  have hxv : x ≠ v := fun h => hx (h ▸ hv)
  have hxu : x ≠ u := fun h => hx (h ▸ N.fst_mem_verts huv)
  have hxw : x ≠ w := fun h => hx (h ▸ N.fst_mem_verts hwv)
  have hinx : N'.inNeighbors x = {u, w} := by
    ext a
    simp only [mem_inNeighbors, ha', Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
      ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨_, _, h3⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd h2 hxv
      · exact absurd (N.snd_mem_verts h3) hx
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, trivial⟩
      · exact Or.inr (Or.inl ⟨rfl, trivial⟩)
  have houtx : N'.outNeighbors x = {v} := by
    ext a
    simp only [mem_outNeighbors, ha', Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton,
      ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨_, _, h3⟩)
      · exact absurd h1 hxu
      · exact absurd h1 hxw
      · rfl
      · exact absurd (N.fst_mem_verts h3) hx
    · rintro rfl; exact Or.inr (Or.inr (Or.inl ⟨trivial, rfl⟩))
  have houtv : N'.outNeighbors v = N.outNeighbors v := by
    ext a
    simp only [mem_outNeighbors, ha', Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h3⟩)
      · exact absurd h1.symm (N.loopless huv)
      · exact absurd h1.symm (N.loopless hwv)
      · exact absurd h1.symm hxv
      · exact h3
    · intro hva
      exact Or.inr (Or.inr (Or.inr ⟨fun ⟨h1, _⟩ => N.loopless hwv h1.symm,
        fun ⟨h1, _⟩ => N.loopless huv h1.symm, hva⟩))
  have hinv : N'.inNeighbors v = insert x (((N.inNeighbors v).erase u).erase w) := by
    ext a
    simp only [mem_inNeighbors, ha', Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨rfl, _⟩ | ⟨h1, h2, h3⟩)
      · exact absurd h2.symm hxv
      · exact absurd h2.symm hxv
      · exact Or.inl rfl
      · exact Or.inr ⟨fun haw => h1 ⟨haw, trivial⟩, fun hau => h2 ⟨hau, trivial⟩, h3⟩
    · rintro (rfl | ⟨haw, hau, h3⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, trivial⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨fun ⟨h, _⟩ => haw h, fun ⟨h, _⟩ => hau h, h3⟩))
  have hinv_card : N'.inDeg v + 1 = N.inDeg v := by
    have hxm : x ∉ ((N.inNeighbors v).erase u).erase w := fun h =>
      hx (N.fst_mem_verts (mem_inNeighbors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2))
    have hum : u ∈ N.inNeighbors v := mem_inNeighbors.mpr huv
    have hwm : w ∈ (N.inNeighbors v).erase u :=
      Finset.mem_erase.mpr ⟨Ne.symm huw, mem_inNeighbors.mpr hwv⟩
    rw [inDeg, hinv, Finset.card_insert_of_notMem hxm, Finset.card_erase_of_mem hwm,
      Finset.card_erase_of_mem hum]
    unfold inDeg at hd ⊢
    omega
  have hother : ∀ z ∈ N.verts, z ≠ v → N'.inDeg z = N.inDeg z ∧ N'.outDeg z = N.outDeg z := by
    intro z hz hzv
    have hzx : z ≠ x := fun h => hx (h ▸ hz)
    constructor
    · have hne : N'.inNeighbors z = N.inNeighbors z := by
        ext a
        simp only [mem_inNeighbors, ha', Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
        exact ⟨fun h => by
            rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, h3⟩
            · exact absurd h2 hzx
            · exact absurd h2 hzx
            · exact absurd h2 hzv
            · exact h3,
          fun h => Or.inr (Or.inr (Or.inr ⟨fun ⟨_, h2⟩ => hzv h2, fun ⟨_, h2⟩ => hzv h2, h⟩))⟩
      rw [inDeg, hne]; rfl
    · by_cases hzu : z = u
      · subst hzu
        have hne : N'.outNeighbors z = insert x ((N.outNeighbors z).erase v) := by
          ext a
          simp only [mem_outNeighbors, ha', Finset.mem_insert, Finset.mem_erase, ne_eq,
            Prod.mk.injEq]
          constructor
          · rintro (⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, h3⟩)
            · exact Or.inl rfl
            · exact absurd h1 huw
            · exact absurd h1 hzx
            · exact Or.inr ⟨fun hav => h2 ⟨trivial, hav⟩, h3⟩
          · rintro (rfl | ⟨hav, h3⟩)
            · exact Or.inl ⟨trivial, rfl⟩
            · exact Or.inr (Or.inr (Or.inr ⟨fun ⟨h, _⟩ => huw h, fun ⟨_, h⟩ => hav h, h3⟩))
        have hxm : x ∉ (N.outNeighbors z).erase v := fun h =>
          hx (N.snd_mem_verts (mem_outNeighbors.mp (Finset.mem_erase.mp h).2))
        have hvm : v ∈ N.outNeighbors z := mem_outNeighbors.mpr huv
        rw [outDeg, hne, Finset.card_insert_of_notMem hxm, Finset.card_erase_of_mem hvm]
        have hpos : 0 < (N.outNeighbors z).card := Finset.card_pos.mpr ⟨v, hvm⟩
        unfold outDeg; omega
      · by_cases hzw : z = w
        · subst hzw
          have hne : N'.outNeighbors z = insert x ((N.outNeighbors z).erase v) := by
            ext a
            simp only [mem_outNeighbors, ha', Finset.mem_insert, Finset.mem_erase, ne_eq,
              Prod.mk.injEq]
            constructor
            · rintro (⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _, h3⟩)
              · exact absurd h1 (Ne.symm huw)
              · exact Or.inl rfl
              · exact absurd h1 hzx
              · exact Or.inr ⟨fun hav => h1 ⟨trivial, hav⟩, h3⟩
            · rintro (rfl | ⟨hav, h3⟩)
              · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
              · exact Or.inr (Or.inr (Or.inr
                  ⟨fun ⟨_, h⟩ => hav h, fun ⟨h, _⟩ => (Ne.symm huw) h, h3⟩))
          have hxm : x ∉ (N.outNeighbors z).erase v := fun h =>
            hx (N.snd_mem_verts (mem_outNeighbors.mp (Finset.mem_erase.mp h).2))
          have hvm : v ∈ N.outNeighbors z := mem_outNeighbors.mpr hwv
          rw [outDeg, hne, Finset.card_insert_of_notMem hxm, Finset.card_erase_of_mem hvm]
          have hpos : 0 < (N.outNeighbors z).card := Finset.card_pos.mpr ⟨v, hvm⟩
          unfold outDeg; omega
        · have hne : N'.outNeighbors z = N.outNeighbors z := by
            ext a
            simp only [mem_outNeighbors, ha', Finset.mem_insert, Finset.mem_erase, ne_eq,
              Prod.mk.injEq]
            exact ⟨fun h => by
                rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h3⟩
                · exact absurd h1 hzu
                · exact absurd h1 hzw
                · exact absurd h1 hzx
                · exact h3,
              fun h => Or.inr (Or.inr (Or.inr
                ⟨fun ⟨h1, _⟩ => hzw h1, fun ⟨h1, _⟩ => hzu h1, h⟩))⟩
          rw [outDeg, hne]; rfl
  have hleaves : N'.leaves = N.leaves := by
    ext z
    rw [mem_leaves, mem_leaves, hv', Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hz, hout⟩
      · have : N'.outDeg z = 1 := by rw [outDeg, houtx, Finset.card_singleton]
        omega
      · by_cases hzv : z = v
        · subst hzv; exact ⟨hz, by rw [outDeg, ← houtv]; exact hout⟩
        · exact ⟨hz, (hother z hz hzv).2 ▸ hout⟩
    · rintro ⟨hz, hout⟩
      by_cases hzv : z = v
      · subst hzv; exact ⟨Or.inr hz, by rw [outDeg, houtv]; exact hout⟩
      · exact ⟨Or.inr hz, (hother z hz hzv).2.trans hout⟩
  have hdag_imp : N.IsDAG → N'.IsDAG := by
    intro hD
    refine ⟨⟨x, hv' ▸ Finset.mem_insert_self _ _⟩, fun y hy => ?_⟩
    let proj : V → V := fun z => if z = x then v else z
    have harc_proj : ∀ {a b}, (a, b) ∈ N'.arcs →
        (a = x ∧ b = v) ∨ (proj a, proj b) ∈ N.arcs := by
      intro a b hab
      rw [ha'] at hab
      rcases Finset.mem_insert.mp hab with h1 | h2
      · cases h1; right; simp [proj, Ne.symm hxu, huv]
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · cases h3; right; simp [proj, Ne.symm hxw, hwv]
        · rcases Finset.mem_insert.mp h4 with h5 | h6
          · cases h5; exact Or.inl ⟨rfl, rfl⟩
          · right
            have hmem := (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2
            have ha_ne : a ≠ x := fun h => hx (h ▸ N.fst_mem_verts hmem)
            have hb_ne : b ≠ x := fun h => hx (h ▸ N.snd_mem_verts hmem)
            simp [proj, ha_ne, hb_ne, hmem]
    have hpath_proj : ∀ {a b}, Relation.TransGen N'.toDigraph.Adj a b →
        (a = x ∧ b = v) ∨ Relation.TransGen N.toDigraph.Adj (proj a) (proj b) := by
      intro a b hab
      induction hab with
      | single h =>
        rcases harc_proj h with ⟨rfl, rfl⟩ | hp
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Relation.TransGen.single hp)
      | @tail b c _ hbc ih =>
        rcases ih with ⟨rfl, rfl⟩ | htr
        · rcases harc_proj hbc with ⟨hvx, _⟩ | hp
          · exact absurd hvx.symm hxv
          · right
            have hp' : (proj a, proj c) ∈ N.arcs := by
              simp only [proj, ↓reduceIte, hxv.symm] at hp ⊢; exact hp
            exact Relation.TransGen.single hp'
        · rcases harc_proj hbc with ⟨rfl, rfl⟩ | hp
          · right; simpa [proj, hxv.symm] using htr
          · exact Or.inr (htr.tail hp)
    rcases hpath_proj hy with ⟨rfl, hEq⟩ | htr
    · exact hxv hEq
    · exact hD.acyclic (proj y) htr
  exact ⟨by rw [inDeg, hinx, Finset.card_pair huw],
    by rw [outDeg, houtx, Finset.card_singleton],
    hinv_card, by rw [outDeg, houtv]; rfl, hother, hleaves, hdag_imp⟩

/-- A single in-splitting step preserves `IsNetwork`, `leaves`, and `maxOutDeg`. -/
theorem IsInSplitStep.isNetwork {N N' : FinDigraph V} (hs : IsInSplitStep N N')
    (hN : N.IsNetwork) :
    N'.IsNetwork ∧ N'.leaves = N.leaves ∧ N'.maxOutDeg = N.maxOutDeg := by
  obtain ⟨v, u, w, x, hv, hd, huv, hwv, huw, hx, hv', ha'⟩ := hs
  have ⟨hinx, houtx, hinv, houtv, hother, hleaves, hdag_imp⟩ :=
    IsInSplitStep.preserves hv hd huv hwv huw hx hv' ha'
  have hdag := hdag_imp hN.isDAG
  have hr_ne_v : N.root hN.isRooted ≠ v := fun h => by
    have := N.inDeg_root hN.isRooted; rw [h] at this; omega
  have hroot : N'.IsRooted := by
    refine ⟨N.root hN.isRooted, ⟨hv' ▸ Finset.mem_insert_of_mem (N.root_mem_verts hN.isRooted),
      (hother _ (N.root_mem_verts hN.isRooted) hr_ne_v).1.trans (N.inDeg_root hN.isRooted)⟩, ?_⟩
    rintro r ⟨hrv, hrin⟩
    rw [hv', Finset.mem_insert] at hrv
    rcases hrv with rfl | hrN
    · omega
    · have hrin' : N.inDeg r = 0 := by
        by_cases h : r = v
        · rw [h] at hrin ⊢; omega
        · rw [(hother r hrN h).1] at hrin; exact hrin
      exact N.eq_root_of_isRoot hN.isRooted ⟨hrN, hrin'⟩
  have hreq : N'.root hroot = N.root hN.isRooted := by
    symm
    exact N'.eq_root_of_isRoot hroot ⟨hv' ▸ Finset.mem_insert_of_mem (N.root_mem_verts hN.isRooted),
      (hother _ (N.root_mem_verts hN.isRooted) hr_ne_v).1.trans (N.inDeg_root hN.isRooted)⟩
  have hNet : N'.IsNetwork := by
    refine ⟨hdag, hroot, ?_, ?_⟩
    · rw [hreq, (hother _ (N.root_mem_verts hN.isRooted) hr_ne_v).2]
      exact hN.root_outDeg
    · intro z hz hzne
      rw [hreq] at hzne
      rw [hv', Finset.mem_insert] at hz
      rcases hz with rfl | hzN
      · right; exact ⟨houtx, by omega⟩
      · by_cases hzv : z = v
        · subst hzv
          rcases hN.nonroot_deg z hzN hzne with ⟨h1, _⟩ | ⟨ho, _⟩
          · omega
          · right; exact ⟨by omega, by omega⟩
        · rw [(hother z hzN hzv).1, (hother z hzN hzv).2]
          exact hN.nonroot_deg z hzN hzne
  have hmax : N'.maxOutDeg = N.maxOutDeg := by
    apply le_antisymm
    · refine Finset.sup_le fun z hz => ?_
      rw [hv', Finset.mem_insert] at hz
      rcases hz with rfl | hzN
      · rw [houtx]
        have := hN.root_outDeg
        have := outDeg_le_maxOutDeg (N.root_mem_verts hN.isRooted)
        omega
      · by_cases hzv : z = v
        · rw [hzv, houtv]; exact outDeg_le_maxOutDeg hv
        · rw [(hother z hzN hzv).2]; exact outDeg_le_maxOutDeg hzN
    · refine Finset.sup_le fun z hz => ?_
      by_cases hzv : z = v
      · rw [hzv, ← houtv]; exact outDeg_le_maxOutDeg (hv' ▸ Finset.mem_insert_of_mem hv)
      · rw [← (hother z hz hzv).2]; exact outDeg_le_maxOutDeg (hv' ▸ Finset.mem_insert_of_mem hz)
  exact ⟨hNet, hleaves, hmax⟩

/-- A single out-splitting step preserves `IsNetwork`, `leaves`, and `maxInDeg`. -/
theorem IsOutSplitStep.isNetwork {N N' : FinDigraph V} (hs : IsOutSplitStep N N')
    (hN : N.IsNetwork) :
    N'.IsNetwork ∧ N'.leaves = N.leaves ∧ N'.maxInDeg = N.maxInDeg := by
  obtain ⟨v, u, w, x, hv, hd, hvu, hvw, huw, hx, hv', ha'⟩ := hs
  have ⟨hinx, houtx, hinv, houtv, hother, hleaves, hdag_imp⟩ :=
    IsOutSplitStep.preserves hv hd hvu hvw huw hx hv' ha'
  have hdag := hdag_imp hN.isDAG
  have hroot : N'.IsRooted := by
    refine ⟨N.root hN.isRooted, ⟨hv' ▸ Finset.mem_insert_of_mem (N.root_mem_verts hN.isRooted),
      by
        by_cases hrv : N.root hN.isRooted = v
        · rw [hrv, hinv, ← hrv]; exact N.inDeg_root hN.isRooted
        · rw [(hother _ (N.root_mem_verts hN.isRooted) hrv).1]; exact N.inDeg_root hN.isRooted⟩,
      ?_⟩
    rintro r ⟨hrv, hrin⟩
    rw [hv', Finset.mem_insert] at hrv
    rcases hrv with rfl | hrN
    · omega
    · have hrin' : N.inDeg r = 0 := by
        by_cases h : r = v
        · rw [h] at hrin ⊢; omega
        · rw [(hother r hrN h).1] at hrin; exact hrin
      exact N.eq_root_of_isRoot hN.isRooted ⟨hrN, hrin'⟩
  have hreq : N'.root hroot = N.root hN.isRooted := by
    symm
    exact N'.eq_root_of_isRoot hroot ⟨hv' ▸ Finset.mem_insert_of_mem (N.root_mem_verts hN.isRooted),
      by
        by_cases hrv : N.root hN.isRooted = v
        · rw [hrv, hinv, ← hrv]; exact N.inDeg_root hN.isRooted
        · rw [(hother _ (N.root_mem_verts hN.isRooted) hrv).1]; exact N.inDeg_root hN.isRooted⟩
  have hNet : N'.IsNetwork := by
    refine ⟨hdag, hroot, ?_, ?_⟩
    · rw [hreq]
      by_cases hrv : N.root hN.isRooted = v
      · rw [hrv]; omega
      · rw [(hother _ (N.root_mem_verts hN.isRooted) hrv).2]; exact hN.root_outDeg
    · intro z hz hzne
      rw [hreq] at hzne
      rw [hv', Finset.mem_insert] at hz
      rcases hz with rfl | hzN
      · left; exact ⟨hinx, by omega⟩
      · by_cases hzv : z = v
        · subst hzv
          rcases hN.nonroot_deg z hzN hzne with ⟨h1, _⟩ | ⟨ho, _⟩
          · left; exact ⟨by omega, by omega⟩
          · omega
        · rw [(hother z hzN hzv).1, (hother z hzN hzv).2]
          exact hN.nonroot_deg z hzN hzne
  have hmax : N'.maxInDeg = N.maxInDeg := by
    apply le_antisymm
    · refine Finset.sup_le fun z hz => ?_
      rw [hv', Finset.mem_insert] at hz
      rcases hz with rfl | hzN
      · rw [hinx]
        have hu_in : 1 ≤ N.inDeg u := by
          rw [inDeg]; exact Finset.card_pos.mpr ⟨v, mem_inNeighbors.mpr hvu⟩
        exact hu_in.trans (inDeg_le_maxInDeg (N.snd_mem_verts hvu))
      · by_cases hzv : z = v
        · rw [hzv, hinv]; exact inDeg_le_maxInDeg hv
        · rw [(hother z hzN hzv).1]; exact inDeg_le_maxInDeg hzN
    · refine Finset.sup_le fun z hz => ?_
      by_cases hzv : z = v
      · rw [hzv, ← hinv]; exact inDeg_le_maxInDeg (hv' ▸ Finset.mem_insert_of_mem hv)
      · rw [← (hother z hz hzv).1]; exact inDeg_le_maxInDeg (hv' ▸ Finset.mem_insert_of_mem hz)
  exact ⟨hNet, hleaves, hmax⟩

/-- Every binary in-resolution of a network `N` is a network with the same leaves and
`maxOutDeg`. -/
theorem IsBinaryInResolution.isNetwork {N' N : FinDigraph V} (hres : IsBinaryInResolution N' N)
    (hN : N.IsNetwork) :
    N'.IsNetwork ∧ N'.leaves = N.leaves ∧ N'.maxOutDeg = N.maxOutDeg := by
  have hsteps := hres.steps
  clear hres
  induction hsteps with
  | refl => exact ⟨hN, rfl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨h1, hL1, hm1⟩ := ih
    obtain ⟨h2, hL2, hm2⟩ := hstep.isNetwork h1
    exact ⟨h2, hL2.trans hL1, hm2.trans hm1⟩

/-- Every binary out-resolution of a network `N` is a network with the same leaves and
`maxInDeg`. -/
theorem IsBinaryOutResolution.isNetwork {N' N : FinDigraph V} (hres : IsBinaryOutResolution N' N)
    (hN : N.IsNetwork) :
    N'.IsNetwork ∧ N'.leaves = N.leaves ∧ N'.maxInDeg = N.maxInDeg := by
  have hsteps := hres.steps
  clear hres
  induction hsteps with
  | refl => exact ⟨hN, rfl, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨h1, hL1, hm1⟩ := ih
    obtain ⟨h2, hL2, hm2⟩ := hstep.isNetwork h1
    exact ⟨h2, hL2.trans hL1, hm2.trans hm1⟩

/-- Every binary resolution of a network `N` is a binary network with the same leaves. -/
theorem IsBinaryResolution.isNetwork {N' N : FinDigraph V} (hres : IsBinaryResolution N' N)
    (hN : N.IsNetwork) : N'.IsNetwork ∧ N'.IsBinary ∧ N'.leaves = N.leaves := by
  obtain ⟨M, hMin, hMout⟩ := hres
  obtain ⟨hM, hLM, _⟩ := hMin.isNetwork hN
  obtain ⟨hN', hLN', hmIn⟩ := hMout.isNetwork hM
  exact ⟨hN', ⟨hmIn ▸ hMin.maxInDeg_le, hMout.maxOutDeg_le⟩, hLN'.trans hLM⟩

/-- Every binary resolution of a phylogenetic tree `T` is a binary phylogenetic tree with the same
leaves. -/
theorem IsBinaryResolution.isTree {T' T : FinDigraph V} (hres : IsBinaryResolution T' T)
    (hT : T.IsTree) : T'.IsTree ∧ T'.IsBinary ∧ T'.leaves = T.leaves := by
  have hout := (isBinaryResolution_iff_outResolution_of_isTree hT).mp hres
  obtain ⟨hT', hL⟩ := hout.isTree hT
  have hmaxIn : T'.maxInDeg ≤ 2 := Finset.sup_le fun v hv =>
    (hT'.isOutTree.inDeg_le_one v hv).trans (by decide)
  exact ⟨hT', ⟨hmaxIn, hout.maxOutDeg_le⟩, hL⟩

/-! ### Existence of Binary In-Resolutions and Out-Resolutions -/

/-- Excess in-degree potential `∑_{v ∈ V(D)} (inDeg v - 2)`. -/
private def excessInDeg (D : FinDigraph V) : ℕ :=
  D.verts.sum fun v => D.inDeg v - 2

/-- Excess out-degree potential `∑_{v ∈ V(D)} (outDeg v - 2)`. -/
private def excessOutDeg (D : FinDigraph V) : ℕ :=
  D.verts.sum fun v => D.outDeg v - 2

/-- Every finite digraph on an infinite vertex type admits a binary in-resolution. -/
theorem exists_binaryInResolution [Infinite V] (N : FinDigraph V) :
    ∃ N' : FinDigraph V, IsBinaryInResolution N' N := by
  induction hpot : excessInDeg N using Nat.strong_induction_on generalizing N with
  | ind k ih =>
    by_cases hle : N.maxInDeg ≤ 2
    · exact ⟨N, ⟨.refl, hle⟩⟩
    · have hex : ∃ v ∈ N.verts, 3 ≤ N.inDeg v := by
        by_contra h
        push Not at h
        exact hle (Finset.sup_le fun v hv => Nat.le_of_lt_succ (h v hv))
      obtain ⟨v, hv, hd⟩ := hex
      have hgt1 : 1 < (N.inNeighbors v).card := by unfold inDeg at hd; omega
      obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hgt1
      have huv : (u, v) ∈ N.arcs := mem_inNeighbors.mp hu
      have hwv : (w, v) ∈ N.arcs := mem_inNeighbors.mp hw
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset N.verts
      let N₁ : FinDigraph V :=
        { verts := insert x N.verts
          arcs := insert (u, x) (insert (w, x) (insert (x, v)
            ((N.arcs.erase (u, v)).erase (w, v))))
          fst_mem_verts := by
            intro a b hab
            rcases Finset.mem_insert.mp hab with h1 | h2
            · cases h1; exact Finset.mem_insert_of_mem (N.fst_mem_verts huv)
            · rcases Finset.mem_insert.mp h2 with h3 | h4
              · cases h3; exact Finset.mem_insert_of_mem (N.fst_mem_verts hwv)
              · rcases Finset.mem_insert.mp h4 with h5 | h6
                · cases h5; exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem
                    (N.fst_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2)
          snd_mem_verts := by
            intro a b hab
            rcases Finset.mem_insert.mp hab with h1 | h2
            · cases h1; exact Finset.mem_insert_self _ _
            · rcases Finset.mem_insert.mp h2 with h3 | h4
              · cases h3; exact Finset.mem_insert_self _ _
              · rcases Finset.mem_insert.mp h4 with h5 | h6
                · cases h5; exact Finset.mem_insert_of_mem hv
                · exact Finset.mem_insert_of_mem
                    (N.snd_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2)
          loopless := by
            intro a b hab
            rcases Finset.mem_insert.mp hab with h1 | h2
            · cases h1; exact fun h => hx (h ▸ N.fst_mem_verts huv)
            · rcases Finset.mem_insert.mp h2 with h3 | h4
              · cases h3; exact fun h => hx (h ▸ N.fst_mem_verts hwv)
              · rcases Finset.mem_insert.mp h4 with h5 | h6
                · cases h5; exact fun h => hx (h ▸ hv)
                · exact N.loopless (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2 }
      have hstep : IsInSplitStep N N₁ := ⟨v, u, w, x, hv, hd, huv, hwv, huw, hx, rfl, rfl⟩
      have ⟨hinx, _, hinv, _, hother, _, _⟩ :=
        IsInSplitStep.preserves hv hd huv hwv huw hx (N' := N₁) rfl rfl
      have hlt : excessInDeg N₁ < k := by
        rw [← hpot, excessInDeg, excessInDeg]
        change (insert x N.verts).sum (fun z => N₁.inDeg z - 2) < _
        rw [Finset.sum_insert hx, hinx, Nat.sub_self, zero_add]
        rw [← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ (fun z => N.inDeg z - 2) hv]
        have hsum_eq : (N.verts.erase v).sum (fun z => N₁.inDeg z - 2) =
            (N.verts.erase v).sum (fun z => N.inDeg z - 2) :=
          Finset.sum_congr rfl fun z hz => by
            have ⟨hne, hzN⟩ := Finset.mem_erase.mp hz
            rw [(hother z hzN hne).1]
        rw [hsum_eq]
        omega
      obtain ⟨N', hres⟩ := ih (excessInDeg N₁) hlt N₁ rfl
      exact ⟨N', ⟨Relation.ReflTransGen.head hstep hres.steps, hres.maxInDeg_le⟩⟩

/-- Every finite digraph on an infinite vertex type admits a binary out-resolution. -/
theorem exists_binaryOutResolution [Infinite V] (N : FinDigraph V) :
    ∃ N' : FinDigraph V, IsBinaryOutResolution N' N := by
  induction hpot : excessOutDeg N using Nat.strong_induction_on generalizing N with
  | ind k ih =>
    by_cases hle : N.maxOutDeg ≤ 2
    · exact ⟨N, ⟨.refl, hle⟩⟩
    · have hex : ∃ v ∈ N.verts, 3 ≤ N.outDeg v := by
        by_contra h
        push Not at h
        exact hle (Finset.sup_le fun v hv => Nat.le_of_lt_succ (h v hv))
      obtain ⟨v, hv, hd⟩ := hex
      have hgt1 : 1 < (N.outNeighbors v).card := by unfold outDeg at hd; omega
      obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hgt1
      have hvu : (v, u) ∈ N.arcs := mem_outNeighbors.mp hu
      have hvw : (v, w) ∈ N.arcs := mem_outNeighbors.mp hw
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset N.verts
      let N₁ : FinDigraph V :=
        { verts := insert x N.verts
          arcs := insert (v, x) (insert (x, u) (insert (x, w)
            ((N.arcs.erase (v, u)).erase (v, w))))
          fst_mem_verts := by
            intro a b hab
            rcases Finset.mem_insert.mp hab with h1 | h2
            · cases h1; exact Finset.mem_insert_of_mem hv
            · rcases Finset.mem_insert.mp h2 with h3 | h4
              · cases h3; exact Finset.mem_insert_self _ _
              · rcases Finset.mem_insert.mp h4 with h5 | h6
                · cases h5; exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem
                    (N.fst_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2)
          snd_mem_verts := by
            intro a b hab
            rcases Finset.mem_insert.mp hab with h1 | h2
            · cases h1; exact Finset.mem_insert_self _ _
            · rcases Finset.mem_insert.mp h2 with h3 | h4
              · cases h3; exact Finset.mem_insert_of_mem (N.snd_mem_verts hvu)
              · rcases Finset.mem_insert.mp h4 with h5 | h6
                · cases h5; exact Finset.mem_insert_of_mem (N.snd_mem_verts hvw)
                · exact Finset.mem_insert_of_mem
                    (N.snd_mem_verts (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2)
          loopless := by
            intro a b hab
            rcases Finset.mem_insert.mp hab with h1 | h2
            · cases h1; exact fun h => hx (h ▸ hv)
            · rcases Finset.mem_insert.mp h2 with h3 | h4
              · cases h3; exact fun h => hx (h ▸ N.snd_mem_verts hvu)
              · rcases Finset.mem_insert.mp h4 with h5 | h6
                · cases h5; exact fun h => hx (h ▸ N.snd_mem_verts hvw)
                · exact N.loopless (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2 }
      have hstep : IsOutSplitStep N N₁ := ⟨v, u, w, x, hv, hd, hvu, hvw, huw, hx, rfl, rfl⟩
      have ⟨_, houtx, _, houtv, hother, _, _⟩ :=
        IsOutSplitStep.preserves hv hd hvu hvw huw hx (N' := N₁) rfl rfl
      have hlt : excessOutDeg N₁ < k := by
        rw [← hpot, excessOutDeg, excessOutDeg]
        change (insert x N.verts).sum (fun z => N₁.outDeg z - 2) < _
        rw [Finset.sum_insert hx, houtx, Nat.sub_self, zero_add]
        rw [← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ (fun z => N.outDeg z - 2) hv]
        have hsum_eq : (N.verts.erase v).sum (fun z => N₁.outDeg z - 2) =
            (N.verts.erase v).sum (fun z => N.outDeg z - 2) :=
          Finset.sum_congr rfl fun z hz => by
            have ⟨hne, hzN⟩ := Finset.mem_erase.mp hz
            rw [(hother z hzN hne).2]
        rw [hsum_eq]
        omega
      obtain ⟨N', hres⟩ := ih (excessOutDeg N₁) hlt N₁ rfl
      exact ⟨N', ⟨Relation.ReflTransGen.head hstep hres.steps, hres.maxOutDeg_le⟩⟩

/-- Every finite digraph on an infinite vertex type admits a binary resolution. -/
theorem exists_binaryResolution [Infinite V] (N : FinDigraph V) :
    ∃ N' : FinDigraph V, IsBinaryResolution N' N := by
  obtain ⟨M, hMin⟩ := exists_binaryInResolution N
  obtain ⟨N', hMout⟩ := exists_binaryOutResolution M
  exact ⟨N', M, hMin, hMout⟩

/-! ### Constructive Arc Subdivision and Lemma 10 (`lem:swin`) -/

/-- Constructive subdivision of arc `(u, v) ∈ A(D)` by a fresh vertex `x ∉ V(D)`. -/
def subdivArc (D : FinDigraph V) (u v x : V) (huv : (u, v) ∈ D.arcs) (hx : x ∉ D.verts) :
    FinDigraph V where
  verts := insert x D.verts
  arcs := insert (u, x) (insert (x, v) (D.arcs.erase (u, v)))
  fst_mem_verts hab := by
    rcases Finset.mem_insert.mp hab with h1 | h2
    · cases h1; exact Finset.mem_insert_of_mem (D.fst_mem_verts huv)
    · rcases Finset.mem_insert.mp h2 with h3 | h4
      · cases h3; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (D.fst_mem_verts (Finset.mem_erase.mp h4).2)
  snd_mem_verts hab := by
    rcases Finset.mem_insert.mp hab with h1 | h2
    · cases h1; exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp h2 with h3 | h4
      · cases h3; exact Finset.mem_insert_of_mem (D.snd_mem_verts huv)
      · exact Finset.mem_insert_of_mem (D.snd_mem_verts (Finset.mem_erase.mp h4).2)
  loopless hab := by
    rcases Finset.mem_insert.mp hab with h1 | h2
    · cases h1; exact fun h => hx (h ▸ D.fst_mem_verts huv)
    · rcases Finset.mem_insert.mp h2 with h3 | h4
      · cases h3; exact fun h => hx (h ▸ D.snd_mem_verts huv)
      · exact D.loopless (Finset.mem_erase.mp h4).2

/-- Vertex set of `subdivArc`. -/
theorem subdivArc_verts {D : FinDigraph V} {u v x : V}
    (huv : (u, v) ∈ D.arcs) (hx : x ∉ D.verts) :
    (subdivArc D u v x huv hx).verts = insert x D.verts := by rfl

/-- Arc set of `subdivArc`. -/
theorem subdivArc_arcs {D : FinDigraph V} {u v x : V}
    (huv : (u, v) ∈ D.arcs) (hx : x ∉ D.verts) :
    (subdivArc D u v x huv hx).arcs = insert (u, x) (insert (x, v) (D.arcs.erase (u, v))) := by rfl

/-- `subdivArc` satisfies `IsSubdivStep`. -/
theorem isSubdivStep_subdivArc {D : FinDigraph V} {u v x : V}
    (huv : (u, v) ∈ D.arcs) (hx : x ∉ D.verts) :
    IsSubdivStep D (subdivArc D u v x huv hx) :=
  ⟨u, v, x, huv, hx, rfl, rfl⟩

/-- `subdivArc` preserves reachability between old vertices. -/
theorem subdivArc_reaches_old_iff {D : FinDigraph V} {s v x : V}
    (hsv : (s, v) ∈ D.arcs) (hx : x ∉ D.verts) {a b : V} (ha : a ∈ D.verts) (hb : b ∈ D.verts) :
    (subdivArc D s v x hsv hx).Reaches a b ↔ D.Reaches a b := by
  let D' := subdivArc D s v x hsv hx
  have ha' : a ∈ D'.verts := Finset.mem_insert_of_mem ha
  have hb' : b ∈ D'.verts := Finset.mem_insert_of_mem hb
  have hax : a ≠ x := fun h => hx (h ▸ ha)
  have hbx : b ≠ x := fun h => hx (h ▸ hb)
  constructor
  · intro hr
    refine ⟨ha, hb, ?_⟩
    have hlift : ∀ {p q : V}, Relation.ReflTransGen D'.toDigraph.Adj p q →
        (p ≠ x ∧ q ≠ x → Relation.ReflTransGen D.toDigraph.Adj p q) ∧
        (p ≠ x ∧ q = x → Relation.ReflTransGen D.toDigraph.Adj p s) := by
      intro p q hpq
      induction hpq with
      | refl =>
        exact ⟨fun _ => .refl, fun ⟨h1, h2⟩ => absurd h2 h1⟩
      | @tail q r _ hqr ih =>
        rw [toDigraph_adj] at hqr
        change (q, r) ∈ insert (s, x) (insert (x, v) (D.arcs.erase (s, v))) at hqr
        rcases Finset.mem_insert.mp hqr with h1 | h2
        · cases h1
          have hsx : s ≠ x := fun h => hx (h ▸ D.fst_mem_verts hsv)
          exact ⟨fun ⟨_, hne⟩ => absurd rfl hne, fun ⟨hpx, _⟩ => ih.1 ⟨hpx, hsx⟩⟩
        · rcases Finset.mem_insert.mp h2 with h3 | h4
          · cases h3
            have hvx : v ≠ x := fun h => hx (h ▸ D.snd_mem_verts hsv)
            exact ⟨fun ⟨hpx, _⟩ => (ih.2 ⟨hpx, rfl⟩).tail hsv, fun ⟨_, hne⟩ => absurd hne hvx⟩
          · have hDqr : (q, r) ∈ D.arcs := (Finset.mem_erase.mp h4).2
            have hqx : q ≠ x := fun h => hx (h ▸ D.fst_mem_verts hDqr)
            have hrx : r ≠ x := fun h => hx (h ▸ D.snd_mem_verts hDqr)
            exact ⟨fun ⟨hpx, _⟩ => (ih.1 ⟨hpx, hqx⟩).tail hDqr, fun ⟨_, hne⟩ => absurd hne hrx⟩
    exact (hlift hr.path).1 ⟨hax, hbx⟩
  · intro hr
    refine ⟨ha', hb', ?_⟩
    have hdown : ∀ {p q : V}, Relation.ReflTransGen D.toDigraph.Adj p q →
        Relation.ReflTransGen D'.toDigraph.Adj p q := by
      intro p q hpq
      induction hpq with
      | refl => exact .refl
      | @tail q r _ hqr ih =>
        by_cases heq : (q, r) = (s, v)
        · cases heq
          have h1 : D'.toDigraph.Adj s x := Finset.mem_insert_self _ _
          have h2 : D'.toDigraph.Adj x v := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          exact (ih.tail h1).tail h2
        · exact ih.tail (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨heq, hqr⟩)))
    exact hdown hr.path

/-- `subdivArc` preserves strict reachability between old vertices. -/
theorem subdivArc_strictReaches_old_iff {D : FinDigraph V} {s v x : V}
    (hsv : (s, v) ∈ D.arcs) (hx : x ∉ D.verts) {a b : V} (ha : a ∈ D.verts) (hb : b ∈ D.verts) :
    (subdivArc D s v x hsv hx).StrictReaches a b ↔ D.StrictReaches a b :=
  ⟨fun ⟨hr, hne⟩ => ⟨(subdivArc_reaches_old_iff hsv hx ha hb).mp hr, hne⟩,
    fun ⟨hr, hne⟩ => ⟨(subdivArc_reaches_old_iff hsv hx ha hb).mpr hr, hne⟩⟩

/-- Reachability from the subdivision vertex `x` to an old vertex `b` in `subdivArc`. -/
theorem subdivArc_reaches_from_new_iff {D : FinDigraph V} {s v x : V}
    (hsv : (s, v) ∈ D.arcs) (hx : x ∉ D.verts) {b : V} (hb : b ∈ D.verts) :
    (subdivArc D s v x hsv hx).Reaches x b ↔ D.Reaches v b := by
  let D' := subdivArc D s v x hsv hx
  have hbx : b ≠ x := fun h => hx (h ▸ hb)
  have hxv : (x, v) ∈ D'.arcs := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  constructor
  · intro hr
    obtain ⟨c, hxc, hcb⟩ := (Relation.ReflTransGen.cases_head hr.path).resolve_left (Ne.symm hbx)
    have hcv : c = v := by
      change (x, c) ∈ insert (s, x) (insert (x, v) (D.arcs.erase (s, v))) at hxc
      rcases Finset.mem_insert.mp hxc with h1 | h2
      · cases h1; exact absurd (D.fst_mem_verts hsv) hx
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · cases h3; rfl
        · exact absurd (D.fst_mem_verts (Finset.mem_erase.mp h4).2) hx
    subst hcv
    exact (subdivArc_reaches_old_iff hsv hx (D.snd_mem_verts hsv) hb).mp
      ⟨Finset.mem_insert_of_mem (D.snd_mem_verts hsv), Finset.mem_insert_of_mem hb, hcb⟩
  · intro hr
    exact reaches_trans (reaches_of_arc hxv)
      ((subdivArc_reaches_old_iff hsv hx (D.snd_mem_verts hsv) hb).mpr hr)

/-- Reachability from an old vertex `a` to the subdivision vertex `x` in `subdivArc` of an out-tree
`Γ` equals strict reachability from `a` to `v` in `Γ`. -/
theorem subdivArc_reaches_to_new_iff {Γ : FinDigraph V} (hΓ : Γ.IsOutTree) {s v x : V}
    (hsv : (s, v) ∈ Γ.arcs) (hx : x ∉ Γ.verts) {a : V} (ha : a ∈ Γ.verts) :
    (subdivArc Γ s v x hsv hx).Reaches a x ↔ Γ.StrictReaches a v := by
  let Γ' := subdivArc Γ s v x hsv hx
  have hax : a ≠ x := fun h => hx (h ▸ ha)
  have hsx : (s, x) ∈ Γ'.arcs := Finset.mem_insert_self _ _
  have hv_ne_r : v ≠ Γ.root hΓ.isRooted := fun hr =>
    (inDeg_eq_zero_iff.mp (Γ.inDeg_root hΓ.isRooted)) s (hr ▸ hsv)
  have hpar : hΓ.parent (Γ.snd_mem_verts hsv) hv_ne_r = s :=
    (hΓ.eq_parent (Γ.snd_mem_verts hsv) hv_ne_r hsv).symm
  rw [hΓ.strictReaches_iff_reaches_parent (Γ.snd_mem_verts hsv) hv_ne_r, hpar]
  constructor
  · intro hr
    obtain ⟨c, hac, hcx⟩ := (Relation.ReflTransGen.cases_tail hr.path).resolve_left (Ne.symm hax)
    have hcs : c = s := by
      change (c, x) ∈ insert (s, x) (insert (x, v) (Γ.arcs.erase (s, v))) at hcx
      rcases Finset.mem_insert.mp hcx with h1 | h2
      · cases h1; rfl
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · cases h3; exact absurd (Γ.snd_mem_verts hsv) hx
        · exact absurd (Γ.snd_mem_verts (Finset.mem_erase.mp h4).2) hx
    subst hcs
    exact (subdivArc_reaches_old_iff hsv hx ha (Γ.fst_mem_verts hsv)).mp
      ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem (Γ.fst_mem_verts hsv), hac⟩
  · intro hr
    exact reaches_trans ((subdivArc_reaches_old_iff hsv hx ha (Γ.fst_mem_verts hsv)).mpr hr)
      (reaches_of_arc hsx)

/-- **Lemma 10 — Constructive Tree Extension Bound (`lem:swin`, `main.tex:1575-1603`)**: Given an
in-splitting step `N → N'` splitting `u, w` from `v` via `x` and any tree extension `Γ` of `N`,
subdividing `(parent_Γ(v), v)` with `x` yields a tree extension `Γ'` of `N'` with
`sw_{N'}(Γ') ≤ sw_N(Γ)`. -/
theorem isTreeExtension_inSplit_subdivArc {N N' Γ : FinDigraph V} {v u w x s : V}
    (hΓ : IsTreeExtension N Γ)
    (hv : v ∈ N.verts) (_hd : 3 ≤ N.inDeg v)
    (huv : (u, v) ∈ N.arcs) (hwv : (w, v) ∈ N.arcs) (huw : u ≠ w) (hx : x ∉ N.verts)
    (hv' : N'.verts = insert x N.verts)
    (ha' : N'.arcs = insert (u, x) (insert (w, x) (insert (x, v)
      ((N.arcs.erase (u, v)).erase (w, v)))))
    (hsv : (s, v) ∈ Γ.arcs) :
    let hxΓ : x ∉ Γ.verts := hΓ.verts_eq.symm ▸ hx
    let Γ' := subdivArc Γ s v x hsv hxΓ
    IsTreeExtension N' Γ' ∧ scanwidthOf N' Γ' ≤ scanwidthOf N Γ := by
  have hxΓ : x ∉ Γ.verts := hΓ.verts_eq.symm ▸ hx
  let Γ' := subdivArc Γ s v x hsv hxΓ
  have hstepΓ : IsSubdivStep Γ Γ' := isSubdivStep_subdivArc hsv hxΓ
  have hΓ'_ot : Γ'.IsOutTree := (hstepΓ.isOutTree hΓ.isOutTree).1
  have hΓ'_v : Γ'.verts = N'.verts := by
    change insert x Γ.verts = N'.verts
    rw [hΓ.verts_eq, hv']
  have hxv_ne : x ≠ v := fun h => hx (h ▸ hv)
  have hux_ne : u ≠ x := fun h => hx (h ▸ N.fst_mem_verts huv)
  have hwx_ne : w ≠ x := fun h => hx (h ▸ N.fst_mem_verts hwv)
  have hΓ'_te : IsTreeExtension N' Γ' := by
    refine ⟨hΓ'_ot, hΓ'_v, fun e he => ?_⟩
    rw [ha'] at he
    rcases Finset.mem_insert.mp he with rfl | h2
    · exact ⟨(subdivArc_reaches_to_new_iff hΓ.isOutTree hsv hxΓ
        (hΓ.verts_eq.symm ▸ N.fst_mem_verts huv)).mpr (hΓ.arc_strictReaches (u, v) huv), hux_ne⟩
    · rcases Finset.mem_insert.mp h2 with rfl | h4
      · exact ⟨(subdivArc_reaches_to_new_iff hΓ.isOutTree hsv hxΓ
          (hΓ.verts_eq.symm ▸ N.fst_mem_verts hwv)).mpr (hΓ.arc_strictReaches (w, v) hwv), hwx_ne⟩
      · rcases Finset.mem_insert.mp h4 with rfl | h6
        · exact strictReaches_of_arc (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · have heN : e ∈ N.arcs := (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).2
          exact (subdivArc_strictReaches_old_iff hsv hxΓ
            (hΓ.verts_eq.symm ▸ N.fst_mem_verts heN)
            (hΓ.verts_eq.symm ▸ N.snd_mem_verts heN)).mpr (hΓ.arc_strictReaches e heN)
  have huv_not_N' : (u, v) ∉ N'.arcs := by
    intro h
    rw [ha'] at h
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hxv_ne (congrArg Prod.snd h1).symm
    · rcases Finset.mem_insert.mp h2 with h3 | h4
      · exact hxv_ne (congrArg Prod.snd h3).symm
      · rcases Finset.mem_insert.mp h4 with h5 | h6
        · exact hux_ne (congrArg Prod.fst h5)
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h6).2).1 rfl
  have hwv_not_N' : (w, v) ∉ N'.arcs := by
    intro h
    rw [ha'] at h
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hxv_ne (congrArg Prod.snd h1).symm
    · rcases Finset.mem_insert.mp h2 with h3 | h4
      · exact hxv_ne (congrArg Prod.snd h3).symm
      · rcases Finset.mem_insert.mp h4 with h5 | h6
        · exact hwx_ne (congrArg Prod.fst h5)
        · exact (Finset.mem_erase.mp h6).1 rfl
  have hsw : scanwidthOf N' Γ' ≤ scanwidthOf N Γ := by
    rw [scanwidthOf_le_iff]
    intro t ht
    by_cases htx : t = x
    · subst t
      let f : V × V → V × V := fun e =>
        if e = (u, x) then (u, v) else if e = (w, x) then (w, v) else e
      have hcard : (gwSet N' Γ' x).card ≤ (gwSet N Γ v).card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro e he
          obtain ⟨heN', h1, h2⟩ := mem_gwSet.mp he
          simp only [Finset.mem_coe, mem_gwSet, f]
          rw [ha'] at heN'
          rcases Finset.mem_insert.mp heN' with rfl | h3
          · simp only [↓reduceIte]
            exact ⟨huv, hΓ.arc_strictReaches (u, v) huv, reaches_refl (hΓ.verts_eq.symm ▸ hv)⟩
          · rcases Finset.mem_insert.mp h3 with rfl | h4
            · have hne : (w, x) ≠ (u, x) := fun h => huw (congrArg Prod.fst h).symm
              simp only [hne, ↓reduceIte]
              exact ⟨hwv, hΓ.arc_strictReaches (w, v) hwv, reaches_refl (hΓ.verts_eq.symm ▸ hv)⟩
            · rcases Finset.mem_insert.mp h4 with rfl | h5
              · exact absurd rfl h1.ne
              · have heN : e ∈ N.arcs := (Finset.mem_erase.mp (Finset.mem_erase.mp h5).2).2
                have hne1 : e ≠ (u, x) := by rintro rfl; exact hx (N.snd_mem_verts heN)
                have hne2 : e ≠ (w, x) := by rintro rfl; exact hx (N.snd_mem_verts heN)
                simp only [hne1, hne2, ↓reduceIte]
                exact ⟨heN,
                  (subdivArc_reaches_to_new_iff hΓ.isOutTree hsv hxΓ
                    (hΓ.verts_eq.symm ▸ N.fst_mem_verts heN)).mp h1.reaches,
                  (subdivArc_reaches_from_new_iff hsv hxΓ
                    (hΓ.verts_eq.symm ▸ N.snd_mem_verts heN)).mp h2⟩
        · intro e₁ he₁ e₂ he₂ hfeq
          have he₁' := (mem_gwSet.mp he₁).1
          have he₂' := (mem_gwSet.mp he₂).1
          dsimp only [f] at hfeq
          by_cases h1 : e₁ = (u, x) <;> by_cases h2 : e₂ = (u, x)
          · exact h1.trans h2.symm
          · simp only [h1, h2, ↓reduceIte] at hfeq
            split_ifs at hfeq with h3
            · exact absurd (congrArg Prod.fst hfeq) huw
            · exact absurd (hfeq ▸ he₂') huv_not_N'
          · simp only [h1, h2, ↓reduceIte] at hfeq
            split_ifs at hfeq with h3
            · exact absurd (congrArg Prod.fst hfeq).symm huw
            · exact absurd (hfeq.symm ▸ he₁') huv_not_N'
          · simp only [h1, h2, ↓reduceIte] at hfeq
            by_cases h3 : e₁ = (w, x) <;> by_cases h4 : e₂ = (w, x)
            · exact h3.trans h4.symm
            · simp only [h3, h4, ↓reduceIte] at hfeq; exact absurd (hfeq ▸ he₂') hwv_not_N'
            · simp only [h3, h4, ↓reduceIte] at hfeq; exact absurd (hfeq.symm ▸ he₁') hwv_not_N'
            · simp only [h3, h4, ↓reduceIte] at hfeq; exact hfeq
      exact hcard.trans (card_gwSet_le_scanwidthOf (hΓ.verts_eq.symm ▸ hv))
    · have htΓ : t ∈ Γ.verts := (Finset.mem_insert.mp ht).resolve_left htx
      by_cases htv : t = v
      · subst t
        let f : V × V → V × V := fun e => if e = (x, v) then (u, v) else e
        have hcard : (gwSet N' Γ' v).card ≤ (gwSet N Γ v).card := by
          refine Finset.card_le_card_of_injOn f ?_ ?_
          · intro e he
            obtain ⟨heN', h1, h2⟩ := mem_gwSet.mp he
            simp only [Finset.mem_coe, mem_gwSet, f]
            rw [ha'] at heN'
            rcases Finset.mem_insert.mp heN' with rfl | h3
            · exfalso
              exact hΓ'_ot.isDAG.not_reaches_of_strictReaches
                (strictReaches_of_arc (D := Γ') (Finset.mem_insert_of_mem
                  (Finset.mem_insert_self _ _))) h2
            · rcases Finset.mem_insert.mp h3 with rfl | h4
              · exfalso
                exact hΓ'_ot.isDAG.not_reaches_of_strictReaches
                  (strictReaches_of_arc (D := Γ') (Finset.mem_insert_of_mem
                    (Finset.mem_insert_self _ _))) h2
              · rcases Finset.mem_insert.mp h4 with rfl | h5
                · simp only [↓reduceIte]
                  exact ⟨huv, hΓ.arc_strictReaches (u, v) huv, reaches_refl htΓ⟩
                · have heN : e ∈ N.arcs := (Finset.mem_erase.mp (Finset.mem_erase.mp h5).2).2
                  have hne : e ≠ (x, v) := by rintro rfl; exact hx (N.fst_mem_verts heN)
                  simp only [hne, ↓reduceIte]
                  exact ⟨heN,
                    (subdivArc_strictReaches_old_iff hsv hxΓ
                      (hΓ.verts_eq.symm ▸ N.fst_mem_verts heN) htΓ).mp h1,
                    (subdivArc_reaches_old_iff hsv hxΓ htΓ
                      (hΓ.verts_eq.symm ▸ N.snd_mem_verts heN)).mp h2⟩
          · intro e₁ he₁ e₂ he₂ hfeq
            have he₁' := (mem_gwSet.mp he₁).1
            have he₂' := (mem_gwSet.mp he₂).1
            dsimp only [f] at hfeq
            by_cases h1 : e₁ = (x, v) <;> by_cases h2 : e₂ = (x, v)
            · exact h1.trans h2.symm
            · simp only [h1, h2, ↓reduceIte] at hfeq; exact absurd (hfeq ▸ he₂') huv_not_N'
            · simp only [h1, h2, ↓reduceIte] at hfeq; exact absurd (hfeq.symm ▸ he₁') huv_not_N'
            · simp only [h1, h2, ↓reduceIte] at hfeq; exact hfeq
        exact hcard.trans (card_gwSet_le_scanwidthOf htΓ)
      · let f : V × V → V × V := fun e =>
          if e = (u, x) then (u, v) else if e = (w, x) then (w, v) else e
        have hcard : (gwSet N' Γ' t).card ≤ (gwSet N Γ t).card := by
          refine Finset.card_le_card_of_injOn f ?_ ?_
          · intro e he
            obtain ⟨heN', h1, h2⟩ := mem_gwSet.mp he
            simp only [Finset.mem_coe, mem_gwSet, f]
            rw [ha'] at heN'
            rcases Finset.mem_insert.mp heN' with rfl | h3
            · simp only [↓reduceIte]
              exact ⟨huv,
                (subdivArc_strictReaches_old_iff hsv hxΓ
                  (hΓ.verts_eq.symm ▸ N.fst_mem_verts huv) htΓ).mp h1,
                ((subdivArc_reaches_to_new_iff hΓ.isOutTree hsv hxΓ htΓ).mp h2).reaches⟩
            · rcases Finset.mem_insert.mp h3 with rfl | h4
              · have hne : (w, x) ≠ (u, x) := fun h => huw (congrArg Prod.fst h).symm
                simp only [hne, ↓reduceIte]
                exact ⟨hwv,
                  (subdivArc_strictReaches_old_iff hsv hxΓ
                    (hΓ.verts_eq.symm ▸ N.fst_mem_verts hwv) htΓ).mp h1,
                  ((subdivArc_reaches_to_new_iff hΓ.isOutTree hsv hxΓ htΓ).mp h2).reaches⟩
              · rcases Finset.mem_insert.mp h4 with rfl | h5
                · exfalso
                  have hvt : Γ.Reaches v t :=
                    (subdivArc_reaches_from_new_iff hsv hxΓ htΓ).mp h1.reaches
                  have htv_r : Γ.Reaches t v :=
                    (subdivArc_reaches_old_iff hsv hxΓ htΓ (hΓ.verts_eq.symm ▸ hv)).mp h2
                  exact htv (hΓ.isOutTree.isDAG.antisymm_reaches htv_r hvt)
                · have heN : e ∈ N.arcs := (Finset.mem_erase.mp (Finset.mem_erase.mp h5).2).2
                  have hne1 : e ≠ (u, x) := by rintro rfl; exact hx (N.snd_mem_verts heN)
                  have hne2 : e ≠ (w, x) := by rintro rfl; exact hx (N.snd_mem_verts heN)
                  simp only [hne1, hne2, ↓reduceIte]
                  exact ⟨heN,
                    (subdivArc_strictReaches_old_iff hsv hxΓ
                      (hΓ.verts_eq.symm ▸ N.fst_mem_verts heN) htΓ).mp h1,
                    (subdivArc_reaches_old_iff hsv hxΓ htΓ
                      (hΓ.verts_eq.symm ▸ N.snd_mem_verts heN)).mp h2⟩
          · intro e₁ he₁ e₂ he₂ hfeq
            have he₁' := (mem_gwSet.mp he₁).1
            have he₂' := (mem_gwSet.mp he₂).1
            dsimp only [f] at hfeq
            by_cases h1 : e₁ = (u, x) <;> by_cases h2 : e₂ = (u, x)
            · exact h1.trans h2.symm
            · simp only [h1, h2, ↓reduceIte] at hfeq
              split_ifs at hfeq with h3
              · exact absurd (congrArg Prod.fst hfeq) huw
              · exact absurd (hfeq ▸ he₂') huv_not_N'
            · simp only [h1, h2, ↓reduceIte] at hfeq
              split_ifs at hfeq with h3
              · exact absurd (congrArg Prod.fst hfeq).symm huw
              · exact absurd (hfeq.symm ▸ he₁') huv_not_N'
            · simp only [h1, h2, ↓reduceIte] at hfeq
              by_cases h3 : e₁ = (w, x) <;> by_cases h4 : e₂ = (w, x)
              · exact h3.trans h4.symm
              · simp only [h3, h4, ↓reduceIte] at hfeq; exact absurd (hfeq ▸ he₂') hwv_not_N'
              · simp only [h3, h4, ↓reduceIte] at hfeq; exact absurd (hfeq.symm ▸ he₁') hwv_not_N'
              · simp only [h3, h4, ↓reduceIte] at hfeq; exact hfeq
        exact hcard.trans (card_gwSet_le_scanwidthOf htΓ)
  exact ⟨hΓ'_te, hsw⟩

/-- Every tree extension `Γ` of `N` lifts across a single in-splitting step `N → N'` to a tree
extension `Γ'` of `N'` with `sw_{N'}(Γ') ≤ sw_N(Γ)`. -/
theorem exists_treeExtension_inSplit_le {N N' Γ : FinDigraph V}
    (hΓ : IsTreeExtension N Γ) (hs : IsInSplitStep N N') :
    ∃ Γ' : FinDigraph V, IsTreeExtension N' Γ' ∧ scanwidthOf N' Γ' ≤ scanwidthOf N Γ := by
  obtain ⟨v, u, w, x, hv, hd, huv, hwv, huw, hx, hv', ha'⟩ := hs
  have hvΓ : v ∈ Γ.verts := hΓ.verts_eq.symm ▸ hv
  have hv_ne_r : v ≠ Γ.root hΓ.isOutTree.isRooted := fun hr => by
    have hst := hΓ.arc_strictReaches (u, v) huv
    rw [hr] at hst
    exact hΓ.isOutTree.isDAG.not_reaches_of_strictReaches hst
      (hΓ.isOutTree.isDAG.root_reaches hΓ.isOutTree.isRooted hst.reaches.src_mem)
  have hsv : (hΓ.isOutTree.parent hvΓ hv_ne_r, v) ∈ Γ.arcs :=
    hΓ.isOutTree.parent_arc hvΓ hv_ne_r
  have h := isTreeExtension_inSplit_subdivArc hΓ hv hd huv hwv huw hx hv' ha' hsv
  exact ⟨_, h.1, h.2⟩

/-- Lifting a tree extension across any sequence of in-splitting steps preserves `sw ≤`. -/
theorem exists_treeExtension_inSplits_le {N N' Γ : FinDigraph V}
    (hΓ : IsTreeExtension N Γ) (hsteps : Relation.ReflTransGen IsInSplitStep N N') :
    ∃ Γ' : FinDigraph V, IsTreeExtension N' Γ' ∧ scanwidthOf N' Γ' ≤ scanwidthOf N Γ := by
  induction hsteps with
  | refl => exact ⟨Γ, hΓ, le_rfl⟩
  | tail _ hstep ih =>
    obtain ⟨Γ₁, hΓ₁, hle₁⟩ := ih
    obtain ⟨Γ₂, hΓ₂, hle₂⟩ := exists_treeExtension_inSplit_le hΓ₁ hstep
    exact ⟨Γ₂, hΓ₂, hle₂.trans hle₁⟩

/-- **Lemma 10 (`lem:swin`, `main.tex:1070-1073`)**: If `N'` arises from a network `N` through
in-splitting, then `sw(N') ≤ sw(N)`. -/
theorem scanwidth_le_of_inSplits {N N' : FinDigraph V} (hN : N.IsNetwork)
    (hsteps : Relation.ReflTransGen IsInSplitStep N N') :
    scanwidth N' ≤ scanwidth N := by
  obtain ⟨Γ, hΓ, hsw⟩ := exists_treeExtension_scanwidth (hN.isDAG.exists_isTreeExtension)
  obtain ⟨Γ', hΓ', hle⟩ := exists_treeExtension_inSplits_le hΓ hsteps
  exact (scanwidth_le_scanwidthOf hΓ').trans (hle.trans hsw.le)

/-- Corollary of Lemma 10: every binary in-resolution `N'` of a network `N` satisfies
`sw(N') ≤ sw(N)`. -/
theorem scanwidth_le_of_binaryInResolution {N N' : FinDigraph V} (hN : N.IsNetwork)
    (hres : IsBinaryInResolution N' N) :
    scanwidth N' ≤ scanwidth N :=
  scanwidth_le_of_inSplits hN hres.steps

end Papers.arxiv_2511_20771
