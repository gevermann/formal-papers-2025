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

public import Papers.arxiv_2511_20771.StretchEmbedLift

import Mathlib.Tactic.Linarith

/-!
# Forward Direction of Single-Vertex Lemma 11 (`→`)

Proves `exists_outSplitsAt_firmlyDisplays_of_stretchStep`: if the single-vertex stretch `N'`
(`hs : StretchStep N N'`) firmly displays a tree `T`, then there is a sequence of out-splits at
`hs.v` producing `M` with `M.outDeg hs.v = 2` that firmly displays `T`.

This formalizes Steps 1–7 of Lemma 11 (`lem:strfdiffoutfd`, `main.tex:1443-1473`) for one
stretched vertex: suppressing `(1, 1)` gadget vertices, normalizing the top gadget bifurcation onto
`hs.v`, and extending the extracted partial binary tree to all children of `hs.v`.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

variable {V : Type*} [DecidableEq V]

/-! ### Auxiliary Out-Tree Operations -/

/-- Attach a fresh leaf `c ∉ B.verts` as a child of `u ∈ B.verts`. -/
private def addLeaf (B : FinDigraph V) (u c : V) (hu : u ∈ B.verts) (hc : c ∉ B.verts) :
    FinDigraph V where
  verts := insert c B.verts
  arcs := insert (u, c) B.arcs
  fst_mem_verts h := by
    rcases Finset.mem_insert.mp h with h1 | h2
    · cases h1; exact Finset.mem_insert_of_mem hu
    · exact Finset.mem_insert_of_mem (B.fst_mem_verts h2)
  snd_mem_verts h := by
    rcases Finset.mem_insert.mp h with h1 | h2
    · cases h1; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (B.snd_mem_verts h2)
  loopless h := by
    rcases Finset.mem_insert.mp h with h1 | h2
    · cases h1; exact fun h' => hc (h' ▸ hu)
    · exact B.loopless h2

private theorem addLeaf_props {B : FinDigraph V} {u c : V} (hB : B.IsOutTree)
    (hu : u ∈ B.verts) (hc : c ∉ B.verts) (hu_nl : u ∉ B.leaves) :
    let B' := addLeaf B u c hu hc
    B'.IsOutTree ∧
    (∀ hR : B'.IsRooted, B'.root hR = B.root hB.isRooted) ∧
    B'.outDeg u = B.outDeg u + 1 ∧
    B'.outDeg c = 0 ∧
    (∀ x ∈ B.verts, x ≠ u → B'.outDeg x = B.outDeg x) ∧
    B'.leaves = insert c B.leaves := by
  intro B'
  have huc : u ≠ c := fun h => hc (h ▸ hu)
  have hB'_in : ∀ z ∈ B'.verts, B'.inNeighbors z = if z = c then {u} else B.inNeighbors z := by
    intro z _
    ext a
    simp only [B', addLeaf, mem_inNeighbors, Finset.mem_insert, Prod.mk.injEq]
    split_ifs with hzc
    · subst z; simp only [Finset.mem_singleton]
      exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => absurd (B.snd_mem_verts h2) hc),
        fun h => Or.inl ⟨h, trivial⟩⟩
    · simp only [mem_inNeighbors]
      exact ⟨fun h => h.elim (fun h1 => absurd h1.2 hzc) id, Or.inr⟩
  have hB'_out : ∀ z ∈ B'.verts,
      B'.outNeighbors z = if z = u then insert c (B.outNeighbors u) else B.outNeighbors z := by
    intro z _
    ext b
    simp only [B', addLeaf, mem_outNeighbors, Finset.mem_insert, Prod.mk.injEq]
    split_ifs with hzu
    · subst z; simp only [Finset.mem_insert, mem_outNeighbors]
      exact ⟨fun h => h.elim (fun h1 => Or.inl h1.2) Or.inr,
        fun h => h.elim (fun h1 => Or.inl ⟨trivial, h1⟩) Or.inr⟩
    · simp only [mem_outNeighbors]
      exact ⟨fun h => h.elim (fun h1 => absurd h1.1 hzu) id, Or.inr⟩
  have hB'_dag : B'.IsDAG := by
    refine ⟨⟨c, Finset.mem_insert_self _ _⟩, fun x hx => ?_⟩
    have htr : ∀ {a b}, Relation.TransGen B'.toDigraph.Adj a b →
        b ≠ c → Relation.TransGen B.toDigraph.Adj a b := by
      intro a b hab
      induction hab with
      | single h =>
        intro hbc
        have h' : _ ∈ insert (u, c) B.arcs := h
        rcases Finset.mem_insert.mp h' with h1 | h2
        · exact absurd (congrArg Prod.snd h1) hbc
        · exact Relation.TransGen.single h2
      | @tail y z _ h2 ih =>
        intro hzc
        have h2' : (y, z) ∈ insert (u, c) B.arcs := h2
        have h2B : (y, z) ∈ B.arcs := by
          rcases Finset.mem_insert.mp h2' with hEq | hB2
          · exact absurd (congrArg Prod.snd hEq) hzc
          · exact hB2
        have hyc : y ≠ c := fun h => hc (h ▸ B.fst_mem_verts h2B)
        exact (ih hyc).tail h2B
    by_cases hxc : x = c
    · subst x
      obtain ⟨y, hcy, _⟩ := Relation.TransGen.head'_iff.mp hx
      have hcy' : (c, y) ∈ insert (u, c) B.arcs := hcy
      rcases Finset.mem_insert.mp hcy' with h1 | h2
      · exact huc (congrArg Prod.fst h1).symm
      · exact hc (B.fst_mem_verts h2)
    · exact hB.isDAG.acyclic x (htr hx hxc)
  have hB'_root : B'.IsRooted := by
    refine ⟨B.root hB.isRooted, ⟨Finset.mem_insert_of_mem (B.root_mem_verts hB.isRooted), ?_⟩, ?_⟩
    · have hrc : B.root hB.isRooted ≠ c := fun h => hc (h ▸ B.root_mem_verts hB.isRooted)
      rw [inDeg, hB'_in _ (Finset.mem_insert_of_mem (B.root_mem_verts hB.isRooted))]
      simp only [hrc, ↓reduceIte]
      exact B.inDeg_root hB.isRooted
    · rintro r ⟨hr, hrin⟩
      rcases Finset.mem_insert.mp hr with rfl | hrB
      · rw [inDeg, hB'_in r (Finset.mem_insert_self _ _)] at hrin
        simp only [↓reduceIte, Finset.card_singleton] at hrin; omega
      · have hrc : r ≠ c := fun h => hc (h ▸ hrB)
        rw [inDeg, hB'_in r (Finset.mem_insert_of_mem hrB)] at hrin
        simp only [hrc, ↓reduceIte] at hrin
        exact B.eq_root_of_isRoot hB.isRooted ⟨hrB, hrin⟩
  have hB'_ot : B'.IsOutTree := by
    refine ⟨hB'_dag, hB'_root, fun z hz => ?_⟩
    rw [inDeg, hB'_in z hz]
    split_ifs with hzc
    · simp
    · exact hB.inDeg_le_one z ((Finset.mem_insert.mp hz).resolve_left hzc)
  have hroot_eq : ∀ hR : B'.IsRooted, B'.root hR = B.root hB.isRooted := fun hR => by
    have hrc : B.root hB.isRooted ≠ c := fun h => hc (h ▸ B.root_mem_verts hB.isRooted)
    refine (B'.eq_root_of_isRoot hR
      ⟨Finset.mem_insert_of_mem (B.root_mem_verts hB.isRooted), ?_⟩).symm
    rw [inDeg, hB'_in _ (Finset.mem_insert_of_mem (B.root_mem_verts hB.isRooted))]
    simp only [hrc, ↓reduceIte]; exact B.inDeg_root hB.isRooted
  have hc_not_out : c ∉ B.outNeighbors u := fun h => hc (B.snd_mem_verts (mem_outNeighbors.mp h))
  have hou : B'.outDeg u = B.outDeg u + 1 := by
    rw [outDeg, hB'_out u (Finset.mem_insert_of_mem hu)]
    simp only [↓reduceIte, Finset.card_insert_of_notMem hc_not_out]; rfl
  have hoc : B'.outDeg c = 0 := by
    rw [outDeg, hB'_out c (Finset.mem_insert_self _ _)]
    simp only [huc.symm, ↓reduceIte, Finset.card_eq_zero]
    ext b; simp only [mem_outNeighbors, Finset.notMem_empty, iff_false]
    exact fun h => hc (B.fst_mem_verts h)
  have hoother : ∀ x ∈ B.verts, x ≠ u → B'.outDeg x = B.outDeg x := fun x hx hxu => by
    rw [outDeg, hB'_out x (Finset.mem_insert_of_mem hx)]
    simp only [hxu, ↓reduceIte]; rfl
  have hL : B'.leaves = insert c B.leaves := by
    ext z
    simp only [mem_leaves, B', addLeaf, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hzB, hz0⟩
      · exact Or.inl rfl
      · by_cases hzu : z = u
        · subst hzu; change B'.outDeg z = 0 at hz0; rw [hou] at hz0; omega
        · change B'.outDeg z = 0 at hz0; rw [hoother z hzB hzu] at hz0; exact Or.inr ⟨hzB, hz0⟩
    · rintro (rfl | ⟨hzB, hz0⟩)
      · exact ⟨Or.inl rfl, hoc⟩
      · have hzu : z ≠ u := fun h => hu_nl (h ▸ mem_leaves.mpr ⟨hzB, hz0⟩)
        exact ⟨Or.inr hzB, by change B'.outDeg z = 0; rw [hoother z hzB hzu]; exact hz0⟩
  exact ⟨hB'_ot, hroot_eq, hou, hoc, hoother, hL⟩

/-- Build a full binary out-tree rooted at `v` with leaf set `L` (`2 ≤ L.card`, `v ∉ L`) whose
internal vertices other than `v` avoid a forbidden finset `F`. -/
private theorem exists_binaryTree_on_leaves [Infinite V] (v : V) (L F : Finset V)
    (hvL : v ∉ L) (hL : 2 ≤ L.card) :
    ∃ (B : FinDigraph V) (hB : B.IsOutTree),
      B.root hB.isRooted = v ∧
      B.leaves = L ∧
      (∀ x ∈ B.verts, x ∉ B.leaves → B.outDeg x = 2) ∧
      (∀ x ∈ B.verts, x ≠ v → x ∉ L → x ∉ F) := by
  induction hk : L.card using Nat.strong_induction_on generalizing L F with
  | ind k ih =>
    obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
    obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hc₁]; omega : 0 < (L.erase c₁).card)
    obtain ⟨hc₂₁, hc₂L⟩ := Finset.mem_erase.mp hc₂
    by_cases hcard2 : L.card = 2
    · have hL_eq : L = {c₁, c₂} := by
        have hsub : ({c₁, c₂} : Finset V) ⊆ L := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
          · exact hc₁
          · exact (Finset.mem_singleton.mp h) ▸ hc₂L
        exact (Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair hc₂₁.symm, hcard2])).symm
      have hvc₁ : v ≠ c₁ := fun h => hvL (h ▸ hc₁)
      have hvc₂ : v ≠ c₂ := fun h => hvL (h ▸ hc₂L)
      let B : FinDigraph V :=
        { verts := {v, c₁, c₂}
          arcs := {(v, c₁), (v, c₂)}
          fst_mem_verts h := by
            rcases Finset.mem_insert.mp h with h1 | h2
            · cases h1; exact Finset.mem_insert_self _ _
            · cases Finset.mem_singleton.mp h2; exact Finset.mem_insert_self _ _
          snd_mem_verts h := by
            rcases Finset.mem_insert.mp h with h1 | h2
            · cases h1; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · cases Finset.mem_singleton.mp h2
              exact Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          loopless h := by
            rcases Finset.mem_insert.mp h with h1 | h2
            · cases h1; exact hvc₁
            · cases Finset.mem_singleton.mp h2; exact hvc₂ }
      have hB_dag : B.IsDAG := by
        refine ⟨⟨v, Finset.mem_insert_self _ _⟩, fun x hx => ?_⟩
        obtain ⟨y, hxy, hyx⟩ := Relation.TransGen.head'_iff.mp hx
        have hy_in : y = c₁ ∨ y = c₂ := by
          rcases Finset.mem_insert.mp hxy with h1 | h2
          · exact Or.inl (congrArg Prod.snd h1)
          · exact Or.inr (congrArg Prod.snd (Finset.mem_singleton.mp h2))
        have hx_v : x = v := by
          rcases Finset.mem_insert.mp hxy with h1 | h2
          · exact congrArg Prod.fst h1
          · exact congrArg Prod.fst (Finset.mem_singleton.mp h2)
        subst hx_v
        cases hyx using Relation.ReflTransGen.head_induction_on with
        | refl => rcases hy_in with rfl | rfl <;> [exact hvc₁ rfl; exact hvc₂ rfl]
        | head hyz _ _ =>
          rcases Finset.mem_insert.mp hyz with h1 | h2
          · rcases hy_in with rfl | rfl <;> [exact hvc₁ (congrArg Prod.fst h1).symm;
              exact hvc₂ (congrArg Prod.fst h1).symm]
          · have h3 := Finset.mem_singleton.mp h2
            rcases hy_in with rfl | rfl <;> [exact hvc₁ (congrArg Prod.fst h3).symm;
              exact hvc₂ (congrArg Prod.fst h3).symm]
      have hB_in : ∀ z ∈ B.verts, B.inNeighbors z = if z = v then ∅ else {v} := by
        intro z hz; ext a
        simp only [B, mem_inNeighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        split_ifs with hzv
        · subst hzv
          simp only [Finset.notMem_empty, iff_false, not_or, not_and]
          exact ⟨fun _ => hvc₁, fun _ => hvc₂⟩
        · rcases Finset.mem_insert.mp hz with h | h
          · exact absurd h hzv
          · rcases Finset.mem_insert.mp h with rfl | h2
            · simp only [Finset.mem_singleton, and_true, hc₂₁.symm, and_false, or_false]
            · rw [Finset.mem_singleton.mp h2]
              simp only [Finset.mem_singleton, and_true, hc₂₁, and_false, false_or]
      have hB_root : B.IsRooted := by
        refine ⟨v, ⟨Finset.mem_insert_self _ _, by
            rw [inDeg, hB_in v (Finset.mem_insert_self _ _)]; simp⟩, fun r ⟨hr, hrin⟩ => ?_⟩
        by_contra hrv
        rw [inDeg, hB_in r hr] at hrin; simp only [hrv, ↓reduceIte, Finset.card_singleton] at hrin
        omega
      have hB_r : B.root hB_root = v :=
        (B.eq_root_of_isRoot hB_root ⟨Finset.mem_insert_self _ _, by
          rw [inDeg, hB_in v (Finset.mem_insert_self _ _)]; simp⟩).symm
      have hB_ot : B.IsOutTree :=
        ⟨hB_dag, hB_root, fun z hz => by rw [inDeg, hB_in z hz]; split_ifs <;> simp⟩
      have hB_outv : B.outNeighbors v = {c₁, c₂} := by
        ext z; simp [B, mem_outNeighbors]
      have hB_degv : B.outDeg v = 2 := by rw [outDeg, hB_outv, Finset.card_pair hc₂₁.symm]
      have hB_degc : ∀ c, c ≠ v → B.outDeg c = 0 := fun c hcv => by
        rw [outDeg_eq_zero_iff]; intro w hw
        rcases Finset.mem_insert.mp hw with h1 | h2
        · exact hcv (congrArg Prod.fst h1)
        · exact hcv (congrArg Prod.fst (Finset.mem_singleton.mp h2))
      have hB_L : B.leaves = L := by
        rw [hL_eq]; ext z
        simp only [mem_leaves, B, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hz0⟩
          · rw [hB_degv] at hz0; omega
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hB_degc _ hvc₁.symm⟩
          · exact ⟨Or.inr (Or.inr rfl), hB_degc _ hvc₂.symm⟩
      refine ⟨B, hB_ot, hB_r, hB_L, ?_, ?_⟩
      · intro x hx hxnl
        rcases Finset.mem_insert.mp hx with rfl | h1
        · exact hB_degv
        · exact absurd (hB_L.symm ▸ hL_eq.symm ▸ h1) hxnl
      · intro x hx hxv hxnotL
        exact absurd (hL_eq.symm ▸ (Finset.mem_insert.mp hx).resolve_left hxv) hxnotL
    · -- `L.card ≥ 3`: build `B₁` on `L.erase c₁`, subdivide `(v, a)`, attach `c₁`.
      have hL1_card : (L.erase c₁).card < k := by
        rw [Finset.card_erase_of_mem hc₁]; omega
      have hL1_ge2 : 2 ≤ (L.erase c₁).card := by
        rw [Finset.card_erase_of_mem hc₁]; omega
      have hvL1 : v ∉ L.erase c₁ := fun h => hvL (Finset.mem_of_mem_erase h)
      obtain ⟨B₁, hB₁, hB₁r, hB₁L, hB₁bin, hB₁fresh⟩ :=
        ih _ hL1_card (L.erase c₁) (insert c₁ F) hvL1 hL1_ge2 rfl
      have hvB₁ : v ∈ B₁.verts := hB₁r ▸ B₁.root_mem_verts hB₁.isRooted
      have hv_nl : v ∉ B₁.leaves := fun h => hvL1 (hB₁L ▸ h)
      have hv_deg : B₁.outDeg v = 2 := hB₁bin v hvB₁ hv_nl
      obtain ⟨a, hva⟩ := Finset.card_pos.mp (by rw [← outDeg, hv_deg]; omega :
        0 < (B₁.outNeighbors v).card)
      have hva_arc : (v, a) ∈ B₁.arcs := mem_outNeighbors.mp hva
      obtain ⟨z, hz_all⟩ := Infinite.exists_notMem_finset (B₁.verts ∪ insert v (insert c₁ F))
      have hzB₁ : z ∉ B₁.verts := fun h => hz_all (Finset.mem_union_left _ h)
      have hzF : z ∉ F := fun h =>
        hz_all (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
      have hzc₁ : z ≠ c₁ := fun h =>
        hz_all (Finset.mem_union_right _
          (Finset.mem_insert_of_mem (h ▸ Finset.mem_insert_self _ _)))
      let B₂ := subdivArc B₁ v a z hva_arc hzB₁
      have hstep : IsSubdivStep B₁ B₂ := isSubdivStep_subdivArc hva_arc hzB₁
      have hB₂v : B₂.verts = insert z B₁.verts := subdivArc_verts hva_arc hzB₁
      have hB₂a : B₂.arcs = insert (v, z) (insert (z, a) (B₁.arcs.erase (v, a))) :=
        subdivArc_arcs hva_arc hzB₁
      have ⟨hB₂_ot, hB₂L, hB₂r⟩ :=
        IsSubdivisionOf.isOutTree (Relation.ReflTransGen.single hstep) hB₁
      have ⟨_, houtz, hdegB₁, _⟩ := IsSubdivStep.degrees hva_arc hzB₁ hB₂v hB₂a
      have hc₁_notB₁ : c₁ ∉ B₁.verts := fun h => by
        have hne1 : c₁ ≠ v := fun h1 => hvL (h1 ▸ hc₁)
        exact hB₁fresh c₁ h hne1 (Finset.notMem_erase c₁ L) (Finset.mem_insert_self _ _)
      have hc₁_notB₂ : c₁ ∉ B₂.verts := fun h => by
        rcases Finset.mem_insert.mp (hB₂v ▸ h) with h1 | h2
        · exact hzc₁ h1.symm
        · exact hc₁_notB₁ h2
      have hzB₂ : z ∈ B₂.verts := hB₂v ▸ Finset.mem_insert_self _ _
      have hz_nl : z ∉ B₂.leaves := fun h => by
        have := (mem_leaves.mp h).2; omega
      let B₃ := addLeaf B₂ z c₁ hzB₂ hc₁_notB₂
      obtain ⟨hB₃_ot, hB₃r, hB₃degz, _, hB₃other, hB₃L⟩ := addLeaf_props hB₂_ot hzB₂ hc₁_notB₂ hz_nl
      refine ⟨B₃, hB₃_ot,
        (hB₃r hB₃_ot.isRooted).trans ((hB₂r hB₂_ot.isRooted).1.trans hB₁r), ?_, ?_, ?_⟩
      · rw [hB₃L, hB₂L, hB₁L, Finset.insert_erase hc₁]
      · intro x hx hxnl
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact absurd (hB₃L.symm ▸ Finset.mem_insert_self _ _) hxnl
        · rcases Finset.mem_insert.mp (hB₂v ▸ hx2) with rfl | hx1
          · rw [hB₃degz, houtz]
          · have hxz : x ≠ z := fun h => hzB₁ (h ▸ hx1)
            rw [hB₃other x hx2 hxz, (hdegB₁ x hx1).2]
            exact hB₁bin x hx1 fun hL1 =>
              hxnl (hB₃L.symm ▸ Finset.mem_insert_of_mem (hB₂L.symm ▸ hL1))
      · intro x hx hxv hxnotL
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact absurd hc₁ hxnotL
        · rcases Finset.mem_insert.mp (hB₂v ▸ hx2) with rfl | hx1
          · exact hzF
          · intro hxF
            exact hB₁fresh x hx1 hxv (fun h => hxnotL (Finset.mem_of_mem_erase h))
              (Finset.mem_insert_of_mem hxF)

/-- Rename a single non-leaf vertex `a ∈ D.verts` to a fresh vertex `b ∉ D.verts`, obtaining a
leaf-respecting isomorphic digraph. -/
private theorem exists_renameVert {D : FinDigraph V} {a b : V}
    (ha : a ∈ D.verts) (ha_nl : a ∉ D.leaves) (hb : b ∉ D.verts) :
    let φ : V → V := fun x => if x = a then b else x
    ∃ D' : FinDigraph V,
      D'.verts = insert b (D.verts.erase a) ∧
      D'.arcs = D.arcs.image (fun e => (φ e.1, φ e.2)) ∧
      IsLeafRespectingIso D D' φ := by
  intro φ
  have hφ_inj : Set.InjOn φ (D.verts : Set V) := by
    intro x hx y hy hEq
    by_cases hxa : x = a <;> by_cases hya : y = a
    · exact hxa.trans hya.symm
    · simp only [φ, hxa, hya, ↓reduceIte] at hEq
      exact absurd (hEq ▸ hy) hb
    · simp only [φ, hxa, hya, ↓reduceIte] at hEq
      exact absurd (hEq.symm ▸ hx) hb
    · simpa [φ, hxa, hya] using hEq
  have hv_img : D.verts.image φ = insert b (D.verts.erase a) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxa : x = a
      · exact Or.inl (by simp [φ, hxa])
      · exact Or.inr ⟨by simp [φ, hxa], by simpa [φ, hxa] using hx⟩
    · rintro (rfl | ⟨hza, hz⟩)
      · exact ⟨a, ha, by simp [φ]⟩
      · exact ⟨z, hz, by simp [φ, hza]⟩
  let D' : FinDigraph V :=
    { verts := insert b (D.verts.erase a)
      arcs := D.arcs.image fun e => (φ e.1, φ e.2)
      fst_mem_verts h := by
        obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        rw [← hv_img]; exact Finset.mem_image_of_mem φ (D.fst_mem_verts he)
      snd_mem_verts h := by
        obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        rw [← hv_img]; exact Finset.mem_image_of_mem φ (D.snd_mem_verts he)
      loopless h := by
        obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        intro hloop
        exact D.loopless he (hφ_inj (D.fst_mem_verts he) (D.snd_mem_verts he) hloop) }
  have hmap_arc : ∀ u ∈ D.verts, ∀ w ∈ D.verts, (φ u, φ w) ∈ D'.arcs ↔ (u, w) ∈ D.arcs := by
    intro u hu w hw
    simp only [D', Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨e, he, h1, h2⟩
      have hu' : e.1 = u := hφ_inj (D.fst_mem_verts he) hu h1
      have hw' : e.2 = w := hφ_inj (D.snd_mem_verts he) hw h2
      rwa [← hu', ← hw']
    · intro h; exact ⟨(u, w), h, rfl, rfl⟩
  have hleaf : ∀ ℓ ∈ D.leaves, φ ℓ = ℓ := fun ℓ hℓ => by
    have hne : ℓ ≠ a := fun h => ha_nl (h ▸ hℓ)
    simp [φ, hne]
  have hL_eq : D.leaves = D'.leaves := by
    ext x
    simp only [mem_leaves, outDeg_eq_zero_iff]
    constructor
    · rintro ⟨hx, hno⟩
      have hφx : φ x = x := hleaf x (mem_leaves.mpr ⟨hx, outDeg_eq_zero_iff.mpr hno⟩)
      refine ⟨?_, fun w hw => ?_⟩
      · change x ∈ insert b (D.verts.erase a)
        rw [← hv_img, ← hφx]; exact Finset.mem_image_of_mem φ hx
      · obtain ⟨e, he, hEq⟩ := Finset.mem_image.mp hw
        have he1 : e.1 = x :=
          hφ_inj (D.fst_mem_verts he) hx ((congrArg Prod.fst hEq).trans hφx.symm)
        exact hno e.2 (he1 ▸ he)
    · rintro ⟨hx, hno⟩
      have hx' : x ∈ D.verts.image φ := by
        change x ∈ insert b (D.verts.erase a) at hx; rwa [hv_img]
      obtain ⟨u, hu, hφu⟩ := Finset.mem_image.mp hx'
      have huL : u ∈ D.leaves := mem_leaves.mpr ⟨hu, outDeg_eq_zero_iff.mpr fun w huw =>
        hno (φ w) (hφu ▸ (hmap_arc u hu w (D.snd_mem_verts huw)).mpr huw)⟩
      have hu_eq : u = x := (hleaf u huL).symm.trans hφu
      exact ⟨hu_eq ▸ hu, outDeg_eq_zero_iff.mp (mem_leaves.mp (hu_eq ▸ huL)).2⟩
  refine ⟨D', rfl, rfl,
    { leaves_eq := hL_eq
      mapsTo x hx := by change φ x ∈ insert b (D.verts.erase a); rw [← hv_img]
                        exact Finset.mem_image_of_mem φ hx
      injOn := hφ_inj
      surjOn y hy := by
        have hy' : y ∈ D.verts.image φ := by
          have : y ∈ insert b (D.verts.erase a) := hy; rwa [hv_img]
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'
        exact ⟨x, hx, rfl⟩
      map_arc_iff := hmap_arc
      leaf_id := hleaf }⟩

/-- Any sequence of `IsOutSplitStepAt v` preserves `leaves`. -/
private theorem outSplitsAt_leaves {v : V} {A B : FinDigraph V}
    (hsteps : Relation.ReflTransGen (IsOutSplitStepAt v) A B) : B.leaves = A.leaves := by
  induction hsteps with
  | refl => rfl
  | tail _ hst ih =>
    obtain ⟨u, w, x, hv', hd', hvu, hvw, huw, hx', hvv', haa'⟩ := hst
    exact (IsOutSplitStep.preserves hv' hd' hvu hvw huw hx' hvv' haa').2.2.2.2.2.1.trans ih

/-- Extend a partial binary tree `B` rooted at `v` (with `B.leaves ⊆ N.outNeighbors v`) to a full
binary tree on all of `N.outNeighbors v`, subdividing `D` and `T'` as needed so `FirmlyDisplays`
holds in the resulting single-vertex out-resolution `M` with `M.outDeg v = 2`. -/
private theorem extend_starTree_to_full [Infinite V] {N T : FinDigraph V} {v : V}
    (hv : v ∈ N.verts) (hv_not_Cv : v ∉ N.outNeighbors v)
    (k : ℕ) (B T' D : FinDigraph V) (ι : V → V) (hB : B.IsOutTree)
    (hBr : B.root hB.isRooted = v)
    (hBL_sub : B.leaves ⊆ N.outNeighbors v)
    (hC_leaves : ∀ x ∈ B.verts, x ∈ N.outNeighbors v → x ∈ B.leaves)
    (hdegv : (B.outDeg v = 1 ∧ B.leaves.card < (N.outNeighbors v).card) ∨ B.outDeg v = 2)
    (hBint : ∀ x ∈ B.verts, x ≠ v → x ∉ B.leaves → B.outDeg x = 2)
    (hBfresh : ∀ x ∈ B.verts, x ≠ v → x ∉ N.outNeighbors v → x ∉ N.verts)
    (hsub : IsSubdivisionOf T' T)
    (hι : IsLeafRespectingIso T' D ι)
    (hDsub : D.IsSubdigraph (replaceStar N v B))
    (hDL : D.leaves ⊆ N.leaves)
    (hcard : (N.outNeighbors v \ B.leaves).card = k) :
    ∃ M : FinDigraph V,
      Relation.ReflTransGen (IsOutSplitStepAt v) N M ∧
      M.outDeg v = 2 ∧ FirmlyDisplays M T := by
  induction k generalizing B T' D ι with
  | zero =>
    have hBL_eq : B.leaves = N.outNeighbors v :=
      Finset.Subset.antisymm hBL_sub
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))
    have hv2 : B.outDeg v = 2 := by
      rcases hdegv with ⟨_, hlt⟩ | h2
      · rw [hBL_eq] at hlt; omega
      · exact h2
    have hsteps := outSplitsAt_replaceStar hv hB hBr hBL_eq (by omega) hBint hBfresh
    have hM_outv : (replaceStar N v B).outDeg v = 2 := by
      have hout : (replaceStar N v B).outNeighbors v = B.outNeighbors v := by
        ext z
        simp only [mem_outNeighbors, replaceStar_arcs, Finset.mem_union, Finset.mem_sdiff,
          mem_outArcs]
        exact ⟨fun h => h.resolve_left fun h1 => h1.2 ⟨h1.1, trivial⟩, Or.inr⟩
      rw [outDeg, hout, ← outDeg, hv2]
    have hM_L : (replaceStar N v B).leaves = N.leaves := outSplitsAt_leaves hsteps
    exact ⟨replaceStar N v B, hsteps, hM_outv,
      ⟨T', D, ι, hsub, ⟨hDsub, hM_L.symm ▸ hDL⟩, hι⟩⟩
  | succ k' ih =>
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (N.outNeighbors v \ B.leaves).card)
    obtain ⟨hcC, hc_notL⟩ := Finset.mem_sdiff.mp hc
    have hc_notB : c ∉ B.verts := fun hcB => hc_notL (hC_leaves c hcB hcC)
    have hvB : v ∈ B.verts := hBr ▸ B.root_mem_verts hB.isRooted
    have hv_nl : v ∉ B.leaves := fun h => hv_not_Cv (hBL_sub h)
    have hcard_ins : (N.outNeighbors v \ insert c B.leaves).card = k' := by
      have hEq : N.outNeighbors v \ insert c B.leaves = (N.outNeighbors v \ B.leaves).erase c := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [hEq, Finset.card_erase_of_mem hc, hcard]; omega
    rcases hdegv with ⟨hv1, _⟩ | hv2
    · -- Sub-step 1 (`B.outDeg v = 1`): add leaf `c` directly under `v`.
      let B₁ := addLeaf B v c hvB hc_notB
      obtain ⟨hB₁_ot, hB₁r, hB₁v, _, hB₁other, hB₁L⟩ := addLeaf_props hB hvB hc_notB hv_nl
      refine ih B₁ T' D ι hB₁_ot ((hB₁r hB₁_ot.isRooted).trans hBr) ?_ ?_ ?_ ?_ ?_
        hsub hι ?_ hDL (hB₁L.symm ▸ hcard_ins)
      · rw [hB₁L]; exact Finset.insert_subset_iff.mpr ⟨hcC, hBL_sub⟩
      · intro x hx hxC
        rw [hB₁L]
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hC_leaves x hxB hxC)
      · exact Or.inr (by rw [hB₁v, hv1])
      · intro x hx hxv hxnl
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact absurd (hB₁L.symm ▸ Finset.mem_insert_self _ _) hxnl
        · rw [hB₁other x hxB hxv]
          exact hBint x hxB hxv fun hL => hxnl (hB₁L.symm ▸ Finset.mem_insert_of_mem hL)
      · intro x hx hxv hxnotC
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact absurd hcC hxnotC
        · exact hBfresh x hxB hxv hxnotC
      · refine ⟨hDsub.verts_subset.trans fun x hx => ?_,
          hDsub.arcs_subset.trans fun e he => ?_⟩
        · rcases Finset.mem_union.mp hx with h1 | h2
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2)
        · rcases Finset.mem_union.mp he with h1 | h2
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2)
    · -- Sub-step 2 (`B.outDeg v = 2`): subdivide `(v, a)` with fresh `z` and attach `c` to `z`.
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [← outDeg, hv2]; omega :
        0 < (B.outNeighbors v).card)
      have hva : (v, a) ∈ B.arcs := mem_outNeighbors.mp ha
      obtain ⟨z, hz_all⟩ := Infinite.exists_notMem_finset (N.verts ∪ B.verts)
      have hzN : z ∉ N.verts := fun h => hz_all (Finset.mem_union_left _ h)
      have hzB : z ∉ B.verts := fun h => hz_all (Finset.mem_union_right _ h)
      have hzc : z ≠ c := fun h => hzN (h ▸ N.snd_mem_verts (mem_outNeighbors.mp hcC))
      let B₁ := subdivArc B v a z hva hzB
      have hstepB : IsSubdivStep B B₁ := isSubdivStep_subdivArc hva hzB
      have hB₁v : B₁.verts = insert z B.verts := subdivArc_verts hva hzB
      have hB₁a : B₁.arcs = insert (v, z) (insert (z, a) (B.arcs.erase (v, a))) :=
        subdivArc_arcs hva hzB
      have ⟨hB₁_ot, hB₁L, hB₁r⟩ :=
        IsSubdivisionOf.isOutTree (Relation.ReflTransGen.single hstepB) hB
      have ⟨_, houtz, hdegB, _⟩ := IsSubdivStep.degrees hva hzB hB₁v hB₁a
      have hzB₁ : z ∈ B₁.verts := hB₁v ▸ Finset.mem_insert_self _ _
      have hc_notB₁ : c ∉ B₁.verts := fun h => by
        rcases Finset.mem_insert.mp (hB₁v ▸ h) with h1 | h2
        · exact hzc h1.symm
        · exact hc_notB h2
      have hz_nl : z ∉ B₁.leaves := fun h => by have := (mem_leaves.mp h).2; omega
      let B₂ := addLeaf B₁ z c hzB₁ hc_notB₁
      obtain ⟨hB₂_ot, hB₂r, hB₂degz, _, hB₂other, hB₂L⟩ :=
        addLeaf_props hB₁_ot hzB₁ hc_notB₁ hz_nl
      have hB₂_root : B₂.root hB₂_ot.isRooted = v :=
        (hB₂r hB₂_ot.isRooted).trans ((hB₁r hB₁_ot.isRooted).1.trans hBr)
      have hB₂L_eq : B₂.leaves = insert c B.leaves := by rw [hB₂L, hB₁L]
      have hB₂L_sub : B₂.leaves ⊆ N.outNeighbors v := by
        rw [hB₂L_eq]; exact Finset.insert_subset_iff.mpr ⟨hcC, hBL_sub⟩
      have hB₂_C_leaves : ∀ x ∈ B₂.verts, x ∈ N.outNeighbors v → x ∈ B₂.leaves := by
        intro x hx hxC
        rw [hB₂L_eq]
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp (hB₁v ▸ hx1) with rfl | hxB
          · exact absurd (N.snd_mem_verts (mem_outNeighbors.mp hxC)) hzN
          · exact Finset.mem_insert_of_mem (hC_leaves x hxB hxC)
      have hB₂_degv : B₂.outDeg v = 2 := by
        have hv_nez : v ≠ z := fun h => hzB (h ▸ hvB)
        rw [hB₂other v (hB₁v ▸ Finset.mem_insert_of_mem hvB) hv_nez, (hdegB v hvB).2, hv2]
      have hB₂_int : ∀ x ∈ B₂.verts, x ≠ v → x ∉ B₂.leaves → B₂.outDeg x = 2 := by
        intro x hx hxv hxnl
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact absurd (hB₂L_eq.symm ▸ Finset.mem_insert_self _ _) hxnl
        · rcases Finset.mem_insert.mp (hB₁v ▸ hx1) with rfl | hxB
          · rw [hB₂degz, houtz]
          · have hxz : x ≠ z := fun h => hzB (h ▸ hxB)
            rw [hB₂other x hx1 hxz, (hdegB x hxB).2]
            exact hBint x hxB hxv fun hL => hxnl (hB₂L_eq.symm ▸ Finset.mem_insert_of_mem hL)
      have hB₂_fresh : ∀ x ∈ B₂.verts, x ≠ v → x ∉ N.outNeighbors v → x ∉ N.verts := by
        intro x hx hxv hxnotC
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact absurd hcC hxnotC
        · rcases Finset.mem_insert.mp (hB₁v ▸ hx1) with rfl | hxB
          · exact hzN
          · exact hBfresh x hxB hxv hxnotC
      by_cases hvaD : (v, a) ∈ D.arcs
      · have hzD : z ∉ D.verts := fun h => hz_all (hDsub.verts_subset h)
        let D' := subdivArc D v a z hvaD hzD
        have hstepD : IsSubdivStep D D' := isSubdivStep_subdivArc hvaD hzD
        have hD'v : D'.verts = insert z D.verts := subdivArc_verts hvaD hzD
        have hD'a : D'.arcs = insert (v, z) (insert (z, a) (D.arcs.erase (v, a))) :=
          subdivArc_arcs hvaD hzD
        have hD'L : D'.leaves = D.leaves := (IsSubdivStep.degrees hvaD hzD hD'v hD'a).2.2.2
        obtain ⟨T'', ι', hstepT, hι', _⟩ := hι.pullback_subdivStep hstepD
        have hD'_sub : D'.IsSubdigraph (replaceStar N v B₂) := by
          refine ⟨fun x hx => ?_, fun e he => ?_⟩
          · rcases Finset.mem_insert.mp (hD'v ▸ hx) with rfl | hxD
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hzB₁)
            · rcases Finset.mem_union.mp (hDsub.verts_subset hxD) with hN1 | hB1
              · exact Finset.mem_union_left _ hN1
              · exact Finset.mem_union_right _
                  (Finset.mem_insert_of_mem (hB₁v ▸ Finset.mem_insert_of_mem hB1))
          · rw [hD'a] at he
            rcases Finset.mem_insert.mp he with rfl | h2
            · exact Finset.mem_union_right _
                (Finset.mem_insert_of_mem (hB₁a ▸ Finset.mem_insert_self _ _))
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact Finset.mem_union_right _
                  (Finset.mem_insert_of_mem (hB₁a ▸ Finset.mem_insert_of_mem
                    (Finset.mem_insert_self _ _)))
              · obtain ⟨hne, heD⟩ := Finset.mem_erase.mp h3
                rcases Finset.mem_union.mp (hDsub.arcs_subset heD) with hN1 | hB1
                · exact Finset.mem_union_left _ hN1
                · exact Finset.mem_union_right _
                    (Finset.mem_insert_of_mem (hB₁a ▸ Finset.mem_insert_of_mem
                      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hB1⟩))))
        exact ih B₂ T'' D' ι' hB₂_ot hB₂_root hB₂L_sub hB₂_C_leaves (Or.inr hB₂_degv)
          hB₂_int hB₂_fresh (hsub.tail hstepT) hι' hD'_sub (hD'L ▸ hDL)
          (hB₂L_eq.symm ▸ hcard_ins)
      · have hD_sub₂ : D.IsSubdigraph (replaceStar N v B₂) := by
          refine ⟨hDsub.verts_subset.trans fun x hx => ?_, fun e he => ?_⟩
          · rcases Finset.mem_union.mp hx with hN1 | hB1
            · exact Finset.mem_union_left _ hN1
            · exact Finset.mem_union_right _
                (Finset.mem_insert_of_mem (hB₁v ▸ Finset.mem_insert_of_mem hB1))
          · rcases Finset.mem_union.mp (hDsub.arcs_subset he) with hN1 | hB1
            · exact Finset.mem_union_left _ hN1
            · have hne : e ≠ (v, a) := fun h => hvaD (h ▸ he)
              exact Finset.mem_union_right _
                (Finset.mem_insert_of_mem (hB₁a ▸ Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hB1⟩))))
        exact ih B₂ T' D ι hB₂_ot hB₂_root hB₂L_sub hB₂_C_leaves (Or.inr hB₂_degv)
          hB₂_int hB₂_fresh hsub hι hD_sub₂ hDL (hB₂L_eq.symm ▸ hcard_ins)

/-! ### Forward Direction of Single-Vertex Lemma 11 (`→`) -/

/-- **Single-Vertex Lemma 11 (`→` direction)**: If the single-vertex stretch `N'`
(`hs : StretchStep N N'`) firmly displays a tree `T`, then there is a sequence of out-splits at
`hs.v` producing `M` with `M.outDeg hs.v = 2` that firmly displays `T`. -/
theorem exists_outSplitsAt_firmlyDisplays_of_stretchStep [Infinite V] {N N' T : FinDigraph V}
    (hN : N.IsNetwork) (hs : StretchStep N N') (hT : T.IsTree)
    (hfd : FirmlyDisplays N' T) :
    ∃ M : FinDigraph V,
      Relation.ReflTransGen (IsOutSplitStepAt hs.v) N M ∧
      M.outDeg hs.v = 2 ∧ FirmlyDisplays M T := by
  set G_v : Finset V := ((gadgetVertList hs.d).map hs.alloc).toFinset
  set C_v : Finset V := N.outNeighbors hs.v
  have hP'v : N'.verts = N.verts ∪ G_v := by
    have h := congrArg FinDigraph.verts hs.eq; rwa [stretchVertexWith_verts] at h
  have hP'a : N'.arcs = (N.arcs \ N.outArcs hs.v) ∪
      stretchGadgetArcs hs.v hs.hd hs.child hs.alloc := by
    have h := congrArg FinDigraph.arcs hs.eq; rwa [stretchVertexWith_arcs] at h
  have hpres := hs.preserves
  have hGv_disj : ∀ g ∈ G_v, g ∉ N.verts := by
    intro g hg
    simp only [G_v, List.mem_toFinset, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    exact hs.alloc_fresh g' ((mem_gadgetVertList_iff hs.hd).mp hg')
  have hCv_card : C_v.card = hs.d := by
    have hEq : C_v = Finset.univ.image hs.child := by ext z; simp [C_v, hs.child_range]
    rw [hEq, Finset.card_image_of_injective _ hs.child_inj, Finset.card_fin]
  have hv_not_Cv : hs.v ∉ C_v := fun h => N.loopless (mem_outNeighbors.mp h) rfl
  have hCv_sub : C_v ⊆ N.verts := fun c hc => N.snd_mem_verts (mem_outNeighbors.mp hc)
  have hv_not_NL : hs.v ∉ N.leaves := fun h => by
    have h0 := (mem_leaves.mp h).2; change C_v.card = 0 at h0; have := hs.hd; omega
  have hT_no11 : ∀ z ∈ T.verts, ¬(T.inDeg z = 1 ∧ T.outDeg z = 1) := by
    intro z hz ⟨hin, hout⟩
    by_cases hzr : z = T.root hT.isOutTree.isRooted
    · rw [hzr] at hin; have := T.inDeg_root hT.isOutTree.isRooted; omega
    · rcases hT.isNetwork.nonroot_deg z hz hzr with ⟨_, hne⟩ | ⟨_, hne⟩ <;> omega
  have hsub_deg : ∀ {A B : FinDigraph V}, IsSubdivisionOf B A →
      ∀ z ∈ A.verts, B.inDeg z = A.inDeg z ∧ B.outDeg z = A.outDeg z := by
    intro A B h
    induction h with
    | refl => intro _ _; exact ⟨rfl, rfl⟩
    | @tail C₁ C₂ h1 hstep ih =>
      intro z hz
      obtain ⟨a, b, c, hab, hc, hvc, hac⟩ := hstep
      have hsub_v : ∀ {P Q : FinDigraph V}, IsSubdivisionOf Q P → P.verts ⊆ Q.verts := by
        intro P Q hp
        induction hp with
        | refl => exact Finset.Subset.refl _
        | tail _ hs' ih' =>
          obtain ⟨_, _, _, _, _, hqv, _⟩ := hs'
          exact ih'.trans fun x hx => hqv ▸ Finset.mem_insert_of_mem hx
      have hd := (IsSubdivStep.degrees hab hc hvc hac).2.2.1 z (hsub_v h1 hz)
      exact ⟨hd.1.trans (ih z hz).1, hd.2.trans (ih z hz).2⟩
  -- Closed invariant for `D` during gadget suppression and root/vertex normalization.
  let Inv (D : FinDigraph V) : Prop :=
    D.verts ⊆ N.verts ∪ G_v ∧
    D.leaves ⊆ N.leaves ∧
    (∀ e ∈ D.arcs, e.1 ∈ N.verts → e.1 ≠ hs.v → e ∈ N.arcs \ N.outArcs hs.v) ∧
    (∀ e ∈ D.arcs, e.1 ∈ insert hs.v G_v → e.2 ∈ G_v ∪ C_v) ∧
    (∀ x ∈ insert hs.v G_v, D.outDeg x ≤ 2)
  -- Under `Inv D`, no vertex in `G_v ∪ C_v` can reach `hs.v` in `D`.
  have hno_reach_v : ∀ {D : FinDigraph V}, Inv D → ∀ {x y : V},
      x ∈ G_v ∪ C_v → D.Reaches x y →
      y ≠ hs.v ∧ (y ∈ N.verts → ∃ c ∈ C_v, N.Reaches c y) := by
    intro D hInv x y hx hreach
    obtain ⟨hDv, _, hN_arc, hG_arc, _⟩ := hInv
    have haux : ∀ {a b}, Relation.ReflTransGen D.toDigraph.Adj a b →
        a ∈ G_v ∪ C_v → b ≠ hs.v ∧ (b ∈ N.verts → ∃ c ∈ C_v, N.Reaches c b) := by
      intro a b hab
      induction hab with
      | refl =>
        intro ha
        rcases Finset.mem_union.mp ha with haG | haC
        · exact ⟨fun h => hGv_disj a haG (h ▸ hs.hv), fun h => absurd h (hGv_disj a haG)⟩
        · exact ⟨fun h => hv_not_Cv (h ▸ haC), fun _ => ⟨a, haC, reaches_refl (hCv_sub haC)⟩⟩
      | @tail u w _ huw ih =>
        intro ha
        obtain ⟨hune, hu_reach⟩ := ih ha
        have hu_mem := D.fst_mem_verts huw
        rcases Finset.mem_union.mp (hDv hu_mem) with huN | huG
        · have huwN : (u, w) ∈ N.arcs := (Finset.mem_sdiff.mp (hN_arc (u, w) huw huN hune)).1
          obtain ⟨c, hc, hcu⟩ := hu_reach huN
          have hcw : N.Reaches c w := reaches_trans hcu (reaches_of_arc huwN)
          refine ⟨fun hwv => ?_, fun _ => ⟨c, hc, hcw⟩⟩
          have hvc : (hs.v, c) ∈ N.arcs := mem_outNeighbors.mp hc
          exact hN.isDAG.acyclic hs.v (Relation.TransGen.head' hvc (hwv ▸ hcw.path))
        · have hwGC : w ∈ G_v ∪ C_v := hG_arc (u, w) huw (Finset.mem_insert_of_mem huG)
          rcases Finset.mem_union.mp hwGC with hwG | hwC
          · exact ⟨fun h => hGv_disj w hwG (h ▸ hs.hv), fun h => absurd h (hGv_disj w hwG)⟩
          · exact ⟨fun h => hv_not_Cv (h ▸ hwC), fun _ => ⟨w, hwC, reaches_refl (hCv_sub hwC)⟩⟩
    exact haux hreach.path hx
  -- Initial `Inv D₀` from `hfd : FirmlyDisplays N' T`.
  obtain ⟨T₀', D₀, ι₀, hsub₀, hlm₀, hι₀⟩ := hfd
  have hInv₀ : Inv D₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hlm₀.isSubdigraph.verts_subset.trans (by rw [hP'v])
    · rw [← hpres.2.2.2.2.1]; exact hlm₀.leaves_subset
    · intro e he he1N he1v
      have heN' : e ∈ N'.arcs := hlm₀.isSubdigraph.arcs_subset he
      rw [hP'a, Finset.mem_union] at heN'
      rcases heN' with h1 | h2
      · exact h1
      · rw [mem_stretchGadgetArcs_iff] at h2
        obtain ⟨s, _, hsval, _, hEq⟩ := h2
        rcases s with ⟨⟩ | g
        · exact absurd (congrArg Prod.fst hEq) he1v
        · have h1 : e.1 = hs.alloc g := congrArg Prod.fst hEq
          exact absurd (h1 ▸ he1N) (hs.alloc_fresh g hsval)
    · intro e he he1
      have heN' : e ∈ N'.arcs := hlm₀.isSubdigraph.arcs_subset he
      rw [hP'a, Finset.mem_union] at heN'
      rcases heN' with h1 | h2
      · obtain ⟨heN, hnotv⟩ := Finset.mem_sdiff.mp h1
        rcases Finset.mem_insert.mp he1 with hEq | hG
        · exact absurd (mem_outArcs.mpr ⟨heN, hEq⟩) hnotv
        · exact absurd (N.fst_mem_verts heN) (hGv_disj e.1 hG)
      · rw [mem_stretchGadgetArcs_iff] at h2
        obtain ⟨s, t, hsval, htval, hEq⟩ := h2
        have htv : IsValidTgt hs.d t := stretchSucc_valid hs.hd hsval htval
        rcases t with g | m
        · have h2' : e.2 = hs.alloc g := congrArg Prod.snd hEq
          rw [h2']
          have hgmem : hs.alloc g ∈ G_v :=
            List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨g, (mem_gadgetVertList_iff hs.hd).mpr htv, rfl⟩)
          exact Finset.mem_union_left _ hgmem
        · have h2' : e.2 = hs.child m := congrArg Prod.snd hEq
          rw [h2']
          exact Finset.mem_union_right _ ((hs.child_range (hs.child m)).mpr ⟨m, rfl⟩)
    · intro x hx
      have hle : D₀.outDeg x ≤ N'.outDeg x := Finset.card_le_card fun z hz =>
        mem_outNeighbors.mpr (hlm₀.isSubdigraph.arcs_subset (mem_outNeighbors.mp hz))
      rcases Finset.mem_insert.mp hx with rfl | hxG
      · rw [hpres.1] at hle; exact hle
      · simp only [G_v, List.mem_toFinset, List.mem_map] at hxG
        obtain ⟨g, hg, rfl⟩ := hxG
        rcases hpres.2.2.2.1 g ((mem_gadgetVertList_iff hs.hd).mp hg) with ⟨_, ho⟩ | ⟨_, ho⟩ <;>
          omega
  -- Step 1: Suppress all `(1, 1)` vertices of `D` in `G_v` while preserving `Inv D`.
  have hsup_loop : ∀ (k : ℕ) (T' D : FinDigraph V) (ι : V → V),
      IsSubdivisionOf T' T → IsLeafRespectingIso T' D ι → Inv D →
      (D.verts ∩ G_v).card = k →
      ∃ (T₁' D₁ : FinDigraph V) (ι₁ : V → V),
        IsSubdivisionOf T₁' T ∧ IsLeafRespectingIso T₁' D₁ ι₁ ∧ Inv D₁ ∧
        ∀ g ∈ D₁.verts ∩ G_v, ¬(D₁.inDeg g = 1 ∧ D₁.outDeg g = 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro T' D ι hsub hι hInv hcard
      by_cases hex : ∃ g ∈ D.verts ∩ G_v, D.inDeg g = 1 ∧ D.outDeg g = 1
      · obtain ⟨g, hg_int, hing, houtg⟩ := hex
        obtain ⟨hgD, hgG⟩ := Finset.mem_inter.mp hg_int
        have hT'_ot : T'.IsOutTree := (hsub.isOutTree hT.isOutTree).1
        have hD_ot : D.IsOutTree := hι.isOutTree hT'_ot
        obtain ⟨D_sup, hsupD, hD_sup_v⟩ := exists_suppress_of_deg_one_one hD_ot hgD hing houtg
        have hDv_ins : D.verts = insert g D_sup.verts := by rw [hD_sup_v, Finset.insert_erase hgD]
        have hg_not_sup : g ∉ D_sup.verts := hD_sup_v ▸ Finset.notMem_erase g D.verts
        obtain ⟨T'', z, hzT', hιz, hsupT, hT'v, hzT'', hι'⟩ :=
          hι.pullback_suppress hT'_ot hgD hsupD hDv_ins hg_not_sup
        have hz_not_T : z ∉ T.verts := fun hzT => by
          have ⟨hi, ho⟩ := hsub_deg hsub z hzT
          have hinz : T'.inDeg z = 1 := by rw [← hι.inDeg_eq hzT', hιz, hing]
          have houtz : T'.outDeg z = 1 := by rw [← hι.outDeg_eq hzT', hιz, houtg]
          exact hT_no11 z hzT ⟨hi.symm.trans hinz, ho.symm.trans houtz⟩
        have hsub'' : IsSubdivisionOf T'' T :=
          hsub.suppress_subdiv_vert hT.isOutTree hz_not_T hsupT hT'v hzT''
        obtain ⟨p, q, g', hpq, hg', hDv', hDa'⟩ := hsupD
        have hg'_eq : g' = g := by
          have hm : g' ∈ insert g D_sup.verts := hDv_ins ▸ hDv' ▸ Finset.mem_insert_self _ _
          exact (Finset.mem_insert.mp hm).resolve_right hg'
        subst g'
        have ⟨_, _, hdegD, hLD⟩ := IsSubdivStep.degrees hpq hg' hDv' hDa'
        have hpg : (p, g) ∈ D.arcs := hDa' ▸ Finset.mem_insert_self _ _
        have hgq : (g, q) ∈ D.arcs := hDa' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hp_in_vG : p ∈ insert hs.v G_v := by
          rcases Finset.mem_union.mp (hInv.1 (D.fst_mem_verts hpg)) with hpN | hpG
          · by_cases hpv : p = hs.v
            · exact hpv ▸ Finset.mem_insert_self _ _
            · exact absurd (N.snd_mem_verts (Finset.mem_sdiff.mp
                (hInv.2.2.1 (p, g) hpg hpN hpv)).1) (hGv_disj g hgG)
          · exact Finset.mem_insert_of_mem hpG
        have hq_in_GC : q ∈ G_v ∪ C_v := hInv.2.2.2.1 (g, q) hgq (Finset.mem_insert_of_mem hgG)
        have hInv_sup : Inv D_sup := by
          refine ⟨fun x hx => hInv.1 (hDv' ▸ Finset.mem_insert_of_mem hx),
            hLD ▸ hInv.2.1, ?_, ?_, ?_⟩
          · intro e he he1N he1v
            have he_ne_pq : e ≠ (p, q) := fun hEq => by
              have h1 : e.1 = p := congrArg Prod.fst hEq
              rcases Finset.mem_insert.mp (h1 ▸ hp_in_vG) with h | hG
              · exact he1v h
              · exact hGv_disj e.1 hG he1N
            have heD : e ∈ D.arcs := hDa' ▸ Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he_ne_pq, he⟩))
            exact hInv.2.2.1 e heD he1N he1v
          · intro e he he1
            by_cases he_pq : e = (p, q)
            · rw [he_pq]; exact hq_in_GC
            · have heD : e ∈ D.arcs := hDa' ▸ Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he_pq, he⟩))
              exact hInv.2.2.2.1 e heD he1
          · intro x hx
            by_cases hxD : x ∈ D_sup.verts
            · rw [← (hdegD x hxD).2]; exact hInv.2.2.2.2 x hx
            · have : D_sup.outDeg x = 0 :=
                outDeg_eq_zero_iff.mpr fun w hw => hxD (D_sup.fst_mem_verts hw)
              omega
        have hlt : (D_sup.verts ∩ G_v).card < k := by
          have hEq : D_sup.verts ∩ G_v = (D.verts ∩ G_v).erase g := by
            rw [hD_sup_v]; ext z; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
          have hpos : 0 < (D.verts ∩ G_v).card := Finset.card_pos.mpr ⟨g, hg_int⟩
          rw [hEq, Finset.card_erase_of_mem hg_int]; omega
        exact ih _ hlt T'' D_sup ι hsub'' hι' hInv_sup rfl
      · push Not at hex
        exact ⟨T', D, ι, hsub, hι, hInv, fun g hg ⟨h1, h2⟩ => hex g hg h1 h2⟩
  obtain ⟨T₁', D₁, ι₁, hsub₁, hι₁, hInv₁, hno11_G⟩ := hsup_loop _ T₀' D₀ ι₀ hsub₀ hι₀ hInv₀ rfl
  -- Every vertex in `D₁.verts ∩ G_v` has `D₁.outDeg g = 2`!
  have hD₁_ot : D₁.IsOutTree := hι₁.isOutTree (hsub₁.isOutTree hT.isOutTree).1
  have hroot_deg2 : ∀ {T' D : FinDigraph V} {ι : V → V},
      IsSubdivisionOf T' T → IsLeafRespectingIso T' D ι →
      ∀ (hD : D.IsOutTree), 2 ≤ D.outDeg (D.root hD.isRooted) := by
    intro T' D ι hsub hι hD
    have hT'_ot := (hsub.isOutTree hT.isOutTree).1
    have hT'_r : T'.root hT'_ot.isRooted = T.root hT.isOutTree.isRooted :=
      ((hsub.isOutTree hT.isOutTree).2.2 hT'_ot.isRooted).1
    have hDr : ι (T'.root hT'_ot.isRooted) = D.root hD.isRooted := by
      refine D.eq_root_of_isRoot hD.isRooted
        ⟨hι.mapsTo _ (T'.root_mem_verts hT'_ot.isRooted), ?_⟩
      rw [hι.inDeg_eq (T'.root_mem_verts hT'_ot.isRooted)]
      exact T'.inDeg_root hT'_ot.isRooted
    rw [← hDr, hι.outDeg_eq (T'.root_mem_verts hT'_ot.isRooted), hT'_r,
      (hsub_deg hsub _ (T.root_mem_verts hT.isOutTree.isRooted)).2]
    exact hT.isNetwork.root_outDeg
  have hG_deg2 : ∀ g ∈ D₁.verts ∩ G_v, D₁.outDeg g = 2 := by
    intro g hg_int
    obtain ⟨hgD, hgG⟩ := Finset.mem_inter.mp hg_int
    have hle := hInv₁.2.2.2.2 g (Finset.mem_insert_of_mem hgG)
    have hg_nl : g ∉ D₁.leaves := fun h => hGv_disj g hgG (mem_leaves.mp (hInv₁.2.1 h)).1
    have hpos : 0 < D₁.outDeg g := by
      by_contra h0; exact hg_nl (mem_leaves.mpr ⟨hgD, by omega⟩)
    by_cases hgr : g = D₁.root hD₁_ot.isRooted
    · have h2 := hroot_deg2 hsub₁ hι₁ hD₁_ot; rw [← hgr] at h2; omega
    · have hin1 : D₁.inDeg g = 1 := by
        have hle1 := hD₁_ot.inDeg_le_one g hgD
        have hne0 : D₁.inDeg g ≠ 0 :=
          fun h0 => hgr (D₁.eq_root_of_isRoot hD₁_ot.isRooted ⟨hgD, h0⟩)
        omega
      have hne1 : D₁.outDeg g ≠ 1 := fun ho => hno11_G g hg_int ⟨hin1, ho⟩
      omega
  -- Case 0: `D₁.verts ∩ insert hs.v G_v = ∅`.
  by_cases hS_empty : D₁.verts ∩ insert hs.v G_v = ∅
  · obtain ⟨B, hB, hBr, hBL, hBbin, hBfresh⟩ :=
      exists_binaryTree_on_leaves hs.v C_v N.verts hv_not_Cv
        (by rw [hCv_card]; have := hs.hd; omega)
    have hsteps := outSplitsAt_replaceStar hs.hv hB hBr hBL
      (by rw [hBbin hs.v (hBr ▸ B.root_mem_verts hB.isRooted) (fun h => hv_not_Cv (hBL ▸ h))])
      (fun x hx _ => hBbin x hx) hBfresh
    have hM_outv : (replaceStar N hs.v B).outDeg hs.v = 2 := by
      have hout : (replaceStar N hs.v B).outNeighbors hs.v = B.outNeighbors hs.v := by
        ext z
        simp only [mem_outNeighbors, replaceStar_arcs, Finset.mem_union, Finset.mem_sdiff,
          mem_outArcs]
        exact ⟨fun h => h.resolve_left fun h1 => h1.2 ⟨h1.1, trivial⟩, Or.inr⟩
      rw [outDeg, hout, ← outDeg]
      exact hBbin hs.v (hBr ▸ B.root_mem_verts hB.isRooted) (fun h => hv_not_Cv (hBL ▸ h))
    have hM_L : (replaceStar N hs.v B).leaves = N.leaves := outSplitsAt_leaves hsteps
    have hlm_M : D₁.IsLeafMonotoneSubdigraph (replaceStar N hs.v B) := by
      refine ⟨⟨fun x hx => Finset.mem_union_left _ ?_, fun e he => Finset.mem_union_left _ ?_⟩,
        hM_L.symm ▸ hInv₁.2.1⟩
      · rcases Finset.mem_union.mp (hInv₁.1 hx) with hN1 | hG1
        · exact hN1
        · exact absurd (Finset.mem_inter.mpr ⟨hx, Finset.mem_insert_of_mem hG1⟩)
            (hS_empty.symm ▸ Finset.notMem_empty x)
      · have he1D := D₁.fst_mem_verts he
        have he1not : e.1 ∉ insert hs.v G_v := fun h =>
          (hS_empty.symm ▸ Finset.notMem_empty e.1) (Finset.mem_inter.mpr ⟨he1D, h⟩)
        have he1N : e.1 ∈ N.verts :=
          (Finset.mem_union.mp (hInv₁.1 he1D)).resolve_right fun h =>
            he1not (Finset.mem_insert_of_mem h)
        exact hInv₁.2.2.1 e he he1N fun h => he1not (h ▸ Finset.mem_insert_self _ _)
    exact ⟨replaceStar N hs.v B, hsteps, hM_outv, ⟨T₁', D₁, ι₁, hsub₁, hlm_M, hι₁⟩⟩
  · -- Nonempty gadget intersection: normalize so `hs.v ∈ D₂.verts`, `Inv D₂`, all `G_v` vertices
    -- have `outDeg = 2`, and either `D₂.outDeg hs.v = 2` or `(D₂.outDeg hs.v = 1 ∧ D₂ ∩ G_v = ∅)`.
    have hnorm : ∃ (T₂' D₂ : FinDigraph V) (ι₂ : V → V),
        IsSubdivisionOf T₂' T ∧ IsLeafRespectingIso T₂' D₂ ι₂ ∧ Inv D₂ ∧
        hs.v ∈ D₂.verts ∧
        (∀ g ∈ D₂.verts ∩ G_v, D₂.outDeg g = 2) ∧
        (D₂.outDeg hs.v = 2 ∨ (D₂.outDeg hs.v = 1 ∧ D₂.verts ∩ G_v = ∅)) := by
      by_cases hvD₁ : hs.v ∈ D₁.verts
      · have hv_nl : hs.v ∉ D₁.leaves := fun h => hv_not_NL (hInv₁.2.1 h)
        have hv_pos : 0 < D₁.outDeg hs.v := by
          by_contra h0; exact hv_nl (mem_leaves.mpr ⟨hvD₁, by omega⟩)
        have hv_le2 : D₁.outDeg hs.v ≤ 2 := hInv₁.2.2.2.2 hs.v (Finset.mem_insert_self _ _)
        by_cases hv2 : D₁.outDeg hs.v = 2
        · exact ⟨T₁', D₁, ι₁, hsub₁, hι₁, hInv₁, hvD₁, hG_deg2, Or.inl hv2⟩
        · have hv1 : D₁.outDeg hs.v = 1 := by omega
          obtain ⟨c₁, hc₁⟩ := Finset.card_eq_one.mp hv1
          have hvc₁ : (hs.v, c₁) ∈ D₁.arcs :=
            mem_outNeighbors.mp (hc₁ ▸ Finset.mem_singleton_self _)
          by_cases hc₁G : c₁ ∈ G_v
          · -- Subcase B: suppress `hs.v` (`(1, 1)`), rename `c₁ ↦ hs.v`!
            have hv_ne_r : hs.v ≠ D₁.root hD₁_ot.isRooted := fun h => by
              have := hroot_deg2 hsub₁ hι₁ hD₁_ot; rw [← h] at this; omega
            have hinv1 : D₁.inDeg hs.v = 1 := by
              have hle1 := hD₁_ot.inDeg_le_one hs.v hvD₁
              have hne0 : D₁.inDeg hs.v ≠ 0 :=
                fun h0 => hv_ne_r (D₁.eq_root_of_isRoot hD₁_ot.isRooted ⟨hvD₁, h0⟩)
              omega
            have hT₁'_ot := (hsub₁.isOutTree hT.isOutTree).1
            obtain ⟨D_sup, hsupD, hD_sup_v⟩ :=
              exists_suppress_of_deg_one_one hD₁_ot hvD₁ hinv1 hv1
            have hDv_ins : D₁.verts = insert hs.v D_sup.verts := by
              rw [hD_sup_v, Finset.insert_erase hvD₁]
            have hv_not_sup : hs.v ∉ D_sup.verts := hD_sup_v ▸ Finset.notMem_erase hs.v D₁.verts
            obtain ⟨T₂', z, hzT₁', hιz, hsupT, hT₁'v, hzT₂', hι_sup⟩ :=
              hι₁.pullback_suppress hT₁'_ot hvD₁ hsupD hDv_ins hv_not_sup
            have hz_not_T : z ∉ T.verts := fun hzT => by
              have ⟨hi, ho⟩ := hsub_deg hsub₁ z hzT
              have hinz : T₁'.inDeg z = 1 := by rw [← hι₁.inDeg_eq hzT₁', hιz, hinv1]
              have houtz : T₁'.outDeg z = 1 := by rw [← hι₁.outDeg_eq hzT₁', hιz, hv1]
              exact hT_no11 z hzT ⟨hi.symm.trans hinz, ho.symm.trans houtz⟩
            have hsub₂ : IsSubdivisionOf T₂' T :=
              hsub₁.suppress_subdiv_vert hT.isOutTree hz_not_T hsupT hT₁'v hzT₂'
            obtain ⟨p, q, v', hpq, hv', hDv', hDa'⟩ := hsupD
            have hv'_eq : v' = hs.v := by
              have hm : v' ∈ insert hs.v D_sup.verts :=
                hDv_ins ▸ hDv' ▸ Finset.mem_insert_self _ _
              exact (Finset.mem_insert.mp hm).resolve_right hv'
            subst v'
            have ⟨_, _, hdegD, hLD⟩ := IsSubdivStep.degrees hpq hv' hDv' hDa'
            have hpv : (p, hs.v) ∈ D₁.arcs := hDa' ▸ Finset.mem_insert_self _ _
            have hvq : (hs.v, q) ∈ D₁.arcs :=
              hDa' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            have hq_eq : q = c₁ :=
              Finset.mem_singleton.mp (hc₁ ▸ mem_outNeighbors.mpr hvq)
            subst q
            have hp_ne_v : p ≠ hs.v := D₁.loopless hpv
            have hp_notG : p ∉ G_v := fun hpG =>
              (hno_reach_v hInv₁ (Finset.mem_union_left _ hpG) (reaches_of_arc hpv)).1 rfl
            have hpN : p ∈ N.verts :=
              (Finset.mem_union.mp (hInv₁.1 (D₁.fst_mem_verts hpv))).resolve_right hp_notG
            have hpv_N : (p, hs.v) ∈ N.arcs \ N.outArcs hs.v :=
              hInv₁.2.2.1 (p, hs.v) hpv hpN hp_ne_v
            have hc₁_sup : c₁ ∈ D_sup.verts := D_sup.snd_mem_verts hpq
            have hc₁_nl : c₁ ∉ D_sup.leaves := fun h =>
              hGv_disj c₁ hc₁G (mem_leaves.mp (hInv₁.2.1 (hLD ▸ h))).1
            obtain ⟨D₂, hD₂v, hD₂a, hφ⟩ := exists_renameVert hc₁_sup hc₁_nl hv_not_sup
            set φ : V → V := fun x => if x = c₁ then hs.v else x
            have hc₁_deg2 : D_sup.outDeg c₁ = 2 := by
              rw [← (hdegD c₁ hc₁_sup).2]
              exact hG_deg2 c₁ (Finset.mem_inter.mpr ⟨D₁.snd_mem_verts hvq, hc₁G⟩)
            have hc₁_uniq_in : ∀ a, (a, c₁) ∈ D₁.arcs → a = hs.v := fun a ha => by
              have hle1 := hD₁_ot.inDeg_le_one c₁ (D₁.snd_mem_verts hvq)
              have h1 : hs.v ∈ D₁.inNeighbors c₁ := mem_inNeighbors.mpr hvq
              have h2 : a ∈ D₁.inNeighbors c₁ := mem_inNeighbors.mpr ha
              by_contra hne
              have : 2 ≤ (D₁.inNeighbors c₁).card := by
                have := Finset.card_le_card (Finset.insert_subset_iff.mpr
                  ⟨h2, Finset.singleton_subset_iff.mpr h1⟩)
                rwa [Finset.card_pair hne] at this
              rw [inDeg] at hle1; omega
            have hInv₂ : Inv D₂ := by
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · intro x hx
                rw [hD₂v] at hx
                rcases Finset.mem_insert.mp hx with rfl | hx1
                · exact Finset.mem_union_left _ hs.hv
                · exact hInv₁.1 (hDv' ▸ Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hx1))
              · rw [← hφ.leaves_eq, ← hLD]; exact hInv₁.2.1
              · rintro ⟨e1, e2⟩ he he1N he1v
                rw [hD₂a] at he
                obtain ⟨⟨a, b⟩, hab, hEq⟩ := Finset.mem_image.mp he
                obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj hEq
                by_cases ha_c₁ : a = c₁
                · subst a; simp only [φ, ↓reduceIte] at ha_eq
                  exact absurd ha_eq.symm he1v
                · simp only [φ, ha_c₁, ↓reduceIte] at ha_eq
                  by_cases hab_pq : (a, b) = (p, c₁)
                  · obtain ⟨ha_p, hb_c⟩ := Prod.mk.inj hab_pq
                    rw [ha_p] at ha_eq
                    rw [hb_c] at hb_eq
                    simp only [φ, ↓reduceIte] at hb_eq
                    rw [← ha_eq, ← hb_eq]; exact hpv_N
                  · have habD : (a, b) ∈ D₁.arcs := hDa' ▸ Finset.mem_insert_of_mem
                      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hab_pq, hab⟩))
                    have hb_ne_c₁ : b ≠ c₁ := fun h => by
                      have := hc₁_uniq_in a (h ▸ habD)
                      exact hv' (this ▸ D_sup.fst_mem_verts hab)
                    simp only [φ, hb_ne_c₁, ↓reduceIte] at hb_eq
                    rw [← ha_eq, ← hb_eq]
                    exact hInv₁.2.2.1 (a, b) habD (ha_eq ▸ he1N) (ha_eq ▸ he1v)
              · rintro ⟨e1, e2⟩ he he1
                rw [hD₂a] at he
                obtain ⟨⟨a, b⟩, hab, hEq⟩ := Finset.mem_image.mp he
                obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj hEq
                by_cases hab_pq : (a, b) = (p, c₁)
                · obtain ⟨ha_p, hb_c⟩ := Prod.mk.inj hab_pq
                  subst a; subst b
                  have hp_ne_c₁ : p ≠ c₁ := fun h => hp_notG (h ▸ hc₁G)
                  simp only [φ, hp_ne_c₁, ↓reduceIte] at ha_eq
                  rcases Finset.mem_insert.mp (ha_eq ▸ he1) with h1 | h2
                  · exact absurd h1 hp_ne_v
                  · exact absurd h2 hp_notG
                · have habD : (a, b) ∈ D₁.arcs := hDa' ▸ Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hab_pq, hab⟩))
                  have hb_ne_c₁ : b ≠ c₁ := fun h => by
                    have := hc₁_uniq_in a (h ▸ habD)
                    exact hv' (this ▸ D_sup.fst_mem_verts hab)
                  simp only [φ, hb_ne_c₁, ↓reduceIte] at hb_eq
                  rw [← hb_eq]
                  by_cases ha_c₁ : a = c₁
                  · subst a; exact hInv₁.2.2.2.1 (c₁, b) habD (Finset.mem_insert_of_mem hc₁G)
                  · simp only [φ, ha_c₁, ↓reduceIte] at ha_eq
                    exact hInv₁.2.2.2.1 (a, b) habD (ha_eq ▸ he1)
              · intro x hx
                by_cases hxv : x = hs.v
                · subst hxv
                  have h := hφ.outDeg_eq hc₁_sup; simp only [φ, ↓reduceIte] at h
                  rw [h, hc₁_deg2]
                · by_cases hxD₂ : x ∈ D₂.verts
                  · obtain ⟨hxc₁, hx_sup⟩ := Finset.mem_erase.mp
                      ((Finset.mem_insert.mp (hD₂v ▸ hxD₂)).resolve_left hxv)
                    have h := hφ.outDeg_eq hx_sup; simp only [φ, hxc₁, ↓reduceIte] at h
                    rw [h, ← (hdegD x hx_sup).2]; exact hInv₁.2.2.2.2 x hx
                  · have : D₂.outDeg x = 0 :=
                      outDeg_eq_zero_iff.mpr fun w hw => hxD₂ (D₂.fst_mem_verts hw)
                    omega
            have hD₂_v : hs.v ∈ D₂.verts := hD₂v ▸ Finset.mem_insert_self _ _
            have hD₂_degv : D₂.outDeg hs.v = 2 := by
              have h := hφ.outDeg_eq hc₁_sup; simp only [φ, ↓reduceIte] at h; rw [h, hc₁_deg2]
            have hD₂_G2 : ∀ g ∈ D₂.verts ∩ G_v, D₂.outDeg g = 2 := by
              intro g hg
              obtain ⟨hgD₂, hgG⟩ := Finset.mem_inter.mp hg
              have hgv : g ≠ hs.v := fun h => hGv_disj g hgG (h ▸ hs.hv)
              obtain ⟨hgc₁, hg_sup⟩ := Finset.mem_erase.mp
                ((Finset.mem_insert.mp (hD₂v ▸ hgD₂)).resolve_left hgv)
              have h := hφ.outDeg_eq hg_sup; simp only [φ, hgc₁, ↓reduceIte] at h
              rw [h, ← (hdegD g hg_sup).2]
              exact hG_deg2 g (Finset.mem_inter.mpr ⟨hDv' ▸ Finset.mem_insert_of_mem hg_sup, hgG⟩)
            exact ⟨T₂', D₂, φ ∘ ι₁, hsub₂, hι_sup.comp hφ, hInv₂, hD₂_v, hD₂_G2, Or.inl hD₂_degv⟩
          · -- Subcase C: `c₁ ∈ C_v`, so `D₁.verts ∩ G_v = ∅`!
            have hG_emp : D₁.verts ∩ G_v = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro g hg
              obtain ⟨hgD, hgG⟩ := Finset.mem_inter.mp hg
              have hreach : D₁.Reaches (D₁.root hD₁_ot.isRooted) g :=
                hD₁_ot.isDAG.root_reaches hD₁_ot.isRooted hgD
              have hr_notG : D₁.root hD₁_ot.isRooted ∉ G_v := fun hrG =>
                (hno_reach_v hInv₁ (Finset.mem_union_left _ hrG)
                  (hD₁_ot.isDAG.root_reaches hD₁_ot.isRooted hvD₁)).1 rfl
              have hback : ∀ {a b : V}, Relation.ReflTransGen D₁.toDigraph.Adj a b →
                  a ∉ G_v → b ∈ G_v → ∃ g' ∈ G_v, (hs.v, g') ∈ D₁.arcs := by
                intro a b hab
                induction hab with
                | refl => intro ha hb; exact absurd hb ha
                | @tail u w _ h2 ih =>
                  intro ha hwG
                  by_cases huG : u ∈ G_v
                  · exact ih ha huG
                  · have huN : u ∈ N.verts :=
                      (Finset.mem_union.mp (hInv₁.1 (D₁.fst_mem_verts h2))).resolve_right huG
                    have huv : u = hs.v := by
                      by_contra hne
                      exact hGv_disj w hwG (N.snd_mem_verts
                        (Finset.mem_sdiff.mp (hInv₁.2.2.1 (u, w) h2 huN hne)).1)
                    exact ⟨w, hwG, huv ▸ h2⟩
              obtain ⟨g', hg'G, hvg'⟩ := hback hreach.path hr_notG hgG
              have hg'_eq : g' = c₁ := Finset.mem_singleton.mp (hc₁ ▸ mem_outNeighbors.mpr hvg')
              exact hc₁G (hg'_eq ▸ hg'G)
            exact ⟨T₁', D₁, ι₁, hsub₁, hι₁, hInv₁, hvD₁, hG_deg2, Or.inr ⟨hv1, hG_emp⟩⟩
      · -- Subcase A: `hs.v ∉ D₁.verts`, so `D₁.root ∈ G_v`; rename `D₁.root ↦ hs.v`!
        obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
        obtain ⟨hx₀D, hx₀S⟩ := Finset.mem_inter.mp hx₀
        have hx₀G : x₀ ∈ G_v := (Finset.mem_insert.mp hx₀S).resolve_left fun h => hvD₁ (h ▸ hx₀D)
        set r := D₁.root hD₁_ot.isRooted
        have hrG : r ∈ G_v := by
          by_contra hr_notG
          have hreach := hD₁_ot.isDAG.root_reaches hD₁_ot.isRooted hx₀D
          have hback : ∀ {a b : V}, Relation.ReflTransGen D₁.toDigraph.Adj a b →
              a ∉ G_v → b ∈ G_v → hs.v ∈ D₁.verts := by
            intro a b hab
            induction hab with
            | refl => intro ha hb; exact absurd hb ha
            | @tail u w _ h2 ih =>
              intro ha hwG
              by_cases huG : u ∈ G_v
              · exact ih ha huG
              · have huN : u ∈ N.verts :=
                  (Finset.mem_union.mp (hInv₁.1 (D₁.fst_mem_verts h2))).resolve_right huG
                have huv : u = hs.v := by
                  by_contra hne
                  exact hGv_disj w hwG (N.snd_mem_verts
                    (Finset.mem_sdiff.mp (hInv₁.2.2.1 (u, w) h2 huN hne)).1)
                exact huv ▸ D₁.fst_mem_verts h2
          exact hvD₁ (hback hreach.path hr_notG hx₀G)
        have hrD : r ∈ D₁.verts := D₁.root_mem_verts hD₁_ot.isRooted
        have hr_nl : r ∉ D₁.leaves := fun h => hGv_disj r hrG (mem_leaves.mp (hInv₁.2.1 h)).1
        obtain ⟨D₂, hD₂v, hD₂a, hφ⟩ := exists_renameVert hrD hr_nl hvD₁
        set φ : V → V := fun x => if x = r then hs.v else x
        have hr_no_in : ∀ a, (a, r) ∉ D₁.arcs :=
          inDeg_eq_zero_iff.mp (D₁.inDeg_root hD₁_ot.isRooted)
        have hr_deg2 : D₁.outDeg r = 2 := hG_deg2 r (Finset.mem_inter.mpr ⟨hrD, hrG⟩)
        have hInv₂ : Inv D₂ := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rw [hD₂v] at hx
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact Finset.mem_union_left _ hs.hv
            · exact hInv₁.1 (Finset.mem_of_mem_erase hx1)
          · rw [← hφ.leaves_eq]; exact hInv₁.2.1
          · rintro ⟨e1, e2⟩ he he1N he1v
            rw [hD₂a] at he
            obtain ⟨⟨a, b⟩, hab, hEq⟩ := Finset.mem_image.mp he
            obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj hEq
            have hb_ner : b ≠ r := fun h => hr_no_in a (h ▸ hab)
            simp only [φ, hb_ner, ↓reduceIte] at hb_eq
            by_cases har : a = r
            · subst a; simp only [φ, ↓reduceIte] at ha_eq; exact absurd ha_eq.symm he1v
            · simp only [φ, har, ↓reduceIte] at ha_eq
              rw [← ha_eq, ← hb_eq]
              exact hInv₁.2.2.1 (a, b) hab (ha_eq ▸ he1N) (ha_eq ▸ he1v)
          · rintro ⟨e1, e2⟩ he he1
            rw [hD₂a] at he
            obtain ⟨⟨a, b⟩, hab, hEq⟩ := Finset.mem_image.mp he
            obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj hEq
            have hb_ner : b ≠ r := fun h => hr_no_in a (h ▸ hab)
            simp only [φ, hb_ner, ↓reduceIte] at hb_eq
            rw [← hb_eq]
            by_cases har : a = r
            · subst a; exact hInv₁.2.2.2.1 (r, b) hab (Finset.mem_insert_of_mem hrG)
            · simp only [φ, har, ↓reduceIte] at ha_eq
              exact hInv₁.2.2.2.1 (a, b) hab (ha_eq ▸ he1)
          · intro x hx
            by_cases hxv : x = hs.v
            · subst hxv
              have h := hφ.outDeg_eq hrD; simp only [φ, ↓reduceIte] at h; rw [h, hr_deg2]
            · by_cases hxD₂ : x ∈ D₂.verts
              · obtain ⟨hxr, hx1⟩ := Finset.mem_erase.mp
                  ((Finset.mem_insert.mp (hD₂v ▸ hxD₂)).resolve_left hxv)
                have h := hφ.outDeg_eq hx1; simp only [φ, hxr, ↓reduceIte] at h
                rw [h]; exact hInv₁.2.2.2.2 x hx
              · have : D₂.outDeg x = 0 :=
                  outDeg_eq_zero_iff.mpr fun w hw => hxD₂ (D₂.fst_mem_verts hw)
                omega
        have hD₂_v : hs.v ∈ D₂.verts := hD₂v ▸ Finset.mem_insert_self _ _
        have hD₂_degv : D₂.outDeg hs.v = 2 := by
          have h := hφ.outDeg_eq hrD; simp only [φ, ↓reduceIte] at h; rw [h, hr_deg2]
        have hD₂_G2 : ∀ g ∈ D₂.verts ∩ G_v, D₂.outDeg g = 2 := by
          intro g hg
          obtain ⟨hgD₂, hgG⟩ := Finset.mem_inter.mp hg
          have hgv : g ≠ hs.v := fun h => hGv_disj g hgG (h ▸ hs.hv)
          obtain ⟨hgr, hg1⟩ := Finset.mem_erase.mp
            ((Finset.mem_insert.mp (hD₂v ▸ hgD₂)).resolve_left hgv)
          have h := hφ.outDeg_eq hg1; simp only [φ, hgr, ↓reduceIte] at h
          rw [h]; exact hG_deg2 g (Finset.mem_inter.mpr ⟨hg1, hgG⟩)
        exact ⟨T₁', D₂, φ ∘ ι₁, hsub₁, hι₁.comp hφ, hInv₂, hD₂_v, hD₂_G2, Or.inl hD₂_degv⟩
    -- Extract the initial binary tree `B₀` inside `D₂` rooted at `hs.v` with leaves `U_S ⊆ C_v`.
    obtain ⟨T₂', D₂, ι₂, hsub₂, hι₂, hInv₂, hvD₂, hG2_D₂, hdegv_cases⟩ := hnorm
    have hD₂_ot : D₂.IsOutTree := hι₂.isOutTree (hsub₂.isOutTree hT.isOutTree).1
    set S : Finset V := D₂.verts ∩ insert hs.v G_v
    set U_S : Finset V := C_v.filter fun c => ∃ x ∈ S, (x, c) ∈ D₂.arcs
    have hvS : hs.v ∈ S := Finset.mem_inter.mpr ⟨hvD₂, Finset.mem_insert_self _ _⟩
    have hUS_sub_Cv : U_S ⊆ C_v := Finset.filter_subset _ _
    have hS_disj_Cv : ∀ x ∈ S, x ∉ C_v := fun x hx hxC => by
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with rfl | hxG
      · exact hv_not_Cv hxC
      · exact hGv_disj x hxG (hCv_sub hxC)
    let B₀ : FinDigraph V :=
      { verts := S ∪ U_S
        arcs := D₂.arcs.filter fun e => e.1 ∈ S
        fst_mem_verts h := Finset.mem_union_left _ (Finset.mem_filter.mp h).2
        snd_mem_verts h := by
          obtain ⟨heD, he1S⟩ := Finset.mem_filter.mp h
          have he2GC : _ ∈ G_v ∪ C_v :=
            hInv₂.2.2.2.1 _ heD (Finset.mem_inter.mp he1S).2
          rcases Finset.mem_union.mp he2GC with hG | hC
          · exact Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨D₂.snd_mem_verts heD, Finset.mem_insert_of_mem hG⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC, _, he1S, heD⟩)
        loopless h := D₂.loopless (Finset.mem_filter.mp h).1 }
    have hB₀_dag : B₀.IsDAG := by
      refine ⟨⟨hs.v, Finset.mem_union_left _ hvS⟩, fun x hx => ?_⟩
      have hlift : ∀ {a b}, Relation.TransGen B₀.toDigraph.Adj a b →
          Relation.TransGen D₂.toDigraph.Adj a b := by
        intro a b hab
        induction hab with
        | single h => exact Relation.TransGen.single (Finset.mem_filter.mp h).1
        | tail _ h ih => exact ih.tail (Finset.mem_filter.mp h).1
      exact hD₂_ot.isDAG.acyclic x (hlift hx)
    have hB₀_in_v : B₀.inDeg hs.v = 0 := by
      rw [inDeg_eq_zero_iff]
      intro a ha
      obtain ⟨haD, haS⟩ := Finset.mem_filter.mp ha
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp haS).2 with rfl | haG
      · exact D₂.loopless haD rfl
      · exact (hno_reach_v hInv₂ (Finset.mem_union_left _ haG) (reaches_of_arc haD)).1 rfl
    have hB₀_in_ne : ∀ z ∈ B₀.verts, z ≠ hs.v → B₀.inDeg z = 1 := by
      intro z hz hzv
      have hle1 : B₀.inDeg z ≤ 1 := by
        have hsub_in : B₀.inNeighbors z ⊆ D₂.inNeighbors z := fun a ha =>
          mem_inNeighbors.mpr (Finset.mem_filter.mp (mem_inNeighbors.mp ha)).1
        exact (Finset.card_le_card hsub_in).trans (hD₂_ot.inDeg_le_one z (by
          rcases Finset.mem_union.mp hz with hS | hU
          · exact (Finset.mem_inter.mp hS).1
          · obtain ⟨_, a, _, haD⟩ := Finset.mem_filter.mp hU; exact D₂.snd_mem_verts haD))
      have hpos : 0 < B₀.inDeg z := by
        rcases Finset.mem_union.mp hz with hS | hU
        · obtain ⟨hzD, hz1⟩ := Finset.mem_inter.mp hS
          have hzG : z ∈ G_v := (Finset.mem_insert.mp hz1).resolve_left hzv
          have hz_ner : z ≠ D₂.root hD₂_ot.isRooted := fun hr =>
            (hno_reach_v hInv₂ (Finset.mem_union_left _ hzG)
              (hr ▸ hD₂_ot.isDAG.root_reaches hD₂_ot.isRooted hvD₂)).1 rfl
          have hp := hD₂_ot.parent_arc hzD hz_ner
          set p := hD₂_ot.parent hzD hz_ner
          have hpS : p ∈ S := by
            refine Finset.mem_inter.mpr ⟨D₂.fst_mem_verts hp, ?_⟩
            rcases Finset.mem_union.mp (hInv₂.1 (D₂.fst_mem_verts hp)) with hpN | hpG
            · by_cases hpv : p = hs.v
              · exact hpv ▸ Finset.mem_insert_self _ _
              · exact absurd (N.snd_mem_verts (Finset.mem_sdiff.mp
                  (hInv₂.2.2.1 (p, z) hp hpN hpv)).1) (hGv_disj z hzG)
            · exact Finset.mem_insert_of_mem hpG
          exact Finset.card_pos.mpr ⟨p, mem_inNeighbors.mpr (Finset.mem_filter.mpr ⟨hp, hpS⟩)⟩
        · obtain ⟨_, a, haS, haz⟩ := Finset.mem_filter.mp hU
          exact Finset.card_pos.mpr ⟨a, mem_inNeighbors.mpr (Finset.mem_filter.mpr ⟨haz, haS⟩)⟩
      omega
    have hB₀_root : B₀.IsRooted := by
      refine ⟨hs.v, ⟨Finset.mem_union_left _ hvS, hB₀_in_v⟩, fun r ⟨hr, hrin⟩ => ?_⟩
      by_contra hrv; have := hB₀_in_ne r hr hrv; omega
    have hB₀_r : B₀.root hB₀_root = hs.v :=
      (B₀.eq_root_of_isRoot hB₀_root ⟨Finset.mem_union_left _ hvS, hB₀_in_v⟩).symm
    have hB₀_ot : B₀.IsOutTree := by
      refine ⟨hB₀_dag, hB₀_root, fun z hz => ?_⟩
      by_cases hzv : z = hs.v
      · rw [hzv, hB₀_in_v]; omega
      · rw [hB₀_in_ne z hz hzv]
    have hB₀_outS : ∀ x ∈ S, B₀.outNeighbors x = D₂.outNeighbors x := fun x hx => by
      ext z; simp only [B₀, mem_outNeighbors, Finset.mem_filter]
      exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
    have hB₀_L : B₀.leaves = U_S := by
      ext z
      simp only [mem_leaves, B₀, Finset.mem_union]
      constructor
      · rintro ⟨hzS | hzU, hz0⟩
        · rw [outDeg, hB₀_outS z hzS] at hz0
          have hzL : z ∈ D₂.leaves := mem_leaves.mpr ⟨(Finset.mem_inter.mp hzS).1, hz0⟩
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hzS).2 with rfl | hzG
          · exact absurd (hInv₂.2.1 hzL) hv_not_NL
          · exact absurd (mem_leaves.mp (hInv₂.2.1 hzL)).1 (hGv_disj z hzG)
        · exact hzU
      · intro hzU
        refine ⟨Or.inr hzU, outDeg_eq_zero_iff.mpr fun w hw => ?_⟩
        exact hS_disj_Cv z (Finset.mem_filter.mp hw).2 (hUS_sub_Cv hzU)
    have hB₀_sub : D₂.IsSubdigraph (replaceStar N hs.v B₀) := by
      refine ⟨fun x hx => ?_, fun e he => ?_⟩
      · rcases Finset.mem_union.mp (hInv₂.1 hx) with hN1 | hG1
        · exact Finset.mem_union_left _ hN1
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, Finset.mem_insert_of_mem hG1⟩))
      · by_cases he1S : e.1 ∈ S
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, he1S⟩)
        · have he1N : e.1 ∈ N.verts :=
            (Finset.mem_union.mp (hInv₂.1 (D₂.fst_mem_verts he))).resolve_right fun hG =>
              he1S (Finset.mem_inter.mpr ⟨D₂.fst_mem_verts he, Finset.mem_insert_of_mem hG⟩)
          have he1v : e.1 ≠ hs.v := fun h =>
            he1S (Finset.mem_inter.mpr ⟨D₂.fst_mem_verts he, h ▸ Finset.mem_insert_self _ _⟩)
          exact Finset.mem_union_left _ (hInv₂.2.2.1 e he he1N he1v)
    have hB₀_degv : B₀.outDeg hs.v = D₂.outDeg hs.v := by rw [outDeg, outDeg, hB₀_outS hs.v hvS]
    have hB₀_v_cond : (B₀.outDeg hs.v = 1 ∧ B₀.leaves.card < C_v.card) ∨ B₀.outDeg hs.v = 2 := by
      rcases hdegv_cases with h2 | ⟨h1, hGemp⟩
      · exact Or.inr (hB₀_degv.trans h2)
      · left
        refine ⟨hB₀_degv.trans h1, ?_⟩
        have hUS_le1 : U_S.card ≤ 1 := by
          have hsub : U_S ⊆ D₂.outNeighbors hs.v := fun c hc => by
            obtain ⟨_, a, haS, hac⟩ := Finset.mem_filter.mp hc
            have hav : a = hs.v := by
              rcases Finset.mem_insert.mp (Finset.mem_inter.mp haS).2 with rfl | haG
              · rfl
              · exact absurd (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp haS).1, haG⟩)
                  (hGemp.symm ▸ Finset.notMem_empty a)
            exact mem_outNeighbors.mpr (hav ▸ hac)
          exact (Finset.card_le_card hsub).trans (by rw [← outDeg, h1])
        rw [hB₀_L, hCv_card]; have := hs.hd; omega
    refine extend_starTree_to_full hs.hv hv_not_Cv _ B₀ T₂' D₂ ι₂ hB₀_ot hB₀_r
      (hB₀_L.symm ▸ hUS_sub_Cv) ?_ hB₀_v_cond ?_ ?_ hsub₂ hι₂ hB₀_sub hInv₂.2.1 rfl
    · intro x hx hxC
      rw [hB₀_L]
      rcases Finset.mem_union.mp hx with hxS | hxU
      · exact absurd hxC (hS_disj_Cv x hxS)
      · exact hxU
    · intro x hx hxv hxnl
      have hxS : x ∈ S := (Finset.mem_union.mp hx).resolve_right (hB₀_L ▸ hxnl)
      rw [outDeg, hB₀_outS x hxS]
      have hxG : x ∈ G_v := (Finset.mem_insert.mp (Finset.mem_inter.mp hxS).2).resolve_left hxv
      exact hG2_D₂ x (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxS).1, hxG⟩)
    · intro x hx hxv hxnotC
      have hxS : x ∈ S :=
        (Finset.mem_union.mp hx).resolve_right fun hxU => hxnotC (hUS_sub_Cv hxU)
      have hxG : x ∈ G_v := (Finset.mem_insert.mp (Finset.mem_inter.mp hxS).2).resolve_left hxv
      exact hGv_disj x hxG

end Papers.arxiv_2511_20771
