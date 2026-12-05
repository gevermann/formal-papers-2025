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
# Scanwidth Bound Under Stretching (Lemma 9)

This module proves **Lemma 9 (`lem:swstr`, `main.tex:1065-1068, 1535-1573`)**:
* `insertOneBelow` and `insertPathBelow`: inserting a path of fresh vertices directly below a
  vertex `v` (and above `v`'s children) in an out-tree `Γ`, preserving `IsOutTree` and
  characterizing all reachability relations.
* Cut-width bound (`card_gadgetCut_le`): in the topological order `gadgetVertList d` of
  `main.tex:1556-1564`, at most `2 * d` gadget arcs cross any vertex `g ∈ gadgetVertList d`.
* `isTreeExtension_stretchStep_insertPath`: stretching a single vertex `v` increases `|GW_t|`
  by `0` on every old vertex `t ∈ V(N)` and yields `|GW_g| ≤ |GW_v(Γ)| + 2 * outDeg_N(v)` on
  every new gadget vertex `g`.
* `exists_treeExtension_isStretched_le` and `scanwidth_le_of_isStretched`:
  `sw_{N'}(Γ') ≤ sw_N(Γ) + 2 * Δ⁺(N)` and `sw(str(N)) ≤ sw(N) + 2 * Δ⁺(N)`.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

/-! ### Inserting a Path Below a Vertex in an Out-Tree -/

section InsertPath

variable {V : Type*} [DecidableEq V]

/-- Insert a single fresh vertex `p ∉ V(Γ)` immediately below `v ∈ V(Γ)` and above all children of
`v` in `Γ`. -/
@[expose] def insertOneBelow (Γ : FinDigraph V) (v p : V) (hv : v ∈ Γ.verts) (hp : p ∉ Γ.verts) :
    FinDigraph V where
  verts := insert p Γ.verts
  arcs := insert (v, p) ((Γ.arcs \ Γ.outArcs v) ∪ (Γ.outNeighbors v).image fun q => (p, q))
  fst_mem_verts {a b} hab := by
    rcases Finset.mem_insert.mp hab with h1 | h2
    · cases h1; exact Finset.mem_insert_of_mem hv
    · rcases Finset.mem_union.mp h2 with h3 | h4
      · exact Finset.mem_insert_of_mem (Γ.fst_mem_verts (Finset.mem_sdiff.mp h3).1)
      · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h4
        cases hEq; exact Finset.mem_insert_self _ _
  snd_mem_verts {a b} hab := by
    rcases Finset.mem_insert.mp hab with h1 | h2
    · cases h1; exact Finset.mem_insert_self _ _
    · rcases Finset.mem_union.mp h2 with h3 | h4
      · exact Finset.mem_insert_of_mem (Γ.snd_mem_verts (Finset.mem_sdiff.mp h3).1)
      · obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp h4
        cases hEq; exact Finset.mem_insert_of_mem (Γ.snd_mem_verts (mem_outNeighbors.mp hq))
  loopless {a b} hab := by
    rcases Finset.mem_insert.mp hab with h1 | h2
    · cases h1; exact fun h => hp (h ▸ hv)
    · rcases Finset.mem_union.mp h2 with h3 | h4
      · exact Γ.loopless (Finset.mem_sdiff.mp h3).1
      · obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp h4
        cases hEq; exact fun h => hp (h ▸ Γ.snd_mem_verts (mem_outNeighbors.mp hq))

/-- Vertex set of `insertOneBelow`. -/
theorem insertOneBelow_verts {Γ : FinDigraph V} {v p : V} (hv : v ∈ Γ.verts) (hp : p ∉ Γ.verts) :
    (insertOneBelow Γ v p hv hp).verts = insert p Γ.verts := by rfl

/-- Arc set of `insertOneBelow`. -/
theorem insertOneBelow_arcs {Γ : FinDigraph V} {v p : V} (hv : v ∈ Γ.verts) (hp : p ∉ Γ.verts) :
    (insertOneBelow Γ v p hv hp).arcs =
      insert (v, p) ((Γ.arcs \ Γ.outArcs v) ∪ (Γ.outNeighbors v).image fun q => (p, q)) := by rfl

/-- `insertOneBelow` preserves `IsOutTree` and has exact reachability characterizations. -/
theorem insertOneBelow_spec {Γ : FinDigraph V} (hΓ : Γ.IsOutTree) {v p : V}
    (hv : v ∈ Γ.verts) (hp : p ∉ Γ.verts) :
    let Γ' := insertOneBelow Γ v p hv hp
    Γ'.IsOutTree ∧
    (∀ a ∈ Γ.verts, ∀ b ∈ Γ.verts, Γ'.Reaches a b ↔ Γ.Reaches a b) ∧
    (∀ a ∈ Γ.verts, Γ'.Reaches a p ↔ Γ.Reaches a v) ∧
    (∀ b ∈ Γ.verts, Γ'.Reaches p b ↔ Γ.StrictReaches v b) := by
  let Γ' := insertOneBelow Γ v p hv hp
  have hv_ne_p : v ≠ p := fun h => hp (h ▸ hv)
  have hvp : (v, p) ∈ Γ'.arcs := Finset.mem_insert_self _ _
  have hpath_down : ∀ {a b : V}, Relation.ReflTransGen Γ.toDigraph.Adj a b →
      Relation.ReflTransGen Γ'.toDigraph.Adj a b := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      by_cases hxv : x = v
      · subst hxv
        have hpy : (p, y) ∈ Γ'.arcs := Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨y, mem_outNeighbors.mpr hxy, rfl⟩))
        exact (ih.tail hvp).tail hpy
      · exact ih.tail (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hxy, fun h => hxv (mem_outArcs.mp h).2⟩)))
  have hpath_up : ∀ {a b : V}, Relation.ReflTransGen Γ'.toDigraph.Adj a b →
      (a ≠ p ∧ b ≠ p → Relation.ReflTransGen Γ.toDigraph.Adj a b) ∧
      (a ≠ p ∧ b = p → Relation.ReflTransGen Γ.toDigraph.Adj a v) ∧
      (a = p ∧ b ≠ p → Relation.TransGen Γ.toDigraph.Adj v b) ∧
      (a = p ∧ b = p → True) := by
    intro a b hab
    induction hab with
    | refl =>
      exact ⟨fun _ => .refl, fun ⟨h1, h2⟩ => absurd h2 h1,
        fun ⟨h1, h2⟩ => absurd h1 h2, fun _ => trivial⟩
    | @tail x y _ hxy ih =>
      rw [toDigraph_adj] at hxy
      change (x, y) ∈ insert (v, p) ((Γ.arcs \ Γ.outArcs v) ∪
        (Γ.outNeighbors v).image fun q => (p, q)) at hxy
      rcases Finset.mem_insert.mp hxy with h1 | h2
      · cases h1
        exact ⟨fun ⟨_, h⟩ => absurd rfl h, fun ⟨hap, _⟩ => ih.1 ⟨hap, hv_ne_p⟩,
          fun ⟨_, h⟩ => absurd rfl h, fun _ => trivial⟩
      · rcases Finset.mem_union.mp h2 with h3 | h4
        · have hΓxy := (Finset.mem_sdiff.mp h3).1
          have hxp : x ≠ p := fun h => hp (h ▸ Γ.fst_mem_verts hΓxy)
          have hyp : y ≠ p := fun h => hp (h ▸ Γ.snd_mem_verts hΓxy)
          exact ⟨fun ⟨hap, _⟩ => (ih.1 ⟨hap, hxp⟩).tail hΓxy,
            fun ⟨_, h⟩ => absurd h hyp,
            fun ⟨hap, _⟩ => (ih.2.2.1 ⟨hap, hxp⟩).tail hΓxy,
            fun ⟨_, h⟩ => absurd h hyp⟩
        · obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp h4
          cases hEq
          have hvq : (v, y) ∈ Γ.arcs := mem_outNeighbors.mp hq
          have hqp : y ≠ p := fun h => hp (h ▸ Γ.snd_mem_verts hvq)
          exact ⟨fun ⟨hap, _⟩ => (ih.2.1 ⟨hap, rfl⟩).tail hvq,
            fun ⟨_, h⟩ => absurd h hqp,
            fun ⟨hap, _⟩ => Relation.TransGen.single hvq,
            fun ⟨_, h⟩ => absurd h hqp⟩
  have hdag : Γ'.IsDAG := by
    refine ⟨⟨p, Finset.mem_insert_self _ _⟩, fun x hx => ?_⟩
    obtain ⟨y, hxy, hyx⟩ := Relation.TransGen.head'_iff.mp hx
    change (x, y) ∈ insert (v, p) ((Γ.arcs \ Γ.outArcs v) ∪
      (Γ.outNeighbors v).image fun q => (p, q)) at hxy
    rcases Finset.mem_insert.mp hxy with h1 | h2
    · cases h1
      exact hΓ.isDAG.acyclic v ((hpath_up hyx).2.2.1 ⟨rfl, hv_ne_p⟩)
    · rcases Finset.mem_union.mp h2 with h3 | h4
      · have hΓxy := (Finset.mem_sdiff.mp h3).1
        have hxp : x ≠ p := fun h => hp (h ▸ Γ.fst_mem_verts hΓxy)
        have hyp : y ≠ p := fun h => hp (h ▸ Γ.snd_mem_verts hΓxy)
        exact hΓ.isDAG.acyclic x
          (Relation.TransGen.head'_iff.mpr ⟨y, hΓxy, (hpath_up hyx).1 ⟨hyp, hxp⟩⟩)
      · obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp h4
        cases hEq
        have hvq : (v, y) ∈ Γ.arcs := mem_outNeighbors.mp hq
        have hqp : y ≠ p := fun h => hp (h ▸ Γ.snd_mem_verts hvq)
        exact hΓ.isDAG.acyclic v
          (Relation.TransGen.head'_iff.mpr ⟨y, hvq, (hpath_up hyx).2.1 ⟨hqp, rfl⟩⟩)
  have hinp : Γ'.inNeighbors p = {v} := by
    ext a
    rw [mem_inNeighbors, insertOneBelow_arcs, Finset.mem_insert, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro (h1 | ⟨hΓa, _⟩ | ⟨q, hq, hEq⟩)
      · exact congrArg Prod.fst h1
      · exact absurd (Γ.snd_mem_verts hΓa) hp
      · have hqp : q = p := congrArg Prod.snd hEq
        exact (hp (hqp ▸ Γ.snd_mem_verts (mem_outNeighbors.mp hq))).elim
    · rintro rfl; exact Or.inl rfl
  have hin_old : ∀ z ∈ Γ.verts, Γ'.inDeg z = Γ.inDeg z := by
    intro z hz
    have hzp : z ≠ p := fun h => hp (h ▸ hz)
    by_cases hvz : (v, z) ∈ Γ.arcs
    · have hne : Γ'.inNeighbors z = insert p ((Γ.inNeighbors z).erase v) := by
        ext a
        rw [mem_inNeighbors, insertOneBelow_arcs, Finset.mem_insert, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert, Finset.mem_erase, mem_inNeighbors]
        constructor
        · rintro (h1 | ⟨hΓa, hno⟩ | ⟨q, hq, hEq⟩)
          · exact absurd (congrArg Prod.snd h1) hzp
          · exact Or.inr ⟨fun hav => hno (mem_outArcs.mpr ⟨hΓa, hav⟩), hΓa⟩
          · exact Or.inl (congrArg Prod.fst hEq).symm
        · rintro (rfl | ⟨hav, hΓa⟩)
          · exact Or.inr (Or.inr ⟨z, mem_outNeighbors.mpr hvz, rfl⟩)
          · exact Or.inr (Or.inl ⟨hΓa, fun h => hav (mem_outArcs.mp h).2⟩)
      have hpn : p ∉ (Γ.inNeighbors z).erase v := fun h =>
        hp (Γ.fst_mem_verts (mem_inNeighbors.mp (Finset.mem_erase.mp h).2))
      have hvm : v ∈ Γ.inNeighbors z := mem_inNeighbors.mpr hvz
      rw [inDeg, hne, Finset.card_insert_of_notMem hpn, Finset.card_erase_of_mem hvm]
      have hpos : 0 < (Γ.inNeighbors z).card := Finset.card_pos.mpr ⟨v, hvm⟩
      unfold inDeg; omega
    · have hne : Γ'.inNeighbors z = Γ.inNeighbors z := by
        ext a
        rw [mem_inNeighbors, insertOneBelow_arcs, Finset.mem_insert, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_image, mem_inNeighbors]
        constructor
        · rintro (h1 | ⟨hΓa, _⟩ | ⟨q, hq, hEq⟩)
          · exact absurd (congrArg Prod.snd h1) hzp
          · exact hΓa
          · have hqz : q = z := congrArg Prod.snd hEq
            exact (hvz (hqz ▸ mem_outNeighbors.mp hq)).elim
        · intro hΓa
          exact Or.inr (Or.inl ⟨hΓa, fun h => hvz ((mem_outArcs.mp h).2 ▸ hΓa)⟩)
      rw [inDeg, hne]; rfl
  have hOT : Γ'.IsOutTree := by
    refine ⟨hdag, ⟨Γ.root hΓ.isRooted,
        ⟨Finset.mem_insert_of_mem (Γ.root_mem_verts hΓ.isRooted),
         (hin_old _ (Γ.root_mem_verts hΓ.isRooted)).trans (Γ.inDeg_root hΓ.isRooted)⟩, ?_⟩, ?_⟩
    · rintro r ⟨hrv, hrin⟩
      rcases Finset.mem_insert.mp hrv with rfl | hrΓ
      · have : Γ'.inDeg r = 1 := by rw [inDeg, hinp, Finset.card_singleton]
        omega
      · rw [hin_old r hrΓ] at hrin
        exact Γ.eq_root_of_isRoot hΓ.isRooted ⟨hrΓ, hrin⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzΓ
      · rw [inDeg, hinp, Finset.card_singleton]
      · rw [hin_old z hzΓ]; exact hΓ.inDeg_le_one z hzΓ
  refine ⟨hOT, ?_, ?_, ?_⟩
  · intro a ha b hb
    have hap : a ≠ p := fun h => hp (h ▸ ha)
    have hbp : b ≠ p := fun h => hp (h ▸ hb)
    exact ⟨fun hr => ⟨ha, hb, (hpath_up hr.path).1 ⟨hap, hbp⟩⟩,
      fun hr => ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb, hpath_down hr.path⟩⟩
  · intro a ha
    have hap : a ≠ p := fun h => hp (h ▸ ha)
    exact ⟨fun hr => ⟨ha, hv, (hpath_up hr.path).2.1 ⟨hap, rfl⟩⟩,
      fun hr => ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_self _ _,
        (hpath_down hr.path).tail hvp⟩⟩
  · intro b hb
    have hbp : b ≠ p := fun h => hp (h ▸ hb)
    constructor
    · intro hr
      exact hΓ.isDAG.strictReaches_iff_transGen.mpr ((hpath_up hr.path).2.2.1 ⟨rfl, hbp⟩)
    · intro hst
      obtain ⟨q, hvq, hqb⟩ := (strictReaches_iff_exists_arc_reaches hΓ.isDAG).mp hst
      have hpq : (p, q) ∈ Γ'.arcs := Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨q, mem_outNeighbors.mpr hvq, rfl⟩))
      exact reaches_trans (reaches_of_arc hpq)
        ⟨Finset.mem_insert_of_mem (Γ.snd_mem_verts hvq), Finset.mem_insert_of_mem hb,
          hpath_down hqb.path⟩

/-- Insert a duplicate-free list `P` of fresh vertices as a directed path immediately below `v` and
above all children of `v` in `Γ`. -/
@[expose] def insertPathBelow : (Γ : FinDigraph V) → (v : V) → (P : List V) →
    v ∈ Γ.verts → P.Nodup → (∀ x ∈ P, x ∉ Γ.verts) → FinDigraph V
  | Γ, _, [], _, _, _ => Γ
  | Γ, v, p :: rest, hv, hnd, hfresh =>
    let hp : p ∉ Γ.verts := hfresh p (List.mem_cons_self ..)
    let Γ₁ := insertOneBelow Γ v p hv hp
    insertPathBelow Γ₁ p rest (Finset.mem_insert_self _ _) (List.nodup_cons.mp hnd).2
      (fun x hx hmem => by
        rcases Finset.mem_insert.mp hmem with rfl | hxΓ
        · exact (List.nodup_cons.mp hnd).1 hx
        · exact hfresh x (List.mem_cons_of_mem _ hx) hxΓ)

/-- Inserting the empty path leaves `Γ` unchanged. -/
theorem insertPathBelow_nil {Γ : FinDigraph V} {v : V}
    (hv : v ∈ Γ.verts) (hnd : ([] : List V).Nodup) (hfresh : ∀ x ∈ ([] : List V), x ∉ Γ.verts) :
    insertPathBelow Γ v [] hv hnd hfresh = Γ :=
  rfl

/-- Inserting `p :: rest` below `v` inserts `p` below `v` and then `rest` below `p`. -/
theorem insertPathBelow_cons {Γ : FinDigraph V} {v p : V} {rest : List V}
    (hv : v ∈ Γ.verts) (hnd : (p :: rest).Nodup) (hfresh : ∀ x ∈ p :: rest, x ∉ Γ.verts) :
    insertPathBelow Γ v (p :: rest) hv hnd hfresh =
      insertPathBelow (insertOneBelow Γ v p hv (hfresh p (List.mem_cons_self ..))) p rest
        (Finset.mem_insert_self _ _) (List.nodup_cons.mp hnd).2
        (fun x hx hmem => by
          rcases Finset.mem_insert.mp hmem with rfl | hxΓ
          · exact (List.nodup_cons.mp hnd).1 hx
          · exact hfresh x (List.mem_cons_of_mem _ hx) hxΓ) :=
  rfl

/-- Full structural and reachability specification of `insertPathBelow`. -/
theorem insertPathBelow_spec {Γ : FinDigraph V} (hΓ : Γ.IsOutTree) {v : V} {P : List V}
    (hv : v ∈ Γ.verts) (hnd : P.Nodup) (hfresh : ∀ x ∈ P, x ∉ Γ.verts) :
    let Γ' := insertPathBelow Γ v P hv hnd hfresh
    Γ'.IsOutTree ∧
    Γ'.verts = Γ.verts ∪ P.toFinset ∧
    (∀ a ∈ Γ.verts, ∀ b ∈ Γ.verts, Γ'.Reaches a b ↔ Γ.Reaches a b) ∧
    (∀ a ∈ Γ.verts, ∀ p ∈ P, Γ'.Reaches a p ↔ Γ.Reaches a v) ∧
    (∀ p ∈ P, ∀ b ∈ Γ.verts, Γ'.Reaches p b ↔ Γ.StrictReaches v b) ∧
    (∀ (i j : Fin P.length), Γ'.Reaches (P.get i) (P.get j) ↔ i.1 ≤ j.1) := by
  induction P generalizing Γ v with
  | nil =>
    refine ⟨hΓ, by simp [insertPathBelow], fun _ _ _ _ => Iff.rfl, ?_, ?_, fun i => Fin.elim0 i⟩ <;>
      simp
  | cons p rest ih =>
    have hp : p ∉ Γ.verts := hfresh p (List.mem_cons_self ..)
    obtain ⟨hp_not_rest, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hfresh_rest : ∀ x ∈ rest, x ∉ (insertOneBelow Γ v p hv hp).verts := fun x hx hmem => by
      rcases Finset.mem_insert.mp hmem with rfl | hxΓ
      · exact hp_not_rest hx
      · exact hfresh x (List.mem_cons_of_mem _ hx) hxΓ
    obtain ⟨hΓ₁, h1_old, h1_to_p, h1_from_p⟩ := insertOneBelow_spec hΓ hv hp
    have hspec := ih hΓ₁ (Finset.mem_insert_self p Γ.verts) hnd_rest hfresh_rest
    obtain ⟨hOT, hv_eq, h_old, h_to_r, h_from_r, h_rr⟩ := hspec
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨hOT, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [insertPathBelow]
      rw [hv_eq, List.toFinset_cons]
      dsimp only [insertOneBelow]
      ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    · intro a ha b hb
      exact (h_old a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)).trans
        (h1_old a ha b hb)
    · intro a ha q hq
      rcases List.mem_cons.mp hq with rfl | hqr
      · exact (h_old a (Finset.mem_insert_of_mem ha) q (Finset.mem_insert_self _ _)).trans
          (h1_to_p a ha)
      · exact (h_to_r a (Finset.mem_insert_of_mem ha) q hqr).trans (h1_to_p a ha)
    · intro q hq b hb
      rcases List.mem_cons.mp hq with rfl | hqr
      · exact (h_old q (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb)).trans
          (h1_from_p b hb)
      · refine (h_from_r q hqr b (Finset.mem_insert_of_mem hb)).trans ?_
        have hbp : b ≠ p := fun h => hp (h ▸ hb)
        exact ⟨fun hst => (h1_from_p b hb).mp hst.reaches,
          fun hst => ⟨(h1_from_p b hb).mpr hst, Ne.symm hbp⟩⟩
    · intro i j
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      rcases i with _ | i' <;> rcases j with _ | j'
      · simp only [List.get_eq_getElem, List.getElem_cons_zero, le_refl, iff_true]
        exact reaches_refl (hv_eq ▸ Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      · simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ,
          Nat.zero_le, iff_true]
        exact (h_to_r p (Finset.mem_insert_self _ _)
          (rest[j']'(Nat.lt_of_succ_lt_succ hj)) (List.getElem_mem ..)).mpr
          (reaches_refl (Finset.mem_insert_self _ _))
      · simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
        refine iff_of_false (fun hr => ?_) (Nat.not_succ_le_zero i')
        have hst := (h_from_r (rest[i']'(Nat.lt_of_succ_lt_succ hi))
          (List.getElem_mem ..) p (Finset.mem_insert_self _ _)).mp hr
        exact hst.ne rfl
      · simp only [List.get_eq_getElem, List.getElem_cons_succ, Nat.succ_le_succ_iff]
        exact h_rr ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩

end InsertPath

/-! ### Exact Gadget Cut-Width Bound (`≤ 2 * d`) -/

section GadgetCutBound

/-- All abstract gadget arcs `(x, y)` with `x ∈ {inl ()} ∪ inr '' G_d` and `y ∈ stretchSucc x`. -/
def abstractGadgetArcs (d : ℕ) (hd : 3 ≤ d) :
    Finset ((Unit ⊕ GadgetVert) × (GadgetVert ⊕ Fin d)) :=
  let srcs : List (Unit ⊕ GadgetVert) := .inl () :: (gadgetVertList d).map .inr
  (srcs.flatMap fun x => (stretchSucc d hd x).map fun y => (x, y)).toFinset

/-- Position of a source node along `v :: gadgetVertList d`: `v` is at `0`, `L[r]` is at `r + 1`. -/
def srcPos (d : ℕ) : Unit ⊕ GadgetVert → ℕ
  | .inl () => 0
  | .inr g => (gadgetVertList d).idxOf g + 1

/-- Position of a target node along `v :: gadgetVertList d :: exits`: `L[r]` is at `r + 1`, exits
are at `L.length + 1`. -/
def tgtPos (d : ℕ) : GadgetVert ⊕ Fin d → ℕ
  | .inl g => (gadgetVertList d).idxOf g + 1
  | .inr _ => (gadgetVertList d).length + 1

/-- Gadget arcs crossing position `k` (`srcPos x < k ≤ tgtPos y`). -/
def gadgetCut (d : ℕ) (hd : 3 ≤ d) (k : ℕ) :
    Finset ((Unit ⊕ GadgetVert) × (GadgetVert ⊕ Fin d)) :=
  (abstractGadgetArcs d hd).filter fun e => srcPos d e.1 < k ∧ k ≤ tgtPos d e.2

/-- Strictly increasing rank along `gadgetVertList d` implies `idxOf` strictly increases on every
internal gadget arc. -/
theorem idxOf_lt_of_rank_lt {d : ℕ} (hd : 3 ≤ d) {g₁ g₂ : GadgetVert}
    (hg₁ : IsGadgetVert d g₁) (hg₂ : IsGadgetVert d g₂)
    (hlt : gadgetRank d g₁ < gadgetRank d g₂) :
    (gadgetVertList d).idxOf g₁ < (gadgetVertList d).idxOf g₂ := by
  have h1 : g₁ ∈ gadgetVertList d := (mem_gadgetVertList_iff hd).mpr hg₁
  have h2 : g₂ ∈ gadgetVertList d := (mem_gadgetVertList_iff hd).mpr hg₂
  have hi1 : (gadgetVertList d).idxOf g₁ < (gadgetVertList d).length :=
    List.idxOf_lt_length_of_mem h1
  have hi2 : (gadgetVertList d).idxOf g₂ < (gadgetVertList d).length :=
    List.idxOf_lt_length_of_mem h2
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with hEq | hlt'
  · have hgEq : g₁ = g₂ := by
      rw [← List.getElem_idxOf hi1, ← List.getElem_idxOf hi2]
      simp only [hEq]
    subst hgEq; exact Nat.lt_irrefl _ hlt
  · have hpw := List.pairwise_iff_getElem.mp (gadgetVertList_pairwise_rank_lt hd) _ _ hi2 hi1 hlt'
    rw [List.getElem_idxOf hi2, List.getElem_idxOf hi1] at hpw
    exact Nat.lt_asymm hlt hpw

/-- Every abstract gadget arc moves strictly forward in position (`srcPos e.1 < tgtPos e.2`). -/
theorem srcPos_lt_tgtPos {d : ℕ} (hd : 3 ≤ d) {x : Unit ⊕ GadgetVert} {y : GadgetVert ⊕ Fin d}
    (he : (x, y) ∈ abstractGadgetArcs d hd) : srcPos d x < tgtPos d y := by
  unfold abstractGadgetArcs at he
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_cons] at he
  obtain ⟨x', hx', y', hy', hEq⟩ := he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  have hx_val : IsValidSrc d x' := by
    rcases hx' with rfl | ⟨g, hg, rfl⟩
    · trivial
    · exact (mem_gadgetVertList_iff hd).mp hg
  have hy_val := stretchSucc_valid hd hx_val hy'
  rcases x' with ⟨⟩ | g₁ <;> rcases y' with g₂ | m
  · simp [srcPos, tgtPos]
  · simp [srcPos, tgtPos]
  · simp only [srcPos, tgtPos]
    exact Nat.add_lt_add_right
      (idxOf_lt_of_rank_lt hd hx_val hy_val (gadgetRank_lt_of_arc hd hx_val hy')) 1
  · simp only [srcPos, tgtPos]
    exact Nat.add_lt_add_right
      (List.idxOf_lt_length_of_mem ((mem_gadgetVertList_iff hd).mpr hx_val)) 1

/-- Initial cut at position `1` (right below `v`) has cardinality `2`. -/
theorem card_gadgetCut_one {d : ℕ} (hd : 3 ≤ d) : (gadgetCut d hd 1).card = 2 := by
  have hEq : gadgetCut d hd 1 = {(.inl (), .inl (.u 2 1)), (.inl (), .inl (.u 2 2))} := by
    ext ⟨x, y⟩
    simp only [gadgetCut, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨he, hlt, _⟩
      have hx : x = .inl () := by
        rcases x with ⟨⟩ | g
        · rfl
        · simp [srcPos] at hlt
      subst hx
      unfold abstractGadgetArcs at he
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_cons] at he
      obtain ⟨x', hx', y', hy', hEq'⟩ := he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq'
      simp only [stretchSucc_root, List.mem_cons, List.not_mem_nil, or_false] at hy'
      rcases hy' with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨?_, by simp [srcPos], by simp [tgtPos]⟩
        unfold abstractGadgetArcs
        simp [stretchSucc_root]
      · refine ⟨?_, by simp [srcPos], by simp [tgtPos]⟩
        unfold abstractGadgetArcs
        simp [stretchSucc_root]
  rw [hEq, Finset.card_pair]
  intro h; cases h

/-- Stepping across vertex `g = (gadgetVertList d)[r]` updates `|gadgetCut|` by
`+ outDeg(g) - inDeg(g)`. -/
theorem card_gadgetCut_step {d : ℕ} (hd : 3 ≤ d) {r : ℕ} (hr : r < (gadgetVertList d).length) :
    let g := (gadgetVertList d)[r]
    (gadgetCut d hd (r + 2)).card + (stretchPred d (.inl g)).length =
      (gadgetCut d hd (r + 1)).card + (stretchSucc d hd (.inr g)).length := by
  intro g
  have hg_mem : g ∈ gadgetVertList d := List.getElem_mem hr
  have hg : IsGadgetVert d g := (mem_gadgetVertList_iff hd).mp hg_mem
  have hg_tgt : IsValidTgt d (.inl g) := hg
  have hg_src : IsValidSrc d (.inr g) := hg
  have hidx : (gadgetVertList d).idxOf g = r :=
    (List.Nodup.getElem_inj_iff gadgetVertList_nodup).mp
      (List.getElem_idxOf (List.idxOf_lt_length_of_mem hg_mem))
  have hpos_g : srcPos d (.inr g) = r + 1 ∧ tgtPos d (.inl g) = r + 1 := by
    simp [srcPos, tgtPos, hidx]
  let inE : Finset ((Unit ⊕ GadgetVert) × (GadgetVert ⊕ Fin d)) :=
    ((stretchPred d (.inl g)).map fun x => (x, Sum.inl g)).toFinset
  let outE : Finset ((Unit ⊕ GadgetVert) × (GadgetVert ⊕ Fin d)) :=
    ((stretchSucc d hd (.inr g)).map fun y => (Sum.inr g, y)).toFinset
  have hin_sub : inE ⊆ gadgetCut d hd (r + 1) := by
    intro e he
    simp only [inE, List.mem_toFinset, List.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    have hx_val := stretchPred_valid hd hg_tgt hx
    have hsucc := (mem_stretchSucc_iff_mem_stretchPred hd hx_val hg_tgt).mpr hx
    have hmem : (x, Sum.inl g) ∈ abstractGadgetArcs d hd := by
      unfold abstractGadgetArcs
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_cons]
      rcases x with ⟨⟩ | g'
      · exact ⟨.inl (), Or.inl rfl, .inl g, hsucc, rfl⟩
      · exact ⟨.inr g', Or.inr ⟨g', (mem_gadgetVertList_iff hd).mpr hx_val, rfl⟩,
          .inl g, hsucc, rfl⟩
    have hlt := srcPos_lt_tgtPos hd hmem
    rw [hpos_g.2] at hlt
    exact Finset.mem_filter.mpr ⟨hmem, hlt, le_of_eq hpos_g.2.symm⟩
  have hout_sub : outE ⊆ gadgetCut d hd (r + 2) := by
    intro e he
    simp only [outE, List.mem_toFinset, List.mem_map] at he
    obtain ⟨y, hy, rfl⟩ := he
    have hmem : (Sum.inr g, y) ∈ abstractGadgetArcs d hd := by
      unfold abstractGadgetArcs
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_cons]
      exact ⟨.inr g, Or.inr ⟨g, hg_mem, rfl⟩, y, hy, rfl⟩
    have hlt := srcPos_lt_tgtPos hd hmem
    rw [hpos_g.1] at hlt
    exact Finset.mem_filter.mpr ⟨hmem, by rw [hpos_g.1]; omega, hlt⟩
  have hmem_of_idxOf_lt : ∀ (l : List GadgetVert) (a : GadgetVert),
      l.idxOf a < l.length → a ∈ l := by
    intro l a
    induction l with
    | nil => simp
    | cons h t ih =>
      simp only [List.idxOf_cons, List.length_cons, List.mem_cons]
      by_cases ha : h == a
      · intro _; exact Or.inl (beq_iff_eq.mp ha).symm
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        intro hlt; exact Or.inr (ih (by omega))
  have hsdiff_eq : gadgetCut d hd (r + 1) \ inE = gadgetCut d hd (r + 2) \ outE := by
    ext ⟨x, y⟩
    simp only [Finset.mem_sdiff, gadgetCut, Finset.mem_filter, inE, outE, List.mem_toFinset,
      List.mem_map]
    have hsrc_eq : srcPos d x = r + 1 ↔ x = .inr g := by
      rcases x with ⟨⟩ | g'
      · simp [srcPos]
      · simp only [srcPos, Nat.add_right_cancel_iff, Sum.inr.injEq]
        constructor
        · intro h
          have hg' : g' ∈ gadgetVertList d := hmem_of_idxOf_lt _ _ (by omega)
          have hlt := List.idxOf_lt_length_of_mem hg'
          rw [← List.getElem_idxOf hlt]; simp [g, h]
        · rintro rfl; exact hidx
    have htgt_eq : tgtPos d y = r + 1 ↔ y = .inl g := by
      rcases y with g' | m
      · simp only [tgtPos, Nat.add_right_cancel_iff, Sum.inl.injEq]
        constructor
        · intro h
          have hg' : g' ∈ gadgetVertList d := hmem_of_idxOf_lt _ _ (by omega)
          have hlt := List.idxOf_lt_length_of_mem hg'
          rw [← List.getElem_idxOf hlt]; simp [g, h]
        · rintro rfl; exact hidx
      · simp only [tgtPos]; constructor <;> intro h <;> [omega; cases h]
    constructor
    · rintro ⟨⟨he, h1, h2⟩, hno⟩
      have hy_ne : y ≠ .inl g := by
        rintro rfl
        unfold abstractGadgetArcs at he
        simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_cons] at he
        obtain ⟨x', hx', y', hy', hEq⟩ := he
        obtain ⟨rfl, hyEq⟩ := Prod.mk.inj hEq
        subst hyEq
        have hx_val : IsValidSrc d x' := by
          rcases hx' with rfl | ⟨g', hg', rfl⟩
          · trivial
          · exact (mem_gadgetVertList_iff hd).mp hg'
        exact hno ⟨x', (mem_stretchSucc_iff_mem_stretchPred hd hx_val hg_tgt).mp hy', rfl⟩
      have h2' : r + 2 ≤ tgtPos d y := by
        have : tgtPos d y ≠ r + 1 := fun h => hy_ne (htgt_eq.mp h)
        omega
      refine ⟨⟨he, by omega, h2'⟩, ?_⟩
      rintro ⟨y', _, hEq⟩
      obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
      rw [hpos_g.1] at h1; omega
    · rintro ⟨⟨he, h1, h2⟩, hno⟩
      have hx_ne : x ≠ .inr g := by
        rintro rfl
        unfold abstractGadgetArcs at he
        simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_cons] at he
        obtain ⟨x', hx', y', hy', hEq⟩ := he
        obtain ⟨hxEq, rfl⟩ := Prod.mk.inj hEq
        subst hxEq
        exact hno ⟨y', hy', rfl⟩
      have h1' : srcPos d x < r + 1 := by
        have : srcPos d x ≠ r + 1 := fun h => hx_ne (hsrc_eq.mp h)
        omega
      refine ⟨⟨he, h1', by omega⟩, ?_⟩
      rintro ⟨x', _, hEq⟩
      obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
      rw [hpos_g.2] at h2; omega
  have hcard_in : inE.card = (stretchPred d (.inl g)).length := by
    rw [List.toFinset_card_of_nodup]
    · rw [List.length_map]
    · exact (stretchPred_nodup hd hg_tgt).map fun a b h => (Prod.mk.inj h).1
  have hcard_out : outE.card = (stretchSucc d hd (.inr g)).length := by
    rw [List.toFinset_card_of_nodup]
    · rw [List.length_map]
    · exact (stretchSucc_nodup hd hg_src).map fun a b h => (Prod.mk.inj h).2
  have h1 := Finset.card_sdiff_add_card_eq_card hin_sub
  have h2 := Finset.card_sdiff_add_card_eq_card hout_sub
  rw [hsdiff_eq, hcard_in] at h1
  rw [hcard_out] at h2
  omega

/-- Running cut value after processing a prefix list `P` starting from cut value `c`. -/
private def runCut (d : ℕ) (hd : 3 ≤ d) : ℕ → List GadgetVert → ℕ
  | c, [] => c
  | c, g :: t => runCut d hd (c + (stretchSucc d hd (.inr g)).length -
      (stretchPred d (.inl g)).length) t

private theorem runCut_append (d : ℕ) (hd : 3 ≤ d) (c : ℕ) (l₁ l₂ : List GadgetVert) :
    runCut d hd c (l₁ ++ l₂) = runCut d hd (runCut d hd c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons a t ih => exact ih _

/-- Every prefix of `gadgetVertList d` has cut cardinality equal to `runCut d hd 2`. -/
private theorem card_gadgetCut_eq_runCut {d : ℕ} (hd : 3 ≤ d) {r : ℕ}
    (hr : r ≤ (gadgetVertList d).length) :
    (gadgetCut d hd (r + 1)).card = runCut d hd 2 ((gadgetVertList d).take r) := by
  induction r with
  | zero => simpa [runCut] using card_gadgetCut_one hd
  | succ r ih =>
    have hlt : r < (gadgetVertList d).length := Nat.lt_of_succ_le hr
    have hstep := card_gadgetCut_step hd hlt
    have htake : (gadgetVertList d).take (r + 1) =
        (gadgetVertList d).take r ++ [(gadgetVertList d)[r]] := List.take_succ_eq_append_getElem hlt
    rw [htake, runCut_append, ← ih hlt.le]
    simp only [runCut]
    dsimp only at hstep
    change (gadgetCut d hd (r + 2)).card = _
    omega

/-- A segment whose vertices all have `(pred, succ) = (1, 2)` increments `runCut` by `1` per
step. -/
private theorem runCut_inc_seg {d : ℕ} (hd : 3 ≤ d) (c : ℕ) (l : List GadgetVert)
    (hl : ∀ g ∈ l, (stretchPred d (.inl g)).length = 1 ∧ (stretchSucc d hd (.inr g)).length = 2) :
    runCut d hd c l = c + l.length ∧
    ∀ k ≤ l.length, runCut d hd c (l.take k) ≤ c + l.length := by
  induction l generalizing c with
  | nil => simp [runCut]
  | cons a t ih =>
    have ⟨h1, h2⟩ := hl a (List.mem_cons_self ..)
    have hstep : c + 2 - 1 = c + 1 := by omega
    have ⟨hval, hbound⟩ := ih (c + 1) (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    refine ⟨?_, ?_⟩
    · simp only [runCut, h1, h2, hstep, hval, List.length_cons]; omega
    · intro k hk
      rcases k with _ | k'
      · simp [runCut]
      · simp only [List.take_succ_cons, runCut, h1, h2, hstep]
        have := hbound k' (Nat.le_of_succ_le_succ hk)
        rw [List.length_cons]; omega

/-- A segment whose vertices all have `(pred, succ) = (2, 1)` decrements `runCut` by `1` per
step. -/
private theorem runCut_dec_seg {d : ℕ} (hd : 3 ≤ d) (c : ℕ) (l : List GadgetVert)
    (hl : ∀ g ∈ l, (stretchPred d (.inl g)).length = 2 ∧ (stretchSucc d hd (.inr g)).length = 1)
    (hle : l.length ≤ c) :
    runCut d hd c l = c - l.length ∧
    ∀ k ≤ l.length, runCut d hd c (l.take k) ≤ c := by
  induction l generalizing c with
  | nil => simp [runCut]
  | cons a t ih =>
    have ⟨h1, h2⟩ := hl a (List.mem_cons_self ..)
    have hstep : c + 1 - 2 = c - 1 := by omega
    have ⟨hval, hbound⟩ := ih (c - 1) (fun g hg => hl g (List.mem_cons_of_mem _ hg))
      (by rw [List.length_cons] at hle; omega)
    refine ⟨?_, ?_⟩
    · simp only [runCut, h1, h2, hstep, hval, List.length_cons]; omega
    · intro k hk
      rcases k with _ | k'
      · simp [runCut]
      · simp only [List.take_succ_cons, runCut, h1, h2, hstep]
        have := hbound k' (Nat.le_of_succ_le_succ hk)
        omega

/-- Helper to bound `runCut` across an `append` of two segments. -/
private theorem runCut_append_le {d : ℕ} (hd : 3 ≤ d) {c B : ℕ} {l₁ l₂ : List GadgetVert}
    (h1 : ∀ k ≤ l₁.length, runCut d hd c (l₁.take k) ≤ B)
    (h2 : ∀ k ≤ l₂.length, runCut d hd (runCut d hd c l₁) (l₂.take k) ≤ B) :
    ∀ k ≤ (l₁ ++ l₂).length, runCut d hd c ((l₁ ++ l₂).take k) ≤ B := by
  intro k hk
  rw [List.take_append]
  by_cases hkl : k ≤ l₁.length
  · have h0 : k - l₁.length = 0 := Nat.sub_eq_zero_of_le hkl
    rw [h0, List.take_zero, List.append_nil]
    exact h1 k hkl
  · have hlt : l₁.length ≤ k := Nat.le_of_not_ge hkl
    rw [List.take_of_length_le hlt, runCut_append]
    rw [List.length_append] at hk
    exact h2 (k - l₁.length) (by omega)

private theorem w_deg_1 {d i j : ℕ} (hd : 3 ≤ d) :
    (stretchPred d (.inl (.w i j 1))).length = 1 ∧
      (stretchSucc d hd (.inr (.w i j 1))).length = 2 := by
  simp [stretchPred_w, stretchSucc_w]
  split_ifs <;> rfl

private theorem w_deg_2 {d i j : ℕ} (hd : 3 ≤ d) :
    (stretchPred d (.inl (.w i j 2))).length = 1 ∧
      (stretchSucc d hd (.inr (.w i j 2))).length = 2 := by
  simp [stretchPred_w, stretchSucc_w]
  split_ifs <;> rfl

private theorem w_deg_3 {d i j : ℕ} (hd : 3 ≤ d) (hj1 : 1 ≤ j) (hj2 : j ≤ d - 1) :
    (stretchPred d (.inl (.w i j 3))).length = 2 ∧
      (stretchSucc d hd (.inr (.w i j 3))).length = 1 := by
  refine ⟨by simp [stretchPred_w], ?_⟩
  have h12 : ¬ (3 = 1 ∨ 3 = 2) := by omega
  simp only [stretchSucc_w, h12, ↓reduceIte]
  split_ifs <;> first | rfl | omega

private theorem w_deg_4 {d i j : ℕ} (hd : 3 ≤ d) :
    (stretchPred d (.inl (.w i j 4))).length = 2 ∧
      (stretchSucc d hd (.inr (.w i j 4))).length = 1 := by
  simp [stretchPred_w, stretchSucc_w]
  split_ifs <;> rfl

/-- **Key Cut-Width Bound**: At every position along `gadgetVertList d`, at most `2 * d` gadget
arcs cross the cut (`main.tex:1571`). -/
theorem card_gadgetCut_le {d : ℕ} (hd : 3 ≤ d) {r : ℕ} (hr : r < (gadgetVertList d).length) :
    (gadgetCut d hd (r + 1)).card ≤ 2 * d := by
  rw [card_gadgetCut_eq_runCut hd hr.le]
  suffices h : ∀ k ≤ (gadgetVertList d).length, runCut d hd 2 ((gadgetVertList d).take k) ≤ 2 * d by
    exact h r hr.le
  let phase1 := (List.range (d - 2)).flatMap fun idx =>
    let i := idx + 2
    ((List.range i).map fun j0 => GadgetVert.u i (j0 + 1)) ++
    ((List.range (i - 2)).map fun j0 => GadgetVert.u' i (j0 + 2))
  let phase2 := (List.range (d - 2)).map fun j0 => GadgetVert.u d (j0 + 2)
  let phase3 := (List.range (d - 1)).flatMap fun i0 =>
    (List.range (d - 1)).flatMap fun j0 =>
      (List.range 4).map fun k0 => GadgetVert.w (i0 + 1) (j0 + 1) (k0 + 1)
  change ∀ k ≤ (phase1 ++ phase2 ++ phase3).length,
    runCut d hd 2 ((phase1 ++ phase2 ++ phase3).take k) ≤ 2 * d
  have hp1 : ∀ m ≤ d - 2,
      let seg := (List.range m).flatMap fun idx =>
        let i := idx + 2
        ((List.range i).map fun j0 => GadgetVert.u i (j0 + 1)) ++
        ((List.range (i - 2)).map fun j0 => GadgetVert.u' i (j0 + 2))
      runCut d hd 2 seg = 2 * (m + 1) ∧
      ∀ k ≤ seg.length, runCut d hd 2 (seg.take k) ≤ 2 * d := by
    intro m hm
    induction m with
    | zero => simp [runCut]; omega
    | succ m ih =>
      obtain ⟨hval, hmax⟩ := ih (Nat.le_of_succ_le hm)
      set i := m + 2
      have hi_le : i ≤ d - 1 := by omega
      let segPrev := (List.range m).flatMap fun idx =>
        let i' := idx + 2
        ((List.range i').map fun j0 => GadgetVert.u i' (j0 + 1)) ++
        ((List.range (i' - 2)).map fun j0 => GadgetVert.u' i' (j0 + 2))
      let segU := (List.range i).map fun j0 => GadgetVert.u i (j0 + 1)
      let segU' := (List.range (i - 2)).map fun j0 => GadgetVert.u' i (j0 + 2)
      have hflat : (List.range (m + 1)).flatMap (fun idx =>
          let i' := idx + 2
          ((List.range i').map fun j0 => GadgetVert.u i' (j0 + 1)) ++
          ((List.range (i' - 2)).map fun j0 => GadgetVert.u' i' (j0 + 2))) =
          segPrev ++ (segU ++ segU') := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      let segUmid := (List.range (i - 2)).map fun j0 => GadgetVert.u i (j0 + 2)
      have hsegU_eq : segU = [.u i 1] ++ segUmid ++ [.u i i] := by
        have hrange : List.range i = 0 :: ((List.range (i - 2)).map (· + 1) ++ [i - 1]) := by
          have hi2 : i = (i - 2) + 2 := by omega
          conv_lhs => rw [hi2]
          rw [List.range_succ_eq_map, List.range_succ, List.map_append, List.map_singleton]
          simp only [Nat.succ_eq_add_one]
          have hsub : i - 2 + 1 = i - 1 := by omega
          rw [hsub]
        simp only [segU, segUmid, hrange, List.map_cons, List.map_append, List.map_map,
          List.map_nil, List.cons_append, List.nil_append]
        have h1 : (fun x => GadgetVert.u i (x + 1)) ∘ (· + 1) = fun x => GadgetVert.u i (x + 2) :=
          rfl
        have h2 : i - 1 + 1 = i := by omega
        rw [h1, h2]
      have hdeg_u1 : (stretchPred d (.inl (.u i 1))).length = 1 ∧
          (stretchSucc d hd (.inr (.u i 1))).length = 2 := by
        simp only [stretchPred_u, stretchSucc_u]; split_ifs <;> simp <;> omega
      have hdeg_ui : (stretchPred d (.inl (.u i i))).length = 1 ∧
          (stretchSucc d hd (.inr (.u i i))).length = 2 := by
        simp only [stretchPred_u, stretchSucc_u]; split_ifs <;> simp <;> omega
      have hdeg_mid : ∀ g ∈ segUmid, (stretchPred d (.inl g)).length = 2 ∧
          (stretchSucc d hd (.inr g)).length = 1 := by
        intro g hg
        simp only [segUmid, List.mem_map, List.mem_range] at hg
        obtain ⟨j0, hj0, rfl⟩ := hg
        simp only [stretchPred_u, stretchSucc_u]; split_ifs <;> simp <;> omega
      have hdeg_u' : ∀ g ∈ segU', (stretchPred d (.inl g)).length = 1 ∧
          (stretchSucc d hd (.inr g)).length = 2 := by
        intro g hg
        simp only [segU', List.mem_map, List.mem_range] at hg
        obtain ⟨j0, hj0, rfl⟩ := hg
        simp [stretchPred_u', stretchSucc_u']
      have hmid := runCut_dec_seg hd (2 * (m + 1) + 1) segUmid hdeg_mid (by
        simp [segUmid]; omega)
      have hu' := runCut_inc_seg hd (2 * (m + 1) + 1 - segUmid.length + 1) segU' hdeg_u'
      have hmid_len : segUmid.length = i - 2 := by simp [segUmid]
      have hu'_len : segU'.length = i - 2 := by simp [segU']
      have hu1_val : runCut d hd (2 * (m + 1)) [.u i 1] = 2 * (m + 1) + 1 := by
        simp only [runCut, hdeg_u1.1, hdeg_u1.2]; omega
      have hui_val : runCut d hd (2 * (m + 1) + 1 - segUmid.length) [.u i i] =
          2 * (m + 1) + 1 - segUmid.length + 1 := by
        simp only [runCut, hdeg_ui.1, hdeg_ui.2]; omega
      have hblock_val : runCut d hd (2 * (m + 1)) (segU ++ segU') = 2 * (m + 2) := by
        rw [hsegU_eq, runCut_append, runCut_append, runCut_append, hu1_val, hmid.1, hui_val, hu'.1]
        omega
      have hblock_le : ∀ k ≤ (segU ++ segU').length,
          runCut d hd (2 * (m + 1)) ((segU ++ segU').take k) ≤ 2 * d := by
        rw [hsegU_eq]
        refine runCut_append_le hd (runCut_append_le hd (runCut_append_le hd ?_ ?_) ?_) ?_
        · intro k _
          rcases k with _ | k'
          · simp only [List.take_zero, runCut]; omega
          · rw [List.take_of_length_le (by simp), hu1_val]; omega
        · rw [hu1_val]
          intro k hk; exact (hmid.2 k hk).trans (by omega)
        · rw [runCut_append, hu1_val, hmid.1]
          intro k _
          rcases k with _ | k'
          · simp only [List.take_zero, runCut]; omega
          · rw [List.take_of_length_le (by simp), hui_val]; omega
        · rw [runCut_append, runCut_append, hu1_val, hmid.1, hui_val]
          intro k hk; exact (hu'.2 k hk).trans (by omega)
      refine ⟨by rw [hflat, runCut_append, hval, hblock_val], ?_⟩
      rw [hflat]
      exact runCut_append_le hd hmax (hval ▸ hblock_le)
  obtain ⟨hp1_val, hp1_le⟩ := hp1 (d - 2) le_rfl
  have hp1_eq : 2 * (d - 2 + 1) = 2 * (d - 1) := by omega
  rw [hp1_eq] at hp1_val
  have hdeg_p2 : ∀ g ∈ phase2, (stretchPred d (.inl g)).length = 2 ∧
      (stretchSucc d hd (.inr g)).length = 1 := by
    intro g hg
    simp only [phase2, List.mem_map, List.mem_range] at hg
    obtain ⟨j0, hj0, rfl⟩ := hg
    simp only [stretchPred_u, stretchSucc_u]; split_ifs <;> simp <;> omega
  have hp2 := runCut_dec_seg hd (2 * (d - 1)) phase2 hdeg_p2 (by simp [phase2]; omega)
  have hp2_val : runCut d hd (2 * (d - 1)) phase2 = d := by
    rw [hp2.1]; simp [phase2]; omega
  have hswitch : ∀ i0 j0, i0 < d - 1 → j0 < d - 1 →
      let sw := (List.range 4).map fun k0 => GadgetVert.w (i0 + 1) (j0 + 1) (k0 + 1)
      runCut d hd d sw = d ∧ ∀ k ≤ sw.length, runCut d hd d (sw.take k) ≤ 2 * d := by
    intro i0 j0 _ hj0
    have h1 := w_deg_1 (i := i0 + 1) (j := j0 + 1) hd
    have h2 := w_deg_2 (i := i0 + 1) (j := j0 + 1) hd
    have h3 := w_deg_3 (i := i0 + 1) (j := j0 + 1) hd (by omega) (by omega)
    have h4 := w_deg_4 (i := i0 + 1) (j := j0 + 1) hd
    have hsw_eq : ((List.range 4).map fun k0 => GadgetVert.w (i0 + 1) (j0 + 1) (k0 + 1)) =
        [.w (i0 + 1) (j0 + 1) 1, .w (i0 + 1) (j0 + 1) 2,
         .w (i0 + 1) (j0 + 1) 3, .w (i0 + 1) (j0 + 1) 4] := rfl
    refine ⟨?_, ?_⟩
    · rw [hsw_eq]; simp only [runCut, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]; omega
    · intro k hk
      rw [hsw_eq] at hk ⊢
      rcases k with _ | _ | _ | _ | _
      · simp only [List.take_zero, runCut]; omega
      · simp only [List.take_succ_cons, List.take_zero, runCut, h1.1, h1.2]; omega
      · simp only [List.take_succ_cons, List.take_zero, runCut, h1.1, h1.2, h2.1, h2.2]; omega
      · simp only [List.take_succ_cons, List.take_zero, runCut, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
        omega
      · simp only [List.take_succ_cons, List.take_nil, runCut, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
          h4.1, h4.2]; omega
  have hflat_preserve : ∀ {α : Type} (L : List α) (f : α → List GadgetVert),
      (∀ a ∈ L, runCut d hd d (f a) = d ∧
        ∀ k ≤ (f a).length, runCut d hd d ((f a).take k) ≤ 2 * d) →
      runCut d hd d (L.flatMap f) = d ∧
      ∀ k ≤ (L.flatMap f).length, runCut d hd d ((L.flatMap f).take k) ≤ 2 * d := by
    intro α L f hf
    induction L with
    | nil => exact ⟨rfl, fun k hk => by simp only [List.flatMap_nil, List.take_nil, runCut]; omega⟩
    | cons a t ih =>
      obtain ⟨ha_v, ha_le⟩ := hf a (List.mem_cons_self ..)
      obtain ⟨ht_v, ht_le⟩ := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
      rw [List.flatMap_cons]
      exact ⟨by rw [runCut_append, ha_v, ht_v],
        runCut_append_le hd ha_le (fun k hk => by rw [ha_v]; exact ht_le k hk)⟩
  have hp3 := hflat_preserve (List.range (d - 1))
    (fun i0 => (List.range (d - 1)).flatMap fun j0 =>
      (List.range 4).map fun k0 => GadgetVert.w (i0 + 1) (j0 + 1) (k0 + 1))
    (fun i0 hi0 => hflat_preserve (List.range (d - 1))
      (fun j0 => (List.range 4).map fun k0 => GadgetVert.w (i0 + 1) (j0 + 1) (k0 + 1))
      (fun j0 hj0 => hswitch i0 j0 (List.mem_range.mp hi0) (List.mem_range.mp hj0)))
  refine runCut_append_le hd (runCut_append_le hd hp1_le ?_) ?_
  · rw [hp1_val]
    intro k hk; exact (hp2.2 k hk).trans (by omega)
  · rw [runCut_append, hp1_val, hp2_val]
    exact hp3.2

end GadgetCutBound

/-! ### Lemma 9 (`lem:swstr`): Stretching Increases Scanwidth by at Most `2 * Δ⁺(N)` -/

section Lemma9

variable {V : Type*} [DecidableEq V]

/-- **Lemma 9 — Single-Vertex Step (`lem:swstr`, `main.tex:1540-1565`)**: Given a tree extension
`Γ` of `N` and a single stretching step `hs : StretchStep N N'` at vertex `v`, inserting
`gadgetVertList d` as a path below `v` in `Γ` yields a tree extension `Γ'` of `N'` such that:
1. `|GW^{N'}_t(Γ')| ≤ |GW^N_t(Γ)|` for every old vertex `t ∈ V(N)`, and
2. `|GW^{N'}_t(Γ')| ≤ |GW^N_v(Γ)| + 2 * outDeg_N(v)` for every new gadget vertex `t`. -/
theorem isTreeExtension_stretchStep_insertPath {N N' Γ : FinDigraph V}
    (hΓ : IsTreeExtension N Γ) (hs : StretchStep N N') :
    let P := (gadgetVertList hs.d).map hs.alloc
    have hvΓ : hs.v ∈ Γ.verts := hΓ.verts_eq.symm ▸ hs.hv
    have hnd : P.Nodup := gadgetVertList_nodup.map_on fun g₁ hg₁ g₂ hg₂ hEq =>
      hs.alloc_inj g₁ g₂ ((mem_gadgetVertList_iff hs.hd).mp hg₁)
        ((mem_gadgetVertList_iff hs.hd).mp hg₂) hEq
    have hfresh : ∀ x ∈ P, x ∉ Γ.verts := fun x hx hmem => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact hs.alloc_fresh g ((mem_gadgetVertList_iff hs.hd).mp hg) (hΓ.verts_eq ▸ hmem)
    let Γ' := insertPathBelow Γ hs.v P hvΓ hnd hfresh
    IsTreeExtension N' Γ' ∧
    (∀ t ∈ N.verts, (gwSet N' Γ' t).card ≤ (gwSet N Γ t).card) ∧
    (∀ t ∈ N'.verts, t ∉ N.verts → (gwSet N' Γ' t).card ≤ (gwSet N Γ hs.v).card + 2 * hs.d) := by
  let P := (gadgetVertList hs.d).map hs.alloc
  have hvΓ : hs.v ∈ Γ.verts := hΓ.verts_eq.symm ▸ hs.hv
  have hnd : P.Nodup := gadgetVertList_nodup.map_on fun g₁ hg₁ g₂ hg₂ hEq =>
    hs.alloc_inj g₁ g₂ ((mem_gadgetVertList_iff hs.hd).mp hg₁)
      ((mem_gadgetVertList_iff hs.hd).mp hg₂) hEq
  have hfresh : ∀ x ∈ P, x ∉ Γ.verts := fun x hx hmem => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    exact hs.alloc_fresh g ((mem_gadgetVertList_iff hs.hd).mp hg) (hΓ.verts_eq ▸ hmem)
  let Γ' := insertPathBelow Γ hs.v P hvΓ hnd hfresh
  obtain ⟨hΓ'_ot, hΓ'_v, hR_old, hR_toP, hR_fromP, hR_PP⟩ :=
    insertPathBelow_spec hΓ.isOutTree hvΓ hnd hfresh
  have hchild_mem : ∀ m : Fin hs.d, (hs.v, hs.child m) ∈ N.arcs :=
    fun m => mem_outNeighbors.mp ((hs.child_range (hs.child m)).mpr ⟨m, rfl⟩)
  have hv_eq : N'.verts = N.verts ∪ P.toFinset := by rw [hs.eq, stretchVertexWith_verts]
  have ha_eq : N'.arcs = (N.arcs \ N.outArcs hs.v) ∪
      stretchGadgetArcs hs.v hs.hd hs.child hs.alloc := by
    conv_lhs => rw [hs.eq, stretchVertexWith_arcs]
  have hP_mem_iff : ∀ g, IsGadgetVert hs.d g → hs.alloc g ∈ P := fun g hg =>
    List.mem_map.mpr ⟨g, (mem_gadgetVertList_iff hs.hd).mpr hg, rfl⟩
  have hP_get : ∀ g (hg : IsGadgetVert hs.d g),
      ∃ i : Fin P.length, P.get i = hs.alloc g ∧ i.1 = (gadgetVertList hs.d).idxOf g := by
    intro g hg
    have hlt : (gadgetVertList hs.d).idxOf g < (gadgetVertList hs.d).length :=
      List.idxOf_lt_length_of_mem ((mem_gadgetVertList_iff hs.hd).mpr hg)
    have hltP : (gadgetVertList hs.d).idxOf g < P.length := by simpa [P] using hlt
    refine ⟨⟨(gadgetVertList hs.d).idxOf g, hltP⟩, ?_, rfl⟩
    simp [P, List.getElem_idxOf hlt]
  have hΓ'_te : IsTreeExtension N' Γ' := by
    refine ⟨hΓ'_ot, by rw [hΓ'_v, hΓ.verts_eq, hv_eq], fun e he => ?_⟩
    rw [ha_eq, Finset.mem_union, mem_stretchGadgetArcs_iff] at he
    rcases he with h1 | ⟨x, y, hx, hy, rfl⟩
    · have hN := (Finset.mem_sdiff.mp h1).1
      have hst := hΓ.arc_strictReaches e hN
      exact ⟨(hR_old e.1 (hΓ.verts_eq.symm ▸ N.fst_mem_verts hN)
        e.2 (hΓ.verts_eq.symm ▸ N.snd_mem_verts hN)).mpr hst.reaches, hst.ne⟩
    · have hy_val := stretchSucc_valid hs.hd hx hy
      rcases x with ⟨⟩ | g₁ <;> rcases y with g₂ | m
      · simp only [mapSrc_inl, mapTgt_inl]
        exact ⟨(hR_toP hs.v hvΓ (hs.alloc g₂) (hP_mem_iff g₂ hy_val)).mpr (reaches_refl hvΓ),
          fun h => hs.alloc_fresh g₂ hy_val (h ▸ hs.hv)⟩
      · have hst := hΓ.arc_strictReaches (hs.v, hs.child m) (hchild_mem m)
        exact ⟨(hR_old hs.v hvΓ (hs.child m)
          (hΓ.verts_eq.symm ▸ N.snd_mem_verts (hchild_mem m))).mpr hst.reaches, hst.ne⟩
      · simp only [mapSrc_inr, mapTgt_inl]
        obtain ⟨i₁, hi₁_eq, hi₁_idx⟩ := hP_get g₁ hx
        obtain ⟨i₂, hi₂_eq, hi₂_idx⟩ := hP_get g₂ hy_val
        have hlt := idxOf_lt_of_rank_lt hs.hd hx hy_val (gadgetRank_lt_of_arc hs.hd hx hy)
        refine ⟨by rw [← hi₁_eq, ← hi₂_eq, hR_PP]; omega, fun h => ?_⟩
        have := hs.alloc_inj g₁ g₂ hx hy_val h; subst this; omega
      · simp only [mapSrc_inr, mapTgt_inr]
        have hst := hΓ.arc_strictReaches (hs.v, hs.child m) (hchild_mem m)
        exact ⟨(hR_fromP (hs.alloc g₁) (hP_mem_iff g₁ hx) (hs.child m)
          (hΓ.verts_eq.symm ▸ N.snd_mem_verts (hchild_mem m))).mpr hst,
          fun h => hs.alloc_fresh g₁ hx (h ▸ N.snd_mem_verts (hchild_mem m))⟩
  -- Part 1: for every old vertex `t ∈ N.verts`, `|GW^{N'}_t(Γ')| ≤ |GW^N_t(Γ)|`.
  have hold_le : ∀ t ∈ N.verts, (gwSet N' Γ' t).card ≤ (gwSet N Γ t).card := by
    intro t htN
    have htΓ : t ∈ Γ.verts := hΓ.verts_eq.symm ▸ htN
    let f : V × V → V × V := fun e => if e.1 ∈ N.verts then e else (hs.v, e.2)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro e he
      obtain ⟨heN', h1, h2⟩ := mem_gwSet.mp he
      simp only [Finset.mem_coe, mem_gwSet, f]
      rw [ha_eq, Finset.mem_union, mem_stretchGadgetArcs_iff] at heN'
      rcases heN' with hN' | ⟨x, y, hx, hy, rfl⟩
      · have hN := (Finset.mem_sdiff.mp hN').1
        have he1N : e.1 ∈ N.verts := N.fst_mem_verts hN
        simp only [he1N, ↓reduceIte]
        exact ⟨hN, ⟨(hR_old e.1 (hΓ.verts_eq.symm ▸ he1N) t htΓ).mp h1.reaches, h1.ne⟩,
          (hR_old t htΓ e.2 (hΓ.verts_eq.symm ▸ N.snd_mem_verts hN)).mp h2⟩
      · have hy_val := stretchSucc_valid hs.hd hx hy
        rcases x with ⟨⟩ | g₁ <;> rcases y with g₂ | m
        · exfalso
          have htv := (hR_toP t htΓ (hs.alloc g₂) (hP_mem_iff g₂ hy_val)).mp h2
          have hvt := (hR_old hs.v hvΓ t htΓ).mp h1.reaches
          exact h1.ne (hΓ.isOutTree.isDAG.antisymm_reaches hvt htv)
        · exfalso; simp [stretchSucc_root] at hy
        · exfalso
          have hvt := (hR_fromP (hs.alloc g₁) (hP_mem_iff g₁ hx) t htΓ).mp h1.reaches
          have htv := (hR_toP t htΓ (hs.alloc g₂) (hP_mem_iff g₂ hy_val)).mp h2
          exact hΓ.isOutTree.isDAG.not_reaches_of_strictReaches hvt htv
        · have hng : hs.alloc g₁ ∉ N.verts := hs.alloc_fresh g₁ hx
          simp only [mapSrc_inr, mapTgt_inr, hng, ↓reduceIte]
          exact ⟨hchild_mem m,
            (hR_fromP (hs.alloc g₁) (hP_mem_iff g₁ hx) t htΓ).mp h1.reaches,
            (hR_old t htΓ (hs.child m)
              (hΓ.verts_eq.symm ▸ N.snd_mem_verts (hchild_mem m))).mp h2⟩
    · intro e₁ he₁ e₂ he₂ hfeq
      have hN'1 := (mem_gwSet.mp he₁).1
      have hN'2 := (mem_gwSet.mp he₂).1
      dsimp only [f] at hfeq
      by_cases h1 : e₁.1 ∈ N.verts <;> by_cases h2 : e₂.1 ∈ N.verts
      · simp only [h1, h2, ↓reduceIte] at hfeq; exact hfeq
      · simp only [h1, h2, ↓reduceIte] at hfeq
        exfalso
        have he1_v : e₁.1 = hs.v := congrArg Prod.fst hfeq
        have he2_2N : e₂.2 ∈ N.verts := by
          rw [ha_eq, Finset.mem_union, mem_stretchGadgetArcs_iff] at hN'2
          rcases hN'2 with hN2 | ⟨x, y, hx, hy, hEq⟩
          · exact absurd (N.fst_mem_verts (Finset.mem_sdiff.mp hN2).1) h2
          · subst hEq; rcases y with g | m
            · exfalso
              have htv := (hR_toP t htΓ (hs.alloc g)
                (hP_mem_iff g (stretchSucc_valid hs.hd hx hy))).mp (mem_gwSet.mp he₂).2.2
              rcases x with ⟨⟩ | g₁
              · exact h2 hs.hv
              · exact hΓ.isOutTree.isDAG.not_reaches_of_strictReaches
                  ((hR_fromP (hs.alloc g₁) (hP_mem_iff g₁ hx) t htΓ).mp
                    (mem_gwSet.mp he₂).2.1.reaches) htv
            · exact N.snd_mem_verts (hchild_mem m)
        rw [ha_eq, Finset.mem_union, mem_stretchGadgetArcs_iff] at hN'1
        rcases hN'1 with hN1 | ⟨x, y, hx, hy, hEq⟩
        · exact (Finset.mem_sdiff.mp hN1).2
            (mem_outArcs.mpr ⟨(Finset.mem_sdiff.mp hN1).1, he1_v⟩)
        · subst hEq
          rcases x with ⟨⟩ | g₁
          · simp only [stretchSucc_root, List.mem_cons, List.not_mem_nil, or_false] at hy
            have hsnd := congrArg Prod.snd hfeq
            rcases hy with rfl | rfl <;>
              (simp only [mapTgt_inl] at hsnd;
               exact hs.alloc_fresh _ (by simp only [isGadgetVert_u]; have := hs.hd; omega)
                 (hsnd ▸ he2_2N))
          · simp only [mapSrc_inr] at he1_v
            exact hs.alloc_fresh g₁ hx (he1_v ▸ hs.hv)
      · simp only [h1, h2, ↓reduceIte] at hfeq
        exfalso
        have he2_v : e₂.1 = hs.v := (congrArg Prod.fst hfeq).symm
        have he1_2N : e₁.2 ∈ N.verts := by
          rw [ha_eq, Finset.mem_union, mem_stretchGadgetArcs_iff] at hN'1
          rcases hN'1 with hN1 | ⟨x, y, hx, hy, hEq⟩
          · exact absurd (N.fst_mem_verts (Finset.mem_sdiff.mp hN1).1) h1
          · subst hEq; rcases y with g | m
            · exfalso
              have htv := (hR_toP t htΓ (hs.alloc g)
                (hP_mem_iff g (stretchSucc_valid hs.hd hx hy))).mp (mem_gwSet.mp he₁).2.2
              rcases x with ⟨⟩ | g₁
              · exact h1 hs.hv
              · exact hΓ.isOutTree.isDAG.not_reaches_of_strictReaches
                  ((hR_fromP (hs.alloc g₁) (hP_mem_iff g₁ hx) t htΓ).mp
                    (mem_gwSet.mp he₁).2.1.reaches) htv
            · exact N.snd_mem_verts (hchild_mem m)
        rw [ha_eq, Finset.mem_union, mem_stretchGadgetArcs_iff] at hN'2
        rcases hN'2 with hN2 | ⟨x, y, hx, hy, hEq⟩
        · exact (Finset.mem_sdiff.mp hN2).2
            (mem_outArcs.mpr ⟨(Finset.mem_sdiff.mp hN2).1, he2_v⟩)
        · subst hEq
          rcases x with ⟨⟩ | g₁
          · simp only [stretchSucc_root, List.mem_cons, List.not_mem_nil, or_false] at hy
            have hsnd := congrArg Prod.snd hfeq
            rcases hy with rfl | rfl <;>
              (simp only [mapTgt_inl] at hsnd;
               exact hs.alloc_fresh _ (by simp only [isGadgetVert_u]; have := hs.hd; omega)
                 (hsnd.symm ▸ he1_2N))
          · simp only [mapSrc_inr] at he2_v
            exact hs.alloc_fresh g₁ hx (he2_v ▸ hs.hv)
      · simp only [h1, h2, ↓reduceIte] at hfeq
        have h2eq : e₁.2 = e₂.2 := (Prod.mk.inj hfeq).2
        have hexit : ∀ {e}, e ∈ gwSet N' Γ' t → e.1 ∉ N.verts →
            ∃ (m : Fin hs.d) (g : GadgetVert), IsGadgetVert hs.d g ∧
              Sum.inr g ∈ stretchPred hs.d (.inr m) ∧ e = (hs.alloc g, hs.child m) := by
          intro e he hnotN
          have heN' := (mem_gwSet.mp he).1
          rw [ha_eq, Finset.mem_union, mem_stretchGadgetArcs_iff] at heN'
          rcases heN' with hN | ⟨x, y, hx, hy, hEq⟩
          · exact absurd (N.fst_mem_verts (Finset.mem_sdiff.mp hN).1) hnotN
          · subst hEq
            rcases x with ⟨⟩ | g
            · exact absurd hs.hv hnotN
            · rcases y with g' | m
              · exfalso
                have htv := (hR_toP t htΓ (hs.alloc g')
                  (hP_mem_iff g' (stretchSucc_valid hs.hd hx hy))).mp (mem_gwSet.mp he).2.2
                exact hΓ.isOutTree.isDAG.not_reaches_of_strictReaches
                  ((hR_fromP (hs.alloc g) (hP_mem_iff g hx) t htΓ).mp
                    (mem_gwSet.mp he).2.1.reaches) htv
              · exact ⟨m, g, hx,
                  (mem_stretchSucc_iff_mem_stretchPred hs.hd (x := .inr g) (y := .inr m)
                    hx trivial).mp hy, rfl⟩
        obtain ⟨m₁, g₁, _, hp1, rfl⟩ := hexit he₁ h1
        obtain ⟨m₂, g₂, _, hp2, rfl⟩ := hexit he₂ h2
        have hmEq : m₁ = m₂ := hs.child_inj h2eq
        subst hmEq
        obtain ⟨p0, hp0⟩ := List.length_eq_one_iff.mp (child_pred_length m₁)
        rw [hp0, List.mem_singleton] at hp1 hp2
        have hgEq : g₁ = g₂ := Sum.inr.inj (hp1.trans hp2.symm)
        rw [hgEq]
  -- Part 2: for every new gadget vertex `t = alloc g`, `|GW^{N'}_t(Γ')| ≤ |GW^N_v(Γ)| + 2 * d`.
  have hnew_le : ∀ t ∈ N'.verts, t ∉ N.verts →
      (gwSet N' Γ' t).card ≤ (gwSet N Γ hs.v).card + 2 * hs.d := by
    intro t htN' htNotN
    rw [hv_eq, Finset.mem_union] at htN'
    have htP : t ∈ P := List.mem_toFinset.mp (htN'.resolve_left htNotN)
    obtain ⟨g, hg_mem, rfl⟩ := List.mem_map.mp htP
    have hg : IsGadgetVert hs.d g := (mem_gadgetVertList_iff hs.hd).mp hg_mem
    set r := (gadgetVertList hs.d).idxOf g
    have hr_lt : r < (gadgetVertList hs.d).length := List.idxOf_lt_length_of_mem hg_mem
    obtain ⟨ir, hir_eq, hir_idx⟩ := hP_get g hg
    let oldPart := (gwSet N' Γ' (hs.alloc g)).filter fun e => e ∈ N.arcs \ N.outArcs hs.v
    let gadPart := (gwSet N' Γ' (hs.alloc g)).filter fun e => e ∉ N.arcs \ N.outArcs hs.v
    have hcard_split : (gwSet N' Γ' (hs.alloc g)).card = oldPart.card + gadPart.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hold_sub : oldPart ⊆ gwSet N Γ hs.v := by
      intro e he
      obtain ⟨he_gw, he_sdiff⟩ := Finset.mem_filter.mp he
      obtain ⟨_, h1, h2⟩ := mem_gwSet.mp he_gw
      obtain ⟨heN, hno⟩ := Finset.mem_sdiff.mp he_sdiff
      have he1_ne_v : e.1 ≠ hs.v := fun hv1 => hno (mem_outArcs.mpr ⟨heN, hv1⟩)
      have h1v := (hR_toP e.1 (hΓ.verts_eq.symm ▸ N.fst_mem_verts heN)
        (hs.alloc g) htP).mp h1.reaches
      have h2v := (hR_fromP (hs.alloc g) htP e.2
        (hΓ.verts_eq.symm ▸ N.snd_mem_verts heN)).mp h2
      exact mem_gwSet.mpr ⟨heN, ⟨h1v, he1_ne_v⟩, h2v.reaches⟩
    have hgad_sub : gadPart ⊆ (gadgetCut hs.d hs.hd (r + 1)).image
        fun p => (mapSrc hs.v hs.alloc p.1, mapTgt hs.alloc hs.child p.2) := by
      intro e he
      obtain ⟨he_gw, he_not_old⟩ := Finset.mem_filter.mp he
      obtain ⟨heN', h1, h2⟩ := mem_gwSet.mp he_gw
      rw [ha_eq, Finset.mem_union] at heN'
      have heG := heN'.resolve_left he_not_old
      obtain ⟨x, y, hx, hy, rfl⟩ := (mem_stretchGadgetArcs_iff hs.hd).mp heG
      rw [Finset.mem_image]
      refine ⟨(x, y), Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, rfl⟩
      · unfold abstractGadgetArcs
        simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, List.mem_cons]
        rcases x with ⟨⟩ | g₁
        · exact ⟨.inl (), Or.inl rfl, y, hy, rfl⟩
        · exact ⟨.inr g₁, Or.inr ⟨g₁, (mem_gadgetVertList_iff hs.hd).mpr hx, rfl⟩, y, hy, rfl⟩
      · rcases x with ⟨⟩ | g₁
        · simp [srcPos]
        · obtain ⟨i₁, hi₁_eq, hi₁_idx⟩ := hP_get g₁ hx
          have hle := (hR_PP i₁ ir).mp (by rw [hi₁_eq, hir_eq]; exact h1.reaches)
          have hne : i₁.1 ≠ ir.1 := fun h => h1.ne (by
            simp only [mapSrc_inr]; rw [← hi₁_eq, ← hir_eq]; exact congrArg P.get (Fin.ext h))
          simp only [srcPos]; omega
      · have hy_val := stretchSucc_valid hs.hd hx hy
        rcases y with g₂ | m
        · obtain ⟨i₂, hi₂_eq, hi₂_idx⟩ := hP_get g₂ hy_val
          have hle := (hR_PP ir i₂).mp (by rw [hir_eq, hi₂_eq]; exact h2)
          simp only [tgtPos]; omega
        · simp only [tgtPos]; omega
    have h1_card : oldPart.card ≤ (gwSet N Γ hs.v).card := Finset.card_le_card hold_sub
    have h2_card : gadPart.card ≤ 2 * hs.d :=
      (Finset.card_le_card hgad_sub).trans
        (Finset.card_image_le.trans (card_gadgetCut_le hs.hd hr_lt))
    omega
  exact ⟨hΓ'_te, hold_le, hnew_le⟩

/-- **Lemma 9 — Tree Extension Bound (`lem:swstr`, `main.tex:1567-1573`)**: For any DAG `N`, tree
extension `Γ` of `N`, and stretched network `N'` (`IsStretched N' N`), there exists a tree
extension `Γ'` of `N'` with `sw_{N'}(Γ') ≤ sw_N(Γ) + 2 * Δ⁺(N)`. -/
theorem exists_treeExtension_isStretched_le {N N' Γ : FinDigraph V}
    (hΓ : IsTreeExtension N Γ) (hstr : IsStretched N' N) :
    ∃ Γ' : FinDigraph V, IsTreeExtension N' Γ' ∧
      scanwidthOf N' Γ' ≤ scanwidthOf N Γ + 2 * N.maxOutDeg := by
  have hsteps := hstr.steps
  clear hstr
  suffices h : ∃ Γ' : FinDigraph V, IsTreeExtension N' Γ' ∧
      (∀ t ∈ N.verts, (gwSet N' Γ' t).card ≤ (gwSet N Γ t).card) ∧
      (∀ t ∈ N'.verts, (gwSet N' Γ' t).card ≤ scanwidthOf N Γ + 2 * N.maxOutDeg) ∧
      (∀ t ∈ N.verts, N'.outDeg t ≤ N.outDeg t) by
    obtain ⟨Γ', hΓ', _, hbound, _⟩ := h
    exact ⟨Γ', hΓ', scanwidthOf_le_iff.mpr fun t ht => hbound t (hΓ'.verts_eq ▸ ht)⟩
  induction hsteps with
  | refl =>
    exact ⟨Γ, hΓ, fun _ _ => le_rfl,
      fun t ht => (card_gwSet_le_scanwidthOf (hΓ.verts_eq.symm ▸ ht)).trans (Nat.le_add_right _ _),
      fun _ _ => le_rfl⟩
  | @tail M₁ M₂ h1 hstep_ne ih =>
    obtain ⟨hstep⟩ := hstep_ne
    obtain ⟨Γ₁, hΓ₁, hold₁, hbound₁, hout₁⟩ := ih
    have hres := isTreeExtension_stretchStep_insertPath hΓ₁ hstep
    obtain ⟨hΓ₂, hold₂, hnew₂⟩ := hres
    have hM₁_sub : N.verts ⊆ M₁.verts := by
      clear hstep Γ₁ hΓ₁ hold₁ hbound₁ hout₁ hΓ₂ hold₂ hnew₂
      induction h1 with
      | refl => exact Finset.Subset.refl _
      | tail _ hs_ne ih1 =>
        obtain ⟨hs⟩ := hs_ne
        exact Finset.Subset.trans ih1 fun z hz => by
          rw [hs.eq, stretchVertexWith_verts]; exact Finset.mem_union_left _ hz
    -- Every vertex of `M₁` with `outDeg ≥ 3` must belong to `N.verts`.
    have hv_in_N : hstep.v ∈ N.verts := by
      have hv_ge3 : 3 ≤ M₁.outDeg hstep.v := by rw [← hstep.d_eq_outDeg]; exact hstep.hd
      have hnew_le2 : ∀ {A B : FinDigraph V}, Relation.ReflTransGen IsStretchStep A B →
          ∀ z ∈ B.verts, z ∉ A.verts → B.outDeg z ≤ 2 := by
        intro A B h
        induction h with
        | refl => intro z hz hnot; exact absurd hz hnot
        | tail _ hs_ne ih' =>
          obtain ⟨hs⟩ := hs_ne
          intro z hz hnot
          have ⟨houtv, _, hother, hg_deg, _, _⟩ := hs.preserves
          rw [hs.eq, stretchVertexWith_verts, Finset.mem_union] at hz
          rcases hz with hz1 | hzg
          · by_cases hzv : z = hs.v
            · rw [hzv, houtv]
            · rw [(hother z hz1 hzv).2]; exact ih' z hz1 hnot
          · simp only [List.mem_toFinset, List.mem_map] at hzg
            obtain ⟨g, hg, rfl⟩ := hzg
            rcases hg_deg g ((mem_gadgetVertList_iff hs.hd).mp hg) with ⟨_, ho⟩ | ⟨_, ho⟩ <;> omega
      by_contra hnot
      have := hnew_le2 h1 hstep.v hstep.hv hnot
      omega
    have hd_le : hstep.d ≤ N.maxOutDeg := by
      rw [hstep.d_eq_outDeg]
      exact (hout₁ hstep.v hv_in_N).trans (outDeg_le_maxOutDeg hv_in_N)
    refine ⟨_, hΓ₂, fun t ht => (hold₂ t (hM₁_sub ht)).trans (hold₁ t ht), ?_, ?_⟩
    · intro t ht
      by_cases htM₁ : t ∈ M₁.verts
      · exact (hold₂ t htM₁).trans (hbound₁ t htM₁)
      · have h1' := hnew₂ t ht htM₁
        have h2' := hold₁ hstep.v hv_in_N
        have h3' := card_gwSet_le_scanwidthOf (D := N) (hΓ.verts_eq.symm ▸ hv_in_N)
        omega
    · intro t ht
      have ⟨houtv, _, hother, _, _, _⟩ := hstep.preserves
      by_cases htv : t = hstep.v
      · rw [htv, houtv]
        have := hstep.d_eq_outDeg; have := hstep.hd; have := hout₁ hstep.v hv_in_N; omega
      · rw [(hother t (hM₁_sub ht) htv).2]; exact hout₁ t ht

/-- **Lemma 9 (`lem:swstr`, `main.tex:1065-1068`)**: For any network `N` and any stretched network
`N'` (`IsStretched N' N`), `sw(N') ≤ sw(N) + 2 * Δ⁺(N)`. -/
theorem scanwidth_le_of_isStretched {N N' : FinDigraph V} (hN : N.IsNetwork)
    (hstr : IsStretched N' N) :
    scanwidth N' ≤ scanwidth N + 2 * N.maxOutDeg := by
  obtain ⟨Γ, hΓ, hsw⟩ := exists_treeExtension_scanwidth hN.isDAG.exists_isTreeExtension
  obtain ⟨Γ', hΓ', hle⟩ := exists_treeExtension_isStretched_le hΓ hstr
  exact (scanwidth_le_scanwidthOf hΓ').trans (hsw ▸ hle)

/-- Corollary of Lemma 9 for the canonical `stretchNetwork N`. -/
theorem scanwidth_stretchNetwork_le [Infinite V] {N : FinDigraph V} (hN : N.IsNetwork) :
    scanwidth (stretchNetwork N) ≤ scanwidth N + 2 * N.maxOutDeg :=
  scanwidth_le_of_isStretched hN (isStretched_stretchNetwork N)

end Lemma9

end Papers.arxiv_2511_20771
