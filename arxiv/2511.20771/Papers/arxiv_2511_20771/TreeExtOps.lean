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

import Mathlib.Tactic.Linarith

/-!
# Tree Extension Contraction, Suppression, Root Deletion, and `addRoot`

Elementary graph and tree-extension operations used in excess-leaf pruning and the reduction to
`BinNetSetup` (`main.tex:1092-1097`):
* `contractVert`: contracts a non-root vertex of an out-tree into its parent, preserving
  reachability on remaining vertices.
* `deleteVert_contractVert_treeExt` (Rule A): deleting a non-root vertex from `N` and contracting
  it in `Γ` preserves `IsTreeExtension` and `scanwidthOf ≤`.
* `suppressVert`, `suppressVert_contractVert_treeExt`, `firmlyDisplays_suppressVert_iff` (Rule B):
  suppressing a `(1, 1)` vertex (collapsing parallel arcs if present) preserves `IsTreeExtension`,
  `scanwidthOf ≤`, and `FirmlyDisplays`.
* `deleteRoot_spec` (Rule C): deleting an out-degree-1 root from both `N` and `Γ` preserves
  `IsDAG`, `IsRooted`, `IsTreeExtension`, `scanwidthOf ≤`, and `FirmlyDisplays`.
* `addRoot_treeExt`: attaching a fresh root `ρ` to `(N, Γ)` preserves `IsTreeExtension` with
  `scanwidthOf ≤ max 1 (scanwidthOf N Γ)`.
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

variable {V : Type*} [DecidableEq V]

/-! ### Contracting a Non-Root Vertex in an Out-Tree / Tree Extension -/

/-- Contract a non-root vertex `v` of an out-tree `Γ` into its parent `p`, reparenting all children
of `v` to `p`. -/
@[expose] noncomputable def contractVert (Γ : FinDigraph V) (hΓ : Γ.IsOutTree) (v : V)
    (hv : v ∈ Γ.verts) (hne : v ≠ Γ.root hΓ.isRooted) : FinDigraph V where
  verts := Γ.verts.erase v
  arcs :=
    (Γ.arcs.filter fun e => e.1 ≠ v ∧ e.2 ≠ v) ∪
      ((Γ.outNeighbors v).image fun c => (hΓ.parent hv hne, c))
  fst_mem_verts {a b} h := by
    rcases Finset.mem_union.mp h with h1 | h2
    · obtain ⟨ha, hne1, _⟩ := Finset.mem_filter.mp h1
      exact Finset.mem_erase.mpr ⟨hne1, Γ.fst_mem_verts ha⟩
    · obtain ⟨c, _, hEq⟩ := Finset.mem_image.mp h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hp := hΓ.parent_arc hv hne
      exact Finset.mem_erase.mpr ⟨Γ.loopless hp, Γ.fst_mem_verts hp⟩
  snd_mem_verts {a b} h := by
    rcases Finset.mem_union.mp h with h1 | h2
    · obtain ⟨ha, _, hne2⟩ := Finset.mem_filter.mp h1
      exact Finset.mem_erase.mpr ⟨hne2, Γ.snd_mem_verts ha⟩
    · obtain ⟨c, hc, hEq⟩ := Finset.mem_image.mp h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      have hvc := mem_outNeighbors.mp hc
      exact Finset.mem_erase.mpr ⟨(Γ.loopless hvc).symm, Γ.snd_mem_verts hvc⟩
  loopless {a b} h := by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact Γ.loopless (Finset.mem_filter.mp h1).1
    · obtain ⟨c, hc, hEq⟩ := Finset.mem_image.mp h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      intro hloop
      have hp := hΓ.parent_arc hv hne
      have hvc := mem_outNeighbors.mp hc
      exact hΓ.isDAG.acyclic (hΓ.parent hv hne)
        (Relation.TransGen.head hp (Relation.TransGen.single (hloop ▸ hvc)))

theorem contractVert_verts {Γ : FinDigraph V} (hΓ : Γ.IsOutTree) {v : V} (hv : v ∈ Γ.verts)
    (hne : v ≠ Γ.root hΓ.isRooted) :
    (contractVert Γ hΓ v hv hne).verts = Γ.verts.erase v :=
  rfl

/-- Arc set of `contractVert`. -/
theorem contractVert_arcs {Γ : FinDigraph V} (hΓ : Γ.IsOutTree) {v : V} (hv : v ∈ Γ.verts)
    (hne : v ≠ Γ.root hΓ.isRooted) :
    (contractVert Γ hΓ v hv hne).arcs =
      (Γ.arcs.filter fun e => e.1 ≠ v ∧ e.2 ≠ v) ∪
        ((Γ.outNeighbors v).image fun c => (hΓ.parent hv hne, c)) :=
  rfl

theorem contractVert_spec {Γ : FinDigraph V} (hΓ : Γ.IsOutTree) {v : V} (hv : v ∈ Γ.verts)
    (hne : v ≠ Γ.root hΓ.isRooted) :
    let Γ' := contractVert Γ hΓ v hv hne
    Γ'.IsOutTree ∧
    (∀ hR' : Γ'.IsRooted, Γ'.root hR' = Γ.root hΓ.isRooted) ∧
    (∀ a ∈ Γ.verts.erase v, ∀ b ∈ Γ.verts.erase v, Γ'.Reaches a b ↔ Γ.Reaches a b) := by
  intro Γ'
  set p := hΓ.parent hv hne
  have hpv : (p, v) ∈ Γ.arcs := hΓ.parent_arc hv hne
  have hΓ'_to_Γ : ∀ {a b}, Relation.TransGen Γ'.toDigraph.Adj a b →
      Relation.TransGen Γ.toDigraph.Adj a b := by
    intro a b hab
    induction hab with
    | single h =>
      rcases Finset.mem_union.mp h with h1 | h2
      · exact Relation.TransGen.single (Finset.mem_filter.mp h1).1
      · obtain ⟨c, hc, hEq⟩ := Finset.mem_image.mp h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact Relation.TransGen.head hpv (Relation.TransGen.single (mem_outNeighbors.mp hc))
    | tail _ h ih =>
      rcases Finset.mem_union.mp h with h1 | h2
      · exact ih.tail (Finset.mem_filter.mp h1).1
      · obtain ⟨c, hc, hEq⟩ := Finset.mem_image.mp h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact (ih.tail hpv).tail (mem_outNeighbors.mp hc)
  have hr_mem : Γ.root hΓ.isRooted ∈ Γ'.verts :=
    Finset.mem_erase.mpr ⟨hne.symm, Γ.root_mem_verts hΓ.isRooted⟩
  have hΓ'_dag : Γ'.IsDAG := ⟨⟨Γ.root hΓ.isRooted, hr_mem⟩, fun x hx =>
    hΓ.isDAG.acyclic x (hΓ'_to_Γ hx)⟩
  have hΓ'_in : ∀ z ∈ Γ'.verts, Γ'.inNeighbors z =
      if (v, z) ∈ Γ.arcs then {p} else Γ.inNeighbors z := by
    intro z hz
    obtain ⟨hzv, hzΓ⟩ := Finset.mem_erase.mp hz
    ext a
    simp only [Γ', contractVert, mem_inNeighbors, Finset.mem_union, Finset.mem_filter,
      Finset.mem_image, Prod.mk.injEq]
    split_ifs with hvz
    · simp only [Finset.mem_singleton]
      have hz_uniq : ∀ u, (u, z) ∈ Γ.arcs → u = v := fun u hu => by
        have hznr : z ≠ Γ.root hΓ.isRooted := fun hr =>
          (inDeg_eq_zero_iff.mp (Γ.inDeg_root hΓ.isRooted)) v (hr ▸ hvz)
        exact (hΓ.eq_parent hzΓ hznr hu).trans (hΓ.eq_parent hzΓ hznr hvz).symm
      constructor
      · rintro (⟨haz, hav, _⟩ | ⟨_, _, rfl, _⟩)
        · exact absurd (hz_uniq a haz) hav
        · rfl
      · rintro rfl; exact Or.inr ⟨z, mem_outNeighbors.mpr hvz, rfl, rfl⟩
    · simp only [mem_inNeighbors]
      constructor
      · rintro (⟨haz, _, _⟩ | ⟨c, hc, _, hcz⟩)
        · exact haz
        · exact absurd (hcz ▸ mem_outNeighbors.mp hc) hvz
      · intro haz
        have hav : a ≠ v := fun h => hvz (h ▸ haz)
        exact Or.inl ⟨haz, hav, hzv⟩
  have hΓ'_in_root : Γ'.inDeg (Γ.root hΓ.isRooted) = 0 := by
    have hno : (v, Γ.root hΓ.isRooted) ∉ Γ.arcs :=
      inDeg_eq_zero_iff.mp (Γ.inDeg_root hΓ.isRooted) v
    rw [inDeg, hΓ'_in _ hr_mem]; simp only [hno, ↓reduceIte]; exact Γ.inDeg_root hΓ.isRooted
  have hΓ'_root : Γ'.IsRooted := by
    refine ⟨Γ.root hΓ.isRooted, ⟨hr_mem, hΓ'_in_root⟩, fun r ⟨hr, hrin⟩ => ?_⟩
    rw [inDeg, hΓ'_in r hr] at hrin
    split_ifs at hrin with hvr
    · rw [Finset.card_singleton] at hrin; omega
    · exact Γ.eq_root_of_isRoot hΓ.isRooted ⟨Finset.mem_of_mem_erase hr, hrin⟩
  have hΓ'_root_eq : ∀ hR' : Γ'.IsRooted, Γ'.root hR' = Γ.root hΓ.isRooted := fun hR' =>
    (Γ'.eq_root_of_isRoot hR' ⟨hr_mem, hΓ'_in_root⟩).symm
  have hΓ'_ot : Γ'.IsOutTree := by
    refine ⟨hΓ'_dag, hΓ'_root, fun z hz => ?_⟩
    rw [inDeg, hΓ'_in z hz]
    split_ifs
    · simp
    · exact hΓ.inDeg_le_one z (Finset.mem_of_mem_erase hz)
  have hreach_iff : ∀ a ∈ Γ.verts.erase v, ∀ b ∈ Γ.verts.erase v,
      Γ'.Reaches a b ↔ Γ.Reaches a b := by
    intro a ha b hb
    constructor
    · intro h
      refine ⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb, ?_⟩
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp h.path with rfl | ht
      · exact .refl
      · exact (hΓ'_to_Γ ht).to_reflTransGen
    · intro h
      refine ⟨ha, hb, ?_⟩
      have huniq_v : ∀ u, (u, v) ∈ Γ.arcs → u = p := fun u hu => hΓ.eq_parent hv hne hu
      have hwalk : ∀ {x y : V}, Relation.ReflTransGen Γ.toDigraph.Adj x y →
          x ≠ v →
          (y ≠ v → Relation.ReflTransGen Γ'.toDigraph.Adj x y) ∧
          (y = v → Relation.ReflTransGen Γ'.toDigraph.Adj x p) := by
        intro x y hxy hxv
        induction hxy with
        | refl => exact ⟨fun _ => .refl, fun h => absurd h hxv⟩
        | @tail u w _ huw ih =>
          by_cases huv : u = v
          · subst u
            have hwv : w ≠ v := (Γ.loopless huw).symm
            have hpw : (p, w) ∈ Γ'.arcs :=
              Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨w, mem_outNeighbors.mpr huw, rfl⟩)
            exact ⟨fun _ => (ih.2 rfl).tail hpw, fun h => absurd h hwv⟩
          · refine ⟨fun hwv => (ih.1 huv).tail
                (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huw, huv, hwv⟩)),
              fun hwv => ?_⟩
            have hup : u = p := huniq_v u (hwv ▸ huw)
            exact hup ▸ ih.1 huv
      exact (hwalk h.path (Finset.mem_erase.mp ha).1).1 (Finset.mem_erase.mp hb).1
  exact ⟨hΓ'_ot, hΓ'_root_eq, hreach_iff⟩

/-- Rule A on tree extensions: deleting a non-root vertex `u` from `N` and contracting `u` in `Γ`
preserves `IsTreeExtension` and never increases `scanwidthOf`. -/
theorem deleteVert_contractVert_treeExt {N Γ : FinDigraph V} (hΓ : IsTreeExtension N Γ)
    {u : V} (hu : u ∈ Γ.verts) (hne : u ≠ Γ.root hΓ.isOutTree.isRooted) :
    let Γ' := contractVert Γ hΓ.isOutTree u hu hne
    IsTreeExtension (N.deleteVert u) Γ' ∧ scanwidthOf (N.deleteVert u) Γ' ≤ scanwidthOf N Γ := by
  intro Γ'
  obtain ⟨hΓ'_ot, _, hreach⟩ := contractVert_spec hΓ.isOutTree hu hne
  have hv_eq : Γ'.verts = (N.deleteVert u).verts := by
    simp only [Γ', contractVert_verts, deleteVert, deleteVerts, hΓ.verts_eq,
      Finset.sdiff_singleton_eq_erase]
  have hTE : IsTreeExtension (N.deleteVert u) Γ' := by
    refine ⟨hΓ'_ot, hv_eq, fun e he => ?_⟩
    obtain ⟨heN, he1, he2⟩ := Finset.mem_filter.mp he
    simp only [Finset.mem_singleton] at he1 he2
    have he1' : e.1 ∈ Γ.verts.erase u :=
      Finset.mem_erase.mpr ⟨he1, hΓ.verts_eq ▸ N.fst_mem_verts heN⟩
    have he2' : e.2 ∈ Γ.verts.erase u :=
      Finset.mem_erase.mpr ⟨he2, hΓ.verts_eq ▸ N.snd_mem_verts heN⟩
    have hst := hΓ.arc_strictReaches e heN
    exact ⟨(hreach e.1 he1' e.2 he2').mpr hst.reaches, hst.ne⟩
  have hsw : scanwidthOf (N.deleteVert u) Γ' ≤ scanwidthOf N Γ := by
    refine scanwidthOf_le_iff.mpr fun t ht => ?_
    have ht_er : t ∈ Γ.verts.erase u := ht
    have hsub : gwSet (N.deleteVert u) Γ' t ⊆ gwSet N Γ t := by
      intro e he
      rw [mem_gwSet] at he ⊢
      obtain ⟨heD, h1, h2⟩ := he
      obtain ⟨heN, he1, he2⟩ := Finset.mem_filter.mp heD
      simp only [Finset.mem_singleton] at he1 he2
      have he1' : e.1 ∈ Γ.verts.erase u :=
        Finset.mem_erase.mpr ⟨he1, hΓ.verts_eq ▸ N.fst_mem_verts heN⟩
      have he2' : e.2 ∈ Γ.verts.erase u :=
        Finset.mem_erase.mpr ⟨he2, hΓ.verts_eq ▸ N.snd_mem_verts heN⟩
      exact ⟨heN, ⟨(hreach e.1 he1' t ht_er).mp h1.reaches, h1.ne⟩,
        (hreach t ht_er e.2 he2').mp h2⟩
    exact (Finset.card_le_card hsub).trans
      (card_gwSet_le_scanwidthOf (Finset.mem_of_mem_erase ht_er))
  exact ⟨hTE, hsw⟩

/-! ### Rule B: Suppressing a `(1, 1)` Vertex (Allowing Parallel-Arc Collapse) -/

/-- Suppress a vertex `v` with unique parent `p` and unique child `q` (`p ≠ q`, `(p, v), (v, q) ∈
D.arcs`), collapsing `(p, q)` if it is already present in `D`. -/
@[expose] def suppressVert (D : FinDigraph V) (v p q : V)
    (hpv : (p, v) ∈ D.arcs) (hvq : (v, q) ∈ D.arcs) (hpq : p ≠ q) : FinDigraph V where
  verts := D.verts.erase v
  arcs := insert (p, q) (D.arcs.filter fun e => e.1 ≠ v ∧ e.2 ≠ v)
  fst_mem_verts {a b} h := by
    rcases Finset.mem_insert.mp h with h1 | h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact Finset.mem_erase.mpr ⟨D.loopless hpv, D.fst_mem_verts hpv⟩
    · obtain ⟨ha, hne, _⟩ := Finset.mem_filter.mp h2
      exact Finset.mem_erase.mpr ⟨hne, D.fst_mem_verts ha⟩
  snd_mem_verts {a b} h := by
    rcases Finset.mem_insert.mp h with h1 | h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact Finset.mem_erase.mpr ⟨(D.loopless hvq).symm, D.snd_mem_verts hvq⟩
    · obtain ⟨ha, _, hne⟩ := Finset.mem_filter.mp h2
      exact Finset.mem_erase.mpr ⟨hne, D.snd_mem_verts ha⟩
  loopless {a b} h := by
    rcases Finset.mem_insert.mp h with h1 | h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact hpq
    · exact D.loopless (Finset.mem_filter.mp h2).1

/-- Vertex set of `suppressVert`. -/
theorem suppressVert_verts (D : FinDigraph V) (v p q : V)
    (hpv : (p, v) ∈ D.arcs) (hvq : (v, q) ∈ D.arcs) (hpq : p ≠ q) :
    (suppressVert D v p q hpv hvq hpq).verts = D.verts.erase v :=
  rfl

/-- Arc set of `suppressVert`. -/
theorem suppressVert_arcs (D : FinDigraph V) (v p q : V)
    (hpv : (p, v) ∈ D.arcs) (hvq : (v, q) ∈ D.arcs) (hpq : p ≠ q) :
    (suppressVert D v p q hpv hvq hpq).arcs =
      insert (p, q) (D.arcs.filter fun e => e.1 ≠ v ∧ e.2 ≠ v) :=
  rfl

/-- Rule B on tree extensions: suppressing a `(1, 1)` vertex `v` in `N` and contracting `v` in `Γ`
preserves `IsTreeExtension` and never increases `scanwidthOf`. -/
theorem suppressVert_contractVert_treeExt {N Γ : FinDigraph V} (hΓ : IsTreeExtension N Γ)
    {v p q : V} (hv : v ∈ Γ.verts) (hne : v ≠ Γ.root hΓ.isOutTree.isRooted)
    (hpv : (p, v) ∈ N.arcs) (hvq : (v, q) ∈ N.arcs) (hpq : p ≠ q) :
    let N' := suppressVert N v p q hpv hvq hpq
    let Γ' := contractVert Γ hΓ.isOutTree v hv hne
    IsTreeExtension N' Γ' ∧ scanwidthOf N' Γ' ≤ scanwidthOf N Γ := by
  intro N' Γ'
  obtain ⟨hΓ'_ot, _, hreach⟩ := contractVert_spec hΓ.isOutTree hv hne
  have hp_er : p ∈ Γ.verts.erase v :=
    Finset.mem_erase.mpr ⟨N.loopless hpv, hΓ.verts_eq ▸ N.fst_mem_verts hpv⟩
  have hq_er : q ∈ Γ.verts.erase v :=
    Finset.mem_erase.mpr ⟨(N.loopless hvq).symm, hΓ.verts_eq ▸ N.snd_mem_verts hvq⟩
  have hTE : IsTreeExtension N' Γ' := by
    refine ⟨hΓ'_ot, by simp only [Γ', N', contractVert_verts, suppressVert, hΓ.verts_eq],
      fun e he => ?_⟩
    rcases Finset.mem_insert.mp he with rfl | h2
    · have h1 := hΓ.arc_strictReaches (p, v) hpv
      have h2 := hΓ.arc_strictReaches (v, q) hvq
      exact ⟨(hreach p hp_er q hq_er).mpr (reaches_trans h1.reaches h2.reaches), hpq⟩
    · obtain ⟨heN, he1, he2⟩ := Finset.mem_filter.mp h2
      have hst := hΓ.arc_strictReaches e heN
      exact ⟨(hreach e.1 (Finset.mem_erase.mpr ⟨he1, hΓ.verts_eq ▸ N.fst_mem_verts heN⟩)
        e.2 (Finset.mem_erase.mpr ⟨he2, hΓ.verts_eq ▸ N.snd_mem_verts heN⟩)).mpr hst.reaches,
        hst.ne⟩
  have hsw : scanwidthOf N' Γ' ≤ scanwidthOf N Γ := by
    refine scanwidthOf_le_iff.mpr fun t ht => ?_
    have ht_er : t ∈ Γ.verts.erase v := ht
    have htv : t ≠ v := (Finset.mem_erase.mp ht_er).1
    have hold : ∀ e ∈ gwSet N' Γ' t, e ≠ (p, q) → e ∈ gwSet N Γ t := by
      intro e he hne_pq
      rw [mem_gwSet] at he ⊢
      obtain ⟨heN', h1, h2⟩ := he
      have hfilt := (Finset.mem_insert.mp heN').resolve_left hne_pq
      obtain ⟨heN, he1, he2⟩ := Finset.mem_filter.mp hfilt
      have he1' : e.1 ∈ Γ.verts.erase v :=
        Finset.mem_erase.mpr ⟨he1, hΓ.verts_eq ▸ N.fst_mem_verts heN⟩
      have he2' : e.2 ∈ Γ.verts.erase v :=
        Finset.mem_erase.mpr ⟨he2, hΓ.verts_eq ▸ N.snd_mem_verts heN⟩
      exact ⟨heN, ⟨(hreach e.1 he1' t ht_er).mp h1.reaches, h1.ne⟩,
        (hreach t ht_er e.2 he2').mp h2⟩
    by_cases hpq_in : (p, q) ∈ gwSet N' Γ' t ∧ (p, q) ∉ gwSet N Γ t
    · have hpq_gw0 : (p, q) ∈ gwSet N' Γ' t := hpq_in.1
      obtain ⟨_, hpt', htq'⟩ := mem_gwSet.mp hpq_gw0
      have hpt : Γ.StrictReaches p t := ⟨(hreach p hp_er t ht_er).mp hpt'.reaches, hpt'.ne⟩
      have htq : Γ.Reaches t q := (hreach t ht_er q hq_er).mp htq'
      have hvq_Γ : Γ.StrictReaches v q := hΓ.arc_strictReaches (v, q) hvq
      have hex_rep : ∃ e_rep ∈ gwSet N Γ t, e_rep ∉ gwSet N' Γ' t := by
        rcases hΓ.isOutTree.ancestors_linear htq hvq_Γ.reaches with htv_r | hvt_r
        · refine ⟨(p, v), mem_gwSet.mpr ⟨hpv, hpt, htv_r⟩, fun hmem => ?_⟩
          have ha := (mem_gwSet.mp hmem).1
          rcases Finset.mem_insert.mp ha with hEq | hf
          · exact (N.loopless hvq).symm (congrArg Prod.snd hEq).symm
          · exact (Finset.mem_filter.mp hf).2.2 rfl
        · refine ⟨(v, q), mem_gwSet.mpr ⟨hvq, ⟨hvt_r, htv.symm⟩, htq⟩, fun hmem => ?_⟩
          have ha := (mem_gwSet.mp hmem).1
          rcases Finset.mem_insert.mp ha with hEq | hf
          · exact N.loopless hpv (congrArg Prod.fst hEq).symm
          · exact (Finset.mem_filter.mp hf).2.1 rfl
      obtain ⟨e_rep, herep_in, herep_out⟩ := hex_rep
      have hsub : (gwSet N' Γ' t).erase (p, q) ⊆ (gwSet N Γ t).erase e_rep := by
        intro e he
        obtain ⟨hne_pq, he'⟩ := Finset.mem_erase.mp he
        exact Finset.mem_erase.mpr ⟨fun h => herep_out (h ▸ he'), hold e he' hne_pq⟩
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hpq_gw0, Finset.card_erase_of_mem herep_in] at hcard_le
      have h1 : 0 < (gwSet N' Γ' t).card := Finset.card_pos.mpr ⟨(p, q), hpq_gw0⟩
      have h2 : 0 < (gwSet N Γ t).card := Finset.card_pos.mpr ⟨e_rep, herep_in⟩
      exact (by omega : (gwSet N' Γ' t).card ≤ (gwSet N Γ t).card).trans
        (card_gwSet_le_scanwidthOf (Finset.mem_of_mem_erase ht_er))
    · have hsub : gwSet N' Γ' t ⊆ gwSet N Γ t := by
        intro e he
        by_cases hEq : e = (p, q)
        · subst hEq; by_contra hnot; exact hpq_in ⟨he, hnot⟩
        · exact hold e he hEq
      exact (Finset.card_le_card hsub).trans
        (card_gwSet_le_scanwidthOf (Finset.mem_of_mem_erase ht_er))
  exact ⟨hTE, hsw⟩

/-- Rule B preserves `FirmlyDisplays` for every phylogenetic tree `T'` (`T'.IsTree`). -/
theorem firmlyDisplays_suppressVert_iff [Infinite V] {N T' : FinDigraph V}
    (hT' : T'.IsTree) {v p q : V}
    (hpv : (p, v) ∈ N.arcs) (hvq : (v, q) ∈ N.arcs) (hpq : p ≠ q)
    (hvin : N.inNeighbors v = {p}) (hvout : N.outNeighbors v = {q})
    (hL_eq : (suppressVert N v p q hpv hvq hpq).leaves = N.leaves) :
    FirmlyDisplays (suppressVert N v p q hpv hvq hpq) T' ↔ FirmlyDisplays N T' := by
  set N' := suppressVert N v p q hpv hvq hpq
  have hv_not_N' : v ∉ N'.verts := Finset.notMem_erase v N.verts
  have hT'_no11 : ∀ z ∈ T'.verts, ¬(T'.inDeg z = 1 ∧ T'.outDeg z = 1) := by
    intro z hz ⟨hin, hout⟩
    by_cases hzr : z = T'.root hT'.isOutTree.isRooted
    · rw [hzr] at hin; have := T'.inDeg_root hT'.isOutTree.isRooted; omega
    · rcases hT'.isNetwork.nonroot_deg z hz hzr with ⟨_, hne⟩ | ⟨_, hne⟩ <;> omega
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
  constructor
  · rintro ⟨T₁, D, ι, hsub, hlm, hι⟩
    by_cases hpqD : (p, q) ∈ D.arcs ∧ (p, q) ∉ N.arcs
    · have hvD : v ∉ D.verts := fun h => hv_not_N' (hlm.isSubdigraph.verts_subset h)
      let D₁ := subdivArc D p q v hpqD.1 hvD
      have hstepD : IsSubdivStep D D₁ := isSubdivStep_subdivArc hpqD.1 hvD
      have hD₁v : D₁.verts = insert v D.verts := subdivArc_verts hpqD.1 hvD
      have hD₁a : D₁.arcs = insert (p, v) (insert (v, q) (D.arcs.erase (p, q))) :=
        subdivArc_arcs hpqD.1 hvD
      have hD₁L : D₁.leaves = D.leaves := (IsSubdivStep.degrees hpqD.1 hvD hD₁v hD₁a).2.2.2
      obtain ⟨T₂, ι₂, hstepT, hι₂, _⟩ := hι.pullback_subdivStep hstepD
      have hlm₁ : D₁.IsLeafMonotoneSubdigraph N := by
        refine ⟨⟨fun x hx => ?_, fun e he => ?_⟩, hD₁L ▸ hL_eq ▸ hlm.leaves_subset⟩
        · rcases Finset.mem_insert.mp (hD₁v ▸ hx) with rfl | hxD
          · exact N.snd_mem_verts hpv
          · exact Finset.mem_of_mem_erase (hlm.isSubdigraph.verts_subset hxD)
        · rw [hD₁a] at he
          rcases Finset.mem_insert.mp he with rfl | h2
          · exact hpv
          · rcases Finset.mem_insert.mp h2 with rfl | h3
            · exact hvq
            · obtain ⟨hne, heD⟩ := Finset.mem_erase.mp h3
              exact (Finset.mem_filter.mp
                ((Finset.mem_insert.mp (hlm.isSubdigraph.arcs_subset heD)).resolve_left hne)).1
      exact ⟨T₂, D₁, ι₂, hsub.tail hstepT, hlm₁, hι₂⟩
    · refine ⟨T₁, D, ι, hsub,
        ⟨⟨fun x hx => Finset.mem_of_mem_erase (hlm.isSubdigraph.verts_subset hx),
          fun e he => ?_⟩, hL_eq ▸ hlm.leaves_subset⟩, hι⟩
      rcases Finset.mem_insert.mp (hlm.isSubdigraph.arcs_subset he) with rfl | h2
      · by_contra hnot; exact hpqD ⟨he, hnot⟩
      · exact (Finset.mem_filter.mp h2).1
  · rintro ⟨T₁, D, ι, hsub, hlm, hι⟩
    have hT₁_ot : T₁.IsOutTree := (hsub.isOutTree hT'.isOutTree).1
    have hD_ot : D.IsOutTree := hι.isOutTree hT₁_ot
    by_cases hvD : v ∈ D.verts
    · have hv_nl : v ∉ D.leaves := fun h => by
        have hvNL := hlm.leaves_subset h
        have h0 := (mem_leaves.mp hvNL).2
        have hpos : 0 < N.outDeg v := by rw [outDeg, hvout, Finset.card_singleton]; omega
        omega
      have hv_out1 : D.outDeg v = 1 := by
        have hle : D.outDeg v ≤ 1 :=
          (Finset.card_le_card fun z hz =>
            mem_outNeighbors.mpr (hlm.isSubdigraph.arcs_subset (mem_outNeighbors.mp hz))).trans
            (by rw [hvout, Finset.card_singleton])
        have hpos : 0 < D.outDeg v := by
          by_contra h0; exact hv_nl (mem_leaves.mpr ⟨hvD, by omega⟩)
        omega
      have hv_in1 : D.inDeg v = 1 := by
        have hv_ner : v ≠ D.root hD_ot.isRooted := fun hr => by
          have hT₁_r : T₁.root hT₁_ot.isRooted = T'.root hT'.isOutTree.isRooted :=
            ((hsub.isOutTree hT'.isOutTree).2.2 hT₁_ot.isRooted).1
          have hDr : ι (T₁.root hT₁_ot.isRooted) = D.root hD_ot.isRooted := by
            refine D.eq_root_of_isRoot hD_ot.isRooted
              ⟨hι.mapsTo _ (T₁.root_mem_verts hT₁_ot.isRooted), ?_⟩
            rw [hι.inDeg_eq (T₁.root_mem_verts hT₁_ot.isRooted)]; exact T₁.inDeg_root _
          have h2 : 2 ≤ D.outDeg (D.root hD_ot.isRooted) := by
            rw [← hDr, hι.outDeg_eq (T₁.root_mem_verts _), hT₁_r,
              (hsub_deg hsub _ (T'.root_mem_verts _)).2]
            exact hT'.isNetwork.root_outDeg
          rw [← hr] at h2; omega
        have hle1 := hD_ot.inDeg_le_one v hvD
        have hne0 : D.inDeg v ≠ 0 :=
          fun h0 => hv_ner (D.eq_root_of_isRoot hD_ot.isRooted ⟨hvD, h0⟩)
        omega
      obtain ⟨D_sup, hsupD, hD_sup_v⟩ := exists_suppress_of_deg_one_one hD_ot hvD hv_in1 hv_out1
      have hDv_ins : D.verts = insert v D_sup.verts := by rw [hD_sup_v, Finset.insert_erase hvD]
      have hv_not_sup : v ∉ D_sup.verts := hD_sup_v ▸ Finset.notMem_erase v D.verts
      obtain ⟨T₂, z, hzT₁, hιz, hsupT, hT₁v, hzT₂, hι'⟩ :=
        hι.pullback_suppress hT₁_ot hvD hsupD hDv_ins hv_not_sup
      have hz_not_T' : z ∉ T'.verts := fun hzT' => by
        have ⟨hi, ho⟩ := hsub_deg hsub z hzT'
        have hinz : T₁.inDeg z = 1 := by rw [← hι.inDeg_eq hzT₁, hιz, hv_in1]
        have houtz : T₁.outDeg z = 1 := by rw [← hι.outDeg_eq hzT₁, hιz, hv_out1]
        exact hT'_no11 z hzT' ⟨hi.symm.trans hinz, ho.symm.trans houtz⟩
      have hsub₂ : IsSubdivisionOf T₂ T' :=
        hsub.suppress_subdiv_vert hT'.isOutTree hz_not_T' hsupT hT₁v hzT₂
      obtain ⟨a, b, v', hab, hv', hDv', hDa'⟩ := hsupD
      have hv'_eq : v' = v := by
        have hm : v' ∈ insert v D_sup.verts := hDv_ins ▸ hDv' ▸ Finset.mem_insert_self _ _
        exact (Finset.mem_insert.mp hm).resolve_right hv'
      subst v'
      have ha_p : a = p := Finset.mem_singleton.mp (hvin ▸ mem_inNeighbors.mpr
        (hlm.isSubdigraph.arcs_subset (hDa' ▸ Finset.mem_insert_self _ _)))
      have hb_q : b = q := Finset.mem_singleton.mp (hvout ▸ mem_outNeighbors.mpr
        (hlm.isSubdigraph.arcs_subset
          (hDa' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      subst a; subst b
      have hLD : D_sup.leaves = D.leaves :=
        (IsSubdivStep.degrees hab hv' hDv' hDa').2.2.2.symm
      have hlm_sup : D_sup.IsLeafMonotoneSubdigraph N' := by
        refine ⟨⟨fun x hx => Finset.mem_erase.mpr
            ⟨fun h => hv' (h ▸ hx),
              hlm.isSubdigraph.verts_subset (hDv' ▸ Finset.mem_insert_of_mem hx)⟩,
          fun e he => ?_⟩, by rw [hLD, hL_eq]; exact hlm.leaves_subset⟩
        by_cases hEq : e = (p, q)
        · rw [hEq]; exact Finset.mem_insert_self _ _
        · have heD : e ∈ D.arcs := hDa' ▸ Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, he⟩))
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨hlm.isSubdigraph.arcs_subset heD,
             fun h => hv' (h ▸ D_sup.fst_mem_verts he),
             fun h => hv' (h ▸ D_sup.snd_mem_verts he)⟩)
      exact ⟨T₂, D_sup, ι, hsub₂, hlm_sup, hι'⟩
    · refine ⟨T₁, D, ι, hsub, ⟨⟨fun x hx => Finset.mem_erase.mpr
          ⟨fun h => hvD (h ▸ hx), hlm.isSubdigraph.verts_subset hx⟩,
        fun e he => Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨hlm.isSubdigraph.arcs_subset he,
           fun h => hvD (h ▸ D.fst_mem_verts he),
           fun h => hvD (h ▸ D.snd_mem_verts he)⟩)⟩,
        hL_eq.symm ▸ hlm.leaves_subset⟩, hι⟩

/-! ### Rule C: Deleting an Out-Degree-1 Root -/

/-- Rule C on a rooted DAG with `outDeg (root) = 1`: deleting the root `r` from both `N` and `Γ`
preserves `IsDAG`, `IsRooted` (at the unique child `c`), `IsTreeExtension`, `scanwidthOf ≤`, and
`FirmlyDisplays · T'` for every tree `T'`. -/
theorem deleteRoot_spec {N Γ : FinDigraph V} (hN_dag : N.IsDAG) (hN_root : N.IsRooted)
    (hΓ : IsTreeExtension N Γ) {c : V}
    (hout : N.outNeighbors (N.root hN_root) = {c}) :
    let r := N.root hN_root
    let N' := N.deleteVert r
    let Γ' := Γ.deleteVert r
    N'.IsDAG ∧ N'.IsRooted ∧ (∀ hR' : N'.IsRooted, N'.root hR' = c) ∧
    IsTreeExtension N' Γ' ∧ scanwidthOf N' Γ' ≤ scanwidthOf N Γ ∧
    N.inNeighbors c = {r} ∧
    (∀ T' : FinDigraph V, T'.IsTree → (FirmlyDisplays N' T' ↔ FirmlyDisplays N T')) := by
  dsimp only
  set r := N.root hN_root
  set N' := N.deleteVert r
  set Γ' := Γ.deleteVert r
  have hrc : (r, c) ∈ N.arcs := mem_outNeighbors.mp (hout ▸ Finset.mem_singleton_self _)
  have hr_ne_c : r ≠ c := N.loopless hrc
  have hcN' : c ∈ N'.verts := by
    simp only [N', deleteVert, deleteVerts, Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨N.snd_mem_verts hrc, hr_ne_c.symm⟩
  have hc_reaches : ∀ w ∈ N.verts, w ≠ r → N.Reaches c w := by
    intro w hw hwr
    have hst : N.StrictReaches r w := ⟨hN_dag.root_reaches hN_root hw, hwr.symm⟩
    obtain ⟨u, hru, huw⟩ := (strictReaches_iff_exists_arc_reaches hN_dag).mp hst
    have huc : u = c := Finset.mem_singleton.mp (hout ▸ mem_outNeighbors.mpr hru)
    exact huc ▸ huw
  have hinc : N.inNeighbors c = {r} := by
    ext u
    simp only [mem_inNeighbors, Finset.mem_singleton]
    constructor
    · intro huc
      by_contra hur
      have hcu := hc_reaches u (N.fst_mem_verts huc) hur
      exact hN_dag.acyclic c (Relation.TransGen.tail' hcu.path huc)
    · rintro rfl; exact hrc
  have hN'_dag : N'.IsDAG := ⟨⟨c, hcN'⟩, fun x hx =>
    hN_dag.acyclic x (by
      have hlift : ∀ {a b}, Relation.TransGen N'.toDigraph.Adj a b →
          Relation.TransGen N.toDigraph.Adj a b := by
        intro a b hab
        induction hab with
        | single h => exact Relation.TransGen.single (Finset.mem_filter.mp h).1
        | tail _ h ih => exact ih.tail (Finset.mem_filter.mp h).1
      exact hlift hx)⟩
  have hN'_in : ∀ z ∈ N'.verts, N'.inNeighbors z = if z = c then ∅ else N.inNeighbors z := by
    intro z hz
    simp only [N', deleteVert, deleteVerts, Finset.mem_sdiff, Finset.mem_singleton] at hz
    ext a
    simp only [N', deleteVert, deleteVerts, mem_inNeighbors, Finset.mem_filter,
      Finset.mem_singleton]
    split_ifs with hzc
    · subst z; simp only [Finset.notMem_empty, iff_false, not_and]
      intro ha har _
      exact har (Finset.mem_singleton.mp (hinc ▸ mem_inNeighbors.mpr ha))
    · simp only [mem_inNeighbors]
      constructor
      · rintro ⟨ha, _, _⟩; exact ha
      · intro ha
        have har : a ≠ r := fun h =>
          hzc (Finset.mem_singleton.mp (hout ▸ mem_outNeighbors.mpr (h ▸ ha)))
        exact ⟨ha, har, hz.2⟩
  have hN'_root : N'.IsRooted := by
    refine ⟨c, ⟨hcN', by rw [inDeg, hN'_in c hcN']; simp⟩, fun z ⟨hz, hzin⟩ => ?_⟩
    by_contra hzc
    rw [inDeg, hN'_in z hz] at hzin; simp only [hzc, ↓reduceIte] at hzin
    have hzN : z ∈ N.verts := (Finset.mem_sdiff.mp hz).1
    have hzr : z ≠ r := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_singleton.mpr h)
    exact hzr (N.eq_root_of_isRoot hN_root ⟨hzN, hzin⟩)
  have hN'_root_eq : ∀ hR' : N'.IsRooted, N'.root hR' = c := fun hR' =>
    (N'.eq_root_of_isRoot hR' ⟨hcN', by rw [inDeg, hN'_in c hcN']; simp⟩).symm
  have hrΓ : Γ.root hΓ.isOutTree.isRooted = r := hΓ.root_eq hN_dag hN_root
  have hΓ'_dag : Γ'.IsDAG := ⟨⟨c, by
      simp only [Γ', deleteVert, deleteVerts, Finset.mem_sdiff, Finset.mem_singleton, hΓ.verts_eq]
      exact ⟨N.snd_mem_verts hrc, hr_ne_c.symm⟩⟩,
    fun x hx => hΓ.isOutTree.isDAG.acyclic x (by
      have hlift : ∀ {a b}, Relation.TransGen Γ'.toDigraph.Adj a b →
          Relation.TransGen Γ.toDigraph.Adj a b := by
        intro a b hab
        induction hab with
        | single h => exact Relation.TransGen.single (Finset.mem_filter.mp h).1
        | tail _ h ih => exact ih.tail (Finset.mem_filter.mp h).1
      exact hlift hx)⟩
  have hΓ_inc : Γ.inNeighbors c = {r} := by
    ext u
    simp only [mem_inNeighbors, Finset.mem_singleton]
    have hcΓ : c ∈ Γ.verts := hΓ.verts_eq ▸ N.snd_mem_verts hrc
    have hcnr : c ≠ Γ.root hΓ.isOutTree.isRooted := hrΓ.symm ▸ hr_ne_c.symm
    constructor
    · intro huc
      by_contra hur
      have huN : u ∈ N.verts := hΓ.verts_eq ▸ Γ.fst_mem_verts huc
      have hcu_Γ : Γ.Reaches c u := hΓ.reaches_of_reaches (hc_reaches u huN hur)
      exact hΓ.isOutTree.isDAG.acyclic c (Relation.TransGen.tail' hcu_Γ.path huc)
    · rintro rfl
      have hp := hΓ.isOutTree.parent_arc hcΓ hcnr
      have hp_eq : hΓ.isOutTree.parent hcΓ hcnr = r := by
        by_contra hpr
        have hpN : hΓ.isOutTree.parent hcΓ hcnr ∈ N.verts := hΓ.verts_eq ▸ Γ.fst_mem_verts hp
        have hcp_Γ : Γ.Reaches c (hΓ.isOutTree.parent hcΓ hcnr) :=
          hΓ.reaches_of_reaches (hc_reaches _ hpN hpr)
        exact hΓ.isOutTree.isDAG.acyclic c (Relation.TransGen.tail' hcp_Γ.path hp)
      exact hp_eq ▸ hp
  have hΓ_outr : Γ.outNeighbors r = {c} := by
    ext w
    simp only [mem_outNeighbors, Finset.mem_singleton]
    constructor
    · intro hrw
      by_contra hwc
      have hwN : w ∈ N.verts := hΓ.verts_eq ▸ Γ.snd_mem_verts hrw
      have hwr : w ≠ r := (Γ.loopless hrw).symm
      have hcw_Γ : Γ.Reaches c w := hΓ.reaches_of_reaches (hc_reaches w hwN hwr)
      obtain ⟨p, hpw, hcp⟩ : ∃ p, (p, w) ∈ Γ.arcs ∧ Γ.Reaches c p := by
        rcases Relation.ReflTransGen.cases_tail hcw_Γ.path with h | ⟨p, hcp', hpw⟩
        · exact absurd h hwc
        · exact ⟨p, hpw, ⟨hΓ.verts_eq ▸ N.snd_mem_verts hrc, Γ.fst_mem_verts hpw, hcp'⟩⟩
      have hwnr : w ≠ Γ.root hΓ.isOutTree.isRooted := hrΓ.symm ▸ hwr
      have hpr : p = r := (hΓ.isOutTree.eq_parent (hΓ.verts_eq ▸ hwN) hwnr hpw).trans
        (hΓ.isOutTree.eq_parent (hΓ.verts_eq ▸ hwN) hwnr hrw).symm
      have hrc_Γ : (r, c) ∈ Γ.arcs := mem_inNeighbors.mp (hΓ_inc ▸ Finset.mem_singleton_self _)
      exact hΓ.isOutTree.isDAG.acyclic r (Relation.TransGen.head' hrc_Γ (hpr ▸ hcp.path))
    · rintro rfl; exact mem_inNeighbors.mp (hΓ_inc ▸ Finset.mem_singleton_self _)
  have hΓ'_in : ∀ z ∈ Γ'.verts, Γ'.inNeighbors z = if z = c then ∅ else Γ.inNeighbors z := by
    intro z hz
    simp only [Γ', deleteVert, deleteVerts, Finset.mem_sdiff, Finset.mem_singleton] at hz
    ext a
    simp only [Γ', deleteVert, deleteVerts, mem_inNeighbors, Finset.mem_filter,
      Finset.mem_singleton]
    split_ifs with hzc
    · subst z; simp only [Finset.notMem_empty, iff_false, not_and]
      intro ha har _
      exact har (Finset.mem_singleton.mp (hΓ_inc ▸ mem_inNeighbors.mpr ha))
    · simp only [mem_inNeighbors]
      constructor
      · rintro ⟨ha, _, _⟩; exact ha
      · intro ha
        have har : a ≠ r := fun h => hzc (Finset.mem_singleton.mp
          (hΓ_outr ▸ mem_outNeighbors.mpr (h ▸ ha)))
        exact ⟨ha, har, hz.2⟩
  have hcΓ' : c ∈ Γ'.verts := by
    simp only [Γ', deleteVert, deleteVerts, Finset.mem_sdiff, Finset.mem_singleton, hΓ.verts_eq]
    exact ⟨N.snd_mem_verts hrc, hr_ne_c.symm⟩
  have hΓ'_root : Γ'.IsRooted := by
    refine ⟨c, ⟨hcΓ', by rw [inDeg, hΓ'_in c hcΓ']; simp⟩, fun z ⟨hz, hzin⟩ => ?_⟩
    by_contra hzc
    rw [inDeg, hΓ'_in z hz] at hzin; simp only [hzc, ↓reduceIte] at hzin
    have hzΓ : z ∈ Γ.verts := (Finset.mem_sdiff.mp hz).1
    have hzr : z ≠ r := fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_singleton.mpr h)
    exact hzr ((Γ.eq_root_of_isRoot hΓ.isOutTree.isRooted ⟨hzΓ, hzin⟩).trans hrΓ)
  have hΓ'_ot : Γ'.IsOutTree := by
    refine ⟨hΓ'_dag, hΓ'_root, fun z hz => ?_⟩
    rw [inDeg, hΓ'_in z hz]
    split_ifs
    · simp
    · exact hΓ.isOutTree.inDeg_le_one z (Finset.mem_sdiff.mp hz).1
  have hΓ'_reach : ∀ a ∈ Γ'.verts, ∀ b ∈ Γ'.verts, Γ'.Reaches a b ↔ Γ.Reaches a b := by
    intro a ha b hb
    have har : a ≠ r := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_singleton.mpr h)
    constructor
    · intro h
      refine ⟨(Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp hb).1, ?_⟩
      have hpath := h.path
      clear hb h
      induction hpath with
      | refl => exact .refl
      | tail _ h2 ih => exact ih.tail (Finset.mem_filter.mp h2).1
    · intro h
      refine ⟨ha, hb, ?_⟩
      have hwalk : ∀ {x y : V}, Relation.ReflTransGen Γ.toDigraph.Adj x y →
          x ≠ r → Relation.ReflTransGen Γ'.toDigraph.Adj x y := by
        intro x y hxy
        induction hxy with
        | refl => intro _; exact .refl
        | @tail u w h1 h2 ih =>
          intro hxr
          have hur : u ≠ r := fun hu => by
            rcases Relation.ReflTransGen.cases_tail h1 with hEq | ⟨p, _, hpu⟩
            · exact hxr (hEq.symm.trans hu)
            · exact (inDeg_eq_zero_iff.mp (hrΓ ▸ Γ.inDeg_root hΓ.isOutTree.isRooted)) p (hu ▸ hpu)
          have hwr : w ≠ r := fun hw =>
            (inDeg_eq_zero_iff.mp (hrΓ ▸ Γ.inDeg_root hΓ.isOutTree.isRooted)) u (hw ▸ h2)
          exact (ih hxr).tail (Finset.mem_filter.mpr ⟨h2, by simp [hur], by simp [hwr]⟩)
      exact hwalk h.path har
  have hTE : IsTreeExtension N' Γ' := by
    refine ⟨hΓ'_ot, by simp only [Γ', N', deleteVert, deleteVerts, hΓ.verts_eq], fun e he => ?_⟩
    obtain ⟨heN, he1, he2⟩ := Finset.mem_filter.mp he
    have he1' : e.1 ∈ Γ'.verts := Finset.mem_sdiff.mpr ⟨hΓ.verts_eq ▸ N.fst_mem_verts heN, he1⟩
    have he2' : e.2 ∈ Γ'.verts := Finset.mem_sdiff.mpr ⟨hΓ.verts_eq ▸ N.snd_mem_verts heN, he2⟩
    have hst := hΓ.arc_strictReaches e heN
    exact ⟨(hΓ'_reach e.1 he1' e.2 he2').mpr hst.reaches, hst.ne⟩
  have hsw : scanwidthOf N' Γ' ≤ scanwidthOf N Γ := by
    refine scanwidthOf_le_iff.mpr fun t ht => ?_
    have hsub : gwSet N' Γ' t ⊆ gwSet N Γ t := by
      intro e he
      rw [mem_gwSet] at he ⊢
      obtain ⟨heN', h1, h2⟩ := he
      obtain ⟨heN, he1, he2⟩ := Finset.mem_filter.mp heN'
      have he1' : e.1 ∈ Γ'.verts := Finset.mem_sdiff.mpr ⟨hΓ.verts_eq ▸ N.fst_mem_verts heN, he1⟩
      have he2' : e.2 ∈ Γ'.verts := Finset.mem_sdiff.mpr ⟨hΓ.verts_eq ▸ N.snd_mem_verts heN, he2⟩
      exact ⟨heN, ⟨(hΓ'_reach e.1 he1' t ht).mp h1.reaches, h1.ne⟩,
        (hΓ'_reach t ht e.2 he2').mp h2⟩
    exact (Finset.card_le_card hsub).trans (card_gwSet_le_scanwidthOf (Finset.mem_sdiff.mp ht).1)
  have hN'_leaves : N'.leaves = N.leaves := by
    ext z
    simp only [mem_leaves, N', deleteVert, deleteVerts, Finset.mem_sdiff, Finset.mem_singleton]
    have hr_nl : r ∉ N.leaves := fun h => by
      have h0 := (mem_leaves.mp h).2
      rw [outDeg, hout, Finset.card_singleton] at h0; omega
    constructor
    · rintro ⟨⟨hzN, hzr⟩, hz0⟩
      refine ⟨hzN, outDeg_eq_zero_iff.mpr fun w hzw => ?_⟩
      have hr0 : N.inDeg r = 0 := N.inDeg_root hN_root
      have hwr : w ≠ r := fun h => (inDeg_eq_zero_iff.mp hr0) z (h ▸ hzw)
      exact (outDeg_eq_zero_iff.mp hz0) w (Finset.mem_filter.mpr ⟨hzw, hzr, hwr⟩)
    · rintro ⟨hzN, hz0⟩
      have hzr : z ≠ r := fun h => hr_nl (h ▸ mem_leaves.mpr ⟨hzN, hz0⟩)
      refine ⟨⟨hzN, hzr⟩, outDeg_eq_zero_iff.mpr fun w hzw => ?_⟩
      exact (outDeg_eq_zero_iff.mp hz0) w (Finset.mem_filter.mp hzw).1
  have hfd_iff : ∀ T' : FinDigraph V, T'.IsTree → (FirmlyDisplays N' T' ↔ FirmlyDisplays N T') := by
    intro T' hT'
    constructor
    · rintro ⟨T₁, D, ι, hsub, hlm, hι⟩
      refine ⟨T₁, D, ι, hsub,
        ⟨⟨fun x hx => (Finset.mem_sdiff.mp (hlm.isSubdigraph.verts_subset hx)).1,
          fun e he => (Finset.mem_filter.mp (hlm.isSubdigraph.arcs_subset he)).1⟩,
        hN'_leaves ▸ hlm.leaves_subset⟩, hι⟩
    · rintro ⟨T₁, D, ι, hsub, hlm, hι⟩
      have hT₁_ot := (hsub.isOutTree hT'.isOutTree).1
      have hD_ot := hι.isOutTree hT₁_ot
      have hr_not_D : r ∉ D.verts := by
        intro hrD
        have hrin : D.inDeg r = 0 := by
          have hle : D.inDeg r ≤ N.inDeg r := Finset.card_le_card fun a ha =>
            mem_inNeighbors.mpr (hlm.isSubdigraph.arcs_subset (mem_inNeighbors.mp ha))
          have hr0 : N.inDeg r = 0 := N.inDeg_root hN_root
          omega
        have hr_eq : r = D.root hD_ot.isRooted := D.eq_root_of_isRoot hD_ot.isRooted ⟨hrD, hrin⟩
        have hD_out_le : D.outDeg r ≤ 1 := by
          have hle : D.outDeg r ≤ N.outDeg r := Finset.card_le_card fun a ha =>
            mem_outNeighbors.mpr (hlm.isSubdigraph.arcs_subset (mem_outNeighbors.mp ha))
          have hr1 : N.outDeg r = 1 := by rw [outDeg, hout, Finset.card_singleton]
          omega
        have hT₁_r : T₁.root hT₁_ot.isRooted = T'.root hT'.isOutTree.isRooted :=
          ((hsub.isOutTree hT'.isOutTree).2.2 hT₁_ot.isRooted).1
        have hDr : ι (T₁.root hT₁_ot.isRooted) = D.root hD_ot.isRooted := by
          refine D.eq_root_of_isRoot hD_ot.isRooted
            ⟨hι.mapsTo _ (T₁.root_mem_verts hT₁_ot.isRooted), ?_⟩
          rw [hι.inDeg_eq (T₁.root_mem_verts hT₁_ot.isRooted)]; exact T₁.inDeg_root _
        have hsub_deg : ∀ {A B : FinDigraph V}, IsSubdivisionOf B A →
            ∀ z ∈ A.verts, B.outDeg z = A.outDeg z := by
          intro A B h
          induction h with
          | refl => intro _ _; rfl
          | @tail C₁ C₂ h1 hstep ih =>
            intro z hz
            obtain ⟨a, b, w, hab, hw, hvc, hac⟩ := hstep
            have hsub_v : ∀ {P Q : FinDigraph V}, IsSubdivisionOf Q P → P.verts ⊆ Q.verts := by
              intro P Q hp
              induction hp with
              | refl => exact Finset.Subset.refl _
              | tail _ hs' ih' =>
                obtain ⟨_, _, _, _, _, hqv, _⟩ := hs'
                exact ih'.trans fun x hx => hqv ▸ Finset.mem_insert_of_mem hx
            exact ((IsSubdivStep.degrees hab hw hvc hac).2.2.1 z (hsub_v h1 hz)).2.trans (ih z hz)
        have h2 : 2 ≤ D.outDeg (D.root hD_ot.isRooted) := by
          rw [← hDr, hι.outDeg_eq (T₁.root_mem_verts _), hT₁_r,
            hsub_deg hsub _ (T'.root_mem_verts _)]
          exact hT'.isNetwork.root_outDeg
        rw [← hr_eq] at h2; omega
      refine ⟨T₁, D, ι, hsub, ⟨⟨fun x hx => Finset.mem_sdiff.mpr
          ⟨hlm.isSubdigraph.verts_subset hx,
           by simp only [Finset.mem_singleton]; exact fun h => hr_not_D (h ▸ hx)⟩,
        fun e he => Finset.mem_filter.mpr
          ⟨hlm.isSubdigraph.arcs_subset he,
           by simp only [Finset.mem_singleton]; exact fun h => hr_not_D (h ▸ D.fst_mem_verts he),
           by simp only [Finset.mem_singleton]; exact fun h => hr_not_D (h ▸ D.snd_mem_verts he)⟩⟩,
        hN'_leaves.symm ▸ hlm.leaves_subset⟩, hι⟩
  exact ⟨hN'_dag, hN'_root, hN'_root_eq, hTE, hsw, hinc, hfd_iff⟩

/-! ### `addRoot` Preserves Tree Extensions and Scanwidth -/

/-- Attaching a fresh root `ρ` to both `N` and its tree extension `Γ` produces a tree extension
of `N.addRoot ρ` with `scanwidthOf ≤ max 1 (scanwidthOf N Γ)`. -/
theorem addRoot_treeExt {N Γ : FinDigraph V} (hN_dag : N.IsDAG) (hN_root : N.IsRooted)
    (hΓ : IsTreeExtension N Γ) (ρ : V) (hρ : ρ ∉ N.verts) :
    have hρΓ : ρ ∉ Γ.verts := hΓ.verts_eq ▸ hρ
    let N' := N.addRoot ρ hρ hN_root
    let Γ' := Γ.addRoot ρ hρΓ hΓ.isOutTree.isRooted
    IsTreeExtension N' Γ' ∧ scanwidthOf N' Γ' ≤ max 1 (scanwidthOf N Γ) := by
  have hρΓ : ρ ∉ Γ.verts := hΓ.verts_eq ▸ hρ
  dsimp only
  set N' := N.addRoot ρ hρ hN_root
  set Γ' := Γ.addRoot ρ hρΓ hΓ.isOutTree.isRooted
  have hrΓ : Γ.root hΓ.isOutTree.isRooted = N.root hN_root := hΓ.root_eq hN_dag hN_root
  have hΓ'_ot : Γ'.IsOutTree := Γ.addRoot_isOutTree hΓ.isOutTree ρ hρΓ
  have hN'v : N'.verts = insert ρ N.verts := addRoot_verts ..
  have hN'a : N'.arcs = insert (ρ, N.root hN_root) N.arcs := addRoot_arcs ..
  have hΓ'v : Γ'.verts = insert ρ Γ.verts := addRoot_verts ..
  have hΓ'a : Γ'.arcs = insert (ρ, Γ.root hΓ.isOutTree.isRooted) Γ.arcs := addRoot_arcs ..
  have hreach_old : ∀ a ∈ Γ.verts, ∀ b ∈ Γ.verts, Γ'.Reaches a b ↔ Γ.Reaches a b := by
    intro a ha b hb
    constructor
    · intro h
      refine ⟨ha, hb, ?_⟩
      have hwalk : ∀ {x y}, Relation.ReflTransGen Γ'.toDigraph.Adj x y →
          x ≠ ρ → Relation.ReflTransGen Γ.toDigraph.Adj x y := by
        intro x y hxy
        induction hxy using Relation.ReflTransGen.head_induction_on with
        | refl => intro _; exact .refl
        | @head x u hxu huy ih =>
          intro hxρ
          have hxu' : (x, u) ∈ insert (ρ, Γ.root hΓ.isOutTree.isRooted) Γ.arcs := hΓ'a ▸ hxu
          rcases Finset.mem_insert.mp hxu' with hEq | hΓa
          · exact absurd (congrArg Prod.fst hEq) hxρ
          · have huρ : u ≠ ρ := fun h => hρΓ (h ▸ Γ.snd_mem_verts hΓa)
            exact Relation.ReflTransGen.head hΓa (ih huρ)
      exact hwalk h.path (fun h => hρΓ (h ▸ ha))
    · intro h
      refine ⟨hΓ'v ▸ Finset.mem_insert_of_mem ha, hΓ'v ▸ Finset.mem_insert_of_mem hb, ?_⟩
      have hpath := h.path
      clear hb h
      induction hpath with
      | refl => exact .refl
      | tail _ h2 ih =>
        exact ih.tail (by change (_, _) ∈ Γ'.arcs; rw [hΓ'a]; exact Finset.mem_insert_of_mem h2)
  have hTE : IsTreeExtension N' Γ' := by
    refine ⟨hΓ'_ot, by rw [hΓ'v, hN'v, hΓ.verts_eq], fun e he => ?_⟩
    rw [hN'a] at he
    rcases Finset.mem_insert.mp he with rfl | heN
    · rw [← hrΓ]
      exact strictReaches_of_arc (hΓ'a ▸ Finset.mem_insert_self _ _)
    · have hst := hΓ.arc_strictReaches e heN
      exact ⟨(hreach_old e.1 (hΓ.verts_eq ▸ N.fst_mem_verts heN) e.2
        (hΓ.verts_eq ▸ N.snd_mem_verts heN)).mpr hst.reaches, hst.ne⟩
  have hantisymm : ∀ {x y}, Γ.Reaches x y → Γ.Reaches y x → x = y := fun h1 h2 => by
    by_contra hne
    have ht1 : Relation.TransGen Γ.toDigraph.Adj _ _ :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp h1.path).resolve_left (Ne.symm hne)
    have ht2 : Relation.TransGen Γ.toDigraph.Adj _ _ :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp h2.path).resolve_left hne
    exact hΓ.isOutTree.isDAG.acyclic _ (ht1.trans ht2)
  have hsw : scanwidthOf N' Γ' ≤ max 1 (scanwidthOf N Γ) := by
    refine scanwidthOf_le_iff.mpr fun t ht => ?_
    rw [hΓ'v] at ht
    rcases Finset.mem_insert.mp ht with htrho | htΓ
    · subst t
      have hemp : gwSet N' Γ' ρ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have hst := (mem_gwSet.mp he).2.1
        rcases Relation.ReflTransGen.cases_tail hst.reaches.path with h | ⟨p, _, hpρ⟩
        · exact hst.ne h.symm
        · have hρ_in : Γ'.inDeg ρ = 0 := by
            rw [← Γ.addRoot_root_eq ρ hρΓ hΓ.isOutTree.isRooted]
            exact Γ'.inDeg_root hΓ'_ot.isRooted
          exact (inDeg_eq_zero_iff.mp hρ_in) p hpρ
      rw [hemp, Finset.card_empty]; omega
    · by_cases htr : t = N.root hN_root
      · subst t
        have hsub : gwSet N' Γ' (N.root hN_root) ⊆ {(ρ, N.root hN_root)} := by
          intro e he
          rw [mem_gwSet] at he
          obtain ⟨heN', h1, _⟩ := he
          rw [hN'a] at heN'
          rcases Finset.mem_insert.mp heN' with rfl | heN
          · exact Finset.mem_singleton_self _
          · exfalso
            have he1Γ : e.1 ∈ Γ.verts := hΓ.verts_eq ▸ N.fst_mem_verts heN
            have hst := (hreach_old e.1 he1Γ (N.root hN_root) htΓ).mp h1.reaches
            have hrr := hΓ.isOutTree.isDAG.root_reaches hΓ.isOutTree.isRooted he1Γ
            rw [hrΓ] at hrr
            exact h1.ne (hantisymm hst hrr)
        exact ((Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])).trans
          (le_max_left _ _)
      · have hsub : gwSet N' Γ' t ⊆ gwSet N Γ t := by
          intro e he
          rw [mem_gwSet] at he ⊢
          obtain ⟨heN', h1, h2⟩ := he
          rw [hN'a] at heN'
          rcases Finset.mem_insert.mp heN' with rfl | heN
          · exfalso
            have ht_r := (hreach_old t htΓ (N.root hN_root)
              (hΓ.verts_eq ▸ N.root_mem_verts _)).mp h2
            have hr_t := hrΓ ▸ hΓ.isOutTree.isDAG.root_reaches hΓ.isOutTree.isRooted htΓ
            exact htr (hantisymm ht_r hr_t)
          · have he1Γ : e.1 ∈ Γ.verts := hΓ.verts_eq ▸ N.fst_mem_verts heN
            have he2Γ : e.2 ∈ Γ.verts := hΓ.verts_eq ▸ N.snd_mem_verts heN
            exact ⟨heN, ⟨(hreach_old e.1 he1Γ t htΓ).mp h1.reaches, h1.ne⟩,
              (hreach_old t htΓ e.2 he2Γ).mp h2⟩
        exact ((Finset.card_le_card hsub).trans (card_gwSet_le_scanwidthOf htΓ)).trans
          (le_max_right _ _)
  exact ⟨hTE, hsw⟩

end Papers.arxiv_2511_20771
