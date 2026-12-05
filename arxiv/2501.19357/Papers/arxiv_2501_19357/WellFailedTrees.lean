module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bonnie Jacob, "Well-failed graphs",
   arXiv:2501.19357, https://arxiv.org/abs/2501.19357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19357.DoubleStars
public import Papers.arxiv_2501_19357.NoDoublePendantTrees
public import Papers.arxiv_2501_19357.PendentStarForts
public import Papers.arxiv_2501_19357.TreeIrrelevance

/-!
# Characterization of Well-Failed Trees

Formalization of Corollary 2.5, Lemma 3.14, Main Theorem 3.15, and Corollary 3.16 of
Bonnie C. Jacob, *Well-failed graphs* (`arXiv:2501.19357v1`), proved under standard Lean axioms:

1. **Star-center characterization of fort-irrelevant vertices (`cor:antifort`)**:
   `IsAcyclic.isFortIrrelevant_iff_isStarCenter` and `IsTree.isFortIrrelevant_iff_isStarCenter`,
   showing that in any finite forest or tree, a vertex is fort-irrelevant if and only if it is a
   star center.
2. **Star-removal irrelevance invariance (`lem:starremovalirrelevant`)**:
   `isFortIrrelevant_starRemove_iff` and `isFortIrrelevant_singleStarRemove_iff`, showing that
   performing a simultaneous or single star removal on a finite forest or tree preserves and
   reflects fort-irrelevance of surviving vertices.
3. **Characterization of well-failed trees (`thm:tree`)**: `IsTree.isWellFailed_iff`, proving
   that a finite tree $T$ is well-failed if and only if $T \cong P_n$ for $n \in \{1, 2, 3, 4, 6\}$,
   $T \cong S(K_{1,3})$, or $T$ is leafy.
4. **Well-forcedness of non-path, non-subdivided-claw well-failed trees (Corollary 3.16)**:
   `IsTree.isWellForced_of_isWellFailed`.

## Source correspondence

`arXiv:2501.19357v1` (`notes_on_well_failed_15.tex`, lines 237–240 and 458–496):
- Corollary 2.5 (`\label{cor:antifort}`, lines 237–240):
  `IsAcyclic.isFortIrrelevant_iff_isStarCenter`, `IsTree.isFortIrrelevant_iff_isStarCenter`.
- Lemma 3.14 (`\label{lem:starremovalirrelevant}`, lines 458–460):
  `isFortIrrelevant_starRemove_iff`, `isFortIrrelevant_singleStarRemove_iff`.
- Theorem 3.15 (`\label{thm:tree}`, lines 470–490): `IsTree.isWellFailed_iff`.
- Corollary 3.16 (lines 494–496): `IsTree.isWellForced_of_isWellFailed`.
-/

@[expose] public section

namespace Papers.arxiv_2501_19357

open SimpleGraph

/-! ### 1. Star-Center Characterization of Irrelevant Vertices in Forests and Trees -/

section ForestIrrelevant

variable {V : Type*}

private lemma not_mem_leafNeighbors_of_isFortIrrelevant {G : SimpleGraph V}
    {u : V} (hu : IsFortIrrelevant G u) {v : V} (hv : HasDoublePendant G v) :
    u ∉ G.leafNeighbors v := by
  intro hu_leaf
  obtain ⟨a, b, hab, ha, hb⟩ := hv
  by_cases hua : u = a
  · subst hua
    have hdp : AreDoublePendants G u b := ⟨hab, ha.2, hb.2, v, ha.1, hb.1⟩
    exact hu {u, b} hdp.isMinimalFort_pair (Set.mem_insert u {b})
  · have hdp : AreDoublePendants G u a := ⟨hua, hu_leaf.2, ha.2, v, hu_leaf.1, ha.1⟩
    exact hu {u, a} hdp.isMinimalFort_pair (Set.mem_insert u {a})

private lemma card_starRemovalSet_lt_of_hasDoublePendant [Finite V] {G : SimpleGraph V}
    {v : V} (hv : HasDoublePendant G v) :
    Nat.card (starRemovalSet G) < Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (starRemovalSet G) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card,
    ← Set.ncard_eq_toFinset_card', ← Set.ncard_univ]
  refine Set.ncard_lt_ncard ⟨fun x _ ↦ Set.mem_univ x, fun hsub ↦ ?_⟩ (Set.toFinite _)
  have hv_mem : v ∈ starRemovalSet G := hsub (Set.mem_univ v)
  exact (mem_starRemovalSet_iff.mp hv_mem v hv).1 rfl

private lemma card_singleStarRemoveSet_lt [Finite V] {G : SimpleGraph V} (v : V) :
    Nat.card (singleStarRemoveSet G v) < Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (singleStarRemoveSet G v) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card,
    ← Set.ncard_eq_toFinset_card', ← Set.ncard_univ]
  refine Set.ncard_lt_ncard ⟨fun x _ ↦ Set.mem_univ x, fun hsub ↦ ?_⟩ (Set.toFinite _)
  exact (mem_singleStarRemoveSet_iff.mp (hsub (Set.mem_univ v))).1 rfl

/-- **Corollary 2.5 (`cor:antifort`) on forests**: In a finite acyclic graph (forest), a vertex is
fort-irrelevant if and only if it is a star center. -/
theorem IsAcyclic.isFortIrrelevant_iff_isStarCenter [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) (u : V) :
    IsFortIrrelevant F u ↔ IsStarCenter F u := by
  refine ⟨fun hu ↦ ?_, IsAcyclic.isFortIrrelevant_of_isStarCenter hF⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.card V = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hex : ∃ v, HasDoublePendant F v
    · obtain ⟨v₀, hv₀⟩ := hex
      by_cases hex_eq : ∃ v, HasDoublePendant F v ∧ u = v
      · obtain ⟨v, hv, rfl⟩ := hex_eq
        exact hv.isStarCenter
      · push Not at hex_eq
        have hu_surv : u ∈ starRemovalSet F := by
          rw [mem_starRemovalSet_iff]
          intro v hv
          exact ⟨hex_eq v hv, not_mem_leafNeighbors_of_isFortIrrelevant hu hv⟩
        have hu_irr' : IsFortIrrelevant (starRemove F) ⟨u, hu_surv⟩ :=
          isFortIrrelevant_induce_starPieces_of_isFortIrrelevant
            (I := {v | HasDoublePendant F v}) (fun _ h ↦ h) rfl ⟨u, hu_surv⟩ hu
        obtain ⟨k, hk⟩ := ih (Nat.card (starRemovalSet F))
          (hn ▸ card_starRemovalSet_lt_of_hasDoublePendant hv₀)
          (hF.induce (starRemovalSet F)) ⟨u, hu_surv⟩ hu_irr' rfl
        exact ⟨k + 1, hu_surv, hk⟩
    · push Not at hex
      obtain ⟨W, hW, huW⟩ := IsAcyclic.exists_isMinimalFort_mem_of_no_doublePendant hF hex u
      exact absurd huW (hu W hW)

/-- **Corollary 2.5 (`cor:antifort`) on trees**: In a finite tree, a vertex is fort-irrelevant if
and only if it is a star center. -/
theorem IsTree.isFortIrrelevant_iff_isStarCenter [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) :
    IsFortIrrelevant T u ↔ IsStarCenter T u :=
  IsAcyclic.isFortIrrelevant_iff_isStarCenter hT.isAcyclic u

end ForestIrrelevant

/-! ### 2. Star-Removal Invariance of Irrelevant Vertices (Lemma 3.14) -/

section StarRemovalEquiv

variable {V : Type*}

/-- **Lemma 3.14 (`lem:starremovalirrelevant`) for simultaneous star removal**: After performing
simultaneous star removals on a finite forest `F`, a surviving vertex `u` is fort-irrelevant in
`starRemove F` if and only if `u` is fort-irrelevant in `F`. -/
theorem isFortIrrelevant_starRemove_iff [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) (u : starRemovalSet F) :
    IsFortIrrelevant (starRemove F) u ↔ IsFortIrrelevant F u.1 := by
  refine ⟨fun hu' ↦ ?_, fun hu ↦
    isFortIrrelevant_induce_starPieces_of_isFortIrrelevant
      (I := {v | HasDoublePendant F v}) (fun _ h ↦ h) rfl u hu⟩
  rw [IsAcyclic.isFortIrrelevant_iff_isStarCenter hF]
  obtain ⟨k, hk⟩ :=
    (IsAcyclic.isFortIrrelevant_iff_isStarCenter (hF.induce (starRemovalSet F)) u).mp hu'
  exact ⟨k + 1, u.2, hk⟩

private lemma IsStarCenter.singleStarRemove [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) {v : V} (hv : HasDoublePendant F v)
    {u : singleStarRemoveSet F v} (hu : IsStarCenter F u.1) :
    IsStarCenter (singleStarRemove F v) u :=
  (IsAcyclic.isFortIrrelevant_iff_isStarCenter
    (hF.induce (singleStarRemoveSet F v)) u).mp
    (isFortIrrelevant_induce_starPieces_of_isFortIrrelevant
      (I := {v}) (by simpa using hv) (by simp [singleStarRemoveSet_def]) u
      ((IsAcyclic.isFortIrrelevant_iff_isStarCenter hF u.1).mpr hu))

private lemma hasDoublePendant_singleStarRemove_of_ne {G : SimpleGraph V}
    {v w : V} (hv : HasDoublePendant G v) (hw : HasDoublePendant G w) (hwv : w ≠ v) :
    ∃ hw₁ : w ∈ singleStarRemoveSet G v, HasDoublePendant (singleStarRemove G v) ⟨w, hw₁⟩ := by
  obtain ⟨c, d, hcd, hc, hd⟩ := hw
  have hw₁ : w ∈ singleStarRemoveSet G v := by
    rw [mem_singleStarRemoveSet_iff]
    exact ⟨hwv, fun hwl ↦ hcd (hwl.2.eq_of_adj hc.1 hd.1)⟩
  have hc₁ : c ∈ singleStarRemoveSet G v := by
    rw [mem_singleStarRemoveSet_iff]
    refine ⟨fun hcv ↦ ?_, fun hcl ↦ hwv (hc.2.eq_of_adj hc.1.symm hcl.1.symm)⟩
    obtain ⟨p, _, _, hp, _⟩ := hv
    have hwp : w = p := (hcv ▸ hc.2 : G.IsLeaf v).eq_of_adj (hcv ▸ hc.1.symm) hp.1
    exact hcd ((hwp ▸ hp.2).eq_of_adj hc.1 hd.1)
  have hd₁ : d ∈ singleStarRemoveSet G v := by
    rw [mem_singleStarRemoveSet_iff]
    refine ⟨fun hdv ↦ ?_, fun hdl ↦ hwv (hd.2.eq_of_adj hd.1.symm hdl.1.symm)⟩
    obtain ⟨p, _, _, hp, _⟩ := hv
    have hwp : w = p := (hdv ▸ hd.2 : G.IsLeaf v).eq_of_adj (hdv ▸ hd.1.symm) hp.1
    exact hcd ((hwp ▸ hp.2).eq_of_adj hc.1 hd.1)
  exact ⟨hw₁, ⟨c, hc₁⟩, ⟨d, hd₁⟩, fun h ↦ hcd (congrArg Subtype.val h),
    ⟨hc.1, ⟨⟨w, hw₁⟩, hc.1.symm, fun q hq ↦ Subtype.ext (hc.2.eq_of_adj hq hc.1.symm)⟩⟩,
    ⟨hd.1, ⟨⟨w, hw₁⟩, hd.1.symm, fun q hq ↦ Subtype.ext (hd.2.eq_of_adj hq hd.1.symm)⟩⟩⟩

private lemma hasDoublePendant_singleStarRemove_imp {F : SimpleGraph V}
    (hF : F.IsAcyclic) {v : V} (hv : HasDoublePendant F v) (w : singleStarRemoveSet F v)
    (hw : HasDoublePendant (singleStarRemove F v) w) :
    HasDoublePendant F w.1 ∨ ∃ hw_surv : w.1 ∈ starRemovalSet F,
      HasDoublePendant (starRemove F) ⟨w.1, hw_surv⟩ := by
  obtain ⟨a, b, hab, ⟨hwa, hla⟩, ⟨hwb, hlb⟩⟩ := hw
  have hno_leaf_v : ∀ x : singleStarRemoveSet F v, ∀ z, F.Adj x.1 z →
      z ∉ singleStarRemoveSet F v → z = v := by
    intro x z hxz hz_not
    by_contra hzv
    exact hz_not (mem_singleStarRemoveSet_iff.mpr ⟨hzv, fun hz_leaf ↦ by
      rw [mem_leafNeighbors_iff] at hz_leaf
      exact (mem_singleStarRemoveSet_iff.mp x.2).1
        (hz_leaf.2.eq_of_adj hxz.symm hz_leaf.1.symm)⟩)
  have hleaf_or_adjv : ∀ x : singleStarRemoveSet F v,
      (singleStarRemove F v).IsLeaf x → F.IsLeaf x.1 ∨ F.Adj x.1 v := by
    intro x ⟨y, hxy, huniq⟩
    by_cases hxv : F.Adj x.1 v
    · exact Or.inr hxv
    · refine Or.inl ⟨y.1, hxy, fun z hxz ↦ ?_⟩
      by_cases hz : z ∈ singleStarRemoveSet F v
      · exact congrArg Subtype.val (huniq ⟨z, hz⟩ hxz)
      · exact absurd (hno_leaf_v x z hxz hz ▸ hxz) hxv
  have hnot_both_adjv : ¬ (F.Adj a.1 v ∧ F.Adj b.1 v) := by
    rintro ⟨hav, hbv⟩
    have hab' : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hab
    have hwa' : F.Adj w.1 a.1 := hwa
    have hwb' : F.Adj w.1 b.1 := hwb
    have hv_ne_w : v ≠ w.1 := (mem_singleStarRemoveSet_iff.mp w.2).1.symm
    let p := Walk.cons hav (Walk.cons hbv.symm (Walk.cons hwb'.symm Walk.nil))
    have hp0 : (Walk.cons hwb'.symm Walk.nil).IsPath := isPath_cons_nil hwb'.symm
    have hp1 : (Walk.cons hbv.symm (Walk.cons hwb'.symm Walk.nil)).IsPath := by
      refine hp0.cons ?_
      simp [Walk.support_cons, Walk.support_nil, F.ne_of_adj hbv.symm, hv_ne_w]
    have hp2 : p.IsPath := by
      refine hp1.cons ?_
      simp [Walk.support_cons, Walk.support_nil, F.ne_of_adj hav, hab', F.ne_of_adj hwa'.symm]
    have hedges : s(w.1, a.1) ∉ p.edges := by
      simp [p, F.ne_of_adj hav, F.ne_of_adj hwa', F.ne_of_adj hwb', hv_ne_w.symm, hab']
    exact hF _ ((Walk.cons_isCycle_iff (p := p) (h := hwa')).mpr ⟨hp2, hedges⟩)
  by_cases hw_dp : HasDoublePendant F w.1
  · exact Or.inl hw_dp
  · have hw_not_leaf : ¬ F.IsLeaf w.1 := fun hlw ↦
      Subtype.coe_ne_coe.mpr hab (hlw.eq_of_adj hwa hwb)
    have hw_surv : w.1 ∈ starRemovalSet F := by
      rw [mem_starRemovalSet_iff]; intro z hz
      exact ⟨fun hwz ↦ hw_dp (hwz ▸ hz), fun hwl ↦ hw_not_leaf hwl.2⟩
    rcases hleaf_or_adjv a hla with hla_F | hav
    · rcases hleaf_or_adjv b hlb with hlb_F | hbv
      · exact Or.inl ⟨a.1, b.1, Subtype.coe_ne_coe.mpr hab, ⟨hwa, hla_F⟩, ⟨hwb, hlb_F⟩⟩
      · have ha_surv : a.1 ∈ starRemovalSet F := by
          rw [mem_starRemovalSet_iff]; intro z hz
          refine ⟨fun haz ↦ ?_, fun hal ↦ ?_⟩
          · subst haz; obtain ⟨c, d, hcd, hc, hd⟩ := hz
            exact hcd (hla_F.eq_of_adj hc.1 hd.1)
          · obtain rfl : z = w.1 := hla_F.eq_of_adj hal.1.symm hwa.symm
            exact hw_dp hz
        have hb_not_leaf : ¬ F.IsLeaf b.1 := fun hlb_F ↦
          (mem_singleStarRemoveSet_iff.mp w.2).1 (hlb_F.eq_of_adj hwb.symm hbv)
        have hb_not_dp : ¬ HasDoublePendant F b.1 := by
          rintro ⟨c, d, hcd, hc, hd⟩
          have hc_ne_v : c ≠ v := by
            rintro rfl
            obtain ⟨p, _, _, hp, _⟩ := hv
            have hbp : b.1 = p := hc.2.eq_of_adj hc.1.symm hp.1
            exact hb_not_leaf (hbp ▸ hp.2)
          have hc_not_leaf_v : c ∉ F.leafNeighbors v := fun hcl ↦
            (mem_singleStarRemoveSet_iff.mp b.2).1 (hcl.2.eq_of_adj hc.1.symm hcl.1.symm)
          have hc₁ : c ∈ singleStarRemoveSet F v :=
            mem_singleStarRemoveSet_iff.mpr ⟨hc_ne_v, hc_not_leaf_v⟩
          have hcw : (⟨c, hc₁⟩ : singleStarRemoveSet F v) = w :=
            hlb.eq_of_adj (show (singleStarRemove F v).Adj b ⟨c, hc₁⟩ from hc.1) hwb.symm
          have hd_ne_v : d ≠ v := by
            rintro rfl
            obtain ⟨p, _, _, hp, _⟩ := hv
            have hbp : b.1 = p := hd.2.eq_of_adj hd.1.symm hp.1
            exact hb_not_leaf (hbp ▸ hp.2)
          have hd_not_leaf_v : d ∉ F.leafNeighbors v := fun hdl ↦
            (mem_singleStarRemoveSet_iff.mp b.2).1 (hdl.2.eq_of_adj hd.1.symm hdl.1.symm)
          have hd₁ : d ∈ singleStarRemoveSet F v :=
            mem_singleStarRemoveSet_iff.mpr ⟨hd_ne_v, hd_not_leaf_v⟩
          have hdw : (⟨d, hd₁⟩ : singleStarRemoveSet F v) = w :=
            hlb.eq_of_adj (show (singleStarRemove F v).Adj b ⟨d, hd₁⟩ from hd.1) hwb.symm
          exact hcd ((congrArg Subtype.val hcw).trans (congrArg Subtype.val hdw).symm)
        have hb_surv : b.1 ∈ starRemovalSet F := by
          rw [mem_starRemovalSet_iff]; intro z hz
          exact ⟨fun hbz ↦ hb_not_dp (hbz ▸ hz), fun hbl ↦ hb_not_leaf hbl.2⟩
        refine Or.inr ⟨hw_surv, ⟨a.1, ha_surv⟩, ⟨b.1, hb_surv⟩,
          fun h ↦ hab (Subtype.ext (congrArg (Subtype.val : starRemovalSet F → V) h)),
          ⟨hwa, ⟨⟨w.1, hw_surv⟩, hwa.symm, fun z hza ↦
            Subtype.ext (hla_F.eq_of_adj hza hwa.symm)⟩⟩,
          ⟨hwb, ⟨⟨w.1, hw_surv⟩, hwb.symm, fun z hzb ↦ ?_⟩⟩⟩
        have hz_single : z.1 ∈ singleStarRemoveSet F v := by
          rw [mem_singleStarRemoveSet_iff]
          exact ⟨(mem_starRemovalSet_iff.mp z.2 v hv).1, (mem_starRemovalSet_iff.mp z.2 v hv).2⟩
        have hzw_eq : (⟨z.1, hz_single⟩ : singleStarRemoveSet F v) = w :=
          hlb.eq_of_adj (show (singleStarRemove F v).Adj b ⟨z.1, hz_single⟩ from hzb) hwb.symm
        exact Subtype.ext (congrArg Subtype.val hzw_eq : z.1 = w.1)
    · rcases hleaf_or_adjv b hlb with hlb_F | hbv
      · have hb_surv : b.1 ∈ starRemovalSet F := by
          rw [mem_starRemovalSet_iff]; intro z hz
          refine ⟨fun hbz ↦ ?_, fun hbl ↦ ?_⟩
          · subst hbz; obtain ⟨c, d, hcd, hc, hd⟩ := hz
            exact hcd (hlb_F.eq_of_adj hc.1 hd.1)
          · obtain rfl : z = w.1 := hlb_F.eq_of_adj hbl.1.symm hwb.symm
            exact hw_dp hz
        have ha_not_leaf : ¬ F.IsLeaf a.1 := fun hla_F ↦
          (mem_singleStarRemoveSet_iff.mp w.2).1 (hla_F.eq_of_adj hwa.symm hav)
        have ha_not_dp : ¬ HasDoublePendant F a.1 := by
          rintro ⟨c, d, hcd, hc, hd⟩
          have hc_ne_v : c ≠ v := by
            rintro rfl
            obtain ⟨p, _, _, hp, _⟩ := hv
            have hap : a.1 = p := hc.2.eq_of_adj hc.1.symm hp.1
            exact ha_not_leaf (hap ▸ hp.2)
          have hc_not_leaf_v : c ∉ F.leafNeighbors v := fun hcl ↦
            (mem_singleStarRemoveSet_iff.mp a.2).1 (hcl.2.eq_of_adj hc.1.symm hcl.1.symm)
          have hc₁ : c ∈ singleStarRemoveSet F v :=
            mem_singleStarRemoveSet_iff.mpr ⟨hc_ne_v, hc_not_leaf_v⟩
          have hcw : (⟨c, hc₁⟩ : singleStarRemoveSet F v) = w :=
            hla.eq_of_adj (show (singleStarRemove F v).Adj a ⟨c, hc₁⟩ from hc.1) hwa.symm
          have hd_ne_v : d ≠ v := by
            rintro rfl
            obtain ⟨p, _, _, hp, _⟩ := hv
            have hap : a.1 = p := hd.2.eq_of_adj hd.1.symm hp.1
            exact ha_not_leaf (hap ▸ hp.2)
          have hd_not_leaf_v : d ∉ F.leafNeighbors v := fun hdl ↦
            (mem_singleStarRemoveSet_iff.mp a.2).1 (hdl.2.eq_of_adj hd.1.symm hdl.1.symm)
          have hd₁ : d ∈ singleStarRemoveSet F v :=
            mem_singleStarRemoveSet_iff.mpr ⟨hd_ne_v, hd_not_leaf_v⟩
          have hdw : (⟨d, hd₁⟩ : singleStarRemoveSet F v) = w :=
            hla.eq_of_adj (show (singleStarRemove F v).Adj a ⟨d, hd₁⟩ from hd.1) hwa.symm
          exact hcd ((congrArg Subtype.val hcw).trans (congrArg Subtype.val hdw).symm)
        have ha_surv : a.1 ∈ starRemovalSet F := by
          rw [mem_starRemovalSet_iff]; intro z hz
          exact ⟨fun haz ↦ ha_not_dp (haz ▸ hz), fun hal ↦ ha_not_leaf hal.2⟩
        refine Or.inr ⟨hw_surv, ⟨a.1, ha_surv⟩, ⟨b.1, hb_surv⟩,
          fun h ↦ hab (Subtype.ext (congrArg (Subtype.val : starRemovalSet F → V) h)),
          ⟨hwa, ⟨⟨w.1, hw_surv⟩, hwa.symm, fun z hza ↦ ?_⟩⟩,
          ⟨hwb, ⟨⟨w.1, hw_surv⟩, hwb.symm, fun z hzb ↦
            Subtype.ext (hlb_F.eq_of_adj hzb hwb.symm)⟩⟩⟩
        have hz_single : z.1 ∈ singleStarRemoveSet F v := by
          rw [mem_singleStarRemoveSet_iff]
          exact ⟨(mem_starRemovalSet_iff.mp z.2 v hv).1, (mem_starRemovalSet_iff.mp z.2 v hv).2⟩
        have hzw_eq : (⟨z.1, hz_single⟩ : singleStarRemoveSet F v) = w :=
          hla.eq_of_adj (show (singleStarRemove F v).Adj a ⟨z.1, hz_single⟩ from hza) hwa.symm
        exact Subtype.ext (congrArg Subtype.val hzw_eq : z.1 = w.1)
      · exact absurd ⟨hav, hbv⟩ hnot_both_adjv

private def starPieces (G : SimpleGraph V) (I : Set V) : Set V :=
  (⋃ v ∈ I, insert v (G.leafNeighbors v))ᶜ

private lemma mem_starPieces_iff {G : SimpleGraph V} {I : Set V} {x : V} :
    x ∈ starPieces G I ↔ ∀ v ∈ I, x ≠ v ∧ x ∉ G.leafNeighbors v := by
  simp [starPieces, not_or]

private lemma mem_leafNeighbors_singleStarRemove_of_mem {G : SimpleGraph V} {v w : V}
    (hw₁ : w ∈ singleStarRemoveSet G v) {x : singleStarRemoveSet G v}
    (hxl : x.1 ∈ G.leafNeighbors w) :
    x ∈ (singleStarRemove G v).leafNeighbors ⟨w, hw₁⟩ := by
  rw [mem_leafNeighbors_iff] at hxl ⊢
  exact ⟨hxl.1, ⟨⟨w, hw₁⟩, hxl.1.symm, fun z hxz ↦ Subtype.ext (hxl.2.eq_of_adj hxz hxl.1.symm)⟩⟩

private lemma hasDoublePendant_induce_iff_of_compl_isolated {α : Type*} {H : SimpleGraph α}
    {U : Set α} (hiso : ∀ x ∉ U, ∀ y : α, ¬ H.Adj x y) (z : U) :
    HasDoublePendant (H.induce U) z ↔ HasDoublePendant H z.1 := by
  refine ⟨fun ⟨a, b, hab, ⟨hza, hla⟩, ⟨hzb, hlb⟩⟩ ↦ ?_,
    fun ⟨a, b, hab, ⟨hza, hla⟩, ⟨hzb, hlb⟩⟩ ↦ ?_⟩
  · refine ⟨a.1, b.1, Subtype.coe_ne_coe.mpr hab,
      ⟨hza, ⟨z.1, hza.symm, fun w haw ↦ ?_⟩⟩,
      ⟨hzb, ⟨z.1, hzb.symm, fun w hbw ↦ ?_⟩⟩⟩
    · have hwU : w ∈ U := by_contra fun hw ↦ hiso w hw a.1 haw.symm
      exact congrArg Subtype.val (hla.eq_of_adj
        ((by rfl : (H.induce U).Adj a ⟨w, hwU⟩ ↔ H.Adj a.1 w).mpr haw) hza.symm)
    · have hwU : w ∈ U := by_contra fun hw ↦ hiso w hw b.1 hbw.symm
      exact congrArg Subtype.val (hlb.eq_of_adj
        ((by rfl : (H.induce U).Adj b ⟨w, hwU⟩ ↔ H.Adj b.1 w).mpr hbw) hzb.symm)
  · have haU : a ∈ U := by_contra fun ha ↦ hiso a ha z.1 hza.symm
    have hbU : b ∈ U := by_contra fun hb ↦ hiso b hb z.1 hzb.symm
    exact ⟨⟨a, haU⟩, ⟨b, hbU⟩, fun h ↦ hab (congrArg Subtype.val h),
      ⟨hza, ⟨z, hza.symm, fun w haw ↦ Subtype.ext (hla.eq_of_adj haw hza.symm)⟩⟩,
      ⟨hzb, ⟨z, hzb.symm, fun w hbw ↦ Subtype.ext (hlb.eq_of_adj hbw hzb.symm)⟩⟩⟩

private lemma isStarCenterAt_induce_iff_of_compl_isolated :
    ∀ (k : ℕ) {α : Type*} {H : SimpleGraph α} {U : Set α},
      (∀ x ∉ U, ∀ y : α, ¬ H.Adj x y) → ∀ (z : U),
      IsStarCenterAt (H.induce U) k z ↔ IsStarCenterAt H k z.1 := by
  intro k; induction k with
  | zero => intro α H U hiso z; exact hasDoublePendant_induce_iff_of_compl_isolated hiso z
  | succ k ih =>
    intro α H U hiso z
    have hsurv_iff : ∀ y : U, y ∈ starRemovalSet (H.induce U) ↔ y.1 ∈ starRemovalSet H := by
      intro y
      simp only [mem_starRemovalSet_iff]
      refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
      · have ⟨a, _, _, ha, _⟩ := hw
        have hwU : w ∈ U := by_contra fun hnw ↦ hiso w hnw a ha.1
        have hw_ind := (hasDoublePendant_induce_iff_of_compl_isolated hiso ⟨w, hwU⟩).mpr hw
        refine ⟨fun hyw ↦ (h ⟨w, hwU⟩ hw_ind).1 (Subtype.ext hyw),
          fun hyl ↦ (h ⟨w, hwU⟩ hw_ind).2 ?_⟩
        rw [mem_leafNeighbors_iff] at hyl ⊢
        exact ⟨hyl.1, ⟨⟨w, hwU⟩, hyl.1.symm,
          fun r hyr ↦ Subtype.ext (hyl.2.eq_of_adj hyr hyl.1.symm)⟩⟩
      · have hw_ind := (hasDoublePendant_induce_iff_of_compl_isolated hiso w).mp hw
        refine ⟨fun hyw ↦ (h w.1 hw_ind).1 (congrArg Subtype.val hyw),
          fun hyl ↦ (h w.1 hw_ind).2 ?_⟩
        rw [mem_leafNeighbors_iff] at hyl ⊢
        refine ⟨hyl.1, ⟨w.1, hyl.1.symm, fun r hyr ↦ ?_⟩⟩
        have hrU : r ∈ U := by_contra fun hnr ↦ hiso r hnr y.1 hyr.symm
        exact congrArg Subtype.val (hyl.2.eq_of_adj
          ((by rfl : (H.induce U).Adj y ⟨r, hrU⟩ ↔ H.Adj y.1 r).mpr hyr) hyl.1.symm)
    let U' : Set (starRemovalSet H) := {x | x.1 ∈ U}
    have hiso' : ∀ x ∉ U', ∀ y : starRemovalSet H, ¬ (starRemove H).Adj x y := fun x hx y hadj ↦
      hx (by_contra fun hnx ↦ hiso x.1 hnx y.1 hadj)
    have heq_iff : ∀ x : α,
        (∃ hxU : x ∈ U, ⟨x, hxU⟩ ∈ starRemovalSet (H.induce U)) ↔
        (∃ hxH : x ∈ starRemovalSet H, ⟨x, hxH⟩ ∈ U') := fun x ↦
      ⟨fun ⟨hxU, hx_s⟩ ↦ ⟨(hsurv_iff ⟨x, hxU⟩).mp hx_s, hxU⟩,
       fun ⟨hxH, hxU⟩ ↦ ⟨hxU, (hsurv_iff ⟨x, hxU⟩).mpr hxH⟩⟩
    let e_sr : starRemove (H.induce U) ≃g (starRemove H).induce U' :=
      { toFun := fun x ↦
          have h := (heq_iff x.1.1).mp ⟨x.1.2, x.2⟩
          ⟨⟨x.1.1, h.1⟩, h.2⟩
        invFun := fun y ↦
          have h := (heq_iff y.1.1).mpr ⟨y.1.2, y.2⟩
          ⟨⟨y.1.1, h.1⟩, h.2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := Iff.rfl }
    refine ⟨fun ⟨hz_s, hk⟩ ↦ ?_, fun ⟨hz_s, hk⟩ ↦ ?_⟩
    · have hz_s' : z.1 ∈ starRemovalSet H := (hsurv_iff z).mp hz_s
      refine ⟨hz_s', (ih hiso' ⟨⟨z.1, hz_s'⟩, z.2⟩).mp ?_⟩
      exact (isStarCenterAt_iff_of_iso e_sr k ⟨z, hz_s⟩).mp hk
    · have hz_s' : z ∈ starRemovalSet (H.induce U) := (hsurv_iff z).mpr hz_s
      refine ⟨hz_s', (isStarCenterAt_iff_of_iso e_sr k ⟨z, hz_s'⟩).mpr ?_⟩
      exact (ih hiso' ⟨⟨z.1, hz_s⟩, z.2⟩).mpr hk

private lemma IsStarCenterAt.exists_adj {α : Type*} {H : SimpleGraph α} :
    ∀ {k : ℕ} {z : α}, IsStarCenterAt H k z → ∃ y : α, H.Adj z y
  | 0, _, ⟨a, _, _, ha, _⟩ => ⟨a, ha.1⟩
  | _ + 1, _, ⟨_, hk⟩ => let ⟨y, hy⟩ := hk.exists_adj; ⟨y.1, hy⟩

private lemma mem_starRemovalSet_of_mem_starRemovalSet_singleStarRemove {G : SimpleGraph V}
    {v : V} (hv : HasDoublePendant G v) {x : singleStarRemoveSet G v}
    (hx : x ∈ starRemovalSet (singleStarRemove G v)) :
    x.1 ∈ starRemovalSet G := by
  rw [mem_starRemovalSet_iff]; intro z hz
  by_cases hzv : z = v
  · subst hzv
    exact ⟨(mem_singleStarRemoveSet_iff.mp x.2).1,
      (mem_singleStarRemoveSet_iff.mp x.2).2⟩
  · obtain ⟨hz₁, hz_dp₁⟩ := hasDoublePendant_singleStarRemove_of_ne hv hz hzv
    have h1 := mem_starRemovalSet_iff.mp hx ⟨z, hz₁⟩ hz_dp₁
    exact ⟨fun hxz ↦ h1.1 (Subtype.ext hxz),
      fun hxl ↦ h1.2 (mem_leafNeighbors_singleStarRemove_of_mem hz₁ hxl)⟩

private theorem isStarCenter_singleStarRemove_iff [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) {v : V} (hv : HasDoublePendant F v) (u : singleStarRemoveSet F v) :
    IsStarCenter (singleStarRemove F v) u ↔ IsStarCenter F u.1 := by
  refine ⟨fun hu' ↦ ?_, IsStarCenter.singleStarRemove hF hv⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.card V = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    obtain ⟨k, hk⟩ := hu'
    cases k with
    | zero =>
      rcases hasDoublePendant_singleStarRemove_imp hF hv u hk with h0 | ⟨hu_surv, h1⟩
      · exact h0.isStarCenter
      · exact ⟨1, hu_surv, h1⟩
    | succ k' =>
      obtain ⟨hu_s1, hk'⟩ := hk
      have hu_surv : u.1 ∈ starRemovalSet F :=
        mem_starRemovalSet_of_mem_starRemovalSet_singleStarRemove hv hu_s1
      let H₁ := starRemove (singleStarRemove F v)
      let G₁ := starRemove F
      have hG₁_acyc : G₁.IsAcyclic := hF.induce _
      have hG₁_lt : Nat.card (starRemovalSet F) < n :=
        hn ▸ card_starRemovalSet_lt_of_hasDoublePendant hv
      let S₁ : Set (starRemovalSet F) :=
        {w | ∃ hw_single : w.1 ∈ singleStarRemoveSet F v,
          HasDoublePendant (singleStarRemove F v) ⟨w.1, hw_single⟩}
      have hS₁_dp : ∀ w ∈ S₁, HasDoublePendant G₁ w := by
        rintro w ⟨hw_single, hw_dp⟩
        rcases hasDoublePendant_singleStarRemove_imp hF hv ⟨w.1, hw_single⟩ hw_dp with
          h0 | ⟨_, h1⟩
        · exact absurd rfl (mem_starRemovalSet_iff.mp w.2 w.1 h0).1
        · exact h1
      let G₁' := G₁.induce (starPieces G₁ S₁)
      let C_H : Set (starRemovalSet (singleStarRemove F v)) :=
        {x | ⟨x.1.1, mem_starRemovalSet_of_mem_starRemovalSet_singleStarRemove hv x.2⟩ ∈
          starPieces G₁ S₁}
      let C_G : Set (starPieces G₁ S₁) :=
        {x | ∃ hx_s : x.1.1 ∈ singleStarRemoveSet F v,
          ⟨x.1.1, hx_s⟩ ∈ starRemovalSet (singleStarRemove F v)}
      have hiso_H : ∀ x ∉ C_H, ∀ y : starRemovalSet (singleStarRemove F v), ¬ H₁.Adj x y := by
        intro x hx y hadj
        apply hx
        simp only [C_H, Set.mem_ofPred_eq]
        rw [mem_starPieces_iff]; rintro w ⟨hw_single, hw_dp⟩
        have h1 := mem_starRemovalSet_iff.mp x.2 ⟨w.1, hw_single⟩ hw_dp
        refine ⟨fun hxw ↦ h1.1 (Subtype.ext (congrArg Subtype.val hxw : x.1.1 = w.1)),
          fun hxl ↦ ?_⟩
        have hy_surv : y.1.1 ∈ starRemovalSet F :=
          mem_starRemovalSet_of_mem_starRemovalSet_singleStarRemove hv y.2
        have hyw : (⟨y.1.1, hy_surv⟩ : starRemovalSet F) = w :=
          hxl.2.eq_of_adj ((by rfl : G₁.Adj _ ⟨y.1.1, hy_surv⟩ ↔ F.Adj x.1.1 y.1.1).mpr hadj)
            hxl.1.symm
        exact (mem_starRemovalSet_iff.mp y.2 ⟨w.1, hw_single⟩ hw_dp).1
          (Subtype.ext (congrArg Subtype.val hyw : y.1.1 = w.1))
      have hiso_G : ∀ x ∉ C_G, ∀ y : starPieces G₁ S₁, ¬ G₁'.Adj x y := by
        intro x hx y hadj
        have hx_s : x.1.1 ∈ singleStarRemoveSet F v := by
          rw [mem_singleStarRemoveSet_iff]
          exact ⟨(mem_starRemovalSet_iff.mp x.1.2 v hv).1,
            (mem_starRemovalSet_iff.mp x.1.2 v hv).2⟩
        have hx_not_s1 : ⟨x.1.1, hx_s⟩ ∉ starRemovalSet (singleStarRemove F v) := fun hm ↦
          hx ⟨hx_s, hm⟩
        rw [mem_starRemovalSet_iff] at hx_not_s1; push Not at hx_not_s1
        obtain ⟨w', hw'_dp, hw'_rel⟩ := hx_not_s1
        by_cases hxw : (⟨x.1.1, hx_s⟩ : singleStarRemoveSet F v) = w'
        · exact (mem_starPieces_iff.mp x.2 ⟨w'.1,
            by rw [← (congrArg Subtype.val hxw : x.1.1 = w'.1)]; exact x.1.2⟩
            ⟨w'.2, hw'_dp⟩).1 (Subtype.ext (congrArg Subtype.val hxw : x.1.1 = w'.1))
        · have hxl := hw'_rel hxw
          have hy_s : y.1.1 ∈ singleStarRemoveSet F v := by
            rw [mem_singleStarRemoveSet_iff]
            exact ⟨(mem_starRemovalSet_iff.mp y.1.2 v hv).1,
              (mem_starRemovalSet_iff.mp y.1.2 v hv).2⟩
          have hyw' : (⟨y.1.1, hy_s⟩ : singleStarRemoveSet F v) = w' :=
            hxl.2.eq_of_adj ((by rfl : (singleStarRemove F v).Adj _ ⟨y.1.1, hy_s⟩ ↔
              F.Adj x.1.1 y.1.1).mpr hadj) hxl.1.symm
          exact (mem_starPieces_iff.mp y.2 ⟨w'.1,
            by rw [← (congrArg Subtype.val hyw' : y.1.1 = w'.1)]; exact y.1.2⟩
            ⟨w'.2, hw'_dp⟩).1 (Subtype.ext (congrArg Subtype.val hyw' : y.1.1 = w'.1))
      have hu_CH : ⟨u, hu_s1⟩ ∈ C_H := by
        by_contra hu_not
        obtain ⟨y, hy⟩ := (show IsStarCenterAt H₁ k' ⟨u, hu_s1⟩ from hk').exists_adj
        exact hiso_H ⟨u, hu_s1⟩ hu_not y hy
      have hu_p : ⟨u.1, hu_surv⟩ ∈ starPieces G₁ S₁ := hu_CH
      have hu_CG : ⟨⟨u.1, hu_surv⟩, hu_p⟩ ∈ C_G := ⟨u.2, hu_s1⟩
      let e_CG : H₁.induce C_H ≃g G₁'.induce C_G :=
        { toFun := fun x ↦ ⟨⟨⟨x.1.1.1, mem_starRemovalSet_of_mem_starRemovalSet_singleStarRemove hv
            x.1.2⟩, x.2⟩, ⟨x.1.1.2, x.1.2⟩⟩
          invFun := fun y ↦ ⟨⟨⟨y.1.1.1, y.2.1⟩, y.2.2⟩, y.1.2⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl))
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl))
          map_rel_iff' := Iff.rfl }
      have hsc_CH : IsStarCenter (H₁.induce C_H) ⟨⟨u, hu_s1⟩, hu_CH⟩ :=
        ⟨k', (isStarCenterAt_induce_iff_of_compl_isolated k' hiso_H ⟨⟨u, hu_s1⟩, hu_CH⟩).mpr hk'⟩
      have hsc_CG : IsStarCenter (G₁'.induce C_G) ⟨⟨⟨u.1, hu_surv⟩, hu_p⟩, hu_CG⟩ :=
        (isStarCenter_iff_of_iso e_CG ⟨⟨u, hu_s1⟩, hu_CH⟩).mp hsc_CH
      obtain ⟨k₂, hk₂⟩ := hsc_CG
      have hsc_piece : IsStarCenter G₁' ⟨⟨u.1, hu_surv⟩, hu_p⟩ :=
        ⟨k₂, (isStarCenterAt_induce_iff_of_compl_isolated k₂ hiso_G
          ⟨⟨⟨u.1, hu_surv⟩, hu_p⟩, hu_CG⟩).mp hk₂⟩
      have hsc_G₁ : IsStarCenter G₁ ⟨u.1, hu_surv⟩ := by
        suffices hgen : ∀ (m : ℕ) {W_t : Type _} [Finite W_t] (G_t : SimpleGraph W_t),
            G_t.IsAcyclic → Nat.card W_t < n →
            ∀ (S_t : Set W_t), (∀ w ∈ S_t, HasDoublePendant G_t w) →
            ∀ (u_t : W_t) (hu_pt : u_t ∈ starPieces G_t S_t),
            IsStarCenter (G_t.induce (starPieces G_t S_t)) ⟨u_t, hu_pt⟩ →
            (Set.toFinite S_t).toFinset.card = m → IsStarCenter G_t u_t from
          hgen (Set.toFinite S₁).toFinset.card G₁ hG₁_acyc hG₁_lt S₁ hS₁_dp
            (⟨u.1, hu_surv⟩ : starRemovalSet F) hu_p hsc_piece rfl
        intro m; induction m using Nat.strong_induction_on with
        | ind m ihm =>
          intro W_t _ G_t hGt_acyc hGt_lt S_t hSt_dp u_t hu_pt hsc_pt hm
          by_cases hempty : (Set.toFinite S_t).toFinset = ∅
          · have hS_emp : ∀ w, w ∉ S_t := fun w hw ↦
              Finset.notMem_empty w (hempty ▸ (Set.Finite.mem_toFinset _).mpr hw)
            have huniv : starPieces G_t S_t = Set.univ := by
              ext x; simp only [mem_starPieces_iff, Set.mem_univ, iff_true]
              intro w hw; exact absurd hw (hS_emp w)
            let e_univ : G_t.induce (starPieces G_t S_t) ≃g G_t :=
              { toFun := fun x ↦ x.1
                invFun := fun y ↦ ⟨y, huniv ▸ Set.mem_univ y⟩
                left_inv := fun _ ↦ Subtype.ext rfl
                right_inv := fun _ ↦ rfl
                map_rel_iff' := Iff.rfl }
            exact (isStarCenter_iff_of_iso e_univ ⟨u_t, hu_pt⟩).mp hsc_pt
          · obtain ⟨w, hw_fs⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
            have hwS : w ∈ S_t := (Set.Finite.mem_toFinset _).mp hw_fs
            have hw_dpGt : HasDoublePendant G_t w := hSt_dp w hwS
            have hu_w : u_t ∈ singleStarRemoveSet G_t w := by
              rw [mem_singleStarRemoveSet_iff]
              exact mem_starPieces_iff.mp hu_pt w hwS
            let G₂ := singleStarRemove G_t w
            let S₂ : Set (singleStarRemoveSet G_t w) :=
              {z | ∃ hzS : z.1 ∈ S_t, z.1 ≠ w}
            have hS₂_dp : ∀ z ∈ S₂, HasDoublePendant G₂ z := by
              rintro z ⟨hzS, hzw⟩
              exact (hasDoublePendant_singleStarRemove_of_ne hw_dpGt (hSt_dp z.1 hzS) hzw).2
            let G₂' := G₂.induce (starPieces G₂ S₂)
            let D₁ : Set (starPieces G_t S_t) :=
              {x | ∃ hx_w : x.1 ∈ singleStarRemoveSet G_t w, ⟨x.1, hx_w⟩ ∈ starPieces G₂ S₂}
            have hiso_D₁ : ∀ x ∉ D₁, ∀ y : starPieces G_t S_t,
                ¬ (G_t.induce (starPieces G_t S_t)).Adj x y := by
              intro x hx y hadj
              have hx_w : x.1 ∈ singleStarRemoveSet G_t w := by
                rw [mem_singleStarRemoveSet_iff]; exact mem_starPieces_iff.mp x.2 w hwS
              have hx_not_p2 : ⟨x.1, hx_w⟩ ∉ starPieces G₂ S₂ := fun hm2 ↦ hx ⟨hx_w, hm2⟩
              rw [mem_starPieces_iff] at hx_not_p2; push Not at hx_not_p2
              obtain ⟨z, ⟨hzS, hzw⟩, hz_rel⟩ := hx_not_p2
              by_cases hxz : (⟨x.1, hx_w⟩ : singleStarRemoveSet G_t w) = z
              · exact (mem_starPieces_iff.mp x.2 z.1 hzS).1 (congrArg Subtype.val hxz)
              · have hxl := hz_rel hxz
                have hy_w : y.1 ∈ singleStarRemoveSet G_t w := by
                  rw [mem_singleStarRemoveSet_iff]; exact mem_starPieces_iff.mp y.2 w hwS
                have hyz : (⟨y.1, hy_w⟩ : singleStarRemoveSet G_t w) = z :=
                  hxl.2.eq_of_adj ((by rfl : G₂.Adj _ ⟨y.1, hy_w⟩ ↔ G_t.Adj x.1 y.1).mpr hadj)
                    hxl.1.symm
                exact (mem_starPieces_iff.mp y.2 z.1 hzS).1 (congrArg Subtype.val hyz)
            have hu_D₁ : ⟨u_t, hu_pt⟩ ∈ D₁ := by
              by_contra hu_not
              obtain ⟨k₃, hk₃⟩ := hsc_pt
              obtain ⟨y, hy⟩ := hk₃.exists_adj
              exact hiso_D₁ ⟨u_t, hu_pt⟩ hu_not y hy
            have hu_p2 : ⟨u_t, hu_w⟩ ∈ starPieces G₂ S₂ := hu_D₁.2
            have hy_mem_pt : ∀ y : starPieces G₂ S₂, y.1.1 ∈ starPieces G_t S_t := by
              intro y
              rw [mem_starPieces_iff]; intro z hzS
              by_cases hzw : z = w
              · subst hzw; exact mem_singleStarRemoveSet_iff.mp y.1.2
              · obtain ⟨hz_w, _⟩ :=
                  hasDoublePendant_singleStarRemove_of_ne hw_dpGt (hSt_dp z hzS) hzw
                have h1 := mem_starPieces_iff.mp y.2 ⟨z, hz_w⟩ ⟨hzS, hzw⟩
                exact ⟨fun hyz ↦ h1.1 (Subtype.ext hyz),
                  fun hyl ↦ h1.2 (mem_leafNeighbors_singleStarRemove_of_mem hz_w hyl)⟩
            let e_D₁ : (G_t.induce (starPieces G_t S_t)).induce D₁ ≃g G₂' :=
              { toFun := fun x ↦ ⟨⟨x.1.1, x.2.1⟩, x.2.2⟩
                invFun := fun y ↦ ⟨⟨y.1.1, hy_mem_pt y⟩, ⟨y.1.2, y.2⟩⟩
                left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
                right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
                map_rel_iff' := Iff.rfl }
            obtain ⟨k₃, hk₃⟩ := hsc_pt
            have hsc_D₁ : IsStarCenter ((G_t.induce (starPieces G_t S_t)).induce D₁)
                ⟨⟨u_t, hu_pt⟩, hu_D₁⟩ :=
              ⟨k₃, (isStarCenterAt_induce_iff_of_compl_isolated k₃ hiso_D₁
                ⟨⟨u_t, hu_pt⟩, hu_D₁⟩).mpr hk₃⟩
            have hsc_p2 : IsStarCenter G₂' ⟨⟨u_t, hu_w⟩, hu_p2⟩ :=
              (isStarCenter_iff_of_iso e_D₁ ⟨⟨u_t, hu_pt⟩, hu_D₁⟩).mp hsc_D₁
            have hcard_lt : (Set.toFinite S₂).toFinset.card < m := by
              rw [← hm, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
              refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
              · obtain ⟨y, hyS, rfl⟩ := Finset.mem_map.mp hz
                obtain ⟨hzS, _⟩ := (Set.Finite.mem_toFinset _).mp hyS
                exact (Set.Finite.mem_toFinset _).mpr hzS
              · obtain ⟨y, hyS, hyw⟩ := Finset.mem_map.mp (hsub hw_fs)
                exact ((Set.Finite.mem_toFinset _).mp hyS).2 hyw
            have hsc_G₂ : IsStarCenter G₂ ⟨u_t, hu_w⟩ :=
              ihm (Set.toFinite S₂).toFinset.card hcard_lt G₂ (hGt_acyc.induce _)
                (Nat.lt_trans (card_singleStarRemoveSet_lt w) hGt_lt)
                S₂ hS₂_dp ⟨u_t, hu_w⟩ hu_p2 hsc_p2 rfl
            exact ih (Nat.card W_t) hGt_lt hGt_acyc hw_dpGt ⟨u_t, hu_w⟩ hsc_G₂ rfl
      obtain ⟨m, hm⟩ := hsc_G₁
      exact ⟨m + 1, hu_surv, hm⟩

/-- **Lemma 3.14 (`lem:starremovalirrelevant`) for single star removal**: Performing a single
star removal at a vertex `v` having a double pendant in a finite forest `F` preserves and reflects
fort-irrelevance of every surviving vertex `u`. -/
theorem isFortIrrelevant_singleStarRemove_iff [Finite V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) {v : V} (hv : HasDoublePendant F v) (u : singleStarRemoveSet F v) :
    IsFortIrrelevant (singleStarRemove F v) u ↔ IsFortIrrelevant F u.1 :=
  (IsAcyclic.isFortIrrelevant_iff_isStarCenter
    (hF.induce (singleStarRemoveSet F v)) u).trans
    ((isStarCenter_singleStarRemove_iff hF hv u).trans
      (IsAcyclic.isFortIrrelevant_iff_isStarCenter hF u.1).symm)

end StarRemovalEquiv

/-! ### 3. Main Characterization Theorem for Well-Failed Trees (Theorem 3.15 & Corollary 3.16) -/

section WellFailedTrees

variable {V : Type*}

private lemma iso_pathGraph_of_card_le_two [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Nat.card V ≤ 2) :
    ∃ n, n ∈ ({1, 2, 3, 4, 6} : Set ℕ) ∧ Nonempty (T ≃g pathGraph n) := by
  have : Nonempty V := hT.nonempty
  have hpos : 1 ≤ Nat.card V := Nat.card_pos
  have hnohd : ∀ v, ¬ IsHighDegree T v := by
    intro v ⟨a, b, c, hab, hac, hbc, hva, hvb, hvc⟩
    have h4 : 4 ≤ ({v, a, b, c} : Set V).ncard := by
      have hne_va : v ≠ a := T.ne_of_adj hva
      have hne_vb : v ≠ b := T.ne_of_adj hvb
      have hne_vc : v ≠ c := T.ne_of_adj hvc
      rw [Set.ncard_insert_of_notMem (by simp [hne_va, hne_vb, hne_vc]) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp [hab, hac]) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp [hbc]) (Set.toFinite _), Set.ncard_singleton]
    have hle : ({v, a, b, c} : Set V).ncard ≤ Nat.card V := by
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    omega
  by_cases h1 : Nat.card V = 1
  · have hsub : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨v₀⟩ := hT.nonempty
    refine ⟨1, by simp, ⟨⟨⟨fun _ ↦ 0, fun _ ↦ v₀, fun x ↦ Subsingleton.elim _ x,
      fun _ ↦ Subsingleton.elim _ _⟩, ?_⟩⟩⟩
    intro a b; rw [Subsingleton.elim a b]; simp
  · obtain ⟨e⟩ := exists_iso_pathGraph_of_no_highDegree hT (by omega) hnohd
    exact ⟨Nat.card V, by simp; omega, ⟨e⟩⟩

private lemma exists_isMinimalFort_three_le_of_not_isLeafy_of_hasDoublePendant [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hnotLeafy : ¬ IsLeafy T)
    (hcard3 : 3 ≤ Nat.card V) (_hex : ∃ v, HasDoublePendant T v) :
    ∃ W : Set V, IsMinimalFort T W ∧ 3 ≤ W.ncard := by
  have hy_ex : ∃ y : V, ¬ T.IsLeaf y ∧ ¬ HasDoublePendant T y := by
    by_contra hall; push Not at hall
    exact hnotLeafy fun y hnl ↦ hall y hnl
  obtain ⟨y, hy_nl, hy_ndp⟩ := hy_ex
  have hy_surv : y ∈ starRemovalSet T := by
    rw [mem_starRemovalSet_iff]; intro v hv
    exact ⟨fun hyv ↦ hy_ndp (hyv ▸ hv), fun hyl ↦ hy_nl hyl.2⟩
  have hnot_dp_of_surv : ∀ x ∈ starRemovalSet T, ∀ w', ¬ AreDoublePendants T x w' := by
    intro x hx w' ⟨hne, hxl, hw'l, c, hcx, hcw'⟩
    exact (mem_starRemovalSet_iff.mp hx c ⟨x, w', hne, ⟨hcx, hxl⟩, ⟨hcw', hw'l⟩⟩).2 ⟨hcx, hxl⟩
  by_cases hB1 : ∃ w' : starRemovalSet T, HasDoublePendant (starRemove T) w'
  · obtain ⟨w', a', b', hab', ha', hb'⟩ := hB1
    have hdp' : AreDoublePendants (starRemove T) a' b' := ⟨hab', ha'.2, hb'.2, w', ha'.1, hb'.1⟩
    have ha'_not_irr : ¬ IsFortIrrelevant (starRemove T) a' := fun hirr ↦
      hirr {a', b'} hdp'.isMinimalFort_pair (Set.mem_insert a' {b'})
    have ha_not_irr : ¬ IsFortIrrelevant T a'.1 := fun hirr ↦
      ha'_not_irr ((isFortIrrelevant_starRemove_iff hT.isAcyclic a').mpr hirr)
    rw [isFortIrrelevant_iff] at ha_not_irr; push Not at ha_not_irr
    obtain ⟨W, hW, ha'W⟩ := ha_not_irr
    exact ⟨W, hW, IsMinimalFort.three_le_ncard_of_not_areDoublePendants hT hcard3 hW ha'W
      (hnot_dp_of_surv a'.1 a'.2)⟩
  · push Not at hB1
    obtain ⟨W', hW', hyW'⟩ := IsAcyclic.exists_isMinimalFort_mem_of_no_doublePendant
      (hT.isAcyclic.induce (starRemovalSet T)) hB1 ⟨y, hy_surv⟩
    have hy'_not_irr : ¬ IsFortIrrelevant (starRemove T) ⟨y, hy_surv⟩ := fun hirr ↦
      hirr W' hW' hyW'
    have hy_not_irr : ¬ IsFortIrrelevant T y := fun hirr ↦
      hy'_not_irr ((isFortIrrelevant_starRemove_iff hT.isAcyclic ⟨y, hy_surv⟩).mpr hirr)
    rw [isFortIrrelevant_iff] at hy_not_irr; push Not at hy_not_irr
    obtain ⟨W, hW, hyW⟩ := hy_not_irr
    exact ⟨W, hW, IsMinimalFort.three_le_ncard_of_not_areDoublePendants hT hcard3 hW hyW
      (hnot_dp_of_surv y hy_surv)⟩

private lemma pendentGenStar_leg_fort_step {T : SimpleGraph V}
    {v : V} {L : List V} (hL : IsPendentPath T v L) (hl2 : 2 ≤ L.length)
    {W : Set V} (hW : IsFort T W)
    (hlastW : L[L.length - 1]'(by omega) ∈ W) :
    (v ∈ W ∨ L[0]'(by omega) ∈ W) ∧
      ∀ k (hk : k + 1 < L.length), L[k]'(by omega) ∈ W ∨ L[k + 1]'hk ∈ W := by
  let f (i : ℕ) (hi : i ≤ L.length) : V := if h0 : i = 0 then v else L[i - 1]'(by omega)
  have hf_adj : ∀ i (hi : i < L.length), T.Adj (f i (by omega)) (f (i + 1) (by omega)) := by
    intro i hi
    cases i with
    | zero => simpa [f] using hL.2.2.2.1
    | succ m =>
      have hidx : m + 1 - 1 = m := by omega
      have hidx2 : m + 1 + 1 - 1 = m + 1 := by omega
      simpa [f, hidx, hidx2] using hL.2.2.2.2.1 m hi
  have hf_nbrs : ∀ i (hi1 : 1 ≤ i) (hi2 : i < L.length),
      ∀ z, T.Adj (f i (by omega)) z → z = f (i - 1) (by omega) ∨ z = f (i + 1) (by omega) := by
    intro i hi1 hi2 z hadj
    cases i with
    | zero => omega
    | succ m =>
      have hidx : m + 1 - 1 = m := by omega
      simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hidx] at hadj
      cases m with
      | zero =>
        rcases hL.adj_zero_or hadj with rfl | ⟨h1, rfl⟩
        · exact Or.inl (by simp [f])
        · exact Or.inr (by simp [f])
      | succ m =>
        cases hL.adj_succ_or (by omega : 1 ≤ m + 1) (by omega : m + 1 < L.length) hadj with
        | inl hq1 =>
          subst hq1
          exact Or.inl (by simp [f])
        | inr hq2 =>
          obtain ⟨hn, rfl⟩ := hq2
          exact Or.inr (by simp [f])
  have hstep : ∀ i (hi : i < L.length),
      f i (by omega) ∉ W → f (i + 1) (by omega) ∉ W → False := by
    suffices hdown : ∀ d i (hi : i < L.length), L.length - 1 - i ≤ d →
        f i (by omega) ∉ W → f (i + 1) (by omega) ∉ W → False from
      fun i hi h0 h1 ↦ hdown (L.length - 1 - i) i hi (le_refl _) h0 h1
    intro d; induction d with
    | zero =>
      intro i hi hle h0 h1
      have hid : i + 1 = L.length := by omega
      have hflast : f (i + 1) (by omega) = L[L.length - 1]'(by omega) := by
        simp only [f, hid, Nat.ne_of_gt (by omega : 0 < L.length), ↓reduceDIte]
      exact h1 (hflast ▸ hlastW)
    | succ d ih =>
      intro i hi hle h0 h1
      by_cases hid : i + 1 = L.length
      · have hflast : f (i + 1) (by omega) = L[L.length - 1]'(by omega) := by
          simp only [f, hid, Nat.ne_of_gt (by omega : 0 < L.length), ↓reduceDIte]
        exact h1 (hflast ▸ hlastW)
      · have hi_lt : i + 1 < L.length := by omega
        have hi2_le : i + 2 ≤ L.length := by omega
        have h2 : f (i + 2) hi2_le ∉ W := fun h2W ↦ by
          obtain ⟨z, hzW, hzne, hadj⟩ :=
            hW.exists_ne_adj_mem_of_adj h1 h2W (hf_adj (i + 1) hi_lt)
          rcases hf_nbrs (i + 1) (by omega) hi_lt z hadj with rfl | rfl
          · exact h0 hzW
          · exact hzne rfl
        exact ih (i + 1) hi_lt (by omega) h1 h2
  refine ⟨?_, fun k hk ↦ ?_⟩
  · by_cases hv : v ∈ W
    · exact Or.inl hv
    · right; by_contra h0
      exact hstep 0 (by omega) (by simpa [f] using hv) (by simpa [f] using h0)
  · by_cases hkW : L[k]'(by omega) ∈ W
    · exact Or.inl hkW
    · right; by_contra hk1W
      exact hstep (k + 1) hk (by simpa [f] using hkW) (by simpa [f] using hk1W)

private lemma pendentGenStar_leg_interval_lower_bound [Finite V] {T : SimpleGraph V}
    {v : V} {L : List V} (hL : IsPendentPath T v L) (hl2 : 2 ≤ L.length)
    {W : Set V} (hW : IsFort T W)
    (hlastW : L[L.length - 1]'(by omega) ∈ W) :
    L.length / 2 + 1 ≤ ((insert v {x | x ∈ L}) ∩ W).ncard := by
  classical
  obtain ⟨hv0, hpair⟩ := pendentGenStar_leg_fort_step hL hl2 hW hlastW
  let f (i : ℕ) (hi : i ≤ L.length) : V := if h0 : i = 0 then v else L[i - 1]'(by omega)
  have hf_mem : ∀ i (hi : i ≤ L.length), f i hi ∈ insert v {x | x ∈ L} := by
    intro i hi; cases i with
    | zero => exact Or.inl (by simp [f])
    | succ m =>
      dsimp only [f]
      exact Or.inr (List.getElem_mem (by omega))
  have hf_inj : ∀ i j (hi : i ≤ L.length) (hj : j ≤ L.length), f i hi = f j hj → i = j := by
    intro i j hi hj heq
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ m =>
        simp only [f, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at heq
        exact absurd (heq ▸ List.getElem_mem (by omega)) hL.2.2.1
    | succ m =>
      cases j with
      | zero =>
        simp only [f, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by omega)) hL.2.2.1
      | succ k =>
        simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte] at heq
        have hidx := (List.nodup_iff_injective_getElem.mp hL.2.1)
          (a₁ := ⟨m, by omega⟩) (a₂ := ⟨k, by omega⟩) heq
        simp at hidx; omega
  have hf_pair_mem : ∀ j (hj : j < L.length / 2),
      f (2 * j) (by omega) ∈ W ∨ f (2 * j + 1) (by omega) ∈ W := by
    intro j hj
    cases j with
    | zero => simpa [f] using hv0
    | succ j =>
      have hk := hpair (2 * j + 1) (by omega)
      have h1 : f (2 * (j + 1)) (by omega) = L[2 * j + 1]'(by omega) := by
        by_cases h0 : 2 * (j + 1) = 0
        · omega
        · simp only [f, h0, ↓reduceDIte]; congr 1
      have h2 : f (2 * (j + 1) + 1) (by omega) = L[2 * j + 2]'(by omega) := by
        by_cases h0 : 2 * (j + 1) + 1 = 0
        · omega
        · simp only [f, h0, ↓reduceDIte]; congr 1
      rw [h1, h2]; exact hk
  let idx : Fin (L.length / 2 + 1) → ℕ := fun j ↦
    if hj : j.1 < L.length / 2 then
      if f (2 * j.1) (by omega) ∈ W then 2 * j.1 else 2 * j.1 + 1
    else L.length
  have hidx_le : ∀ j, idx j ≤ L.length := fun j ↦ by
    dsimp only [idx]; split_ifs <;> omega
  have hidx_memW : ∀ j, f (idx j) (hidx_le j) ∈ W := fun j ↦ by
    dsimp only [idx]; split_ifs with hj h0
    · exact h0
    · exact (hf_pair_mem j.1 hj).resolve_left h0
    · have hflast : f L.length (by omega) = L[L.length - 1]'(by omega) := by
        simp only [f, Nat.ne_of_gt (by omega : 0 < L.length), ↓reduceDIte]
      exact hflast ▸ hlastW
  have hidx_inj : Function.Injective idx := by
    intro j₁ j₂ heq
    have hlt1 := j₁.isLt; have hlt2 := j₂.isLt
    dsimp only [idx] at heq
    split_ifs at heq with hj1 hj2 hj1' hj2' <;> exact Fin.ext (by omega)
  let g : Fin (L.length / 2 + 1) → ((insert v {x | x ∈ L}) ∩ W : Set V) := fun j ↦
    ⟨f (idx j) (hidx_le j), hf_mem (idx j) (hidx_le j), hidx_memW j⟩
  have hg_inj : Function.Injective g := fun j₁ j₂ heq ↦
    hidx_inj (hf_inj _ _ (hidx_le j₁) (hidx_le j₂) (congrArg Subtype.val heq))
  have : Fintype ((insert v {x | x ∈ L}) ∩ W : Set V) := Set.Finite.fintype (Set.toFinite _)
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  simpa using Fintype.card_le_of_injective g hg_inj

private lemma walk_from_pendentPath_mem_center {T : SimpleGraph V} {v : V} {L : List V}
    (hL : IsPendentPath T v L) {m : ℕ} (hm : m < L.length) {x : V} (hx_not : x ∉ L)
    (r : T.Walk L[m] x) (hr : r.IsPath) : v ∈ r.support := by
  suffices hgen : ∀ {u x : V} (r : T.Walk u x), r.IsPath → x ∉ L →
      ∀ (m : ℕ) (hm : m < L.length), u = L[m] → v ∈ r.support from
    hgen r hr hx_not m hm rfl
  intro u x r; induction r with
  | nil => intro _ hx_not m hm hu; exact absurd (hu ▸ List.getElem_mem hm) hx_not
  | @cons u y z hadj r' ih =>
    intro hr hx_not m hm hu; subst hu
    rw [Walk.cons_isPath_iff] at hr
    cases m with
    | zero =>
      rcases hL.adj_zero_or hadj with rfl | ⟨h1, rfl⟩
      · exact List.mem_cons_of_mem _ r'.start_mem_support
      · exact List.mem_cons_of_mem _ (ih hr.1 hx_not 1 h1 rfl)
    | succ m =>
      rcases hL.adj_succ_or (by omega) hm hadj with rfl | ⟨hn, rfl⟩
      · exact List.mem_cons_of_mem _ (ih hr.1 hx_not m (by omega) rfl)
      · exact List.mem_cons_of_mem _ (ih hr.1 hx_not (m + 2) hn rfl)

private lemma ncard_standardTwoLegWhiteSet_eq [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {v : V} {L₁ L₂ : List V} (hL₁ : IsPendentPath T v L₁) (hL₂ : IsPendentPath T v L₂)
    (hne : L₁ ≠ L₂) :
    (standardTwoLegWhiteSet L₁ L₂).ncard = (L₁.length / 2 + 1) + (L₂.length / 2 + 1) := by
  have hd := hL₁.disjoint_of_ne hT hL₂ hne
  rw [standardTwoLegWhiteSet_def, Set.ncard_union_eq
      (hd.mono (fun _ ↦ legStandardWhiteSet_subset_mem) (fun _ ↦ legStandardWhiteSet_subset_mem))
      (Set.toFinite _) (Set.toFinite _),
    ncard_legStandardWhiteSet hL₁.2.1 hL₁.1, ncard_legStandardWhiteSet hL₂.2.1 hL₂.1]

private lemma not_isWellFailed_of_two_pendentGenStars_not_doubleGenStar [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hndp : ∀ v, ¬ HasDoublePendant T v)
    (htwo : ∃ u v, u ≠ v ∧ IsHighDegree T u ∧ IsHighDegree T v)
    (hnotDGS : ¬ IsDoubleGenStar T) {R₁ R₂ : Set V} (hR12 : R₁ ≠ R₂)
    (hR₁ : IsPendentGenStar T R₁) (hR₂ : IsPendentGenStar T R₂) :
    ¬ IsWellFailed T := by
  classical
  intro hWF
  obtain ⟨v₁, k₁, L₁, hk₁2, hv₁_hd, hL₁inj, hL₁, hR₁_eq, hne₁, hconn₁, hno_edge₁, _⟩ := hR₁
  obtain ⟨v₂, k₂, L₂, hk₂2, hv₂_hd, hL₂inj, hL₂, hR₂_eq, hne₂, hconn₂, hno_edge₂, _⟩ := hR₂
  have hv12 : v₁ ≠ v₂ := by
    rintro rfl
    obtain ⟨u, w, huw, hu_hd, hw_hd⟩ := htwo
    have hz_ex : ∃ z, IsHighDegree T z ∧ z ≠ v₁ := by
      by_cases huv : u = v₁
      · exact ⟨w, hw_hd, fun h ↦ huw (huv.trans h.symm)⟩
      · exact ⟨u, hu_hd, huv⟩
    obtain ⟨z, hz_hd, hzv⟩ := hz_ex
    have hz_not_R₁ : z ∉ R₁ := by
      rw [hR₁_eq]; rintro (rfl | hmem)
      · exact hzv rfl
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
        obtain ⟨i, hzi⟩ := hmem
        exact (hL₁ i).not_isHighDegree_of_mem hzi hz_hd
    have hz_not_R₂ : z ∉ R₂ := by
      rw [hR₂_eq]; rintro (rfl | hmem)
      · exact hzv rfl
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
        obtain ⟨i, hzi⟩ := hmem
        exact (hL₂ i).not_isHighDegree_of_mem hzi hz_hd
    have hsub12 : R₁ ⊆ R₂ := by
      intro x hx₁; by_contra hx₂
      rw [hR₁_eq] at hx₁
      rcases hx₁ with rfl | hmem
      · exact hx₂ (hR₂_eq ▸ Or.inl rfl)
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
        obtain ⟨i, hxi⟩ := hmem
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hxi
        obtain ⟨p, hv_not_p⟩ := hconn₂ _ ⟨Set.mem_univ _, hx₂⟩ z ⟨Set.mem_univ _, hz_not_R₂⟩
        have hz_not_L₁ : z ∉ L₁ i := fun hzL ↦
          hz_not_R₁ (hR₁_eq ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, hzL⟩))
        have hv_in := walk_from_pendentPath_mem_center (hL₁ i) hm hz_not_L₁ p.toPath.1 p.toPath.2
        exact hv_not_p (Walk.support_toPath_subset_support p hv_in)
    have hsub21 : R₂ ⊆ R₁ := by
      intro x hx₂; by_contra hx₁
      rw [hR₂_eq] at hx₂
      rcases hx₂ with rfl | hmem
      · exact hx₁ (hR₁_eq ▸ Or.inl rfl)
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
        obtain ⟨i, hxi⟩ := hmem
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hxi
        obtain ⟨p, hv_not_p⟩ := hconn₁ _ ⟨Set.mem_univ _, hx₁⟩ z ⟨Set.mem_univ _, hz_not_R₁⟩
        have hz_not_L₂ : z ∉ L₂ i := fun hzL ↦
          hz_not_R₂ (hR₂_eq ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, hzL⟩))
        have hv_in := walk_from_pendentPath_mem_center (hL₂ i) hm hz_not_L₂ p.toPath.1 p.toPath.2
        exact hv_not_p (Walk.support_toPath_subset_support p hv_in)
    exact hR12 (Set.Subset.antisymm hsub12 hsub21)
  have hdisj_R : Disjoint R₁ R₂ := by
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    rw [hR₁_eq] at hx₁; rw [hR₂_eq] at hx₂
    rcases hx₁ with rfl | hmem₁
    · rcases hx₂ with rfl | hmem₂
      · exact hv12 rfl
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem₂
        obtain ⟨j, hv₁j⟩ := hmem₂
        exact (hL₂ j).not_isHighDegree_of_mem hv₁j hv₁_hd
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem₁
      obtain ⟨i, hxi⟩ := hmem₁
      rcases hx₂ with rfl | hmem₂
      · exact (hL₁ i).not_isHighDegree_of_mem hxi hv₂_hd
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem₂
        obtain ⟨j, hxj⟩ := hmem₂
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hxi
        obtain ⟨p, hp, _, hsupp⟩ := (hL₁ i).exists_isPath m hm
        have hv₂_not : v₂ ∉ p.support := fun hv₂p ↦ by
          rcases hsupp v₂ hv₂p with rfl | ⟨t, _, rfl⟩
          · exact hv12 rfl
          · exact (hL₁ i).not_isHighDegree_of_mem (List.getElem_mem _) hv₂_hd
        have hv₁_not_L₂ : v₁ ∉ L₂ j := fun hv₁L ↦
          (hL₂ j).not_isHighDegree_of_mem hv₁L hv₁_hd
        obtain ⟨n', hn', heq⟩ := List.getElem_of_mem hxj
        generalize (L₁ i)[m] = y at p hp hv₂_not heq
        subst heq
        have hv₂_in := walk_from_pendentPath_mem_center (hL₂ j) hn' hv₁_not_L₂
          p.reverse hp.reverse
        exact hv₂_not (by simpa using hv₂_in)
  have hnot_adj12 : ¬ T.Adj v₁ v₂ := by
    intro hadj12
    apply hnotDGS
    refine ⟨hT, v₁, v₂, hv12, hv₁_hd, hv₂_hd, hadj12, fun z hz_hd ↦ ?_⟩
    by_contra hnot; push Not at hnot
    have hz_not_R₁ : z ∉ R₁ := by
      rw [hR₁_eq]; rintro (rfl | hmem)
      · exact hnot.1 rfl
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
        obtain ⟨i, hzi⟩ := hmem; exact (hL₁ i).not_isHighDegree_of_mem hzi hz_hd
    have hz_not_R₂ : z ∉ R₂ := by
      rw [hR₂_eq]; rintro (rfl | hmem)
      · exact hnot.2 rfl
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
        obtain ⟨i, hzi⟩ := hmem; exact (hL₂ i).not_isHighDegree_of_mem hzi hz_hd
    have hv₁_not_R₂ : v₁ ∉ R₂ := Set.disjoint_left.mp hdisj_R (hR₁_eq ▸ Or.inl rfl)
    have hv₂_not_R₁ : v₂ ∉ R₁ := Set.disjoint_right.mp hdisj_R (hR₂_eq ▸ Or.inl rfl)
    obtain ⟨p, hv₂_not_p⟩ := hconn₂ v₁ ⟨Set.mem_univ _, hv₁_not_R₂⟩ z ⟨Set.mem_univ _, hz_not_R₂⟩
    obtain ⟨q, hv₁_not_q⟩ := hconn₁ v₂ ⟨Set.mem_univ _, hv₂_not_R₁⟩ z ⟨Set.mem_univ _, hz_not_R₁⟩
    have hp_path : (Walk.cons hadj12.symm p.toPath.1).IsPath :=
      p.toPath.2.cons fun hm ↦ hv₂_not_p (Walk.support_toPath_subset_support p hm)
    have hpeq := (hT.existsUnique_path v₂ z).unique hp_path q.toPath.2
    have hv₁_in : v₁ ∈ q.toPath.1.support := by
      rw [← hpeq]; exact List.mem_cons_of_mem _ p.toPath.1.start_mem_support
    exact hv₁_not_q (Walk.support_toPath_subset_support q hv₁_in)
  have hne_i1 : (Finset.univ : Finset (Fin k₁)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hne_i2 : (Finset.univ : Finset (Fin k₂)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₁, _, hi₁_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ (L₁ i).length) hne_i1
  obtain ⟨i₂, _, hi₂_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ (L₂ i).length) hne_i2
  obtain ⟨j₁, hj₁_ne⟩ : ∃ j₁ : Fin k₁, j₁ ≠ i₁ := by
    by_cases h0 : (⟨0, by omega⟩ : Fin k₁) = i₁
    · exact ⟨⟨1, by omega⟩, fun h ↦ by
        have := congrArg Fin.val (h.trans h0.symm); dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  obtain ⟨j₂, hj₂_ne⟩ : ∃ j₂ : Fin k₂, j₂ ≠ i₂ := by
    by_cases h0 : (⟨0, by omega⟩ : Fin k₂) = i₂
    · exact ⟨⟨1, by omega⟩, fun h ↦ by
        have := congrArg Fin.val (h.trans h0.symm); dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  let r := (standardTwoLegWhiteSet (L₁ i₁) (L₁ j₁)).ncard
  have hwf_eq := isWellFailed_iff_forall_isMinimalFort_ncard_eq.mp hWF
  have hmf_1 : IsMinimalFort T (standardTwoLegWhiteSet (L₁ i₁) (L₁ j₁)) :=
    isMinimalFort_standardTwoLegWhiteSet hT (hL₁ i₁) (hL₁ j₁) (fun h ↦ hj₁_ne (hL₁inj h).symm)
  have hmf_2 : IsMinimalFort T (standardTwoLegWhiteSet (L₂ i₂) (L₂ j₂)) :=
    isMinimalFort_standardTwoLegWhiteSet hT (hL₂ i₂) (hL₂ j₂) (fun h ↦ hj₂_ne (hL₂inj h).symm)
  have hr1 : ((L₁ i₁).length / 2 + 1) + ((L₁ j₁).length / 2 + 1) = r := by
    rw [← ncard_standardTwoLegWhiteSet_eq hT (hL₁ i₁) (hL₁ j₁)
      (fun h ↦ hj₁_ne (hL₁inj h).symm)]
  have hr2 : ((L₂ i₂).length / 2 + 1) + ((L₂ j₂).length / 2 + 1) = r := by
    rw [← ncard_standardTwoLegWhiteSet_eq hT (hL₂ i₂) (hL₂ j₂)
      (fun h ↦ hj₂_ne (hL₂inj h).symm), hwf_eq _ _ hmf_2 hmf_1]
  have hlen_j1 : (L₁ j₁).length ≤ (L₁ i₁).length := hi₁_max j₁ (Finset.mem_univ j₁)
  have hlen_j2 : (L₂ j₂).length ≤ (L₂ i₂).length := hi₂_max j₂ (Finset.mem_univ j₂)
  have hli1_ge2 : 2 ≤ (L₁ i₁).length := by
    by_contra hlt2
    have h1 : (L₁ i₁).length = 1 := by have := (hL₁ i₁).1; omega
    have h2 : (L₁ j₁).length = 1 := by have := (hL₁ j₁).1; omega
    have hlf1 := (hL₁ i₁).isLeaf_last; have hlf2 := (hL₁ j₁).isLeaf_last
    have hi1_0 : (L₁ i₁).length - 1 = 0 := by omega
    have hj1_0 : (L₁ j₁).length - 1 = 0 := by omega
    simp only [hi1_0] at hlf1; simp only [hj1_0] at hlf2
    have hne_end : (L₁ i₁)[0]'(hL₁ i₁).1 ≠ (L₁ j₁)[0]'(hL₁ j₁).1 := fun h ↦
      hj₁_ne (hL₁inj ((hL₁ i₁).eq_of_getElem_zero_eq (hL₁ j₁) h)).symm
    exact hndp v₁ ⟨_, _, hne_end, ⟨(hL₁ i₁).2.2.2.1, hlf1⟩, ⟨(hL₁ j₁).2.2.2.1, hlf2⟩⟩
  have hli2_ge2 : 2 ≤ (L₂ i₂).length := by
    by_contra hlt2
    have h1 : (L₂ i₂).length = 1 := by have := (hL₂ i₂).1; omega
    have h2 : (L₂ j₂).length = 1 := by have := (hL₂ j₂).1; omega
    have hlf1 := (hL₂ i₂).isLeaf_last; have hlf2 := (hL₂ j₂).isLeaf_last
    have hi2_0 : (L₂ i₂).length - 1 = 0 := by omega
    have hj2_0 : (L₂ j₂).length - 1 = 0 := by omega
    simp only [hi2_0] at hlf1; simp only [hj2_0] at hlf2
    have hne_end : (L₂ i₂)[0]'(hL₂ i₂).1 ≠ (L₂ j₂)[0]'(hL₂ j₂).1 := fun h ↦
      hj₂_ne (hL₂inj ((hL₂ i₂).eq_of_getElem_zero_eq (hL₂ j₂) h)).symm
    exact hndp v₂ ⟨_, _, hne_end, ⟨(hL₂ i₂).2.2.2.1, hlf1⟩, ⟨(hL₂ j₂).2.2.2.1, hlf2⟩⟩
  obtain ⟨W, hW, hw1W, hw2W⟩ := IsTree.exists_isMinimalFort_pair_of_isLeaf hT hndp
    (hL₁ i₁).isLeaf_last (hL₂ i₂).isLeaf_last
  have hW_card : W.ncard = r := hwf_eq W _ hW hmf_1
  let S₁ : Set V := insert v₁ {x | x ∈ L₁ i₁}
  let S₂ : Set V := insert v₂ {x | x ∈ L₂ i₂}
  have hS1_sub : S₁ ⊆ R₁ := fun x hx ↦ hR₁_eq ▸ hx.imp_right fun hxL ↦
    Set.mem_iUnion.mpr ⟨i₁, hxL⟩
  have hS2_sub : S₂ ⊆ R₂ := fun x hx ↦ hR₂_eq ▸ hx.imp_right fun hxL ↦
    Set.mem_iUnion.mpr ⟨i₂, hxL⟩
  have hlb1 : (L₁ i₁).length / 2 + 1 ≤ (S₁ ∩ W).ncard :=
    pendentGenStar_leg_interval_lower_bound (hL₁ i₁) hli1_ge2 hW.1 hw1W
  have hlb2 : (L₂ i₂).length / 2 + 1 ≤ (S₂ ∩ W).ncard :=
    pendentGenStar_leg_interval_lower_bound (hL₂ i₂) hli2_ge2 hW.1 hw2W
  have hdisj_S : Disjoint (S₁ ∩ W) (S₂ ∩ W) :=
    (hdisj_R.mono hS1_sub hS2_sub).mono Set.inter_subset_left Set.inter_subset_left
  have hunion_le : ((S₁ ∩ W) ∪ (S₂ ∩ W)).ncard ≤ W.ncard :=
    Set.ncard_le_ncard (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
      (Set.toFinite _)
  rw [Set.ncard_union_eq hdisj_S (Set.toFinite _) (Set.toFinite _), hW_card] at hunion_le
  have hS1_eq : (S₁ ∩ W).ncard = r / 2 := by omega
  have hS2_eq : (S₂ ∩ W).ncard = r / 2 := by omega
  have hr_even : r % 2 = 0 := by omega
  have hr_ge4 : 4 ≤ r := by omega
  have hlj1_ge2 : 2 ≤ (L₁ j₁).length := by omega
  have hW_eq_union : (S₁ ∩ W) ∪ (S₂ ∩ W) = W :=
    Set.eq_of_subset_of_ncard_le (Set.union_subset Set.inter_subset_right Set.inter_subset_right)
      (by rw [Set.ncard_union_eq hdisj_S (Set.toFinite _) (Set.toFinite _), hW_card]; omega)
      (Set.toFinite _)
  have hW_disj_Lj1 : Disjoint W {x | x ∈ L₁ j₁} := by
    rw [Set.disjoint_left]; intro x hxW hxLj
    have hdisj_legs : Disjoint {y | y ∈ L₁ i₁} {y | y ∈ L₁ j₁} :=
      (hL₁ i₁).disjoint_of_ne hT (hL₁ j₁) (fun h ↦ hj₁_ne (hL₁inj h).symm)
    rcases (Set.ext_iff.mp hW_eq_union x).mpr hxW with ⟨hxS1, _⟩ | ⟨hxS2, _⟩
    · rcases hxS1 with rfl | hxLi
      · exact (hL₁ j₁).2.2.1 hxLj
      · exact Set.disjoint_left.mp hdisj_legs hxLi hxLj
    · exact Set.disjoint_left.mp hdisj_R
        (hR₁_eq ▸ Or.inr (Set.mem_iUnion.mpr ⟨j₁, hxLj⟩)) (hS2_sub hxS2)
  have hv₁W : v₁ ∈ W := by
    by_contra hv₁_not
    obtain ⟨hv0, _⟩ := pendentGenStar_leg_fort_step (hL₁ i₁) hli1_ge2 hW.1 hw1W
    have h0W : (L₁ i₁)[0]'(by omega) ∈ W := hv0.resolve_left hv₁_not
    obtain ⟨u, huW, hune, hv₁u⟩ := hW.1.exists_ne_adj_mem_of_adj hv₁_not h0W (hL₁ i₁).2.2.2.1
    rcases (Set.ext_iff.mp hW_eq_union u).mpr huW with ⟨huS1, _⟩ | ⟨huS2, _⟩
    · rcases huS1 with rfl | huLi
      · exact hv₁_not huW
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem huLi
        cases m with
        | zero => exact hune rfl
        | succ m =>
          have d1 := (hL₁ i₁).dist_eq hT hm
          have d2 := dist_eq_length_of_isPath hT (isPath_cons_nil hv₁u)
          rw [d1] at d2; simp at d2
    · rcases huS2 with rfl | huLj
      · exact hnot_adj12 hv₁u
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem huLj
        cases m with
        | zero =>
          rcases (hL₂ i₂).adj_zero_or hv₁u.symm with rfl | ⟨h1, heq⟩
          · exact hv12 rfl
          · exact (hL₂ i₂).not_isHighDegree_of_mem (heq ▸ List.getElem_mem h1) hv₁_hd
        | succ m =>
          cases (hL₂ i₂).adj_succ_or (by omega) hm hv₁u.symm with
          | inl hq1 =>
            exact (hL₂ i₂).not_isHighDegree_of_mem
              (hq1 ▸ List.getElem_mem (by omega)) hv₁_hd
          | inr hq2 =>
            obtain ⟨hn, heq⟩ := hq2
            exact (hL₂ i₂).not_isHighDegree_of_mem (heq ▸ List.getElem_mem hn) hv₁_hd
  let A : Set V := {x | x ∈ L₁ j₁} ∩ adjustedGenStarWhiteSet T v₁
  let W' : Set V := W ∪ A
  have hW'_fort : IsFort T W' := by
    refine ⟨Set.Nonempty.mono Set.subset_union_left hW.1.nonempty,
      fun x hxW' ⟨u, ⟨hxu, huW'⟩, huniq⟩ ↦ ?_⟩
    by_cases hxL : x ∈ L₁ j₁
    · have hx_not_adj : x ∉ adjustedGenStarWhiteSet T v₁ := fun hm ↦
        hxW' (Or.inr ⟨hxL, hm⟩)
      obtain ⟨w₁, w₂, hw12, hw1, hw2, hxw1, hxw2⟩ :=
        (hL₁ j₁).exists_two_nbrs_in_adjusted hT hlj1_ge2 hxL hx_not_adj
      have hsub : insert v₁ A ⊆ W' := by
        rintro y (rfl | hy); exacts [Or.inl hv₁W, Or.inr hy]
      exact hw12 ((huniq w₁ ⟨hxw1, hsub hw1⟩).trans (huniq w₂ ⟨hxw2, hsub hw2⟩).symm)
    · have huW : u ∈ W := huW'.resolve_right fun ⟨huL, hu_adj⟩ ↦ by
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem huL
        cases m with
        | zero =>
          have := (mem_adjustedGenStarWhiteSet_leg_iff hT (hL₁ j₁) hm).mp hu_adj
          omega
        | succ m =>
          rcases (hL₁ j₁).adj_succ_or (by omega) hm hxu.symm with rfl | ⟨hn, rfl⟩
          · exact hxL (List.getElem_mem (by omega))
          · exact hxL (List.getElem_mem hn)
      obtain ⟨w₂, hw₂W, hw₂u, hxw₂⟩ :=
        hW.1.exists_ne_adj_mem_of_adj (fun h ↦ hxW' (Or.inl h)) huW hxu
      exact hw₂u (huniq w₂ ⟨hxw₂, Or.inl hw₂W⟩)
  obtain ⟨M, hMW', hM⟩ := hW'_fort.exists_subset_isMinimalFort
  have hM_inter_L : M ∩ {x | x ∈ L₁ j₁} ⊆ A := fun x ⟨hxM, hxL⟩ ↦
    (hMW' hxM).resolve_left fun hxW ↦ Set.disjoint_left.mp hW_disj_Lj1 hxW hxL
  have hv₁M : v₁ ∈ M := by
    by_contra hv₁_not_M
    have hM_sub_W : M ⊆ W := fun x hxM ↦
      (hMW' hxM).resolve_right fun ⟨hxL, _⟩ ↦
        hv₁_not_M ((adjusted_leg_pull_and_push hT (hL₁ j₁) hlj1_ge2 hM.1 hM_inter_L).1
          ⟨x, hxL, hxM⟩)
    have hMW_eq : M = W := hW.eq_of_isFort_subset hM.1 hM_sub_W
    exact hv₁_not_M (hMW_eq ▸ hv₁W)
  have hA_sub_M : A ⊆ M :=
    (adjusted_leg_pull_and_push hT (hL₁ j₁) hlj1_ge2 hM.1 hM_inter_L).2 hv₁M
  have hMW_fort : IsFort T (M ∩ W) := by
    refine ⟨⟨v₁, hv₁M, hv₁W⟩, fun x hxMW ⟨u, ⟨hxu, huM, huW⟩, huniq⟩ ↦ ?_⟩
    have hu_not_L : u ∉ L₁ j₁ := fun huL ↦ Set.disjoint_left.mp hW_disj_Lj1 huW huL
    by_cases hxW : x ∈ W
    · have hx_not_M : x ∉ M := fun hxM ↦ hxMW ⟨hxM, hxW⟩
      have hx_not_L : x ∉ L₁ j₁ := fun hxL ↦ Set.disjoint_left.mp hW_disj_Lj1 hxW hxL
      obtain ⟨z, hzM, hzu, hxz⟩ := hM.1.exists_ne_adj_mem_of_adj hx_not_M huM hxu
      have hz_not_A : z ∉ A := fun ⟨hzL, hz_adj⟩ ↦ by
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hzL
        cases m with
        | zero =>
          have := (mem_adjustedGenStarWhiteSet_leg_iff hT (hL₁ j₁) hm).mp hz_adj
          omega
        | succ m =>
          rcases (hL₁ j₁).adj_succ_or (by omega) hm hxz.symm with rfl | ⟨hn, rfl⟩
          · exact hx_not_L (List.getElem_mem (by omega))
          · exact hx_not_L (List.getElem_mem hn)
      have hzW : z ∈ W := (hMW' hzM).resolve_right hz_not_A
      exact hzu (huniq z ⟨hxz, hzM, hzW⟩)
    · have hx_not_M : x ∉ M := fun hxM ↦ by
        have hxA : x ∈ A := (hMW' hxM).resolve_left hxW
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hxA.1
        cases m with
        | zero =>
          have := (mem_adjustedGenStarWhiteSet_leg_iff hT (hL₁ j₁) hm).mp hxA.2
          omega
        | succ m =>
          rcases (hL₁ j₁).adj_succ_or (by omega) hm hxu with rfl | ⟨hn, rfl⟩
          · exact hu_not_L (List.getElem_mem (by omega))
          · exact hu_not_L (List.getElem_mem hn)
      obtain ⟨z, hzM, hzu, hxz⟩ := hM.1.exists_ne_adj_mem_of_adj hx_not_M huM hxu
      have hz_not_A : z ∉ A := fun ⟨hzL, hz_adj⟩ ↦ by
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hzL
        cases m with
        | zero =>
          have := (mem_adjustedGenStarWhiteSet_leg_iff hT (hL₁ j₁) hm).mp hz_adj
          omega
        | succ m =>
          rcases (hL₁ j₁).adj_succ_or (by omega) hm hxz.symm with rfl | ⟨hn, rfl⟩
          · obtain ⟨z₂, hz₂W, hne₂, hxz₂⟩ := hW.1.exists_ne_adj_mem_of_adj hxW huW hxu
            cases m with
            | zero =>
              cases (hL₁ j₁).adj_zero_or hxz₂ with
              | inl hq1 =>
                cases (hL₁ j₁).adj_zero_or hxu with
                | inl hu1 => exact absurd (hq1.trans hu1.symm) hne₂
                | inr hu2 => exact hu_not_L (hu2.2 ▸ List.getElem_mem hu2.1)
              | inr hq2 =>
                exact Set.disjoint_left.mp hW_disj_Lj1 hz₂W (hq2.2 ▸ List.getElem_mem hq2.1)
            | succ m' =>
              cases (hL₁ j₁).adj_succ_or (by omega) (by omega) hxz₂ with
              | inl hq1 =>
                exact Set.disjoint_left.mp hW_disj_Lj1 hz₂W (hq1 ▸ List.getElem_mem (by omega))
              | inr hq2 =>
                exact Set.disjoint_left.mp hW_disj_Lj1 hz₂W (hq2.2 ▸ List.getElem_mem hq2.1)
          · obtain ⟨z₂, hz₂W, _, hxz₂⟩ := hW.1.exists_ne_adj_mem_of_adj hxW huW hxu
            cases (hL₁ j₁).adj_succ_or (by omega) hn hxz₂ with
            | inl hq1 =>
              exact Set.disjoint_left.mp hW_disj_Lj1 hz₂W (hq1 ▸ List.getElem_mem (by omega))
            | inr hq2 =>
              exact Set.disjoint_left.mp hW_disj_Lj1 hz₂W (hq2.2 ▸ List.getElem_mem hq2.1)
      have hzW : z ∈ W := (hMW' hzM).resolve_right hz_not_A
      exact hzu (huniq z ⟨hxz, hzM, hzW⟩)
  have hW_sub_M : W ⊆ M := fun x hxW ↦
    ((hW.eq_of_isFort_subset hMW_fort Set.inter_subset_right) ▸ hxW).1
  have hM_eq_W' : M = W' := Set.Subset.antisymm hMW' (Set.union_subset hW_sub_M hA_sub_M)
  have hdisj_WA : Disjoint W A := hW_disj_Lj1.mono_right Set.inter_subset_left
  have hA_ncard : A.ncard = ((L₁ j₁).length + 1) / 2 := by
    dsimp only [A]
    rw [← legStandardWhiteSet_tail_eq hT (hL₁ j₁) hlj1_ge2,
      ncard_legStandardWhiteSet ((hL₁ j₁).2.1.sublist (List.tail_sublist _)) (by simp; omega)]
    simp only [List.length_tail]; omega
  have hW'_card := hwf_eq W' _ (hM_eq_W' ▸ hM) hmf_1
  dsimp only [W'] at hW'_card
  rw [Set.ncard_union_eq hdisj_WA (Set.toFinite _) (Set.toFinite _), hW_card, hA_ncard] at hW'_card
  omega

/-- **Main Theorem 3.15 (`thm:tree`)**: A finite tree `T` is well-failed if and only if `T` is
isomorphic to a path graph $P_n$ with $n \in \{1, 2, 3, 4, 6\}$, `T` is isomorphic to the
subdivided claw $S(K_{1,3})$, or `T` is leafy. -/
theorem IsTree.isWellFailed_iff [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    IsWellFailed T ↔
      (∃ n, n ∈ ({1, 2, 3, 4, 6} : Set ℕ) ∧ Nonempty (T ≃g pathGraph n)) ∨
      Nonempty (T ≃g subdividedClaw) ∨
      IsLeafy T := by
  refine ⟨fun hWF ↦ ?_, ?_⟩
  · by_contra hnot; push Not at hnot
    obtain ⟨hnotPath, hnotSC, hnotLeafy⟩ := hnot
    have hcard3 : 3 ≤ Nat.card V := by
      by_contra hlt3
      obtain ⟨n, hn, ⟨e⟩⟩ := iso_pathGraph_of_card_le_two hT (by omega)
      exact (hnotPath n hn).false e
    by_cases hnohd : ∀ v, ¬ IsHighDegree T v
    · obtain ⟨e⟩ := exists_iso_pathGraph_of_no_highDegree hT (by omega) hnohd
      have hwf_p := (isWellFailed_pathGraph_iff (by omega)).mp
        ((isWellFailed_iff_of_iso e).mp hWF)
      exact (hnotPath (Nat.card V) hwf_p).false e
    · push Not at hnohd; obtain ⟨c, hc_hd⟩ := hnohd
      by_cases hex_dp : ∃ v, HasDoublePendant T v
      · obtain ⟨W, hW, hW3⟩ :=
          exists_isMinimalFort_three_le_of_not_isLeafy_of_hasDoublePendant
            hT hnotLeafy hcard3 hex_dp
        obtain ⟨v, a, b, hab, ha, hb⟩ := hex_dp
        have hdp : AreDoublePendants T a b := ⟨hab, ha.2, hb.2, v, ha.1, hb.1⟩
        have heq := (isWellFailed_iff_forall_isMinimalFort_ncard_eq.mp hWF)
          W {a, b} hW hdp.isMinimalFort_pair
        rw [Set.ncard_pair hab] at heq; omega
      · push Not at hex_dp
        by_cases htwo : ∃ u v, u ≠ v ∧ IsHighDegree T u ∧ IsHighDegree T v
        · by_cases hDGS : IsDoubleGenStar T
          · exact hnotLeafy ((hDGS.isWellFailed_iff_isLeafy).mp hWF)
          · obtain ⟨R₁, R₂, hR12, hR₁, hR₂⟩ := IsTree.exists_two_isPendentGenStar hT htwo
            exact not_isWellFailed_of_two_pendentGenStars_not_doubleGenStar
              hT hex_dp htwo hDGS hR12 hR₁ hR₂ hWF
        · push Not at htwo
          have hGS : IsGeneralizedStar T :=
            ⟨hT, c, hc_hd, fun z hz ↦ by_contra fun hzc ↦ htwo z c hzc hz hc_hd⟩
          rcases hGS.isWellFailed_iff.mp hWF with ⟨n, hn3, ⟨e⟩⟩ | ⟨⟨e⟩⟩
          · exact hnotLeafy ((isLeafy_iff_of_iso e).mpr (by
              intro x hnx
              have hx0 : x = 0 := by_contra fun hx ↦ hnx ⟨0, by simp [hx], fun w hw ↦ by
                dsimp only at hw; rw [starGraph_adj] at hw
                rcases hw with ⟨_, h1 | h2⟩; exacts [absurd h1 hx, h2]⟩
              subst hx0
              let a : Fin (n + 1) := ⟨1, by omega⟩
              let b : Fin (n + 1) := ⟨2, by omega⟩
              have ha0 : a ≠ 0 := by simp [a, Fin.ext_iff]
              have hb0 : b ≠ 0 := by simp [b, Fin.ext_iff]
              exact ⟨a, b, by simp [a, b, Fin.ext_iff],
                ⟨by simp [ha0.symm], ⟨0, by simp [ha0], fun w hw ↦ by
                  dsimp only at hw; rw [starGraph_adj] at hw
                  rcases hw with ⟨_, h1 | h2⟩; exacts [absurd h1 ha0, h2]⟩⟩,
                ⟨by simp [hb0.symm], ⟨0, by simp [hb0], fun w hw ↦ by
                  dsimp only at hw; rw [starGraph_adj] at hw
                  rcases hw with ⟨_, h1 | h2⟩; exacts [absurd h1 hb0, h2]⟩⟩⟩))
          · exact hnotSC.false e
  · rintro (⟨n, hn, ⟨e⟩⟩ | ⟨⟨e⟩⟩ | hL)
    · have hnpos : 1 ≤ n := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
        rcases hn with rfl | rfl | rfl | rfl | rfl <;> omega
      exact (isWellFailed_iff_of_iso e).mpr ((isWellFailed_pathGraph_iff hnpos).mpr hn)
    · exact (isWellFailed_iff_of_iso e).mpr isWellFailed_subdividedClaw
    · exact hL.isWellFailed

/-- **Corollary 3.16**: Any finite well-failed tree `T` that is not isomorphic to a path graph or
to the subdivided claw $S(K_{1,3})$ is well-forced. -/
theorem IsTree.isWellForced_of_isWellFailed [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (hWF : IsWellFailed T) (hnotPath : ∀ n : ℕ, IsEmpty (T ≃g pathGraph n))
    (hnotSC : IsEmpty (T ≃g subdividedClaw)) :
    IsWellForced T := by
  rcases (IsTree.isWellFailed_iff hT).mp hWF with ⟨n, _, ⟨e⟩⟩ | ⟨⟨e⟩⟩ | hL
  · exact False.elim ((hnotPath n).false e)
  · exact False.elim (hnotSC.false e)
  · exact hL.isWellForced

end WellFailedTrees

end Papers.arxiv_2501_19357
