module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Martínez-Montejano, Héctor Méndez,
   Yajaida N. Velázquez-Inzunza, "The hyperspace {\omega}(f) when f is a transitive dendrite
   mapping", arXiv:2502.02778, https://arxiv.org/abs/2502.02778v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02778.ExampleSpace

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Root Branches $C_n$, $E_n$, Subdendrites $E_{a_i}$, and Cone Itineraries in $D_\infty$

This module formalizes Remark~4.2(i), (v), and (vi) of Section~4 of `arXiv:2502.02778`
(`main.tex:479-490`), together with exact itinerary
characterizations of `starCone p` and `(beamAt p n).cone`:

- `Papers.arxiv_2502_02778.originPt`, `Papers.arxiv_2502_02778.branchC`,
  `Papers.arxiv_2502_02778.branchE`: complementary components $C_n$ of
  $D_\infty \setminus \{\mathbf{0}\}$ (`complComponents_originPt`, `branchC_infinite`) and
  their closures $E_n = \cl_{D_\infty}(C_n)$ (`closure_branchC_eq`, `branchE_inter_eq`,
  `tendsto_diam_branchE`).
- `Papers.arxiv_2502_02778.itinOfStarCenter`, `Papers.arxiv_2502_02778.mem_starCone_itin_iff`,
  `Papers.arxiv_2502_02778.mem_beamCone_itin_iff`: exact `DendriteItin` descriptions of cones.
- `Papers.arxiv_2502_02778.dyadicPointB0`, `Papers.arxiv_2502_02778.subDendriteEa`:
  the subdendrites $E_{a_i} \subset D_\infty$, identified with `starCone [(0, i)]`
  (`subDendriteEa_eq_starCone`), shown to be dendrites (`isDendrite_subDendriteEa`), and shown
  to satisfy $\diam(E_{a_i}) \to 0$ (`tendsto_diam_subDendriteEa`).

## Source correspondence

- Source file: `main.tex` (`arXiv:2502.02778v1`)
- Remark 4.2(i) (`main.tex:480`): `Papers.arxiv_2502_02778.branchC`,
  `Papers.arxiv_2502_02778.branchE`, `Papers.arxiv_2502_02778.complComponents_originPt`,
  `Papers.arxiv_2502_02778.closure_branchC_eq`,
  `Papers.arxiv_2502_02778.beamSegment_subset_branchE`,
  `Papers.arxiv_2502_02778.branchE_inter_eq`, `Papers.arxiv_2502_02778.tendsto_diam_branchE`.
- Remark 4.2(v)–(vi) (`main.tex:484-490`): `Papers.arxiv_2502_02778.dyadicPointB0`,
  `Papers.arxiv_2502_02778.subDendriteEa`, `Papers.arxiv_2502_02778.subDendriteEa_eq_starCone`,
  `Papers.arxiv_2502_02778.isDendrite_subDendriteEa`,
  `Papers.arxiv_2502_02778.tendsto_diam_subDendriteEa`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02778

open Set Function Filter Topology TopologicalSpace

section RootBranches

/-- The origin point $\mathbf{0} \in D_\infty$. -/
noncomputable def originPt : DInfty := ⟨0, zero_mem_DInftySet⟩

lemma originPt_coe : (originPt : Plane) = 0 := by
  unfold originPt; rfl

@[simp]
lemma itinEquiv_origin_eq : itinEquiv .origin = originPt := by
  ext
  simp [originPt_coe]

/-- The $n$-th component $C_n$ of $D_\infty \setminus \{\mathbf{0}\}$ (`main.tex:480`). -/
noncomputable def branchC (n : ℕ) : Set DInfty :=
  {x : DInfty | x.1 ∈ (beamAt [] n).cone \ {0}}

/-- The closure $E_n = \cl_{D_\infty}(C_n) = D_\infty \cap \text{cone}(B_n)$ (`main.tex:480`). -/
noncomputable def branchE (n : ℕ) : Set DInfty :=
  Subtype.val ⁻¹' (beamAt [] n).cone

lemma branchC_def (n : ℕ) : branchC n = {x : DInfty | x.1 ∈ (beamAt [] n).cone \ {0}} := (rfl)

lemma branchE_def (n : ℕ) : branchE n = Subtype.val ⁻¹' (beamAt [] n).cone := (rfl)

@[simp, grind =]
lemma mem_branchC_iff {n : ℕ} {x : DInfty} :
    x ∈ branchC n ↔ x.1 ∈ (beamAt [] n).cone ∧ x.1 ≠ 0 := by
  rw [branchC_def, mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]

@[simp, grind =]
lemma mem_branchE_iff {n : ℕ} {x : DInfty} :
    x ∈ branchE n ↔ x.1 ∈ (beamAt [] n).cone :=
  Iff.rfl

lemma isOpen_branchC (n : ℕ) : IsOpen (branchC n) := by
  simpa only [branchC_def, starCenter_nil] using isOpen_DInfty_beamCone_sdiff [] n

lemma isClosed_branchE (n : ℕ) : IsClosed (branchE n) :=
  (beamAt [] n).isClosed_cone.preimage continuous_subtype_val

lemma isCompact_branchE (n : ℕ) : IsCompact (branchE n) :=
  (isClosed_branchE n).isCompact

lemma originPt_mem_branchE (n : ℕ) : originPt ∈ branchE n := by
  rw [mem_branchE_iff, originPt_coe, ← starCenter_nil]
  exact (beamAt [] n).segment_subset_cone (starCenter_mem_beamAt_segment [] n)

lemma originPt_notMem_branchC (n : ℕ) : originPt ∉ branchC n := fun h ↦
  (mem_branchC_iff.mp h).2 originPt_coe

lemma branchC_eq_branchE_sdiff (n : ℕ) : branchC n = branchE n \ {originPt} := by
  ext x
  simp only [mem_branchC_iff, Set.mem_sdiff, mem_branchE_iff, mem_singleton_iff,
    Subtype.ext_iff, originPt_coe]

lemma branchC_nonempty (n : ℕ) : (branchC n).Nonempty := by
  let x : DInfty := ⟨(beamAt [] n).point 1, DUnionSet_subset_DInftySet
    (beamAt_segment_subset_DUnionSet [] n (beamAt [] n).point_one_mem_segment)⟩
  refine ⟨x, mem_branchC_iff.mpr ⟨(beamAt [] n).segment_subset_cone
    (beamAt [] n).point_one_mem_segment, fun h ↦ ?_⟩⟩
  have h0 : (beamAt [] n).point 0 = 0 := by rw [(beamAt [] n).point_zero, beamAt_base_eq_starCenter,
    starCenter_nil]
  exact one_ne_zero ((beamAt [] n).point_injective (h.trans h0.symm))

lemma isConnected_branchC (n : ℕ) : IsConnected (branchC n) := by
  let L₀ : Set Plane := (beamAt [] n).point '' Set.Ioc 0 1
  have hL₀_sub : L₀ ⊆ (DInftySet ∩ (beamAt [] n).cone) \ {0} := by
    rintro z ⟨t, ht, rfl⟩
    refine ⟨⟨DUnionSet_subset_DInftySet (beamAt_segment_subset_DUnionSet [] n
        ((beamAt [] n).point_mem_segment ⟨ht.1.le, ht.2⟩)),
      (beamAt [] n).segment_subset_cone ((beamAt [] n).point_mem_segment ⟨ht.1.le, ht.2⟩)⟩,
      fun h0 ↦ ?_⟩
    have hz0 : (beamAt [] n).point 0 = 0 := by
      rw [(beamAt [] n).point_zero, beamAt_base_eq_starCenter, starCenter_nil]
    exact ht.1.ne' ((beamAt [] n).point_injective (h0.trans hz0.symm))
  have hL₀_conn : IsConnected L₀ :=
    (isConnected_Ioc zero_lt_one).image _ (beamAt [] n).continuous_point.continuousOn
  let B : Set Plane := L₀ ∪ ⋃ i : ℕ, (DInftySet ∩ starCone [(n, i)])
  have hB_sub : B ⊆ (DInftySet ∩ (beamAt [] n).cone) \ {0} := by
    rintro z (hzL | hzi)
    · exact hL₀_sub hzL
    · obtain ⟨i, hzD, hzc⟩ := mem_iUnion.mp hzi
      refine ⟨⟨hzD, starCone_cons_subset_cone [] n i hzc⟩, fun h0 ↦ ?_⟩
      exact starCenter_notMem_starCone_append [] (n, i) [] (starCenter_nil ▸ h0 ▸ hzc)
  have hcov : (DInftySet ∩ (beamAt [] n).cone) \ {0} ⊆ B := by
    rintro z ⟨hz_int, hz0⟩
    rcases DInftySet_inter_beamCone_subset_coneCov [] n hz_int with hseg | hsc
    · obtain ⟨t, ht, rfl⟩ := (beamAt [] n).mem_segment_iff_exists.mp hseg
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exfalso
        apply hz0
        rw [(beamAt [] n).point_zero, beamAt_base_eq_starCenter, starCenter_nil]
        exact mem_singleton 0
      · exact Or.inl ⟨t, ⟨ht0, ht.2⟩, rfl⟩
    · obtain ⟨i, hzi⟩ := mem_iUnion.mp hsc
      exact Or.inr (mem_iUnion.mpr ⟨i, hz_int.1, by simpa using hzi⟩)
  have hB_eq : B = (DInftySet ∩ (beamAt [] n).cone) \ {0} := Subset.antisymm hB_sub hcov
  have hB_conn : IsConnected B := by
    refine ⟨⟨(beamAt [] n).point 1, Or.inl ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩⟩, ?_⟩
    have hunion : B = ⋃ i : ℕ, (L₀ ∪ (DInftySet ∩ starCone [(n, i)])) := by
      ext z
      simp only [B, mem_union, mem_iUnion]
      exact ⟨fun h ↦ h.elim (fun hz ↦ ⟨0, Or.inl hz⟩) fun ⟨i, hi⟩ ↦ ⟨i, Or.inr hi⟩,
        fun ⟨i, hi⟩ ↦ hi.elim Or.inl fun hzi ↦ Or.inr ⟨i, hzi⟩⟩
    rw [hunion]
    refine isPreconnected_iUnion ⟨(beamAt [] n).point 1, mem_iInter.mpr fun _ ↦
      Or.inl ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩⟩ fun i ↦ ?_
    have hsc_conn := isConnected_DInfty_inter_starCone [(n, i)]
    refine hL₀_conn.isPreconnected.union' ⟨starCenter [(n, i)], ?_, ?_⟩ hsc_conn.isPreconnected
    · rw [← List.nil_append [(n, i)], starCenter_append_singleton, Beam.childCenter_def]
      exact ⟨dyadicSeq i, ⟨dyadicSeq_pos i, (dyadicSeq_lt_one i).le⟩, rfl⟩
    · exact ⟨DUnionSet_subset_DInftySet (starCenter_mem_DUnionSet _), starCenter_mem_starCone _⟩
  have himg : (Subtype.val : DInfty → Plane) '' branchC n = B := by
    rw [hB_eq]
    ext z
    simp only [mem_image, mem_branchC_iff, Set.mem_sdiff, mem_inter_iff, mem_singleton_iff,
      Subtype.exists]
    exact ⟨fun ⟨w, hwD, ⟨hwc, hw0⟩, hwz⟩ ↦ ⟨⟨hwz ▸ hwD, hwz ▸ hwc⟩, hwz ▸ hw0⟩,
      fun ⟨⟨hzD, hzc⟩, hz0⟩ ↦ ⟨z, hzD, ⟨hzc, hz0⟩, rfl⟩⟩
  exact ⟨branchC_nonempty n, Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    (himg ▸ hB_conn.isPreconnected)⟩

lemma branchC_pairwise_disjoint : Pairwise (Function.onFun Disjoint branchC) := by
  intro n m hnm
  rw [Function.onFun, disjoint_left]
  intro x hxn hxm
  have hx1 := mem_branchC_iff.mp hxn
  have hx2 := mem_branchC_iff.mp hxm
  have hinter := beamAt_cone_inter [] hnm
  rw [starCenter_nil] at hinter
  exact hx1.2 (mem_singleton_iff.mp (hinter ▸ ⟨hx1.1, hx2.1⟩))

lemma branchC_injective : Function.Injective branchC := fun n m heq ↦ by
  by_contra hnm
  obtain ⟨x, hx⟩ := branchC_nonempty n
  exact disjoint_left.mp (branchC_pairwise_disjoint hnm) hx (heq ▸ hx)

lemma iUnion_branchC_eq_compl : (⋃ n : ℕ, branchC n) = ({originPt}ᶜ : Set DInfty) := by
  ext x
  simp only [mem_iUnion, mem_branchC_iff, mem_compl_iff, mem_singleton_iff, Subtype.ext_iff,
    originPt_coe]
  constructor
  · rintro ⟨n, _, hx0⟩
    exact hx0
  · intro hx0
    have h1 : x.1 ∈ DInftySet ∩ starCone [] := ⟨x.2, starCone_nil ▸ DInftySet_subset_closedBall x.2⟩
    obtain ⟨n, hnc⟩ := mem_iUnion.mp (DInftySet_inter_starCone_subset_iUnion_beamCone [] h1)
    exact ⟨n, hnc, hx0⟩

private lemma connectedComponentIn_eq_branchC {x : DInfty} {n : ℕ} (hx : x ∈ branchC n) :
    connectedComponentIn ({originPt}ᶜ : Set DInfty) x = branchC n := by
  refine Subset.antisymm ?_ ((isConnected_branchC n).isPreconnected.subset_connectedComponentIn hx
    fun y hy h0 ↦ (mem_branchC_iff.mp hy).2 (congrArg Subtype.val h0 |>.trans originPt_coe))
  have hsub : connectedComponentIn ({originPt}ᶜ : Set DInfty) x ⊆
      branchC n ∪ ⋃ (m : ℕ), ⋃ (_ : m ≠ n), branchC m := by
    intro y hy
    have hy0 : y ∈ ({originPt}ᶜ : Set DInfty) := connectedComponentIn_subset _ x hy
    rw [← iUnion_branchC_eq_compl, mem_iUnion] at hy0
    obtain ⟨m, hm⟩ := hy0
    by_cases hmn : m = n
    · exact Or.inl (hmn ▸ hm)
    · exact Or.inr (mem_iUnion₂.mpr ⟨m, hmn, hm⟩)
  have hO1 : IsOpen (branchC n) := isOpen_branchC n
  have hO2 : IsOpen (⋃ (m : ℕ), ⋃ (_ : m ≠ n), branchC m) :=
    isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ isOpen_branchC m
  intro y hy
  by_contra hy_not
  have hy2 : y ∈ ⋃ (m : ℕ), ⋃ (_ : m ≠ n), branchC m := (hsub hy).resolve_left hy_not
  obtain ⟨z, _, hz1, hz2⟩ := (isPreconnected_connectedComponentIn (F := ({originPt}ᶜ : Set DInfty))
    (x := x)) (branchC n) (⋃ (m : ℕ), ⋃ (_ : m ≠ n), branchC m) hO1 hO2 hsub
    ⟨x, mem_connectedComponentIn (fun h0 ↦ originPt_notMem_branchC n (h0 ▸ hx)), hx⟩ ⟨y, hy, hy2⟩
  obtain ⟨m, hmn, hzm⟩ := mem_iUnion₂.mp hz2
  exact disjoint_left.mp (branchC_pairwise_disjoint hmn.symm) hz1 hzm

/-- **Remark 4.2(i)**: the complementary components of `originPt` in `DInfty` are precisely the
countably infinite family `branchC n` ($n \in \mathbb{N}$). -/
theorem complComponents_originPt :
    complComponents ({originPt} : Set DInfty) = Set.range branchC := by
  ext C
  rw [mem_complComponents_iff, Set.mem_range]
  constructor
  · rintro ⟨x, hx0, rfl⟩
    rw [← iUnion_branchC_eq_compl, mem_iUnion] at hx0
    obtain ⟨n, hxn⟩ := hx0
    exact ⟨n, (connectedComponentIn_eq_branchC hxn).symm⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨x, hxn⟩ := branchC_nonempty n
    exact ⟨x, fun h0 ↦ originPt_notMem_branchC n (h0 ▸ hxn), connectedComponentIn_eq_branchC hxn⟩

theorem branchC_countable : (complComponents ({originPt} : Set DInfty)).Countable := by
  rw [complComponents_originPt]
  exact Set.countable_range branchC

theorem branchC_infinite : (complComponents ({originPt} : Set DInfty)).Infinite := by
  rw [complComponents_originPt]
  exact Set.infinite_range_of_injective branchC_injective

theorem closure_branchC_eq (n : ℕ) : closure (branchC n) = branchE n := by
  have hmem : branchC n ∈ complComponents ({originPt} : Set DInfty) := by
    rw [complComponents_originPt]
    exact mem_range_self n
  rw [isDendrite_DInfty.closure_complComponent_eq hmem, branchC_eq_branchE_sdiff n]
  ext x
  simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h0 ↦ h0 ▸ originPt_mem_branchE n),
    fun hx ↦ by by_cases hx0 : x = originPt <;> tauto⟩

lemma beamSegment_subset_branchE (n : ℕ) :
    Subtype.val ⁻¹' (beamAt [] n).segment ⊆ branchE n := fun _ hx ↦
  (beamAt [] n).segment_subset_cone hx

theorem branchE_inter_eq {n m : ℕ} (hnm : n ≠ m) : branchE n ∩ branchE m = {originPt} := by
  ext x
  simp only [mem_inter_iff, mem_branchE_iff, mem_singleton_iff, Subtype.ext_iff, originPt_coe]
  have hinter := beamAt_cone_inter [] hnm
  rw [starCenter_nil] at hinter
  rw [← mem_singleton_iff, ← hinter, mem_inter_iff]

theorem tendsto_diam_branchE :
    Tendsto (fun n : ℕ ↦ Metric.diam (branchE n)) atTop (nhds 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h8 : Tendsto (fun n : ℕ ↦ 8 * (1 / 2 : ℝ) ^ n) atTop (nhds (8 * 0)) :=
    tendsto_const_nhds.mul hpow
  rw [mul_zero] at h8
  refine squeeze_zero (fun _ ↦ Metric.diam_nonneg) (fun n ↦ ?_) h8
  have hd_sub : Metric.diam (branchE n) ≤ Metric.diam (Subtype.val '' branchE n) := by
    refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun x hx y hy ↦ ?_
    have hbd : Bornology.IsBounded (Subtype.val '' branchE n) := by
      rw [branchE_def]
      exact (beamAt [] n).isCompact_cone.isBounded.subset
        (image_preimage_subset (Subtype.val : DInfty → Plane) _)
    exact Metric.dist_le_diam_of_mem hbd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  have hd_cone : Metric.diam (Subtype.val '' branchE n) ≤ Metric.diam (beamAt [] n).cone := by
    rw [branchE_def]
    exact Metric.diam_mono (image_preimage_subset (Subtype.val : DInfty → Plane) _)
      (beamAt [] n).isCompact_cone.isBounded
  have hbc : Metric.diam (beamAt [] n).cone ≤ 8 * (1 / 2 : ℝ) ^ n := by
    simpa [coordSum_nil] using beamAt_cone_diam_le [] n
  exact hd_sub.trans (hd_cone.trans hbc)

end RootBranches

section ConeItineraries

/-- The canonical itinerary of `starCenter p`. -/
noncomputable def itinOfStarCenter : List (ℕ × ℕ) → DendriteItin
  | [] => .origin
  | hd :: tl =>
    let hne : hd :: tl ≠ [] := List.cons_ne_nil hd tl
    let a := (hd :: tl).getLast hne
    .fin (hd :: tl).dropLast a.1 ⟨dyadicSeq a.2, dyadicSeq_pos a.2, (dyadicSeq_lt_one a.2).le⟩

@[simp]
lemma itinOfStarCenter_nil : itinOfStarCenter [] = .origin := by
  unfold itinOfStarCenter; rfl

lemma itinOfStarCenter_append_singleton (p : List (ℕ × ℕ)) (n i : ℕ) :
    itinOfStarCenter (p ++ [(n, i)]) =
      .fin p n ⟨dyadicSeq i, dyadicSeq_pos i, (dyadicSeq_lt_one i).le⟩ := by
  have hne : p ++ [(n, i)] ≠ [] := List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil _ _)
  cases h : p ++ [(n, i)] with
  | nil => exact absurd h hne
  | cons hd tl =>
    dsimp only [itinOfStarCenter]
    have hdrop : (hd :: tl).dropLast = p := by
      rw [← h, List.dropLast_concat]
    have hlast : (hd :: tl).getLast (List.cons_ne_nil hd tl) = (n, i) := by
      simpa only [← h] using List.getLast_concat (l := p) (a := (n, i))
    rw [hdrop]
    congr 1
    · exact congrArg Prod.fst hlast
    · exact Subtype.ext (congrArg dyadicSeq (congrArg Prod.snd hlast))

lemma coe_itinOfStarCenter (p : List (ℕ × ℕ)) :
    (itinEquiv (itinOfStarCenter p) : Plane) = starCenter p := by
  induction p using List.reverseRecOn with
  | nil => rw [itinOfStarCenter_nil, coe_itinEquiv, evalItin_origin, starCenter_nil]
  | append_singleton q a _ =>
    rcases a with ⟨n, i⟩
    rw [itinOfStarCenter_append_singleton, coe_itinEquiv, evalItin_fin,
      starCenter_append_singleton, Beam.childCenter_def]

lemma itinEquiv_itinOfStarCenter_eq (p : List (ℕ × ℕ)) :
    itinEquiv (itinOfStarCenter p) =
      ⟨starCenter p, DUnionSet_subset_DInftySet (starCenter_mem_DUnionSet p)⟩ :=
  Subtype.ext (coe_itinOfStarCenter p)

lemma mem_starCone_itin_iff {p : List (ℕ × ℕ)} {x : DInfty} :
    x.1 ∈ starCone p ↔
      x = itinEquiv (itinOfStarCenter p) ∨
        (∃ s n r, x = itinEquiv (.fin (p ++ s) n r)) ∨
        (∃ σ, prefixOf σ p.length = p ∧ x = itinEquiv (.inf σ)) := by
  constructor
  · intro hxp
    rcases hι : itinEquiv.symm x with ⟨⟩ | ⟨q, m, r⟩ | ⟨σ⟩
    · have hx_eq : x = itinEquiv .origin := by rw [← hι]; simp
      have hx0 : x.1 = 0 := by rw [hx_eq, coe_itinEquiv, evalItin_origin]
      cases p with
      | nil => exact Or.inl (by rw [hx_eq, itinOfStarCenter_nil])
      | cons hd tl =>
        exfalso
        exact starCenter_notMem_starCone_append [] hd tl (starCenter_nil ▸ hx0 ▸ hxp)
    · have hx_eq : x = itinEquiv (.fin q m r) := by rw [← hι]; simp
      have hx_pt : x.1 = (beamAt q m).point r.1 := by rw [hx_eq, coe_itinEquiv, evalItin_fin]
      by_cases hpq : p <+: q
      · obtain ⟨s, rfl⟩ := hpq
        exact Or.inr (Or.inl ⟨s, m, r, hx_eq⟩)
      · by_cases hqp : q <+: p
        · obtain ⟨tl', rfl⟩ := hqp
          cases tl' with
          | nil => exact absurd (by rw [List.append_nil]) hpq
          | cons hd tl =>
            have hseg : x.1 ∈ (beamAt q m).segment :=
              hx_pt ▸ (beamAt q m).point_mem_segment ⟨r.2.1.le, r.2.2⟩
            by_cases hcond : hd.1 = m ∧ tl = []
            · rcases hcond with ⟨h1, rfl⟩
              have hinter := starCone_inter_beamAt_segment_eq_singleton q hd.1 hd.2
              have hhd : hd = (hd.1, hd.2) := Prod.eta hd
              have hctr : x.1 = starCenter (q ++ [hd]) :=
                mem_singleton_iff.mp (hhd ▸ (hinter ▸ ⟨hhd.symm ▸ hxp, h1 ▸ hseg⟩))
              exact Or.inl (Subtype.ext (hctr.trans (coe_itinOfStarCenter _).symm))
            · have hcond' : hd.1 ≠ m ∨ tl ≠ [] := by
                by_cases h1 : hd.1 = m
                · exact Or.inr fun htl ↦ hcond ⟨h1, htl⟩
                · exact Or.inl h1
              exact absurd hseg
                (disjoint_left.mp (starCone_disjoint_beamAt_segment_of q m hcond') hxp)
        · exact absurd hxp (disjoint_left.mp (starCone_disjoint_of_incomparable hqp hpq)
            (hx_pt ▸ beamAt_segment_subset_starCone q m
              ((beamAt q m).point_mem_segment ⟨r.2.1.le, r.2.2⟩)))
    · have hx_eq : x = itinEquiv (.inf σ) := by rw [← hι]; simp
      have hx_inf : x.1 = evalInf σ := by rw [hx_eq, coe_itinEquiv, evalItin_inf]
      have hx_pref : x.1 ∈ starCone (prefixOf σ p.length) :=
        hx_inf ▸ evalInf_mem_starCone σ p.length
      by_cases hp1 : p <+: prefixOf σ p.length
      · exact Or.inr (Or.inr ⟨σ, (eq_prefixOf_of_isPrefix hp1).symm, hx_eq⟩)
      · by_cases hp2 : prefixOf σ p.length <+: p
        · obtain ⟨t, ht⟩ := hp2
          have hlen := congrArg List.length ht
          simp only [List.length_append, prefixOf_length] at hlen
          have ht0 : t = [] := List.length_eq_zero_iff.mp (by omega)
          rw [ht0, List.append_nil] at ht
          exact Or.inr (Or.inr ⟨σ, ht, hx_eq⟩)
        · exact absurd hx_pref
            (disjoint_left.mp (starCone_disjoint_of_incomparable hp1 hp2) hxp)
  · rintro (rfl | ⟨s, n, r, rfl⟩ | ⟨σ, hσ, rfl⟩)
    · rw [coe_itinOfStarCenter]; exact starCenter_mem_starCone p
    · rw [coe_itinEquiv, evalItin_fin]
      exact starCone_append_subset p s (beamAt_segment_subset_starCone (p ++ s) n
        ((beamAt (p ++ s) n).point_mem_segment ⟨r.2.1.le, r.2.2⟩))
    · rw [coe_itinEquiv, evalItin_inf, ← hσ]
      exact evalInf_mem_starCone σ p.length

lemma mem_beamCone_itin_iff {p : List (ℕ × ℕ)} {n : ℕ} {x : DInfty} :
    x.1 ∈ (beamAt p n).cone ↔
      x = itinEquiv (itinOfStarCenter p) ∨
        (∃ r, x = itinEquiv (.fin p n r)) ∨
        (∃ i s m r, x = itinEquiv (.fin (p ++ (n, i) :: s) m r)) ∨
        (∃ σ, prefixOf σ (p.length + 1) = p ++ [(n, (σ p.length).2)] ∧
          x = itinEquiv (.inf σ)) := by
  constructor
  · intro hxc
    rcases DInftySet_inter_beamCone_subset_coneCov p n ⟨x.2, hxc⟩ with hseg | hsc
    · obtain ⟨t, ht, htx⟩ := (beamAt p n).mem_segment_iff_exists.mp hseg
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [(beamAt p n).point_zero, beamAt_base_eq_starCenter] at htx
        exact Or.inl (Subtype.ext (htx.symm.trans (coe_itinOfStarCenter p).symm))
      · refine Or.inr (Or.inl ⟨⟨t, ht0, ht.2⟩, Subtype.ext ?_⟩)
        rw [coe_itinEquiv, evalItin_fin]
        exact htx.symm
    · obtain ⟨i, hzi⟩ := mem_iUnion.mp hsc
      rcases mem_starCone_itin_iff.mp hzi with rfl | ⟨s, m, r, rfl⟩ | ⟨σ, hσ, rfl⟩
      · refine Or.inr (Or.inl ⟨⟨dyadicSeq i, dyadicSeq_pos i, (dyadicSeq_lt_one i).le⟩,
          Subtype.ext ?_⟩)
        rw [coe_itinOfStarCenter, starCenter_append_singleton, Beam.childCenter_def, coe_itinEquiv,
          evalItin_fin]
      · exact Or.inr (Or.inr (Or.inl ⟨i, s, m, r, by simp [List.append_assoc]⟩))
      · have hlen : (p ++ [(n, i)]).length = p.length + 1 := by simp
        rw [hlen] at hσ
        have hpref := congrArg (fun l : List (ℕ × ℕ) ↦ l.getLast?) hσ
        rw [prefixOf_succ, List.getLast?_concat, List.getLast?_concat] at hpref
        have hi_eq : (σ p.length).2 = i := congrArg Prod.snd (Option.some.inj hpref)
        exact Or.inr (Or.inr (Or.inr ⟨σ, hi_eq ▸ hσ, rfl⟩))
  · rintro (rfl | ⟨r, rfl⟩ | ⟨i, s, m, r, rfl⟩ | ⟨σ, hσ, rfl⟩)
    · rw [coe_itinOfStarCenter]
      exact (beamAt p n).segment_subset_cone (starCenter_mem_beamAt_segment p n)
    · rw [coe_itinEquiv, evalItin_fin]
      exact (beamAt p n).segment_subset_cone ((beamAt p n).point_mem_segment ⟨r.2.1.le, r.2.2⟩)
    · rw [coe_itinEquiv, evalItin_fin]
      have hsub : p ++ (n, i) :: s = (p ++ [(n, i)]) ++ s := by simp [List.append_assoc]
      refine starCone_cons_subset_cone p n i (hsub ▸ starCone_append_subset (p ++ [(n, i)]) s
        (beamAt_segment_subset_starCone _ m ((beamAt _ m).point_mem_segment ⟨r.2.1.le, r.2.2⟩)))
    · rw [coe_itinEquiv, evalItin_inf]
      have hmem := evalInf_mem_starCone σ (p.length + 1)
      rw [hσ] at hmem
      exact starCone_cons_subset_cone p n (σ p.length).2 hmem

end ConeItineraries

section SubDendritesEa

/-- The dyadic point on $B_0$ with itinerary `(0, a_i)` (`main.tex:484`). -/
noncomputable def dyadicPointB0 (i : ℕ) : DInfty :=
  ⟨(beamAt [] 0).point (dyadicSeq i), DUnionSet_subset_DInftySet
    (beamAt_segment_subset_DUnionSet [] 0
      ((beamAt [] 0).point_mem_segment ⟨(dyadicSeq_pos i).le, (dyadicSeq_lt_one i).le⟩))⟩

lemma dyadicPointB0_coe (i : ℕ) :
    (dyadicPointB0 i : Plane) = (beamAt [] 0).point (dyadicSeq i) := (rfl)

lemma dyadicPointB0_eq_starCenter (i : ℕ) :
    (dyadicPointB0 i : Plane) = starCenter [(0, i)] := by
  rw [dyadicPointB0_coe, ← Beam.childCenter_def, ← starCenter_append_singleton, List.nil_append]

lemma dyadicPointB0_eq_itin (i : ℕ) :
    dyadicPointB0 i =
      itinEquiv (.fin [] 0 ⟨dyadicSeq i, dyadicSeq_pos i, (dyadicSeq_lt_one i).le⟩) := by
  ext
  rw [dyadicPointB0_coe, coe_itinEquiv, evalItin_fin]

lemma dyadicPointB0_mem_B0 (i : ℕ) :
    dyadicPointB0 i ∈ (Subtype.val ⁻¹' (beamAt [] 0).segment : Set DInfty) :=
  (beamAt [] 0).point_mem_segment ⟨(dyadicSeq_pos i).le, (dyadicSeq_lt_one i).le⟩

/-- The subdendrite $E_{a_i} = \{y\} \cup \{x \in D_\infty : x \ne y,\ [x, y] \cap B_0 = \{y\}\}$
for $y \sim (0, a_i)$ (`main.tex:484-487`). -/
noncomputable def subDendriteEa (i : ℕ) : Set DInfty :=
  {dyadicPointB0 i} ∪
    {x : DInfty | x ≠ dyadicPointB0 i ∧
      dendriteArc x (dyadicPointB0 i) ∩ (Subtype.val ⁻¹' (beamAt [] 0).segment) =
        {dyadicPointB0 i}}

lemma subDendriteEa_def (i : ℕ) :
    subDendriteEa i = {dyadicPointB0 i} ∪
      {x : DInfty | x ≠ dyadicPointB0 i ∧
        dendriteArc x (dyadicPointB0 i) ∩ (Subtype.val ⁻¹' (beamAt [] 0).segment) =
          {dyadicPointB0 i}} := (rfl)

private lemma beam_point_mem_dendriteArc_of_cut {x y : DInfty} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (ht_nd : t ∉ Set.range dyadicSeq)
    (hx : x.1 ∈ belowClosed [] 0 t) (hx_ne : x.1 ≠ (beamAt [] 0).point t)
    (hy : y.1 ∈ aboveClosed [] 0 t) (hy_ne : y.1 ≠ (beamAt [] 0).point t) :
    (⟨(beamAt [] 0).point t, DUnionSet_subset_DInftySet (beamAt_segment_subset_DUnionSet [] 0
        ((beamAt [] 0).point_mem_segment ⟨ht0.le, ht1⟩))⟩ : DInfty) ∈ dendriteArc x y := by
  let c : DInfty := ⟨(beamAt [] 0).point t, DUnionSet_subset_DInftySet
    (beamAt_segment_subset_DUnionSet [] 0 ((beamAt [] 0).point_mem_segment ⟨ht0.le, ht1⟩))⟩
  let F₁ : Set DInfty := Subtype.val ⁻¹' belowClosed [] 0 t
  let F₂ : Set DInfty := Subtype.val ⁻¹' aboveClosed [] 0 t
  have hF₁ : IsClosed F₁ := (isClosed_belowClosed [] 0 ht0.le).preimage continuous_subtype_val
  have hF₂ : IsClosed F₂ := (isClosed_aboveClosed [] 0 ht1).preimage continuous_subtype_val
  have hcov : F₁ ∪ F₂ = univ := eq_univ_iff_forall.mpr fun z ↦
    DInftySet_subset_belowClosed_union_aboveClosed [] 0 ht_nd z.2
  have hinter : F₁ ∩ F₂ = {c} := by
    ext z
    simp only [F₁, F₂, mem_inter_iff, mem_preimage, mem_singleton_iff, Subtype.ext_iff, c]
    rw [and_comm]
    change z.1 ∈ aboveClosed [] 0 t ∩ belowClosed [] 0 t ↔ z.1 = (beamAt [] 0).point t
    rw [aboveClosed_inter_belowClosed [] 0 ht0 ht1, mem_singleton_iff]
  by_contra hc_not
  have harc_sub : dendriteArc x y ⊆ F₁ᶜ ∪ F₂ᶜ := fun z hz ↦ by
    by_contra hnot
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
    have hzc : z = c := mem_singleton_iff.mp (hinter.subset hnot)
    rw [hzc] at hz
    exact hc_not hz
  have hx_not_F₂ : x ∉ F₂ := fun hmem ↦ hx_ne (congrArg Subtype.val
    (mem_singleton_iff.mp (hinter.subset ⟨hx, hmem⟩)))
  have hy_not_F₁ : y ∉ F₁ := fun hmem ↦ hy_ne (congrArg Subtype.val
    (mem_singleton_iff.mp (hinter.subset ⟨hmem, hy⟩)))
  have harc_conn := (isDendrite_DInfty.isContinuum_dendriteArc x y).isConnected.isPreconnected
  obtain ⟨z, _, hz1, hz2⟩ := harc_conn F₁ᶜ F₂ᶜ hF₁.isOpen_compl hF₂.isOpen_compl harc_sub
    ⟨y, isDendrite_DInfty.snd_mem_dendriteArc x y, hy_not_F₁⟩
    ⟨x, isDendrite_DInfty.fst_mem_dendriteArc x y, hx_not_F₂⟩
  have hzu : z ∈ F₁ ∪ F₂ := hcov ▸ mem_univ z
  exact hzu.elim hz1 hz2

/-- Exact planar cone characterization of $E_{a_i}$ (`main.tex:486`). -/
theorem subDendriteEa_eq_starCone (i : ℕ) :
    subDendriteEa i = Subtype.val ⁻¹' starCone [(0, i)] := by
  let B₀ : Set DInfty := Subtype.val ⁻¹' (beamAt [] 0).segment
  let K : Set DInfty := Subtype.val ⁻¹' starCone [(0, i)]
  change subDendriteEa i = K
  refine Subset.antisymm ?_ ?_
  · intro x hx
    rcases hx with rfl | ⟨hx_ne, harc_inter⟩
    · change (dyadicPointB0 i : Plane) ∈ starCone [(0, i)]
      rw [dyadicPointB0_eq_starCenter i]
      exact starCenter_mem_starCone [(0, i)]
    · by_contra hxK
      have hbad : ∃ c ∈ B₀, c ≠ dyadicPointB0 i ∧ c ∈ dendriteArc x (dyadicPointB0 i) := by
        by_cases hcone : x.1 ∈ (beamAt [] 0).cone
        · rcases DInftySet_inter_beamCone_subset_coneCov [] 0 ⟨x.2, hcone⟩ with hseg | hsc
          · exact ⟨x, hseg, hx_ne, isDendrite_DInfty.fst_mem_dendriteArc x (dyadicPointB0 i)⟩
          · obtain ⟨j, hxj⟩ := mem_iUnion.mp hsc
            have hij : j ≠ i := fun heq ↦ hxK (show x.1 ∈ starCone [(0, i)] from heq ▸ hxj)
            have hdy_ne : dyadicSeq j ≠ dyadicSeq i := dyadicSeq_injective.ne hij
            rcases lt_or_gt_of_ne hdy_ne with hlt | hgt
            · obtain ⟨t, ht_mem, ht_nd⟩ := exists_non_dyadic_in_Ioo hlt
              have ht0 : 0 < t := (dyadicSeq_pos j).trans ht_mem.1
              have ht1 : t ≤ 1 := ht_mem.2.le.trans (dyadicSeq_lt_one i).le
              let c : DInfty := ⟨(beamAt [] 0).point t, DUnionSet_subset_DInftySet
                (beamAt_segment_subset_DUnionSet [] 0
                  ((beamAt [] 0).point_mem_segment ⟨ht0.le, ht1⟩))⟩
              have hc_ne_j : x.1 ≠ (beamAt [] 0).point t := fun h ↦ by
                have hinter := starCone_inter_beamAt_segment_eq_singleton [] 0 j
                rw [starCenter_append_singleton, List.nil_append, Beam.childCenter_def] at hinter
                have hmem : (beamAt [] 0).point t ∈
                    ({(beamAt [] 0).point (dyadicSeq j)} : Set Plane) :=
                  hinter ▸ ⟨h ▸ hxj, (beamAt [] 0).point_mem_segment ⟨ht0.le, ht1⟩⟩
                exact ht_nd ⟨j, ((beamAt [] 0).point_injective (mem_singleton_iff.mp hmem)).symm⟩
              have hc_mem : c ∈ dendriteArc x (dyadicPointB0 i) :=
                beam_point_mem_dendriteArc_of_cut ht0 ht1 ht_nd
                  (mem_belowClosed_iff.mpr (Or.inr (mem_belowConePart_iff.mpr
                    (Or.inr ⟨j, ht_mem.1, hxj⟩)))) hc_ne_j
                  (mem_aboveClosed_iff.mpr (Or.inl ⟨dyadicSeq i,
                    ⟨ht_mem.2.le, (dyadicSeq_lt_one i).le⟩, rfl⟩))
                  (fun h ↦ ht_mem.2.ne' ((beamAt [] 0).point_injective h))
              refine ⟨c, (beamAt [] 0).point_mem_segment ⟨ht0.le, ht1⟩, fun h ↦ ?_, hc_mem⟩
              exact ht_mem.2.ne ((beamAt [] 0).point_injective (congrArg Subtype.val h))
            · obtain ⟨t, ht_mem, ht_nd⟩ := exists_non_dyadic_in_Ioo hgt
              have ht0 : 0 < t := (dyadicSeq_pos i).trans ht_mem.1
              have ht1 : t ≤ 1 := ht_mem.2.le.trans (dyadicSeq_lt_one j).le
              let c : DInfty := ⟨(beamAt [] 0).point t, DUnionSet_subset_DInftySet
                (beamAt_segment_subset_DUnionSet [] 0
                  ((beamAt [] 0).point_mem_segment ⟨ht0.le, ht1⟩))⟩
              have hc_ne_j : x.1 ≠ (beamAt [] 0).point t := fun h ↦ by
                have hinter := starCone_inter_beamAt_segment_eq_singleton [] 0 j
                rw [starCenter_append_singleton, List.nil_append, Beam.childCenter_def] at hinter
                have hmem : (beamAt [] 0).point t ∈
                    ({(beamAt [] 0).point (dyadicSeq j)} : Set Plane) :=
                  hinter ▸ ⟨h ▸ hxj, (beamAt [] 0).point_mem_segment ⟨ht0.le, ht1⟩⟩
                exact ht_nd ⟨j, ((beamAt [] 0).point_injective (mem_singleton_iff.mp hmem)).symm⟩
              have hc_mem : c ∈ dendriteArc (dyadicPointB0 i) x :=
                beam_point_mem_dendriteArc_of_cut ht0 ht1 ht_nd
                  (mem_belowClosed_iff.mpr (Or.inr (mem_belowConePart_iff.mpr
                    (Or.inl ⟨dyadicSeq i, ⟨(dyadicSeq_pos i).le, ht_mem.1.le⟩, rfl⟩))))
                  (fun h ↦ ht_mem.1.ne ((beamAt [] 0).point_injective h))
                  (mem_aboveClosed_iff.mpr (Or.inr ⟨j, ht_mem.2, hxj⟩)) hc_ne_j
              rw [isDendrite_DInfty.dendriteArc_symm] at hc_mem
              refine ⟨c, (beamAt [] 0).point_mem_segment ⟨ht0.le, ht1⟩, fun h ↦ ?_, hc_mem⟩
              exact ht_mem.1.ne' ((beamAt [] 0).point_injective (congrArg Subtype.val h))
        · obtain ⟨t, ht_mem, ht_nd⟩ := exists_non_dyadic_in_Ioo (dyadicSeq_pos i)
          have ht0 : 0 < t := ht_mem.1
          have ht1 : t ≤ 1 := ht_mem.2.le.trans (dyadicSeq_lt_one i).le
          have hx_out : x.1 ∈ closure (DUnionSet \ (beamAt [] 0).cone) := by
            have hcov : DInftySet = closure (DUnionSet ∩ (beamAt [] 0).cone) ∪
                closure (DUnionSet \ (beamAt [] 0).cone) := by
              rw [DInftySet_def, ← closure_union]
              congr 1
              ext w
              simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
              by_cases hw : w ∈ (beamAt [] 0).cone <;> tauto
            rcases (Set.ext_iff.mp hcov x.1).mp x.2 with h_in | h_out
            · rw [closure_DUnionSet_inter_beamCone] at h_in
              exact absurd h_in.2 hcone
            · exact h_out
          let c : DInfty := ⟨(beamAt [] 0).point t, DUnionSet_subset_DInftySet
            (beamAt_segment_subset_DUnionSet [] 0 ((beamAt [] 0).point_mem_segment ⟨ht0.le, ht1⟩))⟩
          have hc_mem : c ∈ dendriteArc x (dyadicPointB0 i) :=
            beam_point_mem_dendriteArc_of_cut ht0 ht1 ht_nd
              (mem_belowClosed_iff.mpr (Or.inl hx_out))
              (fun h ↦ hcone (h ▸ (beamAt [] 0).segment_subset_cone
                ((beamAt [] 0).point_mem_segment ⟨ht0.le, ht1⟩)))
              (mem_aboveClosed_iff.mpr (Or.inl ⟨dyadicSeq i,
                ⟨ht_mem.2.le, (dyadicSeq_lt_one i).le⟩, rfl⟩))
              (fun h ↦ ht_mem.2.ne' ((beamAt [] 0).point_injective h))
          refine ⟨c, (beamAt [] 0).point_mem_segment ⟨ht0.le, ht1⟩, fun h ↦ ?_, hc_mem⟩
          exact ht_mem.2.ne ((beamAt [] 0).point_injective (congrArg Subtype.val h))
      obtain ⟨c, hcB, hc_ne, hc_arc⟩ := hbad
      exact hc_ne (mem_singleton_iff.mp (harc_inter.subset ⟨hc_arc, hcB⟩))
  · intro x hxK
    by_cases hxy : x = dyadicPointB0 i
    · exact Or.inl hxy
    · refine Or.inr ⟨hxy, Subset.antisymm ?_ (singleton_subset_iff.mpr
        ⟨isDendrite_DInfty.snd_mem_dendriteArc x (dyadicPointB0 i), dyadicPointB0_mem_B0 i⟩)⟩
      have hK_conn : IsPreconnected K := by
        have himg : (Subtype.val : DInfty → Plane) '' K = DInftySet ∩ starCone [(0, i)] := by
          rw [Subtype.image_preimage_coe, inter_comm]
        exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp
          (himg ▸ (isConnected_DInfty_inter_starCone [(0, i)]).isPreconnected)
      have hyK : dyadicPointB0 i ∈ K := by
        change (dyadicPointB0 i : Plane) ∈ starCone [(0, i)]
        rw [dyadicPointB0_eq_starCenter i]
        exact starCenter_mem_starCone [(0, i)]
      have harc_sub := isDendrite_DInfty.dendriteArc_subset_of_isPreconnected hK_conn hxK hyK
      rintro z ⟨hz_arc, hz_B₀⟩
      have hzk := harc_sub hz_arc
      have hinter := starCone_inter_beamAt_segment_eq_singleton [] 0 i
      rw [List.nil_append] at hinter
      have hz_eq : z.1 = starCenter [(0, i)] := mem_singleton_iff.mp (hinter ▸ ⟨hzk, hz_B₀⟩)
      exact Subtype.ext (hz_eq.trans (dyadicPointB0_eq_starCenter i).symm)

theorem isDendrite_subDendriteEa (i : ℕ) : IsDendrite (subDendriteEa i) := by
  rw [subDendriteEa_eq_starCone i]
  let K : Set DInfty := Subtype.val ⁻¹' starCone [(0, i)]
  have hK_closed : IsClosed K := (starCone_isClosed _).preimage continuous_subtype_val
  have hK_comp : IsCompact K := hK_closed.isCompact
  have himg : (Subtype.val : DInfty → Plane) '' K = DInftySet ∩ starCone [(0, i)] := by
    rw [Subtype.image_preimage_coe, inter_comm]
  have hyK : dyadicPointB0 i ∈ K := by
    change (dyadicPointB0 i : Plane) ∈ starCone [(0, i)]
    rw [dyadicPointB0_eq_starCenter i]
    exact starCenter_mem_starCone [(0, i)]
  have hK_conn : IsConnected K :=
    ⟨⟨dyadicPointB0 i, hyK⟩, Topology.IsInducing.subtypeVal.isPreconnected_image.mp
        (himg ▸ (isConnected_DInfty_inter_starCone [(0, i)]).isPreconnected)⟩
  let z₁ : DInfty := ⟨(beamAt [(0, i)] 0).point 1, DUnionSet_subset_DInftySet
    (beamAt_segment_subset_DUnionSet [(0, i)] 0 (beamAt [(0, i)] 0).point_one_mem_segment)⟩
  have hz₁_mem : z₁ ∈ K :=
    beamAt_segment_subset_starCone [(0, i)] 0 (beamAt [(0, i)] 0).point_one_mem_segment
  have hK_nt : K.Nontrivial := ⟨dyadicPointB0 i, hyK, z₁, hz₁_mem, fun h ↦ by
      have hpt : (beamAt [(0, i)] 0).point 0 = (beamAt [(0, i)] 0).point 1 := by
        rw [(beamAt [(0, i)] 0).point_zero, beamAt_base_eq_starCenter,
          ← dyadicPointB0_eq_starCenter i, h]
      exact zero_ne_one ((beamAt [(0, i)] 0).point_injective hpt)⟩
  exact isDendrite_DInfty.of_isContinuum_nontrivial ⟨hK_conn.nonempty, hK_comp, hK_conn⟩ hK_nt

/-- **Remark 4.2(vi)**: $\diam(E_{a_i}) \to 0$ as $i \to \infty$. -/
theorem tendsto_diam_subDendriteEa :
    Tendsto (fun i : ℕ ↦ Metric.diam (subDendriteEa i)) atTop (nhds 0) := by
  have hpow : Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero (fun _ ↦ Metric.diam_nonneg) (fun i ↦ ?_) hpow
  rw [subDendriteEa_eq_starCone i]
  have hd_sub : Metric.diam (Subtype.val ⁻¹' starCone [(0, i)] : Set DInfty) ≤
      Metric.diam (starCone [(0, i)]) := by
    refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun x hx y hy ↦ ?_
    exact Metric.dist_le_diam_of_mem (starCone_isCompact _).isBounded hx hy
  have hdiam : Metric.diam (starCone [(0, i)]) ≤ (1 / 2 : ℝ) ^ i := by
    simpa [coordSum_cons, coordSum_nil] using starCone_diam_le [(0, i)] (List.cons_ne_nil _ _)
  exact hd_sub.trans hdiam

end SubDendritesEa

end Papers.arxiv_2502_02778
