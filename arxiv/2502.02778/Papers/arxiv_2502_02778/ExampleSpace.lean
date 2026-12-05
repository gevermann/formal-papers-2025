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

public import PaperLib.Topology.Connected.DendriteOrder
public import Papers.arxiv_2502_02778.ExampleCovers

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing
import TauCeti.Analysis.Complex.Circle

/-!
# Peano Continuum and Dendrite Proofs for $D_\infty$ and Finite Levels $D_n$

This module proves that $D_\infty$ and each finite stage $D_{d+1}$ ($d \in \mathbb{N}$) constructed
in Section~4 of `arXiv:2502.02778` (`main.tex:397-468`) are
dendrites (`TopologicalSpace.IsDendrite`):

- `Papers.arxiv_2502_02778.instConnectedSpaceDInfty`,
  `Papers.arxiv_2502_02778.instLocallyConnectedSpaceDInfty`,
  `Papers.arxiv_2502_02778.isPeanoContinuum_DInfty`: $D_\infty$ is a Peano continuum.
- `Papers.arxiv_2502_02778.exists_point_separating_pair_DInfty`,
  `Papers.arxiv_2502_02778.no_isJordanCurve_DInfty`,
  `Papers.arxiv_2502_02778.isDendrite_DInfty`: cut-point separation implies $D_\infty$ contains
  no simple closed curve, hence is a dendrite.
- `Papers.arxiv_2502_02778.isCompact_DLevel`, `Papers.arxiv_2502_02778.isConnected_DLevel`,
  `Papers.arxiv_2502_02778.isDendrite_DLevel`, `Papers.arxiv_2502_02778.DLevel_strict_subset`:
  each finite stage $D_{d+1}$ is a dendrite and $D_d \subsetneq D_{d+1}$.

## Source correspondence

- Source file: `main.tex` (`arXiv:2502.02778v1`)
- Section 4 construction of $D_n$ and $D_\infty$ as dendrites (`main.tex:397-468`):
  `Papers.arxiv_2502_02778.isDendrite_DInfty`, `Papers.arxiv_2502_02778.isDendrite_DLevel`,
  `Papers.arxiv_2502_02778.DLevel_strict_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02778

open Set Function Filter Topology TopologicalSpace

section ConnectedAndPeanoDInfty

lemma isConnected_DInftySet : IsConnected DInftySet := by
  have hcov : DInftySet = ⋃ n : ℕ, (DInftySet ∩ (beamAt [] n).cone) := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ ↦ inter_subset_left)
    intro z hz
    have h1 : z ∈ DInftySet ∩ starCone [] := ⟨hz, starCone_nil ▸ DInftySet_subset_closedBall hz⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (DInftySet_inter_starCone_subset_iUnion_beamCone [] h1)
    exact mem_iUnion.mpr ⟨n, hz, hn⟩
  rw [hcov]
  refine ⟨⟨0, mem_iUnion.mpr ⟨0, zero_mem_DInftySet, (beamAt [] 0).segment_subset_cone
    (starCenter_nil ▸ starCenter_mem_beamAt_segment [] 0)⟩⟩,
    isPreconnected_iUnion ⟨0, mem_iInter.mpr fun n ↦
      ⟨zero_mem_DInftySet, (beamAt [] n).segment_subset_cone
        (starCenter_nil ▸ starCenter_mem_beamAt_segment [] n)⟩⟩
    fun n ↦ (isConnected_DInfty_inter_beamCone [] n).isPreconnected⟩

instance instConnectedSpaceDInfty : ConnectedSpace DInfty :=
  isConnected_iff_connectedSpace.mp isConnected_DInftySet

private lemma exists_pos_le_dyadicSeq_lt (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i < k, δ ≤ dyadicSeq i := by
  induction k with
  | zero => exact ⟨1, zero_lt_one, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    obtain ⟨δ, hδ, hk⟩ := ih
    refine ⟨min δ (dyadicSeq k), lt_min hδ (dyadicSeq_pos k), fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
    · exact (min_le_left _ _).trans (hk i hilt)
    · exact min_le_right _ _

private lemma exists_pos_dist_dyadicSeq_ne (r : ℝ) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i < k, dyadicSeq i ≠ r → δ ≤ |dyadicSeq i - r| := by
  induction k with
  | zero => exact ⟨1, zero_lt_one, fun _ hi _ ↦ (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    obtain ⟨δ, hδ, hk⟩ := ih
    by_cases hkr : dyadicSeq k = r
    · refine ⟨δ, hδ, fun i hi hir ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
      · exact hk i hilt hir
      · exact absurd hkr hir
    · refine ⟨min δ |dyadicSeq k - r|, lt_min hδ (abs_pos.mpr (sub_ne_zero.mpr hkr)), ?_⟩
      intro i hi hir
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
      · exact (min_le_left _ _).trans (hk i hilt hir)
      · exact min_le_right _ _

private lemma exists_two_mul_childRad_lt (p : List (ℕ × ℕ)) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ I₀ : ℕ, ∀ i ≥ I₀, 2 * (beamAt p n).childRad i < η := by
  have ht : Tendsto (fun i : ℕ ↦ 2 * (beamAt p n).childRad i) atTop (nhds 0) := by
    have hpow : Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul : Tendsto (fun i : ℕ ↦ ((1 / 4 : ℝ) * (beamAt p n).len) * (1 / 2 : ℝ) ^ i)
        atTop (nhds (((1 / 4 : ℝ) * (beamAt p n).len) * 0)) :=
      tendsto_const_nhds.mul hpow
    rw [mul_zero] at hmul
    refine squeeze_zero (fun i ↦ mul_nonneg (by norm_num) ((beamAt p n).childRad_pos i).le)
      (fun i ↦ ?_) hmul
    have hr1 := (beamAt p n).childRad_le_half_pow i
    linarith
  exact eventually_atTop.mp (ht.eventually (gt_mem_nhds hη))

private lemma exists_star_nbhd_data (q : List (ℕ × ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (s : ℕ → ℝ) (W : Set Plane),
      (∀ n, s n ∈ Set.Ioo (0 : ℝ) 1 ∧ s n ∉ Set.range dyadicSeq) ∧
      starCenter q ∈ W ∧ W ⊆ DInftySet ∧ IsPreconnected W ∧
      W ⊆ Metric.ball (starCenter q) (ε / 2) ∧
      ∀ z ∈ DInftySet ∩ starCone q,
        z ∈ W ∨ ∃ n < N, z ∈ aboveClosed q n (s n) := by
  have hpow_lim : Tendsto (fun n : ℕ ↦ 8 * (1 / 2 : ℝ) ^ (5 * q.length + coordSum q + n))
      atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul : Tendsto (fun n : ℕ ↦
        (8 * (1 / 2 : ℝ) ^ (5 * q.length + coordSum q)) * (1 / 2 : ℝ) ^ n)
        atTop (nhds ((8 * (1 / 2 : ℝ) ^ (5 * q.length + coordSum q)) * 0)) :=
      tendsto_const_nhds.mul hpow
    rw [mul_zero] at hmul
    exact hmul.congr fun n ↦ by rw [mul_assoc, ← pow_add]
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hpow_lim.eventually (gt_mem_nhds (by linarith : 0 < ε / 2)))
  have hs_ex : ∀ n : ℕ, ∃ s : ℝ,
      s ∈ Set.Ioo (0 : ℝ) 1 ∧ s ∉ Set.range dyadicSeq ∧
      s * (beamAt q n).len < ε / 4 ∧
      ∀ i : ℕ, dyadicSeq i < s → 2 * (beamAt q n).childRad i < ε / 4 := by
    intro n
    obtain ⟨I₀, hI₀⟩ := exists_two_mul_childRad_lt q n (by linarith : 0 < ε / 4)
    obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_le_dyadicSeq_lt I₀
    have hlen_pos := (beamAt q n).len_pos
    let b : ℝ := min 1 (min (ε / (4 * (beamAt q n).len)) δ)
    have hb : 0 < b := lt_min zero_lt_one (lt_min (by positivity) hδ)
    obtain ⟨s, hs_mem, hs_nd⟩ := exists_non_dyadic_in_Ioo hb
    refine ⟨s, ⟨hs_mem.1, hs_mem.2.trans_le (min_le_left _ _)⟩, hs_nd, ?_, fun i hi ↦ ?_⟩
    · have hs_lt : s < ε / (4 * (beamAt q n).len) :=
        hs_mem.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h1 := (lt_div_iff₀ (by positivity)).mp hs_lt
      linarith
    · have hs_lt_δ : s < δ :=
        hs_mem.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hi_ge : I₀ ≤ i := by
        by_contra hlt
        rw [not_le] at hlt
        linarith [hδ_le i hlt]
      exact hI₀ i hi_ge
  choose s hs_mem hs_nd hs_len hs_rad using hs_ex
  let W : Set Plane :=
    ⋃ n : ℕ, (if n < N then DInftySet ∩ belowConePart q n (s n) else DInftySet ∩ (beamAt q n).cone)
  have hctr_mem : ∀ n : ℕ, starCenter q ∈
      (if n < N then DInftySet ∩ belowConePart q n (s n) else DInftySet ∩ (beamAt q n).cone) := by
    intro n
    split_ifs
    · exact ⟨DUnionSet_subset_DInftySet (starCenter_mem_DUnionSet q), mem_belowConePart_iff.mpr
        (Or.inl ⟨0, ⟨le_rfl, (hs_mem n).1.le⟩,
          by rw [(beamAt q n).point_zero, beamAt_base_eq_starCenter]⟩)⟩
    · exact ⟨DUnionSet_subset_DInftySet (starCenter_mem_DUnionSet q),
        (beamAt q n).segment_subset_cone (starCenter_mem_beamAt_segment q n)⟩
  refine ⟨N, s, W, fun n ↦ ⟨hs_mem n, hs_nd n⟩, mem_iUnion.mpr ⟨0, hctr_mem 0⟩, ?_, ?_, ?_, ?_⟩
  · refine iUnion_subset fun n ↦ ?_
    split_ifs <;> exact inter_subset_left
  · refine isPreconnected_iUnion ⟨starCenter q, mem_iInter.mpr hctr_mem⟩ fun n ↦ ?_
    split_ifs
    · exact (isConnected_DInftySet_inter_belowConePart q n (hs_mem n).1.le
        (hs_mem n).2.le).isPreconnected
    · exact (isConnected_DInfty_inter_beamCone q n).isPreconnected
  · intro z hzW
    obtain ⟨n, hzn⟩ := mem_iUnion.mp hzW
    rw [Metric.mem_ball]
    by_cases hn : n < N
    · simp only [hn, ↓reduceIte] at hzn
      rcases mem_belowConePart_iff.mp hzn.2 with ⟨u, hu, rfl⟩ | ⟨i, hi, hzi⟩
      · rw [← beamAt_base_eq_starCenter q n, ← (beamAt q n).point_zero,
          (beamAt q n).dist_point_point, sub_zero, abs_of_nonneg hu.1]
        have hlen_le : u * (beamAt q n).len ≤ s n * (beamAt q n).len :=
          mul_le_mul_of_nonneg_right hu.2 (beamAt q n).len_pos.le
        linarith [hs_len n]
      · rw [starCone_append_singleton] at hzi
        have hcb := Metric.mem_closedBall.mp
          (((beamAt q n).childSector i).cone_subset_closedBall hzi)
        rw [Beam.childSector_base, Beam.childSector_len] at hcb
        have hcd : dist ((beamAt q n).childCenter i) (starCenter q) =
            dyadicSeq i * (beamAt q n).len := by
          rw [Beam.childCenter_def, ← beamAt_base_eq_starCenter q n]
          exact (beamAt q n).dist_point_base (dyadicSeq_pos i).le
        have hcl_lt : dyadicSeq i * (beamAt q n).len < ε / 4 := by
          have h1 : dyadicSeq i * (beamAt q n).len < s n * (beamAt q n).len :=
            mul_lt_mul_of_pos_right hi (beamAt q n).len_pos
          linarith [hs_len n]
        have hrad := hs_rad n i hi
        linarith [dist_triangle z ((beamAt q n).childCenter i) (starCenter q)]
    · simp only [hn, ↓reduceIte] at hzn
      have hdiam := Metric.dist_le_diam_of_mem (beamAt q n).isCompact_cone.isBounded hzn.2
        ((beamAt q n).segment_subset_cone (starCenter_mem_beamAt_segment q n))
      exact (hdiam.trans (beamAt_cone_diam_le q n)).trans_lt (hN n (Nat.not_lt.mp hn))
  · intro z hz
    obtain ⟨n, hzc⟩ := mem_iUnion.mp (DInftySet_inter_starCone_subset_iUnion_beamCone q hz)
    by_cases hn : n < N
    · rcases DInftySet_subset_belowClosed_union_aboveClosed q n (hs_nd n) hz.1 with
          hz_below | hz_above
      · rcases mem_belowClosed_iff.mp hz_below with hz_cl | hz_cp
        · have hctr : z = starCenter q :=
            mem_singleton_iff.mp (closure_DUnionSet_sdiff_beamCone_inter q n ⟨hz_cl, hzc⟩)
          exact Or.inl (hctr ▸ mem_iUnion.mpr ⟨0, hctr_mem 0⟩)
        · exact Or.inl (mem_iUnion.mpr ⟨n, by simp only [hn, ↓reduceIte]; exact ⟨hz.1, hz_cp⟩⟩)
      · exact Or.inr ⟨n, hn, hz_above⟩
    · exact Or.inl (mem_iUnion.mpr ⟨n, by simp only [hn, ↓reduceIte]; exact ⟨hz.1, hzc⟩⟩)

private lemma inf_ne_starCenter (σ : ℕ → ℕ × ℕ) (p : List (ℕ × ℕ)) :
    evalInf σ ≠ starCenter p := by
  intro h
  cases p with
  | nil =>
    rw [starCenter_nil, ← evalItin_inf, ← evalItin_origin] at h
    exact evalItin_injective.ne (by simp : DendriteItin.inf σ ≠ .origin) h
  | cons hd tl =>
    have heq : hd :: tl = (hd :: tl).dropLast ++ [(hd :: tl).getLast (List.cons_ne_nil _ _)] :=
      (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm
    set q := (hd :: tl).dropLast
    set a := (hd :: tl).getLast (List.cons_ne_nil _ _)
    have hfin :
        evalItin (.fin q a.1 ⟨dyadicSeq a.2, dyadicSeq_pos a.2, (dyadicSeq_lt_one a.2).le⟩) =
          starCenter (hd :: tl) := by
      rw [evalItin_fin, ← Beam.childCenter_def, ← starCenter_append_singleton, ← Prod.eta a, ← heq]
    rw [← evalItin_inf] at h
    exact evalItin_injective.ne (by simp : DendriteItin.inf σ ≠ .fin q a.1 _) (h.trans hfin.symm)

private lemma locallyConnectedSpace_at_nonDyadic_beam
    (p : List (ℕ × ℕ)) (n : ℕ) (r : Set.Ioc (0 : ℝ) 1)
    (hr_nd : r.1 ∉ Set.range dyadicSeq) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set DInfty, V ∈ 𝓝 (itinEquiv (.fin p n r)) ∧ IsPreconnected V ∧
      V ⊆ Metric.ball (itinEquiv (.fin p n r)) ε := by
  let x : DInfty := itinEquiv (.fin p n r)
  have hx_pt : x.1 = (beamAt p n).point r.1 := by simp [x]
  obtain ⟨I₀, hI₀⟩ := exists_two_mul_childRad_lt p n (by linarith : 0 < ε / 2)
  obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_dist_dyadicSeq_ne r.1 I₀
  have hlen_pos := (beamAt p n).len_pos
  let δ₀ : ℝ := min (r.1 / 2) (min (ε / (4 * (beamAt p n).len)) δ)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos r.2.1) (lt_min (by positivity) hδ)
  obtain ⟨t₁, ht₁_mem, ht₁_nd⟩ := exists_non_dyadic_in_Ioo (show r.1 - δ₀ < r.1 by linarith)
  have hδ₀_le : δ₀ ≤ r.1 / 2 := min_le_left _ _
  have ht₁0 : 0 < t₁ := by linarith [ht₁_mem.1]
  have ht₁_diff : r.1 - t₁ < δ₀ := by linarith [ht₁_mem.1]
  have hr_not_below : x.1 ∉ belowClosed p n t₁ := by
    intro hmem
    have hmem_above : x.1 ∈ aboveClosed p n t₁ :=
      mem_aboveClosed_iff.mpr (Or.inl ⟨r.1, ⟨ht₁_mem.2.le, r.2.2⟩, hx_pt.symm⟩)
    have hpt := mem_singleton_iff.mp
      ((aboveClosed_inter_belowClosed p n ht₁0 (ht₁_mem.2.le.trans r.2.2)).subset
        ⟨hmem_above, hmem⟩)
    exact ht₁_mem.2.ne ((beamAt p n).point_injective (hx_pt.symm.trans hpt)).symm
  by_cases hr1 : r.1 = 1
  · let V : Set DInfty := Subtype.val ⁻¹' aboveClosed p n t₁
    have hsub : Subtype.val ⁻¹' (belowClosed p n t₁)ᶜ ⊆ V := fun y hy ↦ by
      rcases DInftySet_subset_belowClosed_union_aboveClosed p n ht₁_nd y.2 with hlo | hhi
      · exact absurd hlo hy
      · exact hhi
    have hV_nhds : V ∈ 𝓝 x := Filter.mem_of_superset
      ((isClosed_belowClosed p n ht₁0.le).isOpen_compl.preimage continuous_subtype_val |>.mem_nhds
        hr_not_below) hsub
    have hV_pre : IsPreconnected V := by
      have himg : (Subtype.val : DInfty → Plane) '' V = DInftySet ∩ aboveClosed p n t₁ := by
        rw [Subtype.image_preimage_coe, inter_comm]
      exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp
        (himg ▸ (isConnected_DInftySet_inter_aboveClosed p n ht₁0.le
          (ht₁_mem.2.le.trans r.2.2)).isPreconnected)
    refine ⟨V, hV_nhds, hV_pre, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, hx_pt]
    rcases mem_aboveClosed_iff.mp hy with ⟨s, hs, hsy⟩ | ⟨i, hi, hyi⟩
    · rw [← hsy, (beamAt p n).dist_point_point]
      have hdist_s : |s - r.1| < δ₀ := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2, hr1]⟩
      have h1 : |s - r.1| * (beamAt p n).len < δ₀ * (beamAt p n).len :=
        mul_lt_mul_of_pos_right hdist_s hlen_pos
      have h2 : δ₀ * (beamAt p n).len ≤ (ε / (4 * (beamAt p n).len)) * (beamAt p n).len :=
        mul_le_mul_of_nonneg_right
          ((min_le_right _ _).trans (min_le_left _ _)) hlen_pos.le
      have h3 : (ε / (4 * (beamAt p n).len)) * (beamAt p n).len = ε / 4 := by
        field_simp
      linarith
    · rw [starCone_append_singleton] at hyi
      have hcb := Metric.mem_closedBall.mp (((beamAt p n).childSector i).cone_subset_closedBall hyi)
      rw [Beam.childSector_base, Beam.childSector_len] at hcb
      have hi_ge : I₀ ≤ i := by
        by_contra hlt
        rw [not_le] at hlt
        have hd_ge := hδ_le i hlt (fun h ↦ hr_nd ⟨i, h⟩)
        have hlt2 : |dyadicSeq i - r.1| < δ := by
          rw [abs_lt]
          have hdl : δ₀ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
          constructor <;> linarith [dyadicSeq_lt_one i, hr1, hi, ht₁_mem.1]
        linarith
      have hrad := hI₀ i hi_ge
      have hdist_c : dist ((beamAt p n).childCenter i) ((beamAt p n).point r.1) < ε / 4 := by
        rw [Beam.childCenter_def, (beamAt p n).dist_point_point]
        have hlt_d : |dyadicSeq i - r.1| < δ₀ :=
          abs_lt.mpr ⟨by linarith [hi], by linarith [dyadicSeq_lt_one i, hr1]⟩
        have h1 : |dyadicSeq i - r.1| * (beamAt p n).len < δ₀ * (beamAt p n).len :=
          mul_lt_mul_of_pos_right hlt_d hlen_pos
        have h2 : δ₀ * (beamAt p n).len ≤ (ε / (4 * (beamAt p n).len)) * (beamAt p n).len :=
          mul_le_mul_of_nonneg_right
            ((min_le_right _ _).trans (min_le_left _ _)) hlen_pos.le
        have h3 : (ε / (4 * (beamAt p n).len)) * (beamAt p n).len = ε / 4 := by
          field_simp
        linarith
      linarith [dist_triangle y.1 ((beamAt p n).childCenter i) ((beamAt p n).point r.1)]
  · have hr_lt1 : r.1 < 1 := lt_of_le_of_ne r.2.2 hr1
    let δ₁ : ℝ := min ((1 - r.1) / 2) δ₀
    have hδ₁ : 0 < δ₁ := lt_min (by linarith) hδ₀
    obtain ⟨t₂, ht₂_mem, ht₂_nd⟩ := exists_non_dyadic_in_Ioo (show r.1 < r.1 + δ₁ by linarith)
    have ht₂1 : t₂ < 1 := by linarith [ht₂_mem.2, min_le_left ((1 - r.1) / 2) δ₀]
    have ht₁₂ : t₁ ≤ t₂ := (ht₁_mem.2.trans ht₂_mem.1).le
    have hr_not_above : x.1 ∉ aboveClosed p n t₂ := by
      intro hmem
      have hmem_mid : x.1 ∈ midClosed p n t₁ t₂ :=
        mem_midClosed_iff.mpr (Or.inl ⟨r.1, ⟨ht₁_mem.2.le, ht₂_mem.1.le⟩, hx_pt.symm⟩)
      have hpt := mem_singleton_iff.mp
        ((midClosed_inter_aboveClosed p n ht₁0.le ht₁₂ ht₂1.le).subset ⟨hmem_mid, hmem⟩)
      exact ht₂_mem.1.ne ((beamAt p n).point_injective (hx_pt.symm.trans hpt))
    let V : Set DInfty := Subtype.val ⁻¹' midClosed p n t₁ t₂
    have hsub : Subtype.val ⁻¹' (belowClosed p n t₁ ∪ aboveClosed p n t₂)ᶜ ⊆ V := fun y hy ↦ by
      rcases DInftySet_subset_below_mid_above p n ht₁_nd ht₂_nd y.2 with
          (hlo | hmid) | hhi
      · exact absurd (Or.inl hlo) hy
      · exact hmid
      · exact absurd (Or.inr hhi) hy
    have hOpen : IsOpen (Subtype.val ⁻¹' (belowClosed p n t₁ ∪ aboveClosed p n t₂)ᶜ : Set DInfty) :=
      ((isClosed_belowClosed p n ht₁0.le).union
        (isClosed_aboveClosed p n ht₂1.le)).isOpen_compl.preimage continuous_subtype_val
    have hV_nhds : V ∈ 𝓝 x :=
      Filter.mem_of_superset (hOpen.mem_nhds (not_or.mpr ⟨hr_not_below, hr_not_above⟩)) hsub
    have hV_pre : IsPreconnected V := by
      have himg : (Subtype.val : DInfty → Plane) '' V = DInftySet ∩ midClosed p n t₁ t₂ := by
        rw [Subtype.image_preimage_coe, inter_comm]
      exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp
        (himg ▸ (isConnected_DInftySet_inter_midClosed p n ht₁0.le ht₁₂ ht₂1.le).isPreconnected)
    refine ⟨V, hV_nhds, hV_pre, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, hx_pt]
    rcases mem_midClosed_iff.mp hy with ⟨s, hs, hsy⟩ | ⟨i, hi, hyi⟩
    · rw [← hsy, (beamAt p n).dist_point_point]
      have hdist_s : |s - r.1| < δ₀ := abs_lt.mpr
        ⟨by linarith [hs.1], by linarith [hs.2, ht₂_mem.2, min_le_right ((1 - r.1) / 2) δ₀]⟩
      have h1 : |s - r.1| * (beamAt p n).len < δ₀ * (beamAt p n).len :=
        mul_lt_mul_of_pos_right hdist_s hlen_pos
      have h2 : δ₀ * (beamAt p n).len ≤ (ε / (4 * (beamAt p n).len)) * (beamAt p n).len :=
        mul_le_mul_of_nonneg_right
          ((min_le_right _ _).trans (min_le_left _ _)) hlen_pos.le
      have h3 : (ε / (4 * (beamAt p n).len)) * (beamAt p n).len = ε / 4 := by
        field_simp
      linarith
    · rw [starCone_append_singleton] at hyi
      have hcb := Metric.mem_closedBall.mp (((beamAt p n).childSector i).cone_subset_closedBall hyi)
      rw [Beam.childSector_base, Beam.childSector_len] at hcb
      have hdy_dist : |dyadicSeq i - r.1| < δ₀ := abs_lt.mpr
        ⟨by linarith [hi.1], by linarith [hi.2, ht₂_mem.2, min_le_right ((1 - r.1) / 2) δ₀]⟩
      have hi_ge : I₀ ≤ i := by
        by_contra hlt
        rw [not_le] at hlt
        have hd_ge := hδ_le i hlt (fun h ↦ hr_nd ⟨i, h⟩)
        have hdl : δ₀ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      have hrad := hI₀ i hi_ge
      have hdist_c : dist ((beamAt p n).childCenter i) ((beamAt p n).point r.1) < ε / 4 := by
        rw [Beam.childCenter_def, (beamAt p n).dist_point_point]
        have h1 : |dyadicSeq i - r.1| * (beamAt p n).len < δ₀ * (beamAt p n).len :=
          mul_lt_mul_of_pos_right hdy_dist hlen_pos
        have h2 : δ₀ * (beamAt p n).len ≤ (ε / (4 * (beamAt p n).len)) * (beamAt p n).len :=
          mul_le_mul_of_nonneg_right
            ((min_le_right _ _).trans (min_le_left _ _)) hlen_pos.le
        have h3 : (ε / (4 * (beamAt p n).len)) * (beamAt p n).len = ε / 4 := by
          field_simp
        linarith
      linarith [dist_triangle y.1 ((beamAt p n).childCenter i) ((beamAt p n).point r.1)]

instance instLocallyConnectedSpaceDInfty : LocallyConnectedSpace DInfty := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  rcases hι : itinEquiv.symm x with ⟨⟩ | ⟨p, n, r⟩ | ⟨σ⟩
  · have hx0 : x.1 = starCenter [] := by
      have h1 := congrArg (fun y ↦ (itinEquiv y : Plane)) hι
      simp only [coe_itinEquiv, Equiv.apply_symm_apply, evalItin_origin] at h1
      exact h1.trans starCenter_nil.symm
    obtain ⟨N, s, W, hs, hctrW, hWD, hWc, hWball, hWcov⟩ := exists_star_nbhd_data [] hε
    let V : Set DInfty := Subtype.val ⁻¹' W
    have hV_sub_ball : V ⊆ Metric.ball x ε := fun y hy ↦ by
      rw [Metric.mem_ball, Subtype.dist_eq, hx0]
      exact (hWball hy).trans_le (by linarith)
    have himg : (Subtype.val : DInfty → Plane) '' V = W := by
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr hWD]
    have hV_pre : IsPreconnected V :=
      Topology.IsInducing.subtypeVal.isPreconnected_image.mp (himg ▸ hWc)
    let F : Set Plane := ⋃ m ∈ Finset.range N, aboveClosed [] m (s m)
    have hF_closed : IsClosed F :=
      (Finset.finite_toSet _).isClosed_biUnion fun m _ ↦ isClosed_aboveClosed [] m (hs m).1.2.le
    have hx_not_F : x.1 ∉ F := by
      rw [hx0, mem_iUnion₂]
      rintro ⟨m, _, hm⟩
      exact starCenter_notMem_aboveClosed [] m (hs m).1.1 hm
    have hsub : Subtype.val ⁻¹' Fᶜ ⊆ V := fun y hy ↦ by
      have hy_sc : y.1 ∈ DInftySet ∩ starCone [] :=
        ⟨y.2, starCone_nil ▸ DInftySet_subset_closedBall y.2⟩
      rcases hWcov y.1 hy_sc with hyW | ⟨m, hm, hym⟩
      · exact hyW
      · exact absurd (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm, hym⟩) hy
    have hV_nhds : V ∈ 𝓝 x :=
      Filter.mem_of_superset (hF_closed.isOpen_compl.preimage continuous_subtype_val |>.mem_nhds
        hx_not_F) hsub
    exact ⟨V, hV_nhds, hV_pre, hV_sub_ball.trans hball⟩
  · by_cases hr_dy : ∃ i₀ : ℕ, dyadicSeq i₀ = r.1
    · obtain ⟨i₀, hi₀⟩ := hr_dy
      let q : List (ℕ × ℕ) := p ++ [(n, i₀)]
      have hx_eq : x.1 = starCenter q := by
        have h1 := congrArg (fun y ↦ (itinEquiv y : Plane)) hι
        simp only [coe_itinEquiv, Equiv.apply_symm_apply, evalItin_fin] at h1
        rw [starCenter_append_singleton, Beam.childCenter_def, hi₀]
        exact h1
      obtain ⟨N, s, W, hs, hctrW, hWD, hWc, hWball, hWcov⟩ := exists_star_nbhd_data q hε
      obtain ⟨I₀, hI₀⟩ := exists_two_mul_childRad_lt p n (by linarith : 0 < ε / 4)
      obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_dist_dyadicSeq_ne r.1 I₀
      have hlen_pos := (beamAt p n).len_pos
      let δ₀ : ℝ := min (r.1 / 2) (min ((1 - r.1) / 2) (min (ε / (4 * (beamAt p n).len)) δ))
      have hlt1 : r.1 < 1 := hi₀ ▸ dyadicSeq_lt_one i₀
      have hδ₀ : 0 < δ₀ :=
        lt_min (half_pos r.2.1) (lt_min (by linarith) (lt_min (by positivity) hδ))
      obtain ⟨t₁, ht₁_mem, ht₁_nd⟩ := exists_non_dyadic_in_Ioo (show r.1 - δ₀ < r.1 by linarith)
      obtain ⟨t₂, ht₂_mem, ht₂_nd⟩ := exists_non_dyadic_in_Ioo (show r.1 < r.1 + δ₀ by linarith)
      have hδ₀_1 : δ₀ ≤ r.1 / 2 := min_le_left _ _
      have hδ₀_2 : δ₀ ≤ (1 - r.1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have ht₁0 : 0 < t₁ := by linarith [ht₁_mem.1]
      have ht₂1 : t₂ < 1 := by linarith [ht₂_mem.2]
      have ht₁₂ : t₁ ≤ t₂ := (ht₁_mem.2.trans ht₂_mem.1).le
      let V_plane : Set Plane := W ∪ (DInftySet ∩ midCutClosed p n t₁ t₂ i₀)
      let V : Set DInfty := Subtype.val ⁻¹' V_plane
      have hV_conn : IsPreconnected V := by
        have himg : (Subtype.val : DInfty → Plane) '' V = V_plane := by
          rw [Subtype.image_preimage_coe, inter_eq_right.mpr
            (union_subset hWD inter_subset_left)]
        have hmid_conn := isConnected_DInftySet_inter_midCutClosed p n ht₁0.le ht₁₂ ht₂1.le i₀
        have hctr_mid : starCenter q ∈ DInftySet ∩ midCutClosed p n t₁ t₂ i₀ := by
          refine ⟨DUnionSet_subset_DInftySet (starCenter_mem_DUnionSet q),
            mem_midCutClosed_iff.mpr (Or.inl ?_)⟩
          refine ⟨r.1, ⟨ht₁_mem.2.le, ht₂_mem.1.le⟩, ?_⟩
          rw [starCenter_append_singleton, Beam.childCenter_def, hi₀]
        exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp
          (himg ▸ (hWc.union' ⟨starCenter q, hctrW, hctr_mid⟩ hmid_conn.isPreconnected))
      have hV_ball : V ⊆ Metric.ball x ε := fun y hy ↦ by
        rw [Metric.mem_ball, Subtype.dist_eq, hx_eq]
        rcases hy with hyW | ⟨_, hy_mid⟩
        · exact (hWball hyW).trans (by linarith)
        · rw [starCenter_append_singleton, Beam.childCenter_def, hi₀]
          rcases mem_midCutClosed_iff.mp hy_mid with ⟨u, hu, hux⟩ | ⟨i, hi, hyi⟩
          · rw [← hux, (beamAt p n).dist_point_point]
            have hdu : |u - r.1| < δ₀ := abs_lt.mpr
              ⟨by linarith [hu.1, ht₁_mem.1], by linarith [hu.2, ht₂_mem.2]⟩
            have h1 : |u - r.1| * (beamAt p n).len < δ₀ * (beamAt p n).len :=
              mul_lt_mul_of_pos_right hdu hlen_pos
            have h2 : δ₀ * (beamAt p n).len ≤ (ε / (4 * (beamAt p n).len)) * (beamAt p n).len :=
              mul_le_mul_of_nonneg_right
                ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
                hlen_pos.le
            have h3 : (ε / (4 * (beamAt p n).len)) * (beamAt p n).len = ε / 4 := by field_simp
            linarith
          · rw [starCone_append_singleton] at hyi
            have hcb :=
              Metric.mem_closedBall.mp (((beamAt p n).childSector i).cone_subset_closedBall hyi)
            rw [Beam.childSector_base, Beam.childSector_len] at hcb
            have hdy_dist : |dyadicSeq i - r.1| < δ₀ :=
              abs_lt.mpr ⟨by linarith [hi.1, ht₁_mem.1], by linarith [hi.2.1, ht₂_mem.2]⟩
            have hi_ge : I₀ ≤ i := by
              by_contra hlt
              rw [not_le] at hlt
              have hne : dyadicSeq i ≠ r.1 :=
                fun heq ↦ hi.2.2 (dyadicSeq_injective (heq.trans hi₀.symm))
              have hd_ge := hδ_le i hlt hne
              have hdl : δ₀ ≤ δ :=
                (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
              linarith
            have hrad := hI₀ i hi_ge
            have hdist_c : dist ((beamAt p n).childCenter i) ((beamAt p n).point r.1) < ε / 4 := by
              rw [Beam.childCenter_def, (beamAt p n).dist_point_point]
              have h1 : |dyadicSeq i - r.1| * (beamAt p n).len < δ₀ * (beamAt p n).len :=
                mul_lt_mul_of_pos_right hdy_dist hlen_pos
              have h2 : δ₀ * (beamAt p n).len ≤ (ε / (4 * (beamAt p n).len)) * (beamAt p n).len :=
                mul_le_mul_of_nonneg_right
                  ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
                  hlen_pos.le
              have h3 : (ε / (4 * (beamAt p n).len)) * (beamAt p n).len = ε / 4 := by field_simp
              linarith
            linarith [dist_triangle y.1 ((beamAt p n).childCenter i) ((beamAt p n).point r.1)]
      let F : Set Plane :=
        belowClosed p n t₁ ∪ aboveClosed p n t₂ ∪ ⋃ m ∈ Finset.range N, aboveClosed q m (s m)
      have hF_closed : IsClosed F :=
        ((isClosed_belowClosed p n ht₁0.le).union (isClosed_aboveClosed p n ht₂1.le)).union
          ((Finset.finite_toSet _).isClosed_biUnion fun m _ ↦
            isClosed_aboveClosed q m (hs m).1.2.le)
      have hx_pt : x.1 = (beamAt p n).point r.1 := by
        rw [hx_eq, starCenter_append_singleton, Beam.childCenter_def, hi₀]
      have hx_not_below : x.1 ∉ belowClosed p n t₁ := by
        intro hmem
        have hmid : x.1 ∈ midClosed p n t₁ t₂ :=
          mem_midClosed_iff.mpr (Or.inl ⟨r.1, ⟨ht₁_mem.2.le, ht₂_mem.1.le⟩, hx_pt.symm⟩)
        have hpt := mem_singleton_iff.mp
          ((midClosed_inter_belowClosed p n ht₁0 ht₁₂ ht₂1.le).subset ⟨hmid, hmem⟩)
        exact ht₁_mem.2.ne ((beamAt p n).point_injective (hx_pt.symm.trans hpt)).symm
      have hx_not_above : x.1 ∉ aboveClosed p n t₂ := by
        intro hmem
        have hmid : x.1 ∈ midClosed p n t₁ t₂ :=
          mem_midClosed_iff.mpr (Or.inl ⟨r.1, ⟨ht₁_mem.2.le, ht₂_mem.1.le⟩, hx_pt.symm⟩)
        have hpt := mem_singleton_iff.mp
          ((midClosed_inter_aboveClosed p n ht₁0.le ht₁₂ ht₂1.le).subset ⟨hmid, hmem⟩)
        exact ht₂_mem.1.ne ((beamAt p n).point_injective (hx_pt.symm.trans hpt))
      have hx_not_F : x.1 ∉ F := by
        rintro ((hlo | hhi) | hstar)
        · exact hx_not_below hlo
        · exact hx_not_above hhi
        · rw [mem_iUnion₂] at hstar
          obtain ⟨m, _, hm⟩ := hstar
          exact starCenter_notMem_aboveClosed q m (hs m).1.1 (hx_eq ▸ hm)
      have hsub : Subtype.val ⁻¹' Fᶜ ⊆ V := fun y hy ↦ by
        rcases DInftySet_subset_below_midCut_star_above p n ht₁_nd ht₂_nd i₀ y.2 with
            ((hlo | hmid) | hsc) | hhi
        · exact absurd (Or.inl (Or.inl hlo)) hy
        · exact Or.inr ⟨y.2, hmid⟩
        · rcases hWcov y.1 ⟨y.2, hsc⟩ with hyW | ⟨m, hm, hym⟩
          · exact Or.inl hyW
          · exact absurd (Or.inr (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm, hym⟩)) hy
        · exact absurd (Or.inl (Or.inr hhi)) hy
      have hV_nhds : V ∈ 𝓝 x :=
        Filter.mem_of_superset (hF_closed.isOpen_compl.preimage continuous_subtype_val |>.mem_nhds
          hx_not_F) hsub
      exact ⟨V, hV_nhds, hV_conn, hV_ball.trans hball⟩
    · obtain ⟨V, hV_nhds, hV_pre, hV_ball⟩ := locallyConnectedSpace_at_nonDyadic_beam p n r hr_dy hε
      have hx_eq : x = itinEquiv (.fin p n r) := by rw [← hι]; simp
      rw [← hx_eq] at hV_nhds hV_ball
      exact ⟨V, hV_nhds, hV_pre, hV_ball.trans hball⟩
  · have htend0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (5 * k)) atTop (nhds 0) := by
      have h5k : Tendsto (fun k : ℕ ↦ 5 * k) atTop atTop := by
        rw [tendsto_atTop_atTop]
        exact fun b ↦ ⟨b, fun k hk ↦ by omega⟩
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp h5k
    obtain ⟨k, hk⟩ := eventually_atTop.mp (htend0.eventually (gt_mem_nhds hε))
    let q : List (ℕ × ℕ) := prefixOf σ (k + 1)
    let V : Set DInfty := Subtype.val ⁻¹' starCone q
    let U₀ : Set DInfty := {y : DInfty | y.1 ∈ starCone q \ {starCenter q}}
    have hx_eq : x.1 = evalInf σ := by
      have h1 := congrArg (fun y ↦ (itinEquiv y : Plane)) hι
      simp only [coe_itinEquiv, Equiv.apply_symm_apply, evalItin_inf] at h1
      exact h1
    have hxU₀ : x ∈ U₀ := by
      refine ⟨hx_eq ▸ evalInf_mem_starCone σ (k + 1), ?_⟩
      rw [mem_singleton_iff, hx_eq]
      exact inf_ne_starCenter σ q
    have hV_nhds : V ∈ 𝓝 x :=
      Filter.mem_of_superset ((isOpen_DInfty_starCone_sdiff q).mem_nhds hxU₀)
        fun _ hy ↦ hy.1
    have hV_pre : IsPreconnected V := by
      have himg : (Subtype.val : DInfty → Plane) '' V = DInftySet ∩ starCone q := by
        rw [Subtype.image_preimage_coe, inter_comm]
      exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp
        (himg ▸ (isConnected_DInfty_inter_starCone q).isPreconnected)
    have hV_ball : V ⊆ Metric.ball x ε := fun y hy ↦ by
      rw [Metric.mem_ball, Subtype.dist_eq, hx_eq]
      have hd := Metric.dist_le_diam_of_mem (starCone_isCompact q).isBounded hy
        (evalInf_mem_starCone σ (k + 1))
      exact (hd.trans (starCone_prefixOf_diam_le σ k)).trans_lt (hk k le_rfl)
    exact ⟨V, hV_nhds, hV_pre, hV_ball.trans hball⟩

lemma isPeanoContinuum_DInfty : IsPeanoContinuum DInfty :=
  ⟨instCompactSpaceDInfty, instConnectedSpaceDInfty, instLocallyConnectedSpaceDInfty, inferInstance⟩

end ConnectedAndPeanoDInfty

section DendriteDInftyAndLevels

private lemma exists_coord_of_mem_beamCone {p : List (ℕ × ℕ)} {n : ℕ} {z : Plane}
    (hz : z ∈ DInftySet ∩ (beamAt p n).cone) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1,
      z = (beamAt p n).point r ∨ ∃ i : ℕ, r = dyadicSeq i ∧ z ∈ starCone (p ++ [(n, i)]) := by
  rcases DInftySet_inter_beamCone_subset_coneCov p n hz with hseg | hsc
  · obtain ⟨r, hr, rfl⟩ := (beamAt p n).mem_segment_iff_exists.mp hseg
    exact ⟨r, hr, Or.inl rfl⟩
  · obtain ⟨i, hzi⟩ := mem_iUnion.mp hsc
    exact ⟨dyadicSeq i, ⟨(dyadicSeq_pos i).le, (dyadicSeq_lt_one i).le⟩, Or.inr ⟨i, rfl, hzi⟩⟩

private lemma coord_pos_of_ne_starCenter {p : List (ℕ × ℕ)} {n : ℕ} {z : Plane} {r : ℝ}
    (hr0 : 0 ≤ r) (hz_ne : z ≠ starCenter p)
    (hcoord : z = (beamAt p n).point r ∨
      ∃ i : ℕ, r = dyadicSeq i ∧ z ∈ starCone (p ++ [(n, i)])) :
    0 < r := by
  rcases hcoord with rfl | ⟨i, rfl, _⟩
  · refine lt_of_le_of_ne hr0 (fun h0 ↦ hz_ne ?_)
    rw [← h0, (beamAt p n).point_zero, beamAt_base_eq_starCenter]
  · exact dyadicSeq_pos i

private lemma cut_pair_of_coords {p : List (ℕ × ℕ)} {n : ℕ} {x₁ x₂ : DInfty}
    {r₁ r₂ : ℝ} (hr₁0 : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (hr₂1 : r₂ ≤ 1)
    (h1 : x₁.1 = (beamAt p n).point r₁ ∨
      ∃ i : ℕ, r₁ = dyadicSeq i ∧ x₁.1 ∈ starCone (p ++ [(n, i)]))
    (h2 : x₂.1 = (beamAt p n).point r₂ ∨
      ∃ i : ℕ, r₂ = dyadicSeq i ∧ x₂.1 ∈ starCone (p ++ [(n, i)])) :
    ∃ (c : DInfty) (F₁ F₂ : Set DInfty),
      IsClosed F₁ ∧ IsClosed F₂ ∧ F₁ ∪ F₂ = univ ∧ F₁ ∩ F₂ = {c} ∧
        x₁ ∈ F₁ \ F₂ ∧ x₂ ∈ F₂ \ F₁ := by
  obtain ⟨t, ht_mem, ht_nd⟩ := exists_non_dyadic_in_Ioo hr₁₂
  have ht0 : 0 < t := lt_of_le_of_lt hr₁0 ht_mem.1
  have ht1 : t < 1 := lt_of_lt_of_le ht_mem.2 hr₂1
  let c : DInfty := ⟨(beamAt p n).point t, DUnionSet_subset_DInftySet
    (beamAt_segment_subset_DUnionSet p n ((beamAt p n).point_mem_segment ⟨ht0.le, ht1.le⟩))⟩
  let F₁ : Set DInfty := Subtype.val ⁻¹' belowClosed p n t
  let F₂ : Set DInfty := Subtype.val ⁻¹' aboveClosed p n t
  have hF₁ : IsClosed F₁ := (isClosed_belowClosed p n ht0.le).preimage continuous_subtype_val
  have hF₂ : IsClosed F₂ := (isClosed_aboveClosed p n ht1.le).preimage continuous_subtype_val
  have hcov : F₁ ∪ F₂ = univ := eq_univ_iff_forall.mpr fun y ↦
    DInftySet_subset_belowClosed_union_aboveClosed p n ht_nd y.2
  have hinter : F₁ ∩ F₂ = {c} := by
    ext y
    simp only [F₁, F₂, mem_inter_iff, mem_preimage, mem_singleton_iff, Subtype.ext_iff, c]
    rw [and_comm]
    change y.1 ∈ aboveClosed p n t ∩ belowClosed p n t ↔ y.1 = (beamAt p n).point t
    rw [aboveClosed_inter_belowClosed p n ht0 ht1.le, mem_singleton_iff]
  have hx₁F₁ : x₁ ∈ F₁ := by
    rw [mem_preimage, mem_belowClosed_iff]
    refine Or.inr (mem_belowConePart_iff.mpr ?_)
    rcases h1 with hpt | ⟨i, rfl, hsc⟩
    · exact Or.inl ⟨r₁, ⟨hr₁0, ht_mem.1.le⟩, hpt.symm⟩
    · exact Or.inr ⟨i, ht_mem.1, hsc⟩
  have hx₂F₂ : x₂ ∈ F₂ := by
    rw [mem_preimage, mem_aboveClosed_iff]
    rcases h2 with hpt | ⟨i, rfl, hsc⟩
    · exact Or.inl ⟨r₂, ⟨ht_mem.2.le, hr₂1⟩, hpt.symm⟩
    · exact Or.inr ⟨i, ht_mem.2, hsc⟩
  have hx₁_not_F₂ : x₁ ∉ F₂ := fun hx₁F₂ ↦ by
    have hct : x₁ = c := mem_singleton_iff.mp (by rw [← hinter]; exact ⟨hx₁F₁, hx₁F₂⟩)
    have hpt : x₁.1 = (beamAt p n).point t := congrArg Subtype.val hct
    rcases h1 with heq | ⟨i, _, hsc⟩
    · exact ht_mem.1.ne ((beamAt p n).point_injective (heq.symm.trans hpt))
    · have hmem : x₁.1 ∈ starCone (p ++ [(n, i)]) ∩ (beamAt p n).segment :=
        ⟨hsc, hpt ▸ (beamAt p n).point_mem_segment ⟨ht0.le, ht1.le⟩⟩
      rw [starCone_inter_beamAt_segment_eq_singleton, mem_singleton_iff,
        starCenter_append_singleton, Beam.childCenter_def] at hmem
      exact ht_nd ⟨i, ((beamAt p n).point_injective (hpt.symm.trans hmem)).symm⟩
  have hx₂_not_F₁ : x₂ ∉ F₁ := fun hx₂F₁ ↦ by
    have hct : x₂ = c := mem_singleton_iff.mp (by rw [← hinter]; exact ⟨hx₂F₁, hx₂F₂⟩)
    have hpt : x₂.1 = (beamAt p n).point t := congrArg Subtype.val hct
    rcases h2 with heq | ⟨i, _, hsc⟩
    · exact ht_mem.2.ne' ((beamAt p n).point_injective (heq.symm.trans hpt))
    · have hmem : x₂.1 ∈ starCone (p ++ [(n, i)]) ∩ (beamAt p n).segment :=
        ⟨hsc, hpt ▸ (beamAt p n).point_mem_segment ⟨ht0.le, ht1.le⟩⟩
      rw [starCone_inter_beamAt_segment_eq_singleton, mem_singleton_iff,
        starCenter_append_singleton, Beam.childCenter_def] at hmem
      exact ht_nd ⟨i, ((beamAt p n).point_injective (hpt.symm.trans hmem)).symm⟩
  exact ⟨c, F₁, F₂, hF₁, hF₂, hcov, hinter, ⟨hx₁F₁, hx₁_not_F₂⟩, ⟨hx₂F₂, hx₂_not_F₁⟩⟩

lemma exists_point_separating_pair_DInfty {x₁ x₂ : DInfty} (hne : x₁ ≠ x₂) :
    ∃ (c : DInfty) (F₁ F₂ : Set DInfty),
      IsClosed F₁ ∧ IsClosed F₂ ∧ F₁ ∪ F₂ = univ ∧ F₁ ∩ F₂ = {c} ∧
        x₁ ∈ F₁ \ F₂ ∧ x₂ ∈ F₂ \ F₁ := by
  have hd_pos : 0 < dist x₁.1 x₂.1 := dist_pos.mpr (Subtype.coe_ne_coe.mpr hne)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hd_pos (by norm_num : (1 / 2 : ℝ) < 1)
  let S : Set ℕ :=
    {k : ℕ | ∃ p : List (ℕ × ℕ), p.length = k ∧ x₁.1 ∈ starCone p ∧ x₂.1 ∈ starCone p}
  have h0S : 0 ∈ S := ⟨[], rfl, starCone_nil ▸ DInftySet_subset_closedBall x₁.2,
    starCone_nil ▸ DInftySet_subset_closedBall x₂.2⟩
  have hS_le : ∀ k ∈ S, k ≤ K := by
    rintro k ⟨p, rfl, hx₁p, hx₂p⟩
    by_contra hlt
    rw [not_le] at hlt
    have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hdist : dist x₁.1 x₂.1 ≤ Metric.diam (starCone p) :=
      Metric.dist_le_diam_of_mem (starCone_isCompact p).isBounded hx₁p hx₂p
    have hdiam := starCone_diam_le p hp_ne
    have hpow : (1 / 2 : ℝ) ^ (5 * p.length + coordSum p - 5) ≤ (1 / 2 : ℝ) ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hS_fin : S.Finite := (Set.finite_le_nat K).subset hS_le
  classical
  obtain ⟨k, hkS, hk_max⟩ :=
    hS_fin.toFinset.exists_max_image (fun m : ℕ ↦ m) ⟨0, hS_fin.mem_toFinset.mpr h0S⟩
  obtain ⟨p, hp_len, hx₁p, hx₂p⟩ := hS_fin.mem_toFinset.mp hkS
  have h_not_child : ∀ n i : ℕ,
      ¬ (x₁.1 ∈ starCone (p ++ [(n, i)]) ∧ x₂.1 ∈ starCone (p ++ [(n, i)])) := by
    intro n i hmem
    have hk1 : k + 1 ∈ S := ⟨p ++ [(n, i)], by simp [hp_len], hmem.1, hmem.2⟩
    have hle : k + 1 ≤ k := hk_max (k + 1) (hS_fin.mem_toFinset.mpr hk1)
    omega
  obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp (DInftySet_inter_starCone_subset_iUnion_beamCone p ⟨x₁.2, hx₁p⟩)
  obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp (DInftySet_inter_starCone_subset_iUnion_beamCone p ⟨x₂.2, hx₂p⟩)
  by_cases hx₁_ctr : x₁.1 = starCenter p
  · have hx₂_ne : x₂.1 ≠ starCenter p := fun h ↦ hne (Subtype.ext (hx₁_ctr.trans h.symm))
    obtain ⟨r₂, hr₂, h2⟩ := exists_coord_of_mem_beamCone ⟨x₂.2, hn₂⟩
    have hr₂_pos := coord_pos_of_ne_starCenter hr₂.1 hx₂_ne h2
    have h1 : x₁.1 = (beamAt p n₂).point 0 ∨
        ∃ i : ℕ, (0 : ℝ) = dyadicSeq i ∧ x₁.1 ∈ starCone (p ++ [(n₂, i)]) :=
      Or.inl (by rw [hx₁_ctr, (beamAt p n₂).point_zero, beamAt_base_eq_starCenter])
    exact cut_pair_of_coords le_rfl hr₂_pos hr₂.2 h1 h2
  · by_cases hx₂_ctr : x₂.1 = starCenter p
    · obtain ⟨r₁, hr₁, h1⟩ := exists_coord_of_mem_beamCone ⟨x₁.2, hn₁⟩
      have hr₁_pos := coord_pos_of_ne_starCenter hr₁.1 hx₁_ctr h1
      have h2 : x₂.1 = (beamAt p n₁).point 0 ∨
          ∃ i : ℕ, (0 : ℝ) = dyadicSeq i ∧ x₂.1 ∈ starCone (p ++ [(n₁, i)]) :=
        Or.inl (by rw [hx₂_ctr, (beamAt p n₁).point_zero, beamAt_base_eq_starCenter])
      obtain ⟨c, F₁, F₂, hF₁, hF₂, hcov, hinter, h2s, h1s⟩ :=
        cut_pair_of_coords le_rfl hr₁_pos hr₁.2 h2 h1
      exact ⟨c, F₂, F₁, hF₂, hF₁, by rw [union_comm, hcov], by rw [inter_comm, hinter], h1s, h2s⟩
    · by_cases hn : n₁ = n₂
      · subst hn
        obtain ⟨r₁, hr₁, h1⟩ := exists_coord_of_mem_beamCone ⟨x₁.2, hn₁⟩
        obtain ⟨r₂, hr₂, h2⟩ := exists_coord_of_mem_beamCone ⟨x₂.2, hn₂⟩
        have hr_ne : r₁ ≠ r₂ := by
          rintro rfl
          rcases h1 with heq₁ | ⟨i₁, hi₁, hsc₁⟩ <;> rcases h2 with heq₂ | ⟨i₂, hi₂, hsc₂⟩
          · exact hne (Subtype.ext (heq₁.trans heq₂.symm))
          · have hx₁_sc : x₁.1 ∈ starCone (p ++ [(n₁, i₂)]) := by
              rw [heq₁, hi₂, ← Beam.childCenter_def, ← starCenter_append_singleton]
              exact starCenter_mem_starCone _
            exact h_not_child n₁ i₂ ⟨hx₁_sc, hsc₂⟩
          · have hx₂_sc : x₂.1 ∈ starCone (p ++ [(n₁, i₁)]) := by
              rw [heq₂, hi₁, ← Beam.childCenter_def, ← starCenter_append_singleton]
              exact starCenter_mem_starCone _
            exact h_not_child n₁ i₁ ⟨hsc₁, hx₂_sc⟩
          · have hi_eq : i₁ = i₂ := dyadicSeq_injective (hi₁.symm.trans hi₂)
            exact h_not_child n₁ i₁ ⟨hsc₁, hi_eq ▸ hsc₂⟩
        rcases lt_or_gt_of_ne hr_ne with hlt | hgt
        · exact cut_pair_of_coords hr₁.1 hlt hr₂.2 h1 h2
        · obtain ⟨c, F₁, F₂, hF₁, hF₂, hcov, hinter, h2s, h1s⟩ :=
            cut_pair_of_coords hr₂.1 hgt hr₁.2 h2 h1
          exact ⟨c, F₂, F₁, hF₂, hF₁, by rw [union_comm, hcov],
            by rw [inter_comm, hinter], h1s, h2s⟩
      · obtain ⟨r₁, hr₁, h1⟩ := exists_coord_of_mem_beamCone ⟨x₁.2, hn₁⟩
        have hr₁_pos := coord_pos_of_ne_starCenter hr₁.1 hx₁_ctr h1
        obtain ⟨t, ht_mem, ht_nd⟩ := exists_non_dyadic_in_Ioo hr₁_pos
        have ht0 : 0 < t := ht_mem.1
        have ht1 : t < 1 := ht_mem.2.trans_le hr₁.2
        let c : DInfty := ⟨(beamAt p n₁).point t, DUnionSet_subset_DInftySet
          (beamAt_segment_subset_DUnionSet p n₁
            ((beamAt p n₁).point_mem_segment ⟨ht0.le, ht1.le⟩))⟩
        let F₁ : Set DInfty := Subtype.val ⁻¹' aboveClosed p n₁ t
        let F₂ : Set DInfty := Subtype.val ⁻¹' belowClosed p n₁ t
        have hF₁ : IsClosed F₁ :=
          (isClosed_aboveClosed p n₁ ht1.le).preimage continuous_subtype_val
        have hF₂ : IsClosed F₂ :=
          (isClosed_belowClosed p n₁ ht0.le).preimage continuous_subtype_val
        have hcov : F₁ ∪ F₂ = univ := eq_univ_iff_forall.mpr fun y ↦ by
          rw [mem_union, or_comm]
          exact DInftySet_subset_belowClosed_union_aboveClosed p n₁ ht_nd y.2
        have hinter : F₁ ∩ F₂ = {c} := by
          ext y
          simp only [F₁, F₂, mem_inter_iff, mem_preimage, mem_singleton_iff, Subtype.ext_iff, c]
          change y.1 ∈ aboveClosed p n₁ t ∩ belowClosed p n₁ t ↔ y.1 = (beamAt p n₁).point t
          rw [aboveClosed_inter_belowClosed p n₁ ht0 ht1.le, mem_singleton_iff]
        have hx₁F₁ : x₁ ∈ F₁ := by
          rw [mem_preimage, mem_aboveClosed_iff]
          rcases h1 with hpt | ⟨i, rfl, hsc⟩
          · exact Or.inl ⟨r₁, ⟨ht_mem.2.le, hr₁.2⟩, hpt.symm⟩
          · exact Or.inr ⟨i, ht_mem.2, hsc⟩
        have hx₁_not_F₂ : x₁ ∉ F₂ := fun hx₁F₂ ↦ by
          have hct : x₁ = c := mem_singleton_iff.mp (by rw [← hinter]; exact ⟨hx₁F₁, hx₁F₂⟩)
          have hpt : x₁.1 = (beamAt p n₁).point t := congrArg Subtype.val hct
          rcases h1 with heq | ⟨i, _, hsc⟩
          · exact ht_mem.2.ne' ((beamAt p n₁).point_injective (heq.symm.trans hpt))
          · have hmem : x₁.1 ∈ starCone (p ++ [(n₁, i)]) ∩ (beamAt p n₁).segment :=
              ⟨hsc, hpt ▸ (beamAt p n₁).point_mem_segment ⟨ht0.le, ht1.le⟩⟩
            rw [starCone_inter_beamAt_segment_eq_singleton, mem_singleton_iff,
              starCenter_append_singleton, Beam.childCenter_def] at hmem
            exact ht_nd ⟨i, ((beamAt p n₁).point_injective (hpt.symm.trans hmem)).symm⟩
        have hx₂_not_cone : x₂.1 ∉ (beamAt p n₁).cone := fun hmem ↦
          hx₂_ctr (mem_singleton_iff.mp (beamAt_cone_inter p hn ▸ ⟨hmem, hn₂⟩))
        have hx₂F₂ : x₂ ∈ F₂ := by
          have hsplit : DInftySet =
              closure (DUnionSet ∩ (beamAt p n₁).cone) ∪
                closure (DUnionSet \ (beamAt p n₁).cone) := by
            rw [DInftySet_def, ← closure_union]
            congr 1
            ext w
            simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
            by_cases hw : w ∈ (beamAt p n₁).cone <;> tauto
          have hx₂_split := (Set.ext_iff.mp hsplit x₂.1).mp x₂.2
          rw [mem_union, closure_DUnionSet_inter_beamCone] at hx₂_split
          rcases hx₂_split with h_in | h_out
          · exact absurd h_in.2 hx₂_not_cone
          · rw [mem_preimage, mem_belowClosed_iff]
            exact Or.inl h_out
        have hx₂_not_F₁ : x₂ ∉ F₁ := fun hx₂F₁ ↦ by
          have hct : x₂ = c := mem_singleton_iff.mp (by rw [← hinter]; exact ⟨hx₂F₁, hx₂F₂⟩)
          have hpt : x₂.1 = (beamAt p n₁).point t := congrArg Subtype.val hct
          exact hx₂_not_cone ((beamAt p n₁).segment_subset_cone
            (hpt ▸ (beamAt p n₁).point_mem_segment ⟨ht0.le, ht1.le⟩))
        exact ⟨c, F₁, F₂, hF₁, hF₂, hcov, hinter, ⟨hx₁F₁, hx₁_not_F₂⟩, ⟨hx₂F₂, hx₂_not_F₁⟩⟩

private lemma isConnected_compl_singleton_circle (z : Circle) :
    IsConnected ({z}ᶜ : Set Circle) := by
  have himg : (fun t : ℝ ↦ Circle.exp t * z) '' Set.Ioo (0 : ℝ) (2 * Real.pi) =
      ({z}ᶜ : Set Circle) := by
    ext w
    simp only [mem_image, mem_Ioo, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨t, ⟨ht0, ht2⟩, rfl⟩ h
      have h1 : Circle.exp t = 1 := by
        simpa [mul_assoc] using congrArg (· * z⁻¹) h
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h1
      have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      have hn0 : (0 : ℝ) < (n : ℝ) := by nlinarith
      have hn1 : (n : ℝ) < 1 := by nlinarith
      have hni0 : (0 : ℤ) < n := by exact_mod_cast hn0
      have hni1 : n < (1 : ℤ) := by exact_mod_cast hn1
      omega
    · intro hwz
      exact ⟨Circle.angleDiff z w,
        ⟨Circle.angleDiff_pos (Ne.symm hwz), Circle.angleDiff_lt_two_pi z w⟩,
        Circle.exp_angleDiff_mul⟩
  rw [← himg]
  exact (isConnected_Ioo Real.two_pi_pos).image _
    (Circle.exp.continuous.mul continuous_const).continuousOn

lemma no_isJordanCurve_DInfty (C : Set DInfty) : ¬ TauCeti.IsJordanCurve C := by
  intro hC
  obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hC
  have hne_circ : (1 : Circle) ≠ -1 := fun h ↦ by
    have := congrArg (fun z : Circle ↦ (z : ℂ).re) h
    norm_num at this
  let x₁ : C := e.symm 1
  let x₂ : C := e.symm (-1)
  have hne : x₁.1 ≠ x₂.1 := fun h ↦ hne_circ (e.symm.injective (Subtype.ext h))
  obtain ⟨c, F₁, F₂, hF₁, hF₂, hcov, hinter, ⟨hx₁F₁, hx₁_not_F₂⟩, ⟨hx₂F₂, hx₂_not_F₁⟩⟩ :=
    exists_point_separating_pair_DInfty hne
  have hc_conn : IsConnected (C \ {c}) := by
    by_cases hc : c ∈ C
    · let S : Set C := {⟨c, hc⟩}ᶜ
      have hS_img : e.symm '' ({e ⟨c, hc⟩}ᶜ : Set Circle) = S := by
        ext w
        simp only [S, mem_image, mem_compl_iff, mem_singleton_iff]
        exact ⟨by rintro ⟨u, hu, rfl⟩ h; exact hu (by rw [← h, e.apply_symm_apply]),
          fun hw ↦ ⟨e w, fun h ↦ hw (e.injective h), e.symm_apply_apply w⟩⟩
      have hval_img : (Subtype.val : C → DInfty) '' S = C \ {c} := by
        ext y
        constructor
        · rintro ⟨⟨w, hwC⟩, hw_ne, rfl⟩
          exact ⟨hwC, fun h ↦ hw_ne (Subtype.ext h)⟩
        · rintro ⟨hyC, hy_ne⟩
          exact ⟨⟨y, hyC⟩, fun h ↦ hy_ne (congrArg Subtype.val h), rfl⟩
      rw [← hval_img, ← hS_img]
      exact ((isConnected_compl_singleton_circle (e ⟨c, hc⟩)).image e.symm
        e.symm.continuous.continuousOn).image Subtype.val continuous_subtype_val.continuousOn
    · have h_eq : C \ {c} = C := by
        ext y
        simp only [Set.mem_sdiff, mem_singleton_iff, and_iff_left_iff_imp]
        rintro hy rfl
        exact hc hy
      rw [h_eq]
      exact hC.isConnected
  have hx₁c : x₁.1 ≠ c := fun h ↦ hx₁_not_F₂ (h ▸ (hinter.symm.subset (mem_singleton c)).2)
  have hx₂c : x₂.1 ≠ c := fun h ↦ hx₂_not_F₁ (h ▸ (hinter.symm.subset (mem_singleton c)).1)
  have hsub : C \ {c} ⊆ F₁ᶜ ∪ F₂ᶜ := fun y hy ↦ by
    by_contra hnot
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
    exact hy.2 (mem_singleton_iff.mp (hinter.subset hnot))
  obtain ⟨z, _, hz1, hz2⟩ := hc_conn.isPreconnected F₁ᶜ F₂ᶜ hF₁.isOpen_compl hF₂.isOpen_compl hsub
    ⟨x₂.1, ⟨x₂.2, hx₂c⟩, hx₂_not_F₁⟩ ⟨x₁.1, ⟨x₁.2, hx₁c⟩, hx₁_not_F₂⟩
  have hmem_univ : z ∈ F₁ ∪ F₂ := hcov ▸ mem_univ z
  exact hmem_univ.elim hz1 hz2

theorem isDendrite_DInfty : IsDendrite DInfty :=
  isDendrite_iff.mpr ⟨isPeanoContinuum_DInfty, instNontrivialDInfty, no_isJordanCurve_DInfty⟩

lemma DLevel_subset_DUnionSet (d : ℕ) : DLevel d ⊆ DUnionSet := by
  cases d with
  | zero =>
    rw [DLevel_zero]
    exact singleton_subset_iff.mpr (starCenter_nil ▸ starCenter_mem_DUnionSet [])
  | succ k =>
    rw [DUnionSet_eq_iUnion_DLevel]
    exact subset_iUnion (fun m ↦ DLevel (m + 1)) k

lemma zero_mem_DLevel (d : ℕ) : (0 : Plane) ∈ DLevel d :=
  DLevel_mono (Nat.zero_le d) (by rw [DLevel_zero]; exact mem_singleton 0)

private lemma starCenter_mem_DLevel {d : ℕ} {p : List (ℕ × ℕ)} (hp : p.length = d) :
    starCenter p ∈ DLevel d := by
  cases d with
  | zero =>
    rw [List.length_eq_zero_iff.mp hp, starCenter_nil]
    exact zero_mem_DLevel 0
  | succ k =>
    have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
    let q := p.dropLast
    have hq_len : q.length = k := by
      rw [List.length_dropLast, hp, Nat.add_sub_cancel]
    have hp_eq : p = q ++ [p.getLast hp_ne] := (List.dropLast_append_getLast hp_ne).symm
    rw [mem_DLevel_iff]
    refine Or.inr ⟨q, by omega, ?_⟩
    rw [hp_eq, starCenter_append_singleton]
    exact mem_starSet_iff.mpr ⟨(p.getLast hp_ne).1,
      (beamAt q (p.getLast hp_ne).1).childCenter_mem_segment (p.getLast hp_ne).2⟩

private noncomputable def vecOfNat : ℕ → ℕ → List (ℕ × ℕ)
  | 0, m => [Nat.unpair m]
  | k + 1, m => Nat.unpair (Nat.unpair m).1 :: vecOfNat k (Nat.unpair m).2

private lemma vecOfNat_length (k m : ℕ) : (vecOfNat k m).length = k + 1 := by
  induction k generalizing m with
  | zero => simp [vecOfNat]
  | succ k ih => simp [vecOfNat, ih]

private lemma vecOfNat_surjective (k : ℕ) {p : List (ℕ × ℕ)} (hp : p.length = k + 1) :
    ∃ m : ℕ, vecOfNat k m = p := by
  induction k generalizing p with
  | zero =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hp
    refine ⟨Nat.pair a.1 a.2, ?_⟩
    simp [vecOfNat, Nat.unpair_pair]
  | succ k ih =>
    rcases p with _ | ⟨a, tl⟩
    · simp at hp
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hp
      obtain ⟨m₂, hm₂⟩ := ih hp
      refine ⟨Nat.pair (Nat.pair a.1 a.2) m₂, ?_⟩
      simp [vecOfNat, Nat.unpair_pair, hm₂]

private lemma vecOfNat_injective (k : ℕ) : Function.Injective (vecOfNat k) := by
  induction k with
  | zero =>
    intro m₁ m₂ h
    simp only [vecOfNat, List.cons.injEq, and_true] at h
    rw [← Nat.pair_unpair m₁, ← Nat.pair_unpair m₂, h]
  | succ k ih =>
    intro m₁ m₂ h
    simp only [vecOfNat, List.cons.injEq] at h
    have h1 : (Nat.unpair m₁).1 = (Nat.unpair m₂).1 := by
      rw [← Nat.pair_unpair (Nat.unpair m₁).1, ← Nat.pair_unpair (Nat.unpair m₂).1, h.1]
    have h2 : (Nat.unpair m₁).2 = (Nat.unpair m₂).2 := ih h.2
    rw [← Nat.pair_unpair m₁, ← Nat.pair_unpair m₂, Prod.ext h1 h2]

private lemma finite_list_length_coordSum_lt (l B : ℕ) :
    {p : List (ℕ × ℕ) | p.length = l ∧ coordSum p < B}.Finite := by
  induction l with
  | zero =>
    refine (finite_singleton ([] : List (ℕ × ℕ))).subset fun p hp ↦ ?_
    rw [mem_singleton_iff, ← List.length_eq_zero_iff]
    exact hp.1
  | succ l ih =>
    have hsub : {p : List (ℕ × ℕ) | p.length = l + 1 ∧ coordSum p < B} ⊆
        ⋃ n < B, ⋃ i < B, (fun q : List (ℕ × ℕ) ↦ (n, i) :: q) ''
          {q : List (ℕ × ℕ) | q.length = l ∧ coordSum q < B} := by
      rintro p ⟨hlen, hsum⟩
      cases p with
      | nil => simp at hlen
      | cons a q =>
        rw [List.length_cons, Nat.add_right_cancel_iff] at hlen
        rw [coordSum_cons] at hsum
        exact mem_iUnion₂.mpr ⟨a.1, by omega, mem_iUnion₂.mpr ⟨a.2, by omega,
          ⟨q, ⟨hlen, by omega⟩, by simp⟩⟩⟩
    exact ((Set.finite_lt_nat B).biUnion fun n _ ↦ (Set.finite_lt_nat B).biUnion
      fun i _ ↦ ih.image _).subset hsub

lemma isClosed_DLevel (d : ℕ) : IsClosed (DLevel d) := by
  induction d with
  | zero =>
    rw [DLevel_zero]
    exact isClosed_singleton
  | succ d ih =>
    cases d with
    | zero =>
      rw [DLevel_one]
      exact isClosed_starSet []
    | succ k =>
      have heq : DLevel (k + 2) = DLevel (k + 1) ∪ ⋃ m : ℕ, starSet (vecOfNat k m) := by
        rw [DLevel_succ]
        congr 1
        ext z
        simp only [mem_iUnion, exists_prop]
        exact ⟨fun ⟨p, hp, hzp⟩ ↦ let ⟨m, hm⟩ := vecOfNat_surjective k hp; ⟨m, hm.symm ▸ hzp⟩,
          fun ⟨m, hzm⟩ ↦ ⟨vecOfNat k m, vecOfNat_length k m, hzm⟩⟩
      rw [heq]
      have hcoord : Tendsto (fun m : ℕ ↦ coordSum (vecOfNat k m)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro B
        let S : Set ℕ := {m : ℕ | coordSum (vecOfNat k m) < B}
        have hS_sub : S ⊆
            vecOfNat k ⁻¹' {p : List (ℕ × ℕ) | p.length = k + 1 ∧ coordSum p < B} :=
          fun m hm ↦ ⟨vecOfNat_length k m, hm⟩
        have hS_fin : S.Finite :=
          ((finite_list_length_coordSum_lt (k + 1) B).preimage
            (vecOfNat_injective k).injOn).subset hS_sub
        by_cases hSne : S.Nonempty
        · obtain ⟨M, hM⟩ := hS_fin.bddAbove
          refine ⟨M + 1, fun m hm ↦ ?_⟩
          by_contra hlt
          rw [not_le] at hlt
          have := hM hlt
          omega
        · rw [Set.not_nonempty_iff_eq_empty] at hSne
          refine ⟨0, fun m _ ↦ ?_⟩
          by_contra hlt
          rw [not_le] at hlt
          have : m ∈ S := hlt
          rw [hSne] at this
          exact this
      have hr : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ coordSum (vecOfNat k m)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hcoord
      refine isClosed_union_of_dist_tendsto ih (fun m ↦ isClosed_starSet _) hr fun m z hz ↦ ?_
      refine ⟨starCenter (vecOfNat k m), starCenter_mem_DLevel (vecOfNat_length k m), ?_⟩
      have hp_ne : vecOfNat k m ≠ [] :=
        List.ne_nil_of_length_pos (by rw [vecOfNat_length]; omega)
      have hd := Metric.dist_le_diam_of_mem (starCone_isCompact _).isBounded
        (starSet_subset_starCone _ hz) (starCenter_mem_starCone _)
      have hdiam := starCone_diam_le (vecOfNat k m) hp_ne
      have hlen := vecOfNat_length k m
      have hpow : (1 / 2 : ℝ) ^ (5 * (vecOfNat k m).length + coordSum (vecOfNat k m) - 5) ≤
          (1 / 2 : ℝ) ^ coordSum (vecOfNat k m) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact hd.trans (hdiam.trans hpow)

lemma isCompact_DLevel (d : ℕ) : IsCompact (DLevel d) :=
  isCompact_DInftySet.of_isClosed_subset (isClosed_DLevel d)
    ((DLevel_subset_DUnionSet d).trans DUnionSet_subset_DInftySet)

lemma isConnected_DLevel (d : ℕ) : IsConnected (DLevel d) := by
  induction d with
  | zero =>
    rw [DLevel_zero]
    exact isConnected_singleton
  | succ d ih =>
    rw [DLevel_succ]
    refine ⟨⟨0, Or.inl (zero_mem_DLevel d)⟩, ?_⟩
    have heq : DLevel d ∪ ⋃ (p : List (ℕ × ℕ)), ⋃ (_ : p.length = d), starSet p =
        ⋃ (p : {p : List (ℕ × ℕ) // p.length = d}), (DLevel d ∪ starSet p.1) := by
      ext z
      simp only [mem_union, mem_iUnion, exists_prop, Subtype.exists]
      exact ⟨fun h ↦ h.elim (fun hz ↦ ⟨List.replicate d (0, 0), List.length_replicate, Or.inl hz⟩)
          fun ⟨p, hp, hzp⟩ ↦ ⟨p, hp, Or.inr hzp⟩,
        fun ⟨p, hp, hz⟩ ↦ hz.elim Or.inl fun hzp ↦ Or.inr ⟨p, hp, hzp⟩⟩
    rw [heq]
    refine isPreconnected_iUnion ⟨0, mem_iInter.mpr fun _ ↦ Or.inl (zero_mem_DLevel d)⟩ fun p ↦ ?_
    exact ih.isPreconnected.union'
      ⟨starCenter p.1, starCenter_mem_DLevel p.2, starCenter_mem_starSet p.1⟩
      (isConnected_starSet p.1).isPreconnected

theorem isDendrite_DLevel (d : ℕ) : IsDendrite (DLevel (d + 1)) := by
  let K : Set DInfty := Subtype.val ⁻¹' DLevel (d + 1)
  have hsub : DLevel (d + 1) ⊆ DInftySet :=
    (DLevel_subset_DUnionSet (d + 1)).trans DUnionSet_subset_DInftySet
  have hK_closed : IsClosed K := (isClosed_DLevel (d + 1)).preimage continuous_subtype_val
  have hK_comp : IsCompact K := hK_closed.isCompact
  have himg : (Subtype.val : DInfty → Plane) '' K = DLevel (d + 1) := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hsub]
  have hK_pre : IsPreconnected K := Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    (himg ▸ (isConnected_DLevel (d + 1)).isPreconnected)
  have h0_mem : (0 : Plane) ∈ DLevel (d + 1) := zero_mem_DLevel (d + 1)
  have hK_conn : IsConnected K := ⟨⟨⟨0, zero_mem_DInftySet⟩, h0_mem⟩, hK_pre⟩
  have hK_cont : IsContinuum K := ⟨hK_conn.nonempty, hK_comp, hK_conn⟩
  have h1_mem : vec2 (-1) 0 ∈ DLevel (d + 1) := by
    apply DLevel_mono (Nat.le_add_left 1 d)
    rw [DLevel_one]
    refine mem_starSet_iff.mpr ⟨0, ?_⟩
    rw [beamAt_nil, rootBeam_zero_segment, mem_ofPred_eq]
    simp
  have hK_nt : K.Nontrivial :=
    ⟨⟨0, zero_mem_DInftySet⟩, h0_mem, ⟨vec2 (-1) 0, neg_one_zero_mem_DInftySet⟩, h1_mem, fun h ↦ by
      have h0 := congrArg (fun x : DInfty ↦ (x.1 : Plane) 0) h
      simp at h0⟩
  have hK_den : IsDendrite K := isDendrite_DInfty.of_isContinuum_nontrivial hK_cont hK_nt
  let e : K ≃ₜ DLevel (d + 1) :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, hsub x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.subtype_mk _).subtype_mk _) }
  exact hK_den.of_homeomorph e

theorem DLevel_strict_subset (d : ℕ) : DLevel d ⊂ DLevel (d + 1) := by
  refine ⟨DLevel_mono (Nat.le_succ d), ?_⟩
  let p : List (ℕ × ℕ) := List.replicate d (0, 0)
  have hp_len : p.length = d := List.length_replicate
  let z : Plane := (beamAt p 0).point 1
  have hz_itin : z = evalItin (.fin p 0 ⟨1, zero_lt_one, le_rfl⟩) :=
    (evalItin_fin p 0 ⟨1, zero_lt_one, le_rfl⟩).symm
  have hz_mem : z ∈ DLevel (d + 1) := by
    rw [mem_DLevel_iff]
    exact Or.inr ⟨p, by omega, mem_starSet_iff.mpr ⟨0, (beamAt p 0).point_one_mem_segment⟩⟩
  intro hsub
  have hz_prev : z ∈ DLevel d := hsub hz_mem
  rw [mem_DLevel_iff] at hz_prev
  rcases hz_prev with ⟨rfl, hz0⟩ | ⟨q, hq_len, hzq⟩
  · exact evalItin_injective.ne (by simp : DendriteItin.fin p 0 _ ≠ .origin)
      (hz_itin.symm.trans (hz0.trans evalItin_origin.symm))
  · obtain ⟨m, hseg⟩ := mem_starSet_iff.mp hzq
    obtain ⟨t, ht, htz⟩ := (beamAt q m).mem_segment_iff_exists.mp hseg
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [(beamAt q m).point_zero, beamAt_base_eq_starCenter] at htz
      cases q with
      | nil =>
        rw [starCenter_nil] at htz
        exact evalItin_injective.ne (by simp : DendriteItin.fin p 0 _ ≠ .origin)
          (hz_itin.symm.trans (htz.symm.trans evalItin_origin.symm))
      | cons hd tl =>
        have hne_q : hd :: tl ≠ [] := List.cons_ne_nil hd tl
        let q' := (hd :: tl).dropLast
        let a := (hd :: tl).getLast hne_q
        have hq_eq : hd :: tl = q' ++ [a] := (List.dropLast_append_getLast hne_q).symm
        have htz' : z = evalItin (.fin q' a.1 ⟨dyadicSeq a.2, dyadicSeq_pos a.2,
            (dyadicSeq_lt_one a.2).le⟩) := by
          rw [← htz, hq_eq, starCenter_append_singleton, Beam.childCenter_def, evalItin_fin]
        have heq := evalItin_injective (hz_itin.symm.trans htz')
        simp only [DendriteItin.fin.injEq] at heq
        have hq'_len : q'.length < (hd :: tl).length := by simp [q']
        have hpq' : p.length = q'.length := congrArg List.length heq.1
        omega
    · have htz' : z = evalItin (.fin q m ⟨t, ht0, ht.2⟩) := by
        rw [evalItin_fin]
        exact htz.symm
      have heq := evalItin_injective (hz_itin.symm.trans htz')
      simp only [DendriteItin.fin.injEq] at heq
      have hpq : p.length = q.length := congrArg List.length heq.1
      omega

end DendriteDInftyAndLevels

end Papers.arxiv_2502_02778
