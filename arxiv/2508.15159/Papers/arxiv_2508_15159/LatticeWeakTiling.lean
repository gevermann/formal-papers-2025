module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Ramabadran, Johannes van Vliet,
   "Spectrality of Product Sets with a Perturbed Interval Factor", arXiv:2508.15159,
   https://arxiv.org/abs/2508.15159. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.WeakTiling
public import PaperLib.Analysis.TranslationalTiling.PackingTilingEquiv
public import Papers.arxiv_2508_15159.NearIntervalOverlap

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Perturbation of an Interval Admits Lattice Weak Tiling (Proposition 3.1)

Formalization of Section 3.1 (`Proposition 3.1`) of Ramabadran and van Vliet (2025):

1. Essential supremum and infimum (`essSupSet`, `essInfSet`) and null-normalization
   (`exists_ae_eq_subset_essSup_essInf`) replacing `E ⊆ [0, L]` with a full-measure subset `E'`
   satisfying `sSup E' = essSupSet E'` and `sInf E' = essInfSet E'`.
2. Direct Tonelli convolution identity for `WeaklyTilesComplementRealWith` and vanishing of `μ` on
   `(-1, 1)` via `lemma_2_1`.
3. Inductive ray extraction on `(-∞, 0]` (`weakTiling_left_ray`) and reflection to `[0, ∞)`,
   combined with `thm_KL_a` (`PackingTilingEquiv` / unit-interval rigidity) to prove `prop_3_1`:
   `μ = ∑_{k ∈ ℤ \ {0}} δ_k`, together with `prop_3_1_tiles_int` and `prop_3_1_eq_count`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_15159

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

/-! ### 1. Essential Supremum, Essential Infimum, and Null-Normalization -/

section EssBounds

/-- Essential supremum of a subset `E ⊆ ℝ`: `sInf {t : ℝ | volume (E ∩ Set.Ioi t) = 0}`. -/
def essSupSet (E : Set ℝ) : ℝ := sInf {t : ℝ | volume (E ∩ Set.Ioi t) = 0}

/-- Definitional equality for `essSupSet`. -/
theorem essSupSet_def (E : Set ℝ) :
    essSupSet E = sInf {t : ℝ | volume (E ∩ Set.Ioi t) = 0} := by rfl

/-- Essential infimum of a subset `E ⊆ ℝ`: `sSup {t : ℝ | volume (E ∩ Set.Iio t) = 0}`. -/
def essInfSet (E : Set ℝ) : ℝ := sSup {t : ℝ | volume (E ∩ Set.Iio t) = 0}

/-- Definitional equality for `essInfSet`. -/
theorem essInfSet_def (E : Set ℝ) :
    essInfSet E = sSup {t : ℝ | volume (E ∩ Set.Iio t) = 0} := by rfl

private lemma nonempty_essSupSet_set {E : Set ℝ} {L : ℝ} (hsub : E ⊆ Set.Icc 0 L) :
    {t : ℝ | volume (E ∩ Set.Ioi t) = 0}.Nonempty :=
  ⟨L, by
    have hem : E ∩ Set.Ioi L = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hgt⟩ ↦ not_lt_of_ge (hsub hx).2 hgt
    rw [Set.mem_ofPred_eq, hem, measure_empty]⟩

private lemma bddBelow_essSupSet_set {E : Set ℝ} {L : ℝ} (hsub : E ⊆ Set.Icc 0 L)
    (hvol : volume E = 1) : BddBelow {t : ℝ | volume (E ∩ Set.Ioi t) = 0} := by
  refine ⟨0, fun t ht ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have heq : E ∩ Set.Ioi t = E :=
    Set.inter_eq_left.mpr fun x hx ↦ Set.mem_Ioi.mpr (hlt.trans_le (hsub hx).1)
  rw [Set.mem_ofPred_eq, heq, hvol] at ht; exact one_ne_zero ht

private lemma nonempty_essInfSet_set {E : Set ℝ} {L : ℝ} (hsub : E ⊆ Set.Icc 0 L) :
    {t : ℝ | volume (E ∩ Set.Iio t) = 0}.Nonempty :=
  ⟨0, by
    have hem : E ∩ Set.Iio 0 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hlt⟩ ↦ not_lt_of_ge (hsub hx).1 hlt
    rw [Set.mem_ofPred_eq, hem, measure_empty]⟩

private lemma bddAbove_essInfSet_set {E : Set ℝ} {L : ℝ} (hsub : E ⊆ Set.Icc 0 L)
    (hvol : volume E = 1) : BddAbove {t : ℝ | volume (E ∩ Set.Iio t) = 0} := by
  refine ⟨L, fun t ht ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have heq : E ∩ Set.Iio t = E :=
    Set.inter_eq_left.mpr fun x hx ↦ Set.mem_Iio.mpr ((hsub hx).2.trans_lt hgt)
  rw [Set.mem_ofPred_eq, heq, hvol] at ht; exact one_ne_zero ht

private lemma volume_inter_Ioi_essSupSet {E : Set ℝ} {L : ℝ} (hsub : E ⊆ Set.Icc 0 L) :
    volume (E ∩ Set.Ioi (essSupSet E)) = 0 := by
  let r := essSupSet E
  have hU : E ∩ Set.Ioi r = ⋃ n : ℕ, E ∩ Set.Ioi (r + (n + 1 : ℝ)⁻¹) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_iUnion]
    refine ⟨fun ⟨hx, hrx⟩ ↦ ?_, fun ⟨n, hx, hnx⟩ ↦ ⟨hx, ?_⟩⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hrx)
      rw [one_div] at hn; exact ⟨n, hx, by linarith⟩
    · have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      linarith
  rw [hU]; refine measure_iUnion_null fun n ↦ ?_
  have hlt : r < r + (n + 1 : ℝ)⁻¹ := lt_add_of_pos_right r (by positivity)
  obtain ⟨t, ht, htr⟩ := exists_lt_of_csInf_lt (nonempty_essSupSet_set hsub) hlt
  exact measure_mono_null (Set.inter_subset_inter_right E (Set.Ioi_subset_Ioi htr.le)) ht

private lemma volume_inter_Iio_essInfSet {E : Set ℝ} {L : ℝ} (hsub : E ⊆ Set.Icc 0 L) :
    volume (E ∩ Set.Iio (essInfSet E)) = 0 := by
  let a := essInfSet E
  have hU : E ∩ Set.Iio a = ⋃ n : ℕ, E ∩ Set.Iio (a - (n + 1 : ℝ)⁻¹) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_iUnion]
    refine ⟨fun ⟨hx, hxa⟩ ↦ ?_, fun ⟨n, hx, hnx⟩ ↦ ⟨hx, ?_⟩⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxa)
      rw [one_div] at hn; exact ⟨n, hx, by linarith⟩
    · have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      linarith
  rw [hU]; refine measure_iUnion_null fun n ↦ ?_
  have hlt : a - (n + 1 : ℝ)⁻¹ < a := sub_lt_self a (by positivity)
  obtain ⟨t, ht, hta⟩ := exists_lt_of_lt_csSup (nonempty_essInfSet_set hsub) hlt
  exact measure_mono_null (Set.inter_subset_inter_right E (Set.Iio_subset_Iio hta.le)) ht

private lemma volume_inter_Ioi_pos_of_lt_essSupSet {E : Set ℝ} {L u : ℝ}
    (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1) (hu : u < essSupSet E) :
    0 < volume (E ∩ Set.Ioi u) := by
  by_contra hle
  have h0 : volume (E ∩ Set.Ioi u) = 0 := le_zero_iff.mp (not_lt.mp hle)
  have hle' : essSupSet E ≤ u := by
    rw [essSupSet_def]; exact csInf_le (bddBelow_essSupSet_set hsub hvol) h0
  linarith

private lemma volume_inter_Iio_pos_of_essInfSet_lt {E : Set ℝ} {L u : ℝ}
    (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1) (hu : essInfSet E < u) :
    0 < volume (E ∩ Set.Iio u) := by
  by_contra hle
  have h0 : volume (E ∩ Set.Iio u) = 0 := le_zero_iff.mp (not_lt.mp hle)
  have hle' : u ≤ essInfSet E := by
    rw [essInfSet_def]; exact le_csSup (bddAbove_essInfSet_set hsub hvol) h0
  linarith

/-- Null-normalization lemma: any measurable set `E ⊆ [0, L]` of Lebesgue measure `1` contains a
full-measure measurable subset `E' ⊆ E` satisfying `sSup E' = essSupSet E'` and
`sInf E' = essInfSet E'`. -/
theorem exists_ae_eq_subset_essSup_essInf {E : Set ℝ} {L : ℝ}
    (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1) :
    ∃ E' : Set ℝ, MeasurableSet E' ∧ E' ⊆ E ∧ E' ⊆ Set.Icc 0 L ∧ E' =ᵐ[volume] E ∧
      volume E' = 1 ∧ sSup E' = essSupSet E' ∧ sInf E' = essInfSet E' := by
  let a : ℝ := essInfSet E
  let r : ℝ := essSupSet E
  let E' : Set ℝ := E ∩ Set.Icc a r
  have hmeas' : MeasurableSet E' := hmeas.inter measurableSet_Icc
  have hsubE : E' ⊆ E := Set.inter_subset_left
  have hsubL : E' ⊆ Set.Icc 0 L := hsubE.trans hsub
  have hae : E' =ᵐ[volume] E := by
    rw [ae_eq_set]
    have hdiff : E \ E' ⊆ (E ∩ Set.Iio a) ∪ (E ∩ Set.Ioi r) := fun x ⟨hxE, hxnot⟩ ↦
      (lt_or_ge x a).elim (fun h ↦ Or.inl ⟨hxE, h⟩) fun hxa ↦
        (lt_or_ge r x).elim (fun h ↦ Or.inr ⟨hxE, h⟩) fun hxr ↦
          False.elim (hxnot ⟨hxE, hxa, hxr⟩)
    refine ⟨by simp [Set.sdiff_eq_empty.mpr hsubE], measure_mono_null hdiff
      (measure_union_null (volume_inter_Iio_essInfSet hsub) (volume_inter_Ioi_essSupSet hsub))⟩
  have hvol' : volume E' = 1 := (measure_congr hae).trans hvol
  have hvol_inter : ∀ U : Set ℝ, volume (E' ∩ U) = volume (E ∩ U) := fun U ↦ by
    refine measure_congr (ae_eq_set.mpr ⟨measure_mono_null ?_ (ae_eq_set.mp hae).1,
      measure_mono_null ?_ (ae_eq_set.mp hae).2⟩)
    · exact fun x hx ↦ ⟨hx.1.1, fun h ↦ hx.2 ⟨h, hx.1.2⟩⟩
    · exact fun x hx ↦ ⟨hx.1.1, fun h ↦ hx.2 ⟨h, hx.1.2⟩⟩
  have hess_sup : essSupSet E' = r := congrArg sInf (Set.ext fun t ↦ by simp [hvol_inter])
  have hess_inf : essInfSet E' = a := congrArg sSup (Set.ext fun t ↦ by simp [hvol_inter])
  have hne' : E'.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ zero_ne_one (by rwa [h, measure_empty] at hvol')
  have hbddA : BddAbove E' := bddAbove_Icc.mono Set.inter_subset_right
  have hbddB : BddBelow E' := bddBelow_Icc.mono Set.inter_subset_right
  have hsup' : sSup E' = essSupSet E' := by
    rw [hess_sup]; refine le_antisymm (csSup_le hne' fun x hx ↦ hx.2.2) ?_
    by_contra hlt; push Not at hlt
    have hpos := volume_inter_Ioi_pos_of_lt_essSupSet hsubL hvol' (hess_sup ▸ hlt)
    obtain ⟨x, hxE', hxx⟩ : (E' ∩ Set.Ioi (sSup E')).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hpos
    linarith [le_csSup hbddA hxE', Set.mem_Ioi.mp hxx]
  have hinf' : sInf E' = essInfSet E' := by
    rw [hess_inf]; refine le_antisymm ?_ (le_csInf hne' fun x hx ↦ hx.2.1)
    by_contra hlt; push Not at hlt
    have hpos := volume_inter_Iio_pos_of_essInfSet_lt hsubL hvol' (hess_inf ▸ hlt)
    obtain ⟨x, hxE', hxx⟩ : (E' ∩ Set.Iio (sInf E')).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hpos
    linarith [csInf_le hbddB hxE', Set.mem_Iio.mp hxx]
  exact ⟨E', hmeas', hsubE, hsubL, hae, hvol', hsup', hinf'⟩

end EssBounds

/-! ### 2. Direct Tonelli Convolution Identity and Vanishing on `(-1, 1)` -/

section TonelliConvolution

private lemma lintegral_volume_inter_sub_eq
    {E J : Set ℝ} {L a b x : ℝ} {μ : Measure ℝ}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Icc 0 L)
    (hwt : WeaklyTilesComplementRealWith E μ)
    (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Set.Icc a b) :
    ∫⁻ y, volume {u | u ∈ E ∧ u - (x - y) ∈ J} ∂μ = volume ((x +ᵥ J) ∩ Eᶜ) := by
  let K : Set ℝ := Set.Icc (x + a - L) (x + b)
  have hK_mem : ∀ {u y : ℝ}, u ∈ E → u - (x - y) ∈ J → y ∈ K := fun hu huJ ↦
    ⟨by linarith [(hE_sub hu).2, (hJ_sub huJ).1], by linarith [(hE_sub hu).1, (hJ_sub huJ).2]⟩
  have hv_K_mem : ∀ {v y : ℝ}, v ∈ x +ᵥ J → v - y ∈ E → y ∈ K := fun {v y} hv hvy ↦ by
    have hvJ : v - x ∈ J := by
      simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hv
    exact ⟨by linarith [(hJ_sub hvJ).1, (hE_sub hvy).2],
      by linarith [(hJ_sub hvJ).2, (hE_sub hvy).1]⟩
  have hzero_out : ∀ y ∉ K, volume {u | u ∈ E ∧ u - (x - y) ∈ J} = 0 := fun y hy ↦ by
    have hem : {u | u ∈ E ∧ u - (x - y) ∈ J} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun u ⟨hu1, hu2⟩ ↦ hy (hK_mem hu1 hu2)
    rw [hem, measure_empty]
  let ν₁ : Measure ℝ := volume.restrict (x +ᵥ J)
  let ν₂ : Measure ℝ := μ.restrict K
  have hν₁_fin : IsFiniteMeasure ν₁ := ⟨by
    rw [Measure.restrict_apply_univ]
    have hsub1 : x +ᵥ J ⊆ Set.Icc (x + a) (x + b) := by
      rintro v ⟨w, hw, rfl⟩; dsimp only; rw [vadd_eq_add]
      exact ⟨by linarith [(hJ_sub hw).1], by linarith [(hJ_sub hw).2]⟩
    exact (measure_mono hsub1).trans_lt isCompact_Icc.measure_lt_top⟩
  have hν₂_fin : IsFiniteMeasure ν₂ := ⟨by
    have := hwt.isFiniteMeasureOnCompacts
    rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  let S : Set (ℝ × ℝ) := {p | p.1 - p.2 ∈ E}
  have hS : MeasurableSet S := hE_meas.preimage (measurable_fst.sub measurable_snd)
  have hswap := lintegral_lintegral_swap
    (f := fun y v ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (v, y))
    ((measurable_const.indicator hS).comp measurable_swap).aemeasurable (μ := ν₂) (ν := ν₁)
  have hlhs : (∫⁻ y, ∫⁻ v, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (v, y) ∂ν₁ ∂ν₂) =
      ∫⁻ y, volume {u | u ∈ E ∧ u - (x - y) ∈ J} ∂μ := by
    have hinner : ∀ y : ℝ, (∫⁻ v, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (v, y) ∂ν₁) =
        volume {u | u ∈ E ∧ u - (x - y) ∈ J} := fun y ↦ by
      have hm : MeasurableSet {v | v - y ∈ E} :=
        hE_meas.preimage (measurable_id.sub measurable_const)
      rw [show (fun v ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (v, y)) =
          {v | v - y ∈ E}.indicator (fun _ ↦ 1) from rfl,
        lintegral_indicator hm, setLIntegral_one, Measure.restrict_apply hm]
      have hset : (-y) +ᵥ ({v | v - y ∈ E} ∩ (x +ᵥ J)) = {u | u ∈ E ∧ u - (x - y) ∈ J} := by
        ext u; simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg,
          Set.mem_inter_iff, Set.mem_ofPred_eq, neg_add_eq_sub]
        exact ⟨fun ⟨huE, huJ⟩ ↦ ⟨by simpa using huE, by convert huJ using 1; ring⟩,
          fun ⟨huE, huJ⟩ ↦ ⟨by simpa using huE, by convert huJ using 1; ring⟩⟩
      rw [← hset, measure_vadd]
    simp_rw [hinner]
    change (∫⁻ y in K, volume {u | u ∈ E ∧ u - (x - y) ∈ J} ∂μ) = _
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hzero_out y hy]
  have hrhs : (∫⁻ v, ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (v, y) ∂ν₂ ∂ν₁) =
      volume ((x +ᵥ J) ∩ Eᶜ) := by
    have hae : ∀ᵐ v ∂ν₁, (∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (v, y) ∂ν₂) =
        Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) v := by
      filter_upwards [ae_restrict_mem (hJ_meas.const_vadd x),
        ae_restrict_of_ae hwt.ae_measure_eq] with v hvJ hμv
      have hm : MeasurableSet {y | v - y ∈ E} :=
        hE_meas.preimage (measurable_const.sub measurable_id)
      rw [show (fun y ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (v, y)) =
          {y | v - y ∈ E}.indicator (fun _ ↦ 1) from rfl,
        lintegral_indicator hm, setLIntegral_one, Measure.restrict_apply hm]
      have hinter : {y | v - y ∈ E} ∩ K = {y | v - y ∈ E} :=
        Set.inter_eq_self_of_subset_left fun y hy ↦ hv_K_mem hvJ hy
      rw [hinter, hμv]
    rw [lintegral_congr_ae hae]
    change (∫⁻ v in x +ᵥ J, Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) v ∂volume) = _
    rw [← lintegral_indicator (hJ_meas.const_vadd x)]
    have hind : (x +ᵥ J).indicator (Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞))) =
        ((x +ᵥ J) ∩ Eᶜ).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext v; by_cases hv1 : v ∈ x +ᵥ J <;> by_cases hv2 : v ∈ Eᶜ <;> simp [hv1, hv2]
    rw [hind, lintegral_indicator ((hJ_meas.const_vadd x).inter hE_meas.compl), setLIntegral_one]
  exact hlhs.symm.trans (hswap.trans hrhs)

private lemma ae_volume_inter_add_eq_zero_of_volume_inter_compl_eq_zero
    {E J : Set ℝ} {L a b : ℝ} {μ : Measure ℝ}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Icc 0 L)
    (hwt : WeaklyTilesComplementRealWith E μ)
    (hJ_meas : MeasurableSet J) (hJ_sub : J ⊆ Set.Icc a b)
    (hJ_zero : volume (J ∩ Eᶜ) = 0) :
    μ {y | 0 < volume {u | u ∈ E ∧ u + y ∈ J}} = 0 := by
  have hton := lintegral_volume_inter_sub_eq hE_meas hE_sub hwt hJ_meas hJ_sub (x := 0)
  simp only [zero_sub, sub_neg_eq_add, zero_vadd] at hton
  rw [hJ_zero] at hton
  let νE : Measure ℝ := volume.restrict E
  have hνE_fin : IsFiniteMeasure νE := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hE_sub).trans_lt isCompact_Icc.measure_lt_top⟩
  let P : Set (ℝ × ℝ) := {p | p.2 + p.1 ∈ J}
  have hP : MeasurableSet P := hJ_meas.preimage (measurable_snd.add measurable_fst)
  have hmeas_y : Measurable fun y : ℝ ↦ volume {u | u ∈ E ∧ u + y ∈ J} := by
    have heq : (fun y : ℝ ↦ volume {u | u ∈ E ∧ u + y ∈ J}) =
        fun y ↦ νE {u | (y, u) ∈ P} := funext fun y ↦ by
      have hm : MeasurableSet {u | u + y ∈ J} := hJ_meas.preimage (measurable_id.add_const y)
      change _ = νE {u | u + y ∈ J}
      rw [Measure.restrict_apply hm]
      congr 1; ext u; simp [and_comm]
    rw [heq]
    exact measurable_measure_prodMk_left hP
  have hzero : ∀ᵐ y ∂μ, volume {u | u ∈ E ∧ u + y ∈ J} = 0 :=
    (lintegral_eq_zero_iff' hmeas_y.aemeasurable).mp hton
  rw [ae_iff] at hzero
  convert hzero using 2
  ext y; simp [pos_iff_ne_zero]

private lemma measure_Ioo_neg_one_one_eq_zero
    {E : Set ℝ} {L ε : ℝ} {μ : Measure ℝ}
    (hL : L = 3 / 2 - ε) (hε : 0 < ε)
    (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1)
    (hwt : WeaklyTilesComplementRealWith E μ) :
    μ (Set.Ioo (-1) 1) = 0 := by
  have hnull := ae_volume_inter_add_eq_zero_of_volume_inter_compl_eq_zero
    hmeas hsub hwt hmeas hsub (by simp)
  refine measure_mono_null (fun y hy ↦ ?_) hnull
  rw [Set.mem_ofPred_eq]
  rcases le_or_gt 0 y with hy0 | hy0
  · have hpos := lemma_2_1 hL hε hmeas hsub hvol hy0 hy.2
    have hset : {u | u ∈ E ∧ u + y ∈ E} = (-y) +ᵥ (E ∩ (y +ᵥ E)) := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg,
        Set.mem_inter_iff, neg_add_eq_sub]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [add_comm] at h2, by convert h1 using 1; ring⟩,
        fun ⟨h2, h1⟩ ↦ ⟨by convert h1 using 1; ring, by rwa [add_comm]⟩⟩
    rwa [hset, measure_vadd]
  · have hpos := lemma_2_1 hL hε hmeas hsub hvol (neg_nonneg.mpr hy0.le) (neg_lt.mpr hy.1)
    have hset : {u | u ∈ E ∧ u + y ∈ E} = E ∩ ((-y) +ᵥ E) := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem,
        vadd_eq_add, neg_neg]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by rwa [add_comm] at h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, by rwa [add_comm]⟩⟩
    rwa [hset]

end TonelliConvolution

/-! ### 3. Left Ray Induction (`weakTiling_left_ray`) -/

section LeftRay

private lemma nonempty_of_volume_eq_one {E : Set ℝ} (hvol : volume E = 1) : E.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ zero_ne_one (by rwa [h, measure_empty] at hvol)

private lemma subset_Icc_sInf_sSup {E : Set ℝ} {L : ℝ} (hsub : E ⊆ Set.Icc 0 L)
    (hvol : volume E = 1) :
    E.Nonempty ∧ BddAbove E ∧ BddBelow E ∧ 0 ≤ sInf E ∧ sSup E ≤ L ∧ 1 ≤ sSup E ∧
      E ⊆ Set.Icc 0 (sSup E) := by
  have hne := nonempty_of_volume_eq_one hvol
  have hba : BddAbove E := bddAbove_Icc.mono hsub
  have hbb : BddBelow E := bddBelow_Icc.mono hsub
  have h0inf : 0 ≤ sInf E := le_csInf hne fun x hx ↦ (hsub hx).1
  have hsupL : sSup E ≤ L := csSup_le hne fun x hx ↦ (hsub hx).2
  have hsub_r : E ⊆ Set.Icc 0 (sSup E) := fun x hx ↦ ⟨(hsub hx).1, le_csSup hba hx⟩
  have h1sup : 1 ≤ sSup E := by
    by_contra hlt; push Not at hlt
    have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (sSup E) := by
      calc (1 : ℝ≥0∞) = volume E := hvol.symm
        _ ≤ volume (Set.Icc 0 (sSup E)) := measure_mono hsub_r
        _ = ENNReal.ofReal (sSup E) := by rw [Real.volume_Icc, sub_zero]
    exact not_lt_of_ge hle (ENNReal.ofReal_lt_one.mpr hlt)
  exact ⟨hne, hba, hbb, h0inf, hsupL, h1sup, hsub_r⟩

private lemma volume_inter_Ioo_pos_of_lt_sSup {E : Set ℝ} {L u : ℝ}
    (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1) (hsup : sSup E = essSupSet E)
    (hu : u < sSup E) : 0 < volume (E ∩ Set.Ioo u (sSup E)) := by
  have hsub_r := (subset_Icc_sInf_sSup hsub hvol).2.2.2.2.2.2
  have hpos := volume_inter_Ioi_pos_of_lt_essSupSet hsub hvol (hsup ▸ hu)
  have hcov : E ∩ Set.Ioi u ⊆ (E ∩ Set.Ioo u (sSup E)) ∪ {sSup E} := fun x ⟨hxE, hux⟩ ↦
    (lt_or_eq_of_le (hsub_r hxE).2).elim (fun h ↦ Or.inl ⟨hxE, hux, h⟩) (fun h ↦ Or.inr h)
  by_contra hle
  exact hpos.ne' (measure_mono_null hcov
    (measure_union_null (le_zero_iff.mp (not_lt.mp hle)) Real.volume_singleton))

private def leftThreshold (E : Set ℝ) : ℝ :=
  sInf {s ∈ Set.Icc 0 (sSup E - 1) | volume (Eᶜ ∩ Set.Ioo s (sSup E - 1)) = 0}

private lemma leftThreshold_mem_Icc {E : Set ℝ} {L : ℝ}
    (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1) :
    0 ≤ leftThreshold E ∧ leftThreshold E ≤ sSup E - 1 := by
  have h1r := (subset_Icc_sInf_sSup hsub hvol).2.2.2.2.2.1
  let T := {s ∈ Set.Icc 0 (sSup E - 1) | volume (Eᶜ ∩ Set.Ioo s (sSup E - 1)) = 0}
  have hr1_mem : sSup E - 1 ∈ T := ⟨⟨sub_nonneg.mpr h1r, le_rfl⟩, by simp⟩
  exact ⟨le_csInf ⟨sSup E - 1, hr1_mem⟩ fun s hs ↦ hs.1.1,
    csInf_le ⟨0, fun s hs ↦ hs.1.1⟩ hr1_mem⟩

private lemma volume_compl_inter_Ioo_leftThreshold {E : Set ℝ} {L : ℝ}
    (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1) :
    volume (Eᶜ ∩ Set.Ioo (leftThreshold E) (sSup E - 1)) = 0 := by
  let t := leftThreshold E
  let r := sSup E
  let T := {s ∈ Set.Icc 0 (r - 1) | volume (Eᶜ ∩ Set.Ioo s (r - 1)) = 0}
  have ht_le := (leftThreshold_mem_Icc hsub hvol).2
  rcases eq_or_lt_of_le ht_le with hteq | htlt
  · rw [hteq]; simp
  · have hU : Eᶜ ∩ Set.Ioo t (r - 1) =
        ⋃ n : ℕ, Eᶜ ∩ Set.Ioo (t + (r - 1 - t) / (n + 2 : ℝ)) (r - 1) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_iUnion]
      refine ⟨fun ⟨hx, htx, hxr⟩ ↦ ?_, fun ⟨n, hx, hnx, hxr⟩ ↦ ⟨hx, ?_, hxr⟩⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr htx) (sub_pos.mpr htlt))
        refine ⟨n + 1, hx, ?_, hxr⟩
        have h12 : (1 : ℝ) / ((n + 1 : ℕ) + 2 : ℝ) ≤ 1 / (n + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
        have hlt' := h12.trans_lt hn
        rw [lt_div_iff₀ (sub_pos.mpr htlt)] at hlt'
        linarith [show (r - 1 - t) / ((n + 1 : ℕ) + 2 : ℝ) =
          1 / ((n + 1 : ℕ) + 2 : ℝ) * (r - 1 - t) by ring]
      · have hpos : (0 : ℝ) < (r - 1 - t) / (n + 2 : ℝ) :=
          div_pos (sub_pos.mpr htlt) (by positivity)
        linarith
    rw [hU]
    refine measure_iUnion_null fun n ↦ ?_
    have hlt_n : t < t + (r - 1 - t) / (n + 2 : ℝ) :=
      lt_add_of_pos_right t (div_pos (sub_pos.mpr htlt) (by positivity))
    have h1r := (subset_Icc_sInf_sSup hsub hvol).2.2.2.2.2.1
    have hr1_mem : r - 1 ∈ T := ⟨⟨sub_nonneg.mpr h1r, le_rfl⟩, by simp⟩
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt ⟨r - 1, hr1_mem⟩ hlt_n
    exact measure_mono_null (Set.inter_subset_inter_right Eᶜ (Set.Ioo_subset_Ioo_left hst.le)) hs.2

private lemma volume_compl_inter_Ioo_lt_leftThreshold {E : Set ℝ} {L δ : ℝ}
    (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1) (hδ : 0 < δ) :
    0 < volume (Eᶜ ∩ Set.Ioo (leftThreshold E - δ) (leftThreshold E)) := by
  let t := leftThreshold E
  let r := sSup E
  have ht_bounds := leftThreshold_mem_Icc hsub hvol
  rcases eq_or_lt_of_le ht_bounds.1 with ht0 | ht_pos
  · have hsub_I : Set.Ioo (t - δ) t ⊆ Eᶜ ∩ Set.Ioo (t - δ) t := fun x hx ↦ ⟨fun hxE ↦ by
      linarith [(hsub hxE).1, hx.2, ht0], hx⟩
    have hpos : 0 < volume (Set.Ioo (t - δ) t) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hpos.trans_le (measure_mono hsub_I)
  · let t' := max 0 (t - δ)
    have ht'_lt : t' < t := max_lt ht_pos (sub_lt_self t hδ)
    let T := {s ∈ Set.Icc 0 (r - 1) | volume (Eᶜ ∩ Set.Ioo s (r - 1)) = 0}
    have hbb : BddBelow T := ⟨0, fun _ hs ↦ hs.1.1⟩
    have ht'_not : t' ∉ T := fun h ↦ by
      have hle : leftThreshold E ≤ t' := csInf_le hbb h
      linarith [ht'_lt]
    have hpos_big : 0 < volume (Eᶜ ∩ Set.Ioo t' (r - 1)) := by
      by_contra hle
      exact ht'_not ⟨⟨le_max_left 0 (t - δ), ht'_lt.le.trans ht_bounds.2⟩,
        le_zero_iff.mp (not_lt.mp hle)⟩
    have hcov : Eᶜ ∩ Set.Ioo t' (r - 1) ⊆
        (Eᶜ ∩ Set.Ioo (t - δ) t) ∪ ({t} ∪ (Eᶜ ∩ Set.Ioo t (r - 1))) := fun x ⟨hx, h1, h2⟩ ↦ by
      by_cases hxt : x < t
      · exact Or.inl ⟨hx, (le_max_right 0 (t - δ)).trans_lt h1, hxt⟩
      · rcases eq_or_lt_of_le (not_lt.mp hxt) with rfl | htx
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hx, htx, h2⟩)
    by_contra hle
    have h0 : volume (Eᶜ ∩ Set.Ioo (t - δ) t) = 0 := le_zero_iff.mp (not_lt.mp hle)
    have htail := volume_compl_inter_Ioo_leftThreshold hsub hvol
    exact hpos_big.ne' (measure_mono_null hcov
      (measure_union_null h0 (measure_union_null Real.volume_singleton htail)))

private lemma weakTiling_Ioo_leftThreshold_sub_sSup_one
    {E : Set ℝ} {L ε : ℝ} {ν : Measure ℝ}
    (hL : L = 3 / 2 - ε) (hε : 0 < ε)
    (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1)
    (hsup : sSup E = essSupSet E) (hν : WeaklyTilesComplementRealWith E ν) :
    ν (Set.Ioo (leftThreshold E - sSup E) 1) = 0 := by
  have hB := measure_Ioo_neg_one_one_eq_zero hL hε hmeas hsub hvol hν
  let t := leftThreshold E
  let r := sSup E
  have ht_bounds := leftThreshold_mem_Icc hsub hvol
  have hr_L := (subset_Icc_sInf_sSup hsub hvol).2.2.2.2.1
  rcases eq_or_lt_of_le ht_bounds.2 with ht_eq | ht_lt
  · have htr : t - r = -1 := by linarith
    simpa [t, r, htr] using hB
  · have hJ_sub : Set.Ioo t (r - 1) ⊆ Set.Icc 0 L := fun x ⟨h1, h2⟩ ↦
      ⟨ht_bounds.1.trans h1.le, by linarith [h2, hr_L]⟩
    have hnull_J := ae_volume_inter_add_eq_zero_of_volume_inter_compl_eq_zero
      hmeas hsub hν measurableSet_Ioo hJ_sub (by
        rw [Set.inter_comm]; exact volume_compl_inter_Ioo_leftThreshold hsub hvol)
    have hleft : ν (Set.Ioo (t - r) (-1)) = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_) hnull_J
      rw [Set.mem_ofPred_eq]
      have hpos := volume_inter_Ioo_pos_of_lt_sSup hsub hvol hsup (by linarith [hy.1] : t - y < r)
      have hsub_u : E ∩ Set.Ioo (t - y) r ⊆ {u | u ∈ E ∧ u + y ∈ Set.Ioo t (r - 1)} :=
        fun u ⟨huE, h1, h2⟩ ↦ ⟨huE, by linarith, by linarith [hy.2]⟩
      exact hpos.trans_le (measure_mono hsub_u)
    have hmid : ν {-1} = 0 := by
      let S₁ : Set ℝ := {x ∈ Set.Ioo t (r - 1) | x + 1 ∈ E}
      have hpos_S₁ : 0 < volume S₁ := by
        have hpos := volume_inter_Ioo_pos_of_lt_sSup hsub hvol hsup (by linarith : t + 1 < r)
        have hshift : (-1 : ℝ) +ᵥ (E ∩ Set.Ioo (t + 1) r) = S₁ := by
          ext x
          simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg, Set.mem_inter_iff,
            Set.mem_Ioo, S₁, Set.mem_ofPred_eq]
          exact ⟨fun ⟨hxE, h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, by convert hxE using 1; ring⟩,
            fun ⟨⟨h1, h2⟩, hxE⟩ ↦ ⟨by convert hxE using 1; ring, by linarith, by linarith⟩⟩
        rwa [← hshift, measure_vadd]
      let N₁ : Set ℝ := Eᶜ ∩ Set.Ioo t (r - 1)
      let N₂ : Set ℝ := {x | ν {y | x - y ∈ E} ≠ Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x}
      have hN₁ : volume N₁ = 0 := volume_compl_inter_Ioo_leftThreshold hsub hvol
      have hN₂ : volume N₂ = 0 := ae_iff.mp hν.ae_measure_eq
      have hne : (S₁ \ (N₁ ∪ N₂)).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hem ↦
        hpos_S₁.ne' (measure_mono_null (Set.sdiff_eq_empty.mp hem) (measure_union_null hN₁ hN₂))
      obtain ⟨x, ⟨hxI, hx1E⟩, hxnot⟩ := hne
      have hxE : x ∈ E := by_contra fun hxEc ↦ hxnot (Or.inl ⟨hxEc, hxI⟩)
      have hνx : ν {y | x - y ∈ E} = Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
        by_contra hne_x; exact hxnot (Or.inr hne_x)
      have h0 : ν {y | x - y ∈ E} = 0 := by simpa [hxE] using hνx
      have hmem : (-1 : ℝ) ∈ {y | x - y ∈ E} := by simpa [sub_neg_eq_add] using hx1E
      exact le_zero_iff.mp ((measure_mono (Set.singleton_subset_iff.mpr hmem)).trans_eq h0)
    have hcov : Set.Ioo (t - r) 1 ⊆ Set.Ioo (t - r) (-1) ∪ ({-1} ∪ Set.Ioo (-1) 1) :=
      fun y hy ↦ (lt_trichotomy y (-1)).elim (fun h ↦ Or.inl ⟨hy.1, h⟩) fun h ↦
        h.elim (fun h ↦ Or.inr (Or.inl h)) (fun h' ↦ Or.inr (Or.inr ⟨h', hy.2⟩))
    exact measure_mono_null hcov (measure_union_null hleft (measure_union_null hmid hB))

private lemma weakTiling_singleton_leftThreshold_sub_sSup
    {E : Set ℝ} {L ε : ℝ} {ν : Measure ℝ}
    (hL : L = 3 / 2 - ε) (hε : 0 < ε)
    (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1)
    (hsup : sSup E = essSupSet E) (hν : WeaklyTilesComplementRealWith E ν) :
    ν {leftThreshold E - sSup E} = 1 := by
  let t := leftThreshold E
  let r := sSup E
  have ht_bounds := leftThreshold_mem_Icc hsub hvol
  have hr_L := (subset_Icc_sInf_sSup hsub hvol).2.2.2.2.1
  have hsub_r := (subset_Icc_sInf_sSup hsub hvol).2.2.2.2.2.2
  have ht1 : t < 1 := by linarith [ht_bounds.2, hr_L, hL, hε]
  have hIoo_0 : ν (Set.Ioo (t - r) t) = 0 :=
    measure_mono_null (Set.Ioo_subset_Ioo_right ht1.le)
      (weakTiling_Ioo_leftThreshold_sub_sSup_one hL hε hmeas hsub hvol hsup hν)
  let N : Set ℝ := {x | ν {y | x - y ∈ E} ≠ Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x}
  have hN : volume N = 0 := ae_iff.mp hν.ae_measure_eq
  have hge1 : 1 ≤ ν {t - r} := by
    let B : ℕ → Set ℝ := fun n ↦ Set.Icc (t - r - (n + 1 : ℝ)⁻¹) (t - r)
    have hB_ge : ∀ n : ℕ, 1 ≤ ν (B n) := fun n ↦ by
      have hpos := volume_compl_inter_Ioo_lt_leftThreshold hsub hvol
        (by positivity : 0 < (n + 1 : ℝ)⁻¹)
      have hne : ((Eᶜ ∩ Set.Ioo (t - (n + 1 : ℝ)⁻¹) t) \ N).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun hem ↦
          hpos.ne' (measure_mono_null (Set.sdiff_eq_empty.mp hem) hN)
      obtain ⟨y, ⟨hyEc, hy1, hy2⟩, hyN⟩ := hne
      have hνy : ν {w | y - w ∈ E} = 1 := by simpa [hyEc] using not_not.mp hyN
      have hcov : {w | y - w ∈ E} ⊆ B n ∪ Set.Ioo (t - r) t := fun w hw ↦ by
        have hwb := hsub_r hw
        by_cases hle : w ≤ t - r
        · exact Or.inl ⟨by linarith [hwb.2, hy1], hle⟩
        · exact Or.inr ⟨not_le.mp hle, by linarith [hwb.1, hy2]⟩
      calc (1 : ℝ≥0∞) = ν {w | y - w ∈ E} := hνy.symm
        _ ≤ ν (B n ∪ Set.Ioo (t - r) t) := measure_mono hcov
        _ ≤ ν (B n) + ν (Set.Ioo (t - r) t) := measure_union_le _ _
        _ = ν (B n) := by rw [hIoo_0, add_zero]
    have hInter : (⋂ n : ℕ, B n) = {t - r} := by
      ext w; simp only [Set.mem_iInter, B, Set.mem_Icc, Set.mem_singleton_iff]
      refine ⟨fun hw ↦ le_antisymm (hw 0).2 ?_, fun h n ↦ ?_⟩
      · by_contra hlt; push Not at hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        have hn' := (hw n).1; rw [one_div] at hn; linarith
      · subst h; exact ⟨by linarith [show (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ by positivity], le_rfl⟩
    have hAnti : Antitone B := fun m n hmn w hw ↦ by
      have hle : (n + 1 : ℝ)⁻¹ ≤ (m + 1 : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      exact ⟨by linarith [hw.1], hw.2⟩
    have := hν.isFiniteMeasureOnCompacts
    have hfin0 : ν (B 0) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
    have htend : Tendsto (fun n : ℕ ↦ ν (B n)) atTop (𝓝 (ν {t - r})) := by
      rw [← hInter]
      exact tendsto_measure_iInter_atTop (fun n ↦ measurableSet_Icc.nullMeasurableSet) hAnti
        ⟨0, hfin0⟩
    exact ge_of_tendsto htend (Eventually.of_forall hB_ge)
  have hle1 : ν {t - r} ≤ 1 := by
    have hvol_Ico : 0 < volume (E ∩ Set.Ico 0 1) := by
      have hcov : E ⊆ (E ∩ Set.Ico 0 1) ∪ Set.Icc 1 L := fun x hx ↦ by
        have hxb := hsub hx
        by_cases hx1 : x < 1
        · exact Or.inl ⟨hx, hxb.1, hx1⟩
        · exact Or.inr ⟨not_lt.mp hx1, hxb.2⟩
      have hIcc_lt : volume (Set.Icc 1 L) < 1 := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_one.mpr (by linarith [hL, hε])
      by_contra hle
      have h0 : volume (E ∩ Set.Ico 0 1) = 0 := le_zero_iff.mp (not_lt.mp hle)
      have hle' : (1 : ℝ≥0∞) ≤ volume (Set.Icc 1 L) := by
        calc (1 : ℝ≥0∞) = volume E := hvol.symm
          _ ≤ volume ((E ∩ Set.Ico 0 1) ∪ Set.Icc 1 L) := measure_mono hcov
          _ ≤ volume (E ∩ Set.Ico 0 1) + volume (Set.Icc 1 L) := measure_union_le _ _
          _ = volume (Set.Icc 1 L) := by rw [h0, zero_add]
      exact not_lt_of_ge hle' hIcc_lt
    have hsub_compl : (t - r) +ᵥ (E ∩ Set.Ico 0 1) ⊆ Eᶜ ∩ ((t - r) +ᵥ E) := by
      rintro x ⟨u, ⟨huE, _, hu1⟩, rfl⟩
      dsimp only; rw [vadd_eq_add]
      refine ⟨fun hxE ↦ by linarith [(hsub hxE).1, ht_bounds.2], ⟨u, huE, rfl⟩⟩
    have hpos : 0 < volume (Eᶜ ∩ ((t - r) +ᵥ E)) := by
      calc (0 : ℝ≥0∞) < volume (E ∩ Set.Ico 0 1) := hvol_Ico
        _ = volume ((t - r) +ᵥ (E ∩ Set.Ico 0 1)) := (measure_vadd volume _ _).symm
        _ ≤ volume (Eᶜ ∩ ((t - r) +ᵥ E)) := measure_mono hsub_compl
    have hne : ((Eᶜ ∩ ((t - r) +ᵥ E)) \ N).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hem ↦
        hpos.ne' (measure_mono_null (Set.sdiff_eq_empty.mp hem) hN)
    obtain ⟨x, ⟨hxEc, hxv⟩, hxN⟩ := hne
    have hνx : ν {y | x - y ∈ E} = 1 := by simpa [hxEc] using not_not.mp hxN
    have hmem : t - r ∈ {y | x - y ∈ E} := by
      simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hxv
      simpa [Set.mem_ofPred_eq] using by convert hxv using 1; ring
    exact (measure_mono (Set.singleton_subset_iff.mpr hmem)).trans_eq hνx
  exact le_antisymm hle1 hge1

private def shiftStepMeasure (d₁ : ℝ) (ν : Measure ℝ) : Measure ℝ :=
  (ν.restrict ({-d₁}ᶜ) + Measure.dirac 0).map (· + d₁)

private def iterShift (d₁ : ℝ) (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => μ
  | n + 1 => shiftStepMeasure d₁ (iterShift d₁ μ n)

private lemma weaklyTilesComplementRealWith_shiftStepMeasure
    {E : Set ℝ} {d₁ : ℝ} {ν : Measure ℝ}
    (hmeas : MeasurableSet E) (hν : WeaklyTilesComplementRealWith E ν) (hpt : ν {-d₁} = 1) :
    WeaklyTilesComplementRealWith E (shiftStepMeasure d₁ ν) := by
  rw [weaklyTilesComplementRealWith_iff]
  refine ⟨hmeas, ⟨fun K hK ↦ ?_⟩, ?_⟩
  · have hm_add : Measurable (· + d₁) := measurable_id.add_const d₁
    rw [shiftStepMeasure, Measure.map_apply hm_add hK.measurableSet]
    have := hν.isFiniteMeasureOnCompacts
    have hK' : IsCompact ((· + d₁) ⁻¹' K) :=
      (Homeomorph.addRight d₁).isCompact_preimage.mpr hK
    exact ENNReal.add_lt_top.mpr ⟨(Measure.restrict_le_self _).trans_lt hK'.measure_lt_top,
      (measure_mono (Set.subset_univ _)).trans_lt (by simp : Measure.dirac (0 : ℝ) Set.univ < ⊤)⟩
  · have hmp := (measurePreserving_sub_right (volume : Measure ℝ) d₁).quasiMeasurePreserving
    filter_upwards [hmp.ae hν.ae_measure_eq] with x hx
    have hm_add : Measurable (· + d₁) := measurable_id.add_const d₁
    have hm_Ax : MeasurableSet {y | x - y ∈ E} :=
      hmeas.preimage (measurable_const.sub measurable_id)
    have hpre : (· + d₁) ⁻¹' {y | x - y ∈ E} = {w | (x - d₁) - w ∈ E} := by
      ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ by convert h using 1; ring, fun h ↦ by convert h using 1; ring⟩
    let A : Set ℝ := {w | (x - d₁) - w ∈ E}
    have hmA : MeasurableSet A := hmeas.preimage (measurable_const.sub measurable_id)
    rw [shiftStepMeasure, Measure.map_apply hm_add hm_Ax, hpre, add_apply,
      Measure.restrict_apply hmA, Measure.dirac_apply' _ hmA]
    change ν (A ∩ {-d₁}ᶜ) + A.indicator (fun _ ↦ (1 : ℝ≥0∞)) 0 = _
    by_cases hxE : x ∈ E
    · have hd1_mem : -d₁ ∈ A := by simpa [A, sub_neg_eq_add] using hxE
      have h1_le : (1 : ℝ≥0∞) ≤ ν A := hpt ▸ measure_mono (Set.singleton_subset_iff.mpr hd1_mem)
      have hxEc_eq : Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - d₁) = 1 := by
        by_cases hxd : x - d₁ ∈ E
        · have hx0 : ν {y | x - d₁ - y ∈ E} = 0 := by simpa [hxd] using hx
          rw [hx0] at h1_le; norm_num at h1_le
        · simp [hxd]
      have h0_not : (0 : ℝ) ∉ A := by
        intro h0; simp only [A, Set.mem_ofPred_eq, sub_zero] at h0; simp [h0] at hxEc_eq
      have hpart : ν (A ∩ {-d₁}ᶜ) + ν {-d₁} = ν A := by
        have hdisj : Disjoint (A ∩ {-d₁}ᶜ) {-d₁} :=
          Set.disjoint_left.mpr fun w hw1 hw2 ↦ hw1.2 hw2
        have hunion : (A ∩ {-d₁}ᶜ) ∪ {-d₁} = A := by
          ext w; exact ⟨fun h ↦ h.elim (·.1) (· ▸ hd1_mem), fun hw ↦
            (Classical.em (w = -d₁)).elim Or.inr fun h ↦ Or.inl ⟨hw, h⟩⟩
        rw [← measure_union hdisj (measurableSet_singleton _), hunion]
      rw [hpt, hx, hxEc_eq] at hpart
      have hν0 : ν (A ∩ {-d₁}ᶜ) = 0 := by
        simpa [ENNReal.add_sub_cancel_right ENNReal.one_ne_top] using
          congrArg (· - (1 : ℝ≥0∞)) hpart
      rw [hν0, Set.indicator_of_notMem h0_not, add_zero, Set.indicator_of_notMem (by simp [hxE])]
    · have hd1_not : -d₁ ∉ A := by simpa [A, sub_neg_eq_add] using hxE
      have hinter : A ∩ {-d₁}ᶜ = A := Set.inter_eq_self_of_subset_left fun w hw hweq ↦
        hd1_not ((Set.mem_singleton_iff.mp hweq) ▸ hw)
      rw [hinter, hx]
      by_cases hxd : x - d₁ ∈ E <;> simp [A, hxd, hxE]

private lemma iterShift_apply_of_subset_Iio_zero
    {d₁ : ℝ} (hd₁ : 0 < d₁) (μ : Measure ℝ) :
    ∀ n : ℕ, ∀ {S : Set ℝ}, MeasurableSet S → S ⊆ Set.Iio 0 →
      iterShift d₁ μ n S = μ ((-(n : ℝ) * d₁) +ᵥ S)
  | 0, S, _, _ => by simp [iterShift]
  | n + 1, S, hS, hS_sub => by
    have hm_add : Measurable (· + d₁) := measurable_id.add_const d₁
    have hpre : (· + d₁) ⁻¹' S = (-d₁) +ᵥ S := by
      ext w; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
    have h0_not : (0 : ℝ) ∉ (-d₁) +ᵥ S := fun h0 ↦ by
      have h0' : d₁ ∈ S := by simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] using h0
      linarith [Set.mem_Iio.mp (hS_sub h0')]
    have hd1_not : -d₁ ∉ (-d₁) +ᵥ S := fun hd ↦ by
      have h0' : (0 : ℝ) ∈ S := by simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] using hd
      linarith [Set.mem_Iio.mp (hS_sub h0')]
    have hsub_compl : (-d₁) +ᵥ S ⊆ {-d₁}ᶜ := fun w hw heq ↦ by
      rw [Set.mem_singleton_iff] at heq; exact hd1_not (heq ▸ hw)
    have hS' : MeasurableSet ((-d₁) +ᵥ S) := hS.const_vadd (-d₁)
    have hS'_sub : (-d₁) +ᵥ S ⊆ Set.Iio 0 := fun w hw ↦ by
      have hw' : d₁ + w ∈ S := by simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] using hw
      exact Set.mem_Iio.mpr (by linarith [Set.mem_Iio.mp (hS_sub hw')])
    rw [iterShift, shiftStepMeasure, Measure.map_apply hm_add hS, hpre, add_apply,
      Measure.restrict_apply hS', Set.inter_eq_self_of_subset_left hsub_compl,
      Measure.dirac_apply' _ hS', Set.indicator_of_notMem h0_not, add_zero,
      iterShift_apply_of_subset_Iio_zero hd₁ μ n hS' hS'_sub, vadd_vadd]
    congr 2; push_cast; ring

private lemma weakTiling_left_ray
    {E : Set ℝ} {L ε : ℝ} {μ : Measure ℝ}
    (hL : L = 3 / 2 - ε) (hε : 0 < ε)
    (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1)
    (hsup : sSup E = essSupSet E) (hwt : WeaklyTilesComplementRealWith E μ) :
    ∃ d₁ : ℝ, 1 ≤ d₁ ∧
      μ.restrict (Set.Iic 0) = Measure.sum (fun j : ℕ+ ↦ Measure.dirac (-(j.1 : ℝ) * d₁)) := by
  let t := leftThreshold E
  let r := sSup E
  let d₁ : ℝ := r - t
  have ht_bounds := leftThreshold_mem_Icc hsub hvol
  have hd₁ : 1 ≤ d₁ := by dsimp [d₁, r, t]; linarith [ht_bounds.2]
  have hd₁_pos : 0 < d₁ := zero_lt_one.trans_le hd₁
  have hwt_n : ∀ n : ℕ, WeaklyTilesComplementRealWith E (iterShift d₁ μ n) := by
    intro n
    induction n with
    | zero => exact hwt
    | succ n ih =>
      have hpt : iterShift d₁ μ n {-d₁} = 1 := by
        simpa [d₁, neg_sub] using
          weakTiling_singleton_leftThreshold_sub_sSup hL hε hmeas hsub hvol hsup ih
      exact weaklyTilesComplementRealWith_shiftStepMeasure hmeas ih hpt
  have hIoo_n : ∀ n : ℕ, μ (Set.Ioo (-((n + 1 : ℕ) : ℝ) * d₁) (-(n : ℝ) * d₁)) = 0 := by
    intro n
    have h0 := weakTiling_Ioo_leftThreshold_sub_sSup_one hL hε hmeas hsub hvol hsup (hwt_n n)
    have hsub_0 : iterShift d₁ μ n (Set.Ioo (-d₁) 0) = 0 :=
      le_zero_iff.mp ((measure_mono (Set.Ioo_subset_Ioo_right zero_le_one)).trans_eq
        (by simpa [d₁, neg_sub] using h0))
    rw [iterShift_apply_of_subset_Iio_zero hd₁_pos μ n measurableSet_Ioo (fun _ h ↦ h.2)] at hsub_0
    have heq : (-(n : ℝ) * d₁) +ᵥ Set.Ioo (-d₁) 0 =
        Set.Ioo (-((n + 1 : ℕ) : ℝ) * d₁) (-(n : ℝ) * d₁) := by
      ext x; simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_Ioo]
      push_cast
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rwa [heq] at hsub_0
  have hpt_n : ∀ n : ℕ, μ {-((n + 1 : ℕ) : ℝ) * d₁} = 1 := by
    intro n
    have h1 := weakTiling_singleton_leftThreshold_sub_sSup hL hε hmeas hsub hvol hsup (hwt_n n)
    have h1' : iterShift d₁ μ n {-d₁} = 1 := by simpa [d₁, neg_sub] using h1
    have hsub_Iio : ({-d₁} : Set ℝ) ⊆ Set.Iio 0 :=
      Set.singleton_subset_iff.mpr (Set.mem_Iio.mpr (neg_lt_zero.mpr hd₁_pos))
    rw [iterShift_apply_of_subset_Iio_zero hd₁_pos μ n (measurableSet_singleton _) hsub_Iio] at h1'
    have heq : (-(n : ℝ) * d₁) +ᵥ ({-d₁} : Set ℝ) = {-((n + 1 : ℕ) : ℝ) * d₁} := by
      ext x; simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_singleton_iff]
      push_cast; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rwa [heq] at h1'
  have h0_null : μ {0} = 0 :=
    le_zero_iff.mp ((measure_mono (Set.singleton_subset_iff.mpr (by norm_num : (0 : ℝ) ∈
      Set.Ioo (-1) 1))).trans_eq (measure_Ioo_neg_one_one_eq_zero hL hε hmeas hsub hvol hwt))
  refine ⟨d₁, hd₁, Measure.ext fun A hA ↦ ?_⟩
  let f : ℕ+ → ℝ := fun j ↦ -(j.1 : ℝ) * d₁
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    have heq : (j₁.1 : ℝ) = j₂.1 := by nlinarith
    exact Subtype.ext (by exact_mod_cast heq)
  let B : Set ℝ := Set.range f
  have hB_sub : B ⊆ Set.Iic 0 := by
    rintro _ ⟨j, rfl⟩
    have hj : (0 : ℝ) < j.1 := by exact_mod_cast j.pos
    change -(j.1 : ℝ) * d₁ ≤ 0; nlinarith
  have hdiff_null : μ (Set.Iic 0 \ B) = 0 := by
    have hcov : Set.Iic 0 \ B ⊆
        {0} ∪ ⋃ n : ℕ, Set.Ioo (-((n + 1 : ℕ) : ℝ) * d₁) (-(n : ℝ) * d₁) := by
      rintro x ⟨hx0, hxB⟩
      rcases eq_or_lt_of_le hx0 with rfl | hxneg
      · exact Or.inl rfl
      · right
        let n : ℕ := ⌊-x / d₁⌋₊
        have hn_le := Nat.floor_le (div_nonneg (neg_nonneg.mpr hxneg.le) hd₁_pos.le)
        have hlt_n1 : -x / d₁ < (n + 1 : ℕ) := by push_cast; exact Nat.lt_floor_add_one _
        have h1 : -((n + 1 : ℕ) : ℝ) * d₁ < x := by
          have := (div_lt_iff₀ hd₁_pos).mp hlt_n1; linarith
        have h2 : x ≤ -(n : ℝ) * d₁ := by
          have := (le_div_iff₀ hd₁_pos).mp hn_le; linarith
        rcases eq_or_lt_of_le h2 with heq | hlt2
        · have hn_ne : n ≠ 0 := fun hn0 ↦ by rw [hn0] at heq; simp at heq; linarith
          exact False.elim (hxB ⟨⟨n, Nat.pos_of_ne_zero hn_ne⟩, heq.symm⟩)
        · exact Set.mem_iUnion.mpr ⟨n, h1, hlt2⟩
    exact measure_mono_null hcov (measure_union_null h0_null (measure_iUnion_null hIoo_n))
  have hAB : μ (A ∩ Set.Iic 0) = μ (A ∩ B) := by
    refine measure_congr (ae_eq_set.mpr ⟨measure_mono_null ?_ hdiff_null, ?_⟩)
    · exact fun x hx ↦ ⟨hx.1.2, fun h ↦ hx.2 ⟨hx.1.1, h⟩⟩
    · simp [Set.sdiff_eq_empty.mpr (Set.inter_subset_inter_right A hB_sub)]
  have hB_iUnion : A ∩ B = ⋃ j : ℕ+, A ∩ {f j} := by
    ext x; simp only [Set.mem_inter_iff, B, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun ⟨hxA, j, hj⟩ ↦ ⟨j, hxA, hj.symm⟩, fun ⟨j, hxA, hj⟩ ↦ ⟨hxA, j, hj.symm⟩⟩
  have hdisj_f : Pairwise fun j₁ j₂ : ℕ+ ↦ Disjoint (A ∩ {f j₁}) (A ∩ {f j₂}) :=
    fun j₁ j₂ hne ↦ Set.disjoint_left.mpr fun x ⟨_, h1⟩ ⟨_, h2⟩ ↦
      hne (hf_inj ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2)))
  rw [Measure.restrict_apply hA, hAB, hB_iUnion,
    measure_iUnion hdisj_f (fun j ↦ hA.inter (measurableSet_singleton _)),
    Measure.sum_apply _ hA]
  refine tsum_congr fun j ↦ ?_
  by_cases hj : f j ∈ A
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hj), Measure.dirac_apply' _ hA,
      Set.indicator_of_mem hj]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
    rw [show f j = -((m + 1 : ℕ) : ℝ) * d₁ by dsimp [f]; rw [show j.1 = m + 1 from hm]]
    exact hpt_n m
  · rw [Set.inter_singleton_eq_empty.mpr hj, measure_empty, Measure.dirac_apply' _ hA,
      Set.indicator_of_notMem hj]

end LeftRay

/-! ### 4. Reflection and Proposition 3.1 (`prop_3_1`, `prop_3_1_tiles_int`, `prop_3_1_eq_count`) -/

section MainProposition

private lemma measurePreserving_sub_left_real (r : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ r - x) volume volume := by
  have h1 := measurePreserving_add_left (volume : Measure ℝ) r
  have h2 : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    ⟨measurable_neg, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply measurable_neg hs,
        show (Neg.neg : ℝ → ℝ) ⁻¹' s = (fun x : ℝ ↦ (-1 : ℝ) * x) ⁻¹' s by ext x; simp]
      simpa using Real.volume_preimage_mul_left (a := (-1 : ℝ)) (by norm_num) s⟩
  simpa [Function.comp_def, sub_eq_add_neg] using h1.comp h2

private lemma weakTiling_right_ray
    {E : Set ℝ} {L ε : ℝ} {μ : Measure ℝ}
    (hL : L = 3 / 2 - ε) (hε : 0 < ε)
    (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L) (hvol : volume E = 1)
    (hinf : sInf E = essInfSet E) (hwt : WeaklyTilesComplementRealWith E μ) :
    ∃ d₂ : ℝ, 1 ≤ d₂ ∧
      μ.restrict (Set.Ici 0) = Measure.sum (fun k : ℕ+ ↦ Measure.dirac ((k.1 : ℝ) * d₂)) := by
  let r := sSup E
  let E' : Set ℝ := (fun x ↦ r - x) '' E
  let μ' : Measure ℝ := μ.map Neg.neg
  have ⟨hne, _, hbb, _, hsupL, _, hsub_r⟩ := subset_Icc_sInf_sSup hsub hvol
  have hE'_pre : E' = (fun x ↦ r - x) ⁻¹' E := by
    ext x; simp only [E', Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun hx ↦ ⟨r - x, hx, by ring⟩⟩
  have hmeas' : MeasurableSet E' :=
    hE'_pre ▸ hmeas.preimage (measurable_const.sub measurable_id)
  have hsub' : E' ⊆ Set.Icc 0 L := by
    rw [hE'_pre]; intro x hx; have hxb := hsub_r hx
    exact ⟨by linarith [hxb.2], by linarith [hxb.1, hsupL]⟩
  have hmp := measurePreserving_sub_left_real r
  have hvol' : volume E' = 1 := by
    rw [hE'_pre, hmp.measure_preimage hmeas.nullMeasurableSet, hvol]
  have hne' : E'.Nonempty := nonempty_of_volume_eq_one hvol'
  have hba' : BddAbove E' := bddAbove_Icc.mono hsub'
  have hsSup' : sSup E' = r - sInf E := by
    refine le_antisymm (csSup_le hne' fun _ ⟨y, hy, hyr⟩ ↦ by
      linarith [csInf_le hbb hy]) ?_
    have hle : r - sSup E' ≤ sInf E := le_csInf hne fun y hy ↦ by
      linarith [le_csSup hba' (⟨y, hy, rfl⟩ : r - y ∈ E')]
    linarith
  have hessSup' : essSupSet E' = r - essInfSet E := by
    let A := {s : ℝ | volume (E ∩ Set.Iio s) = 0}
    let B := {t : ℝ | volume (E' ∩ Set.Ioi t) = 0}
    have hB_eq : B = (fun s ↦ r - s) '' A := by
      ext t; simp only [B, A, Set.mem_ofPred_eq, Set.mem_image]
      have hset : E' ∩ Set.Ioi t = (fun x ↦ r - x) ⁻¹' (E ∩ Set.Iio (r - t)) := by
        ext x; rw [hE'_pre]
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun ⟨hx, htx⟩ ↦ ⟨hx, by linarith⟩, fun ⟨hx, hxt⟩ ↦ ⟨hx, by linarith⟩⟩
      have hvol_eq : volume (E' ∩ Set.Ioi t) = volume (E ∩ Set.Iio (r - t)) := by
        rw [hset, hmp.measure_preimage (hmeas.inter measurableSet_Iio).nullMeasurableSet]
      rw [hvol_eq]
      exact ⟨fun ht ↦ ⟨r - t, ht, by ring⟩, fun ⟨s, hs, hst⟩ ↦ by
        rwa [show r - t = s by linarith]⟩
    have hAne := nonempty_essInfSet_set hsub
    have hAbb := bddAbove_essInfSet_set hsub hvol
    have hBne := nonempty_essSupSet_set hsub'
    have hBbb := bddBelow_essSupSet_set hsub' hvol'
    change sInf B = r - sSup A
    refine le_antisymm ?_ (le_csInf hBne fun t ht ↦ ?_)
    · have hle : sSup A ≤ r - sInf B := csSup_le hAne fun s hs ↦ by
        have hs' : r - s ∈ B := hB_eq ▸ ⟨s, hs, rfl⟩
        linarith [csInf_le hBbb hs']
      linarith
    · rw [hB_eq] at ht; rcases ht with ⟨s, hs, rfl⟩; linarith [le_csSup hAbb hs]
  have hsup' : sSup E' = essSupSet E' := by rw [hsSup', hessSup', hinf]
  have hwt' : WeaklyTilesComplementRealWith E' μ' := by
    rw [weaklyTilesComplementRealWith_iff]
    refine ⟨hmeas', ⟨fun K hK ↦ ?_⟩, ?_⟩
    · have := hwt.isFiniteMeasureOnCompacts
      rw [Measure.map_apply measurable_neg hK.measurableSet]
      exact hK.neg.measure_lt_top
    · filter_upwards [hmp.quasiMeasurePreserving.ae hwt.ae_measure_eq] with x hx
      have hm_sub : MeasurableSet {y | x - y ∈ E'} :=
        hmeas'.preimage (measurable_const.sub measurable_id)
      have hpre : Neg.neg ⁻¹' {y | x - y ∈ E'} = {w | (r - x) - w ∈ E} := by
        ext w; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hE'_pre]
        exact ⟨fun h ↦ by convert h using 1; ring, fun h ↦ by convert h using 1; ring⟩
      rw [Measure.map_apply measurable_neg hm_sub, hpre, hx]
      have hrxE : r - x ∈ E ↔ x ∈ E' := by rw [hE'_pre]; rfl
      by_cases hxE' : x ∈ E'
      · simp [hxE', hrxE.mpr hxE']
      · simp [hxE', mt hrxE.mp hxE']
  obtain ⟨d₂, hd₂, hray⟩ := weakTiling_left_ray hL hε hmeas' hsub' hvol' hsup' hwt'
  refine ⟨d₂, hd₂, Measure.ext fun A hA ↦ ?_⟩
  have hpre : Neg.neg ⁻¹' ((-A) ∩ Set.Iic 0) = A ∩ Set.Ici 0 := by ext x; simp
  rw [Measure.restrict_apply hA, ← hpre,
    ← Measure.map_apply measurable_neg (hA.neg.inter measurableSet_Iic)]
  change μ' ((-A) ∩ Set.Iic 0) = _
  rw [← Measure.restrict_apply hA.neg, hray, Measure.sum_apply _ hA.neg, Measure.sum_apply _ hA]
  refine tsum_congr fun k ↦ ?_
  rw [Measure.dirac_apply' _ hA.neg, Measure.dirac_apply' _ hA]
  by_cases hk : (k.1 : ℝ) * d₂ ∈ A <;> simp [hk]

private lemma measure_split_zero {μ : Measure ℝ} (h0 : μ {0} = 0)
    {A : Set ℝ} (hA : MeasurableSet A) :
    μ (A ∩ Set.Iic 0) + μ (A ∩ Set.Ici 0) = μ A := by
  have hcov : A = (A ∩ Set.Iic 0) ∪ (A ∩ Set.Ioi 0) := by
    ext x; by_cases hx : x ≤ 0 <;> simp [hx, not_le.mp]
  have hdisj : Disjoint (A ∩ Set.Iic 0) (A ∩ Set.Ioi 0) :=
    Set.disjoint_left.mpr fun x ⟨_, h1⟩ ⟨_, h2⟩ ↦ not_lt_of_ge h1 h2
  have hIoi : μ (A ∩ Set.Ici 0) = μ (A ∩ Set.Ioi 0) := by
    refine measure_congr (ae_eq_set.mpr ⟨measure_mono_null ?_ h0, ?_⟩)
    · exact fun x hx ↦ le_antisymm (not_lt.mp fun hlt ↦ hx.2 ⟨hx.1.1, hlt⟩) hx.1.2
    · rw [Set.sdiff_eq_empty.mpr (Set.inter_subset_inter_right A (Set.Ioi_subset_Ici le_rfl)),
        measure_empty]
  rw [hIoi, ← measure_union hdisj (hA.inter measurableSet_Ioi), ← hcov]

private lemma ae_tiles_of_dirac_sum {E Λ : Set ℝ} {μ : Measure ℝ}
    (hmeas : MeasurableSet E) (hwt : WeaklyTilesComplementRealWith E μ)
    (hsum : μ + Measure.dirac 0 = Measure.sum (fun s : Λ ↦ Measure.dirac s.1)) :
    TilesAtLevelAEReal (E.indicator 1) Λ 1 := by
  classical
  rw [tilesAtLevelAEReal_iff]
  filter_upwards [hwt.ae_measure_eq] with x hx
  have hm : MeasurableSet {y | x - y ∈ E} := hmeas.preimage (measurable_const.sub measurable_id)
  have h1 : (μ + Measure.dirac (0 : ℝ) : Measure ℝ) {y | x - y ∈ E} = 1 := by
    rw [add_apply, hx, Measure.dirac_apply' _ hm]
    by_cases hxE : x ∈ E <;> simp [hxE]
  rw [hsum, Measure.sum_apply _ hm] at h1
  let g : Λ → ℝ≥0∞ := fun s ↦ Measure.dirac s.1 {y | x - y ∈ E}
  have hg_val : ∀ s : Λ, g s = if x - s.1 ∈ E then 1 else 0 := fun s ↦ by
    dsimp [g]; rw [Measure.dirac_apply' _ hm]; split_ifs <;> simp [*]
  have hex : ∃ s₀ : Λ, x - s₀.1 ∈ E := by
    by_contra hnone; push Not at hnone
    have hg0 : g = fun _ ↦ 0 := funext fun s ↦ by simp [hg_val, hnone s]
    change (∑' s : Λ, g s) = 1 at h1
    rw [hg0, tsum_zero] at h1
    exact zero_ne_one h1
  obtain ⟨s₀, hs₀⟩ := hex
  have huniq : ∀ s : Λ, x - s.1 ∈ E → s = s₀ := fun s hs ↦ by
    by_contra hne
    have hpair : ∑ t ∈ ({s, s₀} : Finset Λ), g t = 2 := by
      rw [Finset.sum_pair hne, hg_val, hg_val]; simp [hs, hs₀]; norm_num
    have hle : (2 : ℝ≥0∞) ≤ ∑' t : Λ, g t := by
      rw [← hpair]
      exact CompleteLattice.summable.sum_le_tsum {s, s₀} fun _ _ ↦ zero_le
    change (∑' s : Λ, g s) = 1 at h1
    rw [h1] at hle; norm_num at hle
  have hfun : (fun s : Λ ↦ E.indicator (1 : ℝ → ℝ) (x - s.1)) =
      fun s : Λ ↦ if s = s₀ then (1 : ℝ) else 0 := by
    ext s; by_cases hs : s = s₀
    · subst hs; simp [hs₀]
    · have hnot : x - s.1 ∉ E := fun h ↦ hs (huniq s h); simp [hs, hnot]
  rw [hfun]
  exact ⟨summable_of_ne_finset_zero (s := {s₀}) fun s hs ↦ by
    simp only [Finset.mem_singleton] at hs; simp [hs], tsum_ite_eq s₀ (fun _ ↦ (1 : ℝ))⟩

private lemma prop_3_1_core {E : Set ℝ} {L ε : ℝ} {μ : Measure ℝ}
    (hL : L = 3 / 2 - ε) (hε : 0 < ε) (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L)
    (hvol : volume E = 1) (hsup : sSup E = essSupSet E) (hinf : sInf E = essInfSet E)
    (hwt : WeaklyTilesComplementRealWith E μ) :
    μ = Measure.sum (fun k : {k : ℤ // k ≠ 0} ↦ Measure.dirac (k.1 : ℝ)) ∧
      TilesAtLevelAEReal (E.indicator 1) (Set.range (Int.cast : ℤ → ℝ)) 1 := by
  obtain ⟨d₁, hd₁, hleft⟩ := weakTiling_left_ray hL hε hmeas hsub hvol hsup hwt
  obtain ⟨d₂, hd₂, hright⟩ := weakTiling_right_ray hL hε hmeas hsub hvol hinf hwt
  have h0_null : μ {0} = 0 :=
    le_zero_iff.mp ((measure_mono (Set.singleton_subset_iff.mpr (by norm_num : (0 : ℝ) ∈
      Set.Ioo (-1) 1))).trans_eq (measure_Ioo_neg_one_one_eq_zero hL hε hmeas hsub hvol hwt))
  let f₁ : ℕ+ → ℝ := fun j ↦ -(j.1 : ℝ) * d₁
  let f₂ : ℕ+ → ℝ := fun k ↦ (k.1 : ℝ) * d₂
  let Λ : Set ℝ := {0} ∪ Set.range f₁ ∪ Set.range f₂
  let g : Unit ⊕ (ℕ+ ⊕ ℕ+) → Λ
    | Sum.inl () => ⟨0, Or.inl (Or.inl rfl)⟩
    | Sum.inr (Sum.inl j) => ⟨f₁ j, Or.inl (Or.inr ⟨j, rfl⟩)⟩
    | Sum.inr (Sum.inr k) => ⟨f₂ k, Or.inr ⟨k, rfl⟩⟩
  have hf₁_neg : ∀ j : ℕ+, f₁ j < 0 := fun j ↦ by
    have hj : (0 : ℝ) < j.1 := by exact_mod_cast j.pos
    dsimp [f₁]; nlinarith
  have hf₂_pos : ∀ k : ℕ+, 0 < f₂ k := fun k ↦ by
    have hk : (0 : ℝ) < k.1 := by exact_mod_cast k.pos
    dsimp [f₂]; nlinarith
  have hg_bij : Function.Bijective g := by
    refine ⟨fun a b hab ↦ ?_, ?_⟩
    · have hv := congrArg Subtype.val hab
      rcases a with ⟨⟩ | (j₁ | k₁) <;> rcases b with ⟨⟩ | (j₂ | k₂)
      · rfl
      · exact False.elim ((hf₁_neg j₂).ne' hv)
      · exact False.elim ((hf₂_pos k₂).ne hv)
      · exact False.elim ((hf₁_neg j₁).ne hv)
      · have heq : (j₁.1 : ℝ) = j₂.1 := by dsimp [g, f₁] at hv; nlinarith
        exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (by exact_mod_cast heq))
      · exact False.elim (((hf₁_neg j₁).trans (hf₂_pos k₂)).ne hv)
      · exact False.elim ((hf₂_pos k₁).ne' hv)
      · exact False.elim (((hf₁_neg j₂).trans (hf₂_pos k₁)).ne' hv)
      · have heq : (k₁.1 : ℝ) = k₂.1 := by dsimp [g, f₂] at hv; nlinarith
        exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (by exact_mod_cast heq))
    · rintro ⟨x, (rfl | ⟨j, rfl⟩) | ⟨k, rfl⟩⟩
      · exact ⟨Sum.inl (), rfl⟩
      · exact ⟨Sum.inr (Sum.inl j), rfl⟩
      · exact ⟨Sum.inr (Sum.inr k), rfl⟩
  let e := Equiv.ofBijective g hg_bij
  have hμ_add : μ + Measure.dirac 0 = Measure.sum (fun s : Λ ↦ Measure.dirac s.1) := by
    refine Measure.ext fun A hA ↦ ?_
    have hL_val : μ (A ∩ Set.Iic 0) = ∑' j : ℕ+, Measure.dirac (f₁ j) A := by
      rw [← Measure.restrict_apply hA, hleft, Measure.sum_apply _ hA]
    have hR_val : μ (A ∩ Set.Ici 0) = ∑' k : ℕ+, Measure.dirac (f₂ k) A := by
      rw [← Measure.restrict_apply hA, hright, Measure.sum_apply _ hA]
    rw [add_apply, Measure.sum_apply _ hA, ← e.tsum_eq,
      CompleteLattice.summable.tsum_sum CompleteLattice.summable,
      CompleteLattice.summable.tsum_sum CompleteLattice.summable]
    simp only [e, Equiv.ofBijective_apply, g, tsum_fintype, Fintype.univ_punit,
      Finset.sum_singleton]
    rw [← measure_split_zero h0_null hA, hL_val, hR_val]
    ac_rfl
  have htile : TilesAtLevelAEReal (E.indicator 1) Λ 1 := ae_tiles_of_dirac_sum hmeas hwt hμ_add
  have hΛ_eq : Λ = Set.range (Int.cast : ℤ → ℝ) :=
    thm_KL_a hL hε hmeas hsub hvol (Or.inl (Or.inl rfl)) htile
  refine ⟨?_, hΛ_eq ▸ htile⟩
  have hm1_mem : (-1 : ℝ) ∈ Λ := hΛ_eq ▸ ⟨-1, by norm_num⟩
  have hp1_mem : (1 : ℝ) ∈ Λ := hΛ_eq ▸ ⟨1, by norm_num⟩
  have hd₁_eq : d₁ = 1 := by
    rcases hm1_mem with (h0 | ⟨j, hj⟩) | ⟨k, hk⟩
    · norm_num at h0
    · have hj_ge : (1 : ℝ) ≤ j.1 := by exact_mod_cast j.pos
      have hmul : (j.1 : ℝ) * d₁ = 1 := by dsimp [f₁] at hj; linarith
      exact le_antisymm (by nlinarith) hd₁
    · have := hf₂_pos k; linarith
  have hd₂_eq : d₂ = 1 := by
    rcases hp1_mem with (h0 | ⟨j, hj⟩) | ⟨k, hk⟩
    · norm_num at h0
    · have := hf₁_neg j; linarith
    · have hk_ge : (1 : ℝ) ≤ k.1 := by exact_mod_cast k.pos
      have hmul : (k.1 : ℝ) * d₂ = 1 := by dsimp [f₂] at hk; linarith
      exact le_antisymm (by nlinarith) hd₂
  let h : ℕ+ ⊕ ℕ+ → {k : ℤ // k ≠ 0}
    | Sum.inl j => ⟨-(j.1 : ℤ), neg_ne_zero.mpr (Int.natCast_ne_zero.mpr j.pos.ne')⟩
    | Sum.inr k => ⟨(k.1 : ℤ), Int.natCast_ne_zero.mpr k.pos.ne'⟩
  have hh_bij : Function.Bijective h := ⟨by
    rintro (j₁ | k₁) (j₂ | k₂) hab <;> have hval := congrArg Subtype.val hab <;> dsimp [h] at hval
    · exact congrArg Sum.inl (Subtype.ext (by exact_mod_cast neg_inj.mp hval))
    · have h1 : (0 : ℤ) < (j₁ : ℕ) := Int.natCast_pos.mpr j₁.pos
      have h2 : (0 : ℤ) < (k₂ : ℕ) := Int.natCast_pos.mpr k₂.pos
      exact False.elim (ne_of_lt (lt_trans (neg_lt_zero.mpr h1) h2) hval)
    · have h1 : (0 : ℤ) < (k₁ : ℕ) := Int.natCast_pos.mpr k₁.pos
      have h2 : (0 : ℤ) < (j₂ : ℕ) := Int.natCast_pos.mpr j₂.pos
      exact False.elim (ne_of_gt (lt_trans (neg_lt_zero.mpr h2) h1) hval)
    · exact congrArg Sum.inr (Subtype.ext (by exact_mod_cast hval)), by
    rintro ⟨k, hk⟩; rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact ⟨Sum.inl ⟨k.natAbs, Int.natAbs_pos.mpr hk⟩, Subtype.ext (by dsimp [h]; omega)⟩
    · exact ⟨Sum.inr ⟨k.natAbs, Int.natAbs_pos.mpr hk⟩, Subtype.ext (by dsimp [h]; omega)⟩⟩
  let eZ := Equiv.ofBijective h hh_bij
  refine Measure.ext fun A hA ↦ ?_
  rw [← measure_split_zero h0_null hA, ← Measure.restrict_apply hA, ← Measure.restrict_apply hA,
    hleft, hright, hd₁_eq, hd₂_eq, Measure.sum_apply _ hA, Measure.sum_apply _ hA,
    Measure.sum_apply _ hA, ← eZ.tsum_eq,
    CompleteLattice.summable.tsum_sum CompleteLattice.summable]
  simp [eZ, h]

/-- **Proposition 3.1**: if `E ⊆ [0, 3/2 - ε]` (`ε > 0`) is measurable with `volume E = 1`,
`sSup E = essSupSet E`, `sInf E = essInfSet E`, and `E` weakly tiles its complement with
respect to a locally finite Borel measure `μ` on `ℝ`, then
`μ = ∑_{k ∈ ℤ \ {0}} δ_k`. -/
theorem prop_3_1 {E : Set ℝ} {L ε : ℝ} {μ : Measure ℝ}
    (hL : L = 3 / 2 - ε) (hε : 0 < ε) (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L)
    (hvol : volume E = 1) (hsup : sSup E = essSupSet E) (hinf : sInf E = essInfSet E)
    (hwt : WeaklyTilesComplementRealWith E μ) :
    μ = Measure.sum (fun k : {k : ℤ // k ≠ 0} ↦ Measure.dirac (k.1 : ℝ)) :=
  (prop_3_1_core hL hε hmeas hsub hvol hsup hinf hwt).1

/-- Corollary of `prop_3_1`: under its hypotheses, `E` tiles `ℝ` a.e. at level `1` by `ℤ`. -/
theorem prop_3_1_tiles_int {E : Set ℝ} {L ε : ℝ} {μ : Measure ℝ}
    (hL : L = 3 / 2 - ε) (hε : 0 < ε) (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L)
    (hvol : volume E = 1) (hsup : sSup E = essSupSet E) (hinf : sInf E = essInfSet E)
    (hwt : WeaklyTilesComplementRealWith E μ) :
    TilesAtLevelAEReal (E.indicator 1) (Set.range (Int.cast : ℤ → ℝ)) 1 :=
  (prop_3_1_core hL hε hmeas hsub hvol hsup hinf hwt).2

/-- Counting-measure form of `prop_3_1`: under its hypotheses,
`μ = (Measure.count.restrict (Set.range (Int.cast : ℤ → ℝ))).restrict ({0}ᶜ)`. -/
theorem prop_3_1_eq_count {E : Set ℝ} {L ε : ℝ} {μ : Measure ℝ}
    (hL : L = 3 / 2 - ε) (hε : 0 < ε) (hmeas : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 L)
    (hvol : volume E = 1) (hsup : sSup E = essSupSet E) (hinf : sInf E = essInfSet E)
    (hwt : WeaklyTilesComplementRealWith E μ) :
    μ = (Measure.count.restrict (Set.range (Int.cast : ℤ → ℝ))).restrict ({0}ᶜ) := by
  rw [prop_3_1 hL hε hmeas hsub hvol hsup hinf hwt]
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.sum_apply _ hA, Measure.restrict_apply hA,
    Measure.restrict_apply (hA.inter (measurableSet_singleton 0).compl)]
  have hU : A ∩ {0}ᶜ ∩ Set.range (Int.cast : ℤ → ℝ) =
      ⋃ k : {k : ℤ // k ≠ 0}, A ∩ {(k.1 : ℝ)} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.mem_range, Set.mem_iUnion]
    refine ⟨fun ⟨⟨hxA, hx0⟩, k, hkx⟩ ↦ ⟨⟨k, fun hk ↦ hx0 (by simpa [hk] using hkx.symm)⟩,
      hxA, hkx.symm⟩,
      fun ⟨k, hxA, hxk⟩ ↦ ⟨⟨hxA, fun hx ↦ k.2 (by exact_mod_cast hxk.symm.trans hx)⟩,
      k.1, hxk.symm⟩⟩
  have hdisj : Pairwise fun k₁ k₂ : {k : ℤ // k ≠ 0} ↦
      Disjoint (A ∩ {(k₁.1 : ℝ)}) (A ∩ {(k₂.1 : ℝ)}) := fun k₁ k₂ hne ↦
    Set.disjoint_left.mpr fun x ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (Subtype.ext (by
      exact_mod_cast (Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2)))
  rw [hU, measure_iUnion hdisj fun k ↦ hA.inter (measurableSet_singleton _)]
  refine tsum_congr fun k ↦ ?_
  rw [Measure.dirac_apply' _ hA]
  by_cases hk : (k.1 : ℝ) ∈ A
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hk), Measure.count_singleton,
      Set.indicator_of_mem hk, Pi.one_apply]
  · rw [Set.inter_singleton_eq_empty.mpr hk, measure_empty, Set.indicator_of_notMem hk]

end MainProposition

end Papers.arxiv_2508_15159
