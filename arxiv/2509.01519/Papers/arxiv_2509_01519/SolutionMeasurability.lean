module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yang, Jian Wang, "Weak irreducibility
   of stochastic delay differential equation driven by pure jump noise", arXiv:2509.01519,
   https://arxiv.org/abs/2509.01519. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01519.GlobalWellPosedness
public import Papers.arxiv_2509_01519.WeakIrreducibility

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability and Adaptedness of Pure-Jump SDDE Solutions

This module establishes adaptedness of the small-jump SDDE solution $X^{\epsilon,\xi}_t$ with
respect to `smallJumpSigma N ε` and joint $(t, \omega)$-measurability of the full pure-jump SDDE
solution $x^\xi_t(\omega)$ into the cylindrical $\sigma$-algebra `cylindricalMeasurableSpace n r`
(`arXiv:2509.01519`, Sections 2–3).
-/

public section

namespace Papers.arxiv_2509_01519

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

section MeasurabilityHelpers

variable {n : ℕ} {r : ℝ}

private lemma measurable_prod_of_rightContinuous_real {Ω : Type*} {m : MeasurableSpace Ω}
    {F : ℝ → Ω → Euc n} (hF_rc : ∀ ω, IsRightContinuous fun s : ℝ ↦ F s ω)
    (hF_m : ∀ s : ℝ, Measurable[m] (F s)) :
    Measurable[(inferInstance : MeasurableSpace ℝ).prod m] (Function.uncurry F) := by
  let approx : ℕ → ℝ → ℝ := fun k s ↦ ((⌊s * (2 : ℝ) ^ k⌋ : ℤ) + 1 : ℝ) / (2 : ℝ) ^ k
  have happrox_m : ∀ k : ℕ,
      Measurable[(inferInstance : MeasurableSpace ℝ).prod m]
        fun p : ℝ × Ω ↦ F (approx k p.1) p.2 := fun k ↦ by
    intro B hB
    have hpre : ((fun p : ℝ × Ω ↦ F (approx k p.1) p.2) ⁻¹' B) =
        ⋃ z : ℤ, ({p : ℝ × Ω | ⌊p.1 * (2 : ℝ) ^ k⌋ = z} ∩
          (Prod.snd ⁻¹' ((F (((z : ℝ) + 1) / (2 : ℝ) ^ k)) ⁻¹' B))) := by
      ext ⟨s, ω⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, approx]
      exact ⟨fun h ↦ ⟨⌊s * (2 : ℝ) ^ k⌋, rfl, h⟩, fun ⟨z, hz, h⟩ ↦ by rwa [hz]⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun z ↦
      ((measurableSet_singleton z).preimage
        (Int.measurable_floor.comp ((measurable_id.mul_const _).comp measurable_fst))).inter
        ((hF_m _ hB).preimage measurable_snd)
  refine measurable_of_tendsto_metrizable
    (f := fun k (p : ℝ × Ω) ↦ F (approx k p.1) p.2) happrox_m
    (tendsto_pi_nhds.mpr fun p ↦ ?_)
  rcases p with ⟨s, ω⟩
  refine (hF_rc ω s).tendsto.comp ?_
  have hgt : ∀ k, s < approx k s := fun k ↦ by
    dsimp only [approx]; rw [lt_div_iff₀ (by positivity)]; exact Int.lt_floor_add_one _
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_) (Eventually.of_forall hgt)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine eventually_atTop.mpr ⟨M, fun k hk ↦ ?_⟩
  have hdiv : (⌊s * (2 : ℝ) ^ k⌋ : ℝ) / (2 : ℝ) ^ k ≤ s :=
    (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
  have hpow := pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1) hk
  have h2 : approx k s = (⌊s * (2 : ℝ) ^ k⌋ : ℝ) / (2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := by
    dsimp only [approx]; rw [add_div, one_div_pow]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hgt k).le)]; linarith

private lemma measurable_prod_of_rightContinuous_nnreal {Ω : Type*} {m : MeasurableSpace Ω}
    {F : ℝ≥0 → Ω → Euc n} (hF_rc : ∀ ω, IsRightContinuous fun t : ℝ≥0 ↦ F t ω)
    (hF_m : ∀ t : ℝ≥0, Measurable[m] (F t)) :
    Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod m] (Function.uncurry F) := by
  let G : ℝ → Ω → Euc n := fun s ω ↦ F s.toNNReal ω
  have hG_rc : ∀ ω, IsRightContinuous fun s : ℝ ↦ G s ω := fun ω s ↦ by
    dsimp only [G]
    by_cases hs : s < 0
    · have hev : (fun u : ℝ ↦ F u.toNNReal ω) =ᶠ[𝓝[Set.Ioi s] s] fun _ ↦ F 0 ω := by
        refine Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds hs)) fun u hu ↦ ?_
        simp [Real.toNNReal_of_nonpos hu.le]
      rw [ContinuousWithinAt, Real.toNNReal_of_nonpos hs.le]
      exact tendsto_const_nhds.congr' hev.symm
    · have hs0 : 0 ≤ s := not_lt.mp hs
      have hmaps : MapsTo Real.toNNReal (Set.Ioi s) (Set.Ioi s.toNNReal) := fun u hu ↦
        (Real.toNNReal_lt_toNNReal_iff (hs0.trans_lt hu)).mpr hu
      exact ((hF_rc ω s.toNNReal).tendsto.comp
        (continuous_real_toNNReal.continuousWithinAt.tendsto_nhdsWithin hmaps))
  have hG_m : Measurable[(inferInstance : MeasurableSpace ℝ).prod m] (Function.uncurry G) :=
    measurable_prod_of_rightContinuous_real hG_rc fun s ↦ hF_m s.toNNReal
  have heq : Function.uncurry F =
      Function.uncurry G ∘ fun p : ℝ≥0 × Ω ↦ ((p.1 : ℝ), p.2) := by
    ext ⟨t, ω⟩; simp [G]
  rw [heq]
  exact hG_m.comp (NNReal.continuous_coe.measurable.prodMap measurable_id)

private lemma isLocalLipschitz_of_globalLipschitz {g : ExpCadlagPath n r → Euc n} {L : ℝ≥0}
    (hg_lip : ∀ φ ψ : ExpCadlagPath n r, ‖g φ - g ψ‖ ≤ (L : ℝ) * ‖φ - ψ‖) :
    IsLocalLipschitzDrift r g := fun _ _ ↦
  ⟨(L : ℝ) ^ 2, sq_nonneg _, fun φ ψ _ _ ↦ by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hg_lip φ ψ) 2⟩

private lemma measurable_segment_param {Ω : Type*} {m : MeasurableSpace Ω}
    (ξ : ExpCadlagPath n r) {Y : ℝ≥0 → Ω → Euc n}
    (hY_cad : ∀ ω, IsCadlag fun t : ℝ≥0 ↦ Y t ω)
    (hY0 : ∀ ω, Y 0 ω = ξ ⟨0, le_rfl⟩)
    (hY_meas : ∀ t : ℝ≥0, Measurable[m] (Y t)) (s : ℝ≥0) :
    Measurable[m, cylindricalMeasurableSpace n r] fun ω ↦ segment ξ (fun t ↦ Y t ω) s := by
  rw [measurable_iff_comap_le]
  refine (MeasurableSpace.comap_iSup
    (g := fun ω ↦ segment ξ (fun t ↦ Y t ω) s)
    (m := fun θ : NonposReal ↦
      MeasurableSpace.comap (fun φ : ExpCadlagPath n r ↦ φ θ) inferInstance)).trans_le
    (iSup_le fun θ ↦ ?_)
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  have heq : ((fun φ : ExpCadlagPath n r ↦ φ θ) ∘ fun ω ↦ segment ξ (fun t ↦ Y t ω) s) =
      fun ω ↦ splicePath ξ (fun t ↦ Y t ω) ((s : ℝ) + (θ : ℝ)) :=
    funext fun ω ↦ segment_apply (hY_cad ω) (hY0 ω) s θ
  rw [heq]
  by_cases hle : (s : ℝ) + (θ : ℝ) ≤ 0
  · simp_rw [splicePath_of_nonpos _ _ hle]
    exact measurable_const
  · have hpos := not_le.mp hle
    simp_rw [splicePath_of_pos _ _ hpos]
    exact hY_meas ⟨(s : ℝ) + (θ : ℝ), hpos.le⟩

private lemma measurable_segment_prod_real {Ω : Type*} {m : MeasurableSpace Ω}
    (ξ : ExpCadlagPath n r) {Y : ℝ≥0 → Ω → Euc n}
    (hY_cad : ∀ ω, IsCadlag fun t : ℝ≥0 ↦ Y t ω)
    (hY0 : ∀ ω, Y 0 ω = ξ ⟨0, le_rfl⟩)
    (hY_meas : ∀ t : ℝ≥0, Measurable[m] (Y t)) :
    Measurable[(inferInstance : MeasurableSpace ℝ).prod m, cylindricalMeasurableSpace n r]
      fun p : ℝ × Ω ↦ segment ξ (fun t ↦ Y t p.2) p.1.toNNReal := by
  rw [measurable_iff_comap_le]
  refine (MeasurableSpace.comap_iSup
    (g := fun p : ℝ × Ω ↦ segment ξ (fun t ↦ Y t p.2) p.1.toNNReal)
    (m := fun θ : NonposReal ↦
      MeasurableSpace.comap (fun φ : ExpCadlagPath n r ↦ φ θ) inferInstance)).trans_le
    (iSup_le fun θ ↦ ?_)
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  have heq : ((fun φ : ExpCadlagPath n r ↦ φ θ) ∘
        fun p : ℝ × Ω ↦ segment ξ (fun t ↦ Y t p.2) p.1.toNNReal) =
      Function.uncurry fun (s : ℝ) (ω : Ω) ↦
        splicePath ξ (fun t ↦ Y t ω) ((s.toNNReal : ℝ) + (θ : ℝ)) :=
    funext fun p ↦ segment_apply (hY_cad p.2) (hY0 p.2) p.1.toNNReal θ
  rw [heq]
  refine measurable_prod_of_rightContinuous_real (fun ω s ↦ ?_) (fun s ↦ ?_)
  · have hsp := (isCadlag_splicePath ξ (hY_cad ω) (hY0 ω)).isRightContinuous
      ((s.toNNReal : ℝ) + (θ : ℝ))
    have hcont : Continuous fun u : ℝ ↦ (u.toNNReal : ℝ) + (θ : ℝ) :=
      (NNReal.continuous_coe.comp continuous_real_toNNReal).add continuous_const
    by_cases hs : s < 0
    · have hev : (fun u : ℝ ↦ splicePath ξ (fun t ↦ Y t ω) ((u.toNNReal : ℝ) + (θ : ℝ))) =ᶠ[𝓝 s]
          fun _ ↦ splicePath ξ (fun t ↦ Y t ω) (θ : ℝ) := by
        refine Eventually.mono (Iio_mem_nhds hs) fun u hu ↦ ?_
        simp [Real.toNNReal_of_nonpos hu.le]
      rw [ContinuousWithinAt, Real.toNNReal_of_nonpos hs.le, NNReal.coe_zero, zero_add]
      exact (tendsto_const_nhds.congr' hev.symm).mono_left nhdsWithin_le_nhds
    · have hs0 : 0 ≤ s := not_lt.mp hs
      have hmaps : MapsTo (fun u : ℝ ↦ (u.toNNReal : ℝ) + (θ : ℝ))
          (Set.Ioi s) (Set.Ioi ((s.toNNReal : ℝ) + (θ : ℝ))) := fun u hu ↦ by
        have hu' : s < u := Set.mem_Ioi.mp hu
        dsimp only
        rw [Set.mem_Ioi, Real.coe_toNNReal u (hs0.trans_lt hu').le, Real.coe_toNNReal s hs0]
        linarith
      exact hsp.tendsto.comp (hcont.continuousWithinAt.tendsto_nhdsWithin hmaps)
  · by_cases hle : (s.toNNReal : ℝ) + (θ : ℝ) ≤ 0
    · simp_rw [splicePath_of_nonpos _ _ hle]
      exact measurable_const
    · have hpos := not_le.mp hle
      simp_rw [splicePath_of_pos _ _ hpos]
      exact hY_meas ⟨(s.toNNReal : ℝ) + (θ : ℝ), hpos.le⟩

private lemma measurable_segment_prod_nnreal {Ω : Type*} {m : MeasurableSpace Ω}
    (ξ : ExpCadlagPath n r) {Y : ℝ≥0 → Ω → Euc n}
    (hY_cad : ∀ ω, IsCadlag fun t : ℝ≥0 ↦ Y t ω)
    (hY0 : ∀ ω, Y 0 ω = ξ ⟨0, le_rfl⟩)
    (hY_meas : ∀ t : ℝ≥0, Measurable[m] (Y t)) :
    Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod m, cylindricalMeasurableSpace n r]
      (Function.uncurry fun (t : ℝ≥0) (ω : Ω) ↦ segment ξ (fun s ↦ Y s ω) t) := by
  have heq : (Function.uncurry fun (t : ℝ≥0) (ω : Ω) ↦ segment ξ (fun s ↦ Y s ω) t) =
      (fun p : ℝ × Ω ↦ segment ξ (fun s ↦ Y s p.2) p.1.toNNReal) ∘
        fun p : ℝ≥0 × Ω ↦ ((p.1 : ℝ), p.2) := by
    ext ⟨t, ω⟩; simp
  rw [heq]
  exact (measurable_segment_prod_real ξ hY_cad hY0 hY_meas).comp
    (NNReal.continuous_coe.measurable.prodMap measurable_id)

private lemma measurable_integral_drift_param {Ω : Type*} {m : MeasurableSpace Ω}
    {g : ExpCadlagPath n r → Euc n}
    (hg_meas : Measurable[cylindricalMeasurableSpace n r] g)
    (ξ : ExpCadlagPath n r) {Y : ℝ≥0 → Ω → Euc n}
    (hY_cad : ∀ ω, IsCadlag fun t : ℝ≥0 ↦ Y t ω)
    (hY0 : ∀ ω, Y 0 ω = ξ ⟨0, le_rfl⟩)
    (hY_meas : ∀ t : ℝ≥0, Measurable[m] (Y t)) (t : ℝ≥0) :
    Measurable[m] fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), g (segment ξ (fun u ↦ Y u ω) s.toNNReal) := by
  let F : ℝ × Ω → Euc n := fun p ↦
    if 0 ≤ p.1 ∧ p.1 ≤ (t : ℝ) then g (segment ξ (fun u ↦ Y u p.2) p.1.toNNReal) else 0
  have hF_m : Measurable[(inferInstance : MeasurableSpace ℝ).prod m] F :=
    Measurable.ite
      (measurableSet_Icc.preimage (measurable_fst (α := ℝ) (β := Ω)))
      (hg_meas.comp (measurable_segment_prod_real ξ hY_cad hY0 hY_meas))
      measurable_const
  have hint_m : Measurable[m] fun ω ↦ ∫ s : ℝ, F (s, ω) :=
    (StronglyMeasurable.integral_prod_left (f := fun s ω ↦ F (s, ω)) (μ := volume)
      hF_m.stronglyMeasurable).measurable
  have heq : (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), g (segment ξ (fun u ↦ Y u ω) s.toNNReal)) =
      fun ω ↦ ∫ s : ℝ, F (s, ω) := by
    funext ω
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    have h_ind : (fun s : ℝ ↦ F (s, ω)) =
        (Set.Icc (0 : ℝ) (t : ℝ)).indicator
          fun s ↦ g (segment ξ (fun u ↦ Y u ω) s.toNNReal) := by
      funext s; simp [F, Set.indicator]
    rw [h_ind, integral_indicator measurableSet_Icc]
    exact setIntegral_congr_set Ioc_ae_eq_Icc
  rw [heq]
  exact hint_m

private lemma isCadlag_piecewise_tail {T : ℝ≥0} {Y₀ Z : ℝ≥0 → Euc n}
    (hY₀ : IsCadlag Y₀) (hZ : IsCadlag Z) (hmatch : Z T = Y₀ T) :
    IsCadlag (fun s : ℝ≥0 ↦ if s ≤ T then Y₀ s else Z s) where
  isRightContinuous t := by
    rcases lt_or_ge t T with hlt | hge
    · have hev : (fun s : ℝ≥0 ↦ if s ≤ T then Y₀ s else Z s) =ᶠ[𝓝 t] Y₀ :=
        Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦ by simp only [hs.le, ↓reduceIte]
      rw [ContinuousWithinAt]; simp only [hlt.le, ↓reduceIte]
      exact (hY₀.isRightContinuous t).congr' (hev.filter_mono nhdsWithin_le_nhds).symm
    · have hval : (if t ≤ T then Y₀ t else Z t) = Z t := by
        rcases eq_or_lt_of_le hge with rfl | hgt
        · simp [hmatch]
        · simp only [not_le.mpr hgt, ↓reduceIte]
      have hev : (fun s : ℝ≥0 ↦ if s ≤ T then Y₀ s else Z s) =ᶠ[𝓝[Set.Ioi t] t] Z :=
        Eventually.mono self_mem_nhdsWithin fun s hs ↦ by
          simp only [not_le.mpr (hge.trans_lt hs), ↓reduceIte]
      rw [ContinuousWithinAt, hval]
      exact (hZ.isRightContinuous t).congr' hev.symm
  tendsto_nhdsLT t := by
    rcases le_or_gt t T with hle | hgt
    · obtain ⟨l, hl⟩ := hY₀.tendsto_nhdsLT t
      refine ⟨l, hl.congr' (Eventually.mono self_mem_nhdsWithin fun s hs ↦ ?_)⟩
      simp only [hs.le.trans hle, ↓reduceIte]
    · obtain ⟨l, hl⟩ := hZ.tendsto_nhdsLT t
      refine ⟨l, hl.congr' (Eventually.mono (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)) fun s hs ↦ ?_)⟩
      simp only [not_le.mpr hs, ↓reduceIte]

private lemma isCadlag_bochner_integral_drift (hr : 0 < r) {g : ExpCadlagPath n r → Euc n}
    (hg : IsLocalLipschitzDrift r g) (hg_meas : Measurable[cylindricalMeasurableSpace n r] g)
    (ξ : ExpCadlagPath n r) {y : ℝ≥0 → Euc n} (hy : IsCadlag y)
    (hy0 : y 0 = ξ ⟨0, le_rfl⟩) :
    Continuous fun s : ℝ≥0 ↦ ∫ u in (0 : ℝ)..(s : ℝ), g (segment ξ y u.toNNReal) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  obtain ⟨_, C, _, _, _, hC⟩ := bddAbove_norm_drift_segment hr hg ξ hy hy0 (s + 1)
  have hint_s1 := intervalIntegrable_drift_segment hr hg hg_meas ξ hy hy0 (s + 1)
  refine ⟨min 1 (ε / (C + 1)), lt_min zero_lt_one (div_pos hε (by positivity)), fun s' hs' ↦ ?_⟩
  rw [NNReal.dist_eq] at hs'
  have hs'_le : s' ≤ s + 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
    linarith [(abs_lt.mp (lt_of_lt_of_le hs' (min_le_left _ _))).2]
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2
  have hs1_0 : (0 : ℝ) ≤ ((s + 1 : ℝ≥0) : ℝ) := (s + 1).2
  have hs'_0 : (0 : ℝ) ≤ (s' : ℝ) := s'.2
  have hss1 : (s : ℝ) ≤ ((s + 1 : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr le_self_add
  have hss'_le : (s' : ℝ) ≤ ((s + 1 : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr hs'_le
  have hsub : (∫ u in (0 : ℝ)..(s' : ℝ), g (segment ξ y u.toNNReal)) -
      (∫ u in (0 : ℝ)..(s : ℝ), g (segment ξ y u.toNNReal)) =
      ∫ u in (s : ℝ)..(s' : ℝ), g (segment ξ y u.toNNReal) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_s1.mono_set (by
        rw [Set.uIcc_of_le hs0, Set.uIcc_of_le hs1_0]
        exact Set.Icc_subset_Icc le_rfl hss1))
      (hint_s1.mono_set (by
        rw [Set.uIcc_of_le hs1_0]
        exact Set.uIcc_subset_Icc ⟨hs0, hss1⟩ ⟨hs'_0, hss'_le⟩))]
    abel_nf
  rw [dist_eq_norm, hsub]
  have hn : ‖∫ u in (s : ℝ)..(s' : ℝ), g (segment ξ y u.toNNReal)‖ ≤
      C * |(s' : ℝ) - (s : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
    have hu_le : u ≤ ((s + 1 : ℝ≥0) : ℝ) := by
      rcases le_total (s : ℝ) (s' : ℝ) with hle | hle
      · rw [Set.uIoc_of_le hle] at hu; exact hu.2.trans (NNReal.coe_le_coe.mpr hs'_le)
      · rw [Set.uIoc_comm, Set.uIoc_of_le hle] at hu
        exact hu.2.trans (NNReal.coe_le_coe.mpr le_self_add)
    exact hC u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hu_le)
  have hlt2 := lt_of_lt_of_le hs' (min_le_right _ _)
  calc ‖∫ u in (s : ℝ)..(s' : ℝ), g (segment ξ y u.toNNReal)‖
      ≤ C * |(s' : ℝ) - (s : ℝ)| := hn
    _ ≤ (C + 1) * |(s' : ℝ) - (s : ℝ)| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hlt2 (by positivity)
    _ = ε := by field_simp [show C + 1 ≠ 0 by positivity]

private lemma measurable_forcedDelaySol_of_lipschitz {Ω : Type*} {m : MeasurableSpace Ω}
    (hr : 0 < r) {g : ExpCadlagPath n r → Euc n}
    (hg_meas : Measurable[cylindricalMeasurableSpace n r] g) {L : ℝ≥0}
    (hg_lip : ∀ φ ψ : ExpCadlagPath n r, ‖g φ - g ψ‖ ≤ (L : ℝ) * ‖φ - ψ‖)
    (ξ : ExpCadlagPath n r) {W : ℝ≥0 → Ω → Euc n}
    (hW_cad : ∀ ω, IsCadlag fun t : ℝ≥0 ↦ W t ω)
    (hW0 : ∀ ω, W 0 ω = 0)
    (hW_meas : ∀ t : ℝ≥0, Measurable[m] (W t))
    {Y : ℝ≥0 → Ω → Euc n}
    (hY_sol : ∀ ω, IsForcedDelaySol g ξ (fun t ↦ W t ω) (fun t ↦ Y t ω))
    (t : ℝ≥0) :
    Measurable[m] (Y t) := by
  have hg_loc := isLocalLipschitz_of_globalLipschitz (r := r) hg_lip
  let δ_real : ℝ := min (1 / r) (1 / (2 * ((L : ℝ) + 1) * Real.exp 1))
  have hδ_pos_r : 0 < δ_real := lt_min (one_div_pos.mpr hr) (by positivity)
  let δ : ℝ≥0 := ⟨δ_real, hδ_pos_r.le⟩
  have hδ_pos : 0 < δ := hδ_pos_r
  have hrδ : r * (δ : ℝ) ≤ 1 := by
    calc r * (δ : ℝ) ≤ r * (1 / r) := mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le
      _ = 1 := mul_one_div_cancel hr.ne'
  have hLδ : ((L : ℝ) + 1) * Real.exp 1 * (δ : ℝ) ≤ 1 / 2 := by
    have h1 : (δ : ℝ) ≤ 1 / (2 * ((L : ℝ) + 1) * Real.exp 1) := min_le_right _ _
    calc ((L : ℝ) + 1) * Real.exp 1 * (δ : ℝ)
        ≤ ((L : ℝ) + 1) * Real.exp 1 * (1 / (2 * ((L : ℝ) + 1) * Real.exp 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 2 := by field_simp [show (L : ℝ) + 1 ≠ 0 by positivity, (Real.exp_pos 1).ne']
  have hind : ∀ k : ℕ, ∀ s ≤ k • δ, Measurable[m] (Y s) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hs0 : s = 0 := le_antisymm (by simpa using hs) zero_le
      subst hs0
      have heq : Y 0 = fun _ ↦ ξ ⟨0, le_rfl⟩ := funext fun ω ↦ (hY_sol ω).at_zero (hW0 ω)
      rw [heq]; exact measurable_const
    | succ k ih =>
      intro s hs
      rcases le_or_gt s (k • δ) with hle | hgt
      · exact ih s hle
      · let T : ℝ≥0 := k • δ
        let iter : ℕ → ℝ≥0 → Ω → Euc n := Nat.rec
          (fun q ω ↦ if q ≤ T then Y q ω else Y T ω + (W q ω - W T ω))
          (fun _ prev q ω ↦ if q ≤ T then Y q ω else
            Y T ω +
              ((∫ u in (0 : ℝ)..(q : ℝ), g (segment ξ (fun v ↦ prev v ω) u.toNNReal)) -
               (∫ u in (0 : ℝ)..(T : ℝ), g (segment ξ (fun v ↦ prev v ω) u.toNNReal))) +
              (W q ω - W T ω))
        have hiter_le_T : ∀ j q ω, q ≤ T → iter j q ω = Y q ω := fun j q ω hq ↦ by
          cases j <;> simp [iter, hq]
        have hiter_cad : ∀ j ω, IsCadlag fun q : ℝ≥0 ↦ iter j q ω := by
          intro j
          induction j with
          | zero =>
            intro ω
            exact isCadlag_piecewise_tail (hY_sol ω).1
              (IsCadlag.const.add ((hW_cad ω).sub IsCadlag.const)) (by simp)
          | succ j ih_j =>
            intro ω
            have h0 : iter j 0 ω = ξ ⟨0, le_rfl⟩ := by
              rw [hiter_le_T j 0 ω zero_le]; exact (hY_sol ω).at_zero (hW0 ω)
            have hc := isCadlag_bochner_integral_drift hr hg_loc hg_meas ξ (ih_j ω) h0
            exact isCadlag_piecewise_tail (hY_sol ω).1
              ((IsCadlag.const.add (hc.isCadlag.sub IsCadlag.const)).add
                ((hW_cad ω).sub IsCadlag.const))
              (by simp)
        have hiter0 : ∀ j ω, iter j 0 ω = ξ ⟨0, le_rfl⟩ := fun j ω ↦ by
          rw [hiter_le_T j 0 ω zero_le]; exact (hY_sol ω).at_zero (hW0 ω)
        have hiter_m : ∀ j q, Measurable[m] (iter j q) := by
          intro j
          induction j with
          | zero =>
            intro q
            change Measurable[m] (fun ω ↦ if q ≤ T then Y q ω else Y T ω + (W q ω - W T ω))
            split_ifs with hq
            · exact ih q hq
            · exact (ih T le_rfl).add ((hW_meas q).sub (hW_meas T))
          | succ j ih_j =>
            intro q; dsimp only [iter]; split_ifs with hq
            · exact ih q hq
            · exact ((ih T le_rfl).add
                ((measurable_integral_drift_param hg_meas ξ
                    (hiter_cad j) (hiter0 j) ih_j q).sub
                  (measurable_integral_drift_param hg_meas ξ
                    (hiter_cad j) (hiter0 j) ih_j T))).add
                ((hW_meas q).sub (hW_meas T))
        let I_T : Set ℝ≥0 := Set.Icc T (T + δ)
        have hstep_contr : ∀ j ω,
            sSup ((fun q : ℝ≥0 ↦ ‖iter (j + 1) q ω - Y q ω‖) '' I_T) ≤
              (1 / 2 : ℝ) * sSup ((fun q : ℝ≥0 ↦ ‖iter j q ω - Y q ω‖) '' I_T) := by
          intro j ω
          let M := sSup ((fun q : ℝ≥0 ↦ ‖iter j q ω - Y q ω‖) '' I_T)
          have hbdd_M : BddAbove ((fun q : ℝ≥0 ↦ ‖iter j q ω - Y q ω‖) '' I_T) :=
            (isBounded_image_of_isCadlag_of_isCompact
              (((hiter_cad j ω).sub (hY_sol ω).1).continuous_comp continuous_norm)
              isCompact_Icc).bddAbove
          have hM_nn : 0 ≤ M :=
            (norm_nonneg _).trans (le_csSup hbdd_M ⟨T, ⟨le_rfl, le_self_add⟩, rfl⟩)
          refine csSup_le ⟨_, ⟨T, ⟨le_rfl, le_self_add⟩, rfl⟩⟩ ?_
          rintro _ ⟨q, hq, rfl⟩
          dsimp only
          by_cases hqT : q ≤ T
          · rw [hiter_le_T (j + 1) q ω hqT, sub_self, norm_zero]
            positivity
          · have hq_gt : T < q := not_le.mp hqT
            have hy0 : Y 0 ω = ξ ⟨0, le_rfl⟩ := (hY_sol ω).at_zero (hW0 ω)
            have hint1 := intervalIntegrable_drift_segment hr hg_loc hg_meas ξ
              (hiter_cad j ω) (hiter0 j ω) q
            have hint2 := intervalIntegrable_drift_segment hr hg_loc hg_meas ξ
              (hY_sol ω).1 hy0 q
            have hdiff : iter (j + 1) q ω - Y q ω =
                ∫ u in (T : ℝ)..(q : ℝ),
                  (g (segment ξ (fun v ↦ iter j v ω) u.toNNReal) -
                    g (segment ξ (fun v ↦ Y v ω) u.toNNReal)) := by
              have hYq : Y q ω = ξ ⟨0, le_rfl⟩ +
                  (∫ u in (0 : ℝ)..(q : ℝ), g (segment ξ (fun v ↦ Y v ω) u.toNNReal)) + W q ω :=
                (hY_sol ω).2 q
              have hYT : Y T ω = ξ ⟨0, le_rfl⟩ +
                  (∫ u in (0 : ℝ)..(T : ℝ), g (segment ξ (fun v ↦ Y v ω) u.toNNReal)) + W T ω :=
                (hY_sol ω).2 T
              have hiter_succ : iter (j + 1) q ω = Y T ω +
                  ((∫ u in (0 : ℝ)..(q : ℝ), g (segment ξ (fun v ↦ iter j v ω) u.toNNReal)) -
                   (∫ u in (0 : ℝ)..(T : ℝ), g (segment ξ (fun v ↦ iter j v ω) u.toNNReal))) +
                  (W q ω - W T ω) := by
                simp only [iter, hqT, ↓reduceIte]
              rw [hiter_succ, hYq, hYT]
              have hT0 : (0 : ℝ) ≤ (T : ℝ) := T.2
              have hq0 : (0 : ℝ) ≤ (q : ℝ) := q.2
              have hTq : (T : ℝ) ≤ (q : ℝ) := hq_gt.le
              have hsub1 : (∫ u in (0 : ℝ)..(q : ℝ),
                    g (segment ξ (fun v ↦ iter j v ω) u.toNNReal)) -
                  (∫ u in (0 : ℝ)..(T : ℝ), g (segment ξ (fun v ↦ iter j v ω) u.toNNReal)) =
                  ∫ u in (T : ℝ)..(q : ℝ), g (segment ξ (fun v ↦ iter j v ω) u.toNNReal) := by
                rw [← intervalIntegral.integral_add_adjacent_intervals
                  (hint1.mono_set (by
                    rw [Set.uIcc_of_le hT0, Set.uIcc_of_le hq0]
                    exact Set.Icc_subset_Icc le_rfl hTq))
                  (hint1.mono_set (by
                    rw [Set.uIcc_of_le hTq, Set.uIcc_of_le hq0]
                    exact Set.Icc_subset_Icc hT0 le_rfl))]
                abel_nf
              have hsub2 : (∫ u in (0 : ℝ)..(q : ℝ), g (segment ξ (fun v ↦ Y v ω) u.toNNReal)) -
                  (∫ u in (0 : ℝ)..(T : ℝ), g (segment ξ (fun v ↦ Y v ω) u.toNNReal)) =
                  ∫ u in (T : ℝ)..(q : ℝ), g (segment ξ (fun v ↦ Y v ω) u.toNNReal) := by
                rw [← intervalIntegral.integral_add_adjacent_intervals
                  (hint2.mono_set (by
                    rw [Set.uIcc_of_le hT0, Set.uIcc_of_le hq0]
                    exact Set.Icc_subset_Icc le_rfl hTq))
                  (hint2.mono_set (by
                    rw [Set.uIcc_of_le hTq, Set.uIcc_of_le hq0]
                    exact Set.Icc_subset_Icc hT0 le_rfl))]
                abel_nf
              have hsub3 : (∫ u in (T : ℝ)..(q : ℝ),
                    g (segment ξ (fun v ↦ iter j v ω) u.toNNReal)) -
                  (∫ u in (T : ℝ)..(q : ℝ), g (segment ξ (fun v ↦ Y v ω) u.toNNReal)) =
                  ∫ u in (T : ℝ)..(q : ℝ),
                    (g (segment ξ (fun v ↦ iter j v ω) u.toNNReal) -
                      g (segment ξ (fun v ↦ Y v ω) u.toNNReal)) :=
                (intervalIntegral.integral_sub
                  (hint1.mono_set (by
                    rw [Set.uIcc_of_le hTq, Set.uIcc_of_le hq0]
                    exact Set.Icc_subset_Icc hT0 le_rfl))
                  (hint2.mono_set (by
                    rw [Set.uIcc_of_le hTq, Set.uIcc_of_le hq0]
                    exact Set.Icc_subset_Icc hT0 le_rfl))).symm
              rw [← hsub3, ← hsub1, ← hsub2]; abel_nf
            rw [hdiff]
            have hseg_b : ∀ u ∈ Set.uIoc (T : ℝ) (q : ℝ),
                ‖g (segment ξ (fun v ↦ iter j v ω) u.toNNReal) -
                  g (segment ξ (fun v ↦ Y v ω) u.toNNReal)‖ ≤
                  ((L : ℝ) * Real.exp 1) * M := by
              rw [Set.uIoc_of_le (NNReal.coe_le_coe.mpr hq_gt.le)]
              intro u hu
              have hu0 : 0 ≤ u := T.2.trans hu.1.le
              have hsq := norm_segment_sub_sq_le (hiter_cad j ω) (hY_sol ω).1
                (hiter0 j ω) hy0 u.toNNReal
              have hsup : sSup ((fun v : ℝ≥0 ↦ Real.exp (2 * r * (v : ℝ)) *
                  ‖iter j v ω - Y v ω‖ ^ 2) '' Set.Icc 0 u.toNNReal) ≤
                  Real.exp (2 * r * (u.toNNReal : ℝ)) * (Real.exp 1 * M) ^ 2 := by
                refine csSup_le ⟨_, ⟨0, ⟨le_rfl, u.toNNReal.2⟩, rfl⟩⟩ ?_
                rintro _ ⟨v, hv, rfl⟩
                dsimp only
                by_cases hvT : v ≤ T
                · rw [hiter_le_T j v ω hvT, sub_self, norm_zero, sq, mul_zero, mul_zero]
                  exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
                · have hv_gt : T < v := not_le.mp hvT
                  have hv_le_q : v ≤ q := hv.2.trans (Real.toNNReal_le_iff_le_coe.mpr hu.2)
                  have hv_mem : v ∈ I_T := ⟨hv_gt.le, hv_le_q.trans hq.2⟩
                  have hv_sub : (v : ℝ) - (T : ℝ) ≤ (δ : ℝ) := by
                    have h1 : (v : ℝ) ≤ (T : ℝ) + (δ : ℝ) := by
                      simpa [NNReal.coe_add] using NNReal.coe_le_coe.mpr hv_mem.2
                    linarith
                  have hexp_v : Real.exp (2 * r * ((v : ℝ) - (T : ℝ))) ≤ Real.exp 1 ^ 2 := by
                    rw [← Real.exp_nat_mul]
                    refine Real.exp_le_exp.mpr ?_
                    have h1 : 2 * r * ((v : ℝ) - (T : ℝ)) ≤ 2 * r * (δ : ℝ) :=
                      mul_le_mul_of_nonneg_left hv_sub (by positivity)
                    have h2 : 2 * r * (δ : ℝ) ≤ ↑(2 : ℕ) * 1 := by norm_num; linarith
                    exact h1.trans h2
                  have hexp_T : Real.exp (-2 * r * (T : ℝ)) * Real.exp (2 * r * (v : ℝ)) ≤
                      Real.exp 1 ^ 2 := by
                    rw [← Real.exp_add]
                    have heq : -2 * r * (T : ℝ) + 2 * r * (v : ℝ) =
                        2 * r * ((v : ℝ) - (T : ℝ)) := by ring
                    rw [heq]; exact hexp_v
                  have huT_exp :
                      Real.exp (-2 * r * (u.toNNReal : ℝ)) ≤ Real.exp (-2 * r * (T : ℝ)) := by
                    refine Real.exp_le_exp.mpr ?_
                    rw [Real.coe_toNNReal u hu0]; nlinarith [hu.1]
                  have hexp_uv : Real.exp (-2 * r * (u.toNNReal : ℝ)) *
                      Real.exp (2 * r * (v : ℝ)) ≤ Real.exp 1 ^ 2 :=
                    (mul_le_mul_of_nonneg_right huT_exp (Real.exp_pos _).le).trans hexp_T
                  have hexp_v_le : Real.exp (2 * r * (v : ℝ)) ≤
                      Real.exp (2 * r * (u.toNNReal : ℝ)) * Real.exp 1 ^ 2 := by
                    have hprod := mul_le_mul_of_nonneg_left hexp_uv
                      (Real.exp_pos (2 * r * (u.toNNReal : ℝ))).le
                    rw [← mul_assoc, ← Real.exp_add] at hprod
                    have h0 : 2 * r * (u.toNNReal : ℝ) + -2 * r * (u.toNNReal : ℝ) = 0 := by ring
                    rwa [h0, Real.exp_zero, one_mul] at hprod
                  have hdiff_v : ‖iter j v ω - Y v ω‖ ≤ M := le_csSup hbdd_M ⟨v, hv_mem, rfl⟩
                  calc Real.exp (2 * r * (v : ℝ)) * ‖iter j v ω - Y v ω‖ ^ 2
                      ≤ (Real.exp (2 * r * (u.toNNReal : ℝ)) * Real.exp 1 ^ 2) * M ^ 2 :=
                        mul_le_mul hexp_v_le (pow_le_pow_left₀ (norm_nonneg _) hdiff_v 2)
                          (sq_nonneg _) (by positivity)
                    _ = Real.exp (2 * r * (u.toNNReal : ℝ)) * (Real.exp 1 * M) ^ 2 := by ring
              have hseg_norm : ‖segment ξ (fun v ↦ iter j v ω) u.toNNReal -
                  segment ξ (fun v ↦ Y v ω) u.toNNReal‖ ≤ Real.exp 1 * M := by
                have hprod : ‖segment ξ (fun v ↦ iter j v ω) u.toNNReal -
                    segment ξ (fun v ↦ Y v ω) u.toNNReal‖ ^ 2 ≤ (Real.exp 1 * M) ^ 2 := by
                  calc ‖segment ξ (fun v ↦ iter j v ω) u.toNNReal -
                          segment ξ (fun v ↦ Y v ω) u.toNNReal‖ ^ 2
                      ≤ Real.exp (-2 * r * (u.toNNReal : ℝ)) *
                          (Real.exp (2 * r * (u.toNNReal : ℝ)) * (Real.exp 1 * M) ^ 2) :=
                        hsq.trans (mul_le_mul_of_nonneg_left hsup (Real.exp_pos _).le)
                    _ = (Real.exp 1 * M) ^ 2 := by
                        rw [← mul_assoc, ← Real.exp_add]
                        have h0 : -2 * r * (u.toNNReal : ℝ) + 2 * r * (u.toNNReal : ℝ) = 0 := by
                          ring
                        rw [h0, Real.exp_zero, one_mul]
                exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hprod
              calc ‖g (segment ξ (fun v ↦ iter j v ω) u.toNNReal) -
                      g (segment ξ (fun v ↦ Y v ω) u.toNNReal)‖
                  ≤ (L : ℝ) * ‖segment ξ (fun v ↦ iter j v ω) u.toNNReal -
                      segment ξ (fun v ↦ Y v ω) u.toNNReal‖ := hg_lip _ _
                _ ≤ (L : ℝ) * (Real.exp 1 * M) := mul_le_mul_of_nonneg_left hseg_norm L.2
                _ = ((L : ℝ) * Real.exp 1) * M := by ring
            have hq_sub_T : |(q : ℝ) - (T : ℝ)| ≤ (δ : ℝ) := by
              rw [abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hq_gt))]
              have h1 : (q : ℝ) ≤ (T : ℝ) + (δ : ℝ) := by
                simpa [NNReal.coe_add] using NNReal.coe_le_coe.mpr hq.2
              linarith
            calc ‖∫ u in (T : ℝ)..(q : ℝ),
                    (g (segment ξ (fun v ↦ iter j v ω) u.toNNReal) -
                      g (segment ξ (fun v ↦ Y v ω) u.toNNReal))‖
                ≤ (((L : ℝ) * Real.exp 1) * M) * |(q : ℝ) - (T : ℝ)| :=
                  intervalIntegral.norm_integral_le_of_norm_le_const hseg_b
              _ ≤ (((L : ℝ) * Real.exp 1) * M) * (δ : ℝ) :=
                  mul_le_mul_of_nonneg_left hq_sub_T (by positivity)
              _ ≤ (((L : ℝ) + 1) * Real.exp 1 * (δ : ℝ)) * M := by
                  have h1 : (L : ℝ) * Real.exp 1 * (δ : ℝ) ≤
                      ((L : ℝ) + 1) * Real.exp 1 * (δ : ℝ) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) δ.2
                  calc ((L : ℝ) * Real.exp 1 * M) * (δ : ℝ)
                      = ((L : ℝ) * Real.exp 1 * (δ : ℝ)) * M := by ring
                    _ ≤ (((L : ℝ) + 1) * Real.exp 1 * (δ : ℝ)) * M :=
                        mul_le_mul_of_nonneg_right h1 hM_nn
              _ ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_right hLδ hM_nn
        have hs_mem : s ∈ I_T := by
          refine ⟨hgt.le, ?_⟩
          simpa [T, succ_nsmul, add_mul] using hs
        have htend : Tendsto (fun j : ℕ ↦ iter j s) atTop (𝓝 (Y s)) := by
          rw [tendsto_pi_nhds]
          intro ω
          let M0 := sSup ((fun q : ℝ≥0 ↦ ‖iter 0 q ω - Y q ω‖) '' I_T)
          have hbdd0 : BddAbove ((fun q : ℝ≥0 ↦ ‖iter 0 q ω - Y q ω‖) '' I_T) :=
            (isBounded_image_of_isCadlag_of_isCompact
              (((hiter_cad 0 ω).sub (hY_sol ω).1).continuous_comp continuous_norm)
              isCompact_Icc).bddAbove
          have hM0_nn : 0 ≤ M0 :=
            (norm_nonneg _).trans (le_csSup hbdd0 ⟨T, ⟨le_rfl, le_self_add⟩, rfl⟩)
          have hgeom : ∀ j : ℕ,
              sSup ((fun q : ℝ≥0 ↦ ‖iter j q ω - Y q ω‖) '' I_T) ≤ (1 / 2 : ℝ) ^ j * M0 := by
            intro j
            induction j with
            | zero => simp [M0]
            | succ j ih_j =>
              calc sSup ((fun q : ℝ≥0 ↦ ‖iter (j + 1) q ω - Y q ω‖) '' I_T)
                  ≤ (1 / 2 : ℝ) * sSup ((fun q : ℝ≥0 ↦ ‖iter j q ω - Y q ω‖) '' I_T) :=
                    hstep_contr j ω
                _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * M0) :=
                    mul_le_mul_of_nonneg_left ih_j (by positivity)
                _ = (1 / 2 : ℝ) ^ (j + 1) * M0 := by rw [pow_succ']; ring
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : 0 < M0 + 1))
            (by norm_num : (1 / 2 : ℝ) < 1)
          refine ⟨J, fun j hj ↦ ?_⟩
          have hbdd_j : BddAbove ((fun q : ℝ≥0 ↦ ‖iter j q ω - Y q ω‖) '' I_T) :=
            (isBounded_image_of_isCadlag_of_isCompact
              (((hiter_cad j ω).sub (hY_sol ω).1).continuous_comp continuous_norm)
              isCompact_Icc).bddAbove
          rw [dist_eq_norm]
          calc ‖iter j s ω - Y s ω‖
              ≤ sSup ((fun q : ℝ≥0 ↦ ‖iter j q ω - Y q ω‖) '' I_T) :=
                le_csSup hbdd_j ⟨s, hs_mem, rfl⟩
            _ ≤ (1 / 2 : ℝ) ^ j * M0 := hgeom j
            _ ≤ (1 / 2 : ℝ) ^ J * M0 :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1) hj) hM0_nn
            _ ≤ (1 / 2 : ℝ) ^ J * (M0 + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ < (ε / (M0 + 1)) * (M0 + 1) := mul_lt_mul_of_pos_right hJ (by positivity)
            _ = ε := div_mul_cancel₀ ε (by positivity)
        exact measurable_of_tendsto_metrizable (fun j ↦ hiter_m j s) htend
  exact hind (Nat.floor ((t : ℝ) / (δ : ℝ)) + 1) t (by
    rw [← NNReal.coe_le_coe, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add_one]
    exact ((div_lt_iff₀ (show (0 : ℝ) < (δ : ℝ) from hδ_pos)).mp (Nat.lt_floor_add_one _)).le)

private lemma sSup_cadlag_Icc_eq_max_iSup_rat {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (T : ℝ≥0) :
    sSup (f '' Set.Icc 0 T) =
      max (f T) (⨆ q : {q : ℚ // 0 ≤ q ∧ (q : ℝ) ≤ (T : ℝ)},
        f ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2.1⟩) := by
  let Q := {q : ℚ // 0 ≤ q ∧ (q : ℝ) ≤ (T : ℝ)}
  have hQ_ne : Nonempty Q := ⟨⟨0, le_rfl, by exact_mod_cast T.2⟩⟩
  have hbdd_f : BddAbove (f '' Set.Icc 0 T) :=
    (isBounded_image_of_isCadlag_of_isCompact hf isCompact_Icc).bddAbove
  have hbdd_Q : BddAbove (Set.range fun q : Q ↦ f ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2.1⟩) := by
    refine ⟨sSup (f '' Set.Icc 0 T), ?_⟩
    rintro _ ⟨q, rfl⟩
    refine le_csSup hbdd_f ⟨⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2.1⟩, ?_, rfl⟩
    exact ⟨zero_le, NNReal.coe_le_coe.mp q.2.2⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨f T, ⟨T, ⟨zero_le, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hf.isRightContinuous u) ε hε
      let b : ℝ := min ((u : ℝ) + δ / 2) (T : ℝ)
      have hub : (u : ℝ) < b := lt_min (by linarith) (NNReal.coe_lt_coe.mpr hlt)
      obtain ⟨q, hqu, hqb⟩ := exists_rat_btwn hub
      have hq0 : 0 ≤ q := Rat.cast_nonneg.mp (u.2.trans hqu.le)
      have hqT : (q : ℝ) ≤ (T : ℝ) := hqb.le.trans (min_le_right _ _)
      let q_nn : ℝ≥0 := ⟨(q : ℝ), Rat.cast_nonneg.mpr hq0⟩
      have hq_gt_u : u < q_nn := NNReal.coe_lt_coe.mp hqu
      have hq_coe : (q_nn : ℝ) = (q : ℝ) := rfl
      have hq_dist : dist q_nn u < δ := by
        rw [NNReal.dist_eq, hq_coe, abs_of_pos (sub_pos.mpr hqu)]
        have : (q : ℝ) < (u : ℝ) + δ / 2 := hqb.trans_le (min_le_left _ _)
        linarith
      have hclose := hδ_lt hq_gt_u hq_dist
      rw [Real.dist_eq] at hclose
      have hq_le_sup : f q_nn ≤ ⨆ q' : Q, f ⟨(q'.1 : ℝ), Rat.cast_nonneg.mpr q'.2.1⟩ :=
        le_ciSup hbdd_Q ⟨q, hq0, hqT⟩
      linarith [(abs_lt.mp hclose).1]
  · refine max_le (le_csSup hbdd_f ⟨T, ⟨zero_le, le_rfl⟩, rfl⟩) ?_
    refine ciSup_le fun q ↦ le_csSup hbdd_f ?_
    exact ⟨⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2.1⟩, ⟨zero_le, NNReal.coe_le_coe.mp q.2.2⟩, rfl⟩

private lemma measurable_aprioriSegmentRadius {Ω : Type*} {m : MeasurableSpace Ω}
    {f : ExpCadlagPath n r → Euc n} (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hd : WeakDissipativeData r f) (ξ : ExpCadlagPath n r) {W : ℝ≥0 → Ω → Euc n}
    (hW_cad : ∀ ω, IsCadlag fun t : ℝ≥0 ↦ W t ω)
    (hW0 : ∀ ω, W 0 ω = 0)
    (hW_meas : ∀ t : ℝ≥0, Measurable[m] (W t)) (T : ℝ≥0) :
    Measurable[m] fun ω ↦ aprioriSegmentRadius r hd ξ (fun t ↦ W t ω) T := by
  have hsup_m : Measurable[m] fun ω ↦
      sSup ((fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖W u ω‖) '' Set.Icc 0 T) := by
    have hrew : (fun ω ↦
          sSup ((fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖W u ω‖) '' Set.Icc 0 T)) =
        fun ω ↦ max (Real.exp (r * (T : ℝ)) * ‖W T ω‖)
          (⨆ q : {q : ℚ // 0 ≤ q ∧ (q : ℝ) ≤ (T : ℝ)},
            Real.exp (r * (q.1 : ℝ)) * ‖W ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2.1⟩ ω‖) := by
      ext ω
      have hcad_ω : IsCadlag fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖W u ω‖ :=
        ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).isCadlag).mul
          ((hW_cad ω).continuous_comp continuous_norm)
      exact sSup_cadlag_Icc_eq_max_iSup_rat hcad_ω T
    rw [hrew]
    refine Measurable.max (measurable_const.mul (hW_meas T).norm) ?_
    exact Measurable.iSup fun q ↦ measurable_const.mul (hW_meas _).norm
  have hint_m : Measurable[m] fun ω ↦
      ∫ s in (0 : ℝ)..(T : ℝ),
        Real.exp (2 * r * s) *
          ‖f (segment (0 : ExpCadlagPath n r) (fun u ↦ W u ω) s.toNNReal)‖ ^ 2 := by
    let F : ℝ × Ω → ℝ := fun p ↦
      if 0 ≤ p.1 ∧ p.1 ≤ (T : ℝ) then
        Real.exp (2 * r * p.1) *
          ‖f (segment (0 : ExpCadlagPath n r) (fun u ↦ W u p.2) p.1.toNNReal)‖ ^ 2
      else 0
    have hF_m : Measurable[(inferInstance : MeasurableSpace ℝ).prod m] F :=
      Measurable.ite
        (measurableSet_Icc.preimage (measurable_fst (α := ℝ) (β := Ω)))
        ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
          ((continuous_norm.pow 2).measurable.comp (hf_meas.comp
            (measurable_segment_prod_real (0 : ExpCadlagPath n r) hW_cad hW0 hW_meas))))
        measurable_const
    have heq : (fun ω ↦ ∫ s in (0 : ℝ)..(T : ℝ),
          Real.exp (2 * r * s) *
            ‖f (segment (0 : ExpCadlagPath n r) (fun u ↦ W u ω) s.toNNReal)‖ ^ 2) =
        fun ω ↦ ∫ s : ℝ, F (s, ω) := by
      ext ω
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
      have h_ind : (fun s : ℝ ↦ F (s, ω)) =
          (Set.Icc (0 : ℝ) (T : ℝ)).indicator
            fun s ↦ Real.exp (2 * r * s) *
              ‖f (segment (0 : ExpCadlagPath n r) (fun u ↦ W u ω) s.toNNReal)‖ ^ 2 := by
        ext s; simp [F, Set.indicator]
      rw [h_ind, integral_indicator measurableSet_Icc]
      exact setIntegral_congr_set Ioc_ae_eq_Icc
    rw [heq]
    exact (StronglyMeasurable.integral_prod_left (f := fun s ω ↦ F (s, ω)) (μ := volume)
      hF_m.stronglyMeasurable).measurable
  have hB_m : Measurable[m] fun ω ↦ dissipativeEnergyBound r hd ξ (fun t ↦ W t ω) T := by
    rw [funext fun ω ↦ dissipativeEnergyBound_def r hd ξ (fun t ↦ W t ω) T]
    exact ((measurable_const.add measurable_const).add measurable_const).add
      (measurable_const.mul hint_m)
  rw [funext fun ω ↦ aprioriSegmentRadius_def r hd ξ (fun t ↦ W t ω) T]
  exact ((measurable_const.add
    (((measurable_const.mul hB_m).mul measurable_const).sqrt)).add
    (measurable_const.mul hsup_m))

private lemma measurable_forcedDelaySol_of_weakDissipative {Ω : Type*} {m : MeasurableSpace Ω}
    (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hd : WeakDissipativeData r f) (hstab : hd.IsStable) (ξ : ExpCadlagPath n r)
    {W : ℝ≥0 → Ω → Euc n}
    (hW_cad : ∀ ω, IsCadlag fun t : ℝ≥0 ↦ W t ω)
    (hW0 : ∀ ω, W 0 ω = 0)
    (hW_meas : ∀ t : ℝ≥0, Measurable[m] (W t)) (t : ℝ≥0) :
    Measurable[m] fun ω ↦ forcedDelaySol r f ξ (fun s ↦ W s ω) t := by
  let R_of : ℕ → ℝ := fun M ↦ (M : ℝ) + 1
  have hR_pos : ∀ M : ℕ, 0 < R_of M := fun M ↦ by dsimp only [R_of]; positivity
  let Y_tr : ℕ → ℝ≥0 → Ω → Euc n := fun M s ω ↦
    forcedDelaySol r (truncDrift f (R_of M) (hR_pos M).le) ξ (fun u ↦ W u ω) s
  have hY_tr_sol : ∀ M : ℕ, ∀ ω,
      IsForcedDelaySol (truncDrift f (R_of M) (hR_pos M).le) ξ (fun u ↦ W u ω)
        (fun s ↦ Y_tr M s ω) := by
    intro M ω
    obtain ⟨LM, hLM⟩ := exists_lipschitz_truncDrift hf (hR_pos M)
    have hex := exists_forcedDelaySol_of_lipschitz hr
      (measurable_truncDrift hf_meas (hR_pos M).le) hLM ξ (hW_cad ω) (hW0 ω)
    exact Classical.epsilon_spec hex
  have hY_tr_m : ∀ M : ℕ, ∀ s : ℝ≥0, Measurable[m] (Y_tr M s) := by
    intro M s
    obtain ⟨LM, hLM⟩ := exists_lipschitz_truncDrift hf (hR_pos M)
    exact measurable_forcedDelaySol_of_lipschitz hr
      (measurable_truncDrift hf_meas (hR_pos M).le) hLM ξ hW_cad hW0 hW_meas (hY_tr_sol M) s
  let k : ℕ := Nat.floor (t : ℝ) + 1
  have htk : t ≤ (k : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    dsimp only [k]; push_cast; exact (Nat.lt_floor_add_one (t : ℝ)).le
  let Rad : Ω → ℝ := fun ω ↦ aprioriSegmentRadius r hd ξ (fun s ↦ W s ω) (k : ℝ≥0) + 1
  have hRad_m : Measurable[m] Rad :=
    (measurable_aprioriSegmentRadius hf_meas hd ξ hW_cad hW0 hW_meas (k : ℝ≥0)).add
      measurable_const
  let idx : Ω → ℕ := fun ω ↦ Nat.ceil (Rad ω)
  have hidx_m : Measurable[m] idx := Nat.measurable_ceil.comp hRad_m
  have heq : (fun ω ↦ forcedDelaySol r f ξ (fun s ↦ W s ω) t) =
      fun ω ↦ Y_tr (idx ω) t ω := by
    funext ω
    let M := idx ω
    have hspec := forcedDelaySol_spec hr hf hf_meas hd hstab ξ (hW_cad ω) (hW0 ω)
    have hapr := (apriori_forcedDelaySol_le hr hf hf_meas hd hstab ξ (hW_cad ω) (hW0 ω)
      hspec.1 (T := (k : ℝ≥0)) (fun s _ ↦ hspec.2 s)).2
    have hRad_le : Rad ω ≤ R_of M := by
      dsimp only [R_of, M, idx]
      linarith [Nat.le_ceil (Rad ω)]
    have hsol_tr : ∀ s ≤ (k : ℝ≥0),
        forcedDelaySol r f ξ (fun u ↦ W u ω) s =
          ξ ⟨0, le_rfl⟩ +
            (∫ u in (0 : ℝ)..(s : ℝ),
              truncDrift f (R_of M) (hR_pos M).le
                (segment ξ (forcedDelaySol r f ξ (fun u ↦ W u ω)) u.toNNReal)) + W s ω := by
      intro s hs
      rw [hspec.2 s]
      congr 2
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg s),
        intervalIntegral.integral_of_le (NNReal.coe_nonneg s)]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hu_le : u.toNNReal ≤ (k : ℝ≥0) :=
        (Real.toNNReal_le_iff_le_coe.mpr hu.2).trans hs
      have hseg_le : ‖segment ξ (forcedDelaySol r f ξ (fun u ↦ W u ω)) u.toNNReal‖ ≤ R_of M := by
        calc ‖segment ξ (forcedDelaySol r f ξ (fun u ↦ W u ω)) u.toNNReal‖
            ≤ aprioriSegmentRadius r hd ξ (fun v ↦ W v ω) (k : ℝ≥0) := hapr u.toNNReal hu_le
          _ ≤ Rad ω := by dsimp only [Rad]; linarith
          _ ≤ R_of M := hRad_le
      rw [truncDrift_apply, pathRetract_eq_self (hR_pos M).le hseg_le]
    obtain ⟨LM, hLM⟩ := exists_lipschitz_truncDrift hf (hR_pos M)
    have htr_loc := isLocalLipschitz_of_globalLipschitz (r := r) hLM
    let g_tr := truncDrift f (R_of M) (hR_pos M).le
    have hg_tr_m : Measurable[cylindricalMeasurableSpace n r] g_tr :=
      measurable_truncDrift hf_meas (hR_pos M).le
    let y₁ : ℝ≥0 → Euc n := forcedDelaySol r f ξ (fun u ↦ W u ω)
    let y₂ : ℝ≥0 → Euc n := fun s ↦ Y_tr M s ω
    have hy₁0 : y₁ 0 = ξ ⟨0, le_rfl⟩ := hspec.at_zero (hW0 ω)
    have hy₂0 : y₂ 0 = ξ ⟨0, le_rfl⟩ := (hY_tr_sol M ω).at_zero (hW0 ω)
    let δs_real : ℝ := min (1 / r) (1 / (2 * ((LM : ℝ) + 1) * Real.exp 1))
    have hδs_pos_r : 0 < δs_real := lt_min (one_div_pos.mpr hr) (by positivity)
    let δs : ℝ≥0 := ⟨δs_real, hδs_pos_r.le⟩
    have hδs_pos : 0 < δs := hδs_pos_r
    have hrδs : r * (δs : ℝ) ≤ 1 := by
      calc r * (δs : ℝ) ≤ r * (1 / r) := mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le
        _ = 1 := mul_one_div_cancel hr.ne'
    have hLδs : ((LM : ℝ) + 1) * Real.exp 1 * (δs : ℝ) ≤ 1 / 2 := by
      have h1 : (δs : ℝ) ≤ 1 / (2 * ((LM : ℝ) + 1) * Real.exp 1) := min_le_right _ _
      calc ((LM : ℝ) + 1) * Real.exp 1 * (δs : ℝ)
          ≤ ((LM : ℝ) + 1) * Real.exp 1 * (1 / (2 * ((LM : ℝ) + 1) * Real.exp 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / 2 := by field_simp [show (LM : ℝ) + 1 ≠ 0 by positivity, (Real.exp_pos 1).ne']
    have huniq_step : ∀ m_step : ℕ, ∀ s ≤ (k : ℝ≥0), s ≤ m_step • δs → y₁ s = y₂ s := by
      intro m_step
      induction m_step with
      | zero =>
        intro s _ hs0
        have : s = 0 := le_antisymm (by simpa using hs0) zero_le
        subst this; exact hy₁0.trans hy₂0.symm
      | succ m_step ihm =>
        intro s hsk hs
        rcases le_or_gt s (m_step • δs) with hle | hgt
        · exact ihm s hsk hle
        · let T₀ : ℝ≥0 := m_step • δs
          have hs_add : s ≤ T₀ + δs := by
            simpa [T₀, succ_nsmul, add_mul] using hs
          have hT₀_le_min : T₀ ≤ min (T₀ + δs) (k : ℝ≥0) :=
            le_min (hgt.le.trans hs_add) (hgt.le.trans hsk)
          let J₀ : Set ℝ≥0 := Set.Icc T₀ (min (T₀ + δs) (k : ℝ≥0))
          have hbdd_J : BddAbove ((fun q : ℝ≥0 ↦ ‖y₁ q - y₂ q‖) '' J₀) :=
            (isBounded_image_of_isCadlag_of_isCompact
              ((hspec.1.sub (hY_tr_sol M ω).1).continuous_comp continuous_norm)
              isCompact_Icc).bddAbove
          let D : ℝ := sSup ((fun q : ℝ≥0 ↦ ‖y₁ q - y₂ q‖) '' J₀)
          have hD_nn : 0 ≤ D :=
            (norm_nonneg _).trans (le_csSup hbdd_J ⟨T₀, ⟨le_rfl, hT₀_le_min⟩, rfl⟩)
          have hs_mem_J : s ∈ J₀ := ⟨hgt.le, le_min hs_add hsk⟩
          have hD_le : D ≤ (1 / 2 : ℝ) * D := by
            refine csSup_le ⟨_, ⟨T₀, ⟨le_rfl, hT₀_le_min⟩, rfl⟩⟩ ?_
            rintro _ ⟨q, hq, rfl⟩
            dsimp only
            have hqk : q ≤ (k : ℝ≥0) := hq.2.trans (min_le_right _ _)
            have hq_add : q ≤ T₀ + δs := hq.2.trans (min_le_left _ _)
            by_cases hqT : q ≤ T₀
            · rw [ihm q hqk hqT, sub_self, norm_zero]
              positivity
            · have hq_gt : T₀ < q := not_le.mp hqT
              have hint1 := intervalIntegrable_drift_segment hr htr_loc hg_tr_m ξ hspec.1 hy₁0 q
              have hint2 := intervalIntegrable_drift_segment hr htr_loc hg_tr_m ξ
                (hY_tr_sol M ω).1 hy₂0 q
              have hdiff : y₁ q - y₂ q =
                  ∫ u in (T₀ : ℝ)..(q : ℝ),
                    (g_tr (segment ξ y₁ u.toNNReal) - g_tr (segment ξ y₂ u.toNNReal)) := by
                have hy₁q : y₁ q = ξ ⟨0, le_rfl⟩ +
                    (∫ u in (0 : ℝ)..(q : ℝ), g_tr (segment ξ y₁ u.toNNReal)) + W q ω :=
                  hsol_tr q hqk
                have hy₁T : y₁ T₀ = ξ ⟨0, le_rfl⟩ +
                    (∫ u in (0 : ℝ)..(T₀ : ℝ), g_tr (segment ξ y₁ u.toNNReal)) + W T₀ ω :=
                  hsol_tr T₀ (hgt.le.trans hsk)
                have hy₂q : y₂ q = ξ ⟨0, le_rfl⟩ +
                    (∫ u in (0 : ℝ)..(q : ℝ), g_tr (segment ξ y₂ u.toNNReal)) + W q ω :=
                  (hY_tr_sol M ω).2 q
                have hy₂T : y₂ T₀ = ξ ⟨0, le_rfl⟩ +
                    (∫ u in (0 : ℝ)..(T₀ : ℝ), g_tr (segment ξ y₂ u.toNNReal)) + W T₀ ω :=
                  (hY_tr_sol M ω).2 T₀
                have hy₁_sub : y₁ q - y₁ T₀ =
                    (∫ u in (0 : ℝ)..(q : ℝ), g_tr (segment ξ y₁ u.toNNReal)) -
                      (∫ u in (0 : ℝ)..(T₀ : ℝ), g_tr (segment ξ y₁ u.toNNReal)) +
                      (W q ω - W T₀ ω) := by
                  rw [hy₁q, hy₁T]; abel_nf
                have hy₂_sub : y₂ q - y₂ T₀ =
                    (∫ u in (0 : ℝ)..(q : ℝ), g_tr (segment ξ y₂ u.toNNReal)) -
                      (∫ u in (0 : ℝ)..(T₀ : ℝ), g_tr (segment ξ y₂ u.toNNReal)) +
                      (W q ω - W T₀ ω) := by
                  rw [hy₂q, hy₂T]; abel_nf
                have hT₀_eq : y₁ T₀ = y₂ T₀ := ihm T₀ (hgt.le.trans hsk) le_rfl
                have hT₀0 : (0 : ℝ) ≤ (T₀ : ℝ) := T₀.2
                have hq0 : (0 : ℝ) ≤ (q : ℝ) := q.2
                have hTq : (T₀ : ℝ) ≤ (q : ℝ) := hq_gt.le
                have hsub1 : (∫ u in (0 : ℝ)..(q : ℝ), g_tr (segment ξ y₁ u.toNNReal)) -
                    (∫ u in (0 : ℝ)..(T₀ : ℝ), g_tr (segment ξ y₁ u.toNNReal)) =
                    ∫ u in (T₀ : ℝ)..(q : ℝ), g_tr (segment ξ y₁ u.toNNReal) := by
                  rw [← intervalIntegral.integral_add_adjacent_intervals
                    (hint1.mono_set (by
                      rw [Set.uIcc_of_le hT₀0, Set.uIcc_of_le hq0]
                      exact Set.Icc_subset_Icc le_rfl hTq))
                    (hint1.mono_set (by
                      rw [Set.uIcc_of_le hTq, Set.uIcc_of_le hq0]
                      exact Set.Icc_subset_Icc hT₀0 le_rfl))]
                  dsimp only [g_tr, y₁]
                  abel_nf
                have hsub2 : (∫ u in (0 : ℝ)..(q : ℝ), g_tr (segment ξ y₂ u.toNNReal)) -
                    (∫ u in (0 : ℝ)..(T₀ : ℝ), g_tr (segment ξ y₂ u.toNNReal)) =
                    ∫ u in (T₀ : ℝ)..(q : ℝ), g_tr (segment ξ y₂ u.toNNReal) := by
                  rw [← intervalIntegral.integral_add_adjacent_intervals
                    (hint2.mono_set (by
                      rw [Set.uIcc_of_le hT₀0, Set.uIcc_of_le hq0]
                      exact Set.Icc_subset_Icc le_rfl hTq))
                    (hint2.mono_set (by
                      rw [Set.uIcc_of_le hTq, Set.uIcc_of_le hq0]
                      exact Set.Icc_subset_Icc hT₀0 le_rfl))]
                  dsimp only [g_tr, y₂]
                  abel_nf
                have hsub3 : (∫ u in (T₀ : ℝ)..(q : ℝ), g_tr (segment ξ y₁ u.toNNReal)) -
                    (∫ u in (T₀ : ℝ)..(q : ℝ), g_tr (segment ξ y₂ u.toNNReal)) =
                    ∫ u in (T₀ : ℝ)..(q : ℝ),
                      (g_tr (segment ξ y₁ u.toNNReal) - g_tr (segment ξ y₂ u.toNNReal)) :=
                  (intervalIntegral.integral_sub
                    (hint1.mono_set (by
                      rw [Set.uIcc_of_le hTq, Set.uIcc_of_le hq0]
                      exact Set.Icc_subset_Icc hT₀0 le_rfl))
                    (hint2.mono_set (by
                      rw [Set.uIcc_of_le hTq, Set.uIcc_of_le hq0]
                      exact Set.Icc_subset_Icc hT₀0 le_rfl))).symm
                have h0 : y₁ q - y₂ q = (y₁ q - y₁ T₀) - (y₂ q - y₂ T₀) := by
                  rw [hT₀_eq]; abel_nf
                rw [h0, hy₁_sub, hy₂_sub, ← hsub3, ← hsub1, ← hsub2]; abel_nf
              rw [hdiff]
              have hseg_b : ∀ u ∈ Set.uIoc (T₀ : ℝ) (q : ℝ),
                  ‖g_tr (segment ξ y₁ u.toNNReal) - g_tr (segment ξ y₂ u.toNNReal)‖ ≤
                    ((LM : ℝ) * Real.exp 1) * D := by
                rw [Set.uIoc_of_le (NNReal.coe_le_coe.mpr hq_gt.le)]
                intro u hu
                have hu0 : 0 ≤ u := T₀.2.trans hu.1.le
                have hsq := norm_segment_sub_sq_le hspec.1 (hY_tr_sol M ω).1 hy₁0 hy₂0 u.toNNReal
                have hsup : sSup ((fun v : ℝ≥0 ↦ Real.exp (2 * r * (v : ℝ)) *
                    ‖y₁ v - y₂ v‖ ^ 2) '' Set.Icc 0 u.toNNReal) ≤
                    Real.exp (2 * r * (u.toNNReal : ℝ)) * (Real.exp 1 * D) ^ 2 := by
                  refine csSup_le ⟨_, ⟨0, ⟨le_rfl, u.toNNReal.2⟩, rfl⟩⟩ ?_
                  rintro _ ⟨v, hv, rfl⟩
                  dsimp only
                  by_cases hvT : v ≤ T₀
                  · rw [ihm v (hvT.trans (hgt.le.trans hsk)) hvT, sub_self, norm_zero, sq,
                      mul_zero, mul_zero]
                    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
                  · have hv_gt : T₀ < v := not_le.mp hvT
                    have hv_le_q : v ≤ q := hv.2.trans (Real.toNNReal_le_iff_le_coe.mpr hu.2)
                    have hv_mem : v ∈ J₀ := ⟨hv_gt.le, hv_le_q.trans hq.2⟩
                    have hv_sub : (v : ℝ) - (T₀ : ℝ) ≤ (δs : ℝ) := by
                      have h1 : (v : ℝ) ≤ (T₀ : ℝ) + (δs : ℝ) := by
                        simpa [NNReal.coe_add] using
                          NNReal.coe_le_coe.mpr (hv_mem.2.trans (min_le_left _ _))
                      linarith
                    have hexp_v : Real.exp (2 * r * ((v : ℝ) - (T₀ : ℝ))) ≤ Real.exp 1 ^ 2 := by
                      rw [← Real.exp_nat_mul]
                      refine Real.exp_le_exp.mpr ?_
                      have h1 : 2 * r * ((v : ℝ) - (T₀ : ℝ)) ≤ 2 * r * (δs : ℝ) :=
                        mul_le_mul_of_nonneg_left hv_sub (by positivity)
                      have h2 : 2 * r * (δs : ℝ) ≤ ↑(2 : ℕ) * 1 := by norm_num; linarith
                      exact h1.trans h2
                    have hexp_T : Real.exp (-2 * r * (T₀ : ℝ)) * Real.exp (2 * r * (v : ℝ)) ≤
                        Real.exp 1 ^ 2 := by
                      rw [← Real.exp_add]
                      have heq : -2 * r * (T₀ : ℝ) + 2 * r * (v : ℝ) =
                          2 * r * ((v : ℝ) - (T₀ : ℝ)) := by ring
                      rw [heq]; exact hexp_v
                    have huT_exp :
                        Real.exp (-2 * r * (u.toNNReal : ℝ)) ≤ Real.exp (-2 * r * (T₀ : ℝ)) := by
                      refine Real.exp_le_exp.mpr ?_
                      rw [Real.coe_toNNReal u hu0]; nlinarith [hu.1]
                    have hexp_uv : Real.exp (-2 * r * (u.toNNReal : ℝ)) *
                        Real.exp (2 * r * (v : ℝ)) ≤ Real.exp 1 ^ 2 :=
                      (mul_le_mul_of_nonneg_right huT_exp (Real.exp_pos _).le).trans hexp_T
                    have hexp_v_le : Real.exp (2 * r * (v : ℝ)) ≤
                        Real.exp (2 * r * (u.toNNReal : ℝ)) * Real.exp 1 ^ 2 := by
                      have hprod := mul_le_mul_of_nonneg_left hexp_uv
                        (Real.exp_pos (2 * r * (u.toNNReal : ℝ))).le
                      rw [← mul_assoc, ← Real.exp_add] at hprod
                      have h0 : 2 * r * (u.toNNReal : ℝ) + -2 * r * (u.toNNReal : ℝ) = 0 := by ring
                      rwa [h0, Real.exp_zero, one_mul] at hprod
                    have hdiff_v : ‖y₁ v - y₂ v‖ ≤ D := le_csSup hbdd_J ⟨v, hv_mem, rfl⟩
                    calc Real.exp (2 * r * (v : ℝ)) * ‖y₁ v - y₂ v‖ ^ 2
                        ≤ (Real.exp (2 * r * (u.toNNReal : ℝ)) * Real.exp 1 ^ 2) * D ^ 2 :=
                          mul_le_mul hexp_v_le (pow_le_pow_left₀ (norm_nonneg _) hdiff_v 2)
                            (sq_nonneg _) (by positivity)
                      _ = Real.exp (2 * r * (u.toNNReal : ℝ)) * (Real.exp 1 * D) ^ 2 := by ring
                have hseg_norm : ‖segment ξ y₁ u.toNNReal - segment ξ y₂ u.toNNReal‖ ≤
                    Real.exp 1 * D := by
                  have hprod : ‖segment ξ y₁ u.toNNReal - segment ξ y₂ u.toNNReal‖ ^ 2 ≤
                      (Real.exp 1 * D) ^ 2 := by
                    calc ‖segment ξ y₁ u.toNNReal - segment ξ y₂ u.toNNReal‖ ^ 2
                        ≤ Real.exp (-2 * r * (u.toNNReal : ℝ)) *
                            (Real.exp (2 * r * (u.toNNReal : ℝ)) * (Real.exp 1 * D) ^ 2) :=
                          hsq.trans (mul_le_mul_of_nonneg_left hsup (Real.exp_pos _).le)
                      _ = (Real.exp 1 * D) ^ 2 := by
                          rw [← mul_assoc, ← Real.exp_add]
                          have h0 : -2 * r * (u.toNNReal : ℝ) + 2 * r * (u.toNNReal : ℝ) = 0 := by
                            ring
                          rw [h0, Real.exp_zero, one_mul]
                  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hprod
                calc ‖g_tr (segment ξ y₁ u.toNNReal) - g_tr (segment ξ y₂ u.toNNReal)‖
                    ≤ (LM : ℝ) * ‖segment ξ y₁ u.toNNReal - segment ξ y₂ u.toNNReal‖ := hLM _ _
                  _ ≤ (LM : ℝ) * (Real.exp 1 * D) := mul_le_mul_of_nonneg_left hseg_norm LM.2
                  _ = ((LM : ℝ) * Real.exp 1) * D := by ring
              have hq_sub_T : |(q : ℝ) - (T₀ : ℝ)| ≤ (δs : ℝ) := by
                rw [abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hq_gt))]
                have h1 : (q : ℝ) ≤ (T₀ : ℝ) + (δs : ℝ) := by
                  simpa [NNReal.coe_add] using NNReal.coe_le_coe.mpr hq_add
                linarith
              calc ‖∫ u in (T₀ : ℝ)..(q : ℝ),
                      (g_tr (segment ξ y₁ u.toNNReal) - g_tr (segment ξ y₂ u.toNNReal))‖
                  ≤ (((LM : ℝ) * Real.exp 1) * D) * |(q : ℝ) - (T₀ : ℝ)| :=
                    intervalIntegral.norm_integral_le_of_norm_le_const hseg_b
                _ ≤ (((LM : ℝ) * Real.exp 1) * D) * (δs : ℝ) :=
                    mul_le_mul_of_nonneg_left hq_sub_T (by positivity)
                _ ≤ (((LM : ℝ) + 1) * Real.exp 1 * (δs : ℝ)) * D := by
                    have h1 : (LM : ℝ) * Real.exp 1 * (δs : ℝ) ≤
                        ((LM : ℝ) + 1) * Real.exp 1 * (δs : ℝ) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) δs.2
                    calc ((LM : ℝ) * Real.exp 1 * D) * (δs : ℝ)
                        = ((LM : ℝ) * Real.exp 1 * (δs : ℝ)) * D := by ring
                      _ ≤ (((LM : ℝ) + 1) * Real.exp 1 * (δs : ℝ)) * D :=
                          mul_le_mul_of_nonneg_right h1 hD_nn
                _ ≤ (1 / 2 : ℝ) * D := mul_le_mul_of_nonneg_right hLδs hD_nn
          have hD_le0 : D ≤ 0 := by linarith
          have hs_norm0 : ‖y₁ s - y₂ s‖ ≤ 0 :=
            (le_csSup hbdd_J ⟨s, hs_mem_J, rfl⟩).trans hD_le0
          exact sub_eq_zero.mp (norm_le_zero_iff.mp hs_norm0)
    exact huniq_step (Nat.floor ((t : ℝ) / (δs : ℝ)) + 1) t htk (by
      rw [← NNReal.coe_le_coe, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add_one]
      exact ((div_lt_iff₀ (show (0 : ℝ) < (δs : ℝ) from hδs_pos)).mp (Nat.lt_floor_add_one _)).le)
  rw [heq]
  intro B hB
  have hpre : ((fun ω ↦ Y_tr (idx ω) t ω) ⁻¹' B) =
      ⋃ M : ℕ, ({ω | idx ω = M} ∩ (Y_tr M t ⁻¹' B)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨idx ω, rfl, h⟩, fun ⟨M, hM, h⟩ ↦ by rwa [hM]⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun M ↦
    ((measurableSet_singleton M).preimage hidx_m).inter (hY_tr_m M t hB)

end MeasurabilityHelpers

section SolutionMeasurability

variable {n : ℕ} {r : ℝ}

/-- Under `(H1)`, `(H2)`, and `hd.IsStable`, the small-jump SDDE solution $X^{\epsilon,\xi}$
is adapted to the small-jump $\sigma$-algebra `smallJumpSigma N ε` for every $\epsilon > 0$
and $\xi \in D_r$ (`arXiv:2509.01519`, Section 2, Theorem 2.1 proof). -/
theorem adapted_smallJumpSolution {Ω : Type*}
    {N : Ω → Measure (Euc n × ℝ≥0)} (ν : Measure (Euc n))
    (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hd : WeakDissipativeData r f) (hstab : hd.IsStable)
    {ε : ℝ} (hε : 0 < ε) (ξ : ExpCadlagPath n r) :
    IsAdaptedToSmallJump N ε (smallJumpSolution r f N ν ε ξ) := by
  intro t
  let _ : MeasurableSpace Ω := smallJumpSigma N ε
  exact measurable_segment_param ξ
    (fun ω ↦ (forcedDelaySol_spec hr hf hf_meas hd hstab ξ
      (isCadlag_smallJumpLevy N ν ε ω) (smallJumpLevy_zero N ν ε ω)).1)
    (fun ω ↦ (forcedDelaySol_spec hr hf hf_meas hd hstab ξ
      (isCadlag_smallJumpLevy N ν ε ω) (smallJumpLevy_zero N ν ε ω)).at_zero
      (smallJumpLevy_zero N ν ε ω))
    (measurable_forcedDelaySol_of_weakDissipative hr hf hf_meas hd hstab ξ
      (isCadlag_smallJumpLevy N ν ε) (smallJumpLevy_zero N ν ε)
      (measurable_smallJumpLevy_smallJumpSigma N ν hε)) t

/-- Under `(H1)`, `(H2)`, and `hd.IsStable`, the full pure-jump SDDE solution
$(t, \omega) \mapsto x^\xi_t(\omega)$ is jointly measurable from
$\mathcal{B}([0, \infty)) \otimes \mathcal{F}$ into the cylindrical $\sigma$-algebra
`cylindricalMeasurableSpace n r` (`arXiv:2509.01519`, Sections 2–3). -/
theorem measurable_fullSolution {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Measure (Euc n × ℝ≥0)} (hN : Measurable N) (ν : Measure (Euc n))
    (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hd : WeakDissipativeData r f) (hstab : hd.IsStable)
    (ξ : ExpCadlagPath n r) :
    Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod ‹MeasurableSpace Ω›,
      cylindricalMeasurableSpace n r]
      (Function.uncurry (fullSolution r f N ν ξ)) := by
  exact measurable_segment_prod_nnreal ξ
    (fun ω ↦ (forcedDelaySol_spec hr hf hf_meas hd hstab ξ
      (isCadlag_levyProcess N ν ω) (levyProcess_zero N ν ω)).1)
    (fun ω ↦ (forcedDelaySol_spec hr hf hf_meas hd hstab ξ
      (isCadlag_levyProcess N ν ω) (levyProcess_zero N ν ω)).at_zero
      (levyProcess_zero N ν ω))
    (measurable_forcedDelaySol_of_weakDissipative hr hf hf_meas hd hstab ξ
      (isCadlag_levyProcess N ν) (levyProcess_zero N ν)
      (measurable_levyProcess hN ν))

end SolutionMeasurability

end Papers.arxiv_2509_01519
