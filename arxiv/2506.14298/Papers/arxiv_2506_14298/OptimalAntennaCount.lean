module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Yuanwei Liu,
   and Zhiguo Ding, "Capacity Characterization of Pinching-Antenna Systems", arXiv:2506.14298 (v1),
   https://arxiv.org/abs/2506.14298v1. Original paper copyright (c) 2025 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2506_14298.Downlink

/-!
# Non-Monotonicity in Antenna Count and Optimal Antenna Count (`arXiv:2506.14298`)

Formalization of Remark 6 in Section IV-C
(together with the corresponding uplink and downlink array-size discussions in Section I-B,
Section III-D-4, Section V, and Section VI):

1. **Non-monotonicity of capacity and OMA rate regions in $N \ge 1$**: because any admissible PASS
   configuration with positive transmit power achieves strictly positive rate pairs at $N = 1$
   while every uplink and downlink capacity, FDMA, and TDMA rate region shrinks uniformly toward
   $\{(0, 0)\}$ as $N \to \infty$ when $\Delta > 0$, increasing the number of pinching antennas
   $N$ does **not** monotonically expand any of these rate regions (`¬ MonotoneOn ... (Set.Ici 1)`),
   and for all sufficiently large $N$ the $N$-antenna region fails to contain the $N = 1$ region.
2. **Existence of an optimal finite antenna count $N^\star \ge 1$**: for any expanding bounded
   waveguide sequence (`IsExpandingWaveguideSeq c₀ c`) and for spacing-relaxed beamformers, there
   exists a finite antenna count $N^\star \ge 1$ attaining the strictly positive global maximum
   over $N \ge 1$ of the maximum achievable sum-rate (`maxAchievableSumRate`) across the uplink and
   downlink capacity, FDMA, and TDMA regions, as well as each user's maximum achievable individual
   rate (`maxAchievableUserRate`).

## Main declarations

- `maxAchievableSumRate`, `maxAchievableSumRate_def`, `maxAchievableUserRate`,
  `maxAchievableUserRate_def` (in `Papers.arxiv_2506_14298`).
- `not_monotoneOn_uplinkCapacityRegion`, `not_monotoneOn_multiPinchFDMARegion`,
  `not_monotoneOn_multiPinchTDMARegion`, `not_monotoneOn_spacingUplinkCapacityRegion`,
  `not_monotoneOn_spacingMultiPinchFDMARegion`, `not_monotoneOn_downlinkCapacityRegion`,
  `not_monotoneOn_multiPinchDownlinkFDMARegion`, `not_monotoneOn_multiPinchDownlinkTDMARegion`,
  `not_monotoneOn_spacingDownlinkCapacityRegion`,
  `not_monotoneOn_spacingMultiPinchDownlinkFDMARegion`.
- `exists_optimal_antenna_count_uplink_sumRate`,
  `exists_optimal_antenna_count_uplink_fdma_sumRate`,
  `exists_optimal_antenna_count_uplink_tdma_sumRate`,
  `exists_optimal_antenna_count_spacing_uplink_sumRate`,
  `exists_optimal_antenna_count_spacing_uplink_fdma_sumRate`,
  `exists_optimal_antenna_count_uplink_userRate`,
  `exists_optimal_antenna_count_spacing_uplink_userRate`,
  `exists_optimal_antenna_count_downlink_sumRate`,
  `exists_optimal_antenna_count_downlink_fdma_sumRate`,
  `exists_optimal_antenna_count_downlink_tdma_sumRate`,
  `exists_optimal_antenna_count_spacing_downlink_sumRate`,
  `exists_optimal_antenna_count_spacing_downlink_fdma_sumRate`,
  `exists_optimal_antenna_count_downlink_userRate`,
  `exists_optimal_antenna_count_spacing_downlink_userRate`,
  `remark6_benchConfig_nonvacuous`.

## Source correspondence

In `Manuscript.tex` (`arXiv:2506.14298v1`):
- Section IV-C, Remark 6 (`\label{Remark_Optimal_Antenna_Capacity_Region}`, lines 688–690; also
  Section I-B line 101, Section III-D-4 lines 542–543, Section V line 767, and Section VI
  line 794): `maxAchievableSumRate`, `maxAchievableUserRate`,
  `not_monotoneOn_uplinkCapacityRegion`, `not_monotoneOn_downlinkCapacityRegion`,
  `exists_optimal_antenna_count_uplink_sumRate`, `exists_optimal_antenna_count_downlink_sumRate`,
  and `remark6_benchConfig_nonvacuous`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_14298

open scoped Topology
open Filter

/-! ### Non-monotonicity in $N$ and existence of an optimal antenna count (Remark 6) -/

/-- Maximum achievable sum-rate $\sup_{(R_1, R_2) \in A} (R_1 + R_2)$ over a rate region `A`. -/
def maxAchievableSumRate (A : Set (ℝ × ℝ)) : ℝ :=
  sSup ((fun r : ℝ × ℝ ↦ r.1 + r.2) '' A)

/-- Definitional unfolding of `maxAchievableSumRate`. -/
lemma maxAchievableSumRate_def (A : Set (ℝ × ℝ)) :
    maxAchievableSumRate A = sSup ((fun r : ℝ × ℝ ↦ r.1 + r.2) '' A) := rfl

/-- Maximum achievable individual rate of user `k : Fin 2` over a rate region `A`. -/
def maxAchievableUserRate (k : Fin 2) (A : Set (ℝ × ℝ)) : ℝ :=
  sSup ((fun r : ℝ × ℝ ↦ if k = 0 then r.1 else r.2) '' A)

/-- Definitional unfolding of `maxAchievableUserRate`. -/
lemma maxAchievableUserRate_def (k : Fin 2) (A : Set (ℝ × ℝ)) :
    maxAchievableUserRate k A = sSup ((fun r : ℝ × ℝ ↦ if k = 0 then r.1 else r.2) '' A) := rfl

private lemma bddAbove_sum_of_subset_closedBall {A : Set (ℝ × ℝ)} {R : ℝ}
    (hball : A ⊆ Metric.closedBall (0 : ℝ × ℝ) R) :
    BddAbove ((fun r : ℝ × ℝ ↦ r.1 + r.2) '' A) := by
  refine ⟨2 * R, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have hmem := hball hr
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
  have h1 : r.1 ≤ R := (le_abs_self r.1).trans ((le_max_left _ _).trans hmem)
  have h2 : r.2 ≤ R := (le_abs_self r.2).trans ((le_max_right _ _).trans hmem)
  linarith

private lemma bddAbove_coord_of_subset_closedBall (k : Fin 2) {A : Set (ℝ × ℝ)} {R : ℝ}
    (hball : A ⊆ Metric.closedBall (0 : ℝ × ℝ) R) :
    BddAbove ((fun r : ℝ × ℝ ↦ if k = 0 then r.1 else r.2) '' A) := by
  refine ⟨R, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have hmem := hball hr
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
  split_ifs
  · exact (le_abs_self r.1).trans ((le_max_left _ _).trans hmem)
  · exact (le_abs_self r.2).trans ((le_max_right _ _).trans hmem)

private abbrev Remark6SeqProp (S : ℕ → Set (ℝ × ℝ)) : Prop :=
  (¬ MonotoneOn S (Set.Ici 1) ∧ ∀ᶠ N : ℕ in Filter.atTop, ¬ (S 1 ⊆ S N)) ∧
  (∃ NOpt ∈ Set.Ici 1, 0 < maxAchievableSumRate (S NOpt) ∧
    IsMaxOn (fun N : ℕ ↦ maxAchievableSumRate (S N)) (Set.Ici 1) NOpt) ∧
  (∀ k : Fin 2, ∃ NOpt ∈ Set.Ici 1, 0 < maxAchievableUserRate k (S NOpt) ∧
    IsMaxOn (fun N : ℕ ↦ maxAchievableUserRate k (S N)) (Set.Ici 1) NOpt)

private lemma remark6_region_seq_characterization {S : ℕ → Set (ℝ × ℝ)} {R : ℕ → ℝ}
    (h0 : ∀ N : ℕ, (0, 0) ∈ S N)
    (hr1 : ∃ r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧ r ∈ S 1)
    (hball : ∀ N : ℕ, S N ⊆ Metric.closedBall (0 : ℝ × ℝ) (R N))
    (htend : Filter.Tendsto R Filter.atTop (𝓝 0)) :
    Remark6SeqProp S := by
  obtain ⟨r₁, hr₁_1, hr₁_2, hr₁_mem⟩ := hr1
  have hr₁_norm : 0 < ‖r₁‖ := norm_pos_iff.mpr (fun h ↦ by simp [h] at hr₁_1)
  have hev_not_sub : ∀ᶠ N : ℕ in Filter.atTop, ¬ (S 1 ⊆ S N) := by
    filter_upwards [htend.eventually (Iio_mem_nhds hr₁_norm)] with N hRN hsub
    have hmem := hball N (hsub hr₁_mem)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    linarith [Set.mem_Iio.mp hRN]
  have hnot_mono : ¬ MonotoneOn S (Set.Ici 1) := by
    intro hmono
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev_not_sub
    exact hM (max 1 M) (le_max_right 1 M)
      (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_max_left 1 M)) (le_max_left 1 M))
  have hsum_pos : 0 < maxAchievableSumRate (S 1) := by
    have hle : r₁.1 + r₁.2 ≤ maxAchievableSumRate (S 1) :=
      le_csSup (bddAbove_sum_of_subset_closedBall (hball 1)) ⟨r₁, hr₁_mem, rfl⟩
    linarith
  have hsum_tend : Filter.Tendsto (fun N : ℕ ↦ maxAchievableSumRate (S N))
      Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using htend.const_mul 2) (fun N ↦ ?_) (fun N ↦ ?_)
    · rw [maxAchievableSumRate_def]
      exact le_csSup (bddAbove_sum_of_subset_closedBall (hball N)) ⟨(0, 0), h0 N, by simp⟩
    · refine csSup_le ⟨0, (0, 0), h0 N, by simp⟩ ?_
      rintro _ ⟨r, hr, rfl⟩
      have hmem := hball N hr
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
      have h1 : r.1 ≤ R N := (le_abs_self r.1).trans ((le_max_left _ _).trans hmem)
      have h2 : r.2 ≤ R N := (le_abs_self r.2).trans ((le_max_right _ _).trans hmem)
      linarith
  refine ⟨⟨hnot_mono, hev_not_sub⟩, exists_isMaxOn_Ici_of_tendsto_zero hsum_pos hsum_tend,
    fun k ↦ ?_⟩
  have hk_pos : 0 < maxAchievableUserRate k (S 1) := by
    have hle : (if k = 0 then r₁.1 else r₁.2) ≤ maxAchievableUserRate k (S 1) :=
      le_csSup (bddAbove_coord_of_subset_closedBall k (hball 1)) ⟨r₁, hr₁_mem, rfl⟩
    split_ifs at hle <;> linarith
  have hk_tend : Filter.Tendsto (fun N : ℕ ↦ maxAchievableUserRate k (S N))
      Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun N ↦ ?_) (fun N ↦ ?_)
    · rw [maxAchievableUserRate_def]
      exact le_csSup (bddAbove_coord_of_subset_closedBall k (hball N)) ⟨(0, 0), h0 N, by simp⟩
    · refine csSup_le ⟨0, (0, 0), h0 N, by simp⟩ ?_
      rintro _ ⟨r, hr, rfl⟩
      have hmem := hball N hr
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
      split_ifs
      · exact (le_abs_self r.1).trans ((le_max_left _ _).trans hmem)
      · exact (le_abs_self r.2).trans ((le_max_right _ _).trans hmem)
  exact exists_isMaxOn_Ici_of_tendsto_zero hk_pos hk_tend

private lemma asymptoticRateRadius_eq_of_isExpandingWaveguideSeq {c₀ : WaveguideConfig}
    {c : ℕ → WaveguideConfig} (hseq : IsExpandingWaveguideSeq c₀ c) (N : ℕ) (P₁ P₂ : ℝ) :
    asymptoticRateRadius (c N) N P₁ P₂ = asymptoticRateRadius c₀ N P₁ P₂ := by
  have hp := hseq.2.1 N
  have hsp : ∀ k : Fin 2,
      spacingArrayGainUpperBound (c N) N k = spacingArrayGainUpperBound c₀ N k := by
    intro k
    have hobj : ∀ q : Fin N → ℝ, arrayGainObjective (c N) q k = arrayGainObjective c₀ q k := by
      intro q
      rw [arrayGainObjective_def, arrayGainObjective_def, hp.1,
        WaveguideConfig.lateralDistSq_def, WaveguideConfig.lateralDistSq_def,
        WaveguideConfig.userY_def, WaveguideConfig.userY_def,
        WaveguideConfig.userX_def, WaveguideConfig.userX_def,
        hp.2.1, hp.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2]
    rw [spacingArrayGainUpperBound_def, spacingArrayGainUpperBound_def, hp.2.2.2.2.1]
    simp_rw [hobj]
  rw [asymptoticRateRadius_def, asymptoticRateRadius_def, hsp 0, hsp 1, hp.2.2.2.1]

private lemma exists_pos_rate_singlePinch_uplink (c : WaveguideConfig) (hc : c.IsAdmissible)
    (hne : {q : Fin 1 → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    ∃ r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      r ∈ multiPinchTDMARegion c 1 hc hne P₁ P₂ ∧
      r ∈ spacingMultiPinchFDMARegion c 1 P₁ P₂ := by
  obtain ⟨q₁, hq₁_feas, hq₁_sp, hq₁_pos⟩ := exists_singlePinch_normSq_effectiveChannel_pos c hc 0
  obtain ⟨q₂, hq₂_feas, hq₂_sp, hq₂_pos⟩ := exists_singlePinch_normSq_effectiveChannel_pos c hc 1
  have hrate₁_pos : 0 < perUserRate c P₁ q₁ 0 := by
    rw [perUserRate_def]
    exact Real.logb_pos (by norm_num) (by linarith [div_pos (mul_pos hP₁ hq₁_pos) hc.σSq_pos])
  have hrate₂_pos : 0 < perUserRate c P₂ q₂ 1 := by
    rw [perUserRate_def]
    exact Real.logb_pos (by norm_num) (by linarith [div_pos (mul_pos hP₂ hq₂_pos) hc.σSq_pos])
  set r₁ : ℝ := (1 / 2) * perUserRate c P₁ q₁ 0
  set r₂ : ℝ := (1 / 2) * perUserRate c P₂ q₂ 1
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₂_pos : 0 < r₂ := by positivity
  have hr_tdma_q : (r₁, r₂) ∈
      tdmaRegionOfEndpointRates (perUserRate c P₁ q₁ 0) (perUserRate c P₂ q₂ 1) := by
    rw [mem_tdmaRegionOfEndpointRates_iff]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hr₁_pos.le, le_rfl, hr₂_pos.le,
      by dsimp only [r₂]; linarith⟩
  have hr_tdma : (r₁, r₂) ∈ multiPinchTDMARegion c 1 hc hne P₁ P₂ := by
    rw [multiPinchTDMARegion_def, mem_tdmaRegionOfEndpointRates_iff]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hr₁_pos.le,
      mul_le_mul_of_nonneg_left (perUserRate_le_maxGainBeamformer c hc hne hP₁.le 0 hq₁_feas)
        (by norm_num), hr₂_pos.le, ?_⟩
    have hhalf : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hhalf]
    exact mul_le_mul_of_nonneg_left (perUserRate_le_maxGainBeamformer c hc hne hP₂.le 1 hq₂_feas)
      (by norm_num)
  have hr_sp_fdma : (r₁, r₂) ∈ spacingMultiPinchFDMARegion c 1 P₁ P₂ :=
    tdmaRegionOfEndpointRates_subset_convexHull_fdma c hP₁.le hP₂.le hc.σSq_pos
      {q : Fin 1 → ℝ | IsSpacingFeasible c.Δ q} hq₁_sp hq₂_sp hr_tdma_q
  exact ⟨(r₁, r₂), hr₁_pos, hr₂_pos, hr_tdma, hr_sp_fdma⟩

private lemma exists_pos_rate_singlePinch_downlink (c : WaveguideConfig) (hc : c.IsAdmissible)
    (hne : {q : Fin 1 → ℝ | IsFeasibleBeamformer c q}.Nonempty) {P : ℝ} (hP : 0 < P) :
    ∃ r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      r ∈ multiPinchDownlinkTDMARegion c 1 hc hne P ∧
      r ∈ spacingMultiPinchDownlinkFDMARegion c 1 P := by
  obtain ⟨r, hr1, hr2, htdma, hsp_fdma⟩ :=
    exists_pos_rate_singlePinch_uplink c hc hne (half_pos hP) (half_pos hP)
  refine ⟨r, hr1, hr2, ?_, ?_⟩
  · rw [multiPinchDownlinkTDMARegion_def]
    exact subset_convexHull ℝ _
      ((mem_downlinkPowerUnion_iff P _ r).mpr
        ⟨P / 2, P / 2, (half_pos hP).le, (half_pos hP).le, add_halves P, htdma⟩)
  · rw [spacingMultiPinchDownlinkFDMARegion_def]
    exact subset_convexHull ℝ _
      ((mem_downlinkPowerUnion_iff P _ r).mpr
        ⟨P / 2, P / 2, (half_pos hP).le, (half_pos hP).le, add_halves P, hsp_fdma⟩)

private lemma remark6_uplink_bundle (c₀ : WaveguideConfig) (c : ℕ → WaveguideConfig)
    (hseq : IsExpandingWaveguideSeq c₀ c) (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ)
    {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    let R := fun N ↦ asymptoticRateRadius c₀ N P₁ P₂
    (∀ N, uplinkCapacityRegion (c N) N P₁ P₂ ⊆ Metric.closedBall 0 (R N)) ∧
    Filter.Tendsto R Filter.atTop (𝓝 0) ∧
    (∃ r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      r ∈ multiPinchTDMARegion (c 1) 1 (hseq.1 1) (hseq.2.2 1) P₁ P₂) := by
  refine ⟨fun N ↦ ?_, tendsto_asymptoticRateRadius_zero c₀ hc₀ hΔ P₁ P₂, ?_⟩
  · dsimp only
    rw [← asymptoticRateRadius_eq_of_isExpandingWaveguideSeq hseq N P₁ P₂]
    exact uplinkCapacityRegion_subset_closedBall_asymptoticRateRadius (c N) N (hseq.1 N)
      hP₁.le hP₂.le
  · obtain ⟨r, hr1, hr2, htdma, _⟩ :=
      exists_pos_rate_singlePinch_uplink (c 1) (hseq.1 1) (hseq.2.2 1) hP₁ hP₂
    exact ⟨r, hr1, hr2, htdma⟩

private lemma remark6_downlink_bundle (c₀ : WaveguideConfig) (c : ℕ → WaveguideConfig)
    (hseq : IsExpandingWaveguideSeq c₀ c) (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ)
    {P : ℝ} (hP : 0 < P) :
    let R := fun N ↦ asymptoticRateRadius c₀ N P P
    (∀ N, downlinkCapacityRegion (c N) N P ⊆ Metric.closedBall 0 (R N)) ∧
    Filter.Tendsto R Filter.atTop (𝓝 0) ∧
    (∃ r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      r ∈ multiPinchDownlinkTDMARegion (c 1) 1 (hseq.1 1) (hseq.2.2 1) P) := by
  refine ⟨fun N ↦ ?_, tendsto_asymptoticRateRadius_zero c₀ hc₀ hΔ P P, ?_⟩
  · dsimp only
    rw [← asymptoticRateRadius_eq_of_isExpandingWaveguideSeq hseq N P P]
    exact downlinkCapacityRegion_subset_closedBall_asymptoticRateRadius (c N) N (hseq.1 N) hP.le
  · obtain ⟨r, hr1, hr2, hdl_tdma, _⟩ :=
      exists_pos_rate_singlePinch_downlink (c 1) (hseq.1 1) (hseq.2.2 1) hP
    exact ⟨r, hr1, hr2, hdl_tdma⟩

private lemma remark6_spacing_uplink_bundle (c₀ : WaveguideConfig) (hc₀ : c₀.IsAdmissible)
    (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    Filter.Tendsto (fun N ↦ asymptoticRateRadius c₀ N P₁ P₂) Filter.atTop (𝓝 0) ∧
    (∃ r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧ r ∈ spacingMultiPinchFDMARegion c₀ 1 P₁ P₂) := by
  refine ⟨tendsto_asymptoticRateRadius_zero c₀ hc₀ hΔ P₁ P₂, ?_⟩
  obtain ⟨q₀, hq₀, _, _⟩ := exists_singlePinch_normSq_effectiveChannel_pos c₀ hc₀ 0
  obtain ⟨r, hr1, hr2, _, hsp_fdma⟩ :=
    exists_pos_rate_singlePinch_uplink c₀ hc₀ ⟨q₀, hq₀⟩ hP₁ hP₂
  exact ⟨r, hr1, hr2, hsp_fdma⟩

private lemma remark6_spacing_downlink_bundle (c₀ : WaveguideConfig) (hc₀ : c₀.IsAdmissible)
    (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 < P) :
    Filter.Tendsto (fun N ↦ asymptoticRateRadius c₀ N P P) Filter.atTop (𝓝 0) ∧
    (∃ r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧ r ∈ spacingMultiPinchDownlinkFDMARegion c₀ 1 P) := by
  refine ⟨tendsto_asymptoticRateRadius_zero c₀ hc₀ hΔ P P, ?_⟩
  obtain ⟨q₀, hq₀, _, _⟩ := exists_singlePinch_normSq_effectiveChannel_pos c₀ hc₀ 0
  obtain ⟨r, hr1, hr2, _, hsp_dl_fdma⟩ :=
    exists_pos_rate_singlePinch_downlink c₀ hc₀ ⟨q₀, hq₀⟩ hP
  exact ⟨r, hr1, hr2, hsp_dl_fdma⟩

private lemma remark6_uplink_capacity_full (c₀ : WaveguideConfig) (c : ℕ → WaveguideConfig)
    (hseq : IsExpandingWaveguideSeq c₀ c) (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ)
    {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    Remark6SeqProp (fun N : ℕ ↦ uplinkCapacityRegion (c N) N P₁ P₂) := by
  obtain ⟨hball, htend, r, hr1, hr2, htdma⟩ := remark6_uplink_bundle c₀ c hseq hc₀ hΔ hP₁ hP₂
  have hchain := multiPinch_region_inclusion_chain (c 1) 1 (hseq.1 1) (hseq.2.2 1) hP₁.le hP₂.le
  exact remark6_region_seq_characterization
    (fun N ↦ zero_mem_uplinkCapacityRegion_of_isExpandingWaveguideSeq hseq N hP₁.le hP₂.le)
    ⟨r, hr1, hr2, hchain.2.1 (hchain.1 htdma)⟩ hball htend

private lemma remark6_downlink_capacity_full (c₀ : WaveguideConfig) (c : ℕ → WaveguideConfig)
    (hseq : IsExpandingWaveguideSeq c₀ c) (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ)
    {P : ℝ} (hP : 0 < P) :
    Remark6SeqProp (fun N : ℕ ↦ downlinkCapacityRegion (c N) N P) := by
  obtain ⟨hball, htend, r, hr1, hr2, hdl_tdma⟩ := remark6_downlink_bundle c₀ c hseq hc₀ hΔ hP
  have hchain := multiPinchDownlink_region_inclusion_chain (c 1) 1 (hseq.1 1) (hseq.2.2 1) P
  have hr_cap : r ∈ downlinkCapacityRegion (c 1) 1 P := by
    rw [← multiPinchDownlinkCapacityRegion_eq_downlinkCapacityRegion]
    exact hchain.2.1 (hchain.1 hdl_tdma)
  exact remark6_region_seq_characterization
    (fun N ↦ zero_mem_downlinkCapacityRegion _ N (hseq.2.2 N) hP.le (hseq.1 N).σSq_pos)
    ⟨r, hr1, hr2, hr_cap⟩ hball htend

private lemma remark6_spacing_uplink_capacity_full (c₀ : WaveguideConfig) (hc₀ : c₀.IsAdmissible)
    (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    Remark6SeqProp (fun N : ℕ ↦ spacingUplinkCapacityRegion c₀ N P₁ P₂) := by
  obtain ⟨htend, r, hr1, hr2, hsp_fdma⟩ := remark6_spacing_uplink_bundle c₀ hc₀ hΔ hP₁ hP₂
  exact remark6_region_seq_characterization
    (fun N ↦ zero_mem_spacingUplinkCapacityRegion c₀ N hc₀.Δ_nonneg hP₁.le hP₂.le hc₀.σSq_pos)
    ⟨r, hr1, hr2,
      spacingMultiPinchFDMARegion_subset_spacingUplinkCapacityRegion c₀ 1 hc₀ hP₁.le hP₂.le
        hsp_fdma⟩
    (fun N ↦ spacingUplinkCapacityRegion_subset_closedBall_asymptoticRateRadius c₀ N hc₀
      hP₁.le hP₂.le) htend

private lemma remark6_spacing_downlink_capacity_full (c₀ : WaveguideConfig) (hc₀ : c₀.IsAdmissible)
    (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 < P) :
    Remark6SeqProp (fun N : ℕ ↦ spacingDownlinkCapacityRegion c₀ N P) := by
  obtain ⟨htend, r, hr1, hr2, hsp_dl_fdma⟩ := remark6_spacing_downlink_bundle c₀ hc₀ hΔ hP
  exact remark6_region_seq_characterization
    (fun N ↦ zero_mem_spacingDownlinkCapacityRegion c₀ N hc₀.Δ_nonneg hP.le hc₀.σSq_pos)
    ⟨r, hr1, hr2,
      spacingMultiPinchDownlinkFDMARegion_subset_spacingDownlinkCapacityRegion c₀ 1 hc₀ P
        hsp_dl_fdma⟩
    (fun N ↦ spacingDownlinkCapacityRegion_subset_closedBall_asymptoticRateRadius c₀ N hc₀ hP.le)
    htend

/-- Remark 6 (uplink capacity): along any expanding waveguide sequence `c` with `0 < c₀.Δ` and
`0 < P₁, P₂`, `uplinkCapacityRegion` does not expand monotonically in $N \ge 1$ and eventually
fails to contain its $N = 1$ region. -/
theorem not_monotoneOn_uplinkCapacityRegion (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    ¬ MonotoneOn (fun N : ℕ ↦ uplinkCapacityRegion (c N) N P₁ P₂) (Set.Ici 1) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        ¬ (uplinkCapacityRegion (c 1) 1 P₁ P₂ ⊆ uplinkCapacityRegion (c N) N P₁ P₂) :=
  (remark6_uplink_capacity_full c₀ c hseq hc₀ hΔ hP₁ hP₂).1

/-- Remark 6 (uplink FDMA): along any expanding waveguide sequence `c`, `multiPinchFDMARegion` is
not monotone in $N \ge 1$ and eventually fails to contain its $N = 1$ region. -/
theorem not_monotoneOn_multiPinchFDMARegion (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    ¬ MonotoneOn (fun N : ℕ ↦ multiPinchFDMARegion (c N) N P₁ P₂) (Set.Ici 1) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        ¬ (multiPinchFDMARegion (c 1) 1 P₁ P₂ ⊆ multiPinchFDMARegion (c N) N P₁ P₂) := by
  obtain ⟨hball, htend, r, hr1, hr2, htdma⟩ := remark6_uplink_bundle c₀ c hseq hc₀ hΔ hP₁ hP₂
  exact (remark6_region_seq_characterization
    (fun N ↦ zero_mem_multiPinchFDMARegion _ N (hseq.2.2 N) hP₁.le hP₂.le (hseq.1 N).σSq_pos)
    ⟨r, hr1, hr2,
      multiPinchTDMARegion_subset_multiPinchFDMARegion _ 1 (hseq.1 1) (hseq.2.2 1)
        hP₁.le hP₂.le htdma⟩
    (fun N ↦ (multiPinchFDMARegion_subset_uplinkCapacityRegion _ N (hseq.1 N) hP₁.le hP₂.le).trans
      (hball N)) htend).1

/-- Remark 6 (uplink TDMA): along any expanding waveguide sequence `c`, `multiPinchTDMARegion` is
not monotone in $N \ge 1$ and eventually fails to contain its $N = 1$ region. -/
theorem not_monotoneOn_multiPinchTDMARegion (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    ¬ MonotoneOn (fun N : ℕ ↦ multiPinchTDMARegion (c N) N (hseq.1 N) (hseq.2.2 N) P₁ P₂)
        (Set.Ici 1) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        ¬ (multiPinchTDMARegion (c 1) 1 (hseq.1 1) (hseq.2.2 1) P₁ P₂ ⊆
          multiPinchTDMARegion (c N) N (hseq.1 N) (hseq.2.2 N) P₁ P₂) := by
  obtain ⟨hball, htend, r, hr1, hr2, htdma⟩ := remark6_uplink_bundle c₀ c hseq hc₀ hΔ hP₁ hP₂
  exact (remark6_region_seq_characterization
    (fun N ↦ zero_mem_multiPinchTDMARegion _ N (hseq.1 N) (hseq.2.2 N) hP₁.le hP₂.le)
    ⟨r, hr1, hr2, htdma⟩
    (fun N ↦ ((multiPinchTDMARegion_subset_multiPinchFDMARegion _ N (hseq.1 N) (hseq.2.2 N)
      hP₁.le hP₂.le).trans
      (multiPinchFDMARegion_subset_uplinkCapacityRegion _ N (hseq.1 N) hP₁.le hP₂.le)).trans
      (hball N)) htend).1

/-- Remark 6 (spacing-relaxed uplink capacity): `spacingUplinkCapacityRegion` is not monotone in
$N \ge 1$ and eventually fails to contain its $N = 1$ region. -/
theorem not_monotoneOn_spacingUplinkCapacityRegion (c₀ : WaveguideConfig) (hc₀ : c₀.IsAdmissible)
    (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    ¬ MonotoneOn (fun N : ℕ ↦ spacingUplinkCapacityRegion c₀ N P₁ P₂) (Set.Ici 1) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        ¬ (spacingUplinkCapacityRegion c₀ 1 P₁ P₂ ⊆ spacingUplinkCapacityRegion c₀ N P₁ P₂) :=
  (remark6_spacing_uplink_capacity_full c₀ hc₀ hΔ hP₁ hP₂).1

/-- Remark 6 (spacing-relaxed uplink FDMA): `spacingMultiPinchFDMARegion` is not monotone in
$N \ge 1$ and eventually fails to contain its $N = 1$ region. -/
theorem not_monotoneOn_spacingMultiPinchFDMARegion (c₀ : WaveguideConfig) (hc₀ : c₀.IsAdmissible)
    (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    ¬ MonotoneOn (fun N : ℕ ↦ spacingMultiPinchFDMARegion c₀ N P₁ P₂) (Set.Ici 1) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        ¬ (spacingMultiPinchFDMARegion c₀ 1 P₁ P₂ ⊆ spacingMultiPinchFDMARegion c₀ N P₁ P₂) := by
  obtain ⟨htend, r, hr1, hr2, hsp_fdma⟩ := remark6_spacing_uplink_bundle c₀ hc₀ hΔ hP₁ hP₂
  exact (remark6_region_seq_characterization
    (fun N ↦ zero_mem_spacingMultiPinchFDMARegion c₀ N hc₀.Δ_nonneg hP₁.le hP₂.le hc₀.σSq_pos)
    ⟨r, hr1, hr2, hsp_fdma⟩
    (fun N ↦ (spacingMultiPinchFDMARegion_subset_spacingUplinkCapacityRegion c₀ N hc₀
      hP₁.le hP₂.le).trans
      (spacingUplinkCapacityRegion_subset_closedBall_asymptoticRateRadius c₀ N hc₀
        hP₁.le hP₂.le)) htend).1

/-- Remark 6 (downlink capacity): along any expanding waveguide sequence `c` with `0 < c₀.Δ` and
`0 < P`, `downlinkCapacityRegion` does not expand monotonically in $N \ge 1$ and eventually fails
to contain its $N = 1$ region. -/
theorem not_monotoneOn_downlinkCapacityRegion (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 < P) :
    ¬ MonotoneOn (fun N : ℕ ↦ downlinkCapacityRegion (c N) N P) (Set.Ici 1) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        ¬ (downlinkCapacityRegion (c 1) 1 P ⊆ downlinkCapacityRegion (c N) N P) :=
  (remark6_downlink_capacity_full c₀ c hseq hc₀ hΔ hP).1

/-- Remark 6 (downlink FDMA): along any expanding waveguide sequence `c`,
`multiPinchDownlinkFDMARegion` is not monotone in $N \ge 1$ and eventually fails to contain its
$N = 1$ region. -/
theorem not_monotoneOn_multiPinchDownlinkFDMARegion (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 < P) :
    ¬ MonotoneOn (fun N : ℕ ↦ multiPinchDownlinkFDMARegion (c N) N P) (Set.Ici 1) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        ¬ (multiPinchDownlinkFDMARegion (c 1) 1 P ⊆ multiPinchDownlinkFDMARegion (c N) N P) := by
  obtain ⟨hball, htend, r, hr1, hr2, hdl_tdma⟩ := remark6_downlink_bundle c₀ c hseq hc₀ hΔ hP
  have hchain1 := multiPinchDownlink_region_inclusion_chain (c 1) 1 (hseq.1 1) (hseq.2.2 1) P
  exact (remark6_region_seq_characterization
    (fun N ↦ zero_mem_multiPinchDownlinkFDMARegion _ N (hseq.2.2 N) hP.le (hseq.1 N).σSq_pos)
    ⟨r, hr1, hr2, hchain1.1 hdl_tdma⟩
    (fun N ↦ (multiPinchDownlinkFDMARegion_subset_multiPinchDownlinkCapacityRegion _ N
      (hseq.1 N) P).trans
      ((multiPinchDownlinkCapacityRegion_eq_downlinkCapacityRegion _ N P).subset.trans
        (hball N))) htend).1

/-- Remark 6 (downlink TDMA): along any expanding waveguide sequence `c`,
`multiPinchDownlinkTDMARegion` is not monotone in $N \ge 1$ and eventually fails to contain its
$N = 1$ region. -/
theorem not_monotoneOn_multiPinchDownlinkTDMARegion (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 < P) :
    ¬ MonotoneOn (fun N : ℕ ↦ multiPinchDownlinkTDMARegion (c N) N (hseq.1 N) (hseq.2.2 N) P)
        (Set.Ici 1) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        ¬ (multiPinchDownlinkTDMARegion (c 1) 1 (hseq.1 1) (hseq.2.2 1) P ⊆
          multiPinchDownlinkTDMARegion (c N) N (hseq.1 N) (hseq.2.2 N) P) := by
  obtain ⟨hball, htend, r, hr1, hr2, hdl_tdma⟩ := remark6_downlink_bundle c₀ c hseq hc₀ hΔ hP
  refine (remark6_region_seq_characterization
    (fun N ↦ zero_mem_multiPinchDownlinkTDMARegion _ N (hseq.1 N) (hseq.2.2 N) hP.le)
    ⟨r, hr1, hr2, hdl_tdma⟩ (fun N ↦ ?_) htend).1
  have hchain := multiPinchDownlink_region_inclusion_chain (c N) N (hseq.1 N) (hseq.2.2 N) P
  exact (hchain.1.trans hchain.2.1).trans
    ((multiPinchDownlinkCapacityRegion_eq_downlinkCapacityRegion _ N P).subset.trans (hball N))

/-- Remark 6 (spacing-relaxed downlink capacity): `spacingDownlinkCapacityRegion` is not monotone
in $N \ge 1$ and eventually fails to contain its $N = 1$ region. -/
theorem not_monotoneOn_spacingDownlinkCapacityRegion (c₀ : WaveguideConfig) (hc₀ : c₀.IsAdmissible)
    (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 < P) :
    ¬ MonotoneOn (fun N : ℕ ↦ spacingDownlinkCapacityRegion c₀ N P) (Set.Ici 1) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        ¬ (spacingDownlinkCapacityRegion c₀ 1 P ⊆ spacingDownlinkCapacityRegion c₀ N P) :=
  (remark6_spacing_downlink_capacity_full c₀ hc₀ hΔ hP).1

/-- Remark 6 (spacing-relaxed downlink FDMA): `spacingMultiPinchDownlinkFDMARegion` is not monotone
in $N \ge 1$ and eventually fails to contain its $N = 1$ region. -/
theorem not_monotoneOn_spacingMultiPinchDownlinkFDMARegion (c₀ : WaveguideConfig)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 < P) :
    ¬ MonotoneOn (fun N : ℕ ↦ spacingMultiPinchDownlinkFDMARegion c₀ N P) (Set.Ici 1) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        ¬ (spacingMultiPinchDownlinkFDMARegion c₀ 1 P ⊆
            spacingMultiPinchDownlinkFDMARegion c₀ N P) := by
  obtain ⟨htend, r, hr1, hr2, hsp_dl_fdma⟩ := remark6_spacing_downlink_bundle c₀ hc₀ hΔ hP
  exact (remark6_region_seq_characterization
    (fun N ↦ zero_mem_spacingMultiPinchDownlinkFDMARegion c₀ N hc₀.Δ_nonneg hP.le hc₀.σSq_pos)
    ⟨r, hr1, hr2, hsp_dl_fdma⟩
    (fun N ↦ (spacingMultiPinchDownlinkFDMARegion_subset_spacingDownlinkCapacityRegion c₀ N hc₀
      P).trans
      (spacingDownlinkCapacityRegion_subset_closedBall_asymptoticRateRadius c₀ N hc₀ hP.le))
    htend).1

/-- Remark 6: existence of an optimal finite antenna count $N^\star \ge 1$ maximizing the uplink
capacity sum-rate along any expanding waveguide sequence `c`. -/
theorem exists_optimal_antenna_count_uplink_sumRate (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    ∃ NOpt ∈ Set.Ici 1,
      0 < maxAchievableSumRate (uplinkCapacityRegion (c NOpt) NOpt P₁ P₂) ∧
      IsMaxOn (fun N : ℕ ↦ maxAchievableSumRate (uplinkCapacityRegion (c N) N P₁ P₂))
        (Set.Ici 1) NOpt :=
  (remark6_uplink_capacity_full c₀ c hseq hc₀ hΔ hP₁ hP₂).2.1

/-- Remark 6: existence of an optimal finite antenna count $N^\star \ge 1$ maximizing the uplink
FDMA sum-rate along any expanding waveguide sequence `c`. -/
theorem exists_optimal_antenna_count_uplink_fdma_sumRate (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    ∃ NOpt ∈ Set.Ici 1,
      0 < maxAchievableSumRate (multiPinchFDMARegion (c NOpt) NOpt P₁ P₂) ∧
      IsMaxOn (fun N : ℕ ↦ maxAchievableSumRate (multiPinchFDMARegion (c N) N P₁ P₂))
        (Set.Ici 1) NOpt := by
  obtain ⟨hball, htend, r, hr1, hr2, htdma⟩ := remark6_uplink_bundle c₀ c hseq hc₀ hΔ hP₁ hP₂
  exact (remark6_region_seq_characterization
    (fun N ↦ zero_mem_multiPinchFDMARegion _ N (hseq.2.2 N) hP₁.le hP₂.le (hseq.1 N).σSq_pos)
    ⟨r, hr1, hr2,
      multiPinchTDMARegion_subset_multiPinchFDMARegion _ 1 (hseq.1 1) (hseq.2.2 1)
        hP₁.le hP₂.le htdma⟩
    (fun N ↦ (multiPinchFDMARegion_subset_uplinkCapacityRegion _ N (hseq.1 N) hP₁.le hP₂.le).trans
      (hball N)) htend).2.1

/-- Remark 6: existence of an optimal finite antenna count $N^\star \ge 1$ maximizing the uplink
TDMA sum-rate along any expanding waveguide sequence `c`. -/
theorem exists_optimal_antenna_count_uplink_tdma_sumRate (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    ∃ NOpt ∈ Set.Ici 1,
      0 < maxAchievableSumRate
        (multiPinchTDMARegion (c NOpt) NOpt (hseq.1 NOpt) (hseq.2.2 NOpt) P₁ P₂) ∧
      IsMaxOn (fun N : ℕ ↦
        maxAchievableSumRate (multiPinchTDMARegion (c N) N (hseq.1 N) (hseq.2.2 N) P₁ P₂))
        (Set.Ici 1) NOpt := by
  obtain ⟨hball, htend, r, hr1, hr2, htdma⟩ := remark6_uplink_bundle c₀ c hseq hc₀ hΔ hP₁ hP₂
  exact (remark6_region_seq_characterization
    (fun N ↦ zero_mem_multiPinchTDMARegion _ N (hseq.1 N) (hseq.2.2 N) hP₁.le hP₂.le)
    ⟨r, hr1, hr2, htdma⟩
    (fun N ↦ ((multiPinchTDMARegion_subset_multiPinchFDMARegion _ N (hseq.1 N) (hseq.2.2 N)
      hP₁.le hP₂.le).trans
      (multiPinchFDMARegion_subset_uplinkCapacityRegion _ N (hseq.1 N) hP₁.le hP₂.le)).trans
      (hball N)) htend).2.1

/-- Remark 6: existence of an optimal finite antenna count $N^\star \ge 1$ maximizing the
spacing-relaxed uplink capacity sum-rate. -/
theorem exists_optimal_antenna_count_spacing_uplink_sumRate (c₀ : WaveguideConfig)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    ∃ NOpt ∈ Set.Ici 1,
      0 < maxAchievableSumRate (spacingUplinkCapacityRegion c₀ NOpt P₁ P₂) ∧
      IsMaxOn (fun N : ℕ ↦ maxAchievableSumRate (spacingUplinkCapacityRegion c₀ N P₁ P₂))
        (Set.Ici 1) NOpt :=
  (remark6_spacing_uplink_capacity_full c₀ hc₀ hΔ hP₁ hP₂).2.1

/-- Remark 6: existence of an optimal finite antenna count $N^\star \ge 1$ maximizing the
spacing-relaxed uplink FDMA sum-rate. -/
theorem exists_optimal_antenna_count_spacing_uplink_fdma_sumRate (c₀ : WaveguideConfig)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    ∃ NOpt ∈ Set.Ici 1,
      0 < maxAchievableSumRate (spacingMultiPinchFDMARegion c₀ NOpt P₁ P₂) ∧
      IsMaxOn (fun N : ℕ ↦ maxAchievableSumRate (spacingMultiPinchFDMARegion c₀ N P₁ P₂))
        (Set.Ici 1) NOpt := by
  obtain ⟨htend, r, hr1, hr2, hsp_fdma⟩ := remark6_spacing_uplink_bundle c₀ hc₀ hΔ hP₁ hP₂
  exact (remark6_region_seq_characterization
    (fun N ↦ zero_mem_spacingMultiPinchFDMARegion c₀ N hc₀.Δ_nonneg hP₁.le hP₂.le hc₀.σSq_pos)
    ⟨r, hr1, hr2, hsp_fdma⟩
    (fun N ↦ (spacingMultiPinchFDMARegion_subset_spacingUplinkCapacityRegion c₀ N hc₀
      hP₁.le hP₂.le).trans
      (spacingUplinkCapacityRegion_subset_closedBall_asymptoticRateRadius c₀ N hc₀
        hP₁.le hP₂.le)) htend).2.1

/-- Remark 6: existence of an optimal finite antenna count $N^\star \ge 1$ maximizing user `k`'s
maximum achievable uplink rate along any expanding waveguide sequence `c`. -/
theorem exists_optimal_antenna_count_uplink_userRate (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (k : Fin 2) :
    ∃ NOpt ∈ Set.Ici 1,
      0 < maxAchievableUserRate k (uplinkCapacityRegion (c NOpt) NOpt P₁ P₂) ∧
      IsMaxOn (fun N : ℕ ↦ maxAchievableUserRate k (uplinkCapacityRegion (c N) N P₁ P₂))
        (Set.Ici 1) NOpt :=
  (remark6_uplink_capacity_full c₀ c hseq hc₀ hΔ hP₁ hP₂).2.2 k

/-- Remark 6: existence of an optimal finite antenna count $N^\star \ge 1$ maximizing user `k`'s
maximum achievable spacing-relaxed uplink rate. -/
theorem exists_optimal_antenna_count_spacing_uplink_userRate (c₀ : WaveguideConfig)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (k : Fin 2) :
    ∃ NOpt ∈ Set.Ici 1,
      0 < maxAchievableUserRate k (spacingUplinkCapacityRegion c₀ NOpt P₁ P₂) ∧
      IsMaxOn (fun N : ℕ ↦ maxAchievableUserRate k (spacingUplinkCapacityRegion c₀ N P₁ P₂))
        (Set.Ici 1) NOpt :=
  (remark6_spacing_uplink_capacity_full c₀ hc₀ hΔ hP₁ hP₂).2.2 k

/-- Remark 6: existence of an optimal finite antenna count $N^\star \ge 1$ maximizing the downlink
capacity sum-rate along any expanding waveguide sequence `c`. -/
theorem exists_optimal_antenna_count_downlink_sumRate (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 < P) :
    ∃ NOpt ∈ Set.Ici 1,
      0 < maxAchievableSumRate (downlinkCapacityRegion (c NOpt) NOpt P) ∧
      IsMaxOn (fun N : ℕ ↦ maxAchievableSumRate (downlinkCapacityRegion (c N) N P))
        (Set.Ici 1) NOpt :=
  (remark6_downlink_capacity_full c₀ c hseq hc₀ hΔ hP).2.1

/-- Remark 6: existence of an optimal finite antenna count $N^\star \ge 1$ maximizing the downlink
FDMA sum-rate along any expanding waveguide sequence `c`. -/
theorem exists_optimal_antenna_count_downlink_fdma_sumRate (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 < P) :
    ∃ NOpt ∈ Set.Ici 1,
      0 < maxAchievableSumRate (multiPinchDownlinkFDMARegion (c NOpt) NOpt P) ∧
      IsMaxOn (fun N : ℕ ↦ maxAchievableSumRate (multiPinchDownlinkFDMARegion (c N) N P))
        (Set.Ici 1) NOpt := by
  obtain ⟨hball, htend, r, hr1, hr2, hdl_tdma⟩ := remark6_downlink_bundle c₀ c hseq hc₀ hΔ hP
  have hchain1 := multiPinchDownlink_region_inclusion_chain (c 1) 1 (hseq.1 1) (hseq.2.2 1) P
  exact (remark6_region_seq_characterization
    (fun N ↦ zero_mem_multiPinchDownlinkFDMARegion _ N (hseq.2.2 N) hP.le (hseq.1 N).σSq_pos)
    ⟨r, hr1, hr2, hchain1.1 hdl_tdma⟩
    (fun N ↦ ((multiPinchDownlinkFDMARegion_subset_multiPinchDownlinkCapacityRegion _ N
      (hseq.1 N) P).trans
      ((multiPinchDownlinkCapacityRegion_eq_downlinkCapacityRegion _ N P).subset.trans
        (hball N)))) htend).2.1

/-- Remark 6: existence of an optimal finite antenna count $N^\star \ge 1$ maximizing the downlink
TDMA sum-rate along any expanding waveguide sequence `c`. -/
theorem exists_optimal_antenna_count_downlink_tdma_sumRate (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 < P) :
    ∃ NOpt ∈ Set.Ici 1,
      0 < maxAchievableSumRate
        (multiPinchDownlinkTDMARegion (c NOpt) NOpt (hseq.1 NOpt) (hseq.2.2 NOpt) P) ∧
      IsMaxOn (fun N : ℕ ↦
        maxAchievableSumRate (multiPinchDownlinkTDMARegion (c N) N (hseq.1 N) (hseq.2.2 N) P))
        (Set.Ici 1) NOpt := by
  obtain ⟨hball, htend, r, hr1, hr2, hdl_tdma⟩ := remark6_downlink_bundle c₀ c hseq hc₀ hΔ hP
  refine (remark6_region_seq_characterization
    (fun N ↦ zero_mem_multiPinchDownlinkTDMARegion _ N (hseq.1 N) (hseq.2.2 N) hP.le)
    ⟨r, hr1, hr2, hdl_tdma⟩ (fun N ↦ ?_) htend).2.1
  have hchain := multiPinchDownlink_region_inclusion_chain (c N) N (hseq.1 N) (hseq.2.2 N) P
  exact (hchain.1.trans hchain.2.1).trans
    ((multiPinchDownlinkCapacityRegion_eq_downlinkCapacityRegion _ N P).subset.trans (hball N))

/-- Remark 6: existence of an optimal finite antenna count $N^\star \ge 1$ maximizing the
spacing-relaxed downlink capacity sum-rate. -/
theorem exists_optimal_antenna_count_spacing_downlink_sumRate (c₀ : WaveguideConfig)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 < P) :
    ∃ NOpt ∈ Set.Ici 1,
      0 < maxAchievableSumRate (spacingDownlinkCapacityRegion c₀ NOpt P) ∧
      IsMaxOn (fun N : ℕ ↦ maxAchievableSumRate (spacingDownlinkCapacityRegion c₀ N P))
        (Set.Ici 1) NOpt :=
  (remark6_spacing_downlink_capacity_full c₀ hc₀ hΔ hP).2.1

/-- Remark 6: existence of an optimal finite antenna count $N^\star \ge 1$ maximizing the
spacing-relaxed downlink FDMA sum-rate. -/
theorem exists_optimal_antenna_count_spacing_downlink_fdma_sumRate (c₀ : WaveguideConfig)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 < P) :
    ∃ NOpt ∈ Set.Ici 1,
      0 < maxAchievableSumRate (spacingMultiPinchDownlinkFDMARegion c₀ NOpt P) ∧
      IsMaxOn (fun N : ℕ ↦ maxAchievableSumRate (spacingMultiPinchDownlinkFDMARegion c₀ N P))
        (Set.Ici 1) NOpt := by
  obtain ⟨htend, r, hr1, hr2, hsp_dl_fdma⟩ := remark6_spacing_downlink_bundle c₀ hc₀ hΔ hP
  exact (remark6_region_seq_characterization
    (fun N ↦ zero_mem_spacingMultiPinchDownlinkFDMARegion c₀ N hc₀.Δ_nonneg hP.le hc₀.σSq_pos)
    ⟨r, hr1, hr2, hsp_dl_fdma⟩
    (fun N ↦ (spacingMultiPinchDownlinkFDMARegion_subset_spacingDownlinkCapacityRegion c₀ N hc₀
      P).trans
      (spacingDownlinkCapacityRegion_subset_closedBall_asymptoticRateRadius c₀ N hc₀ hP.le))
    htend).2.1

/-- Remark 6: existence of an optimal finite antenna count $N^\star \ge 1$ maximizing user `k`'s
maximum achievable downlink rate along any expanding waveguide sequence `c`. -/
theorem exists_optimal_antenna_count_downlink_userRate (c₀ : WaveguideConfig)
    (c : ℕ → WaveguideConfig) (hseq : IsExpandingWaveguideSeq c₀ c)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 < P) (k : Fin 2) :
    ∃ NOpt ∈ Set.Ici 1,
      0 < maxAchievableUserRate k (downlinkCapacityRegion (c NOpt) NOpt P) ∧
      IsMaxOn (fun N : ℕ ↦ maxAchievableUserRate k (downlinkCapacityRegion (c N) N P))
        (Set.Ici 1) NOpt :=
  (remark6_downlink_capacity_full c₀ c hseq hc₀ hΔ hP).2.2 k

/-- Remark 6: existence of an optimal finite antenna count $N^\star \ge 1$ maximizing user `k`'s
maximum achievable spacing-relaxed downlink rate. -/
theorem exists_optimal_antenna_count_spacing_downlink_userRate (c₀ : WaveguideConfig)
    (hc₀ : c₀.IsAdmissible) (hΔ : 0 < c₀.Δ) {P : ℝ} (hP : 0 < P) (k : Fin 2) :
    ∃ NOpt ∈ Set.Ici 1,
      0 < maxAchievableUserRate k (spacingDownlinkCapacityRegion c₀ NOpt P) ∧
      IsMaxOn (fun N : ℕ ↦ maxAchievableUserRate k (spacingDownlinkCapacityRegion c₀ N P))
        (Set.Ici 1) NOpt :=
  (remark6_spacing_downlink_capacity_full c₀ hc₀ hΔ hP).2.2 k

/-- Joint intended-domain instantiation of Remark 6 on the Section V 28 GHz benchmark
`benchConfig` ($P_1 = P_2 = 1/100$, $P = 2/100$): both uplink and downlink capacity regions fail to
expand monotonically in $N \ge 1$ and admit finite optimal antenna counts maximizing their sum-rate.
-/
theorem remark6_benchConfig_nonvacuous :
    ¬ MonotoneOn (fun N : ℕ ↦
        uplinkCapacityRegion (expandingWaveguideSeq benchConfig N) N (1 / 100) (1 / 100))
        (Set.Ici 1) ∧
    ¬ MonotoneOn (fun N : ℕ ↦
        downlinkCapacityRegion (expandingWaveguideSeq benchConfig N) N (2 / 100))
        (Set.Ici 1) ∧
    (∃ NOpt ∈ Set.Ici 1,
      0 < maxAchievableSumRate
        (uplinkCapacityRegion (expandingWaveguideSeq benchConfig NOpt) NOpt (1 / 100) (1 / 100)) ∧
      IsMaxOn (fun N : ℕ ↦ maxAchievableSumRate
        (uplinkCapacityRegion (expandingWaveguideSeq benchConfig N) N (1 / 100) (1 / 100)))
        (Set.Ici 1) NOpt) ∧
    (∃ NOpt ∈ Set.Ici 1,
      0 < maxAchievableSumRate
        (downlinkCapacityRegion (expandingWaveguideSeq benchConfig NOpt) NOpt (2 / 100)) ∧
      IsMaxOn (fun N : ℕ ↦ maxAchievableSumRate
        (downlinkCapacityRegion (expandingWaveguideSeq benchConfig N) N (2 / 100)))
        (Set.Ici 1) NOpt) := by
  have hc₀ := benchConfig_isAdmissible
  have hseq := isExpandingWaveguideSeq_expandingWaveguideSeq hc₀
  have hΔ : 0 < benchConfig.Δ := by
    rw [benchConfig_def]
    norm_num
  have hP₁ : (0 : ℝ) < 1 / 100 := by norm_num
  have hP : (0 : ℝ) < 2 / 100 := by norm_num
  exact ⟨(not_monotoneOn_uplinkCapacityRegion benchConfig _ hseq hc₀ hΔ hP₁ hP₁).1,
    (not_monotoneOn_downlinkCapacityRegion benchConfig _ hseq hc₀ hΔ hP).1,
    exists_optimal_antenna_count_uplink_sumRate benchConfig _ hseq hc₀ hΔ hP₁ hP₁,
    exists_optimal_antenna_count_downlink_sumRate benchConfig _ hseq hc₀ hΔ hP⟩

end Papers.arxiv_2506_14298

end
