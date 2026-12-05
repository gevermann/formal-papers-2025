module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Burman, Elizabeth L. Ogburn, Abhirup
   Datta, "Robust Spatial Confounding Adjustment via Basis Voting", arXiv:2510.22464 (v2),
   https://arxiv.org/abs/2510.22464. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22464.DropOneCounterexamples
public import Papers.arxiv_2510_22464.DropOneEstimator
public import Papers.arxiv_2510_22464.PluralityMode
public import Papers.arxiv_2510_22464.ProjectionEstimator

/-!
# Vanishing-Tail Kernel Mode Localization and Basis-Voting Consistency

Extends the finite-bandwidth mode-recovery and basis-voting consistency theory to continuous,
Lipschitz, nonnegative, strictly unimodal kernels vanishing at infinity without requiring compact
support (such as `gaussianKernel`). For any tolerance `r > 0`, choosing the bandwidth sufficiently
small produces a uniform strict margin `δ > 0` separating `kernelDensity` at the unique mode from
its values outside the `r`-ball, which yields vanishing tail probability
`P.real {ω | r ≤ |basisVotingModeEst ... n ω - β|} → 0` for any consistent candidate family and in
particular for `projCandidateEst` and `dropOneCandidateEst`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_22464`:

* `exists_bandwidth_gap_kernelDensity_of_tendsto_zero`: uniform strict density gap outside any
  `r`-ball around a unique finite-family mode for vanishing-tail unimodal kernels.
* `exists_bandwidth_tendsto_measureReal_basisVotingModeEst_of_tendsto_zero`: mode localization in
  probability of `basisVotingModeEst` for general consistent candidate families under
  `SatisfiesPluralityRule` and a Lipschitz vanishing-tail unimodal kernel.
* `exists_bandwidth_tendsto_measureReal_basisVotingModeEst_proj_measure_of_tendsto_zero`,
  `exists_bandwidth_tendsto_measureReal_basisVotingModeEst_proj_of_tendsto_zero`: end-to-end
  vanishing-tail mode localization for `projCandidateEst` on general probability measures and on
  `samplingMeasure D f_S`.
* `exists_bandwidth_tendsto_measureReal_basisVotingModeEst_dropOne_measure_of_tendsto_zero`,
  `exists_bandwidth_tendsto_measureReal_basisVotingModeEst_dropOne_of_tendsto_zero`: end-to-end
  vanishing-tail mode localization for `dropOneCandidateEst` on general probability measures and on
  `samplingMeasure D f_S`.
* `gaussianKernel_modeLocalization_witness`: concrete Walsh-basis witness on `unitIntervalVolume`
  with `gaussianKernel` satisfying mode localization simultaneously for both `projCandidateEst` and
  `dropOneCandidateEst`.

## Source correspondence

From `arxiv.tex` (`arXiv:2510.22464v2`):
* `\label{lem:plurality-guarantee}` (Lemma 4, Section S3, vanishing-tail Case (ii)):
  `exists_bandwidth_gap_kernelDensity_of_tendsto_zero`.
* `\label{thm:mode-consistent}`, `\label{thm:drop-est-prop}` (a):
  `exists_bandwidth_tendsto_measureReal_basisVotingModeEst_of_tendsto_zero`,
  `exists_bandwidth_tendsto_measureReal_basisVotingModeEst_proj_measure_of_tendsto_zero`,
  `exists_bandwidth_tendsto_measureReal_basisVotingModeEst_proj_of_tendsto_zero`,
  `exists_bandwidth_tendsto_measureReal_basisVotingModeEst_dropOne_measure_of_tendsto_zero`,
  `exists_bandwidth_tendsto_measureReal_basisVotingModeEst_dropOne_of_tendsto_zero`,
  `gaussianKernel_modeLocalization_witness`.

## Formalization notes

See `Papers/arxiv_2510_22464/README.md` (`## Formalization Notes`): smooth positive-tail kernels
such as `gaussianKernel` do not recover the exact finite-bandwidth mode
(`kdeMode_gaussianKernel_ne_zero`), so this module formalizes the sharp arbitrary-precision
localization guarantee `|mode - β| < r` and
`P.real {ω | r ≤ |basisVotingModeEst ... - β|} → 0` for every `r > 0`.
-/

public section

namespace Papers.arxiv_2510_22464

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Uniform Density Gap for Vanishing-Tail Unimodal Kernels -/

section DensityGap

private lemma continuous_kernelDensity_local {ι : Type*} [Fintype ι] (a : ι → ℝ) {K : ℝ → ℝ}
    (hK : Continuous K) (bandwidth : ℝ) :
    Continuous (kernelDensity a K bandwidth) := by
  have heq : kernelDensity a K bandwidth = fun x ↦
      ((Fintype.card ι : ℝ) * bandwidth)⁻¹ * ∑ i : ι, K ((x - a i) / bandwidth) := by
    ext x
    exact kernelDensity_apply a K bandwidth x
  rw [heq]
  refine continuous_const.mul ?_
  have hsum : ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, K ((x - a i) / bandwidth) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert i s' hi ih =>
      have hfun : (fun x ↦ ∑ j ∈ insert i s', K ((x - a j) / bandwidth)) =
          fun x ↦ K ((x - a i) / bandwidth) + ∑ j ∈ s', K ((x - a j) / bandwidth) := by
        ext x; exact Finset.sum_insert hi
      rw [hfun]
      exact (hK.comp ((continuous_id.sub continuous_const).div_const bandwidth)).add ih
  exact hsum Finset.univ

private lemma exists_tail_radius {K : ℝ → ℝ} (hK_tend : Tendsto K (cocompact ℝ) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ u : ℝ, T < |u| → K u < ε := by
  have hev : ∀ᶠ u in cocompact ℝ, K u < ε := hK_tend.eventually (gt_mem_nhds hε)
  rw [cocompact_eq_atBot_atTop, eventually_sup, eventually_atBot, eventually_atTop] at hev
  obtain ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ := hev
  refine ⟨max 0 (max (-b₁) b₂), le_max_left _ _, fun u hu ↦ ?_⟩
  have hu' : max (-b₁) b₂ < |u| := (le_max_right 0 _).trans_lt hu
  rcases lt_abs.mp hu' with hpos | hneg
  · exact hb₂ u ((le_max_right (-b₁) b₂).trans hpos.le)
  · exact hb₁ u (by linarith [le_max_left (-b₁) b₂])

/-- Uniform strict density gap outside any `r`-ball around a unique finite-family mode for a
continuous, nonnegative, strictly unimodal kernel vanishing at infinity: there exists `h₀ > 0`
such that for all `0 < bandwidth ≤ h₀`, `|kdeMode a K bandwidth - t| < r` and there is a positive
margin `δ > 0` with `kernelDensity a K bandwidth x ≤ kernelDensity a K bandwidth t - δ` whenever
`r ≤ |x - t|`. -/
theorem exists_bandwidth_gap_kernelDensity_of_tendsto_zero {ι : Type*} [Fintype ι] {a : ι → ℝ}
    {t : ℝ}
    (hmode : ∀ s : ℝ, s ≠ t →
      (Finset.univ.filter fun i : ι ↦ a i = s).card <
        (Finset.univ.filter fun i : ι ↦ a i = t).card)
    {K : ℝ → ℝ} (hK_cont : Continuous K) (hK_tend : Tendsto K (cocompact ℝ) (𝓝 0))
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0) {r : ℝ} (hr : 0 < r) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ bandwidth : ℝ, 0 < bandwidth → bandwidth ≤ h₀ →
      |kdeMode a K bandwidth - t| < r ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, r ≤ |x - t| →
          kernelDensity a K bandwidth x ≤ kernelDensity a K bandwidth t - δ := by
  classical
  have hpos_card : 0 < (Finset.univ.filter fun i : ι ↦ a i = t).card :=
    (Nat.zero_le _).trans_lt (hmode (t + 1) (by linarith))
  obtain ⟨i₀, hi₀_mem⟩ := Finset.card_pos.mp hpos_card
  have hi₀ : a i₀ = t := (Finset.mem_filter.mp hi₀_mem).2
  have _ : Nonempty ι := ⟨i₀⟩
  have hK0 : 0 < K 0 := (hK_nonneg 1).trans_lt (hK_unimodal 1 one_ne_zero)
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨h₀, hh₀_pos, hh₀⟩ :=
    exists_bandwidth_kdeMode_mem_ball_of_tendsto_zero hmode hK_cont hK_tend hK_nonneg hK_unimodal hr
  refine ⟨h₀, hh₀_pos, fun bandwidth hb_pos hb_le ↦ ?_⟩
  obtain ⟨hstrict, hball⟩ := hh₀ bandwidth hb_pos hb_le
  refine ⟨hball, ?_⟩
  have hc_pos : 0 < ((Fintype.card ι : ℝ) * bandwidth)⁻¹ := inv_pos.mpr (mul_pos hm_pos hb_pos)
  let ε : ℝ := K 0 / (2 * (Fintype.card ι : ℝ))
  have hε_pos : 0 < ε := div_pos hK0 (by positivity)
  obtain ⟨T, hT_nonneg, hT⟩ := exists_tail_radius hK_tend hε_pos
  let A : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |a i|
  have hA : ∀ i : ι, |a i| ≤ A := fun i ↦
    Finset.le_sup' (fun j ↦ |a j|) (Finset.mem_univ i)
  let B : ℝ := max (|t| + r) (A + bandwidth * T)
  have hB_tr : |t| + r ≤ B := le_max_left _ _
  have hB_tail : A + bandwidth * T ≤ B := le_max_right _ _
  have hlow_t : K 0 ≤ ∑ i : ι, K ((t - a i) / bandwidth) := by
    have hsingle := Finset.single_le_sum (f := fun i : ι ↦ K ((t - a i) / bandwidth))
      (fun i _ ↦ hK_nonneg _) (Finset.mem_univ i₀)
    simpa [hi₀] using hsingle
  let δ_out : ℝ := ((Fintype.card ι : ℝ) * bandwidth)⁻¹ * (K 0 / 2)
  have hδ_out_pos : 0 < δ_out := mul_pos hc_pos (half_pos hK0)
  have hout : ∀ x : ℝ, B < |x| →
      kernelDensity a K bandwidth x ≤ kernelDensity a K bandwidth t - δ_out := fun x hx ↦ by
    have hsum_lt : ∑ i : ι, K ((x - a i) / bandwidth) < ∑ _i : ι, ε := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hT _ ?_
      rw [abs_div, abs_of_pos hb_pos, lt_div_iff₀ hb_pos]
      have htri : |x| - |a i| ≤ |x - a i| := abs_sub_abs_le_abs_sub x (a i)
      have hai := hA i
      linarith
    have hsum_eps : (∑ _i : ι, ε) = K 0 / 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [ε]
      field_simp
    have hdiff : ∑ i : ι, K ((x - a i) / bandwidth) ≤
        (∑ i : ι, K ((t - a i) / bandwidth)) - K 0 / 2 := by
      linarith
    rw [kernelDensity_apply, kernelDensity_apply]
    dsimp only [δ_out]
    have hmul := mul_le_mul_of_nonneg_left hdiff hc_pos.le
    linarith
  let S_ann : Set ℝ := Set.Icc (-B) B ∩ {x : ℝ | r ≤ |x - t|}
  have hS_closed : IsClosed S_ann :=
    isClosed_Icc.inter (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  have hS_comp : IsCompact S_ann := isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
  have hS_ne : S_ann.Nonempty := by
    refine ⟨t + r, ?_, ?_⟩
    · rw [Set.mem_Icc, ← abs_le]
      exact (abs_add_le t r).trans (by rw [abs_of_pos hr]; exact hB_tr)
    · simp [abs_of_pos hr]
  have hkd_cont := continuous_kernelDensity_local a hK_cont bandwidth
  obtain ⟨x_max, hx_mem, hx_max⟩ := hS_comp.exists_isMaxOn hS_ne hkd_cont.continuousOn
  let δ_in : ℝ := kernelDensity a K bandwidth t - kernelDensity a K bandwidth x_max
  have hδ_in_pos : 0 < δ_in := sub_pos.mpr (hstrict x_max hx_mem.2)
  refine ⟨min δ_in δ_out, lt_min hδ_in_pos hδ_out_pos, fun x hx ↦ ?_⟩
  by_cases hleB : |x| ≤ B
  · have hx_ann : x ∈ S_ann := ⟨abs_le.mp hleB, hx⟩
    have hle : kernelDensity a K bandwidth x ≤ kernelDensity a K bandwidth x_max := hx_max hx_ann
    have hmin : min δ_in δ_out ≤ δ_in := min_le_left _ _
    linarith
  · push Not at hleB
    have hmin : min δ_in δ_out ≤ δ_out := min_le_right _ _
    linarith [hout x hleB]

end DensityGap

/-! ### 2. Mode Localization in Probability for Basis-Voting Estimators -/

section ModeLocalizationConsistency

/-- Vanishing-tail mode localization in probability for `basisVotingModeEst`: under
`SatisfiesPluralityRule`, a Lipschitz nonnegative strictly unimodal kernel `K` vanishing at
infinity, and any radius `r > 0`, there exists `h₀ > 0` such that for all `0 < bandwidth ≤ h₀`,
the population limit KDE mode lies within `r` of `β`, and for any consistent candidate family `C`,
`P.real {ω | r ≤ |basisVotingModeEst μ h X d C K bandwidth n ω - β|} → 0`. -/
theorem exists_bandwidth_tendsto_measureReal_basisVotingModeEst_of_tendsto_zero
    {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ} {d : ℕ}
    (hpl : SatisfiesPluralityRule μ h X U d) (β : ℝ)
    {K : ℝ → ℝ} {L_K : ℝ≥0} (hK_lip : LipschitzWith L_K K)
    (hK_tend : Tendsto K (cocompact ℝ) (𝓝 0))
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ bandwidth : ℝ, 0 < bandwidth → bandwidth ≤ h₀ →
      |kdeMode (fun k : exposureSupportIndices μ h X d ↦
          β + confounderExposureRatio μ h X U k.1) K bandwidth - β| < r ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (C : ∀ _n : ℕ, exposureSupportIndices μ h X d → Ω → ℝ),
          (∀ k : exposureSupportIndices μ h X d,
            TendstoInMeasure P (fun n ω ↦ C n k ω) atTop
              (fun _ ↦ β + confounderExposureRatio μ h X U k.1)) →
          Tendsto (fun n : ℕ ↦
            P.real {ω : Ω | r ≤ |basisVotingModeEst μ h X d C K bandwidth n ω - β|})
            atTop (𝓝 0) := by
  classical
  let ι := exposureSupportIndices μ h X d
  have _ : Nonempty ι := hpl.exposureSupportIndices_nonempty.to_subtype
  let a_lim : ι → ℝ := fun k ↦ β + confounderExposureRatio μ h X U k.1
  have hK0 : 0 < K 0 := (hK_nonneg 1).trans_lt (hK_unimodal 1 one_ne_zero)
  have hmode := unique_mode_add_confounderExposureRatio hpl β
  obtain ⟨h₀, hh₀_pos, hh₀⟩ := exists_bandwidth_gap_kernelDensity_of_tendsto_zero hmode
    hK_lip.continuous hK_tend hK_nonneg hK_unimodal hr
  refine ⟨h₀, hh₀_pos, fun bandwidth hb_pos hb_le ↦ ?_⟩
  obtain ⟨hball, δ, hδ_pos, hδ⟩ := hh₀ bandwidth hb_pos hb_le
  refine ⟨hball, fun {Ω} _ P _ C hC_consist ↦ ?_⟩
  let m : ℝ := (Fintype.card ι : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  let c_lip : ℝ := ((L_K : ℝ) + 1) / (m * bandwidth ^ 2)
  have hc_lip_pos : 0 < c_lip := by positivity
  let U_raw : ℕ → Ω → ℝ := fun n ω ↦ c_lip * ∑ k : ι, |C n k ω - a_lim k|
  have hdisc : ∀ n ω x,
      |kernelDensity (fun k ↦ C n k ω) K bandwidth x -
        kernelDensity a_lim K bandwidth x| ≤ U_raw n ω := fun n ω x ↦ by
    have h1 := abs_kernelDensity_sub_le_of_lipschitzWith hK_lip hb_pos (fun k ↦ C n k ω) a_lim x
    have hsum_nonneg : 0 ≤ ∑ k : ι, |C n k ω - a_lim k| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hcoeff_le : (L_K : ℝ) / (m * bandwidth ^ 2) ≤ c_lip :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right hcoeff_le hsum_nonneg)
  have hsub_event : ∀ n : ℕ,
      {ω : Ω | r ≤ |basisVotingModeEst μ h X d C K bandwidth n ω - β|} ⊆
        ⋃ k ∈ (Finset.univ : Finset ι),
          {ω : Ω | δ / (2 * c_lip * m) ≤ |C n k ω - a_lim k|} := fun n ω hω ↦ by
    have hmax_ω : IsMaxOn (kernelDensity (fun k ↦ C n k ω) K bandwidth) Set.univ
        (basisVotingModeEst μ h X d C K bandwidth n ω) := by
      rw [basisVotingModeEst_apply]
      exact (isMaxOn_kdeMode (fun k ↦ C n k ω) hK_lip.continuous hK_tend hK_nonneg hK0 hb_pos).2.2
    have hopt : kernelDensity (fun k ↦ C n k ω) K bandwidth β ≤
        kernelDensity (fun k ↦ C n k ω) K bandwidth
          (basisVotingModeEst μ h X d C K bandwidth n ω) := hmax_ω (Set.mem_univ β)
    have hgap_ω := hδ (basisVotingModeEst μ h X d C K bandwidth n ω) hω
    have h1 := (abs_le.mp (hdisc n ω β)).1
    have h2 := (abs_le.mp (hdisc n ω (basisVotingModeEst μ h X d C K bandwidth n ω))).2
    have hU_ge : δ / 2 ≤ U_raw n ω := by linarith
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hsum_lt : ∑ k : ι, |C n k ω - a_lim k| < ∑ _k : ι, (δ / (2 * c_lip * m)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hnot k trivial
    have hsum_eq : (∑ _k : ι, (δ / (2 * c_lip * m))) = δ / (2 * c_lip) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change m * (δ / (2 * c_lip * m)) = δ / (2 * c_lip)
      field_simp
    have hU_lt : U_raw n ω < δ / 2 := by
      dsimp only [U_raw]
      calc c_lip * ∑ k : ι, |C n k ω - a_lim k|
          < c_lip * (δ / (2 * c_lip)) :=
            mul_lt_mul_of_pos_left (hsum_lt.trans_eq hsum_eq) hc_lip_pos
        _ = δ / 2 := by field_simp
    linarith
  have hterm_tend : ∀ k ∈ (Finset.univ : Finset ι),
      Tendsto (fun n ↦ P.real {ω : Ω | δ / (2 * c_lip * m) ≤ |C n k ω - a_lim k|}) atTop
        (𝓝 0) := fun k _ ↦ by
    have hk := (tendstoInMeasure_iff_measureReal_norm.mp (hC_consist k))
      (δ / (2 * c_lip * m)) (by positivity)
    simpa only [Real.norm_eq_abs] using hk
  have hsum_tend : Tendsto (fun n ↦ ∑ k ∈ (Finset.univ : Finset ι),
      P.real {ω : Ω | δ / (2 * c_lip * m) ≤ |C n k ω - a_lim k|}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ hterm_tend
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_tend
  exact (measureReal_mono (hsub_event n) (measure_ne_top P _)).trans
    (measureReal_biUnion_finset_le _ _)

/-- End-to-end vanishing-tail mode localization of `basisVotingModeEst` instantiated with
`projCandidateEst` on a general spatial probability measure `μ` under `IsSpatialL4Basis`,
`X, U ∈ L²(μ)`, and `SatisfiesPluralityRule`. -/
theorem exists_bandwidth_tendsto_measureReal_basisVotingModeEst_proj_measure_of_tendsto_zero
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h)
    {X U : α → ℝ} (hX_meas : Measurable X) (hX : MemLp X 2 μ)
    (hU_meas : Measurable U) (hU : MemLp U 2 μ)
    {d : ℕ} (hpl : SatisfiesPluralityRule μ h X U d)
    {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (β : ℝ) {K : ℝ → ℝ} {L_K : ℝ≥0} (hK_lip : LipschitzWith L_K K)
    (hK_tend : Tendsto K (cocompact ℝ) (𝓝 0))
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ bandwidth : ℝ, 0 < bandwidth → bandwidth ≤ h₀ →
      |kdeMode (fun k : exposureSupportIndices μ h X d ↦
          β + confounderExposureRatio μ h X U k.1) K bandwidth - β| < r ∧
        Tendsto (fun n : ℕ ↦
          P.real {ω : Ω | r ≤ |basisVotingModeEst μ h X d
            (fun m k ω' ↦ projCandidateEst β X U h S ε k.1 m ω') K bandwidth n ω - β|})
          atTop (𝓝 0) := by
  obtain ⟨h₀, hh₀_pos, hh₀⟩ :=
    exists_bandwidth_tendsto_measureReal_basisVotingModeEst_of_tendsto_zero hpl β hK_lip hK_tend
      hK_nonneg hK_unimodal hr
  refine ⟨h₀, hh₀_pos, fun bandwidth hb_pos hb_le ↦ ?_⟩
  obtain ⟨hball, hconsist⟩ := hh₀ bandwidth hb_pos hb_le
  refine ⟨hball, hconsist P (fun n k ω ↦ projCandidateEst β X U h S ε k.1 n ω) fun k ↦ ?_⟩
  exact tendstoInMeasure_projCandidateEst_measure hb hX_meas hX hU_meas hU hS hε_indep hε_meas
    hε_ident hSε hε_L2 hε_mean β k.2

/-- Spatial `samplingMeasure D f_S` specialization of vanishing-tail mode localization for
`basisVotingModeEst` instantiated with `projCandidateEst`. -/
theorem exists_bandwidth_tendsto_measureReal_basisVotingModeEst_proj_of_tendsto_zero
    {dim : ℕ} {D : Set (EuclideanSpace ℝ (Fin dim))}
    {f_S : EuclideanSpace ℝ (Fin dim) → ℝ} [IsProbabilityMeasure (samplingMeasure D f_S)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℕ → EuclideanSpace ℝ (Fin dim) → ℝ} (hb : IsSpatialL4Basis (samplingMeasure D f_S) h)
    {X U : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hX_meas : Measurable X) (hX : MemLp X 4 (samplingMeasure D f_S))
    (hU_meas : Measurable U) (hU : MemLp U 4 (samplingMeasure D f_S))
    {d : ℕ} (hpl : SatisfiesPluralityRule (samplingMeasure D f_S) h X U d)
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin dim)} (hS : IsIIDSample S (samplingMeasure D f_S) P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (β : ℝ) {K : ℝ → ℝ} {L_K : ℝ≥0} (hK_lip : LipschitzWith L_K K)
    (hK_tend : Tendsto K (cocompact ℝ) (𝓝 0))
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ bandwidth : ℝ, 0 < bandwidth → bandwidth ≤ h₀ →
      |kdeMode (fun k : exposureSupportIndices (samplingMeasure D f_S) h X d ↦
          β + confounderExposureRatio (samplingMeasure D f_S) h X U k.1) K bandwidth - β| < r ∧
        Tendsto (fun n : ℕ ↦
          P.real {ω : Ω | r ≤ |basisVotingModeEst (samplingMeasure D f_S) h X d
            (fun m k ω' ↦ projCandidateEst β X U h S ε k.1 m ω') K bandwidth n ω - β|})
          atTop (𝓝 0) :=
  exists_bandwidth_tendsto_measureReal_basisVotingModeEst_proj_measure_of_tendsto_zero hb
    hX_meas (hX.mono_exponent (by norm_num)) hU_meas (hU.mono_exponent (by norm_num))
    hpl hS hε_indep hε_meas hε_ident hSε hε_L2 hε_mean β hK_lip hK_tend hK_nonneg hK_unimodal hr

/-- End-to-end vanishing-tail mode localization of `basisVotingModeEst` instantiated with
`dropOneCandidateEst` on a general spatial probability measure `μ` under `IsSpatialL4Basis`,
`X, U ∈ L²(μ)`, and `SatisfiesPluralityRule`. -/
theorem exists_bandwidth_tendsto_measureReal_basisVotingModeEst_dropOne_measure_of_tendsto_zero
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h)
    {X U : α → ℝ} (hX_meas : Measurable X) (hX : MemLp X 2 μ)
    (hU_meas : Measurable U) (hU : MemLp U 2 μ)
    {d : ℕ} (hpl : SatisfiesPluralityRule μ h X U d)
    {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (β : ℝ) {K : ℝ → ℝ} {L_K : ℝ≥0} (hK_lip : LipschitzWith L_K K)
    (hK_tend : Tendsto K (cocompact ℝ) (𝓝 0))
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ bandwidth : ℝ, 0 < bandwidth → bandwidth ≤ h₀ →
      |kdeMode (fun k : exposureSupportIndices μ h X d ↦
          β + confounderExposureRatio μ h X U k.1) K bandwidth - β| < r ∧
        Tendsto (fun n : ℕ ↦
          P.real {ω : Ω | r ≤ |basisVotingModeEst μ h X d
            (fun m k ω' ↦ dropOneCandidateEst β X U h S ε d k.1 m ω') K bandwidth n ω - β|})
          atTop (𝓝 0) := by
  obtain ⟨h₀, hh₀_pos, hh₀⟩ :=
    exists_bandwidth_tendsto_measureReal_basisVotingModeEst_of_tendsto_zero hpl β hK_lip hK_tend
      hK_nonneg hK_unimodal hr
  refine ⟨h₀, hh₀_pos, fun bandwidth hb_pos hb_le ↦ ?_⟩
  obtain ⟨hball, hconsist⟩ := hh₀ bandwidth hb_pos hb_le
  refine ⟨hball, hconsist P (fun n k ω ↦ dropOneCandidateEst β X U h S ε d k.1 n ω) fun k ↦ ?_⟩
  exact tendstoInMeasure_dropOneCandidateEst_measure hb hX_meas hX hU_meas hU hS hε_indep hε_meas
    hε_ident hSε hε_L2 hε_mean β k.2

/-- Spatial `samplingMeasure D f_S` specialization of vanishing-tail mode localization for
`basisVotingModeEst` instantiated with `dropOneCandidateEst`. -/
theorem exists_bandwidth_tendsto_measureReal_basisVotingModeEst_dropOne_of_tendsto_zero
    {dim : ℕ} {D : Set (EuclideanSpace ℝ (Fin dim))}
    {f_S : EuclideanSpace ℝ (Fin dim) → ℝ} [IsProbabilityMeasure (samplingMeasure D f_S)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℕ → EuclideanSpace ℝ (Fin dim) → ℝ} (hb : IsSpatialL4Basis (samplingMeasure D f_S) h)
    {X U : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hX_meas : Measurable X) (hX : MemLp X 4 (samplingMeasure D f_S))
    (hU_meas : Measurable U) (hU : MemLp U 4 (samplingMeasure D f_S))
    {d : ℕ} (hpl : SatisfiesPluralityRule (samplingMeasure D f_S) h X U d)
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin dim)} (hS : IsIIDSample S (samplingMeasure D f_S) P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (β : ℝ) {K : ℝ → ℝ} {L_K : ℝ≥0} (hK_lip : LipschitzWith L_K K)
    (hK_tend : Tendsto K (cocompact ℝ) (𝓝 0))
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_unimodal : ∀ u, u ≠ 0 → K u < K 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ bandwidth : ℝ, 0 < bandwidth → bandwidth ≤ h₀ →
      |kdeMode (fun k : exposureSupportIndices (samplingMeasure D f_S) h X d ↦
          β + confounderExposureRatio (samplingMeasure D f_S) h X U k.1) K bandwidth - β| < r ∧
        Tendsto (fun n : ℕ ↦
          P.real {ω : Ω | r ≤ |basisVotingModeEst (samplingMeasure D f_S) h X d
            (fun m k ω' ↦ dropOneCandidateEst β X U h S ε d k.1 m ω') K bandwidth n ω - β|})
          atTop (𝓝 0) :=
  exists_bandwidth_tendsto_measureReal_basisVotingModeEst_dropOne_measure_of_tendsto_zero hb
    hX_meas (hX.mono_exponent (by norm_num)) hU_meas (hU.mono_exponent (by norm_num))
    hpl hS hε_indep hε_meas hε_ident hSε hε_L2 hε_mean β hK_lip hK_tend hK_nonneg hK_unimodal hr

end ModeLocalizationConsistency

/-! ### 3. Concrete Gaussian-Kernel Witness on the Walsh Basis -/

section GaussianWitness

private lemma basisCoeff_walsh_sum (c : ℕ → ℝ) (k : ℕ) :
    basisCoeff unitIntervalVolume walshFun
      (fun s ↦ ∑ m ∈ Finset.range 5, c m * walshFun m s) k =
      if k < 5 then c k else 0 := by
  have hb := isSpatialL4Basis_walshFun
  have hpt : (fun s ↦ (∑ m ∈ Finset.range 5, c m * walshFun m s) * walshFun k s) =
      fun s ↦ ∑ m ∈ Finset.range 5, c m * (walshFun m s * walshFun k s) := by
    ext s; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [basisCoeff_def, hpt,
    integral_finsetSum (f := fun m s ↦ c m * (walshFun m s * walshFun k s)) _ fun m _ ↦
      ((hb.memLp_two m).integrable_mul (hb.memLp_two k)).const_mul (c m)]
  have hterm : ∀ m ∈ Finset.range 5,
      ∫ s, c m * (walshFun m s * walshFun k s) ∂unitIntervalVolume =
        if k = m then c m else 0 := fun m _ ↦ by
    rw [integral_const_mul, hb.integral_mul m k]
    by_cases h : m = k
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  simp only [Finset.mem_range]

private lemma basisCoeff_walshWitnessX (k : ℕ) :
    basisCoeff unitIntervalVolume walshFun
      (fun s ↦ 2 * walshFun 1 s + 3 * walshFun 2 s + walshFun 3 s + walshFun 4 s) k =
      if k = 1 then 2 else if k = 2 then 3 else if k = 3 then 1 else if k = 4 then 1 else 0 := by
  let c : ℕ → ℝ := fun m ↦
    if m = 1 then 2 else if m = 2 then 3 else if m = 3 then 1 else if m = 4 then 1 else 0
  have heq : (fun s ↦ 2 * walshFun 1 s + 3 * walshFun 2 s + walshFun 3 s + walshFun 4 s) =
      fun s ↦ ∑ m ∈ Finset.range 5, c m * walshFun m s := by
    ext s; simp [Finset.sum_range_succ, c]
  rw [heq, basisCoeff_walsh_sum]
  dsimp only [c]; split_ifs <;> first | rfl | omega

private lemma basisCoeff_walshWitnessU (k : ℕ) :
    basisCoeff unitIntervalVolume walshFun
      (fun s ↦ walshFun 0 s + walshFun 1 s + 2 * walshFun 2 s) k =
      if k = 0 then 1 else if k = 1 then 1 else if k = 2 then 2 else 0 := by
  let c : ℕ → ℝ := fun m ↦ if m = 0 then 1 else if m = 1 then 1 else if m = 2 then 2 else 0
  have heq : (fun s ↦ walshFun 0 s + walshFun 1 s + 2 * walshFun 2 s) =
      fun s ↦ ∑ m ∈ Finset.range 5, c m * walshFun m s := by
    ext s; simp [Finset.sum_range_succ, c]
  rw [heq, basisCoeff_walsh_sum]
  dsimp only [c]; split_ifs <;> first | rfl | omega

private lemma satisfiesPluralityRule_walshWitness :
    SatisfiesPluralityRule unitIntervalVolume walshFun
      (fun s ↦ 2 * walshFun 1 s + 3 * walshFun 2 s + walshFun 3 s + walshFun 4 s)
      (fun s ↦ walshFun 0 s + walshFun 1 s + 2 * walshFun 2 s) 5 := by
  let X : ℝ → ℝ := fun s ↦ 2 * walshFun 1 s + 3 * walshFun 2 s + walshFun 3 s + walshFun 4 s
  let U : ℝ → ℝ := fun s ↦ walshFun 0 s + walshFun 1 s + 2 * walshFun 2 s
  have hexp : exposureSupportIndices unitIntervalVolume walshFun X 5 = {1, 2, 3, 4} := by
    ext k; rw [mem_exposureSupportIndices_iff, basisCoeff_walshWitnessX]; fin_cases k <;> simp
  have hunc : unconfoundedIndices unitIntervalVolume walshFun X U 5 = {3, 4} := by
    ext k
    rw [mem_unconfoundedIndices_iff, basisCoeff_walshWitnessX, basisCoeff_walshWitnessU]
    fin_cases k <;> simp
  have hcard_unc : (unconfoundedIndices unitIntervalVolume walshFun X U 5).card = 2 := by
    rw [hunc]; decide
  refine satisfiesPluralityRule_iff.mpr fun ν hν ↦ ?_
  rw [ratioCluster_zero_eq_unconfoundedIndices, hcard_unc]
  have hsub12 : ratioCluster unitIntervalVolume walshFun X U 5 ν ⊆ {1, 2} := by
    intro k hk
    obtain ⟨hk_exp, hk_rat⟩ := mem_ratioCluster_iff.mp hk
    rw [hexp] at hk_exp
    rw [confounderExposureRatio_apply, basisCoeff_walshWitnessU, basisCoeff_walshWitnessX] at hk_rat
    fin_cases k
    · simp at hk_exp
    · simp
    · simp
    · exfalso; apply hν; norm_num at hk_rat; exact hk_rat.symm
    · exfalso; apply hν; norm_num at hk_rat; exact hk_rat.symm
  by_contra! hge
  have hcard12 : ({1, 2} : Finset (Fin 5)).card = 2 := by decide
  have heq : ratioCluster unitIntervalVolume walshFun X U 5 ν = {1, 2} :=
    Finset.eq_of_subset_of_card_le hsub12 (by rw [hcard12]; exact hge)
  have hr1 := (mem_ratioCluster_iff.mp (by rw [heq]; simp :
    (1 : Fin 5) ∈ ratioCluster unitIntervalVolume walshFun X U 5 ν)).2
  have hr2 := (mem_ratioCluster_iff.mp (by rw [heq]; simp :
    (2 : Fin 5) ∈ ratioCluster unitIntervalVolume walshFun X U 5 ν)).2
  rw [confounderExposureRatio_apply, basisCoeff_walshWitnessU, basisCoeff_walshWitnessX] at hr1 hr2
  norm_num at hr1 hr2
  linarith

/-- Concrete Gaussian-kernel mode-localization witness on `unitIntervalVolume` with the Walsh basis
`walshFun`, exposure `X = 2 w_1 + 3 w_2 + w_3 + w_4`, confounder `U = w_0 + w_1 + 2 w_2`,
truncation `d = 5`, and independent location–Rademacher product measure
`unitIntervalRademacherMeasure unitIntervalVolume`: for every `β : ℝ` and every tolerance `r > 0`,
there exists `h₀ > 0` such that for all `0 < bandwidth ≤ h₀`, both the `projCandidateEst` and
`dropOneCandidateEst` basis-voting estimators using `gaussianKernel` satisfy
`P.real {ω | r ≤ |basisVotingModeEst ... n ω - β|} → 0`. -/
theorem gaussianKernel_modeLocalization_witness (β : ℝ) {r : ℝ} (hr : 0 < r) :
    let X : ℝ → ℝ := fun s ↦ 2 * walshFun 1 s + 3 * walshFun 2 s + walshFun 3 s + walshFun 4 s
    let U : ℝ → ℝ := fun s ↦ walshFun 0 s + walshFun 1 s + 2 * walshFun 2 s
    SatisfiesPluralityRule unitIntervalVolume walshFun X U 5 ∧
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ bandwidth : ℝ, 0 < bandwidth → bandwidth ≤ h₀ →
        |kdeMode (fun k : exposureSupportIndices unitIntervalVolume walshFun X 5 ↦
            β + confounderExposureRatio unitIntervalVolume walshFun X U k.1)
          gaussianKernel bandwidth - β| < r ∧
          Tendsto (fun n : ℕ ↦
            (unitIntervalRademacherMeasure unitIntervalVolume).real
              {ω | r ≤ |basisVotingModeEst unitIntervalVolume walshFun X 5
                (fun m k ω' ↦ projCandidateEst β X U walshFun locCoord radNoiseCoord k.1 m ω')
                gaussianKernel bandwidth n ω - β|})
            atTop (𝓝 0) ∧
          Tendsto (fun n : ℕ ↦
            (unitIntervalRademacherMeasure unitIntervalVolume).real
              {ω | r ≤ |basisVotingModeEst unitIntervalVolume walshFun X 5
                (fun m k ω' ↦
                  dropOneCandidateEst β X U walshFun locCoord radNoiseCoord 5 k.1 m ω')
                gaussianKernel bandwidth n ω - β|})
            atTop (𝓝 0) := by
  intro X U
  have hb := isSpatialL4Basis_walshFun
  have hpl : SatisfiesPluralityRule unitIntervalVolume walshFun X U 5 :=
    satisfiesPluralityRule_walshWitness
  have hX_meas : Measurable X :=
    ((((hb.measurable 1).const_mul 2).add ((hb.measurable 2).const_mul 3)).add
      (hb.measurable 3)).add (hb.measurable 4)
  have hU_meas : Measurable U :=
    ((hb.measurable 0).add (hb.measurable 1)).add ((hb.measurable 2).const_mul 2)
  have hX_L2 : MemLp X 2 unitIntervalVolume :=
    ((((hb.memLp_two 1).const_mul 2).add ((hb.memLp_two 2).const_mul 3)).add
      (hb.memLp_two 3)).add (hb.memLp_two 4)
  have hU_L2 : MemLp U 2 unitIntervalVolume :=
    ((hb.memLp_two 0).add (hb.memLp_two 1)).add ((hb.memLp_two 2).const_mul 2)
  obtain ⟨hS, hε_indep, hε_meas, hε_ident, hSε, _, hε_mean, _⟩ :=
    radNoiseCoord_properties unitIntervalVolume
  have hrad_L2 : MemLp (id : ℝ → ℝ) 2 TauCeti.Probability.rademacherMeasure :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (TauCeti.Probability.integrable_pow_rademacherMeasure 2)
  have hε0_mp : MeasurePreserving (radNoiseCoord 0)
      (unitIntervalRademacherMeasure unitIntervalVolume) TauCeti.Probability.rademacherMeasure :=
    ⟨hε_meas 0,
      (isIIDSample_radNoiseCoord_unitIntervalRademacherMeasure unitIntervalVolume).map_eq 0⟩
  have hε_L2 : MemLp (radNoiseCoord 0) 2 (unitIntervalRademacherMeasure unitIntervalVolume) :=
    hrad_L2.comp_measurePreserving hε0_mp
  obtain ⟨_, hG_nonneg, hG_unimodal, hG_tend, L_G, hG_lip⟩ := gaussianKernel_properties
  obtain ⟨h₀, hh₀_pos, hh₀⟩ :=
    exists_bandwidth_tendsto_measureReal_basisVotingModeEst_of_tendsto_zero hpl β hG_lip hG_tend
      hG_nonneg hG_unimodal hr
  refine ⟨hpl, h₀, hh₀_pos, fun bandwidth hb_pos hb_le ↦ ?_⟩
  obtain ⟨hball, hconsist⟩ := hh₀ bandwidth hb_pos hb_le
  refine ⟨hball, ?_, ?_⟩
  · exact hconsist (unitIntervalRademacherMeasure unitIntervalVolume)
      (fun m k ω' ↦ projCandidateEst β X U walshFun locCoord radNoiseCoord k.1 m ω') fun k ↦
      tendstoInMeasure_projCandidateEst_measure hb hX_meas hX_L2 hU_meas hU_L2 hS hε_indep hε_meas
        hε_ident hSε hε_L2 hε_mean β k.2
  · exact hconsist (unitIntervalRademacherMeasure unitIntervalVolume)
      (fun m k ω' ↦ dropOneCandidateEst β X U walshFun locCoord radNoiseCoord 5 k.1 m ω') fun k ↦
      tendstoInMeasure_dropOneCandidateEst_measure hb hX_meas hX_L2 hU_meas hU_L2 hS hε_indep
        hε_meas hε_ident hSε hε_L2 hε_mean β k.2

end GaussianWitness

end Papers.arxiv_2510_22464
