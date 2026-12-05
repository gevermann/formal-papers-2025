module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Dolinsky, "Exponential hedging for the
   Ornstein–Uhlenbeck process in the presence of linear price impact", arXiv:2509.25472,
   https://arxiv.org/abs/2509.25472, DOI: https://doi.org/10.1017/jpr.2026.10124. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25472.DualSimpleApprox
public import TauCeti.Probability.Process.Filtration.Natural

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Two-Step Null-Augmented Filtration Transfer

This module establishes the two-step null-augmented natural filtration transfer
`(W, P) → (Bhat, R) → (W^Q, Q)` used to invoke Brownian martingale representation under every
simple dual probability measure `simpleDualMeasure` in Lemma 2.1 (`\label{lem1}`, `\eqref{3}`).

## Main declarations

* `Papers.«arxiv-2509.25472».filtration_le_nullAugment_ouRefBrownian`: if `ℱ t` lies in the
  `P`-null-augmented natural filtration of `W` on `[0, T]`, then `ℱ t` lies in the
  `refMeasure`-null-augmented natural filtration of `ouRefBrownian μ S₀ W T` on `[0, T]`.
* `Papers.«arxiv-2509.25472».filtration_le_nullAugment_simpleDualBrownian`: for any
  `IsSimpleDualRate ℱ T η`, `ℱ t` further lies in the `simpleDualMeasure`-null-augmented natural
  filtration of `simpleDualBrownian μ S₀ W T η` on `[0, T]`.

## Source correspondence

* Section 2, Lemma 2.1 (`\label{lem1}`), `\eqref{3}`, lines 342–371 of
  `arxiv.tex`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

private lemma measurable_strongly_mul_const {Ω : Type*} (m₁ : MeasurableSpace Ω) {f : Ω → ℝ}
    (hf : StronglyMeasurable[m₁] f) (c : ℝ) : Measurable[m₁] (fun ω ↦ f ω * c) :=
  let _ : MeasurableSpace Ω := m₁
  hf.measurable.mul_const c

private lemma measurable_zero_space {Ω : Type*} (m₁ : MeasurableSpace Ω) :
    Measurable[m₁] (0 : Ω → ℝ) :=
  let _ : MeasurableSpace Ω := m₁
  measurable_zero

section FiltrationTransfer

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma riemannSum_tendsto_setIntegral {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ≥0) :
    Tendsto
      (fun N : ℕ ↦ ((s : ℝ) / ((N : ℝ) + 1)) * ∑ k ∈ Finset.range (N + 1),
        f (((k : ℝ) + 1) / ((N : ℝ) + 1) * (s : ℝ)))
      atTop (𝓝 (∫ u in (0 : ℝ)..(s : ℝ), f u)) := by
  rcases eq_or_lt_of_le s.coe_nonneg with hs0 | hs_pos
  · have hs_eq : (s : ℝ) = 0 := hs0.symm
    simp only [hs_eq, zero_div, zero_mul, intervalIntegral.integral_same]
    exact tendsto_const_nhds
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have huc := (isCompact_Icc (a := (0 : ℝ)) (b := (s : ℝ))).uniformContinuousOn_of_continuous
      hf.continuousOn
    have hε2s : 0 < ε / (2 * (s : ℝ)) := div_pos hε (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (s : ℝ))) hε2s
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos hδ_pos hs_pos)
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hh_lt : (s : ℝ) / ((N : ℝ) + 1) < δ := by
      have h1 : (1 : ℝ) / ((N : ℝ) + 1) ≤ (1 : ℝ) / ((N₀ : ℝ) + 1) := by
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hN)
      calc (s : ℝ) / ((N : ℝ) + 1)
          = (s : ℝ) * (1 / ((N : ℝ) + 1)) := by ring
        _ ≤ (s : ℝ) * (1 / ((N₀ : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 hs_pos.le
        _ < (s : ℝ) * (δ / (s : ℝ)) := mul_lt_mul_of_pos_left hN₀ hs_pos
        _ = δ := mul_div_cancel₀ δ hs_pos.ne'
    let x : ℕ → ℝ := fun k ↦ (k : ℝ) / ((N : ℝ) + 1) * (s : ℝ)
    have hx_mono : ∀ k ≤ N + 1, x k ∈ Icc (0 : ℝ) (s : ℝ) := fun k hk ↦ by
      refine ⟨by dsimp [x]; positivity, ?_⟩
      dsimp only [x]
      have hk1 : (k : ℝ) / ((N : ℝ) + 1) ≤ 1 :=
        (div_le_one hN_pos).mpr (by exact_mod_cast hk)
      nlinarith [hs_pos.le]
    have hx0 : x 0 = 0 := by simp [x]
    have hxN : x (N + 1) = (s : ℝ) := by
      dsimp only [x]; push_cast; field_simp [hN_pos.ne']
    have hstep (k : ℕ) : x (k + 1) - x k = (s : ℝ) / ((N : ℝ) + 1) := by
      dsimp only [x]; push_cast; ring
    have hInt_split : (∫ u in (0 : ℝ)..(s : ℝ), f u) =
        ∑ k ∈ Finset.range (N + 1), ∫ u in x k..x (k + 1), f u := by
      rw [← hx0, ← hxN]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
        hf.intervalIntegrable (x k) (x (k + 1))).symm
    have hRS_split : ((s : ℝ) / ((N : ℝ) + 1)) * ∑ k ∈ Finset.range (N + 1), f (x (k + 1)) =
        ∑ k ∈ Finset.range (N + 1), ∫ _ in x k..x (k + 1), f (x (k + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, hstep k]
    have hdist_eq : dist (((s : ℝ) / ((N : ℝ) + 1)) * ∑ k ∈ Finset.range (N + 1),
          f (((k : ℝ) + 1) / ((N : ℝ) + 1) * (s : ℝ))) (∫ u in (0 : ℝ)..(s : ℝ), f u) =
        |∑ k ∈ Finset.range (N + 1),
          ((∫ _ in x k..x (k + 1), f (x (k + 1))) - ∫ u in x k..x (k + 1), f u)| := by
      have hRS_eq : ((s : ℝ) / ((N : ℝ) + 1)) * ∑ k ∈ Finset.range (N + 1),
            f (((k : ℝ) + 1) / ((N : ℝ) + 1) * (s : ℝ)) =
          ∑ k ∈ Finset.range (N + 1), ∫ _ in x k..x (k + 1), f (x (k + 1)) := by
        rw [← hRS_split]
        have hx1 : ∀ k : ℕ, ((k : ℝ) + 1) / ((N : ℝ) + 1) * (s : ℝ) = x (k + 1) := fun k ↦ by
          dsimp [x]; push_cast; rfl
        simp_rw [hx1]
      rw [Real.dist_eq, hRS_eq, hInt_split, ← Finset.sum_sub_distrib]
    rw [hdist_eq]
    have hle_sum : |∑ k ∈ Finset.range (N + 1),
          ((∫ _ in x k..x (k + 1), f (x (k + 1))) - ∫ u in x k..x (k + 1), f u)| ≤
        ∑ k ∈ Finset.range (N + 1),
          |(∫ _ in x k..x (k + 1), f (x (k + 1))) - ∫ u in x k..x (k + 1), f u| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm_le : ∀ k ∈ Finset.range (N + 1),
        |(∫ _ in x k..x (k + 1), f (x (k + 1))) - ∫ u in x k..x (k + 1), f u| ≤
          ((s : ℝ) / ((N : ℝ) + 1)) * (ε / (2 * (s : ℝ))) := fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      have hxk_le : x k ≤ x (k + 1) := by rw [← sub_nonneg, hstep k]; positivity
      rw [← intervalIntegral.integral_sub intervalIntegrable_const
        (hf.intervalIntegrable (x k) (x (k + 1)))]
      calc |∫ u in x k..x (k + 1), (f (x (k + 1)) - f u)|
          ≤ ∫ u in x k..x (k + 1), |f (x (k + 1)) - f u| :=
            intervalIntegral.abs_integral_le_integral_abs hxk_le
        _ ≤ ∫ _ in x k..x (k + 1), (ε / (2 * (s : ℝ))) := by
            refine intervalIntegral.integral_mono_on hxk_le
              ((continuous_const.sub hf).abs.intervalIntegrable _ _)
              intervalIntegrable_const fun u hu ↦ ?_
            have hu_mem : u ∈ Icc (0 : ℝ) (s : ℝ) :=
              ⟨(hx_mono k hk'.le).1.trans hu.1, hu.2.trans (hx_mono (k + 1) hk').2⟩
            have hxk1_mem : x (k + 1) ∈ Icc (0 : ℝ) (s : ℝ) := hx_mono (k + 1) hk'
            have hdist : dist u (x (k + 1)) < δ := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub]
              have : x (k + 1) - u ≤ x (k + 1) - x k := sub_le_sub_left hu.1 _
              rw [hstep k] at this
              exact this.trans_lt hh_lt
            have hd := hδ u hu_mem (x (k + 1)) hxk1_mem hdist
            rw [Real.dist_eq, abs_sub_comm] at hd
            exact hd.le
        _ = ((s : ℝ) / ((N : ℝ) + 1)) * (ε / (2 * (s : ℝ))) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hstep k]
    calc |∑ k ∈ Finset.range (N + 1),
          ((∫ _ in x k..x (k + 1), f (x (k + 1))) - ∫ u in x k..x (k + 1), f u)|
        ≤ ∑ _ ∈ Finset.range (N + 1), ((s : ℝ) / ((N : ℝ) + 1)) * (ε / (2 * (s : ℝ))) :=
          hle_sum.trans (Finset.sum_le_sum hterm_le)
      _ = ((N : ℝ) + 1) * (((s : ℝ) / ((N : ℝ) + 1)) * (ε / (2 * (s : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
      _ = ε / 2 := by field_simp [hN_pos.ne', hs_pos.ne']
      _ < ε := half_lt_self hε

private lemma measurable_integral_ouRefBrownian_natural (μ S₀ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {T : ℝ≥0}
    (hBhat_meas : ∀ t, StronglyMeasurable (ouRefBrownian μ S₀ W T t)) (s : ℝ≥0) :
    Measurable[Filtration.natural (ouRefBrownian μ S₀ W T) hBhat_meas s]
      (fun ω ↦ ∫ u in Ioc 0 s, (μ - S₀ - ouRefBrownian μ S₀ W T u ω) ∂nnvolume) := by
  let Bhat := ouRefBrownian μ S₀ W T
  let 𝒢 := Filtration.natural Bhat hBhat_meas
  let approx : ℕ → Ω → ℝ := fun N ω ↦
    ((s : ℝ) / ((N : ℝ) + 1)) * ∑ k ∈ Finset.range (N + 1),
      (μ - S₀ - Bhat ⟨((k : ℝ) + 1) / ((N : ℝ) + 1) * (s : ℝ), by positivity⟩ ω)
  have happrox_meas (N : ℕ) : Measurable[𝒢 s] (approx N) := by
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    let t_k : ℝ≥0 := ⟨((k : ℝ) + 1) / ((N : ℝ) + 1) * (s : ℝ), by positivity⟩
    have htk_le : t_k ≤ s := by
      change ((k : ℝ) + 1) / ((N : ℝ) + 1) * (s : ℝ) ≤ (s : ℝ)
      have hk1 : ((k : ℝ) + 1) / ((N : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_le_of_lt hk')
      nlinarith [s.coe_nonneg]
    have hB_m : Measurable[𝒢 s] (Bhat t_k) :=
      ((Filtration.stronglyAdapted_natural hBhat_meas t_k).measurable).mono (𝒢.mono htk_le) le_rfl
    exact measurable_const.sub hB_m
  have hlim (ω : Ω) : Tendsto (fun N ↦ approx N ω) atTop
      (𝓝 (∫ u in Ioc 0 s, (μ - S₀ - Bhat u ω) ∂nnvolume)) := by
    let f : ℝ → ℝ := fun u ↦ μ - S₀ - Bhat u.toNNReal ω
    have hf_cont : Continuous f :=
      continuous_const.sub ((continuous_ouRefBrownian μ S₀ (hWc ω)).comp continuous_real_toNNReal)
    have hint_eq : (∫ u in Ioc 0 s, (μ - S₀ - Bhat u ω) ∂nnvolume) =
        ∫ u in (0 : ℝ)..(s : ℝ), f u := by
      rw [← setIntegral_Ioc_nnvolume_eq_intervalIntegral_real]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by simp [f, Bhat, Real.toNNReal_coe]
    rw [hint_eq]
    have hrt := riemannSum_tendsto_setIntegral hf_cont s
    refine hrt.congr fun N ↦ ?_
    dsimp only [approx, f]
    have heq_sum : (∑ k ∈ Finset.range (N + 1),
          (μ - S₀ - Bhat (((((k : ℝ) + 1) / ((N : ℝ) + 1) * (s : ℝ))).toNNReal) ω)) =
        ∑ k ∈ Finset.range (N + 1),
          (μ - S₀ - Bhat ⟨((k : ℝ) + 1) / ((N : ℝ) + 1) * (s : ℝ), by positivity⟩ ω) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hnn : ((((k : ℝ) + 1) / ((N : ℝ) + 1) * (s : ℝ))).toNNReal =
          (⟨((k : ℝ) + 1) / ((N : ℝ) + 1) * (s : ℝ), by positivity⟩ : ℝ≥0) := by
        ext; exact Real.coe_toNNReal _ (by positivity)
      rw [hnn]
    rw [heq_sum]
  let _ : MeasurableSpace Ω := 𝒢 s
  exact measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr hlim)

/-- **Two-step filtration transfer (Step 1: `(W, P) → (Bhat, R)`)**: if `ℱ t` is contained in the
`P`-null-augmented natural filtration of `W` for all `t ≤ T`, then `ℱ t` is also contained in the
`refMeasure`-null-augmented natural filtration of `ouRefBrownian μ S₀ W T` for all `t ≤ T`. -/
theorem filtration_le_nullAugment_ouRefBrownian {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {T : ℝ≥0}
    (hW_meas : ∀ t, StronglyMeasurable (W t))
    (hnat : ∀ t ≤ T, ℱ t ≤ (Filtration.natural W hW_meas).nullAugment P t)
    (hBhat_meas : ∀ t, StronglyMeasurable (ouRefBrownian μ S₀ W T t)) :
    ∀ t ≤ T, ℱ t ≤ (Filtration.natural (ouRefBrownian μ S₀ W T) hBhat_meas).nullAugment
      (refMeasure hW μ S₀ T) t := by
  let Bhat := ouRefBrownian μ S₀ W T
  let R := refMeasure hW μ S₀ T
  let 𝒢 := Filtration.natural Bhat hBhat_meas
  have hPR : P ≪ R := absolutelyContinuous_refMeasure hW hWc μ S₀ T
  have hRP : R ≪ P := refMeasure_absolutelyContinuous hW μ S₀ T
  have hW_le_nullP : ∀ s ≤ T, Measurable[𝒢.nullAugment P s] (W s) := by
    intro s hsT
    let f : Ω → ℝ := fun ω ↦ Bhat s ω - ∫ u in Ioc 0 s, (μ - S₀ - Bhat u ω) ∂nnvolume
    have hf_meas : Measurable[𝒢 s] f :=
      (Filtration.stronglyAdapted_natural hBhat_meas s).measurable.sub
        (measurable_integral_ouRefBrownian_natural μ S₀ hWc hBhat_meas s)
    have hWf_ae : W s =ᵐ[P] f := by
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω hW0
      change W s ω = Bhat s ω - ∫ u in Ioc 0 s, (μ - S₀ - Bhat u ω) ∂nnvolume
      have hB_int := ouCenteredPrice_eq_integral μ S₀ (hWc ω) s
      have hBhat_s : Bhat s ω = ouCenteredPrice μ S₀ W s ω + W 0 ω :=
        ouRefBrownian_eq_ouCenteredPrice_add_zero μ S₀ (hWc ω) hsT
      have hcongr : (∫ u in Ioc 0 s, (μ - S₀ - Bhat u ω) ∂nnvolume) =
          ∫ u in Ioc 0 s, (μ - S₀ - ouCenteredPrice μ S₀ W u ω) ∂nnvolume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
        dsimp only [Bhat]
        rw [ouRefBrownian_eq_ouCenteredPrice_add_zero μ S₀ (hWc ω) (hu.2.trans hsT), hW0, add_zero]
      rw [hcongr, hBhat_s, hW0, add_zero]
      linarith
    intro A hA
    rw [Filtration.measurableSet_nullAugment_iff]
    refine ⟨f ⁻¹' A, hf_meas hA, ?_⟩
    filter_upwards [hWf_ae] with ω hω
    simp only [Set.mem_preimage, hω]
  have hnatW_le : ∀ t ≤ T, Filtration.natural W hW_meas t ≤ 𝒢.nullAugment P t := by
    intro t htT
    refine iSup₂_le fun s hst ↦ ?_
    exact (measurable_iff_comap_le.mp (hW_le_nullP s (hst.trans htT))).trans
      ((𝒢.nullAugment P).mono hst)
  intro t htT A hA
  obtain ⟨C, hC, hAC⟩ := (Filtration.measurableSet_nullAugment_iff _ _ _ _).mp (hnat t htT A hA)
  obtain ⟨D, hD, hCD⟩ := (Filtration.measurableSet_nullAugment_iff _ _ _ _).mp
    (hnatW_le t htT C hC)
  rw [Filtration.measurableSet_nullAugment_iff]
  exact ⟨D, hD, hRP (EventuallyEqSet.trans hAC hCD)⟩

/-- **Two-step filtration transfer (Step 2: `(Bhat, R) → (W^Q, Q)`)**: for any
`IsSimpleDualRate ℱ T η`, the `simpleDualMeasure`-null-augmented natural filtration of
`W^Q = simpleDualBrownian μ S₀ W T η` still contains `ℱ t` for every `t ≤ T`. -/
theorem filtration_le_nullAugment_simpleDualBrownian {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {T : ℝ≥0}
    (hBhat_meas : ∀ t, StronglyMeasurable (ouRefBrownian μ S₀ W T t))
    (hnat_R : ∀ t ≤ T, ℱ t ≤ (Filtration.natural (ouRefBrownian μ S₀ W T) hBhat_meas).nullAugment
      (refMeasure hW μ S₀ T) t)
    {η : ℝ≥0 → Ω → ℝ} (hη : IsSimpleDualRate ℱ T η)
    (hWQ_meas : ∀ t, StronglyMeasurable (simpleDualBrownian μ S₀ W T η t)) :
    ∀ t ≤ T, ℱ t ≤ (Filtration.natural (simpleDualBrownian μ S₀ W T η) hWQ_meas).nullAugment
      (simpleDualMeasure hW hWc μ S₀ T η) t := by
  let Bhat := ouRefBrownian μ S₀ W T
  let R := refMeasure hW μ S₀ T
  let Q := simpleDualMeasure hW hWc μ S₀ T η
  let W_Q := simpleDualBrownian μ S₀ W T η
  let ℋ := Filtration.natural W_Q hWQ_meas
  let 𝒢 := Filtration.natural Bhat hBhat_meas
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  obtain ⟨_, hQR, _, _, _, _, _⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure_of_isSimpleDualRate hW hWc μ S₀ T hη
  obtain ⟨n, τ, a, _, _, hτ0, hτ, hτn, ha, _, rfl⟩ := (isSimpleDualRate_iff ℱ T η).mp hη
  have hstep_Bhat : ∀ (t_lim : ℝ≥0), t_lim ≤ T →
      (∀ i < n, τ i < t_lim → ℱ (τ i) ≤ ℋ.nullAugment Q t_lim) →
      Measurable[ℋ.nullAugment Q t_lim] (Bhat t_lim) := by
    intro t_lim htT ha_meas
    have hint_eq (ω : Ω) : (∫ s in Ioc 0 t_lim, simpleHolding τ n a s ω ∂nnvolume) =
        ∑ i ∈ Finset.range n, a i ω *
          ((min (τ (i + 1)) t_lim : ℝ) - (min (τ i) t_lim : ℝ)) := by
      have hcongr : (∫ s in Ioc 0 t_lim, simpleHolding τ n a s ω ∂nnvolume) =
          ∫ s in Ioc 0 t_lim,
            (∑ i ∈ Finset.range n,
              (Ioc (τ i) (τ (i + 1))).indicator (fun _ ↦ a i ω) s) ∂nnvolume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        rw [simpleHolding_def]
      have hint_term : ∀ i ∈ Finset.range n,
          IntegrableOn (fun s ↦ (Ioc (τ i) (τ (i + 1))).indicator (fun _ ↦ a i ω) s)
            (Ioc 0 t_lim) nnvolume := fun i _ ↦
        (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top) :
          IntegrableOn (fun _ : ℝ≥0 ↦ a i ω) (Ioc 0 t_lim) nnvolume).indicator
          measurableSet_Ioc
      rw [hcongr, integral_finsetSum _ hint_term]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have hτi_mono : τ i ≤ τ (i + 1) := hτ hi'.le hi' (Nat.le_succ i)
      have hI : Ioc 0 t_lim ∩ Ioc (τ i) (τ (i + 1)) =
          Ioc (min (τ i) t_lim) (min (τ (i + 1)) t_lim) := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_Ioc]
        constructor
        · rintro ⟨⟨_, hs1⟩, hs2, hs3⟩
          exact ⟨lt_of_le_of_lt (min_le_left _ _) hs2, le_min hs3 hs1⟩
        · rintro ⟨h_lt, h_le⟩
          obtain ⟨h_le1, h_le2⟩ := le_min_iff.mp h_le
          rcases le_or_gt t_lim (τ i) with hti | hti
          · have hmin1 : min (τ i) t_lim = t_lim := min_eq_right hti
            rw [hmin1] at h_lt
            exact False.elim (h_lt.not_ge h_le2)
          · have hmin1 : min (τ i) t_lim = τ i := min_eq_left hti.le
            rw [hmin1] at h_lt
            exact ⟨⟨(bot_le : 0 ≤ τ i).trans_lt h_lt, h_le2⟩, h_lt, h_le1⟩
      have hmin_le : min (τ i) t_lim ≤ min (τ (i + 1)) t_lim := min_le_min hτi_mono le_rfl
      rw [setIntegral_indicator measurableSet_Ioc, hI, setIntegral_const, smul_eq_mul,
        Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hmin_le,
        NNReal.coe_min, NNReal.coe_min, mul_comm]
    have hterm_meas : ∀ i ∈ Finset.range n,
        Measurable[ℋ.nullAugment Q t_lim]
          (fun ω ↦ a i ω * ((min (τ (i + 1)) t_lim : ℝ) - (min (τ i) t_lim : ℝ))) := by
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      have hτi_mono : τ i ≤ τ (i + 1) := hτ hi'.le hi' (Nat.le_succ i)
      by_cases hti : τ i < t_lim
      · exact measurable_strongly_mul_const (ℋ.nullAugment Q t_lim)
          ((ha i hi').mono (ha_meas i hi' hti)) _
      · have hle : t_lim ≤ τ i := le_of_not_gt hti
        have hzero : (fun ω ↦ a i ω *
            ((min (τ (i + 1)) t_lim : ℝ) - (min (τ i) t_lim : ℝ))) = 0 := by
          ext ω
          rw [min_eq_right (NNReal.coe_le_coe.mpr (hle.trans hτi_mono)),
            min_eq_right (NNReal.coe_le_coe.mpr hle), sub_self, mul_zero]
          rfl
        rw [hzero]
        exact measurable_zero_space (ℋ.nullAugment Q t_lim)
    have hint_meas : Measurable[ℋ.nullAugment Q t_lim]
        (fun ω ↦ ∫ s in Ioc 0 t_lim, simpleHolding τ n a s ω ∂nnvolume) := by
      have heq : (fun ω ↦ ∫ s in Ioc 0 t_lim, simpleHolding τ n a s ω ∂nnvolume) =
          fun ω ↦ ∑ i ∈ Finset.range n,
            a i ω * ((min (τ (i + 1)) t_lim : ℝ) - (min (τ i) t_lim : ℝ)) :=
        funext hint_eq
      rw [heq]
      exact Finset.measurable_sum _ hterm_meas
    have hWQ_m : Measurable[ℋ.nullAugment Q t_lim] (W_Q t_lim) :=
      ((Filtration.stronglyAdapted_natural hWQ_meas t_lim).measurable).mono
        (ℋ.le_nullAugment Q t_lim) le_rfl
    have hBhat_eq : Bhat t_lim = fun ω ↦ W_Q t_lim ω +
        ∫ s in Ioc 0 t_lim, simpleHolding τ n a s ω ∂nnvolume := by
      ext ω
      dsimp only [W_Q, Bhat]
      rw [simpleDualBrownian_apply, girsanovDrift_apply, min_eq_left htT]
      ring
    rw [hBhat_eq]
    exact hWQ_m.add hint_meas
  have hclose : ∀ t ≤ T, (∀ s ≤ t, Measurable[ℋ.nullAugment Q s] (Bhat s)) →
      ℱ t ≤ ℋ.nullAugment Q t := by
    intro t htT hBhat_all
    have h𝒢_le : 𝒢 t ≤ ℋ.nullAugment Q t := by
      refine iSup₂_le fun s hst ↦ ?_
      exact (measurable_iff_comap_le.mp (hBhat_all s hst)).trans ((ℋ.nullAugment Q).mono hst)
    intro A hA
    obtain ⟨C, hC, hAC⟩ :=
      (Filtration.measurableSet_nullAugment_iff _ _ _ _).mp (hnat_R t htT A hA)
    obtain ⟨D, hD, hCD⟩ :=
      (Filtration.measurableSet_nullAugment_iff _ _ _ _).mp (h𝒢_le C hC)
    rw [Filtration.measurableSet_nullAugment_iff]
    exact ⟨D, hD, EventuallyEqSet.trans (hQR hAC) hCD⟩
  have hind : ∀ k ≤ n, (∀ t ≤ τ k, Measurable[ℋ.nullAugment Q t] (Bhat t)) ∧
      (∀ t ≤ τ k, ℱ t ≤ ℋ.nullAugment Q t) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hτ0_le : τ 0 ≤ T := (hτ hk Set.self_mem_Iic hk).trans hτn
      have hBhat0 : ∀ t ≤ τ 0, Measurable[ℋ.nullAugment Q t] (Bhat t) := fun t ht ↦ by
        refine hstep_Bhat t (ht.trans hτ0_le) fun i _ hti ↦ ?_
        have hlt0 : τ i < 0 := by rw [← hτ0]; exact hti.trans_le ht
        exact False.elim (hlt0.not_ge bot_le)
      exact ⟨hBhat0, fun t ht ↦ hclose t (ht.trans hτ0_le) fun s hst ↦ hBhat0 s (hst.trans ht)⟩
    | succ k ih =>
      intro hk1
      have hk : k ≤ n := Nat.le_of_succ_le hk1
      obtain ⟨_, hFk⟩ := ih hk
      have hτk1_le : τ (k + 1) ≤ T := (hτ hk1 Set.self_mem_Iic hk1).trans hτn
      have hBhatk1 : ∀ t ≤ τ (k + 1), Measurable[ℋ.nullAugment Q t] (Bhat t) := fun t ht ↦ by
        refine hstep_Bhat t (ht.trans hτk1_le) fun i hi hti ↦ ?_
        have hi_lt : i < k + 1 := by
          by_contra hge
          have hki : k + 1 ≤ i := not_lt.mp hge
          exact (hti.trans_le ht).not_ge (hτ hk1 hi.le hki)
        have hik : τ i ≤ τ k := hτ hi.le hk (Nat.lt_succ_iff.mp hi_lt)
        exact (hFk (τ i) hik).trans ((ℋ.nullAugment Q).mono hti.le)
      exact ⟨hBhatk1, fun t ht ↦ hclose t (ht.trans hτk1_le) fun s hst ↦ hBhatk1 s (hst.trans ht)⟩
  obtain ⟨_, hFn⟩ := hind n le_rfl
  intro t htT
  refine hclose t htT fun s hst ↦ ?_
  refine hstep_Bhat s (hst.trans htT) fun i hi hsi ↦ ?_
  exact (hFn (τ i) (hτ hi.le Set.self_mem_Iic hi.le)).trans ((ℋ.nullAugment Q).mono hsi.le)

end FiltrationTransfer

end Papers.arxiv_2509_25472

end
