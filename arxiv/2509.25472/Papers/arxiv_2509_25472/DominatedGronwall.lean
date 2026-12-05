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

public import Papers.arxiv_2509_25472.DualDensityBridge

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Bound and Uniform Grönwall Estimate for Dominated Dual Drifts

Proves a pathwise linear supremum bound on `dualRefDrift` (`exists_linear_bound_dualRefDrift`)
and a uniform pathwise Grönwall bound (`exists_gronwall_bound_pathSupSq_of_dominated`) for any
`simpleDualBrownian` whose Girsanov drift `η` is integrable and dominated by `|dualRefDrift|`
on `(0, T]`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.25472».exists_linear_bound_dualRefDrift`: linear pathwise supremum bound on
  `dualRefDrift`.
* `Papers.«arxiv-2509.25472».exists_gronwall_bound_pathSupSq_of_dominated`: uniform Grönwall
  supremum estimate for any `simpleDualBrownian` whose drift is dominated by `|dualRefDrift|`.

## Source correspondence

* Section 2, Lemma 2.1 (`\label{lem1}`), lines 342–371 of
  `arxiv.tex`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

section DominatedGronwall

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma continuous_riccatiP11_cut {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun r : ℝ ↦ riccatiP11 δ (max 0 ((T : ℝ) - r)) :=
  (contDiffOn_riccatiP11 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

private lemma continuous_riccatiP12_cut {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun r : ℝ ↦ riccatiP12 δ (max 0 ((T : ℝ) - r)) :=
  (contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

private lemma continuous_riccatiP22_cut {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun r : ℝ ↦ riccatiP22 δ (max 0 ((T : ℝ) - r)) :=
  (contDiffOn_riccatiP22 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

/-- Pathwise linear growth bound for `dualRefDrift` in terms of
`Real.sqrt (pathSupSq (ouCenteredPrice μ S₀ W) T ω)` (`0 < δ`). -/
theorem exists_linear_bound_dualRefDrift {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) :
    ∃ D₁ D₂ : ℝ, 0 ≤ D₁ ∧ 0 ≤ D₂ ∧ ∀ (t : ℝ≥0) {ω : Ω},
      (Continuous fun s : ℝ≥0 ↦ W s ω) →
      |dualRefDrift δ Φ₀ μ S₀ W T t ω| ≤
        D₁ + D₂ * Real.sqrt (pathSupSq (ouCenteredPrice μ S₀ W) T ω) := by
  obtain ⟨C₃, C₄, hC₃, hC₄, hGh⟩ := exists_linear_bound_dualDensityDrift (W := W) hδ Φ₀ μ S₀ T
  refine ⟨C₃ + C₄ * |S₀| + |μ - S₀|, C₄ + 1, by positivity, by positivity, fun t {ω} hWc ↦ ?_⟩
  rw [dualRefDrift_apply]
  split_ifs with ht
  · have hBc := continuous_ouCenteredPrice μ S₀ hWc
    let MB := Real.sqrt (pathSupSq (ouCenteredPrice μ S₀ W) T ω)
    have hBt : |ouCenteredPrice μ S₀ W t ω| ≤ MB := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_pathSupSq ht hBc)
    have hS_sup : pathSupSq (ouStockPrice μ S₀ W) T ω ≤ (|S₀| + MB) ^ 2 := by
      rw [pathSupSq_apply]
      refine csSup_le ⟨(ouStockPrice μ S₀ W 0 ω) ^ 2, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      have hBs : |ouCenteredPrice μ S₀ W s ω| ≤ MB := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_pathSupSq hs.2 hBc)
      have hSs : |ouStockPrice μ S₀ W s ω| ≤ |S₀| + MB := by
        rw [show ouStockPrice μ S₀ W s ω = S₀ + ouCenteredPrice μ S₀ W s ω by
          rw [ouCenteredPrice_apply]; ring]
        exact (abs_add_le _ _).trans (add_le_add le_rfl hBs)
      dsimp only
      rw [← sq_abs (ouStockPrice μ S₀ W s ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) hSs 2
    have hMS_le : Real.sqrt (pathSupSq (ouStockPrice μ S₀ W) T ω) ≤ |S₀| + MB :=
      (Real.sqrt_le_sqrt hS_sup).trans_eq (Real.sqrt_sq (by positivity))
    have hG_le : |dualDensityDrift δ Φ₀ μ S₀ W T t ω| ≤ C₃ + C₄ * (|S₀| + MB) :=
      (hGh t hWc).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hMS_le hC₄))
    have hY_le : |ouDrift μ S₀ W t ω| ≤ |μ - S₀| + MB := by
      rw [ouDrift_eq_sub_ouCenteredPrice]
      exact (abs_sub _ _).trans (add_le_add le_rfl hBt)
    refine (abs_add_le _ _).trans ?_
    calc |dualDensityDrift δ Φ₀ μ S₀ W T t ω| + |ouDrift μ S₀ W t ω|
        ≤ C₃ + C₄ * (|S₀| + MB) + (|μ - S₀| + MB) := add_le_add hG_le hY_le
      _ = C₃ + C₄ * |S₀| + |μ - S₀| + (C₄ + 1) * MB := by ring
  · rw [abs_zero]; positivity

private lemma continuous_simpleDualBrownian_of_integrableOn (μ S₀ : ℝ) {W η : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {ω : Ω} (hWc : Continuous fun t : ℝ≥0 ↦ W t ω)
    (hη_int : IntegrableOn (fun s ↦ η s ω) (Ioc 0 T) nnvolume) :
    Continuous fun t : ℝ≥0 ↦ simpleDualBrownian μ S₀ W T η t ω := by
  have hBhatc := continuous_ouRefBrownian μ S₀ (T := T) hWc
  let g : ℝ → ℝ := (Ioc (0 : ℝ) (T : ℝ)).indicator fun x ↦ η x.toNNReal ω
  have hint_g : Integrable g volume := by
    have hsub : Set.Ici (0 : ℝ) ∩ Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc (0 : ℝ) (T : ℝ) :=
      Set.inter_eq_right.mpr fun _ hu ↦ Set.mem_Ici.mpr hu.1.le
    have hmap : (nnvolume.restrict (Ioc 0 T)).map ((↑) : ℝ≥0 → ℝ) =
        volume.restrict (Ioc (0 : ℝ) (T : ℝ)) := by
      rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
        NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
        Measure.restrict_restrict measurableSet_Ici, hsub]
    have hIoc : IntegrableOn (fun x : ℝ ↦ η x.toNNReal ω) (Ioc (0 : ℝ) (T : ℝ)) volume := by
      rw [IntegrableOn, ← hmap]
      exact NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr
        (hη_int.congr_fun (fun s _ ↦ by simp [Real.toNNReal_coe]) measurableSet_Ioc)
    exact hIoc.integrable_indicator measurableSet_Ioc
  have hint_cont : Continuous fun r : ℝ ↦ ∫ x in (0 : ℝ)..r, g x :=
    (intervalIntegral.continuous_primitive (fun _ _ ↦ hint_g.intervalIntegrable)) 0
  have heq_nn : ∀ t : ℝ≥0, (∫ s in Ioc 0 (min t T), η s ω ∂nnvolume) =
      ∫ x in (0 : ℝ)..((min t T : ℝ≥0) : ℝ), g x := fun t ↦ by
    rw [← setIntegral_Ioc_nnvolume_eq_intervalIntegral_real]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsT : (s : ℝ) ∈ Ioc (0 : ℝ) (T : ℝ) :=
      ⟨NNReal.coe_pos.mpr hs.1, (NNReal.coe_le_coe.mpr hs.2).trans (NNReal.coe_le_coe.mpr
        (min_le_right t T))⟩
    simp [g, Set.indicator_of_mem hsT, Real.toNNReal_coe]
  have heq_sub : (fun t : ℝ≥0 ↦ simpleDualBrownian μ S₀ W T η t ω) =
      (fun t ↦ ouRefBrownian μ S₀ W T t ω) -
        fun t ↦ ∫ x in (0 : ℝ)..((min t T : ℝ≥0) : ℝ), g x := by
    ext t; simp [simpleDualBrownian_apply, girsanovDrift_apply, heq_nn t]
  rw [heq_sub]
  exact hBhatc.sub
    (hint_cont.comp (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))

/-- Uniform pathwise Grönwall bound on `pathSupSq (ouCenteredPrice μ S₀ W) T` for every drift `η`
integrable on `(0, T]` and dominated by `|dualRefDrift|` on `(0, T]` (`0 < δ`). The constants
`G₁, G₂` depend only on `(δ, Φ₀, μ, S₀, T)` and are independent of `η`. -/
theorem exists_gronwall_bound_pathSupSq_of_dominated {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) :
    ∃ G₁ G₂ : ℝ, 0 ≤ G₁ ∧ 0 ≤ G₂ ∧ ∀ {η : ℝ≥0 → Ω → ℝ} {ω : Ω},
      (Continuous fun s : ℝ≥0 ↦ W s ω) →
      IntegrableOn (fun s ↦ η s ω) (Ioc 0 T) nnvolume →
      (∀ s ∈ Ioc 0 T, |η s ω| ≤ |dualRefDrift δ Φ₀ μ S₀ W T s ω|) →
      pathSupSq (ouCenteredPrice μ S₀ W) T ω ≤
        G₁ + G₂ * pathSupSq (simpleDualBrownian μ S₀ W T η) T ω := by
  obtain ⟨M₁₁, hM₁₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (T : ℝ))
    (continuous_riccatiP11_cut hδ T).continuousOn
  obtain ⟨M₁₂, hM₁₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (T : ℝ))
    (continuous_riccatiP12_cut hδ T).continuousOn
  obtain ⟨M₂₂, hM₂₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (T : ℝ))
    (continuous_riccatiP22_cut hδ T).continuousOn
  let K₁₁ : ℝ := max M₁₁ 0
  let K₁₂ : ℝ := max M₁₂ 0
  let K₂₂ : ℝ := max M₂₂ 0
  let E : ℝ := Real.exp (δ * K₂₂ * (T : ℝ))
  let CΦ₀ : ℝ := E * (|Φ₀| + E * δ * K₁₂ * (T : ℝ) * |μ - S₀|)
  let CΦ₁ : ℝ := E ^ 2 * δ * K₁₂
  let C₀ : ℝ := (K₁₁ + 1) * |μ - S₀| + (K₁₂ + 1) * CΦ₀
  let K : ℝ := K₁₁ + 1 + (K₁₂ + 1) * CΦ₁ * (T : ℝ)
  have hK₁₁ : 0 ≤ K₁₁ := le_max_right _ _
  have hK₁₂ : 0 ≤ K₁₂ := le_max_right _ _
  have hK₂₂ : 0 ≤ K₂₂ := le_max_right _ _
  have hE_pos : 0 < E := Real.exp_pos _
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let G₁ : ℝ := 2 * (Real.exp (K * (T : ℝ)) * ((T : ℝ) * C₀)) ^ 2
  let G₂ : ℝ := 8 * (Real.exp (K * (T : ℝ))) ^ 2
  refine ⟨G₁, G₂, by positivity, by positivity, fun {η ω} hWc hη_int hη_dom ↦ ?_⟩
  have hBc := continuous_ouCenteredPrice μ S₀ hWc
  have hWQc := continuous_simpleDualBrownian_of_integrableOn μ S₀ hWc hη_int
  let WQ := simpleDualBrownian μ S₀ W T η
  let B := ouCenteredPrice μ S₀ W
  have hp11_le (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (T : ℝ)) :
      |riccatiP11 δ (max 0 ((T : ℝ) - u))| ≤ K₁₁ := (hM₁₁ u hu).trans (le_max_left _ _)
  have hp12_le (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (T : ℝ)) :
      |riccatiP12 δ (max 0 ((T : ℝ) - u))| ≤ K₁₂ := (hM₁₂ u hu).trans (le_max_left _ _)
  have hp22_le (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (T : ℝ)) :
      |riccatiP22 δ (max 0 ((T : ℝ) - u))| ≤ K₂₂ := (hM₂₂ u hu).trans (le_max_left _ _)
  have hint22_abs {r : ℝ} (hr0 : 0 ≤ r) (hrT : r ≤ T) :
      |∫ u in (0 : ℝ)..r, δ * riccatiP22 δ (max 0 ((T : ℝ) - u))| ≤ δ * K₂₂ * (T : ℝ) := by
    have hc22 : Continuous fun u : ℝ ↦ δ * riccatiP22 δ (max 0 ((T : ℝ) - u)) :=
      continuous_const.mul (continuous_riccatiP22_cut hδ T)
    calc |∫ u in (0 : ℝ)..r, δ * riccatiP22 δ (max 0 ((T : ℝ) - u))|
        ≤ ∫ u in (0 : ℝ)..r, |δ * riccatiP22 δ (max 0 ((T : ℝ) - u))| :=
          intervalIntegral.abs_integral_le_integral_abs hr0
      _ ≤ ∫ _ in (0 : ℝ)..r, (δ * K₂₂) := by
          refine intervalIntegral.integral_mono_on hr0 (hc22.abs.intervalIntegrable 0 r)
            intervalIntegrable_const fun u hu ↦ ?_
          rw [abs_mul, abs_of_pos hδ]
          exact mul_le_mul_of_nonneg_left (hp22_le u ⟨hu.1, hu.2.trans hrT⟩) hδ.le
      _ = r * (δ * K₂₂) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ δ * K₂₂ * (T : ℝ) := by
          rw [mul_comm r (δ * K₂₂)]; exact mul_le_mul_of_nonneg_left hrT (by positivity)
  have hΦ_bound {s : ℝ≥0} (hs : s ≤ T) :
      |optimalSharePosition δ Φ₀ μ S₀ W T s ω| ≤
        CΦ₀ + CΦ₁ * ∫ u in (0 : ℝ)..(s : ℝ), |B u.toNNReal ω| := by
    let r : ℝ := (s : ℝ)
    have hr0 : 0 ≤ r := s.coe_nonneg
    have hrT : r ≤ T := NNReal.coe_le_coe.mpr hs
    have hmin : ((min s T : ℝ≥0) : ℝ) = r := by rw [min_eq_left hs]
    have hI0_congr : (∫ u in (0 : ℝ)..r, δ * riccatiP22 δ ((T : ℝ) - u)) =
        ∫ u in (0 : ℝ)..r, δ * riccatiP22 δ (max 0 ((T : ℝ) - u)) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le hr0] at hu
        rw [max_eq_right (sub_nonneg.mpr (hu.2.trans hrT))]
    have hI0 : Real.exp (∫ u in (0 : ℝ)..r, δ * riccatiP22 δ ((T : ℝ) - u)) ≤ E := by
      rw [hI0_congr]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hint22_abs hr0 hrT))
    let g₁ : ℝ → ℝ := fun u ↦
      Real.exp (-∫ v in (0 : ℝ)..u, δ * riccatiP22 δ (max 0 ((T : ℝ) - v))) *
        (δ * riccatiP12 δ (max 0 ((T : ℝ) - u)) * ((μ - S₀) - B u.toNNReal ω))
    have hg_eq : ∀ u ∈ uIcc 0 r,
        Real.exp (-∫ v in (0 : ℝ)..u, δ * riccatiP22 δ ((T : ℝ) - v)) *
          (δ * riccatiP12 δ ((T : ℝ) - u) * (μ - ouStockPrice μ S₀ W u.toNNReal ω)) = g₁ u :=
      fun u hu ↦ by
        rw [uIcc_of_le hr0] at hu
        have hv_eq : (∫ v in (0 : ℝ)..u, δ * riccatiP22 δ ((T : ℝ) - v)) =
            ∫ v in (0 : ℝ)..u, δ * riccatiP22 δ (max 0 ((T : ℝ) - v)) :=
          intervalIntegral.integral_congr fun v hv ↦ by
            rw [uIcc_of_le hu.1] at hv
            rw [max_eq_right (sub_nonneg.mpr (hv.2.trans (hu.2.trans hrT)))]
        have hY : μ - ouStockPrice μ S₀ W u.toNNReal ω = (μ - S₀) - B u.toNNReal ω := by
          simp only [B, ouCenteredPrice_apply]; ring
        dsimp only [g₁]
        rw [hv_eq, max_eq_right (sub_nonneg.mpr (hu.2.trans hrT)), hY]
    have hg₁_cont : Continuous g₁ := by
      have hp22 : Continuous fun u : ℝ ↦ δ * riccatiP22 δ (max 0 ((T : ℝ) - u)) :=
        continuous_const.mul (continuous_riccatiP22_cut hδ T)
      have hprim : Continuous fun u : ℝ ↦
          ∫ v in (0 : ℝ)..u, δ * riccatiP22 δ (max 0 ((T : ℝ) - v)) :=
        continuous_iff_continuousAt.mpr fun u ↦
          (intervalIntegral.integral_hasStrictDerivAt_right (hp22.intervalIntegrable 0 u)
            (hp22.stronglyMeasurableAtFilter volume (𝓝 u))
            hp22.continuousAt).hasDerivAt.continuousAt
      exact (Real.continuous_exp.comp hprim.neg).mul
        ((continuous_const.mul (continuous_riccatiP12_cut hδ T)).mul
          (continuous_const.sub (hBc.comp continuous_real_toNNReal)))
    have hg_bound : |∫ u in (0 : ℝ)..r, g₁ u| ≤
        E * δ * K₁₂ * (T : ℝ) * |μ - S₀| + E * δ * K₁₂ * ∫ u in (0 : ℝ)..r, |B u.toNNReal ω| := by
      calc |∫ u in (0 : ℝ)..r, g₁ u|
          ≤ ∫ u in (0 : ℝ)..r, |g₁ u| := intervalIntegral.abs_integral_le_integral_abs hr0
        _ ≤ ∫ u in (0 : ℝ)..r, (E * δ * K₁₂ * |μ - S₀| +
              E * δ * K₁₂ * |B u.toNNReal ω|) := by
            refine intervalIntegral.integral_mono_on hr0 (hg₁_cont.abs.intervalIntegrable 0 r)
              (intervalIntegrable_const.add
                ((continuous_const.mul (hBc.comp continuous_real_toNNReal).abs).intervalIntegrable
                  0 r)) fun u hu ↦ ?_
            have huT : u ≤ T := hu.2.trans hrT
            have hexp_neg : Real.exp
                (-∫ v in (0 : ℝ)..u, δ * riccatiP22 δ (max 0 ((T : ℝ) - v))) ≤ E :=
              Real.exp_le_exp.mpr ((neg_le_abs _).trans (hint22_abs hu.1 huT))
            have hp12u : |δ * riccatiP12 δ (max 0 ((T : ℝ) - u))| ≤ δ * K₁₂ := by
              rw [abs_mul, abs_of_pos hδ]
              exact mul_le_mul_of_nonneg_left (hp12_le u ⟨hu.1, huT⟩) hδ.le
            dsimp only [g₁]
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            have h1 := mul_le_mul hp12u (abs_sub (μ - S₀) (B u.toNNReal ω)) (abs_nonneg _)
              (by positivity)
            have h2 := mul_le_mul hexp_neg h1 (by positivity) hE_pos.le
            have h3 : E * (δ * K₁₂ * (|μ - S₀| + |B u.toNNReal ω|)) =
                E * δ * K₁₂ * |μ - S₀| + E * δ * K₁₂ * |B u.toNNReal ω| := by ring
            exact h2.trans_eq h3
        _ = r * (E * δ * K₁₂ * |μ - S₀|) +
              E * δ * K₁₂ * ∫ u in (0 : ℝ)..r, |B u.toNNReal ω| := by
            have hint2 : IntervalIntegrable (fun u ↦ E * δ * K₁₂ * |B u.toNNReal ω|) volume 0 r :=
              (continuous_const.mul (hBc.comp continuous_real_toNNReal).abs).intervalIntegrable
                0 r
            rw [intervalIntegral.integral_add intervalIntegrable_const hint2,
              intervalIntegral.integral_const, sub_zero, smul_eq_mul,
              intervalIntegral.integral_const_mul]
        _ ≤ E * δ * K₁₂ * (T : ℝ) * |μ - S₀| +
              E * δ * K₁₂ * ∫ u in (0 : ℝ)..r, |B u.toNNReal ω| := by
            have hmul : r * (E * δ * K₁₂ * |μ - S₀|) ≤ E * δ * K₁₂ * (T : ℝ) * |μ - S₀| := by
              rw [mul_comm r _]
              exact (mul_le_mul_of_nonneg_left hrT (by positivity)).trans_eq (by ring)
            exact add_le_add hmul le_rfl
    rw [optimalSharePosition_apply, hmin, abs_mul, abs_of_pos (Real.exp_pos _),
      intervalIntegral.integral_congr hg_eq]
    have h_inner : |Φ₀ + ∫ u in (0 : ℝ)..r, g₁ u| ≤
        |Φ₀| + (E * δ * K₁₂ * (T : ℝ) * |μ - S₀| +
          E * δ * K₁₂ * ∫ u in (0 : ℝ)..r, |B u.toNNReal ω|) :=
      (abs_add_le _ _).trans (add_le_add le_rfl hg_bound)
    calc Real.exp (∫ u in (0 : ℝ)..r, δ * riccatiP22 δ ((T : ℝ) - u)) *
        |Φ₀ + ∫ u in (0 : ℝ)..r, g₁ u|
        ≤ E * (|Φ₀| + (E * δ * K₁₂ * (T : ℝ) * |μ - S₀| +
            E * δ * K₁₂ * ∫ u in (0 : ℝ)..r, |B u.toNNReal ω|)) :=
          mul_le_mul hI0 h_inner (abs_nonneg _) hE_pos.le
      _ = CΦ₀ + CΦ₁ * ∫ u in (0 : ℝ)..r, |B u.toNNReal ω| := by dsimp only [CΦ₀, CΦ₁]; ring
  have hWQ_diff {t : ℝ≥0} (ht : t ≤ T) :
      B t ω = (WQ t ω - WQ 0 ω) + ∫ s in Ioc 0 t, η s ω ∂nnvolume := by
    have h0 := ouRefBrownian_eq_ouCenteredPrice_add_zero μ S₀ hWc ht
    have hWQ0 : simpleDualBrownian μ S₀ W T η 0 ω = W 0 ω := by
      rw [simpleDualBrownian_apply, girsanovDrift_zero, ouRefBrownian_apply, girsanovDrift_zero]
    dsimp only [WQ]
    rw [simpleDualBrownian_apply, girsanovDrift_apply, min_eq_left ht]
    change B t ω = (ouRefBrownian μ S₀ W T t ω - ∫ s in Ioc 0 t, η s ω ∂nnvolume -
      simpleDualBrownian μ S₀ W T η 0 ω) + ∫ s in Ioc 0 t, η s ω ∂nnvolume
    rw [hWQ0]; dsimp only [B]; linarith
  let MW : ℝ := Real.sqrt (pathSupSq WQ T ω)
  have hMW_nn : 0 ≤ MW := Real.sqrt_nonneg _
  have hMW_sq : MW ^ 2 = pathSupSq WQ T ω := Real.sq_sqrt (pathSupSq_nonneg T hWQc)
  let A : ℝ := 2 * MW + (T : ℝ) * C₀
  have hA_nn : 0 ≤ A := by positivity
  let I : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, |B u.toNNReal ω|
  have hB_abs_cont : Continuous fun u : ℝ ↦ |B u.toNNReal ω| :=
    (hBc.comp continuous_real_toNNReal).abs
  have hI_deriv (x : ℝ) : HasDerivAt I (|B x.toNNReal ω|) x :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hB_abs_cont.intervalIntegrable 0 x)
      (hB_abs_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hB_abs_cont.continuousAt).hasDerivAt
  have hI_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ I x :=
    intervalIntegral.integral_nonneg hx fun _ _ ↦ abs_nonneg _
  have hI_mono {a b : ℝ} (hab : a ≤ b) : I a ≤ I b := by
    dsimp only [I]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hB_abs_cont.intervalIntegrable 0 a)
      (hB_abs_cont.intervalIntegrable a b)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hab
      (f := fun u : ℝ ↦ |B u.toNNReal ω|) (fun _ _ ↦ abs_nonneg _)]
  have hB_le_gron (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (T : ℝ)) : |B x.toNNReal ω| ≤ A + K * I x := by
    let t := x.toNNReal
    have ht_eq : (t : ℝ) = x := Real.coe_toNNReal x hx.1
    have htT : t ≤ T := by rw [← NNReal.coe_le_coe, ht_eq]; exact hx.2
    have hWQ_diff_bd : |WQ t ω - WQ 0 ω| ≤ 2 * MW := by
      have h1 : |WQ t ω| ≤ MW := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_pathSupSq htT hWQc)
      have h0 : |WQ 0 ω| ≤ MW := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_pathSupSq bot_le hWQc)
      exact (abs_sub _ _).trans (by linarith)
    let dr_cont : ℝ → ℝ := fun u ↦
      (riccatiP11 δ (max 0 ((T : ℝ) - u)) * (μ - ouStockPrice μ S₀ W u.toNNReal ω) +
        (riccatiP12 δ (max 0 ((T : ℝ) - u)) - 1) *
          optimalSharePosition δ Φ₀ μ S₀ W T u.toNNReal ω) +
        ((μ - S₀) - B u.toNNReal ω)
    have hdr_cont : Continuous dr_cont :=
      ((((continuous_riccatiP11_cut hδ T).mul (continuous_const.sub
          ((continuous_ouStockPrice μ S₀ hWc).comp continuous_real_toNNReal))).add
        (((continuous_riccatiP12_cut hδ T).sub continuous_const).mul
          ((continuous_optimalSharePosition hδ Φ₀ μ S₀ hWc).comp
            continuous_real_toNNReal)))).add
        (continuous_const.sub (hBc.comp continuous_real_toNNReal))
    have hdr_eq : ∀ s ∈ Ioc 0 t, dualRefDrift δ Φ₀ μ S₀ W T s ω = dr_cont (s : ℝ) := fun s hs ↦ by
      have hsT : s ≤ T := hs.2.trans htT
      dsimp only [dr_cont]
      rw [dualRefDrift_apply, ite_eq_left hsT, dualDensityDrift_apply, ite_eq_left hsT,
        ouDrift_eq_sub_ouCenteredPrice, max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsT)),
        Real.toNNReal_coe]
    have hint_eta_le : |∫ s in Ioc 0 t, η s ω ∂nnvolume| ≤ (T : ℝ) * C₀ + K * I x := by
      have hηt : IntegrableOn (fun s ↦ η s ω) (Ioc 0 t) nnvolume :=
        hη_int.mono_set (Ioc_subset_Ioc_right htT)
      have hη_abs : IntegrableOn (fun s ↦ |η s ω|) (Ioc 0 t) nnvolume := hηt.norm
      have hdr_nn : IntegrableOn (fun s : ℝ≥0 ↦ |dr_cont (s : ℝ)|) (Ioc 0 t) nnvolume :=
        integrableOn_Ioc_of_continuous ((hdr_cont.abs).comp NNReal.continuous_coe) t
      have hmono_int : (∫ s in Ioc 0 t, |η s ω| ∂nnvolume) ≤
          ∫ s : ℝ≥0 in Ioc 0 t, |dr_cont (s : ℝ)| ∂nnvolume :=
        setIntegral_mono_on hη_abs hdr_nn measurableSet_Ioc fun s hs ↦ by
          rw [← hdr_eq s hs]
          exact hη_dom s ⟨hs.1, hs.2.trans htT⟩
      have hreal_eq : (∫ s : ℝ≥0 in Ioc 0 t, |dr_cont (s : ℝ)| ∂nnvolume) =
          ∫ u in (0 : ℝ)..x, |dr_cont u| := by
        rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral_real t (fun u ↦ |dr_cont u|), ht_eq]
      let c_hi : ℝ := C₀ + (K₁₂ + 1) * CΦ₁ * I x
      have hint2 : IntervalIntegrable (fun s ↦ (K₁₁ + 1) * |B s.toNNReal ω|) volume 0 x :=
        (continuous_const.mul hB_abs_cont).intervalIntegrable 0 x
      calc |∫ s in Ioc 0 t, η s ω ∂nnvolume|
          ≤ ∫ s in Ioc 0 t, |η s ω| ∂nnvolume := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun s ↦ η s ω)
        _ ≤ ∫ u in (0 : ℝ)..x, |dr_cont u| := hmono_int.trans_eq hreal_eq
        _ ≤ ∫ s in (0 : ℝ)..x, (c_hi + (K₁₁ + 1) * |B s.toNNReal ω|) := by
            refine intervalIntegral.integral_mono_on hx.1 (hdr_cont.abs.intervalIntegrable 0 x)
              (intervalIntegrable_const.add hint2) fun s hs ↦ ?_
            have hsT_nn : s.toNNReal ≤ T := by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2.trans hx.2
            have hs_mem : ((s.toNNReal : ℝ≥0) : ℝ) ∈ Icc (0 : ℝ) (T : ℝ) :=
              ⟨s.toNNReal.coe_nonneg, NNReal.coe_le_coe.mpr hsT_nn⟩
            have hmax : max 0 ((T : ℝ) - s) = (T : ℝ) - (s.toNNReal : ℝ) := by
              rw [Real.coe_toNNReal s hs.1, max_eq_right (sub_nonneg.mpr (hs.2.trans hx.2))]
            have hp11s : |riccatiP11 δ (max 0 ((T : ℝ) - s))| ≤ K₁₁ := by
              rw [hmax, ← max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsT_nn))]
              exact hp11_le _ hs_mem
            have hp12s : |riccatiP12 δ (max 0 ((T : ℝ) - s)) - 1| ≤ K₁₂ + 1 := by
              have h12 : |riccatiP12 δ (max 0 ((T : ℝ) - s))| ≤ K₁₂ := by
                rw [hmax, ← max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsT_nn))]
                exact hp12_le _ hs_mem
              exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
            have hYs : |μ - ouStockPrice μ S₀ W s.toNNReal ω| ≤ |μ - S₀| + |B s.toNNReal ω| := by
              rw [show μ - ouStockPrice μ S₀ W s.toNNReal ω = (μ - S₀) - B s.toNNReal ω by
                simp only [B, ouCenteredPrice_apply]; ring]
              exact abs_sub _ _
            have hΦs := hΦ_bound hsT_nn
            have hΦs' : |optimalSharePosition δ Φ₀ μ S₀ W T s.toNNReal ω| ≤ CΦ₀ + CΦ₁ * I s := by
              simpa only [I, Real.coe_toNNReal s hs.1] using hΦs
            have htri : |dr_cont s| ≤
                K₁₁ * (|μ - S₀| + |B s.toNNReal ω|) + (K₁₂ + 1) * (CΦ₀ + CΦ₁ * I s) +
                  (|μ - S₀| + |B s.toNNReal ω|) := by
              dsimp only [dr_cont]
              have t1 := abs_add_le (riccatiP11 δ (max 0 ((T : ℝ) - s)) *
                (μ - ouStockPrice μ S₀ W s.toNNReal ω) + (riccatiP12 δ (max 0 ((T : ℝ) - s)) - 1) *
                optimalSharePosition δ Φ₀ μ S₀ W T s.toNNReal ω) ((μ - S₀) - B s.toNNReal ω)
              have t2 := abs_add_le (riccatiP11 δ (max 0 ((T : ℝ) - s)) *
                (μ - ouStockPrice μ S₀ W s.toNNReal ω))
                ((riccatiP12 δ (max 0 ((T : ℝ) - s)) - 1) *
                  optimalSharePosition δ Φ₀ μ S₀ W T s.toNNReal ω)
              rw [abs_mul, abs_mul] at t2
              have m1 := mul_le_mul hp11s hYs (abs_nonneg _) hK₁₁
              have m2 := mul_le_mul hp12s hΦs' (abs_nonneg _) (by positivity)
              have m3 := abs_sub (μ - S₀) (B s.toNNReal ω)
              linarith
            have hmul_le : (K₁₂ + 1) * CΦ₁ * I s ≤ (K₁₂ + 1) * CΦ₁ * I x :=
              mul_le_mul_of_nonneg_left (hI_mono hs.2) (by positivity)
            dsimp only [c_hi, C₀]; linarith
        _ = x * C₀ + ((K₁₁ + 1) + x * (K₁₂ + 1) * CΦ₁) * I x := by
            rw [intervalIntegral.integral_add intervalIntegrable_const hint2,
              intervalIntegral.integral_const, sub_zero, smul_eq_mul,
              intervalIntegral.integral_const_mul]
            dsimp only [c_hi]; ring
        _ ≤ (T : ℝ) * C₀ + K * I x := by
            have hIx := hI_nn hx.1
            have h1 : x * C₀ ≤ (T : ℝ) * C₀ :=
              mul_le_mul_of_nonneg_right hx.2 (by dsimp [C₀]; positivity)
            have h2 : (K₁₁ + 1) + x * (K₁₂ + 1) * CΦ₁ ≤ K := by
              have hnonneg : 0 ≤ (K₁₂ + 1) * CΦ₁ := by dsimp [CΦ₁]; positivity
              have := mul_le_mul_of_nonneg_left hx.2 hnonneg
              dsimp only [K]; linarith
            exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 hIx)
    have hBt_abs : |B x.toNNReal ω| ≤ |WQ t ω - WQ 0 ω| + |∫ s in Ioc 0 t, η s ω ∂nnvolume| := by
      dsimp only [t]; rw [hWQ_diff htT]; exact abs_add_le _ _
    dsimp only [A]; linarith
  have hI_cont : ContinuousOn I (Icc (0 : ℝ) (T : ℝ)) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hI_deriv x).continuousAt).continuousOn
  have hI_within : ∀ x ∈ Ico (0 : ℝ) (T : ℝ), HasDerivWithinAt I (|B x.toNNReal ω|) (Ici x) x :=
    fun x _ ↦ (hI_deriv x).hasDerivWithinAt
  have hI_zero : ‖I 0‖ ≤ 0 := by simp [I]
  have hI_gron : ∀ x ∈ Icc (0 : ℝ) (T : ℝ), ‖I x‖ ≤ gronwallBound 0 K A (x - 0) :=
    norm_le_gronwallBound_of_norm_deriv_right_le hI_cont hI_within hI_zero fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_nonneg (hI_nn hx.1)]
      exact (hB_le_gron x ⟨hx.1, hx.2.le⟩).trans_eq (add_comm _ _)
  have hB_sq {t : ℝ≥0} (ht : t ∈ Icc 0 T) : (B t ω) ^ 2 ≤ G₁ + G₂ * pathSupSq WQ T ω := by
    let x : ℝ := (t : ℝ)
    have hx : x ∈ Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩
    have hIx_le : I x ≤ (A / K) * (Real.exp (K * (T : ℝ)) - 1) := by
      have hg := hI_gron x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hI_nn hx.1), sub_zero,
        gronwallBound_of_K_ne_0 hK_pos.ne'] at hg
      dsimp only at hg; rw [zero_mul, zero_add] at hg
      exact hg.trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hK_pos.le)) 1)
        (div_nonneg hA_nn hK_pos.le))
    have hBt_abs : |B t ω| ≤ A * Real.exp (K * (T : ℝ)) := by
      have h1 := hB_le_gron x hx
      rw [show x.toNNReal = t from Real.toNNReal_coe] at h1
      have h2 := h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hIx_le hK_pos.le))
      refine h2.trans_eq ?_; field_simp [hK_pos.ne']; ring
    have hBt_split : |B t ω| ≤
        Real.exp (K * (T : ℝ)) * ((T : ℝ) * C₀) + 2 * Real.exp (K * (T : ℝ)) * MW :=
      hBt_abs.trans_eq (by dsimp only [A]; ring)
    have hsq : (B t ω) ^ 2 ≤
        (Real.exp (K * (T : ℝ)) * ((T : ℝ) * C₀) + 2 * Real.exp (K * (T : ℝ)) * MW) ^ 2 := by
      rw [← sq_abs (B t ω)]; exact pow_le_pow_left₀ (abs_nonneg _) hBt_split 2
    have h2ab : (Real.exp (K * (T : ℝ)) * ((T : ℝ) * C₀) + 2 * Real.exp (K * (T : ℝ)) * MW) ^ 2 ≤
        2 * (Real.exp (K * (T : ℝ)) * ((T : ℝ) * C₀)) ^ 2 +
          2 * (2 * Real.exp (K * (T : ℝ)) * MW) ^ 2 := by
      nlinarith [sq_nonneg (Real.exp (K * (T : ℝ)) * ((T : ℝ) * C₀) -
        2 * Real.exp (K * (T : ℝ)) * MW)]
    refine (hsq.trans h2ab).trans_eq ?_; dsimp only [G₁, G₂]; rw [← hMW_sq]; ring
  rw [pathSupSq_apply]
  exact csSup_le ⟨(B 0 ω) ^ 2, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩ fun _ ⟨t, ht, hy⟩ ↦ hy ▸ hB_sq ht

end DominatedGronwall

end Papers.arxiv_2509_25472

end
