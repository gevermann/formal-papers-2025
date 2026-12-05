module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Probability.Cdf

import Papers.arxiv_2511_07650.Volterra

/-!
# Positive-Support Density Laws and Survival-Kernel Uniform Modulus

Formalizes the density-law assumptions and uniform continuity tools shared across the zero-buffer
and finite-buffer loss systems in `arXiv:2511.07650v2`:

- `HasDensityOnPos G g`: nonnegative probability measure `G` on `(0, ∞)` with Lebesgue density
  `g`, inducing `[NullSingletonClass G]`, `IntegrableOn g (Ioi 0) volume`, and `cdf G` / survival
  integral representations.
- `uniformContinuous_cdf_of_nullSingleton`: global uniform continuity of `cdf G` on `ℝ` when `G`
  assigns zero mass to singletons.
- `survival_conv_uniformModulus`: equicontinuity modulus on `[0, T]` for survival-kernel
  convolutions `t ↦ ∫ u in Ioc 0 t, v u * (1 - cdf G (t - u)) * lam u` over `[0, 1]`-valued `v`.
- `l1_subseq_lim_eq_ae`: weak-star comparison lemma passing `g ≤ f k` a.e. to `g ≤ φ` a.e.
- `survival_conv_tendstoUniformlyOn`: continuity and uniform convergence upgrade on `[0, T]` from
  `L^∞` weak-star convergence.

## Main declarations

- `Papers.«arxiv-2511.07650».HasDensityOnPos`
- `Papers.«arxiv-2511.07650».uniformContinuous_cdf_of_nullSingleton`
- `Papers.«arxiv-2511.07650».survival_conv_uniformModulus`
- `Papers.«arxiv-2511.07650».l1_subseq_lim_eq_ae`
- `Papers.«arxiv-2511.07650».survival_conv_tendstoUniformlyOn`

## Source correspondence

- `queue_loss_v2.tex` (`arXiv:2511.07650v2`):
  - Assumption 3.1 (`\label{asm:queue0}`), Assumption 3.3 (`\label{asm:initial0}`),
    Assumption 4.1 (`\label{asm:queuebuf}`), Assumption 4.3 (`\label{asm:initialbuf}`)

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2511_07650

section DensityHelpers

/-- A measure `G` on `ℝ` has nonnegative Lebesgue density `g` on `(0, ∞)` if `g ≥ 0` is
measurable and `G = (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (g x))`. -/
def HasDensityOnPos (G : Measure ℝ) (g : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ g x) ∧ Measurable g ∧
    G = (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (g x))

/-- Characterization of `HasDensityOnPos`. -/
theorem hasDensityOnPos_iff (G : Measure ℝ) (g : ℝ → ℝ) :
    HasDensityOnPos G g ↔ (∀ x, 0 ≤ g x) ∧ Measurable g ∧
      G = (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
  Iff.rfl

/-- A measure satisfying `HasDensityOnPos G g` assigns zero measure to singletons. -/
theorem HasDensityOnPos.nullSingletonClass {G : Measure ℝ} {g : ℝ → ℝ}
    (hG : HasDensityOnPos G g) : NullSingletonClass G :=
  ⟨fun x ↦ by
    rw [hG.2.2, withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_restrict (measurableSet_singleton x)]
    have hzero : volume ({x} ∩ Ioi 0) = 0 :=
      measure_mono_null inter_subset_left (measure_singleton x)
    rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]⟩

/-- If `G` is a probability measure with `HasDensityOnPos G g`, then `g` is integrable on
`(0, ∞)` and integrates to `1`. -/
theorem HasDensityOnPos.integrableOn_Ioi {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ}
    (hG : HasDensityOnPos G g) :
    IntegrableOn g (Ioi 0) volume ∧ ∫ x in Ioi 0, g x = 1 := by
  have hint_en : ∫⁻ x in Ioi 0, ‖g x‖ₑ = 1 := by
    have heq : (fun x ↦ ‖g x‖ₑ) = fun x ↦ ENNReal.ofReal (g x) := by
      ext x; rw [← ofReal_norm, Real.norm_of_nonneg (hG.1 x)]
    rw [heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hG.2.2]
    exact measure_univ
  have hint : IntegrableOn g (Ioi 0) volume := by
    refine ⟨hG.2.1.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, hint_en]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  have hofReal : ENNReal.ofReal (∫ x in Ioi 0, g x) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ hG.1 x)]
    simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hG.1 _)] using hint_en
  have hnn : 0 ≤ ∫ x in Ioi 0, g x := setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hG.1 x
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff hnn zero_le_one] at hofReal

/-- `IntegrableOn g (Ioc 0 T) volume` for any `T ≥ 0` when `G` is a probability measure with
`HasDensityOnPos G g`. -/
theorem HasDensityOnPos.integrableOn_Ioc {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ}
    (hG : HasDensityOnPos G g) (T : ℝ) : IntegrableOn g (Ioc 0 T) volume :=
  hG.integrableOn_Ioi.1.mono_set Ioc_subset_Ioi_self

/-- For `HasDensityOnPos G g` and `t ≥ 0`, `G.real (Iic t) = ∫ x in Ioc 0 t, g x`, and for
`t ≤ 0`, `G.real (Iic t) = 0`. -/
theorem HasDensityOnPos.measureReal_Iic_eq {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ}
    (hG : HasDensityOnPos G g) (t : ℝ) :
    G.real (Iic t) = if 0 ≤ t then ∫ x in Ioc 0 t, g x else 0 := by
  rw [measureReal_def, hG.2.2, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  split_ifs with ht
  · have hinter : Iic t ∩ Ioi 0 = Ioc 0 t := by ext x; simp [and_comm]
    rw [hinter]
    have hint := hG.integrableOn_Ioc t
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ hG.1 x),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hG.1 x)]
  · have hinter : Iic t ∩ Ioi 0 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
      intro hx; linarith
    rw [hinter, Measure.restrict_empty, lintegral_zero_measure, ENNReal.toReal_zero]

/-- For a probability measure `G`, `cdf G t = G.real (Iic t)`. -/
theorem cdf_eq_measureReal_Iic (G : Measure ℝ) [IsProbabilityMeasure G] (t : ℝ) :
    cdf G t = G.real (Iic t) := by
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
    Measure.measureReal_Ioi_eq_one_sub_cdf]
  ring

/-- `1 - cdf G t = 1 - ∫ x in Ioc 0 t, g x` for `t ≥ 0` under `HasDensityOnPos G g`. -/
theorem HasDensityOnPos.survival_eq_one_sub_integral {G : Measure ℝ} [IsProbabilityMeasure G]
    {g : ℝ → ℝ} (hG : HasDensityOnPos G g) {t : ℝ} (ht : 0 ≤ t) :
    1 - (cdf G t : ℝ) = 1 - ∫ x in Ioc 0 t, g x := by
  rw [cdf_eq_measureReal_Iic G t, hG.measureReal_Iic_eq t]
  simp [ht]

/-- For `HasDensityOnPos G g` and `t ≥ 0`, `cdf G t = ∫ x in Ioc 0 t, g x`. -/
theorem HasDensityOnPos.cdf_eq_integral {G : Measure ℝ} [IsProbabilityMeasure G]
    {g : ℝ → ℝ} (hG : HasDensityOnPos G g) {t : ℝ} (ht : 0 ≤ t) :
    (cdf G t : ℝ) = ∫ x in Ioc 0 t, g x := by
  rw [cdf_eq_measureReal_Iic G t, hG.measureReal_Iic_eq t]
  simp [ht]

/-- `1 - cdf G 0 = 1` under `HasDensityOnPos G g`. -/
theorem HasDensityOnPos.survival_zero {G : Measure ℝ} [IsProbabilityMeasure G] {g : ℝ → ℝ}
    (hG : HasDensityOnPos G g) : 1 - (cdf G 0 : ℝ) = 1 := by
  rw [hG.survival_eq_one_sub_integral le_rfl]
  simp

/-- `cdf G` is uniformly continuous when `G` has `[NullSingletonClass G]`. -/
theorem uniformContinuous_cdf_of_nullSingleton (G : Measure ℝ) [IsProbabilityMeasure G]
    [NullSingletonClass G] :
    UniformContinuous (fun x : ℝ ↦ (cdf G x : ℝ)) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hbot : Tendsto (fun n : ℕ ↦ G (Iic (-(n : ℝ)))) atTop (𝓝 0) := by
    have hi : (⋂ n : ℕ, Iic (-(n : ℝ))) = ∅ := by
      ext x
      simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      exact ⟨n, by linarith⟩
    rw [← measure_empty (μ := G), ← hi]
    exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
      (fun m n hmn x hx ↦ hx.trans (by gcongr)) ⟨0, measure_ne_top G _⟩
  have htop : Tendsto (fun n : ℕ ↦ G (Iic (n : ℝ))) atTop (𝓝 1) := by
    have hu : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
      ext x
      simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      exact exists_nat_ge x
    rw [← measure_univ (μ := G), ← hu]
    exact tendsto_measure_iUnion_atTop fun m n hmn x hx ↦ hx.trans (by gcongr)
  have hcdf_eq (x : ℝ) : G.real (Iic x) = cdf G x := by
    rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
      Measure.measureReal_Ioi_eq_one_sub_cdf]
    ring
  have hbot_r : Tendsto (fun n : ℕ ↦ (cdf G (-(n : ℝ)) : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (G (Iic (-(n : ℝ)))).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hbot
    simpa only [← hcdf_eq, measureReal_def, ENNReal.toReal_zero] using h0
  have htop_r : Tendsto (fun n : ℕ ↦ (cdf G (n : ℝ) : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (G (Iic (n : ℝ))).toReal) atTop (𝓝 (1 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htop
    simpa only [← hcdf_eq, measureReal_def, ENNReal.toReal_one] using h1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hbot_r (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (htop_r (Ioi_mem_nhds (by linarith : 1 - ε / 3 < 1)))
  let N : ℕ := max N₁ N₂
  have hlo : (cdf G (-(N : ℝ)) : ℝ) < ε / 3 := hN₁ N (le_max_left _ _)
  have hhi : 1 - ε / 3 < (cdf G (N : ℝ) : ℝ) := hN₂ N (le_max_right _ _)
  have hunif : UniformContinuousOn (fun x : ℝ ↦ (cdf G x : ℝ))
      (Icc (-(N : ℝ) - 1) ((N : ℝ) + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (Measure.continuous_cdf_of_noAtoms G).continuousOn
  obtain ⟨δ₀, hδ₀, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 3) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun {x y} hxy ↦ ?_⟩
  wlog hle : x ≤ y generalizing x y
  · rw [dist_comm] at hxy ⊢
    exact this hxy (le_of_not_ge hle)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
  have hmono : (cdf G x : ℝ) ≤ cdf G y := monotone_cdf G hle
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono)]
  by_cases hy_lo : y ≤ -(N : ℝ)
  · have hx0 : (0 : ℝ) ≤ cdf G x := cdf_nonneg G x
    have hyN : (cdf G y : ℝ) ≤ cdf G (-(N : ℝ)) := monotone_cdf G hy_lo
    linarith
  · by_cases hx_hi : (N : ℝ) ≤ x
    · have hy1 : (cdf G y : ℝ) ≤ 1 := cdf_le_one G y
      have hNx : (cdf G (N : ℝ) : ℝ) ≤ cdf G x := monotone_cdf G hx_hi
      linarith
    · push Not at hy_lo hx_hi
      have hx_mem : x ∈ Icc (-(N : ℝ) - 1) ((N : ℝ) + 1) :=
        ⟨by linarith [hxy.trans_le (min_le_right _ _)], hx_hi.le.trans (by linarith)⟩
      have hy_mem : y ∈ Icc (-(N : ℝ) - 1) ((N : ℝ) + 1) :=
        ⟨(by linarith : -(N : ℝ) - 1 ≤ -(N : ℝ)).trans hy_lo.le,
          by linarith [hxy.trans_le (min_le_right _ _)]⟩
      have hd := hδ_uc y hy_mem x hx_mem (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hxy.trans_le (min_le_left _ _))
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmono)] at hd
      exact hd.trans (by linarith)

/-- Uniform modulus of continuity on `[0, T]` for survival-kernel convolutions
`t ↦ ∫ u in Ioc 0 t, v u * (1 - cdf G (t - u)) * lam u`, uniformly over `[0, 1]`-valued `v`. -/
theorem survival_conv_uniformModulus {T : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ}
    (hlam_meas : Measurable lam) (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_int : IntegrableOn lam (Ioc 0 T) volume)
    (G : Measure ℝ) [IsProbabilityMeasure G] [NullSingletonClass G] :
    ∀ ε > 0, ∃ δ > 0, ∀ (v : ℝ → ℝ), Measurable v → (∀ u, 0 ≤ v u ∧ v u ≤ 1) →
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |t - s| < δ →
        |(∫ u in Ioc 0 t, v u * (1 - (cdf G (t - u) : ℝ)) * lam u) -
          (∫ u in Ioc 0 s, v u * (1 - (cdf G (s - u) : ℝ)) * lam u)| ≤ ε := by
  have hΛ_uc : UniformContinuousOn (fun t ↦ ∫ u in Ioc 0 t, lam u) (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_integral_Ioc hT hlam_int)
  have hG_uc : UniformContinuous (fun x : ℝ ↦ (cdf G x : ℝ)) :=
    uniformContinuous_cdf_of_nullSingleton G
  let Λ_T : ℝ := ∫ u in Ioc 0 T, lam u
  have hΛT_nn : 0 ≤ Λ_T := setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hlam_nn u
  have hcdf_m : Measurable (fun x : ℝ ↦ (cdf G x : ℝ)) :=
    (Measure.continuous_cdf_of_noAtoms G).measurable
  intro ε hε
  obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.mp hΛ_uc (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, huc₂⟩ := Metric.uniformContinuous_iff.mp hG_uc
    (ε / (2 * (Λ_T + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv_m hv_bd s hs t ht hst_dist ↦ ?_⟩
  wlog hle : s ≤ t generalizing s t
  · rw [abs_sub_comm] at hst_dist ⊢
    exact this t ht s hs hst_dist (le_of_not_ge hle)
  have hint_fn (r q : ℝ) (hq : q ∈ Icc 0 T) :
      IntegrableOn (fun u ↦ v u * (1 - (cdf G (r - u) : ℝ)) * lam u) (Ioc 0 q) volume := by
    have hm : Measurable (fun u ↦ v u * (1 - (cdf G (r - u) : ℝ)) * lam u) :=
      (hv_m.mul (measurable_const.sub (hcdf_m.comp (measurable_const.sub measurable_id)))).mul
        hlam_meas
    refine (hlam_int.mono_set (Ioc_subset_Ioc_right hq.2)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    have h01 := hv_bd u
    have hS01 : 0 ≤ 1 - (cdf G (r - u) : ℝ) ∧ 1 - (cdf G (r - u) : ℝ) ≤ 1 :=
      ⟨sub_nonneg.mpr (cdf_le_one G _), by linarith [cdf_nonneg G (r - u)]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h01.1, abs_of_nonneg hS01.1,
      abs_of_nonneg (hlam_nn u)]
    exact mul_le_of_le_one_left (hlam_nn u)
      ((mul_le_of_le_one_left hS01.1 h01.2).trans hS01.2)
  have hun := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hint_fn t s hs) ((hint_fn t t ht).mono_set (Ioc_subset_Ioc_left hs.1))
  rw [Ioc_union_Ioc_eq_Ioc hs.1 hle] at hun
  have hsplit :
      (∫ u in Ioc 0 t, v u * (1 - (cdf G (t - u) : ℝ)) * lam u) -
        (∫ u in Ioc 0 s, v u * (1 - (cdf G (s - u) : ℝ)) * lam u) =
      (∫ u in Ioc s t, v u * (1 - (cdf G (t - u) : ℝ)) * lam u) +
        (∫ u in Ioc 0 s,
          v u * ((cdf G (s - u) : ℝ) - (cdf G (t - u) : ℝ)) * lam u) := by
    have hsub :
        (∫ u in Ioc 0 s, v u * (1 - (cdf G (t - u) : ℝ)) * lam u) -
          (∫ u in Ioc 0 s, v u * (1 - (cdf G (s - u) : ℝ)) * lam u) =
          ∫ u in Ioc 0 s, v u * ((cdf G (s - u) : ℝ) - (cdf G (t - u) : ℝ)) * lam u := by
      rw [← integral_sub (hint_fn t s hs) (hint_fn s s hs)]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      ring
    linarith
  have hterm1 : |∫ u in Ioc s t, v u * (1 - (cdf G (t - u) : ℝ)) * lam u| ≤ ε / 2 := by
    have hnn : 0 ≤ ∫ u in Ioc s t, v u * (1 - (cdf G (t - u) : ℝ)) * lam u :=
      setIntegral_nonneg measurableSet_Ioc fun u _ ↦
        mul_nonneg (mul_nonneg (hv_bd u).1 (sub_nonneg.mpr (cdf_le_one G _))) (hlam_nn u)
    have hle_lam : ∫ u in Ioc s t, v u * (1 - (cdf G (t - u) : ℝ)) * lam u ≤
        ∫ u in Ioc s t, lam u := by
      refine setIntegral_mono_on ((hint_fn t t ht).mono_set (Ioc_subset_Ioc_left hs.1))
        (hlam_int.mono_set (Ioc_subset_Ioc hs.1 ht.2)) measurableSet_Ioc fun u _ ↦ ?_
      have h01 := hv_bd u
      have hS01 : 0 ≤ 1 - (cdf G (t - u) : ℝ) ∧ 1 - (cdf G (t - u) : ℝ) ≤ 1 :=
        ⟨sub_nonneg.mpr (cdf_le_one G _), by linarith [cdf_nonneg G (t - u)]⟩
      exact mul_le_of_le_one_left (hlam_nn u)
        ((mul_le_of_le_one_left hS01.1 h01.2).trans hS01.2)
    have hun_lam := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hlam_int.mono_set (Ioc_subset_Ioc_right hs.2))
      (hlam_int.mono_set (Ioc_subset_Ioc hs.1 ht.2))
    rw [Ioc_union_Ioc_eq_Ioc hs.1 hle] at hun_lam
    have hdist : dist t s < δ₁ := by
      rw [Real.dist_eq]
      exact hst_dist.trans_le (min_le_left _ _)
    have hd := huc₁ t ht s hs hdist
    rw [Real.dist_eq] at hd
    rw [abs_of_nonneg hnn]
    linarith [(le_abs_self _).trans hd.le]
  have hterm2 :
      |∫ u in Ioc 0 s, v u * ((cdf G (s - u) : ℝ) - (cdf G (t - u) : ℝ)) * lam u| ≤ ε / 2 := by
    have hdiff_int :
        IntegrableOn (fun u ↦ v u * ((cdf G (s - u) : ℝ) - (cdf G (t - u) : ℝ)) * lam u)
          (Ioc 0 s) volume := by
      refine ((hint_fn t s hs).sub (hint_fn s s hs)).congr_fun
        (fun u _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
    have hconst_int : IntegrableOn (fun u ↦ (ε / (2 * (Λ_T + 1))) * lam u) (Ioc 0 s) volume :=
      (hlam_int.mono_set (Ioc_subset_Ioc_right hs.2)).const_mul _
    have hnorm_bd :
        ‖∫ u in Ioc 0 s, v u * ((cdf G (s - u) : ℝ) - (cdf G (t - u) : ℝ)) * lam u‖ ≤
          ∫ u in Ioc 0 s, (ε / (2 * (Λ_T + 1))) * lam u := by
      refine (norm_integral_le_integral_norm _).trans
        (setIntegral_mono hdiff_int.norm hconst_int fun u ↦ ?_)
      have hdist_u : dist (s - u) (t - u) < δ₂ := by
        rw [Real.dist_eq, show (s - u) - (t - u) = -(t - s) by ring, abs_neg]
        exact hst_dist.trans_le (min_le_right _ _)
      have hGu := (huc₂ hdist_u).le
      rw [Real.dist_eq] at hGu
      have h01 := hv_bd u
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h01.1, abs_of_nonneg (hlam_nn u)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (abs_nonneg _) h01.2).trans hGu) (hlam_nn u)
    rw [integral_const_mul] at hnorm_bd
    have hΛs_le : ∫ u in Ioc 0 s, lam u ≤ Λ_T :=
      setIntegral_mono_set hlam_int (ae_of_all _ fun u ↦ hlam_nn u)
        (Ioc_subset_Ioc_right hs.2).eventuallySubset
    have hnorm_bd' :
        |∫ u in Ioc 0 s, v u * ((cdf G (s - u) : ℝ) - (cdf G (t - u) : ℝ)) * lam u| ≤
          (ε / (2 * (Λ_T + 1))) * Λ_T := by
      rw [← Real.norm_eq_abs]
      exact hnorm_bd.trans (mul_le_mul_of_nonneg_left hΛs_le (by positivity))
    have hfrac : (ε / (2 * (Λ_T + 1))) * Λ_T ≤ ε / 2 := by
      rw [show (ε / (2 * (Λ_T + 1))) * Λ_T = (ε / 2) * (Λ_T / (Λ_T + 1)) by field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
    exact hnorm_bd'.trans hfrac
  rw [hsplit]
  exact ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (add_halves ε)

/-- Weak-star lower-envelope comparison on `Icc 0 T`: if `g ≤ f k` a.e. for eventually all `k`
and `f k` converges weak-star in `L^∞(Icc 0 T)` to `φ`, then `g ≤ φ` a.e. on `Icc 0 T`. -/
theorem l1_subseq_lim_eq_ae {T : ℝ} {φ : ℝ → ℝ} (hφ_m : Measurable φ)
    (hφ_bd : ∀ u, 0 ≤ φ u ∧ φ u ≤ 1) (f : ℕ → ℝ → ℝ)
    (hf_m : ∀ k, AEStronglyMeasurable (f k) (volume.restrict (Icc 0 T)))
    (hf_bd : ∀ k, ∀ u, 0 ≤ f k u ∧ f k u ≤ 1)
    (hf_lim : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
      Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u * f k u) atTop (𝓝 (∫ u in Icc 0 T, ψ u * φ u)))
    {g : ℝ → ℝ} (hg_m : Measurable g) (hg_bd : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (hg_le : ∀ᶠ k in atTop, ∀ᵐ u ∂(volume.restrict (Icc 0 T)), g u ≤ f k u) :
    ∀ᵐ u ∂(volume.restrict (Icc 0 T)), g u ≤ φ u := by
  let S : Set ℝ := {u ∈ Icc 0 T | φ u < g u}
  have hS_m : MeasurableSet S := measurableSet_Icc.inter (measurableSet_lt hφ_m hg_m)
  let ψ : ℝ → ℝ := S.indicator (fun _ ↦ 1)
  have hψ_m : Measurable ψ := measurable_const.indicator hS_m
  have hfin : volume (Icc 0 T) < ∞ := by simp
  have hψ_int : IntegrableOn ψ (Icc 0 T) volume := (integrableOn_const hfin.ne).indicator hS_m
  have hψ_bd (u : ℝ) : |ψ u| ≤ 1 := by
    dsimp only [ψ]; by_cases hu : u ∈ S <;> simp [hu]
  have hint_prod (h : ℝ → ℝ) (hh_m : AEStronglyMeasurable h (volume.restrict (Icc 0 T)))
      (hh_bd : ∀ u, 0 ≤ h u ∧ h u ≤ 1) :
      IntegrableOn (fun u ↦ ψ u * h u) (Icc 0 T) volume := by
    refine ((integrableOn_const hfin.ne :
        IntegrableOn (fun _ ↦ (1 : ℝ)) (Icc 0 T) volume)).mono'
      (hψ_m.aestronglyMeasurable.mul hh_m) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_bd u).1]
    exact (mul_le_of_le_one_left (hh_bd u).1 (hψ_bd u)).trans (hh_bd u).2
  have h_le : ∀ᶠ k in atTop, ∫ u in Icc 0 T, ψ u * g u ≤ ∫ u in Icc 0 T, ψ u * f k u := by
    filter_upwards [hg_le] with k hk
    refine setIntegral_mono_ae_restrict (hint_prod g hg_m.aestronglyMeasurable hg_bd)
      (hint_prod (f k) (hf_m k) (hf_bd k)) ?_
    filter_upwards [hk] with u hu
    dsimp only [ψ]
    by_cases huS : u ∈ S
    · rw [indicator_of_mem huS, one_mul, one_mul]; exact hu
    · rw [indicator_of_notMem huS, zero_mul, zero_mul]
  have hlim_le : ∫ u in Icc 0 T, ψ u * g u ≤ ∫ u in Icc 0 T, ψ u * φ u :=
    ge_of_tendsto (hf_lim ψ hψ_int) h_le
  have hS_int : IntegrableOn (fun u ↦ g u - φ u) S volume := by
    have hS_fin : volume S < ∞ := (measure_mono (fun _ h ↦ h.1 : S ⊆ Icc 0 T)).trans_lt hfin
    refine ((integrableOn_const hS_fin.ne :
        IntegrableOn (fun _ ↦ (1 : ℝ)) S volume)).mono'
      ((hg_m.sub hφ_m).aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hg01 := hg_bd u
    have hφ01 := hφ_bd u
    exact ⟨by linarith, by linarith⟩
  have hS_eq : ∫ u in S, (g u - φ u) =
      (∫ u in Icc 0 T, ψ u * g u) - ∫ u in Icc 0 T, ψ u * φ u := by
    rw [← integral_sub (hint_prod g hg_m.aestronglyMeasurable hg_bd)
      (hint_prod φ hφ_m.aestronglyMeasurable hφ_bd)]
    have hfun : (fun u ↦ ψ u * g u - ψ u * φ u) = S.indicator (fun u ↦ g u - φ u) := by
      ext u
      dsimp only [ψ]
      by_cases hu : u ∈ S <;> simp [hu]
    rw [hfun, setIntegral_indicator hS_m, inter_eq_self_of_subset_right (fun _ (h : _ ∈ S) ↦ h.1)]
  have hS_nonpos : ∫ u in S, (g u - φ u) ≤ 0 := by linarith
  have hS_nonneg : 0 ≤ ∫ u in S, (g u - φ u) :=
    setIntegral_nonneg hS_m fun u hu ↦ sub_nonneg.mpr hu.2.le
  have hS_zero_int : ∫ u in S, (g u - φ u) = 0 := le_antisymm hS_nonpos hS_nonneg
  have hS_ae_zero : (fun u ↦ g u - φ u) =ᵐ[volume.restrict S] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem hS_m fun _ h ↦
      sub_nonneg.mpr h.2.le) hS_int).mp hS_zero_int
  have hS_vol : volume S = 0 := by
    by_contra hne
    have : (ae (volume.restrict S)).NeBot :=
      ae_neBot.mpr (by simpa [Measure.restrict_apply] using hne)
    obtain ⟨u, huS, hu0⟩ := ((ae_restrict_mem hS_m).and hS_ae_zero).exists
    have heq : g u = φ u := sub_eq_zero.mp hu0
    exact huS.2.ne heq.symm
  rw [ae_iff]
  have hset : {a | ¬ g a ≤ φ a} ∩ Icc 0 T = S := by
    ext u; simp [S, not_le, and_comm]
  rw [Measure.restrict_apply' measurableSet_Icc, hset]
  exact hS_vol

/-- Uniform convergence on `[0, T]` and continuity of the limit survival convolution
`t ↦ ∫ u in Ioc 0 t, w u * (1 - cdf G (t - u)) * lam u` from `L^∞` weak-star convergence of
`[0, 1]`-valued functions `v k` to `w`. -/
theorem survival_conv_tendstoUniformlyOn {T : ℝ} (hT : 0 ≤ T) {lam : ℝ → ℝ}
    (hlam_meas : Measurable lam) (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_int : IntegrableOn lam (Ioc 0 T) volume)
    (G : Measure ℝ) [IsProbabilityMeasure G] [NullSingletonClass G]
    {v : ℕ → ℝ → ℝ} (hv_m : ∀ k, Measurable (v k)) (hv_bd : ∀ k u, 0 ≤ v k u ∧ v k u ≤ 1)
    {w : ℝ → ℝ} (hw_m : Measurable w) (hw_mem : ∀ u, w u ∈ Icc 0 1)
    (hw_lim : ∀ ψ : ℝ → ℝ, IntegrableOn ψ (Icc 0 T) volume →
      Tendsto (fun k ↦ ∫ u in Icc 0 T, ψ u * v k u) atTop (𝓝 (∫ u in Icc 0 T, ψ u * w u))) :
    ContinuousOn (fun t ↦ ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) (Icc 0 T) ∧
      TendstoUniformlyOn
        (fun k t ↦ ∫ u in Ioc 0 t, v k u * (1 - (cdf G (t - u) : ℝ)) * lam u)
        (fun t ↦ ∫ u in Ioc 0 t, w u * (1 - (cdf G (t - u) : ℝ)) * lam u) atTop (Icc 0 T) := by
  let Y_of (f : ℝ → ℝ) (t : ℝ) : ℝ :=
    ∫ u in Ioc 0 t, f u * (1 - (cdf G (t - u) : ℝ)) * lam u
  have hcdf_m : Measurable (fun x : ℝ ↦ (cdf G x : ℝ)) :=
    (Measure.continuous_cdf_of_noAtoms G).measurable
  have hmod := survival_conv_uniformModulus hT hlam_meas hlam_nn hlam_int G
  have hY_cont : ContinuousOn (Y_of w) (Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    obtain ⟨δ, hδ, hδ_bd⟩ := hmod (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    exact (hδ_bd w hw_m hw_mem s hs t ht hdist).trans_lt (half_lt_self hε)
  have hY_pt (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun k ↦ Y_of (v k) t) atTop (𝓝 (Y_of w t)) := by
    let ψ : ℝ → ℝ := (Ioc 0 t).indicator (fun u ↦ (1 - (cdf G (t - u) : ℝ)) * lam u)
    have hψ_m : Measurable ψ :=
      ((measurable_const.sub (hcdf_m.comp (measurable_const.sub measurable_id))).mul
        hlam_meas).indicator measurableSet_Ioc
    have hlam_Icc : IntegrableOn lam (Icc 0 T) volume := by
      rw [IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]; exact hlam_int
    have hψ_int : IntegrableOn ψ (Icc 0 T) volume := by
      refine hlam_Icc.mono' hψ_m.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      dsimp only [ψ]
      by_cases hu : u ∈ Ioc 0 t
      · rw [indicator_of_mem hu, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (cdf_le_one G _)), abs_of_nonneg (hlam_nn u)]
        exact mul_le_of_le_one_left (hlam_nn u) (by linarith [cdf_nonneg G (t - u)])
      · rw [indicator_of_notMem hu, norm_zero]
        exact hlam_nn u
    have heq_Icc (f : ℝ → ℝ) : (∫ u in Icc 0 T, ψ u * f u) = Y_of f t := by
      have hfun : (fun u ↦ ψ u * f u) =
          (Ioc 0 t).indicator (fun u ↦ f u * (1 - (cdf G (t - u) : ℝ)) * lam u) := by
        ext u; dsimp only [ψ]
        by_cases hu : u ∈ Ioc 0 t <;> simp [hu]; ring
      rw [hfun, setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))]
    simpa only [heq_Icc] using hw_lim ψ hψ_int
  refine ⟨hY_cont, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_bd⟩ := hmod (ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hδ (add_pos_of_nonneg_of_pos hT zero_lt_one) :
    0 < δ / (T + 1))
  have hstep_lt : T / ((M : ℝ) + 1) < δ := by
    calc T / ((M : ℝ) + 1) ≤ (T + 1) * (1 / ((M : ℝ) + 1)) := by
          rw [mul_one_div]; gcongr; linarith
      _ < (T + 1) * (δ / (T + 1)) := mul_lt_mul_of_pos_left hM (by positivity)
      _ = δ := by field_simp
  let s : ℕ → ℝ := fun j ↦ (j : ℝ) * T / ((M : ℝ) + 1)
  have hs_mem (j : ℕ) (hj : j ≤ M + 1) : s j ∈ Icc 0 T := by
    refine ⟨by dsimp only [s]; positivity, ?_⟩
    dsimp only [s]; rw [div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hT).trans_eq (mul_comm _ _)
  have hgrid_ev : ∀ᶠ k in atTop, ∀ j ∈ Finset.range (M + 2),
      |Y_of w (s j) - Y_of (v k) (s j)| < ε / 3 := by
    rw [eventually_all_finset]
    intro j hj
    have hj_le : j ≤ M + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (hY_pt (s j) (hs_mem j hj_le))) (ε / 3)
      (by positivity)
    refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    simpa only [Real.dist_eq, abs_sub_comm] using hK k hk
  filter_upwards [hgrid_ev] with k hk t ht
  have hidx : ∃ j ≤ M + 1, |t - s j| < δ := by
    rcases eq_or_lt_of_le ht.2 with htT_eq | htT
    · refine ⟨M + 1, le_rfl, ?_⟩
      have hsm : s (M + 1) = T := by
        dsimp only [s]; push_cast; rw [mul_div_cancel_left₀ _ (by positivity)]
      rw [htT_eq, hsm, sub_self, abs_zero]
      exact hδ
    · have hT_pos : 0 < T := ht.1.trans_lt htT
      let j : ℕ := ⌊t * ((M : ℝ) + 1) / T⌋₊
      have hj_nn : 0 ≤ t * ((M : ℝ) + 1) / T :=
        div_nonneg (mul_nonneg ht.1 (by positivity)) hT_pos.le
      have hj_lt : j < M + 1 := by
        rw [Nat.floor_lt hj_nn, div_lt_iff₀ hT_pos]
        calc t * ((M : ℝ) + 1) = ((M : ℝ) + 1) * t := by ring
          _ < ((M : ℝ) + 1) * T := mul_lt_mul_of_pos_left htT (by positivity)
          _ = ↑(M + 1) * T := by push_cast; rfl
      refine ⟨j, hj_lt.le, ?_⟩
      have hlo : s j ≤ t := by
        calc s j = (j : ℝ) * T / ((M : ℝ) + 1) := rfl
          _ ≤ (t * ((M : ℝ) + 1) / T) * T / ((M : ℝ) + 1) := by
              gcongr; exact Nat.floor_le hj_nn
          _ = t := by field_simp
      have hhi : t - s j < T / ((M : ℝ) + 1) := by
        have hlt1 : t * ((M : ℝ) + 1) / T < (j : ℝ) + 1 := Nat.lt_floor_add_one _
        have hlt2 : t < s (j + 1) := by
          calc t = (t * ((M : ℝ) + 1) / T) * T / ((M : ℝ) + 1) := by field_simp
            _ < ((j : ℝ) + 1) * T / ((M : ℝ) + 1) := by gcongr
            _ = s (j + 1) := by dsimp only [s]; push_cast; rfl
        have hdiff : s (j + 1) - s j = T / ((M : ℝ) + 1) := by
          dsimp only [s]; push_cast; ring
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      exact hhi.trans hstep_lt
  obtain ⟨j, hj_le, hj_dist⟩ := hidx
  have h1 := hδ_bd w hw_m hw_mem (s j) (hs_mem j hj_le) t ht hj_dist
  have h2 := hk j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le))
  have h3 := hδ_bd (v k) (hv_m k) (hv_bd k) t ht (s j) (hs_mem j hj_le)
    (by rwa [abs_sub_comm])
  rw [Real.dist_eq]
  calc |Y_of w t - Y_of (v k) t|
      = |(Y_of w t - Y_of w (s j)) + ((Y_of w (s j) - Y_of (v k) (s j)) +
          (Y_of (v k) (s j) - Y_of (v k) t))| := by ring_nf
    _ ≤ |Y_of w t - Y_of w (s j)| + (|Y_of w (s j) - Y_of (v k) (s j)| +
          |Y_of (v k) (s j) - Y_of (v k) t|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

end DensityHelpers

end Papers.arxiv_2511_07650
