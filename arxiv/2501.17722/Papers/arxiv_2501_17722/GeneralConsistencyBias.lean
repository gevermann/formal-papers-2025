module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadezhda Gribkova, Mengqi Wang, Ričardas
   Zitikis, "Fundamentals of non-parametric statistical inference for integrated quantiles",
   arXiv:2501.17722, https://arxiv.org/abs/2501.17722, DOI:
   https://doi.org/10.1016/j.risk.2025.100026. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17722.LayerIdentities

import Mathlib.MeasureTheory.Integral.Prod

/-!
# General Consistency and Finite-Sample Bias for Integrated Quantiles

Design-free measurability, asymptotic quantile boundedness, $o_{\mathbb{P}}(1)$ remainder
negligibility, consistency equivalences, and finite-sample bias identities and sign bounds for
upper-, lower-, and middle-layer integrated quantiles under general sequences of random or
deterministic cumulative distribution functions.

## Main declarations

* `Papers.«arxiv-2501.17722».tendstoInMeasure_iff_tendsto_measureReal_lt`,
  `Papers.«arxiv-2501.17722».measurable_uncurry_of_rightContinuous`,
  `Papers.«arxiv-2501.17722».aemeasurable_uncurry_of_ae_rightContinuous`,
  `Papers.«arxiv-2501.17722».measurable_genInvCdf_eval`,
  `Papers.«arxiv-2501.17722».measurable_upperLayerInt_eval`,
  `Papers.«arxiv-2501.17722».measurable_lowerLayerInt_eval`,
  `Papers.«arxiv-2501.17722».measurable_middleLayerInt_eval`,
  `Papers.«arxiv-2501.17722».measurable_quantileRem_eval`: tail-probability form of convergence
  in measure, joint measurability from coordinatewise measurability and right-continuity, and
  measurability (plus almost-everywhere measurability) of quantile, layer, and remainder maps.
* `Papers.«arxiv-2501.17722».exists_tendsto_measureReal_abs_genInvCdf_sub_gt`,
  `Papers.«arxiv-2501.17722».tendsto_measureReal_abs_quantileRem_gt`,
  `Papers.«arxiv-2501.17722».tendstoInMeasure_quantileRem`: asymptotic quantile boundedness and
  $o_{\mathbb{P}}(1)$ remainder negligibility without quantile continuity.
* `Papers.«arxiv-2501.17722».upperLayerInt_sub_setIntegral_tendstoInMeasure`,
  `Papers.«arxiv-2501.17722».tendstoInMeasure_upperLayerInt_iff`,
  `Papers.«arxiv-2501.17722».lowerLayerInt_sub_setIntegral_tendstoInMeasure`,
  `Papers.«arxiv-2501.17722».tendstoInMeasure_lowerLayerInt_iff`,
  `Papers.«arxiv-2501.17722».middleLayerInt_sub_intervalIntegral_tendstoInMeasure`,
  `Papers.«arxiv-2501.17722».tendstoInMeasure_middleLayerInt_iff`: consistency expansions and
  equivalences for upper-, lower-, and middle-layer quantile integrals.
* `Papers.«arxiv-2501.17722».upperLayerBias`, `Papers.«arxiv-2501.17722».lowerLayerBias`,
  `Papers.«arxiv-2501.17722».middleLayerBias`,
  `Papers.«arxiv-2501.17722».upperLayerBias_eq_neg_integral_quantileRem`,
  `Papers.«arxiv-2501.17722».upperLayerBias_nonpos`,
  `Papers.«arxiv-2501.17722».lowerLayerBias_eq_integral_quantileRem`,
  `Papers.«arxiv-2501.17722».lowerLayerBias_nonneg`,
  `Papers.«arxiv-2501.17722».integrable_genInvCdf_of_isMomentCdf_one`,
  `Papers.«arxiv-2501.17722».lowerLayerBias_eq_neg_upperLayerBias`,
  `Papers.«arxiv-2501.17722».middleLayerBias_eq_sub_integral_quantileRem`: bias formulas and sign
  bounds for unbiased cumulative distribution function estimators.

## Source correspondence

Formalizes Nadezhda Gribkova, Mengqi Wang, and Ričardas Zitikis, *Fundamentals of non-parametric
statistical inference for integrated quantiles*, `arXiv:2501.17722v3`
(`IntegratedQ-21.tex`):
* `\label{corollary-1upper}`, `\eqref{cond-0upper}`, `\eqref{eq-1aupper}`,
  `\eqref{eq-1aupper-a}`, `\eqref{eq-1aupper-b}`:
  `exists_tendsto_measureReal_abs_genInvCdf_sub_gt`, `tendsto_measureReal_abs_quantileRem_gt`,
  `tendstoInMeasure_quantileRem`, `upperLayerInt_sub_setIntegral_tendstoInMeasure`,
  `tendstoInMeasure_upperLayerInt_iff`, `tendsto_measureReal_upperLayerInt_iff`.
* `\label{corollary-2upper}`, `\eqref{cond-0bupper}`, `\eqref{cond-0bupper-bias}`,
  `\label{note+bias}`, `\eqref{note+bias-up}`: `upperLayerBias`, `upperLayerBias_const`,
  `upperLayerBias_const_eq_neg_quantileRem`, `integrable_setIntegral_one_sub_Ioi`,
  `integrable_upperLayerInt`, `upperLayerBias_eq_neg_integral_quantileRem`,
  `upperLayerBias_nonpos`.
* `\label{corollary-1lower}`, `\eqref{eq-1a}`, `\eqref{eq-1a-a}`, `\eqref{eq-1a-b}`:
  `lowerLayerInt_sub_setIntegral_tendstoInMeasure`, `tendstoInMeasure_lowerLayerInt_iff`,
  `tendsto_measureReal_lowerLayerInt_iff`.
* `\label{corollary-2lower}`, `\label{example-lower2a}`: `lowerLayerBias`,
  `lowerLayerBias_const`, `integrable_setIntegral_Iic`, `integrable_lowerLayerInt`,
  `lowerLayerBias_eq_integral_quantileRem`, `lowerLayerBias_nonneg`,
  `integrable_genInvCdf_of_isMomentCdf_one`, `lowerLayerBias_eq_neg_upperLayerBias`.
* `\label{corollary-1middle}`, `\eqref{eq-1b}`, `\eqref{eq-1b-a}`, `\eqref{eq-1b-b}`:
  `middleLayerInt_sub_intervalIntegral_tendstoInMeasure`, `tendstoInMeasure_middleLayerInt_iff`,
  `tendsto_measureReal_middleLayerInt_iff`.
* `\label{corollary-2middle}`: `middleLayerBias`, `middleLayerBias_const`,
  `integrable_intervalIntegral_cdf`, `integrable_middleLayerInt`,
  `middleLayerBias_eq_sub_integral_quantileRem`.
-/

public section

namespace Papers.arxiv_2501_17722

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Convergence-in-probability and joint measurability helpers -/

section MeasurabilityAndProbabilityHelpers

private lemma kolmogorovCdfDist_nonneg_cb {F G : ℝ → ℝ} (hF : IsCdf F) (hG : IsCdf G) :
    0 ≤ kolmogorovCdfDist F G :=
  (abs_nonneg _).trans
    (abs_sub_le_kolmogorovCdfDist (bddAbove_range_abs_sub_of_Icc hF.mem_Icc hG.mem_Icc) 0)

private lemma intervalIntegrable_cdf_cb {F : ℝ → ℝ} (hF : IsCdf F) (a b : ℝ) :
    IntervalIntegrable F volume a b :=
  intervalIntegrable_iff.mpr ((integrableOn_const (C := (1 : ℝ))
    (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)).mono'
    hF.monotone.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF.nonneg x)]; exact hF.le_one x))

private lemma measureReal_mono_ae_cb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ B) :
    P.real A ≤ P.real B := by
  have hsub : A ⊆ B ∪ {ω | ¬(ω ∈ A → ω ∈ B)} := fun ω hA ↦
    (em (ω ∈ A → ω ∈ B)).elim (fun hAB ↦ Or.inl (hAB hA)) Or.inr
  exact ENNReal.toReal_mono (measure_ne_top P B) ((measure_mono hsub).trans
    ((measure_union_le _ _).trans_eq (by rw [ae_iff.mp h, add_zero])))

private lemma tendsto_measureReal_lt_iff_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : ℕ → Ω → ℝ} {l : Filter ℕ} :
    (∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |f n ω|}) l (𝓝 0)) ↔
      ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |f n ω|}) l (𝓝 0) :=
  ⟨fun h ε hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_mono fun _ hω ↦ (half_lt_self hε).trans_le hω)
      (h (ε / 2) (half_pos hε)),
    fun h ε hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_mono fun _ (hω : ε < _) ↦ hω.le) (h ε hε)⟩

/-- Equivalence of `TendstoInMeasure` on `ℝ` with strict tail-probability convergence
`P.real {ω | ε < |X n ω - Z ω|} → 0`. -/
theorem tendstoInMeasure_iff_tendsto_measureReal_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {l : Filter ℕ} {Z : Ω → ℝ} :
    TendstoInMeasure P X l Z ↔
      ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |X n ω - Z ω|}) l (𝓝 0) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  simp_rw [Real.dist_eq]
  exact tendsto_measureReal_lt_iff_le.symm

private lemma tendstoInMeasure_of_eventually_ae_zero_cb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {l : Filter ℕ}
    (h : ∀ᶠ n in l, ∀ᵐ ω ∂P, X n ω = 0) :
    TendstoInMeasure P X l (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt]
  intro ε hε
  refine tendsto_const_nhds.congr' (h.mono fun n hn ↦ ?_)
  symm
  refine le_antisymm ?_ measureReal_nonneg
  calc P.real {ω | ε < |X n ω - 0|}
      ≤ P.real (∅ : Set Ω) := measureReal_mono_ae_cb (hn.mono fun ω h0 hgt ↦ by
        simp [h0] at hgt; linarith)
    _ = 0 := measureReal_empty

private lemma tendstoInMeasure_sub_zero_add_cb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ} {l : Filter ℕ}
    (hX : TendstoInMeasure P X l (fun _ ↦ 0)) (hY : TendstoInMeasure P Y l (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ω ↦ X n ω + Y n ω) l (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt] at hX hY ⊢
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
  have hsub : {ω | ε < |X n ω + Y n ω - 0|} ⊆
      {ω | ε / 2 < |X n ω|} ∪ {ω | ε / 2 < |Y n ω|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, sub_zero, Set.mem_union] at hω ⊢
    by_contra! hle
    linarith [abs_add_le (X n ω) (Y n ω), hle.1, hle.2]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma tendstoInMeasure_sub_zero_neg_cb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {l : Filter ℕ}
    (hX : TendstoInMeasure P X l (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ω ↦ -X n ω) l (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt] at hX ⊢
  intro ε hε; simpa only [sub_zero, abs_neg] using hX ε hε

private lemma tendstoInMeasure_iff_of_sub_tendstoInMeasure_cb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ} {l : Filter ℕ}
    (hdiff : TendstoInMeasure P (fun n ω ↦ X n ω - Y n ω) l (fun _ ↦ 0)) :
    TendstoInMeasure P X l (fun _ ↦ 0) ↔ TendstoInMeasure P Y l (fun _ ↦ 0) :=
  ⟨fun hX ↦ (show Y = fun n ω ↦ X n ω + -(X n ω - Y n ω) by ext; ring) ▸
      tendstoInMeasure_sub_zero_add_cb hX (tendstoInMeasure_sub_zero_neg_cb hdiff),
   fun hY ↦ (show X = fun n ω ↦ Y n ω + (X n ω - Y n ω) by ext; ring) ▸
      tendstoInMeasure_sub_zero_add_cb hY hdiff⟩

private noncomputable def dyadicCeil (k : ℕ) (x : ℝ) : ℝ :=
  (⌈x * (2 : ℝ) ^ k⌉ : ℝ) / (2 : ℝ) ^ k

private lemma tendsto_dyadicCeil_nhdsWithin (x : ℝ) :
    Tendsto (fun k ↦ dyadicCeil k x) atTop (𝓝[Set.Ici x] x) := by
  have hlo (k : ℕ) : x ≤ dyadicCeil k x :=
    (le_div_iff₀ (by positivity)).mpr (Int.le_ceil _)
  have hhi (k : ℕ) : dyadicCeil k x ≤ x + (1 / 2 : ℝ) ^ k := by
    have hlt : (⌈x * (2 : ℝ) ^ k⌉ : ℝ) < x * (2 : ℝ) ^ k + 1 := Int.ceil_lt_add_one _
    calc dyadicCeil k x
        ≤ (x * (2 : ℝ) ^ k + 1) / (2 : ℝ) ^ k :=
          div_le_div_of_nonneg_right hlt.le (by positivity)
      _ = x + (1 / 2 : ℝ) ^ k := by
          have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
          rw [one_div, inv_pow]; field_simp [hpow]
  have hlim : Tendsto (fun k : ℕ ↦ x + (1 / 2 : ℝ) ^ k) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (show (1 / 2 : ℝ) < 1 by norm_num))
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hlo hhi)
    (Eventually.of_forall hlo)

/-- Any function `G : Ω → ℝ → ℝ` measurable in `ω` for each `x` and right-continuous in `x` for
each `ω` is jointly measurable on `Ω × ℝ`. -/
theorem measurable_uncurry_of_rightContinuous {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ℝ → ℝ}
    (hG_rc : ∀ ω x, ContinuousWithinAt (G ω) (Set.Ici x) x)
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x)) :
    Measurable (Function.uncurry G) := by
  have happrox (k : ℕ) : Measurable (fun p : Ω × ℝ ↦ G p.1 (dyadicCeil k p.2)) := by
    let idx : Ω × ℝ → ℤ := fun p ↦ ⌈p.2 * (2 : ℝ) ^ k⌉
    have hidx_mono : Monotone fun y : ℝ ↦ ⌈y * (2 : ℝ) ^ k⌉ := fun _ _ hab ↦
      Int.ceil_mono (mul_le_mul_of_nonneg_right hab (by positivity))
    have hidx : Measurable idx := hidx_mono.measurable.comp measurable_snd
    intro U hU
    have hpre : (fun p : Ω × ℝ ↦ G p.1 (dyadicCeil k p.2)) ⁻¹' U =
        ⋃ m : ℤ, (idx ⁻¹' {m}) ∩ ((fun p : Ω × ℝ ↦ G p.1 ((m : ℝ) / (2 : ℝ) ^ k)) ⁻¹' U) := by
      ext ⟨ω, x⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
        idx, dyadicCeil]
      exact ⟨fun h ↦ ⟨⌈x * (2 : ℝ) ^ k⌉, rfl, h⟩, fun ⟨m, hm, h⟩ ↦ hm ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun m ↦
      (hidx (measurableSet_singleton m)).inter ((hG_meas _).comp measurable_fst hU)
  exact measurable_of_tendsto_metrizable happrox
    (tendsto_pi_nhds.mpr fun ⟨ω, x⟩ ↦ (hG_rc ω x).tendsto.comp (tendsto_dyadicCeil_nhdsWithin x))

/-- Any random function `G : Ω → ℝ → ℝ` measurable in `ω` for each `x` and almost-surely
right-continuous in `x` is almost-everywhere jointly measurable on `P.prod volume`. -/
theorem aemeasurable_uncurry_of_ae_rightContinuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Ω → ℝ → ℝ}
    (hG_rc : ∀ᵐ ω ∂P, ∀ x, ContinuousWithinAt (G ω) (Set.Ici x) x)
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x)) :
    AEMeasurable (Function.uncurry G) (P.prod volume) := by
  classical
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hG_rc)
  let G' : Ω → ℝ → ℝ := fun ω x ↦ if ω ∈ Nᶜ then G ω x else 0
  refine ⟨Function.uncurry G', measurable_uncurry_of_rightContinuous
    (fun ω x ↦ by
      by_cases hω : ω ∈ N
      · have hrow : G' ω = 0 := by ext y; simp [G', hω]
        rw [hrow]; exact continuousWithinAt_const
      · have hrow : G' ω = G ω := by ext y; simp [G', hω]
        have hrc : ∀ y, ContinuousWithinAt (G ω) (Set.Ici y) y :=
          not_not.mp fun hnot ↦ hω (hN_sub hnot)
        rw [hrow]; exact hrc x)
    (fun x ↦ Measurable.ite hN_meas.compl (hG_meas x) measurable_const), ?_⟩
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (t := N ×ˢ Set.univ)
    (fun ⟨ω, x⟩ hne ↦ ⟨by_contra fun hω ↦ hne (by simp [Function.uncurry, G', hω]),
      Set.mem_univ x⟩)
    (by rw [Measure.prod_prod, hN_null, zero_mul])

/-- Measurability of `ω ↦ genInvCdf (G ω) p` for `p ∈ Set.Ioo 0 1`. -/
theorem measurable_genInvCdf_eval {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ℝ → ℝ}
    (hG : ∀ ω, IsCdf (G ω)) (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Measurable (fun ω ↦ genInvCdf (G ω) p) := by
  refine measurable_of_Iic fun x ↦ ?_
  have hset : (fun ω ↦ genInvCdf (G ω) p) ⁻¹' Set.Iic x = (fun ω ↦ G ω x) ⁻¹' Set.Ici p := by
    ext ω; exact (hG ω).genInvCdf_le_iff hp.1 hp.2
  rw [hset]; exact hG_meas x measurableSet_Ici

/-- Measurability of `ω ↦ ∫ x in s, G ω x`. -/
theorem measurable_setIntegral_cdf_eval {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ℝ → ℝ}
    (hG : ∀ ω, IsCdf (G ω)) (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x)) (s : Set ℝ) :
    Measurable (fun ω ↦ ∫ x in s, G ω x) :=
  (measurable_uncurry_of_rightContinuous (fun ω x ↦ (hG ω).continuousWithinAt_Ici x)
    hG_meas).stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of `ω ↦ ∫ x in s, (1 - G ω x)`. -/
theorem measurable_setIntegral_one_sub_cdf_eval {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ℝ → ℝ}
    (hG : ∀ ω, IsCdf (G ω)) (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x)) (s : Set ℝ) :
    Measurable (fun ω ↦ ∫ x in s, (1 - G ω x)) :=
  (measurable_const.sub (measurable_uncurry_of_rightContinuous
    (fun ω x ↦ (hG ω).continuousWithinAt_Ici x)
    hG_meas)).stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of `ω ↦ ∫ x in a..b, G ω x`. -/
theorem measurable_intervalIntegral_cdf_eval {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ℝ → ℝ}
    (hG : ∀ ω, IsCdf (G ω)) (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x)) (a b : ℝ) :
    Measurable (fun ω ↦ ∫ x in a..b, G ω x) := by
  simp_rw [intervalIntegral]
  exact (measurable_setIntegral_cdf_eval hG hG_meas (Set.Ioc a b)).sub
    (measurable_setIntegral_cdf_eval hG hG_meas (Set.Ioc b a))

private lemma measurable_uncurry_genInvCdf_Ioo {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ℝ → ℝ}
    (hG : ∀ ω, IsCdf (G ω)) (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x)) :
    Measurable (fun p : Ω × ℝ ↦ if p.2 ∈ Set.Ioo (0 : ℝ) 1 then genInvCdf (G p.1) p.2 else 0) := by
  refine measurable_of_Iic fun x ↦ ?_
  have hset :
      (fun p : Ω × ℝ ↦ if p.2 ∈ Set.Ioo (0 : ℝ) 1 then genInvCdf (G p.1) p.2 else 0) ⁻¹'
        Set.Iic x =
      ({p : Ω × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) 1} ∩ {p : Ω × ℝ | p.2 ≤ G p.1 x}) ∪
      ({p : Ω × ℝ | p.2 ∉ Set.Ioo (0 : ℝ) 1} ∩ {p : Ω × ℝ | (0 : ℝ) ≤ x}) := by
    ext ⟨ω, u⟩
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_inter_iff]
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · simp only [hu, ↓reduceIte, not_true_eq_false, false_and, or_false, true_and]
      exact (hG ω).genInvCdf_le_iff hu.1 hu.2
    · simp [hu]
  rw [hset]
  exact (measurableSet_Ioo.preimage measurable_snd |>.inter
    (measurableSet_le measurable_snd ((hG_meas x).comp measurable_fst))).union
    ((measurableSet_Ioo.preimage measurable_snd).compl.inter
      (measurableSet_le measurable_const measurable_const))

/-- Measurability of `ω ↦ upperLayerInt (G ω) p` for `p ∈ Set.Ioo 0 1`. -/
theorem measurable_upperLayerInt_eval {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ℝ → ℝ}
    (hG : ∀ ω, IsCdf (G ω)) (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Measurable (fun ω ↦ upperLayerInt (G ω) p) := by
  have heq : (fun ω ↦ upperLayerInt (G ω) p) =
      fun ω ↦ ∫ u in Set.Ioo p 1, if u ∈ Set.Ioo (0 : ℝ) 1 then genInvCdf (G ω) u else 0 := by
    ext ω; rw [upperLayerInt_apply]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
      (ite_eq_left ⟨hp.1.trans hu.1, hu.2⟩).symm
  rw [heq]
  exact (measurable_uncurry_genInvCdf_Ioo
    hG hG_meas).stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of `ω ↦ lowerLayerInt (G ω) p` for `p ∈ Set.Ioo 0 1`. -/
theorem measurable_lowerLayerInt_eval {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ℝ → ℝ}
    (hG : ∀ ω, IsCdf (G ω)) (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Measurable (fun ω ↦ lowerLayerInt (G ω) p) := by
  have heq : (fun ω ↦ lowerLayerInt (G ω) p) =
      fun ω ↦ ∫ u in Set.Ioo 0 p, if u ∈ Set.Ioo (0 : ℝ) 1 then genInvCdf (G ω) u else 0 := by
    ext ω; rw [lowerLayerInt_apply]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
      (ite_eq_left ⟨hu.1, hu.2.trans hp.2⟩).symm
  rw [heq]
  exact (measurable_uncurry_genInvCdf_Ioo
    hG hG_meas).stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of `ω ↦ middleLayerInt (G ω) p₁ p₂` for `0 < p₁` and `p₂ < 1`. -/
theorem measurable_middleLayerInt_eval {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ℝ → ℝ}
    (hG : ∀ ω, IsCdf (G ω)) (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : p₂ < 1) :
    Measurable (fun ω ↦ middleLayerInt (G ω) p₁ p₂) := by
  have heq : (fun ω ↦ middleLayerInt (G ω) p₁ p₂) =
      fun ω ↦ ∫ u in Set.Ioo p₁ p₂, if u ∈ Set.Ioo (0 : ℝ) 1 then genInvCdf (G ω) u else 0 := by
    ext ω; rw [middleLayerInt_apply]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
      (ite_eq_left ⟨hp₁.trans hu.1, hu.2.trans hp₂⟩).symm
  rw [heq]
  exact (measurable_uncurry_genInvCdf_Ioo
    hG hG_meas).stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of `ω ↦ quantileRem p F (G ω)` for `p ∈ Set.Ioo 0 1`. -/
theorem measurable_quantileRem_eval {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ℝ → ℝ}
    (hG : ∀ ω, IsCdf (G ω)) (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    (F : ℝ → ℝ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Measurable (fun ω ↦ quantileRem p F (G ω)) := by
  have hG_joint := measurable_uncurry_of_rightContinuous
    (fun ω x ↦ (hG ω).continuousWithinAt_Ici x) hG_meas
  have hq_meas := measurable_genInvCdf_eval hG hG_meas hp
  let S₁ : Set (Ω × ℝ) := {r | genInvCdf (G r.1) p < r.2 ∧ r.2 ≤ genInvCdf F p}
  let S₂ : Set (Ω × ℝ) := {r | genInvCdf F p < r.2 ∧ r.2 ≤ genInvCdf (G r.1) p}
  have hS₁ : MeasurableSet S₁ :=
    (measurableSet_lt (hq_meas.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hS₂ : MeasurableSet S₂ :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hq_meas.comp measurable_fst))
  have hf : Measurable (fun r : Ω × ℝ ↦ G r.1 r.2 - p) := hG_joint.sub measurable_const
  have heq : (fun ω ↦ quantileRem p F (G ω)) = fun ω ↦
      (∫ x, S₁.indicator (fun r : Ω × ℝ ↦ G r.1 r.2 - p) (ω, x)) -
        ∫ x, S₂.indicator (fun r : Ω × ℝ ↦ G r.1 r.2 - p) (ω, x) := by
    ext ω; rw [quantileRem_apply, intervalIntegral]; congr 1
    · rw [← integral_indicator measurableSet_Ioc]; rfl
    · rw [← integral_indicator measurableSet_Ioc]; rfl
  rw [heq]
  exact (hf.indicator hS₁).stronglyMeasurable.integral_prod_right'.measurable.sub
    (hf.indicator hS₂).stronglyMeasurable.integral_prod_right'.measurable

private lemma exists_measurable_isCdf_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsCdf (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x)) :
    ∃ G' : Ω → ℝ → ℝ, (∀ ω, IsCdf (G' ω)) ∧
      (∀ x : ℝ, Measurable (fun ω ↦ G' ω x)) ∧ (∀ᵐ ω ∂P, G' ω = G ω) := by
  classical
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hG)
  let F₀ : ℝ → ℝ := cdf (Measure.dirac (0 : ℝ))
  let G' : Ω → ℝ → ℝ := fun ω x ↦ if ω ∈ Nᶜ then G ω x else F₀ x
  refine ⟨G', fun ω ↦ ?_, fun x ↦ Measurable.ite hN_meas.compl (hG_meas x) measurable_const, ?_⟩
  · by_cases hω : ω ∈ N
    · have hrow : G' ω = F₀ := by ext x; simp [G', hω]
      rw [hrow]; exact isCdf_cdf _
    · have hrow : G' ω = G ω := by ext x; simp [G', hω]
      rw [hrow]; exact not_not.mp fun hnot ↦ hω (hN_sub hnot)
  · rw [ae_iff]
    refine measure_mono_null (fun ω hne ↦ by_contra fun hω ↦ hne ?_) hN_null
    ext x; simp [G', hω]

/-- Almost-everywhere measurability of `ω ↦ genInvCdf (G ω) p` for `p ∈ Set.Ioo 0 1`. -/
theorem aemeasurable_genInvCdf_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsCdf (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x)) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    AEMeasurable (fun ω ↦ genInvCdf (G ω) p) P := by
  obtain ⟨G', hG'_c, hG'_m, hae⟩ := exists_measurable_isCdf_ae_eq hG hG_meas
  exact (measurable_genInvCdf_eval hG'_c hG'_m hp).aemeasurable.congr
    (hae.mono fun _ h ↦ by dsimp only; rw [h])

/-- Almost-everywhere measurability of `ω ↦ ∫ x in s, G ω x`. -/
theorem aemeasurable_setIntegral_cdf_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsCdf (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x)) (s : Set ℝ) :
    AEMeasurable (fun ω ↦ ∫ x in s, G ω x) P := by
  obtain ⟨G', hG'_c, hG'_m, hae⟩ := exists_measurable_isCdf_ae_eq hG hG_meas
  exact (measurable_setIntegral_cdf_eval hG'_c hG'_m s).aemeasurable.congr
    (hae.mono fun _ h ↦ by simp_rw [h])

/-- Almost-everywhere measurability of `ω ↦ ∫ x in s, (1 - G ω x)`. -/
theorem aemeasurable_setIntegral_one_sub_cdf_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsCdf (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x)) (s : Set ℝ) :
    AEMeasurable (fun ω ↦ ∫ x in s, (1 - G ω x)) P := by
  obtain ⟨G', hG'_c, hG'_m, hae⟩ := exists_measurable_isCdf_ae_eq hG hG_meas
  exact (measurable_setIntegral_one_sub_cdf_eval hG'_c hG'_m s).aemeasurable.congr
    (hae.mono fun _ h ↦ by simp_rw [h])

/-- Almost-everywhere measurability of `ω ↦ ∫ x in a..b, G ω x`. -/
theorem aemeasurable_intervalIntegral_cdf_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsCdf (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x)) (a b : ℝ) :
    AEMeasurable (fun ω ↦ ∫ x in a..b, G ω x) P := by
  obtain ⟨G', hG'_c, hG'_m, hae⟩ := exists_measurable_isCdf_ae_eq hG hG_meas
  exact (measurable_intervalIntegral_cdf_eval hG'_c hG'_m a b).aemeasurable.congr
    (hae.mono fun _ h ↦ by simp_rw [h])

/-- Almost-everywhere measurability of `ω ↦ upperLayerInt (G ω) p` for `p ∈ Set.Ioo 0 1`. -/
theorem aemeasurable_upperLayerInt_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsCdf (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x)) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    AEMeasurable (fun ω ↦ upperLayerInt (G ω) p) P := by
  obtain ⟨G', hG'_c, hG'_m, hae⟩ := exists_measurable_isCdf_ae_eq hG hG_meas
  exact (measurable_upperLayerInt_eval hG'_c hG'_m hp).aemeasurable.congr
    (hae.mono fun _ h ↦ by dsimp only; rw [h])

/-- Almost-everywhere measurability of `ω ↦ lowerLayerInt (G ω) p` for `p ∈ Set.Ioo 0 1`. -/
theorem aemeasurable_lowerLayerInt_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsCdf (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x)) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    AEMeasurable (fun ω ↦ lowerLayerInt (G ω) p) P := by
  obtain ⟨G', hG'_c, hG'_m, hae⟩ := exists_measurable_isCdf_ae_eq hG hG_meas
  exact (measurable_lowerLayerInt_eval hG'_c hG'_m hp).aemeasurable.congr
    (hae.mono fun _ h ↦ by dsimp only; rw [h])

/-- Almost-everywhere measurability of `ω ↦ middleLayerInt (G ω) p₁ p₂` for `0 < p₁` and
`p₂ < 1`. -/
theorem aemeasurable_middleLayerInt_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsCdf (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : p₂ < 1) :
    AEMeasurable (fun ω ↦ middleLayerInt (G ω) p₁ p₂) P := by
  obtain ⟨G', hG'_c, hG'_m, hae⟩ := exists_measurable_isCdf_ae_eq hG hG_meas
  exact (measurable_middleLayerInt_eval hG'_c hG'_m hp₁ hp₂).aemeasurable.congr
    (hae.mono fun _ h ↦ by dsimp only; rw [h])

/-- Almost-everywhere measurability of `ω ↦ quantileRem p F (G ω)` for `p ∈ Set.Ioo 0 1`. -/
theorem aemeasurable_quantileRem_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsCdf (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x)) (F : ℝ → ℝ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    AEMeasurable (fun ω ↦ quantileRem p F (G ω)) P := by
  obtain ⟨G', hG'_c, hG'_m, hae⟩ := exists_measurable_isCdf_ae_eq hG hG_meas
  exact (measurable_quantileRem_eval hG'_c hG'_m F hp).aemeasurable.congr
    (hae.mono fun _ h ↦ by dsimp only; rw [h])

end MeasurabilityAndProbabilityHelpers

/-! ### Asymptotic quantile boundedness and remainder $o_{\mathbb{P}}(1)$ negligibility -/

section QuantileBoundednessAndRemainder

private lemma exists_kolmogorovCdfDist_lt_imp_abs_genInvCdf_sub_le {F : ℝ → ℝ} (hF : IsCdf F)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∃ δ > 0, ∃ M > 0, ∀ G : ℝ → ℝ, IsCdf G → kolmogorovCdfDist G F < δ →
      |genInvCdf G p - genInvCdf F p| ≤ M := by
  let δ : ℝ := min (p / 2) ((1 - p) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hp.1) (half_pos (sub_pos.mpr hp.2))
  have hδ_lt_p : δ < p := (min_le_left _ _).trans_lt (half_lt_self hp.1)
  have hp_add_δ : p + δ < 1 := by
    linarith [min_le_right (p / 2) ((1 - p) / 2), sub_pos.mpr hp.2]
  obtain ⟨a, ha⟩ := (hF.tendsto_atBot.eventually (gt_mem_nhds (sub_pos.mpr hδ_lt_p))).exists
  obtain ⟨b, hb⟩ := (hF.tendsto_atTop.eventually (lt_mem_nhds hp_add_δ)).exists
  let M : ℝ := max |a - genInvCdf F p| |b - genInvCdf F p| + 1
  refine ⟨δ, hδ_pos, M, by positivity, fun G hG hdist ↦ ?_⟩
  have hbdd := bddAbove_range_abs_sub_of_Icc hG.mem_Icc hF.mem_Icc
  have ha_lt : G a < p := by
    linarith [(abs_lt.mp ((abs_sub_le_kolmogorovCdfDist hbdd a).trans_lt hdist)).2]
  have hb_ge : p ≤ G b := by
    linarith [(abs_lt.mp ((abs_sub_le_kolmogorovCdfDist hbdd b).trans_lt hdist)).1]
  have hq_lo : a ≤ genInvCdf G p := hG.le_genInvCdf_of_lt hp.2 ha_lt
  have hq_hi : genInvCdf G p ≤ b := hG.genInvCdf_le_of_le hp.1 hb_ge
  rw [abs_le]
  exact ⟨by
      linarith [neg_abs_le (a - genInvCdf F p),
        le_max_left |a - genInvCdf F p| |b - genInvCdf F p|],
    by
      linarith [le_abs_self (b - genInvCdf F p),
        le_max_right |a - genInvCdf F p| |b - genInvCdf F p|]⟩

/-- Asymptotic boundedness in probability of `genInvCdf (F_n n ω) p - genInvCdf F p` under
uniform convergence of `F_n` to `F`, without assuming continuity of `genInvCdf F` at `p`. -/
theorem exists_tendsto_measureReal_abs_genInvCdf_sub_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsCdf F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsCdf (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (h_unif : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_n n ω) F})
      atTop (𝓝 0)) :
    ∃ M > 0, Tendsto (fun n ↦ P.real {ω | M < |genInvCdf (F_n n ω) p - genInvCdf F p|})
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, M, hM_pos, hbound⟩ :=
    exists_kolmogorovCdfDist_lt_imp_abs_genInvCdf_sub_le hF hp
  refine ⟨M, hM_pos, squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hFn.mono fun n hn ↦ measureReal_mono_ae_cb (hn.mono fun ω hG hgt ↦ ?_))
    (h_unif (δ / 2) (half_pos hδ_pos))⟩
  simp only [Set.mem_ofPred_eq] at hgt ⊢
  by_contra! hle
  linarith [hbound (F_n n ω) hG (hle.trans_lt (half_lt_self hδ_pos))]

/-- Convergence in probability to `0` of `|quantileRem p F (F_n n ω)|` under uniform convergence
of `F_n` to `F`, without assuming continuity of `genInvCdf F` at `p`. -/
theorem tendsto_measureReal_abs_quantileRem_gt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsCdf F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsCdf (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (h_unif : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_n n ω) F})
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε < |quantileRem p F (F_n n ω)|}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, M, hM_pos, hbound⟩ :=
    exists_kolmogorovCdfDist_lt_imp_abs_genInvCdf_sub_le hF hp
  let η : ℝ := min δ (ε / M)
  have hη_pos : 0 < η := lt_min hδ_pos (div_pos hε hM_pos)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hFn.mono fun n hn ↦ measureReal_mono_ae_cb (hn.mono fun ω hG hgt ↦ ?_))
    (h_unif (η / 2) (half_pos hη_pos))
  simp only [Set.mem_ofPred_eq] at hgt ⊢
  by_contra! hle
  have hdist : kolmogorovCdfDist (F_n n ω) F < η := hle.trans_lt (half_lt_self hη_pos)
  have hq : |genInvCdf (F_n n ω) p - genInvCdf F p| ≤ M :=
    hbound (F_n n ω) hG (hdist.trans_le (min_le_left _ _))
  have hrem := (abs_quantileRem_le_mul_kolmogorovCdfDist hF hG hp).trans
    (mul_le_mul hq (hdist.le.trans (min_le_right _ _))
      (kolmogorovCdfDist_nonneg_cb hG hF) hM_pos.le)
  rw [mul_div_cancel₀ _ hM_pos.ne'] at hrem
  linarith

/-- Convergence in probability to `0` of `quantileRem p F (F_n n ω)` under uniform convergence of
`F_n` to `F`, without assuming continuity of `genInvCdf F` at `p`. -/
theorem tendstoInMeasure_quantileRem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsCdf F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsCdf (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (h_unif : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_n n ω) F})
      atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ quantileRem p F (F_n n ω)) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt]
  intro ε hε; simpa only [sub_zero] using tendsto_measureReal_abs_quantileRem_gt hF hFn hp h_unif hε

end QuantileBoundednessAndRemainder

/-! ### Consistency expansions and equivalences for layer quantile integrals -/

section ConsistencyCorollaries

/-- Linearized asymptotic expansion in probability for `upperLayerInt (F_n n ω) p` under uniform
CDF convergence to `F`. -/
theorem upperLayerInt_sub_setIntegral_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsUpperMomentCdf 1 (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (h_unif : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_n n ω) F})
      atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ (upperLayerInt (F_n n ω) p - upperLayerInt F p) -
        ∫ x in Set.Ioi (genInvCdf F p), (F x - F_n n ω x)) atTop (fun _ ↦ 0) := by
  have hfn_c := hFn.mono fun _ h ↦ h.mono fun _ hG ↦ hG.isCdf
  have hrem := tendstoInMeasure_sub_zero_neg_cb
    (tendstoInMeasure_quantileRem hF.isCdf hfn_c hp h_unif)
  have hdiff : TendstoInMeasure P
      (fun n ω ↦ ((upperLayerInt (F_n n ω) p - upperLayerInt F p) -
        ∫ x in Set.Ioi (genInvCdf F p), (F x - F_n n ω x)) - (-quantileRem p F (F_n n ω)))
      atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_eventually_ae_zero_cb (hFn.mono fun n hn ↦ hn.mono fun ω hG ↦ by
      rw [hF.upperLayerInt_sub_eq hG hp]; ring)
  exact (tendstoInMeasure_iff_of_sub_tendstoInMeasure_cb hdiff).mpr hrem

/-- Consistency equivalence (`TendstoInMeasure`) between `upperLayerInt (F_n n ω) p` and the
upper survival integral `∫ x in Set.Ioi (genInvCdf F p), (1 - F_n n ω x)`. -/
theorem tendstoInMeasure_upperLayerInt_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsUpperMomentCdf 1 (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (h_unif : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_n n ω) F})
      atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ upperLayerInt (F_n n ω) p) atTop (fun _ ↦ upperLayerInt F p) ↔
      TendstoInMeasure P (fun n ω ↦ ∫ x in Set.Ioi (genInvCdf F p), (1 - F_n n ω x)) atTop
        (fun _ ↦ ∫ x in Set.Ioi (genInvCdf F p), (1 - F x)) := by
  have hcongr : TendstoInMeasure P
      (fun n ω ↦ ((upperLayerInt (F_n n ω) p - upperLayerInt F p) -
        ∫ x in Set.Ioi (genInvCdf F p), (F x - F_n n ω x)) -
        ((upperLayerInt (F_n n ω) p - upperLayerInt F p) -
          ((∫ x in Set.Ioi (genInvCdf F p), (1 - F_n n ω x)) -
            ∫ x in Set.Ioi (genInvCdf F p), (1 - F x)))) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_eventually_ae_zero_cb (hFn.mono fun n hn ↦ hn.mono fun ω hG ↦ by
      rw [hF.setIntegral_Ioi_sub_eq_one_sub_sub hG hp]; ring)
  have heq := tendstoInMeasure_iff_of_sub_tendstoInMeasure_cb
    ((tendstoInMeasure_iff_of_sub_tendstoInMeasure_cb hcongr).mp
      (upperLayerInt_sub_setIntegral_tendstoInMeasure hF hFn hp h_unif))
  simp_rw [tendstoInMeasure_iff_tendsto_measureReal_lt, sub_zero] at heq ⊢
  exact heq

/-- Consistency equivalence (`P.real` tail form) between `upperLayerInt (F_n n ω) p` and the
upper survival integral `∫ x in Set.Ioi (genInvCdf F p), (1 - F_n n ω x)`. -/
theorem tendsto_measureReal_upperLayerInt_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsUpperMomentCdf 1 (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (h_unif : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_n n ω) F})
      atTop (𝓝 0)) :
    (∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |upperLayerInt (F_n n ω) p - upperLayerInt F p|})
      atTop (𝓝 0)) ↔
      ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε <
        |(∫ x in Set.Ioi (genInvCdf F p), (1 - F_n n ω x)) -
          ∫ x in Set.Ioi (genInvCdf F p), (1 - F x)|}) atTop (𝓝 0) := by
  simpa only [tendstoInMeasure_iff_tendsto_measureReal_lt] using
    tendstoInMeasure_upperLayerInt_iff hF hFn hp h_unif

/-- Linearized asymptotic expansion in probability for `lowerLayerInt (F_n n ω) p` under uniform
CDF convergence to `F`. -/
theorem lowerLayerInt_sub_setIntegral_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsLowerMomentCdf 1 (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (h_unif : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_n n ω) F})
      atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ (lowerLayerInt (F_n n ω) p - lowerLayerInt F p) -
        ∫ x in Set.Iic (genInvCdf F p), (F x - F_n n ω x)) atTop (fun _ ↦ 0) := by
  have hfn_c := hFn.mono fun _ h ↦ h.mono fun _ hG ↦ hG.isCdf
  have hrem := tendstoInMeasure_quantileRem hF.isCdf hfn_c hp h_unif
  have hdiff : TendstoInMeasure P
      (fun n ω ↦ ((lowerLayerInt (F_n n ω) p - lowerLayerInt F p) -
        ∫ x in Set.Iic (genInvCdf F p), (F x - F_n n ω x)) - quantileRem p F (F_n n ω))
      atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_eventually_ae_zero_cb (hFn.mono fun n hn ↦ hn.mono fun ω hG ↦ by
      rw [hF.lowerLayerInt_sub_eq hG hp]; ring)
  exact (tendstoInMeasure_iff_of_sub_tendstoInMeasure_cb hdiff).mpr hrem

/-- Consistency equivalence (`TendstoInMeasure`) between `lowerLayerInt (F_n n ω) p` and the
lower cumulative integral `∫ x in Set.Iic (genInvCdf F p), F_n n ω x`. -/
theorem tendstoInMeasure_lowerLayerInt_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsLowerMomentCdf 1 (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (h_unif : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_n n ω) F})
      atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ lowerLayerInt (F_n n ω) p) atTop (fun _ ↦ lowerLayerInt F p) ↔
      TendstoInMeasure P (fun n ω ↦ ∫ x in Set.Iic (genInvCdf F p), F_n n ω x) atTop
        (fun _ ↦ ∫ x in Set.Iic (genInvCdf F p), F x) := by
  have hcongr : TendstoInMeasure P
      (fun n ω ↦ ((lowerLayerInt (F_n n ω) p - lowerLayerInt F p) -
        ∫ x in Set.Iic (genInvCdf F p), (F x - F_n n ω x)) -
        ((lowerLayerInt (F_n n ω) p - lowerLayerInt F p) -
          ((∫ x in Set.Iic (genInvCdf F p), F x) -
            ∫ x in Set.Iic (genInvCdf F p), F_n n ω x))) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_eventually_ae_zero_cb (hFn.mono fun n hn ↦ hn.mono fun ω hG ↦ by
      rw [hF.setIntegral_Iic_sub_eq hG hp]; ring)
  have heq := tendstoInMeasure_iff_of_sub_tendstoInMeasure_cb
    ((tendstoInMeasure_iff_of_sub_tendstoInMeasure_cb hcongr).mp
      (lowerLayerInt_sub_setIntegral_tendstoInMeasure hF hFn hp h_unif))
  simp_rw [tendstoInMeasure_iff_tendsto_measureReal_lt, sub_zero, abs_sub_comm] at heq ⊢
  exact heq

/-- Consistency equivalence (`P.real` tail form) between `lowerLayerInt (F_n n ω) p` and the
lower cumulative integral `∫ x in Set.Iic (genInvCdf F p), F_n n ω x`. -/
theorem tendsto_measureReal_lowerLayerInt_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsLowerMomentCdf 1 (F_n n ω))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (h_unif : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_n n ω) F})
      atTop (𝓝 0)) :
    (∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |lowerLayerInt (F_n n ω) p - lowerLayerInt F p|})
      atTop (𝓝 0)) ↔
      ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |(∫ x in Set.Iic (genInvCdf F p), F_n n ω x) -
        ∫ x in Set.Iic (genInvCdf F p), F x|}) atTop (𝓝 0) := by
  simpa only [tendstoInMeasure_iff_tendsto_measureReal_lt] using
    tendstoInMeasure_lowerLayerInt_iff hF hFn hp h_unif

/-- Linearized asymptotic expansion in probability for `middleLayerInt (F_n n ω) p₁ p₂` under
uniform CDF convergence to `F`. -/
theorem middleLayerInt_sub_intervalIntegral_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsCdf F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsCdf (F_n n ω))
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (h_unif : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_n n ω) F})
      atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ (middleLayerInt (F_n n ω) p₁ p₂ - middleLayerInt F p₁ p₂) -
        ∫ x in genInvCdf F p₁..genInvCdf F p₂, (F x - F_n n ω x)) atTop (fun _ ↦ 0) := by
  have hrem := tendstoInMeasure_sub_zero_add_cb
    (tendstoInMeasure_quantileRem hF hFn ⟨hp₁.trans hp₁₂, hp₂⟩ h_unif)
    (tendstoInMeasure_sub_zero_neg_cb
      (tendstoInMeasure_quantileRem hF hFn ⟨hp₁, hp₁₂.trans hp₂⟩ h_unif))
  have hdiff : TendstoInMeasure P
      (fun n ω ↦ ((middleLayerInt (F_n n ω) p₁ p₂ - middleLayerInt F p₁ p₂) -
        ∫ x in genInvCdf F p₁..genInvCdf F p₂, (F x - F_n n ω x)) -
        (quantileRem p₂ F (F_n n ω) + -quantileRem p₁ F (F_n n ω))) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_eventually_ae_zero_cb (hFn.mono fun n hn ↦ hn.mono fun ω hG ↦ by
      rw [middleLayerInt_sub_eq hF hG hp₁ hp₁₂ hp₂]; ring)
  exact (tendstoInMeasure_iff_of_sub_tendstoInMeasure_cb hdiff).mpr hrem

/-- Consistency equivalence (`TendstoInMeasure`) between `middleLayerInt (F_n n ω) p₁ p₂` and
the middle interval integral `∫ x in genInvCdf F p₁..genInvCdf F p₂, F_n n ω x`. -/
theorem tendstoInMeasure_middleLayerInt_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsCdf F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsCdf (F_n n ω))
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (h_unif : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_n n ω) F})
      atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ middleLayerInt (F_n n ω) p₁ p₂) atTop
        (fun _ ↦ middleLayerInt F p₁ p₂) ↔
      TendstoInMeasure P (fun n ω ↦ ∫ x in genInvCdf F p₁..genInvCdf F p₂, F_n n ω x) atTop
        (fun _ ↦ ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x) := by
  have hcongr : TendstoInMeasure P
      (fun n ω ↦ ((middleLayerInt (F_n n ω) p₁ p₂ - middleLayerInt F p₁ p₂) -
        ∫ x in genInvCdf F p₁..genInvCdf F p₂, (F x - F_n n ω x)) -
        ((middleLayerInt (F_n n ω) p₁ p₂ - middleLayerInt F p₁ p₂) -
          ((∫ x in genInvCdf F p₁..genInvCdf F p₂, F x) -
            ∫ x in genInvCdf F p₁..genInvCdf F p₂, F_n n ω x))) atTop (fun _ ↦ 0) :=
    tendstoInMeasure_of_eventually_ae_zero_cb (hFn.mono fun n hn ↦ hn.mono fun ω hG ↦ by
      rw [intervalIntegral.integral_sub (intervalIntegrable_cdf_cb hF _ _)
        (intervalIntegrable_cdf_cb hG _ _)]; ring)
  have heq := tendstoInMeasure_iff_of_sub_tendstoInMeasure_cb
    ((tendstoInMeasure_iff_of_sub_tendstoInMeasure_cb hcongr).mp
      (middleLayerInt_sub_intervalIntegral_tendstoInMeasure hF hFn hp₁ hp₁₂ hp₂ h_unif))
  simp_rw [tendstoInMeasure_iff_tendsto_measureReal_lt, sub_zero, abs_sub_comm] at heq ⊢
  exact heq

/-- Consistency equivalence (`P.real` tail form) between `middleLayerInt (F_n n ω) p₁ p₂` and
the middle interval integral `∫ x in genInvCdf F p₁..genInvCdf F p₂, F_n n ω x`. -/
theorem tendsto_measureReal_middleLayerInt_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : ℝ → ℝ} (hF : IsCdf F)
    {F_n : ℕ → Ω → ℝ → ℝ} (hFn : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, IsCdf (F_n n ω))
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (h_unif : ∀ δ > 0, Tendsto (fun n ↦ P.real {ω | δ < kolmogorovCdfDist (F_n n ω) F})
      atTop (𝓝 0)) :
    (∀ ε > 0, Tendsto (fun n ↦
        P.real {ω | ε < |middleLayerInt (F_n n ω) p₁ p₂ - middleLayerInt F p₁ p₂|}) atTop (𝓝 0)) ↔
      ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε <
        |(∫ x in genInvCdf F p₁..genInvCdf F p₂, F_n n ω x) -
          ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x|}) atTop (𝓝 0) := by
  simpa only [tendstoInMeasure_iff_tendsto_measureReal_lt] using
    tendstoInMeasure_middleLayerInt_iff hF hFn hp₁ hp₁₂ hp₂ h_unif

end ConsistencyCorollaries

/-! ### Bias formulas and sign bounds for unbiased estimators -/

section BiasCorollaries

/-- Bias `(∫ ω, upperLayerInt (G ω) p ∂P) - upperLayerInt F p` of a random upper-layer
integrated quantile estimator. -/
noncomputable def upperLayerBias {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → ℝ) (G : Ω → ℝ → ℝ) (p : ℝ) : ℝ :=
  (∫ ω, upperLayerInt (G ω) p ∂P) - upperLayerInt F p

theorem upperLayerBias_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → ℝ) (G : Ω → ℝ → ℝ) :
    upperLayerBias P F G = fun p ↦ (∫ ω, upperLayerInt (G ω) p ∂P) - upperLayerInt F p := (rfl)

@[simp, grind =]
theorem upperLayerBias_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → ℝ) (G : Ω → ℝ → ℝ) (p : ℝ) :
    upperLayerBias P F G p = (∫ ω, upperLayerInt (G ω) p ∂P) - upperLayerInt F p := (rfl)

/-- Bias `(∫ ω, lowerLayerInt (G ω) p ∂P) - lowerLayerInt F p` of a random lower-layer
integrated quantile estimator. -/
noncomputable def lowerLayerBias {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → ℝ) (G : Ω → ℝ → ℝ) (p : ℝ) : ℝ :=
  (∫ ω, lowerLayerInt (G ω) p ∂P) - lowerLayerInt F p

theorem lowerLayerBias_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → ℝ) (G : Ω → ℝ → ℝ) :
    lowerLayerBias P F G = fun p ↦ (∫ ω, lowerLayerInt (G ω) p ∂P) - lowerLayerInt F p := (rfl)

@[simp, grind =]
theorem lowerLayerBias_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → ℝ) (G : Ω → ℝ → ℝ) (p : ℝ) :
    lowerLayerBias P F G p = (∫ ω, lowerLayerInt (G ω) p ∂P) - lowerLayerInt F p := (rfl)

/-- Bias `(∫ ω, middleLayerInt (G ω) p₁ p₂ ∂P) - middleLayerInt F p₁ p₂` of a random middle-layer
integrated quantile estimator. -/
noncomputable def middleLayerBias {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → ℝ) (G : Ω → ℝ → ℝ) (p₁ p₂ : ℝ) : ℝ :=
  (∫ ω, middleLayerInt (G ω) p₁ p₂ ∂P) - middleLayerInt F p₁ p₂

theorem middleLayerBias_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → ℝ) (G : Ω → ℝ → ℝ) :
    middleLayerBias P F G = fun p₁ p₂ ↦
      (∫ ω, middleLayerInt (G ω) p₁ p₂ ∂P) - middleLayerInt F p₁ p₂ := (rfl)

@[simp, grind =]
theorem middleLayerBias_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℝ → ℝ) (G : Ω → ℝ → ℝ) (p₁ p₂ : ℝ) :
    middleLayerBias P F G p₁ p₂ =
      (∫ ω, middleLayerInt (G ω) p₁ p₂ ∂P) - middleLayerInt F p₁ p₂ := (rfl)

/-- Deterministic specialization of `upperLayerBias` for a constant estimator `fun _ ↦ G₀`. -/
theorem upperLayerBias_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F G₀ : ℝ → ℝ) (p : ℝ) :
    upperLayerBias P F (fun _ ↦ G₀) p = upperLayerInt G₀ p - upperLayerInt F p := by
  rw [upperLayerBias_apply, integral_const, probReal_univ, one_smul]

/-- Deterministic branch `upperLayerBias P F (fun _ ↦ G₀) p = -quantileRem p F G₀` when the
deterministic survival integral matches that of `F` on `Set.Ioi (genInvCdf F p)`. -/
theorem upperLayerBias_const_eq_neg_quantileRem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F G₀ : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    (hG₀ : IsUpperMomentCdf 1 G₀) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (h_unbiased : ∫ x in Set.Ioi (genInvCdf F p), (1 - G₀ x) =
      ∫ x in Set.Ioi (genInvCdf F p), (1 - F x)) :
    upperLayerBias P F (fun _ ↦ G₀) p = -quantileRem p F G₀ := by
  rw [upperLayerBias_const, hF.upperLayerInt_sub_eq hG₀ hp,
    hF.setIntegral_Ioi_sub_eq_one_sub_sub hG₀ hp, h_unbiased, sub_self, zero_sub]

/-- Deterministic specialization of `lowerLayerBias` for a constant estimator `fun _ ↦ G₀`. -/
theorem lowerLayerBias_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F G₀ : ℝ → ℝ) (p : ℝ) :
    lowerLayerBias P F (fun _ ↦ G₀) p = lowerLayerInt G₀ p - lowerLayerInt F p := by
  rw [lowerLayerBias_apply, integral_const, probReal_univ, one_smul]

/-- Deterministic specialization of `middleLayerBias` for a constant estimator `fun _ ↦ G₀`. -/
theorem middleLayerBias_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (F G₀ : ℝ → ℝ) (p₁ p₂ : ℝ) :
    middleLayerBias P F (fun _ ↦ G₀) p₁ p₂ = middleLayerInt G₀ p₁ p₂ - middleLayerInt F p₁ p₂ := by
  rw [middleLayerBias_apply, integral_const, probReal_univ, one_smul]

/-- Integrability of `ω ↦ quantileRem p F (G ω)` when `genInvCdf (G ω) p` is `P`-integrable. -/
theorem integrable_quantileRem_of_integrable_genInvCdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsCdf F)
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsCdf (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hG_q_int : Integrable (fun ω ↦ genInvCdf (G ω) p) P) :
    Integrable (fun ω ↦ quantileRem p F (G ω)) P := by
  refine ((hG_q_int.sub (integrable_const (genInvCdf F p))).norm).mono'
    (aemeasurable_quantileRem_of_ae hG hG_meas F hp).aestronglyMeasurable
    (hG.mono fun ω hGc ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (quantileRem_nonneg hGc hp)]
  have hkol : kolmogorovCdfDist (G ω) F ≤ 1 := by
    rw [kolmogorovCdfDist_le_iff (bddAbove_range_abs_sub_of_Icc hGc.mem_Icc hF.mem_Icc)]
    intro x; rw [abs_le]
    exact ⟨by linarith [hGc.nonneg x, hF.le_one x], by linarith [hGc.le_one x, hF.nonneg x]⟩
  exact (quantileRem_le_mul_kolmogorovCdfDist hF hGc hp).trans
    (mul_le_of_le_one_right (abs_nonneg _) hkol)

private lemma fubini_nonneg_cdf_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set ℝ} {φ : Ω → ℝ → ℝ}
    (hφ_rc : ∀ᵐ ω ∂P, ∀ x, ContinuousWithinAt (φ ω) (Set.Ici x) x)
    (hφ_nn : ∀ᵐ ω ∂P, ∀ x, 0 ≤ φ ω x)
    (hφ_le : ∀ᵐ ω ∂P, ∀ x, φ ω x ≤ 1)
    (hφ_meas_row : ∀ x : ℝ, Measurable (fun ω ↦ φ ω x))
    {ψ : ℝ → ℝ} (hψ_int : IntegrableOn ψ s) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hψ_eq : ∀ x : ℝ, ∫ ω, φ ω x ∂P = ψ x) :
    Integrable (fun ω ↦ ∫ x in s, φ ω x) P ∧
      ∫ ω, (∫ x in s, φ ω x) ∂P = ∫ x in s, ψ x := by
  classical
  set ν := volume.restrict s
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hφ_rc)
  let φ' : Ω → ℝ → ℝ := fun ω x ↦ if ω ∈ Nᶜ then φ ω x else 0
  have hφ'_meas : Measurable (Function.uncurry φ') := measurable_uncurry_of_rightContinuous
    (fun ω x ↦ by
      by_cases hω : ω ∈ N
      · have hrow : φ' ω = 0 := by ext y; simp [φ', hω]
        rw [hrow]; exact continuousWithinAt_const
      · have hrow : φ' ω = φ ω := by ext y; simp [φ', hω]
        have hrc : ∀ y, ContinuousWithinAt (φ ω) (Set.Ici y) y :=
          not_not.mp fun hnot ↦ hω (hN_sub hnot)
        rw [hrow]; exact hrc x)
    (fun x ↦ Measurable.ite hN_meas.compl (hφ_meas_row x) measurable_const)
  have hφ_ae : AEMeasurable (Function.uncurry φ) (P.prod ν) := by
    refine ⟨Function.uncurry φ', hφ'_meas, ?_⟩
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (t := N ×ˢ Set.univ)
      (fun ⟨ω, x⟩ hne ↦ ⟨by_contra fun hω ↦ hne (by simp [Function.uncurry, φ', hω]),
        Set.mem_univ x⟩)
      (by rw [Measure.prod_prod, hN_null, zero_mul])
  have h_ae_nn : ∀ᵐ r : Ω × ℝ ∂(P.prod ν), 0 ≤ Function.uncurry φ r := by
    rw [ae_iff]
    exact measure_mono_null (t := {ω | ¬∀ x, 0 ≤ φ ω x} ×ˢ Set.univ)
      (fun ⟨ω, x⟩ hlt ↦ ⟨fun hω ↦ hlt (hω x), Set.mem_univ x⟩)
      (by rw [Measure.prod_prod, ae_iff.mp hφ_nn, zero_mul])
  have h_tonelli : ∫⁻ r, ENNReal.ofReal (Function.uncurry φ r) ∂(P.prod ν) =
      ENNReal.ofReal (∫ x in s, ψ x) := by
    rw [lintegral_prod_symm _ hφ_ae.ennreal_ofReal]
    have hinner (x : ℝ) : ∫⁻ ω, ENNReal.ofReal (φ ω x) ∂P = ENNReal.ofReal (ψ x) := by
      have hint_x : Integrable (fun ω ↦ φ ω x) P :=
        Integrable.of_bound (hφ_meas_row x).aestronglyMeasurable 1
          (hφ_nn.mp (hφ_le.mono fun ω hle hnn ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]; exact hle x))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x (hφ_nn.mono fun ω hω ↦ hω x), hψ_eq x]
    simp_rw [Function.uncurry_apply_pair, hinner]
    exact (ofReal_integral_eq_lintegral_ofReal hψ_int (Eventually.of_forall hψ_nn)).symm
  have h_prod_int : Integrable (Function.uncurry φ) (P.prod ν) :=
    ⟨hφ_ae.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h_ae_nn).mpr
      (h_tonelli ▸ ENNReal.ofReal_lt_top)⟩
  exact ⟨h_prod_int.integral_prod_left,
    (integral_integral_swap h_prod_int).trans (by simp_rw [hψ_eq])⟩

/-- Integrability and expectation of `ω ↦ ∫ x in Set.Ioi (genInvCdf F p), (1 - G ω x)` for an
unbiased random CDF `G`. -/
theorem integrable_setIntegral_one_sub_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsUpperMomentCdf 1 (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    (hG_unbiased : ∀ x : ℝ, ∫ ω, G ω x ∂P = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Integrable (fun ω ↦ ∫ x in Set.Ioi (genInvCdf F p), (1 - G ω x)) P ∧
      ∫ ω, (∫ x in Set.Ioi (genInvCdf F p), (1 - G ω x)) ∂P =
        ∫ x in Set.Ioi (genInvCdf F p), (1 - F x) := by
  refine fubini_nonneg_cdf_tail (φ := fun ω x ↦ 1 - G ω x)
    (hG.mono fun _ h x ↦ continuousWithinAt_const.sub (h.isCdf.continuousWithinAt_Ici x))
    (hG.mono fun _ h x ↦ sub_nonneg.mpr (h.isCdf.le_one x))
    (hG.mono fun _ h x ↦ by linarith [h.isCdf.nonneg x])
    (fun x ↦ measurable_const.sub (hG_meas x))
    (hF.integrableOn_one_sub_Ioi hp) (fun x ↦ sub_nonneg.mpr (hF.isCdf.le_one x)) fun x ↦ ?_
  have hint_x : Integrable (fun ω ↦ G ω x) P :=
    Integrable.of_bound (hG_meas x).aestronglyMeasurable 1 (hG.mono fun _ h ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h.isCdf.nonneg x)]; exact h.isCdf.le_one x)
  rw [integral_sub (integrable_const (1 : ℝ)) hint_x, integral_const, probReal_univ, one_smul,
    hG_unbiased x]

/-- Integrability of `ω ↦ upperLayerInt (G ω) p` for an unbiased random CDF `G`. -/
theorem integrable_upperLayerInt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsUpperMomentCdf 1 (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    (hG_unbiased : ∀ x : ℝ, ∫ ω, G ω x ∂P = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hG_q_int : Integrable (fun ω ↦ genInvCdf (G ω) p) P) :
    Integrable (fun ω ↦ upperLayerInt (G ω) p) P := by
  have htail := (integrable_setIntegral_one_sub_Ioi hF hG hG_meas hG_unbiased hp).1
  have hrem := integrable_quantileRem_of_integrable_genInvCdf hF.isCdf
    (hG.mono fun _ h ↦ h.isCdf) hG_meas hp hG_q_int
  let c₁ : ℝ := upperLayerInt F p
  let c₂ : ℝ := ∫ x in Set.Ioi (genInvCdf F p), (1 - F x)
  have hlin : Integrable (fun ω ↦
      c₁ + ((∫ x in Set.Ioi (genInvCdf F p), (1 - G ω x)) - c₂) - quantileRem p F (G ω)) P :=
    ((integrable_const c₁).add (htail.sub (integrable_const c₂))).sub hrem
  refine hlin.congr (hG.mono fun ω hGc ↦ ?_)
  have hid := hF.upperLayerInt_sub_eq hGc hp
  rw [hF.setIntegral_Ioi_sub_eq_one_sub_sub hGc hp] at hid
  dsimp only [c₁, c₂]; linarith

/-- Remainder identity `upperLayerBias P F G p = -∫ ω, quantileRem p F (G ω) ∂P` for an unbiased
random CDF `G`. -/
theorem upperLayerBias_eq_neg_integral_quantileRem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsUpperMomentCdf 1 (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    (hG_unbiased : ∀ x : ℝ, ∫ ω, G ω x ∂P = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hG_q_int : Integrable (fun ω ↦ genInvCdf (G ω) p) P) :
    upperLayerBias P F G p = -∫ ω, quantileRem p F (G ω) ∂P := by
  obtain ⟨htail_int, htail_exp⟩ := integrable_setIntegral_one_sub_Ioi hF hG hG_meas hG_unbiased hp
  have hrem_int := integrable_quantileRem_of_integrable_genInvCdf hF.isCdf
    (hG.mono fun _ h ↦ h.isCdf) hG_meas hp hG_q_int
  let c₁ : ℝ := upperLayerInt F p
  let c₂ : ℝ := ∫ x in Set.Ioi (genInvCdf F p), (1 - F x)
  have hd_int : Integrable (fun ω ↦ (∫ x in Set.Ioi (genInvCdf F p), (1 - G ω x)) - c₂) P :=
    htail_int.sub (integrable_const c₂)
  have hs_int :
      Integrable (fun ω ↦ c₁ + ((∫ x in Set.Ioi (genInvCdf F p), (1 - G ω x)) - c₂)) P :=
    (integrable_const c₁).add hd_int
  have hae : (fun ω ↦ upperLayerInt (G ω) p) =ᵐ[P] fun ω ↦
      c₁ + ((∫ x in Set.Ioi (genInvCdf F p), (1 - G ω x)) - c₂) - quantileRem p F (G ω) :=
    hG.mono fun ω hGc ↦ by
      have hid := hF.upperLayerInt_sub_eq hGc hp
      rw [hF.setIntegral_Ioi_sub_eq_one_sub_sub hGc hp] at hid
      dsimp only [c₁, c₂]; linarith
  rw [upperLayerBias_apply, integral_congr_ae hae, integral_sub hs_int hrem_int,
    integral_add (integrable_const c₁) hd_int, integral_sub htail_int (integrable_const c₂),
    integral_const, integral_const, probReal_univ, one_smul, one_smul, htail_exp]
  dsimp only [c₁, c₂]; ring

/-- Non-positivity `upperLayerBias P F G p ≤ 0` for an unbiased random CDF `G`. -/
theorem upperLayerBias_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsUpperMomentCdf 1 F)
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsUpperMomentCdf 1 (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    (hG_unbiased : ∀ x : ℝ, ∫ ω, G ω x ∂P = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hG_q_int : Integrable (fun ω ↦ genInvCdf (G ω) p) P) :
    upperLayerBias P F G p ≤ 0 := by
  rw [upperLayerBias_eq_neg_integral_quantileRem hF hG hG_meas hG_unbiased hp hG_q_int]
  exact neg_nonpos.mpr (integral_nonneg_of_ae (hG.mono fun _ h ↦ quantileRem_nonneg h.isCdf hp))

/-- Integrability and expectation of `ω ↦ ∫ x in Set.Iic (genInvCdf F p), G ω x` for an unbiased
random CDF `G`. -/
theorem integrable_setIntegral_Iic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsLowerMomentCdf 1 (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    (hG_unbiased : ∀ x : ℝ, ∫ ω, G ω x ∂P = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Integrable (fun ω ↦ ∫ x in Set.Iic (genInvCdf F p), G ω x) P ∧
      ∫ ω, (∫ x in Set.Iic (genInvCdf F p), G ω x) ∂P =
        ∫ x in Set.Iic (genInvCdf F p), F x :=
  fubini_nonneg_cdf_tail (hG.mono fun _ h ↦ h.isCdf.continuousWithinAt_Ici)
    (hG.mono fun _ h x ↦ h.isCdf.nonneg x) (hG.mono fun _ h x ↦ h.isCdf.le_one x)
    hG_meas (hF.integrableOn_Iic hp) (fun x ↦ hF.isCdf.nonneg x) hG_unbiased

/-- Integrability of `ω ↦ lowerLayerInt (G ω) p` for an unbiased random CDF `G`. -/
theorem integrable_lowerLayerInt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsLowerMomentCdf 1 (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    (hG_unbiased : ∀ x : ℝ, ∫ ω, G ω x ∂P = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hG_q_int : Integrable (fun ω ↦ genInvCdf (G ω) p) P) :
    Integrable (fun ω ↦ lowerLayerInt (G ω) p) P := by
  have htail := (integrable_setIntegral_Iic hF hG hG_meas hG_unbiased hp).1
  have hrem := integrable_quantileRem_of_integrable_genInvCdf hF.isCdf
    (hG.mono fun _ h ↦ h.isCdf) hG_meas hp hG_q_int
  let c₁ : ℝ := lowerLayerInt F p
  let c₂ : ℝ := ∫ x in Set.Iic (genInvCdf F p), F x
  have hlin : Integrable (fun ω ↦
      c₁ + (c₂ - ∫ x in Set.Iic (genInvCdf F p), G ω x) + quantileRem p F (G ω)) P :=
    ((integrable_const c₁).add ((integrable_const c₂).sub htail)).add hrem
  refine hlin.congr (hG.mono fun ω hGc ↦ ?_)
  have hid := hF.lowerLayerInt_sub_eq hGc hp
  rw [hF.setIntegral_Iic_sub_eq hGc hp] at hid
  dsimp only [c₁, c₂]; linarith

/-- Remainder identity `lowerLayerBias P F G p = ∫ ω, quantileRem p F (G ω) ∂P` for an unbiased
random CDF `G`. -/
theorem lowerLayerBias_eq_integral_quantileRem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsLowerMomentCdf 1 (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    (hG_unbiased : ∀ x : ℝ, ∫ ω, G ω x ∂P = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hG_q_int : Integrable (fun ω ↦ genInvCdf (G ω) p) P) :
    lowerLayerBias P F G p = ∫ ω, quantileRem p F (G ω) ∂P := by
  obtain ⟨htail_int, htail_exp⟩ := integrable_setIntegral_Iic hF hG hG_meas hG_unbiased hp
  have hrem_int := integrable_quantileRem_of_integrable_genInvCdf hF.isCdf
    (hG.mono fun _ h ↦ h.isCdf) hG_meas hp hG_q_int
  let c₁ : ℝ := lowerLayerInt F p
  let c₂ : ℝ := ∫ x in Set.Iic (genInvCdf F p), F x
  have hd_int : Integrable (fun ω ↦ c₂ - ∫ x in Set.Iic (genInvCdf F p), G ω x) P :=
    (integrable_const c₂).sub htail_int
  have hs_int :
      Integrable (fun ω ↦ c₁ + (c₂ - ∫ x in Set.Iic (genInvCdf F p), G ω x)) P :=
    (integrable_const c₁).add hd_int
  have hae : (fun ω ↦ lowerLayerInt (G ω) p) =ᵐ[P] fun ω ↦
      c₁ + (c₂ - ∫ x in Set.Iic (genInvCdf F p), G ω x) + quantileRem p F (G ω) :=
    hG.mono fun ω hGc ↦ by
      have hid := hF.lowerLayerInt_sub_eq hGc hp
      rw [hF.setIntegral_Iic_sub_eq hGc hp] at hid
      dsimp only [c₁, c₂]; linarith
  rw [lowerLayerBias_apply, integral_congr_ae hae, integral_add hs_int hrem_int,
    integral_add (integrable_const c₁) hd_int, integral_sub (integrable_const c₂) htail_int,
    integral_const, integral_const, probReal_univ, one_smul, one_smul, htail_exp]
  dsimp only [c₁, c₂]; ring

/-- Non-negativity `0 ≤ lowerLayerBias P F G p` for an unbiased random CDF `G`. -/
theorem lowerLayerBias_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsLowerMomentCdf 1 F)
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsLowerMomentCdf 1 (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    (hG_unbiased : ∀ x : ℝ, ∫ ω, G ω x ∂P = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hG_q_int : Integrable (fun ω ↦ genInvCdf (G ω) p) P) :
    0 ≤ lowerLayerBias P F G p := by
  rw [lowerLayerBias_eq_integral_quantileRem hF hG hG_meas hG_unbiased hp hG_q_int]
  exact integral_nonneg_of_ae (hG.mono fun _ h ↦ quantileRem_nonneg h.isCdf hp)

/-- Automatic `P`-integrability of `ω ↦ genInvCdf (G ω) p` when `F` and almost every `G ω`
belong to the two-sided first-moment class `IsMomentCdf 1` and `G` is an unbiased estimator of
`F`. -/
theorem integrable_genInvCdf_of_isMomentCdf_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsMomentCdf 1 F)
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsMomentCdf 1 (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    (hG_unbiased : ∀ x : ℝ, ∫ ω, G ω x ∂P = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Integrable (fun ω ↦ genInvCdf (G ω) p) P := by
  let q : ℝ := genInvCdf F p
  have hup := (integrable_setIntegral_one_sub_Ioi hF.upper (hG.mono fun _ h ↦ h.upper)
    hG_meas hG_unbiased hp).1
  have hlo := (integrable_setIntegral_Iic hF.lower (hG.mono fun _ h ↦ h.lower)
    hG_meas hG_unbiased hp).1
  have hmaj : Integrable (fun ω ↦
      (1 - p)⁻¹ * (∫ x in Set.Ioi q, (1 - G ω x)) + p⁻¹ * ∫ x in Set.Iic q, G ω x) P :=
    (hup.const_mul (1 - p)⁻¹).add (hlo.const_mul p⁻¹)
  have hdiff_int : Integrable (fun ω ↦ genInvCdf (G ω) p - q) P := by
    refine hmaj.mono'
      ((aemeasurable_genInvCdf_of_ae (hG.mono fun _ h ↦ h.isCdf) hG_meas
        hp).sub_const q).aestronglyMeasurable
      (hG.mono fun ω hGm ↦ ?_)
    have hGc := hGm.isCdf
    have hup_nn : 0 ≤ (1 - p)⁻¹ * ∫ x in Set.Ioi q, (1 - G ω x) :=
      mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hp.2.le))
        (integral_nonneg fun x ↦ sub_nonneg.mpr (hGc.le_one x))
    have hlo_nn : 0 ≤ p⁻¹ * ∫ x in Set.Iic q, G ω x :=
      mul_nonneg (inv_nonneg.mpr hp.1.le) (integral_nonneg fun x ↦ hGc.nonneg x)
    rw [Real.norm_eq_abs]
    rcases le_or_gt q (genInvCdf (G ω) p) with hle | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have hint_one_sub : IntegrableOn (fun x ↦ 1 - G ω x) (Set.Ioi q) :=
        ((hF.upper.integrableOn_one_sub_Ioi hp).add
          (hF.upper.integrableOn_sub_Ioi hGm.upper hp)).congr_fun
          (fun x _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
      have hs_int_const : IntegrableOn (fun _ : ℝ ↦ 1 - p) (Set.Ioo q (genInvCdf (G ω) p)) :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      have hstep1 : (genInvCdf (G ω) p - q) * (1 - p) ≤
          ∫ x in Set.Ioo q (genInvCdf (G ω) p), (1 - G ω x) := by
        have hc : ∫ _ in Set.Ioo q (genInvCdf (G ω) p), (1 - p) =
            (genInvCdf (G ω) p - q) * (1 - p) := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hle), smul_eq_mul]
        rw [← hc]
        exact setIntegral_mono_on hs_int_const
          (hint_one_sub.mono_set fun _ hx ↦ hx.1) measurableSet_Ioo fun x hx ↦
          sub_le_sub_left ((hGc.lt_genInvCdf_iff hp.1 hp.2).mp hx.2).le 1
      have hstep2 : ∫ x in Set.Ioo q (genInvCdf (G ω) p), (1 - G ω x) ≤
          ∫ x in Set.Ioi q, (1 - G ω x) :=
        setIntegral_mono_set hint_one_sub
          (Eventually.of_forall fun x ↦ sub_nonneg.mpr (hGc.le_one x))
          (Eventually.of_forall fun _ hx ↦ hx.1)
      have hdiv : genInvCdf (G ω) p - q ≤ (1 - p)⁻¹ * ∫ x in Set.Ioi q, (1 - G ω x) := by
        have hpos : 0 < 1 - p := sub_pos.mpr hp.2
        rw [inv_mul_eq_div, le_div_iff₀ hpos]
        exact hstep1.trans hstep2
      linarith
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      have hint_G : IntegrableOn (G ω) (Set.Iic q) :=
        ((hF.lower.integrableOn_Iic hp).sub
          (hF.lower.integrableOn_sub_Iic hGm.lower hp)).congr_fun
          (fun x _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Iic
      have hs_int_const : IntegrableOn (fun _ : ℝ ↦ p) (Set.Ioo (genInvCdf (G ω) p) q) :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      have hstep1 : (q - genInvCdf (G ω) p) * p ≤
          ∫ x in Set.Ioo (genInvCdf (G ω) p) q, G ω x := by
        have hc : ∫ _ in Set.Ioo (genInvCdf (G ω) p) q, p =
            (q - genInvCdf (G ω) p) * p := by
          rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le), smul_eq_mul]
        rw [← hc]
        exact setIntegral_mono_on hs_int_const
          (hint_G.mono_set fun _ hx ↦ hx.2.le) measurableSet_Ioo fun x hx ↦
          (hGc.genInvCdf_le_iff hp.1 hp.2).mp hx.1.le
      have hstep2 : ∫ x in Set.Ioo (genInvCdf (G ω) p) q, G ω x ≤
          ∫ x in Set.Iic q, G ω x :=
        setIntegral_mono_set hint_G
          (Eventually.of_forall fun x ↦ hGc.nonneg x)
          (Eventually.of_forall fun _ hx ↦ hx.2.le)
      have hdiv : q - genInvCdf (G ω) p ≤ p⁻¹ * ∫ x in Set.Iic q, G ω x := by
        rw [inv_mul_eq_div, le_div_iff₀ hp.1]
        exact hstep1.trans hstep2
      linarith
  exact (hdiff_int.add (integrable_const q)).congr (Eventually.of_forall fun ω ↦ sub_add_cancel _ _)

/-- Anti-symmetry `lowerLayerBias P F G p = -upperLayerBias P F G p` for an unbiased random CDF
`G` when `F` and almost every `G ω` belong to `IsMomentCdf 1`. -/
theorem lowerLayerBias_eq_neg_upperLayerBias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsMomentCdf 1 F)
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsMomentCdf 1 (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    (hG_unbiased : ∀ x : ℝ, ∫ ω, G ω x ∂P = F x)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    lowerLayerBias P F G p = -upperLayerBias P F G p := by
  have hG_q_int := integrable_genInvCdf_of_isMomentCdf_one hF hG hG_meas hG_unbiased hp
  rw [lowerLayerBias_eq_integral_quantileRem hF.lower (hG.mono fun _ h ↦ h.lower) hG_meas
      hG_unbiased hp hG_q_int,
    upperLayerBias_eq_neg_integral_quantileRem hF.upper (hG.mono fun _ h ↦ h.upper) hG_meas
      hG_unbiased hp hG_q_int, neg_neg]

/-- Integrability and expectation of `ω ↦ ∫ x in genInvCdf F p₁..genInvCdf F p₂, G ω x` for an
unbiased random CDF `G`. -/
theorem integrable_intervalIntegral_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsCdf F)
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsCdf (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    (hG_unbiased : ∀ x : ℝ, ∫ ω, G ω x ∂P = F x)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) :
    Integrable (fun ω ↦ ∫ x in genInvCdf F p₁..genInvCdf F p₂, G ω x) P ∧
      ∫ ω, (∫ x in genInvCdf F p₁..genInvCdf F p₂, G ω x) ∂P =
        ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x := by
  have hq : genInvCdf F p₁ ≤ genInvCdf F p₂ := hF.genInvCdf_mono hp₁ hp₁₂.le hp₂
  have hF_int : IntegrableOn F (Set.Ioc (genInvCdf F p₁) (genInvCdf F p₂)) :=
    (integrableOn_const (C := (1 : ℝ))
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      hF.monotone.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF.nonneg x)]; exact hF.le_one x)
  simp_rw [intervalIntegral.integral_of_le hq]
  exact fubini_nonneg_cdf_tail (hG.mono fun _ h ↦ h.continuousWithinAt_Ici)
    (hG.mono fun _ h x ↦ h.nonneg x) (hG.mono fun _ h x ↦ h.le_one x)
    hG_meas hF_int (fun x ↦ hF.nonneg x) hG_unbiased

/-- Integrability of `ω ↦ middleLayerInt (G ω) p₁ p₂` for an unbiased random CDF `G`. -/
theorem integrable_middleLayerInt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsCdf F)
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsCdf (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    (hG_unbiased : ∀ x : ℝ, ∫ ω, G ω x ∂P = F x)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (hG_q1_int : Integrable (fun ω ↦ genInvCdf (G ω) p₁) P)
    (hG_q2_int : Integrable (fun ω ↦ genInvCdf (G ω) p₂) P) :
    Integrable (fun ω ↦ middleLayerInt (G ω) p₁ p₂) P := by
  have htail := (integrable_intervalIntegral_cdf hF hG hG_meas hG_unbiased hp₁ hp₁₂ hp₂).1
  have hrem1 := integrable_quantileRem_of_integrable_genInvCdf hF hG hG_meas
    ⟨hp₁, hp₁₂.trans hp₂⟩ hG_q1_int
  have hrem2 := integrable_quantileRem_of_integrable_genInvCdf hF hG hG_meas
    ⟨hp₁.trans hp₁₂, hp₂⟩ hG_q2_int
  let c₁ : ℝ := middleLayerInt F p₁ p₂
  let c₂ : ℝ := ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x
  have hlin : Integrable (fun ω ↦
      c₁ + (c₂ - ∫ x in genInvCdf F p₁..genInvCdf F p₂, G ω x) +
        quantileRem p₂ F (G ω) - quantileRem p₁ F (G ω)) P :=
    (((integrable_const c₁).add ((integrable_const c₂).sub htail)).add hrem2).sub hrem1
  refine hlin.congr (hG.mono fun ω hGc ↦ ?_)
  have hid := middleLayerInt_sub_eq hF hGc hp₁ hp₁₂ hp₂
  rw [intervalIntegral.integral_sub (intervalIntegrable_cdf_cb hF _ _)
    (intervalIntegrable_cdf_cb hGc _ _)] at hid
  dsimp only [c₁, c₂]; linarith

/-- Remainder difference formula for `middleLayerBias` of an unbiased random CDF `G`. -/
theorem middleLayerBias_eq_sub_integral_quantileRem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ → ℝ} (hF : IsCdf F)
    {G : Ω → ℝ → ℝ} (hG : ∀ᵐ ω ∂P, IsCdf (G ω))
    (hG_meas : ∀ x : ℝ, Measurable (fun ω ↦ G ω x))
    (hG_unbiased : ∀ x : ℝ, ∫ ω, G ω x ∂P = F x)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (hG_q1_int : Integrable (fun ω ↦ genInvCdf (G ω) p₁) P)
    (hG_q2_int : Integrable (fun ω ↦ genInvCdf (G ω) p₂) P) :
    middleLayerBias P F G p₁ p₂ =
      (∫ ω, quantileRem p₂ F (G ω) ∂P) - ∫ ω, quantileRem p₁ F (G ω) ∂P := by
  obtain ⟨htail_int, htail_exp⟩ :=
    integrable_intervalIntegral_cdf hF hG hG_meas hG_unbiased hp₁ hp₁₂ hp₂
  have hrem1 := integrable_quantileRem_of_integrable_genInvCdf hF hG hG_meas
    ⟨hp₁, hp₁₂.trans hp₂⟩ hG_q1_int
  have hrem2 := integrable_quantileRem_of_integrable_genInvCdf hF hG hG_meas
    ⟨hp₁.trans hp₁₂, hp₂⟩ hG_q2_int
  let c₁ : ℝ := middleLayerInt F p₁ p₂
  let c₂ : ℝ := ∫ x in genInvCdf F p₁..genInvCdf F p₂, F x
  have hd_int :
      Integrable (fun ω ↦ c₂ - ∫ x in genInvCdf F p₁..genInvCdf F p₂, G ω x) P :=
    (integrable_const c₂).sub htail_int
  have hs_int :
      Integrable (fun ω ↦ c₁ + (c₂ - ∫ x in genInvCdf F p₁..genInvCdf F p₂, G ω x)) P :=
    (integrable_const c₁).add hd_int
  have hs2_int : Integrable (fun ω ↦
      c₁ + (c₂ - ∫ x in genInvCdf F p₁..genInvCdf F p₂, G ω x) +
        quantileRem p₂ F (G ω)) P :=
    hs_int.add hrem2
  have hae : (fun ω ↦ middleLayerInt (G ω) p₁ p₂) =ᵐ[P] fun ω ↦
      c₁ + (c₂ - ∫ x in genInvCdf F p₁..genInvCdf F p₂, G ω x) +
        quantileRem p₂ F (G ω) - quantileRem p₁ F (G ω) :=
    hG.mono fun ω hGc ↦ by
      have hid := middleLayerInt_sub_eq hF hGc hp₁ hp₁₂ hp₂
      rw [intervalIntegral.integral_sub (intervalIntegrable_cdf_cb hF _ _)
        (intervalIntegrable_cdf_cb hGc _ _)] at hid
      dsimp only [c₁, c₂]; linarith
  rw [middleLayerBias_apply, integral_congr_ae hae, integral_sub hs2_int hrem1,
    integral_add hs_int hrem2, integral_add (integrable_const c₁) hd_int,
    integral_sub (integrable_const c₂) htail_int,
    integral_const, integral_const, probReal_univ, one_smul, one_smul, htail_exp]
  dsimp only [c₁, c₂]; ring

end BiasCorollaries

end Papers.arxiv_2501_17722
