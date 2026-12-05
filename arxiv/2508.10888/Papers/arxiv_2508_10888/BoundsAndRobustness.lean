module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mary Chriselda Antony Oliver, Emmanuel
   Hartman, Tom Needham, "Conic Formulations of Transport Metrics for Unbalanced Measure
   Networks and Hypernetworks", arXiv:2508.10888 (v2), https://arxiv.org/abs/2508.10888. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_10888/README.md.
-/

public import Papers.arxiv_2508_10888.MetricProperties
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Upper/Lower Bounds and Robustness Guarantees for Conic Gromov–Wasserstein

Formalizes Sections 4.3 and 4.4 of `CGW_arXiv_revised.tex`
(`arXiv:2508.10888v2`) on arbitrary Polish measure networks under standard Lean axioms:

- **Section 4.3 (Proposition 5, Remark, Proposition 6)**:
  - `cgwDist_le_of_quadraticLowerBound`, `cgwDist_truncCosKernel_le_two_mul_gwDist`,
    `cgwDist_gaussianConeKernel_le_two_sqrt_two_mul_gwDist`,
    `cgwDist_scaledGaussianConeKernel_le_two_mul_gwDist`: quadratic upper bounds on `cgwDist` in
    terms of `gwDist 2` (matching Proposition 5's `(2 * √2 / √C_paper) * GW_2` with
    `C = 1 / C_paper`, and the Remark's `2 * GW_2` and `2 * √2 * GW_2` specializations).
  - `uotDist_le_cgwDist`: lower bound `uotDist δ Ω νX νY ≤ cgwDist δ Ω NX NY` by pushing
    semi-couplings forward under `(x, y, x', y') ↦ (ωX(x, x'), ωY(y, y'))`.
- **Section 4.4 (Theorem 3, Corollary 4, Proposition 7, plus supplementary additive TV bounds)**:
  - `cgwDist_perturb_le_multiplicative`, `abs_sub_cgwDist_le_multiplicative`: multiplicative
    Radon–Nikodym perturbation robustness guarantees for `cgwDist` under
    `(1 - ε) • μ_X ≤ μ_X' ≤ (1 + ε) • μ_X` (generalizing `ε ∈ [0, 1)` to `0 ≤ ε`).
  - `sub_two_mul_hellinger_le_tvDist`, `cgwDist_perturb_le_additive`,
    `cgwDist_perturb_le_additive'`, `abs_sub_cgwDist_le_additive`: supplementary additive
    total-variation robustness bounds for `cgwDist` without absolute-continuity assumptions.
  - `gwDist_not_robust`: two-point vs one-point counterexample showing classical `gwDist 2` is not
    robust to arbitrarily small total-variation perturbations.

## Source correspondence

- `CGW_arXiv_revised.tex` (`arXiv:2508.10888v2`, lines 1041–1261):
  - Proposition 5 (`\label{prop:bound}`, lines 1044–1049) & Remark (lines 1060–1069):
    `cgwDist_le_of_quadraticLowerBound` and kernel specializations
    (`cgwDist_truncCosKernel_le_two_mul_gwDist`,
    `cgwDist_gaussianConeKernel_le_two_sqrt_two_mul_gwDist`,
    `cgwDist_scaledGaussianConeKernel_le_two_mul_gwDist`).
  - Proposition 6 (lines 1073–1081): `uotDist_le_cgwDist`.
  - Theorem 3 (`\label{thm:robustness}`, lines 1178–1182): `cgwDist_perturb_le_multiplicative`.
  - Corollary 4 (`\label{cor:CGW_robustness}`, lines 1211–1220):
    `abs_sub_cgwDist_le_multiplicative`.
  - Supplementary additive TV robustness bounds: `sub_two_mul_hellinger_le_tvDist`,
    `cgwDist_perturb_le_additive`, `cgwDist_perturb_le_additive'`,
    `abs_sub_cgwDist_le_additive`.
  - Proposition 7 (`\label{prop:GW_not_robust}`, lines 1222–1227): `gwDist_not_robust`.

## Formalization Notes

None in Sections 4.3–4.4.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_10888

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

universe u v

/-! ### 0. Perturbed Network Helper -/

/-- Replaces the reference measure of a `MeasureNetwork` by `μ'`, preserving its carrier and `ω`. -/
@[expose] def MeasureNetwork.withMeasure (N : MeasureNetwork.{u}) (μ' : Measure N.Carrier)
    [hμ' : IsFiniteMeasure μ'] : MeasureNetwork.{u} where
  Carrier := N.Carrier
  topSpace := N.topSpace
  measSpace := N.measSpace
  borelSpace := N.borelSpace
  polishSpace := N.polishSpace
  μ := μ'
  finiteMeasure := hμ'
  ω := N.ω
  measurable_ω := N.measurable_ω
  nonneg_ω := N.nonneg_ω
  bdd_ω := N.bdd_ω

@[simp] theorem MeasureNetwork.withMeasure_Carrier (N : MeasureNetwork.{u})
    (μ' : Measure N.Carrier) [IsFiniteMeasure μ'] :
    (N.withMeasure μ').Carrier = N.Carrier := by rfl

@[simp] theorem MeasureNetwork.withMeasure_μ (N : MeasureNetwork.{u})
    (μ' : Measure N.Carrier) [IsFiniteMeasure μ'] :
    (N.withMeasure μ').μ = μ' := by rfl

@[simp] theorem MeasureNetwork.withMeasure_ω (N : MeasureNetwork.{u})
    (μ' : Measure N.Carrier) [IsFiniteMeasure μ'] :
    (N.withMeasure μ').ω = N.ω := by rfl

/-! ### 1. Section 4.3: Upper Bound on `CGW_δ` via `GW_2` (Proposition 5 & Remark) -/

private lemma cgwLoss_diag_le_of_quadraticLowerBound {δ C : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ}
    (hC : 0 ≤ C) (hΩ_lb : ∀ z, 0 ≤ z → 1 - C * z ^ 2 ≤ Ω z)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    {π : Measure (NX.Carrier × NY.Carrier)} (hπ : TauCeti.IsCoupling π NX.μ NY.μ) :
    let _ := hπ.isFiniteMeasure
    cgwLoss δ Ω NX NY π π ≤ 2 * C * ∫ q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier),
      (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2 ∂(π.prod π) := by
  have hfin : IsFiniteMeasure π := hπ.isFiniteMeasure
  set σ : Measure (NX.Carrier × NY.Carrier) := π + π
  have hσ_eq : σ = (2 : ℝ≥0∞) • π := (two_smul ℝ≥0∞ π).symm
  have hσ_prod : σ.prod σ = (4 : ℝ≥0∞) • (π.prod π) := by
    rw [hσ_eq, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
  have hrn : π.rnDeriv σ =ᵐ[σ] fun _ ↦ (2⁻¹ : ℝ≥0∞) := by
    have h1 : π = σ.withDensity (fun _ ↦ (2⁻¹ : ℝ≥0∞)) := by
      ext s hs
      rw [withDensity_apply _ hs, setLIntegral_const, show σ s = π s + π s by rfl, ← two_mul,
        ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by norm_num), one_mul]
    exact h1 ▸ Measure.rnDeriv_withDensity σ (measurable_const : Measurable fun _ ↦ (2⁻¹ : ℝ≥0∞))
  let diff : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) → ℝ :=
    fun q ↦ NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)
  have hdiff_m : Measurable diff :=
    (NX.measurable_ω.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).sub
      (NY.measurable_ω.comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  obtain ⟨MX, hMX⟩ := NX.bdd_ω
  obtain ⟨MY, hMY⟩ := NY.bdd_ω
  have hdiff_bdd : ∀ q, |diff q| ≤ max MX 0 + max MY 0 := fun q ↦ by
    have hx0 := NX.nonneg_ω (q.1.1, q.2.1)
    have hxM := hMX (q.1.1, q.2.1)
    have hy0 := NY.nonneg_ω (q.1.2, q.2.2)
    have hyM := hMY (q.1.2, q.2.2)
    exact abs_le.2 ⟨by linarith [le_max_right MX 0, le_max_left MY 0],
      by linarith [le_max_left MX 0, le_max_right MY 0]⟩
  have hdiff_sq_int : Integrable (fun q ↦ diff q ^ 2) (π.prod π) :=
    (integrable_const ((max MX 0 + max MY 0) ^ 2)).mono' (hdiff_m.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_bdd q) 2)
  have hrhs_int : Integrable (fun q ↦ (C / 2) * diff q ^ 2) (σ.prod σ) := by
    rw [hσ_prod]
    exact (hdiff_sq_int.const_mul (C / 2)).smul_measure (by norm_num)
  have hae_le : (fun q ↦ genConeDist δ Ω (cgwConePointX NX NY π σ q)
      (cgwConePointY NX NY π σ q) ^ 2) ≤ᵐ[σ.prod σ] fun q ↦ (C / 2) * diff q ^ 2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hrn,
      Measure.quasiMeasurePreserving_snd.ae hrn] with q hq1 hq2
    have hrad : Real.sqrt ((π.rnDeriv σ q.1).toReal * (π.rnDeriv σ q.2).toReal) = 1 / 2 := by
      rw [hq1, hq2, show (2⁻¹ : ℝ≥0∞).toReal = 1 / 2 by norm_num,
        show (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hpx : cgwConePointX NX NY π σ q =
        GenMetricCone.ray (NX.ω (q.1.1, q.2.1)) (1 / 2) (by norm_num) := by
      rw [cgwConePointX_apply, hrad, GenMetricCone.mkPoint_def]
      simp only [show (0 : ℝ) < 1 / 2 by norm_num, ↓reduceDIte]
    have hpy : cgwConePointY NX NY π σ q =
        GenMetricCone.ray (NY.ω (q.1.2, q.2.2)) (1 / 2) (by norm_num) := by
      rw [cgwConePointY_apply, hrad, GenMetricCone.mkPoint_def]
      simp only [show (0 : ℝ) < 1 / 2 by norm_num, ↓reduceDIte]
    rw [hpx, hpy, genConeDist_ray_ray, mul_pow, Real.dist_eq]
    set z : ℝ := |diff q| / (2 * δ)
    have hz : 0 ≤ z := div_nonneg (abs_nonneg _) (by positivity)
    have harg : (1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2 - 2 * (1 / 2) * (1 / 2) * Ω z =
        (1 / 2) * (1 - Ω z) := by ring
    have hsqrt_le : Real.sqrt ((1 / 2) * (1 - Ω z)) ^ 2 ≤ (1 / 2) * C * z ^ 2 := by
      have hC_nn : 0 ≤ (1 / 2) * C * z ^ 2 := by positivity
      rcases le_total ((1 / 2) * (1 - Ω z)) 0 with hneg | hpos
      · rwa [Real.sqrt_eq_zero_of_nonpos hneg, zero_pow two_ne_zero]
      · rw [Real.sq_sqrt hpos]
        have hlb : 1 - Ω z ≤ C * z ^ 2 := by linarith [hΩ_lb z hz]
        linarith
    rw [harg]
    calc (2 * δ) ^ 2 * Real.sqrt ((1 / 2) * (1 - Ω z)) ^ 2
        ≤ (2 * δ) ^ 2 * ((1 / 2) * C * z ^ 2) := mul_le_mul_of_nonneg_left hsqrt_le (sq_nonneg _)
      _ = (C / 2) * diff q ^ 2 := by
          dsimp only [z]
          rw [div_pow, sq_abs]
          field_simp [hδ.ne']
  have hrhs_eq : ∫ q, (C / 2) * diff q ^ 2 ∂(σ.prod σ) = 2 * C * ∫ q, diff q ^ 2 ∂(π.prod π) := by
    rw [hσ_prod, integral_smul_measure, ENNReal.toReal_ofNat, integral_const_mul]
    ring
  rw [cgwLoss_def, cgwLossWith_def]
  change ∫ q, genConeDist δ Ω (cgwConePointX NX NY π σ q)
      (cgwConePointY NX NY π σ q) ^ 2 ∂(σ.prod σ) ≤ _
  by_cases hint : Integrable (fun q ↦ genConeDist δ Ω (cgwConePointX NX NY π σ q)
      (cgwConePointY NX NY π σ q) ^ 2) (σ.prod σ)
  · exact (integral_mono_ae hint hrhs_int hae_le).trans_eq hrhs_eq
  · rw [integral_undef hint]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

private lemma gromovWassersteinDistortion_two_sq_eq {NX : MeasureNetwork.{u}}
    {NY : MeasureNetwork.{v}} {π : Measure (NX.Carrier × NY.Carrier)}
    (hπ : TauCeti.IsCoupling π NX.μ NY.μ) :
    let _ := hπ.isFiniteMeasure
    TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω π ≠ ⊤ ∧
      (TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω π).toReal ^ 2 =
        ∫ q : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier),
          (NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)) ^ 2 ∂(π.prod π) := by
  have hfin : IsFiniteMeasure π := hπ.isFiniteMeasure
  let diff : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) → ℝ :=
    fun q ↦ NX.ω (q.1.1, q.2.1) - NY.ω (q.1.2, q.2.2)
  have hdiff_m : Measurable diff :=
    (NX.measurable_ω.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).sub
      (NY.measurable_ω.comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  let f : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) → ℝ≥0∞ :=
    fun q ↦ edist (NX.ω (q.1.1, q.2.1)) (NY.ω (q.1.2, q.2.2))
  have hf_eq : ∀ q, f q = ENNReal.ofReal |diff q| := fun q ↦ by
    dsimp only [f, diff]
    rw [edist_dist, Real.dist_eq]
  have hf_m : Measurable f := by
    have : f = fun q ↦ ENNReal.ofReal |diff q| := funext hf_eq
    exact this ▸ (continuous_abs.measurable.comp hdiff_m).ennreal_ofReal
  have hrpow : TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω π ^ (2 : ℝ) =
      ∫⁻ q, ENNReal.ofReal (diff q ^ 2) ∂(π.prod π) := by
    rw [TauCeti.gromovWassersteinDistortion_def]
    have h1 := TauCeti.eLpNorm_rpow_eq_lintegral (p := (2 : ℝ≥0∞)) (μ := π.prod π) (f := f)
      two_ne_zero ENNReal.ofNat_ne_top hf_m.aemeasurable
    simp only [ENNReal.toReal_ofNat] at h1
    rw [h1]
    refine lintegral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [hf_eq q, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
  obtain ⟨MX, hMX⟩ := NX.bdd_ω
  obtain ⟨MY, hMY⟩ := NY.bdd_ω
  have hdiff_bdd : ∀ q, diff q ^ 2 ≤ (max MX 0 + max MY 0) ^ 2 := fun q ↦ by
    have hx0 := NX.nonneg_ω (q.1.1, q.2.1)
    have hxM := hMX (q.1.1, q.2.1)
    have hy0 := NY.nonneg_ω (q.1.2, q.2.2)
    have hyM := hMY (q.1.2, q.2.2)
    have habs : |diff q| ≤ max MX 0 + max MY 0 :=
      abs_le.2 ⟨by linarith [le_max_right MX 0, le_max_left MY 0],
        by linarith [le_max_left MX 0, le_max_right MY 0]⟩
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hlt : ∫⁻ q, ENNReal.ofReal (diff q ^ 2) ∂(π.prod π) < ⊤ := by
    calc ∫⁻ q, ENNReal.ofReal (diff q ^ 2) ∂(π.prod π)
        ≤ ∫⁻ _, ENNReal.ofReal ((max MX 0 + max MY 0) ^ 2) ∂(π.prod π) :=
          lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal (hdiff_bdd q)
      _ = ENNReal.ofReal ((max MX 0 + max MY 0) ^ 2) * (π.prod π) univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hntop : TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω π ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos two_pos] at hrpow
    exact hlt.ne hrpow.symm
  refine ⟨hntop, ?_⟩
  have hint_sq : Integrable (fun q ↦ diff q ^ 2) (π.prod π) :=
    (integrable_const ((max MX 0 + max MY 0) ^ 2)).mono' (hdiff_m.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hdiff_bdd q)
  rw [← Real.rpow_two, ENNReal.toReal_rpow, hrpow,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hdiff_m.pow_const 2).aestronglyMeasurable]

/-- **Proposition 5 (`\label{prop:bound}`, `CGW_arXiv_revised.tex:1044-1049`)**:
if `1 - C * z ^ 2 ≤ Ω z` for all `z ≥ 0` with `0 ≤ C` (corresponding to `x ^ 2 / C_paper ≥ 1 - Ω x`
with `C = 1 / C_paper`), then for Polish probability measure networks `NX` and `NY`,
`cgwDist δ Ω NX NY ≤ 2 * Real.sqrt (2 * C) * gwDist 2 NX NY`
(matching `(2 * √2 / √C_paper) * GW_2`). -/
theorem cgwDist_le_of_quadraticLowerBound {δ C : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ} (hC : 0 ≤ C)
    (hΩ_lb : ∀ z, 0 ≤ z → 1 - C * z ^ 2 ≤ Ω z) {NX : MeasureNetwork.{u}}
    {NY : MeasureNetwork.{v}} (hX : NX.IsProbability) (hY : NY.IsProbability) :
    cgwDist δ Ω NX NY ≤ 2 * Real.sqrt (2 * C) * gwDist 2 NX NY := by
  have _ := hX.isProbabilityMeasure
  have _ := hY.isProbabilityMeasure
  have hle_pi : ∀ π : Measure (NX.Carrier × NY.Carrier), TauCeti.IsCoupling π NX.μ NY.μ →
      cgwDist δ Ω NX NY ^ 2 ≤
        2 * C * (TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω π).toReal ^ 2 := fun π hπ ↦ by
    have _ := hπ.isFiniteMeasure
    have hγ : IsHeteroSemiCoupling π π NX.μ NY.μ := ⟨hπ.fst_eq, hπ.snd_eq⟩
    exact (cgwDist_sq_le_cgwLoss δ Ω hγ).trans
      ((cgwLoss_diag_le_of_quadraticLowerBound hδ hC hΩ_lb hπ).trans_eq
        (by rw [(gromovWassersteinDistortion_two_sq_eq hπ).2]))
  rcases hC.eq_or_lt with rfl | hCpos
  · have hprod := TauCeti.isCoupling_prod NX.μ NY.μ
    have h0 := hle_pi (NX.μ.prod NY.μ) hprod
    simp only [mul_zero, zero_mul] at h0
    have hcgw0 : cgwDist δ Ω NX NY = 0 :=
      le_antisymm (by nlinarith [cgwDist_nonneg δ Ω NX NY]) (cgwDist_nonneg δ Ω NX NY)
    simp [hcgw0]
  · have h2C : 0 < Real.sqrt (2 * C) := Real.sqrt_pos.2 (by positivity)
    have hInf_le : ENNReal.ofReal (cgwDist δ Ω NX NY / Real.sqrt (2 * C)) ≤
        TauCeti.gromovWassersteinEDist 2 NX.μ NX.ω NY.μ NY.ω := by
      refine TauCeti.le_gromovWassersteinEDist fun π hπ ↦ ?_
      have _ := hπ.isFiniteMeasure
      obtain ⟨hntop, _⟩ := gromovWassersteinDistortion_two_sq_eq hπ
      have hsq : cgwDist δ Ω NX NY ^ 2 ≤
          (Real.sqrt (2 * C) * (TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω π).toReal) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact hle_pi π hπ
      have hlin : cgwDist δ Ω NX NY ≤
          Real.sqrt (2 * C) * (TauCeti.gromovWassersteinDistortion 2 NX.ω NY.ω π).toReal :=
        le_of_sq_le_sq hsq (mul_nonneg h2C.le ENNReal.toReal_nonneg)
      rw [← ENNReal.ofReal_toReal hntop]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ h2C).2 (by linarith))
    have hprod := TauCeti.isCoupling_prod NX.μ NY.μ
    have hED_ntop : TauCeti.gromovWassersteinEDist 2 NX.μ NX.ω NY.μ NY.ω ≠ ⊤ :=
      ((TauCeti.gromovWassersteinEDist_le hprod 2 NX.ω NY.ω).trans_lt
        (lt_top_iff_ne_top.2 (gromovWassersteinDistortion_two_sq_eq hprod).1)).ne
    have hdiv := ENNReal.toReal_mono hED_ntop hInf_le
    rw [ENNReal.toReal_ofReal (div_nonneg (cgwDist_nonneg δ Ω NX NY) h2C.le)] at hdiv
    rw [gwDist_def]
    have hmul := (div_le_iff₀ h2C).1 hdiv
    linarith

/-- Specialization of **Proposition 5** and the following **Remark**
(`CGW_arXiv_revised.tex:1060-1065`) to `truncCosKernel`:
`cgwDist δ truncCosKernel NX NY ≤ 2 * gwDist 2 NX NY` (`C = 1 / 2`, paper `C = 2`). -/
theorem cgwDist_truncCosKernel_le_two_mul_gwDist {δ : ℝ} (hδ : 0 < δ)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    (hX : NX.IsProbability) (hY : NY.IsProbability) :
    cgwDist δ truncCosKernel NX NY ≤ 2 * gwDist 2 NX NY := by
  have h := cgwDist_le_of_quadraticLowerBound (Ω := truncCosKernel) (C := 1 / 2) hδ (by norm_num)
    (fun z hz ↦ by
      have h1 := one_sub_sq_div_two_le_truncCosKernel hz
      linarith) hX hY
  simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using h

/-- Specialization of **Proposition 5** and the following **Remark**
(`CGW_arXiv_revised.tex:1066-1069`) to `gaussianConeKernel`:
`cgwDist δ gaussianConeKernel NX NY ≤ 2 * Real.sqrt 2 * gwDist 2 NX NY` (`C = 1`). -/
theorem cgwDist_gaussianConeKernel_le_two_sqrt_two_mul_gwDist {δ : ℝ} (hδ : 0 < δ)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    (hX : NX.IsProbability) (hY : NY.IsProbability) :
    cgwDist δ gaussianConeKernel NX NY ≤ 2 * Real.sqrt 2 * gwDist 2 NX NY := by
  have h := cgwDist_le_of_quadraticLowerBound (Ω := gaussianConeKernel) (C := 1) hδ zero_le_one
    (fun z _ ↦ by simpa only [one_mul] using one_sub_sq_le_gaussianConeKernel z) hX hY
  simpa using h

/-- Specialization of **Proposition 5** to `scaledGaussianConeKernel`:
`cgwDist δ scaledGaussianConeKernel NX NY ≤ 2 * gwDist 2 NX NY` (`C = 1 / 2`, paper `C = 2`). -/
theorem cgwDist_scaledGaussianConeKernel_le_two_mul_gwDist {δ : ℝ} (hδ : 0 < δ)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    (hX : NX.IsProbability) (hY : NY.IsProbability) :
    cgwDist δ scaledGaussianConeKernel NX NY ≤ 2 * gwDist 2 NX NY := by
  have h := cgwDist_le_of_quadraticLowerBound (Ω := scaledGaussianConeKernel) (C := 1 / 2) hδ
    (by norm_num) (fun z _ ↦ by
      rw [scaledGaussianConeKernel_def]
      calc 1 - (1 / 2 : ℝ) * z ^ 2 = 1 - (z / Real.sqrt 2) ^ 2 := by
            rw [div_pow, Real.sq_sqrt zero_le_two]; ring
        _ ≤ gaussianConeKernel (z / Real.sqrt 2) := one_sub_sq_le_gaussianConeKernel _) hX hY
  simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using h

/-! ### 2. Section 4.3: Lower Bound on `CGW_δ` via `UOT_δ` (Proposition 6) -/

private lemma uotDist_sq_le_cgwLoss {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}}
    {γ₀ γ₁ : Measure (NX.Carrier × NY.Carrier)} (hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ) :
    uotDist δ Ω ((NX.μ.prod NX.μ).map NX.ω) ((NY.μ.prod NY.μ).map NY.ω) ^ 2 ≤
      cgwLoss δ Ω NX NY γ₀ γ₁ := by
  let νX : Measure ℝ := (NX.μ.prod NX.μ).map NX.ω
  let νY : Measure ℝ := (NY.μ.prod NY.μ).map NY.ω
  have hνX_univ : νX.real univ = NX.μ.real univ ^ 2 := by
    simp [νX, Measure.real, Measure.map_apply NX.measurable_ω .univ, ← univ_prod_univ,
      Measure.prod_prod, ENNReal.toReal_mul, sq]
  have hνY_univ : νY.real univ = NY.μ.real univ ^ 2 := by
    simp [νY, Measure.real, Measure.map_apply NY.measurable_ω .univ, ← univ_prod_univ,
      Measure.prod_prod, ENNReal.toReal_mul, sq]
  have := hγ.isFiniteMeasure_fst
  have := hγ.isFiniteMeasure_snd
  let g : (NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier) → ℝ × ℝ :=
    fun q ↦ (NX.ω (q.1.1, q.2.1), NY.ω (q.1.2, q.2.2))
  have hg : Measurable g :=
    (NX.measurable_ω.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
      (NY.measurable_ω.comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  let π₀ : Measure (ℝ × ℝ) := (γ₀.prod γ₀).map g
  let π₁ : Measure (ℝ × ℝ) := (γ₁.prod γ₁).map g
  have hπ : IsHeteroSemiCoupling π₀ π₁ νX νY := by
    refine ⟨?_, ?_⟩
    · rw [Measure.map_map measurable_fst hg]
      change (γ₀.prod γ₀).map (NX.ω ∘ Prod.map Prod.fst Prod.fst) = _
      rw [← Measure.map_map NX.measurable_ω (measurable_fst.prodMap measurable_fst),
        ← Measure.map_prod_map γ₀ γ₀ measurable_fst measurable_fst, hγ.fst_eq]
    · rw [Measure.map_map measurable_snd hg]
      change (γ₁.prod γ₁).map (NY.ω ∘ Prod.map Prod.snd Prod.snd) = _
      rw [← Measure.map_map NY.measurable_ω (measurable_snd.prodMap measurable_snd),
        ← Measure.map_prod_map γ₁ γ₁ measurable_snd measurable_snd, hγ.snd_eq]
  have := hπ.isFiniteMeasure_fst
  have := hπ.isFiniteMeasure_snd
  refine (uotDist_sq_le_uotLoss δ Ω hπ).trans ?_
  let K_uot : ℝ × ℝ → ℝ := fun z ↦ Ω (dist z.1 z.2 / (2 * δ))
  have hK_uot : Measurable K_uot := hΩ.measurable.comp (continuous_dist.measurable.div_const _)
  have hcgw_m : Measurable (cgwDistortionKernel δ Ω NX NY) :=
    measurable_cgwDistortionKernel δ NX NY hΩ
  have hK_eq : cgwDistortionKernel δ Ω NX NY = K_uot ∘ g := by
    ext q
    simp [cgwDistortionKernel_apply, K_uot, g, Real.dist_eq]
  let μ₀ : Measure ((NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier)) := γ₀.prod γ₀
  let μ₁ : Measure ((NX.Carrier × NY.Carrier) × (NX.Carrier × NY.Carrier)) := γ₁.prod γ₁
  let τ := μ₀ + μ₁
  have hac0 : μ₀ ≪ τ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hac1 : μ₁ ≪ τ := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hpush := lintegral_sqrt_rnDeriv_mul_le_map hac0 hac1 hg hK_uot.ennreal_ofReal
  have hmap_τ : τ.map g = π₀ + π₁ := by
    rw [show τ = μ₀ + μ₁ from rfl, Measure.map_add μ₀ μ₁ hg]
  rw [hmap_τ] at hpush
  have hpair_le :
      prodHellingerPairing (cgwDistortionKernel δ Ω NX NY) γ₀ γ₁ γ₀ γ₁ ≤
        hellingerPairing K_uot π₀ π₁ := by
    rw [prodHellingerPairing_eq_hellingerPairing_prod hcgw_m
        (fun _ ↦ cgwDistortionKernel_apply .. ▸ hΩ.nonneg _),
      hellingerPairing_eq_of_ac hcgw_m (fun _ ↦ cgwDistortionKernel_apply .. ▸ hΩ.nonneg _)
        hac0 hac1,
      hellingerPairing_eq_of_ac hK_uot (fun _ ↦ hΩ.nonneg _)
        (Measure.le_add_right le_rfl).absolutelyContinuous
        (Measure.le_add_left le_rfl).absolutelyContinuous]
    refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦
      mul_nonneg (mul_nonneg (hΩ.nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal
          (integrable_hellinger_integrand hcgw_m
            (fun q ↦ by
              rw [cgwDistortionKernel_apply, abs_of_nonneg (hΩ.nonneg _)]
              exact hΩ.le_one _)
            μ₀ μ₁ τ)
          (Eventually.of_forall fun _ ↦
            mul_nonneg (mul_nonneg (cgwDistortionKernel_apply .. ▸ hΩ.nonneg _)
              (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)),
      ofReal_integral_eq_lintegral_ofReal
        (integrable_hellinger_integrand hK_uot
          (fun z ↦ by
            dsimp only [K_uot]
            rw [abs_of_nonneg (hΩ.nonneg _)]
            exact hΩ.le_one _)
          π₀ π₁ (π₀ + π₁))
        (Eventually.of_forall fun _ ↦
          mul_nonneg (mul_nonneg (hΩ.nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))]
    have hl1 :
        ∫⁻ q, ENNReal.ofReal (cgwDistortionKernel δ Ω NX NY q *
            Real.sqrt (μ₀.rnDeriv τ q).toReal * Real.sqrt (μ₁.rnDeriv τ q).toReal) ∂τ =
          ∫⁻ q, ENNReal.ofReal (Real.sqrt (μ₀.rnDeriv τ q).toReal *
              Real.sqrt (μ₁.rnDeriv τ q).toReal) * ENNReal.ofReal (K_uot (g q)) ∂τ :=
      lintegral_congr_ae (Eventually.of_forall fun q ↦ by
        have hKq : cgwDistortionKernel δ Ω NX NY q = K_uot (g q) := congrFun hK_eq q
        dsimp only
        rw [hKq, mul_assoc, ENNReal.ofReal_mul (hΩ.nonneg _), mul_comm])
    have hl2 :
        ∫⁻ z, ENNReal.ofReal (Real.sqrt (π₀.rnDeriv (π₀ + π₁) z).toReal *
            Real.sqrt (π₁.rnDeriv (π₀ + π₁) z).toReal) * ENNReal.ofReal (K_uot z) ∂(π₀ + π₁) =
          ∫⁻ z, ENNReal.ofReal (K_uot z *
            Real.sqrt (π₀.rnDeriv (π₀ + π₁) z).toReal *
            Real.sqrt (π₁.rnDeriv (π₀ + π₁) z).toReal) ∂(π₀ + π₁) :=
      lintegral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only
        rw [mul_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul (hΩ.nonneg _), ← mul_assoc])
    exact hl1 ▸ hl2 ▸ hpush
  rw [uotLoss_eq_hellinger_self δ hΩ π₀ π₁, cgwLoss_eq_prodHellingerPairing δ hΩ hγ,
    hπ.real_univ_left, hπ.real_univ_right, hνX_univ, hνY_univ]
  have h8 : 0 < 8 * δ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hδ)
  have hmul := mul_le_mul_of_nonneg_left hpair_le h8.le
  linarith

/-- **Proposition 6** (`CGW_arXiv_revised.tex:1073-1081`): pushing forward `NX.μ ⊗ NX.μ` along
`NX.ω` and `NY.μ ⊗ NY.μ` along `NY.ω` yields `uotDist δ Ω νX νY ≤ cgwDist δ Ω NX NY` for
arbitrary Polish measure networks `NX` and `NY`. -/
theorem uotDist_le_cgwDist {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v}) :
    uotDist δ Ω ((NX.μ.prod NX.μ).map NX.ω) ((NY.μ.prod NY.μ).map NY.ω) ≤
      cgwDist δ Ω NX NY := by
  let νX : Measure ℝ := (NX.μ.prod NX.μ).map NX.ω
  let νY : Measure ℝ := (NY.μ.prod NY.μ).map NY.ω
  rw [← Real.sqrt_sq (uotDist_nonneg δ Ω νX νY), ← Real.sqrt_sq (cgwDist_nonneg δ Ω NX NY)]
  refine Real.sqrt_le_sqrt ?_
  by_cases hne : ∃ γ₀ γ₁, IsHeteroSemiCoupling γ₀ γ₁ NX.μ NY.μ
  · exact le_cgwDist_sq_of_forall_of_nonempty δ Ω NX NY hne fun _ _ hγ ↦
      uotDist_sq_le_cgwLoss hδ hΩ hγ
  · have hνX_univ : νX.real univ = NX.μ.real univ ^ 2 := by
      simp [νX, Measure.real, Measure.map_apply NX.measurable_ω .univ, ← univ_prod_univ,
        Measure.prod_prod, ENNReal.toReal_mul, sq]
    have hνY_univ : νY.real univ = NY.μ.real univ ^ 2 := by
      simp [νY, Measure.real, Measure.map_apply NY.measurable_ω .univ, ← univ_prod_univ,
        Measure.prod_prod, ENNReal.toReal_mul, sq]
    obtain ⟨π₀, π₁, hπ⟩ := exists_isHeteroSemiCoupling νX νY
    have := hπ.isFiniteMeasure_fst
    have := hπ.isFiniteMeasure_snd
    have hle : uotDist δ Ω νX νY ^ 2 ≤ uotLoss δ Ω π₀ π₁ := uotDist_sq_le_uotLoss δ Ω hπ
    rw [uotLoss_eq_hellinger_self δ hΩ π₀ π₁, hπ.real_univ_left, hπ.real_univ_right,
      hνX_univ, hνY_univ] at hle
    have hH_nn : 0 ≤ hellingerPairing (fun z : ℝ × ℝ ↦ Ω (dist z.1 z.2 / (2 * δ))) π₀ π₁ :=
      hellingerPairing_nonneg (fun _ ↦ hΩ.nonneg _) π₀ π₁
    rw [cgwDist_eq_of_not_exists δ Ω NX NY hne, mul_pow,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have h4 : (2 * |δ|) ^ 2 = 4 * δ ^ 2 := by nlinarith [sq_abs δ]
    rw [h4]
    nlinarith [sq_nonneg δ]

/-! ### 3. Section 4.4: Robustness of `CGW_δ` (Theorem 3 & Supplementary Additive TV Bounds) -/

/-- **Supplementary additive TV robustness bound (TV–Hellinger lemma)**: for any finite measures
`μ, ν` on `X`,
`μ.real Set.univ + ν.real Set.univ - 2 * hellingerPairing (fun _ ↦ 1) μ ν ≤ tvDist μ ν`. -/
theorem sub_two_mul_hellinger_le_tvDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.real Set.univ + ν.real Set.univ - 2 * hellingerPairing (fun _ ↦ 1) μ ν ≤ tvDist μ ν := by
  set σ : Measure X := μ + ν
  have hμσ : μ ≪ σ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hνσ : ν ≪ σ := (Measure.le_add_left le_rfl).absolutelyContinuous
  let r₀ : X → ℝ := fun x ↦ (μ.rnDeriv σ x).toReal
  let r₁ : X → ℝ := fun x ↦ (ν.rnDeriv σ x).toReal
  have hr₀_m : Measurable r₀ := (Measure.measurable_rnDeriv μ σ).ennreal_toReal
  have hr₁_m : Measurable r₁ := (Measure.measurable_rnDeriv ν σ).ennreal_toReal
  have hr₀_int : Integrable r₀ σ := Measure.integrable_toReal_rnDeriv
  have hr₁_int : Integrable r₁ σ := Measure.integrable_toReal_rnDeriv
  have hH_int : Integrable (fun x ↦ (1 : ℝ) * Real.sqrt (r₀ x) * Real.sqrt (r₁ x)) σ :=
    integrable_hellinger_integrand measurable_const (M := 1) (fun _ ↦ by norm_num) μ ν σ
  have h_lhs : μ.real univ + ν.real univ - 2 * hellingerPairing (fun _ ↦ 1) μ ν =
      ∫ x, (r₀ x + r₁ x - 2 * ((1 : ℝ) * Real.sqrt (r₀ x) * Real.sqrt (r₁ x))) ∂σ := by
    rw [integral_sub (hr₀_int.fun_add hr₁_int) (hH_int.const_mul 2), integral_add hr₀_int hr₁_int,
      integral_const_mul, Measure.integral_toReal_rnDeriv hμσ, Measure.integral_toReal_rnDeriv hνσ,
      hellingerPairing_def]
  have h_pt : ∀ x, r₀ x + r₁ x - 2 * ((1 : ℝ) * Real.sqrt (r₀ x) * Real.sqrt (r₁ x)) ≤
      |r₀ x - r₁ x| := fun x ↦ by
    have ha0 : 0 ≤ r₀ x := ENNReal.toReal_nonneg
    have hb0 : 0 ≤ r₁ x := ENNReal.toReal_nonneg
    rcases le_total (r₀ x) (r₁ x) with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.2 hab)]
      have hsq : r₀ x ≤ Real.sqrt (r₀ x) * Real.sqrt (r₁ x) := by
        calc r₀ x = Real.sqrt (r₀ x) * Real.sqrt (r₀ x) := (Real.mul_self_sqrt ha0).symm
          _ ≤ Real.sqrt (r₀ x) * Real.sqrt (r₁ x) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg _)
      linarith
    · rw [abs_of_nonneg (sub_nonneg.2 hba)]
      have hsq : r₁ x ≤ Real.sqrt (r₀ x) * Real.sqrt (r₁ x) := by
        calc r₁ x = Real.sqrt (r₁ x) * Real.sqrt (r₁ x) := (Real.mul_self_sqrt hb0).symm
          _ ≤ Real.sqrt (r₀ x) * Real.sqrt (r₁ x) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hba) (Real.sqrt_nonneg _)
      linarith
  have habs_int : Integrable (fun x ↦ |r₀ x - r₁ x|) σ := (hr₀_int.sub hr₁_int).abs
  have h_int_le : ∫ x, (r₀ x + r₁ x - 2 * ((1 : ℝ) * Real.sqrt (r₀ x) * Real.sqrt (r₁ x))) ∂σ ≤
      ∫ x, |r₀ x - r₁ x| ∂σ :=
    integral_mono ((hr₀_int.fun_add hr₁_int).sub (hH_int.const_mul 2)) habs_int h_pt
  let s : Set X := {x | r₁ x ≤ r₀ x}
  have hs : MeasurableSet s := measurableSet_le hr₁_m hr₀_m
  have hset_rn : ∀ {η : Measure X} [IsFiniteMeasure η], η ≪ σ → ∀ {t : Set X},
      MeasurableSet t → ∫ x in t, (η.rnDeriv σ x).toReal ∂σ = η.real t := fun {η} _ hησ {t} ht ↦ by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      ((Measure.measurable_rnDeriv η σ).ennreal_toReal.aestronglyMeasurable.restrict)]
    have hcongr : ∫⁻ x in t, ENNReal.ofReal (η.rnDeriv σ x).toReal ∂σ =
        ∫⁻ x in t, η.rnDeriv σ x ∂σ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top η σ)] with x hx
      exact ENNReal.ofReal_toReal hx.ne
    rw [hcongr, Measure.setLIntegral_rnDeriv hησ, Measure.real_def]
  have hs_eq : ∫ x in s, |r₀ x - r₁ x| ∂σ = μ.real s - ν.real s := by
    rw [setIntegral_congr_fun hs (fun x hx ↦ abs_of_nonneg (sub_nonneg.2 hx)),
      integral_sub hr₀_int.integrableOn hr₁_int.integrableOn, hset_rn hμσ hs, hset_rn hνσ hs]
  have hsc_eq : ∫ x in sᶜ, |r₀ x - r₁ x| ∂σ = ν.real sᶜ - μ.real sᶜ := by
    have hneg : ∀ x ∈ sᶜ, |r₀ x - r₁ x| = r₁ x - r₀ x := fun x hx ↦ by
      rw [abs_of_nonpos (sub_nonpos.2 (le_of_not_ge hx)), neg_sub]
    rw [setIntegral_congr_fun hs.compl hneg,
      integral_sub hr₁_int.integrableOn hr₀_int.integrableOn,
      hset_rn hνσ hs.compl, hset_rn hμσ hs.compl]
  have hνμ_s : ν s ≤ μ s := by
    have hnn : 0 ≤ ∫ x in s, |r₀ x - r₁ x| ∂σ := setIntegral_nonneg hs fun _ _ ↦ abs_nonneg _
    rw [hs_eq, Measure.real_def, Measure.real_def] at hnn
    exact (ENNReal.toReal_le_toReal (measure_ne_top ν s) (measure_ne_top μ s)).1 (by linarith)
  have hμν_sc : μ sᶜ ≤ ν sᶜ := by
    have hnn : 0 ≤ ∫ x in sᶜ, |r₀ x - r₁ x| ∂σ := setIntegral_nonneg hs.compl fun _ _ ↦ abs_nonneg _
    rw [hsc_eq, Measure.real_def, Measure.real_def] at hnn
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ sᶜ) (measure_ne_top ν sᶜ)).1 (by linarith)
  have he_le : (μ s - ν s) + (ν sᶜ - μ sᶜ) ≤ etvDist μ ν := by
    rw [etvDist_eq_iSup_sub_add_iSup_sub]
    exact add_le_add (le_iSup₂ (f := fun A _ ↦ μ A - ν A) s hs)
      (le_iSup₂ (f := fun A _ ↦ ν A - μ A) sᶜ hs.compl)
  have hr_le := ENNReal.toReal_mono (etvDist_ne_top μ ν) he_le
  rw [ENNReal.toReal_add (ENNReal.sub_ne_top (measure_ne_top μ s))
        (ENNReal.sub_ne_top (measure_ne_top ν sᶜ)),
    ENNReal.toReal_sub_of_le hνμ_s (measure_ne_top μ s),
    ENNReal.toReal_sub_of_le hμν_sc (measure_ne_top ν sᶜ)] at hr_le
  simp only [← Measure.real_def] at hr_le
  have htv : tvDist μ ν = (etvDist μ ν).toReal := rfl
  have hsplit := integral_add_compl hs habs_int
  rw [h_lhs, htv]
  linarith

private lemma cgwDist_perturb_sq_le_hellinger {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) (NX : MeasureNetwork.{u}) (μX' : Measure NX.Carrier)
    [IsFiniteMeasure μX'] :
    cgwDist δ Ω NX (NX.withMeasure μX') ^ 2 ≤
      4 * δ ^ 2 * (NX.μ.real univ ^ 2 + μX'.real univ ^ 2 -
        2 * hellingerPairing (fun _ ↦ 1) NX.μ μX' ^ 2) := by
  let NX' := NX.withMeasure μX'
  let diag : NX.Carrier → NX.Carrier × NX.Carrier := fun x ↦ (x, x)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  let γ₀ : Measure (NX.Carrier × NX.Carrier) := NX.μ.map diag
  let γ₁ : Measure (NX.Carrier × NX.Carrier) := μX'.map diag
  have hγ : IsHeteroSemiCoupling γ₀ γ₁ NX.μ NX'.μ :=
    ⟨by rw [Measure.map_map measurable_fst hdiag]; exact Measure.map_id,
     by rw [Measure.map_map measurable_snd hdiag]; exact Measure.map_id⟩
  let K : (NX.Carrier × NX.Carrier) × (NX.Carrier × NX.Carrier) → ℝ :=
    cgwDistortionKernel δ Ω NX NX'
  have hK_m : Measurable K := measurable_cgwDistortionKernel δ NX NX' hΩ
  have hK_eq : ∀ q, K q = Ω (|NX.ω (q.1.1, q.2.1) - NX.ω (q.1.2, q.2.2)| / (2 * δ)) := fun q ↦
    cgwDistortionKernel_apply δ Ω NX NX' q
  have hdiag_set : MeasurableSet {p : NX.Carrier × NX.Carrier | p.1 = p.2} :=
    isClosed_eq continuous_fst continuous_snd |>.measurableSet
  have hγ₀_diag : ∀ᵐ p ∂γ₀, p.1 = p.2 := by
    rw [ae_iff]
    change (NX.μ.map diag) ({p : NX.Carrier × NX.Carrier | p.1 = p.2}ᶜ) = 0
    rw [Measure.map_apply hdiag hdiag_set.compl]
    simp [diag]
  have hγ₁_diag : ∀ᵐ p ∂γ₁, p.1 = p.2 := by
    rw [ae_iff]
    change (μX'.map diag) ({p : NX.Carrier × NX.Carrier | p.1 = p.2}ᶜ) = 0
    rw [Measure.map_apply hdiag hdiag_set.compl]
    simp [diag]
  have hae_one : K =ᵐ[(γ₀.prod γ₀) + (γ₁.prod γ₁)] fun _ ↦ 1 := by
    have h0 : ∀ᵐ q ∂(γ₀.prod γ₀), K q = 1 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hγ₀_diag,
        Measure.quasiMeasurePreserving_snd.ae hγ₀_diag] with q hq1 hq2
      rw [hK_eq q, hq1, hq2, sub_self, abs_zero, zero_div, hΩ.apply_zero]
    have h1 : ∀ᵐ q ∂(γ₁.prod γ₁), K q = 1 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hγ₁_diag,
        Measure.quasiMeasurePreserving_snd.ae hγ₁_diag] with q hq1 hq2
      rw [hK_eq q, hq1, hq2, sub_self, abs_zero, zero_div, hΩ.apply_zero]
    exact ae_iff.2 (by rw [add_apply, ae_iff.1 h0, ae_iff.1 h1, add_zero])
  have hpair_eq : prodHellingerPairing K γ₀ γ₁ γ₀ γ₁ =
      hellingerPairing (fun _ ↦ 1) γ₀ γ₁ ^ 2 := by
    rw [prodHellingerPairing_eq_hellingerPairing_prod hK_m
        (fun q ↦ hK_eq q ▸ hΩ.nonneg _),
      hellingerPairing_def]
    have hint_eq :
        ∫ x, K x *
            Real.sqrt ((γ₀.prod γ₀).rnDeriv (γ₀.prod γ₀ + γ₁.prod γ₁) x).toReal *
            Real.sqrt ((γ₁.prod γ₁).rnDeriv (γ₀.prod γ₀ + γ₁.prod γ₁) x).toReal
          ∂(γ₀.prod γ₀ + γ₁.prod γ₁) =
        ∫ x, (1 : ℝ) *
            Real.sqrt ((γ₀.prod γ₀).rnDeriv (γ₀.prod γ₀ + γ₁.prod γ₁) x).toReal *
            Real.sqrt ((γ₁.prod γ₁).rnDeriv (γ₀.prod γ₀ + γ₁.prod γ₁) x).toReal
          ∂(γ₀.prod γ₀ + γ₁.prod γ₁) := by
      refine integral_congr_ae ?_
      filter_upwards [hae_one] with q hq
      change K q = 1 at hq
      rw [hq]
    rw [hint_eq, ← hellingerPairing_def,
      ← prodHellingerPairing_eq_hellingerPairing_prod measurable_const (fun _ ↦ zero_le_one)
        γ₀ γ₁ γ₀ γ₁,
      prodHellingerPairing_const_one, sq]
  let σ := NX.μ + μX'
  have hac0 : NX.μ ≪ σ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hac1 : μX' ≪ σ := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hpush := lintegral_sqrt_rnDeriv_mul_le_map hac0 hac1 hdiag
    (measurable_const : Measurable fun _ ↦ (1 : ℝ≥0∞))
  have hmap_σ : σ.map diag = γ₀ + γ₁ := by
    rw [show σ = NX.μ + μX' from rfl, Measure.map_add NX.μ μX' hdiag]
  rw [hmap_σ] at hpush
  have hH_le : hellingerPairing (fun _ ↦ 1) NX.μ μX' ≤ hellingerPairing (fun _ ↦ 1) γ₀ γ₁ := by
    rw [hellingerPairing_def, hellingerPairing_def]
    refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦
      mul_nonneg (mul_nonneg zero_le_one (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).1 ?_
    rw [ofReal_integral_eq_lintegral_ofReal
          (integrable_hellinger_integrand measurable_const (M := 1) (fun _ ↦ by norm_num)
            NX.μ μX' σ)
          (Eventually.of_forall fun _ ↦
            mul_nonneg (mul_nonneg zero_le_one (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)),
      ofReal_integral_eq_lintegral_ofReal
        (integrable_hellinger_integrand measurable_const (M := 1) (fun _ ↦ by norm_num)
          γ₀ γ₁ (γ₀ + γ₁))
        (Eventually.of_forall fun _ ↦
          mul_nonneg (mul_nonneg zero_le_one (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))]
    simpa only [one_mul, mul_one] using hpush
  have hH_nn : 0 ≤ hellingerPairing (fun _ ↦ 1) NX.μ μX' :=
    hellingerPairing_nonneg (fun _ ↦ zero_le_one) NX.μ μX'
  have hH_sq : hellingerPairing (fun _ ↦ 1) NX.μ μX' ^ 2 ≤
      prodHellingerPairing K γ₀ γ₁ γ₀ γ₁ := by
    rw [hpair_eq]
    exact pow_le_pow_left₀ hH_nn hH_le 2
  have hloss : cgwDist δ Ω NX (NX.withMeasure μX') ^ 2 ≤
      4 * δ ^ 2 * (NX.μ.real univ ^ 2 + μX'.real univ ^ 2) -
        8 * δ ^ 2 * prodHellingerPairing K γ₀ γ₁ γ₀ γ₁ := by
    have h1 := (cgwDist_sq_le_cgwLoss δ Ω (NX := NX) (NY := NX') hγ).trans_eq
      (cgwLoss_eq_prodHellingerPairing δ hΩ (NX := NX) (NY := NX') hγ)
    rw [MeasureNetwork.withMeasure_μ] at h1
    exact h1
  have h8 : 0 < 8 * δ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hδ)
  linarith [mul_le_mul_of_nonneg_left hH_sq h8.le]

/-- **Supplementary additive TV robustness bound**: for `NX' = (X, μX', ωX)` and
`NX = (X, μX, ωX)` without absolute-continuity assumptions,
`cgwDist δ Ω NX NX' ≤ 2 * δ * √(tvDist NX.μ μX' * (NX.μ.real univ + μX'.real univ))`. -/
theorem cgwDist_perturb_le_additive {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (NX : MeasureNetwork.{u}) (μX' : Measure NX.Carrier) [IsFiniteMeasure μX'] :
    cgwDist δ Ω NX (NX.withMeasure μX') ≤
      2 * δ * Real.sqrt (tvDist NX.μ μX' * (NX.μ.real Set.univ + μX'.real Set.univ)) := by
  set A := NX.μ.real univ
  set B := μX'.real univ
  set H := hellingerPairing (fun _ ↦ 1) NX.μ μX'
  set ε := tvDist NX.μ μX'
  have h_sub : A + B - 2 * H ≤ ε := sub_two_mul_hellinger_le_tvDist NX.μ μX'
  have h_add : ε ≤ A + B := tvDist_le_add
  have h_diff : |A - B| ≤ ε := abs_measureReal_sub_le_tvDist MeasurableSet.univ
  have hH2 : (A + B - ε) ^ 2 ≤ 4 * H ^ 2 := by
    have hlin : A + B - ε ≤ 2 * H := by linarith
    have hnn : 0 ≤ A + B - ε := sub_nonneg.2 h_add
    nlinarith [sq_le_sq' (by linarith) hlin]
  have hdiff2 : (A - B) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs (A - B)]
    exact pow_le_pow_left₀ (abs_nonneg _) h_diff 2
  have hquad : A ^ 2 + B ^ 2 - 2 * H ^ 2 ≤ ε * (A + B) := by
    have hid : A ^ 2 + B ^ 2 - (1 / 2 : ℝ) * (A + B - ε) ^ 2 =
        ε * (A + B) + ((A - B) ^ 2 - ε ^ 2) / 2 := by ring
    linarith
  have hsq_le :
      cgwDist δ Ω NX (NX.withMeasure μX') ^ 2 ≤ (2 * δ * Real.sqrt (ε * (A + B))) ^ 2 := by
    have hε_nn : 0 ≤ ε := tvDist_nonneg
    have hAB_nn : 0 ≤ A + B := add_nonneg measureReal_nonneg measureReal_nonneg
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hε_nn hAB_nn)]
    exact (cgwDist_perturb_sq_le_hellinger hδ hΩ NX μX').trans
      (by nlinarith [sq_nonneg δ])
  exact le_of_sq_le_sq hsq_le (mul_nonneg (by positivity) (Real.sqrt_nonneg _))

/-- **Supplementary additive TV robustness bound** in terms of `NX.μ.real univ` and `tvDist`:
`cgwDist δ Ω NX (NX.withMeasure μX') ≤ 2 * δ * √(ε^2 + 2 * NX.μ.real univ * ε)`. -/
theorem cgwDist_perturb_le_additive' {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    (NX : MeasureNetwork.{u}) (μX' : Measure NX.Carrier) [IsFiniteMeasure μX'] :
    cgwDist δ Ω NX (NX.withMeasure μX') ≤
      2 * δ * Real.sqrt (tvDist NX.μ μX' ^ 2 + 2 * NX.μ.real Set.univ * tvDist NX.μ μX') := by
  have h_diff : |NX.μ.real univ - μX'.real univ| ≤ tvDist NX.μ μX' :=
    abs_measureReal_sub_le_tvDist MeasurableSet.univ
  have hB : μX'.real univ ≤ NX.μ.real univ + tvDist NX.μ μX' := by
    linarith [(abs_le.1 h_diff).1]
  have hmul : tvDist NX.μ μX' * (NX.μ.real univ + μX'.real univ) ≤
      tvDist NX.μ μX' ^ 2 + 2 * NX.μ.real univ * tvDist NX.μ μX' := by
    have h1 : NX.μ.real univ + μX'.real univ ≤ 2 * NX.μ.real univ + tvDist NX.μ μX' := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (tvDist_nonneg (μ := NX.μ) (ν := μX'))
    linarith
  exact (cgwDist_perturb_le_additive hδ hΩ NX μX').trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmul) (by positivity))

/-- **Theorem 3 (`\label{thm:robustness}`, `CGW_arXiv_revised.tex:1178-1182`)**:
under the multiplicative Radon–Nikodym bounds `(1 - ε) • NX.μ ≤ μX' ≤ (1 + ε) • NX.μ` with
`0 ≤ ε` (generalizing `ε ∈ [0, 1)`),
`cgwDist δ Ω NX (NX.withMeasure μX') ≤ 2 * δ * NX.μ.real univ * √(ε^2 + 4 * ε)`. -/
theorem cgwDist_perturb_le_multiplicative {δ : ℝ} (hδ : 0 < δ) {Ω : ℝ → ℝ}
    (hΩ : IsConeKernel Ω) (NX : MeasureNetwork.{u}) (μX' : Measure NX.Carrier)
    [IsFiniteMeasure μX'] {ε : ℝ} (hε : 0 ≤ ε)
    (hlb : ENNReal.ofReal (1 - ε) • NX.μ ≤ μX')
    (hub : μX' ≤ ENNReal.ofReal (1 + ε) • NX.μ) :
    cgwDist δ Ω NX (NX.withMeasure μX') ≤
      2 * δ * NX.μ.real Set.univ * Real.sqrt (ε ^ 2 + 4 * ε) := by
  set A := NX.μ.real univ
  set B := μX'.real univ
  set H := hellingerPairing (fun _ ↦ 1) NX.μ μX'
  have hB_le : B ≤ (1 + ε) * A := by
    have hfin_ub : ENNReal.ofReal (1 + ε) * NX.μ univ ≠ ⊤ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top NX.μ univ)).ne
    have hu := ENNReal.toReal_mono hfin_ub (hub univ)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hu
    exact hu
  have hB2 : B ^ 2 ≤ (1 + ε) ^ 2 * A ^ 2 := by
    have h1 := pow_le_pow_left₀ (measureReal_nonneg (μ := μX') (s := univ)) hB_le 2
    linarith [show ((1 + ε) * A) ^ 2 = (1 + ε) ^ 2 * A ^ 2 by ring]
  let c : ℝ≥0∞ := ENNReal.ofReal (1 - ε)
  have hc_lt : c < ⊤ := ENNReal.ofReal_lt_top
  have hfin_c : IsFiniteMeasure (c • NX.μ) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc_lt (measure_lt_top NX.μ univ)⟩
  have hmono : hellingerPairing (fun _ ↦ 1) NX.μ (c • NX.μ) ≤ H :=
    hellingerPairing_mono_measures measurable_const (fun _ ↦ zero_le_one) (M := 1)
      (fun _ ↦ by norm_num) le_rfl hlb
  have hwd : c • NX.μ = NX.μ.withDensity (fun _ ↦ c) := by
    ext s hs
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, setLIntegral_const]
  have hc_hell : hellingerPairing (fun _ ↦ 1) NX.μ (c • NX.μ) = Real.sqrt c.toReal * A := by
    rw [hellingerPairing_eq_of_ac measurable_const (fun _ ↦ zero_le_one)
      Measure.AbsolutelyContinuous.rfl (hwd ▸ withDensity_absolutelyContinuous _ _)]
    have hae : (fun x ↦ (1 : ℝ) * Real.sqrt (NX.μ.rnDeriv NX.μ x).toReal *
          Real.sqrt ((c • NX.μ).rnDeriv NX.μ x).toReal) =ᵐ[NX.μ] fun _ ↦ Real.sqrt c.toReal := by
      filter_upwards [Measure.rnDeriv_self NX.μ,
        hwd ▸ Measure.rnDeriv_withDensity NX.μ (measurable_const : Measurable fun _ ↦ c)]
        with x hx1 hx2
      rw [hx1, hx2, ENNReal.toReal_one, Real.sqrt_one, one_mul, one_mul]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_comm, Measure.real_def]
    rfl
  have hH_sq : (1 - ε) * A ^ 2 ≤ H ^ 2 := by
    have hsqrt_le : Real.sqrt c.toReal * A ≤ H := hc_hell ▸ hmono
    have hsq1 : (Real.sqrt c.toReal * A) ^ 2 ≤ H ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) measureReal_nonneg) hsqrt_le 2
    have hsq_c : Real.sqrt c.toReal ^ 2 = c.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    have hc_ge : 1 - ε ≤ c.toReal := by
      rcases le_total (1 - ε) 0 with hneg | hpos
      · exact hneg.trans ENNReal.toReal_nonneg
      · rw [show c.toReal = 1 - ε from ENNReal.toReal_ofReal hpos]
    have h1 : (1 - ε) * A ^ 2 ≤ c.toReal * A ^ 2 :=
      mul_le_mul_of_nonneg_right hc_ge (sq_nonneg _)
    nlinarith [hsq1, hsq_c]
  have hsq_le : cgwDist δ Ω NX (NX.withMeasure μX') ^ 2 ≤
      (2 * δ * A * Real.sqrt (ε ^ 2 + 4 * ε)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hquad : A ^ 2 + B ^ 2 - 2 * H ^ 2 ≤ A ^ 2 * (ε ^ 2 + 4 * ε) := by
      have hsub := sub_le_sub (add_le_add (le_refl (A ^ 2)) hB2)
        (mul_le_mul_of_nonneg_left hH_sq zero_le_two)
      linarith
    exact (cgwDist_perturb_sq_le_hellinger hδ hΩ NX μX').trans
      (by nlinarith [sq_nonneg δ])
  exact le_of_sq_le_sq hsq_le (mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg)
    (Real.sqrt_nonneg _))

/-! ### 4. Section 4.4: Stability (Corollary 4) & Non-Robustness of `GW_2` (Proposition 7) -/

/-- **Supplementary additive TV robustness bound** for two perturbed networks:
for any metric cone kernel `(δ, Ω)`, if `tvDist NX.μ μX' ≤ ε` and `tvDist NY.μ μY' ≤ ε`, then
`|cgwDist δ Ω NX NY - cgwDist δ Ω (NX.withMeasure μX') (NY.withMeasure μY')| ≤
2 * δ * (√(ε^2 + 2 * NX.μ.real univ * ε) + √(ε^2 + 2 * NY.μ.real univ * ε))`. -/
theorem abs_sub_cgwDist_le_additive {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsMetricConeKernel δ Ω)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (μX' : Measure NX.Carrier) (μY' : Measure NY.Carrier)
    [IsFiniteMeasure μX'] [IsFiniteMeasure μY'] {ε : ℝ}
    (hX : tvDist NX.μ μX' ≤ ε) (hY : tvDist NY.μ μY' ≤ ε) :
    |cgwDist δ Ω NX NY - cgwDist δ Ω (NX.withMeasure μX') (NY.withMeasure μY')| ≤
      2 * δ * (Real.sqrt (ε ^ 2 + 2 * NX.μ.real Set.univ * ε) +
        Real.sqrt (ε ^ 2 + 2 * NY.μ.real Set.univ * ε)) := by
  let NX' := NX.withMeasure μX'
  let NY' := NY.withMeasure μY'
  have h1 := cgwDist_triangle hΩ NX NX' NY
  have h2 := cgwDist_triangle hΩ NX' NY' NY
  have h3 := cgwDist_triangle hΩ NX' NX NY'
  have h4 := cgwDist_triangle hΩ NX NY NY'
  rw [cgwDist_comm δ hΩ.isConeKernel NY' NY] at h2
  rw [cgwDist_comm δ hΩ.isConeKernel NX' NX] at h3
  have habs : |cgwDist δ Ω NX NY - cgwDist δ Ω NX' NY'| ≤
      cgwDist δ Ω NX NX' + cgwDist δ Ω NY NY' := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hbdX := cgwDist_perturb_le_additive' hΩ.delta_pos hΩ.isConeKernel NX μX'
  have hbdY := cgwDist_perturb_le_additive' hΩ.delta_pos hΩ.isConeKernel NY μY'
  have hpolyX : tvDist NX.μ μX' ^ 2 + 2 * NX.μ.real univ * tvDist NX.μ μX' ≤
      ε ^ 2 + 2 * NX.μ.real univ * ε := by
    have hsq : tvDist NX.μ μX' ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ tvDist_nonneg hX 2
    have hmul := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 2 * NX.μ.real univ)
    linarith
  have hpolyY : tvDist NY.μ μY' ^ 2 + 2 * NY.μ.real univ * tvDist NY.μ μY' ≤
      ε ^ 2 + 2 * NY.μ.real univ * ε := by
    have hsq : tvDist NY.μ μY' ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ tvDist_nonneg hY 2
    have hmul := mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 2 * NY.μ.real univ)
    linarith
  have h2δ : 0 ≤ 2 * δ := by positivity [hΩ.delta_pos]
  have hX' : cgwDist δ Ω NX NX' ≤ 2 * δ * Real.sqrt (ε ^ 2 + 2 * NX.μ.real univ * ε) :=
    hbdX.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpolyX) h2δ)
  have hY' : cgwDist δ Ω NY NY' ≤ 2 * δ * Real.sqrt (ε ^ 2 + 2 * NY.μ.real univ * ε) :=
    hbdY.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpolyY) h2δ)
  linarith

/-- **Corollary 4 (`\label{cor:CGW_robustness}`, `CGW_arXiv_revised.tex:1211-1220`)**:
under the multiplicative Radon–Nikodym bounds `(1 - ε) • NX.μ ≤ μX' ≤ (1 + ε) • NX.μ` and
`(1 - ε) • NY.μ ≤ μY' ≤ (1 + ε) • NY.μ` with `0 ≤ ε` (generalizing `ε ∈ [0, 1)`),
`|cgwDist δ Ω NX NY - cgwDist δ Ω NX' NY'| ≤
2 * δ * √(ε^2 + 4 * ε) * (NX.μ.real univ + NY.μ.real univ)`. -/
theorem abs_sub_cgwDist_le_multiplicative {δ : ℝ} {Ω : ℝ → ℝ} (hΩ : IsMetricConeKernel δ Ω)
    (NX : MeasureNetwork.{u}) (NY : MeasureNetwork.{v})
    (μX' : Measure NX.Carrier) (μY' : Measure NY.Carrier)
    [IsFiniteMeasure μX'] [IsFiniteMeasure μY'] {ε : ℝ} (hε : 0 ≤ ε)
    (hXlb : ENNReal.ofReal (1 - ε) • NX.μ ≤ μX')
    (hXub : μX' ≤ ENNReal.ofReal (1 + ε) • NX.μ)
    (hYlb : ENNReal.ofReal (1 - ε) • NY.μ ≤ μY')
    (hYub : μY' ≤ ENNReal.ofReal (1 + ε) • NY.μ) :
    |cgwDist δ Ω NX NY - cgwDist δ Ω (NX.withMeasure μX') (NY.withMeasure μY')| ≤
      2 * δ * Real.sqrt (ε ^ 2 + 4 * ε) * (NX.μ.real Set.univ + NY.μ.real Set.univ) := by
  let NX' := NX.withMeasure μX'
  let NY' := NY.withMeasure μY'
  have h1 := cgwDist_triangle hΩ NX NX' NY
  have h2 := cgwDist_triangle hΩ NX' NY' NY
  have h3 := cgwDist_triangle hΩ NX' NX NY'
  have h4 := cgwDist_triangle hΩ NX NY NY'
  rw [cgwDist_comm δ hΩ.isConeKernel NY' NY] at h2
  rw [cgwDist_comm δ hΩ.isConeKernel NX' NX] at h3
  have habs : |cgwDist δ Ω NX NY - cgwDist δ Ω NX' NY'| ≤
      cgwDist δ Ω NX NX' + cgwDist δ Ω NY NY' := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hbdX := cgwDist_perturb_le_multiplicative hΩ.delta_pos hΩ.isConeKernel NX μX' hε hXlb hXub
  have hbdY := cgwDist_perturb_le_multiplicative hΩ.delta_pos hΩ.isConeKernel NY μY' hε hYlb hYub
  linarith

/-- **Proposition 7 (`\label{prop:GW_not_robust}`, `CGW_arXiv_revised.tex:1222-1227`)**:
for any `f : ℝ → ℝ` monotone on `[0, ∞)` with `f 0 = 0` and any `ε > 0`, there exist probability
measure networks `NX, NY` and `ε`-TV-close probability perturbations `NX' = NX.withMeasure μX'` and
`NY' = NY.withMeasure μY'` such that `|gwDist 2 NX NY - gwDist 2 NX' NY'| ≥ f ε`. -/
theorem gwDist_not_robust {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_zero : f 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (NX : MeasureNetwork.{0}) (NY : MeasureNetwork.{0})
      (μX' : Measure NX.Carrier) (μY' : Measure NY.Carrier)
      (_ : IsFiniteMeasure μX') (_ : IsFiniteMeasure μY'),
      NX.IsProbability ∧ NY.IsProbability ∧
      (NX.withMeasure μX').IsProbability ∧ (NY.withMeasure μY').IsProbability ∧
      tvDist NX.μ (NX.withMeasure μX').μ ≤ ε ∧
      tvDist NY.μ (NY.withMeasure μY').μ ≤ ε ∧
      f ε ≤ |gwDist 2 NX NY - gwDist 2 (NX.withMeasure μX') (NY.withMeasure μY')| := by
  let η : ℝ := min (ε / 4) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  have hη_le_eps : 2 * η ≤ ε := by linarith [min_le_left (ε / 4) (1 / 2)]
  have h1η_pos : 0 < 1 - η := by linarith
  have hf_nn : 0 ≤ f ε := hf_zero ▸ hf_mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hε.le) hε.le
  let d01 : ℝ := Real.sqrt (2 / ((1 - η) * η)) * f ε
  have hd01_nn : 0 ≤ d01 := mul_nonneg (Real.sqrt_nonneg _) hf_nn
  let ωX : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = p.2 then 0 else d01
  let NX : MeasureNetwork.{0} :=
    { Carrier := Fin 2
      μ := Measure.dirac 0
      ω := ωX
      measurable_ω := measurable_of_finite ωX
      nonneg_ω := fun p ↦ by dsimp only [ωX]; split_ifs <;> linarith
      bdd_ω := ⟨d01, fun p ↦ by dsimp only [ωX]; split_ifs <;> linarith⟩ }
  let NY : MeasureNetwork.{0} :=
    { Carrier := PUnit
      μ := Measure.dirac PUnit.unit
      ω := fun _ ↦ 0
      measurable_ω := measurable_const
      nonneg_ω := fun _ ↦ le_rfl
      bdd_ω := ⟨0, fun _ ↦ le_rfl⟩ }
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (1 - η)
  let c₁ : ℝ≥0∞ := ENNReal.ofReal η
  let μX' : Measure (Fin 2) := c₀ • Measure.dirac 0 + c₁ • Measure.dirac 1
  have hμX'_prob : IsProbabilityMeasure μX' := ⟨by
    simp only [μX', c₀, c₁, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add h1η_pos.le hη_pos.le]
    norm_num⟩
  let μY' : Measure PUnit := Measure.dirac PUnit.unit
  have hNX_prob : NX.IsProbability := by
    rw [MeasureNetwork.isProbability_iff]
    infer_instance
  have hNY_prob : NY.IsProbability := by
    rw [MeasureNetwork.isProbability_iff]
    infer_instance
  have hNX'_prob : (NX.withMeasure μX').IsProbability := by
    rw [MeasureNetwork.isProbability_iff, MeasureNetwork.withMeasure_μ]
    exact hμX'_prob
  have hNY'_prob : (NY.withMeasure μY').IsProbability := hNY_prob
  have htvX : tvDist NX.μ (NX.withMeasure μX').μ ≤ ε := by
    rw [MeasureNetwork.withMeasure_μ]
    change tvDist (Measure.dirac (0 : Fin 2)) μX' ≤ ε
    rw [tvDist_dirac_left (0 : Fin 2)]
    have hμX'0 : μX'.real {0} = 1 - η := by
      simp only [Measure.real_def, μX', c₀, c₁, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton (0 : Fin 2)),
        mem_singleton_iff, indicator_of_mem, Pi.one_apply, mul_one]
      rw [indicator_of_notMem (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero,
        ENNReal.toReal_ofReal h1η_pos.le]
    linarith
  have htvY : tvDist NY.μ (NY.withMeasure μY').μ ≤ ε := by
    rw [MeasureNetwork.withMeasure_μ, show (NY.μ : Measure PUnit) = μY' from rfl, tvDist_self]
    exact hε.le
  have hgw0 : gwDist 2 NX NY = 0 := by
    rw [gwDist_def]
    have hed := TauCeti.gromovWassersteinEDist_dirac_right (μ := NX.μ) (ωX := NX.ω)
      PUnit.unit NY.ω 2
    have hdir : NX.μ.prod NX.μ = Measure.dirac ((0 : Fin 2), (0 : Fin 2)) :=
      Measure.dirac_prod_dirac
    have hel : eLpNorm (fun q : Fin 2 × Fin 2 ↦ edist (NX.ω q) (NY.ω (PUnit.unit, PUnit.unit)))
        2 (NX.μ.prod NX.μ) = 0 := by
      rw [hdir, eLpNorm_eq_zero_iff two_ne_zero, Filter.EventuallyEq, ae_iff]
      have hsub : {q : Fin 2 × Fin 2 |
          ¬edist (NX.ω q) (NY.ω (PUnit.unit, PUnit.unit)) = (0 : Fin 2 × Fin 2 → ℝ≥0∞) q} ⊆
          ({((0 : Fin 2), (0 : Fin 2))} : Set (Fin 2 × Fin 2))ᶜ := fun q hq h0 ↦
        hq (by simp [Set.mem_singleton_iff.1 h0, NX, NY, ωX])
      exact measure_mono_null hsub (by simp)
    rw [show NY.μ = Measure.dirac PUnit.unit from rfl, hed, hel, ENNReal.toReal_zero, mul_zero]
  have hgw1 : gwDist 2 (NX.withMeasure μX') (NY.withMeasure μY') = f ε := by
    have _ := hμX'_prob
    rw [gwDist_def]
    change (1 / 2 : ℝ) * (TauCeti.gromovWassersteinEDist 2 μX' NX.ω
      (Measure.dirac PUnit.unit) NY.ω).toReal = f ε
    have hed := TauCeti.gromovWassersteinEDist_dirac_right (μ := μX') (ωX := NX.ω)
      PUnit.unit NY.ω 2
    rw [hed]
    let g : Fin 2 × Fin 2 → ℝ≥0∞ := fun q ↦ edist (NX.ω q) (NY.ω (PUnit.unit, PUnit.unit))
    have hg_m : Measurable g := measurable_of_finite g
    have hrpow := TauCeti.eLpNorm_rpow_eq_lintegral (p := (2 : ℝ≥0∞)) (μ := μX'.prod μX') (f := g)
      two_ne_zero ENNReal.ofNat_ne_top hg_m.aemeasurable
    simp only [ENNReal.toReal_ofNat] at hrpow
    have hlint_μX' : ∀ φ : Fin 2 → ℝ≥0∞, ∫⁻ x, φ x ∂μX' = c₀ * φ 0 + c₁ * φ 1 := fun φ ↦ by
      dsimp only [μX']
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac 0 φ, lintegral_dirac 1 φ, smul_eq_mul, smul_eq_mul]
    have hg_sq : ∀ q : Fin 2 × Fin 2, g q ^ (2 : ℝ) =
        if q.1 = q.2 then 0 else ENNReal.ofReal (d01 ^ 2) := fun q ↦ by
      dsimp only [g, NX, NY, ωX]
      split_ifs with h
      · simp
      · rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hd01_nn,
          ENNReal.ofReal_rpow_of_nonneg hd01_nn zero_le_two, Real.rpow_two]
    have hl_eq : eLpNorm g 2 (μX'.prod μX') ^ (2 : ℝ) = ENNReal.ofReal ((2 * f ε) ^ 2) := by
      rw [hrpow, lintegral_prod _ (measurable_of_finite _).aemeasurable]
      simp_rw [hg_sq, hlint_μX']
      have h01 : ((0 : Fin 2) = 1) = False := eq_false (by decide)
      have h10 : ((1 : Fin 2) = 0) = False := eq_false (by decide)
      simp only [h01, h10, ↓reduceIte, mul_zero, zero_add, add_zero]
      have hsum_eq :
          c₀ * (c₁ * ENNReal.ofReal (d01 ^ 2)) + c₁ * (c₀ * ENNReal.ofReal (d01 ^ 2)) =
            (2 : ℝ≥0∞) * c₀ * c₁ * ENNReal.ofReal (d01 ^ 2) := by ring
      rw [hsum_eq]
      have harith : (2 : ℝ≥0∞) * c₀ * c₁ * ENNReal.ofReal (d01 ^ 2) =
          ENNReal.ofReal (2 * ((1 - η) * η) * d01 ^ 2) := by
        dsimp only [c₀, c₁]
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        ring_nf
      rw [harith]
      congr 1
      dsimp only [d01]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hprod_ne : (1 - η) * η ≠ 0 := (mul_pos h1η_pos hη_pos).ne'
      calc 2 * ((1 - η) * η) * (2 / ((1 - η) * η) * f ε ^ 2)
          = 4 * (((1 - η) * η) * ((1 - η) * η)⁻¹) * f ε ^ 2 := by ring
        _ = (2 * f ε) ^ 2 := by rw [mul_inv_cancel₀ hprod_ne]; ring
    have hsq_toReal : (eLpNorm g 2 (μX'.prod μX')).toReal ^ 2 = (2 * f ε) ^ 2 := by
      rw [← Real.rpow_two, ENNReal.toReal_rpow, hl_eq, ENNReal.toReal_ofReal (sq_nonneg _)]
    have h_toReal : (eLpNorm g 2 (μX'.prod μX')).toReal = 2 * f ε :=
      (pow_left_inj₀ ENNReal.toReal_nonneg (by positivity) two_ne_zero).1 hsq_toReal
    change (1 / 2 : ℝ) * (eLpNorm g 2 (μX'.prod μX')).toReal = f ε
    rw [h_toReal]
    ring
  refine ⟨NX, NY, μX', μY', inferInstance, inferInstance, hNX_prob, hNY_prob,
    hNX'_prob, hNY'_prob, htvX, htvY, ?_⟩
  rw [hgw0, hgw1, zero_sub, abs_neg, abs_of_nonneg hf_nn]

end Papers.arxiv_2508_10888
