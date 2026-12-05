module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh Vishnu Avhad, Ananya Lahiri,
   Sudheesh K. Kattumannil, "On testing the class of symmetry using entropy characterization and
   empirical likelihood approach", arXiv:2505.08565, https://arxiv.org/abs/2505.08565. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.08565/README.md.
-/

public import Papers.arxiv_2505_08565.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Quantile

/-!
# Departure Measure Identities and Kernel Expectations

Integral, order-moment, and $U$-statistic kernel expectation identities for the symmetry departure
measure $\Delta = \Delta_1 - \Delta_2$ in Section 3 of Avhad, Lahiri, and Kattumannil
(`arXiv:2505.08565`), proved under standard Lean axioms.

## Main declarations

- `departureDelta1_eq_integral`, `departureDelta2_eq_integral`: representation of $\Delta_1$ and
  $\Delta_2$ via weighted first and second power moments of $F(x)$ and $\bar{F}(x)$
  (`\label{delta1}`, `\label{delta2}`).
- `departureDelta1_eq_expectation_max`, `departureDelta2_eq_expectation_min`: representation of
  $\Delta_1$ and $\Delta_2$ as differences of expected sample maxima and minima of sizes $2$ and
  $3$ (`\label{delta1}`, `\label{delta2}`).
- `integral_max_add_min_two`, `departureDelta_eq_uStatMean_asym`, `departureDelta_eq_uStatMean`:
  reduction of $\Delta$ to $\mathbb{E}[h^*(X_1, X_2, X_3)]$ and $\mathbb{E}[h(X_1, X_2, X_3)]$
  (`\label{max}`, `\label{deltafinal}`, `\label{h}`).

## Source correspondence

- `departureDelta1_eq_integral`, `departureDelta1_eq_expectation_max`: Section 3 (`\label{delta1}`,
  lines 286–295).
- `departureDelta2_eq_integral`, `departureDelta2_eq_expectation_min`: Section 3 (`\label{delta2}`,
  lines 297–306).
- `integral_max_add_min_two`, `departureDelta_eq_uStatMean_asym`: Section 3 (`\label{delta}`,
  `\label{max}`, `\label{deltafinal}`, lines 308–326).
- `departureDelta_eq_uStatMean`: Section 3 (`\label{h}`, line 334).

## Formalization notes

None for the departure measure and kernel expectation identities in lines 286–334.
-/

public section

namespace Papers.arxiv_2505_08565

open MeasureTheory ProbabilityTheory Set

section DepartureIdentities

private lemma measurable_cdf (μ : Measure ℝ) : Measurable (cdf μ) := by
  have heq : (cdf μ : ℝ → ℝ) = fun x ↦ 1 - survivalFun μ x := by
    ext x; rw [survivalFun_def]; ring
  rw [heq]; exact measurable_const.sub (measurable_survivalFun μ)

private lemma measure_Ici_eq_Ioi_of_nullSingleton (μ : Measure ℝ) [NullSingletonClass μ]
    (x : ℝ) : μ (Ici x) = μ (Ioi x) := by
  rw [← Ioi_union_left, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl x))
    (measurableSet_singleton x), measure_singleton, add_zero]

private lemma measure_Iio_eq_Iic_of_nullSingleton (μ : Measure ℝ) [NullSingletonClass μ]
    (x : ℝ) : μ (Iio x) = μ (Iic x) := by
  rw [← Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl x))
    (measurableSet_singleton x), measure_singleton, add_zero]

private lemma measure_eq_zero_of_real_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : Set ℝ} (hs : μ.real s = 0) : μ s = 0 := by
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hs
  exact hs.resolve_right (measure_ne_top μ s)

private lemma integral_quantile_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ t in Ioo (0 : ℝ) 1, f (μ.quantile t) = ∫ u, f u ∂μ := by
  have hmp := Measure.measurePreserving_quantile μ
  have h := (integral_map (μ := volume.restrict (Ioo (0 : ℝ) 1))
    hmp.measurable.aemeasurable hf.aestronglyMeasurable).symm
  rwa [hmp.map_eq] at h

private lemma integral_Iic_cdf_eq_half_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (x : ℝ) :
    ∫ u in Iic x, cdf μ u ∂μ = (1 / 2 : ℝ) * (cdf μ x) ^ 2 := by
  have hm_ind : Measurable (fun u : ℝ ↦ (Iic x).indicator (fun _ ↦ (1 : ℝ)) u * cdf μ u) :=
    (measurable_const.indicator measurableSet_Iic).mul (measurable_cdf μ)
  rw [← integral_indicator measurableSet_Iic]
  have hid_eq : (Iic x).indicator (cdf μ) =
      fun u : ℝ ↦ (Iic x).indicator (fun _ ↦ (1 : ℝ)) u * cdf μ u := by
    ext u; by_cases hu : u ∈ Iic x <;> simp [hu]
  rw [hid_eq, ← integral_quantile_eq hm_ind]
  have hae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      (Iic x).indicator (fun _ ↦ (1 : ℝ)) (μ.quantile t) * cdf μ (μ.quantile t) =
        (Ioc (0 : ℝ) (cdf μ x)).indicator (fun y ↦ y) t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Measure.cdf_quantile_of_noAtoms μ ht.1 ht.2]
    by_cases htx : t ≤ cdf μ x
    · have hqx : μ.quantile t ∈ Iic x := (Measure.quantile_le_iff μ ht.1 ht.2).mpr htx
      simp [hqx, show t ∈ Ioc (0 : ℝ) (cdf μ x) from ⟨ht.1, htx⟩]
    · have hqx : μ.quantile t ∉ Iic x := by
        simpa [mem_Iic, Measure.quantile_le_iff μ ht.1 ht.2] using htx
      simp [hqx, show t ∉ Ioc (0 : ℝ) (cdf μ x) from fun h ↦ htx h.2]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hinter : Ioc (0 : ℝ) (cdf μ x) ∩ Ioo (0 : ℝ) 1 =ᵐ[volume] Ioc (0 : ℝ) (cdf μ x) := by
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (1 : ℝ)))] with t ht
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1, lt_of_le_of_ne (h.2.trans (cdf_le_one μ x)) ht⟩⟩
  rw [Measure.restrict_congr_set hinter, ← intervalIntegral.integral_of_le (cdf_nonneg μ x),
    integral_id]
  ring

private lemma integral_Ici_survivalFun_eq_half_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (x : ℝ) :
    ∫ u in Ici x, survivalFun μ u ∂μ = (1 / 2 : ℝ) * (survivalFun μ x) ^ 2 := by
  have hint_cdf : Integrable (cdf μ) μ :=
    Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrable_const 1)
      (measurable_cdf μ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (cdf_nonneg μ u)]; exact cdf_le_one μ u)
  have h1 : ∫ u in Ici x, (1 : ℝ) ∂μ = survivalFun μ x := by
    rw [integral_const, Measure.real, Measure.restrict_apply_univ,
      measure_Ici_eq_Ioi_of_nullSingleton, ← Measure.real,
      Measure.measureReal_Ioi_eq_one_sub_cdf, survivalFun_def, smul_eq_mul, mul_one]
  have h2 : ∫ u in Ici x, cdf μ u ∂μ = (1 / 2 : ℝ) - (1 / 2 : ℝ) * (cdf μ x) ^ 2 := by
    have hIci_ioi : ∫ u in Ici x, cdf μ u ∂μ = ∫ u in Ioi x, cdf μ u ∂μ := by
      have hdisj : Disjoint (Ioi x) {x} :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_irrefl x (h2 ▸ h1)
      rw [← Ioi_union_left, setIntegral_union hdisj (measurableSet_singleton x)
        hint_cdf.integrableOn hint_cdf.integrableOn,
        setIntegral_measure_zero _ (measure_singleton x), add_zero]
    have hsplit :
        (∫ u in Ici x, cdf μ u ∂μ) + (∫ u in Iic x, cdf μ u ∂μ) = ∫ u, cdf μ u ∂μ := by
      rw [hIci_ioi, ← setIntegral_union (Set.Ioi_disjoint_Iic le_rfl) measurableSet_Iic
        hint_cdf.integrableOn hint_cdf.integrableOn, Ioi_union_Iic, setIntegral_univ]
    have htot : ∫ u, cdf μ u ∂μ = (1 / 2 : ℝ) := by
      rw [← integral_quantile_eq (measurable_cdf μ)]
      have hae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), cdf μ (μ.quantile t) = t := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall fun t ht ↦ Measure.cdf_quantile_of_noAtoms μ ht.1 ht.2
      rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, integral_id]
      norm_num
    linarith [integral_Iic_cdf_eq_half_sq (μ := μ) x]
  simp_rw [survivalFun_def]
  rw [integral_sub (integrableOn_const (hs := measure_ne_top μ _)) hint_cdf.integrableOn,
    h1, h2, survivalFun_def]
  ring

private lemma mul_condUpperDiff_id {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (u : ℝ) :
    (survivalFun μ u * cdf μ u) * condUpperDiff μ id u =
      cdf μ u * ∫ x in Ici u, (x - u) ∂μ := by
  rw [condUpperDiff_def]; dsimp only [id_eq]
  rcases eq_or_ne (survivalFun μ u) 0 with hS | hS
  · have hIci0 : μ (Ici u) = 0 := by
      rw [measure_Ici_eq_Ioi_of_nullSingleton]
      exact measure_eq_zero_of_real_eq_zero
        (by rw [Measure.measureReal_Ioi_eq_one_sub_cdf, ← survivalFun_def, hS])
    simp [hS, setIntegral_measure_zero _ hIci0]
  · rw [show (survivalFun μ u * cdf μ u) * ((survivalFun μ u)⁻¹ * ∫ x in Ici u, (x - u) ∂μ) =
        (survivalFun μ u * (survivalFun μ u)⁻¹) * (cdf μ u * ∫ x in Ici u, (x - u) ∂μ) by ring,
      mul_inv_cancel₀ hS, one_mul]

private lemma mul_condLowerDiff_id {μ : Measure ℝ} [IsProbabilityMeasure μ] (u : ℝ) :
    (survivalFun μ u * cdf μ u) * condLowerDiff μ id u =
      survivalFun μ u * ∫ x in Iic u, (u - x) ∂μ := by
  rw [condLowerDiff_def]; dsimp only [id_eq]
  rcases eq_or_ne (cdf μ u) 0 with hF | hF
  · have hIic0 : μ (Iic u) = 0 :=
      measure_eq_zero_of_real_eq_zero (by rw [← cdf_eq_real, hF])
    simp [hF, setIntegral_measure_zero _ hIic0]
  · rw [show (survivalFun μ u * cdf μ u) * ((cdf μ u)⁻¹ * ∫ x in Iic u, (u - x) ∂μ) =
        (cdf μ u * (cdf μ u)⁻¹) * (survivalFun μ u * ∫ x in Iic u, (u - x) ∂μ) by ring,
      mul_inv_cancel₀ hF, one_mul]

private lemma integrable_mul_bounded {μ : Measure ℝ} (hint : Integrable id μ)
    {b : ℝ → ℝ} (hbm : Measurable b) (hb : ∀ x, |b x| ≤ 1) :
    Integrable (fun x ↦ x * b x) μ := by
  refine hint.norm.mono' (measurable_id.mul hbm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg x) (hb x)

private lemma integrable_prod_ind_mul {μ : Measure ℝ} {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {b : ℝ → ℝ} (hbm : Measurable b) (hb : ∀ x, |b x| ≤ 1) {c : ℝ × ℝ → ℝ} (hcm : Measurable c)
    (hc : Integrable c (μ.prod μ)) :
    Integrable (fun p : ℝ × ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) p * b p.1 * c p) (μ.prod μ) := by
  refine hc.norm.mono'
    (((measurable_const.indicator hS).mul (hbm.comp measurable_fst)).mul hcm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |S.indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := by by_cases hp : p ∈ S <;> simp [hp]
  calc |S.indicator (fun _ ↦ (1 : ℝ)) p| * |b p.1| * |c p|
      ≤ 1 * 1 * |c p| := by gcongr; exact hb p.1
    _ = |c p| := by ring

/-- First departure component identity (`\label{delta1}`, line 292):
$\Delta_1(\mu) = \frac{3}{2}\int x F(x)^2\,d\mu(x) - \int u F(u)\,d\mu(u)$. -/
theorem departureDelta1_eq_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) :
    departureDelta1 μ =
      (3 / 2 : ℝ) * ∫ x, x * (cdf μ x) ^ 2 ∂μ - ∫ u, u * cdf μ u ∂μ := by
  let S : Set (ℝ × ℝ) := {q | q.1 ≤ q.2}
  let ind : ℝ × ℝ → ℝ := S.indicator fun _ ↦ 1
  have hcdf_abs : ∀ x, |cdf μ x| ≤ 1 :=
    fun x ↦ (abs_of_nonneg (cdf_nonneg μ x)).trans_le (cdf_le_one μ x)
  have hS : MeasurableSet S := (isClosed_le continuous_fst continuous_snd).measurableSet
  have hprod_r : Integrable (fun p : ℝ × ℝ ↦ ind p * cdf μ p.1 * p.2) (μ.prod μ) :=
    integrable_prod_ind_mul hS (measurable_cdf μ) hcdf_abs measurable_snd (hint.comp_snd (μ := μ))
  have hprod_l : Integrable (fun p : ℝ × ℝ ↦ ind p * cdf μ p.1 * p.1) (μ.prod μ) :=
    integrable_prod_ind_mul hS (measurable_cdf μ) hcdf_abs measurable_fst (hint.comp_fst (ν := μ))
  have hstep1 : departureDelta1 μ = ∫ u, cdf μ u * (∫ x in Ici u, (x - u) ∂μ) ∂μ := by
    rw [departureDelta1_def, genCumulResidualEntropy_def]
    exact integral_congr_ae (Filter.Eventually.of_forall mul_condUpperDiff_id)
  have hstep2 : ∀ u : ℝ, cdf μ u * (∫ x in Ici u, (x - u) ∂μ) =
      (∫ x, ind (u, x) * cdf μ u * x ∂μ) - (∫ x, ind (u, x) * cdf μ u * u ∂μ) := fun u ↦ by
    have hint_ici : IntegrableOn (fun x : ℝ ↦ x) (Ici u) μ := hint.integrableOn
    rw [integral_sub hint_ici (integrableOn_const (hs := measure_ne_top μ _)), mul_sub,
      ← integral_const_mul, ← integral_const_mul, ← integral_indicator measurableSet_Ici,
      ← integral_indicator measurableSet_Ici]
    congr 1 <;> refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_) <;>
      by_cases hux : u ≤ x <;> simp [ind, S, hux]
  have hterm_r :
      (∫ u, (∫ x, ind (u, x) * cdf μ u * x ∂μ) ∂μ) = (1 / 2 : ℝ) * ∫ x, x * (cdf μ x) ^ 2 ∂μ := by
    rw [integral_integral_swap (f := fun u x : ℝ ↦ ind (u, x) * cdf μ u * x) hprod_r]
    have hinner : ∀ x : ℝ,
        (∫ u, ind (u, x) * cdf μ u * x ∂μ) = (1 / 2 : ℝ) * (x * (cdf μ x) ^ 2) := fun x ↦ by
      have heq : (fun u ↦ ind (u, x) * cdf μ u * x) = fun u ↦ x * (Iic x).indicator (cdf μ) u := by
        ext u; by_cases hux : u ≤ x <;> simp [ind, S, hux, mul_comm]
      rw [heq, integral_const_mul, integral_indicator measurableSet_Iic,
        integral_Iic_cdf_eq_half_sq]; ring
    simp_rw [hinner, integral_const_mul]
  have hterm_l : (∫ u, (∫ x, ind (u, x) * cdf μ u * u ∂μ) ∂μ) =
      (∫ u, u * cdf μ u ∂μ) - (∫ u, u * (cdf μ u) ^ 2 ∂μ) := by
    have hinner : ∀ u : ℝ,
        (∫ x, ind (u, x) * cdf μ u * u ∂μ) = u * cdf μ u - u * (cdf μ u) ^ 2 := fun u ↦ by
      have hid : (fun x ↦ ind (u, x) * cdf μ u * u) = (Ici u).indicator (fun _ ↦ cdf μ u * u) := by
        ext x; by_cases hux : u ≤ x <;> simp [ind, S, hux]
      rw [hid, integral_indicator measurableSet_Ici, integral_const, Measure.real,
        Measure.restrict_apply_univ, measure_Ici_eq_Ioi_of_nullSingleton, ← Measure.real,
        Measure.measureReal_Ioi_eq_one_sub_cdf, smul_eq_mul]; ring
    have hsub := integral_sub (integrable_mul_bounded hint (measurable_cdf μ) hcdf_abs)
      (integrable_mul_bounded hint ((measurable_cdf μ).pow_const 2) fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [cdf_nonneg μ x, cdf_le_one μ x])
    exact (integral_congr_ae (Filter.Eventually.of_forall hinner)).trans hsub
  have hsub := integral_sub hprod_r.integral_prod_left hprod_l.integral_prod_left
  rw [hstep1]
  exact (integral_congr_ae (Filter.Eventually.of_forall hstep2)).trans
    (hsub.trans (by rw [hterm_r, hterm_l]; ring))

/-- Second departure component identity (`\label{delta2}`, line 303):
$\Delta_2(\mu) = \int u \bar{F}(u)\,d\mu(u) - \frac{3}{2}\int x \bar{F}(x)^2\,d\mu(x)$. -/
theorem departureDelta2_eq_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) :
    departureDelta2 μ =
      ∫ u, u * survivalFun μ u ∂μ - (3 / 2 : ℝ) * ∫ x, x * (survivalFun μ x) ^ 2 ∂μ := by
  let S : Set (ℝ × ℝ) := {q | q.2 ≤ q.1}
  let ind : ℝ × ℝ → ℝ := S.indicator fun _ ↦ 1
  have hsurv_abs : ∀ x, |survivalFun μ x| ≤ 1 :=
    fun x ↦ (abs_of_nonneg (survivalFun_nonneg μ x)).trans_le (survivalFun_le_one μ x)
  have hS : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  have hprod_l : Integrable (fun p : ℝ × ℝ ↦ ind p * survivalFun μ p.1 * p.1) (μ.prod μ) :=
    integrable_prod_ind_mul hS (measurable_survivalFun μ) hsurv_abs measurable_fst
      (hint.comp_fst (ν := μ))
  have hprod_r : Integrable (fun p : ℝ × ℝ ↦ ind p * survivalFun μ p.1 * p.2) (μ.prod μ) :=
    integrable_prod_ind_mul hS (measurable_survivalFun μ) hsurv_abs measurable_snd
      (hint.comp_snd (μ := μ))
  have hstep1 : departureDelta2 μ = ∫ u, survivalFun μ u * (∫ x in Iic u, (u - x) ∂μ) ∂μ := by
    rw [departureDelta2_def, genCumulEntropy_def]
    exact integral_congr_ae (Filter.Eventually.of_forall mul_condLowerDiff_id)
  have hstep2 : ∀ u : ℝ, survivalFun μ u * (∫ x in Iic u, (u - x) ∂μ) =
      (∫ x, ind (u, x) * survivalFun μ u * u ∂μ) -
        (∫ x, ind (u, x) * survivalFun μ u * x ∂μ) := fun u ↦ by
    have hint_iic : IntegrableOn (fun x : ℝ ↦ x) (Iic u) μ := hint.integrableOn
    rw [integral_sub (integrableOn_const (hs := measure_ne_top μ _)) hint_iic, mul_sub,
      ← integral_const_mul, ← integral_const_mul, ← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Iic]
    congr 1 <;> refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_) <;>
      by_cases hxu : x ≤ u <;> simp [ind, S, hxu]
  have hterm_l : (∫ u, (∫ x, ind (u, x) * survivalFun μ u * u ∂μ) ∂μ) =
      (∫ u, u * survivalFun μ u ∂μ) - (∫ u, u * (survivalFun μ u) ^ 2 ∂μ) := by
    have hinner : ∀ u : ℝ,
        (∫ x, ind (u, x) * survivalFun μ u * u ∂μ) =
          u * survivalFun μ u - u * (survivalFun μ u) ^ 2 := fun u ↦ by
      have hid : (fun x ↦ ind (u, x) * survivalFun μ u * u) =
          (Iic u).indicator (fun _ ↦ survivalFun μ u * u) := by
        ext x; by_cases hxu : x ≤ u <;> simp [ind, S, hxu]
      rw [hid, integral_indicator measurableSet_Iic, integral_const, Measure.real,
        Measure.restrict_apply_univ, ← Measure.real, ← cdf_eq_real, smul_eq_mul,
        survivalFun_def]; ring
    have hsub := integral_sub (integrable_mul_bounded hint (measurable_survivalFun μ) hsurv_abs)
      (integrable_mul_bounded hint ((measurable_survivalFun μ).pow_const 2) fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [survivalFun_nonneg μ x, survivalFun_le_one μ x])
    exact (integral_congr_ae (Filter.Eventually.of_forall hinner)).trans hsub
  have hterm_r : (∫ u, (∫ x, ind (u, x) * survivalFun μ u * x ∂μ) ∂μ) =
      (1 / 2 : ℝ) * ∫ x, x * (survivalFun μ x) ^ 2 ∂μ := by
    rw [integral_integral_swap (f := fun u x : ℝ ↦ ind (u, x) * survivalFun μ u * x) hprod_r]
    have hinner : ∀ x : ℝ,
        (∫ u, ind (u, x) * survivalFun μ u * x ∂μ) =
          (1 / 2 : ℝ) * (x * (survivalFun μ x) ^ 2) := fun x ↦ by
      have heq : (fun u ↦ ind (u, x) * survivalFun μ u * x) =
          fun u ↦ x * (Ici x).indicator (survivalFun μ) u := by
        ext u; by_cases hxu : x ≤ u <;> simp [ind, S, hxu, mul_comm]
      rw [heq, integral_const_mul, integral_indicator measurableSet_Ici,
        integral_Ici_survivalFun_eq_half_sq (μ := μ)]; ring
    simp_rw [hinner, integral_const_mul]
  have hsub := integral_sub hprod_l.integral_prod_left hprod_r.integral_prod_left
  rw [hstep1]
  exact (integral_congr_ae (Filter.Eventually.of_forall hstep2)).trans
    (hsub.trans (by rw [hterm_l, hterm_r]; ring))

private lemma measure_prod_diag_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  simp [measure_singleton]

private lemma union_lt_gt_ae_univ (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    ({p : ℝ × ℝ | p.2 < p.1} ∪ {p : ℝ × ℝ | p.1 < p.2} : Set (ℝ × ℝ)) =ᵐ[μ.prod μ] univ := by
  filter_upwards [compl_mem_ae_iff.mpr measure_prod_diag_eq_zero] with p hp
  simp only [mem_compl_iff, mem_ofPred_eq] at hp
  exact ⟨fun _ ↦ mem_univ p, fun _ ↦ (lt_or_gt_of_ne hp).symm⟩

private lemma integral_symm2_of_regions {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : ℝ × ℝ → ℝ} (hg_sym : ∀ p : ℝ × ℝ, g p = g p.swap) (hg_int : Integrable g (μ.prod μ))
    (E₁ E₂ : Set (ℝ × ℝ)) (hE₂ : MeasurableSet E₂)
    (hdisj : Disjoint E₁ E₂) (huniv : E₁ ∪ E₂ =ᵐ[μ.prod μ] univ)
    (hswap : Prod.swap ⁻¹' E₁ = E₂) :
    ∫ p : ℝ × ℝ, g p ∂(μ.prod μ) = 2 * ∫ p in E₁, g p ∂(μ.prod μ) := by
  rw [← setIntegral_univ, ← setIntegral_congr_set huniv,
    setIntegral_union hdisj hE₂ hg_int.integrableOn hg_int.integrableOn]
  have hI₂ : ∫ p in E₂, g p ∂(μ.prod μ) = ∫ p in E₁, g p ∂(μ.prod μ) := by
    have hmp := Measure.measurePreserving_swap (μ := μ) (ν := μ)
    rw [← hswap, ← hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding g E₁]
    exact setIntegral_congr_fun (hswap ▸ hE₂) fun p _ ↦ hg_sym p
  rw [hI₂, two_mul]

private lemma integral_max_fin_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) :
    ∫ x : Fin 2 → ℝ, max (x 0) (x 1) ∂(Measure.pi fun _ ↦ μ) = 2 * ∫ x, x * cdf μ x ∂μ := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hmp := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ)
  rw [show (fun x : Fin 2 → ℝ ↦ max (x 0) (x 1)) = fun x ↦ max (e x).1 (e x).2 from rfl,
    hmp.integral_comp' (g := fun p : ℝ × ℝ ↦ max p.1 p.2)]
  have hE₁ : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  rw [integral_symm2_of_regions (fun p ↦ max_comm p.1 p.2)
    ((hint.comp_fst (ν := μ)).sup (hint.comp_snd (μ := μ)))
    {p : ℝ × ℝ | p.2 < p.1} {p : ℝ × ℝ | p.1 < p.2}
    (isOpen_lt continuous_fst continuous_snd).measurableSet
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (mem_ofPred_eq.mp h1) (mem_ofPred_eq.mp h2))
    (union_lt_gt_ae_univ μ) rfl]
  congr 1
  rw [setIntegral_congr_fun hE₁ (fun _ hp ↦ max_eq_left (le_of_lt hp)), ← integral_indicator hE₁,
    integral_prod (fun p : ℝ × ℝ ↦ {q : ℝ × ℝ | q.2 < q.1}.indicator (fun q ↦ q.1) p)
      ((hint.comp_fst (ν := μ)).indicator hE₁)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_); dsimp only
  have hid : (fun b ↦ {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p : ℝ × ℝ ↦ p.1) (a, b)) =
      (Iio a).indicator (fun _ ↦ a) := by ext b; by_cases hba : b < a <;> simp [hba]
  rw [hid, integral_indicator measurableSet_Iio, integral_const, Measure.real,
    Measure.restrict_apply_univ, measure_Iio_eq_Iic_of_nullSingleton, ← Measure.real,
    ← cdf_eq_real, smul_eq_mul, mul_comm]

private lemma integral_min_fin_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) :
    ∫ x : Fin 2 → ℝ, min (x 0) (x 1) ∂(Measure.pi fun _ ↦ μ) =
      2 * ∫ x, x * survivalFun μ x ∂μ := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hmp := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ)
  rw [show (fun x : Fin 2 → ℝ ↦ min (x 0) (x 1)) = fun x ↦ min (e x).1 (e x).2 from rfl,
    hmp.integral_comp' (g := fun p : ℝ × ℝ ↦ min p.1 p.2)]
  have hE₁ : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    (isOpen_lt continuous_fst continuous_snd).measurableSet
  have huniv : ({p : ℝ × ℝ | p.1 < p.2} ∪ {p : ℝ × ℝ | p.2 < p.1} : Set (ℝ × ℝ)) =ᵐ[μ.prod μ]
      univ := by rw [Set.union_comm]; exact union_lt_gt_ae_univ μ
  rw [integral_symm2_of_regions (fun p ↦ min_comm p.1 p.2)
    ((hint.comp_fst (ν := μ)).inf (hint.comp_snd (μ := μ)))
    {p : ℝ × ℝ | p.1 < p.2} {p : ℝ × ℝ | p.2 < p.1}
    (isOpen_lt continuous_snd continuous_fst).measurableSet
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (mem_ofPred_eq.mp h1) (mem_ofPred_eq.mp h2))
    huniv rfl]
  congr 1
  rw [setIntegral_congr_fun hE₁ (fun _ hp ↦ min_eq_left (le_of_lt hp)), ← integral_indicator hE₁,
    integral_prod (fun p : ℝ × ℝ ↦ {q : ℝ × ℝ | q.1 < q.2}.indicator (fun q ↦ q.1) p)
      ((hint.comp_fst (ν := μ)).indicator hE₁)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_); dsimp only
  have hid : (fun b ↦ {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p : ℝ × ℝ ↦ p.1) (a, b)) =
      (Ioi a).indicator (fun _ ↦ a) := by ext b; by_cases hab : a < b <;> simp [hab]
  rw [hid, integral_indicator measurableSet_Ioi, integral_const, Measure.real,
    Measure.restrict_apply_univ, ← Measure.real, Measure.measureReal_Ioi_eq_one_sub_cdf,
    ← survivalFun_def, smul_eq_mul, mul_comm]

private lemma measure_pi3_pair_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {i j : Fin 3} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin 3 ↦ μ) {x : Fin 3 → ℝ | x i = x j} = 0 := by
  let f : (Fin 3 → ℝ) → ℝ × ℝ := fun x ↦ (x i, x j)
  have hf_meas : Measurable f := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hf_map : (Measure.pi fun _ : Fin 3 ↦ μ).map f = μ.prod μ := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    have hpre : f ⁻¹' (s ×ˢ t) =
        univ.pi (fun k : Fin 3 ↦ if k = i then s else if k = j then t else univ) := by
      ext x
      simp only [f, mem_preimage, mem_prod, mem_univ_pi]
      refine ⟨fun ⟨hxi, hxj⟩ k ↦ ?_, fun hk ↦
        ⟨by simpa using hk i, by simpa [hij.symm] using hk j⟩⟩
      split_ifs with hki hkj
      · subst hki; exact hxi
      · subst hkj; exact hxj
      · exact mem_univ _
    rw [Measure.map_apply hf_meas (hs.prod ht), hpre, Measure.pi_pi]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.prod_univ_three, mul_comm]
  have hpre_diag : {x : Fin 3 → ℝ | x i = x j} = f ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
  rw [hpre_diag, ← Measure.map_apply hf_meas (measurableSet_eq_fun measurable_fst measurable_snd),
    hf_map, measure_prod_diag_eq_zero]

private lemma measure_pi3_union_diag_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    (Measure.pi fun _ : Fin 3 ↦ μ) ({x : Fin 3 → ℝ | x 0 = x 1} ∪
      {x : Fin 3 → ℝ | x 0 = x 2} ∪ {x : Fin 3 → ℝ | x 1 = x 2}) = 0 :=
  measure_union_null
    (measure_union_null (measure_pi3_pair_eq_zero (by decide : (0 : Fin 3) ≠ 1))
      (measure_pi3_pair_eq_zero (by decide : (0 : Fin 3) ≠ 2)))
    (measure_pi3_pair_eq_zero (by decide : (1 : Fin 3) ≠ 2))

private lemma integral_symm3_of_regions {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : (Fin 3 → ℝ) → ℝ} (hf_sym : IsSymmetricKernel f)
    (hf_int : Integrable f (Measure.pi fun _ : Fin 3 ↦ μ))
    (E₀ E₁ E₂ : Set (Fin 3 → ℝ)) (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (h01 : Disjoint E₀ E₁) (h02 : Disjoint E₀ E₂) (h12 : Disjoint E₁ E₂)
    (huniv : (E₀ ∪ E₁) ∪ E₂ =ᵐ[Measure.pi fun _ : Fin 3 ↦ μ] univ)
    (hswap1 : MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) (Equiv.swap 0 1) ⁻¹' E₀ = E₁)
    (hswap2 : MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) (Equiv.swap 0 2) ⁻¹' E₀ = E₂) :
    ∫ x : Fin 3 → ℝ, f x ∂(Measure.pi fun _ ↦ μ) =
      3 * ∫ x in E₀, f x ∂(Measure.pi fun _ ↦ μ) := by
  rw [← setIntegral_univ, ← setIntegral_congr_set huniv,
    setIntegral_union (Disjoint.union_left h02 h12) hE₂ hf_int.integrableOn hf_int.integrableOn,
    setIntegral_union h01 hE₁ hf_int.integrableOn hf_int.integrableOn]
  have hI₁ : ∫ x in E₁, f x ∂(Measure.pi fun _ ↦ μ) =
      ∫ x in E₀, f x ∂(Measure.pi fun _ ↦ μ) := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) (Equiv.swap (0 : Fin 3) 1)
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ μ) (Equiv.swap (0 : Fin 3) 1)
    rw [← hswap1, ← hmp.setIntegral_preimage_emb e.measurableEmbedding f E₀]
    refine setIntegral_congr_fun (hswap1 ▸ hE₁) fun x _ ↦ ?_
    have he : e x = x ∘ (Equiv.swap (0 : Fin 3) 1).symm := by ext i; fin_cases i <;> rfl
    exact (hf_sym (Equiv.swap (0 : Fin 3) 1).symm x).symm.trans (congrArg f he.symm)
  have hI₂ : ∫ x in E₂, f x ∂(Measure.pi fun _ ↦ μ) =
      ∫ x in E₀, f x ∂(Measure.pi fun _ ↦ μ) := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) (Equiv.swap (0 : Fin 3) 2)
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ μ) (Equiv.swap (0 : Fin 3) 2)
    rw [← hswap2, ← hmp.setIntegral_preimage_emb e.measurableEmbedding f E₀]
    refine setIntegral_congr_fun (hswap2 ▸ hE₂) fun x _ ↦ ?_
    have he : e x = x ∘ (Equiv.swap (0 : Fin 3) 2).symm := by ext i; fin_cases i <;> rfl
    exact (hf_sym (Equiv.swap (0 : Fin 3) 2).symm x).symm.trans (congrArg f he.symm)
  rw [hI₁, hI₂]
  ring

private lemma integrable_pi_eval {k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (i : Fin k) :
    Integrable (fun x : Fin k → ℝ ↦ x i) (Measure.pi fun _ ↦ μ) := by
  refine ⟨(measurable_pi_apply i).aestronglyMeasurable, ?_⟩
  have hmp := measurePreserving_eval (fun _ : Fin k ↦ μ) i
  have h : (∫⁻ a : Fin k → ℝ, ‖a i‖ₑ ∂Measure.pi fun _ ↦ μ) = ∫⁻ y : ℝ, ‖y‖ₑ ∂μ := by
    have hl := lintegral_map (μ := Measure.pi fun _ : Fin k ↦ μ) (f := fun y : ℝ ↦ ‖y‖ₑ)
      measurable_id.eNorm (measurable_pi_apply i)
    rw [hmp.map_eq] at hl
    exact hl.symm
  rw [HasFiniteIntegral, h]
  exact hint.2

private lemma isSymmetricKernel_max3 :
    IsSymmetricKernel (fun y : Fin 3 → ℝ ↦ max (max (y 0) (y 1)) (y 2)) := by
  intro e y
  have hmax : ∀ z : Fin 3 → ℝ,
      max (max (z 0) (z 1)) (z 2) = Finset.univ.sup' Finset.univ_nonempty z := fun z ↦ by
    refine le_antisymm
      (max_le (max_le (Finset.le_sup' z (Finset.mem_univ 0))
        (Finset.le_sup' z (Finset.mem_univ 1))) (Finset.le_sup' z (Finset.mem_univ 2)))
      (Finset.sup'_le _ _ fun i _ ↦ ?_)
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
  dsimp only
  rw [hmax (y ∘ e), hmax y]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' y (Finset.mem_univ (e i)))
    (Finset.sup'_le _ _ fun i _ ↦ ?_)
  have h := Finset.le_sup' (fun b ↦ y (e b)) (Finset.mem_univ (e.symm i))
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using h

private lemma isSymmetricKernel_min3 :
    IsSymmetricKernel (fun y : Fin 3 → ℝ ↦ min (min (y 0) (y 1)) (y 2)) := by
  intro e y
  have hmin : ∀ z : Fin 3 → ℝ,
      min (min (z 0) (z 1)) (z 2) = Finset.univ.inf' Finset.univ_nonempty z := fun z ↦ by
    refine le_antisymm (Finset.le_inf' _ _ fun i _ ↦ ?_)
      (le_min (le_min (Finset.inf'_le z (Finset.mem_univ 0))
        (Finset.inf'_le z (Finset.mem_univ 1))) (Finset.inf'_le z (Finset.mem_univ 2)))
    fin_cases i
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact min_le_right _ _
  dsimp only
  rw [hmin (y ∘ e), hmin y]
  refine le_antisymm (Finset.le_inf' _ _ fun i _ ↦ ?_)
    (Finset.le_inf' _ _ fun i _ ↦ Finset.inf'_le y (Finset.mem_univ (e i)))
  have h := Finset.inf'_le (fun b ↦ y (e b)) (Finset.mem_univ (e.symm i))
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using h

private lemma setIntegral_fin3_fst_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    ∫ x in {x : Fin 3 → ℝ | (x 0, x 1) ∈ S ∧ (x 0, x 2) ∈ S}, x 0 ∂(Measure.pi fun _ ↦ μ) =
      ∫ a, a * (μ.real {b : ℝ | (a, b) ∈ S}) ^ 2 ∂μ := by
  let E₀ : Set (Fin 3 → ℝ) := {x | (x 0, x 1) ∈ S ∧ (x 0, x 2) ∈ S}
  have hE₀ : MeasurableSet E₀ := by
    dsimp only [E₀]; rw [Set.ofPred_and]
    exact (hS.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).inter
      (hS.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 2)))
  let T : Set (ℝ × (Fin 2 → ℝ)) := {q | (q.1, q.2 0) ∈ S ∧ (q.1, q.2 1) ∈ S}
  have hT : MeasurableSet T := by
    dsimp only [T]; rw [Set.ofPred_and]
    exact (hS.preimage (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).inter
      (hS.preimage (measurable_fst.prodMk ((measurable_pi_apply 1).comp measurable_snd)))
  rw [← integral_indicator hE₀]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ μ) 0
  let g : ℝ × (Fin 2 → ℝ) → ℝ := T.indicator (fun q ↦ q.1)
  have hpush : (fun x : Fin 3 → ℝ ↦ E₀.indicator (fun y ↦ y 0) x) = fun x ↦ g (e x) := by
    ext x; by_cases hx : (x 0, x 1) ∈ S ∧ (x 0, x 2) ∈ S <;> simp [g, e, E₀, T, hx, Fin.tail]
  rw [hpush, hmp.integral_comp' (g := g),
    integral_prod g ((hint.comp_fst (ν := Measure.pi fun _ : Fin 2 ↦ μ)).indicator hT)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only
  have hid : (fun u : Fin 2 → ℝ ↦ g (a, u)) =
      (univ.pi fun _ : Fin 2 ↦ {b : ℝ | (a, b) ∈ S}).indicator (fun _ ↦ a) := by
    ext u; by_cases hu : (a, u 0) ∈ S ∧ (a, u 1) ∈ S <;> simp [g, T, hu, Fin.forall_fin_two]
  have hSa : MeasurableSet {b : ℝ | (a, b) ∈ S} :=
    hS.preimage (measurable_const.prodMk measurable_id)
  rw [hid, integral_indicator (MeasurableSet.univ_pi fun _ ↦ hSa), integral_const, Measure.real,
    Measure.restrict_apply_univ, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    smul_eq_mul, mul_comm]
  rw [← Measure.real]

private lemma ae_univ_strict_extrema3 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    (({x : Fin 3 → ℝ | x 1 < x 0 ∧ x 2 < x 0} ∪ {x | x 0 < x 1 ∧ x 2 < x 1}) ∪
        {x | x 0 < x 2 ∧ x 1 < x 2} =ᵐ[Measure.pi fun _ ↦ μ] univ) ∧
      (({x : Fin 3 → ℝ | x 0 < x 1 ∧ x 0 < x 2} ∪ {x | x 1 < x 0 ∧ x 1 < x 2}) ∪
        {x | x 2 < x 0 ∧ x 2 < x 1} =ᵐ[Measure.pi fun _ ↦ μ] univ) := by
  have hall : ∀ x : Fin 3 → ℝ, x 0 ≠ x 1 → x 0 ≠ x 2 → x 1 ≠ x 2 →
      (((x 1 < x 0 ∧ x 2 < x 0) ∨ (x 0 < x 1 ∧ x 2 < x 1)) ∨ (x 0 < x 2 ∧ x 1 < x 2)) ∧
      (((x 0 < x 1 ∧ x 0 < x 2) ∨ (x 1 < x 0 ∧ x 1 < x 2)) ∨ (x 2 < x 0 ∧ x 2 < x 1)) := by
    intro x h01 h02 h12
    rcases lt_or_gt_of_ne h01 with a01 | a10 <;> rcases lt_or_gt_of_ne h02 with a02 | a20 <;>
      rcases lt_or_gt_of_ne h12 with a12 | a21
    · exact ⟨Or.inr ⟨a02, a12⟩, Or.inl (Or.inl ⟨a01, a02⟩)⟩
    · exact ⟨Or.inl (Or.inr ⟨a01, a21⟩), Or.inl (Or.inl ⟨a01, a02⟩)⟩
    · exact absurd (a01.trans a12) (lt_asymm a20)
    · exact ⟨Or.inl (Or.inr ⟨a01, a21⟩), Or.inr ⟨a20, a21⟩⟩
    · exact ⟨Or.inr ⟨a02, a12⟩, Or.inl (Or.inr ⟨a10, a12⟩)⟩
    · exact absurd (a10.trans a02) (lt_asymm a21)
    · exact ⟨Or.inl (Or.inl ⟨a10, a20⟩), Or.inl (Or.inr ⟨a10, a12⟩)⟩
    · exact ⟨Or.inl (Or.inl ⟨a10, a20⟩), Or.inr ⟨a20, a21⟩⟩
  have hmem := compl_mem_ae_iff.mpr (measure_pi3_union_diag_eq_zero μ)
  refine ⟨?_, ?_⟩
  · filter_upwards [hmem] with x hx
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or] at hx
    exact ⟨fun _ ↦ mem_univ x, fun _ ↦ (hall x hx.1.1 hx.1.2 hx.2).1⟩
  · filter_upwards [hmem] with x hx
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or] at hx
    exact ⟨fun _ ↦ mem_univ x, fun _ ↦ (hall x hx.1.1 hx.1.2 hx.2).2⟩

private lemma integral_max_fin_three {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) :
    ∫ x : Fin 3 → ℝ, max (max (x 0) (x 1)) (x 2) ∂(Measure.pi fun _ ↦ μ) =
      3 * ∫ x, x * (cdf μ x) ^ 2 ∂μ := by
  let E₀ : Set (Fin 3 → ℝ) := {x | x 1 < x 0 ∧ x 2 < x 0}
  let E₁ : Set (Fin 3 → ℝ) := {x | x 0 < x 1 ∧ x 2 < x 1}
  let E₂ : Set (Fin 3 → ℝ) := {x | x 0 < x 2 ∧ x 1 < x 2}
  have hE₀ : MeasurableSet E₀ :=
    ((isOpen_lt (continuous_apply 1) (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 2) (continuous_apply 0))).measurableSet
  rw [integral_symm3_of_regions isSymmetricKernel_max3
    (((integrable_pi_eval hint 0).sup (integrable_pi_eval hint 1)).sup (integrable_pi_eval hint 2))
    E₀ E₁ E₂
    ((isOpen_lt (continuous_apply 0) (continuous_apply 1)).inter
      (isOpen_lt (continuous_apply 2) (continuous_apply 1))).measurableSet
    ((isOpen_lt (continuous_apply 0) (continuous_apply 2)).inter
      (isOpen_lt (continuous_apply 1) (continuous_apply 2))).measurableSet
    (Set.disjoint_left.mpr fun _ h0 h1 ↦ lt_asymm h0.1 h1.1)
    (Set.disjoint_left.mpr fun _ h0 h2 ↦ lt_asymm h0.2 h2.1)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.2)
    (ae_univ_strict_extrema3 μ).1 (by ext x; exact Iff.rfl) (by ext x; exact and_comm)]
  congr 1
  have hcongr : EqOn (fun x : Fin 3 → ℝ ↦ max (max (x 0) (x 1)) (x 2)) (fun x ↦ x 0) E₀ :=
    fun x hx ↦ (congrArg (max · (x 2)) (max_eq_left (le_of_lt hx.1))).trans
      (max_eq_left (le_of_lt hx.2))
  rw [setIntegral_congr_fun hE₀ hcongr]
  have hS : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  rw [show E₀ = {x : Fin 3 → ℝ | (x 0, x 1) ∈ {q : ℝ × ℝ | q.2 < q.1} ∧
      (x 0, x 2) ∈ {q : ℝ × ℝ | q.2 < q.1}} from rfl, setIntegral_fin3_fst_eq hint hS]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only
  rw [show {b : ℝ | (a, b) ∈ {q : ℝ × ℝ | q.2 < q.1}} = Iio a from rfl, Measure.real,
    measure_Iio_eq_Iic_of_nullSingleton, ← Measure.real, ← cdf_eq_real]

private lemma integral_min_fin_three {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) :
    ∫ x : Fin 3 → ℝ, min (min (x 0) (x 1)) (x 2) ∂(Measure.pi fun _ ↦ μ) =
      3 * ∫ x, x * (survivalFun μ x) ^ 2 ∂μ := by
  let E₀ : Set (Fin 3 → ℝ) := {x | x 0 < x 1 ∧ x 0 < x 2}
  let E₁ : Set (Fin 3 → ℝ) := {x | x 1 < x 0 ∧ x 1 < x 2}
  let E₂ : Set (Fin 3 → ℝ) := {x | x 2 < x 0 ∧ x 2 < x 1}
  have hE₀ : MeasurableSet E₀ :=
    ((isOpen_lt (continuous_apply 0) (continuous_apply 1)).inter
      (isOpen_lt (continuous_apply 0) (continuous_apply 2))).measurableSet
  rw [integral_symm3_of_regions isSymmetricKernel_min3
    (((integrable_pi_eval hint 0).inf (integrable_pi_eval hint 1)).inf (integrable_pi_eval hint 2))
    E₀ E₁ E₂
    ((isOpen_lt (continuous_apply 1) (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 1) (continuous_apply 2))).measurableSet
    ((isOpen_lt (continuous_apply 2) (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 2) (continuous_apply 1))).measurableSet
    (Set.disjoint_left.mpr fun _ h0 h1 ↦ lt_asymm h0.1 h1.1)
    (Set.disjoint_left.mpr fun _ h0 h2 ↦ lt_asymm h0.2 h2.1)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.2)
    (ae_univ_strict_extrema3 μ).2 (by ext x; exact Iff.rfl) (by ext x; exact and_comm)]
  congr 1
  have hcongr : EqOn (fun x : Fin 3 → ℝ ↦ min (min (x 0) (x 1)) (x 2)) (fun x ↦ x 0) E₀ :=
    fun x hx ↦ (congrArg (min · (x 2)) (min_eq_left (le_of_lt hx.1))).trans
      (min_eq_left (le_of_lt hx.2))
  rw [setIntegral_congr_fun hE₀ hcongr]
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
    (isOpen_lt continuous_fst continuous_snd).measurableSet
  rw [show E₀ = {x : Fin 3 → ℝ | (x 0, x 1) ∈ {q : ℝ × ℝ | q.1 < q.2} ∧
      (x 0, x 2) ∈ {q : ℝ × ℝ | q.1 < q.2}} from rfl, setIntegral_fin3_fst_eq hint hS]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  simp only [show {b : ℝ | (a, b) ∈ {q : ℝ × ℝ | q.1 < q.2}} = Ioi a from rfl,
    Measure.measureReal_Ioi_eq_one_sub_cdf, ← survivalFun_def]

/-- Order-moment representation of $\Delta_1$ (`\label{delta1}`, line 294):
$\Delta_1(\mu) = \frac{1}{2}(\mathbb{E}[\max(X_1, X_2, X_3)] - \mathbb{E}[\max(X_1, X_2)])$. -/
theorem departureDelta1_eq_expectation_max {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) :
    departureDelta1 μ =
      (1 / 2 : ℝ) *
        ((∫ x : Fin 3 → ℝ, max (max (x 0) (x 1)) (x 2) ∂Measure.pi fun _ ↦ μ) -
          (∫ x : Fin 2 → ℝ, max (x 0) (x 1) ∂Measure.pi fun _ ↦ μ)) := by
  rw [departureDelta1_eq_integral hint, integral_max_fin_three hint, integral_max_fin_two hint]
  ring

/-- Order-moment representation of $\Delta_2$ (`\label{delta2}`, line 305):
$\Delta_2(\mu) = \frac{1}{2}(\mathbb{E}[\min(X_1, X_2)] - \mathbb{E}[\min(X_1, X_2, X_3)])$. -/
theorem departureDelta2_eq_expectation_min {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) :
    departureDelta2 μ =
      (1 / 2 : ℝ) *
        ((∫ x : Fin 2 → ℝ, min (x 0) (x 1) ∂Measure.pi fun _ ↦ μ) -
          (∫ x : Fin 3 → ℝ, min (min (x 0) (x 1)) (x 2) ∂Measure.pi fun _ ↦ μ)) := by
  rw [departureDelta2_eq_integral hint, integral_min_fin_two hint, integral_min_fin_three hint]
  ring

private lemma integral_pi_eval_eq {k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (i : Fin k) :
    (∫ x : Fin k → ℝ, x i ∂Measure.pi fun _ ↦ μ) = ∫ x, x ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin k ↦ μ) i
  have h := (integral_map (μ := Measure.pi fun _ : Fin k ↦ μ) (φ := Function.eval i)
    (f := fun y : ℝ ↦ y) (measurable_pi_apply i).aemeasurable
    (by rw [hmp.map_eq]; exact hint.aestronglyMeasurable)).symm
  rwa [hmp.map_eq] at h

/-- Pairwise extrema identity (`\label{max}`, line 313):
$\mathbb{E}[\max(X_1, X_2) + \min(X_1, X_2)] = 2 \mathbb{E}[X_1]$. -/
theorem integral_max_add_min_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    ∫ x : Fin 2 → ℝ, (max (x 0) (x 1) + min (x 0) (x 1)) ∂(Measure.pi fun _ ↦ μ) =
      2 * ∫ x, x ∂μ := by
  rw [show (fun x : Fin 2 → ℝ ↦ max (x 0) (x 1) + min (x 0) (x 1)) =
        fun x ↦ x 0 + x 1 from funext fun x ↦ max_add_min (x 0) (x 1),
    integral_add (f := fun x : Fin 2 → ℝ ↦ x 0) (g := fun x : Fin 2 → ℝ ↦ x 1)
      (integrable_pi_eval hint 0) (integrable_pi_eval hint 1),
    integral_pi_eval_eq hint 0, integral_pi_eval_eq hint 1]
  ring

private lemma integrable_half_extrema3 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    Integrable (fun x : Fin 3 → ℝ ↦
        (1 / 2 : ℝ) * (max (max (x 0) (x 1)) (x 2) + min (min (x 0) (x 1)) (x 2)))
      (Measure.pi fun _ ↦ μ) :=
  ((((integrable_pi_eval (k := 3) hint 0).sup (integrable_pi_eval (k := 3) hint 1)).sup
    (integrable_pi_eval (k := 3) hint 2)).add
    (((integrable_pi_eval (k := 3) hint 0).inf (integrable_pi_eval (k := 3) hint 1)).inf
      (integrable_pi_eval (k := 3) hint 2))).const_mul (1 / 2 : ℝ)

private lemma integral_pi3_half_extrema {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    (∫ x : Fin 3 → ℝ,
      (1 / 2 : ℝ) * (max (max (x 0) (x 1)) (x 2) + min (min (x 0) (x 1)) (x 2))
        ∂Measure.pi fun _ ↦ μ) =
      (1 / 2 : ℝ) *
        ((∫ x : Fin 3 → ℝ, max (max (x 0) (x 1)) (x 2) ∂Measure.pi fun _ ↦ μ) +
          (∫ x : Fin 3 → ℝ, min (min (x 0) (x 1)) (x 2) ∂Measure.pi fun _ ↦ μ)) := by
  have h0 := integrable_pi_eval (k := 3) hint 0
  have h1 := integrable_pi_eval (k := 3) hint 1
  have h2 := integrable_pi_eval (k := 3) hint 2
  rw [integral_const_mul (1 / 2 : ℝ)
      (fun x : Fin 3 → ℝ ↦ max (max (x 0) (x 1)) (x 2) + min (min (x 0) (x 1)) (x 2)),
    integral_add (f := fun x : Fin 3 → ℝ ↦ max (max (x 0) (x 1)) (x 2))
      (g := fun x : Fin 3 → ℝ ↦ min (min (x 0) (x 1)) (x 2))
      ((h0.sup h1).sup h2) ((h0.inf h1).inf h2)]

/-- Asymmetric kernel expectation identity (`\label{deltafinal}`, lines 320–326):
$\Delta(\mu) = \mathbb{E}[h^*(X_1, X_2, X_3)]$. -/
theorem departureDelta_eq_uStatMean_asym {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) :
    departureDelta μ = uStatMean μ asymSymmetryKernel := by
  have htwo := integral_max_add_min_two hint
  rw [integral_add (f := fun x : Fin 2 → ℝ ↦ max (x 0) (x 1))
      (g := fun x : Fin 2 → ℝ ↦ min (x 0) (x 1))
      ((integrable_pi_eval (k := 2) hint 0).sup (integrable_pi_eval (k := 2) hint 1))
      ((integrable_pi_eval (k := 2) hint 0).inf (integrable_pi_eval (k := 2) hint 1))] at htwo
  rw [uStatMean_def]; simp_rw [asymSymmetryKernel_apply]
  rw [integral_sub (f := fun x : Fin 3 → ℝ ↦
        (1 / 2 : ℝ) * (max (max (x 0) (x 1)) (x 2) + min (min (x 0) (x 1)) (x 2)))
      (g := fun x : Fin 3 → ℝ ↦ x 0) (integrable_half_extrema3 hint) (integrable_pi_eval hint 0),
    integral_pi3_half_extrema hint, integral_pi_eval_eq hint 0, departureDelta_def,
    departureDelta1_eq_expectation_max hint, departureDelta2_eq_expectation_min hint]
  linarith

/-- Symmetric kernel expectation identity (`\label{h}`, line 334):
$\Delta(\mu) = \mathbb{E}[h(X_1, X_2, X_3)]$. -/
theorem departureDelta_eq_uStatMean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) :
    departureDelta μ = uStatMean μ symmetryKernel := by
  have h0 := integrable_pi_eval (k := 3) hint 0
  have h1 := integrable_pi_eval (k := 3) hint 1
  have h2 := integrable_pi_eval (k := 3) hint 2
  rw [departureDelta_eq_uStatMean_asym hint, uStatMean_def, uStatMean_def]
  simp_rw [asymSymmetryKernel_apply, symmetryKernel_apply]
  rw [integral_sub (f := fun x : Fin 3 → ℝ ↦
        (1 / 2 : ℝ) * (max (max (x 0) (x 1)) (x 2) + min (min (x 0) (x 1)) (x 2)))
      (g := fun x : Fin 3 → ℝ ↦ x 0) (integrable_half_extrema3 hint) h0,
    integral_sub (f := fun x : Fin 3 → ℝ ↦
        (1 / 2 : ℝ) * (max (max (x 0) (x 1)) (x 2) + min (min (x 0) (x 1)) (x 2)))
      (g := fun x : Fin 3 → ℝ ↦ (1 / 3 : ℝ) * (x 0 + x 1 + x 2))
      (integrable_half_extrema3 hint) (((h0.add h1).add h2).const_mul (1 / 3 : ℝ)),
    integral_const_mul (1 / 3 : ℝ) (fun x : Fin 3 → ℝ ↦ x 0 + x 1 + x 2),
    integral_add (f := fun x : Fin 3 → ℝ ↦ x 0 + x 1) (g := fun x : Fin 3 → ℝ ↦ x 2)
      (h0.add h1) h2,
    integral_add (f := fun x : Fin 3 → ℝ ↦ x 0) (g := fun x : Fin 3 → ℝ ↦ x 1) h0 h1,
    integral_pi_eval_eq hint 0, integral_pi_eval_eq hint 1, integral_pi_eval_eq hint 2]
  ring

end DepartureIdentities

end Papers.arxiv_2505_08565
