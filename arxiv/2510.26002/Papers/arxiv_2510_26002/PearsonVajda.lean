module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Devraj Duggal, "Weighted
   CKP Inequalities Involving Rényi Divergence Powers", arXiv:2510.26002 (v1),
   https://arxiv.org/abs/2510.26002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2510_26002.TsallisDivergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Pearson–Vajda Distances and Two-Sided Rényi Divergence Power Comparisons

Pearson–Vajda distance $\chi_\alpha(\nu, \mu) = \int |f - 1|^\alpha\,d\mu$ of order
$\alpha > 1$ (coinciding with `chiSqDiv ν μ` at $\alpha = 2$), together with the upper and lower
comparison inequalities from Proposition 3.2 of Bobkov–Chistyakov–Götze (`[B-C-G2]`, equation
`(11.4)` of `arXiv:2510.26002v1`), and the inverted bounds solving for $\chi_\alpha$ in terms of
$T_\alpha$.

## Main declarations

* `Papers.arxiv_2510_26002.pearsonVajdaDist`: Pearson–Vajda distance $\chi_\alpha(\nu, \mu)$ in
  `ℝ≥0∞`.
* `Papers.arxiv_2510_26002.pearsonVajdaDist_two`: identity $\chi_2(\nu, \mu) = \chi^2(\nu \Vert
  \mu)$.
* `Papers.arxiv_2510_26002.tsallisDiv_le_pearsonVajdaDist`: upper bound
  $T_\alpha \le (\alpha - 1)^{-1} [(1 + \chi_\alpha^{1/\alpha})^\alpha - 1]$.
* `Papers.arxiv_2510_26002.min_pearsonVajdaDist_le_tsallisDiv`,
  `Papers.arxiv_2510_26002.pearsonVajdaDist_le_tsallisDiv_of_le_two`: lower bound
  $\frac{3}{16} \min(\chi_\alpha, \chi_\alpha^{2/\alpha}) \le T_\alpha$ and solved form for
  $1 < \alpha \le 2$.
* `Papers.arxiv_2510_26002.mul_pearsonVajdaDist_le_tsallisDiv`,
  `Papers.arxiv_2510_26002.pearsonVajdaDist_le_tsallisDiv_of_two_le`: lower bound
  $\alpha 3^{-\alpha} \chi_\alpha \le T_\alpha$ and solved form for $2 \le \alpha$.

## Source correspondence

* `Weighted_CKP_inequalities.tex` (`arXiv:2510.26002v1`),
  Section 11 (lines `1549`–`1577`, equation `(11.4)` citing `[B-C-G2]` Proposition 3.2).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_26002

/-! ### Pearson–Vajda distance $\chi_\alpha(\nu, \mu)$ -/

section PearsonVajdaDef

variable {E : Type*} [MeasurableSpace E]

/-- **Pearson–Vajda distance** of order $\alpha > 1$ between measures $\nu$ and $\mu$, valued in
`ℝ≥0∞`: $\int |d\nu/d\mu - 1|^\alpha\,d\mu$ when $\nu \ll \mu$, and $\infty$ otherwise. -/
noncomputable def pearsonVajdaDist (α : ℝ) (ν μ : Measure E) : ℝ≥0∞ := by
  classical
  exact if ν ≪ μ then ∫⁻ x, ENNReal.ofReal (|(ν.rnDeriv μ x).toReal - 1| ^ α) ∂μ else ∞

/-- Definitional unfolding of `pearsonVajdaDist`. -/
theorem pearsonVajdaDist_def (α : ℝ) (ν μ : Measure E) :
    pearsonVajdaDist α ν μ =
      (by classical exact
        if ν ≪ μ then ∫⁻ x, ENNReal.ofReal (|(ν.rnDeriv μ x).toReal - 1| ^ α) ∂μ else ∞) := by
  rfl

/-- Evaluation of `pearsonVajdaDist` when $\nu \ll \mu$. -/
theorem pearsonVajdaDist_of_ac (α : ℝ) {ν μ : Measure E} (h : ν ≪ μ) :
    pearsonVajdaDist α ν μ = ∫⁻ x, ENNReal.ofReal (|(ν.rnDeriv μ x).toReal - 1| ^ α) ∂μ := by
  classical rw [pearsonVajdaDist_def, ite_eq_left h]

/-- When $\nu$ is not absolutely continuous with respect to $\mu$,
$\chi_\alpha(\nu, \mu) = \infty$. -/
@[simp, grind =]
theorem pearsonVajdaDist_of_not_ac (α : ℝ) {ν μ : Measure E} (h : ¬ ν ≪ μ) :
    pearsonVajdaDist α ν μ = ∞ := by
  classical rw [pearsonVajdaDist_def, ite_eq_right h]

/-- Self Pearson–Vajda distance vanishes for any $\sigma$-finite measure $\mu$ and $\alpha > 0$. -/
@[simp, grind =]
theorem pearsonVajdaDist_self {α : ℝ} (hα : 0 < α) (μ : Measure E) [SigmaFinite μ] :
    pearsonVajdaDist α μ μ = 0 := by
  rw [pearsonVajdaDist_of_ac α Measure.AbsolutelyContinuous.rfl,
    lintegral_eq_zero_iff (by fun_prop)]
  filter_upwards [μ.rnDeriv_self] with x hx
  simp [hx, Real.zero_rpow hα.ne']

/-- Positive definiteness: for $\sigma$-finite measures $\nu, \mu$ and $\alpha > 0$,
$\chi_\alpha(\nu, \mu) = 0$ if and only if $\nu = \mu$. -/
theorem pearsonVajdaDist_eq_zero_iff {α : ℝ} (hα : 0 < α) {ν μ : Measure E}
    [SigmaFinite ν] [SigmaFinite μ] :
    pearsonVajdaDist α ν μ = 0 ↔ ν = μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ pearsonVajdaDist_self hα μ⟩
  have hνμ : ν ≪ μ := by
    by_contra hnac
    simp [pearsonVajdaDist_of_not_ac α hnac] at h
  rw [pearsonVajdaDist_of_ac α hνμ, lintegral_eq_zero_iff (by fun_prop)] at h
  refine (Measure.rnDeriv_eq_one_iff_eq hνμ).mp ?_
  filter_upwards [h] with x hx
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
  have hrpow : |(ν.rnDeriv μ x).toReal - 1| ^ α = 0 :=
    le_antisymm hx (Real.rpow_nonneg (abs_nonneg _) _)
  have hzero : |(ν.rnDeriv μ x).toReal - 1| = 0 := by
    by_contra hne
    have hpos := Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) α
    exact hpos.ne' hrpow
  exact (ENNReal.toReal_eq_one_iff _).mp (sub_eq_zero.mp (abs_eq_zero.mp hzero))

/-- At $\alpha = 2$, Pearson–Vajda distance coincides with `chiSqDiv`. -/
theorem pearsonVajdaDist_two (ν μ : Measure E) :
    pearsonVajdaDist 2 ν μ = chiSqDiv ν μ := by
  by_cases hνμ : ν ≪ μ
  · rw [pearsonVajdaDist_of_ac _ hνμ, chiSqDiv_of_ac hνμ]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.rpow_two, sq_abs]
  · rw [pearsonVajdaDist_of_not_ac _ hνμ, chiSqDiv_of_not_ac hνμ]

/-- Density evaluation of `pearsonVajdaDist` for `μ.withDensity (ENNReal.ofReal ∘ f)`. -/
theorem pearsonVajdaDist_withDensity {α : ℝ} {μ : Measure E} [SigmaFinite μ]
    {f : E → ℝ} (hf : IsProbDensity μ f) :
    pearsonVajdaDist α (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) μ =
      ∫⁻ x, ENNReal.ofReal (|f x - 1| ^ α) ∂μ := by
  rw [pearsonVajdaDist_of_ac α (withDensity_absolutelyContinuous μ _)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity₀ μ hf.aemeasurable.ennreal_ofReal,
    hf.ae_nonneg] with x hx hfx
  rw [hx, ENNReal.toReal_ofReal hfx]

/-- Norm identity `(‖f - 1‖_α)^α = χ_α(ν, μ)` when $\nu \ll \mu$ and $\alpha > 0$. -/
theorem eLpNorm_rnDeriv_sub_one_rpow_eq_pearsonVajdaDist {α : ℝ} (hα : 0 < α) {ν μ : Measure E}
    (hνμ : ν ≪ μ) :
    eLpNorm (fun x ↦ (ν.rnDeriv μ x).toReal - 1) (ENNReal.ofReal α) μ ^ α =
      pearsonVajdaDist α ν μ := by
  have haesm : AEStronglyMeasurable (fun x ↦ (ν.rnDeriv μ x).toReal - 1) μ :=
    ((Measure.measurable_rnDeriv ν μ).ennreal_toReal.sub_const 1).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα).ne'
      ENNReal.ofReal_ne_top haesm,
    ENNReal.toReal_ofReal hα.le, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hα.ne',
    ENNReal.rpow_one, pearsonVajdaDist_of_ac α hνμ]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα.le]

/-- Membership `(dν/dμ - 1) ∈ L^\alpha(\mu)` when $\nu \ll \mu$ is equivalent to
$\chi_\alpha(\nu, \mu) \ne \infty$. -/
theorem memLp_rnDeriv_sub_one_iff_pearsonVajdaDist_ne_top {α : ℝ} (hα : 1 < α)
    {ν μ : Measure E} (hνμ : ν ≪ μ) :
    MemLp (fun x ↦ (ν.rnDeriv μ x).toReal - 1) (ENNReal.ofReal α) μ ↔
      pearsonVajdaDist α ν μ ≠ ∞ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have haesm : AEStronglyMeasurable (fun x ↦ (ν.rnDeriv μ x).toReal - 1) μ :=
    ((Measure.measurable_rnDeriv ν μ).ennreal_toReal.sub_const 1).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top haesm,
    ENNReal.toReal_ofReal hα0.le, lt_top_iff_ne_top, pearsonVajdaDist_of_ac α hνμ]
  refine iff_of_eq (congrArg (· ≠ ∞) (lintegral_congr fun x ↦ ?_))
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα0.le]

/-- Finiteness of $T_\alpha(\nu \Vert \mu)$ implies `(dν/dμ - 1) ∈ L^\alpha(\mu)` and
$\chi_\alpha(\nu, \mu) \ne \infty$. -/
theorem memLp_rnDeriv_sub_one_of_tsallisDiv_ne_top {α : ℝ} (hα : 1 < α) {ν μ : Measure E}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hfin : tsallisDiv α ν μ ≠ ∞) :
    MemLp (fun x ↦ (ν.rnDeriv μ x).toReal - 1) (ENNReal.ofReal α) μ ∧
      pearsonVajdaDist α ν μ ≠ ∞ := by
  have hνμ : ν ≪ μ := ac_of_tsallisDiv_ne_top hα hfin
  have hmem : MemLp (fun x ↦ (ν.rnDeriv μ x).toReal - 1) (ENNReal.ofReal α) μ :=
    (memLp_toReal_rnDeriv_of_tsallisDiv_ne_top hα hfin).sub (memLp_const 1)
  exact ⟨hmem, (memLp_rnDeriv_sub_one_iff_pearsonVajdaDist_ne_top hα hνμ).mp hmem⟩

end PearsonVajdaDef

/-! ### `[B-C-G2]` Proposition 3.2 upper bound on $T_\alpha$ -/

section UpperBound

variable {E : Type*} [MeasurableSpace E]

/-- Upper bound on the Rényi divergence power in terms of the Pearson–Vajda $\chi^\alpha$-distance
for $1 < \alpha$ and probability measures $\nu, \mu$:
$T_\alpha(\nu \Vert \mu) \le (\alpha - 1)^{-1} [(1 + \chi_\alpha^{1/\alpha})^\alpha - 1]$. -/
theorem tsallisDiv_le_pearsonVajdaDist {α : ℝ} (hα : 1 < α) (ν μ : Measure E)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    tsallisDiv α ν μ ≤
      ENNReal.ofReal (α - 1)⁻¹ * ((1 + pearsonVajdaDist α ν μ ^ α⁻¹) ^ α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  by_cases hνμ : ν ≪ μ
  · have hH_le : hellingerIntegral α ν μ ≤ (1 + pearsonVajdaDist α ν μ ^ α⁻¹) ^ α := by
      rw [hellingerIntegral_of_one_lt_of_ac hα hνμ, pearsonVajdaDist_of_ac α hνμ]
      let u : E → ℝ≥0∞ := fun _ ↦ 1
      let v : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |(ν.rnDeriv μ x).toReal - 1|
      have hu_meas : AEMeasurable u μ := aemeasurable_const
      have hv_meas : AEMeasurable v μ :=
        (continuous_abs.measurable.comp
          ((Measure.measurable_rnDeriv ν μ).ennreal_toReal.sub_const 1)).ennreal_ofReal
          |>.aemeasurable
      have hae_le : (fun x ↦ ν.rnDeriv μ x ^ α) ≤ᵐ[μ] fun x ↦ (u x + v x) ^ α :=
        (Measure.rnDeriv_ne_top ν μ).mono fun x hx ↦ ENNReal.rpow_le_rpow (by
          dsimp only [u, v]
          conv_lhs => rw [← ENNReal.ofReal_toReal hx]
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self ((ν.rnDeriv μ x).toReal - 1)]))
          hα0.le
      have hmink := ENNReal.lintegral_Lp_add_le hu_meas hv_meas hα.le
      have hu_eq : (∫⁻ x, u x ^ α ∂μ) ^ (1 / α) = 1 := by simp [u]
      have hv_eq : ∫⁻ x, v x ^ α ∂μ =
          ∫⁻ x, ENNReal.ofReal (|(ν.rnDeriv μ x).toReal - 1| ^ α) ∂μ :=
        lintegral_congr fun x ↦ by
          dsimp only [v]; rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα0.le]
      rw [hu_eq, hv_eq, one_div] at hmink
      have hpow := ENNReal.rpow_le_rpow
        ((ENNReal.rpow_le_rpow (lintegral_mono_ae hae_le) (inv_nonneg.mpr hα0.le)).trans hmink)
        hα0.le
      rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hα0.ne', ENNReal.rpow_one] at hpow
    rw [tsallisDiv_def]
    exact mul_le_mul_of_nonneg_left (tsub_le_tsub_right hH_le 1) zero_le
  · rw [pearsonVajdaDist_of_not_ac α hνμ, ENNReal.top_rpow_of_pos (inv_pos.mpr hα0),
      add_top, ENNReal.top_rpow_of_pos hα0, ENNReal.top_sub ENNReal.one_ne_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sub_pos.mpr hα))).ne']
    exact le_top

end UpperBound

/-! ### Scalar Bregman bounds for `[B-C-G2]` Proposition 3.2 -/

section ScalarBounds

private noncomputable def tsallisScalar (α t : ℝ) : ℝ :=
  (t ^ α - 1 - α * (t - 1)) / (α - 1)

private lemma tsallisScalar_def (α t : ℝ) :
    tsallisScalar α t = (t ^ α - 1 - α * (t - 1)) / (α - 1) := rfl

private lemma hasDerivAt_tsallisScalar {α : ℝ} (hα : 1 < α) {t : ℝ} :
    HasDerivAt (tsallisScalar α) (α * (t ^ (α - 1) - 1) / (α - 1)) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inr hα.le)
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + α * (s - 1)) (α * 1) t :=
    ((hasDerivAt_id t).sub_const 1).const_mul α |>.const_add 1
  have hsub := hpow.sub hlin
  have heq : (fun s ↦ tsallisScalar α s) =
      fun s ↦ (s ^ α - (1 + α * (s - 1))) / (α - 1) := by
    ext s; simp only [tsallisScalar]; ring
  change HasDerivAt (fun s ↦ tsallisScalar α s) (α * (t ^ (α - 1) - 1) / (α - 1)) t
  rw [heq]
  convert hsub.div_const (α - 1) using 1
  ring

private lemma tsallisScalar_nonneg_of_one_lt {α : ℝ} (hα : 1 < α) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ tsallisScalar α t := by
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (tsallisScalar α) (α * (s ^ (α - 1) - 1) / (α - 1)) (Set.Ici 0) s :=
    fun _ _ ↦ (hasDerivAt_tsallisScalar hα).hasDerivWithinAt
  have hcont : ContinuousOn (tsallisScalar α) (Set.Ici 0) :=
    fun _ _ ↦ (hasDerivAt_tsallisScalar hα).continuousAt.continuousWithinAt
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rcases le_or_gt t 1 with ht1 | ht1
  · have hanti : AntitoneOn (tsallisScalar α) (Set.Icc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
        (hcont.mono Set.Icc_subset_Ici_self)
        (fun s hs ↦ ((hderiv s (Set.Icc_subset_Ici_self (interior_subset hs))).mono
          (interior_subset.trans Set.Icc_subset_Ici_self)))
        fun s hs ↦ ?_
      have hs_mem := interior_subset hs
      rw [interior_Icc] at hs
      have hpow_le : s ^ (α - 1) ≤ 1 := Real.rpow_le_one hs.1.le hs.2.le hα1.le
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα0.le (by linarith))
        hα1.le
    have hge := hanti ⟨ht, ht1⟩ ⟨zero_le_one, le_rfl⟩ ht1
    simpa [tsallisScalar] using hge
  · have hmono : MonotoneOn (tsallisScalar α) (Set.Ici 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
        (hcont.mono (Set.Ici_subset_Ici.mpr zero_le_one))
        (fun s hs ↦ ((hderiv s (Set.Ici_subset_Ici.mpr zero_le_one (interior_subset hs))).mono
          (interior_subset.trans (Set.Ici_subset_Ici.mpr zero_le_one))))
        fun s hs ↦ ?_
      rw [interior_Ici] at hs
      have hpow_ge : 1 ≤ s ^ (α - 1) := Real.one_le_rpow hs.le hα1.le
      exact div_nonneg (mul_nonneg hα0.le (by linarith)) hα1.le
    have hge := hmono Set.self_mem_Ici ht1.le ht1.le
    simpa [tsallisScalar] using hge

private lemma half_sq_sub_one_le_tsallisScalar_on_Icc {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t - 1) ^ 2 / 2 ≤ tsallisScalar α t := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let h : ℝ → ℝ := fun s ↦ tsallisScalar α s - (s - 1) ^ 2 / 2
  let h' : ℝ → ℝ := fun s ↦ α * (s ^ (α - 1) - 1) / (α - 1) - (s - 1)
  have hh'_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt h' (α * s ^ (α - 2) - 1) s := fun s hs ↦ by
    have hp := (Real.hasDerivAt_rpow_const (x := s) (p := α - 1) (Or.inl hs.1.ne'))
    have h1 := ((hp.sub_const 1).const_mul α).div_const (α - 1)
    have hlin := (hasDerivAt_id s).sub_const 1
    have hsub := h1.sub hlin
    have heq : h' = fun x ↦ α * (x ^ (α - 1) - 1) / (α - 1) - (id x - 1) := rfl
    rw [heq]
    convert hsub using 1
    rw [show α - 1 - 1 = α - 2 by ring]; field_simp [hα1.ne']
  have hh'_mono : MonotoneOn h' (Set.Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · exact fun s hs ↦
        (((((Real.continuousAt_rpow_const s (α - 1) (Or.inl hs.1.ne')).sub
          continuousAt_const).const_mul α).div_const _).sub
          (continuousAt_id.sub continuousAt_const)).continuousWithinAt
    · rw [interior_Ioc]
      exact fun s hs ↦ (hh'_deriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro s hs
      rw [(hh'_deriv s hs).deriv]
      have hge1 : 1 ≤ s ^ (α - 2) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        hs.1 hs.2.le (sub_nonpos.mpr hα2)
      nlinarith
  have hh'_nonpos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, h' s ≤ 0 := fun s hs ↦ by
    have hm := hh'_mono ⟨hs.1, hs.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hs.2.le
    have h1 : h' 1 = 0 := by simp [h']
    linarith
  have hh_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (h' s) s := fun s hs ↦ by
    have hd := (hasDerivAt_tsallisScalar hα).sub
      ((((hasDerivAt_id s).sub_const 1).pow 2).div_const 2)
    have heq : h = fun x ↦ tsallisScalar α x - (id x - 1) ^ 2 / 2 := rfl
    rw [heq]
    convert hd using 1
    dsimp only [h', id_eq]; ring
  have hh_anti : AntitoneOn h (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun s _ ↦ ((hasDerivAt_tsallisScalar hα).continuousAt.sub
        (((continuousAt_id.sub continuousAt_const).pow 2).div_const 2)).continuousWithinAt
    · rw [interior_Icc]
      exact fun s hs ↦ (hh_deriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hh_deriv s hs).deriv]
      exact hh'_nonpos s hs
  have hge := hh_anti ⟨ht0, ht1⟩ ⟨zero_le_one, le_rfl⟩ ht1
  have h1 : h 1 = 0 := by simp [h, tsallisScalar]
  dsimp only [h] at hge h1
  linarith

private lemma mul_log_sub_add_one_le_tsallisScalar {α : ℝ} (hα : 1 < α) {t : ℝ} (ht : 1 ≤ t) :
    t * Real.log t - t + 1 ≤ tsallisScalar α t := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let d : ℝ → ℝ := fun s ↦ tsallisScalar α s - (s * Real.log s - s + 1)
  have hd_deriv : ∀ s ∈ Set.Ioi (1 : ℝ),
      HasDerivAt d (α * (s ^ (α - 1) - 1) / (α - 1) - Real.log s) s := fun s hs ↦ by
    have h1 := hasDerivAt_tsallisScalar hα (t := s)
    have hs0 : s ≠ 0 := (zero_lt_one.trans hs).ne'
    have hprod := (hasDerivAt_id s).mul (Real.hasDerivAt_log hs0)
    have hkl : HasDerivAt (fun u : ℝ ↦ u * Real.log u - u + 1) (Real.log s) s := by
      have heq : (fun u : ℝ ↦ u * Real.log u - u + 1) =
          fun u ↦ ((id : ℝ → ℝ) * Real.log) u - id u + 1 := rfl
      rw [heq]
      convert (hprod.sub (hasDerivAt_id s)).add_const 1 using 1
      simp [hs0]
    exact h1.sub hkl
  have hd_mono : MonotoneOn d (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun s hs ↦ ((hasDerivAt_tsallisScalar hα).continuousAt.sub
        (((continuousAt_id.mul (Real.continuousAt_log (zero_lt_one.trans_le hs).ne')).sub
          continuousAt_id).add continuousAt_const)).continuousWithinAt
    · rw [interior_Ici]
      exact fun s hs ↦ (hd_deriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      rw [(hd_deriv s hs).deriv]
      have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs.le
      have hexp := Real.add_one_le_exp ((α - 1) * Real.log s)
      rw [mul_comm (α - 1), Real.exp_mul, Real.exp_log (zero_lt_one.trans hs)] at hexp
      have hdiv : Real.log s ≤ (s ^ (α - 1) - 1) / (α - 1) :=
        (le_div_iff₀ hα1).mpr (by linarith)
      have hpow1 : 1 ≤ s ^ (α - 1) := Real.one_le_rpow hs.le hα1.le
      have hmul : (s ^ (α - 1) - 1) / (α - 1) ≤ α * (s ^ (α - 1) - 1) / (α - 1) := by
        rw [mul_div_assoc]
        exact le_mul_of_one_le_left (div_nonneg (by linarith) hα1.le) hα.le
      linarith
  have hge := hd_mono Set.self_mem_Ici ht ht
  have hd1 : d 1 = 0 := by simp [d, tsallisScalar]
  dsimp only [d] at hge hd1
  linarith

private lemma three_eighths_sq_sub_one_le_mul_log_on_Icc {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    3 / 8 * (t - 1) ^ 2 ≤ t * Real.log t - t + 1 := by
  let G : ℝ → ℝ := fun s ↦ (s * Real.log s - s + 1) - 3 / 8 * (s - 1) ^ 2
  let G' : ℝ → ℝ := fun s ↦ Real.log s - 3 / 4 * (s - 1)
  have hG_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt G (G' s) s := fun s hs ↦ by
    have hprod := (hasDerivAt_id s).mul (Real.hasDerivAt_log hs.ne')
    have hkl : HasDerivAt (fun u : ℝ ↦ u * Real.log u - u + 1) (Real.log s) s := by
      have heq : (fun u : ℝ ↦ u * Real.log u - u + 1) =
          fun u ↦ ((id : ℝ → ℝ) * Real.log) u - id u + 1 := rfl
      rw [heq]
      convert (hprod.sub (hasDerivAt_id s)).add_const 1 using 1
      simp [hs.ne']
    have hsq := (((hasDerivAt_id s).sub_const 1).pow 2).const_mul (3 / 8 : ℝ)
    have heqG : G = fun u ↦ (u * Real.log u - u + 1) - 3 / 8 * (id u - 1) ^ 2 := rfl
    rw [heqG]
    convert hkl.sub hsq using 1
    dsimp only [G', id_eq]; ring
  have hG'_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt G' (s⁻¹ - 3 / 4) s := fun s hs ↦ by
    have heqG' : G' = fun u ↦ Real.log u - 3 / 4 * (id u - 1) := rfl
    rw [heqG']
    convert (Real.hasDerivAt_log hs.ne').sub
      (((hasDerivAt_id s).sub_const 1).const_mul (3 / 4 : ℝ)) using 1
    ring
  have hG'_cont : ContinuousOn G' (Set.Ioi 0) :=
    fun s hs ↦ (hG'_deriv s hs).continuousAt.continuousWithinAt
  have hG_cont : ContinuousOn G (Set.Ioi 0) :=
    fun s hs ↦ (hG_deriv s hs).continuousAt.continuousWithinAt
  have h43_pos : (0 : ℝ) < 4 / 3 := by norm_num
  have hG'_nonneg_Icc : ∀ s ∈ Set.Icc (1 : ℝ) (4 / 3), 0 ≤ G' s := by
    have hmono : MonotoneOn G' (Set.Icc 1 (4 / 3)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 (4 / 3))
        (hG'_cont.mono fun _ hx ↦ zero_lt_one.trans_le hx.1)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hG'_deriv s (zero_lt_one.trans hs.1)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hG'_deriv s (zero_lt_one.trans hs.1)).deriv]
          have hinv : (3 / 4 : ℝ) ≤ s⁻¹ := (le_inv_comm₀ (by norm_num) (zero_lt_one.trans hs.1)).mpr
            (by linarith [hs.2])
          linarith
    intro s hs
    have h1 : G' 1 = 0 := by simp [G']
    linarith [hmono ⟨le_rfl, by norm_num⟩ hs hs.1]
  have hG_nonneg_left : ∀ s ∈ Set.Icc (1 : ℝ) (4 / 3), 0 ≤ G s := by
    have hmono : MonotoneOn G (Set.Icc 1 (4 / 3)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 (4 / 3))
        (hG_cont.mono fun _ hx ↦ zero_lt_one.trans_le hx.1)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hG_deriv s (zero_lt_one.trans hs.1)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hG_deriv s (zero_lt_one.trans hs.1)).deriv]
          exact hG'_nonneg_Icc s ⟨hs.1.le, hs.2.le⟩
    intro s hs
    have h1 : G 1 = 0 := by simp [G]
    linarith [hmono ⟨le_rfl, by norm_num⟩ hs hs.1]
  rcases le_or_gt t (4 / 3) with ht43 | ht43
  · exact sub_nonneg.mp (hG_nonneg_left t ⟨ht1, ht43⟩)
  · have hG'_anti : AntitoneOn G' (Set.Ioo (4 / 3) 2) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioo (4 / 3) 2)
        (hG'_cont.mono fun _ hx ↦ h43_pos.trans hx.1)
        (fun s hs ↦ (hG'_deriv s (h43_pos.trans
          (interior_subset hs).1)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Ioo] at hs
          rw [(hG'_deriv s (h43_pos.trans hs.1)).deriv]
          have hinv : s⁻¹ ≤ (3 / 4 : ℝ) := (inv_le_comm₀ (h43_pos.trans hs.1) (by norm_num)).mpr
            (by linarith [hs.1])
          linarith
    have hG_concave : ConcaveOn ℝ (Set.Icc (4 / 3) 2) G := by
      refine AntitoneOn.concaveOn_of_deriv (convex_Icc (4 / 3) 2)
        (hG_cont.mono fun _ hx ↦ h43_pos.trans_le hx.1) ?_ ?_
      · rw [interior_Icc]
        exact fun s hs ↦ (hG_deriv s (h43_pos.trans hs.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro a ha b hb hab
        have ha_eq : deriv G a = G' a := (hG_deriv a (h43_pos.trans ha.1)).deriv
        have hb_eq : deriv G b = G' b := (hG_deriv b (h43_pos.trans hb.1)).deriv
        rw [ha_eq, hb_eq]
        exact hG'_anti ha hb hab
    have h43 : 0 ≤ G (4 / 3) := hG_nonneg_left (4 / 3) ⟨by norm_num, le_rfl⟩
    have h2 : 0 ≤ G 2 := by
      dsimp only [G]; linarith [Real.log_two_gt_d9]
    let θ : ℝ := 3 / 2 * (t - 4 / 3)
    have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
    have h1θ0 : 0 ≤ 1 - θ := by dsimp only [θ]; linarith
    have hsum : (1 - θ) + θ = 1 := by ring
    have hconv := hG_concave.2 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ h1θ0 hθ0 hsum
    have hpt : (1 - θ) • (4 / 3 : ℝ) + θ • (2 : ℝ) = t := by
      dsimp only [θ]; rw [smul_eq_mul, smul_eq_mul]; ring
    rw [hpt, smul_eq_mul, smul_eq_mul] at hconv
    have hlin : 0 ≤ (1 - θ) * G (4 / 3) + θ * G 2 :=
      add_nonneg (mul_nonneg h1θ0 h43) (mul_nonneg hθ0 h2)
    exact sub_nonneg.mp (hlin.trans hconv)

private lemma three_eighths_rpow_le_tsallisScalar_ge_two {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2)
    {t : ℝ} (ht : 2 ≤ t) :
    3 / 8 * (t - 1) ^ α ≤ tsallisScalar α t := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let q : ℝ → ℝ := fun x ↦ (1 + x) ^ α - x ^ α - α * x ^ (α - 1)
  have hq_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt q (α * ((1 + x) ^ (α - 1) - x ^ (α - 1) - (α - 1) * x ^ (α - 2))) x :=
    fun x hx ↦ by
      have hx_pos : (0 : ℝ) < x := hx
      have h1x : 0 < 1 + x := by linarith
      have h1 := ((hasDerivAt_id x).const_add 1).rpow_const (p := α) (Or.inl h1x.ne')
      have h2 := Real.hasDerivAt_rpow_const (x := x) (p := α) (Or.inl hx_pos.ne')
      have h3 := (Real.hasDerivAt_rpow_const (x := x) (p := α - 1) (Or.inl hx_pos.ne')).const_mul α
      have heq : q = fun u ↦ (1 + id u) ^ α - u ^ α - α * u ^ (α - 1) := rfl
      rw [heq]
      convert (h1.sub h2).sub h3 using 1
      dsimp only [id_eq]; rw [show α - 1 - 1 = α - 2 by ring]; ring
  have hq_anti : AntitoneOn q (Set.Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
    · exact fun x hx ↦ (((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl (by linarith [hx.1] : 1 + x ≠ 0))).sub
        (continuousAt_id.rpow_const (Or.inl hx.1.ne')) |>.sub
        ((continuousAt_id.rpow_const (Or.inl hx.1.ne')).const_mul α)).continuousWithinAt
    · rw [interior_Ioc]
      exact fun x hx ↦ (hq_deriv x hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro x hx
      rw [(hq_deriv x hx.1).deriv]
      have hmvt : ∃ ξ ∈ Set.Ioo x (x + 1),
          (α - 1) * ξ ^ (α - 2) = ((x + 1) ^ (α - 1) - x ^ (α - 1)) / ((x + 1) - x) :=
        exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (α - 1)) (fun u ↦ (α - 1) * u ^ (α - 2))
          (by linarith : x < x + 1)
          (fun u hu ↦ (Real.continuousAt_rpow_const u (α - 1)
            (Or.inl (hx.1.trans_le hu.1).ne')).continuousWithinAt)
          fun u hu ↦ by
            convert Real.hasDerivAt_rpow_const (x := u) (p := α - 1)
              (Or.inl (hx.1.trans hu.1).ne') using 1
            ring_nf
      obtain ⟨ξ, ⟨hxξ, _⟩, hξ⟩ := hmvt
      have hξ_le : ξ ^ (α - 2) ≤ x ^ (α - 2) :=
        Real.rpow_le_rpow_of_nonpos hx.1 hxξ.le (sub_nonpos.mpr hα2)
      have hsub_le : (1 + x) ^ (α - 1) - x ^ (α - 1) ≤ (α - 1) * x ^ (α - 2) := by
        rw [add_comm 1 x]
        have hdiv : ((x + 1) ^ (α - 1) - x ^ (α - 1)) / ((x + 1) - x) =
            (x + 1) ^ (α - 1) - x ^ (α - 1) := by ring_nf
        rw [hdiv] at hξ
        rw [← hξ]
        exact mul_le_mul_of_nonneg_left hξ_le hα1.le
      exact mul_nonpos_of_nonneg_of_nonpos hα0.le (by linarith)
  have ht1_ge : 1 ≤ t - 1 := by linarith
  have ht1_pos : 0 < t - 1 := by linarith
  have hx_mem : (t - 1)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr ht1_pos, inv_le_one_of_one_le₀ ht1_ge⟩
  have hq_ge : q 1 ≤ q (t - 1)⁻¹ := hq_anti hx_mem ⟨zero_lt_one, le_rfl⟩ hx_mem.2
  have hq1_val : q 1 = 2 ^ α - 1 - α := by norm_num [q]
  have h2pow_ge : 3 / 8 * (α - 1) ≤ 2 ^ α - 1 - α := by
    have hexp := Real.add_one_le_exp ((α - 1) * Real.log 2)
    rw [mul_comm (α - 1), Real.exp_mul, Real.exp_log zero_lt_two] at hexp
    have h2eq : (2 : ℝ) ^ α = 2 * (2 : ℝ) ^ (α - 1) := by
      conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
    have hlog := Real.log_two_gt_d9
    nlinarith
  have hq_lower : 3 / 8 * (α - 1) ≤ q (t - 1)⁻¹ := h2pow_ge.trans (hq1_val ▸ hq_ge)
  have hts_eq : tsallisScalar α t = (t - 1) ^ α * q (t - 1)⁻¹ / (α - 1) := by
    dsimp only [tsallisScalar, q]
    have h1 : (t - 1) ^ α * (1 + (t - 1)⁻¹) ^ α = t ^ α := by
      rw [← Real.mul_rpow ht1_pos.le (by positivity),
        mul_add, mul_one, mul_inv_cancel₀ ht1_pos.ne', sub_add_cancel]
    have h2 : (t - 1) ^ α * ((t - 1)⁻¹) ^ α = 1 := by
      rw [← Real.mul_rpow ht1_pos.le (by positivity), mul_inv_cancel₀ ht1_pos.ne', Real.one_rpow]
    have h3 : (t - 1) ^ α * (α * ((t - 1)⁻¹) ^ (α - 1)) = α * (t - 1) := by
      have hpow : (t - 1) ^ α = (t - 1) * (t - 1) ^ (α - 1) := by
        conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add ht1_pos, Real.rpow_one]
      rw [mul_left_comm, hpow, mul_assoc, ← Real.mul_rpow ht1_pos.le (by positivity),
        mul_inv_cancel₀ ht1_pos.ne', Real.one_rpow, mul_one]
    congr 1
    linarith
  rw [hts_eq, le_div_iff₀ hα1]
  have hrpow_nn : 0 ≤ (t - 1) ^ α := Real.rpow_nonneg ht1_pos.le α
  nlinarith [mul_le_mul_of_nonneg_left hq_lower hrpow_nn]

private lemma three_eighths_min_le_tsallisScalar {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    3 / 8 * min ((t - 1) ^ 2) (|t - 1| ^ α) ≤ tsallisScalar α t := by
  rcases le_or_gt t 1 with ht1 | ht1
  · have h1 : min ((t - 1) ^ 2) (|t - 1| ^ α) ≤ (t - 1) ^ 2 := min_le_left _ _
    have h2 := half_sq_sub_one_le_tsallisScalar_on_Icc hα hα2 ht ht1
    nlinarith [sq_nonneg (t - 1)]
  · rcases le_or_gt t 2 with ht2 | ht2
    · have h1 : min ((t - 1) ^ 2) (|t - 1| ^ α) ≤ (t - 1) ^ 2 := min_le_left _ _
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans
        ((three_eighths_sq_sub_one_le_mul_log_on_Icc ht1.le ht2).trans
          (mul_log_sub_add_one_le_tsallisScalar hα ht1.le))
    · rw [abs_of_pos (by linarith : 0 < t - 1)]
      have h1 : min ((t - 1) ^ 2) ((t - 1) ^ α) ≤ (t - 1) ^ α := min_le_right _ _
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans
        (three_eighths_rpow_le_tsallisScalar_ge_two hα hα2 ht2.le)

private lemma rpow_add_rpow_le_add_rpow {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ p + b ^ p ≤ (a + b) ^ p := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have ha_le : a ^ p ≤ a * (a + b) ^ (p - 1) := by
    have hmul : a * a ^ (p - 1) = a ^ p := by
      conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add ha_pos, Real.rpow_one]
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha_pos.le (by linarith) hp1) ha_pos.le
  have hb_le : b ^ p ≤ b * (a + b) ^ (p - 1) := by
    have hmul : b * b ^ (p - 1) = b ^ p := by
      conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hb_pos, Real.rpow_one]
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb_pos.le (by linarith) hp1) hb_pos.le
  have hsum : (a + b) ^ p = (a + b) * (a + b) ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add (add_pos ha_pos hb_pos),
      Real.rpow_one]
  nlinarith

private lemma mul_sub_one_le_three_rpow {α : ℝ} (hα : 2 ≤ α) :
    α * (α - 1) ≤ (3 : ℝ) ^ α := by
  have hsum := Real.sum_le_exp_of_nonneg (x := α) (by linarith : 0 ≤ α) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat, pow_succ] at hsum
  have h3! : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [h3!] at hsum
  have hpoly : α * (α - 1) ≤ 1 + α + α ^ 2 / 2 + α ^ 3 / 6 := by
    rcases le_or_gt α 3 with hα3 | hα3
    · have h2 : α ^ 2 ≤ 3 * α := by nlinarith
      nlinarith [sq_nonneg α, show 0 ≤ α ^ 3 by positivity]
    · have h3 : 3 * α ^ 2 ≤ α ^ 3 := by nlinarith [sq_nonneg α]
      nlinarith [sq_nonneg α]
  have hlog3 : 1 ≤ Real.log 3 := by
    have := Real.exp_one_lt_three
    exact (Real.log_lt_log (Real.exp_pos 1) this).le.trans_eq' (Real.log_exp 1)
  have hexp_le : Real.exp α ≤ (3 : ℝ) ^ α := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact Real.exp_le_exp.mpr (le_mul_of_one_le_left (by linarith : 0 ≤ α) hlog3)
  linarith [hpoly.trans (by nlinarith : 1 + α + α ^ 2 / 2 + α ^ 3 / 6 ≤ Real.exp α)]

private lemma alpha_three_neg_rpow_le_tsallisScalar {α : ℝ} (hα : 2 ≤ α) {t : ℝ} (ht : 0 ≤ t) :
    α * (3 : ℝ) ^ (-α) * |t - 1| ^ α ≤ tsallisScalar α t := by
  have hα1 : 1 < α := by linarith
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hsub1 : 0 < α - 1 := sub_pos.mpr hα1
  rw [tsallisScalar_def, le_div_iff₀ hsub1]
  let f : ℝ → ℝ := fun s ↦ s ^ α - 1 - α * (s - 1)
  have hf_eq : α * (3 : ℝ) ^ (-α) * |t - 1| ^ α * (α - 1) =
      α * (α - 1) * (3 : ℝ) ^ (-α) * |t - 1| ^ α := by ring
  rw [hf_eq]
  change α * (α - 1) * (3 : ℝ) ^ (-α) * |t - 1| ^ α ≤ f t
  rcases le_or_gt t 1 with ht1 | ht1
  · have hf_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt f (α * (s ^ (α - 1) - 1)) s := fun s hs ↦ by
      have hp := Real.hasDerivAt_rpow_const (x := s) (p := α) (Or.inl hs.1.ne')
      have heq : f = fun x ↦ x ^ α - (1 + α * (id x - 1)) := by ext x; dsimp [f, id_eq]; ring
      rw [heq]
      convert hp.sub (((hasDerivAt_id s).sub_const 1).const_mul α |>.const_add 1) using 1
      ring
    have hf_anti : AntitoneOn f (Set.Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
      · exact fun s hs ↦ (((continuousAt_id.rpow_const (Or.inr hα0.le)).sub continuousAt_const).sub
          ((continuousAt_id.sub continuousAt_const).const_mul α)).continuousWithinAt
      · rw [interior_Icc]
        exact fun s hs ↦ (hf_deriv s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        rw [(hf_deriv s hs).deriv]
        have hle1 : s ^ (α - 1) ≤ 1 := Real.rpow_le_one hs.1.le hs.2.le hsub1.le
        exact mul_nonpos_of_nonneg_of_nonpos hα0.le (by linarith)
    let c₂ : ℝ := 2 * α * (α - 1) * (2 : ℝ) ^ (-α)
    have hc₂_nn : 0 ≤ c₂ := by positivity
    let h : ℝ → ℝ := fun s ↦ f s - c₂ * (1 - s) ^ 2
    let h' : ℝ → ℝ := fun s ↦ α * (s ^ (α - 1) - 1) + 2 * c₂ * (1 - s)
    have hh_deriv : ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 1, HasDerivAt h (h' s) s := fun s hs ↦ by
      have hp := Real.hasDerivAt_rpow_const (x := s) (p := α) (Or.inl (by linarith [hs.1]))
      have hf' := hp.sub (((hasDerivAt_id s).sub_const 1).const_mul α |>.const_add 1)
      have hsq := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 2).const_mul c₂
      convert hf'.sub hsq using 1
      · ext u; simp [h, f]; ring
      · simp [h']; ring
    have hh'_deriv : ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 1,
        HasDerivAt h' (α * (α - 1) * s ^ (α - 2) - 2 * c₂) s := fun s hs ↦ by
      have hp := Real.hasDerivAt_rpow_const (x := s) (p := α - 1) (Or.inl (by linarith [hs.1]))
      have h1 := (hp.sub_const 1).const_mul α
      have h2 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul (2 * c₂)
      have heq : h' = fun y ↦ α * (y ^ (α - 1) - 1) + 2 * c₂ * (1 - id y) := by
        ext y; simp [h']
      rw [heq]
      convert h1.add h2 using 1
      rw [show α - 1 - 1 = α - 2 by ring]; ring
    have hh'_mono : MonotoneOn h' (Set.Icc (1 / 2) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) 1) ?_ ?_ ?_
      · exact fun s hs ↦ ((((continuousAt_id.rpow_const (Or.inr hsub1.le)).sub
          continuousAt_const).const_mul α).add
          ((continuousAt_const.sub continuousAt_id).const_mul (2 * c₂))).continuousWithinAt
      · rw [interior_Icc]
        exact fun s hs ↦ (hh'_deriv s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        rw [(hh'_deriv s hs).deriv]
        have hpow_ge : (2 : ℝ) ^ (2 - α) ≤ s ^ (α - 2) := by
          have hinv : (2 : ℝ) ^ (2 - α) = (1 / 2 : ℝ) ^ (α - 2) := by
            rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub]
          rw [hinv]
          exact Real.rpow_le_rpow (by norm_num) hs.1.le (sub_nonneg.mpr hα)
        have h4 : (2 : ℝ) ^ (2 - α) = 4 * (2 : ℝ) ^ (-α) := by
          rw [show (2 : ℝ) - α = 2 + (-α) by ring, Real.rpow_add two_pos]; norm_num
        rw [h4] at hpow_ge
        have hmul := mul_le_mul_of_nonneg_left hpow_ge (by positivity : 0 ≤ α * (α - 1))
        dsimp only [c₂]; linarith
    have hh_anti : AntitoneOn h (Set.Icc (1 / 2) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1) ?_ ?_ ?_
      · exact fun s hs ↦ ((((continuousAt_id.rpow_const (Or.inr hα0.le)).sub
          continuousAt_const).sub ((continuousAt_id.sub continuousAt_const).const_mul α)).sub
          (((continuousAt_const.sub continuousAt_id).pow 2).const_mul c₂)).continuousWithinAt
      · rw [interior_Icc]
        exact fun s hs ↦ (hh_deriv s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        rw [(hh_deriv s hs).deriv]
        have hm := hh'_mono ⟨hs.1.le, hs.2.le⟩ ⟨by norm_num, le_rfl⟩ hs.2.le
        have h1 : h' 1 = 0 := by simp [h']
        linarith
    have hIcc_bound : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, c₂ * (1 - s) ^ 2 ≤ f s := fun s hs ↦ by
      have hge := hh_anti hs ⟨by norm_num, le_rfl⟩ hs.2
      have h1 : h 1 = 0 := by simp [h, f]
      dsimp only [h] at hge; linarith
    have h2_le_3 : (3 : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-α) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_neg zero_le_two]
      exact inv_anti₀ (Real.rpow_pos_of_pos two_pos α)
        (Real.rpow_le_rpow zero_le_two (by norm_num) hα0.le)
    rw [abs_of_nonpos (sub_nonpos.mpr ht1), neg_sub]
    rcases le_or_gt t (1 / 2) with ht12 | ht12
    · have hf12 : (1 / 2 : ℝ) * α * (α - 1) * (2 : ℝ) ^ (-α) ≤ f (1 / 2) := by
        have h12 := hIcc_bound (1 / 2) ⟨le_rfl, by norm_num⟩
        dsimp only [c₂] at h12; linarith
      have hf_ge : (1 / 2 : ℝ) * α * (α - 1) * (2 : ℝ) ^ (-α) ≤ f t :=
        hf12.trans (hf_anti ⟨ht, ht1⟩ ⟨by norm_num, by norm_num⟩ ht12)
      have h94 : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ α := by
        have hsq : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
        exact hsq.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα)
      have h23 : (3 : ℝ) ^ (-α) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-α) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_neg zero_le_two]
        have hdiv : (3 : ℝ) ^ α = (3 / 2 : ℝ) ^ α * (2 : ℝ) ^ α := by
          rw [← Real.mul_rpow (by norm_num) zero_le_two]; norm_num
        rw [hdiv, inv_le_iff_one_le_mul₀ (by positivity)]
        have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos α
        have hprod_eq : 1 / 2 * ((2 : ℝ) ^ α)⁻¹ * ((3 / 2 : ℝ) ^ α * (2 : ℝ) ^ α) =
            (3 / 2 : ℝ) ^ α / 2 := by
          field_simp [h2a_pos.ne']
        rw [hprod_eq]
        linarith
      have h1t_pow : (1 - t) ^ α ≤ 1 :=
        Real.rpow_le_one (by linarith) (by linarith) hα0.le
      calc
        α * (α - 1) * (3 : ℝ) ^ (-α) * (1 - t) ^ α
          ≤ α * (α - 1) * (3 : ℝ) ^ (-α) * 1 := by gcongr
        _ = α * (α - 1) * (3 : ℝ) ^ (-α) := by ring
        _ ≤ α * (α - 1) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-α)) := by gcongr
        _ = (1 / 2 : ℝ) * α * (α - 1) * (2 : ℝ) ^ (-α) := by ring
        _ ≤ f t := hf_ge
    · have ht_icc := hIcc_bound t ⟨ht12.le, ht1⟩
      have h1t_pow : (1 - t) ^ α ≤ (1 - t) ^ 2 := by
        rw [← Real.rpow_two (1 - t)]
        exact Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) zero_le_two hα
      have hc_le : α * (α - 1) * (3 : ℝ) ^ (-α) ≤ 2 * α * (α - 1) * (2 : ℝ) ^ (-α) := by
        have hmul := mul_le_mul_of_nonneg_left h2_le_3 (by positivity : 0 ≤ α * (α - 1))
        linarith [mul_nonneg (by positivity : 0 ≤ α * (α - 1))
          (Real.rpow_nonneg zero_le_two (-α))]
      calc
        α * (α - 1) * (3 : ℝ) ^ (-α) * (1 - t) ^ α
          ≤ 2 * α * (α - 1) * (2 : ℝ) ^ (-α) * (1 - t) ^ 2 :=
            mul_le_mul hc_le h1t_pow (Real.rpow_nonneg (by linarith) α) (by positivity)
        _ ≤ f t := ht_icc
  · rw [abs_of_pos (sub_pos.mpr ht1)]
    let h : ℝ → ℝ := fun s ↦ f s - (s - 1) ^ α
    have hh_deriv : ∀ s ∈ Set.Ioi (1 : ℝ),
        HasDerivAt h (α * (s ^ (α - 1) - 1 - (s - 1) ^ (α - 1))) s := fun s hs ↦ by
      have hf' := (Real.hasDerivAt_rpow_const (x := s) (p := α)
        (Or.inl (zero_lt_one.trans hs).ne')).sub
        (((hasDerivAt_id s).sub_const 1).const_mul α |>.const_add 1)
      have hs1 := ((hasDerivAt_id s).sub_const 1).rpow_const (p := α)
        (Or.inl (sub_pos.mpr hs).ne')
      have heq : h = fun u ↦ (u ^ α - (1 + α * (id u - 1))) - (id u - 1) ^ α := by
        ext u; dsimp [h, f, id_eq]; ring
      rw [heq]
      convert hf'.sub hs1 using 1
      dsimp [id_eq]; ring
    have hh_mono : MonotoneOn h (Set.Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
      · exact fun s hs ↦ (((continuousAt_id.rpow_const (Or.inr hα0.le)).sub continuousAt_const).sub
          ((continuousAt_id.sub continuousAt_const).const_mul α) |>.sub
          ((continuousAt_id.sub continuousAt_const).rpow_const (Or.inr hα0.le))).continuousWithinAt
      · rw [interior_Ici]
        exact fun s hs ↦ (hh_deriv s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro s hs
        rw [(hh_deriv s hs).deriv]
        have hadd := rpow_add_rpow_le_add_rpow (by linarith : 1 ≤ α - 1)
          (sub_pos.mpr hs).le zero_le_one
        rw [sub_add_cancel, Real.one_rpow] at hadd
        exact mul_nonneg hα0.le (by linarith)
    have hge := hh_mono Set.self_mem_Ici ht1.le ht1.le
    have h1 : h 1 = 0 := by simp [h, f, Real.zero_rpow hα0.ne']
    have hft_ge : (t - 1) ^ α ≤ f t := by dsimp only [h] at hge; linarith
    have hconst_le : α * (α - 1) * (3 : ℝ) ^ (-α) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num),
        mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) α), one_mul]
      exact mul_sub_one_le_three_rpow hα
    calc
      α * (α - 1) * (3 : ℝ) ^ (-α) * (t - 1) ^ α
        ≤ 1 * (t - 1) ^ α :=
          mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg (sub_pos.mpr ht1).le α)
      _ = (t - 1) ^ α := one_mul _
      _ ≤ f t := hft_ge

end ScalarBounds

/-! ### Lower comparison bounds (`[B-C-G2]` Proposition 3.2, equation `(11.4)`) -/

section LowerBounds

variable {E : Type*} [MeasurableSpace E]

private lemma integral_tsallisScalar_eq_toReal_tsallisDiv {α : ℝ} (hα : 1 < α)
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hfin : tsallisDiv α ν μ ≠ ∞) :
    ∫ x, tsallisScalar α (ν.rnDeriv μ x).toReal ∂μ = (tsallisDiv α ν μ).toReal := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hνμ : ν ≪ μ := ac_of_tsallisDiv_ne_top hα hfin
  have hdens : IsProbDensity μ (fun x ↦ (ν.rnDeriv μ x).toReal) :=
    isProbDensity_toReal_rnDeriv_of_ac hνμ
  have hf_lp := memLp_toReal_rnDeriv_of_tsallisDiv_ne_top hα hfin
  have hf_pow_int := integrable_rpow_of_ae_nonneg_memLp hα0 hdens.ae_nonneg hf_lp
  have hf_sub_int : Integrable (fun x ↦ (ν.rnDeriv μ x).toReal - 1) μ :=
    hdens.integrable.sub (integrable_const 1)
  have h_eq_fn : (fun x ↦ tsallisScalar α (ν.rnDeriv μ x).toReal) =
      fun x ↦ (α - 1)⁻¹ * (((ν.rnDeriv μ x).toReal ^ α - 1) -
        α * ((ν.rnDeriv μ x).toReal - 1)) := funext fun x ↦ by
    simp only [tsallisScalar, div_eq_inv_mul]
  have h_sub_zero : ∫ x, ((ν.rnDeriv μ x).toReal - 1) ∂μ = 0 := by
    rw [integral_sub hdens.integrable (integrable_const 1), hdens.integral_eq_one,
      integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self]
  have hT_eq : tsallisDiv α ν μ =
      ENNReal.ofReal ((α - 1)⁻¹ * ((∫ x, (ν.rnDeriv μ x).toReal ^ α ∂μ) - 1)) := by
    have htmp := tsallisDiv_withDensity_of_memLp hα hdens hf_lp
    rwa [withDensity_toReal_rnDeriv_eq hνμ] at htmp
  have hT_nn : 0 ≤ (α - 1)⁻¹ * ((∫ x, (ν.rnDeriv μ x).toReal ^ α ∂μ) - 1) := by
    have h1le : 1 ≤ ∫ x, (ν.rnDeriv μ x).toReal ^ α ∂μ := by
      have hle1 : (1 : ℝ≥0∞) ≤ eLpNorm (fun x ↦ (ν.rnDeriv μ x).toReal) (ENNReal.ofReal α) μ :=
        one_le_eLpNorm_of_probDensity hα hdens
      have hpow := ENNReal.toReal_mono hf_lp.eLpNorm_ne_top hle1
      rw [ENNReal.toReal_one] at hpow
      have hrpow := Real.one_le_rpow hpow hα0.le
      rw [eLpNorm_toReal_rpow_eq_integral_abs_rpow hα0 hf_lp] at hrpow
      refine hrpow.trans_eq (integral_congr_ae (hdens.ae_nonneg.mono fun _ hfx ↦ ?_))
      dsimp only; rw [abs_of_nonneg hfx]
    exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hα).le) (sub_nonneg.mpr h1le)
  have hint1 : Integrable (fun x ↦ (ν.rnDeriv μ x).toReal ^ α - 1) μ :=
    hf_pow_int.sub (integrable_const 1)
  have hint2 : Integrable (fun x ↦ α * ((ν.rnDeriv μ x).toReal - 1)) μ :=
    hf_sub_int.const_mul α
  have hint_split : ∫ x, (((ν.rnDeriv μ x).toReal ^ α - 1) -
      α * ((ν.rnDeriv μ x).toReal - 1)) ∂μ = (∫ x, (ν.rnDeriv μ x).toReal ^ α ∂μ) - 1 := by
    rw [integral_sub hint1 hint2, integral_sub hf_pow_int (integrable_const 1),
      integral_const_mul, h_sub_zero, mul_zero, sub_zero, integral_const, probReal_univ,
      smul_eq_mul, mul_one]
  rw [h_eq_fn, integral_const_mul, hint_split, hT_eq, ENNReal.toReal_ofReal hT_nn]

private lemma setIntegral_sq_ge_rpow_of_le_two {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2)
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hfin : tsallisDiv α ν μ ≠ ∞) (A : Set E) (hA : MeasurableSet A)
    (hA_sub : ∀ x ∈ A, |(ν.rnDeriv μ x).toReal - 1| ≤ 1) :
    (∫ x in A, |(ν.rnDeriv μ x).toReal - 1| ^ α ∂μ) ^ (2 / α) ≤
      ∫ x in A, ((ν.rnDeriv μ x).toReal - 1) ^ 2 ∂μ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hf_sub := (memLp_rnDeriv_sub_one_of_tsallisDiv_ne_top hα hfin).1
  have h_abs_int : Integrable (fun x ↦ |(ν.rnDeriv μ x).toReal - 1| ^ α) μ :=
    integrable_abs_rpow_of_memLp hα0 hf_sub
  have h_sq_intOn : IntegrableOn (fun x ↦ ((ν.rnDeriv μ x).toReal - 1) ^ 2) A μ := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ A)
      (hC := ENNReal.coe_ne_top)).mono'
      ((((Measure.measurable_rnDeriv ν μ).ennreal_toReal.sub_const 1).pow_const
        2)).aestronglyMeasurable
      ((ae_restrict_mem hA).mono fun x hx ↦ ?_)
    have hx1 := hA_sub x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [abs_nonneg ((ν.rnDeriv μ x).toReal - 1)]
  let f : E → ℝ≥0∞ := A.indicator fun x ↦ ENNReal.ofReal (((ν.rnDeriv μ x).toReal - 1) ^ 2)
  let g : E → ℝ≥0∞ := A.indicator fun _ ↦ 1
  have hf_meas : AEMeasurable f μ :=
    (((((Measure.measurable_rnDeriv ν μ).ennreal_toReal.sub_const 1).pow_const
      2).ennreal_ofReal).indicator hA).aemeasurable
  have hg_meas : AEMeasurable g μ := (measurable_const.indicator hA).aemeasurable
  have hp : 0 ≤ α / 2 := by positivity
  have hq : 0 ≤ 1 - α / 2 := by linarith
  have hpq : α / 2 + (1 - α / 2) = 1 := by ring
  have hholder := ENNReal.lintegral_mul_norm_pow_le hf_meas hg_meas hp hq hpq
  have hlhs_eq : ∫⁻ x, f x ^ (α / 2) * g x ^ (1 - α / 2) ∂μ =
      ENNReal.ofReal (∫ x in A, |(ν.rnDeriv μ x).toReal - 1| ^ α ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal h_abs_int.integrableOn
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A
    · dsimp only [f, g]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        ENNReal.one_rpow, mul_one, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hp,
        ← sq_abs ((ν.rnDeriv μ x).toReal - 1), ← Real.rpow_natCast,
        ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
    · dsimp only [f, g]
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
        ENNReal.zero_rpow_of_pos (by positivity), zero_mul]
  have hf_int_eq : ∫⁻ x, f x ∂μ =
      ENNReal.ofReal (∫ x in A, ((ν.rnDeriv μ x).toReal - 1) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal h_sq_intOn
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), ← lintegral_indicator hA]
  have hg_le : (∫⁻ x, g x ∂μ) ^ (1 - α / 2) ≤ 1 := by
    rw [lintegral_indicator_const hA, one_mul]
    exact (ENNReal.rpow_le_rpow prob_le_one hq).trans_eq (ENNReal.one_rpow _)
  rw [hlhs_eq, hf_int_eq, ENNReal.ofReal_rpow_of_nonneg (setIntegral_nonneg hA fun _ _ ↦
    sq_nonneg _) hp] at hholder
  have hholder' : ENNReal.ofReal (∫ x in A, |(ν.rnDeriv μ x).toReal - 1| ^ α ∂μ) ≤
      ENNReal.ofReal ((∫ x in A, ((ν.rnDeriv μ x).toReal - 1) ^ 2 ∂μ) ^ (α / 2)) :=
    hholder.trans (mul_le_of_le_one_right zero_le hg_le)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
    (setIntegral_nonneg hA fun _ _ ↦ sq_nonneg _) _)).mp hholder'
  have hrpow := Real.rpow_le_rpow
    (setIntegral_nonneg hA fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hreal
    (by positivity : 0 ≤ 2 / α)
  rwa [← Real.rpow_mul (setIntegral_nonneg hA fun _ _ ↦ sq_nonneg _),
    div_mul_div_cancel₀ two_ne_zero, div_self hα0.ne', Real.rpow_one] at hrpow

private lemma rpow_add_ge_half_min {q a b : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 / 2 * min (a + b) ((a + b) ^ q) ≤ a ^ q + b := by
  set c := a + b
  rcases le_or_gt c 1 with hc1 | hc1
  · have hb1 : b ≤ 1 := by linarith
    have hbq : b ^ q ≤ b := Real.rpow_le_self_of_le_one hb hb1 hq1
    have hconv : ((a + b) / 2) ^ q ≤ (a ^ q + b ^ q) / 2 := by
      have h2 := (convexOn_rpow hq1).2 (x := a) (y := b) ha hb
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at h2
      rw [show (a + b) / 2 = 1 / 2 * a + 1 / 2 * b by ring]
      linarith
    have h2pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 - q) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hsum_q : 1 / 2 * c ^ q ≤ a ^ q + b ^ q := by
      have hdiv : c ^ q / (2 : ℝ) ^ q ≤ (a ^ q + b ^ q) / 2 := by
        rwa [Real.div_rpow (by linarith) zero_le_two] at hconv
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (2 : ℝ) ^ q)
      have h1 : (2 : ℝ) ^ q * (c ^ q / (2 : ℝ) ^ q) = c ^ q := by
        rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos two_pos q).ne']
      have h2 : (2 : ℝ) ^ q * ((a ^ q + b ^ q) / 2) = (2 : ℝ) ^ (q - 1) * (a ^ q + b ^ q) := by
        rw [← mul_div_assoc, mul_div_right_comm, show (2 : ℝ) ^ q / 2 = (2 : ℝ) ^ (q - 1) by
          rw [Real.rpow_sub two_pos, Real.rpow_one]]
      rw [h1, h2] at hmul
      have hinv := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg zero_le_two (1 - q))
      rw [← mul_assoc, ← Real.rpow_add two_pos, show (1 - q) + (q - 1) = 0 by ring,
        Real.rpow_zero, one_mul] at hinv
      exact (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (by linarith) q)).trans hinv
    have hmin : min c (c ^ q) ≤ c ^ q := min_le_right _ _
    linarith [(mul_le_mul_of_nonneg_left hmin (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hsum_q]
  · have hmin : min c (c ^ q) ≤ c := min_le_left _ _
    have ha_diff : -(1 / 4 : ℝ) ≤ a ^ q - a := by
      rcases le_or_gt a 1 with ha1 | ha1
      · have hq_le : a ^ 2 ≤ a ^ q := by
          rw [← Real.rpow_two a]
          exact Real.rpow_le_rpow_of_exponent_ge' ha ha1 (by linarith : 0 ≤ q) hq2
        nlinarith [sq_nonneg (a - 1 / 2)]
      · have hle : a ≤ a ^ q := Real.self_le_rpow_of_one_le ha1.le hq1
        linarith
    nlinarith

/-- Lower bound on `tsallisDiv` in terms of `pearsonVajdaDist` for $1 < \alpha \le 2$:
$\frac{3}{16} \min(\chi_\alpha(\nu, \mu), \chi_\alpha(\nu, \mu)^{2/\alpha}) \le
T_\alpha(\nu \Vert \mu)$. -/
theorem min_pearsonVajdaDist_le_tsallisDiv {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2)
    (ν μ : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    ENNReal.ofReal (3 / 16 : ℝ) *
        min (pearsonVajdaDist α ν μ) (pearsonVajdaDist α ν μ ^ (2 / α)) ≤
      tsallisDiv α ν μ := by
  by_cases hfin : tsallisDiv α ν μ = ∞
  · rw [hfin]; exact le_top
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hνμ : ν ≪ μ := ac_of_tsallisDiv_ne_top hα hfin
  have ⟨hsub_lp, hchi_ne_top⟩ := memLp_rnDeriv_sub_one_of_tsallisDiv_ne_top hα hfin
  have hint_abs := integrable_abs_rpow_of_memLp hα0 hsub_lp
  have hdens := isProbDensity_toReal_rnDeriv_of_ac hνμ
  have hts_eq := integral_tsallisScalar_eq_toReal_tsallisDiv hα hfin
  let A : Set E := {x | |(ν.rnDeriv μ x).toReal - 1| ≤ 1}
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_abs.measurable.comp
      ((Measure.measurable_rnDeriv ν μ).ennreal_toReal.sub_const 1)) measurable_const
  let I₁ : ℝ := ∫ x in A, |(ν.rnDeriv μ x).toReal - 1| ^ α ∂μ
  let I₂ : ℝ := ∫ x in Aᶜ, |(ν.rnDeriv μ x).toReal - 1| ^ α ∂μ
  have hI₁_nn : 0 ≤ I₁ := setIntegral_nonneg hA fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hI₂_nn : 0 ≤ I₂ := setIntegral_nonneg hA.compl fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hchi_eq : pearsonVajdaDist α ν μ = ENNReal.ofReal (I₁ + I₂) := by
    rw [pearsonVajdaDist_of_ac α hνμ, ← ofReal_integral_eq_lintegral_ofReal hint_abs
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← integral_add_compl hA hint_abs]
  have h_ts_int : Integrable (fun x ↦ tsallisScalar α (ν.rnDeriv μ x).toReal) μ := by
    have hf_lp := memLp_toReal_rnDeriv_of_tsallisDiv_ne_top hα hfin
    have hpow_int := integrable_rpow_of_ae_nonneg_memLp hα0 hdens.ae_nonneg hf_lp
    have hlin_int := (hdens.integrable.sub (integrable_const 1)).const_mul α
    refine ((hpow_int.sub (integrable_const 1)).sub hlin_int).div_const (α - 1)
  have h_min_int : Integrable (fun x ↦
      3 / 8 * min (((ν.rnDeriv μ x).toReal - 1) ^ 2)
        (|(ν.rnDeriv μ x).toReal - 1| ^ α)) μ := by
    refine (hint_abs.const_mul (3 / 8 : ℝ)).mono'
      ((((((Measure.measurable_rnDeriv ν μ).ennreal_toReal.sub_const 1).pow_const 2).min
        ((continuous_abs.measurable.comp
          ((Measure.measurable_rnDeriv ν μ).ennreal_toReal.sub_const 1)).pow_const α)).const_mul
        (3 / 8 : ℝ)).aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
    have hmin_nn : 0 ≤ min (((ν.rnDeriv μ x).toReal - 1) ^ 2)
        (|(ν.rnDeriv μ x).toReal - 1| ^ α) :=
      le_min (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) hmin_nn)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  have h_split_min :
      3 / 8 * (∫ x in A, ((ν.rnDeriv μ x).toReal - 1) ^ 2 ∂μ + I₂) ≤
        (tsallisDiv α ν μ).toReal := by
    have hpt : ∀ x : E, 3 / 8 * min (((ν.rnDeriv μ x).toReal - 1) ^ 2)
        (|(ν.rnDeriv μ x).toReal - 1| ^ α) ≤ tsallisScalar α (ν.rnDeriv μ x).toReal := fun x ↦
      three_eighths_min_le_tsallisScalar hα hα2 ENNReal.toReal_nonneg
    have hle := (integral_mono h_min_int h_ts_int hpt).trans_eq hts_eq
    rw [integral_const_mul, ← integral_add_compl hA (h_min_int.div_const (3 / 8) |>.congr
      (Filter.Eventually.of_forall fun x ↦ by simp))] at hle
    have hA_eq : ∫ x in A, min (((ν.rnDeriv μ x).toReal - 1) ^ 2)
        (|(ν.rnDeriv μ x).toReal - 1| ^ α) ∂μ =
        ∫ x in A, ((ν.rnDeriv μ x).toReal - 1) ^ 2 ∂μ := by
      refine setIntegral_congr_fun hA fun x hx ↦ ?_
      have hx1 : |(ν.rnDeriv μ x).toReal - 1| ≤ 1 := hx
      rw [← sq_abs ((ν.rnDeriv μ x).toReal - 1), ← Real.rpow_two]
      exact min_eq_left (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hx1 hα0.le hα2)
    have hAc_eq : ∫ x in Aᶜ, min (((ν.rnDeriv μ x).toReal - 1) ^ 2)
        (|(ν.rnDeriv μ x).toReal - 1| ^ α) ∂μ = I₂ := by
      refine setIntegral_congr_fun hA.compl fun x hx ↦ ?_
      have hx1 : 1 < |(ν.rnDeriv μ x).toReal - 1| := not_le.mp hx
      rw [← sq_abs ((ν.rnDeriv μ x).toReal - 1), ← Real.rpow_two]
      exact min_eq_right (Real.rpow_le_rpow_of_exponent_le hx1.le hα2)
    rwa [hA_eq, hAc_eq] at hle
  have hI₁_le := setIntegral_sq_ge_rpow_of_le_two hα hα2 hfin A hA fun _ hx ↦ hx
  have h_real_bound : 3 / 16 * min (I₁ + I₂) ((I₁ + I₂) ^ (2 / α)) ≤ (tsallisDiv α ν μ).toReal := by
    have hq1 : 1 ≤ 2 / α := (one_le_div hα0).mpr hα2
    have hq2 : 2 / α ≤ 2 := (div_le_iff₀ hα0).mpr (by linarith)
    have hr := rpow_add_ge_half_min hq1 hq2 hI₁_nn hI₂_nn
    nlinarith
  have henn : ENNReal.ofReal (3 / 16 * min (I₁ + I₂) ((I₁ + I₂) ^ (2 / α))) ≤
      ENNReal.ofReal (tsallisDiv α ν μ).toReal := ENNReal.ofReal_le_ofReal h_real_bound
  rw [ENNReal.ofReal_toReal hfin, ENNReal.ofReal_mul (by norm_num)] at henn
  refine le_trans ?_ henn
  rw [hchi_eq, ENNReal.ofReal_rpow_of_nonneg (add_nonneg hI₁_nn hI₂_nn) (by positivity)]
  rcases le_total (I₁ + I₂) ((I₁ + I₂) ^ (2 / α)) with hle | hle
  · rw [min_eq_left hle, min_eq_left (ENNReal.ofReal_le_ofReal hle)]
  · rw [min_eq_right hle, min_eq_right (ENNReal.ofReal_le_ofReal hle)]

/-- Solved form of `min_pearsonVajdaDist_le_tsallisDiv` for $1 < \alpha \le 2$:
$\chi_\alpha(\nu, \mu) \le \max(\frac{16}{3} T_\alpha, (\frac{16}{3} T_\alpha)^{\alpha/2})$. -/
theorem pearsonVajdaDist_le_tsallisDiv_of_le_two {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2)
    (ν μ : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    pearsonVajdaDist α ν μ ≤
      max (ENNReal.ofReal (16 / 3 : ℝ) * tsallisDiv α ν μ)
        ((ENNReal.ofReal (16 / 3 : ℝ) * tsallisDiv α ν μ) ^ (α / 2)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hmin := min_pearsonVajdaDist_le_tsallisDiv hα hα2 ν μ
  have hmul : min (pearsonVajdaDist α ν μ) (pearsonVajdaDist α ν μ ^ (2 / α)) ≤
      ENNReal.ofReal (16 / 3 : ℝ) * tsallisDiv α ν μ := by
    have hstep := mul_le_mul_of_nonneg_left hmin (zero_le (a := ENNReal.ofReal (16 / 3 : ℝ)))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
      show (16 / 3 : ℝ) * (3 / 16) = 1 by norm_num, ENNReal.ofReal_one, one_mul] at hstep
    exact hstep
  rcases le_total (pearsonVajdaDist α ν μ) 1 with hle1 | hge1
  · have h2α : 1 ≤ 2 / α := (one_le_div hα0).mpr hα2
    have hpow_le : pearsonVajdaDist α ν μ ^ (2 / α) ≤ pearsonVajdaDist α ν μ := by
      conv_rhs => rw [← ENNReal.rpow_one (pearsonVajdaDist α ν μ)]
      exact ENNReal.rpow_le_rpow_of_exponent_ge hle1 h2α
    rw [min_eq_right hpow_le] at hmul
    have hr := ENNReal.rpow_le_rpow hmul (by positivity : 0 ≤ α / 2)
    rw [← ENNReal.rpow_mul, div_mul_div_cancel₀ hα0.ne', div_self two_ne_zero,
      ENNReal.rpow_one] at hr
    exact hr.trans (le_max_right _ _)
  · have h2α : 1 ≤ 2 / α := (one_le_div hα0).mpr hα2
    have hle_pow : pearsonVajdaDist α ν μ ≤ pearsonVajdaDist α ν μ ^ (2 / α) := by
      conv_lhs => rw [← ENNReal.rpow_one (pearsonVajdaDist α ν μ)]
      exact ENNReal.rpow_le_rpow_of_exponent_le hge1 h2α
    rw [min_eq_left hle_pow] at hmul
    exact hmul.trans (le_max_left _ _)

/-- Simplified solved form (line `1575` of `arXiv:2510.26002v1`) for $1 < \alpha \le 2$:
$\chi_\alpha(\nu, \mu) \le \frac{16}{3} \max(T_\alpha, T_\alpha^{\alpha/2})$. -/
theorem pearsonVajdaDist_le_mul_max_tsallisDiv_of_le_two {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2)
    (ν μ : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    pearsonVajdaDist α ν μ ≤
      ENNReal.ofReal (16 / 3 : ℝ) * max (tsallisDiv α ν μ) (tsallisDiv α ν μ ^ (α / 2)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  refine (pearsonVajdaDist_le_tsallisDiv_of_le_two hα hα2 ν μ).trans (max_le ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le
  · rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    have hc_le : ENNReal.ofReal (16 / 3 : ℝ) ^ (α / 2) ≤ ENNReal.ofReal (16 / 3 : ℝ) := by
      conv_rhs => rw [← ENNReal.rpow_one (ENNReal.ofReal (16 / 3 : ℝ))]
      exact ENNReal.rpow_le_rpow_of_exponent_le
        (ENNReal.one_le_ofReal.mpr (by norm_num)) (by linarith)
    exact (mul_le_mul_of_nonneg_right hc_le zero_le).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le)

/-- Lower bound on `tsallisDiv` in terms of `pearsonVajdaDist` for $2 \le \alpha$:
$\alpha 3^{-\alpha} \chi_\alpha(\nu, \mu) \le T_\alpha(\nu \Vert \mu)$. -/
theorem mul_pearsonVajdaDist_le_tsallisDiv {α : ℝ} (hα : 2 ≤ α) (ν μ : Measure E)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    ENNReal.ofReal (α * (3 : ℝ) ^ (-α)) * pearsonVajdaDist α ν μ ≤ tsallisDiv α ν μ := by
  by_cases hfin : tsallisDiv α ν μ = ∞
  · rw [hfin]; exact le_top
  have hα1 : 1 < α := by linarith
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hνμ : ν ≪ μ := ac_of_tsallisDiv_ne_top hα1 hfin
  have ⟨hsub_lp, _⟩ := memLp_rnDeriv_sub_one_of_tsallisDiv_ne_top hα1 hfin
  have hint_abs := integrable_abs_rpow_of_memLp hα0 hsub_lp
  have hdens := isProbDensity_toReal_rnDeriv_of_ac hνμ
  have hts_eq := integral_tsallisScalar_eq_toReal_tsallisDiv hα1 hfin
  have h_ts_int : Integrable (fun x ↦ tsallisScalar α (ν.rnDeriv μ x).toReal) μ := by
    have hf_lp := memLp_toReal_rnDeriv_of_tsallisDiv_ne_top hα1 hfin
    have hpow_int := integrable_rpow_of_ae_nonneg_memLp hα0 hdens.ae_nonneg hf_lp
    have hlin_int := (hdens.integrable.sub (integrable_const 1)).const_mul α
    refine ((hpow_int.sub (integrable_const 1)).sub hlin_int).div_const (α - 1)
  have hle : α * (3 : ℝ) ^ (-α) * ∫ x, |(ν.rnDeriv μ x).toReal - 1| ^ α ∂μ ≤
      (tsallisDiv α ν μ).toReal := by
    rw [← integral_const_mul]
    refine (integral_mono (hint_abs.const_mul _) h_ts_int fun x ↦
      alpha_three_neg_rpow_le_tsallisScalar hα ENNReal.toReal_nonneg).trans_eq hts_eq
  have henn := ENNReal.ofReal_le_ofReal hle
  rw [ENNReal.ofReal_toReal hfin, ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint_abs
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← pearsonVajdaDist_of_ac α hνμ] at henn
  exact henn

/-- Solved form of `mul_pearsonVajdaDist_le_tsallisDiv` for $2 \le \alpha$:
$\chi_\alpha(\nu, \mu) \le \alpha^{-1} 3^\alpha T_\alpha(\nu \Vert \mu)$. -/
theorem pearsonVajdaDist_le_tsallisDiv_of_two_le {α : ℝ} (hα : 2 ≤ α) (ν μ : Measure E)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    pearsonVajdaDist α ν μ ≤ ENNReal.ofReal (α⁻¹ * (3 : ℝ) ^ α) * tsallisDiv α ν μ := by
  have hα0 : 0 < α := by linarith
  have hc_pos : 0 < α * (3 : ℝ) ^ (-α) := by positivity
  have hmul := mul_le_mul_of_nonneg_left (mul_pearsonVajdaDist_le_tsallisDiv hα ν μ)
    (zero_le (a := ENNReal.ofReal (α⁻¹ * (3 : ℝ) ^ α)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show (α⁻¹ * (3 : ℝ) ^ α) * (α * (3 : ℝ) ^ (-α)) = 1 by
      rw [mul_mul_mul_comm, inv_mul_cancel₀ hα0.ne', ← Real.rpow_add (by norm_num),
        add_neg_cancel, Real.rpow_zero, mul_one],
    ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

end LowerBounds

end Papers.arxiv_2510_26002
