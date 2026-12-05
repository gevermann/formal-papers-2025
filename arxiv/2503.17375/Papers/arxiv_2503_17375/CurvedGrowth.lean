module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott A. McKinley, Gary A. Hoover,
   "Inequality and Mobility in a Minimal Model for Evolving Income Distributions",
   arXiv:2503.17375 (v1), https://arxiv.org/abs/2503.17375. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17375.Defs
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.LogNormal.Quantile
import PaperLib.Probability.Cdf.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue

/-!
# Curved Growth with No Mixing (`arXiv:2503.17375v1`, Section 3.2)

This module formalizes Section 3.2 (`prop:curved-rp-nomix`) of McKinley and Hoover (*Inequality
and Mobility in a Minimal Model for Evolving Income Distributions*, `arXiv:2503.17375v1`) under
standard Lean axioms, including the repair of the missing `q` factor in the characteristic
Jacobian denominator and a counterexample to the unrepaired density formula.

## Main Definitions & Results

* `Papers.«arxiv-2503.17375».curvedCharMap`, `curvedCharPreimage`, `curvedNoMixCDF`,
  `curvedNoMixPDF` — characteristic map `exp(α(F₀ q) t) q`, its positive preimage `q(x, t)`,
  and the no-mixing curved-growth CDF `F(x, t) = F₀(q(x, t))` and repaired PDF `f(x, t)`.
* `Papers.«arxiv-2503.17375».curvedCharMap_hasDerivAt`, `curvedCharMap_deriv_pos`,
  `curvedCharMap_strictMonoOn`, `existsUnique_curvedCharPreimage`,
  `curvedCharPreimage_spec`, `hasDerivAt_curvedCharPreimage_x`,
  `hasDerivWithinAt_curvedCharPreimage_t`, `hasDerivAt_curvedCharPreimage_t` — regularity,
  strict monotonicity, unique inversion, and partial derivatives of characteristics.
* `Papers.«arxiv-2503.17375».exists_measure_cdf_eq_curvedNoMixCDF`,
  `sInf_curvedNoMixCDF_eq`, `curvedNoMix_quantile_eq`,
  `curvedNoMixPDF_eq_deriv_curvedNoMixCDF`, `curvedNoMixCDF_pde`,
  `curvedNoMixCDF_isIncomeCDFSolution` — probability measure realization, explicit quantile
  process `Q_p(t) = exp(α(p) t) Q_p(0)`, repaired spatial density derivative, transport PDE
  `eq:pde-nomix-cdf`, and full `IsIncomeCDFSolution`.
* `Papers.«arxiv-2503.17375».curvedNoMixPDF_missing_q_counterexample` — counterexample showing
  the printed formula in `income_ineq.tex:498` (omitting `q` from `1 + α'(F₀(q)) q f₀(q) t`) fails
  for `R(p) = 100 (e^p - 1)`, `f₀ = logNormalPDFReal 0 1`, `t = 1`, `q = e`.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_17375

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

/-! ### Private Helpers for Admissible Initial Densities and Growth Curves -/

private lemma integrableOn_of_isAdmissibleInitialPDF {f₀ : ℝ → ℝ}
    (hf₀ : IsAdmissibleInitialPDF f₀) :
    IntegrableOn f₀ (Set.Ioi 0) := by
  have hint := ((isAdmissibleInitialPDF_iff f₀).mp hf₀).2.2.2.1
  by_contra hn
  exact absurd (MeasureTheory.integral_undef hn) (by rw [hint]; norm_num)

private lemma intervalIntegrable_of_isAdmissibleInitialPDF {f₀ : ℝ → ℝ}
    (hf₀ : IsAdmissibleInitialPDF f₀) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable f₀ volume a b := by
  have hint := integrableOn_of_isAdmissibleInitialPDF hf₀
  rcases le_total a b with hab | hba
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hint.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha))
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hba |>.mpr
      (hint.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hb)))).symm

private lemma initialCDF_zero {f₀ F₀ : ℝ → ℝ}
    (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ) :
    F₀ 0 = 0 := by
  rw [hF₀ 0 le_rfl, intervalIntegral.integral_same]

private lemma initialCDF_hasDerivAt {f₀ F₀ : ℝ → ℝ} (hf₀ : IsAdmissibleInitialPDF f₀)
    (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt F₀ (f₀ x) x := by
  have hC1 := ((isAdmissibleInitialPDF_iff f₀).mp hf₀).1
  have hsm : StronglyMeasurableAtFilter f₀ (nhds x) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun y hy ↦ hC1.continuousOn.continuousAt (Ioi_mem_nhds hy)) x hx
  refine (intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_isAdmissibleInitialPDF hf₀ le_rfl hx.le) hsm
    (hC1.continuousOn.continuousAt (Ioi_mem_nhds hx))).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy; exact hF₀ y hy.le

private lemma initialCDF_continuousOn_Ici {f₀ F₀ : ℝ → ℝ} (hf₀ : IsAdmissibleInitialPDF f₀)
    (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ) :
    ContinuousOn F₀ (Set.Ici 0) := fun x hx ↦ by
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hcont := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_of_isAdmissibleInitialPDF hf₀ le_rfl (by linarith : 0 ≤ x + 1))
    Set.left_mem_uIcc
  have hsub : Set.uIcc (0 : ℝ) (x + 1) ∈ nhdsWithin x (Set.Ici 0) := by
    rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ x + 1)]
    exact mem_nhdsWithin.mpr ⟨Set.Iio (x + 1), isOpen_Iio, by simp, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
  have hcwa := hcont x
    (by rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ x + 1)]; exact ⟨hx0, by linarith⟩)
  exact (hcwa.mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall fun y hy ↦ hF₀ y (Set.mem_Ici.mp hy)) (hF₀ x hx0)

private lemma initialCDF_strictMonoOn {f₀ F₀ : ℝ → ℝ} (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ) :
    StrictMonoOn F₀ (Set.Ici 0) := fun x hx y hy hxy ↦ by
  rw [hF₀ x hx, hF₀ y hy]
  have hi2 := intervalIntegrable_of_isAdmissibleInitialPDF hf₀ hx hy
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_isAdmissibleInitialPDF hf₀ le_rfl hx) hi2
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on hi2
    (fun ξ hξ ↦ hf₀_pos ξ (lt_of_le_of_lt hx hξ.1)) hxy
  linarith

private lemma initialCDF_pos_of_pos {f₀ F₀ : ℝ → ℝ} (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {x : ℝ} (hx : 0 < x) : 0 < F₀ x :=
  initialCDF_zero hF₀ ▸
    initialCDF_strictMonoOn hf₀ hf₀_pos hF₀ (Set.mem_Ici.mpr le_rfl) hx.le hx

private lemma initialCDF_lt_one_of_pos {f₀ F₀ : ℝ → ℝ} (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {x : ℝ} (hx : 0 < x) : F₀ x < 1 := by
  have hint := integrableOn_of_isAdmissibleInitialPDF hf₀
  have h1 : ∫ ξ in Set.Ioi 0, f₀ ξ = 1 := ((isAdmissibleInitialPDF_iff f₀).mp hf₀).2.2.2.1
  have hunion := MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hx.le))
  rw [Set.Ioc_union_Ioi_eq_Ioi hx.le, h1, ← intervalIntegral.integral_of_le hx.le,
    ← hF₀ x hx.le] at hunion
  have hunion2 := MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hx.le)))
    (hint.mono_set (Set.Ioi_subset_Ioi (by linarith [hx] : (0 : ℝ) ≤ x + 1)))
  rw [Set.Ioc_union_Ioi_eq_Ioi (by linarith : x ≤ x + 1),
    ← intervalIntegral.integral_of_le (by linarith : x ≤ x + 1)] at hunion2
  have hp1 := intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegrable_of_isAdmissibleInitialPDF hf₀ hx.le (by linarith [hx] : 0 ≤ x + 1))
    (fun ξ hξ ↦ hf₀_pos ξ (hx.trans hξ.1)) (by linarith)
  have hp2 : 0 ≤ ∫ ξ in Set.Ioi (x + 1), f₀ ξ :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun ξ hξ ↦
      ((isAdmissibleInitialPDF_iff f₀).mp hf₀).2.1 ξ (by linarith [hx, Set.mem_Ioi.mp hξ])
  linarith

private lemma initialCDF_mem_Ioo {f₀ F₀ : ℝ → ℝ} (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {x : ℝ} (hx : 0 < x) : F₀ x ∈ Set.Ioo 0 1 :=
  ⟨initialCDF_pos_of_pos hf₀ hf₀_pos hF₀ hx, initialCDF_lt_one_of_pos hf₀ hf₀_pos hF₀ hx⟩

private lemma initialCDF_mem_Icc {f₀ F₀ : ℝ → ℝ} (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {x : ℝ} (hx : 0 ≤ x) : F₀ x ∈ Set.Icc 0 1 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [initialCDF_zero hF₀]; exact ⟨le_rfl, zero_le_one⟩
  · exact Set.Ioo_subset_Icc_self (initialCDF_mem_Ioo hf₀ hf₀_pos hF₀ hx_pos)

private lemma initialCDF_tendsto_atTop {f₀ F₀ : ℝ → ℝ} (hf₀ : IsAdmissibleInitialPDF f₀)
    (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ) :
    Filter.Tendsto F₀ Filter.atTop (nhds 1) := by
  have h1 : ∫ ξ in Set.Ioi 0, f₀ ξ = 1 := ((isAdmissibleInitialPDF_iff f₀).mp hf₀).2.2.2.1
  have hlim := h1 ▸ MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    (integrableOn_of_isAdmissibleInitialPDF hf₀) tendsto_id
  exact hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ (hF₀ x hx).symm)

private lemma infinitesimalMean_nonneg_of_mem_Icc {R : ℝ → ℝ} {V : ℝ}
    (hRV : IsAdmissibleGrowthVar R V) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    0 ≤ infinitesimalMean R p := by
  rw [infinitesimalMean_apply]
  exact Real.log_nonneg (by linarith [((isAdmissibleGrowthVar_iff R V).mp hRV).2.2.1 p hp])

private lemma infinitesimalMean_hasDerivAt {R : ℝ → ℝ} {V : ℝ}
    (hRV : IsAdmissibleGrowthVar R V) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasDerivAt (infinitesimalMean R) (deriv (infinitesimalMean R) p) p :=
  ((contDiffOn_infinitesimalMean hRV).differentiableOn one_ne_zero |>.differentiableAt
    (mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Set.Ioo_subset_Icc_self, isOpen_Ioo, hp⟩)).hasDerivAt

private lemma infinitesimalMean_deriv_nonneg {R : ℝ → ℝ} {V : ℝ}
    (hRV : IsAdmissibleGrowthVar R V) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 ≤ deriv (infinitesimalMean R) p := by
  refine ge_of_tendsto (infinitesimalMean_hasDerivAt hRV hp).tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith [hp.2] : 0 < 1 - p)] with h hh
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hh.1.le) (sub_nonneg.mpr (monotoneOn_infinitesimalMean hRV
    (Set.Ioo_subset_Icc_self hp) ⟨by linarith [hp.1, hh.1], by linarith [hh.2]⟩
    (by linarith [hh.1])))

private lemma continuousAt_slope_extension {f : ℝ → ℝ} {f' a : ℝ} (hf : HasDerivAt f f' a) :
    ContinuousAt (fun z ↦ if z = a then f' else (f z - f a) / (z - a)) a := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hslope : Filter.Tendsto (fun z ↦ (f z - f a) / (z - a)) (nhdsWithin a {a}ᶜ) (nhds f') :=
    (hasDerivAt_iff_tendsto_slope.mp hf).congr'
      (eventually_nhdsWithin_of_forall fun z _ ↦ slope_def_field f a z)
  filter_upwards [eventually_nhdsWithin_iff.mp (hslope.eventually (Metric.ball_mem_nhds f' hε))]
    with z hz
  by_cases hza : z = a
  · simp [hza, hε]
  · simp only [hza, ↓reduceIte]; exact hz (Set.mem_compl_singleton_iff.mpr hza)

/-! ### Section 3.2: Curved `R(p)`, No Randomness (`prop:curved-rp-nomix`) -/

/-- Characteristic map `(t, q) ↦ exp(α(F₀ q) * t) * q` solving `eq:defn-q` in the curved,
no-mixing regime (`V = 0`). -/
def curvedCharMap (R : ℝ → ℝ) (F₀ : ℝ → ℝ) (t q : ℝ) : ℝ :=
  Real.exp (infinitesimalMean R (F₀ q) * t) * q

/-- Unapplied definitional equation for `curvedCharMap`. -/
theorem curvedCharMap_def :
    curvedCharMap = fun (R : ℝ → ℝ) (F₀ : ℝ → ℝ) (t q : ℝ) ↦
      Real.exp (infinitesimalMean R (F₀ q) * t) * q := (rfl)

/-- Applied characterization of `curvedCharMap`. -/
@[simp, grind =]
theorem curvedCharMap_apply (R F₀ : ℝ → ℝ) (t q : ℝ) :
    curvedCharMap R F₀ t q = Real.exp (infinitesimalMean R (F₀ q) * t) * q := (rfl)

/-- Spatial derivative of `q ↦ curvedCharMap R F₀ t q` at `q > 0`. -/
theorem curvedCharMap_hasDerivAt {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    (t : ℝ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (curvedCharMap R F₀ t)
      (Real.exp (infinitesimalMean R (F₀ q) * t) *
        (1 + deriv (infinitesimalMean R) (F₀ q) * q * f₀ q * t)) q := by
  have hcomp := ((infinitesimalMean_hasDerivAt hRV
    (initialCDF_mem_Ioo hf₀ hf₀_pos hF₀ hq)).comp q (initialCDF_hasDerivAt hf₀ hF₀ hq)).mul_const t
  refine (hcomp.exp.mul (hasDerivAt_id' q)).congr_deriv ?_
  dsimp only [Function.comp_def]; ring

/-- For `t ≥ 0` and `q > 0`, the `q`-derivative of `curvedCharMap R F₀ t` is strictly positive
(in fact bounded below by `exp(α(F₀ q) * t) > 0`). -/
theorem curvedCharMap_deriv_pos {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) :
    0 < Real.exp (infinitesimalMean R (F₀ q) * t) *
      (1 + deriv (infinitesimalMean R) (F₀ q) * q * f₀ q * t) := by
  have hα' := infinitesimalMean_deriv_nonneg hRV (initialCDF_mem_Ioo hf₀ hf₀_pos hF₀ hq)
  have hf_pos := hf₀_pos q hq
  have hfac : 0 ≤ deriv (infinitesimalMean R) (F₀ q) * q * f₀ q * t := by positivity
  exact mul_pos (Real.exp_pos _) (by linarith)

/-- For `t ≥ 0`, `q ↦ curvedCharMap R F₀ t q` is strictly monotone on `(0, ∞)`. -/
theorem curvedCharMap_strictMonoOn {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {t : ℝ} (ht : 0 ≤ t) :
    StrictMonoOn (curvedCharMap R F₀ t) (Set.Ioi 0) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  rw [curvedCharMap_apply, curvedCharMap_apply]
  have hα_le := monotoneOn_infinitesimalMean hRV (initialCDF_mem_Icc hf₀ hf₀_pos hF₀ hq₁.le)
    (initialCDF_mem_Icc hf₀ hf₀_pos hF₀ hq₂.le)
    (initialCDF_strictMonoOn hf₀ hf₀_pos hF₀ hq₁.le hq₂.le hlt).le
  exact mul_lt_mul' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα_le ht))
    hlt hq₁.le (Real.exp_pos _)

/-- Existence and uniqueness of the positive characteristic preimage `q(x, t)` solving
`curvedCharMap R F₀ t q = x` for every `x > 0` and `t ≥ 0`. -/
theorem existsUnique_curvedCharPreimage {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    ∃! q : ℝ, 0 < q ∧ curvedCharMap R F₀ t q = x := by
  let M : ℝ := Real.exp (infinitesimalMean R 1 * t)
  have hM_ge : 1 ≤ M :=
    Real.one_le_exp (mul_nonneg (infinitesimalMean_nonneg_of_mem_Icc hRV ⟨zero_le_one, le_rfl⟩) ht)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  let a : ℝ := x / (2 * M); let b : ℝ := x + 1
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := (div_le_self hx.le (by linarith : 1 ≤ 2 * M)).trans (by linarith)
  have hcont : ContinuousOn (curvedCharMap R F₀ t) (Set.Icc a b) := fun q hq ↦
    (curvedCharMap_hasDerivAt hRV hf₀ hf₀_pos hF₀ t
      (lt_of_lt_of_le ha_pos hq.1)).continuousAt.continuousWithinAt
  have hfa : curvedCharMap R F₀ t a ≤ x := by
    rw [curvedCharMap_apply]
    have hα_le := monotoneOn_infinitesimalMean hRV (initialCDF_mem_Icc hf₀ hf₀_pos hF₀ ha_pos.le)
      ⟨zero_le_one, le_rfl⟩ (initialCDF_lt_one_of_pos hf₀ hf₀_pos hF₀ ha_pos).le
    calc Real.exp (infinitesimalMean R (F₀ a) * t) * a
        ≤ M * a := mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα_le ht)) ha_pos.le
      _ = x / 2 := by simp only [a]; field_simp [hM_pos.ne']
      _ ≤ x := by linarith
  have hfb : x ≤ curvedCharMap R F₀ t b := by
    rw [curvedCharMap_apply]
    have hexp := Real.one_le_exp (mul_nonneg (infinitesimalMean_nonneg_of_mem_Icc hRV
      (initialCDF_mem_Icc hf₀ hf₀_pos hF₀ (by positivity : 0 ≤ b))) ht)
    calc x ≤ b := by simp only [b]; linarith
      _ ≤ Real.exp (infinitesimalMean R (F₀ b) * t) * b :=
        le_mul_of_one_le_left (by positivity : 0 ≤ b) hexp
  rcases intermediate_value_Icc hab hcont ⟨hfa, hfb⟩ with ⟨q, hq_mem, hq_eq⟩
  refine ⟨q, ⟨lt_of_lt_of_le ha_pos hq_mem.1, hq_eq⟩, ?_⟩
  rintro q' ⟨hq'_pos, hq'_eq⟩
  exact (curvedCharMap_strictMonoOn hRV hf₀ hf₀_pos hF₀ ht).injOn hq'_pos
    (lt_of_lt_of_le ha_pos hq_mem.1) (hq'_eq.trans hq_eq.symm)

/-- Characteristic preimage `q(x, t)` solving `x = exp(α(F₀ q) * t) * q` for `x > 0`, extended
by `0` for `x ≤ 0`. -/
def curvedCharPreimage (R F₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if 0 < x then sInf {q : ℝ | 0 < q ∧ curvedCharMap R F₀ t q = x} else 0

/-- Unapplied definitional equation for `curvedCharPreimage`. -/
theorem curvedCharPreimage_def :
    curvedCharPreimage = fun (R F₀ : ℝ → ℝ) (x t : ℝ) ↦
      if 0 < x then sInf {q : ℝ | 0 < q ∧ curvedCharMap R F₀ t q = x} else 0 := (rfl)

/-- Applied characterization of `curvedCharPreimage`. -/
@[simp, grind =]
theorem curvedCharPreimage_apply (R F₀ : ℝ → ℝ) (x t : ℝ) :
    curvedCharPreimage R F₀ x t =
      if 0 < x then sInf {q : ℝ | 0 < q ∧ curvedCharMap R F₀ t q = x} else 0 := (rfl)

/-- For `x ≤ 0`, `curvedCharPreimage R F₀ x t = 0`. -/
theorem curvedCharPreimage_of_nonpos (R F₀ : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) (t : ℝ) :
    curvedCharPreimage R F₀ x t = 0 := by
  rw [curvedCharPreimage_apply, ite_eq_right_iff.mpr (fun h ↦ absurd hx (not_le.mpr h))]

/-- Specification of `curvedCharPreimage` for `x > 0` and `t ≥ 0`: `0 < q(x, t)` and
`curvedCharMap R F₀ t (q(x, t)) = x`. -/
theorem curvedCharPreimage_spec {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    0 < curvedCharPreimage R F₀ x t ∧
      curvedCharMap R F₀ t (curvedCharPreimage R F₀ x t) = x := by
  rcases existsUnique_curvedCharPreimage hRV hf₀ hf₀_pos hF₀ hx ht with ⟨q, hq, huniq⟩
  have hset : {r : ℝ | 0 < r ∧ curvedCharMap R F₀ t r = x} = {q} :=
    Set.ext fun r ↦ ⟨fun hr ↦ huniq r hr, fun hr ↦ hr ▸ hq⟩
  have hpre : curvedCharPreimage R F₀ x t = q := by
    rw [curvedCharPreimage_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hx h), hset, csInf_singleton]
  rwa [hpre]

/-- Positivity of `curvedCharPreimage` for `x > 0` and `t ≥ 0`. -/
theorem curvedCharPreimage_pos {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    0 < curvedCharPreimage R F₀ x t :=
  (curvedCharPreimage_spec hRV hf₀ hf₀_pos hF₀ hx ht).1

/-- Right inverse property: `curvedCharMap R F₀ t (curvedCharPreimage R F₀ x t) = x`. -/
theorem curvedCharMap_curvedCharPreimage {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    curvedCharMap R F₀ t (curvedCharPreimage R F₀ x t) = x :=
  (curvedCharPreimage_spec hRV hf₀ hf₀_pos hF₀ hx ht).2

/-- Left inverse property: `curvedCharPreimage R F₀ (curvedCharMap R F₀ t q) t = q`. -/
theorem curvedCharPreimage_curvedCharMap {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    curvedCharPreimage R F₀ (curvedCharMap R F₀ t q) t = q := by
  have hx_pos : 0 < curvedCharMap R F₀ t q := by
    rw [curvedCharMap_apply]; exact mul_pos (Real.exp_pos _) hq
  have hspec := curvedCharPreimage_spec hRV hf₀ hf₀_pos hF₀ hx_pos ht
  exact (curvedCharMap_strictMonoOn hRV hf₀ hf₀_pos hF₀ ht).injOn hspec.1 hq hspec.2

/-- At `t = 0`, `curvedCharPreimage R F₀ x 0 = x` for all `x ≥ 0`. -/
theorem curvedCharPreimage_zero_time (R F₀ : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    curvedCharPreimage R F₀ x 0 = x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact curvedCharPreimage_of_nonpos R F₀ le_rfl 0
  · have hset : {q : ℝ | 0 < q ∧ curvedCharMap R F₀ 0 q = x} = {x} := Set.ext fun q ↦ by
      simp only [Set.mem_ofPred_eq, curvedCharMap_apply, mul_zero, Real.exp_zero, one_mul,
        Set.mem_singleton_iff]
      exact ⟨And.right, fun h ↦ ⟨h ▸ hx_pos, h⟩⟩
    rw [curvedCharPreimage_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hx_pos h), hset,
      csInf_singleton]

private lemma curvedCharPreimage_le_self {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    curvedCharPreimage R F₀ x t ≤ x := by
  have hspec := curvedCharPreimage_spec hRV hf₀ hf₀_pos hF₀ hx ht
  have hexp : 1 ≤ Real.exp (infinitesimalMean R (F₀ (curvedCharPreimage R F₀ x t)) * t) :=
    Real.one_le_exp (mul_nonneg (infinitesimalMean_nonneg_of_mem_Icc hRV
      (initialCDF_mem_Icc hf₀ hf₀_pos hF₀ hspec.1.le)) ht)
  calc curvedCharPreimage R F₀ x t
      ≤ Real.exp (infinitesimalMean R (F₀ (curvedCharPreimage R F₀ x t)) * t) *
          curvedCharPreimage R F₀ x t := le_mul_of_one_le_left hspec.1.le hexp
    _ = x := by simpa only [curvedCharMap_apply] using hspec.2

private lemma curvedCharPreimage_lower_bound {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    x / Real.exp (infinitesimalMean R 1 * t) ≤ curvedCharPreimage R F₀ x t := by
  have hspec := curvedCharPreimage_spec hRV hf₀ hf₀_pos hF₀ hx ht
  have hα_le : infinitesimalMean R (F₀ (curvedCharPreimage R F₀ x t)) ≤ infinitesimalMean R 1 :=
    monotoneOn_infinitesimalMean hRV (initialCDF_mem_Icc hf₀ hf₀_pos hF₀ hspec.1.le)
      ⟨zero_le_one, le_rfl⟩ (initialCDF_lt_one_of_pos hf₀ hf₀_pos hF₀ hspec.1).le
  have hexp_le : Real.exp (infinitesimalMean R (F₀ (curvedCharPreimage R F₀ x t)) * t) ≤
      Real.exp (infinitesimalMean R 1 * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα_le ht)
  refine (div_le_iff₀' (Real.exp_pos _)).mpr ?_
  calc x = Real.exp (infinitesimalMean R (F₀ (curvedCharPreimage R F₀ x t)) * t) *
          curvedCharPreimage R F₀ x t := by simpa only [curvedCharMap_apply] using hspec.2.symm
    _ ≤ Real.exp (infinitesimalMean R 1 * t) * curvedCharPreimage R F₀ x t :=
      mul_le_mul_of_nonneg_right hexp_le hspec.1.le

private lemma curvedCharPreimage_mem_Ioo_of_map {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {q₁ q₂ x t : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hx : 0 < x) (ht : 0 ≤ t)
    (h₁ : curvedCharMap R F₀ t q₁ < x) (h₂ : x < curvedCharMap R F₀ t q₂) :
    q₁ < curvedCharPreimage R F₀ x t ∧ curvedCharPreimage R F₀ x t < q₂ := by
  have hmono := curvedCharMap_strictMonoOn hRV hf₀ hf₀_pos hF₀ ht
  have hq := curvedCharPreimage_pos hRV hf₀ hf₀_pos hF₀ hx ht
  have hmap := curvedCharMap_curvedCharPreimage hRV hf₀ hf₀_pos hF₀ hx ht
  exact ⟨(hmono.lt_iff_lt hq₁ hq).mp (hmap.symm ▸ h₁),
    (hmono.lt_iff_lt hq hq₂).mp (hmap.symm ▸ h₂)⟩

private lemma continuousAt_curvedCharPreimage_x {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    ContinuousAt (fun ξ ↦ curvedCharPreimage R F₀ ξ t) x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set q₀ := curvedCharPreimage R F₀ x t
  have hq₀_pos : 0 < q₀ := curvedCharPreimage_pos hRV hf₀ hf₀_pos hF₀ hx ht
  have hq₀_eq : curvedCharMap R F₀ t q₀ = x :=
    curvedCharMap_curvedCharPreimage hRV hf₀ hf₀_pos hF₀ hx ht
  set q₁ := max (q₀ / 2) (q₀ - ε); set q₂ := q₀ + ε
  have hq₁_pos : 0 < q₁ := lt_of_lt_of_le (half_pos hq₀_pos) (le_max_left _ _)
  have hq₂_pos : 0 < q₂ := by linarith
  have hmono := curvedCharMap_strictMonoOn hRV hf₀ hf₀_pos hF₀ ht
  have hx₁ : curvedCharMap R F₀ t q₁ < x :=
    hq₀_eq ▸ hmono hq₁_pos hq₀_pos (max_lt (half_lt_self hq₀_pos) (by linarith))
  have hx₂ : x < curvedCharMap R F₀ t q₂ := hq₀_eq ▸ hmono hq₀_pos hq₂_pos (by linarith)
  refine ⟨min (x - curvedCharMap R F₀ t q₁) (curvedCharMap R F₀ t q₂ - x),
    lt_min (sub_pos.mpr hx₁) (sub_pos.mpr hx₂), fun {ξ} hξ ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hξ
  have hx₁_lt : curvedCharMap R F₀ t q₁ < ξ := by
    linarith [min_le_left (x - curvedCharMap R F₀ t q₁) (curvedCharMap R F₀ t q₂ - x)]
  have hlt_x₂ : ξ < curvedCharMap R F₀ t q₂ := by
    linarith [min_le_right (x - curvedCharMap R F₀ t q₁) (curvedCharMap R F₀ t q₂ - x)]
  have hξ_pos : 0 < ξ :=
    (by rw [curvedCharMap_apply]; positivity : 0 < curvedCharMap R F₀ t q₁).trans hx₁_lt
  obtain ⟨h1, h2⟩ := curvedCharPreimage_mem_Ioo_of_map hRV hf₀ hf₀_pos hF₀
    hq₁_pos hq₂_pos hξ_pos ht hx₁_lt hlt_x₂
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right (q₀ / 2) (q₀ - ε)], by linarith⟩

/-- Spatial derivative `∂_x q(x, t)` for `x > 0` and `t ≥ 0`. -/
theorem hasDerivAt_curvedCharPreimage_x {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    let q := curvedCharPreimage R F₀ x t
    HasDerivAt (fun ξ ↦ curvedCharPreimage R F₀ ξ t)
      (Real.exp (-infinitesimalMean R (F₀ q) * t) /
        (1 + deriv (infinitesimalMean R) (F₀ q) * q * f₀ q * t)) x := by
  intro q
  have hq_pos : 0 < q := curvedCharPreimage_pos hRV hf₀ hf₀_pos hF₀ hx ht
  have hfg : ∀ᶠ ξ in 𝓝 x, curvedCharMap R F₀ t (curvedCharPreimage R F₀ ξ t) = ξ := by
    filter_upwards [Ioi_mem_nhds hx] with ξ hξ
    exact curvedCharMap_curvedCharPreimage hRV hf₀ hf₀_pos hF₀ hξ ht
  refine (HasDerivAt.of_local_left_inverse
    (continuousAt_curvedCharPreimage_x hRV hf₀ hf₀_pos hF₀ hx ht)
    (curvedCharMap_hasDerivAt hRV hf₀ hf₀_pos hF₀ t hq_pos)
    (curvedCharMap_deriv_pos hRV hf₀ hf₀_pos hF₀ ht hq_pos).ne' hfg).congr_deriv ?_
  rw [mul_inv, ← Real.exp_neg, ← neg_mul]; ring

private lemma continuousWithinAt_curvedCharPreimage_t {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    ContinuousWithinAt (fun τ ↦ curvedCharPreimage R F₀ x τ) (Set.Ici 0) t := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set q₀ := curvedCharPreimage R F₀ x t
  have hq₀_pos : 0 < q₀ := curvedCharPreimage_pos hRV hf₀ hf₀_pos hF₀ hx ht
  have hq₀_eq : curvedCharMap R F₀ t q₀ = x :=
    curvedCharMap_curvedCharPreimage hRV hf₀ hf₀_pos hF₀ hx ht
  set q₁ := max (q₀ / 2) (q₀ - ε); set q₂ := q₀ + ε
  have hq₁_pos : 0 < q₁ := lt_of_lt_of_le (half_pos hq₀_pos) (le_max_left _ _)
  have hq₂_pos : 0 < q₂ := by linarith
  have hmono := curvedCharMap_strictMonoOn hRV hf₀ hf₀_pos hF₀ ht
  have hx₁ : curvedCharMap R F₀ t q₁ < x :=
    hq₀_eq ▸ hmono hq₁_pos hq₀_pos (max_lt (half_lt_self hq₀_pos) (by linarith))
  have hx₂ : x < curvedCharMap R F₀ t q₂ := hq₀_eq ▸ hmono hq₀_pos hq₂_pos (by linarith)
  have hc : ∀ r, ContinuousAt (fun τ ↦ curvedCharMap R F₀ τ r) t := fun r ↦ by
    simp only [curvedCharMap_apply]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul_const _).continuousAt
  have hmem : ∀ᶠ τ in nhdsWithin t (Set.Ici 0),
      curvedCharMap R F₀ τ q₁ < x ∧ x < curvedCharMap R F₀ τ q₂ :=
    (((hc q₁).tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hx₁)).and
      (((hc q₂).tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hx₂))
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmem) with ⟨δ, hδ, hprop⟩
  refine ⟨δ, hδ, fun {τ} hτ hdist ↦ ?_⟩
  rcases hprop hdist hτ with ⟨hlt₁, hlt₂⟩
  obtain ⟨h1, h2⟩ := curvedCharPreimage_mem_Ioo_of_map hRV hf₀ hf₀_pos hF₀
    hq₁_pos hq₂_pos hx (Set.mem_Ici.mp hτ) hlt₁ hlt₂
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right (q₀ / 2) (q₀ - ε)], by linarith⟩

/-- Right-hand / within-`[0, ∞)` temporal derivative `∂_t q(x, t)` for `x > 0` and `t ≥ 0`. -/
theorem hasDerivWithinAt_curvedCharPreimage_t {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    let q := curvedCharPreimage R F₀ x t
    HasDerivWithinAt (fun τ ↦ curvedCharPreimage R F₀ x τ)
      (-(infinitesimalMean R (F₀ q) * q) /
        (1 + deriv (infinitesimalMean R) (F₀ q) * q * f₀ q * t)) (Set.Ici 0) t := by
  intro q₀
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let q : ℝ → ℝ := fun τ ↦ curvedCharPreimage R F₀ x τ
  let Ψ : ℝ → ℝ := fun ξ ↦ curvedCharPreimage R F₀ ξ t
  let Dinv : ℝ := Real.exp (-infinitesimalMean R (F₀ q₀) * t) /
    (1 + deriv (infinitesimalMean R) (F₀ q₀) * q₀ * f₀ q₀ * t)
  let g : ℝ → ℝ := fun z ↦ if z = x then Dinv else (Ψ z - Ψ x) / (z - x)
  let k : ℝ → ℝ := fun h ↦ if h = 0 then (1 : ℝ) else (Real.exp h - 1) / h
  let u : ℝ → ℝ := fun τ ↦ infinitesimalMean R (F₀ (q τ))
  let y : ℝ → ℝ := fun τ ↦ x * Real.exp (u τ * (t - τ))
  have hg_cont : ContinuousAt g x :=
    continuousAt_slope_extension (hasDerivAt_curvedCharPreimage_x hRV hf₀ hf₀_pos hF₀ hx ht)
  have hk_cont : ContinuousAt k 0 := by
    simpa only [k, sub_zero, Real.exp_zero] using
      continuousAt_slope_extension (Real.hasDerivAt_exp 0)
  have hq₀_pos : 0 < q₀ := curvedCharPreimage_pos hRV hf₀ hf₀_pos hF₀ hx ht
  have hu_tendsto : Filter.Tendsto u (nhdsWithin t (Set.Ici 0)) (nhds (u t)) := by
    have hα_cont : ContinuousAt (infinitesimalMean R) (F₀ q₀) :=
      (infinitesimalMean_hasDerivAt hRV
        (initialCDF_mem_Ioo hf₀ hf₀_pos hF₀ hq₀_pos)).continuousAt
    exact ((hα_cont.comp (initialCDF_hasDerivAt hf₀ hF₀ hq₀_pos).continuousAt).tendsto).comp
      (continuousWithinAt_curvedCharPreimage_t hRV hf₀ hf₀_pos hF₀ hx ht)
  have harg_tendsto : Filter.Tendsto (fun τ ↦ u τ * (t - τ))
      (nhdsWithin t (Set.Ici 0)) (nhds 0) := by
    have hsub : Filter.Tendsto (fun τ ↦ t - τ) (nhdsWithin t (Set.Ici 0)) (nhds 0) := by
      simpa only [id_eq, sub_self] using (tendsto_const_nhds (x := t)).sub
        (continuousWithinAt_id (s := Set.Ici 0) (x := t)).tendsto
    simpa only [mul_zero] using hu_tendsto.mul hsub
  have hy_tendsto : Filter.Tendsto y (nhdsWithin t (Set.Ici 0)) (nhds x) := by
    simpa only [y, Function.comp_def, Real.exp_zero, mul_one] using
      tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp harg_tendsto)
  have h_lim : Filter.Tendsto (fun τ ↦ g (y τ) * x * k (u τ * (t - τ)) * (-u τ))
      (nhdsWithin t (Set.Ici 0 \ {t})) (nhds (Dinv * x * 1 * (-u t))) := by
    have hsub_le : nhdsWithin t (Set.Ici 0 \ {t}) ≤ nhdsWithin t (Set.Ici 0) :=
      nhdsWithin_mono t Set.sdiff_subset
    have h1 := (hg_cont.tendsto.comp hy_tendsto).mono_left hsub_le
    have h2 := (hk_cont.tendsto.comp harg_tendsto).mono_left hsub_le
    have hgx : g x = Dinv := by dsimp only [g]; split_ifs with h <;> simp_all
    have hk0 : k 0 = 1 := by dsimp only [k]; split_ifs with h <;> simp_all
    rw [hgx] at h1; rw [hk0] at h2
    exact ((h1.mul_const x).mul h2).mul (hu_tendsto.neg.mono_left hsub_le)
  have h_eq : Filter.Tendsto (slope q t) (nhdsWithin t (Set.Ici 0 \ {t}))
      (nhds (Dinv * x * 1 * (-u t))) := by
    refine h_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ0 : 0 ≤ τ := Set.mem_Ici.mp hτ.1
    have hqτ_pos : 0 < q τ := curvedCharPreimage_pos hRV hf₀ hf₀_pos hF₀ hx hτ0
    have hyτ : curvedCharMap R F₀ t (q τ) = y τ := by
      rw [curvedCharMap_apply]
      have hspec' : Real.exp (u τ * τ) * q τ = x := by
        simpa only [curvedCharMap_apply, u, q] using
          curvedCharMap_curvedCharPreimage hRV hf₀ hf₀_pos hF₀ hx hτ0
      calc Real.exp (u τ * t) * q τ
          = Real.exp (u τ * τ + u τ * (t - τ)) * q τ := by ring_nf
        _ = (Real.exp (u τ * τ) * q τ) * Real.exp (u τ * (t - τ)) := by rw [Real.exp_add]; ring
        _ = y τ := by rw [hspec']
    have hqτ_eq : q τ = Ψ (y τ) :=
      hyτ ▸ (curvedCharPreimage_curvedCharMap hRV hf₀ hf₀_pos hF₀ hqτ_pos ht).symm
    have hg_mul : ∀ z : ℝ, Ψ z - Ψ x = g z * (z - x) := fun z ↦ by
      dsimp only [g]; split_ifs with hzx <;> [simp [hzx]; field_simp [sub_ne_zero.mpr hzx]]
    have hk_mul : ∀ h : ℝ, Real.exp h - 1 = k h * h := fun h ↦ by
      dsimp only [k]; split_ifs with hh0 <;> [simp [hh0]; field_simp [hh0]]
    rw [slope_def_field, hqτ_eq, show q t = Ψ x from rfl, hg_mul (y τ),
      show y τ - x = x * (k (u τ * (t - τ)) * (u τ * (t - τ))) by
        rw [← hk_mul]; simp only [y]; ring]
    have hsub_ne : τ - t ≠ 0 := sub_ne_zero.mpr hτ.2
    field_simp [hsub_ne]; ring
  have hqx : Real.exp (-u t * t) * x = q₀ := by
    have hspec0' : Real.exp (u t * t) * q₀ = x := by
      simpa only [curvedCharMap_apply, u, q, q₀] using
        curvedCharMap_curvedCharPreimage hRV hf₀ hf₀_pos hF₀ hx ht
    calc Real.exp (-u t * t) * x
        = (Real.exp (-(u t * t)) * Real.exp (u t * t)) * q₀ := by
          rw [← hspec0', neg_mul]; ring
      _ = q₀ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hsimp : Dinv * x * 1 * (-u t) = -(infinitesimalMean R (F₀ q₀) * q₀) /
      (1 + deriv (infinitesimalMean R) (F₀ q₀) * q₀ * f₀ q₀ * t) := by
    have h1 : Dinv * x * 1 * (-u t) = -((Real.exp (-u t * t) * x) * u t) /
        (1 + deriv (infinitesimalMean R) (F₀ q₀) * q₀ * f₀ q₀ * t) := by
      simp only [Dinv, u, q, q₀]; ring
    rw [h1, hqx]; simp only [u, q, q₀]; ring
  rwa [← hsimp]

/-- Temporal derivative `∂_t q(x, t)` for `x > 0` and `t > 0`. -/
theorem hasDerivAt_curvedCharPreimage_t {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    let q := curvedCharPreimage R F₀ x t
    HasDerivAt (fun τ ↦ curvedCharPreimage R F₀ x τ)
      (-(infinitesimalMean R (F₀ q) * q) /
        (1 + deriv (infinitesimalMean R) (F₀ q) * q * f₀ q * t)) t :=
  (hasDerivWithinAt_curvedCharPreimage_t hRV hf₀ hf₀_pos hF₀ hx ht.le).hasDerivAt
    (Ici_mem_nhds ht)

/-- No-mixing curved-growth CDF `F(x, t) = F₀(q(x, t))` (equations `eq:defn-q` and
`eq:curved-rp-soln`). -/
def curvedNoMixCDF (R F₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  F₀ (curvedCharPreimage R F₀ x t)

/-- Unapplied definitional equation for `curvedNoMixCDF`. -/
theorem curvedNoMixCDF_def :
    curvedNoMixCDF = fun (R F₀ : ℝ → ℝ) (x t : ℝ) ↦
      F₀ (curvedCharPreimage R F₀ x t) := (rfl)

/-- Applied characterization of `curvedNoMixCDF`. -/
@[simp, grind =]
theorem curvedNoMixCDF_apply (R F₀ : ℝ → ℝ) (x t : ℝ) :
    curvedNoMixCDF R F₀ x t = F₀ (curvedCharPreimage R F₀ x t) := (rfl)

/-- Repaired no-mixing curved-growth PDF `f(x, t)` (with the required factor `q` in the
denominator `1 + α'(F₀(q)) q f₀(q) t`). -/
def curvedNoMixPDF (R f₀ F₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (f₀ (curvedCharPreimage R F₀ x t) *
    Real.exp (-infinitesimalMean R (F₀ (curvedCharPreimage R F₀ x t)) * t)) /
    (1 + deriv (infinitesimalMean R) (F₀ (curvedCharPreimage R F₀ x t)) *
      curvedCharPreimage R F₀ x t * f₀ (curvedCharPreimage R F₀ x t) * t)

/-- Unapplied definitional equation for `curvedNoMixPDF`. -/
theorem curvedNoMixPDF_def :
    curvedNoMixPDF = fun (R f₀ F₀ : ℝ → ℝ) (x t : ℝ) ↦
      (f₀ (curvedCharPreimage R F₀ x t) *
        Real.exp (-infinitesimalMean R (F₀ (curvedCharPreimage R F₀ x t)) * t)) /
        (1 + deriv (infinitesimalMean R) (F₀ (curvedCharPreimage R F₀ x t)) *
          curvedCharPreimage R F₀ x t * f₀ (curvedCharPreimage R F₀ x t) * t) := (rfl)

/-- Applied characterization of `curvedNoMixPDF`. -/
@[simp, grind =]
theorem curvedNoMixPDF_apply (R f₀ F₀ : ℝ → ℝ) (x t : ℝ) :
    curvedNoMixPDF R f₀ F₀ x t =
      (f₀ (curvedCharPreimage R F₀ x t) *
        Real.exp (-infinitesimalMean R (F₀ (curvedCharPreimage R F₀ x t)) * t)) /
        (1 + deriv (infinitesimalMean R) (F₀ (curvedCharPreimage R F₀ x t)) *
          curvedCharPreimage R F₀ x t * f₀ (curvedCharPreimage R F₀ x t) * t) := (rfl)

private lemma curvedNoMixCDF_strictMonoOn {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {t : ℝ} (ht : 0 ≤ t) :
    StrictMonoOn (fun x ↦ curvedNoMixCDF R F₀ x t) (Set.Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [curvedNoMixCDF_apply, curvedNoMixCDF_apply]
  have hqy := curvedCharPreimage_pos hRV hf₀ hf₀_pos hF₀ (lt_of_le_of_lt hx hxy) ht
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · rw [curvedCharPreimage_of_nonpos R F₀ le_rfl t]
    exact initialCDF_strictMonoOn hf₀ hf₀_pos hF₀ le_rfl hqy.le hqy
  · have hqx := curvedCharPreimage_pos hRV hf₀ hf₀_pos hF₀ hx_pos ht
    have hlt := ((curvedCharMap_strictMonoOn hRV hf₀ hf₀_pos hF₀ ht).lt_iff_lt hqx hqy).mp (by
      rw [curvedCharMap_curvedCharPreimage hRV hf₀ hf₀_pos hF₀ hx_pos ht,
        curvedCharMap_curvedCharPreimage hRV hf₀ hf₀_pos hF₀ (lt_of_le_of_lt hx hxy) ht]
      exact hxy)
    exact initialCDF_strictMonoOn hf₀ hf₀_pos hF₀ hqx.le hqy.le hlt

private lemma curvedNoMixCDF_continuous {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x ↦ curvedNoMixCDF R F₀ x t) := by
  have h0_val : curvedNoMixCDF R F₀ 0 t = 0 := by
    rw [curvedNoMixCDF_apply, curvedCharPreimage_of_nonpos R F₀ le_rfl t, initialCDF_zero hF₀]
  have hlim_pos : Filter.Tendsto (fun x ↦ curvedNoMixCDF R F₀ x t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hq_lim : Filter.Tendsto (fun x ↦ curvedCharPreimage R F₀ x t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds continuousWithinAt_id.tendsto
        (eventually_nhdsWithin_of_forall fun x hx ↦
          (curvedCharPreimage_pos hRV hf₀ hf₀_pos hF₀ hx ht).le)
        (eventually_nhdsWithin_of_forall fun x hx ↦
          curvedCharPreimage_le_self hRV hf₀ hf₀_pos hF₀ hx ht)
    have hF₀_lim : Filter.Tendsto F₀ (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
      simpa [initialCDF_zero hF₀] using
        (initialCDF_continuousOn_Ici hf₀ hF₀ 0 (Set.mem_Ici.mpr le_rfl)).tendsto
    exact hF₀_lim.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hq_lim, eventually_nhdsWithin_of_forall fun x hx ↦
        (curvedCharPreimage_pos hRV hf₀ hf₀_pos hF₀ hx ht).le⟩)
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hx] with ξ hξ
    rw [curvedNoMixCDF_apply, curvedCharPreimage_of_nonpos R F₀ hξ.le t, initialCDF_zero hF₀]
  · rw [ContinuousAt, h0_val]
    have hleft : Filter.Tendsto (fun ξ ↦ curvedNoMixCDF R F₀ ξ t)
        (nhdsWithin 0 (Set.Iic 0)) (nhds 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ξ hξ ↦ by
        dsimp only
        rw [curvedNoMixCDF_apply, curvedCharPreimage_of_nonpos R F₀ hξ t, initialCDF_zero hF₀])
    have hsup : nhdsWithin (0 : ℝ) (Set.Iic 0) ⊔ nhdsWithin 0 (Set.Ioi 0) = nhds 0 := by
      rw [← nhdsWithin_union, Set.Iic_union_Ioi, nhdsWithin_univ]
    have hjoin := hleft.sup hlim_pos
    rwa [hsup] at hjoin
  · exact ContinuousAt.comp (g := F₀) (f := fun ξ ↦ curvedCharPreimage R F₀ ξ t)
      (initialCDF_hasDerivAt hf₀ hF₀
        (curvedCharPreimage_pos hRV hf₀ hf₀_pos hF₀ hx ht)).continuousAt
      (continuousAt_curvedCharPreimage_x hRV hf₀ hf₀_pos hF₀ hx ht)

private lemma curvedNoMixCDF_tendsto_atTop {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun x ↦ curvedNoMixCDF R F₀ x t) Filter.atTop (nhds 1) := by
  have hq_top : Filter.Tendsto (fun x ↦ curvedCharPreimage R F₀ x t) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono' Filter.atTop
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦
        curvedCharPreimage_lower_bound hRV hf₀ hf₀_pos hF₀ hx ht)
      (tendsto_id.atTop_div_const (Real.exp_pos (infinitesimalMean R 1 * t)))
  exact (initialCDF_tendsto_atTop hf₀ hF₀).comp hq_top

private lemma curvedNoMixCDF_isCdf {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsCdf (fun x ↦ curvedNoMixCDF R F₀ x t) := by
  rw [ProbabilityTheory.isCdf_iff]
  have hmono := (curvedNoMixCDF_strictMonoOn hRV hf₀ hf₀_pos hF₀ ht).monotoneOn
  refine ⟨fun x y hxy ↦ ?_,
    fun x ↦ (curvedNoMixCDF_continuous hRV hf₀ hf₀_pos hF₀ ht).continuousAt.continuousWithinAt,
    tendsto_const_nhds.congr' ((eventually_le_atBot (0 : ℝ)).mono fun x hx ↦ by
      dsimp only
      rw [curvedNoMixCDF_apply, curvedCharPreimage_of_nonpos R F₀ hx t, initialCDF_zero hF₀]),
    curvedNoMixCDF_tendsto_atTop hRV hf₀ hf₀_pos hF₀ ht⟩
  rcases le_or_gt x 0 with hx | hx
  · dsimp only
    rw [curvedNoMixCDF_apply, curvedCharPreimage_of_nonpos R F₀ hx t, initialCDF_zero hF₀]
    rcases le_or_gt y 0 with hy | hy
    · rw [curvedNoMixCDF_apply, curvedCharPreimage_of_nonpos R F₀ hy t, initialCDF_zero hF₀]
    · exact (initialCDF_pos_of_pos hf₀ hf₀_pos hF₀
        (curvedCharPreimage_pos hRV hf₀ hf₀_pos hF₀ hy ht)).le
  · exact hmono (Set.mem_Ici.mpr hx.le) (Set.mem_Ici.mpr (hx.le.trans hxy)) hxy

/-- Existence of a time-indexed family of probability measures whose CDF matches
`curvedNoMixCDF R F₀ · t` for all `t ≥ 0`. -/
theorem exists_measure_cdf_eq_curvedNoMixCDF {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ) :
    ∃ μ : ℝ → Measure ℝ, (∀ t ≥ 0, IsProbabilityMeasure (μ t)) ∧
      ∀ t ≥ 0, ∀ x, ProbabilityTheory.cdf (μ t) x = curvedNoMixCDF R F₀ x t := by
  let μ : ℝ → Measure ℝ := fun t ↦
    if ht : 0 ≤ t then (curvedNoMixCDF_isCdf hRV hf₀ hf₀_pos hF₀ ht).toStieltjesFunction.measure
    else 0
  refine ⟨μ, fun t ht ↦ ?_, fun t ht x ↦ ?_⟩
  · dsimp only [μ]; split_ifs with h
    · exact (curvedNoMixCDF_isCdf hRV hf₀ hf₀_pos hF₀ ht).isProbabilityMeasure_measure
    · exact absurd ht h
  · dsimp only [μ]; split_ifs with h
    · exact congrFun (curvedNoMixCDF_isCdf hRV hf₀ hf₀_pos hF₀ ht).cdf_measure x
    · exact absurd ht h

/-- Generalized inverse formula for `curvedNoMixCDF`: for `p ∈ (0, 1)` and `t ≥ 0`,
`Q_p(t) = exp(α(p) * t) * Q_p(0)`. -/
theorem sInf_curvedNoMixCDF_eq {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t) :
    sInf {x : ℝ | p ≤ curvedNoMixCDF R F₀ x t} =
      Real.exp (infinitesimalMean R p * t) * sInf {x : ℝ | p ≤ curvedNoMixCDF R F₀ x 0} := by
  have hCdf0 := curvedNoMixCDF_isCdf hRV hf₀ hf₀_pos hF₀ le_rfl
  have hCdft := curvedNoMixCDF_isCdf hRV hf₀ hf₀_pos hF₀ ht
  let q₀ : ℝ := ProbabilityTheory.genInvCdf (fun x ↦ curvedNoMixCDF R F₀ x 0) p
  have hFq₀ : curvedNoMixCDF R F₀ q₀ 0 = p :=
    hCdf0.apply_genInvCdf (curvedNoMixCDF_continuous hRV hf₀ hf₀_pos hF₀ le_rfl) hp0 hp1
  have hq₀_pos : 0 < q₀ := by
    by_contra hle; push Not at hle
    have h0 : curvedNoMixCDF R F₀ q₀ 0 = 0 := by
      rw [curvedNoMixCDF_apply, curvedCharPreimage_of_nonpos R F₀ hle 0, initialCDF_zero hF₀]
    linarith
  have hF₀q₀ : F₀ q₀ = p := by
    rwa [curvedNoMixCDF_apply, curvedCharPreimage_zero_time R F₀ hq₀_pos.le] at hFq₀
  let xₜ : ℝ := Real.exp (infinitesimalMean R p * t) * q₀
  have hxₜ_pos : 0 < xₜ := mul_pos (Real.exp_pos _) hq₀_pos
  have hFxₜ : curvedNoMixCDF R F₀ xₜ t = p := by
    have hxₜ_char : curvedCharMap R F₀ t q₀ = xₜ := by rw [curvedCharMap_apply, hF₀q₀]
    rw [curvedNoMixCDF_apply, ← hxₜ_char,
      curvedCharPreimage_curvedCharMap hRV hf₀ hf₀_pos hF₀ hq₀_pos ht, hF₀q₀]
  have hs_t : sInf {x : ℝ | p ≤ curvedNoMixCDF R F₀ x t} = xₜ := by
    rw [← ProbabilityTheory.genInvCdf_apply (fun x ↦ curvedNoMixCDF R F₀ x t) p]
    refine le_antisymm (hCdft.genInvCdf_le_of_le hp0 hFxₜ.ge) ?_
    by_contra hlt; push Not at hlt
    set q' := ProbabilityTheory.genInvCdf (fun x ↦ curvedNoMixCDF R F₀ x t) p
    have hFq' : curvedNoMixCDF R F₀ q' t = p :=
      hCdft.apply_genInvCdf (curvedNoMixCDF_continuous hRV hf₀ hf₀_pos hF₀ ht) hp0 hp1
    have hq'_pos : 0 < q' := by
      by_contra hle; push Not at hle
      have h0 : curvedNoMixCDF R F₀ q' t = 0 := by
        rw [curvedNoMixCDF_apply, curvedCharPreimage_of_nonpos R F₀ hle t, initialCDF_zero hF₀]
      linarith
    have hlt' := curvedNoMixCDF_strictMonoOn hRV hf₀ hf₀_pos hF₀ ht
      (Set.mem_Ici.mpr hq'_pos.le) (Set.mem_Ici.mpr hxₜ_pos.le) hlt
    linarith
  simp only [hs_t, q₀, ProbabilityTheory.genInvCdf_apply, xₜ]

/-- Quantile process formula `prop:curved-rp-nomix` (`eq:curved-rp-nomix-quantiles`): for any
measure family `μ` with CDF `curvedNoMixCDF R F₀ · t`, `Q_p(t) = exp(α(p) * t) * Q_p(0)` and
`F(Q_p(t), t) = p`. -/
theorem curvedNoMix_quantile_eq {R f₀ F₀ : ℝ → ℝ} {μ : ℝ → Measure ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    (hμ : ∀ t ≥ 0, ∀ x, ProbabilityTheory.cdf (μ t) x = curvedNoMixCDF R F₀ x t)
    {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht : 0 ≤ t) :
    quantileOfMeasure μ p t =
      Real.exp (infinitesimalMean R p * t) * quantileOfMeasure μ p 0 ∧
      curvedNoMixCDF R F₀ (quantileOfMeasure μ p t) t = p := by
  have hqt : quantileOfMeasure μ p t = sInf {x : ℝ | p ≤ curvedNoMixCDF R F₀ x t} := by
    rw [quantileOfMeasure_apply, MeasureTheory.Measure.quantile_def]; simp only [hμ t ht]
  have hq0 : quantileOfMeasure μ p 0 = sInf {x : ℝ | p ≤ curvedNoMixCDF R F₀ x 0} := by
    rw [quantileOfMeasure_apply, MeasureTheory.Measure.quantile_def]; simp only [hμ 0 le_rfl]
  refine ⟨hqt ▸ hq0 ▸ sInf_curvedNoMixCDF_eq hRV hf₀ hf₀_pos hF₀ hp0 hp1 ht, ?_⟩
  rw [hqt, ← ProbabilityTheory.genInvCdf_apply (fun x ↦ curvedNoMixCDF R F₀ x t) p]
  exact (curvedNoMixCDF_isCdf hRV hf₀ hf₀_pos hF₀ ht).apply_genInvCdf
    (curvedNoMixCDF_continuous hRV hf₀ hf₀_pos hF₀ ht) hp0 hp1

/-- Spatial derivative of `curvedNoMixCDF` equals `curvedNoMixPDF` (with the repaired `q`
factor in the denominator). -/
theorem curvedNoMixPDF_eq_deriv_curvedNoMixCDF {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    HasDerivAt (fun ξ ↦ curvedNoMixCDF R F₀ ξ t) (curvedNoMixPDF R f₀ F₀ x t) x := by
  have hq_pos := curvedCharPreimage_pos hRV hf₀ hf₀_pos hF₀ hx ht
  refine ((initialCDF_hasDerivAt hf₀ hF₀ hq_pos).comp x
    (hasDerivAt_curvedCharPreimage_x hRV hf₀ hf₀_pos hF₀ hx ht)).congr_deriv ?_
  rw [curvedNoMixPDF_apply]; ring

/-- First-order transport PDE (`eq:pde-nomix-cdf`), initial condition, boundary condition at `0`,
and limit at `∞` for `curvedNoMixCDF`. -/
theorem curvedNoMixCDF_pde {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hf₀ : IsAdmissibleInitialPDF f₀)
    (hf₀_pos : ∀ x > 0, 0 < f₀ x) (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ) :
    (∀ x > 0, ∀ t > 0,
      DifferentiableAt ℝ (curvedNoMixCDF R F₀ x) t ∧
      DifferentiableAt ℝ (fun ξ ↦ curvedNoMixCDF R F₀ ξ t) x ∧
      deriv (curvedNoMixCDF R F₀ x) t +
        infinitesimalMean R (curvedNoMixCDF R F₀ x t) * x *
          deriv (fun ξ ↦ curvedNoMixCDF R F₀ ξ t) x = 0) ∧
    (∀ x ≥ 0, curvedNoMixCDF R F₀ x 0 = F₀ x) ∧
    (∀ t ≥ 0, curvedNoMixCDF R F₀ 0 t = 0) ∧
    (∀ t ≥ 0, Filter.Tendsto (fun x ↦ curvedNoMixCDF R F₀ x t) Filter.atTop (nhds 1)) := by
  refine ⟨fun x hx t ht ↦ ?_, fun x hx ↦ ?_, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · set q := curvedCharPreimage R F₀ x t
    have hq_pos : 0 < q := curvedCharPreimage_pos hRV hf₀ hf₀_pos hF₀ hx ht.le
    have hFt : HasDerivAt (curvedNoMixCDF R F₀ x)
        (f₀ q * (-(infinitesimalMean R (F₀ q) * q) /
          (1 + deriv (infinitesimalMean R) (F₀ q) * q * f₀ q * t))) t :=
      (initialCDF_hasDerivAt hf₀ hF₀ hq_pos).comp t
        (hasDerivAt_curvedCharPreimage_t hRV hf₀ hf₀_pos hF₀ hx ht)
    have hFx := curvedNoMixPDF_eq_deriv_curvedNoMixCDF hRV hf₀ hf₀_pos hF₀ hx ht.le
    refine ⟨hFt.differentiableAt, hFx.differentiableAt, ?_⟩
    rw [hFt.deriv, hFx.deriv, curvedNoMixPDF_apply, curvedNoMixCDF_apply]
    have hx_eq : x = Real.exp (infinitesimalMean R (F₀ q) * t) * q := by
      simpa only [curvedCharMap_apply, q] using
        (curvedCharMap_curvedCharPreimage hRV hf₀ hf₀_pos hF₀ hx ht.le).symm
    have hD_pos : 0 < 1 + deriv (infinitesimalMean R) (F₀ q) * q * f₀ q * t := by
      have hα' := infinitesimalMean_deriv_nonneg hRV (initialCDF_mem_Ioo hf₀ hf₀_pos hF₀ hq_pos)
      have hfpos := hf₀_pos q hq_pos
      have hfac : 0 ≤ deriv (infinitesimalMean R) (F₀ q) * q * f₀ q * t := by positivity
      linarith
    calc f₀ q * (-(infinitesimalMean R (F₀ q) * q) /
            (1 + deriv (infinitesimalMean R) (F₀ q) * q * f₀ q * t)) +
          infinitesimalMean R (F₀ q) * x *
            (f₀ q * Real.exp (-infinitesimalMean R (F₀ q) * t) /
              (1 + deriv (infinitesimalMean R) (F₀ q) * q * f₀ q * t))
        = (f₀ q * -(infinitesimalMean R (F₀ q) * q) +
            infinitesimalMean R (F₀ q) * q * f₀ q *
              (Real.exp (infinitesimalMean R (F₀ q) * t) *
                Real.exp (-infinitesimalMean R (F₀ q) * t))) /
            (1 + deriv (infinitesimalMean R) (F₀ q) * q * f₀ q * t) := by rw [hx_eq]; ring
      _ = 0 := by
          rw [← Real.exp_add, show infinitesimalMean R (F₀ q) * t +
            -infinitesimalMean R (F₀ q) * t = 0 by ring, Real.exp_zero, mul_one]
          field_simp [hD_pos.ne']; ring
  · rw [curvedNoMixCDF_apply, curvedCharPreimage_zero_time R F₀ hx]
  · rw [curvedNoMixCDF_apply, curvedCharPreimage_of_nonpos R F₀ le_rfl t, initialCDF_zero hF₀]
  · exact curvedNoMixCDF_tendsto_atTop hRV hf₀ hf₀_pos hF₀ ht

/-- Full `IsIncomeCDFSolution` for `curvedNoMixCDF` when `R` is `C²` on `(0, 1)`. -/
theorem curvedNoMixCDF_isIncomeCDFSolution {R f₀ F₀ : ℝ → ℝ}
    (hRV : IsAdmissibleGrowthVar R 0) (hR2 : ContDiffOn ℝ 2 R (Set.Ioo 0 1))
    (hf₀ : IsAdmissibleInitialPDF f₀) (hf₀_pos : ∀ x > 0, 0 < f₀ x)
    (hF₀ : ∀ x ≥ 0, F₀ x = ∫ ξ in (0 : ℝ)..x, f₀ ξ) :
    IsIncomeCDFSolution R 0 0 F₀ (curvedNoMixCDF R F₀) := by
  have hpde := curvedNoMixCDF_pde hRV hf₀ hf₀_pos hF₀
  rw [isIncomeCDFSolution_iff]
  refine ⟨fun x hx t ht ↦ ?_, hpde.2.1, fun t ht ↦ hpde.2.2.1 t ht.le,
    fun t ht ↦ hpde.2.2.2 t ht.le⟩
  rcases hpde.1 x hx t ht with ⟨ht_diff, hx_diff, hpde_eq⟩
  refine ⟨ht_diff, hx_diff, ?_, by simp only [infinitesimalVar_zero]; linarith⟩
  have hev : deriv (fun ξ ↦ curvedNoMixCDF R F₀ ξ t) =ᶠ[nhds x]
      fun ξ ↦ curvedNoMixPDF R f₀ F₀ ξ t := by
    filter_upwards [Ioi_mem_nhds hx] with ξ hξ
    exact (curvedNoMixPDF_eq_deriv_curvedNoMixCDF hRV hf₀ hf₀_pos hF₀ hξ ht.le).deriv
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hq_pos := curvedCharPreimage_pos hRV hf₀ hf₀_pos hF₀ hx ht.le
  have hq_diff := (hasDerivAt_curvedCharPreimage_x hRV hf₀ hf₀_pos hF₀ hx ht.le).differentiableAt
  have hFq_diff : DifferentiableAt ℝ (fun ξ ↦ F₀ (curvedCharPreimage R F₀ ξ t)) x :=
    (initialCDF_hasDerivAt hf₀ hF₀ hq_pos).differentiableAt.comp x hq_diff
  have hf₀q_diff : DifferentiableAt ℝ (fun ξ ↦ f₀ (curvedCharPreimage R F₀ ξ t)) x :=
    ((((isAdmissibleInitialPDF_iff f₀).mp hf₀).1.differentiableOn one_ne_zero).differentiableAt
      (Ioi_mem_nhds hq_pos)).comp x hq_diff
  have hα2 : ContDiffOn ℝ 2 (infinitesimalMean R) (Set.Ioo 0 1) := fun p hp ↦ by
    have hR0 := ((isAdmissibleGrowthVar_iff R 0).mp hRV).2.2.1 p (Set.Ioo_subset_Icc_self hp)
    have heq : infinitesimalMean R = fun u ↦ Real.log (1 + R u / 100) := by
      ext u; exact infinitesimalMean_apply R u
    rw [heq]
    exact (Real.contDiffAt_log.mpr (by linarith)).comp_contDiffWithinAt p
      ((contDiffOn_const.add (hR2.div_const 100)) p hp)
  have hmem := initialCDF_mem_Ioo hf₀ hf₀_pos hF₀ hq_pos
  have hα'_diff : DifferentiableAt ℝ (deriv (infinitesimalMean R))
      (F₀ (curvedCharPreimage R F₀ x t)) :=
    ((hα2.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hmem)
  have hα_diff := (infinitesimalMean_hasDerivAt hRV hmem).differentiableAt
  have hα'Fq_diff : DifferentiableAt ℝ
      (fun ξ ↦ deriv (infinitesimalMean R) (F₀ (curvedCharPreimage R F₀ ξ t))) x :=
    DifferentiableAt.comp (g := deriv (infinitesimalMean R))
      (f := fun ξ ↦ F₀ (curvedCharPreimage R F₀ ξ t)) x hα'_diff hFq_diff
  have hnum_diff : DifferentiableAt ℝ (fun ξ ↦
      f₀ (curvedCharPreimage R F₀ ξ t) *
        Real.exp (-infinitesimalMean R (F₀ (curvedCharPreimage R F₀ ξ t)) * t)) x :=
    hf₀q_diff.mul ((((hα_diff.comp x hFq_diff).neg).mul_const t).exp)
  have hden_diff : DifferentiableAt ℝ (fun ξ ↦
      1 + deriv (infinitesimalMean R) (F₀ (curvedCharPreimage R F₀ ξ t)) *
        curvedCharPreimage R F₀ ξ t * f₀ (curvedCharPreimage R F₀ ξ t) * t) x :=
    (differentiableAt_const 1).add (((hα'Fq_diff.mul hq_diff).mul hf₀q_diff).mul_const t)
  have hden_ne : 1 + deriv (infinitesimalMean R) (F₀ (curvedCharPreimage R F₀ x t)) *
      curvedCharPreimage R F₀ x t * f₀ (curvedCharPreimage R F₀ x t) * t ≠ 0 := by
    have hα' := infinitesimalMean_deriv_nonneg hRV hmem
    have hfpos := hf₀_pos _ hq_pos
    have hfac : 0 ≤ deriv (infinitesimalMean R) (F₀ (curvedCharPreimage R F₀ x t)) *
        curvedCharPreimage R F₀ x t * f₀ (curvedCharPreimage R F₀ x t) * t := by positivity
    linarith
  simp only [curvedNoMixPDF_apply]
  exact hnum_diff.div hden_diff hden_ne

/-- Counterexample to the unrepaired density formula `income_ineq.tex:498` (which omits the
factor `q` in the denominator `1 + α'(F₀(q)) q f₀(q) t`): for `R(p) = 100 (e^p - 1)`,
`f₀ = logNormalPDFReal 0 1`, `t = 1`, `q = e`, and `x = curvedCharMap R F₀ 1 e`, the true
density `∂_x F(x, 1)` differs strictly from `f₀(q) e^{-α(F₀(q)) t} / (1 + α'(F₀(q)) f₀(q) t)`. -/
theorem curvedNoMixPDF_missing_q_counterexample :
    ¬ ∀ (R f₀ F₀ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (x t q : ℝ),
      IsAdmissibleGrowthVar R 0 → ContDiffOn ℝ 2 R (Set.Ioo 0 1) →
      IsAdmissibleInitialPDF f₀ → (∀ y > 0, 0 < f₀ y) →
      (∀ y ≥ 0, F₀ y = ∫ ξ in (0 : ℝ)..y, f₀ ξ) →
      IsIncomeCDFSolution R 0 0 F₀ F →
      0 < x → 0 < t → 0 < q → curvedCharMap R F₀ t q = x →
      deriv (fun ξ ↦ F ξ t) x =
        (f₀ q * Real.exp (-infinitesimalMean R (F₀ q) * t)) /
          (1 + deriv (infinitesimalMean R) (F₀ q) * f₀ q * t) := by
  intro h
  let R : ℝ → ℝ := fun p ↦ 100 * (Real.exp p - 1)
  let f₀ : ℝ → ℝ := TauCeti.Probability.logNormalPDFReal 0 1
  let F₀ : ℝ → ℝ := fun y ↦ ∫ ξ in (0 : ℝ)..y, f₀ ξ
  let q : ℝ := Real.exp 1
  let x : ℝ := curvedCharMap R F₀ 1 q
  have hR_c2 : ContDiff ℝ 2 R := contDiff_const.mul (Real.contDiff_exp.sub contDiff_const)
  have hRV : IsAdmissibleGrowthVar R 0 := by
    rw [isAdmissibleGrowthVar_iff]
    refine ⟨(hR_c2.contDiffOn).of_le (by norm_num),
      fun _ _ _ _ hpq ↦ by simp only [R]; linarith [Real.exp_le_exp.mpr hpq],
      fun _ hp ↦ by simp only [R]; linarith [Real.one_le_exp hp.1],
      by simp only [R, Real.exp_zero, sub_self, mul_zero]; norm_num, le_rfl⟩
  have hf₀ := isAdmissibleInitialPDF_logNormalPDFReal 0 one_ne_zero
  have hf₀_pos : ∀ y > 0, 0 < f₀ y := fun _ ↦ TauCeti.Probability.logNormalPDFReal_pos 0 one_ne_zero
  have hF₀ : ∀ y ≥ 0, F₀ y = ∫ ξ in (0 : ℝ)..y, f₀ ξ := fun _ _ ↦ rfl
  have hq_pos : 0 < q := Real.exp_pos 1
  have hx_pos : 0 < x := by
    simp only [x, curvedCharMap_apply]; exact mul_pos (Real.exp_pos _) hq_pos
  have hclaim := h R f₀ F₀ (curvedNoMixCDF R F₀) x 1 q hRV hR_c2.contDiffOn hf₀ hf₀_pos hF₀
    (curvedNoMixCDF_isIncomeCDFSolution hRV hR_c2.contDiffOn hf₀ hf₀_pos hF₀)
    hx_pos zero_lt_one hq_pos rfl
  have hα_id : infinitesimalMean R = id := funext fun p ↦ by
    rw [infinitesimalMean_apply]
    simp only [R, id_eq, show 1 + 100 * (Real.exp p - 1) / 100 = Real.exp p by ring, Real.log_exp]
  rw [(curvedNoMixPDF_eq_deriv_curvedNoMixCDF hRV hf₀ hf₀_pos hF₀ hx_pos zero_le_one).deriv,
    curvedNoMixPDF_apply, curvedCharPreimage_curvedCharMap hRV hf₀ hf₀_pos hF₀ hq_pos zero_le_one,
    hα_id, deriv_id (F₀ q)] at hclaim
  simp only [id_eq, mul_one, one_mul] at hclaim
  have hnum_pos : 0 < f₀ q * Real.exp (-F₀ q) := mul_pos (hf₀_pos q hq_pos) (Real.exp_pos _)
  have hq_gt : 1 < q := Real.one_lt_exp_iff.mpr zero_lt_one
  have hden1 : 0 < 1 + f₀ q := by linarith [hf₀_pos q hq_pos]
  have hlt_den : 1 + f₀ q < 1 + q * f₀ q := by nlinarith [hf₀_pos q hq_pos]
  exact (div_lt_div_of_pos_left hnum_pos hden1 hlt_den).ne hclaim

end Papers.arxiv_2503_17375
