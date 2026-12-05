module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fournier,
   "On gelation for the Smoluchowski equation", arXiv:2501.03867 (v1),
   https://arxiv.org/abs/2501.03867. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_03867.MassConservation

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Subcritical and Critical Non-Gelation for Linear-Type Coagulation Kernels

This module formalizes Proposition `log2` (`\label{log2}`) (i) of Nicolas Fournier,
*On gelation for the Smoluchowski equation* (`arXiv:2501.03867v1`): if
$$K(x, y) \le (x + y) \log(e + x \wedge y) \quad (x, y > 0)$$
and $M_1(f_0) + M_2(f_0) < \infty$, then the second moment $M_2(f_t)$ satisfies the uniform
double-exponential bound
$$M_2(f_t) \le \mathrm{ofReal}\Bigl(M_1(f_0)
  \exp\bigl(\log(e + M_2(f_0)/M_1(f_0)) e^{2 M_1(f_0) t}\bigr)\Bigr)$$
for all $t \ge 0$, and every weak solution $(f_t)_{t \ge 0}$ is non-gelling (`¬ IsGelling f`).
(Proposition `log2` (ii) for $\alpha > 1$ is formalized in
`Papers.«arxiv-2501.03867».CriticalLinearLogGelation`.)

## Main declarations

* `Papers.«arxiv-2501.03867».integral_mul_log_exp_one_add_le`: Jensen and perspective-monotonicity
  bound $\int_{(0, a]} y \log(e + y) \, \mu(dy) \le A \log(e + A^{-1} \int_{(0, a]} y^2 \, \mu(dy))$
  for $A \ge M_1(\mu) > 0$.
* `Papers.«arxiv-2501.03867».moment_two_le_of_le_add_mul_log`: uniform double-exponential
  propagation of $M_2(f_t)$ when $K(x, y) \le (x + y) \log(e + x \wedge y)$.
* `Papers.«arxiv-2501.03867».not_isGelling_of_le_add_mul_log`: Proposition `log2` (i), absence of
  gelation when $K(x, y) \le (x + y) \log(e + x \wedge y)$ and $M_1(f_0) + M_2(f_0) < \infty$.

## Source correspondence

* `main.tex` (`arXiv:2501.03867v1`):
  * Proposition `\label{log2}` (i) (lines 511–569): `integral_mul_log_exp_one_add_le`,
    `moment_two_le_of_le_add_mul_log`, `not_isGelling_of_le_add_mul_log`.
-/

@[expose] public section

namespace Papers.arxiv_2501_03867

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Section 1: Elementary Logarithmic, Convexity, and Integral Helpers -/

section ElementaryBounds

private lemma one_le_log_exp_one_add {u : ℝ} (hu : 0 ≤ u) : 1 ≤ Real.log (Real.exp 1 + u) :=
  (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hu))

private lemma log_exp_one_add_pos {u : ℝ} (hu : 0 ≤ u) : 0 < Real.log (Real.exp 1 + u) :=
  lt_of_lt_of_le zero_lt_one (one_le_log_exp_one_add hu)

private lemma log_exp_one_add_le_one_add {u : ℝ} (hu : 0 ≤ u) :
    Real.log (Real.exp 1 + u) ≤ 1 + u := by
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  calc Real.log (Real.exp 1 + u) ≤ Real.log (Real.exp 1 * (1 + u)) :=
        Real.log_le_log (by linarith [Real.exp_pos 1]) (by nlinarith)
    _ = 1 + Real.log (1 + u) := by
        rw [Real.log_mul (Real.exp_ne_zero 1) (by linarith), Real.log_exp]
    _ ≤ 1 + u := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith)]

private lemma concaveOn_log_exp_one_add :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun y ↦ Real.log (Real.exp 1 + y)) := by
  have hd : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun y ↦ Real.log (Real.exp 1 + y)) ((Real.exp 1 + x)⁻¹) x := fun x hx ↦ by
    simpa [one_div] using ((hasDerivAt_id x).const_add (Real.exp 1)).log
      (by simp only [id_eq]; linarith [Real.exp_pos 1])
  have hanti : AntitoneOn (deriv (fun y ↦ Real.log (Real.exp 1 + y))) (interior (Ici (0 : ℝ))) := by
    intro x hx y hy hxy
    rw [interior_Ici] at hx hy
    have hx' : 0 < x := hx
    rw [(hd x hx').deriv, (hd y hy).deriv]
    exact inv_anti₀ (by linarith [Real.exp_pos 1]) (by linarith)
  exact hanti.concaveOn_of_deriv (convex_Ici 0)
    ((continuousOn_const.add continuousOn_id).log fun y hy ↦ by
      have hy' : 0 ≤ y := hy
      simp only [Pi.add_apply, id_eq]; linarith [Real.exp_pos 1])
    fun x hx ↦ (hd x (by rwa [interior_Ici] at hx)).differentiableAt.differentiableWithinAt

private lemma hasDerivAt_mul_log_exp_one_add_div {b z : ℝ} (hb : 0 ≤ b) (hz : 0 < z) :
    HasDerivAt (fun t ↦ t * Real.log (Real.exp 1 + b / t))
      (Real.log (Real.exp 1 + b / z) - b / (Real.exp 1 * z + b)) z := by
  have harg_pos : 0 < Real.exp 1 + b / z := by linarith [Real.exp_pos 1, div_nonneg hb hz.le]
  have hdiv : HasDerivAt (fun t ↦ Real.exp 1 + b / t) (-b / z ^ 2) z := by
    simpa [div_eq_mul_inv, neg_div] using
      ((hasDerivAt_inv hz.ne').const_mul b).const_add (Real.exp 1)
  have hmul := (hasDerivAt_id z).mul (hdiv.log harg_pos.ne')
  dsimp only [Pi.mul_apply, id_eq] at hmul
  have hval : 1 * Real.log (Real.exp 1 + b / z) + z * ((-b / z ^ 2) / (Real.exp 1 + b / z)) =
      Real.log (Real.exp 1 + b / z) - b / (Real.exp 1 * z + b) := by
    have hd1 : Real.exp 1 + b / z ≠ 0 := harg_pos.ne'
    have hd2 : Real.exp 1 * z + b ≠ 0 := by
      have : 0 < Real.exp 1 * z := mul_pos (Real.exp_pos 1) hz
      linarith
    field_simp [hz.ne', hd1, hd2]; ring
  rwa [hval] at hmul

private lemma monotoneOn_mul_log_exp_one_add_div {b : ℝ} (hb : 0 ≤ b) :
    MonotoneOn (fun z ↦ z * Real.log (Real.exp 1 + b / z)) (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (continuousOn_id.mul ((continuousOn_const.add
      (continuousOn_const.div continuousOn_id fun x hz ↦ ne_of_gt hz)).log
      fun x hz ↦ by
        have hz' : 0 < x := hz
        simp only [Pi.add_apply, Pi.div_apply, id_eq]
        linarith [Real.exp_pos 1, div_nonneg hb hz'.le]))
    (fun z hz ↦ by
      rw [interior_Ioi] at hz
      exact (hasDerivAt_mul_log_exp_one_add_div hb hz).differentiableAt.differentiableWithinAt)
    fun z hz ↦ ?_
  rw [interior_Ioi] at hz; rw [(hasDerivAt_mul_log_exp_one_add_div hb hz).deriv]
  set w : ℝ := b / (Real.exp 1 * z)
  have hw : 0 ≤ w := div_nonneg hb (mul_pos (Real.exp_pos 1) hz).le
  have hez_ne : Real.exp 1 * z ≠ 0 := (mul_pos (Real.exp_pos 1) hz).ne'
  have hlog1 : Real.log (Real.exp 1 + b / z) = 1 + Real.log (1 + w) := by
    have hsplit : Real.exp 1 + b / z = Real.exp 1 * (1 + w) := by
      dsimp [w]; field_simp [hz.ne', hez_ne]
    rw [hsplit, Real.log_mul (Real.exp_ne_zero 1) (by linarith), Real.log_exp]
  have hfrac : b / (Real.exp 1 * z + b) = 1 - (1 + w)⁻¹ := by
    have hsplit : Real.exp 1 * z + b = (Real.exp 1 * z) * (1 + w) := by
      dsimp [w]; field_simp [hz.ne', hez_ne]
    have hw1_ne : 1 + w ≠ 0 := by linarith
    rw [hsplit, div_mul_eq_div_div, show b / (Real.exp 1 * z) = w from rfl]
    field_simp [hw1_ne]; ring
  have hinv_le : -Real.log (1 + w) ≤ (1 + w)⁻¹ - 1 := by
    rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
  rw [hlog1, hfrac]; linarith

private lemma setIntegral_le_of_nonneg_right {μ : Measure ℝ} {s : Set ℝ} {g h : ℝ → ℝ}
    (hs : MeasurableSet s) (hh_int : IntegrableOn h s μ) (hh_nn : ∀ x ∈ s, 0 ≤ h x)
    (hgh : ∀ x ∈ s, g x ≤ h x) : ∫ x in s, g x ∂μ ≤ ∫ x in s, h x ∂μ := by
  by_cases hg_int : IntegrableOn g s μ
  · exact setIntegral_mono_on hg_int hh_int hs hgh
  · rw [integral_undef hg_int]; exact setIntegral_nonneg hs hh_nn

private lemma setIntegral_Ioi_indicator_Ioc_eq (μ : Measure ℝ) (a : ℝ) (g : ℝ → ℝ) :
    ∫ x in Ioi 0, (Ioc 0 a).indicator g x ∂μ = ∫ x in Ioc 0 a, g x ∂μ := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc,
    Set.indicator_indicator, inter_eq_right.mpr Ioc_subset_Ioi_self]

private lemma integrableOn_Ioc_id_of_moment_one_lt_top {μ : Measure ℝ} (hm : moment 1 μ < ⊤)
    (a : ℝ) : IntegrableOn (fun y : ℝ ↦ y) (Ioc 0 a) μ := by
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ y in Ioc 0 a, ‖y‖ₑ ∂μ ≤ ∫⁻ y in Ioi 0, ENNReal.ofReal y ∂μ :=
        (lintegral_mono_set Ioc_subset_Ioi_self).trans'
          (setLIntegral_mono' measurableSet_Ioc fun _ hy ↦ (Real.eNorm_eq_ofReal hy.1.le).le)
    _ = moment 1 μ := (moment_one_eq μ).symm
    _ < ⊤ := hm

end ElementaryBounds

/-! ### Section 2: Proposition `log2` (i) — Subcritical / Critical Non-Gelation ($\alpha = 1$) -/

section SubcriticalNonGelation

private lemma integrableOn_Ioc_sq_of_lintegral_lt_top {μ : Measure ℝ} {a : ℝ}
    (hm2 : ∫⁻ y in Ioc 0 a, ENNReal.ofReal (y ^ 2) ∂μ < ⊤) :
    IntegrableOn (fun y : ℝ ↦ y ^ 2) (Ioc 0 a) μ := by
  refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  rwa [setLIntegral_congr_fun measurableSet_Ioc fun y _ ↦ Real.eNorm_eq_ofReal (sq_nonneg y)]

private lemma integrableOn_Ioc_mul_log_exp_one_add {μ : Measure ℝ} (hm : moment 1 μ < ⊤)
    (a : ℝ) : IntegrableOn (fun y : ℝ ↦ y * Real.log (Real.exp 1 + y)) (Ioc 0 a) μ := by
  refine ((integrableOn_Ioc_id_of_moment_one_lt_top hm a).const_mul
    (Real.log (Real.exp 1 + max a 0))).mono'
    ((measurable_id.mul
      (Real.measurable_log.comp (measurable_const.add measurable_id))).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg hy.1.le (log_exp_one_add_pos hy.1.le).le),
    mul_comm (Real.log _)]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith [Real.exp_pos 1, hy.1]) (by linarith [hy.2, le_max_left a 0]))
    hy.1.le

private lemma integral_mul_log_exp_one_add_le_aux {μ : Measure ℝ} {a A : ℝ}
    (hm1 : moment 1 μ < ⊤) (hm2 : ∫⁻ y in Ioc 0 a, ENNReal.ofReal (y ^ 2) ∂μ < ⊤)
    (hA_pos : 0 < A) (hA_ge : (moment 1 μ).toReal ≤ A) :
    ∫ y in Ioc 0 a, y * Real.log (Real.exp 1 + y) ∂μ ≤
      A * Real.log (Real.exp 1 + (∫ y in Ioc 0 a, y ^ 2 ∂μ) / A) := by
  set Z : ℝ := ∫ y in Ioc 0 a, y ∂μ
  set B : ℝ := ∫ y in Ioc 0 a, y ^ 2 ∂μ
  have hZ_nn : 0 ≤ Z := setIntegral_nonneg measurableSet_Ioc fun _ hy ↦ hy.1.le
  have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hZ_nn with hZ0 | hZ_pos
  · have hZ0' : ∫ y in Ioc 0 a, y ∂μ = 0 := hZ0.symm
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hy ↦ hy.1.le)
      (integrableOn_Ioc_id_of_moment_one_lt_top hm1 a)).mp hZ0'
    have hzero_ae : (fun y ↦ y * Real.log (Real.exp 1 + y)) =ᵐ[μ.restrict (Ioc 0 a)] 0 :=
      hae0.mono fun y hy ↦ by change y = 0 at hy; simp [hy]
    rw [integral_eq_zero_of_ae hzero_ae]
    exact mul_nonneg hA_pos.le (log_exp_one_add_pos (div_nonneg hB_nn hA_pos.le)).le
  · let g : ℝ → ℝ≥0∞ := (Ioc 0 a).indicator fun y ↦ ENNReal.ofReal (y / Z)
    let ν : Measure ℝ := μ.withDensity g
    have hg_meas : Measurable g :=
      ((measurable_id.div_const Z).ennreal_ofReal).indicator measurableSet_Ioc
    have hg_lt_top : ∀ᵐ y ∂μ, g y < ⊤ := ae_of_all _ fun y ↦ by
      by_cases hy : y ∈ Ioc 0 a <;> simp [g, hy]
    have hm1' : ∫⁻ x in Ioi 0, ENNReal.ofReal x ∂μ < ⊤ := by rwa [← moment_one_eq]
    have hZ_lint : ∫⁻ y in Ioc 0 a, ENNReal.ofReal y ∂μ = ENNReal.ofReal Z := by
      have hfin_Z : ∫⁻ y in Ioc 0 a, ENNReal.ofReal y ∂μ < ⊤ :=
        (lintegral_mono_set Ioc_subset_Ioi_self).trans_lt hm1'
      have h1 : Z = (∫⁻ y in Ioc 0 a, ENNReal.ofReal y ∂μ).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          ((ae_restrict_mem measurableSet_Ioc).mono fun _ hy ↦ hy.1.le)
          (integrableOn_Ioc_id_of_moment_one_lt_top hm1 a).aestronglyMeasurable
      rw [h1, ENNReal.ofReal_toReal hfin_Z.ne]
    have hν_univ : ν univ = 1 := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        show ∫⁻ y, g y ∂μ = ENNReal.ofReal Z⁻¹ * ∫⁻ y in Ioc 0 a, ENNReal.ofReal y ∂μ by
          rw [← lintegral_indicator measurableSet_Ioc,
            ← lintegral_const_mul' (ENNReal.ofReal Z⁻¹) _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : y ∈ Ioc 0 a
          · simp [g, hy, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]
          · simp [g, hy],
        hZ_lint, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le),
        inv_mul_cancel₀ hZ_pos.ne', ENNReal.ofReal_one]
    have : IsProbabilityMeasure ν := ⟨hν_univ⟩
    have hν_mem : ∀ᵐ y ∂ν, y ∈ Ici (0 : ℝ) := by
      rw [ae_iff, show {a | a ∉ Ici (0 : ℝ)} = (Ici (0 : ℝ))ᶜ from rfl,
        withDensity_apply _ measurableSet_Ici.compl, lintegral_eq_zero_iff hg_meas]
      refine (ae_restrict_mem measurableSet_Ici.compl).mono fun y hy ↦ ?_
      have hnot : y ∉ Ioc 0 a := fun h ↦ hy h.1.le
      simp [g, hnot]
    have h_sq_eq : (fun y : ℝ ↦ y * (g y).toReal) = (Ioc 0 a).indicator fun y ↦ Z⁻¹ * y ^ 2 := by
      ext y; by_cases hy : y ∈ Ioc 0 a
      · simp only [g, indicator_of_mem hy,
          ENNReal.toReal_ofReal (div_nonneg hy.1.le hZ_pos.le)]; ring
      · simp [g, hy]
    have h_log_eq : (fun y : ℝ ↦ Real.log (Real.exp 1 + y) * (g y).toReal) =
        (Ioc 0 a).indicator fun y ↦ Z⁻¹ * (y * Real.log (Real.exp 1 + y)) := by
      ext y; by_cases hy : y ∈ Ioc 0 a
      · simp only [g, indicator_of_mem hy,
          ENNReal.toReal_ofReal (div_nonneg hy.1.le hZ_pos.le)]; ring
      · simp [g, hy]
    have hjensen := (concaveOn_log_exp_one_add.neg).map_integral_le
      (continuousOn_const.add continuousOn_id |>.log fun y hy ↦ by
        have hy' : 0 ≤ y := hy
        simp only [Pi.add_apply, id_eq]; linarith [Real.exp_pos 1]).neg isClosed_Ici hν_mem
      ((integrable_withDensity_iff hg_meas hg_lt_top).mpr (by
        rw [h_sq_eq, integrable_indicator_iff measurableSet_Ioc]
        exact (integrableOn_Ioc_sq_of_lintegral_lt_top hm2).const_mul Z⁻¹))
      ((integrable_withDensity_iff hg_meas hg_lt_top).mpr (by
        rw [h_log_eq, integrable_indicator_iff measurableSet_Ioc]
        exact (integrableOn_Ioc_mul_log_exp_one_add hm1 a).const_mul Z⁻¹)).neg
    simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff] at hjensen
    have hid_eq : ∫ y, y ∂ν = B / Z := by
      rw [integral_withDensity_eq_integral_toReal_smul hg_meas hg_lt_top,
        show (fun y : ℝ ↦ (g y).toReal • y) = (Ioc 0 a).indicator fun y ↦ Z⁻¹ * y ^ 2 by
          ext y; simpa [smul_eq_mul, mul_comm] using congr_fun h_sq_eq y,
        integral_indicator measurableSet_Ioc, integral_const_mul]; dsimp [B]; ring
    have hlog_eq : ∫ y, Real.log (Real.exp 1 + y) ∂ν =
        (∫ y in Ioc 0 a, y * Real.log (Real.exp 1 + y) ∂μ) / Z := by
      rw [integral_withDensity_eq_integral_toReal_smul hg_meas hg_lt_top,
        show (fun y : ℝ ↦ (g y).toReal • Real.log (Real.exp 1 + y)) =
            (Ioc 0 a).indicator fun y ↦ Z⁻¹ * (y * Real.log (Real.exp 1 + y)) by
          ext y; simpa [smul_eq_mul, mul_comm] using congr_fun h_log_eq y,
        integral_indicator measurableSet_Ioc, integral_const_mul]; ring
    rw [hid_eq, hlog_eq, div_le_iff₀ hZ_pos, mul_comm _ Z] at hjensen
    have hZ_le_mom : Z ≤ (moment 1 μ).toReal := by
      have h1 : Z = (∫⁻ y in Ioc 0 a, ENNReal.ofReal y ∂μ).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          ((ae_restrict_mem measurableSet_Ioc).mono fun _ hy ↦ hy.1.le)
          (integrableOn_Ioc_id_of_moment_one_lt_top hm1 a).aestronglyMeasurable
      rw [h1, moment_one_eq]
      exact ENNReal.toReal_mono hm1'.ne (lintegral_mono_set Ioc_subset_Ioi_self)
    exact hjensen.trans (monotoneOn_mul_log_exp_one_add_div hB_nn hZ_pos hA_pos
      (hZ_le_mom.trans hA_ge))

/-- **Step 1 of Proposition `log2` (i)**: For any Borel measure $\mu$ on $\mathbb{R}$ with
$M_1(\mu) + M_2(\mu) < \infty$, any $a > 0$, and any $A > 0$ with
$(M_1(\mu)).\mathrm{toReal} \le A$,
$$\int_{(0, a]} y \log(e + y) \, \mu(dy) \le
  A \log\Bigl(e + \frac{1}{A} \int_{(0, a]} y^2 \, \mu(dy)\Bigr).$$ -/
theorem integral_mul_log_exp_one_add_le {μ : Measure ℝ}
    (hm : moment 1 μ + moment 2 μ < ⊤) {a A : ℝ} (_ha : 0 < a) (hA_pos : 0 < A)
    (hA_ge : (moment 1 μ).toReal ≤ A) :
    ∫ y in Ioc 0 a, y * Real.log (Real.exp 1 + y) ∂μ ≤
      A * Real.log (Real.exp 1 + (∫ y in Ioc 0 a, y ^ 2 ∂μ) / A) := by
  have hm2_a : ∫⁻ y in Ioc 0 a, ENNReal.ofReal (y ^ 2) ∂μ < ⊤ :=
    ((lintegral_mono_set Ioc_subset_Ioi_self).trans_lt (moment_apply 2 μ ▸
      (ENNReal.add_lt_top.mp hm).2)).trans_le'
      (setLIntegral_mono' measurableSet_Ioc fun y _ ↦ by rw [Real.rpow_two])
  exact integral_mul_log_exp_one_add_le_aux (ENNReal.add_lt_top.mp hm).1 hm2_a hA_pos hA_ge

private lemma isBoundedNonnegTestFun_indicator_sq {a : ℝ} (_ha : 0 ≤ a) :
    IsBoundedNonnegTestFun ((Ioc 0 a).indicator (fun x : ℝ ↦ x ^ 2)) :=
  isBoundedNonnegTestFun_indicator measurableSet_Ioc (measurable_subtype_coe.pow_const 2)
    (fun _ _ _ ↦ sq_nonneg _) (a ^ 2) (sq_nonneg a) (fun _ hx hxa ↦ pow_le_pow_left₀ hx.le hxa.2 2)

private lemma setLIntegral_indicator_sq_lt_top {μ : Measure ℝ} (hm2 : moment 2 μ < ⊤) (a : ℝ) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal ((Ioc 0 a).indicator (fun y : ℝ ↦ y ^ 2) x) ∂μ < ⊤ :=
  (setLIntegral_mono' measurableSet_Ioi fun x _ ↦ ENNReal.ofReal_le_ofReal
    (by rw [Real.rpow_two]; exact indicator_le_self' (fun _ _ ↦ sq_nonneg _) x)).trans_lt
    (moment_apply 2 μ ▸ hm2)

private lemma testDiff_indicator_sq_mul_kernel_le {K : ℝ → ℝ → ℝ}
    (hK : IsMeasurableSymmKernel K)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K x y ≤ (x + y) * Real.log (Real.exp 1 + min x y))
    {a x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    testDiff ((Ioc 0 a).indicator (fun u : ℝ ↦ u ^ 2)) x y * K x y ≤
      2 * ((Ioc 0 a).indicator (fun u : ℝ ↦ u ^ 2) x *
          (Ioc 0 a).indicator (fun u : ℝ ↦ u * Real.log (Real.exp 1 + u)) y +
        (Ioc 0 a).indicator (fun u : ℝ ↦ u * Real.log (Real.exp 1 + u)) x *
          (Ioc 0 a).indicator (fun u : ℝ ↦ u ^ 2) y) := by
  let ψ : ℝ → ℝ := (Ioc 0 a).indicator (fun u : ℝ ↦ u ^ 2)
  let U : ℝ → ℝ := (Ioc 0 a).indicator (fun u : ℝ ↦ u * Real.log (Real.exp 1 + u))
  have hrhs_nn : 0 ≤ 2 * (ψ x * U y + U x * ψ y) := by
    have h1 := indicator_nonneg (s := Ioc 0 a) (f := fun u : ℝ ↦ u ^ 2) (fun _ _ ↦ sq_nonneg _) x
    have h2 := indicator_nonneg (s := Ioc 0 a) (f := fun u : ℝ ↦ u ^ 2) (fun _ _ ↦ sq_nonneg _) y
    have h3 := indicator_nonneg (s := Ioc 0 a) (f := fun u : ℝ ↦ u * Real.log (Real.exp 1 + u))
      (fun _ (h : _ ∈ Ioc 0 a) ↦ mul_nonneg h.1.le (log_exp_one_add_pos h.1.le).le) x
    have h4 := indicator_nonneg (s := Ioc 0 a) (f := fun u : ℝ ↦ u * Real.log (Real.exp 1 + u))
      (fun _ (h : _ ∈ Ioc 0 a) ↦ mul_nonneg h.1.le (log_exp_one_add_pos h.1.le).le) y
    positivity
  by_cases hxy : x + y ≤ a
  · have hx_mem : x ∈ Ioc (0 : ℝ) a := ⟨hx, by linarith⟩
    have hy_mem : y ∈ Ioc (0 : ℝ) a := ⟨hy, by linarith⟩
    have hxy_mem : x + y ∈ Ioc (0 : ℝ) a := ⟨add_pos hx hy, hxy⟩
    have htd : testDiff ψ x y = 2 * x * y := by
      simp only [testDiff_apply, ψ, indicator_of_mem hxy_mem,
        indicator_of_mem hx_mem, indicator_of_mem hy_mem]; ring
    have hlog_x := Real.log_le_log (by linarith [Real.exp_pos 1, le_min hx.le hy.le])
      (add_le_add_right (min_le_left x y) (Real.exp 1))
    have hlog_y := Real.log_le_log (by linarith [Real.exp_pos 1, le_min hx.le hy.le])
      (add_le_add_right (min_le_right x y) (Real.exp 1))
    simp only [indicator_of_mem hx_mem, indicator_of_mem hy_mem]; rw [htd]
    calc (2 * x * y) * K x y ≤ (2 * x * y) * ((x + y) * Real.log (Real.exp 1 + min x y)) :=
          mul_le_mul_of_nonneg_left (hK_le hx hy) (by positivity)
      _ = 2 * (x ^ 2 * (y * Real.log (Real.exp 1 + min x y)) +
            (x * Real.log (Real.exp 1 + min x y)) * y ^ 2) := by ring
      _ ≤ 2 * (x ^ 2 * (y * Real.log (Real.exp 1 + y)) +
            (x * Real.log (Real.exp 1 + x)) * y ^ 2) := by gcongr
  · have htd_le : testDiff ψ x y ≤ 0 := by
      simp only [testDiff_apply, ψ, indicator_of_notMem (fun h : x + y ∈ Ioc 0 a ↦ hxy h.2)]
      have h1 := indicator_nonneg (s := Ioc 0 a) (f := fun u : ℝ ↦ u ^ 2) (fun _ _ ↦ sq_nonneg _) x
      have h2 := indicator_nonneg (s := Ioc 0 a) (f := fun u : ℝ ↦ u ^ 2) (fun _ _ ↦ sq_nonneg _) y
      linarith
    exact (mul_nonpos_of_nonpos_of_nonneg htd_le (hK.nonneg hx hy)).trans hrhs_nn

private lemma gronwall_log_log_bound {Y : ℝ → ℝ} {A M₀ : ℝ}
    (hA : 0 < A) (hM₀ : 0 ≤ M₀) (hY_cont : ContinuousOn Y (Ici 0)) (hY_nn : ∀ t ≥ 0, 0 ≤ Y t)
    (hY_le : ∀ t ≥ 0, Y t ≤ M₀ + 2 * A * ∫ s in Ioc 0 t, Y s * Real.log (Real.exp 1 + Y s / A))
    {t : ℝ} (ht : 0 ≤ t) :
    Y t ≤ A * Real.exp (Real.log (Real.exp 1 + M₀ / A) * Real.exp (2 * A * t)) := by
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  let W : ℝ → ℝ := fun s ↦ Real.exp 1 + Y (max s 0) / A
  let W₀ : ℝ := Real.exp 1 + M₀ / A
  let R : ℝ → ℝ := fun s ↦ W₀ + 2 * A * ∫ u in (0 : ℝ)..s, W u * Real.log (W u)
  have hW_gt_one : ∀ s : ℝ, 1 < W s := fun s ↦
    lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one)
      (by have := hY_nn _ (le_max_right s 0); dsimp [W]; linarith [div_nonneg this hA.le])
  have hW_cont : Continuous W := continuous_const.add
    ((hY_cont.comp_continuous (continuous_id.max continuous_const)
      fun s ↦ le_max_right s 0).div_const A)
  have hG_cont : Continuous (fun s : ℝ ↦ W s * Real.log (W s)) :=
    hW_cont.mul (hW_cont.log fun s ↦ (zero_lt_one.trans (hW_gt_one s)).ne')
  have hlogW₀_ge_one : 1 ≤ Real.log W₀ := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by dsimp [W₀]; linarith [div_nonneg hM₀ hA.le]))
  have hR_ge_W₀ : ∀ s ≥ 0, W₀ ≤ R s := fun s hs ↦ by
    dsimp [R]; rw [intervalIntegral.integral_of_le hs]
    have hnn := setIntegral_nonneg (μ := volume) (s := Ioc 0 s) measurableSet_Ioc fun u _ ↦
      mul_nonneg (zero_lt_one.trans (hW_gt_one u)).le (Real.log_nonneg (hW_gt_one u).le)
    have : 0 ≤ 2 * A * ∫ u in Ioc 0 s, W u * Real.log (W u) := by positivity
    linarith
  have hW_le_R : ∀ s ≥ 0, W s ≤ R s := fun s hs ↦ by
    have hpull : (∫ u in Ioc 0 s, Y u * Real.log (Real.exp 1 + Y u / A)) / A =
        ∫ u in Ioc 0 s, (Y u / A) * Real.log (Real.exp 1 + Y u / A) := by
      rw [div_eq_inv_mul, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    have hdiv : Y s / A ≤
        M₀ / A + 2 * A * ∫ u in Ioc 0 s, (Y u / A) * Real.log (Real.exp 1 + Y u / A) := by
      rw [← hpull, div_le_iff₀ hA]
      set I := ∫ u in Ioc 0 s, Y u * Real.log (Real.exp 1 + Y u / A)
      calc Y s ≤ M₀ + 2 * A * I := hY_le s hs
        _ = (M₀ / A + 2 * A * (I / A)) * A := by
            rw [add_mul, div_mul_cancel₀ M₀ hA.ne', mul_assoc (2 * A) (I / A) A,
              div_mul_cancel₀ I hA.ne']
    have hint_le : ∫ u in Ioc 0 s, (Y u / A) * Real.log (Real.exp 1 + Y u / A) ≤
        ∫ u in (0 : ℝ)..s, W u * Real.log (W u) := by
      rw [intervalIntegral.integral_of_le hs]
      refine setIntegral_mono_on
        ((((hY_cont.mono Icc_subset_Ici_self).div_const A).mul
          (ContinuousOn.log
            (continuousOn_const.add ((hY_cont.mono Icc_subset_Ici_self).div_const A))
            fun u hu ↦ by
              have : 0 ≤ Y u / A := div_nonneg (hY_nn u hu.1) hA.le
              simp only [Pi.add_apply]; linarith [Real.exp_pos 1])).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self)
        hG_cont.integrableOn_Ioc measurableSet_Ioc fun u hu ↦ ?_
      rw [show W u = Real.exp 1 + Y u / A by simp [W, max_eq_left hu.1.le]]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos 1])
        (log_exp_one_add_pos (div_nonneg (hY_nn u hu.1.le) hA.le)).le
    have hWs_eq : W s = Real.exp 1 + Y s / A := by simp [W, max_eq_left hs]
    dsimp [R, W₀]
    have hmul_le := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 2 * A)
    linarith
  have hR_deriv : ∀ s : ℝ, HasDerivAt R (2 * A * (W s * Real.log (W s))) s := fun s ↦ by
    simpa [R] using ((intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 s)
      (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt).const_mul (2 * A)).const_add W₀
  let L : ℝ → ℝ := fun s ↦ Real.log (Real.log (R s)) - 2 * A * s
  have hR_pos : ∀ s ≥ 0, 0 < R s := fun s hs ↦
    lt_of_lt_of_le (by dsimp [W₀]; linarith [Real.exp_pos 1, div_nonneg hM₀ hA.le]) (hR_ge_W₀ s hs)
  have hlogR_ge_one : ∀ s ≥ 0, 1 ≤ Real.log (R s) := fun s hs ↦
    hlogW₀_ge_one.trans (Real.log_le_log
      (by dsimp [W₀]; linarith [Real.exp_pos 1, div_nonneg hM₀ hA.le]) (hR_ge_W₀ s hs))
  have hL_deriv : ∀ s ≥ 0,
      HasDerivAt L ((2 * A * (W s * Real.log (W s))) / (R s * Real.log (R s)) - 2 * A) s :=
    fun s hs ↦ by
      have h1 := (((hR_deriv s).log (hR_pos s hs).ne').log
        (zero_lt_one.trans_le (hlogR_ge_one s hs)).ne').sub
        ((hasDerivAt_id s).const_mul (2 * A))
      convert h1 using 1
      · dsimp [L]; rfl
      · ring
  have hL_anti : AntitoneOn L (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      ((ContinuousOn.log (ContinuousOn.log (fun s _ ↦ (hR_deriv s).continuousAt.continuousWithinAt)
        fun s hs ↦ (hR_pos s hs).ne') fun s hs ↦ (zero_lt_one.trans_le (hlogR_ge_one s hs)).ne').sub
        (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ by
        rw [interior_Ici] at hs; exact (hL_deriv s hs.le).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Ici] at hs; rw [(hL_deriv s hs.le).deriv]
    have hden_pos : 0 < R s * Real.log (R s) :=
      mul_pos (hR_pos s hs.le) (zero_lt_one.trans_le (hlogR_ge_one s hs.le))
    have hnum_le : W s * Real.log (W s) ≤ R s * Real.log (R s) :=
      mul_le_mul (hW_le_R s hs.le)
        (Real.log_le_log (zero_lt_one.trans (hW_gt_one s)) (hW_le_R s hs.le))
        (Real.log_nonneg (hW_gt_one s).le) (hR_pos s hs.le).le
    rw [sub_nonpos, div_le_iff₀ hden_pos]
    nlinarith [hA.le]
  have hL_le : L t ≤ Real.log (Real.log W₀) := by
    simpa [L, R] using hL_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hlog_Rt : Real.log (R t) ≤ Real.log W₀ * Real.exp (2 * A * t) := by
    calc Real.log (R t) = Real.exp (Real.log (Real.log (R t))) :=
          (Real.exp_log (zero_lt_one.trans_le (hlogR_ge_one t ht))).symm
      _ ≤ Real.exp (Real.log (Real.log W₀) + 2 * A * t) :=
          Real.exp_le_exp.mpr (by dsimp [L] at hL_le; linarith)
      _ = Real.log W₀ * Real.exp (2 * A * t) := by
          rw [Real.exp_add, Real.exp_log (zero_lt_one.trans_le hlogW₀_ge_one)]
  have hWt_le : W t ≤ Real.exp (Real.log W₀ * Real.exp (2 * A * t)) :=
    (hW_le_R t ht).trans ((Real.exp_log (hR_pos t ht)).symm.trans_le (Real.exp_le_exp.mpr hlog_Rt))
  rw [show W t = Real.exp 1 + Y t / A by simp [W, max_eq_left ht]] at hWt_le
  have hdiv_le : Y t / A ≤ Real.exp (Real.log W₀ * Real.exp (2 * A * t)) := by
    linarith [Real.exp_pos 1]
  exact ((div_le_iff₀ hA).mp hdiv_le).trans_eq (mul_comm _ A)

private lemma truncated_second_moment_le {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K x y ≤ (x + y) * Real.log (Real.exp 1 + min x y))
    (hf : IsWeakSolution K f) (hm : moment 1 (f 0) + moment 2 (f 0) < ⊤)
    (hm1_pos : 0 < moment 1 (f 0)) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    ∫ x in Ioc 0 a, x ^ 2 ∂(f t) ≤
      (moment 1 (f 0)).toReal * Real.exp
        (Real.log (Real.exp 1 + (moment 2 (f 0)).toReal / (moment 1 (f 0)).toReal) *
          Real.exp (2 * (moment 1 (f 0)).toReal * t)) := by
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hm1 : moment 1 (f 0) < ⊤ := (ENNReal.add_lt_top.mp hm).1
  have hm2 : moment 2 (f 0) < ⊤ := (ENNReal.add_lt_top.mp hm).2
  set A : ℝ := (moment 1 (f 0)).toReal
  set M₀ : ℝ := (moment 2 (f 0)).toReal
  have hA_pos : 0 < A := ENNReal.toReal_pos hm1_pos.ne' hm1.ne
  let ψ : ℝ → ℝ := (Ioc 0 a).indicator (fun x : ℝ ↦ x ^ 2)
  let U : ℝ → ℝ := (Ioc 0 a).indicator (fun x : ℝ ↦ x * Real.log (Real.exp 1 + x))
  have hψ : IsBoundedNonnegTestFun ψ := isBoundedNonnegTestFun_indicator_sq ha.le
  have hU : IsBoundedNonnegTestFun U := isBoundedNonnegTestFun_indicator measurableSet_Ioc
    (measurable_subtype_coe.mul
      (Real.measurable_log.comp (measurable_const.add measurable_subtype_coe)))
    (fun _ hx _ ↦ mul_nonneg hx.le (log_exp_one_add_pos hx.le).le)
    (a * Real.log (Real.exp 1 + a)) (mul_nonneg ha.le (log_exp_one_add_pos ha.le).le)
    (fun _ hx hxa ↦ mul_le_mul hxa.2
      (Real.log_le_log (by linarith [Real.exp_pos 1, hx]) (by linarith [hxa.2]))
      (log_exp_one_add_pos hx.le).le ha.le)
  have hψ0_fin := setLIntegral_indicator_sq_lt_top hm2 a
  have hU0_fin : ∫⁻ x in Ioi 0, ENNReal.ofReal (U x) ∂(f 0) < ⊤ := by
    calc ∫⁻ x in Ioi 0, ENNReal.ofReal (U x) ∂(f 0)
        ≤ ENNReal.ofReal (Real.log (Real.exp 1 + a)) * moment 1 (f 0) := by
          rw [moment_one_eq, ← lintegral_const_mul' (ENNReal.ofReal (Real.log (Real.exp 1 + a)))
            (fun x ↦ ENNReal.ofReal x) ENNReal.ofReal_ne_top]
          refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
          have hx' : 0 < x := hx
          rw [← ENNReal.ofReal_mul (log_exp_one_add_pos ha.le).le]
          refine ENNReal.ofReal_le_ofReal ?_
          by_cases hxa : x ∈ Ioc 0 a
          · simp only [U, indicator_of_mem hxa, mul_comm (Real.log _)]
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_log (by linarith [Real.exp_pos 1, hx']) (by linarith [hxa.2])) hx'.le
          · simp only [U, indicator_of_notMem hxa]
            exact mul_nonneg (log_exp_one_add_pos ha.le).le hx'.le
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm1
  let Y : ℝ → ℝ := fun s ↦ ∫ x in Ioi 0, ψ x ∂(f s)
  let V : ℝ → ℝ := fun s ↦ ∫ x in Ioi 0, U x ∂(f s)
  have hY_eq : ∀ s : ℝ, Y s = ∫ x in Ioc 0 a, x ^ 2 ∂(f s) :=
    fun s ↦ setIntegral_Ioi_indicator_Ioc_eq (f s) a _
  have hV_eq : ∀ s : ℝ, V s = ∫ x in Ioc 0 a, x * Real.log (Real.exp 1 + x) ∂(f s) :=
    fun s ↦ setIntegral_Ioi_indicator_Ioc_eq (f s) a _
  have hY_cont : ContinuousOn Y (Ici 0) :=
    hf.continuousOn_integral_of_moment_one_lt_top hK hm1 hψ hψ0_fin
  have hV_cont : ContinuousOn V (Ici 0) :=
    hf.continuousOn_integral_of_moment_one_lt_top hK hm1 hU hU0_fin
  have hY_nn : ∀ s ≥ 0, 0 ≤ Y s :=
    fun _ _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ hx ↦ hψ.nonneg hx
  have hV_nn : ∀ s ≥ 0, 0 ≤ V s :=
    fun _ _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ hx ↦ hU.nonneg hx
  have hY0_le : Y 0 ≤ M₀ := by
    have hm2_0 : ∫⁻ y in Ioc 0 a, ENNReal.ofReal (y ^ 2) ∂(f 0) < ⊤ :=
      hψ0_fin.trans_le' ((lintegral_mono_set Ioc_subset_Ioi_self).trans'
        (setLIntegral_mono' measurableSet_Ioc fun x hx ↦ by simp [hx]))
    have hY0_eq : Y 0 = (∫⁻ y in Ioc 0 a, ENNReal.ofReal (y ^ 2) ∂(f 0)).toReal := by
      rw [hY_eq 0, integral_eq_lintegral_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ _ ↦ sq_nonneg _)
        (integrableOn_Ioc_sq_of_lintegral_lt_top hm2_0).aestronglyMeasurable]
    rw [hY0_eq]; dsimp [M₀]
    exact ENNReal.toReal_mono hm2.ne ((lintegral_mono_set Ioc_subset_Ioi_self).trans'
      (setLIntegral_mono' measurableSet_Ioc fun x _ ↦ by rw [Real.rpow_two]))
  have hY_int_eq : ∀ r ≥ 0,
      Y r ≤ M₀ + 2 * A * ∫ s in Ioc 0 r, Y s * Real.log (Real.exp 1 + Y s / A) := by
    intro r hr
    have hweq : Y r = Y 0 + (1 / 2 : ℝ) * ∫ s in Ioc 0 r,
        ∫ x in Ioi 0, ∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s) ∂(f s) :=
      hf.integral_eq hψ hψ0_fin hr
    have hψ_int : ∀ u ≥ 0, IntegrableOn ψ (Ioi 0) (f u) :=
      fun _ hu ↦ hf.integrableOn_Ioi hψ hψ0_fin hu
    have hU_int : ∀ u ≥ 0, IntegrableOn U (Ioi 0) (f u) :=
      fun _ hu ↦ hf.integrableOn_Ioi hU hU0_fin hu
    have hcoll_le : ∫ s in Ioc 0 r,
        ∫ x in Ioi 0, ∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s) ∂(f s) ≤
        ∫ s in Ioc 0 r, 4 * Y s * V s := by
      refine setIntegral_le_of_nonneg_right measurableSet_Ioc
        (((continuousOn_const.mul hY_cont).mul hV_cont).mono Icc_subset_Ici_self
          |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (fun s hs ↦ mul_nonneg (mul_nonneg (by norm_num) (hY_nn s hs.1.le)) (hV_nn s hs.1.le))
        fun s hs ↦ ?_
      have hs0 : 0 ≤ s := hs.1.le
      have houter_eq : ∫ x in Ioi 0, (2 * (ψ x * V s + U x * Y s)) ∂(f s) = 4 * Y s * V s := by
        rw [integral_const_mul,
          integral_add ((hψ_int s hs0).mul_const (V s)) ((hU_int s hs0).mul_const (Y s)),
          integral_mul_const, integral_mul_const]; dsimp [Y, V]; ring
      rw [← houter_eq]
      refine setIntegral_le_of_nonneg_right measurableSet_Ioi
        ((((hψ_int s hs0).mul_const (V s)).add ((hU_int s hs0).mul_const (Y s))).const_mul 2)
        (fun x hx ↦ mul_nonneg zero_le_two (add_nonneg (mul_nonneg (hψ.nonneg hx) (hV_nn s hs0))
          (mul_nonneg (hU.nonneg hx) (hY_nn s hs0)))) fun x hx ↦ ?_
      have hinner_eq : ∫ y in Ioi 0, (2 * (ψ x * U y + U x * ψ y)) ∂(f s) =
          2 * (ψ x * V s + U x * Y s) := by
        rw [integral_const_mul,
          integral_add ((hU_int s hs0).const_mul (ψ x)) ((hψ_int s hs0).const_mul (U x)),
          integral_const_mul, integral_const_mul]
      rw [← hinner_eq]
      exact setIntegral_le_of_nonneg_right measurableSet_Ioi
        ((((hU_int s hs0).const_mul (ψ x)).add ((hψ_int s hs0).const_mul (U x))).const_mul 2)
        (fun y hy ↦ mul_nonneg zero_le_two (add_nonneg (mul_nonneg (hψ.nonneg hx) (hU.nonneg hy))
          (mul_nonneg (hU.nonneg hx) (hψ.nonneg hy))))
        fun y hy ↦ testDiff_indicator_sq_mul_kernel_le hK hK_le hx hy
    have hV_le_log : ∀ u ≥ 0, V u ≤ A * Real.log (Real.exp 1 + Y u / A) := fun u hu0 ↦ by
      have hmu2_a : ∫⁻ y in Ioc 0 a, ENNReal.ofReal (y ^ 2) ∂(f u) < ⊤ :=
        (hf.lintegral_lt_top hψ hψ0_fin hu0).trans_le'
          ((lintegral_mono_set Ioc_subset_Ioi_self).trans'
            (setLIntegral_mono' measurableSet_Ioc fun x hx ↦ by dsimp [ψ]; simp [hx]))
      rw [hV_eq u, hY_eq u]
      exact integral_mul_log_exp_one_add_le_aux ((hf.moment_one_le hK hu0).trans_lt hm1) hmu2_a
        hA_pos (ENNReal.toReal_mono hm1.ne (hf.moment_one_le hK hu0))
    have hint2_le : ∫ s in Ioc 0 r, 4 * Y s * V s ≤
        4 * A * ∫ s in Ioc 0 r, Y s * Real.log (Real.exp 1 + Y s / A) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        (((continuousOn_const.mul hY_cont).mul hV_cont).mono Icc_subset_Ici_self
          |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ContinuousOn.integrableOn_Icc (continuousOn_const.mul
          ((hY_cont.mono Icc_subset_Ici_self).mul
            (ContinuousOn.log
              (continuousOn_const.add ((hY_cont.mono Icc_subset_Ici_self).div_const A))
              fun u hu ↦ by
                have : 0 ≤ Y u / A := div_nonneg (hY_nn u hu.1) hA_pos.le
                simp only [Pi.add_apply]; linarith [Real.exp_pos 1]))) |>.mono_set
          Ioc_subset_Icc_self) measurableSet_Ioc fun u hu ↦ ?_
      calc 4 * Y u * V u ≤ 4 * Y u * (A * Real.log (Real.exp 1 + Y u / A)) :=
            mul_le_mul_of_nonneg_left (hV_le_log u hu.1.le)
              (mul_nonneg (by norm_num) (hY_nn u hu.1.le))
        _ = 4 * A * (Y u * Real.log (Real.exp 1 + Y u / A)) := by ring
    have hI_nn : 0 ≤ A * ∫ s in Ioc 0 r, Y s * Real.log (Real.exp 1 + Y s / A) :=
      mul_nonneg hA_pos.le (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
        mul_nonneg (hY_nn s hs.1.le)
          (log_exp_one_add_pos (div_nonneg (hY_nn s hs.1.le) hA_pos.le)).le)
    linarith [hweq, hY0_le, hcoll_le, hint2_le, hI_nn]
  rw [← hY_eq t]
  exact gronwall_log_log_bound hA_pos ENNReal.toReal_nonneg hY_cont hY_nn hY_int_eq ht

/-- **Step 2 of Proposition `log2` (i)**: Under $K(x, y) \le (x + y) \log(e + x \wedge y)$,
$M_1(f_0) \in (0, \infty)$, and $M_2(f_0) < \infty$, the second moment satisfies the uniform
double-exponential bound
$$M_2(f_t) \le \mathrm{ofReal}\Bigl(M_1(f_0)
  \exp\bigl(\log(e + M_2(f_0)/M_1(f_0)) e^{2 M_1(f_0) t}\bigr)\Bigr)$$
for every $t \ge 0$. -/
theorem moment_two_le_of_le_add_mul_log {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K x y ≤ (x + y) * Real.log (Real.exp 1 + min x y))
    (hf : IsWeakSolution K f) (hm : moment 1 (f 0) + moment 2 (f 0) < ⊤)
    (hm1_pos : 0 < moment 1 (f 0)) {t : ℝ} (ht : 0 ≤ t) :
    moment 2 (f t) ≤ ENNReal.ofReal ((moment 1 (f 0)).toReal * Real.exp
      (Real.log (Real.exp 1 + (moment 2 (f 0)).toReal / (moment 1 (f 0)).toReal) *
        Real.exp (2 * (moment 1 (f 0)).toReal * t))) := by
  let fn : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal ((Ioc 0 ((n : ℝ) + 1)).indicator (fun y : ℝ ↦ y ^ 2) x)
  have hfn_mono : Monotone fn := fun _ _ hij x ↦ ENNReal.ofReal_le_ofReal
    (indicator_le_indicator_of_subset
      (Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hij 1)) (fun _ ↦ sq_nonneg _) x)
  have hfn_sup : ∀ x ∈ Ioi (0 : ℝ), (⨆ n : ℕ, fn n x) = ENNReal.ofReal (x ^ (2 : ℝ)) := by
    intro x hx; rw [Real.rpow_two]
    refine le_antisymm (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal
      (indicator_le_self' (fun _ _ ↦ sq_nonneg _) x)) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact le_trans (by simp [fn, (⟨hx, by linarith⟩ : x ∈ Ioc 0 ((n : ℝ) + 1))])
      (le_iSup (fun m : ℕ ↦ fn m x) n)
  have hfn_meas : ∀ n : ℕ, Measurable (fn n) :=
    fun _ ↦ ((measurable_id.pow_const 2).indicator measurableSet_Ioc).ennreal_ofReal
  rw [moment_apply,
    show ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (2 : ℝ)) ∂(f t) =
        ⨆ n : ℕ, ∫⁻ x in Ioi 0, fn n x ∂(f t) by
      rw [← lintegral_iSup hfn_meas hfn_mono]
      exact setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ (hfn_sup x hx).symm]
  refine iSup_le fun n ↦ ?_
  have han : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let ψ : ℝ → ℝ := (Ioc 0 ((n : ℝ) + 1)).indicator (fun y : ℝ ↦ y ^ 2)
  have hψ := isBoundedNonnegTestFun_indicator_sq han.le
  have hψ0 := setLIntegral_indicator_sq_lt_top (ENNReal.add_lt_top.mp hm).2 ((n : ℝ) + 1)
  have hfn_eq : ∫⁻ x in Ioi 0, fn n x ∂(f t) =
      ENNReal.ofReal (∫ x in Ioc 0 ((n : ℝ) + 1), x ^ 2 ∂(f t)) := by
    rw [← setIntegral_Ioi_indicator_Ioc_eq, integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦ hψ.nonneg hx)
      (hf.integrableOn_Ioi hψ hψ0 ht).aestronglyMeasurable,
      ENNReal.ofReal_toReal (hf.lintegral_lt_top hψ hψ0 ht).ne]
  rw [hfn_eq]
  exact ENNReal.ofReal_le_ofReal (truncated_second_moment_le hK hK_le hf hm hm1_pos han ht)

/-- **Proposition `log2` (i)** (`arXiv:2501.03867v1`, lines 512–514): If
$K(x, y) \le (x + y) \log(e + x \wedge y)$ for all $x, y > 0$, then every weak solution
$(f_t)_{t \ge 0}$ with $M_1(f_0) + M_2(f_0) < \infty$ is non-gelling (`¬ IsGelling f`). -/
theorem not_isGelling_of_le_add_mul_log {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K)
    (hK_le : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → K x y ≤ (x + y) * Real.log (Real.exp 1 + min x y))
    (hf : IsWeakSolution K f) (hm : moment 1 (f 0) + moment 2 (f 0) < ⊤) :
    ¬ IsGelling f := by
  have hm1 : moment 1 (f 0) < ⊤ := (ENNReal.add_lt_top.mp hm).1
  rcases eq_or_lt_of_le (zero_le (a := moment 1 (f 0))) with hm1_zero | hm1_pos
  · exact (hf.not_isGelling_iff hK).mpr fun t ht ↦
      le_antisymm (hf.moment_one_le hK ht) (hm1_zero ▸ zero_le (a := moment 1 (f t)))
  · refine hf.not_isGelling_of_forall_lintegral_min_mul_lt_top hK hm1 fun t ht ↦ ?_
    let B : ℝ := (moment 1 (f 0)).toReal * Real.exp
      (Real.log (Real.exp 1 + (moment 2 (f 0)).toReal / (moment 1 (f 0)).toReal) *
        Real.exp (2 * (moment 1 (f 0)).toReal * t))
    have hker_pt : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y →
        ENNReal.ofReal (min x y * K x y) ≤
          ENNReal.ofReal 2 * (ENNReal.ofReal (x ^ (2 : ℝ)) + ENNReal.ofReal x) *
            ENNReal.ofReal y := by
      intro x y hx hy
      have hmin_add : min x y * (x + y) ≤ 2 * x * y := by
        nlinarith [mul_le_mul_of_nonneg_right (min_le_right x y) hx.le,
          mul_le_mul_of_nonneg_right (min_le_left x y) hy.le]
      have hmin_le : min x y * K x y ≤ 2 * (x ^ (2 : ℝ) + x) * y := by
        rw [Real.rpow_two]
        calc min x y * K x y ≤ (min x y * (x + y)) * Real.log (Real.exp 1 + min x y) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hK_le hx hy) (le_min hx.le hy.le)
          _ ≤ (2 * x * y) * (1 + min x y) :=
              mul_le_mul hmin_add (log_exp_one_add_le_one_add (le_min hx.le hy.le))
                (log_exp_one_add_pos (le_min hx.le hy.le)).le (by positivity)
          _ ≤ (2 * x * y) * (1 + x) := by gcongr; exact min_le_left x y
          _ = 2 * (x ^ 2 + x) * y := by ring
      calc ENNReal.ofReal (min x y * K x y)
          ≤ ENNReal.ofReal (2 * (x ^ (2 : ℝ) + x) * y) := ENNReal.ofReal_le_ofReal hmin_le
        _ = ENNReal.ofReal 2 * (ENNReal.ofReal (x ^ (2 : ℝ)) + ENNReal.ofReal x) *
              ENNReal.ofReal y := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
              ENNReal.ofReal_add (Real.rpow_nonneg hx.le 2) hx.le]
    have hslice_s : ∀ s ∈ Ioc (0 : ℝ) t,
        ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (min x y * K x y) ∂(f s) ∂(f s) ≤
          ENNReal.ofReal 2 * (ENNReal.ofReal B + moment 1 (f 0)) * moment 1 (f 0) := by
      intro s hs
      have hm2_s : moment 2 (f s) ≤ ENNReal.ofReal B :=
        (moment_two_le_of_le_add_mul_log hK hK_le hf hm hm1_pos hs.1.le).trans
          (ENNReal.ofReal_le_ofReal (by
            dsimp [B]; gcongr
            · exact zero_le_one.trans
                (one_le_log_exp_one_add (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
            · exact hs.2))
      have hm1_s : moment 1 (f s) ≤ moment 1 (f 0) := hf.moment_one_le hK hs.1.le
      calc ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (min x y * K x y) ∂(f s) ∂(f s)
          ≤ ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
              ENNReal.ofReal 2 * (ENNReal.ofReal (x ^ (2 : ℝ)) + ENNReal.ofReal x) *
                ENNReal.ofReal y ∂(f s) ∂(f s) :=
            setLIntegral_mono' measurableSet_Ioi fun x hx ↦
              setLIntegral_mono' measurableSet_Ioi fun y hy ↦ hker_pt hx hy
        _ = ENNReal.ofReal 2 * (moment 2 (f s) + moment 1 (f s)) * moment 1 (f s) := by
            have hinner : ∀ x : ℝ,
                ∫⁻ y in Ioi 0,
                  ENNReal.ofReal 2 * (ENNReal.ofReal (x ^ (2 : ℝ)) + ENNReal.ofReal x) *
                    ENNReal.ofReal y ∂(f s) =
                ENNReal.ofReal 2 * (ENNReal.ofReal (x ^ (2 : ℝ)) + ENNReal.ofReal x) *
                  moment 1 (f s) :=
              fun x ↦ by
                rw [lintegral_const_mul'
                  (ENNReal.ofReal 2 * (ENNReal.ofReal (x ^ (2 : ℝ)) + ENNReal.ofReal x))
                  (fun y ↦ ENNReal.ofReal y)
                  (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)),
                  ← moment_one_eq]
            simp_rw [hinner]
            have hmeas2 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ (2 : ℝ))) :=
              (ENNReal.continuous_ofReal.comp
                (continuous_id.rpow_const (fun _ ↦ Or.inr zero_le_two))).measurable
            rw [lintegral_mul_const' _ _ (hm1_s.trans_lt hm1).ne,
              lintegral_const_mul' (ENNReal.ofReal 2) _ ENNReal.ofReal_ne_top,
              lintegral_add_left hmeas2 (fun x ↦ ENNReal.ofReal x),
              moment_apply 2 (f s), ← moment_one_eq]
        _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal B + moment 1 (f 0)) * moment 1 (f 0) := by gcongr
    calc ∫⁻ s in Ioc 0 t, ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
          ENNReal.ofReal (min x y * K x y) ∂(f s) ∂(f s)
        ≤ ∫⁻ _ in Ioc 0 t,
            ENNReal.ofReal 2 * (ENNReal.ofReal B + moment 1 (f 0)) * moment 1 (f 0) :=
          setLIntegral_mono' measurableSet_Ioc hslice_s
      _ = ENNReal.ofReal 2 * (ENNReal.ofReal B + moment 1 (f 0)) * moment 1 (f 0) *
            ENNReal.ofReal t := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hm1⟩)) hm1) ENNReal.ofReal_lt_top

end SubcriticalNonGelation

end Papers.arxiv_2501_03867
