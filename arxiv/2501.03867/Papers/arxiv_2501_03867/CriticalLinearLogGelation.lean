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

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Supercritical Logarithmic Gelation for Linear-Type Coagulation Kernels

This module formalizes Proposition `log2` (`\label{log2}`) (ii) of Nicolas Fournier,
*On gelation for the Smoluchowski equation* (`arXiv:2501.03867v1`), establishing finite-time
gelation for coagulation kernels satisfying
$$K(x, y) \ge (x + y) \log^\alpha(e + x \wedge y) \quad (x, y > 0)$$
with $\alpha > 1$: if $M_1(f_0) \in (0, \infty)$ and
$\int_{(0, 1)} x |\log x| \, f_0(dx) < \infty$, then
$$\int_0^t [M_1(f_s)]^2 \, ds \le C(\alpha, f_0)$$
for every $t \ge 0$, yielding the explicit upper bound
$$T_{\mathrm{gel}}(f) \le \mathrm{ofReal}\Bigl(\frac{C(\alpha, f_0)}{[M_1(f_0)]^2}\Bigr)$$
and `IsGelling f`.

## Main declarations

* `Papers.«arxiv-2501.03867».criticalLogKappa`: explicit constant
  $\kappa(\alpha) = 2 + \frac{2(1 + 2e)}{\alpha - 1}$ in the tail test-function bound.
* `Papers.«arxiv-2501.03867».criticalLogMassBound`: explicit initial-data constant
  $C(\alpha, \mu) = 2 \kappa(\alpha) \bigl(M_1(\mu) + \int_{(0, 1)} x |\log x| \, \mu(dx)\bigr)$.
* `Papers.«arxiv-2501.03867».lintegral_sq_moment_one_le_of_add_mul_rpow_log_le`: uniform bound
  $\int_{(0, t]} [M_1(f_s)]^2 \, ds \le \mathrm{ofReal}(C(\alpha, f_0))$ for all $t \ge 0$.
* `Papers.«arxiv-2501.03867».gelationTime_le_of_add_mul_rpow_log_le` and
  `Papers.«arxiv-2501.03867».isGelling_of_add_mul_rpow_log_le`: Proposition `log2` (ii), explicit
  upper bound on $T_{\mathrm{gel}}(f)$ and occurrence of gelation (`IsGelling f`).

## Source correspondence

* `main.tex` (`arXiv:2501.03867v1`):
  * Proposition `\label{log2}` (ii) (lines 516–519, 572–610): `criticalLogKappa`,
    `criticalLogMassBound`, `lintegral_sq_moment_one_le_of_add_mul_rpow_log_le`,
    `gelationTime_le_of_add_mul_rpow_log_le`, `isGelling_of_add_mul_rpow_log_le`.
-/

@[expose] public section

namespace Papers.arxiv_2501_03867

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Section 1: Tail Test-Function Helpers -/

section TailHelpers

private lemma one_le_log_exp_one_add' {u : ℝ} (hu : 0 ≤ u) : 1 ≤ Real.log (Real.exp 1 + u) :=
  (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hu))

private lemma log_exp_one_add_pos' {u : ℝ} (hu : 0 ≤ u) : 0 < Real.log (Real.exp 1 + u) :=
  lt_of_lt_of_le zero_lt_one (one_le_log_exp_one_add' hu)

private lemma setIntegral_Ioi_indicator_Ioc_eq' (μ : Measure ℝ) (a : ℝ) (g : ℝ → ℝ) :
    ∫ x in Ioi 0, (Ioc 0 a).indicator g x ∂μ = ∫ x in Ioc 0 a, g x ∂μ := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc,
    Set.indicator_indicator, inter_eq_right.mpr Ioc_subset_Ioi_self]

private lemma integrableOn_Ioc_id_of_moment_one_lt_top' {μ : Measure ℝ} (hm : moment 1 μ < ⊤)
    (a : ℝ) : IntegrableOn (fun y : ℝ ↦ y) (Ioc 0 a) μ := by
  refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ y in Ioc 0 a, ‖y‖ₑ ∂μ ≤ ∫⁻ y in Ioi 0, ENNReal.ofReal y ∂μ :=
        (lintegral_mono_set Ioc_subset_Ioi_self).trans'
          (setLIntegral_mono' measurableSet_Ioc fun _ hy ↦ (Real.eNorm_eq_ofReal hy.1.le).le)
    _ = moment 1 μ := (moment_one_eq μ).symm
    _ < ⊤ := hm

private lemma isBoundedNonnegTestFun_indicator_id' {a : ℝ} (ha : 0 ≤ a) :
    IsBoundedNonnegTestFun ((Ioc 0 a).indicator id) :=
  isBoundedNonnegTestFun_indicator measurableSet_Ioc measurable_subtype_coe
    (fun _ hx _ ↦ hx.le) a ha (fun _ _ hxa ↦ hxa.2)

private lemma setLIntegral_indicator_id_lt_top' {μ : Measure ℝ} (hm : moment 1 μ < ⊤) (a : ℝ) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal ((Ioc 0 a).indicator id x) ∂μ < ⊤ :=
  (setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ENNReal.ofReal_le_ofReal
    (indicator_le_self' (fun _ _ ↦ hx.le) x)).trans_lt (moment_one_eq _ ▸ hm)

private lemma continuousOn_setIntegral_Ioc_id' {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K) (hf : IsWeakSolution K f)
    (hm1 : moment 1 (f 0) < ⊤) {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (fun s ↦ ∫ x in Ioc 0 a, x ∂(f s)) (Ici 0) :=
  (hf.continuousOn_integral_of_moment_one_lt_top hK hm1
    (isBoundedNonnegTestFun_indicator_id' ha) (setLIntegral_indicator_id_lt_top' hm1 a)).congr
    fun s _ ↦ (setIntegral_Ioi_indicator_Ioc_eq' (f s) a id).symm

end TailHelpers

/-! ### Section 2: Proposition `log2` (ii) — Supercritical Gelation ($\alpha > 1$) -/

section SupercriticalGelation

/-- Explicit $\alpha$-dependent constant $\kappa(\alpha) = 2 + \frac{2(1 + 2e)}{\alpha - 1}$ in
the tail test-function bound of Proposition `log2` (ii). -/
noncomputable def criticalLogKappa (α : ℝ) : ℝ := 2 + 2 * (1 + 2 * Real.exp 1) / (α - 1)

/-- Explicit initial-data constant
$C(\alpha, \mu) = 2 \kappa(\alpha) \bigl(M_1(\mu) + \int_{(0, 1)} x |\log x| \, \mu(dx)\bigr)$
bounding $\int_0^t [M_1(f_s)]^2 \, ds$ in Proposition `log2` (ii). -/
noncomputable def criticalLogMassBound (α : ℝ) (μ : Measure ℝ) : ℝ :=
  2 * criticalLogKappa α *
    ((moment 1 μ).toReal + (∫⁻ x in Ioo 0 1, ENNReal.ofReal (x * |Real.log x|) ∂μ).toReal)

private noncomputable def criticalLogIntegrand (α u : ℝ) : ℝ :=
  ((u / 2) * (Real.log (Real.exp 1 + u / 2)) ^ α)⁻¹

private noncomputable def criticalLogTail (α x : ℝ) : ℝ := ∫ u in Ioi x, criticalLogIntegrand α u

private noncomputable def criticalLogTestFun (α a : ℝ) : ℝ → ℝ :=
  (Ioc 0 a).indicator fun x ↦ x * criticalLogTail α x

private lemma criticalLogKappa_pos {α : ℝ} (hα : 1 < α) : 0 < criticalLogKappa α := by
  dsimp [criticalLogKappa]
  have h1 := div_pos (show 0 < 2 * (1 + 2 * Real.exp 1) by positivity) (sub_pos.mpr hα)
  linarith

private lemma criticalLogIntegrand_pos {α u : ℝ} (hu : 0 < u) : 0 < criticalLogIntegrand α u := by
  dsimp [criticalLogIntegrand]
  have := log_exp_one_add_pos' (show 0 ≤ u / 2 by positivity); positivity

private lemma criticalLogIntegrand_le_shifted {α x u : ℝ} (_hα : 1 < α) (hx : 0 < x) (hxu : x ≤ u) :
    criticalLogIntegrand α u ≤ (1 + 2 * Real.exp 1 / x) *
      ((Real.exp 1 + u / 2) * (Real.log (Real.exp 1 + u / 2)) ^ α)⁻¹ := by
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hu : 0 < u := hx.trans_le hxu
  have hlog : 0 < Real.log (Real.exp 1 + u / 2) := log_exp_one_add_pos' (by positivity)
  have hnum : Real.exp 1 + u / 2 ≤ (1 + 2 * Real.exp 1 / x) * (u / 2) := by
    have he : Real.exp 1 ≤ (2 * Real.exp 1 / x) * (u / 2) :=
      (show Real.exp 1 = (2 * Real.exp 1 / x) * (x / 2) by field_simp [hx.ne']).trans_le
        (by gcongr)
    linarith
  have hden : (Real.exp 1 + u / 2) * (Real.log (Real.exp 1 + u / 2)) ^ α ≤
      (1 + 2 * Real.exp 1 / x) * ((u / 2) * (Real.log (Real.exp 1 + u / 2)) ^ α) := by
    have h1 := mul_le_mul_of_nonneg_right hnum (Real.rpow_nonneg hlog.le α)
    linarith [show ((1 + 2 * Real.exp 1 / x) * (u / 2)) * (Real.log (Real.exp 1 + u / 2)) ^ α =
      (1 + 2 * Real.exp 1 / x) * ((u / 2) * (Real.log (Real.exp 1 + u / 2)) ^ α) by ring]
  have hinv := inv_anti₀ (by positivity) hden
  rw [mul_inv] at hinv
  have hκ : 0 < 1 + 2 * Real.exp 1 / x := by positivity
  calc criticalLogIntegrand α u
      = ((u / 2) * (Real.log (Real.exp 1 + u / 2)) ^ α)⁻¹ := rfl
    _ = (1 + 2 * Real.exp 1 / x) *
          ((1 + 2 * Real.exp 1 / x)⁻¹ * ((u / 2) * (Real.log (Real.exp 1 + u / 2)) ^ α)⁻¹) := by
        rw [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
    _ ≤ (1 + 2 * Real.exp 1 / x) *
          ((Real.exp 1 + u / 2) * (Real.log (Real.exp 1 + u / 2)) ^ α)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hκ.le

private lemma integrableOn_shifted_log_rpow {α x : ℝ} (hα : 1 < α) (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ ((Real.exp 1 + u / 2) * (Real.log (Real.exp 1 + u / 2)) ^ α)⁻¹)
      (Ioi x) volume ∧
    ∫ u in Ioi x, ((Real.exp 1 + u / 2) * (Real.log (Real.exp 1 + u / 2)) ^ α)⁻¹ =
      (2 / (α - 1)) * (Real.log (Real.exp 1 + x / 2)) ^ (1 - α) := by
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  let h : ℝ → ℝ := fun u ↦ ((Real.exp 1 + u / 2) * (Real.log (Real.exp 1 + u / 2)) ^ α)⁻¹
  let F : ℝ → ℝ := fun u ↦ -(2 / (α - 1)) * (Real.log (Real.exp 1 + u / 2)) ^ (1 - α)
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα.ne'
  have hderiv : ∀ u ≥ x, HasDerivAt F (h u) u := fun u hu ↦ by
    have : 0 < u := hx.trans_le hu
    have harg_pos : 0 < Real.exp 1 + u / 2 := by linarith [Real.exp_pos 1]
    have hlog_pos : 0 < Real.log (Real.exp 1 + u / 2) := log_exp_one_add_pos' (by positivity)
    have h4 := (((((hasDerivAt_id u).div_const 2).const_add (Real.exp 1)).log
      harg_pos.ne').rpow_const (p := 1 - α) (Or.inl hlog_pos.ne')).const_mul (-(2 / (α - 1)))
    have hval : -(2 / (α - 1) *
        (2⁻¹ / (Real.exp 1 + u / 2) * (1 - α) * (Real.log (Real.exp 1 + u / 2)) ^ (-α))) = h u := by
      rw [Real.rpow_neg hlog_pos.le]; dsimp [h]
      have hd1 : Real.exp 1 + u / 2 ≠ 0 := harg_pos.ne'
      have hd2 : (Real.log (Real.exp 1 + u / 2)) ^ α ≠ 0 := (Real.rpow_pos_of_pos hlog_pos α).ne'
      field_simp [hα1, hd1, hd2]; ring
    simpa [F, hval] using h4
  have hcont : ContinuousOn h (Ici x) := ContinuousOn.inv₀
    ((continuousOn_const.add (continuousOn_id.div_const 2)).mul
      (ContinuousOn.rpow_const (ContinuousOn.log
        (continuousOn_const.add (continuousOn_id.div_const 2))
        fun _ hu ↦ by have : (0 : ℝ) < _ := hx.trans_le hu; linarith [Real.exp_pos 1])
        fun _ hu ↦
          Or.inl (log_exp_one_add_pos' (by have : (0 : ℝ) < _ := hx.trans_le hu; positivity)).ne'))
    fun x' hu ↦ by
      have : 0 < x' := hx.trans_le hu
      have := log_exp_one_add_pos' (show 0 ≤ x' / 2 by positivity)
      positivity
  have hF_lim : Tendsto (fun n : ℕ ↦ F (x + (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp 1 + (x + (n : ℝ)) / 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop _
        ((tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop).atTop_div_const
          zero_lt_two)
    have h3 : Tendsto (fun n : ℕ ↦ (Real.log (Real.exp 1 + (x + (n : ℝ)) / 2)) ^ (1 - α))
        atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp (Real.tendsto_log_atTop.comp h1)).congr
        fun n ↦ by simp [neg_sub]
    simpa [F] using h3.const_mul (-(2 / (α - 1)))
  have hint_lim : Tendsto (fun n : ℕ ↦ ∫ u in x..(x + (n : ℝ)), h u) atTop (𝓝 (-F x)) := by
    have heq : (fun n : ℕ ↦ ∫ u in x..(x + (n : ℝ)), h u) = fun n : ℕ ↦ F (x + (n : ℝ)) - F x := by
      ext n; have hle : x ≤ x + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ hderiv u (by rw [Set.uIcc_of_le hle] at hu; exact hu.1))
        ((hcont.mono (by rw [Set.uIcc_of_le hle]; exact Icc_subset_Ici_self)).intervalIntegrable)
    rw [heq]; simpa using hF_lim.sub_const (F x)
  have hnorm_lim : Tendsto (fun n : ℕ ↦ ∫ u in x..(x + (n : ℝ)), ‖h u‖) atTop (𝓝 (-F x)) :=
    hint_lim.congr fun n ↦ by
      have hle : x ≤ x + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have : 0 < u := hx.trans hu.1; have := log_exp_one_add_pos' (show 0 ≤ u / 2 by positivity)
      rw [Real.norm_of_nonneg (by dsimp [h]; positivity)]
  have hint_Ioi : IntegrableOn h (Ioi x) volume :=
    MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_tendsto (-F x) x
      (fun _ ↦ (hcont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop) hnorm_lim
  have hval_Ioi : ∫ u in Ioi x, h u =
      (2 / (α - 1)) * (Real.log (Real.exp 1 + x / 2)) ^ (1 - α) := by
    have heq := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi x hint_Ioi
      (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop)) hint_lim
    dsimp [F] at heq; linarith
  exact ⟨hint_Ioi, hval_Ioi⟩

private lemma integrableOn_criticalLogIntegrand {α x : ℝ} (hα : 1 < α) (hx : 0 < x) :
    IntegrableOn (criticalLogIntegrand α) (Ioi x) volume := by
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  refine ((integrableOn_shifted_log_rpow hα hx).1.const_mul (1 + 2 * Real.exp 1 / x)).mono'
    (ContinuousOn.aestronglyMeasurable (ContinuousOn.inv₀
      ((continuousOn_id.div_const 2).mul (ContinuousOn.rpow_const (ContinuousOn.log
        (continuousOn_const.add (continuousOn_id.div_const 2))
        fun _ hu ↦ by have : (0 : ℝ) < _ := hx.trans hu; linarith [Real.exp_pos 1])
        fun _ hu ↦
          Or.inl (log_exp_one_add_pos' (by have : (0 : ℝ) < _ := hx.trans hu; positivity)).ne'))
      fun x' hu ↦ by
        have : 0 < x' := hx.trans hu
        have := log_exp_one_add_pos' (show 0 ≤ x' / 2 by positivity)
        positivity)
      measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
  rw [Real.norm_of_nonneg (criticalLogIntegrand_pos (hx.trans hu)).le]
  exact criticalLogIntegrand_le_shifted hα hx hu.le

private lemma criticalLogTail_nonneg {α x : ℝ} (hx : 0 < x) : 0 ≤ criticalLogTail α x :=
  setIntegral_nonneg measurableSet_Ioi fun _ hu ↦ (criticalLogIntegrand_pos (hx.trans hu)).le

private lemma criticalLogTail_le_of_one_le {α x : ℝ} (hα : 1 < α) (hx : 1 ≤ x) :
    criticalLogTail α x ≤ criticalLogKappa α := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  obtain ⟨hh_int, hh_val⟩ := integrableOn_shifted_log_rpow hα hx_pos
  have hle1 : criticalLogTail α x ≤ (1 + 2 * Real.exp 1 / x) *
      ((2 / (α - 1)) * (Real.log (Real.exp 1 + x / 2)) ^ (1 - α)) := by
    rw [← hh_val, ← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_criticalLogIntegrand hα hx_pos)
      (hh_int.const_mul _) measurableSet_Ioi fun _ hu ↦
      criticalLogIntegrand_le_shifted hα hx_pos hu.le
  have hrpow_le : (Real.log (Real.exp 1 + x / 2)) ^ (1 - α) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_log_exp_one_add' (by positivity)) (by linarith)
  have hdiv_le : 1 + 2 * Real.exp 1 / x ≤ 1 + 2 * Real.exp 1 := by
    gcongr; exact div_le_self (by positivity) hx
  have hα_pos : 0 < 2 / (α - 1) := div_pos zero_lt_two (sub_pos.mpr hα)
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 + x / 2) := (log_exp_one_add_pos' (by positivity)).le
  calc criticalLogTail α x
      ≤ (1 + 2 * Real.exp 1 / x) *
          ((2 / (α - 1)) * (Real.log (Real.exp 1 + x / 2)) ^ (1 - α)) := hle1
    _ ≤ (1 + 2 * Real.exp 1) * ((2 / (α - 1)) * 1) := by gcongr
    _ ≤ criticalLogKappa α := by
        dsimp [criticalLogKappa]
        linarith [show (1 + 2 * Real.exp 1) * (2 / (α - 1) * 1) =
          2 * (1 + 2 * Real.exp 1) / (α - 1) by ring]

private lemma criticalLogTail_le_of_lt_one {α x : ℝ} (hα : 1 < α) (hx0 : 0 < x) (hx1 : x < 1) :
    criticalLogTail α x ≤ criticalLogKappa α * (1 + |Real.log x|) := by
  have hsplit : criticalLogTail α x =
      (∫ u in Ioc x 1, criticalLogIntegrand α u) + criticalLogTail α 1 := by
    dsimp [criticalLogTail]
    rw [(Ioc_union_Ioi_eq_Ioi hx1.le).symm,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((integrableOn_criticalLogIntegrand hα hx0).mono_set Ioc_subset_Ioi_self)
        ((integrableOn_criticalLogIntegrand hα hx0).mono_set (Ioi_subset_Ioi hx1.le))]
  have hIoc_le : ∫ u in Ioc x 1, criticalLogIntegrand α u ≤ 2 * |Real.log x| := by
    have hlog_eq : 2 * |Real.log x| = ∫ u in x..(1 : ℝ), 2 * u⁻¹ := by
      symm
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx0 zero_lt_one, one_div,
        Real.log_inv, abs_of_neg (Real.log_neg hx0 hx1)]
    rw [hlog_eq, intervalIntegral.integral_of_le hx1.le]
    refine setIntegral_mono_on
      ((integrableOn_criticalLogIntegrand hα hx0).mono_set Ioc_subset_Ioi_self)
      (((continuousOn_inv₀.mono fun u (hu : u ∈ Icc x 1) ↦ ne_of_gt (hx0.trans_le hu.1)).const_mul
        2).integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun u hu ↦ ?_
    have hu_pos : 0 < u := hx0.trans hu.1
    have hrpow_ge : 1 ≤ (Real.log (Real.exp 1 + u / 2)) ^ α :=
      Real.one_le_rpow (one_le_log_exp_one_add' (by positivity)) (zero_le_one.trans hα.le)
    dsimp [criticalLogIntegrand]
    have hmul_le : u / 2 ≤ (u / 2) * (Real.log (Real.exp 1 + u / 2)) ^ α :=
      le_mul_of_one_le_right (by positivity) hrpow_ge
    calc ((u / 2) * (Real.log (Real.exp 1 + u / 2)) ^ α)⁻¹
        ≤ (u / 2)⁻¹ := inv_anti₀ (by positivity) hmul_le
      _ = 2 * u⁻¹ := by field_simp [hu_pos.ne']
  have htail1 := criticalLogTail_le_of_one_le hα le_rfl
  have hκ_ge2 : 2 ≤ criticalLogKappa α := by
    dsimp [criticalLogKappa]
    have h1 := div_pos (show 0 < 2 * (1 + 2 * Real.exp 1) by positivity) (sub_pos.mpr hα)
    linarith
  rw [hsplit]; nlinarith [abs_nonneg (Real.log x)]

private lemma criticalLogTestFun_le {α a x : ℝ} (hα : 1 < α) (hx : 0 < x) :
    criticalLogTestFun α a x ≤
      criticalLogKappa α * (x + (Ioo (0 : ℝ) 1).indicator (fun u ↦ u * |Real.log u|) x) := by
  have hκ_pos := criticalLogKappa_pos hα
  by_cases hxa : x ∈ Ioc 0 a
  · simp only [criticalLogTestFun, indicator_of_mem hxa]
    rcases lt_or_ge x 1 with hx1 | hx1
    · rw [indicator_of_mem (⟨hx, hx1⟩ : x ∈ Ioo 0 1)]
      calc x * criticalLogTail α x ≤ x * (criticalLogKappa α * (1 + |Real.log x|)) :=
            mul_le_mul_of_nonneg_left (criticalLogTail_le_of_lt_one hα hx hx1) hx.le
        _ = criticalLogKappa α * (x + x * |Real.log x|) := by ring
    · rw [indicator_of_notMem (fun h : x ∈ Ioo 0 1 ↦ not_lt_of_ge hx1 h.2), add_zero]
      calc x * criticalLogTail α x ≤ x * criticalLogKappa α :=
            mul_le_mul_of_nonneg_left (criticalLogTail_le_of_one_le hα hx1) hx.le
        _ = criticalLogKappa α * x := mul_comm _ _
  · simp only [criticalLogTestFun, indicator_of_notMem hxa]
    have := indicator_nonneg (s := Ioo 0 1) (f := fun u : ℝ ↦ u * |Real.log u|)
      (fun _ (hu : _ ∈ Ioo (0 : ℝ) 1) ↦ mul_nonneg hu.1.le (abs_nonneg _)) x; positivity

private lemma isBoundedNonnegTestFun_criticalLogTestFun {α a : ℝ} (hα : 1 < α) :
    IsBoundedNonnegTestFun (criticalLogTestFun α a) := by
  have hκ_pos := criticalLogKappa_pos hα
  have hanti : Antitone (fun x : Ioi (0 : ℝ) ↦ criticalLogTail α x) := fun x y hxy ↦
    setIntegral_mono_set (integrableOn_criticalLogIntegrand hα x.2)
      ((ae_restrict_mem measurableSet_Ioi).mono
        fun _ hu ↦ (criticalLogIntegrand_pos (x.2.trans hu)).le)
      (Eventually.of_forall fun z hz ↦ (lt_of_le_of_lt hxy hz : z ∈ Ioi (x : ℝ)))
  refine isBoundedNonnegTestFun_indicator measurableSet_Ioc
    (measurable_subtype_coe.mul hanti.measurable)
    (fun _ hx _ ↦ mul_nonneg hx.le (criticalLogTail_nonneg hx))
    (criticalLogKappa α * max a 2) (mul_nonneg hκ_pos.le (le_max_of_le_right zero_le_two))
    fun x hx hxa ↦ ?_
  have hbound := criticalLogTestFun_le (a := a) hα hx
  simp only [criticalLogTestFun, indicator_of_mem hxa] at hbound
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hκ_pos.le)
  by_cases hx01 : x ∈ Ioo (0 : ℝ) 1
  · simp only [indicator_of_mem hx01]
    have hlog_le : |Real.log x| ≤ x⁻¹ := by
      rw [abs_of_neg (Real.log_neg hx01.1 hx01.2), ← Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hx01.1)).trans (by linarith)
    have hmul_le : x * |Real.log x| ≤ 1 :=
      (mul_le_mul_of_nonneg_left hlog_le hx.le).trans_eq (mul_inv_cancel₀ hx.ne')
    linarith [hx01.2, le_max_right a 2]
  · simp only [indicator_of_notMem hx01, add_zero]; exact hxa.2.trans (le_max_left a 2)

private lemma testDiff_criticalLogTestFun_le {α a x y : ℝ} (hα : 1 < α) (hx : 0 < x) (hy : 0 < y) :
    testDiff (criticalLogTestFun α a) x y ≤
      -(Ioc 0 a).indicator (fun _ ↦ (1 : ℝ)) x * (Ioc 0 a).indicator (fun _ ↦ (1 : ℝ)) y *
        (min x y / (Real.log (Real.exp 1 + min x y)) ^ α) := by
  by_cases hxa : x ≤ a
  · by_cases hya : y ≤ a
    · have hx_mem : x ∈ Ioc 0 a := ⟨hx, hxa⟩
      have hy_mem : y ∈ Ioc 0 a := ⟨hy, hya⟩
      have hxy_pos : 0 < x + y := add_pos hx hy
      have hψ_sum : criticalLogTestFun α a (x + y) ≤ (x + y) * criticalLogTail α (x + y) := by
        by_cases hxya : x + y ≤ a
        · simp [criticalLogTestFun, hxy_pos, hxya]
        · simp only [criticalLogTestFun,
            indicator_of_notMem (fun h : x + y ∈ Ioc 0 a ↦ hxya h.2)]
          exact mul_nonneg hxy_pos.le (criticalLogTail_nonneg hxy_pos)
      have hdiff_tail : ∀ z > 0, z ≤ x + y →
          criticalLogTail α (x + y) - criticalLogTail α z =
            -∫ u in Ioc z (x + y), criticalLogIntegrand α u := by
        intro z hz hzy; dsimp [criticalLogTail]
        rw [(Ioc_union_Ioi_eq_Ioi hzy).symm,
          setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
            ((integrableOn_criticalLogIntegrand hα hz).mono_set Ioc_subset_Ioi_self)
            ((integrableOn_criticalLogIntegrand hα hz).mono_set (Ioi_subset_Ioi hzy))]; ring
      set m : ℝ := min x y
      have hm_pos : 0 < m := lt_min hx hy
      have hIx_nn : 0 ≤ ∫ u in Ioc x (x + y), criticalLogIntegrand α u :=
        setIntegral_nonneg measurableSet_Ioc
          fun _ hu ↦ (criticalLogIntegrand_pos (hx.trans hu.1)).le
      have hIy_nn : 0 ≤ ∫ u in Ioc y (x + y), criticalLogIntegrand α u :=
        setIntegral_nonneg measurableSet_Ioc
          fun _ hu ↦ (criticalLogIntegrand_pos (hy.trans hu.1)).le
      have hsum_ge_Im : ∫ u in Ioc m (x + y), criticalLogIntegrand α u ≤
          (∫ u in Ioc x (x + y), criticalLogIntegrand α u) +
            (∫ u in Ioc y (x + y), criticalLogIntegrand α u) := by
        rcases le_total x y with hxy | hyx
        · rw [show m = x from min_eq_left hxy]; linarith
        · rw [show m = y from min_eq_right hyx]; linarith
      have hIm_ge_2m : ∫ u in Ioc m (2 * m), criticalLogIntegrand α u ≤
          ∫ u in Ioc m (x + y), criticalLogIntegrand α u := by
        have hsub : Ioc m (2 * m) ⊆ Ioc m (x + y) :=
          Ioc_subset_Ioc_right (by have := min_le_left x y; have := min_le_right x y; linarith)
        exact setIntegral_mono_set
          ((integrableOn_criticalLogIntegrand hα hm_pos).mono_set Ioc_subset_Ioi_self)
          ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦
            (criticalLogIntegrand_pos (hm_pos.trans hu.1)).le) (Eventually.of_forall hsub)
      have hm_div_le : m / (Real.log (Real.exp 1 + m)) ^ α ≤
          m * ∫ u in Ioc m (2 * m), criticalLogIntegrand α u := by
        have hconst_int : ∫ _ in Ioc m (2 * m), (m * (Real.log (Real.exp 1 + m)) ^ α)⁻¹ =
            ((Real.log (Real.exp 1 + m)) ^ α)⁻¹ := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
          have hm_ne : m ≠ 0 := hm_pos.ne'
          have hlog_ne : (Real.log (Real.exp 1 + m)) ^ α ≠ 0 :=
            (Real.rpow_pos_of_pos (log_exp_one_add_pos' hm_pos.le) α).ne'
          field_simp [hm_ne, hlog_ne]; ring
        have hmono_int : ((Real.log (Real.exp 1 + m)) ^ α)⁻¹ ≤
            ∫ u in Ioc m (2 * m), criticalLogIntegrand α u := by
          rw [← hconst_int]
          refine setIntegral_mono_on (integrableOn_const (by simp))
            ((integrableOn_criticalLogIntegrand hα hm_pos).mono_set Ioc_subset_Ioi_self)
            measurableSet_Ioc fun u hu ↦ ?_
          have hu_pos : 0 < u := hm_pos.trans hu.1
          have hlog_u : 0 < Real.log (Real.exp 1 + u / 2) := log_exp_one_add_pos' (by positivity)
          have hrpow_le : (Real.log (Real.exp 1 + u / 2)) ^ α ≤ (Real.log (Real.exp 1 + m)) ^ α :=
            Real.rpow_le_rpow hlog_u.le
              (Real.log_le_log (by positivity) (by linarith [hu.2])) (zero_le_one.trans hα.le)
          dsimp [criticalLogIntegrand]; refine inv_anti₀ (by positivity) ?_
          exact mul_le_mul (by linarith [hu.2]) hrpow_le (Real.rpow_nonneg hlog_u.le α) hm_pos.le
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hmono_int hm_pos.le
      have h1 : testDiff (criticalLogTestFun α a) x y ≤
          -(x * (∫ u in Ioc x (x + y), criticalLogIntegrand α u) +
            y * (∫ u in Ioc y (x + y), criticalLogIntegrand α u)) := by
        have hψx : criticalLogTestFun α a x = x * criticalLogTail α x := by
          simp [criticalLogTestFun, indicator_of_mem hx_mem]
        have hψy : criticalLogTestFun α a y = y * criticalLogTail α y := by
          simp [criticalLogTestFun, indicator_of_mem hy_mem]
        have hdx := hdiff_tail x hx (by linarith); have hdy := hdiff_tail y hy (by linarith)
        calc testDiff (criticalLogTestFun α a) x y
            = criticalLogTestFun α a (x + y) -
                x * criticalLogTail α x - y * criticalLogTail α y := by
              rw [testDiff_apply, hψx, hψy]
          _ ≤ (x + y) * criticalLogTail α (x + y) -
                x * criticalLogTail α x - y * criticalLogTail α y := by linarith [hψ_sum]
          _ = x * (criticalLogTail α (x + y) - criticalLogTail α x) +
                y * (criticalLogTail α (x + y) - criticalLogTail α y) := by ring
          _ = -(x * (∫ u in Ioc x (x + y), criticalLogIntegrand α u) +
                y * (∫ u in Ioc y (x + y), criticalLogIntegrand α u)) := by
              rw [hdx, hdy]; ring
      have h2 : m * ((∫ u in Ioc x (x + y), criticalLogIntegrand α u) +
          (∫ u in Ioc y (x + y), criticalLogIntegrand α u)) ≤
          x * (∫ u in Ioc x (x + y), criticalLogIntegrand α u) +
            y * (∫ u in Ioc y (x + y), criticalLogIntegrand α u) := by
        have hmx := mul_le_mul_of_nonneg_right (min_le_left x y) hIx_nn
        have hmy := mul_le_mul_of_nonneg_right (min_le_right x y) hIy_nn
        dsimp [m]; linarith
      have h3 := mul_le_mul_of_nonneg_left (hIm_ge_2m.trans hsum_ge_Im) hm_pos.le
      have h4 : testDiff (criticalLogTestFun α a) x y ≤ -(m / (Real.log (Real.exp 1 + m)) ^ α) := by
        linarith
      simp only [indicator_of_mem hx_mem, indicator_of_mem hy_mem, neg_mul, one_mul]
      exact h4
    · simp only [testDiff_apply, criticalLogTestFun,
        indicator_of_notMem (fun h : x + y ∈ Ioc 0 a ↦ hya (by linarith [h.2])),
        indicator_of_notMem (fun h : y ∈ Ioc 0 a ↦ hya h.2), mul_zero, zero_mul]
      have := indicator_nonneg (s := Ioc 0 a) (f := fun u : ℝ ↦ u * criticalLogTail α u)
        (fun _ (hu : _ ∈ Ioc 0 a) ↦ mul_nonneg hu.1.le (criticalLogTail_nonneg hu.1)) x; linarith
  · simp only [testDiff_apply, criticalLogTestFun,
      indicator_of_notMem (fun h : x + y ∈ Ioc 0 a ↦ hxa (by linarith [h.2])),
      indicator_of_notMem (fun h : x ∈ Ioc 0 a ↦ hxa h.2)]
    have := indicator_nonneg (s := Ioc 0 a) (f := fun u : ℝ ↦ u * criticalLogTail α u)
      (fun _ (hu : _ ∈ Ioc 0 a) ↦ mul_nonneg hu.1.le (criticalLogTail_nonneg hu.1)) y; linarith

private lemma testDiff_criticalLogTestFun_mul_kernel_le {α : ℝ} (hα : 1 < α)
    {K : ℝ → ℝ → ℝ} (hK : IsMeasurableSymmKernel K)
    (hK_ge : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y →
      (x + y) * (Real.log (Real.exp 1 + min x y)) ^ α ≤ K x y)
    {a x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    testDiff (criticalLogTestFun α a) x y * K x y ≤
      -((Ioc 0 a).indicator id x * (Ioc 0 a).indicator id y) := by
  have htd := testDiff_criticalLogTestFun_le (a := a) hα hx hy
  have htd_nonpos : testDiff (criticalLogTestFun α a) x y ≤ 0 := by
    have h1 := indicator_nonneg (s := Ioc 0 a) (f := fun _ : ℝ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) x
    have h2 := indicator_nonneg (s := Ioc 0 a) (f := fun _ : ℝ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) y
    have h3 : 0 ≤ min x y / (Real.log (Real.exp 1 + min x y)) ^ α := div_nonneg (le_min hx.le hy.le)
      (Real.rpow_nonneg (log_exp_one_add_pos' (le_min hx.le hy.le)).le α)
    have h4 := mul_nonneg (mul_nonneg h1 h2) h3
    linarith
  by_cases hxa : x ∈ Ioc 0 a
  · by_cases hya : y ∈ Ioc 0 a
    · simp only [indicator_of_mem hxa, indicator_of_mem hya, id_eq, neg_mul, one_mul] at htd ⊢
      have hlog_pos : 0 < (Real.log (Real.exp 1 + min x y)) ^ α :=
        Real.rpow_pos_of_pos (log_exp_one_add_pos' (le_min hx.le hy.le)) α
      have hprod1 : (min x y / (Real.log (Real.exp 1 + min x y)) ^ α) *
          ((x + y) * (Real.log (Real.exp 1 + min x y)) ^ α) ≤
          (-testDiff (criticalLogTestFun α a) x y) * K x y :=
        mul_le_mul (by linarith) (hK_ge hx hy) (by positivity) (by linarith)
      have hcancel : (min x y / (Real.log (Real.exp 1 + min x y)) ^ α) *
          ((x + y) * (Real.log (Real.exp 1 + min x y)) ^ α) = min x y * (x + y) := by
        have hne : (Real.log (Real.exp 1 + min x y)) ^ α ≠ 0 := hlog_pos.ne'; field_simp [hne]
      have hxy_le : x * y ≤ min x y * (x + y) := by
        rcases le_total x y with hxy | hyx
        · rw [min_eq_left hxy]; nlinarith
        · rw [min_eq_right hyx]; nlinarith
      rw [hcancel] at hprod1; linarith
    · simp only [indicator_of_notMem hya, mul_zero, neg_zero]
      exact mul_nonpos_of_nonpos_of_nonneg htd_nonpos (hK.nonneg hx hy)
  · simp only [indicator_of_notMem hxa, zero_mul, neg_zero]
    exact mul_nonpos_of_nonpos_of_nonneg htd_nonpos (hK.nonneg hx hy)

private lemma truncated_sq_moment_integral_le {α : ℝ} (hα : 1 < α)
    {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K)
    (hK_ge : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y →
      (x + y) * (Real.log (Real.exp 1 + min x y)) ^ α ≤ K x y)
    (hf : IsWeakSolution K f) (hm_fin : moment 1 (f 0) < ⊤)
    (hlog_small : ∫⁻ x in Ioo 0 1, ENNReal.ofReal (x * |Real.log x|) ∂(f 0) < ⊤)
    {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    ∫ s in Ioc 0 r, (∫ x in Ioc 0 a, x ∂(f s)) ^ 2 ≤ criticalLogMassBound α (f 0) := by
  have hκ_pos := criticalLogKappa_pos hα
  let ψ : ℝ → ℝ := criticalLogTestFun α a
  have hψ : IsBoundedNonnegTestFun ψ := isBoundedNonnegTestFun_criticalLogTestFun hα
  let L0 : ℝ≥0∞ := ∫⁻ x in Ioo 0 1, ENNReal.ofReal (x * |Real.log x|) ∂(f 0)
  have hψ0_le : ∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) ≤
      ENNReal.ofReal (criticalLogKappa α) * (moment 1 (f 0) + L0) := by
    have hL0_eq : L0 = ∫⁻ x in Ioi 0,
        ENNReal.ofReal ((Ioo (0 : ℝ) 1).indicator (fun u ↦ u * |Real.log u|) x) ∂(f 0) := by
      dsimp [L0]
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx01 : x ∈ Ioo (0 : ℝ) 1
      · simp [hx01, (hx01.1 : x ∈ Ioi 0)]
      · by_cases hx0 : x ∈ Ioi (0 : ℝ) <;> simp [hx01, hx0]
    rw [hL0_eq, moment_one_eq, ← lintegral_add_left (measurable_id'.ennreal_ofReal),
      ← lintegral_const_mul' (ENNReal.ofReal (criticalLogKappa α)) _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
    rw [← ENNReal.ofReal_add hx.le
      (indicator_nonneg (s := Ioo 0 1) (f := fun u : ℝ ↦ u * |Real.log u|)
        (fun _ (hu : _ ∈ Ioo (0 : ℝ) 1) ↦ mul_nonneg hu.1.le (abs_nonneg _)) x),
      ← ENNReal.ofReal_mul hκ_pos.le]
    exact ENNReal.ofReal_le_ofReal (criticalLogTestFun_le hα hx)
  have hψ0_fin : ∫⁻ x in Ioi 0, ENNReal.ofReal (ψ x) ∂(f 0) < ⊤ := hψ0_le.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hm_fin, hlog_small⟩))
  have h2ψ0_le : 2 * ∫ x in Ioi 0, ψ x ∂(f 0) ≤ criticalLogMassBound α (f 0) := by
    rw [integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦ hψ.nonneg hx)
      (hf.integrableOn_Ioi hψ hψ0_fin le_rfl).aestronglyMeasurable]
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hm_fin.ne, hlog_small.ne⟩))
      hψ0_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ_pos.le,
      ENNReal.toReal_add hm_fin.ne hlog_small.ne] at htoReal
    have hmom1_eq : (moment 1 (f 0)).toReal =
        (∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (1 : ℝ)) ∂(f 0)).toReal := by
      simp [moment_apply]
    unfold criticalLogMassBound; dsimp [L0] at htoReal; rw [hmom1_eq]; linarith
  let U : ℝ → ℝ := (Ioc 0 a).indicator id
  have hU := isBoundedNonnegTestFun_indicator_id' ha.le
  have hU0_fin := setLIntegral_indicator_id_lt_top' hm_fin a
  let M : ℝ → ℝ := fun s ↦ ∫ x in Ioi 0, U x ∂(f s)
  have hM_eq : ∀ s : ℝ, M s = ∫ x in Ioc 0 a, x ∂(f s) :=
    fun s ↦ setIntegral_Ioi_indicator_Ioc_eq' (f s) a id
  have hM_cont : ContinuousOn M (Ici 0) :=
    hf.continuousOn_integral_of_moment_one_lt_top hK hm_fin hU hU0_fin
  have hU_int : ∀ s ≥ 0, IntegrableOn U (Ioi 0) (f s) :=
    fun _ hs ↦ hf.integrableOn_Ioi hU hU0_fin hs
  have hcoll_le :
      ∫ s in Ioc 0 r, ∫ x in Ioi 0, ∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s) ∂(f s) ≤
        ∫ s in Ioc 0 r, -(M s ^ 2) := by
    refine integral_mono_ae
      (hf.integrableOn_collision_of_moment_one_lt_top hK hm_fin hψ hr)
      ((hM_cont.pow 2).neg.mono Icc_subset_Ici_self
        |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
    obtain ⟨B, hB0, hB⟩ := hψ.exists_abs_testDiff_le
    let κ : Kernel (Ici (0 : ℝ)) ℝ := Kernel.mk (fun s : Ici (0 : ℝ) ↦ f s) hf.measurable_on_Ici
    have : IsSFiniteKernel κ := hf.isSFiniteKernel hK hm_fin
    let κ' : Kernel (Ici (0 : ℝ)) ℝ := κ.restrict (s := Ioi (0 : ℝ)) measurableSet_Ioi
    let η : Kernel (Ici (0 : ℝ) × ℝ) ℝ :=
      Kernel.mk (fun p : Ici (0 : ℝ) × ℝ ↦ κ' p.1) (κ'.measurable.comp measurable_fst)
    have : IsSFiniteKernel η := ⟨⟨fun n ↦ Kernel.mk (fun p : Ici (0 : ℝ) × ℝ ↦ Kernel.seq κ' n p.1)
        ((Kernel.seq κ' n).measurable.comp measurable_fst),
      fun n ↦ ⟨⟨(Kernel.seq κ' n).bound, (Kernel.seq κ' n).bound_lt_top,
        fun p ↦ Kernel.measure_le_bound (Kernel.seq κ' n) p.1 univ⟩⟩,
      by ext1 p; simp [η, Kernel.sum_apply, Kernel.measure_sum_seq]⟩⟩
    let Gi : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (uncurry K) p)
    have hGi_meas : Measurable Gi := hK.measurable_indicator.ennreal_ofReal
    have hin_meas : Measurable (fun p : Ici (0 : ℝ) × ℝ ↦ ∫⁻ y, Gi (p.2, y) ∂(η p)) :=
      Measurable.lintegral_kernel_prod_right
        (hGi_meas.comp (measurable_fst.snd.prodMk measurable_snd))
    have hout_meas : Measurable (fun s : Ici (0 : ℝ) ↦ ∫⁻ x, (∫⁻ y, Gi (x, y) ∂(κ' s)) ∂(κ' s)) :=
      hin_meas.lintegral_kernel_prod_right'
    let F_sub : Ici (0 : ℝ) → ℝ≥0∞ := fun s ↦
      ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂(f s) ∂(f s)
    have hF_sub : Measurable F_sub := by
      have heq : F_sub = fun s : Ici (0 : ℝ) ↦ ∫⁻ x, (∫⁻ y, Gi (x, y) ∂(κ' s)) ∂(κ' s) := by
        ext s; simp only [F_sub, κ', κ, Kernel.restrict_apply, Kernel.coe_mk]
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        exact setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by simp [Gi, hx, hy]
      rwa [heq]
    let C : ℝ → ℝ≥0∞ := fun s ↦ if hs : 0 ≤ s then F_sub ⟨s, hs⟩ else 0
    have hC_meas : Measurable C := by
      rw [show C = (Ici (0 : ℝ)).indicator (Function.extend Subtype.val F_sub 0) by
        ext s; by_cases hs : s ∈ Ici (0 : ℝ)
        · have hs' : 0 ≤ s := hs
          simp [C, hs', Subtype.val_injective.extend_apply F_sub 0 ⟨s, hs'⟩]
        · have hs' : ¬ 0 ≤ s := hs
          simp [C, hs']]
      exact ((MeasurableEmbedding.subtype_coe measurableSet_Ici).measurable_extend
        hF_sub measurable_const).indicator measurableSet_Ici
    have hC_fin : ∫⁻ s in Ioc 0 r, C s < ⊤ := by
      have hcongr : ∫⁻ s in Ioc 0 r, C s =
          ∫⁻ s in Ioc 0 r, ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂(f s) ∂(f s) :=
        setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          simp [C, hs.1.le, F_sub]
      rw [hcongr]; exact hf.collision_lintegral_lt_top hr
    refine (ae_lt_top' hC_meas.aemeasurable hC_fin.ne).mp
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs hcs ↦ ?_)
    have hs0 : 0 ≤ s := hs.1.le
    simp only [C, hs0, ↓reduceDIte, F_sub] at hcs
    dsimp only
    have : SigmaFinite (f s) := hf.sigmaFinite hK hm_fin hs0
    have houter_eq : ∫ x in Ioi 0, (-(U x * M s)) ∂(f s) = -(M s ^ 2) := by
      rw [integral_neg, integral_mul_const]; dsimp [M]; ring
    rw [← houter_eq]
    have hψK_meas : Measurable ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
        (fun p : ℝ × ℝ ↦ testDiff ψ p.1 p.2 * K p.1 p.2)) := by
      let ψi := (Ioi (0 : ℝ)).indicator ψ
      have hψi : Measurable ψi := hψ.measurable_indicator
      have heq : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
            (fun p : ℝ × ℝ ↦ testDiff ψ p.1 p.2 * K p.1 p.2) =
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ ↦
            (ψi (p.1 + p.2) - ψi p.1 - ψi p.2) *
              (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (uncurry K) p) := by
        ext ⟨x, y⟩
        by_cases hxy : (x, y) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
        · simp [ψi, hxy.1, hxy.2, add_pos hxy.1 hxy.2, testDiff_apply]
        · simp [hxy]
      rw [heq]
      exact (((((hψi.comp (measurable_fst.add measurable_snd)).sub
        (hψi.comp measurable_fst)).sub (hψi.comp measurable_snd)).mul
        hK.measurable_indicator)).indicator (measurableSet_Ioi.prod measurableSet_Ioi)
    let Bx : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator fun x ↦
      ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂(f s)
    have hBx_meas : Measurable Bx := by
      have hm1 : Measurable (fun x : ℝ ↦ ∫⁻ y, Gi (x, y) ∂((f s).restrict (Ioi 0))) :=
        Measurable.lintegral_prod_right' hGi_meas
      have heq : Bx = (Ioi (0 : ℝ)).indicator fun x ↦
          ∫⁻ y, Gi (x, y) ∂((f s).restrict (Ioi 0)) := by
        ext x; by_cases hx : x ∈ Ioi (0 : ℝ)
        · simp only [Bx, indicator_of_mem hx]
          exact setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by simp [Gi, hx, hy]
        · simp [Bx, hx]
      rw [heq]; exact hm1.indicator measurableSet_Ioi
    have hBx_fin : ∫⁻ x, Bx x ∂(f s) < ⊤ := by
      rwa [lintegral_indicator (s := Ioi (0 : ℝ)) measurableSet_Ioi]
    have hx_int : IntegrableOn
        (fun x ↦ ∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s)) (Ioi 0) (f s) := by
      refine ⟨(hψK_meas.stronglyMeasurable.integral_prod_right'
        (ν := (f s).restrict (Ioi 0))).aestronglyMeasurable.congr ?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦
          indicator_of_mem (mk_mem_prod hx hy) _
      · rw [HasFiniteIntegral]
        have hle_x : ∀ x ∈ Ioi (0 : ℝ),
            ‖∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s)‖ₑ ≤ ENNReal.ofReal B * Bx x := by
          intro x hx; simp only [Bx, indicator_of_mem hx]
          calc ‖∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s)‖ₑ
              ≤ ∫⁻ y in Ioi 0, ‖testDiff ψ x y * K x y‖ₑ ∂(f s) :=
                eNorm_integral_le_lintegral_eNorm _
            _ ≤ ∫⁻ y in Ioi 0, ENNReal.ofReal B * ENNReal.ofReal (K x y) ∂(f s) := by
                refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
                rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hK.nonneg hx hy),
                  ← ENNReal.ofReal_mul hB0]
                exact ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_right (hB hx hy) (hK.nonneg hx hy))
            _ = ENNReal.ofReal B * ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂(f s) :=
                lintegral_const_mul' (ENNReal.ofReal B) _ ENNReal.ofReal_ne_top
        calc ∫⁻ x in Ioi 0, ‖∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s)‖ₑ ∂(f s)
            ≤ ∫⁻ x in Ioi 0, ENNReal.ofReal B * Bx x ∂(f s) :=
              setLIntegral_mono' measurableSet_Ioi hle_x
          _ = ENNReal.ofReal B * ∫⁻ x in Ioi 0, Bx x ∂(f s) :=
              lintegral_const_mul' (ENNReal.ofReal B) _ ENNReal.ofReal_ne_top
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              (lt_of_le_of_lt (setLIntegral_le_lintegral (Ioi 0) Bx) hBx_fin)
    refine integral_mono_ae hx_int (((hU_int s hs0).mul_const (M s)).neg) ?_
    refine (ae_restrict_of_ae (ae_lt_top hBx_meas hBx_fin.ne)).mp
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx hbx ↦ ?_)
    simp only [Bx, indicator_of_mem hx] at hbx
    dsimp only
    have hy_int : IntegrableOn (fun y ↦ testDiff ψ x y * K x y) (Ioi 0) (f s) := by
      have hm_ind : Measurable ((Ioi (0 : ℝ)).indicator
          (fun y ↦ testDiff ψ x y * K x y)) := by
        have heq : (Ioi (0 : ℝ)).indicator (fun y ↦ testDiff ψ x y * K x y) =
            fun y ↦ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
              (fun p : ℝ × ℝ ↦ testDiff ψ p.1 p.2 * K p.1 p.2) (x, y) := by
          ext y; by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [hx, hy]
        rw [heq]; exact hψK_meas.comp (measurable_const.prodMk measurable_id)
      refine ⟨hm_ind.stronglyMeasurable.aestronglyMeasurable.congr
        (indicator_ae_eq_restrict measurableSet_Ioi.nullMeasurableSet), ?_⟩
      rw [HasFiniteIntegral]
      calc ∫⁻ y in Ioi 0, ‖testDiff ψ x y * K x y‖ₑ ∂(f s)
          ≤ ∫⁻ y in Ioi 0, ENNReal.ofReal B * ENNReal.ofReal (K x y) ∂(f s) := by
            refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hK.nonneg hx hy),
              ← ENNReal.ofReal_mul hB0]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (hB hx hy) (hK.nonneg hx hy))
        _ = ENNReal.ofReal B * ∫⁻ y in Ioi 0, ENNReal.ofReal (K x y) ∂(f s) :=
            lintegral_const_mul' (ENNReal.ofReal B) _ ENNReal.ofReal_ne_top
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbx
    have hinner_eq :
        ∫ y in Ioi 0, (-((Ioc 0 a).indicator id x * (Ioc 0 a).indicator id y)) ∂(f s) =
          -(U x * M s) := by
      rw [integral_neg, integral_const_mul]
    rw [← hinner_eq]
    exact setIntegral_mono_on hy_int (((hU_int s hs0).const_mul (U x)).neg)
      measurableSet_Ioi fun y hy ↦ by
        simpa only [neg_mul] using
          testDiff_criticalLogTestFun_mul_kernel_le (a := a) hα hK hK_ge hx hy
  have hweq : ∫ x in Ioi 0, ψ x ∂(f r) = ∫ x in Ioi 0, ψ x ∂(f 0) +
      (1 / 2 : ℝ) * ∫ s in Ioc 0 r,
        ∫ x in Ioi 0, ∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s) ∂(f s) :=
    hf.integral_eq hψ hψ0_fin hr
  have hft_nn : 0 ≤ ∫ x in Ioi 0, ψ x ∂(f r) :=
    setIntegral_nonneg measurableSet_Ioi fun _ hx ↦ hψ.nonneg hx
  have hcoll_le' :
      ∫ s in Ioc 0 r, ∫ x in Ioi 0, ∫ y in Ioi 0, testDiff ψ x y * K x y ∂(f s) ∂(f s) ≤
        -(∫ s in Ioc 0 r, M s ^ 2) := by
    rw [← integral_neg]; exact hcoll_le
  have hhalf : ∫ s in Ioc 0 r, M s ^ 2 ≤ 2 * ∫ x in Ioi 0, ψ x ∂(f 0) := by
    set S := ∫ s in Ioc 0 r, M s ^ 2
    linarith [hweq, hcoll_le', hft_nn]
  have hMeq_int : ∫ s in Ioc 0 r, (∫ x in Ioc 0 a, x ∂(f s)) ^ 2 = ∫ s in Ioc 0 r, M s ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [hM_eq s]
  rw [hMeq_int]; linarith [hhalf, h2ψ0_le]

/-- **Integrated square-mass bound in Proposition `log2` (ii)**: Under
$K(x, y) \ge (x + y) \log^\alpha(e + x \wedge y)$ with $\alpha > 1$, $M_1(f_0) < \infty$, and
$\int_{(0, 1)} x |\log x| \, f_0(dx) < \infty$, every weak solution satisfies
$$\int_{(0, t]} [M_1(f_s)]^2 \, ds \le \mathrm{ofReal}(C(\alpha, f_0))$$
for every $t \ge 0$. -/
theorem lintegral_sq_moment_one_le_of_add_mul_rpow_log_le {α : ℝ} (hα : 1 < α)
    {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K)
    (hK_ge : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y →
      (x + y) * (Real.log (Real.exp 1 + min x y)) ^ α ≤ K x y)
    (hf : IsWeakSolution K f) (hm_fin : moment 1 (f 0) < ⊤)
    (hlog_small : ∫⁻ x in Ioo 0 1, ENNReal.ofReal (x * |Real.log x|) ∂(f 0) < ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ s in Ioc 0 t, (moment 1 (f s)) ^ 2 ≤ ENNReal.ofReal (criticalLogMassBound α (f 0)) := by
  let fn : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    (Ici (0 : ℝ)).indicator fun s ↦ ENNReal.ofReal ((∫ x in Ioc 0 ((n : ℝ) + 1), x ∂(f s)) ^ 2)
  have hfn_aemeas : ∀ n : ℕ, AEMeasurable (fn n) (volume.restrict (Ioc 0 t)) := fun n ↦
    (((ENNReal.continuous_ofReal.comp (continuous_pow 2)).comp_continuousOn
      ((continuousOn_setIntegral_Ioc_id' hK hf hm_fin (by positivity)).mono
        (fun _ (h : _ ∈ Ioc 0 t) ↦ h.1.le))).aemeasurable measurableSet_Ioc).indicator
      measurableSet_Ici
  have hfn_mono : Monotone fn := fun i j hij s ↦ by
    by_cases hs : s ∈ Ici (0 : ℝ)
    · simp only [fn, indicator_of_mem hs]
      have hsub : Ioc (0 : ℝ) ((i : ℝ) + 1) ⊆ Ioc 0 ((j : ℝ) + 1) :=
        Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hij 1)
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
        (setIntegral_nonneg measurableSet_Ioc fun _ hx ↦ hx.1.le)
        (setIntegral_mono_set
          (integrableOn_Ioc_id_of_moment_one_lt_top' ((hf.moment_one_le hK hs).trans_lt hm_fin)
            ((j : ℝ) + 1))
          ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ hx.1.le)
          (Eventually.of_forall fun _ hx ↦ hsub hx)) 2)
    · simp [fn, hs]
  have hfn_sup : ∀ s ∈ Ioc (0 : ℝ) t, (⨆ n : ℕ, fn n s) = (moment 1 (f s)) ^ 2 := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1.le
    have hms_fin : moment 1 (f s) < ⊤ := (hf.moment_one_le hK hs0).trans_lt hm_fin
    let gn : ℕ → ℝ → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal ((Ioc 0 ((n : ℝ) + 1)).indicator id x)
    have hgn_mono : Monotone gn := fun i j hij x ↦ ENNReal.ofReal_le_ofReal (by
      by_cases hx : x ∈ Ioc 0 ((i : ℝ) + 1)
      · have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
        simp [hx, hx.1, hx.2.trans hij']
      · simp only [indicator_of_notMem hx]
        exact indicator_nonneg (fun _ (h : _ ∈ Ioc 0 _) ↦ h.1.le) x)
    have hgn_sup : ∀ x ∈ Ioi (0 : ℝ), (⨆ n : ℕ, gn n x) = ENNReal.ofReal x := by
      intro x hx
      refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (by
        by_cases hx' : x ∈ Ioc 0 ((n : ℝ) + 1)
        · simp [hx']
        · simp [hx', hx.le])) ?_
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact le_trans (by simp [gn, (⟨hx, by linarith⟩ : x ∈ Ioc 0 ((n : ℝ) + 1))])
        (le_iSup (fun m : ℕ ↦ gn m x) n)
    have hsup1 : ⨆ n : ℕ, ENNReal.ofReal (∫ x in Ioc 0 ((n : ℝ) + 1), x ∂(f s)) =
        moment 1 (f s) := by
      have heq1 : ∀ n : ℕ, ENNReal.ofReal (∫ x in Ioc 0 ((n : ℝ) + 1), x ∂(f s)) =
          ∫⁻ x in Ioi 0, gn n x ∂(f s) := fun n ↦ by
        have hint_n := integrableOn_Ioc_id_of_moment_one_lt_top' hms_fin ((n : ℝ) + 1)
        have hm1_s' : ∫⁻ x in Ioi 0, ENNReal.ofReal x ∂(f s) < ⊤ := by rwa [← moment_one_eq]
        have hfin_n : ∫⁻ x in Ioc 0 ((n : ℝ) + 1), ENNReal.ofReal x ∂(f s) < ⊤ :=
          (lintegral_mono_set Ioc_subset_Ioi_self).trans_lt hm1_s'
        have hlint : ∫ x in Ioc 0 ((n : ℝ) + 1), x ∂(f s) =
            (∫⁻ x in Ioc 0 ((n : ℝ) + 1), ENNReal.ofReal x ∂(f s)).toReal :=
          integral_eq_lintegral_of_nonneg_ae
            ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ hx.1.le)
            hint_n.aestronglyMeasurable
        rw [hlint, ENNReal.ofReal_toReal hfin_n.ne]
        dsimp [gn]
        rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ Ioc 0 ((n : ℝ) + 1)
        · simp [hx, (hx.1 : x ∈ Ioi 0)]
        · by_cases hx0 : x ∈ Ioi (0 : ℝ) <;> simp [hx, hx0]
      simp_rw [heq1]
      rw [← lintegral_iSup (fun _ ↦ (measurable_id.indicator measurableSet_Ioc).ennreal_ofReal)
        hgn_mono, moment_one_eq]
      exact setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hgn_sup x hx
    have hpow_lim : Tendsto
        (fun n : ℕ ↦ (ENNReal.ofReal (∫ x in Ioc 0 ((n : ℝ) + 1), x ∂(f s))) ^ 2)
        atTop (𝓝 ((moment 1 (f s)) ^ 2)) :=
      ((ENNReal.continuous_pow 2).tendsto _).comp
        (hsup1 ▸ tendsto_atTop_iSup fun i j hij ↦ ENNReal.ofReal_le_ofReal (by
          have hsub : Ioc (0 : ℝ) ((i : ℝ) + 1) ⊆ Ioc 0 ((j : ℝ) + 1) :=
            Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hij 1)
          exact setIntegral_mono_set
            (integrableOn_Ioc_id_of_moment_one_lt_top' hms_fin ((j : ℝ) + 1))
            ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ hx.1.le)
            (Eventually.of_forall fun _ hx ↦ hsub hx)))
    have hfn_lim : Tendsto (fun n : ℕ ↦ fn n s) atTop (𝓝 ((moment 1 (f s)) ^ 2)) :=
      hpow_lim.congr fun n ↦ by
        dsimp [fn]
        rw [indicator_of_mem (hs0 : s ∈ Ici (0 : ℝ)),
          ENNReal.ofReal_pow (setIntegral_nonneg measurableSet_Ioc fun _ hx ↦ hx.1.le)]
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hij ↦ hfn_mono hij s) hfn_lim
  rw [show ∫⁻ s in Ioc 0 t, (moment 1 (f s)) ^ 2 = ⨆ n : ℕ, ∫⁻ s in Ioc 0 t, fn n s ∂volume by
    rw [← lintegral_iSup' hfn_aemeas (ae_of_all _ fun s i j hij ↦ hfn_mono hij s)]
    exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hfn_sup s hs).symm]
  refine iSup_le fun n ↦ ?_
  have han : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hint_n : IntegrableOn (fun s ↦ (∫ x in Ioc 0 ((n : ℝ) + 1), x ∂(f s)) ^ 2)
      (Ioc 0 t) volume :=
    ((continuousOn_setIntegral_Ioc_id' hK hf hm_fin han.le).pow 2).mono Icc_subset_Ici_self
      |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [show ∫⁻ s in Ioc 0 t, fn n s ∂volume =
      ENNReal.ofReal (∫ s in Ioc 0 t, (∫ x in Ioc 0 ((n : ℝ) + 1), x ∂(f s)) ^ 2) by
    rw [setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        show fn n s = ENNReal.ofReal ((∫ x in Ioc 0 ((n : ℝ) + 1), x ∂(f s)) ^ 2) from
          indicator_of_mem (hs.1.le : s ∈ Ici 0) _,
      ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun _ ↦ sq_nonneg _)]]
  exact ENNReal.ofReal_le_ofReal
    (truncated_sq_moment_integral_le hα hK hK_ge hf hm_fin hlog_small han ht)

/-- **Explicit gelation-time upper bound in Proposition `log2` (ii)** (`arXiv:2501.03867v1`,
lines 608–609): Under $K(x, y) \ge (x + y) \log^\alpha(e + x \wedge y)$ with $\alpha > 1$,
$M_1(f_0) \in (0, \infty)$, and $\int_{(0, 1)} x |\log x| \, f_0(dx) < \infty$, the gelation time
satisfies
$$T_{\mathrm{gel}}(f) \le \mathrm{ofReal}\Bigl(\frac{C(\alpha, f_0)}{[M_1(f_0)]^2}\Bigr).$$ -/
theorem gelationTime_le_of_add_mul_rpow_log_le {α : ℝ} (hα : 1 < α)
    {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K)
    (hK_ge : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y →
      (x + y) * (Real.log (Real.exp 1 + min x y)) ^ α ≤ K x y)
    (hf : IsWeakSolution K f)
    (hm_pos : 0 < moment 1 (f 0)) (hm_fin : moment 1 (f 0) < ⊤)
    (hlog_small : ∫⁻ x in Ioo 0 1, ENNReal.ofReal (x * |Real.log x|) ∂(f 0) < ⊤) :
    gelationTime f ≤
      ENNReal.ofReal (criticalLogMassBound α (f 0) / (moment 1 (f 0)).toReal ^ 2) := by
  set m₀ : ℝ := (moment 1 (f 0)).toReal
  set C : ℝ := criticalLogMassBound α (f 0)
  have hm₀_pos : 0 < m₀ := ENNReal.toReal_pos hm_pos.ne' hm_fin.ne
  have hC_nn : 0 ≤ C := by
    dsimp [C, criticalLogMassBound]; have := criticalLogKappa_pos hα; positivity
  by_contra! hlt
  obtain ⟨r, hr0, hr_gt, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hr_gt_real : C / m₀ ^ 2 < r :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg hC_nn (sq_nonneg m₀))).mp hr_gt
  have hpre : ∀ s ∈ Ioc (0 : ℝ) r, moment 1 (f s) = moment 1 (f 0) := fun s hs ↦
    hf.moment_one_eq_of_lt_gelationTime hK hs.1.le ((ENNReal.ofReal_le_ofReal hs.2).trans_lt hr_lt)
  have hint_eq : ∫⁻ s in Ioc 0 r, (moment 1 (f s)) ^ 2 =
      ENNReal.ofReal r * (moment 1 (f 0)) ^ 2 := by
    calc ∫⁻ s in Ioc 0 r, (moment 1 (f s)) ^ 2
        = ∫⁻ _ in Ioc 0 r, (moment 1 (f 0)) ^ 2 :=
          setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hpre s hs]
      _ = ENNReal.ofReal r * (moment 1 (f 0)) ^ 2 := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
  have hbound := lintegral_sq_moment_one_le_of_add_mul_rpow_log_le hα hK hK_ge hf hm_fin hlog_small
    hr0
  rw [hint_eq, ← ENNReal.ofReal_toReal hm_fin.ne, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul hr0, ENNReal.ofReal_le_ofReal_iff hC_nn] at hbound
  have hr_le : r ≤ C / m₀ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hm₀_pos)).mpr hbound
  linarith

/-- **Proposition `log2` (ii)** (`arXiv:2501.03867v1`, lines 516–519): If
$K(x, y) \ge (x + y) \log^\alpha(e + x \wedge y)$ for all $x, y > 0$ with $\alpha > 1$, then
every weak solution $(f_t)_{t \ge 0}$ with $M_1(f_0) \in (0, \infty)$ and
$\int_{(0, 1)} x |\log x| \, f_0(dx) < \infty$ is gelling (`IsGelling f`). -/
theorem isGelling_of_add_mul_rpow_log_le {α : ℝ} (hα : 1 < α)
    {K : ℝ → ℝ → ℝ} {f : ℝ → Measure ℝ}
    (hK : IsMeasurableSymmKernel K)
    (hK_ge : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y →
      (x + y) * (Real.log (Real.exp 1 + min x y)) ^ α ≤ K x y)
    (hf : IsWeakSolution K f)
    (hm_pos : 0 < moment 1 (f 0)) (hm_fin : moment 1 (f 0) < ⊤)
    (hlog_small : ∫⁻ x in Ioo 0 1, ENNReal.ofReal (x * |Real.log x|) ∂(f 0) < ⊤) :
    IsGelling f :=
  (gelationTime_le_of_add_mul_rpow_log_le hα hK hK_ge hf hm_pos hm_fin hlog_small).trans_lt
    ENNReal.ofReal_lt_top

end SupercriticalGelation

end Papers.arxiv_2501_03867
