module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16389.FunctionalKernelDefs
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.Bernstein

/-!
# Small-Ball Kernel Moment Asymptotics and Denominator Concentration

This module proves the exact Fubini small-ball kernel moment identities, dominated-convergence
limits, quantitative small-ball kernel bounds, and exponential Bernstein denominator concentration
of Birke and Greger (`arXiv:2511.16389v1`) in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2511.16389».integral_kernel_div_smallBallProb`,
  `Papers.«arxiv-2511.16389».integral_norm_mul_kernel_div_smallBallProb`,
  `Papers.«arxiv-2511.16389».integral_sq_norm_mul_kernel_div_smallBallProb`,
  `Papers.«arxiv-2511.16389».integral_kernel_mul_kernel_div_smallBallProb`: exact Fubini
  small-ball moment identities.
- `Papers.«arxiv-2511.16389».tendsto_integral_kernel_div_smallBallProb`,
  `Papers.«arxiv-2511.16389».tendsto_integral_norm_mul_kernel_div_smallBallProb`,
  `Papers.«arxiv-2511.16389».tendsto_integral_sq_norm_mul_kernel_div_smallBallProb`,
  `Papers.«arxiv-2511.16389».tendsto_integral_kernel_mul_kernel_div_smallBallProb`:
  dominated-convergence limits to $M_{1,\chi}$, $M_{0,\chi}$, $M_{3,\chi}^{\mathrm{corr}}$,
  and $M_{2, i_1, i_2, \chi}^{\mathrm{corr}}$.
- `Papers.«arxiv-2511.16389».integral_kernel_bounds_smallBallProb` and
  `Papers.«arxiv-2511.16389».prob_sum_kernel_le_half_mean_le`: quantitative kernel expectation
  bounds and exponential Bernstein denominator concentration.

## Source correspondence

From `biasreduct_check.2_eingereicht.tex` (`arXiv:2511.16389v1`):

- Section 3.1 moment constants and Appendix small-ball moment calculations (lines 397, 461,
  741--744, 832--850): `integral_kernel_div_smallBallProb`,
  `integral_norm_mul_kernel_div_smallBallProb`,
  `integral_sq_norm_mul_kernel_div_smallBallProb`,
  `integral_kernel_mul_kernel_div_smallBallProb`, and dominated-convergence limits.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics ENNReal NNReal

namespace Papers.arxiv_2511_16389

/-! ### 1. Fubini Small-Ball Moment Asymptotics and Denominator Concentration -/

section MomentAsymptotics

private lemma fubini_smallBall_aux {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → E} (hX₀ : Measurable X₀) {χ : E} {h u : ℝ} (hh : 0 < h)
    {Ψ ψ : ℝ → ℝ} (hΨ_supp : ∀ t, u < t → Ψ t = 0)
    (hψ_meas : Measurable ψ) (hψ_int : IntegrableOn ψ (Set.Icc 0 u) volume)
    (hftc : ∀ t ∈ Set.Icc 0 u, Ψ t = Ψ u - ∫ s in t..u, ψ s) :
    ∫ ω, Ψ (‖X₀ ω - χ‖ / h) ∂P =
      Ψ u * smallBallProb P X₀ χ (h * u) -
        ∫ s in Set.Icc 0 u, ψ s * smallBallProb P X₀ χ (h * s) := by
  let T : Ω → ℝ := fun ω ↦ ‖X₀ ω - χ‖ / h
  have hT_meas : Measurable T := ((continuous_sub_right χ).norm.measurable.comp hX₀).div_const h
  have hT_nonneg : ∀ ω, 0 ≤ T ω := fun ω ↦ div_nonneg (norm_nonneg _) hh.le
  let A : Set Ω := {ω | T ω ≤ u}
  have hA_meas : MeasurableSet A := measurableSet_le hT_meas measurable_const
  have hA_eq : ∀ s : ℝ, {ω : Ω | T ω ≤ s} = {ω | ‖X₀ ω - χ‖ ≤ h * s} := fun s ↦ by
    ext ω; simp only [T, Set.mem_ofPred_eq, div_le_iff₀ hh, mul_comm s h]
  let ν : Measure ℝ := volume.restrict (Set.Icc 0 u)
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let F : Ω → ℝ → ℝ := fun ω s ↦ if T ω ≤ s then ψ s else 0
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_le (hT_meas.comp measurable_fst) measurable_snd)
      (hψ_meas.comp measurable_snd) measurable_const
  have hF_int : Integrable (Function.uncurry F) (P.prod ν) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hψ_int).norm.mono' hF_meas.aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, F]; split_ifs <;> simp
  have h_inner_ω : ∀ ω, ∫ s, F ω s ∂ν = A.indicator (fun ω ↦ ∫ s in T ω..u, ψ s) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, intervalIntegral.integral_of_le hω,
        ← integral_Icc_eq_integral_Ioc]
      have hsub : Set.Icc (T ω) u ⊆ Set.Icc 0 u := Set.Icc_subset_Icc (hT_nonneg ω) le_rfl
      have hind : Set.EqOn (fun s ↦ F ω s) ((Set.Icc (T ω) u).indicator ψ) (Set.Icc 0 u) := by
        intro s hs; dsimp only [F]
        by_cases hs' : s ∈ Set.Icc (T ω) u
        · rw [Set.indicator_of_mem hs', ite_eq_left_iff.mpr fun h ↦ absurd hs'.1 h]
        · rw [Set.indicator_of_notMem hs', ite_eq_right_iff.mpr fun hTs ↦ absurd ⟨hTs, hs.2⟩ hs']
      rw [show ∫ s, F ω s ∂ν = ∫ s in Set.Icc 0 u, F ω s from rfl,
        setIntegral_congr_fun measurableSet_Icc hind,
        setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub]
    · rw [Set.indicator_of_notMem hω]
      have hae : (fun s ↦ F ω s) =ᵐ[ν] 0 := by
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
        exact .of_forall fun s hs ↦ ite_eq_right_iff.mpr fun hTs ↦ absurd (hTs.trans hs.2) hω
      exact integral_eq_zero_of_ae hae
  have h_inner_s : ∀ s, ∫ ω, F ω s ∂P = ψ s * smallBallProb P X₀ χ (h * s) := fun s ↦ by
    have hind : (fun ω ↦ F ω s) = {ω | T ω ≤ s}.indicator (fun _ ↦ ψ s) := by
      ext ω; dsimp only [F]; by_cases hω : T ω ≤ s <;> simp [hω]
    rw [hind, integral_indicator (measurableSet_le hT_meas measurable_const), setIntegral_const,
      smul_eq_mul, mul_comm, hA_eq s, smallBallProb_apply]
  have hswap := integral_integral_swap hF_int
  simp_rw [h_inner_ω, h_inner_s] at hswap
  have hint_ind : Integrable (A.indicator fun ω ↦ ∫ s in T ω..u, ψ s) P :=
    hF_int.integral_prod_left.congr (.of_forall h_inner_ω)
  have hΨT_eq : (fun ω ↦ Ψ (T ω)) =
      fun ω ↦ A.indicator (fun _ ↦ Ψ u) ω - A.indicator (fun ω ↦ ∫ s in T ω..u, ψ s) ω := by
    ext ω; by_cases hω : ω ∈ A
    · simp [hω, hftc (T ω) ⟨hT_nonneg ω, hω⟩]
    · simp [hω, hΨ_supp (T ω) (lt_of_not_ge hω)]
  rw [show (fun ω ↦ Ψ (‖X₀ ω - χ‖ / h)) = fun ω ↦ Ψ (T ω) from rfl, hΨT_eq,
    integral_sub ((integrable_const (Ψ u)).indicator hA_meas) hint_ind,
    integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_comm _ (Ψ u), hswap]
  change Ψ u * P.real {ω | T ω ≤ u} - _ = _
  rw [hA_eq u, smallBallProb_apply]

/-- Exact Fubini identity for $\mathbb{E}[K(\|X_0 - \chi\| / h)] / L_\chi(h)$. -/
theorem integral_kernel_div_smallBallProb {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {χ : E} {h : ℝ}
    (hh : 0 < h) (hL : 0 < smallBallProb P X₀ χ h) :
    (∫ ω, K (‖X₀ ω - χ‖ / h) ∂P) / smallBallProb P X₀ χ h =
      kernelMomentOne K (smallBallRatio P X₀ χ h) := by
  have hfub := fubini_smallBall_aux (P := P) (χ := χ) hX₀ hh
    (fun t ht ↦ hK.1 t fun hmem ↦ ht.not_ge hmem.2) (measurable_deriv K) hK.integrableOn_deriv_Icc
    fun t ht ↦ hK.eq_sub_intervalIntegral_deriv ht
  rw [hfub, mul_one, sub_div, mul_div_assoc, div_self hL.ne', mul_one, kernelMomentOne_apply,
    ← integral_div]
  exact congrArg (K 1 - ·) (setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
    rw [mul_div_assoc, smallBallRatio_apply])

/-- Exact Fubini identity for
$\mathbb{E}[(\|X_0 - \chi\| / h) K(\|X_0 - \chi\| / h)] / L_\chi(h)$. -/
theorem integral_norm_mul_kernel_div_smallBallProb {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ}
    (hK : IsOneSidedKernel K) {χ : E} {h : ℝ} (hh : 0 < h) (hL : 0 < smallBallProb P X₀ χ h) :
    (∫ ω, (‖X₀ ω - χ‖ / h) * K (‖X₀ ω - χ‖ / h) ∂P) / smallBallProb P X₀ χ h =
      kernelMomentZero K (smallBallRatio P X₀ χ h) := by
  have hsderiv : IntegrableOn (fun s ↦ s * deriv K s) (Set.Icc 0 1) volume := by
    refine hK.integrableOn_deriv_Icc.norm.mono'
      (measurable_id.mul (measurable_deriv K)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (abs_nonneg (deriv K s)) hs.2
  have hfub := fubini_smallBall_aux (P := P) (χ := χ) (Ψ := fun t ↦ t * K t)
    (ψ := fun s ↦ K s + s * deriv K s) hX₀ hh
    (fun t ht ↦ by rw [hK.1 t fun hmem ↦ ht.not_ge hmem.2, mul_zero])
    (hK.measurable.add (measurable_id.mul (measurable_deriv K)))
    (hK.2.2.2.1.integrableOn_Icc.add hsderiv)
    fun t ht ↦ by rw [one_mul]; exact hK.mul_eq_sub_intervalIntegral ht
  rw [hfub, one_mul, mul_one, sub_div, mul_div_assoc, div_self hL.ne', mul_one,
    kernelMomentZero_apply, ← integral_div]
  exact congrArg (K 1 - ·) (setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
    rw [mul_div_assoc, smallBallRatio_apply])

/-- Exact Fubini identity for
$\mathbb{E}[(\|X_0 - \chi\| / h)^2 K(\|X_0 - \chi\| / h)] / L_\chi(h)$. -/
theorem integral_sq_norm_mul_kernel_div_smallBallProb {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ}
    (hK : IsOneSidedKernel K) {χ : E} {h : ℝ} (hh : 0 < h) (hL : 0 < smallBallProb P X₀ χ h) :
    (∫ ω, (‖X₀ ω - χ‖ / h) ^ 2 * K (‖X₀ ω - χ‖ / h) ∂P) / smallBallProb P X₀ χ h =
      kernelMomentThree K (smallBallRatio P X₀ χ h) := by
  have h1 : IntegrableOn (fun s ↦ s ^ 2 * deriv K s) (Set.Icc 0 1) volume := by
    refine hK.integrableOn_deriv_Icc.norm.mono'
      ((measurable_id.pow_const 2).mul (measurable_deriv K)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_of_le_one_left (abs_nonneg (deriv K s)) (by nlinarith [hs.1, hs.2])
  have h2 : IntegrableOn (fun s ↦ 2 * s * K s) (Set.Icc 0 1) volume :=
    ((continuousOn_const.mul continuousOn_id).mul hK.2.2.2.1).integrableOn_Icc
  have hfub := fubini_smallBall_aux (P := P) (χ := χ) (Ψ := fun t ↦ t ^ 2 * K t)
    (ψ := fun s ↦ s ^ 2 * deriv K s + 2 * s * K s) hX₀ hh
    (fun t ht ↦ by rw [hK.1 t fun hmem ↦ ht.not_ge hmem.2, mul_zero])
    (((measurable_id.pow_const 2).mul (measurable_deriv K)).add
      ((measurable_const.mul measurable_id).mul hK.measurable))
    (h1.add h2) fun t ht ↦ by rw [one_pow, one_mul]; exact hK.sq_mul_eq_sub_intervalIntegral ht
  rw [hfub, one_pow, one_mul, mul_one, sub_div, mul_div_assoc, div_self hL.ne', mul_one,
    kernelMomentThree_apply, ← integral_div]
  exact congrArg (K 1 - ·) (setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
    rw [mul_div_assoc, smallBallRatio_apply])

private lemma cross_integrand_integrableOn {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {r u : ℝ} (hr : 0 < r) (hu1 : u ≤ 1) (hur : u * r ≤ 1) :
    Measurable (fun s ↦ deriv K s * K (s * r) + r * K s * deriv K (s * r)) ∧
      IntegrableOn (fun s ↦ deriv K s * K (s * r) + r * K s * deriv K (s * r))
        (Set.Icc 0 u) volume := by
  obtain ⟨B, hB0, hB⟩ := hK.deriv_bdd_Ioo
  have hψ_meas : Measurable (fun s ↦ deriv K s * K (s * r) + r * K s * deriv K (s * r)) :=
    ((measurable_deriv K).mul (hK.measurable.comp (measurable_id.mul_const r))).add
      ((measurable_const.mul hK.measurable).mul
        ((measurable_deriv K).comp (measurable_id.mul_const r)))
  refine ⟨hψ_meas, ?_⟩
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  refine Integrable.mono'
    (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 + r) * K 0 * B))
    hψ_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le hu1⟩
  have hsr_Ioo : s * r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hs.1 hr, (mul_lt_mul_of_pos_right hs.2 hr).trans_le hur⟩
  rw [Real.norm_eq_abs]
  calc |deriv K s * K (s * r) + r * K s * deriv K (s * r)|
      ≤ |deriv K s| * K (s * r) + r * K s * |deriv K (s * r)| := (abs_add_le _ _).trans
        (add_le_add (by rw [abs_mul, abs_of_nonneg (hK.nonneg _)])
          (by rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_nonneg (hK.nonneg _)]))
    _ ≤ B * K 0 + r * K 0 * B := add_le_add
        (mul_le_mul (hB s hs_Ioo) (hK.le_zero _) (hK.nonneg _) hB0)
        (mul_le_mul (mul_le_mul_of_nonneg_left (hK.le_zero _) hr.le) (hB _ hsr_Ioo)
          (abs_nonneg _) (mul_nonneg hr.le hK.pos_zero.le))
    _ = (1 + r) * K 0 * B := by ring

/-- Exact Fubini identity for $\mathbb{E}[K(\|X_0 - \chi\| / (c_1 h)) K(\|X_0 - \chi\| / (c_2 h))]
/ L_\chi(c_2 h)$ matching `kernelCrossMomentTwo`. -/
theorem integral_kernel_mul_kernel_div_smallBallProb {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ}
    (hK : IsOneSidedKernel K) {χ : E} {c₁ c₂ h : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hh : 0 < h) :
    (∫ ω, K (‖X₀ ω - χ‖ / (c₁ * h)) * K (‖X₀ ω - χ‖ / (c₂ * h)) ∂P) /
        smallBallProb P X₀ χ (c₂ * h) =
      kernelCrossMomentTwo K (smallBallRatio P X₀ χ (c₂ * h)) c₁ c₂ := by
  have hc₁0 : c₁ ≠ 0 := hc₁.ne'
  have hc₂0 : c₂ ≠ 0 := hc₂.ne'
  have hh0 : h ≠ 0 := hh.ne'
  have hr : 0 < c₂ / c₁ := div_pos hc₂ hc₁
  have hu1 : min 1 (c₁ / c₂) ≤ 1 := min_le_left _ _
  have hur : min 1 (c₁ / c₂) * (c₂ / c₁) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans_eq (by field_simp)
  obtain ⟨hψ_meas, hψ_int⟩ := cross_integrand_integrableOn hK hr hu1 hur
  have hsupp : ∀ t, min 1 (c₁ / c₂) < t → K t * K (t * (c₂ / c₁)) = 0 := by
    intro t ht
    rcases min_cases 1 (c₁ / c₂) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at ht; rw [hK.1 t fun hm ↦ ht.not_ge hm.2, zero_mul]
    · rw [hmin] at ht
      have htr : 1 < t * (c₂ / c₁) := by
        have h1 := mul_lt_mul_of_pos_right ht hr
        have h2 : (c₁ / c₂) * (c₂ / c₁) = 1 := by field_simp
        linarith
      rw [hK.1 (t * (c₂ / c₁)) fun hm ↦ htr.not_ge hm.2, mul_zero]
  have harg : ∀ ω, K (‖X₀ ω - χ‖ / (c₁ * h)) * K (‖X₀ ω - χ‖ / (c₂ * h)) =
      K (‖X₀ ω - χ‖ / (c₂ * h)) * K ((‖X₀ ω - χ‖ / (c₂ * h)) * (c₂ / c₁)) := fun ω ↦ by
    rw [mul_comm (K _)]; congr 2; field_simp
  simp_rw [harg]
  have hfub := fubini_smallBall_aux (P := P) (χ := χ) (Ψ := fun t ↦ K t * K (t * (c₂ / c₁)))
    hX₀ (mul_pos hc₂ hh) hsupp hψ_meas hψ_int
    (fun t ht ↦ hK.mul_comp_eq_sub_intervalIntegral hr hu1 hur ht)
  rw [hfub, sub_div, mul_div_assoc, kernelCrossMomentTwo_apply, ← integral_div]
  dsimp only
  rw [← smallBallRatio_apply]
  exact congrArg (_ - ·) (setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
    rw [mul_div_assoc, smallBallRatio_apply])

/-- Exact Fubini identity for $\mathbb{E}[K(\|X_0 - \chi\| / h)^2] / L_\chi(h) =
\mathrm{kernelCrossMomentTwo}\;K\;(\tau_{h,\chi})\;1\;1$. -/
theorem integral_kernel_sq_div_smallBallProb {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ}
    (hK : IsOneSidedKernel K) {χ : E} {h : ℝ} (hh : 0 < h) :
    (∫ ω, K (‖X₀ ω - χ‖ / h) ^ 2 ∂P) / smallBallProb P X₀ χ h =
      kernelCrossMomentTwo K (smallBallRatio P X₀ χ h) 1 1 := by
  simpa [sq, one_mul] using
    integral_kernel_mul_kernel_div_smallBallProb (P := P) (χ := χ) hX₀ hK zero_lt_one zero_lt_one hh

/-- Quantitative Lipschitz bound on `kernelMomentOne`, `kernelMomentZero`, and `kernelMomentThree`
in $L^1([0, 1])$. -/
theorem norm_moment_sub_le_integral_abs_smallBallRatio {K τ₁ τ₂ : ℝ → ℝ}
    (hK : IsOneSidedKernel K) (hτ₁ : IntegrableOn τ₁ (Set.Icc 0 1) volume)
    (hτ₂ : IntegrableOn τ₂ (Set.Icc 0 1) volume) :
    ∃ C ≥ 0,
      |kernelMomentOne K τ₁ - kernelMomentOne K τ₂| ≤
          C * ∫ s in Set.Icc (0 : ℝ) 1, |τ₁ s - τ₂ s| ∧
        |kernelMomentZero K τ₁ - kernelMomentZero K τ₂| ≤
          C * ∫ s in Set.Icc (0 : ℝ) 1, |τ₁ s - τ₂ s| ∧
        |kernelMomentThree K τ₁ - kernelMomentThree K τ₂| ≤
          C * ∫ s in Set.Icc (0 : ℝ) 1, |τ₁ s - τ₂ s| := by
  obtain ⟨B, hB0, hB⟩ := hK.deriv_bdd_Ioo
  let C : ℝ := 2 * K 0 + B
  have hnull : volume ({0, 1} : Set ℝ) = 0 :=
    measure_union_null (measure_singleton 0) (measure_singleton 1)
  have hbound : ∀ ψ : ℝ → ℝ, Measurable ψ → (∀ s ∈ Set.Ioo (0 : ℝ) 1, |ψ s| ≤ C) →
      |(∫ s in Set.Icc (0 : ℝ) 1, ψ s * τ₁ s) - ∫ s in Set.Icc (0 : ℝ) 1, ψ s * τ₂ s| ≤
        C * ∫ s in Set.Icc (0 : ℝ) 1, |τ₁ s - τ₂ s| := by
    intro ψ hψ hψC
    have hint_mul : ∀ τ : ℝ → ℝ, IntegrableOn τ (Set.Icc 0 1) volume →
        IntegrableOn (fun s ↦ ψ s * τ s) (Set.Icc 0 1) volume := fun τ hτ ↦ by
      refine (hτ.norm.const_mul C).mono' (hψ.aestronglyMeasurable.mul hτ.aestronglyMeasurable) ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs01 hs
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hs.1 (fun h ↦ hs01 (by simp [← h])),
          lt_of_le_of_ne hs.2 (fun h ↦ hs01 (by simp [h]))⟩
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hψC s hs_Ioo) (abs_nonneg _)
    rw [← integral_sub (hint_mul τ₁ hτ₁) (hint_mul τ₂ hτ₂)]
    have hae_le : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        |ψ s * τ₁ s - ψ s * τ₂ s| ≤ C * |τ₁ s - τ₂ s| := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs01 hs
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hs.1 (fun h ↦ hs01 (by simp [← h])),
          lt_of_le_of_ne hs.2 (fun h ↦ hs01 (by simp [h]))⟩
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hψC s hs_Ioo) (abs_nonneg _)
    calc |∫ s in Set.Icc (0 : ℝ) 1, (ψ s * τ₁ s - ψ s * τ₂ s)|
        ≤ ∫ s in Set.Icc (0 : ℝ) 1, |ψ s * τ₁ s - ψ s * τ₂ s| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm fun s ↦ ψ s * τ₁ s - ψ s * τ₂ s
      _ ≤ ∫ s in Set.Icc (0 : ℝ) 1, C * |τ₁ s - τ₂ s| :=
          integral_mono_ae ((hint_mul τ₁ hτ₁).sub (hint_mul τ₂ hτ₂)).norm
            ((hτ₁.sub hτ₂).norm.const_mul C) hae_le
      _ = C * ∫ s in Set.Icc (0 : ℝ) 1, |τ₁ s - τ₂ s| := integral_const_mul C _
  refine ⟨C, by dsimp [C]; linarith [hK.pos_zero], ?_, ?_, ?_⟩
  · rw [kernelMomentOne_apply, kernelMomentOne_apply, sub_sub_sub_cancel_left, abs_sub_comm]
    exact hbound (deriv K) (measurable_deriv K) fun s hs ↦
      (hB s hs).trans (by dsimp [C]; linarith [hK.pos_zero])
  · rw [kernelMomentZero_apply, kernelMomentZero_apply, sub_sub_sub_cancel_left, abs_sub_comm]
    exact hbound (fun s ↦ K s + s * deriv K s)
      (hK.measurable.add (measurable_id.mul (measurable_deriv K))) fun s hs ↦ by
        calc |K s + s * deriv K s|
            ≤ K s + s * |deriv K s| := (abs_add_le _ _).trans <| by
              rw [abs_of_nonneg (hK.nonneg s), abs_mul, abs_of_pos hs.1]
          _ ≤ K 0 + 1 * B := add_le_add (hK.le_zero s)
              (mul_le_mul hs.2.le (hB s hs) (abs_nonneg _) zero_le_one)
          _ ≤ C := by dsimp [C]; linarith [hK.pos_zero]
  · rw [kernelMomentThree_apply, kernelMomentThree_apply, sub_sub_sub_cancel_left, abs_sub_comm]
    exact hbound (fun s ↦ s ^ 2 * deriv K s + 2 * s * K s)
      (((measurable_id.pow_const 2).mul (measurable_deriv K)).add
        ((measurable_const.mul measurable_id).mul hK.measurable)) fun s hs ↦ by
        have hsq : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        have h2s : 2 * s * K s ≤ 2 * K 0 := by
          nlinarith [hs.1, hs.2, hK.le_zero s, hK.nonneg s]
        calc |s ^ 2 * deriv K s + 2 * s * K s|
            ≤ |s ^ 2 * deriv K s| + |2 * s * K s| := abs_add_le _ _
          _ = s ^ 2 * |deriv K s| + 2 * s * K s := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg s),
                abs_of_nonneg (mul_nonneg (by linarith [hs.1]) (hK.nonneg s))]
          _ ≤ 1 * B + 2 * K 0 := add_le_add
              (mul_le_mul hsq (hB s hs) (abs_nonneg _) zero_le_one) h2s
          _ = C := by dsimp [C]; ring

private lemma tendsto_setIntegral_mul_smallBallRatio {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → E} {χ : E}
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) {u : ℝ} (hu : u ≤ 1) {τ₀ ψ : ℝ → ℝ}
    (hψ_int : IntegrableOn ψ (Set.Icc 0 u) volume)
    (hτ : ∀ s ∈ Set.Icc 0 u, Tendsto (fun n ↦ smallBallRatio P X₀ χ (h n) s) atTop (𝓝 (τ₀ s))) :
    Tendsto (fun n ↦ ∫ s in Set.Icc 0 u, ψ s * smallBallRatio P X₀ χ (h n) s) atTop
      (𝓝 (∫ s in Set.Icc 0 u, ψ s * τ₀ s)) := by
  refine tendsto_integral_of_dominated_convergence (fun s ↦ |ψ s|)
    (fun n ↦ hψ_int.aestronglyMeasurable.mul
      (measurable_smallBallRatio P X₀ χ (hh n).le).aestronglyMeasurable.restrict)
    hψ_int.norm (fun n ↦ ?_) ?_
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact .of_forall fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (smallBallRatio_nonneg P X₀ χ (h n) s)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (smallBallRatio_le_one P X₀ χ (hh n).le (hs.2.trans hu))
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact .of_forall fun s hs ↦ tendsto_const_nhds.mul (hτ s hs)

/-- Dominated-convergence limit
$\mathbb{E}[K(\|X_0 - \chi\| / h_n)] / L_\chi(h_n) \to M_{1,\chi}$. -/
theorem tendsto_integral_kernel_div_smallBallProb {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ}
    (hK : IsOneSidedKernel K) {χ : E} {h : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h)
    {τ₀ : ℝ → ℝ}
    (hτ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (h n) s) atTop (𝓝 (τ₀ s))) :
    Tendsto (fun n ↦ (∫ ω, K (‖X₀ ω - χ‖ / h n) ∂P) / smallBallProb P X₀ χ (h n)) atTop
      (𝓝 (kernelMomentOne K τ₀)) := by
  refine (tendsto_const_nhds (x := K 1).sub
    (tendsto_setIntegral_mul_smallBallRatio hb.1 le_rfl hK.integrableOn_deriv_Icc hτ)).congr' ?_
  filter_upwards [hb.eventually_smallBallProb_pos] with n ⟨_, hL⟩
  exact (integral_kernel_div_smallBallProb (P := P) (χ := χ) hX₀ hK (hb.1 n) hL).symm

/-- Dominated-convergence limit
$\mathbb{E}[(\|X_0 - \chi\| / h_n) K(\|X_0 - \chi\| / h_n)] / L_\chi(h_n) \to M_{0,\chi}$. -/
theorem tendsto_integral_norm_mul_kernel_div_smallBallProb {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ}
    (hK : IsOneSidedKernel K) {χ : E} {h : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h)
    {τ₀ : ℝ → ℝ}
    (hτ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (h n) s) atTop (𝓝 (τ₀ s))) :
    Tendsto (fun n ↦
      (∫ ω, (‖X₀ ω - χ‖ / h n) * K (‖X₀ ω - χ‖ / h n) ∂P) / smallBallProb P X₀ χ (h n)) atTop
      (𝓝 (kernelMomentZero K τ₀)) := by
  have hsderiv : IntegrableOn (fun s ↦ s * deriv K s) (Set.Icc 0 1) volume := by
    refine hK.integrableOn_deriv_Icc.norm.mono'
      (measurable_id.mul (measurable_deriv K)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (abs_nonneg (deriv K s)) hs.2
  refine (tendsto_const_nhds (x := K 1).sub
    (tendsto_setIntegral_mul_smallBallRatio hb.1 le_rfl
      (hK.2.2.2.1.integrableOn_Icc.add hsderiv) hτ)).congr' ?_
  filter_upwards [hb.eventually_smallBallProb_pos] with n ⟨_, hL⟩
  exact (integral_norm_mul_kernel_div_smallBallProb (P := P) (χ := χ) hX₀ hK (hb.1 n) hL).symm

/-- Dominated-convergence limit
$\mathbb{E}[(\|X_0 - \chi\| / h_n)^2 K(\|X_0 - \chi\| / h_n)] / L_\chi(h_n) \to
M_{3,\chi}^{\mathrm{corr}}$. -/
theorem tendsto_integral_sq_norm_mul_kernel_div_smallBallProb {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ}
    (hK : IsOneSidedKernel K) {χ : E} {h : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h)
    {τ₀ : ℝ → ℝ}
    (hτ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (h n) s) atTop (𝓝 (τ₀ s))) :
    Tendsto (fun n ↦
      (∫ ω, (‖X₀ ω - χ‖ / h n) ^ 2 * K (‖X₀ ω - χ‖ / h n) ∂P) / smallBallProb P X₀ χ (h n))
      atTop (𝓝 (kernelMomentThree K τ₀)) := by
  have h1 : IntegrableOn (fun s ↦ s ^ 2 * deriv K s) (Set.Icc 0 1) volume := by
    refine hK.integrableOn_deriv_Icc.norm.mono'
      ((measurable_id.pow_const 2).mul (measurable_deriv K)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_of_le_one_left (abs_nonneg (deriv K s)) (by nlinarith [hs.1, hs.2])
  have h2 : IntegrableOn (fun s ↦ 2 * s * K s) (Set.Icc 0 1) volume :=
    ((continuousOn_const.mul continuousOn_id).mul hK.2.2.2.1).integrableOn_Icc
  refine (tendsto_const_nhds (x := K 1).sub
    (tendsto_setIntegral_mul_smallBallRatio hb.1 le_rfl (h1.add h2) hτ)).congr' ?_
  filter_upwards [hb.eventually_smallBallProb_pos] with n ⟨_, hL⟩
  exact (integral_sq_norm_mul_kernel_div_smallBallProb (P := P) (χ := χ) hX₀ hK (hb.1 n) hL).symm

/-- Dominated-convergence limit for cross-bandwidth kernel moments
$\mathbb{E}[K(\|X_0 - \chi\| / (c_1 h_n)) K(\|X_0 - \chi\| / (c_2 h_n))] / L_\chi(c_2 h_n) \to
M_{2, i_1, i_2, \chi}^{\mathrm{corr}}$. -/
theorem tendsto_integral_kernel_mul_kernel_div_smallBallProb {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ}
    (hK : IsOneSidedKernel K) {χ : E} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) {τ₀ : ℝ → ℝ}
    (hτ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (c₂ * h n) s) atTop (𝓝 (τ₀ s))) :
    Tendsto (fun n ↦
      (∫ ω, K (‖X₀ ω - χ‖ / (c₁ * h n)) * K (‖X₀ ω - χ‖ / (c₂ * h n)) ∂P) /
        smallBallProb P X₀ χ (c₂ * h n)) atTop (𝓝 (kernelCrossMomentTwo K τ₀ c₁ c₂)) := by
  have hc₁0 : c₁ ≠ 0 := hc₁.ne'
  have hc₂0 : c₂ ≠ 0 := hc₂.ne'
  have hr : 0 < c₂ / c₁ := div_pos hc₂ hc₁
  have hu0 : 0 ≤ min 1 (c₁ / c₂) := le_min zero_le_one (div_nonneg hc₁.le hc₂.le)
  have hu1 : min 1 (c₁ / c₂) ≤ 1 := min_le_left _ _
  have hur : min 1 (c₁ / c₂) * (c₂ / c₁) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans_eq (by field_simp)
  obtain ⟨_, hψ_int⟩ := cross_integrand_integrableOn hK hr hu1 hur
  have hbd_lim := (tendsto_const_nhds (x := K (min 1 (c₁ / c₂)) *
    K (min 1 (c₁ / c₂) * (c₂ / c₁)))).mul (hτ (min 1 (c₁ / c₂)) ⟨hu0, hu1⟩)
  have hint_lim := tendsto_setIntegral_mul_smallBallRatio (fun n ↦ mul_pos hc₂ (hh n)) hu1 hψ_int
    fun s hs ↦ hτ s ⟨hs.1, hs.2.trans hu1⟩
  exact (hbd_lim.sub hint_lim).congr fun n ↦
    (integral_kernel_mul_kernel_div_smallBallProb (P := P) (χ := χ) hX₀ hK hc₁ hc₂ (hh n)).symm

/-- Lower bound $\mathbb{E}[K(\|X_0 - \chi\| / h)] \ge K(1) L_\chi(h)$ and upper bounds
$\mathbb{E}[K(\|X_0 - \chi\| / h)] \le K(0) L_\chi(h)$ and
$\mathbb{E}[K(\|X_0 - \chi\| / h)^2] \le K(0)^2 L_\chi(h)$. -/
theorem integral_kernel_bounds_smallBallProb {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ}
    (hK : IsOneSidedKernel K) {χ : E} {h : ℝ} (hh : 0 < h) :
    K 1 * smallBallProb P X₀ χ h ≤ ∫ ω, K (‖X₀ ω - χ‖ / h) ∂P ∧
      ∫ ω, K (‖X₀ ω - χ‖ / h) ∂P ≤ K 0 * smallBallProb P X₀ χ h ∧
      ∫ ω, K (‖X₀ ω - χ‖ / h) ^ 2 ∂P ≤ K 0 ^ 2 * smallBallProb P X₀ χ h := by
  let A : Set Ω := {ω | ‖X₀ ω - χ‖ ≤ h}
  have hA_meas : MeasurableSet A :=
    measurableSet_le ((continuous_sub_right χ).norm.measurable.comp hX₀) measurable_const
  have h_mem : ∀ ω, ω ∈ A ↔ ‖X₀ ω - χ‖ / h ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦
    ⟨fun hω ↦ ⟨div_nonneg (norm_nonneg _) hh.le, (div_le_one hh).mpr hω⟩,
      fun hm ↦ (div_le_one hh).mp hm.2⟩
  have hN : Measurable (fun ω ↦ ‖X₀ ω - χ‖ / h) :=
    ((continuous_sub_right χ).norm.measurable.comp hX₀).div_const h
  have hK_int : Integrable (fun ω ↦ K (‖X₀ ω - χ‖ / h)) P :=
    Integrable.of_bound (hK.measurable.comp hN).aestronglyMeasurable (K 0)
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
  have hK2_int : Integrable (fun ω ↦ K (‖X₀ ω - χ‖ / h) ^ 2) P :=
    Integrable.of_bound ((hK.measurable.pow_const 2).comp hN).aestronglyMeasurable (K 0 ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hK.nonneg _) (hK.le_zero _) 2)
  have hconst : ∀ c : ℝ, ∫ ω in A, c ∂P = c * smallBallProb P X₀ χ h := fun c ↦ by
    rw [setIntegral_const, smul_eq_mul, mul_comm, smallBallProb_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hconst (K 1), ← integral_indicator hA_meas]
    exact integral_mono ((integrable_const (K 1)).indicator hA_meas) hK_int fun ω ↦ by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]; exact (hK.bounds_on_Icc ((h_mem ω).mp hω)).1
      · rw [Set.indicator_of_notMem hω]; exact hK.nonneg _
  · rw [← hconst (K 0), ← integral_indicator hA_meas]
    exact integral_mono hK_int ((integrable_const (K 0)).indicator hA_meas) fun ω ↦ by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]; exact (hK.bounds_on_Icc ((h_mem ω).mp hω)).2
      · rw [Set.indicator_of_notMem hω, hK.1 _ fun hm ↦ hω ((h_mem ω).mpr hm)]
  · rw [← hconst (K 0 ^ 2), ← integral_indicator hA_meas]
    exact integral_mono hK2_int ((integrable_const (K 0 ^ 2)).indicator hA_meas) fun ω ↦ by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        exact pow_le_pow_left₀ (hK.nonneg _) (hK.bounds_on_Icc ((h_mem ω).mp hω)).2 2
      · rw [Set.indicator_of_notMem hω, hK.1 _ fun hm ↦ hω ((h_mem ω).mpr hm),
          zero_pow two_ne_zero]

/-- Exponential Bernstein concentration for the kernel denominator event
$\{\sum_{k < m} K(\|X_k - \chi\| / h) \le \frac{1}{2} m \mathbb{E}[K(\|X_0 - \chi\| / h)]\}$. -/
theorem prob_sum_kernel_le_half_mean_le {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {X : Fin m → Ω → E} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : iIndepFun X P) {X₀ : Ω → E} (hX₀ : Measurable X₀)
    (hX_id : ∀ k, IdentDistrib (X k) X₀ P P) {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    {χ : E} {h : ℝ} (hh : 0 < h) :
    P.real {ω | ∑ k : Fin m, K (‖X k ω - χ‖ / h) ≤
        (m : ℝ) * (∫ ω', K (‖X₀ ω' - χ‖ / h) ∂P) / 2} ≤
      Real.exp (-(K 1 ^ 2 / (8 * (K 0 ^ 2 + K 0 * K 1 / 6))) *
        ((m : ℝ) * smallBallProb P X₀ χ h)) := by
  let g : E → ℝ := fun x ↦ K (‖x - χ‖ / h)
  have hg_meas : Measurable g :=
    hK.measurable.comp (((continuous_sub_right χ).norm.measurable).div_const h)
  let μK : ℝ := ∫ ω, g (X₀ ω) ∂P
  have hμ_bds := integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK hh
  have hμ_le_K0 : μK ≤ K 0 := hμ_bds.2.1.trans
    (mul_le_of_le_one_right hK.pos_zero.le (smallBallProb_le_one P X₀ χ h))
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [smallBallProb_apply]
  rcases (smallBallProb_nonneg P X₀ χ h).eq_or_lt with hL0 | hL
  · rw [← hL0, mul_zero, mul_zero, Real.exp_zero]; exact measureReal_le_one
  let Z : Fin m → Ω → ℝ := fun k ω ↦ μK - g (X k ω)
  have hZ_indep : iIndepFun Z P :=
    hX_indep.comp (fun _ x ↦ μK - g x) fun _ ↦ measurable_const.sub hg_meas
  have hgk_eq : ∀ k : Fin m, ∫ ω, g (X k ω) ∂P = μK := fun k ↦
    (hX_id k).comp hg_meas |>.integral_eq
  have hgk2_eq : ∀ k : Fin m, ∫ ω, g (X k ω) ^ 2 ∂P = ∫ ω, g (X₀ ω) ^ 2 ∂P := fun k ↦
    (hX_id k).comp (hg_meas.pow_const 2) |>.integral_eq
  have hgi : ∀ k : Fin m, Integrable (fun ω ↦ g (X k ω)) P := fun k ↦
    Integrable.of_bound (hg_meas.comp (hX_meas k)).aestronglyMeasurable (K 0)
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hK.nonneg _)]; exact hK.le_zero _)
  have hZ_L2 : ∀ k ∈ (Finset.univ : Finset (Fin m)), MemLp (Z k) 2 P := fun k _ ↦
    MemLp.of_bound ((measurable_const.sub (hg_meas.comp (hX_meas k))).aestronglyMeasurable)
      (K 0) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr
          ⟨by linarith [hK.le_zero (‖X k ω - χ‖ / h),
            (mul_nonneg hK.2.2.1.le hL.le).trans hμ_bds.1],
           by linarith [hK.nonneg (‖X k ω - χ‖ / h)]⟩)
  have hZ_mean : ∀ k ∈ (Finset.univ : Finset (Fin m)), P[Z k] = 0 := fun k _ ↦ by
    rw [show Z k = fun ω ↦ μK - g (X k ω) from rfl, integral_sub (integrable_const μK) (hgi k),
      integral_const, probReal_univ, one_smul, hgk_eq k, sub_self]
  have hZ_le : ∀ k ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ ω ∂P, Z k ω ≤ K 0 := fun k _ ↦
    .of_forall fun ω ↦ by dsimp [Z]; linarith [hK.nonneg (‖X k ω - χ‖ / h)]
  let ε : ℝ := (m : ℝ) * μK / 2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hμ_pos : 0 < μK := (mul_pos hK.2.2.1 hL).trans_le hμ_bds.1
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hbern := hZ_indep.measureReal_sum_ge_le_of_ae_le (s := Finset.univ) (b := K 0) (ε := ε)
    hZ_L2 hZ_mean hZ_le hε_pos.le
  have hevent : {ω | ∑ k : Fin m, g (X k ω) ≤ (m : ℝ) * μK / 2} =
      {ω | ε ≤ ∑ k ∈ (Finset.univ : Finset (Fin m)), Z k ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Z, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ε]
    constructor <;> intro h1 <;> linarith
  have hv_le : ∑ k ∈ (Finset.univ : Finset (Fin m)), ∫ ω, Z k ω ^ 2 ∂P ≤
      (m : ℝ) * K 0 ^ 2 * smallBallProb P X₀ χ h := by
    have hk_sq : ∀ k : Fin m, ∫ ω, Z k ω ^ 2 ∂P ≤ K 0 ^ 2 * smallBallProb P X₀ χ h := fun k ↦ by
      have hgi2 : Integrable (fun ω ↦ g (X k ω) ^ 2) P :=
        Integrable.of_bound ((hg_meas.pow_const 2).comp (hX_meas k)).aestronglyMeasurable
          (K 0 ^ 2) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (hK.nonneg _) (hK.le_zero _) 2)
      have hlin : Integrable (fun ω ↦ 2 * μK * g (X k ω) - μK ^ 2) P :=
        ((hgi k).const_mul (2 * μK)).sub (integrable_const (μK ^ 2))
      have hlin_val : ∫ ω, (2 * μK * g (X k ω) - μK ^ 2) ∂P = μK ^ 2 := by
        rw [integral_sub ((hgi k).const_mul _) (integrable_const _), integral_const_mul, hgk_eq k,
          integral_const, probReal_univ, one_smul]; ring
      have hexp : (fun ω ↦ Z k ω ^ 2) = fun ω ↦ g (X k ω) ^ 2 - (2 * μK * g (X k ω) - μK ^ 2) := by
        ext ω; dsimp [Z]; ring
      rw [hexp, integral_sub hgi2 hlin, hlin_val, hgk2_eq k]
      linarith [sq_nonneg μK, hμ_bds.2.2]
    exact (Finset.sum_le_sum fun k _ ↦ hk_sq k).trans_eq (by simp [mul_assoc])
  rw [show {ω | ∑ k : Fin m, K (‖X k ω - χ‖ / h) ≤ (m : ℝ) * (∫ ω', K (‖X₀ ω' - χ‖ / h) ∂P) / 2} =
    {ω | ∑ k : Fin m, g (X k ω) ≤ (m : ℝ) * μK / 2} from rfl, hevent]
  refine hbern.trans (Real.exp_le_exp.mpr ?_)
  set L := smallBallProb P X₀ χ h
  set v := ∑ k ∈ (Finset.univ : Finset (Fin m)), ∫ ω, Z k ω ^ 2 ∂P
  set a := (m : ℝ) * (K 1 * L) / 2
  have hv_nonneg : 0 ≤ v := Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hK0_pos : 0 < K 0 := hK.pos_zero
  have hK1_pos : 0 < K 1 := hK.2.2.1
  have ha_pos : 0 < a := by positivity
  have hε_low : a ≤ ε := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hμ_bds.1 hm_pos.le) two_pos.le
  have hden1 : 0 < 2 * (v + K 0 * ε / 3) := by positivity
  have hden_a : 0 < 2 * ((m : ℝ) * K 0 ^ 2 * L + K 0 * a / 3) := by positivity
  rw [neg_div, neg_mul, neg_le_neg_iff]
  have hstep1 : a ^ 2 / (2 * ((m : ℝ) * K 0 ^ 2 * L + K 0 * a / 3)) ≤
      ε ^ 2 / (2 * (v + K 0 * ε / 3)) := by
    rw [div_le_div_iff₀ hden_a hden1]
    have h1 : a ^ 2 * v ≤ ε ^ 2 * ((m : ℝ) * K 0 ^ 2 * L) :=
      mul_le_mul (pow_le_pow_left₀ ha_pos.le hε_low 2) hv_le hv_nonneg (sq_nonneg ε)
    have h2 : a * ε * K 0 * (ε - a) ≥ 0 :=
      mul_nonneg (mul_nonneg (mul_nonneg ha_pos.le hε_pos.le) hK0_pos.le) (sub_nonneg.mpr hε_low)
    linarith
  refine le_trans (le_of_eq ?_) hstep1
  dsimp only [a]; field_simp; ring

end MomentAsymptotics

end Papers.arxiv_2511_16389
