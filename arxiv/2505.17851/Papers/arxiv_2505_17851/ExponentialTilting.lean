module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanglei Song, Berkan Dulek, Sinan Gezici,
   "Optimal Decision Rules for Composite Binary Hypothesis Testing under Neyman-Pearson
   Framework", arXiv:2505.17851, https://arxiv.org/abs/2505.17851. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Moments.Tilted

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Exponential Tilting, Variance Comparison, and Quasiconvexity

This module formalizes the analytic, variance-comparison, and moment-tilting lemmas used to
derive two-sided sufficient-statistic interval decision rules for single-parameter exponential
families (`arXiv:2505.17851v1`) under standard Lean axioms:

1. **Strict variance comparison**: `variance_sub_variance_eq_integral_mul_sub`,
   `variance_lt_of_mem_Icc_of_not_ae_mem_pair`, `variance_lt_of_mem_Icc_of_mem_compl_Ioo`, and
   `variance_lt_of_supported_Icc_and_outside` showing that a random variable almost surely in
   $[a, b]$ has strictly smaller variance than an equal-mean square-integrable variable supported
   on $(-\infty, a] \cup [b, \infty)$ when at least one is not concentrated on $\{a, b\}$.
2. **Analytic root uniqueness and strict quasiconvexity**:
   `subsingleton_roots_of_differentiable_deriv_pos`, `subsingleton_roots_of_analytic_deriv_pos`,
   `strictQuasiconvex_of_analytic_deriv_snd_pos`, and `exists_ereal_bounds_of_strictQuasiconvex`,
   showing that an analytic function whose derivative has strictly positive derivative at every
   critical point is strictly quasiconvex and admits extended-real sublevel endpoints $\ell \le u$.
3. **Exponential tilting change of measure**: `integrableExpSet_id_eq_univ_of_bounded`,
   `support_tilted_mul_eq`, and `tilted_bounded_same_support_and_cgf_derivs` characterizing
   bounded-support exponential tilts via `Measure.tilted`, mutual absolute continuity, support
   invariance, and cumulant-generating-function derivatives.

## Source correspondence

Corresponds to `arXiv_SongDulekGezici.tex` (`arXiv:2505.17851v1`):
- `\label{lemma:compare_variance}` — `variance_sub_variance_eq_integral_mul_sub`,
  `variance_lt_of_mem_Icc_of_not_ae_mem_pair`, `variance_lt_of_mem_Icc_of_mem_compl_Ioo`,
  `variance_lt_of_supported_Icc_and_outside`
- `\label{lemma:roots}` — `subsingleton_roots_of_differentiable_deriv_pos`,
  `subsingleton_roots_of_analytic_deriv_pos`, `strictQuasiconvex_of_analytic_deriv_snd_pos`,
  `exists_ereal_bounds_of_strictQuasiconvex`
- `\label{lemma:change_of_measure}` — `integrableExpSet_id_eq_univ_of_bounded`,
  `support_tilted_mul_eq`, `tilted_bounded_same_support_and_cgf_derivs`
-/

public section

namespace Papers.arxiv_2505_17851

open MeasureTheory ProbabilityTheory Set Filter Topology

/-! ### 1. Strict Variance Comparison -/

private lemma integral_sub_mul_sub_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (a b : ℝ) {X : Ω → ℝ}
    (hX_lp : MemLp X 2 P) :
    ∫ ω, (X ω - a) * (X ω - b) ∂P =
      (∫ ω, X ω ^ 2 ∂P) - (a + b) * (∫ ω, X ω ∂P) + a * b := by
  have hX_sq : Integrable (fun ω ↦ X ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hX_lp.aestronglyMeasurable).mp hX_lp
  have hX_int : Integrable X P := hX_lp.integrable one_le_two
  have h_eq : (fun ω ↦ (X ω - a) * (X ω - b)) =
      fun ω ↦ (X ω ^ 2 - (a + b) * X ω) + a * b := by ext ω; ring
  have h1 : Integrable (fun ω ↦ X ω ^ 2 - (a + b) * X ω) P :=
    hX_sq.sub (hX_int.const_mul (a + b))
  rw [h_eq, integral_add h1 (integrable_const (a * b)),
    integral_sub hX_sq (hX_int.const_mul (a + b)), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Quadratic-difference variance identity for two equal-mean square-integrable random
variables: `variance V P₂ - variance U P₁ = ∫ (V - a)(V - b) ∂P₂ - ∫ (U - a)(U - b) ∂P₁`. -/
theorem variance_sub_variance_eq_integral_mul_sub
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (a b : ℝ) {U : Ω₁ → ℝ} {V : Ω₂ → ℝ}
    (hU_lp : MemLp U 2 P₁) (hV_lp : MemLp V 2 P₂)
    (hmean_eq : ∫ ω, U ω ∂P₁ = ∫ ω, V ω ∂P₂) :
    variance V P₂ - variance U P₁ =
      ∫ ω, (V ω - a) * (V ω - b) ∂P₂ - ∫ ω, (U ω - a) * (U ω - b) ∂P₁ := by
  rw [integral_sub_mul_sub_eq a b hV_lp, integral_sub_mul_sub_eq a b hU_lp,
    variance_eq_sub hV_lp, variance_eq_sub hU_lp, ← hmean_eq]
  change (∫ ω, V ω ^ 2 ∂P₂) - (∫ ω, U ω ∂P₁) ^ 2 -
      ((∫ ω, U ω ^ 2 ∂P₁) - (∫ ω, U ω ∂P₁) ^ 2) =
    (∫ ω, V ω ^ 2 ∂P₂) - (a + b) * (∫ ω, U ω ∂P₁) + a * b -
      ((∫ ω, U ω ^ 2 ∂P₁) - (a + b) * (∫ ω, U ω ∂P₁) + a * b)
  ring

/-- Endpoint-sensitive strict variance comparison: if `U` takes values in `[a, b]` almost surely,
`V` takes values in `(-∞, a] ∪ [b, ∞)` almost surely with `MemLp V 2 P₂` and equal mean, and at
least one of `U` or `V` is not almost surely concentrated on `{a, b}`, then
`variance U P₁ < variance V P₂`. -/
theorem variance_lt_of_mem_Icc_of_not_ae_mem_pair
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {a b : ℝ} (hab : a ≤ b)
    {U : Ω₁ → ℝ} (hU_meas : AEMeasurable U P₁)
    {V : Ω₂ → ℝ} (hV_lp : MemLp V 2 P₂)
    (hU_mem : ∀ᵐ ω ∂P₁, U ω ∈ Icc a b)
    (hV_mem : ∀ᵐ ω ∂P₂, V ω ≤ a ∨ b ≤ V ω)
    (hnot_pair : (¬ ∀ᵐ ω ∂P₁, U ω = a ∨ U ω = b) ∨
      (¬ ∀ᵐ ω ∂P₂, V ω = a ∨ V ω = b))
    (hmean_eq : ∫ ω, U ω ∂P₁ = ∫ ω, V ω ∂P₂) :
    variance U P₁ < variance V P₂ := by
  have hU_lp : MemLp U 2 P₁ := by
    refine MemLp.of_bound hU_meas.aestronglyMeasurable (max |a| |b|) ?_
    filter_upwards [hU_mem] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hω.1),
      hω.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  have hU_sq : Integrable (fun ω ↦ U ω ^ 2) P₁ :=
    (memLp_two_iff_integrable_sq hU_lp.aestronglyMeasurable).mp hU_lp
  have hU_int : Integrable U P₁ := hU_lp.integrable one_le_two
  have hV_sq : Integrable (fun ω ↦ V ω ^ 2) P₂ :=
    (memLp_two_iff_integrable_sq hV_lp.aestronglyMeasurable).mp hV_lp
  have hV_int : Integrable V P₂ := hV_lp.integrable one_le_two
  let g₁ : Ω₁ → ℝ := fun ω ↦ -((U ω - a) * (U ω - b))
  let g₂ : Ω₂ → ℝ := fun ω ↦ (V ω - a) * (V ω - b)
  have hg₁_eq : g₁ = fun ω ↦ -U ω ^ 2 + (a + b) * U ω - a * b := by ext ω; dsimp [g₁]; ring
  have hg₂_eq : g₂ = fun ω ↦ V ω ^ 2 - (a + b) * V ω + a * b := by ext ω; dsimp [g₂]; ring
  have hg₁_int : Integrable g₁ P₁ := by
    rw [hg₁_eq]
    exact ((hU_sq.neg.add (hU_int.const_mul (a + b))).sub (integrable_const (a * b)))
  have hg₂_int : Integrable g₂ P₂ := by
    rw [hg₂_eq]
    exact ((hV_sq.sub (hV_int.const_mul (a + b))).add (integrable_const (a * b)))
  have hg₁_nn : 0 ≤ᵐ[P₁] g₁ := by
    filter_upwards [hU_mem] with ω hω
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hω.1)
      (sub_nonpos.mpr hω.2))
  have hg₂_nn : 0 ≤ᵐ[P₂] g₂ := by
    filter_upwards [hV_mem] with ω hω
    rcases hω with hVa | hbV
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hVa)
        (sub_nonpos.mpr (hVa.trans hab))
    · exact mul_nonneg (sub_nonneg.mpr (hab.trans hbV)) (sub_nonneg.mpr hbV)
  have hint₁_nn : 0 ≤ ∫ ω, g₁ ω ∂P₁ := integral_nonneg_of_ae hg₁_nn
  have hint₂_nn : 0 ≤ ∫ ω, g₂ ω ∂P₂ := integral_nonneg_of_ae hg₂_nn
  have hdiff_eq : variance V P₂ - variance U P₁ = ∫ ω, g₂ ω ∂P₂ + ∫ ω, g₁ ω ∂P₁ := by
    rw [variance_sub_variance_eq_integral_mul_sub a b hU_lp hV_lp hmean_eq]
    have hneg : ∫ ω, g₁ ω ∂P₁ = -∫ ω, (U ω - a) * (U ω - b) ∂P₁ := integral_neg _
    linarith
  rcases hnot_pair with hU_not | hV_not
  · have hsupp₁ : Function.support g₁ = {ω | ¬ (U ω = a ∨ U ω = b)} := by
      ext ω
      dsimp [g₁]
      simp [sub_eq_zero, not_or]
    have hpos₁ : 0 < P₁ (Function.support g₁) := by
      rw [hsupp₁, pos_iff_ne_zero]
      exact fun h0 ↦ hU_not (ae_iff.mpr h0)
    have hg₁_pos : 0 < ∫ ω, g₁ ω ∂P₁ :=
      (integral_pos_iff_support_of_nonneg_ae hg₁_nn hg₁_int).mpr hpos₁
    linarith
  · have hsupp₂ : Function.support g₂ = {ω | ¬ (V ω = a ∨ V ω = b)} := by
      ext ω
      dsimp [g₂]
      simp [sub_eq_zero, not_or]
    have hpos₂ : 0 < P₂ (Function.support g₂) := by
      rw [hsupp₂, pos_iff_ne_zero]
      exact fun h0 ↦ hV_not (ae_iff.mpr h0)
    have hg₂_pos : 0 < ∫ ω, g₂ ω ∂P₂ :=
      (integral_pos_iff_support_of_nonneg_ae hg₂_nn hg₂_int).mpr hpos₂
    linarith

/-- Strict variance comparison for a random variable `U` almost surely in `[a, b]` against an
equal-mean square-integrable random variable `V` almost surely outside `(a, b)` with positive
tail probability outside `[a, b]`. -/
theorem variance_lt_of_mem_Icc_of_mem_compl_Ioo
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {a b : ℝ} (hab : a < b) {U : Ω₁ → ℝ} (hU_meas : AEMeasurable U P₁)
    {V : Ω₂ → ℝ} (hV_lp : MemLp V 2 P₂) (hU_mem : ∀ᵐ ω ∂P₁, U ω ∈ Icc a b)
    (hV_mem : ∀ᵐ ω ∂P₂, V ω ≤ a ∨ b ≤ V ω)
    (hV_pos : 0 < P₂.real {ω | V ω < a} + P₂.real {ω | b < V ω})
    (hmean_eq : ∫ ω, U ω ∂P₁ = ∫ ω, V ω ∂P₂)
    (hmean_mem : ∫ ω, U ω ∂P₁ ∈ Ioo a b) :
    variance U P₁ < variance V P₂ := by
  let m : ℝ := ∫ ω, U ω ∂P₁
  have hU_var : variance U P₁ ≤ (b - m) * (m - a) := variance_le_sub_mul_sub hU_mem hU_meas
  let V' : Ω₂ → ℝ := hV_lp.aestronglyMeasurable.mk V
  have hVV' : V =ᵐ[P₂] V' := hV_lp.aestronglyMeasurable.ae_eq_mk
  have hV'_meas : Measurable V' := hV_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hV'_lp : MemLp V' 2 P₂ := hV_lp.ae_eq hVV'
  have hV'_sq_int : Integrable (fun ω ↦ V' ω ^ 2) P₂ :=
    (memLp_two_iff_integrable_sq hV'_lp.aestronglyMeasurable).mp hV'_lp
  have hV'_int : Integrable V' P₂ := hV'_lp.integrable one_le_two
  have hm_eq : ∫ ω, V' ω ∂P₂ = m := (integral_congr_ae hVV'.symm).trans hmean_eq.symm
  have hV'_mem : ∀ᵐ ω ∂P₂, V' ω ≤ a ∨ b ≤ V' ω := by
    filter_upwards [hV_mem, hVV'] with ω hω h_eq; rwa [← h_eq]
  let A₀ : Set Ω₂ := {ω | V' ω ≤ a}
  let A₁ : Set Ω₂ := {ω | b ≤ V' ω}
  have hA₀ : MeasurableSet A₀ := hV'_meas measurableSet_Iic
  have hA₁ : MeasurableSet A₁ := hV'_meas measurableSet_Ici
  have hdisj : Disjoint A₀ A₁ := Set.disjoint_left.mpr fun _ h0 h1 ↦ not_lt_of_ge (h1.trans h0) hab
  have hcover : P₂ (A₀ ∪ A₁)ᶜ = 0 :=
    ae_iff.mp (hV'_mem.mono fun ω hω ↦ by simpa [A₀, A₁] using hω)
  have hq_sum : P₂.real A₀ + P₂.real A₁ = 1 := by
    rw [← measureReal_union hdisj hA₁]
    have hcompl : P₂.real (A₀ ∪ A₁)ᶜ = 0 := by rw [measureReal_def, hcover, ENNReal.toReal_zero]
    linarith [probReal_compl_eq_one_sub (μ := P₂) (hA₀.union hA₁)]
  have hq₀_pos : 0 < P₂.real A₀ := by
    by_contra hle
    have h0 : P₂ A₀ = 0 :=
      (measureReal_eq_zero_iff (μ := P₂)).mp (le_antisymm (not_lt.mp hle) measureReal_nonneg)
    have h0' : ∀ᵐ ω ∂P₂, ¬ V' ω ≤ a := ae_iff.mpr (by simpa [A₀] using h0)
    have h_ae_ge : ∀ᵐ ω ∂P₂, b ≤ V' ω := by
      filter_upwards [hV'_mem, h0'] with ω hω hn0
      exact hω.resolve_left hn0
    have h_le : b ≤ m := by
      rw [← hm_eq]
      simpa using integral_mono_ae (integrable_const b) hV'_int h_ae_ge
    exact (not_le_of_gt hmean_mem.2) h_le
  have hq₁_pos : 0 < P₂.real A₁ := by
    by_contra hle
    have h1 : P₂ A₁ = 0 :=
      (measureReal_eq_zero_iff (μ := P₂)).mp (le_antisymm (not_lt.mp hle) measureReal_nonneg)
    have h1' : ∀ᵐ ω ∂P₂, ¬ b ≤ V' ω := ae_iff.mpr (by simpa [A₁] using h1)
    have h_ae_le : ∀ᵐ ω ∂P₂, V' ω ≤ a := by
      filter_upwards [hV'_mem, h1'] with ω hω hn1
      exact hω.resolve_right hn1
    have h_le : m ≤ a := by
      rw [← hm_eq]
      simpa using integral_mono_ae hV'_int (integrable_const a) h_ae_le
    exact (not_le_of_gt hmean_mem.1) h_le
  let q₀ : ℝ := P₂.real A₀
  let q₁ : ℝ := P₂.real A₁
  let t₀ : ℝ := (∫ ω in A₀, V' ω ∂P₂) / q₀
  let t₁ : ℝ := (∫ ω in A₁, V' ω ∂P₂) / q₁
  have ht₀_mul : q₀ * t₀ = ∫ ω in A₀, V' ω ∂P₂ := mul_div_cancel₀ _ hq₀_pos.ne'
  have ht₁_mul : q₁ * t₁ = ∫ ω in A₁, V' ω ∂P₂ := mul_div_cancel₀ _ hq₁_pos.ne'
  have hm_split : q₀ * t₀ + q₁ * t₁ = m := by
    rw [ht₀_mul, ht₁_mul, ← setIntegral_union hdisj hA₁ hV'_int.integrableOn hV'_int.integrableOn]
    have h_split := integral_add_compl (hA₀.union hA₁) hV'_int
    rw [Measure.restrict_eq_zero.mpr hcover, integral_zero_measure, add_zero] at h_split
    exact h_split.trans hm_eq
  have ht₀_le : t₀ ≤ a := by
    have h_int : ∫ ω in A₀, V' ω ∂P₂ ≤ ∫ _ in A₀, a ∂P₂ :=
      setIntegral_mono_on hV'_int.integrableOn integrableOn_const hA₀ fun _ hω ↦ hω
    rw [setIntegral_const, smul_eq_mul] at h_int
    exact (div_le_iff₀' hq₀_pos).mpr h_int
  have hb_le_t₁ : b ≤ t₁ := by
    have h_int : ∫ _ in A₁, b ∂P₂ ≤ ∫ ω in A₁, V' ω ∂P₂ :=
      setIntegral_mono_on integrableOn_const hV'_int.integrableOn hA₁ fun _ hω ↦ hω
    rw [setIntegral_const, smul_eq_mul] at h_int
    exact (le_div_iff₀' hq₁_pos).mpr h_int
  have hjensen₀ : q₀ * t₀ ^ 2 ≤ ∫ ω in A₀, V' ω ^ 2 ∂P₂ := by
    have h_nn : 0 ≤ ∫ ω in A₀, (V' ω - t₀) ^ 2 ∂P₂ :=
      setIntegral_nonneg hA₀ fun _ _ ↦ sq_nonneg _
    have h_eq : (fun ω ↦ (V' ω - t₀) ^ 2) = fun ω ↦ (V' ω ^ 2 - (2 * t₀) * V' ω) + t₀ ^ 2 := by
      ext ω; ring
    have h1 : IntegrableOn (fun ω ↦ V' ω ^ 2 - (2 * t₀) * V' ω) A₀ P₂ :=
      hV'_sq_int.integrableOn.sub (hV'_int.integrableOn.const_mul (2 * t₀))
    rw [h_eq, integral_add h1 integrableOn_const,
      integral_sub hV'_sq_int.integrableOn (hV'_int.integrableOn.const_mul (2 * t₀)),
      integral_const_mul, setIntegral_const, smul_eq_mul, ← ht₀_mul] at h_nn
    linarith
  have hjensen₁ : q₁ * t₁ ^ 2 ≤ ∫ ω in A₁, V' ω ^ 2 ∂P₂ := by
    have h_nn : 0 ≤ ∫ ω in A₁, (V' ω - t₁) ^ 2 ∂P₂ :=
      setIntegral_nonneg hA₁ fun _ _ ↦ sq_nonneg _
    have h_eq : (fun ω ↦ (V' ω - t₁) ^ 2) = fun ω ↦ (V' ω ^ 2 - (2 * t₁) * V' ω) + t₁ ^ 2 := by
      ext ω; ring
    have h1 : IntegrableOn (fun ω ↦ V' ω ^ 2 - (2 * t₁) * V' ω) A₁ P₂ :=
      hV'_sq_int.integrableOn.sub (hV'_int.integrableOn.const_mul (2 * t₁))
    rw [h_eq, integral_add h1 integrableOn_const,
      integral_sub hV'_sq_int.integrableOn (hV'_int.integrableOn.const_mul (2 * t₁)),
      integral_const_mul, setIntegral_const, smul_eq_mul, ← ht₁_mul] at h_nn
    linarith
  have hsq_split : q₀ * t₀ ^ 2 + q₁ * t₁ ^ 2 ≤ ∫ ω, V' ω ^ 2 ∂P₂ := by
    have h_sum := add_le_add hjensen₀ hjensen₁
    rw [← setIntegral_union hdisj hA₁ hV'_sq_int.integrableOn hV'_sq_int.integrableOn] at h_sum
    have h_split := integral_add_compl (hA₀.union hA₁) hV'_sq_int
    rw [Measure.restrict_eq_zero.mpr hcover, integral_zero_measure, add_zero] at h_split
    linarith
  have h_gap_pos : 0 < q₀ * (t₀ - a) * (t₀ - b) + q₁ * (t₁ - a) * (t₁ - b) := by
    have h0_nn : 0 ≤ q₀ * (t₀ - a) * (t₀ - b) :=
      mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hq₀_pos.le (sub_nonpos.mpr ht₀_le))
        (sub_nonpos.mpr (ht₀_le.trans hab.le))
    have h1_nn : 0 ≤ q₁ * (t₁ - a) * (t₁ - b) :=
      mul_nonneg (mul_nonneg hq₁_pos.le (sub_nonneg.mpr (hab.le.trans hb_le_t₁)))
        (sub_nonneg.mpr hb_le_t₁)
    have hsplit_pos : 0 < P₂.real {ω | V ω < a} ∨ 0 < P₂.real {ω | b < V ω} := by
      rcases le_or_gt (P₂.real {ω | V ω < a}) 0 with hle | hlt
      · exact Or.inr (by linarith)
      · exact Or.inl hlt
    rcases hsplit_pos with hlt_a | hgt_b
    · have hmeas_eq : P₂ {ω | V ω < a} = P₂ {ω | V' ω < a} :=
        measure_congr (hVV'.mono fun ω hω ↦ by simp [hω])
      have hne0 : P₂ (Function.support (fun ω ↦ a - V' ω) ∩ A₀) ≠ 0 := by
        have hsub : {ω | V' ω < a} ⊆ Function.support (fun ω ↦ a - V' ω) ∩ A₀ := by
          intro ω hω
          have hω' : V' ω < a := hω
          exact ⟨sub_ne_zero.mpr hω'.ne', hω'.le⟩
        intro h0
        have hlt0 : P₂.real {ω | V ω < a} = 0 := by
          rw [measureReal_def, hmeas_eq, measure_mono_null hsub h0, ENNReal.toReal_zero]
        linarith
      have h_int_pos : 0 < ∫ ω in A₀, (a - V' ω) ∂P₂ := by
        refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
          (IntegrableOn.sub integrableOn_const hV'_int.integrableOn)).mpr
          (pos_iff_ne_zero.mpr hne0)
        filter_upwards [ae_restrict_mem hA₀] with ω hω
        exact sub_nonneg.mpr hω
      rw [integral_sub integrableOn_const hV'_int.integrableOn, setIntegral_const,
        smul_eq_mul, ← ht₀_mul] at h_int_pos
      have ht₀_lt : t₀ < a := by nlinarith
      have h0_pos : 0 < q₀ * (t₀ - a) * (t₀ - b) :=
        mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hq₀_pos (sub_neg.mpr ht₀_lt))
          (sub_neg.mpr (ht₀_lt.trans hab))
      linarith
    · have hmeas_eq : P₂ {ω | b < V ω} = P₂ {ω | b < V' ω} :=
        measure_congr (hVV'.mono fun ω hω ↦ by simp [hω])
      have hne0 : P₂ (Function.support (fun ω ↦ V' ω - b) ∩ A₁) ≠ 0 := by
        have hsub : {ω | b < V' ω} ⊆ Function.support (fun ω ↦ V' ω - b) ∩ A₁ := by
          intro ω hω
          have hω' : b < V' ω := hω
          exact ⟨sub_ne_zero.mpr hω'.ne', hω'.le⟩
        intro h0
        have hgt0 : P₂.real {ω | b < V ω} = 0 := by
          rw [measureReal_def, hmeas_eq, measure_mono_null hsub h0, ENNReal.toReal_zero]
        linarith
      have h_int_pos : 0 < ∫ ω in A₁, (V' ω - b) ∂P₂ := by
        refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
          (hV'_int.integrableOn.sub integrableOn_const)).mpr (pos_iff_ne_zero.mpr hne0)
        filter_upwards [ae_restrict_mem hA₁] with ω hω
        exact sub_nonneg.mpr hω
      rw [integral_sub hV'_int.integrableOn integrableOn_const, setIntegral_const,
        smul_eq_mul, ← ht₁_mul] at h_int_pos
      have hb_lt_t₁ : b < t₁ := by nlinarith
      have h1_pos : 0 < q₁ * (t₁ - a) * (t₁ - b) :=
        mul_pos (mul_pos hq₁_pos (sub_pos.mpr (hab.trans hb_lt_t₁))) (sub_pos.mpr hb_lt_t₁)
      linarith
  have h_alg : q₀ * (t₀ - a) * (t₀ - b) + q₁ * (t₁ - a) * (t₁ - b) =
      (q₀ * t₀ ^ 2 + q₁ * t₁ ^ 2) - (a + b) * (q₀ * t₀ + q₁ * t₁) + a * b * (q₀ + q₁) := by ring
  rw [h_alg, hm_split, hq_sum, mul_one] at h_gap_pos
  have hV_sq_eq : ∫ ω, V' ω ^ 2 ∂P₂ = ∫ ω, V ω ^ 2 ∂P₂ :=
    integral_congr_ae (hVV'.symm.mono fun ω hω ↦ by simp [hω])
  have hV_var : variance V P₂ = (∫ ω, V ω ^ 2 ∂P₂) - m ^ 2 := by
    rw [variance_eq_sub hV_lp, ← hmean_eq]; rfl
  have h_poly : (b - m) * (m - a) = (a + b) * m - a * b - m ^ 2 := by ring
  linarith

/-- Endpoint-inclusive variance comparison on `ℝ`: if `F_V` is supported on `[a, b]` and `F_U`
assigns zero mass to `[a, b]` with equal mean and finite second moment, then
`variance id F_V < variance id F_U`. -/
theorem variance_lt_of_supported_Icc_and_outside
    {a b : ℝ} (hab : a ≤ b) {F_V F_U : Measure ℝ}
    [IsProbabilityMeasure F_V] [IsProbabilityMeasure F_U]
    (hF_V : F_V (Icc a b)ᶜ = 0) (hF_U : F_U (Icc a b) = 0)
    (hF_U_lp : MemLp (id : ℝ → ℝ) 2 F_U)
    (hmean : ∫ u, u ∂F_U = ∫ v, v ∂F_V) :
    variance (id : ℝ → ℝ) F_V < variance (id : ℝ → ℝ) F_U := by
  have hV_ae : ∀ᵐ v ∂F_V, (id : ℝ → ℝ) v ∈ Icc a b := ae_iff.mpr hF_V
  have hU_ae : ∀ᵐ u ∂F_U, (id : ℝ → ℝ) u ≤ a ∨ b ≤ (id : ℝ → ℝ) u := by
    have hcompl : ∀ᵐ u ∂F_U, u ∉ Icc a b := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hF_U
    filter_upwards [hcompl] with u hu
    rcases not_and_or.mp hu with hua | hbu
    · exact Or.inl (lt_of_not_ge hua).le
    · exact Or.inr (lt_of_not_ge hbu).le
  have hU_not : ¬ ∀ᵐ u ∂F_U, (id : ℝ → ℝ) u = a ∨ (id : ℝ → ℝ) u = b := by
    intro hae
    have hsub : {u : ℝ | (id : ℝ → ℝ) u = a ∨ (id : ℝ → ℝ) u = b} ⊆ Icc a b := by
      rintro u (rfl | rfl)
      · exact ⟨le_rfl, hab⟩
      · exact ⟨hab, le_rfl⟩
    have h0 : F_U {u : ℝ | (id : ℝ → ℝ) u = a ∨ (id : ℝ → ℝ) u = b} = 0 :=
      measure_mono_null hsub hF_U
    have huniv : F_U univ = 0 := by
      have hcompl : F_U {u : ℝ | ¬ ((id : ℝ → ℝ) u = a ∨ (id : ℝ → ℝ) u = b)} = 0 :=
        ae_iff.mp hae
      rw [show (univ : Set ℝ) = {u : ℝ | (id : ℝ → ℝ) u = a ∨ (id : ℝ → ℝ) u = b} ∪
          {u : ℝ | ¬ ((id : ℝ → ℝ) u = a ∨ (id : ℝ → ℝ) u = b)} by ext u; simp; tauto]
      exact measure_union_null h0 hcompl
    exact one_ne_zero (measure_univ.symm.trans huniv)
  exact variance_lt_of_mem_Icc_of_not_ae_mem_pair hab aemeasurable_id hF_U_lp hV_ae hU_ae
    (Or.inr hU_not) hmean.symm

/-! ### 2. Analytic Root Uniqueness & Quasiconvexity -/

private lemma tendsto_slope_Ioi {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun y ↦ (f y - f x) / (y - x)) (𝓝[>] x) (𝓝 (deriv f x)) := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp
    (hf.hasDerivAt.hasDerivWithinAt (s := Ioi x))
  have hset : Ioi x \ {x} = Ioi x := by ext y; simp
  rw [hset] at ht
  convert ht using 1
  ext y
  rw [slope_def_field]

private lemma tendsto_slope_Iio {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun y ↦ (f y - f x) / (y - x)) (𝓝[<] x) (𝓝 (deriv f x)) := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp
    (hf.hasDerivAt.hasDerivWithinAt (s := Iio x))
  have hset : Iio x \ {x} = Iio x := by ext y; simp
  rw [hset] at ht
  convert ht using 1
  ext y
  rw [slope_def_field]

/-- A differentiable function `f : ℝ → ℝ` satisfying `0 < deriv f x` at every root has at most
one root on `ℝ`. -/
theorem subsingleton_roots_of_differentiable_deriv_pos {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hderiv : ∀ x : ℝ, f x = 0 → 0 < deriv f x) :
    {x : ℝ | f x = 0}.Subsingleton := by
  intro x₁ hx₁ x₂ hx₂
  by_contra hne
  wlog hlt : x₁ < x₂ generalizing x₁ x₂
  · exact this hx₂ hx₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have h_pos_near : ∀ᶠ x in 𝓝[>] x₁, 0 < (f x - f x₁) / (x - x₁) :=
    (tendsto_slope_Ioi (hf x₁)).eventually (Ioi_mem_nhds (hderiv x₁ hx₁))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_pos_near
  obtain ⟨δ, hδ_pos, hδ⟩ := h_pos_near
  set δ' : ℝ := min (δ / 2) ((x₂ - x₁) / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hlt))
  have h_Ioc_pos : ∀ x ∈ Ioc x₁ (x₁ + δ'), 0 < f x := by
    intro x hx
    have hx_dist : dist x x₁ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      linarith [hx.2, min_le_left (δ / 2) ((x₂ - x₁) / 2)]
    have hq : 0 < (f x - f x₁) / (x - x₁) := hδ hx_dist hx.1
    rw [hx₁, sub_zero] at hq
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hx.1)).mp hq
  let S : Set ℝ := {x ∈ Icc (x₁ + δ') x₂ | f x = 0}
  have hS_ne : S.Nonempty := ⟨x₂, ⟨by linarith [min_le_right (δ / 2) ((x₂ - x₁) / 2)], le_rfl⟩, hx₂⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_eq hf.continuous continuous_const)
  have hS_bdd : BddBelow S := ⟨x₁ + δ', fun _ hx ↦ hx.1.1⟩
  let c : ℝ := sInf S
  have hc_mem : c ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hc_ge : x₁ + δ' ≤ c := hc_mem.1.1
  have hc_le : c ≤ x₂ := hc_mem.1.2
  have hc_zero : f c = 0 := hc_mem.2
  have h_pos_Ioo : ∀ x ∈ Ioo x₁ c, 0 < f x := by
    intro x hx
    by_cases hxa : x ≤ x₁ + δ'
    · exact h_Ioc_pos x ⟨hx.1, hxa⟩
    · push Not at hxa
      have hx_nzero : f x ≠ 0 := fun hfx0 ↦
        (not_le_of_gt hx.2) (csInf_le hS_bdd ⟨⟨hxa.le, hx.2.le.trans hc_le⟩, hfx0⟩)
      by_contra hle
      push Not at hle
      have h_neg : f x < 0 := lt_of_le_of_ne hle hx_nzero
      have h_ivt : 0 ∈ Icc (f x) (f (x₁ + δ')) :=
        ⟨h_neg.le, (h_Ioc_pos (x₁ + δ') ⟨by linarith, le_rfl⟩).le⟩
      obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hxa.le
        hf.continuous.continuousOn h_ivt
      have hz_in_S : z ∈ S := ⟨⟨hz_mem.1, (hz_mem.2.trans hx.2.le).trans hc_le⟩, hz0⟩
      have hcz : c ≤ z := csInf_le hS_bdd hz_in_S
      linarith [hz_mem.2, hx.2]
  have h_nonpos_near : ∀ᶠ x in 𝓝[<] c, (f x - f c) / (x - c) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith : x₁ < c)] with x hx
    have hfx : 0 < f x := h_pos_Ioo x hx
    rw [hc_zero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos hfx.le (sub_neg.mpr hx.2).le
  have hderiv_nonpos : deriv f c ≤ 0 := le_of_tendsto (tendsto_slope_Iio (hf c)) h_nonpos_near
  exact (not_le_of_gt (hderiv c hc_zero)) hderiv_nonpos

/-- An analytic function `f : ℝ → ℝ` that is not identically zero and satisfies `0 < deriv f x`
at every root has at most one root on `ℝ`. -/
theorem subsingleton_roots_of_analytic_deriv_pos {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (hne : ∃ x, f x ≠ 0)
    (hderiv : ∀ x : ℝ, f x = 0 → 0 < deriv f x) :
    {x : ℝ | f x = 0}.Subsingleton := by
  have hdiff : Differentiable ℝ f := fun x ↦ (hf x (mem_univ x)).differentiableAt
  intro x₁ hx₁ x₂ hx₂
  by_contra hne_pts
  wlog hlt : x₁ < x₂ generalizing x₁ x₂
  · exact this hx₂ hx₁ (Ne.symm hne_pts) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne_pts))
  have h_ev_ne : ∀ᶠ z in 𝓝[≠] x₁, f z ≠ 0 := by
    by_contra hfreq
    rw [Filter.not_eventually] at hfreq
    push Not at hfreq
    have h_eq : EqOn f 0 univ :=
      hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ x₁) hfreq
    obtain ⟨x, hx⟩ := hne
    exact hx (h_eq (mem_univ x))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev_ne
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := h_ev_ne
  have h_pos_near : ∀ᶠ x in 𝓝[>] x₁, 0 < (f x - f x₁) / (x - x₁) :=
    (tendsto_slope_Ioi (hdiff x₁)).eventually (Ioi_mem_nhds (hderiv x₁ hx₁))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_pos_near
  obtain ⟨δ, hδ_pos, hδ⟩ := h_pos_near
  set δ' : ℝ := min (min (δ / 2) (δ₀ / 2)) ((x₂ - x₁) / 2)
  have hδ'_pos : 0 < δ' := lt_min (lt_min (half_pos hδ_pos) (half_pos hδ₀_pos))
    (half_pos (sub_pos.mpr hlt))
  have hx_pos : 0 < f (x₁ + δ') := by
    have hdist : dist (x₁ + δ') x₁ < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ'_pos]
      exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    have hq := hδ hdist (lt_add_of_pos_right x₁ hδ'_pos)
    rw [hx₁, sub_zero] at hq
    exact (div_pos_iff_of_pos_right (by linarith : 0 < x₁ + δ' - x₁)).mp hq
  let S : Set ℝ := {x ∈ Ioc x₁ x₂ | f x = 0}
  have hS_ne : S.Nonempty := ⟨x₂, ⟨hlt, le_rfl⟩, hx₂⟩
  have hS_bdd : BddBelow S := ⟨x₁ + min (δ₀ / 2) (x₂ - x₁), fun x hx ↦ by
    by_contra hlt_x
    push Not at hlt_x
    have hdist : dist x x₁ < δ₀ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1.1)]
      have hmin : min (δ₀ / 2) (x₂ - x₁) ≤ δ₀ / 2 := min_le_left _ _
      linarith
    exact hδ₀ hdist hx.1.1.ne' hx.2⟩
  let S' : Set ℝ := {x ∈ Icc (x₁ + min (δ₀ / 2) (x₂ - x₁)) x₂ | f x = 0}
  have hS'_eq : S' = S := by
    ext x
    refine ⟨fun hx ↦ ⟨⟨lt_of_lt_of_le (lt_add_of_pos_right x₁ (lt_min (half_pos hδ₀_pos)
      (sub_pos.mpr hlt))) hx.1.1, hx.1.2⟩, hx.2⟩, fun hx ↦ ⟨⟨?_, hx.1.2⟩, hx.2⟩⟩
    by_contra hlt_x
    push Not at hlt_x
    have hdist : dist x x₁ < δ₀ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1.1)]
      linarith [min_le_left (δ₀ / 2) (x₂ - x₁)]
    exact hδ₀ hdist hx.1.1.ne' hx.2
  have hS_closed : IsClosed S := by
    rw [← hS'_eq]
    exact isClosed_Icc.inter (isClosed_eq hdiff.continuous continuous_const)
  let c : ℝ := sInf S
  have hc_mem : c ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hc_gt : x₁ < c := hc_mem.1.1
  have hc_le : c ≤ x₂ := hc_mem.1.2
  have hc_zero : f c = 0 := hc_mem.2
  have hδ'_lt_c : x₁ + δ' ≤ c := by
    by_contra hc_lt
    push Not at hc_lt
    have hdist : dist c x₁ < δ₀ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_gt)]
      have hmin : δ' ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    exact hδ₀ hdist hc_gt.ne' hc_zero
  have h_pos_Ioo : ∀ x ∈ Ioo x₁ c, 0 < f x := by
    intro x hx
    have hx_nz : f x ≠ 0 := fun hfx0 ↦
      (not_le_of_gt hx.2) (csInf_le hS_bdd ⟨⟨hx.1, hx.2.le.trans hc_le⟩, hfx0⟩)
    by_contra hle
    push Not at hle
    have h_neg : f x < 0 := lt_of_le_of_ne hle hx_nz
    rcases le_or_gt x (x₁ + δ') with hxa | hax
    · have hdist : dist x x₁ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
        have hmin : δ' ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith
      have hq := hδ hdist hx.1
      rw [hx₁, sub_zero] at hq
      have hpos := (div_pos_iff_of_pos_right (sub_pos.mpr hx.1)).mp hq
      linarith
    · obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hax.le hdiff.continuous.continuousOn
        ⟨h_neg.le, hx_pos.le⟩
      have hz_gt : x₁ < z := (lt_add_of_pos_right x₁ hδ'_pos).trans_le hz_mem.1
      have hcz : c ≤ z := csInf_le hS_bdd ⟨⟨hz_gt, (hz_mem.2.trans hx.2.le).trans hc_le⟩, hz0⟩
      linarith [hz_mem.2, hx.2]
  have h_nonpos_near : ∀ᶠ x in 𝓝[<] c, (f x - f c) / (x - c) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT hc_gt] with x hx
    have hfx : 0 < f x := h_pos_Ioo x hx
    rw [hc_zero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos hfx.le (sub_neg.mpr hx.2).le
  have hderiv_nonpos : deriv f c ≤ 0 := le_of_tendsto (tendsto_slope_Iio (hdiff c)) h_nonpos_near
  exact (not_le_of_gt (hderiv c hc_zero)) hderiv_nonpos

/-- An analytic function `ψ : ℝ → ℝ` whose second derivative is strictly positive at every
critical point satisfies strict quasiconvexity `ψ x₂ < max (ψ x₁) (ψ x₃)` whenever
`x₁ < x₂ < x₃`. -/
theorem strictQuasiconvex_of_analytic_deriv_snd_pos {ψ : ℝ → ℝ}
    (hψ : AnalyticOnNhd ℝ ψ univ)
    (hpos : ∀ x : ℝ, deriv ψ x = 0 → 0 < deriv (deriv ψ) x) :
    ∀ x₁ x₂ x₃ : ℝ, x₁ < x₂ → x₂ < x₃ → ψ x₂ < max (ψ x₁) (ψ x₃) := by
  have hψ_diff : Differentiable ℝ ψ := fun x ↦ (hψ x (mem_univ x)).differentiableAt
  have hdψ : AnalyticOnNhd ℝ (deriv ψ) univ := hψ.deriv
  have hdψ_cont : Continuous (deriv ψ) := hdψ.continuous
  have hdψ_diff : Differentiable ℝ (deriv ψ) := fun x ↦ (hdψ x (mem_univ x)).differentiableAt
  have hne : ∃ x : ℝ, deriv ψ x ≠ 0 := by
    by_contra h0
    push Not at h0
    have hfn0 : deriv ψ = 0 := funext h0
    have hd0 : deriv (deriv ψ) 0 = 0 := by rw [hfn0]; simp
    have hlt := hpos 0 (h0 0)
    linarith
  have hsub : {x : ℝ | deriv ψ x = 0}.Subsingleton :=
    subsingleton_roots_of_analytic_deriv_pos hdψ hne hpos
  by_cases hroot : ∃ x₀ : ℝ, deriv ψ x₀ = 0
  · obtain ⟨x₀, hx₀⟩ := hroot
    have hlt_neg : ∀ x < x₀, deriv ψ x < 0 := by
      intro x hx
      have hne_x : deriv ψ x ≠ 0 := fun h ↦ hx.ne (hsub h hx₀)
      rcases lt_or_gt_of_ne hne_x with hneg | hpos_x
      · exact hneg
      · have hev : ∀ᶠ t in 𝓝[<] x₀, 0 < (deriv ψ t - deriv ψ x₀) / (t - x₀) :=
          (tendsto_slope_Iio (hdψ_diff x₀)).eventually (Ioi_mem_nhds (hpos x₀ hx₀))
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ_pos, hδ⟩ := hev
        set t : ℝ := max ((x + x₀) / 2) (x₀ - δ / 2)
        have htx : x < t := lt_max_iff.mpr (Or.inl (by linarith))
        have htx₀ : t < x₀ := max_lt (by linarith) (by linarith)
        have hdist : dist t x₀ < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htx₀)]
          linarith [le_max_right ((x + x₀) / 2) (x₀ - δ / 2)]
        have hq : 0 < (deriv ψ t - deriv ψ x₀) / (t - x₀) := hδ hdist htx₀
        rw [hx₀, sub_zero] at hq
        have hdt_neg : deriv ψ t < 0 := by
          rw [div_pos_iff] at hq
          rcases hq with ⟨_, ht0⟩ | ⟨ht_neg, _⟩
          · linarith [sub_neg.mpr htx₀]
          · exact ht_neg
        have h_ivt : (0 : ℝ) ∈ Icc (deriv ψ t) (deriv ψ x) := ⟨hdt_neg.le, hpos_x.le⟩
        obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc' htx.le hdψ_cont.continuousOn h_ivt
        exact False.elim ((hr_mem.2.trans_lt htx₀).ne (hsub hr0 hx₀))
    have hgt_pos : ∀ x > x₀, 0 < deriv ψ x := by
      intro x hx
      have hne_x : deriv ψ x ≠ 0 := fun h ↦ hx.ne' (hsub h hx₀)
      rcases lt_or_gt_of_ne hne_x with hneg_x | hpos_x
      · have hev : ∀ᶠ t in 𝓝[>] x₀, 0 < (deriv ψ t - deriv ψ x₀) / (t - x₀) :=
          (tendsto_slope_Ioi (hdψ_diff x₀)).eventually (Ioi_mem_nhds (hpos x₀ hx₀))
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ_pos, hδ⟩ := hev
        set t : ℝ := min ((x₀ + x) / 2) (x₀ + δ / 2)
        have htx₀ : x₀ < t := lt_min (by linarith) (by linarith)
        have htx : t < x := min_lt_iff.mpr (Or.inl (by linarith))
        have hdist : dist t x₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htx₀)]
          linarith [min_le_right ((x₀ + x) / 2) (x₀ + δ / 2)]
        have hq : 0 < (deriv ψ t - deriv ψ x₀) / (t - x₀) := hδ hdist htx₀
        rw [hx₀, sub_zero] at hq
        have hdt_pos : 0 < deriv ψ t :=
          (div_pos_iff_of_pos_right (sub_pos.mpr htx₀)).mp hq
        have h_ivt : (0 : ℝ) ∈ Icc (deriv ψ x) (deriv ψ t) := ⟨hneg_x.le, hdt_pos.le⟩
        obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc' htx.le hdψ_cont.continuousOn h_ivt
        exact False.elim ((htx₀.trans_le hr_mem.1).ne' (hsub hr0 hx₀))
      · exact hpos_x
    have hanti : StrictAntiOn ψ (Iic x₀) :=
      strictAntiOn_of_deriv_neg (convex_Iic x₀) hψ_diff.continuous.continuousOn
        (fun x hx ↦ hlt_neg x (by simpa [interior_Iic] using hx))
    have hmono : StrictMonoOn ψ (Ici x₀) :=
      strictMonoOn_of_deriv_pos (convex_Ici x₀) hψ_diff.continuous.continuousOn
        (fun x hx ↦ hgt_pos x (by simpa [interior_Ici] using hx))
    intro x₁ x₂ x₃ h₁₂ h₂₃
    rcases le_or_gt x₂ x₀ with h20 | h02
    · exact (hanti (h₁₂.le.trans h20) h20 h₁₂).trans_le (le_max_left _ _)
    · exact (hmono h02.le (h02.le.trans h₂₃.le) h₂₃).trans_le (le_max_right _ _)
  · push Not at hroot
    rcases lt_or_gt_of_ne (hroot 0) with h0_neg | h0_pos
    · have hall_neg : ∀ x : ℝ, deriv ψ x < 0 := by
        intro x
        by_contra hge
        push Not at hge
        rcases le_or_gt 0 x with hx | hx
        · obtain ⟨r, _, hr0⟩ := intermediate_value_Icc hx hdψ_cont.continuousOn
            ⟨h0_neg.le, hge⟩
          exact hroot r hr0
        · obtain ⟨r, _, hr0⟩ := intermediate_value_Icc' hx.le hdψ_cont.continuousOn
            ⟨h0_neg.le, hge⟩
          exact hroot r hr0
      have hanti : StrictAnti ψ := strictAnti_of_deriv_neg hall_neg
      intro x₁ x₂ x₃ h₁₂ _
      exact (hanti h₁₂).trans_le (le_max_left _ _)
    · have hall_pos : ∀ x : ℝ, 0 < deriv ψ x := by
        intro x
        by_contra hle
        push Not at hle
        rcases le_or_gt 0 x with hx | hx
        · obtain ⟨r, _, hr0⟩ := intermediate_value_Icc' hx hdψ_cont.continuousOn
            ⟨hle, h0_pos.le⟩
          exact hroot r hr0
        · obtain ⟨r, _, hr0⟩ := intermediate_value_Icc hx.le hdψ_cont.continuousOn
            ⟨hle, h0_pos.le⟩
          exact hroot r hr0
      have hmono : StrictMono ψ := strictMono_of_deriv_pos hall_pos
      intro x₁ x₂ x₃ _ h₂₃
      exact (hmono h₂₃).trans_le (le_max_right _ _)

/-- Extended-real sublevel-set bounds for a continuous strictly quasiconvex function `ψ : ℝ → ℝ`:
when `{x | ψ x ≤ 0}` is nonempty, its `EReal` infimum `ℓ` and supremum `u` satisfy `ℓ ≤ u`, with
`ψ > 0` outside `[ℓ, u]`, `ψ < 0` on `(ℓ, u)`, `ψ = 0` at finite endpoints `ℓ, u`, and finite
collapse `ℓ = u = (c₀ : EReal)` when `ℓ = u`. -/
theorem exists_ereal_bounds_of_strictQuasiconvex {ψ : ℝ → ℝ}
    (hcont : Continuous ψ)
    (hsqc : ∀ x₁ x₂ x₃ : ℝ, x₁ < x₂ → x₂ < x₃ → ψ x₂ < max (ψ x₁) (ψ x₃))
    (hne : ∃ x : ℝ, ψ x ≤ 0) :
    let J : Set ℝ := {x : ℝ | ψ x ≤ 0}
    let ℓ : EReal := sInf ((fun x : ℝ ↦ (x : EReal)) '' J)
    let u : EReal := sSup ((fun x : ℝ ↦ (x : EReal)) '' J)
    ℓ ≤ u ∧
      (∀ z : ℝ, (u < (z : EReal) ∨ (z : EReal) < ℓ) → 0 < ψ z) ∧
      (∀ z : ℝ, ℓ < (z : EReal) → (z : EReal) < u → ψ z < 0) ∧
      (∀ z : ℝ, ((z : EReal) = ℓ ∨ (z : EReal) = u) → ψ z = 0) ∧
      (ℓ = u → ∃ c₀ : ℝ, ℓ = (c₀ : EReal) ∧ u = (c₀ : EReal)) := by
  intro J ℓ u
  obtain ⟨x₀, hx₀⟩ := hne
  have hℓ_le : ℓ ≤ (x₀ : EReal) := sInf_le ⟨x₀, hx₀, rfl⟩
  have hle_u : (x₀ : EReal) ≤ u := le_sSup ⟨x₀, hx₀, rfl⟩
  have hℓu : ℓ ≤ u := hℓ_le.trans hle_u
  have hJ_closed : IsClosed J := isClosed_le hcont continuous_const
  have h_out : ∀ z : ℝ, (u < (z : EReal) ∨ (z : EReal) < ℓ) → 0 < ψ z := by
    intro z hz
    by_contra hle
    push Not at hle
    have hz_mem : (z : EReal) ∈ (fun x : ℝ ↦ (x : EReal)) '' J := ⟨z, hle, rfl⟩
    rcases hz with huz | hzℓ
    · exact (not_le_of_gt huz) (le_sSup hz_mem)
    · exact (not_le_of_gt hzℓ) (sInf_le hz_mem)
  have h_in : ∀ z : ℝ, ℓ < (z : EReal) → (z : EReal) < u → ψ z < 0 := by
    intro z hℓz hzu
    obtain ⟨e₁, ⟨x₁, hx₁, rfl⟩, hx₁z⟩ := sInf_lt_iff.mp hℓz
    obtain ⟨e₃, ⟨x₃, hx₃, rfl⟩, hzx₃⟩ := lt_sSup_iff.mp hzu
    have hx₁z' : x₁ < z := EReal.coe_lt_coe_iff.mp hx₁z
    have hzx₃' : z < x₃ := EReal.coe_lt_coe_iff.mp hzx₃
    exact (hsqc x₁ z x₃ hx₁z' hzx₃').trans_le (max_le hx₁ hx₃)
  have h_bd : ∀ z : ℝ, ((z : EReal) = ℓ ∨ (z : EReal) = u) → ψ z = 0 := by
    intro z hz
    have hzJ : z ∈ J := by
      rw [← hJ_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      rcases hz with hzℓ | hzu
      · have hℓ_lt : ℓ < ((z + ε : ℝ) : EReal) := by
          rw [← hzℓ]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
        obtain ⟨e, ⟨x, hxJ, rfl⟩, hx_lt⟩ := sInf_lt_iff.mp hℓ_lt
        have hzx : z ≤ x := EReal.coe_le_coe_iff.mp (hzℓ.symm ▸ sInf_le ⟨x, hxJ, rfl⟩)
        have hx_lt' : x < z + ε := EReal.coe_lt_coe_iff.mp hx_lt
        refine ⟨x, hxJ, ?_⟩
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hzx)]
        linarith
      · have h_lt_u : ((z - ε : ℝ) : EReal) < u := by
          rw [← hzu]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
        obtain ⟨e, ⟨x, hxJ, rfl⟩, hx_gt⟩ := lt_sSup_iff.mp h_lt_u
        have hxz : x ≤ z := EReal.coe_le_coe_iff.mp (hzu.symm ▸ le_sSup ⟨x, hxJ, rfl⟩)
        have hx_gt' : z - ε < x := EReal.coe_lt_coe_iff.mp hx_gt
        refine ⟨x, hxJ, ?_⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxz)]
        linarith
    have hz_le : ψ z ≤ 0 := hzJ
    by_contra hne0
    have hz_lt : ψ z < 0 := lt_of_le_of_ne hz_le hne0
    have h_ev : ∀ᶠ t in 𝓝 z, ψ t < 0 := hcont.continuousAt.eventually (Iio_mem_nhds hz_lt)
    rw [Metric.eventually_nhds_iff] at h_ev
    obtain ⟨δ, hδ_pos, hδ⟩ := h_ev
    rcases hz with hzℓ | hzu
    · have ht_lt : ψ (z - δ / 2) < 0 := hδ (by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos)
      have hℓ_le_t : ℓ ≤ ((z - δ / 2 : ℝ) : EReal) := sInf_le ⟨z - δ / 2, ht_lt.le, rfl⟩
      rw [← hzℓ, EReal.coe_le_coe_iff] at hℓ_le_t
      linarith
    · have ht_lt : ψ (z + δ / 2) < 0 := hδ (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos)
      have ht_le_u : ((z + δ / 2 : ℝ) : EReal) ≤ u := le_sSup ⟨z + δ / 2, ht_lt.le, rfl⟩
      rw [← hzu, EReal.coe_le_coe_iff] at ht_le_u
      linarith
  refine ⟨hℓu, h_out, h_in, h_bd, fun h_eq ↦ ?_⟩
  exact ⟨x₀, le_antisymm hℓ_le (h_eq ▸ hle_u), le_antisymm (h_eq ▸ hℓ_le) hle_u⟩

/-! ### 3. Exponential Tilting Change of Measure -/

/-- A finite measure on `ℝ` supported on a bounded interval `[-R, R]` has full exponential
moment domain `integrableExpSet id F = univ`. -/
theorem integrableExpSet_id_eq_univ_of_bounded {F : Measure ℝ} [IsFiniteMeasure F]
    (hF : ∃ R : ℝ, F (Icc (-R) R)ᶜ = 0) :
    integrableExpSet (id : ℝ → ℝ) F = univ := by
  obtain ⟨R, hR⟩ := hF
  have hae : ∀ᵐ u ∂F, (id : ℝ → ℝ) u ∈ Icc (-R) R := ae_iff.mpr hR
  ext t
  simp only [mem_univ, iff_true, integrableExpSet, mem_ofPred_eq]
  exact integrable_exp_mul_of_mem_Icc aemeasurable_id hae

/-- Exponential tilting by `u ↦ x * u` preserves `Measure.support` whenever `F` is a
bounded-support probability measure on `ℝ`. -/
theorem support_tilted_mul_eq {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF : ∃ R : ℝ, F (Icc (-R) R)ᶜ = 0) (x : ℝ) :
    (F.tilted (fun u : ℝ ↦ x * u)).support = F.support := by
  have hdom : integrableExpSet (id : ℝ → ℝ) F = univ :=
    integrableExpSet_id_eq_univ_of_bounded hF
  have hint : Integrable (fun u : ℝ ↦ Real.exp (x * u)) F := by
    have hx : x ∈ integrableExpSet (id : ℝ → ℝ) F := hdom ▸ mem_univ x
    simpa [integrableExpSet] using hx
  exact Subset.antisymm (tilted_absolutelyContinuous F _).support_mono
    (absolutelyContinuous_tilted hint).support_mono

/-- Change-of-measure properties of exponential tilting for a bounded-support probability measure
`F` on `ℝ`: full exponential integrability, analyticity and `C²` smoothness of the cumulant
generating function, mutual absolute continuity and support invariance of `F.tilted (x * ·)`, and
exact CGF first- and second-derivative formulas for the tilted mean and variance. -/
theorem tilted_bounded_same_support_and_cgf_derivs
    {F : Measure ℝ} [IsProbabilityMeasure F] (hF : ∃ R : ℝ, F (Icc (-R) R)ᶜ = 0) :
    integrableExpSet (id : ℝ → ℝ) F = univ ∧
      AnalyticOnNhd ℝ (cgf (id : ℝ → ℝ) F) univ ∧
      ContDiff ℝ 2 (cgf (id : ℝ → ℝ) F) ∧
      ∀ x : ℝ,
        IsProbabilityMeasure (F.tilted (fun u : ℝ ↦ x * u)) ∧
        F.tilted (fun u : ℝ ↦ x * u) ≪ F ∧
        F ≪ F.tilted (fun u : ℝ ↦ x * u) ∧
        (F.tilted (fun u : ℝ ↦ x * u)).support = F.support ∧
        MemLp (id : ℝ → ℝ) 2 (F.tilted (fun u : ℝ ↦ x * u)) ∧
        ∫ u, u ∂(F.tilted (fun u : ℝ ↦ x * u)) =
          deriv (fun t ↦ Real.log (∫ u, Real.exp (t * u) ∂F)) x ∧
        variance (id : ℝ → ℝ) (F.tilted (fun u : ℝ ↦ x * u)) =
          deriv (deriv (fun t ↦ Real.log (∫ u, Real.exp (t * u) ∂F))) x := by
  have hdom : integrableExpSet (id : ℝ → ℝ) F = univ :=
    integrableExpSet_id_eq_univ_of_bounded hF
  have han : AnalyticOnNhd ℝ (cgf (id : ℝ → ℝ) F) univ := by
    simpa [hdom, interior_univ] using analyticOnNhd_cgf (X := (id : ℝ → ℝ)) (μ := F)
  have hcd : ContDiff ℝ 2 (cgf (id : ℝ → ℝ) F) := han.contDiff
  refine ⟨hdom, han, hcd, fun x ↦ ?_⟩
  have hint : Integrable (fun u : ℝ ↦ Real.exp (x * u)) F := by
    have hx : x ∈ integrableExpSet (id : ℝ → ℝ) F := hdom ▸ mem_univ x
    simpa [integrableExpSet] using hx
  have hx_int : x ∈ interior (integrableExpSet (id : ℝ → ℝ) F) := by
    rw [hdom, interior_univ]; exact mem_univ x
  have hcgf_eq : (fun t ↦ Real.log (∫ u, Real.exp (t * u) ∂F)) = cgf (id : ℝ → ℝ) F := rfl
  refine ⟨isProbabilityMeasure_tilted hint, tilted_absolutelyContinuous F _,
    absolutelyContinuous_tilted hint, support_tilted_mul_eq hF x,
    memLp_tilted_mul hx_int 2, ?_, ?_⟩
  · rw [hcgf_eq]
    simpa using integral_tilted_mul_self (X := (id : ℝ → ℝ)) (μ := F) hx_int
  · rw [hcgf_eq]
    have hv := variance_tilted_mul (X := (id : ℝ → ℝ)) (μ := F) hx_int
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hv
    exact hv

end Papers.arxiv_2505_17851
