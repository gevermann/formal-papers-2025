module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananya Omanwar, Fady Alajaji, Tamás Linder,
   "Bounds on the Excess Minimum Risk via Generalized Information Divergence Measures",
   arXiv:2505.24117 (v1), https://arxiv.org/abs/2505.24117v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24117.Defs

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Excess Minimum Risk Bounds via Skewed α-Jensen–Shannon Divergence

Formalization of the $\alpha$-Jensen–Shannon decoupling inequality, excess minimum risk upper
bounds, and bounded-loss specialization for *"Bounds on the Excess Minimum Risk via Generalized
Information Divergence Measures"* (`arXiv:2505.24117v1`) by Ananya Omanwar, Fady Alajaji, and
Tamás Linder. All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_24117.alphaJS_decoupling_bound_ae`,
  `Papers.arxiv_2505_24117.alphaJS_decoupling_bound` — decoupling bound via skewed
  $\alpha$-Jensen–Shannon divergence.
* `Papers.arxiv_2505_24117.minExpectedRiskReal_sub_integral_le_of_fiber_bound` — general
  Markov-chain conditional disintegration reduction for fiberwise excess-risk bounds.
* `Papers.arxiv_2505_24117.abs_excessMinRisk_le_alphaJS`,
  `Papers.arxiv_2505_24117.excessMinRisk_le_alphaJS` — excess minimum risk bound under
  conditional $\alpha$-mixture sub-Gaussianity.
* `Papers.arxiv_2505_24117.abs_excessMinRisk_le_alphaJS_of_bounded`,
  `Papers.arxiv_2505_24117.excessMinRisk_le_alphaJS_of_bounded` — specialization to bounded
  non-negative loss functions.

## Source correspondence

Corresponds to `paper.tex` Subsection 3.2 (`paper.tex:409–614`),
including `\label{DecoupJS}`, and
`\label{CR1JS}`.
-/

public section

namespace Papers.arxiv_2505_24117

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Decoupling Bound via Skewed α-Jensen–Shannon Divergence -/

section Decoupling

private lemma integrable_integral_of_compProd {𝒰 𝒱 : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    {μ : Measure 𝒰} [SFinite μ] {κ : Kernel 𝒰 𝒱} [IsSFiniteKernel κ]
    {f : 𝒰 × 𝒱 → ℝ} (hf : Integrable f (μ ⊗ₘ κ)) :
    Integrable (fun u ↦ ∫ v, f (u, v) ∂κ u) μ := by
  rw [Measure.compProd] at hf; simpa using hf.integral_compProd

private lemma isProbabilityMeasure_ofReal_mix {𝒱 : Type*} [MeasurableSpace 𝒱]
    (P Q : Measure 𝒱) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q) := ⟨by
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, measure_univ, measure_univ,
    mul_one, mul_one, ← ENNReal.ofReal_add hα₀ (sub_nonneg.2 hα₁), add_sub_cancel,
    ENNReal.ofReal_one]⟩

private lemma integrable_of_integrable_ofReal_mix {𝒱 : Type*} [MeasurableSpace 𝒱]
    {P Q : Measure 𝒱} {g : 𝒱 → ℝ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hg : Integrable g (ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q)) :
    Integrable g P ∧ Integrable g Q := by
  obtain ⟨hP, hQ⟩ := integrable_add_measure.mp hg
  exact ⟨(integrable_smul_measure (ENNReal.ofReal_pos.2 hα₀).ne' ENNReal.ofReal_ne_top).mp hP,
    (integrable_smul_measure (ENNReal.ofReal_pos.2 (sub_pos.2 hα₁)).ne'
      ENNReal.ofReal_ne_top).mp hQ⟩

private lemma klDiv_ofReal_mix_ne_top {𝒱 : Type*} [MeasurableSpace 𝒱]
    (P Q : Measure 𝒱) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    klDiv P (ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q) ≠ ⊤ ∧
      klDiv Q (ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q) ≠ ⊤ := by
  have hjs := alphaJensenShannonDiv_ne_top (μ := P) (ν := Q) (by simp) hα₀ hα₁
  rw [alphaJensenShannonDiv_def, ENNReal.add_ne_top] at hjs
  exact ⟨fun h ↦ hjs.1 (by rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hα₀).ne']),
    fun h ↦ hjs.2 (by rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (sub_pos.2 hα₁)).ne'])⟩

private lemma alphaJS_parabola_nonneg {𝒱 : Type*} [MeasurableSpace 𝒱]
    {P Q : Measure 𝒱} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : 𝒱 → ℝ} {c : ℝ≥0} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hg : IsCenteredSubgaussian g c (ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q))
    (t : ℝ) :
    0 ≤ ((c : ℝ) / (2 * (1 - α))) * t ^ 2 + (∫ v, g v ∂Q - ∫ v, g v ∂P) * t +
      (alphaJensenShannonDiv α P Q).toReal / α := by
  set M : Measure 𝒱 := ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q
  have hM_prob := isProbabilityMeasure_ofReal_mix P Q hα₀.le hα₁.le
  obtain ⟨hIntP, hIntQ⟩ := integrable_of_integrable_ofReal_mix hα₀ hα₁ hg.integrable
  obtain ⟨hklP, hklQ⟩ := klDiv_ofReal_mix_ne_top P Q hα₀ hα₁
  have hdv : ∀ {R : Measure 𝒱} [IsProbabilityMeasure R], Integrable g R → klDiv R M ≠ ⊤ →
      ∀ s : ℝ, s * (∫ v, g v ∂R - ∫ v, g v ∂M) ≤ (klDiv R M).toReal + (c : ℝ) * s ^ 2 / 2 := by
    intro R _ hIntR hklR s
    have h := (ENNReal.ofReal_le_iff_le_toReal hklR).mp
      (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := R) (ν := M)
        (hIntR.const_mul s) (hg.integrable_exp_mul s))
    rw [integral_const_mul] at h; linarith [hg.log_integral_exp_le s]
  set t' : ℝ := (α / (α - 1)) * t; have h1α : 0 < 1 - α := sub_pos.2 hα₁
  have h1 := hdv hIntP hklP t
  have h2 := mul_le_mul_of_nonneg_left (hdv hIntQ hklQ t') (div_nonneg h1α.le hα₀.le)
  have hjs : (alphaJensenShannonDiv α P Q).toReal =
      α * (klDiv P M).toReal + (1 - α) * (klDiv Q M).toReal := by
    rw [alphaJensenShannonDiv_def,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hklP)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hklQ),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα₀.le,
      ENNReal.toReal_ofReal h1α.le]
  have hα_ne : α ≠ 0 := hα₀.ne'; have h1α_ne : 1 - α ≠ 0 := h1α.ne'
  have hαm1_ne : α - 1 ≠ 0 := sub_ne_zero.2 hα₁.ne
  have h_lhs : t * (∫ v, g v ∂P - ∫ v, g v ∂M) +
      ((1 - α) / α) * (t' * (∫ v, g v ∂Q - ∫ v, g v ∂M)) =
      -(∫ v, g v ∂Q - ∫ v, g v ∂P) * t := by simp only [t']; field_simp; ring
  have h_rhs : (klDiv P M).toReal + (c : ℝ) * t ^ 2 / 2 +
      ((1 - α) / α) * ((klDiv Q M).toReal + (c : ℝ) * t' ^ 2 / 2) =
      ((c : ℝ) / (2 * (1 - α))) * t ^ 2 +
        (α * (klDiv P M).toReal + (1 - α) * (klDiv Q M).toReal) / α := by
    simp only [t']; field_simp; ring
  rw [hjs]; linarith

private lemma alphaJS_fiber_decoupling_bound {𝒱 : Type*} [MeasurableSpace 𝒱]
    {P Q : Measure 𝒱} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : 𝒱 → ℝ} {c : ℝ≥0} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hg : IsCenteredSubgaussian g c (ENNReal.ofReal α • P + ENNReal.ofReal (1 - α) • Q)) :
    |∫ v, g v ∂P - ∫ v, g v ∂Q| ≤
      √(2 * (c : ℝ) * ((alphaJensenShannonDiv α P Q).toReal / (α * (1 - α)))) := by
  rw [abs_sub_comm]
  refine (abs_le_sqrt_of_forall_quad_nonneg (by positivity)
    (alphaJS_parabola_nonneg hα₀ hα₁ hg)).trans_eq (congrArg Real.sqrt ?_)
  field_simp [hα₀.ne', (sub_pos.2 hα₁).ne']; ring

private lemma subgaussian_integral_abs_sub_le {𝒱 : Type*} [MeasurableSpace 𝒱]
    {M : Measure 𝒱} {g : 𝒱 → ℝ} {c : ℝ≥0} (hg : IsCenteredSubgaussian g c M) :
    ∫ v, |g v - ∫ v', g v' ∂M| ∂M ≤ 2 * Real.exp 1 * ((c : ℝ) + 1) := by
  set m : ℝ := ∫ v', g v' ∂M; set t : ℝ := 1 / √((c : ℝ) + 1)
  have ht_pos : 0 < t := div_pos zero_lt_one (Real.sqrt_pos.2 (by positivity))
  have hsub := isCenteredSubgaussian_iff.mp hg
  have he1 := hsub.integrable_exp_mul t; have he2 := hsub.integrable_exp_mul (-t)
  have hint_le : ∫ v, t * |g v - m| ∂M ≤
      ∫ v, (Real.exp (t * (g v - m)) + Real.exp ((-t) * (g v - m))) ∂M := by
    refine integral_mono (hsub.integrable.norm.const_mul t) (he1.add he2) fun v ↦ ?_
    rcases le_or_gt 0 (g v - m) with hge | hlt
    · rw [abs_of_nonneg hge]
      linarith [Real.add_one_le_exp (t * (g v - m)), Real.exp_pos ((-t) * (g v - m))]
    · rw [abs_of_neg hlt]
      linarith [Real.add_one_le_exp ((-t) * (g v - m)), Real.exp_pos (t * (g v - m))]
  rw [integral_const_mul, integral_add he1 he2] at hint_le
  have ht_sq : t ^ 2 = 1 / ((c : ℝ) + 1) := by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hct_le : (c : ℝ) * t ^ 2 / 2 ≤ 1 := by
    have hc0 : (0 : ℝ) ≤ c := c.2
    rw [ht_sq, mul_one_div, div_div, div_le_one (by positivity)]; linarith
  have hmgf1 : ∫ v, Real.exp (t * (g v - m)) ∂M ≤ Real.exp 1 := by
    simpa only [mgf, m] using (hsub.mgf_le t).trans (Real.exp_le_exp.2 hct_le)
  have hmgf2 : ∫ v, Real.exp ((-t) * (g v - m)) ∂M ≤ Real.exp 1 := by
    simpa only [mgf, m] using
      (hsub.mgf_le (-t)).trans (Real.exp_le_exp.2 (by simpa only [neg_sq] using hct_le))
  have hdiv : ∫ v, |g v - m| ∂M ≤ 2 * Real.exp 1 / t := (le_div_iff₀' ht_pos).mpr (by linarith)
  have hsqrt_le : √((c : ℝ) + 1) ≤ (c : ℝ) + 1 := by
    have h1 : 1 ≤ (c : ℝ) + 1 := le_add_of_nonneg_left c.2
    nlinarith [Real.sq_sqrt (show 0 ≤ (c : ℝ) + 1 by positivity), Real.sqrt_nonneg ((c : ℝ) + 1)]
  refine hdiv.trans ?_
  simp only [t, div_div_eq_mul_div, div_one]
  exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)

private lemma integrable_prod_of_alphaCondMixture {𝒰 𝒱 : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    {P_U : Measure 𝒰} [IsProbabilityMeasure P_U] {κ : Kernel 𝒰 𝒱} [IsMarkovKernel κ]
    {P_V : Measure 𝒱} [IsProbabilityMeasure P_V]
    {h : 𝒰 × 𝒱 → ℝ} (hh : Measurable h) (hint : Integrable h (P_U ⊗ₘ κ))
    {σ_sq : 𝒰 → ℝ≥0} (hσ_int : Integrable (fun u ↦ (σ_sq u : ℝ)) P_U)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsubG : ∀ᵐ u ∂P_U,
      IsCenteredSubgaussian (fun v ↦ h (u, v)) (σ_sq u) (alphaCondMixture α κ P_V u)) :
    Integrable h (P_U.prod P_V) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα₁
  rw [integrable_prod_iff hh.aestronglyMeasurable]
  have hae_κ := (Measure.integrable_compProd_iff hh.aestronglyMeasurable).mp hint
  refine ⟨hsubG.mono fun u hu ↦ ?_, ?_⟩
  · have hM := (isMarkovKernel_alphaCondMixture hα₀.le hα₁.le κ P_V).isProbabilityMeasure u
    exact (integrable_of_integrable_ofReal_mix hα₀ hα₁
      (alphaCondMixture_apply α κ P_V u ▸ hu.integrable)).2
  · refine Integrable.mono' (((hσ_int.add (integrable_const 1)).const_mul
        (2 * Real.exp 1 / (1 - α) + 2 * Real.exp 1 / α)).add hae_κ.2)
      (hh.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
    filter_upwards [hsubG, hae_κ.1] with u hu hκu
    set M : Measure 𝒱 := alphaCondMixture α κ P_V u
    have hM_prob := (isMarkovKernel_alphaCondMixture hα₀.le hα₁.le κ P_V).isProbabilityMeasure u
    have hM_eq : M = ENNReal.ofReal α • κ u + ENNReal.ofReal (1 - α) • P_V :=
      alphaCondMixture_apply α κ P_V u
    set m : ℝ := ∫ v, h (u, v) ∂M; set B : ℝ := 2 * Real.exp 1 * ((σ_sq u : ℝ) + 1)
    have hB : ∫ v, |h (u, v) - m| ∂M ≤ B := subgaussian_integral_abs_sub_le hu
    have hInt_sub_κ : Integrable (fun v ↦ |h (u, v) - m|) (κ u) :=
      (hκu.sub (integrable_const m)).abs
    obtain ⟨_, hIntV⟩ := integrable_of_integrable_ofReal_mix hα₀ hα₁ (hM_eq ▸ hu.integrable)
    have hInt_sub_V : Integrable (fun v ↦ |h (u, v) - m|) P_V :=
      (hIntV.sub (integrable_const m)).abs
    have h_add_M : ∫ v, |h (u, v) - m| ∂M =
        α * ∫ v, |h (u, v) - m| ∂κ u + (1 - α) * ∫ v, |h (u, v) - m| ∂P_V := by
      have hsub_add := integral_add_measure
        ((integrable_smul_measure (ENNReal.ofReal_pos.2 hα₀).ne'
          ENNReal.ofReal_ne_top).mpr hInt_sub_κ)
        ((integrable_smul_measure (ENNReal.ofReal_pos.2 h1α).ne'
          ENNReal.ofReal_ne_top).mpr hInt_sub_V)
      simpa only [hM_eq, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal hα₀.le, ENNReal.toReal_ofReal h1α.le] using hsub_add
    have hκ_le : ∫ v, |h (u, v) - m| ∂κ u ≤ B / α := by
      rw [le_div_iff₀' hα₀]
      linarith [mul_nonneg h1α.le (integral_nonneg fun v ↦ abs_nonneg (h (u, v) - m) :
        0 ≤ ∫ v, |h (u, v) - m| ∂P_V)]
    have hV_le : ∫ v, |h (u, v) - m| ∂P_V ≤ B / (1 - α) := by
      rw [le_div_iff₀' h1α]
      linarith [mul_nonneg hα₀.le (integral_nonneg fun v ↦ abs_nonneg (h (u, v) - m) :
        0 ≤ ∫ v, |h (u, v) - m| ∂κ u)]
    have hm_le : |m| ≤ B / α + ∫ v, ‖h (u, v)‖ ∂κ u := by
      have hm_diff : |∫ v, h (u, v) ∂κ u - m| ≤ ∫ v, |h (u, v) - m| ∂κ u := by
        rw [show ∫ v, h (u, v) ∂κ u - m = ∫ v, (h (u, v) - m) ∂κ u by
          rw [integral_sub hκu (integrable_const m), integral_const, probReal_univ, one_smul]]
        exact abs_integral_le_integral_abs
      have hnorm_κ : |∫ v, h (u, v) ∂κ u| ≤ ∫ v, ‖h (u, v)‖ ∂κ u := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      have htri := abs_add_le (m - ∫ v, h (u, v) ∂κ u) (∫ v, h (u, v) ∂κ u)
      rw [sub_add_cancel, abs_sub_comm] at htri; linarith
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have htri : ∫ v, ‖h (u, v)‖ ∂P_V ≤ ∫ v, |h (u, v) - m| ∂P_V + |m| := by
      have hcm : ∫ _ : 𝒱, |m| ∂P_V = |m| := by simp
      have hadd_V := integral_add hInt_sub_V (integrable_const |m|)
      have hle_V : ∫ v, ‖h (u, v)‖ ∂P_V ≤ ∫ v, (|h (u, v) - m| + |m|) ∂P_V := by
        refine integral_mono hIntV.norm (hInt_sub_V.add (integrable_const |m|)) fun v ↦ ?_
        simpa [Real.norm_eq_abs] using abs_add_le (h (u, v) - m) m
      linarith
    simp only [Pi.add_apply]
    calc ∫ v, ‖h (u, v)‖ ∂P_V ≤ B / (1 - α) + (B / α + ∫ v, ‖h (u, v)‖ ∂κ u) := by linarith
      _ = (2 * Real.exp 1 / (1 - α) + 2 * Real.exp 1 / α) * ((σ_sq u : ℝ) + 1) +
            ∫ v, ‖h (u, v)‖ ∂κ u := by simp only [B]; ring

private lemma integral_sqrt_mul_le_sqrt_mul_sqrt {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {a b : 𝒳 → ℝ}
    (ha₀ : ∀ᵐ x ∂μ, 0 ≤ a x) (hb₀ : ∀ᵐ x ∂μ, 0 ≤ b x)
    (ha_int : Integrable a μ) (hb_int : Integrable b μ) :
    Integrable (fun x ↦ √(a x * b x)) μ ∧
      ∫ x, √(a x * b x) ∂μ ≤ √((∫ x, a x ∂μ) * (∫ x, b x ∂μ)) := by
  have ha_sq : (fun x ↦ (√(a x)) ^ 2) =ᵐ[μ] a := ha₀.mono fun _ hx ↦ Real.sq_sqrt hx
  have hb_sq : (fun x ↦ (√(b x)) ^ 2) =ᵐ[μ] b := hb₀.mono fun _ hx ↦ Real.sq_sqrt hx
  have ha_L2 : MemLp (fun x ↦ √(a x)) 2 μ :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable ha_int.aestronglyMeasurable)).2
      (ha_int.congr ha_sq.symm)
  have hb_L2 : MemLp (fun x ↦ √(b x)) 2 μ :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hb_int.aestronglyMeasurable)).2
      (hb_int.congr hb_sq.symm)
  have hmul_eq : (fun x ↦ √(a x) * √(b x)) =ᵐ[μ] fun x ↦ √(a x * b x) :=
    ha₀.mono fun _ hx ↦ (Real.sqrt_mul hx _).symm
  refine ⟨(ha_L2.integrable_mul hb_L2).congr hmul_eq, ?_⟩
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq ha_L2 hb_L2
  rw [integral_congr_ae hmul_eq, integral_congr_ae ha_sq, integral_congr_ae hb_sq] at hcs
  simpa [Real.sqrt_sq (integral_nonneg fun x ↦ Real.sqrt_nonneg (a x * b x))] using
    Real.sqrt_le_sqrt hcs

private lemma alphaJS_kernel_decoupling_bound {𝒰 𝒱 : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace 𝒱] [MeasurableSpace.CountableOrCountablyGenerated 𝒰 𝒱]
    {P_U : Measure 𝒰} [IsProbabilityMeasure P_U] {κ : Kernel 𝒰 𝒱} [IsMarkovKernel κ]
    {P_V : Measure 𝒱} [IsProbabilityMeasure P_V]
    {h : 𝒰 × 𝒱 → ℝ} (hh : Measurable h) (hint : Integrable h (P_U ⊗ₘ κ))
    {σ_sq : 𝒰 → ℝ≥0} (hσ_int : Integrable (fun u ↦ (σ_sq u : ℝ)) P_U)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsubG : ∀ᵐ u ∂P_U,
      IsCenteredSubgaussian (fun v ↦ h (u, v)) (σ_sq u) (alphaCondMixture α κ P_V u)) :
    Integrable h (P_U.prod P_V) ∧
      |∫ uv, h uv ∂(P_U ⊗ₘ κ) - ∫ uv, h uv ∂(P_U.prod P_V)| ≤
        √(2 * (∫ u, (σ_sq u : ℝ) ∂P_U) *
          ((alphaJensenShannonDiv α (P_U ⊗ₘ κ) (P_U.prod P_V)).toReal / (α * (1 - α)))) := by
  have hint_prod := integrable_prod_of_alphaCondMixture hh hint hσ_int hα₀ hα₁ hsubG
  refine ⟨hint_prod, ?_⟩
  let η : Kernel 𝒰 𝒱 := Kernel.const 𝒰 P_V
  have hint_κ := integrable_integral_of_compProd hint
  have hint_V := hint_prod.integral_prod_left
  obtain ⟨hint_sqrt, hcs⟩ := integral_sqrt_mul_le_sqrt_mul_sqrt
    (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (Filter.Eventually.of_forall fun _ ↦ by positivity) (hσ_int.const_mul 2)
    ((integrable_toReal_alphaJensenShannonDiv (κ := κ) (η := η) hα₀ hα₁).div_const
      (α * (1 - α)))
  have hjs_eq : ∫ u, (alphaJensenShannonDiv α (κ u) P_V).toReal / (α * (1 - α)) ∂P_U =
      (alphaJensenShannonDiv α (P_U ⊗ₘ κ) (P_U.prod P_V)).toReal / (α * (1 - α)) := by
    rw [integral_div, ← Measure.compProd_const (μ := P_U) (ν := P_V)]
    congr 1
    exact (toReal_alphaJensenShannonDiv_compProd_eq (μ := P_U) (κ := κ) (η := η) hα₀ hα₁).symm
  calc |∫ uv, h uv ∂(P_U ⊗ₘ κ) - ∫ uv, h uv ∂(P_U.prod P_V)|
      ≤ ∫ u, |∫ v, h (u, v) ∂κ u - ∫ v, h (u, v) ∂P_V| ∂P_U := by
        rw [Measure.integral_compProd hint, integral_prod h hint_prod,
          ← integral_sub hint_κ hint_V]
        exact abs_integral_le_integral_abs
    _ ≤ ∫ u, √((2 * (σ_sq u : ℝ)) *
          ((alphaJensenShannonDiv α (κ u) P_V).toReal / (α * (1 - α)))) ∂P_U :=
        integral_mono_ae (hint_κ.sub hint_V).norm hint_sqrt (hsubG.mono fun u hu ↦
          alphaJS_fiber_decoupling_bound hα₀ hα₁ (alphaCondMixture_apply α κ P_V u ▸ hu))
    _ ≤ √((∫ u, 2 * (σ_sq u : ℝ) ∂P_U) *
          (∫ u, (alphaJensenShannonDiv α (κ u) P_V).toReal / (α * (1 - α)) ∂P_U)) := hcs
    _ = √(2 * (∫ u, (σ_sq u : ℝ) ∂P_U) *
          ((alphaJensenShannonDiv α (P_U ⊗ₘ κ) (P_U.prod P_V)).toReal / (α * (1 - α)))) := by
        rw [integral_const_mul, hjs_eq]

/-- Almost-everywhere decoupling bound via skewed $\alpha$-Jensen–Shannon divergence: if $h(u, V)$
is centered $\sigma^2(u)$-sub-Gaussian under the $\alpha$-conditional mixture
$P^{(\alpha)}_{V \mid U = u} = \alpha P_{V \mid U = u} + (1 - \alpha) P_V$ for $P_U$-a.e. $u$ and
$\mathbb{E}[\sigma^2(U)] < \infty$, then for $\alpha \in (0, 1)$ the decoupled expectation
$\mathbb{E}_{P_U P_V}[h(U, V)]$ is integrable and bounded in distance from
$\mathbb{E}[h(U, V)]$ by $\sqrt{2 \mathbb{E}[\sigma^2(U)] D_{\mathrm{JS}}^{\alpha}(P_{U,V}
\Vert P_U P_V) / (\alpha(1 - \alpha))}$. -/
theorem alphaJS_decoupling_bound_ae {Ω 𝒰 𝒱 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → 𝒰} {V : Ω → 𝒱} (hU : Measurable U) (hV : Measurable V)
    {h : 𝒰 × 𝒱 → ℝ} (hh : Measurable h) (hint : Integrable (fun ω ↦ h (U ω, V ω)) μ)
    {σ_sq : 𝒰 → ℝ≥0} (hσ_meas : Measurable σ_sq)
    (hσ_int : Integrable (fun ω ↦ (σ_sq (U ω) : ℝ)) μ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsubG : ∀ᵐ u ∂(μ.map U),
      IsCenteredSubgaussian (fun v ↦ h (u, v)) (σ_sq u)
        (alphaCondMixture α (condDistrib V U μ) (μ.map V) u)) :
    Integrable h ((μ.map U).prod (μ.map V)) ∧
      |∫ ω, h (U ω, V ω) ∂μ - ∫ uv, h uv ∂((μ.map U).prod (μ.map V))| ≤
        √(2 * (∫ ω, (σ_sq (U ω) : ℝ) ∂μ) *
          ((alphaJensenShannonDiv α (μ.map (fun ω ↦ (U ω, V ω)))
            ((μ.map U).prod (μ.map V))).toReal / (α * (1 - α)))) := by
  have hPU : IsProbabilityMeasure (μ.map U) := ⟨by rw [Measure.map_apply hU .univ]; simp⟩
  have hPV : IsProbabilityMeasure (μ.map V) := ⟨by rw [Measure.map_apply hV .univ]; simp⟩
  have hcomp := compProd_map_condDistrib (μ := μ) hU.aemeasurable hV.aemeasurable
  have hint_map : Integrable h ((μ.map U) ⊗ₘ condDistrib V U μ) := by
    rw [hcomp]
    exact (integrable_map_measure hh.aestronglyMeasurable (hU.prodMk hV).aemeasurable).mpr hint
  have hσ_map : Integrable (fun u ↦ (σ_sq u : ℝ)) (μ.map U) :=
    (integrable_map_measure hσ_meas.coe_nnreal_real.aestronglyMeasurable hU.aemeasurable).mpr
      hσ_int
  obtain ⟨hint_prod, hbd⟩ := alphaJS_kernel_decoupling_bound hh hint_map hσ_map hα₀ hα₁ hsubG
  refine ⟨hint_prod, ?_⟩
  rw [← integral_map (hU.prodMk hV).aemeasurable hh.aestronglyMeasurable,
    ← integral_map hU.aemeasurable hσ_meas.coe_nnreal_real.aestronglyMeasurable, ← hcomp]
  exact hbd

/-- Decoupling bound via skewed $\alpha$-Jensen–Shannon divergence under fiberwise centered
$\sigma^2(u)$-sub-Gaussianity with respect to $P^{(\alpha)}_{V \mid U = u}$ for all
$u \in \mathcal{U}$. -/
theorem alphaJS_decoupling_bound {Ω 𝒰 𝒱 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
    [StandardBorelSpace 𝒱] [Nonempty 𝒱]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → 𝒰} {V : Ω → 𝒱} (hU : Measurable U) (hV : Measurable V)
    {h : 𝒰 × 𝒱 → ℝ} (hh : Measurable h) (hint : Integrable (fun ω ↦ h (U ω, V ω)) μ)
    {σ_sq : 𝒰 → ℝ≥0} (hσ_meas : Measurable σ_sq)
    (hσ_int : Integrable (fun ω ↦ (σ_sq (U ω) : ℝ)) μ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsubG : ∀ u : 𝒰,
      IsCenteredSubgaussian (fun v ↦ h (u, v)) (σ_sq u)
        (alphaCondMixture α (condDistrib V U μ) (μ.map V) u)) :
    |∫ ω, h (U ω, V ω) ∂μ - ∫ uv, h uv ∂((μ.map U).prod (μ.map V))| ≤
      √(2 * (∫ ω, (σ_sq (U ω) : ℝ) ∂μ) *
        ((alphaJensenShannonDiv α (μ.map (fun ω ↦ (U ω, V ω)))
          ((μ.map U).prod (μ.map V))).toReal / (α * (1 - α)))) :=
  (alphaJS_decoupling_bound_ae hU hV hh hint hσ_meas hσ_int hα₀ hα₁
    (Filter.Eventually.of_forall hsubG)).2

end Decoupling

/-! ### 2. Excess Minimum Risk Bound via Conditional α-Jensen–Shannon Divergence -/

section ExcessRiskAlphaJS

/-- Conditional-disintegration reduction: given an almost-everywhere $Z$-fiberwise decoupling
bound with integrable fiberwise divergence `divZ` and conditionally integrable variance proxy
$\sigma^2(Y)$, the excess gap $L_l^*(Y \mid Z) - \mathbb{E}[l(Y, f(X))]$ is bounded by
$\sqrt{2 \mathbb{E}[\sigma^2(Y)] \mathbb{E}[\mathrm{div}_Z(Z)]}$ and the conditionally
independent coupling loss is integrable. -/
theorem minExpectedRiskReal_sub_integral_le_of_fiber_bound {Ω 𝒴 𝒳 𝓩 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒴] [MeasurableSpace 𝒳] [MeasurableSpace 𝓩]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : 𝒴 → 𝒴 → ℝ} {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    {f : 𝒳 → 𝒴} (hf : Measurable f) (hint : Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ)
    {σ_sq : 𝒴 → ℝ≥0} (hσ_meas : Measurable σ_sq)
    (hσ_int : Integrable (fun ω ↦ (σ_sq (Y ω) : ℝ)) μ)
    {divZ : 𝓩 → ℝ} (hdivZ₀ : ∀ z, 0 ≤ divZ z) (hdivZ_int : Integrable divZ (μ.map Z))
    (h_fiber : ∀ᵐ z ∂(μ.map Z),
      Integrable (fun yx : 𝒴 × 𝒳 ↦ l yx.1 (f yx.2))
        ((condDistrib Y Z μ ⊗ₖ condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z) →
      Integrable (fun y : 𝒴 ↦ (σ_sq y : ℝ)) (condDistrib Y Z μ z) →
      Integrable (fun yx : 𝒴 × 𝒳 ↦ l yx.1 (f yx.2))
        ((condDistrib Y Z μ z).prod (condDistrib X Z μ z)) ∧
      |∫ yx, l yx.1 (f yx.2)
          ∂((condDistrib Y Z μ ⊗ₖ condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z) -
        ∫ yx, l yx.1 (f yx.2) ∂((condDistrib Y Z μ z).prod (condDistrib X Z μ z))| ≤
        √((2 * ∫ y, (σ_sq y : ℝ) ∂condDistrib Y Z μ z) * divZ z)) :
    Integrable (fun zyx : 𝓩 × 𝒴 × 𝒳 ↦ l zyx.2.1 (f zyx.2.2))
        ((μ.map Z) ⊗ₘ (condDistrib Y Z μ ×ₖ condDistrib X Z μ)) ∧
      minExpectedRiskReal l Y Z μ - ∫ ω, l (Y ω) (f (X ω)) ∂μ ≤
        √(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) * ∫ z, divZ z ∂(μ.map Z)) := by
  have hPZ : IsProbabilityMeasure (μ.map Z) := ⟨by rw [Measure.map_apply hZ .univ]; simp⟩
  let h : 𝒴 × 𝒳 → ℝ := fun yx ↦ l yx.1 (f yx.2)
  have hh : Measurable h := hl.comp (measurable_fst.prodMk (hf.comp measurable_snd))
  let κYX : Kernel 𝓩 (𝒴 × 𝒳) := condDistrib (fun ω ↦ (Y ω, X ω)) Z μ
  let ηYX : Kernel 𝓩 (𝒴 × 𝒳) := condDistrib Y Z μ ×ₖ condDistrib X Z μ
  have hcomp_ZYX := compProd_map_condDistrib (μ := μ) hZ.aemeasurable (hY.prodMk hX).aemeasurable
  have hint_ZYX : Integrable (fun zyx : 𝓩 × 𝒴 × 𝒳 ↦ h zyx.2) ((μ.map Z) ⊗ₘ κYX) := by
    rw [hcomp_ZYX]
    exact (integrable_map_measure (hh.comp measurable_snd).aestronglyMeasurable
      (hZ.prodMk (hY.prodMk hX)).aemeasurable).mpr hint
  have hae_ZYX := (Measure.integrable_compProd_iff (f := fun zyx : 𝓩 × 𝒴 × 𝒳 ↦ h zyx.2)
    (hh.comp measurable_snd).aestronglyMeasurable).mp hint_ZYX
  have hcomp_ZY := compProd_map_condDistrib (μ := μ) hZ.aemeasurable hY.aemeasurable
  have hσ_ZY : Integrable (fun zy : 𝓩 × 𝒴 ↦ (σ_sq zy.2 : ℝ))
      ((μ.map Z) ⊗ₘ condDistrib Y Z μ) := by
    rw [hcomp_ZY]
    exact (integrable_map_measure
      (hσ_meas.coe_nnreal_real.comp measurable_snd).aestronglyMeasurable
      (hZ.prodMk hY).aemeasurable).mpr hσ_int
  have hae_σ := (Measure.integrable_compProd_iff (f := fun zy : 𝓩 × 𝒴 ↦ (σ_sq zy.2 : ℝ))
    (hσ_meas.coe_nnreal_real.comp measurable_snd).aestronglyMeasurable).mp hσ_ZY
  have hint_κ_int := integrable_integral_of_compProd hint_ZYX
  obtain ⟨hint_sqrt, hcs⟩ := integral_sqrt_mul_le_sqrt_mul_sqrt
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg zero_le_two
      (integral_nonneg fun _ ↦ NNReal.coe_nonneg _))
    (Filter.Eventually.of_forall hdivZ₀) ((integrable_integral_of_compProd hσ_ZY).const_mul 2)
    hdivZ_int
  have h_fiber' : ∀ᵐ z ∂(μ.map Z), Integrable h (ηYX z) ∧
      |∫ yx, h yx ∂(κYX z) - ∫ yx, h yx ∂(ηYX z)| ≤
        √((2 * ∫ y, (σ_sq y : ℝ) ∂condDistrib Y Z μ z) * divZ z) := by
    filter_upwards [condDistrib_prod_ae_eq_compProd (μ := μ) hY hX hZ, hae_ZYX.1, hae_σ.1,
      h_fiber] with z hz hhz hσz hfz
    change κYX z = _ at hz
    simpa only [κYX, ηYX, Kernel.prod_apply, hz] using hfz (hz ▸ hhz) hσz
  have hint_bar : Integrable (fun zyx : 𝓩 × 𝒴 × 𝒳 ↦ h zyx.2) ((μ.map Z) ⊗ₘ ηYX) := by
    refine (Measure.integrable_compProd_iff (f := fun zyx : 𝓩 × 𝒴 × 𝒳 ↦ h zyx.2)
      (hh.comp measurable_snd).aestronglyMeasurable).mpr ⟨h_fiber'.mono fun _ hz ↦ hz.1, ?_⟩
    refine Integrable.mono' (hint_κ_int.add hint_sqrt)
      ((StronglyMeasurable.integral_kernel_prod_right
        (hh.comp measurable_snd).norm.stronglyMeasurable).aestronglyMeasurable) ?_
    filter_upwards [h_fiber'] with z ⟨_, hbd_z⟩
    have h_nn_η : (fun yx : 𝒴 × 𝒳 ↦ ‖h yx‖) = h := funext fun yx ↦ Real.norm_of_nonneg (hl₀ _ _)
    rw [h_nn_η, Real.norm_of_nonneg (integral_nonneg fun _ ↦ hl₀ _ _)]; simp only [Pi.add_apply]
    have : ∫ yx, h yx ∂ηYX z - ∫ yx, h yx ∂κYX z ≤
        |∫ yx, h yx ∂κYX z - ∫ yx, h yx ∂ηYX z| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  refine ⟨hint_bar, ?_⟩
  have hint_η_int := integrable_integral_of_compProd hint_bar
  have h_exp_X : ∫ ω, l (Y ω) (f (X ω)) ∂μ = ∫ zyx, h zyx.2 ∂((μ.map Z) ⊗ₘ κYX) := by
    rw [hcomp_ZYX, integral_map (f := fun zyx : 𝓩 × 𝒴 × 𝒳 ↦ h zyx.2)
      (hZ.prodMk (hY.prodMk hX)).aemeasurable (hh.comp measurable_snd).aestronglyMeasurable]
  have h_σ_eq : ∫ z, 2 * ∫ y, (σ_sq y : ℝ) ∂condDistrib Y Z μ z ∂(μ.map Z) =
      2 * ∫ ω, (σ_sq (Y ω) : ℝ) ∂μ := by
    rw [integral_const_mul, ← Measure.integral_compProd hσ_ZY, hcomp_ZY,
      integral_map (f := fun zy : 𝓩 × 𝒴 ↦ (σ_sq zy.2 : ℝ)) (hZ.prodMk hY).aemeasurable
        (hσ_meas.coe_nnreal_real.comp measurable_snd).aestronglyMeasurable]
  have h_abs_diff : |∫ zyx, h zyx.2 ∂((μ.map Z) ⊗ₘ κYX) - ∫ zyx, h zyx.2 ∂((μ.map Z) ⊗ₘ ηYX)| ≤
      √(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) * ∫ z, divZ z ∂(μ.map Z)) := by
    calc |∫ zyx, h zyx.2 ∂((μ.map Z) ⊗ₘ κYX) - ∫ zyx, h zyx.2 ∂((μ.map Z) ⊗ₘ ηYX)|
        ≤ ∫ z, |∫ yx, h yx ∂κYX z - ∫ yx, h yx ∂ηYX z| ∂(μ.map Z) := by
          rw [Measure.integral_compProd hint_ZYX, Measure.integral_compProd hint_bar,
            ← integral_sub hint_κ_int hint_η_int]
          exact abs_integral_le_integral_abs
      _ ≤ ∫ z, √((2 * ∫ y, (σ_sq y : ℝ) ∂condDistrib Y Z μ z) * divZ z) ∂(μ.map Z) :=
          integral_mono_ae (hint_κ_int.sub hint_η_int).norm hint_sqrt
            (h_fiber'.mono fun _ hz ↦ hz.2)
      _ ≤ √((∫ z, 2 * ∫ y, (σ_sq y : ℝ) ∂condDistrib Y Z μ z ∂(μ.map Z)) *
            ∫ z, divZ z ∂(μ.map Z)) := hcs
      _ = √(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) * ∫ z, divZ z ∂(μ.map Z)) := by rw [h_σ_eq]
  have h_Z_le := minExpectedRiskReal_le_integral_condIndep (μ := μ) (X := X)
    hY hZ hl hl₀ hf hint_bar
  have h_sub_le : ∫ zyx, h zyx.2 ∂((μ.map Z) ⊗ₘ ηYX) - ∫ zyx, h zyx.2 ∂((μ.map Z) ⊗ₘ κYX) ≤
      |∫ zyx, h zyx.2 ∂((μ.map Z) ⊗ₘ κYX) - ∫ zyx, h zyx.2 ∂((μ.map Z) ⊗ₘ ηYX)| := by
    rw [abs_sub_comm]; exact le_abs_self _
  linarith

private lemma minExpectedRiskReal_sub_integral_le_alphaJS {Ω 𝒴 𝒳 𝓩 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒴] [MeasurableSpace 𝒳] [MeasurableSpace 𝓩]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : 𝒴 → 𝒴 → ℝ} {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    {f : 𝒳 → 𝒴} (hf : Measurable f) (hint : Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ)
    {σ_sq : 𝒴 → ℝ≥0} (hσ_meas : Measurable σ_sq)
    (hσ_int : Integrable (fun ω ↦ (σ_sq (Y ω) : ℝ)) μ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsubG : ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
      IsCenteredSubgaussian (fun x ↦ l y (f x)) (σ_sq y)
        (alphaCondMixture α (Kernel.sectR (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z)
          (condDistrib X Z μ z) y)) :
    Integrable (fun zyx : 𝓩 × 𝒴 × 𝒳 ↦ l zyx.2.1 (f zyx.2.2))
        ((μ.map Z) ⊗ₘ (condDistrib Y Z μ ×ₖ condDistrib X Z μ)) ∧
      minExpectedRiskReal l Y Z μ - ∫ ω, l (Y ω) (f (X ω)) ∂μ ≤
        √((2 * ∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) / (α * (1 - α)) *
          (condAlphaJensenShannonDiv α (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ)
            (condDistrib Y Z μ ×ₖ condDistrib X Z μ) (μ.map Z)).toReal) := by
  have hPZ : IsProbabilityMeasure (μ.map Z) := ⟨by rw [Measure.map_apply hZ .univ]; simp⟩
  let κYX : Kernel 𝓩 (𝒴 × 𝒳) := condDistrib (fun ω ↦ (Y ω, X ω)) Z μ
  let ηYX : Kernel 𝓩 (𝒴 × 𝒳) := condDistrib Y Z μ ×ₖ condDistrib X Z μ
  have h_fiber : ∀ᵐ z ∂(μ.map Z),
      Integrable (fun yx : 𝒴 × 𝒳 ↦ l yx.1 (f yx.2))
        ((condDistrib Y Z μ ⊗ₖ condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z) →
      Integrable (fun y : 𝒴 ↦ (σ_sq y : ℝ)) (condDistrib Y Z μ z) →
      Integrable (fun yx : 𝒴 × 𝒳 ↦ l yx.1 (f yx.2))
        ((condDistrib Y Z μ z).prod (condDistrib X Z μ z)) ∧
      |∫ yx, l yx.1 (f yx.2)
          ∂((condDistrib Y Z μ ⊗ₖ condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z) -
        ∫ yx, l yx.1 (f yx.2) ∂((condDistrib Y Z μ z).prod (condDistrib X Z μ z))| ≤
        √((2 * ∫ y, (σ_sq y : ℝ) ∂condDistrib Y Z μ z) *
          ((alphaJensenShannonDiv α (κYX z) (ηYX z)).toReal / (α * (1 - α)))) := by
    filter_upwards [condDistrib_prod_ae_eq_compProd (μ := μ) hY hX hZ, hsubG]
      with z hz hsubz hhz hσz
    have hz' : κYX z = condDistrib Y Z μ z ⊗ₘ
        Kernel.sectR (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z :=
      hz.trans (Kernel.compProd_apply_eq_compProd_sectR _ _ z)
    rw [Kernel.compProd_apply_eq_compProd_sectR] at hhz ⊢
    rw [show ηYX z = (condDistrib Y Z μ z).prod (condDistrib X Z μ z) from
        Kernel.prod_apply _ _ _, hz']
    simpa only using alphaJS_kernel_decoupling_bound (h := fun yx : 𝒴 × 𝒳 ↦ l yx.1 (f yx.2))
      (hl.comp (measurable_fst.prodMk (hf.comp measurable_snd))) hhz hσz hα₀ hα₁ hsubz
  obtain ⟨hint_bar, hbd⟩ := minExpectedRiskReal_sub_integral_le_of_fiber_bound hY hX hZ hl hl₀ hf
    hint hσ_meas hσ_int (fun _ ↦ by positivity)
    ((integrable_toReal_alphaJensenShannonDiv (κ := κYX) (η := ηYX) hα₀ hα₁).div_const
      (α * (1 - α))) h_fiber
  refine ⟨hint_bar, hbd.trans_eq ?_⟩
  rw [integral_div, toReal_condAlphaJensenShannonDiv_eq_integral hα₀ hα₁]
  congr 1; ring

/-- Two-sided bound on the magnitude of excess minimum risk for a Markov chain $Y \to X \to Z$
via conditional skewed $\alpha$-Jensen–Shannon divergence. -/
theorem abs_excessMinRisk_le_alphaJS {Ω 𝒴 𝒳 𝓩 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : 𝒴 → 𝒴 → ℝ} {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hmarkov : Y ⟂ᵢ[X, hX; μ] Z)
    {f : 𝒳 → 𝒴} (hf : IsOptimalEstimator l Y X μ f) (hfin : minExpectedRisk l Y X μ ≠ ⊤)
    {σ_sq : 𝒴 → ℝ≥0} (hσ_meas : Measurable σ_sq)
    (hσ_int : Integrable (fun ω ↦ (σ_sq (Y ω) : ℝ)) μ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsubG : ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
      IsCenteredSubgaussian (fun x ↦ l y (f x)) (σ_sq y)
        (alphaCondMixture α (Kernel.sectR (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z)
          (condDistrib X Z μ z) y)) :
    |excessMinRisk l Y X Z μ| ≤
      √((2 * ∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) / (α * (1 - α)) *
        (condAlphaJensenShannonDiv α (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ)
          (condDistrib Y Z μ ×ₖ condDistrib X Z μ) (μ.map Z)).toReal) := by
  have hint : Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ := by
    refine ⟨(hl.comp (hY.prodMk (hf.measurable.comp hX))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, show (fun ω ↦ ‖l (Y ω) (f (X ω))‖ₑ) =
      fun ω ↦ ENNReal.ofReal (l (Y ω) (f (X ω))) by ext ω; exact Real.eNorm_of_nonneg (hl₀ _ _),
      ← expectedRisk_def, hf.expectedRisk_eq]
    exact hfin.lt_top
  obtain ⟨hint_bar, hbd⟩ := minExpectedRiskReal_sub_integral_le_alphaJS
    hY hX hZ hl hl₀ hf.measurable hint hσ_meas hσ_int hα₀ hα₁ hsubG
  have hZ_fin := minExpectedRisk_ne_top_of_integrable_condIndep hY hZ hl hf.measurable hint_bar
  rw [abs_of_nonneg (excessMinRisk_nonneg hY hX hZ hl hmarkov hZ_fin), excessMinRisk_def,
    hf.minExpectedRiskReal_eq_integral hl₀ hint]
  exact hbd

/-- Upper bound on the excess minimum risk $L_l^*(Y \mid Z) - L_l^*(Y \mid X)$ for a Markov chain
$Y \to X \to Z$ in terms of conditional skewed $\alpha$-Jensen–Shannon divergence
$D_{\mathrm{JS}}^{\alpha}(P_{Y,X \mid Z} \Vert P_{Y \mid Z} P_{X \mid Z} \mid P_Z)$ for
$\alpha \in (0, 1)$. -/
theorem excessMinRisk_le_alphaJS {Ω 𝒴 𝒳 𝓩 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : 𝒴 → 𝒴 → ℝ} {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hmarkov : Y ⟂ᵢ[X, hX; μ] Z)
    {f : 𝒳 → 𝒴} (hf : IsOptimalEstimator l Y X μ f) (hfin : minExpectedRisk l Y X μ ≠ ⊤)
    {σ_sq : 𝒴 → ℝ≥0} (hσ_meas : Measurable σ_sq)
    (hσ_int : Integrable (fun ω ↦ (σ_sq (Y ω) : ℝ)) μ)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsubG : ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
      IsCenteredSubgaussian (fun x ↦ l y (f x)) (σ_sq y)
        (alphaCondMixture α (Kernel.sectR (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z)
          (condDistrib X Z μ z) y)) :
    excessMinRisk l Y X Z μ ≤
      √((2 * ∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) / (α * (1 - α)) *
        (condAlphaJensenShannonDiv α (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ)
          (condDistrib Y Z μ ×ₖ condDistrib X Z μ) (μ.map Z)).toReal) :=
  (le_abs_self _).trans
    (abs_excessMinRisk_le_alphaJS hY hX hZ hl hl₀ hmarkov hf hfin hσ_meas hσ_int hα₀ hα₁ hsubG)

end ExcessRiskAlphaJS

/-! ### 3. Specialization to Bounded Non-Negative Loss Functions -/

section BoundedLoss

/-- Two-sided bound on the magnitude of excess minimum risk for a bounded non-negative loss
$0 \le l(y, y') \le M$ along a Markov chain $Y \to X \to Z$ in terms of conditional skewed
$\alpha$-Jensen–Shannon divergence. -/
theorem abs_excessMinRisk_le_alphaJS_of_bounded {Ω 𝒴 𝒳 𝓩 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : 𝒴 → 𝒴 → ℝ} {M : ℝ} {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hlM : ∀ y y', l y y' ≤ M) (hmarkov : Y ⟂ᵢ[X, hX; μ] Z)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    |excessMinRisk l Y X Z μ| ≤
      (M / √2) * √((condAlphaJensenShannonDiv α (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ)
        (condDistrib Y Z μ ×ₖ condDistrib X Z μ) (μ.map Z)).toReal / (α * (1 - α))) := by
  obtain ⟨y₀⟩ := ‹Nonempty 𝒴›
  have hM : 0 ≤ M := (hl₀ y₀ y₀).trans (hlM y₀ y₀)
  let σ_sq : 𝒴 → ℝ≥0 := fun _ ↦ ⟨M ^ 2 / 4, by positivity⟩
  set J : ℝ := (condAlphaJensenShannonDiv α (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ)
    (condDistrib Y Z μ ×ₖ condDistrib X Z μ) (μ.map Z)).toReal
  set B : ℝ := (M / √2) * √(J / (α * (1 - α)))
  have hper_f : ∀ {f : 𝒳 → 𝒴}, Measurable f →
      Integrable (fun zyx : 𝓩 × 𝒴 × 𝒳 ↦ l zyx.2.1 (f zyx.2.2))
        ((μ.map Z) ⊗ₘ (condDistrib Y Z μ ×ₖ condDistrib X Z μ)) ∧
      Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ ∧
      minExpectedRiskReal l Y Z μ - ∫ ω, l (Y ω) (f (X ω)) ∂μ ≤ B := by
    intro f hf
    have hint_f : Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ :=
      Integrable.of_bound (hl.comp (hY.prodMk (hf.comp hX))).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hl₀ _ _)]; exact hlM _ _)
    have hsub_f : ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
        IsCenteredSubgaussian (fun x ↦ l y (f x)) (σ_sq y)
          (alphaCondMixture α (Kernel.sectR (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z)
            (condDistrib X Z μ z) y) := by
      refine Filter.Eventually.of_forall fun z ↦ Filter.Eventually.of_forall fun y ↦ ?_
      have hM_prob := (isMarkovKernel_alphaCondMixture hα₀.le hα₁.le
        (Kernel.sectR (condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z)
        (condDistrib X Z μ z)).isProbabilityMeasure y
      exact isCenteredSubgaussian_of_mem_Icc hM
        (hl.comp (measurable_const.prodMk hf)).aemeasurable
        (Filter.Eventually.of_forall fun x ↦ ⟨hl₀ y (f x), hlM y (f x)⟩)
    obtain ⟨hint_bar, hbd⟩ := minExpectedRiskReal_sub_integral_le_alphaJS
      hY hX hZ hl hl₀ hf hint_f measurable_const (integrable_const _) hα₀ hα₁ hsub_f
    refine ⟨hint_bar, hint_f, hbd.trans_eq ?_⟩
    have h_const_int : ∫ _ω : Ω, (σ_sq (Y _ω) : ℝ) ∂μ = M ^ 2 / 4 := by
      change ∫ _ω : Ω, M ^ 2 / 4 ∂μ = M ^ 2 / 4; simp
    rw [h_const_int, show (2 * (M ^ 2 / 4)) / (α * (1 - α)) * J =
        (M / √2) ^ 2 * (J / (α * (1 - α))) by rw [div_pow, Real.sq_sqrt zero_le_two]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hZ_fin : minExpectedRisk l Y Z μ ≠ ⊤ :=
    minExpectedRisk_ne_top_of_integrable_condIndep hY hZ hl measurable_const
      (hper_f (f := fun _ ↦ y₀) measurable_const).1
  have hX_fin : minExpectedRisk l Y X μ ≠ ⊤ :=
    ne_top_of_le_ne_top (expectedRisk_ne_top (hper_f (f := fun _ ↦ y₀) measurable_const).2.1)
      (minExpectedRisk_le_of_measurable measurable_const)
  have h_le_inf : ENNReal.ofReal (minExpectedRiskReal l Y Z μ - B) ≤ minExpectedRisk l Y X μ := by
    rw [minExpectedRisk_def]
    refine le_iInf₂ fun f hf ↦ ?_
    obtain ⟨_, hint_f, hbd_f⟩ := hper_f hf
    rw [ENNReal.ofReal_le_iff_le_toReal (expectedRisk_ne_top hint_f),
      toReal_expectedRisk_eq_integral hl₀ hint_f]
    linarith
  have h_upper : excessMinRisk l Y X Z μ ≤ B := by
    rw [ENNReal.ofReal_le_iff_le_toReal hX_fin, ← minExpectedRiskReal_def] at h_le_inf
    rw [excessMinRisk_def]; linarith
  rwa [abs_of_nonneg (excessMinRisk_nonneg hY hX hZ hl hmarkov hZ_fin)]

/-- Excess minimum risk upper bound for bounded non-negative loss $0 \le l(y, y') \le M$ along a
Markov chain $Y \to X \to Z$ in terms of conditional skewed $\alpha$-Jensen–Shannon divergence. -/
theorem excessMinRisk_le_alphaJS_of_bounded {Ω 𝒴 𝒳 𝓩 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {l : 𝒴 → 𝒴 → ℝ} {M : ℝ} {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hlM : ∀ y y', l y y' ≤ M) (hmarkov : Y ⟂ᵢ[X, hX; μ] Z)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    excessMinRisk l Y X Z μ ≤
      (M / √2) * √((condAlphaJensenShannonDiv α (condDistrib (fun ω ↦ (Y ω, X ω)) Z μ)
        (condDistrib Y Z μ ×ₖ condDistrib X Z μ) (μ.map Z)).toReal / (α * (1 - α))) :=
  (le_abs_self _).trans
    (abs_excessMinRisk_le_alphaJS_of_bounded hY hX hZ hl hl₀ hlM hmarkov hα₀ hα₁)

end BoundedLoss

end Papers.arxiv_2505_24117
