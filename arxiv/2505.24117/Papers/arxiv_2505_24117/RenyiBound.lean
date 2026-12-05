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

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_24117.Defs

import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.MetricSpace.Polish

/-!
# Rényi Divergence-Based Upper Bounds on Excess Minimum Risk

Variational formula for Rényi divergence, sub-Gaussian decoupling inequality under non-constant
sub-Gaussian parameters, Rényi divergence upper bounds on excess minimum risk for Markov chains
$Y \to X \to Z$, $\alpha \to 1^-$ conditional Kullback–Leibler and Shannon mutual-information
limits, and bounded-loss Hoeffding corollaries for *"Bounds on the Excess Minimum Risk via
Generalized Information Divergence Measures"* (`arXiv:2505.24117v1`) by Ananya Omanwar, Fady
Alajaji, and Tamás Linder. All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_24117.renyi_variational_lower_bound`,
  `Papers.arxiv_2505_24117.renyi_variational_lower_bound_toReal`: variational lower bound for
  Rényi divergence $D_\alpha(P \Vert Q)$ across $\alpha \in (0, 1) \cup (1, \infty)$.
* `Papers.arxiv_2505_24117.abs_integral_sub_le_sqrt_renyiDiv`,
  `Papers.arxiv_2505_24117.renyi_decoupling_bound_ae`,
  `Papers.arxiv_2505_24117.renyi_decoupling_bound`,
  `Papers.arxiv_2505_24117.ofReal_renyi_decoupling_bound`: pointwise and joint sub-Gaussian
  decoupling bounds via conditional Rényi divergence.
* `Papers.arxiv_2505_24117.minExpectedRisk_le_expectedRisk_add_renyi`,
  `Papers.arxiv_2505_24117.minExpectedRisk_le_minExpectedRisk_add_renyi`,
  `Papers.arxiv_2505_24117.excessMinRisk_le_renyi`,
  `Papers.arxiv_2505_24117.abs_excessMinRisk_le_renyi`,
  `Papers.arxiv_2505_24117.excessMinRisk_le_renyi_euclidean`: excess minimum risk upper bounds
  via conditional Rényi divergence under target-dependent sub-Gaussian parameters.
* `Papers.arxiv_2505_24117.tendsto_condRenyiDiv_ofReal_nhdsLT_one`,
  `Papers.arxiv_2505_24117.mutualInfoRV_add_condKlDiv_eq`,
  `Papers.arxiv_2505_24117.excessMinRisk_le_condKlDiv`,
  `Papers.arxiv_2505_24117.excessMinRisk_le_mutualInfoRV`: $\alpha \to 1^-$ limit and
  Markov-chain conditional Kullback–Leibler and mutual-information bounds.
* `Papers.arxiv_2505_24117.excessMinRisk_le_renyi_of_bounded`,
  `Papers.arxiv_2505_24117.excessMinRisk_le_renyi_of_bddAbove`,
  `Papers.arxiv_2505_24117.excessMinRisk_le_condKlDiv_of_bounded`,
  `Papers.arxiv_2505_24117.excessMinRisk_le_mutualInfoRV_of_bounded`: bounded-loss Hoeffding
  corollaries and their $\alpha \to 1^-$ mutual-information limits.

## Source correspondence

Corresponds to `paper.tex` Subsection 3.1
(`\label{sec-renyi-div-bnd}`, `paper.tex:211–407`):
* `\label{RVRformula}` (`paper.tex:218–223`): `renyi_variational_lower_bound`,
  `renyi_variational_lower_bound_toReal`.
* `\label{Decoup}`,
  `\label{LE}` (`paper.tex:230–296`): `abs_integral_sub_le_sqrt_renyiDiv`,
  `integrable_prod_of_renyi_decoupling`, `renyi_decoupling_bound_ae`, `renyi_decoupling_bound`,
  `ofReal_renyi_decoupling_bound`.
* `\label{Mtheorem}`,
  `\label{TI2}` (`paper.tex:309–357`): `minExpectedRisk_le_expectedRisk_add_renyi`,
  `minExpectedRisk_le_minExpectedRisk_add_renyi`, `excessMinRisk_le_renyi`,
  `abs_excessMinRisk_le_renyi`, `excessMinRisk_le_renyi_euclidean`.
* `\label{RemMIB}`, `\label{MIB}` (`paper.tex:361–369`):
  `tendsto_condRenyiDiv_ofReal_nhdsLT_one`, `mutualInfoRV_add_condKlDiv_eq`,
  `toReal_condKlDiv_eq_mutualInfoRV_sub`, `excessMinRisk_le_condKlDiv`,
  `excessMinRisk_le_mutualInfoRV`.
* `\label{CorR}`, `\label{MIB1}` (`paper.tex:377–407`):
  `excessMinRisk_le_renyi_of_bounded`, `excessMinRisk_le_renyi_of_bddAbove`,
  `excessMinRisk_le_condKlDiv_of_bounded`, `excessMinRisk_le_mutualInfoRV_of_bounded`,
  `tendsto_bounded_renyi_factor_nhdsLT_one`.
-/

public section

namespace Papers.arxiv_2505_24117

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Variational Formula for Rényi Divergence -/

section VariationalFormula

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extended-real variational lower bound for Rényi divergence $D_\alpha(P \Vert Q)$ of order
$\alpha \in (0, \infty) \setminus \{1\}$ between probability measures $P$ and $Q$. -/
theorem renyi_variational_lower_bound (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    {g : Ω → ℝ} (hg : Measurable g)
    (hP : Integrable (fun x ↦ Real.exp ((α - 1) * g x)) P)
    (hQ : Integrable (fun x ↦ Real.exp (α * g x)) Q) :
    ENNReal.ofReal ((α / (α - 1)) * Real.log (∫ x, Real.exp ((α - 1) * g x) ∂P) -
        Real.log (∫ x, Real.exp (α * g x) ∂Q)) ≤
      InformationTheory.renyiDiv (ENNReal.ofReal α) P Q :=
  InformationTheory.renyiDiv_ge_sub_log_integral_exp P Q hα₀ hα₁ hg hP hQ

/-- Real-valued variational lower bound for finite Rényi divergence $D_\alpha(P \Vert Q) < \infty$
of order $\alpha \in (0, \infty) \setminus \{1\}$ between probability measures $P$ and $Q$. -/
theorem renyi_variational_lower_bound_toReal (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    {g : Ω → ℝ} (hg : Measurable g)
    (hP : Integrable (fun x ↦ Real.exp ((α - 1) * g x)) P)
    (hQ : Integrable (fun x ↦ Real.exp (α * g x)) Q)
    (hfin : InformationTheory.renyiDiv (ENNReal.ofReal α) P Q ≠ ⊤) :
    (α / (α - 1)) * Real.log (∫ x, Real.exp ((α - 1) * g x) ∂P) -
        Real.log (∫ x, Real.exp (α * g x) ∂Q) ≤
      (InformationTheory.renyiDiv (ENNReal.ofReal α) P Q).toReal :=
  InformationTheory.sub_log_integral_exp_le_toReal_renyiDiv P Q hα₀ hα₁ hg hP hQ hfin

end VariationalFormula

/-! ### 2. Sub-Gaussian Rényi Decoupling Bound -/

section Decoupling

private lemma integrable_and_integral_sqrt_mul_le {𝒰 : Type*} [MeasurableSpace 𝒰]
    {μ : Measure 𝒰} {A B : 𝒰 → ℝ} (hA₀ : ∀ u, 0 ≤ A u) (hB₀ : ∀ u, 0 ≤ B u)
    (hA : Integrable A μ) (hB : Integrable B μ) :
    Integrable (fun u ↦ √(A u * B u)) μ ∧
      ∫ u, √(A u * B u) ∂μ ≤ √((∫ u, A u ∂μ) * (∫ u, B u ∂μ)) := by
  have hsm : AEStronglyMeasurable (fun u ↦ √(A u * B u)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (hA.aestronglyMeasurable.mul
      hB.aestronglyMeasurable)
  have hFA : AEMeasurable (fun u ↦ ENNReal.ofReal (A u)) μ :=
    hA.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hFB : AEMeasurable (fun u ↦ ENNReal.ofReal (B u)) μ :=
    hB.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hp : (0 : ℝ) ≤ 1 / 2 := by positivity
  have hpt : ∀ u, ENNReal.ofReal (√(A u * B u)) =
      ENNReal.ofReal (A u) ^ (1 / 2 : ℝ) * ENNReal.ofReal (B u) ^ (1 / 2 : ℝ) := fun u ↦ by
    rw [Real.sqrt_mul (hA₀ u), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg (hA₀ u) hp, ENNReal.ofReal_rpow_of_nonneg (hB₀ u) hp]
  have hle : ∫⁻ u, ENNReal.ofReal (√(A u * B u)) ∂μ ≤
      ENNReal.ofReal (√((∫ u, A u ∂μ) * (∫ u, B u ∂μ))) := by
    calc ∫⁻ u, ENNReal.ofReal (√(A u * B u)) ∂μ
        = ∫⁻ u, ENNReal.ofReal (A u) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (B u) ^ (1 / 2 : ℝ) ∂μ := lintegral_congr hpt
      _ ≤ (∫⁻ u, ENNReal.ofReal (A u) ∂μ) ^ (1 / 2 : ℝ) *
            (∫⁻ u, ENNReal.ofReal (B u) ∂μ) ^ (1 / 2 : ℝ) := by
          simpa only [Pi.mul_apply] using
            ENNReal.lintegral_mul_norm_pow_le hFA hFB hp hp (by norm_num)
      _ = ENNReal.ofReal (√((∫ u, A u ∂μ) * (∫ u, B u ∂μ))) := by
          have hIA : 0 ≤ ∫ u, A u ∂μ := integral_nonneg hA₀
          have hIB : 0 ≤ ∫ u, B u ∂μ := integral_nonneg hB₀
          rw [← ofReal_integral_eq_lintegral_ofReal hA (Eventually.of_forall hA₀),
            ← ofReal_integral_eq_lintegral_ofReal hB (Eventually.of_forall hB₀),
            Real.sqrt_mul hIA, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ENNReal.ofReal_rpow_of_nonneg hIA hp, ENNReal.ofReal_rpow_of_nonneg hIB hp]
  have hint : Integrable (fun u ↦ √(A u * B u)) μ := by
    refine ⟨hsm, ?_⟩
    change ∫⁻ u, ‖√(A u * B u)‖ₑ ∂μ < ⊤
    simp_rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp ?_⟩
  rwa [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)] at hle

private lemma integral_abs_sub_le_of_isCenteredSubgaussian {𝒱 : Type*} [MeasurableSpace 𝒱]
    {ν : Measure 𝒱} {f : 𝒱 → ℝ} {c : ℝ≥0} (hf : IsCenteredSubgaussian f c ν) :
    ∫ v, |f v - ∫ v', f v' ∂ν| ∂ν ≤ 2 * Real.exp (1 / 2) * √(c : ℝ) := by
  have hsub := isCenteredSubgaussian_iff.mp hf
  set Z : 𝒱 → ℝ := fun v ↦ f v - ∫ v', f v' ∂ν
  have hZ_int : Integrable (fun v ↦ |Z v|) ν :=
    (ProbabilityTheory.HasSubgaussianMGF.integrable hsub).abs
  have hbound : ∀ t : ℝ, 0 < t → t * ∫ v, |Z v| ∂ν ≤ 2 * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
    intro t ht
    have hpt : ∀ v, t * |Z v| ≤ Real.exp (t * Z v) + Real.exp ((-t) * Z v) := fun v ↦ by
      rcases le_total 0 (Z v) with h0 | h0
      · rw [abs_of_nonneg h0]
        linarith [Real.add_one_le_exp (t * Z v), Real.exp_pos ((-t) * Z v)]
      · rw [abs_of_nonpos h0]
        have : t * -Z v = (-t) * Z v := by ring
        linarith [Real.add_one_le_exp ((-t) * Z v), Real.exp_pos (t * Z v)]
    calc t * ∫ v, |Z v| ∂ν
        = ∫ v, t * |Z v| ∂ν := (integral_const_mul t _).symm
      _ ≤ ∫ v, (Real.exp (t * Z v) + Real.exp ((-t) * Z v)) ∂ν :=
          integral_mono (hZ_int.const_mul t)
            ((hsub.integrable_exp_mul t).add (hsub.integrable_exp_mul (-t))) hpt
      _ = ProbabilityTheory.mgf Z ν t + ProbabilityTheory.mgf Z ν (-t) :=
          integral_add (hsub.integrable_exp_mul t) (hsub.integrable_exp_mul (-t))
      _ ≤ Real.exp ((c : ℝ) * t ^ 2 / 2) + Real.exp ((c : ℝ) * (-t) ^ 2 / 2) :=
          add_le_add (hsub.mgf_le t) (hsub.mgf_le (-t))
      _ = 2 * Real.exp ((c : ℝ) * t ^ 2 / 2) := by rw [neg_sq]; ring
  rcases eq_or_lt_of_le (NNReal.coe_nonneg c) with hc0 | hc_pos
  · rw [← hc0, Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h := hbound (2 / ε) (by positivity)
    rw [← hc0, zero_mul, zero_div, Real.exp_zero, mul_one, div_mul_eq_mul_div,
      div_le_iff₀ hε] at h
    linarith
  · have hsc : 0 < √(c : ℝ) := Real.sqrt_pos.mpr hc_pos
    have h := hbound (√(c : ℝ))⁻¹ (inv_pos.mpr hsc)
    have hsq : (c : ℝ) * ((√(c : ℝ))⁻¹) ^ 2 / 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt hc_pos.le, mul_inv_cancel₀ hc_pos.ne']
    rw [hsq, inv_mul_le_iff₀ hsc] at h
    linarith

/-- Pointwise sub-Gaussian Rényi expectation-difference bound: if $f$ is centered
$c$-sub-Gaussian under two probability measures $\mu$ and $\nu$ and
$D_\alpha(\mu \Vert \nu) < \infty$ for $\alpha \in (0, 1)$, then
$\bigl|\int f\,d\mu - \int f\,d\nu\bigr| \le \sqrt{2 c \, D_\alpha(\mu \Vert \nu) / \alpha}$. -/
theorem abs_integral_sub_le_sqrt_renyiDiv {𝒱 : Type*} [MeasurableSpace 𝒱]
    (μ ν : Measure 𝒱) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : 𝒱 → ℝ} (hf : Measurable f) {c : ℝ≥0} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hμ : IsCenteredSubgaussian f c μ) (hν : IsCenteredSubgaussian f c ν)
    (hfin : InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν ≠ ⊤) :
    |∫ v, f v ∂μ - ∫ v, f v ∂ν| ≤
      √(2 * (c : ℝ) * (InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν).toReal / α) := by
  set m₁ : ℝ := ∫ v, f v ∂μ
  set m₂ : ℝ := ∫ v, f v ∂ν
  set D : ℝ := (InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν).toReal
  have hsub_neg : α - 1 < 0 := sub_lt_zero.mpr hα₁
  have hdiv_neg : α / (α - 1) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hα₀.le hsub_neg.le
  have hquad : ∀ t : ℝ, 0 ≤ (α * (c : ℝ) / 2) * t ^ 2 + (-(α * (m₁ - m₂))) * t + D := fun t ↦ by
    have hP_int : Integrable (fun v ↦ Real.exp ((α - 1) * (t * f v))) μ := by
      simpa only [mul_assoc] using hμ.integrable_exp_mul ((α - 1) * t)
    have hQ_int : Integrable (fun v ↦ Real.exp (α * (t * f v))) ν := by
      simpa only [mul_assoc] using hν.integrable_exp_mul (α * t)
    have hvar := renyi_variational_lower_bound_toReal μ ν hα₀ hα₁.ne (hf.const_mul t)
      hP_int hQ_int hfin
    have hlogμ := hμ.log_integral_exp_le ((α - 1) * t)
    have hlogν := hν.log_integral_exp_le (α * t)
    simp only [mul_assoc] at hlogμ hlogν
    have hmulμ := mul_le_mul_of_nonpos_left hlogμ hdiv_neg
    have hcomb : (α / (α - 1)) * (((α - 1) * t) * m₁ + (c : ℝ) * ((α - 1) * t) ^ 2 / 2) -
        ((α * t) * m₂ + (c : ℝ) * (α * t) ^ 2 / 2) ≤ D := by linarith
    have halg : (α / (α - 1)) * (((α - 1) * t) * m₁ + (c : ℝ) * ((α - 1) * t) ^ 2 / 2) -
        ((α * t) * m₂ + (c : ℝ) * (α * t) ^ 2 / 2) =
        α * (m₁ - m₂) * t - (α * (c : ℝ) / 2) * t ^ 2 := by
      field_simp [hsub_neg.ne]; ring
    rw [halg] at hcomb; linarith
  have hdisc := sq_le_four_mul_of_forall_quad_nonneg (by positivity) hquad
  have hsq : (m₁ - m₂) ^ 2 ≤ 2 * (c : ℝ) * D / α := by
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hα₀)
    calc α ^ 2 * (m₁ - m₂) ^ 2 = (-(α * (m₁ - m₂))) ^ 2 := by ring
      _ ≤ 4 * (α * (c : ℝ) / 2) * D := hdisc
      _ = α ^ 2 * (2 * (c : ℝ) * D / α) := by field_simp [hα₀.ne']; ring
  exact Real.sqrt_sq_eq_abs (m₁ - m₂) ▸ Real.sqrt_le_sqrt hsq

private lemma renyi_decoupling_kernel_aux {𝒰 𝒱 : Type*} [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒱] [MeasurableSpace.CountableOrCountablyGenerated 𝒰 𝒱]
    (μ_U : Measure 𝒰) [IsProbabilityMeasure μ_U] (κ : Kernel 𝒰 𝒱) [IsMarkovKernel κ]
    (ν_V : Measure 𝒱) [IsProbabilityMeasure ν_V] {h : 𝒰 × 𝒱 → ℝ} (hh : Measurable h)
    {σ_sq : 𝒰 → ℝ≥0} (hσ_int : Integrable (fun u ↦ (σ_sq u : ℝ)) μ_U)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsub_V : ∀ᵐ u ∂μ_U, IsCenteredSubgaussian (fun v ↦ h (u, v)) (σ_sq u) ν_V)
    (hsub_κ : ∀ᵐ u ∂μ_U, IsCenteredSubgaussian (fun v ↦ h (u, v)) (σ_sq u) (κ u))
    (hfin : InformationTheory.condRenyiDiv (ENNReal.ofReal α) κ
      (Kernel.const 𝒰 ν_V) μ_U ≠ ⊤)
    (hh_int : Integrable h (μ_U ⊗ₘ κ)) :
    Integrable h (μ_U.prod ν_V) ∧
      |∫ uv, h uv ∂(μ_U ⊗ₘ κ) - ∫ uv, h uv ∂(μ_U.prod ν_V)| ≤
        √(2 * (∫ u, (σ_sq u : ℝ) ∂μ_U) *
          ((InformationTheory.condRenyiDiv (ENNReal.ofReal α) κ
            (Kernel.const 𝒰 ν_V) μ_U).toReal / α)) := by
  set αe : ℝ≥0∞ := ENNReal.ofReal α
  set η : Kernel 𝒰 𝒱 := Kernel.const 𝒰 ν_V
  set m₁ : 𝒰 → ℝ := fun u ↦ ∫ v, h (u, v) ∂(κ u)
  set m₂ : 𝒰 → ℝ := fun u ↦ ∫ v, h (u, v) ∂ν_V
  have hm₁_sm : StronglyMeasurable m₁ := hh.stronglyMeasurable.integral_kernel_prod_right'
  have hm₂_sm : StronglyMeasurable m₂ := hh.stronglyMeasurable.integral_prod_right'
  have hD_meas : Measurable fun u ↦ InformationTheory.renyiDiv αe (κ u) (η u) :=
    InformationTheory.measurable_renyiDiv κ η αe
  have hfin_int : ∫⁻ u, InformationTheory.renyiDiv αe (κ u) (η u) ∂μ_U ≠ ⊤ :=
    InformationTheory.condRenyiDiv_def αe κ η μ_U ▸ hfin
  have hD_lt : ∀ᵐ u ∂μ_U, InformationTheory.renyiDiv αe (κ u) (η u) < ⊤ :=
    ae_lt_top hD_meas hfin_int
  have hD_int : Integrable (fun u ↦ (InformationTheory.renyiDiv αe (κ u) (η u)).toReal / α) μ_U :=
    (integrable_toReal_of_lintegral_ne_top hD_meas.aemeasurable hfin_int).div_const α
  obtain ⟨hR_int, hR_le⟩ := integrable_and_integral_sqrt_mul_le
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (hσ_int.const_mul 2) hD_int
  have hpt_ae : ∀ᵐ u ∂μ_U, |m₁ u - m₂ u| ≤
      √((2 * (σ_sq u : ℝ)) * ((InformationTheory.renyiDiv αe (κ u) (η u)).toReal / α)) := by
    filter_upwards [hsub_κ, hsub_V, hD_lt] with u hκu hνu hDu
    have hhu : Measurable fun v ↦ h (u, v) := hh.comp (measurable_const.prodMk measurable_id)
    simpa only [η, Kernel.const_apply, mul_div_assoc] using
      abs_integral_sub_le_sqrt_renyiDiv (κ u) ν_V hhu hα₀ hα₁ hκu hνu hDu.ne
  have hdiff_sm : StronglyMeasurable (fun u ↦ m₁ u - m₂ u) := hm₁_sm.sub hm₂_sm
  have hsub_int : Integrable (fun u ↦ m₁ u - m₂ u) μ_U :=
    Integrable.mono' hR_int hdiff_sm.aestronglyMeasurable
      (hpt_ae.mono fun u hu ↦ by rw [Real.norm_eq_abs]; exact hu)
  have hdiff_le : ∫ u, |m₁ u - m₂ u| ∂μ_U ≤
      √(2 * (∫ u, (σ_sq u : ℝ) ∂μ_U) *
        ((InformationTheory.condRenyiDiv αe κ η μ_U).toReal / α)) := by
    calc ∫ u, |m₁ u - m₂ u| ∂μ_U
        ≤ ∫ u, √((2 * (σ_sq u : ℝ)) *
            ((InformationTheory.renyiDiv αe (κ u) (η u)).toReal / α)) ∂μ_U :=
          integral_mono_ae hsub_int.abs hR_int hpt_ae
      _ ≤ √((∫ u, 2 * (σ_sq u : ℝ) ∂μ_U) *
            (∫ u, (InformationTheory.renyiDiv αe (κ u) (η u)).toReal / α ∂μ_U)) := hR_le
      _ = √(2 * (∫ u, (σ_sq u : ℝ) ∂μ_U) *
            ((InformationTheory.condRenyiDiv αe κ η μ_U).toReal / α)) := by
          rw [integral_const_mul, integral_div,
            InformationTheory.toReal_condRenyiDiv αe κ η μ_U hfin]
  have hm₁_int : Integrable m₁ μ_U := by
    refine ⟨hm₁_sm.aestronglyMeasurable, ?_⟩
    calc ∫⁻ u, ‖m₁ u‖ₑ ∂μ_U
        ≤ ∫⁻ u, ∫⁻ v, ‖h (u, v)‖ₑ ∂(κ u) ∂μ_U :=
          lintegral_mono fun u ↦ eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ uv, ‖h uv‖ₑ ∂(μ_U ⊗ₘ κ) := (Measure.lintegral_compProd hh.eNorm).symm
      _ < ⊤ := hh_int.hasFiniteIntegral
  have hm₂_int : Integrable m₂ μ_U :=
    (hm₁_int.sub hsub_int).congr (Eventually.of_forall fun u ↦ by dsimp; ring)
  have hsqrt_σ_int : Integrable (fun u ↦ √(σ_sq u : ℝ)) μ_U :=
    (integrable_and_integral_sqrt_mul_le (fun _ ↦ NNReal.coe_nonneg _)
      (fun _ ↦ zero_le_one) hσ_int (integrable_const 1)).1.congr
      (Eventually.of_forall fun u ↦ by simp)
  have hh_prod_int : Integrable h (μ_U.prod ν_V) := by
    refine ⟨hh.aestronglyMeasurable, ?_⟩
    have hinner : ∀ᵐ u ∂μ_U,
        ∫⁻ v, ‖h (u, v)‖ₑ ∂ν_V ≤
          ENNReal.ofReal (2 * Real.exp (1 / 2) * √(σ_sq u : ℝ) + |m₂ u|) := by
      filter_upwards [hsub_V] with u hνu
      have hhu_int : Integrable (fun v ↦ |h (u, v)|) ν_V := hνu.integrable.abs
      have hdev_int : Integrable (fun v ↦ |h (u, v) - m₂ u|) ν_V :=
        (hνu.integrable.sub (integrable_const _)).abs
      have hle_real : ∫ v, |h (u, v)| ∂ν_V ≤
          2 * Real.exp (1 / 2) * √(σ_sq u : ℝ) + |m₂ u| := by
        calc ∫ v, |h (u, v)| ∂ν_V
            ≤ ∫ v, (|h (u, v) - m₂ u| + |m₂ u|) ∂ν_V :=
              integral_mono hhu_int (hdev_int.add (integrable_const _)) fun v ↦ by
                simpa using abs_add_le (h (u, v) - m₂ u) (m₂ u)
          _ = (∫ v, |h (u, v) - m₂ u| ∂ν_V) + |m₂ u| := by
              rw [integral_add hdev_int (integrable_const _), integral_const, probReal_univ,
                smul_eq_mul, one_mul]
          _ ≤ 2 * Real.exp (1 / 2) * √(σ_sq u : ℝ) + |m₂ u| :=
              add_le_add_left (integral_abs_sub_le_of_isCenteredSubgaussian hνu) _
      have heq : ∫⁻ v, ‖h (u, v)‖ₑ ∂ν_V = ENNReal.ofReal (∫ v, |h (u, v)| ∂ν_V) := by
        rw [ofReal_integral_eq_lintegral_ofReal hhu_int
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        exact lintegral_congr fun v ↦ Real.eNorm_eq_ofReal_abs (h (u, v))
      exact heq ▸ ENNReal.ofReal_le_ofReal hle_real
    have hmaj_int : Integrable (fun u ↦ 2 * Real.exp (1 / 2) * √(σ_sq u : ℝ) + |m₂ u|) μ_U :=
      (hsqrt_σ_int.const_mul _).add hm₂_int.abs
    change ∫⁻ uv, ‖h uv‖ₑ ∂(μ_U.prod ν_V) < ⊤
    rw [lintegral_prod _ hh.eNorm.aemeasurable]
    exact lt_of_le_of_lt (lintegral_mono_ae hinner)
      (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm _) hmaj_int.hasFiniteIntegral)
  refine ⟨hh_prod_int, ?_⟩
  rw [Measure.integral_compProd hh_int, integral_prod h hh_prod_int,
    ← integral_sub hm₁_int hm₂_int]
  exact abs_integral_le_integral_abs.trans hdiff_le

section RVDecoupling

variable {Ω 𝒰 𝒱 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒰] [MeasurableSpace 𝒱]
  [StandardBorelSpace 𝒱] [Nonempty 𝒱] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : Ω → 𝒰} {V : Ω → 𝒱} {h : 𝒰 × 𝒱 → ℝ} {σ_sq : 𝒰 → ℝ≥0} {α : ℝ}

/-- Under the hypotheses of the Rényi decoupling bound with finite conditional Rényi divergence
and $h(U, V) \in L^1(\mu)$, $h$ is automatically integrable under the decoupled product
measure $P_U \times P_V$. -/
theorem integrable_prod_of_renyi_decoupling (hU : Measurable U) (hV : Measurable V)
    (hh : Measurable h) (hσ_meas : Measurable σ_sq)
    (hσ_int : Integrable (fun ω ↦ (σ_sq (U ω) : ℝ)) μ)
    (hh_int : Integrable (fun ω ↦ h (U ω, V ω)) μ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsub_V : ∀ᵐ u ∂(μ.map U), IsCenteredSubgaussian (fun v ↦ h (u, v)) (σ_sq u) (μ.map V))
    (hsub_cond : ∀ᵐ u ∂(μ.map U),
      IsCenteredSubgaussian (fun v ↦ h (u, v)) (σ_sq u) (condDistrib V U μ u))
    (hfin : InformationTheory.condRenyiDiv (ENNReal.ofReal α) (condDistrib V U μ)
      (Kernel.const 𝒰 (μ.map V)) (μ.map U) ≠ ⊤) :
    Integrable h ((μ.map U).prod (μ.map V)) := by
  have : IsProbabilityMeasure (μ.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure (μ.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr ‹_›
  have hσ_map : Integrable (fun u ↦ (σ_sq u : ℝ)) (μ.map U) :=
    (integrable_map_measure hσ_meas.coe_nnreal_real.aestronglyMeasurable
      hU.aemeasurable).mpr hσ_int
  have hh_comp : Integrable h ((μ.map U) ⊗ₘ condDistrib V U μ) := by
    rw [compProd_map_condDistrib hU.aemeasurable hV.aemeasurable]
    exact (integrable_map_measure hh.aestronglyMeasurable (hU.prodMk hV).aemeasurable).mpr hh_int
  exact (renyi_decoupling_kernel_aux (μ.map U) (condDistrib V U μ) (μ.map V) hh hσ_map
    hα₀ hα₁ hsub_V hsub_cond hfin hh_comp).1

/-- Almost-everywhere Rényi decoupling bound: if $h(u, V)$ is centered $\sigma^2(u)$-sub-Gaussian
under $P_V$ and $P_{V \mid U = u}$ for $P_U$-a.e. $u$ with $\mathbb{E}[\sigma^2(U)] < \infty$
and $D_\alpha(P_{V \mid U} \Vert P_V \mid P_U) < \infty$ for $\alpha \in (0, 1)$, then
$\bigl|\mathbb{E}[h(U, V)] - \mathbb{E}[h(\bar{U}, \bar{V})]\bigr| \le
  \sqrt{2 \mathbb{E}[\sigma^2(U)] \, D_\alpha(P_{V \mid U} \Vert P_V \mid P_U) / \alpha}$. -/
theorem renyi_decoupling_bound_ae (hU : Measurable U) (hV : Measurable V)
    (hh : Measurable h) (hσ_meas : Measurable σ_sq)
    (hσ_int : Integrable (fun ω ↦ (σ_sq (U ω) : ℝ)) μ)
    (hh_int : Integrable (fun ω ↦ h (U ω, V ω)) μ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsub_V : ∀ᵐ u ∂(μ.map U), IsCenteredSubgaussian (fun v ↦ h (u, v)) (σ_sq u) (μ.map V))
    (hsub_cond : ∀ᵐ u ∂(μ.map U),
      IsCenteredSubgaussian (fun v ↦ h (u, v)) (σ_sq u) (condDistrib V U μ u))
    (hfin : InformationTheory.condRenyiDiv (ENNReal.ofReal α) (condDistrib V U μ)
      (Kernel.const 𝒰 (μ.map V)) (μ.map U) ≠ ⊤) :
    |∫ ω, h (U ω, V ω) ∂μ - ∫ uv, h uv ∂((μ.map U).prod (μ.map V))| ≤
      √(2 * (∫ ω, (σ_sq (U ω) : ℝ) ∂μ) *
        ((InformationTheory.condRenyiDiv (ENNReal.ofReal α) (condDistrib V U μ)
          (Kernel.const 𝒰 (μ.map V)) (μ.map U)).toReal / α)) := by
  have : IsProbabilityMeasure (μ.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure (μ.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).mpr ‹_›
  have hσ_asm : AEStronglyMeasurable (fun u ↦ (σ_sq u : ℝ)) (μ.map U) :=
    hσ_meas.coe_nnreal_real.aestronglyMeasurable
  have hσ_map : Integrable (fun u ↦ (σ_sq u : ℝ)) (μ.map U) :=
    (integrable_map_measure hσ_asm hU.aemeasurable).mpr hσ_int
  have hh_comp : Integrable h ((μ.map U) ⊗ₘ condDistrib V U μ) := by
    rw [compProd_map_condDistrib hU.aemeasurable hV.aemeasurable]
    exact (integrable_map_measure hh.aestronglyMeasurable (hU.prodMk hV).aemeasurable).mpr hh_int
  have hmain := (renyi_decoupling_kernel_aux (μ.map U) (condDistrib V U μ) (μ.map V) hh hσ_map
    hα₀ hα₁ hsub_V hsub_cond hfin hh_comp).2
  have hI1 : ∫ uv, h uv ∂((μ.map U) ⊗ₘ condDistrib V U μ) = ∫ ω, h (U ω, V ω) ∂μ := by
    rw [compProd_map_condDistrib hU.aemeasurable hV.aemeasurable,
      integral_map (hU.prodMk hV).aemeasurable hh.aestronglyMeasurable]
  rwa [hI1, integral_map hU.aemeasurable hσ_asm] at hmain

/-- Rényi decoupling bound under pointwise-in-$u$ sub-Gaussianity on $P_V$ and $P_{V \mid U = u}$
for $\alpha \in (0, 1)$. -/
theorem renyi_decoupling_bound (hU : Measurable U) (hV : Measurable V)
    (hh : Measurable h) (hσ_meas : Measurable σ_sq)
    (hσ_int : Integrable (fun ω ↦ (σ_sq (U ω) : ℝ)) μ)
    (hh_int : Integrable (fun ω ↦ h (U ω, V ω)) μ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsub_V : ∀ u : 𝒰, IsCenteredSubgaussian (fun v ↦ h (u, v)) (σ_sq u) (μ.map V))
    (hsub_cond : ∀ u : 𝒰,
      IsCenteredSubgaussian (fun v ↦ h (u, v)) (σ_sq u) (condDistrib V U μ u))
    (hfin : InformationTheory.condRenyiDiv (ENNReal.ofReal α) (condDistrib V U μ)
      (Kernel.const 𝒰 (μ.map V)) (μ.map U) ≠ ⊤) :
    |∫ ω, h (U ω, V ω) ∂μ - ∫ uv, h uv ∂((μ.map U).prod (μ.map V))| ≤
      √(2 * (∫ ω, (σ_sq (U ω) : ℝ) ∂μ) *
        ((InformationTheory.condRenyiDiv (ENNReal.ofReal α) (condDistrib V U μ)
          (Kernel.const 𝒰 (μ.map V)) (μ.map U)).toReal / α)) :=
  renyi_decoupling_bound_ae hU hV hh hσ_meas hσ_int hh_int hα₀ hα₁
    (Eventually.of_forall hsub_V) (Eventually.of_forall hsub_cond) hfin

/-- Extended-real Rényi decoupling bound in `ℝ≥0∞`, holding unconditionally (even when
$D_\alpha(P_{V \mid U} \Vert P_V \mid P_U) = \infty$) for positive sub-Gaussian parameters
$\sigma^2(u) > 0$. -/
theorem ofReal_renyi_decoupling_bound (hU : Measurable U) (hV : Measurable V)
    (hh : Measurable h) (hσ_meas : Measurable σ_sq) (hσ_pos : ∀ u : 𝒰, 0 < σ_sq u)
    (hσ_int : Integrable (fun ω ↦ (σ_sq (U ω) : ℝ)) μ)
    (hh_int : Integrable (fun ω ↦ h (U ω, V ω)) μ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsub_V : ∀ u : 𝒰, IsCenteredSubgaussian (fun v ↦ h (u, v)) (σ_sq u) (μ.map V))
    (hsub_cond : ∀ u : 𝒰,
      IsCenteredSubgaussian (fun v ↦ h (u, v)) (σ_sq u) (condDistrib V U μ u)) :
    ENNReal.ofReal |∫ ω, h (U ω, V ω) ∂μ - ∫ uv, h uv ∂((μ.map U).prod (μ.map V))| ≤
      (2 * ENNReal.ofReal (∫ ω, (σ_sq (U ω) : ℝ) ∂μ) *
        (InformationTheory.condRenyiDiv (ENNReal.ofReal α) (condDistrib V U μ)
          (Kernel.const 𝒰 (μ.map V)) (μ.map U) / ENNReal.ofReal α)) ^ (1 / 2 : ℝ) := by
  set D := InformationTheory.condRenyiDiv (ENNReal.ofReal α) (condDistrib V U μ)
    (Kernel.const 𝒰 (μ.map V)) (μ.map U)
  by_cases hfin : D = ⊤
  · have hE_pos : 0 < ∫ ω, (σ_sq (U ω) : ℝ) ∂μ :=
      (integral_pos_iff_support_of_nonneg (fun _ ↦ NNReal.coe_nonneg _) hσ_int).mpr <| by
        have hsupp : Function.support (fun ω ↦ (σ_sq (U ω) : ℝ)) = Set.univ :=
          Set.eq_univ_of_forall fun ω ↦ (NNReal.coe_pos.mpr (hσ_pos (U ω))).ne'
        rw [hsupp, measure_univ]; exact zero_lt_one
    have h2E_ne : 2 * ENNReal.ofReal (∫ ω, (σ_sq (U ω) : ℝ) ∂μ) ≠ 0 :=
      mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.mpr hE_pos).ne'
    rw [hfin, ENNReal.top_div_of_lt_top ENNReal.ofReal_lt_top, ENNReal.mul_top h2E_ne,
      ENNReal.top_rpow_of_pos (by positivity)]
    exact le_top
  · have hreal :=
      renyi_decoupling_bound hU hV hh hσ_meas hσ_int hh_int hα₀ hα₁ hsub_V hsub_cond hfin
    have hE₀ : 0 ≤ ∫ ω, (σ_sq (U ω) : ℝ) ∂μ := integral_nonneg fun _ ↦ NNReal.coe_nonneg _
    calc ENNReal.ofReal |∫ ω, h (U ω, V ω) ∂μ - ∫ uv, h uv ∂((μ.map U).prod (μ.map V))|
        ≤ ENNReal.ofReal (√(2 * (∫ ω, (σ_sq (U ω) : ℝ) ∂μ) * (D.toReal / α))) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = (2 * ENNReal.ofReal (∫ ω, (σ_sq (U ω) : ℝ) ∂μ) *
            (D / ENNReal.ofReal α)) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow,
            ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat, ENNReal.ofReal_div_of_pos hα₀, ENNReal.ofReal_toReal hfin]

end RVDecoupling

end Decoupling

/-! ### 3. Excess Minimum Risk Bound via Rényi Divergence -/

section ExcessMinRiskRenyi

variable {Ω 𝒴 𝒳 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝓩] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
  {l : 𝒴 → 𝒴 → ℝ} {f : 𝒳 → 𝒴} {σ_sq : 𝒴 → ℝ≥0} {α : ℝ}

omit [StandardBorelSpace 𝒴] [Nonempty 𝒴] in
private lemma condDistrib_swap_ae_eq (hY : Measurable Y) (hX : Measurable X)
    (hZ : Measurable Z) :
    condDistrib X (fun ω ↦ (Z ω, Y ω)) μ =ᵐ[μ.map (fun ω ↦ (Z ω, Y ω))]
      (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ).comap Prod.swap measurable_swap := by
  refine condDistrib_ae_eq_of_measure_eq_compProd (hZ.prodMk hY).aemeasurable hX.aemeasurable ?_
  ext s hs
  have heq_map : μ.map (fun ω ↦ (Z ω, Y ω)) = (μ.map (fun ω ↦ (Y ω, Z ω))).map Prod.swap := by
    rw [Measure.map_map measurable_swap (hY.prodMk hZ)]; rfl
  let Φ : (𝒴 × 𝓩) × 𝒳 ≃ᵐ (𝓩 × 𝒴) × 𝒳 :=
    MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl 𝒳)
  have hmap_Φ : (μ.map (fun ω ↦ ((Y ω, Z ω), X ω))).map Φ =
      μ.map (fun ω ↦ ((Z ω, Y ω), X ω)) := by
    rw [Measure.map_map Φ.measurable ((hY.prodMk hZ).prodMk hX)]; rfl
  rw [← hmap_Φ, Measure.map_apply Φ.measurable hs,
    ← compProd_map_condDistrib (hY.prodMk hZ).aemeasurable hX.aemeasurable,
    Measure.compProd_apply (Φ.measurable hs), Measure.compProd_apply hs, heq_map,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_swap]
  rfl

private lemma lintegral_condRenyiDiv_condDistrib_eq (hY : Measurable Y) (hX : Measurable X)
    (hZ : Measurable Z) (β : ℝ≥0∞) :
    ∫⁻ z, InformationTheory.condRenyiDiv β
        ((condDistrib X (fun ω ↦ (Z ω, Y ω)) μ).comap (Prod.mk z) measurable_prodMk_left)
        (Kernel.const 𝒴 (condDistrib X Z μ z)) (condDistrib Y Z μ z) ∂(μ.map Z) =
      InformationTheory.condRenyiDiv β (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
        ((condDistrib X Z μ).comap Prod.snd measurable_snd)
        (μ.map (fun ω ↦ (Y ω, Z ω))) := by
  let κ_ZY := condDistrib X (fun ω ↦ (Z ω, Y ω)) μ
  let κ_YZ := condDistrib X (fun ω ↦ (Y ω, Z ω)) μ
  let η_ZY : Kernel (𝓩 × 𝒴) 𝒳 := (condDistrib X Z μ).comap Prod.fst measurable_fst
  let η_YZ : Kernel (𝒴 × 𝓩) 𝒳 := (condDistrib X Z μ).comap Prod.snd measurable_snd
  have hm_ZY : Measurable fun zy : 𝓩 × 𝒴 ↦ InformationTheory.renyiDiv β (κ_ZY zy) (η_ZY zy) :=
    InformationTheory.measurable_renyiDiv κ_ZY η_ZY β
  have hm_YZ : Measurable fun yz : 𝒴 × 𝓩 ↦ InformationTheory.renyiDiv β (κ_YZ yz) (η_YZ yz) :=
    InformationTheory.measurable_renyiDiv κ_YZ η_YZ β
  simp_rw [InformationTheory.condRenyiDiv_def, Kernel.comap_apply, Kernel.const_apply]
  rw [show (∫⁻ z, ∫⁻ y, InformationTheory.renyiDiv β (κ_ZY (z, y)) (condDistrib X Z μ z)
        ∂(condDistrib Y Z μ z) ∂(μ.map Z)) =
      ∫⁻ zy, InformationTheory.renyiDiv β (κ_ZY zy) (η_ZY zy) ∂(μ.map (fun ω ↦ (Z ω, Y ω))) by
    rw [← compProd_map_condDistrib hZ.aemeasurable hY.aemeasurable,
      Measure.lintegral_compProd hm_ZY]; rfl]
  have hcongr : (fun zy : 𝓩 × 𝒴 ↦ InformationTheory.renyiDiv β (κ_ZY zy) (η_ZY zy)) =ᵐ[
      μ.map (fun ω ↦ (Z ω, Y ω))]
      fun zy ↦ InformationTheory.renyiDiv β (κ_YZ zy.swap) (η_YZ zy.swap) :=
    (condDistrib_swap_ae_eq hY hX hZ).mono fun zy hzy ↦ by dsimp [η_ZY, η_YZ]; rw [hzy]; rfl
  have hswap_map : (μ.map (fun ω ↦ (Y ω, Z ω))).map Prod.swap = μ.map (fun ω ↦ (Z ω, Y ω)) := by
    rw [Measure.map_map measurable_swap (hY.prodMk hZ)]; rfl
  rw [lintegral_congr_ae hcongr, ← hswap_map]
  exact (lintegral_map (μ := μ.map (fun ω ↦ (Y ω, Z ω)))
    (f := fun zy ↦ InformationTheory.renyiDiv β (κ_YZ zy.swap) (η_YZ zy.swap))
    (hm_YZ.comp measurable_swap) measurable_swap).trans <| by simp_rw [Prod.swap_swap]; rfl

/-- Per-estimator extended-real Rényi risk comparison: for any measurable predictor
$f : \mathcal{X} \to \mathcal{Y}$ whose non-negative loss $l(y, f(X))$ is conditionally
$\sigma^2(y)$-sub-Gaussian under $P_{X \mid Z}$ and $P_{X \mid Y, Z}$,
$L_l^*(Y \mid Z) \le \mathbb{E}[l(Y, f(X))] +
  \sqrt{2 \mathbb{E}[\sigma^2(Y)] \, D_\alpha(P_{X \mid Y, Z} \Vert P_{X \mid Z} \mid P_{Y, Z})
    / \alpha}$. -/
theorem minExpectedRisk_le_expectedRisk_add_renyi
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y') (hf : Measurable f)
    (hσ_meas : Measurable σ_sq) (hσ_int : Integrable (fun ω ↦ (σ_sq (Y ω) : ℝ)) μ)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsub_XZ : ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
      IsCenteredSubgaussian (fun x ↦ l y (f x)) (σ_sq y) (condDistrib X Z μ z))
    (hsub_XYZ : ∀ᵐ yz ∂(μ.map (fun ω ↦ (Y ω, Z ω))),
      IsCenteredSubgaussian (fun x ↦ l yz.1 (f x)) (σ_sq yz.1)
        (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ yz))
    (hfin : InformationTheory.condRenyiDiv (ENNReal.ofReal α)
      (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
      ((condDistrib X Z μ).comap Prod.snd measurable_snd)
      (μ.map (fun ω ↦ (Y ω, Z ω))) ≠ ⊤) :
    minExpectedRisk l Y Z μ ≤
      expectedRisk l Y X f μ +
        ENNReal.ofReal (√(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) *
          ((InformationTheory.condRenyiDiv (ENNReal.ofReal α)
            (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
            ((condDistrib X Z μ).comap Prod.snd measurable_snd)
            (μ.map (fun ω ↦ (Y ω, Z ω)))).toReal / α))) := by
  by_cases hf_top : expectedRisk l Y X f μ = ⊤
  · rw [hf_top, top_add]; exact le_top
  have : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr ‹_›
  let h : 𝒴 × 𝒳 → ℝ := fun yx ↦ l yx.1 (f yx.2)
  have hh : Measurable h := hl.comp (measurable_fst.prodMk (hf.comp measurable_snd))
  have hl_int : Integrable (fun ω ↦ l (Y ω) (f (X ω))) μ := by
    refine ⟨(hh.comp (hY.prodMk hX)).aestronglyMeasurable, ?_⟩
    change ∫⁻ ω, ‖l (Y ω) (f (X ω))‖ₑ ∂μ < ⊤
    simp_rw [Real.eNorm_eq_ofReal (hl₀ _ _), ← expectedRisk_def]
    exact Ne.lt_top hf_top
  set αe : ℝ≥0∞ := ENNReal.ofReal α
  let κ_ZY := condDistrib X (fun ω ↦ (Z ω, Y ω)) μ
  let κ_z : 𝓩 → Kernel 𝒴 𝒳 := fun z ↦ κ_ZY.comap (Prod.mk z) measurable_prodMk_left
  let D_z : 𝓩 → ℝ≥0∞ := fun z ↦
    InformationTheory.condRenyiDiv αe (κ_z z)
      (Kernel.const 𝒴 (condDistrib X Z μ z)) (condDistrib Y Z μ z)
  have hD_tot : ∫⁻ z, D_z z ∂(μ.map Z) =
      InformationTheory.condRenyiDiv αe (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
        ((condDistrib X Z μ).comap Prod.snd measurable_snd)
        (μ.map (fun ω ↦ (Y ω, Z ω))) :=
    lintegral_condRenyiDiv_condDistrib_eq hY hX hZ αe
  have hDz_meas : Measurable D_z := by
    have hm_inner : Measurable fun zy : 𝓩 × 𝒴 ↦
        InformationTheory.renyiDiv αe (κ_ZY zy) (condDistrib X Z μ zy.1) :=
      InformationTheory.measurable_renyiDiv κ_ZY
        ((condDistrib X Z μ).comap Prod.fst measurable_fst) αe
    simpa only [D_z, InformationTheory.condRenyiDiv_def, κ_z, Kernel.comap_apply,
      Kernel.const_apply] using hm_inner.lintegral_kernel_prod_right' (κ := condDistrib Y Z μ)
  have hDz_lt : ∀ᵐ z ∂(μ.map Z), D_z z < ⊤ := ae_lt_top hDz_meas (hD_tot.symm ▸ hfin)
  have hsub_ZY : ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
      IsCenteredSubgaussian (fun x ↦ h (y, x)) (σ_sq y) (κ_z z y) := by
    have hm : (μ.map (fun ω ↦ (Z ω, Y ω))).map Prod.swap = μ.map (fun ω ↦ (Y ω, Z ω)) := by
      rw [Measure.map_map measurable_swap (hZ.prodMk hY)]; rfl
    have hae1 : ∀ᵐ zy ∂(μ.map (fun ω ↦ (Z ω, Y ω))),
        IsCenteredSubgaussian (fun x ↦ l zy.2 (f x)) (σ_sq zy.2)
          (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ zy.swap) :=
      ae_of_ae_map measurable_swap.aemeasurable (hm ▸ hsub_XYZ)
    have hae2 : ∀ᵐ zy ∂((μ.map Z) ⊗ₘ condDistrib Y Z μ),
        IsCenteredSubgaussian (fun x ↦ h (zy.2, x)) (σ_sq zy.2) (κ_ZY zy) := by
      rw [compProd_map_condDistrib hZ.aemeasurable hY.aemeasurable]
      filter_upwards [hae1, condDistrib_swap_ae_eq hY hX hZ] with zy h1 h2
      rw [h2]; exact h1
    exact Measure.ae_ae_of_ae_compProd hae2
  have hσ_zy_meas : Measurable (fun zy : 𝓩 × 𝒴 ↦ (σ_sq zy.2 : ℝ)) :=
    hσ_meas.coe_nnreal_real.comp measurable_snd
  have hσ_zy_int : Integrable (fun zy : 𝓩 × 𝒴 ↦ (σ_sq zy.2 : ℝ))
      ((μ.map Z) ⊗ₘ condDistrib Y Z μ) := by
    rw [compProd_map_condDistrib hZ.aemeasurable hY.aemeasurable]
    exact (integrable_map_measure hσ_zy_meas.aestronglyMeasurable
      (hZ.prodMk hY).aemeasurable).mpr hσ_int
  have hl_zyx_int : Integrable (fun zyx : 𝓩 × 𝒴 × 𝒳 ↦ h zyx.2)
      ((μ.map Z) ⊗ₘ condDistrib (fun ω ↦ (Y ω, X ω)) Z μ) := by
    rw [compProd_map_condDistrib hZ.aemeasurable (hY.prodMk hX).aemeasurable]
    exact (integrable_map_measure (hh.comp measurable_snd).aestronglyMeasurable
      (hZ.prodMk (hY.prodMk hX)).aemeasurable).mpr hl_int
  let S_z : 𝓩 → ℝ := fun z ↦ ∫ y, (σ_sq y : ℝ) ∂(condDistrib Y Z μ z)
  have hSz_int : Integrable S_z (μ.map Z) := by
    have hcomp := (Measure.integrable_compProd_iff hσ_zy_meas.aestronglyMeasurable).mp hσ_zy_int
    refine Integrable.mono hcomp.2
      (hσ_zy_meas.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    exact (norm_integral_le_integral_norm _).trans_eq
      (Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)).symm
  have hSz_eq : ∫ z, S_z z ∂(μ.map Z) = ∫ ω, (σ_sq (Y ω) : ℝ) ∂μ := by
    rw [← Measure.integral_compProd hσ_zy_int,
      compProd_map_condDistrib hZ.aemeasurable hY.aemeasurable,
      integral_map (hZ.prodMk hY).aemeasurable hσ_zy_meas.aestronglyMeasurable]
  have hDz_real_int : Integrable (fun z ↦ (D_z z).toReal / α) (μ.map Z) :=
    (integrable_toReal_of_lintegral_ne_top hDz_meas.aemeasurable (hD_tot.symm ▸ hfin)).div_const α
  obtain ⟨hBz_int, hBz_le⟩ := integrable_and_integral_sqrt_mul_le
    (fun _ ↦ mul_nonneg zero_le_two (integral_nonneg fun _ ↦ NNReal.coe_nonneg _))
    (fun _ ↦ by positivity) (hSz_int.const_mul 2) hDz_real_int
  let M₁_z : 𝓩 → ℝ := fun z ↦ ∫ yx, h yx ∂(condDistrib (fun ω ↦ (Y ω, X ω)) Z μ z)
  let M₂_z : 𝓩 → ℝ := fun z ↦ ∫ yx, h yx ∂((condDistrib Y Z μ z).prod (condDistrib X Z μ z))
  have hM₁_int : Integrable M₁_z (μ.map Z) := by
    have hcomp := (Measure.integrable_compProd_iff
      (hh.comp measurable_snd).aestronglyMeasurable).mp hl_zyx_int
    refine Integrable.mono hcomp.2
      ((hh.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
        (κ := condDistrib (fun ω ↦ (Y ω, X ω)) Z μ)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    exact (norm_integral_le_integral_norm _).trans_eq
      (Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)).symm
  have hfiber : ∀ᵐ z ∂(μ.map Z),
      Integrable h ((condDistrib Y Z μ z).prod (condDistrib X Z μ z)) ∧
        |M₁_z z - M₂_z z| ≤ √((2 * S_z z) * ((D_z z).toReal / α)) := by
    filter_upwards [condDistrib_prod_ae_eq_compProd hY hX hZ,
      ((Measure.integrable_compProd_iff hσ_zy_meas.aestronglyMeasurable).1 hσ_zy_int).1,
      ((Measure.integrable_compProd_iff
        (hh.comp measurable_snd).aestronglyMeasurable).1 hl_zyx_int).1,
      hsub_XZ, hsub_ZY, hDz_lt] with z hdis hσz hlz hXZz hZYz hDz
    have hsect : (condDistrib Y Z μ ⊗ₖ condDistrib X (fun ω ↦ (Z ω, Y ω)) μ) z =
        (condDistrib Y Z μ z) ⊗ₘ κ_z z := by
      rw [Kernel.compProd_apply_eq_compProd_sectR]; rfl
    have hlz' : Integrable h ((condDistrib Y Z μ z) ⊗ₘ κ_z z) := by
      rwa [hdis, hsect] at hlz
    have hker := renyi_decoupling_kernel_aux (condDistrib Y Z μ z) (κ_z z)
      (condDistrib X Z μ z) hh hσz hα₀ hα₁ hXZz hZYz hDz.ne hlz'
    refine ⟨hker.1, ?_⟩
    have hM₁_eq : M₁_z z = ∫ yx, h yx ∂((condDistrib Y Z μ z) ⊗ₘ κ_z z) := by
      dsimp [M₁_z]; rw [hdis, hsect]
    exact hM₁_eq ▸ hker.2
  have hdec_int : Integrable (fun zyx : 𝓩 × 𝒴 × 𝒳 ↦ l zyx.2.1 (f zyx.2.2))
      ((μ.map Z) ⊗ₘ (condDistrib Y Z μ ×ₖ condDistrib X Z μ)) := by
    have hsm : StronglyMeasurable (fun zyx : 𝓩 × 𝒴 × 𝒳 ↦ h zyx.2) :=
      (hh.comp measurable_snd).stronglyMeasurable
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    have hinner : ∀ᵐ z ∂(μ.map Z),
        ∫⁻ yx, ‖h yx‖ₑ ∂((condDistrib Y Z μ ×ₖ condDistrib X Z μ) z) ≤
          ENNReal.ofReal (M₁_z z + √((2 * S_z z) * ((D_z z).toReal / α))) := by
      filter_upwards [hfiber] with z ⟨hint_z, _⟩
      rw [Kernel.prod_apply]
      have heq : ∫⁻ yx, ‖h yx‖ₑ ∂((condDistrib Y Z μ z).prod (condDistrib X Z μ z)) =
          ENNReal.ofReal (M₂_z z) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_z (Eventually.of_forall fun _ ↦ hl₀ _ _)]
        exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (hl₀ _ _)
      rw [heq]; refine ENNReal.ofReal_le_ofReal ?_
      have h1 : M₂_z z - M₁_z z ≤ |M₁_z z - M₂_z z| :=
        abs_sub_comm (M₁_z z) (M₂_z z) ▸ le_abs_self _
      linarith
    change ∫⁻ zyx, ‖h zyx.2‖ₑ ∂((μ.map Z) ⊗ₘ (condDistrib Y Z μ ×ₖ condDistrib X Z μ)) < ⊤
    rw [Measure.lintegral_compProd hsm.measurable.eNorm]
    exact lt_of_le_of_lt (lintegral_mono_ae hinner)
      (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm _)
        (hM₁_int.add hBz_int).hasFiniteIntegral)
  have hM₂_int : Integrable M₂_z (μ.map Z) := by
    have hcomp := (Measure.integrable_compProd_iff
      (hh.comp measurable_snd).aestronglyMeasurable).1 hdec_int
    refine Integrable.mono hcomp.2
      (((hh.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
        (κ := condDistrib Y Z μ ×ₖ condDistrib X Z μ)).aestronglyMeasurable.congr
      (Eventually.of_forall fun z ↦ by dsimp [M₂_z]; rw [Kernel.prod_apply]))
      (Eventually.of_forall fun z ↦ ?_)
    rw [Kernel.prod_apply]
    exact (norm_integral_le_integral_norm _).trans_eq
      (Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)).symm
  have hZ_real_le : minExpectedRiskReal l Y Z μ ≤
      (∫ ω, l (Y ω) (f (X ω)) ∂μ) +
        √(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) *
          ((InformationTheory.condRenyiDiv αe
            (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
            ((condDistrib X Z μ).comap Prod.snd measurable_snd)
            (μ.map (fun ω ↦ (Y ω, Z ω)))).toReal / α)) := by
    have hcoupl := minExpectedRiskReal_le_integral_condIndep (μ := μ) hY hZ hl hl₀ hf hdec_int
    have hI_dec : ∫ zyx, l zyx.2.1 (f zyx.2.2)
        ∂((μ.map Z) ⊗ₘ (condDistrib Y Z μ ×ₖ condDistrib X Z μ)) = ∫ z, M₂_z z ∂(μ.map Z) := by
      rw [Measure.integral_compProd hdec_int]
      exact integral_congr_ae
        (Eventually.of_forall fun z ↦ by dsimp [M₂_z]; rw [Kernel.prod_apply])
    have hI_orig : ∫ ω, l (Y ω) (f (X ω)) ∂μ = ∫ z, M₁_z z ∂(μ.map Z) := by
      rw [← Measure.integral_compProd hl_zyx_int,
        compProd_map_condDistrib hZ.aemeasurable (hY.prodMk hX).aemeasurable]
      exact (integral_map (hZ.prodMk (hY.prodMk hX)).aemeasurable
        (hh.comp measurable_snd).aestronglyMeasurable).symm
    have hdiff_bound : |∫ z, M₁_z z ∂(μ.map Z) - ∫ z, M₂_z z ∂(μ.map Z)| ≤
        √(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) *
          ((InformationTheory.condRenyiDiv αe
            (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
            ((condDistrib X Z μ).comap Prod.snd measurable_snd)
            (μ.map (fun ω ↦ (Y ω, Z ω)))).toReal / α)) := by
      calc |∫ z, M₁_z z ∂(μ.map Z) - ∫ z, M₂_z z ∂(μ.map Z)|
          = |∫ z, (M₁_z z - M₂_z z) ∂(μ.map Z)| := by rw [integral_sub hM₁_int hM₂_int]
        _ ≤ ∫ z, |M₁_z z - M₂_z z| ∂(μ.map Z) := abs_integral_le_integral_abs
        _ ≤ ∫ z, √((2 * S_z z) * ((D_z z).toReal / α)) ∂(μ.map Z) :=
            integral_mono_ae (hM₁_int.sub hM₂_int).abs hBz_int (hfiber.mono fun _ hz ↦ hz.2)
        _ ≤ √((∫ z, 2 * S_z z ∂(μ.map Z)) * (∫ z, (D_z z).toReal / α ∂(μ.map Z))) := hBz_le
        _ = _ := by
            have hD_int : ∫ z, (D_z z).toReal ∂(μ.map Z) =
                (InformationTheory.condRenyiDiv αe
                  (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
                  ((condDistrib X Z μ).comap Prod.snd measurable_snd)
                  (μ.map (fun ω ↦ (Y ω, Z ω)))).toReal :=
              (integral_toReal hDz_meas.aemeasurable hDz_lt).trans
                (congrArg ENNReal.toReal hD_tot)
            rw [integral_const_mul, hSz_eq, integral_div, hD_int]
    have hsub_le : ∫ z, M₂_z z ∂(μ.map Z) - ∫ z, M₁_z z ∂(μ.map Z) ≤
        |∫ z, M₁_z z ∂(μ.map Z) - ∫ z, M₂_z z ∂(μ.map Z)| :=
      abs_sub_comm (∫ z, M₁_z z ∂(μ.map Z)) _ ▸ le_abs_self _
    linarith
  have hZ_ne_top : minExpectedRisk l Y Z μ ≠ ⊤ :=
    minExpectedRisk_ne_top_of_integrable_condIndep (X := X) hY hZ hl hf hdec_int
  rw [← ENNReal.ofReal_toReal hZ_ne_top, ← minExpectedRiskReal_def,
    expectedRisk_eq_ofReal_integral hl₀ hl_int,
    ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ hl₀ _ _) (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hZ_real_le

/-- Extended-real additive Rényi bound on minimum expected risk when an optimal estimator $f$
satisfies the conditional $\sigma^2(y)$-sub-Gaussian hypothesis. -/
theorem minExpectedRisk_le_minExpectedRisk_add_renyi
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hf : IsOptimalEstimator l Y X μ f)
    (hσ_meas : Measurable σ_sq) (hσ_int : Integrable (fun ω ↦ (σ_sq (Y ω) : ℝ)) μ)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsub_XZ : ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
      IsCenteredSubgaussian (fun x ↦ l y (f x)) (σ_sq y) (condDistrib X Z μ z))
    (hsub_XYZ : ∀ᵐ yz ∂(μ.map (fun ω ↦ (Y ω, Z ω))),
      IsCenteredSubgaussian (fun x ↦ l yz.1 (f x)) (σ_sq yz.1)
        (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ yz))
    (hfin : InformationTheory.condRenyiDiv (ENNReal.ofReal α)
      (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
      ((condDistrib X Z μ).comap Prod.snd measurable_snd)
      (μ.map (fun ω ↦ (Y ω, Z ω))) ≠ ⊤) :
    minExpectedRisk l Y Z μ ≤
      minExpectedRisk l Y X μ +
        ENNReal.ofReal (√(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) *
          ((InformationTheory.condRenyiDiv (ENNReal.ofReal α)
            (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
            ((condDistrib X Z μ).comap Prod.snd measurable_snd)
            (μ.map (fun ω ↦ (Y ω, Z ω)))).toReal / α))) := by
  rw [← hf.expectedRisk_eq]
  exact minExpectedRisk_le_expectedRisk_add_renyi hY hX hZ hl hl₀ hf.measurable hσ_meas hσ_int
    hα₀ hα₁ hsub_XZ hsub_XYZ hfin

/-- Upper bound on excess minimum risk $L_l^*(Y \mid Z) - L_l^*(Y \mid X)$ in terms of
conditional Rényi divergence $D_\alpha(P_{X \mid Y, Z} \Vert P_{X \mid Z} \mid P_{Y, Z})$
of order $\alpha \in (0, 1)$ under target-dependent conditional $\sigma^2(Y)$-sub-Gaussianity. -/
theorem excessMinRisk_le_renyi
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hf : IsOptimalEstimator l Y X μ f)
    (hσ_meas : Measurable σ_sq) (hσ_int : Integrable (fun ω ↦ (σ_sq (Y ω) : ℝ)) μ)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsub_XZ : ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
      IsCenteredSubgaussian (fun x ↦ l y (f x)) (σ_sq y) (condDistrib X Z μ z))
    (hsub_XYZ : ∀ᵐ yz ∂(μ.map (fun ω ↦ (Y ω, Z ω))),
      IsCenteredSubgaussian (fun x ↦ l yz.1 (f x)) (σ_sq yz.1)
        (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ yz))
    (hX_fin : minExpectedRisk l Y X μ ≠ ⊤)
    (hfin : InformationTheory.condRenyiDiv (ENNReal.ofReal α)
      (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
      ((condDistrib X Z μ).comap Prod.snd measurable_snd)
      (μ.map (fun ω ↦ (Y ω, Z ω))) ≠ ⊤) :
    excessMinRisk l Y X Z μ ≤
      √(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) *
        ((InformationTheory.condRenyiDiv (ENNReal.ofReal α)
          (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
          ((condDistrib X Z μ).comap Prod.snd measurable_snd)
          (μ.map (fun ω ↦ (Y ω, Z ω)))).toReal / α)) := by
  have hadd := minExpectedRisk_le_minExpectedRisk_add_renyi hY hX hZ hl hl₀ hf hσ_meas hσ_int
    hα₀ hα₁ hsub_XZ hsub_XYZ hfin
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hX_fin, ENNReal.ofReal_ne_top⟩) hadd
  rw [ENNReal.toReal_add hX_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← minExpectedRiskReal_def,
    ← minExpectedRiskReal_def] at hreal
  rw [excessMinRisk_def]; linarith

/-- Two-sided Markov-chain Rényi bound $0 \le L_l^*(Y \mid Z) - L_l^*(Y \mid X) \le
\sqrt{2 \mathbb{E}[\sigma^2(Y)] \, D_\alpha(P_{X \mid Y, Z} \Vert P_{X \mid Z} \mid P_{Y, Z})
  / \alpha}$ under $Y \to X \to Z$. -/
theorem abs_excessMinRisk_le_renyi [StandardBorelSpace Ω] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hmarkov : Y ⟂ᵢ[X, hX; μ] Z) (hf : IsOptimalEstimator l Y X μ f)
    (hσ_meas : Measurable σ_sq) (hσ_int : Integrable (fun ω ↦ (σ_sq (Y ω) : ℝ)) μ)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsub_XZ : ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
      IsCenteredSubgaussian (fun x ↦ l y (f x)) (σ_sq y) (condDistrib X Z μ z))
    (hsub_XYZ : ∀ᵐ yz ∂(μ.map (fun ω ↦ (Y ω, Z ω))),
      IsCenteredSubgaussian (fun x ↦ l yz.1 (f x)) (σ_sq yz.1)
        (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ yz))
    (hX_fin : minExpectedRisk l Y X μ ≠ ⊤)
    (hfin : InformationTheory.condRenyiDiv (ENNReal.ofReal α)
      (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
      ((condDistrib X Z μ).comap Prod.snd measurable_snd)
      (μ.map (fun ω ↦ (Y ω, Z ω))) ≠ ⊤) :
    0 ≤ excessMinRisk l Y X Z μ ∧
      excessMinRisk l Y X Z μ ≤
        √(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) *
          ((InformationTheory.condRenyiDiv (ENNReal.ofReal α)
            (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
            ((condDistrib X Z μ).comap Prod.snd measurable_snd)
            (μ.map (fun ω ↦ (Y ω, Z ω)))).toReal / α)) := by
  have hadd := minExpectedRisk_le_minExpectedRisk_add_renyi hY hX hZ hl hl₀ hf hσ_meas hσ_int
    hα₀ hα₁ hsub_XZ hsub_XYZ hfin
  have hZ_fin : minExpectedRisk l Y Z μ ≠ ⊤ :=
    (lt_of_le_of_lt hadd (ENNReal.add_lt_top.mpr ⟨hX_fin.lt_top, ENNReal.ofReal_lt_top⟩)).ne
  exact ⟨excessMinRisk_nonneg hY hX hZ hl hmarkov hZ_fin,
    excessMinRisk_le_renyi hY hX hZ hl hl₀ hf hσ_meas hσ_int hα₀ hα₁ hsub_XZ hsub_XYZ hX_fin hfin⟩

/-- Finite-dimensional Euclidean vector specialization ($Y \in \mathbb{R}^p$,
$X \in \mathbb{R}^q$, $Z \in \mathbb{R}^r$ forming $Y \to X \to Z$) of the Rényi excess
minimum risk bound under pointwise-in-$y$ conditional sub-Gaussianity. -/
theorem excessMinRisk_le_renyi_euclidean [StandardBorelSpace Ω] {p q r : ℕ}
    {Y : Ω → EuclideanSpace ℝ (Fin p)} {X : Ω → EuclideanSpace ℝ (Fin q)}
    {Z : Ω → EuclideanSpace ℝ (Fin r)}
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    {l : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → ℝ}
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hmarkov : Y ⟂ᵢ[X, hX; μ] Z)
    {f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin p)} (hf : IsOptimalEstimator l Y X μ f)
    {σ_sq : EuclideanSpace ℝ (Fin p) → ℝ≥0} (hσ_meas : Measurable σ_sq)
    (hσ_int : Integrable (fun ω ↦ (σ_sq (Y ω) : ℝ)) μ)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hsub_XZ : ∀ᵐ z ∂(μ.map Z), ∀ y : EuclideanSpace ℝ (Fin p),
      IsCenteredSubgaussian (fun x ↦ l y (f x)) (σ_sq y) (condDistrib X Z μ z))
    (hsub_XYZ : ∀ᵐ yz ∂(μ.map (fun ω ↦ (Y ω, Z ω))),
      IsCenteredSubgaussian (fun x ↦ l yz.1 (f x)) (σ_sq yz.1)
        (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ yz))
    (hX_fin : minExpectedRisk l Y X μ ≠ ⊤)
    (hfin : InformationTheory.condRenyiDiv (ENNReal.ofReal α)
      (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
      ((condDistrib X Z μ).comap Prod.snd measurable_snd)
      (μ.map (fun ω ↦ (Y ω, Z ω))) ≠ ⊤) :
    0 ≤ excessMinRisk l Y X Z μ ∧
      excessMinRisk l Y X Z μ ≤
        √(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) *
          ((InformationTheory.condRenyiDiv (ENNReal.ofReal α)
            (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
            ((condDistrib X Z μ).comap Prod.snd measurable_snd)
            (μ.map (fun ω ↦ (Y ω, Z ω)))).toReal / α)) :=
  abs_excessMinRisk_le_renyi hY hX hZ hl hl₀ hmarkov hf hσ_meas hσ_int hα₀ hα₁
    (hsub_XZ.mono fun _ hz ↦ Eventually.of_forall hz) hsub_XYZ hX_fin hfin

end ExcessMinRiskRenyi

/-! ### 4. Limit $\alpha \to 1^-$ and Mutual-Information Excess Risk Bound -/

section MutualInformationLimit

/-- Monotone convergence of conditional Rényi divergence $D_\alpha(\kappa \Vert \eta \mid \nu)$
to conditional Kullback–Leibler divergence $D_1(\kappa \Vert \eta \mid \nu)$ as
$\alpha \to 1^-$. -/
theorem tendsto_condRenyiDiv_ofReal_nhdsLT_one {𝒰 𝒱 : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace 𝒱] [MeasurableSpace.CountableOrCountablyGenerated 𝒰 𝒱]
    (κ η : Kernel 𝒰 𝒱) [IsMarkovKernel κ] [IsMarkovKernel η] (ν : Measure 𝒰) :
    Tendsto (fun α : ℝ ↦ InformationTheory.condRenyiDiv (ENNReal.ofReal α) κ η ν)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (InformationTheory.condRenyiDiv 1 κ η ν)) := by
  let F : ℝ → ℝ≥0∞ := fun α ↦ InformationTheory.condRenyiDiv (ENNReal.ofReal α) κ η ν
  have hmono : Monotone F := fun a b hab ↦ by
    simp only [F, InformationTheory.condRenyiDiv_def]
    exact lintegral_mono fun u ↦ InformationTheory.renyiDiv_mono (ENNReal.ofReal_le_ofReal hab)
  have hle_one : ∀ α ≤ 1, F α ≤ InformationTheory.condRenyiDiv 1 κ η ν := fun α hα ↦ by
    simp only [F, InformationTheory.condRenyiDiv_def]
    exact lintegral_mono fun u ↦ InformationTheory.renyiDiv_mono (ENNReal.ofReal_le_one.mpr hα)
  let a : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have ha_lt : ∀ n, a n < 1 := fun n ↦ sub_lt_self 1 (by positivity)
  have ha_mono : Monotone a := fun m n hmn ↦
    sub_le_sub_left (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)) 1
  have ha_lim : Tendsto a atTop (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ha_lt⟩
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hseq : Tendsto (fun n ↦ F (a n)) atTop
      (nhds (InformationTheory.condRenyiDiv 1 κ η ν)) := by
    simp only [F, InformationTheory.condRenyiDiv_def]
    simp_rw [InformationTheory.renyiDiv_one]
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (InformationTheory.measurable_renyiDiv κ η (ENNReal.ofReal (a n))).aemeasurable)
      (Eventually.of_forall fun u m n hmn ↦
        InformationTheory.renyiDiv_mono (ENNReal.ofReal_le_ofReal (ha_mono hmn)))
      (Eventually.of_forall fun u ↦
        InformationTheory.tendsto_renyiDiv_ofReal_nhdsLT_one.comp ha_lim)
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨N, hN⟩ := ((tendsto_order.mp hseq).1 b hb).exists
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (ha_lt N))] with α hα
    exact hN.trans_le (hmono hα.le)
  · exact eventually_nhdsWithin_of_forall fun α hα ↦ (hle_one α hα.le).trans_lt hb

section MarkovChainMI

variable {Ω 𝒴 𝒳 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝓩] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
  {l : 𝒴 → 𝒴 → ℝ} {f : 𝒳 → 𝒴} {σ_sq : 𝒴 → ℝ≥0}

/-- Markov-chain mutual-information chain rule in `ℝ≥0∞`: under $Y \to X \to Z$,
$I(Z; Y) + D_{\mathrm{KL}}(P_{X \mid Y, Z} \Vert P_{X \mid Z} \mid P_{Y, Z}) = I(X; Y)$. -/
theorem mutualInfoRV_add_condKlDiv_eq [StandardBorelSpace Ω] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hmarkov : Y ⟂ᵢ[X, hX; μ] Z) :
    InformationTheory.mutualInfoRV Z Y μ +
      InformationTheory.condRenyiDiv 1 (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
        ((condDistrib X Z μ).comap Prod.snd measurable_snd)
        (μ.map (fun ω ↦ (Y ω, Z ω))) =
      InformationTheory.mutualInfoRV X Y μ := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure (μ.map (fun ω ↦ (Y ω, Z ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hY.prodMk hZ).aemeasurable).mpr ‹_›
  let κ_XYZ : Kernel (𝒴 × 𝓩) 𝒳 := condDistrib X (fun ω ↦ (Y ω, Z ω)) μ
  let η_XZ : Kernel (𝒴 × 𝓩) 𝒳 := (condDistrib X Z μ).comap Prod.snd measurable_snd
  let μ₁ : Measure ((𝒴 × 𝓩) × 𝒳) := (μ.map (fun ω ↦ (Y ω, Z ω))) ⊗ₘ κ_XYZ
  let μ₂ : Measure ((𝒴 × 𝓩) × 𝒳) := ((μ.map Y).prod (μ.map Z)) ⊗ₘ η_XZ
  have hway1 : InformationTheory.klDiv μ₁ μ₂ =
      InformationTheory.mutualInfoRV Z Y μ +
        InformationTheory.condRenyiDiv 1 κ_XYZ η_XZ (μ.map (fun ω ↦ (Y ω, Z ω))) := by
    rw [InformationTheory.klDiv_compProd_eq_add,
      ← InformationTheory.condRenyiDiv_one_eq_klDiv_compProd,
      InformationTheory.mutualInfoRV_comm hZ.aemeasurable hY.aemeasurable,
      InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def,
      Measure.fst_map_prodMk hY hZ, Measure.snd_map_prodMk hY hZ]
  let e : ((𝒴 × 𝓩) × 𝒳) ≃ᵐ ((𝒳 × 𝒴) × 𝓩) :=
    { toFun := fun p ↦ ((p.2, p.1.1), p.1.2)
      invFun := fun q ↦ ((q.1.2, q.2), q.1.1)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      measurable_toFun :=
        (measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst)
      measurable_invFun :=
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_fst.comp measurable_fst) }
  have hkl_e : InformationTheory.klDiv (μ₁.map e) (μ₂.map e) =
      InformationTheory.klDiv μ₁ μ₂ := by
    refine le_antisymm (InformationTheory.klDiv_map_le (μ := μ₁) (ν := μ₂) e.measurable) ?_
    have hback := InformationTheory.klDiv_map_le (μ := μ₁.map e) (ν := μ₂.map e) e.symm.measurable
    rwa [Measure.map_map e.symm.measurable e.measurable,
      Measure.map_map e.symm.measurable e.measurable,
      show (e.symm ∘ e : (𝒴 × 𝓩) × 𝒳 → (𝒴 × 𝓩) × 𝒳) = id from funext e.left_inv,
      Measure.map_id, Measure.map_id] at hback
  let κ_ZX : Kernel (𝒳 × 𝒴) 𝓩 := (condDistrib Z X μ).comap Prod.fst measurable_fst
  have hμ₁_e : μ₁.map e = (μ.map (fun ω ↦ (X ω, Y ω))) ⊗ₘ κ_ZX := by
    have hμ₁_eq : μ₁.map e = μ.map (fun ω ↦ ((X ω, Y ω), Z ω)) := by
      dsimp [μ₁, κ_XYZ]
      rw [compProd_map_condDistrib (hY.prodMk hZ).aemeasurable hX.aemeasurable,
        Measure.map_map e.measurable ((hY.prodMk hZ).prodMk hX)]
      rfl
    have hjoint : μ.map (fun ω ↦ (X ω, Y ω, Z ω)) =
        (μ.map X) ⊗ₘ (condDistrib Y X μ ×ₖ condDistrib Z X μ) := by
      rw [Measure.compProd_eq_comp_prod]
      exact (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hY hZ hX).mp hmarkov
    rw [hμ₁_eq]
    ext s hs
    have hmap_assoc : (μ.map (fun ω ↦ (X ω, Y ω, Z ω))).map MeasurableEquiv.prodAssoc.symm =
        μ.map (fun ω ↦ ((X ω, Y ω), Z ω)) := by
      rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        (hX.prodMk (hY.prodMk hZ))]; rfl
    rw [← hmap_assoc, Measure.map_apply MeasurableEquiv.prodAssoc.symm.measurable hs, hjoint,
      ← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable,
      Measure.compProd_apply (MeasurableEquiv.prodAssoc.symm.measurable hs),
      Measure.compProd_apply hs,
      Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hs)]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left
      (MeasurableEquiv.prodAssoc.symm.measurable hs))]
    rfl
  have hμ₂_e : μ₂.map e = ((μ.map X).prod (μ.map Y)) ⊗ₘ κ_ZX := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.compProd_apply (e.measurable hs),
      Measure.compProd_apply hs]
    have hm1 : Measurable fun yz : 𝒴 × 𝓩 ↦ η_XZ yz (Prod.mk yz ⁻¹' (e ⁻¹' s)) :=
      Kernel.measurable_kernel_prodMk_left (e.measurable hs)
    have hm2 : Measurable fun xy : 𝒳 × 𝒴 ↦ κ_ZX xy (Prod.mk xy ⁻¹' s) :=
      Kernel.measurable_kernel_prodMk_left hs
    rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable]
    have hinner : ∀ y : 𝒴,
        (∫⁻ z, condDistrib X Z μ z (Prod.mk (y, z) ⁻¹' (e ⁻¹' s)) ∂(μ.map Z)) =
          ∫⁻ x, condDistrib Z X μ x (Prod.mk (x, y) ⁻¹' s) ∂(μ.map X) := fun y ↦ by
      let t : Set (𝒳 × 𝓩) := {xz | ((xz.1, y), xz.2) ∈ s}
      have ht : MeasurableSet t :=
        hs.preimage ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
      have hL : (∫⁻ z, condDistrib X Z μ z (Prod.mk (y, z) ⁻¹' (e ⁻¹' s)) ∂(μ.map Z)) =
          ((μ.map Z) ⊗ₘ condDistrib X Z μ) (Prod.swap ⁻¹' t) := by
        rw [Measure.compProd_apply (measurable_swap ht)]; rfl
      have hR : (∫⁻ x, condDistrib Z X μ x (Prod.mk (x, y) ⁻¹' s) ∂(μ.map X)) =
          ((μ.map X) ⊗ₘ condDistrib Z X μ) t := by
        rw [Measure.compProd_apply ht]; rfl
      rw [hL, hR, compProd_map_condDistrib hZ.aemeasurable hX.aemeasurable,
        compProd_map_condDistrib hX.aemeasurable hZ.aemeasurable,
        Measure.map_apply (hZ.prodMk hX) (measurable_swap ht),
        Measure.map_apply (hX.prodMk hZ) ht]
      rfl
    simp_rw [η_XZ, κ_ZX, Kernel.comap_apply, hinner]
    have hmeas_swap : Measurable fun yx : 𝒴 × 𝒳 ↦
        (condDistrib Z X μ) yx.2 (Prod.mk (yx.2, yx.1) ⁻¹' s) :=
      (Kernel.measurable_kernel_prodMk_left (κ := κ_ZX) hs).comp
        (measurable_snd.prodMk measurable_fst)
    exact lintegral_lintegral_swap hmeas_swap.aemeasurable
  have hway2 : InformationTheory.klDiv μ₁ μ₂ = InformationTheory.mutualInfoRV X Y μ := by
    rw [← hkl_e, hμ₁_e, hμ₂_e, InformationTheory.klDiv_compProd_left,
      InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def,
      Measure.fst_map_prodMk hX hY, Measure.snd_map_prodMk hX hY]
  exact hway1.symm.trans hway2

/-- Real-valued Markov-chain mutual-information difference identity when $I(X; Y) < \infty$:
$D_{\mathrm{KL}}(P_{X \mid Y, Z} \Vert P_{X \mid Z} \mid P_{Y, Z}) = I(X; Y) - I(Z; Y)$. -/
theorem toReal_condKlDiv_eq_mutualInfoRV_sub [StandardBorelSpace Ω]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hmarkov : Y ⟂ᵢ[X, hX; μ] Z) (hfin : InformationTheory.mutualInfoRV X Y μ ≠ ⊤) :
    (InformationTheory.condRenyiDiv 1 (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
      ((condDistrib X Z μ).comap Prod.snd measurable_snd)
      (μ.map (fun ω ↦ (Y ω, Z ω)))).toReal =
      (InformationTheory.mutualInfoRV X Y μ).toReal -
        (InformationTheory.mutualInfoRV Z Y μ).toReal := by
  have hadd := mutualInfoRV_add_condKlDiv_eq hY hX hZ hmarkov
  obtain ⟨hZ_lt, hD_lt⟩ := ENNReal.add_lt_top.mp (hadd.symm ▸ hfin.lt_top)
  have hreal := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add hZ_lt.ne hD_lt.ne] at hreal
  linarith

/-- Conditional Kullback–Leibler upper bound on excess minimum risk obtained in the limit
$\alpha \to 1^-$:
$L_l^*(Y \mid Z) - L_l^*(Y \mid X) \le
  \sqrt{2 \mathbb{E}[\sigma^2(Y)] \,
    D_{\mathrm{KL}}(P_{X \mid Y, Z} \Vert P_{X \mid Z} \mid P_{Y, Z})}$. -/
theorem excessMinRisk_le_condKlDiv
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hf : IsOptimalEstimator l Y X μ f)
    (hσ_meas : Measurable σ_sq) (hσ_int : Integrable (fun ω ↦ (σ_sq (Y ω) : ℝ)) μ)
    (hsub_XZ : ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
      IsCenteredSubgaussian (fun x ↦ l y (f x)) (σ_sq y) (condDistrib X Z μ z))
    (hsub_XYZ : ∀ᵐ yz ∂(μ.map (fun ω ↦ (Y ω, Z ω))),
      IsCenteredSubgaussian (fun x ↦ l yz.1 (f x)) (σ_sq yz.1)
        (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ yz))
    (hX_fin : minExpectedRisk l Y X μ ≠ ⊤)
    (hfin : InformationTheory.condRenyiDiv 1
      (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
      ((condDistrib X Z μ).comap Prod.snd measurable_snd)
      (μ.map (fun ω ↦ (Y ω, Z ω))) ≠ ⊤) :
    excessMinRisk l Y X Z μ ≤
      √(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) *
        (InformationTheory.condRenyiDiv 1
          (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
          ((condDistrib X Z μ).comap Prod.snd measurable_snd)
          (μ.map (fun ω ↦ (Y ω, Z ω)))).toReal) := by
  let κ : Kernel (𝒴 × 𝓩) 𝒳 := condDistrib X (fun ω ↦ (Y ω, Z ω)) μ
  let η : Kernel (𝒴 × 𝓩) 𝒳 := (condDistrib X Z μ).comap Prod.snd measurable_snd
  let ν : Measure (𝒴 × 𝓩) := μ.map (fun ω ↦ (Y ω, Z ω))
  have hlim_D : Tendsto (fun α : ℝ ↦
      (InformationTheory.condRenyiDiv (ENNReal.ofReal α) κ η ν).toReal)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (InformationTheory.condRenyiDiv 1 κ η ν).toReal) :=
    (ENNReal.tendsto_toReal hfin).comp (tendsto_condRenyiDiv_ofReal_nhdsLT_one κ η ν)
  have hlim_rhs : Tendsto (fun α : ℝ ↦
      √(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) *
        ((InformationTheory.condRenyiDiv (ENNReal.ofReal α) κ η ν).toReal / α)))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (√(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) *
        (InformationTheory.condRenyiDiv 1 κ η ν).toReal))) := by
    have hdiv : Tendsto (fun α : ℝ ↦
        (InformationTheory.condRenyiDiv (ENNReal.ofReal α) κ η ν).toReal / α)
        (nhdsWithin 1 (Set.Iio 1))
        (nhds ((InformationTheory.condRenyiDiv 1 κ η ν).toReal / 1)) :=
      hlim_D.div (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) one_ne_zero
    rw [div_one] at hdiv
    exact Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.mul hdiv)
  have hev : ∀ᶠ α : ℝ in nhdsWithin 1 (Set.Iio 1),
      excessMinRisk l Y X Z μ ≤
        √(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) *
          ((InformationTheory.condRenyiDiv (ENNReal.ofReal α) κ η ν).toReal / α)) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, fun _ ⟨h0, h1⟩ ↦ ⟨h0, h1⟩⟩
    filter_upwards [hmem] with α ⟨hα₀, hα₁⟩
    have hfin_α : InformationTheory.condRenyiDiv (ENNReal.ofReal α) κ η ν ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt ?_ hfin.lt_top)
      simp only [InformationTheory.condRenyiDiv_def] at hfin ⊢
      exact lintegral_mono fun _ ↦ InformationTheory.renyiDiv_mono
        (ENNReal.ofReal_le_one.mpr hα₁.le)
    exact excessMinRisk_le_renyi hY hX hZ hl hl₀ hf hσ_meas hσ_int hα₀ hα₁
      hsub_XZ hsub_XYZ hX_fin hfin_α
  exact ge_of_tendsto hlim_rhs hev

/-- Shannon mutual-information excess minimum risk bound under $Y \to X \to Z$:
$L_l^*(Y \mid Z) - L_l^*(Y \mid X) \le
  \sqrt{2 \mathbb{E}[\sigma^2(Y)] \, (I(X; Y) - I(Z; Y))}$. -/
theorem excessMinRisk_le_mutualInfoRV [StandardBorelSpace Ω] [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hmarkov : Y ⟂ᵢ[X, hX; μ] Z) (hf : IsOptimalEstimator l Y X μ f)
    (hσ_meas : Measurable σ_sq) (hσ_int : Integrable (fun ω ↦ (σ_sq (Y ω) : ℝ)) μ)
    (hsub_XZ : ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
      IsCenteredSubgaussian (fun x ↦ l y (f x)) (σ_sq y) (condDistrib X Z μ z))
    (hsub_XYZ : ∀ᵐ yz ∂(μ.map (fun ω ↦ (Y ω, Z ω))),
      IsCenteredSubgaussian (fun x ↦ l yz.1 (f x)) (σ_sq yz.1)
        (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ yz))
    (hX_fin : minExpectedRisk l Y X μ ≠ ⊤)
    (hMI_fin : InformationTheory.mutualInfoRV X Y μ ≠ ⊤) :
    excessMinRisk l Y X Z μ ≤
      √(2 * (∫ ω, (σ_sq (Y ω) : ℝ) ∂μ) *
        ((InformationTheory.mutualInfoRV X Y μ).toReal -
          (InformationTheory.mutualInfoRV Z Y μ).toReal)) := by
  have hadd := mutualInfoRV_add_condKlDiv_eq hY hX hZ hmarkov
  have hD_fin : InformationTheory.condRenyiDiv 1 (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
      ((condDistrib X Z μ).comap Prod.snd measurable_snd)
      (μ.map (fun ω ↦ (Y ω, Z ω))) ≠ ⊤ :=
    (ENNReal.add_lt_top.mp (hadd.symm ▸ hMI_fin.lt_top)).2.ne
  rw [← toReal_condKlDiv_eq_mutualInfoRV_sub hY hX hZ hmarkov hMI_fin]
  exact excessMinRisk_le_condKlDiv hY hX hZ hl hl₀ hf hσ_meas hσ_int
    hsub_XZ hsub_XYZ hX_fin hD_fin

end MarkovChainMI

end MutualInformationLimit

/-! ### 5. Bounded-Loss Hoeffding Corollaries and $\alpha \to 1^-$ Limit -/

section BoundedLoss

variable {Ω 𝒴 𝒳 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝓩] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → 𝒴} {X : Ω → 𝒳} {Z : Ω → 𝓩}
  {l : 𝒴 → 𝒴 → ℝ} {M α : ℝ}

/-- Bounded-loss Rényi excess minimum risk bound (requiring no optimal-estimator existence
assumption): if $0 \le l(y, y') \le M$ for all $y, y' \in \mathcal{Y}$, then for
$\alpha \in (0, 1)$,
$L_l^*(Y \mid Z) - L_l^*(Y \mid X) \le
  \frac{M}{\sqrt{2}}
  \sqrt{D_\alpha(P_{X \mid Y, Z} \Vert P_{X \mid Z} \mid P_{Y, Z}) / \alpha}$. -/
theorem excessMinRisk_le_renyi_of_bounded
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y') (hlM : ∀ y y', l y y' ≤ M)
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hfin : InformationTheory.condRenyiDiv (ENNReal.ofReal α)
      (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
      ((condDistrib X Z μ).comap Prod.snd measurable_snd)
      (μ.map (fun ω ↦ (Y ω, Z ω))) ≠ ⊤) :
    excessMinRisk l Y X Z μ ≤
      (M / √2) * √((InformationTheory.condRenyiDiv (ENNReal.ofReal α)
        (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
        ((condDistrib X Z μ).comap Prod.snd measurable_snd)
        (μ.map (fun ω ↦ (Y ω, Z ω)))).toReal / α) := by
  obtain ⟨y₀⟩ := ‹Nonempty 𝒴›
  have hM : 0 ≤ M := (hl₀ y₀ y₀).trans (hlM y₀ y₀)
  set D : ℝ := (InformationTheory.condRenyiDiv (ENNReal.ofReal α)
    (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
    ((condDistrib X Z μ).comap Prod.snd measurable_snd)
    (μ.map (fun ω ↦ (Y ω, Z ω)))).toReal
  let σ_sq : 𝒴 → ℝ≥0 := fun _ ↦ ⟨M ^ 2 / 4, by positivity⟩
  have hconst_eq : √(2 * (∫ _ω, (M ^ 2 / 4 : ℝ) ∂μ) * (D / α)) = (M / √2) * √(D / α) := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
      show 2 * (M ^ 2 / 4) * (D / α) = (M / √2) ^ 2 * (D / α) by
        rw [div_pow, Real.sq_sqrt zero_le_two]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hadd : minExpectedRisk l Y Z μ ≤
      minExpectedRisk l Y X μ + ENNReal.ofReal ((M / √2) * √(D / α)) := by
    have hiff : minExpectedRisk l Y Z μ ≤
        minExpectedRisk l Y X μ + ENNReal.ofReal ((M / √2) * √(D / α)) ↔
        minExpectedRisk l Y Z μ - ENNReal.ofReal ((M / √2) * √(D / α)) ≤
          minExpectedRisk l Y X μ := tsub_le_iff_right.symm
    rw [hiff]
    conv_rhs => rw [minExpectedRisk_def]
    refine le_iInf₂ (α := ℝ≥0∞) fun f hf ↦ ?_
    rw [tsub_le_iff_right]
    have hly : ∀ y : 𝒴, Measurable (fun x ↦ l y (f x)) := fun y ↦
      hl.comp (measurable_const.prodMk hf)
    have hsub_XZ : ∀ᵐ z ∂(μ.map Z), ∀ᵐ y ∂(condDistrib Y Z μ z),
        IsCenteredSubgaussian (fun x ↦ l y (f x)) (σ_sq y) (condDistrib X Z μ z) :=
      Eventually.of_forall fun _ ↦ Eventually.of_forall fun y ↦
        isCenteredSubgaussian_of_mem_Icc hM (hly y).aemeasurable
          (Eventually.of_forall fun x ↦ ⟨hl₀ y (f x), hlM y (f x)⟩)
    have hsub_XYZ : ∀ᵐ yz ∂(μ.map (fun ω ↦ (Y ω, Z ω))),
        IsCenteredSubgaussian (fun x ↦ l yz.1 (f x)) (σ_sq yz.1)
          (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ yz) :=
      Eventually.of_forall fun yz ↦
        isCenteredSubgaussian_of_mem_Icc hM (hly yz.1).aemeasurable
          (Eventually.of_forall fun x ↦ ⟨hl₀ yz.1 (f x), hlM yz.1 (f x)⟩)
    have h := minExpectedRisk_le_expectedRisk_add_renyi hY hX hZ hl hl₀ hf measurable_const
      (integrable_const _) hα₀ hα₁ hsub_XZ hsub_XYZ hfin
    change minExpectedRisk l Y Z μ ≤ expectedRisk l Y X f μ +
      ENNReal.ofReal (√(2 * (∫ _ω, (M ^ 2 / 4 : ℝ) ∂μ) * (D / α))) at h
    rwa [hconst_eq] at h
  have hX_fin : minExpectedRisk l Y X μ ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (minExpectedRisk_le_of_measurable (f := fun _ ↦ y₀)
      measurable_const) ?_)
    rw [expectedRisk_def]
    calc ∫⁻ ω, ENNReal.ofReal (l (Y ω) y₀) ∂μ
        ≤ ∫⁻ _ω, ENNReal.ofReal M ∂μ := lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (hlM _ _)
      _ = ENNReal.ofReal M := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hX_fin, ENNReal.ofReal_ne_top⟩) hadd
  rw [ENNReal.toReal_add hX_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ← minExpectedRiskReal_def,
    ← minExpectedRiskReal_def] at hreal
  rw [excessMinRisk_def]; linarith

/-- Supremum-norm formulation of the bounded-loss Rényi excess minimum risk bound:
if $l \ge 0$ has bounded range $\|l\|_\infty = \sup_{y, y'} l(y, y') < \infty$, then
$L_l^*(Y \mid Z) - L_l^*(Y \mid X) \le
  \frac{\|l\|_\infty}{\sqrt{2}}
  \sqrt{D_\alpha(P_{X \mid Y, Z} \Vert P_{X \mid Z} \mid P_{Y, Z}) / \alpha}$. -/
theorem excessMinRisk_le_renyi_of_bddAbove
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y')
    (hbdd : BddAbove (Set.range (Function.uncurry l)))
    (hα₀ : 0 < α) (hα₁ : α < 1)
    (hfin : InformationTheory.condRenyiDiv (ENNReal.ofReal α)
      (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
      ((condDistrib X Z μ).comap Prod.snd measurable_snd)
      (μ.map (fun ω ↦ (Y ω, Z ω))) ≠ ⊤) :
    excessMinRisk l Y X Z μ ≤
      (sSup (Set.range (Function.uncurry l)) / √2) *
        √((InformationTheory.condRenyiDiv (ENNReal.ofReal α)
          (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
          ((condDistrib X Z μ).comap Prod.snd measurable_snd)
          (μ.map (fun ω ↦ (Y ω, Z ω)))).toReal / α) :=
  excessMinRisk_le_renyi_of_bounded hY hX hZ hl hl₀
    (fun y y' ↦ le_csSup hbdd ⟨(y, y'), rfl⟩) hα₀ hα₁ hfin

/-- Convergence of the bounded-loss Rényi upper bound as $\alpha \to 1^-$ to the conditional
Kullback–Leibler bound. -/
theorem tendsto_bounded_renyi_factor_nhdsLT_one {𝒰 𝒱 : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace 𝒱] [MeasurableSpace.CountableOrCountablyGenerated 𝒰 𝒱]
    (M : ℝ) (κ η : Kernel 𝒰 𝒱) [IsMarkovKernel κ] [IsMarkovKernel η] (ν : Measure 𝒰)
    (hfin : InformationTheory.condRenyiDiv 1 κ η ν ≠ ⊤) :
    Tendsto (fun α : ℝ ↦ (M / √2) *
        √((InformationTheory.condRenyiDiv (ENNReal.ofReal α) κ η ν).toReal / α))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds ((M / √2) * √(InformationTheory.condRenyiDiv 1 κ η ν).toReal)) := by
  have hlim_D : Tendsto (fun α : ℝ ↦
      (InformationTheory.condRenyiDiv (ENNReal.ofReal α) κ η ν).toReal)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (InformationTheory.condRenyiDiv 1 κ η ν).toReal) :=
    (ENNReal.tendsto_toReal hfin).comp (tendsto_condRenyiDiv_ofReal_nhdsLT_one κ η ν)
  have hdiv : Tendsto (fun α : ℝ ↦
      (InformationTheory.condRenyiDiv (ENNReal.ofReal α) κ η ν).toReal / α)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds ((InformationTheory.condRenyiDiv 1 κ η ν).toReal / 1)) :=
    hlim_D.div (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) one_ne_zero
  rw [div_one] at hdiv
  exact tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv)

/-- Bounded-loss conditional Kullback–Leibler upper bound on excess minimum risk obtained as
$\alpha \to 1^-$:
$L_l^*(Y \mid Z) - L_l^*(Y \mid X) \le
  \frac{M}{\sqrt{2}} \sqrt{D_{\mathrm{KL}}(P_{X \mid Y, Z} \Vert P_{X \mid Z} \mid P_{Y, Z})}$. -/
theorem excessMinRisk_le_condKlDiv_of_bounded
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y') (hlM : ∀ y y', l y y' ≤ M)
    (hfin : InformationTheory.condRenyiDiv 1
      (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
      ((condDistrib X Z μ).comap Prod.snd measurable_snd)
      (μ.map (fun ω ↦ (Y ω, Z ω))) ≠ ⊤) :
    excessMinRisk l Y X Z μ ≤
      (M / √2) * √(InformationTheory.condRenyiDiv 1
        (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
        ((condDistrib X Z μ).comap Prod.snd measurable_snd)
        (μ.map (fun ω ↦ (Y ω, Z ω)))).toReal := by
  let κ : Kernel (𝒴 × 𝓩) 𝒳 := condDistrib X (fun ω ↦ (Y ω, Z ω)) μ
  let η : Kernel (𝒴 × 𝓩) 𝒳 := (condDistrib X Z μ).comap Prod.snd measurable_snd
  let ν : Measure (𝒴 × 𝓩) := μ.map (fun ω ↦ (Y ω, Z ω))
  have hev : ∀ᶠ α : ℝ in nhdsWithin 1 (Set.Iio 1),
      excessMinRisk l Y X Z μ ≤
        (M / √2) * √((InformationTheory.condRenyiDiv (ENNReal.ofReal α) κ η ν).toReal / α) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one, fun _ ⟨h0, h1⟩ ↦ ⟨h0, h1⟩⟩
    filter_upwards [hmem] with α ⟨hα₀, hα₁⟩
    have hfin_α : InformationTheory.condRenyiDiv (ENNReal.ofReal α) κ η ν ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt ?_ hfin.lt_top)
      simp only [InformationTheory.condRenyiDiv_def] at hfin ⊢
      exact lintegral_mono fun _ ↦ InformationTheory.renyiDiv_mono
        (ENNReal.ofReal_le_one.mpr hα₁.le)
    exact excessMinRisk_le_renyi_of_bounded hY hX hZ hl hl₀ hlM hα₀ hα₁ hfin_α
  exact ge_of_tendsto (tendsto_bounded_renyi_factor_nhdsLT_one M κ η ν hfin) hev

/-- Bounded-loss Shannon mutual-information excess minimum risk bound under $Y \to X \to Z$:
$L_l^*(Y \mid Z) - L_l^*(Y \mid X) \le \frac{M}{\sqrt{2}} \sqrt{I(X; Y) - I(Z; Y)}$. -/
theorem excessMinRisk_le_mutualInfoRV_of_bounded [StandardBorelSpace Ω]
    [StandardBorelSpace 𝓩] [Nonempty 𝓩]
    (hY : Measurable Y) (hX : Measurable X) (hZ : Measurable Z)
    (hl : Measurable (Function.uncurry l)) (hl₀ : ∀ y y', 0 ≤ l y y') (hlM : ∀ y y', l y y' ≤ M)
    (hmarkov : Y ⟂ᵢ[X, hX; μ] Z)
    (hMI_fin : InformationTheory.mutualInfoRV X Y μ ≠ ⊤) :
    excessMinRisk l Y X Z μ ≤
      (M / √2) * √((InformationTheory.mutualInfoRV X Y μ).toReal -
        (InformationTheory.mutualInfoRV Z Y μ).toReal) := by
  have hadd := mutualInfoRV_add_condKlDiv_eq hY hX hZ hmarkov
  have hD_fin : InformationTheory.condRenyiDiv 1 (condDistrib X (fun ω ↦ (Y ω, Z ω)) μ)
      ((condDistrib X Z μ).comap Prod.snd measurable_snd)
      (μ.map (fun ω ↦ (Y ω, Z ω))) ≠ ⊤ :=
    (ENNReal.add_lt_top.mp (hadd.symm ▸ hMI_fin.lt_top)).2.ne
  rw [← toReal_condKlDiv_eq_mutualInfoRV_sub hY hX hZ hmarkov hMI_fin]
  exact excessMinRisk_le_condKlDiv_of_bounded hY hX hZ hl hl₀ hlM hD_fin

end BoundedLoss

end Papers.arxiv_2505_24117
