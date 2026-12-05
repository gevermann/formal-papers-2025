module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haolin Zou, Heyuan Yao, Victor H. de la Peña,
   "A Scalable Formula for the Moments of a Family of Self-Normalized Statistics",
   arXiv:2509.14428 (v1), https://arxiv.org/abs/2509.14428v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2509_14428.GiniSecondMoment

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Tilted

/-!
# Closed-Form Gamma Specialization of the Sample Gini Moments

This file formalizes the closed-form Gamma specialization of the first two moments and finite-sample
variance of the self-normalized sample Gini coefficient $\widehat{G}$ from Haolin Zou, Heyuan Yao,
and Victor H. de la Peña, *A Scalable Formula for the Moments of a Family of Self-Normalized
Statistics* (`arXiv:2509.14428v1`), in Lean with standard axioms.

For observations $X_1, \dots, X_n \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Gamma}(\alpha, \beta)$
($n \ge 2$, $\alpha > 0$, $\beta > 0$) under Mathlib's rate parameterization
$f(y) = \frac{\beta^\alpha}{\Gamma(\alpha)} y^{\alpha - 1} e^{-\beta y}$ ($y > 0$), we establish:

1. The McDonald–Jensen (1979) closed-form Gini mean difference and population Gini coefficient:
   $$\mathrm{GMD}(\mathrm{Gamma}(\alpha, \beta)) =
       \frac{2\Gamma(\alpha + \frac{1}{2})}{\sqrt{\pi}\,\Gamma(\alpha)\,\beta}, \qquad
     G(\mathrm{Gamma}(\alpha, \beta)) =
       \frac{\Gamma(\alpha + \frac{1}{2})}{\sqrt{\pi}\,\Gamma(\alpha + 1)}.$$
2. Exact finite-sample unbiasedness of $\widehat{G}$ (Baydil et al., 2025; Corollary 2):
   $R = \mathbb{E}[\widehat{G}(\mathbf{X})] / G(\mathrm{Gamma}(\alpha, \beta)) = 1$, i.e.,
   $\mathbb{E}[\widehat{G}(\mathbf{X})] = G(\mathrm{Gamma}(\alpha, \beta))$ for all $n \ge 2$,
   $\alpha > 0$, $\beta > 0$, and boundary constant $r \in \mathbb{R}$.
3. Closed-form overlap moments $\xi_0(\mathrm{Gamma}(\alpha, \beta))$,
   $\xi_2(\mathrm{Gamma}(\alpha, \beta))$, and tilted overlap ratios
   $h_k(\lambda) = \beta^2 / (\beta + \lambda)^2$ ($k = 0, 1, 2$), yielding exact closed-form
   expressions for $\mathbb{E}[\widehat{G}(\mathbf{X})^2]$ and
   $\mathrm{Var}(\widehat{G}(\mathbf{X}))$ (Corollary 3).

## Main declarations

* `Papers.arxiv_2509_14428.gmd_gammaMeasure_one`,
  `Papers.arxiv_2509_14428.gmd_gammaMeasure`, and
  `Papers.arxiv_2509_14428.popGini_gammaMeasure`: closed-form GMD and population Gini coefficient
  for $\mathrm{Gamma}(\alpha, \beta)$.
* `Papers.arxiv_2509_14428.giniTiltRatio_gammaMeasure`,
  `Papers.arxiv_2509_14428.expectation_sampleGini_div_popGini_gammaMeasure`,
  `Papers.arxiv_2509_14428.expectation_sampleGini_gammaMeasure`, and
  `Papers.arxiv_2509_14428.integral_sampleGini_pi_gammaMeasure`: exponential-tilting proof of
  finite-sample unbiasedness of $\widehat{G}$ under i.i.d. Gamma observations.
* `Papers.arxiv_2509_14428.giniXi0_gammaMeasure`,
  `Papers.arxiv_2509_14428.giniXi2_gammaMeasure`,
  `Papers.arxiv_2509_14428.giniXiTiltRatio0_gammaMeasure`,
  `Papers.arxiv_2509_14428.giniXiTiltRatio1_gammaMeasure`, and
  `Papers.arxiv_2509_14428.giniXiTiltRatio2_gammaMeasure`: closed-form Gamma overlap moments and
  tilted overlap ratios.
* `Papers.arxiv_2509_14428.expectation_sampleGini_sq_gammaMeasure`,
  `Papers.arxiv_2509_14428.variance_sampleGini_gammaMeasure`,
  `Papers.arxiv_2509_14428.integral_sampleGini_sq_pi_gammaMeasure`, and
  `Papers.arxiv_2509_14428.variance_sampleGini_pi_gammaMeasure`: closed-form second moment and
  variance of $\widehat{G}$ under i.i.d. Gamma observations.
* `Papers.arxiv_2509_14428.integral_id_gammaMeasure_scale_ne_printed`,
  `Papers.arxiv_2509_14428.laplaceTransform_gammaMeasure_ne_printed`, and
  `Papers.arxiv_2509_14428.gammaMeasure_printed_errata_witness`: standard-axiom disproofs and
  concrete witness refuting the printed scale-density mean $\alpha/\beta$ and Laplace transform
  $(\lambda + 1)^{-\alpha}$ in Section 3.1.1 (`DraftMar27.tex` lines 605–607) for $\beta \neq 1$.

## Source correspondence

* `\label{eq: GMD of gamma}` and `\label{popu Gini of Gamma}` (Section 3.1.1):
  `gmd_gammaMeasure_one`, `gmd_gammaMeasure`, `popGini_gammaMeasure`.
* `\label{cor: Baydil's Theorem}` (Section 3.1.1, Corollary 2): `giniTiltRatio_gammaMeasure`,
  `expectation_sampleGini_div_popGini_gammaMeasure`, `expectation_sampleGini_gammaMeasure`,
  `integral_sampleGini_pi_gammaMeasure`.
* Section 3.2 display equation for $\xi_0, \xi_1, \xi_2$: `giniXi0_gammaMeasure`,
  `giniXi0_gammaMeasure_one`, `giniXi2_gammaMeasure`, `giniXi2_gammaMeasure_one`.
* `\label{SECOND MOMENT+VARIANCE}`, and `\label{equ: VARIANCE}`
  (Section 3.2, Corollary 3): `giniXiTiltRatio0_gammaMeasure`, `giniXiTiltRatio1_gammaMeasure`,
  `giniXiTiltRatio2_gammaMeasure`, `expectation_sampleGini_sq_gammaMeasure`,
  `variance_sampleGini_gammaMeasure`, `integral_sampleGini_sq_pi_gammaMeasure`,
  `variance_sampleGini_pi_gammaMeasure`.

## Formalization Notes

* Section 3.1.1, Eq. `\eqref{PDF of Gamma}` and the following line (`DraftMar27.tex` lines 605–607)
  write the Gamma density with scale parameter $\beta$ as
  $\frac{\beta^{-\alpha}}{\Gamma(\alpha)} y^{\alpha - 1} e^{-y/\beta}$ while simultaneously stating
  $\mathbb{E} X = \alpha / \beta$ and $L(\lambda) = (\lambda + 1)^{-\alpha}$ (missing $\beta$ in
  $L(\lambda)$ and mixing scale and rate parameterizations). Under Mathlib's rate parameterization
  `ProbabilityTheory.gammaMeasure α β` (density
  $\frac{\beta^\alpha}{\Gamma(\alpha)} y^{\alpha - 1} e^{-\beta y}$),
  $\mathbb{E} X = \alpha / \beta$, $L(\lambda) = (1 + \lambda / \beta)^{-\alpha}$, and
  $\mathrm{GMD}(\mathrm{Gamma}(\alpha, \beta)) =
  2\Gamma(\alpha + \frac{1}{2}) / (\sqrt{\pi}\Gamma(\alpha)\beta)$, recovering all formulas in
  Section 3.1.1 and Section 3.2 cleanly. The printed scale-density mean $\alpha / \beta$ and
  Laplace transform $(\lambda + 1)^{-\alpha}$ are refuted for all $\beta \neq 1$ by
  `integral_id_gammaMeasure_scale_ne_printed`, `laplaceTransform_gammaMeasure_ne_printed`, and
  `gammaMeasure_printed_errata_witness`.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_14428

/-! ### Helper Integrals for the Gamma GMD Calculation -/

/-- Gamma integral identity
$\int_0^\infty x^{2\alpha} e^{-c x}\,dx = c^{-(2\alpha + 1)} \Gamma(2\alpha + 1)$
for $\alpha > 0$ and $c > 0$, derived from `TauCeti.Probability.integral_rpow_gammaMeasure`. -/
private theorem integral_rpow_mul_exp_neg_Ioi {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ (2 * α) * Real.exp (-(c * x))) =
      c ^ (-(2 * α + 1)) * Real.Gamma (2 * α + 1) := by
  have hGamma := TauCeti.Probability.integral_rpow_gammaMeasure zero_lt_one hc
    (by linarith : -(1 : ℝ) < 2 * α)
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi zero_lt_one hc, Real.Gamma_one,
    Real.rpow_one, div_one] at hGamma
  have hpull : (∫ x in Set.Ioi (0 : ℝ),
        (c * x ^ ((1 : ℝ) - 1) * Real.exp (-(c * x))) • x ^ (2 * α)) =
      c * ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * α) * Real.exp (-(c * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [sub_self, Real.rpow_zero, mul_one, smul_eq_mul]; ring
  rw [hpull] at hGamma
  have hdiv := congrArg (c⁻¹ * ·) hGamma
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hdiv
  have hcpow : c⁻¹ * c ^ (-(2 * α)) = c ^ (-(2 * α + 1)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hc]; congr 1; ring
  rw [hdiv, div_one, ← mul_assoc, hcpow, add_comm 1 (2 * α)]

/-- Integrability on $(0, \infty)$ of $x \mapsto x^{2\alpha} e^{-c x}$ for $\alpha > 0$ and
$c > 0$. -/
private theorem integrableOn_rpow_mul_exp_neg_Ioi {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ x ^ (2 * α) * Real.exp (-(c * x))) (Set.Ioi (0 : ℝ)) := by
  have hInt := (TauCeti.Probability.integrable_rpow_gammaMeasure_iff zero_lt_one hc (2 * α)).mpr
    (by linarith : -(1 : ℝ) < 2 * α)
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi zero_lt_one hc] at hInt
  have hrew : IntegrableOn (fun x : ℝ ↦ c * (x ^ (2 * α) * Real.exp (-(c * x))))
      (Set.Ioi (0 : ℝ)) :=
    hInt.congr_fun (fun x _ ↦ by
      simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one,
        smul_eq_mul]; ring) measurableSet_Ioi
  exact IntegrableOn.congr_fun (hrew.const_mul c⁻¹)
    (fun x _ ↦ by simp [inv_mul_cancel_left₀ hc.ne']) measurableSet_Ioi

/-- Elementary polynomial-power integral $\int_0^1 t (1 - t^2)^{\alpha - 1}\,dt = (2\alpha)^{-1}$
for $\alpha > 0$. -/
private theorem integral_mul_one_sub_sq_rpow_Ioo {α : ℝ} (hα : 0 < α) :
    (∫ t in Set.Ioo (0 : ℝ) 1, t * (1 - t ^ 2) ^ (α - 1)) = (2 * α)⁻¹ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun t ↦ -((1 - t ^ 2) ^ α) / (2 * α)
  have hCont : ContinuousOn F (Set.Icc 0 1) :=
    ((((continuous_const.sub (continuous_id.pow 2)).rpow_const
      fun _ ↦ Or.inr hα.le).neg).div_const _).continuousOn
  have hDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (t * (1 - t ^ 2) ^ (α - 1)) t := fun t ht ↦ by
    rcases Set.mem_Ioo.mp ht with ⟨ht0, ht1⟩
    have hpos : 0 < 1 - t ^ 2 := by nlinarith
    have hbase : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2) using 1; ring
    convert (hbase.rpow_const (p := α) (Or.inl hpos.ne')).neg.div_const (2 * α) using 1
    field_simp [hα.ne']
  have hIntBase : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (α - 1)) volume 0 1 := by
    simpa using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by linarith : -1 < α - 1)).comp_sub_left 1).symm
  have hContMul : ContinuousOn (fun t : ℝ ↦ t * (1 + t) ^ (α - 1)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_id.mul
      (ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn
        fun x hx ↦ Or.inl (by linarith [(Set.mem_Icc.mp hx).1]))
  have hInt : IntervalIntegrable (fun t : ℝ ↦ t * (1 - t ^ 2) ^ (α - 1)) volume 0 1 := by
    refine (hIntBase.continuousOn_mul hContMul).congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    rcases Set.mem_Ioc.mp ht with ⟨ht0, ht1⟩
    have hmul : (1 - t ^ 2) ^ (α - 1) = (1 + t) ^ (α - 1) * (1 - t) ^ (α - 1) := by
      rw [← Real.mul_rpow (by linarith) (by linarith)]; congr 1; ring
    rw [hmul]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hCont hDeriv hInt]
  simp [F, Real.zero_rpow hα.ne', neg_div]

/-- Möbius-substitution Beta integral
$\int_0^1 u^{\alpha - 1}(1 - u)(1 + u)^{-(2\alpha + 1)}\,du = 2^{1 - 2\alpha} (2\alpha)^{-1}$
for $\alpha > 0$, evaluated via $u = (1 - t)/(1 + t)$. -/
private theorem integral_mobius_gamma_gmd {α : ℝ} (hα : 0 < α) :
    (∫ u in Set.Ioo (0 : ℝ) 1, u ^ (α - 1) * (1 - u) * (1 + u) ^ (-(2 * α + 1))) =
      (2 : ℝ) ^ (1 - 2 * α) * (2 * α)⁻¹ := by
  let φ : ℝ → ℝ := fun t ↦ (1 - t) / (1 + t)
  let φ' : ℝ → ℝ := fun t ↦ -2 / (1 + t) ^ 2
  have hImage : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hden : 0 < 1 + t := by linarith
      exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩
    · rintro ⟨hu0, hu1⟩
      have hden : 0 < 1 + u := by linarith
      refine ⟨(1 - u) / (1 + u), ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩,
        ?_⟩
      field_simp [hden.ne']; ring
  have hDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Set.Ioo (0 : ℝ) 1) t :=
    fun t ht ↦ by
      have hden : 1 + t ≠ 0 := by linarith [(Set.mem_Ioo.mp ht).1]
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t) using 1; norm_num
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := by
        convert (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t) using 1; norm_num
      refine (h1.div h2 hden).congr_deriv ?_ |>.hasDerivWithinAt
      dsimp only [φ']; field_simp [hden]; ring
  have hInj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have h1 : 1 + t₁ ≠ 0 := by linarith [(Set.mem_Ioo.mp ht₁).1]
    have h2 : 1 + t₂ ≠ 0 := by linarith [(Set.mem_Ioo.mp ht₂).1]
    dsimp only [φ] at heq
    rw [div_eq_div_iff h1 h2] at heq; linarith
  rw [← hImage,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hDeriv hInj]
  simp only [smul_eq_mul]
  rw [← integral_mul_one_sub_sq_rpow_Ioo hα, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rcases Set.mem_Ioo.mp ht with ⟨ht0, ht1⟩
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have habs : |φ' t| = 2 / (1 + t) ^ 2 := by
    dsimp only [φ']
    rw [abs_div, abs_neg, abs_of_pos zero_lt_two, abs_of_pos (sq_pos_of_pos h1pt)]
  have h1mu : 1 - φ t = 2 * t / (1 + t) := by dsimp only [φ]; field_simp [h1pt.ne']; ring
  have h1pu : 1 + φ t = 2 / (1 + t) := by dsimp only [φ]; field_simp [h1pt.ne']; ring
  have hp1 : φ t ^ (α - 1) = (1 - t) ^ (α - 1) * (1 + t) ^ (-(α - 1)) := by
    dsimp only [φ]
    rw [Real.div_rpow h1mt.le h1pt.le, div_eq_mul_inv, ← Real.rpow_neg h1pt.le]
  have hp2 : (1 + φ t) ^ (-(2 * α + 1)) =
      (2 : ℝ) ^ (-(2 * α + 1)) * (1 + t) ^ (2 * α + 1) := by
    rw [h1pu, Real.div_rpow zero_le_two h1pt.le, div_eq_mul_inv,
      ← Real.rpow_neg h1pt.le, neg_neg]
  have htsq : (1 - t ^ 2) ^ (α - 1) = (1 - t) ^ (α - 1) * (1 + t) ^ (α - 1) := by
    rw [← Real.mul_rpow h1mt.le h1pt.le]; congr 1; ring
  have hp_t : (1 + t) ^ (-(α - 1)) * (1 + t)⁻¹ * (1 + t) ^ (2 * α + 1) * ((1 + t) ^ 2)⁻¹ =
      (1 + t) ^ (α - 1) := by
    rw [← Real.rpow_neg_one (1 + t), ← Real.rpow_two (1 + t), ← Real.rpow_neg h1pt.le,
      ← Real.rpow_add h1pt, ← Real.rpow_add h1pt, ← Real.rpow_add h1pt]
    congr 1; ring
  have hp_two : (2 : ℝ) * (2 : ℝ) ^ (-(2 * α + 1)) * 2 = (2 : ℝ) ^ (1 - 2 * α) := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ (-(2 * α + 1)) * 2 =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(2 * α + 1)) * (2 : ℝ) ^ (1 : ℝ) by simp,
      ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
    congr 1; ring
  rw [habs, h1mu, hp1, hp2, htsq]
  calc
    2 / (1 + t) ^ 2 *
        ((1 - t) ^ (α - 1) * (1 + t) ^ (-(α - 1)) * (2 * t / (1 + t)) *
          ((2 : ℝ) ^ (-(2 * α + 1)) * (1 + t) ^ (2 * α + 1))) =
        (2 * (2 : ℝ) ^ (-(2 * α + 1)) * 2) *
          (t * ((1 - t) ^ (α - 1) *
            ((1 + t) ^ (-(α - 1)) * (1 + t)⁻¹ * (1 + t) ^ (2 * α + 1) * ((1 + t) ^ 2)⁻¹))) := by
      ring
    _ = (2 : ℝ) ^ (1 - 2 * α) * (t * ((1 - t) ^ (α - 1) * (1 + t) ^ (α - 1))) := by
      rw [hp_two, hp_t]

/-! ### McDonald–Jensen Closed-Form GMD and Population Gini for Gamma -/

/-- **McDonald–Jensen (1979) Gini mean difference for $\mathrm{Gamma}(\alpha, 1)$:**
$$\mathrm{GMD}(\mathrm{Gamma}(\alpha, 1)) =
  \frac{2\Gamma(\alpha + \frac{1}{2})}{\sqrt{\pi}\,\Gamma(\alpha)}$$
for every $\alpha > 0$. -/
theorem gmd_gammaMeasure_one {α : ℝ} (hα : 0 < α) :
    gmd (ProbabilityTheory.gammaMeasure α 1) =
      2 * Real.Gamma (α + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma α) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα zero_lt_one
  let μ := ProbabilityTheory.gammaMeasure α 1
  have hInt_μ : Integrable id μ :=
    (TauCeti.Probability.memLp_id_gammaMeasure hα zero_lt_one).integrable one_le_two
  have hIntProd : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) (μ.prod μ) :=
    integrable_abs_sub_prod hInt_μ
  let g₁ : ℝ × ℝ → ℝ := fun z ↦ if z.2 < z.1 then z.1 - z.2 else 0
  let g₂ : ℝ × ℝ → ℝ := fun z ↦ if z.1 < z.2 then z.2 - z.1 else 0
  have hg₁_meas : Measurable g₁ :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (measurable_fst.sub measurable_snd) measurable_const
  have hg₁_int : Integrable g₁ (μ.prod μ) := by
    refine hIntProd.mono' hg₁_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    dsimp only [g₁]
    split_ifs with h
    · rw [Real.norm_of_nonneg (sub_nonneg.mpr h.le), abs_of_pos (sub_pos.mpr h)]
    · simp [abs_nonneg]
  have hg₂_eq : g₂ = fun z : ℝ × ℝ ↦ g₁ z.swap := by ext z; simp [g₁, g₂]
  have hg₂_int : Integrable g₂ (μ.prod μ) := by
    rw [hg₂_eq]; exact Measure.measurePreserving_swap.integrable_comp_of_integrable hg₁_int
  have hsum_abs : (fun z : ℝ × ℝ ↦ |z.1 - z.2|) = fun z ↦ g₁ z + g₂ z := by
    ext z
    dsimp only [g₁, g₂]
    rcases lt_trichotomy z.1 z.2 with hlt | heq | hgt
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hlt.le)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), zero_add,
        abs_of_neg (sub_neg.mpr hlt), neg_sub]
    · rw [heq]; simp
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgt h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hgt.le)), add_zero,
        abs_of_pos (sub_pos.mpr hgt)]
  have hswap_int : (∫ z, g₂ z ∂(μ.prod μ)) = ∫ z, g₁ z ∂(μ.prod μ) := by
    rw [hg₂_eq]; exact MeasureTheory.integral_prod_swap g₁
  have hgmd_half : gmd μ = 2 * ∫ x, (∫ y, g₁ (x, y) ∂μ) ∂μ := by
    rw [gmd_eq_integral_abs_sub_prod, hsum_abs, integral_add hg₁_int hg₂_int, hswap_int,
      ← two_mul, integral_prod g₁ hg₁_int]
  let fα : ℝ → ℝ := fun x ↦ (Real.Gamma α)⁻¹ * x ^ (α - 1) * Real.exp (-x)
  have hfα_eq : ∀ x : ℝ, (1 : ℝ) ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-((1 : ℝ) * x)) =
      fα x := fun x ↦ by simp [fα, Real.one_rpow, one_div]
  have hinner : ∀ x ∈ Set.Ioi (0 : ℝ),
      (∫ y, g₁ (x, y) ∂μ) =
        (Real.Gamma α)⁻¹ * x ^ (α + 1) *
          ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (α - 1) * (1 - u) * Real.exp (-(x * u)) := fun x hx ↦ by
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hα zero_lt_one]
    have hind : (∫ y in Set.Ioi (0 : ℝ),
          ((1 : ℝ) ^ α / Real.Gamma α * y ^ (α - 1) * Real.exp (-((1 : ℝ) * y))) • g₁ (x, y)) =
        ∫ y in Set.Ioo (0 : ℝ) x, fα y * (x - y) := by
      have hrew : (fun y : ℝ ↦
            ((1 : ℝ) ^ α / Real.Gamma α * y ^ (α - 1) * Real.exp (-((1 : ℝ) * y))) • g₁ (x, y)) =
          (Set.Iio x).indicator (fun y : ℝ ↦ fα y * (x - y)) := by
        ext y
        by_cases hy : y < x
        · have hy' : y ∈ Set.Iio x := hy
          simp [g₁, fα, Set.indicator, hy, hy', smul_eq_mul, Real.one_rpow, one_div]
        · have hy' : y ∉ Set.Iio x := hy
          simp [g₁, Set.indicator, hy, hy']
      rw [hrew, MeasureTheory.integral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio, Set.inter_comm]
      rfl
    rw [hind, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx_pos.le]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun y : ℝ ↦ fα y * (x - y)) hx_pos.ne' (a := 0) (b := 1)
    rw [mul_zero, mul_one] at hcomp
    have hmul := congrArg (x * ·) hcomp
    simp only [smul_eq_mul] at hmul
    rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul] at hmul
    rw [← hmul, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_pos : 0 < u := (Set.mem_Ioo.mp hu).1
    dsimp only [fα]
    rw [Real.mul_rpow hx_pos.le hu_pos.le]
    have hxpow : x * (x ^ (α - 1) * x) = x ^ (α + 1) := by
      rw [show x * (x ^ (α - 1) * x) = x ^ (1 : ℝ) * x ^ (α - 1) * x ^ (1 : ℝ) by
          simp [mul_assoc],
        ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
    calc
      x * ((Real.Gamma α)⁻¹ * (x ^ (α - 1) * u ^ (α - 1)) * Real.exp (-(x * u)) * (x - x * u)) =
          (Real.Gamma α)⁻¹ * (x * (x ^ (α - 1) * x)) *
            (u ^ (α - 1) * (1 - u) * Real.exp (-(x * u))) := by ring
      _ = (Real.Gamma α)⁻¹ * x ^ (α + 1) * (u ^ (α - 1) * (1 - u) * Real.exp (-(x * u))) := by
        rw [hxpow]
  let ν₁ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let ν₂ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let K : ℝ × ℝ → ℝ := fun p ↦
    (Real.Gamma α)⁻¹ ^ 2 * (p.2 ^ (α - 1) * (1 - p.2)) *
      (p.1 ^ (2 * α) * Real.exp (-((1 + p.2) * p.1)))
  have hK_meas : Measurable K := by dsimp only [K]; fun_prop
  have hK_nonneg : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ K (x, u) :=
    fun u hu x hx ↦ by
    rcases Set.mem_Ioo.mp hu with ⟨hu0, hu1⟩
    exact mul_nonneg
      (mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hu0.le _) (by linarith)))
      (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hx).le _) (Real.exp_pos _).le)
  have hK_inner_int : ∀ u ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun x : ℝ ↦ K (x, u)) ν₁ := fun u hu ↦ by
    have hc : 0 < 1 + u := by linarith [(Set.mem_Ioo.mp hu).1]
    dsimp only [K, ν₁]
    exact (integrableOn_rpow_mul_exp_neg_Ioi hα hc).const_mul _
  have hK_inner_val : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (∫ x, K (x, u) ∂ν₁) =
        (Real.Gamma α)⁻¹ ^ 2 * Real.Gamma (2 * α + 1) *
          (u ^ (α - 1) * (1 - u) * (1 + u) ^ (-(2 * α + 1))) := fun u hu ↦ by
    have hc : 0 < 1 + u := by linarith [(Set.mem_Ioo.mp hu).1]
    dsimp only [K, ν₁]
    rw [integral_const_mul, integral_rpow_mul_exp_neg_Ioi hα hc]; ring
  have hK_outer_int : Integrable (fun u : ℝ ↦ ∫ x, ‖K (x, u)‖ ∂ν₁) ν₂ := by
    have hbase : Integrable (fun u : ℝ ↦ u ^ (α - 1)) ν₂ :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : -1 < α - 1)).1).mono_set Set.Ioo_subset_Ioc_self
    refine (hbase.const_mul ((Real.Gamma α)⁻¹ ^ 2 * Real.Gamma (2 * α + 1))).mono'
      ((hK_meas.norm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable) ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    refine ae_of_all _ fun u hu ↦ ?_
    have hnorm : (∫ x, ‖K (x, u)‖ ∂ν₁) = ∫ x, K (x, u) ∂ν₁ :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ Real.norm_of_nonneg (hK_nonneg u hu x hx)
    rw [hnorm, hK_inner_val u hu]
    rcases Set.mem_Ioo.mp hu with ⟨hu0, hu1⟩
    have hGamma_pos : 0 < Real.Gamma (2 * α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hpow_le : (1 + u) ^ (-(2 * α + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hnn : 0 ≤ u ^ (α - 1) * (1 - u) * (1 + u) ^ (-(2 * α + 1)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (by linarith))
        (Real.rpow_nonneg (by linarith) _)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hGamma_pos.le) hnn)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) hGamma_pos.le)
    calc
      u ^ (α - 1) * (1 - u) * (1 + u) ^ (-(2 * α + 1)) ≤ u ^ (α - 1) * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hu0.le _))
          hpow_le (Real.rpow_nonneg (by linarith) _)
          (mul_nonneg (Real.rpow_nonneg hu0.le _) zero_le_one)
      _ = u ^ (α - 1) := by ring
  have hK_swap_int : Integrable (fun q : ℝ × ℝ ↦ K q.swap) (ν₂.prod ν₁) := by
    change Integrable (K ∘ Prod.swap) (ν₂.prod ν₁)
    rw [integrable_prod_iff (hK_meas.comp measurable_swap).aestronglyMeasurable]
    exact ⟨(MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hK_inner_int),
      hK_outer_int⟩
  have hK_int : Integrable K (ν₁.prod ν₂) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hK_swap_int
  have houter : (∫ x, (∫ y, g₁ (x, y) ∂μ) ∂μ) = ∫ p, K p ∂(ν₁.prod ν₂) := by
    rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hα zero_lt_one,
      integral_prod K hK_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    simp only [smul_eq_mul, hfα_eq x]
    dsimp only [ν₂]
    rw [hinner x hx, ← mul_assoc]
    have hconst : fα x * ((Real.Gamma α)⁻¹ * x ^ (α + 1)) =
        (Real.Gamma α)⁻¹ ^ 2 * x ^ (2 * α) * Real.exp (-x) := by
      dsimp only [fα]
      have hxpow : x ^ (α - 1) * x ^ (α + 1) = x ^ (2 * α) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      calc
        (Real.Gamma α)⁻¹ * x ^ (α - 1) * Real.exp (-x) * ((Real.Gamma α)⁻¹ * x ^ (α + 1)) =
            (Real.Gamma α)⁻¹ ^ 2 * (x ^ (α - 1) * x ^ (α + 1)) * Real.exp (-x) := by ring
        _ = (Real.Gamma α)⁻¹ ^ 2 * x ^ (2 * α) * Real.exp (-x) := by rw [hxpow]
    rw [hconst, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    dsimp only [K]
    have hexp : Real.exp (-x) * Real.exp (-(x * u)) = Real.exp (-((1 + u) * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (Real.Gamma α)⁻¹ ^ 2 * x ^ (2 * α) * Real.exp (-x) *
          (u ^ (α - 1) * (1 - u) * Real.exp (-(x * u))) =
          (Real.Gamma α)⁻¹ ^ 2 * (u ^ (α - 1) * (1 - u)) *
            (x ^ (2 * α) * (Real.exp (-x) * Real.exp (-(x * u)))) := by ring
      _ = (Real.Gamma α)⁻¹ ^ 2 * (u ^ (α - 1) * (1 - u)) *
            (x ^ (2 * α) * Real.exp (-((1 + u) * x))) := by rw [hexp]
  have hprod_eval : (∫ p, K p ∂(ν₁.prod ν₂)) =
      (Real.Gamma α)⁻¹ ^ 2 * Real.Gamma (2 * α + 1) *
        ((2 : ℝ) ^ (1 - 2 * α) * (2 * α)⁻¹) := by
    rw [← integral_prod_swap K, integral_prod _ hK_swap_int]
    dsimp only [ν₂, Prod.swap]
    rw [setIntegral_congr_fun measurableSet_Ioo hK_inner_val, integral_const_mul,
      integral_mobius_gamma_gmd hα]
  rw [hgmd_half, houter, hprod_eval]
  have h2α_ne : 2 * α ≠ 0 := by linarith
  have hdup := Real.Gamma_mul_Gamma_add_half α
  have hGamma_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [Real.Gamma_add_one h2α_ne]
  have hcancel : 2 * ((Real.Gamma α)⁻¹ ^ 2 * (2 * α * Real.Gamma (2 * α)) *
      ((2 : ℝ) ^ (1 - 2 * α) * (2 * α)⁻¹)) =
      2 * (Real.Gamma (2 * α) * (2 : ℝ) ^ (1 - 2 * α)) / Real.Gamma α ^ 2 := by
    field_simp [h2α_ne, hGamma_pos.ne']
  rw [hcancel]
  have hdup' : Real.Gamma (2 * α) * (2 : ℝ) ^ (1 - 2 * α) =
      Real.Gamma α * Real.Gamma (α + 1 / 2) / Real.sqrt Real.pi := by
    rw [eq_div_iff hpi_pos.ne', ← hdup]
  rw [hdup']
  field_simp [hGamma_pos.ne', hpi_pos.ne']

/-- **McDonald–Jensen (1979) Gini mean difference for $\mathrm{Gamma}(\alpha, \beta)$:**
$$\mathrm{GMD}(\mathrm{Gamma}(\alpha, \beta)) =
  \frac{2\Gamma(\alpha + \frac{1}{2})}{\sqrt{\pi}\,\Gamma(\alpha)\,\beta}$$
for every $\alpha > 0$ and $\beta > 0$. -/
theorem gmd_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    gmd (ProbabilityTheory.gammaMeasure α β) =
      2 * Real.Gamma (α + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma α * β) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα zero_lt_one
  have hscale : (ProbabilityTheory.gammaMeasure α 1).map (β⁻¹ * ·) =
      ProbabilityTheory.gammaMeasure α β := by
    rw [TauCeti.Probability.gammaMeasure_map_const_mul (inv_pos.mpr hβ), div_inv_eq_mul, one_mul]
  rw [← hscale, gmd_map_const_mul (inv_nonneg.mpr hβ.le), gmd_gammaMeasure_one hα]
  field_simp [hβ.ne']

/-- **McDonald–Jensen (1979) population Gini coefficient for $\mathrm{Gamma}(\alpha, \beta)$:**
$$G(\mathrm{Gamma}(\alpha, \beta)) =
  \frac{\Gamma(\alpha + \frac{1}{2})}{\sqrt{\pi}\,\Gamma(\alpha + 1)}$$
for every $\alpha > 0$ and $\beta > 0$, independent of the rate parameter $\beta$. -/
theorem popGini_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    popGini (ProbabilityTheory.gammaMeasure α β) =
      Real.Gamma (α + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma (α + 1)) := by
  rw [popGini_def, gmd_gammaMeasure hα hβ, TauCeti.Probability.integral_id_gammaMeasure hα hβ,
    Real.Gamma_add_one hα.ne']
  have hGamma_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp [hα.ne', hβ.ne', hGamma_pos.ne', hpi_pos.ne']

/-! ### Tilted Ratio and Corollary 2: Finite-Sample Unbiasedness under Gamma -/

/-- Tilted GMD ratio of $\mathrm{Gamma}(\alpha, \beta)$ at $\lambda \ge 0$:
$g(\lambda) = \beta / (\beta + \lambda)$. -/
theorem giniTiltRatio_gammaMeasure {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 ≤ lam) :
    giniTiltRatio (ProbabilityTheory.gammaMeasure α β) lam = β / (β + lam) := by
  have hβl : 0 < β + lam := by linarith
  have htilt : expTilt (ProbabilityTheory.gammaMeasure α β) lam =
      ProbabilityTheory.gammaMeasure α (β + lam) := by
    rw [expTilt_def, TauCeti.Probability.gammaMeasure_tilted_mul hα hβ (by linarith : -lam < β),
      sub_neg_eq_add]
  have hGamma_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hGamma_half_pos : 0 < Real.Gamma (α + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [giniTiltRatio_def, htilt, gmd_gammaMeasure hα hβl, gmd_gammaMeasure hα hβ]
  field_simp [hβ.ne', hβl.ne', hGamma_pos.ne', hGamma_half_pos.ne', hpi_pos.ne']

/-- Tilted GMD ratio of $\mathrm{Gamma}(\alpha, 1)$ at $\lambda \ge 0$:
$g(\lambda) = (1 + \lambda)^{-1}$. -/
theorem giniTiltRatio_gammaMeasure_one {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    giniTiltRatio (ProbabilityTheory.gammaMeasure α 1) lam = (1 + lam)⁻¹ := by
  rw [giniTiltRatio_gammaMeasure hα zero_lt_one hlam, one_div]

/-- Improper power integral $\int_0^\infty (\lambda + \beta)^a\,d\lambda = -\beta^{a + 1} / (a + 1)$
for $a < -1$ and $\beta > 0$. -/
private theorem integral_add_rpow_Ioi_zero {a β : ℝ} (ha : a < -1) (hβ : 0 < β) :
    (∫ lam : ℝ in Set.Ioi (0 : ℝ), (lam + β) ^ a) = -β ^ (a + 1) / (a + 1) := by
  have ha1 : a + 1 ≠ 0 := by linarith
  have hd : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (t + β) ^ (a + 1) / (a + 1)) ((x + β) ^ a) x := fun x hx ↦ by
    have hxβ : x + β ≠ 0 := by linarith [Set.mem_Ici.mp hx]
    have hderiv := (((hasDerivAt_id x).add_const β).rpow_const (p := a + 1) (Or.inl hxβ)).div_const
      (a + 1)
    dsimp only [id_eq] at hderiv
    convert hderiv using 1
    field_simp [ha1]; congr 1; ring
  have ht : Filter.Tendsto (fun t : ℝ ↦ (t + β) ^ (a + 1) / (a + 1)) Filter.atTop
      (𝓝 (0 / (a + 1))) := by
    rw [← neg_neg (a + 1)]
    exact ((tendsto_rpow_neg_atTop (by linarith)).comp
      (Filter.tendsto_atTop_add_const_right _ β Filter.tendsto_id)).div_const _
  convert integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrableOn_add_rpow_Ioi_of_lt ha (by linarith)) ht using 1
  simp [neg_div]

/-- Closed-form Beta-type improper integral
$\int_0^\infty \lambda (\lambda + \beta)^{-s - 2}\,d\lambda = \beta^{-s} / (s (s + 1))$
for $s > 0$ and $\beta > 0$. -/
private theorem integral_lam_mul_add_rpow_Ioi_zero {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) :
    (∫ lam : ℝ in Set.Ioi (0 : ℝ), lam * (lam + β) ^ (-s - 2)) =
      β ^ (-s) / (s * (s + 1)) := by
  have hs1 : -s - 1 < -1 := by linarith
  have hs2 : -s - 2 < -1 := by linarith
  have hInt1 : IntegrableOn (fun lam : ℝ ↦ (lam + β) ^ (-s - 1)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_add_rpow_Ioi_of_lt hs1 (by linarith)
  have hInt2 : IntegrableOn (fun lam : ℝ ↦ β * (lam + β) ^ (-s - 2)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_add_rpow_Ioi_of_lt hs2 (by linarith)).const_mul β
  have hsplit : ∀ lam ∈ Set.Ioi (0 : ℝ),
      lam * (lam + β) ^ (-s - 2) = (lam + β) ^ (-s - 1) - β * (lam + β) ^ (-s - 2) := by
    intro lam hlam
    have hpos : 0 < lam + β := by linarith [Set.mem_Ioi.mp hlam]
    have hpow : (lam + β) * (lam + β) ^ (-s - 2) = (lam + β) ^ (-s - 1) := by
      have h1 := (Real.rpow_add hpos 1 (-s - 2)).symm
      rw [Real.rpow_one] at h1; exact h1.trans (by congr 1; ring)
    linear_combination hpow
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_sub hInt1 hInt2, integral_const_mul,
    integral_add_rpow_Ioi_zero hs1 hβ, integral_add_rpow_Ioi_zero hs2 hβ,
    show -s - 1 + 1 = -s by ring, show -s - 2 + 1 = -s - 1 by ring]
  have hβpow : β * β ^ (-s - 1) = β ^ (-s) := by
    have h1 := (Real.rpow_add hβ 1 (-s - 1)).symm
    rw [Real.rpow_one] at h1; exact h1.trans (by congr 1; ring)
  have hs_ne : s ≠ 0 := hs.ne'
  have hs1_ne : s + 1 ≠ 0 := by linarith
  have hms1_ne : -s - 1 ≠ 0 := by linarith
  calc
    -β ^ (-s) / -s - β * (-β ^ (-s - 1) / (-s - 1)) =
        β ^ (-s) / s - (β * β ^ (-s - 1)) / (s + 1) := by field_simp [hs_ne, hs1_ne, hms1_ne]; ring
    _ = β ^ (-s) / s - β ^ (-s) / (s + 1) := by rw [hβpow]
    _ = β ^ (-s) / (s * (s + 1)) := by field_simp [hs_ne, hs1_ne]; ring

/-- Helper evaluating the Laplace transform of $\mathrm{Gamma}(\alpha, \beta)$ at
$\lambda \ge 0$. -/
private theorem laplaceTransform_gammaMeasure {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : 0 ≤ lam) :
    laplaceTransform (ProbabilityTheory.gammaMeasure α β) lam = (1 + lam / β) ^ (-α) := by
  rw [laplaceTransform_eq_mgf,
    TauCeti.Probability.mgf_id_gammaMeasure hα hβ (by linarith : -lam < β)]
  congr 1; ring

/-- Helper extracting almost-everywhere non-negativity from
`HasLaw Y (gammaMeasure α β) ℙ`. -/
private theorem ae_nonneg_of_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {Y : Ω → ℝ} {α β : ℝ}
    (hLaw : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gammaMeasure α β) ℙ) :
    ∀ᵐ ω ∂ℙ, 0 ≤ Y ω :=
  (hLaw.ae_iff (p := fun x : ℝ ↦ 0 ≤ x)
    (measurableSet_setOfPred.mp (measurableSet_Ici (a := (0 : ℝ))))).mpr
    ((TauCeti.Probability.ae_pos_gammaMeasure α β).mono fun _ hx ↦ hx.le)

/-- Helper extracting zero point-mass probability from `HasLaw Y (gammaMeasure α β) ℙ`. -/
private theorem zero_prob_of_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {Y : Ω → ℝ} {α β : ℝ}
    (hLaw : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gammaMeasure α β) ℙ) :
    ℙ.real {ω | Y ω = 0} = 0 := by
  have hmeas : ℙ.real {ω | Y ω = 0} = (ProbabilityTheory.gammaMeasure α β).real {0} := by
    simpa using hLaw.measureReal_eq (p := fun y : ℝ ↦ y = 0) (measurableSet_singleton 0)
  rw [hmeas, measureReal_def, measure_singleton, ENNReal.toReal_zero]

/-- Helper evaluating the $n$-th power of the Laplace transform of $\mathrm{Gamma}(\alpha, \beta)$
at $\lambda \ge 0$. -/
private theorem laplaceTransform_gammaMeasure_pow {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : 0 ≤ lam) (n : ℕ) :
    laplaceTransform (ProbabilityTheory.gammaMeasure α β) lam ^ n =
      β ^ (α * (n : ℝ)) * (lam + β) ^ (-(α * (n : ℝ))) := by
  have hβl_pos : 0 < lam + β := by linarith
  rw [laplaceTransform_gammaMeasure hα hβ hlam]
  have hbase : 1 + lam / β = (lam + β) / β := by field_simp [hβ.ne']; ring
  rw [hbase, ← Real.rpow_natCast (((lam + β) / β) ^ (-α)) n,
    ← Real.rpow_mul (div_nonneg hβl_pos.le hβ.le), neg_mul,
    Real.rpow_neg (div_nonneg hβl_pos.le hβ.le), Real.div_rpow hβl_pos.le hβ.le,
    inv_div, div_eq_mul_inv, ← Real.rpow_neg hβl_pos.le]

/-- Helper bundling `iIndepFun` and `HasLaw` for coordinates under `Measure.pi` of
`ProbabilityTheory.gammaMeasure α β`. -/
private theorem pi_gammaMeasure_indep_and_law (n : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i)
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β) ∧
    ∀ i : Fin n, ProbabilityTheory.HasLaw (fun x : Fin n → ℝ ↦ x i)
      (ProbabilityTheory.gammaMeasure α β)
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hβ
  exact ⟨ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id,
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β) i).hasLaw⟩

/-- **Corollary 2 (Unbiasedness of $\widehat{G}$ under Gamma, relative-mean form):**
For $X_1, \dots, X_n \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Gamma}(\alpha, \beta)$ with
$n \ge 2$, $\alpha > 0$, and $\beta > 0$,
$$R = \frac{\mathbb{E}[\widehat{G}(\mathbf{X})]}{G(\mathrm{Gamma}(\alpha, \beta))} = 1.$$ -/
theorem expectation_sampleGini_div_popGini_gammaMeasure
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {X : Fin n → Ω → ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gammaMeasure α β) ℙ) :
    (∫ ω, sampleGini r (fun i ↦ X i ω) ∂ℙ) /
      popGini (ProbabilityTheory.gammaMeasure α β) = 1 := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hβ
  set μ := ProbabilityTheory.gammaMeasure α β
  have hn_pos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have hNonneg : ∀ i : Fin n, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω := fun i ↦
    ae_nonneg_of_hasLaw_gammaMeasure (hLaw i)
  have hInt : Integrable (X i₀) ℙ := by
    have hInt_μ : Integrable id μ :=
      (TauCeti.Probability.memLp_id_gammaMeasure hα hβ).integrable one_le_two
    rwa [← (hLaw i₀).map_eq,
      integrable_map_measure aestronglyMeasurable_id (hLaw i₀).aemeasurable] at hInt_μ
  have hNondeg : gmd μ ≠ 0 := by
    rw [gmd_gammaMeasure hα hβ]
    have h1 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have h2 : 0 < Real.Gamma (α + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h3 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  rw [expectation_sampleGini_div_popGini hn r hIndep hLaw hNonneg hInt hNondeg]
  have hMean : (∫ ω, X i₀ ω ∂ℙ) = α / β := by
    have hcomp : (∫ ω, X i₀ ω ∂ℙ) = ∫ x, x ∂μ := by
      simpa [Function.comp_def] using (hLaw i₀).integral_comp aestronglyMeasurable_id
    rw [hcomp, TauCeti.Probability.integral_id_gammaMeasure hα hβ]
  have hαn_pos : 0 < α * (n : ℝ) := mul_pos hα (Nat.cast_pos.mpr hn_pos)
  have hKernelEq :
      (∫ lam in Set.Ioi (0 : ℝ), giniTiltRatio μ lam * laplaceTransform μ lam ^ n) =
        β ^ (1 + α * (n : ℝ)) *
          ∫ lam in Set.Ioi (0 : ℝ), (lam + β) ^ (-(α * (n : ℝ)) - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
    have hlam_pos : 0 < lam := Set.mem_Ioi.mp hlam
    have hβl_pos : 0 < lam + β := by linarith
    rw [giniTiltRatio_gammaMeasure hα hβ hlam_pos.le,
      laplaceTransform_gammaMeasure_pow hα hβ hlam_pos.le n]
    have hden : (lam + β) ^ (-(α * (n : ℝ))) * (lam + β)⁻¹ =
        (lam + β) ^ (-(α * (n : ℝ)) - 1) := by
      rw [← Real.rpow_neg_one (lam + β), ← Real.rpow_add hβl_pos, ← sub_eq_add_neg]
    rw [add_comm β lam, Real.rpow_add hβ, Real.rpow_one]
    calc
      β / (lam + β) * (β ^ (α * (n : ℝ)) * (lam + β) ^ (-(α * (n : ℝ)))) =
          β * β ^ (α * (n : ℝ)) * ((lam + β) ^ (-(α * (n : ℝ))) * (lam + β)⁻¹) := by ring
      _ = β * β ^ (α * (n : ℝ)) * (lam + β) ^ (-(α * (n : ℝ)) - 1) := by rw [hden]
  change (n : ℝ) * (∫ ω, X i₀ ω ∂ℙ) *
      (∫ lam in Set.Ioi (0 : ℝ), giniTiltRatio μ lam * laplaceTransform μ lam ^ n) +
      r * ℙ.real {ω | X i₀ ω = 0} ^ n / popGini μ = 1
  rw [zero_prob_of_hasLaw_gammaMeasure (hLaw i₀), zero_pow (by omega : n ≠ 0), mul_zero, zero_div,
    add_zero, hMean, hKernelEq,
    integral_add_rpow_Ioi_zero (by linarith : -(α * (n : ℝ)) - 1 < -1) hβ,
    show -(α * (n : ℝ)) - 1 + 1 = -(α * (n : ℝ)) by ring]
  have hβcancel : β ^ (1 + α * (n : ℝ)) * β ^ (-(α * (n : ℝ))) = β := by
    rw [← Real.rpow_add hβ, show 1 + α * (n : ℝ) + -(α * (n : ℝ)) = 1 by ring, Real.rpow_one]
  have hαn_ne : α * (n : ℝ) ≠ 0 := hαn_pos.ne'
  calc
    (n : ℝ) * (α / β) * (β ^ (1 + α * (n : ℝ)) * (-β ^ (-(α * (n : ℝ))) / -(α * (n : ℝ)))) =
        (n : ℝ) * (α / β) * ((β ^ (1 + α * (n : ℝ)) * β ^ (-(α * (n : ℝ)))) /
          (α * (n : ℝ))) := by field_simp [hαn_ne]
    _ = (n : ℝ) * (α / β) * (β / (α * (n : ℝ))) := by rw [hβcancel]
    _ = 1 := by field_simp [hβ.ne', hαn_ne]

/-- **Corollary 2 (Unbiasedness of $\widehat{G}$ under Gamma):**
For $X_1, \dots, X_n \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Gamma}(\alpha, \beta)$ with
$n \ge 2$, $\alpha > 0$, and $\beta > 0$,
$$\mathbb{E}[\widehat{G}(\mathbf{X})] = G(\mathrm{Gamma}(\alpha, \beta)) =
  \frac{\Gamma(\alpha + \frac{1}{2})}{\sqrt{\pi}\,\Gamma(\alpha + 1)}.$$ -/
theorem expectation_sampleGini_gammaMeasure
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {X : Fin n → Ω → ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gammaMeasure α β) ℙ) :
    ∫ ω, sampleGini r (fun i ↦ X i ω) ∂ℙ = popGini (ProbabilityTheory.gammaMeasure α β) := by
  have hRatio := expectation_sampleGini_div_popGini_gammaMeasure hn hα hβ r hIndep hLaw
  have hG_ne : popGini (ProbabilityTheory.gammaMeasure α β) ≠ 0 := by
    rw [popGini_gammaMeasure hα hβ]
    have h1 : 0 < Real.Gamma (α + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have h3 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  exact (div_eq_one_iff_eq hG_ne).mp hRatio

/-- Unconditional canonical product-space realization of Gamma unbiasedness on
`Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β)`. -/
theorem integral_sampleGini_pi_gammaMeasure
    {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : ℝ) :
    ∫ x : Fin n → ℝ, sampleGini r x
        ∂Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β) =
      popGini (ProbabilityTheory.gammaMeasure α β) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hβ
  obtain ⟨hIndep, hLaw⟩ := pi_gammaMeasure_indep_and_law n hα hβ
  exact expectation_sampleGini_gammaMeasure hn hα hβ r hIndep hLaw

/-! ### Section 3.2: Gamma Overlap Moments and Tilted Overlap Ratios -/

/-- Closed-form four-sample overlap moment for $\mathrm{Gamma}(\alpha, \beta)$:
$\xi_0(\mathrm{Gamma}(\alpha, \beta)) =
4\Gamma(\alpha + \frac{1}{2})^2 / (\pi \Gamma(\alpha)^2 \beta^2)$. -/
theorem giniXi0_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    giniXi0 (ProbabilityTheory.gammaMeasure α β) =
      4 * Real.Gamma (α + 1 / 2) ^ 2 / (Real.pi * Real.Gamma α ^ 2 * β ^ 2) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hβ
  rw [giniXi0_eq_gmd_sq, gmd_gammaMeasure hα hβ]
  simp only [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  ring

/-- Unit-rate specialization $\xi_0(\mathrm{Gamma}(\alpha, 1)) =
\frac{4\Gamma(\alpha + \frac{1}{2})^2}{\pi \Gamma(\alpha)^2}$. -/
theorem giniXi0_gammaMeasure_one {α : ℝ} (hα : 0 < α) :
    giniXi0 (ProbabilityTheory.gammaMeasure α 1) =
      4 * Real.Gamma (α + 1 / 2) ^ 2 / (Real.pi * Real.Gamma α ^ 2) := by
  rw [giniXi0_gammaMeasure hα zero_lt_one, one_pow, mul_one]

/-- Closed-form two-sample overlap moment for $\mathrm{Gamma}(\alpha, \beta)$:
$\xi_2(\mathrm{Gamma}(\alpha, \beta)) = 2\alpha / \beta^2$. -/
theorem giniXi2_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    giniXi2 (ProbabilityTheory.gammaMeasure α β) = 2 * α / β ^ 2 := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hβ
  rw [giniXi2_eq_two_mul_variance (TauCeti.Probability.memLp_id_gammaMeasure hα hβ),
    TauCeti.Probability.variance_id_gammaMeasure hα hβ]
  ring

/-- Unit-rate specialization $\xi_2(\mathrm{Gamma}(\alpha, 1)) = 2\alpha$. -/
theorem giniXi2_gammaMeasure_one {α : ℝ} (hα : 0 < α) :
    giniXi2 (ProbabilityTheory.gammaMeasure α 1) = 2 * α := by
  rw [giniXi2_gammaMeasure hα zero_lt_one, one_pow, div_one]

/-- Scaling relation $\xi_1(\mathrm{Gamma}(\alpha, \beta)) =
\beta^{-2} \xi_1(\mathrm{Gamma}(\alpha, 1))$ for $\alpha > 0$ and $\beta > 0$. -/
private theorem giniXi1_gammaMeasure_eq_scale {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    giniXi1 (ProbabilityTheory.gammaMeasure α β) =
      β⁻¹ ^ 2 * giniXi1 (ProbabilityTheory.gammaMeasure α 1) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα zero_lt_one
  have hscale : (ProbabilityTheory.gammaMeasure α 1).map (β⁻¹ * ·) =
      ProbabilityTheory.gammaMeasure α β := by
    rw [TauCeti.Probability.gammaMeasure_map_const_mul (inv_pos.mpr hβ), div_inv_eq_mul, one_mul]
  rw [← hscale, giniXi1_map_const_mul (inv_nonneg.mpr hβ.le)]

/-- Helper: $\mathrm{Gamma}(\alpha, \beta + \lambda)$ is the pushforward of
$\mathrm{Gamma}(\alpha, \beta)$ under scaling by $\beta / (\beta + \lambda)$. -/
private theorem expTilt_gammaMeasure_eq_map {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : 0 ≤ lam) :
    expTilt (ProbabilityTheory.gammaMeasure α β) lam =
      (ProbabilityTheory.gammaMeasure α β).map ((β / (β + lam)) * ·) := by
  have hβl : 0 < β + lam := by linarith
  have htilt : expTilt (ProbabilityTheory.gammaMeasure α β) lam =
      ProbabilityTheory.gammaMeasure α (β + lam) := by
    rw [expTilt_def, TauCeti.Probability.gammaMeasure_tilted_mul hα hβ (by linarith : -lam < β),
      sub_neg_eq_add]
  rw [htilt, TauCeti.Probability.gammaMeasure_map_const_mul (div_pos hβ hβl)]
  congr 1; field_simp [hβ.ne', hβl.ne']

/-- Helper: $\mathrm{Var}_{\mathrm{Gamma}(\alpha, \beta)}(X) \neq 0$ for $\alpha, \beta > 0$. -/
private theorem gammaMeasure_variance_ne_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.variance id (ProbabilityTheory.gammaMeasure α β) ≠ 0 := by
  rw [TauCeti.Probability.variance_id_gammaMeasure hα hβ]; positivity

/-- Common quadratic-scaling derivation for $h_k(\lambda) = \beta^2 / (\beta + \lambda)^2$. -/
private theorem giniXiTiltRatio_gammaMeasure_of_scale {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : 0 ≤ lam) (ξ : Measure ℝ → ℝ) (hξ_pos : 0 < ξ (ProbabilityTheory.gammaMeasure α β))
    (hξ_scale : ∀ {c : ℝ}, 0 ≤ c →
      ξ ((ProbabilityTheory.gammaMeasure α β).map (c * ·)) =
        c ^ 2 * ξ (ProbabilityTheory.gammaMeasure α β)) :
    ξ (expTilt (ProbabilityTheory.gammaMeasure α β) lam) /
        ξ (ProbabilityTheory.gammaMeasure α β) =
      β ^ 2 / (β + lam) ^ 2 := by
  have hβl : 0 < β + lam := by linarith
  rw [expTilt_gammaMeasure_eq_map hα hβ hlam, hξ_scale (div_nonneg hβ.le hβl.le), div_pow]
  field_simp [hξ_pos.ne', hβl.ne']

/-- Tilted overlap ratio $h_0(\lambda) = \beta^2 / (\beta + \lambda)^2$ for
$\mathrm{Gamma}(\alpha, \beta)$ and $\lambda \ge 0$. -/
theorem giniXiTiltRatio0_gammaMeasure {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 ≤ lam) :
    giniXiTiltRatio0 (ProbabilityTheory.gammaMeasure α β) lam = β ^ 2 / (β + lam) ^ 2 := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hβ
  rw [giniXiTiltRatio0_def]
  exact giniXiTiltRatio_gammaMeasure_of_scale hα hβ hlam giniXi0
    (giniXi0_pos_of_variance_ne_zero (TauCeti.Probability.memLp_id_gammaMeasure hα hβ)
      (gammaMeasure_variance_ne_zero hα hβ))
    giniXi0_map_const_mul

/-- Unit-rate tilted overlap ratio $h_0(\lambda) = ((1 + \lambda)^2)^{-1}$ for
$\mathrm{Gamma}(\alpha, 1)$ and $\lambda \ge 0$. -/
theorem giniXiTiltRatio0_gammaMeasure_one {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    giniXiTiltRatio0 (ProbabilityTheory.gammaMeasure α 1) lam = ((1 + lam) ^ 2)⁻¹ := by
  rw [giniXiTiltRatio0_gammaMeasure hα zero_lt_one hlam, one_pow, one_div]

/-- Tilted overlap ratio $h_1(\lambda) = \beta^2 / (\beta + \lambda)^2$ for
$\mathrm{Gamma}(\alpha, \beta)$ and $\lambda \ge 0$. -/
theorem giniXiTiltRatio1_gammaMeasure {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 ≤ lam) :
    giniXiTiltRatio1 (ProbabilityTheory.gammaMeasure α β) lam = β ^ 2 / (β + lam) ^ 2 := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hβ
  rw [giniXiTiltRatio1_def]
  exact giniXiTiltRatio_gammaMeasure_of_scale hα hβ hlam giniXi1
    (giniXi1_pos_of_variance_ne_zero (TauCeti.Probability.memLp_id_gammaMeasure hα hβ)
      (gammaMeasure_variance_ne_zero hα hβ))
    giniXi1_map_const_mul

/-- Unit-rate tilted overlap ratio $h_1(\lambda) = ((1 + \lambda)^2)^{-1}$ for
$\mathrm{Gamma}(\alpha, 1)$ and $\lambda \ge 0$. -/
theorem giniXiTiltRatio1_gammaMeasure_one {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    giniXiTiltRatio1 (ProbabilityTheory.gammaMeasure α 1) lam = ((1 + lam) ^ 2)⁻¹ := by
  rw [giniXiTiltRatio1_gammaMeasure hα zero_lt_one hlam, one_pow, one_div]

/-- Tilted overlap ratio $h_2(\lambda) = \beta^2 / (\beta + \lambda)^2$ for
$\mathrm{Gamma}(\alpha, \beta)$ and $\lambda \ge 0$. -/
theorem giniXiTiltRatio2_gammaMeasure {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 ≤ lam) :
    giniXiTiltRatio2 (ProbabilityTheory.gammaMeasure α β) lam = β ^ 2 / (β + lam) ^ 2 := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hβ
  rw [giniXiTiltRatio2_def]
  exact giniXiTiltRatio_gammaMeasure_of_scale hα hβ hlam giniXi2
    (giniXi2_pos_of_variance_ne_zero (TauCeti.Probability.memLp_id_gammaMeasure hα hβ)
      (gammaMeasure_variance_ne_zero hα hβ))
    giniXi2_map_const_mul

/-- Unit-rate tilted overlap ratio $h_2(\lambda) = ((1 + \lambda)^2)^{-1}$ for
$\mathrm{Gamma}(\alpha, 1)$ and $\lambda \ge 0$. -/
theorem giniXiTiltRatio2_gammaMeasure_one {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    giniXiTiltRatio2 (ProbabilityTheory.gammaMeasure α 1) lam = ((1 + lam) ^ 2)⁻¹ := by
  rw [giniXiTiltRatio2_gammaMeasure hα zero_lt_one hlam, one_pow, one_div]

/-! ### Corollary 3: Closed-Form Second Moment and Variance of $\widehat{G}$ under Gamma -/

/-- **Corollary 3 (Second moment of $\widehat{G}$ under Gamma, Eq. `\eqref{equ: SECOND MOMENT}`):**
For $X_1, \dots, X_n \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Gamma}(\alpha, \beta)$ with
$n \ge 2$, $\alpha > 0$, and $\beta > 0$,
$$\mathbb{E}[\widehat{G}(\mathbf{X})^2] = \frac{1}{(n - 1)(\alpha n + 1)} +
  \frac{n - 2}{\alpha (n - 1)(\alpha n + 1)}\,\xi_1(\mathrm{Gamma}(\alpha, 1)) +
  \frac{(n - 2)(n - 3)}{\alpha (n - 1)(\alpha n + 1)}
    \frac{\Gamma(\alpha + \frac{1}{2})^2}{\pi \Gamma(\alpha)^2}.$$ -/
theorem expectation_sampleGini_sq_gammaMeasure
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {X : Fin n → Ω → ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gammaMeasure α β) ℙ) :
    ∫ ω, sampleGini r (fun i ↦ X i ω) ^ 2 ∂ℙ =
      1 / (((n : ℝ) - 1) * (α * (n : ℝ) + 1)) +
        ((n : ℝ) - 2) / (α * ((n : ℝ) - 1) * (α * (n : ℝ) + 1)) *
          giniXi1 (ProbabilityTheory.gammaMeasure α 1) +
        ((n : ℝ) - 2) * ((n : ℝ) - 3) /
          (α * ((n : ℝ) - 1) * (α * (n : ℝ) + 1)) *
          (Real.Gamma (α + 1 / 2) ^ 2 / (Real.pi * Real.Gamma α ^ 2)) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hβ
  set μ := ProbabilityTheory.gammaMeasure α β
  have hn_pos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have hNonneg : ∀ i : Fin n, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω := fun i ↦
    ae_nonneg_of_hasLaw_gammaMeasure (hLaw i)
  have hL2 : MemLp (X i₀) 2 ℙ := by
    have hL2_μ : MemLp id 2 μ := TauCeti.Probability.memLp_id_gammaMeasure hα hβ
    rwa [← (hLaw i₀).map_eq,
      memLp_map_measure_iff aestronglyMeasurable_id (hLaw i₀).aemeasurable] at hL2_μ
  rw [expectation_sampleGini_sq_ratio_form hn r hIndep hLaw hNonneg hL2
    (gammaMeasure_variance_ne_zero hα hβ)]
  have hαn_pos : 0 < α * (n : ℝ) := mul_pos hα (Nat.cast_pos.mpr hn_pos)
  have hBaseInt :
      (∫ lam in Set.Ioi (0 : ℝ),
          lam * (β ^ 2 / (β + lam) ^ 2) * laplaceTransform μ lam ^ n) =
        β ^ 2 / (α * (n : ℝ) * (α * (n : ℝ) + 1)) := by
    have hKernelEq :
        (∫ lam in Set.Ioi (0 : ℝ),
            lam * (β ^ 2 / (β + lam) ^ 2) * laplaceTransform μ lam ^ n) =
          β ^ (2 + α * (n : ℝ)) *
            ∫ lam in Set.Ioi (0 : ℝ), lam * (lam + β) ^ (-(α * (n : ℝ)) - 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
      have hlam_pos : 0 < lam := Set.mem_Ioi.mp hlam
      have hβl_pos : 0 < lam + β := by linarith
      rw [laplaceTransform_gammaMeasure_pow hα hβ hlam_pos.le n]
      have hden_comb : (lam + β) ^ (-(α * (n : ℝ))) / (lam + β) ^ 2 =
          (lam + β) ^ (-(α * (n : ℝ)) - 2) := by
        rw [← Real.rpow_two (lam + β), ← Real.rpow_sub hβl_pos]
      rw [add_comm β lam, Real.rpow_add hβ, Real.rpow_two]
      calc
        lam * (β ^ 2 / (lam + β) ^ 2) * (β ^ (α * (n : ℝ)) * (lam + β) ^ (-(α * (n : ℝ)))) =
            β ^ 2 * β ^ (α * (n : ℝ)) * (lam * ((lam + β) ^ (-(α * (n : ℝ))) / (lam + β) ^ 2)) := by
          ring
        _ = β ^ 2 * β ^ (α * (n : ℝ)) * (lam * (lam + β) ^ (-(α * (n : ℝ)) - 2)) := by
          rw [hden_comb]
    rw [hKernelEq, integral_lam_mul_add_rpow_Ioi_zero hαn_pos hβ]
    have hβcancel : β ^ (2 + α * (n : ℝ)) * β ^ (-(α * (n : ℝ))) = β ^ 2 := by
      rw [← Real.rpow_add hβ, show 2 + α * (n : ℝ) + -(α * (n : ℝ)) = 2 by ring, Real.rpow_two]
    calc
      β ^ (2 + α * (n : ℝ)) * (β ^ (-(α * (n : ℝ))) / (α * (n : ℝ) * (α * (n : ℝ) + 1))) =
          (β ^ (2 + α * (n : ℝ)) * β ^ (-(α * (n : ℝ)))) / (α * (n : ℝ) * (α * (n : ℝ) + 1)) := by
        ring
      _ = β ^ 2 / (α * (n : ℝ) * (α * (n : ℝ) + 1)) := by rw [hβcancel]
  have hIk : ∀ hk : ℝ → ℝ, (∀ lam ≥ 0, hk lam = β ^ 2 / (β + lam) ^ 2) →
      (∫ lam in Set.Ioi (0 : ℝ), lam * hk lam * laplaceTransform μ lam ^ n) =
        β ^ 2 / (α * (n : ℝ) * (α * (n : ℝ) + 1)) := fun hk hhk ↦ by
    rw [← hBaseInt]
    refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
    rw [hhk lam (Set.mem_Ioi.mp hlam).le]
  change (n : ℝ) * giniXi2 μ / (2 * ((n : ℝ) - 1)) *
      (∫ lam in Set.Ioi (0 : ℝ), lam * giniXiTiltRatio2 μ lam * laplaceTransform μ lam ^ n) +
    (n : ℝ) * ((n : ℝ) - 2) / ((n : ℝ) - 1) * giniXi1 μ *
      (∫ lam in Set.Ioi (0 : ℝ), lam * giniXiTiltRatio1 μ lam * laplaceTransform μ lam ^ n) +
    (n : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / (4 * ((n : ℝ) - 1)) * giniXi0 μ *
      (∫ lam in Set.Ioi (0 : ℝ), lam * giniXiTiltRatio0 μ lam * laplaceTransform μ lam ^ n) +
    r ^ 2 * ℙ.real {ω | X i₀ ω = 0} ^ n = _
  rw [zero_prob_of_hasLaw_gammaMeasure (hLaw i₀), zero_pow (by omega : n ≠ 0), mul_zero, add_zero,
    hIk _ (fun _ ↦ giniXiTiltRatio2_gammaMeasure hα hβ),
    hIk _ (fun _ ↦ giniXiTiltRatio1_gammaMeasure hα hβ),
    hIk _ (fun _ ↦ giniXiTiltRatio0_gammaMeasure hα hβ),
    giniXi2_gammaMeasure hα hβ, giniXi1_gammaMeasure_eq_scale hα hβ, giniXi0_gammaMeasure hα hβ]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
  have hαn1_ne : α * (n : ℝ) + 1 ≠ 0 := by linarith
  have hGamma_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hα.ne', hβ.ne', hn_ne, hn1_ne, hαn1_ne, hGamma_ne, hpi_ne]

/-- **Corollary 3 (Variance of $\widehat{G}$ under Gamma, Eq. `\eqref{equ: VARIANCE}`):**
For $X_1, \dots, X_n \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Gamma}(\alpha, \beta)$ with
$n \ge 2$, $\alpha > 0$, and $\beta > 0$,
$$\mathrm{Var}(\widehat{G}(\mathbf{X})) = \frac{1}{(n - 1)(\alpha n + 1)} +
  \frac{(n - 2)\,\xi_1(\mathrm{Gamma}(\alpha, 1))}{\alpha (n - 1)(\alpha n + 1)} -
  \frac{(1 + 4\alpha) n - (6\alpha + 1)}{(n - 1)(n\alpha + 1)}
    \frac{\Gamma(\alpha + \frac{1}{2})^2}{\pi \alpha^2 \Gamma(\alpha)^2}.$$ -/
theorem variance_sampleGini_gammaMeasure
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {X : Fin n → Ω → ℝ} (r : ℝ)
    (hIndep : ProbabilityTheory.iIndepFun X ℙ)
    (hLaw : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gammaMeasure α β) ℙ) :
    ProbabilityTheory.variance (fun ω ↦ sampleGini r (fun i ↦ X i ω)) ℙ =
      1 / (((n : ℝ) - 1) * (α * (n : ℝ) + 1)) +
        ((n : ℝ) - 2) * giniXi1 (ProbabilityTheory.gammaMeasure α 1) /
          (α * ((n : ℝ) - 1) * (α * (n : ℝ) + 1)) -
        ((1 + 4 * α) * (n : ℝ) - (6 * α + 1)) /
          (((n : ℝ) - 1) * ((n : ℝ) * α + 1)) *
          (Real.Gamma (α + 1 / 2) ^ 2 / (Real.pi * α ^ 2 * Real.Gamma α ^ 2)) := by
  have hNonneg : ∀ i : Fin n, ∀ᵐ ω ∂ℙ, 0 ≤ X i ω := fun i ↦
    ae_nonneg_of_hasLaw_gammaMeasure (hLaw i)
  have hL2 : MemLp (fun ω ↦ sampleGini r (fun i ↦ X i ω)) 2 ℙ :=
    memLp_two_sampleGini hn r (fun i ↦ (hLaw i).aemeasurable) hNonneg
  rw [ProbabilityTheory.variance_eq_sub hL2]
  simp only [Pi.pow_apply]
  rw [expectation_sampleGini_sq_gammaMeasure hn hα hβ r hIndep hLaw,
    expectation_sampleGini_gammaMeasure hn hα hβ r hIndep hLaw,
    popGini_gammaMeasure hα hβ, Real.Gamma_add_one hα.ne']
  simp only [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
  have hαn1_ne : α * (n : ℝ) + 1 ≠ 0 := by positivity
  have hnα1_ne : (n : ℝ) * α + 1 ≠ 0 := by positivity
  have hGamma_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hα.ne', hn1_ne, hαn1_ne, hnα1_ne, hGamma_ne, hpi_ne]
  ring

/-- Unconditional canonical product-space realization of the second moment of `sampleGini`
under `Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β)`. -/
theorem integral_sampleGini_sq_pi_gammaMeasure
    {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : ℝ) :
    ∫ x : Fin n → ℝ, sampleGini r x ^ 2
        ∂Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β) =
      1 / (((n : ℝ) - 1) * (α * (n : ℝ) + 1)) +
        ((n : ℝ) - 2) / (α * ((n : ℝ) - 1) * (α * (n : ℝ) + 1)) *
          giniXi1 (ProbabilityTheory.gammaMeasure α 1) +
        ((n : ℝ) - 2) * ((n : ℝ) - 3) /
          (α * ((n : ℝ) - 1) * (α * (n : ℝ) + 1)) *
          (Real.Gamma (α + 1 / 2) ^ 2 / (Real.pi * Real.Gamma α ^ 2)) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hβ
  obtain ⟨hIndep, hLaw⟩ := pi_gammaMeasure_indep_and_law n hα hβ
  exact expectation_sampleGini_sq_gammaMeasure hn hα hβ r hIndep hLaw

/-- Unconditional canonical product-space realization of the variance of `sampleGini`
under `Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β)`. -/
theorem variance_sampleGini_pi_gammaMeasure
    {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (r : ℝ) :
    ProbabilityTheory.variance (sampleGini (n := n) r)
        (Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β)) =
      1 / (((n : ℝ) - 1) * (α * (n : ℝ) + 1)) +
        ((n : ℝ) - 2) * giniXi1 (ProbabilityTheory.gammaMeasure α 1) /
          (α * ((n : ℝ) - 1) * (α * (n : ℝ) + 1)) -
        ((1 + 4 * α) * (n : ℝ) - (6 * α + 1)) /
          (((n : ℝ) - 1) * ((n : ℝ) * α + 1)) *
          (Real.Gamma (α + 1 / 2) ^ 2 / (Real.pi * α ^ 2 * Real.Gamma α ^ 2)) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hβ
  obtain ⟨hIndep, hLaw⟩ := pi_gammaMeasure_indep_and_law n hα hβ
  exact variance_sampleGini_gammaMeasure hn hα hβ r hIndep hLaw

/-! ### Erratum: Refutation of the Printed Scale-Parameter Gamma Mean and Laplace Transform -/

/-- Under the scale-parameter Gamma density
$f(y) = \frac{\beta^{-\alpha}}{\Gamma(\alpha)} y^{\alpha - 1} e^{-y/\beta}$
(`ProbabilityTheory.gammaMeasure α β⁻¹`), the expectation equals $\alpha \beta$, which differs
from the printed expression $\alpha / \beta$ whenever $\beta \neq 1$. -/
theorem integral_id_gammaMeasure_scale_ne_printed {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβ1 : β ≠ 1) :
    (∫ x, x ∂ProbabilityTheory.gammaMeasure α β⁻¹) ≠ α / β := by
  rw [TauCeti.Probability.integral_id_gammaMeasure hα (inv_pos.mpr hβ), div_inv_eq_mul]
  intro heq
  have hsq : β ^ 2 = 1 := by
    have h1 : α * β ^ 2 = α * 1 := by
      calc
        α * β ^ 2 = (α * β) * β := by ring
        _ = (α / β) * β := by rw [heq]
        _ = α * 1 := by field_simp [hβ.ne']
    exact mul_left_cancel₀ hα.ne' h1
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact hβ1 h1
  · linarith

/-- Under the rate-parameter Gamma distribution `ProbabilityTheory.gammaMeasure α β`, the Laplace
transform at $\lambda > 0$ equals $(1 + \lambda / \beta)^{-\alpha}$, which differs from the
printed expression $(\lambda + 1)^{-\alpha}$ whenever $\beta \neq 1$. -/
theorem laplaceTransform_gammaMeasure_ne_printed {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβ1 : β ≠ 1) (hlam : 0 < lam) :
    laplaceTransform (ProbabilityTheory.gammaMeasure α β) lam ≠ (lam + 1) ^ (-α) := by
  rw [laplaceTransform_gammaMeasure hα hβ hlam.le]
  intro heq
  have hbase : 1 + lam / β = lam + 1 := by
    have hpos1 : 0 ≤ 1 + lam / β := by positivity
    have hpos2 : 0 ≤ lam + 1 := by positivity
    have ha : -α ≠ 0 := neg_ne_zero.mpr hα.ne'
    have hpow := congrArg (fun x : ℝ ↦ x ^ (-α)⁻¹) heq
    rw [← Real.rpow_mul hpos1, ← Real.rpow_mul hpos2, mul_inv_cancel₀ ha, Real.rpow_one,
      Real.rpow_one] at hpow
    exact hpow
  have hdiv : lam / β = lam := by linarith
  have hmul : lam * 1 = lam * β := by
    calc
      lam * 1 = (lam / β) * β := by field_simp [hβ.ne']
      _ = lam * β := by rw [hdiv]
  exact hβ1 (mul_left_cancel₀ hlam.ne' hmul).symm

/-- Concrete zero-hypothesis counterexample witness at $\alpha = 1$, $\beta = 2$, $\lambda = 1$
refuting both the printed scale-density mean $\alpha / \beta$ and Laplace transform
$(\lambda + 1)^{-\alpha}$. -/
theorem gammaMeasure_printed_errata_witness :
    (∫ x, x ∂ProbabilityTheory.gammaMeasure 1 (2 : ℝ)⁻¹) ≠ (1 : ℝ) / 2 ∧
    laplaceTransform (ProbabilityTheory.gammaMeasure 1 2) 1 ≠ ((1 : ℝ) + 1) ^ (-(1 : ℝ)) :=
  ⟨integral_id_gammaMeasure_scale_ne_printed zero_lt_one zero_lt_two (by norm_num),
    laplaceTransform_gammaMeasure_ne_printed zero_lt_one zero_lt_two (by norm_num) zero_lt_one⟩

end Papers.arxiv_2509_14428
