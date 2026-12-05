module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Saif, Shahrokh Valaee, "RIS
   Partitioning and User Clustering for Resilient Non-Orthogonal Multiple Access UAV Networks",
   arXiv:2505.00658 (v1), https://arxiv.org/abs/2505.00658v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GammaMomentMatching
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.Distributions.Nakagami.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Nakagami.Moments

/-!
# Nakagami-$f$ Cascaded Moments, Approximate SINR, and Sum-Rate Models (`arXiv:2505.00658v1`)

This module formalizes the canonical Nakagami-$f$ probability density and Lebesgue moments,
double-Nakagami-$f$ cascaded RIS moment factor $m$, measure-theoretic $K$-element i.i.d. first
and second moments, moment-approximated SINR expressions (Equations (8)–(9)), imperfect-CSI SINR
degradation, and NOMA versus OMA cluster sum-rate comparison from Sections II-C and VI of Mohammed
Saif and Shahrokh Valaee, *"RIS Partitioning and User Clustering for Resilient Non-Orthogonal
Multiple Access UAV Networks"* (`arXiv:2505.00658v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_00658.nakagamiPDF`: Canonical alias for
  `TauCeti.Probability.nakagamiPDFReal`, with general $q$-th Lebesgue moments
  `integral_rpow_mul_nakagamiPDF`, normalization `integral_nakagamiPDF`, first moment
  `integral_mul_nakagamiPDF`, and second moment `integral_sq_mul_nakagamiPDF`.
* `Papers.arxiv_2505_00658.nakagamiMoment`: Double-Nakagami-$f$ moment factor $m$, bridged to
  `ProbabilityTheory.nakagamiFirstMoment` via `nakagamiMoment_eq_sq_prod_nakagamiFirstMoment`,
  with universal strict upper bound `nakagamiMoment_lt_one` and Rayleigh value
  `nakagamiMoment_one_one`.
* `Papers.arxiv_2505_00658.cascadedArraySecondMoment`,
  `Papers.arxiv_2505_00658.integral_sq_sum_mul_of_hasLaw_nakagamiMeasure`,
  `Papers.arxiv_2505_00658.tendsto_cascadedArraySecondMoment_div_sq_atTop`: Exact
  measure-theoretic $K$-element i.i.d. double-Nakagami-$f$ first and second moments on
  `TauCeti.Probability.nakagamiMeasure` and large-$K$ asymptotic ratio convergence to $1$.
* `Papers.arxiv_2505_00658.normDirectSNR`, `Papers.arxiv_2505_00658.normCascadedSNR`,
  `Papers.arxiv_2505_00658.approxSINR`, `Papers.arxiv_2505_00658.approxSINRNoDirect`:
  Normalized SNRs and moment-approximated SINR expressions (Equations (8)–(9)), with strict
  monotonicity in $\alpha_u$ and $K$ and strict antitonicity in interfering allocations.
* `Papers.arxiv_2505_00658.imperfectCSISINR`,
  `Papers.arxiv_2505_00658.nomaClusterSumRate`,
  `Papers.arxiv_2505_00658.omaClusterSumRate`: Section VI imperfect-CSI SINR degradation and
  single-user NOMA/OMA sum-rate equivalence.

## Source correspondence

* Section II-C (Equations (8)–(9), , , lines 396–415):
  `nakagamiPDF`, `integral_rpow_mul_nakagamiPDF`, `integral_nakagamiPDF`,
  `integral_mul_nakagamiPDF`, `integral_mul_nakagamiPDF_unit`, `integral_sq_mul_nakagamiPDF`,
  `nakagamiMoment`, `nakagamiMoment_pos`, `nakagamiMoment_lt_one`, `nakagamiMoment_one_one`,
  `nakagamiMoment_eq_sq_prod_nakagamiFirstMoment`, `nakagamiMoment_eq_sq_prod_first_moment`,
  `cascadedArraySecondMoment`, `sum_iid_cascadedArraySecondMoment`,
  `integral_sq_sum_mul_of_hasLaw_nakagamiMeasure`, `tendsto_cascadedArraySecondMoment_div_sq_atTop`,
  `normDirectSNR`, `normCascadedSNR`, `approxSINR`, `approxSINRNoDirect`,
  `approxSINR_zero_direct_eq_approxSINRNoDirect`, `approxSINR_from_moment_ratio`,
  `approxSINR_strictMono_alpha_self`, `approxSINRNoDirect_strictMono_K`,
  `approxSINR_strictAnti_interference_alpha`.
* Section VI-B (lines 887–888, 1001–1006): `imperfectCSISINR`,
  `imperfectCSISINR_zero_err_eq_approxSINR`, `imperfectCSISINR_le_approxSINR`, `nomaUserRate`,
  `omaUserRate`, `nomaClusterSumRate`, `omaClusterSumRate`,
  `nomaClusterSumRate_singleton_eq_omaClusterSumRate`.

## Statement Discrepancies and Repairs

In line 402, the second displayed expectation writes $\mathrm{E}\{|X_u^{\mathrm{direct}}|^2\}$ on
the far left-hand side as a typographical label for $\mathrm{E}\{|X_u^{\mathrm{aligned}}|^2\}$ and
substitutes $(\mathbb{E}[H_u])^2 = K^2 m$ for $\mathbb{E}[H_u^2]$ of the $K$-element unit-spread
($\Omega_1 = \Omega_2 = 1$) i.i.d. double-Nakagami-$f$ sum
$H_u = \sum_{k=1}^K |g^{(k)}_{u,r}| |h^{(k)}_{r,a}|$; the exact i.i.d. second moment proved in
`integral_sq_sum_mul_of_hasLaw_nakagamiMeasure` is $K + K(K-1)m = K^2 m + K(1 - m) > K^2 m$, whose
ratio to $K^2 m$ tends to $1$ as $K \to \infty$ (see `## Formalization Notes` §3 in
`Papers/arxiv_2505_00658/README.md`).
-/

public section

namespace Papers.arxiv_2505_00658

/-! ### Canonical Nakagami-$f$ Density, Moments, and Double-Nakagami-$f$ Second Moment -/

/-- Canonical probability density function of a Nakagami-$f$ fading amplitude on $(0, \infty)$
with shape parameter $f > 0$ and spread parameter $\Omega > 0$, reusing
`TauCeti.Probability.nakagamiPDFReal`. -/
noncomputable abbrev nakagamiPDF (f Ω x : ℝ) : ℝ :=
  TauCeti.Probability.nakagamiPDFReal f Ω x
/-- Evaluation of `nakagamiPDF` on $(0, \infty)$ for $f > 0$ and $\Omega > 0$. -/
theorem nakagamiPDF_of_pos {f Ω x : ℝ} (hf : 0 < f) (hΩ : 0 < Ω) (hx : 0 < x) :
    nakagamiPDF f Ω x =
      (2 * f ^ f / (Real.Gamma f * Ω ^ f)) * x ^ (2 * f - 1) * Real.exp (-f * x ^ 2 / Ω) := by
  rw [nakagamiPDF, TauCeti.Probability.nakagamiPDFReal_of_pos hf hΩ hx,
    Real.div_rpow hf.le hΩ.le f]
  have h1 : -(f / Ω * x ^ 2) = -f * x ^ 2 / Ω := by ring
  rw [h1]
  ring
/-- `nakagamiPDF` vanishes on $(-\infty, 0]$. -/
theorem nakagamiPDF_of_nonpos (f Ω : ℝ) {x : ℝ} (hx : x ≤ 0) : nakagamiPDF f Ω x = 0 :=
  TauCeti.Probability.nakagamiPDFReal_of_nonpos hx
/-- Nonnegativity of `nakagamiPDF` on all of $\mathbb{R}$. -/
theorem nakagamiPDF_nonneg (f Ω x : ℝ) : 0 ≤ nakagamiPDF f Ω x :=
  TauCeti.Probability.nakagamiPDFReal_nonneg f Ω x

/-- General $q$-th Lebesgue moment ($q > -2 f$) of the canonical Nakagami-$f$ density on
$(0, \infty)$: $\int_0^\infty x^q p_{f, \Omega}(x)\,dx =
\frac{\Gamma(f + q / 2)}{\Gamma(f)} (\Omega / f)^{q/2}$. -/
theorem integral_rpow_mul_nakagamiPDF {f Ω q : ℝ}
    (hf : 0 < f) (hΩ : 0 < Ω) (hq : -2 * f < q) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ q * nakagamiPDF f Ω x) =
      (Real.Gamma (f + q / 2) / Real.Gamma f) * (Ω / f) ^ (q / 2) := by
  set a : ℝ := f + q / 2
  set r : ℝ := f / Ω
  have ha : 0 < a := by dsimp [a]; linarith
  have hr : 0 < r := div_pos hf hΩ
  have hcongr :
      (∫ x in Set.Ioi (0 : ℝ), x ^ q * nakagamiPDF f Ω x) =
        ∫ x in Set.Ioi (0 : ℝ), (f ^ f / (Real.Gamma f * Ω ^ f)) *
          ((2 * x ^ ((2 : ℝ) - 1)) •
            ((x ^ (2 : ℝ)) ^ (a - 1) * Real.exp (-(r * x ^ (2 : ℝ))))) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hx
    rw [nakagamiPDF_of_pos hf hΩ hx_pos, smul_eq_mul]
    have hx1 : x ^ ((2 : ℝ) - 1) = x ^ (1 : ℝ) := by norm_num
    have hx_pow : x ^ ((2 : ℝ) - 1) * (x ^ (2 : ℝ)) ^ (a - 1) = x ^ q * x ^ (2 * f - 1) := by
      rw [hx1, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
      have hexp : (1 : ℝ) + 2 * (a - 1) = q + (2 * f - 1) := by dsimp [a]; ring
      rw [hexp, Real.rpow_add hx_pos]
    have hexp_eq : Real.exp (-(r * x ^ (2 : ℝ))) = Real.exp (-f * x ^ 2 / Ω) := by
      rw [Real.rpow_two]; congr 1; dsimp [r]; ring
    rw [hexp_eq]
    calc x ^ q * ((2 * f ^ f / (Real.Gamma f * Ω ^ f)) * x ^ (2 * f - 1) *
            Real.exp (-f * x ^ 2 / Ω))
        = (f ^ f / (Real.Gamma f * Ω ^ f)) * (2 * (x ^ q * x ^ (2 * f - 1)) *
            Real.exp (-f * x ^ 2 / Ω)) := by ring
      _ = (f ^ f / (Real.Gamma f * Ω ^ f)) * (2 * x ^ ((2 : ℝ) - 1) *
            ((x ^ (2 : ℝ)) ^ (a - 1) * Real.exp (-f * x ^ 2 / Ω))) := by rw [← hx_pow]; ring
  rw [hcongr, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_comp_rpow_Ioi_of_pos
      (g := fun y ↦ y ^ (a - 1) * Real.exp (-(r * y))) zero_lt_two,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  have h1r : 1 / r = Ω / f := by dsimp [r]; rw [one_div_div]
  rw [h1r, Real.rpow_add (div_pos hΩ hf) f (q / 2), Real.div_rpow hΩ.le hf.le f]
  have hf_pow : f ^ f ≠ 0 := (Real.rpow_pos_of_pos hf f).ne'
  have hΩ_pow : Ω ^ f ≠ 0 := (Real.rpow_pos_of_pos hΩ f).ne'
  have hGf : Real.Gamma f ≠ 0 := (Real.Gamma_pos_of_pos hf).ne'
  field_simp

/-- Normalization of the Nakagami-$f$ PDF: $\int_0^\infty p_{f, \Omega}(x)\,dx = 1$. -/
theorem integral_nakagamiPDF {f Ω : ℝ} (hf : 0 < f) (hΩ : 0 < Ω) :
    (∫ x in Set.Ioi (0 : ℝ), nakagamiPDF f Ω x) = 1 := by
  have h0 : (∫ x in Set.Ioi (0 : ℝ), nakagamiPDF f Ω x) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (0 : ℝ) * nakagamiPDF f Ω x := by simp
  rw [h0, integral_rpow_mul_nakagamiPDF hf hΩ (by linarith)]
  simp [(Real.Gamma_pos_of_pos hf).ne']

/-- First moment (mean) of a Nakagami-$f$ amplitude on $(0, \infty)$:
$\int_0^\infty x p_{f, \Omega}(x)\,dx = \frac{\Gamma(f + 1/2)}{\Gamma(f)} \sqrt{\Omega / f} =
\mathrm{nakagamiFirstMoment}(f, \Omega)$. -/
theorem integral_mul_nakagamiPDF {f Ω : ℝ} (hf : 0 < f) (hΩ : 0 < Ω) :
    (∫ x in Set.Ioi (0 : ℝ), x * nakagamiPDF f Ω x) =
      (Real.Gamma (f + 1 / 2) / Real.Gamma f) * √(Ω / f) := by
  have h1 : (∫ x in Set.Ioi (0 : ℝ), x * nakagamiPDF f Ω x) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (1 : ℝ) * nakagamiPDF f Ω x := by simp
  rw [h1, integral_rpow_mul_nakagamiPDF hf hΩ (by linarith), Real.sqrt_eq_rpow]

/-- Unit-spread ($\Omega = 1$) Nakagami-$f$ mean:
$\int_0^\infty x p_{f, 1}(x)\,dx = \frac{\Gamma(f + 1/2)}{\sqrt{f} \Gamma(f)}$. -/
theorem integral_mul_nakagamiPDF_unit {f : ℝ} (hf : 0 < f) :
    (∫ x in Set.Ioi (0 : ℝ), x * nakagamiPDF f 1 x) =
      Real.Gamma (f + 1 / 2) / (√f * Real.Gamma f) := by
  rw [integral_mul_nakagamiPDF hf zero_lt_one, Real.sqrt_div zero_le_one, Real.sqrt_one]
  ring

/-- Second moment of a Nakagami-$f$ amplitude on $(0, \infty)$:
$\int_0^\infty x^2 p_{f, \Omega}(x)\,dx = \Omega$. -/
theorem integral_sq_mul_nakagamiPDF {f Ω : ℝ} (hf : 0 < f) (hΩ : 0 < Ω) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * nakagamiPDF f Ω x) = Ω := by
  have h2 : (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * nakagamiPDF f Ω x) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (2 : ℝ) * nakagamiPDF f Ω x := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Real.rpow_two]
  rw [h2, integral_rpow_mul_nakagamiPDF hf hΩ (by linarith)]
  have hhalf : (2 : ℝ) / 2 = 1 := by norm_num
  rw [hhalf, Real.rpow_one, Real.Gamma_add_one hf.ne']
  have hGf : Real.Gamma f ≠ 0 := (Real.Gamma_pos_of_pos hf).ne'
  field_simp [hf.ne']

/-- Double-Nakagami-$f$ moment parameter
$m = \frac{1}{f_1 f_2} \left(\frac{\Gamma(f_1 + 1/2)}{\Gamma(f_1)}\right)^2
\left(\frac{\Gamma(f_2 + 1/2)}{\Gamma(f_2)}\right)^2$ appearing in the expected cascaded channel
power $\mathrm{E}\{|X_u^{\mathrm{aligned}}|^2\} = \Gamma_u (\alpha^a_{u,r})^2 K^2 m$. -/
noncomputable def nakagamiMoment (f₁ f₂ : ℝ) : ℝ :=
  (1 / (f₁ * f₂)) * (Real.Gamma (f₁ + 1 / 2) / Real.Gamma f₁) ^ 2 *
    (Real.Gamma (f₂ + 1 / 2) / Real.Gamma f₂) ^ 2
/-- Definitional unfolding of `nakagamiMoment`. -/
@[simp]
theorem nakagamiMoment_def (f₁ f₂ : ℝ) :
    nakagamiMoment f₁ f₂ = (1 / (f₁ * f₂)) * (Real.Gamma (f₁ + 1 / 2) / Real.Gamma f₁) ^ 2 *
      (Real.Gamma (f₂ + 1 / 2) / Real.Gamma f₂) ^ 2 := by rfl
/-- Symmetry of the double-Nakagami-$f$ moment parameter in the two hop fading parameters
$f_1, f_2$. -/
theorem nakagamiMoment_symm (f₁ f₂ : ℝ) : nakagamiMoment f₁ f₂ = nakagamiMoment f₂ f₁ := by
  simp only [nakagamiMoment]; ring
/-- Strict positivity of the double-Nakagami-$f$ moment parameter $m$ for shape parameters
$f_1 > 0$ and $f_2 > 0$. -/
theorem nakagamiMoment_pos {f₁ f₂ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    0 < nakagamiMoment f₁ f₂ := by
  rw [nakagamiMoment]
  have hG1 : 0 < Real.Gamma f₁ := Real.Gamma_pos_of_pos hf₁
  have hG1h : 0 < Real.Gamma (f₁ + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma f₂ := Real.Gamma_pos_of_pos hf₂
  have hG2h : 0 < Real.Gamma (f₂ + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity
/-- Nonnegativity of the double-Nakagami-$f$ moment parameter $m$ for $f_1 > 0$ and $f_2 > 0$. -/
theorem nakagamiMoment_nonneg {f₁ f₂ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    0 ≤ nakagamiMoment f₁ f₂ := le_of_lt (nakagamiMoment_pos hf₁ hf₂)
/-- Canonical bridge identifying `nakagamiMoment f₁ f₂` with the squared product of
`ProbabilityTheory.nakagamiFirstMoment` at unit spread ($\Omega_1 = \Omega_2 = 1$). -/
theorem nakagamiMoment_eq_sq_prod_nakagamiFirstMoment {f₁ f₂ : ℝ}
    (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    nakagamiMoment f₁ f₂ =
      (ProbabilityTheory.nakagamiFirstMoment f₁ 1 *
        ProbabilityTheory.nakagamiFirstMoment f₂ 1) ^ 2 := by
  rw [nakagamiMoment_def, ProbabilityTheory.nakagamiFirstMoment_def,
    ProbabilityTheory.nakagamiFirstMoment_def, Real.sqrt_one]
  have hGf₁ : Real.Gamma f₁ ≠ 0 := (Real.Gamma_pos_of_pos hf₁).ne'
  have hGf₂ : Real.Gamma f₂ ≠ 0 := (Real.Gamma_pos_of_pos hf₂).ne'
  have hsf₁ : √f₁ ≠ 0 := (Real.sqrt_pos.mpr hf₁).ne'
  have hsf₂ : √f₂ ≠ 0 := (Real.sqrt_pos.mpr hf₂).ne'
  field_simp
  rw [Real.sq_sqrt hf₁.le, Real.sq_sqrt hf₂.le]
/-- Strict upper bound $m < 1$ for all Nakagami-$f$ shape parameters $f_1 > 0$ and $f_2 > 0$,
reflecting strict positivity of Nakagami variance. -/
theorem nakagamiMoment_lt_one {f₁ f₂ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    nakagamiMoment f₁ f₂ < 1 := by
  rw [nakagamiMoment_eq_sq_prod_nakagamiFirstMoment hf₁ hf₂, mul_pow]
  have h1 : ProbabilityTheory.nakagamiFirstMoment f₁ 1 ^ 2 < 1 :=
    ProbabilityTheory.nakagamiFirstMoment_sq_lt hf₁ zero_lt_one
  have h2 : ProbabilityTheory.nakagamiFirstMoment f₂ 1 ^ 2 < 1 :=
    ProbabilityTheory.nakagamiFirstMoment_sq_lt hf₂ zero_lt_one
  have h1_nn : 0 ≤ ProbabilityTheory.nakagamiFirstMoment f₁ 1 ^ 2 := sq_nonneg _
  have h2_pos : 0 < ProbabilityTheory.nakagamiFirstMoment f₂ 1 ^ 2 :=
    sq_pos_of_pos (ProbabilityTheory.nakagamiFirstMoment_pos hf₂ zero_lt_one)
  nlinarith
/-- For Rayleigh fading on both hops ($f_1 = f_2 = 1$), the double-Nakagami-$f$ moment parameter
evaluates to $m = (\pi / 4)^2$. -/
theorem nakagamiMoment_one_one : nakagamiMoment 1 1 = (Real.pi / 4) ^ 2 := by
  rw [nakagamiMoment_eq_sq_prod_nakagamiFirstMoment zero_lt_one zero_lt_one,
    ProbabilityTheory.nakagamiFirstMoment_one zero_lt_one, mul_pow,
    Real.sq_sqrt (by positivity)]
  ring

/-- Integral identity for `nakagamiMoment`: for $f_1, f_2 > 0$, $m$ equals the squared product of
the unit-spread Nakagami-$f_1$ and Nakagami-$f_2$ first moments, so the $K$-element mean-square
$(\mathbb{E}[H_u])^2 = (K \mu_1 \mu_2)^2$ equals $K^2 m$. -/
theorem nakagamiMoment_eq_sq_prod_first_moment {f₁ f₂ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) (K : ℕ) :
    ((∫ x in Set.Ioi (0 : ℝ), x * nakagamiPDF f₁ 1 x) *
        (∫ y in Set.Ioi (0 : ℝ), y * nakagamiPDF f₂ 1 y)) ^ 2 = nakagamiMoment f₁ f₂ ∧
      ((K : ℝ) * (∫ x in Set.Ioi (0 : ℝ), x * nakagamiPDF f₁ 1 x) *
        (∫ y in Set.Ioi (0 : ℝ), y * nakagamiPDF f₂ 1 y)) ^ 2 =
        (K : ℝ) ^ 2 * nakagamiMoment f₁ f₂ := by
  have hprod :
      ((∫ x in Set.Ioi (0 : ℝ), x * nakagamiPDF f₁ 1 x) *
        (∫ y in Set.Ioi (0 : ℝ), y * nakagamiPDF f₂ 1 y)) ^ 2 = nakagamiMoment f₁ f₂ := by
    rw [integral_mul_nakagamiPDF_unit hf₁, integral_mul_nakagamiPDF_unit hf₂, nakagamiMoment]
    have hGf₁ : Real.Gamma f₁ ≠ 0 := (Real.Gamma_pos_of_pos hf₁).ne'
    have hGf₂ : Real.Gamma f₂ ≠ 0 := (Real.Gamma_pos_of_pos hf₂).ne'
    have hsf₁ : √f₁ ≠ 0 := (Real.sqrt_pos.mpr hf₁).ne'
    have hsf₂ : √f₂ ≠ 0 := (Real.sqrt_pos.mpr hf₂).ne'
    field_simp
    rw [Real.sq_sqrt hf₁.le, Real.sq_sqrt hf₂.le]
  refine ⟨hprod, ?_⟩
  calc ((K : ℝ) * (∫ x in Set.Ioi (0 : ℝ), x * nakagamiPDF f₁ 1 x) *
          (∫ y in Set.Ioi (0 : ℝ), y * nakagamiPDF f₂ 1 y)) ^ 2
      = (K : ℝ) ^ 2 * ((∫ x in Set.Ioi (0 : ℝ), x * nakagamiPDF f₁ 1 x) *
          (∫ y in Set.Ioi (0 : ℝ), y * nakagamiPDF f₂ 1 y)) ^ 2 := by ring
    _ = (K : ℝ) ^ 2 * nakagamiMoment f₁ f₂ := by rw [hprod]

/-- Exact second moment $\mathbb{E}[H_u^2] = K \Omega_1 \Omega_2 + K(K - 1) \Omega_1 \Omega_2 m$ of
the $K$-element i.i.d. double-Nakagami-$f$ sum $H_u = \sum_{k=1}^K Z_k$ with per-element second
moment $\mathbb{E}[Z_k^2] = \Omega_1 \Omega_2$ and squared mean
$(\mathbb{E}[Z_k])^2 = \Omega_1 \Omega_2 m$. -/
def cascadedArraySecondMoment (K : ℕ) (Ω₁ Ω₂ m : ℝ) : ℝ :=
  (K : ℝ) * Ω₁ * Ω₂ + (K : ℝ) * ((K : ℝ) - 1) * Ω₁ * Ω₂ * m
/-- Definitional unfolding of `cascadedArraySecondMoment`. -/
theorem cascadedArraySecondMoment_def (K : ℕ) (Ω₁ Ω₂ m : ℝ) :
    cascadedArraySecondMoment K Ω₁ Ω₂ m =
      (K : ℝ) * Ω₁ * Ω₂ + (K : ℝ) * ((K : ℝ) - 1) * Ω₁ * Ω₂ * m := by rfl

/-- Exact i.i.d. double-sum decomposition: for any $K \times K$ cross-moment matrix `E_prod` with
diagonal $\Omega_1 \Omega_2$ and off-diagonal $\Omega_1 \Omega_2 m$,
$\sum_{k, l} E_{\mathrm{prod}}(k, l) = K \Omega_1 \Omega_2 + K(K - 1) \Omega_1 \Omega_2 m =
K^2 \Omega_1 \Omega_2 m + K \Omega_1 \Omega_2 (1 - m)$. -/
theorem sum_iid_cascadedArraySecondMoment {K : ℕ} {Ω₁ Ω₂ m : ℝ} {E_prod : Fin K → Fin K → ℝ}
    (hdiag : ∀ k : Fin K, E_prod k k = Ω₁ * Ω₂)
    (hoff : ∀ k l : Fin K, k ≠ l → E_prod k l = Ω₁ * Ω₂ * m) :
    ∑ k : Fin K, ∑ l : Fin K, E_prod k l = cascadedArraySecondMoment K Ω₁ Ω₂ m ∧
      cascadedArraySecondMoment K Ω₁ Ω₂ m =
        (K : ℝ) ^ 2 * Ω₁ * Ω₂ * m + (K : ℝ) * Ω₁ * Ω₂ * (1 - m) := by
  have hrow (k : Fin K) :
      ∑ l : Fin K, E_prod k l = Ω₁ * Ω₂ + ((K : ℝ) - 1) * (Ω₁ * Ω₂ * m) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hdiag k]
    have hrest : ∑ l ∈ Finset.univ.erase k, E_prod k l =
        ∑ _l ∈ Finset.univ.erase k, Ω₁ * Ω₂ * m :=
      Finset.sum_congr rfl fun l hl ↦ hoff k l (Finset.ne_of_mem_erase hl).symm
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rcases K with _ | K'
    · exact Fin.elim0 k
    · simp
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    cascadedArraySecondMoment]
  exact ⟨by ring, by ring⟩

/-- Measure-theoretic first and second moments of the $K$-element cophased i.i.d.
double-Nakagami-$f$ sum $H(\omega) = \sum_{k=1}^K X_k(\omega) Y_k(\omega)$ on a probability space
$(\Omega_0, P)$ with $X_k \sim \mathrm{Nakagami}(f_1, \Omega_1)$ and
$Y_k \sim \mathrm{Nakagami}(f_2, \Omega_2)$:
$(\mathbb{E}[H])^2 = K^2 \Omega_1 \Omega_2 m$, while the exact second moment is
$\mathbb{E}[H^2] = K \Omega_1 \Omega_2 + K(K - 1) \Omega_1 \Omega_2 m > K^2 \Omega_1 \Omega_2 m$
for all $K > 0$. -/
theorem integral_sq_sum_mul_of_hasLaw_nakagamiMeasure
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : MeasureTheory.Measure Ω₀}
    {K : ℕ} {X Y : Fin K → Ω₀ → ℝ} {f₁ Ω₁ f₂ Ω₂ : ℝ}
    (hf₁ : 0 < f₁) (hΩ₁ : 0 < Ω₁) (hf₂ : 0 < f₂) (hΩ₂ : 0 < Ω₂)
    (hX : ∀ k, ProbabilityTheory.HasLaw (X k) (TauCeti.Probability.nakagamiMeasure f₁ Ω₁) P)
    (hY : ∀ k, ProbabilityTheory.HasLaw (Y k) (TauCeti.Probability.nakagamiMeasure f₂ Ω₂) P)
    (hindep_xy : ∀ k, ProbabilityTheory.IndepFun (X k) (Y k) P)
    (hindep_elem : ∀ k l, k ≠ l →
      ProbabilityTheory.IndepFun (fun ω ↦ X k ω * Y k ω) (fun ω ↦ X l ω * Y l ω) P) :
    (∫ ω, (∑ k : Fin K, X k ω * Y k ω) ∂P) ^ 2 =
        (K : ℝ) ^ 2 * Ω₁ * Ω₂ * nakagamiMoment f₁ f₂ ∧
      ∫ ω, (∑ k : Fin K, X k ω * Y k ω) ^ 2 ∂P =
        cascadedArraySecondMoment K Ω₁ Ω₂ (nakagamiMoment f₁ f₂) := by
  have hint_finset : ∀ (s : Finset (Fin K)) (f : Fin K → Ω₀ → ℝ),
      (∀ i ∈ s, MeasureTheory.Integrable (f i) P) →
        MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
          fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; exact Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hint_sum : ∀ (s : Finset (Fin K)) (f : Fin K → Ω₀ → ℝ),
      (∀ i ∈ s, MeasureTheory.Integrable (f i) P) →
        ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
          fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha,
        MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
          (hint_finset s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
  have hint_z : ∀ k : Fin K, MeasureTheory.Integrable (fun ω ↦ X k ω * Y k ω) P := fun k ↦ by
    have h1X : MeasureTheory.Integrable (X k) P := (hX k).integrable (by
      change MeasureTheory.Integrable (fun x : ℝ ↦ x) _
      simpa [pow_one] using TauCeti.Probability.integrable_pow_nakagamiMeasure f₁ Ω₁ 1)
    have h1Y : MeasureTheory.Integrable (Y k) P := (hY k).integrable (by
      change MeasureTheory.Integrable (fun x : ℝ ↦ x) _
      simpa [pow_one] using TauCeti.Probability.integrable_pow_nakagamiMeasure f₂ Ω₂ 1)
    exact (hindep_xy k).integrable_mul h1X h1Y
  have hint_sqX : ∀ k : Fin K, MeasureTheory.Integrable (fun ω ↦ X k ω ^ 2) P := fun k ↦ by
    have hLp : MeasureTheory.MemLp (X k) 2 P :=
      (hX k).memLp ((MeasureTheory.memLp_two_iff_integrable_sq
        measurable_id.aestronglyMeasurable).2
        (TauCeti.Probability.integrable_pow_nakagamiMeasure f₁ Ω₁ 2))
    exact hLp.integrable_sq
  have hint_sqY : ∀ k : Fin K, MeasureTheory.Integrable (fun ω ↦ Y k ω ^ 2) P := fun k ↦ by
    have hLp : MeasureTheory.MemLp (Y k) 2 P :=
      (hY k).memLp ((MeasureTheory.memLp_two_iff_integrable_sq
        measurable_id.aestronglyMeasurable).2
        (TauCeti.Probability.integrable_pow_nakagamiMeasure f₂ Ω₂ 2))
    exact hLp.integrable_sq
  have hindep_sq : ∀ k : Fin K,
      ProbabilityTheory.IndepFun (fun ω ↦ X k ω ^ 2) (fun ω ↦ Y k ω ^ 2) P := fun k ↦
    (hindep_xy k).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hint_z2 : ∀ k : Fin K, MeasureTheory.Integrable (fun ω ↦ (X k ω * Y k ω) ^ 2) P :=
    fun k ↦ by
      have hsq : (fun ω ↦ (X k ω * Y k ω) ^ 2) = fun ω ↦ X k ω ^ 2 * Y k ω ^ 2 := by
        ext ω; ring
      rw [hsq]
      exact (hindep_sq k).integrable_mul (hint_sqX k) (hint_sqY k)
  have hmean_z : ∀ k : Fin K,
      ∫ ω, X k ω * Y k ω ∂P =
        ProbabilityTheory.nakagamiFirstMoment f₁ Ω₁ *
          ProbabilityTheory.nakagamiFirstMoment f₂ Ω₂ := fun k ↦
    ProbabilityTheory.integral_mul_of_hasLaw_nakagamiMeasure hf₁ hΩ₁ hf₂ hΩ₂
      (hX k) (hY k) (hindep_xy k)
  have hmu_sq :
      (ProbabilityTheory.nakagamiFirstMoment f₁ Ω₁ *
        ProbabilityTheory.nakagamiFirstMoment f₂ Ω₂) ^ 2 =
        Ω₁ * Ω₂ * nakagamiMoment f₁ f₂ := by
    rw [nakagamiMoment_eq_sq_prod_nakagamiFirstMoment hf₁ hf₂,
      ProbabilityTheory.nakagamiFirstMoment_def, ProbabilityTheory.nakagamiFirstMoment_def,
      ProbabilityTheory.nakagamiFirstMoment_def, ProbabilityTheory.nakagamiFirstMoment_def,
      Real.sqrt_one]
    have hsq1 : (√Ω₁) ^ 2 = Ω₁ := Real.sq_sqrt hΩ₁.le
    have hsq2 : (√Ω₂) ^ 2 = Ω₂ := Real.sq_sqrt hΩ₂.le
    have hGf₁ : Real.Gamma f₁ ≠ 0 := (Real.Gamma_pos_of_pos hf₁).ne'
    have hGf₂ : Real.Gamma f₂ ≠ 0 := (Real.Gamma_pos_of_pos hf₂).ne'
    have hsf₁ : √f₁ ≠ 0 := (Real.sqrt_pos.mpr hf₁).ne'
    have hsf₂ : √f₂ ≠ 0 := (Real.sqrt_pos.mpr hf₂).ne'
    field_simp
    nlinarith [hsq1, hsq2]
  have hmean :
      (∫ ω, (∑ k : Fin K, X k ω * Y k ω) ∂P) ^ 2 =
        (K : ℝ) ^ 2 * Ω₁ * Ω₂ * nakagamiMoment f₁ f₂ := by
    rw [hint_sum Finset.univ (fun k ω ↦ X k ω * Y k ω) (fun k _ ↦ hint_z k)]
    simp_rw [hmean_z, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_pow, hmu_sq]
    ring
  have hdiag : ∀ k : Fin K,
      ∫ ω, (X k ω * Y k ω) * (X k ω * Y k ω) ∂P = Ω₁ * Ω₂ := fun k ↦ by
    have hmul : (fun ω ↦ (X k ω * Y k ω) * (X k ω * Y k ω)) =
        fun ω ↦ X k ω ^ 2 * Y k ω ^ 2 := by ext ω; ring
    have hX2 : ∫ ω, X k ω ^ 2 ∂P = Ω₁ := by
      have hc := (hX k).integral_comp (measurable_id.pow_const 2).aestronglyMeasurable
      dsimp only [Function.comp_def] at hc
      exact hc.trans (TauCeti.Probability.integral_sq_nakagamiMeasure hf₁ hΩ₁)
    have hY2 : ∫ ω, Y k ω ^ 2 ∂P = Ω₂ := by
      have hc := (hY k).integral_comp (measurable_id.pow_const 2).aestronglyMeasurable
      dsimp only [Function.comp_def] at hc
      exact hc.trans (TauCeti.Probability.integral_sq_nakagamiMeasure hf₂ hΩ₂)
    rw [hmul, (hindep_sq k).integral_fun_mul_eq_mul_integral
      (hint_sqX k).aestronglyMeasurable (hint_sqY k).aestronglyMeasurable, hX2, hY2]
  have hoff : ∀ k l : Fin K, k ≠ l →
      ∫ ω, (X k ω * Y k ω) * (X l ω * Y l ω) ∂P = Ω₁ * Ω₂ * nakagamiMoment f₁ f₂ := fun k l hne ↦ by
    rw [(hindep_elem k l hne).integral_fun_mul_eq_mul_integral
      (hint_z k).aestronglyMeasurable (hint_z l).aestronglyMeasurable, hmean_z k, hmean_z l,
      ← sq, hmu_sq]
  have hint_prod : ∀ k l : Fin K,
      MeasureTheory.Integrable (fun ω ↦ (X k ω * Y k ω) * (X l ω * Y l ω)) P := fun k l ↦ by
    by_cases hkl : k = l
    · subst hkl; simpa [sq] using hint_z2 k
    · exact (hindep_elem k l hkl).integrable_mul (hint_z k) (hint_z l)
  have hsecond :
      ∫ ω, (∑ k : Fin K, X k ω * Y k ω) ^ 2 ∂P =
        cascadedArraySecondMoment K Ω₁ Ω₂ (nakagamiMoment f₁ f₂) := by
    have hexpand : (fun ω ↦ (∑ k : Fin K, X k ω * Y k ω) ^ 2) =
        fun ω ↦ ∑ k : Fin K, ∑ l : Fin K, (X k ω * Y k ω) * (X l ω * Y l ω) := by
      ext ω; rw [sq, Finset.sum_mul_sum]
    rw [hexpand, hint_sum Finset.univ
      (fun k ω ↦ ∑ l : Fin K, (X k ω * Y k ω) * (X l ω * Y l ω))
      (fun k _ ↦ hint_finset Finset.univ (fun l ω ↦ (X k ω * Y k ω) * (X l ω * Y l ω))
        (fun l _ ↦ hint_prod k l))]
    have hinner : ∀ k : Fin K,
        ∫ ω, (∑ l : Fin K, (X k ω * Y k ω) * (X l ω * Y l ω)) ∂P =
          ∑ l : Fin K, ∫ ω, (X k ω * Y k ω) * (X l ω * Y l ω) ∂P := fun k ↦
      hint_sum Finset.univ (fun l ω ↦ (X k ω * Y k ω) * (X l ω * Y l ω)) (fun l _ ↦ hint_prod k l)
    simp_rw [hinner]
    exact (sum_iid_cascadedArraySecondMoment hdiag hoff).1
  exact ⟨hmean, hsecond⟩

/-- As $K \to \infty$, the ratio of the exact i.i.d. second moment `cascadedArraySecondMoment` to
the mean-square approximation $K^2 \Omega_1 \Omega_2 m$ converges to $1$. -/
theorem tendsto_cascadedArraySecondMoment_div_sq_atTop {Ω₁ Ω₂ m : ℝ}
    (hΩ₁ : Ω₁ ≠ 0) (hΩ₂ : Ω₂ ≠ 0) (hm : m ≠ 0) :
    Filter.Tendsto
      (fun K : ℕ ↦ cascadedArraySecondMoment K Ω₁ Ω₂ m / ((K : ℝ) ^ 2 * Ω₁ * Ω₂ * m))
      Filter.atTop (nhds 1) := by
  have heq : (fun K : ℕ ↦ (1 : ℝ) + ((1 - m) / m) / (K : ℝ)) =ᶠ[Filter.atTop]
      (fun K : ℕ ↦ cascadedArraySecondMoment K Ω₁ Ω₂ m / ((K : ℝ) ^ 2 * Ω₁ * Ω₂ * m)) := by
    filter_upwards [Filter.eventually_ne_atTop 0] with K hK
    have hK_real : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
    rw [cascadedArraySecondMoment]
    field_simp
    ring
  have hlim : Filter.Tendsto (fun K : ℕ ↦ (1 : ℝ) + ((1 - m) / m) / (K : ℝ))
      Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hlim
  exact hlim.congr' heq

/-! ### Moment-Approximated Analytical SINR (Equations (8)–(9)) -/

/-- Normalized direct-link SNR parameter $\tilde{\gamma}_u = p \tilde{G}_{u,a} /
\sigma^2_{\zeta_a}$. -/
noncomputable def normDirectSNR (p G_ua σSq : ℝ) : ℝ := p * G_ua / σSq

/-- Definitional unfolding of `normDirectSNR`. -/
@[simp]
theorem normDirectSNR_def (p G_ua σSq : ℝ) : normDirectSNR p G_ua σSq = p * G_ua / σSq := by rfl

/-- Nonnegativity of `normDirectSNR` for $p \ge 0$, $\tilde{G}_{u,a} \ge 0$, and
$\sigma^2_{\zeta_a} > 0$. -/
theorem normDirectSNR_nonneg {p G_ua σSq : ℝ} (hp : 0 ≤ p) (hG : 0 ≤ G_ua) (hσ : 0 < σSq) :
    0 ≤ normDirectSNR p G_ua σSq := div_nonneg (mul_nonneg hp hG) (le_of_lt hσ)

/-- Normalized cascaded RIS-link SNR parameter $\hat{\gamma}_u = p \Gamma_u /
\sigma^2_{\zeta_a}$. -/
noncomputable def normCascadedSNR (p Γ_u σSq : ℝ) : ℝ := p * Γ_u / σSq

/-- Definitional unfolding of `normCascadedSNR`. -/
@[simp]
theorem normCascadedSNR_def (p Γ_u σSq : ℝ) : normCascadedSNR p Γ_u σSq = p * Γ_u / σSq := by rfl

/-- Strict positivity of `normCascadedSNR` for $p > 0$, $\Gamma_u > 0$, and
$\sigma^2_{\zeta_a} > 0$. -/
theorem normCascadedSNR_pos {p Γ_u σSq : ℝ} (hp : 0 < p) (hΓ : 0 < Γ_u) (hσ : 0 < σSq) :
    0 < normCascadedSNR p Γ_u σSq := div_pos (mul_pos hp hΓ) hσ

/-- Moment-approximated analytical SINR $\gamma^{(r)}_{u,a}(\boldsymbol{\alpha}_r)$ at UAV $a$ for
user $u \in \mathcal{U}_r$ in the presence of both direct UE-UAV and RIS-assisted links:
$$\gamma^{(r)}_{u,a}(\boldsymbol{\alpha}_r) =
\frac{\tilde{\gamma}_u + (\alpha^a_{u,r})^2 K^2 m \hat{\gamma}_u}
{\sum_{u' \in \mathcal{U}_r, u' \neq u} (\tilde{\gamma}_{u'} +
(\alpha^a_{u',r})^2 K^2 m \hat{\gamma}_{u'}) + 1}.$$ -/
noncomputable def approxSINR {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) (γ_tilde γ_hat : ι → ℝ) (K : ℕ) (m : ℝ) (α : ι → ℝ) (u : ι) : ℝ :=
  (γ_tilde u + (α u) ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u) /
    ((∑ u' ∈ U_r.erase u, (γ_tilde u' + (α u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u')) + 1)

/-- Definitional unfolding of `approxSINR`. -/
theorem approxSINR_def {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) (γ_tilde γ_hat : ι → ℝ) (K : ℕ) (m : ℝ) (α : ι → ℝ) (u : ι) :
    approxSINR U_r γ_tilde γ_hat K m α u =
      (γ_tilde u + (α u) ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u) /
        ((∑ u' ∈ U_r.erase u, (γ_tilde u' + (α u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u')) + 1) := by
  rfl

/-- Moment-approximated analytical SINR $\gamma^{(r)}_{u,a}(\boldsymbol{\alpha}_r)$ when direct
UE-UAV links are obstructed ($\tilde{\gamma} = 0$):
$$\gamma^{(r)}_{u,a}(\boldsymbol{\alpha}_r) =
\frac{(\alpha^a_{u,r})^2 K^2 m \hat{\gamma}_u}
{\sum_{u' \in \mathcal{U}_r, u' \neq u} (\alpha^a_{u',r})^2 K^2 m \hat{\gamma}_{u'} + 1}.$$ -/
noncomputable def approxSINRNoDirect {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) (γ_hat : ι → ℝ) (K : ℕ) (m : ℝ) (α : ι → ℝ) (u : ι) : ℝ :=
  ((α u) ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u) /
    ((∑ u' ∈ U_r.erase u, ((α u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u')) + 1)

/-- Definitional unfolding of `approxSINRNoDirect`. -/
theorem approxSINRNoDirect_def {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) (γ_hat : ι → ℝ) (K : ℕ) (m : ℝ) (α : ι → ℝ) (u : ι) :
    approxSINRNoDirect U_r γ_hat K m α u =
      ((α u) ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u) /
        ((∑ u' ∈ U_r.erase u, ((α u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u')) + 1) := by rfl

/-- When all direct UE-UAV links are blocked ($\tilde{\gamma} \equiv 0$), `approxSINR` specializes
to `approxSINRNoDirect`. -/
@[simp]
theorem approxSINR_zero_direct_eq_approxSINRNoDirect {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) (γ_hat : ι → ℝ) (K : ℕ) (m : ℝ) (α : ι → ℝ) (u : ι) :
    approxSINR U_r (fun _ ↦ 0) γ_hat K m α u = approxSINRNoDirect U_r γ_hat K m α u := by
  simp [approxSINR, approxSINRNoDirect]

/-- Algebraic derivation of `approxSINR` from substituting the expected powers
$\mathrm{E}\{|X_i^{\mathrm{direct}}|^2\} = \tilde{G}_{i,a}$ and
$\mathrm{E}\{|X_i^{\mathrm{aligned}}|^2\} = \Gamma_i (\alpha^a_{i,r})^2 K^2 m$ into the SINR ratio
and dividing numerator and denominator by the noise variance $\sigma^2_{\zeta_a} \neq 0$. -/
theorem approxSINR_from_moment_ratio {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) (p σSq : ℝ) (hσ : σSq ≠ 0)
    (G_ua Γ : ι → ℝ) (K : ℕ) (m : ℝ) (α : ι → ℝ) (u : ι) :
    (p * (G_ua u + Γ u * (α u) ^ 2 * (K : ℝ) ^ 2 * m)) /
      ((∑ u' ∈ U_r.erase u, p * (G_ua u' + Γ u' * (α u') ^ 2 * (K : ℝ) ^ 2 * m)) + σSq) =
    approxSINR U_r (fun i ↦ normDirectSNR p (G_ua i) σSq)
      (fun i ↦ normCascadedSNR p (Γ i) σSq) K m α u := by
  have hterm : ∀ i : ι, normDirectSNR p (G_ua i) σSq +
      (α i) ^ 2 * (K : ℝ) ^ 2 * m * normCascadedSNR p (Γ i) σSq =
      (p * (G_ua i + Γ i * (α i) ^ 2 * (K : ℝ) ^ 2 * m)) / σSq := fun i ↦ by
    simp only [normDirectSNR, normCascadedSNR]; ring
  simp only [approxSINR, hterm, ← Finset.sum_div]
  rw [div_add_one hσ, div_div_div_cancel_right₀ hσ]

/-- Strict positivity of the denominator of `approxSINR` under nonnegative SNR and moment
parameters. -/
theorem approxSINR_denom_pos {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) {γ_tilde γ_hat : ι → ℝ} (K : ℕ) {m : ℝ} (α : ι → ℝ) (u : ι)
    (hγt : ∀ i ∈ U_r.erase u, 0 ≤ γ_tilde i)
    (hγh : ∀ i ∈ U_r.erase u, 0 ≤ γ_hat i) (hm : 0 ≤ m) :
    0 < (∑ u' ∈ U_r.erase u, (γ_tilde u' + (α u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u')) + 1 := by
  have hsum : 0 ≤ ∑ u' ∈ U_r.erase u, (γ_tilde u' + (α u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u') :=
    Finset.sum_nonneg (fun u' hu' ↦ by have := hγt u' hu'; have := hγh u' hu'; positivity)
  linarith

/-- Nonnegativity of `approxSINR` under nonnegative SNR and moment parameters. -/
theorem approxSINR_nonneg {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) {γ_tilde γ_hat : ι → ℝ} (K : ℕ) {m : ℝ} (α : ι → ℝ) (u : ι)
    (hγtu : 0 ≤ γ_tilde u) (hγhu : 0 ≤ γ_hat u)
    (hγt : ∀ i ∈ U_r.erase u, 0 ≤ γ_tilde i)
    (hγh : ∀ i ∈ U_r.erase u, 0 ≤ γ_hat i) (hm : 0 ≤ m) :
    0 ≤ approxSINR U_r γ_tilde γ_hat K m α u := by
  rw [approxSINR]
  exact div_nonneg (by positivity) (le_of_lt (approxSINR_denom_pos U_r K α u hγt hγh hm))

/-- Strict positivity of `approxSINR` when the user receives positive RIS-assisted power
($\alpha_u > 0$, $K > 0$, $m > 0$, $\hat{\gamma}_u > 0$). -/
theorem approxSINR_pos {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) {γ_tilde γ_hat : ι → ℝ} {K : ℕ} {m : ℝ} (α : ι → ℝ) (u : ι)
    (hγtu : 0 ≤ γ_tilde u) (hγhu : 0 < γ_hat u)
    (hγt : ∀ i ∈ U_r.erase u, 0 ≤ γ_tilde i) (hγh : ∀ i ∈ U_r.erase u, 0 ≤ γ_hat i)
    (hK : 0 < K) (hm : 0 < m) (hα : 0 < α u) :
    0 < approxSINR U_r γ_tilde γ_hat K m α u := by
  rw [approxSINR]
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hprod : 0 < (α u) ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u := by positivity
  exact div_pos (by linarith) (approxSINR_denom_pos U_r K α u hγt hγh (le_of_lt hm))

/-- Strict monotonicity of `approxSINR` with respect to user $u$'s own RIS allocation factor
$\alpha_u$ (holding interference allocations fixed). -/
theorem approxSINR_strictMono_alpha_self {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) {γ_tilde γ_hat : ι → ℝ} {K : ℕ} {m : ℝ} (α₁ α₂ : ι → ℝ) (u : ι)
    (hγhu : 0 < γ_hat u) (hγt : ∀ i ∈ U_r.erase u, 0 ≤ γ_tilde i)
    (hγh : ∀ i ∈ U_r.erase u, 0 ≤ γ_hat i) (hK : 0 < K) (hm : 0 < m)
    (hα_nonneg : 0 ≤ α₁ u) (hα_lt : α₁ u < α₂ u)
    (hother : ∀ u' ∈ U_r.erase u, α₁ u' = α₂ u') :
    approxSINR U_r γ_tilde γ_hat K m α₁ u < approxSINR U_r γ_tilde γ_hat K m α₂ u := by
  simp only [approxSINR]
  have hdenom_eq :
      ∑ u' ∈ U_r.erase u, (γ_tilde u' + (α₁ u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u') =
      ∑ u' ∈ U_r.erase u, (γ_tilde u' + (α₂ u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u') :=
    Finset.sum_congr rfl (fun u' hu' ↦ by rw [hother u' hu'])
  rw [hdenom_eq]
  refine div_lt_div_of_pos_right ?_ (approxSINR_denom_pos U_r K α₂ u hγt hγh (le_of_lt hm))
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsq : (α₁ u) ^ 2 < (α₂ u) ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_nonneg hα_nonneg, abs_of_pos (lt_of_le_of_lt hα_nonneg hα_lt)]; exact hα_lt)
  have hmul := mul_lt_mul_of_pos_right hsq (by positivity : 0 < (K : ℝ) ^ 2 * m * γ_hat u)
  linarith

/-- Strict monotonicity of `approxSINRNoDirect` with respect to the number of RIS elements $K$:
increasing $K_1 < K_2$ strictly increases the RIS-only SINR for every user with $\alpha_u > 0$,
regardless of the interference allocations $\alpha_{u'}$. -/
theorem approxSINRNoDirect_strictMono_K {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) {γ_hat : ι → ℝ} {K₁ K₂ : ℕ} {m : ℝ} (α : ι → ℝ) (u : ι)
    (hγhu : 0 < γ_hat u) (hγh : ∀ i ∈ U_r.erase u, 0 ≤ γ_hat i)
    (hm : 0 < m) (hα : 0 < α u) (hK₁ : 0 < K₁) (hK_lt : K₁ < K₂) :
    approxSINRNoDirect U_r γ_hat K₁ m α u < approxSINRNoDirect U_r γ_hat K₂ m α u := by
  simp only [approxSINRNoDirect]
  set B : ℝ := (α u) ^ 2 * m * γ_hat u
  set D : ℝ := ∑ u' ∈ U_r.erase u, (α u') ^ 2 * m * γ_hat u'
  have hB : 0 < B := by positivity
  have hD : 0 ≤ D := Finset.sum_nonneg (fun u' hu' ↦ by have := hγh u' hu'; positivity)
  have hnum (K : ℕ) : (α u) ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u = B * (K : ℝ) ^ 2 := by dsimp [B]; ring
  have hden (K : ℕ) : (∑ u' ∈ U_r.erase u, (α u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u') + 1 =
      D * (K : ℝ) ^ 2 + 1 := by
    dsimp [D]; rw [Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [hnum K₁, hnum K₂, hden K₁, hden K₂]
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr hK₁
  have hK_real_lt : (K₁ : ℝ) < (K₂ : ℝ) := Nat.cast_lt.mpr hK_lt
  have hK_sq_lt : (K₁ : ℝ) ^ 2 < (K₂ : ℝ) ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos hK1_pos, abs_of_pos (lt_trans hK1_pos hK_real_lt)]; exact hK_real_lt)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Strict antitonicity of `approxSINR` with respect to an interfering user's RIS allocation factor
$\alpha_v$ ($v \in \mathcal{U}_r \setminus \{u\}$). -/
theorem approxSINR_strictAnti_interference_alpha {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) {γ_tilde γ_hat : ι → ℝ} {K : ℕ} {m : ℝ} (α₁ α₂ : ι → ℝ) {u v : ι}
    (hv : v ∈ U_r.erase u)
    (hnum_pos : 0 < γ_tilde u + (α₁ u) ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u)
    (hγhv : 0 < γ_hat v) (hγt : ∀ i ∈ U_r.erase u, 0 ≤ γ_tilde i)
    (hγh : ∀ i ∈ U_r.erase u, 0 ≤ γ_hat i) (hK : 0 < K) (hm : 0 < m)
    (hαv_nonneg : 0 ≤ α₁ v) (hαv_lt : α₁ v < α₂ v) (hu_eq : α₁ u = α₂ u)
    (hother : ∀ w ∈ U_r.erase u, w ≠ v → α₁ w = α₂ w) :
    approxSINR U_r γ_tilde γ_hat K m α₂ u < approxSINR U_r γ_tilde γ_hat K m α₁ u := by
  simp only [approxSINR, ← hu_eq]
  refine div_lt_div_of_pos_left hnum_pos (approxSINR_denom_pos U_r K α₁ u hγt hγh (le_of_lt hm)) ?_
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsq : (α₁ v) ^ 2 < (α₂ v) ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_nonneg hαv_nonneg, abs_of_pos (lt_of_le_of_lt hαv_nonneg hαv_lt)]; exact hαv_lt)
  have hmul := mul_lt_mul_of_pos_right hsq (by positivity : 0 < (K : ℝ) ^ 2 * m * γ_hat v)
  have hv_lt : γ_tilde v + (α₁ v) ^ 2 * (K : ℝ) ^ 2 * m * γ_hat v <
      γ_tilde v + (α₂ v) ^ 2 * (K : ℝ) ^ 2 * m * γ_hat v := by linarith
  have hsum_lt : ∑ u' ∈ U_r.erase u, (γ_tilde u' + (α₁ u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u') <
      ∑ u' ∈ U_r.erase u, (γ_tilde u' + (α₂ u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u') := by
    refine Finset.sum_lt_sum (fun w hw ↦ ?_) ⟨v, hv, hv_lt⟩
    by_cases hwv : w = v
    · subst hwv; exact le_of_lt hv_lt
    · rw [hother w hw hwv]
  linarith

/-! ### Imperfect CSI SINR and NOMA vs OMA Cluster Sum-Rate -/

/-- SINR at UAV $a$ for user $u \in \mathcal{U}_r$ under imperfect CSI with estimation error
variances $\sigma^2_{e, ua}$ on the direct link and $\sigma^2_{e, ura}$ on the cascaded RIS link:
$$\gamma^{(r)}_{u,a}(\boldsymbol{\alpha}_r) =
\frac{\tilde{\gamma}_u + (\alpha^a_{u,r})^2 K^2 m \hat{\gamma}_u}
{\sum_{u' \in \mathcal{U}_r, u' \neq u} (\tilde{\gamma}_{u'} +
(\alpha^a_{u',r})^2 K^2 m \hat{\gamma}_{u'}) + 1 +
\sigma^2_{e, ua} \tilde{\gamma}_u + \sigma^2_{e, ura} \hat{\gamma}_u}.$$ -/
noncomputable def imperfectCSISINR {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) (γ_tilde γ_hat : ι → ℝ) (K : ℕ) (m : ℝ)
    (σSq_e_ua σSq_e_ura : ℝ) (α : ι → ℝ) (u : ι) : ℝ :=
  (γ_tilde u + (α u) ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u) /
    ((∑ u' ∈ U_r.erase u, (γ_tilde u' + (α u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u')) + 1 +
      σSq_e_ua * γ_tilde u + σSq_e_ura * γ_hat u)

/-- Definitional unfolding of `imperfectCSISINR`. -/
theorem imperfectCSISINR_def {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) (γ_tilde γ_hat : ι → ℝ) (K : ℕ) (m : ℝ)
    (σSq_e_ua σSq_e_ura : ℝ) (α : ι → ℝ) (u : ι) :
    imperfectCSISINR U_r γ_tilde γ_hat K m σSq_e_ua σSq_e_ura α u =
      (γ_tilde u + (α u) ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u) /
        ((∑ u' ∈ U_r.erase u, (γ_tilde u' + (α u') ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u')) + 1 +
          σSq_e_ua * γ_tilde u + σSq_e_ura * γ_hat u) := by rfl

/-- At zero channel estimation error ($\sigma^2_{e, ua} = \sigma^2_{e, ura} = 0$),
`imperfectCSISINR` coincides with the perfect-CSI `approxSINR`. -/
@[simp]
theorem imperfectCSISINR_zero_err_eq_approxSINR {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) (γ_tilde γ_hat : ι → ℝ) (K : ℕ) (m : ℝ) (α : ι → ℝ) (u : ι) :
    imperfectCSISINR U_r γ_tilde γ_hat K m 0 0 α u = approxSINR U_r γ_tilde γ_hat K m α u := by
  simp [imperfectCSISINR, approxSINR]

/-- Antitonicity of `imperfectCSISINR` with respect to the CSI error variances
$\sigma^2_{e, ua}$ and $\sigma^2_{e, ura}$. -/
theorem imperfectCSISINR_antitone_err {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) {γ_tilde γ_hat : ι → ℝ} (K : ℕ) {m : ℝ}
    {σ₁_ua σ₂_ua σ₁_ura σ₂_ura : ℝ} (α : ι → ℝ) (u : ι)
    (hγtu : 0 ≤ γ_tilde u) (hγhu : 0 ≤ γ_hat u)
    (hγt : ∀ i ∈ U_r.erase u, 0 ≤ γ_tilde i) (hγh : ∀ i ∈ U_r.erase u, 0 ≤ γ_hat i)
    (hm : 0 ≤ m) (hσ1_ua : 0 ≤ σ₁_ua) (hσ_ua_le : σ₁_ua ≤ σ₂_ua)
    (hσ1_ura : 0 ≤ σ₁_ura) (hσ_ura_le : σ₁_ura ≤ σ₂_ura) :
    imperfectCSISINR U_r γ_tilde γ_hat K m σ₂_ua σ₂_ura α u ≤
      imperfectCSISINR U_r γ_tilde γ_hat K m σ₁_ua σ₁_ura α u := by
  simp only [imperfectCSISINR]
  have hnum : 0 ≤ γ_tilde u + (α u) ^ 2 * (K : ℝ) ^ 2 * m * γ_hat u := by positivity
  have hbase := approxSINR_denom_pos U_r K α u hγt hγh hm
  have herr_nonneg : 0 ≤ σ₁_ua * γ_tilde u + σ₁_ura * γ_hat u := by positivity
  have h1 := mul_le_mul_of_nonneg_right hσ_ua_le hγtu
  have h2 := mul_le_mul_of_nonneg_right hσ_ura_le hγhu
  exact div_le_div_of_nonneg_left hnum (by linarith) (by linarith)

/-- Nonnegative CSI estimation errors degrade the SINR relative to perfect CSI:
`imperfectCSISINR ≤ approxSINR`. -/
theorem imperfectCSISINR_le_approxSINR {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) {γ_tilde γ_hat : ι → ℝ} (K : ℕ) {m : ℝ}
    {σSq_e_ua σSq_e_ura : ℝ} (α : ι → ℝ) (u : ι)
    (hγtu : 0 ≤ γ_tilde u) (hγhu : 0 ≤ γ_hat u)
    (hγt : ∀ i ∈ U_r.erase u, 0 ≤ γ_tilde i) (hγh : ∀ i ∈ U_r.erase u, 0 ≤ γ_hat i)
    (hm : 0 ≤ m) (hσ_ua : 0 ≤ σSq_e_ua) (hσ_ura : 0 ≤ σSq_e_ura) :
    imperfectCSISINR U_r γ_tilde γ_hat K m σSq_e_ua σSq_e_ura α u ≤
      approxSINR U_r γ_tilde γ_hat K m α u := by
  rw [← imperfectCSISINR_zero_err_eq_approxSINR]
  exact imperfectCSISINR_antitone_err U_r K α u hγtu hγhu hγt hγh hm le_rfl hσ_ua le_rfl hσ_ura

/-- Achievable rate $B \log_2(1 + \gamma)$ of a NOMA user operating over full channel bandwidth $B$
with SINR $\gamma$. -/
noncomputable def nomaUserRate (B sinr : ℝ) : ℝ := B * Real.logb 2 (1 + sinr)

/-- Definitional unfolding of `nomaUserRate`. -/
@[simp]
theorem nomaUserRate_def (B sinr : ℝ) : nomaUserRate B sinr = B * Real.logb 2 (1 + sinr) := by rfl

/-- Achievable rate $(B / U_r) \log_2(1 + \gamma_{\mathrm{OMA}})$ of an orthogonal multiple access
(OMA) user sharing bandwidth $B$ equally across a cluster of size $U_r$. -/
noncomputable def omaUserRate (B : ℝ) (U_r_card : ℕ) (sinr_oma : ℝ) : ℝ :=
  (B / (U_r_card : ℝ)) * Real.logb 2 (1 + sinr_oma)

/-- Definitional unfolding of `omaUserRate`. -/
@[simp]
theorem omaUserRate_def (B : ℝ) (U_r_card : ℕ) (sinr_oma : ℝ) :
    omaUserRate B U_r_card sinr_oma = (B / (U_r_card : ℝ)) * Real.logb 2 (1 + sinr_oma) := by rfl

/-- Total NOMA cluster sum-rate $\sum_{u \in \mathcal{U}_r} B \log_2(1 + \gamma^{(r)}_{u,a})$ across
cluster $\mathcal{U}_r$. -/
noncomputable def nomaClusterSumRate {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) (B : ℝ) (γ_tilde γ_hat : ι → ℝ) (K : ℕ) (m : ℝ) (α : ι → ℝ) : ℝ :=
  ∑ u ∈ U_r, nomaUserRate B (approxSINR U_r γ_tilde γ_hat K m α u)

/-- Definitional unfolding of `nomaClusterSumRate`. -/
theorem nomaClusterSumRate_def {ι : Type*} [DecidableEq ι]
    (U_r : Finset ι) (B : ℝ) (γ_tilde γ_hat : ι → ℝ) (K : ℕ) (m : ℝ) (α : ι → ℝ) :
    nomaClusterSumRate U_r B γ_tilde γ_hat K m α =
      ∑ u ∈ U_r, nomaUserRate B (approxSINR U_r γ_tilde γ_hat K m α u) := by rfl

/-- Total OMA cluster sum-rate across cluster $\mathcal{U}_r$, where each user is allocated
bandwidth $B / |\mathcal{U}_r|$ and utilizes the full RIS ($\alpha_u = 1$) without intra-cluster
interference during its orthogonal transmission slot. -/
noncomputable def omaClusterSumRate {ι : Type*}
    (U_r : Finset ι) (B : ℝ) (γ_tilde γ_hat : ι → ℝ) (K : ℕ) (m : ℝ) : ℝ :=
  ∑ u ∈ U_r, omaUserRate B U_r.card (γ_tilde u + (K : ℝ) ^ 2 * m * γ_hat u)

/-- Definitional unfolding of `omaClusterSumRate`. -/
theorem omaClusterSumRate_def {ι : Type*}
    (U_r : Finset ι) (B : ℝ) (γ_tilde γ_hat : ι → ℝ) (K : ℕ) (m : ℝ) :
    omaClusterSumRate U_r B γ_tilde γ_hat K m =
      ∑ u ∈ U_r, omaUserRate B U_r.card (γ_tilde u + (K : ℝ) ^ 2 * m * γ_hat u) := by rfl

/-- When the RIS cluster contains a single user $\mathcal{U}_r = \{u\}$ ($U_r = 1$) utilizing the
full RIS ($\alpha_u = 1$), NOMA and OMA achieve identical cluster sum-rate performance. -/
theorem nomaClusterSumRate_singleton_eq_omaClusterSumRate {ι : Type*} [DecidableEq ι]
    (u : ι) (B : ℝ) (γ_tilde γ_hat : ι → ℝ) (K : ℕ) (m : ℝ) (α : ι → ℝ) (hα : α u = 1) :
    nomaClusterSumRate ({u} : Finset ι) B γ_tilde γ_hat K m α =
      omaClusterSumRate ({u} : Finset ι) B γ_tilde γ_hat K m := by
  simp [nomaClusterSumRate, omaClusterSumRate, nomaUserRate, omaUserRate, approxSINR, hα]

end Papers.arxiv_2505_00658
