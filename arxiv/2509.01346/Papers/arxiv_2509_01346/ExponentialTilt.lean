module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ozan Hur, "Robust Stochastic Outperformance
   under Kullback-Leibler Ambiguity", arXiv:2509.01346 (v1, 2025-09-01),
   https://arxiv.org/abs/2509.01346. Original paper copyright (c) 2025 Ozan Hur, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.CDF

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.Tilted

/-!
# Exponential-Tilt Optimality and First-Order Stochastic Dominance

For a benchmark Borel probability measure `P` on `ℝ` with cumulative distribution function
`F = ProbabilityTheory.cdf P`, a threshold `a : ℝ`, and a tilting multiplier `lam > 0`, the
exponentially tilted probability measure `tiltedMeasure P lam a` reweights the lower tail
`(-∞, a]` by `exp (-1 / lam)` relative to `(a, ∞)`, normalized by the partition function
`tiltPartition P lam a = 1 - (1 - exp (-1 / lam)) * F(a)`.

This module develops the exponential-tilt calculus under standard Lean axioms:

1. Exact partition-function bounds, mutual absolute continuity with `P`, the Radon–Nikodym density
   formula, and the closed-form fixed-multiplier dual objective `fixedLambdaObj`.
2. Closed-form expressions for the tilted cumulative distribution value at `a` and the
   Kullback–Leibler divergence `klDiv (tiltedMeasure P lam a) P` via the Gibbs change-of-reference
   identity (`TauCeti.klDiv_tilted_neg_add_ofReal_neg_log`).
3. Continuity, strict decrease, boundary limits, and exact existence-and-uniqueness criteria for
   the multiplier `lam > 0` solving `(klDiv (tiltedMeasure P lam a) P).toReal = ε`, together with
   the canonical selector `optimalMultiplier`.
4. The Lagrangian variational identity and unique optimality of `tiltedMeasure P lam a` for the
   Kullback–Leibler-constrained lower-tail minimization problem, along with the boundary regime
   `ε ≥ -log (1 - F(a))` where the conditional upper-tail measure attains zero lower-tail mass.
5. The piecewise cumulative distribution formula of `tiltedMeasure P lam a`, pointwise cumulative
   distribution dominance `cdf (tiltedMeasure P lam a) x ≤ cdf P x`, first-order stochastic
   dominance `ProbabilityTheory.IsStochasticallyDominated P (tiltedMeasure P lam a)`, and existence
   of a monotone coupling.

## Main declarations

* `Papers.arxiv_2509_01346.tiltPartition`: normalizing constant
  `Z(lam, a) = 1 - (1 - exp (-1 / lam)) * cdf P a`.
* `Papers.arxiv_2509_01346.tiltedMeasure`: exponentially tilted measure
  `P.tilted (fun x ↦ -((Set.Iic a).indicator 1 x) / lam)`.
* `Papers.arxiv_2509_01346.fixedLambdaObj`: fixed-multiplier dual objective
  `cdf P a - cdf (tiltedMeasure P lam a) a`, with closed form `fixedLambdaObj_eq`.
* `Papers.arxiv_2509_01346.cdf_tiltedMeasure_self`,
  `Papers.arxiv_2509_01346.toReal_klDiv_tiltedMeasure`: closed-form tilted CDF at `a` and
  relative entropy `klDiv (tiltedMeasure P lam a) P`.
* `Papers.arxiv_2509_01346.continuousOn_toReal_klDiv_tiltedMeasure`,
  `Papers.arxiv_2509_01346.strictAntiOn_toReal_klDiv_tiltedMeasure`,
  `Papers.arxiv_2509_01346.existsUnique_pos_toReal_klDiv_tiltedMeasure_eq`,
  `Papers.arxiv_2509_01346.optimalMultiplier`: regularity, strict monotonicity, asymptotic
  limits, and unique multiplier inversion on `(0, -log (1 - cdf P a))`.
* `Papers.arxiv_2509_01346.inner_lagrangian_sub_eq`,
  `Papers.arxiv_2509_01346.measureReal_Iic_tiltedMeasure_le`,
  `Papers.arxiv_2509_01346.eq_tiltedMeasure_iff`,
  `Papers.arxiv_2509_01346.existsUnique_inner_minimizer_of_lt_neg_log`: variational optimality
  and uniqueness of the exponential tilt for the inner Kullback–Leibler minimization problem.
* `Papers.arxiv_2509_01346.cdf_tiltedMeasure_of_le`,
  `Papers.arxiv_2509_01346.cdf_tiltedMeasure_of_gt`,
  `Papers.arxiv_2509_01346.cdf_sub_cdf_tiltedMeasure_of_gt`,
  `Papers.arxiv_2509_01346.cdf_tiltedMeasure_le_cdf`,
  `Papers.arxiv_2509_01346.isStochasticallyDominated_tiltedMeasure`,
  `Papers.arxiv_2509_01346.exists_isMonotoneCoupling_tiltedMeasure`: piecewise tilted CDF and
  first-order stochastic dominance over `P`.

## Source correspondence

* `\label{prop:tilt}`, `\label{eq:G-lambda}` in
  `outperformance.tex` (`arXiv:2509.01346v1`):
  `tiltPartition`, `tiltedMeasure`, `rnDeriv_tiltedMeasure`, `cdf_tiltedMeasure_self`,
  `toReal_klDiv_tiltedMeasure`, `continuousOn_toReal_klDiv_tiltedMeasure`,
  `strictAntiOn_toReal_klDiv_tiltedMeasure`, `existsUnique_pos_toReal_klDiv_tiltedMeasure_eq`,
  `existsUnique_pos_toReal_klDiv_tiltedMeasure_eq_iff`, `optimalMultiplier`,
  `inner_lagrangian_sub_eq`, `measureReal_Iic_tiltedMeasure_le`, `eq_tiltedMeasure_iff`,
  `existsUnique_inner_minimizer_of_lt_neg_log`.
* `\label{rem:fixed-lambda}` in `outperformance.tex`
  (`arXiv:2509.01346v1`): `fixedLambdaObj`, `fixedLambdaObj_eq`.
* `\label{prop:FSD_lambda}`, `\label{eq:FSD_Qstar}` in
  `outperformance.tex` (`arXiv:2509.01346v1`):
  `cdf_tiltedMeasure_of_le`, `cdf_tiltedMeasure_of_gt`, `cdf_sub_cdf_tiltedMeasure_of_gt`,
  `cdf_tiltedMeasure_le_cdf`, `isStochasticallyDominated_tiltedMeasure`,
  `exists_isMonotoneCoupling_tiltedMeasure`.

## Formalization Notes

In Proposition 2.2(i) and (iii) of `arXiv:2509.01346v1`, two domain qualifications on the threshold
`a` and radius `ε` are needed for strict monotonicity, multiplier inversion, and exponential-tilt
optimality:

1. Strict decrease of `lam ↦ D_{\mathrm{KL}}(Q_{lam, a} ‖ P)` on `(0, ∞)` requires the interior
   threshold condition `0 < F(a) < 1`; when `F(a) = 0` or `F(a) = 1`, `Q_{lam, a} = P` and the
   relative entropy vanishes identically on `(0, ∞)` (`toReal_klDiv_tiltedMeasure_of_cdf_eq_zero`,
   `toReal_klDiv_tiltedMeasure_of_cdf_eq_one`, `not_strictAntiOn_klDiv_dirac_zero`).
2. When `0 < F(a) < 1`, `lam ↦ D_{\mathrm{KL}}(Q_{lam, a} ‖ P)` maps `(0, ∞)` bijectively onto the
   bounded interval `(0, -log (1 - F(a)))` (`tendsto_toReal_klDiv_tiltedMeasure_atTop`,
   `tendsto_toReal_klDiv_tiltedMeasure_nhdsGT_zero`, `toReal_klDiv_tiltedMeasure_lt_neg_log`).
   Hence existence and uniqueness of `lam(a) > 0` with `D_{\mathrm{KL}}(Q_{lam(a), a} ‖ P) = ε`
   hold if and only if `0 < F(a) < 1` and `0 < ε < -log (1 - F(a))`
   (`existsUnique_pos_toReal_klDiv_tiltedMeasure_eq_iff`), and when `F(a) < 1` with
   `ε ≥ -log (1 - F(a))` the conditional upper-tail measure on `(a, ∞)` is feasible with
   `Q((-∞, a]) = 0`, so no exponential tilt `Q_{lam, a}` (`lam > 0`) minimizes the inner problem
   when `0 < F(a) < 1` (`exists_feasible_measureReal_Iic_eq_zero_of_neg_log_le`,
   `not_inner_minimizer_tiltedMeasure_of_neg_log_le`, `twoPointMeasure_counterexample`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_01346

/-! ### Exponential-Tilt Partition Function and Tilted Measure -/

section TiltDefs

/-- Partition function `Z(lam, a) = 1 - (1 - exp (-1 / lam)) * cdf P a` normalizing the exponential
tilt of `P` by the lower-tail indicator `-1_{(-∞, a]} / lam`. -/
noncomputable def tiltPartition (P : Measure ℝ) (lam a : ℝ) : ℝ :=
  1 - (1 - Real.exp (-1 / lam)) * cdf P a

/-- Definitional unfolding of `tiltPartition`. -/
theorem tiltPartition_def (P : Measure ℝ) (lam a : ℝ) :
    tiltPartition P lam a = 1 - (1 - Real.exp (-1 / lam)) * cdf P a := by rfl

/-- Convex-combination form `1 - cdf P a + exp (-1 / lam) * cdf P a` of `tiltPartition`. -/
theorem tiltPartition_eq_add (P : Measure ℝ) (lam a : ℝ) :
    tiltPartition P lam a = 1 - cdf P a + Real.exp (-1 / lam) * cdf P a := by
  rw [tiltPartition_def]
  ring

/-- When `cdf P a = 0`, the exponential-tilt partition function equals `1`. -/
@[simp, grind =]
theorem tiltPartition_of_cdf_eq_zero {P : Measure ℝ} {lam a : ℝ} (h : cdf P a = 0) :
    tiltPartition P lam a = 1 := by
  simp [tiltPartition_def, h]

/-- When `cdf P a = 1`, the exponential-tilt partition function equals `exp (-1 / lam)`. -/
@[simp, grind =]
theorem tiltPartition_of_cdf_eq_one {P : Measure ℝ} {lam a : ℝ} (h : cdf P a = 1) :
    tiltPartition P lam a = Real.exp (-1 / lam) := by
  rw [tiltPartition_def, h]
  ring

/-- For `lam > 0`, `exp (-1 / lam) ≤ tiltPartition P lam a`. -/
theorem exp_le_tiltPartition {P : Measure ℝ} {lam a : ℝ} (hlam : 0 < lam) :
    Real.exp (-1 / lam) ≤ tiltPartition P lam a := by
  have hexp : Real.exp (-1 / lam) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero hlam)
  have hprod : 0 ≤ (1 - Real.exp (-1 / lam)) * (1 - cdf P a) :=
    mul_nonneg (sub_nonneg.2 hexp.le) (sub_nonneg.2 (cdf_le_one P a))
  have hdiff : tiltPartition P lam a - Real.exp (-1 / lam) =
      (1 - Real.exp (-1 / lam)) * (1 - cdf P a) := by
    rw [tiltPartition_def]
    ring
  linarith

/-- For `lam > 0` and `cdf P a < 1`, `exp (-1 / lam) < tiltPartition P lam a`. -/
theorem exp_lt_tiltPartition {P : Measure ℝ} {lam a : ℝ} (hlam : 0 < lam) (hcdf : cdf P a < 1) :
    Real.exp (-1 / lam) < tiltPartition P lam a := by
  have hexp : Real.exp (-1 / lam) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero hlam)
  have hprod : 0 < (1 - Real.exp (-1 / lam)) * (1 - cdf P a) :=
    mul_pos (sub_pos.2 hexp) (sub_pos.2 hcdf)
  have hdiff : tiltPartition P lam a - Real.exp (-1 / lam) =
      (1 - Real.exp (-1 / lam)) * (1 - cdf P a) := by
    rw [tiltPartition_def]
    ring
  linarith

/-- For `lam > 0`, the partition function `tiltPartition P lam a` is strictly positive. -/
theorem tiltPartition_pos {P : Measure ℝ} {lam a : ℝ} (hlam : 0 < lam) :
    0 < tiltPartition P lam a :=
  (Real.exp_pos _).trans_le (exp_le_tiltPartition hlam)

/-- For `lam > 0`, the partition function satisfies `tiltPartition P lam a ≤ 1`. -/
theorem tiltPartition_le_one {P : Measure ℝ} {lam a : ℝ} (hlam : 0 < lam) :
    tiltPartition P lam a ≤ 1 := by
  have hexp : Real.exp (-1 / lam) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero hlam)
  have hprod : 0 ≤ (1 - Real.exp (-1 / lam)) * cdf P a :=
    mul_nonneg (sub_nonneg.2 hexp.le) (cdf_nonneg P a)
  rw [tiltPartition_def]
  linarith

/-- For `lam > 0` and `0 < cdf P a`, the partition function satisfies
`tiltPartition P lam a < 1`. -/
theorem tiltPartition_lt_one {P : Measure ℝ} {lam a : ℝ} (hlam : 0 < lam) (hcdf : 0 < cdf P a) :
    tiltPartition P lam a < 1 := by
  have hexp : Real.exp (-1 / lam) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero hlam)
  have hprod : 0 < (1 - Real.exp (-1 / lam)) * cdf P a :=
    mul_pos (sub_pos.2 hexp) hcdf
  rw [tiltPartition_def]
  linarith

/-- Exponentially tilted measure `Q_{lam, a}` obtained by tilting `P` with potential
`x ↦ -1_{(-∞, a]}(x) / lam`. -/
noncomputable def tiltedMeasure (P : Measure ℝ) (lam a : ℝ) : Measure ℝ :=
  P.tilted (fun x : ℝ ↦ -((Set.Iic a).indicator (1 : ℝ → ℝ) x) / lam)

/-- Definitional unfolding of `tiltedMeasure`. -/
theorem tiltedMeasure_def (P : Measure ℝ) (lam a : ℝ) :
    tiltedMeasure P lam a =
      P.tilted (fun x : ℝ ↦ -((Set.Iic a).indicator (1 : ℝ → ℝ) x) / lam) := by
  rfl

private lemma exp_neg_indicator_div_eq (lam a x : ℝ) :
    Real.exp (-((Set.Iic a).indicator (1 : ℝ → ℝ) x) / lam) =
      1 - (1 - Real.exp (-1 / lam)) * (Set.Iic a).indicator (1 : ℝ → ℝ) x := by
  by_cases hx : x ∈ Set.Iic a <;> simp [hx]

private lemma integrable_exp_neg_indicator_div (P : Measure ℝ) [IsFiniteMeasure P] (lam a : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-((Set.Iic a).indicator (1 : ℝ → ℝ) x) / lam)) P := by
  simp_rw [exp_neg_indicator_div_eq]
  exact (integrable_const 1).sub
    (((integrable_const (1 : ℝ)).indicator measurableSet_Iic).const_mul _)

/-- Under a probability measure `P`, the expectation of `exp (-1_{(-∞, a]}(x) / lam)` equals
`tiltPartition P lam a`. -/
theorem integral_exp_neg_indicator_div (P : Measure ℝ) [IsProbabilityMeasure P] (lam a : ℝ) :
    ∫ x, Real.exp (-((Set.Iic a).indicator (1 : ℝ → ℝ) x) / lam) ∂P = tiltPartition P lam a := by
  have hint : Integrable ((Set.Iic a).indicator (1 : ℝ → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  simp_rw [exp_neg_indicator_div_eq]
  rw [integral_sub (integrable_const 1) (hint.const_mul _),
    integral_const, integral_const_mul, integral_indicator_one measurableSet_Iic,
    probReal_univ, smul_eq_mul, mul_one, ← cdf_eq_real P a, tiltPartition_def]

/-- For every Borel probability measure `P` on `ℝ` and parameters `lam, a : ℝ`, the exponentially
tilted measure `tiltedMeasure P lam a` is a probability measure. -/
instance instIsProbabilityMeasureTiltedMeasure (P : Measure ℝ) [IsProbabilityMeasure P]
    (lam a : ℝ) : IsProbabilityMeasure (tiltedMeasure P lam a) :=
  isProbabilityMeasure_tilted (integrable_exp_neg_indicator_div P lam a)

/-- Explicit probability-measure theorem for `tiltedMeasure P lam a`. -/
theorem isProbabilityMeasure_tiltedMeasure (P : Measure ℝ) [IsProbabilityMeasure P] (lam a : ℝ) :
    IsProbabilityMeasure (tiltedMeasure P lam a) :=
  inferInstance

/-- `tiltedMeasure P lam a` is absolutely continuous with respect to `P`. -/
theorem tiltedMeasure_absolutelyContinuous (P : Measure ℝ) (lam a : ℝ) :
    tiltedMeasure P lam a ≪ P :=
  tilted_absolutelyContinuous P _

/-- Every finite measure `P` is absolutely continuous with respect to `tiltedMeasure P lam a`. -/
theorem absolutelyContinuous_tiltedMeasure (P : Measure ℝ) [IsFiniteMeasure P] (lam a : ℝ) :
    P ≪ tiltedMeasure P lam a :=
  absolutelyContinuous_tilted (integrable_exp_neg_indicator_div P lam a)

/-- Extended-nonnegative-real Radon–Nikodym derivative of `tiltedMeasure P lam a` with respect to a
probability measure `P`. -/
theorem rnDeriv_tiltedMeasure_eq_ofReal (P : Measure ℝ) [IsProbabilityMeasure P] (lam a : ℝ) :
    (tiltedMeasure P lam a).rnDeriv P =ᵐ[P] fun x : ℝ ↦
      ENNReal.ofReal (Real.exp (-((Set.Iic a).indicator (1 : ℝ → ℝ) x) / lam) /
        tiltPartition P lam a) := by
  have hf : AEMeasurable (fun x : ℝ ↦ -((Set.Iic a).indicator (1 : ℝ → ℝ) x) / lam) P :=
    (((measurable_const.indicator measurableSet_Iic).neg).div_const lam).aemeasurable
  filter_upwards [rnDeriv_tilted_left_self hf] with x hx
  rw [tiltedMeasure_def, hx, integral_exp_neg_indicator_div P lam a]

/-- Real-valued Radon–Nikodym density formula `(dQ_{lam, a} / dP)(x) =
exp (-1_{(-∞, a]}(x) / lam) / tiltPartition P lam a` for `lam > 0`. -/
theorem rnDeriv_tiltedMeasure (P : Measure ℝ) [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam)
    (a : ℝ) :
    ∀ᵐ x ∂P, ((tiltedMeasure P lam a).rnDeriv P x).toReal =
      Real.exp (-((Set.Iic a).indicator (1 : ℝ → ℝ) x) / lam) / tiltPartition P lam a := by
  filter_upwards [rnDeriv_tiltedMeasure_eq_ofReal P lam a] with x hx
  rw [hx, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (tiltPartition_pos hlam).le)]

/-- Fixed-multiplier dual objective `φ_lam(a) = cdf P a - cdf (tiltedMeasure P lam a) a`. -/
noncomputable def fixedLambdaObj (P : Measure ℝ) (lam a : ℝ) : ℝ :=
  cdf P a - cdf (tiltedMeasure P lam a) a

/-- Definitional unfolding of `fixedLambdaObj`. -/
theorem fixedLambdaObj_def (P : Measure ℝ) (lam a : ℝ) :
    fixedLambdaObj P lam a = cdf P a - cdf (tiltedMeasure P lam a) a := by rfl

end TiltDefs

/-! ### Closed-Form Tilted CDF at Threshold and Relative Entropy -/

section ClosedForms

private lemma tiltedMeasure_real_apply (P : Measure ℝ) [IsProbabilityMeasure P] {lam : ℝ}
    (hlam : 0 < lam) (a : ℝ) (s : Set ℝ) :
    (tiltedMeasure P lam a).real s =
      (P.real s - (1 - Real.exp (-1 / lam)) * P.real (Set.Iic a ∩ s)) /
        tiltPartition P lam a := by
  have hac : tiltedMeasure P lam a ≪ P := tiltedMeasure_absolutelyContinuous P lam a
  have hcongr : ∀ᵐ x ∂P.restrict s,
      ((tiltedMeasure P lam a).rnDeriv P x).toReal =
        (1 - (1 - Real.exp (-1 / lam)) * (Set.Iic a).indicator (1 : ℝ → ℝ) x) /
          tiltPartition P lam a := by
    filter_upwards [ae_restrict_of_ae (rnDeriv_tiltedMeasure P hlam a)] with x hx
    rw [hx, exp_neg_indicator_div_eq]
  have hint : Integrable ((Set.Iic a).indicator (1 : ℝ → ℝ)) (P.restrict s) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  rw [← Measure.setIntegral_toReal_rnDeriv hac s, integral_congr_ae hcongr, integral_div,
    integral_sub (integrable_const 1) (hint.const_mul _),
    integral_const, integral_const_mul, integral_indicator_one measurableSet_Iic,
    measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
    measureReal_restrict_apply measurableSet_Iic, smul_eq_mul, mul_one]

/-- Real measure assigned by `tiltedMeasure P lam a` to `(-∞, a]` for `lam > 0`. -/
theorem tiltedMeasure_real_Iic_self (P : Measure ℝ) [IsProbabilityMeasure P] {lam : ℝ}
    (hlam : 0 < lam) (a : ℝ) :
    (tiltedMeasure P lam a).real (Set.Iic a) =
      Real.exp (-1 / lam) * cdf P a / tiltPartition P lam a := by
  rw [tiltedMeasure_real_apply P hlam a (Set.Iic a), Set.inter_self, ← cdf_eq_real P a]
  ring

/-- Closed-form tilted cumulative distribution value at the threshold `a` for `lam > 0`:
`cdf (tiltedMeasure P lam a) a = exp (-1 / lam) * cdf P a / tiltPartition P lam a`. -/
theorem cdf_tiltedMeasure_self (P : Measure ℝ) [IsProbabilityMeasure P] {lam : ℝ}
    (hlam : 0 < lam) (a : ℝ) :
    cdf (tiltedMeasure P lam a) a =
      Real.exp (-1 / lam) * cdf P a / tiltPartition P lam a := by
  rw [cdf_eq_real (tiltedMeasure P lam a) a, tiltedMeasure_real_Iic_self P hlam a]

/-- Closed-form rational expression for the fixed-multiplier dual objective `fixedLambdaObj` when
`lam > 0`. -/
theorem fixedLambdaObj_eq (P : Measure ℝ) [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam)
    (a : ℝ) :
    fixedLambdaObj P lam a =
      cdf P a * ((1 - cdf P a) * (1 - Real.exp (-1 / lam))) /
        (1 - cdf P a + Real.exp (-1 / lam) * cdf P a) := by
  have hZ : 1 - cdf P a + Real.exp (-1 / lam) * cdf P a ≠ 0 := by
    rw [← tiltPartition_eq_add P lam a]
    exact (tiltPartition_pos hlam).ne'
  rw [fixedLambdaObj_def, cdf_tiltedMeasure_self P hlam a, tiltPartition_eq_add,
    eq_div_iff hZ, sub_mul, div_mul_cancel₀ _ hZ]
  ring

private lemma klDiv_tiltedMeasure_add_eq {P μ : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    klDiv μ (tiltedMeasure P lam a) + ENNReal.ofReal (-Real.log (tiltPartition P lam a)) =
      ENNReal.ofReal ((1 / lam) * μ.real (Set.Iic a)) + klDiv μ P := by
  let f : ℝ → ℝ := fun x ↦ ((Set.Iic a).indicator (1 : ℝ → ℝ) x) / lam
  have hf_meas : AEMeasurable f P :=
    ((measurable_const.indicator measurableSet_Iic).div_const lam).aemeasurable
  have hf_nonneg_all : ∀ x : ℝ, 0 ≤ f x := fun x ↦
    div_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x) hlam.le
  have hf_int_μ : Integrable f μ :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).div_const lam
  have h_tilt_eq : P.tilted (fun x ↦ -f x) = tiltedMeasure P lam a := by
    rw [tiltedMeasure_def]
    congr 1 with x
    exact (neg_div lam ((Set.Iic a).indicator (1 : ℝ → ℝ) x)).symm
  have h_part_eq : ∫ x, Real.exp (-f x) ∂P = tiltPartition P lam a := by
    simp_rw [f, ← neg_div]
    exact integral_exp_neg_indicator_div P lam a
  have h_lint : ∫⁻ x, ENNReal.ofReal (f x) ∂μ =
      ENNReal.ofReal ((1 / lam) * μ.real (Set.Iic a)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int_μ (ae_of_all μ hf_nonneg_all)]
    congr 1
    simp only [f, integral_div, integral_indicator_one measurableSet_Iic]
    ring
  have h_gibbs := TauCeti.klDiv_tilted_neg_add_ofReal_neg_log (μ := μ) (ν := P)
    hf_meas (ae_of_all P hf_nonneg_all)
  rwa [h_tilt_eq, h_part_eq, h_lint] at h_gibbs

/-- For `lam > 0`, the Kullback–Leibler divergence `klDiv (tiltedMeasure P lam a) P` is finite. -/
theorem klDiv_tiltedMeasure_ne_top (P : Measure ℝ) [IsProbabilityMeasure P] {lam : ℝ}
    (hlam : 0 < lam) (a : ℝ) :
    klDiv (tiltedMeasure P lam a) P ≠ ⊤ := by
  have h := klDiv_tiltedMeasure_add_eq (P := P) (μ := tiltedMeasure P lam a) hlam a
  rw [klDiv_self, zero_add] at h
  intro htop
  rw [htop, add_top] at h
  exact ENNReal.ofReal_ne_top h

/-- Real-valued closed-form formula for the Kullback–Leibler divergence of `tiltedMeasure P lam a`
relative to `P` when `lam > 0`:
`(klDiv (tiltedMeasure P lam a) P).toReal = -log (tiltPartition P lam a) -
(1 / lam) * cdf (tiltedMeasure P lam a) a`. -/
theorem toReal_klDiv_tiltedMeasure (P : Measure ℝ) [IsProbabilityMeasure P] {lam : ℝ}
    (hlam : 0 < lam) (a : ℝ) :
    (klDiv (tiltedMeasure P lam a) P).toReal =
      -Real.log (tiltPartition P lam a) - (1 / lam) * cdf (tiltedMeasure P lam a) a := by
  have h := klDiv_tiltedMeasure_add_eq (P := P) (μ := tiltedMeasure P lam a) hlam a
  rw [klDiv_self, zero_add, ← cdf_eq_real (tiltedMeasure P lam a) a] at h
  have hlog_nonneg : 0 ≤ -Real.log (tiltPartition P lam a) :=
    neg_nonneg.2 (Real.log_nonpos (tiltPartition_pos hlam).le (tiltPartition_le_one hlam))
  have hterm_nonneg : 0 ≤ (1 / lam) * cdf (tiltedMeasure P lam a) a :=
    mul_nonneg (one_div_nonneg.2 hlam.le) (cdf_nonneg _ a)
  have htoReal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal hlog_nonneg,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (klDiv_tiltedMeasure_ne_top P hlam a),
    ENNReal.toReal_ofReal hterm_nonneg] at htoReal
  linarith

/-- Extended-nonnegative-real closed-form formula for `klDiv (tiltedMeasure P lam a) P` when
`lam > 0`. -/
theorem klDiv_tiltedMeasure_eq_ofReal (P : Measure ℝ) [IsProbabilityMeasure P] {lam : ℝ}
    (hlam : 0 < lam) (a : ℝ) :
    klDiv (tiltedMeasure P lam a) P =
      ENNReal.ofReal (-Real.log (tiltPartition P lam a) -
        (1 / lam) * cdf (tiltedMeasure P lam a) a) := by
  rw [← toReal_klDiv_tiltedMeasure P hlam a,
    ENNReal.ofReal_toReal (klDiv_tiltedMeasure_ne_top P hlam a)]

end ClosedForms

/-! ### Continuity, Strict Monotonicity, Limits, and Multiplier Inversion -/

section MonotonicityAndLimits

private noncomputable def tiltPartAux (p t : ℝ) : ℝ :=
  1 - p + p * Real.exp (-t)

private noncomputable def tiltKLProfile (p t : ℝ) : ℝ :=
  -Real.log (tiltPartAux p t) - t * p * Real.exp (-t) / tiltPartAux p t

private lemma tiltPartAux_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    0 < tiltPartAux p t := by
  have hm : 0 < min 1 (Real.exp (-t)) := lt_min zero_lt_one (Real.exp_pos _)
  have h1 : (1 - p) * min 1 (Real.exp (-t)) ≤ 1 - p := by
    simpa using mul_le_mul_of_nonneg_left (min_le_left 1 (Real.exp (-t))) (sub_nonneg.2 hp1)
  have h2 : p * min 1 (Real.exp (-t)) ≤ p * Real.exp (-t) :=
    mul_le_mul_of_nonneg_left (min_le_right 1 (Real.exp (-t))) hp0
  have hsum : min 1 (Real.exp (-t)) ≤ tiltPartAux p t := by
    unfold tiltPartAux
    linarith
  exact hm.trans_le hsum

private lemma tiltKLProfile_zero (p : ℝ) : tiltKLProfile p 0 = 0 := by
  have hZ : tiltPartAux p 0 = 1 := by
    unfold tiltPartAux
    simp
  simp [tiltKLProfile, hZ]

private lemma toReal_klDiv_eq_tiltKLProfile (P : Measure ℝ) [IsProbabilityMeasure P] {lam : ℝ}
    (hlam : 0 < lam) (a : ℝ) :
    (klDiv (tiltedMeasure P lam a) P).toReal = tiltKLProfile (cdf P a) (1 / lam) := by
  have hpart : tiltPartition P lam a = tiltPartAux (cdf P a) (1 / lam) := by
    rw [tiltPartition_eq_add, tiltPartAux, neg_div']
    ring
  rw [toReal_klDiv_tiltedMeasure P hlam a, cdf_tiltedMeasure_self P hlam a, hpart,
    tiltKLProfile, neg_div']
  ring

private lemma continuous_tiltPartAux (p : ℝ) : Continuous (tiltPartAux p) := by
  unfold tiltPartAux
  fun_prop

private lemma continuous_tiltKLProfile {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Continuous (tiltKLProfile p) := by
  have hZ_ne : ∀ t : ℝ, tiltPartAux p t ≠ 0 := fun t ↦ (tiltPartAux_pos hp0 hp1 t).ne'
  have hZ_cont : Continuous (tiltPartAux p) := continuous_tiltPartAux p
  have hlog : Continuous (fun t : ℝ ↦ -Real.log (tiltPartAux p t)) :=
    (hZ_cont.log hZ_ne).neg
  have hnum : Continuous (fun t : ℝ ↦ t * p * Real.exp (-t)) := by fun_prop
  exact hlog.sub (hnum.div hZ_cont hZ_ne)

private lemma hasDerivAt_tiltKLProfile {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    HasDerivAt (tiltKLProfile p)
      (t * p * (1 - p) * Real.exp (-t) / (tiltPartAux p t) ^ 2) t := by
  have hZ_pos : 0 < tiltPartAux p t := tiltPartAux_pos hp0 hp1 t
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_id t).neg.exp
  have hZ : HasDerivAt (tiltPartAux p) (-p * Real.exp (-t)) t := by
    unfold tiltPartAux
    convert ((hasDerivAt_const t (1 - p)).add (hexp.const_mul p)) using 1
    ring
  have hlog : HasDerivAt (fun s : ℝ ↦ -Real.log (tiltPartAux p s))
      (p * Real.exp (-t) / tiltPartAux p t) t := by
    convert (hZ.log hZ_pos.ne').neg using 1
    ring
  have hnum : HasDerivAt (fun s : ℝ ↦ s * p * Real.exp (-s))
      ((1 * p) * Real.exp (-t) + (t * p) * (Real.exp (-t) * (-1))) t :=
    ((hasDerivAt_id t).mul_const p).mul hexp
  have hquot := hnum.div hZ hZ_pos.ne'
  unfold tiltKLProfile
  convert hlog.sub hquot using 1
  have hZ_ne : tiltPartAux p t ≠ 0 := hZ_pos.ne'
  field_simp [hZ_ne]
  unfold tiltPartAux
  ring

private lemma strictMonoOn_tiltKLProfile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMonoOn (tiltKLProfile p) (Set.Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (continuous_tiltKLProfile hp0.le hp1.le).continuousOn
    (fun t _ ↦ (hasDerivAt_tiltKLProfile hp0.le hp1.le t).hasDerivWithinAt) ?_
  intro t ht
  rw [interior_Ici] at ht
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hZ : 0 < tiltPartAux p t := tiltPartAux_pos hp0.le hp1.le t
  have ht_pos : 0 < t := ht
  positivity

/-- For any probability measure `P` and threshold `a : ℝ`, the map
`lam ↦ (klDiv (tiltedMeasure P lam a) P).toReal` is continuous on `(0, ∞)`. -/
theorem continuousOn_toReal_klDiv_tiltedMeasure (P : Measure ℝ) [IsProbabilityMeasure P] (a : ℝ) :
    ContinuousOn (fun lam : ℝ ↦ (klDiv (tiltedMeasure P lam a) P).toReal) (Set.Ioi 0) := by
  have hdiv : ContinuousOn (fun lam : ℝ ↦ 1 / lam) (Set.Ioi 0) :=
    continuousOn_const.div continuousOn_id (fun _ hx ↦ ne_of_gt hx)
  have hcomp : ContinuousOn (fun lam : ℝ ↦ tiltKLProfile (cdf P a) (1 / lam)) (Set.Ioi 0) :=
    (continuous_tiltKLProfile (cdf_nonneg P a) (cdf_le_one P a)).comp_continuousOn hdiv
  exact hcomp.congr (fun lam hlam ↦ toReal_klDiv_eq_tiltKLProfile P hlam a)

/-- When `cdf P a = 0` and `lam > 0`, `(klDiv (tiltedMeasure P lam a) P).toReal = 0`. -/
theorem toReal_klDiv_tiltedMeasure_of_cdf_eq_zero {P : Measure ℝ} [IsProbabilityMeasure P]
    {lam a : ℝ} (hlam : 0 < lam) (hcdf : cdf P a = 0) :
    (klDiv (tiltedMeasure P lam a) P).toReal = 0 := by
  rw [toReal_klDiv_tiltedMeasure P hlam a, cdf_tiltedMeasure_self P hlam a,
    tiltPartition_of_cdf_eq_zero hcdf, hcdf]
  simp

/-- When `cdf P a = 1` and `lam > 0`, `(klDiv (tiltedMeasure P lam a) P).toReal = 0`. -/
theorem toReal_klDiv_tiltedMeasure_of_cdf_eq_one {P : Measure ℝ} [IsProbabilityMeasure P]
    {lam a : ℝ} (hlam : 0 < lam) (hcdf : cdf P a = 1) :
    (klDiv (tiltedMeasure P lam a) P).toReal = 0 := by
  have hexp_ne : Real.exp (-1 / lam) ≠ 0 := (Real.exp_pos _).ne'
  rw [toReal_klDiv_tiltedMeasure P hlam a, cdf_tiltedMeasure_self P hlam a,
    tiltPartition_of_cdf_eq_one hcdf, hcdf, mul_one, div_self hexp_ne, Real.log_exp]
  ring

/-- When `0 < cdf P a < 1`, the map `lam ↦ (klDiv (tiltedMeasure P lam a) P).toReal` is strictly
decreasing on `(0, ∞)`. -/
theorem strictAntiOn_toReal_klDiv_tiltedMeasure {P : Measure ℝ} [IsProbabilityMeasure P] {a : ℝ}
    (hcdf0 : 0 < cdf P a) (hcdf1 : cdf P a < 1) :
    StrictAntiOn (fun lam : ℝ ↦ (klDiv (tiltedMeasure P lam a) P).toReal) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [toReal_klDiv_eq_tiltKLProfile P hx a, toReal_klDiv_eq_tiltKLProfile P hy a]
  exact strictMonoOn_tiltKLProfile hcdf0 hcdf1
    (one_div_nonneg.2 hy.le) (one_div_nonneg.2 hx.le) (one_div_lt_one_div_of_lt hx hxy)

/-- When `0 < cdf P a < 1` and `lam > 0`, `(klDiv (tiltedMeasure P lam a) P).toReal` is strictly
positive. -/
theorem toReal_klDiv_tiltedMeasure_pos {P : Measure ℝ} [IsProbabilityMeasure P] {lam a : ℝ}
    (hcdf0 : 0 < cdf P a) (hcdf1 : cdf P a < 1) (hlam : 0 < lam) :
    0 < (klDiv (tiltedMeasure P lam a) P).toReal := by
  rw [toReal_klDiv_eq_tiltKLProfile P hlam a, ← tiltKLProfile_zero (cdf P a)]
  exact strictMonoOn_tiltKLProfile hcdf0 hcdf1 (Set.mem_Ici.2 le_rfl)
    (one_div_nonneg.2 hlam.le) (one_div_pos.2 hlam)

/-- As `lam → ∞`, `(klDiv (tiltedMeasure P lam a) P).toReal` converges to `0`. -/
theorem tendsto_toReal_klDiv_tiltedMeasure_atTop (P : Measure ℝ) [IsProbabilityMeasure P]
    (a : ℝ) :
    Tendsto (fun lam : ℝ ↦ (klDiv (tiltedMeasure P lam a) P).toReal) atTop (𝓝 0) := by
  have hinv : Tendsto (fun lam : ℝ ↦ 1 / lam) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hprof : Tendsto (fun lam : ℝ ↦ tiltKLProfile (cdf P a) (1 / lam)) atTop (𝓝 0) := by
    rw [← tiltKLProfile_zero (cdf P a)]
    exact ((continuous_tiltKLProfile (cdf_nonneg P a) (cdf_le_one P a)).tendsto 0).comp hinv
  refine hprof.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact (toReal_klDiv_eq_tiltKLProfile P hlam a).symm

/-- When `cdf P a < 1`, `(klDiv (tiltedMeasure P lam a) P).toReal` converges to
`-log (1 - cdf P a)` as `lam → 0⁺`. -/
theorem tendsto_toReal_klDiv_tiltedMeasure_nhdsGT_zero {P : Measure ℝ} [IsProbabilityMeasure P]
    {a : ℝ} (hcdf1 : cdf P a < 1) :
    Tendsto (fun lam : ℝ ↦ (klDiv (tiltedMeasure P lam a) P).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Real.log (1 - cdf P a))) := by
  set p := cdf P a
  have h1p : 1 - p ≠ 0 := (sub_pos.2 hcdf1).ne'
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hZ : Tendsto (tiltPartAux p) atTop (𝓝 (1 - p)) := by
    unfold tiltPartAux
    simpa using tendsto_const_nhds.add (hexp0.const_mul p)
  have hlog : Tendsto (fun t : ℝ ↦ -Real.log (tiltPartAux p t)) atTop (𝓝 (-Real.log (1 - p))) :=
    ((Real.continuousAt_log h1p).tendsto.comp hZ).neg
  have htexp : Tendsto (fun t : ℝ ↦ t * p * Real.exp (-t)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul p
    simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using h1
  have hquot : Tendsto (fun t : ℝ ↦ t * p * Real.exp (-t) / tiltPartAux p t) atTop (𝓝 0) := by
    have hdiv := htexp.div hZ h1p
    rw [zero_div] at hdiv
    exact hdiv
  have hprof_top : Tendsto (tiltKLProfile p) atTop (𝓝 (-Real.log (1 - p))) := by
    unfold tiltKLProfile
    have hsub := hlog.sub hquot
    rw [sub_zero] at hsub
    exact hsub
  have hinv : Tendsto (fun lam : ℝ ↦ 1 / lam) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  refine (hprof_top.comp hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (toReal_klDiv_eq_tiltKLProfile P hlam a).symm

/-- When `0 < cdf P a < 1` and `lam > 0`, `(klDiv (tiltedMeasure P lam a) P).toReal` is strictly
bounded above by `-log (1 - cdf P a)`. -/
theorem toReal_klDiv_tiltedMeasure_lt_neg_log {P : Measure ℝ} [IsProbabilityMeasure P]
    {lam a : ℝ} (hcdf0 : 0 < cdf P a) (hcdf1 : cdf P a < 1) (hlam : 0 < lam) :
    (klDiv (tiltedMeasure P lam a) P).toReal < -Real.log (1 - cdf P a) := by
  have hanti := strictAntiOn_toReal_klDiv_tiltedMeasure hcdf0 hcdf1
  have hlt : (klDiv (tiltedMeasure P lam a) P).toReal <
      (klDiv (tiltedMeasure P (lam / 2) a) P).toReal :=
    hanti (half_pos hlam) hlam (half_lt_self hlam)
  have hle : (klDiv (tiltedMeasure P (lam / 2) a) P).toReal ≤ -Real.log (1 - cdf P a) := by
    refine ge_of_tendsto (tendsto_toReal_klDiv_tiltedMeasure_nhdsGT_zero hcdf1) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_lt_nhds (half_pos hlam)] with μ hμ_lt hμ_pos
    exact (hanti hμ_pos (half_pos hlam) hμ_lt).le
  exact hlt.trans_le hle

/-- When `0 < cdf P a < 1` and `0 < ε < -log (1 - cdf P a)`, there exists a unique multiplier
`lam > 0` such that `(klDiv (tiltedMeasure P lam a) P).toReal = ε`. -/
theorem existsUnique_pos_toReal_klDiv_tiltedMeasure_eq {P : Measure ℝ} [IsProbabilityMeasure P]
    {ε a : ℝ} (hcdf0 : 0 < cdf P a) (hcdf1 : cdf P a < 1) (hε0 : 0 < ε)
    (hε1 : ε < -Real.log (1 - cdf P a)) :
    ∃! lam : ℝ, 0 < lam ∧ (klDiv (tiltedMeasure P lam a) P).toReal = ε := by
  have h_iv := isPreconnected_Ioi.intermediate_value_Ioo
    (l₁ := atTop) (l₂ := 𝓝[>] (0 : ℝ))
    (Filter.le_principal_iff.2 (eventually_gt_atTop 0))
    (Filter.le_principal_iff.2 self_mem_nhdsWithin)
    (continuousOn_toReal_klDiv_tiltedMeasure P a)
    (tendsto_toReal_klDiv_tiltedMeasure_atTop P a)
    (tendsto_toReal_klDiv_tiltedMeasure_nhdsGT_zero hcdf1)
  obtain ⟨lam, hlam_pos, hlam_eq⟩ := h_iv ⟨hε0, hε1⟩
  refine ⟨lam, ⟨hlam_pos, hlam_eq⟩, fun μ ⟨hμ_pos, hμ_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_toReal_klDiv_tiltedMeasure hcdf0 hcdf1).injOn hμ_pos hlam_pos
    (hμ_eq.trans hlam_eq.symm)

/-- Necessary and sufficient conditions on `cdf P a` and `ε` for existence and uniqueness of a
multiplier `lam > 0` solving `(klDiv (tiltedMeasure P lam a) P).toReal = ε`. -/
theorem existsUnique_pos_toReal_klDiv_tiltedMeasure_eq_iff {P : Measure ℝ}
    [IsProbabilityMeasure P] {ε a : ℝ} :
    (∃! lam : ℝ, 0 < lam ∧ (klDiv (tiltedMeasure P lam a) P).toReal = ε) ↔
      0 < cdf P a ∧ cdf P a < 1 ∧ 0 < ε ∧ ε < -Real.log (1 - cdf P a) := by
  refine ⟨fun ⟨lam, ⟨hlam, hkl⟩, hunique⟩ ↦ ?_,
    fun ⟨hcdf0, hcdf1, hε0, hε1⟩ ↦
      existsUnique_pos_toReal_klDiv_tiltedMeasure_eq hcdf0 hcdf1 hε0 hε1⟩
  have hcdf0 : 0 < cdf P a := by
    by_contra hle
    push Not at hle
    have h0 : cdf P a = 0 := le_antisymm hle (cdf_nonneg P a)
    have h1 := toReal_klDiv_tiltedMeasure_of_cdf_eq_zero hlam h0
    have h2 := toReal_klDiv_tiltedMeasure_of_cdf_eq_zero (by linarith : 0 < lam + 1) h0
    have heq : lam + 1 = lam := hunique (lam + 1) ⟨by linarith, (h2.trans h1.symm).trans hkl⟩
    linarith
  have hcdf1 : cdf P a < 1 := by
    by_contra hge
    push Not at hge
    have h1 : cdf P a = 1 := le_antisymm (cdf_le_one P a) hge
    have ha1 := toReal_klDiv_tiltedMeasure_of_cdf_eq_one hlam h1
    have ha2 := toReal_klDiv_tiltedMeasure_of_cdf_eq_one (by linarith : 0 < lam + 1) h1
    have heq : lam + 1 = lam := hunique (lam + 1) ⟨by linarith, (ha2.trans ha1.symm).trans hkl⟩
    linarith
  rw [← hkl]
  exact ⟨hcdf0, hcdf1, toReal_klDiv_tiltedMeasure_pos hcdf0 hcdf1 hlam,
    toReal_klDiv_tiltedMeasure_lt_neg_log hcdf0 hcdf1 hlam⟩

/-- When `0 < cdf P a < 1` and `ε ≥ -log (1 - cdf P a)`, no `lam > 0` satisfies
`(klDiv (tiltedMeasure P lam a) P).toReal = ε`. -/
theorem not_exists_pos_toReal_klDiv_tiltedMeasure_eq_of_ge_neg_log {P : Measure ℝ}
    [IsProbabilityMeasure P] {ε a : ℝ} (hcdf0 : 0 < cdf P a) (hcdf1 : cdf P a < 1)
    (hε : -Real.log (1 - cdf P a) ≤ ε) :
    ¬ ∃ lam : ℝ, 0 < lam ∧ (klDiv (tiltedMeasure P lam a) P).toReal = ε := by
  rintro ⟨lam, hlam, hkl⟩
  rw [← hkl] at hε
  exact (toReal_klDiv_tiltedMeasure_lt_neg_log hcdf0 hcdf1 hlam).not_ge hε

/-- Canonical Lagrange multiplier `lam(a) > 0` solving
`(klDiv (tiltedMeasure P lam a) P).toReal = ε` when a unique positive solution exists, and `0`
otherwise. -/
noncomputable def optimalMultiplier (P : Measure ℝ) (ε a : ℝ) : ℝ := by
  classical
  exact if h : ∃! lam : ℝ, 0 < lam ∧ (klDiv (tiltedMeasure P lam a) P).toReal = ε
    then h.exists.choose else 0

/-- Under `0 < cdf P a < 1` and `0 < ε < -log (1 - cdf P a)`, `optimalMultiplier P ε a > 0`. -/
theorem optimalMultiplier_pos {P : Measure ℝ} [IsProbabilityMeasure P] {ε a : ℝ}
    (hcdf0 : 0 < cdf P a) (hcdf1 : cdf P a < 1) (hε0 : 0 < ε)
    (hε1 : ε < -Real.log (1 - cdf P a)) :
    0 < optimalMultiplier P ε a := by
  classical
  have hex : ∃! lam : ℝ, 0 < lam ∧ (klDiv (tiltedMeasure P lam a) P).toReal = ε :=
    existsUnique_pos_toReal_klDiv_tiltedMeasure_eq hcdf0 hcdf1 hε0 hε1
  unfold optimalMultiplier
  rw [dite_eq_left hex]
  exact hex.exists.choose_spec.1

/-- Under `0 < cdf P a < 1` and `0 < ε < -log (1 - cdf P a)`, `optimalMultiplier P ε a` achieves
`(klDiv (tiltedMeasure P (optimalMultiplier P ε a) a) P).toReal = ε`. -/
theorem toReal_klDiv_tiltedMeasure_optimalMultiplier {P : Measure ℝ} [IsProbabilityMeasure P]
    {ε a : ℝ} (hcdf0 : 0 < cdf P a) (hcdf1 : cdf P a < 1) (hε0 : 0 < ε)
    (hε1 : ε < -Real.log (1 - cdf P a)) :
    (klDiv (tiltedMeasure P (optimalMultiplier P ε a) a) P).toReal = ε := by
  classical
  have hex : ∃! lam : ℝ, 0 < lam ∧ (klDiv (tiltedMeasure P lam a) P).toReal = ε :=
    existsUnique_pos_toReal_klDiv_tiltedMeasure_eq hcdf0 hcdf1 hε0 hε1
  unfold optimalMultiplier
  rw [dite_eq_left hex]
  exact hex.exists.choose_spec.2

/-- Extended-nonnegative-real relative entropy identity
`klDiv (tiltedMeasure P (optimalMultiplier P ε a) a) P = ENNReal.ofReal ε` for
`0 < cdf P a < 1` and `0 < ε < -log (1 - cdf P a)`. -/
theorem klDiv_tiltedMeasure_optimalMultiplier {P : Measure ℝ} [IsProbabilityMeasure P]
    {ε a : ℝ} (hcdf0 : 0 < cdf P a) (hcdf1 : cdf P a < 1) (hε0 : 0 < ε)
    (hε1 : ε < -Real.log (1 - cdf P a)) :
    klDiv (tiltedMeasure P (optimalMultiplier P ε a) a) P = ENNReal.ofReal ε := by
  have hlam : 0 < optimalMultiplier P ε a := optimalMultiplier_pos hcdf0 hcdf1 hε0 hε1
  rw [← ENNReal.ofReal_toReal (klDiv_tiltedMeasure_ne_top P hlam a),
    toReal_klDiv_tiltedMeasure_optimalMultiplier hcdf0 hcdf1 hε0 hε1]

/-- Any positive multiplier `lam > 0` satisfying `(klDiv (tiltedMeasure P lam a) P).toReal = ε`
under `0 < cdf P a < 1` and `0 < ε < -log (1 - cdf P a)` equals `optimalMultiplier P ε a`. -/
theorem optimalMultiplier_unique {P : Measure ℝ} [IsProbabilityMeasure P] {ε a lam : ℝ}
    (hcdf0 : 0 < cdf P a) (hcdf1 : cdf P a < 1) (hε0 : 0 < ε)
    (hε1 : ε < -Real.log (1 - cdf P a)) (hlam : 0 < lam)
    (hkl : (klDiv (tiltedMeasure P lam a) P).toReal = ε) :
    lam = optimalMultiplier P ε a :=
  (existsUnique_pos_toReal_klDiv_tiltedMeasure_eq hcdf0 hcdf1 hε0 hε1).unique ⟨hlam, hkl⟩
    ⟨optimalMultiplier_pos hcdf0 hcdf1 hε0 hε1,
      toReal_klDiv_tiltedMeasure_optimalMultiplier hcdf0 hcdf1 hε0 hε1⟩

end MonotonicityAndLimits

/-! ### Variational Identity and Unique Inner-Problem Optimality -/

section InnerOptimality

private lemma klDiv_tiltedMeasure_right_ne_top {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv Q P ≠ ⊤) {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    klDiv Q (tiltedMeasure P lam a) ≠ ⊤ := by
  have h := klDiv_tiltedMeasure_add_eq (P := P) (μ := Q) hlam a
  have hrhs : ENNReal.ofReal ((1 / lam) * Q.real (Set.Iic a)) + klDiv Q P ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hkl⟩
  rw [← h] at hrhs
  exact (ENNReal.add_ne_top.1 hrhs).1

/-- Exact Lagrangian variational identity comparing any probability measure `Q` with finite
`klDiv Q P` against `tiltedMeasure P lam a` (`lam > 0`):
`(1 / lam) * (Q.real (Iic a) - (tiltedMeasure P lam a).real (Iic a)) =
(klDiv Q (tiltedMeasure P lam a)).toReal +
((klDiv (tiltedMeasure P lam a) P).toReal - (klDiv Q P).toReal)`. -/
theorem inner_lagrangian_sub_eq {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hkl : klDiv Q P ≠ ⊤) {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    (1 / lam) * (Q.real (Set.Iic a) - (tiltedMeasure P lam a).real (Set.Iic a)) =
      (klDiv Q (tiltedMeasure P lam a)).toReal +
        ((klDiv (tiltedMeasure P lam a) P).toReal - (klDiv Q P).toReal) := by
  have h := klDiv_tiltedMeasure_add_eq (P := P) (μ := Q) hlam a
  have hkl_tilt : klDiv Q (tiltedMeasure P lam a) ≠ ⊤ :=
    klDiv_tiltedMeasure_right_ne_top hkl hlam a
  have hlog_nonneg : 0 ≤ -Real.log (tiltPartition P lam a) :=
    neg_nonneg.2 (Real.log_nonpos (tiltPartition_pos hlam).le (tiltPartition_le_one hlam))
  have hQ_nonneg : 0 ≤ (1 / lam) * Q.real (Set.Iic a) :=
    mul_nonneg (one_div_nonneg.2 hlam.le) measureReal_nonneg
  have htoReal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hkl_tilt ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hlog_nonneg,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hkl, ENNReal.toReal_ofReal hQ_nonneg] at htoReal
  have htilt := toReal_klDiv_tiltedMeasure P hlam a
  rw [cdf_eq_real (tiltedMeasure P lam a) a] at htilt
  linarith

/-- Fixed-multiplier optimality: for `lam > 0` and any probability measure `Q` satisfying
`klDiv Q P ≤ klDiv (tiltedMeasure P lam a) P`, `(tiltedMeasure P lam a).real (Set.Iic a) ≤
Q.real (Set.Iic a)`. -/
theorem measureReal_Iic_tiltedMeasure_le {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {lam a : ℝ} (hlam : 0 < lam)
    (hkl : klDiv Q P ≤ klDiv (tiltedMeasure P lam a) P) :
    (tiltedMeasure P lam a).real (Set.Iic a) ≤ Q.real (Set.Iic a) := by
  have htop : klDiv (tiltedMeasure P lam a) P ≠ ⊤ := klDiv_tiltedMeasure_ne_top P hlam a
  have hQ_ne : klDiv Q P ≠ ⊤ := ne_top_of_le_ne_top htop hkl
  have hkl_le : (klDiv Q P).toReal ≤ (klDiv (tiltedMeasure P lam a) P).toReal :=
    ENNReal.toReal_mono htop hkl
  have hlag := inner_lagrangian_sub_eq hQ_ne hlam a
  have hrhs : 0 ≤ (klDiv Q (tiltedMeasure P lam a)).toReal +
      ((klDiv (tiltedMeasure P lam a) P).toReal - (klDiv Q P).toReal) :=
    add_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hkl_le)
  rw [← hlag] at hrhs
  have hsub : 0 ≤ Q.real (Set.Iic a) - (tiltedMeasure P lam a).real (Set.Iic a) :=
    nonneg_of_mul_nonneg_right hrhs (one_div_pos.2 hlam)
  linarith

/-- Fixed-multiplier uniqueness characterization: among probability measures `Q` with
`klDiv Q P ≤ klDiv (tiltedMeasure P lam a) P` (`lam > 0`), equality
`Q.real (Set.Iic a) = (tiltedMeasure P lam a).real (Set.Iic a)` holds if and only if
`Q = tiltedMeasure P lam a`. -/
theorem eq_tiltedMeasure_iff {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {lam a : ℝ} (hlam : 0 < lam) (hkl : klDiv Q P ≤ klDiv (tiltedMeasure P lam a) P) :
    Q.real (Set.Iic a) = (tiltedMeasure P lam a).real (Set.Iic a) ↔
      Q = tiltedMeasure P lam a := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have htop : klDiv (tiltedMeasure P lam a) P ≠ ⊤ := klDiv_tiltedMeasure_ne_top P hlam a
  have hQ_ne : klDiv Q P ≠ ⊤ := ne_top_of_le_ne_top htop hkl
  have hkl_le : (klDiv Q P).toReal ≤ (klDiv (tiltedMeasure P lam a) P).toReal :=
    ENNReal.toReal_mono htop hkl
  have hlag := inner_lagrangian_sub_eq hQ_ne hlam a
  rw [heq, sub_self, mul_zero] at hlag
  have hdiff_nonneg : 0 ≤ (klDiv (tiltedMeasure P lam a) P).toReal - (klDiv Q P).toReal :=
    sub_nonneg.2 hkl_le
  have hkl_zero_real : (klDiv Q (tiltedMeasure P lam a)).toReal = 0 :=
    le_antisymm (by linarith) ENNReal.toReal_nonneg
  have hkl_tilt_ne : klDiv Q (tiltedMeasure P lam a) ≠ ⊤ :=
    klDiv_tiltedMeasure_right_ne_top hQ_ne hlam a
  have hkl_zero : klDiv Q (tiltedMeasure P lam a) = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 hkl_zero_real with h0 | ht
    · exact h0
    · exact absurd ht hkl_tilt_ne
  exact klDiv_eq_zero_iff.1 hkl_zero

/-- Under `0 < cdf P a < 1` and `0 < ε < -log (1 - cdf P a)`, the tilted measure at
`optimalMultiplier P ε a` minimizes `Q.real (Set.Iic a)` over all probability measures `Q` with
`klDiv Q P ≤ ENNReal.ofReal ε`. -/
theorem measureReal_Iic_tiltedMeasure_optimalMultiplier_le {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε a : ℝ}
    (hcdf0 : 0 < cdf P a) (hcdf1 : cdf P a < 1) (hε0 : 0 < ε)
    (hε1 : ε < -Real.log (1 - cdf P a)) (hkl : klDiv Q P ≤ ENNReal.ofReal ε) :
    (tiltedMeasure P (optimalMultiplier P ε a) a).real (Set.Iic a) ≤ Q.real (Set.Iic a) := by
  rw [← klDiv_tiltedMeasure_optimalMultiplier hcdf0 hcdf1 hε0 hε1] at hkl
  exact measureReal_Iic_tiltedMeasure_le (optimalMultiplier_pos hcdf0 hcdf1 hε0 hε1) hkl

/-- Cumulative-distribution form of inner optimality at `optimalMultiplier P ε a` for
`0 < cdf P a < 1` and `0 < ε < -log (1 - cdf P a)`. -/
theorem cdf_tiltedMeasure_optimalMultiplier_le {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ε a : ℝ}
    (hcdf0 : 0 < cdf P a) (hcdf1 : cdf P a < 1) (hε0 : 0 < ε)
    (hε1 : ε < -Real.log (1 - cdf P a)) (hkl : klDiv Q P ≤ ENNReal.ofReal ε) :
    cdf (tiltedMeasure P (optimalMultiplier P ε a) a) a ≤ cdf Q a := by
  rw [cdf_eq_real, cdf_eq_real]
  exact measureReal_Iic_tiltedMeasure_optimalMultiplier_le hcdf0 hcdf1 hε0 hε1 hkl

/-- Existence and uniqueness of the optimal probability measure solving the inner
Kullback–Leibler-constrained lower-tail minimization problem when `0 < cdf P a < 1` and
`0 < ε < -log (1 - cdf P a)`: the unique minimizer is
`tiltedMeasure P (optimalMultiplier P ε a) a`. -/
theorem existsUnique_inner_minimizer_of_lt_neg_log {P : Measure ℝ} [IsProbabilityMeasure P]
    {ε a : ℝ} (hcdf0 : 0 < cdf P a) (hcdf1 : cdf P a < 1) (hε0 : 0 < ε)
    (hε1 : ε < -Real.log (1 - cdf P a)) :
    ∃! Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q ≪ P ∧ klDiv Q P ≤ ENNReal.ofReal ε ∧
      ∀ R : Measure ℝ, IsProbabilityMeasure R → R ≪ P → klDiv R P ≤ ENNReal.ofReal ε →
        Q.real (Set.Iic a) ≤ R.real (Set.Iic a) := by
  let lam := optimalMultiplier P ε a
  have hlam : 0 < lam := optimalMultiplier_pos hcdf0 hcdf1 hε0 hε1
  have hkl_eq : klDiv (tiltedMeasure P lam a) P = ENNReal.ofReal ε :=
    klDiv_tiltedMeasure_optimalMultiplier hcdf0 hcdf1 hε0 hε1
  refine ⟨tiltedMeasure P lam a,
    ⟨inferInstance, tiltedMeasure_absolutelyContinuous P lam a, hkl_eq.le, ?_⟩, ?_⟩
  · intro R hR_prob _ hR_kl
    have : IsProbabilityMeasure R := hR_prob
    exact measureReal_Iic_tiltedMeasure_optimalMultiplier_le hcdf0 hcdf1 hε0 hε1 hR_kl
  · rintro Q ⟨hQ_prob, _, hQ_kl, hQ_min⟩
    have : IsProbabilityMeasure Q := hQ_prob
    have hle1 : Q.real (Set.Iic a) ≤ (tiltedMeasure P lam a).real (Set.Iic a) :=
      hQ_min (tiltedMeasure P lam a) inferInstance
        (tiltedMeasure_absolutelyContinuous P lam a) hkl_eq.le
    have hle2 : (tiltedMeasure P lam a).real (Set.Iic a) ≤ Q.real (Set.Iic a) :=
      measureReal_Iic_tiltedMeasure_optimalMultiplier_le hcdf0 hcdf1 hε0 hε1 hQ_kl
    exact (eq_tiltedMeasure_iff hlam (hkl_eq.symm ▸ hQ_kl)).1 (le_antisymm hle1 hle2)

end InnerOptimality

/-! ### Boundary Regime and Concrete Source-Errata Witnesses -/

section BoundaryAndErrataWitnesses

/-- When `cdf P a < 1` and `-log (1 - cdf P a) ≤ ε`, the conditional upper-tail probability measure
`(P (Set.Ioi a))⁻¹ • P.restrict (Set.Ioi a)` is feasible (`Q ≪ P` and
`klDiv Q P ≤ ENNReal.ofReal ε`) and attains `Q.real (Set.Iic a) = 0`. -/
theorem exists_feasible_measureReal_Iic_eq_zero_of_neg_log_le {P : Measure ℝ}
    [IsProbabilityMeasure P] {ε a : ℝ} (hcdf1 : cdf P a < 1)
    (hε : -Real.log (1 - cdf P a) ≤ ε) :
    ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q ≪ P ∧ klDiv Q P ≤ ENNReal.ofReal ε ∧
      Q.real (Set.Iic a) = 0 := by
  have hprob_compl : P.real (Set.Ioi a) = 1 - cdf P a := by
    have hunion : P.real (Set.Iic a ∪ Set.Ioi a) = P.real (Set.Iic a) + P.real (Set.Ioi a) :=
      measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    rw [Set.Iic_union_Ioi, probReal_univ, ← cdf_eq_real P a] at hunion
    linarith
  have hpos_real : 0 < P.real (Set.Ioi a) := by
    rw [hprob_compl]
    exact sub_pos.2 hcdf1
  have hP_ne_zero : P (Set.Ioi a) ≠ 0 := by
    intro h0
    simp [measureReal_def, h0] at hpos_real
  have hP_ne_top : P (Set.Ioi a) ≠ ⊤ := measure_ne_top P (Set.Ioi a)
  let c : ℝ≥0∞ := (P (Set.Ioi a))⁻¹
  have hc_ne_zero : c ≠ 0 := ENNReal.inv_ne_zero.2 hP_ne_top
  have hc_ne_top : c ≠ ⊤ := ENNReal.inv_ne_top.2 hP_ne_zero
  let μ := P.restrict (Set.Ioi a)
  let Q : Measure ℝ := c • μ
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    simp [Q, μ, c, ENNReal.inv_mul_cancel hP_ne_zero hP_ne_top]
  have hμP : μ ≪ P := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hQP : Q ≪ P := hμP.smul_left c
  have hllr_μ : llr μ P =ᵐ[μ] 0 := by
    filter_upwards [ae_restrict_of_ae
      (Measure.rnDeriv_restrict_self P (s := Set.Ioi a) measurableSet_Ioi),
      ae_restrict_mem measurableSet_Ioi] with x hx hmem
    change Real.log (((P.restrict (Set.Ioi a)).rnDeriv P x).toReal) = 0
    rw [hx, Set.indicator_of_mem hmem]
    simp
  have hllr_Q : llr Q P =ᵐ[Q] fun _ ↦ -Real.log (1 - cdf P a) := by
    have hsmul : llr Q P =ᵐ[μ] fun x ↦ llr μ P x + Real.log c.toReal :=
      llr_smul_left hμP c hc_ne_zero hc_ne_top
    have hae : ∀ᵐ x ∂μ, llr Q P x = -Real.log (1 - cdf P a) := by
      filter_upwards [hsmul, hllr_μ] with x hx1 hx0
      rw [hx1, hx0, Pi.zero_apply, zero_add]
      simp [c, ENNReal.toReal_inv, ← measureReal_def, hprob_compl, Real.log_inv]
    exact (Measure.AbsolutelyContinuous.rfl.smul_left c).ae_le hae
  have hint_Q : Integrable (llr Q P) Q :=
    (integrable_congr hllr_Q).2 (integrable_const (-Real.log (1 - cdf P a)))
  have hkl_Q : klDiv Q P = ENNReal.ofReal (-Real.log (1 - cdf P a)) := by
    rw [klDiv_of_ac_of_integrable hQP hint_Q, integral_congr_ae hllr_Q, integral_const,
      probReal_univ, probReal_univ, smul_eq_mul, one_mul, add_sub_cancel_right]
  have hIic_zero : Q.real (Set.Iic a) = 0 := by
    have hdisj : Set.Iic a ∩ Set.Ioi a = ∅ := Set.Iic_inter_Ioi.trans (Set.Ioc_self a)
    simp [Q, μ, measureReal_def, Measure.restrict_apply measurableSet_Iic, hdisj]
  exact ⟨Q, hQ_prob, hQP, hkl_Q.trans_le (ENNReal.ofReal_le_ofReal hε), hIic_zero⟩

/-- When `0 < cdf P a < 1` and `-log (1 - cdf P a) ≤ ε`, no exponential tilt `tiltedMeasure P lam a`
with `lam > 0` minimizes the inner problem over `{Q ≪ P : klDiv Q P ≤ ENNReal.ofReal ε}`. -/
theorem not_inner_minimizer_tiltedMeasure_of_neg_log_le {P : Measure ℝ} [IsProbabilityMeasure P]
    {ε a lam : ℝ} (hcdf0 : 0 < cdf P a) (hcdf1 : cdf P a < 1)
    (hε : -Real.log (1 - cdf P a) ≤ ε) (hlam : 0 < lam) :
    ¬ (∀ R : Measure ℝ, IsProbabilityMeasure R → R ≪ P → klDiv R P ≤ ENNReal.ofReal ε →
        (tiltedMeasure P lam a).real (Set.Iic a) ≤ R.real (Set.Iic a)) := by
  obtain ⟨Q, hQ_prob, hQP, hQ_kl, hQ0⟩ :=
    exists_feasible_measureReal_Iic_eq_zero_of_neg_log_le hcdf1 hε
  intro hmin
  have hle := hmin Q hQ_prob hQP hQ_kl
  rw [hQ0, tiltedMeasure_real_Iic_self P hlam a] at hle
  have hpos : 0 < Real.exp (-1 / lam) * cdf P a / tiltPartition P lam a :=
    div_pos (mul_pos (Real.exp_pos _) hcdf0) (tiltPartition_pos hlam)
  exact hpos.not_ge hle

/-- At `P = Measure.dirac 0` and `a = 0` (`cdf P 0 = 1`), the relative entropy
`lam ↦ (klDiv (tiltedMeasure P lam 0) P).toReal` is not strictly decreasing on `(0, ∞)`. -/
theorem not_strictAntiOn_klDiv_dirac_zero :
    ¬ StrictAntiOn
      (fun lam : ℝ ↦ (klDiv (tiltedMeasure (Measure.dirac 0) lam 0) (Measure.dirac 0)).toReal)
      (Set.Ioi 0) := by
  intro hanti
  have hcdf1 : cdf (Measure.dirac (0 : ℝ)) 0 = 1 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' 0 measurableSet_Iic]
    simp
  have hlt := hanti zero_lt_one zero_lt_two one_lt_two
  dsimp only at hlt
  rw [toReal_klDiv_tiltedMeasure_of_cdf_eq_one zero_lt_one hcdf1,
    toReal_klDiv_tiltedMeasure_of_cdf_eq_one zero_lt_two hcdf1] at hlt
  exact lt_irrefl 0 hlt

/-- Symmetric two-point benchmark probability measure `(1/2) δ_0 + (1/2) δ_1` on `ℝ`. -/
noncomputable def twoPointMeasure : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

/-- `twoPointMeasure` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureTwoPointMeasure : IsProbabilityMeasure twoPointMeasure := by
  constructor
  simp [twoPointMeasure, ENNReal.inv_two_add_inv_two]

/-- Concrete interior-threshold witness (`P = twoPointMeasure`, `a = 0`, `cdf P 0 = 1 / 2`,
`ε = log 2 > 0`): `0 < cdf P 0 < 1` and `0 < ε`, yet no `lam > 0` satisfies
`(klDiv (tiltedMeasure P lam 0) P).toReal = ε`, and no `tiltedMeasure P lam 0` (`lam > 0`)
minimizes the inner problem. -/
theorem twoPointMeasure_counterexample :
    0 < cdf twoPointMeasure 0 ∧ cdf twoPointMeasure 0 < 1 ∧ 0 < Real.log 2 ∧
      (¬ ∃ lam : ℝ, 0 < lam ∧
        (klDiv (tiltedMeasure twoPointMeasure lam 0) twoPointMeasure).toReal = Real.log 2) ∧
      (∀ lam : ℝ, 0 < lam →
        ¬ ∀ R : Measure ℝ, IsProbabilityMeasure R → R ≪ twoPointMeasure →
            klDiv R twoPointMeasure ≤ ENNReal.ofReal (Real.log 2) →
            (tiltedMeasure twoPointMeasure lam 0).real (Set.Iic 0) ≤ R.real (Set.Iic 0)) := by
  have hcdf : cdf twoPointMeasure 0 = 2⁻¹ := by
    rw [cdf_eq_real, measureReal_def]
    simp [twoPointMeasure, Measure.dirac_apply' _ measurableSet_Iic]
  have hcdf0 : 0 < cdf twoPointMeasure 0 := by rw [hcdf]; norm_num
  have hcdf1 : cdf twoPointMeasure 0 < 1 := by rw [hcdf]; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcrit : -Real.log (1 - cdf twoPointMeasure 0) ≤ Real.log 2 := by
    rw [hcdf, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
  exact ⟨hcdf0, hcdf1, hlog2,
    not_exists_pos_toReal_klDiv_tiltedMeasure_eq_of_ge_neg_log hcdf0 hcdf1 hcrit,
    fun lam hlam ↦ not_inner_minimizer_tiltedMeasure_of_neg_log_le hcdf0 hcdf1 hcrit hlam⟩

end BoundaryAndErrataWitnesses

/-! ### Piecewise Tilted CDF and First-Order Stochastic Dominance -/

section StochasticDominance

/-- Lower-branch cumulative distribution formula for `tiltedMeasure P lam a` when `lam > 0` and
`x ≤ a`: `cdf (tiltedMeasure P lam a) x = exp (-1 / lam) / tiltPartition P lam a * cdf P x`. -/
theorem cdf_tiltedMeasure_of_le (P : Measure ℝ) [IsProbabilityMeasure P] {lam a x : ℝ}
    (hlam : 0 < lam) (hxa : x ≤ a) :
    cdf (tiltedMeasure P lam a) x =
      Real.exp (-1 / lam) / tiltPartition P lam a * cdf P x := by
  rw [cdf_eq_real (tiltedMeasure P lam a) x, tiltedMeasure_real_apply P hlam a (Set.Iic x),
    Set.inter_eq_right.2 (Set.Iic_subset_Iic.2 hxa), ← cdf_eq_real P x]
  ring

/-- Upper-branch cumulative distribution formula for `tiltedMeasure P lam a` when `lam > 0` and
`a < x`: `cdf (tiltedMeasure P lam a) x = exp (-1 / lam) / tiltPartition P lam a * cdf P a +
1 / tiltPartition P lam a * (cdf P x - cdf P a)`. -/
theorem cdf_tiltedMeasure_of_gt (P : Measure ℝ) [IsProbabilityMeasure P] {lam a x : ℝ}
    (hlam : 0 < lam) (hax : a < x) :
    cdf (tiltedMeasure P lam a) x =
      Real.exp (-1 / lam) / tiltPartition P lam a * cdf P a +
        1 / tiltPartition P lam a * (cdf P x - cdf P a) := by
  rw [cdf_eq_real (tiltedMeasure P lam a) x, tiltedMeasure_real_apply P hlam a (Set.Iic x),
    Set.inter_eq_left.2 (Set.Iic_subset_Iic.2 hax.le), ← cdf_eq_real P x, ← cdf_eq_real P a]
  ring

/-- Exact upper-branch cumulative distribution gap for `lam > 0` and `a < x`:
`cdf P x - cdf (tiltedMeasure P lam a) x =
(1 - exp (-1 / lam)) / tiltPartition P lam a * cdf P a * (1 - cdf P x)`. -/
theorem cdf_sub_cdf_tiltedMeasure_of_gt (P : Measure ℝ) [IsProbabilityMeasure P] {lam a x : ℝ}
    (hlam : 0 < lam) (hax : a < x) :
    cdf P x - cdf (tiltedMeasure P lam a) x =
      (1 - Real.exp (-1 / lam)) / tiltPartition P lam a * cdf P a * (1 - cdf P x) := by
  have hZ : tiltPartition P lam a ≠ 0 := (tiltPartition_pos hlam).ne'
  apply mul_right_cancel₀ hZ
  have h1 : (cdf P x - cdf (tiltedMeasure P lam a) x) * tiltPartition P lam a =
      cdf P x * tiltPartition P lam a -
        (Real.exp (-1 / lam) * cdf P a + (cdf P x - cdf P a)) := by
    rw [cdf_tiltedMeasure_of_gt P hlam hax, sub_mul, add_mul,
      mul_right_comm (Real.exp (-1 / lam) / tiltPartition P lam a), div_mul_cancel₀ _ hZ,
      mul_right_comm (1 / tiltPartition P lam a), one_div_mul_cancel hZ, one_mul]
  have h2 : (1 - Real.exp (-1 / lam)) / tiltPartition P lam a * cdf P a * (1 - cdf P x) *
      tiltPartition P lam a =
      (1 - Real.exp (-1 / lam)) * cdf P a * (1 - cdf P x) := by
    rw [mul_right_comm _ (1 - cdf P x), mul_right_comm _ (cdf P a), div_mul_cancel₀ _ hZ]
  rw [h1, h2, tiltPartition_def]
  ring

/-- Pointwise cumulative distribution dominance for `lam > 0`: for every threshold `a : ℝ` and
state `x : ℝ`, `cdf (tiltedMeasure P lam a) x ≤ cdf P x`. -/
theorem cdf_tiltedMeasure_le_cdf (P : Measure ℝ) [IsProbabilityMeasure P] {lam : ℝ}
    (hlam : 0 < lam) (a x : ℝ) :
    cdf (tiltedMeasure P lam a) x ≤ cdf P x := by
  rcases le_or_gt x a with hxa | hax
  · rw [cdf_tiltedMeasure_of_le P hlam hxa]
    have hratio : Real.exp (-1 / lam) / tiltPartition P lam a ≤ 1 :=
      (div_le_one (tiltPartition_pos hlam)).2 (exp_le_tiltPartition hlam)
    exact mul_le_of_le_one_left (cdf_nonneg P x) hratio
  · suffices 0 ≤ cdf P x - cdf (tiltedMeasure P lam a) x by linarith
    rw [cdf_sub_cdf_tiltedMeasure_of_gt P hlam hax]
    have hexp : 0 ≤ 1 - Real.exp (-1 / lam) :=
      sub_nonneg.2 (Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero hlam)).le
    have hZ : 0 < tiltPartition P lam a := tiltPartition_pos hlam
    have hFa : 0 ≤ cdf P a := cdf_nonneg P a
    have hFx : 0 ≤ 1 - cdf P x := sub_nonneg.2 (cdf_le_one P x)
    positivity

/-- First-order stochastic dominance of `tiltedMeasure P lam a` over the benchmark law `P` for
every `lam > 0` and `a : ℝ`. -/
theorem isStochasticallyDominated_tiltedMeasure (P : Measure ℝ) [IsProbabilityMeasure P]
    {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    IsStochasticallyDominated P (tiltedMeasure P lam a) :=
  (isStochasticallyDominated_iff_cdf_le P (tiltedMeasure P lam a)).2
    (cdf_tiltedMeasure_le_cdf P hlam a)

/-- Existence of a monotone coupling concentrating almost everywhere on `{(x, y) : ℝ × ℝ | x ≤ y}`
with marginals `P` and `tiltedMeasure P lam a` (`lam > 0`). -/
theorem exists_isMonotoneCoupling_tiltedMeasure (P : Measure ℝ) [IsProbabilityMeasure P]
    {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    ∃ π : Measure (ℝ × ℝ), IsMonotoneCoupling π P (tiltedMeasure P lam a) :=
  (exists_isMonotoneCoupling_iff_isStochasticallyDominated_real P (tiltedMeasure P lam a)).2
    (isStochasticallyDominated_tiltedMeasure P hlam a)

end StochasticDominance

end Papers.arxiv_2509_01346
