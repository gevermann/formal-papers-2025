module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Ian Välimaa, "Sub-Poisson
   distributions: Concentration inequalities, optimal variance proxies, and closure properties",
   arXiv:2508.12103 (Revision 1), https://arxiv.org/abs/2508.12103, DOI:
   https://doi.org/10.1007/s13171-026-00444-x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import Papers.arxiv_2508_12103.Defs
public import Papers.arxiv_2508_12103.VarianceProxy

import TauCeti.MeasureTheory.Measure.Tail

/-!
# Sub-Poisson Distributions: Bennett and Bernstein Concentration Inequalities

This module formalizes Section 3 of the source paper, deriving Bennett-type and Bernstein-type
concentration inequalities for upper, lower, and two-sided sub-Poisson random variables without
boundedness assumptions, together with the degenerate zero-variance case.

## Main declarations

- `Papers.arxiv_2508_12103.exp_neg_mul_bennettRate_eq`: closed-form identity
  `exp (-v * bennettRate (t / v)) = exp (-v) * (exp 1 * v / (v + t)) ^ (v + t)` for `0 < v` and
  `0 ≤ t`.
- `Papers.arxiv_2508_12103.exp_neg_bennett_le_bernstein`,
  `Papers.arxiv_2508_12103.exp_neg_bernstein_le_exp_min`: deterministic chain comparing the
  Bennett tail bound, Bernstein's quadratic-linear bound, and the mixed Gaussian–exponential
  min-rate bound.
- `Papers.arxiv_2508_12103.HasUpperSubPoissonMGF.measureReal_sub_mean_ge_le_bennettRate`,
  `Papers.arxiv_2508_12103.HasUpperSubPoissonMGF.measureReal_sub_mean_ge_le_bennett`,
  `Papers.arxiv_2508_12103.HasUpperSubPoissonMGF.measureReal_sub_mean_ge_le_bernstein`,
  `Papers.arxiv_2508_12103.HasUpperSubPoissonMGF.measureReal_sub_mean_ge_le_exp_min`: one-sided
  upper-tail Bennett and Bernstein inequalities for `HasUpperSubPoissonMGF`.
- `Papers.arxiv_2508_12103.HasLowerSubPoissonMGF.measureReal_neg_sub_mean_ge_le_bennettRate`,
  `Papers.arxiv_2508_12103.HasLowerSubPoissonMGF.measureReal_neg_sub_mean_ge_le_bennett`,
  `Papers.arxiv_2508_12103.HasLowerSubPoissonMGF.measureReal_neg_sub_mean_ge_le_bernstein`,
  `Papers.arxiv_2508_12103.HasLowerSubPoissonMGF.measureReal_neg_sub_mean_ge_le_exp_min`:
  one-sided lower-tail Bennett and Bernstein inequalities for `HasLowerSubPoissonMGF`.
- `Papers.arxiv_2508_12103.measureReal_abs_sub_mean_ge_le_add`,
  `Papers.arxiv_2508_12103.HasSubPoissonMGF.measureReal_abs_sub_mean_ge_le_bennettRate`,
  `Papers.arxiv_2508_12103.HasSubPoissonMGF.measureReal_abs_sub_mean_ge_le_bennett`,
  `Papers.arxiv_2508_12103.HasSubPoissonMGF.measureReal_abs_sub_mean_ge_le_bernstein`,
  `Papers.arxiv_2508_12103.HasSubPoissonMGF.measureReal_abs_sub_mean_ge_le_exp_min`: two-sided
  Bennett and Bernstein tail bounds for `HasSubPoissonMGF`.
- `Papers.arxiv_2508_12103.HasUpperSubPoissonMGF.variance_eq_zero`,
  `Papers.arxiv_2508_12103.HasUpperSubPoissonMGF.ae_eq_integral`,
  `Papers.arxiv_2508_12103.HasUpperSubPoissonMGF.measureReal_sub_mean_ge_eq_zero`,
  `Papers.arxiv_2508_12103.HasLowerSubPoissonMGF.variance_eq_zero`,
  `Papers.arxiv_2508_12103.HasLowerSubPoissonMGF.ae_eq_integral`,
  `Papers.arxiv_2508_12103.HasLowerSubPoissonMGF.measureReal_neg_sub_mean_ge_eq_zero`,
  `Papers.arxiv_2508_12103.HasSubPoissonMGF.variance_eq_zero`,
  `Papers.arxiv_2508_12103.HasSubPoissonMGF.ae_eq_integral`,
  `Papers.arxiv_2508_12103.HasSubPoissonMGF.measureReal_abs_sub_mean_ge_eq_zero`: degenerate
  zero-proxy case `Var[X; P] = 0`, `X = E[X]` a.s., and vanishing tail probabilities.

## Source correspondence

- `Manuscript-Revision1-arxiv-journal-reference.tex`:
  - Section 3:
    - Two-sided tail decomposition (lines 185–192): `measureReal_abs_sub_mean_ge_le_add`,
      `HasLowerSubPoissonMGF.measureReal_neg_sub_mean_ge_le_*`,
      `HasSubPoissonMGF.measureReal_abs_sub_mean_ge_le_*`.
    - `\label{the:Chernoff}` (Eq. (3.1)–(3.3)): `exp_neg_mul_bennettRate_eq`,
      `exp_neg_bennett_le_bernstein`, `exp_neg_bernstein_le_exp_min`,
      `HasUpperSubPoissonMGF.measureReal_sub_mean_ge_le_bennettRate`,
      `HasUpperSubPoissonMGF.measureReal_sub_mean_ge_le_bennett`,
      `HasUpperSubPoissonMGF.measureReal_sub_mean_ge_le_bernstein`,
      `HasUpperSubPoissonMGF.measureReal_sub_mean_ge_le_exp_min`.
    - `\label{rem:ChernoffConstantCase}`: `HasUpperSubPoissonMGF.variance_eq_zero`,
      `HasUpperSubPoissonMGF.ae_eq_integral`,
      `HasUpperSubPoissonMGF.measureReal_sub_mean_ge_eq_zero`, and lower/two-sided counterparts.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace Papers.arxiv_2508_12103

/-! ### Closed-form Bennett rate identity and Bernstein comparisons -/

section RateIdentities

/-- Closed-form rewrite of the Bennett exponential tail bound for `0 < v` and `0 ≤ t`:
`exp (-v * bennettRate (t / v)) = exp (-v) * (exp 1 * v / (v + t)) ^ (v + t)`. -/
theorem exp_neg_mul_bennettRate_eq {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t) :
    Real.exp (-v * ProbabilityTheory.bennettRate (t / v)) =
      Real.exp (-v) * (Real.exp 1 * v / (v + t)) ^ (v + t) := by
  have hvt : 0 < v + t := by linarith
  have hbase : 0 < Real.exp 1 * v / (v + t) := by positivity
  rw [Real.rpow_def_of_pos hbase, ← Real.exp_add]
  congr 1
  rw [ProbabilityTheory.bennettRate_def, one_add_div hv.ne',
    Real.log_div hvt.ne' hv.ne', Real.log_div (mul_pos (Real.exp_pos 1) hv).ne' hvt.ne',
    Real.log_mul (Real.exp_pos 1).ne' hv.ne', Real.log_exp]
  field_simp [hv.ne']
  ring

/-- Bennett's closed-form tail bound is bounded above by Bernstein's tail bound for `0 < v` and
`0 ≤ t`. -/
theorem exp_neg_bennett_le_bernstein {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t) :
    Real.exp (-v) * (Real.exp 1 * v / (v + t)) ^ (v + t) ≤
      Real.exp (-(t ^ 2 / 2) / (v + t / 3)) := by
  rw [← exp_neg_mul_bennettRate_eq hv ht]
  have h := ProbabilityTheory.exp_neg_bennettRate_le_exp_neg_bernstein one_pos hv ht
  have hden : 0 < v + t / 3 := by positivity
  simp only [one_pow, div_one, one_mul] at h
  refine h.trans_eq ?_
  congr 1
  field_simp [hden.ne']

/-- Bernstein's tail bound is bounded above by the mixed Gaussian–exponential min-rate bound for
`0 < v` and `0 ≤ t`, using `v + t / 3 ≤ max (2 * v) (2 * t / 3)`. -/
theorem exp_neg_bernstein_le_exp_min {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t) :
    Real.exp (-(t ^ 2 / 2) / (v + t / 3)) ≤
      Real.exp (-min (t ^ 2 / (4 * v)) (3 * t / 4)) := by
  have hv3 : 0 < v + t / 3 := by positivity
  have hmax : v + t / 3 ≤ max (2 * v) (2 * t / 3) := by
    rcases le_total v (t / 3) with h | h
    · exact (by linarith : v + t / 3 ≤ 2 * t / 3).trans (le_max_right _ _)
    · exact (by linarith : v + t / 3 ≤ 2 * v).trans (le_max_left _ _)
  have hdiv : (t ^ 2 / 2) / max (2 * v) (2 * t / 3) ≤ (t ^ 2 / 2) / (v + t / 3) :=
    div_le_div_of_nonneg_left (by positivity) hv3 hmax
  have hmin : min (t ^ 2 / (4 * v)) (3 * t / 4) ≤ (t ^ 2 / 2) / max (2 * v) (2 * t / 3) := by
    rcases le_total (2 * v) (2 * t / 3) with hle | hle
    · have ht_pos : 0 < t := by linarith
      rw [max_eq_right hle]
      refine (min_le_right _ _).trans_eq ?_
      field_simp [ht_pos.ne']
      ring
    · rw [max_eq_left hle]
      refine (min_le_left _ _).trans_eq ?_
      field_simp [hv.ne']
      ring
  refine Real.exp_le_exp.mpr ?_
  rw [neg_div]
  exact neg_le_neg (hmin.trans hdiv)

end RateIdentities

/-! ### One-sided and two-sided concentration inequalities (`v > 0`) -/

section ConcentrationBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Chernoff–Bennett rate-function upper-tail inequality for an upper sub-Poisson random variable
with positive variance proxy `v > 0`. -/
theorem HasUpperSubPoissonMGF.measureReal_sub_mean_ge_le_bennettRate {X : Ω → ℝ} {v : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : HasUpperSubPoissonMGF X v P) (hv : 0 < v)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ X ω - P[X]} ≤
      Real.exp (-(v : ℝ) * ProbabilityTheory.bennettRate (t / (v : ℝ))) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  set u : ℝ := t / (v : ℝ)
  have hu : 0 ≤ u := div_nonneg ht hv_pos.le
  set lam : ℝ := Real.log (1 + u)
  have hlam : 0 ≤ lam := Real.log_nonneg (by linarith)
  calc
    P.real {ω | t ≤ X ω - P[X]}
      ≤ Real.exp (-lam * t) * mgf (fun ω ↦ X ω - P[X]) P lam :=
        ProbabilityTheory.measure_ge_le_exp_mul_mgf t hlam (hX.integrable_exp_mul lam hlam)
    _ ≤ Real.exp (-lam * t) * Real.exp ((v : ℝ) * ProbabilityTheory.bennettPhi lam) := by
        gcongr
        exact hX.mgf_le lam hlam
    _ = Real.exp (-(v : ℝ) * ProbabilityTheory.bennettRate u) := by
        rw [← Real.exp_add]
        congr 1
        have hlt : lam * t = (v : ℝ) * (Real.log (1 + u) * u) := by
          dsimp only [lam, u]
          field_simp [hv_pos.ne']
        have hdual := ProbabilityTheory.mul_sub_bennettPhi_log_one_add (u := u) (by linarith)
        rw [neg_mul, hlt, ← hdual]
        dsimp only [lam]
        ring

/-- Bennett-type upper-tail concentration inequality for an upper sub-Poisson random variable with
positive variance proxy `v > 0`. -/
theorem HasUpperSubPoissonMGF.measureReal_sub_mean_ge_le_bennett {X : Ω → ℝ} {v : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : HasUpperSubPoissonMGF X v P) (hv : 0 < v)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ X ω - P[X]} ≤
      Real.exp (-(v : ℝ)) * (Real.exp 1 * (v : ℝ) / ((v : ℝ) + t)) ^ ((v : ℝ) + t) := by
  rw [← exp_neg_mul_bennettRate_eq (NNReal.coe_pos.mpr hv) ht]
  exact hX.measureReal_sub_mean_ge_le_bennettRate hv ht

/-- Bernstein-type upper-tail concentration inequality for an upper sub-Poisson random variable
with positive variance proxy `v > 0`. -/
theorem HasUpperSubPoissonMGF.measureReal_sub_mean_ge_le_bernstein {X : Ω → ℝ} {v : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : HasUpperSubPoissonMGF X v P) (hv : 0 < v)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ X ω - P[X]} ≤ Real.exp (-(t ^ 2 / 2) / ((v : ℝ) + t / 3)) :=
  (hX.measureReal_sub_mean_ge_le_bennett hv ht).trans
    (exp_neg_bennett_le_bernstein (NNReal.coe_pos.mpr hv) ht)

/-- Mixed Gaussian–exponential upper-tail concentration inequality for an upper sub-Poisson random
variable with positive variance proxy `v > 0`. -/
theorem HasUpperSubPoissonMGF.measureReal_sub_mean_ge_le_exp_min {X : Ω → ℝ} {v : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : HasUpperSubPoissonMGF X v P) (hv : 0 < v)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ X ω - P[X]} ≤
      Real.exp (-min (t ^ 2 / (4 * (v : ℝ))) (3 * t / 4)) :=
  (hX.measureReal_sub_mean_ge_le_bernstein hv ht).trans
    (exp_neg_bernstein_le_exp_min (NNReal.coe_pos.mpr hv) ht)

private lemma set_neg_sub_mean_eq (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) :
    {ω | t ≤ -(X ω - P[X])} = {ω | t ≤ (-X) ω - P[-X]} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Pi.neg_apply, integral_neg, sub_neg_eq_add]
  constructor <;> intro h <;> linarith

/-- Chernoff–Bennett rate-function lower-tail inequality for a lower sub-Poisson random variable
with positive variance proxy `v > 0`. -/
theorem HasLowerSubPoissonMGF.measureReal_neg_sub_mean_ge_le_bennettRate {X : Ω → ℝ} {v : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : HasLowerSubPoissonMGF X v P) (hv : 0 < v)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ -(X ω - P[X])} ≤
      Real.exp (-(v : ℝ) * ProbabilityTheory.bennettRate (t / (v : ℝ))) := by
  rw [set_neg_sub_mean_eq]
  exact ((hasLowerSubPoissonMGF_iff X v P).mp hX).measureReal_sub_mean_ge_le_bennettRate hv ht

/-- Bennett-type lower-tail concentration inequality for a lower sub-Poisson random variable with
positive variance proxy `v > 0`. -/
theorem HasLowerSubPoissonMGF.measureReal_neg_sub_mean_ge_le_bennett {X : Ω → ℝ} {v : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : HasLowerSubPoissonMGF X v P) (hv : 0 < v)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ -(X ω - P[X])} ≤
      Real.exp (-(v : ℝ)) * (Real.exp 1 * (v : ℝ) / ((v : ℝ) + t)) ^ ((v : ℝ) + t) := by
  rw [set_neg_sub_mean_eq]
  exact ((hasLowerSubPoissonMGF_iff X v P).mp hX).measureReal_sub_mean_ge_le_bennett hv ht

/-- Bernstein-type lower-tail concentration inequality for a lower sub-Poisson random variable
with positive variance proxy `v > 0`. -/
theorem HasLowerSubPoissonMGF.measureReal_neg_sub_mean_ge_le_bernstein {X : Ω → ℝ} {v : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : HasLowerSubPoissonMGF X v P) (hv : 0 < v)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ -(X ω - P[X])} ≤ Real.exp (-(t ^ 2 / 2) / ((v : ℝ) + t / 3)) := by
  rw [set_neg_sub_mean_eq]
  exact ((hasLowerSubPoissonMGF_iff X v P).mp hX).measureReal_sub_mean_ge_le_bernstein hv ht

/-- Mixed Gaussian–exponential lower-tail concentration inequality for a lower sub-Poisson random
variable with positive variance proxy `v > 0`. -/
theorem HasLowerSubPoissonMGF.measureReal_neg_sub_mean_ge_le_exp_min {X : Ω → ℝ} {v : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : HasLowerSubPoissonMGF X v P) (hv : 0 < v)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ -(X ω - P[X])} ≤
      Real.exp (-min (t ^ 2 / (4 * (v : ℝ))) (3 * t / 4)) := by
  rw [set_neg_sub_mean_eq]
  exact ((hasLowerSubPoissonMGF_iff X v P).mp hX).measureReal_sub_mean_ge_le_exp_min hv ht

/-- Union bound splitting the two-sided deviation event into upper and lower tails. -/
theorem measureReal_abs_sub_mean_ge_le_add (X : Ω → ℝ) (P : Measure Ω) (t : ℝ) :
    P.real {ω | t ≤ |X ω - P[X]|} ≤
      P.real {ω | t ≤ X ω - P[X]} + P.real {ω | t ≤ -(X ω - P[X])} :=
  TauCeti.measureReal_le_abs_le_add

/-- Chernoff–Bennett rate-function two-sided concentration inequality for a sub-Poisson random
variable with positive variance proxy `v > 0`. -/
theorem HasSubPoissonMGF.measureReal_abs_sub_mean_ge_le_bennettRate {X : Ω → ℝ} {v : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : HasSubPoissonMGF X v P) (hv : 0 < v)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |X ω - P[X]|} ≤
      2 * Real.exp (-(v : ℝ) * ProbabilityTheory.bennettRate (t / (v : ℝ))) :=
  (measureReal_abs_sub_mean_ge_le_add X P t).trans <|
    (add_le_add (hX.upper.measureReal_sub_mean_ge_le_bennettRate hv ht)
      (hX.lower.measureReal_neg_sub_mean_ge_le_bennettRate hv ht)).trans_eq (by ring)

/-- Bennett-type two-sided concentration inequality for a sub-Poisson random variable with positive
variance proxy `v > 0`. -/
theorem HasSubPoissonMGF.measureReal_abs_sub_mean_ge_le_bennett {X : Ω → ℝ} {v : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : HasSubPoissonMGF X v P) (hv : 0 < v)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |X ω - P[X]|} ≤
      2 * (Real.exp (-(v : ℝ)) * (Real.exp 1 * (v : ℝ) / ((v : ℝ) + t)) ^ ((v : ℝ) + t)) :=
  (measureReal_abs_sub_mean_ge_le_add X P t).trans <|
    (add_le_add (hX.upper.measureReal_sub_mean_ge_le_bennett hv ht)
      (hX.lower.measureReal_neg_sub_mean_ge_le_bennett hv ht)).trans_eq (by ring)

/-- Bernstein-type two-sided concentration inequality for a sub-Poisson random variable with
positive variance proxy `v > 0`. -/
theorem HasSubPoissonMGF.measureReal_abs_sub_mean_ge_le_bernstein {X : Ω → ℝ} {v : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : HasSubPoissonMGF X v P) (hv : 0 < v)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |X ω - P[X]|} ≤
      2 * Real.exp (-(t ^ 2 / 2) / ((v : ℝ) + t / 3)) :=
  (measureReal_abs_sub_mean_ge_le_add X P t).trans <|
    (add_le_add (hX.upper.measureReal_sub_mean_ge_le_bernstein hv ht)
      (hX.lower.measureReal_neg_sub_mean_ge_le_bernstein hv ht)).trans_eq (by ring)

/-- Mixed Gaussian–exponential two-sided concentration inequality for a sub-Poisson random variable
with positive variance proxy `v > 0`. -/
theorem HasSubPoissonMGF.measureReal_abs_sub_mean_ge_le_exp_min {X : Ω → ℝ} {v : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : HasSubPoissonMGF X v P) (hv : 0 < v)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |X ω - P[X]|} ≤
      2 * Real.exp (-min (t ^ 2 / (4 * (v : ℝ))) (3 * t / 4)) :=
  (measureReal_abs_sub_mean_ge_le_add X P t).trans <|
    (add_le_add (hX.upper.measureReal_sub_mean_ge_le_exp_min hv ht)
      (hX.lower.measureReal_neg_sub_mean_ge_le_exp_min hv ht)).trans_eq (by ring)

end ConcentrationBounds

/-! ### Degenerate zero-variance-proxy case (`v = 0`) -/

section ConstantCase

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An upper sub-Poisson random variable with variance proxy `0` has zero variance. -/
theorem HasUpperSubPoissonMGF.variance_eq_zero {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : HasUpperSubPoissonMGF X 0 P) :
    Var[X; P] = 0 := by
  have hle : Var[X; P] ≤ ((0 : ℝ≥0) : ℝ) := variance_le_of_hasUpperSubPoissonMGF hX
  rw [NNReal.coe_zero] at hle
  exact le_antisymm hle (ProbabilityTheory.variance_nonneg X P)

/-- An upper sub-Poisson random variable with variance proxy `0` equals its expectation almost
surely. -/
theorem HasUpperSubPoissonMGF.ae_eq_integral {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : HasUpperSubPoissonMGF X 0 P) :
    X =ᵐ[P] fun _ ↦ P[X] :=
  ProbabilityTheory.ae_eq_integral_of_variance_eq_zero
    (memLp_two_of_hasUpperSubPoissonMGF hX) hX.variance_eq_zero

/-- For an upper sub-Poisson random variable with variance proxy `0`, every positive upper tail
deviation has probability `0`. -/
theorem HasUpperSubPoissonMGF.measureReal_sub_mean_ge_eq_zero {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : HasUpperSubPoissonMGF X 0 P) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ X ω - P[X]} = 0 := by
  rw [measureReal_eq_zero_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hX.ae_eq_integral)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith

/-- A lower sub-Poisson random variable with variance proxy `0` has zero variance. -/
theorem HasLowerSubPoissonMGF.variance_eq_zero {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : HasLowerSubPoissonMGF X 0 P) :
    Var[X; P] = 0 := by
  have hle : Var[X; P] ≤ ((0 : ℝ≥0) : ℝ) := variance_le_of_hasLowerSubPoissonMGF hX
  rw [NNReal.coe_zero] at hle
  exact le_antisymm hle (ProbabilityTheory.variance_nonneg X P)

/-- A lower sub-Poisson random variable with variance proxy `0` equals its expectation almost
surely. -/
theorem HasLowerSubPoissonMGF.ae_eq_integral {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : HasLowerSubPoissonMGF X 0 P) :
    X =ᵐ[P] fun _ ↦ P[X] :=
  ProbabilityTheory.ae_eq_integral_of_variance_eq_zero
    (memLp_two_of_hasLowerSubPoissonMGF hX) hX.variance_eq_zero

/-- For a lower sub-Poisson random variable with variance proxy `0`, every positive lower tail
deviation has probability `0`. -/
theorem HasLowerSubPoissonMGF.measureReal_neg_sub_mean_ge_eq_zero {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : HasLowerSubPoissonMGF X 0 P) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ -(X ω - P[X])} = 0 := by
  rw [measureReal_eq_zero_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hX.ae_eq_integral)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith

/-- A sub-Poisson random variable with variance proxy `0` has zero variance. -/
theorem HasSubPoissonMGF.variance_eq_zero {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : HasSubPoissonMGF X 0 P) :
    Var[X; P] = 0 :=
  hX.upper.variance_eq_zero

/-- A sub-Poisson random variable with variance proxy `0` equals its expectation almost surely. -/
theorem HasSubPoissonMGF.ae_eq_integral {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : HasSubPoissonMGF X 0 P) :
    X =ᵐ[P] fun _ ↦ P[X] :=
  hX.upper.ae_eq_integral

/-- For a sub-Poisson random variable with variance proxy `0`, every positive two-sided deviation
has probability `0`. -/
theorem HasSubPoissonMGF.measureReal_abs_sub_mean_ge_eq_zero {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : HasSubPoissonMGF X 0 P) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |X ω - P[X]|} = 0 := by
  rw [measureReal_eq_zero_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hX.ae_eq_integral)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro hxeq
  rw [hxeq, sub_self, abs_zero] at hω
  linarith

end ConstantCase

end Papers.arxiv_2508_12103
