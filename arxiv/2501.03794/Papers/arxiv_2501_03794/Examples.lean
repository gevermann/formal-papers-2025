module

public import Papers.arxiv_2501_03794.Moments
public import Papers.arxiv_2501_03794.Subannual

/-!
# Illustrative Numerical Examples of Balducci and UDD Net Single Premiums

Concrete actuarial mortality tables, probability space realizations, joint hypothesis checks,
closed-form net single premium evaluations, infinite-horizon limits, and Balducci–UDD dominance
comparisons for Section 3 of Andrius Grigutis, Eglė Matulevičiūtė, and Mindaugas Venckevičius,
*Several facts about Theodor Wittstein, Gaetano Balducci, and some expressions of the net single
premiums under their mortality assumption* (`arXiv:2501.03794v1`).

## Main declarations

- `Papers.arxiv_2501_03794.ex1SurvivalTable`, `Papers.arxiv_2501_03794.ex1SurvivalTable_def`,
  `Papers.arxiv_2501_03794.ex1SurvivalTable_apply`,
  `Papers.arxiv_2501_03794.isDiscreteSurvivalTable_ex1SurvivalTable`: finite-horizon linear
  survival table `S(k) = (100 - k) / 100` (`k ≤ 100`).
- `Papers.arxiv_2501_03794.ex1BalducciMeasure`, `Papers.arxiv_2501_03794.ex1BalducciMeasure_def`,
  `Papers.arxiv_2501_03794.ex1UDDMeasure`, `Papers.arxiv_2501_03794.ex1UDDMeasure_def`,
  `Papers.arxiv_2501_03794.instIsProbabilityMeasureEx1BalducciMeasure`,
  `Papers.arxiv_2501_03794.instHasPDFIdEx1BalducciMeasure`,
  `Papers.arxiv_2501_03794.isBalducciInterpolated_ex1BalducciMeasure`,
  `Papers.arxiv_2501_03794.instIsProbabilityMeasureEx1UDDMeasure`,
  `Papers.arxiv_2501_03794.instHasPDFIdEx1UDDMeasure`,
  `Papers.arxiv_2501_03794.isUDDInterpolated_ex1UDDMeasure`: Balducci and UDD probability measures
  realizing `ex1SurvivalTable` on `(ℝ, id)`.
- `Papers.arxiv_2501_03794.lifetimeSurvival_ex1BalducciMeasure_nat`,
  `Papers.arxiv_2501_03794.condSurvival_ex1BalducciMeasure_nat`,
  `Papers.arxiv_2501_03794.oneYrSurv_ex1BalducciMeasure`,
  `Papers.arxiv_2501_03794.oneYrMort_ex1BalducciMeasure`,
  `Papers.arxiv_2501_03794.oneYrSurv_ex1BalducciMeasure_pos`,
  `Papers.arxiv_2501_03794.oneYrMort_ex1BalducciMeasure_pos`,
  `Papers.arxiv_2501_03794.ex1BalducciMeasure_joint_hypotheses`: exact actuarial values,
  positivity, and joint hypothesis satisfaction on `ex1BalducciMeasure`.
- `Papers.arxiv_2501_03794.ex1_prop1_m1`, `Papers.arxiv_2501_03794.ex1_prop1_m2`,
  `Papers.arxiv_2501_03794.ex1_prop2_zero_moment`,
  `Papers.arxiv_2501_03794.ex1_prop2_zero_moment_cohort`,
  `Papers.arxiv_2501_03794.ex1_prop2_m1`, `Papers.arxiv_2501_03794.ex1_prop2_m2`,
  `Papers.arxiv_2501_03794.ex1_prop3_m1`, `Papers.arxiv_2501_03794.ex1_prop3_m2`,
  `Papers.arxiv_2501_03794.ex1_prop4_m1`, `Papers.arxiv_2501_03794.ex1_prop4_m2`,
  `Papers.arxiv_2501_03794.ex1_prop5_m1`, `Papers.arxiv_2501_03794.ex1_prop5_m2`,
  `Papers.arxiv_2501_03794.ex1_prop6_m1`, `Papers.arxiv_2501_03794.ex1_prop6_m2`,
  `Papers.arxiv_2501_03794.ex1_balducci_nsp_ge_udd`: closed-form moments and Balducci–UDD
  comparison for the linear survival table (`x = 0`, `l = 0`, `n = 10`, `i = 1 / 20`, `j = 2`,
  `n₁ = 0`).
- `Papers.arxiv_2501_03794.ex2SurvivalTable`, `Papers.arxiv_2501_03794.ex2SurvivalTable_def`,
  `Papers.arxiv_2501_03794.ex2SurvivalTable_apply`,
  `Papers.arxiv_2501_03794.isDiscreteSurvivalTable_ex2SurvivalTable`: discrete Weibull survival
  table `S(k) = exp(-(k / 50) ^ 3)`.
- `Papers.arxiv_2501_03794.ex2BalducciMeasure`, `Papers.arxiv_2501_03794.ex2BalducciMeasure_def`,
  `Papers.arxiv_2501_03794.ex2UDDMeasure`, `Papers.arxiv_2501_03794.ex2UDDMeasure_def`,
  `Papers.arxiv_2501_03794.instIsProbabilityMeasureEx2BalducciMeasure`,
  `Papers.arxiv_2501_03794.instHasPDFIdEx2BalducciMeasure`,
  `Papers.arxiv_2501_03794.isBalducciInterpolated_ex2BalducciMeasure`,
  `Papers.arxiv_2501_03794.instIsProbabilityMeasureEx2UDDMeasure`,
  `Papers.arxiv_2501_03794.instHasPDFIdEx2UDDMeasure`,
  `Papers.arxiv_2501_03794.isUDDInterpolated_ex2UDDMeasure`: Balducci and UDD probability measures
  realizing `ex2SurvivalTable` on `(ℝ, id)`.
- `Papers.arxiv_2501_03794.lifetimeSurvival_ex2BalducciMeasure_nat`,
  `Papers.arxiv_2501_03794.condSurvival_ex2BalducciMeasure_nat`,
  `Papers.arxiv_2501_03794.oneYrSurv_ex2BalducciMeasure`,
  `Papers.arxiv_2501_03794.oneYrSurv_ex2BalducciMeasure_pos`,
  `Papers.arxiv_2501_03794.oneYrMort_ex2BalducciMeasure_pos`,
  `Papers.arxiv_2501_03794.ex2BalducciMeasure_joint_hypotheses`: exact actuarial values, global
  positivity, and joint hypothesis satisfaction on `ex2BalducciMeasure`.
- `Papers.arxiv_2501_03794.ex2_zero_moment_tendsto`,
  `Papers.arxiv_2501_03794.ex2_zero_moment_cohort_tendsto`,
  `Papers.arxiv_2501_03794.ex2_prop1_tendsto`, `Papers.arxiv_2501_03794.ex2_prop5_tendsto`,
  `Papers.arxiv_2501_03794.ex2_prop6_tendsto`, `Papers.arxiv_2501_03794.ex2_balducci_nsp_ge_udd`:
  infinite-horizon limits (`l = 1`, `i = 1 / 20`, `j = 12`, `n₁ = 2`) and whole-life
  Balducci–UDD net single premium dominance for the discrete Weibull table.

## Source correspondence

Cited from `sn-article.tex` (`arXiv:2501.03794v1`,
`\label{sec:examples}`, Section 3, lines 431–550):
- Example 1 (lines 437–485): `ex1SurvivalTable` through `ex1_balducci_nsp_ge_udd`.
- Example 2 and `\eqref{Weibul}` (lines 486–549): `ex2SurvivalTable` through
  `ex2_balducci_nsp_ge_udd`.
-/

public section

open Filter Function MeasureTheory Set ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2501_03794

/-! ### Example 1: linear survival table -/

section ExampleOne

/-- Discrete survival table $S(k) = (100 - k) / 100$ for $k \le 100$ and $0$ for $k > 100$. -/
noncomputable def ex1SurvivalTable (k : ℕ) : ℝ :=
  if k ≤ 100 then (100 - (k : ℝ)) / 100 else 0

/-- Definitional expansion of `ex1SurvivalTable`. -/
theorem ex1SurvivalTable_def (k : ℕ) :
    ex1SurvivalTable k = if k ≤ 100 then (100 - (k : ℝ)) / 100 else 0 := by rfl

@[simp, grind =]
theorem ex1SurvivalTable_apply (k : ℕ) :
    ex1SurvivalTable k = if k ≤ 100 then (100 - (k : ℝ)) / 100 else 0 := by rfl

private lemma ex1SurvivalTable_of_le {k : ℕ} (hk : k ≤ 100) :
    ex1SurvivalTable k = (100 - (k : ℝ)) / 100 := by
  rw [ex1SurvivalTable_apply, ite_eq_left_iff]
  exact fun h ↦ absurd hk h

private lemma ex1SurvivalTable_of_gt {k : ℕ} (hk : 100 < k) :
    ex1SurvivalTable k = 0 := by
  rw [ex1SurvivalTable_apply, ite_eq_right_iff]
  intro h
  omega

/-- `ex1SurvivalTable` satisfies all axioms of a discrete survival table. -/
theorem isDiscreteSurvivalTable_ex1SurvivalTable :
    IsDiscreteSurvivalTable ex1SurvivalTable := by
  rw [isDiscreteSurvivalTable_iff]
  refine ⟨by norm_num [ex1SurvivalTable_apply], fun a b hab ↦ ?_, fun k ↦ ?_, ?_⟩
  · by_cases ha : a ≤ 100 <;> by_cases hb : b ≤ 100
    · rw [ex1SurvivalTable_of_le ha, ex1SurvivalTable_of_le hb]
      have hcast : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
      linarith
    · rw [ex1SurvivalTable_of_le ha, ex1SurvivalTable_of_gt (by omega)]
      have ha' : (a : ℝ) ≤ 100 := by exact_mod_cast ha
      linarith
    · exact absurd (hab.trans hb) ha
    · rw [ex1SurvivalTable_of_gt (by omega), ex1SurvivalTable_of_gt (by omega)]
  · by_cases hk : k ≤ 100
    · rw [ex1SurvivalTable_of_le hk]
      have hk' : (k : ℝ) ≤ 100 := by exact_mod_cast hk
      linarith
    · rw [ex1SurvivalTable_of_gt (by omega)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 101] with k hk
    exact (ex1SurvivalTable_of_gt (by omega)).symm

/-- Balducci probability measure on `ℝ` realizing `ex1SurvivalTable`. -/
noncomputable def ex1BalducciMeasure : Measure ℝ :=
  balducciTableMeasure ex1SurvivalTable

/-- Definitional expansion of `ex1BalducciMeasure`. -/
theorem ex1BalducciMeasure_def :
    ex1BalducciMeasure = balducciTableMeasure ex1SurvivalTable := by rfl

/-- UDD probability measure on `ℝ` realizing `ex1SurvivalTable`. -/
noncomputable def ex1UDDMeasure : Measure ℝ :=
  uddTableMeasure ex1SurvivalTable

/-- Definitional expansion of `ex1UDDMeasure`. -/
theorem ex1UDDMeasure_def :
    ex1UDDMeasure = uddTableMeasure ex1SurvivalTable := by rfl

/-- `ex1BalducciMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureEx1BalducciMeasure :
    IsProbabilityMeasure ex1BalducciMeasure := by
  rw [ex1BalducciMeasure_def]
  exact isProbabilityMeasure_balducciTableMeasure isDiscreteSurvivalTable_ex1SurvivalTable

/-- Under `ex1BalducciMeasure`, the identity random variable has a Lebesgue density. -/
instance instHasPDFIdEx1BalducciMeasure :
    HasPDF id ex1BalducciMeasure volume := by
  rw [ex1BalducciMeasure_def]
  exact hasPDF_id_balducciTableMeasure ex1SurvivalTable

/-- `ex1BalducciMeasure` satisfies Balducci harmonic fractional-age interpolation on `(ℝ, id)`. -/
theorem isBalducciInterpolated_ex1BalducciMeasure :
    IsBalducciInterpolated ex1BalducciMeasure id := by
  rw [ex1BalducciMeasure_def]
  exact isBalducciInterpolated_balducciTableMeasure isDiscreteSurvivalTable_ex1SurvivalTable

/-- `ex1UDDMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureEx1UDDMeasure :
    IsProbabilityMeasure ex1UDDMeasure := by
  rw [ex1UDDMeasure_def]
  exact isProbabilityMeasure_uddTableMeasure isDiscreteSurvivalTable_ex1SurvivalTable

/-- Under `ex1UDDMeasure`, the identity random variable has a Lebesgue density. -/
instance instHasPDFIdEx1UDDMeasure :
    HasPDF id ex1UDDMeasure volume := by
  rw [ex1UDDMeasure_def]
  exact hasPDF_id_uddTableMeasure ex1SurvivalTable

/-- `ex1UDDMeasure` satisfies UDD fractional-age interpolation on `(ℝ, id)`. -/
theorem isUDDInterpolated_ex1UDDMeasure :
    IsUDDInterpolated ex1UDDMeasure id := by
  rw [ex1UDDMeasure_def]
  exact isUDDInterpolated_uddTableMeasure isDiscreteSurvivalTable_ex1SurvivalTable

/-- At integer ages `k : ℕ`, `lifetimeSurvival ex1BalducciMeasure id k` equals
`ex1SurvivalTable k`. -/
theorem lifetimeSurvival_ex1BalducciMeasure_nat (k : ℕ) :
    lifetimeSurvival ex1BalducciMeasure id k = ex1SurvivalTable k := by
  rw [ex1BalducciMeasure_def]
  exact lifetimeSurvival_balducciTableMeasure_nat isDiscreteSurvivalTable_ex1SurvivalTable k

private lemma lifetimeSurvival_ex1UDDMeasure_nat (k : ℕ) :
    lifetimeSurvival ex1UDDMeasure id k = ex1SurvivalTable k := by
  rw [ex1UDDMeasure_def]
  exact lifetimeSurvival_uddTableMeasure_nat isDiscreteSurvivalTable_ex1SurvivalTable k

/-- At integer durations `k : ℕ`, the conditional survival function from age `0` under
`ex1BalducciMeasure` equals `ex1SurvivalTable k`. -/
theorem condSurvival_ex1BalducciMeasure_nat (k : ℕ) :
    condSurvival ex1BalducciMeasure id 0 k = ex1SurvivalTable k := by
  rw [condSurvival_def, zero_add, lifetimeSurvival_ex1BalducciMeasure_nat,
    show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, lifetimeSurvival_ex1BalducciMeasure_nat,
    ex1SurvivalTable_apply]
  norm_num

/-- For `k < 100`, the one-year survival probability under `ex1BalducciMeasure` equals
`(99 - k) / (100 - k)`. -/
theorem oneYrSurv_ex1BalducciMeasure {k : ℕ} (hk : k < 100) :
    oneYrSurv ex1BalducciMeasure id k = (99 - (k : ℝ)) / (100 - (k : ℝ)) := by
  rw [oneYrSurv_eq_div, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    lifetimeSurvival_ex1BalducciMeasure_nat, lifetimeSurvival_ex1BalducciMeasure_nat,
    ex1SurvivalTable_of_le (by omega), ex1SurvivalTable_of_le (by omega)]
  have hpos : (0 : ℝ) < 100 - (k : ℝ) := by
    have : (k : ℝ) < 100 := by exact_mod_cast hk
    linarith
  push_cast
  field_simp [hpos.ne']
  ring

/-- For `k < 100`, the one-year mortality probability under `ex1BalducciMeasure` equals
`1 / (100 - k)`. -/
theorem oneYrMort_ex1BalducciMeasure {k : ℕ} (hk : k < 100) :
    oneYrMort ex1BalducciMeasure id k = 1 / (100 - (k : ℝ)) := by
  rw [oneYrMort_def, oneYrSurv_ex1BalducciMeasure hk]
  have hpos : (0 : ℝ) < 100 - (k : ℝ) := by
    have : (k : ℝ) < 100 := by exact_mod_cast hk
    linarith
  field_simp [hpos.ne']
  ring

/-- For `k < 99`, the one-year survival probability under `ex1BalducciMeasure` is strictly
positive. -/
theorem oneYrSurv_ex1BalducciMeasure_pos {k : ℕ} (hk : k < 99) :
    0 < oneYrSurv ex1BalducciMeasure id k := by
  rw [oneYrSurv_ex1BalducciMeasure (by omega)]
  have hk' : (k : ℝ) < 99 := by exact_mod_cast hk
  exact div_pos (by linarith) (by linarith)

/-- For `k < 100`, the one-year mortality probability under `ex1BalducciMeasure` is strictly
positive. -/
theorem oneYrMort_ex1BalducciMeasure_pos {k : ℕ} (hk : k < 100) :
    0 < oneYrMort ex1BalducciMeasure id k := by
  rw [oneYrMort_ex1BalducciMeasure hk]
  have hk' : (k : ℝ) < 100 := by exact_mod_cast hk
  exact div_pos one_pos (by linarith)

/-- Joint verification of the standing and local hypotheses of the finite-horizon annual and
sub-annual Balducci moment formulas on `ex1BalducciMeasure` for `x = 0`, `l = 0`, `n = 10`,
`i = 1 / 20`, `j = 2`, `n₁ = 0`, and `m ∈ {1, 2}`. -/
theorem ex1BalducciMeasure_joint_hypotheses :
    IsBalducciInterpolated ex1BalducciMeasure id ∧
      0 < lifetimeSurvival ex1BalducciMeasure id (0 : ℕ) ∧
      (-1 < (1 / 20 : ℝ) ∧ (1 / 20 : ℝ) ≠ 0 ∧ 0 ≤ (1 / 20 : ℝ)) ∧
      (1 ≤ (1 : ℕ) ∧ 1 ≤ (2 : ℕ)) ∧
      (1 ≤ (10 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ (0 : ℕ) < 2) ∧
      (∀ k ∈ Finset.Ico (0 : ℕ) 10,
        0 < oneYrSurv ex1BalducciMeasure id ((0 : ℕ) + k) ∧
          0 < oneYrMort ex1BalducciMeasure id ((0 : ℕ) + k)) := by
  refine ⟨isBalducciInterpolated_ex1BalducciMeasure, ?_, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨le_rfl, by omega⟩, ⟨by omega, by omega, by omega⟩, fun k hk ↦ ?_⟩
  · rw [lifetimeSurvival_ex1BalducciMeasure_nat, ex1SurvivalTable_apply]
    norm_num
  · have hk10 : k < 10 := (Finset.mem_Ico.mp hk).2
    rw [Nat.cast_zero, zero_add]
    exact ⟨oneYrSurv_ex1BalducciMeasure_pos (by omega),
      oneYrMort_ex1BalducciMeasure_pos (by omega)⟩

private lemma discountFactor_one_twentieth :
    discountFactor (1 / 20 : ℝ) = 20 / 21 := by
  rw [discountFactor_def]
  norm_num

private lemma forceOfInterest_one_twentieth :
    forceOfInterest (1 / 20 : ℝ) = Real.log (21 / 20) := by
  rw [forceOfInterest_def]
  norm_num

private lemma ex1_one_add_k_sub_inv_mort {k : ℕ} (hk : k < 100) :
    1 + (k : ℝ) - 1 / oneYrMort ex1BalducciMeasure id k = 2 * (k : ℝ) - 99 := by
  rw [oneYrMort_ex1BalducciMeasure hk]
  have hpos : (0 : ℝ) < 100 - (k : ℝ) := by
    have : (k : ℝ) < 100 := by exact_mod_cast hk
    linarith
  field_simp [hpos.ne']
  ring

private lemma ex1_condSurvival_succ {k : ℕ} (hk : k < 100) :
    condSurvival ex1BalducciMeasure id 0 ((k : ℝ) + 1) = (99 - (k : ℝ)) / 100 := by
  rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    condSurvival_ex1BalducciMeasure_nat, ex1SurvivalTable_of_le (by omega)]
  push_cast
  ring

private lemma ex1_condSurvival_zero :
    condSurvival ex1BalducciMeasure id 0 0 = 1 := by
  have h := condSurvival_ex1BalducciMeasure_nat 0
  rw [Nat.cast_zero, ex1SurvivalTable_of_le (by omega)] at h
  rw [h]
  norm_num

private lemma ex1_condSurvival_ten :
    condSurvival ex1BalducciMeasure id 0 10 = 9 / 10 := by
  have h := condSurvival_ex1BalducciMeasure_nat 10
  rw [show ((10 : ℕ) : ℝ) = 10 by norm_num, ex1SurvivalTable_of_le (by omega)] at h
  rw [h]
  norm_num

private lemma ex1_condSurvival_succ_div_mort {k : ℕ} (hk : k < 100) :
    condSurvival ex1BalducciMeasure id 0 ((k : ℝ) + 1) / oneYrMort ex1BalducciMeasure id k =
      (100 - (k : ℝ)) * (99 - (k : ℝ)) / 100 := by
  rw [ex1_condSurvival_succ hk, oneYrMort_ex1BalducciMeasure hk]
  have hpos : (0 : ℝ) < 100 - (k : ℝ) := by
    have : (k : ℝ) < 100 := by exact_mod_cast hk
    linarith
  field_simp [hpos.ne']

private lemma ex1_balducciEiDiff_eq {k : ℕ} (hk : k < 100) (c : ℝ) :
    balducciEiDiff ex1BalducciMeasure id 0 k c =
      Real.cauchyExpIntegral (c * ((k : ℝ) - 99)) -
        Real.cauchyExpIntegral (c * ((k : ℝ) - 100)) := by
  rw [balducciEiDiff_def, zero_add, oneYrSurv_ex1BalducciMeasure hk,
    oneYrMort_ex1BalducciMeasure hk]
  have hpos : (0 : ℝ) < 100 - (k : ℝ) := by
    have : (k : ℝ) < 100 := by exact_mod_cast hk
    linarith
  congr 2
  · field_simp [hpos.ne']
    ring
  · field_simp [hpos.ne']
    ring

private lemma ex1_balducciSubEiDiff_eq {k : ℕ} (hk : k < 100) (c : ℝ) (d j : ℕ) :
    balducciSubEiDiff ex1BalducciMeasure id 0 k c d j =
      Real.cauchyExpIntegral (-c * (99 - (k : ℝ) + ((d : ℝ) + 1) / (j : ℝ))) -
        Real.cauchyExpIntegral (-c * (99 - (k : ℝ) + (d : ℝ) / (j : ℝ))) := by
  rw [balducciSubEiDiff_def, zero_add, oneYrSurv_ex1BalducciMeasure hk,
    oneYrMort_ex1BalducciMeasure hk]
  have hpos : (0 : ℝ) < 100 - (k : ℝ) := by
    have : (k : ℝ) < 100 := by exact_mod_cast hk
    linarith
  have hdiv : (99 - (k : ℝ)) / (100 - (k : ℝ)) / (1 / (100 - (k : ℝ))) = 99 - (k : ℝ) := by
    field_simp [hpos.ne']
  rw [hdiv]

/-- Closed-form first moment of $\nu^{T_0}$ over $[0, 10)$ for the linear survival table at
interest rate $i = 1 / 20$. -/
theorem ex1_prop1_m1 :
    ∫ ω, (Set.Ico (0 : ℝ) 10).indicator (fun t ↦ discountFactor (1 / 20) ^ t)
        (futureLifetime id 0 ω) ∂(condAtAge ex1BalducciMeasure id 0) =
      1 - (20 / 21 : ℝ) ^ 10 * (9 / 10) +
        Real.log (21 / 20) * ∑ k ∈ Finset.range 10,
          (20 / 21 : ℝ) ^ (2 * (k : ℝ) - 99) * ((100 - (k : ℝ)) * (99 - (k : ℝ)) / 100) *
            (Real.cauchyExpIntegral (Real.log (21 / 20) * ((k : ℝ) - 99)) -
              Real.cauchyExpIntegral (Real.log (21 / 20) * ((k : ℝ) - 100))) := by
  obtain ⟨hBal, hx, ⟨hi, _, _⟩, _, _, hkp⟩ :=
    ex1BalducciMeasure_joint_hypotheses
  have h := expectation_discountFactor_pow_balducci hBal hx hi (l := 0) (m := 1) (n := 10)
    (fun k hk ↦ (hkp k hk).1) (fun k hk ↦ (hkp k hk).2)
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_mul, mul_zero, pow_zero,
    Nat.Ico_zero_eq_range, Nat.cast_ofNat] at h
  rw [h, ex1_condSurvival_zero, ex1_condSurvival_ten, discountFactor_one_twentieth,
    forceOfInterest_one_twentieth]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk10 : k < 10 := Finset.mem_range.mp hk
  rw [ex1_one_add_k_sub_inv_mort (by omega), ex1_condSurvival_succ_div_mort (by omega),
    ex1_balducciEiDiff_eq (by omega)]

/-- Closed-form second moment of $\nu^{T_0}$ over $[0, 10)$ for the linear survival table at
interest rate $i = 1 / 20$. -/
theorem ex1_prop1_m2 :
    ∫ ω, (Set.Ico (0 : ℝ) 10).indicator (fun t ↦ discountFactor (1 / 20) ^ ((2 : ℝ) * t))
        (futureLifetime id 0 ω) ∂(condAtAge ex1BalducciMeasure id 0) =
      1 - (20 / 21 : ℝ) ^ 20 * (9 / 10) +
        2 * Real.log (21 / 20) * ∑ k ∈ Finset.range 10,
          (20 / 21 : ℝ) ^ (2 * (2 * (k : ℝ) - 99)) * ((100 - (k : ℝ)) * (99 - (k : ℝ)) / 100) *
            (Real.cauchyExpIntegral (2 * Real.log (21 / 20) * ((k : ℝ) - 99)) -
              Real.cauchyExpIntegral (2 * Real.log (21 / 20) * ((k : ℝ) - 100))) := by
  obtain ⟨hBal, hx, ⟨hi, _, _⟩, _, _, hkp⟩ :=
    ex1BalducciMeasure_joint_hypotheses
  have h := expectation_discountFactor_pow_balducci hBal hx hi (l := 0) (m := 2) (n := 10)
    (fun k hk ↦ (hkp k hk).1) (fun k hk ↦ (hkp k hk).2)
  simp only [Nat.cast_zero, zero_add, mul_zero, pow_zero, one_mul, Nat.Ico_zero_eq_range,
    Nat.cast_ofNat] at h
  rw [h, ex1_condSurvival_zero, ex1_condSurvival_ten, discountFactor_one_twentieth,
    forceOfInterest_one_twentieth]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk10 : k < 10 := Finset.mem_range.mp hk
  rw [ex1_one_add_k_sub_inv_mort (by omega), ex1_condSurvival_succ_div_mort (by omega),
    ex1_balducciEiDiff_eq (by omega)]

/-- Exact zero-th moment $\mathbb{E}[\mathbbm{1}_{\{T_0 < 10\}}] = 1 / 10$ for the linear
survival table under `ex1BalducciMeasure`. -/
theorem ex1_prop2_zero_moment :
    ∫ ω, (Set.Ico (0 : ℝ) 10).indicator (fun _ ↦ (1 : ℝ))
        (futureLifetime id 0 ω) ∂(condAtAge ex1BalducciMeasure id 0) = 1 / 10 := by
  have h := expectation_indicator_futureLifetime_eq_cohort (P := ex1BalducciMeasure) (X := id)
    (x := 0) (l := 0) (n := 10) (l₀ := 100) (by norm_num)
  simp only [Nat.cast_zero, zero_add, Nat.cast_ofNat, expectedSurvivors_def] at h
  rw [h, show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num,
    show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, lifetimeSurvival_ex1BalducciMeasure_nat,
    lifetimeSurvival_ex1BalducciMeasure_nat, ex1SurvivalTable_apply, ex1SurvivalTable_apply]
  norm_num

/-- Cohort death-ratio identity $(l_0 - l_{10}) / l_0 = 1 / 10$ for any nonzero cohort size
$l_0 \ne 0$ under `ex1BalducciMeasure`. -/
theorem ex1_prop2_zero_moment_cohort {l₀ : ℝ} (hl₀ : l₀ ≠ 0) :
    (expectedSurvivors ex1BalducciMeasure id l₀ 0 -
        expectedSurvivors ex1BalducciMeasure id l₀ 10) /
      expectedSurvivors ex1BalducciMeasure id l₀ 0 = 1 / 10 := by
  rw [expectedSurvivors_def, expectedSurvivors_def,
    show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num,
    show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, lifetimeSurvival_ex1BalducciMeasure_nat,
    lifetimeSurvival_ex1BalducciMeasure_nat, ex1SurvivalTable_apply, ex1SurvivalTable_apply]
  norm_num
  field_simp [hl₀]
  norm_num

/-- Closed-form first moment $\mathbb{E}[T_0 \mathbbm{1}_{\{T_0 < 10\}}]$ for the linear survival
table under `ex1BalducciMeasure`. -/
theorem ex1_prop2_m1 :
    ∫ ω, (Set.Ico (0 : ℝ) 10).indicator (fun t ↦ t)
        (futureLifetime id 0 ω) ∂(condAtAge ex1BalducciMeasure id 0) =
      -9 - ∑ k ∈ Finset.range 10,
        ((100 - (k : ℝ)) * (99 - (k : ℝ)) / 100) *
          Real.log ((99 - (k : ℝ)) / (100 - (k : ℝ))) := by
  obtain ⟨hBal, hx, _, _, _, hkp⟩ := ex1BalducciMeasure_joint_hypotheses
  have h := expectation_futureLifetime_balducci hBal hx (l := 0) (n := 10)
    (fun k hk ↦ (hkp k hk).1) (fun k hk ↦ (hkp k hk).2)
  simp only [Nat.cast_zero, zero_add, zero_mul, zero_sub, Nat.Ico_zero_eq_range,
    Nat.cast_ofNat] at h
  rw [h, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
    condSurvival_ex1BalducciMeasure_nat, ex1SurvivalTable_of_le (by omega)]
  congr 1
  · norm_num
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk10 : k < 10 := Finset.mem_range.mp hk
    rw [ex1_condSurvival_succ (by omega), oneYrSurv_ex1BalducciMeasure (by omega),
      oneYrMort_ex1BalducciMeasure (by omega)]
    have hpos : (0 : ℝ) < 100 - (k : ℝ) := by
      have : (k : ℝ) < 10 := by exact_mod_cast hk10
      linarith
    field_simp [hpos.ne']

/-- Closed-form second moment $\mathbb{E}[T_0^2 \mathbbm{1}_{\{T_0 < 10\}}]$ for the linear survival
table under `ex1BalducciMeasure`. -/
theorem ex1_prop2_m2 :
    ∫ ω, (Set.Ico (0 : ℝ) 10).indicator (fun t ↦ t ^ 2)
        (futureLifetime id 0 ω) ∂(condAtAge ex1BalducciMeasure id 0) =
      -90 + 2 * ∑ k ∈ Finset.range 10,
        ((100 - (k : ℝ)) * (99 - (k : ℝ)) / 100) *
          (1 + (99 - 2 * (k : ℝ)) * Real.log ((99 - (k : ℝ)) / (100 - (k : ℝ)))) := by
  obtain ⟨hBal, hx, _, _, _, hkp⟩ := ex1BalducciMeasure_joint_hypotheses
  have h := expectation_futureLifetime_sq_balducci hBal hx (l := 0) (n := 10)
    (fun k hk ↦ (hkp k hk).1) (fun k hk ↦ (hkp k hk).2)
  simp only [Nat.cast_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_sub, Nat.Ico_zero_eq_range, Nat.cast_ofNat] at h
  rw [h, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
    condSurvival_ex1BalducciMeasure_nat, ex1SurvivalTable_of_le (by omega)]
  congr 1
  · norm_num
  · congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk10 : k < 10 := Finset.mem_range.mp hk
    rw [ex1_condSurvival_succ (by omega), oneYrSurv_ex1BalducciMeasure (by omega),
      oneYrMort_ex1BalducciMeasure (by omega)]
    have hpos : (0 : ℝ) < 100 - (k : ℝ) := by
      have : (k : ℝ) < 10 := by exact_mod_cast hk10
      linarith
    field_simp [hpos.ne']
    ring

/-- Closed-form first moment of $T_0 \nu^{T_0}$ over $[0, 10)$ for the linear survival table at
interest rate $i = 1 / 20$. -/
theorem ex1_prop3_m1 :
    ∫ ω, (Set.Ico (0 : ℝ) 10).indicator (fun t ↦ t * discountFactor (1 / 20) ^ t)
        (futureLifetime id 0 ω) ∂(condAtAge ex1BalducciMeasure id 0) =
      -9 * (20 / 21 : ℝ) ^ 10 -
        (1 / 20 : ℝ) * ∑ k ∈ Finset.range 10,
          ((100 - (k : ℝ)) * (99 - (k : ℝ)) / 100) * (20 / 21 : ℝ) ^ (k + 1) -
        ∑ k ∈ Finset.range 10,
          (1 - Real.log (21 / 20) * (2 * (k : ℝ) - 99)) *
            ((100 - (k : ℝ)) * (99 - (k : ℝ)) / 100) *
            (20 / 21 : ℝ) ^ (2 * (k : ℝ) - 99) *
            (Real.cauchyExpIntegral (Real.log (21 / 20) * ((k : ℝ) - 99)) -
              Real.cauchyExpIntegral (Real.log (21 / 20) * ((k : ℝ) - 100))) := by
  obtain ⟨hBal, hx, ⟨hi, hi0, _⟩, _, _, hkp⟩ := ex1BalducciMeasure_joint_hypotheses
  have h := expectation_futureLifetime_mul_discountFactor_balducci hBal hx hi hi0 (l := 0) (n := 10)
    (fun k hk ↦ (hkp k hk).1) (fun k hk ↦ (hkp k hk).2)
  simp only [Nat.cast_zero, mul_zero, pow_zero, mul_one, zero_add, zero_sub,
    Nat.Ico_zero_eq_range, Nat.cast_ofNat] at h
  rw [h, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
    condSurvival_ex1BalducciMeasure_nat, ex1SurvivalTable_of_le (by omega),
    discountFactor_one_twentieth]
  congr 1
  · congr 1
    · norm_num
    · congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk10 : k < 10 := Finset.mem_range.mp hk
      rw [ex1_condSurvival_succ_div_mort (by omega)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk10 : k < 10 := Finset.mem_range.mp hk
    rw [ex1_one_add_k_sub_inv_mort (by omega), ex1_condSurvival_succ_div_mort (by omega),
      ex1_balducciEiDiff_eq (by omega), forceOfInterest_one_twentieth]

/-- Closed-form second moment of $T_0 \nu^{T_0}$ over $[0, 10)$ for the linear survival table at
interest rate $i = 1 / 20$. -/
theorem ex1_prop3_m2 :
    ∫ ω, (Set.Ico (0 : ℝ) 10).indicator (fun t ↦ (t * discountFactor (1 / 20) ^ t) ^ 2)
        (futureLifetime id 0 ω) ∂(condAtAge ex1BalducciMeasure id 0) =
      -90 * (20 / 21 : ℝ) ^ 20 +
        ∑ k ∈ Finset.range 10, ((99 - (k : ℝ)) / 100) *
          (increasingMomentI1 ex1BalducciMeasure id (1 / 20) 0 k +
            increasingMomentI2 ex1BalducciMeasure id (1 / 20) 0 k) := by
  obtain ⟨hBal, hx, ⟨hi, hi0, _⟩, _, _, hkp⟩ := ex1BalducciMeasure_joint_hypotheses
  have h := expectation_futureLifetime_mul_discountFactor_sq_balducci hBal hx hi hi0 (l := 0)
    (n := 10) (fun k hk ↦ (hkp k hk).1) (fun k hk ↦ (hkp k hk).2)
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    pow_zero, zero_mul, zero_add, zero_sub, Nat.Ico_zero_eq_range, Nat.cast_ofNat] at h
  rw [h, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
    condSurvival_ex1BalducciMeasure_nat, ex1SurvivalTable_of_le (by omega),
    discountFactor_one_twentieth]
  congr 1
  · norm_num
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk10 : k < 10 := Finset.mem_range.mp hk
    rw [ex1_condSurvival_succ (by omega)]

/-- Closed-form first moment of $\lfloor T_0 + 1 \rfloor \nu^{T_0}$ over $[0, 10)$ for the linear
survival table at interest rate $i = 1 / 20$. -/
theorem ex1_prop4_m1 :
    ∫ ω, (Set.Ico (0 : ℝ) 10).indicator
          (fun t ↦ (⌊t + 1⌋₊ : ℝ) * discountFactor (1 / 20) ^ t)
        (futureLifetime id 0 ω) ∂(condAtAge ex1BalducciMeasure id 0) =
      ∑ k ∈ Finset.range 10,
          ((120 - (k : ℝ)) / 2100) * ((k : ℝ) + 1) * (20 / 21 : ℝ) ^ k +
        Real.log (21 / 20) * ∑ k ∈ Finset.range 10,
          ((100 - (k : ℝ)) * (99 - (k : ℝ)) / 100) * ((k : ℝ) + 1) *
            (20 / 21 : ℝ) ^ (2 * (k : ℝ) - 99) *
            (Real.cauchyExpIntegral (Real.log (21 / 20) * ((k : ℝ) - 99)) -
              Real.cauchyExpIntegral (Real.log (21 / 20) * ((k : ℝ) - 100))) := by
  obtain ⟨hBal, hx, ⟨hi, _, _⟩, _, _, hkp⟩ :=
    ex1BalducciMeasure_joint_hypotheses
  have h := expectation_floor_add_one_mul_discountFactor_pow_balducci hBal hx hi (l := 0) (m := 1)
    (n := 10) (fun k hk ↦ (hkp k hk).1) (fun k hk ↦ (hkp k hk).2)
  simp only [pow_one, Nat.cast_zero, zero_add, one_mul, Nat.cast_one, mul_one,
    Nat.Ico_zero_eq_range, Nat.cast_ofNat] at h
  rw [h, forceOfInterest_one_twentieth]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk10 : k < 10 := Finset.mem_range.mp hk
    rw [condSurvival_ex1BalducciMeasure_nat, ex1SurvivalTable_of_le (by omega),
      oneYrSurv_ex1BalducciMeasure (by omega), discountFactor_one_twentieth]
    have hpos : (0 : ℝ) < 100 - (k : ℝ) := by
      have : (k : ℝ) < 10 := by exact_mod_cast hk10
      linarith
    field_simp [hpos.ne']
    ring
  · congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk10 : k < 10 := Finset.mem_range.mp hk
    rw [ex1_one_add_k_sub_inv_mort (by omega), ex1_condSurvival_succ (by omega),
      oneYrMort_ex1BalducciMeasure (by omega), ex1_balducciEiDiff_eq (by omega),
      discountFactor_one_twentieth]
    have hpos : (0 : ℝ) < 100 - (k : ℝ) := by
      have : (k : ℝ) < 10 := by exact_mod_cast hk10
      linarith
    field_simp [hpos.ne']

/-- Closed-form second moment of $\lfloor T_0 + 1 \rfloor \nu^{T_0}$ over $[0, 10)$ for the
linear survival table at interest rate $i = 1 / 20$. -/
theorem ex1_prop4_m2 :
    ∫ ω, (Set.Ico (0 : ℝ) 10).indicator
          (fun t ↦ ((⌊t + 1⌋₊ : ℝ) * discountFactor (1 / 20) ^ t) ^ 2)
        (futureLifetime id 0 ω) ∂(condAtAge ex1BalducciMeasure id 0) =
      ∑ k ∈ Finset.range 10,
          ((4500 - 41 * (k : ℝ)) / 44100) * ((k : ℝ) + 1) ^ 2 * (20 / 21 : ℝ) ^ (2 * k) +
        2 * Real.log (21 / 20) * ∑ k ∈ Finset.range 10,
          ((100 - (k : ℝ)) * (99 - (k : ℝ)) / 100) * ((k : ℝ) + 1) ^ 2 *
            (20 / 21 : ℝ) ^ (2 * (2 * (k : ℝ) - 99)) *
            (Real.cauchyExpIntegral (2 * Real.log (21 / 20) * ((k : ℝ) - 99)) -
              Real.cauchyExpIntegral (2 * Real.log (21 / 20) * ((k : ℝ) - 100))) := by
  obtain ⟨hBal, hx, ⟨hi, _, _⟩, _, _, hkp⟩ :=
    ex1BalducciMeasure_joint_hypotheses
  have h := expectation_floor_add_one_mul_discountFactor_pow_balducci hBal hx hi (l := 0) (m := 2)
    (n := 10) (fun k hk ↦ (hkp k hk).1) (fun k hk ↦ (hkp k hk).2)
  simp only [Nat.cast_zero, zero_add, Nat.cast_ofNat, Nat.Ico_zero_eq_range] at h
  rw [h, forceOfInterest_one_twentieth]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk10 : k < 10 := Finset.mem_range.mp hk
    rw [condSurvival_ex1BalducciMeasure_nat, ex1SurvivalTable_of_le (by omega),
      oneYrSurv_ex1BalducciMeasure (by omega), discountFactor_one_twentieth]
    have hpos : (0 : ℝ) < 100 - (k : ℝ) := by
      have : (k : ℝ) < 10 := by exact_mod_cast hk10
      linarith
    field_simp [hpos.ne']
    ring
  · rw [show Real.log (21 / 20) * 2 = 2 * Real.log (21 / 20) by ring]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk10 : k < 10 := Finset.mem_range.mp hk
    rw [ex1_one_add_k_sub_inv_mort (by omega), ex1_condSurvival_succ (by omega),
      oneYrMort_ex1BalducciMeasure (by omega), ex1_balducciEiDiff_eq (by omega),
      discountFactor_one_twentieth]
    have hpos : (0 : ℝ) < 100 - (k : ℝ) := by
      have : (k : ℝ) < 10 := by exact_mod_cast hk10
      linarith
    field_simp [hpos.ne']

private lemma ex1_subannual_weight_zero {k : ℕ} (hk : k < 99) :
    (1 / 2 : ℝ) * (condSurvival ex1BalducciMeasure id 0 ((k : ℝ) + 1) *
        oneYrMort ex1BalducciMeasure id k /
      ((oneYrSurv ex1BalducciMeasure id k + 0 / 2 * oneYrMort ex1BalducciMeasure id k) *
        (oneYrSurv ex1BalducciMeasure id k + (0 + 1) / 2 * oneYrMort ex1BalducciMeasure id k))) =
      (1 / 100 : ℝ) * ((100 - (k : ℝ)) / (199 - 2 * (k : ℝ))) := by
  rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    condSurvival_ex1BalducciMeasure_nat, ex1SurvivalTable_of_le (by omega),
    oneYrSurv_ex1BalducciMeasure (by omega), oneYrMort_ex1BalducciMeasure (by omega)]
  have h1 : (0 : ℝ) < 100 - (k : ℝ) := by
    have : (k : ℝ) < 99 := by exact_mod_cast hk
    linarith
  have h2 : (0 : ℝ) < 99 - (k : ℝ) := by
    have : (k : ℝ) < 99 := by exact_mod_cast hk
    linarith
  have h3 : (0 : ℝ) < 199 - 2 * (k : ℝ) := by linarith
  have hden : (99 - (k : ℝ)) / (100 - (k : ℝ)) + (0 + 1) / 2 * (1 / (100 - (k : ℝ))) =
      (199 - 2 * (k : ℝ)) / (2 * (100 - (k : ℝ))) := by
    field_simp [h1.ne']
    ring
  rw [zero_div, zero_mul, add_zero, hden]
  push_cast
  field_simp [h1.ne', h2.ne', h3.ne']
  ring

private lemma ex1_subannual_weight_one {k : ℕ} (hk : k < 99) :
    (1 / 2 : ℝ) * (condSurvival ex1BalducciMeasure id 0 ((k : ℝ) + 1) *
        oneYrMort ex1BalducciMeasure id k /
      ((oneYrSurv ex1BalducciMeasure id k + 1 / 2 * oneYrMort ex1BalducciMeasure id k) *
        (oneYrSurv ex1BalducciMeasure id k + (1 + 1) / 2 * oneYrMort ex1BalducciMeasure id k))) =
      (1 / 100 : ℝ) * ((99 - (k : ℝ)) / (199 - 2 * (k : ℝ))) := by
  rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    condSurvival_ex1BalducciMeasure_nat, ex1SurvivalTable_of_le (by omega),
    oneYrSurv_ex1BalducciMeasure (by omega), oneYrMort_ex1BalducciMeasure (by omega)]
  have h1 : (0 : ℝ) < 100 - (k : ℝ) := by
    have : (k : ℝ) < 99 := by exact_mod_cast hk
    linarith
  have h3 : (0 : ℝ) < 199 - 2 * (k : ℝ) := by
    have : (k : ℝ) < 99 := by exact_mod_cast hk
    linarith
  have hden1 : (99 - (k : ℝ)) / (100 - (k : ℝ)) + 1 / 2 * (1 / (100 - (k : ℝ))) =
      (199 - 2 * (k : ℝ)) / (2 * (100 - (k : ℝ))) := by
    field_simp [h1.ne']
    ring
  have hden2 : (99 - (k : ℝ)) / (100 - (k : ℝ)) + (1 + 1) / 2 * (1 / (100 - (k : ℝ))) = 1 := by
    field_simp [h1.ne']
    ring
  rw [hden1, hden2, mul_one]
  push_cast
  field_simp [h1.ne', h3.ne']
  ring

/-- Closed-form first moment of the semiannually payable discount factor
$\nu^{(\lfloor 2 T_0 \rfloor + 1) / 2}$ over $[0, 10)$ for the linear survival table at interest
rate $i = 1 / 20$. -/
theorem ex1_prop5_m1 :
    ∫ ω, (Set.Ico (0 : ℝ) 10).indicator
          (fun t ↦ discountFactor (1 / 20) ^ (((⌊t * 2⌋₊ : ℝ) + 1) / 2))
        (futureLifetime id 0 ω) ∂(condAtAge ex1BalducciMeasure id 0) =
      (1 / 100 : ℝ) * ∑ k ∈ Finset.range 10,
        ((100 - (k : ℝ)) / (199 - 2 * (k : ℝ)) * (20 / 21 : ℝ) ^ ((k : ℝ) + 1 / 2) +
          (99 - (k : ℝ)) / (199 - 2 * (k : ℝ)) * (20 / 21 : ℝ) ^ (k + 1)) := by
  obtain ⟨hBal, hx, ⟨hi, _, _⟩, _, ⟨hn, hj, _⟩, hkp⟩ := ex1BalducciMeasure_joint_hypotheses
  have h := expectation_subannual_discountFactor_pow_balducci_of_zero hBal hx hi hj hn
    (fun k hk ↦ (hkp k hk).1) 1
  simp only [Nat.cast_zero, Nat.cast_ofNat, zero_add, add_zero, Nat.cast_one, mul_one,
    Nat.Ico_zero_eq_range] at h
  rw [h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk10 : k < 10 := Finset.mem_range.mp hk
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, zero_add, Nat.cast_one]
  rw [show ((k : ℝ) + 1 / 2) = (k : ℝ) + 1 / 2 by rfl,
    show ((k : ℝ) + (1 + 1) / 2) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, discountFactor_one_twentieth]
  have h0 := ex1_subannual_weight_zero (by omega : k < 99)
  have h1 := ex1_subannual_weight_one (by omega : k < 99)
  have h0' : (20 / 21 : ℝ) ^ ((k : ℝ) + 1 / 2) *
      (1 / 2 * (condSurvival ex1BalducciMeasure id 0 ((k : ℝ) + 1) *
        oneYrMort ex1BalducciMeasure id k /
        ((oneYrSurv ex1BalducciMeasure id k + 0 / 2 * oneYrMort ex1BalducciMeasure id k) *
          (oneYrSurv ex1BalducciMeasure id k + (0 + 1) / 2 * oneYrMort ex1BalducciMeasure id k)))) =
      1 / 100 * ((100 - (k : ℝ)) / (199 - 2 * (k : ℝ)) * (20 / 21 : ℝ) ^ ((k : ℝ) + 1 / 2)) := by
    rw [h0]; ring
  have h1' : (20 / 21 : ℝ) ^ (k + 1) *
      (1 / 2 * (condSurvival ex1BalducciMeasure id 0 ((k : ℝ) + 1) *
        oneYrMort ex1BalducciMeasure id k /
        ((oneYrSurv ex1BalducciMeasure id k + 1 / 2 * oneYrMort ex1BalducciMeasure id k) *
          (oneYrSurv ex1BalducciMeasure id k + (1 + 1) / 2 * oneYrMort ex1BalducciMeasure id k)))) =
      1 / 100 * ((99 - (k : ℝ)) / (199 - 2 * (k : ℝ)) * (20 / 21 : ℝ) ^ (k + 1)) := by
    rw [h1]; ring
  nlinarith

/-- Closed-form second moment of the semiannually payable discount factor
$\nu^{(\lfloor 2 T_0 \rfloor + 1) / 2}$ over $[0, 10)$ for the linear survival table at interest
rate $i = 1 / 20$. -/
theorem ex1_prop5_m2 :
    ∫ ω, (Set.Ico (0 : ℝ) 10).indicator
          (fun t ↦ discountFactor (1 / 20) ^ ((⌊t * 2⌋₊ : ℝ) + 1))
        (futureLifetime id 0 ω) ∂(condAtAge ex1BalducciMeasure id 0) =
      (1 / 100 : ℝ) * ∑ k ∈ Finset.range 10,
        ((100 - (k : ℝ)) / (199 - 2 * (k : ℝ)) * (20 / 21 : ℝ) ^ (2 * k + 1) +
          (99 - (k : ℝ)) / (199 - 2 * (k : ℝ)) * (20 / 21 : ℝ) ^ (2 * k + 2)) := by
  obtain ⟨hBal, hx, ⟨hi, _, _⟩, _, ⟨hn, hj, _⟩, hkp⟩ := ex1BalducciMeasure_joint_hypotheses
  have h := expectation_subannual_discountFactor_pow_balducci_of_zero hBal hx hi hj hn
    (fun k hk ↦ (hkp k hk).1) 2
  simp only [Nat.cast_zero, Nat.cast_ofNat, zero_add, add_zero, Nat.Ico_zero_eq_range] at h
  have hlhs : (fun t : ℝ ↦ discountFactor (1 / 20) ^ ((⌊t * 2⌋₊ : ℝ) + 1)) =
      fun t ↦ discountFactor (1 / 20) ^ (((⌊t * 2⌋₊ : ℝ) + 1) / 2 * 2) := by
    ext t; ring_nf
  rw [hlhs, h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk10 : k < 10 := Finset.mem_range.mp hk
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, zero_add, Nat.cast_one]
  rw [show ((k : ℝ) + 1 / 2) * 2 = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
    show ((k : ℝ) + (1 + 1) / 2) * 2 = ((2 * k + 2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, Real.rpow_natCast, discountFactor_one_twentieth]
  have h0 := ex1_subannual_weight_zero (by omega : k < 99)
  have h1 := ex1_subannual_weight_one (by omega : k < 99)
  have h0' : (20 / 21 : ℝ) ^ (2 * k + 1) *
      (1 / 2 * (condSurvival ex1BalducciMeasure id 0 ((k : ℝ) + 1) *
        oneYrMort ex1BalducciMeasure id k /
        ((oneYrSurv ex1BalducciMeasure id k + 0 / 2 * oneYrMort ex1BalducciMeasure id k) *
          (oneYrSurv ex1BalducciMeasure id k + (0 + 1) / 2 * oneYrMort ex1BalducciMeasure id k)))) =
      1 / 100 * ((100 - (k : ℝ)) / (199 - 2 * (k : ℝ)) * (20 / 21 : ℝ) ^ (2 * k + 1)) := by
    rw [h0]; ring
  have h1' : (20 / 21 : ℝ) ^ (2 * k + 2) *
      (1 / 2 * (condSurvival ex1BalducciMeasure id 0 ((k : ℝ) + 1) *
        oneYrMort ex1BalducciMeasure id k /
        ((oneYrSurv ex1BalducciMeasure id k + 1 / 2 * oneYrMort ex1BalducciMeasure id k) *
          (oneYrSurv ex1BalducciMeasure id k + (1 + 1) / 2 * oneYrMort ex1BalducciMeasure id k)))) =
      1 / 100 * ((99 - (k : ℝ)) / (199 - 2 * (k : ℝ)) * (20 / 21 : ℝ) ^ (2 * k + 2)) := by
    rw [h1]; ring
  nlinarith

/-- Closed-form first moment of the semiannually increasing payoff
$\lfloor 2 T_0 + 1 \rfloor \nu^{T_0}$ over $[0, 10)$ for the linear survival table at interest
rate $i = 1 / 20$. -/
theorem ex1_prop6_m1 :
    ∫ ω, (Set.Ico (0 : ℝ) 10).indicator
          (fun t ↦ (⌊2 * t + 1⌋₊ : ℝ) * discountFactor (1 / 20) ^ t)
        (futureLifetime id 0 ω) ∂(condAtAge ex1BalducciMeasure id 0) =
      (∑ k ∈ Finset.range 10, ∑ d ∈ Finset.range 2,
          ((d : ℝ) + 2 * (k : ℝ) + 1) * ((99 - (k : ℝ)) / 100) *
            (20 / 21 : ℝ) ^ ((k : ℝ) + (d : ℝ) / 2) *
            (1 / (1 - (1 - (d : ℝ) / 2) / (100 - (k : ℝ))) -
              (20 / 21 : ℝ) ^ (1 / 2 : ℝ) /
                (1 - (1 - ((d : ℝ) + 1) / 2) / (100 - (k : ℝ))))) -
        Real.log (21 / 20) * ∑ k ∈ Finset.range 10, ∑ d ∈ Finset.range 2,
          ((d : ℝ) + 2 * (k : ℝ) + 1) * ((100 - (k : ℝ)) * (99 - (k : ℝ)) / 100) *
            (20 / 21 : ℝ) ^ (2 * (k : ℝ) - 99) *
            (Real.cauchyExpIntegral (-Real.log (21 / 20) * (99 - (k : ℝ) + ((d : ℝ) + 1) / 2)) -
              Real.cauchyExpIntegral (-Real.log (21 / 20) * (99 - (k : ℝ) + (d : ℝ) / 2))) := by
  obtain ⟨hBal, hx, ⟨hi, _, _⟩, _, ⟨hn, hj, _⟩, hkp⟩ := ex1BalducciMeasure_joint_hypotheses
  have h := expectation_subannual_increasing_discountFactor_pow_balducci_of_zero hBal hx hi hj hn
    (fun k hk ↦ (hkp k hk).1) (fun k hk ↦ (hkp k hk).2) 1
  simp only [pow_one, Nat.cast_zero, zero_add, add_zero, Nat.cast_one, mul_one, one_mul,
    Nat.cast_ofNat, Nat.Ico_zero_eq_range] at h
  rw [h, forceOfInterest_one_twentieth]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have hk10 : k < 10 := Finset.mem_range.mp hk
    rw [ex1_condSurvival_succ (by omega), oneYrMort_ex1BalducciMeasure (by omega),
      discountFactor_one_twentieth]
    simp only [mul_one_div]
  · congr 1
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have hk10 : k < 10 := Finset.mem_range.mp hk
    rw [ex1_one_add_k_sub_inv_mort (by omega), ex1_condSurvival_succ (by omega),
      oneYrMort_ex1BalducciMeasure (by omega), ex1_balducciSubEiDiff_eq (by omega),
      discountFactor_one_twentieth]
    simp only [Nat.cast_ofNat]
    have hpos : (0 : ℝ) < 100 - (k : ℝ) := by
      have : (k : ℝ) < 10 := by exact_mod_cast hk10
      linarith
    field_simp [hpos.ne']

/-- Closed-form second moment of the semiannually increasing payoff
$\lfloor 2 T_0 + 1 \rfloor \nu^{T_0}$ over $[0, 10)$ for the linear survival table at interest
rate $i = 1 / 20$. -/
theorem ex1_prop6_m2 :
    ∫ ω, (Set.Ico (0 : ℝ) 10).indicator
          (fun t ↦ ((⌊2 * t + 1⌋₊ : ℝ) * discountFactor (1 / 20) ^ t) ^ 2)
        (futureLifetime id 0 ω) ∂(condAtAge ex1BalducciMeasure id 0) =
      (∑ k ∈ Finset.range 10, ∑ d ∈ Finset.range 2,
          ((d : ℝ) + 2 * (k : ℝ) + 1) ^ 2 * ((99 - (k : ℝ)) / 100) *
            (20 / 21 : ℝ) ^ (2 * ((k : ℝ) + (d : ℝ) / 2)) *
            (1 / (1 - (1 - (d : ℝ) / 2) / (100 - (k : ℝ))) -
              (20 / 21 : ℝ) /
                (1 - (1 - ((d : ℝ) + 1) / 2) / (100 - (k : ℝ))))) -
        2 * Real.log (21 / 20) * ∑ k ∈ Finset.range 10, ∑ d ∈ Finset.range 2,
          ((d : ℝ) + 2 * (k : ℝ) + 1) ^ 2 * ((100 - (k : ℝ)) * (99 - (k : ℝ)) / 100) *
            (20 / 21 : ℝ) ^ (2 * (2 * (k : ℝ) - 99)) *
            (Real.cauchyExpIntegral
                (-(2 * Real.log (21 / 20)) * (99 - (k : ℝ) + ((d : ℝ) + 1) / 2)) -
              Real.cauchyExpIntegral
                (-(2 * Real.log (21 / 20)) * (99 - (k : ℝ) + (d : ℝ) / 2))) := by
  obtain ⟨hBal, hx, ⟨hi, _, _⟩, _, ⟨hn, hj, _⟩, hkp⟩ := ex1BalducciMeasure_joint_hypotheses
  have h := expectation_subannual_increasing_discountFactor_pow_balducci_of_zero hBal hx hi hj hn
    (fun k hk ↦ (hkp k hk).1) (fun k hk ↦ (hkp k hk).2) 2
  simp only [Nat.cast_zero, zero_add, add_zero, Nat.cast_ofNat, Nat.Ico_zero_eq_range] at h
  rw [h, forceOfInterest_one_twentieth]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have hk10 : k < 10 := Finset.mem_range.mp hk
    rw [ex1_condSurvival_succ (by omega), oneYrMort_ex1BalducciMeasure (by omega),
      discountFactor_one_twentieth]
    simp only [mul_one_div, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  · rw [show Real.log (21 / 20) * 2 = 2 * Real.log (21 / 20) by ring]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have hk10 : k < 10 := Finset.mem_range.mp hk
    rw [ex1_one_add_k_sub_inv_mort (by omega), ex1_condSurvival_succ (by omega),
      oneYrMort_ex1BalducciMeasure (by omega), ex1_balducciSubEiDiff_eq (by omega),
      discountFactor_one_twentieth]
    simp only [Nat.cast_ofNat]
    have hpos : (0 : ℝ) < 100 - (k : ℝ) := by
      have : (k : ℝ) < 10 := by exact_mod_cast hk10
      linarith
    field_simp [hpos.ne']

/-- On `[0, 10)` at interest rate `i = 1 / 20`, the net single premium under `ex1BalducciMeasure`
is at least that under `ex1UDDMeasure`. -/
theorem ex1_balducci_nsp_ge_udd :
    ∫ ω, (Set.Ico (0 : ℝ) 10).indicator (fun t ↦ discountFactor (1 / 20) ^ t)
        (futureLifetime id 0 ω) ∂(condAtAge ex1UDDMeasure id 0) ≤
      ∫ ω, (Set.Ico (0 : ℝ) 10).indicator (fun t ↦ discountFactor (1 / 20) ^ t)
        (futureLifetime id 0 ω) ∂(condAtAge ex1BalducciMeasure id 0) := by
  have hcont : Continuous (fun t : ℝ ↦ discountFactor (1 / 20) ^ t) :=
    continuous_const.rpow continuous_id (fun _ ↦ Or.inl (discountFactor_ne_zero (by norm_num)))
  have hbdd : ∃ C : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) 10, ‖discountFactor (1 / 20) ^ t‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (0 : ℝ) 10) hcont.continuousOn
    exact ⟨C, fun t ht ↦ hC t (Set.Ico_subset_Icc_self ht)⟩
  have hint_fn : ∀ (P : Measure ℝ) [IsFiniteMeasure P] [HasPDF id P volume],
      0 < lifetimeSurvival P id (0 : ℕ) →
      Integrable (fun ω ↦ (Set.Ico (0 : ℝ) 10).indicator
        (fun t ↦ discountFactor (1 / 20) ^ t) (futureLifetime id 0 ω)) (condAtAge P id 0) := by
    intro P _ _ hx
    have hprob : IsProbabilityMeasure (condAtAge P id 0) := isProbabilityMeasure_condAtAge hx
    obtain ⟨C, hC⟩ := hbdd
    refine Integrable.of_bound ((hcont.measurable.indicator measurableSet_Ico).comp_aemeasurable
      (aemeasurable_futureLifetime_condAtAge P id 0)).aestronglyMeasurable (max C 0)
      (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : futureLifetime id 0 ω ∈ Set.Ico (0 : ℝ) 10
    · rw [Set.indicator_of_mem hω]; exact (hC _ hω).trans (le_max_left C 0)
    · rw [Set.indicator_of_notMem hω, norm_zero]; exact le_max_right C 0
  have hx_udd : 0 < lifetimeSurvival ex1UDDMeasure id (0 : ℕ) := by
    rw [lifetimeSurvival_ex1UDDMeasure_nat, ex1SurvivalTable_apply]; norm_num
  have hx_bal := ex1BalducciMeasure_joint_hypotheses.2.1
  have hkp := ex1BalducciMeasure_joint_hypotheses.2.2.2.2.2
  have hudd := integral_condAtAge_indicator_Ico_eq_sum_udd isUDDInterpolated_ex1UDDMeasure 0 10
    hx_udd hcont.measurable.aestronglyMeasurable (by simpa using hint_fn ex1UDDMeasure hx_udd)
  have hbal := integral_condAtAge_indicator_Ico_eq_sum_balducci
    isBalducciInterpolated_ex1BalducciMeasure 0 10 hx_bal
    (fun k hk ↦ (hkp k (by simpa using hk)).1) hcont.measurable.aestronglyMeasurable
    (by simpa using hint_fn ex1BalducciMeasure hx_bal)
  simp only [Nat.cast_zero, zero_add, Nat.cast_ofNat] at hudd hbal
  rw [hudd, hbal]
  have hudd_eq : ∑ k ∈ Finset.Ico (0 : ℕ) 10, deferredOneYrMort ex1UDDMeasure id 0 k *
        ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1), discountFactor (1 / 20) ^ t =
      ∑ k ∈ Finset.Ico (0 : ℕ) 10, ∫ t in (k : ℝ)..((k : ℝ) + 1),
        uddYearDensity ex1BalducciMeasure id 0 k * discountFactor (1 / 20) ^ t := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmort : deferredOneYrMort ex1UDDMeasure id 0 k =
        uddYearDensity ex1BalducciMeasure id 0 k := by
      rw [uddYearDensity_def, deferredOneYrMort_def, deferredOneYrMort_def, condSurvival_def,
        condSurvival_def, condSurvival_def, condSurvival_def, zero_add, zero_add,
        show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by
          push_cast; ring,
        lifetimeSurvival_ex1UDDMeasure_nat, lifetimeSurvival_ex1UDDMeasure_nat,
        lifetimeSurvival_ex1UDDMeasure_nat, lifetimeSurvival_ex1BalducciMeasure_nat,
        lifetimeSurvival_ex1BalducciMeasure_nat, lifetimeSurvival_ex1BalducciMeasure_nat]
    rw [hmort, setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]
  have hbal_eq : ∑ k ∈ Finset.Ico (0 : ℕ) 10, ∫ t in Set.Ico (k : ℝ) ((k : ℝ) + 1),
        discountFactor (1 / 20) ^ t *
          (condSurvival ex1BalducciMeasure id 0 ((k : ℝ) + 1) *
            oneYrMort ex1BalducciMeasure id k /
            (1 - ((k : ℝ) + 1 - t) * oneYrMort ex1BalducciMeasure id k) ^ 2) =
      ∑ k ∈ Finset.Ico (0 : ℕ) 10, ∫ t in (k : ℝ)..((k : ℝ) + 1),
        balducciYearDensity ex1BalducciMeasure id 0 k t * discountFactor (1 / 20) ^ t := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [balducciYearDensity_def, zero_add, mul_comm]
  rw [hudd_eq, hbal_eq]
  exact sum_integral_discountFactor_balducci_ge_udd (by norm_num)
    (fun k hk ↦ by simpa [Nat.cast_zero] using (hkp k hk).1)

end ExampleOne

/-! ### Example 2: discrete Weibull survival table -/

section ExampleTwo

/-- Discrete Weibull survival table $S(k) = \exp(-(k / 50)^3)$ for all $k \in \mathbb{N}$. -/
noncomputable def ex2SurvivalTable (k : ℕ) : ℝ :=
  Real.exp (-((k : ℝ) / 50) ^ 3)

/-- Definitional expansion of `ex2SurvivalTable`. -/
theorem ex2SurvivalTable_def (k : ℕ) :
    ex2SurvivalTable k = Real.exp (-((k : ℝ) / 50) ^ 3) := by rfl

@[simp, grind =]
theorem ex2SurvivalTable_apply (k : ℕ) :
    ex2SurvivalTable k = Real.exp (-((k : ℝ) / 50) ^ 3) := by rfl

/-- `ex2SurvivalTable` satisfies all axioms of a discrete survival table. -/
theorem isDiscreteSurvivalTable_ex2SurvivalTable :
    IsDiscreteSurvivalTable ex2SurvivalTable := by
  rw [isDiscreteSurvivalTable_iff]
  refine ⟨by norm_num [ex2SurvivalTable_apply], fun a b hab ↦ ?_, fun k ↦ ?_, ?_⟩
  · simp only [ex2SurvivalTable_apply, Real.exp_le_exp, neg_le_neg_iff]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by norm_num)) 3
  · rw [ex2SurvivalTable_apply]
    exact (Real.exp_pos _).le
  · have hlin : Tendsto (fun k : ℕ ↦ ((k : ℝ) / 50)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 50))
    have hpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) / 50) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by omega : 3 ≠ 0)).comp hlin
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow)

/-- Balducci probability measure on `ℝ` realizing `ex2SurvivalTable`. -/
noncomputable def ex2BalducciMeasure : Measure ℝ :=
  balducciTableMeasure ex2SurvivalTable

/-- Definitional expansion of `ex2BalducciMeasure`. -/
theorem ex2BalducciMeasure_def :
    ex2BalducciMeasure = balducciTableMeasure ex2SurvivalTable := by rfl

/-- UDD probability measure on `ℝ` realizing `ex2SurvivalTable`. -/
noncomputable def ex2UDDMeasure : Measure ℝ :=
  uddTableMeasure ex2SurvivalTable

/-- Definitional expansion of `ex2UDDMeasure`. -/
theorem ex2UDDMeasure_def :
    ex2UDDMeasure = uddTableMeasure ex2SurvivalTable := by rfl

/-- `ex2BalducciMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureEx2BalducciMeasure :
    IsProbabilityMeasure ex2BalducciMeasure := by
  rw [ex2BalducciMeasure_def]
  exact isProbabilityMeasure_balducciTableMeasure isDiscreteSurvivalTable_ex2SurvivalTable

/-- Under `ex2BalducciMeasure`, the identity random variable has a Lebesgue density. -/
instance instHasPDFIdEx2BalducciMeasure :
    HasPDF id ex2BalducciMeasure volume := by
  rw [ex2BalducciMeasure_def]
  exact hasPDF_id_balducciTableMeasure ex2SurvivalTable

/-- `ex2BalducciMeasure` satisfies Balducci harmonic fractional-age interpolation on `(ℝ, id)`. -/
theorem isBalducciInterpolated_ex2BalducciMeasure :
    IsBalducciInterpolated ex2BalducciMeasure id := by
  rw [ex2BalducciMeasure_def]
  exact isBalducciInterpolated_balducciTableMeasure isDiscreteSurvivalTable_ex2SurvivalTable

/-- `ex2UDDMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureEx2UDDMeasure :
    IsProbabilityMeasure ex2UDDMeasure := by
  rw [ex2UDDMeasure_def]
  exact isProbabilityMeasure_uddTableMeasure isDiscreteSurvivalTable_ex2SurvivalTable

/-- Under `ex2UDDMeasure`, the identity random variable has a Lebesgue density. -/
instance instHasPDFIdEx2UDDMeasure :
    HasPDF id ex2UDDMeasure volume := by
  rw [ex2UDDMeasure_def]
  exact hasPDF_id_uddTableMeasure ex2SurvivalTable

/-- `ex2UDDMeasure` satisfies UDD fractional-age interpolation on `(ℝ, id)`. -/
theorem isUDDInterpolated_ex2UDDMeasure :
    IsUDDInterpolated ex2UDDMeasure id := by
  rw [ex2UDDMeasure_def]
  exact isUDDInterpolated_uddTableMeasure isDiscreteSurvivalTable_ex2SurvivalTable

/-- At integer ages `k : ℕ`, `lifetimeSurvival ex2BalducciMeasure id k` equals
`ex2SurvivalTable k`. -/
theorem lifetimeSurvival_ex2BalducciMeasure_nat (k : ℕ) :
    lifetimeSurvival ex2BalducciMeasure id k = ex2SurvivalTable k := by
  rw [ex2BalducciMeasure_def]
  exact lifetimeSurvival_balducciTableMeasure_nat isDiscreteSurvivalTable_ex2SurvivalTable k

private lemma lifetimeSurvival_ex2UDDMeasure_nat (k : ℕ) :
    lifetimeSurvival ex2UDDMeasure id k = ex2SurvivalTable k := by
  rw [ex2UDDMeasure_def]
  exact lifetimeSurvival_uddTableMeasure_nat isDiscreteSurvivalTable_ex2SurvivalTable k

/-- At integer durations `k : ℕ`, the conditional survival function from age `0` under
`ex2BalducciMeasure` equals `ex2SurvivalTable k`. -/
theorem condSurvival_ex2BalducciMeasure_nat (k : ℕ) :
    condSurvival ex2BalducciMeasure id 0 k = ex2SurvivalTable k := by
  rw [condSurvival_def, zero_add, lifetimeSurvival_ex2BalducciMeasure_nat,
    show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, lifetimeSurvival_ex2BalducciMeasure_nat,
    ex2SurvivalTable_apply]
  norm_num

/-- Exact one-year survival probability `p_k = exp((k / 50)^3 - ((k + 1) / 50)^3)` for all
`k : ℕ` under `ex2BalducciMeasure`. -/
theorem oneYrSurv_ex2BalducciMeasure (k : ℕ) :
    oneYrSurv ex2BalducciMeasure id k =
      Real.exp (((k : ℝ) / 50) ^ 3 - (((k : ℝ) + 1) / 50) ^ 3) := by
  rw [oneYrSurv_eq_div, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    lifetimeSurvival_ex2BalducciMeasure_nat, lifetimeSurvival_ex2BalducciMeasure_nat,
    ex2SurvivalTable_apply, ex2SurvivalTable_apply, ← Real.exp_sub]
  push_cast
  ring_nf

/-- For every `k : ℕ`, the one-year survival probability under `ex2BalducciMeasure` is strictly
positive. -/
theorem oneYrSurv_ex2BalducciMeasure_pos (k : ℕ) :
    0 < oneYrSurv ex2BalducciMeasure id k := by
  rw [oneYrSurv_ex2BalducciMeasure]
  exact Real.exp_pos _

/-- For every `k : ℕ`, the one-year mortality probability under `ex2BalducciMeasure` is strictly
positive. -/
theorem oneYrMort_ex2BalducciMeasure_pos (k : ℕ) :
    0 < oneYrMort ex2BalducciMeasure id k := by
  rw [oneYrMort_def, sub_pos, oneYrSurv_ex2BalducciMeasure, Real.exp_lt_one_iff, sub_neg]
  exact pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)

/-- Joint verification of the standing and local hypotheses of the annual and sub-annual Balducci
moment formulas on `ex2BalducciMeasure` for `x = 0`, `l = 1`, `i = 1 / 20`, `j = 12`, `n₁ = 2`,
and arbitrary `n ≥ 1`, `m ≥ 1`. -/
theorem ex2BalducciMeasure_joint_hypotheses (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    IsBalducciInterpolated ex2BalducciMeasure id ∧
      0 < lifetimeSurvival ex2BalducciMeasure id (0 : ℕ) ∧
      (-1 < (1 / 20 : ℝ) ∧ (1 / 20 : ℝ) ≠ 0 ∧ 0 < (1 / 20 : ℝ)) ∧
      1 ≤ m ∧ 1 ≤ n ∧
      (1 ≤ (12 : ℕ) ∧ (2 : ℕ) < 12) ∧
      (∀ k : ℕ,
        0 < oneYrSurv ex2BalducciMeasure id ((0 : ℕ) + k) ∧
          0 < oneYrMort ex2BalducciMeasure id ((0 : ℕ) + k)) := by
  refine ⟨isBalducciInterpolated_ex2BalducciMeasure, ?_, ⟨by norm_num, by norm_num, by norm_num⟩,
    hm, hn, ⟨by omega, by omega⟩, fun k ↦ ?_⟩
  · rw [lifetimeSurvival_ex2BalducciMeasure_nat, ex2SurvivalTable_apply]
    norm_num
  · rw [Nat.cast_zero, zero_add]
    exact ⟨oneYrSurv_ex2BalducciMeasure_pos k, oneYrMort_ex2BalducciMeasure_pos k⟩

/-- Infinite-horizon convergence of the cohort survival ratio $(l_1 - l_{1 + n}) / l_0$ to
$\exp(-0.000008) = \exp(-(1 / 50)^3)$ for any nonzero initial cohort $l_0 \ne 0$. -/
theorem ex2_zero_moment_cohort_tendsto {l₀ : ℝ} (hl₀ : l₀ ≠ 0) :
    Tendsto
      (fun n : ℕ ↦
        (expectedSurvivors ex2BalducciMeasure id l₀ 1 -
          expectedSurvivors ex2BalducciMeasure id l₀ (1 + n)) /
          expectedSurvivors ex2BalducciMeasure id l₀ 0)
      atTop (𝓝 (Real.exp (-0.000008))) := by
  have hpow : ((1 : ℝ) / 50) ^ 3 = 0.000008 := by norm_num
  have ht := (isDiscreteSurvivalTable_iff.mp isDiscreteSurvivalTable_ex2SurvivalTable).2.2.2
  have hadd : (fun n : ℕ ↦ ex2SurvivalTable (1 + n)) = fun n ↦ ex2SurvivalTable (n + 1) := by
    ext n
    rw [Nat.add_comm]
  have hsub : Tendsto (fun n : ℕ ↦ ex2SurvivalTable 1 - ex2SurvivalTable (1 + n)) atTop
      (𝓝 (ex2SurvivalTable 1 - 0)) :=
    tendsto_const_nhds.sub (hadd ▸ ht.comp (tendsto_add_atTop_nat 1))
  rw [sub_zero] at hsub
  have hlim : ex2SurvivalTable 1 = Real.exp (-0.000008) := by
    rw [ex2SurvivalTable_apply, Nat.cast_one, hpow]
  rw [← hlim]
  refine hsub.congr fun n ↦ ?_
  rw [expectedSurvivors_def, expectedSurvivors_def, expectedSurvivors_def,
    show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num,
    show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
    show ((1 : ℕ) : ℝ) + (n : ℝ) = ((1 + n : ℕ) : ℝ) by push_cast; ring,
    lifetimeSurvival_ex2BalducciMeasure_nat, lifetimeSurvival_ex2BalducciMeasure_nat,
    lifetimeSurvival_ex2BalducciMeasure_nat, ex2SurvivalTable_apply (k := 0)]
  rw [Nat.cast_zero, zero_div, show (0 : ℝ) ^ 3 = 0 by norm_num, neg_zero, Real.exp_zero, mul_one]
  field_simp [hl₀]

/-- Infinite-horizon convergence of $\mathbb{E}[\mathbbm{1}_{\{1 \le T_0 < 1 + n\}}]$ to
$\exp(-(1 / 50)^3)$ under `ex2BalducciMeasure`. -/
theorem ex2_zero_moment_tendsto :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, (Set.Ico (1 : ℝ) ((1 : ℝ) + n)).indicator (fun _ ↦ (1 : ℝ))
          (futureLifetime id 0 ω) ∂(condAtAge ex2BalducciMeasure id 0))
      atTop (𝓝 (Real.exp (-((1 : ℝ) / 50) ^ 3))) := by
  have hcoh := ex2_zero_moment_cohort_tendsto (l₀ := 1) one_ne_zero
  rw [show (-0.000008 : ℝ) = -((1 : ℝ) / 50) ^ 3 by norm_num] at hcoh
  refine hcoh.congr fun n ↦ ?_
  have h := expectation_indicator_futureLifetime_eq_cohort (P := ex2BalducciMeasure) (X := id)
    (x := 0) (l := 1) (n := n) (l₀ := 1) one_ne_zero
  simp only [Nat.cast_zero, Nat.cast_one, zero_add] at h
  exact h.symm

/-- Infinite-horizon convergence ($n \to \infty$) of the discounted $m$-th moment formula for
$\nu^{T_0}$ deferred by $l = 1$ year at interest rate $i = 1 / 20$ under `ex2BalducciMeasure`,
valid for all $m \in \mathbb{N}$ (in particular $m = 1, 2$). -/
theorem ex2_prop1_tendsto (m : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        discountFactor (1 / 20) ^ (m * 1) * condSurvival ex2BalducciMeasure id 0 1 -
          discountFactor (1 / 20) ^ (m * (1 + n)) *
            condSurvival ex2BalducciMeasure id 0 (1 + n) +
          (m : ℝ) * forceOfInterest (1 / 20) * ∑ k ∈ Finset.Ico (1 : ℕ) (1 + n),
            discountFactor (1 / 20) ^
                ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort ex2BalducciMeasure id ((0 : ℕ) + k))) *
              (condSurvival ex2BalducciMeasure id 0 ((k : ℝ) + 1) /
                oneYrMort ex2BalducciMeasure id ((0 : ℕ) + k)) *
              balducciEiDiff ex2BalducciMeasure id 0 k ((m : ℝ) * forceOfInterest (1 / 20)))
      atTop
      (𝓝 (∫ ω, (Set.Ici (1 : ℝ)).indicator
        (fun t ↦ discountFactor (1 / 20) ^ ((m : ℝ) * t)) (futureLifetime id 0 ω)
        ∂(condAtAge ex2BalducciMeasure id 0))) := by
  obtain ⟨hBal, hx, ⟨_, _, hiPos⟩, _, _, _, hkp⟩ :=
    ex2BalducciMeasure_joint_hypotheses 1 1 le_rfl le_rfl
  simpa only [Nat.cast_zero, Nat.cast_one] using
    tendsto_expectation_discountFactor_pow_balducci_of_pos (x := 0) (l := 1) (m := m) hBal hx
      hiPos (fun k _ ↦ (hkp k).1) (fun k _ ↦ (hkp k).2)

/-- Infinite-horizon convergence ($n \to \infty$) of the monthly ($j = 12$) discounted $m$-th moment
formula for $\nu^{(\lfloor 12 T_0 \rfloor + 1) / 12}$ with deferment $l = 1$ year and $n_1 = 2$
months ($1 + 2 / 12 = 7 / 6$ years) at interest rate $i = 1 / 20$ under `ex2BalducciMeasure`,
valid for all $m \in \mathbb{N}$ (in particular $m = 1, 2$). -/
theorem ex2_prop5_tendsto (m : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        ((1 : ℝ) / 12) * ∑ d ∈ Finset.Ico (2 : ℕ) 12,
          discountFactor (1 / 20) ^ (((1 : ℝ) + ((d : ℝ) + 1) / 12) * (m : ℝ)) *
            (condSurvival ex2BalducciMeasure id 0 ((1 : ℝ) + 1) *
              oneYrMort ex2BalducciMeasure id ((0 : ℕ) + 1) /
              ((oneYrSurv ex2BalducciMeasure id ((0 : ℕ) + 1) +
                  (d : ℝ) / 12 * oneYrMort ex2BalducciMeasure id ((0 : ℕ) + 1)) *
                (oneYrSurv ex2BalducciMeasure id ((0 : ℕ) + 1) +
                  ((d : ℝ) + 1) / 12 * oneYrMort ex2BalducciMeasure id ((0 : ℕ) + 1)))) +
        ((1 : ℝ) / 12) * ∑ k ∈ Finset.Ico (1 + 1 : ℕ) (n + 1), ∑ d ∈ Finset.range 12,
          discountFactor (1 / 20) ^ (((k : ℝ) + ((d : ℝ) + 1) / 12) * (m : ℝ)) *
            (condSurvival ex2BalducciMeasure id 0 ((k : ℝ) + 1) *
              oneYrMort ex2BalducciMeasure id ((0 : ℕ) + k) /
              ((oneYrSurv ex2BalducciMeasure id ((0 : ℕ) + k) +
                  (d : ℝ) / 12 * oneYrMort ex2BalducciMeasure id ((0 : ℕ) + k)) *
                (oneYrSurv ex2BalducciMeasure id ((0 : ℕ) + k) +
                  ((d : ℝ) + 1) / 12 * oneYrMort ex2BalducciMeasure id ((0 : ℕ) + k)))) +
        (discountFactor (1 / 20) ^ ((n + 1) * m) / 12) *
          condSurvival ex2BalducciMeasure id 0 ((n + 1 : ℕ) + 1) *
          oneYrMort ex2BalducciMeasure id ((0 : ℕ) + (n + 1)) *
          ∑ d ∈ Finset.range 2,
            discountFactor (1 / 20) ^ ((((d : ℝ) + 1) / 12) * (m : ℝ)) /
              ((oneYrSurv ex2BalducciMeasure id ((0 : ℕ) + (n + 1)) +
                  (d : ℝ) / 12 * oneYrMort ex2BalducciMeasure id ((0 : ℕ) + (n + 1))) *
                (oneYrSurv ex2BalducciMeasure id ((0 : ℕ) + (n + 1)) +
                  ((d : ℝ) + 1) / 12 * oneYrMort ex2BalducciMeasure id ((0 : ℕ) + (n + 1)))))
      atTop
      (𝓝 (∫ ω, (Set.Ici ((1 : ℝ) + (2 : ℝ) / 12)).indicator
        (fun t ↦ discountFactor (1 / 20) ^ (((⌊t * 12⌋₊ : ℝ) + 1) / 12 * (m : ℝ)))
        (futureLifetime id 0 ω) ∂(condAtAge ex2BalducciMeasure id 0))) := by
  obtain ⟨hBal, hx, ⟨hi, _, hiPos⟩, _, _, ⟨hj, hn1⟩, hkp⟩ :=
    ex2BalducciMeasure_joint_hypotheses 1 1 le_rfl le_rfl
  have hint := integrable_condAtAge_indicator_Ici_subannual_discountFactor_pow
    (P := ex2BalducciMeasure) (X := id) (x := 0) hx (i := 1 / 20) hiPos.le 12 1 2 m
  simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using
    tendsto_expectation_subannual_discountFactor_pow_balducci hBal hx hi (j := 12) (l := 1)
      (n₁ := 2) hj hn1 (fun k _ ↦ (hkp k).1) m (by simpa using hint)

/-- Infinite-horizon convergence ($n \to \infty$) of the monthly ($j = 12$) increasing insurance
$m$-th moment formula for $\lfloor 12 T_0 + 1 \rfloor \nu^{T_0}$ with deferment $l = 1$ year and
$n_1 = 2$ months at interest rate $i = 1 / 20$ under `ex2BalducciMeasure`, valid for all
$m \in \mathbb{N}$ (in particular $m = 1, 2$). -/
theorem ex2_prop6_tendsto (m : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (∑ d ∈ Finset.Ico (2 : ℕ) 12,
          ((d : ℝ) + 12 * (1 : ℝ) + 1) ^ m * condSurvival ex2BalducciMeasure id 0 ((1 : ℝ) + 1) *
            discountFactor (1 / 20) ^ ((m : ℝ) * ((1 : ℝ) + (d : ℝ) / 12)) *
            (1 / (1 - (1 - (d : ℝ) / 12) * oneYrMort ex2BalducciMeasure id ((0 : ℕ) + 1)) -
              discountFactor (1 / 20) ^ ((m : ℝ) / 12) /
                (1 - (1 - ((d : ℝ) + 1) / 12) * oneYrMort ex2BalducciMeasure id ((0 : ℕ) + 1)))) +
        (∑ k ∈ Finset.Ico (1 + 1 : ℕ) (n + 1), ∑ d ∈ Finset.range 12,
          ((d : ℝ) + 12 * (k : ℝ) + 1) ^ m * condSurvival ex2BalducciMeasure id 0 ((k : ℝ) + 1) *
            discountFactor (1 / 20) ^ ((m : ℝ) * ((k : ℝ) + (d : ℝ) / 12)) *
            (1 / (1 - (1 - (d : ℝ) / 12) * oneYrMort ex2BalducciMeasure id ((0 : ℕ) + k)) -
              discountFactor (1 / 20) ^ ((m : ℝ) / 12) /
                (1 - (1 - ((d : ℝ) + 1) / 12) * oneYrMort ex2BalducciMeasure id ((0 : ℕ) + k)))) +
        condSurvival ex2BalducciMeasure id 0 ((n + 1 : ℕ) + 1) *
          discountFactor (1 / 20) ^ (m * (n + 1)) *
          (∑ d ∈ Finset.range 2,
            ((d : ℝ) + 12 * ((n + 1 : ℕ) : ℝ) + 1) ^ m *
              discountFactor (1 / 20) ^ ((m : ℝ) * ((d : ℝ) / 12)) *
              (1 / (1 - (1 - (d : ℝ) / 12) *
                  oneYrMort ex2BalducciMeasure id ((0 : ℕ) + (n + 1))) -
                discountFactor (1 / 20) ^ ((m : ℝ) / 12) /
                  (1 - (1 - ((d : ℝ) + 1) / 12) *
                    oneYrMort ex2BalducciMeasure id ((0 : ℕ) + (n + 1))))) -
        forceOfInterest (1 / 20) * (m : ℝ) * ∑ d ∈ Finset.Ico (2 : ℕ) 12,
          ((d : ℝ) + 12 * (1 : ℝ) + 1) ^ m * condSurvival ex2BalducciMeasure id 0 ((1 : ℝ) + 1) *
            (discountFactor (1 / 20) ^
                ((m : ℝ) * (1 + (1 : ℝ) - 1 / oneYrMort ex2BalducciMeasure id ((0 : ℕ) + 1))) /
              oneYrMort ex2BalducciMeasure id ((0 : ℕ) + 1) *
              balducciSubEiDiff ex2BalducciMeasure id 0 1
                ((m : ℝ) * forceOfInterest (1 / 20)) d 12) -
        forceOfInterest (1 / 20) * (m : ℝ) * ∑ k ∈ Finset.Ico (1 + 1 : ℕ) (n + 1),
          ∑ d ∈ Finset.range 12,
          ((d : ℝ) + 12 * (k : ℝ) + 1) ^ m * condSurvival ex2BalducciMeasure id 0 ((k : ℝ) + 1) *
            (discountFactor (1 / 20) ^
                ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort ex2BalducciMeasure id ((0 : ℕ) + k))) /
              oneYrMort ex2BalducciMeasure id ((0 : ℕ) + k) *
              balducciSubEiDiff ex2BalducciMeasure id 0 k
                ((m : ℝ) * forceOfInterest (1 / 20)) d 12) -
        forceOfInterest (1 / 20) * (m : ℝ) *
          condSurvival ex2BalducciMeasure id 0 ((n + 1 : ℕ) + 1) *
          (discountFactor (1 / 20) ^
              ((m : ℝ) * (1 + ((n + 1 : ℕ) : ℝ) -
                1 / oneYrMort ex2BalducciMeasure id ((0 : ℕ) + (n + 1)))) /
            oneYrMort ex2BalducciMeasure id ((0 : ℕ) + (n + 1))) *
          ∑ d ∈ Finset.range 2,
            ((d : ℝ) + 12 * ((n + 1 : ℕ) : ℝ) + 1) ^ m *
              balducciSubEiDiff ex2BalducciMeasure id 0 (n + 1)
                ((m : ℝ) * forceOfInterest (1 / 20)) d 12)
      atTop
      (𝓝 (∫ ω, (Set.Ici ((1 : ℝ) + (2 : ℝ) / 12)).indicator
        (fun t ↦ ((⌊12 * t + 1⌋₊ : ℝ) * discountFactor (1 / 20) ^ t) ^ m)
        (futureLifetime id 0 ω) ∂(condAtAge ex2BalducciMeasure id 0))) := by
  obtain ⟨hBal, hx, ⟨hi, _, hiPos⟩, _, _, ⟨hj, hn1⟩, hkp⟩ :=
    ex2BalducciMeasure_joint_hypotheses 1 1 le_rfl le_rfl
  have hint := integrable_condAtAge_indicator_Ici_subannual_increasing_discountFactor_pow
    (P := ex2BalducciMeasure) (X := id) (x := 0) hx (i := 1 / 20) hiPos 12 1 2 m
  simpa only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] using
    tendsto_expectation_subannual_increasing_discountFactor_pow_balducci hBal hx hi
      (j := 12) (l := 1) (n₁ := 2) hj hn1 (fun k _ ↦ (hkp k).1) (fun k _ ↦ (hkp k).2) m
      (by simpa using hint)

/-- Whole-life net single premium dominance for the discrete Weibull survival table at interest
rate `i = 1 / 20`: the expected present value of $\nu^{T_0}$ under `ex2BalducciMeasure` is at
least that under `ex2UDDMeasure`. -/
theorem ex2_balducci_nsp_ge_udd :
    ∫ ω, discountFactor (1 / 20) ^ futureLifetime id 0 ω
        ∂(condAtAge ex2UDDMeasure id 0) ≤
      ∫ ω, discountFactor (1 / 20) ^ futureLifetime id 0 ω
        ∂(condAtAge ex2BalducciMeasure id 0) := by
  have hcont : Continuous (fun t : ℝ ↦ discountFactor (1 / 20) ^ t) :=
    continuous_const.rpow continuous_id (fun _ ↦ Or.inl (discountFactor_ne_zero (by norm_num)))
  have hν_pos : 0 < discountFactor (1 / 20 : ℝ) := discountFactor_pos (by norm_num)
  have hν_le : discountFactor (1 / 20 : ℝ) ≤ 1 := by
    rw [discountFactor_def]; norm_num
  have hint_fn : ∀ (P : Measure ℝ) [IsFiniteMeasure P] [HasPDF id P volume],
      0 < lifetimeSurvival P id (0 : ℕ) →
      Integrable (fun ω ↦ discountFactor (1 / 20) ^ futureLifetime id 0 ω)
        (condAtAge P id 0) := by
    intro P _ _ hx
    have hprob : IsProbabilityMeasure (condAtAge P id 0) := isProbabilityMeasure_condAtAge hx
    refine (integrable_const (1 : ℝ)).mono'
      (hcont.measurable.comp_aemeasurable
        (aemeasurable_futureLifetime_condAtAge P id 0)).aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_futureLifetime_condAtAge P id 0] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hν_pos.le _)]
    exact Real.rpow_le_one hν_pos.le hν_le hω
  have hx_udd : 0 < lifetimeSurvival ex2UDDMeasure id (0 : ℕ) := by
    rw [lifetimeSurvival_ex2UDDMeasure_nat, ex2SurvivalTable_apply]; norm_num
  have hx_bal := (ex2BalducciMeasure_joint_hypotheses 1 1 le_rfl le_rfl).2.1
  have hkp := (ex2BalducciMeasure_joint_hypotheses 1 1 le_rfl le_rfl).2.2.2.2.2.2
  have hudd := integral_condAtAge_eq_integral_Ioi_udd isUDDInterpolated_ex2UDDMeasure hx_udd
    hcont.measurable.aestronglyMeasurable (hint_fn ex2UDDMeasure hx_udd)
  have hbal := integral_condAtAge_eq_integral_Ioi_balducci isBalducciInterpolated_ex2BalducciMeasure
    hx_bal (fun k ↦ by simpa using (hkp k).1) hcont.measurable.aestronglyMeasurable
    (hint_fn ex2BalducciMeasure hx_bal)
  simp only [Nat.cast_zero] at hudd hbal
  rw [hudd, hbal]
  have hae_not_nat : ∀ᵐ t ∂volume, t ∉ Set.range ((↑) : ℕ → ℝ) := by
    have hnull : volume (Set.range ((↑) : ℕ → ℝ)) = 0 := (Set.countable_range _).measure_zero _
    exact compl_mem_ae_iff.mpr hnull
  have hae_Ioo : ∀ᵐ t ∂volume,
      t ∈ Set.Ioi (0 : ℝ) → t ∈ Set.Ioo (⌊t⌋₊ : ℝ) ((⌊t⌋₊ : ℝ) + 1) := by
    filter_upwards [hae_not_nat] with t htn ht0
    have hle : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
    have hlt : (⌊t⌋₊ : ℝ) < t := lt_of_le_of_ne hle fun heq ↦ htn ⟨⌊t⌋₊, heq⟩
    exact ⟨hlt, Nat.lt_floor_add_one t⟩
  have hudd_ae : ∫ t in Set.Ioi (0 : ℝ),
        discountFactor (1 / 20) ^ t * condDensity ex2UDDMeasure id 0 t =
      ∫ t in Set.Ioi (0 : ℝ),
        uddYearDensity ex2BalducciMeasure id 0 ⌊t⌋₊ * discountFactor (1 / 20) ^ t := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [hae_Ioo] with t ht ht0
    have hmem := ht ht0
    have hs : t - (⌊t⌋₊ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hcd := condDensity_add_of_isUDDInterpolated isUDDInterpolated_ex2UDDMeasure 0 ⌊t⌋₊ hs
    rw [add_sub_cancel, Nat.cast_zero] at hcd
    have hmort : deferredOneYrMort ex2UDDMeasure id 0 ⌊t⌋₊ =
        uddYearDensity ex2BalducciMeasure id 0 ⌊t⌋₊ := by
      rw [uddYearDensity_def, deferredOneYrMort_def, deferredOneYrMort_def, condSurvival_def,
        condSurvival_def, condSurvival_def, condSurvival_def, zero_add, zero_add,
        show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, show (⌊t⌋₊ : ℝ) + 1 = ((⌊t⌋₊ + 1 : ℕ) : ℝ) by
          push_cast; ring,
        lifetimeSurvival_ex2UDDMeasure_nat, lifetimeSurvival_ex2UDDMeasure_nat,
        lifetimeSurvival_ex2UDDMeasure_nat, lifetimeSurvival_ex2BalducciMeasure_nat,
        lifetimeSurvival_ex2BalducciMeasure_nat, lifetimeSurvival_ex2BalducciMeasure_nat]
    rw [hcd, hmort, mul_comm]
  have hbal_ae : ∫ t in Set.Ioi (0 : ℝ),
        discountFactor (1 / 20) ^ t * condDensity ex2BalducciMeasure id 0 t =
      ∫ t in Set.Ioi (0 : ℝ),
        balducciYearDensity ex2BalducciMeasure id 0 ⌊t⌋₊ t * discountFactor (1 / 20) ^ t := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [hae_Ioo] with t ht ht0
    have hmem := ht ht0
    have hs : t - (⌊t⌋₊ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hcd := condDensity_add_of_isBalducciInterpolated isBalducciInterpolated_ex2BalducciMeasure
      (x := 0) (k := ⌊t⌋₊) (by simpa using (hkp ⌊t⌋₊).1) hs
    rw [add_sub_cancel, Nat.cast_zero] at hcd
    rw [hcd, balducciYearDensity_def, zero_add,
      show 1 - (t - (⌊t⌋₊ : ℝ)) = (⌊t⌋₊ : ℝ) + 1 - t by ring, mul_comm]
  rw [hudd_ae, hbal_ae]
  exact integral_discountFactor_balducci_ge_udd (by norm_num) (fun k ↦ by simpa using (hkp k).1)

end ExampleTwo

end Papers.arxiv_2501_03794
