module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, Eglė Matulevičiūtė,
   Mindaugas Venckevičius, "Several facts about Theodor Wittstein, Gaetano Balducci, and some
   expressions of the net single premiums under their mortality assumption", arXiv:2501.03794
   (v1), https://arxiv.org/abs/2501.03794, DOI: https://doi.org/10.1007/s13385-025-00433-8.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03794.Interpolation

import Papers.arxiv_2501_03794.Moments
import Papers.arxiv_2501_03794.Subannual

/-!
# Source Statement Discrepancies and Concrete Counterexamples

Concrete counterexamples on genuine `balducciTableMeasure` and `uddTableMeasure` probability spaces
for the four statement discrepancies in `sn-article.tex`
(`arXiv:2501.03794v1`), by Andrius Grigutis, Eglė Matulevičiūtė, and Mindaugas Venckevičius.

## Main declarations

- `Papers.arxiv_2501_03794.prop5PrintedSum`, `Papers.arxiv_2501_03794.prop5PrintedSum_def`: the
  un-repaired as-printed right-hand side of the $j$-thly payable moment formula, in which every
  year $k$ restricts the inner sub-period sum to `d ∈ Finset.Ico n₁ j`.
- `Papers.arxiv_2501_03794.prop6PrintedSum`, `Papers.arxiv_2501_03794.prop6PrintedSum_def`: the
  un-repaired as-printed right-hand side of the $j$-thly increasing moment formula, with inner
  sums restricted to `d ∈ Finset.Ico n₁ j` on intermediate years and in the boundary
  exponential-integral sum (evaluating the unbound index $q_{x+k}$ at $x + n + l$).
- `Papers.arxiv_2501_03794.wittstein_balducci_counterexample`,
  `Papers.arxiv_2501_03794.wittstein_udd_counterexample`,
  `Papers.arxiv_2501_03794.not_isBalducciInterpolated_iff_wittstein`: refutation of the claimed
  equivalence between Wittstein's identity and Balducci's assumption, and demonstration that UDD
  satisfies Wittstein's identity while failing Balducci interpolation.
- `Papers.arxiv_2501_03794.prop5_printed_lt_expectation_of_pos`,
  `Papers.arxiv_2501_03794.prop5_printed_linear_counterexample`,
  `Papers.arxiv_2501_03794.prop5_printed_weibull_counterexample`: strict discrepancy between the
  printed $j$-thly payable formula and the conditional expectation on both the linear mortality
  table and the discrete Weibull mortality table.
- `Papers.arxiv_2501_03794.prop6_printed_intermediate_counterexample`,
  `Papers.arxiv_2501_03794.prop6_printed_boundary_ei_counterexample`: strict discrepancy between the
  printed $j$-thly increasing formula and the conditional expectation on both intermediate years
  ($i = 0$, eliminating exponential-integral terms) and a one-year horizon ($n = 1$, isolating the
  boundary exponential-integral sum).
- `Papers.arxiv_2501_03794.remark5_ei_summand_counterexample_zero`,
  `Papers.arxiv_2501_03794.remark5_ei_summand_counterexample_one`,
  `Papers.arxiv_2501_03794.remark5_total_summand_counterexample_one`: refutation of the claimed
  zero-mortality limit for the second-sum exponential-integral summand at $k = 0, 1$ and the
  combined $k$-th summand at $k = 1$.

## Source correspondence

Cited from `sn-article.tex` (`arXiv:2501.03794v1`):
- Section 1 (`sn-article.tex:170-173`): `wittstein_balducci_counterexample`,
  `wittstein_udd_counterexample`, `not_isBalducciInterpolated_iff_wittstein`.
- Section 2, Proposition 5, Eq. (24) (`sn-article.tex:374-386`) and Section 3, Example 2
  (`sn-article.tex:545`): `prop5PrintedSum`, `prop5_printed_lt_expectation_of_pos`,
  `prop5_printed_linear_counterexample`, `prop5_printed_weibull_counterexample`.
- Section 2, Proposition 6 (`sn-article.tex:392-415`) and Section 3, Example 2
  (`sn-article.tex:547-548`): `prop6PrintedSum`, `prop6_printed_intermediate_counterexample`,
  `prop6_printed_boundary_ei_counterexample`.
- Section 2, Remark 5 (`sn-article.tex:348-349`): `remark5_ei_summand_counterexample_zero`,
  `remark5_ei_summand_counterexample_one`, `remark5_total_summand_counterexample_one`.
-/

public section

open Filter Function MeasureTheory Set ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2501_03794

/-! ### Local discrete survival tables and printed sub-annual expressions -/

section LocalTablesAndPrintedFormulas

private noncomputable def errataLinearTable (k : ℕ) : ℝ :=
  if k ≤ 100 then ((100 : ℝ) - (k : ℝ)) / 100 else 0

private lemma errataLinearTable_eq_fun :
    (fun k : ℕ ↦ if k ≤ 100 then ((100 : ℝ) - (k : ℝ)) / 100 else 0) = errataLinearTable :=
  rfl

private lemma isDiscreteSurvivalTable_errataLinearTable :
    IsDiscreteSurvivalTable errataLinearTable := by
  rw [isDiscreteSurvivalTable_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [errataLinearTable]
  · intro a b hab
    by_cases hb : b ≤ 100
    · have ha : a ≤ 100 := hab.trans hb
      simp only [errataLinearTable, ha, hb, ↓reduceIte]
      have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
      linarith
    · simp only [errataLinearTable, hb, ↓reduceIte]
      split_ifs with ha
      · have ha' : (a : ℝ) ≤ 100 := Nat.cast_le.mpr ha
        linarith
      · exact le_rfl
  · intro k
    simp only [errataLinearTable]
    split_ifs with hk
    · have hk' : (k : ℝ) ≤ 100 := Nat.cast_le.mpr hk
      linarith
    · exact le_rfl
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 101] with k hk
    have hnot : ¬ k ≤ 100 := by omega
    simp [errataLinearTable, hnot]

private noncomputable def errataWeibullTable (k : ℕ) : ℝ :=
  Real.exp (-((k : ℝ) / 50) ^ 3)

private lemma errataWeibullTable_eq_fun :
    (fun k : ℕ ↦ Real.exp (-((k : ℝ) / 50) ^ 3)) = errataWeibullTable :=
  rfl

private lemma isDiscreteSurvivalTable_errataWeibullTable :
    IsDiscreteSurvivalTable errataWeibullTable := by
  rw [isDiscreteSurvivalTable_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [errataWeibullTable]
  · intro a b hab
    rw [errataWeibullTable, errataWeibullTable, Real.exp_le_exp]
    have hab' : (a : ℝ) / 50 ≤ (b : ℝ) / 50 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (by norm_num)
    have hpow : ((a : ℝ) / 50) ^ 3 ≤ ((b : ℝ) / 50) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hab' 3
    linarith
  · intro k
    exact (Real.exp_pos _).le
  · have hdiv : Tendsto (fun k : ℕ ↦ (k : ℝ) / 50) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 50)
    have hpow : Tendsto (fun k : ℕ ↦ ((k : ℝ) / 50) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hdiv
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow)

private lemma errataLinearTable_val {k : ℕ} (hk : k ≤ 100) :
    errataLinearTable k = ((100 : ℝ) - (k : ℝ)) / 100 := by
  simp [errataLinearTable, hk]

private lemma linearBalducci_lifetimeSurvival_of_le {k : ℕ} (hk : k ≤ 100) :
    lifetimeSurvival (balducciTableMeasure errataLinearTable) id k =
      ((100 : ℝ) - (k : ℝ)) / 100 := by
  rw [lifetimeSurvival_balducciTableMeasure_nat isDiscreteSurvivalTable_errataLinearTable,
    errataLinearTable_val hk]

private lemma linearBalducci_condSurvival_of_le {k : ℕ} (hk : k ≤ 100) :
    condSurvival (balducciTableMeasure errataLinearTable) id 0 k =
      ((100 : ℝ) - (k : ℝ)) / 100 := by
  rw [condSurvival_def, zero_add, linearBalducci_lifetimeSurvival_of_le hk,
    ← Nat.cast_zero (R := ℝ), linearBalducci_lifetimeSurvival_of_le (Nat.zero_le 100)]
  norm_num

private lemma linearBalducci_oneYrSurv_of_lt {k : ℕ} (hk : k < 100) :
    oneYrSurv (balducciTableMeasure errataLinearTable) id k =
      ((99 : ℝ) - (k : ℝ)) / ((100 : ℝ) - (k : ℝ)) := by
  rw [oneYrSurv_eq_div,
    show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    linearBalducci_lifetimeSurvival_of_le (by omega : k + 1 ≤ 100),
    linearBalducci_lifetimeSurvival_of_le (by omega : k ≤ 100)]
  have hne : ((100 : ℝ) - (k : ℝ)) ≠ 0 := by
    have hk' : (k : ℝ) < 100 := Nat.cast_lt.mpr hk
    linarith
  push_cast
  field_simp [hne]
  ring

private lemma linearBalducci_oneYrMort_of_lt {k : ℕ} (hk : k < 100) :
    oneYrMort (balducciTableMeasure errataLinearTable) id k = 1 / ((100 : ℝ) - (k : ℝ)) := by
  rw [oneYrMort_def, linearBalducci_oneYrSurv_of_lt hk]
  have hne : ((100 : ℝ) - (k : ℝ)) ≠ 0 := by
    have hk' : (k : ℝ) < 100 := Nat.cast_lt.mpr hk
    linarith
  field_simp [hne]
  ring

private lemma linearBalducci_oneYrSurv_pos_of_lt {k : ℕ} (hk : k < 99) :
    0 < oneYrSurv (balducciTableMeasure errataLinearTable) id k := by
  rw [linearBalducci_oneYrSurv_of_lt (by omega)]
  have hk' : (k : ℝ) < 99 := Nat.cast_lt.mpr hk
  exact div_pos (by linarith) (by linarith)

private lemma linearBalducci_oneYrMort_pos_of_lt {k : ℕ} (hk : k < 100) :
    0 < oneYrMort (balducciTableMeasure errataLinearTable) id k := by
  rw [linearBalducci_oneYrMort_of_lt hk]
  have hk' : (k : ℝ) < 100 := Nat.cast_lt.mpr hk
  exact div_pos one_pos (by linarith)

private lemma linearBalducci_core :
    IsProbabilityMeasure (balducciTableMeasure errataLinearTable) ∧
      HasPDF id (balducciTableMeasure errataLinearTable) volume ∧
      IsBalducciInterpolated (balducciTableMeasure errataLinearTable) id ∧
      0 < lifetimeSurvival (balducciTableMeasure errataLinearTable) id 0 := by
  refine ⟨isProbabilityMeasure_balducciTableMeasure isDiscreteSurvivalTable_errataLinearTable,
    hasPDF_id_balducciTableMeasure errataLinearTable,
    isBalducciInterpolated_balducciTableMeasure isDiscreteSurvivalTable_errataLinearTable, ?_⟩
  rw [← Nat.cast_zero (R := ℝ), linearBalducci_lifetimeSurvival_of_le (by omega)]
  norm_num

private lemma linearBalducci_pos_at {k : ℕ} (hk : k < 99) :
    0 < oneYrSurv (balducciTableMeasure errataLinearTable) id (0 + (k : ℝ)) ∧
      0 < oneYrMort (balducciTableMeasure errataLinearTable) id (0 + (k : ℝ)) := by
  rw [zero_add]
  exact ⟨linearBalducci_oneYrSurv_pos_of_lt hk,
    linearBalducci_oneYrMort_pos_of_lt (by omega : k < 100)⟩

private lemma linearBalducci_Ico_pos {n : ℕ} (hn : n ≤ 99) :
    ∀ k ∈ Finset.Ico 0 n,
      0 < oneYrSurv (balducciTableMeasure errataLinearTable) id (0 + (k : ℝ)) ∧
        0 < oneYrMort (balducciTableMeasure errataLinearTable) id (0 + (k : ℝ)) :=
  fun k hk ↦ linearBalducci_pos_at (k := k) (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hn)

private lemma weibullBalducci_lifetimeSurvival_pos (k : ℕ) :
    0 < lifetimeSurvival (balducciTableMeasure errataWeibullTable) id k := by
  rw [lifetimeSurvival_balducciTableMeasure_nat isDiscreteSurvivalTable_errataWeibullTable]
  exact Real.exp_pos _

private lemma weibullBalducci_oneYrSurv_pos (k : ℕ) :
    0 < oneYrSurv (balducciTableMeasure errataWeibullTable) id k := by
  rw [oneYrSurv_eq_div, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring]
  exact div_pos (weibullBalducci_lifetimeSurvival_pos (k + 1))
    (weibullBalducci_lifetimeSurvival_pos k)

private lemma weibullBalducci_oneYrMort_pos (k : ℕ) :
    0 < oneYrMort (balducciTableMeasure errataWeibullTable) id k := by
  rw [← oneYrSurv_lt_one_iff, oneYrSurv_eq_div,
    show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    div_lt_one (weibullBalducci_lifetimeSurvival_pos k),
    lifetimeSurvival_balducciTableMeasure_nat isDiscreteSurvivalTable_errataWeibullTable,
    lifetimeSurvival_balducciTableMeasure_nat isDiscreteSurvivalTable_errataWeibullTable,
    errataWeibullTable, errataWeibullTable, Real.exp_lt_exp]
  have hk_lt : ((k : ℝ) / 50) < (((k + 1 : ℕ) : ℝ) / 50) := by
    push_cast
    linarith
  have hpow : ((k : ℝ) / 50) ^ 3 < (((k + 1 : ℕ) : ℝ) / 50) ^ 3 :=
    pow_lt_pow_left₀ hk_lt (by positivity) (by norm_num)
  linarith

/-- Un-repaired as-printed right-hand side of the $j$-thly payable net single premium $m$-th moment,
where the outer sum over $k \in [l, n + l)$ restricts every year's inner sum to
$d \in [n_1, j)$ instead of summing $d \in [0, j)$ on intermediate years $l + 1 \le k < n + l$. -/
@[nolint defsWithUnderscore]
noncomputable def prop5PrintedSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (i : ℝ) (x j l n n₁ m : ℕ) : ℝ :=
  ((1 : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Ico l (n + l), ∑ d ∈ Finset.Ico n₁ j,
    discountFactor i ^ (((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)) * (m : ℝ)) *
      (condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
        ((oneYrSurv P X (x + k) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + k)) *
          (oneYrSurv P X (x + k) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + k)))) +
  (discountFactor i ^ ((n + l) * m) / (j : ℝ)) * condSurvival P X x ((n + l : ℕ) + 1) *
    oneYrMort P X (x + (n + l)) *
    ∑ d ∈ Finset.range n₁,
      discountFactor i ^ ((((d : ℝ) + 1) / (j : ℝ)) * (m : ℝ)) /
        ((oneYrSurv P X (x + (n + l)) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + (n + l))) *
          (oneYrSurv P X (x + (n + l)) +
            ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + (n + l))))

/-- Definitional expansion of `prop5PrintedSum`. -/
theorem prop5PrintedSum_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (i : ℝ) (x j l n n₁ m : ℕ) :
    prop5PrintedSum P X i x j l n n₁ m =
      ((1 : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Ico l (n + l), ∑ d ∈ Finset.Ico n₁ j,
        discountFactor i ^ (((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)) * (m : ℝ)) *
          (condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
            ((oneYrSurv P X (x + k) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + k)) *
              (oneYrSurv P X (x + k) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + k)))) +
      (discountFactor i ^ ((n + l) * m) / (j : ℝ)) * condSurvival P X x ((n + l : ℕ) + 1) *
        oneYrMort P X (x + (n + l)) *
        ∑ d ∈ Finset.range n₁,
          discountFactor i ^ ((((d : ℝ) + 1) / (j : ℝ)) * (m : ℝ)) /
            ((oneYrSurv P X (x + (n + l)) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + (n + l))) *
              (oneYrSurv P X (x + (n + l)) +
                ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + (n + l)))) := by
  rfl

/-- Un-repaired as-printed right-hand side of the $j$-thly increasing net single premium $m$-th
moment, restricting inner sums to $d \in [n_1, j)$ on all years $k \in [l, n + l)$ and in the
boundary exponential-integral sum (with the unbound index $q_{x+k}$ disambiguated to
$q_{x+n+l}$). -/
@[nolint defsWithUnderscore]
noncomputable def prop6PrintedSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (i : ℝ) (x j l n n₁ m : ℕ) : ℝ :=
  (∑ k ∈ Finset.Ico l (n + l), ∑ d ∈ Finset.Ico n₁ j,
    ((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m * condSurvival P X x ((k : ℝ) + 1) *
      discountFactor i ^ ((m : ℝ) * ((k : ℝ) + (d : ℝ) / (j : ℝ))) *
      (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + k)) -
        discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
          (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + k)))) +
  condSurvival P X x ((n + l : ℕ) + 1) * discountFactor i ^ (m * (n + l)) *
    (∑ d ∈ Finset.range n₁,
      ((d : ℝ) + (j : ℝ) * ((n + l : ℕ) : ℝ) + 1) ^ m *
        discountFactor i ^ ((m : ℝ) * ((d : ℝ) / (j : ℝ))) *
        (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + (n + l))) -
          discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
            (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + (n + l))))) -
  forceOfInterest i * (m : ℝ) * ∑ k ∈ Finset.Ico l (n + l), ∑ d ∈ Finset.Ico n₁ j,
    ((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m * condSurvival P X x ((k : ℝ) + 1) *
      (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) /
        oneYrMort P X (x + k) * balducciSubEiDiff P X x k ((m : ℝ) * forceOfInterest i) d j) -
  forceOfInterest i * (m : ℝ) * condSurvival P X x ((n + l : ℕ) + 1) *
    (discountFactor i ^ ((m : ℝ) * (1 + ((n + l : ℕ) : ℝ) - 1 / oneYrMort P X (x + (n + l)))) /
      oneYrMort P X (x + (n + l))) *
    ∑ d ∈ Finset.Ico n₁ j,
      ((d : ℝ) + (j : ℝ) * ((n + l : ℕ) : ℝ) + 1) ^ m *
        balducciSubEiDiff P X x (n + l) ((m : ℝ) * forceOfInterest i) d j

/-- Definitional expansion of `prop6PrintedSum`. -/
theorem prop6PrintedSum_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (i : ℝ) (x j l n n₁ m : ℕ) :
    prop6PrintedSum P X i x j l n n₁ m =
      (∑ k ∈ Finset.Ico l (n + l), ∑ d ∈ Finset.Ico n₁ j,
        ((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m * condSurvival P X x ((k : ℝ) + 1) *
          discountFactor i ^ ((m : ℝ) * ((k : ℝ) + (d : ℝ) / (j : ℝ))) *
          (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + k)) -
            discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
              (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + k)))) +
      condSurvival P X x ((n + l : ℕ) + 1) * discountFactor i ^ (m * (n + l)) *
        (∑ d ∈ Finset.range n₁,
          ((d : ℝ) + (j : ℝ) * ((n + l : ℕ) : ℝ) + 1) ^ m *
            discountFactor i ^ ((m : ℝ) * ((d : ℝ) / (j : ℝ))) *
            (1 / (1 - (1 - (d : ℝ) / (j : ℝ)) * oneYrMort P X (x + (n + l))) -
              discountFactor i ^ ((m : ℝ) / (j : ℝ)) /
                (1 - (1 - ((d : ℝ) + 1) / (j : ℝ)) * oneYrMort P X (x + (n + l))))) -
      forceOfInterest i * (m : ℝ) * ∑ k ∈ Finset.Ico l (n + l), ∑ d ∈ Finset.Ico n₁ j,
        ((d : ℝ) + (j : ℝ) * (k : ℝ) + 1) ^ m * condSurvival P X x ((k : ℝ) + 1) *
          (discountFactor i ^ ((m : ℝ) * (1 + (k : ℝ) - 1 / oneYrMort P X (x + k))) /
            oneYrMort P X (x + k) *
            balducciSubEiDiff P X x k ((m : ℝ) * forceOfInterest i) d j) -
      forceOfInterest i * (m : ℝ) * condSurvival P X x ((n + l : ℕ) + 1) *
        (discountFactor i ^
            ((m : ℝ) * (1 + ((n + l : ℕ) : ℝ) - 1 / oneYrMort P X (x + (n + l)))) /
          oneYrMort P X (x + (n + l))) *
        ∑ d ∈ Finset.Ico n₁ j,
          ((d : ℝ) + (j : ℝ) * ((n + l : ℕ) : ℝ) + 1) ^ m *
            balducciSubEiDiff P X x (n + l) ((m : ℝ) * forceOfInterest i) d j := by
  rfl

end LocalTablesAndPrintedFormulas

/-! ### Erratum 1: Wittstein's fractional-age identity under Balducci vs. UDD -/

section ErratumOne

/-- Counterexample on the linear mortality table with Balducci interpolation: `P` is a genuine
probability space with a Lebesgue density, satisfies `IsBalducciInterpolated P id`, has
`0 < oneYrSurv P id 0` and `0 < oneYrMort P id 0`, yet at `t = 1 / 2 ∈ (0, 1)` the residual
mortality probability equals `1 / 200` rather than `1 / 199`. -/
theorem wittstein_balducci_counterexample :
    ∀ P : Measure ℝ,
      P = balducciTableMeasure (fun k : ℕ ↦ if k ≤ 100 then ((100 : ℝ) - k) / 100 else 0) →
      IsProbabilityMeasure P ∧ HasPDF id P volume ∧ IsBalducciInterpolated P id ∧
        0 < oneYrSurv P id 0 ∧ 0 < oneYrMort P id 0 ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
        condMort P id (0 + 1 / 2) (1 - 1 / 2) = 1 / 200 ∧
        oneYrMort P id 0 * (1 - 1 / 2) / (1 - (1 / 2) * oneYrMort P id 0) = 1 / 199 ∧
        condMort P id (0 + 1 / 2) (1 - 1 / 2) ≠
          oneYrMort P id 0 * (1 - 1 / 2) / (1 - (1 / 2) * oneYrMort P id 0) := by
  rintro P rfl
  rw [errataLinearTable_eq_fun]
  obtain ⟨hprob, hpdf, hBal, _⟩ := linearBalducci_core
  have hp0 : 0 < oneYrSurv (balducciTableMeasure errataLinearTable) id 0 := by
    simpa using linearBalducci_oneYrSurv_pos_of_lt (k := 0) (by omega)
  have hq0 : 0 < oneYrMort (balducciTableMeasure errataLinearTable) id 0 := by
    simpa using linearBalducci_oneYrMort_pos_of_lt (k := 0) (by omega)
  have hq0_val : oneYrMort (balducciTableMeasure errataLinearTable) id 0 = 1 / 100 := by
    rw [← Nat.cast_zero (R := ℝ), linearBalducci_oneYrMort_of_lt (k := 0) (by omega)]
    norm_num
  have ht : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlhs : condMort (balducciTableMeasure errataLinearTable) id (0 + 1 / 2) (1 - 1 / 2) =
      1 / 200 := by
    have hcm := condMort_one_sub_add_of_isBalducciInterpolated hBal (x := 0) (by simpa using hp0) ht
    simp only [Nat.cast_zero] at hcm
    rw [hcm, hq0_val]
    norm_num
  have hrhs : oneYrMort (balducciTableMeasure errataLinearTable) id 0 * (1 - 1 / 2) /
      (1 - (1 / 2) * oneYrMort (balducciTableMeasure errataLinearTable) id 0) = 1 / 199 := by
    rw [hq0_val]
    norm_num
  refine ⟨hprob, hpdf, hBal, hp0, hq0, ht, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample on the linear mortality table with UDD interpolation: `U` is a genuine
probability space with a Lebesgue density satisfying `IsUDDInterpolated U id` and Wittstein's
identity at `x = 0`, `t = 1 / 2`, while failing `IsBalducciInterpolated U id`. -/
theorem wittstein_udd_counterexample :
    ∀ U : Measure ℝ,
      U = uddTableMeasure (fun k : ℕ ↦ if k ≤ 100 then ((100 : ℝ) - k) / 100 else 0) →
      IsProbabilityMeasure U ∧ HasPDF id U volume ∧ IsUDDInterpolated U id ∧
        0 < oneYrSurv U id 0 ∧ 0 < oneYrMort U id 0 ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
        condMort U id (0 + 1 / 2) (1 - 1 / 2) =
          oneYrMort U id 0 * (1 - 1 / 2) / (1 - (1 / 2) * oneYrMort U id 0) ∧
        ¬ IsBalducciInterpolated U id := by
  rintro U rfl
  rw [errataLinearTable_eq_fun]
  have hprob : IsProbabilityMeasure (uddTableMeasure errataLinearTable) :=
    isProbabilityMeasure_uddTableMeasure isDiscreteSurvivalTable_errataLinearTable
  have hpdf : HasPDF id (uddTableMeasure errataLinearTable) volume :=
    hasPDF_id_uddTableMeasure errataLinearTable
  have hUDD : IsUDDInterpolated (uddTableMeasure errataLinearTable) id :=
    isUDDInterpolated_uddTableMeasure isDiscreteSurvivalTable_errataLinearTable
  have hs0_eq : lifetimeSurvival (uddTableMeasure errataLinearTable) id (0 : ℕ) = 1 := by
    rw [lifetimeSurvival_uddTableMeasure_nat isDiscreteSurvivalTable_errataLinearTable,
      errataLinearTable_val (by omega)]
    norm_num
  have hs0 : 0 < lifetimeSurvival (uddTableMeasure errataLinearTable) id (0 : ℕ) := by
    rw [hs0_eq]; exact one_pos
  have hs1 : lifetimeSurvival (uddTableMeasure errataLinearTable) id ((0 : ℕ) + 1) = 99 / 100 := by
    rw [show ((0 : ℕ) : ℝ) + 1 = ((1 : ℕ) : ℝ) by norm_num,
      lifetimeSurvival_uddTableMeasure_nat isDiscreteSurvivalTable_errataLinearTable,
      errataLinearTable_val (by omega)]
    norm_num
  have hp0 : 0 < oneYrSurv (uddTableMeasure errataLinearTable) id 0 := by
    rw [oneYrSurv_eq_div, ← Nat.cast_zero (R := ℝ), hs1, hs0_eq]
    norm_num
  have hq0_val : oneYrMort (uddTableMeasure errataLinearTable) id 0 = 1 / 100 := by
    rw [oneYrMort_def, oneYrSurv_eq_div, ← Nat.cast_zero (R := ℝ), hs1, hs0_eq]
    norm_num
  have hq0 : 0 < oneYrMort (uddTableMeasure errataLinearTable) id 0 := by
    rw [hq0_val]; norm_num
  have ht : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcm : condMort (uddTableMeasure errataLinearTable) id (0 + 1 / 2) (1 - 1 / 2) =
      oneYrMort (uddTableMeasure errataLinearTable) id 0 * (1 - 1 / 2) /
        (1 - (1 / 2) * oneYrMort (uddTableMeasure errataLinearTable) id 0) := by
    simpa using condMort_one_sub_add_of_isUDDInterpolated hUDD hs0 ht
  have hnotBal : ¬ IsBalducciInterpolated (uddTableMeasure errataLinearTable) id := by
    intro hBal
    have hcm_bal :=
      condMort_one_sub_add_of_isBalducciInterpolated hBal (x := 0) (by simpa using hp0) ht
    simp only [Nat.cast_zero] at hcm_bal
    rw [hcm_bal, hq0_val] at hcm
    norm_num at hcm
  exact ⟨hprob, hpdf, hUDD, hp0, hq0, ht, hcm, hnotBal⟩

/-- Universal refutation of the equivalence between Balducci fractional-age interpolation and
Wittstein's fractional-age identity on probability spaces with Lebesgue-distributed lifetimes. -/
theorem not_isBalducciInterpolated_iff_wittstein :
    ¬ (∀ (P : Measure ℝ) [IsProbabilityMeasure P] (X : ℝ → ℝ) [HasPDF X P volume],
      IsBalducciInterpolated P X ↔
        ∀ m : ℕ, 0 < oneYrSurv P X m → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          condMort P X ((m : ℝ) + t) (1 - t) =
            oneYrMort P X m * (1 - t) / (1 - t * oneYrMort P X m)) := by
  intro h
  obtain ⟨hprob, hpdf, hBal, hp0, _, ht, _, _, hne⟩ :=
    wittstein_balducci_counterexample
      (balducciTableMeasure (fun k : ℕ ↦ if k ≤ 100 then ((100 : ℝ) - k) / 100 else 0)) rfl
  have hp0' : 0 < oneYrSurv (balducciTableMeasure
      (fun k : ℕ ↦ if k ≤ 100 then ((100 : ℝ) - k) / 100 else 0)) id ((0 : ℕ) : ℝ) := by
    simpa using hp0
  have hw := (h (balducciTableMeasure
    (fun k : ℕ ↦ if k ≤ 100 then ((100 : ℝ) - k) / 100 else 0)) id).mp hBal 0 hp0' (1 / 2) ht
  simp only [Nat.cast_zero] at hw
  exact hne hw

end ErratumOne

/-! ### Erratum 2: Sub-annual payable moment inner-sum restriction -/

section ErratumTwo

private lemma sum_range_eq_sum_range_add_sum_Ico {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ d ∈ Finset.range b, f d =
      ∑ d ∈ Finset.range a, f d + ∑ d ∈ Finset.Ico a b, f d := by
  rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
    ← Finset.sum_Ico_consecutive f (Nat.zero_le a) hab]

/-- Whenever `n ≥ 2`, `1 ≤ n₁ < j`, `i > -1`, and one-year survival and intermediate-year
mortality probabilities are positive, the un-repaired `prop5PrintedSum` is strictly less than the
true conditional expectation of the $j$-thly payable discount factor. -/
theorem prop5_printed_lt_expectation_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} [HasPDF X P volume] (hBal : IsBalducciInterpolated P X)
    {x : ℕ} (hx : 0 < lifetimeSurvival P X x) {i : ℝ} (hi : -1 < i) {j l n n₁ : ℕ}
    (hj : 1 ≤ j) (hn : 2 ≤ n) (hn₁ : 1 ≤ n₁) (hn₁j : n₁ < j)
    (hp : ∀ k ∈ Finset.Ico l (n + l), 0 < oneYrSurv P X (x + k))
    (hp_end : 0 < oneYrSurv P X (x + (n + l)))
    (hq_mid : 0 < oneYrMort P X (x + (l + 1))) (m : ℕ) :
    prop5PrintedSum P X i x j l n n₁ m <
      ∫ ω, (Set.Ico ((l : ℝ) + (n₁ : ℝ) / (j : ℝ))
          ((n : ℝ) + (l : ℝ) + (n₁ : ℝ) / (j : ℝ))).indicator
            (fun t ↦ discountFactor i ^ (((⌊t * (j : ℝ)⌋₊ : ℝ) + 1) / (j : ℝ) * (m : ℝ)))
            (futureLifetime X x ω) ∂(condAtAge P X x) := by
  have hn1 : 1 ≤ n := by omega
  rw [expectation_subannual_discountFactor_pow_balducci hBal hx hi hj hn1 hn₁j hp
    (fun _ ↦ hp_end) m, prop5PrintedSum_def]
  let F : ℕ → ℕ → ℝ := fun k d ↦
    discountFactor i ^ (((k : ℝ) + ((d : ℝ) + 1) / (j : ℝ)) * (m : ℝ)) *
      (condSurvival P X x ((k : ℝ) + 1) * oneYrMort P X (x + k) /
        ((oneYrSurv P X (x + k) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + k)) *
          (oneYrSurv P X (x + k) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + k))))
  have hsplit_printed :
      ∑ k ∈ Finset.Ico l (n + l), ∑ d ∈ Finset.Ico n₁ j, F k d =
        (∑ d ∈ Finset.Ico n₁ j, F l d) +
          ∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.Ico n₁ j, F k d := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : l < n + l)]
  have hsplit_true :
      ∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.range j, F k d =
        (∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.range n₁, F k d) +
          ∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.Ico n₁ j, F k d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact sum_range_eq_sum_range_add_sum_Ico hn₁j.le (F k)
  change ((1 : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Ico l (n + l), ∑ d ∈ Finset.Ico n₁ j, F k d + _ <
    ((1 : ℝ) / (j : ℝ)) * ∑ d ∈ Finset.Ico n₁ j, F l d +
      ((1 : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.range j, F k d + _
  rw [hsplit_printed, hsplit_true, mul_add, mul_add]
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hF_nonneg : ∀ k ∈ Finset.Ico (l + 1) (n + l), ∀ d ∈ Finset.range n₁, 0 ≤ F k d := by
    intro k hk d hd
    have hk_mem : k ∈ Finset.Ico l (n + l) := Finset.mem_Ico.mpr
      ⟨by have := (Finset.mem_Ico.mp hk).1; omega, (Finset.mem_Ico.mp hk).2⟩
    have hd_lt : d < j := (Finset.mem_range.mp hd).trans hn₁j
    have hd1 : (d : ℝ) / (j : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg d) hj_pos.le,
        (div_le_one hj_pos).mpr (Nat.cast_le.mpr hd_lt.le)⟩
    have hd2 : ((d : ℝ) + 1) / (j : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hj_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hd_lt)⟩
    have hden1 : 0 < oneYrSurv P X (x + k) + (d : ℝ) / (j : ℝ) * oneYrMort P X (x + k) :=
      pos_oneYrSurv_add_mul_oneYrMort (hp k hk_mem) hd1
    have hden2 : 0 < oneYrSurv P X (x + k) + ((d : ℝ) + 1) / (j : ℝ) * oneYrMort P X (x + k) :=
      pos_oneYrSurv_add_mul_oneYrMort (hp k hk_mem) hd2
    exact mul_nonneg (Real.rpow_nonneg (discountFactor_nonneg hi.le) _)
      (div_nonneg (mul_nonneg (condSurvival_nonneg _ _ _ _) (oneYrMort_nonneg _ _ _))
        (mul_pos hden1 hden2).le)
  have hF_pos : 0 < F (l + 1) 0 := by
    have hmem : l + 1 ∈ Finset.Ico l (n + l) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hp_mid : 0 < oneYrSurv P X ((x : ℝ) + ((l + 1 : ℕ) : ℝ)) := hp (l + 1) hmem
    have hp_mid' : 0 < oneYrSurv P X ((x : ℝ) + ((l : ℝ) + 1)) := by
      simpa [Nat.cast_add] using hp_mid
    have hs_pos : 0 < condSurvival P X x (((l : ℝ) + 1) + 1) := by
      rw [condSurvival_def]
      have hnum : 0 < lifetimeSurvival P X ((x : ℝ) + (((l : ℝ) + 1) + 1)) := by
        rw [show (x : ℝ) + (((l : ℝ) + 1) + 1) = ((x : ℝ) + ((l : ℝ) + 1)) + 1 by ring]
        exact lifetimeSurvival_add_one_pos_of_oneYrSurv_pos hp_mid'
      exact div_pos hnum hx
    have hden1 : 0 < oneYrSurv P X ((x : ℝ) + ((l : ℝ) + 1)) +
        (0 : ℝ) / (j : ℝ) * oneYrMort P X ((x : ℝ) + ((l : ℝ) + 1)) := by
      simpa using hp_mid'
    have hden2 : 0 < oneYrSurv P X ((x : ℝ) + ((l : ℝ) + 1)) +
        ((0 : ℝ) + 1) / (j : ℝ) * oneYrMort P X ((x : ℝ) + ((l : ℝ) + 1)) := by
      have hd2 : ((0 : ℝ) + 1) / (j : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hj_pos).mpr (by exact_mod_cast hj)⟩
      simpa using pos_oneYrSurv_add_mul_oneYrMort hp_mid' hd2
    have hq_mid' : 0 < oneYrMort P X ((x : ℝ) + ((l : ℝ) + 1)) := by
      simpa [Nat.cast_add] using hq_mid
    dsimp [F]
    push_cast
    exact mul_pos (Real.rpow_pos_of_pos (discountFactor_pos hi) _)
      (div_pos (mul_pos hs_pos hq_mid') (mul_pos hden1 hden2))
  have hsum_pos : 0 < ∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.range n₁, F k d := by
    have hk_in : l + 1 ∈ Finset.Ico (l + 1) (n + l) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hd_in : 0 ∈ Finset.range n₁ := Finset.mem_range.mpr (by omega)
    have hinner_pos : 0 < ∑ d ∈ Finset.range n₁, F (l + 1) d :=
      Finset.sum_pos' (fun d hd ↦ hF_nonneg (l + 1) hk_in d hd) ⟨0, hd_in, hF_pos⟩
    exact Finset.sum_pos' (fun k hk ↦ Finset.sum_nonneg fun d hd ↦ hF_nonneg k hk d hd)
      ⟨l + 1, hk_in, hinner_pos⟩
  have hterm_pos :
      0 < ((1 : ℝ) / (j : ℝ)) * ∑ k ∈ Finset.Ico (l + 1) (n + l), ∑ d ∈ Finset.range n₁, F k d :=
    mul_pos (div_pos one_pos hj_pos) hsum_pos
  linarith

/-- Counterexample to the printed $j$-thly payable formula on the linear mortality table at
`x = 0, l = 0, n = 2, j = 2, n₁ = 1, m = 1, i = 1 / 20`: all assumptions hold, yet the printed RHS
is strictly less than the true conditional expectation. -/
theorem prop5_printed_linear_counterexample :
    ∀ P : Measure ℝ,
      P = balducciTableMeasure (fun k : ℕ ↦ if k ≤ 100 then ((100 : ℝ) - k) / 100 else 0) →
      IsProbabilityMeasure P ∧ HasPDF id P volume ∧ IsBalducciInterpolated P id ∧
        0 < lifetimeSurvival P id 0 ∧ (-1 : ℝ) < 1 / 20 ∧
        (∀ k ∈ Finset.Ico (0 : ℕ) 2,
          0 < oneYrSurv P id ((0 : ℝ) + k) ∧ 0 < oneYrMort P id ((0 : ℝ) + k)) ∧
        (0 < oneYrSurv P id ((0 : ℝ) + 2) ∧ 0 < oneYrMort P id ((0 : ℝ) + 2)) ∧
        prop5PrintedSum P id (1 / 20) 0 2 0 2 1 1 <
          ∫ ω, (Set.Ico ((0 : ℝ) + (1 : ℝ) / (2 : ℝ))
              ((2 : ℝ) + (0 : ℝ) + (1 : ℝ) / (2 : ℝ))).indicator
                (fun t ↦ discountFactor (1 / 20) ^ (((⌊t * (2 : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) * 1))
                (futureLifetime id 0 ω) ∂(condAtAge P id 0) ∧
        prop5PrintedSum P id (1 / 20) 0 2 0 2 1 1 ≠
          ∫ ω, (Set.Ico ((0 : ℝ) + (1 : ℝ) / (2 : ℝ))
              ((2 : ℝ) + (0 : ℝ) + (1 : ℝ) / (2 : ℝ))).indicator
                (fun t ↦ discountFactor (1 / 20) ^ (((⌊t * (2 : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) * 1))
                (futureLifetime id 0 ω) ∂(condAtAge P id 0) := by
  rintro P rfl
  rw [errataLinearTable_eq_fun]
  obtain ⟨hprob, hpdf, hBal, hx0⟩ := linearBalducci_core
  have hp := linearBalducci_Ico_pos (n := 2) (by omega)
  have hpend := linearBalducci_pos_at (k := 2) (by omega)
  have hpend' : 0 < oneYrSurv (balducciTableMeasure errataLinearTable) id ((0 : ℝ) + 2) ∧
      0 < oneYrMort (balducciTableMeasure errataLinearTable) id ((0 : ℝ) + 2) := by
    simpa using hpend
  have hlt := prop5_printed_lt_expectation_of_pos hBal (x := 0) (l := 0) (n := 2) (j := 2)
    (n₁ := 1) (by simpa using hx0) (by norm_num : (-1 : ℝ) < 1 / 20) (by omega) (by omega)
    (by omega) (by omega) (fun k hk ↦ by simpa using (hp k hk).1) (by simpa using hpend'.1)
    (by simpa using (hp 1 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2) 1
  have hlt' : prop5PrintedSum (balducciTableMeasure errataLinearTable) id (1 / 20) 0 2 0 2 1 1 <
      ∫ ω, (Set.Ico ((0 : ℝ) + (1 : ℝ) / (2 : ℝ))
          ((2 : ℝ) + (0 : ℝ) + (1 : ℝ) / (2 : ℝ))).indicator
            (fun t ↦ discountFactor (1 / 20) ^ (((⌊t * (2 : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) * 1))
            (futureLifetime id 0 ω) ∂(condAtAge (balducciTableMeasure errataLinearTable) id 0) := by
    simpa using hlt
  exact ⟨hprob, hpdf, hBal, hx0, by norm_num, hp, hpend', hlt', hlt'.ne⟩

/-- Counterexample to the printed $j$-thly payable formula on the discrete Weibull mortality table
at `x = 0, l = 1, n = 2, j = 12, n₁ = 2, m = 1, i = 1 / 20`: all standing assumptions hold, yet
the printed RHS is strictly less than the true conditional expectation. -/
theorem prop5_printed_weibull_counterexample :
    ∀ W : Measure ℝ,
      W = balducciTableMeasure (fun k : ℕ ↦ Real.exp (-((k : ℝ) / 50) ^ 3)) →
      IsProbabilityMeasure W ∧ HasPDF id W volume ∧ IsBalducciInterpolated W id ∧
        0 < lifetimeSurvival W id 0 ∧ (-1 : ℝ) < 1 / 20 ∧
        (∀ k : ℕ, 0 < oneYrSurv W id k ∧ 0 < oneYrMort W id k) ∧
        prop5PrintedSum W id (1 / 20) 0 12 1 2 2 1 <
          ∫ ω, (Set.Ico ((1 : ℝ) + (2 : ℝ) / (12 : ℝ))
              ((2 : ℝ) + (1 : ℝ) + (2 : ℝ) / (12 : ℝ))).indicator
                (fun t ↦
                  discountFactor (1 / 20) ^ (((⌊t * (12 : ℝ)⌋₊ : ℝ) + 1) / (12 : ℝ) * 1))
                (futureLifetime id 0 ω) ∂(condAtAge W id 0) ∧
        prop5PrintedSum W id (1 / 20) 0 12 1 2 2 1 ≠
          ∫ ω, (Set.Ico ((1 : ℝ) + (2 : ℝ) / (12 : ℝ))
              ((2 : ℝ) + (1 : ℝ) + (2 : ℝ) / (12 : ℝ))).indicator
                (fun t ↦
                  discountFactor (1 / 20) ^ (((⌊t * (12 : ℝ)⌋₊ : ℝ) + 1) / (12 : ℝ) * 1))
                (futureLifetime id 0 ω) ∂(condAtAge W id 0) := by
  rintro W rfl
  rw [errataWeibullTable_eq_fun]
  have hprob : IsProbabilityMeasure (balducciTableMeasure errataWeibullTable) :=
    isProbabilityMeasure_balducciTableMeasure isDiscreteSurvivalTable_errataWeibullTable
  have hpdf : HasPDF id (balducciTableMeasure errataWeibullTable) volume :=
    hasPDF_id_balducciTableMeasure errataWeibullTable
  have hBal : IsBalducciInterpolated (balducciTableMeasure errataWeibullTable) id :=
    isBalducciInterpolated_balducciTableMeasure isDiscreteSurvivalTable_errataWeibullTable
  have hx0 : 0 < lifetimeSurvival (balducciTableMeasure errataWeibullTable) id 0 := by
    simpa using weibullBalducci_lifetimeSurvival_pos 0
  have hpq : ∀ k : ℕ, 0 < oneYrSurv (balducciTableMeasure errataWeibullTable) id k ∧
      0 < oneYrMort (balducciTableMeasure errataWeibullTable) id k :=
    fun k ↦ ⟨weibullBalducci_oneYrSurv_pos k, weibullBalducci_oneYrMort_pos k⟩
  have hlt := prop5_printed_lt_expectation_of_pos hBal (x := 0) (l := 1) (n := 2) (j := 12)
    (n₁ := 2) (by simpa using hx0) (by norm_num : (-1 : ℝ) < 1 / 20) (by omega) (by omega)
    (by omega) (by omega) (fun k _ ↦ by simpa [Nat.cast_zero, zero_add] using (hpq k).1)
    (by simpa [show (0 : ℝ) + (2 + 1) = ((3 : ℕ) : ℝ) by norm_num] using (hpq 3).1)
    (by simpa [show (0 : ℝ) + (1 + 1) = ((2 : ℕ) : ℝ) by norm_num] using (hpq 2).2) 1
  have hlt' : prop5PrintedSum (balducciTableMeasure errataWeibullTable) id (1 / 20) 0 12 1 2 2 1 <
      ∫ ω, (Set.Ico ((1 : ℝ) + (2 : ℝ) / (12 : ℝ))
          ((2 : ℝ) + (1 : ℝ) + (2 : ℝ) / (12 : ℝ))).indicator
            (fun t ↦ discountFactor (1 / 20) ^ (((⌊t * (12 : ℝ)⌋₊ : ℝ) + 1) / (12 : ℝ) * 1))
            (futureLifetime id 0 ω)
            ∂(condAtAge (balducciTableMeasure errataWeibullTable) id 0) := by
    simpa using hlt
  exact ⟨hprob, hpdf, hBal, hx0, by norm_num, hpq, hlt', hlt'.ne⟩

end ErratumTwo

/-! ### Erratum 3: Sub-annual increasing moment inner-sum and boundary `Ei` issues -/

section ErratumThree

private lemma cauchyExpIntegral_sub_eq_integral {δ a b : ℝ} (hδ : δ ≠ 0) (ha : 0 < a)
    (hab : a ≤ b) :
    Real.cauchyExpIntegral (-δ * b) - Real.cauchyExpIntegral (-δ * a) =
      ∫ u in a..b, Real.exp (-δ * u) / u := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ Real.cauchyExpIntegral (-δ * t)) (Real.exp (-δ * u) / u) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hu0 : 0 < u := ha.trans_le hu.1
    have hne : -δ * u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hδ) hu0.ne'
    have hlin : HasDerivAt (fun t : ℝ ↦ -δ * t) (-δ) u := by
      simpa using (hasDerivAt_id u).const_mul (-δ)
    refine ((Real.hasDerivAt_cauchyExpIntegral hne).comp u hlin).congr_deriv ?_
    field_simp [hδ, hu0.ne']
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-δ * u) / u) volume a b := by
    refine (ContinuousOn.div (by fun_prop) continuousOn_id fun u hu ↦ ?_).intervalIntegrable_of_Icc
      hab
    exact (ha.trans_le hu.1).ne'
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

private lemma cauchyExpIntegral_sub_bounds {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * (Real.exp (-δ * b) / b) ≤
        Real.cauchyExpIntegral (-δ * b) - Real.cauchyExpIntegral (-δ * a) ∧
      Real.cauchyExpIntegral (-δ * b) - Real.cauchyExpIntegral (-δ * a) ≤
        (b - a) * (Real.exp (-δ * a) / a) := by
  rw [cauchyExpIntegral_sub_eq_integral hδ.ne' ha hab]
  have hint : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-δ * u) / u) volume a b := by
    refine (ContinuousOn.div (by fun_prop) continuousOn_id fun u hu ↦ ?_).intervalIntegrable_of_Icc
      hab
    exact (ha.trans_le hu.1).ne'
  have hlo : ∫ _ in a..b, Real.exp (-δ * b) / b ≤ ∫ u in a..b, Real.exp (-δ * u) / u := by
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun u hu ↦ ?_
    exact div_le_div₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr (by nlinarith [hu.2, hδ]))
      (ha.trans_le hu.1) hu.2
  have hhi : ∫ u in a..b, Real.exp (-δ * u) / u ≤ ∫ _ in a..b, Real.exp (-δ * a) / a := by
    refine intervalIntegral.integral_mono_on hab hint intervalIntegrable_const fun u hu ↦ ?_
    exact div_le_div₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr (by nlinarith [hu.1, hδ]))
      ha hu.1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Counterexample on intermediate years for the printed $j$-thly increasing formula: on the linear
mortality table with `x = 0, l = 0, n = 2, j = 2, n₁ = 1, m = 1, i = 0`, all hypotheses hold and
all exponential-integral terms vanish (`δ = 0`), yet the printed RHS is strictly less than the true
conditional expectation because of the omitted `d = 0` term on `k = 1`. -/
theorem prop6_printed_intermediate_counterexample :
    ∀ P : Measure ℝ,
      P = balducciTableMeasure (fun k : ℕ ↦ if k ≤ 100 then ((100 : ℝ) - k) / 100 else 0) →
      IsProbabilityMeasure P ∧ HasPDF id P volume ∧ IsBalducciInterpolated P id ∧
        0 < lifetimeSurvival P id 0 ∧ (-1 : ℝ) < 0 ∧
        (∀ k ∈ Finset.Ico (0 : ℕ) 2,
          0 < oneYrSurv P id ((0 : ℝ) + k) ∧ 0 < oneYrMort P id ((0 : ℝ) + k)) ∧
        (0 < oneYrSurv P id ((0 : ℝ) + 2) ∧ 0 < oneYrMort P id ((0 : ℝ) + 2)) ∧
        prop6PrintedSum P id 0 0 2 0 2 1 1 <
          ∫ ω, (Set.Ico ((0 : ℝ) + (1 : ℝ) / (2 : ℝ))
              ((2 : ℝ) + (0 : ℝ) + (1 : ℝ) / (2 : ℝ))).indicator
                (fun t ↦ ((⌊(2 : ℝ) * t + 1⌋₊ : ℝ) * discountFactor 0 ^ t) ^ 1)
                (futureLifetime id 0 ω) ∂(condAtAge P id 0) ∧
        prop6PrintedSum P id 0 0 2 0 2 1 1 ≠
          ∫ ω, (Set.Ico ((0 : ℝ) + (1 : ℝ) / (2 : ℝ))
              ((2 : ℝ) + (0 : ℝ) + (1 : ℝ) / (2 : ℝ))).indicator
                (fun t ↦ ((⌊(2 : ℝ) * t + 1⌋₊ : ℝ) * discountFactor 0 ^ t) ^ 1)
                (futureLifetime id 0 ω) ∂(condAtAge P id 0) := by
  rintro P rfl
  rw [errataLinearTable_eq_fun]
  obtain ⟨hprob, hpdf, hBal, hx0⟩ := linearBalducci_core
  have hp := linearBalducci_Ico_pos (n := 2) (by omega)
  have hpend := linearBalducci_pos_at (k := 2) (by omega)
  have hpend' : 0 < oneYrSurv (balducciTableMeasure errataLinearTable) id ((0 : ℝ) + 2) ∧
      0 < oneYrMort (balducciTableMeasure errataLinearTable) id ((0 : ℝ) + 2) := by
    simpa using hpend
  have heval := expectation_subannual_increasing_discountFactor_pow_balducci hBal (x := 0) (l := 0)
    (n := 2) (j := 2) (n₁ := 1) (by simpa using hx0) (by norm_num : (-1 : ℝ) < 0) (by omega)
    (by omega) (by omega) (fun k hk ↦ by simpa using (hp k hk).1)
    (fun k hk ↦ by simpa using (hp k hk).2) (fun _ ↦ by simpa using hpend'.1)
    (fun _ ↦ by simpa using hpend'.2) 1
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at heval
  have hq1_val : oneYrMort (balducciTableMeasure errataLinearTable) id 1 = 1 / 99 := by
    rw [← Nat.cast_one (R := ℝ), linearBalducci_oneYrMort_of_lt (k := 1) (by omega)]
    norm_num
  have hcs2_val : condSurvival (balducciTableMeasure errataLinearTable) id 0 2 = 98 / 100 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, linearBalducci_condSurvival_of_le (by omega)]
    norm_num
  have hdiff :
      (∫ ω, (Set.Ico ((0 : ℝ) + (1 : ℝ) / (2 : ℝ))
            ((2 : ℝ) + (0 : ℝ) + (1 : ℝ) / (2 : ℝ))).indicator
              (fun t ↦ ((⌊(2 : ℝ) * t + 1⌋₊ : ℝ) * discountFactor 0 ^ t) ^ 1)
              (futureLifetime id 0 ω) ∂(condAtAge (balducciTableMeasure errataLinearTable) id 0)) -
        prop6PrintedSum (balducciTableMeasure errataLinearTable) id 0 0 2 0 2 1 1 =
      (3 : ℝ) * (98 / 100) * (1 / (1 - (1 : ℝ) / 99) - 1 / (1 - (1 / 2) * (1 / 99))) := by
    rw [heval, prop6PrintedSum_def]
    simp only [forceOfInterest_zero, zero_mul, sub_zero, discountFactor_zero, Real.one_rpow,
      one_pow, mul_one, pow_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, add_zero]
    rw [show Finset.Ico (0 : ℕ) (2 + 0) = {0, 1} by decide,
      show Finset.Ico (0 + 1 : ℕ) (2 + 0) = {1} by decide,
      show Finset.range (2 : ℕ) = {0, 1} by decide,
      show Finset.range (1 : ℕ) = {0} by decide]
    simp only [Finset.sum_singleton, Finset.sum_pair (by omega : (0 : ℕ) ≠ 1),
      Nat.cast_zero, Nat.cast_one, zero_add]
    have hcs2' : condSurvival (balducciTableMeasure errataLinearTable) id 0 (1 + 1) = 98 / 100 := by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hcs2_val
    have hq1' : oneYrMort (balducciTableMeasure errataLinearTable) id 1 = 1 / 99 := hq1_val
    rw [hcs2', hq1']
    ring
  have hpos :
      0 < (3 : ℝ) * (98 / 100) * (1 / (1 - (1 : ℝ) / 99) - 1 / (1 - (1 / 2) * (1 / 99))) := by
    norm_num
  have hlt : prop6PrintedSum (balducciTableMeasure errataLinearTable) id 0 0 2 0 2 1 1 <
      ∫ ω, (Set.Ico ((0 : ℝ) + (1 : ℝ) / (2 : ℝ))
          ((2 : ℝ) + (0 : ℝ) + (1 : ℝ) / (2 : ℝ))).indicator
            (fun t ↦ ((⌊(2 : ℝ) * t + 1⌋₊ : ℝ) * discountFactor 0 ^ t) ^ 1)
            (futureLifetime id 0 ω) ∂(condAtAge (balducciTableMeasure errataLinearTable) id 0) := by
    linarith
  exact ⟨hprob, hpdf, hBal, hx0, by norm_num, hp, hpend', hlt, hlt.ne⟩

/-- Counterexample isolating the boundary exponential-integral sum on a one-year horizon (`n = 1`):
on the linear mortality table with `x = 0, l = 0, n = 1, j = 3, n₁ = 1, m = 1, i = 1 / 20`, no
intermediate years exist, yet replacing `Finset.range 1` by `Finset.Ico 1 3` in the boundary `Ei`
sum makes `prop6PrintedSum` strictly less than the true conditional expectation. -/
theorem prop6_printed_boundary_ei_counterexample :
    ∀ P : Measure ℝ,
      P = balducciTableMeasure (fun k : ℕ ↦ if k ≤ 100 then ((100 : ℝ) - k) / 100 else 0) →
      IsProbabilityMeasure P ∧ HasPDF id P volume ∧ IsBalducciInterpolated P id ∧
        0 < lifetimeSurvival P id 0 ∧ (-1 : ℝ) < 1 / 20 ∧
        (∀ k ∈ Finset.Ico (0 : ℕ) 1,
          0 < oneYrSurv P id ((0 : ℝ) + k) ∧ 0 < oneYrMort P id ((0 : ℝ) + k)) ∧
        (0 < oneYrSurv P id ((0 : ℝ) + 1) ∧ 0 < oneYrMort P id ((0 : ℝ) + 1)) ∧
        (∀ d ∈ Finset.range 3, 0 < balducciSubEiDiff P id 0 1 (forceOfInterest (1 / 20)) d 3) ∧
        4 * balducciSubEiDiff P id 0 1 (forceOfInterest (1 / 20)) 0 3 <
          5 * balducciSubEiDiff P id 0 1 (forceOfInterest (1 / 20)) 1 3 +
            6 * balducciSubEiDiff P id 0 1 (forceOfInterest (1 / 20)) 2 3 ∧
        prop6PrintedSum P id (1 / 20) 0 3 0 1 1 1 <
          ∫ ω, (Set.Ico ((0 : ℝ) + (1 : ℝ) / (3 : ℝ))
              ((1 : ℝ) + (0 : ℝ) + (1 : ℝ) / (3 : ℝ))).indicator
                (fun t ↦ ((⌊(3 : ℝ) * t + 1⌋₊ : ℝ) * discountFactor (1 / 20) ^ t) ^ 1)
                (futureLifetime id 0 ω) ∂(condAtAge P id 0) ∧
        prop6PrintedSum P id (1 / 20) 0 3 0 1 1 1 ≠
          ∫ ω, (Set.Ico ((0 : ℝ) + (1 : ℝ) / (3 : ℝ))
              ((1 : ℝ) + (0 : ℝ) + (1 : ℝ) / (3 : ℝ))).indicator
                (fun t ↦ ((⌊(3 : ℝ) * t + 1⌋₊ : ℝ) * discountFactor (1 / 20) ^ t) ^ 1)
                (futureLifetime id 0 ω) ∂(condAtAge P id 0) := by
  rintro P rfl
  rw [errataLinearTable_eq_fun]
  obtain ⟨hprob, hpdf, hBal, hx0⟩ := linearBalducci_core
  have hi : (-1 : ℝ) < 1 / 20 := by norm_num
  have hδ : 0 < forceOfInterest (1 / 20) := (forceOfInterest_pos_iff hi).mpr (by norm_num)
  have hp := linearBalducci_Ico_pos (n := 1) (by omega)
  have hpend := linearBalducci_pos_at (k := 1) (by omega)
  have hpend' : 0 < oneYrSurv (balducciTableMeasure errataLinearTable) id ((0 : ℝ) + 1) ∧
      0 < oneYrMort (balducciTableMeasure errataLinearTable) id ((0 : ℝ) + 1) := by
    simpa using hpend
  have hp1_val : oneYrSurv (balducciTableMeasure errataLinearTable) id ((0 : ℝ) + 1) = 98 / 99 := by
    rw [zero_add, ← Nat.cast_one (R := ℝ), linearBalducci_oneYrSurv_of_lt (k := 1) (by omega)]
    norm_num
  have hq1_val : oneYrMort (balducciTableMeasure errataLinearTable) id ((0 : ℝ) + 1) = 1 / 99 := by
    rw [zero_add, ← Nat.cast_one (R := ℝ), linearBalducci_oneYrMort_of_lt (k := 1) (by omega)]
    norm_num
  have hpq1 : oneYrSurv (balducciTableMeasure errataLinearTable) id ((0 : ℝ) + 1) /
      oneYrMort (balducciTableMeasure errataLinearTable) id ((0 : ℝ) + 1) = 98 := by
    rw [hp1_val, hq1_val]; norm_num
  let δ := forceOfInterest (1 / 20)
  have hei_eq : ∀ d : ℕ,
      balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ d 3 =
        Real.cauchyExpIntegral (-δ * (98 + ((d : ℝ) + 1) / 3)) -
          Real.cauchyExpIntegral (-δ * (98 + (d : ℝ) / 3)) := fun d ↦ by
    rw [balducciSubEiDiff_def,
      show (0 : ℝ) + ((1 : ℕ) : ℝ) = (0 : ℝ) + 1 by norm_num, hpq1]
    norm_num
  have hei_pos : ∀ d ∈ Finset.range 3,
      0 < balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ d 3 := by
    intro d _
    rw [hei_eq d]
    have ha : 0 < (98 : ℝ) + (d : ℝ) / 3 := by positivity
    have hab : (98 : ℝ) + (d : ℝ) / 3 ≤ 98 + ((d : ℝ) + 1) / 3 := by linarith
    have hlo := (cauchyExpIntegral_sub_bounds hδ ha hab).1
    have hterm_pos : 0 < (98 + ((d : ℝ) + 1) / 3 - (98 + (d : ℝ) / 3)) *
        (Real.exp (-δ * (98 + ((d : ℝ) + 1) / 3)) / (98 + ((d : ℝ) + 1) / 3)) := by
      have hdiff_pos : (0 : ℝ) < 98 + ((d : ℝ) + 1) / 3 - (98 + (d : ℝ) / 3) := by linarith
      exact mul_pos hdiff_pos (div_pos (Real.exp_pos _) (by positivity))
    exact hterm_pos.trans_le hlo
  have h0_le : balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 0 3 ≤
      (1 / 3 : ℝ) * (Real.exp (-δ * 98) / 98) := by
    rw [hei_eq 0]
    have hhi := (cauchyExpIntegral_sub_bounds hδ (by norm_num : (0 : ℝ) < 98 + (0 : ℕ) / 3)
      (by norm_num : (98 : ℝ) + (0 : ℕ) / 3 ≤ 98 + ((0 : ℕ) + 1) / 3)).2
    have hhi' : Real.cauchyExpIntegral (-δ * (98 + ((0 : ℕ) + 1) / 3)) -
        Real.cauchyExpIntegral (-δ * (98 + (0 : ℕ) / 3)) ≤
        (1 / 3 : ℝ) * (Real.exp (-δ * 98) / 98) := by
      simpa [δ] using hhi
    exact hhi'
  have h1_ge : (1 / 3 : ℝ) * (Real.exp (-δ * 99) / 99) ≤
      balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 1 3 := by
    rw [hei_eq 1]
    have hlo := (cauchyExpIntegral_sub_bounds hδ (by norm_num : (0 : ℝ) < 98 + (1 : ℕ) / 3)
      (by norm_num : (98 : ℝ) + (1 : ℕ) / 3 ≤ 98 + ((1 : ℕ) + 1) / 3)).1
    have hmono : Real.exp (-δ * 99) / 99 ≤
        Real.exp (-δ * (98 + ((1 : ℕ) + 1 : ℝ) / 3)) / (98 + ((1 : ℕ) + 1 : ℝ) / 3) :=
      div_le_div₀ (Real.exp_nonneg _)
        (Real.exp_le_exp.mpr (by push_cast; nlinarith [hδ])) (by norm_num) (by norm_num)
    calc (1 / 3 : ℝ) * (Real.exp (-δ * 99) / 99)
        ≤ (98 + ((1 : ℕ) + 1 : ℝ) / 3 - (98 + (1 : ℕ) / 3)) *
            (Real.exp (-δ * (98 + ((1 : ℕ) + 1 : ℝ) / 3)) / (98 + ((1 : ℕ) + 1 : ℝ) / 3)) := by
          have hstep : (1 / 3 : ℝ) = 98 + ((1 : ℕ) + 1 : ℝ) / 3 - (98 + (1 : ℕ) / 3) := by
            norm_num
          rw [← hstep]
          exact mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ ≤ Real.cauchyExpIntegral (-δ * (98 + ((1 : ℕ) + 1) / 3)) -
            Real.cauchyExpIntegral (-δ * (98 + (1 : ℕ) / 3)) := by
          simpa [δ] using hlo
  have h2_ge : (1 / 3 : ℝ) * (Real.exp (-δ * 99) / 99) ≤
      balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 2 3 := by
    rw [hei_eq 2]
    have hlo := (cauchyExpIntegral_sub_bounds hδ (by norm_num : (0 : ℝ) < 98 + (2 : ℕ) / 3)
      (by norm_num : (98 : ℝ) + (2 : ℕ) / 3 ≤ 98 + ((2 : ℕ) + 1) / 3)).1
    calc (1 / 3 : ℝ) * (Real.exp (-δ * 99) / 99)
        = (98 + ((2 : ℕ) + 1 : ℝ) / 3 - (98 + (2 : ℕ) / 3)) *
            (Real.exp (-δ * (98 + ((2 : ℕ) + 1 : ℝ) / 3)) /
              (98 + ((2 : ℕ) + 1 : ℝ) / 3)) := by
          norm_num
      _ ≤ Real.cauchyExpIntegral (-δ * (98 + ((2 : ℕ) + 1) / 3)) -
            Real.cauchyExpIntegral (-δ * (98 + (2 : ℕ) / 3)) := by
          simpa [δ] using hlo
  have hexp99 : Real.exp (-δ * 99) = (20 / 21 : ℝ) * Real.exp (-δ * 98) := by
    have hstep : Real.exp (-δ * 99) = Real.exp (-δ) * Real.exp (-δ * 98) := by
      rw [← Real.exp_add]; congr 1; ring
    have hν : Real.exp (-δ) = (20 / 21 : ℝ) := by
      dsimp [δ]
      rw [exp_neg_forceOfInterest hi, discountFactor_def]
      norm_num
    rw [hstep, hν]
  have hei_cmp :
      4 * balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 0 3 <
        5 * balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 1 3 +
          6 * balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 2 3 := by
    have hexp_pos : 0 < Real.exp (-δ * 98) := Real.exp_pos _
    have hlo_all : (20 / 567 : ℝ) * Real.exp (-δ * 98) ≤
        5 * balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 1 3 +
          6 * balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 2 3 := by
      calc (20 / 567 : ℝ) * Real.exp (-δ * 98)
          = 5 * ((1 / 3 : ℝ) * ((20 / 21 : ℝ) * Real.exp (-δ * 98) / 99)) +
              6 * ((1 / 3 : ℝ) * ((20 / 21 : ℝ) * Real.exp (-δ * 98) / 99)) := by ring
        _ = 5 * ((1 / 3 : ℝ) * (Real.exp (-δ * 99) / 99)) +
              6 * ((1 / 3 : ℝ) * (Real.exp (-δ * 99) / 99)) := by rw [hexp99]
        _ ≤ 5 * balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 1 3 +
              6 * balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 2 3 := by
            gcongr
    have hhi_all : 4 * balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 0 3 ≤
        (2 / 147 : ℝ) * Real.exp (-δ * 98) := by
      calc 4 * balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 0 3
          ≤ 4 * ((1 / 3 : ℝ) * (Real.exp (-δ * 98) / 98)) := by gcongr
        _ = (2 / 147 : ℝ) * Real.exp (-δ * 98) := by ring
    nlinarith
  have heval := expectation_subannual_increasing_discountFactor_pow_balducci hBal (x := 0) (l := 0)
    (n := 1) (j := 3) (n₁ := 1) (by simpa using hx0) hi (by omega) (by omega) (by omega)
    (fun k hk ↦ by simpa using (hp k hk).1) (fun k hk ↦ by simpa using (hp k hk).2)
    (fun _ ↦ by simpa using hpend'.1) (fun _ ↦ by simpa using hpend'.2) 1
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at heval
  let C : ℝ := δ * (1 : ℝ) * condSurvival (balducciTableMeasure errataLinearTable) id 0 2 *
    (discountFactor (1 / 20) ^
        (2 - 1 / oneYrMort (balducciTableMeasure errataLinearTable) id ((0 : ℝ) + 1)) /
      oneYrMort (balducciTableMeasure errataLinearTable) id ((0 : ℝ) + 1))
  have hC_pos : 0 < C := by
    have hcs2 : 0 < condSurvival (balducciTableMeasure errataLinearTable) id 0 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, linearBalducci_condSurvival_of_le (by omega)]
      norm_num
    dsimp [C]
    exact mul_pos (mul_pos (mul_pos hδ one_pos) hcs2)
      (div_pos (Real.rpow_pos_of_pos (discountFactor_pos hi) _) hpend'.2)
  have hdiff :
      (∫ ω, (Set.Ico ((0 : ℝ) + (1 : ℝ) / (3 : ℝ))
            ((1 : ℝ) + (0 : ℝ) + (1 : ℝ) / (3 : ℝ))).indicator
              (fun t ↦ ((⌊(3 : ℝ) * t + 1⌋₊ : ℝ) * discountFactor (1 / 20) ^ t) ^ 1)
              (futureLifetime id 0 ω) ∂(condAtAge (balducciTableMeasure errataLinearTable) id 0)) -
        prop6PrintedSum (balducciTableMeasure errataLinearTable) id (1 / 20) 0 3 0 1 1 1 =
      C * (5 * balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 1 3 +
          6 * balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 2 3 -
          4 * balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 0 3) := by
    rw [heval, prop6PrintedSum_def]
    rw [show Finset.Ico (0 + 1 : ℕ) (1 + 0) = ∅ by decide,
      show Finset.Ico (0 : ℕ) (1 + 0) = {0} by decide,
      show Finset.Ico (1 : ℕ) 3 = {1, 2} by decide,
      show Finset.range (1 : ℕ) = {0} by decide]
    simp only [Finset.sum_empty, Finset.sum_singleton,
      Finset.sum_pair (by omega : (1 : ℕ) ≠ 2),
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, zero_add,
      pow_one, one_mul, mul_zero, sub_zero]
    dsimp [C, δ]
    ring_nf
  have hdiff_pos :
      0 < C * (5 * balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 1 3 +
          6 * balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 2 3 -
          4 * balducciSubEiDiff (balducciTableMeasure errataLinearTable) id 0 1 δ 0 3) :=
    mul_pos hC_pos (sub_pos.mpr hei_cmp)
  have hlt : prop6PrintedSum (balducciTableMeasure errataLinearTable) id (1 / 20) 0 3 0 1 1 1 <
      ∫ ω, (Set.Ico ((0 : ℝ) + (1 : ℝ) / (3 : ℝ))
          ((1 : ℝ) + (0 : ℝ) + (1 : ℝ) / (3 : ℝ))).indicator
            (fun t ↦ ((⌊(3 : ℝ) * t + 1⌋₊ : ℝ) * discountFactor (1 / 20) ^ t) ^ 1)
            (futureLifetime id 0 ω) ∂(condAtAge (balducciTableMeasure errataLinearTable) id 0) := by
    linarith
  exact ⟨hprob, hpdf, hBal, hx0, hi, hp, hpend', hei_pos, hei_cmp, hlt, hlt.ne⟩

end ErratumThree

/-! ### Erratum 4: Zero-mortality limit of Proposition 4 summands in Remark 5 -/

section ErratumFour

/-- Counterexample at `k = 0`, `m = 1`, `i = 1 / 20` on the linear mortality table:
`condSurvival P id 0 0 = 1` and the second-sum exponential-integral summand converges as
$q \to 0^+$ to `-1 / 21`, not to the claimed limit `0`. -/
theorem remark5_ei_summand_counterexample_zero :
    ∀ P : Measure ℝ,
      P = balducciTableMeasure (fun k : ℕ ↦ if k ≤ 100 then ((100 : ℝ) - k) / 100 else 0) →
      IsProbabilityMeasure P ∧ HasPDF id P volume ∧ IsBalducciInterpolated P id ∧
        condSurvival P id 0 0 = 1 ∧
        Tendsto
          (fun q : ℝ ↦
            forceOfInterest (1 / 20) * (1 : ℝ) * ((1 - q) * condSurvival P id 0 0) *
              (((0 : ℕ) + 1 : ℝ) ^ 1) *
              (discountFactor (1 / 20) ^ ((1 : ℝ) * (1 + ((0 : ℕ) : ℝ) - 1 / q)) / q) *
              (Real.cauchyExpIntegral (-((1 : ℝ) * forceOfInterest (1 / 20)) * (1 - q) / q) -
                Real.cauchyExpIntegral (-((1 : ℝ) * forceOfInterest (1 / 20)) / q)))
          (𝓝[>] 0) (𝓝 (-1 / 21 : ℝ)) ∧
        ¬ Tendsto
          (fun q : ℝ ↦
            forceOfInterest (1 / 20) * (1 : ℝ) * ((1 - q) * condSurvival P id 0 0) *
              (((0 : ℕ) + 1 : ℝ) ^ 1) *
              (discountFactor (1 / 20) ^ ((1 : ℝ) * (1 + ((0 : ℕ) : ℝ) - 1 / q)) / q) *
              (Real.cauchyExpIntegral (-((1 : ℝ) * forceOfInterest (1 / 20)) * (1 - q) / q) -
                Real.cauchyExpIntegral (-((1 : ℝ) * forceOfInterest (1 / 20)) / q)))
          (𝓝[>] 0)
          (𝓝 (condSurvival P id 0 0 * ((0 : ℕ) : ℝ) ^ 1 *
            discountFactor (1 / 20) ^ (1 * (0 : ℕ)) * (discountFactor (1 / 20) ^ 1 - 1))) := by
  rintro P rfl
  rw [errataLinearTable_eq_fun]
  obtain ⟨hprob, hpdf, hBal, _⟩ := linearBalducci_core
  have hc : condSurvival (balducciTableMeasure errataLinearTable) id 0 0 = 1 := by
    simpa using linearBalducci_condSurvival_of_le (k := 0) (by omega)
  have htend := tendsto_propFour_ei_summand_at_zero_mort
    (c := condSurvival (balducciTableMeasure errataLinearTable) id 0 0) (k := 0) (m := 1)
    (by norm_num : (-1 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) ≠ 0) le_rfl
  have hlim_val : condSurvival (balducciTableMeasure errataLinearTable) id 0 0 *
      (((0 : ℕ) + 1 : ℝ) ^ 1) * discountFactor (1 / 20) ^ (1 * (0 : ℕ)) *
      (discountFactor (1 / 20) ^ 1 - 1) = (-1 / 21 : ℝ) := by
    rw [hc, discountFactor_def]
    norm_num
  rw [hlim_val] at htend
  refine ⟨hprob, hpdf, hBal, hc, ?_, ?_⟩
  · simpa using htend
  · intro hclaimed
    have heq := tendsto_nhds_unique (by simpa using htend) hclaimed
    rw [hc] at heq
    norm_num at heq

/-- Counterexample at `k = 1`, `m = 1`, `i = 1 / 20` on the linear mortality table for the
second-sum exponential-integral summand: `condSurvival P id 0 1 = 99 / 100` and the summand
converges as $q \to 0^+$ to `-22 / 245`, not to the claimed limit `-11 / 245`. -/
theorem remark5_ei_summand_counterexample_one :
    ∀ P : Measure ℝ,
      P = balducciTableMeasure (fun k : ℕ ↦ if k ≤ 100 then ((100 : ℝ) - k) / 100 else 0) →
      IsProbabilityMeasure P ∧ HasPDF id P volume ∧ IsBalducciInterpolated P id ∧
        condSurvival P id 0 1 = 99 / 100 ∧
        Tendsto
          (fun q : ℝ ↦
            forceOfInterest (1 / 20) * (1 : ℝ) * ((1 - q) * condSurvival P id 0 1) *
              (((1 : ℕ) + 1 : ℝ) ^ 1) *
              (discountFactor (1 / 20) ^ ((1 : ℝ) * (1 + ((1 : ℕ) : ℝ) - 1 / q)) / q) *
              (Real.cauchyExpIntegral (-((1 : ℝ) * forceOfInterest (1 / 20)) * (1 - q) / q) -
                Real.cauchyExpIntegral (-((1 : ℝ) * forceOfInterest (1 / 20)) / q)))
          (𝓝[>] 0) (𝓝 (-22 / 245 : ℝ)) ∧
        ¬ Tendsto
          (fun q : ℝ ↦
            forceOfInterest (1 / 20) * (1 : ℝ) * ((1 - q) * condSurvival P id 0 1) *
              (((1 : ℕ) + 1 : ℝ) ^ 1) *
              (discountFactor (1 / 20) ^ ((1 : ℝ) * (1 + ((1 : ℕ) : ℝ) - 1 / q)) / q) *
              (Real.cauchyExpIntegral (-((1 : ℝ) * forceOfInterest (1 / 20)) * (1 - q) / q) -
                Real.cauchyExpIntegral (-((1 : ℝ) * forceOfInterest (1 / 20)) / q)))
          (𝓝[>] 0)
          (𝓝 (condSurvival P id 0 1 * ((1 : ℕ) : ℝ) ^ 1 *
            discountFactor (1 / 20) ^ (1 * (1 : ℕ)) * (discountFactor (1 / 20) ^ 1 - 1))) := by
  rintro P rfl
  rw [errataLinearTable_eq_fun]
  obtain ⟨hprob, hpdf, hBal, _⟩ := linearBalducci_core
  have hc : condSurvival (balducciTableMeasure errataLinearTable) id 0 1 = 99 / 100 := by
    rw [← Nat.cast_one (R := ℝ), linearBalducci_condSurvival_of_le (by omega)]
    norm_num
  have htend := tendsto_propFour_ei_summand_at_zero_mort
    (c := condSurvival (balducciTableMeasure errataLinearTable) id 0 1) (k := 1) (m := 1)
    (by norm_num : (-1 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) ≠ 0) le_rfl
  have hlim_val : condSurvival (balducciTableMeasure errataLinearTable) id 0 1 *
      (((1 : ℕ) + 1 : ℝ) ^ 1) * discountFactor (1 / 20) ^ (1 * (1 : ℕ)) *
      (discountFactor (1 / 20) ^ 1 - 1) = (-22 / 245 : ℝ) := by
    rw [hc, discountFactor_def]
    norm_num
  rw [hlim_val] at htend
  refine ⟨hprob, hpdf, hBal, hc, ?_, ?_⟩
  · simpa using htend
  · intro hclaimed
    have heq := tendsto_nhds_unique (by simpa using htend) hclaimed
    rw [hc, discountFactor_def] at heq
    norm_num at heq

/-- Counterexample at `k = 1`, `m = 1`, `i = 1 / 20` on the linear mortality table for the
combined $k$-th summand: `condSurvival P id 0 1 = 99 / 100` and the combined summand converges as
$q \to 0^+$ to `0`, not to the claimed limit `-11 / 245`. -/
theorem remark5_total_summand_counterexample_one :
    ∀ P : Measure ℝ,
      P = balducciTableMeasure (fun k : ℕ ↦ if k ≤ 100 then ((100 : ℝ) - k) / 100 else 0) →
      IsProbabilityMeasure P ∧ HasPDF id P volume ∧ IsBalducciInterpolated P id ∧
        condSurvival P id 0 1 = 99 / 100 ∧
        Tendsto
          (fun q : ℝ ↦
            condSurvival P id 0 1 * (((1 : ℕ) + 1 : ℝ) ^ 1) *
                discountFactor (1 / 20) ^ (1 * (1 : ℕ)) *
                (1 - (1 - q) * discountFactor (1 / 20) ^ 1) +
              forceOfInterest (1 / 20) * (1 : ℝ) * ((1 - q) * condSurvival P id 0 1) *
                (((1 : ℕ) + 1 : ℝ) ^ 1) *
                (discountFactor (1 / 20) ^ ((1 : ℝ) * (1 + ((1 : ℕ) : ℝ) - 1 / q)) / q) *
                (Real.cauchyExpIntegral (-((1 : ℝ) * forceOfInterest (1 / 20)) * (1 - q) / q) -
                  Real.cauchyExpIntegral (-((1 : ℝ) * forceOfInterest (1 / 20)) / q)))
          (𝓝[>] 0) (𝓝 0) ∧
        ¬ Tendsto
          (fun q : ℝ ↦
            condSurvival P id 0 1 * (((1 : ℕ) + 1 : ℝ) ^ 1) *
                discountFactor (1 / 20) ^ (1 * (1 : ℕ)) *
                (1 - (1 - q) * discountFactor (1 / 20) ^ 1) +
              forceOfInterest (1 / 20) * (1 : ℝ) * ((1 - q) * condSurvival P id 0 1) *
                (((1 : ℕ) + 1 : ℝ) ^ 1) *
                (discountFactor (1 / 20) ^ ((1 : ℝ) * (1 + ((1 : ℕ) : ℝ) - 1 / q)) / q) *
                (Real.cauchyExpIntegral (-((1 : ℝ) * forceOfInterest (1 / 20)) * (1 - q) / q) -
                  Real.cauchyExpIntegral (-((1 : ℝ) * forceOfInterest (1 / 20)) / q)))
          (𝓝[>] 0)
          (𝓝 (condSurvival P id 0 1 * ((1 : ℕ) : ℝ) ^ 1 *
            discountFactor (1 / 20) ^ (1 * (1 : ℕ)) * (discountFactor (1 / 20) ^ 1 - 1))) := by
  rintro P rfl
  rw [errataLinearTable_eq_fun]
  obtain ⟨hprob, hpdf, hBal, _⟩ := linearBalducci_core
  have hc : condSurvival (balducciTableMeasure errataLinearTable) id 0 1 = 99 / 100 := by
    rw [← Nat.cast_one (R := ℝ), linearBalducci_condSurvival_of_le (by omega)]
    norm_num
  have htend := tendsto_propFour_total_summand_at_zero_mort
    (c := condSurvival (balducciTableMeasure errataLinearTable) id 0 1) (k := 1) (m := 1)
    (by norm_num : (-1 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) ≠ 0) le_rfl
  refine ⟨hprob, hpdf, hBal, hc, ?_, ?_⟩
  · simpa using htend
  · intro hclaimed
    have heq := tendsto_nhds_unique (by simpa using htend) hclaimed
    rw [hc, discountFactor_def] at heq
    norm_num at heq

end ErratumFour

end Papers.arxiv_2501_03794
