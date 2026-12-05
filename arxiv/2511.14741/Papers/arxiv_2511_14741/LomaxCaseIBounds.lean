module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared N. Lakhani, "Pseudo-Poisson
   Distributions with Nonlinear Conditional Rates", arXiv:2511.14741,
   https://arxiv.org/abs/2511.14741. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14741.LomaxCaseIIntervals
public import Papers.arxiv_2511_14741.LomaxCaseIVBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Lomax Case I (`β' = -1`) Global Correlation Bounds, Witness, and Table 2 Summary

Formalizes the sharp global negative-correlation bounds `-(482 / 1000) < lomaxRho α' (-1) γ' δ' 1
< 0` and concrete Table 2 witness `lomaxRho (76804 / 100000) (-1) (1 / 100000) 1 1 <
-(4816 / 10000)` from Section 3.4 and Table 2 of `arXiv:2511.14741` (Jared N. Lakhani,
"Pseudo-Poisson Distributions with Nonlinear Conditional Rates") under standard Lean axioms. Also
lifts the Case I negative bounds to `IsLomaxPseudoPoisson` and gives joint Table 2 non-vacuity
witnesses.
-/

public section

namespace Papers.arxiv_2511_14741

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Nat

/-! ### 1. Taylor and Poisson indicator helpers -/

private def t8q (x : ℚ) : ℚ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
    x ^ 6 / 720 + x ^ 7 / 5040 + x ^ 8 / 40320

private def t9q (x : ℚ) : ℚ := t8q x + x ^ 9 / 326592

private lemma t8q_le_exp {x : ℚ} (hx : 0 ≤ x) : (t8q x : ℝ) ≤ Real.exp (x : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx) 9
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; push_cast [t8q]; linarith

private lemma exp_le_t9q {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (x : ℝ) ≤ (t9q x : ℝ) := by
  have h := Real.exp_bound' (show (0 : ℝ) ≤ (x : ℝ) by exact_mod_cast h0)
    (show (x : ℝ) ≤ 1 by exact_mod_cast h1) (by norm_num : 0 < 9)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h; push_cast [t9q, t8q]; linarith

private lemma integrable_indicator_zero (α' : ℝ) :
    Integrable (fun x : ℕ ↦ if x = 0 then (1 : ℝ) else 0) (poissonMeasure α'.toNNReal) :=
  Integrable.of_bound measurable_from_nat.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by split_ifs <;> norm_num)

private lemma integral_indicator_zero {α' : ℝ} (hα : 0 ≤ α') :
    ∫ x : ℕ, (if x = 0 then (1 : ℝ) else 0) ∂poissonMeasure α'.toNNReal = Real.exp (-α') := by
  rw [integral_poissonMeasure' (integrable_indicator_zero α'),
    tsum_eq_single 0 (fun b hb ↦ by simp [hb])]
  simp [Real.coe_toNNReal _ hα]

/-! ### 2. Covariance splitting and small-α' variance lower bounds -/

private lemma lomax_varRate_eq_case1_neg {α' γ' δ' : ℝ}
    (hp : IsLomaxParams α' (-1) γ' δ' 1) :
    Var[fun x₁ : ℕ ↦ (lomaxCondRateNN (-1) γ' δ' 1 x₁ : ℝ); poissonMeasure α'.toNNReal] =
      Real.exp (-α') * lomaxSeries 2 γ' α' - (Real.exp (-α') * lomaxSeries 1 γ' α') ^ 2 := by
  have hvar := lomax_varSnd_eq_mean_add_varRate hp
  have hm : ∫ x₁ : ℕ, (lomaxCondRateNN (-1) γ' δ' 1 x₁ : ℝ) ∂poissonMeasure α'.toNNReal =
      lomaxMeanSnd α' (-1) γ' δ' 1 := by
    rw [← integral_snd_lomaxMeasure hp, lomaxMeasure_def, integral_snd_pseudoPoissonMeasure _ _
      ((memLp_lomaxCondRateNN hp).integrable one_le_two)]
  rw [hm, lomaxVarSnd_def, lomaxMeanSnd_def] at hvar
  simp only [neg_sq, one_pow, mul_one, neg_one_mul] at hvar
  linarith

private lemma lomaxCov_case1_neg_split {α' γ' : ℝ} (hα : 0 < α') (hγ : 0 < γ') :
    -lomaxCov α' (-1) γ' 1 / α' =
      Real.exp (-α') / (γ' + 1) +
        ∫ x₁ : ℕ, (if x₁ = 0 then (0 : ℝ) else
          (γ' / ((x₁ : ℝ) + γ')) / ((x₁ : ℝ) + γ' + 1)) ∂poissonMeasure α'.toNNReal := by
  let μ₀ := poissonMeasure α'.toNNReal
  let g : ℕ → ℝ := fun i ↦ γ' / ((γ' + (i : ℝ)) * (γ' + 1 + (i : ℝ)))
  have hg_bd : ∀ i : ℕ, ‖g i‖ ≤ 1 := fun i ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by
      have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      nlinarith)
  have hg_int : Integrable g μ₀ := Integrable.of_bound
    measurable_from_nat.aestronglyMeasurable 1 (Filter.Eventually.of_forall hg_bd)
  have hg_eq : -lomaxCov α' (-1) γ' 1 / α' = ∫ i : ℕ, g i ∂μ₀ := by
    rw [integral_poissonMeasure' hg_int]
    have hs1 := summable_lomaxSeries zero_le_one hγ α'
    have hs2 : Summable (fun i : ℕ ↦
        (γ' / (γ' + 1 + (i : ℝ))) ^ (1 : ℝ) * (α' ^ i / (i ! : ℝ))) :=
      ((summable_lomaxSeries zero_le_one (by positivity : 0 < γ' + 1) α').mul_left
        ((γ' / (γ' + 1)) ^ (1 : ℝ))).congr fun i ↦ by
          rw [Real.rpow_one, Real.rpow_one, ← mul_assoc]
          have hγ1 : γ' + 1 ≠ 0 := by positivity
          rw [show γ' / (γ' + 1) * ((γ' + 1) / ((i : ℝ) + (γ' + 1))) = γ' / (γ' + 1 + (i : ℝ)) by
            field_simp [hγ1]; ring, Real.rpow_one]
    have hcov : -lomaxCov α' (-1) γ' 1 / α' =
        Real.exp (-α') * ∑' i : ℕ, g i * (α' ^ i / (i ! : ℝ)) := by
      rw [lomaxCov_def, lomaxSeries_shift_eq_tsum hγ α', lomaxSeries_def, ← hs1.tsum_sub hs2]
      rw [show -(α' * (-1) / Real.exp α' *
          ∑' i : ℕ, ((γ' / ((i : ℝ) + γ')) ^ (1 : ℝ) * (α' ^ i / (i ! : ℝ)) -
            (γ' / (γ' + 1 + (i : ℝ))) ^ (1 : ℝ) * (α' ^ i / (i ! : ℝ)))) / α' =
          Real.exp (-α') * ∑' i : ℕ, ((γ' / ((i : ℝ) + γ')) ^ (1 : ℝ) * (α' ^ i / (i ! : ℝ)) -
            (γ' / (γ' + 1 + (i : ℝ))) ^ (1 : ℝ) * (α' ^ i / (i ! : ℝ))) by
        rw [Real.exp_neg]; field_simp [hα.ne', Real.exp_ne_zero α']]
      congr 1; refine tsum_congr fun i ↦ ?_
      rw [Real.rpow_one, Real.rpow_one]
      have h1 : (i : ℝ) + γ' ≠ 0 := by positivity
      have h2 : γ' + 1 + (i : ℝ) ≠ 0 := by positivity
      dsimp [g]; field_simp [h1, h2]; ring
    rw [hcov, ← tsum_mul_left]
    exact tsum_congr fun i ↦ by
      simp [g, Real.coe_toNNReal _ hα.le]; ring
  let g₀ : ℕ → ℝ := fun i ↦ if i = 0 then 1 / (γ' + 1) else 0
  let g₁ : ℕ → ℝ := fun i ↦ if i = 0 then 0 else (γ' / ((i : ℝ) + γ')) / ((i : ℝ) + γ' + 1)
  have hg₀_int : Integrable g₀ μ₀ := Integrable.of_bound
    measurable_from_nat.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun i ↦ by
      dsimp [g₀]; split_ifs
      · rw [abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      · simp)
  have hg₁_int : Integrable g₁ μ₀ := Integrable.of_bound
    measurable_from_nat.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun i ↦ by
      dsimp [g₁]; split_ifs
      · simp
      · rw [abs_of_nonneg (by positivity)]
        have hle1 : γ' / ((i : ℝ) + γ') ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])
        exact (div_le_one (by positivity)).mpr
          (hle1.trans (by linarith [Nat.cast_nonneg (α := ℝ) i])))
  have hg_split : g = fun i ↦ g₀ i + g₁ i := funext fun i ↦ by
    rcases i with _ | i
    · simp [g, g₀, g₁]; field_simp [hγ.ne']
    · simp only [g, g₀, g₁, Nat.succ_ne_zero, ↓reduceIte, zero_add]
      have h1 : ((i + 1 : ℕ) : ℝ) + γ' ≠ 0 := by positivity
      have h2 : ((i + 1 : ℕ) : ℝ) + γ' + 1 ≠ 0 := by positivity
      field_simp [h1, h2]; ring
  have hg₀_val : ∫ i : ℕ, g₀ i ∂μ₀ = Real.exp (-α') / (γ' + 1) := by
    rw [integral_poissonMeasure' hg₀_int, tsum_eq_single 0 (fun b hb ↦ by simp [g₀, hb])]
    simp [g₀, Real.coe_toNNReal _ hα.le, div_eq_mul_inv]
  rw [hg_eq, hg_split, integral_add hg₀_int hg₁_int, hg₀_val]

private lemma case1_cov_le_p0_of_le_5_4 {α' γ' : ℝ} (hα : 0 < α') (h54 : α' ≤ 5 / 4)
    (hγ : 0 < γ') :
    -lomaxCov α' (-1) γ' 1 / α' ≤ Real.exp (-α') := by
  let g : ℕ → ℝ := fun i ↦ γ' / ((γ' + (i : ℝ)) * (γ' + 1 + (i : ℝ)))
  have hcov : -lomaxCov α' (-1) γ' 1 / α' =
      Real.exp (-α') * ∑' i : ℕ, g i * (α' ^ i / (i ! : ℝ)) := by
    rw [lomaxCov_def, lomaxSeries_shift_eq_tsum hγ α', lomaxSeries_def]
    have hs1 := summable_lomaxSeries zero_le_one hγ α'
    have hs2 : Summable (fun i : ℕ ↦
        (γ' / (γ' + 1 + (i : ℝ))) ^ (1 : ℝ) * (α' ^ i / (i ! : ℝ))) :=
      ((summable_lomaxSeries zero_le_one (by positivity : 0 < γ' + 1) α').mul_left
        ((γ' / (γ' + 1)) ^ (1 : ℝ))).congr fun i ↦ by
          rw [Real.rpow_one, Real.rpow_one, ← mul_assoc]
          have hγ1 : γ' + 1 ≠ 0 := by positivity
          rw [show γ' / (γ' + 1) * ((γ' + 1) / ((i : ℝ) + (γ' + 1))) = γ' / (γ' + 1 + (i : ℝ)) by
            field_simp [hγ1]; ring, Real.rpow_one]
    rw [← hs1.tsum_sub hs2, show -(α' * (-1) / Real.exp α' *
        ∑' i : ℕ, ((γ' / ((i : ℝ) + γ')) ^ (1 : ℝ) * (α' ^ i / (i ! : ℝ)) -
          (γ' / (γ' + 1 + (i : ℝ))) ^ (1 : ℝ) * (α' ^ i / (i ! : ℝ)))) / α' =
        Real.exp (-α') * ∑' i : ℕ, ((γ' / ((i : ℝ) + γ')) ^ (1 : ℝ) * (α' ^ i / (i ! : ℝ)) -
          (γ' / (γ' + 1 + (i : ℝ))) ^ (1 : ℝ) * (α' ^ i / (i ! : ℝ))) by
      rw [Real.exp_neg]; field_simp [hα.ne', Real.exp_ne_zero α']]
    congr 1; refine tsum_congr fun i ↦ ?_
    rw [Real.rpow_one, Real.rpow_one]
    have h1 : (i : ℝ) + γ' ≠ 0 := by positivity
    have h2 : γ' + 1 + (i : ℝ) ≠ 0 := by positivity
    dsimp [g]; field_simp [h1, h2]; ring
  have hg_sum : Summable (fun i : ℕ ↦ g i * (α' ^ i / (i ! : ℝ))) :=
    (Real.summable_pow_div_factorial α').of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦
      mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by
        have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; nlinarith))
  have hs11 : Summable (fun i : ℕ ↦ (1 / ((i : ℝ) + 1)) * (α' ^ i / (i ! : ℝ))) := by
    simpa [Real.rpow_one] using summable_lomaxSeries zero_le_one one_pos α'
  have h11_tail : ∑' j : ℕ, (1 / (((j + 1 : ℕ) : ℝ) + 1)) * (α' ^ (j + 1) / ((j + 1)! : ℝ)) =
      (Real.exp α' - 1) / α' - 1 := by
    have h := hs11.tsum_eq_zero_add
    rw [show ∑' i : ℕ, (1 / ((i : ℝ) + 1)) * (α' ^ i / (i ! : ℝ)) = lomaxSeries 1 1 α' by
      rw [lomaxSeries_def]; exact tsum_congr fun _ ↦ by simp [Real.rpow_one]] at h
    rw [lomaxCaseI_series_one_one_closed hα.ne'] at h
    simp only [Nat.cast_zero, zero_add, div_one, pow_zero, Nat.factorial_zero] at h
    linarith
  have h11_le1 : (Real.exp α' - 1) / α' - 1 ≤ 1 := by
    have hexp := lomaxCaseI_exp_le_one_add_two_mul hα.le h54
    rw [sub_le_iff_le_add, div_le_iff₀ hα]; linarith
  have htail_le : ∑' j : ℕ, g (j + 1) * (α' ^ (j + 1) / ((j + 1)! : ℝ)) ≤
      (γ' / (γ' + 1)) * ((Real.exp α' - 1) / α' - 1) := by
    rw [← h11_tail, ← tsum_mul_left]
    refine ((summable_nat_add_iff 1).mpr hg_sum).tsum_le_tsum (fun j ↦ ?_)
      (((summable_nat_add_iff 1).mpr hs11).mul_left _)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    dsimp [g]
    have h1 : γ' / (γ' + ((j + 1 : ℕ) : ℝ)) ≤ γ' / (γ' + 1) :=
      div_le_div_of_nonneg_left hγ.le (by positivity) (by push_cast; linarith)
    have h2 : 1 / (γ' + 1 + ((j + 1 : ℕ) : ℝ)) ≤ 1 / (((j + 1 : ℕ) : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    calc γ' / ((γ' + ((j + 1 : ℕ) : ℝ)) * (γ' + 1 + ((j + 1 : ℕ) : ℝ)))
        = (γ' / (γ' + ((j + 1 : ℕ) : ℝ))) * (1 / (γ' + 1 + ((j + 1 : ℕ) : ℝ))) := by
          rw [div_mul_div_comm, mul_one]
      _ ≤ (γ' / (γ' + 1)) * (1 / (((j + 1 : ℕ) : ℝ) + 1)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
  have hg0 : g 0 * (α' ^ 0 / ((0 : ℕ)! : ℝ)) = 1 - γ' / (γ' + 1) := by
    dsimp [g]; have hγ1 : γ' + 1 ≠ 0 := by positivity
    simp; field_simp [hγ.ne', hγ1]; ring
  rw [hcov, hg_sum.tsum_eq_zero_add, hg0]
  have hsum_le : (1 - γ' / (γ' + 1)) +
      ∑' j : ℕ, g (j + 1) * (α' ^ (j + 1) / ((j + 1)! : ℝ)) ≤ 1 := by
    have hγr : 0 ≤ γ' / (γ' + 1) := by positivity
    nlinarith
  exact mul_le_of_le_one_right (Real.exp_pos (-α')).le hsum_le

private lemma lomaxRatio_bounds {γ' : ℝ} (hγ : 0 < γ') (x₁ : ℕ) :
    0 ≤ γ' / ((x₁ : ℝ) + γ') ∧ γ' / ((x₁ : ℝ) + γ') ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) x₁])⟩

private lemma lomax_m1_eq_integral {α' γ' : ℝ} (hα : 0 ≤ α') (hγ : 0 < γ') :
    Real.exp (-α') * lomaxSeries 1 γ' α' =
      ∫ x : ℕ, γ' / ((x : ℝ) + γ') ∂poissonMeasure α'.toNNReal := by
  simpa [Real.rpow_one] using (integral_lomaxRatio_poissonMeasure hα hγ zero_le_one).symm

private lemma lomax_m2_eq_integral {α' γ' : ℝ} (hα : 0 ≤ α') (hγ : 0 < γ') :
    Real.exp (-α') * lomaxSeries 2 γ' α' =
      ∫ x : ℕ, (γ' / ((x : ℝ) + γ')) ^ 2 ∂poissonMeasure α'.toNNReal := by
  have h := (integral_lomaxRatio_poissonMeasure hα hγ zero_le_two).symm
  simpa [show (fun x₁ : ℕ ↦ (γ' / ((x₁ : ℝ) + γ')) ^ (2 : ℝ)) =
      fun x₁ : ℕ ↦ (γ' / ((x₁ : ℝ) + γ')) ^ 2 from funext fun x₁ ↦ Real.rpow_two _] using h

private lemma integrable_lomaxRatio {α' γ' : ℝ} (hγ : 0 < γ') :
    Integrable (fun x₁ : ℕ ↦ γ' / ((x₁ : ℝ) + γ')) (poissonMeasure α'.toNNReal) :=
  Integrable.of_bound measurable_from_nat.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (lomaxRatio_bounds hγ x).1]; exact (lomaxRatio_bounds hγ x).2)

private lemma integrable_lomaxRatio_sq {α' γ' : ℝ} (hγ : 0 < γ') :
    Integrable (fun x₁ : ℕ ↦ (γ' / ((x₁ : ℝ) + γ')) ^ 2) (poissonMeasure α'.toNNReal) :=
  Integrable.of_bound measurable_from_nat.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (lomaxRatio_bounds hγ x).1 (lomaxRatio_bounds hγ x).2)

private lemma integrable_lomaxRatio_tail {α' γ' : ℝ} (hγ : 0 < γ') :
    Integrable (fun x₁ : ℕ ↦ if x₁ = 0 then (0 : ℝ) else γ' / ((x₁ : ℝ) + γ'))
      (poissonMeasure α'.toNNReal) :=
  Integrable.of_bound measurable_from_nat.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      split_ifs
      · simp
      · rw [Real.norm_of_nonneg (lomaxRatio_bounds hγ x).1]; exact (lomaxRatio_bounds hγ x).2)

private lemma integrable_lomaxRatio_tail_sq {α' γ' : ℝ} (hγ : 0 < γ') :
    Integrable (fun x₁ : ℕ ↦ (if x₁ = 0 then (0 : ℝ) else γ' / ((x₁ : ℝ) + γ')) ^ 2)
      (poissonMeasure α'.toNNReal) :=
  Integrable.of_bound measurable_from_nat.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      split_ifs
      · simp
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (lomaxRatio_bounds hγ x).1 (lomaxRatio_bounds hγ x).2)

private lemma lomax_m1_split {α' γ' : ℝ} (hα : 0 ≤ α') (hγ : 0 < γ') :
    Real.exp (-α') * lomaxSeries 1 γ' α' = Real.exp (-α') +
      ∫ x₁ : ℕ, (if x₁ = 0 then (0 : ℝ) else γ' / ((x₁ : ℝ) + γ'))
        ∂poissonMeasure α'.toNNReal := by
  rw [lomax_m1_eq_integral hα hγ]
  have hsplit : (fun x : ℕ ↦ γ' / ((x : ℝ) + γ')) = fun x : ℕ ↦
      (if x = 0 then (1 : ℝ) else 0) + (if x = 0 then 0 else γ' / ((x : ℝ) + γ')) :=
    funext fun x ↦ by rcases x with _ | x <;> simp [div_self hγ.ne']
  rw [hsplit, integral_add (integrable_indicator_zero α') (integrable_lomaxRatio_tail hγ),
    integral_indicator_zero hα]

private lemma lomax_m2_split {α' γ' : ℝ} (hα : 0 ≤ α') (hγ : 0 < γ') :
    Real.exp (-α') * lomaxSeries 2 γ' α' = Real.exp (-α') +
      ∫ x₁ : ℕ, (if x₁ = 0 then (0 : ℝ) else γ' / ((x₁ : ℝ) + γ')) ^ 2
        ∂poissonMeasure α'.toNNReal := by
  rw [lomax_m2_eq_integral hα hγ]
  have hsplit : (fun x : ℕ ↦ (γ' / ((x : ℝ) + γ')) ^ 2) = fun x : ℕ ↦
      (if x = 0 then (1 : ℝ) else 0) + (if x = 0 then 0 else γ' / ((x : ℝ) + γ')) ^ 2 :=
    funext fun x ↦ by rcases x with _ | x <;> simp [div_self hγ.ne']
  rw [hsplit, integral_add (integrable_indicator_zero α') (integrable_lomaxRatio_tail_sq hγ),
    integral_indicator_zero hα]

private lemma case1_var_lb_small_alpha {α' γ' δ' : ℝ}
    (hp : IsLomaxParams α' (-1) γ' δ' 1) (hδ : 1 ≤ δ') :
    let p₀ := Real.exp (-α')
    (2 * p₀ ≤ 1 → p₀ * (2 - p₀) ≤ lomaxVarSnd α' (-1) γ' δ' 1) ∧
    (1 < 2 * p₀ → p₀ * (2 - p₀) - (2 * p₀ - 1) ^ 2 * (1 - p₀) / (4 * p₀) ≤
      lomaxVarSnd α' (-1) γ' δ' 1) := by
  have hα := ((isLomaxParams_iff _ _ _ _ _).mp hp).1
  have hγ := ((isLomaxParams_iff _ _ _ _ _).mp hp).2.1
  let μ₀ := poissonMeasure α'.toNNReal
  let R : ℕ → ℝ := fun x₁ ↦ γ' / ((x₁ : ℝ) + γ')
  let p₀ := Real.exp (-α')
  have hp0_pos : 0 < p₀ := Real.exp_pos _
  have h1p0 : 0 < 1 - p₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
  let f : ℕ → ℝ := fun x₁ ↦ if x₁ = 0 then 0 else 1
  let g : ℕ → ℝ := fun x₁ ↦ if x₁ = 0 then 0 else R x₁
  have hcs := lomaxCaseI_cauchy_schwarz_poisson (α' := α') f g
    ⟨1, fun x ↦ by dsimp [f]; split_ifs <;> norm_num⟩
    ⟨1, fun x ↦ by
      dsimp [g]; split_ifs
      · simp
      · rw [abs_of_nonneg (lomaxRatio_bounds hγ x).1]; exact (lomaxRatio_bounds hγ x).2⟩
  have hf2 : ∫ x : ℕ, f x ^ 2 ∂μ₀ = 1 - p₀ := by
    have hcongr : (fun x : ℕ ↦ f x ^ 2) = fun x ↦ (1 : ℝ) - (if x = 0 then 1 else 0) :=
      funext fun x ↦ by rcases x with _ | x <;> simp [f]
    rw [hcongr, integral_sub (integrable_const 1) (integrable_indicator_zero α'), integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_indicator_zero hα.le]
  let μ_tail := ∫ x : ℕ, g x ∂μ₀
  let S₂_tail := ∫ x : ℕ, g x ^ 2 ∂μ₀
  have hμ_nn : 0 ≤ μ_tail := integral_nonneg fun x ↦ by
    dsimp [g]; split_ifs
    · exact le_rfl
    · exact (lomaxRatio_bounds hγ x).1
  have hm1_split := lomax_m1_split hα.le hγ
  have hm2_split := lomax_m2_split hα.le hγ
  have hcs' : μ_tail ^ 2 ≤ (1 - p₀) * S₂_tail := by
    have hfg_eq : (fun x : ℕ ↦ f x * g x) = g := funext fun x ↦ by
      dsimp [f, g]; split_ifs <;> ring
    rwa [hfg_eq, hf2] at hcs
  have hvar_eq : p₀ * (2 - p₀) + S₂_tail + μ_tail * (1 - 2 * p₀ - μ_tail) ≤
      lomaxVarSnd α' (-1) γ' δ' 1 := by
    rw [lomaxVarSnd_def]
    simp only [neg_sq, one_pow, one_mul, mul_one, neg_one_mul]
    change _ ≤ δ' + -(1 - Real.exp (-α') * lomaxSeries 1 γ' α') +
      (Real.exp (-α') * lomaxSeries 2 γ' α' - (Real.exp (-α') * lomaxSeries 1 γ' α') ^ 2)
    rw [hm1_split, hm2_split]
    dsimp [μ_tail, S₂_tail, p₀, g, R, μ₀]
    linarith
  refine ⟨fun h2p0 ↦ ?_, fun h2p0 ↦ ?_⟩
  · have hid : (1 - p₀) * (S₂_tail + μ_tail * (1 - 2 * p₀ - μ_tail)) =
        ((1 - p₀) * S₂_tail - μ_tail ^ 2) + p₀ * μ_tail ^ 2 +
          (1 - 2 * p₀) * (1 - p₀) * μ_tail := by
      ring
    have hnn : 0 ≤ (1 - p₀) * (S₂_tail + μ_tail * (1 - 2 * p₀ - μ_tail)) := by
      rw [hid]
      exact add_nonneg (add_nonneg (by linarith) (mul_nonneg hp0_pos.le (sq_nonneg _)))
        (mul_nonneg (mul_nonneg (by linarith) h1p0.le) hμ_nn)
    have hge0 : 0 ≤ S₂_tail + μ_tail * (1 - 2 * p₀ - μ_tail) :=
      (mul_nonneg_iff_of_pos_left h1p0).mp hnn
    linarith
  · have hid : (4 * p₀ * (1 - p₀)) * (S₂_tail + μ_tail * (1 - 2 * p₀ - μ_tail) +
        (2 * p₀ - 1) ^ 2 * (1 - p₀) / (4 * p₀)) =
        4 * p₀ * ((1 - p₀) * S₂_tail - μ_tail ^ 2) +
          (2 * p₀ * μ_tail - (2 * p₀ - 1) * (1 - p₀)) ^ 2 := by
      field_simp [hp0_pos.ne']; ring
    have hnn : 0 ≤ (4 * p₀ * (1 - p₀)) * (S₂_tail + μ_tail * (1 - 2 * p₀ - μ_tail) +
        (2 * p₀ - 1) ^ 2 * (1 - p₀) / (4 * p₀)) := by
      rw [hid]
      exact add_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
    have hge0 : 0 ≤ S₂_tail + μ_tail * (1 - 2 * p₀ - μ_tail) +
        (2 * p₀ - 1) ^ 2 * (1 - p₀) / (4 * p₀) :=
      (mul_nonneg_iff_of_pos_left (mul_pos (by positivity) h1p0)).mp hnn
    linarith

/-! ### 3. Sharp Case I (`β' = -1`) global bounds, witness, and Table 2 theorems -/

private lemma lomaxCaseI_neg_gt_5_4 {α' γ' δ' : ℝ} (hα : 0 < α') (hγ : 0 < γ') (hδ : 1 ≤ δ')
    (hp : IsLomaxParams α' (-1) γ' δ' 1) (hm1_ge : Real.exp (-α') * lomaxSeries 1 γ' α' < 7 / 10)
    (hT_nn : 0 ≤ -lomaxCov α' (-1) γ' 1 / α') (ha54 : 5 / 4 < α') :
    (1000 / 482 : ℝ) ^ 2 * lomaxCov α' (-1) γ' 1 ^ 2 < α' * lomaxVarSnd α' (-1) γ' δ' 1 := by
  let μ₀ := poissonMeasure α'.toNNReal
  let R : ℕ → ℝ := fun x₁ ↦ γ' / ((x₁ : ℝ) + γ')
  let p₀ := Real.exp (-α')
  have hp0_pos : 0 < p₀ := Real.exp_pos _
  have h1p0 : 0 < 1 - p₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
  have hR01 := lomaxRatio_bounds hγ
  let m₁ := Real.exp (-α') * lomaxSeries 1 γ' α'
  let m₂ := Real.exp (-α') * lomaxSeries 2 γ' α'
  let f1 : ℕ → ℝ := fun x₁ ↦ if x₁ = 0 then 0 else R x₁
  let g1 : ℕ → ℝ := fun x₁ ↦ if x₁ = 0 then 0 else 1 / ((x₁ : ℝ) + 1)
  have hcs1 := lomaxCaseI_cauchy_schwarz_poisson (α' := α') f1 g1
    ⟨1, fun x ↦ by
      dsimp [f1]; split_ifs
      · simp
      · rw [abs_of_nonneg (hR01 x).1]; exact (hR01 x).2⟩
    ⟨1, fun x ↦ by
      dsimp [g1]; split_ifs
      · simp
      · rw [abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) x]) (by positivity)⟩
  let μ_tail := ∫ x : ℕ, f1 x ∂μ₀
  let S₂_tail := ∫ x : ℕ, f1 x ^ 2 ∂μ₀
  let J := ∫ x : ℕ, g1 x ^ 2 ∂μ₀
  have hg1_eq : (fun x : ℕ ↦ g1 x ^ 2) =
      fun x : ℕ ↦ if x = 0 then (0 : ℝ) else 1 / ((x : ℝ) + 1) ^ 2 :=
    funext fun x ↦ by dsimp [g1]; split_ifs <;> simp
  have hf1_int := integrable_lomaxRatio_tail (α' := α') hγ
  have hf1_2_int := integrable_lomaxRatio_tail_sq (α' := α') hγ
  have hg1_int : Integrable (fun x ↦ g1 x ^ 2) μ₀ := Integrable.of_bound
    measurable_from_nat.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
      dsimp [g1]; split_ifs
      · simp
      · rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (by positivity)
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) x]) (by positivity)))
  have h0_int := integrable_indicator_zero α'
  have h0_val : ∫ x : ℕ, (if x = 0 then (1 : ℝ) else 0) ∂μ₀ = p₀ :=
    integral_indicator_zero hα.le
  have hm1_split : m₁ = p₀ + μ_tail := lomax_m1_split hα.le hγ
  have hm2_split : m₂ = p₀ + S₂_tail := lomax_m2_split hα.le hγ
  have hμ_nn : 0 ≤ μ_tail := integral_nonneg fun x ↦ by
    dsimp [f1]; split_ifs
    · exact le_rfl
    · exact (hR01 x).1
  have hS₂_nn : 0 ≤ S₂_tail := integral_nonneg fun _ ↦ sq_nonneg _
  have hJ_nn : 0 ≤ J := integral_nonneg fun _ ↦ sq_nonneg _
  have hT₁_le : ∫ x : ℕ, (if x = 0 then (0 : ℝ) else R x / ((x : ℝ) + γ' + 1)) ∂μ₀ ≤
      ∫ x : ℕ, f1 x * g1 x ∂μ₀ := by
    refine integral_mono ?_ ?_ fun x ↦ ?_
    · exact Integrable.of_bound measurable_from_nat.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by
          split_ifs
          · simp
          · rw [Real.norm_of_nonneg (by positivity)]
            exact div_le_one_of_le₀
              ((hR01 x).2.trans (by linarith [Nat.cast_nonneg (α := ℝ) x])) (by positivity))
    · exact Integrable.of_bound measurable_from_nat.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp [f1, g1]; split_ifs
          · simp
          · rw [abs_of_nonneg (by positivity)]
            exact (mul_le_of_le_one_left (by positivity) (hR01 x).2).trans
              (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) x]) (by positivity)))
    · dsimp [f1, g1]; split_ifs
      · norm_num
      · rw [mul_one_div]
        exact div_le_div_of_nonneg_left (hR01 x).1 (by positivity) (by linarith)
  have hfg_le : ∫ x : ℕ, f1 x * g1 x ∂μ₀ ≤ Real.sqrt (S₂_tail * J) :=
    Real.le_sqrt_of_sq_le hcs1
  have hT₁_nn : 0 ≤ ∫ x : ℕ, (if x = 0 then (0 : ℝ) else R x / ((x : ℝ) + γ' + 1)) ∂μ₀ :=
    integral_nonneg fun x ↦ by split_ifs <;> positivity
  have hcov_split := lomaxCov_case1_neg_split hα hγ
  rcases le_or_gt α' 7 with ha7 | ha7
  · have hS₂_le : S₂_tail ≤ 1 - p₀ := by
      have h1_val : ∫ x : ℕ, (1 - if x = 0 then (1 : ℝ) else 0) ∂μ₀ = 1 - p₀ := by
        rw [integral_sub (integrable_const 1) h0_int, integral_const, measureReal_def,
          measure_univ, ENNReal.toReal_one, one_smul, h0_val]
      rw [← h1_val]
      refine integral_mono hf1_2_int ((integrable_const 1).sub h0_int) fun x ↦ ?_
      dsimp [f1]; split_ifs
      · norm_num
      · simp only [sub_zero]; exact pow_le_one₀ (hR01 x).1 (hR01 x).2
    let u := Real.sqrt (S₂_tail / (1 - p₀))
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hu1 : u ≤ 1 := Real.sqrt_le_one.mpr (div_le_one_of_le₀ hS₂_le h1p0.le)
    have hu_sq : S₂_tail = (1 - p₀) * u ^ 2 := by
      dsimp [u]; rw [Real.sq_sqrt (div_nonneg hS₂_nn h1p0.le)]
      field_simp [h1p0.ne']
    have hu_le_R1 : u ≤ R 1 := by
      have hS₂_le_R1 : S₂_tail ≤ R 1 ^ 2 * (1 - p₀) := by
        have h1_val : ∫ x : ℕ, (R 1 ^ 2 * (1 - if x = 0 then (1 : ℝ) else 0)) ∂μ₀ =
            R 1 ^ 2 * (1 - p₀) := by
          rw [integral_const_mul, integral_sub (integrable_const 1) h0_int, integral_const,
            measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, h0_val]
        rw [← h1_val]
        refine integral_mono hf1_2_int (((integrable_const 1).sub h0_int).const_mul _) fun x ↦ ?_
        rcases x with _ | x
        · simp [f1]
        · simp only [f1, Nat.add_one_ne_zero, ↓reduceIte, sub_zero, mul_one]
          have hx1 : R (x + 1) ≤ R 1 := by
            dsimp [R]; exact div_le_div_of_nonneg_left hγ.le (by positivity)
              (by push_cast; linarith)
          exact pow_le_pow_left₀ (hR01 (x + 1)).1 hx1 2
      have hdiv : S₂_tail / (1 - p₀) ≤ R 1 ^ 2 := (div_le_iff₀ h1p0).mpr hS₂_le_R1
      exact Real.sqrt_le_iff.mpr ⟨(hR01 1).1, hdiv⟩
    have h1_div_eq : 1 / (γ' + 1) = 1 - R 1 := by
      dsimp [R]; push_cast
      have hγ1 : γ' + 1 ≠ 0 := by positivity
      have h1γ : 1 + γ' ≠ 0 := by positivity
      field_simp [hγ1, h1γ]; ring
    have hcov_ub : -lomaxCov α' (-1) γ' 1 / α' ≤
        p₀ * (1 - u) + Real.sqrt ((1 - p₀) * J) * u := by
      have hp0_term : p₀ / (γ' + 1) ≤ p₀ * (1 - u) := by
        rw [div_eq_mul_one_div, h1_div_eq]
        exact mul_le_mul_of_nonneg_left (by linarith) hp0_pos.le
      have hsqrt_eq : Real.sqrt (S₂_tail * J) = Real.sqrt ((1 - p₀) * J) * u := by
        rw [hu_sq, show (1 - p₀) * u ^ 2 * J = ((1 - p₀) * J) * u ^ 2 by ring,
          Real.sqrt_mul (mul_nonneg h1p0.le hJ_nn), Real.sqrt_sq hu0]
      linarith [hcov_split, hT₁_le, hfg_le, hsqrt_eq]
    have hp0_lt_310 : p₀ < 3 / 10 := by
      have h4 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 / 4 by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h4
      norm_num [Nat.factorial] at h4
      have hlt : 10 / 3 < Real.exp (5 / 4 : ℝ) := by linarith
      have hea : 10 / 3 < Real.exp α' := hlt.trans_le (Real.exp_le_exp.mpr ha54.le)
      dsimp [p₀]; rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos α')]; linarith
    have hS₂_le_μ : S₂_tail ≤ μ_tail := integral_mono hf1_2_int hf1_int fun x ↦ by
      dsimp [f1]; split_ifs
      · norm_num
      · rw [sq]; exact mul_le_of_le_one_left (hR01 x).1 (hR01 x).2
    have hvar_lb : p₀ * (2 - p₀) + (1 - p₀) * (13 / 10 - p₀) * u ^ 2 ≤
        lomaxVarSnd α' (-1) γ' δ' 1 := by
      have hvar_eq : p₀ * (2 - p₀) + S₂_tail + μ_tail * (1 - 2 * p₀ - μ_tail) ≤
          lomaxVarSnd α' (-1) γ' δ' 1 := by
        rw [lomaxVarSnd_def]; simp only [neg_sq, one_pow, one_mul, mul_one, neg_one_mul]
        change _ ≤ δ' + -(1 - m₁) + (m₂ - m₁ ^ 2)
        rw [hm1_split, hm2_split]; linarith
      have hcoef : 3 / 10 - p₀ < 1 - 2 * p₀ - μ_tail := by
        change m₁ < 7 / 10 at hm1_ge; linarith
      have hcoef_pos : 0 < 3 / 10 - p₀ := by linarith
      have hprod_lb : S₂_tail * (3 / 10 - p₀) ≤ μ_tail * (1 - 2 * p₀ - μ_tail) :=
        mul_le_mul hS₂_le_μ hcoef.le hcoef_pos.le hμ_nn
      have hsum_eq : S₂_tail + S₂_tail * (3 / 10 - p₀) = (1 - p₀) * (13 / 10 - p₀) * u ^ 2 := by
        rw [hu_sq]; ring
      linarith
    have hJ_peel : J ≤ (Real.exp (-α') * α') / 24 + (Real.exp (-α') * α' ^ 2) / 288 +
        (5 / 4) * ((1 - (1 + α') * Real.exp (-α')) / α' ^ 2 - Real.exp (-α') / 2) := by
      dsimp [J]; rw [hg1_eq]; exact lomaxCaseI_peel2_ub hα
    have hstrict := lomaxCaseI_interval_bound ha54.le ha7 hJ_nn hJ_peel hu0 hu1
    have hcov_sq : lomaxCov α' (-1) γ' 1 ^ 2 = α' ^ 2 * (-lomaxCov α' (-1) γ' 1 / α') ^ 2 := by
      field_simp [hα.ne']
    have hcov_le_sq : (-lomaxCov α' (-1) γ' 1 / α') ^ 2 ≤
        (p₀ * (1 - u) + Real.sqrt ((1 - p₀) * J) * u) ^ 2 := pow_le_pow_left₀ hT_nn hcov_ub 2
    rw [hcov_sq]
    have hmul_le : (1000 / 482 : ℝ) ^ 2 * (α' ^ 2 * (-lomaxCov α' (-1) γ' 1 / α') ^ 2) ≤
        α' * ((1000 / 482 : ℝ) ^ 2 * α' *
          (p₀ * (1 - u) + Real.sqrt ((1 - p₀) * J) * u) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hcov_le_sq
        (by positivity : 0 ≤ (1000 / 482 : ℝ) ^ 2 * α' ^ 2)
      linarith
    have hstrict_a := mul_lt_mul_of_pos_left (hstrict.trans_le hvar_lb) hα
    exact hmul_le.trans_lt hstrict_a
  · have hexp7 : (27 / 10 : ℝ) ^ 7 < Real.exp 7 := by
      have h := pow_lt_pow_left₀
        (by linarith [Real.exp_one_gt_d9] : (27 / 10 : ℝ) < Real.exp 1)
        (by norm_num) (by norm_num : 7 ≠ 0)
      rwa [← Real.exp_nat_mul, show ((7 : ℕ) : ℝ) * 1 = 7 by norm_num] at h
    have hαp0 : α' * p₀ ≤ 7 / (27 / 10 : ℝ) ^ 7 := by
      have hdiff : α' / 7 ≤ Real.exp (α' - 7) := by linarith [Real.add_one_le_exp (α' - 7)]
      have hexp_a : Real.exp 7 * (α' / 7) ≤ Real.exp α' := by
        have := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos 7).le
        rwa [← Real.exp_add, show (7 : ℝ) + (α' - 7) = α' by ring] at this
      have hinv : α' * p₀ ≤ 7 / Real.exp 7 := by
        dsimp [p₀]; rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos α'),
          div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos 7)]
        linarith
      exact hinv.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hexp7.le)
    have hJ_ub : J ≤ (3 / 2 : ℝ) / α' ^ 2 := by
      let g₂ : ℕ → ℝ := fun x ↦ if x = 0 then 0 else 1 / (((x : ℝ) + 1) * ((x : ℝ) + 2))
      have hg₂_int : Integrable g₂ μ₀ := Integrable.of_bound
        measurable_from_nat.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
          dsimp [g₂]; split_ifs
          · simp
          · rw [abs_of_nonneg (by positivity)]
            exact div_le_one_of_le₀
              (by have : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x; nlinarith) (by positivity))
      have hg1_le : ∫ x : ℕ, (if x = 0 then (0 : ℝ) else 1 / ((x : ℝ) + 1) ^ 2) ∂μ₀ ≤
          (3 / 2 : ℝ) * ∫ x : ℕ, g₂ x ∂μ₀ := by
        rw [← integral_const_mul]
        refine integral_mono (hg1_eq ▸ hg1_int) (hg₂_int.const_mul _) fun x ↦ ?_
        rcases x with _ | x
        · simp [g₂]
        · simp only [g₂, Nat.add_one_ne_zero, ↓reduceIte]
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast; linarith [sq_nonneg (x : ℝ)]
      have hg₂_val : ∫ x : ℕ, g₂ x ∂μ₀ =
          (1 - (1 + α') * Real.exp (-α')) / α' ^ 2 - Real.exp (-α') / 2 := by
        rw [integral_poissonMeasure' hg₂_int]
        let q : ℕ → ℝ := fun i ↦ Real.exp (-α') *
          ((1 / (((i : ℝ) + 1) * ((i : ℝ) + 2))) * (α' ^ i / (i ! : ℝ)))
        have hq_sum : Summable q := ((Real.summable_pow_div_factorial α').of_nonneg_of_le
          (fun _ ↦ by positivity) fun i ↦ mul_le_of_le_one_left (by positivity)
          ((div_le_one (by positivity)).mpr (by
            have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; nlinarith))).mul_left _
        have hsum_q : ∑' i : ℕ, q i = (1 - (1 + α') * Real.exp (-α')) / α' ^ 2 := by
          rw [tsum_mul_left, lomaxCaseI_tsum_one_two_inv_closed hα.ne', Real.exp_neg]
          have := Real.exp_ne_zero α'; field_simp [hα.ne']; ring
        have hcongr : (fun i : ℕ ↦ (Real.exp (-(α'.toNNReal : ℝ)) * (α'.toNNReal : ℝ) ^ i /
            (i ! : ℝ)) • g₂ i) = fun i ↦ q i - (if i = 0 then q 0 else 0) := funext fun i ↦ by
          rcases i with _ | i
          · simp [g₂, q]
          · simp only [g₂, q, Nat.add_one_ne_zero, ↓reduceIte, smul_eq_mul,
              Real.coe_toNNReal _ hα.le]
            push_cast; ring
        have hq0_sum : Summable (fun i : ℕ ↦ if i = 0 then q 0 else 0) :=
          summable_of_ne_finset_zero (s := {0}) fun b hb ↦ by
            rw [Finset.mem_singleton] at hb; simp [hb]
        have hq0_t : ∑' i : ℕ, (if i = 0 then q 0 else 0) = q 0 := by
          rw [tsum_eq_single 0 (fun b hb ↦ by simp [hb])]; simp
        rw [hcongr, hq_sum.tsum_sub hq0_sum, hq0_t, hsum_q]
        have hq0_val : q 0 = Real.exp (-α') / 2 := by simp [q]; ring
        rw [hq0_val]
      have hg₂_le : (1 - (1 + α') * Real.exp (-α')) / α' ^ 2 - Real.exp (-α') / 2 ≤
          1 / α' ^ 2 := by
        have h1 : (1 - (1 + α') * Real.exp (-α')) / α' ^ 2 ≤ 1 / α' ^ 2 :=
          div_le_div_of_nonneg_right
            (by linarith [mul_pos (by positivity : 0 < 1 + α') hp0_pos]) (sq_nonneg α')
        linarith
      calc J = ∫ x : ℕ, (if x = 0 then (0 : ℝ) else 1 / ((x : ℝ) + 1) ^ 2) ∂μ₀ := by
            dsimp [J]; rw [hg1_eq]
        _ ≤ (3 / 2 : ℝ) * ∫ x : ℕ, g₂ x ∂μ₀ := hg1_le
        _ ≤ (3 / 2 : ℝ) * (1 / α' ^ 2) := mul_le_mul_of_nonneg_left (hg₂_val ▸ hg₂_le) (by norm_num)
        _ = (3 / 2 : ℝ) / α' ^ 2 := by ring
    have hS₂_le_μ : S₂_tail ≤ μ_tail := integral_mono hf1_2_int hf1_int fun x ↦ by
      dsimp [f1]; split_ifs
      · norm_num
      · rw [sq]; exact mul_le_of_le_one_left (hR01 x).1 (hR01 x).2
    let T₀ := p₀ / (γ' + 1)
    let T₁ := ∫ x : ℕ, (if x = 0 then (0 : ℝ) else R x / ((x : ℝ) + γ' + 1)) ∂μ₀
    let A_c : ℝ := 7 / (27 / 10 : ℝ) ^ 7
    let B_c : ℝ := 3 / 14
    have hT₀_sq : T₀ ^ 2 ≤ (A_c / α') * p₀ := by
      have hT₀_le : T₀ ≤ p₀ := div_le_self hp0_pos.le (by linarith)
      have hsq : T₀ ^ 2 ≤ p₀ ^ 2 := pow_le_pow_left₀ (by positivity) hT₀_le 2
      have ha_le : p₀ ^ 2 ≤ (A_c / α') * p₀ := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hα).mpr (by rw [mul_comm]; exact hαp0))
          hp0_pos.le
      exact hsq.trans ha_le
    have hT₁_sq : T₁ ^ 2 ≤ (B_c / α') * μ_tail := by
      have h1 : T₁ ^ 2 ≤ (∫ x : ℕ, f1 x * g1 x ∂μ₀) ^ 2 :=
        pow_le_pow_left₀ hT₁_nn hT₁_le 2
      have h2 : S₂_tail * J ≤ (B_c / α') * μ_tail := by
        have hJ7 : J ≤ (B_c / α') := by
          have h32 : (3 / 2 : ℝ) / α' ^ 2 ≤ (3 / 14 : ℝ) / α' := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hα) hα]
            have hlin := mul_le_mul_of_nonneg_left ha7.le hα.le
            linarith
          exact hJ_ub.trans h32
        calc S₂_tail * J ≤ μ_tail * (B_c / α') := mul_le_mul hS₂_le_μ hJ7 hJ_nn hμ_nn
          _ = (B_c / α') * μ_tail := mul_comm _ _
      exact h1.trans (hcs1.trans h2)
    have hT_sq : (-lomaxCov α' (-1) γ' 1 / α') ^ 2 ≤ ((A_c + B_c) / α') * m₁ := by
      have hTeq : -lomaxCov α' (-1) γ' 1 / α' = T₀ + T₁ := hcov_split
      have hid : (A_c + B_c) * (B_c * T₀ ^ 2 + A_c * T₁ ^ 2) =
          A_c * B_c * (T₀ + T₁) ^ 2 + (B_c * T₀ - A_c * T₁) ^ 2 := by ring
      have hB_nn : 0 ≤ B_c := by norm_num [B_c]
      have hA_nn : 0 ≤ A_c := by norm_num [A_c]
      have hAB_pos : 0 < A_c * B_c := by norm_num [A_c, B_c]
      have hsum_le : B_c * T₀ ^ 2 + A_c * T₁ ^ 2 ≤ A_c * B_c / α' * m₁ := by
        have h1 := mul_le_mul_of_nonneg_left hT₀_sq hB_nn
        have h2 := mul_le_mul_of_nonneg_left hT₁_sq hA_nn
        exact (add_le_add h1 h2).trans_eq (by rw [hm1_split]; ring)
      have hmul : A_c * B_c * (T₀ + T₁) ^ 2 ≤ (A_c + B_c) * (A_c * B_c / α' * m₁) := by
        have h1 : A_c * B_c * (T₀ + T₁) ^ 2 ≤ (A_c + B_c) * (B_c * T₀ ^ 2 + A_c * T₁ ^ 2) := by
          linarith [sq_nonneg (B_c * T₀ - A_c * T₁)]
        exact h1.trans (mul_le_mul_of_nonneg_left hsum_le (add_nonneg hA_nn hB_nn))
      have hmul2 : A_c * B_c * (T₀ + T₁) ^ 2 ≤ A_c * B_c * (((A_c + B_c) / α') * m₁) :=
        hmul.trans_eq (by ring)
      rw [hTeq]
      exact (mul_le_mul_iff_of_pos_left hAB_pos).mp hmul2
    have hm1_pos : 0 < m₁ := by rw [hm1_split]; linarith
    have hnum_lt : (1000 / 482 : ℝ) ^ 2 * (A_c + B_c) < 1 := by dsimp [A_c, B_c]; norm_num
    have hvar_ge : m₁ ≤ lomaxVarSnd α' (-1) γ' δ' 1 := by
      have hvarRate := lomax_varRate_eq_case1_neg hp
      have hvr_nn : 0 ≤ m₂ - m₁ ^ 2 := by rw [← hvarRate]; exact variance_nonneg _ _
      rw [lomaxVarSnd_def]; simp only [neg_sq, one_pow, one_mul, mul_one, neg_one_mul]
      dsimp [m₁, m₂] at hvr_nn ⊢; linarith
    have hcov_sq : lomaxCov α' (-1) γ' 1 ^ 2 = α' ^ 2 * (-lomaxCov α' (-1) γ' 1 / α') ^ 2 := by
      field_simp [hα.ne']
    rw [hcov_sq]
    have h1 : α' * (-lomaxCov α' (-1) γ' 1 / α') ^ 2 ≤ (A_c + B_c) * m₁ := by
      have h := mul_le_mul_of_nonneg_left hT_sq hα.le
      rwa [show α' * ((A_c + B_c) / α' * m₁) = (A_c + B_c) * m₁ by field_simp [hα.ne']] at h
    have h2 : (1000 / 482 : ℝ) ^ 2 * (α' * (-lomaxCov α' (-1) γ' 1 / α') ^ 2) ≤
        ((1000 / 482 : ℝ) ^ 2 * (A_c + B_c)) * m₁ := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1000 / 482 : ℝ) ^ 2)
      linarith
    have h3 : (1000 / 482 : ℝ) ^ 2 * (α' * (-lomaxCov α' (-1) γ' 1 / α') ^ 2) < m₁ :=
      h2.trans_lt (mul_lt_of_lt_one_left hm1_pos hnum_lt)
    have h4 := mul_lt_mul_of_pos_left (h3.trans_le hvar_ge) hα
    linarith

/-- Sharp global Case I (`β' = -1`) correlation bounds (`main.tex:960`, Table 2):
`-(482 / 1000) < lomaxRho α' (-1) γ' δ' 1 < 0` for all `α' > 0`, `γ' > 0`, `δ' ≥ 1`. -/
theorem lomaxRho_caseI_neg_bounds {α' γ' δ' : ℝ} (hα : 0 < α') (hγ : 0 < γ') (hδ : 1 ≤ δ') :
    -(482 / 1000) < lomaxRho α' (-1) γ' δ' 1 ∧ lomaxRho α' (-1) γ' δ' 1 < 0 := by
  have hp : IsLomaxParams α' (-1) γ' δ' 1 := by
    rw [isLomaxParams_iff]; refine ⟨hα, hγ, one_pos, by norm_num, by linarith, by linarith⟩
  have hneg := lomaxRho_neg_of_beta_neg hp (by norm_num)
  have hv_pos := lomaxVarSnd_pos hp
  have hR01 := lomaxRatio_bounds hγ
  let m₁ := Real.exp (-α') * lomaxSeries 1 γ' α'
  let m₂ := Real.exp (-α') * lomaxSeries 2 γ' α'
  have hK : (1000 / 482 : ℝ) ^ 2 * lomaxCov α' (-1) γ' 1 ^ 2 <
      α' * lomaxVarSnd α' (-1) γ' δ' 1 := by
    by_cases hm1_ge : (7 / 10 : ℝ) ≤ m₁
    · have hm1_le1 : m₁ ≤ 1 := by
        dsimp [m₁]; rw [lomax_m1_eq_integral hα.le hγ]
        have hle := integral_mono (integrable_lomaxRatio (α' := α') hγ) (integrable_const (1 : ℝ))
          (fun x ↦ (hR01 x).2)
        simpa [integral_const, measureReal_def, measure_univ] using hle
      have hm2_le : m₂ ≤ m₁ := by
        dsimp [m₂, m₁]; rw [lomax_m2_eq_integral hα.le hγ, lomax_m1_eq_integral hα.le hγ]
        exact integral_mono (integrable_lomaxRatio_sq hγ) (integrable_lomaxRatio hγ) fun x ↦ by
          rw [sq]; exact mul_le_of_le_one_left (hR01 x).1 (hR01 x).2
      have hvarRate : Var[fun x₁ : ℕ ↦ (lomaxCondRateNN (-1) γ' δ' 1 x₁ : ℝ);
          poissonMeasure α'.toNNReal] = m₂ - m₁ ^ 2 := lomax_varRate_eq_case1_neg hp
      have hvar_ge : m₁ + (m₂ - m₁ ^ 2) ≤ lomaxVarSnd α' (-1) γ' δ' 1 := by
        rw [lomaxVarSnd_def]
        simp only [neg_sq, one_pow, one_mul, mul_one, neg_one_mul]
        dsimp [m₁, m₂]; linarith
      have hV_le : m₂ - m₁ ^ 2 ≤ m₁ * (1 - m₁) := by nlinarith
      have hm1_pos : 0 < m₁ := by linarith
      have hk_num : ((1000 / 482 : ℝ) ^ 2 - 1) * (1 - m₁) < 1 := by linarith
      have hV_lt : ((1000 / 482 : ℝ) ^ 2 - 1) * (m₂ - m₁ ^ 2) < m₁ := by
        have h1 : ((1000 / 482 : ℝ) ^ 2 - 1) * (m₂ - m₁ ^ 2) ≤
            ((1000 / 482 : ℝ) ^ 2 - 1) * (m₁ * (1 - m₁)) :=
          mul_le_mul_of_nonneg_left hV_le (by norm_num)
        have h2 : ((1000 / 482 : ℝ) ^ 2 - 1) * (m₁ * (1 - m₁)) =
            (((1000 / 482 : ℝ) ^ 2 - 1) * (1 - m₁)) * m₁ := by ring
        have h3 : (((1000 / 482 : ℝ) ^ 2 - 1) * (1 - m₁)) * m₁ < 1 * m₁ :=
          mul_lt_mul_of_pos_right hk_num hm1_pos
        linarith
      have hcs := lomaxCov_sq_le_mul_varRate hp
      rw [hvarRate] at hcs
      have hmul_cov : (1000 / 482 : ℝ) ^ 2 * lomaxCov α' (-1) γ' 1 ^ 2 ≤
          α' * ((1000 / 482 : ℝ) ^ 2 * (m₂ - m₁ ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ (1000 / 482 : ℝ) ^ 2)
        linarith
      have hmul_var : α' * ((1000 / 482 : ℝ) ^ 2 * (m₂ - m₁ ^ 2)) <
          α' * lomaxVarSnd α' (-1) γ' δ' 1 :=
        mul_lt_mul_of_pos_left (by linarith) hα
      exact hmul_cov.trans_lt hmul_var
    · push Not at hm1_ge
      have hT_nn : 0 ≤ -lomaxCov α' (-1) γ' 1 / α' := by
        rw [lomaxCov_case1_neg_split hα hγ]
        exact add_nonneg (by positivity) (integral_nonneg fun x ↦ by
          split_ifs
          · exact le_rfl
          · positivity)
      rcases le_or_gt α' (5 / 4 : ℝ) with ha54 | ha54
      · let p₀ := Real.exp (-α')
        have hp0_pos : 0 < p₀ := Real.exp_pos _
        have hT_le : (-lomaxCov α' (-1) γ' 1 / α') ^ 2 ≤ p₀ ^ 2 :=
          pow_le_pow_left₀ hT_nn (case1_cov_le_p0_of_le_5_4 hα ha54 hγ) 2
        have hvar_s := case1_var_lb_small_alpha hp hδ
        have hmain : (1000 / 482 : ℝ) ^ 2 * α' * p₀ ^ 2 < lomaxVarSnd α' (-1) γ' δ' 1 := by
          have he2_pos : 0 < Real.exp (2 * α') := Real.exp_pos _
          have he_sq : Real.exp (2 * α') * p₀ ^ 2 = 1 := by
            dsimp [p₀]; rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
          rw [← mul_lt_mul_iff_of_pos_left he2_pos]
          have hlhs : Real.exp (2 * α') * ((1000 / 482 : ℝ) ^ 2 * α' * p₀ ^ 2) =
              (1000 / 482 : ℝ) ^ 2 * α' := by
            linear_combination ((1000 / 482 : ℝ) ^ 2 * α') * he_sq
          rw [hlhs]
          rcases lt_or_ge (Real.exp α') 2 with he2_lt | he2_ge
          · have h2p0 : 1 < 2 * p₀ := by
              have h1 : Real.exp α' * p₀ = 1 := by
                dsimp [p₀]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              nlinarith
            have hlb := hvar_s.2 h2p0
            have he2_lb : Real.exp (2 * α') *
                (p₀ * (2 - p₀) - (2 * p₀ - 1) ^ 2 * (1 - p₀) / (4 * p₀)) =
                2 * Real.exp α' - 1 - (2 - Real.exp α') ^ 2 * (Real.exp α' - 1) / 4 := by
              have he2' : Real.exp (2 * α') = Real.exp α' ^ 2 := by
                rw [← Real.exp_nat_mul]; simp
              dsimp [p₀]; rw [he2', Real.exp_neg]; field_simp [Real.exp_ne_zero α']
            have hstep : (1000 / 482 : ℝ) ^ 2 * α' <
                2 * Real.exp α' - 1 - (2 - Real.exp α') ^ 2 * (Real.exp α' - 1) / 4 := by
              rcases le_or_gt α' (7 / 20 : ℝ) with ha35 | ha35
              · have hexp_ge : 1 + α' ≤ Real.exp α' := by linarith [Real.add_one_le_exp α']
                have hexp_ub : Real.exp α' ≤ 1 + 2 * α' :=
                  lomaxCaseI_exp_le_one_add_two_mul hα.le ha54
                have hpen_le : (2 - Real.exp α') ^ 2 * (Real.exp α' - 1) / 4 ≤ α' / 2 := by
                  have h2e : (2 - Real.exp α') ^ 2 ≤ 1 := by
                    have h01 : 0 ≤ 2 - Real.exp α' ∧ 2 - Real.exp α' ≤ 1 :=
                      ⟨by linarith, by linarith⟩
                    nlinarith
                  have he1 : 0 ≤ Real.exp α' - 1 := by linarith
                  nlinarith
                have h1 : 1 + 3 / 2 * α' ≤
                    2 * Real.exp α' - 1 - (2 - Real.exp α') ^ 2 * (Real.exp α' - 1) / 4 := by
                  linarith
                nlinarith
              · have ha70 : α' < 7 / 10 := by
                  by_contra h70; push Not at h70
                  have ht := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 10 by norm_num) 7
                  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at ht
                  norm_num [Nat.factorial] at ht
                  linarith [(by linarith : (2 : ℝ) ≤ Real.exp (7 / 10 : ℝ)).trans
                    (Real.exp_le_exp.mpr h70)]
                have h2s := lomaxCaseI_two_exp_sub_one_sub_pen_gt ha35.le ha70.le
                simp only [he2_lt.le, ↓reduceIte] at h2s
                have hexp_ge3 : 1 + α' + α' ^ 2 / 2 ≤ Real.exp α' := by
                  have h := Real.sum_le_exp_of_nonneg hα.le 3
                  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
                  norm_num [Nat.factorial] at h; linarith
                have hsq2 : (2 - Real.exp α') ^ 2 ≤ (1 - α' - α' ^ 2 / 2) ^ 2 :=
                  pow_le_pow_left₀ (by linarith) (by linarith) 2
                have he1_nn : 0 ≤ Real.exp α' - 1 := sub_nonneg.mpr (Real.one_le_exp hα.le)
                have hpen : (2 - Real.exp α') ^ 2 * (Real.exp α' - 1) / 4 ≤
                    (1 - α' - α' ^ 2 / 2) ^ 2 * (Real.exp α' - 1) / 4 := by
                  nlinarith [mul_le_mul_of_nonneg_right hsq2 he1_nn]
                linarith
            exact hstep.trans_le (he2_lb ▸ mul_le_mul_of_nonneg_left hlb he2_pos.le)
          · have h2p0 : 2 * p₀ ≤ 1 := by
              have h1 : Real.exp α' * p₀ = 1 := by
                dsimp [p₀]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              nlinarith
            have hlb := hvar_s.1 h2p0
            have he2_lb : Real.exp (2 * α') * (p₀ * (2 - p₀)) = 2 * Real.exp α' - 1 := by
              have he2' : Real.exp (2 * α') = Real.exp α' ^ 2 := by
                rw [← Real.exp_nat_mul]; simp
              dsimp [p₀]; rw [he2', Real.exp_neg]; field_simp [Real.exp_ne_zero α']
            exact (lomaxCaseI_two_exp_sub_one_gt α').trans_le
              (he2_lb ▸ mul_le_mul_of_nonneg_left hlb he2_pos.le)
        have hcov_sq : lomaxCov α' (-1) γ' 1 ^ 2 = α' ^ 2 * (-lomaxCov α' (-1) γ' 1 / α') ^ 2 := by
          field_simp [hα.ne']
        rw [hcov_sq]
        have h1 : (1000 / 482 : ℝ) ^ 2 * (α' ^ 2 * (-lomaxCov α' (-1) γ' 1 / α') ^ 2) ≤
            α' * ((1000 / 482 : ℝ) ^ 2 * α' * p₀ ^ 2) := by
          have := mul_le_mul_of_nonneg_left hT_le
            (by positivity : 0 ≤ (1000 / 482 : ℝ) ^ 2 * α' ^ 2)
          linarith
        exact h1.trans_lt (mul_lt_mul_of_pos_left hmain hα)
      · exact lomaxCaseI_neg_gt_5_4 hα hγ hδ hp hm1_ge hT_nn ha54
  have hr2 : lomaxRho α' (-1) γ' δ' 1 ^ 2 < (482 / 1000 : ℝ) ^ 2 := by
    rw [lomaxRho_sq_eq hp, div_lt_iff₀ (mul_pos hα hv_pos)]
    have hmul := mul_lt_mul_of_pos_left hK (by norm_num : (0 : ℝ) < (482 / 1000 : ℝ) ^ 2)
    linarith
  exact ⟨(abs_lt.mp (by rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num), sq_abs]; exact hr2)).1,
    hneg⟩

/-- Concrete Case I (`β' = -1`) witness (`main.tex:960`, Table 2):
`lomaxRho (76804 / 100000) (-1) (1 / 100000) 1 1 < -(4816 / 10000)`. -/
theorem lomaxRho_caseI_neg_witness :
    lomaxRho (76804 / 100000) (-1) (1 / 100000) 1 1 < -(4816 / 10000) := by
  let a : ℚ := 76804 / 100000
  let g : ℚ := 1 / 100000
  have ha_eq : (a : ℝ) = 76804 / 100000 := by norm_num [a]
  have hg_eq : (g : ℝ) = 1 / 100000 := by norm_num [g]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by norm_num [a]
  have hg_pos : (0 : ℝ) < (g : ℝ) := by norm_num [g]
  have hp : IsLomaxParams (a : ℝ) (-1) (g : ℝ) 1 1 := by
    rw [isLomaxParams_iff]; refine ⟨ha_pos, hg_pos, one_pos, by norm_num, by norm_num, by norm_num⟩
  let μ₀ := poissonMeasure (a : ℝ).toNNReal
  let R : ℕ → ℝ := fun x₁ ↦ (g : ℝ) / ((x₁ : ℝ) + (g : ℝ))
  have hR01 := lomaxRatio_bounds hg_pos
  have hR_tail : ∀ x₁ : ℕ, x₁ ≠ 0 → R x₁ ≤ (g : ℝ) := fun x₁ hx ↦ by
    dsimp [R]; have hx1 : (1 : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
    exact div_le_self hg_pos.le (by linarith)
  have hm1_eq := lomax_m1_eq_integral ha_pos.le hg_pos
  have hm2_eq := lomax_m2_eq_integral ha_pos.le hg_pos
  have h0_int := integrable_indicator_zero (a : ℝ)
  have h0_val := integral_indicator_zero ha_pos.le
  have hR_int := integrable_lomaxRatio (α' := (a : ℝ)) hg_pos
  have hR2_int := integrable_lomaxRatio_sq (α' := (a : ℝ)) hg_pos
  have hm1_lo : Real.exp (-(a : ℝ)) ≤ Real.exp (-(a : ℝ)) * lomaxSeries 1 (g : ℝ) (a : ℝ) := by
    rw [hm1_eq, ← h0_val]
    refine integral_mono h0_int hR_int fun x ↦ ?_
    rcases x with _ | x
    · simp only [↓reduceIte, Nat.cast_zero, zero_add, div_self hg_pos.ne', le_refl]
    · positivity
  have hm1_hi : Real.exp (-(a : ℝ)) * lomaxSeries 1 (g : ℝ) (a : ℝ) ≤
      Real.exp (-(a : ℝ)) + (g : ℝ) := by
    rw [hm1_eq]
    let ub : ℕ → ℝ := fun x ↦ (if x = 0 then (1 : ℝ) else 0) + (g : ℝ)
    have hub_int : Integrable ub μ₀ := by
      change Integrable ((fun x : ℕ ↦ if x = 0 then (1 : ℝ) else 0) + fun _ : ℕ ↦ (g : ℝ))
        (poissonMeasure (a : ℝ).toNNReal)
      exact h0_int.add (integrable_const (g : ℝ))
    have hle : ∫ x : ℕ, R x ∂μ₀ ≤ ∫ x : ℕ, ub x ∂μ₀ := by
      refine integral_mono hR_int hub_int fun x ↦ ?_
      rcases x with _ | x
      · simp [ub, R, div_self hg_pos.ne', hg_pos.le]
      · simp only [ub, Nat.add_one_ne_zero, ↓reduceIte, zero_add]
        exact hR_tail (x + 1) (Nat.add_one_ne_zero x)
    have hub_val : ∫ x : ℕ, ub x ∂μ₀ = Real.exp (-(a : ℝ)) + (g : ℝ) := by
      dsimp [ub]
      rw [integral_add h0_int (integrable_const (g : ℝ)), h0_val, integral_const, measureReal_def,
        measure_univ, ENNReal.toReal_one, one_smul]
    exact hle.trans_eq hub_val
  have hm2_hi : Real.exp (-(a : ℝ)) * lomaxSeries 2 (g : ℝ) (a : ℝ) ≤
      Real.exp (-(a : ℝ)) + (g : ℝ) ^ 2 := by
    rw [hm2_eq]
    let ub2 : ℕ → ℝ := fun x ↦ (if x = 0 then (1 : ℝ) else 0) + (g : ℝ) ^ 2
    have hub2_int : Integrable ub2 μ₀ := by
      change Integrable ((fun x : ℕ ↦ if x = 0 then (1 : ℝ) else 0) + fun _ : ℕ ↦ (g : ℝ) ^ 2)
        (poissonMeasure (a : ℝ).toNNReal)
      exact h0_int.add (integrable_const ((g : ℝ) ^ 2))
    have hle : ∫ x : ℕ, R x ^ 2 ∂μ₀ ≤ ∫ x : ℕ, ub2 x ∂μ₀ := by
      refine integral_mono hR2_int hub2_int fun x ↦ ?_
      rcases x with _ | x
      · simp only [ub2, R, ↓reduceIte, Nat.cast_zero, zero_add, div_self hg_pos.ne', one_pow,
          le_add_iff_nonneg_right]
        positivity
      · simp only [ub2, Nat.add_one_ne_zero, ↓reduceIte, zero_add]
        exact pow_le_pow_left₀ (hR01 _).1 (hR_tail (x + 1) (Nat.add_one_ne_zero x)) 2
    have hub2_val : ∫ x : ℕ, ub2 x ∂μ₀ = Real.exp (-(a : ℝ)) + (g : ℝ) ^ 2 := by
      dsimp [ub2]
      rw [integral_add h0_int (integrable_const ((g : ℝ) ^ 2)), h0_val, integral_const,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    exact hle.trans_eq hub2_val
  have hea_lo : ((t8q a : ℚ) : ℝ) ≤ Real.exp (a : ℝ) := t8q_le_exp (by norm_num [a])
  have hea_hi : Real.exp (a : ℝ) ≤ ((t9q a : ℚ) : ℝ) :=
    exp_le_t9q (by norm_num [a]) (by norm_num [a])
  have hp0_lo : ((1 / t9q a : ℚ) : ℝ) ≤ Real.exp (-(a : ℝ)) := by
    push_cast; rw [one_div, Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hea_hi
  have hp0_hi : Real.exp (-(a : ℝ)) ≤ ((1 / t8q a : ℚ) : ℝ) := by
    push_cast; rw [one_div, Real.exp_neg]
    exact inv_anti₀ (by norm_num [a, t8q]) hea_lo
  have hvar_ub : lomaxVarSnd (a : ℝ) (-1) (g : ℝ) 1 1 ≤
      ((1 / t8q a + g : ℚ) : ℝ) + ((1 / t8q a + g ^ 2 : ℚ) : ℝ) -
        ((1 / t9q a : ℚ) : ℝ) ^ 2 := by
    have hsq_ge : ((1 / t9q a : ℚ) : ℝ) ^ 2 ≤
        (Real.exp (-(a : ℝ)) * lomaxSeries 1 (g : ℝ) (a : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num [a, t9q, t8q]) (hp0_lo.trans hm1_lo) 2
    have hm1' : Real.exp (-(a : ℝ)) * lomaxSeries 1 (g : ℝ) (a : ℝ) ≤
        ((1 / t8q a : ℚ) : ℝ) + (g : ℝ) := hm1_hi.trans (add_le_add hp0_hi le_rfl)
    have hm2' : Real.exp (-(a : ℝ)) * lomaxSeries 2 (g : ℝ) (a : ℝ) ≤
        ((1 / t8q a : ℚ) : ℝ) + (g : ℝ) ^ 2 := hm2_hi.trans (add_le_add hp0_hi le_rfl)
    have hsub : (1 : ℝ) + -(1 - Real.exp (-(a : ℝ)) * lomaxSeries 1 (g : ℝ) (a : ℝ)) +
        (Real.exp (-(a : ℝ)) * lomaxSeries 2 (g : ℝ) (a : ℝ) -
          (Real.exp (-(a : ℝ)) * lomaxSeries 1 (g : ℝ) (a : ℝ)) ^ 2) ≤
        ((1 / t8q a : ℚ) : ℝ) + (g : ℝ) + (((1 / t8q a : ℚ) : ℝ) + (g : ℝ) ^ 2) -
          ((1 / t9q a : ℚ) : ℝ) ^ 2 := by
      have hsum := add_le_add hm1' hm2'
      linarith [hsq_ge]
    rw [lomaxVarSnd_def]; simp only [neg_sq, one_pow, one_mul, mul_one, neg_one_mul]
    simpa only [Rat.cast_add, Rat.cast_pow] using hsub
  have hcov_lo : ((1 / t9q a : ℚ) : ℝ) / ((g : ℝ) + 1) ≤
      -lomaxCov (a : ℝ) (-1) (g : ℝ) 1 / (a : ℝ) := by
    have hsplit := lomaxCov_case1_neg_split ha_pos hg_pos
    have htail_nn : 0 ≤ ∫ x₁ : ℕ, (if x₁ = 0 then (0 : ℝ) else
        R x₁ / ((x₁ : ℝ) + (g : ℝ) + 1)) ∂μ₀ :=
      integral_nonneg fun x ↦ by split_ifs <;> positivity
    dsimp [R, μ₀] at htail_nn
    have hdiv : ((1 / t9q a : ℚ) : ℝ) / ((g : ℝ) + 1) ≤ Real.exp (-(a : ℝ)) / ((g : ℝ) + 1) :=
      div_le_div_of_nonneg_right hp0_lo (by positivity)
    linarith
  have hcov_sq_lb : ((a : ℝ) * (((1 / t9q a : ℚ) : ℝ) / ((g : ℝ) + 1))) ^ 2 ≤
      lomaxCov (a : ℝ) (-1) (g : ℝ) 1 ^ 2 := by
    have heq : lomaxCov (a : ℝ) (-1) (g : ℝ) 1 ^ 2 =
        ((a : ℝ) * (-lomaxCov (a : ℝ) (-1) (g : ℝ) 1 / (a : ℝ))) ^ 2 := by
      field_simp [ha_pos.ne']
    rw [heq]
    exact pow_le_pow_left₀ (by norm_num [a, g, t9q, t8q])
      (mul_le_mul_of_nonneg_left hcov_lo ha_pos.le) 2
  have hrat : (4816 / 10000 : ℝ) ^ 2 * (a : ℝ) *
      (((1 / t8q a + g : ℚ) : ℝ) + ((1 / t8q a + g ^ 2 : ℚ) : ℝ) - ((1 / t9q a : ℚ) : ℝ) ^ 2) <
      ((a : ℝ) * (((1 / t9q a : ℚ) : ℝ) / ((g : ℝ) + 1))) ^ 2 := by
    norm_num [a, g, t9q, t8q]
  have hv_pos := lomaxVarSnd_pos hp
  have hneg := lomaxRho_neg_of_beta_neg hp (by norm_num)
  have hsq : (4816 / 10000 : ℝ) ^ 2 < lomaxRho (a : ℝ) (-1) (g : ℝ) 1 1 ^ 2 := by
    rw [lomaxRho_sq_eq hp, lt_div_iff₀ (mul_pos ha_pos hv_pos)]
    have hmul : (4816 / 10000 : ℝ) ^ 2 * ((a : ℝ) * lomaxVarSnd (a : ℝ) (-1) (g : ℝ) 1 1) ≤
        (4816 / 10000 : ℝ) ^ 2 * (a : ℝ) *
          (((1 / t8q a + g : ℚ) : ℝ) + ((1 / t8q a + g ^ 2 : ℚ) : ℝ) -
            ((1 / t9q a : ℚ) : ℝ) ^ 2) := by
      nlinarith
    linarith
  have hlt_abs : (4816 / 10000 : ℝ) < |lomaxRho (a : ℝ) (-1) (g : ℝ) 1 1| :=
    (sq_lt_sq₀ (by norm_num) (abs_nonneg (lomaxRho (a : ℝ) (-1) (g : ℝ) 1 1))).mp (by rwa [sq_abs])
  rw [← ha_eq, ← hg_eq]
  rwa [abs_of_neg hneg, lt_neg] at hlt_abs

/-- Lifted Case I (`β' = -1`) bounds: `-(482 / 1000) < pearsonCorr < 0`
(`main.tex:960`, Table 2). -/
theorem IsLomaxPseudoPoisson.pearsonCorr_caseI_neg_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₁ X₂ : Ω → ℕ} {α' γ' δ' : ℝ}
    (hlaw : IsLomaxPseudoPoisson P X₁ X₂ α' (-1) γ' δ' 1)
    (hα : 0 < α') (hγ : 0 < γ') (hδ : 1 ≤ δ') :
    -(482 / 1000) < pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P ∧
      pearsonCorr (fun ω ↦ (X₁ ω : ℝ)) (fun ω ↦ (X₂ ω : ℝ)) P < 0 := by
  have hp : IsLomaxParams α' (-1) γ' δ' 1 := by
    rw [isLomaxParams_iff]; refine ⟨hα, hγ, one_pos, by norm_num, by linarith, by linarith⟩
  rw [hlaw.pearsonCorr_eq hp]; exact lomaxRho_caseI_neg_bounds hα hγ hδ

/-- Joint non-vacuity witnesses for Table 2 Lomax sub-model correlation bounds (`main.tex:952-969`):
instantiates non-degenerate Case I (`β' = -1`), Case IV (`β' = -1, γ' = 1`), Case IV
(`β' = 1, γ' = 1`), and Case V (`δ' = 0, γ' = 1`) models with positive atom mass and exact Table 2
correlation inequalities. -/
theorem lomaxBounds_nonvacuity_witness :
    (IsLomaxCaseI (76804 / 100000) (-1) (1 / 100000) 1 1 ∧
      0 < (lomaxMeasure (76804 / 100000) (-1) (1 / 100000) 1 1).real {(0, 0)} ∧
      -(482 / 1000) < lomaxRho (76804 / 100000) (-1) (1 / 100000) 1 1 ∧
      lomaxRho (76804 / 100000) (-1) (1 / 100000) 1 1 < -(4816 / 10000)) ∧
    (IsLomaxCaseIV (12345 / 10000) (-1) 1 1 1 ∧
      0 < (lomaxMeasure (12345 / 10000) (-1) 1 1 1).real {(0, 0)} ∧
      -(315 / 1000) < lomaxRho (12345 / 10000) (-1) 1 1 1 ∧
      lomaxRho (12345 / 10000) (-1) 1 1 1 < -(3146 / 10000)) ∧
    (IsLomaxCaseIV 1 1 1 0 1 ∧
      0 < (lomaxMeasure 1 1 1 0 1).real {(0, 0)} ∧
      0 < lomaxRho 1 1 1 0 1 ∧ lomaxRho 1 1 1 0 1 < Real.sqrt 3 / 3) ∧
    (IsLomaxCaseV 1 1 1 0 1 ∧
      0 < (lomaxMeasure 1 1 1 0 1).real {(0, 0)} ∧
      0 < lomaxRho 1 1 1 0 1 ∧ lomaxRho 1 1 1 0 1 < 1) := by
  have hc1 : IsLomaxCaseI (76804 / 100000) (-1) (1 / 100000) 1 1 := by
    simp [isLomaxCaseI_iff]
  have hc4n : IsLomaxCaseIV (12345 / 10000) (-1) 1 1 1 := by
    simp [isLomaxCaseIV_iff]
  have hc4p : IsLomaxCaseIV 1 1 1 0 1 := by
    simp [isLomaxCaseIV_iff]
  have hc5 : IsLomaxCaseV 1 1 1 0 1 := by
    simp [isLomaxCaseV_iff]
  refine ⟨⟨hc1, ?_, (lomaxRho_caseI_neg_bounds (by norm_num) (by norm_num) le_rfl).1,
      lomaxRho_caseI_neg_witness⟩,
    ⟨hc4n, ?_, (lomaxRho_caseIV_neg_bounds (by norm_num) le_rfl).1, lomaxRho_caseIV_neg_witness⟩,
    ⟨hc4p, ?_, lomaxRho_caseIV_pos_bounds one_pos le_rfl⟩,
    ⟨hc5, ?_, lomaxRho_caseV_pos_bounds hc5⟩⟩
  · rw [lomaxMeasure_real_singleton hc1.isLomaxUnitEta.isLomaxParams]; norm_num; positivity
  · rw [lomaxMeasure_real_singleton hc4n.isLomaxCaseI.isLomaxUnitEta.isLomaxParams]; norm_num
    positivity
  · rw [lomaxMeasure_real_singleton hc4p.isLomaxCaseI.isLomaxUnitEta.isLomaxParams]; norm_num
    positivity
  · rw [lomaxMeasure_real_singleton hc5.isLomaxCaseIII.isLomaxUnitEta.isLomaxParams]; norm_num
    positivity

end Papers.arxiv_2511_14741
