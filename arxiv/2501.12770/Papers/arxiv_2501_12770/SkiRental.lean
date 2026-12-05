module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad Benomar, Vianney Perchet, "On
   Tradeoffs in Learning-Augmented Algorithms", arXiv:2501.12770,
   https://arxiv.org/abs/2501.12770. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average-Case Analysis in Continuous Ski-Rental

Formalization of Section 4 of Ziyad Benomar and Vianney Perchet,
*On Tradeoffs in Learning-Augmented Algorithms* (`arXiv:2501.12770`, `main.tex:739-958`).

## Main definitions

* `Papers.arxiv_2501_12770.skiRentalCost`: total cost of a deterministic continuous ski-rental
  strategy buying at time `t` on season length `x` with buying cost `b`.
* `Papers.arxiv_2501_12770.skiRentalOpt`: optimal offline cost `min x b`.
* `Papers.arxiv_2501_12770.skiRentalBuyTime`: buying threshold of Algorithm 1
  (`\label{algo:ski}`, `main.tex:755-764`).
* `Papers.arxiv_2501_12770.skiRentalAlg`: cost of Algorithm 1 (`A^{SR}_{λ, ρ}(x, y)`).
* `Papers.arxiv_2501_12770.skiRentalOptLambda`: optimal parameter `λ*` from Corollary 4.2.1
  (`\label{cor:sr-avg}`, `main.tex:905`).

## Main results

* `Papers.arxiv_2501_12770.skiRental_smoothness_theorem`: Theorem 4.1
  (`\label{thm:sr-smoothness}`, `main.tex:769-774`), establishing Pareto-optimal consistency
  `1 + λ`, robustness `1 + 1 / λ`, and smoothness factor `1 + λ / ρ`.
* `Papers.arxiv_2501_12770.skiRental_avg_theorem`: Theorem 4.2
  (`\label{thm:sr-avg}`, `main.tex:849-854`), upper bounding the expected competitive ratio when
  `Pr(1_{y ≥ b} = 1_{x ≥ b}) ≥ Q`.
* `Papers.arxiv_2501_12770.skiRental_avg_corollary`: Corollary 4.2.1
  (`\label{cor:sr-avg}`, `main.tex:904-910`), optimizing `ρ = 0` and `λ = λ*`.
* `Papers.arxiv_2501_12770.skiRental_avg_nonvacuous`: non-degenerate joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2501_12770

open MeasureTheory

/-- Total cost in continuous ski-rental with buying cost `b`, buying time `t`, and true season
duration `x`: rent for duration `x` if `x < t`, otherwise rent until `t` and pay `b` to buy
(`main.tex:741-743`). -/
noncomputable def skiRentalCost (b t x : ℝ) : ℝ :=
  if x < t then x else t + b

/-- Optimal offline cost in continuous ski-rental: `min x b` (`main.tex:770`). -/
def skiRentalOpt (b x : ℝ) : ℝ :=
  min x b

/-- Buying time chosen by Algorithm 1 (`\label{algo:ski}`, `main.tex:755-764`):
buy at time `λ * b` if `y ≥ b`, and at time `(1 + ρ * (1 / λ - 1)) * b` if `y < b`. -/
noncomputable def skiRentalBuyTime (b lmb rho y : ℝ) : ℝ :=
  if b ≤ y then lmb * b else (1 + rho * (1 / lmb - 1)) * b

/-- Total cost incurred by Algorithm 1 (`A^{SR}_{λ, ρ}(x, y)`,
`main.tex:755-764`) on season length `x` given buying cost `b`, hyperparameters `lmb`, `rho`,
and prediction `y`. -/
noncomputable def skiRentalAlg (b lmb rho x y : ℝ) : ℝ :=
  skiRentalCost b (skiRentalBuyTime b lmb rho y) x

/-- Optimal hyperparameter `λ*` from Corollary 4.2.1 (`\label{cor:sr-avg}`, `main.tex:905`):
`λ* = (1 / 2) * √((1 / Q - 1) * (1 / Q + 3)) - (1 / 2) * (1 / Q - 1)`. -/
noncomputable def skiRentalOptLambda (Q : ℝ) : ℝ :=
  (1 / 2) * Real.sqrt ((1 / Q - 1) * (1 / Q + 3)) - (1 / 2) * (1 / Q - 1)

private lemma skiRentalOpt_pos {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    0 < skiRentalOpt b x :=
  lt_min hx hb

/-- Robustness of Algorithm 1 (`\label{thm:sr-smoothness}`, first branch, `main.tex:784-796`):
for all `b > 0`, `λ ∈ (0, 1]`, `ρ ∈ [0, 1]`, `x > 0`, and `y : ℝ`,
`A^{SR}_{λ, ρ}(x, y) / min(x, b) ≤ 1 + 1 / λ`. -/
theorem skiRentalAlg_robustness {b lmb rho x y : ℝ}
    (hb : 0 < b) (hlmb0 : 0 < lmb) (hlmb1 : lmb ≤ 1)
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1) (hx : 0 < x) :
    skiRentalAlg b lmb rho x y / skiRentalOpt b x ≤ 1 + 1 / lmb := by
  have hopt : 0 < skiRentalOpt b x := skiRentalOpt_pos hb hx
  rw [div_le_iff₀ hopt]
  unfold skiRentalAlg skiRentalBuyTime skiRentalCost skiRentalOpt
  set β : ℝ := 1 + rho * (1 / lmb - 1)
  have h1_le_inv : 1 ≤ 1 / lmb := (one_le_div hlmb0).2 hlmb1
  have hβ_ge : 1 ≤ β := by
    dsimp only [β]
    nlinarith
  have hβ_le : β ≤ 1 / lmb := by
    dsimp only [β]
    nlinarith
  by_cases hy : b ≤ y
  · rw [ite_eq_left hy]
    by_cases h1 : x < lmb * b
    · rw [ite_eq_left h1]
      have hxb : x ≤ b := by nlinarith
      rw [min_eq_left hxb]
      nlinarith
    · rw [ite_eq_right h1]
      push Not at h1
      by_cases h2 : x < b
      · rw [min_eq_left h2.le]
        have hmul : (lmb + 1) * b ≤ (1 + 1 / lmb) * x := by
          have : (1 + 1 / lmb) * (lmb * b) = (lmb + 1) * b := by field_simp
          nlinarith [show 0 ≤ 1 + 1 / lmb by positivity]
        linarith
      · push Not at h2
        rw [min_eq_right h2]
        nlinarith
  · rw [ite_eq_right hy]
    by_cases h1 : x < β * b
    · rw [ite_eq_left h1]
      by_cases h2 : x < b
      · rw [min_eq_left h2.le]
        nlinarith
      · push Not at h2
        rw [min_eq_right h2]
        nlinarith
    · rw [ite_eq_right h1]
      push Not at h1
      have hbx : b ≤ x := by nlinarith
      rw [min_eq_right hbx]
      nlinarith

/-- Consistency and smoothness bound of Algorithm 1 (`\label{thm:sr-smoothness}`, second branch,
`main.tex:799-842`): for all `b > 0`, `λ ∈ (0, 1]`, `ρ ∈ (0, 1]`, `x > 0`, and `y : ℝ`,
`A^{SR}_{λ, ρ}(x, y) / min(x, b) ≤ (1 + λ) + (1 + λ / ρ) * |x - y| / min(x, b)`. -/
theorem skiRentalAlg_smoothness {b lmb rho x y : ℝ}
    (hb : 0 < b) (hlmb0 : 0 < lmb) (hlmb1 : lmb ≤ 1)
    (hrho0 : 0 < rho) (hrho1 : rho ≤ 1) (hx : 0 < x) :
    skiRentalAlg b lmb rho x y / skiRentalOpt b x ≤
      (1 + lmb) + (1 + lmb / rho) * (|x - y| / skiRentalOpt b x) := by
  have hopt : 0 < skiRentalOpt b x := skiRentalOpt_pos hb hx
  have hgoal : skiRentalAlg b lmb rho x y ≤
      (1 + lmb) * skiRentalOpt b x + (1 + lmb / rho) * |x - y| := by
    unfold skiRentalAlg skiRentalBuyTime skiRentalCost skiRentalOpt
    have hsmooth_ge : 1 + lmb ≤ 1 + lmb / rho := by
      have : lmb ≤ lmb / rho := (le_div_iff₀ hrho0).2 (by nlinarith)
      linarith
    have hsmooth_pos : 0 ≤ 1 + lmb / rho := by positivity
    have hη_nn : 0 ≤ |x - y| := abs_nonneg _
    set β : ℝ := 1 + rho * (1 / lmb - 1)
    by_cases hy : b ≤ y
    · rw [ite_eq_left hy]
      by_cases h1 : x < lmb * b
      · rw [ite_eq_left h1]
        have hxb : x ≤ b := by nlinarith
        rw [min_eq_left hxb]
        nlinarith
      · rw [ite_eq_right h1]
        push Not at h1
        by_cases h2 : x < b
        · rw [min_eq_left h2.le]
          have hxy : y - x ≤ |x - y| := by
            rw [abs_sub_comm]
            exact le_abs_self (y - x)
          have hb_le : b ≤ x + |x - y| := by linarith
          nlinarith
        · push Not at h2
          rw [min_eq_right h2]
          nlinarith
    · rw [ite_eq_right hy]
      push Not at hy
      by_cases h1 : x < β * b
      · rw [ite_eq_left h1]
        by_cases h2 : x < b
        · rw [min_eq_left h2.le]
          nlinarith
        · push Not at h2
          rw [min_eq_right h2]
          have hη : x - y ≤ |x - y| := le_abs_self (x - y)
          have hxb : x ≤ b + |x - y| := by linarith
          have hlmb_rho : 0 ≤ lmb / rho := by positivity
          nlinarith
      · rw [ite_eq_right h1]
        push Not at h1
        have h1_le_inv : 1 ≤ 1 / lmb := (one_le_div hlmb0).2 hlmb1
        have hβ_ge : 1 ≤ β := by
          dsimp only [β]
          nlinarith
        have hbx : b ≤ x := by nlinarith
        rw [min_eq_right hbx]
        rcases hlmb1.eq_or_lt with rfl | hlmb_lt
        · have hβ1 : β = 1 := by simp [β]
          rw [hβ1]
          nlinarith
        · have hβ_gt : 1 < β := by
            have : 1 < 1 / lmb := (one_lt_div hlmb0).2 hlmb_lt
            dsimp only [β]
            nlinarith
          have hβ_sub_pos : 0 < β - 1 := sub_pos.2 hβ_gt
          have hη_ge : (β - 1) * b ≤ |x - y| := by
            have hxy : x - y ≤ |x - y| := le_abs_self (x - y)
            linarith
          have hratio : (β - lmb) / (β - 1) = 1 + lmb / rho := by
            have hne1 : β - 1 ≠ 0 := hβ_sub_pos.ne'
            have hne2 : lmb ≠ 0 := hlmb0.ne'
            have hne3 : rho ≠ 0 := hrho0.ne'
            have hne4 : 1 - lmb ≠ 0 := sub_ne_zero.2 hlmb_lt.ne'
            dsimp only [β] at hne1 ⊢
            field_simp
            ring
          have hkey : (β - lmb) * b ≤ (1 + lmb / rho) * |x - y| := by
            rw [← hratio, div_mul_eq_mul_div, le_div_iff₀ hβ_sub_pos]
            have hβ_sub_lmb : 0 ≤ β - lmb := by linarith
            nlinarith
          linarith
  have := div_le_div_of_nonneg_right hgoal hopt.le
  rw [add_div, mul_div_cancel_right₀ _ hopt.ne', mul_div_assoc] at this
  exact this

/-- Theorem 4.1 (`\label{thm:sr-smoothness}`, `main.tex:769-774`): for all `b > 0`,
`λ ∈ (0, 1]`, `ρ ∈ (0, 1]`, `x > 0`, and `y : ℝ`,
`A^{SR}_{λ, ρ}(x, y) / min(x, b) ≤ min (1 + 1 / λ) ((1 + λ) + (1 + λ / ρ) * |x - y| / min(x, b))`.
-/
theorem skiRental_smoothness_theorem {b lmb rho x y : ℝ}
    (hb : 0 < b) (hlmb0 : 0 < lmb) (hlmb1 : lmb ≤ 1)
    (hrho0 : 0 < rho) (hrho1 : rho ≤ 1) (hx : 0 < x) :
    skiRentalAlg b lmb rho x y / skiRentalOpt b x ≤
      min (1 + 1 / lmb)
        ((1 + lmb) + (1 + lmb / rho) * (|x - y| / skiRentalOpt b x)) :=
  le_min (skiRentalAlg_robustness hb hlmb0 hlmb1 hrho0.le hrho1 hx)
    (skiRentalAlg_smoothness hb hlmb0 hlmb1 hrho0 hrho1 hx)

private lemma measureReal_univ_eq_one' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : μ.real Set.univ = 1 := by
  simp [Measure.real]

private lemma measureReal_le_one' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ≤ 1 := by
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := s))

private lemma skiRentalAlg_indicator_eq {Ω : Type*} (b lmb rho x : ℝ) (y : Ω → ℝ) :
    (fun ω ↦ skiRentalAlg b lmb rho x (y ω)) =
      fun ω ↦ Set.indicator {ω | b ≤ y ω} (fun _ ↦ skiRentalCost b (lmb * b) x) ω +
        Set.indicator {ω | b ≤ y ω}ᶜ (fun _ ↦ skiRentalCost b ((1 + rho * (1 / lmb - 1)) * b) x) ω
    := by
  ext ω
  simp only [skiRentalAlg, skiRentalBuyTime]
  by_cases h : b ≤ y ω
  · simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
  · simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]

private lemma integral_skiRentalAlg_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b lmb rho x : ℝ} {y : Ω → ℝ}
    (hy : MeasurableSet {ω | b ≤ y ω}) :
    ∫ ω, skiRentalAlg b lmb rho x (y ω) ∂μ =
      μ.real {ω | b ≤ y ω} * skiRentalCost b (lmb * b) x +
      (1 - μ.real {ω | b ≤ y ω}) * skiRentalCost b ((1 + rho * (1 / lmb - 1)) * b) x := by
  rw [skiRentalAlg_indicator_eq,
    integral_add ((integrable_const _).indicator hy) ((integrable_const _).indicator hy.compl),
    integral_indicator_const _ hy, integral_indicator_const _ hy.compl,
    smul_eq_mul, smul_eq_mul, measureReal_compl hy, measureReal_univ_eq_one']

/-- Theorem 4.2 (`\label{thm:sr-avg}`, `main.tex:849-854`): for all `b > 0`, `x > 0`,
`λ ∈ (0, 1]`, `ρ ≥ 0`, and any random prediction `y` with
`Pr(1_{y ≥ b} = 1_{x ≥ b}) ≥ Q`,
`E[A^{SR}_{λ, ρ}(x, y)] / min(x, b)` is at most
`max (2 + (1 / λ - 1) * ((1 - Q) * ρ - Q * λ)) (1 + (1 - Q) / λ)`. -/
theorem skiRental_avg_theorem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b lmb rho x Q : ℝ} {y : Ω → ℝ}
    (hb : 0 < b) (hx : 0 < x) (hlmb0 : 0 < lmb) (hlmb1 : lmb ≤ 1) (hrho0 : 0 ≤ rho)
    (hy : MeasurableSet {ω | b ≤ y ω})
    (hQ : Q ≤ μ.real {ω | b ≤ y ω ↔ b ≤ x}) :
    (∫ ω, skiRentalAlg b lmb rho x (y ω) ∂μ) / skiRentalOpt b x ≤
      max (2 + (1 / lmb - 1) * ((1 - Q) * rho - Q * lmb)) (1 + (1 - Q) / lmb) := by
  rw [integral_skiRentalAlg_eq hy]
  set q := μ.real {ω | b ≤ y ω}
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := measureReal_le_one' μ _
  set β : ℝ := 1 + rho * (1 / lmb - 1)
  have h1_le_inv : 1 ≤ 1 / lmb := (one_le_div hlmb0).2 hlmb1
  have hβ_ge : 1 ≤ β := by dsimp only [β]; nlinarith
  by_cases hxb : b ≤ x
  · apply le_trans _ (le_max_left _ _)
    have hset : {ω | b ≤ y ω ↔ b ≤ x} = {ω | b ≤ y ω} := by
      ext ω; simp [hxb]
    rw [hset] at hQ
    have hq_ge : Q ≤ q := hQ
    have hopt_eq : skiRentalOpt b x = b := min_eq_right hxb
    rw [hopt_eq]
    have hcost1 : skiRentalCost b (lmb * b) x = (1 + lmb) * b := by
      unfold skiRentalCost
      rw [ite_eq_right (by nlinarith)]
      ring
    have hcost2 : skiRentalCost b (β * b) x ≤ (1 + β) * b := by
      unfold skiRentalCost
      split_ifs with hlt
      · linarith
      · ring_nf; exact le_rfl
    have hnum : q * skiRentalCost b (lmb * b) x + (1 - q) * skiRentalCost b (β * b) x ≤
        (q * (1 + lmb) + (1 - q) * (1 + β)) * b := by
      rw [hcost1]
      nlinarith
    have hdiv : (q * skiRentalCost b (lmb * b) x + (1 - q) * skiRentalCost b (β * b) x) / b ≤
        q * (1 + lmb) + (1 - q) * (1 + β) := by
      rw [div_le_iff₀ hb]; exact hnum
    have halg : q * (1 + lmb) + (1 - q) * (1 + β) =
        2 + (1 / lmb - 1) * ((1 - q) * rho - q * lmb) := by
      dsimp only [β]
      field_simp
      ring
    have hmono : 2 + (1 / lmb - 1) * ((1 - q) * rho - q * lmb) ≤
        2 + (1 / lmb - 1) * ((1 - Q) * rho - Q * lmb) := by
      have hdiff : ((1 - Q) * rho - Q * lmb) - ((1 - q) * rho - q * lmb) =
          (q - Q) * (rho + lmb) := by ring
      have hprod : 0 ≤ (1 / lmb - 1) * ((q - Q) * (rho + lmb)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
      linarith
    linarith
  · apply le_trans _ (le_max_right _ _)
    push Not at hxb
    have hset : {ω | b ≤ y ω ↔ b ≤ x} = {ω | b ≤ y ω}ᶜ := by
      ext ω; simp [not_le.2 hxb]
    rw [hset, measureReal_compl hy, measureReal_univ_eq_one'] at hQ
    have hq_le : q ≤ 1 - Q := by
      change μ.real {ω | b ≤ y ω} ≤ 1 - Q
      linarith
    have hopt_eq : skiRentalOpt b x = x := min_eq_left hxb.le
    rw [hopt_eq]
    have hcost2 : skiRentalCost b (β * b) x = x := by
      unfold skiRentalCost
      rw [ite_eq_left (by nlinarith)]
    have hcost1 : skiRentalCost b (lmb * b) x ≤ (1 + 1 / lmb) * x := by
      unfold skiRentalCost
      split_ifs with hlt
      · nlinarith
      · push Not at hlt
        have : (1 + 1 / lmb) * (lmb * b) = lmb * b + b := by field_simp
        nlinarith [show 0 ≤ 1 + 1 / lmb by positivity]
    have hnum : q * skiRentalCost b (lmb * b) x + (1 - q) * skiRentalCost b (β * b) x ≤
        (q * (1 + 1 / lmb) + (1 - q)) * x := by
      rw [hcost2]
      nlinarith
    have hdiv : (q * skiRentalCost b (lmb * b) x + (1 - q) * skiRentalCost b (β * b) x) / x ≤
        q * (1 + 1 / lmb) + (1 - q) := by
      rw [div_le_iff₀ hx]; exact hnum
    have halg : q * (1 + 1 / lmb) + (1 - q) = 1 + q / lmb := by ring
    have hmono : 1 + q / lmb ≤ 1 + (1 - Q) / lmb := by
      have := div_le_div_of_nonneg_right hq_le hlmb0.le
      linarith
    linarith

/-- The optimal parameter `λ*` of Corollary 4.2.1 lies in `[0, 1]` for all `Q ∈ (0, 1]`
(`main.tex:931-939`). -/
theorem skiRentalOptLambda_mem_Icc {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q ≤ 1) :
    skiRentalOptLambda Q ∈ Set.Icc (0 : ℝ) 1 := by
  unfold skiRentalOptLambda
  set d : ℝ := 1 / Q - 1
  have hd : 0 ≤ d := sub_nonneg.2 ((one_le_div hQ0).2 hQ1)
  have h1Q3 : 1 / Q + 3 = d + 4 := by dsimp only [d]; ring
  rw [h1Q3]
  constructor
  · have hsq : d ≤ Real.sqrt (d * (d + 4)) := by
      calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd).symm
        _ ≤ Real.sqrt (d * (d + 4)) := Real.sqrt_le_sqrt (by nlinarith)
    linarith
  · have hsq : Real.sqrt (d * (d + 4)) ≤ d + 2 := by
      calc Real.sqrt (d * (d + 4)) ≤ Real.sqrt ((d + 2) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = d + 2 := Real.sqrt_sq (by linarith)
    linarith

/-- For `Q ∈ (0, 1)`, the optimal parameter `λ*` is strictly positive. -/
theorem skiRentalOptLambda_pos {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) :
    0 < skiRentalOptLambda Q := by
  unfold skiRentalOptLambda
  set d : ℝ := 1 / Q - 1
  have hd : 0 < d := sub_pos.2 ((one_lt_div hQ0).2 hQ1)
  have h1Q3 : 1 / Q + 3 = d + 4 := by dsimp only [d]; ring
  rw [h1Q3]
  have hsq : d < Real.sqrt (d * (d + 4)) := by
    calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd.le).symm
      _ < Real.sqrt (d * (d + 4)) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  linarith

/-- Corollary 4.2.1 (`\label{cor:sr-avg}`, `main.tex:904-910`): setting `ρ = 0` and `λ = λ*(Q)`
in Theorem 4.2 yields
`E[A^{SR}_{λ*, 0}(x, y)] / min(x, b) ≤ (3 - Q) / 2 + (1 / 2) * √((1 - Q) * (1 + 3 * Q))`
for all `Q ∈ (0, 1]` (generalizing `Q ∈ [1 / 2, 1]`). -/
theorem skiRental_avg_corollary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b x Q : ℝ} {y : Ω → ℝ}
    (hb : 0 < b) (hx : 0 < x) (hQ0 : 0 < Q) (hQ1 : Q ≤ 1)
    (hy : MeasurableSet {ω | b ≤ y ω})
    (hQ : Q ≤ μ.real {ω | b ≤ y ω ↔ b ≤ x}) :
    (∫ ω, skiRentalAlg b (skiRentalOptLambda Q) 0 x (y ω) ∂μ) / skiRentalOpt b x ≤
      (3 - Q) / 2 + (1 / 2) * Real.sqrt ((1 - Q) * (1 + 3 * Q)) := by
  rcases hQ1.eq_or_lt with rfl | hQlt
  · -- Edge case `Q = 1`, where `λ* = 0` and `y` is a.s. on the same side of `b` as `x`.
    have hlmb : skiRentalOptLambda 1 = 0 := by
      simp [skiRentalOptLambda]
    rw [hlmb, integral_skiRentalAlg_eq hy]
    have hrhs : (3 - 1) / 2 + (1 / 2) * Real.sqrt ((1 - 1) * (1 + 3 * 1)) = 1 := by norm_num
    rw [hrhs]
    by_cases hxb : b ≤ x
    · have hset : {ω | b ≤ y ω ↔ b ≤ x} = {ω | b ≤ y ω} := by ext ω; simp [hxb]
      rw [hset] at hQ
      have hq1 : μ.real {ω | b ≤ y ω} = 1 := le_antisymm (measureReal_le_one' μ _) hQ
      rw [hq1]
      have hcost : skiRentalCost b (0 * b) x = b := by
        unfold skiRentalCost
        rw [zero_mul, ite_eq_right (not_lt.2 hx.le), zero_add]
      rw [hcost, skiRentalOpt, min_eq_right hxb]
      simp [hb.ne']
    · push Not at hxb
      have hset : {ω | b ≤ y ω ↔ b ≤ x} = {ω | b ≤ y ω}ᶜ := by
        ext ω; simp [not_le.2 hxb]
      rw [hset, measureReal_compl hy, measureReal_univ_eq_one'] at hQ
      have hq0 : μ.real {ω | b ≤ y ω} = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
      rw [hq0]
      have hcost : skiRentalCost b ((1 + 0 * (1 / 0 - 1)) * b) x = x := by
        unfold skiRentalCost
        simp [hxb]
      rw [hcost, skiRentalOpt, min_eq_left hxb.le]
      simp [hx.ne']
  · -- Main case `Q ∈ (0, 1)`, where `λ* ∈ (0, 1]`.
    set lmb := skiRentalOptLambda Q
    have hlmb_pos : 0 < lmb := skiRentalOptLambda_pos hQ0 hQlt
    have hlmb_le : lmb ≤ 1 := (skiRentalOptLambda_mem_Icc hQ0 hQlt.le).2
    have hmain := skiRental_avg_theorem hb hx hlmb_pos hlmb_le le_rfl hy hQ
    have hquad : lmb ^ 2 + (1 / Q - 1) * lmb - (1 / Q - 1) = 0 := by
      dsimp only [lmb, skiRentalOptLambda]
      set d : ℝ := 1 / Q - 1
      have hd : 0 ≤ d := sub_nonneg.2 ((one_le_div hQ0).2 hQlt.le)
      have h1Q3 : 1 / Q + 3 = d + 4 := by dsimp only [d]; ring
      rw [h1Q3]
      have hsq : Real.sqrt (d * (d + 4)) ^ 2 = d * (d + 4) :=
        Real.sq_sqrt (by positivity)
      nlinarith
    have heq1 : 2 + (1 / lmb - 1) * ((1 - Q) * 0 - Q * lmb) = 2 - (1 - lmb) * Q := by
      field_simp [hlmb_pos.ne']
      ring
    have heq2 : 1 + (1 - Q) / lmb = 2 - (1 - lmb) * Q := by
      have hQne : Q ≠ 0 := hQ0.ne'
      have hlne : lmb ≠ 0 := hlmb_pos.ne'
      have hquad' : Q * lmb ^ 2 + (1 - Q) * lmb - (1 - Q) = 0 := by
        have := congrArg (Q * ·) hquad
        field_simp [hQne] at this
        linarith
      field_simp [hlne]
      linarith
    have hval : 2 - (1 - lmb) * Q =
        (3 - Q) / 2 + (1 / 2) * Real.sqrt ((1 - Q) * (1 + 3 * Q)) := by
      dsimp only [lmb, skiRentalOptLambda]
      have hsqrt_mul : Q * Real.sqrt ((1 / Q - 1) * (1 / Q + 3)) =
          Real.sqrt ((1 - Q) * (1 + 3 * Q)) := by
        calc Q * Real.sqrt ((1 / Q - 1) * (1 / Q + 3))
            = Real.sqrt (Q ^ 2) * Real.sqrt ((1 / Q - 1) * (1 / Q + 3)) := by
                rw [Real.sqrt_sq hQ0.le]
          _ = Real.sqrt (Q ^ 2 * ((1 / Q - 1) * (1 / Q + 3))) :=
                (Real.sqrt_mul (sq_nonneg Q) _).symm
          _ = Real.sqrt ((1 - Q) * (1 + 3 * Q)) := by
                congr 1; field_simp [hQ0.ne']
      have hQne : Q ≠ 0 := hQ0.ne'
      calc
        2 - (1 - ((1 / 2) * Real.sqrt ((1 / Q - 1) * (1 / Q + 3)) - (1 / 2) * (1 / Q - 1))) * Q
            = 2 - Q - (1 / 2) * (1 - Q) +
              (1 / 2) * (Q * Real.sqrt ((1 / Q - 1) * (1 / Q + 3))) := by
              field_simp [hQne]; ring
        _ = (3 - Q) / 2 + (1 / 2) * Real.sqrt ((1 - Q) * (1 + 3 * Q)) := by
              rw [hsqrt_mul]; ring
    rw [heq1, heq2, max_self, hval] at hmain
    exact hmain

/-- Remark after Corollary 4.2.1 (`main.tex:920`): at `Q = 1 / 2`, the expected competitive ratio
bound of Corollary 4.2.1 is strictly smaller than `2` (the best deterministic worst-case ratio). -/
theorem skiRental_avg_half_lt_two :
    (3 - (1 / 2 : ℝ)) / 2 + (1 / 2) * Real.sqrt ((1 - 1 / 2) * (1 + 3 * (1 / 2))) < 2 := by
  have hsq : Real.sqrt ((1 - (1 / 2 : ℝ)) * (1 + 3 * (1 / 2))) < 3 / 2 := by
    calc Real.sqrt ((1 - (1 / 2 : ℝ)) * (1 + 3 * (1 / 2)))
        < Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 3 / 2 := Real.sqrt_sq (by norm_num)
  linarith

/-- Non-degenerate joint-hypothesis witness for Theorems 4.1, 4.2, and Corollary 4.2.1
on a concrete probability space (`b = 10`, `x = 12`, `Q = 3 / 4`, `λ = 1 / 2`, `ρ = 1 / 2`). -/
theorem skiRental_avg_nonvacuous :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (y : Bool → ℝ),
      MeasurableSet {ω | (10 : ℝ) ≤ y ω} ∧
      (3 / 4 : ℝ) ≤ μ.real {ω | (10 : ℝ) ≤ y ω ↔ (10 : ℝ) ≤ 12} ∧
      (∫ ω, skiRentalAlg 10 (1 / 2) (1 / 2) 12 (y ω) ∂μ) / skiRentalOpt 10 12 ≤
        max (2 + (1 / (1 / 2) - 1) * ((1 - 3 / 4) * (1 / 2) - (3 / 4) * (1 / 2)))
          (1 + (1 - 3 / 4) / (1 / 2)) := by
  let μ : Measure Bool := (3 / 4 : ENNReal) • Measure.dirac true +
    (1 / 4 : ENNReal) • Measure.dirac false
  have hμ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  let y : Bool → ℝ := fun b ↦ if b then 15 else 5
  have hy : MeasurableSet {ω : Bool | (10 : ℝ) ≤ y ω} := trivial
  have hset : {ω : Bool | (10 : ℝ) ≤ y ω ↔ (10 : ℝ) ≤ 12} = {true} := by
    ext b; cases b <;> norm_num [y]
  have hQ : (3 / 4 : ℝ) ≤ μ.real {ω : Bool | (10 : ℝ) ≤ y ω ↔ (10 : ℝ) ≤ 12} := by
    rw [hset]
    simp only [Measure.real, μ, add_apply, smul_apply,
      Measure.dirac_apply' _ (MeasurableSet.singleton true), Set.indicator_singleton,
      Pi.one_apply, smul_eq_mul]
    norm_num
  exact ⟨μ, hμ, y, hy, hQ,
    skiRental_avg_theorem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hy hQ⟩

end Papers.arxiv_2501_12770
