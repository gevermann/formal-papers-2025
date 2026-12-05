module

/- Source paper attribution (adapted work):
   Adapted from: Wenqing Ai, Hanyu Cheng, and Wei Qi, "Optimizing Urban Electric Vehicle Charging
   and Battery Swapping Infrastructure: A Location-Inventory-Grid Model", arXiv:2511.14308 (v1),
   https://arxiv.org/abs/2511.14308v1 (submitted 2025-11-18),
   Transportation Research Part E 214 (2026), 104897, DOI: 10.1016/j.tre.2026.104897.
   Copyright (c) 2025 Wenqing Ai, Hanyu Cheng, and Wei Qi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or publisher is implied.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Regulation Market Performance and Capacity Bounds

This file formalizes the frequency-regulation market performance requirement and regulation
capacity derivations of Sections 5.3 and 5.4 of Ai, Cheng, and Qi (`arXiv:2511.14308v1`).

## Main declarations

### Section 5.3: AGC mileage and minimum performance proportion
* `Papers.arxiv_2511_14308.agcClamp`: symmetric power clamping `x ↦ max (-b) (min b x)`.
* `Papers.arxiv_2511_14308.requestedMileage`: cumulative requested AGC mileage for capacity bid
  `Bbar`.
* `Papers.arxiv_2511_14308.fulfilledMileage`: cumulative dispatched mileage under interval
  capacities.
* `Papers.arxiv_2511_14308.normalizedFulfilledMileage`: unit-bid mileage under uniform
  proportion `η`.
* `Papers.arxiv_2511_14308.minPerformanceProportion`: infimal proportion `η_z` attaining
  performance `θ`.
* `Papers.arxiv_2511_14308.requestedMileage_eq_abs_mul`,
  `Papers.arxiv_2511_14308.fulfilledMileage_const_eq_mul_normalized`,
  `Papers.arxiv_2511_14308.minPerformanceProportion_eq_sInf_bid`: bid-independence scaling laws
  and equality of bid-dependent and bid-independent infimal proportions.
* `Papers.arxiv_2511_14308.minPerformanceProportion_mem_Icc`,
  `Papers.arxiv_2511_14308.normalizedFulfilledMileage_minPerformanceProportion_ge`,
  `Papers.arxiv_2511_14308.minPerformanceProportion_le_iff`: existence, attainment, and
  sublevel characterization of the infimal performance proportion on `[0, 1]`.
* `Papers.arxiv_2511_14308.fulfilledMileage_ge_of_forall_ge`,
  `Papers.arxiv_2511_14308.fulfilledMileage_const_ge_iff`: uniform floor sufficiency and
  constant-capacity equivalence.

### Section 5.4: Available regulation capacity, Bernoulli variance, and chance-constrained bounds
* `Papers.arxiv_2511_14308.availableRegCapacityFromStocks`,
  `Papers.arxiv_2511_14308.availableRegCapacity`: regulation capacity from station battery
  inventories and in-transit batteries `L_z`.
* `Papers.arxiv_2511_14308.paperInTransitVariance`,
  `Papers.arxiv_2511_14308.correctedInTransitVariance`: the source paper's variance expression
  and the true Bernoulli variance `T^T μbar (ρ_s Q - T^T μbar)`.
* `Papers.arxiv_2511_14308.centralizedRegUpperBound`: normal-quantile capacity upper bound
  formula.
* `Papers.arxiv_2511_14308.decentralizedRegUpperBoundPaperRHS`,
  `Papers.arxiv_2511_14308.decentralizedRegUpperBoundCorrected`,
  `Papers.arxiv_2511_14308.decentralizedRegUpperBoundAggregate`: decentralized capacity upper
  bounds (paper RHS, per-station corrected, and aggregate corrected).
* `Papers.arxiv_2511_14308.integral_id_bernoulliMeasure_zero`,
  `Papers.arxiv_2511_14308.variance_id_bernoulliMeasure_zero`,
  `Papers.arxiv_2511_14308.bernoulliMeasure_zero_Ici_real`,
  `Papers.arxiv_2511_14308.integral_id_inTransit`,
  `Papers.arxiv_2511_14308.variance_id_inTransit`: exact expectation, variance, and upper-tail
  mass of `bernoulliMeasure a 0 p` and the in-transit battery law.
* `Papers.arxiv_2511_14308.inTransit_variance_ne_paper_beijing`,
  `Papers.arxiv_2511_14308.paperInTransitVariance_neg_witness`: discrepancy witnesses for the
  missing `ρ_s` factor.
* `Papers.arxiv_2511_14308.three_fourths_lt_cdf_gaussianReal_one`,
  `Papers.arxiv_2511_14308.quantile_gaussianReal_three_fourths_lt_one`,
  `Papers.arxiv_2511_14308.result4_bernoulli_counterexample`,
  `Papers.arxiv_2511_14308.result4_bernoulli_counterexample_paperVariance`,
  `Papers.arxiv_2511_14308.result4_paperVariance_neg_counterexample`,
  `Papers.arxiv_2511_14308.result4_bernoulli_exact_iff`,
  `Papers.arxiv_2511_14308.result4_gaussian_surrogate_iff`: normal-quantile discrepancy for
  Bernoulli in-transit counts and exact characterizations under Bernoulli and Gaussian laws.
* `Papers.arxiv_2511_14308.result5_equality_counterexample`,
  `Papers.arxiv_2511_14308.result5_repaired_eq_of_stock`,
  `Papers.arxiv_2511_14308.result5_repaired_eq_of_total_stock`,
  `Papers.arxiv_2511_14308.result5_aggregate_eq_of_stock`: decentralized capacity bound
  reconciliation.

## Source correspondence

* `main.tex` lines 396–415 (Section 5.3): `agcClamp`, `requestedMileage`, `fulfilledMileage`,
  `normalizedFulfilledMileage`, `minPerformanceProportion`,
  `fulfilledMileage_const_eq_mul_normalized`, `minPerformanceProportion_eq_sInf_bid`,
  `fulfilledMileage_const_ge_iff`.
* `main.tex` lines 425–440 (`\eqref{eq:B_z_t_l}`, `\eqref{ieq:B_z_B_bar_z}`, `\eqref{eq:B_z_t}`):
  `availableRegCapacityFromStocks`, `availableRegCapacity`,
  `availableRegCapacityFromStocks_sub_eq`, `availableRegCapacity_le_iff_le_transit`.
* `main.tex` lines 441–456 (`\label{FR_capacity}`, `\eqref{ieq:reg_capacity_continuous}`):
  `correctedInTransitVariance`, `centralizedRegUpperBound`, `result4_bernoulli_exact_iff`,
  `result4_gaussian_surrogate_iff`.
* `main.tex` lines 460–465 (decentralized regulation capacity):
  `decentralizedRegUpperBoundPaperRHS`, `decentralizedRegUpperBoundCorrected`,
  `decentralizedRegUpperBoundAggregate`, `result5_repaired_eq_of_stock`,
  `result5_repaired_eq_of_total_stock`, `result5_aggregate_eq_of_stock`.

## Formalization notes

* Variance of in-transit batteries (`main.tex` lines 442, 455): for `L_z` taking values `ρ_s Q`
  with probability `p = T^T μbar_z / (ρ_s Q)` and `0` with probability `1 - p`, the variance is
  `T^T μbar_z (ρ_s Q - T^T μbar_z)`, whereas the text writes `T^T μbar_z (Q - T^T μbar_z)` without
  `ρ_s`. See `inTransit_variance_ne_paper_beijing` and `paperInTransitVariance_neg_witness`.
* Normal quantile in centralized capacity bound (`main.tex` `\label{FR_capacity}`,
  `\eqref{ieq:reg_capacity_continuous}`): substituting `E[L_z] + Φ⁻¹(1 - ε^B) √Var(L_z)` treats a
  two-point Bernoulli variable as normal; `result4_bernoulli_counterexample` violates the chance
  constraint while `result4_bernoulli_exact_iff` and `result4_gaussian_surrogate_iff` give exact
  equivalences.
* Decentralized regulation capacity equality (`main.tex` lines 460–465 vs. lines 354–360): the
  explicit equality omits the `- ρ_s` term present in the spare-battery expression `r^B`
  (`result5_equality_counterexample`, repaired by `result5_repaired_eq_of_stock`,
  `result5_aggregate_eq_of_stock`, and `result5_repaired_eq_of_total_stock`).
-/

public section

namespace Papers.arxiv_2511_14308

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped NNReal

/-! ### Part A: AGC Mileage and Minimum Performance Proportion -/

noncomputable section

/-- Symmetric power clamping `x ↦ max (-b) (min b x)` representing real-time AGC dispatch capped
by available capacity `b`. -/
def agcClamp (b x : ℝ) : ℝ :=
  max (-b) (min b x)

/-- Definitional unfolding of `agcClamp`. -/
theorem agcClamp_def (b x : ℝ) : agcClamp b x = max (-b) (min b x) := (rfl)

@[simp, grind =]
theorem agcClamp_zero_left (x : ℝ) : agcClamp 0 x = 0 := by
  simp [agcClamp_def]

/-- For `0 ≤ b`, `agcClamp b x` equals `min b (max (-b) x)`. -/
theorem agcClamp_nonneg_eq {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    agcClamp b x = min b (max (-b) x) := by
  rw [agcClamp_def, max_def, min_def]
  simp only [max_def, min_def]
  split_ifs <;> linarith

@[simp, grind =]
theorem agcClamp_of_abs_le {b x : ℝ} (hx : |x| ≤ b) : agcClamp b x = x := by
  rw [abs_le] at hx
  rw [agcClamp_def, min_eq_right hx.2, max_eq_right hx.1]

/-- For `0 ≤ b`, the clamped value satisfies `|agcClamp b x| ≤ b`. -/
theorem agcClamp_abs_le {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |agcClamp b x| ≤ b := by
  rw [agcClamp_def, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

@[simp, grind =]
theorem agcClamp_smul {c : ℝ} (hc : 0 ≤ c) (b x : ℝ) :
    agcClamp (c * b) (c * x) = c * agcClamp b x := by
  rw [agcClamp_def, agcClamp_def, mul_max_of_nonneg _ _ hc, mul_min_of_nonneg _ _ hc, mul_neg]

@[simp, grind =]
theorem agcClamp_agcClamp_of_le {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) (x : ℝ) :
    agcClamp b₁ (agcClamp b₂ x) = agcClamp b₁ x := by
  simp only [agcClamp_def, max_def, min_def]
  split_ifs <;> linarith

private lemma abs_max_sub_max_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  simp only [max_def, abs_le]
  split_ifs <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private lemma abs_min_sub_min_le (b x y : ℝ) : |min b x - min b y| ≤ |x - y| := by
  simp only [min_def, abs_le]
  split_ifs <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

/-- Symmetric clamping is `1`-Lipschitz in its second argument. -/
theorem abs_agcClamp_sub_agcClamp_le (b x y : ℝ) :
    |agcClamp b x - agcClamp b y| ≤ |x - y| := by
  rw [agcClamp_def, agcClamp_def]
  exact (abs_max_sub_max_le (-b) _ _).trans (abs_min_sub_min_le b x y)

/-- Clamping at a smaller threshold `b₁ ≤ b₂` reduces pairwise differences. -/
theorem abs_agcClamp_sub_agcClamp_le_of_le {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) (x y : ℝ) :
    |agcClamp b₁ x - agcClamp b₁ y| ≤ |agcClamp b₂ x - agcClamp b₂ y| := by
  rw [← agcClamp_agcClamp_of_le hb x, ← agcClamp_agcClamp_of_le hb y]
  exact abs_agcClamp_sub_agcClamp_le b₁ _ _

/-- Symmetric clamping is continuous in the capacity threshold `b`. -/
@[fun_prop]
theorem continuous_agcClamp (x : ℝ) : Continuous fun b ↦ agcClamp b x := by
  simp only [agcClamp_def]
  fun_prop

/-- Total requested AGC mileage over `W` intervals for capacity bid `Bbar` and AGC signal `g`. -/
def requestedMileage {W : ℕ} (Bbar : ℝ) (g : Fin (W + 1) → ℝ) : ℝ :=
  ∑ w : Fin W, |g w.succ * Bbar - g w.castSucc * Bbar|

/-- Definitional unfolding of `requestedMileage`. -/
theorem requestedMileage_def {W : ℕ} (Bbar : ℝ) (g : Fin (W + 1) → ℝ) :
    requestedMileage Bbar g = ∑ w : Fin W, |g w.succ * Bbar - g w.castSucc * Bbar| := (rfl)

@[simp, grind =]
theorem requestedMileage_zero_left {W : ℕ} (g : Fin (W + 1) → ℝ) :
    requestedMileage 0 g = 0 := by
  simp [requestedMileage_def]

@[simp]
theorem requestedMileage_nonneg {W : ℕ} (Bbar : ℝ) (g : Fin (W + 1) → ℝ) :
    0 ≤ requestedMileage Bbar g :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Requested mileage scales by `|Bbar|` from the unit-bid mileage `requestedMileage 1 g`. -/
theorem requestedMileage_eq_abs_mul {W : ℕ} (Bbar : ℝ) (g : Fin (W + 1) → ℝ) :
    requestedMileage Bbar g = |Bbar| * requestedMileage 1 g := by
  simp only [requestedMileage_def, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← sub_mul, abs_mul, mul_comm]

/-- Total fulfilled AGC mileage under piecewise-constant interval capacities `cap`. -/
def fulfilledMileage {W : ℕ} (Bbar : ℝ) (g : Fin (W + 1) → ℝ) (cap : Fin W → ℝ) : ℝ :=
  ∑ w : Fin W, |agcClamp (cap w) (g w.succ * Bbar) - agcClamp (cap w) (g w.castSucc * Bbar)|

/-- Definitional unfolding of `fulfilledMileage`. -/
theorem fulfilledMileage_def {W : ℕ} (Bbar : ℝ) (g : Fin (W + 1) → ℝ) (cap : Fin W → ℝ) :
    fulfilledMileage Bbar g cap =
      ∑ w : Fin W,
        |agcClamp (cap w) (g w.succ * Bbar) - agcClamp (cap w) (g w.castSucc * Bbar)| := (rfl)

@[simp]
theorem fulfilledMileage_nonneg {W : ℕ} (Bbar : ℝ) (g : Fin (W + 1) → ℝ) (cap : Fin W → ℝ) :
    0 ≤ fulfilledMileage Bbar g cap :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Fulfilled mileage never exceeds requested mileage. -/
theorem fulfilledMileage_le_requestedMileage {W : ℕ} (Bbar : ℝ) (g : Fin (W + 1) → ℝ)
    (cap : Fin W → ℝ) :
    fulfilledMileage Bbar g cap ≤ requestedMileage Bbar g := by
  rw [fulfilledMileage_def, requestedMileage_def]
  exact Finset.sum_le_sum fun w _ ↦ abs_agcClamp_sub_agcClamp_le (cap w) _ _

/-- Fulfilled mileage is monotone in the interval capacities `cap`. -/
theorem fulfilledMileage_mono {W : ℕ} (Bbar : ℝ) (g : Fin (W + 1) → ℝ)
    {cap₁ cap₂ : Fin W → ℝ} (hcap : ∀ w, cap₁ w ≤ cap₂ w) :
    fulfilledMileage Bbar g cap₁ ≤ fulfilledMileage Bbar g cap₂ := by
  rw [fulfilledMileage_def, fulfilledMileage_def]
  exact Finset.sum_le_sum fun w _ ↦ abs_agcClamp_sub_agcClamp_le_of_le (hcap w) _ _

/-- Normalized fulfilled mileage for unit capacity bid under capacity proportion `η`. -/
def normalizedFulfilledMileage {W : ℕ} (g : Fin (W + 1) → ℝ) (η : ℝ) : ℝ :=
  ∑ w : Fin W, |agcClamp η (g w.succ) - agcClamp η (g w.castSucc)|

/-- Definitional unfolding of `normalizedFulfilledMileage`. -/
theorem normalizedFulfilledMileage_def {W : ℕ} (g : Fin (W + 1) → ℝ) (η : ℝ) :
    normalizedFulfilledMileage g η =
      ∑ w : Fin W, |agcClamp η (g w.succ) - agcClamp η (g w.castSucc)| := (rfl)

@[simp, grind =]
theorem normalizedFulfilledMileage_zero {W : ℕ} (g : Fin (W + 1) → ℝ) :
    normalizedFulfilledMileage g 0 = 0 := by
  simp [normalizedFulfilledMileage_def]

@[simp]
theorem normalizedFulfilledMileage_nonneg {W : ℕ} (g : Fin (W + 1) → ℝ) (η : ℝ) :
    0 ≤ normalizedFulfilledMileage g η :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- For `0 ≤ Bbar`, constant proportional capacity `η * Bbar` scales `normalizedFulfilledMileage`
by `Bbar`, establishing bid-independence of the normalized performance constraint. -/
theorem fulfilledMileage_const_eq_mul_normalized {W : ℕ} {Bbar : ℝ} (hBbar : 0 ≤ Bbar)
    (g : Fin (W + 1) → ℝ) (η : ℝ) :
    fulfilledMileage Bbar g (fun _ ↦ η * Bbar) = Bbar * normalizedFulfilledMileage g η := by
  simp only [fulfilledMileage_def, normalizedFulfilledMileage_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [mul_comm η Bbar, mul_comm (g w.succ) Bbar, mul_comm (g w.castSucc) Bbar,
    agcClamp_smul hBbar, agcClamp_smul hBbar, ← mul_sub, abs_mul, abs_of_nonneg hBbar]

/-- Normalized fulfilled mileage is continuous in the capacity proportion `η`. -/
theorem continuous_normalizedFulfilledMileage {W : ℕ} (g : Fin (W + 1) → ℝ) :
    Continuous (normalizedFulfilledMileage g) := by
  have heq : normalizedFulfilledMileage g =
      fun η ↦ ∑ w : Fin W, |agcClamp η (g w.succ) - agcClamp η (g w.castSucc)| :=
    funext (normalizedFulfilledMileage_def g)
  rw [heq]
  fun_prop

/-- Normalized fulfilled mileage is monotone on `[0, ∞)`. -/
theorem monotoneOn_normalizedFulfilledMileage {W : ℕ} (g : Fin (W + 1) → ℝ) :
    MonotoneOn (normalizedFulfilledMileage g) (Ici (0 : ℝ)) := by
  intro η₁ _ η₂ _ hη
  simp only [normalizedFulfilledMileage_def]
  exact Finset.sum_le_sum fun w _ ↦
    abs_agcClamp_sub_agcClamp_le_of_le hη (g w.succ) (g w.castSucc)

/-- When the AGC signal takes values in `[-1, 1]`, unit capacity proportion `η = 1` fulfills the
entire requested unit-bid mileage. -/
theorem normalizedFulfilledMileage_one_eq {W : ℕ} {g : Fin (W + 1) → ℝ}
    (hg : ∀ i, g i ∈ Icc (-1) 1) :
    normalizedFulfilledMileage g 1 = requestedMileage 1 g := by
  simp only [normalizedFulfilledMileage_def, requestedMileage_def, mul_one]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [agcClamp_of_abs_le (abs_le.mpr (hg w.succ)),
    agcClamp_of_abs_le (abs_le.mpr (hg w.castSucc))]

/-- Minimum capacity proportion `η_z` required to achieve mileage performance threshold `θ`. -/
def minPerformanceProportion {W : ℕ} (θ : ℝ) (g : Fin (W + 1) → ℝ) : ℝ :=
  sInf { η : ℝ | 0 ≤ η ∧ normalizedFulfilledMileage g η ≥ θ * requestedMileage 1 g }

/-- Definitional unfolding of `minPerformanceProportion`. -/
theorem minPerformanceProportion_def {W : ℕ} (θ : ℝ) (g : Fin (W + 1) → ℝ) :
    minPerformanceProportion θ g =
      sInf { η : ℝ | 0 ≤ η ∧ normalizedFulfilledMileage g η ≥ θ * requestedMileage 1 g } := (rfl)

@[simp]
theorem minPerformanceProportion_nonneg {W : ℕ} (θ : ℝ) (g : Fin (W + 1) → ℝ) :
    0 ≤ minPerformanceProportion θ g := by
  rw [minPerformanceProportion_def]
  set S : Set ℝ := { η : ℝ | 0 ≤ η ∧ normalizedFulfilledMileage g η ≥ θ * requestedMileage 1 g }
  by_cases hS : S.Nonempty
  · exact le_csInf hS fun _ hη ↦ hη.1
  · rw [not_nonempty_iff_eq_empty.mp hS, Real.sInf_empty]

private lemma feasibleProportionSet_closed {W : ℕ} (θ : ℝ) (g : Fin (W + 1) → ℝ) :
    IsClosed { η : ℝ | 0 ≤ η ∧ normalizedFulfilledMileage g η ≥ θ * requestedMileage 1 g } :=
  isClosed_Ici.inter (isClosed_Ici.preimage (continuous_normalizedFulfilledMileage g))

private lemma one_mem_feasibleProportionSet {W : ℕ} {θ : ℝ} (hθ : θ ≤ 1)
    {g : Fin (W + 1) → ℝ} (hg : ∀ i, g i ∈ Icc (-1) 1) :
    (1 : ℝ) ∈ { η : ℝ | 0 ≤ η ∧ normalizedFulfilledMileage g η ≥ θ * requestedMileage 1 g } := by
  refine ⟨zero_le_one, ?_⟩
  rw [normalizedFulfilledMileage_one_eq hg]
  calc
    θ * requestedMileage 1 g ≤ 1 * requestedMileage 1 g :=
      mul_le_mul_of_nonneg_right hθ (requestedMileage_nonneg 1 g)
    _ = requestedMileage 1 g := one_mul _

/-- For `θ ∈ [0, 1]` and `g` bounded in `[-1, 1]`, `minPerformanceProportion θ g` lies in
`[0, 1]`. -/
theorem minPerformanceProportion_mem_Icc {W : ℕ} {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    {g : Fin (W + 1) → ℝ} (hg : ∀ i, g i ∈ Icc (-1) 1) :
    minPerformanceProportion θ g ∈ Icc 0 1 := by
  refine ⟨minPerformanceProportion_nonneg θ g, ?_⟩
  rw [minPerformanceProportion_def]
  exact csInf_le ⟨0, fun _ hη ↦ hη.1⟩ (one_mem_feasibleProportionSet hθ.2 hg)

/-- The infimal capacity proportion `minPerformanceProportion θ g` attains the normalized
performance requirement when `θ ∈ [0, 1]` and `g` takes values in `[-1, 1]`. -/
theorem normalizedFulfilledMileage_minPerformanceProportion_ge {W : ℕ} {θ : ℝ}
    (hθ : θ ∈ Icc 0 1) {g : Fin (W + 1) → ℝ} (hg : ∀ i, g i ∈ Icc (-1) 1) :
    θ * requestedMileage 1 g ≤ normalizedFulfilledMileage g (minPerformanceProportion θ g) := by
  rw [minPerformanceProportion_def]
  have hmem := (feasibleProportionSet_closed θ g).csInf_mem
    ⟨1, one_mem_feasibleProportionSet hθ.2 hg⟩ ⟨0, fun _ hη ↦ hη.1⟩
  exact hmem.2

/-- Sublevel characterization of `minPerformanceProportion`: for `0 ≤ c`, `θ ∈ [0, 1]`, and
`g` bounded in `[-1, 1]`, `minPerformanceProportion θ g ≤ c` iff `θ * requestedMileage 1 g ≤
normalizedFulfilledMileage g c`. -/
theorem minPerformanceProportion_le_iff {W : ℕ} {θ c : ℝ} (hc : 0 ≤ c) (hθ : θ ∈ Icc 0 1)
    {g : Fin (W + 1) → ℝ} (hg : ∀ i, g i ∈ Icc (-1) 1) :
    minPerformanceProportion θ g ≤ c ↔
      θ * requestedMileage 1 g ≤ normalizedFulfilledMileage g c := by
  constructor
  · intro hle
    exact (normalizedFulfilledMileage_minPerformanceProportion_ge hθ hg).trans
      (monotoneOn_normalizedFulfilledMileage g (minPerformanceProportion_nonneg θ g) hc hle)
  · intro hge
    rw [minPerformanceProportion_def]
    exact csInf_le ⟨0, fun _ hη ↦ hη.1⟩ ⟨hc, hge⟩

/-- Uniform floor sufficiency: if every interval capacity is at least
`minPerformanceProportion θ g * Bbar`, then fulfilled mileage meets the `θ`-fraction of
requested mileage. -/
theorem fulfilledMileage_ge_of_forall_ge {W : ℕ} {Bbar θ : ℝ} (hBbar : 0 ≤ Bbar)
    (hθ : θ ∈ Icc 0 1) {g : Fin (W + 1) → ℝ} (hg : ∀ i, g i ∈ Icc (-1) 1)
    {cap : Fin W → ℝ} (hcap : ∀ w, minPerformanceProportion θ g * Bbar ≤ cap w) :
    θ * requestedMileage Bbar g ≤ fulfilledMileage Bbar g cap := by
  calc
    θ * requestedMileage Bbar g
      = Bbar * (θ * requestedMileage 1 g) := by
          rw [requestedMileage_eq_abs_mul, abs_of_nonneg hBbar]
          ring
    _ ≤ Bbar * normalizedFulfilledMileage g (minPerformanceProportion θ g) :=
          mul_le_mul_of_nonneg_left
            (normalizedFulfilledMileage_minPerformanceProportion_ge hθ hg) hBbar
    _ = fulfilledMileage Bbar g (fun _ ↦ minPerformanceProportion θ g * Bbar) :=
          (fulfilledMileage_const_eq_mul_normalized hBbar g _).symm
    _ ≤ fulfilledMileage Bbar g cap :=
          fulfilledMileage_mono Bbar g hcap

/-- For a constant capacity `B ≥ 0` and positive bid `Bbar > 0`, meeting the performance index
`θ` is equivalent to `minPerformanceProportion θ g * Bbar ≤ B`. -/
theorem fulfilledMileage_const_ge_iff {W : ℕ} {Bbar B θ : ℝ} (hBbar : 0 < Bbar)
    (hB : 0 ≤ B) (hθ : θ ∈ Icc 0 1) {g : Fin (W + 1) → ℝ} (hg : ∀ i, g i ∈ Icc (-1) 1) :
    minPerformanceProportion θ g * Bbar ≤ B ↔
      θ * requestedMileage Bbar g ≤ fulfilledMileage Bbar g (fun _ ↦ B) := by
  set η : ℝ := B / Bbar
  have hη : 0 ≤ η := div_nonneg hB hBbar.le
  have hB_eq : B = η * Bbar := (div_mul_cancel₀ B hBbar.ne').symm
  constructor
  · intro hle
    exact fulfilledMileage_ge_of_forall_ge hBbar.le hθ hg fun _ ↦ hle
  · intro hful
    rw [hB_eq, fulfilledMileage_const_eq_mul_normalized hBbar.le,
      requestedMileage_eq_abs_mul, abs_of_nonneg hBbar.le,
      show θ * (Bbar * requestedMileage 1 g) = Bbar * (θ * requestedMileage 1 g) by ring,
      mul_le_mul_iff_right₀ hBbar] at hful
    have hleη : minPerformanceProportion θ g ≤ η :=
      csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨hη, hful⟩
    have hmul := mul_le_mul_of_nonneg_right hleη hBbar.le
    rwa [← hB_eq] at hmul

/-- Bid-independence of the infimal performance proportion (`main.tex` lines 411–412): for any
positive capacity bid `0 < Bbar`, the infimal proportion `η ≥ 0` achieving fulfilled mileage
`≥ θ * requestedMileage Bbar g` equals `minPerformanceProportion θ g`. -/
theorem minPerformanceProportion_eq_sInf_bid {W : ℕ} {Bbar : ℝ} (hBbar : 0 < Bbar)
    (θ : ℝ) (g : Fin (W + 1) → ℝ) :
    sInf { η : ℝ | 0 ≤ η ∧
        fulfilledMileage Bbar g (fun _ ↦ η * Bbar) ≥ θ * requestedMileage Bbar g } =
      minPerformanceProportion θ g := by
  rw [minPerformanceProportion_def]
  congr 1
  ext η
  rw [mem_ofPred_eq, mem_ofPred_eq, ge_iff_le, ge_iff_le,
    fulfilledMileage_const_eq_mul_normalized hBbar.le,
    requestedMileage_eq_abs_mul, abs_of_nonneg hBbar.le,
    show θ * (Bbar * requestedMileage 1 g) = Bbar * (θ * requestedMileage 1 g) by ring,
    mul_le_mul_iff_right₀ hBbar]

private lemma agc_example_mileage_eval (η : ℝ) (hη : 0 ≤ η) :
    normalizedFulfilledMileage (W := 2) ![0, 1, -1 / 2] η =
      min η 1 + |min η (1 / 2) + min η 1| := by
  rw [normalizedFulfilledMileage_def, Fin.sum_univ_two]
  have hv0 : (![0, 1, -1 / 2] : Fin 3 → ℝ) (0 : Fin 2).castSucc = 0 := rfl
  have hv1 : (![0, 1, -1 / 2] : Fin 3 → ℝ) (0 : Fin 2).succ = 1 := rfl
  have hv1' : (![0, 1, -1 / 2] : Fin 3 → ℝ) (1 : Fin 2).castSucc = 1 := rfl
  have hv2 : (![0, 1, -1 / 2] : Fin 3 → ℝ) (1 : Fin 2).succ = -1 / 2 := rfl
  rw [hv0, hv1, hv1', hv2]
  have h0 : agcClamp η 0 = 0 := by
    rw [agcClamp_def, min_eq_right hη, max_eq_right (neg_nonpos.mpr hη)]
  have h1 : agcClamp η 1 = min η 1 := by
    rw [agcClamp_def]
    exact max_eq_right (le_min (by linarith) (by linarith))
  have h2 : agcClamp η (-1 / 2) = -min η (1 / 2) := by
    rw [agcClamp_def]
    rcases le_total η (1 / 2) with h | h
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left h]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right h]
      norm_num
  rw [h0, h1, h2, sub_zero, abs_of_nonneg (le_min hη zero_le_one),
    show (-min η (1 / 2) - min η 1) = -(min η (1 / 2) + min η 1) by ring, abs_neg]

/-- Concrete two-interval AGC signal `g = ![0, 1, -1/2]` has unit-bid requested mileage `5 / 2`. -/
theorem example_agc_requestedMileage :
    requestedMileage (W := 2) 1 ![0, 1, -1 / 2] = 5 / 2 := by
  rw [requestedMileage_def, Fin.sum_univ_two]
  have hv0 : (![0, 1, -1 / 2] : Fin 3 → ℝ) (0 : Fin 2).castSucc = 0 := rfl
  have hv1 : (![0, 1, -1 / 2] : Fin 3 → ℝ) (0 : Fin 2).succ = 1 := rfl
  have hv1' : (![0, 1, -1 / 2] : Fin 3 → ℝ) (1 : Fin 2).castSucc = 1 := rfl
  have hv2 : (![0, 1, -1 / 2] : Fin 3 → ℝ) (1 : Fin 2).succ = -1 / 2 := rfl
  rw [hv0, hv1, hv1', hv2]
  norm_num

/-- For `W = 2`, `g = ![0, 1, -1/2]`, and performance threshold `θ = 4 / 5`, the minimum capacity
proportion equals `3 / 4`. -/
theorem example_agc_minPerformanceProportion :
    minPerformanceProportion (W := 2) (4 / 5) ![0, 1, -1 / 2] = 3 / 4 := by
  rw [minPerformanceProportion_def, example_agc_requestedMileage]
  have hset :
      { η : ℝ | 0 ≤ η ∧
          normalizedFulfilledMileage (W := 2) ![0, 1, -1 / 2] η ≥ 4 / 5 * (5 / 2) } =
        Ici (3 / 4) := by
    ext η
    simp only [mem_ofPred_eq, mem_Ici, ge_iff_le]
    constructor
    · rintro ⟨hη, hge⟩
      rw [agc_example_mileage_eval η hη] at hge
      rcases le_total η (1 / 2) with h₁ | h₁
      · rw [min_eq_left (h₁.trans (by norm_num)), min_eq_left h₁] at hge
        have habs : |η + η| = η + η := abs_of_nonneg (add_nonneg hη hη)
        linarith
      · rcases le_total η 1 with h₂ | h₂
        · rw [min_eq_left h₂, min_eq_right h₁] at hge
          have habs : |1 / 2 + η| = 1 / 2 + η := abs_of_nonneg (by linarith)
          linarith
        · linarith
    · intro hη
      have hη0 : 0 ≤ η := le_trans (by norm_num) hη
      refine ⟨hη0, ?_⟩
      rw [agc_example_mileage_eval η hη0]
      have hmin1 : 1 / 2 ≤ min η (1 / 2) := le_min (le_trans (by norm_num) hη) le_rfl
      rcases le_total η 1 with h₂ | h₂
      · have hmin2 : min η 1 = η := min_eq_left h₂
        have hpos : 0 ≤ min η (1 / 2) + η := by linarith
        rw [hmin2, abs_of_nonneg hpos]
        linarith
      · rw [min_eq_right h₂, min_eq_right (le_trans (by norm_num) h₂)]
        norm_num
  rw [hset, csInf_Ici]

/-- Non-vacuity check on the concrete AGC example: at `Bbar = 100`, constant capacity `B = 75`
exactly satisfies the `θ = 4 / 5` mileage requirement. -/
theorem example_agc_fulfilled_iff (B : ℝ) (hB : 0 ≤ B) :
    75 ≤ B ↔
      4 / 5 * requestedMileage (W := 2) 100 ![0, 1, -1 / 2] ≤
        fulfilledMileage (W := 2) 100 ![0, 1, -1 / 2] (fun _ ↦ B) := by
  have hg : ∀ i : Fin 3, (![0, 1, -1 / 2] : Fin 3 → ℝ) i ∈ Icc (-1) 1 := by
    intro i
    fin_cases i <;> norm_num
  have hiff := fulfilledMileage_const_ge_iff (W := 2) (Bbar := 100) (B := B) (θ := 4 / 5)
    (by norm_num) hB (by norm_num) hg
  rw [example_agc_minPerformanceProportion] at hiff
  simpa [show (3 / 4 : ℝ) * 100 = 75 by norm_num] using hiff

end

/-! ### Part B: Regulation Capacity, Bernoulli Variance, and Results 4–5 -/

noncomputable section

/-- Available frequency regulation capacity `λ^C G + λ^S S` from charging- and swapping-station
battery inventories `G` and `S`. -/
def availableRegCapacityFromStocks (lamC lamS G S : ℝ) : ℝ :=
  lamC * G + lamS * S

/-- Definitional unfolding of `availableRegCapacityFromStocks`. -/
theorem availableRegCapacityFromStocks_def (lamC lamS G S : ℝ) :
    availableRegCapacityFromStocks lamC lamS G S = lamC * G + lamS * S := (rfl)

/-- Available regulation capacity expressed in terms of design parameters `(R, r, ρ_s, Q)` and
in-transit battery count `L`. -/
def availableRegCapacity (lamC lamS R r ρ_s Q L : ℝ) : ℝ :=
  lamC * R + lamS * (r + ρ_s * Q) - (lamC + lamS) * L

/-- Definitional unfolding of `availableRegCapacity`. -/
theorem availableRegCapacity_def (lamC lamS R r ρ_s Q L : ℝ) :
    availableRegCapacity lamC lamS R r ρ_s Q L =
      lamC * R + lamS * (r + ρ_s * Q) - (lamC + lamS) * L := (rfl)

@[simp]
theorem availableRegCapacity_zero_transit (lamC lamS R r ρ_s Q : ℝ) :
    availableRegCapacity lamC lamS R r ρ_s Q 0 = lamC * R + lamS * (r + ρ_s * Q) := by
  simp [availableRegCapacity_def]

@[simp]
theorem availableRegCapacity_full_transit (lamC lamS R r ρ_s Q : ℝ) :
    availableRegCapacity lamC lamS R r ρ_s Q (ρ_s * Q) = lamC * (R - ρ_s * Q) + lamS * r := by
  rw [availableRegCapacity_def]
  ring

/-- Quadratic expression `T^T μbar_z (Q - T^T μbar_z)` omitting the swapping-station density
factor `ρ_s`. -/
def paperInTransitVariance (TT μbar_z Q : ℝ) : ℝ :=
  TT * μbar_z * (Q - TT * μbar_z)

/-- Definitional unfolding of `paperInTransitVariance`. -/
theorem paperInTransitVariance_def (TT μbar_z Q : ℝ) :
    paperInTransitVariance TT μbar_z Q = TT * μbar_z * (Q - TT * μbar_z) := (rfl)

/-- Corrected in-transit Bernoulli variance `T^T μbar_z (ρ_s Q - T^T μbar_z)` for the two-point
law supported on `{0, ρ_s Q}` with mean `T^T μbar_z`. -/
def correctedInTransitVariance (TT μbar_z ρ_s Q : ℝ) : ℝ :=
  TT * μbar_z * (ρ_s * Q - TT * μbar_z)

/-- Definitional unfolding of `correctedInTransitVariance`. -/
theorem correctedInTransitVariance_def (TT μbar_z ρ_s Q : ℝ) :
    correctedInTransitVariance TT μbar_z ρ_s Q = TT * μbar_z * (ρ_s * Q - TT * μbar_z) := (rfl)

/-- Nonnegativity of `correctedInTransitVariance` when `0 ≤ T^T μbar_z ≤ ρ_s Q`. -/
theorem correctedInTransitVariance_nonneg {TT μbar_z ρ_s Q : ℝ}
    (h0 : 0 ≤ TT * μbar_z) (h1 : TT * μbar_z ≤ ρ_s * Q) :
    0 ≤ correctedInTransitVariance TT μbar_z ρ_s Q :=
  mul_nonneg h0 (sub_nonneg.mpr h1)

/-- Normal-quantile upper bound on centralized regulation capacity `Bbar_z`. -/
def centralizedRegUpperBound (lamC lamS R r ρ_s Q EL varL η_z εB : ℝ) : ℝ :=
  (lamC * R + lamS * (r + ρ_s * Q) -
    (lamC + lamS) * (EL + (gaussianReal 0 1).quantile (1 - εB) * √varL)) / η_z

/-- Definitional unfolding of `centralizedRegUpperBound`. -/
theorem centralizedRegUpperBound_def (lamC lamS R r ρ_s Q EL varL η_z εB : ℝ) :
    centralizedRegUpperBound lamC lamS R r ρ_s Q EL varL η_z εB =
      (lamC * R + lamS * (r + ρ_s * Q) -
        (lamC + lamS) * (EL + (gaussianReal 0 1).quantile (1 - εB) * √varL)) / η_z := (rfl)

/-- Decentralized regulation capacity upper bound without the `- ρ_s` spare-inventory offset. -/
def decentralizedRegUpperBoundPaperRHS (lamS TC μbar ρ_s σbar η_z εBS : ℝ) : ℝ :=
  lamS * (TC * μbar + (gaussianReal 0 1).quantile (1 - εBS) * √(TC * ρ_s) * σbar) / η_z

/-- Definitional unfolding of `decentralizedRegUpperBoundPaperRHS`. -/
theorem decentralizedRegUpperBoundPaperRHS_def (lamS TC μbar ρ_s σbar η_z εBS : ℝ) :
    decentralizedRegUpperBoundPaperRHS lamS TC μbar ρ_s σbar η_z εBS =
      lamS * (TC * μbar + (gaussianReal 0 1).quantile (1 - εBS) * √(TC * ρ_s) * σbar) /
        η_z := (rfl)

/-- Decentralized regulation capacity upper bound incorporating the `- ρ_s` spare-inventory
offset. -/
def decentralizedRegUpperBoundCorrected (lamS TC μbar ρ_s σbar η_z εBS : ℝ) : ℝ :=
  lamS * (TC * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εBS) * √(TC * ρ_s) * σbar) / η_z

/-- Definitional unfolding of `decentralizedRegUpperBoundCorrected`. -/
theorem decentralizedRegUpperBoundCorrected_def (lamS TC μbar ρ_s σbar η_z εBS : ℝ) :
    decentralizedRegUpperBoundCorrected lamS TC μbar ρ_s σbar η_z εBS =
      lamS * (TC * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εBS) * √(TC * ρ_s) * σbar) /
        η_z := (rfl)

/-- Decentralized regulation capacity upper bound consistent with the aggregate normal spare
inventory `TC * μbar - ρ_s + Φ⁻¹(1 - εBS) √TC σbar`. -/
def decentralizedRegUpperBoundAggregate (lamS TC μbar ρ_s σbar η_z εBS : ℝ) : ℝ :=
  lamS * (TC * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εBS) * √TC * σbar) / η_z

/-- Definitional unfolding of `decentralizedRegUpperBoundAggregate`. -/
theorem decentralizedRegUpperBoundAggregate_def (lamS TC μbar ρ_s σbar η_z εBS : ℝ) :
    decentralizedRegUpperBoundAggregate lamS TC μbar ρ_s σbar η_z εBS =
      lamS * (TC * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εBS) * √TC * σbar) / η_z :=
  (rfl)

/-- Substituting `G_z = R - L_z` and `S_z = r + ρ_s Q - L_z` yields `availableRegCapacity`. -/
theorem availableRegCapacityFromStocks_sub_eq (lamC lamS R r ρ_s Q L : ℝ) :
    availableRegCapacityFromStocks lamC lamS (R - L) (r + ρ_s * Q - L) =
      availableRegCapacity lamC lamS R r ρ_s Q L := by
  rw [availableRegCapacityFromStocks_def, availableRegCapacity_def]
  ring

/-- When `0 < lamC + lamS`, capacity shortage `B_z ≤ req` is equivalent to `L_z` exceeding the
corresponding threshold. -/
theorem availableRegCapacity_le_iff_le_transit {lamC lamS R r ρ_s Q L req : ℝ}
    (hlam : 0 < lamC + lamS) :
    availableRegCapacity lamC lamS R r ρ_s Q L ≤ req ↔
      (lamC * R + lamS * (r + ρ_s * Q) - req) / (lamC + lamS) ≤ L := by
  rw [availableRegCapacity_def, div_le_iff₀ hlam, mul_comm L (lamC + lamS)]
  constructor <;> intro h <;> linarith

/-- Expectation of the identity on `bernoulliMeasure a 0 p` is `p * a`. -/
theorem integral_id_bernoulliMeasure_zero (a : ℝ) (p : unitInterval) :
    ∫ x, x ∂bernoulliMeasure a 0 p = (p : ℝ) * a := by
  change ∫ x, (id : ℝ → ℝ) x ∂bernoulliMeasure a 0 p = (p : ℝ) * a
  rw [integral_bernoulliMeasure a 0 p id]
  simp

/-- Variance of the identity on `bernoulliMeasure a 0 p` is `p * (1 - p) * a ^ 2`. -/
theorem variance_id_bernoulliMeasure_zero (a : ℝ) (p : unitInterval) :
    Var[id; bernoulliMeasure a 0 p] = (p : ℝ) * (1 - (p : ℝ)) * a ^ 2 := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  change ∫ ω, (ω - ∫ x, x ∂Ber(a, 0, p)) ^ 2 ∂Ber(a, 0, p) = (p : ℝ) * (1 - (p : ℝ)) * a ^ 2
  rw [integral_id_bernoulliMeasure_zero,
    integral_bernoulliMeasure a 0 p (fun x : ℝ ↦ (x - (p : ℝ) * a) ^ 2)]
  simp only [smul_eq_mul]
  ring

/-- For `0 < a`, the upper-tail probability `(bernoulliMeasure a 0 p).real (Ici c)` equals `1` for
`c ≤ 0`, `p` for `0 < c ≤ a`, and `0` for `a < c`. -/
theorem bernoulliMeasure_zero_Ici_real {a : ℝ} (ha : 0 < a) (p : unitInterval) (c : ℝ) :
    (bernoulliMeasure a 0 p).real (Ici c) =
      if c ≤ 0 then 1 else if c ≤ a then (p : ℝ) else 0 := by
  by_cases hc0 : c ≤ 0
  · have hmem0 : (0 : ℝ) ∈ Ici c := hc0
    have hmema : a ∈ Ici c := hc0.trans ha.le
    rw [ite_eq_left hc0, bernoulliMeasure_real_apply_of_mem_of_mem p measurableSet_Ici hmema hmem0]
  · have h0lt : 0 < c := lt_of_not_ge hc0
    have hnotmem0 : (0 : ℝ) ∉ Ici c := not_le.mpr h0lt
    rw [ite_eq_right hc0]
    by_cases hca : c ≤ a
    · have hmema : a ∈ Ici c := hca
      rw [ite_eq_left hca,
        bernoulliMeasure_real_apply_of_mem_of_notMem p measurableSet_Ici hmema hnotmem0]
    · have hnotmema : a ∉ Ici c := hca
      rw [ite_eq_right hca,
        bernoulliMeasure_real_apply_of_notMem_of_notMem p measurableSet_Ici hnotmema hnotmem0]

/-- Expectation of the in-transit Bernoulli law with `p = T^T μbar_z / (ρ_s Q)` equals
`T^T μbar_z`. -/
theorem integral_id_inTransit {TT μbar_z ρ_s Q : ℝ} (ha : ρ_s * Q ≠ 0)
    (hp : unitInterval) (hpeq : (hp : ℝ) = TT * μbar_z / (ρ_s * Q)) :
    ∫ x, x ∂bernoulliMeasure (ρ_s * Q) 0 hp = TT * μbar_z := by
  rw [integral_id_bernoulliMeasure_zero, hpeq, div_mul_cancel₀ _ ha]

/-- Variance of the in-transit Bernoulli law equals `correctedInTransitVariance`. -/
theorem variance_id_inTransit {TT μbar_z ρ_s Q : ℝ} (ha : ρ_s * Q ≠ 0)
    (hp : unitInterval) (hpeq : (hp : ℝ) = TT * μbar_z / (ρ_s * Q)) :
    Var[id; bernoulliMeasure (ρ_s * Q) 0 hp] = correctedInTransitVariance TT μbar_z ρ_s Q := by
  rw [variance_id_bernoulliMeasure_zero, hpeq, correctedInTransitVariance_def, sq]
  calc
    TT * μbar_z / (ρ_s * Q) * (1 - TT * μbar_z / (ρ_s * Q)) * (ρ_s * Q * (ρ_s * Q))
      = (TT * μbar_z / (ρ_s * Q) * (ρ_s * Q)) *
          ((1 - TT * μbar_z / (ρ_s * Q)) * (ρ_s * Q)) := by ring
    _ = TT * μbar_z * (ρ_s * Q - TT * μbar_z) := by
          rw [div_mul_cancel₀ _ ha, sub_mul, one_mul, div_mul_cancel₀ _ ha]

/-- Witness showing that for `ρ_s = 1 / 25`, `Q = 30`, and `T^T μbar_z = 3 / 5` (`p = 1 / 2`), the
Bernoulli variance `Var[id; Ber(ρ_s * Q, 0, p)]` equals `9 / 25` whereas
`paperInTransitVariance 1 (3 / 5) Q` equals `441 / 25`. -/
theorem inTransit_variance_ne_paper_beijing :
    let ρ_s : ℝ := 1 / 25
    let Q : ℝ := 30
    let p : unitInterval := ⟨(1 * (3 / 5)) / (ρ_s * Q), by norm_num, by norm_num⟩
    Var[id; bernoulliMeasure (ρ_s * Q) 0 p] = 9 / 25 ∧
      paperInTransitVariance 1 (3 / 5) Q = 441 / 25 ∧
      Var[id; bernoulliMeasure (ρ_s * Q) 0 p] ≠ paperInTransitVariance 1 (3 / 5) Q := by
  intro ρ_s Q p
  have hvar := variance_id_inTransit (TT := 1) (μbar_z := 3 / 5) (ρ_s := ρ_s) (Q := Q)
    (by norm_num [ρ_s, Q]) p rfl
  rw [hvar, correctedInTransitVariance_def, paperInTransitVariance_def]
  norm_num [ρ_s, Q]

/-- Sign-failure witness: at `ρ_s = 2`, `Q = 10`, and `T^T μbar_z = 15` (`p = 3 / 4 ∈ (0, 1)`),
`paperInTransitVariance 1 15 Q` is strictly negative while the Bernoulli variance is strictly
positive. -/
theorem paperInTransitVariance_neg_witness :
    let ρ_s : ℝ := 2
    let Q : ℝ := 10
    let p : unitInterval := ⟨(1 * 15) / (ρ_s * Q), by norm_num, by norm_num⟩
    paperInTransitVariance 1 15 Q < 0 ∧ 0 < Var[id; bernoulliMeasure (ρ_s * Q) 0 p] := by
  intro ρ_s Q p
  have hvar := variance_id_inTransit (TT := 1) (μbar_z := 15) (ρ_s := ρ_s) (Q := Q)
    (by norm_num [ρ_s, Q]) p rfl
  rw [hvar, correctedInTransitVariance_def, paperInTransitVariance_def]
  norm_num [ρ_s, Q]

/-- Lower bound `3 / 4 < Φ(1)` for the standard Gaussian cumulative distribution function, proved
via `1 - x ^ 2 / 2 ≤ exp (-(x ^ 2 / 2))` on `[0, 1]`. -/
theorem three_fourths_lt_cdf_gaussianReal_one :
    (3 / 4 : ℝ) < cdf (gaussianReal 0 1) 1 := by
  have hdiff : cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) 0 =
      ∫ x in (0 : ℝ)..1, gaussianPDFReal 0 1 x := by
    rw [intervalIntegral_gaussianPDFReal 0 (v := 1) 0 1,
      cdf_gaussianReal_zero_one, cdf_gaussianReal_zero_one]
    simp only [sub_zero, zero_div, TauCeti.Real.erf_zero, NNReal.coe_one, mul_one]
    ring
  have hlin : (∫ x in (0 : ℝ)..1, (1 - x ^ 2 / 2)) = 5 / 6 := by
    have h1 : (∫ x in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
    have h2 : (∫ x in (0 : ℝ)..1, x ^ 2 / 2) = 1 / 6 := by
      rw [intervalIntegral.integral_div, integral_pow]
      norm_num
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), h1, h2]
    norm_num
  have hint_le : (√(2 * π))⁻¹ * (5 / 6) ≤ ∫ x in (0 : ℝ)..1, gaussianPDFReal 0 1 x := by
    simp_rw [gaussianPDFReal_zero_one]
    rw [← hlin, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [Real.add_one_le_exp (-(x ^ 2 / 2))]
  have hpi : 2 * π < 100 / 9 := by linarith [Real.pi_lt_d2]
  have hsqrt : √(2 * π) < 10 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hinv : (1 / 4 : ℝ) < (√(2 * π))⁻¹ * (5 / 6) := by
    have hsqrt_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
    rw [← div_eq_inv_mul, lt_div_iff₀ hsqrt_pos]
    linarith
  have hc0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := cdf_gaussianReal_self 0 one_ne_zero
  linarith

/-- The `3 / 4`-quantile of the standard Gaussian distribution satisfies `Φ⁻¹(3 / 4) < 1`. -/
theorem quantile_gaussianReal_three_fourths_lt_one :
    (gaussianReal 0 1).quantile (3 / 4) < 1 := by
  have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hlt : cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (3 / 4)) <
      cdf (gaussianReal 0 1) 1 := by
    rw [Measure.cdf_quantile _ (Measure.continuous_cdf_of_noAtoms _) (by norm_num) (by norm_num)]
    exact three_fourths_lt_cdf_gaussianReal_one
  exact (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp hlt

/-- Counterexample showing that the normal-quantile capacity bound can fail the Bernoulli chance
constraint: for `ρ_s = 1 / 25`, `Q = 25`, `T^T = 1`, `μbar_z = 1 / 2`, `lamC = 41`, `lamS = 7`,
`R = 1`, `r = 1`, `η_z = 1`, and `εB = 1 / 4`, choosing `Bbar_z` equal to
`centralizedRegUpperBound` with the exact Bernoulli mean and variance yields shortage probability
`1 / 2 > εB`. -/
theorem result4_bernoulli_counterexample :
    let lamC : ℝ := 41
    let lamS : ℝ := 7
    let R : ℝ := 1
    let r : ℝ := 1
    let ρ_s : ℝ := 1 / 25
    let Q : ℝ := 25
    let TT : ℝ := 1
    let μbar_z : ℝ := 1 / 2
    let η_z : ℝ := 1
    let εB : ℝ := 1 / 4
    let p : unitInterval := ⟨(TT * μbar_z) / (ρ_s * Q), by norm_num, by norm_num⟩
    let EL : ℝ := ∫ x, x ∂bernoulliMeasure (ρ_s * Q) 0 p
    let varL : ℝ := Var[id; bernoulliMeasure (ρ_s * Q) 0 p]
    let Bbar_z : ℝ := centralizedRegUpperBound lamC lamS R r ρ_s Q EL varL η_z εB
    0 < Bbar_z ∧
      Bbar_z ≤ centralizedRegUpperBound lamC lamS R r ρ_s Q EL varL η_z εB ∧
      (bernoulliMeasure (ρ_s * Q) 0 p).real
        { L | availableRegCapacity lamC lamS R r ρ_s Q L ≤ η_z * Bbar_z } = 1 / 2 ∧
      εB < (bernoulliMeasure (ρ_s * Q) 0 p).real
        { L | availableRegCapacity lamC lamS R r ρ_s Q L ≤ η_z * Bbar_z } := by
  intro lamC lamS R r ρ_s Q TT μbar_z η_z εB p EL varL Bbar_z
  have ha : ρ_s * Q = 1 := by norm_num [ρ_s, Q]
  have hp_val : (p : ℝ) = 1 / 2 := by norm_num [p, TT, μbar_z, ρ_s, Q]
  have hEL : EL = 1 / 2 := by
    dsimp [EL]
    rw [integral_id_inTransit (by norm_num [ρ_s, Q]) p rfl]
    norm_num [TT, μbar_z]
  have hvarL : varL = 1 / 4 := by
    dsimp [varL]
    rw [variance_id_inTransit (by norm_num [ρ_s, Q]) p rfl, correctedInTransitVariance_def]
    norm_num [TT, μbar_z, ρ_s, Q]
  have hz_pos : 0 < (gaussianReal 0 1).quantile (3 / 4) := by
    rw [Measure.lt_quantile_iff _ (by norm_num) (by norm_num),
      cdf_gaussianReal_self 0 one_ne_zero]
    norm_num
  have hz_lt : (gaussianReal 0 1).quantile (3 / 4) < 1 :=
    quantile_gaussianReal_three_fourths_lt_one
  have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1ε : 1 - εB = 3 / 4 := by norm_num [εB]
  have hBbar_eq :
      Bbar_z = 55 - 48 * (1 / 2 + (gaussianReal 0 1).quantile (3 / 4) * (1 / 2)) := by
    dsimp [Bbar_z]
    rw [centralizedRegUpperBound_def, hEL, hvarL, hsqrt, h1ε]
    norm_num [lamC, lamS, R, r, ρ_s, Q, η_z]
  have hBbar_pos : 0 < Bbar_z := by
    rw [hBbar_eq]
    linarith
  have hset :
      { L | availableRegCapacity lamC lamS R r ρ_s Q L ≤ η_z * Bbar_z } =
        Ici ((1 + (gaussianReal 0 1).quantile (3 / 4)) / 2) := by
    ext L
    rw [mem_ofPred_eq, availableRegCapacity_le_iff_le_transit (by norm_num [lamC, lamS]), mem_Ici]
    have hthr :
        (lamC * R + lamS * (r + ρ_s * Q) - η_z * Bbar_z) / (lamC + lamS) =
          (1 + (gaussianReal 0 1).quantile (3 / 4)) / 2 := by
      dsimp [Bbar_z]
      rw [centralizedRegUpperBound_def, hEL, hvarL, hsqrt, h1ε]
      norm_num [lamC, lamS, R, r, ρ_s, Q, η_z]
      ring
    rw [hthr]
  have hprob :
      (bernoulliMeasure (ρ_s * Q) 0 p).real
        { L | availableRegCapacity lamC lamS R r ρ_s Q L ≤ η_z * Bbar_z } = 1 / 2 := by
    rw [hset, bernoulliMeasure_zero_Ici_real (by norm_num [ρ_s, Q]), ha, hp_val]
    have hc0 : ¬((1 + (gaussianReal 0 1).quantile (3 / 4)) / 2 ≤ 0) := by linarith
    have hc1 : (1 + (gaussianReal 0 1).quantile (3 / 4)) / 2 ≤ 1 := by linarith
    rw [ite_eq_right hc0, ite_eq_left hc1]
  refine ⟨hBbar_pos, le_rfl, hprob, ?_⟩
  rw [hprob]
  norm_num [εB]

/-- Unit-density counterexample (`ρ_s = 1`, `Q = 1`, `T^T = 1`, `μbar_z = 1 / 2`, `lamC = 41`,
`lamS = 7`, `R = 1`, `r = 1`, `η_z = 1`, `εB = 1 / 4`) using `paperInTransitVariance`, which
coincides with `Var[id; bernoulliMeasure (ρ_s * Q) 0 p] = 1 / 4` when `ρ_s = 1`, yet choosing
`Bbar_z = centralizedRegUpperBound ... varL_paper` yields `0 < Bbar_z` and shortage probability
`1 / 2 > εB`. -/
theorem result4_bernoulli_counterexample_paperVariance :
    let lamC : ℝ := 41
    let lamS : ℝ := 7
    let R : ℝ := 1
    let r : ℝ := 1
    let ρ_s : ℝ := 1
    let Q : ℝ := 1
    let TT : ℝ := 1
    let μbar_z : ℝ := 1 / 2
    let η_z : ℝ := 1
    let εB : ℝ := 1 / 4
    let p : unitInterval := ⟨(TT * μbar_z) / (ρ_s * Q), by norm_num, by norm_num⟩
    let EL : ℝ := ∫ x, x ∂bernoulliMeasure (ρ_s * Q) 0 p
    let varL_paper : ℝ := paperInTransitVariance TT μbar_z Q
    let Bbar_z : ℝ := centralizedRegUpperBound lamC lamS R r ρ_s Q EL varL_paper η_z εB
    0 < Bbar_z ∧
      varL_paper = Var[id; bernoulliMeasure (ρ_s * Q) 0 p] ∧
      (bernoulliMeasure (ρ_s * Q) 0 p).real
        { L | availableRegCapacity lamC lamS R r ρ_s Q L ≤ η_z * Bbar_z } = 1 / 2 ∧
      εB < (bernoulliMeasure (ρ_s * Q) 0 p).real
        { L | availableRegCapacity lamC lamS R r ρ_s Q L ≤ η_z * Bbar_z } := by
  intro lamC lamS R r ρ_s Q TT μbar_z η_z εB p EL varL_paper Bbar_z
  have ha : ρ_s * Q = 1 := by norm_num [ρ_s, Q]
  have hp_val : (p : ℝ) = 1 / 2 := by norm_num [p, TT, μbar_z, ρ_s, Q]
  have hEL : EL = 1 / 2 := by
    dsimp [EL]
    rw [integral_id_inTransit (by norm_num [ρ_s, Q]) p rfl]
    norm_num [TT, μbar_z]
  have hvar_eq : varL_paper = Var[id; bernoulliMeasure (ρ_s * Q) 0 p] := by
    dsimp [varL_paper]
    rw [variance_id_inTransit (by norm_num [ρ_s, Q]) p rfl,
      paperInTransitVariance_def, correctedInTransitVariance_def]
    norm_num [TT, μbar_z, ρ_s, Q]
  have hvarL : varL_paper = 1 / 4 := by
    dsimp [varL_paper]
    rw [paperInTransitVariance_def]
    norm_num [TT, μbar_z, Q]
  have hz_pos : 0 < (gaussianReal 0 1).quantile (3 / 4) := by
    rw [Measure.lt_quantile_iff _ (by norm_num) (by norm_num),
      cdf_gaussianReal_self 0 one_ne_zero]
    norm_num
  have hz_lt : (gaussianReal 0 1).quantile (3 / 4) < 1 :=
    quantile_gaussianReal_three_fourths_lt_one
  have hsqrt : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1ε : 1 - εB = 3 / 4 := by norm_num [εB]
  have hBbar_eq :
      Bbar_z = 55 - 48 * (1 / 2 + (gaussianReal 0 1).quantile (3 / 4) * (1 / 2)) := by
    dsimp [Bbar_z]
    rw [centralizedRegUpperBound_def, hEL, hvarL, hsqrt, h1ε]
    norm_num [lamC, lamS, R, r, ρ_s, Q, η_z]
  have hBbar_pos : 0 < Bbar_z := by
    rw [hBbar_eq]
    linarith
  have hset :
      { L | availableRegCapacity lamC lamS R r ρ_s Q L ≤ η_z * Bbar_z } =
        Ici ((1 + (gaussianReal 0 1).quantile (3 / 4)) / 2) := by
    ext L
    rw [mem_ofPred_eq, availableRegCapacity_le_iff_le_transit (by norm_num [lamC, lamS]), mem_Ici]
    have hthr :
        (lamC * R + lamS * (r + ρ_s * Q) - η_z * Bbar_z) / (lamC + lamS) =
          (1 + (gaussianReal 0 1).quantile (3 / 4)) / 2 := by
      dsimp [Bbar_z]
      rw [centralizedRegUpperBound_def, hEL, hvarL, hsqrt, h1ε]
      norm_num [lamC, lamS, R, r, ρ_s, Q, η_z]
      ring
    rw [hthr]
  have hprob :
      (bernoulliMeasure (ρ_s * Q) 0 p).real
        { L | availableRegCapacity lamC lamS R r ρ_s Q L ≤ η_z * Bbar_z } = 1 / 2 := by
    rw [hset, bernoulliMeasure_zero_Ici_real (by norm_num [ρ_s, Q]), ha, hp_val]
    have hc0 : ¬((1 + (gaussianReal 0 1).quantile (3 / 4)) / 2 ≤ 0) := by linarith
    have hc1 : (1 + (gaussianReal 0 1).quantile (3 / 4)) / 2 ≤ 1 := by linarith
    rw [ite_eq_right hc0, ite_eq_left hc1]
  refine ⟨hBbar_pos, hvar_eq, hprob, ?_⟩
  rw [hprob]
  norm_num [εB]

/-- Dense-network counterexample (`ρ_s = 2`, `Q = 10`, `T^T = 1`, `μbar_z = 15`, `p = 3 / 4`,
`R = 25`, `r = 5`, `lamC = 41`, `lamS = 7`, `η_z = 1`, `εB = 1 / 4`): here
`paperInTransitVariance TT μbar_z Q = -75 < 0`, so choosing `Bbar_z` from
`centralizedRegUpperBound` with `paperInTransitVariance` still yields `0 < Bbar_z` while the
actual Bernoulli shortage probability equals `3 / 4 > εB`. -/
theorem result4_paperVariance_neg_counterexample :
    let lamC : ℝ := 41
    let lamS : ℝ := 7
    let R : ℝ := 25
    let r : ℝ := 5
    let ρ_s : ℝ := 2
    let Q : ℝ := 10
    let TT : ℝ := 1
    let μbar_z : ℝ := 15
    let η_z : ℝ := 1
    let εB : ℝ := 1 / 4
    let p : unitInterval := ⟨(TT * μbar_z) / (ρ_s * Q), by norm_num, by norm_num⟩
    let EL : ℝ := ∫ x, x ∂bernoulliMeasure (ρ_s * Q) 0 p
    let varL_paper : ℝ := paperInTransitVariance TT μbar_z Q
    let Bbar_z : ℝ := centralizedRegUpperBound lamC lamS R r ρ_s Q EL varL_paper η_z εB
    varL_paper = -75 ∧
      varL_paper < 0 ∧
      0 < Bbar_z ∧
      (bernoulliMeasure (ρ_s * Q) 0 p).real
        { L | availableRegCapacity lamC lamS R r ρ_s Q L ≤ η_z * Bbar_z } = 3 / 4 ∧
      εB < (bernoulliMeasure (ρ_s * Q) 0 p).real
        { L | availableRegCapacity lamC lamS R r ρ_s Q L ≤ η_z * Bbar_z } := by
  intro lamC lamS R r ρ_s Q TT μbar_z η_z εB p EL varL_paper Bbar_z
  have ha : ρ_s * Q = 20 := by norm_num [ρ_s, Q]
  have hp_val : (p : ℝ) = 3 / 4 := by norm_num [p, TT, μbar_z, ρ_s, Q]
  have hEL : EL = 15 := by
    dsimp [EL]
    rw [integral_id_inTransit (by norm_num [ρ_s, Q]) p rfl]
    norm_num [TT, μbar_z]
  have hvarL : varL_paper = -75 := by
    dsimp [varL_paper]
    rw [paperInTransitVariance_def]
    norm_num [TT, μbar_z, Q]
  have hvarL_neg : varL_paper < 0 := by linarith
  have hsqrt : √varL_paper = 0 := Real.sqrt_eq_zero_of_nonpos hvarL_neg.le
  have hBbar_eq : Bbar_z = 480 := by
    dsimp [Bbar_z]
    rw [centralizedRegUpperBound_def, hEL, hsqrt]
    norm_num [lamC, lamS, R, r, ρ_s, Q, η_z]
  have hBbar_pos : 0 < Bbar_z := by linarith
  have hset :
      { L | availableRegCapacity lamC lamS R r ρ_s Q L ≤ η_z * Bbar_z } = Ici 15 := by
    ext L
    rw [mem_ofPred_eq, availableRegCapacity_le_iff_le_transit (by norm_num [lamC, lamS]), mem_Ici,
      hBbar_eq]
    norm_num [lamC, lamS, R, r, ρ_s, Q, η_z]
  have hprob :
      (bernoulliMeasure (ρ_s * Q) 0 p).real
        { L | availableRegCapacity lamC lamS R r ρ_s Q L ≤ η_z * Bbar_z } = 3 / 4 := by
    rw [hset, bernoulliMeasure_zero_Ici_real (by norm_num [ρ_s, Q]), ha, hp_val]
    norm_num
  refine ⟨hvarL, hvarL_neg, hBbar_pos, hprob, ?_⟩
  rw [hprob]
  norm_num [εB]

/-- Exact Bernoulli chance-constraint characterization when `0 < ρ_s * Q`, `0 < lamC + lamS`,
`0 < η_z`, and `εB ∈ [0, 1)`. Splitting on `εB < p` versus `p ≤ εB` separates the worst-case
transit bound `(lamC * (R - ρ_s * Q) + lamS * r) / η_z` from the no-transit bound
`(lamC * R + lamS * (r + ρ_s * Q)) / η_z`. -/
theorem result4_bernoulli_exact_iff
    {lamC lamS R r ρ_s Q η_z εB Bbar_z : ℝ} {p : unitInterval}
    (hlam : 0 < lamC + lamS) (ha : 0 < ρ_s * Q) (hη : 0 < η_z)
    (hε0 : 0 ≤ εB) (hε1 : εB < 1) :
    (bernoulliMeasure (ρ_s * Q) 0 p).real
        { L | availableRegCapacity lamC lamS R r ρ_s Q L ≤ η_z * Bbar_z } ≤ εB ↔
      if εB < (p : ℝ) then Bbar_z < (lamC * (R - ρ_s * Q) + lamS * r) / η_z
      else Bbar_z < (lamC * R + lamS * (r + ρ_s * Q)) / η_z := by
  set c : ℝ := (lamC * R + lamS * (r + ρ_s * Q) - η_z * Bbar_z) / (lamC + lamS)
  have hset : { L | availableRegCapacity lamC lamS R r ρ_s Q L ≤ η_z * Bbar_z } = Ici c := by
    ext L
    exact availableRegCapacity_le_iff_le_transit hlam
  rw [hset, bernoulliMeasure_zero_Ici_real ha p c]
  have hc0_iff : 0 < c ↔ Bbar_z < (lamC * R + lamS * (r + ρ_s * Q)) / η_z := by
    dsimp [c]
    rw [lt_div_iff₀ hη, div_pos_iff_of_pos_right hlam]
    constructor <;> intro h <;> linarith
  have hca_iff : ρ_s * Q < c ↔ Bbar_z < (lamC * (R - ρ_s * Q) + lamS * r) / η_z := by
    dsimp [c]
    rw [lt_div_iff₀ hη, lt_div_iff₀ hlam]
    constructor <;> intro h <;> linarith
  by_cases hεp : εB < (p : ℝ)
  · rw [ite_eq_left hεp, ← hca_iff]
    by_cases hc0 : c ≤ 0
    · rw [ite_eq_left hc0]
      exact iff_of_false (not_le_of_gt hε1) (not_lt_of_ge (hc0.trans ha.le))
    · rw [ite_eq_right hc0]
      by_cases hca : c ≤ ρ_s * Q
      · rw [ite_eq_left hca]
        exact iff_of_false (not_le_of_gt hεp) (not_lt_of_ge hca)
      · rw [ite_eq_right hca]
        exact iff_of_true hε0 (lt_of_not_ge hca)
  · have hpε : (p : ℝ) ≤ εB := le_of_not_gt hεp
    rw [ite_eq_right hεp, ← hc0_iff]
    by_cases hc0 : c ≤ 0
    · rw [ite_eq_left hc0]
      exact iff_of_false (not_le_of_gt hε1) (not_lt_of_ge hc0)
    · rw [ite_eq_right hc0]
      have h0c : 0 < c := lt_of_not_ge hc0
      by_cases hca : c ≤ ρ_s * Q
      · rw [ite_eq_left hca]
        exact iff_of_true hpε h0c
      · rw [ite_eq_right hca]
        exact iff_of_true hε0 h0c

/-- Exact characterization of the centralized regulation capacity chance constraint under the
Gaussian surrogate
`gaussianReal (TT * μbar_z) (correctedInTransitVariance TT μbar_z ρ_s Q).toNNReal` for
`0 < correctedInTransitVariance TT μbar_z ρ_s Q`, `0 < lamC + lamS`, `0 < η_z`, and
`εB ∈ (0, 1)`. -/
theorem result4_gaussian_surrogate_iff
    {lamC lamS R r ρ_s Q TT μbar_z η_z εB Bbar_z : ℝ}
    (hv : 0 < correctedInTransitVariance TT μbar_z ρ_s Q)
    (hlam : 0 < lamC + lamS) (hη : 0 < η_z) (hε : εB ∈ Ioo 0 1) :
    (gaussianReal (TT * μbar_z) (correctedInTransitVariance TT μbar_z ρ_s Q).toNNReal).real
        { L | availableRegCapacity lamC lamS R r ρ_s Q L ≤ η_z * Bbar_z } ≤ εB ↔
      Bbar_z ≤ centralizedRegUpperBound lamC lamS R r ρ_s Q
        (TT * μbar_z) (correctedInTransitVariance TT μbar_z ρ_s Q) η_z εB := by
  set vReal : ℝ := correctedInTransitVariance TT μbar_z ρ_s Q
  set v : ℝ≥0 := vReal.toNNReal
  have hv_ne : v ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le_of_gt hv
  have hv_coe : (v : ℝ) = vReal := Real.coe_toNNReal vReal hv.le
  set c : ℝ := (lamC * R + lamS * (r + ρ_s * Q) - η_z * Bbar_z) / (lamC + lamS)
  have hset : { L | availableRegCapacity lamC lamS R r ρ_s Q L ≤ η_z * Bbar_z } = Ici c := by
    ext L
    exact availableRegCapacity_le_iff_le_transit hlam
  have hns : NullSingletonClass (gaussianReal (TT * μbar_z) v) :=
    nullSingletonClass_gaussianReal hv_ne
  have hIci_eq : (gaussianReal (TT * μbar_z) v).real (Ici c) =
      1 - cdf (gaussianReal (TT * μbar_z) v) c := by
    rw [measureReal_congr Ioi_ae_eq_Ici.symm, Measure.measureReal_Ioi_eq_one_sub_cdf]
  have h1ε : 1 - εB ∈ Ioo 0 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  rw [hset, hIci_eq, sub_le_iff_le_add, ← sub_le_iff_le_add',
    ← Measure.quantile_le_iff _ h1ε.1 h1ε.2,
    quantile_gaussianReal_eq_add_mul _ _ h1ε, hv_coe, centralizedRegUpperBound_def,
    le_div_iff₀ hη]
  dsimp [c]
  rw [le_div_iff₀ hlam]
  constructor <;> intro h <;> linarith

/-- Gap between `decentralizedRegUpperBoundPaperRHS` and `decentralizedRegUpperBoundCorrected`. -/
theorem decentralizedRegUpperBoundPaperRHS_sub_corrected
    (lamS TC μbar ρ_s σbar η_z εBS : ℝ) :
    decentralizedRegUpperBoundPaperRHS lamS TC μbar ρ_s σbar η_z εBS -
      decentralizedRegUpperBoundCorrected lamS TC μbar ρ_s σbar η_z εBS =
      lamS * ρ_s / η_z := by
  rw [decentralizedRegUpperBoundPaperRHS_def, decentralizedRegUpperBoundCorrected_def]
  ring

/-- Discrepancy witness for decentralized regulation capacity: with spare inventory
`rB = TC * μbar - ρ_s + Φ⁻¹(1 - εBS) √(TC * ρ_s) σbar`, `lamS * rB / η_z` is strictly smaller
than `decentralizedRegUpperBoundPaperRHS` by `lamS * ρ_s / η_z` whenever `0 < lamS`, `0 < η_z`,
and `0 < ρ_s`. -/
theorem result5_equality_counterexample
    {lamS TC μbar ρ_s σbar η_z εBS : ℝ}
    (hlamS : 0 < lamS) (hη : 0 < η_z) (hρ : 0 < ρ_s) :
    let rB : ℝ := TC * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εBS) * √(TC * ρ_s) * σbar
    lamS * rB / η_z < decentralizedRegUpperBoundPaperRHS lamS TC μbar ρ_s σbar η_z εBS ∧
      decentralizedRegUpperBoundPaperRHS lamS TC μbar ρ_s σbar η_z εBS - lamS * rB / η_z =
        lamS * ρ_s / η_z := by
  intro rB
  have heq :
      lamS * rB / η_z = decentralizedRegUpperBoundCorrected lamS TC μbar ρ_s σbar η_z εBS := by
    rw [decentralizedRegUpperBoundCorrected_def]
  rw [heq, decentralizedRegUpperBoundPaperRHS_sub_corrected]
  exact ⟨sub_pos.mp (by rw [decentralizedRegUpperBoundPaperRHS_sub_corrected]; positivity), rfl⟩

/-- Concrete parameter instance of the decentralized capacity offset (`lamS = 7`, `ρ_s = 1 / 25`,
`η_z = 1`), where the gap equals `7 / 25`. -/
theorem result5_equality_counterexample_beijing :
    let lamS : ℝ := 7
    let TC : ℝ := 39 / 50
    let μbar : ℝ := 142 / 625
    let ρ_s : ℝ := 1 / 25
    let σbar : ℝ := 371 / 500
    let η_z : ℝ := 1
    let εBS : ℝ := 3 / 100
    let rB : ℝ := TC * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εBS) * √(TC * ρ_s) * σbar
    lamS * rB / η_z < decentralizedRegUpperBoundPaperRHS lamS TC μbar ρ_s σbar η_z εBS ∧
      decentralizedRegUpperBoundPaperRHS lamS TC μbar ρ_s σbar η_z εBS - lamS * rB / η_z =
        7 / 25 := by
  intro lamS TC μbar ρ_s σbar η_z εBS rB
  have h := result5_equality_counterexample (lamS := lamS) (TC := TC) (μbar := μbar)
    (ρ_s := ρ_s) (σbar := σbar) (η_z := η_z) (εBS := εBS)
    (by norm_num [lamS]) (by norm_num [η_z]) (by norm_num [ρ_s])
  refine ⟨h.1, ?_⟩
  rw [h.2]
  norm_num [lamS, ρ_s, η_z]

/-- Decentralized regulation capacity identity using spare stock `rB`: `lamS * rB / η_z` equals
`decentralizedRegUpperBoundCorrected`. -/
theorem result5_repaired_eq_of_stock
    (lamS TC μbar ρ_s σbar η_z εBS : ℝ) :
    let rB : ℝ := TC * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εBS) * √(TC * ρ_s) * σbar
    lamS * rB / η_z = decentralizedRegUpperBoundCorrected lamS TC μbar ρ_s σbar η_z εBS := by
  intro rB
  rw [decentralizedRegUpperBoundCorrected_def]

/-- Decentralized regulation capacity bound using spare stock `rB`. -/
theorem result5_repaired_le_of_stock
    {lamS TC μbar ρ_s σbar η_z εBS BbarB rB : ℝ}
    (hrB : rB = TC * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εBS) * √(TC * ρ_s) * σbar)
    (hB : BbarB ≤ lamS * rB / η_z) :
    BbarB ≤ decentralizedRegUpperBoundCorrected lamS TC μbar ρ_s σbar η_z εBS := by
  simpa [hrB, decentralizedRegUpperBoundCorrected_def] using hB

/-- Decentralized regulation capacity identity using total station stock `rB + ρ_s`:
`lamS * (rB + ρ_s) / η_z` equals `decentralizedRegUpperBoundPaperRHS`. -/
theorem result5_repaired_eq_of_total_stock
    (lamS TC μbar ρ_s σbar η_z εBS : ℝ) :
    let rB : ℝ := TC * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εBS) * √(TC * ρ_s) * σbar
    lamS * (rB + ρ_s) / η_z = decentralizedRegUpperBoundPaperRHS lamS TC μbar ρ_s σbar η_z εBS := by
  intro rB
  rw [decentralizedRegUpperBoundPaperRHS_def]
  dsimp [rB]
  ring

/-- Decentralized regulation capacity bound using total station stock `rB + ρ_s`. -/
theorem result5_repaired_le_of_total_stock
    {lamS TC μbar ρ_s σbar η_z εBS BbarB rB : ℝ}
    (hrB : rB = TC * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εBS) * √(TC * ρ_s) * σbar)
    (hB : BbarB ≤ lamS * (rB + ρ_s) / η_z) :
    BbarB ≤ decentralizedRegUpperBoundPaperRHS lamS TC μbar ρ_s σbar η_z εBS := by
  rw [← result5_repaired_eq_of_total_stock lamS TC μbar ρ_s σbar η_z εBS]
  simpa [hrB] using hB

/-- Decentralized regulation capacity identity using the aggregate normal spare stock
`rB = TC * μbar - ρ_s + Φ⁻¹(1 - εBS) √TC σbar`: `lamS * rB / η_z` equals
`decentralizedRegUpperBoundAggregate`. -/
theorem result5_aggregate_eq_of_stock
    (lamS TC μbar ρ_s σbar η_z εBS : ℝ) :
    let rB : ℝ := TC * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εBS) * √TC * σbar
    lamS * rB / η_z = decentralizedRegUpperBoundAggregate lamS TC μbar ρ_s σbar η_z εBS := by
  intro rB
  rw [decentralizedRegUpperBoundAggregate_def]

/-- Decentralized regulation capacity bound using the aggregate normal spare stock `rB`. -/
theorem result5_aggregate_le_of_stock
    {lamS TC μbar ρ_s σbar η_z εBS BbarB rB : ℝ}
    (hrB : rB = TC * μbar - ρ_s + (gaussianReal 0 1).quantile (1 - εBS) * √TC * σbar)
    (hB : BbarB ≤ lamS * rB / η_z) :
    BbarB ≤ decentralizedRegUpperBoundAggregate lamS TC μbar ρ_s σbar η_z εBS := by
  simpa [hrB, decentralizedRegUpperBoundAggregate_def] using hB

end

end Papers.arxiv_2511_14308
