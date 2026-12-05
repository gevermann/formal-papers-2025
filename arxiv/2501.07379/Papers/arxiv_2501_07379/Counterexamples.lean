module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07379.Defs
public import Papers.arxiv_2501_07379.PredatorPreySteps
public import Papers.arxiv_2501_07379.ReproductionMoments

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2501_07379.GaussianInitialData
import Papers.arxiv_2501_07379.GaussianWasserstein
import Papers.arxiv_2501_07379.KPPLemma
import Papers.arxiv_2501_07379.MeanTraitODE

/-!
# Counterexamples for Compiled-Source Discrepancies in `arXiv:2501.07379`

This module formalizes explicit counterexamples on genuine classical solutions and canonical
analytic carriers demonstrating the compiled-source discrepancies identified in
`AsymptoticMomentClosurePredatorPrey.tex` (`arXiv:2501.07379`). All proofs hold under standard
Lean axioms.

## Main results

* `integral_literalApproxGaussianDens_eq_sqrt`, `integral_literalApproxGaussianDens_ne_one`,
  `integral_literalApproxGaussianDens_ne_approxGaussianDens`: the literal Gaussian prefactor
  `(2 * π * ε) ^ (-1 / 2)` integrates to `√ε ≠ 1` whenever `ε ≠ 1`.
* `higherMomentRepRemainder`, `counterexample_literal_dissipation_factor`,
  `counterexample_h4_dissipation_sign_reversal`: an exact stationary Gaussian single-species
  solution shows that the higher-order contraction coefficient is `1 - 2 / 4 ^ k` (not
  `1 - 1 / 4 ^ k`), and exhibits sign reversal of the `(H4)`/`(A5)` dissipation gap.
* `counterexample_literal_as_rho_formula`, `counterexample_lag_escapes_without_H9`: a moving-optimum
  quadratic single-species model satisfying `(H0)–(H9)` where omitting `- X₀(t)` in `as-rho` gives
  a uniform asymptotic error `≥ 1 / 40` on `[2, ∞)`, and a companion model showing lag escape
  without `(H9)`.
* `counterexample_kpp_one_sided_deriv`, `counterexample_kpp_decay_exponent`: explicit fast-timescale
  logistic ODE counterexamples showing that a one-sided `H' < C_H` bound fails `O(ε)` tracking and
  that the decay exponent requires the factor `α_L`.
* `counterexample_literal_preyGrowthRate_mismatch`, `counterexample_A2_unstable_equilibrium`:
  an exact stationary predator-prey solution showing `literalPreyGrowthRate ≠ preyGrowthRate`, and
  a `C³` predator-prey system satisfying `(A0)`, `(A1)`, and local spatial convexity `(A2)` whose
  eco-evolutionary equilibrium `x* = 0` is linearly unstable (`Φ'(0) < 0`).
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory Set Filter Topology
open scoped NNReal

/-! ### 1. Gaussian Normalization Prefactor Discrepancy -/

/-- For `0 < ε`, the literal Gaussian ansatz `literalApproxGaussianDens ε z` integrates over `ℝ`
to `√ε`. -/
theorem integral_literalApproxGaussianDens_eq_sqrt {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    (∫ x, literalApproxGaussianDens ε z x) = Real.sqrt ε :=
  integral_literalApproxGaussianDens hε z

/-- For `0 < ε` and `ε ≠ 1`, the literal Gaussian ansatz `literalApproxGaussianDens ε z` is not
a probability density on `ℝ`. -/
theorem integral_literalApproxGaussianDens_ne_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≠ 1) (z : ℝ) :
    (∫ x, literalApproxGaussianDens ε z x) ≠ 1 := by
  rw [integral_literalApproxGaussianDens_eq_sqrt hε z]
  intro hsqrt
  apply hε1
  have hsq := congrArg (· ^ 2) hsqrt
  simpa [Real.sq_sqrt hε.le] using hsq

/-- For `0 < ε` and `ε ≠ 1`, the total mass of `literalApproxGaussianDens ε z` differs from that
of the normalized density `approxGaussianDens ε z`. -/
theorem integral_literalApproxGaussianDens_ne_approxGaussianDens {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≠ 1)
    (z : ℝ) :
    (∫ x, literalApproxGaussianDens ε z x) ≠ ∫ x, approxGaussianDens ε z x := by
  rw [integral_approxGaussianDens_eq_one hε z]
  exact integral_literalApproxGaussianDens_ne_one hε hε1 z

/-! ### 2. Higher-Order Even-Moment Dissipation Factor Discrepancy -/

/-- Reproduction remainder sum appearing on the right-hand side of the higher-order even central
moment estimate when mortality vanishes. -/
noncomputable def higherMomentRepRemainder (ε : ℝ) (q : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (∑ l ∈ Finset.range k, ∑ j ∈ Finset.range (2 * l + 1),
    gaussianEvenMoment (k - l) * ε ^ (2 * (k - l)) * (1 / (4 : ℝ) ^ l) *
      (Nat.choose (2 * k) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ) *
      centralMoment q (2 * l - j) t * centralMoment q j t) +
  (∑ j ∈ Finset.Ico 2 (2 * k - 1),
    (1 / (4 : ℝ) ^ k) * (Nat.choose (2 * k) j : ℝ) *
      centralMoment q (2 * k - j) t * centralMoment q j t)

/-- Unapplied definitional equality for `higherMomentRepRemainder`. -/
theorem higherMomentRepRemainder_def :
    higherMomentRepRemainder = fun ε q k t ↦
      (∑ l ∈ Finset.range k, ∑ j ∈ Finset.range (2 * l + 1),
        gaussianEvenMoment (k - l) * ε ^ (2 * (k - l)) * (1 / (4 : ℝ) ^ l) *
          (Nat.choose (2 * k) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ) *
          centralMoment q (2 * l - j) t * centralMoment q j t) +
      (∑ j ∈ Finset.Ico 2 (2 * k - 1),
        (1 / (4 : ℝ) ^ k) * (Nat.choose (2 * k) j : ℝ) *
          centralMoment q (2 * k - j) t * centralMoment q j t) := by
  rfl

/-- Pointwise evaluation of `higherMomentRepRemainder`. -/
@[simp]
theorem higherMomentRepRemainder_apply (ε : ℝ) (q : ℝ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    higherMomentRepRemainder ε q k t =
      (∑ l ∈ Finset.range k, ∑ j ∈ Finset.range (2 * l + 1),
        gaussianEvenMoment (k - l) * ε ^ (2 * (k - l)) * (1 / (4 : ℝ) ^ l) *
          (Nat.choose (2 * k) (2 * l) : ℝ) * (Nat.choose (2 * l) j : ℝ) *
          centralMoment q (2 * l - j) t * centralMoment q j t) +
      (∑ j ∈ Finset.Ico 2 (2 * k - 1),
        (1 / (4 : ℝ) ^ k) * (Nat.choose (2 * k) j : ℝ) *
          centralMoment q (2 * k - j) t * centralMoment q j t) := by
  rfl

private lemma gaussianEvenMoment_pos (k : ℕ) : 0 < gaussianEvenMoment k := by
  rw [gaussianEvenMoment_apply]
  refine MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero ?_
    (integrable_pow_mul_offspringKernel 1 (2 * k)) (fun z ↦ ?_) (x := 1) ?_
  · exact (continuous_id.pow (2 * k)).mul (continuous_offspringKernel 1)
  · rw [pow_mul]
    exact mul_nonneg (pow_nonneg (sq_nonneg z) k) (offspringKernel_nonneg zero_lt_one z)
  · simp only [one_pow, one_mul]
    exact (offspringKernel_pos zero_lt_one 1).ne'

/-- On the stationary Gaussian single-species solution `n(x, t) = approxGaussianDens 1 0 x`
with `ε = 1`, `κ = 1`, `r = 1`, and `m = 0`, the reproduction remainder equals
`(1 - 2 / 4 ^ k) * M_{2k}^c` for every `k ≥ 1`, so the literal inequality with `1 - 1 / 4 ^ k`
strictly fails. -/
theorem counterexample_literal_dissipation_factor :
    ∃ (n : ℝ → ℝ → ℝ),
      IsSingleSpeciesSolution 1 1 (fun _ ↦ 1) (fun _ _ ↦ 0) (approxGaussianDens 1 0) n ∧
      (∀ t ≥ 0, popSize n t = 1 ∧ (∀ x, traitDist n x t = approxGaussianDens 1 0 x) ∧
        meanTrait (traitDist n) t = 0) ∧
      (∀ k ≥ 1, ∀ t ≥ 0,
        0 < centralMoment (traitDist n) (2 * k) t ∧
        higherMomentRepRemainder 1 (traitDist n) k t =
          (1 - 2 / (4 : ℝ) ^ k) * centralMoment (traitDist n) (2 * k) t ∧
        higherMomentRepRemainder 1 (traitDist n) k t <
          (1 - 1 / (4 : ℝ) ^ k) * centralMoment (traitDist n) (2 * k) t) := by
  let n : ℝ → ℝ → ℝ := fun x _ ↦ approxGaussianDens 1 0 x
  have hpop : ∀ t, popSize n t = 1 := fun t ↦ by
    rw [popSize_apply]
    exact integral_approxGaussianDens_eq_one zero_lt_one 0
  have hq : ∀ t x, traitDist n x t = approxGaussianDens 1 0 x := fun t x ↦ by
    rw [traitDist_apply, hpop t, div_one]
  have hsol :
      IsSingleSpeciesSolution 1 1 (fun _ ↦ 1) (fun _ _ ↦ 0) (approxGaussianDens 1 0) n := by
    rw [isSingleSpeciesSolution_iff]
    refine ⟨zero_lt_one, fun x _ _ ↦ approxGaussianDens_nonneg 1 0 x,
      fun t _ ↦ by rw [hpop t]; exact zero_lt_one,
      fun _ _ ↦ continuous_approxGaussianDens 1 0, ?_, fun _ ↦ rfl, ?_, fun x t _ ↦ ?_⟩
    · exact ((continuous_approxGaussianDens 1 0).comp continuous_fst).continuousOn
    · obtain ⟨C, hC, htail⟩ := approxGaussianDens_le_mul_exp_neg_abs zero_lt_one 0 one_pos
      exact ⟨1, zero_lt_one, fun _ _ ↦ ⟨C, hC, fun _ _ x ↦ htail x⟩⟩
    · have hinf : infinitesimalOp 1 (fun y ↦ n y t) x = approxGaussianDens 1 0 x := by
        rw [infinitesimalOp_apply, integral_approxGaussianDens_eq_one zero_lt_one 0, inv_one,
          one_mul]
        exact reproductionOp_approxGaussianDens zero_lt_one 0 x
      rw [hinf, hpop t]
      have hzero : ((1 : ℝ) * approxGaussianDens 1 0 x -
          (0 + 1 * 1) * approxGaussianDens 1 0 x) / (1 : ℝ) ^ 2 = 0 := by ring
      rw [hzero]
      exact hasDerivWithinAt_const t (Ici 0) (approxGaussianDens 1 0 x)
  refine ⟨n, hsol, fun t _ ↦ ⟨hpop t, hq t, meanTrait_of_approxGaussianDens zero_lt_one (hq t)⟩,
    fun k hk t _ ↦ ?_⟩
  have hM_pos : 0 < centralMoment (traitDist n) (2 * k) t := by
    rw [centralMoment_even_of_approxGaussianDens zero_lt_one (hq t) k]
    have hg : 0 < gaussianEvenMoment k := gaussianEvenMoment_pos k
    positivity
  have hid := integral_even_pow_sub_mean_mul_reproductionOp zero_lt_one
    (integrable_approxGaussianDens 1 0) (integral_approxGaussianDens_eq_one zero_lt_one 0) hk
    (integrable_abs_pow_mul_approxGaussianDens zero_lt_one 0 (2 * k))
  have hmean_eq : (∫ y, y * approxGaussianDens 1 0 y) = meanTrait (traitDist n) t := by
    rw [meanTrait_of_approxGaussianDens zero_lt_one (hq t),
      integral_mul_approxGaussianDens zero_lt_one 0]
  have hmc_eq : ∀ j,
      (∫ y, (y - ∫ z, z * approxGaussianDens 1 0 z) ^ j * approxGaussianDens 1 0 y) =
        centralMoment (traitDist n) j t := fun j ↦ by
    rw [centralMoment_apply, meanTrait_of_approxGaussianDens zero_lt_one (hq t),
      integral_mul_approxGaussianDens zero_lt_one 0]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [hq t y])
  have hlhs_eq :
      (∫ x, (x - ∫ y, y * approxGaussianDens 1 0 y) ^ (2 * k) *
          reproductionOp 1 (approxGaussianDens 1 0) x) =
        centralMoment (traitDist n) (2 * k) t := by
    rw [← hmc_eq (2 * k)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [reproductionOp_approxGaussianDens zero_lt_one 0 x])
  dsimp only at hid
  rw [hlhs_eq] at hid
  simp_rw [hmc_eq] at hid
  have hrem_eq :
      higherMomentRepRemainder 1 (traitDist n) k t =
        (1 - 2 / (4 : ℝ) ^ k) * centralMoment (traitDist n) (2 * k) t := by
    rw [higherMomentRepRemainder_apply]
    linarith [hid]
  refine ⟨hM_pos, hrem_eq, ?_⟩
  rw [hrem_eq]
  have h4k : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hfrac : (1 : ℝ) / (4 : ℝ) ^ k < 2 / (4 : ℝ) ^ k := div_lt_div_of_pos_right one_lt_two h4k
  exact mul_lt_mul_of_pos_right (by linarith) hM_pos

/-- Sign reversal of the initial-concentration dissipation condition at `k₀ = 1` when using the
literal factor `1 - 1 / 4 ^ k₀` instead of `1 - 2 / 4 ^ k₀`. -/
theorem counterexample_h4_dissipation_sign_reversal :
    let m : ℝ → ℝ → ℝ := fun x _ ↦ (5 / 8 : ℝ) * x ^ 2
    let L : ℝ := 1
    let r_L : ℝ := 1
    let k₀ : ℕ := 1
    (∀ t ≥ 0, ∀ x ∈ Icc (-L) L, m x t ≤ r_L * (1 - 1 / (4 : ℝ) ^ k₀) - (1 / 8 : ℝ)) ∧
      ¬ (∀ t ≥ 0, ∀ x ∈ Icc (-L) L, m x t ≤ r_L * (1 - 2 / (4 : ℝ) ^ k₀)) := by
  intro m L r_L k₀
  refine ⟨fun t _ x hx ↦ ?_, fun htrue ↦ ?_⟩
  · have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    dsimp [m, r_L, k₀]
    rw [pow_one]
    linarith
  · have h1 := htrue 0 le_rfl 1 ⟨by norm_num, by norm_num⟩
    dsimp [m, r_L, k₀] at h1
    norm_num at h1

/-! ### 3. Theorem 1 `as-rho` Missing `- X₀(t)` and Omission of `(H9)` -/

private lemma exp_one_ge_eight_thirds : (8 / 3 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two] at h
  norm_num [Nat.factorial] at h
  exact h

private lemma exp_neg_one_le_three_eighths : Real.exp (-1) ≤ 3 / 8 := by
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith [exp_one_ge_eight_thirds])

private lemma exp_neg_two_lt_one_seventh : Real.exp (-2) < 1 / 7 := by
  have h83 : (8 / 3 : ℝ) ≤ Real.exp 1 := exp_one_ge_eight_thirds
  have hexp2 : (7 : ℝ) < Real.exp 2 := by
    have hsq : (8 / 3 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by nlinarith
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
    nlinarith
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

private lemma exp_neg_self_add_one_bound {t : ℝ} (ht : 2 ≤ t) :
    (t + 1) * Real.exp (-t) ≤ 3 * Real.exp (-2) := by
  have hadd : (t - 1 : ℝ) ≤ Real.exp (t - 2) := by
    linarith [Real.add_one_le_exp (t - 2)]
  have hexp_t : Real.exp 2 * (t - 1) ≤ Real.exp t := by
    have hsplit : Real.exp t = Real.exp 2 * Real.exp (t - 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hadd (Real.exp_pos 2).le
  have htr : t + 1 ≤ 3 * (t - 1) := by linarith
  have hpos : 0 < Real.exp t := Real.exp_pos t
  have hexp_neg : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
  have hexp_neg2 : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
  rw [hexp_neg, hexp_neg2, ← div_eq_mul_inv, div_le_iff₀ hpos]
  calc t + 1 ≤ 3 * (t - 1) := htr
    _ = 3 * (Real.exp 2)⁻¹ * (Real.exp 2 * (t - 1)) := by
        have hne : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
        field_simp [hne]
    _ ≤ 3 * (Real.exp 2)⁻¹ * Real.exp t :=
        mul_le_mul_of_nonneg_left hexp_t (by positivity)

private lemma exp_neg_self_mul_bound {t : ℝ} (ht : 2 ≤ t) :
    t * Real.exp (-t) ≤ 2 * Real.exp (-2) := by
  have hadd : (t - 1 : ℝ) ≤ Real.exp (t - 2) := by
    linarith [Real.add_one_le_exp (t - 2)]
  have hexp_t : Real.exp 2 * (t - 1) ≤ Real.exp t := by
    have hsplit : Real.exp t = Real.exp 2 * Real.exp (t - 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hadd (Real.exp_pos 2).le
  have htr : t ≤ 2 * (t - 1) := by linarith
  have hpos : 0 < Real.exp t := Real.exp_pos t
  rw [Real.exp_neg t, Real.exp_neg 2, ← div_eq_mul_inv, div_le_iff₀ hpos]
  calc t ≤ 2 * (t - 1) := htr
    _ = 2 * (Real.exp 2)⁻¹ * (Real.exp 2 * (t - 1)) := by
        have hne : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
        field_simp [hne]
    _ ≤ 2 * (Real.exp 2)⁻¹ * Real.exp t :=
        mul_le_mul_of_nonneg_left hexp_t (by positivity)

/-- Explicit moving-optimum single-species system satisfying every standing hypothesis in which the
unique limiting mean trait `Z̄₀(t)` satisfies `|Z̄₀(t) - X₀(t)| ≤ 1 / 2`, yet the unshifted
formula `(r₀(t) - m₀(Z̄₀(t), t)) / κ` differs from the true limiting population size
`(r₀(t) - m₀(Z̄₀(t) - X₀(t), t)) / κ` by at least `1 / 40` for all `t ≥ 2`. -/
theorem counterexample_literal_as_rho_formula :
    let m : ℝ → ℝ → ℝ := fun x _ ↦ (1 / 2 : ℝ) * x ^ 2
    let X : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (1 - Real.exp (-t))
    let r : ℝ → ℝ := fun _ ↦ 10
    let Z₀ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (1 - (1 + t) * Real.exp (-t))
    HasMortalityRegularity m ∧
    IsMortalityNonneg m ∧
    IsMortalityLocallyConvex 2 1 m ∧
    IsBirthDominating 2 5 r m ∧
    HasThirdDerivPolyGrowth 2 1 m ∧
    HasUniformLagMargin 2 1 Z₀ X ∧
    IsLimitingMeanTrait m X 0 Z₀ ∧
    (∀ Z : ℝ → ℝ, IsLimitingMeanTrait m X 0 Z → ∀ t ≥ 0, Z t = Z₀ t) ∧
    (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (n : ℝ → ℝ → ℝ),
      (∀ x, n x 0 = approxGaussianDens ε 0 x) →
      HasBoundedInitialMass 1 1 n ∧
      HasInitialMeanNearLimit 2 0 0 ε (traitDist n) ∧
      (∃ C₂ ≥ 0, IsInitiallyConcentrated ε 2 5 1
        ((2 : ℝ) ^ 3 * gaussianEvenMoment 3) C₂ 1 2 3 m (traitDist n)) ∧
      HasControlledOptimumDrift ε 1 1 X) ∧
    (∀ t ≥ 2, (1 / 40 : ℝ) ≤
      |(r t - m (Z₀ t - X t) t) / 1 - (r t - m (Z₀ t) t) / 1|) := by
  intro m X r Z₀
  have hm_deriv : ∀ t x, deriv (fun y ↦ m y t) x = x := fun t x ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))
    exact hd.deriv
  have hm_d2 : ∀ t x, iteratedDeriv 2 (fun y ↦ m y t) x = 1 := fun t x ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (fun y ↦ m y t) = id := funext (hm_deriv t)
    rw [hfun]
    exact (hasDerivAt_id x).deriv
  have hm_d3 : ∀ t x, iteratedDeriv 3 (fun y ↦ m y t) x = 0 := fun t x ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ (n := 2)]
    have hfun : iteratedDeriv 2 (fun y ↦ m y t) = fun _ ↦ (1 : ℝ) := funext (hm_d2 t)
    rw [hfun]
    exact (hasDerivAt_const x (1 : ℝ)).deriv
  have hreg : HasMortalityRegularity m := by
    rw [hasMortalityRegularity_iff]
    refine ⟨fun _ _ ↦ by dsimp [m]; fun_prop, ?_, ?_⟩
    · exact ((continuous_const.mul (continuous_fst.pow 2))).continuousOn
    · have hfun : (fun p : ℝ × ℝ ↦ deriv (fun x ↦ m x p.2) p.1) = fun p ↦ p.1 := by
        ext p; exact hm_deriv p.2 p.1
      rw [hfun]
      exact continuous_fst.continuousOn
  have hnn : IsMortalityNonneg m := by
    rw [isMortalityNonneg_iff]
    refine ⟨fun x _ _ ↦ by dsimp [m]; positivity, fun t _ ↦ ?_⟩
    refine le_antisymm ?_ (le_csInf ⟨m 0 t, 0, rfl⟩ fun _ ⟨x, hx⟩ ↦ by
      rw [← hx]; dsimp [m]; positivity)
    exact csInf_le ⟨0, fun _ ⟨x, hx⟩ ↦ by rw [← hx]; dsimp [m]; positivity⟩
      ⟨0, by simp [m]⟩
  have hconv : IsMortalityLocallyConvex 2 1 m := by
    rw [isMortalityLocallyConvex_iff]
    exact ⟨two_pos, one_pos, fun t _ ↦ hm_deriv t 0, fun t _ x _ ↦ by rw [hm_d2 t x]⟩
  have hbirth : IsBirthDominating 2 5 r m := by
    rw [isBirthDominating_iff]
    refine ⟨by norm_num, continuousOn_const, fun t _ x hx ↦ ?_, fun _ _ ↦ by norm_num⟩
    have hx2 : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
    dsimp [m]; linarith
  have hpoly : HasThirdDerivPolyGrowth 2 1 m := by
    rw [hasThirdDerivPolyGrowth_iff]
    refine ⟨one_lt_two, one_pos, fun t _ x ↦ ?_⟩
    rw [hm_d3 t x, abs_zero]
    positivity
  have hlag : HasUniformLagMargin 2 1 Z₀ X := by
    rw [hasUniformLagMargin_iff]
    refine ⟨one_pos, one_lt_two, fun t ht ↦ ?_⟩
    have hdiff : Z₀ t - X t = -(1 / 2 : ℝ) * t * Real.exp (-t) := by dsimp [Z₀, X]; ring
    rw [hdiff, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg ht, abs_of_pos (Real.exp_pos (-t))]
    have hle : t * Real.exp (-t) ≤ 1 := by
      have h1 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
      exact h1
    linarith
  have hZ₀_sol : IsLimitingMeanTrait m X 0 Z₀ := by
    rw [isLimitingMeanTrait_iff]
    refine ⟨by simp [Z₀], ?_, fun t _ ↦ ?_⟩
    · refine Continuous.continuousOn ?_
      dsimp [Z₀]; fun_prop
    · rw [hm_deriv t (Z₀ t - X t)]
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have hprod : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.exp (-s))
          (1 * Real.exp (-t) + (1 + t) * (-Real.exp (-t))) t := hlin.fun_mul hexp
      have hd : HasDerivAt Z₀
          ((1 / 2 : ℝ) * (0 - (1 * Real.exp (-t) + (1 + t) * (-Real.exp (-t))))) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub hprod).const_mul (1 / 2 : ℝ)
      refine hd.hasDerivWithinAt.congr_deriv ?_
      dsimp [Z₀, X]; ring
  have huniq : ∀ Z : ℝ → ℝ, IsLimitingMeanTrait m X 0 Z → ∀ t ≥ 0, Z t = Z₀ t := by
    intro Z hZ t ht
    have hlip : ∀ (T : ℝ), 0 ≤ T → ∀ (R : ℝ), 0 < R → ∃ K : ℝ≥0, ∀ s ∈ Icc 0 T,
        LipschitzOnWith K (fun x ↦ deriv (fun y ↦ m y s) x) (Metric.closedBall 0 R) :=
      fun T _ R hR ↦ lipschitzOnWith_deriv_mortality_of_polyGrowth hreg hpoly
        (zero_le_one : (0 : ℝ) ≤ 1) (fun s _ ↦ by rw [hm_d2 s 0, abs_one]) hR
    have hXcont : ContinuousOn X (Ici 0) := by dsimp [X]; fun_prop
    exact (isLimitingMeanTrait_iff_isApproxMeanTrait.mp hZ).eq_on_Ici
      (isLimitingMeanTrait_iff_isApproxMeanTrait.mp hZ₀_sol) hXcont hlip t ht
  have hinit_all : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ (n : ℝ → ℝ → ℝ),
      (∀ x, n x 0 = approxGaussianDens ε 0 x) →
      HasBoundedInitialMass 1 1 n ∧
      HasInitialMeanNearLimit 2 0 0 ε (traitDist n) ∧
      (∃ C₂ ≥ 0, IsInitiallyConcentrated ε 2 5 1
        ((2 : ℝ) ^ 3 * gaussianEvenMoment 3) C₂ 1 2 3 m (traitDist n)) ∧
      HasControlledOptimumDrift ε 1 1 X := by
    intro ε hε n hn0
    have hpop0 : popSize n 0 = 1 := by
      rw [popSize_apply]
      have hfn : (fun y ↦ n y 0) = approxGaussianDens ε 0 := funext hn0
      rw [hfn, integral_approxGaussianDens_eq_one hε.1 0]
    have hq0 : ∀ x, traitDist n x 0 = approxGaussianDens ε 0 x := fun x ↦ by
      rw [traitDist_apply, hn0 x, hpop0, div_one]
    have hX_deriv : ∀ s : ℝ, HasDerivAt X ((1 / 2 : ℝ) * Real.exp (-s)) s := fun s ↦ by
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_id s).neg.exp
      refine (((hasDerivAt_const s (1 : ℝ)).fun_sub hexp).const_mul (1 / 2 : ℝ)).congr_deriv ?_
      ring
    refine ⟨hasBoundedInitialMass_iff.mpr ⟨one_pos, hpop0.ge, hpop0.le⟩, ?_, ?_, ?_⟩
    · rw [hasInitialMeanNearLimit_iff]
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      rw [meanTrait_of_approxGaussianDens hε.1 hq0, sub_zero, abs_zero, zero_mul]
    · refine isInitiallyConcentrated_approxGaussianDens hε.1 (by norm_num) one_pos
        ⟨by norm_num, by norm_num⟩ (fun t _ x hx ↦ ?_) hq0
      have hx2 : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
      dsimp [m]; norm_num; linarith
    · rw [hasControlledOptimumDrift_iff]
      refine ⟨one_pos, by simp [X], by dsimp [X]; fun_prop, fun t ht ↦ ?_⟩
      have hmono :
          (∫ s in (0 : ℝ)..t, |deriv X s| * Real.exp (-(1 / ε ^ 2) * (t - s))) ≤
            ∫ s in (0 : ℝ)..t, (1 / 2 : ℝ) * Real.exp (-(1 / ε ^ 2) * (t - s)) := by
        refine intervalIntegral.integral_mono_on ht ?_ ?_ fun s hs ↦ ?_
        · refine Continuous.intervalIntegrable ?_ 0 t
          have hdx : deriv X = fun u ↦ (1 / 2 : ℝ) * Real.exp (-u) :=
            funext fun u ↦ (hX_deriv u).deriv
          rw [hdx]
          fun_prop
        · exact Continuous.intervalIntegrable (by fun_prop) 0 t
        · rw [(hX_deriv s).deriv, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
            abs_of_pos (Real.exp_pos (-s))]
          have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      have hF : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ ε ^ 2 * Real.exp (-(1 / ε ^ 2) * (t - u)))
          (Real.exp (-(1 / ε ^ 2) * (t - s))) s := fun s ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ -(1 / ε ^ 2) * (t - u)) (1 / ε ^ 2) s := by
          refine ((((hasDerivAt_id s).const_mul (1 / ε ^ 2)).add_const
            (-(1 / ε ^ 2) * t)).congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ by dsimp only [id_eq]; ring)).congr_deriv ?_
          ring
        refine ((hlin.exp).const_mul (ε ^ 2)).congr_deriv ?_
        have hεne : ε ≠ 0 := hε.1.ne'
        field_simp [hεne]
      have hint_eq :
          (∫ s in (0 : ℝ)..t, Real.exp (-(1 / ε ^ 2) * (t - s))) =
            ε ^ 2 * (1 - Real.exp (-(1 / ε ^ 2) * t)) := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
          (Continuous.intervalIntegrable (by fun_prop) 0 t)
        rw [hftc]
        simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
        ring
      rw [intervalIntegral.integral_const_mul, hint_eq] at hmono
      have hexp_pos : 0 < Real.exp (-(1 / ε ^ 2) * t) := Real.exp_pos _
      have hε2_le : ε ^ 2 ≤ ε := by nlinarith [hε.1, hε.2]
      calc (∫ s in (0 : ℝ)..t, |deriv X s| * Real.exp (-(1 / ε ^ 2) * (t - s)))
          ≤ (1 / 2 : ℝ) * (ε ^ 2 * (1 - Real.exp (-(1 / ε ^ 2) * t))) := hmono
        _ ≤ (1 / 2 : ℝ) * ε ^ 2 := by nlinarith [sq_nonneg ε]
        _ ≤ (1 / 2 : ℝ) * ε := by linarith
        _ < ε * 1 := by linarith [hε.1]
  refine ⟨hreg, hnn, hconv, hbirth, hpoly, hlag, hZ₀_sol, huniq, hinit_all, fun t ht ↦ ?_⟩
  have h1 : (1 + t) * Real.exp (-t) < 3 / 7 := by
    have := exp_neg_self_add_one_bound ht
    rw [add_comm 1 t]
    linarith [exp_neg_two_lt_one_seventh]
  have h2 : t * Real.exp (-t) < 2 / 7 := by
    have := exp_neg_self_mul_bound ht
    linarith [exp_neg_two_lt_one_seventh]
  have hZ_lb : (2 / 7 : ℝ) < Z₀ t := by dsimp [Z₀]; linarith
  have hlag_ub : |Z₀ t - X t| < 1 / 7 := by
    have hdiff : Z₀ t - X t = -(1 / 2 : ℝ) * (t * Real.exp (-t)) := by dsimp [Z₀, X]; ring
    rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
    linarith
  have hZ2 : (4 / 49 : ℝ) ≤ Z₀ t ^ 2 := by nlinarith
  have hL2 : (Z₀ t - X t) ^ 2 ≤ 1 / 49 := by
    have := sq_abs (Z₀ t - X t)
    nlinarith [abs_nonneg (Z₀ t - X t)]
  have hgap : (3 / 98 : ℝ) ≤ (1 / 2 : ℝ) * (Z₀ t ^ 2 - (Z₀ t - X t) ^ 2) := by linarith
  have heq : (r t - m (Z₀ t - X t) t) / 1 - (r t - m (Z₀ t) t) / 1 =
      (1 / 2 : ℝ) * (Z₀ t ^ 2 - (Z₀ t - X t) ^ 2) := by dsimp [r, m]; ring
  rw [heq]
  exact le_trans (by norm_num) (hgap.trans (le_abs_self _))

/-- Without `HasUniformLagMargin`, hypotheses `HasMortalityRegularity`, `IsMortalityNonneg`,
`IsMortalityLocallyConvex`, `IsBirthDominating`, `HasThirdDerivPolyGrowth`, and
`HasControlledOptimumDrift` do not prevent the limiting mean-trait lag `|Z₀(t) - X(t)|` from
escaping `(-L, L)`. -/
theorem counterexample_lag_escapes_without_H9 :
    let m : ℝ → ℝ → ℝ := fun x _ ↦ (1 / 2 : ℝ) * x ^ 2
    let X : ℝ → ℝ := fun t ↦ 10 * t
    let r : ℝ → ℝ := fun _ ↦ 10
    let Z₀ : ℝ → ℝ := fun t ↦ 10 * t - 10 * (1 - Real.exp (-t))
    HasMortalityRegularity m ∧
    IsMortalityNonneg m ∧
    IsMortalityLocallyConvex 1 1 m ∧
    IsBirthDominating 1 2 r m ∧
    HasThirdDerivPolyGrowth 2 1 m ∧
    IsLimitingMeanTrait m X 0 Z₀ ∧
    (∀ ε ∈ Ioo (0 : ℝ) (1 / 20), HasControlledOptimumDrift ε 1 1 X) ∧
    (1 < |Z₀ 1 - X 1|) := by
  intro m X r Z₀
  have hm_deriv : ∀ t x, deriv (fun y ↦ m y t) x = x := fun t x ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))
    exact hd.deriv
  have hm_d2 : ∀ t x, iteratedDeriv 2 (fun y ↦ m y t) x = 1 := fun t x ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv (fun y ↦ m y t) = id := funext (hm_deriv t)
    rw [hfun]; exact (hasDerivAt_id x).deriv
  have hm_d3 : ∀ t x, iteratedDeriv 3 (fun y ↦ m y t) x = 0 := fun t x ↦ by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ (n := 2)]
    have hfun : iteratedDeriv 2 (fun y ↦ m y t) = fun _ ↦ (1 : ℝ) := funext (hm_d2 t)
    rw [hfun]; exact (hasDerivAt_const x (1 : ℝ)).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasMortalityRegularity_iff]
    refine ⟨fun _ _ ↦ by dsimp [m]; fun_prop,
      (continuous_const.mul (continuous_fst.pow 2)).continuousOn, ?_⟩
    have hfun : (fun p : ℝ × ℝ ↦ deriv (fun x ↦ m x p.2) p.1) = fun p ↦ p.1 := by
      ext p; exact hm_deriv p.2 p.1
    rw [hfun]; exact continuous_fst.continuousOn
  · rw [isMortalityNonneg_iff]
    refine ⟨fun x _ _ ↦ by dsimp [m]; positivity, fun t _ ↦ ?_⟩
    refine le_antisymm ?_ (le_csInf ⟨m 0 t, 0, rfl⟩ fun _ ⟨x, hx⟩ ↦ by
      rw [← hx]; dsimp [m]; positivity)
    exact csInf_le ⟨0, fun _ ⟨x, hx⟩ ↦ by rw [← hx]; dsimp [m]; positivity⟩ ⟨0, by simp [m]⟩
  · rw [isMortalityLocallyConvex_iff]
    exact ⟨one_pos, one_pos, fun t _ ↦ hm_deriv t 0, fun t _ x _ ↦ by rw [hm_d2 t x]⟩
  · rw [isBirthDominating_iff]
    refine ⟨two_pos, continuousOn_const, fun t _ x hx ↦ ?_, fun _ _ ↦ by norm_num⟩
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    dsimp [m]; linarith
  · rw [hasThirdDerivPolyGrowth_iff]
    refine ⟨one_lt_two, one_pos, fun t _ x ↦ ?_⟩
    rw [hm_d3 t x, abs_zero]; positivity
  · rw [isLimitingMeanTrait_iff]
    refine ⟨by simp [Z₀], (by dsimp [Z₀]; fun_prop : Continuous Z₀).continuousOn, fun t _ ↦ ?_⟩
    rw [hm_deriv t (Z₀ t - X t)]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hd : HasDerivAt Z₀ (10 - 10 * (0 - (-Real.exp (-t)))) t := by
      refine ((((hasDerivAt_id t).const_mul 10).fun_sub
        (((hasDerivAt_const t (1 : ℝ)).fun_sub hexp).const_mul 10)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by dsimp [Z₀, id_eq])).congr_deriv ?_
      ring
    refine hd.hasDerivWithinAt.congr_deriv ?_
    dsimp [Z₀, X]; ring
  · intro ε hε
    rw [hasControlledOptimumDrift_iff]
    refine ⟨one_pos, by simp [X], by dsimp [X]; fun_prop, fun t ht ↦ ?_⟩
    have hX_deriv : ∀ s : ℝ, deriv X s = 10 := fun s ↦ by
      simp [X]
    have hint_eq :
        (∫ s in (0 : ℝ)..t, |deriv X s| * Real.exp (-(1 / ε ^ 2) * (t - s))) =
          10 * ε ^ 2 * (1 - Real.exp (-(1 / ε ^ 2) * t)) := by
      have hrew : (fun s ↦ |deriv X s| * Real.exp (-(1 / ε ^ 2) * (t - s))) =
          fun s ↦ 10 * Real.exp (-(1 / ε ^ 2) * (t - s)) := by
        ext s; rw [hX_deriv s]; norm_num
      rw [hrew, intervalIntegral.integral_const_mul]
      have hF : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ ε ^ 2 * Real.exp (-(1 / ε ^ 2) * (t - u)))
          (Real.exp (-(1 / ε ^ 2) * (t - s))) s := fun s ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ -(1 / ε ^ 2) * (t - u)) (1 / ε ^ 2) s := by
          refine ((((hasDerivAt_id s).const_mul (1 / ε ^ 2)).add_const
            (-(1 / ε ^ 2) * t)).congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ by dsimp only [id_eq]; ring)).congr_deriv ?_
          ring
        refine ((hlin.exp).const_mul (ε ^ 2)).congr_deriv ?_
        field_simp [hε.1.ne']
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
      rw [hftc]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
      ring
    rw [hint_eq]
    have hexp_pos : 0 < Real.exp (-(1 / ε ^ 2) * t) := Real.exp_pos _
    have hε2 : 10 * ε ^ 2 < ε := by nlinarith [hε.1, hε.2]
    nlinarith [sq_nonneg ε]
  · have hdiff : Z₀ 1 - X 1 = -10 * (1 - Real.exp (-1)) := by dsimp [Z₀, X]; ring
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    have hpos : 0 ≤ 1 - Real.exp (-1) := by linarith [exp_neg_one_le_three_eighths]
    rw [abs_of_nonneg hpos]
    linarith [exp_neg_one_le_three_eighths]

/-! ### 4. Lemma 2 Discrepancies -/

/-- A one-sided derivative bound `deriv (H ε) t < C_H` fails to yield uniform `O(ε)` tracking
in the fast-timescale logistic comparison: taking `α ε t = 1` and
`H ε t = 1 + Real.exp (-t / ε ^ 3)` with `y ε 0 = 2 = H ε 0` satisfies every one-sided
hypothesis (with `deriv (H ε) t < 0 < 1 = C_H`), yet `|y ε (ε ^ 3) - H ε (ε ^ 3)| > 1 / 4`
for sufficiently small `ε ∈ (0, 1 / 4)`. -/
theorem counterexample_kpp_one_sided_deriv :
    ∃ (α_L α_U H_L H_U C_H C_α K₀ : ℝ) (α H y : ℝ → ℝ → ℝ),
      0 < α_L ∧ α_L < α_U ∧ 0 < H_L ∧ H_L < H_U ∧ 0 < C_H ∧ 0 < C_α ∧ 0 ≤ K₀ ∧
      (∀ ε ∈ Ioo (0 : ℝ) (1 / 4),
        (∀ t ≥ 0, α_L < α ε t ∧ α ε t < α_U ∧ H_L < H ε t ∧ H ε t < H_U ∧
          HasDerivAt (α ε) (deriv (α ε) t) t ∧ deriv (α ε) t < C_α ∧
          HasDerivAt (H ε) (deriv (H ε) t) t ∧ deriv (H ε) t < C_H) ∧
        |y ε 0 - H ε 0| ≤ K₀ * ε ∧
        (∀ t ≥ 0, HasDerivAt (y ε)
          (α ε t * (H ε t - y ε t) * y ε t / ε ^ 2) t)) ∧
      ¬ ∃ C : ℝ, ∀ ε ∈ Ioo (0 : ℝ) (1 / 4), ∀ t ≥ 0, |y ε t - H ε t| ≤ C * ε := by
  let α : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let H : ℝ → ℝ → ℝ := fun ε t ↦ 1 + Real.exp (-t / ε ^ 3)
  let A : ℝ → ℝ → ℝ := fun ε t ↦ ∫ τ in (0 : ℝ)..t, H ε τ
  let J : ℝ → ℝ → ℝ := fun ε t ↦
    Real.exp (-A ε t / ε ^ 2) * (1 / 2 + (ε ^ 2)⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (A ε s / ε ^ 2))
  let y : ℝ → ℝ → ℝ := fun ε t ↦ (J ε t)⁻¹
  have hkpp_props : ∀ {ε : ℝ}, 0 < ε →
      Continuous (H ε) ∧ y ε 0 = 2 ∧
      (∀ t ≥ 0, HasDerivAt (y ε) ((H ε t - y ε t) * y ε t / ε ^ 2) t) := fun {ε} hε ↦ by
    have hε0 : ε ≠ 0 := hε.ne'
    have hH_cont : Continuous (H ε) := by dsimp [H]; fun_prop
    have hA_deriv : ∀ t, HasDerivAt (A ε) (H ε t) t := fun t ↦
      (hH_cont.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hA_cont : Continuous (A ε) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hA_deriv t).continuousAt
    have hJ_pos : ∀ t ≥ 0, 0 < J ε t := fun t ht ↦ by
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (A ε s / ε ^ 2) :=
        intervalIntegral.integral_nonneg ht fun s _ ↦ (Real.exp_pos _).le
      dsimp [J]
      exact mul_pos (Real.exp_pos _) (by positivity)
    have hJ_deriv : ∀ t, HasDerivAt (J ε) ((1 - H ε t * J ε t) / ε ^ 2) t := fun t ↦ by
      have hexp1 : HasDerivAt (fun s ↦ Real.exp (-A ε s / ε ^ 2))
          (Real.exp (-A ε t / ε ^ 2) * (-H ε t / ε ^ 2)) t :=
        ((hA_deriv t).neg.div_const (ε ^ 2)).exp
      have hint2 : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, Real.exp (A ε u / ε ^ 2))
          (Real.exp (A ε t / ε ^ 2)) t :=
        ((Real.continuous_exp.comp (hA_cont.div_const (ε ^ 2))).integral_hasStrictDerivAt 0
          t).hasDerivAt
      have hfac2 : HasDerivAt
          (fun s ↦ 1 / 2 + (ε ^ 2)⁻¹ * ∫ u in (0 : ℝ)..s, Real.exp (A ε u / ε ^ 2))
          ((ε ^ 2)⁻¹ * Real.exp (A ε t / ε ^ 2)) t :=
        ((hint2.const_mul _).const_add _).congr_deriv (by ring)
      refine (hexp1.mul hfac2).congr_deriv ?_
      dsimp [J]
      have hexp_cancel : Real.exp (-A ε t / ε ^ 2) * Real.exp (A ε t / ε ^ 2) = 1 := by
        rw [← Real.exp_add, show -A ε t / ε ^ 2 + A ε t / ε ^ 2 = 0 by ring, Real.exp_zero]
      calc Real.exp (-A ε t / ε ^ 2) * (-H ε t / ε ^ 2) *
            (1 / 2 + (ε ^ 2)⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (A ε s / ε ^ 2)) +
            Real.exp (-A ε t / ε ^ 2) * ((ε ^ 2)⁻¹ * Real.exp (A ε t / ε ^ 2))
          = (ε ^ 2)⁻¹ * (Real.exp (-A ε t / ε ^ 2) * Real.exp (A ε t / ε ^ 2)) -
              H ε t / ε ^ 2 * (Real.exp (-A ε t / ε ^ 2) *
                (1 / 2 + (ε ^ 2)⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (A ε s / ε ^ 2))) := by ring
        _ = (1 - H ε t * (Real.exp (-A ε t / ε ^ 2) *
              (1 / 2 + (ε ^ 2)⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (A ε s / ε ^ 2)))) / ε ^ 2 := by
            rw [hexp_cancel]; field_simp [hε0]
    have hy0 : y ε 0 = 2 := by
      have hJ0 : J ε 0 = 1 / 2 := by simp [J, A]
      dsimp [y]; rw [hJ0]; norm_num
    refine ⟨hH_cont, hy0, fun t ht ↦ ?_⟩
    have hJne : J ε t ≠ 0 := (hJ_pos t ht).ne'
    refine ((hJ_deriv t).inv hJne).congr_deriv ?_
    dsimp [y]; field_simp [hε0, hJne]; ring
  refine ⟨1 / 2, 2, 1 / 2, 5 / 2, 1, 1, 0, α, H, y, by norm_num, by norm_num, by norm_num,
    by norm_num, one_pos, one_pos, le_rfl, ?_, ?_⟩
  · intro ε hε
    obtain ⟨_, hy0, hy_deriv⟩ := hkpp_props hε.1
    refine ⟨fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
    · have hexp_pos : 0 < Real.exp (-t / ε ^ 3) := Real.exp_pos _
      have hexp_le : Real.exp (-t / ε ^ 3) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hε.1.le 3))
      have hHd : HasDerivAt (H ε) (-(1 / ε ^ 3) * Real.exp (-t / ε ^ 3)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -s / ε ^ 3) (-(1 / ε ^ 3)) t := by
          simpa using ((hasDerivAt_id t).neg.div_const (ε ^ 3)).congr_deriv (by ring)
        exact (hlin.exp.const_add 1).congr_deriv (by ring)
      have hαd : HasDerivAt (α ε) 0 t := hasDerivAt_const t 1
      refine ⟨by norm_num [α], by norm_num [α], by linarith, by linarith, ?_, ?_, ?_, ?_⟩
      · simpa [hαd.deriv] using hαd
      · rw [hαd.deriv]; exact one_pos
      · simpa [hHd.deriv] using hHd
      · rw [hHd.deriv]
        have hneg : -(1 / ε ^ 3) * Real.exp (-t / ε ^ 3) < 0 :=
          mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos one_pos (pow_pos hε.1 3))) hexp_pos
        linarith
    · rw [hy0]
      have hH0 : H ε 0 = 2 := by simp [H]; norm_num
      rw [hH0, sub_self, abs_zero, zero_mul]
    · simpa [α] using hy_deriv t ht
  · rintro ⟨C, hC⟩
    let ε : ℝ := min (1 / 8) (1 / (16 * (max C 1)))
    have hmax_pos : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_lt : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hε_mem : ε ∈ Ioo (0 : ℝ) (1 / 4) := ⟨hε_pos, hε_lt⟩
    have hCε : C * ε ≤ 1 / 16 := by
      have h1 : ε ≤ 1 / (16 * (max C 1)) := min_le_right _ _
      have h2 : max C 1 * ε ≤ 1 / 16 := by
        calc max C 1 * ε ≤ max C 1 * (1 / (16 * (max C 1))) :=
              mul_le_mul_of_nonneg_left h1 hmax_pos.le
          _ = 1 / 16 := by field_simp [hmax_pos.ne']
      nlinarith [le_max_left C 1]
    have hε0 : ε ≠ 0 := hε_pos.ne'
    obtain ⟨hH_cont, hy0, hy_deriv⟩ := hkpp_props hε_pos
    let T : ℝ := ε ^ 3
    have hT : 0 < T := by positivity
    have hy_cont : ContinuousOn (y ε) (Icc 0 T) := fun t ht ↦
      (hy_deriv t ht.1).continuousAt.continuousWithinAt
    have hbar : ∀ s ∈ Icc 0 T, 1 ≤ y ε s ∧ y ε s ≤ 2 := fun s hs ↦ by
      have hkpp := kpp_mem_Icc_min_max (α := α ε) (H := H ε) (y := y ε)
        (H_L := 1) (H_U := 2) hT.le one_pos (by linarith [hy0]) hy_cont continuousOn_const
        hH_cont.continuousOn (fun _ _ ↦ by norm_num [α]) (fun u hu ↦ by
          dsimp [H]
          have h1 : 0 < Real.exp (-u / ε ^ 3) := Real.exp_pos _
          have h2 : Real.exp (-u / ε ^ 3) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) hT.le)
          exact ⟨by linarith, by linarith⟩)
        (fun u hu ↦ by simpa [α] using (hy_deriv u hu.1).hasDerivWithinAt) hs
      rw [hy0] at hkpp
      simpa [min_eq_right (by norm_num : (1 : ℝ) ≤ 2), max_eq_left (by norm_num : (2 : ℝ) ≤ 2)]
        using hkpp
    have hmv : (-2 / ε ^ 2) * (T - 0) ≤ y ε T - y ε 0 := by
      refine (convex_Icc 0 T).mul_sub_le_image_sub_of_le_deriv hy_cont
        (fun s hs ↦ (hy_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_) 0 (left_mem_Icc.mpr hT.le) T (right_mem_Icc.mpr hT.le) hT.le
      rw [interior_Icc] at hs
      have hbar_s := hbar s ⟨hs.1.le, hs.2.le⟩
      have hHs : 1 ≤ H ε s := by dsimp [H]; linarith [Real.exp_pos (-s / ε ^ 3)]
      rw [(hy_deriv s hs.1.le).deriv]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
      nlinarith [hbar_s.1, hbar_s.2, hHs]
    have hyT : 2 - 2 * ε ≤ y ε T := by
      have hmul : (-2 / ε ^ 2) * (T - 0) = -2 * ε := by dsimp [T]; field_simp [hε0]; ring
      rw [hmul, hy0] at hmv
      linarith
    have hHT : H ε T ≤ 1 + 3 / 8 := by
      have hdiv : -T / ε ^ 3 = -1 := by dsimp [T]; field_simp [hε0]
      dsimp [H]; rw [hdiv]
      linarith [exp_neg_one_le_three_eighths]
    have hgap : (1 / 4 : ℝ) < |y ε T - H ε T| := by
      have hε_le : ε ≤ 1 / 8 := min_le_left _ _
      have hpos_diff : 1 / 4 < y ε T - H ε T := by linarith
      exact hpos_diff.trans_le (le_abs_self _)
    linarith [hC ε hε_mem T hT.le]

/-- Omission of the factor `α_L` in the fast-timescale logistic derivative decay bound makes the
estimate false: for constant `α ε = 1 / 8` and `H ε = 1` (`H_L = 1 / 2`), the exact logistic
solution with `y ε 0 = 1 - ε` has derivative `≥ (1 / 32) * (Real.sqrt ε)⁻¹` at
`tε = 4 * ε ^ 2 * Real.log (1 / ε)`, while `Real.exp (-(H_L / (2 * ε ^ 2)) * tε) = ε`. -/
theorem counterexample_kpp_decay_exponent :
    ∃ (α_L α_U H_L H_U C_H C_α K₀ : ℝ) (α H y : ℝ → ℝ → ℝ),
      0 < α_L ∧ α_L < α_U ∧ 0 < H_L ∧ H_L < H_U ∧ 0 < C_H ∧ 0 < C_α ∧ 0 ≤ K₀ ∧
      (∀ ε ∈ Ioc (0 : ℝ) (1 / 2),
        (∀ t ≥ 0, α_L < α ε t ∧ α ε t < α_U ∧ H_L < H ε t ∧ H ε t < H_U ∧
          HasDerivAt (α ε) (deriv (α ε) t) t ∧ |deriv (α ε) t| < C_α ∧
          HasDerivAt (H ε) (deriv (H ε) t) t ∧ |deriv (H ε) t| < C_H) ∧
        |y ε 0 - H ε 0| ≤ K₀ * ε ∧
        (∀ t ≥ 0, HasDerivAt (y ε)
          (α ε t * (H ε t - y ε t) * y ε t / ε ^ 2) t)) ∧
      ¬ ∃ C₁ C₂ : ℝ, ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∀ t ≥ 0,
        deriv (y ε) t ≤ C₁ + C₂ * ε⁻¹ * Real.exp (-(H_L / (2 * ε ^ 2)) * t) := by
  let α : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 8
  let H : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let y : ℝ → ℝ → ℝ := fun ε t ↦ (1 + (ε / (1 - ε)) * Real.exp (-(1 / 8 : ℝ) * t / ε ^ 2))⁻¹
  refine ⟨1 / 16, 1 / 4, 1 / 2, 2, 1, 1, 1, α, H, y, by norm_num, by norm_num, by norm_num,
    by norm_num, one_pos, one_pos, one_pos.le, ?_, ?_⟩
  · intro ε hε
    have hε0 : ε ≠ 0 := hε.1.ne'
    have h1ε : 0 < 1 - ε := by linarith [hε.2]
    have hden_pos : ∀ t : ℝ, 0 < 1 + (ε / (1 - ε)) * Real.exp (-(1 / 8 : ℝ) * t / ε ^ 2) := by
      intro t
      have := mul_nonneg (div_nonneg hε.1.le h1ε.le)
        (Real.exp_pos (-(1 / 8 : ℝ) * t / ε ^ 2)).le
      linarith
    refine ⟨fun t _ ↦ ?_, ?_, fun t _ ↦ ?_⟩
    · have hαd : HasDerivAt (α ε) 0 t := hasDerivAt_const t (1 / 8)
      have hHd : HasDerivAt (H ε) 0 t := hasDerivAt_const t 1
      refine ⟨by norm_num [α], by norm_num [α], by norm_num [H], by norm_num [H],
        by simpa [hαd.deriv] using hαd, by rw [hαd.deriv]; norm_num,
        by simpa [hHd.deriv] using hHd, by rw [hHd.deriv]; norm_num⟩
    · have hy0 : y ε 0 = 1 - ε := by
        dsimp [y]; simp only [mul_zero, zero_div, Real.exp_zero, mul_one]
        field_simp [h1ε.ne']; ring
      dsimp [H]; rw [hy0, show 1 - ε - 1 = -ε by ring, abs_neg, abs_of_pos hε.1, one_mul]
    · have hden_d : HasDerivAt
          (fun s ↦ 1 + (ε / (1 - ε)) * Real.exp (-(1 / 8 : ℝ) * s / ε ^ 2))
          ((ε / (1 - ε)) * (Real.exp (-(1 / 8 : ℝ) * t / ε ^ 2) * (-(1 / 8 : ℝ) / ε ^ 2))) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -(1 / 8 : ℝ) * s / ε ^ 2) (-(1 / 8 : ℝ) / ε ^ 2) t := by
          simpa using ((hasDerivAt_id t).const_mul (-(1 / 8 : ℝ))).div_const (ε ^ 2)
        exact ((hlin.exp.const_mul (ε / (1 - ε))).const_add 1).congr_deriv (by ring)
      have hden_ne := (hden_pos t).ne'
      refine (hden_d.inv hden_ne).congr_deriv ?_
      dsimp [y, α, H]
      set E : ℝ := Real.exp (-(1 / 8 : ℝ) * t / ε ^ 2)
      set D : ℝ := 1 + (ε / (1 - ε)) * E
      have hD_ne : D ≠ 0 := hden_ne
      have hE_eq :
          (ε / (1 - ε)) * (E * (-(1 / 8 : ℝ) / ε ^ 2)) =
            (D - 1) * (-(1 / 8 : ℝ) / ε ^ 2) := by
        dsimp [D]; ring
      rw [hE_eq]
      field_simp [hε0, hD_ne]
  · rintro ⟨C₁, C₂, hbd⟩
    let M : ℝ := max (|C₁ + C₂| + 1) 1
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
    let ε : ℝ := min (1 / 2) ((64 * M) ^ 2)⁻¹
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_le : ε ≤ 1 / 2 := min_le_left _ _
    have hε_mem : ε ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hε_pos, hε_le⟩
    have hε0 : ε ≠ 0 := hε_pos.ne'
    have h1ε : 0 < 1 - ε := by linarith
    have hinv_sqrt : 32 * M ≤ (Real.sqrt ε)⁻¹ := by
      have hε_ub : ε ≤ ((64 * M) ^ 2)⁻¹ := min_le_right _ _
      have hε_ub' : ε ≤ (64 * M)⁻¹ ^ 2 := by rw [inv_pow]; exact hε_ub
      have hsqrt_le : Real.sqrt ε ≤ (64 * M)⁻¹ := by
        calc Real.sqrt ε ≤ Real.sqrt ((64 * M)⁻¹ ^ 2) := Real.sqrt_le_sqrt hε_ub'
          _ = (64 * M)⁻¹ := Real.sqrt_sq (by positivity)
      have hinv : 64 * M ≤ (Real.sqrt ε)⁻¹ :=
        le_inv_of_le_inv₀ (Real.sqrt_pos.mpr hε_pos) (by simpa using hsqrt_le)
      linarith
    let tε : ℝ := 4 * ε ^ 2 * Real.log (1 / ε)
    have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε_pos]; linarith)
    have htε_nn : 0 ≤ tε := by positivity
    have hexp_half : Real.exp (-(1 / 8 : ℝ) * tε / ε ^ 2) = Real.sqrt ε := by
      have hpow : -(1 / 8 : ℝ) * tε / ε ^ 2 = Real.log ε * (1 / 2 : ℝ) := by
        dsimp [tε]
        rw [Real.log_div one_ne_zero hε0, Real.log_one, zero_sub]
        field_simp [hε0]
        ring
      rw [hpow, ← Real.rpow_def_of_pos hε_pos, Real.sqrt_eq_rpow]
    have hexp_full : Real.exp (-((1 / 2 : ℝ) / (2 * ε ^ 2)) * tε) = ε := by
      have hpow : -((1 / 2 : ℝ) / (2 * ε ^ 2)) * tε = Real.log ε := by
        dsimp [tε]
        rw [Real.log_div one_ne_zero hε0, Real.log_one, zero_sub]
        field_simp [hε0]
        ring
      rw [hpow, Real.exp_log hε_pos]
    have hden_pos : 0 < 1 + (ε / (1 - ε)) * Real.exp (-(1 / 8 : ℝ) * tε / ε ^ 2) := by
      have := mul_nonneg (div_nonneg hε_pos.le h1ε.le)
        (Real.exp_pos (-(1 / 8 : ℝ) * tε / ε ^ 2)).le
      linarith
    have hden_d : HasDerivAt
        (fun s ↦ 1 + (ε / (1 - ε)) * Real.exp (-(1 / 8 : ℝ) * s / ε ^ 2))
        ((ε / (1 - ε)) * (Real.exp (-(1 / 8 : ℝ) * tε / ε ^ 2) * (-(1 / 8 : ℝ) / ε ^ 2))) tε := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(1 / 8 : ℝ) * s / ε ^ 2) (-(1 / 8 : ℝ) / ε ^ 2) tε := by
        simpa using ((hasDerivAt_id tε).const_mul (-(1 / 8 : ℝ))).div_const (ε ^ 2)
      exact ((hlin.exp.const_mul (ε / (1 - ε))).const_add 1).congr_deriv (by ring)
    have hy_deriv : HasDerivAt (y ε) ((1 / 8 : ℝ) * (1 - y ε tε) * y ε tε / ε ^ 2) tε := by
      refine (hden_d.inv hden_pos.ne').congr_deriv ?_
      dsimp [y]
      set E : ℝ := Real.exp (-(1 / 8 : ℝ) * tε / ε ^ 2)
      set D : ℝ := 1 + (ε / (1 - ε)) * E
      have hD_ne : D ≠ 0 := hden_pos.ne'
      have hE_eq :
          (ε / (1 - ε)) * (E * (-(1 / 8 : ℝ) / ε ^ 2)) =
            (D - 1) * (-(1 / 8 : ℝ) / ε ^ 2) := by
        dsimp [D]; ring
      rw [hE_eq]
      field_simp [hε0, hD_ne]
    have hterm_le : (ε / (1 - ε)) * Real.sqrt ε ≤ 1 := by
      have hfrac : ε / (1 - ε) ≤ 1 := (div_le_one h1ε).mpr (by linarith)
      have hsqrt_le : Real.sqrt ε ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg ε]
    have hy_val : y ε tε = (1 + (ε / (1 - ε)) * Real.sqrt ε)⁻¹ := by
      dsimp [y]; rw [hexp_half]
    have hy_ge : (1 / 2 : ℝ) ≤ y ε tε := by
      rw [hy_val]
      exact (le_inv_comm₀ (by positivity) (by positivity)).mpr (by linarith)
    have h1my_ge : (ε * Real.sqrt ε) / 2 ≤ 1 - y ε tε := by
      rw [hy_val]
      have hdenom_pos : 0 < 1 + (ε / (1 - ε)) * Real.sqrt ε := by
        linarith [mul_nonneg (div_nonneg hε_pos.le h1ε.le) (Real.sqrt_nonneg ε)]
      have heq : 1 - (1 + (ε / (1 - ε)) * Real.sqrt ε)⁻¹ =
          ((ε / (1 - ε)) * Real.sqrt ε) / (1 + (ε / (1 - ε)) * Real.sqrt ε) := by
        field_simp [hdenom_pos.ne']; ring
      rw [heq]
      have hnum : ε * Real.sqrt ε ≤ (ε / (1 - ε)) * Real.sqrt ε := by
        have hle_div : ε ≤ ε / (1 - ε) := le_div_self hε_pos.le h1ε (by linarith)
        exact mul_le_mul_of_nonneg_right hle_div (Real.sqrt_nonneg ε)
      exact div_le_div₀ (by positivity) hnum hdenom_pos (by linarith)
    have hderiv_lb : (1 / 32 : ℝ) * (Real.sqrt ε)⁻¹ ≤ deriv (y ε) tε := by
      rw [hy_deriv.deriv]
      have hprod : (ε * Real.sqrt ε / 2) * (1 / 2) ≤ (1 - y ε tε) * y ε tε :=
        mul_le_mul h1my_ge hy_ge (by positivity)
          (by linarith [hy_ge, mul_nonneg hε_pos.le (Real.sqrt_nonneg ε)])
      have hdiv : (1 / 8 : ℝ) * ((ε * Real.sqrt ε / 2) * (1 / 2)) / ε ^ 2 ≤
          (1 / 8 : ℝ) * (1 - y ε tε) * y ε tε / ε ^ 2 := by
        rw [mul_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by positivity))
          (sq_nonneg ε)
      have hsqrt_eq : (1 / 8 : ℝ) * ((ε * Real.sqrt ε / 2) * (1 / 2)) / ε ^ 2 =
          (1 / 32 : ℝ) * (Real.sqrt ε)⁻¹ := by
        have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
        have hsne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε_pos).ne'
        calc (1 / 8 : ℝ) * ((ε * Real.sqrt ε / 2) * (1 / 2)) / ε ^ 2
            = (Real.sqrt ε) / (32 * (Real.sqrt ε * Real.sqrt ε)) := by
              rw [hsq]; field_simp [hε0]; ring
          _ = (1 / 32 : ℝ) * (Real.sqrt ε)⁻¹ := by field_simp [hsne]
      linarith
    have hbd_eval := hbd ε hε_mem tε htε_nn
    rw [hexp_full] at hbd_eval
    have hrhs_eq : C₁ + C₂ * ε⁻¹ * ε = C₁ + C₂ := by field_simp [hε0]
    rw [hrhs_eq] at hbd_eval
    have hM_gt : C₁ + C₂ < M :=
      lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    linarith

/-! ### 5. Predator-Prey `G(x, I)` Squared-`F` Mismatch and `(A2)` Stability Failure -/

/-- Exact stationary Gaussian predator-prey solution showing that `preyGrowthRate` vanishes at
the true equilibrium `I = 1` whereas the literal squared-`F` expression `literalPreyGrowthRate`
is strictly nonzero (`3 / 16` at `r₁ = 5 / 4` and `-1 / 16 ≠ -1 / 4` at `r₁ = 1`). -/
theorem counterexample_literal_preyGrowthRate_mismatch :
    let f : ℝ → ℝ := fun _ ↦ 1
    let δ : ℝ → ℝ := fun _ ↦ 0
    (∀ ε : ℝ, 0 < ε →
      let n : ℝ → ℝ → ℝ := fun x _ ↦ approxGaussianDens ε 0 x
      IsPredatorPreySolution ε (5 / 4) 1 1 f δ (approxGaussianDens ε 0) n ∧
      (∀ t ≥ 0, popSize n t = 1 ∧ meanTrait (traitDist n) t = 0) ∧
      preyGrowthRate f δ (5 / 4) 1 1 0 1 = 0 ∧
      literalPreyGrowthRate f δ (5 / 4) 1 1 0 1 = 3 / 16 ∧
      literalPreyGrowthRate f δ (5 / 4) 1 1 0 1 ≠ preyGrowthRate f δ (5 / 4) 1 1 0 1) ∧
    (predationFactor f 1 0 1 (f 0) = 1 / 4 ∧
      preyGrowthRate f δ 1 1 1 0 1 = -1 / 4 ∧
      literalPreyGrowthRate f δ 1 1 1 0 1 = -1 / 16 ∧
      literalPreyGrowthRate f δ 1 1 1 0 1 ≠ preyGrowthRate f δ 1 1 1 0 1) := by
  intro f δ
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · dsimp only
    let n : ℝ → ℝ → ℝ := fun x _ ↦ approxGaussianDens ε 0 x
    have hpop : ∀ t, popSize n t = 1 := fun t ↦ by
      rw [popSize_apply]
      exact integral_approxGaussianDens_eq_one hε 0
    have hq : ∀ t x, traitDist n x t = approxGaussianDens ε 0 x := fun t x ↦ by
      rw [traitDist_apply, hpop t, div_one]
    have hfavg : ∀ t, traitAverage f (traitDist n) t = 1 := fun t ↦ by
      rw [traitAverage_apply]
      have heq : (fun y ↦ traitDist n y t * f y) = approxGaussianDens ε 0 := funext fun y ↦ by
        rw [hq t y]; dsimp [f]; ring
      rw [heq, integral_approxGaussianDens_eq_one hε 0]
    have hsol : IsPredatorPreySolution ε (5 / 4) 1 1 f δ (approxGaussianDens ε 0) n := by
      rw [isPredatorPreySolution_iff]
      refine ⟨hε, fun x _ _ ↦ approxGaussianDens_nonneg ε 0 x,
        fun t _ ↦ by rw [hpop t]; exact zero_lt_one,
        fun _ _ ↦ continuous_approxGaussianDens ε 0,
        ((continuous_approxGaussianDens ε 0).comp continuous_fst).continuousOn,
        fun _ ↦ rfl, ?_, fun x t _ ↦ ?_⟩
      · obtain ⟨C, hC, htail⟩ := approxGaussianDens_le_mul_exp_neg_abs hε 0 one_pos
        exact ⟨1, zero_lt_one, fun _ _ ↦ ⟨C, hC, fun _ _ x ↦ htail x⟩⟩
      · have hinf : infinitesimalOp ε (fun y ↦ n y t) x = approxGaussianDens ε 0 x := by
          rw [infinitesimalOp_apply, integral_approxGaussianDens_eq_one hε 0, inv_one, one_mul]
          exact reproductionOp_approxGaussianDens hε 0 x
        have hmort : predatorPreyMortality f δ 1 n x t = 1 / 4 := by
          rw [predatorPreyMortality_apply, hpop t, hfavg t, predationFactor_apply]
          dsimp [f, δ]; norm_num
        rw [hinf, hmort, hpop t]
        have hzero : ((5 / 4 : ℝ) * approxGaussianDens ε 0 x -
            (1 / 4 + 1 * 1) * approxGaussianDens ε 0 x) / ε ^ 2 = 0 := by ring
        rw [hzero]
        exact hasDerivWithinAt_const t (Ici 0) (approxGaussianDens ε 0 x)
    refine ⟨hsol, fun t _ ↦ ⟨hpop t, meanTrait_of_approxGaussianDens hε (hq t)⟩, ?_, ?_, ?_⟩
    · rw [preyGrowthRate_apply, predationFactor_apply]; dsimp [f, δ]; norm_num
    · rw [literalPreyGrowthRate_apply, predationFactor_apply]; dsimp [f, δ]; norm_num
    · rw [preyGrowthRate_apply, literalPreyGrowthRate_apply, predationFactor_apply]
      dsimp [f, δ]; norm_num
  · refine ⟨by rw [predationFactor_apply]; dsimp [f]; norm_num,
      by rw [preyGrowthRate_apply, predationFactor_apply]; dsimp [f, δ]; norm_num,
      by rw [literalPreyGrowthRate_apply, predationFactor_apply]; dsimp [f, δ]; norm_num,
      by rw [preyGrowthRate_apply, literalPreyGrowthRate_apply, predationFactor_apply]
         dsimp [f, δ]; norm_num⟩

private lemma abs_arctan_le_abs (y : ℝ) : |Real.arctan y| ≤ |y| := by
  have hd : Differentiable ℝ Real.arctan := fun x ↦ (Real.hasDerivAt_arctan x).differentiableAt
  have hmv := (convex_uIcc (0 : ℝ) y).norm_image_sub_le_of_norm_deriv_le (C := 1)
    (fun x _ ↦ hd x) (fun x _ ↦ by
      rw [Real.norm_eq_abs, (Real.hasDerivAt_arctan x).deriv, abs_div, abs_one,
        abs_of_pos (by positivity : 0 < 1 + x ^ 2)]
      exact div_le_one_of_le₀ (by linarith [sq_nonneg x]) (by positivity))
    left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using hmv

private lemma cubic_factor_ineq {u : ℝ} (hu : 0 ≤ u) :
    (u - 1) / (1 + u) ^ 3 ≤ 1 / 27 := by
  rw [div_le_iff₀ (by positivity)]
  have hpoly : (1 + u) ^ 3 - 27 * (u - 1) = (u - 2) ^ 2 * (u + 7) := by ring
  nlinarith [sq_nonneg (u - 2)]

/-- Box/diagonal spatial convexity `∂_{xx} F(x, I(x), f(x)) - δ''(x) ≥ A₀ > 0` alone does not
imply asymptotic stability of the evolutionary equilibrium `x_star` under
`HasPredatorPreyRateRegularity` and `HasPredatorPreyEquilibrium`: on the explicit `C³`
predator-prey system below satisfying both spatial convexity bounds around `x_star = 0`
(`I_fn 0 = 1`), the total derivative satisfies `deriv Φ 0 = -47 / 125 - 1536 / 14125 < 0`, so
`-Φ(x) > 0` repels trajectories away from `0` on `(0, η)`. -/
theorem counterexample_A2_unstable_equilibrium :
    ∃ (f δ : ℝ → ℝ) (r₁ κ₁ h κ_star x_star L₁ L₂ L₃ G_star I_L I_U A₀ : ℝ) (I_fn : ℝ → ℝ),
      HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ ∧
      HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn ∧
      0 < L₂ ∧ 0 < L₃ ∧ 0 < A₀ ∧
      (∀ x ∈ Ioo (x_star - L₁) (x_star + L₁), ∀ I, |I - I_fn x_star| < L₂ →
        ∀ C, |C - f x_star| < L₃ →
          A₀ ≤ iteratedDeriv 2 (fun y ↦ predationFactor f h y I C - δ y) x) ∧
      (∀ x ∈ Ioo (x_star - L₁) (x_star + L₁),
        A₀ ≤ iteratedDeriv 2 (fun y ↦ predationFactor f h y (I_fn x) (f x) - δ y) x) ∧
      deriv (fun x ↦ deriv (fun z ↦ predationFactor f h z (I_fn x) (f x) - δ z) x * I_fn x)
        x_star < 0 ∧
      ∃ η > 0, ∀ x ∈ Ioo x_star (x_star + η),
        0 < -(deriv (fun z ↦ predationFactor f h z (I_fn x) (f x) - δ z) x * I_fn x) := by
  let f : ℝ → ℝ := fun x ↦ 2 + Real.arctan (4 * x) + (1 / 20 : ℝ) * x ^ 2
  let δ : ℝ → ℝ := fun x ↦ (8 / 25 : ℝ) * Real.arctan x
  let r₁ : ℝ := 29 / 25
  let κ₁ : ℝ := 1
  let h : ℝ := 2
  let κ_star : ℝ := 1 / 3
  have hf_d1 : ∀ x, HasDerivAt f (4 / (1 + 16 * x ^ 2) + (1 / 10 : ℝ) * x) x := fun x ↦ by
    have h4 : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 x := by
      simpa using (hasDerivAt_id x).const_mul 4
    have hat : HasDerivAt (fun y : ℝ ↦ Real.arctan (4 * y)) (4 / (1 + 16 * x ^ 2)) x := by
      refine ((Real.hasDerivAt_arctan (4 * x)).comp x h4).congr_deriv ?_
      ring
    have hq : HasDerivAt (fun y : ℝ ↦ (1 / 20 : ℝ) * y ^ 2) ((1 / 10 : ℝ) * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (1 / 20 : ℝ)).congr_deriv (by ring)
    exact (hat.const_add 2).add hq
  have hf_d2 : ∀ x, HasDerivAt (deriv f) (-128 * x / (1 + 16 * x ^ 2) ^ 2 + 1 / 10) x :=
    fun x ↦ by
      have hf'eq : deriv f = fun y ↦ 4 / (1 + 16 * y ^ 2) + (1 / 10 : ℝ) * y :=
        funext fun y ↦ (hf_d1 y).deriv
      rw [hf'eq]
      have hden_pos : 0 < 1 + 16 * x ^ 2 := by positivity
      have hden : HasDerivAt (fun y : ℝ ↦ 1 + 16 * y ^ 2) (32 * x) x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul 16).const_add 1 |>.congr_deriv (by ring)
      have h1 : HasDerivAt (fun y : ℝ ↦ 4 / (1 + 16 * y ^ 2))
          (-128 * x / (1 + 16 * x ^ 2) ^ 2) x := by
        refine ((hasDerivAt_const x (4 : ℝ)).div hden hden_pos.ne').congr_deriv ?_
        field_simp [hden_pos.ne']; ring
      have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 10 : ℝ) * y) (1 / 10) x := by
        simpa using (hasDerivAt_id x).const_mul (1 / 10 : ℝ)
      exact h1.add h2
  have hδ_d1 : ∀ x, HasDerivAt δ ((8 / 25 : ℝ) / (1 + x ^ 2)) x := fun x ↦ by
    refine ((Real.hasDerivAt_arctan x).const_mul (8 / 25 : ℝ)).congr_deriv ?_
    ring
  have hδ_d2 : ∀ x, HasDerivAt (deriv δ) (-(16 / 25 : ℝ) * x / (1 + x ^ 2) ^ 2) x := fun x ↦ by
    have hδ'eq : deriv δ = fun y ↦ (8 / 25 : ℝ) / (1 + y ^ 2) := funext fun y ↦ (hδ_d1 y).deriv
    rw [hδ'eq]
    have hden_pos : 0 < 1 + x ^ 2 := by positivity
    have hden : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    refine ((hasDerivAt_const x (8 / 25 : ℝ)).div hden hden_pos.ne').congr_deriv ?_
    field_simp [hden_pos.ne']; ring
  have hf_i2 : ∀ x, iteratedDeriv 2 f x = -128 * x / (1 + 16 * x ^ 2) ^ 2 + 1 / 10 := fun x ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hf_d2 x).deriv
  have hδ_i2 : ∀ x, iteratedDeriv 2 δ x = -(16 / 25 : ℝ) * x / (1 + x ^ 2) ^ 2 := fun x ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hδ_d2 x).deriv
  have hf_c3 : ContDiff ℝ 3 f := by
    dsimp [f]
    exact ((contDiff_const.add (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (contDiff_id.pow 2)))
  have hδ_c3 : ContDiff ℝ 3 δ := by
    dsimp [δ]; exact contDiff_const.mul Real.contDiff_arctan
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by
    have h1 : -2 < Real.arctan (4 * x) := by
      linarith [Real.neg_pi_div_two_lt_arctan (4 * x), Real.pi_lt_four]
    dsimp [f]
    linarith [sq_nonneg x]
  have hκ_lb : ∀ x, κ_star ≤ κ₁ - δ x := fun x ↦ by
    have h1 : Real.arctan x < 2 := by linarith [Real.arctan_lt_pi_div_two x, Real.pi_lt_four]
    dsimp [κ_star, κ₁, δ]; linarith
  have hh : (0 : ℝ) ≤ h := by norm_num [h]
  have hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ :=
    hasPredatorPreyRateRegularity_iff.mpr
      ⟨by norm_num [r₁], one_pos, hh, by norm_num [κ_star], hf_c3, hδ_c3, hf_nn, hκ_lb⟩
  have hbox_small : ∀ {x : ℝ}, |x| ≤ 1 / 100 →
      |f x - 2| ≤ 1 / 20 ∧ |δ x| ≤ 1 / 25 := fun {x} hx ↦ by
    have hat4 : |Real.arctan (4 * x)| ≤ 4 * |x| := by
      simpa [abs_mul] using abs_arctan_le_abs (4 * x)
    have hat1 : |Real.arctan x| ≤ |x| := abs_arctan_le_abs x
    have hf_diff : |f x - 2| ≤ 4 * |x| + (1 / 20 : ℝ) * |x| ^ 2 := by
      dsimp [f]
      rw [show 2 + Real.arctan (4 * x) + (1 / 20 : ℝ) * x ^ 2 - 2 =
        Real.arctan (4 * x) + (1 / 20 : ℝ) * x ^ 2 by ring]
      calc |Real.arctan (4 * x) + (1 / 20 : ℝ) * x ^ 2|
          ≤ |Real.arctan (4 * x)| + |(1 / 20 : ℝ) * x ^ 2| := abs_add_le _ _
        _ ≤ 4 * |x| + (1 / 20 : ℝ) * |x| ^ 2 := by
            rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 20)]
            linarith
    have hδ_bd : |δ x| ≤ (8 / 25 : ℝ) * |x| := by
      dsimp [δ]; rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 / 25)]; gcongr
    refine ⟨?_, ?_⟩
    · nlinarith [abs_nonneg x]
    · nlinarith
  have hg_deriv_ub : ∀ {x I : ℝ}, |x| ≤ 1 / 100 → 0 < I →
      deriv (fun y ↦ preyGrowthRate f δ r₁ κ₁ h x y) I ≤ -(1 / 2 : ℝ) := fun {x I} hx hI ↦ by
    rcases hbox_small hx with ⟨hfbd, hδbd⟩
    have hf_range : (39 / 20 : ℝ) ≤ f x ∧ f x ≤ 41 / 20 := by
      have := abs_sub_le_iff.mp hfbd
      exact ⟨by linarith, by linarith⟩
    have hδ_le : δ x ≤ 1 / 25 := (abs_le.mp hδbd).2
    have hfx_nn := hf_nn x
    have hden_pos : 0 < 1 + h * f x * I := by positivity
    have hden : HasDerivAt (fun y ↦ (1 + h * f x * y) ^ 2)
        (2 * (1 + h * f x * I) * (h * f x)) I := by
      have hlin := ((hasDerivAt_id I).const_mul (h * f x)).const_add (1 : ℝ)
      refine ((hlin.fun_pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        ?_
      dsimp only [id_eq]; ring
    have hquot : HasDerivAt (fun y ↦ f x ^ 2 / (1 + h * f x * y) ^ 2)
        (-(2 * h * f x ^ 3) / (1 + h * f x * I) ^ 3) I := by
      refine ((hasDerivAt_const I (f x ^ 2)).div hden (pow_ne_zero 2 hden_pos.ne')).congr_deriv ?_
      field_simp [hden_pos.ne']; ring
    have hg_at : HasDerivAt (fun y ↦ preyGrowthRate f δ r₁ κ₁ h x y)
        (-(κ₁ - δ x) + f x ^ 2 * (h * f x * I - 1) / (1 + h * f x * I) ^ 3) I := by
      have hd := (hasDerivAt_const I r₁).fun_sub
        (((hquot.add_const κ₁).fun_sub (hasDerivAt_const I (δ x))).fun_mul (hasDerivAt_id I))
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · rw [preyGrowthRate_apply, predationFactor_apply]; dsimp only [id_eq]; ring
      · dsimp only [id_eq]
        field_simp [hden_pos.ne']; ring
    rw [hg_at.deriv]
    have hcub := cubic_factor_ineq (by positivity : 0 ≤ h * f x * I)
    have hterm : f x ^ 2 * (h * f x * I - 1) / (1 + h * f x * I) ^ 3 ≤ (41 / 20) ^ 2 / 27 := by
      calc f x ^ 2 * (h * f x * I - 1) / (1 + h * f x * I) ^ 3
          = f x ^ 2 * ((h * f x * I - 1) / (1 + h * f x * I) ^ 3) := by ring
        _ ≤ f x ^ 2 * (1 / 27) := mul_le_mul_of_nonneg_left hcub (sq_nonneg _)
        _ ≤ (41 / 20) ^ 2 * (1 / 27) := by nlinarith [hf_range.1, hf_range.2]
        _ = (41 / 20) ^ 2 / 27 := by ring
    dsimp [κ₁]; linarith
  have hg_low : ∀ {x : ℝ}, |x| ≤ 1 / 100 → 0 < preyGrowthRate f δ r₁ κ₁ h x (1 / 2) :=
    fun {x} hx ↦ by
      rcases hbox_small hx with ⟨hfbd, hδbd⟩
      have hf_range : (39 / 20 : ℝ) ≤ f x ∧ f x ≤ 41 / 20 := by
        have := abs_sub_le_iff.mp hfbd
        exact ⟨by linarith, by linarith⟩
      have hδ_ge : -(1 / 25 : ℝ) ≤ δ x := (abs_le.mp hδbd).1
      have hfx_nn := hf_nn x
      have hF_le : predationFactor f h x (1 / 2) (f x) ≤ (41 / 59) ^ 2 := by
        rw [predationFactor_apply, ← sq]
        have h1 : f x * (59 / 20) ≤ (41 / 20) * (1 + f x) := by nlinarith [hf_range.1, hf_range.2]
        have hden_pos : 0 < 1 + h * f x * (1 / 2 : ℝ) := by positivity
        have hdiv : f x / (1 + h * f x * (1 / 2)) ≤ 41 / 59 := by
          dsimp [h]
          rw [show 1 + 2 * f x * (1 / 2 : ℝ) = 1 + f x by ring, div_le_iff₀ (by linarith)]
          linarith
        have hnn : 0 ≤ f x / (1 + h * f x * (1 / 2)) := div_nonneg hfx_nn hden_pos.le
        rw [show f x ^ 2 / (1 + h * f x * (1 / 2)) ^ 2 = (f x / (1 + h * f x * (1 / 2))) ^ 2 by
          rw [div_pow]]
        nlinarith
      have h4159 : ((41 / 59 : ℝ) ^ 2) < 1 / 2 := by norm_num
      rw [preyGrowthRate_apply]; dsimp [r₁, κ₁]; linarith
  have hg_high : ∀ {x : ℝ}, |x| ≤ 1 / 100 → preyGrowthRate f δ r₁ κ₁ h x 2 < 0 :=
    fun {x} hx ↦ by
      rcases hbox_small hx with ⟨_, hδbd⟩
      have hδ_le : δ x ≤ 1 / 25 := (abs_le.mp hδbd).2
      have hfx_nn := hf_nn x
      have hF_nn : 0 ≤ predationFactor f h x 2 (f x) := by
        rw [predationFactor_apply]; positivity
      rw [preyGrowthRate_apply]; dsimp [r₁, κ₁]; linarith
  have hg_diff_I : ∀ {y c : ℝ}, 0 < c →
      DifferentiableAt ℝ (fun I ↦ preyGrowthRate f δ r₁ κ₁ h y I) c := fun {y c} hc ↦ by
    simp_rw [preyGrowthRate_apply, predationFactor_apply]
    have hfy_nn := hf_nn y
    have hden : (1 + h * f y * c) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
    fun_prop (disch := exact hden)
  have hexists_root : ∀ x ∈ Ioo (-(1 / 100 : ℝ)) (1 / 100),
      ∃ I ∈ Ioo (1 / 2 : ℝ) 2, preyGrowthRate f δ r₁ κ₁ h x I = 0 := fun x hx ↦ by
    have hx_abs : |x| ≤ 1 / 100 := (abs_lt.mpr hx).le
    have hcont : ContinuousOn (fun I ↦ preyGrowthRate f δ r₁ κ₁ h x I) (Icc (1 / 2 : ℝ) 2) :=
      fun c hc ↦ (hg_diff_I (by linarith [hc.1])).continuousAt.continuousWithinAt
    have h0mem : (0 : ℝ) ∈ Icc (preyGrowthRate f δ r₁ κ₁ h x 2)
        (preyGrowthRate f δ r₁ κ₁ h x (1 / 2)) :=
      ⟨(hg_high hx_abs).le, (hg_low hx_abs).le⟩
    obtain ⟨I, hI_mem, hI_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 2) hcont h0mem
    have hI_lt : (1 / 2 : ℝ) < I ∧ I < 2 := by
      refine ⟨lt_of_le_of_ne hI_mem.1 fun h12 ↦ ?_, lt_of_le_of_ne hI_mem.2 fun h2 ↦ ?_⟩
      · rw [← h12] at hI_eq; linarith [hg_low hx_abs, hI_eq]
      · rw [h2] at hI_eq; linarith [hg_high hx_abs, hI_eq]
    exact ⟨I, hI_lt, hI_eq⟩
  classical
  let I_fn : ℝ → ℝ := fun x ↦
    if hx : x ∈ Ioo (-(1 / 100 : ℝ)) (1 / 100) then
      Classical.choose (hexists_root x hx)
    else 1
  have hI_spec : ∀ x ∈ Ioo (-(1 / 100 : ℝ)) (1 / 100),
      (1 / 2 : ℝ) < I_fn x ∧ I_fn x < 2 ∧ preyGrowthRate f δ r₁ κ₁ h x (I_fn x) = 0 := by
    intro x hx
    dsimp [I_fn]
    split_ifs
    have hcs := Classical.choose_spec (hexists_root x hx)
    exact ⟨hcs.1.1, hcs.1.2, hcs.2⟩
  have hI0 : I_fn 0 = 1 := by
    have h0mem : (0 : ℝ) ∈ Ioo (-(1 / 100 : ℝ)) (1 / 100) := ⟨by norm_num, by norm_num⟩
    have hspec := hI_spec 0 h0mem
    have hg01 : preyGrowthRate f δ r₁ κ₁ h 0 1 = 0 := by
      rw [preyGrowthRate_apply, predationFactor_apply]; dsimp [f, δ, r₁, κ₁, h]; norm_num
    by_contra hne
    have hdiff_cont : ContinuousOn (fun I ↦ preyGrowthRate f δ r₁ κ₁ h 0 I)
        (uIcc (I_fn 0) 1) := fun c hc ↦
      (hg_diff_I (by
        rcases mem_uIcc.mp hc with h1 | h1 <;>
          linarith [hspec.1, h1.1])).continuousAt.continuousWithinAt
    have hzero : ∃ c ∈ Ioo (min (I_fn 0) 1) (max (I_fn 0) 1),
        deriv (fun I ↦ preyGrowthRate f δ r₁ κ₁ h 0 I) c = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope (fun I ↦ preyGrowthRate f δ r₁ κ₁ h 0 I) hlt
          (by simpa [uIcc_of_le hlt.le] using hdiff_cont)
          (fun c hc ↦ (hg_diff_I (by linarith [hspec.1, hc.1])).differentiableWithinAt)
        simp only [hspec.2.2, hg01, sub_zero, zero_div] at hsl
        exact ⟨c, by simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hc, hsl⟩
      · obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope (fun I ↦ preyGrowthRate f δ r₁ κ₁ h 0 I) hgt
          (by simpa [uIcc_of_ge hgt.le] using hdiff_cont)
          (fun c hc ↦ (hg_diff_I (by linarith [hc.1])).differentiableWithinAt)
        simp only [hspec.2.2, hg01, sub_self, zero_div] at hsl
        exact ⟨c, by simpa [min_eq_right hgt.le, max_eq_left hgt.le] using hc, hsl⟩
    rcases hzero with ⟨c, hc, hc0⟩
    have hc_pos : 0 < c := lt_of_le_of_lt (le_min (by linarith [hspec.1]) zero_le_one) hc.1
    linarith [hg_deriv_ub (x := 0) (by norm_num) hc_pos, hc0]
  have hI_cont : ContinuousOn I_fn (Ioo (-(1 / 100 : ℝ)) (1 / 100)) := by
    rw [Metric.continuousOn_iff]
    intro x hx eps heps
    have hIx := hI_spec x hx
    have hGx_cont : ContinuousAt (fun z ↦ preyGrowthRate f δ r₁ κ₁ h z (I_fn x)) x := by
      simp_rw [preyGrowthRate_apply, predationFactor_apply]
      have hfx_nn := hf_nn x
      have hIx_pos : 0 < I_fn x := by linarith [hIx.1]
      have hden_ne : (1 + h * f x * I_fn x) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
      have hf_cont : Continuous f := hf_c3.continuous
      have hδ_cont : Continuous δ := hδ_c3.continuous
      fun_prop (disch := exact hden_ne)
    obtain ⟨d1, hd1, hG_near⟩ := Metric.continuousAt_iff.mp hGx_cont (eps / 2) (half_pos heps)
    obtain ⟨d2, hd2, _⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hx)
    refine ⟨min d1 d2, lt_min hd1 hd2, fun y hy_mem hy_dist ↦ ?_⟩
    have hy : y ∈ Ioo (-(1 / 100 : ℝ)) (1 / 100) := hy_mem
    have hy_abs : |y| ≤ 1 / 100 := (abs_lt.mpr hy).le
    have hIy := hI_spec y hy
    rw [Real.dist_eq]
    by_cases heq_I : I_fn y = I_fn x
    · rw [heq_I, sub_self, abs_zero]; exact heps
    · have hslope_bound : (1 / 2 : ℝ) * |I_fn y - I_fn x| ≤
          |preyGrowthRate f δ r₁ κ₁ h y (I_fn y) - preyGrowthRate f δ r₁ κ₁ h y (I_fn x)| := by
        rcases lt_or_gt_of_ne heq_I with hlt | hgt
        · obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope
            (fun I ↦ preyGrowthRate f δ r₁ κ₁ h y I) hlt
            (fun c hc ↦ (hg_diff_I (by linarith [hIy.1, hc.1])).continuousAt.continuousWithinAt)
            (fun c hc ↦ (hg_diff_I (by linarith [hIy.1, hc.1])).differentiableWithinAt)
          have hcub := hg_deriv_ub (I := c) hy_abs (by linarith [hIy.1, hc.1])
          have hpos_d : 0 < I_fn x - I_fn y := sub_pos.mpr hlt
          have hprod : preyGrowthRate f δ r₁ κ₁ h y (I_fn x) -
              preyGrowthRate f δ r₁ κ₁ h y (I_fn y) =
              deriv (fun I ↦ preyGrowthRate f δ r₁ κ₁ h y I) c * (I_fn x - I_fn y) := by
            rw [hsl]; field_simp [hpos_d.ne']
          rw [abs_sub_comm (I_fn y) (I_fn x), abs_of_pos hpos_d]
          have hneg_ge : (1 / 2 : ℝ) * (I_fn x - I_fn y) ≤
              -(deriv (fun I ↦ preyGrowthRate f δ r₁ κ₁ h y I) c * (I_fn x - I_fn y)) := by
            nlinarith
          rw [← hprod] at hneg_ge
          exact hneg_ge.trans (neg_le_abs _) |>.trans (by rw [abs_sub_comm])
        · obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope
            (fun I ↦ preyGrowthRate f δ r₁ κ₁ h y I) hgt
            (fun c hc ↦ (hg_diff_I (by linarith [hIx.1, hc.1])).continuousAt.continuousWithinAt)
            (fun c hc ↦ (hg_diff_I (by linarith [hIx.1, hc.1])).differentiableWithinAt)
          have hcub := hg_deriv_ub (I := c) hy_abs (by linarith [hIx.1, hc.1])
          have hpos_d : 0 < I_fn y - I_fn x := sub_pos.mpr hgt
          have hprod : preyGrowthRate f δ r₁ κ₁ h y (I_fn y) -
              preyGrowthRate f δ r₁ κ₁ h y (I_fn x) =
              deriv (fun I ↦ preyGrowthRate f δ r₁ κ₁ h y I) c * (I_fn y - I_fn x) := by
            rw [hsl]; field_simp [hpos_d.ne']
          rw [abs_of_pos hpos_d]
          have hneg_ge : (1 / 2 : ℝ) * (I_fn y - I_fn x) ≤
              -(deriv (fun I ↦ preyGrowthRate f δ r₁ κ₁ h y I) c * (I_fn y - I_fn x)) := by
            nlinarith
          rw [← hprod] at hneg_ge
          exact hneg_ge.trans (neg_le_abs _)
      rw [hIy.2.2, zero_sub, abs_neg] at hslope_bound
      have hG_diff := hG_near (lt_of_lt_of_le hy_dist (min_le_left _ _))
      rw [Real.dist_eq, hIx.2.2, sub_zero] at hG_diff
      linarith
  have hd2_formula : ∀ x I C : ℝ,
      iteratedDeriv 2 (fun y ↦ predationFactor f h y I C - δ y) x =
        (C / (1 + h * C * I) ^ 2) * iteratedDeriv 2 f x - iteratedDeriv 2 δ x := fun x I C ↦ by
    let c : ℝ := C / (1 + h * C * I) ^ 2
    have hfun : (fun y ↦ predationFactor f h y I C - δ y) = fun y ↦ c * f y - δ y :=
      funext fun y ↦ by rw [predationFactor_apply]; dsimp [c]; ring
    have hd1 : ∀ y, deriv (fun z ↦ c * f z - δ z) y = c * deriv f y - deriv δ y := fun y ↦ by
      rw [(((hf_d1 y).const_mul c).fun_sub (hδ_d1 y)).deriv, (hf_d1 y).deriv, (hδ_d1 y).deriv]
    have hf1_diff : Differentiable ℝ (deriv f) := fun y ↦ (hf_d2 y).differentiableAt
    have hδ1_diff : Differentiable ℝ (deriv δ) := fun y ↦ (hδ_d2 y).differentiableAt
    have h1_eq : deriv (fun z ↦ c * f z - δ z) = fun y ↦ c * deriv f y - deriv δ y :=
      funext hd1
    rw [hfun, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h1_eq]
    have hd2 : HasDerivAt (fun y ↦ c * deriv f y - deriv δ y)
        (c * iteratedDeriv 2 f x - iteratedDeriv 2 δ x) x := by
      have h1 := ((hf1_diff x).hasDerivAt.const_mul c).fun_sub (hδ1_diff x).hasDerivAt
      refine h1.congr_deriv ?_
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        iteratedDeriv_succ, iteratedDeriv_one]
    exact hd2.deriv
  let ψ : ℝ × ℝ × ℝ → ℝ := fun p ↦
    (p.2.2 / (1 + h * p.2.2 * p.2.1) ^ 2) * iteratedDeriv 2 f p.1 - iteratedDeriv 2 δ p.1
  have hψ_cont : ContinuousAt ψ (0, 1, 2) := by
    have hden_ne : (1 + h * 2 * 1) ^ 2 ≠ 0 := by dsimp [h]; norm_num
    have hf2_cont : Continuous (iteratedDeriv 2 f) := hf_c3.continuous_iteratedDeriv 2 (by norm_num)
    have hδ2_cont : Continuous (iteratedDeriv 2 δ) := hδ_c3.continuous_iteratedDeriv 2 (by norm_num)
    dsimp [ψ]
    fun_prop (disch := exact hden_ne)
  have hψ0 : ψ (0, 1, 2) = 1 / 125 := by
    dsimp [ψ, h]; rw [hf_i2 0, hδ_i2 0]; norm_num
  have hnhds : {p : ℝ × ℝ × ℝ | (1 / 250 : ℝ) ≤ ψ p} ∈ nhds (0, 1, 2) :=
    hψ_cont.eventually (Ici_mem_nhds (by rw [hψ0]; norm_num))
  rw [nhds_prod_eq, nhds_prod_eq] at hnhds
  obtain ⟨s1, hs1, s23, hs23, hsub1⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨s2, hs2, s3, hs3, hsub23⟩ := Filter.mem_prod_iff.mp hs23
  obtain ⟨L1', hL1', hb1⟩ := Metric.mem_nhds_iff.mp hs1
  obtain ⟨L2, hL2, hb2⟩ := Metric.mem_nhds_iff.mp hs2
  obtain ⟨L3, hL3, hb3⟩ := Metric.mem_nhds_iff.mp hs3
  obtain ⟨L1I, hL1I, hI_ball⟩ := Metric.continuousAt_iff.mp
    (hI_cont.continuousAt (x := (0 : ℝ)) (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)) L2 hL2
  obtain ⟨L1f, hL1f, hf_ball⟩ := Metric.continuousAt_iff.mp hf_c3.continuous.continuousAt L3 hL3
  let L₁ : ℝ := min (1 / 100) (min L1' (min L1I L1f))
  have hL₁_pos : 0 < L₁ := lt_min (by norm_num) (lt_min hL1' (lt_min hL1I hL1f))
  have hI_cont_L1 : ContinuousOn I_fn (Ioo (0 - L₁) (0 + L₁)) :=
    hI_cont.mono fun x hx ↦ ⟨by linarith [hx.1, min_le_left (1 / 100 : ℝ) (min L1' (min L1I L1f))],
      by linarith [hx.2, min_le_left (1 / 100 : ℝ) (min L1' (min L1I L1f))]⟩
  have heq : HasPredatorPreyEquilibrium r₁ κ₁ h 0 L₁ (1 / 2) (1 / 2) 2 f δ I_fn := by
    rw [hasPredatorPreyEquilibrium_iff]
    refine ⟨hL₁_pos, by norm_num, by norm_num, by norm_num, hI_cont_L1, fun x hx ↦ ?_, ?_⟩
    · have hx100 : x ∈ Ioo (-(1 / 100 : ℝ)) (1 / 100) :=
        ⟨by linarith [hx.1, min_le_left (1 / 100 : ℝ) (min L1' (min L1I L1f))],
         by linarith [hx.2, min_le_left (1 / 100 : ℝ) (min L1' (min L1I L1f))]⟩
      have hIx := hI_spec x hx100
      refine ⟨hIx.1, hIx.2.1, hIx.2.2, fun I hI ↦
        hg_deriv_ub (abs_lt.mpr hx100).le hI⟩
    · rw [hI0]
      have hd : HasDerivAt (fun x ↦ predationFactor f h x 1 (f 0) - δ x)
          ((f 0 / (1 + h * f 0 * 1) ^ 2) * deriv f 0 - deriv δ 0) 0 := by
        have hfun : (fun x ↦ predationFactor f h x 1 (f 0) - δ x) =
            fun x ↦ (f 0 / (1 + h * f 0 * 1) ^ 2) * f x - δ x := funext fun x ↦ by
          rw [predationFactor_apply]; ring
        rw [hfun]
        refine (((hf_d1 0).const_mul (f 0 / (1 + h * f 0 * 1) ^ 2)).fun_sub
          (hδ_d1 0)).congr_deriv ?_
        rw [(hf_d1 0).deriv, (hδ_d1 0).deriv]
      rw [hd.deriv, (hf_d1 0).deriv, (hδ_d1 0).deriv]
      dsimp [f, h]; norm_num
  have hbox_conv : ∀ x ∈ Ioo (0 - L₁) (0 + L₁), ∀ I, |I - I_fn 0| < L2 →
      ∀ C, |C - f 0| < L3 →
        (1 / 250 : ℝ) ≤ iteratedDeriv 2 (fun y ↦ predationFactor f h y I C - δ y) x := by
    intro x hx I hI C hC
    rw [hd2_formula]
    have hx_b : x ∈ s1 := hb1 (by
      have hL_le : L₁ ≤ L1' := le_trans (min_le_right _ _) (min_le_left _ _)
      simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using
        ⟨by linarith [hx.1, hL_le], by linarith [hx.2, hL_le]⟩)
    have hI_b : I ∈ s2 := hb2 (by simpa [Metric.mem_ball, Real.dist_eq, hI0] using hI)
    have hC_b : C ∈ s3 := hb3 (by
      have hf0 : f 0 = 2 := by simp [f]
      simpa [Metric.mem_ball, Real.dist_eq, hf0] using hC)
    exact hsub1 (Set.mk_mem_prod hx_b (hsub23 (Set.mk_mem_prod hI_b hC_b)))
  have hdiag_conv : ∀ x ∈ Ioo (0 - L₁) (0 + L₁),
      (1 / 250 : ℝ) ≤ iteratedDeriv 2 (fun y ↦ predationFactor f h y (I_fn x) (f x) - δ y) x := by
    intro x hx
    have hxI : dist x 0 < L1I := by
      have hL_le : L₁ ≤ L1I :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hx.1, hL_le], by linarith [hx.2, hL_le]⟩
    have hxf : dist x 0 < L1f := by
      have hL_le : L₁ ≤ L1f :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hx.1, hL_le], by linarith [hx.2, hL_le]⟩
    exact hbox_conv x hx (I_fn x) (by simpa [Real.dist_eq] using hI_ball hxI)
      (f x) (by simpa [Real.dist_eq] using hf_ball hxf)
  have h0_mem : (0 : ℝ) ∈ Ioo (0 - L₁) (0 + L₁) := ⟨by linarith, by linarith⟩
  have hI_d0 : HasDerivAt I_fn (deriv I_fn 0) 0 := hasDerivAt_preyEquil hreg heq h0_mem
  have hf0_d : HasDerivAt f 4 0 := by simpa using hf_d1 0
  have hδ0_d : HasDerivAt δ (8 / 25 : ℝ) 0 := by simpa using hδ_d1 0
  have hf0_val : f 0 = 2 := by simp [f]
  have hδ0_val : δ 0 = 0 := by simp [δ]
  have hden0_ne : (1 + h * f 0 * I_fn 0) ^ 2 ≠ 0 := by
    rw [hf0_val, hI0]; dsimp [h]; norm_num
  have hderiv_I0 : deriv I_fn 0 = 24 / 113 := by
    have hden_d : HasDerivAt (fun x ↦ (1 + h * f x * I_fn x) ^ 2)
        (2 * (1 + h * f 0 * I_fn 0) ^ (2 - 1) * (h * 4 * I_fn 0 + h * f 0 * deriv I_fn 0)) 0 :=
      (((hf0_d.const_mul h).fun_mul hI_d0).const_add (1 : ℝ)).fun_pow 2
    have hg_d := (hasDerivAt_const 0 r₁).fun_sub
      ((((((hf0_d.fun_pow 2).fun_div hden_d hden0_ne).add_const κ₁).fun_sub hδ0_d)).fun_mul
        hI_d0)
    have hge_ev : (fun x ↦ r₁ - (f x ^ 2 / (1 + h * f x * I_fn x) ^ 2 + κ₁ - δ x) * I_fn x) =ᶠ[
        nhds 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with x hx
      have hzx := ((hasPredatorPreyEquilibrium_iff.mp heq).2.2.2.2.2.1 x hx).2.2.1
      rw [preyGrowthRate_apply, predationFactor_apply] at hzx
      rw [← hzx]; ring
    have hg_zero : HasDerivAt
        (fun x ↦ r₁ - (f x ^ 2 / (1 + h * f x * I_fn x) ^ 2 + κ₁ - δ x) * I_fn x) 0 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hge_ev
    have hDeq := hg_d.unique hg_zero
    rw [hf0_val, hδ0_val, hI0] at hDeq
    dsimp [r₁, κ₁, h] at hDeq
    norm_num at hDeq
    linarith
  let Φ : ℝ → ℝ := fun x ↦ deriv (fun z ↦ predationFactor f h z (I_fn x) (f x) - δ z) x * I_fn x
  have hΦ_eq : Φ =
      fun x ↦ ((f x / (1 + h * f x * I_fn x) ^ 2) * deriv f x - deriv δ x) * I_fn x := by
    ext x
    have hfun : (fun z ↦ predationFactor f h z (I_fn x) (f x) - δ z) =
        fun z ↦ (f x / (1 + h * f x * I_fn x) ^ 2) * f z - δ z := funext fun z ↦ by
      rw [predationFactor_apply]; ring
    dsimp [Φ]
    rw [hfun, (((hf_d1 x).const_mul _).fun_sub (hδ_d1 x)).deriv, (hf_d1 x).deriv,
      (hδ_d1 x).deriv]
  have hf'0_d : HasDerivAt (deriv f) (1 / 10 : ℝ) 0 := by simpa using hf_d2 0
  have hδ'0_d : HasDerivAt (deriv δ) 0 0 := by simpa using hδ_d2 0
  have hI0_d' : HasDerivAt I_fn (24 / 113 : ℝ) 0 := hderiv_I0 ▸ hI_d0
  have hden_d' : HasDerivAt (fun x ↦ (1 + h * f x * I_fn x) ^ 2)
      (2 * (1 + h * f 0 * I_fn 0) ^ (2 - 1) * (h * 4 * I_fn 0 + h * f 0 * (24 / 113 : ℝ))) 0 :=
    (((hf0_d.const_mul h).fun_mul hI0_d').const_add (1 : ℝ)).fun_pow 2
  have hΦ'_neg : (-47 / 125 - 1536 / 14125 : ℝ) < 0 := by norm_num
  have hΦ_d : HasDerivAt Φ (-47 / 125 - 1536 / 14125 : ℝ) 0 := by
    have h0 := ((((hf0_d.fun_div hden_d' hden0_ne).fun_mul hf'0_d).fun_sub hδ'0_d).fun_mul hI0_d')
    rw [← hΦ_eq] at h0
    refine h0.congr_deriv ?_
    rw [hf0_val, hI0, (hf_d1 0).deriv, (hδ_d1 0).deriv]
    dsimp [h]; norm_num
  have hΦ0 : Φ 0 = 0 := by
    rw [hΦ_eq]; dsimp only
    rw [hf0_val, hI0, (hf_d1 0).deriv, (hδ_d1 0).deriv]
    dsimp [h]; norm_num
  have hΦ_deriv_neg : deriv Φ 0 < 0 := by
    rw [hΦ_d.deriv]
    exact hΦ'_neg
  have hslope := hΦ_d.tendsto_slope_zero_right (Iio_mem_nhds hΦ'_neg)
  obtain ⟨η, hη_pos, hη_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hslope
  refine ⟨f, δ, r₁, κ₁, h, κ_star, 0, L₁, L2, L3, 1 / 2, 1 / 2, 2, 1 / 250, I_fn, hreg, heq,
    hL2, hL3, by norm_num, hbox_conv, hdiag_conv, hΦ_deriv_neg, η, hη_pos, fun x hx ↦ ?_⟩
  have hx_mem : x ∈ Ioo 0 η := ⟨hx.1, by linarith [hx.2]⟩
  have hsl : x⁻¹ * Φ x < 0 := by
    have := hη_sub hx_mem
    simpa [smul_eq_mul, hΦ0] using this
  have hx_inv_pos : 0 < x⁻¹ := inv_pos.mpr hx.1
  have hΦx_neg : Φ x < 0 := by
    by_contra hge
    have hnn : 0 ≤ Φ x := le_of_not_gt hge
    linarith [mul_nonneg hx_inv_pos.le hnn]
  exact neg_pos.mpr hΦx_neg

end Papers.arxiv_2501_07379
