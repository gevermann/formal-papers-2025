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
public import Papers.arxiv_2501_07379.HigherMomentBounds
public import Papers.arxiv_2501_07379.PredatorPreyBootstrap
public import Papers.arxiv_2501_07379.PredatorPreySteps

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2501_07379.BootstrapFixedPoint
import Papers.arxiv_2501_07379.MomentEquations
import Papers.arxiv_2501_07379.MortalityInterpolations
import Papers.arxiv_2501_07379.PredatorPreyMoments
import Papers.arxiv_2501_07379.ReproductionMoments
import Papers.arxiv_2501_07379.SecondMomentBounds

/-!
# Global Step 6 Continuity Bootstrap for the Reduced Predator-Prey Model

This module formalizes assumption `(A5)` (`HasPredatorPreyInitialConcentration`) and the Step 6
global-in-time continuity bootstrap for classical solutions `IsPredatorPreySolution` of the
reduced trait-structured predator-prey evolution equation in `arXiv:2501.07379` (Duong, Spill,
van Rensburg), under standard Lean axioms.

Main results: `HasPredatorPreyInitialConcentration`, `predatorPrey_higherMoment_lt_on_Icc`,
`predatorPrey_secondMoment_lt_on_Icc`, `predatorPrey_meanTrait_sub_limit_lt_on_Icc`, and
`predatorPrey_global_bootstrap`.
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory Set Filter
open scoped NNReal

/-! ### 1. Assumption `(A5)`: Initial Concentration and Local Basin Dissipation -/

/-- Initial concentration hypothesis for the reduced predator-prey model: moment-order
compatibility, initial `2 * k₀`-th central moment concentration, exponential tail decay, local
basin consistency on `[x_star - r_M, x_star + r_M]`, and repaired dissipation margin
`r₁ * (1 - 2 / 4 ^ k₀) - η`. -/
def HasPredatorPreyInitialConcentration (r₁ κ₁ h κ_star x_star L₁ L₂ L₃ r_M η C₁ C₂ β₀ : ℝ)
    (p k₀ : ℕ) (ε : ℝ) (f δ I_fn : ℝ → ℝ) (n : ℝ → ℝ → ℝ) : Prop :=
  2 * p + 4 ≤ 2 * k₀ ∧ 1 < k₀ ∧ 0 < η ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < β₀ ∧ 0 < r_M ∧ r_M < L₁ ∧
  |meanTrait (traitDist n) 0 - x_star| < r_M ∧
  (∀ x ∈ Icc (x_star - r_M) (x_star + r_M),
    |I_fn x - I_fn x_star| < L₂ / 2 ∧ |f x - f x_star| < L₃ / 2) ∧
  centralMoment (traitDist n) (2 * k₀) 0 ≤ C₁ * ε ^ (2 * k₀) ∧
  (∀ x, traitDist n x 0 ≤ C₂ * Real.exp (-β₀ * |x|)) ∧
  (∀ x ∈ Icc (x_star - r_M) (x_star + r_M), ∀ I, |I - I_fn x_star| ≤ L₂ → ∀ C, |C - f x_star| ≤ L₃ →
    (predationFactor f h x I C + (κ₁ - κ_star - δ x)) * I ≤ r₁ * (1 - 2 / (4 : ℝ) ^ k₀) - η)

/-- Unapplied definitional equality for `HasPredatorPreyInitialConcentration`. -/
theorem hasPredatorPreyInitialConcentration_def :
    HasPredatorPreyInitialConcentration =
      fun r₁ κ₁ h κ_star x_star L₁ L₂ L₃ r_M η C₁ C₂ β₀ p k₀ ε f δ I_fn n ↦
        2 * p + 4 ≤ 2 * k₀ ∧ 1 < k₀ ∧ 0 < η ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < β₀ ∧ 0 < r_M ∧ r_M < L₁ ∧
        |meanTrait (traitDist n) 0 - x_star| < r_M ∧
        (∀ x ∈ Icc (x_star - r_M) (x_star + r_M),
          |I_fn x - I_fn x_star| < L₂ / 2 ∧ |f x - f x_star| < L₃ / 2) ∧
        centralMoment (traitDist n) (2 * k₀) 0 ≤ C₁ * ε ^ (2 * k₀) ∧
        (∀ x, traitDist n x 0 ≤ C₂ * Real.exp (-β₀ * |x|)) ∧
        (∀ x ∈ Icc (x_star - r_M) (x_star + r_M), ∀ I, |I - I_fn x_star| ≤ L₂ → ∀ C,
          |C - f x_star| ≤ L₃ → (predationFactor f h x I C + (κ₁ - κ_star - δ x)) * I ≤
            r₁ * (1 - 2 / (4 : ℝ) ^ k₀) - η) := by
  rfl

/-- Logical characterization of `HasPredatorPreyInitialConcentration`. -/
@[simp]
theorem hasPredatorPreyInitialConcentration_iff
    {r₁ κ₁ h κ_star x_star L₁ L₂ L₃ r_M η C₁ C₂ β₀ : ℝ} {p k₀ : ℕ} {ε : ℝ}
    {f δ I_fn : ℝ → ℝ} {n : ℝ → ℝ → ℝ} :
    HasPredatorPreyInitialConcentration r₁ κ₁ h κ_star x_star L₁ L₂ L₃ r_M η C₁ C₂ β₀ p k₀ ε
        f δ I_fn n ↔
      2 * p + 4 ≤ 2 * k₀ ∧ 1 < k₀ ∧ 0 < η ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < β₀ ∧ 0 < r_M ∧ r_M < L₁ ∧
      |meanTrait (traitDist n) 0 - x_star| < r_M ∧
      (∀ x ∈ Icc (x_star - r_M) (x_star + r_M),
        |I_fn x - I_fn x_star| < L₂ / 2 ∧ |f x - f x_star| < L₃ / 2) ∧
      centralMoment (traitDist n) (2 * k₀) 0 ≤ C₁ * ε ^ (2 * k₀) ∧
      (∀ x, traitDist n x 0 ≤ C₂ * Real.exp (-β₀ * |x|)) ∧
      (∀ x ∈ Icc (x_star - r_M) (x_star + r_M), ∀ I, |I - I_fn x_star| ≤ L₂ → ∀ C,
        |C - f x_star| ≤ L₃ → (predationFactor f h x I C + (κ₁ - κ_star - δ x)) * I ≤
          r₁ * (1 - 2 / (4 : ℝ) ^ k₀) - η) := by
  rfl

/-! ### 2. Private Shifted Mortality, Taylor Identities, and Bound Helpers -/

private lemma mem_Icc_of_abs_sub_le {x a r : ℝ} (h : |x - a| ≤ r) : x ∈ Icc (a - r) (a + r) := by
  rcases abs_le.mp h with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
private lemma mem_Ioo_of_abs_sub_lt {x a r : ℝ} (h : |x - a| < r) : x ∈ Ioo (a - r) (a + r) := by
  rcases abs_lt.mp h with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
private lemma max6_le_iff {a b c d e f r : ℝ} :
    max (max (max (max (max a b) c) d) e) f ≤ r ↔
      a ≤ r ∧ b ≤ r ∧ c ≤ r ∧ d ≤ r ∧ e ≤ r ∧ f ≤ r := by simp only [max_le_iff, and_assoc]
private lemma max6_lt_iff {a b c d e f r : ℝ} :
    max (max (max (max (max a b) c) d) e) f < r ↔
      a < r ∧ b < r ∧ c < r ∧ d < r ∧ e < r ∧ f < r := by simp only [max_lt_iff, and_assoc]

private noncomputable def ppShiftMort (κ₁ h κ_star : ℝ) (f δ : ℝ → ℝ)
    (n : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  predatorPreyMortality f δ h n x t + (κ₁ - κ_star) * popSize n t
private lemma ppShiftMort_eq_factor (κ₁ h κ_star : ℝ) (f δ : ℝ → ℝ) (n : ℝ → ℝ → ℝ) (x t : ℝ) :
    ppShiftMort κ₁ h κ_star f δ n x t = (predationFactor f h x (popSize n t)
      (traitAverage f (traitDist n) t) + (κ₁ - κ_star - δ x)) * popSize n t := by
  dsimp only [ppShiftMort]; rw [predatorPreyMortality_apply]; ring
private lemma ppShiftMort_eq_linear (κ₁ h κ_star : ℝ) (f δ : ℝ → ℝ) (n : ℝ → ℝ → ℝ) (x t : ℝ) :
    ppShiftMort κ₁ h κ_star f δ n x t =
      (traitAverage f (traitDist n) t * popSize n t /
          (1 + h * traitAverage f (traitDist n) t * popSize n t) ^ 2) * f x -
        popSize n t * δ x + (κ₁ - κ_star) * popSize n t := by
  dsimp only [ppShiftMort]; rw [predatorPreyMortality_apply, predationFactor_apply]; ring
private lemma traitDist_nonneg_of_pp {ε r₁ κ₁ h : ℝ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ traitDist n x t := by
  rcases isPredatorPreySolution_iff.mp hsol with ⟨_, hnn, hpos, _⟩
  rw [traitDist_apply]; exact div_nonneg (hnn x t ht) (hpos t ht).le
private lemma traitAverage_f_nonneg {ε r₁ κ₁ h κ_star : ℝ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ traitAverage f (traitDist n) t := by
  rw [traitAverage_apply]
  exact integral_nonneg fun x ↦ mul_nonneg (traitDist_nonneg_of_pp hsol ht x)
    ((hasPredatorPreyRateRegularity_iff.mp hreg).2.2.2.2.2.2.1 x)
private lemma ppShiftMort_nonneg {ε r₁ κ₁ h κ_star : ℝ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ ppShiftMort κ₁ h κ_star f δ n x t := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh, _, _, _, hf_nn, hκδ⟩
  have hρ_pos := (isPredatorPreySolution_iff.mp hsol).2.2.1 t ht
  have hC_nn := traitAverage_f_nonneg hsol hreg ht; have := hf_nn x
  rw [ppShiftMort_eq_factor, predationFactor_apply]
  exact mul_nonneg (add_nonneg (by positivity) (by linarith [hκδ x])) hρ_pos.le
private lemma integrable_traitDist_of_pp {ε r₁ κ₁ h : ℝ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x ↦ traitDist n x t) := by
  simpa only [traitDist_apply] using
    ((isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol).integrable ht).div_const _
private lemma integrable_pow_abs_mul_traitDist_of_pp {ε r₁ κ₁ h : ℝ} {f δ n₀ : ℝ → ℝ}
    {n : ℝ → ℝ → ℝ} (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n) (m : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : Integrable (fun x ↦ |x| ^ m * traitDist n x t) := by
  have hss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  simpa only [traitDist_apply, mul_div_assoc] using (hss.integrable_pow_abs_mul m ht).div_const _
private lemma contDiff_ppShiftMort {r₁ κ₁ h κ_star : ℝ} {f δ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ) (t : ℝ) :
    ContDiff ℝ 3 (fun x ↦ ppShiftMort κ₁ h κ_star f δ n x t) := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, _, _, hf3, hδ3, _, _⟩
  rw [show (fun x ↦ ppShiftMort κ₁ h κ_star f δ n x t) = _ from
    funext fun x ↦ ppShiftMort_eq_linear κ₁ h κ_star f δ n x t]
  exact ((contDiff_const.mul hf3).sub (contDiff_const.mul hδ3)).add contDiff_const
private lemma deriv_ppShiftMort {r₁ κ₁ h κ_star : ℝ} {f δ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ) (t z : ℝ) :
    deriv (fun x ↦ ppShiftMort κ₁ h κ_star f δ n x t) z =
      (traitAverage f (traitDist n) t * popSize n t /
          (1 + h * traitAverage f (traitDist n) t * popSize n t) ^ 2) * deriv f z -
        popSize n t * deriv δ z := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, _, _, hf3, hδ3, _, _⟩
  have hf1 := (hf3.differentiable (by norm_num)).differentiableAt (x := z)
  have hδ1 := (hδ3.differentiable (by norm_num)).differentiableAt (x := z)
  rw [show (fun x ↦ ppShiftMort κ₁ h κ_star f δ n x t) = _ from
    funext fun x ↦ ppShiftMort_eq_linear κ₁ h κ_star f δ n x t]
  exact (((hf1.hasDerivAt.const_mul _).sub (hδ1.hasDerivAt.const_mul _)).add_const _).deriv
private lemma ppAlpha_le {h C I C_max ρ_max : ℝ} (hh : 0 ≤ h) (hC : 0 ≤ C) (hI : 0 ≤ I)
    (hC_bd : C ≤ C_max) (hI_bd : I ≤ ρ_max) :
    0 ≤ C * I / (1 + h * C * I) ^ 2 ∧ C * I / (1 + h * C * I) ^ 2 ≤ C_max * ρ_max := by
  have hden : 1 ≤ (1 + h * C * I) ^ 2 := by nlinarith [show 0 ≤ h * C * I by positivity]
  exact ⟨by positivity,
    (div_le_self (by positivity) hden).trans (mul_le_mul hC_bd hI_bd hI (hC.trans hC_bd))⟩
private lemma abs_deriv_ppShiftMort_le {ε r₁ κ₁ h κ_star ρ_max C_max F'_max Δ'_max : ℝ}
    {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ) {t z : ℝ} (ht : 0 ≤ t)
    (hρ_bd : popSize n t ≤ ρ_max) (hC_bd : traitAverage f (traitDist n) t ≤ C_max)
    (hF'_z : |deriv f z| ≤ F'_max) (hΔ'_z : |deriv δ z| ≤ Δ'_max) :
    |deriv (fun x ↦ ppShiftMort κ₁ h κ_star f δ n x t) z| ≤
      C_max * ρ_max * F'_max + ρ_max * Δ'_max := by
  have hh := (hasPredatorPreyRateRegularity_iff.mp hreg).2.2.1
  have hρ_pos := (isPredatorPreySolution_iff.mp hsol).2.2.1 t ht
  have hC_nn := traitAverage_f_nonneg hsol hreg ht
  obtain ⟨hα_nn, hα_le⟩ := ppAlpha_le hh hC_nn hρ_pos.le hC_bd hρ_bd
  rw [deriv_ppShiftMort hreg t z]
  have hC_max_nn := hC_nn.trans hC_bd; have hρ_nn := hρ_pos.le.trans hρ_bd
  exact ((abs_sub _ _).trans_eq
    (by rw [abs_mul, abs_mul, abs_of_nonneg hα_nn, abs_of_nonneg hρ_pos.le])).trans (by gcongr)
private lemma abs_iteratedDeriv_two_ppShiftMort_le {ε r₁ κ₁ h κ_star A_m ρ_max C_max : ℝ} {p : ℕ}
    {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ} (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ) {t : ℝ} (ht : 0 ≤ t)
    (hρ_bd : popSize n t ≤ ρ_max) (hC_bd : traitAverage f (traitDist n) t ≤ C_max) (x : ℝ) :
    |iteratedDeriv 2 (fun y ↦ ppShiftMort κ₁ h κ_star f δ n y t) x| ≤
      ((C_max * ρ_max + ρ_max) * A_m) * (1 + |x| ^ p) := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh, _, hf3, hδ3, _, _⟩
  rcases hasPredatorPreyPolyGrowth_iff.mp hpoly with ⟨_, hAm, hd2, _⟩
  have hρ_pos := (isPredatorPreySolution_iff.mp hsol).2.2.1 t ht
  have hC_nn := traitAverage_f_nonneg hsol hreg ht
  let α := traitAverage f (traitDist n) t * popSize n t /
    (1 + h * traitAverage f (traitDist n) t * popSize n t) ^ 2
  obtain ⟨hα_nn, hα_le⟩ := ppAlpha_le hh hC_nn hρ_pos.le hC_bd hρ_bd
  have hd1 : deriv (fun y ↦ ppShiftMort κ₁ h κ_star f δ n y t) =
      fun y ↦ α * deriv f y - popSize n t * deriv δ y := funext fun y ↦ deriv_ppShiftMort hreg t y
  have hf'1 := (((contDiff_succ_iff_deriv (n := 2)).mp hf3).2.2.differentiable
    (by norm_num)).differentiableAt (x := x)
  have hδ'1 := (((contDiff_succ_iff_deriv (n := 2)).mp hδ3).2.2.differentiable
    (by norm_num)).differentiableAt (x := x)
  have hd2_eq : iteratedDeriv 2 (fun y ↦ ppShiftMort κ₁ h κ_star f δ n y t) x =
      α * iteratedDeriv 2 f x - popSize n t * iteratedDeriv 2 δ x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1,
      iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hf'1.hasDerivAt.const_mul α).sub (hδ'1.hasDerivAt.const_mul (popSize n t))).deriv
  have hρ_nn := hρ_pos.le.trans hρ_bd; have hC_max_nn := hC_nn.trans hC_bd; rw [hd2_eq]
  have h1 : |α * iteratedDeriv 2 f x - popSize n t * iteratedDeriv 2 δ x| ≤
      α * |iteratedDeriv 2 f x| + popSize n t * |iteratedDeriv 2 δ x| :=
    (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hα_nn, abs_of_nonneg hρ_pos.le])
  have h2 : α * |iteratedDeriv 2 f x| + popSize n t * |iteratedDeriv 2 δ x| ≤
      (C_max * ρ_max + ρ_max) * (|iteratedDeriv 2 f x| + |iteratedDeriv 2 δ x|) := by
    nlinarith only [hα_le, hρ_bd, hα_nn, hρ_pos, hρ_nn, hC_max_nn,
      abs_nonneg (iteratedDeriv 2 f x), abs_nonneg (iteratedDeriv 2 δ x)]
  linarith only [h1, h2, mul_le_mul_of_nonneg_left (hd2 x)
    (show 0 ≤ C_max * ρ_max + ρ_max by positivity)]

private lemma abs_poly_bound_of_d2 {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {p : ℕ} {A_φ : ℝ}
    (hAφ : 0 ≤ A_φ) (hbd2 : ∀ x, |iteratedDeriv 2 φ x| ≤ A_φ * (1 + |x| ^ p)) :
    ∃ M ≥ 0, ∀ x, |φ x| ≤ M * (1 + |x| ^ (p + 2)) := by
  refine ⟨|φ 0| + |deriv φ 0| + 2 * A_φ * (2 : ℝ) ^ p, by positivity, fun x ↦ ?_⟩
  have hrem := abs_taylorRemainder2_le_of_d2 hφ hAφ hbd2 0 x
  rw [eq_add_mul_deriv_add_sq_mul_taylorRemainder2 hφ 0 x]
  simp only [sub_zero, abs_zero] at hrem ⊢
  have h0p : (0 : ℝ) ^ p ≤ 1 := by rcases p with _ | k <;> simp
  have hrem' : |taylorRemainder2 φ 0 x| ≤ A_φ * (2 : ℝ) ^ p * (1 + |x| ^ p) := by
    have hA2 : 0 ≤ A_φ * (2 : ℝ) ^ p / 2 := by positivity
    nlinarith only [hrem, h0p, pow_nonneg (abs_nonneg x) p, hA2]
  have htri : |φ 0 + x * deriv φ 0 + x ^ 2 * taylorRemainder2 φ 0 x| ≤
      |φ 0| + |x| * |deriv φ 0| + |x| ^ 2 * |taylorRemainder2 φ 0 x| :=
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_eq
      (by rw [abs_mul, abs_mul, abs_pow, add_assoc])
  have hpowk : ∀ k ≤ p + 2, |x| ^ k ≤ 1 + |x| ^ (p + 2) := fun k hk ↦ by
    rcases le_or_gt |x| 1 with hx | hx
    · linarith [pow_le_one₀ (abs_nonneg x) hx (n := k), pow_nonneg (abs_nonneg x) (p + 2)]
    · linarith [pow_le_pow_right₀ hx.le hk]
  have hpow2p : |x| ^ 2 * (1 + |x| ^ p) ≤ 2 * (1 + |x| ^ (p + 2)) := by
    have : |x| ^ 2 * |x| ^ p = |x| ^ (p + 2) := by rw [← pow_add, add_comm]
    linarith only [hpowk 2 (by omega), this]
  have h3 : |x| ^ 2 * |taylorRemainder2 φ 0 x| ≤ (2 * A_φ * (2 : ℝ) ^ p) * (1 + |x| ^ (p + 2)) := by
    have ha := mul_le_mul_of_nonneg_left hrem' (sq_nonneg |x|)
    have hb := mul_le_mul_of_nonneg_left hpow2p (show 0 ≤ A_φ * (2 : ℝ) ^ p by positivity)
    linarith only [ha, hb, show |x| ^ 2 * (A_φ * (2 : ℝ) ^ p * (1 + |x| ^ p)) =
      A_φ * (2 : ℝ) ^ p * (|x| ^ 2 * (1 + |x| ^ p)) by ring,
      show A_φ * (2 : ℝ) ^ p * (2 * (1 + |x| ^ (p + 2))) =
      (2 * A_φ * (2 : ℝ) ^ p) * (1 + |x| ^ (p + 2)) by ring]
  have h5 := le_mul_of_one_le_right (abs_nonneg (φ 0))
    (show (1 : ℝ) ≤ 1 + |x| ^ (p + 2) by linarith [pow_nonneg (abs_nonneg x) (p + 2)])
  have h6 : |x| * |deriv φ 0| ≤ |deriv φ 0| * (1 + |x| ^ (p + 2)) := (mul_comm _ _).le.trans
    (mul_le_mul_of_nonneg_left (by simpa using hpowk 1 (by omega)) (abs_nonneg _))
  linarith only [htri, h3, h5, h6]

private lemma continuousOn_and_poly_ppShiftMort_Icc
    {ε r₁ κ₁ h κ_star A_m T : ℝ} {p : ℕ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ) (hT : 0 ≤ T) :
    ContinuousOn (Function.uncurry (ppShiftMort κ₁ h κ_star f δ n)) (univ ×ˢ Icc 0 T) ∧
    (∃ M ≥ 0, ∃ N : ℕ, ∀ s ∈ Icc 0 T, ∀ x, |ppShiftMort κ₁ h κ_star f δ n x s| ≤
      M * (1 + |x| ^ N)) := by
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨_, _, hh, _, hf3, hδ3, _, _⟩
  rcases hasPredatorPreyPolyGrowth_iff.mp hpoly with ⟨_, hAm, hd2, _⟩
  have hss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  obtain ⟨M_f, hMf_nn, hf_poly⟩ := abs_poly_bound_of_d2 (hf3.of_le (by norm_num)) hAm.le
    (fun x ↦ (le_add_of_nonneg_right (abs_nonneg (iteratedDeriv 2 δ x))).trans (hd2 x))
  obtain ⟨M_δ, hMδ_nn, hδ_poly⟩ := abs_poly_bound_of_d2 (hδ3.of_le (by norm_num)) hAm.le
    (fun x ↦ (le_add_of_nonneg_left (abs_nonneg (iteratedDeriv 2 f x))).trans (hd2 x))
  have hρ_cont := (continuousOn_popSize hss).mono (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)
  have hC_cont := (continuousOn_traitAverage hss hf3.continuous hMf_nn hf_poly).mono
    (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0)
  have hα_cont : ContinuousOn (fun s ↦ traitAverage f (traitDist n) s * popSize n s /
      (1 + h * traitAverage f (traitDist n) s * popSize n s) ^ 2) (Icc 0 T) :=
    (hC_cont.mul hρ_cont).div
      ((continuousOn_const.add ((continuousOn_const.mul hC_cont).mul hρ_cont)).pow 2) fun s hs ↦ by
        have := (isPredatorPreySolution_iff.mp hsol).2.2.1 s hs.1
        have := traitAverage_f_nonneg hsol hreg hs.1; positivity
  refine ⟨?_, ?_⟩
  · rw [show Function.uncurry (ppShiftMort κ₁ h κ_star f δ n) = fun q : ℝ × ℝ ↦
        (traitAverage f (traitDist n) q.2 * popSize n q.2 /
            (1 + h * traitAverage f (traitDist n) q.2 * popSize n q.2) ^ 2) * f q.1 -
          popSize n q.2 * δ q.1 + (κ₁ - κ_star) * popSize n q.2 from
      funext fun ⟨x, t⟩ ↦ ppShiftMort_eq_linear κ₁ h κ_star f δ n x t]
    have h1 := hα_cont.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)).continuousOn
      (fun _ (hq : _ ∈ univ ×ˢ Icc 0 T) ↦ hq.2)
    have h2 := hρ_cont.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)).continuousOn
      (fun _ (hq : _ ∈ univ ×ˢ Icc 0 T) ↦ hq.2)
    exact ((h1.mul (hf3.continuous.comp continuous_fst).continuousOn).sub
      (h2.mul (hδ3.continuous.comp continuous_fst).continuousOn)).add (continuousOn_const.mul h2)
  · obtain ⟨s₁, _, hs₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hT⟩⟩ hρ_cont
    obtain ⟨s₂, _, hs₂⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hT⟩⟩ hC_cont
    let R := max 0 (popSize n s₁); let C := max 0 (traitAverage f (traitDist n) s₂)
    refine ⟨C * R * M_f + R * M_δ + |κ₁ - κ_star| * R, by positivity, p + 2, fun s hs x ↦ ?_⟩
    have hρ_pos : 0 < popSize n s := (isPredatorPreySolution_iff.mp hsol).2.2.1 s hs.1
    obtain ⟨hα_nn, hα_le⟩ := ppAlpha_le hh (traitAverage_f_nonneg hsol hreg hs.1) hρ_pos.le
      ((hs₂ hs).trans (le_max_right _ _)) ((hs₁ hs).trans (le_max_right _ _))
    let α := traitAverage f (traitDist n) s * popSize n s /
      (1 + h * traitAverage f (traitDist n) s * popSize n s) ^ 2
    rw [ppShiftMort_eq_linear]
    have hCR : 0 ≤ C * R := by positivity
    have hR : 0 ≤ R := le_max_left 0 _
    have hρ_le : popSize n s ≤ R := (hs₁ hs).trans (le_max_right _ _)
    have htri : |α * f x - popSize n s * δ x + (κ₁ - κ_star) * popSize n s| ≤
        (C * R) * |f x| + R * |δ x| + |κ₁ - κ_star| * R :=
      (((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_eq
        (by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα_nn, abs_of_nonneg hρ_pos.le])).trans
        (by gcongr)
    have h1x : (1 : ℝ) ≤ 1 + |x| ^ (p + 2) := by linarith [pow_nonneg (abs_nonneg x) (p + 2)]
    linarith only [htri, mul_le_mul_of_nonneg_left (hf_poly x) hCR,
      mul_le_mul_of_nonneg_left (hδ_poly x) hR,
      mul_le_mul_of_nonneg_left h1x (show 0 ≤ |κ₁ - κ_star| * R by positivity)]

private lemma ppShiftMort_taylor_identities
    {ε r₁ κ₁ h κ_star A_m : ℝ} {p : ℕ} {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ) {t : ℝ} (ht : 0 ≤ t) :
    let q := traitDist n; let M₁ := meanTrait q t
    let φ : ℝ → ℝ := fun x ↦ ppShiftMort κ₁ h κ_star f δ n x t
    (∫ x, φ x * q x t) = φ M₁ + ∫ x, (x - M₁) ^ 2 * taylorRemainder2 φ M₁ x * q x t ∧
    ((∫ x, x * φ x * q x t) - (∫ y, φ y * q y t) * M₁) =
      deriv φ M₁ * centralMoment q 2 t +
        ∫ x, (x - M₁) ^ 3 * taylorRemainder2 φ M₁ x * q x t ∧
    ((∫ x, φ x * (x - M₁) ^ 2 * q x t) - (∫ y, φ y * q y t) * centralMoment q 2 t) =
      deriv φ M₁ * centralMoment q 3 t +
        (∫ x, (x - M₁) ^ 4 * taylorRemainder2 φ M₁ x * q x t) -
        (∫ x, (x - M₁) ^ 2 * taylorRemainder2 φ M₁ x * q x t) * centralMoment q 2 t := by
  intro q M₁ φ
  have hφ2 : ContDiff ℝ 2 φ := (contDiff_ppShiftMort hreg t).of_le (by norm_num)
  have hρ_pos : 0 < popSize n t := (isPredatorPreySolution_iff.mp hsol).2.2.1 t ht
  have hC_nn := traitAverage_f_nonneg hsol hreg ht
  have hAm := (hasPredatorPreyPolyGrowth_iff.mp hpoly).2.1
  obtain ⟨M_φ, hMφ_nn, hφ_poly⟩ := abs_poly_bound_of_d2 hφ2 (by positivity)
    (abs_iteratedDeriv_two_ppShiftMort_le hsol hreg hpoly ht le_rfl le_rfl)
  have hq_int := integrable_traitDist_of_pp hsol ht; have hq_nn := traitDist_nonneg_of_pp hsol ht
  have hq1 :=
    (isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol).integral_traitDist_eq_one ht
  have hc1 : centralMoment q 1 t = 0 := centralMoment_one hq1 (by
    simpa only [sub_zero, pow_one] using integrable_sub_pow_mul_of_le hq_int
      (integrable_pow_abs_mul_traitDist_of_pp hsol 1 ht) 0 le_rfl)
  have hsub : ∀ j, Integrable (fun x ↦ (x - M₁) ^ j * q x t) := fun j ↦
    integrable_sub_pow_mul_of_le hq_int (integrable_pow_abs_mul_traitDist_of_pp hsol j ht) M₁ le_rfl
  have hint_both : ∀ j : ℕ, Integrable (fun x ↦ (x - M₁) ^ j * φ x * q x t) ∧
      Integrable (fun x ↦ (x - M₁) ^ (j + 2) * taylorRemainder2 φ M₁ x * q x t) := fun j ↦ by
    have hi1 := integrable_abs_sub_pow_mul_of_le hq_int
      (integrable_pow_abs_mul_traitDist_of_pp hsol j ht) M₁ le_rfl
    have hi2 := integrable_abs_sub_pow_mul_of_le hq_int
      (integrable_pow_abs_mul_traitDist_of_pp hsol (j + p + 2) ht) M₁ le_rfl
    have hmain : Integrable (fun x ↦ (x - M₁) ^ j * φ x * q x t) := by
      refine (((hi1.const_mul (1 + (2 : ℝ) ^ (p + 2) * |M₁| ^ (p + 2))).add
          (hi2.const_mul ((2 : ℝ) ^ (p + 2)))).const_mul M_φ).mono'
        ((((continuous_id.sub continuous_const).pow j).mul hφ2.continuous).aestronglyMeasurable.mul
          hq_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (hq_nn x)]
      have hpow : |x| ^ (p + 2) ≤ (2 : ℝ) ^ (p + 2) * (|M₁| ^ (p + 2) + |x - M₁| ^ (p + 2)) := by
        have hx_le : |x| ≤ |M₁| + |x - M₁| := by simpa [add_sub_cancel] using abs_add_le M₁ (x - M₁)
        have h2 : (|M₁| + |x - M₁|) ^ (p + 2) ≤
            (2 : ℝ) ^ (p + 2) * max |M₁| |x - M₁| ^ (p + 2) := by
          rw [← mul_pow]; gcongr; linarith [le_max_left |M₁| |x - M₁|, le_max_right |M₁| |x - M₁|]
        have h3 : max |M₁| |x - M₁| ^ (p + 2) ≤ |M₁| ^ (p + 2) + |x - M₁| ^ (p + 2) := by
          rcases le_total |M₁| |x - M₁| with hle | hle
          · rw [max_eq_right hle]; linarith [pow_nonneg (abs_nonneg M₁) (p + 2)]
          · rw [max_eq_left hle]; linarith [pow_nonneg (abs_nonneg (x - M₁)) (p + 2)]
        exact ((pow_le_pow_left₀ (abs_nonneg x) hx_le _).trans h2).trans
          (mul_le_mul_of_nonneg_left h3 (by positivity))
      have hexp : |x - M₁| ^ (p + 2) * |x - M₁| ^ j = |x - M₁| ^ (j + p + 2) := by
        rw [← pow_add, show p + 2 + j = j + p + 2 by omega]
      calc |x - M₁| ^ j * |φ x| * q x t
          ≤ M_φ * ((1 + |x| ^ (p + 2)) * |x - M₁| ^ j) * q x t :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hφ_poly x)
              (pow_nonneg (abs_nonneg _) j)) (hq_nn x)).trans_eq (by ring)
        _ ≤ M_φ * ((1 + (2 : ℝ) ^ (p + 2) * (|M₁| ^ (p + 2) + |x - M₁| ^ (p + 2))) *
              |x - M₁| ^ j) * q x t := by have := hq_nn x; gcongr
        _ = _ := by dsimp only [Pi.add_apply]; rw [← hexp]; ring
    refine ⟨hmain, ((hmain.sub ((hsub j).const_mul (φ M₁))).sub
      ((hsub (j + 1)).const_mul (deriv φ M₁))).congr (Filter.Eventually.of_forall fun x ↦ ?_)⟩
    dsimp only [Pi.sub_apply]
    rw [eq_add_mul_deriv_add_sq_mul_taylorRemainder2 hφ2 M₁ x, show j + 2 = j + 1 + 1 by omega,
      pow_succ (x - M₁) (j + 1), pow_succ (x - M₁) j]; ring
  have hgen : ∀ j : ℕ, (∫ x, (x - M₁) ^ j * φ x * q x t) =
      φ M₁ * centralMoment q j t + deriv φ M₁ * centralMoment q (j + 1) t +
        ∫ x, (x - M₁) ^ (j + 2) * taylorRemainder2 φ M₁ x * q x t := fun j ↦ by
    have ha1 := (hsub j).const_mul (φ M₁); have ha2 := (hsub (j + 1)).const_mul (deriv φ M₁)
    have ha12 : Integrable (fun x ↦ φ M₁ * ((x - M₁) ^ j * q x t) +
        deriv φ M₁ * ((x - M₁) ^ (j + 1) * q x t)) := ha1.add ha2
    rw [show (fun x ↦ (x - M₁) ^ j * φ x * q x t) = fun x ↦
        (φ M₁ * ((x - M₁) ^ j * q x t) + deriv φ M₁ * ((x - M₁) ^ (j + 1) * q x t)) +
          (x - M₁) ^ (j + 2) * taylorRemainder2 φ M₁ x * q x t from funext fun x ↦ by
        rw [eq_add_mul_deriv_add_sq_mul_taylorRemainder2 hφ2 M₁ x,
          show j + 2 = j + 1 + 1 by omega, pow_succ (x - M₁) (j + 1), pow_succ (x - M₁) j]; ring,
      integral_add ha12 (hint_both j).2, integral_add ha1 ha2, integral_const_mul,
      integral_const_mul, ← centralMoment_apply, ← centralMoment_apply]
  have h0 : (∫ x, φ x * q x t) = φ M₁ + ∫ x, (x - M₁) ^ 2 * taylorRemainder2 φ M₁ x * q x t := by
    have h := hgen 0; simp only [pow_zero, one_mul, zero_add] at h
    rw [h, centralMoment_zero hq1, hc1]; ring
  have h1 : (∫ x, x * φ x * q x t) - (∫ y, φ y * q y t) * M₁ =
      deriv φ M₁ * centralMoment q 2 t + ∫ x, (x - M₁) ^ 3 * taylorRemainder2 φ M₁ x * q x t := by
    have h := hgen 1; simp only [pow_one] at h
    have hi0' : Integrable (fun x ↦ φ x * q x t) := by
      simpa only [pow_zero, one_mul] using (hint_both 0).1
    have hxi : Integrable (fun x ↦ x * φ x * q x t) :=
      ((hint_both 1).1.add (hi0'.const_mul M₁)).congr (Filter.Eventually.of_forall fun x ↦ by
        simp only [pow_one, Pi.add_apply]; ring)
    have hdiff : (∫ x, (x - M₁) * φ x * q x t) =
        (∫ x, x * φ x * q x t) - (∫ y, φ y * q y t) * M₁ := by
      rw [show (fun x ↦ (x - M₁) * φ x * q x t) = fun x ↦ x * φ x * q x t - M₁ * (φ x * q x t) from
        funext fun x ↦ by ring, integral_sub hxi (hi0'.const_mul M₁), integral_const_mul]; ring
    rw [← hdiff, h, hc1]; ring
  refine ⟨h0, h1, ?_⟩
  rw [show (∫ x, φ x * (x - M₁) ^ 2 * q x t) = ∫ x, (x - M₁) ^ 2 * φ x * q x t from
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring), hgen 2, h0]; ring

private lemma abs_taylorRem_pp_moment_le
    {ε r₁ κ₁ h κ_star A_m x_star L₁ ρ_max C_max K₁ K₂ : ℝ} {p k₀ : ℕ} (m : ℕ)
    {f δ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ}
    (hsol : IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n)
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hε1 : ε ≤ 1) (hK₁ : 1 ≤ K₁) (hK₁₂ : K₁ ≤ K₂) (hk₀ : 1 < k₀) (hm2 : 2 ≤ m)
    (hmp : m + p ≤ 2 * k₀) {t : ℝ} (ht : 0 ≤ t) (hρ_bd : popSize n t ≤ ρ_max)
    (hC_bd : traitAverage f (traitDist n) t ≤ C_max)
    (hM1_bd : |meanTrait (traitDist n) t - x_star| ≤ L₁)
    (hM2_3 : centralMoment (traitDist n) 2 t ≤ K₁ * ε ^ 2 * 3)
    (hM2k_3 : centralMoment (traitDist n) (2 * k₀) t ≤ K₂ * ε ^ (2 * k₀) * 3) :
    let q := traitDist n; let M₁ := meanTrait q t
    let φ : ℝ → ℝ := fun x ↦ ppShiftMort κ₁ h κ_star f δ n x t
    |∫ x, (x - M₁) ^ m * taylorRemainder2 φ M₁ x * q x t| ≤
      3 * (((C_max * ρ_max + ρ_max) * A_m * (2 : ℝ) ^ p / 2) *
        (2 + (|x_star| + L₁) ^ p)) * K₂ * ε ^ m := by
  intro q M₁ φ
  have hε : 0 < ε := (isPredatorPreySolution_iff.mp hsol).1
  have hK₂_nn : 0 ≤ K₂ := by linarith only [hK₁, hK₁₂]
  have hφ2 : ContDiff ℝ 2 φ := (contDiff_ppShiftMort hreg t).of_le (by norm_num)
  have hρ_nn : 0 ≤ ρ_max := ((isPredatorPreySolution_iff.mp hsol).2.2.1 t ht).le.trans hρ_bd
  have hC_max_nn : 0 ≤ C_max := (traitAverage_f_nonneg hsol hreg ht).trans hC_bd
  have hAm := (hasPredatorPreyPolyGrowth_iff.mp hpoly).2.1
  have hA_nn : 0 ≤ (C_max * ρ_max + ρ_max) * A_m := by positivity
  have hbd2 := abs_iteratedDeriv_two_ppShiftMort_le hsol hreg hpoly ht hρ_bd hC_bd
  have hq_int := integrable_traitDist_of_pp hsol ht; have hq_nn := traitDist_nonneg_of_pp hsol ht
  have hq2k := integrable_pow_abs_mul_traitDist_of_pp hsol (2 * k₀) ht
  let K : ℝ := (C_max * ρ_max + ρ_max) * A_m * (2 : ℝ) ^ p / 2
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hi_m := integrable_abs_sub_pow_mul_of_le hq_int
    (integrable_pow_abs_mul_traitDist_of_pp hsol m ht) M₁ le_rfl
  have hi_mp := integrable_abs_sub_pow_mul_of_le hq_int
    (integrable_pow_abs_mul_traitDist_of_pp hsol (m + p) ht) M₁ le_rfl
  have hbase : |∫ x, (x - M₁) ^ m * taylorRemainder2 φ M₁ x * q x t| ≤
      K * ((1 + |M₁| ^ p) * absCentralMoment q m t + absCentralMoment q (m + p) t) := by
    have hdom : Integrable (fun x ↦ K * ((1 + |M₁| ^ p) * (|x - M₁| ^ m * q x t) +
        |x - M₁| ^ (m + p) * q x t)) := ((hi_m.const_mul (1 + |M₁| ^ p)).add hi_mp).const_mul K
    refine ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_norm_le hdom
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (hq_nn x)]
          have hrem := abs_taylorRemainder2_le_of_d2 hφ2 hA_nn hbd2 M₁ x
          have hpow : |x - M₁| ^ m * |x - M₁| ^ p = |x - M₁| ^ (m + p) := (pow_add _ m p).symm
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrem (pow_nonneg (abs_nonneg _) m)) (hq_nn x)).trans_eq
            (by dsimp [K]; rw [← hpow]; ring)))).trans_eq ?_
    rw [integral_const_mul, integral_add (hi_m.const_mul (1 + |M₁| ^ p)) hi_mp, integral_const_mul,
      ← absCentralMoment_apply, ← absCentralMoment_apply]
  have hmm : absCentralMoment q m t ≤ 3 * K₂ * ε ^ m :=
    (absCentralMoment_le_mul_pow_mul hε hK₁ hK₁₂ (by norm_num : (1 : ℝ) ≤ 3)
      hq_int hq_nn hk₀ (l := m) hm2 (by omega) hq2k hM2_3 hM2k_3).trans_eq (by ring)
  have hmmp' : absCentralMoment q (m + p) t ≤ 3 * K₂ * ε ^ m := by
    have h1 := absCentralMoment_le_mul_pow_mul hε hK₁ hK₁₂ (by norm_num : (1 : ℝ) ≤ 3)
      hq_int hq_nn hk₀ (l := m + p) (by omega) hmp hq2k hM2_3 hM2k_3
    have h2 : ε ^ (m + p) ≤ ε ^ m := pow_le_pow_of_le_one hε.le hε1 (by omega)
    exact (h1.trans_eq (show K₂ * ε ^ (m + p) * 3 = 3 * K₂ * ε ^ (m + p) by ring)).trans (by gcongr)
  have hM1_abs : |M₁| ≤ |x_star| + L₁ := by linarith only [abs_sub_abs_le_abs_sub M₁ x_star, hM1_bd]
  have hMp : |M₁| ^ p ≤ (|x_star| + L₁) ^ p := pow_le_pow_left₀ (abs_nonneg _) hM1_abs p
  have hsum : (1 + |M₁| ^ p) * absCentralMoment q m t + absCentralMoment q (m + p) t ≤
      (2 + (|x_star| + L₁) ^ p) * (3 * K₂ * ε ^ m) := by
    have hL1_nn : 0 ≤ |x_star| + L₁ := (abs_nonneg M₁).trans hM1_abs
    have h1 := mul_le_mul (show 1 + |M₁| ^ p ≤ 1 + (|x_star| + L₁) ^ p by linarith only [hMp])
      hmm (absCentralMoment_nonneg hq_nn m) (by positivity)
    linarith only [h1, hmmp']
  exact (hbase.trans (mul_le_mul_of_nonneg_left hsum hK_nn)).trans_eq (by dsimp [K]; ring)

private lemma centralMoment_two_le_three_mul {ε r₁ K₁ θ s : ℝ} {q : ℝ → ℝ → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hr₁ : 0 < r₁) (hK₁ : 1 ≤ K₁) (hθ1 : θ < 1) (hs : 0 ≤ s)
    (hsub : |centralMoment q 2 s - ε ^ 2| ≤
      K₁ * ε ^ 2 * (Real.exp (-(r₁ / (2 * ε ^ 2)) * s) + ε ^ (1 - θ))) :
    centralMoment q 2 s ≤ 3 * K₁ * ε ^ 2 := by
  have hexp : Real.exp (-(r₁ / (2 * ε ^ 2)) * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [show 0 ≤ r₁ / (2 * ε ^ 2) by positivity, hs])
  have hrpow : ε ^ (1 - θ) ≤ 1 := Real.rpow_le_one hε.le hε1 (by linarith only [hθ1])
  have h2 := mul_le_mul_of_nonneg_left (show Real.exp (-(r₁ / (2 * ε ^ 2)) * s) + ε ^ (1 - θ) ≤ 2
    by linarith only [hexp, hrpow]) (show 0 ≤ K₁ * ε ^ 2 by positivity)
  linarith only [(abs_le.mp hsub).2, h2, le_mul_of_one_le_left (sq_nonneg ε) hK₁]

private lemma integral_exp_neg_const_eq {c t : ℝ} (hc : 0 < c) :
    (∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s))) = (1 - Real.exp (-c * t)) / c := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun x ↦ c⁻¹ * Real.exp (-c * (t - x)))
      (Real.exp (-c * (t - s))) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun x ↦ -c * (t - x)) c s := by
      simpa only [mul_neg, mul_one, neg_neg] using ((hasDerivAt_id' s).const_sub t).const_mul (-c)
    exact (((Real.hasDerivAt_exp _).comp s hlin).const_mul c⁻¹).congr_deriv (by field_simp [hc.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t), sub_self, mul_zero, Real.exp_zero, sub_zero]
  field_simp [hc.ne']

private lemma exists_pos_mul_rpow_lt {C B α : ℝ} (hC : 0 ≤ C) (hB : 0 < B) (hα : 0 < α) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → C * ε ^ α < B := by
  have hfrac : 0 < B / (C + 1) := div_pos hB (by linarith)
  refine ⟨(B / (C + 1)) ^ α⁻¹, Real.rpow_pos_of_pos hfrac _, fun ε hε hlt ↦ ?_⟩
  have hpow := (Real.rpow_lt_rpow hε.le hlt hα).trans_eq (Real.rpow_inv_rpow hfrac.le hα.ne')
  have hC1 : 0 < C + 1 := by linarith
  exact ((mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hε.le α)).trans_lt
    (mul_lt_mul_of_pos_left hpow hC1)).trans_eq (mul_div_cancel₀ B hC1.ne')

/-! ### 3. Finite-Horizon Strict Higher-Moment Closure on `[0, T]` -/

/-- Strict finite-horizon closure of the `2 * k₀`-th central moment on `[0, T]` for
`IsPredatorPreySolution` using the shifted nonnegative mortality `ppShiftMort` and the
repaired dissipation margin `r₁ * (1 - 2 / 4 ^ k₀) - η`. -/
theorem predatorPrey_higherMoment_lt_on_Icc
    {r₁ κ₁ h κ_star A_m x_star L₁ L₂ L₃ r_M η C₁ ρ_max C_max F'_max Δ'_max : ℝ} {p k₀ : ℕ}
    {f δ I_fn : ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hL₁ : 0 < L₁) (_hL₂ : 0 < L₂) (_hL₃ : 0 < L₃)
    (_hrM : 0 < r_M) (hrM_lt : r_M < L₁) (hη : 0 < η) (_hC₁ : 0 ≤ C₁)
    (hρ : 0 ≤ ρ_max) (hC : 0 ≤ C_max) (hF' : 0 ≤ F'_max) (hΔ' : 0 ≤ Δ'_max)
    (hF'_bd : ∀ x ∈ Icc (x_star - L₁) (x_star + L₁), |deriv f x| ≤ F'_max)
    (hΔ'_bd : ∀ x ∈ Icc (x_star - L₁) (x_star + L₁), |deriv δ x| ≤ Δ'_max)
    (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀) :
    ∃ C_rem ≥ 0, ∀ {ε T K₁ K₂ C₂ β₀ : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ},
      0 ≤ T → IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
      HasPredatorPreyInitialConcentration r₁ κ₁ h κ_star x_star L₁ L₂ L₃ r_M η C₁ C₂ β₀ p k₀ ε
        f δ I_fn n →
      ε ≤ 1 → 1 ≤ K₁ → K₁ ≤ K₂ → C₁ ≤ K₂ →
      9 * r₁ * higherMomentRepConst k₀ * K₁ ^ 2 *
          K₂ ^ (((2 * k₀ - 3 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)) ≤ η * K₂ →
      C_rem * K₂ ^ 2 * ε ≤ (η / 2) * K₂ →
      (∀ t ∈ Icc 0 T, popSize n t ≤ ρ_max) →
      (∀ t ∈ Icc 0 T, traitAverage f (traitDist n) t ≤ C_max) →
      (∀ t ∈ Icc 0 T, |meanTrait (traitDist n) t - x_star| ≤ r_M) →
      (∀ t ∈ Icc 0 T, |popSize n t - I_fn x_star| ≤ L₂) →
      (∀ t ∈ Icc 0 T, |traitAverage f (traitDist n) t - f x_star| ≤ L₃) →
      (∀ t ∈ Icc 0 T, centralMoment (traitDist n) 2 t ≤ 3 * K₁ * ε ^ 2) →
      (∀ t ∈ Icc 0 T, centralMoment (traitDist n) (2 * k₀) t ≤ 2 * K₂ * ε ^ (2 * k₀)) →
      ∀ t ∈ Icc 0 T, centralMoment (traitDist n) (2 * k₀) t < 2 * K₂ * ε ^ (2 * k₀) := by
  let M_R : ℝ := ((C_max * ρ_max + ρ_max) * A_m * (2 : ℝ) ^ p / 2) * (2 + (|x_star| + L₁) ^ p)
  let D1 : ℝ := C_max * ρ_max * F'_max + ρ_max * Δ'_max
  let C_rem : ℝ := 6 * M_R + (2 * k₀ : ℝ) * (3 * D1 + 3 * M_R) * 3
  have hAm := (hasPredatorPreyPolyGrowth_iff.mp hpoly).2.1
  have hMR_nn : 0 ≤ M_R := by dsimp [M_R]; positivity
  have hD1_nn : 0 ≤ D1 := by dsimp [D1]; positivity
  refine ⟨C_rem, by dsimp [C_rem]; positivity, ?_⟩
  intro ε T K₁ K₂ C₂ β₀ n₀ n hT hsol hA5 hε1 hK₁ hK₁₂ hC₁K₂ hrep_dom hrem_small
    hρ_bd hC_bd hM1_bd hI_box hC_box hM2_bd hM2k_bd t ht
  have hε : 0 < ε := (isPredatorPreySolution_iff.mp hsol).1
  have hr₁ : 0 < r₁ := (hasPredatorPreyRateRegularity_iff.mp hreg).1
  have hA5_all := hasPredatorPreyInitialConcentration_iff.mp hA5
  have hinit_2k := hA5_all.2.2.2.2.2.2.2.2.2.2.1; have hdiss := hA5_all.2.2.2.2.2.2.2.2.2.2.2.2
  have hss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  have hsol_sh := isSingleSpeciesSolution_predatorPrey_shift hsol (κ₁ - κ_star)
  obtain ⟨hm_cont, hm_poly⟩ := continuousOn_and_poly_ppShiftMort_Icc hsol hreg hpoly hT
  have hK₂_pos : 0 < K₂ := by linarith only [hK₁, hK₁₂]
  let B_const : ℝ := (3 / 2) * η * K₂ * ε ^ (2 * k₀) / ε ^ 2
  have hstep : ∀ s ∈ Ico 0 T,
      ∃ u' : ℝ, HasDerivWithinAt (centralMoment (traitDist n) (2 * k₀)) u' (Ici 0) s ∧
        u' + (η / ε ^ 2) * centralMoment (traitDist n) (2 * k₀) s ≤ B_const := by
    intro s hs; have hs_Icc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    refine ⟨_, hasDerivWithinAt_centralMoment hsol_sh hT continuousOn_const hm_cont hm_poly
      (m := 2 * k₀) (by omega) hs, ?_⟩
    set q := traitDist n; set M₁ := meanTrait q s
    set φ : ℝ → ℝ := fun x ↦ ppShiftMort κ₁ h κ_star f δ n x s
    have hq_int := integrable_traitDist_of_pp hsol hs.1
    have hq_nn := traitDist_nonneg_of_pp hsol hs.1; have hq1 := hss.integral_traitDist_eq_one hs.1
    have hq2k := integrable_pow_abs_mul_traitDist_of_pp hsol (2 * k₀) hs.1
    have hrep' : (∫ x, (x - M₁) ^ (2 * k₀) * reproductionOp ε (fun y ↦ q y s) x) =
        (2 / (4 : ℝ) ^ k₀) * centralMoment q (2 * k₀) s + reproductionHigherMomentRem ε k₀ q s := by
      rw [reproductionHigherMomentRem_apply]
      simpa only [← meanTrait_apply, ← centralMoment_apply, add_assoc] using
        integral_even_pow_sub_mean_mul_reproductionOp hε hq_int hq1 (by omega : 1 ≤ k₀) hq2k
    obtain ⟨ht0, ht1, _⟩ := ppShiftMort_taylor_identities hsol hreg hpoly hs.1
    have hM1_L1_le : |M₁ - x_star| ≤ L₁ := (hM1_bd s hs_Icc).trans hrM_lt.le
    have hM1_L1 := mem_Icc_of_abs_sub_le hM1_L1_le
    have hφ_M1_le : φ M₁ ≤ r₁ * (1 - 2 / (4 : ℝ) ^ k₀) - η := by
      dsimp [φ]; rw [ppShiftMort_eq_factor]
      exact hdiss M₁ (mem_Icc_of_abs_sub_le (hM1_bd s hs_Icc)) (popSize n s) (hI_box s hs_Icc)
        (traitAverage f q s) (hC_box s hs_Icc)
    have hM2k_nn : 0 ≤ centralMoment q (2 * k₀) s := centralMoment_even_nonneg hq_nn k₀
    have hM2k_3 : centralMoment q (2 * k₀) s ≤ K₂ * ε ^ (2 * k₀) * 3 := by
      linarith only [hM2k_bd s hs_Icc, mul_nonneg hK₂_pos.le (pow_nonneg hε.le (2 * k₀))]
    have hM2_3 : centralMoment q 2 s ≤ K₁ * ε ^ 2 * 3 := by linarith only [hM2_bd s hs_Icc]
    have hrep_r1 : r₁ * reproductionHigherMomentRem ε k₀ q s ≤ η * K₂ * ε ^ (2 * k₀) := by
      have h1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (abs_reproductionHigherMomentRem_le_of_bootstrap hsol_sh hs.1 (by omega) hK₁ hK₁₂
          (by norm_num : (1 : ℝ) ≤ 3) hM2_3 hM2k_3)) hr₁.le
      linarith only [h1, mul_le_mul_of_nonneg_right hrep_dom (pow_nonneg hε.le (2 * k₀))]
    have hint_nn : 0 ≤ ∫ x, φ x * (x - M₁) ^ (2 * k₀) * q x s :=
      integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (ppShiftMort_nonneg hsol hreg hs.1 x)
        (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k₀)) (hq_nn x)
    have hrem2_bd : |∫ y, (y - M₁) ^ 2 * taylorRemainder2 φ M₁ y * q y s| ≤ 3 * M_R * K₂ * ε ^ 2 :=
      abs_taylorRem_pp_moment_le 2 hsol hreg hpoly hε1 hK₁ hK₁₂ hk₀ le_rfl (by omega) hs.1
        (hρ_bd s hs_Icc) (hC_bd s hs_Icc) hM1_L1_le hM2_3 hM2k_3
    have hrem3_bd : |∫ y, (y - M₁) ^ 3 * taylorRemainder2 φ M₁ y * q y s| ≤ 3 * M_R * K₂ * ε ^ 2 :=
      (abs_taylorRem_pp_moment_le 3 hsol hreg hpoly hε1 hK₁ hK₁₂ hk₀ (by omega) (by omega) hs.1
        (hρ_bd s hs_Icc) (hC_bd s hs_Icc) hM1_L1_le hM2_3 hM2k_3).trans
        (by have := pow_le_pow_of_le_one hε.le hε1 (by omega : 2 ≤ 3); dsimp [M_R]; gcongr)
    have hdφ_bd : |deriv φ M₁| ≤ D1 := abs_deriv_ppShiftMort_le hsol hreg hs.1 (hρ_bd s hs_Icc)
      (hC_bd s hs_Icc) (hF'_bd M₁ hM1_L1) (hΔ'_bd M₁ hM1_L1)
    have hM2k1_bd : |centralMoment q (2 * k₀ - 1) s| ≤ 3 * K₂ * ε ^ (2 * k₀ - 1) := by
      linarith only [abs_centralMoment_le_absCentralMoment q (2 * k₀ - 1) s hq_nn,
        absCentralMoment_le_mul_pow_mul hε hK₁ hK₁₂ (by norm_num : (1 : ℝ) ≤ 3)
          hq_int hq_nn hk₀ (l := 2 * k₀ - 1) (by omega) (by omega) hq2k hM2_3 hM2k_3]
    have hterm2 : (∫ y, (y - M₁) ^ 2 * taylorRemainder2 φ M₁ y * q y s) *
        centralMoment q (2 * k₀) s ≤ 6 * M_R * K₂ ^ 2 * ε ^ (2 * k₀ + 1) := by
      have hpow : ε ^ 2 * ε ^ (2 * k₀) ≤ ε ^ (2 * k₀ + 1) := by
        rw [← pow_add, show 2 + 2 * k₀ = (2 * k₀ + 1) + 1 by omega, pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hε.le _) hε1
      exact (((mul_le_mul_of_nonneg_right (le_abs_self _) hM2k_nn).trans
        (mul_le_mul hrem2_bd (hM2k_bd s hs_Icc) hM2k_nn (by positivity))).trans_eq
        (show _ = 6 * M_R * K₂ ^ 2 * (ε ^ 2 * ε ^ (2 * k₀)) by ring)).trans (by gcongr)
    have hterm3 : (2 * k₀ : ℝ) * (deriv φ M₁ * centralMoment q 2 s +
        ∫ y, (y - M₁) ^ 3 * taylorRemainder2 φ M₁ y * q y s) * centralMoment q (2 * k₀ - 1) s ≤
        (2 * k₀ : ℝ) * (3 * D1 + 3 * M_R) * 3 * K₂ ^ 2 * ε ^ (2 * k₀ + 1) := by
      have hM2_nn := centralMoment_even_nonneg hq_nn 1
      have hM2_K2 : centralMoment q 2 s ≤ 3 * K₂ * ε ^ 2 := by
        linarith only [hM2_bd s hs_Icc, mul_le_mul_of_nonneg_right hK₁₂ (sq_nonneg ε)]
      have hmid : |deriv φ M₁ * centralMoment q 2 s +
          ∫ y, (y - M₁) ^ 3 * taylorRemainder2 φ M₁ y * q y s| ≤
          (3 * D1 + 3 * M_R) * K₂ * ε ^ 2 := by
        have h1 : |deriv φ M₁ * centralMoment q 2 s| ≤ 3 * D1 * K₂ * ε ^ 2 := by
          rw [abs_mul, abs_of_nonneg hM2_nn]
          exact (mul_le_mul hdφ_bd hM2_K2 hM2_nn hD1_nn).trans_eq (by ring)
        linarith only [abs_add_le (deriv φ M₁ * centralMoment q 2 s)
          (∫ y, (y - M₁) ^ 3 * taylorRemainder2 φ M₁ y * q y s), h1, hrem3_bd]
      have hpow : ε ^ 2 * ε ^ (2 * k₀ - 1) = ε ^ (2 * k₀ + 1) := by rw [← pow_add]; congr 1; omega
      have hprod := mul_le_mul hmid hM2k1_bd (abs_nonneg _) (by positivity)
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_mul _ _).le.trans hprod))
        (by positivity)).trans_eq (by rw [← hpow]; ring)
    have hrem_tot : (∫ y, (y - M₁) ^ 2 * taylorRemainder2 φ M₁ y * q y s) *
          centralMoment q (2 * k₀) s +
        (2 * k₀ : ℝ) * (deriv φ M₁ * centralMoment q 2 s +
          ∫ y, (y - M₁) ^ 3 * taylorRemainder2 φ M₁ y * q y s) *
            centralMoment q (2 * k₀ - 1) s ≤ (η / 2) * K₂ * ε ^ (2 * k₀) := by
      have hpow : ε ^ (2 * k₀ + 1) = ε * ε ^ (2 * k₀) := by rw [pow_succ, mul_comm]
      have hsum := (add_le_add hterm2 hterm3).trans_eq
        (show _ = C_rem * K₂ ^ 2 * ε ^ (2 * k₀ + 1) by dsimp [C_rem]; ring)
      exact (hsum.trans_eq (by rw [hpow]; ring)).trans
        (mul_le_mul_of_nonneg_right hrem_small (pow_nonneg hε.le _))
    have hdamp : (η - (r₁ * (1 - 2 / (4 : ℝ) ^ k₀) - φ M₁)) * centralMoment q (2 * k₀) s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hφ_M1_le]) hM2k_nn
    simp_rw [show ∀ x, predatorPreyMortality f δ h n x s + (κ₁ - κ_star) * popSize n s = φ x from
      fun _ ↦ rfl]
    let A := r₁ * ((∫ x, (x - M₁) ^ (2 * k₀) * reproductionOp ε (fun y ↦ q y s) x) -
        centralMoment q (2 * k₀) s) - ((∫ x, φ x * (x - M₁) ^ (2 * k₀) * q x s) -
        (∫ y, φ y * q y s) * centralMoment q (2 * k₀) s)
    let B := (∫ x, x * φ x * q x s) - (∫ y, φ y * q y s) * M₁
    have hnum_le : A + (2 * k₀ : ℝ) * B * centralMoment q (2 * k₀ - 1) s +
        η * centralMoment q (2 * k₀) s ≤ (3 / 2) * η * K₂ * ε ^ (2 * k₀) := by
      dsimp only [A, B]; rw [hrep', ht1, ht0]; linarith only [hrep_r1, hrem_tot, hdamp, hint_nn]
    have hlhs : A / ε ^ 2 - (2 * k₀ : ℝ) * (-B / ε ^ 2) * centralMoment q (2 * k₀ - 1) s +
        η / ε ^ 2 * centralMoment q (2 * k₀) s =
        (A + (2 * k₀ : ℝ) * B * centralMoment q (2 * k₀ - 1) s +
          η * centralMoment q (2 * k₀) s) / ε ^ 2 := by field_simp [hε.ne']; ring
    simpa only [Nat.cast_mul, Nat.cast_ofNat, ← hlhs] using
      div_le_div_of_nonneg_right hnum_le (sq_nonneg ε)
  choose u' hu'_d hu'_ineq using hstep
  have hduh := le_duhamel_const_of_hasDerivWithinAt_Ici hT
    ((continuousOn_centralMoment hsol_sh (2 * k₀)).mono Icc_subset_Ici_self) continuousOn_const
    (u' := fun s ↦ if hs : s ∈ Ico 0 T then u' s hs else 0)
    (fun s hs ↦ by simpa [hs] using hu'_d s hs) (fun s hs ↦ by simpa [hs] using hu'_ineq s hs) ht
  rw [intervalIntegral.integral_const_mul,
    integral_exp_neg_const_eq (div_pos hη (sq_pos_of_pos hε))] at hduh
  have hsimp : B_const * ((1 - Real.exp (-(η / ε ^ 2) * t)) / (η / ε ^ 2)) =
      (3 / 2) * K₂ * ε ^ (2 * k₀) * (1 - Real.exp (-(η / ε ^ 2) * t)) := by
    dsimp [B_const]; field_simp [hη.ne', hε.ne']
  have h0_mul := mul_le_mul_of_nonneg_right
    (hinit_2k.trans (mul_le_mul_of_nonneg_right hC₁K₂ (pow_nonneg hε.le (2 * k₀))))
    (Real.exp_pos (-(η / ε ^ 2) * t)).le
  nlinarith only [hduh, hsimp, h0_mul, Real.exp_pos (-(η / ε ^ 2) * t),
    mul_pos hK₂_pos (pow_pos hε (2 * k₀))]

/-! ### 4. Finite-Horizon Strict Second-Moment Closure on `[0, T]` -/

/-- Strict finite-horizon closure of `|centralMoment (traitDist n) 2 t - ε ^ 2|` on `[0, T]`
using `hasDerivWithinAt_centralMoment` at `m = 2` and Taylor expansion of `ppShiftMort`. -/
theorem predatorPrey_secondMoment_lt_on_Icc
    {r₁ κ₁ h κ_star A_m x_star L₁ ρ_max C_max F'_max Δ'_max : ℝ} {p k₀ : ℕ}
    {f δ : ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (_hL₁ : 0 < L₁) (hρ : 0 ≤ ρ_max) (hC : 0 ≤ C_max) (hF' : 0 ≤ F'_max) (hΔ' : 0 ≤ Δ'_max)
    (hF'_bd : ∀ x ∈ Icc (x_star - L₁) (x_star + L₁), |deriv f x| ≤ F'_max)
    (hΔ'_bd : ∀ x ∈ Icc (x_star - L₁) (x_star + L₁), |deriv δ x| ≤ Δ'_max)
    (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀) :
    ∃ C_2 ≥ 0, ∀ {ε T C₁ K₁ K₂ θ : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ},
      0 ≤ T → IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
      ε ≤ 1 → 0 < θ → θ < 1 → 0 ≤ C₁ → C₁ + 2 < K₁ → K₁ ≤ K₂ →
      centralMoment (traitDist n) (2 * k₀) 0 ≤ C₁ * ε ^ (2 * k₀) →
      (2 * C_2 / r₁) * K₂ ^ 2 * ε ^ θ < K₁ →
      (∀ t ∈ Icc 0 T, popSize n t ≤ ρ_max) →
      (∀ t ∈ Icc 0 T, traitAverage f (traitDist n) t ≤ C_max) →
      (∀ t ∈ Icc 0 T, |meanTrait (traitDist n) t - x_star| ≤ L₁) →
      (∀ t ∈ Icc 0 T, centralMoment (traitDist n) 2 t ≤ 3 * K₁ * ε ^ 2) →
      (∀ t ∈ Icc 0 T, centralMoment (traitDist n) (2 * k₀) t ≤ 2 * K₂ * ε ^ (2 * k₀)) →
      ∀ t ∈ Icc 0 T,
        |centralMoment (traitDist n) 2 t - ε ^ 2| <
          K₁ * ε ^ 2 * (Real.exp (-(r₁ / (2 * ε ^ 2)) * t) + ε ^ (1 - θ)) := by
  let M_R : ℝ := ((C_max * ρ_max + ρ_max) * A_m * (2 : ℝ) ^ p / 2) * (2 + (|x_star| + L₁) ^ p)
  let D1 : ℝ := C_max * ρ_max * F'_max + ρ_max * Δ'_max; let C_2 : ℝ := 3 * D1 + 12 * M_R
  have hAm := (hasPredatorPreyPolyGrowth_iff.mp hpoly).2.1
  have hMR_nn : 0 ≤ M_R := by dsimp [M_R]; positivity
  have hD1_nn : 0 ≤ D1 := by dsimp [D1]; positivity
  refine ⟨C_2, by dsimp [C_2]; positivity, ?_⟩
  intro ε T C₁ K₁ K₂ θ n₀ n hT hsol hε1 hθ0 hθ1 hC₁ hK₁_gt hK₁₂ hinit_2k hε_small
    hρ_bd hC_bd hM1_bd hM2_bd hM2k_bd t ht
  have hε : 0 < ε := (isPredatorPreySolution_iff.mp hsol).1
  have hr₁ : 0 < r₁ := (hasPredatorPreyRateRegularity_iff.mp hreg).1
  have hK₁ : 1 ≤ K₁ := by linarith only [hC₁, hK₁_gt]
  have hK₂_pos : 0 < K₂ := by linarith only [hK₁, hK₁₂]
  have hss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  have hsol_sh := isSingleSpeciesSolution_predatorPrey_shift hsol (κ₁ - κ_star)
  obtain ⟨hm_cont, hm_poly⟩ := continuousOn_and_poly_ppShiftMort_Icc hsol hreg hpoly hT
  let v : ℝ → ℝ := fun s ↦ centralMoment (traitDist n) 2 s - ε ^ 2
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    ((continuousOn_centralMoment hsol_sh 2).mono Icc_subset_Ici_self).sub continuousOn_const
  let c_rate : ℝ := r₁ / (2 * ε ^ 2); let B_2 : ℝ := C_2 * K₂ ^ 2 * ε
  have hc_pos : 0 < c_rate := div_pos hr₁ (by positivity)
  have hstep : ∀ s ∈ Ico 0 T,
      ∃ v' : ℝ, HasDerivWithinAt v v' (Ici 0) s ∧ |v' + c_rate * v s| ≤ B_2 := by
    intro s hs; have hs_Icc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    refine ⟨_, (hasDerivWithinAt_centralMoment hsol_sh hT continuousOn_const hm_cont hm_poly
      (m := 2) (by norm_num) hs).sub_const (ε ^ 2), ?_⟩
    set q := traitDist n; set M₁ := meanTrait q s
    set φ : ℝ → ℝ := fun x ↦ ppShiftMort κ₁ h κ_star f δ n x s
    have hq_int := integrable_traitDist_of_pp hsol hs.1
    have hq_nn := traitDist_nonneg_of_pp hsol hs.1; have hq1 := hss.integral_traitDist_eq_one hs.1
    have hq2 := integrable_pow_abs_mul_traitDist_of_pp hsol 2 hs.1
    have hq2k := integrable_pow_abs_mul_traitDist_of_pp hsol (2 * k₀) hs.1
    have hc1 : centralMoment q (2 - 1) s = 0 := centralMoment_one hq1 (by
      simpa only [sub_zero, pow_one] using integrable_sub_pow_mul_of_le hq_int
        (integrable_pow_abs_mul_traitDist_of_pp hsol 1 hs.1) 0 le_rfl)
    have hrep := integral_sq_sub_mean_mul_reproductionOp hε hq_int hq1 hq2
    rw [← meanTrait_apply, ← centralMoment_apply] at hrep
    obtain ⟨_, _, ht2⟩ := ppShiftMort_taylor_identities hsol hreg hpoly hs.1
    simp_rw [show ∀ x, predatorPreyMortality f δ h n x s + (κ₁ - κ_star) * popSize n s = φ x from
      fun _ ↦ rfl]
    have hsum_eq :
        ((r₁ * ((∫ x, (x - M₁) ^ 2 * reproductionOp ε (fun y ↦ q y s) x) - centralMoment q 2 s) -
            ((∫ x, φ x * (x - M₁) ^ 2 * q x s) - (∫ y, φ y * q y s) * centralMoment q 2 s)) /
          ε ^ 2 - (2 : ℕ) * (-((∫ x, x * φ x * q x s) - (∫ y, φ y * q y s) * M₁) / ε ^ 2) *
            centralMoment q (2 - 1) s) + c_rate * v s =
        -(((∫ x, φ x * (x - M₁) ^ 2 * q x s) - (∫ y, φ y * q y s) * centralMoment q 2 s) /
          ε ^ 2) := by rw [hc1, hrep]; dsimp [c_rate, v]; field_simp [hε.ne']; ring
    rw [hsum_eq, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hε), ht2,
      div_le_iff₀ (sq_pos_of_pos hε)]
    have hM1_mem := mem_Icc_of_abs_sub_le (hM1_bd s hs_Icc)
    have hM2_3 : centralMoment q 2 s ≤ K₁ * ε ^ 2 * 3 := by linarith only [hM2_bd s hs_Icc]
    have hM2k_3 : centralMoment q (2 * k₀) s ≤ K₂ * ε ^ (2 * k₀) * 3 := by
      linarith only [hM2k_bd s hs_Icc, mul_nonneg hK₂_pos.le (pow_nonneg hε.le (2 * k₀))]
    have hdφ_bd : |deriv φ M₁| ≤ D1 := abs_deriv_ppShiftMort_le hsol hreg hs.1 (hρ_bd s hs_Icc)
      (hC_bd s hs_Icc) (hF'_bd M₁ hM1_mem) (hΔ'_bd M₁ hM1_mem)
    have hM3_bd : |centralMoment q 3 s| ≤ 3 * K₂ * ε ^ 3 := by
      linarith only [abs_centralMoment_le_absCentralMoment q 3 s hq_nn,
        absCentralMoment_le_mul_pow_mul hε hK₁ hK₁₂ (by norm_num : (1 : ℝ) ≤ 3)
          hq_int hq_nn hk₀ (l := 3) (by omega) (by omega) hq2k hM2_3 hM2k_3]
    have hr4 := abs_taylorRem_pp_moment_le 4 hsol hreg hpoly hε1 hK₁ hK₁₂ hk₀ (by omega)
      (by omega) hs.1 (hρ_bd s hs_Icc) (hC_bd s hs_Icc) (hM1_bd s hs_Icc) hM2_3 hM2k_3
    have hr2 := abs_taylorRem_pp_moment_le 2 hsol hreg hpoly hε1 hK₁ hK₁₂ hk₀ le_rfl (by omega)
      hs.1 (hρ_bd s hs_Icc) (hC_bd s hs_Icc) (hM1_bd s hs_Icc) hM2_3 hM2k_3
    have hM2_nn := centralMoment_even_nonneg hq_nn 1
    have hM2_K2 : centralMoment q 2 s ≤ 3 * K₂ * ε ^ 2 := by
      linarith only [hM2_bd s hs_Icc, mul_le_mul_of_nonneg_right hK₁₂ (sq_nonneg ε)]
    have hK2_sq : K₂ ≤ K₂ ^ 2 := by nlinarith only [hK₁, hK₁₂]
    have hε4_le : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε1 (by omega)
    have h1 : |deriv φ M₁ * centralMoment q 3 s| ≤ 3 * D1 * K₂ ^ 2 * ε ^ 3 := by
      have h1a : |deriv φ M₁ * centralMoment q 3 s| ≤ 3 * D1 * K₂ * ε ^ 3 :=
        ((abs_mul _ _).le.trans (mul_le_mul hdφ_bd hM3_bd (abs_nonneg _) hD1_nn)).trans_eq (by ring)
      exact h1a.trans (by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK2_sq (pow_nonneg hε.le 3))
          (show 0 ≤ 3 * D1 by positivity)
        linarith only [this])
    have h2 : |∫ x, (x - M₁) ^ 4 * taylorRemainder2 φ M₁ x * q x s| ≤
        3 * M_R * K₂ ^ 2 * ε ^ 3 := hr4.trans (by dsimp [M_R]; gcongr)
    have h3 : |(∫ x, (x - M₁) ^ 2 * taylorRemainder2 φ M₁ x * q x s) * centralMoment q 2 s| ≤
        9 * M_R * K₂ ^ 2 * ε ^ 3 := by
      rw [abs_mul, abs_of_nonneg hM2_nn]
      exact ((mul_le_mul hr2 hM2_K2 hM2_nn (by positivity)).trans_eq
        (show _ = 9 * M_R * K₂ ^ 2 * ε ^ 4 by ring)).trans (by gcongr)
    have ha := abs_sub (deriv φ M₁ * centralMoment q 3 s +
      ∫ x, (x - M₁) ^ 4 * taylorRemainder2 φ M₁ x * q x s)
      ((∫ x, (x - M₁) ^ 2 * taylorRemainder2 φ M₁ x * q x s) * centralMoment q 2 s)
    have hb := abs_add_le (deriv φ M₁ * centralMoment q 3 s)
      (∫ x, (x - M₁) ^ 4 * taylorRemainder2 φ M₁ x * q x s)
    have hB2_eq : C_2 * K₂ ^ 2 * ε ^ 3 = B_2 * ε ^ 2 := by dsimp [B_2]; ring
    dsimp [C_2] at hB2_eq; linarith only [ha, hb, h1, h2, h3, hB2_eq]
  choose v' hv'_d hv'_bd using hstep
  have hduh_pos := le_duhamel_const_of_hasDerivWithinAt_Ici hT hv_cont continuousOn_const
    (c := c_rate) (u' := fun s ↦ if hs : s ∈ Ico 0 T then v' s hs else 0) (b := fun _ ↦ B_2)
    (fun s hs ↦ by simpa [hs] using hv'_d s hs)
    (fun s hs ↦ by simp only [hs, ↓reduceDIte]; exact (le_abs_self _).trans (hv'_bd s hs)) ht
  have hduh_neg := le_duhamel_const_of_hasDerivWithinAt_Ici hT hv_cont.neg continuousOn_const
    (c := c_rate) (u' := fun s ↦ if hs : s ∈ Ico 0 T then -v' s hs else 0) (b := fun _ ↦ B_2)
    (fun s hs ↦ by simpa [hs] using (hv'_d s hs).neg) (fun s hs ↦ by
      simp only [hs, ↓reduceDIte, Pi.neg_apply]
      linarith only [(neg_le_abs _).trans (hv'_bd s hs)]) ht
  have hint_le : (∫ s in (0 : ℝ)..t, B_2 * Real.exp (-c_rate * (t - s))) ≤ B_2 / c_rate := by
    rw [intervalIntegral.integral_const_mul, integral_exp_neg_const_eq hc_pos]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (show 1 - Real.exp (-c_rate * t) ≤ 1 by linarith [Real.exp_pos (-c_rate * t)]) hc_pos.le)
      (by dsimp [B_2, C_2]; positivity)).trans_eq (by ring)
  have hv_abs : |v t| ≤ |v 0| * Real.exp (-c_rate * t) + B_2 / c_rate := by
    rw [abs_le]; simp only [Pi.neg_apply] at hduh_neg
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self (v 0)) (Real.exp_pos (-c_rate * t)).le
    have h2 := mul_le_mul_of_nonneg_right (neg_le_abs (v 0)) (Real.exp_pos (-c_rate * t)).le
    exact ⟨by linarith only [hduh_neg, hint_le, h2], by linarith only [hduh_pos, hint_le, h1]⟩
  have hM2_0_le := centralMoment_two_le_of_even_moment hε (by omega)
    (integrable_traitDist_of_pp hsol le_rfl) (traitDist_nonneg_of_pp hsol le_rfl)
    (hss.integral_traitDist_eq_one le_rfl)
    (integrable_pow_abs_mul_traitDist_of_pp hsol (2 * k₀) le_rfl) hinit_2k
  have hv0_le : |v 0| ≤ (C₁ + 2) * ε ^ 2 := by
    have hM2_0_nn := centralMoment_even_nonneg (traitDist_nonneg_of_pp hsol le_rfl) 1
    dsimp [v]; rw [abs_le]; constructor <;> nlinarith only [hM2_0_le, hM2_0_nn, hC₁, sq_nonneg ε]
  have hterm1 : |v 0| * Real.exp (-c_rate * t) ≤ K₁ * ε ^ 2 * Real.exp (-c_rate * t) :=
    mul_le_mul_of_nonneg_right (hv0_le.trans (by nlinarith only [hK₁_gt, sq_nonneg ε]))
      (Real.exp_pos _).le
  have hterm2 : B_2 / c_rate < K₁ * ε ^ 2 * ε ^ (1 - θ) := by
    have hpow : ε ^ θ * ε ^ (1 - θ) = ε := by rw [← Real.rpow_add hε, add_sub_cancel, Real.rpow_one]
    have hdiv : B_2 / c_rate = ((2 * C_2 / r₁) * K₂ ^ 2 * ε ^ θ) * (ε ^ 2 * ε ^ (1 - θ)) := by
      have h1 : B_2 / c_rate = (2 * C_2 / r₁) * K₂ ^ 2 * ε ^ 3 := by
        dsimp [B_2, c_rate]; field_simp [hr₁.ne', hε.ne']
      have h3 : ε ^ 3 = ε ^ θ * (ε ^ 2 * ε ^ (1 - θ)) := by
        calc ε ^ 3 = ε ^ 2 * ε := by ring
          _ = ε ^ 2 * (ε ^ θ * ε ^ (1 - θ)) := by rw [hpow]
          _ = ε ^ θ * (ε ^ 2 * ε ^ (1 - θ)) := by ring
      rw [h1, h3]; ring
    rw [hdiv]
    exact (mul_lt_mul_of_pos_right hε_small
      (mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos hε _))).trans_eq (by ring)
  dsimp [v, c_rate] at hv_abs hterm1 hterm2 ⊢; linarith only [hv_abs, hterm1, hterm2]

/-! ### 5. Finite-Horizon Strict Mean-Trait Tracking Closure on `[0, T]` -/

private lemma predatorPreyMean_sub_le_of_rem_fn {T h x_star L₁ L₂ L₃ A₀ A_Φ : ℝ}
    {f δ I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ} {Z₁ Z₂ rem₁ rem₂ E_fn : ℝ → ℝ}
    (hT : 0 ≤ T) (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    (hE_cont : ContinuousOn E_fn (Icc 0 T))
    (hZ₁ : ContinuousOn Z₁ (Icc 0 T)) (hZ₂ : ContinuousOn Z₂ (Icc 0 T))
    (hZ₁_mem : ∀ t ∈ Icc 0 T, Z₁ t ∈ Ioo (x_star - L₁) (x_star + L₁))
    (hZ₂_mem : ∀ t ∈ Icc 0 T, Z₂ t ∈ Ioo (x_star - L₁) (x_star + L₁))
    (hZ₁_d : ∀ t ∈ Ico 0 T, HasDerivWithinAt Z₁ (-predatorPreyEffGrad f δ I_fn h (Z₁ t) + rem₁ t)
      (Ici 0) t)
    (hZ₂_d : ∀ t ∈ Ico 0 T, HasDerivWithinAt Z₂ (-predatorPreyEffGrad f δ I_fn h (Z₂ t) + rem₂ t)
      (Ici 0) t)
    (hrem : ∀ t ∈ Ico 0 T, |rem₁ t - rem₂ t| ≤ E_fn t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |Z₁ t - Z₂ t| ≤ |Z₁ 0 - Z₂ 0| * Real.exp (-A_Φ * t) +
      ∫ s in (0 : ℝ)..t, E_fn s * Real.exp (-A_Φ * (t - s)) := by
  have hA_pos := (hasPredatorPreyConvexity_iff.mp hconv).2.2.2.2.1
  let D : ℝ → ℝ := fun s ↦ Z₁ s - Z₂ s
  let RHS : ℝ := |D 0| * Real.exp (-A_Φ * t) + ∫ s in (0 : ℝ)..t, E_fn s * Real.exp (-A_Φ * (t - s))
  have hsmooth : ∀ ζ > 0, Real.sqrt (D t ^ 2 + ζ ^ 2) ≤ RHS + ζ := fun ζ hζ ↦ by
    let v : ℝ → ℝ := fun s ↦ Real.sqrt (D s ^ 2 + ζ ^ 2)
    let D' : ℝ → ℝ := fun s ↦ -(predatorPreyEffGrad f δ I_fn h (Z₁ s) -
      predatorPreyEffGrad f δ I_fn h (Z₂ s)) + (rem₁ s - rem₂ s)
    let v' : ℝ → ℝ := fun s ↦ D s * D' s / v s
    have hv_pos : ∀ s, 0 < v s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
    have hv_d : ∀ s ∈ Ico 0 T, HasDerivWithinAt v (v' s) (Ici 0) s := fun s hs ↦ by
      have hDs := ((hZ₁_d s hs).sub (hZ₂_d s hs)).congr_deriv (show _ = D' s by dsimp [D']; ring)
      have hsq : HasDerivWithinAt (fun x ↦ D x ^ 2 + ζ ^ 2) (2 * D s * D' s) (Ici 0) s :=
        ((hDs.pow 2).add_const (ζ ^ 2)).congr_deriv (by dsimp [D]; ring)
      have hpos_sq : 0 < D s ^ 2 + ζ ^ 2 := by positivity
      exact ((Real.hasDerivAt_sqrt hpos_sq.ne').comp_hasDerivWithinAt s hsq).congr_deriv
        (by dsimp [v', v]; field_simp [(hv_pos s).ne'])
    have hv_ineq : ∀ s ∈ Ico 0 T, v' s + A_Φ * v s ≤ E_fn s + A_Φ * ζ := fun s hs ↦ by
      have hmono := sub_mul_predatorPreyEffGrad_sub_ge hconv
        (hZ₁_mem s ⟨hs.1, hs.2.le⟩) (hZ₂_mem s ⟨hs.1, hs.2.le⟩)
      have hD_le : |D s| ≤ v s :=
        (Real.sqrt_sq_eq_abs (D s)).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg ζ]))
      have hζ_le : ζ ≤ v s :=
        (Real.sqrt_sq hζ.le).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg (D s)]))
      have hnum : D s * D' s + A_Φ * v s ^ 2 ≤ (E_fn s + A_Φ * ζ) * v s := by
        have hrem_bd : D s * (rem₁ s - rem₂ s) ≤ E_fn s * v s :=
          (le_abs_self _).trans ((abs_mul _ _).le.trans
            ((mul_le_mul hD_le (hrem s hs) (abs_nonneg _) (hv_pos s).le).trans_eq (mul_comm _ _)))
        have hζ2 : A_Φ * ζ ^ 2 ≤ A_Φ * ζ * v s := by
          have : ζ ^ 2 ≤ ζ * v s := by rw [sq]; exact mul_le_mul_of_nonneg_left hζ_le hζ.le
          nlinarith only [hA_pos, this]
        have hdeq : D s * D' s + A_Φ * v s ^ 2 = -((Z₁ s - Z₂ s) *
            (predatorPreyEffGrad f δ I_fn h (Z₁ s) - predatorPreyEffGrad f δ I_fn h (Z₂ s))) +
            (Z₁ s - Z₂ s) * (rem₁ s - rem₂ s) + A_Φ * ((Z₁ s - Z₂ s) ^ 2 + ζ ^ 2) := by
          dsimp [D, D', v]; rw [Real.sq_sqrt (by positivity)]; ring
        dsimp [D] at hrem_bd; linarith only [hmono, hrem_bd, hζ2, hdeq,
          show (E_fn s + A_Φ * ζ) * v s = E_fn s * v s + A_Φ * ζ * v s by ring]
      dsimp [v']; linarith only [(div_le_iff₀ (hv_pos s)).mpr hnum,
        show (D s * D' s + A_Φ * v s ^ 2) / v s = D s * D' s / v s + A_Φ * v s by
          field_simp [(hv_pos s).ne']]
    have hduh := le_duhamel_const_of_hasDerivWithinAt_Ici hT
      (Real.continuous_sqrt.comp_continuousOn (((hZ₁.sub hZ₂).pow 2).add continuousOn_const))
      (hE_cont.add continuousOn_const) hv_d hv_ineq ht
    simp only [Pi.add_apply] at hduh
    have hv0 : v 0 ≤ |D 0| + ζ := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [sq_abs (D 0), abs_nonneg (D 0)]⟩
    have hE_int : IntervalIntegrable (fun s ↦ E_fn s * Real.exp (-A_Φ * (t - s))) volume 0 t :=
      ((hE_cont.mono (Icc_subset_Icc_right ht.2)).mul (by fun_prop : Continuous fun s ↦
        Real.exp (-A_Φ * (t - s))).continuousOn).intervalIntegrable_of_Icc ht.1
    have hsplit : (∫ s in (0 : ℝ)..t, (E_fn s + A_Φ * ζ) * Real.exp (-A_Φ * (t - s))) =
        (∫ s in (0 : ℝ)..t, E_fn s * Real.exp (-A_Φ * (t - s))) +
          ζ * (1 - Real.exp (-A_Φ * t)) := by
      rw [show (fun s ↦ (E_fn s + A_Φ * ζ) * Real.exp (-A_Φ * (t - s))) = fun s ↦
          E_fn s * Real.exp (-A_Φ * (t - s)) + (A_Φ * ζ) * Real.exp (-A_Φ * (t - s)) from
        funext fun s ↦ by ring, intervalIntegral.integral_add hE_int
          (Continuous.intervalIntegrable (by fun_prop) 0 t),
        intervalIntegral.integral_const_mul, integral_exp_neg_const_eq hA_pos]
      field_simp [hA_pos.ne']
    rw [hsplit] at hduh
    change v t ≤ v 0 * Real.exp (-A_Φ * t) + _ at hduh
    dsimp [RHS, v] at hduh ⊢
    have hmul0 := mul_le_mul_of_nonneg_right hv0 (Real.exp_pos (-A_Φ * t)).le
    have hcancel : (|D 0| + ζ) * Real.exp (-A_Φ * t) + ζ * (1 - Real.exp (-A_Φ * t)) =
        |D 0| * Real.exp (-A_Φ * t) + ζ := by ring
    dsimp [v] at hmul0; linarith only [hduh, hmul0, hcancel]
  by_contra hlt; push Not at hlt
  have hsm := hsmooth ((|D t| - RHS) / 2) (by dsimp [D, RHS]; linarith only [hlt])
  have hle : |D t| ≤ Real.sqrt (D t ^ 2 + ((|D t| - RHS) / 2) ^ 2) :=
    (Real.sqrt_sq_eq_abs (D t)).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  dsimp [D, RHS] at hsm hle; linarith only [hsm, hle, hlt]

private lemma abs_holling_sub_le {h u v : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u / (1 + h * u) ^ 2 - v / (1 + h * v) ^ 2| ≤ |u - v| := by
  have hd1 : 0 < 1 + h * u := by positivity
  have hd2 : 0 < 1 + h * v := by positivity
  have hden : 0 < (1 + h * u) ^ 2 * (1 + h * v) ^ 2 := by positivity
  rw [show u / (1 + h * u) ^ 2 - v / (1 + h * v) ^ 2 = (u - v) * (1 - h ^ 2 * u * v) /
      ((1 + h * u) ^ 2 * (1 + h * v) ^ 2) by field_simp [hd1.ne', hd2.ne']; ring,
    abs_div, abs_mul, abs_of_pos hden, div_le_iff₀ hden]
  have hnum_le : |1 - h ^ 2 * u * v| ≤ (1 + h * u) ^ 2 * (1 + h * v) ^ 2 := by
    have hprod : h ^ 2 * u * v ≤ (1 + h * u) * (1 + h * v) := by
      nlinarith [mul_nonneg hh hu, mul_nonneg hh hv]
    have hge1 : 1 ≤ (1 + h * u) * (1 + h * v) := by nlinarith [mul_nonneg hh hu, mul_nonneg hh hv]
    have hsq : (1 + h * u) * (1 + h * v) ≤ (1 + h * u) ^ 2 * (1 + h * v) ^ 2 := by
      have : (1 + h * u) ^ 2 * (1 + h * v) ^ 2 = ((1 + h * u) * (1 + h * v)) ^ 2 := by ring
      nlinarith only [hge1, this]
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg (sq_nonneg h) (mul_nonneg hu hv)]
  exact mul_le_mul_of_nonneg_left hnum_le (abs_nonneg (u - v))

private lemma integral_exp_neg_mul_exp_neg_le {A γ t : ℝ} (hA : 0 < A) (hγ : 0 < γ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, Real.exp (-γ * s) * Real.exp (-A * (t - s))) ≤ 1 / γ := by
  have hle : (∫ s in (0 : ℝ)..t, Real.exp (-γ * s) * Real.exp (-A * (t - s))) ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-γ * s) :=
    intervalIntegral.integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) 0 t)
      (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs ↦ by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])) (Real.exp_pos (-γ * s)).le
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun x ↦ -γ⁻¹ * Real.exp (-γ * x))
      (Real.exp (-γ * s)) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun x ↦ -γ * x) (-γ) s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul (-γ)
    exact (((Real.hasDerivAt_exp _).comp s hlin).const_mul (-γ⁻¹)).congr_deriv
      (by field_simp [hγ.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 t), mul_zero, Real.exp_zero, mul_one] at hle
  rw [one_div]; linarith only [hle, show 0 < γ⁻¹ * Real.exp (-γ * t) by positivity]

/-- Strict finite-horizon closure of `|meanTrait (traitDist n) t - Z₀ t| < K₀ * ε ^ (1 - θ)` on
`[0, T]` using the perturbed `A_Φ`-monotone Duhamel inequality with time-dependent boundary-layer
exponentials integrated to `O(ε ^ 2)`. -/
theorem predatorPrey_meanTrait_sub_limit_lt_on_Icc
    {r₁ κ₁ h κ_star A_m x_star L₁ G_star I_L I_U L₂ L₃ A₀ A_Φ ρ_max C_max F_max F'_max Δ'_max : ℝ}
    {p k₀ : ℕ} {f δ I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hρ : 0 ≤ ρ_max) (hC : 0 ≤ C_max) (hF : 0 ≤ F_max) (hF' : 0 ≤ F'_max) (hΔ' : 0 ≤ Δ'_max)
    (hF_bd : ∀ x ∈ Icc (x_star - L₁) (x_star + L₁), |f x| ≤ F_max)
    (hF'_bd : ∀ x ∈ Icc (x_star - L₁) (x_star + L₁), |deriv f x| ≤ F'_max)
    (hΔ'_bd : ∀ x ∈ Icc (x_star - L₁) (x_star + L₁), |deriv δ x| ≤ Δ'_max)
    (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀) :
    ∃ C_small > 0, ∃ C_M1 ≥ 0,
      ∀ {ε T K₀ K₁ K₂ K_init C_init θ : ℝ} {Z₀ n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ},
        0 ≤ T → IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
        ε ≤ 1 → 0 < θ → θ < 1 → 1 ≤ K₁ → K₁ ≤ K₂ → 0 ≤ K_init → 0 ≤ C_init →
        (C_max * ρ_max * F'_max + ρ_max * Δ'_max) * K₁ / A_Φ < K₀ →
        C_small * (K₂ * ε ^ 2 * 3) ≤ I_L / 4 → C_init * ε ≤ I_L / 4 →
        (K_init + C_M1 * (K₂ + C_init)) * ε ^ θ <
          K₀ - (C_max * ρ_max * F'_max + ρ_max * Δ'_max) * K₁ / A_Φ →
        ContinuousOn Z₀ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, Z₀ t ∈ Ioo (x_star - L₁) (x_star + L₁)) →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt Z₀ (-predatorPreyEffGrad f δ I_fn h (Z₀ t)) (Ici 0) t) →
        |meanTrait (traitDist n) 0 - Z₀ 0| ≤ K_init * ε →
        |popSize n 0 - I_fn (meanTrait (traitDist n) 0)| ≤ C_init * ε →
        (∀ t ∈ Icc 0 T, popSize n t ≤ ρ_max) →
        (∀ t ∈ Icc 0 T, traitAverage f (traitDist n) t ≤ C_max) →
        (∀ t ∈ Icc 0 T, |meanTrait (traitDist n) t - x_star| < L₁) →
        (∀ t ∈ Icc 0 T, |centralMoment (traitDist n) 2 t - ε ^ 2| ≤
          K₁ * ε ^ 2 * (Real.exp (-(r₁ / (2 * ε ^ 2)) * t) + ε ^ (1 - θ))) →
        (∀ t ∈ Icc 0 T, centralMoment (traitDist n) (2 * k₀) t ≤ 2 * K₂ * ε ^ (2 * k₀)) →
        ∀ t ∈ Icc 0 T, |meanTrait (traitDist n) t - Z₀ t| < K₀ * ε ^ (1 - θ) := by
  obtain ⟨C_small, hCsm_pos, C_track, hCtr_nn, hpop_track⟩ :=
    popSize_sub_preyEquil_meanTrait_le hreg heq hpoly hρ hC hk₀ hpk₀
  rcases hasPredatorPreyRateRegularity_iff.mp hreg with ⟨hr₁, _, hh, _, hf3, hδ3, hf_nn, _⟩
  rcases hasPredatorPreyEquilibrium_iff.mp heq with ⟨hL₁, hG_pos, hIL_pos, _, _, heq_I, _⟩
  have hA_pos := (hasPredatorPreyConvexity_iff.mp hconv).2.2.2.2.1
  have hAm := (hasPredatorPreyPolyGrowth_iff.mp hpoly).2.1
  let D1 : ℝ := C_max * ρ_max * F'_max + ρ_max * Δ'_max; let L_I : ℝ := F'_max * F_max + Δ'_max
  let C_f : ℝ := (A_m * (2 : ℝ) ^ p / 2) * (2 + (|x_star| + L₁) ^ p)
  let M_R : ℝ := ((C_max * ρ_max + ρ_max) * A_m * (2 : ℝ) ^ p / 2) * (2 + (|x_star| + L₁) ^ p)
  let C_K2 : ℝ := (F'_max * ρ_max * (3 * C_f) + L_I * (3 * C_track) + 3 * M_R) / A_Φ + 2 * D1 / r₁
  let C_Ci : ℝ := 4 * L_I / (G_star * I_L); let C_M1 : ℝ := max C_K2 C_Ci
  have hD1_nn : 0 ≤ D1 := by dsimp [D1]; positivity
  have hLI_nn : 0 ≤ L_I := by dsimp [L_I]; positivity
  have hCf_nn : 0 ≤ C_f := by dsimp [C_f]; positivity
  have hMR_nn : 0 ≤ M_R := by dsimp [M_R]; positivity
  refine ⟨C_small, hCsm_pos, C_M1, le_trans (by dsimp [C_Ci]; positivity) (le_max_right _ _), ?_⟩
  intro ε T K₀ K₁ K₂ K_init C_init θ Z₀ n₀ n hT hsol hε1 hθ0 hθ1 hK₁ hK₁₂ hKinit_nn hCinit_nn
    hK₀_gt hsm1 hsm2 hε_small hZ₀_cont hZ₀_mem hZ₀_d hM1_0 hρ_0 hρ_bd hC_bd hM1_bd hM2_sub hM2k_bd
    t ht
  have hε : 0 < ε := (isPredatorPreySolution_iff.mp hsol).1
  have hK₂_pos : 0 < K₂ := by linarith only [hK₁, hK₁₂]
  have hsol_sh := isSingleSpeciesSolution_predatorPrey_shift hsol (κ₁ - κ_star)
  obtain ⟨hm_cont, hm_poly⟩ := continuousOn_and_poly_ppShiftMort_Icc hsol hreg hpoly hT
  have hM2_3 : ∀ s ∈ Icc 0 T, centralMoment (traitDist n) 2 s ≤ K₁ * ε ^ 2 * 3 := fun s hs ↦ by
    linarith only [centralMoment_two_le_three_mul hε hε1 hr₁ hK₁ hθ1 hs.1 (hM2_sub s hs)]
  have hM2k_3 : ∀ s ∈ Icc 0 T, centralMoment (traitDist n) (2 * k₀) s ≤ K₂ * ε ^ (2 * k₀) * 3 :=
    fun s hs ↦ by linarith only [hM2k_bd s hs, mul_nonneg hK₂_pos.le (pow_nonneg hε.le (2 * k₀))]
  have hpop_bd := hpop_track hT hsol hε1 hK₁ hK₁₂ (by norm_num : (1 : ℝ) ≤ 3) hsm1 hsm2
    hρ_bd hC_bd hM1_bd hM2_3 hM2k_3 hρ_0
  let E₀ : ℝ := D1 * K₁ * ε ^ (1 - θ) +
    (F'_max * ρ_max * (3 * C_f) + L_I * (3 * C_track) + 3 * M_R) * K₂ * ε
  let E₁ : ℝ := L_I * C_init * ε; let E₂ : ℝ := D1 * K₁
  let γ₁ : ℝ := G_star * I_L / (4 * ε ^ 2); let γ₂ : ℝ := r₁ / (2 * ε ^ 2)
  have hγ₁ : 0 < γ₁ := div_pos (mul_pos hG_pos hIL_pos) (by positivity)
  have hγ₂ : 0 < γ₂ := div_pos hr₁ (by positivity)
  let E_fn : ℝ → ℝ := fun s ↦ E₀ + E₁ * Real.exp (-γ₁ * s) + E₂ * Real.exp (-γ₂ * s)
  let rem₁ : ℝ → ℝ := fun s ↦ predatorPreyEffGrad f δ I_fn h (meanTrait (traitDist n) s) -
    ((∫ x, x * ppShiftMort κ₁ h κ_star f δ n x s * traitDist n x s) -
      (∫ y, ppShiftMort κ₁ h κ_star f δ n y s * traitDist n y s) *
        meanTrait (traitDist n) s) / ε ^ 2
  have hM1_d : ∀ s ∈ Ico 0 T, HasDerivWithinAt (meanTrait (traitDist n))
      (-predatorPreyEffGrad f δ I_fn h (meanTrait (traitDist n) s) + rem₁ s) (Ici 0) s := by
    intro s hs
    have hd := hasDerivWithinAt_meanTrait hsol_sh hT continuousOn_const hm_cont hm_poly hs
    refine hd.congr_deriv ?_
    have hsh : ∀ x, predatorPreyMortality f δ h n x s + (κ₁ - κ_star) * popSize n s =
        ppShiftMort κ₁ h κ_star f δ n x s := fun _ ↦ rfl
    simp_rw [hsh]; dsimp [rem₁]; ring
  have hrem_bd : ∀ s ∈ Ico 0 T, |rem₁ s - 0| ≤ E_fn s := by
    intro s hs; rw [sub_zero]; have hs_Icc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    set q := traitDist n; set M₁ := meanTrait q s
    set φ : ℝ → ℝ := fun x ↦ ppShiftMort κ₁ h κ_star f δ n x s
    obtain ⟨_, ht1, _⟩ := ppShiftMort_taylor_identities hsol hreg hpoly hs.1
    rw [show rem₁ s = (predatorPreyEffGrad f δ I_fn h M₁ - deriv φ M₁) -
          deriv φ M₁ * ((centralMoment q 2 s - ε ^ 2) / ε ^ 2) -
          (∫ x, (x - M₁) ^ 3 * taylorRemainder2 φ M₁ x * q x s) / ε ^ 2 by
      dsimp [rem₁]; rw [ht1]; field_simp [hε.ne']; ring]
    have hM1_Ioo := mem_Ioo_of_abs_sub_lt (hM1_bd s hs_Icc)
    have hM1_Icc : M₁ ∈ Icc (x_star - L₁) (x_star + L₁) := ⟨hM1_Ioo.1.le, hM1_Ioo.2.le⟩
    have hA : |predatorPreyEffGrad f δ I_fn h M₁ - deriv φ M₁| ≤
        F'_max * ρ_max * (3 * C_f * K₂ * ε ^ 2) +
          L_I * (C_init * ε * Real.exp (-γ₁ * s) + C_track * (K₂ * 3) * ε ^ 2) := by
      rw [predatorPreyEffGrad_eq ((hf3.differentiable (by norm_num)).differentiableAt)
        ((hδ3.differentiable (by norm_num)).differentiableAt)]
      dsimp [φ]; rw [deriv_ppShiftMort hreg s M₁]
      set I := popSize n s; set C := traitAverage f q s
      have hI_pos := (isPredatorPreySolution_iff.mp hsol).2.2.1 s hs.1
      have hC_nn := traitAverage_f_nonneg hsol hreg hs.1
      have hIfn_pos : 0 < I_fn M₁ := hIL_pos.trans (heq_I M₁ hM1_Ioo).1
      rw [show ((f M₁ / (1 + h * f M₁ * I_fn M₁) ^ 2) * deriv f M₁ - deriv δ M₁) * I_fn M₁ -
            ((C * I / (1 + h * C * I) ^ 2) * deriv f M₁ - I * deriv δ M₁) =
          ((f M₁ * I_fn M₁) / (1 + h * (f M₁ * I_fn M₁)) ^ 2 -
            (C * I) / (1 + h * (C * I)) ^ 2) * deriv f M₁ + deriv δ M₁ * (I - I_fn M₁) by ring]
      have hhol := abs_holling_sub_le hh (mul_nonneg (hf_nn M₁) hIfn_pos.le)
        (mul_nonneg hC_nn hI_pos.le)
      have huv : |f M₁ * I_fn M₁ - C * I| ≤ ρ_max * |C - f M₁| + F_max * |I - I_fn M₁| := by
        rw [show f M₁ * I_fn M₁ - C * I = -(C - f M₁) * I - f M₁ * (I - I_fn M₁) by ring]
        have h1 : |-(C - f M₁) * I - f M₁ * (I - I_fn M₁)| ≤
            |C - f M₁| * I + |f M₁| * |I - I_fn M₁| := (abs_sub _ _).trans_eq (by
              rw [abs_mul, abs_neg, abs_of_nonneg hI_pos.le, abs_mul])
        linarith only [h1, mul_le_mul_of_nonneg_left (hρ_bd s hs_Icc) (abs_nonneg (C - f M₁)),
          mul_le_mul_of_nonneg_right (hF_bd M₁ hM1_Icc) (abs_nonneg (I - I_fn M₁))]
      have hC_err : |C - f M₁| ≤ 3 * C_f * K₂ * ε ^ 2 := by
        have := abs_traitAverage_f_sub_eval_meanTrait_le_sq hsol hreg hpoly hε1 hK₁ hK₁₂
          (by norm_num : (1 : ℝ) ≤ 3) hk₀ (by omega) hs.1 (hM1_bd s hs_Icc).le
          (hM2_3 s hs_Icc) (hM2k_3 s hs_Icc)
        dsimp [C_f]; linarith only [this]
      have hI_err : |I - I_fn M₁| ≤
          C_init * ε * Real.exp (-γ₁ * s) + C_track * (K₂ * 3) * ε ^ 2 := by
        have h0_le := mul_le_mul_of_nonneg_right hρ_0 (Real.exp_pos (-γ₁ * s)).le
        dsimp [γ₁] at h0_le ⊢; linarith only [hpop_bd s hs_Icc, h0_le]
      have hF'M1 := hF'_bd M₁ hM1_Icc; have hΔ'M1 := hΔ'_bd M₁ hM1_Icc
      have hhol_uv := hhol.trans huv
      have h1 : |(f M₁ * I_fn M₁ / (1 + h * (f M₁ * I_fn M₁)) ^ 2 -
            C * I / (1 + h * (C * I)) ^ 2) * deriv f M₁| ≤
          (ρ_max * |C - f M₁| + F_max * |I - I_fn M₁|) * F'_max := by
        rw [abs_mul]; exact mul_le_mul hhol_uv hF'M1 (abs_nonneg _) (by positivity)
      have h2 : |deriv δ M₁ * (I - I_fn M₁)| ≤ Δ'_max * |I - I_fn M₁| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hΔ'M1 (abs_nonneg _)
      have h3 : (ρ_max * |C - f M₁| + F_max * |I - I_fn M₁|) * F'_max +
          Δ'_max * |I - I_fn M₁| = F'_max * ρ_max * |C - f M₁| + L_I * |I - I_fn M₁| := by
        dsimp [L_I]; ring
      have h4 : F'_max * ρ_max * |C - f M₁| + L_I * |I - I_fn M₁| ≤
          F'_max * ρ_max * (3 * C_f * K₂ * ε ^ 2) +
          L_I * (C_init * ε * Real.exp (-γ₁ * s) + C_track * (K₂ * 3) * ε ^ 2) := by
        gcongr
      exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans (h3.le.trans h4)
    have hdφ_bd : |deriv φ M₁| ≤ D1 := abs_deriv_ppShiftMort_le hsol hreg hs.1 (hρ_bd s hs_Icc)
      (hC_bd s hs_Icc) (hF'_bd M₁ hM1_Icc) (hΔ'_bd M₁ hM1_Icc)
    have hB : |deriv φ M₁ * ((centralMoment q 2 s - ε ^ 2) / ε ^ 2)| ≤
        D1 * K₁ * ε ^ (1 - θ) + D1 * K₁ * Real.exp (-γ₂ * s) := by
      rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hε)]
      have hdiv : |centralMoment q 2 s - ε ^ 2| / ε ^ 2 ≤ K₁ * (Real.exp (-γ₂ * s) + ε ^ (1 - θ)) :=
        (div_le_iff₀ (sq_pos_of_pos hε)).mpr (by dsimp [γ₂]; linarith only [hM2_sub s hs_Icc])
      exact (mul_le_mul hdφ_bd hdiv (div_nonneg (abs_nonneg _) (sq_nonneg ε)) hD1_nn).trans_eq
        (by ring)
    have hC_piece : |(∫ x, (x - M₁) ^ 3 * taylorRemainder2 φ M₁ x * q x s) / ε ^ 2| ≤
        3 * M_R * K₂ * ε := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hε), div_le_iff₀ (sq_pos_of_pos hε)]
      exact (abs_taylorRem_pp_moment_le 3 hsol hreg hpoly hε1 hK₁ hK₁₂ hk₀ (by omega) (by omega)
        hs.1 (hρ_bd s hs_Icc) (hC_bd s hs_Icc) (hM1_bd s hs_Icc).le (hM2_3 s hs_Icc)
        (hM2k_3 s hs_Icc)).trans_eq (by dsimp [M_R]; ring)
    have hε2_le : ε ^ 2 ≤ ε := by nlinarith only [hε, hε1]
    have h1 : F'_max * ρ_max * (3 * C_f * K₂ * ε ^ 2) ≤ F'_max * ρ_max * (3 * C_f * K₂ * ε) := by
      gcongr
    have h2 : L_I * (C_track * (K₂ * 3) * ε ^ 2) ≤ L_I * (C_track * (K₂ * 3) * ε) := by gcongr
    have htri1 := abs_sub ((predatorPreyEffGrad f δ I_fn h M₁ - deriv φ M₁) -
      deriv φ M₁ * ((centralMoment q 2 s - ε ^ 2) / ε ^ 2))
      ((∫ x, (x - M₁) ^ 3 * taylorRemainder2 φ M₁ x * q x s) / ε ^ 2)
    have htri2 := abs_sub (predatorPreyEffGrad f δ I_fn h M₁ - deriv φ M₁)
      (deriv φ M₁ * ((centralMoment q 2 s - ε ^ 2) / ε ^ 2))
    dsimp [E_fn, E₀, E₁, E₂]; linarith only [htri1, htri2, hA, hB, hC_piece, h1, h2]
  have hduh := predatorPreyMean_sub_le_of_rem_fn hT hconv (by dsimp [E_fn]; fun_prop)
    ((continuousOn_meanTrait hsol_sh).mono Icc_subset_Ici_self) hZ₀_cont
    (fun s hs ↦ mem_Ioo_of_abs_sub_lt (hM1_bd s hs)) hZ₀_mem hM1_d
    (fun s hs ↦ by simpa only [add_zero] using hZ₀_d s hs) hrem_bd ht
  have hint_split : (∫ s in (0 : ℝ)..t, E_fn s * Real.exp (-A_Φ * (t - s))) ≤
      E₀ / A_Φ + E₁ / γ₁ + E₂ / γ₂ := by
    rw [show (fun s ↦ E_fn s * Real.exp (-A_Φ * (t - s))) = fun s ↦
        (E₀ * Real.exp (-A_Φ * (t - s)) + E₁ * (Real.exp (-γ₁ * s) * Real.exp (-A_Φ * (t - s)))) +
          E₂ * (Real.exp (-γ₂ * s) * Real.exp (-A_Φ * (t - s))) from
      funext fun s ↦ by dsimp [E_fn]; ring,
      intervalIntegral.integral_add ((Continuous.intervalIntegrable (by fun_prop) 0 t).add
        (Continuous.intervalIntegrable (by fun_prop) 0 t))
        (Continuous.intervalIntegrable (by fun_prop) 0 t),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (Continuous.intervalIntegrable (by fun_prop) 0 t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_exp_neg_const_eq hA_pos]
    have hI0 : E₀ * ((1 - Real.exp (-A_Φ * t)) / A_Φ) ≤ E₀ / A_Φ :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (show 1 - Real.exp (-A_Φ * t) ≤ 1 by linarith [Real.exp_pos (-A_Φ * t)]) hA_pos.le)
        (by dsimp [E₀]; positivity)).trans_eq (by ring)
    have hI1 := (mul_le_mul_of_nonneg_left (integral_exp_neg_mul_exp_neg_le hA_pos hγ₁ ht.1)
      (show 0 ≤ E₁ by dsimp [E₁]; positivity)).trans_eq (show E₁ * (1 / γ₁) = E₁ / γ₁ by ring)
    have hI2 := (mul_le_mul_of_nonneg_left (integral_exp_neg_mul_exp_neg_le hA_pos hγ₂ ht.1)
      (show 0 ≤ E₂ by dsimp [E₂]; positivity)).trans_eq (show E₂ * (1 / γ₂) = E₂ / γ₂ by ring)
    linarith only [hI0, hI1, hI2]
  have h0_le : |meanTrait (traitDist n) 0 - Z₀ 0| * Real.exp (-A_Φ * t) ≤ K_init * ε :=
    (mul_le_mul hM1_0 (Real.exp_le_one_iff.mpr (by nlinarith only [hA_pos, ht.1]))
      (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
  have hE1_div : E₁ / γ₁ ≤ C_Ci * C_init * ε := by
    have hε3_le : ε ^ 3 ≤ ε := by simpa using pow_le_pow_of_le_one hε.le hε1 (by omega : 1 ≤ 3)
    rw [show E₁ / γ₁ = C_Ci * C_init * ε ^ 3 by
      dsimp [E₁, γ₁, C_Ci]; field_simp [hG_pos.ne', hIL_pos.ne', hε.ne']]
    have hCCi : 0 ≤ C_Ci := by dsimp [C_Ci]; positivity
    gcongr
  have hE2_div : E₂ / γ₂ ≤ (2 * D1 / r₁) * K₂ * ε := by
    have hε2_le : ε ^ 2 ≤ ε := by nlinarith only [hε, hε1]
    rw [show E₂ / γ₂ = (2 * D1 / r₁) * K₁ * ε ^ 2 by dsimp [E₂, γ₂]; field_simp [hr₁.ne', hε.ne']]
    gcongr
  have hE0_div : E₀ / A_Φ = (D1 * K₁ / A_Φ) * ε ^ (1 - θ) +
      ((F'_max * ρ_max * (3 * C_f) + L_I * (3 * C_track) + 3 * M_R) / A_Φ) * K₂ * ε := by
    dsimp [E₀]; ring
  have hsum_CK2 : ((F'_max * ρ_max * (3 * C_f) + L_I * (3 * C_track) + 3 * M_R) / A_Φ) * K₂ * ε +
      (2 * D1 / r₁) * K₂ * ε = C_K2 * K₂ * ε := by dsimp [C_K2]; ring
  have hCM1_bd : C_K2 * K₂ * ε + C_Ci * C_init * ε ≤ C_M1 * (K₂ + C_init) * ε := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left C_K2 C_Ci) (mul_nonneg hK₂_pos.le hε.le)
    have h2 := mul_le_mul_of_nonneg_right (le_max_right C_K2 C_Ci) (mul_nonneg hCinit_nn hε.le)
    dsimp [C_M1]; linarith only [h1, h2]
  have hpow : ε ^ θ * ε ^ (1 - θ) = ε := by rw [← Real.rpow_add hε, add_sub_cancel, Real.rpow_one]
  have hlt : (K_init + C_M1 * (K₂ + C_init)) * ε < (K₀ - D1 * K₁ / A_Φ) * ε ^ (1 - θ) := by
    rw [show (K_init + C_M1 * (K₂ + C_init)) * ε =
        ((K_init + C_M1 * (K₂ + C_init)) * ε ^ θ) * ε ^ (1 - θ) by rw [mul_assoc, hpow]]
    exact mul_lt_mul_of_pos_right hε_small (Real.rpow_pos_of_pos hε _)
  linarith only [hduh, hint_split, h0_le, hE0_div, hE1_div, hE2_div, hsum_CK2, hCM1_bd, hlt]

/-! ### 6. Global Step 6 Continuity Bootstrap on `[0, ∞)` -/

/-- Global-in-time continuity bootstrap for classical solutions `IsPredatorPreySolution` under
`HasPredatorPreyRateRegularity`, `HasPredatorPreyEquilibrium`, `HasPredatorPreyConvexity`,
`HasPredatorPreyPolyGrowth`, `HasPredatorPreyInitialData`, and
`HasPredatorPreyInitialConcentration`. Produces `ε, n₀, n`-independent constants `ε₀ > 0`,
`K₀ > 0`, `K₁ ≥ 1`, `K₂ ≥ K₁` such that for all `0 < ε < ε₀` and all `t ≥ 0`, the mean trait
stays inside `[x_star - r_M, x_star + r_M]`, `popSize` and `traitAverage f` stay strictly inside
the local product box, the `2 * k₀`-th and second central moments remain concentrated at scale
`ε`, and `meanTrait (traitDist n) t` tracks the global limiting trait `Z₀ t` within
`K₀ * ε ^ (1 - θ)`. -/
theorem predatorPrey_global_bootstrap
    {r₁ κ₁ h κ_star A_m x_star L₁ G_star I_L I_U L₂ L₃ A₀ A_Φ x₀ r_M η C₁ K_init K₃ θ : ℝ}
    {p k₀ : ℕ} {f δ I_fn : ℝ → ℝ} {x_m : ℝ → ℝ → ℝ}
    (hreg : HasPredatorPreyRateRegularity r₁ κ₁ h κ_star f δ)
    (heq : HasPredatorPreyEquilibrium r₁ κ₁ h x_star L₁ G_star I_L I_U f δ I_fn)
    (hconv : HasPredatorPreyConvexity h x_star L₁ L₂ L₃ A₀ A_Φ f δ I_fn x_m)
    (hpoly : HasPredatorPreyPolyGrowth p A_m f δ)
    (hk₀ : 1 < k₀) (hpk₀ : 2 * p + 4 ≤ 2 * k₀)
    (hrM : 0 < r_M) (hrM_lt : r_M < L₁) (hx₀ : |x₀ - x_star| < r_M)
    (hη : 0 < η) (hC₁ : 0 ≤ C₁) (hK_init : 0 ≤ K_init) (hK₃ : 0 ≤ K₃)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ Z₀ : ℝ → ℝ,
      Z₀ 0 = x₀ ∧ ContinuousOn Z₀ (Ici 0) ∧
      (∀ t ≥ 0, Z₀ t ∈ Ioo (x_star - L₁) (x_star + L₁)) ∧
      (∀ t ≥ 0, HasDerivWithinAt Z₀ (-predatorPreyEffGrad f δ I_fn h (Z₀ t)) (Ici 0) t) ∧
      (∀ t ≥ 0, |Z₀ t - x_star| ≤ |x₀ - x_star| * Real.exp (-A_Φ * t)) ∧
      ∃ ε₀ > 0, ∃ K₀ > 0, ∃ K₁ ≥ 1, ∃ K₂ ≥ K₁,
        ∀ {ε C₂ β₀ : ℝ} {n₀ : ℝ → ℝ} {n : ℝ → ℝ → ℝ},
          0 < ε → ε < ε₀ →
          IsPredatorPreySolution ε r₁ κ₁ h f δ n₀ n →
          HasPredatorPreyInitialData x_star L₁ x₀ K_init K₃ ε I_fn n →
          HasPredatorPreyInitialConcentration r₁ κ₁ h κ_star x_star L₁ L₂ L₃ r_M η C₁ C₂ β₀ p k₀ ε
            f δ I_fn n →
          ∀ t ≥ 0,
            |meanTrait (traitDist n) t - x_star| < r_M ∧
            |popSize n t - I_fn x_star| < 3 * L₂ / 4 ∧
            |traitAverage f (traitDist n) t - f x_star| < 3 * L₃ / 4 ∧
            centralMoment (traitDist n) (2 * k₀) t < 2 * K₂ * ε ^ (2 * k₀) ∧
            |centralMoment (traitDist n) 2 t - ε ^ 2| <
              K₁ * ε ^ 2 * (Real.exp (-(r₁ / (2 * ε ^ 2)) * t) + ε ^ (1 - θ)) ∧
            |meanTrait (traitDist n) t - Z₀ t| < K₀ * ε ^ (1 - θ) := by
  rcases hasPredatorPreyEquilibrium_iff.mp heq with ⟨hL₁, hG_pos, hIL, hIL_lt, _, heq_I, _⟩
  rcases hasPredatorPreyConvexity_iff.mp hconv with ⟨_, hL₂, hL₃, _, hA_pos, _, _, _⟩
  have hr₁ := (hasPredatorPreyRateRegularity_iff.mp hreg).1
  have hAm := (hasPredatorPreyPolyGrowth_iff.mp hpoly).2.1
  have hx₀_Ioo := mem_Ioo_of_abs_sub_lt (hx₀.trans hrM_lt)
  obtain ⟨Z₀, hZ0_0, hZ0_cont, hZ0_mem, hZ0_d, hZ0_exp⟩ :=
    exists_predatorPreyLimitingTrait hreg heq hconv hx₀_Ioo
  refine ⟨Z₀, hZ0_0, hZ0_cont, hZ0_mem, hZ0_d, hZ0_exp, ?_⟩
  obtain ⟨F_max, hF_nn, F'_max, hF'_nn, _, _, Δ'_max, hΔ'_nn, hrate_bd⟩ :=
    exists_rateReg_bounds_on_Icc hreg hL₁
  obtain ⟨K_I, hI_lip⟩ := lipschitzOnWith_preyEquil hreg heq
  let ρ_max : ℝ := I_U + L₂; let C_max : ℝ := F_max + L₃
  have hρ_nn : 0 ≤ ρ_max := by dsimp [ρ_max]; linarith only [hIL, hIL_lt, hL₂]
  have hC_nn : 0 ≤ C_max := by dsimp [C_max]; linarith only [hF_nn, hL₃]
  have hF_bd := fun x hx ↦ (hrate_bd x hx).1; have hF'_bd := fun x hx ↦ (hrate_bd x hx).2.1
  have hΔ'_bd := fun x hx ↦ (hrate_bd x hx).2.2.2
  let K₁ : ℝ := C₁ + 3
  have hK₁_ge : 1 ≤ K₁ := by dsimp [K₁]; linarith only [hC₁]
  have hK₁_gt : C₁ + 2 < K₁ := by dsimp [K₁]; linarith
  let M_rep : ℝ := (9 * r₁ * higherMomentRepConst k₀ * K₁ ^ 2) / η
  have hMrep_pos : 0 < M_rep := by dsimp [M_rep]; have := higherMomentRepConst_pos k₀; positivity
  let K₂ : ℝ := max K₁ (M_rep ^ (2 * k₀ - 2)); have hK₁₂ : K₁ ≤ K₂ := le_max_left _ _
  have hK₂_pos : 0 < K₂ := by linarith only [hK₁_ge, hK₁₂]
  have hC₁K₂ : C₁ ≤ K₂ := (show C₁ ≤ K₁ by dsimp [K₁]; linarith).trans hK₁₂
  have hrep_dom : 9 * r₁ * higherMomentRepConst k₀ * K₁ ^ 2 *
      K₂ ^ (((2 * k₀ - 3 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)) ≤ η * K₂ := by
    have hden : (0 : ℝ) < ((2 * k₀ - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    let a : ℝ := ((2 * k₀ - 3 : ℕ) : ℝ) / ((2 * k₀ - 2 : ℕ) : ℝ)
    let b : ℝ := 1 / ((2 * k₀ - 2 : ℕ) : ℝ)
    have hab : a + b = 1 := by
      dsimp [a, b]; rw [← add_div, show ((2 * k₀ - 3 : ℕ) : ℝ) + 1 = ((2 * k₀ - 2 : ℕ) : ℝ) by
        exact_mod_cast (by omega : (2 * k₀ - 3) + 1 = 2 * k₀ - 2), div_self hden.ne']
    have hKb : M_rep ≤ K₂ ^ b := by
      have h1 : (M_rep ^ (2 * k₀ - 2)) ^ b ≤ K₂ ^ b :=
        Real.rpow_le_rpow (pow_nonneg hMrep_pos.le _) (le_max_right K₁ _) (by dsimp [b]; positivity)
      rw [← Real.rpow_natCast M_rep (2 * k₀ - 2), ← Real.rpow_mul hMrep_pos.le,
        show ((2 * k₀ - 2 : ℕ) : ℝ) * b = 1 by dsimp [b]; field_simp [hden.ne'],
        Real.rpow_one] at h1
      exact h1
    have hmul := mul_le_mul_of_nonneg_right hKb (Real.rpow_nonneg hK₂_pos.le a)
    rw [mul_comm (K₂ ^ b), ← Real.rpow_add hK₂_pos, hab, Real.rpow_one] at hmul
    have hsimp : η * (M_rep * K₂ ^ a) = 9 * r₁ * higherMomentRepConst k₀ * K₁ ^ 2 * K₂ ^ a := by
      dsimp [M_rep]; field_simp [hη.ne']
    linarith only [mul_le_mul_of_nonneg_left hmul hη.le, hsimp]
  let D1 : ℝ := C_max * ρ_max * F'_max + ρ_max * Δ'_max; let K₀ : ℝ := D1 * K₁ / A_Φ + 1
  have hK₀_pos : 0 < K₀ := by dsimp [K₀, D1]; positivity
  have hK₀_gt : D1 * K₁ / A_Φ < K₀ := by dsimp [K₀]; linarith
  obtain ⟨C_rem, hCrem_nn, hhi_step⟩ := predatorPrey_higherMoment_lt_on_Icc (I_fn := I_fn)
    hreg hpoly hL₁ hL₂ hL₃ hrM hrM_lt hη hC₁ hρ_nn hC_nn hF'_nn hΔ'_nn hF'_bd hΔ'_bd hk₀ hpk₀
  obtain ⟨C_2, hC2_nn, hsec_step⟩ := predatorPrey_secondMoment_lt_on_Icc hreg hpoly hL₁ hρ_nn hC_nn
    hF'_nn hΔ'_nn hF'_bd hΔ'_bd hk₀ hpk₀
  obtain ⟨C_smM1, hCsmM1_pos, C_M1, hCM1_nn, hmean_step⟩ :=
    predatorPrey_meanTrait_sub_limit_lt_on_Icc hreg heq hconv hpoly hρ_nn hC_nn hF_nn hF'_nn hΔ'_nn
      hF_bd hF'_bd hΔ'_bd hk₀ hpk₀
  obtain ⟨C_smP, hCsmP_pos, C_track, hCtr_nn, hpop_step⟩ :=
    popSize_sub_preyEquil_meanTrait_le hreg heq hpoly hρ_nn hC_nn hk₀ hpk₀
  let C_init : ℝ := K₃ + (K_I : ℝ) * K_init
  let C_f : ℝ := (A_m * (2 : ℝ) ^ p / 2) * (2 + (|x_star| + L₁) ^ p)
  have hCinit_nn : 0 ≤ C_init := by dsimp [C_init]; positivity
  have hCf_nn : 0 ≤ C_f := by dsimp [C_f]; positivity
  have hlin : ∀ {C B ε : ℝ}, 0 ≤ C → 0 < ε → ε < B / (C + 1) → C * ε < B :=
    fun {C B ε} hC hε hlt ↦ ((mul_le_mul_of_nonneg_right (by linarith) hε.le).trans_lt
      (mul_lt_mul_of_pos_left hlt (by linarith : 0 < C + 1))).trans_eq
      (mul_div_cancel₀ B (by linarith : C + 1 ≠ 0))
  let ε₁ := ((η / 2) * K₂) / (C_rem * K₂ ^ 2 + 1)
  let ε₅ := (L₂ / 4) / (C_init + C_track * (K₂ * 3) + 1)
  let ε₆ := (L₃ / 4) / (C_f * (K₂ * 3) + 1)
  let ε₇ := (I_L / 4) / (max C_smM1 C_smP * (K₂ * 3) + C_init + 1)
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := exists_pos_mul_rpow_lt (C := (2 * C_2 / r₁) * K₂ ^ 2)
    (B := K₁) (α := θ) (by positivity) (by linarith only [hK₁_ge]) hθ0
  obtain ⟨ε₃, hε₃_pos, hε₃⟩ := exists_pos_mul_rpow_lt (C := K_init + C_M1 * (K₂ + C_init))
    (B := 1) (α := θ) (by positivity) zero_lt_one hθ0
  obtain ⟨ε₄, hε₄_pos, hε₄⟩ := exists_pos_mul_rpow_lt (C := K₀)
    (B := r_M - |x₀ - x_star|) (α := 1 - θ) hK₀_pos.le (by linarith only [hx₀])
    (by linarith only [hθ1])
  let ε₀ : ℝ := min (min (min 1 ε₁) (min ε₂ ε₃)) (min (min ε₄ ε₅) (min ε₆ ε₇))
  refine ⟨ε₀, lt_min (lt_min (lt_min zero_lt_one (by dsimp [ε₁]; positivity))
      (lt_min hε₂_pos hε₃_pos)) (lt_min (lt_min hε₄_pos (by dsimp [ε₅]; positivity))
      (lt_min (by dsimp [ε₆]; positivity) (by dsimp [ε₇]; positivity))),
    K₀, hK₀_pos, K₁, hK₁_ge, K₂, hK₁₂, ?_⟩
  intro ε C₂ β₀ n₀ n hε hε_lt hsol hA3 hA5
  have hltA := lt_min_iff.mp hε_lt
  have hltA1 := lt_min_iff.mp hltA.1; have hltA2 := lt_min_iff.mp hltA.2
  have hε1 : ε ≤ 1 := (lt_min_iff.mp hltA1.1).1.le
  have hε2_le : ε ^ 2 ≤ ε := by nlinarith only [hε, hε1]
  have hc1 := (hlin (by positivity) hε (lt_min_iff.mp hltA1.1).2).le
  have hc2 := hε₂ ε hε (lt_min_iff.mp hltA1.2).1; have hc4 := hε₄ ε hε (lt_min_iff.mp hltA2.1).1
  have hc3 : (K_init + C_M1 * (K₂ + C_init)) * ε ^ θ < K₀ - D1 * K₁ / A_Φ := by
    have := hε₃ ε hε (lt_min_iff.mp hltA1.2).2; dsimp [K₀]; linarith only [this]
  have hc5 := hlin (by positivity) hε (lt_min_iff.mp hltA2.1).2
  have hc6 := hlin (by positivity) hε (lt_min_iff.mp hltA2.2).1
  have hc7 := hlin (by positivity) hε (lt_min_iff.mp hltA2.2).2
  have hsm_of : ∀ C_sm ≤ max C_smM1 C_smP, C_sm * (K₂ * ε ^ 2 * 3) ≤ I_L / 4 := fun C_sm hle ↦ by
    have h1 : C_sm * (K₂ * ε ^ 2 * 3) ≤ max C_smM1 C_smP * (K₂ * 3) * ε := by
      rw [show C_sm * (K₂ * ε ^ 2 * 3) = C_sm * (K₂ * 3) * ε ^ 2 by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hle (by positivity))
        hε2_le (sq_nonneg ε) (by positivity)
    linarith only [h1, hc7, mul_nonneg hCinit_nn hε.le]
  have hsm_Ci : C_init * ε ≤ I_L / 4 := by
    linarith only [hc7, show 0 ≤ max C_smM1 C_smP * (K₂ * 3) * ε by positivity]
  rcases hasPredatorPreyInitialData_iff.mp hA3 with ⟨_, _, _, hM1_0, hρ_0_x0⟩
  rcases hasPredatorPreyInitialConcentration_iff.mp hA5 with
    ⟨_, _, _, _, _, _, _, _, hM1_0_rM, hbasin, hinit_2k, _, _⟩
  have hρ_0 : |popSize n 0 - I_fn (meanTrait (traitDist n) 0)| ≤ C_init * ε := by
    have hlip := hI_lip.dist_le_mul (meanTrait (traitDist n) 0)
      (mem_Ioo_of_abs_sub_lt (hM1_0_rM.trans hrM_lt)) x₀ hx₀_Ioo
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have htri := abs_sub_le (popSize n 0) (I_fn x₀) (I_fn (meanTrait (traitDist n) 0))
    rw [abs_sub_comm (I_fn x₀)] at htri; dsimp [C_init]
    linarith only [htri, hρ_0_x0,
      hlip.trans (mul_le_mul_of_nonneg_left hM1_0 (NNReal.coe_nonneg K_I))]
  let Φ₁ : ℝ → ℝ := fun t ↦ |meanTrait (traitDist n) t - x_star| - r_M
  let Φ₂ : ℝ → ℝ := fun t ↦ |popSize n t - I_fn x_star| - 3 * L₂ / 4
  let Φ₃ : ℝ → ℝ := fun t ↦ |traitAverage f (traitDist n) t - f x_star| - 3 * L₃ / 4
  let Φ₄ : ℝ → ℝ := fun t ↦ centralMoment (traitDist n) (2 * k₀) t - 2 * K₂ * ε ^ (2 * k₀)
  let Φ₅ : ℝ → ℝ := fun t ↦ |centralMoment (traitDist n) 2 t - ε ^ 2| -
    K₁ * ε ^ 2 * (Real.exp (-(r₁ / (2 * ε ^ 2)) * t) + ε ^ (1 - θ))
  let Φ₆ : ℝ → ℝ := fun t ↦ |meanTrait (traitDist n) t - Z₀ t| - K₀ * ε ^ (1 - θ)
  let Φ : ℝ → ℝ := fun t ↦ max (max (max (max (max (Φ₁ t) (Φ₂ t)) (Φ₃ t)) (Φ₄ t)) (Φ₅ t)) (Φ₆ t)
  have hss := isPredatorPreySolution_iff_isSingleSpeciesSolution.mp hsol
  have hf3 := (hasPredatorPreyRateRegularity_iff.mp hreg).2.2.2.2.1
  have hδ2 := (hasPredatorPreyPolyGrowth_iff.mp hpoly).2.2.1
  obtain ⟨M_f, hMf_nn, hf_poly⟩ := abs_poly_bound_of_d2 (hf3.of_le (by norm_num)) hAm.le
    (fun x ↦ (le_add_of_nonneg_right (abs_nonneg (iteratedDeriv 2 δ x))).trans (hδ2 x))
  have hΦ_cont : ContinuousOn Φ (Ici 0) :=
    ((((((((continuousOn_meanTrait hss).sub continuousOn_const).abs.sub continuousOn_const).sup
      (((continuousOn_popSize hss).sub continuousOn_const).abs.sub continuousOn_const)).sup
      (((continuousOn_traitAverage hss hf3.continuous hMf_nn hf_poly).sub
        continuousOn_const).abs.sub continuousOn_const)).sup
      ((continuousOn_centralMoment hss (2 * k₀)).sub continuousOn_const)).sup
      (((continuousOn_centralMoment hss 2).sub continuousOn_const).abs.sub
        (continuousOn_const.mul ((by fun_prop : Continuous fun t ↦
          Real.exp (-(r₁ / (2 * ε ^ 2)) * t)).continuousOn.add continuousOn_const)))).sup
      (((continuousOn_meanTrait hss).sub hZ0_cont).abs.sub continuousOn_const))
  have hC_close : ∀ s ≥ 0, |meanTrait (traitDist n) s - x_star| ≤ r_M →
      centralMoment (traitDist n) 2 s ≤ K₁ * ε ^ 2 * 3 →
      centralMoment (traitDist n) (2 * k₀) s ≤ K₂ * ε ^ (2 * k₀) * 3 → Φ₃ s < 0 := by
    intro s hs hM1 hM2 hM2k; dsimp [Φ₃]
    have hf_err := abs_traitAverage_f_sub_eval_meanTrait_le_sq hsol hreg hpoly hε1 hK₁_ge hK₁₂
      (by norm_num : (1 : ℝ) ≤ 3) hk₀ (by omega) hs (hM1.trans hrM_lt.le) hM2 hM2k
    have hcf_le : C_f * (K₂ * ε ^ 2 * 3) ≤ C_f * (K₂ * 3) * ε := by
      rw [show C_f * (K₂ * ε ^ 2 * 3) = C_f * (K₂ * 3) * ε ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left hε2_le (by positivity)
    dsimp [C_f] at hcf_le hc6
    linarith only [abs_sub_le (traitAverage f (traitDist n) s) (f (meanTrait (traitDist n) s))
      (f x_star), hf_err, hcf_le, hc6, (hbasin _ (mem_Icc_of_abs_sub_le hM1)).2]
  have hM2_0_le := centralMoment_two_le_of_even_moment hε (by omega)
    (integrable_traitDist_of_pp hsol le_rfl) (traitDist_nonneg_of_pp hsol le_rfl)
    (hss.integral_traitDist_eq_one le_rfl)
    (integrable_pow_abs_mul_traitDist_of_pp hsol (2 * k₀) le_rfl) hinit_2k
  have hΦ0 : Φ 0 < 0 := by
    rw [max6_lt_iff]
    refine ⟨sub_neg.mpr hM1_0_rM, ?_, hC_close 0 le_rfl hM1_0_rM.le
        (by dsimp [K₁]; nlinarith only [hM2_0_le, hC₁, sq_nonneg ε])
        (by linarith only [hinit_2k, mul_le_mul_of_nonneg_right hC₁K₂ (pow_nonneg hε.le (2 * k₀)),
          mul_nonneg hK₂_pos.le (pow_nonneg hε.le (2 * k₀))]),
      by dsimp [Φ₄]; linarith only [hinit_2k,
        mul_le_mul_of_nonneg_right hC₁K₂ (pow_nonneg hε.le (2 * k₀)),
        mul_pos hK₂_pos (pow_pos hε (2 * k₀))], ?_, ?_⟩
    · dsimp [Φ₂]
      have hK3_le : K₃ * ε ≤ C_init * ε := mul_le_mul_of_nonneg_right
        (by dsimp [C_init]; linarith only [mul_nonneg (NNReal.coe_nonneg K_I) hK_init]) hε.le
      linarith only [abs_sub_le (popSize n 0) (I_fn x₀) (I_fn x_star), hρ_0_x0, hK3_le, hc5,
        mul_nonneg (mul_nonneg hCtr_nn (by positivity : 0 ≤ K₂ * 3)) hε.le,
        (hbasin x₀ (mem_Icc_of_abs_sub_le hx₀.le)).1]
    · dsimp [Φ₅]; rw [mul_zero, Real.exp_zero]
      have hM2_0_nn := centralMoment_even_nonneg (traitDist_nonneg_of_pp hsol le_rfl) 1
      have hv0 : |centralMoment (traitDist n) 2 0 - ε ^ 2| ≤ (C₁ + 2) * ε ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith only [hM2_0_le, hM2_0_nn, hC₁, sq_nonneg ε]
      nlinarith only [hv0, hK₁_gt, sq_pos_of_pos hε,
        show 0 < K₁ * ε ^ 2 * ε ^ (1 - θ) by positivity]
    · dsimp [Φ₆]; rw [hZ0_0]
      have hpow : ε ^ θ * ε ^ (1 - θ) = ε := by
        rw [← Real.rpow_add hε, add_sub_cancel, Real.rpow_one]
      have h1 : K_init * ε ^ θ < 1 := by
        linarith only [hε₃ ε hε (lt_min_iff.mp hltA1.2).2,
          show 0 ≤ C_M1 * (K₂ + C_init) * ε ^ θ by positivity]
      have h2 : (1 : ℝ) ≤ K₀ := by
        dsimp [K₀]; linarith only [show 0 ≤ D1 * K₁ / A_Φ by dsimp [D1]; positivity]
      have hlt : K_init * ε < K₀ * ε ^ (1 - θ) := by
        rw [show K_init * ε = (K_init * ε ^ θ) * ε ^ (1 - θ) by rw [mul_assoc, hpow]]
        exact mul_lt_mul_of_pos_right (by linarith only [h1, h2]) (Real.rpow_pos_of_pos hε _)
      linarith only [hM1_0, hlt]
  have hboot : ∀ T > 0, (∀ s ∈ Icc 0 T, Φ s ≤ 0) → ∀ s ∈ Icc 0 T, Φ s < 0 := by
    intro T hT_pos hΦ_le
    have hΦ' := fun s hs ↦ max6_le_iff.mp (hΦ_le s hs)
    have h1_le := fun s hs ↦ sub_nonpos.mp (hΦ' s hs).1
    have h2_le := fun s hs ↦ sub_nonpos.mp (hΦ' s hs).2.1
    have h3_le := fun s hs ↦ sub_nonpos.mp (hΦ' s hs).2.2.1
    have h4_le := fun s hs ↦ sub_nonpos.mp (hΦ' s hs).2.2.2.1
    have h5_le := fun s hs ↦ sub_nonpos.mp (hΦ' s hs).2.2.2.2.1
    have h6_le := fun s hs ↦ sub_nonpos.mp (hΦ' s hs).2.2.2.2.2
    have hρ_bd : ∀ s ∈ Icc 0 T, popSize n s ≤ ρ_max := fun s hs ↦ by
      have hIx := (heq_I x_star ⟨by linarith only [hL₁], by linarith only [hL₁]⟩).2.1
      dsimp [ρ_max]; linarith only [hIx, (abs_le.mp (h2_le s hs)).2, hL₂]
    have hC_bd : ∀ s ∈ Icc 0 T, traitAverage f (traitDist n) s ≤ C_max := fun s hs ↦ by
      have hfx := (abs_le.mp (hF_bd x_star ⟨by linarith only [hL₁], by linarith only [hL₁]⟩)).2
      dsimp [C_max]; linarith only [hfx, (abs_le.mp (h3_le s hs)).2, hL₃]
    have hM2_3 := fun s hs ↦ centralMoment_two_le_three_mul hε hε1 hr₁ hK₁_ge hθ1 hs.1 (h5_le s hs)
    have hM2_3' := fun s hs ↦ show centralMoment (traitDist n) 2 s ≤ K₁ * ε ^ 2 * 3 by
      linarith only [hM2_3 s hs]
    have hM2k_3' : ∀ s ∈ Icc 0 T, centralMoment (traitDist n) (2 * k₀) s ≤ K₂ * ε ^ (2 * k₀) * 3 :=
      fun s hs ↦ by linarith only [h4_le s hs, mul_nonneg hK₂_pos.le (pow_nonneg hε.le (2 * k₀))]
    have hM1_L1_lt := fun s hs ↦ (h1_le s hs).trans_lt hrM_lt
    have h4_lt := hhi_step hT_pos.le hsol hA5 hε1 hK₁_ge hK₁₂ hC₁K₂ hrep_dom hc1 hρ_bd hC_bd
      h1_le (fun s hs ↦ (h2_le s hs).trans (by linarith only [hL₂]))
      (fun s hs ↦ (h3_le s hs).trans (by linarith only [hL₃])) hM2_3 h4_le
    have h5_lt := hsec_step hT_pos.le hsol hε1 hθ0 hθ1 hC₁ hK₁_gt hK₁₂ hinit_2k hc2 hρ_bd hC_bd
      (fun s hs ↦ (hM1_L1_lt s hs).le) hM2_3 h4_le
    have h6_lt := hmean_step hT_pos.le hsol hε1 hθ0 hθ1 hK₁_ge hK₁₂ hK_init hCinit_nn hK₀_gt
      (hsm_of C_smM1 (le_max_left _ _)) hsm_Ci hc3 (hZ0_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ hZ0_mem s hs.1) (fun s hs ↦ hZ0_d s hs.1) (by rw [hZ0_0]; exact hM1_0)
      hρ_0 hρ_bd hC_bd hM1_L1_lt h5_le h4_le
    have hpop_bd := hpop_step hT_pos.le hsol hε1 hK₁_ge hK₁₂ (by norm_num : (1 : ℝ) ≤ 3)
      (hsm_of C_smP (le_max_right _ _)) hsm_Ci hρ_bd hC_bd hM1_L1_lt hM2_3' hM2k_3' hρ_0
    intro s hs; rw [max6_lt_iff]
    refine ⟨?_, ?_, hC_close s hs.1 (h1_le s hs) (hM2_3' s hs) (hM2k_3' s hs),
      sub_neg.mpr (h4_lt s hs), sub_neg.mpr (h5_lt s hs), sub_neg.mpr (h6_lt s hs)⟩
    · dsimp [Φ₁]
      linarith only [abs_sub_le (meanTrait (traitDist n) s) (Z₀ s) x_star, h6_le s hs,
        (hZ0_exp s hs.1).trans (mul_le_of_le_one_right (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith only [hA_pos, hs.1]))), hc4]
    · dsimp [Φ₂]
      have hexp1 : Real.exp (-(G_star * I_L / (4 * ε ^ 2)) * s) ≤ 1 := Real.exp_le_one_iff.mpr
        (by nlinarith only [show 0 ≤ G_star * I_L / (4 * ε ^ 2) by positivity, hs.1])
      have h1 : |popSize n 0 - I_fn (meanTrait (traitDist n) 0)| *
          Real.exp (-(G_star * I_L / (4 * ε ^ 2)) * s) ≤ C_init * ε :=
        (mul_le_mul hρ_0 hexp1 (Real.exp_pos _).le (by positivity)).trans_eq (mul_one _)
      linarith only [abs_sub_le (popSize n s) (I_fn (meanTrait (traitDist n) s)) (I_fn x_star),
        hpop_bd s hs, h1, mul_le_mul_of_nonneg_left hε2_le (show 0 ≤ C_track * (K₂ * 3) by
          positivity), hc5, (hbasin _ (mem_Icc_of_abs_sub_le (h1_le s hs))).1]
  intro t ht
  rcases max6_lt_iff.mp (global_of_continuousOn_strict_bootstrap hΦ_cont hΦ0 hboot t ht) with
    ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨sub_neg.mp h1, sub_neg.mp h2, sub_neg.mp h3, sub_neg.mp h4, sub_neg.mp h5, sub_neg.mp h6⟩

end Papers.arxiv_2501_07379
