module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankita Yadav, Amit K. Verma,
   "Semi-orthogonal Tribonacci Wavelets and Numerical Solutions of Nonlinear Singular BVPs
   Arising in a Chemical Reaction", arXiv:2506.14814, https://arxiv.org/abs/2506.14814. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Prod
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2506_14814.Preliminaries
public import Papers.arxiv_2506_14814.TribonacciWavelet
public import Papers.arxiv_2506_14814.Collocation
public import Papers.arxiv_2506_14814.NumericalExamples

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Convergence Analysis of Semi-Orthogonal Tribonacci Wavelet Expansions and Solutions

This module formalizes in Lean with standard axioms the convergence analysis of semi-orthogonal
Tribonacci wavelet (SOTW) expansions and twice-integrated SOTW boundary value approximations on
`[0, 1]`, together with concrete counterexamples to intermediate identities in the source proof and
end-to-end instantiations on the nonlinear singular and singular-perturbation benchmarks.

We prove the iterated-integral bounds on `|P² W_{n, m}(t)|` and the polynomial-order-independent
estimate `|P² W_{n, m}(t)| ≤ 2 ^ ((1 - k) / 2) * t` (`1 ≤ n ≤ 2 ^ (k - 1)`), uniform `L²[0, 1]`
energy bounds, the `L`-Lipschitz rate `L ^ 2 / (3 * 2 ^ (2 * k))`, unconditional `L²[0, 1]`
convergence of `sotwApprox k M h` for every continuous `h` on `[0, 1]`, and uniform, collocation,
and `L²[0, 1]` stability and convergence for `ivpSOTWApprox`, `dirichletSOTWApprox`, and
`robinSOTWApprox`.

## Main declarations

* `Papers.arxiv_2506_14814.abs_sotwInt2_le_iterated_integral`,
  `Papers.arxiv_2506_14814.abs_sotwInt2_le_integral_zero_one`,
  `Papers.arxiv_2506_14814.abs_sotwInt2_le_two_rpow_mul`,
  `Papers.arxiv_2506_14814.abs_sotwInt2_le_two_rpow`: antiderivative integral bounds and sharp
  `2 ^ ((1 - k) / 2)` universal bound on `sotwInt2`.
* `Papers.arxiv_2506_14814.integral_sotwApprox_sq_le_sq`,
  `Papers.arxiv_2506_14814.integral_sub_sotwApprox_sq_le_sq`,
  `Papers.arxiv_2506_14814.integral_sub_sotwApprox_sq_le_of_lipschitz`,
  `Papers.arxiv_2506_14814.tendsto_integral_sub_sotwApprox_sq_atTop`,
  `Papers.arxiv_2506_14814.tendsto_integral_sub_sotwApprox_sq_prod`,
  `Papers.arxiv_2506_14814.sotwApprox_bounded_and_tendsto`: `L²[0, 1]` energy bounds, Lipschitz
  rate, and unconditional `L²[0, 1]` convergence of `sotwApprox`.
* `Papers.arxiv_2506_14814.ivpSOTWApprox`, `Papers.arxiv_2506_14814.dirichletSOTWApprox`,
  `Papers.arxiv_2506_14814.robinSOTWApprox`,
  `Papers.arxiv_2506_14814.integral_sum_sotwBasisInt2_sq`,
  `Papers.arxiv_2506_14814.sotw_convergence_of_bounded_iteratedDeriv_two`: twice-integrated SOTW
  approximations, Gram expansion, stability bounds, and convergence.
* `Papers.arxiv_2506_14814.tribonacciPoly_two_ne_derivative_three_div`,
  `Papers.arxiv_2506_14814.not_exists_bound_integral_derivative_tribonacciPoly`,
  `Papers.arxiv_2506_14814.ivpSOTWError_cubic_ne_zero_and_tail_zero`,
  `Papers.arxiv_2506_14814.sotwCoeff_const_one_ne_inner`: concrete counterexamples to intermediate
  identities in the source convergence argument.
* `Papers.arxiv_2506_14814.sotw_convergence_laneEmdenFiveSol`,
  `Papers.arxiv_2506_14814.sotw_convergence_cylindricalExplosionSol`,
  `Papers.arxiv_2506_14814.sotw_convergence_singularPerturbSol`: end-to-end benchmark convergence.

## Source correspondence

* Ankita Yadav and Amit K. Verma, *Semi-orthogonal Tribonacci Wavelets and Numerical Solutions of
  Nonlinear Singular BVPs Arising in a Chemical Reaction*, `arXiv:2506.14814v1`
  (`NonOWCM_AY_2025.tex`): Subsection 4.3 (`\label{CGT}`:
  `\label{cgt1_P3}`–`\label{cgt3_P3}`,
  `\label{P3_cgt1}`–`\label{P3_cgt3}`) and Section 5
  (`\label{Numerical}`: `\label{EX1_P3}`).

## Formalization Notes

In `arXiv:2506.14814v1`, Subsection 4.3, Theorem 4.2 (`\label{P3_theorem}`, line 580) is
mathematically true (proved unconditionally in `tendsto_integral_sub_sotwApprox_sq_atTop`,
`tendsto_integral_sub_sotwApprox_sq_prod`, and `sotw_convergence_of_bounded_iteratedDeriv_two`),
while four intermediate steps in the printed proof (`\label{P3_proof}`, lines 596–665) do not hold
as written:

* Line 620 invokes `T_m(y) = T_{m+1}'(y) / (m + 1)`; for `m = 2`, `T_2(1) = 1` whereas
  `T_3'(1) / 3 = 2`, with `[0, 1]` integrals `1 / 3` and `2 / 3`
  (`tribonacciPoly_two_ne_derivative_three_div`).
* Line 624 asserts an `m`-independent constant `θ` with `∫_0^1 T_{m+1}'(y) dy = θ`, whereas
  `∫_0^1 T_{m+1}'(y) dy = T_{m+1}(1) - T_{m+1}(0)` grows unboundedly as `m → ∞`
  (`not_exists_bound_integral_derivative_tribonacciPoly`).
* Equation `\eqref{P3_cgt1}` (line 597) writes the truncation error at fixed `(k, M)` as a double
  tail beginning at `n = 2^k` and `m = M`; for `n ≥ 2^k`, `P^2 W_{n, m}` vanishes on `[0, 1]`,
  whereas for `s(t) = t^3 / 6` at `k = 1, M = 1` the error at `t = 1 / 2` equals `-1 / 24 ≠ 0`
  (`ivpSOTWError_cubic_ne_zero_and_tail_zero`).
* Lines 631–636 write `ρ_{n, m}` as `∫ h(t) W_{n, m}(t) dt` rather than via `B = G D⁻¹`; at
  `k = 1, M = 2` for `s(t) = t^2 / 2` (`h = s'' = 1`), `ρ_{1, 1} = 0` while
  `∫_0^1 W_{1, 1}(t) dt = √3 / 2` (`sotwCoeff_const_one_ne_inner`).
-/

public section

open scoped Topology

namespace Papers.arxiv_2506_14814

private theorem iteratedDeriv_two_eq_deriv_deriv (s : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv 2 s t = deriv (deriv s) t := by
  change iteratedDeriv (1 + 1) s t = deriv (deriv s) t; rw [iteratedDeriv_succ, iteratedDeriv_one]

private theorem memLp_of_continuousOn_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) 1) < ⊤) := ⟨measure_Icc_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine MeasureTheory.MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc) C ?_
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hC)

private theorem intervalIntegrable_of_memLp_Icc {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    IntervalIntegrable g MeasureTheory.volume 0 1 := by
  have : Fact (MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) < ⊤) := ⟨measure_Ioc_lt_top⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (hg.mono_measure
    (MeasureTheory.Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).integrable one_le_two

private theorem intervalIntegrable_sq_of_memLp_Icc {g : ℝ → ℝ}
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    IntervalIntegrable (fun t ↦ (g t) ^ 2) MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (hg.mono_measure
    (MeasureTheory.Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)).integrable_sq

private theorem continuous_fin_sum_local {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous fun t ↦ ∑ i, f i t := by
  suffices ∀ s : Finset (Fin n), Continuous fun t ↦ ∑ i ∈ s, f i t from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s his ih =>
    rw [show (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t from
      funext fun _ ↦ Finset.sum_insert his]; exact (hf i).add ih

private theorem ae_ne_point_local (x : ℝ) : ∀ᵐ t ∂MeasureTheory.volume, t ≠ x := by
  rw [MeasureTheory.ae_iff]; simp

/-! ### Antiderivative Inequalities and Universal Wavelet-Integral Bounds -/

/-- Nonnegativity of `∫ y in 0..1, normTribonacciPoly m y`. -/
theorem integral_normTribonacciPoly_nonneg (m : ℕ) :
    0 ≤ ∫ y in (0 : ℝ)..1, normTribonacciPoly m y := by
  refine intervalIntegral.integral_nonneg zero_le_one fun y hy ↦ ?_
  rw [normTribonacciPoly_def]
  have hpos : 0 < Real.sqrt (tribonacciNormSq m) := Real.sqrt_pos.mpr (tribonacciNormSq_pos m)
  exact mul_nonneg (by positivity) (tribonacciPoly_eval_nonneg m hy.1)

/-- Unit `L²[0, 1]` normalization implies `∫ y in 0..1, normTribonacciPoly m y ≤ 1`. -/
theorem integral_normTribonacciPoly_le_one (m : ℕ) :
    (∫ y in (0 : ℝ)..1, normTribonacciPoly m y) ≤ 1 := by
  have hsq : IntervalIntegrable (fun y : ℝ ↦ (normTribonacciPoly m y) ^ 2)
      MeasureTheory.volume 0 1 := ((continuous_normTribonacciPoly m).pow 2).intervalIntegrable 0 1
  have hint1 : IntervalIntegrable (fun y : ℝ ↦ 2 * normTribonacciPoly m y)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul (continuous_normTribonacciPoly m)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun y : ℝ ↦ (normTribonacciPoly m y) ^ 2 + 1)
      MeasureTheory.volume 0 1 :=
    (((continuous_normTribonacciPoly m).pow 2).add continuous_const).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono zero_le_one hint1 hint2
    fun y ↦ by linarith [sq_nonneg (normTribonacciPoly m y - 1)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hsq intervalIntegrable_const,
    integral_normTribonacciPoly_sq m, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one] at hmono
  linarith

/-- Exact integral of `sotwWavelet k n m` over `[0, 1]` for `1 ≤ k` and `1 ≤ n ≤ 2 ^ (k - 1)`. -/
theorem integral_sotwWavelet_eq {k n : ℕ} (hk : 1 ≤ k) (hn₁ : 1 ≤ n) (hn₂ : n ≤ 2 ^ (k - 1))
    (m : ℕ) : (∫ u in (0 : ℝ)..1, sotwWavelet k n m u) =
      (2 : ℝ) ^ ((1 - (k : ℝ)) / 2) * ∫ y in (0 : ℝ)..1, normTribonacciPoly m y := by
  have hprod : ∀ u : ℝ, sotwWavelet k n m u * sotwWavelet k n 0 u =
      (2 : ℝ) ^ (((k : ℝ) - 1) / 2) * sotwWavelet k n m u := fun u ↦ by
    by_cases hu : u ∈ Set.Ico (((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1)) ((n : ℝ) / (2 : ℝ) ^ (k - 1))
    · rw [sotwWavelet_of_mem_Ico hu, sotwWavelet_of_mem_Ico hu, normTribonacciPoly_zero]; ring
    · rw [sotwWavelet_of_notMem_Ico hu, sotwWavelet_of_notMem_Ico hu, mul_zero, mul_zero]
  have hint := integral_sotwWavelet_mul_self_subinterval hk hn₁ hn₂ m 0
  simp_rw [hprod, normTribonacciPoly_zero, mul_one] at hint
  rw [intervalIntegral.integral_const_mul] at hint
  have hexp : (2 : ℝ) ^ ((1 - (k : ℝ)) / 2) * (2 : ℝ) ^ (((k : ℝ) - 1) / 2) = 1 := by
    rw [← Real.rpow_add two_pos, show (1 - (k : ℝ)) / 2 + ((k : ℝ) - 1) / 2 = 0 by ring,
      Real.rpow_zero]
  linear_combination (2 : ℝ) ^ ((1 - (k : ℝ)) / 2) * hint -
    (∫ u in (0 : ℝ)..1, sotwWavelet k n m u) * hexp

/-- Universal upper bound `∫ u in 0..1, W_{n, m}(u) ≤ 2 ^ ((1 - k)/2)` for `1 ≤ k`,
`1 ≤ n ≤ 2 ^ (k - 1)`. -/
theorem integral_sotwWavelet_le_two_rpow {k n : ℕ} (hk : 1 ≤ k) (hn₁ : 1 ≤ n)
    (hn₂ : n ≤ 2 ^ (k - 1)) (m : ℕ) :
    (∫ u in (0 : ℝ)..1, sotwWavelet k n m u) ≤ (2 : ℝ) ^ ((1 - (k : ℝ)) / 2) := by
  rw [integral_sotwWavelet_eq hk hn₁ hn₂ m]
  exact (mul_le_mul_of_nonneg_left (integral_normTribonacciPoly_le_one m)
    (Real.rpow_pos_of_pos two_pos _).le).trans_eq (mul_one _)

/-- Iterated-integral bound on `|sotwInt2 k n m t|` for `t ∈ [0, 1]`. -/
theorem abs_sotwInt2_le_iterated_integral (k n m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |sotwInt2 k n m t| ≤ ∫ τ in (0 : ℝ)..t, ∫ u in (0 : ℝ)..τ, sotwWavelet k n m u := by
  rw [abs_of_nonneg (sotwInt2_nonneg ht.1), sotwInt2_def]; simp_rw [sotwInt1_def]; exact le_rfl

/-- Enlarged-domain antiderivative bound `|sotwInt2 k n m t| ≤ ∫ _ in 0..t, ∫ u in 0..1, W(u)` for
`t ∈ [0, 1]`. -/
theorem abs_sotwInt2_le_integral_zero_one (k n m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |sotwInt2 k n m t| ≤ ∫ _ in (0 : ℝ)..t, ∫ u in (0 : ℝ)..1, sotwWavelet k n m u := by
  rw [abs_of_nonneg (sotwInt2_nonneg ht.1), sotwInt2_def]
  refine intervalIntegral.integral_mono_on ht.1
    ((continuous_sotwInt1 k n m).intervalIntegrable 0 t) intervalIntegrable_const fun τ hτ ↦ ?_
  rw [sotwInt1_def]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sotwWavelet k n m 0 τ) (intervalIntegrable_sotwWavelet k n m τ 1)
  have hrem : 0 ≤ ∫ u in τ..1, sotwWavelet k n m u :=
    intervalIntegral.integral_nonneg (hτ.2.trans ht.2) fun u _ ↦ sotwWavelet_nonneg k n m u
  linarith

/-- Sharp linear-in-`t` universal bound `|sotwInt2 k n m t| ≤ 2 ^ ((1 - k) / 2) * t` on `[0, 1]`
for `1 ≤ k` and `1 ≤ n ≤ 2 ^ (k - 1)`. -/
theorem abs_sotwInt2_le_two_rpow_mul {k n : ℕ} (hk : 1 ≤ k) (hn₁ : 1 ≤ n)
    (hn₂ : n ≤ 2 ^ (k - 1)) (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |sotwInt2 k n m t| ≤ (2 : ℝ) ^ ((1 - (k : ℝ)) / 2) * t := by
  refine (abs_sotwInt2_le_integral_zero_one k n m ht).trans ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (integral_sotwWavelet_le_two_rpow hk hn₁ hn₂ m) ht.1

/-- Uniform universal bound `|sotwInt2 k n m t| ≤ 2 ^ ((1 - k) / 2)` on `[0, 1]` for `1 ≤ k` and
`1 ≤ n ≤ 2 ^ (k - 1)`. -/
theorem abs_sotwInt2_le_two_rpow {k n : ℕ} (hk : 1 ≤ k) (hn₁ : 1 ≤ n)
    (hn₂ : n ≤ 2 ^ (k - 1)) (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |sotwInt2 k n m t| ≤ (2 : ℝ) ^ ((1 - (k : ℝ)) / 2) :=
  (abs_sotwInt2_le_two_rpow_mul hk hn₁ hn₂ m ht).trans
    ((mul_le_mul_of_nonneg_left ht.2 (Real.rpow_pos_of_pos two_pos _).le).trans_eq (mul_one _))

/-! ### `L²[0, 1]` Boundedness, Quantitative Lipschitz Rate, and Convergence of SOTW Expansions -/

private theorem integral_sq_le_sq_of_bdd {h : ℝ → ℝ} {β : ℝ}
    (hh_lp : MeasureTheory.MemLp h 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hh_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ β) :
    (∫ t in (0 : ℝ)..1, (h t) ^ 2) ≤ β ^ 2 := by
  have hmono : (∫ t in (0 : ℝ)..1, (h t) ^ 2) ≤ ∫ _ in (0 : ℝ)..1, β ^ 2 :=
    intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_sq_of_memLp_Icc hh_lp) intervalIntegrable_const fun t ht ↦ by
        rw [← sq_abs (h t)]; exact pow_le_pow_left₀ (abs_nonneg _) (hh_bdd t ht) 2
  simpa using hmono

/-- Uniform `L²[0, 1]` energy bound on `sotwApprox k M h` for bounded `h` on `[0, 1]`. -/
theorem integral_sotwApprox_sq_le_sq {k M : ℕ} (hk : 1 ≤ k) {h : ℝ → ℝ} {β : ℝ}
    (hh_lp : MeasureTheory.MemLp h 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hh_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ β) :
    (∫ t in (0 : ℝ)..1, (sotwApprox k M h t) ^ 2) ≤ β ^ 2 := by
  have hpyth := integral_sub_sotwApprox_sq_add (M := M) hk hh_lp
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (h t - sotwApprox k M h t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  linarith [integral_sq_le_sq_of_bdd hh_lp hh_bdd]

/-- Uniform `L²[0, 1]` residual error bound `‖h - sotwApprox k M h‖₂² ≤ β ^ 2` on `[0, 1]`. -/
theorem integral_sub_sotwApprox_sq_le_sq {k M : ℕ} (hk : 1 ≤ k) {h : ℝ → ℝ} {β : ℝ}
    (hh_lp : MeasureTheory.MemLp h 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hh_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ β) :
    (∫ t in (0 : ℝ)..1, (h t - sotwApprox k M h t) ^ 2) ≤ β ^ 2 := by
  have hpyth := integral_sub_sotwApprox_sq_add (M := M) hk hh_lp
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (sotwApprox k M h t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  linarith [integral_sq_le_sq_of_bdd hh_lp hh_bdd]

private theorem integral_zero_div_eq_sum_range {f : ℝ → ℝ} {p : ℝ}
    (hf : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      IntervalIntegrable f MeasureTheory.volume a b)
    (hp : 0 < p) (m : ℕ) (hm : (m : ℝ) ≤ p) :
    (∫ t in (0 : ℝ)..((m : ℝ) / p), f t) =
      ∑ j ∈ Finset.range m, ∫ t in ((j : ℝ) / p)..(((j : ℝ) + 1) / p), f t := by
  induction m with
  | zero => simp
  | succ d ih =>
    have hd_le : (d : ℝ) ≤ p := by linarith [show (d : ℝ) + 1 ≤ p by exact_mod_cast hm]
    have hd_mem : (d : ℝ) / p ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg d) hp.le, (div_le_one hp).mpr hd_le⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf 0 ((d : ℝ) / p) ⟨le_rfl, zero_le_one⟩ hd_mem)
      (hf ((d : ℝ) / p) (((d + 1 : ℕ) : ℝ) / p) hd_mem
        ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_one hp).mpr hm⟩)
    rw [Finset.sum_range_succ, ← ih hd_le, ← hsplit]; push_cast; rfl

private noncomputable def dyadicMidpoint (k : ℕ) (n : Fin (2 ^ (k - 1))) : ℝ :=
  ((n.1 : ℝ) + 1 / 2) / (2 : ℝ) ^ (k - 1)

private theorem dyadicMidpoint_mem_Icc (k : ℕ) (n : Fin (2 ^ (k - 1))) :
    dyadicMidpoint k n ∈
      Set.Icc ((n.1 : ℝ) / (2 : ℝ) ^ (k - 1)) (((n.1 : ℝ) + 1) / (2 : ℝ) ^ (k - 1)) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  exact ⟨div_le_div_of_nonneg_right (by linarith) hp.le,
    div_le_div_of_nonneg_right (by linarith) hp.le⟩

private theorem dyadicSubinterval_subset_Icc (k : ℕ) (n : Fin (2 ^ (k - 1))) :
    Set.Icc ((n.1 : ℝ) / (2 : ℝ) ^ (k - 1)) (((n.1 : ℝ) + 1) / (2 : ℝ) ^ (k - 1)) ⊆
      Set.Icc (0 : ℝ) 1 := fun t ht ↦ by
  have hp : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hp.le) ht.1,
    ht.2.trans ((div_le_one hp).mpr (by exact_mod_cast Nat.succ_le_of_lt n.2))⟩

private noncomputable def dyadicStepWeight (k : ℕ) (h : ℝ → ℝ) (n : Fin (2 ^ (k - 1))) : ℝ :=
  (2 : ℝ) ^ ((1 - (k : ℝ)) / 2) * h (dyadicMidpoint k n)

private theorem dyadicStepSum_eq_midpoint {k : ℕ} (h : ℝ → ℝ) (n : Fin (2 ^ (k - 1))) {t : ℝ}
    (ht : t ∈ Set.Ico ((n.1 : ℝ) / (2 : ℝ) ^ (k - 1)) (((n.1 : ℝ) + 1) / (2 : ℝ) ^ (k - 1))) :
    (∑ j : Fin (2 ^ (k - 1)), dyadicStepWeight k h j * sotwWavelet k (j.1 + 1) 0 t) =
      h (dyadicMidpoint k n) := by
  have hmem_n : t ∈ Set.Ico ((((n.1 + 1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ (k - 1))
      (((n.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k - 1)) := by simpa [Nat.cast_add, Nat.cast_one] using ht
  rw [Finset.sum_eq_single n]
  · rw [dyadicStepWeight, sotwWavelet_of_mem_Ico hmem_n, normTribonacciPoly_zero, mul_one]
    have hexp : (2 : ℝ) ^ ((1 - (k : ℝ)) / 2) * (2 : ℝ) ^ (((k : ℝ) - 1) / 2) = 1 := by
      rw [← Real.rpow_add two_pos, show (1 - (k : ℝ)) / 2 + ((k : ℝ) - 1) / 2 = 0 by ring,
        Real.rpow_zero]
    linear_combination h (dyadicMidpoint k n) * hexp
  · intro j _ hjn
    have hne : j.1 + 1 ≠ n.1 + 1 := fun heq ↦ hjn (Fin.ext (Nat.add_right_cancel heq))
    have hwn_ne : sotwWavelet k (n.1 + 1) 0 t ≠ 0 := by
      rw [sotwWavelet_of_mem_Ico hmem_n, normTribonacciPoly_zero, mul_one]
      exact ne_of_gt (Real.rpow_pos_of_pos two_pos _)
    rw [(mul_eq_zero.mp (sotwWavelet_mul_eq_zero_of_ne hne t)).resolve_right hwn_ne, mul_zero]
  · exact fun hnot ↦ absurd (Finset.mem_univ n) hnot

private theorem memLp_fin_sum {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, MeasureTheory.MemLp (f i) 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    MeasureTheory.MemLp (fun t ↦ ∑ i, f i t) 2
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  suffices ∀ s : Finset (Fin n), MeasureTheory.MemLp (fun t ↦ ∑ i ∈ s, f i t) 2
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [show (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t from
      funext fun _ ↦ Finset.sum_insert his]; exact (hf i).add ih

private theorem integral_sub_sotwApprox_sq_le_sum_dyadic {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    (∫ t in (0 : ℝ)..1, (h t - sotwApprox k M h t) ^ 2) ≤
      ∑ n : Fin (2 ^ (k - 1)),
        ∫ t in ((n.1 : ℝ) / (2 : ℝ) ^ (k - 1))..(((n.1 : ℝ) + 1) / (2 : ℝ) ^ (k - 1)),
          (h t - h (dyadicMidpoint k n)) ^ 2 := by
  have hh_lp := memLp_of_continuousOn_Icc hh_cont
  refine (integral_sub_sotwApprox_sq_le_step hk hM hh_lp (dyadicStepWeight k h)).trans ?_
  let p : ℝ := (2 : ℝ) ^ (k - 1)
  have hp : 0 < p := by positivity
  let S : ℝ → ℝ := fun t ↦
    ∑ j : Fin (2 ^ (k - 1)), dyadicStepWeight k h j * sotwWavelet k (j.1 + 1) 0 t
  have hS_lp := memLp_fin_sum fun j ↦
    (memLp_sotwWavelet k (j.1 + 1) 0).const_mul (dyadicStepWeight k h j)
  have hf_int01 := intervalIntegrable_sq_of_memLp_Icc (hh_lp.sub hS_lp)
  have hf_int : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun t ↦ (h t - S t) ^ 2) MeasureTheory.volume a b := fun a b ha hb ↦
    hf_int01.mono_set (by rw [Set.uIcc_of_le zero_le_one]; exact Set.uIcc_subset_Icc ha hb)
  have hm_eq : ((2 ^ (k - 1) : ℕ) : ℝ) / p = 1 := by
    dsimp only [p]; rw [Nat.cast_pow, Nat.cast_ofNat, div_self hp.ne']
  have hsum := integral_zero_div_eq_sum_range hf_int hp (2 ^ (k - 1))
    (by dsimp [p]; exact_mod_cast le_rfl)
  rw [hm_eq, ← Fin.sum_univ_eq_sum_range] at hsum; rw [hsum]
  refine le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
  have hab : (n.1 : ℝ) / p < ((n.1 : ℝ) + 1) / p := div_lt_div_of_pos_right (by linarith) hp
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_point_local (((n.1 : ℝ) + 1) / p)] with t htb ht_mem
  rw [Set.uIoc_of_le hab.le] at ht_mem; dsimp only [S]
  rw [dyadicStepSum_eq_midpoint h n ⟨ht_mem.1.le, lt_of_le_of_ne ht_mem.2 htb⟩]

private theorem dyadicSubinterval_integral_le {k : ℕ} {h g : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (hg_cont : Continuous g) (n : Fin (2 ^ (k - 1)))
    (hpt : ∀ t ∈ Set.Icc ((n.1 : ℝ) / (2 : ℝ) ^ (k - 1)) (((n.1 : ℝ) + 1) / (2 : ℝ) ^ (k - 1)),
      (h t - h (dyadicMidpoint k n)) ^ 2 ≤ g t) :
    (∫ t in ((n.1 : ℝ) / (2 : ℝ) ^ (k - 1))..(((n.1 : ℝ) + 1) / (2 : ℝ) ^ (k - 1)),
      (h t - h (dyadicMidpoint k n)) ^ 2) ≤
      ∫ t in ((n.1 : ℝ) / (2 : ℝ) ^ (k - 1))..(((n.1 : ℝ) + 1) / (2 : ℝ) ^ (k - 1)), g t := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  have hab : (n.1 : ℝ) / (2 : ℝ) ^ (k - 1) ≤ ((n.1 : ℝ) + 1) / (2 : ℝ) ^ (k - 1) :=
    div_le_div_of_nonneg_right (by linarith) hp.le
  have hint_lhs : IntervalIntegrable (fun t ↦ (h t - h (dyadicMidpoint k n)) ^ 2)
      MeasureTheory.volume ((n.1 : ℝ) / (2 : ℝ) ^ (k - 1))
      (((n.1 : ℝ) + 1) / (2 : ℝ) ^ (k - 1)) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (((hh_cont.mono (dyadicSubinterval_subset_Icc k n)).sub
      continuousOn_const).pow 2).integrableOn_Icc
  exact intervalIntegral.integral_mono_on hab hint_lhs (hg_cont.intervalIntegrable _ _) hpt

private theorem continuousOn_of_lipschitz_Icc {h : ℝ → ℝ} {L : ℝ}
    (hh_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |h x - h y| ≤ L * |x - y|) :
    ContinuousOn h (Set.Icc (0 : ℝ) 1) := by
  have hL0 : 0 ≤ L := by
    have h01 := hh_lip 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    norm_num at h01; linarith [abs_nonneg (h 0 - h 1)]
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  exact (hh_lip y hy x hx).trans_lt (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    ((mul_lt_mul_of_pos_left hxy (by linarith)).trans_eq (mul_div_cancel₀ ε (by linarith))))

/-- Sharp quantitative `L²[0, 1]` convergence rate `L ^ 2 / (3 * 2 ^ (2 * k))` for
`sotwApprox k M h` when `h` is `L`-Lipschitz on `[0, 1]`, valid for all `1 ≤ k` and `1 ≤ M`. -/
theorem integral_sub_sotwApprox_sq_le_of_lipschitz {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    {h : ℝ → ℝ} {L : ℝ}
    (hh_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |h x - h y| ≤ L * |x - y|) :
    (∫ t in (0 : ℝ)..1, (h t - sotwApprox k M h t) ^ 2) ≤ L ^ 2 / (3 * (2 : ℝ) ^ (2 * k)) := by
  have hh_cont := continuousOn_of_lipschitz_Icc hh_lip
  refine (integral_sub_sotwApprox_sq_le_sum_dyadic hk hM hh_cont).trans ?_
  let p : ℝ := (2 : ℝ) ^ (k - 1)
  have hp : 0 < p := by positivity
  have hsub_bound : ∀ n : Fin (2 ^ (k - 1)),
      (∫ t in ((n.1 : ℝ) / p)..(((n.1 : ℝ) + 1) / p), (h t - h (dyadicMidpoint k n)) ^ 2) ≤
        L ^ 2 / (12 * p ^ 3) := fun n ↦ by
    let c : ℝ := dyadicMidpoint k n
    have hsub_icc := dyadicSubinterval_subset_Icc k n
    have hc_mem := hsub_icc (dyadicMidpoint_mem_Icc k n)
    have hmono := dyadicSubinterval_integral_le (g := fun t ↦ L ^ 2 * (t - c) ^ 2) hh_cont
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)) n fun t ht ↦ by
        simpa only [sq_abs, mul_pow] using
          pow_le_pow_left₀ (abs_nonneg _) (hh_lip t (hsub_icc ht) c hc_mem) 2
    refine hmono.trans_eq ?_
    have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ L ^ 2 * (x - c) ^ 3 / 3)
        (L ^ 2 * (t - c) ^ 2) t := fun t ↦ by
      have hcomp := (hasDerivAt_pow 3 (t - c)).comp t ((hasDerivAt_id t).sub_const c)
      change HasDerivAt (fun x : ℝ ↦ (x - c) ^ 3) _ t at hcomp
      exact ((hcomp.const_mul (L ^ 2)).div_const 3).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable _ _)]
    dsimp only [c, dyadicMidpoint, p]; field_simp [hp.ne']; ring
  refine (Finset.sum_le_sum fun n _ ↦ hsub_bound n).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  change p * (L ^ 2 / (12 * p ^ 3)) = L ^ 2 / (3 * (2 : ℝ) ^ (2 * k))
  have hpow2k : (2 : ℝ) ^ (2 * k) = 4 * p ^ 2 := by
    dsimp only [p]; have hk_eq : 2 * k = 2 + 2 * (k - 1) := by omega
    rw [hk_eq, pow_add, pow_mul']; norm_num
  rw [hpow2k]; field_simp [hp.ne']; ring

/-- Dyadic-step corollary bounding `‖h - sotwApprox k M h‖₂²` by `L ^ 2 / 2 ^ (2 * (k - 1))` for
`L`-Lipschitz functions on `[0, 1]`. -/
theorem integral_sub_sotwApprox_sq_le_pow_of_lipschitz {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    {h : ℝ → ℝ} {L : ℝ}
    (hh_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |h x - h y| ≤ L * |x - y|) :
    (∫ t in (0 : ℝ)..1, (h t - sotwApprox k M h t) ^ 2) ≤ L ^ 2 / (2 : ℝ) ^ (2 * (k - 1)) := by
  refine (integral_sub_sotwApprox_sq_le_of_lipschitz hk hM hh_lip).trans ?_
  have hpow : (2 : ℝ) ^ (2 * (k - 1)) ≤ (2 : ℝ) ^ (2 * k) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact div_le_div_of_nonneg_left (sq_nonneg L) (by positivity)
    (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k) by positivity])

/-- Uniform-in-`M` `L²[0, 1]` convergence of `sotwApprox k M h` as `k → ∞` for every function `h`
continuous on `[0, 1]`. -/
theorem exists_integral_sub_sotwApprox_sq_lt {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ M ≥ 1,
      (∫ t in (0 : ℝ)..1, (h t - sotwApprox k M h t) ^ 2) < ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hh_cont)
    (Real.sqrt (ε / 2)) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨K₀ + 1, fun k hk M hM ↦ ?_⟩
  let p : ℝ := (2 : ℝ) ^ (k - 1)
  have hp_pos : 0 < p := by positivity
  have hK0_lt_pow : (K₀ : ℝ) < (2 : ℝ) ^ K₀ := by exact_mod_cast Nat.lt_two_pow_self
  have hp_gt : 1 / δ < p :=
    (hK₀.trans hK0_lt_pow).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have hmesh_lt : 1 / p < δ :=
    (div_lt_iff₀ hp_pos).mpr (by linarith [(div_lt_iff₀ hδ_pos).mp hp_gt])
  refine lt_of_le_of_lt (integral_sub_sotwApprox_sq_le_sum_dyadic (by omega) hM hh_cont) ?_
  have hsub_le : ∀ n : Fin (2 ^ (k - 1)),
      (∫ t in ((n.1 : ℝ) / p)..(((n.1 : ℝ) + 1) / p), (h t - h (dyadicMidpoint k n)) ^ 2) ≤
        (ε / 2) / p := fun n ↦ by
    have hsub_icc := dyadicSubinterval_subset_Icc k n
    have hc_icc := dyadicMidpoint_mem_Icc k n
    have hmono := dyadicSubinterval_integral_le hh_cont continuous_const n fun t ht ↦ by
      have hba : ((n.1 : ℝ) + 1) / p - (n.1 : ℝ) / p = 1 / p := by field_simp [hp_pos.ne']; ring
      have habs : |t - dyadicMidpoint k n| ≤ 1 / p := by
        rw [← hba]; exact abs_le.mpr ⟨by linarith [ht.1, hc_icc.2], by linarith [ht.2, hc_icc.1]⟩
      have hh_lt : |h t - h (dyadicMidpoint k n)| < Real.sqrt (ε / 2) := by
        simpa [Real.dist_eq] using hδ t (hsub_icc ht) _ (hsub_icc hc_icc)
          (by rw [Real.dist_eq]; linarith)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hh_lt.le 2
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at hsq
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hp_pos.ne']; ring
  have hsum_le := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hsub_le n
  have hsum_eq : (∑ _n : Fin (2 ^ (k - 1)), (ε / 2) / p) = ε / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    exact mul_div_cancel₀ (ε / 2) hp_pos.ne'
  linarith

/-- For any fixed polynomial truncation order `M ≥ 1` and any continuous function `h` on `[0, 1]`,
`∫ t in 0..1, (h t - sotwApprox k M h t) ^ 2 → 0` as `k → ∞`. -/
theorem tendsto_integral_sub_sotwApprox_sq_atTop {M : ℕ} (hM : 1 ≤ M) {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    Filter.Tendsto (fun k : ℕ ↦ ∫ t in (0 : ℝ)..1, (h t - sotwApprox k M h t) ^ 2)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := exists_integral_sub_sotwApprox_sq_lt hh_cont hε
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)]
  exact hK k hk M hM

/-- Joint `(k, M) → (∞, ∞)` `L²[0, 1]` convergence of `sotwApprox` for every continuous function
`h` on `[0, 1]`. -/
theorem tendsto_integral_sub_sotwApprox_sq_prod {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ ∫ t in (0 : ℝ)..1, (h t - sotwApprox p.1 p.2 h t) ^ 2)
      (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK⟩ := exists_integral_sub_sotwApprox_sq_lt hh_cont hε
  refine Filter.Eventually.mono
    (Filter.prod_mem_prod (Filter.eventually_ge_atTop K) (Filter.eventually_ge_atTop 1)) ?_
  rintro ⟨k, M⟩ ⟨hk, hM⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)]
  exact hK k hk M hM

/-- Combined `L²[0, 1]` boundedness and convergence theorem for continuous functions `h` on `[0, 1]`
bounded in magnitude by `β`. -/
theorem sotwApprox_bounded_and_tendsto {h : ℝ → ℝ} {β : ℝ}
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    (hh_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ β) :
    (∀ k ≥ 1, ∀ M : ℕ,
        (∫ t in (0 : ℝ)..1, (sotwApprox k M h t) ^ 2) ≤ β ^ 2 ∧
          (∫ t in (0 : ℝ)..1, (h t - sotwApprox k M h t) ^ 2) ≤ β ^ 2) ∧
      (∀ M ≥ 1, Filter.Tendsto (fun k : ℕ ↦ ∫ t in (0 : ℝ)..1, (h t - sotwApprox k M h t) ^ 2)
        Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦ ∫ t in (0 : ℝ)..1, (h t - sotwApprox p.1 p.2 h t) ^ 2)
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
  have hh_lp := memLp_of_continuousOn_Icc hh_cont
  exact ⟨fun _ hk M ↦ ⟨integral_sotwApprox_sq_le_sq hk hh_lp hh_bdd,
    integral_sub_sotwApprox_sq_le_sq hk hh_lp hh_bdd⟩,
    fun _ hM ↦ tendsto_integral_sub_sotwApprox_sq_atTop hM hh_cont,
    tendsto_integral_sub_sotwApprox_sq_prod hh_cont⟩

/-! ### Twice-Integrated SOTW Approximations, Gram Expansion, and Error Convergence -/

/-- Twice-integrated SOTW approximation matching initial data `s(0)` and `s'(0)`. -/
@[expose] noncomputable def ivpSOTWApprox (k M : ℕ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  s 0 + t * deriv s 0 +
    ∑ i : Fin (2 ^ (k - 1) * M), sotwCoeffVec k M (iteratedDeriv 2 s) i * sotwBasisInt2 k M i t

/-- Function-level unfolding equation for `ivpSOTWApprox`. -/
theorem ivpSOTWApprox_def (k M : ℕ) (s : ℝ → ℝ) :
    ivpSOTWApprox k M s = fun t ↦ s 0 + t * deriv s 0 +
      ∑ i : Fin (2 ^ (k - 1) * M),
        sotwCoeffVec k M (iteratedDeriv 2 s) i * sotwBasisInt2 k M i t := rfl

/-- Pointwise evaluation of `ivpSOTWApprox`. -/
@[simp, grind =] theorem ivpSOTWApprox_apply (k M : ℕ) (s : ℝ → ℝ) (t : ℝ) :
    ivpSOTWApprox k M s t = s 0 + t * deriv s 0 +
      ∑ i : Fin (2 ^ (k - 1) * M),
        sotwCoeffVec k M (iteratedDeriv 2 s) i * sotwBasisInt2 k M i t := rfl

/-- Global continuity of `ivpSOTWApprox k M s` on `ℝ`. -/
theorem continuous_ivpSOTWApprox (k M : ℕ) (s : ℝ → ℝ) : Continuous (ivpSOTWApprox k M s) :=
  (continuous_const.add (continuous_id.mul continuous_const)).add
    (continuous_fin_sum_local fun i ↦ continuous_const.mul (continuous_sotwBasisInt2 k M i))

/-- Continuity of `ivpSOTWApprox k M s` on `[0, 1]`. -/
theorem continuousOn_ivpSOTWApprox (k M : ℕ) (s : ℝ → ℝ) :
    ContinuousOn (ivpSOTWApprox k M s) (Set.Icc 0 1) :=
  (continuous_ivpSOTWApprox k M s).continuousOn

/-- Initial-value preservation `ivpSOTWApprox k M s 0 = s 0`. -/
theorem ivpSOTWApprox_zero (k M : ℕ) (s : ℝ → ℝ) : ivpSOTWApprox k M s 0 = s 0 := by
  simp [ivpSOTWApprox_apply]

/-- Initial-slope preservation `deriv (ivpSOTWApprox k M s) 0 = deriv s 0`. -/
theorem deriv_ivpSOTWApprox_zero (k M : ℕ) (s : ℝ → ℝ) :
    deriv (ivpSOTWApprox k M s) 0 = deriv s 0 := by
  have hlin : HasDerivAt (fun x : ℝ ↦ s 0 + x * deriv s 0) (deriv s 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (deriv s 0)).const_add (s 0)
  have hd := hlin.add (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasDerivAt_sotwBasisInt2 k M i 0).const_mul (sotwCoeffVec k M (iteratedDeriv 2 s) i))
  change HasDerivAt (ivpSOTWApprox k M s) _ 0 at hd; rw [hd.deriv]; simp

/-- Twice-integrated Dirichlet SOTW approximation enforcing `s(0)` and `s(1)`. -/
@[expose] noncomputable def dirichletSOTWApprox (k M : ℕ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  dirichletSOTWCandidate k M (s 0) (s 1) (sotwCoeffVec k M (iteratedDeriv 2 s)) t

/-- Function-level unfolding equation for `dirichletSOTWApprox`. -/
theorem dirichletSOTWApprox_def (k M : ℕ) (s : ℝ → ℝ) : dirichletSOTWApprox k M s =
    dirichletSOTWCandidate k M (s 0) (s 1) (sotwCoeffVec k M (iteratedDeriv 2 s)) := rfl

/-- Pointwise evaluation of `dirichletSOTWApprox`. -/
@[simp, grind =] theorem dirichletSOTWApprox_apply (k M : ℕ) (s : ℝ → ℝ) (t : ℝ) :
    dirichletSOTWApprox k M s t =
      dirichletSOTWCandidate k M (s 0) (s 1) (sotwCoeffVec k M (iteratedDeriv 2 s)) t := rfl

/-- Global continuity of `dirichletSOTWApprox k M s` on `ℝ`. -/
theorem continuous_dirichletSOTWApprox (k M : ℕ) (s : ℝ → ℝ) :
    Continuous (dirichletSOTWApprox k M s) :=
  continuous_dirichletSOTWCandidate k M (s 0) (s 1) (sotwCoeffVec k M (iteratedDeriv 2 s))

/-- Continuity of `dirichletSOTWApprox k M s` on `[0, 1]`. -/
theorem continuousOn_dirichletSOTWApprox (k M : ℕ) (s : ℝ → ℝ) :
    ContinuousOn (dirichletSOTWApprox k M s) (Set.Icc 0 1) :=
  (continuous_dirichletSOTWApprox k M s).continuousOn

/-- Left Dirichlet boundary preservation `dirichletSOTWApprox k M s 0 = s 0`. -/
theorem dirichletSOTWApprox_zero (k M : ℕ) (s : ℝ → ℝ) : dirichletSOTWApprox k M s 0 = s 0 := by
  simp [dirichletSOTWApprox_apply]

/-- Right Dirichlet boundary preservation `dirichletSOTWApprox k M s 1 = s 1`. -/
theorem dirichletSOTWApprox_one (k M : ℕ) (s : ℝ → ℝ) : dirichletSOTWApprox k M s 1 = s 1 := by
  simp [dirichletSOTWApprox_apply]

/-- Twice-integrated mixed Neumann–Robin SOTW approximation enforcing `s'(0)` and
`m_bc * s(1) + n_bc * s'(1)`. -/
@[expose] noncomputable def robinSOTWApprox (k M : ℕ) (m_bc n_bc : ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  robinSOTWCandidate k M (deriv s 0) (m_bc * s 1 + n_bc * deriv s 1) m_bc n_bc
    (sotwCoeffVec k M (iteratedDeriv 2 s)) t

/-- Function-level unfolding equation for `robinSOTWApprox`. -/
theorem robinSOTWApprox_def (k M : ℕ) (m_bc n_bc : ℝ) (s : ℝ → ℝ) :
    robinSOTWApprox k M m_bc n_bc s = robinSOTWCandidate k M (deriv s 0)
      (m_bc * s 1 + n_bc * deriv s 1) m_bc n_bc (sotwCoeffVec k M (iteratedDeriv 2 s)) := rfl

/-- Pointwise evaluation of `robinSOTWApprox`. -/
@[simp, grind =] theorem robinSOTWApprox_apply (k M : ℕ) (m_bc n_bc : ℝ) (s : ℝ → ℝ) (t : ℝ) :
    robinSOTWApprox k M m_bc n_bc s t = robinSOTWCandidate k M (deriv s 0)
      (m_bc * s 1 + n_bc * deriv s 1) m_bc n_bc (sotwCoeffVec k M (iteratedDeriv 2 s)) t := rfl

/-- Global continuity of `robinSOTWApprox k M m_bc n_bc s` on `ℝ`. -/
theorem continuous_robinSOTWApprox (k M : ℕ) (m_bc n_bc : ℝ) (s : ℝ → ℝ) :
    Continuous (robinSOTWApprox k M m_bc n_bc s) :=
  continuous_robinSOTWCandidate k M (deriv s 0) (m_bc * s 1 + n_bc * deriv s 1) m_bc n_bc
    (sotwCoeffVec k M (iteratedDeriv 2 s))

/-- Continuity of `robinSOTWApprox k M m_bc n_bc s` on `[0, 1]`. -/
theorem continuousOn_robinSOTWApprox (k M : ℕ) (m_bc n_bc : ℝ) (s : ℝ → ℝ) :
    ContinuousOn (robinSOTWApprox k M m_bc n_bc s) (Set.Icc 0 1) :=
  (continuous_robinSOTWApprox k M m_bc n_bc s).continuousOn

/-- Left Neumann boundary preservation `deriv (robinSOTWApprox k M m_bc n_bc s) 0 = deriv s 0`. -/
theorem deriv_robinSOTWApprox_zero (k M : ℕ) (m_bc n_bc : ℝ) (s : ℝ → ℝ) :
    deriv (robinSOTWApprox k M m_bc n_bc s) 0 = deriv s 0 := by
  rw [robinSOTWApprox_def, deriv_robinSOTWCandidate_zero]

/-- Right Robin boundary preservation for `robinSOTWApprox` when `m_bc ≠ 0`. -/
theorem robinSOTWApprox_bc_one (k M : ℕ) {m_bc : ℝ} (hm : m_bc ≠ 0) (n_bc : ℝ) (s : ℝ → ℝ) :
    m_bc * robinSOTWApprox k M m_bc n_bc s 1 + n_bc * deriv (robinSOTWApprox k M m_bc n_bc s) 1 =
      m_bc * s 1 + n_bc * deriv s 1 := by
  rw [robinSOTWApprox_def]
  exact robinSOTWCandidate_bc_one k M (deriv s 0) (m_bc * s 1 + n_bc * deriv s 1) hm n_bc _

/-- Truncation error `s t - ivpSOTWApprox k M s t` of the initial-value SOTW approximation. -/
@[expose] noncomputable def ivpSOTWError (k M : ℕ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  s t - ivpSOTWApprox k M s t

/-- Function-level unfolding equation for `ivpSOTWError`. -/
theorem ivpSOTWError_def (k M : ℕ) (s : ℝ → ℝ) :
    ivpSOTWError k M s = fun t ↦ s t - ivpSOTWApprox k M s t := rfl

/-- Pointwise evaluation of `ivpSOTWError`. -/
@[simp, grind =] theorem ivpSOTWError_apply (k M : ℕ) (s : ℝ → ℝ) (t : ℝ) :
    ivpSOTWError k M s t = s t - ivpSOTWApprox k M s t := rfl

/-- Truncation error `s t - dirichletSOTWApprox k M s t` of the Dirichlet SOTW approximation. -/
@[expose] noncomputable def dirichletSOTWError (k M : ℕ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  s t - dirichletSOTWApprox k M s t

/-- Function-level unfolding equation for `dirichletSOTWError`. -/
theorem dirichletSOTWError_def (k M : ℕ) (s : ℝ → ℝ) :
    dirichletSOTWError k M s = fun t ↦ s t - dirichletSOTWApprox k M s t := rfl

/-- Pointwise evaluation of `dirichletSOTWError`. -/
@[simp, grind =] theorem dirichletSOTWError_apply (k M : ℕ) (s : ℝ → ℝ) (t : ℝ) :
    dirichletSOTWError k M s t = s t - dirichletSOTWApprox k M s t := rfl

/-- Truncation error `s t - robinSOTWApprox k M m_bc n_bc s t` of the Robin SOTW approximation. -/
@[expose] noncomputable def robinSOTWError (k M : ℕ) (m_bc n_bc : ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  s t - robinSOTWApprox k M m_bc n_bc s t

/-- Function-level unfolding equation for `robinSOTWError`. -/
theorem robinSOTWError_def (k M : ℕ) (m_bc n_bc : ℝ) (s : ℝ → ℝ) :
    robinSOTWError k M m_bc n_bc s = fun t ↦ s t - robinSOTWApprox k M m_bc n_bc s t := rfl

/-- Pointwise evaluation of `robinSOTWError`. -/
@[simp, grind =] theorem robinSOTWError_apply (k M : ℕ) (m_bc n_bc : ℝ) (s : ℝ → ℝ) (t : ℝ) :
    robinSOTWError k M m_bc n_bc s t = s t - robinSOTWApprox k M m_bc n_bc s t := rfl

/-- Exact bilinear Gram expansion of the squared `L²[0, 1]` norm of any finite linear combination
of twice-integrated SOTW basis elements `sotwBasisInt2 k M i`. -/
theorem integral_sum_sotwBasisInt2_sq (k M : ℕ) (δ : Fin (2 ^ (k - 1) * M) → ℝ) :
    (∫ t in (0 : ℝ)..1, (∑ i : Fin (2 ^ (k - 1) * M), δ i * sotwBasisInt2 k M i t) ^ 2) =
      ∑ i : Fin (2 ^ (k - 1) * M), ∑ j : Fin (2 ^ (k - 1) * M),
        δ i * δ j * ∫ t in (0 : ℝ)..1, sotwBasisInt2 k M i t * sotwBasisInt2 k M j t := by
  let g := fun i j (t : ℝ) ↦ (δ i * sotwBasisInt2 k M i t) * (δ j * sotwBasisInt2 k M j t)
  have hint_ij : ∀ i j, IntervalIntegrable (g i j) MeasureTheory.volume 0 1 := fun i j ↦
    ((continuous_const.mul (continuous_sotwBasisInt2 k M i)).mul
      (continuous_const.mul (continuous_sotwBasisInt2 k M j))).intervalIntegrable 0 1
  have hprod : (fun t : ℝ ↦ (∑ i : Fin (2 ^ (k - 1) * M), δ i * sotwBasisInt2 k M i t) ^ 2) =
      fun t : ℝ ↦ ∑ i, ∑ j, g i j t := funext fun _ ↦ by rw [sq, Finset.sum_mul_sum]
  rw [hprod, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hint_ij i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : g i j = fun t ↦ (δ i * δ j) * (sotwBasisInt2 k M i t * sotwBasisInt2 k M j t) :=
      funext fun _ ↦ by dsimp [g]; ring
    rw [heq, intervalIntegral.integral_const_mul]
  · exact fun i _ ↦ (continuous_fin_sum_local fun j ↦
      (continuous_const.mul (continuous_sotwBasisInt2 k M i)).mul
        (continuous_const.mul (continuous_sotwBasisInt2 k M j))).intervalIntegrable 0 1

private theorem deriv_sub_zero_eq_integral_iteratedDeriv_two {s : ℝ → ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    deriv s τ - deriv s 0 = ∫ u in (0 : ℝ)..τ, iteratedDeriv 2 s u := by
  have hsub : Set.uIcc 0 τ ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hτ.1]; exact Set.Icc_subset_Icc_right hτ.2
  have hd : ∀ u ∈ Set.uIcc 0 τ, HasDerivAt (deriv s) (iteratedDeriv 2 s u) u := fun u hu ↦ by
    rw [iteratedDeriv_two_eq_deriv_deriv]; exact (hs_diff u (hsub hu)).2.hasDerivAt
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume)
    hτ.1).mpr ((hs''_cont.mono (Set.Icc_subset_Icc_right hτ.2)).integrableOn_Icc)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm

private theorem first_error_eq_integral_sub_sotwApprox (k M : ℕ) {s : ℝ → ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (deriv s τ - deriv s 0) - (∑ i : Fin (2 ^ (k - 1) * M),
        sotwCoeffVec k M (iteratedDeriv 2 s) i * sotwBasisInt1 k M i τ) =
      ∫ u in (0 : ℝ)..τ, (iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u) := by
  have hint_s2 := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume)
    hτ.1).mpr ((hs''_cont.mono (Set.Icc_subset_Icc_right hτ.2)).integrableOn_Icc)
  have happ_int : (∫ u in (0 : ℝ)..τ, sotwApprox k M (iteratedDeriv 2 s) u) =
      ∑ i : Fin (2 ^ (k - 1) * M),
        sotwCoeffVec k M (iteratedDeriv 2 s) i * sotwBasisInt1 k M i τ := by
    rw [funext (sotwApprox_eq_sum_basisVec k M (iteratedDeriv 2 s)),
      intervalIntegral.integral_finsetSum (fun i _ ↦
        (intervalIntegrable_sotwBasisVec k M i 0 τ).const_mul _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, ← sotwBasisInt1_def]
  rw [intervalIntegral.integral_sub hint_s2 (intervalIntegrable_sotwApprox k M _ 0 τ),
    ← deriv_sub_zero_eq_integral_iteratedDeriv_two hs_diff hs''_cont hτ, happ_int]

/-- Exact iterated-integral representation of `ivpSOTWError k M s t` on `[0, 1]`. -/
theorem ivpSOTWError_eq_iterated_integral (k M : ℕ) {s : ℝ → ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ivpSOTWError k M s t = ∫ τ in (0 : ℝ)..t, ∫ u in (0 : ℝ)..τ,
      (iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u) := by
  have hs'_cont : ContinuousOn (deriv s) (Set.Icc (0 : ℝ) 1) :=
    fun τ hτ ↦ (hs_diff τ hτ).2.continuousAt.continuousWithinAt
  have hsub_uicc : Set.uIcc 0 t ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
  have hint_ds := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume)
    ht.1).mpr ((hs'_cont.mono (Set.Icc_subset_Icc_right ht.2)).integrableOn_Icc)
  have hs_ftc : (∫ τ in (0 : ℝ)..t, deriv s τ) = s t - s 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ (hs_diff τ (hsub_uicc hτ)).1.hasDerivAt) hint_ds
  let sum1 : ℝ → ℝ := fun τ ↦ ∑ i : Fin (2 ^ (k - 1) * M),
    sotwCoeffVec k M (iteratedDeriv 2 s) i * sotwBasisInt1 k M i τ
  have hint_sum1 : IntervalIntegrable sum1 MeasureTheory.volume 0 t :=
    (continuous_fin_sum_local fun i ↦
      continuous_const.mul (continuous_sotwBasisInt1 k M i)).intervalIntegrable 0 t
  have hsum1_int : (∫ τ in (0 : ℝ)..t, sum1 τ) = ∑ i : Fin (2 ^ (k - 1) * M),
      sotwCoeffVec k M (iteratedDeriv 2 s) i * sotwBasisInt2 k M i t := by
    dsimp only [sum1]
    rw [intervalIntegral.integral_finsetSum (fun i _ ↦
      ((continuous_sotwBasisInt1 k M i).intervalIntegrable 0 t).const_mul _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, ← sotwBasisInt2_def]
  rw [← intervalIntegral.integral_congr fun _ hτ ↦
      first_error_eq_integral_sub_sotwApprox k M hs_diff hs''_cont (hsub_uicc hτ),
    intervalIntegral.integral_sub (hint_ds.sub intervalIntegrable_const) hint_sum1,
    intervalIntegral.integral_sub hint_ds intervalIntegrable_const, hs_ftc,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, hsum1_int,
    ivpSOTWError_apply, ivpSOTWApprox_apply]
  ring

/-- Algebraic relation expressing `dirichletSOTWError k M s t` in terms of `ivpSOTWError k M s`. -/
theorem dirichletSOTWError_eq_ivpSOTWError_sub (k M : ℕ) (s : ℝ → ℝ) (t : ℝ) :
    dirichletSOTWError k M s t = ivpSOTWError k M s t - t * ivpSOTWError k M s 1 := by
  rw [dirichletSOTWError_apply, dirichletSOTWApprox_apply, dirichletSOTWCandidate_def,
    dirichletBoundaryTerm_def, ivpSOTWError_apply, ivpSOTWError_apply, ivpSOTWApprox_apply,
    ivpSOTWApprox_apply]; ring

/-- Algebraic relation expressing `robinSOTWError k M m_bc n_bc s t` in terms of
`ivpSOTWError k M s` and the endpoint first-derivative error when `m_bc ≠ 0`. -/
theorem robinSOTWError_eq_ivpSOTWError_sub (k M : ℕ) {m_bc : ℝ} (hm : m_bc ≠ 0) (n_bc : ℝ)
    (s : ℝ → ℝ) (t : ℝ) :
    robinSOTWError k M m_bc n_bc s t = ivpSOTWError k M s t - ivpSOTWError k M s 1 -
      (n_bc / m_bc) * ((deriv s 1 - deriv s 0) - ∑ i : Fin (2 ^ (k - 1) * M),
        sotwCoeffVec k M (iteratedDeriv 2 s) i * sotwBasisInt1 k M i 1) := by
  rw [robinSOTWError_apply, robinSOTWApprox_apply, robinSOTWCandidate_def, robinBoundaryTerm_def,
    ivpSOTWError_apply, ivpSOTWError_apply, ivpSOTWApprox_apply, ivpSOTWApprox_apply]
  simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ m_bc, mul_comm _ n_bc,
    mul_assoc, ← Finset.mul_sum]; field_simp [hm]; ring

private theorem integral_abs_le_sqrt_integral_sq {e : ℝ → ℝ}
    (he_lp : MeasureTheory.MemLp e 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (∫ u in (0 : ℝ)..1, |e u|) ≤ Real.sqrt (∫ u in (0 : ℝ)..1, (e u) ^ 2) := by
  have hint_abs : IntervalIntegrable (fun u ↦ |e u|) MeasureTheory.volume 0 1 := by
    simpa [Real.norm_eq_abs] using intervalIntegrable_of_memLp_Icc he_lp.norm
  have hint_sq := intervalIntegrable_sq_of_memLp_Icc he_lp
  let c : ℝ := ∫ u in (0 : ℝ)..1, |e u|
  have hc_nonneg : 0 ≤ c := intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ abs_nonneg (e u)
  have hvar_nonneg : 0 ≤ ∫ u in (0 : ℝ)..1, (|e u| - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have heq : (fun u ↦ (|e u| - c) ^ 2) = fun u ↦ ((e u) ^ 2 - (2 * c) * |e u|) + c ^ 2 :=
    funext fun u ↦ by
      linarith [sq_abs (e u), show (|e u| - c) ^ 2 = |e u| ^ 2 - (2 * c) * |e u| + c ^ 2 by ring]
  have hvar_eq : (∫ u in (0 : ℝ)..1, (|e u| - c) ^ 2) =
      (∫ u in (0 : ℝ)..1, (e u) ^ 2) - c ^ 2 := by
    rw [heq, intervalIntegral.integral_add (hint_sq.sub (hint_abs.const_mul (2 * c)))
      intervalIntegrable_const, intervalIntegral.integral_sub hint_sq (hint_abs.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    change (∫ u in (0 : ℝ)..1, (e u) ^ 2) - 2 * c * c + 1 * c ^ 2 =
      (∫ u in (0 : ℝ)..1, (e u) ^ 2) - c ^ 2; ring
  exact (Real.sqrt_sq hc_nonneg).symm.trans_le (Real.sqrt_le_sqrt (by linarith))

private theorem abs_integral_zero_tau_le_sqrt_sq {e : ℝ → ℝ}
    (he_lp : MeasureTheory.MemLp e 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |∫ u in (0 : ℝ)..τ, e u| ≤ Real.sqrt (∫ u in (0 : ℝ)..1, (e u) ^ 2) := by
  have hint_abs01 : IntervalIntegrable (fun u ↦ |e u|) MeasureTheory.volume 0 1 := by
    simpa [Real.norm_eq_abs] using intervalIntegrable_of_memLp_Icc he_lp.norm
  have h01 : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hint_abs0τ := hint_abs01.mono_set (h01 ▸ Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hτ)
  have hint_absτ1 := hint_abs01.mono_set (h01 ▸ Set.uIcc_subset_Icc hτ ⟨zero_le_one, le_rfl⟩)
  have h1 : |∫ u in (0 : ℝ)..τ, e u| ≤ ∫ u in (0 : ℝ)..τ, |e u| :=
    intervalIntegral.abs_integral_le_integral_abs hτ.1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_abs0τ hint_absτ1
  have hrem : 0 ≤ ∫ u in τ..1, |e u| :=
    intervalIntegral.integral_nonneg hτ.2 fun u _ ↦ abs_nonneg (e u)
  exact (h1.trans (by linarith)).trans (integral_abs_le_sqrt_integral_sq he_lp)

private theorem abs_ivpSOTWError_le_sqrt (k M : ℕ) {s : ℝ → ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |ivpSOTWError k M s t| ≤ Real.sqrt (∫ u in (0 : ℝ)..1,
      (iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u) ^ 2) := by
  let e : ℝ → ℝ := fun u ↦ iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u
  have he_lp : MeasureTheory.MemLp e 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (memLp_of_continuousOn_Icc hs''_cont).sub (memLp_sotwApprox k M (iteratedDeriv 2 s))
  rw [ivpSOTWError_eq_iterated_integral k M hs_diff hs''_cont ht]
  let F : ℝ → ℝ := fun τ ↦ ∫ u in (0 : ℝ)..τ, e u
  have hs'_cont : ContinuousOn (deriv s) (Set.Icc (0 : ℝ) t) :=
    fun τ hτ ↦ (hs_diff τ ⟨hτ.1, hτ.2.trans ht.2⟩).2.continuousAt.continuousWithinAt
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) t) :=
    ((hs'_cont.sub continuousOn_const).sub
      (continuous_fin_sum_local fun i ↦
        continuous_const.mul (continuous_sotwBasisInt1 k M i)).continuousOn).congr fun τ hτ ↦
      (first_error_eq_integral_sub_sotwApprox k M hs_diff hs''_cont ⟨hτ.1, hτ.2.trans ht.2⟩).symm
  have hint_absF := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume)
    ht.1).mpr hF_cont.abs.integrableOn_Icc
  have h2 : (∫ τ in (0 : ℝ)..t, |F τ|) ≤
      ∫ _ in (0 : ℝ)..t, Real.sqrt (∫ u in (0 : ℝ)..1, (e u) ^ 2) :=
    intervalIntegral.integral_mono_on ht.1 hint_absF intervalIntegrable_const fun τ hτ ↦
      abs_integral_zero_tau_le_sqrt_sq he_lp ⟨hτ.1, hτ.2.trans ht.2⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
  exact ((intervalIntegral.abs_integral_le_integral_abs ht.1).trans h2).trans
    ((mul_le_mul_of_nonneg_right ht.2 (Real.sqrt_nonneg _)).trans_eq (one_mul _))

private theorem maxAbsErrorOnGrid_collocationFinset_le_maxAbsErrorIcc {k M : ℕ} (hk : 1 ≤ k)
    (hM : 1 ≤ M) {s sApprox : ℝ → ℝ} (hs : ContinuousOn s (Set.Icc 0 1))
    (hsApprox : ContinuousOn sApprox (Set.Icc 0 1)) :
    maxAbsErrorOnGrid (collocationFinset k M) (collocationFinset_nonempty hM) s sApprox ≤
      maxAbsErrorIcc s sApprox :=
  maxAbsErrorOnGrid_le_maxAbsErrorIcc (collocationFinset_nonempty hM) hs hsApprox fun t ht ↦ by
    obtain ⟨l, rfl⟩ := (mem_collocationFinset_iff k M t).mp ht
    exact collocationNode_mem_Icc hk hM l

private theorem integral_sub_sq_le_of_maxAbsErrorIcc_le {s sApprox : ℝ → ℝ} {C : ℝ}
    (hs : ContinuousOn s (Set.Icc 0 1)) (hsApprox : ContinuousOn sApprox (Set.Icc 0 1))
    (hmax : maxAbsErrorIcc s sApprox ≤ C) :
    (∫ t in (0 : ℝ)..1, (s t - sApprox t) ^ 2) ≤ C ^ 2 := by
  have hint_lhs := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume)
    zero_le_one).mpr (((hs.sub hsApprox).pow 2).integrableOn_Icc)
  have hmono : (∫ t in (0 : ℝ)..1, (s t - sApprox t) ^ 2) ≤ ∫ _ in (0 : ℝ)..1, C ^ 2 :=
    intervalIntegral.integral_mono_on zero_le_one hint_lhs intervalIntegrable_const fun t ht ↦ by
      have habs : |s t - sApprox t| ≤ C := by
        simpa only [absError_apply] using (absError_le_maxAbsErrorIcc hs hsApprox ht).trans hmax
      rw [← sq_abs (s t - sApprox t)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  simpa using hmono

/-- Uniform stability bound `maxAbsErrorIcc s (ivpSOTWApprox k M s) ≤ ‖s'' - sotwApprox k M s''‖₂`
on `[0, 1]`. -/
theorem maxAbsErrorIcc_ivpSOTWApprox_le (k M : ℕ) {s : ℝ → ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1)) :
    maxAbsErrorIcc s (ivpSOTWApprox k M s) ≤ Real.sqrt (∫ u in (0 : ℝ)..1,
      (iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u) ^ 2) := by
  rw [maxAbsErrorIcc_le_iff (fun t ht ↦ (hs_diff t ht).1.continuousAt.continuousWithinAt)
    (continuousOn_ivpSOTWApprox k M s)]
  intro t ht; rw [absError_apply, ← ivpSOTWError_apply]
  exact abs_ivpSOTWError_le_sqrt k M hs_diff hs''_cont ht

/-- Grid stability bound on `collocationFinset k M` for `ivpSOTWApprox k M s`. -/
theorem maxAbsErrorOnGrid_ivpSOTWApprox_le {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) {s : ℝ → ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1)) :
    maxAbsErrorOnGrid (collocationFinset k M) (collocationFinset_nonempty hM)
        s (ivpSOTWApprox k M s) ≤ Real.sqrt (∫ u in (0 : ℝ)..1,
      (iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u) ^ 2) :=
  (maxAbsErrorOnGrid_collocationFinset_le_maxAbsErrorIcc hk hM
    (fun t ht ↦ (hs_diff t ht).1.continuousAt.continuousWithinAt)
    (continuousOn_ivpSOTWApprox k M s)).trans
    (maxAbsErrorIcc_ivpSOTWApprox_le k M hs_diff hs''_cont)

/-- `L²[0, 1]` stability bound `∫ (ivpSOTWError k M s t) ^ 2 ≤ ∫ (s'' - sotwApprox k M s'') ^ 2`. -/
theorem integral_ivpSOTWError_sq_le (k M : ℕ) {s : ℝ → ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1)) :
    (∫ t in (0 : ℝ)..1, (ivpSOTWError k M s t) ^ 2) ≤
      ∫ u in (0 : ℝ)..1, (iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u) ^ 2 := by
  have hle := integral_sub_sq_le_of_maxAbsErrorIcc_le
    (fun t ht ↦ (hs_diff t ht).1.continuousAt.continuousWithinAt)
    (continuousOn_ivpSOTWApprox k M s) (maxAbsErrorIcc_ivpSOTWApprox_le k M hs_diff hs''_cont)
  simp_rw [← ivpSOTWError_apply] at hle
  rwa [Real.sq_sqrt (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)] at hle

/-- Uniform stability bound
`maxAbsErrorIcc s (dirichletSOTWApprox k M s) ≤ 2 * ‖s'' - sotwApprox k M s''‖₂` on `[0, 1]`. -/
theorem maxAbsErrorIcc_dirichletSOTWApprox_le (k M : ℕ) {s : ℝ → ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1)) :
    maxAbsErrorIcc s (dirichletSOTWApprox k M s) ≤ 2 * Real.sqrt (∫ u in (0 : ℝ)..1,
      (iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u) ^ 2) := by
  rw [maxAbsErrorIcc_le_iff (fun t ht ↦ (hs_diff t ht).1.continuousAt.continuousWithinAt)
    (continuousOn_dirichletSOTWApprox k M s)]
  intro t ht
  rw [absError_apply, ← dirichletSOTWError_apply, dirichletSOTWError_eq_ivpSOTWError_sub]
  have h1 := abs_ivpSOTWError_le_sqrt k M hs_diff hs''_cont ht
  have h2 := abs_ivpSOTWError_le_sqrt k M hs_diff hs''_cont ⟨zero_le_one, le_rfl⟩
  have htri : |ivpSOTWError k M s t - t * ivpSOTWError k M s 1| ≤
      |ivpSOTWError k M s t| + t * |ivpSOTWError k M s 1| := by
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg ht.1]
  linarith [(mul_le_mul_of_nonneg_right ht.2 (abs_nonneg (ivpSOTWError k M s 1))).trans_eq
    (one_mul _)]

/-- Grid stability bound on `collocationFinset k M` for `dirichletSOTWApprox k M s`. -/
theorem maxAbsErrorOnGrid_dirichletSOTWApprox_le {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) {s : ℝ → ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1)) :
    maxAbsErrorOnGrid (collocationFinset k M) (collocationFinset_nonempty hM)
        s (dirichletSOTWApprox k M s) ≤ 2 * Real.sqrt (∫ u in (0 : ℝ)..1,
      (iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u) ^ 2) :=
  (maxAbsErrorOnGrid_collocationFinset_le_maxAbsErrorIcc hk hM
    (fun t ht ↦ (hs_diff t ht).1.continuousAt.continuousWithinAt)
    (continuousOn_dirichletSOTWApprox k M s)).trans
    (maxAbsErrorIcc_dirichletSOTWApprox_le k M hs_diff hs''_cont)

/-- `L²[0, 1]` stability bound
`∫ (dirichletSOTWError k M s t) ^ 2 ≤ 4 * ∫ (s'' - sotwApprox k M s'') ^ 2`. -/
theorem integral_dirichletSOTWError_sq_le (k M : ℕ) {s : ℝ → ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1)) :
    (∫ t in (0 : ℝ)..1, (dirichletSOTWError k M s t) ^ 2) ≤
      4 * ∫ u in (0 : ℝ)..1, (iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u) ^ 2 := by
  have hle := integral_sub_sq_le_of_maxAbsErrorIcc_le
    (fun t ht ↦ (hs_diff t ht).1.continuousAt.continuousWithinAt)
    (continuousOn_dirichletSOTWApprox k M s)
    (maxAbsErrorIcc_dirichletSOTWApprox_le k M hs_diff hs''_cont)
  simp_rw [← dirichletSOTWError_apply] at hle
  rw [mul_pow, Real.sq_sqrt (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)]
    at hle
  norm_num at hle; exact hle

/-- Uniform stability bound
`maxAbsErrorIcc s (robinSOTWApprox k M m_bc n_bc s) ≤ (2 + |n_bc / m_bc|) * ‖s'' - sotwApprox‖₂`
when `m_bc ≠ 0`. -/
theorem maxAbsErrorIcc_robinSOTWApprox_le (k M : ℕ) {m_bc : ℝ} (hm : m_bc ≠ 0) (n_bc : ℝ)
    {s : ℝ → ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1)) :
    maxAbsErrorIcc s (robinSOTWApprox k M m_bc n_bc s) ≤
      (2 + |n_bc / m_bc|) * Real.sqrt (∫ u in (0 : ℝ)..1,
        (iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u) ^ 2) := by
  have he_lp : MeasureTheory.MemLp
      (fun u ↦ iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u) 2
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (memLp_of_continuousOn_Icc hs''_cont).sub (memLp_sotwApprox k M (iteratedDeriv 2 s))
  rw [maxAbsErrorIcc_le_iff (fun t ht ↦ (hs_diff t ht).1.continuousAt.continuousWithinAt)
    (continuousOn_robinSOTWApprox k M m_bc n_bc s)]
  intro t ht
  rw [absError_apply, ← robinSOTWError_apply, robinSOTWError_eq_ivpSOTWError_sub k M hm n_bc s t,
    first_error_eq_integral_sub_sotwApprox k M hs_diff hs''_cont ⟨zero_le_one, le_rfl⟩]
  have h1 := abs_ivpSOTWError_le_sqrt k M hs_diff hs''_cont ht
  have h2 := abs_ivpSOTWError_le_sqrt k M hs_diff hs''_cont ⟨zero_le_one, le_rfl⟩
  have h3 := abs_integral_zero_tau_le_sqrt_sq he_lp ⟨zero_le_one, le_rfl⟩
  let S : ℝ := Real.sqrt (∫ u in (0 : ℝ)..1,
    (iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u) ^ 2)
  let I₁ : ℝ := ∫ u in (0 : ℝ)..1, (iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u)
  have htri1 : |ivpSOTWError k M s t - ivpSOTWError k M s 1 - (n_bc / m_bc) * I₁| ≤
      |ivpSOTWError k M s t| + |ivpSOTWError k M s 1| + |n_bc / m_bc| * |I₁| := by
    refine (abs_sub _ _).trans ?_; rw [abs_mul]; exact add_le_add (abs_sub _ _) le_rfl
  change |ivpSOTWError k M s t - ivpSOTWError k M s 1 - (n_bc / m_bc) * I₁| ≤
    (2 + |n_bc / m_bc|) * S
  linarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg (n_bc / m_bc))]

/-- Grid stability bound on `collocationFinset k M` for `robinSOTWApprox k M m_bc n_bc s` when
`m_bc ≠ 0`. -/
theorem maxAbsErrorOnGrid_robinSOTWApprox_le {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) {m_bc : ℝ}
    (hm : m_bc ≠ 0) (n_bc : ℝ) {s : ℝ → ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1)) :
    maxAbsErrorOnGrid (collocationFinset k M) (collocationFinset_nonempty hM)
        s (robinSOTWApprox k M m_bc n_bc s) ≤
      (2 + |n_bc / m_bc|) * Real.sqrt (∫ u in (0 : ℝ)..1,
        (iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u) ^ 2) :=
  (maxAbsErrorOnGrid_collocationFinset_le_maxAbsErrorIcc hk hM
    (fun t ht ↦ (hs_diff t ht).1.continuousAt.continuousWithinAt)
    (continuousOn_robinSOTWApprox k M m_bc n_bc s)).trans
    (maxAbsErrorIcc_robinSOTWApprox_le k M hm n_bc hs_diff hs''_cont)

/-- `L²[0, 1]` stability bound for `robinSOTWError k M m_bc n_bc s` when `m_bc ≠ 0`. -/
theorem integral_robinSOTWError_sq_le (k M : ℕ) {m_bc : ℝ} (hm : m_bc ≠ 0) (n_bc : ℝ) {s : ℝ → ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1)) :
    (∫ t in (0 : ℝ)..1, (robinSOTWError k M m_bc n_bc s t) ^ 2) ≤
      (2 + |n_bc / m_bc|) ^ 2 * ∫ u in (0 : ℝ)..1,
        (iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u) ^ 2 := by
  have hle := integral_sub_sq_le_of_maxAbsErrorIcc_le
    (fun t ht ↦ (hs_diff t ht).1.continuousAt.continuousWithinAt)
    (continuousOn_robinSOTWApprox k M m_bc n_bc s)
    (maxAbsErrorIcc_robinSOTWApprox_le k M hm n_bc hs_diff hs''_cont)
  simp_rw [← robinSOTWError_apply] at hle
  rwa [mul_pow, Real.sq_sqrt (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)]
    at hle

private theorem tendsto_approx_of_maxAbsErrorIcc_le {s : ℝ → ℝ} {approx : ℕ → ℕ → ℝ → ℝ} {C : ℝ}
    (hs_cont : ContinuousOn s (Set.Icc (0 : ℝ) 1))
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1))
    (happ_cont : ∀ k M, ContinuousOn (approx k M) (Set.Icc (0 : ℝ) 1))
    (hmax : ∀ k M, maxAbsErrorIcc s (approx k M) ≤ C * Real.sqrt (∫ u in (0 : ℝ)..1,
      (iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u) ^ 2)) :
    (∀ {M : ℕ} (hM : 1 ≤ M),
        Filter.Tendsto (fun k : ℕ ↦ maxAbsErrorIcc s (approx k M)) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k : ℕ ↦ maxAbsErrorOnGrid (collocationFinset k M)
            (collocationFinset_nonempty hM) s (approx k M)) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k : ℕ ↦ ∫ t in (0 : ℝ)..1, (s t - approx k M t) ^ 2)
          Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦ maxAbsErrorIcc s (approx p.1 p.2))
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦ ∫ t in (0 : ℝ)..1, (s t - approx p.1 p.2 t) ^ 2)
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
  let E : ℕ → ℕ → ℝ := fun k M ↦
    ∫ u in (0 : ℝ)..1, (iteratedDeriv 2 s u - sotwApprox k M (iteratedDeriv 2 s) u) ^ 2
  have hl2 : ∀ k M, (∫ t in (0 : ℝ)..1, (s t - approx k M t) ^ 2) ≤ C ^ 2 * E k M := fun k M ↦ by
    have hle := integral_sub_sq_le_of_maxAbsErrorIcc_le hs_cont (happ_cont k M) (hmax k M)
    rwa [mul_pow,
      Real.sq_sqrt (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)] at hle
  have hprodE := tendsto_integral_sub_sotwApprox_sq_prod hs''_cont
  have hprod_sqrt : Filter.Tendsto (fun p : ℕ × ℕ ↦ C * Real.sqrt (E p.1 p.2))
      (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
    simpa [Real.sqrt_zero] using
      ((Real.continuous_sqrt.continuousAt.tendsto.comp hprodE).const_mul C)
  have hprod_mul : Filter.Tendsto (fun p : ℕ × ℕ ↦ C ^ 2 * E p.1 p.2)
      (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by simpa using hprodE.const_mul (C ^ 2)
  refine ⟨fun {M} hM ↦ ?_,
    squeeze_zero (fun _ ↦ maxAbsErrorIcc_nonneg _ _) (fun p ↦ hmax p.1 p.2) hprod_sqrt,
    squeeze_zero (fun _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
      (fun p ↦ hl2 p.1 p.2) hprod_mul⟩
  have hkE := tendsto_integral_sub_sotwApprox_sq_atTop hM hs''_cont
  have hk_sqrt : Filter.Tendsto (fun k : ℕ ↦ C * Real.sqrt (E k M)) Filter.atTop (nhds 0) := by
    simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.continuousAt.tendsto.comp hkE).const_mul C)
  have hk_mul : Filter.Tendsto (fun k : ℕ ↦ C ^ 2 * E k M) Filter.atTop (nhds 0) := by
    simpa using hkE.const_mul (C ^ 2)
  exact ⟨squeeze_zero (fun _ ↦ maxAbsErrorIcc_nonneg _ _) (fun k ↦ hmax k M) hk_sqrt,
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ maxAbsErrorOnGrid_nonneg _ _ _ _)
      (Filter.Eventually.mono (Filter.eventually_ge_atTop 1) fun k hk ↦
        (maxAbsErrorOnGrid_collocationFinset_le_maxAbsErrorIcc hk hM hs_cont
          (happ_cont k M)).trans (hmax k M)) hk_sqrt,
    squeeze_zero (fun _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
      (fun k ↦ hl2 k M) hk_mul⟩

/-- Uniform (`maxAbsErrorIcc`), collocation-grid (`maxAbsErrorOnGrid`), and `L²[0, 1]` convergence
of `ivpSOTWApprox` as `k → ∞` (for `1 ≤ M`) and jointly as `(k, M) → (∞, ∞)`. -/
theorem tendsto_ivpSOTWApprox {s : ℝ → ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1)) :
    (∀ {M : ℕ} (hM : 1 ≤ M),
        Filter.Tendsto (fun k : ℕ ↦ maxAbsErrorIcc s (ivpSOTWApprox k M s))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k : ℕ ↦ maxAbsErrorOnGrid (collocationFinset k M)
            (collocationFinset_nonempty hM) s (ivpSOTWApprox k M s)) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k : ℕ ↦ ∫ t in (0 : ℝ)..1, (ivpSOTWError k M s t) ^ 2)
          Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦ maxAbsErrorIcc s (ivpSOTWApprox p.1 p.2 s))
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦ ∫ t in (0 : ℝ)..1, (ivpSOTWError p.1 p.2 s t) ^ 2)
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) :=
  tendsto_approx_of_maxAbsErrorIcc_le (C := 1)
    (fun t ht ↦ (hs_diff t ht).1.continuousAt.continuousWithinAt) hs''_cont
    (fun k M ↦ continuousOn_ivpSOTWApprox k M s)
    (fun k M ↦ by simpa only [one_mul] using maxAbsErrorIcc_ivpSOTWApprox_le k M hs_diff hs''_cont)

/-- Uniform (`maxAbsErrorIcc`), collocation-grid (`maxAbsErrorOnGrid`), and `L²[0, 1]` convergence
of `dirichletSOTWApprox` as `k → ∞` (for `1 ≤ M`) and jointly as `(k, M) → (∞, ∞)`. -/
theorem tendsto_dirichletSOTWApprox {s : ℝ → ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1)) :
    (∀ {M : ℕ} (hM : 1 ≤ M),
        Filter.Tendsto (fun k : ℕ ↦ maxAbsErrorIcc s (dirichletSOTWApprox k M s))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k : ℕ ↦ maxAbsErrorOnGrid (collocationFinset k M)
            (collocationFinset_nonempty hM) s (dirichletSOTWApprox k M s)) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k : ℕ ↦ ∫ t in (0 : ℝ)..1, (dirichletSOTWError k M s t) ^ 2)
          Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦ maxAbsErrorIcc s (dirichletSOTWApprox p.1 p.2 s))
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦ ∫ t in (0 : ℝ)..1, (dirichletSOTWError p.1 p.2 s t) ^ 2)
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) :=
  tendsto_approx_of_maxAbsErrorIcc_le (C := 2)
    (fun t ht ↦ (hs_diff t ht).1.continuousAt.continuousWithinAt) hs''_cont
    (fun k M ↦ continuousOn_dirichletSOTWApprox k M s)
    (fun k M ↦ maxAbsErrorIcc_dirichletSOTWApprox_le k M hs_diff hs''_cont)

/-- Uniform (`maxAbsErrorIcc`), collocation-grid (`maxAbsErrorOnGrid`), and `L²[0, 1]` convergence
of `robinSOTWApprox` when `m_bc ≠ 0`, both as `k → ∞` (for `1 ≤ M`) and jointly as
`(k, M) → (∞, ∞)`. -/
theorem tendsto_robinSOTWApprox {m_bc : ℝ} (hm : m_bc ≠ 0) (n_bc : ℝ) {s : ℝ → ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1)) :
    (∀ {M : ℕ} (hM : 1 ≤ M),
        Filter.Tendsto (fun k : ℕ ↦ maxAbsErrorIcc s (robinSOTWApprox k M m_bc n_bc s))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k : ℕ ↦ maxAbsErrorOnGrid (collocationFinset k M)
            (collocationFinset_nonempty hM) s (robinSOTWApprox k M m_bc n_bc s))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k : ℕ ↦ ∫ t in (0 : ℝ)..1, (robinSOTWError k M m_bc n_bc s t) ^ 2)
          Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦ maxAbsErrorIcc s (robinSOTWApprox p.1 p.2 m_bc n_bc s))
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) ∧
      Filter.Tendsto
        (fun p : ℕ × ℕ ↦ ∫ t in (0 : ℝ)..1, (robinSOTWError p.1 p.2 m_bc n_bc s t) ^ 2)
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) :=
  tendsto_approx_of_maxAbsErrorIcc_le (C := 2 + |n_bc / m_bc|)
    (fun t ht ↦ (hs_diff t ht).1.continuousAt.continuousWithinAt) hs''_cont
    (fun k M ↦ continuousOn_robinSOTWApprox k M m_bc n_bc s)
    (fun k M ↦ maxAbsErrorIcc_robinSOTWApprox_le k M hm n_bc hs_diff hs''_cont)

/-- Master convergence and `L²[0, 1]` boundedness theorem for twice-differentiable profiles `s` on
`[0, 1]` with continuous second derivative bounded in magnitude by `β`. -/
theorem sotw_convergence_of_bounded_iteratedDeriv_two {s : ℝ → ℝ} {β : ℝ}
    (hs_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t)
    (hs''_cont : ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1))
    (hs''_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 2 s t| ≤ β) :
    (∀ k ≥ 1, ∀ M : ℕ, (∫ t in (0 : ℝ)..1,
        (iteratedDeriv 2 s t - sotwApprox k M (iteratedDeriv 2 s) t) ^ 2) ≤ β ^ 2) ∧
      (∀ M ≥ 1, Filter.Tendsto (fun k : ℕ ↦
          ∫ t in (0 : ℝ)..1, (iteratedDeriv 2 s t - sotwApprox k M (iteratedDeriv 2 s) t) ^ 2)
        Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦ ∫ t in (0 : ℝ)..1,
          (iteratedDeriv 2 s t - sotwApprox p.1 p.2 (iteratedDeriv 2 s) t) ^ 2)
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) ∧
      ((∀ M ≥ 1,
          Filter.Tendsto (fun k : ℕ ↦ maxAbsErrorIcc s (ivpSOTWApprox k M s))
            Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun k : ℕ ↦ ∫ t in (0 : ℝ)..1, (ivpSOTWError k M s t) ^ 2)
            Filter.atTop (nhds 0)) ∧
        Filter.Tendsto (fun p : ℕ × ℕ ↦ maxAbsErrorIcc s (ivpSOTWApprox p.1 p.2 s))
          (Filter.atTop ×ˢ Filter.atTop) (nhds 0) ∧
        Filter.Tendsto (fun p : ℕ × ℕ ↦ ∫ t in (0 : ℝ)..1, (ivpSOTWError p.1 p.2 s t) ^ 2)
          (Filter.atTop ×ˢ Filter.atTop) (nhds 0)) ∧
      ((∀ M ≥ 1,
          Filter.Tendsto (fun k : ℕ ↦ maxAbsErrorIcc s (dirichletSOTWApprox k M s))
            Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun k : ℕ ↦ ∫ t in (0 : ℝ)..1, (dirichletSOTWError k M s t) ^ 2)
            Filter.atTop (nhds 0)) ∧
        Filter.Tendsto (fun p : ℕ × ℕ ↦ maxAbsErrorIcc s (dirichletSOTWApprox p.1 p.2 s))
          (Filter.atTop ×ˢ Filter.atTop) (nhds 0) ∧
        Filter.Tendsto (fun p : ℕ × ℕ ↦ ∫ t in (0 : ℝ)..1, (dirichletSOTWError p.1 p.2 s t) ^ 2)
          (Filter.atTop ×ˢ Filter.atTop) (nhds 0)) ∧
      ∀ {m_bc : ℝ}, m_bc ≠ 0 → ∀ n_bc : ℝ,
        (∀ M ≥ 1,
          Filter.Tendsto (fun k : ℕ ↦ maxAbsErrorIcc s (robinSOTWApprox k M m_bc n_bc s))
            Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun k : ℕ ↦ ∫ t in (0 : ℝ)..1, (robinSOTWError k M m_bc n_bc s t) ^ 2)
            Filter.atTop (nhds 0)) ∧
        Filter.Tendsto (fun p : ℕ × ℕ ↦ maxAbsErrorIcc s (robinSOTWApprox p.1 p.2 m_bc n_bc s))
          (Filter.atTop ×ˢ Filter.atTop) (nhds 0) ∧
        Filter.Tendsto
          (fun p : ℕ × ℕ ↦ ∫ t in (0 : ℝ)..1, (robinSOTWError p.1 p.2 m_bc n_bc s t) ^ 2)
          (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
  obtain ⟨hbdd, hk_app, hprod_app⟩ := sotwApprox_bounded_and_tendsto hs''_cont hs''_bdd
  obtain ⟨hk_ivp, hprod_ivp_inf, hprod_ivp_l2⟩ := tendsto_ivpSOTWApprox hs_diff hs''_cont
  obtain ⟨hk_dir, hprod_dir_inf, hprod_dir_l2⟩ := tendsto_dirichletSOTWApprox hs_diff hs''_cont
  refine ⟨fun k hk M ↦ (hbdd k hk M).2, hk_app, hprod_app,
    ⟨fun _ hM ↦ ⟨(hk_ivp hM).1, (hk_ivp hM).2.2⟩, hprod_ivp_inf, hprod_ivp_l2⟩,
    ⟨fun _ hM ↦ ⟨(hk_dir hM).1, (hk_dir hM).2.2⟩, hprod_dir_inf, hprod_dir_l2⟩, fun hm n_bc ↦ ?_⟩
  obtain ⟨hk_rob, hprod_rob_inf, hprod_rob_l2⟩ := tendsto_robinSOTWApprox hm n_bc hs_diff hs''_cont
  exact ⟨fun _ hM ↦ ⟨(hk_rob hM).1, (hk_rob hM).2.2⟩, hprod_rob_inf, hprod_rob_l2⟩

/-! ### Concrete Counterexamples to Intermediate Proof Identities -/

/-- At polynomial order `m = 2`, `T_2(1) = 1` whereas `T_3'(1) / (2 + 1) = 2`, and their `[0, 1]`
integrals equal `1 / 3` and `2 / 3` respectively, refuting `T_m(y) = T_{m+1}'(y) / (m + 1)`. -/
theorem tribonacciPoly_two_ne_derivative_three_div :
    (tribonacciPoly 2).eval 1 = 1 ∧
      ((Polynomial.derivative (tribonacciPoly 3)).eval 1) / (2 + 1 : ℝ) = 2 ∧
      (tribonacciPoly 2).eval 1 ≠
        ((Polynomial.derivative (tribonacciPoly 3)).eval 1) / (2 + 1 : ℝ) ∧
      (∫ y in (0 : ℝ)..1, (tribonacciPoly 2).eval y) = 1 / 3 ∧
      (∫ y in (0 : ℝ)..1,
        ((Polynomial.derivative (tribonacciPoly 3)).eval y) / (2 + 1 : ℝ)) = 2 / 3 := by
  have heval2 : (tribonacciPoly 2).eval 1 = 1 := by rw [tribonacciPoly_eval_two_idx]; norm_num
  have hderiv3 : ∀ y : ℝ,
      (Polynomial.derivative (tribonacciPoly 3)).eval y = 4 * y ^ 3 + 2 * y := fun y ↦ by
    rw [tribonacciPoly_three]
    simp only [map_add, Polynomial.derivative_X_pow, Polynomial.derivative_one, add_zero,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  have heval3 : ((Polynomial.derivative (tribonacciPoly 3)).eval 1) / (2 + 1 : ℝ) = 2 := by
    rw [hderiv3 1]; norm_num
  have hint2 : (∫ y in (0 : ℝ)..1, (tribonacciPoly 2).eval y) = 1 / 3 := by
    simp_rw [tribonacciPoly_eval_two_idx]; rw [integral_pow]; norm_num
  have hint3 : (∫ y in (0 : ℝ)..1,
      ((Polynomial.derivative (tribonacciPoly 3)).eval y) / (2 + 1 : ℝ)) = 2 / 3 := by
    have hd : ∀ y : ℝ, HasDerivAt (fun x : ℝ ↦ (tribonacciPoly 3).eval x / 3)
        (((Polynomial.derivative (tribonacciPoly 3)).eval y) / (2 + 1 : ℝ)) y := fun y ↦ by
      convert ((tribonacciPoly 3).hasDerivAt y).div_const (3 : ℝ) using 1; norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
      (((Polynomial.derivative (tribonacciPoly 3)).continuous.div_const _).intervalIntegrable 0 1),
      tribonacciPoly_three]
    norm_num
  exact ⟨heval2, heval3, by linarith, hint2, hint3⟩

private theorem tribonacciPoly_eval_zero_le_one (l : ℕ) : (tribonacciPoly l).eval 0 ≤ 1 := by
  induction l using Nat.strongRecOn with | ind l ih => match l with
    | 0 | 1 | 2 => simp
    | k + 3 => rw [tribonacciPoly_eval_add_three]; simpa using ih k (by omega)

private theorem le_tribonacciSeq_add_two (k : ℕ) : k + 1 ≤ tribonacciSeq (k + 2) := by
  induction k with
  | zero => decide
  | succ j _ =>
    change j + 2 ≤ tribonacciSeq (j + 3)
    have hlt := tribonacciSeq_lt_of_lt (m := j + 2) (n := j + 3) (by omega) (by omega); omega

/-- No `m`-independent real constant `θ` bounds `∫ y in 0..1, T_{m+1}'(y) dy` uniformly for all
`m : ℕ`. -/
theorem not_exists_bound_integral_derivative_tribonacciPoly :
    ¬ ∃ θ : ℝ, ∀ m : ℕ,
      (∫ y in (0 : ℝ)..1, (Polynomial.derivative (tribonacciPoly (m + 1))).eval y) ≤ θ := by
  rintro ⟨θ, hθ⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max (θ + 1) 1)
  have hN1 : 1 ≤ N := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hN).le
  have hftc : (∫ y in (0 : ℝ)..1, (Polynomial.derivative (tribonacciPoly (N + 1))).eval y) =
      (tribonacciPoly (N + 1)).eval 1 - (tribonacciPoly (N + 1)).eval 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ (tribonacciPoly (N + 1)).hasDerivAt y)
      ((Polynomial.derivative (tribonacciPoly (N + 1))).continuous.intervalIntegrable 0 1)
  have heval1 : (N : ℝ) ≤ (tribonacciPoly (N + 1)).eval 1 := by
    rw [tribonacciPoly_eval_one_of_ge_two (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    have hseq_real : ((k + 1 : ℕ) : ℝ) ≤ (tribonacciSeq (k + 2) : ℝ) := by
      exact_mod_cast le_tribonacciSeq_add_two k
    linarith [show (0 : ℝ) ≤ (tribonacciSeq (k + 1 + 1 - 2) : ℝ) from Nat.cast_nonneg _]
  linarith [tribonacciPoly_eval_zero_le_one (N + 1), lt_of_le_of_lt (le_max_left _ _) hN, hθ N]

private theorem sotwWavelet_one_one_zero_of_mem_Ico {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    sotwWavelet 1 1 0 t = 1 := by
  have hmem : t ∈ Set.Ico (((↑(1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ (1 - 1))
      ((↑(1 : ℕ) : ℝ) / (2 : ℝ) ^ (1 - 1)) := by norm_num; exact ht
  rw [sotwWavelet_of_mem_Ico hmem, normTribonacciPoly_zero]; norm_num

/-- For the smooth cubic profile `s(t) = t ^ 3 / 6` (with `s''(t) = t` bounded by `1` on `[0, 1]`),
at `k = 1, M = 1` the truncation error at `t = 1 / 2` equals `-1 / 24 ≠ 0`, whereas every term
`sotwInt2 1 n m` with `n ≥ 2 ^ 1` vanishes identically on `[0, 1]`. -/
theorem ivpSOTWError_cubic_ne_zero_and_tail_zero :
    ContDiff ℝ 2 (fun t : ℝ ↦ t ^ 3 / 6) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 2 (fun x : ℝ ↦ x ^ 3 / 6) t| ≤ 1) ∧
      ivpSOTWError 1 1 (fun t : ℝ ↦ t ^ 3 / 6) (1 / 2) = -1 / 24 ∧
      ivpSOTWError 1 1 (fun t : ℝ ↦ t ^ 3 / 6) (1 / 2) ≠ 0 ∧
      ∀ n : ℕ, 2 ^ 1 ≤ n → ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, sotwInt2 1 n m t = 0 := by
  let s : ℝ → ℝ := fun t ↦ t ^ 3 / 6
  have hd1 : deriv s = fun t : ℝ ↦ t ^ 2 / 2 :=
    funext fun t ↦ (((hasDerivAt_pow 3 t).div_const (6 : ℝ)).congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 s = id := funext fun t ↦ by
    rw [iteratedDeriv_two_eq_deriv_deriv, hd1]
    exact (((hasDerivAt_pow 2 t).div_const (2 : ℝ)).congr_deriv (by change _ = t; ring)).deriv
  have hi0 : (0 : Fin (2 ^ (1 - 1) * 1)) = finProdFinEquiv (0, 0) := by ext; simp
  have huniv1 : (Finset.univ : Finset (Fin (2 ^ (1 - 1) * 1))) = {0} := by ext i; simp [Fin.ext_iff]
  have hbasis0 : ∀ t : ℝ, sotwBasisVec 1 1 0 t = sotwWavelet 1 1 0 t := fun t ↦ by
    rw [hi0, sotwBasisVec_finProdFinEquiv]; simp
  have hgram00 : sotwGramMatrix 1 1 0 0 = 1 := by
    rw [sotwGramMatrix_apply]; simp_rw [hbasis0, ← sq]
    exact integral_sotwWavelet_sq le_rfl le_rfl le_rfl 0
  have hinner0 : sotwInnerVec 1 1 id 0 = 1 / 2 := by
    rw [sotwInnerVec_apply]; simp_rw [hbasis0]
    have hae : ∀ᵐ t ∂MeasureTheory.volume,
        t ∈ Set.uIoc (0 : ℝ) 1 → id t * sotwWavelet 1 1 0 t = t := by
      filter_upwards [ae_ne_point_local 1] with t ht1 ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [sotwWavelet_one_one_zero_of_mem_Ico ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩, id, mul_one]
    rw [intervalIntegral.integral_congr_ae hae, integral_id]; norm_num
  have hcoeff0 : sotwCoeffVec 1 1 id 0 = 1 / 2 := by
    simpa only [Matrix.mulVec, dotProduct, huniv1, Finset.sum_singleton, hgram00, one_mul, hinner0]
      using congrFun (sotwGramMatrix_mulVec_sotwCoeffVec (k := 1) (M := 1) le_rfl id) 0
  have hint1_eq : ∀ τ ∈ Set.Icc (0 : ℝ) (1 / 2), sotwInt1 1 1 0 τ = τ := fun τ hτ ↦ by
    rw [sotwInt1_def]
    have hae : ∀ᵐ u ∂MeasureTheory.volume, u ∈ Set.uIoc 0 τ → sotwWavelet 1 1 0 u = 1 :=
      Filter.Eventually.of_forall fun u hu ↦ by
        rw [Set.uIoc_of_le hτ.1] at hu
        exact sotwWavelet_one_one_zero_of_mem_Ico ⟨hu.1.le, by linarith [hu.2, hτ.2]⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]; ring
  have hint2_half : sotwBasisInt2 1 1 0 (1 / 2) = 1 / 8 := by
    rw [hi0, sotwBasisInt2_finProdFinEquiv, Fin.val_zero, zero_add, sotwInt2_def,
      intervalIntegral.integral_congr fun τ hτ ↦
        hint1_eq τ (by rwa [Set.uIcc_of_le (by norm_num)] at hτ), integral_id]; norm_num
  have herr_val : ivpSOTWError 1 1 s (1 / 2) = -1 / 24 := by
    rw [ivpSOTWError_apply, ivpSOTWApprox_apply, huniv1, Finset.sum_singleton, hd2, hcoeff0,
      hint2_half, hd1]; dsimp [s]; norm_num
  exact ⟨(contDiff_id.pow 3).div_const 6,
    fun t ht ↦ by rw [hd2, id, abs_of_nonneg ht.1]; exact ht.2, herr_val,
    by rw [herr_val]; norm_num, fun _ hn _ _ ht ↦ sotwInt2_eq_zero_of_two_pow_le le_rfl ht.2 hn⟩

/-- For `s(t) = t ^ 2 / 2` (`s''(t) = 1`) at resolution `k = 1` and polynomial truncation `M = 2`,
the normal-equation SOTW coefficient `sotwCoeff 1 2 (fun _ ↦ 1) 0 1` equals `0`, whereas the raw
`L²[0, 1]` inner product `∫ t in 0..1, 1 * sotwWavelet 1 1 1 t` equals `√3 / 2 ≠ 0`. -/
theorem sotwCoeff_const_one_ne_inner :
    iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2 / 2) = (fun _ ↦ (1 : ℝ)) ∧
      sotwCoeff 1 2 (fun _ ↦ 1) ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 ∧
      (∫ t in (0 : ℝ)..1, (1 : ℝ) * sotwWavelet 1 1 1 t) = Real.sqrt 3 / 2 ∧
      sotwCoeff 1 2 (fun _ ↦ 1) ⟨0, by decide⟩ ⟨1, by decide⟩ ≠
        ∫ t in (0 : ℝ)..1, (1 : ℝ) * sotwWavelet 1 1 1 t := by
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2 / 2) = fun _ ↦ (1 : ℝ) := by
    have hd1 : deriv (fun t : ℝ ↦ t ^ 2 / 2) = fun t ↦ t :=
      funext fun t ↦ (((hasDerivAt_pow 2 t).div_const (2 : ℝ)).congr_deriv (by ring)).deriv
    ext t; rw [iteratedDeriv_two_eq_deriv_deriv, hd1]; exact (hasDerivAt_id t).deriv
  let c : Fin (2 ^ (1 - 1) * 2) → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
  let n0 : Fin (2 ^ (1 - 1)) := ⟨0, by decide⟩
  have hsum_ae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      ((1 : ℝ) - ∑ i : Fin (2 ^ (1 - 1) * 2), c i * sotwBasisVec 1 2 i t) ^ 2 = 0 := by
    filter_upwards [ae_ne_point_local 1] with t ht1 ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [← finProdFinEquiv.sum_comp (fun i ↦ c i * sotwBasisVec 1 2 i t), Fintype.sum_prod_type]
    have huniv0 : (Finset.univ : Finset (Fin (2 ^ (1 - 1)))) = {n0} := by
      ext j; simp [n0, Fin.ext_iff]
    rw [huniv0, Finset.sum_singleton, Fin.sum_univ_two]
    have hf0 : (finProdFinEquiv (n0, (0 : Fin 2))).1 = 0 := rfl
    have hf1 : (finProdFinEquiv (n0, (1 : Fin 2))).1 = 1 := rfl
    simp only [c, hf0, hf1, one_ne_zero, ↓reduceIte, sotwBasisVec_finProdFinEquiv, one_mul,
      zero_mul, add_zero, n0, Fin.val_zero, zero_add]
    rw [sotwWavelet_one_one_zero_of_mem_Ico ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩]; norm_num
  have hint_c0 : (∫ t in (0 : ℝ)..1,
      ((1 : ℝ) - ∑ i : Fin (2 ^ (1 - 1) * 2), c i * sotwBasisVec 1 2 i t) ^ 2) = 0 := by
    rw [intervalIntegral.integral_congr_ae hsum_ae, intervalIntegral.integral_zero]
  have hlp1 := memLp_of_continuousOn_Icc (g := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
  have happ0 : (∫ t in (0 : ℝ)..1, ((1 : ℝ) - sotwApprox 1 2 (fun _ ↦ 1) t) ^ 2) = 0 :=
    le_antisymm
      ((integral_sub_sotwApprox_sq_le (k := 1) (M := 2) le_rfl hlp1 c).trans_eq hint_c0)
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
  have hc_eq : c = sotwCoeffVec 1 2 (fun _ ↦ 1) :=
    (integral_sub_sum_sotwBasisVec_sq_eq_iff (k := 1) (M := 2) le_rfl hlp1 c).mp
      (hint_c0.trans happ0.symm)
  have hcoeff : sotwCoeff 1 2 (fun _ ↦ 1) ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by
    rw [sotwCoeff_def, ← hc_eq]; rfl
  have hinner : (∫ t in (0 : ℝ)..1, (1 : ℝ) * sotwWavelet 1 1 1 t) = Real.sqrt 3 / 2 := by
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        (1 : ℝ) * sotwWavelet 1 1 1 t = sotwWavelet 1 1 0 t * sotwWavelet 1 1 1 t := by
      filter_upwards [ae_ne_point_local 1] with t ht1 ht; rw [Set.uIoc_of_le zero_le_one] at ht
      rw [sotwWavelet_one_one_zero_of_mem_Ico ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩]
    rw [intervalIntegral.integral_congr_ae hae]
    exact integral_sotwWavelet_zero_mul_one le_rfl le_rfl le_rfl
  refine ⟨hd2, hcoeff, hinner, ?_⟩
  rw [hcoeff, hinner]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-! ### End-to-End Convergence on Nonlinear Singular and Boundary-Layer Benchmarks -/

private theorem contDiff_two_imp_diff_and_cont {s : ℝ → ℝ} (hs : ContDiff ℝ 2 s) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ s t ∧ DifferentiableAt ℝ (deriv s) t) ∧
      ContinuousOn (iteratedDeriv 2 s) (Set.Icc (0 : ℝ) 1) := by
  have hd0 : Differentiable ℝ s := hs.differentiable (by simp)
  have hd1 : Differentiable ℝ (deriv s) := by
    simpa only [iteratedDeriv_one] using hs.differentiable_iteratedDeriv' 1
  exact ⟨fun t _ ↦ ⟨hd0 t, hd1 t⟩, (hs.continuous_iteratedDeriv 2 le_rfl).continuousOn⟩

/-- End-to-end SOTW convergence theorem for the index-5 Lane–Emden stellar-structure singular BVP
profile `laneEmdenFiveSol`. -/
theorem sotw_convergence_laneEmdenFiveSol :
    IsRobinSingularBVPSol 2 laneEmdenFiveNonlinearity 0 (Real.sqrt (3 / 4)) 1 0 laneEmdenFiveSol ∧
      (∀ k ≥ 1, ∀ M : ℕ, (∫ t in (0 : ℝ)..1, (iteratedDeriv 2 laneEmdenFiveSol t -
          sotwApprox k M (iteratedDeriv 2 laneEmdenFiveSol) t) ^ 2) ≤ 1) ∧
      (∀ M ≥ 1,
        Filter.Tendsto
          (fun k : ℕ ↦ maxAbsErrorIcc laneEmdenFiveSol (robinSOTWApprox k M 1 0 laneEmdenFiveSol))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto
          (fun k : ℕ ↦ ∫ t in (0 : ℝ)..1, (robinSOTWError k M 1 0 laneEmdenFiveSol t) ^ 2)
          Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦
          maxAbsErrorIcc laneEmdenFiveSol (robinSOTWApprox p.1 p.2 1 0 laneEmdenFiveSol))
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) ∧
      Filter.Tendsto
        (fun p : ℕ × ℕ ↦ ∫ t in (0 : ℝ)..1, (robinSOTWError p.1 p.2 1 0 laneEmdenFiveSol t) ^ 2)
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
  obtain ⟨hdiff, hcont⟩ := contDiff_two_imp_diff_and_cont contDiff_laneEmdenFiveSol
  obtain ⟨hbdd, _, _, _, _, hrob⟩ := sotw_convergence_of_bounded_iteratedDeriv_two hdiff hcont
    (fun _ ht ↦ abs_iteratedDeriv_two_laneEmdenFiveSol_le ht)
  obtain ⟨hk_rob, hprod_inf, hprod_l2⟩ := hrob one_ne_zero 0
  exact ⟨isRobinSingularBVPSol_laneEmdenFiveSol,
    fun k hk M ↦ (hbdd k hk M).trans_eq (by norm_num), hk_rob, hprod_inf, hprod_l2⟩

/-- End-to-end SOTW convergence theorem for Chambre's cylindrical thermal-explosion singular BVP
profile `cylindricalExplosionSol`. -/
theorem sotw_convergence_cylindricalExplosionSol :
    IsRobinSingularBVPSol 1 (fun _ u ↦ Real.exp u) 0 0 1 0 cylindricalExplosionSol ∧
      (∀ k ≥ 1, ∀ M : ℕ, (∫ t in (0 : ℝ)..1, (iteratedDeriv 2 cylindricalExplosionSol t -
          sotwApprox k M (iteratedDeriv 2 cylindricalExplosionSol) t) ^ 2) ≤ 1) ∧
      (∀ M ≥ 1,
        Filter.Tendsto (fun k : ℕ ↦ maxAbsErrorIcc cylindricalExplosionSol
            (robinSOTWApprox k M 1 0 cylindricalExplosionSol)) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k : ℕ ↦
            ∫ t in (0 : ℝ)..1, (robinSOTWError k M 1 0 cylindricalExplosionSol t) ^ 2)
          Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦ maxAbsErrorIcc cylindricalExplosionSol
          (robinSOTWApprox p.1 p.2 1 0 cylindricalExplosionSol))
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦
          ∫ t in (0 : ℝ)..1, (robinSOTWError p.1 p.2 1 0 cylindricalExplosionSol t) ^ 2)
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
  obtain ⟨hdiff, hcont⟩ := contDiff_two_imp_diff_and_cont contDiff_cylindricalExplosionSol
  obtain ⟨hbdd, _, _, _, _, hrob⟩ := sotw_convergence_of_bounded_iteratedDeriv_two hdiff hcont
    (fun _ ht ↦ abs_iteratedDeriv_two_cylindricalExplosionSol_le_one ht)
  obtain ⟨hk_rob, hprod_inf, hprod_l2⟩ := hrob one_ne_zero 0
  exact ⟨isRobinSingularBVPSol_cylindricalExplosionSol,
    fun k hk M ↦ (hbdd k hk M).trans_eq (by norm_num), hk_rob, hprod_inf, hprod_l2⟩

/-- End-to-end SOTW convergence theorem for the linear singular-perturbation boundary-layer profile
`singularPerturbSol ε` (`ε > 0`). -/
theorem sotw_convergence_singularPerturbSol {ε : ℝ} (hε : 0 < ε) :
    IsSingularPerturbBVPSol ε (singularPerturbSol ε) ∧
      (∀ k ≥ 1, ∀ M : ℕ, (∫ t in (0 : ℝ)..1, (iteratedDeriv 2 (singularPerturbSol ε) t -
          sotwApprox k M (iteratedDeriv 2 (singularPerturbSol ε)) t) ^ 2) ≤ (1 / ε) ^ 2) ∧
      (∀ M ≥ 1,
        Filter.Tendsto (fun k : ℕ ↦ maxAbsErrorIcc (singularPerturbSol ε)
            (dirichletSOTWApprox k M (singularPerturbSol ε))) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k : ℕ ↦
            ∫ t in (0 : ℝ)..1, (dirichletSOTWError k M (singularPerturbSol ε) t) ^ 2)
          Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦ maxAbsErrorIcc (singularPerturbSol ε)
          (dirichletSOTWApprox p.1 p.2 (singularPerturbSol ε)))
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦
          ∫ t in (0 : ℝ)..1, (dirichletSOTWError p.1 p.2 (singularPerturbSol ε) t) ^ 2)
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
  obtain ⟨hdiff, hcont⟩ := contDiff_two_imp_diff_and_cont
    ((contDiff_singularPerturbSol ε).of_le le_top)
  have hbdd_s2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 2 (singularPerturbSol ε) t| ≤ 1 / ε := by
    intro t ht
    rw [iteratedDeriv_two_singularPerturbSol hε, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_pos hε]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) (Real.sqrt_nonneg ε))) hε.le
  obtain ⟨hbdd, _, _, _, ⟨hk_dir, hprod_inf, hprod_l2⟩, _⟩ :=
    sotw_convergence_of_bounded_iteratedDeriv_two hdiff hcont hbdd_s2
  exact ⟨isSingularPerturbBVPSol_singularPerturbSol hε, hbdd, hk_dir, hprod_inf, hprod_l2⟩

end Papers.arxiv_2506_14814
