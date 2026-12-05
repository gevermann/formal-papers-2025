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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2506_14814.Preliminaries
public import Papers.arxiv_2506_14814.TribonacciWavelet
public import Papers.arxiv_2506_14814.Quasilinearization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Semi-Orthogonal Tribonacci Wavelet Collocation Method and Error Metrics

This module formalizes in Lean with standard axioms the semi-orthogonal Tribonacci wavelet
quasilinearization collocation method (SOTWQCM) for nonlinear singular boundary value problems
`s''(t) + (α / t) s'(t) + g(t, s(t)) = 0` on `(0, 1]` with Dirichlet or mixed Neumann–Robin
boundary conditions, together with the discrete and continuous error metrics.

We prove global nonnegativity of `sotwWavelet` and `sotwBasisVec`, construct the first- and
second-order antiderivative operators `sotwInt1`, `sotwInt2`, `sotwBasisInt1`, and `sotwBasisInt2`,
and prove global continuity, `deriv (sotwInt2 k n m) = sotwInt1 k n m`, nonnegativity on `[0, ∞)`,
vanishing on `(-∞, 1]` when `2 ^ (k - 1) < n`, Cauchy's repeated-integration identity, and
smoothness away from dyadic breakpoints. We then formalize the midpoint collocation nodes
`collocationPt`/`collocationNode` in `(0, 1)` with dyadic breakpoint avoidance, construct the
boundary-adapted trial candidates `dirichletSOTWCandidate` and `robinSOTWCandidate` with their
explicit linear collocation systems, formalize `maxAbsErrorOnGrid` (`δ_M^{max}`), `maxAbsErrorIcc`,
and `maxResErrorOnGrid` (`e^{max}`), and prove boundary preservation, quadratic collocation residual
bounds, and exact benchmark recovery on `s(t) = 1 - t^2`.

## Main declarations

* `Papers.arxiv_2506_14814.sotwWavelet_nonneg`, `sotwInt1`, `sotwInt2`, `sotwBasisInt1`,
  `sotwBasisInt2`, `sotwInt2_eq_cauchy_integral`, `iteratedDeriv_two_sotwInt2_of_ne`: SOTW
  integral operators, Cauchy identity, and smoothness away from dyadic breakpoints.
* `Papers.arxiv_2506_14814.collocationPt`, `collocationNode`, `collocationFinset`,
  `collocationNode_ne_dyadic`: midpoint collocation nodes in `(0, 1)` and breakpoint avoidance.
* `Papers.arxiv_2506_14814.dirichletSOTWCandidate`, `dirichletCollocationMatrix`,
  `dirichletCollocationRHS`, `dirichletCollocationResidual_eq_zero_iff`, `robinSOTWCandidate`,
  `robinCollocationMatrix`, `robinCollocationRHS`, `robinCollocationResidual_eq_zero_iff`:
  boundary-adapted trial candidates and equivalent linear collocation systems.
* `Papers.arxiv_2506_14814.absError`, `maxAbsErrorOnGrid`, `maxAbsErrorIcc`, `resError`,
  `maxResErrorOnGrid`: pointwise, grid, and continuous error metrics.
* `Papers.arxiv_2506_14814.IsDirichletSOTWQCMStep`, `IsDirichletSOTWQCMSeq`,
  `IsRobinSOTWQCMStep`, `IsRobinSOTWQCMSeq`, `maxResErrorOnGrid_le_of_dirichletSOTWQCMSeq`,
  `maxResErrorOnGrid_le_of_robinSOTWQCMSeq`, `exact_recovery_dirichlet_one_sub_sq`,
  `exact_recovery_robin_one_sub_sq`: SOTWQCM algorithm, quadratic residual bounds, and exact
  recovery.

## Source correspondence

* Ankita Yadav and Amit K. Verma, *Semi-orthogonal Tribonacci Wavelets and Numerical Solutions of
  Nonlinear Singular BVPs Arising in a Chemical Reaction*, `arXiv:2506.14814v1`
  (`NonOWCM_AY_2025.tex`):
  - Subsection 4.2: equations `\label{P3_eqn10}`–`\label{P3_equn2}`,
    collocation points `\label{collocation}`, and linear system `\label{linear_system}`.
  - Section 5: error metrics `\label{definition}` and iterative SOTWQCM
    algorithm in Subsection 5.1 (`\label{Algorithm}`, Steps 1–7).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_14814

open scoped Matrix Topology

private theorem iteratedDeriv_two_eq_deriv_deriv (s : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv 2 s t = deriv (deriv s) t := by
  change iteratedDeriv (1 + 1) s t = deriv (deriv s) t; rw [iteratedDeriv_succ, iteratedDeriv_one]

/-! ### SOTW Integral Operators and Smoothness Away from Breakpoints -/

/-- Every Tribonacci wavelet `sotwWavelet k n m` is nonnegative everywhere on `ℝ`. -/
theorem sotwWavelet_nonneg (k n m : ℕ) (t : ℝ) : 0 ≤ sotwWavelet k n m t := by
  by_cases ht : t ∈ Set.Ico (((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1)) ((n : ℝ) / (2 : ℝ) ^ (k - 1))
  · have hpow : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
    have hle := (div_le_iff₀ hpow).mp ht.1
    have harg : 0 ≤ (2 : ℝ) ^ (k - 1) * t - (n : ℝ) + 1 := by linarith
    rw [sotwWavelet_of_mem_Ico ht, normTribonacciPoly_def]
    have hpoly : 0 ≤ (tribonacciPoly m).eval ((2 : ℝ) ^ (k - 1) * t - (n : ℝ) + 1) :=
      tribonacciPoly_eval_nonneg m harg
    positivity
  · rw [sotwWavelet_of_notMem_Ico ht]

/-- Every flattened SOTW basis function `sotwBasisVec k M i` is nonnegative everywhere on `ℝ`. -/
theorem sotwBasisVec_nonneg (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) (t : ℝ) :
    0 ≤ sotwBasisVec k M i t := by
  rw [sotwBasisVec_def]
  exact sotwWavelet_nonneg k _ _ t

/-- First antiderivative operator `∫ τ in 0..t, W_{n, m}(τ)`. -/
@[expose] noncomputable def sotwInt1 (k n m : ℕ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, sotwWavelet k n m τ

/-- Unfolding equation for `sotwInt1`. -/
theorem sotwInt1_def (k n m : ℕ) (t : ℝ) :
    sotwInt1 k n m t = ∫ τ in (0 : ℝ)..t, sotwWavelet k n m τ := rfl

/-- Evaluation of `sotwInt1` at `t = 0`. -/
@[simp]
theorem sotwInt1_zero (k n m : ℕ) : sotwInt1 k n m 0 = 0 := by
  rw [sotwInt1_def, intervalIntegral.integral_same]

/-- Second antiderivative operator `P² W_{n, m}(t) = ∫ τ in 0..t, sotwInt1 k n m τ`. -/
@[expose] noncomputable def sotwInt2 (k n m : ℕ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, sotwInt1 k n m τ

/-- Unfolding equation for `sotwInt2`. -/
theorem sotwInt2_def (k n m : ℕ) (t : ℝ) :
    sotwInt2 k n m t = ∫ τ in (0 : ℝ)..t, sotwInt1 k n m τ := rfl

/-- Evaluation of `sotwInt2` at `t = 0`. -/
@[simp]
theorem sotwInt2_zero (k n m : ℕ) : sotwInt2 k n m 0 = 0 := by
  rw [sotwInt2_def, intervalIntegral.integral_same]

/-- First antiderivative operator `∫ τ in 0..t, W_i(τ)` of `sotwBasisVec k M i`. -/
@[expose] noncomputable def sotwBasisInt1 (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, sotwBasisVec k M i τ

/-- Unfolding equation for `sotwBasisInt1`. -/
theorem sotwBasisInt1_def (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) (t : ℝ) :
    sotwBasisInt1 k M i t = ∫ τ in (0 : ℝ)..t, sotwBasisVec k M i τ := rfl

/-- Evaluation of `sotwBasisInt1` at `t = 0`. -/
@[simp]
theorem sotwBasisInt1_zero (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) :
    sotwBasisInt1 k M i 0 = 0 := by
  rw [sotwBasisInt1_def, intervalIntegral.integral_same]

/-- Identification of `sotwBasisInt1 k M i` with `sotwInt1`. -/
theorem sotwBasisInt1_eq_sotwInt1 (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) (t : ℝ) :
    sotwBasisInt1 k M i t =
      sotwInt1 k ((finProdFinEquiv.symm i).1.1 + 1) (finProdFinEquiv.symm i).2.1 t := by
  rw [sotwBasisInt1_def, sotwInt1_def]
  simp_rw [sotwBasisVec_def]

/-- Evaluating `sotwBasisInt1 k M` at `finProdFinEquiv (n, m)` recovers
`sotwInt1 k (n.1 + 1) m.1`. -/
@[simp, grind =]
theorem sotwBasisInt1_finProdFinEquiv (k M : ℕ) (n : Fin (2 ^ (k - 1))) (m : Fin M) (t : ℝ) :
    sotwBasisInt1 k M (finProdFinEquiv (n, m)) t = sotwInt1 k (n.1 + 1) m.1 t := by
  rw [sotwBasisInt1_eq_sotwInt1, Equiv.symm_apply_apply]

/-- Second antiderivative operator `∫ τ in 0..t, sotwBasisInt1 k M i τ`. -/
@[expose] noncomputable def sotwBasisInt2 (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, sotwBasisInt1 k M i τ

/-- Unfolding equation for `sotwBasisInt2`. -/
theorem sotwBasisInt2_def (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) (t : ℝ) :
    sotwBasisInt2 k M i t = ∫ τ in (0 : ℝ)..t, sotwBasisInt1 k M i τ := rfl

/-- Evaluation of `sotwBasisInt2` at `t = 0`. -/
@[simp]
theorem sotwBasisInt2_zero (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) :
    sotwBasisInt2 k M i 0 = 0 := by
  rw [sotwBasisInt2_def, intervalIntegral.integral_same]

/-- Identification of `sotwBasisInt2 k M i` with `sotwInt2`. -/
theorem sotwBasisInt2_eq_sotwInt2 (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) (t : ℝ) :
    sotwBasisInt2 k M i t =
      sotwInt2 k ((finProdFinEquiv.symm i).1.1 + 1) (finProdFinEquiv.symm i).2.1 t := by
  rw [sotwBasisInt2_def, sotwInt2_def]
  simp_rw [sotwBasisInt1_eq_sotwInt1]

/-- Evaluating `sotwBasisInt2 k M` at `finProdFinEquiv (n, m)` recovers
`sotwInt2 k (n.1 + 1) m.1`. -/
@[simp, grind =]
theorem sotwBasisInt2_finProdFinEquiv (k M : ℕ) (n : Fin (2 ^ (k - 1))) (m : Fin M) (t : ℝ) :
    sotwBasisInt2 k M (finProdFinEquiv (n, m)) t = sotwInt2 k (n.1 + 1) m.1 t := by
  rw [sotwBasisInt2_eq_sotwInt2, Equiv.symm_apply_apply]

/-- Global continuity of `sotwInt1 k n m` on `ℝ`. -/
theorem continuous_sotwInt1 (k n m : ℕ) : Continuous (sotwInt1 k n m) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_sotwWavelet k n m) 0

/-- Global continuity of `sotwBasisInt1 k M i` on `ℝ`. -/
theorem continuous_sotwBasisInt1 (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) :
    Continuous (sotwBasisInt1 k M i) :=
  (continuous_sotwInt1 k _ _).congr fun t ↦ (sotwBasisInt1_eq_sotwInt1 k M i t).symm

/-- Global continuity of `sotwInt2 k n m` on `ℝ`. -/
theorem continuous_sotwInt2 (k n m : ℕ) : Continuous (sotwInt2 k n m) :=
  intervalIntegral.continuous_primitive
    (fun a b ↦ (continuous_sotwInt1 k n m).intervalIntegrable a b) 0

/-- Global continuity of `sotwBasisInt2 k M i` on `ℝ`. -/
theorem continuous_sotwBasisInt2 (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) :
    Continuous (sotwBasisInt2 k M i) :=
  (continuous_sotwInt2 k _ _).congr fun t ↦ (sotwBasisInt2_eq_sotwInt2 k M i t).symm

/-- Global differentiability of `sotwInt2 k n m` with derivative `sotwInt1 k n m t`. -/
theorem hasDerivAt_sotwInt2 (k n m : ℕ) (t : ℝ) :
    HasDerivAt (sotwInt2 k n m) (sotwInt1 k n m t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_sotwInt1 k n m).intervalIntegrable 0 t)
    (continuous_sotwInt1 k n m).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_sotwInt1 k n m).continuousAt

/-- Global differentiability of `sotwBasisInt2 k M i` with derivative `sotwBasisInt1 k M i t`. -/
theorem hasDerivAt_sotwBasisInt2 (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) (t : ℝ) :
    HasDerivAt (sotwBasisInt2 k M i) (sotwBasisInt1 k M i t) t := by
  have heq : sotwBasisInt2 k M i = _ := funext (sotwBasisInt2_eq_sotwInt2 k M i)
  rw [heq, sotwBasisInt1_eq_sotwInt1]
  exact hasDerivAt_sotwInt2 k _ _ t

/-- Function-level derivative identity `deriv (sotwInt2 k n m) = sotwInt1 k n m`. -/
theorem deriv_sotwInt2_eq (k n m : ℕ) : deriv (sotwInt2 k n m) = sotwInt1 k n m :=
  funext fun t ↦ (hasDerivAt_sotwInt2 k n m t).deriv

/-- Function-level derivative identity `deriv (sotwBasisInt2 k M i) = sotwBasisInt1 k M i`. -/
theorem deriv_sotwBasisInt2_eq (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) :
    deriv (sotwBasisInt2 k M i) = sotwBasisInt1 k M i :=
  funext fun t ↦ (hasDerivAt_sotwBasisInt2 k M i t).deriv

/-- Nonnegativity of `sotwInt1 k n m t` for `0 ≤ t`. -/
theorem sotwInt1_nonneg {k n m : ℕ} {t : ℝ} (ht : 0 ≤ t) : 0 ≤ sotwInt1 k n m t := by
  rw [sotwInt1_def]
  exact intervalIntegral.integral_nonneg ht fun τ _ ↦ sotwWavelet_nonneg k n m τ

/-- Nonnegativity of `sotwInt2 k n m t` for `0 ≤ t`. -/
theorem sotwInt2_nonneg {k n m : ℕ} {t : ℝ} (ht : 0 ≤ t) : 0 ≤ sotwInt2 k n m t := by
  rw [sotwInt2_def]
  exact intervalIntegral.integral_nonneg ht fun τ hτ ↦ sotwInt1_nonneg hτ.1

private theorem ae_ne_one : ∀ᵐ τ ∂MeasureTheory.volume, τ ≠ (1 : ℝ) := by
  rw [MeasureTheory.ae_iff]; simp

/-- Vanishing of `sotwInt1 k n m t` for `t ≤ 1` when `2 ^ (k - 1) < n`. -/
theorem sotwInt1_eq_zero_of_pow_lt {k n m : ℕ} {t : ℝ} (ht : t ≤ 1) (hn : 2 ^ (k - 1) < n) :
    sotwInt1 k n m t = 0 := by
  rw [sotwInt1_def]
  have hae : ∀ᵐ τ ∂MeasureTheory.volume, τ ∈ Set.uIoc 0 t → sotwWavelet k n m τ = 0 := by
    filter_upwards [ae_ne_one] with τ hτ1 hτ
    have hle : τ ≤ 1 := by
      rcases le_total 0 t with h0t | ht0
      · rw [Set.uIoc_of_le h0t] at hτ; exact hτ.2.trans ht
      · rw [Set.uIoc_of_ge ht0] at hτ; exact hτ.2.trans zero_le_one
    exact sotwWavelet_eq_zero_of_gt_pow (lt_of_le_of_ne hle hτ1) hn
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]

/-- Vanishing of `sotwInt2 k n m t` for `t ≤ 1` when `2 ^ (k - 1) < n`. -/
theorem sotwInt2_eq_zero_of_pow_lt {k n m : ℕ} {t : ℝ} (ht : t ≤ 1) (hn : 2 ^ (k - 1) < n) :
    sotwInt2 k n m t = 0 := by
  rw [sotwInt2_def]
  have hae : ∀ᵐ τ ∂MeasureTheory.volume, τ ∈ Set.uIoc 0 t → sotwInt1 k n m τ = 0 := by
    refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
    have hle : τ ≤ 1 := by
      rcases le_total 0 t with h0t | ht0
      · rw [Set.uIoc_of_le h0t] at hτ; exact hτ.2.trans ht
      · rw [Set.uIoc_of_ge ht0] at hτ; exact hτ.2.trans zero_le_one
    exact sotwInt1_eq_zero_of_pow_lt hle hn
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]

/-- Vanishing of `sotwInt1 k n m t` for `1 ≤ k`, `t ≤ 1`, and `2 ^ k ≤ n`. -/
theorem sotwInt1_eq_zero_of_two_pow_le {k n m : ℕ} {t : ℝ} (hk : 1 ≤ k) (ht : t ≤ 1)
    (hn : 2 ^ k ≤ n) :
    sotwInt1 k n m t = 0 :=
  sotwInt1_eq_zero_of_pow_lt ht (lt_of_lt_of_le (Nat.pow_lt_pow_right one_lt_two (by omega)) hn)

/-- Vanishing of `sotwInt2 k n m t` for `1 ≤ k`, `t ≤ 1`, and `2 ^ k ≤ n`. -/
theorem sotwInt2_eq_zero_of_two_pow_le {k n m : ℕ} {t : ℝ} (hk : 1 ≤ k) (ht : t ≤ 1)
    (hn : 2 ^ k ≤ n) :
    sotwInt2 k n m t = 0 :=
  sotwInt2_eq_zero_of_pow_lt ht (lt_of_lt_of_le (Nat.pow_lt_pow_right one_lt_two (by omega)) hn)

private theorem continuousAt_sotwWavelet_of_ne {k n m : ℕ} {t : ℝ}
    (ha : t ≠ ((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1)) (hb : t ≠ (n : ℝ) / (2 : ℝ) ^ (k - 1)) :
    ContinuousAt (sotwWavelet k n m) t := by
  let a : ℝ := ((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1)
  let b : ℝ := (n : ℝ) / (2 : ℝ) ^ (k - 1)
  change t ≠ a at ha; change t ≠ b at hb
  by_cases hta : t < a
  · have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 t] sotwWavelet k n m := by
      filter_upwards [isOpen_Iio.mem_nhds hta] with τ hτ
      exact (sotwWavelet_of_notMem_Ico fun hm ↦ not_lt_of_ge hm.1 hτ).symm
    exact continuousAt_const.congr hev
  · by_cases htb : t < b
    · have hat : a < t := lt_of_le_of_ne (not_lt.mp hta) (Ne.symm ha)
      let p : ℝ → ℝ := fun τ ↦ (2 : ℝ) ^ (((k : ℝ) - 1) / 2) *
        normTribonacciPoly m ((2 : ℝ) ^ (k - 1) * τ - (n : ℝ) + 1)
      have hp_cont : Continuous p := continuous_const.mul ((continuous_normTribonacciPoly m).comp
        (((continuous_const.mul continuous_id).sub continuous_const).add continuous_const))
      have hev : p =ᶠ[𝓝 t] sotwWavelet k n m := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hat, htb⟩] with τ hτ
        exact (sotwWavelet_of_mem_Ico (Set.Ioo_subset_Ico_self hτ)).symm
      exact hp_cont.continuousAt.congr hev
    · have hbt : b < t := lt_of_le_of_ne (not_lt.mp htb) (Ne.symm hb)
      have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 t] sotwWavelet k n m := by
        filter_upwards [isOpen_Ioi.mem_nhds hbt] with τ hτ
        exact (sotwWavelet_of_notMem_Ico fun hm ↦ not_lt_of_ge (le_of_lt hτ) hm.2).symm
      exact continuousAt_const.congr hev

/-- Differentiability of `sotwInt1 k n m` away from the two dyadic support endpoints. -/
theorem hasDerivAt_sotwInt1_of_ne {k n m : ℕ} {t : ℝ}
    (ha : t ≠ ((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1)) (hb : t ≠ (n : ℝ) / (2 : ℝ) ^ (k - 1)) :
    HasDerivAt (sotwInt1 k n m) (sotwWavelet k n m t) t := by
  change HasDerivAt (fun x : ℝ ↦ ∫ τ in (0 : ℝ)..x, sotwWavelet k n m τ) (sotwWavelet k n m t) t
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_sotwWavelet k n m 0 t)
    (measurable_sotwWavelet k n m).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_sotwWavelet_of_ne ha hb)

/-- Second iterated derivative `iteratedDeriv 2 (sotwInt2 k n m) t = sotwWavelet k n m t` away
from the two dyadic support endpoints. -/
theorem iteratedDeriv_two_sotwInt2_of_ne {k n m : ℕ} {t : ℝ}
    (ha : t ≠ ((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1)) (hb : t ≠ (n : ℝ) / (2 : ℝ) ^ (k - 1)) :
    iteratedDeriv 2 (sotwInt2 k n m) t = sotwWavelet k n m t := by
  rw [iteratedDeriv_two_eq_deriv_deriv, deriv_sotwInt2_eq]
  exact (hasDerivAt_sotwInt1_of_ne ha hb).deriv

private theorem eq_of_continuous_of_hasDerivAt_zero_of_avoid {f : ℝ → ℝ} {a b : ℝ}
    (hcont : Continuous f) (hderiv : ∀ t : ℝ, t ≠ a → t ≠ b → HasDerivAt f 0 t) :
    ∀ u v : ℝ, u ≤ v → f u = f v := by
  have h0 : ∀ u v : ℝ, u ≤ v → (∀ t ∈ Set.Ioo u v, t ≠ a ∧ t ≠ b) → f u = f v := by
    intro u v huv hno
    rcases eq_or_lt_of_le huv with rfl | hlt
    · rfl
    · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hlt
        hcont.continuousOn fun t ht ↦ hderiv t (hno t ht).1 (hno t ht).2
      have hzero : (f v - f u) / (v - u) = 0 := hslope.symm
      have hne : v - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      linarith [(div_eq_zero_iff.mp hzero).resolve_right hne]
  have h1 : ∀ u v : ℝ, u ≤ v → (∀ t ∈ Set.Ioo u v, t ≠ b) → f u = f v := by
    intro u v huv hnob
    by_cases ha : a ∈ Set.Ioo u v
    · exact (h0 u a (le_of_lt ha.1) fun t ht ↦
        ⟨ne_of_lt ht.2, hnob t ⟨ht.1, lt_trans ht.2 ha.2⟩⟩).trans
        (h0 a v (le_of_lt ha.2) fun t ht ↦
          ⟨ne_of_gt ht.1, hnob t ⟨lt_trans ha.1 ht.1, ht.2⟩⟩)
    · exact h0 u v huv fun t ht ↦ ⟨fun hta ↦ ha (hta ▸ ht), hnob t ht⟩
  intro u v huv
  by_cases hb : b ∈ Set.Ioo u v
  · exact (h1 u b (le_of_lt hb.1) fun t ht ↦ ne_of_lt ht.2).trans
      (h1 b v (le_of_lt hb.2) fun t ht ↦ ne_of_gt ht.1)
  · exact h1 u v huv fun t ht htb ↦ hb (htb ▸ ht)

/-- Cauchy's repeated-integration identity `sotwInt2 k n m t = ∫ u in 0..t, (t - u) * W(u)`. -/
theorem sotwInt2_eq_cauchy_integral (k n m : ℕ) (t : ℝ) :
    sotwInt2 k n m t = ∫ u in (0 : ℝ)..t, (t - u) * sotwWavelet k n m u := by
  let a : ℝ := ((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1)
  let b : ℝ := (n : ℝ) / (2 : ℝ) ^ (k - 1)
  let J : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, u * sotwWavelet k n m u
  let G : ℝ → ℝ := fun x ↦ x * sotwInt1 k n m x - J x
  let D : ℝ → ℝ := fun x ↦ sotwInt2 k n m x - G x
  have hint_id : ∀ c d : ℝ, IntervalIntegrable (fun u ↦ u * sotwWavelet k n m u)
      MeasureTheory.volume c d :=
    fun c d ↦ (intervalIntegrable_sotwWavelet k n m c d).continuousOn_mul continuousOn_id
  have hmeas_id : Measurable fun u : ℝ ↦ u * sotwWavelet k n m u :=
    measurable_id.mul (measurable_sotwWavelet k n m)
  have hD_cont : Continuous D := (continuous_sotwInt2 k n m).sub
    ((continuous_id.mul (continuous_sotwInt1 k n m)).sub (intervalIntegral.continuous_primitive
      hint_id 0))
  have hD_deriv : ∀ x : ℝ, x ≠ a → x ≠ b → HasDerivAt D 0 x := by
    intro x hxa hxb
    have hJ_deriv : HasDerivAt J (x * sotwWavelet k n m x) x :=
      intervalIntegral.integral_hasDerivAt_right (hint_id 0 x)
        hmeas_id.stronglyMeasurable.stronglyMeasurableAtFilter
        (continuousAt_id.mul (continuousAt_sotwWavelet_of_ne hxa hxb))
    have hmul : HasDerivAt (fun y : ℝ ↦ y * sotwInt1 k n m y)
        (1 * sotwInt1 k n m x + x * sotwWavelet k n m x) x :=
      (hasDerivAt_id x).mul (hasDerivAt_sotwInt1_of_ne hxa hxb)
    have hG_deriv : HasDerivAt G (sotwInt1 k n m x) x :=
      (hmul.sub hJ_deriv).congr_deriv (by ring)
    exact ((hasDerivAt_sotwInt2 k n m x).sub hG_deriv).congr_deriv (by ring)
  have hD0 : D 0 = 0 := by
    change sotwInt2 k n m 0 - (0 * sotwInt1 k n m 0 - ∫ u in (0 : ℝ)..0, u * sotwWavelet k n m u) =
      0
    simp
  have hDt : D t = 0 := by
    rcases le_total 0 t with ht0 | ht0
    · rw [← eq_of_continuous_of_hasDerivAt_zero_of_avoid hD_cont hD_deriv 0 t ht0, hD0]
    · rw [eq_of_continuous_of_hasDerivAt_zero_of_avoid hD_cont hD_deriv t 0 ht0, hD0]
  have hsplit : (∫ u in (0 : ℝ)..t, (t - u) * sotwWavelet k n m u) = G t := by
    have hsub : (fun u : ℝ ↦ (t - u) * sotwWavelet k n m u) =
        fun u ↦ t * sotwWavelet k n m u - u * sotwWavelet k n m u := funext fun _ ↦ by ring
    rw [hsub, intervalIntegral.integral_sub
      ((intervalIntegrable_sotwWavelet k n m 0 t).const_mul t) (hint_id 0 t),
      intervalIntegral.integral_const_mul, ← sotwInt1_def]
  exact (sub_eq_zero.mp hDt).trans hsplit.symm

/-- Cauchy's repeated-integration identity for `sotwBasisInt2 k M i`. -/
theorem sotwBasisInt2_eq_cauchy_integral (k M : ℕ) (i : Fin (2 ^ (k - 1) * M)) (t : ℝ) :
    sotwBasisInt2 k M i t = ∫ u in (0 : ℝ)..t, (t - u) * sotwBasisVec k M i u := by
  rw [sotwBasisInt2_eq_sotwInt2, sotwInt2_eq_cauchy_integral]
  simp_rw [sotwBasisVec_def]

/-! ### Collocation Nodes and Dyadic Breakpoint Avoidance -/

/-- One-indexed midpoint collocation node `t_l = (2l - 1) / (2^k M)`. -/
@[expose] noncomputable def collocationPt (k M l : ℕ) : ℝ :=
  (2 * (l : ℝ) - 1) / ((2 : ℝ) ^ k * (M : ℝ))

/-- Unfolding equation for `collocationPt`. -/
theorem collocationPt_def (k M l : ℕ) :
    collocationPt k M l = (2 * (l : ℝ) - 1) / ((2 : ℝ) ^ k * (M : ℝ)) := rfl

/-- `Fin`-indexed collocation node `t_{l+1} = (2l + 1) / (2^k M)` for `l < 2^(k - 1) * M`. -/
@[expose] noncomputable def collocationNode (k M : ℕ) (l : Fin (2 ^ (k - 1) * M)) : ℝ :=
  collocationPt k M (l.1 + 1)

/-- Unfolding equation for `collocationNode`. -/
theorem collocationNode_def (k M : ℕ) (l : Fin (2 ^ (k - 1) * M)) :
    collocationNode k M l = collocationPt k M (l.1 + 1) := rfl

/-- Closed-form formula `collocationNode k M l = (2l + 1) / (2^k M)`. -/
theorem collocationNode_apply (k M : ℕ) (l : Fin (2 ^ (k - 1) * M)) :
    collocationNode k M l = (2 * (l.1 : ℝ) + 1) / ((2 : ℝ) ^ k * (M : ℝ)) := by
  rw [collocationNode_def, collocationPt_def, Nat.cast_add, Nat.cast_one]; ring

/-- Strict monotonicity of `collocationNode k M` whenever `1 ≤ M`. -/
theorem collocationNode_strictMono {k M : ℕ} (hM : 1 ≤ M) : StrictMono (collocationNode k M) := by
  intro l₁ l₂ hlt
  rw [collocationNode_apply, collocationNode_apply]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  have hlt' : (l₁.1 : ℝ) < (l₂.1 : ℝ) := by exact_mod_cast hlt
  linarith

/-- Injectivity of `collocationNode k M` whenever `1 ≤ M`. -/
theorem collocationNode_injective {k M : ℕ} (hM : 1 ≤ M) :
    Function.Injective (collocationNode k M) :=
  (collocationNode_strictMono hM).injective

/-- Every collocation node lies strictly in `Set.Ioo (0 : ℝ) 1` when `1 ≤ k` and `1 ≤ M`. -/
theorem collocationNode_mem_Ioo {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (l : Fin (2 ^ (k - 1) * M)) :
    collocationNode k M l ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [collocationNode_apply]
  have hden : (0 : ℝ) < (2 : ℝ) ^ k * (M : ℝ) := by positivity
  refine ⟨by positivity, (div_lt_one hden).mpr ?_⟩
  have hl_lt : l.1 + 1 ≤ 2 ^ (k - 1) * M := Nat.succ_le_of_lt l.2
  have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
    have hk_eq : (k - 1) + 1 = k := by omega
    calc
      2 * 2 ^ (k - 1) = 2 ^ ((k - 1) + 1) := by rw [pow_succ']
      _ = 2 ^ k := by rw [hk_eq]
  have hnat : 2 * l.1 + 1 < 2 ^ k * M := by
    calc
      2 * l.1 + 1 < 2 * (l.1 + 1) := by omega
      _ ≤ 2 * (2 ^ (k - 1) * M) := Nat.mul_le_mul_left 2 hl_lt
      _ = (2 * 2 ^ (k - 1)) * M := by ring
      _ = 2 ^ k * M := by rw [hpow]
  exact_mod_cast hnat

/-- Membership of `collocationNode k M l` in `Set.Icc (0 : ℝ) 1` for `1 ≤ k` and `1 ≤ M`. -/
theorem collocationNode_mem_Icc {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (l : Fin (2 ^ (k - 1) * M)) :
    collocationNode k M l ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (collocationNode_mem_Ioo hk hM l)

/-- Finite set of all `2^(k - 1) * M` collocation nodes at level `(k, M)`. -/
@[expose] noncomputable def collocationFinset (k M : ℕ) : Finset ℝ :=
  Finset.univ.image (collocationNode k M)

/-- Unfolding equation for `collocationFinset`. -/
theorem collocationFinset_def (k M : ℕ) :
    collocationFinset k M = Finset.univ.image (collocationNode k M) := rfl

/-- Exact cardinality `2^(k - 1) * M` of `collocationFinset k M` whenever `1 ≤ M`. -/
theorem collocationFinset_card {k M : ℕ} (hM : 1 ≤ M) :
    (collocationFinset k M).card = 2 ^ (k - 1) * M := by
  rw [collocationFinset_def,
    Finset.card_image_of_injective Finset.univ (collocationNode_injective hM), Finset.card_fin]

/-- Nonemptiness of `collocationFinset k M` whenever `1 ≤ M`. -/
theorem collocationFinset_nonempty {k M : ℕ} (hM : 1 ≤ M) :
    (collocationFinset k M).Nonempty := by
  have hpos : 0 < 2 ^ (k - 1) * M := Nat.mul_pos (pow_pos (by decide) _) hM
  exact ⟨collocationNode k M ⟨0, hpos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- Every collocation node belongs to `collocationFinset k M`. -/
theorem collocationNode_mem_collocationFinset (k M : ℕ) (l : Fin (2 ^ (k - 1) * M)) :
    collocationNode k M l ∈ collocationFinset k M :=
  Finset.mem_image_of_mem _ (Finset.mem_univ l)

/-- Membership characterization of `collocationFinset k M`. -/
theorem mem_collocationFinset_iff (k M : ℕ) (t : ℝ) :
    t ∈ collocationFinset k M ↔ ∃ l : Fin (2 ^ (k - 1) * M), collocationNode k M l = t := by
  simp [collocationFinset_def]

/-- Dyadic breakpoint avoidance: for `1 ≤ k` and `1 ≤ M`, no collocation node coincides with any
dyadic grid point `j / 2^(k - 1)` (`j : ℤ`). -/
theorem collocationNode_ne_dyadic {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (l : Fin (2 ^ (k - 1) * M)) (j : ℤ) :
    collocationNode k M l ≠ (j : ℝ) / (2 : ℝ) ^ (k - 1) := by
  rw [collocationNode_apply]
  intro heq
  have hpow2 : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    have hk_eq : (k - 1) + 1 = k := by omega
    calc
      (2 : ℝ) ^ k = (2 : ℝ) ^ ((k - 1) + 1) := by rw [hk_eq]
      _ = 2 * (2 : ℝ) ^ (k - 1) := by rw [pow_succ']
  have hpow_ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  have hreal : 2 * (l.1 : ℝ) + 1 = 2 * ((M : ℝ) * (j : ℝ)) := by
    have hmul := congrArg (fun x : ℝ ↦ x * (2 * (2 : ℝ) ^ (k - 1) * (M : ℝ))) heq
    rw [hpow2] at hmul
    field_simp [hpow_ne, hM_ne] at hmul
    linarith
  have hint : 2 * (l.1 : ℤ) + 1 = 2 * ((M : ℤ) * j) := by exact_mod_cast hreal
  let m : ℤ := (M : ℤ) * j
  have hlin : 2 * (l.1 : ℤ) + 1 = 2 * m := hint
  omega

private theorem collocationNode_ne_endpoints {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (l : Fin (2 ^ (k - 1) * M)) (n : ℕ) :
    collocationNode k M l ≠ ((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1) ∧
      collocationNode k M l ≠ (n : ℝ) / (2 : ℝ) ^ (k - 1) := by
  have ha : ((n : ℝ) - 1) / (2 : ℝ) ^ (k - 1) =
      (((n : ℤ) - 1 : ℤ) : ℝ) / (2 : ℝ) ^ (k - 1) := by push_cast; rfl
  have hb : (n : ℝ) / (2 : ℝ) ^ (k - 1) = ((n : ℤ) : ℝ) / (2 : ℝ) ^ (k - 1) := by push_cast; rfl
  rw [ha, hb]
  exact ⟨collocationNode_ne_dyadic hk hM l ((n : ℤ) - 1),
    collocationNode_ne_dyadic hk hM l (n : ℤ)⟩

/-- Differentiability of `sotwInt1 k n m` at every collocation node when `1 ≤ k`, `1 ≤ M`. -/
theorem hasDerivAt_sotwInt1_collocationNode {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (n m : ℕ)
    (l : Fin (2 ^ (k - 1) * M)) :
    HasDerivAt (sotwInt1 k n m) (sotwWavelet k n m (collocationNode k M l))
      (collocationNode k M l) := by
  obtain ⟨ha, hb⟩ := collocationNode_ne_endpoints hk hM l n
  exact hasDerivAt_sotwInt1_of_ne ha hb

/-- Second iterated derivative `iteratedDeriv 2 (sotwInt2 k n m)` at every collocation node when
`1 ≤ k` and `1 ≤ M`. -/
theorem iteratedDeriv_two_sotwInt2_collocationNode {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (n m : ℕ) (l : Fin (2 ^ (k - 1) * M)) :
    iteratedDeriv 2 (sotwInt2 k n m) (collocationNode k M l) =
      sotwWavelet k n m (collocationNode k M l) := by
  obtain ⟨ha, hb⟩ := collocationNode_ne_endpoints hk hM l n
  exact iteratedDeriv_two_sotwInt2_of_ne ha hb

/-- Differentiability of `sotwBasisInt1 k M i` at every collocation node when `1 ≤ k`, `1 ≤ M`. -/
theorem hasDerivAt_sotwBasisInt1_collocationNode {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (i : Fin (2 ^ (k - 1) * M)) (l : Fin (2 ^ (k - 1) * M)) :
    HasDerivAt (sotwBasisInt1 k M i) (sotwBasisVec k M i (collocationNode k M l))
      (collocationNode k M l) := by
  have heq : sotwBasisInt1 k M i =
      sotwInt1 k ((finProdFinEquiv.symm i).1.1 + 1) (finProdFinEquiv.symm i).2.1 :=
    funext (sotwBasisInt1_eq_sotwInt1 k M i)
  rw [heq, sotwBasisVec_def]
  exact hasDerivAt_sotwInt1_collocationNode hk hM _ _ l

/-- Second iterated derivative `iteratedDeriv 2 (sotwBasisInt2 k M i)` at every collocation node
when `1 ≤ k` and `1 ≤ M`. -/
theorem iteratedDeriv_two_sotwBasisInt2_collocationNode {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (i : Fin (2 ^ (k - 1) * M)) (l : Fin (2 ^ (k - 1) * M)) :
    iteratedDeriv 2 (sotwBasisInt2 k M i) (collocationNode k M l) =
      sotwBasisVec k M i (collocationNode k M l) := by
  rw [iteratedDeriv_two_eq_deriv_deriv, deriv_sotwBasisInt2_eq]
  exact (hasDerivAt_sotwBasisInt1_collocationNode hk hM i l).deriv

/-! ### Boundary-Adapted SOTW Trial Candidates and Linear Collocation Systems -/

private theorem continuous_fin_sum {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun t ↦ ∑ i, f i t := by
  have hset : ∀ s : Finset (Fin n), Continuous fun t ↦ ∑ i ∈ s, f i t := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s his ih =>
      have heq : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t :=
        funext fun _ ↦ Finset.sum_insert his
      rw [heq]; exact (hf i).add ih
  exact hset Finset.univ

private theorem sum_rho_right {n : ℕ} (ρ f : Fin n → ℝ) :
    (∑ i, f i * ρ i) = ∑ i, ρ i * f i :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem sum_rho_const_left {n : ℕ} (c : ℝ) (ρ f : Fin n → ℝ) :
    (∑ i, ρ i * (c * f i)) = c * ∑ i, ρ i * f i := by
  simp_rw [mul_left_comm (ρ _), ← Finset.mul_sum]

/-- Affine integration-constant term enforcing Dirichlet conditions `s(0) = ζ₁`, `s(1) = ζ₂`. -/
@[expose] noncomputable def dirichletBoundaryTerm (k M : ℕ) (ζ₁ ζ₂ : ℝ)
    (ρ : Fin (2 ^ (k - 1) * M) → ℝ) (t : ℝ) : ℝ :=
  ζ₁ + t * (ζ₂ - ζ₁ - ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt2 k M i 1)

/-- Unfolding equation for `dirichletBoundaryTerm`. -/
theorem dirichletBoundaryTerm_def (k M : ℕ) (ζ₁ ζ₂ : ℝ) (ρ : Fin (2 ^ (k - 1) * M) → ℝ)
    (t : ℝ) :
    dirichletBoundaryTerm k M ζ₁ ζ₂ ρ t =
      ζ₁ + t * (ζ₂ - ζ₁ - ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt2 k M i 1) := rfl

/-- Boundary-adapted Dirichlet SOTW trial candidate. -/
@[expose] noncomputable def dirichletSOTWCandidate (k M : ℕ) (ζ₁ ζ₂ : ℝ)
    (ρ : Fin (2 ^ (k - 1) * M) → ℝ) (t : ℝ) : ℝ :=
  dirichletBoundaryTerm k M ζ₁ ζ₂ ρ t +
    ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt2 k M i t

/-- Unfolding equation for `dirichletSOTWCandidate`. -/
theorem dirichletSOTWCandidate_def (k M : ℕ) (ζ₁ ζ₂ : ℝ) (ρ : Fin (2 ^ (k - 1) * M) → ℝ)
    (t : ℝ) :
    dirichletSOTWCandidate k M ζ₁ ζ₂ ρ t =
      dirichletBoundaryTerm k M ζ₁ ζ₂ ρ t +
        ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt2 k M i t := rfl

/-- Global continuity of `dirichletSOTWCandidate k M ζ₁ ζ₂ ρ` on `ℝ`. -/
theorem continuous_dirichletSOTWCandidate (k M : ℕ) (ζ₁ ζ₂ : ℝ)
    (ρ : Fin (2 ^ (k - 1) * M) → ℝ) :
    Continuous (dirichletSOTWCandidate k M ζ₁ ζ₂ ρ) := by
  have hterm : Continuous (dirichletBoundaryTerm k M ζ₁ ζ₂ ρ) := by
    change Continuous fun t ↦ ζ₁ + t * (ζ₂ - ζ₁ - ∑ i, ρ i * sotwBasisInt2 k M i 1)
    exact continuous_const.add (continuous_id.mul continuous_const)
  exact hterm.add (continuous_fin_sum fun i ↦ continuous_const.mul (continuous_sotwBasisInt2 k M i))

/-- Continuity of `dirichletSOTWCandidate k M ζ₁ ζ₂ ρ` on `Set.Icc (0 : ℝ) 1`. -/
theorem continuousOn_dirichletSOTWCandidate (k M : ℕ) (ζ₁ ζ₂ : ℝ)
    (ρ : Fin (2 ^ (k - 1) * M) → ℝ) :
    ContinuousOn (dirichletSOTWCandidate k M ζ₁ ζ₂ ρ) (Set.Icc 0 1) :=
  (continuous_dirichletSOTWCandidate k M ζ₁ ζ₂ ρ).continuousOn

/-- Exact left Dirichlet boundary condition `dirichletSOTWCandidate k M ζ₁ ζ₂ ρ 0 = ζ₁`. -/
@[simp]
theorem dirichletSOTWCandidate_zero (k M : ℕ) (ζ₁ ζ₂ : ℝ) (ρ : Fin (2 ^ (k - 1) * M) → ℝ) :
    dirichletSOTWCandidate k M ζ₁ ζ₂ ρ 0 = ζ₁ := by
  simp [dirichletSOTWCandidate_def, dirichletBoundaryTerm_def]

/-- Exact right Dirichlet boundary condition `dirichletSOTWCandidate k M ζ₁ ζ₂ ρ 1 = ζ₂`. -/
@[simp]
theorem dirichletSOTWCandidate_one (k M : ℕ) (ζ₁ ζ₂ : ℝ) (ρ : Fin (2 ^ (k - 1) * M) → ℝ) :
    dirichletSOTWCandidate k M ζ₁ ζ₂ ρ 1 = ζ₂ := by
  rw [dirichletSOTWCandidate_def, dirichletBoundaryTerm_def]; ring

/-- Global first derivative of `dirichletSOTWCandidate k M ζ₁ ζ₂ ρ`. -/
theorem hasDerivAt_dirichletSOTWCandidate (k M : ℕ) (ζ₁ ζ₂ : ℝ)
    (ρ : Fin (2 ^ (k - 1) * M) → ℝ) (t : ℝ) :
    HasDerivAt (dirichletSOTWCandidate k M ζ₁ ζ₂ ρ)
      ((ζ₂ - ζ₁ - ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt2 k M i 1) +
        ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt1 k M i t) t := by
  let c : ℝ := ζ₂ - ζ₁ - ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt2 k M i 1
  have hterm : HasDerivAt (dirichletBoundaryTerm k M ζ₁ ζ₂ ρ) c t := by
    change HasDerivAt (fun x ↦ ζ₁ + x * c) c t
    simpa using ((hasDerivAt_id t).mul_const c).const_add ζ₁
  exact hterm.add (HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_sotwBasisInt2 k M i t).const_mul (ρ i))

/-- Pointwise derivative of `dirichletSOTWCandidate k M ζ₁ ζ₂ ρ`. -/
theorem deriv_dirichletSOTWCandidate (k M : ℕ) (ζ₁ ζ₂ : ℝ)
    (ρ : Fin (2 ^ (k - 1) * M) → ℝ) (t : ℝ) :
    deriv (dirichletSOTWCandidate k M ζ₁ ζ₂ ρ) t =
      (ζ₂ - ζ₁ - ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt2 k M i 1) +
        ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt1 k M i t :=
  (hasDerivAt_dirichletSOTWCandidate k M ζ₁ ζ₂ ρ t).deriv

/-- Second derivative of `dirichletSOTWCandidate` at every collocation node for `1 ≤ k`,
`1 ≤ M`. -/
theorem iteratedDeriv_two_dirichletSOTWCandidate_collocationNode {k M : ℕ} (hk : 1 ≤ k)
    (hM : 1 ≤ M) (ζ₁ ζ₂ : ℝ) (ρ : Fin (2 ^ (k - 1) * M) → ℝ) (l : Fin (2 ^ (k - 1) * M)) :
    iteratedDeriv 2 (dirichletSOTWCandidate k M ζ₁ ζ₂ ρ) (collocationNode k M l) =
      ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisVec k M i (collocationNode k M l) := by
  have hderiv_eq : deriv (dirichletSOTWCandidate k M ζ₁ ζ₂ ρ) = fun t ↦
      (ζ₂ - ζ₁ - ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt2 k M i 1) +
        ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt1 k M i t :=
    funext (deriv_dirichletSOTWCandidate k M ζ₁ ζ₂ ρ)
  rw [iteratedDeriv_two_eq_deriv_deriv, hderiv_eq]
  have hsum : HasDerivAt
      (fun x ↦ ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt1 k M i x)
      (∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisVec k M i (collocationNode k M l))
      (collocationNode k M l) :=
    HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_sotwBasisInt1_collocationNode hk hM i l).const_mul (ρ i)
  exact (hsum.const_add _).deriv

/-- Algebraic collocation residual vector `F_l(ρ)` for the Dirichlet SOTWQCM scheme. -/
@[expose] noncomputable def dirichletCollocationResidual (k M : ℕ) (α ζ₁ ζ₂ : ℝ)
    (g : ℝ → ℝ → ℝ) (sPrev : ℝ → ℝ) (ρ : Fin (2 ^ (k - 1) * M) → ℝ)
    (l : Fin (2 ^ (k - 1) * M)) : ℝ :=
  quasilinearBVPOp α g sPrev (dirichletSOTWCandidate k M ζ₁ ζ₂ ρ) (collocationNode k M l)

/-- Coordinate evaluation of `dirichletCollocationResidual`. -/
@[simp, grind =]
theorem dirichletCollocationResidual_apply (k M : ℕ) (α ζ₁ ζ₂ : ℝ) (g : ℝ → ℝ → ℝ)
    (sPrev : ℝ → ℝ) (ρ : Fin (2 ^ (k - 1) * M) → ℝ) (l : Fin (2 ^ (k - 1) * M)) :
    dirichletCollocationResidual k M α ζ₁ ζ₂ g sPrev ρ l =
      quasilinearBVPOp α g sPrev (dirichletSOTWCandidate k M ζ₁ ζ₂ ρ) (collocationNode k M l) := rfl

/-- Coefficient matrix `A` for the Dirichlet SOTWQCM collocation linear system `A *ᵥ ρ = rhs`. -/
@[expose] noncomputable def dirichletCollocationMatrix (k M : ℕ) (α : ℝ) (g : ℝ → ℝ → ℝ)
    (sPrev : ℝ → ℝ) : Matrix (Fin (2 ^ (k - 1) * M)) (Fin (2 ^ (k - 1) * M)) ℝ :=
  Matrix.of fun l i ↦
    let t := collocationNode k M l
    sotwBasisVec k M i t + (α / t) * (sotwBasisInt1 k M i t - sotwBasisInt2 k M i 1) +
      deriv (g t) (sPrev t) * (sotwBasisInt2 k M i t - t * sotwBasisInt2 k M i 1)

/-- Matrix-entry evaluation for `dirichletCollocationMatrix`. -/
@[simp, grind =]
theorem dirichletCollocationMatrix_apply (k M : ℕ) (α : ℝ) (g : ℝ → ℝ → ℝ) (sPrev : ℝ → ℝ)
    (l i : Fin (2 ^ (k - 1) * M)) :
    dirichletCollocationMatrix k M α g sPrev l i =
      let t := collocationNode k M l
      sotwBasisVec k M i t + (α / t) * (sotwBasisInt1 k M i t - sotwBasisInt2 k M i 1) +
        deriv (g t) (sPrev t) * (sotwBasisInt2 k M i t - t * sotwBasisInt2 k M i 1) := rfl

/-- Right-hand side vector `rhs` for the Dirichlet SOTWQCM collocation linear system. -/
@[expose] noncomputable def dirichletCollocationRHS (k M : ℕ) (α ζ₁ ζ₂ : ℝ) (g : ℝ → ℝ → ℝ)
    (sPrev : ℝ → ℝ) : Fin (2 ^ (k - 1) * M) → ℝ :=
  fun l ↦
    let t := collocationNode k M l;
    -((α / t) * (ζ₂ - ζ₁) + deriv (g t) (sPrev t) * (ζ₁ + t * (ζ₂ - ζ₁)) +
      g t (sPrev t) - deriv (g t) (sPrev t) * sPrev t)

/-- Coordinate evaluation of `dirichletCollocationRHS`. -/
@[simp, grind =]
theorem dirichletCollocationRHS_apply (k M : ℕ) (α ζ₁ ζ₂ : ℝ) (g : ℝ → ℝ → ℝ)
    (sPrev : ℝ → ℝ) (l : Fin (2 ^ (k - 1) * M)) :
    dirichletCollocationRHS k M α ζ₁ ζ₂ g sPrev l =
      let t := collocationNode k M l;
      -((α / t) * (ζ₂ - ζ₁) + deriv (g t) (sPrev t) * (ζ₁ + t * (ζ₂ - ζ₁)) +
        g t (sPrev t) - deriv (g t) (sPrev t) * sPrev t) := rfl

/-- Expansion identifying `dirichletCollocationResidual` with `(A *ᵥ ρ) l - rhs l` when `1 ≤ k`
and `1 ≤ M`. -/
theorem dirichletCollocationResidual_eq_sub {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (α ζ₁ ζ₂ : ℝ)
    (g : ℝ → ℝ → ℝ) (sPrev : ℝ → ℝ) (ρ : Fin (2 ^ (k - 1) * M) → ℝ)
    (l : Fin (2 ^ (k - 1) * M)) :
    dirichletCollocationResidual k M α ζ₁ ζ₂ g sPrev ρ l =
      (dirichletCollocationMatrix k M α g sPrev *ᵥ ρ) l -
        dirichletCollocationRHS k M α ζ₁ ζ₂ g sPrev l := by
  rw [dirichletCollocationResidual_apply, quasilinearBVPOp_eq_linear_form,
    iteratedDeriv_two_dirichletSOTWCandidate_collocationNode hk hM,
    deriv_dirichletSOTWCandidate, dirichletSOTWCandidate_def, dirichletBoundaryTerm_def]
  simp only [Matrix.mulVec, dotProduct, dirichletCollocationMatrix_apply,
    dirichletCollocationRHS_apply]
  simp only [add_mul, mul_add, sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum, sum_rho_right]
  ring

/-- Equivalence between vanishing of the Dirichlet collocation residual `F(ρ) = 0` and solving
`dirichletCollocationMatrix *ᵥ ρ = dirichletCollocationRHS` for `1 ≤ k` and `1 ≤ M`. -/
theorem dirichletCollocationResidual_eq_zero_iff {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (α ζ₁ ζ₂ : ℝ) (g : ℝ → ℝ → ℝ) (sPrev : ℝ → ℝ) (ρ : Fin (2 ^ (k - 1) * M) → ℝ) :
    dirichletCollocationResidual k M α ζ₁ ζ₂ g sPrev ρ = 0 ↔
      dirichletCollocationMatrix k M α g sPrev *ᵥ ρ =
        dirichletCollocationRHS k M α ζ₁ ζ₂ g sPrev := by
  simp_rw [funext_iff, Pi.zero_apply, dirichletCollocationResidual_eq_sub hk hM, sub_eq_zero]

/-- Affine integration-constant term enforcing `s'(0) = ζ₃` and
`m_bc * s(1) + n_bc * s'(1) = ζ₄`. -/
@[expose] noncomputable def robinBoundaryTerm (k M : ℕ) (ζ₃ ζ₄ m_bc n_bc : ℝ)
    (ρ : Fin (2 ^ (k - 1) * M) → ℝ) (t : ℝ) : ℝ :=
  (ζ₄ - (m_bc + n_bc) * ζ₃ - ∑ i : Fin (2 ^ (k - 1) * M),
    ρ i * (m_bc * sotwBasisInt2 k M i 1 + n_bc * sotwBasisInt1 k M i 1)) / m_bc + ζ₃ * t

/-- Unfolding equation for `robinBoundaryTerm`. -/
theorem robinBoundaryTerm_def (k M : ℕ) (ζ₃ ζ₄ m_bc n_bc : ℝ) (ρ : Fin (2 ^ (k - 1) * M) → ℝ)
    (t : ℝ) :
    robinBoundaryTerm k M ζ₃ ζ₄ m_bc n_bc ρ t =
      (ζ₄ - (m_bc + n_bc) * ζ₃ - ∑ i : Fin (2 ^ (k - 1) * M),
        ρ i * (m_bc * sotwBasisInt2 k M i 1 + n_bc * sotwBasisInt1 k M i 1)) / m_bc +
        ζ₃ * t := rfl

/-- Boundary-adapted mixed Neumann–Robin SOTW trial candidate. -/
@[expose] noncomputable def robinSOTWCandidate (k M : ℕ) (ζ₃ ζ₄ m_bc n_bc : ℝ)
    (ρ : Fin (2 ^ (k - 1) * M) → ℝ) (t : ℝ) : ℝ :=
  robinBoundaryTerm k M ζ₃ ζ₄ m_bc n_bc ρ t +
    ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt2 k M i t

/-- Unfolding equation for `robinSOTWCandidate`. -/
theorem robinSOTWCandidate_def (k M : ℕ) (ζ₃ ζ₄ m_bc n_bc : ℝ) (ρ : Fin (2 ^ (k - 1) * M) → ℝ)
    (t : ℝ) :
    robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ t =
      robinBoundaryTerm k M ζ₃ ζ₄ m_bc n_bc ρ t +
        ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt2 k M i t := rfl

/-- Global continuity of `robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ` on `ℝ`. -/
theorem continuous_robinSOTWCandidate (k M : ℕ) (ζ₃ ζ₄ m_bc n_bc : ℝ)
    (ρ : Fin (2 ^ (k - 1) * M) → ℝ) :
    Continuous (robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ) := by
  have hterm : Continuous (robinBoundaryTerm k M ζ₃ ζ₄ m_bc n_bc ρ) := by
    change Continuous fun t ↦
      (ζ₄ - (m_bc + n_bc) * ζ₃ - ∑ i,
        ρ i * (m_bc * sotwBasisInt2 k M i 1 + n_bc * sotwBasisInt1 k M i 1)) / m_bc + ζ₃ * t
    exact continuous_const.add (continuous_const.mul continuous_id)
  exact hterm.add (continuous_fin_sum fun i ↦ continuous_const.mul (continuous_sotwBasisInt2 k M i))

/-- Continuity of `robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ` on `Set.Icc (0 : ℝ) 1`. -/
theorem continuousOn_robinSOTWCandidate (k M : ℕ) (ζ₃ ζ₄ m_bc n_bc : ℝ)
    (ρ : Fin (2 ^ (k - 1) * M) → ℝ) :
    ContinuousOn (robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ) (Set.Icc 0 1) :=
  (continuous_robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ).continuousOn

/-- Global first derivative of `robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ`. -/
theorem hasDerivAt_robinSOTWCandidate (k M : ℕ) (ζ₃ ζ₄ m_bc n_bc : ℝ)
    (ρ : Fin (2 ^ (k - 1) * M) → ℝ) (t : ℝ) :
    HasDerivAt (robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ)
      (ζ₃ + ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt1 k M i t) t := by
  let c : ℝ := (ζ₄ - (m_bc + n_bc) * ζ₃ - ∑ i : Fin (2 ^ (k - 1) * M),
    ρ i * (m_bc * sotwBasisInt2 k M i 1 + n_bc * sotwBasisInt1 k M i 1)) / m_bc
  have hterm : HasDerivAt (robinBoundaryTerm k M ζ₃ ζ₄ m_bc n_bc ρ) ζ₃ t := by
    change HasDerivAt (fun x ↦ c + ζ₃ * x) ζ₃ t
    simpa using ((hasDerivAt_id t).const_mul ζ₃).const_add c
  exact hterm.add (HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_sotwBasisInt2 k M i t).const_mul (ρ i))

/-- Pointwise derivative of `robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ`. -/
theorem deriv_robinSOTWCandidate (k M : ℕ) (ζ₃ ζ₄ m_bc n_bc : ℝ)
    (ρ : Fin (2 ^ (k - 1) * M) → ℝ) (t : ℝ) :
    deriv (robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ) t =
      ζ₃ + ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt1 k M i t :=
  (hasDerivAt_robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ t).deriv

/-- Exact left Neumann boundary condition `deriv (robinSOTWCandidate ...) 0 = ζ₃`. -/
@[simp]
theorem deriv_robinSOTWCandidate_zero (k M : ℕ) (ζ₃ ζ₄ m_bc n_bc : ℝ)
    (ρ : Fin (2 ^ (k - 1) * M) → ℝ) :
    deriv (robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ) 0 = ζ₃ := by
  simp [deriv_robinSOTWCandidate]

/-- Exact right Robin boundary condition
`m_bc * robinSOTWCandidate ... 1 + n_bc * deriv (robinSOTWCandidate ...) 1 = ζ₄` when `m_bc ≠ 0`. -/
theorem robinSOTWCandidate_bc_one (k M : ℕ) (ζ₃ ζ₄ : ℝ) {m_bc : ℝ} (hm : m_bc ≠ 0) (n_bc : ℝ)
    (ρ : Fin (2 ^ (k - 1) * M) → ℝ) :
    m_bc * robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ 1 +
        n_bc * deriv (robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ) 1 = ζ₄ := by
  rw [robinSOTWCandidate_def, robinBoundaryTerm_def, deriv_robinSOTWCandidate]
  simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  field_simp [hm]; ring

/-- Second derivative of `robinSOTWCandidate` at every collocation node for `1 ≤ k`, `1 ≤ M`. -/
theorem iteratedDeriv_two_robinSOTWCandidate_collocationNode {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (ζ₃ ζ₄ m_bc n_bc : ℝ) (ρ : Fin (2 ^ (k - 1) * M) → ℝ) (l : Fin (2 ^ (k - 1) * M)) :
    iteratedDeriv 2 (robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ) (collocationNode k M l) =
      ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisVec k M i (collocationNode k M l) := by
  have hderiv_eq : deriv (robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ) = fun t ↦
      ζ₃ + ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt1 k M i t :=
    funext (deriv_robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ)
  rw [iteratedDeriv_two_eq_deriv_deriv, hderiv_eq]
  have hsum : HasDerivAt
      (fun x ↦ ∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisInt1 k M i x)
      (∑ i : Fin (2 ^ (k - 1) * M), ρ i * sotwBasisVec k M i (collocationNode k M l))
      (collocationNode k M l) :=
    HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_sotwBasisInt1_collocationNode hk hM i l).const_mul (ρ i)
  exact (hsum.const_add _).deriv

/-- Algebraic collocation residual vector `F_l(ρ)` for the mixed Neumann–Robin SOTWQCM scheme. -/
@[expose] noncomputable def robinCollocationResidual (k M : ℕ) (α ζ₃ ζ₄ m_bc n_bc : ℝ)
    (g : ℝ → ℝ → ℝ) (sPrev : ℝ → ℝ) (ρ : Fin (2 ^ (k - 1) * M) → ℝ)
    (l : Fin (2 ^ (k - 1) * M)) : ℝ :=
  quasilinearBVPOp α g sPrev (robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ)
    (collocationNode k M l)

/-- Coordinate evaluation of `robinCollocationResidual`. -/
@[simp, grind =]
theorem robinCollocationResidual_apply (k M : ℕ) (α ζ₃ ζ₄ m_bc n_bc : ℝ) (g : ℝ → ℝ → ℝ)
    (sPrev : ℝ → ℝ) (ρ : Fin (2 ^ (k - 1) * M) → ℝ) (l : Fin (2 ^ (k - 1) * M)) :
    robinCollocationResidual k M α ζ₃ ζ₄ m_bc n_bc g sPrev ρ l =
      quasilinearBVPOp α g sPrev (robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ)
        (collocationNode k M l) := rfl

/-- Coefficient matrix `A` for the mixed Neumann–Robin SOTWQCM collocation linear system. -/
@[expose] noncomputable def robinCollocationMatrix (k M : ℕ) (α m_bc n_bc : ℝ)
    (g : ℝ → ℝ → ℝ) (sPrev : ℝ → ℝ) :
    Matrix (Fin (2 ^ (k - 1) * M)) (Fin (2 ^ (k - 1) * M)) ℝ :=
  Matrix.of fun l i ↦
    let t := collocationNode k M l
    sotwBasisVec k M i t + (α / t) * sotwBasisInt1 k M i t +
      deriv (g t) (sPrev t) *
        (sotwBasisInt2 k M i t -
          (m_bc * sotwBasisInt2 k M i 1 + n_bc * sotwBasisInt1 k M i 1) / m_bc)

/-- Matrix-entry evaluation for `robinCollocationMatrix`. -/
@[simp, grind =]
theorem robinCollocationMatrix_apply (k M : ℕ) (α m_bc n_bc : ℝ) (g : ℝ → ℝ → ℝ)
    (sPrev : ℝ → ℝ) (l i : Fin (2 ^ (k - 1) * M)) :
    robinCollocationMatrix k M α m_bc n_bc g sPrev l i =
      let t := collocationNode k M l
      sotwBasisVec k M i t + (α / t) * sotwBasisInt1 k M i t +
        deriv (g t) (sPrev t) *
          (sotwBasisInt2 k M i t -
            (m_bc * sotwBasisInt2 k M i 1 + n_bc * sotwBasisInt1 k M i 1) / m_bc) := rfl

/-- Right-hand side vector `rhs` for the mixed Neumann–Robin SOTWQCM collocation linear system. -/
@[expose] noncomputable def robinCollocationRHS (k M : ℕ) (α ζ₃ ζ₄ m_bc n_bc : ℝ)
    (g : ℝ → ℝ → ℝ) (sPrev : ℝ → ℝ) : Fin (2 ^ (k - 1) * M) → ℝ :=
  fun l ↦
    let t := collocationNode k M l;
    -((α / t) * ζ₃ +
      deriv (g t) (sPrev t) * ((ζ₄ - (m_bc + n_bc) * ζ₃) / m_bc + ζ₃ * t) +
      g t (sPrev t) - deriv (g t) (sPrev t) * sPrev t)

/-- Coordinate evaluation of `robinCollocationRHS`. -/
@[simp, grind =]
theorem robinCollocationRHS_apply (k M : ℕ) (α ζ₃ ζ₄ m_bc n_bc : ℝ) (g : ℝ → ℝ → ℝ)
    (sPrev : ℝ → ℝ) (l : Fin (2 ^ (k - 1) * M)) :
    robinCollocationRHS k M α ζ₃ ζ₄ m_bc n_bc g sPrev l =
      let t := collocationNode k M l;
      -((α / t) * ζ₃ +
        deriv (g t) (sPrev t) * ((ζ₄ - (m_bc + n_bc) * ζ₃) / m_bc + ζ₃ * t) +
        g t (sPrev t) - deriv (g t) (sPrev t) * sPrev t) := rfl

/-- Expansion identifying `robinCollocationResidual` with `(A *ᵥ ρ) l - rhs l` when `1 ≤ k` and
`1 ≤ M`. -/
theorem robinCollocationResidual_eq_sub {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (α ζ₃ ζ₄ m_bc n_bc : ℝ) (g : ℝ → ℝ → ℝ) (sPrev : ℝ → ℝ) (ρ : Fin (2 ^ (k - 1) * M) → ℝ)
    (l : Fin (2 ^ (k - 1) * M)) :
    robinCollocationResidual k M α ζ₃ ζ₄ m_bc n_bc g sPrev ρ l =
      (robinCollocationMatrix k M α m_bc n_bc g sPrev *ᵥ ρ) l -
        robinCollocationRHS k M α ζ₃ ζ₄ m_bc n_bc g sPrev l := by
  rw [robinCollocationResidual_apply, quasilinearBVPOp_eq_linear_form,
    iteratedDeriv_two_robinSOTWCandidate_collocationNode hk hM,
    deriv_robinSOTWCandidate, robinSOTWCandidate_def, robinBoundaryTerm_def]
  simp only [Matrix.mulVec, dotProduct, robinCollocationMatrix_apply, robinCollocationRHS_apply]
  simp only [div_eq_inv_mul, add_mul, mul_add, sub_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp only [sum_rho_const_left, mul_assoc, ← Finset.mul_sum, sum_rho_right]
  ring

/-- Equivalence between vanishing of the mixed Neumann–Robin collocation residual `F(ρ) = 0` and
solving `robinCollocationMatrix *ᵥ ρ = robinCollocationRHS` for `1 ≤ k` and `1 ≤ M`. -/
theorem robinCollocationResidual_eq_zero_iff {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (α ζ₃ ζ₄ m_bc n_bc : ℝ) (g : ℝ → ℝ → ℝ) (sPrev : ℝ → ℝ) (ρ : Fin (2 ^ (k - 1) * M) → ℝ) :
    robinCollocationResidual k M α ζ₃ ζ₄ m_bc n_bc g sPrev ρ = 0 ↔
      robinCollocationMatrix k M α m_bc n_bc g sPrev *ᵥ ρ =
        robinCollocationRHS k M α ζ₃ ζ₄ m_bc n_bc g sPrev := by
  simp_rw [funext_iff, Pi.zero_apply, robinCollocationResidual_eq_sub hk hM, sub_eq_zero]

/-! ### Error Metrics, SOTWQCM Algorithm, and Quadratic Residual Theorem -/

/-- Pointwise absolute error `|s t - sApprox t|`. -/
@[expose] noncomputable def absError (s sApprox : ℝ → ℝ) (t : ℝ) : ℝ := |s t - sApprox t|

/-- Pointwise evaluation of `absError`. -/
@[simp, grind =]
theorem absError_apply (s sApprox : ℝ → ℝ) (t : ℝ) : absError s sApprox t = |s t - sApprox t| := rfl

/-- Nonnegativity of `absError`. -/
theorem absError_nonneg (s sApprox : ℝ → ℝ) (t : ℝ) : 0 ≤ absError s sApprox t := abs_nonneg _

/-- Zero characterization of `absError`. -/
theorem absError_eq_zero_iff (s sApprox : ℝ → ℝ) (t : ℝ) :
    absError s sApprox t = 0 ↔ s t = sApprox t := by
  rw [absError_apply, abs_eq_zero, sub_eq_zero]

private theorem sup'_eq_zero_iff {pts : Finset ℝ} (hpts : pts.Nonempty) {f : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ f t) :
    pts.sup' hpts f = 0 ↔ ∀ t ∈ pts, f t = 0 := by
  constructor
  · intro hzero t ht
    exact le_antisymm (hzero ▸ Finset.le_sup' f ht) (hf t)
  · intro heq
    have hnonneg : 0 ≤ pts.sup' hpts f :=
      have ⟨t₀, ht₀⟩ := hpts; le_trans (hf t₀) (Finset.le_sup' f ht₀)
    exact le_antisymm ((Finset.sup'_le_iff hpts f).mpr fun t ht ↦ (heq t ht).le) hnonneg

/-- Discrete maximum absolute error `δ_M^{max} = max_{t ∈ pts} |s t - sApprox t|` on a nonempty
finite grid `pts : Finset ℝ`. -/
@[expose] noncomputable def maxAbsErrorOnGrid (pts : Finset ℝ) (hpts : pts.Nonempty)
    (s sApprox : ℝ → ℝ) : ℝ :=
  pts.sup' hpts (absError s sApprox)

/-- Unfolding equation for `maxAbsErrorOnGrid`. -/
theorem maxAbsErrorOnGrid_def (pts : Finset ℝ) (hpts : pts.Nonempty) (s sApprox : ℝ → ℝ) :
    maxAbsErrorOnGrid pts hpts s sApprox = pts.sup' hpts (absError s sApprox) := rfl

/-- Every grid point's absolute error is bounded by `maxAbsErrorOnGrid`. -/
theorem le_maxAbsErrorOnGrid {pts : Finset ℝ} (hpts : pts.Nonempty) (s sApprox : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ pts) :
    absError s sApprox t ≤ maxAbsErrorOnGrid pts hpts s sApprox :=
  Finset.le_sup' (absError s sApprox) ht

/-- Nonnegativity of `maxAbsErrorOnGrid`. -/
theorem maxAbsErrorOnGrid_nonneg (pts : Finset ℝ) (hpts : pts.Nonempty) (s sApprox : ℝ → ℝ) :
    0 ≤ maxAbsErrorOnGrid pts hpts s sApprox :=
  have ⟨t₀, ht₀⟩ := hpts
  le_trans (absError_nonneg s sApprox t₀) (le_maxAbsErrorOnGrid hpts s sApprox ht₀)

/-- Upper-bound characterization for `maxAbsErrorOnGrid`. -/
theorem maxAbsErrorOnGrid_le_iff {pts : Finset ℝ} (hpts : pts.Nonempty) (s sApprox : ℝ → ℝ)
    {C : ℝ} :
    maxAbsErrorOnGrid pts hpts s sApprox ≤ C ↔ ∀ t ∈ pts, absError s sApprox t ≤ C :=
  Finset.sup'_le_iff hpts (absError s sApprox)

/-- Zero characterization of `maxAbsErrorOnGrid`. -/
theorem maxAbsErrorOnGrid_eq_zero_iff (pts : Finset ℝ) (hpts : pts.Nonempty)
    (s sApprox : ℝ → ℝ) :
    maxAbsErrorOnGrid pts hpts s sApprox = 0 ↔ ∀ t ∈ pts, s t = sApprox t := by
  rw [maxAbsErrorOnGrid_def, sup'_eq_zero_iff hpts (absError_nonneg s sApprox)]
  simp only [absError_eq_zero_iff]

/-- Continuous uniform (`L^∞[0, 1]`) error `sup_{t ∈ [0, 1]} |s t - sApprox t|`. -/
@[expose] noncomputable def maxAbsErrorIcc (s sApprox : ℝ → ℝ) : ℝ :=
  sSup (absError s sApprox '' Set.Icc (0 : ℝ) 1)

/-- Unfolding equation for `maxAbsErrorIcc`. -/
theorem maxAbsErrorIcc_def (s sApprox : ℝ → ℝ) :
    maxAbsErrorIcc s sApprox = sSup (absError s sApprox '' Set.Icc (0 : ℝ) 1) := rfl

private theorem bddAbove_absError_image_Icc {s sApprox : ℝ → ℝ}
    (hs : ContinuousOn s (Set.Icc 0 1)) (hsApprox : ContinuousOn sApprox (Set.Icc 0 1)) :
    BddAbove (absError s sApprox '' Set.Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn (hs.sub hsApprox).abs).bddAbove

/-- Pointwise domination by `maxAbsErrorIcc` on `Set.Icc (0 : ℝ) 1` for continuous functions. -/
theorem absError_le_maxAbsErrorIcc {s sApprox : ℝ → ℝ}
    (hs : ContinuousOn s (Set.Icc 0 1)) (hsApprox : ContinuousOn sApprox (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    absError s sApprox t ≤ maxAbsErrorIcc s sApprox := by
  rw [maxAbsErrorIcc_def]
  exact le_csSup (bddAbove_absError_image_Icc hs hsApprox) ⟨t, ht, rfl⟩

/-- Nonnegativity of `maxAbsErrorIcc`. -/
theorem maxAbsErrorIcc_nonneg (s sApprox : ℝ → ℝ) : 0 ≤ maxAbsErrorIcc s sApprox := by
  rw [maxAbsErrorIcc_def]
  by_cases hbdd : BddAbove (absError s sApprox '' Set.Icc (0 : ℝ) 1)
  · exact le_trans (absError_nonneg s sApprox 0)
      (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Upper-bound characterization of `maxAbsErrorIcc` for continuous functions on `[0, 1]`. -/
theorem maxAbsErrorIcc_le_iff {s sApprox : ℝ → ℝ}
    (hs : ContinuousOn s (Set.Icc 0 1)) (hsApprox : ContinuousOn sApprox (Set.Icc 0 1))
    {C : ℝ} :
    maxAbsErrorIcc s sApprox ≤ C ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, absError s sApprox t ≤ C := by
  constructor
  · intro hC t ht; exact le_trans (absError_le_maxAbsErrorIcc hs hsApprox ht) hC
  · intro hC
    rw [maxAbsErrorIcc_def]
    refine csSup_le ⟨absError s sApprox 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro y ⟨t, ht, rfl⟩; exact hC t ht

/-- Zero characterization of `maxAbsErrorIcc` for continuous functions on `[0, 1]`. -/
theorem maxAbsErrorIcc_eq_zero_iff {s sApprox : ℝ → ℝ}
    (hs : ContinuousOn s (Set.Icc 0 1)) (hsApprox : ContinuousOn sApprox (Set.Icc 0 1)) :
    maxAbsErrorIcc s sApprox = 0 ↔ Set.EqOn s sApprox (Set.Icc (0 : ℝ) 1) := by
  constructor
  · intro hzero t ht
    have hle : absError s sApprox t ≤ 0 := by
      rw [← hzero]; exact absError_le_maxAbsErrorIcc hs hsApprox ht
    exact (absError_eq_zero_iff s sApprox t).mp (le_antisymm hle (absError_nonneg s sApprox t))
  · intro heq
    refine le_antisymm ?_ (maxAbsErrorIcc_nonneg s sApprox)
    rw [maxAbsErrorIcc_le_iff hs hsApprox]
    intro t ht; rw [(absError_eq_zero_iff s sApprox t).mpr (heq ht)]

/-- Grid error `maxAbsErrorOnGrid` on any nonempty `pts ⊆ [0, 1]` is bounded by `maxAbsErrorIcc`. -/
theorem maxAbsErrorOnGrid_le_maxAbsErrorIcc {pts : Finset ℝ} (hpts : pts.Nonempty)
    {s sApprox : ℝ → ℝ} (hs : ContinuousOn s (Set.Icc 0 1))
    (hsApprox : ContinuousOn sApprox (Set.Icc 0 1))
    (hsub : ∀ t ∈ pts, t ∈ Set.Icc (0 : ℝ) 1) :
    maxAbsErrorOnGrid pts hpts s sApprox ≤ maxAbsErrorIcc s sApprox := by
  rw [maxAbsErrorOnGrid_le_iff]
  intro t ht; exact absError_le_maxAbsErrorIcc hs hsApprox (hsub t ht)

/-- Pointwise singular-BVP residual error `|singularBVPOp α g sApprox t|`. -/
@[expose] noncomputable def resError (α : ℝ) (g : ℝ → ℝ → ℝ) (sApprox : ℝ → ℝ) (t : ℝ) : ℝ :=
  |singularBVPOp α g sApprox t|

/-- Pointwise evaluation of `resError`. -/
@[simp, grind =]
theorem resError_apply (α : ℝ) (g : ℝ → ℝ → ℝ) (sApprox : ℝ → ℝ) (t : ℝ) :
    resError α g sApprox t = |singularBVPOp α g sApprox t| := rfl

/-- Nonnegativity of `resError`. -/
theorem resError_nonneg (α : ℝ) (g : ℝ → ℝ → ℝ) (sApprox : ℝ → ℝ) (t : ℝ) :
    0 ≤ resError α g sApprox t := abs_nonneg _

/-- Zero characterization of `resError`. -/
theorem resError_eq_zero_iff (α : ℝ) (g : ℝ → ℝ → ℝ) (sApprox : ℝ → ℝ) (t : ℝ) :
    resError α g sApprox t = 0 ↔ singularBVPOp α g sApprox t = 0 := by
  rw [resError_apply, abs_eq_zero]

/-- Discrete maximum residual error `e^{max} = max_{t ∈ pts} |singularBVPOp α g sApprox t|` on
a nonempty finite grid `pts : Finset ℝ`. -/
@[expose] noncomputable def maxResErrorOnGrid (pts : Finset ℝ) (hpts : pts.Nonempty) (α : ℝ)
    (g : ℝ → ℝ → ℝ) (sApprox : ℝ → ℝ) : ℝ :=
  pts.sup' hpts (resError α g sApprox)

/-- Unfolding equation for `maxResErrorOnGrid`. -/
theorem maxResErrorOnGrid_def (pts : Finset ℝ) (hpts : pts.Nonempty) (α : ℝ)
    (g : ℝ → ℝ → ℝ) (sApprox : ℝ → ℝ) :
    maxResErrorOnGrid pts hpts α g sApprox = pts.sup' hpts (resError α g sApprox) := rfl

/-- Every grid point's residual error is bounded by `maxResErrorOnGrid`. -/
theorem le_maxResErrorOnGrid {pts : Finset ℝ} (hpts : pts.Nonempty) (α : ℝ)
    (g : ℝ → ℝ → ℝ) (sApprox : ℝ → ℝ) {t : ℝ} (ht : t ∈ pts) :
    resError α g sApprox t ≤ maxResErrorOnGrid pts hpts α g sApprox :=
  Finset.le_sup' (resError α g sApprox) ht

/-- Nonnegativity of `maxResErrorOnGrid`. -/
theorem maxResErrorOnGrid_nonneg (pts : Finset ℝ) (hpts : pts.Nonempty) (α : ℝ)
    (g : ℝ → ℝ → ℝ) (sApprox : ℝ → ℝ) :
    0 ≤ maxResErrorOnGrid pts hpts α g sApprox :=
  have ⟨t₀, ht₀⟩ := hpts
  le_trans (resError_nonneg α g sApprox t₀) (le_maxResErrorOnGrid hpts α g sApprox ht₀)

/-- Upper-bound characterization for `maxResErrorOnGrid`. -/
theorem maxResErrorOnGrid_le_iff {pts : Finset ℝ} (hpts : pts.Nonempty) (α : ℝ)
    (g : ℝ → ℝ → ℝ) (sApprox : ℝ → ℝ) {C : ℝ} :
    maxResErrorOnGrid pts hpts α g sApprox ≤ C ↔ ∀ t ∈ pts, resError α g sApprox t ≤ C :=
  Finset.sup'_le_iff hpts (resError α g sApprox)

/-- Zero characterization of `maxResErrorOnGrid`. -/
theorem maxResErrorOnGrid_eq_zero_iff (pts : Finset ℝ) (hpts : pts.Nonempty) (α : ℝ)
    (g : ℝ → ℝ → ℝ) (sApprox : ℝ → ℝ) :
    maxResErrorOnGrid pts hpts α g sApprox = 0 ↔
      ∀ t ∈ pts, singularBVPOp α g sApprox t = 0 := by
  rw [maxResErrorOnGrid_def, sup'_eq_zero_iff hpts (resError_nonneg α g sApprox)]
  simp only [resError_eq_zero_iff]

/-- Single iteration step of the Dirichlet SOTWQCM algorithm. -/
@[expose] def IsDirichletSOTWQCMStep (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₁ ζ₂ : ℝ) (k M : ℕ)
    (sPrev sNext : ℝ → ℝ) : Prop :=
  ∃ ρ : Fin (2 ^ (k - 1) * M) → ℝ,
    sNext = dirichletSOTWCandidate k M ζ₁ ζ₂ ρ ∧
      dirichletCollocationMatrix k M α g sPrev *ᵥ ρ =
        dirichletCollocationRHS k M α ζ₁ ζ₂ g sPrev

/-- Logical characterization of `IsDirichletSOTWQCMStep`. -/
@[simp, grind =]
theorem IsDirichletSOTWQCMStep_iff (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₁ ζ₂ : ℝ) (k M : ℕ)
    (sPrev sNext : ℝ → ℝ) :
    IsDirichletSOTWQCMStep α g ζ₁ ζ₂ k M sPrev sNext ↔
      ∃ ρ : Fin (2 ^ (k - 1) * M) → ℝ,
        sNext = dirichletSOTWCandidate k M ζ₁ ζ₂ ρ ∧
          dirichletCollocationMatrix k M α g sPrev *ᵥ ρ =
            dirichletCollocationRHS k M α ζ₁ ζ₂ g sPrev := Iff.rfl

/-- Iterative `ℕ`-indexed Dirichlet SOTWQCM sequence predicate. -/
@[expose] def IsDirichletSOTWQCMSeq (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₁ ζ₂ : ℝ) (k M : ℕ)
    (sSeq : ℕ → ℝ → ℝ) : Prop :=
  ∀ r : ℕ, IsDirichletSOTWQCMStep α g ζ₁ ζ₂ k M (sSeq r) (sSeq (r + 1))

/-- Logical characterization of `IsDirichletSOTWQCMSeq`. -/
@[simp, grind =]
theorem IsDirichletSOTWQCMSeq_iff (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₁ ζ₂ : ℝ) (k M : ℕ)
    (sSeq : ℕ → ℝ → ℝ) :
    IsDirichletSOTWQCMSeq α g ζ₁ ζ₂ k M sSeq ↔
      ∀ r : ℕ, IsDirichletSOTWQCMStep α g ζ₁ ζ₂ k M (sSeq r) (sSeq (r + 1)) := Iff.rfl

/-- Single iteration step of the mixed Neumann–Robin SOTWQCM algorithm. -/
@[expose] def IsRobinSOTWQCMStep (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₃ ζ₄ m_bc n_bc : ℝ) (k M : ℕ)
    (sPrev sNext : ℝ → ℝ) : Prop :=
  ∃ ρ : Fin (2 ^ (k - 1) * M) → ℝ,
    sNext = robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ ∧
      robinCollocationMatrix k M α m_bc n_bc g sPrev *ᵥ ρ =
        robinCollocationRHS k M α ζ₃ ζ₄ m_bc n_bc g sPrev

/-- Logical characterization of `IsRobinSOTWQCMStep`. -/
@[simp, grind =]
theorem IsRobinSOTWQCMStep_iff (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₃ ζ₄ m_bc n_bc : ℝ) (k M : ℕ)
    (sPrev sNext : ℝ → ℝ) :
    IsRobinSOTWQCMStep α g ζ₃ ζ₄ m_bc n_bc k M sPrev sNext ↔
      ∃ ρ : Fin (2 ^ (k - 1) * M) → ℝ,
        sNext = robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ ∧
          robinCollocationMatrix k M α m_bc n_bc g sPrev *ᵥ ρ =
            robinCollocationRHS k M α ζ₃ ζ₄ m_bc n_bc g sPrev := Iff.rfl

/-- Iterative `ℕ`-indexed mixed Neumann–Robin SOTWQCM sequence predicate. -/
@[expose] def IsRobinSOTWQCMSeq (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₃ ζ₄ m_bc n_bc : ℝ) (k M : ℕ)
    (sSeq : ℕ → ℝ → ℝ) : Prop :=
  ∀ r : ℕ, IsRobinSOTWQCMStep α g ζ₃ ζ₄ m_bc n_bc k M (sSeq r) (sSeq (r + 1))

/-- Logical characterization of `IsRobinSOTWQCMSeq`. -/
@[simp, grind =]
theorem IsRobinSOTWQCMSeq_iff (α : ℝ) (g : ℝ → ℝ → ℝ) (ζ₃ ζ₄ m_bc n_bc : ℝ) (k M : ℕ)
    (sSeq : ℕ → ℝ → ℝ) :
    IsRobinSOTWQCMSeq α g ζ₃ ζ₄ m_bc n_bc k M sSeq ↔
      ∀ r : ℕ, IsRobinSOTWQCMStep α g ζ₃ ζ₄ m_bc n_bc k M (sSeq r) (sSeq (r + 1)) := Iff.rfl

/-- Every Dirichlet SOTWQCM step produces a continuous function satisfying `sNext 0 = ζ₁` and
`sNext 1 = ζ₂`. -/
theorem isDirichletSOTWQCMStep_continuous_and_bc {α ζ₁ ζ₂ : ℝ} {g : ℝ → ℝ → ℝ} {k M : ℕ}
    {sPrev sNext : ℝ → ℝ} (hstep : IsDirichletSOTWQCMStep α g ζ₁ ζ₂ k M sPrev sNext) :
    Continuous sNext ∧ sNext 0 = ζ₁ ∧ sNext 1 = ζ₂ := by
  obtain ⟨ρ, rfl, _⟩ := (IsDirichletSOTWQCMStep_iff α g ζ₁ ζ₂ k M sPrev sNext).mp hstep
  exact ⟨continuous_dirichletSOTWCandidate k M ζ₁ ζ₂ ρ,
    dirichletSOTWCandidate_zero k M ζ₁ ζ₂ ρ, dirichletSOTWCandidate_one k M ζ₁ ζ₂ ρ⟩

/-- Every iterate `sSeq (r + 1)` of a Dirichlet SOTWQCM sequence is continuous and satisfies
`sSeq (r + 1) 0 = ζ₁` and `sSeq (r + 1) 1 = ζ₂`. -/
theorem isDirichletSOTWQCMSeq_continuous_and_bc {α ζ₁ ζ₂ : ℝ} {g : ℝ → ℝ → ℝ} {k M : ℕ}
    {sSeq : ℕ → ℝ → ℝ} (hseq : IsDirichletSOTWQCMSeq α g ζ₁ ζ₂ k M sSeq) (r : ℕ) :
    Continuous (sSeq (r + 1)) ∧ sSeq (r + 1) 0 = ζ₁ ∧ sSeq (r + 1) 1 = ζ₂ :=
  isDirichletSOTWQCMStep_continuous_and_bc
    ((IsDirichletSOTWQCMSeq_iff α g ζ₁ ζ₂ k M sSeq).mp hseq r)

/-- Every mixed Neumann–Robin SOTWQCM step with `m_bc ≠ 0` produces a continuous function
satisfying `deriv sNext 0 = ζ₃` and `m_bc * sNext 1 + n_bc * deriv sNext 1 = ζ₄`. -/
theorem isRobinSOTWQCMStep_continuous_and_bc {α ζ₃ ζ₄ m_bc n_bc : ℝ} (hm : m_bc ≠ 0)
    {g : ℝ → ℝ → ℝ} {k M : ℕ} {sPrev sNext : ℝ → ℝ}
    (hstep : IsRobinSOTWQCMStep α g ζ₃ ζ₄ m_bc n_bc k M sPrev sNext) :
    Continuous sNext ∧ deriv sNext 0 = ζ₃ ∧ m_bc * sNext 1 + n_bc * deriv sNext 1 = ζ₄ := by
  obtain ⟨ρ, rfl, _⟩ := (IsRobinSOTWQCMStep_iff α g ζ₃ ζ₄ m_bc n_bc k M sPrev sNext).mp hstep
  exact ⟨continuous_robinSOTWCandidate k M ζ₃ ζ₄ m_bc n_bc ρ,
    deriv_robinSOTWCandidate_zero k M ζ₃ ζ₄ m_bc n_bc ρ,
    robinSOTWCandidate_bc_one k M ζ₃ ζ₄ hm n_bc ρ⟩

/-- Every iterate `sSeq (r + 1)` of a mixed Neumann–Robin SOTWQCM sequence with `m_bc ≠ 0` is
continuous and satisfies both boundary conditions. -/
theorem isRobinSOTWQCMSeq_continuous_and_bc {α ζ₃ ζ₄ m_bc n_bc : ℝ} (hm : m_bc ≠ 0)
    {g : ℝ → ℝ → ℝ} {k M : ℕ} {sSeq : ℕ → ℝ → ℝ}
    (hseq : IsRobinSOTWQCMSeq α g ζ₃ ζ₄ m_bc n_bc k M sSeq) (r : ℕ) :
    Continuous (sSeq (r + 1)) ∧ deriv (sSeq (r + 1)) 0 = ζ₃ ∧
      m_bc * sSeq (r + 1) 1 + n_bc * deriv (sSeq (r + 1)) 1 = ζ₄ :=
  isRobinSOTWQCMStep_continuous_and_bc hm
    ((IsRobinSOTWQCMSeq_iff α g ζ₃ ζ₄ m_bc n_bc k M sSeq).mp hseq r)

private theorem maxResErrorOnGrid_le_of_pointwise {α K : ℝ} {g : ℝ → ℝ → ℝ} {k M : ℕ}
    (hM : 1 ≤ M) (hK0 : 0 ≤ K) {sPrev sNext : ℝ → ℝ}
    (hpt : ∀ l : Fin (2 ^ (k - 1) * M),
      resError α g sNext (collocationNode k M l) ≤
        (1 / 2) * K * (sNext (collocationNode k M l) - sPrev (collocationNode k M l)) ^ 2) :
    maxResErrorOnGrid (collocationFinset k M) (collocationFinset_nonempty hM) α g sNext ≤
      (1 / 2) * K * (maxAbsErrorOnGrid (collocationFinset k M) (collocationFinset_nonempty hM)
        sNext sPrev) ^ 2 := by
  rw [maxResErrorOnGrid_le_iff]
  intro t ht
  obtain ⟨l, rfl⟩ := (mem_collocationFinset_iff k M t).mp ht
  have herr_le : |sNext (collocationNode k M l) - sPrev (collocationNode k M l)| ≤
      maxAbsErrorOnGrid (collocationFinset k M) (collocationFinset_nonempty hM) sNext sPrev :=
    le_maxAbsErrorOnGrid (collocationFinset_nonempty hM) sNext sPrev
      (collocationNode_mem_collocationFinset k M l)
  have hsq : (sNext (collocationNode k M l) - sPrev (collocationNode k M l)) ^ 2 ≤
      (maxAbsErrorOnGrid (collocationFinset k M) (collocationFinset_nonempty hM)
        sNext sPrev) ^ 2 := by
    rw [← sq_abs (sNext (collocationNode k M l) - sPrev (collocationNode k M l))]
    exact pow_le_pow_left₀ (abs_nonneg _) herr_le 2
  exact le_trans (hpt l) (mul_le_mul_of_nonneg_left hsq (by positivity))

/-- Pointwise quadratic collocation residual bound for a Dirichlet SOTWQCM step. -/
theorem resError_collocationNode_le_of_dirichletSOTWQCMStep {α ζ₁ ζ₂ K : ℝ} {g : ℝ → ℝ → ℝ}
    {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hg_s : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (g t))
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : ℝ, |iteratedDeriv 2 (g t) u| ≤ K)
    {sPrev sNext : ℝ → ℝ} (hstep : IsDirichletSOTWQCMStep α g ζ₁ ζ₂ k M sPrev sNext)
    (l : Fin (2 ^ (k - 1) * M)) :
    resError α g sNext (collocationNode k M l) ≤
      (1 / 2) * K * (sNext (collocationNode k M l) - sPrev (collocationNode k M l)) ^ 2 := by
  obtain ⟨ρ, rfl, hsol⟩ := (IsDirichletSOTWQCMStep_iff α g ζ₁ ζ₂ k M sPrev sNext).mp hstep
  have hres0 : dirichletCollocationResidual k M α ζ₁ ζ₂ g sPrev ρ = 0 :=
    (dirichletCollocationResidual_eq_zero_iff hk hM α ζ₁ ζ₂ g sPrev ρ).mpr hsol
  have hode := (quasilinearBVPOp_eq_zero_iff α g sPrev _ (collocationNode k M l)).mp
    (congrFun hres0 l)
  have ht : collocationNode k M l ∈ Set.Icc (0 : ℝ) 1 := collocationNode_mem_Icc hk hM l
  rw [resError_apply]
  exact abs_singularBVPOp_le_of_quasilinearStep α (hg_s _ ht) hode fun u _ ↦ hK _ ht u

/-- Grid quadratic collocation residual bound for a Dirichlet SOTWQCM sequence. -/
theorem maxResErrorOnGrid_le_of_dirichletSOTWQCMSeq {α ζ₁ ζ₂ K : ℝ} {g : ℝ → ℝ → ℝ}
    {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hg_s : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (g t))
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : ℝ, |iteratedDeriv 2 (g t) u| ≤ K)
    {sSeq : ℕ → ℝ → ℝ} (hseq : IsDirichletSOTWQCMSeq α g ζ₁ ζ₂ k M sSeq) (r : ℕ) :
    maxResErrorOnGrid (collocationFinset k M) (collocationFinset_nonempty hM) α g
        (sSeq (r + 1)) ≤
      (1 / 2) * K * (maxAbsErrorOnGrid (collocationFinset k M) (collocationFinset_nonempty hM)
        (sSeq (r + 1)) (sSeq r)) ^ 2 :=
  maxResErrorOnGrid_le_of_pointwise hM
    (le_trans (abs_nonneg _) (hK 0 ⟨le_rfl, zero_le_one⟩ 0))
    (resError_collocationNode_le_of_dirichletSOTWQCMStep hk hM hg_s hK
      ((IsDirichletSOTWQCMSeq_iff α g ζ₁ ζ₂ k M sSeq).mp hseq r))

/-- Pointwise quadratic collocation residual bound for a mixed Neumann–Robin SOTWQCM step. -/
theorem resError_collocationNode_le_of_robinSOTWQCMStep {α ζ₃ ζ₄ m_bc n_bc K : ℝ}
    {g : ℝ → ℝ → ℝ} {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hg_s : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (g t))
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : ℝ, |iteratedDeriv 2 (g t) u| ≤ K)
    {sPrev sNext : ℝ → ℝ}
    (hstep : IsRobinSOTWQCMStep α g ζ₃ ζ₄ m_bc n_bc k M sPrev sNext)
    (l : Fin (2 ^ (k - 1) * M)) :
    resError α g sNext (collocationNode k M l) ≤
      (1 / 2) * K * (sNext (collocationNode k M l) - sPrev (collocationNode k M l)) ^ 2 := by
  obtain ⟨ρ, rfl, hsol⟩ := (IsRobinSOTWQCMStep_iff α g ζ₃ ζ₄ m_bc n_bc k M sPrev sNext).mp hstep
  have hres0 : robinCollocationResidual k M α ζ₃ ζ₄ m_bc n_bc g sPrev ρ = 0 :=
    (robinCollocationResidual_eq_zero_iff hk hM α ζ₃ ζ₄ m_bc n_bc g sPrev ρ).mpr hsol
  have hode := (quasilinearBVPOp_eq_zero_iff α g sPrev _ (collocationNode k M l)).mp
    (congrFun hres0 l)
  have ht : collocationNode k M l ∈ Set.Icc (0 : ℝ) 1 := collocationNode_mem_Icc hk hM l
  rw [resError_apply]
  exact abs_singularBVPOp_le_of_quasilinearStep α (hg_s _ ht) hode fun u _ ↦ hK _ ht u

/-- Grid quadratic collocation residual bound for a mixed Neumann–Robin SOTWQCM sequence. -/
theorem maxResErrorOnGrid_le_of_robinSOTWQCMSeq {α ζ₃ ζ₄ m_bc n_bc K : ℝ} {g : ℝ → ℝ → ℝ}
    {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (hg_s : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 2 (g t))
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u : ℝ, |iteratedDeriv 2 (g t) u| ≤ K)
    {sSeq : ℕ → ℝ → ℝ} (hseq : IsRobinSOTWQCMSeq α g ζ₃ ζ₄ m_bc n_bc k M sSeq) (r : ℕ) :
    maxResErrorOnGrid (collocationFinset k M) (collocationFinset_nonempty hM) α g
        (sSeq (r + 1)) ≤
      (1 / 2) * K * (maxAbsErrorOnGrid (collocationFinset k M) (collocationFinset_nonempty hM)
        (sSeq (r + 1)) (sSeq r)) ^ 2 :=
  maxResErrorOnGrid_le_of_pointwise hM
    (le_trans (abs_nonneg _) (hK 0 ⟨le_rfl, zero_le_one⟩ 0))
    (resError_collocationNode_le_of_robinSOTWQCMStep hk hM hg_s hK
      ((IsRobinSOTWQCMSeq_iff α g ζ₃ ζ₄ m_bc n_bc k M sSeq).mp hseq r))

/-! ### Concrete Non-Vacuity and Exact Recovery Benchmark -/

private theorem sum_fin_one_one {f : Fin (2 ^ (1 - 1) * 1) → ℝ} : (∑ i, f i) = f 0 := by
  have huniv : (Finset.univ : Finset (Fin (2 ^ (1 - 1) * 1))) = {0} := by
    ext i; simp [Fin.ext_iff]
  rw [huniv, Finset.sum_singleton]

private theorem sotwInt1_one_one_zero_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sotwInt1 1 1 0 t = t := by
  rw [sotwInt1_def]
  have hae : ∀ᵐ τ ∂MeasureTheory.volume, τ ∈ Set.uIoc 0 t → sotwWavelet 1 1 0 τ = 1 := by
    filter_upwards [ae_ne_one] with τ hτ1 hτ
    rw [Set.uIoc_of_le ht.1] at hτ
    have hmem : τ ∈ Set.Ico (((↑(1 : ℕ) : ℝ) - 1) / (2 : ℝ) ^ (1 - 1))
        ((↑(1 : ℕ) : ℝ) / (2 : ℝ) ^ (1 - 1)) := by
      norm_num; exact ⟨le_of_lt hτ.1, lt_of_le_of_ne (hτ.2.trans ht.2) hτ1⟩
    rw [sotwWavelet_of_mem_Ico hmem, normTribonacciPoly_zero]; norm_num
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]; ring

private theorem sotwInt2_one_one_zero_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sotwInt2 1 1 0 t = t ^ 2 / 2 := by
  rw [sotwInt2_def]
  have heq : Set.EqOn (sotwInt1 1 1 0) (fun τ ↦ τ) (Set.uIcc 0 t) := by
    intro τ hτ
    rw [Set.uIcc_of_le ht.1] at hτ
    exact sotwInt1_one_one_zero_eq ⟨hτ.1, hτ.2.trans ht.2⟩
  rw [intervalIntegral.integral_congr heq, integral_id]; ring

private theorem sotwBasisInt1_one_one_zero_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sotwBasisInt1 1 1 0 t = t := by
  have hi : (0 : Fin (2 ^ (1 - 1) * 1)) = finProdFinEquiv (0, 0) := by ext; simp
  rw [hi, sotwBasisInt1_finProdFinEquiv]; exact sotwInt1_one_one_zero_eq ht

private theorem sotwBasisInt2_one_one_zero_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sotwBasisInt2 1 1 0 t = t ^ 2 / 2 := by
  have hi : (0 : Fin (2 ^ (1 - 1) * 1)) = finProdFinEquiv (0, 0) := by ext; simp
  rw [hi, sotwBasisInt2_finProdFinEquiv]; exact sotwInt2_one_one_zero_eq ht

private theorem sotwBasisVec_one_one_half : sotwBasisVec 1 1 0 (1 / 2) = 1 := by
  have hi : (0 : Fin (2 ^ (1 - 1) * 1)) = finProdFinEquiv (0, 0) := by ext; simp
  rw [hi, sotwBasisVec_finProdFinEquiv, sotwWavelet_of_mem_Ico (by norm_num)]
  simp only [Fin.val_zero, normTribonacciPoly_zero]; norm_num

private theorem collocationNode_one_one_zero : collocationNode 1 1 0 = 1 / 2 := by
  rw [collocationNode_apply]; norm_num

/-- Exact pointwise recovery on `[0, 1]` of `s(t) = 1 - t ^ 2` by
`dirichletSOTWCandidate 1 1 1 0 (fun _ ↦ -2)`. -/
theorem dirichletSOTWCandidate_one_one_eqOn_one_sub_sq :
    Set.EqOn (dirichletSOTWCandidate 1 1 1 0 (fun _ ↦ -2)) (fun t ↦ 1 - t ^ 2)
      (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  rw [dirichletSOTWCandidate_def, dirichletBoundaryTerm_def, sum_fin_one_one, sum_fin_one_one,
    sotwBasisInt2_one_one_zero_eq ⟨zero_le_one, le_rfl⟩, sotwBasisInt2_one_one_zero_eq ht]
  ring

/-- The vector `ρ = fun _ ↦ -2` solves the `1 × 1` Dirichlet collocation linear system at
`k = 1, M = 1` for `g _ _ = 2 * (1 + α)` around any initial guess `sPrev`. -/
theorem dirichletCollocationMatrix_one_one_mulVec_one_sub_sq (α : ℝ) (sPrev : ℝ → ℝ) :
    dirichletCollocationMatrix 1 1 α (fun _ _ ↦ 2 * (1 + α)) sPrev *ᵥ
        (fun _ : Fin (2 ^ (1 - 1) * 1) ↦ (-2 : ℝ)) =
      dirichletCollocationRHS 1 1 α 1 0 (fun _ _ ↦ 2 * (1 + α)) sPrev := by
  ext l
  have hl : l = 0 := Fin.ext (by omega)
  subst hl
  have h1 : sotwBasisInt1 1 1 0 (1 / 2) = 1 / 2 :=
    sotwBasisInt1_one_one_zero_eq ⟨by norm_num, by norm_num⟩
  have h2 : sotwBasisInt2 1 1 0 1 = 1 / 2 := by
    rw [sotwBasisInt2_one_one_zero_eq ⟨zero_le_one, le_rfl⟩]; norm_num
  have hderiv : deriv (fun _ : ℝ ↦ 2 * (1 + α)) (sPrev (1 / 2)) = 0 := by simp
  simp only [Matrix.mulVec, dotProduct, dirichletCollocationMatrix_apply,
    dirichletCollocationRHS_apply]
  rw [sum_fin_one_one, collocationNode_one_one_zero, sotwBasisVec_one_one_half, h1, h2, hderiv]
  ring

/-- Concrete non-vacuity and exact recovery theorem for the Dirichlet SOTWQCM scheme on the
singular BVP benchmark `s(t) = 1 - t ^ 2` at `k = 1, M = 1`. -/
theorem exact_recovery_dirichlet_one_sub_sq (α : ℝ) (sPrev : ℝ → ℝ) :
    let g : ℝ → ℝ → ℝ := fun _ _ ↦ 2 * (1 + α)
    let sApprox := dirichletSOTWCandidate 1 1 1 0 (fun _ ↦ -2)
    IsDirichletSingularBVPSol α g 1 0 (fun t ↦ 1 - t ^ 2) ∧
      IsDirichletSOTWQCMStep α g 1 0 1 1 sPrev sApprox ∧
      Set.EqOn sApprox (fun t ↦ 1 - t ^ 2) (Set.Icc (0 : ℝ) 1) ∧
      maxAbsErrorIcc (fun t ↦ 1 - t ^ 2) sApprox = 0 ∧
      maxResErrorOnGrid (collocationFinset 1 1) (collocationFinset_nonempty le_rfl) α g
        sApprox = 0 := by
  refine ⟨isDirichletSingularBVPSol_one_sub_sq α,
    ⟨fun _ ↦ -2, rfl, dirichletCollocationMatrix_one_one_mulVec_one_sub_sq α sPrev⟩,
    dirichletSOTWCandidate_one_one_eqOn_one_sub_sq, ?_, ?_⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦ 1 - t ^ 2) (Set.Icc 0 1) :=
      (continuous_const.sub (continuous_pow 2)).continuousOn
    rw [maxAbsErrorIcc_eq_zero_iff hcont (continuousOn_dirichletSOTWCandidate 1 1 1 0 _)]
    exact dirichletSOTWCandidate_one_one_eqOn_one_sub_sq.symm
  · rw [maxResErrorOnGrid_eq_zero_iff]
    intro t ht
    obtain ⟨l, rfl⟩ := (mem_collocationFinset_iff 1 1 t).mp ht
    have hl : l = 0 := Fin.ext (by omega)
    subst hl
    have hderiv1 : deriv (dirichletSOTWCandidate 1 1 1 0 (fun _ ↦ -2)) (1 / 2) = -1 := by
      rw [deriv_dirichletSOTWCandidate, sum_fin_one_one, sum_fin_one_one,
        sotwBasisInt2_one_one_zero_eq ⟨zero_le_one, le_rfl⟩,
        sotwBasisInt1_one_one_zero_eq ⟨by norm_num, by norm_num⟩]; ring
    have hderiv2 :
        iteratedDeriv 2 (dirichletSOTWCandidate 1 1 1 0 (fun _ ↦ -2)) (1 / 2) = -2 := by
      rw [← collocationNode_one_one_zero,
        iteratedDeriv_two_dirichletSOTWCandidate_collocationNode le_rfl le_rfl,
        sum_fin_one_one, collocationNode_one_one_zero, sotwBasisVec_one_one_half]; ring
    rw [singularBVPOp_apply, collocationNode_one_one_zero, hderiv1, hderiv2]; ring

/-- Concrete non-vacuity and exact recovery theorem for the mixed Neumann–Robin SOTWQCM scheme on
the benchmark `s(t) = 1 - t ^ 2` with `m_bc ≠ 0` at `k = 1, M = 1`. -/
theorem exact_recovery_robin_one_sub_sq (α : ℝ) {m_bc : ℝ} (hm : m_bc ≠ 0) (n_bc : ℝ)
    (sPrev : ℝ → ℝ) :
    let g : ℝ → ℝ → ℝ := fun _ _ ↦ 2 * (1 + α)
    let sApprox := robinSOTWCandidate 1 1 0 (-2 * n_bc) m_bc n_bc (fun _ ↦ -2)
    IsRobinSOTWQCMStep α g 0 (-2 * n_bc) m_bc n_bc 1 1 sPrev sApprox ∧
      Set.EqOn sApprox (fun t ↦ 1 - t ^ 2) (Set.Icc (0 : ℝ) 1) ∧
      maxAbsErrorIcc (fun t ↦ 1 - t ^ 2) sApprox = 0 ∧
      maxResErrorOnGrid (collocationFinset 1 1) (collocationFinset_nonempty le_rfl) α g
        sApprox = 0 := by
  have heq_on : Set.EqOn (robinSOTWCandidate 1 1 0 (-2 * n_bc) m_bc n_bc (fun _ ↦ -2))
      (fun t ↦ 1 - t ^ 2) (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    rw [robinSOTWCandidate_def, robinBoundaryTerm_def, sum_fin_one_one, sum_fin_one_one,
      sotwBasisInt2_one_one_zero_eq ⟨zero_le_one, le_rfl⟩,
      sotwBasisInt1_one_one_zero_eq ⟨zero_le_one, le_rfl⟩, sotwBasisInt2_one_one_zero_eq ht]
    field_simp [hm]; ring
  have hsys : robinCollocationMatrix 1 1 α m_bc n_bc (fun _ _ ↦ 2 * (1 + α)) sPrev *ᵥ
      (fun _ : Fin (2 ^ (1 - 1) * 1) ↦ (-2 : ℝ)) =
      robinCollocationRHS 1 1 α 0 (-2 * n_bc) m_bc n_bc (fun _ _ ↦ 2 * (1 + α)) sPrev := by
    ext l
    have hl : l = 0 := Fin.ext (by omega)
    subst hl
    have h1 : sotwBasisInt1 1 1 0 (1 / 2) = 1 / 2 :=
      sotwBasisInt1_one_one_zero_eq ⟨by norm_num, by norm_num⟩
    have hderiv : deriv (fun _ : ℝ ↦ 2 * (1 + α)) (sPrev (1 / 2)) = 0 := by simp
    simp only [Matrix.mulVec, dotProduct, robinCollocationMatrix_apply, robinCollocationRHS_apply]
    rw [sum_fin_one_one, collocationNode_one_one_zero, sotwBasisVec_one_one_half, h1, hderiv]
    ring
  refine ⟨⟨fun _ ↦ -2, rfl, hsys⟩, heq_on, ?_, ?_⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦ 1 - t ^ 2) (Set.Icc 0 1) :=
      (continuous_const.sub (continuous_pow 2)).continuousOn
    rw [maxAbsErrorIcc_eq_zero_iff hcont
      (continuousOn_robinSOTWCandidate 1 1 0 (-2 * n_bc) m_bc n_bc _)]
    exact heq_on.symm
  · rw [maxResErrorOnGrid_eq_zero_iff]
    intro t ht
    obtain ⟨l, rfl⟩ := (mem_collocationFinset_iff 1 1 t).mp ht
    have hl : l = 0 := Fin.ext (by omega)
    subst hl
    have hderiv1 : deriv (robinSOTWCandidate 1 1 0 (-2 * n_bc) m_bc n_bc (fun _ ↦ -2))
        (1 / 2) = -1 := by
      rw [deriv_robinSOTWCandidate, sum_fin_one_one,
        sotwBasisInt1_one_one_zero_eq ⟨by norm_num, by norm_num⟩]; ring
    have hderiv2 : iteratedDeriv 2
        (robinSOTWCandidate 1 1 0 (-2 * n_bc) m_bc n_bc (fun _ ↦ -2)) (1 / 2) = -2 := by
      rw [← collocationNode_one_one_zero,
        iteratedDeriv_two_robinSOTWCandidate_collocationNode le_rfl le_rfl,
        sum_fin_one_one, collocationNode_one_one_zero, sotwBasisVec_one_one_half]; ring
    rw [singularBVPOp_apply, collocationNode_one_one_zero, hderiv1, hderiv2]; ring

end Papers.arxiv_2506_14814
