module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Liu, "Descent sets of cyclic
   permutations in types B and D", arXiv:2508.02432, https://arxiv.org/abs/2508.02432. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MgfConvergence
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import «Papers».arxiv_2508_02432.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Colored Eulerian Polynomials, Uniform Finite Measures, and Discrete-Uniform Sum CLTs

This module develops the generating-function and central-limit-theorem machinery parameterized by a
color multiplicity $r \ge 1$ underlying both Section 2.2 (`\label{sec:background2}`, at $r = 2$ for
$B_n$) and Appendix B (`\label{appendix:B}`, for general colored permutation groups $S_{n, r}$) of
Kevin Liu, *Descent sets of cyclic permutations in types B and D* (`arXiv:2508.02432`):

1. **Uniform probability measures on finite sets and types**: `uniformFinsetMeasure` and
   `uniformTypeMeasure`, with expectation, variance, pushforward, and generating-polynomial bridges
   to `ProbabilityTheory.polyProbMeasure`, `ProbabilityTheory.polyMean`, and
   `ProbabilityTheory.polyVariance`.
2. **Colored Eulerian polynomials $A_{n, r}(X)$ (`coloredEulerianPoly`)**: polynomial recurrence,
   nonnegative coefficients, exact evaluation $r^n n!$ at $X = 1$, exact mean and variance for all
   $r \ge 1$, real-rootedness (`Polynomial.Splits`) via Rolle's theorem on rational functions, and
   asymptotic normality via Harper's real-rooted polynomial central limit theorem.
3. **Discrete-uniform sum central limit theorem (`r ≥ 1`)**: exact mean, exact variance, and
   standardized Gaussian convergence in distribution on $\prod_{k < n} \mathrm{Fin}(r(k + 1))$ via
   Lyapunov's fourth-moment central limit theorem.

## Main declarations

- `Papers.«arxiv-2508.02432».uniformFinsetMeasure`,
  `Papers.«arxiv-2508.02432».uniformTypeMeasure`: uniform probability measures on finite sets and
  finite types, with integral, variance, and generating-polynomial law bridges.
- `Papers.«arxiv-2508.02432».coloredEulerianPoly`,
  `Papers.«arxiv-2508.02432».coloredEulerianPoly_splits`,
  `Papers.«arxiv-2508.02432».tendstoInDistribution_coloredEulerianPoly`: $r$-colored Eulerian
  polynomials, exact cumulants, real-rootedness, and Gaussian central limit theorem.
- `Papers.«arxiv-2508.02432».tendstoInDistribution_sum_uniformBlock`: Lyapunov central limit theorem
  for sums of independent discrete uniform variables on $\{0, \dots, r(k + 1) - 1\}$.

## Source correspondence

- `main.tex` (`arXiv:2508.02432`):
  - Section 2.2 (`\label{sec:background2}`), lines 208, 246–260 (`\label{thm:CM}`,
    `\label{thm:CM2}`).
  - Appendix B (`\label{appendix:B}`), lines 1270–1274 (`\label{thm:coloredCLT}`).
-/

public section

namespace Papers.arxiv_2508_02432

open Filter MeasureTheory Polynomial ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Discrete Measurable Space on Signed Permutations and Uniform Finite Measures -/

/-- Discrete measurable space structure on `SignedPerm n` scoped to `Papers.«arxiv-2508.02432»`. -/
@[instance_reducible]
scoped instance instMeasurableSpaceSignedPerm (n : ℕ) : MeasurableSpace (SignedPerm n) := ⊤

/-- Every subset of `SignedPerm n` is measurable under `instMeasurableSpaceSignedPerm`. -/
scoped instance instDiscreteMeasurableSpaceSignedPerm (n : ℕ) :
    DiscreteMeasurableSpace (SignedPerm n) := ⟨fun _ ↦ trivial⟩

section UniformMeasures

/-- Uniform measure on a finite set `S : Finset α`, assigning mass `(|S|)⁻¹` to each element of `S`
(and returning the zero measure when `S` is empty). -/
noncomputable def uniformFinsetMeasure {α : Type*} [MeasurableSpace α] (S : Finset α) :
    Measure α :=
  (S.card : ℝ≥0∞)⁻¹ • ∑ x ∈ S, Measure.dirac x

lemma uniformFinsetMeasure_def {α : Type*} [MeasurableSpace α] (S : Finset α) :
    uniformFinsetMeasure S = (S.card : ℝ≥0∞)⁻¹ • ∑ x ∈ S, Measure.dirac x := by rfl

/-- Uniform probability measure on a finite type `α` (`uniformFinsetMeasure Finset.univ`). -/
noncomputable def uniformTypeMeasure (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  uniformFinsetMeasure (Finset.univ : Finset α)

lemma uniformTypeMeasure_def (α : Type*) [Fintype α] [MeasurableSpace α] :
    uniformTypeMeasure α = uniformFinsetMeasure (Finset.univ : Finset α) := by rfl

/-- When `S : Finset α` is nonempty, `uniformFinsetMeasure S` is a probability measure. -/
theorem isProbabilityMeasure_uniformFinsetMeasure {α : Type*} [MeasurableSpace α] {S : Finset α}
    (hS : S.Nonempty) : IsProbabilityMeasure (uniformFinsetMeasure S) := by
  refine ⟨?_⟩
  rw [uniformFinsetMeasure_def, _root_.smul_apply, _root_.sum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- On any nonempty finite type `α`, `uniformTypeMeasure α` is a probability measure. -/
instance instIsProbabilityMeasureUniformTypeMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] : IsProbabilityMeasure (uniformTypeMeasure α) :=
  isProbabilityMeasure_uniformFinsetMeasure Finset.univ_nonempty

/-- Even when `S` may be empty, `uniformFinsetMeasure S` is always a finite measure. -/
instance instIsFiniteMeasureUniformFinsetMeasure {α : Type*} [MeasurableSpace α] (S : Finset α) :
    IsFiniteMeasure (uniformFinsetMeasure S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [uniformFinsetMeasure_def, Finset.sum_empty, smul_zero]; infer_instance
  · have := isProbabilityMeasure_uniformFinsetMeasure hS; infer_instance

/-- `uniformTypeMeasure α` is always a finite measure. -/
instance instIsFiniteMeasureUniformTypeMeasure (α : Type*) [Fintype α] [MeasurableSpace α] :
    IsFiniteMeasure (uniformTypeMeasure α) := by
  rw [uniformTypeMeasure_def]; infer_instance

/-- Real measure of a measurable set `A` under `uniformFinsetMeasure S`. -/
theorem uniformFinsetMeasure_real_apply {α : Type*} [MeasurableSpace α] (S : Finset α)
    {A : Set α} (hA : MeasurableSet A) [DecidablePred (· ∈ A)] :
    (uniformFinsetMeasure S).real A = ((S.filter (· ∈ A)).card : ℝ) / (S.card : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [uniformFinsetMeasure_def]
  · rw [measureReal_def, uniformFinsetMeasure_def, _root_.smul_apply, _root_.sum_apply]
    simp only [Measure.dirac_apply' _ hA, smul_eq_mul]
    have hsum : (∑ x ∈ S, A.indicator (1 : α → ℝ≥0∞) x) = ((S.filter (· ∈ A)).card : ℝ≥0∞) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ A <;> simp [hx]
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, inv_mul_eq_div]

/-- Singleton mass under `uniformFinsetMeasure S`. -/
theorem uniformFinsetMeasure_real_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (S : Finset α) (a : α) :
    (uniformFinsetMeasure S).real {a} = if a ∈ S then 1 / (S.card : ℝ) else 0 := by
  rw [uniformFinsetMeasure_real_apply S (measurableSet_singleton a)]
  have hfilt : S.filter (· ∈ ({a} : Set α)) = if a ∈ S then {a} else ∅ := by
    by_cases ha : a ∈ S
    · rw [ite_eq_left ha]
      ext x; simp only [Finset.mem_filter, Set.mem_singleton_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ ha, h⟩⟩
    · rw [ite_eq_right ha]
      ext x; simp only [Finset.mem_filter, Set.mem_singleton_iff, Finset.notMem_empty, iff_false]
      rintro ⟨hxS, rfl⟩; exact ha hxS
  rw [hfilt]
  split_ifs <;> simp

/-- Singleton mass under `uniformTypeMeasure α`. -/
theorem uniformTypeMeasure_real_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) :
    (uniformTypeMeasure α).real {a} = 1 / (Fintype.card α : ℝ) := by
  classical
  rw [uniformTypeMeasure_def, uniformFinsetMeasure_real_singleton,
    ite_eq_left (Finset.mem_univ a), Finset.card_univ]

/-- Expectation of `f : α → ℝ` under `uniformFinsetMeasure S` equals `(∑ x ∈ S, f x) / |S|`. -/
theorem integral_uniformFinsetMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) (f : α → ℝ) :
    ∫ x, f x ∂(uniformFinsetMeasure S) = (∑ x ∈ S, f x) / (S.card : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [uniformFinsetMeasure_def]
  · rw [uniformFinsetMeasure_def, integral_smul_measure,
      integral_finsetSum_measure (fun x _ ↦ integrable_dirac (by simp))]
    simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      inv_mul_eq_div]

/-- Expectation of `f : α → ℝ` under `uniformTypeMeasure α` equals `(∑ x, f x) / |α|`. -/
theorem integral_uniformTypeMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ x, f x ∂(uniformTypeMeasure α) = (∑ x : α, f x) / (Fintype.card α : ℝ) := by
  rw [uniformTypeMeasure_def, integral_uniformFinsetMeasure, Finset.card_univ]

/-- Variance of `f : α → ℝ` under `uniformFinsetMeasure S` (`S.Nonempty`) in second-moment form. -/
theorem variance_uniformFinsetMeasure_eq_sub {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {S : Finset α} (hS : S.Nonempty) (f : α → ℝ) :
    variance f (uniformFinsetMeasure S) =
      (∑ x ∈ S, f x ^ 2) / (S.card : ℝ) - ((∑ x ∈ S, f x) / (S.card : ℝ)) ^ 2 := by
  have : IsProbabilityMeasure (uniformFinsetMeasure S) :=
    isProbabilityMeasure_uniformFinsetMeasure hS
  have hmem : MemLp f 2 (uniformFinsetMeasure S) := by
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ S, ‖f x‖ ≤ M :=
      ⟨∑ y ∈ S, ‖f y‖, fun x hx ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hx⟩
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable M ?_
    rw [ae_iff, show {x : α | ¬ ‖f x‖ ≤ M} = {x : α | M < ‖f x‖} by ext; simp [not_le]]
    rw [← MeasureTheory.ofReal_measureReal,
      uniformFinsetMeasure_real_apply S MeasurableSet.of_discrete]
    have hempty : S.filter (fun x ↦ x ∈ {y : α | M < ‖f y‖}) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxS, hlt⟩ := Finset.mem_filter.mp hx
      exact not_lt_of_ge (hM x hxS) hlt
    rw [hempty]; simp
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply, integral_uniformFinsetMeasure]

/-- Variance of `f : α → ℝ` under `uniformTypeMeasure α` (`[Nonempty α]`) in second-moment form. -/
theorem variance_uniformTypeMeasure_eq_sub {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (f : α → ℝ) :
    variance f (uniformTypeMeasure α) =
      (∑ x : α, f x ^ 2) / (Fintype.card α : ℝ) -
        ((∑ x : α, f x) / (Fintype.card α : ℝ)) ^ 2 := by
  rw [uniformTypeMeasure_def, variance_uniformFinsetMeasure_eq_sub Finset.univ_nonempty,
    Finset.card_univ]

/-- Two finite measures on a countable discrete measurable space are equal if they assign the same
real mass to every singleton. -/
theorem measure_eq_of_forall_real_singleton {α : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : α, μ.real {x} = ν.real {x}) : μ = ν := by
  ext A _
  rw [← Measure.tsum_indicator_apply_singleton μ A MeasurableSet.of_discrete,
    ← Measure.tsum_indicator_apply_singleton ν A MeasurableSet.of_discrete]
  congr 1 with x
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx]
    rw [← MeasureTheory.ofReal_measureReal (μ := μ), ← MeasureTheory.ofReal_measureReal (μ := ν),
      h x]
  · simp [Set.indicator_of_notMem hx]

/-- Pushforward of `uniformTypeMeasure α` along an equivalence `e : α ≃ β` is
`uniformTypeMeasure β`. -/
theorem map_uniformTypeMeasure_equiv {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (e : α ≃ β) :
    (uniformTypeMeasure α).map e = uniformTypeMeasure β := by
  classical
  apply measure_eq_of_forall_real_singleton
  intro b
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    uniformTypeMeasure_def, uniformFinsetMeasure_real_apply _ MeasurableSet.of_discrete,
    Finset.card_univ, Fintype.card_congr e, uniformTypeMeasure_real_singleton]
  have hfilt : (Finset.univ : Finset α).filter (fun a ↦ a ∈ e ⁻¹' {b}) = {e.symm b} := by
    ext a; simp [e.eq_symm_apply]
  rw [hfilt]; simp

/-! ### Generating-Polynomial Law and Moment Bridges for Finite Statistics -/

/-- For a nonempty finset `S` and statistic `g : α → ℕ` with generating polynomial
`P = ∑ x ∈ S, X ^ g x`, `P` has nonnegative coefficients, `P.eval 1 = S.card > 0`, and the
pushforward `(uniformFinsetMeasure S).map g` equals `polyProbMeasure P`. -/
theorem map_uniformFinsetMeasure_eq_polyProbMeasure {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {S : Finset α} (hS : S.Nonempty) {g : α → ℕ} {P : ℝ[X]}
    (hP : P = ∑ x ∈ S, (X : ℝ[X]) ^ g x) :
    (∀ k, 0 ≤ P.coeff k) ∧ 0 < P.eval 1 ∧
      (uniformFinsetMeasure S).map g = polyProbMeasure P := by
  classical
  have hcoeff_eq : ∀ k, P.coeff k = ((S.filter fun x ↦ g x = k).card : ℝ) := fun k ↦ by
    subst hP
    rw [finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxk : k = g x <;> simp [hxk, eq_comm]
  have hcoeff : ∀ k, 0 ≤ P.coeff k := fun k ↦ by rw [hcoeff_eq]; positivity
  have heval1 : P.eval 1 = (S.card : ℝ) := by
    subst hP
    rw [← coe_evalRingHom, map_sum]
    simp
  have h1 : 0 < P.eval 1 := by rw [heval1]; exact_mod_cast hS.card_pos
  refine ⟨hcoeff, h1, ?_⟩
  have : IsProbabilityMeasure (uniformFinsetMeasure S) :=
    isProbabilityMeasure_uniformFinsetMeasure hS
  have : IsProbabilityMeasure (polyProbMeasure P) := isProbabilityMeasure_polyProbMeasure hcoeff h1
  apply measure_eq_of_forall_real_singleton
  intro k
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    polyProbMeasure_real_singleton hcoeff h1 k, hcoeff_eq k, heval1,
    uniformFinsetMeasure_real_apply S MeasurableSet.of_discrete]
  congr 3; ext x; simp

/-- If `∑ x ∈ S, (X : ℝ[X]) ^ g x = P`, the expectation of `g` under `uniformFinsetMeasure S`
equals `polyMean P`. -/
theorem integral_uniformFinsetMeasure_eq_polyMean {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) {g : α → ℕ} {P : ℝ[X]}
    (hP : ∑ x ∈ S, (X : ℝ[X]) ^ g x = P) :
    ∫ x, (g x : ℝ) ∂(uniformFinsetMeasure S) = polyMean P := by
  subst hP
  rw [integral_uniformFinsetMeasure, polyMean_def]
  have heval1 : (∑ x ∈ S, (X : ℝ[X]) ^ g x).eval 1 = (S.card : ℝ) := by
    rw [← coe_evalRingHom, map_sum]; simp
  have hderiv : (derivative (∑ x ∈ S, (X : ℝ[X]) ^ g x)).eval 1 = ∑ x ∈ S, (g x : ℝ) := by
    rw [map_sum, ← coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases eq_or_ne (g x) 0 with h0 | hne
    · simp [h0]
    · simp [derivative_X_pow]
  rw [heval1, hderiv]

/-- If `∑ x ∈ S, (X : ℝ[X]) ^ g x = P` on a nonempty finset `S`, the variance of `g` under
`uniformFinsetMeasure S` equals `polyVariance P`. -/
theorem variance_uniformFinsetMeasure_eq_polyVariance {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {S : Finset α} (hS : S.Nonempty) {g : α → ℕ} {P : ℝ[X]}
    (hP : ∑ x ∈ S, (X : ℝ[X]) ^ g x = P) :
    variance (fun x ↦ (g x : ℝ)) (uniformFinsetMeasure S) = polyVariance P := by
  have hmean := integral_uniformFinsetMeasure_eq_polyMean (α := α) S hP
  rw [integral_uniformFinsetMeasure] at hmean
  subst hP
  rw [variance_uniformFinsetMeasure_eq_sub hS, polyVariance_def, ← hmean]
  have heval1 : (∑ x ∈ S, (X : ℝ[X]) ^ g x).eval 1 = (S.card : ℝ) := by
    rw [← coe_evalRingHom, map_sum]; simp
  have hd2 : (derivative (derivative (∑ x ∈ S, (X : ℝ[X]) ^ g x))).eval 1 =
      (∑ x ∈ S, (g x : ℝ) ^ 2) - ∑ x ∈ S, (g x : ℝ) := by
    rw [map_sum, map_sum, ← coe_evalRingHom, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [coe_evalRingHom]
    rcases g x with _ | _ | m
    · simp
    · simp
    · simp only [derivative_X_pow, derivative_mul, derivative_C, zero_mul, zero_add,
        eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
      push_cast; ring
  rw [heval1, hd2, sub_div]
  ring

end UniformMeasures

/-! ### Colored Eulerian Polynomials $A_{n, r}(X)$: Moments, Real-Rootedness, and CLT -/

section ColoredEulerian

/-- The $r$-colored Eulerian polynomial $A_{n, r}(X) \in \mathbb{R}[X]$, defined by $A_{0, r} = 1$
and $A_{n+1, r}(X) = ((rn + r - 1) X + 1) A_{n, r}(X) + r X (1 - X) A_{n, r}'(X)$. -/
noncomputable def coloredEulerianPoly (r : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 =>
    (C ((r * n + r - 1 : ℕ) : ℝ) * X + 1) * coloredEulerianPoly r n +
      C (r : ℝ) * X * (1 - X) * derivative (coloredEulerianPoly r n)

@[simp] lemma coloredEulerianPoly_zero (r : ℕ) : coloredEulerianPoly r 0 = 1 := by rfl

lemma coloredEulerianPoly_succ (r n : ℕ) :
    coloredEulerianPoly r (n + 1) =
      (C ((r * n + r - 1 : ℕ) : ℝ) * X + 1) * coloredEulerianPoly r n +
        C (r : ℝ) * X * (1 - X) * derivative (coloredEulerianPoly r n) := by rfl

@[simp] theorem coloredEulerianPoly_one {r : ℕ} (hr : 1 ≤ r) :
    coloredEulerianPoly r 1 = 1 + C ((r - 1 : ℕ) : ℝ) * X := by
  have hsub : r * 0 + r - 1 = r - 1 := by omega
  rw [coloredEulerianPoly_succ, coloredEulerianPoly_zero, derivative_one, Nat.mul_zero,
    Nat.zero_add]
  ring

/-- Explicit monomial step identity for the recurrence operator of `coloredEulerianPoly`. -/
theorem coloredEulerianPoly_step_monomial {r : ℕ} (hr : 1 ≤ r) {n k : ℕ} (hk : k ≤ n) :
    (C ((r * n + r - 1 : ℕ) : ℝ) * X + 1) * (X : ℝ[X]) ^ k +
        C (r : ℝ) * X * (1 - X) * derivative ((X : ℝ[X]) ^ k) =
      C ((1 + r * k : ℕ) : ℝ) * X ^ k + C ((r * n + r - 1 - r * k : ℕ) : ℝ) * X ^ (k + 1) := by
  have h1 : r * k ≤ r * n + r - 1 := by
    have hkn : r * k ≤ r * n := Nat.mul_le_mul_left r hk
    omega
  have hr1 : 1 ≤ r * n + r := by omega
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [pow_zero, mul_one, derivative_one, mul_zero, add_zero, Nat.sub_zero,
      Nat.cast_one, C_1]
    ring
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rw [derivative_X_pow]
    have hpow : (X : ℝ[X]) * X ^ (k - 1) = X ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk1]
      rw [pow_succ, mul_comm]
    have hderiv_term :
        C (r : ℝ) * X * (1 - X) * (C (k : ℝ) * X ^ (k - 1)) =
          C ((r : ℝ) * (k : ℝ)) * (1 - X) * (X * X ^ (k - 1)) := by
      rw [C_mul]; ring
    rw [hderiv_term, hpow, Nat.cast_sub h1, Nat.cast_sub hr1]
    push_cast
    simp only [map_add, map_sub, map_mul, map_one, pow_succ]
    ring

/-- Coefficient-wise expansion of `coloredEulerianPoly r (n + 1)` from `coloredEulerianPoly r n`. -/
theorem coloredEulerianPoly_succ_eq_sum {r : ℕ} (hr : 1 ≤ r) (n : ℕ)
    (hdeg : (coloredEulerianPoly r n).natDegree ≤ n) :
    coloredEulerianPoly r (n + 1) =
      ∑ k ∈ Finset.range (n + 1), C ((coloredEulerianPoly r n).coeff k) *
        (C ((1 + r * k : ℕ) : ℝ) * X ^ k +
          C ((r * n + r - 1 - r * k : ℕ) : ℝ) * X ^ (k + 1)) := by
  let P := coloredEulerianPoly r n
  have hP_sum : P = ∑ k ∈ Finset.range (n + 1), C (P.coeff k) * X ^ k := by
    ext m
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range]
    split_ifs with hm
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (not_lt.mp hm))
  rw [coloredEulerianPoly_succ]
  change (C ((r * n + r - 1 : ℕ) : ℝ) * X + 1) * P + C (r : ℝ) * X * (1 - X) * derivative P = _
  conv_lhs => rw [hP_sum]
  rw [Finset.mul_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [derivative_C_mul, ← coloredEulerianPoly_step_monomial hr hkn]
  ring

/-- Degree bound and coefficient nonnegativity of `coloredEulerianPoly r n` for `r ≥ 1`. -/
theorem natDegree_le_and_coeff_nonneg_coloredEulerianPoly {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (coloredEulerianPoly r n).natDegree ≤ n ∧ ∀ k, 0 ≤ (coloredEulerianPoly r n).coeff k := by
  induction n with
  | zero =>
    refine ⟨by simp, fun k ↦ ?_⟩
    rw [coloredEulerianPoly_zero, coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    obtain ⟨hdeg, hnn⟩ := ih
    have hexp := coloredEulerianPoly_succ_eq_sum hr n hdeg
    refine ⟨?_, fun m ↦ ?_⟩
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [hexp, finsetSum_coeff]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : m ≠ k := by omega
      have h2 : m ≠ k + 1 := by omega
      simp only [coeff_C_mul, coeff_add, coeff_X_pow, ite_eq_right h1, ite_eq_right h2, mul_zero,
        add_zero]
    · rw [hexp, finsetSum_coeff]
      refine Finset.sum_nonneg fun k _ ↦ ?_
      simp only [coeff_C_mul, coeff_add, coeff_X_pow]
      exact mul_nonneg (hnn k) (add_nonneg (by positivity) (by positivity))

theorem natDegree_coloredEulerianPoly_le {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (coloredEulerianPoly r n).natDegree ≤ n :=
  (natDegree_le_and_coeff_nonneg_coloredEulerianPoly hr n).1

theorem coeff_coloredEulerianPoly_nonneg {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    0 ≤ (coloredEulerianPoly r n).coeff k :=
  (natDegree_le_and_coeff_nonneg_coloredEulerianPoly hr n).2 k

/-- For `r = 1` and `m : ℕ`, `coloredEulerianPoly 1 (m + 1)` has degree at most `m`. -/
private lemma natDegree_coloredEulerianPoly_one_succ_le (m : ℕ) :
    (coloredEulerianPoly 1 (m + 1)).natDegree ≤ m := by
  induction m with
  | zero => simp [coloredEulerianPoly_one le_rfl]
  | succ m ih =>
    have hexp := coloredEulerianPoly_succ_eq_sum (r := 1) le_rfl (m + 1) (ih.trans (Nat.le_succ m))
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hexp, finsetSum_coeff]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_or_ge m k with hgt | hle
    · have hc0 : (coloredEulerianPoly 1 (m + 1)).coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih hgt)
      simp [hc0]
    · have h1 : j ≠ k := by omega
      have h2 : j ≠ k + 1 := by omega
      simp only [coeff_C_mul, coeff_add, coeff_X_pow, ite_eq_right h1, ite_eq_right h2, mul_zero,
        add_zero]

/-- Evaluation of `coloredEulerianPoly r n` at `X = 1`: $A_{n, r}(1) = r^n n!$. -/
@[simp] theorem eval_one_coloredEulerianPoly {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (coloredEulerianPoly r n).eval 1 = (r : ℝ) ^ n * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr1 : 1 ≤ r * n + r := by omega
    rw [coloredEulerianPoly_succ]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, eval_sub, sub_self, mul_zero,
      zero_mul, add_zero, ih, Nat.factorial_succ, pow_succ]
    rw [Nat.cast_sub hr1]
    push_cast
    ring

theorem eval_one_coloredEulerianPoly_pos {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    0 < (coloredEulerianPoly r n).eval 1 := by
  rw [eval_one_coloredEulerianPoly hr]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

private lemma eval_one_derivative_coloredEulerianPoly_succ {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (derivative (coloredEulerianPoly r (n + 1))).eval 1 =
      ((r * n + r - 1 : ℕ) : ℝ) * (coloredEulerianPoly r n).eval 1 +
        (r : ℝ) * (n : ℝ) * (derivative (coloredEulerianPoly r n)).eval 1 := by
  have hr1 : 1 ≤ r * n + r := by omega
  rw [coloredEulerianPoly_succ, derivative_add, derivative_mul, derivative_mul]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_one,
    derivative_sub, zero_mul, mul_one, add_zero, zero_sub, eval_add, eval_mul, eval_C, eval_X,
    eval_one, eval_sub, eval_neg, sub_self, mul_zero, zero_add]
  rw [Nat.cast_sub hr1]
  push_cast
  ring

/-- Exact `polyMean` of `coloredEulerianPoly r n` for `r ≥ 1` and `n ≥ 1`:
$\mu(A_{n, r}) = \frac{n - 1}{2} + \frac{r - 1}{r}$. -/
theorem polyMean_coloredEulerianPoly {r : ℕ} (hr : 1 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    polyMean (coloredEulerianPoly r n) =
      ((n - 1 : ℕ) : ℝ) / 2 + ((r - 1 : ℕ) : ℝ) / (r : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    rw [polyMean_def, coloredEulerianPoly_one hr, eval_add, eval_one, eval_mul, eval_C, eval_X,
      mul_one, derivative_add, derivative_one, zero_add, derivative_C_mul, derivative_X, mul_one,
      eval_C, Nat.cast_sub hr]
    norm_num
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have ih' := ih hm1
    have hP_ne : (coloredEulerianPoly r (m + 1)).eval 1 ≠ 0 :=
      (eval_one_coloredEulerianPoly_pos hr (m + 1)).ne'
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm2_ne : ((m : ℝ) + 2) ≠ 0 := by positivity
    have hd1 : (derivative (coloredEulerianPoly r (m + 1))).eval 1 =
        polyMean (coloredEulerianPoly r (m + 1)) * (coloredEulerianPoly r (m + 1)).eval 1 := by
      rw [polyMean_def, div_mul_cancel₀ _ hP_ne]
    have heval_succ : (coloredEulerianPoly r (m + 2)).eval 1 =
        (r : ℝ) * ((m : ℝ) + 2) * (coloredEulerianPoly r (m + 1)).eval 1 := by
      rw [eval_one_coloredEulerianPoly hr (m + 2), eval_one_coloredEulerianPoly hr (m + 1),
        Nat.factorial_succ (m + 1), pow_succ]
      push_cast; ring
    rw [polyMean_def, eval_one_derivative_coloredEulerianPoly_succ hr (m + 1), hd1, ih',
      heval_succ]
    have hr_sub : ((r * (m + 1) + r - 1 : ℕ) : ℝ) = (r : ℝ) * ((m : ℝ) + 1) + (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r * (m + 1) + r)]; push_cast; ring
    rw [hr_sub, Nat.cast_sub hr]
    simp only [Nat.add_sub_cancel]
    field_simp [hP_ne, hr_ne, hm2_ne]
    push_cast; ring

private lemma eval_one_derivative_two_coloredEulerianPoly_succ {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (derivative (derivative (coloredEulerianPoly r (n + 1)))).eval 1 =
      2 * ((r : ℝ) * (n : ℝ) - 1) * (derivative (coloredEulerianPoly r n)).eval 1 +
        (r : ℝ) * ((n : ℝ) - 1) * (derivative (derivative (coloredEulerianPoly r n))).eval 1 := by
  have hr1 : 1 ≤ r * n + r := by omega
  let P := coloredEulerianPoly r n
  have hd1 : derivative (coloredEulerianPoly r (n + 1)) =
      C ((r * n + r - 1 : ℕ) : ℝ) * P +
        (C ((r * n + r - 1 : ℕ) : ℝ) * X + 1 + C (r : ℝ) * (1 - 2 * X)) * derivative P +
        C (r : ℝ) * X * (1 - X) * derivative (derivative P) := by
    rw [coloredEulerianPoly_succ]
    change derivative ((C ((r * n + r - 1 : ℕ) : ℝ) * X + 1) * P +
      C (r : ℝ) * X * (1 - X) * derivative P) = _
    rw [derivative_add, derivative_mul, derivative_mul]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_one,
      derivative_sub, zero_mul, mul_one, add_zero, zero_sub]
    ring
  rw [hd1, derivative_add, derivative_add, derivative_mul, derivative_mul, derivative_mul]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_one,
    derivative_sub, derivative_ofNat, zero_mul, mul_one, add_zero, zero_add,
    eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_zero, eval_ofNat, sub_self,
    mul_zero]
  change _ = 2 * ((r : ℝ) * (n : ℝ) - 1) * (derivative P).eval 1 +
    (r : ℝ) * ((n : ℝ) - 1) * (derivative (derivative P)).eval 1
  rw [Nat.cast_sub hr1]
  push_cast
  ring

/-- At `n = 1`, `polyVariance (coloredEulerianPoly r 1) = (r - 1) / r ^ 2`. -/
theorem polyVariance_coloredEulerianPoly_one {r : ℕ} (hr : 1 ≤ r) :
    polyVariance (coloredEulerianPoly r 1) = ((r - 1 : ℕ) : ℝ) / (r : ℝ) ^ 2 := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [polyVariance_def, polyMean_coloredEulerianPoly hr le_rfl]
  have hd2 : derivative (derivative (coloredEulerianPoly r 1)) = 0 := by
    rw [coloredEulerianPoly_one hr, derivative_add, derivative_one, zero_add, derivative_C_mul,
      derivative_X, mul_one, derivative_C]
  rw [hd2, eval_zero, zero_div, zero_add, Nat.sub_self, Nat.cast_zero, zero_div, zero_add,
    Nat.cast_sub hr]
  field_simp [hr_ne]
  push_cast; ring

/-- Exact `polyVariance` of `coloredEulerianPoly r n` for `r ≥ 1` and `n ≥ 2`:
$\sigma^2(A_{n, r}) = \frac{n + 1}{12}$, independent of $r$. -/
theorem polyVariance_coloredEulerianPoly {r : ℕ} (hr : 1 ≤ r) {n : ℕ} (hn : 2 ≤ n) :
    polyVariance (coloredEulerianPoly r n) = ((n : ℝ) + 1) / 12 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hP2 : (coloredEulerianPoly r 2).eval 1 = 2 * (r : ℝ) ^ 2 := by
      rw [eval_one_coloredEulerianPoly hr 2]; norm_num; ring
    have hd1_1 : (derivative (coloredEulerianPoly r 1)).eval 1 = (r : ℝ) - 1 := by
      rw [coloredEulerianPoly_one hr, derivative_add, derivative_one, zero_add, derivative_C_mul,
        derivative_X, mul_one, eval_C, Nat.cast_sub hr, Nat.cast_one]
    have hd2_2 : (derivative (derivative (coloredEulerianPoly r 2))).eval 1 =
        2 * ((r : ℝ) - 1) ^ 2 := by
      rw [eval_one_derivative_two_coloredEulerianPoly_succ hr 1, hd1_1]
      simp only [Nat.cast_one, mul_one, sub_self, mul_zero]; ring
    rw [polyVariance_def, hd2_2, hP2, polyMean_coloredEulerianPoly hr (by omega : 1 ≤ 2),
      Nat.cast_sub hr]
    norm_num
    field_simp [hr_ne]
    ring
  | succ m ih =>
    have hm2 : 2 ≤ m + 2 := by omega
    have ih' := ih hm2
    let N : ℕ := m + 2
    have hN1 : 1 ≤ N := by omega
    have hP_ne : (coloredEulerianPoly r N).eval 1 ≠ 0 :=
      (eval_one_coloredEulerianPoly_pos hr N).ne'
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN_succ_ne : ((N : ℝ) + 1) ≠ 0 := by positivity
    have hd1 : (derivative (coloredEulerianPoly r N)).eval 1 =
        polyMean (coloredEulerianPoly r N) * (coloredEulerianPoly r N).eval 1 := by
      rw [polyMean_def, div_mul_cancel₀ _ hP_ne]
    have hd2 : (derivative (derivative (coloredEulerianPoly r N))).eval 1 =
        (polyVariance (coloredEulerianPoly r N) - polyMean (coloredEulerianPoly r N) +
          polyMean (coloredEulerianPoly r N) ^ 2) * (coloredEulerianPoly r N).eval 1 := by
      rw [polyVariance_def]; field_simp [hP_ne]; ring
    have heval_succ : (coloredEulerianPoly r (N + 1)).eval 1 =
        (r : ℝ) * ((N : ℝ) + 1) * (coloredEulerianPoly r N).eval 1 := by
      rw [eval_one_coloredEulerianPoly hr (N + 1), eval_one_coloredEulerianPoly hr N,
        Nat.factorial_succ N, pow_succ]
      push_cast; ring
    change polyVariance (coloredEulerianPoly r (N + 1)) = (((N + 1 : ℕ) : ℝ) + 1) / 12
    rw [polyVariance_def, eval_one_derivative_two_coloredEulerianPoly_succ hr N, hd1, hd2, ih',
      heval_succ, polyMean_coloredEulerianPoly hr hN1,
      polyMean_coloredEulerianPoly hr (Nat.succ_pos N), Nat.cast_sub hr, Nat.cast_sub hN1,
      Nat.succ_sub_one]
    field_simp [hP_ne, hr_ne, hN_succ_ne]
    dsimp only [N]; push_cast; ring

/-! ### Rolle's Theorem on `[a, ∞)` and Real-Rootedness of `coloredEulerianPoly` -/

private lemma exists_deriv_eq_zero_Ioi_of_pos {f : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn f (Set.Ici a)) (ha : f a = 0) (hpos : 0 < f (a + 1))
    (htend : Tendsto f atTop (𝓝 0)) : ∃ c > a, deriv f c = 0 := by
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hpos))
  let B : ℝ := max (a + 2) B₀
  have haB : a ≤ B := by linarith [le_max_left (a + 2) B₀]
  have ha1_mem : a + 1 ∈ Set.Icc a B := ⟨by linarith, by linarith [le_max_left (a + 2) B₀]⟩
  have hB_lt : f B < f (a + 1) := hB₀ B (le_max_right _ _)
  obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr haB⟩
    (hcont.mono Set.Icc_subset_Ici_self)
  have hfc_ge : f (a + 1) ≤ f c := hc_max ha1_mem
  have hca : a < c := lt_of_le_of_ne hc_mem.1 fun h ↦ by linarith [h ▸ ha]
  have hcB : c < B := lt_of_le_of_ne hc_mem.2 fun h ↦ by linarith [h ▸ hfc_ge]
  exact ⟨c, hca, (hc_max.isLocalMax (Icc_mem_nhds hca hcB)).deriv_eq_zero⟩

/-- Rolle's theorem on `[a, ∞)`: if `f` is continuous on `[a, ∞)`, `f a = 0`, and `f(x) → 0` as
`x → ∞`, then `deriv f` vanishes at some `c > a`. -/
private lemma exists_deriv_eq_zero_Ioi {f : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn f (Set.Ici a)) (ha : f a = 0) (htend : Tendsto f atTop (𝓝 0)) :
    ∃ c > a, deriv f c = 0 := by
  rcases lt_trichotomy (f (a + 1)) 0 with hneg | hzero | hpos
  · have htend_neg : Tendsto (-f) atTop (𝓝 0) := by
      rw [Pi.neg_def]
      simpa using htend.neg
    have hpos_neg : 0 < (-f) (a + 1) := by change 0 < -f (a + 1); linarith
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero_Ioi_of_pos (f := -f) hcont.neg
      (by simp [ha]) hpos_neg htend_neg
    refine ⟨c, hc, ?_⟩
    rw [deriv.neg] at hderiv
    linarith
  · obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero (by linarith : a < a + 1)
      (hcont.mono Set.Icc_subset_Ici_self) (ha.trans hzero.symm)
    exact ⟨c, hc.1, hderiv⟩
  · exact exists_deriv_eq_zero_Ioi_of_pos hcont ha hpos htend

private noncomputable def eulerianAux (r n : ℕ) (y : ℝ) : ℝ :=
  y * (coloredEulerianPoly r n).eval (-y ^ r) / (1 + y ^ r) ^ (n + 1)

private lemma hasDerivAt_eulerianAux {r : ℕ} (hr : 1 ≤ r) (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (eulerianAux r n)
      ((coloredEulerianPoly r (n + 1)).eval (-y ^ r) / (1 + y ^ r) ^ (n + 2)) y := by
  let P := coloredEulerianPoly r n
  have hden_pos : 0 < 1 + y ^ r := by positivity
  have hu : HasDerivAt (fun t : ℝ ↦ -t ^ r) (-(r : ℝ) * y ^ (r - 1)) y :=
    (hasDerivAt_pow r y).neg.congr_deriv (by ring)
  have hP_comp : HasDerivAt ((fun x : ℝ ↦ P.eval x) ∘ fun t : ℝ ↦ -t ^ r)
      ((derivative P).eval (-y ^ r) * (-(r : ℝ) * y ^ (r - 1))) y :=
    (P.hasDerivAt (-y ^ r)).comp y hu
  have hP : HasDerivAt (fun t : ℝ ↦ P.eval (-t ^ r))
      ((derivative P).eval (-y ^ r) * (-(r : ℝ) * y ^ (r - 1))) y := hP_comp
  have hnum : HasDerivAt (fun t : ℝ ↦ t * P.eval (-t ^ r))
      (1 * P.eval (-y ^ r) + y * ((derivative P).eval (-y ^ r) * (-(r : ℝ) * y ^ (r - 1)))) y :=
    (hasDerivAt_id y).mul hP
  have h1yr : HasDerivAt (fun t : ℝ ↦ 1 + t ^ r) ((r : ℝ) * y ^ (r - 1)) y :=
    ((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_pow r y)).congr_deriv (zero_add _)
  have hden_comp : HasDerivAt ((fun z : ℝ ↦ z ^ (n + 1)) ∘ fun t : ℝ ↦ 1 + t ^ r)
      (((n + 1 : ℕ) : ℝ) * (1 + y ^ r) ^ n * ((r : ℝ) * y ^ (r - 1))) y :=
    (hasDerivAt_pow (n + 1) (1 + y ^ r)).comp y h1yr
  have hden : HasDerivAt (fun t : ℝ ↦ (1 + t ^ r) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (1 + y ^ r) ^ n * ((r : ℝ) * y ^ (r - 1))) y := hden_comp
  have hdiv : HasDerivAt (eulerianAux r n) _ y := hnum.div hden (pow_ne_zero (n + 1) hden_pos.ne')
  refine hdiv.congr_deriv ?_
  have hy_pow : y * y ^ (r - 1) = y ^ r := by
    conv_rhs => rw [← Nat.sub_add_cancel hr]
    rw [pow_succ, mul_comm]
  have hr1 : 1 ≤ r * n + r := by omega
  rw [coloredEulerianPoly_succ]
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one]
  rw [Nat.cast_sub hr1]
  push_cast
  have hy1 : y * ((derivative P).eval (-y ^ r) * (-(r : ℝ) * y ^ (r - 1))) =
      -(r : ℝ) * y ^ r * (derivative P).eval (-y ^ r) := by
    calc y * ((derivative P).eval (-y ^ r) * (-(r : ℝ) * y ^ (r - 1)))
        = -(r : ℝ) * (y * y ^ (r - 1)) * (derivative P).eval (-y ^ r) := by ring
      _ = -(r : ℝ) * y ^ r * (derivative P).eval (-y ^ r) := by rw [hy_pow]
  have hy2 : y * P.eval (-y ^ r) * (((n : ℝ) + 1) * (1 + y ^ r) ^ n * ((r : ℝ) * y ^ (r - 1))) =
      (r : ℝ) * ((n : ℝ) + 1) * y ^ r * P.eval (-y ^ r) * (1 + y ^ r) ^ n := by
    calc y * P.eval (-y ^ r) * (((n : ℝ) + 1) * (1 + y ^ r) ^ n * ((r : ℝ) * y ^ (r - 1)))
        = (r : ℝ) * ((n : ℝ) + 1) * (y * y ^ (r - 1)) * P.eval (-y ^ r) * (1 + y ^ r) ^ n := by ring
      _ = (r : ℝ) * ((n : ℝ) + 1) * y ^ r * P.eval (-y ^ r) * (1 + y ^ r) ^ n := by rw [hy_pow]
  rw [hy1, hy2]
  have hp1 : (1 + y ^ r) ^ (n + 1) = (1 + y ^ r) ^ n * (1 + y ^ r) := pow_succ _ n
  have hp2 : (1 + y ^ r) ^ (n + 2) = (1 + y ^ r) ^ n * (1 + y ^ r) ^ 2 := by
    rw [pow_add]
  rw [hp1, hp2]
  have hdn : (1 + y ^ r) ^ n ≠ 0 := pow_ne_zero n hden_pos.ne'
  have hd2 : (1 + y ^ r) ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
  rw [div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hdn hden_pos.ne')) (mul_ne_zero hdn hd2)]
  change _ = (((((r : ℝ) * (n : ℝ) + (r : ℝ) - 1) * -y ^ r + 1) * P.eval (-y ^ r) +
      (r : ℝ) * -y ^ r * (1 - -y ^ r) * (derivative P).eval (-y ^ r)) *
      ((1 + y ^ r) ^ n * (1 + y ^ r)) ^ 2)
  ring

private lemma continuousOn_eulerianAux {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ContinuousOn (eulerianAux r n) (Set.Ici 0) :=
  fun _ hy ↦ (hasDerivAt_eulerianAux hr n hy).continuousAt.continuousWithinAt

private lemma tendsto_eulerianAux_atTop {r n d : ℕ}
    (hdeg : (coloredEulerianPoly r n).natDegree ≤ d) (hlt : 1 + r * d < r * (n + 1)) :
    Tendsto (eulerianAux r n) atTop (𝓝 0) := by
  let P := coloredEulerianPoly r n
  have hrew : ∀ y : ℝ, eulerianAux r n y =
      ∑ k ∈ Finset.range (d + 1), P.coeff k * (-1) ^ k *
        (y ^ (1 + r * k) / (1 + y ^ r) ^ (n + 1)) := fun y ↦ by
    dsimp only [eulerianAux]
    rw [eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le hdeg), Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hneg : (-y ^ r) ^ k = (-1) ^ k * y ^ (r * k) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
    change y * (P.coeff k * (-y ^ r) ^ k) / (1 + y ^ r) ^ (n + 1) = _
    rw [hneg, pow_add, pow_one]; ring
  rw [show eulerianAux r n = _ from funext hrew]
  rw [show (0 : ℝ) = ∑ _k ∈ Finset.range (d + 1), (0 : ℝ) from (Finset.sum_const_zero).symm]
  refine tendsto_finsetSum _ fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hratio : Tendsto (fun y : ℝ ↦ y ^ (1 + r * k) / (1 + y ^ r) ^ (n + 1)) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun y hy ↦ by positivity)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun y (hy : 1 ≤ y) ↦ ?_) tendsto_inv_atTop_zero
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
    have h1 : y ^ (1 + r * k) ≤ y ^ (1 + r * d) :=
      pow_le_pow_right₀ hy (Nat.add_le_add_left (Nat.mul_le_mul_left r hkd) 1)
    have h2 : y ^ (1 + r * d) * y ≤ (1 + y ^ r) ^ (n + 1) := by
      calc y ^ (1 + r * d) * y = y ^ (1 + r * d + 1) := (pow_succ _ _).symm
        _ ≤ y ^ (r * (n + 1)) := pow_le_pow_right₀ hy hlt
        _ = (y ^ r) ^ (n + 1) := pow_mul y r (n + 1)
        _ ≤ (1 + y ^ r) ^ (n + 1) := pow_le_pow_left₀ (by positivity) (by linarith) (n + 1)
    calc y ^ (1 + r * k) / (1 + y ^ r) ^ (n + 1)
        ≤ y ^ (1 + r * d) / (y ^ (1 + r * d) * y) := by
          gcongr
      _ = y⁻¹ := by field_simp [hy0.ne']
  simpa using hratio.const_mul (P.coeff k * (-1) ^ k)

private lemma exists_strictMono_pos_roots_succ {r n d : ℕ} (hr : 1 ≤ r)
    (hdeg : (coloredEulerianPoly r n).natDegree ≤ d) (hlt : 1 + r * d < r * (n + 1))
    {y : Fin d → ℝ} (hy_pos : ∀ i, 0 < y i) (hy_mono : StrictMono y)
    (hy_root : ∀ i, (coloredEulerianPoly r n).eval (-(y i) ^ r) = 0) :
    ∃ s : Fin (d + 1) → ℝ, (∀ j, 0 < s j) ∧ StrictMono s ∧
      ∀ j, (coloredEulerianPoly r (n + 1)).eval (-(s j) ^ r) = 0 := by
  have hcont := continuousOn_eulerianAux hr n
  have htend := tendsto_eulerianAux_atTop hdeg hlt
  have hzero_at_zero : eulerianAux r n 0 = 0 := by simp [eulerianAux]
  have hzero_at_y : ∀ i : Fin d, eulerianAux r n (y i) = 0 := fun i ↦ by
    simp [eulerianAux, hy_root i]
  have hroot_of_deriv : ∀ {c : ℝ}, 0 < c → deriv (eulerianAux r n) c = 0 →
      (coloredEulerianPoly r (n + 1)).eval (-c ^ r) = 0 := fun {c} hc hder ↦ by
    rw [(hasDerivAt_eulerianAux hr n hc.le).deriv] at hder
    have hden : (1 + c ^ r) ^ (n + 2) ≠ 0 := pow_ne_zero _ (by positivity)
    exact (div_eq_zero_iff.mp hder).resolve_right hden
  rcases d with _ | k
  · obtain ⟨c, hc, hder⟩ := exists_deriv_eq_zero_Ioi hcont hzero_at_zero htend
    exact ⟨fun _ ↦ c, fun _ ↦ hc, fun i j hij ↦ absurd hij (by omega),
      fun _ ↦ hroot_of_deriv hc hder⟩
  · have hfirst : ∃ c ∈ Set.Ioo 0 (y 0), deriv (eulerianAux r n) c = 0 :=
      exists_deriv_eq_zero (hy_pos 0) (hcont.mono (by intro x hx; exact hx.1))
        (hzero_at_zero.trans (hzero_at_y 0).symm)
    have hmid : ∀ j : Fin k,
        ∃ c ∈ Set.Ioo (y j.castSucc) (y j.succ), deriv (eulerianAux r n) c = 0 := fun j ↦
      exists_deriv_eq_zero (hy_mono j.castSucc_lt_succ)
        (hcont.mono fun x hx ↦ le_trans (hy_pos j.castSucc).le hx.1)
        ((hzero_at_y j.castSucc).trans (hzero_at_y j.succ).symm)
    have hlast : ∃ c > y (Fin.last k), deriv (eulerianAux r n) c = 0 :=
      exists_deriv_eq_zero_Ioi (hcont.mono fun x hx ↦ le_trans (hy_pos (Fin.last k)).le hx)
        (hzero_at_y (Fin.last k)) htend
    let s₀ : ℝ := hfirst.choose
    let sm : Fin k → ℝ := fun j ↦ (hmid j).choose
    let sl : ℝ := hlast.choose
    let s : Fin (k + 2) → ℝ := Fin.cons s₀ (Fin.snoc sm sl)
    have hs_pos : ∀ j : Fin (k + 2), 0 < s j := by
      refine Fin.cases ?_ (Fin.lastCases ?_ ?_)
      · simpa [s, s₀] using hfirst.choose_spec.1.1
      · simpa [s, sl] using lt_trans (hy_pos (Fin.last k)) hlast.choose_spec.1
      · intro j
        simpa [s, sm] using lt_trans (hy_pos j.castSucc) (hmid j).choose_spec.1.1
    have hs_root : ∀ j : Fin (k + 2),
        (coloredEulerianPoly r (n + 1)).eval (-(s j) ^ r) = 0 := by
      refine Fin.cases ?_ (Fin.lastCases ?_ ?_)
      · simpa [s, s₀] using hroot_of_deriv hfirst.choose_spec.1.1 hfirst.choose_spec.2
      · simpa [s, sl] using
          hroot_of_deriv (lt_trans (hy_pos (Fin.last k)) hlast.choose_spec.1) hlast.choose_spec.2
      · intro j
        simpa [s, sm] using
          hroot_of_deriv (lt_trans (hy_pos j.castSucc) (hmid j).choose_spec.1.1)
            (hmid j).choose_spec.2
    have hs_upper : ∀ j : Fin (k + 1), s j.castSucc < y j := by
      refine Fin.cases ?_ fun j ↦ ?_
      · simpa [s, s₀] using hfirst.choose_spec.1.2
      · simpa [s, sm, Fin.cons_succ, Fin.snoc_castSucc] using (hmid j).choose_spec.1.2
    have hs_lower : ∀ j : Fin (k + 1), y j < s j.succ := by
      refine Fin.lastCases ?_ fun j ↦ ?_
      · simpa [s, sl, Fin.cons_succ, Fin.snoc_last] using hlast.choose_spec.1
      · simpa [s, sm, Fin.cons_succ, Fin.snoc_castSucc] using (hmid j).choose_spec.1.1
    have hs_mono : StrictMono s :=
      Fin.strictMono_iff_lt_succ.mpr fun j ↦ lt_trans (hs_upper j) (hs_lower j)
    exact ⟨s, hs_pos, hs_mono, hs_root⟩

private lemma splits_of_pos_roots {r d : ℕ} (hr : 1 ≤ r) {P : ℝ[X]} (hP : P ≠ 0)
    (hdeg : P.natDegree ≤ d) {y : Fin d → ℝ} (hy_pos : ∀ i, 0 < y i) (hy_mono : StrictMono y)
    (hy_root : ∀ i, P.eval (-(y i) ^ r) = 0) : P.Splits := by
  let z : Fin d → ℝ := fun i ↦ -(y i) ^ r
  have hz_inj : Function.Injective z := fun i j hij ↦ by
    have hpow : (y i) ^ r = (y j) ^ r := neg_inj.mp hij
    rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
    · exact absurd hpow (pow_lt_pow_left₀ (hy_mono hij_lt) (hy_pos i).le (by omega)).ne
    · rfl
    · exact absurd hpow (pow_lt_pow_left₀ (hy_mono hji_lt) (hy_pos j).le (by omega)).ne'
  let Z : Finset ℝ := Finset.univ.map ⟨z, hz_inj⟩
  have hsub : Z.val ⊆ P.roots := fun x hx ↦ by
    have hx' : x ∈ Z := hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx'
    exact (mem_roots hP).mpr (hy_root i)
  have hle1 : d ≤ P.roots.card := by
    have hc : Z.card ≤ P.roots.card :=
      Multiset.card_le_card (Multiset.le_iff_subset Z.2 |>.mpr hsub)
    simpa [Z] using hc
  have hle2 : P.roots.card ≤ P.natDegree := card_roots' P
  exact splits_iff_card_roots.mpr (by omega)

/-- Every $r$-colored Eulerian polynomial `coloredEulerianPoly r n` (`r ≥ 1`) splits into linear
factors over `ℝ` (all roots are real). -/
theorem coloredEulerianPoly_splits {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (coloredEulerianPoly r n).Splits := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · rcases n with _ | m
    · exact Splits.one
    · have hroots : ∀ k : ℕ, ∃ y : Fin k → ℝ, (∀ i, 0 < y i) ∧ StrictMono y ∧
          ∀ i, (coloredEulerianPoly 1 (k + 1)).eval (-(y i) ^ 1) = 0 := by
        intro k
        induction k with
        | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, Subsingleton.strictMono _, fun i ↦ i.elim0⟩
        | succ k ih =>
          obtain ⟨y, hy_pos, hy_mono, hy_root⟩ := ih
          exact exists_strictMono_pos_roots_succ le_rfl
            (natDegree_coloredEulerianPoly_one_succ_le k) (by omega) hy_pos hy_mono hy_root
      obtain ⟨y, hy_pos, hy_mono, hy_root⟩ := hroots m
      exact splits_of_pos_roots le_rfl
        (fun h0 ↦ (eval_one_coloredEulerianPoly_pos le_rfl (m + 1)).ne' (by rw [h0, eval_zero]))
        (natDegree_coloredEulerianPoly_one_succ_le m) hy_pos hy_mono hy_root
  · have hroots : ∀ k : ℕ, ∃ y : Fin k → ℝ, (∀ i, 0 < y i) ∧ StrictMono y ∧
        ∀ i, (coloredEulerianPoly r k).eval (-(y i) ^ r) = 0 := by
      intro k
      induction k with
      | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, Subsingleton.strictMono _, fun i ↦ i.elim0⟩
      | succ k ih =>
        obtain ⟨y, hy_pos, hy_mono, hy_root⟩ := ih
        exact exists_strictMono_pos_roots_succ hr (natDegree_coloredEulerianPoly_le hr k)
          (by nlinarith) hy_pos hy_mono hy_root
    obtain ⟨y, hy_pos, hy_mono, hy_root⟩ := hroots n
    exact splits_of_pos_roots hr
      (fun h0 ↦ (eval_one_coloredEulerianPoly_pos hr n).ne' (by rw [h0, eval_zero]))
      (natDegree_coloredEulerianPoly_le hr n) hy_pos hy_mono hy_root

/-- Standardized central limit theorem for `polyProbMeasure (coloredEulerianPoly r n)` (`r ≥ 1`). -/
theorem tendstoInDistribution_coloredEulerianPoly {r : ℕ} (hr : 1 ≤ r) :
    have : ∀ n, IsProbabilityMeasure (polyProbMeasure (coloredEulerianPoly r n)) :=
      fun n ↦ isProbabilityMeasure_polyProbMeasure (coeff_coloredEulerianPoly_nonneg hr n)
        (eval_one_coloredEulerianPoly_pos hr n)
    TendstoInDistribution
      (fun n (k : ℕ) ↦
        ((k : ℝ) - polyMean (coloredEulerianPoly r n)) / √(polyVariance (coloredEulerianPoly r n)))
      atTop id (fun n ↦ polyProbMeasure (coloredEulerianPoly r n)) (gaussianReal 0 1) := by
  have hvar : Tendsto (fun n ↦ polyVariance (coloredEulerianPoly r n)) atTop atTop := by
    have hlin : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / 12) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by positivity)
    exact hlin.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦
      (polyVariance_coloredEulerianPoly hr hn).symm)
  exact tendstoInDistribution_of_splits_polynomial (coloredEulerianPoly_splits hr)
    (coeff_coloredEulerianPoly_nonneg hr) (eval_one_coloredEulerianPoly_pos hr) hvar

/-- Finite-statistic transfer for `coloredEulerianPoly`: if `g n : Ω n → ℕ` on nonempty finsets
`S n` has generating polynomial `coloredEulerianPoly r n` eventually, its standardized sequence
converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_of_sum_pow_eq_coloredEulerianPoly {r : ℕ} (hr : 1 ≤ r)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, DiscreteMeasurableSpace (Ω n)]
    {S : (n : ℕ) → Finset (Ω n)} (hS : ∀ n, (S n).Nonempty) {g : (n : ℕ) → Ω n → ℕ}
    (hgen : ∀ᶠ n in atTop, ∑ ω ∈ S n, (X : ℝ[X]) ^ g n ω = coloredEulerianPoly r n)
    {μ σ : ℕ → ℝ}
    (hμ : ∀ᶠ n in atTop, μ n = ((n - 1 : ℕ) : ℝ) / 2 + ((r - 1 : ℕ) : ℝ) / (r : ℝ))
    (hσ : ∀ᶠ n in atTop, σ n = √(((n : ℝ) + 1) / 12)) :
    have : ∀ n, IsProbabilityMeasure (uniformFinsetMeasure (S n)) :=
      fun n ↦ isProbabilityMeasure_uniformFinsetMeasure (hS n)
    TendstoInDistribution (fun n ω ↦ ((g n ω : ℝ) - μ n) / σ n) atTop (id : ℝ → ℝ)
      (fun n ↦ uniformFinsetMeasure (S n)) (gaussianReal 0 1) := by
  have : ∀ n, IsProbabilityMeasure (uniformFinsetMeasure (S n)) :=
    fun n ↦ isProbabilityMeasure_uniformFinsetMeasure (hS n)
  have : ∀ n, IsProbabilityMeasure (polyProbMeasure (coloredEulerianPoly r n)) :=
    fun n ↦ isProbabilityMeasure_polyProbMeasure (coeff_coloredEulerianPoly_nonneg hr n)
      (eval_one_coloredEulerianPoly_pos hr n)
  have hbase := tendstoInDistribution_coloredEulerianPoly hr
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id, ?_⟩
  refine hbase.tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hgen, hμ, hσ] with n hn hgn hμn hσn
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.coe_mk]
  have hmap := (map_uniformFinsetMeasure_eq_polyProbMeasure (hS n) hgn.symm).2.2
  rw [← hmap, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1; ext ω
  simp only [Function.comp_apply, polyMean_coloredEulerianPoly hr (by omega : 1 ≤ n),
    polyVariance_coloredEulerianPoly hr hn, hμn, hσn]

end ColoredEulerian

/-! ### Discrete-Uniform Sum Moments and Lyapunov Central Limit Theorem (`r ≥ 1`) -/

section DiscreteUniformSumCLT

private lemma sum_range_cast_real (M : ℕ) :
    ∑ m ∈ Finset.range M, (m : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_sq_cast_real (M : ℕ) :
    ∑ m ∈ Finset.range M, (m : ℝ) ^ 2 =
      (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6 := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Mean of `Fin M` (`M ≥ 1`) under `uniformTypeMeasure (Fin M)` is `(M - 1) / 2`. -/
theorem integral_val_uniformTypeMeasure_fin {M : ℕ} (hM : 1 ≤ M) :
    ∫ i : Fin M, (i.val : ℝ) ∂(uniformTypeMeasure (Fin M)) = ((M : ℝ) - 1) / 2 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_uniformTypeMeasure, Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun m ↦ (m : ℝ)),
    sum_range_cast_real]
  field_simp [hM_ne]

/-- Second central moment of `Fin M` (`M ≥ 1`) under `uniformTypeMeasure (Fin M)` is
`(M ^ 2 - 1) / 12`. -/
theorem integral_sub_mean_sq_uniformTypeMeasure_fin {M : ℕ} (hM : 1 ≤ M) :
    ∫ i : Fin M, ((i.val : ℝ) - ((M : ℝ) - 1) / 2) ^ 2 ∂(uniformTypeMeasure (Fin M)) =
      ((M : ℝ) ^ 2 - 1) / 12 := by
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexpand : ∀ i : Fin M, ((i.val : ℝ) - ((M : ℝ) - 1) / 2) ^ 2 =
      (i.val : ℝ) ^ 2 - ((M : ℝ) - 1) * (i.val : ℝ) + (((M : ℝ) - 1) / 2) ^ 2 :=
    fun i ↦ by ring
  simp_rw [hexpand, integral_uniformTypeMeasure, Fintype.card_fin, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Fin.sum_univ_eq_sum_range (fun m ↦ (m : ℝ) ^ 2),
    Fin.sum_univ_eq_sum_range (fun m ↦ (m : ℝ)), sum_range_sq_cast_real, sum_range_cast_real]
  field_simp [hM_ne]
  ring

/-- Exact closed form for the sum of discrete-uniform means $\sum_{k < n} (r(k + 1) - 1) / 2$. -/
theorem sum_uniformBlock_mean (r n : ℕ) :
    (∑ k : Fin n, (((r * (k.val + 1) : ℕ) : ℝ) - 1) / 2) =
      ((r : ℝ) * (n : ℝ) * ((n : ℝ) + 1) - 2 * (n : ℝ)) / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    push_cast; ring

/-- Exact closed form for the sum of discrete-uniform variances
$\sum_{k < n} ((r(k + 1))^2 - 1) / 12$. -/
theorem sum_uniformBlock_variance (r n : ℕ) :
    (∑ k : Fin n, ((((r * (k.val + 1) : ℕ) : ℝ) ^ 2 - 1) / 12)) =
      ((r : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) - 6 * (n : ℝ)) / 72 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    push_cast; ring

/-- On a finite product of nonempty finite types, `uniformTypeMeasure` coincides with the product
measure `Measure.pi` of coordinate `uniformTypeMeasure`s. -/
theorem uniformTypeMeasure_pi_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ι → Type*)
    [∀ i, Fintype (β i)] [∀ i, MeasurableSpace (β i)] [∀ i, DiscreteMeasurableSpace (β i)] :
    uniformTypeMeasure (∀ i, β i) = Measure.pi (fun i ↦ uniformTypeMeasure (β i)) := by
  apply measure_eq_of_forall_real_singleton
  intro u
  rw [uniformTypeMeasure_real_singleton, Fintype.card_pi, Nat.cast_prod]
  have hsing : ({u} : Set (∀ i, β i)) = Set.univ.pi (fun i ↦ {u i}) := by
    ext v; simp [funext_iff]
  rw [hsing, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, uniformTypeMeasure_real_singleton, one_div, Finset.prod_inv_distrib]

/-- Exact expectation of $\sum_{k < n} u_k$ on $\prod_{k < n} \mathrm{Fin}(r(k + 1))$ (`r ≥ 1`). -/
theorem mean_sum_uniformBlock {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∫ u : (∀ k : Fin n, Fin (r * (k.val + 1))), (∑ k : Fin n, ((u k).val : ℝ))
      ∂(uniformTypeMeasure (∀ k : Fin n, Fin (r * (k.val + 1)))) =
      ((r : ℝ) * (n : ℝ) * ((n : ℝ) + 1) - 2 * (n : ℝ)) / 4 := by
  have : ∀ k : Fin n, Nonempty (Fin (r * (k.val + 1))) :=
    fun k ↦ ⟨⟨0, Nat.mul_pos hr (Nat.succ_pos k.val)⟩⟩
  rw [uniformTypeMeasure_pi_eq, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
    ← sum_uniformBlock_mean r n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpres := measurePreserving_eval
    (fun j : Fin n ↦ uniformTypeMeasure (Fin (r * (j.val + 1)))) k
  conv_rhs => rw [← integral_val_uniformTypeMeasure_fin (Nat.mul_pos hr (Nat.succ_pos k.val)),
    ← hpres.map_eq]
  exact (integral_map (φ := fun u : (∀ j : Fin n, Fin (r * (j.val + 1))) ↦ u k)
    (f := fun i : Fin (r * (k.val + 1)) ↦ (i.val : ℝ))
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm

/-- Exact variance of $\sum_{k < n} u_k$ on $\prod_{k < n} \mathrm{Fin}(r(k + 1))$ (`r ≥ 1`). -/
theorem variance_sum_uniformBlock {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    variance (fun u : (∀ k : Fin n, Fin (r * (k.val + 1))) ↦ ∑ k : Fin n, ((u k).val : ℝ))
      (uniformTypeMeasure (∀ k : Fin n, Fin (r * (k.val + 1)))) =
      ((r : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) - 6 * (n : ℝ)) / 72 := by
  have : ∀ k : Fin n, Nonempty (Fin (r * (k.val + 1))) :=
    fun k ↦ ⟨⟨0, Nat.mul_pos hr (Nat.succ_pos k.val)⟩⟩
  let P_pi := Measure.pi (fun k : Fin n ↦ uniformTypeMeasure (Fin (r * (k.val + 1))))
  rw [uniformTypeMeasure_pi_eq]
  change variance (fun u ↦ ∑ k : Fin n, ((u k).val : ℝ)) P_pi = _
  have hindep : iIndepFun (fun (k : Fin n) (u : ∀ j : Fin n, Fin (r * (j.val + 1))) ↦
      ((u k).val : ℝ)) P_pi :=
    iIndepFun_pi (μ := fun k : Fin n ↦ uniformTypeMeasure (Fin (r * (k.val + 1))))
      (X := fun k (i : Fin (r * (k.val + 1))) ↦ (i.val : ℝ))
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
  rw [show (fun u : (∀ j : Fin n, Fin (r * (j.val + 1))) ↦ ∑ k : Fin n, ((u k).val : ℝ)) =
      ∑ k ∈ (Finset.univ : Finset (Fin n)), fun u ↦ ((u k).val : ℝ) by ext u; simp,
    IndepFun.variance_sum (fun k _ ↦ MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
      (r * (k.val + 1)) (.of_forall fun u ↦ by
        simp only [Real.norm_eq_abs, Nat.abs_cast]
        exact_mod_cast (u k).isLt.le))
      (fun i _ j _ hij ↦ hindep.indepFun hij),
    ← sum_uniformBlock_variance r n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hM : 1 ≤ r * (k.val + 1) := Nat.mul_pos hr (Nat.succ_pos k.val)
  have hpres := measurePreserving_eval
    (fun j : Fin n ↦ uniformTypeMeasure (Fin (r * (j.val + 1)))) k
  let ν := (uniformTypeMeasure (Fin (r * (k.val + 1)))).map
    (fun i : Fin (r * (k.val + 1)) ↦ (i.val : ℝ))
  have hlaw : HasLaw (fun u : (∀ j : Fin n, Fin (r * (j.val + 1))) ↦ ((u k).val : ℝ)) ν P_pi :=
    ⟨Measurable.of_discrete.aemeasurable, by
      dsimp only [ν]
      rw [← hpres.map_eq, Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl⟩
  have hlaw_id : HasLaw (fun i : Fin (r * (k.val + 1)) ↦ (i.val : ℝ)) ν
      (uniformTypeMeasure (Fin (r * (k.val + 1)))) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  rw [hlaw.variance_eq, ← hlaw_id.variance_eq, variance_eq_integral hlaw_id.aemeasurable,
    integral_val_uniformTypeMeasure_fin hM]
  exact integral_sub_mean_sq_uniformTypeMeasure_fin hM

private lemma uniformBlock_var_lower_bound {r : ℕ} (hr : 1 ≤ r) {n : ℕ} (hn : 2 ≤ n) :
    (r : ℝ) ^ 2 * (n : ℝ) ^ 3 / 72 ≤
      ((r : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) - 6 * (n : ℝ)) / 72 := by
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hpoly : 6 ≤ (r : ℝ) ^ 2 * ((n : ℝ) ^ 2 + 3 * (n : ℝ) + 1) := by nlinarith
  have hprod : 6 * (n : ℝ) ≤ (r : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) ^ 2 + 3 * (n : ℝ) + 1) := by
    nlinarith
  linarith

/-- Standardized central limit theorem for $\sum_{k < n} u_k$ under the uniform measure on
$\prod_{k < n} \mathrm{Fin}(r(k + 1))$ (`r ≥ 1`), proved via Lyapunov's fourth-moment criterion. -/
theorem tendstoInDistribution_sum_uniformBlock {r : ℕ} (hr : 1 ≤ r) :
    have : ∀ n, Nonempty (∀ k : Fin n, Fin (r * (k.val + 1))) :=
      fun _ ↦ ⟨fun k ↦ ⟨0, Nat.mul_pos hr (Nat.succ_pos k.val)⟩⟩
    TendstoInDistribution
      (fun (n : ℕ) (u : ∀ k : Fin n, Fin (r * (k.val + 1))) ↦
        ((∑ k : Fin n, ((u k).val : ℝ)) -
          ((r : ℝ) * (n : ℝ) * ((n : ℝ) + 1) - 2 * (n : ℝ)) / 4) /
          √(((r : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) - 6 * (n : ℝ)) / 72))
      atTop (id : ℝ → ℝ)
      (fun n ↦ uniformTypeMeasure (∀ k : Fin n, Fin (r * (k.val + 1)))) (gaussianReal 0 1) := by
  have : ∀ n, Nonempty (∀ k : Fin n, Fin (r * (k.val + 1))) :=
    fun _ ↦ ⟨fun k ↦ ⟨0, Nat.mul_pos hr (Nat.succ_pos k.val)⟩⟩
  have : ∀ n (k : Fin n), Nonempty (Fin (r * (k.val + 1))) :=
    fun _ k ↦ ⟨⟨0, Nat.mul_pos hr (Nat.succ_pos k.val)⟩⟩
  let v : ℕ → ℝ := fun n ↦
    ((r : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) - 6 * (n : ℝ)) / 72
  let P : (n : ℕ) → Measure (∀ k : Fin n, Fin (r * (k.val + 1))) :=
    fun n ↦ uniformTypeMeasure (∀ k : Fin n, Fin (r * (k.val + 1)))
  let X : (n : ℕ) → ℕ → (∀ k : Fin n, Fin (r * (k.val + 1))) → ℝ := fun n j u ↦
    if h : j < n then
      (((u ⟨j, h⟩).val : ℝ) - (((r * (j + 1) : ℕ) : ℝ) - 1) / 2) / √(v n)
    else 0
  have hX_meas : ∀ n, ∀ j < n, AEStronglyMeasurable (X n j) (P n) :=
    fun _ _ _ ↦ Measurable.of_discrete.aestronglyMeasurable
  have hX_int : ∀ n, ∀ j < n, Integrable (fun u ↦ |X n j u| ^ (2 + (2 : ℝ))) (P n) :=
    fun _ _ _ ↦ Integrable.of_finite
  have hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n) := fun n ↦ by
    dsimp only [P]
    rw [uniformTypeMeasure_pi_eq]
    let φ : Finset.range n → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    refine (((iIndepFun_pi (μ := fun k : Fin n ↦ uniformTypeMeasure (Fin (r * (k.val + 1))))
      (X := fun k ↦ (id : Fin (r * (k.val + 1)) → Fin (r * (k.val + 1))))
      fun _ ↦ aemeasurable_id).precomp
      (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h) : Function.Injective φ)).comp
      (fun j i ↦ ((i.val : ℝ) - (((r * ((φ j).val + 1) : ℕ) : ℝ) - 1) / 2) / √(v n))
      (fun _ ↦ Measurable.of_discrete)).congr fun j ↦
        Eventually.of_forall fun u ↦ by simp [Finset.restrict, X, φ, Finset.mem_range.mp j.2]
  have hmean : ∀ n, ∀ j < n, ∫ u, X n j u ∂(P n) = 0 := fun n j hj ↦ by
    have : Nonempty (Fin (r * (j + 1))) := ⟨⟨0, Nat.mul_pos hr (Nat.succ_pos j)⟩⟩
    dsimp only [P]
    rw [uniformTypeMeasure_pi_eq]
    have hpres := measurePreserving_eval
      (fun k : Fin n ↦ uniformTypeMeasure (Fin (r * (k.val + 1)))) ⟨j, hj⟩
    let g₁ : Fin (r * (j + 1)) → ℝ := fun i ↦
      ((i.val : ℝ) - (((r * (j + 1) : ℕ) : ℝ) - 1) * 2⁻¹) * (√(v n))⁻¹
    have hrew : X n j = fun u ↦ g₁ (u ⟨j, hj⟩) := by
      ext u; simp [X, hj, g₁, div_eq_mul_inv]
    rw [hrew, ← integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, hpres.map_eq]
    dsimp only [g₁]
    rw [integral_mul_const, integral_sub Integrable.of_finite (integrable_const _),
      integral_val_uniformTypeMeasure_fin (Nat.mul_pos hr (Nat.succ_pos j)), integral_const,
      probReal_univ, smul_eq_mul, one_mul, div_eq_mul_inv, sub_self, zero_mul]
  have hv_pos : ∀ {n : ℕ}, 2 ≤ n → 0 < v n := fun {n} hn ↦ by
    have hlo := uniformBlock_var_lower_bound hr hn
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hn_pos : (0 : ℝ) < n := by positivity
    exact lt_of_lt_of_le (by positivity) hlo
  have hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ u, X n j u ^ 2 ∂(P n))
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
    dsimp only
    symm
    have hvn : 0 < v n := hv_pos hn
    have hterm : ∀ j ∈ Finset.range n, ∫ u, X n j u ^ 2 ∂(P n) =
        (if h : j < n then ((((r * (j + 1) : ℕ) : ℝ) ^ 2 - 1) / 12) else 0) / v n := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have : Nonempty (Fin (r * (j + 1))) := ⟨⟨0, Nat.mul_pos hr (Nat.succ_pos j)⟩⟩
      dsimp only [P]
      rw [uniformTypeMeasure_pi_eq]
      have hpres := measurePreserving_eval
        (fun k : Fin n ↦ uniformTypeMeasure (Fin (r * (k.val + 1)))) ⟨j, hjn⟩
      let g₂ : Fin (r * (j + 1)) → ℝ := fun i ↦
        ((i.val : ℝ) - (((r * (j + 1) : ℕ) : ℝ) - 1) / 2) ^ 2 * (v n)⁻¹
      have hrew : (fun u ↦ X n j u ^ 2) = fun u ↦ g₂ (u ⟨j, hjn⟩) := by
        ext u
        dsimp only [X, g₂]
        rw [dite_eq_left hjn, div_pow, Real.sq_sqrt hvn.le, div_eq_mul_inv]
      rw [hrew, ← integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable, hpres.map_eq]
      dsimp only [g₂]
      rw [integral_mul_const, integral_sub_mean_sq_uniformTypeMeasure_fin
        (Nat.mul_pos hr (Nat.succ_pos j))]
      simp [hjn, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
      show (∑ j ∈ Finset.range n, if h : j < n then ((((r * (j + 1) : ℕ) : ℝ) ^ 2 - 1) / 12)
        else 0) = v n by
        dsimp only [v]
        rw [← sum_uniformBlock_variance r n, Finset.sum_fin_eq_sum_range],
      div_self hvn.ne', NNReal.coe_one]
  have hlyap : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ u, |X n j u| ^ (2 + (2 : ℝ)) ∂(P n))
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ (5184 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (5184 : ℝ)
    refine squeeze_zero'
      (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_) hdom
    have hvn : 0 < v n := hv_pos hn
    have hlo : (r : ℝ) ^ 2 * (n : ℝ) ^ 3 / 72 ≤ v n := uniformBlock_var_lower_bound hr hn
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hn_pos : (0 : ℝ) < n := by positivity
    have hterm_le : ∀ j ∈ Finset.range n,
        ∫ u, |X n j u| ^ (2 + (2 : ℝ)) ∂(P n) ≤ ((r : ℝ) * (n : ℝ)) ^ 4 / v n ^ 2 := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      refine (integral_mono Integrable.of_finite
        (integrable_const (((r : ℝ) * (n : ℝ)) ^ 4 / v n ^ 2)) fun u ↦ ?_).trans_eq ?_
      · have h22 : (2 : ℝ) + 2 = ((4 : ℕ) : ℝ) := by norm_num
        rw [h22, Real.rpow_natCast]
        have habs : |X n j u| ≤ ((r : ℝ) * (n : ℝ)) / √(v n) := by
          simp only [X, hjn, ↓reduceDIte, abs_div, abs_of_pos (Real.sqrt_pos.mpr hvn)]
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have hu_lt : ((u ⟨j, hjn⟩).val : ℝ) < ((r * (j + 1) : ℕ) : ℝ) :=
            Nat.cast_lt.mpr (u ⟨j, hjn⟩).isLt
          have hu_nn : (0 : ℝ) ≤ (u ⟨j, hjn⟩).val := Nat.cast_nonneg _
          have hM_le : ((r * (j + 1) : ℕ) : ℝ) ≤ (r : ℝ) * (n : ℝ) := by
            push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hjn) hr_pos.le
          have hM1 : (1 : ℝ) ≤ ((r * (j + 1) : ℕ) : ℝ) :=
            Nat.one_le_cast.mpr (Nat.mul_pos hr (Nat.succ_pos j))
          rw [abs_le]; constructor <;> linarith
        calc |X n j u| ^ 4 ≤ (((r : ℝ) * (n : ℝ)) / √(v n)) ^ 4 :=
              pow_le_pow_left₀ (abs_nonneg _) habs 4
          _ = ((r : ℝ) * (n : ℝ)) ^ 4 / (√(v n) ^ 2) ^ 2 := by rw [div_pow, ← pow_mul]
          _ = ((r : ℝ) * (n : ℝ)) ^ 4 / v n ^ 2 := by rw [Real.sq_sqrt hvn.le]
      · rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    calc ∑ j ∈ Finset.range n, ∫ u, |X n j u| ^ (2 + (2 : ℝ)) ∂(P n)
        ≤ ∑ _j ∈ Finset.range n, ((r : ℝ) * (n : ℝ)) ^ 4 / v n ^ 2 :=
          Finset.sum_le_sum hterm_le
      _ = (n : ℝ) * (((r : ℝ) * (n : ℝ)) ^ 4 / v n ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (((r : ℝ) * (n : ℝ)) ^ 4 / ((r : ℝ) ^ 2 * (n : ℝ) ^ 3 / 72) ^ 2) := by
          gcongr
      _ = 5184 / (n : ℝ) := by field_simp [hr_pos.ne', hn_pos.ne']; ring
  have hclt := tendstoInDistribution_sum_of_lyapunov (by norm_num : (0 : ℝ) < 2)
    hX_meas hX_int hlyap hindep hmean hvar (HasLaw.id (μ := gaussianReal 0 1))
  refine hclt.congr (fun n ↦ Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [← sum_uniformBlock_mean r n, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  simp [X, hjn, v]

end DiscreteUniformSumCLT

end Papers.arxiv_2508_02432
