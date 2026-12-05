module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On the Orthorecursive
   Expansion of Unity", arXiv:2505.09645, https://arxiv.org/abs/2505.09645. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Greedy Hilbert-Space Orthorecursive Expansion and Rational Recurrence

This module formalizes Section 1 of Benoit Cloitre's *On the Orthorecursive Expansion of Unity*
(`arXiv:2505.09645`), establishing:
1. Lukashenko's greedy orthorecursive remainder sequence `orthorecursiveRemainder` in an arbitrary
   real inner product space (`Submodule.starProjection`), with orthogonality and Pythagoras'
   identity.
2. The rational orthorecursive coefficients `(c_n)` (`orthorecursiveCoeff`) and partial sums `(C_N)`
   (`orthorecursivePartialSum`) satisfying `\sum_{k=0}^N c_k / (N + k + 1) = 0` for `N ≥ 1`.
3. The genuine `L²([0, 1])` realization (`unitIntervalPowL2`, `unitIntervalOneL2`,
   `unitIntervalMonomialL2`, `orthorecursiveRemainder_unitIntervalOneL2`) and the unconditional
   elementary `L²` Cauchy--Schwarz bound `|c_N| ≤ 3 N^{-1/2}` (`N ≥ 2`), giving `c_n = O(n^{-1/2})`.

## Main declarations

- `Papers.arxiv_2505_09645.orthorecursiveRemainder`: greedy orthorecursive remainder sequence.
- `Papers.arxiv_2505_09645.orthorecursiveCoeff`: coefficients `(c_n)_{n ≥ 0}` with `c_0 = 1`.
- `Papers.arxiv_2505_09645.orthorecursivePartialSum`: partial sums `C_N = ∑_{k=0}^N c_k`.
- `Papers.arxiv_2505_09645.unitIntervalPowL2`, `unitIntervalOneL2`, `unitIntervalMonomialL2`,
  `orthorecursiveRemainder_unitIntervalOneL2`: `L²([0, 1])` realization of `1` against
  `{x, x², x³, …}`.
- `Papers.arxiv_2505_09645.abs_orthorecursiveCoeff_le_three_div_sqrt`,
  `Papers.arxiv_2505_09645.orthorecursiveCoeff_isBigO_rpow_neg_half`: elementary unconditional
  `O(n^{-1/2})` coefficient bound.

## Source correspondence

- Section 1: `orthorecursiveRemainder`, `orthorecursiveCoeff`,
  `sum_orthorecursiveCoeff_div_eq_zero`, `exists_rat_orthorecursiveCoeff`,
  `orthorecursivePartialSum`, `orthorecursiveRemainder_unitIntervalOneL2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2505_09645

/-! ### 1. Greedy Hilbert-space orthorecursive expansion -/

section OrthorecursiveRemainder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Greedy Lukashenko orthorecursive remainder sequence of `v` with respect to `(u_n)_{n ≥ 0}` in a
real inner product space: `r_0 = v` and `r_{n + 1} = r_n - P_{\mathrm{span}\{u_n\}}(r_n)`. -/
def orthorecursiveRemainder (v : H) (u : ℕ → H) : ℕ → H
  | 0 => v
  | n + 1 =>
    let r := orthorecursiveRemainder v u n
    r - (Submodule.span ℝ {u n}).starProjection r

@[simp, grind =]
theorem orthorecursiveRemainder_zero (v : H) (u : ℕ → H) :
    orthorecursiveRemainder v u 0 = v := by rw [orthorecursiveRemainder]

/-- Step recurrence for `orthorecursiveRemainder` via `Submodule.starProjection`. -/
@[grind =]
theorem orthorecursiveRemainder_succ (v : H) (u : ℕ → H) (n : ℕ) :
    orthorecursiveRemainder v u (n + 1) =
      orthorecursiveRemainder v u n -
        (Submodule.span ℝ {u n}).starProjection (orthorecursiveRemainder v u n) := by
  rw [orthorecursiveRemainder]

/-- Explicit rank-one coefficient formula for the orthorecursive remainder step:
`r_{n + 1} = r_n - (⟪r_n, u_n⟫ / ‖u_n‖^2) • u_n`. -/
theorem orthorecursiveRemainder_succ_eq_sub_smul (v : H) (u : ℕ → H) (n : ℕ) :
    orthorecursiveRemainder v u (n + 1) =
      orthorecursiveRemainder v u n -
        (inner ℝ (orthorecursiveRemainder v u n) (u n) / ‖u n‖ ^ 2) • u n := by
  rw [orthorecursiveRemainder_succ, Submodule.starProjection_singleton, real_inner_comm]; rfl

/-- At step `n + 1`, the orthorecursive remainder `r_{n + 1}` is orthogonal to `u_n`. -/
@[simp]
theorem inner_orthorecursiveRemainder_succ_right (v : H) (u : ℕ → H) (n : ℕ) :
    inner ℝ (orthorecursiveRemainder v u (n + 1)) (u n) = 0 := by
  rw [orthorecursiveRemainder_succ]
  exact Submodule.starProjection_inner_eq_zero _ _ (Submodule.mem_span_singleton_self (u n))

@[simp]
theorem inner_orthorecursiveRemainder_succ_left (v : H) (u : ℕ → H) (n : ℕ) :
    inner ℝ (u n) (orthorecursiveRemainder v u (n + 1)) = 0 := by
  rw [real_inner_comm, inner_orthorecursiveRemainder_succ_right]

/-- Pythagorean identity for a single greedy orthorecursive projection step. -/
theorem norm_sq_orthorecursiveRemainder_succ (v : H) (u : ℕ → H) (n : ℕ) :
    ‖orthorecursiveRemainder v u (n + 1)‖ ^ 2 +
        ‖(Submodule.span ℝ {u n}).starProjection (orthorecursiveRemainder v u n)‖ ^ 2 =
      ‖orthorecursiveRemainder v u n‖ ^ 2 := by
  have hpyth := (Submodule.span ℝ {u n}).norm_sq_eq_add_norm_sq_starProjection
    (orthorecursiveRemainder v u n)
  rw [Submodule.starProjection_orthogonal_val, ← orthorecursiveRemainder_succ] at hpyth
  linarith

/-- Greedy orthorecursive remainder norms are monotonically nonincreasing: `‖r_N‖ ≤ ‖v‖`. -/
theorem norm_orthorecursiveRemainder_le (v : H) (u : ℕ → H) (N : ℕ) :
    ‖orthorecursiveRemainder v u N‖ ≤ ‖v‖ := by
  have hsq : ‖orthorecursiveRemainder v u N‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    induction N with
    | zero => simp
    | succ n ih =>
      have hstep := norm_sq_orthorecursiveRemainder_succ v u n
      have hnn : 0 ≤ ‖(Submodule.span ℝ {u n}).starProjection
          (orthorecursiveRemainder v u n)‖ ^ 2 := sq_nonneg _
      linarith
  exact le_of_sq_le_sq hsq (norm_nonneg v)

end OrthorecursiveRemainder

/-! ### 2. Orthorecursive coefficients `(c_n)` and partial sums `(C_N)` -/

/-- Rational coefficients `(c_n)_{n ≥ 0}` of the orthorecursive expansion of `1` on `[0, 1]` with
respect to `{x, x², x³, …}`, defined recursively by `c_0 = 1` and
`c_N = -(2N + 1) ∑_{k=0}^{N-1} c_k / (N + k + 1)` for `N ≥ 1`. -/
def orthorecursiveCoeff : ℕ → ℝ
  | 0 => 1
  | N + 1 =>
    -(2 * ((N + 1 : ℕ) : ℝ) + 1) *
      (Finset.range (N + 1)).attach.sum fun ⟨k, hk⟩ ↦
        have : k < N + 1 := Finset.mem_range.mp hk
        orthorecursiveCoeff k / (((N + 1 : ℕ) : ℝ) + (k : ℝ) + 1)

@[simp, grind =]
theorem orthorecursiveCoeff_zero : orthorecursiveCoeff 0 = 1 := by
  unfold orthorecursiveCoeff; rfl

/-- Explicit recurrence step for `orthorecursiveCoeff` at `N + 1`. -/
theorem orthorecursiveCoeff_succ (N : ℕ) :
    orthorecursiveCoeff (N + 1) =
      -(2 * (N + 1 : ℝ) + 1) *
        ∑ k ∈ Finset.range (N + 1), orthorecursiveCoeff k / ((N + 1 : ℝ) + k + 1) := by
  conv_lhs => unfold orthorecursiveCoeff
  rw [Finset.sum_attach (Finset.range (N + 1))
    (fun k ↦ orthorecursiveCoeff k / (((N + 1 : ℕ) : ℝ) + (k : ℝ) + 1))]
  push_cast; rfl

/-- Unfolding characterization of `orthorecursiveCoeff` for arbitrary `n : ℕ`. -/
theorem orthorecursiveCoeff_def (n : ℕ) :
    orthorecursiveCoeff n =
      if n = 0 then 1
      else -(2 * (n : ℝ) + 1) *
        ∑ k ∈ Finset.range n, orthorecursiveCoeff k / ((n : ℝ) + k + 1) := by
  cases n with
  | zero => simp
  | succ N =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, orthorecursiveCoeff_succ]
    push_cast; rfl

/-- Recurrence formula for `orthorecursiveCoeff N` for `1 ≤ N`. -/
theorem orthorecursiveCoeff_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    orthorecursiveCoeff N =
      -(2 * (N : ℝ) + 1) * ∑ k ∈ Finset.range N, orthorecursiveCoeff k / ((N : ℝ) + k + 1) := by
  rw [orthorecursiveCoeff_def]
  split_ifs with h0
  · omega
  · rfl

/-- Defining Hilbert-matrix orthogonality relation `\sum_{k=0}^N c_k / (N + k + 1) = 0` for all
`N ≥ 1`. -/
theorem sum_orthorecursiveCoeff_div_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), orthorecursiveCoeff k / ((N : ℝ) + k + 1) = 0 := by
  rw [Finset.sum_range_succ, orthorecursiveCoeff_of_one_le hN]
  have hden : (N : ℝ) + (N : ℝ) + 1 = 2 * (N : ℝ) + 1 := by ring
  have hne : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
  rw [hden, neg_mul, neg_div, mul_div_cancel_left₀ _ hne, add_neg_cancel]

/-- Every orthorecursive coefficient `c_n` is rational. -/
theorem exists_rat_orthorecursiveCoeff (n : ℕ) : ∃ q : ℚ, orthorecursiveCoeff n = q := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨1, by simp⟩
    | succ N =>
      choose q hq using fun (k : Fin (N + 1)) ↦ ih k.1 k.2
      refine ⟨-(2 * (N + 1 : ℚ) + 1) *
        ∑ k : Fin (N + 1), q k / ((N + 1 : ℚ) + (k.1 : ℚ) + 1), ?_⟩
      rw [orthorecursiveCoeff_succ, ← Fin.sum_univ_eq_sum_range]
      push_cast
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hq k]

/-- First orthorecursive coefficient `c_1 = -3 / 2`. -/
@[simp]
theorem orthorecursiveCoeff_one : orthorecursiveCoeff 1 = -3 / 2 := by
  rw [orthorecursiveCoeff_succ]; norm_num

/-- Second orthorecursive coefficient `c_2 = 5 / 24` (from `1/3 + (-3/2)/4 + c_2/5 = 0`). -/
@[simp]
theorem orthorecursiveCoeff_two : orthorecursiveCoeff 2 = 5 / 24 := by
  rw [orthorecursiveCoeff_succ, Finset.sum_range_succ, Finset.sum_range_one,
    orthorecursiveCoeff_zero, orthorecursiveCoeff_one]
  norm_num

/-- Partial sums `C_N := ∑_{k=0}^N c_k` of the orthorecursive coefficients. -/
def orthorecursivePartialSum (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), orthorecursiveCoeff k

/-- Definitional unfolding of `orthorecursivePartialSum`. -/
theorem orthorecursivePartialSum_def (N : ℕ) :
    orthorecursivePartialSum N = ∑ k ∈ Finset.range (N + 1), orthorecursiveCoeff k := (rfl)

@[simp, grind =]
theorem orthorecursivePartialSum_zero : orthorecursivePartialSum 0 = 1 := by
  simp [orthorecursivePartialSum_def]

/-- Step recurrence `C_{N + 1} = C_N + c_{N + 1}` for the orthorecursive partial sums. -/
theorem orthorecursivePartialSum_succ (N : ℕ) :
    orthorecursivePartialSum (N + 1) =
      orthorecursivePartialSum N + orthorecursiveCoeff (N + 1) := by
  simp [orthorecursivePartialSum_def, Finset.sum_range_succ]

/-! ### 3. Genuine `L²([0, 1])` realization and elementary `O(n^{-1/2})` decay -/

private theorem memLp_pow_unitInterval (k : ℕ) :
    MemLp (fun x : ℝ ↦ x ^ k) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : Fact (volume (Set.Icc (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
  exact pow_le_one₀ hx.1 hx.2

private theorem memLp_one_unitInterval :
    MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : Fact (volume (Set.Icc (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  exact memLp_const (1 : ℝ)

/-- The monomial `x ↦ x ^ k` (`k ≥ 0`) as an element of the Hilbert space `L²([0, 1])`. -/
def unitIntervalPowL2 (k : ℕ) : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (memLp_pow_unitInterval k).toLp (fun x : ℝ ↦ x ^ k)

/-- The constant function `1` as an element of the Hilbert space `L²([0, 1])`. -/
def unitIntervalOneL2 : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  memLp_one_unitInterval.toLp (fun _ : ℝ ↦ (1 : ℝ))

/-- The positive-degree monomial system `u_n(x) = x ^ (n + 1)` (`n ≥ 0`, representing
`{x, x², x³, …}`) in `L²([0, 1])`. -/
def unitIntervalMonomialL2 (n : ℕ) : Lp ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  unitIntervalPowL2 (n + 1)

/-- Definitional unfolding of `unitIntervalMonomialL2`. -/
theorem unitIntervalMonomialL2_def (n : ℕ) :
    unitIntervalMonomialL2 n = unitIntervalPowL2 (n + 1) := (rfl)

/-- Almost-everywhere representative of `unitIntervalPowL2 k` on `[0, 1]`. -/
theorem coeFn_unitIntervalPowL2 (k : ℕ) :
    (unitIntervalPowL2 k : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun x : ℝ ↦ x ^ k :=
  (memLp_pow_unitInterval k).coeFn_toLp

/-- Almost-everywhere representative of `unitIntervalOneL2` on `[0, 1]`. -/
theorem coeFn_unitIntervalOneL2 :
    (unitIntervalOneL2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun _ : ℝ ↦ (1 : ℝ) :=
  memLp_one_unitInterval.coeFn_toLp

/-- Almost-everywhere representative of `unitIntervalMonomialL2 n` on `[0, 1]`. -/
theorem coeFn_unitIntervalMonomialL2 (n : ℕ) :
    (unitIntervalMonomialL2 n : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun x : ℝ ↦ x ^ (n + 1) :=
  coeFn_unitIntervalPowL2 (n + 1)

@[simp, grind =]
theorem unitIntervalPowL2_zero : unitIntervalPowL2 0 = unitIntervalOneL2 := by
  rw [unitIntervalPowL2, unitIntervalOneL2, MemLp.toLp_eq_toLp_iff]
  exact Eventually.of_forall fun x ↦ pow_zero x

/-- Hilbert-matrix inner product `⟪x^j, x^k⟫_{L²([0, 1])} = 1 / (j + k + 1)` in `L²([0, 1])`. -/
@[simp, grind =]
theorem inner_unitIntervalPowL2 (j k : ℕ) :
    inner ℝ (unitIntervalPowL2 j) (unitIntervalPowL2 k) = 1 / ((j : ℝ) + k + 1) := by
  rw [L2.inner_def]
  have hae : (fun x : ℝ ↦ inner ℝ (unitIntervalPowL2 j x) (unitIntervalPowL2 k x)) =ᵐ[
      volume.restrict (Set.Icc (0 : ℝ) 1)] fun x : ℝ ↦ x ^ (j + k) := by
    filter_upwards [coeFn_unitIntervalPowL2 j, coeFn_unitIntervalPowL2 k] with x hxj hxk
    rw [hxj, hxk, RCLike.inner_apply, conj_trivial, pow_add, mul_comm]
  rw [integral_congr_ae hae, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  have hpos : 0 < j + k + 1 := by omega
  rw [one_pow, zero_pow hpos.ne', sub_zero]
  push_cast; rfl

@[simp, grind =]
theorem norm_sq_unitIntervalPowL2 (k : ℕ) :
    ‖unitIntervalPowL2 k‖ ^ 2 = 1 / (2 * (k : ℝ) + 1) := by
  rw [← real_inner_self_eq_norm_sq, inner_unitIntervalPowL2]; ring

@[simp]
theorem norm_sq_unitIntervalMonomialL2 (n : ℕ) :
    ‖unitIntervalMonomialL2 n‖ ^ 2 = 1 / (2 * ((n : ℝ) + 1) + 1) := by
  rw [unitIntervalMonomialL2_def, norm_sq_unitIntervalPowL2]; push_cast; rfl

/-- Norm of the constant function `1` in `L²([0, 1])`. -/
@[simp]
theorem norm_unitIntervalOneL2 : ‖unitIntervalOneL2‖ = 1 := by
  have hsq : ‖unitIntervalOneL2‖ ^ 2 = 1 := by
    rw [← unitIntervalPowL2_zero, norm_sq_unitIntervalPowL2]; norm_num
  nlinarith [norm_nonneg unitIntervalOneL2]

/-- **Genuine `L²([0, 1])` characterization of `(c_k)`**: Lukashenko's greedy orthorecursive
remainder of the constant function `1` with respect to `{x, x², x³, …}` in `L²([0, 1])` after `N`
projections is `∑_{k=0}^N c_k x^k`. -/
theorem orthorecursiveRemainder_unitIntervalOneL2 (N : ℕ) :
    orthorecursiveRemainder unitIntervalOneL2 unitIntervalMonomialL2 N =
      ∑ k ∈ Finset.range (N + 1), orthorecursiveCoeff k • unitIntervalPowL2 k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [orthorecursiveRemainder_succ_eq_sub_smul, ih, norm_sq_unitIntervalMonomialL2,
      unitIntervalMonomialL2_def, sum_inner]
    have hinner :
        (∑ k ∈ Finset.range (N + 1),
            inner ℝ (orthorecursiveCoeff k • unitIntervalPowL2 k)
              (unitIntervalPowL2 (N + 1))) =
          ∑ k ∈ Finset.range (N + 1),
            orthorecursiveCoeff k / ((N + 1 : ℝ) + k + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_left, inner_unitIntervalPowL2]; push_cast; ring
    rw [hinner]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [orthorecursiveCoeff_succ, sub_eq_add_neg, ← neg_smul]
    congr 2
    have hne : 2 * ((N : ℝ) + 1) + 1 ≠ 0 := by positivity
    field_simp [hne]

/-- **Elementary unconditional `O(n^{-1/2})` coefficient bound**: for every `N ≥ 2`, comparing the
orthorecursive recurrence at indices `N - 1` and `N` expresses `c_N / (2N + 1)` as the `L²([0, 1])`
inner product of `r_{N - 1}` with `x^{N - 1} - x^N`, yielding `|c_N| ≤ 3 N^{-1/2}`. -/
theorem abs_orthorecursiveCoeff_le_three_div_sqrt {N : ℕ} (hN : 2 ≤ N) :
    |orthorecursiveCoeff N| ≤ 3 * (N : ℝ) ^ (-1 / 2 : ℝ) := by
  let r := orthorecursiveRemainder unitIntervalOneL2 unitIntervalMonomialL2 (N - 1)
  let d := unitIntervalPowL2 (N - 1) - unitIntervalPowL2 N
  have hge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hr_norm : ‖r‖ ≤ 1 := by
    simpa [r] using norm_orthorecursiveRemainder_le unitIntervalOneL2 unitIntervalMonomialL2 (N - 1)
  have hd_sq : ‖d‖ ^ 2 = 2 / ((2 * (N : ℝ) - 1) * (2 * N) * (2 * N + 1)) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [d, inner_sub_left, inner_sub_right, inner_unitIntervalPowL2,
      real_inner_self_eq_norm_sq, norm_sq_unitIntervalPowL2]
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h2N : ((N : ℝ) - 1) + (N : ℝ) + 1 = 2 * (N : ℝ) := by ring
    have h2N' : (N : ℝ) + ((N : ℝ) - 1) + 1 = 2 * (N : ℝ) := by ring
    have h2Nm1 : 2 * ((N : ℝ) - 1) + 1 = 2 * (N : ℝ) - 1 := by ring
    have hden1 : 2 * (N : ℝ) - 1 ≠ 0 := by linarith
    have hden2 : 2 * (N : ℝ) ≠ 0 := by linarith
    have hden3 : 2 * (N : ℝ) + 1 ≠ 0 := by linarith
    rw [hN1, h2N, h2N', h2Nm1]
    field_simp [hden1, hden2, hden3]; ring
  have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
  have hrec0 : ∑ k ∈ Finset.range N, orthorecursiveCoeff k / (((N - 1 : ℕ) : ℝ) + k + 1) = 0 := by
    simpa [hN1] using sum_orthorecursiveCoeff_div_eq_zero (N := N - 1) (by omega)
  have hrec1 : ∑ k ∈ Finset.range (N + 1), orthorecursiveCoeff k / ((N : ℝ) + k + 1) = 0 :=
    sum_orthorecursiveCoeff_div_eq_zero (by omega)
  have hinner_eq : inner ℝ r d = orthorecursiveCoeff N / (2 * (N : ℝ) + 1) := by
    rw [show r = ∑ k ∈ Finset.range N, orthorecursiveCoeff k • unitIntervalPowL2 k by
      simpa [r, hN1] using orthorecursiveRemainder_unitIntervalOneL2 (N - 1), sum_inner]
    have hterm (k : ℕ) :
        inner ℝ (orthorecursiveCoeff k • unitIntervalPowL2 k) d =
          orthorecursiveCoeff k / (((N - 1 : ℕ) : ℝ) + k + 1) -
            orthorecursiveCoeff k / ((N : ℝ) + k + 1) := by
      simp only [d, real_inner_smul_left, inner_sub_right, inner_unitIntervalPowL2]
      ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib, hrec0, zero_sub]
    rw [Finset.sum_range_succ] at hrec1
    have hden : (N : ℝ) + N + 1 = 2 * (N : ℝ) + 1 := by ring
    rw [hden] at hrec1
    linarith
  have hcs : |orthorecursiveCoeff N / (2 * (N : ℝ) + 1)| ≤ ‖r‖ * ‖d‖ := by
    rw [← hinner_eq, ← Real.norm_eq_abs]
    exact abs_real_inner_le_norm r d
  have h2N1 : 0 < 2 * (N : ℝ) + 1 := by linarith
  have hd_le : ‖d‖ ≤ (N : ℝ) ^ (-3 / 2 : ℝ) := by
    refine le_of_sq_le_sq ?_ (Real.rpow_nonneg hNpos.le _)
    rw [hd_sq, ← Real.rpow_natCast ((N : ℝ) ^ (-3 / 2 : ℝ)) 2, ← Real.rpow_mul hNpos.le,
      Nat.cast_ofNat, show (-3 / 2 : ℝ) * 2 = -3 by norm_num, Real.rpow_neg hNpos.le,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_eq_one_div,
      div_le_div_iff₀ (mul_pos (mul_pos (by linarith) (by linarith)) h2N1) (by positivity)]
    have h3N : 0 ≤ 3 * (N : ℝ) ^ 2 - 1 := by nlinarith
    nlinarith
  have hmul : |orthorecursiveCoeff N| ≤ (2 * (N : ℝ) + 1) * (N : ℝ) ^ (-3 / 2 : ℝ) := by
    rw [abs_div, abs_of_pos h2N1, div_le_iff₀ h2N1] at hcs
    calc |orthorecursiveCoeff N|
        ≤ ‖r‖ * ‖d‖ * (2 * (N : ℝ) + 1) := hcs
      _ ≤ 1 * (N : ℝ) ^ (-3 / 2 : ℝ) * (2 * (N : ℝ) + 1) := by
          gcongr
      _ = (2 * (N : ℝ) + 1) * (N : ℝ) ^ (-3 / 2 : ℝ) := by ring
  calc |orthorecursiveCoeff N|
      ≤ (3 * (N : ℝ)) * (N : ℝ) ^ (-3 / 2 : ℝ) := by
        refine hmul.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hNpos.le _))
    _ = 3 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-3 / 2 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = 3 * (N : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num

/-- Asymptotic `O(n^{-1/2})` decay of `orthorecursiveCoeff` from
`abs_orthorecursiveCoeff_le_three_div_sqrt`. -/
theorem orthorecursiveCoeff_isBigO_rpow_neg_half :
    (fun n : ℕ ↦ orthorecursiveCoeff n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ) := by
  refine IsBigO.of_bound 3 ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact abs_orthorecursiveCoeff_le_three_div_sqrt hn

end Papers.arxiv_2505_09645
