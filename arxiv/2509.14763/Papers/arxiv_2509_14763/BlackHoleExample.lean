module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.PochhammerAsymptotics
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2509_14763.SpecialFunctions

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2509_14763.BlackHoleConvergence

/-!
# Example 1: Simplified Black Holes (`arXiv:2509.14763`, Section 2)

Formalization of the matched-asymptotic eigenvalue perturbation analysis for the simplified
Reissner–Nordström–de Sitter black-hole quasinormal mode problem
`2(1 - ε x)(-ω g + x g') + g + (x g')' = 0` (`-∞ < x < 0`, `g(0) = 1`, `g(x) = o(e^{-x})` as
`x → -∞`).

## Main declarations

- `bhCoeff`, `bhEigenvalue`, `bhPoly`: inner-region series coefficients `a_{n, j}`, eigenvalue
  perturbation coefficients `ω_n`, and polynomial eigenfunctions `g_n(x) = ∑_{j=0}^n a_{n, j} x^j`
  satisfying the base cases `ω_0 = 1/2`, `g_0 = 1`, `ω_1 = -1/4`, `g_1 = -x/2` and the
  polynomial differential recurrence (`bhPoly_ode`).
- `bhOuterLeading`, `bhSingulant`, `bhAmplitude`: outer-region leading solution
  `g_0(X) = √(1 - X)`, singulant `χ(X) = -(1 - X)^2`, and amplitude
  `G(Λ, X) = Λ / (X (1 - X)^{3/2})`.
- `bhOuterParticularZero`, `bhOuterParticularOne`: logarithmic particular solutions
  `Q_0(C_0, X) = C_0 √(1 - X)` and `Q_1(C_1, X) = √(1 - X) (C_1 + log X)` solving
  `X(Q + 2(1 - X)Q') = 0` and `X(Q + 2(1 - X)Q') = 2(1 - X)^{3/2}`, together with the
  counterexample `bhOuterParticularZero_sign_counterexample` at `X = 1/2, C_0 = 1`.
- `bhInnerCoeff`, `bhStokesMultiplier`: inner-region coefficients `c_n` near `X = 1`, their
  ascending Pochhammer closed form (`bhInnerCoeff_eq_ascPochhammer`), and the Stokes multiplier
  limit `Λ = -1 / (4 √2 π)` (`tendsto_bhInnerCoeff_div_gamma`).
- `bhBoundaryLayer`, `blackHoleEigenvalueAsymptotic`: boundary-layer solution
  `H(ξ) = α_1 + α_2 Ei(2ξ) + log ξ` near `X = 0`, regularity selection `α_2 = -1`, Van Dyke
  matching `Ω = -2Λ = 1 / (2 √2 π)`, and the proved large-order asymptotic theorem
  `ω_n ~ (-1)^n Γ(n) / (2 √2 π)` (`blackHoleEigenvalueAsymptotic`,
  `blackHoleEigenvalueAsymptotic_matched`).

## Source correspondence

* `DivergentEigenvaluesRevision.tex`:
  - Section 2.1 (`\label{sec2ex2}`, `\eqref{gneqn}`, `\eqref{rec1}`, `\eqref{rec2}`,
    lines 192–240): `bhCoeff`, `bhEigenvalue`, `bhPoly`, `bhEigenvalue_zero`, `bhPoly_zero`,
    `bhEigenvalue_one`, `bhPoly_one`, `bhPoly_ode`.
  - Section 2.2 (`\label{sec:2.2}`, `\eqref{ex2out1}`, `\eqref{ex2outer}`, lines 243–338):
    `bhOuterLeading`, `bhSingulant`, `bhAmplitude`, `bhOuterParticularZero`,
    `bhOuterParticularOne`, `bhOuterParticularZero_sign_counterexample`.
  - Section 2.3 (`\eqref{ex2innereqn}`, `\eqref{ex2gnin}`, lines 339–370): `bhInnerCoeff`,
    `bhInnerCoeff_eq_ascPochhammer`, `bhStokesMultiplier`, `tendsto_bhInnerCoeff_div_gamma`.
  - Section 2.4 (`\label{ex2:sec2.4}`, `\eqref{ex2inner0}`, `\eqref{ex2omegan}`,
    lines 372–445): `bhBoundaryLayer`, `bhBoundaryLayer_ode`, `bhBoundaryLayer_regularity_iff`,
    `tendsto_bhBoundaryLayer_div_exp_div_self`, `blackHoleEigenvalueAsymptotic`,
    `blackHoleEigenvalueAsymptotic_matched`.

## Formalization Notes

* `DivergentEigenvaluesRevision.tex`, Section 2.2 (lines 326–327): the differential equations
  for `Q_0` and `Q_1` are written with a minus sign `X(Q_i - 2(1 - X)Q_i')` instead of the plus
  sign `X(Q_i + 2(1 - X)Q_i')` inherited from line 321 (`X(Q + 2(1 - X)Q') = 2(1 - X)^{3/2}`).
  Formalized via `bhOuterParticularZero_ode`, `bhOuterParticularOne_ode`, and
  `bhOuterParticularZero_sign_counterexample`.
-/

public section

noncomputable section

open Filter Finset Polynomial Set Topology
open scoped Real

namespace Papers.arxiv_2509_14763

/-! ### Section 2.1: Inner region perturbation recurrence and polynomial ODE -/

private def bhRec (isEig : Bool) (n j : ℕ) : ℝ :=
  if isEig then
    if n = 0 then 1 / 2 else bhRec false n 1 / 2
  else if n = 0 then
    if j = 0 then 1 else 0
  else if j = 0 ∨ n < j then
    0
  else
    ((-2 * ∑ k ∈ Icc (j - 1) (n - 1),
        bhRec true (min (n - 1) (n - 1 - k)) 0 * bhRec false (min (n - 1) k) (j - 1) +
      2 * ((j - 1 : ℕ) : ℝ) * bhRec false (n - 1) (j - 1) +
      2 * ∑ k ∈ Icc j (n - 1),
        bhRec true (min (n - 1) (n - k)) 0 * bhRec false (min (n - 1) k) j) -
      ((j + 1 : ℕ) : ℝ) ^ 2 * bhRec false n (j + 1)) / (2 * (j : ℝ))
termination_by (n, if isEig then n + 1 else n + 1 - j)
decreasing_by
  all_goals simp_wf
  all_goals split_ifs; omega

/-- Inner-region series coefficients `a_{n, j}` of the `n`-th order eigenfunction
`g_n(x) = ∑_{j=1}^n a_{n, j} x^j` (`\eqref{rec1}`). -/
def bhCoeff (n j : ℕ) : ℝ :=
  bhRec false n j

/-- Perturbation coefficients `ω_n` of the leading black-hole eigenvalue
`ω ~ ∑_{n=0}^∞ ε^n ω_n` (`\eqref{rec2}`). -/
def bhEigenvalue (n : ℕ) : ℝ :=
  bhRec true n 0

@[simp]
theorem bhCoeff_zero_zero : bhCoeff 0 0 = 1 := by
  rw [bhCoeff, bhRec]; simp

@[simp]
theorem bhCoeff_zero_of_ne_zero {j : ℕ} (hj : j ≠ 0) : bhCoeff 0 j = 0 := by
  rw [bhCoeff, bhRec]; simp [hj]

@[simp]
theorem bhCoeff_of_ne_zero_zero {n : ℕ} (hn : n ≠ 0) : bhCoeff n 0 = 0 := by
  rw [bhCoeff, bhRec]; simp [hn]

@[simp]
theorem bhCoeff_of_lt {n j : ℕ} (hj : n < j) : bhCoeff n j = 0 := by
  rw [bhCoeff, bhRec]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp_all

/-- Linear recurrence (`\eqref{rec1}`) determining `a_{n, j}` for `1 ≤ j ≤ n` from `j = n` down
to `1`. -/
theorem bhCoeff_recurrence {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    2 * (j : ℝ) * bhCoeff n j + ((j + 1 : ℕ) : ℝ) ^ 2 * bhCoeff n (j + 1) =
      -2 * ∑ k ∈ Icc (j - 1) (n - 1), bhEigenvalue (n - 1 - k) * bhCoeff k (j - 1) +
        2 * ((j - 1 : ℕ) : ℝ) * bhCoeff (n - 1) (j - 1) +
        2 * ∑ k ∈ Icc j (n - 1), bhEigenvalue (n - k) * bhCoeff k j := by
  have hn0 : n ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  have hnj : ¬ n < j := Nat.not_lt.mpr hjn
  have hj_pos : (2 : ℝ) * (j : ℝ) ≠ 0 := by positivity
  simp only [bhCoeff, bhEigenvalue]
  rw [bhRec]
  simp only [Bool.false_eq_true, ↓reduceIte, hn0, hj0, hnj, or_self]
  have hs1 : ∑ k ∈ Icc (j - 1) (n - 1),
      bhRec true (min (n - 1) (n - 1 - k)) 0 * bhRec false (min (n - 1) k) (j - 1) =
      ∑ k ∈ Icc (j - 1) (n - 1), bhRec true (n - 1 - k) 0 * bhRec false k (j - 1) := by
    refine sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
  have hs2 : ∑ k ∈ Icc j (n - 1),
      bhRec true (min (n - 1) (n - k)) 0 * bhRec false (min (n - 1) k) j =
      ∑ k ∈ Icc j (n - 1), bhRec true (n - k) 0 * bhRec false k j := by
    refine sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
  rw [hs1, hs2]
  field_simp [hj_pos]
  ring

@[simp]
theorem bhEigenvalue_zero : bhEigenvalue 0 = 1 / 2 := by
  rw [bhEigenvalue, bhRec]; simp

theorem bhEigenvalue_of_ne_zero {n : ℕ} (hn : n ≠ 0) : bhEigenvalue n = bhCoeff n 1 / 2 := by
  rw [bhEigenvalue, bhRec, bhCoeff]; simp [hn]

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private theorem coeff_X_mul_derivative (P : ℝ[X]) (m : ℕ) :
    (X * derivative P).coeff m = (m : ℝ) * P.coeff m := by
  cases m with
  | zero => simp
  | succ r =>
    simp only [coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]
    ring

/-- Polynomial eigenfunction term `g_n(x) = ∑_{j=0}^n a_{n, j} x^j` in the inner region. -/
def bhPoly (n : ℕ) : ℝ[X] :=
  ∑ j ∈ range (n + 1), monomial j (bhCoeff n j)

theorem bhPoly_def (n : ℕ) :
    bhPoly n = ∑ j ∈ range (n + 1), monomial j (bhCoeff n j) := by
  rw [bhPoly]

@[simp]
theorem coeff_bhPoly (n j : ℕ) : (bhPoly n).coeff j = bhCoeff n j := by
  rw [bhPoly_def, coeff_finset_sum]
  simp only [coeff_monomial]
  by_cases hj : j ≤ n
  · rw [sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  · rw [sum_eq_zero]
    · exact (bhCoeff_of_lt (Nat.not_le.mp hj)).symm
    · intro b hb
      have hbne : b ≠ j := by rw [Finset.mem_range] at hb; omega
      simp [hbne]

@[simp]
theorem bhPoly_zero : bhPoly 0 = 1 := by
  ext j
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [coeff_one, hj]

@[simp]
theorem bhEigenvalue_one : bhEigenvalue 1 = -1 / 4 := by
  have hrec := bhCoeff_recurrence (n := 1) (j := 1) le_rfl le_rfl
  simp only [Nat.cast_one, Nat.reduceAdd, Nat.sub_self, Finset.Icc_self,
    sum_singleton, bhCoeff_zero_zero, bhEigenvalue_zero, mul_one, Nat.cast_zero, mul_zero,
    add_zero] at hrec
  rw [bhCoeff_of_lt (by omega : (1 : ℕ) < 2), Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
    sum_empty] at hrec
  have hc11 : bhCoeff 1 1 = -1 / 2 := by linarith
  rw [bhEigenvalue_of_ne_zero one_ne_zero, hc11]
  norm_num

@[simp]
theorem bhPoly_one : bhPoly 1 = -(1 / 2 : ℝ) • X := by
  have hc11 : bhCoeff 1 1 = -1 / 2 := by
    have h := bhEigenvalue_of_ne_zero one_ne_zero
    rw [bhEigenvalue_one] at h
    linarith
  ext j
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · rcases eq_or_ne j 1 with rfl | hj1
    · simp [hc11]; ring
    · simp [coeff_X, hj1.symm, bhCoeff_of_lt (by omega : 1 < j)]

/-- Polynomial differential recurrence (`\eqref{gneqn}`) satisfied by `g_n` and `ω_n` for all
`n ≥ 1`. -/
theorem bhPoly_ode {n : ℕ} (hn : 1 ≤ n) :
    2 * X * derivative (bhPoly n) + derivative (X * derivative (bhPoly n)) -
      C (2 * bhEigenvalue n) =
      -2 * X * (∑ k ∈ range n, C (bhEigenvalue (n - 1 - k)) * bhPoly k -
        X * derivative (bhPoly (n - 1))) +
        2 * ∑ k ∈ Ico 1 n, C (bhEigenvalue (n - k)) * bhPoly k := by
  have hn0 : n ≠ 0 := by omega
  ext j
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [neg_mul, mul_assoc (2 : ℝ[X]) X, coeff_sub, coeff_add, coeff_neg, coeff_ofNat_mul,
      coeff_X_mul_zero, coeff_derivative, Nat.cast_zero, zero_add, coeff_X_mul, coeff_C_zero,
      coeff_finset_sum, coeff_C_mul, coeff_bhPoly]
    have hsum0 : ∑ k ∈ Ico 1 n, bhEigenvalue (n - k) * bhCoeff k 0 = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by rw [Finset.mem_Ico] at hk; omega
      rw [bhCoeff_of_ne_zero_zero hk0, mul_zero]
    rw [hsum0, bhEigenvalue_of_ne_zero hn0]
    ring
  · by_cases hjn : j ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hm1 : 1 ≤ m + 1 := by omega
      have hrec := bhCoeff_recurrence hm1 hjn
      simp only [neg_mul, mul_assoc (2 : ℝ[X]) X, coeff_sub, coeff_add, coeff_neg,
        coeff_ofNat_mul, coeff_X_mul_derivative, coeff_derivative, coeff_X_mul,
        coeff_finset_sum, coeff_C_mul, coeff_bhPoly, coeff_C, Nat.succ_ne_zero, ↓reduceIte,
        sub_zero]
      have hsum1 : ∑ k ∈ range n, bhEigenvalue (n - 1 - k) * bhCoeff k m =
          ∑ k ∈ Icc m (n - 1), bhEigenvalue (n - 1 - k) * bhCoeff k m := by
        rw [← Nat.Ico_zero_eq_range]
        symm
        refine sum_subset (fun k hk ↦ ?_) (fun k hk1 hk2 ↦ ?_)
        · rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
        · rw [Finset.mem_Ico] at hk1; rw [Finset.mem_Icc] at hk2
          rw [bhCoeff_of_lt (by omega : k < m), mul_zero]
      have hsum2 : ∑ k ∈ Ico 1 n, bhEigenvalue (n - k) * bhCoeff k (m + 1) =
          ∑ k ∈ Icc (m + 1) (n - 1), bhEigenvalue (n - k) * bhCoeff k (m + 1) := by
        symm
        refine sum_subset (fun k hk ↦ ?_) (fun k hk1 hk2 ↦ ?_)
        · rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
        · rw [Finset.mem_Ico] at hk1; rw [Finset.mem_Icc] at hk2
          rw [bhCoeff_of_lt (by omega : k < m + 1), mul_zero]
      rw [hsum1, hsum2]
      have hlhs : 2 * (bhCoeff n (m + 1) * ((m : ℝ) + 1)) +
          bhCoeff n (m + 1 + 1) * (((m + 1 : ℕ) : ℝ) + 1) * ((m.succ : ℝ) + 1) =
          2 * ((m + 1 : ℕ) : ℝ) * bhCoeff n (m + 1) +
            ((m + 1 + 1 : ℕ) : ℝ) ^ 2 * bhCoeff n (m + 2) := by
        push_cast; ring
      have hrhs : -(2 * (∑ k ∈ Icc m (n - 1), bhEigenvalue (n - 1 - k) * bhCoeff k m -
          (m : ℝ) * bhCoeff (n - 1) m)) +
          2 * ∑ k ∈ Icc (m + 1) (n - 1), bhEigenvalue (n - k) * bhCoeff k (m + 1) =
          -2 * ∑ k ∈ Icc m (n - 1), bhEigenvalue (n - 1 - k) * bhCoeff k m +
            2 * (m : ℝ) * bhCoeff (n - 1) m +
            2 * ∑ k ∈ Icc (m + 1) (n - 1), bhEigenvalue (n - k) * bhCoeff k (m + 1) := by
        ring
      rw [hlhs, hrhs]
      exact hrec
    · have hjgt : n < j := Nat.not_le.mp hjn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      simp only [neg_mul, mul_assoc (2 : ℝ[X]) X, coeff_sub, coeff_add, coeff_neg,
        coeff_ofNat_mul, coeff_X_mul_derivative, coeff_derivative, coeff_X_mul,
        coeff_finset_sum, coeff_C_mul, coeff_bhPoly, coeff_C, Nat.succ_ne_zero, ↓reduceIte,
        sub_zero]
      rw [bhCoeff_of_lt hjgt, bhCoeff_of_lt (by omega : n < m + 2),
        bhCoeff_of_lt (by omega : n - 1 < m)]
      have hsum1 : ∑ k ∈ range n, bhEigenvalue (n - 1 - k) * bhCoeff k m = 0 := by
        refine sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [bhCoeff_of_lt (by omega : k < m), mul_zero]
      have hsum2 : ∑ k ∈ Ico 1 n, bhEigenvalue (n - k) * bhCoeff k (m + 1) = 0 := by
        refine sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        rw [bhCoeff_of_lt (by omega : k < m + 1), mul_zero]
      rw [hsum1, hsum2]
      ring

/-! ### Section 2.2: Outer region leading solution, singulant, amplitude, and particular ODEs -/

/-- Leading outer-region eigenfunction `g_0(X) = √(1 - X)` for `X < 1`. -/
def bhOuterLeading (X : ℝ) : ℝ :=
  Real.sqrt (1 - X)

@[simp]
theorem bhOuterLeading_zero : bhOuterLeading 0 = 1 := by
  simp [bhOuterLeading]

theorem hasDerivAt_bhOuterLeading {X : ℝ} (hX : X < 1) :
    HasDerivAt bhOuterLeading (-(1 / (2 * Real.sqrt (1 - X)))) X := by
  have h1X : 1 - X ≠ 0 := sub_ne_zero.mpr hX.ne'
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) X :=
    (hasDerivAt_const X (1 : ℝ)).sub (hasDerivAt_id X)
  refine (hd.sqrt h1X).congr_deriv ?_
  ring

/-- Leading outer-region ODE `2(1 - X)(-(1/2) g_0 + X g_0') + g_0 = 0` on `X < 1`. -/
theorem bhOuterLeading_ode {X : ℝ} (hX : X < 1) :
    2 * (1 - X) * (-(1 / 2 : ℝ) * bhOuterLeading X + X * deriv bhOuterLeading X) +
      bhOuterLeading X = 0 := by
  have hsq : Real.sqrt (1 - X) ^ 2 = 1 - X := Real.sq_sqrt (sub_nonneg.mpr hX.le)
  have hne : Real.sqrt (1 - X) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hX)).ne'
  rw [(hasDerivAt_bhOuterLeading hX).deriv]
  simp only [bhOuterLeading]
  field_simp [hne]
  rw [hsq]
  ring

/-- Singulant `χ(X) = -(1 - X)^2` governing the factorial/power divergence of `g_n`. -/
def bhSingulant (X : ℝ) : ℝ :=
  -(1 - X) ^ 2

@[simp]
theorem bhSingulant_one : bhSingulant 1 = 0 := by
  simp [bhSingulant]

theorem hasDerivAt_bhSingulant (X : ℝ) :
    HasDerivAt bhSingulant (2 * (1 - X)) X := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) X :=
    (hasDerivAt_const X (1 : ℝ)).sub (hasDerivAt_id X)
  refine ((hd.pow 2).neg).congr_deriv ?_
  ring

/-- Singulant eikonal equation `χ'(X) = 2(1 - X)`. -/
theorem deriv_bhSingulant (X : ℝ) : deriv bhSingulant X = 2 * (1 - X) :=
  (hasDerivAt_bhSingulant X).deriv

/-- Outer-region late-term amplitude `G(Λ, X) = Λ / (X (1 - X)^{3/2})`. -/
def bhAmplitude (Λ X : ℝ) : ℝ :=
  Λ / (X * (1 - X) ^ (3 / 2 : ℝ))

theorem hasDerivAt_bhAmplitude (Λ : ℝ) {X : ℝ} (hX0 : X ≠ 0) (hX1 : X < 1) :
    HasDerivAt (bhAmplitude Λ)
      (-Λ * (2 - 5 * X) / (2 * X ^ 2 * (1 - X) ^ (5 / 2 : ℝ))) X := by
  have h1X_pos : 0 < 1 - X := sub_pos.mpr hX1
  have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) X :=
    (hasDerivAt_const X (1 : ℝ)).sub (hasDerivAt_id X)
  have hdrpow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (3 / 2 : ℝ))
      ((0 - 1) * (3 / 2 : ℝ) * (1 - X) ^ ((3 / 2 : ℝ) - 1)) X :=
    hd1.rpow_const (p := (3 / 2 : ℝ)) (Or.inl h1X_pos.ne')
  have hdden : HasDerivAt (fun x : ℝ ↦ x * (1 - x) ^ (3 / 2 : ℝ))
      (1 * (1 - X) ^ (3 / 2 : ℝ) +
        X * ((0 - 1) * (3 / 2 : ℝ) * (1 - X) ^ ((3 / 2 : ℝ) - 1))) X :=
    (hasDerivAt_id X).mul hdrpow
  have hden_ne : X * (1 - X) ^ (3 / 2 : ℝ) ≠ 0 :=
    mul_ne_zero hX0 (Real.rpow_pos_of_pos h1X_pos _).ne'
  refine ((hasDerivAt_const X Λ).div hdden hden_ne).congr_deriv ?_
  have hexp : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  rw [hexp]
  have hrpow1 : (1 - X) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1X_pos _).ne'
  have hrpow3 : (1 - X) ^ (3 / 2 : ℝ) = (1 - X) ^ (1 / 2 : ℝ) * (1 - X) := by
    have h32 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [h32, Real.rpow_add h1X_pos, Real.rpow_one]
  have hrpow5 : (1 - X) ^ (5 / 2 : ℝ) = (1 - X) ^ (1 / 2 : ℝ) * (1 - X) ^ 2 := by
    have h52 : (5 / 2 : ℝ) = 1 / 2 + 2 := by norm_num
    rw [h52, Real.rpow_add h1X_pos, Real.rpow_two]
  rw [hrpow3, hrpow5]
  field_simp [hX0, hrpow1, h1X_pos.ne']
  ring

/-- Outer-region amplitude transport equation `(2 - 5X) G + 2X(1 - X) G' = 0` for `X ≠ 0`,
`X < 1`. -/
theorem bhAmplitude_ode (Λ : ℝ) {X : ℝ} (hX0 : X ≠ 0) (hX1 : X < 1) :
    (2 - 5 * X) * bhAmplitude Λ X + 2 * X * (1 - X) * deriv (bhAmplitude Λ) X = 0 := by
  have h1X_pos : 0 < 1 - X := sub_pos.mpr hX1
  rw [(hasDerivAt_bhAmplitude Λ hX0 hX1).deriv]
  simp only [bhAmplitude]
  have hrpow3 : (1 - X) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h1X_pos _).ne'
  have hrpow5 : (1 - X) ^ (5 / 2 : ℝ) = (1 - X) ^ (3 / 2 : ℝ) * (1 - X) := by
    have h52 : (5 / 2 : ℝ) = 3 / 2 + 1 := by norm_num
    rw [h52, Real.rpow_add h1X_pos, Real.rpow_one]
  rw [hrpow5]
  field_simp [hX0, hrpow3, h1X_pos.ne']
  ring

/-- Homogeneous particular mode `Q_0(C_0, X) = C_0 √(1 - X)` accompanying `log n` in
`\eqref{ex2outer}`. -/
def bhOuterParticularZero (C₀ X : ℝ) : ℝ :=
  C₀ * Real.sqrt (1 - X)

theorem hasDerivAt_bhOuterParticularZero (C₀ : ℝ) {X : ℝ} (hX : X < 1) :
    HasDerivAt (bhOuterParticularZero C₀) (-(C₀ / (2 * Real.sqrt (1 - X)))) X := by
  refine ((hasDerivAt_bhOuterLeading hX).const_mul C₀).congr_deriv ?_
  ring

/-- Corrected ODE (`X(Q_0 + 2(1 - X)Q_0') = 0`) satisfied by `Q_0(C_0, X) = C_0 √(1 - X)` for
`X < 1`. -/
theorem bhOuterParticularZero_ode (C₀ : ℝ) {X : ℝ} (hX : X < 1) :
    X * (bhOuterParticularZero C₀ X +
      2 * (1 - X) * deriv (bhOuterParticularZero C₀) X) = 0 := by
  have hsq : Real.sqrt (1 - X) ^ 2 = 1 - X := Real.sq_sqrt (sub_nonneg.mpr hX.le)
  have hne : Real.sqrt (1 - X) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hX)).ne'
  rw [(hasDerivAt_bhOuterParticularZero C₀ hX).deriv]
  simp only [bhOuterParticularZero]
  field_simp [hne]
  rw [hsq]
  ring

/-- Counterexample at `X = 1/2, C_0 = 1` disproving the minus-sign typo
`X(Q_0 - 2(1 - X)Q_0') = 0` in lines 326–327 of `DivergentEigenvaluesRevision.tex`. -/
theorem bhOuterParticularZero_sign_counterexample :
    (1 / 2 : ℝ) * (bhOuterParticularZero 1 (1 / 2) -
      2 * (1 - 1 / 2) * deriv (bhOuterParticularZero 1) (1 / 2)) = 1 / Real.sqrt 2 ∧
      (1 / 2 : ℝ) * (bhOuterParticularZero 1 (1 / 2) -
        2 * (1 - 1 / 2) * deriv (bhOuterParticularZero 1) (1 / 2)) ≠ 0 := by
  rw [(hasDerivAt_bhOuterParticularZero 1 (by norm_num : (1 / 2 : ℝ) < 1)).deriv]
  simp only [bhOuterParticularZero]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf]
  have hval : (1 / 2 : ℝ) * (1 * Real.sqrt (1 / 2) -
      2 * (1 / 2) * -(1 / (2 * Real.sqrt (1 / 2)))) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hne2]
    rw [hsq2]
    ring
  exact ⟨hval, hval ▸ div_ne_zero one_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))⟩

/-- Inhomogeneous logarithmic particular mode `Q_1(C_1, X) = √(1 - X)(C_1 + log X)` in
`\eqref{ex2outer}`. -/
def bhOuterParticularOne (C₁ X : ℝ) : ℝ :=
  Real.sqrt (1 - X) * (C₁ + Real.log X)

theorem hasDerivAt_bhOuterParticularOne (C₁ : ℝ) {X : ℝ} (hX0 : 0 < X) (hX1 : X < 1) :
    HasDerivAt (bhOuterParticularOne C₁)
      (-(C₁ + Real.log X) / (2 * Real.sqrt (1 - X)) + Real.sqrt (1 - X) / X) X := by
  have hlog : HasDerivAt (fun x : ℝ ↦ C₁ + Real.log x) (0 + X⁻¹) X :=
    (hasDerivAt_const X C₁).add (Real.hasDerivAt_log hX0.ne')
  refine ((hasDerivAt_bhOuterLeading hX1).mul hlog).congr_deriv ?_
  simp only [bhOuterLeading]
  ring

/-- Corrected ODE (`X(Q_1 + 2(1 - X)Q_1') = 2(1 - X)^{3/2}`) satisfied by
`Q_1(C_1, X) = √(1 - X)(C_1 + log X)` for `0 < X < 1`. -/
theorem bhOuterParticularOne_ode (C₁ : ℝ) {X : ℝ} (hX0 : 0 < X) (hX1 : X < 1) :
    X * (bhOuterParticularOne C₁ X +
      2 * (1 - X) * deriv (bhOuterParticularOne C₁) X) = 2 * (1 - X) ^ (3 / 2 : ℝ) := by
  have h1X_pos : 0 < 1 - X := sub_pos.mpr hX1
  have hsq : Real.sqrt (1 - X) ^ 2 = 1 - X := Real.sq_sqrt h1X_pos.le
  have hne : Real.sqrt (1 - X) ≠ 0 := (Real.sqrt_pos.mpr h1X_pos).ne'
  rw [(hasDerivAt_bhOuterParticularOne C₁ hX0 hX1).deriv]
  simp only [bhOuterParticularOne]
  have hrpow : (1 - X) ^ (3 / 2 : ℝ) = Real.sqrt (1 - X) * (1 - X) := by
    have h32 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [h32, Real.rpow_add h1X_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow]
  field_simp [hX0.ne', hne]
  rw [hsq]
  ring

/-! ### Section 2.3: Inner region near `X = 1` and Stokes multiplier `Λ` -/

/-- Series coefficients `c_n` of the inner-region expansion
`ĝ_0(x̂) = ∑_{n=0}^∞ c_n x̂^{1/2 - 2n}` near `X = 1`. -/
def bhInnerCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
      -((2 * ((n + 1 : ℕ) : ℝ) - 5 / 2) * (2 * ((n + 1 : ℕ) : ℝ) - 3 / 2)) /
        (4 * ((n + 1 : ℕ) : ℝ)) * bhInnerCoeff n

@[simp]
theorem bhInnerCoeff_zero : bhInnerCoeff 0 = 1 := by
  rw [bhInnerCoeff]

theorem bhInnerCoeff_succ (n : ℕ) :
    bhInnerCoeff (n + 1) =
      -((2 * ((n + 1 : ℕ) : ℝ) - 5 / 2) * (2 * ((n + 1 : ℕ) : ℝ) - 3 / 2)) /
        (4 * ((n + 1 : ℕ) : ℝ)) * bhInnerCoeff n := by
  rw [bhInnerCoeff]

/-- Ascending Pochhammer closed form for `c_n` (`n ≥ 1`, line 364):
`c_n = -(-1)^n (3/4)_{n-1} (5/4)_{n-1} / (16 (2)_{n-1})`. -/
theorem bhInnerCoeff_eq_ascPochhammer {n : ℕ} (hn : 1 ≤ n) :
    bhInnerCoeff n = -((-1 : ℝ) ^ n) *
      ((ascPochhammer ℝ (n - 1)).eval (3 / 4) * (ascPochhammer ℝ (n - 1)).eval (5 / 4)) /
      (16 * (ascPochhammer ℝ (n - 1)).eval 2) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [bhInnerCoeff_succ, bhInnerCoeff_zero, pow_one,
      Nat.sub_self, ascPochhammer_zero, eval_one]
    norm_num
  | succ k hk ih =>
    rw [bhInnerCoeff_succ, ih]
    simp only [Nat.add_sub_cancel]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [ascPochhammer_succ_eval, pow_succ]
    have hm2 : (2 : ℝ) + (m : ℝ) ≠ 0 := by positivity
    have hpoch2 : (ascPochhammer ℝ m).eval 2 ≠ 0 :=
      (ascPochhammer_pos m 2 (by norm_num)).ne'
    push_cast
    field_simp [hm2, hpoch2]
    ring

/-- Stokes multiplier `Λ = -1 / (4 √2 π)` determined by matching near `X = 1` (line 367). -/
def bhStokesMultiplier : ℝ :=
  -1 / (4 * Real.sqrt 2 * Real.pi)

/-- Exact Stokes multiplier limit `lim_{n → ∞} (-1)^n c_n / Γ(n - 1) = Λ` (line 367). -/
theorem tendsto_bhInnerCoeff_div_gamma :
    Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ n * bhInnerCoeff n / Real.Gamma (n - 1))
      atTop (𝓝 bhStokesMultiplier) := by
  have hpoch := Real.tendsto_ascPochhammer_mul_div_two_mul_Gamma
    (a := 3 / 4) (b := 5 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hscaled := (hpoch.const_mul (-(1 / 16 : ℝ))).comp (tendsto_sub_atTop_nat 1)
  have hlim : -(1 / 16 : ℝ) * (Real.Gamma (3 / 4) * Real.Gamma (5 / 4))⁻¹ =
      bhStokesMultiplier := by
    rw [Real.gamma_three_quarters_mul_five_quarters, bhStokesMultiplier]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2), Real.pi_ne_zero]
    norm_num
  rw [hlim] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply]
  rw [bhInnerCoeff_eq_ascPochhammer hn, Nat.cast_sub hn, Nat.cast_one]
  have hsign : (-1 : ℝ) ^ n * (-((-1 : ℝ) ^ n)) = -1 := by
    calc
      (-1 : ℝ) ^ n * (-((-1 : ℝ) ^ n)) = -(((-1 : ℝ) * (-1 : ℝ)) ^ n) := by
        rw [mul_pow]; ring
      _ = -1 := by norm_num
  calc
    -(1 / 16 : ℝ) *
        (((ascPochhammer ℝ (n - 1)).eval (3 / 4) * (ascPochhammer ℝ (n - 1)).eval (5 / 4)) /
          ((ascPochhammer ℝ (n - 1)).eval 2 * Real.Gamma ((n : ℝ) - 1)))
      = ((-1 : ℝ) ^ n * (-((-1 : ℝ) ^ n))) * (1 / 16 : ℝ) *
          (((ascPochhammer ℝ (n - 1)).eval (3 / 4) * (ascPochhammer ℝ (n - 1)).eval (5 / 4)) /
            ((ascPochhammer ℝ (n - 1)).eval 2 * Real.Gamma ((n : ℝ) - 1))) := by
        rw [hsign]; ring
    _ = (-1 : ℝ) ^ n * (-((-1 : ℝ) ^ n) *
          ((ascPochhammer ℝ (n - 1)).eval (3 / 4) * (ascPochhammer ℝ (n - 1)).eval (5 / 4)) /
          (16 * (ascPochhammer ℝ (n - 1)).eval 2)) / Real.Gamma ((n : ℝ) - 1) := by
        ring

/-! ### Section 2.4: Boundary layer near `X = 0` and large-order eigenvalue asymptotics -/

/-- General boundary-layer solution `H(ξ) = α_1 + α_2 Ei(2ξ) + log ξ` near `X = 0`
(`\eqref{ex2inner0}`). -/
def bhBoundaryLayer (α₁ α₂ ξ : ℝ) : ℝ :=
  α₁ + α₂ * expIntegral (2 * ξ) + Real.log ξ

theorem hasDerivAt_bhBoundaryLayer (α₁ α₂ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (bhBoundaryLayer α₁ α₂) ((α₂ * Real.exp (2 * ξ) + 1) / ξ) ξ := by
  have h2ξ : 2 * ξ ≠ 0 := by positivity
  have hei : HasDerivAt (fun x : ℝ ↦ expIntegral (2 * x))
      ((Real.exp (2 * ξ) / (2 * ξ)) * (2 * 1)) ξ :=
    (hasDerivAt_expIntegral h2ξ).comp ξ ((hasDerivAt_id ξ).const_mul 2)
  have hd := ((hasDerivAt_const ξ α₁).add (hei.const_mul α₂)).add (Real.hasDerivAt_log hξ.ne')
  refine hd.congr_deriv ?_
  field_simp [hξ.ne']
  ring

/-- Boundary-layer differential equation `-(ξ H')' + 2ξ H' = 2` on `ξ > 0`. -/
theorem bhBoundaryLayer_ode (α₁ α₂ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    -(deriv (fun x : ℝ ↦ x * deriv (bhBoundaryLayer α₁ α₂) x) ξ) +
      2 * ξ * deriv (bhBoundaryLayer α₁ α₂) ξ = 2 := by
  have hd1 : deriv (bhBoundaryLayer α₁ α₂) ξ = (α₂ * Real.exp (2 * ξ) + 1) / ξ :=
    (hasDerivAt_bhBoundaryLayer α₁ α₂ hξ).deriv
  have hev : (fun x : ℝ ↦ x * deriv (bhBoundaryLayer α₁ α₂) x) =ᶠ[𝓝 ξ]
      (fun x : ℝ ↦ α₂ * Real.exp (2 * x) + 1) := by
    filter_upwards [Ioi_mem_nhds hξ] with x (hx : 0 < x)
    rw [(hasDerivAt_bhBoundaryLayer α₁ α₂ hx).deriv]
    field_simp [hx.ne']
  have hd2_rhs : HasDerivAt (fun x : ℝ ↦ α₂ * Real.exp (2 * x) + 1)
      (2 * α₂ * Real.exp (2 * ξ)) ξ := by
    have hexp : HasDerivAt (fun x : ℝ ↦ α₂ * Real.exp (2 * x))
        (α₂ * (Real.exp (2 * ξ) * (2 * 1))) ξ :=
      ((Real.hasDerivAt_exp (2 * ξ)).comp ξ ((hasDerivAt_id ξ).const_mul 2)).const_mul α₂
    refine (hexp.add (hasDerivAt_const ξ (1 : ℝ))).congr_deriv ?_
    ring
  have hd2 : deriv (fun x : ℝ ↦ x * deriv (bhBoundaryLayer α₁ α₂) x) ξ =
      2 * α₂ * Real.exp (2 * ξ) :=
    (hd2_rhs.congr_of_eventuallyEq hev).deriv
  rw [hd2, hd1]
  field_simp [hξ.ne']
  ring

/-- Regularity at `ξ = 0⁺` selects `α_2 = -1` in `H(ξ) = α_1 + α_2 Ei(2ξ) + log ξ` (line 418). -/
theorem bhBoundaryLayer_regularity_iff (α₁ α₂ : ℝ) :
    (∃ L : ℝ, Tendsto (bhBoundaryLayer α₁ α₂) (𝓝[>] 0) (𝓝 L)) ↔ α₂ = -1 :=
  blackHole_boundaryLayer_regularity_iff α₁ α₂

/-- Large-`ξ` outer limit `H(ξ) / (e^{2ξ} / ξ) → -1/2` when `α_2 = -1` (line 437). -/
theorem tendsto_bhBoundaryLayer_div_exp_div_self (α₁ : ℝ) :
    Tendsto (fun ξ : ℝ ↦ bhBoundaryLayer α₁ (-1) ξ / (Real.exp (2 * ξ) / ξ))
      atTop (𝓝 (-1 / 2)) := by
  have hbase : Tendsto (fun ξ : ℝ ↦ ξ * Real.exp (-ξ)) atTop (𝓝 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h1 : Tendsto (fun ξ : ℝ ↦ α₁ * (ξ * Real.exp (-ξ)) * Real.exp (-ξ))
      atTop (𝓝 (α₁ * 0 * 0)) :=
    (hbase.const_mul α₁).mul Real.tendsto_exp_neg_atTop_nhds_zero
  simp only [mul_zero] at h1
  have h2 : Tendsto (fun ξ : ℝ ↦
      -(1 / 2 : ℝ) * (expIntegral (2 * ξ) / (Real.exp (2 * ξ) / (2 * ξ))))
      atTop (𝓝 (-(1 / 2 : ℝ) * 1)) :=
    (tendsto_expIntegral_div_exp_div_self.comp
      (tendsto_id.const_mul_atTop zero_lt_two)).const_mul _
  rw [mul_one] at h2
  have hsq_exp : Tendsto (fun ξ : ℝ ↦ (ξ * Real.exp (-ξ)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
    hbase.pow 2
  norm_num at hsq_exp
  have h3 : Tendsto (fun ξ : ℝ ↦ ξ * Real.log ξ / Real.exp (2 * ξ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq_exp ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ
      have hlog : 0 ≤ Real.log ξ := Real.log_nonneg hξ
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ
      have hlog : Real.log ξ ≤ ξ := Real.log_le_self (by linarith)
      calc
        ξ * Real.log ξ / Real.exp (2 * ξ) ≤ ξ * ξ / Real.exp (2 * ξ) := by gcongr
        _ = (ξ * Real.exp (-ξ)) ^ 2 := by
          have hexp : Real.exp (2 * ξ) = (Real.exp ξ) ^ 2 := by
            rw [two_mul, Real.exp_add, sq]
          rw [hexp, Real.exp_neg]
          field_simp [Real.exp_ne_zero]
  have hsum : Tendsto (fun ξ : ℝ ↦
      α₁ * (ξ * Real.exp (-ξ)) * Real.exp (-ξ) +
        -(1 / 2 : ℝ) * (expIntegral (2 * ξ) / (Real.exp (2 * ξ) / (2 * ξ))) +
        ξ * Real.log ξ / Real.exp (2 * ξ)) atTop (𝓝 (0 + -(1 / 2 : ℝ) + 0)) :=
    (h1.add h2).add h3
  have hlim : (0 + -(1 / 2 : ℝ) + 0) = -1 / 2 := by norm_num
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
  simp only [bhBoundaryLayer]
  rw [Real.exp_neg]
  field_simp [hξ.ne', Real.exp_ne_zero]
  have hexp1 : Real.exp (ξ * 2) = Real.exp ξ ^ 2 := by
    rw [mul_two, Real.exp_add, sq]
  rw [hexp1]
  ring

/-- Van Dyke matching identity between the boundary-layer outer limit `-1/2`, the Stokes
multiplier `Λ = bhStokesMultiplier`, and the eigenvalue asymptotic amplitude
`Ω = -2 Λ = 1 / (2 √2 π)` (line 438). -/
theorem bhBoundaryLayer_matching :
    (-1 / 2 : ℝ) * (-2 * bhStokesMultiplier) = bhStokesMultiplier ∧
      -2 * bhStokesMultiplier = 1 / (2 * Real.sqrt 2 * Real.pi) := by
  refine ⟨by ring, ?_⟩
  rw [bhStokesMultiplier]
  ring

/-! ### Rigorous recurrence proof of the large-order eigenvalue asymptotic `\eqref{ex2omegan}` -/

private def bhPosCoeff (n j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n - j + 1) * bhCoeff n j

private theorem bhCoeff_eq_bhPosCoeff (n j : ℕ) :
    bhCoeff n j = (-1 : ℝ) ^ (n - j + 1) * bhPosCoeff n j := by
  unfold bhPosCoeff
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

private theorem bhEigenvalue_eq_bhPosCoeff {n : ℕ} (hn : n ≠ 0) :
    bhEigenvalue n = (-1 : ℝ) ^ n * bhPosCoeff n 1 / 2 := by
  rw [bhEigenvalue_of_ne_zero hn, bhCoeff_eq_bhPosCoeff n 1,
    show n - 1 + 1 = n by omega]

private theorem bhPosCoeff_one_one : bhPosCoeff 1 1 = 1 / 2 := by
  unfold bhPosCoeff
  have h := bhEigenvalue_of_ne_zero one_ne_zero
  rw [bhEigenvalue_one] at h
  simp only [Nat.sub_self, zero_add, pow_one]
  linarith

private theorem bhPosCoeff_diag_rec {n : ℕ} (hn2 : 2 ≤ n) :
    2 * (n : ℝ) * bhPosCoeff n n = (2 * (n : ℝ) - 3) * bhPosCoeff (n - 1) (n - 1) := by
  have hrec := bhCoeff_recurrence (n := n) (j := n) (by omega) le_rfl
  rw [bhCoeff_of_lt (by omega : n < n + 1), mul_zero, add_zero,
    Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, bhEigenvalue_zero,
    Finset.Icc_eq_empty (by omega : ¬ n ≤ n - 1), Finset.sum_empty, mul_zero, add_zero] at hrec
  have hc1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hc1] at hrec
  unfold bhPosCoeff
  simp only [Nat.sub_self, zero_add, pow_one]
  linarith


private theorem pow_neg_one_conv {a b c : ℕ} (h : a + b = c) :
    (-1 : ℝ) ^ c * ((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) = 1 := by
  rw [← pow_add, h, ← pow_add, ← two_mul, pow_mul]
  norm_num

private theorem bhPosCoeff_interior_rec {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 1) :
    2 * (j : ℝ) * bhPosCoeff n j =
      ((j + 1 : ℕ) : ℝ) ^ 2 * bhPosCoeff n (j + 1) +
        (2 * (j : ℝ) - 3) * bhPosCoeff (n - 1) (j - 1) -
        (∑ r ∈ Finset.Icc 1 (n - j), bhPosCoeff r 1 * bhPosCoeff (n - 1 - r) (j - 1)) +
        ∑ r ∈ Finset.Icc 1 (n - j), bhPosCoeff r 1 * bhPosCoeff (n - r) j := by
  have hrec := bhCoeff_recurrence (n := n) (j := j) (by omega) (by omega)
  have hsplit1 :
      ∑ k ∈ Finset.Icc (j - 1) (n - 1), bhEigenvalue (n - 1 - k) * bhCoeff k (j - 1) =
        (1 / 2 : ℝ) * bhCoeff (n - 1) (j - 1) +
          ∑ r ∈ Finset.Icc 1 (n - j), (bhCoeff r 1 / 2) * bhCoeff (n - 1 - r) (j - 1) := by
    have hIcc : Finset.Icc (j - 1) (n - 1) = insert (n - 1) (Finset.Icc (j - 1) (n - 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega), Nat.sub_self, bhEigenvalue_zero]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ n - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨n - 1 - r, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk
      rw [bhEigenvalue_of_ne_zero (by omega), show n - 1 - (n - 1 - k) = k by omega]
  have hsplit2 :
      ∑ k ∈ Finset.Icc j (n - 1), bhEigenvalue (n - k) * bhCoeff k j =
        ∑ r ∈ Finset.Icc 1 (n - j), (bhCoeff r 1 / 2) * bhCoeff (n - r) j := by
    refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨n - r, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk
      rw [bhEigenvalue_of_ne_zero (by omega), show n - (n - k) = k by omega]
  rw [hsplit1, hsplit2, show ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 by
    rw [Nat.cast_sub (by omega), Nat.cast_one]] at hrec
  have hm := congrArg ((-1 : ℝ) ^ (n - j + 1) * ·) hrec
  have hl1 : (-1 : ℝ) ^ (n - j + 1) * (2 * (j : ℝ) * bhCoeff n j) =
      2 * (j : ℝ) * bhPosCoeff n j := by unfold bhPosCoeff; ring
  have hl2 : (-1 : ℝ) ^ (n - j + 1) * (((j + 1 : ℕ) : ℝ) ^ 2 * bhCoeff n (j + 1)) =
      -(((j + 1 : ℕ) : ℝ) ^ 2 * bhPosCoeff n (j + 1)) := by
    unfold bhPosCoeff
    rw [show n - j + 1 = (n - (j + 1) + 1) + 1 by omega, pow_succ]
    ring
  have hr_lin : (-1 : ℝ) ^ (n - j + 1) * bhCoeff (n - 1) (j - 1) =
      bhPosCoeff (n - 1) (j - 1) := by
    unfold bhPosCoeff; rw [show n - 1 - (j - 1) + 1 = n - j + 1 by omega]
  have hr_s1 :
      (-1 : ℝ) ^ (n - j + 1) *
          (∑ r ∈ Finset.Icc 1 (n - j), (bhCoeff r 1 / 2) * bhCoeff (n - 1 - r) (j - 1)) =
        (1 / 2 : ℝ) * ∑ r ∈ Finset.Icc 1 (n - j),
          bhPosCoeff r 1 * bhPosCoeff (n - 1 - r) (j - 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    rw [bhCoeff_eq_bhPosCoeff r 1, bhCoeff_eq_bhPosCoeff (n - 1 - r) (j - 1)]
    have hp := pow_neg_one_conv (a := r - 1 + 1) (b := n - 1 - r - (j - 1) + 1)
      (c := n - j + 1) (by omega)
    calc
      (-1 : ℝ) ^ (n - j + 1) *
          (((-1 : ℝ) ^ (r - 1 + 1) * bhPosCoeff r 1 / 2) *
            ((-1 : ℝ) ^ (n - 1 - r - (j - 1) + 1) * bhPosCoeff (n - 1 - r) (j - 1)))
        = ((-1 : ℝ) ^ (n - j + 1) *
            ((-1 : ℝ) ^ (r - 1 + 1) * (-1 : ℝ) ^ (n - 1 - r - (j - 1) + 1))) *
            ((1 / 2 : ℝ) * (bhPosCoeff r 1 * bhPosCoeff (n - 1 - r) (j - 1))) := by ring
      _ = (1 / 2 : ℝ) * (bhPosCoeff r 1 * bhPosCoeff (n - 1 - r) (j - 1)) := by
            rw [hp, one_mul]
  have hr_s2 :
      (-1 : ℝ) ^ (n - j + 1) *
          (∑ r ∈ Finset.Icc 1 (n - j), (bhCoeff r 1 / 2) * bhCoeff (n - r) j) =
        (1 / 2 : ℝ) * ∑ r ∈ Finset.Icc 1 (n - j), bhPosCoeff r 1 * bhPosCoeff (n - r) j := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    rw [bhCoeff_eq_bhPosCoeff r 1, bhCoeff_eq_bhPosCoeff (n - r) j]
    have hp := pow_neg_one_conv (a := r - 1 + 1) (b := n - r - j + 1)
      (c := n - j + 1) (by omega)
    calc
      (-1 : ℝ) ^ (n - j + 1) *
          (((-1 : ℝ) ^ (r - 1 + 1) * bhPosCoeff r 1 / 2) *
            ((-1 : ℝ) ^ (n - r - j + 1) * bhPosCoeff (n - r) j))
        = ((-1 : ℝ) ^ (n - j + 1) *
            ((-1 : ℝ) ^ (r - 1 + 1) * (-1 : ℝ) ^ (n - r - j + 1))) *
            ((1 / 2 : ℝ) * (bhPosCoeff r 1 * bhPosCoeff (n - r) j)) := by ring
      _ = (1 / 2 : ℝ) * (bhPosCoeff r 1 * bhPosCoeff (n - r) j) := by rw [hp, one_mul]
  linear_combination hm - hl1 - hl2 + (2 * (j : ℝ) - 3) * hr_lin - 2 * hr_s1 + 2 * hr_s2

private theorem bhPosCoeff_one_rec {n : ℕ} (hn2 : 2 ≤ n) :
    2 * bhPosCoeff n 1 =
      4 * bhPosCoeff n 2 + bhPosCoeff (n - 1) 1 +
        ∑ r ∈ Finset.Icc 1 (n - 1), bhPosCoeff r 1 * bhPosCoeff (n - r) 1 := by
  have hrec := bhCoeff_recurrence (n := n) (j := 1) le_rfl (by omega)
  have hs1 :
      ∑ k ∈ Finset.Icc 0 (n - 1), bhEigenvalue (n - 1 - k) * bhCoeff k 0 =
        bhCoeff (n - 1) 1 / 2 := by
    have hIcc : Finset.Icc 0 (n - 1) = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hrest : ∑ k ∈ Finset.Icc 1 (n - 1), bhEigenvalue (n - 1 - k) * bhCoeff k 0 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [bhCoeff_of_ne_zero_zero (by omega), mul_zero]
    rw [hrest, add_zero, Nat.sub_zero, bhCoeff_zero_zero, mul_one,
      bhEigenvalue_of_ne_zero (by omega)]
  have hs2 :
      ∑ k ∈ Finset.Icc 1 (n - 1), bhEigenvalue (n - k) * bhCoeff k 1 =
        ∑ r ∈ Finset.Icc 1 (n - 1), (bhCoeff r 1 / 2) * bhCoeff (n - r) 1 := by
    refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro r hr; rw [Finset.mem_Icc] at hr
      exact ⟨n - r, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk
      rw [bhEigenvalue_of_ne_zero (by omega), show n - (n - k) = k by omega]
  simp only [Nat.sub_self, Nat.cast_one, Nat.cast_zero, Nat.reduceAdd] at hrec
  rw [hs1, hs2] at hrec
  have hm := congrArg ((-1 : ℝ) ^ n * ·) hrec
  have hl1 : (-1 : ℝ) ^ n * (2 * 1 * bhCoeff n 1) = 2 * bhPosCoeff n 1 := by
    unfold bhPosCoeff; rw [show n - 1 + 1 = n by omega]; ring
  have hl2 : (-1 : ℝ) ^ n * (((2 : ℕ) : ℝ) ^ 2 * bhCoeff n 2) = -4 * bhPosCoeff n 2 := by
    have hp : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 2 + 1) * (-1 : ℝ) := by
      conv_lhs => rw [show n = (n - 2 + 1) + 1 by omega]
      exact pow_succ _ _
    unfold bhPosCoeff
    rw [hp]; norm_num; ring
  have hr1 : (-1 : ℝ) ^ n * (bhCoeff (n - 1) 1 / 2) = -bhPosCoeff (n - 1) 1 / 2 := by
    have hp : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      exact pow_succ _ _
    unfold bhPosCoeff
    rw [show n - 1 - 1 + 1 = n - 1 by omega, hp]
    ring
  have hrs :
      (-1 : ℝ) ^ n * (∑ r ∈ Finset.Icc 1 (n - 1), (bhCoeff r 1 / 2) * bhCoeff (n - r) 1) =
        (1 / 2 : ℝ) * ∑ r ∈ Finset.Icc 1 (n - 1), bhPosCoeff r 1 * bhPosCoeff (n - r) 1 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    rw [bhCoeff_eq_bhPosCoeff r 1, bhCoeff_eq_bhPosCoeff (n - r) 1]
    have hp := pow_neg_one_conv (a := r - 1 + 1) (b := n - r - 1 + 1) (c := n) (by omega)
    calc
      (-1 : ℝ) ^ n *
          (((-1 : ℝ) ^ (r - 1 + 1) * bhPosCoeff r 1 / 2) *
            ((-1 : ℝ) ^ (n - r - 1 + 1) * bhPosCoeff (n - r) 1))
        = ((-1 : ℝ) ^ n * ((-1 : ℝ) ^ (r - 1 + 1) * (-1 : ℝ) ^ (n - r - 1 + 1))) *
            ((1 / 2 : ℝ) * (bhPosCoeff r 1 * bhPosCoeff (n - r) 1)) := by ring
      _ = (1 / 2 : ℝ) * (bhPosCoeff r 1 * bhPosCoeff (n - r) 1) := by rw [hp, one_mul]
  linear_combination hm - hl1 - hl2 - 2 * hr1 + 2 * hrs


private theorem bhInnerCoeff_eq_rwRho {m : ℕ} (hm : 1 ≤ m) :
    (-1 : ℝ) ^ m * bhInnerCoeff m =
      -rwRho (2 * m - 1) / ((4 : ℝ) ^ (m + 1) * (m.factorial : ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hr1 : rwRho 1 = 1 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, rwRho_succ, rwRho_zero]; norm_num
    rw [pow_one, bhInnerCoeff_succ, bhInnerCoeff_zero]
    simp only [Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, hr1]
    norm_num
  | succ k hk ih =>
    have hstep : (-1 : ℝ) ^ (k + 1) * bhInnerCoeff (k + 1) =
        (((2 * ((k + 1 : ℕ) : ℝ) - 5 / 2) * (2 * ((k + 1 : ℕ) : ℝ) - 3 / 2)) /
          (4 * ((k + 1 : ℕ) : ℝ))) * ((-1 : ℝ) ^ k * bhInnerCoeff k) := by
      rw [pow_succ, bhInnerCoeff_succ]; ring
    rw [hstep, ih]
    have hrho : rwRho (2 * (k + 1) - 1) =
        (2 * (k : ℝ) + 1 / 2) * (2 * (k : ℝ) - 1 / 2) * rwRho (2 * k - 1) := by
      conv_lhs => rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, rwRho_succ, rwRho_succ]
      have hc : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; push_cast; ring
      push_cast; rw [hc]; ring
    have hpow : (4 : ℝ) ^ (k + 1 + 1) = 4 * (4 : ℝ) ^ (k + 1) := pow_succ' _ _
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hrho, hpow, hfac]
    have hp_ne : (4 : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hp_ne, hf_ne, hk1_ne]
    ring

private theorem bhTemplate_one_eq_bhInnerCoeff {n : ℕ} (hn2 : 2 ≤ n) :
    bhTemplate n 1 =
      -((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 5 / 2)) *
        ((-1 : ℝ) ^ (n - 1) * bhInnerCoeff (n - 1)) := by
  rw [bhInnerCoeff_eq_rwRho (by omega : 1 ≤ n - 1), bhTemplate_def]
  have hrho : rwRho (2 * n - 1 - 1) =
      (2 * (n : ℝ) - 5 / 2) * rwRho (2 * (n - 1) - 1) := by
    conv_lhs => rw [show 2 * n - 1 - 1 = (2 * (n - 1) - 1) + 1 by omega, rwRho_succ]
    have hc : ((2 * (n - 1) - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 3 := by
      rw [show 2 * (n - 1) - 1 = 2 * n - 3 by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [hc]; ring
  have hc2n1 : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; push_cast; ring
  have hpow : n - 1 + 1 = n := by omega
  rw [hrho, hc2n1, hpow]
  simp only [Nat.factorial_one, Nat.cast_one, mul_one]
  have hp_ne : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hf_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hp_ne, hf_ne]

/-- Matched-asymptotic form `ω_n ~ (-2 Λ) (-1)^n Γ(n)` of `\eqref{ex2omegan}` (line 441). -/
theorem blackHoleEigenvalueAsymptotic_matched :
    Tendsto (fun n : ℕ ↦
      bhEigenvalue n / ((-2 * bhStokesMultiplier) * (-1 : ℝ) ^ n * Real.Gamma n))
      atTop (𝓝 1) := by
  have hp1 : Tendsto (fun n : ℕ ↦ bhPosCoeff n 1 / bhTemplate n 1) atTop (𝓝 1) :=
    tendsto_bhPosSeq_one_div_bhTemplate bhPosCoeff_one_one bhPosCoeff_diag_rec
      bhPosCoeff_interior_rec bhPosCoeff_one_rec
  have hst_ne : bhStokesMultiplier ≠ 0 := by
    rw [bhStokesMultiplier]
    exact div_ne_zero (by norm_num)
      (mul_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num)))
        Real.pi_ne_zero)
  have hc_lim :
      Tendsto (fun n : ℕ ↦
        ((-1 : ℝ) ^ (n - 1) * bhInnerCoeff (n - 1) /
          Real.Gamma (((n - 1 : ℕ) : ℝ) - 1)) / bhStokesMultiplier)
        atTop (𝓝 1) := by
    have h1 := (tendsto_bhInnerCoeff_div_gamma.comp (tendsto_sub_atTop_nat 1)).div_const
      bhStokesMultiplier
    rwa [div_self hst_ne] at h1
  have hrat_lim :
      Tendsto (fun n : ℕ ↦
        ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 5 / 2)) /
          (4 * ((n : ℝ) - 1) * ((n : ℝ) - 2))) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hinv : Tendsto (fun n : ℕ ↦ 3 / ((n : ℝ) - 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ 3 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine (h0.comp (tendsto_sub_atTop_nat 3)).congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      simp only [Function.comp_apply, Nat.cast_sub hn]; push_cast; ring_nf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards with n; exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn_ge : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      rw [Real.norm_eq_abs]
      have hd_pos : 0 < 4 * ((n : ℝ) - 1) * ((n : ℝ) - 2) :=
        mul_pos (mul_pos zero_lt_four (by linarith)) (by linarith)
      have hsub :
          ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 5 / 2)) /
              (4 * ((n : ℝ) - 1) * ((n : ℝ) - 2)) - 1 =
            (5 * (n : ℝ) - 11 / 2) / (4 * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
        rw [div_sub_one hd_pos.ne']
        congr 1; ring
      rw [hsub, abs_of_nonneg (div_nonneg (by linarith) hd_pos.le),
        div_le_div_iff₀ hd_pos (by linarith)]
      nlinarith
  have hprod := (hp1.mul hrat_lim).mul hc_lim
  simp only [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn_ge : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hsub2 : ((n - 1 : ℕ) : ℝ) - 1 = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hgam : Real.Gamma (n : ℝ) =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) * Real.Gamma ((n : ℝ) - 2) := by
    have hg1 : Real.Gamma (n : ℝ) = ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) - 1) := by
      conv_lhs => rw [show (n : ℝ) = ((n : ℝ) - 1) + 1 by ring]
      exact Real.Gamma_add_one (by linarith)
    have hg2 : Real.Gamma ((n : ℝ) - 1) = ((n : ℝ) - 2) * Real.Gamma ((n : ℝ) - 2) := by
      conv_lhs => rw [show (n : ℝ) - 1 = ((n : ℝ) - 2) + 1 by ring]
      exact Real.Gamma_add_one (by linarith)
    rw [hg1, hg2, mul_assoc]
  have hgam_ne : Real.Gamma ((n : ℝ) - 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have ht1_ne : bhTemplate n 1 ≠ 0 := (bhTemplate_pos le_rfl (by omega)).ne'
  have hprod_c :
      ((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 5 / 2)) *
        ((-1 : ℝ) ^ (n - 1) * bhInnerCoeff (n - 1)) = -bhTemplate n 1 := by
    rw [bhTemplate_one_eq_bhInnerCoeff (by omega)]; ring
  have hsign2 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsign_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [bhEigenvalue_eq_bhPosCoeff (by omega), hsub2, hgam]
  have hlhs :
      bhPosCoeff n 1 / bhTemplate n 1 *
        (((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 5 / 2)) /
          (4 * ((n : ℝ) - 1) * ((n : ℝ) - 2))) *
        (((-1 : ℝ) ^ (n - 1) * bhInnerCoeff (n - 1) / Real.Gamma ((n : ℝ) - 2)) /
          bhStokesMultiplier) =
      (bhPosCoeff n 1 * (((2 * (n : ℝ) - 1) * (2 * (n : ℝ) - 5 / 2)) *
        ((-1 : ℝ) ^ (n - 1) * bhInnerCoeff (n - 1)))) /
        (bhTemplate n 1 * (4 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * Real.Gamma ((n : ℝ) - 2) *
          bhStokesMultiplier)) := by
    generalize hq : ((n : ℝ) - 1) * ((n : ℝ) - 2) = q
    have hq_ne : q ≠ 0 := by rw [← hq]; exact mul_ne_zero (by linarith) (by linarith)
    rw [show 4 * ((n : ℝ) - 1) * ((n : ℝ) - 2) = 4 * q by rw [← hq]; ring]
    field_simp [ht1_ne, hgam_ne, hst_ne, hq_ne]
  rw [hlhs, hprod_c]
  generalize hq : ((n : ℝ) - 1) * ((n : ℝ) - 2) = q
  have hq_ne : q ≠ 0 := by rw [← hq]; exact mul_ne_zero (by linarith) (by linarith)
  rw [show 4 * ((n : ℝ) - 1) * ((n : ℝ) - 2) = 4 * q by rw [← hq]; ring]
  field_simp [ht1_ne, hgam_ne, hst_ne, hsign_ne, hq_ne]
  ring

/-- Leading large-order asymptotic theorem `\eqref{ex2omegan}` for the simplified black-hole
eigenvalue perturbation coefficients: `ω_n ~ (-1)^n Γ(n) / (2 √2 π)` as `n → ∞`. -/
theorem blackHoleEigenvalueAsymptotic :
    Tendsto (fun n : ℕ ↦
      bhEigenvalue n / ((-1 : ℝ) ^ n * Real.Gamma n / (2 * Real.sqrt 2 * Real.pi)))
      atTop (𝓝 1) := by
  refine blackHoleEigenvalueAsymptotic_matched.congr fun n ↦ ?_
  rw [bhBoundaryLayer_matching.2]
  ring

end Papers.arxiv_2509_14763
