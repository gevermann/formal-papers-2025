module

/- Source paper attribution (adapted work):
   Authors: Bernhard Heim and Johann Stumpenhusen.
   Title: "On the Detection of Non-Roots of D'Arcais Polynomials", arXiv:2511.16276 (v1),
   https://arxiv.org/abs/2511.16276 (DOI: https://doi.org/10.1007/s40993-026-00705-6).
   Copyright © 2025 Bernhard Heim and Johann Stumpenhusen, retained under CC BY 4.0.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties per Section 5 (Disclaimer of Warranties and Limitation of Liability).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the
   source preprint. No endorsement by the original authors is implied. -/

public import PaperLib.Analysis.Complex.FrankRouthHurwitz.Basic
public import PaperLib.Combinatorics.Enumerative.DArcais
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.PowerSeries.Log

import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Generalized D'Arcais Polynomials, Generating Series, and Prime Splitting

Generalized D'Arcais polynomials $P_n^g(X) \in \mathbb{Q}[X]$ and $A_n^g(X) = n! P_n^g(X) \in
\mathbb{Z}[X]$ (`arXiv:2511.16276v1`), generating series, partition coefficient formula, prime
splitting criteria, factorizations of $A_0^\sigma, \dots, A_6^\sigma$, stretched unit circles
$\mathbb{U}_a$, reduced polynomials $H_n^g(X)$, and Hurwitz polynomials inside
`Papers.«arxiv-2511.16276»`.

## Main declarations
- `sigmaOneZ`, `rescaledMoebiusConv`, `sum_divisors_mul_rescaledMoebiusConv`,
  `rescaledMoebiusConv_sigmaOneZ`.
- `scaledDArcaisPoly`, `dArcaisPoly`, `monic_scaledDArcaisPoly`,
  `degree_scaledDArcaisPoly`, `dArcaisGenSeries_eq_subst_exp`,
  `coeff_prod_dArcaisEulerFactor_eq`, `coeff_scaledDArcaisPoly_eq_sum_partitions`.
- `dArcaisPoly_sigmaOneZ_eq_dArcais`, `coeff_dArcaisGenSeries_sigmaOneZ`,
  `coeff_prod_dArcaisEulerFactor_dArcais_eq`, `mul_X_reducedDArcaisPoly_sigmaOneZ_of_pos`,
  `intValued_dArcaisPoly_sigmaOneZ`.
- `map_scaledDArcaisPoly_prime`, `splits_map_scaledDArcaisPoly_prime_iff`,
  `map_scaledDArcaisPoly_mul_add`, `map_scaledDArcaisPoly_prime_of_intValued`,
  `map_scaledDArcaisPoly_prime_of_intValued_eq_prod`,
  `map_scaledDArcaisPoly_prime_of_intValued_eq_X_mul_prod`,
  `irreducible_int_X`, `irreducible_int_X_add_C`,
  `stretchedUnitCircle`, `reducedDArcaisPoly`, `IsHurwitzPoly`,
  `isHurwitzPoly_reducedDArcaisPoly_sigmaOneZ_one`,
  `isHurwitzPoly_reducedDArcaisPoly_sigmaOneZ_two`,
  `isHurwitzPoly_reducedDArcaisPoly_sigmaOneZ_three`,
  `isHurwitzPoly_reducedDArcaisPoly_sigmaOneZ_four`.

## Canonical carrier bridges
- `Polynomial.dArcais` (`PaperLib.Combinatorics.Enumerative.DArcais`): bridged to
  `dArcaisPoly sigmaOneZ n` via `dArcaisPoly_sigmaOneZ_eq_dArcais`, to generating-series and
  Euler-product coefficients via `coeff_dArcaisGenSeries_sigmaOneZ` and
  `coeff_prod_dArcaisEulerFactor_dArcais_eq`, and to `X * reducedDArcaisPoly sigmaOneZ n` via
  `mul_X_reducedDArcaisPoly_sigmaOneZ_of_pos`.
- `Polynomial.IsComplexHurwitzStable` (`PaperLib.Analysis.Complex.FrankRouthHurwitz.Basic`):
  `IsHurwitzPoly` is defined as an `abbrev` for `Polynomial.IsComplexHurwitzStable`, with
  root-location characterization `isHurwitzPoly_iff` and explicit verification for $n = 1, 2, 3, 4$
  in `isHurwitzPoly_reducedDArcaisPoly_sigmaOneZ_one` through
  `isHurwitzPoly_reducedDArcaisPoly_sigmaOneZ_four`.
- `Metric.sphere` (`Mathlib.Analysis.Complex.Basic`): `stretchedUnitCircle a` is defined as an
  `abbrev` for `Metric.sphere (0 : ℂ) a`, with membership characterization
  `mem_stretchedUnitCircle_iff` and zero-radius identity `stretchedUnitCircle_zero`.

## Source correspondence
Source: `arXiv:2511.16276v1` (`paper.tex`).
- Section 1.1 (`\label{eq:DefD'ArcaisPolynomials}`): `sigmaOneZ`, `rescaledMoebiusConv`,
  `rescaledMoebiusConv_sigmaOneZ`, `sum_divisors_mul_rescaledMoebiusConv`,
  `dArcaisGenSeries`, `dArcaisExpArg`, `dArcaisGenSeries_eq_subst_exp`,
  `coeff_dArcaisGenSeries_sigmaOneZ`, `dArcaisEulerFactor`,
  `coeff_prod_dArcaisEulerFactor_eq`, `coeff_prod_dArcaisEulerFactor_sigmaOneZ_eq`,
  `coeff_prod_dArcaisEulerFactor_dArcais_eq`.
- Section 2.3 (`\label{lem:SplittingOfA_n^gModP}`, `\label{eq:Ang(S)Recursion}`):
  `scaledDArcaisPoly`, `dArcaisPoly`, `factorial_sub_dvd_factorial_pred`,
  `scaledDArcaisPoly_eq_sum_factorial_div`,
  `aeval_dArcaisPoly_eq_zero_iff_aeval_scaledDArcaisPoly_eq_zero`,
  `aeval_dArcaisPoly_eq_zero_iff_minpoly_dvd`,
  `minpoly_int_dvd_scaledDArcaisPoly_of_aeval_eq_zero`,
  `isIntegral_of_aeval_dArcaisPoly_eq_zero`, `map_scaledDArcaisPoly_mul_add`,
  `map_scaledDArcaisPoly_prime_of_intValued`,
  `map_scaledDArcaisPoly_prime_of_intValued_eq_prod`,
  `map_scaledDArcaisPoly_prime_of_intValued_eq_X_mul_prod`,
  `splits_map_scaledDArcaisPoly_two`, `splits_map_scaledDArcaisPoly_three`.
- Section 3.1 (`\label{prop:SplittingBehaviorOfA_p^g(X)ModP}`, `\label{eq:CoefficientFormula}`,
  `\label{eq:SplittingBehaviorOfA_p^g(X)ModP}`, `\label{cor:SplittingIfg(p)IsNice}`):
  `dArcaisPartitions`, `coeff_scaledDArcaisPoly_eq_sum_partitions`,
  `map_scaledDArcaisPoly_prime`, `splits_map_scaledDArcaisPoly_prime_iff`,
  `eval_dArcaisPoly_id_two_one`, `not_exists_int_eval_dArcaisPoly_id_two_one`.
- Section 3.2 (`\label{eq:A_1^gA_2^g}`): `scaledDArcaisPoly_one`,
  `scaledDArcaisPoly_one_of_eq_one`, `sigmaOneZ_prime_modEq_one`,
  `scaledDArcaisPoly_sigmaOneZ_zero` .. `scaledDArcaisPoly_sigmaOneZ_six`,
  `irreducible_int_X`, `irreducible_int_X_add_C`,
  `irreducible_int_quadratic_a5`, `irreducible_int_cubic_a6`,
  `irreducible_zmod_seven_h5`, `irreducible_zmod_seven_h6`,
  `intValued_dArcaisPoly_sigmaOneZ`.
- Section 4: `stretchedUnitCircle`, `reducedDArcaisPoly`,
  `mul_X_reducedDArcaisPoly_of_pos`, `mul_X_reducedDArcaisPoly_sigmaOneZ_of_pos`,
  `aeval_reducedDArcaisPoly_sigmaOneZ_pos`,
  `coeff_reducedDArcaisPoly_sigmaOneZ_nonneg`, `IsHurwitzPoly`,
  `isHurwitzPoly_reducedDArcaisPoly_sigmaOneZ_one`,
  `isHurwitzPoly_reducedDArcaisPoly_sigmaOneZ_two`,
  `isHurwitzPoly_reducedDArcaisPoly_sigmaOneZ_three`,
  `isHurwitzPoly_reducedDArcaisPoly_sigmaOneZ_four`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2511_16276

open Polynomial ArithmeticFunction
open scoped PowerSeries

/-- The integer-valued sum-of-divisors arithmetic function $\sigma(n) := \sum_{d \mid n} d$. -/
def sigmaOneZ (n : ℕ) : ℤ := (ArithmeticFunction.sigma 1 n : ℤ)
/-- Definitional unfolding of `sigmaOneZ`. -/
theorem sigmaOneZ_def (n : ℕ) : sigmaOneZ n = (ArithmeticFunction.sigma 1 n : ℤ) := by rfl
@[simp, grind =] theorem sigmaOneZ_zero : sigmaOneZ 0 = 0 := by simp [sigmaOneZ_def]
@[simp, grind =] theorem sigmaOneZ_one : sigmaOneZ 1 = 1 := by simp [sigmaOneZ_def]
/-- Sum-over-divisors expansion $\sigma(n) = \sum_{d \mid n} d$ in $\mathbb{Z}$. -/
theorem sigmaOneZ_eq_sum_divisors (n : ℕ) : sigmaOneZ n = ∑ d ∈ n.divisors, (d : ℤ) := by
  rw [sigmaOneZ_def]; simp [ArithmeticFunction.sigma_one_apply]
/-- For every $n \in \mathbb{N}$, $\sigma(n) \ge 0$. -/
theorem sigmaOneZ_nonneg (n : ℕ) : 0 ≤ sigmaOneZ n := by
  rw [sigmaOneZ_def]; exact Int.natCast_nonneg _
/-- For every $n \ge 1$, $\sigma(n) > 0$. -/
theorem sigmaOneZ_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sigmaOneZ n := by
  rw [sigmaOneZ_def, Int.natCast_pos, ArithmeticFunction.sigma_pos_iff]; lia
/-- For any prime $p$, $\sigma(p) = 1 + p \equiv 1 \pmod p$. -/
theorem sigmaOneZ_prime_modEq_one {p : ℕ} (hp : p.Prime) : sigmaOneZ p ≡ 1 [ZMOD p] := by
  rw [sigmaOneZ_eq_sum_divisors, hp.divisors, Finset.sum_pair hp.one_lt.ne, Nat.cast_one,
    Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
/-- Explicit evaluation $\sigma(2) = 3$. -/
theorem sigmaOneZ_two : sigmaOneZ 2 = 3 := by rw [sigmaOneZ_def]; decide
/-- Explicit evaluation $\sigma(3) = 4$. -/
theorem sigmaOneZ_three : sigmaOneZ 3 = 4 := by rw [sigmaOneZ_def]; decide
/-- Explicit evaluation $\sigma(4) = 7$. -/
theorem sigmaOneZ_four : sigmaOneZ 4 = 7 := by rw [sigmaOneZ_def]; decide
/-- Explicit evaluation $\sigma(5) = 6$. -/
theorem sigmaOneZ_five : sigmaOneZ 5 = 6 := by rw [sigmaOneZ_def]; decide
/-- Explicit evaluation $\sigma(6) = 12$. -/
theorem sigmaOneZ_six : sigmaOneZ 6 = 12 := by rw [sigmaOneZ_def]; decide
/-- Explicit evaluation $\sigma(7) = 8$. -/
theorem sigmaOneZ_seven : sigmaOneZ 7 = 8 := by rw [sigmaOneZ_def]; decide
/-- Rescaled Möbius convolution $f_g(n) := \frac{1}{n} \sum_{d \mid n} \mu(d) g(n / d)$. -/
def rescaledMoebiusConv (g : ℕ → ℤ) (n : ℕ) : ℚ := if n = 0 then 0
  else (n : ℚ)⁻¹ * ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℚ) * (g (n / d) : ℚ)
/-- Definitional unfolding of `rescaledMoebiusConv`. -/
theorem rescaledMoebiusConv_def (g : ℕ → ℤ) (n : ℕ) : rescaledMoebiusConv g n = if n = 0 then 0
    else (n : ℚ)⁻¹ * ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℚ) * (g (n / d) : ℚ) := by
  rfl
@[simp, grind =] theorem rescaledMoebiusConv_zero (g : ℕ → ℤ) : rescaledMoebiusConv g 0 = 0 := by
  simp [rescaledMoebiusConv_def]
/-- Formula for `rescaledMoebiusConv g n` when $n \ge 1$. -/
theorem rescaledMoebiusConv_of_pos (g : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) : rescaledMoebiusConv g n =
    (n : ℚ)⁻¹ * ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℚ) * (g (n / d) : ℚ) := by
  rw [rescaledMoebiusConv_def, ite_eq_right (by lia)]
/-- Möbius inversion for `rescaledMoebiusConv`: for $n \ge 1$, $\sum_{d \mid n} d f_g(d) = g(n)$. -/
theorem sum_divisors_mul_rescaledMoebiusConv (g : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (d : ℚ) * rescaledMoebiusConv g d = (g n : ℚ) := by
  refine (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d ↦ (d : ℚ) * rescaledMoebiusConv g d)
    (g := fun m ↦ (g m : ℚ))).mpr (fun m hm ↦ ?_) n hn
  rw [rescaledMoebiusConv_of_pos g hm, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),
    one_mul, Nat.sum_divisorsAntidiagonal fun x y ↦ (ArithmeticFunction.moebius x : ℚ) * (g y : ℚ)]
/-- By Möbius inversion, $f_\sigma(n) = 1$ for every $n \ge 1$. -/
theorem rescaledMoebiusConv_sigmaOneZ {n : ℕ} (hn : 1 ≤ n) :
    rescaledMoebiusConv sigmaOneZ n = 1 := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := fun d ↦ (d : ℚ))
    (g := fun m ↦ (sigmaOneZ m : ℚ))).mp
    (fun m _ ↦ by rw [sigmaOneZ_eq_sum_divisors, Int.cast_sum]; simp) n hn
  rw [Nat.sum_divisorsAntidiagonal
    fun x y ↦ (ArithmeticFunction.moebius x : ℚ) * (sigmaOneZ y : ℚ)] at hinv
  rw [rescaledMoebiusConv_of_pos sigmaOneZ hn, hinv,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by lia))]

/-- The stretched unit circle $\mathbb{U}_a := \{z \in \mathbb{C} : \|z\| = a\}$,
identified with `Metric.sphere (0 : ℂ) a`. -/
noncomputable abbrev stretchedUnitCircle (a : ℝ) : Set ℂ := Metric.sphere (0 : ℂ) a
/-- Membership characterization $z \in \mathbb{U}_a \iff \|z\| = a$. -/
theorem mem_stretchedUnitCircle_iff (a : ℝ) (z : ℂ) :
    z ∈ stretchedUnitCircle a ↔ ‖z‖ = a := mem_sphere_zero_iff_norm
/-- At radius $0$, the stretched unit circle degenerates to $\{0\}$. -/
theorem stretchedUnitCircle_zero : stretchedUnitCircle 0 = {0} := by ext z; simp

/-- Scaled integer D'Arcais polynomials $A_n^g(X) \in \mathbb{Z}[X]$, defined recursively by
$A_0^g(X) = 1$ and $A_{n+1}^g(X) = X \sum_{k=1}^{n+1} \frac{n!}{(n+1-k)!} g(k) A_{n+1-k}^g(X)$. -/
noncomputable def scaledDArcaisPoly (g : ℕ → ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => X * ∑ j ∈ Finset.range (n + 1),
      C ((n.descFactorial j : ℤ) * g (j + 1)) * scaledDArcaisPoly g (n - j)
@[simp, grind =] theorem scaledDArcaisPoly_zero (g : ℕ → ℤ) : scaledDArcaisPoly g 0 = 1 := by
  rw [scaledDArcaisPoly]
private lemma scaledDArcaisPoly_succ_range (g : ℕ → ℤ) (n : ℕ) : scaledDArcaisPoly g (n + 1) =
    X * ∑ j ∈ Finset.range (n + 1),
      C ((n.descFactorial j : ℤ) * g (j + 1)) * scaledDArcaisPoly g (n - j) := by
  rw [scaledDArcaisPoly]
/-- Recurrence relation for $A_{n+1}^g(X)$ indexed over $k \in [1, n + 1]$. -/
theorem scaledDArcaisPoly_succ (g : ℕ → ℤ) (n : ℕ) :
    scaledDArcaisPoly g (n + 1) = X * ∑ k ∈ Finset.Icc 1 (n + 1),
      C ((Nat.descFactorial n (k - 1) : ℤ) * g k) * scaledDArcaisPoly g (n + 1 - k) := by
  rw [scaledDArcaisPoly_succ_range, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  exact congrArg (X * ·) (Finset.sum_congr rfl fun j _ ↦ by
    rw [add_comm 1 j, Nat.add_sub_cancel, Nat.add_sub_add_right])
/-- For $1 \le k \le n$, $(n - k)!$ divides $(n - 1)!$. -/
theorem factorial_sub_dvd_factorial_pred {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    (n - k).factorial ∣ (n - 1).factorial :=
  Nat.factorial_dvd_factorial (by rw [Finset.mem_Icc] at hk; lia)
/-- Factorial-quotient recurrence for $A_n^g(X)$ when $n \ge 1$. -/
theorem scaledDArcaisPoly_eq_sum_factorial_div (g : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    scaledDArcaisPoly g n = X * ∑ k ∈ Finset.Icc 1 n,
      C ((((n - 1).factorial / (n - k).factorial : ℕ) : ℤ) * g k) *
        scaledDArcaisPoly g (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [scaledDArcaisPoly_succ]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; rw [Nat.add_sub_cancel, Nat.descFactorial_eq_div (by lia),
    show m - (k - 1) = m + 1 - k by lia]
/-- Explicit degree-$1$ formula $A_1^g(X) = g(1) X$. -/
@[simp, grind =]
theorem scaledDArcaisPoly_one (g : ℕ → ℤ) : scaledDArcaisPoly g 1 = C (g 1) * X := by
  rw [scaledDArcaisPoly_succ_range, Finset.range_one, Finset.sum_singleton]; simp [mul_comm]
/-- When $g(1) = 1$, $A_1^g(X) = X$. -/
theorem scaledDArcaisPoly_one_of_eq_one {g : ℕ → ℤ} (hg1 : g 1 = 1) :
    scaledDArcaisPoly g 1 = X := by rw [scaledDArcaisPoly_one, hg1, C_1, one_mul]
/-- Explicit degree-$2$ formula $A_2^g(X) = X (g(1)^2 X + g(2))$. -/
theorem scaledDArcaisPoly_two (g : ℕ → ℤ) :
    scaledDArcaisPoly g 2 = X * (C (g 1 ^ 2) * X + C (g 2)) := by
  rw [scaledDArcaisPoly_succ_range g 1, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, scaledDArcaisPoly_one, scaledDArcaisPoly_zero]
  simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, zero_add, Nat.descFactorial_self,
    Nat.factorial_one, Nat.reduceAdd, mul_one, C_pow]; ring
private lemma scaledDArcaisPoly_two_of_eq_one {g : ℕ → ℤ} (hg1 : g 1 = 1) :
    scaledDArcaisPoly g 2 = X * (X + C (g 2)) := by rw [scaledDArcaisPoly_two, hg1, one_pow]; simp
/-- Explicit degree-$3$ formula $A_3^g(X) = X (g(1)^3 X^2 + 3 g(1) g(2) X + 2 g(3))$. -/
theorem scaledDArcaisPoly_three (g : ℕ → ℤ) : scaledDArcaisPoly g 3 =
    X * (C (g 1 ^ 3) * X ^ 2 + C (3 * g 1 * g 2) * X + C (2 * g 3)) := by
  rw [scaledDArcaisPoly_succ_range g 2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton, scaledDArcaisPoly_two, scaledDArcaisPoly_one,
    scaledDArcaisPoly_zero]
  simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, zero_add, Nat.descFactorial_one,
    Nat.cast_ofNat, Nat.reduceAdd, Nat.descFactorial_self, Nat.factorial_two, mul_one, C_pow,
    C_mul, C_ofNat]; ring
/-- For $n \ge 1$, the indeterminate $X$ divides $A_n^g(X)$. -/
theorem X_dvd_scaledDArcaisPoly_of_pos {g : ℕ → ℤ} {n : ℕ} (hn : 1 ≤ n) :
    X ∣ scaledDArcaisPoly g n :=
  scaledDArcaisPoly_eq_sum_factorial_div g hn ▸ dvd_mul_right X _
private lemma coeff_scaledDArcaisPoly_zero_of_pos (g : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (scaledDArcaisPoly g n).coeff 0 = 0 := by
  obtain ⟨Q, hQ⟩ := X_dvd_scaledDArcaisPoly_of_pos (g := g) hn; rw [hQ, mul_comm, coeff_mul_X_zero]
private lemma coeff_scaledDArcaisPoly_of_lt (g : ℕ → ℤ) {n m : ℕ} (h : n < m) :
    (scaledDArcaisPoly g n).coeff m = 0 := by
  induction n using Nat.strong_induction_on generalizing m with | ind n ih => ?_
  rcases n with _ | n; · rw [scaledDArcaisPoly_zero, coeff_one]; exact ite_eq_right (by lia)
  · rcases m with _ | m; · lia
    · rw [scaledDArcaisPoly_succ_range, mul_comm X, coeff_mul_X, finsetSum_coeff]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj; rw [coeff_C_mul, ih (n - j) (by lia) (by lia), mul_zero]
private lemma coeff_scaledDArcaisPoly_self (g : ℕ → ℤ) (n : ℕ) :
    (scaledDArcaisPoly g n).coeff n = g 1 ^ n := by
  induction n with | zero => simp | succ n ih => ?_
  rw [scaledDArcaisPoly_succ_range, mul_comm X, coeff_mul_X, finsetSum_coeff,
    Finset.sum_eq_single 0 (fun j hj _ ↦ by
      rw [Finset.mem_range] at hj
      rw [coeff_C_mul, coeff_scaledDArcaisPoly_of_lt g (by lia), mul_zero]) (by simp)]
  simp [ih, pow_succ']
private lemma natDegree_scaledDArcaisPoly {g : ℕ → ℤ} (hg1 : g 1 = 1) (n : ℕ) :
    (scaledDArcaisPoly g n).natDegree = n := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun _ hm ↦
    coeff_scaledDArcaisPoly_of_lt g hm) (le_natDegree_of_ne_zero ?_)
  rw [coeff_scaledDArcaisPoly_self, hg1, one_pow]; exact one_ne_zero
/-- When $g(1) = 1$, $A_n^g(X) \in \mathbb{Z}[X]$ is monic for every $n \in \mathbb{N}$. -/
theorem monic_scaledDArcaisPoly {g : ℕ → ℤ} (hg1 : g 1 = 1) (n : ℕ) :
    (scaledDArcaisPoly g n).Monic := by
  rw [Monic, leadingCoeff, natDegree_scaledDArcaisPoly hg1, coeff_scaledDArcaisPoly_self, hg1,
    one_pow]
/-- When $g(1) = 1$, $A_n^g(X)$ has degree $n$ for every $n \in \mathbb{N}$. -/
theorem degree_scaledDArcaisPoly {g : ℕ → ℤ} (hg1 : g 1 = 1) (n : ℕ) :
    (scaledDArcaisPoly g n).degree = (n : WithBot ℕ) := by
  rw [degree_eq_natDegree (monic_scaledDArcaisPoly hg1 n).ne_zero, natDegree_scaledDArcaisPoly hg1]
/-- The generalized D'Arcais polynomial $P_n^g(X) := \frac{1}{n!} A_n^g(X) \in \mathbb{Q}[X]$. -/
noncomputable def dArcaisPoly (g : ℕ → ℤ) (n : ℕ) : ℚ[X] :=
  (n.factorial : ℚ)⁻¹ • (scaledDArcaisPoly g n).map (algebraMap ℤ ℚ)
/-- Definitional unfolding of `dArcaisPoly`. -/
theorem dArcaisPoly_def (g : ℕ → ℤ) (n : ℕ) :
    dArcaisPoly g n =
      (n.factorial : ℚ)⁻¹ • (scaledDArcaisPoly g n).map (algebraMap ℤ ℚ) := by
  rfl
@[simp, grind =]
theorem dArcaisPoly_zero (g : ℕ → ℤ) : dArcaisPoly g 0 = 1 := by simp [dArcaisPoly_def]
@[simp, grind =] theorem dArcaisPoly_one (g : ℕ → ℤ) : dArcaisPoly g 1 = C (g 1 : ℚ) * X := by
  simp [dArcaisPoly_def]
/-- Scaling $P_n^g(X)$ by $n!$ recovers the rational cast of $A_n^g(X)$. -/
theorem nsmul_factorial_dArcaisPoly (g : ℕ → ℤ) (n : ℕ) :
    n.factorial • dArcaisPoly g n = (scaledDArcaisPoly g n).map (algebraMap ℤ ℚ) := by
  rw [dArcaisPoly_def, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_smul]
/-- Mapping $A_n^g(X)$ from $\mathbb{Z}[X]$ to $\mathbb{Q}[X]$ equals $n! P_n^g(X)$. -/
theorem map_scaledDArcaisPoly_rat (g : ℕ → ℤ) (n : ℕ) :
    (scaledDArcaisPoly g n).map (algebraMap ℤ ℚ) = C (n.factorial : ℚ) * dArcaisPoly g n := by
  rw [← nsmul_factorial_dArcaisPoly, nsmul_eq_mul, ← C_eq_natCast]
/-- Recurrence $P_{n+1}^g(X) = \frac{X}{n+1} \sum_{k=1}^{n+1} g(k) P_{n+1-k}^g(X)$. -/
theorem dArcaisPoly_succ (g : ℕ → ℤ) (n : ℕ) :
    dArcaisPoly g (n + 1) = C ((n + 1 : ℚ)⁻¹) * X *
      ∑ k ∈ Finset.Icc 1 (n + 1), C (g k : ℚ) * dArcaisPoly g (n + 1 - k) := by
  rw [dArcaisPoly_def, smul_eq_C_mul, scaledDArcaisPoly_succ, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_sum, ← mul_assoc, mul_comm (C (((n + 1).factorial : ℚ)⁻¹) : ℚ[X]) X, mul_assoc,
    mul_comm (C ((n + 1 : ℚ)⁻¹)) X, mul_assoc]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, Int.cast_mul,
    Int.cast_natCast]; simp only [dArcaisPoly_def, smul_eq_C_mul, ← mul_assoc, ← C_mul]; congr 2
  have hdesc : (n.descFactorial (k - 1) : ℚ) * ((n + 1 - k).factorial : ℚ) = (n.factorial : ℚ) := by
    rw [show n + 1 - k = n - (k - 1) by lia]
    exact_mod_cast (Nat.mul_comm _ _).trans (Nat.factorial_mul_descFactorial (by lia))
  field_simp [show (n + 1 : ℚ) ≠ 0 by positivity,
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1 - k)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← hdesc]; ring
/-- Specialization of `dArcaisPoly` to $g = \sigma$ agrees with canonical `Polynomial.dArcais`. -/
theorem dArcaisPoly_sigmaOneZ_eq_dArcais (n : ℕ) :
    dArcaisPoly sigmaOneZ n = Polynomial.dArcais ℚ n := by
  induction n using Nat.strong_induction_on with | ind n ih => ?_
  rcases n with _ | n
  · rw [dArcaisPoly_zero, Polynomial.dArcais_zero]
  · rw [dArcaisPoly_succ, Polynomial.dArcais_of_one_le ℚ (Nat.succ_pos n)]
    congr 1
    · push_cast; simp
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [sigmaOneZ_def, Int.cast_natCast, Nat.succ_eq_add_one, ih (n + 1 - k) (by lia)]
/-- In any commutative $\mathbb{Q}$-algebra $R$, $P_n^g(x) = 0$ if and only if $A_n^g(x) = 0$. -/
theorem aeval_dArcaisPoly_eq_zero_iff_aeval_scaledDArcaisPoly_eq_zero {R : Type*} [CommRing R]
    [Algebra ℚ R] (g : ℕ → ℤ) (n : ℕ) (x : R) :
    aeval x (dArcaisPoly g n) = 0 ↔ aeval x (scaledDArcaisPoly g n) = 0 := by
  have hmap := congrArg (aeval x) (map_scaledDArcaisPoly_rat g n)
  rw [aeval_map_algebraMap, map_mul, aeval_C] at hmap; rw [hmap]
  exact ((IsUnit.mk0 (n.factorial : ℚ)
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).map (algebraMap ℚ R)).mul_right_eq_zero.symm
/-- Over a $\mathbb{Q}$-algebra field $K$, an algebraic element $\alpha \in K$ is a root of
$P_n^g(X)$ if and only if $\mathrm{minpoly}_{\mathbb{Q}}(\alpha) \mid P_n^g(X)$. -/
theorem aeval_dArcaisPoly_eq_zero_iff_minpoly_dvd {K : Type*} [Field K] [Algebra ℚ K]
    (g : ℕ → ℤ) (n : ℕ) {α : K} (hα : IsIntegral ℚ α) :
    aeval α (dArcaisPoly g n) = 0 ↔ minpoly ℚ α ∣ dArcaisPoly g n := by
  refine ⟨fun hp ↦ ?_, fun ⟨q, hq⟩ ↦ by rw [hq, map_mul, minpoly.aeval, zero_mul]⟩
  rw [← modByMonic_eq_zero_iff_dvd (minpoly.monic hα)]; by_contra hnz
  exact (minpoly.degree_le_of_ne_zero ℚ α hnz
    ((aeval_modByMonic_eq_self_of_root (minpoly.aeval ℚ α)).trans hp)).not_gt
    (degree_modByMonic_lt _ (minpoly.monic hα))
/-- If $\alpha$ is integral over $\mathbb{Z}$ in a $\mathbb{Q}$-algebra domain $R$ and
$P_n^g(\alpha) = 0$, then $\mathrm{minpoly}_{\mathbb{Z}}(\alpha) \mid A_n^g(X)$. -/
theorem minpoly_int_dvd_scaledDArcaisPoly_of_aeval_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    [Algebra ℚ R] {g : ℕ → ℤ} {n : ℕ} {α : R} (hα : IsIntegral ℤ α)
    (h0 : aeval α (dArcaisPoly g n) = 0) : minpoly ℤ α ∣ scaledDArcaisPoly g n := by
  have : CharZero R := Algebra.charZero_of_charZero ℚ R; exact minpoly.isIntegrallyClosed_dvd hα
    ((aeval_dArcaisPoly_eq_zero_iff_aeval_scaledDArcaisPoly_eq_zero g n α).mp h0)
/-- When $g(1) = 1$, every root $\alpha$ of $P_n^g(X)$ in a commutative $\mathbb{Q}$-algebra $R$
is integral over $\mathbb{Z}$. -/
theorem isIntegral_of_aeval_dArcaisPoly_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    {g : ℕ → ℤ} (hg1 : g 1 = 1) {n : ℕ} {α : R} (h0 : aeval α (dArcaisPoly g n) = 0) :
    IsIntegral ℤ α :=
  ⟨scaledDArcaisPoly g n, monic_scaledDArcaisPoly hg1 n,
    (aeval_dArcaisPoly_eq_zero_iff_aeval_scaledDArcaisPoly_eq_zero g n α).mp h0⟩
/-- Formal generating series $\sum_{n=0}^\infty P_n^g(X) q^n \in (\mathbb{Q}[X])⟦q⟧$. -/
noncomputable def dArcaisGenSeries (g : ℕ → ℤ) : PowerSeries ℚ[X] := PowerSeries.mk (dArcaisPoly g)
/-- Definitional unfolding of `dArcaisGenSeries`. -/
theorem dArcaisGenSeries_def (g : ℕ → ℤ) :
    dArcaisGenSeries g = PowerSeries.mk (dArcaisPoly g) := by rfl
/-- Coefficient extraction for `dArcaisGenSeries`. -/
theorem coeff_dArcaisGenSeries (g : ℕ → ℤ) (n : ℕ) :
    PowerSeries.coeff n (dArcaisGenSeries g) = dArcaisPoly g n := by
  rw [dArcaisGenSeries_def, PowerSeries.coeff_mk]
/-- Canonical generating-series coefficient bridge: the $q^n$-coefficient of
`dArcaisGenSeries sigmaOneZ` equals `Polynomial.dArcais ℚ n`. -/
theorem coeff_dArcaisGenSeries_sigmaOneZ (n : ℕ) :
    PowerSeries.coeff n (dArcaisGenSeries sigmaOneZ) = Polynomial.dArcais ℚ n := by
  rw [coeff_dArcaisGenSeries, dArcaisPoly_sigmaOneZ_eq_dArcais]
/-- Logarithmic exponent series $X \sum_{n=1}^\infty g(n) \frac{q^n}{n} \in (\mathbb{Q}[X])⟦q⟧$. -/
noncomputable def dArcaisExpArg (g : ℕ → ℤ) : PowerSeries ℚ[X] :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else C ((g n : ℚ) / (n : ℚ)) * X
/-- Definitional unfolding of `dArcaisExpArg`. -/
theorem dArcaisExpArg_def (g : ℕ → ℤ) : dArcaisExpArg g =
    PowerSeries.mk fun n ↦ if n = 0 then 0 else C ((g n : ℚ) / (n : ℚ)) * X := by rfl
/-- Coefficient extraction for `dArcaisExpArg`. -/
theorem coeff_dArcaisExpArg (g : ℕ → ℤ) (n : ℕ) :
    PowerSeries.coeff n (dArcaisExpArg g) =
      if n = 0 then 0 else C ((g n : ℚ) / (n : ℚ)) * X := by
  rw [dArcaisExpArg_def, PowerSeries.coeff_mk]
/-- Constant coefficient of `dArcaisExpArg` is zero. -/
theorem constantCoeff_dArcaisExpArg (g : ℕ → ℤ) :
    PowerSeries.constantCoeff (dArcaisExpArg g) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_dArcaisExpArg, ite_eq_left rfl]
/-- Exponential generating function identity
$\sum_{n=0}^\infty P_n^g(X) q^n = \exp\left(X \sum_{n=1}^\infty g(n) \frac{q^n}{n}\right)$. -/
theorem dArcaisGenSeries_eq_subst_exp (g : ℕ → ℤ) :
    dArcaisGenSeries g = (PowerSeries.exp ℚ[X]).subst (dArcaisExpArg g) := by
  have hc : PowerSeries.constantCoeff (dArcaisGenSeries g) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_dArcaisGenSeries, dArcaisPoly_zero]
  have hlog : PowerSeries.logOf (dArcaisGenSeries g) = dArcaisExpArg g := by
    rw [show dArcaisExpArg g = PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • (C (g n : ℚ) * X) by
      refine PowerSeries.ext fun n ↦ ?_; rw [coeff_dArcaisExpArg, PowerSeries.coeff_mk]
      rcases n with _ | n; · simp
      · rw [ite_eq_right (Nat.succ_ne_zero n), smul_eq_C_mul, ← mul_assoc, ← C_mul,
          div_eq_inv_mul], PowerSeries.logOf_eq_mk_iff hc]
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_derivative, coeff_dArcaisGenSeries, dArcaisPoly_succ,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      show (n : ℚ[X]) + 1 = C (n + 1 : ℚ) by simp,
      show ∑ k ∈ Finset.Icc 1 (n + 1), C (g k : ℚ) * dArcaisPoly g (n + 1 - k) =
          ∑ j ∈ Finset.range (n + 1), C (g (j + 1) : ℚ) * dArcaisPoly g (n - j) by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j, Nat.add_sub_add_right],
      show ∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff (j, n - j).1 (PowerSeries.mk fun m ↦ C (g (m + 1) : ℚ) * X) *
            PowerSeries.coeff (j, n - j).2 (dArcaisGenSeries g) =
          X * ∑ j ∈ Finset.range (n + 1), C (g (j + 1) : ℚ) * dArcaisPoly g (n - j) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [PowerSeries.coeff_mk, coeff_dArcaisGenSeries]; ring,
      show C ((n + 1 : ℚ)⁻¹) * X *
          (∑ j ∈ Finset.range (n + 1), C (g (j + 1) : ℚ) * dArcaisPoly g (n - j)) * C (n + 1 : ℚ) =
        (C ((n + 1 : ℚ)⁻¹) * C (n + 1 : ℚ)) *
          (X * ∑ j ∈ Finset.range (n + 1), C (g (j + 1) : ℚ) * dArcaisPoly g (n - j)) by ring,
      ← C_mul, inv_mul_cancel₀ (by positivity), C_1, one_mul]
  rw [← hlog, PowerSeries.subst_exp_logOf hc]
/-- Formal Euler factor $(1 - q^k)^{-c X} = \exp(-c X \log(1 - q^k)) \in (\mathbb{Q}[X])⟦q⟧$. -/
noncomputable def dArcaisEulerFactor (c : ℚ) (k : ℕ) : PowerSeries ℚ[X] :=
  if k = 0 then 1 else (PowerSeries.exp ℚ[X]).subst
    (PowerSeries.C (-(C c * X)) * PowerSeries.logOf (1 - PowerSeries.X ^ k))
/-- Definitional unfolding of `dArcaisEulerFactor`. -/
theorem dArcaisEulerFactor_def (c : ℚ) (k : ℕ) :
    dArcaisEulerFactor c k = if k = 0 then 1 else (PowerSeries.exp ℚ[X]).subst
      (PowerSeries.C (-(C c * X)) * PowerSeries.logOf (1 - PowerSeries.X ^ k)) := by rfl
@[simp, grind =] theorem dArcaisEulerFactor_zero (c : ℚ) : dArcaisEulerFactor c 0 = 1 := by
  simp [dArcaisEulerFactor_def]
/-- Evaluation of `dArcaisEulerFactor` for $k \ge 1$. -/
theorem dArcaisEulerFactor_of_pos (c : ℚ) {k : ℕ} (hk : 1 ≤ k) :
    dArcaisEulerFactor c k = (PowerSeries.exp ℚ[X]).subst
      (PowerSeries.C (-(C c * X)) * PowerSeries.logOf (1 - PowerSeries.X ^ k)) := by
  rw [dArcaisEulerFactor_def, ite_eq_right (by lia)]
private lemma subst_exp_add {A : Type*} [CommRing A] [Algebra ℚ A] {u v : PowerSeries A}
    (hu : PowerSeries.constantCoeff u = 0) (hv : PowerSeries.constantCoeff v = 0) :
    (PowerSeries.exp A).subst (u + v) =
      (PowerSeries.exp A).subst u * (PowerSeries.exp A).subst v := by
  have huv : PowerSeries.constantCoeff (u + v) = 0 := by rw [map_add, hu, hv, add_zero]
  rw [← PowerSeries.logOf_inj (PowerSeries.constantCoeff_subst_exp huv)
      (by rw [map_mul, PowerSeries.constantCoeff_subst_exp hu,
            PowerSeries.constantCoeff_subst_exp hv, mul_one]),
    PowerSeries.logOf_subst_exp huv, PowerSeries.logOf_mul (PowerSeries.constantCoeff_subst_exp hu)
      (PowerSeries.constantCoeff_subst_exp hv),
    PowerSeries.logOf_subst_exp hu, PowerSeries.logOf_subst_exp hv]
private lemma prod_subst_exp {ι A : Type*} [CommRing A] [Algebra ℚ A] (s : Finset ι)
    (f : ι → PowerSeries A) (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 0) :
    (∏ i ∈ s, (PowerSeries.exp A).subst (f i)) = (PowerSeries.exp A).subst (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← PowerSeries.logOf_inj (map_one _)
      (PowerSeries.constantCoeff_subst_exp (map_zero _)), PowerSeries.logOf_one,
      PowerSeries.logOf_subst_exp (map_zero _)]
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has,
      subst_exp_add (hf a (Finset.mem_insert_self a s))
        (by rw [map_sum]; exact Finset.sum_eq_zero fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
private lemma coeff_subst_eq_of_coeff_eq {A : Type*} [CommRing A] {u v H : PowerSeries A}
    (hu0 : PowerSeries.constantCoeff u = 0) (hv0 : PowerSeries.constantCoeff v = 0) {N : ℕ}
    (huv : ∀ m ≤ N, PowerSeries.coeff m u = PowerSeries.coeff m v) {n : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (H.subst u) = PowerSeries.coeff n (H.subst v) := by
  have hpow : ∀ r : ℕ, ∀ {m : ℕ}, m ≤ N → PowerSeries.coeff m (u ^ r) =
      PowerSeries.coeff m (v ^ r) := fun r ↦ by
    induction r with | zero => exact fun _ ↦ rfl | succ r ih => ?_
    intro m hm; rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have := Finset.mem_antidiagonal.mp hij; rw [ih (by lia), huv ij.2 (by lia)]
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hu0),
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hv0)]
  exact finsum_congr fun d ↦ by rw [hpow d hn]
private lemma logOf_one_sub_X_pow {A : Type*} [CommRing A] [Algebra ℚ A] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.logOf (1 - PowerSeries.X ^ k : PowerSeries A) =
      PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • (if k ∣ n then -(k : A) else 0) := by
  rw [PowerSeries.logOf_eq_mk_iff (by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by lia), sub_zero])]
  refine PowerSeries.ext fun n ↦ ?_
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mk, map_sub, PowerSeries.derivative_one,
    zero_sub, map_neg, PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_natCast_mul, PowerSeries.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [Nat.add_sub_cancel]
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · simp [show ¬ m + 1 ≤ n by lia, show n ≠ m by lia,
      Nat.not_dvd_of_pos_of_lt (by lia : 0 < n + 1) (by lia : n + 1 < m + 1)]
  · simp
  · rw [ite_eq_left (by lia : m + 1 ≤ n), ite_eq_right (by lia : n ≠ m), PowerSeries.coeff_mk]
    simp only [show m + 1 ∣ n + 1 ↔ m + 1 ∣ n - (m + 1) + 1 by
      rw [show n + 1 = (n - (m + 1) + 1) + (m + 1) by lia, Nat.dvd_add_self_right], sub_self,
      neg_zero]
/-- Finite Euler-product identity: for $n \le N$, the $q^n$-coefficient of
$\prod_{k=1}^N (1 - q^k)^{-f_g(k) X}$ equals $P_n^g(X)$. -/
theorem coeff_prod_dArcaisEulerFactor_eq (g : ℕ → ℤ) {N n : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (∏ k ∈ Finset.Icc 1 N, dArcaisEulerFactor (rescaledMoebiusConv g k) k) =
      dArcaisPoly g n := by
  let F : ℕ → PowerSeries ℚ[X] := fun k ↦
    PowerSeries.C (-(C (rescaledMoebiusConv g k) * X)) * PowerSeries.logOf (1 - PowerSeries.X ^ k)
  have hF0 : ∀ k ∈ Finset.Icc 1 N, PowerSeries.constantCoeff (F k) = 0 := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; dsimp only [F]
    rw [map_mul, PowerSeries.constantCoeff_logOf (by
      rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by lia), sub_zero]),
      mul_zero]
  have hprod : (∏ k ∈ Finset.Icc 1 N, dArcaisEulerFactor (rescaledMoebiusConv g k) k) =
      ∏ k ∈ Finset.Icc 1 N, (PowerSeries.exp ℚ[X]).subst (F k) :=
    Finset.prod_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; rw [dArcaisEulerFactor_def, ite_eq_right (by lia)]
  rw [hprod, prod_subst_exp _ _ hF0, ← coeff_dArcaisGenSeries, dArcaisGenSeries_eq_subst_exp]
  refine coeff_subst_eq_of_coeff_eq (by rw [map_sum]; exact Finset.sum_eq_zero hF0)
    (constantCoeff_dArcaisExpArg g) (fun m hm ↦ ?_) hn
  rcases m with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_sum, Finset.sum_eq_zero hF0,
      constantCoeff_dArcaisExpArg]
  · rw [map_sum, coeff_dArcaisExpArg, ite_eq_right (Nat.succ_ne_zero m),
      Finset.sum_congr rfl fun k hk ↦ show PowerSeries.coeff (m + 1) (F k) = if k ∣ m + 1 then
        C ((k : ℚ) * rescaledMoebiusConv g k / (m + 1 : ℚ)) * X else 0 by
        rw [Finset.mem_Icc] at hk; dsimp only [F]
        rw [PowerSeries.coeff_C_mul, logOf_one_sub_X_pow hk.1, PowerSeries.coeff_mk]
        split_ifs with hdvd
        · rw [smul_neg, mul_neg, neg_mul, neg_neg, Polynomial.smul_eq_C_mul, ← C_eq_natCast,
            ← show C ((m + 1 : ℕ) : ℚ)⁻¹ * C (k : ℚ) * C (rescaledMoebiusConv g k) =
              C ((k : ℚ) * rescaledMoebiusConv g k / (m + 1 : ℚ)) by
              simp only [← C_mul, Nat.cast_add, Nat.cast_one]; congr 1; ring]; ring
        · rw [smul_zero, mul_zero],
      ← Finset.sum_filter, show (Finset.Icc 1 N).filter (· ∣ m + 1) = (m + 1).divisors by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨fun ⟨_, hd⟩ ↦ ⟨hd, Nat.succ_ne_zero m⟩, fun ⟨hd, _⟩ ↦
          ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.succ_pos m),
            (Nat.le_of_dvd (Nat.succ_pos m) hd).trans hm⟩, hd⟩⟩,
      ← Finset.sum_mul]; congr 1
    have hsum_q := congrArg C (sum_divisors_mul_rescaledMoebiusConv g (Nat.succ_pos m))
    rw [map_sum] at hsum_q; rw [show ∑ x ∈ (m + 1).divisors,
          C ((x : ℚ) * rescaledMoebiusConv g x / (m + 1 : ℚ)) =
        (∑ x ∈ (m + 1).divisors, C ((x : ℚ) * rescaledMoebiusConv g x)) * C ((m + 1 : ℚ)⁻¹) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by rw [div_eq_mul_inv, C_mul],
      hsum_q, ← C_mul, Nat.cast_add, Nat.cast_one, ← div_eq_mul_inv]
/-- Classical specialization of the finite Euler-product identity to $g = \sigma$: for $n \le N$,
the $q^n$-coefficient of $\prod_{k=1}^N (1 - q^k)^{-X}$ equals $P_n^\sigma(X)$. -/
theorem coeff_prod_dArcaisEulerFactor_sigmaOneZ_eq {N n : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (∏ k ∈ Finset.Icc 1 N, dArcaisEulerFactor 1 k) =
      dArcaisPoly sigmaOneZ n := by
  rw [← coeff_prod_dArcaisEulerFactor_eq sigmaOneZ hn]
  refine congrArg (PowerSeries.coeff n) (Finset.prod_congr rfl fun k hk ↦ ?_)
  rw [Finset.mem_Icc] at hk; rw [rescaledMoebiusConv_sigmaOneZ hk.1]
/-- Canonical Euler-product coefficient bridge: for $n \le N$, the $q^n$-coefficient of
$\prod_{k=1}^N (1 - q^k)^{-X}$ equals `Polynomial.dArcais ℚ n`. -/
theorem coeff_prod_dArcaisEulerFactor_dArcais_eq {N n : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (∏ k ∈ Finset.Icc 1 N, dArcaisEulerFactor 1 k) =
      Polynomial.dArcais ℚ n := by
  rw [coeff_prod_dArcaisEulerFactor_sigmaOneZ_eq hn, dArcaisPoly_sigmaOneZ_eq_dArcais]

/-- Multiplicity tuples $m : \mathrm{Fin}\, n \to \mathbb{N}$ of partitions of $n$ of length $s$. -/
def dArcaisPartitions (n s : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter fun m ↦
    ∑ j : Fin n, ((j : ℕ) + 1) * m j = n ∧ ∑ j : Fin n, m j = s
/-- Definitional unfolding of `dArcaisPartitions`. -/
theorem dArcaisPartitions_def (n s : ℕ) : dArcaisPartitions n s =
    (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter fun m ↦
      ∑ j : Fin n, ((j : ℕ) + 1) * m j = n ∧ ∑ j : Fin n, m j = s := by rfl
/-- Membership characterization for `dArcaisPartitions`. -/
theorem mem_dArcaisPartitions_iff {n s : ℕ} {m : Fin n → ℕ} :
    m ∈ dArcaisPartitions n s ↔
      ∑ j : Fin n, ((j : ℕ) + 1) * m j = n ∧ ∑ j : Fin n, m j = s := by
  rw [dArcaisPartitions_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ ?_, h1, h2⟩⟩; rw [Finset.mem_range]
  have hle1 := Nat.le_mul_of_pos_left (m j) (Nat.succ_pos (j : ℕ))
  have hle2 := Finset.single_le_sum (f := fun i : Fin n ↦ ((i : ℕ) + 1) * m i)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j); lia
private lemma coeff_subst_exp_monomial (a : ℚ[X]) {k : ℕ} (hk : k ≠ 0) (d : ℕ) :
    PowerSeries.coeff d ((PowerSeries.exp ℚ[X]).subst (PowerSeries.monomial k a)) =
      if k ∣ d then C (((d / k).factorial : ℚ)⁻¹) * a ^ (d / k) else 0 := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.monomial k a) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial,
      ite_eq_right hk.symm]
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' h0)]
  split_ifs with hdvd
  · rw [finsum_eq_single _ (d / k) (fun r hr ↦ by
      rw [PowerSeries.monomial_pow, PowerSeries.coeff_monomial, ite_eq_right, smul_zero]
      exact fun hmul ↦ hr (by rw [hmul, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk)])),
      PowerSeries.monomial_pow, Nat.div_mul_cancel hdvd, PowerSeries.coeff_monomial_same,
      PowerSeries.coeff_exp, one_div, Polynomial.algebraMap_eq, smul_eq_mul]
  · refine finsum_eq_zero_of_forall_eq_zero fun r ↦ ?_
    rw [PowerSeries.monomial_pow, PowerSeries.coeff_monomial, ite_eq_right, smul_zero]
    exact fun hmul ↦ hdvd ⟨r, by rw [hmul, mul_comm]⟩
/-- Partition coefficient formula for $A_n^g(X)$: for all $n, s \in \mathbb{N}$,
$a_n^g(s) = n! \sum_{\lambda \in P(n), |\lambda| = s} \prod_{j=1}^n \frac{1}{m_j!}
\left(\frac{g(j)}{j}\right)^{m_j}$. -/
theorem coeff_scaledDArcaisPoly_eq_sum_partitions (g : ℕ → ℤ) (n s : ℕ) :
    ((scaledDArcaisPoly g n).coeff s : ℚ) = (n.factorial : ℚ) * ∑ m ∈ dArcaisPartitions n s,
      ∏ j : Fin n,
        ((m j).factorial : ℚ)⁻¹ * ((g ((j : ℕ) + 1) : ℚ) / (((j : ℕ) + 1) : ℚ)) ^ (m j) := by
  rw [show ((scaledDArcaisPoly g n).coeff s : ℚ) = (n.factorial : ℚ) * (dArcaisPoly g n).coeff s by
    simpa [coeff_map] using congrArg (fun P : ℚ[X] ↦ P.coeff s) (map_scaledDArcaisPoly_rat g n)]
  congr 1; let c : Fin n → ℚ := fun j ↦ (g ((j : ℕ) + 1) : ℚ) / (((j : ℕ) + 1) : ℚ)
  let term : Fin n → PowerSeries ℚ[X] := fun j ↦ PowerSeries.monomial ((j : ℕ) + 1) (C (c j) * X)
  have hterm0 : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      PowerSeries.constantCoeff (term j) = 0 := fun j _ ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial,
      ite_eq_right (Nat.succ_ne_zero _).symm]
  rw [show dArcaisPoly g n =
      PowerSeries.coeff n (∏ j : Fin n, (PowerSeries.exp ℚ[X]).subst (term j)) by
    rw [prod_subst_exp _ _ hterm0, ← coeff_dArcaisGenSeries, dArcaisGenSeries_eq_subst_exp]
    refine coeff_subst_eq_of_coeff_eq (constantCoeff_dArcaisExpArg g)
      (by rw [map_sum]; exact Finset.sum_eq_zero hterm0) (fun m hm ↦ ?_) le_rfl
    rw [map_sum, coeff_dArcaisExpArg]; rcases m with _ | m
    · rw [ite_eq_left rfl]; symm; exact Finset.sum_eq_zero fun j _ ↦ by
        rw [PowerSeries.coeff_monomial, ite_eq_right (Nat.succ_ne_zero _).symm]
    · rw [ite_eq_right (Nat.succ_ne_zero m)]; symm
      rw [Finset.sum_eq_single ⟨m, by lia⟩ (fun j _ hjne ↦ by
        rw [PowerSeries.coeff_monomial, ite_eq_right]
        exact fun heq ↦ hjne (Fin.ext (by lia))) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [term, c], PowerSeries.coeff_prod, finsetSum_coeff]
  let emb : (Fin n → ℕ) ↪ (Fin n →₀ ℕ) :=
    ⟨fun m ↦ Finsupp.equivFunOnFinite.symm fun j ↦ ((j : ℕ) + 1) * m j, fun m₁ m₂ h ↦
      _root_.funext fun (j : Fin n) ↦ Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (j : ℕ))
        (congrFun (congrArg Finsupp.equivFunOnFinite h) j)⟩
  have hsub : (dArcaisPartitions n s).map emb ⊆ (Finset.univ : Finset (Fin n)).finsuppAntidiag n :=
    fun _ hmem ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hmem; rw [mem_dArcaisPartitions_iff] at hm
      refine Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩
      change ∑ i : Fin n,
          (Finsupp.equivFunOnFinite.symm fun (j : Fin n) ↦ ((j : ℕ) + 1) * m j) i = n
      simpa using hm.1
  rw [← Finset.sum_subset hsub fun l hl hnot ↦ ?_, Finset.sum_map]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [mem_dArcaisPartitions_iff] at hm
    rw [Finset.prod_congr rfl fun j _ ↦ show
        PowerSeries.coeff (emb m j) ((PowerSeries.exp ℚ[X]).subst (term j)) =
          C (((m j).factorial : ℚ)⁻¹ * c j ^ m j) * X ^ m j by
      have hdiv : ((j : ℕ) + 1) ∣ emb m j := ⟨m j, rfl⟩
      have hq : emb m j / ((j : ℕ) + 1) = m j := Nat.mul_div_cancel_left _ (Nat.succ_pos _)
      rw [coeff_subst_exp_monomial _ (Nat.succ_ne_zero _) (emb m j), ite_eq_left hdiv, hq, mul_pow,
        ← C_pow, ← mul_assoc, ← C_mul],
      Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, hm.2, coeff_C_mul_X_pow,
      ite_eq_left rfl]
  · by_cases hdiv : ∀ j : Fin n, ((j : ℕ) + 1) ∣ l j
    · let m : Fin n → ℕ := fun j ↦ l j / ((j : ℕ) + 1)
      have hemb : emb m = l := by ext j; exact Nat.mul_div_cancel' (hdiv j)
      have hsum : ∑ j : Fin n, ((j : ℕ) + 1) * m j = n :=
        (Finset.sum_congr rfl fun j _ ↦ Nat.mul_div_cancel' (hdiv j)).trans
          (Finset.mem_finsuppAntidiag.mp hl).1
      have hnes : ∑ j : Fin n, m j ≠ s := fun hs ↦ hnot
        (Finset.mem_map.mpr ⟨m, mem_dArcaisPartitions_iff.mpr ⟨hsum, hs⟩, hemb⟩)
      rw [Finset.prod_congr rfl fun j _ ↦ by
          rw [coeff_subst_exp_monomial _ (Nat.succ_ne_zero _) (l j), ite_eq_left (hdiv j), mul_pow,
            ← C_pow, ← mul_assoc, ← C_mul],
        Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, coeff_C_mul_X_pow,
        ite_eq_right hnes.symm]
    · push Not at hdiv; obtain ⟨j, hj⟩ := hdiv
      have hp0 : (∏ i ∈ (Finset.univ : Finset (Fin n)),
          PowerSeries.coeff (l i) ((PowerSeries.exp ℚ[X]).subst (term i))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j)
          (by rw [coeff_subst_exp_monomial _ (Nat.succ_ne_zero _) (l j), ite_eq_right hj])
      rw [hp0, coeff_zero]
private lemma dArcaisPartitions_prime_one {p : ℕ} (hp : p.Prime) :
    dArcaisPartitions p 1 =
      {fun j : Fin p ↦ if j = ⟨p - 1, Nat.sub_lt hp.pos zero_lt_one⟩ then 1 else 0} := by
  have hp1 : 1 < p := hp.one_lt
  let j₀ : Fin p := ⟨p - 1, Nat.sub_lt hp.pos zero_lt_one⟩
  ext m; rw [mem_dArcaisPartitions_iff, Finset.mem_singleton]; constructor
  · rintro ⟨hsum1, hsum2⟩
    have hdiff : ∑ j : Fin p, (p - 1 - (j : ℕ)) * m j = 0 := by
      have hadd : (∑ j : Fin p, (p - 1 - (j : ℕ)) * m j) + ∑ j : Fin p, ((j : ℕ) + 1) * m j =
          p * ∑ j : Fin p, m j := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have := j.isLt; rw [← add_mul]; congr 1; lia
      rw [hsum1, hsum2, mul_one] at hadd; lia
    have hzero : ∀ j : Fin p, j ≠ j₀ → m j = 0 := fun j hj ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hdiff j
        (Finset.mem_univ j)
      have := j.isLt; have : (j : ℕ) ≠ p - 1 := fun h ↦ hj (Fin.ext h)
      rcases mul_eq_zero.mp h0 with _ | hm0; · lia
      · exact hm0
    have hmj₀ : m j₀ = 1 := by
      rw [← hsum2, Finset.sum_eq_single j₀ (fun j _ hj ↦ hzero j hj)
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]
    ext j; by_cases hj : j = j₀
    · rw [hj, hmj₀, ite_eq_left rfl]
    · rw [hzero j hj, ite_eq_right hj]
  · rintro rfl; simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]; lia

private lemma coeff_scaledDArcaisPoly_prime_zmod_eq_zero (g : ℕ → ℤ) {p s : ℕ} (hp : p.Prime)
    (hs2 : 1 < s) (hsp : s < p) : ((scaledDArcaisPoly g p).coeff s : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩ ; let F : ℕ := (p - 1).factorial
  have hF_nzd : ((F ^ (p + s) : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_pow, ZMod.wilsons_lemma p]; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hdvd_j : ∀ m ∈ dArcaisPartitions p s, ∀ j : Fin p,
      (m j).factorial * ((j : ℕ) + 1) ^ m j ∣ F * F ^ m j := fun m hm j ↦ by
    rw [mem_dArcaisPartitions_iff] at hm
    have hmj_le : m j ≤ p - 1 := by
      have := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j); lia
    refine mul_dvd_mul (Nat.factorial_dvd_factorial hmj_le) ?_
    rcases eq_or_ne (m j) 0 with h0 | hne0; · rw [h0, pow_zero, pow_zero]
    · refine pow_dvd_pow_of_dvd (Nat.dvd_factorial (Nat.succ_pos _) ?_) _
      have hsum_j : (∑ i : Fin p, (i : ℕ) * m i) + s = p := by
        rw [← hm.2, ← Finset.sum_add_distrib]
        exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans hm.1
      have := Finset.single_le_sum (f := fun i : Fin p ↦ (i : ℕ) * m i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      have := Nat.le_mul_of_pos_right (j : ℕ) (Nat.pos_of_ne_zero hne0); lia
  let N : (Fin p → ℕ) → ℤ := fun m ↦ ∏ j : Fin p,
    ((F * F ^ m j / ((m j).factorial * ((j : ℕ) + 1) ^ m j) : ℕ) : ℤ) * g ((j : ℕ) + 1) ^ m j
  have hint : (F ^ (p + s) : ℕ) * (scaledDArcaisPoly g p).coeff s =
      (p.factorial : ℤ) * ∑ m ∈ dArcaisPartitions p s, N m := by
    refine Int.cast_injective (α := ℚ) ?_
    rw [Int.cast_mul, Int.cast_natCast, coeff_scaledDArcaisPoly_eq_sum_partitions]
    simp only [Int.cast_mul, Int.cast_sum, Int.cast_natCast]
    rw [mul_left_comm ((F ^ (p + s) : ℕ) : ℚ), Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hFp : ((F ^ (p + s) : ℕ) : ℚ) = ∏ j : Fin p, ((F * F ^ m j : ℕ) : ℚ) := by
      rw [← Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.prod_pow_eq_pow_sum, (mem_dArcaisPartitions_iff.mp hm).2,
        ← pow_add]
    rw [hFp]; simp only [N, Int.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hd_eq : ((F * F ^ m j : ℕ) : ℚ) =
        ((F * F ^ m j / ((m j).factorial * ((j : ℕ) + 1) ^ m j) : ℕ) : ℚ) *
          (((m j).factorial : ℚ) * (((j : ℕ) : ℚ) + 1) ^ m j) := by
      exact_mod_cast (Nat.div_mul_cancel (hdvd_j m hm j)).symm
    have hf0 : ((m j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj0 : (((j : ℕ) : ℚ) + 1) ≠ 0 := by positivity
    rw [hd_eq, Int.cast_mul, Int.cast_natCast, mul_assoc]; congr 1; push_cast
    rw [show ((m j).factorial : ℚ) * (((j : ℕ) : ℚ) + 1) ^ m j *
          (((m j).factorial : ℚ)⁻¹ * ((g ((j : ℕ) + 1) : ℚ) / (((j : ℕ) : ℚ) + 1)) ^ m j) =
        (((m j).factorial : ℚ) * ((m j).factorial : ℚ)⁻¹) * ((((j : ℕ) : ℚ) + 1) ^ m j *
          ((g ((j : ℕ) + 1) : ℚ) / (((j : ℕ) : ℚ) + 1)) ^ m j) by ring,
      mul_inv_cancel₀ hf0, one_mul, ← mul_pow, mul_div_cancel₀ _ hj0]
  have hzmod := congrArg (Int.castRingHom (ZMod p)) hint
  simp only [map_mul, eq_intCast, Int.cast_natCast,
    (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_factorial hp.pos le_rfl), zero_mul] at hzmod
  exact (mul_eq_zero.mp hzmod).resolve_left hF_nzd

/-- For any arithmetic function $g : \mathbb{N} \to \mathbb{Z}$ with $g(1) = 1$ and any prime $p$,
$A_p^g(X) \equiv X (X^{p-1} - g(p)) \pmod p$. -/
theorem map_scaledDArcaisPoly_prime {g : ℕ → ℤ} (hg1 : g 1 = 1) {p : ℕ} (hp : p.Prime) :
    (scaledDArcaisPoly g p).map (Int.castRingHom (ZMod p)) =
      X * (X ^ (p - 1) - C (g p : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩ ; have hp1_lt : 1 < p := hp.one_lt
  rw [show (X * (X ^ (p - 1) - C (g p : ZMod p)) : (ZMod p)[X]) = X ^ p - C (g p : ZMod p) * X by
    rw [mul_sub, ← pow_succ', Nat.sub_add_cancel hp1_lt.le, mul_comm X]]
  ext s; rw [coeff_map, eq_intCast, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X]
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [coeff_scaledDArcaisPoly_zero_of_pos g hp1_lt.le, Int.cast_zero,
      ite_eq_right hp.ne_zero.symm, ite_eq_right one_ne_zero, mul_zero, sub_zero]
  · rcases lt_trichotomy s p with hsp | rfl | hps
    · rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hs0) with h1 | hs2
      · subst h1; rw [ite_eq_right hp.ne_one.symm, ite_eq_left rfl, mul_one, zero_sub]
        have hq := coeff_scaledDArcaisPoly_eq_sum_partitions g p 1
        rw [dArcaisPartitions_prime_one hp, Finset.sum_singleton,
          Finset.prod_eq_single ⟨p - 1, Nat.sub_lt hp.pos zero_lt_one⟩
            (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)] at hq
        have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp1_lt.le
        simp only [ite_true, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one, hp1,
          show ((p - 1 : ℕ) : ℚ) + 1 = (p : ℚ) by exact_mod_cast hp1] at hq
        rw [Int.cast_injective (α := ℚ) (hq.trans (show (p.factorial : ℚ) * ((g p : ℚ) / (p : ℚ)) =
            (((p - 1).factorial : ℤ) * g p : ℤ) by
          push_cast; rw [← Nat.mul_factorial_pred hp.ne_zero, Nat.cast_mul]
          have hpne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero; field_simp [hpne])),
          Int.cast_mul, Int.cast_natCast, ZMod.wilsons_lemma p, neg_one_mul]
      · rw [ite_eq_right hsp.ne, ite_eq_right (by lia : 1 ≠ s), mul_zero, sub_zero]
        exact coeff_scaledDArcaisPoly_prime_zmod_eq_zero g hp hs2 hsp
    · rw [coeff_scaledDArcaisPoly_self, hg1, one_pow, Int.cast_one, ite_eq_left rfl,
        ite_eq_right hp.ne_one.symm, mul_zero, sub_zero]
    · rw [coeff_scaledDArcaisPoly_of_lt g hps, Int.cast_zero, ite_eq_right hps.ne',
        ite_eq_right (by lia : 1 ≠ s), mul_zero, sub_zero]
/-- For $g(1) = 1$ and prime $p$, $A_p^g(X) \pmod p$ splits in $\mathbb{F}_p[X]$ if and only if
$g(p) \equiv 0 \pmod p$ or $g(p) \equiv 1 \pmod p$. -/
theorem splits_map_scaledDArcaisPoly_prime_iff {g : ℕ → ℤ} (hg1 : g 1 = 1) {p : ℕ}
    [Fact p.Prime] : ((scaledDArcaisPoly g p).map (Int.castRingHom (ZMod p))).Splits ↔
      g p ≡ 0 [ZMOD p] ∨ g p ≡ 1 [ZMOD p] := by
  have hp : p.Prime := Fact.out
  rw [map_scaledDArcaisPoly_prime hg1 hp, splits_X_mul, ← ZMod.intCast_eq_intCast_iff,
    ← ZMod.intCast_eq_intCast_iff, Int.cast_zero, Int.cast_one]; constructor
  · intro hs
    obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero (by
      rw [degree_X_pow_sub_C (Nat.sub_pos_of_lt hp.one_lt)]
      exact Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hp.one_lt))
    rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at ha; rcases eq_or_ne a 0 with rfl | hne
    · rw [zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)] at ha; exact Or.inl ha.symm
    · rw [ZMod.pow_card_sub_one_eq_one hne] at ha; exact Or.inr ha.symm
  · rintro (h0 | h1); · rw [h0, C_0, sub_zero]; exact Splits.X.pow (p - 1)
    · rw [h1, C_1]
      have htot : (X ^ p - X : (ZMod p)[X]).Splits := by
        rw [splits_iff_card_roots, show (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val by
          simpa [ZMod.card p] using FiniteField.roots_X_pow_card_sub_X (ZMod p),
          ← Finset.card_def, Finset.card_univ, ZMod.card p, natDegree_X_pow_sub_X hp.one_lt]
      rwa [show (X ^ p - X : (ZMod p)[X]) = X * (X ^ (p - 1) - 1) by
        rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le], splits_X_mul] at htot
private lemma map_scaledDArcaisPoly_add_prime {g : ℕ → ℤ} (hg1 : g 1 = 1) {p : ℕ} (hp : p.Prime)
    (m : ℕ) : (scaledDArcaisPoly g (p + m)).map (Int.castRingHom (ZMod p)) =
      (scaledDArcaisPoly g m).map (Int.castRingHom (ZMod p)) *
        (X * (X ^ (p - 1) - C (g p : ZMod p))) := by
  induction m using Nat.strong_induction_on with | ind m ih => ?_
  rcases m with _ | m
  · rw [add_zero, scaledDArcaisPoly_zero, Polynomial.map_one, one_mul,
      map_scaledDArcaisPoly_prime hg1 hp]
  · rw [← Nat.add_assoc, scaledDArcaisPoly_succ_range g (p + m),
      scaledDArcaisPoly_succ_range g m, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_sum, mul_assoc, Finset.sum_mul]
    congr 1; rw [← Finset.sum_subset (Finset.range_mono (by lia : m + 1 ≤ p + m + 1))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
        Nat.add_sub_assoc (by lia : j ≤ m) p, ih (m - j) (by lia), ← mul_assoc]
      congr 1; simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
      rw [show ((p + m).descFactorial j : ZMod p) = (m.descFactorial j : ZMod p) by
        simp only [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
        refine Finset.prod_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
        rw [Nat.add_sub_assoc (by lia : i ≤ m), Nat.cast_add, CharP.cast_eq_zero (ZMod p) p,
          zero_add]]
    · intro j _ hjnot; rw [Finset.mem_range, not_lt] at hjnot
      rw [Polynomial.map_mul, Polynomial.map_C]
      have hdvd : p ∣ (p + m).descFactorial j := by
        rw [Nat.descFactorial_eq_prod_range]
        have hp_mem := Finset.dvd_prod_of_mem (fun i ↦ p + m - i) (Finset.mem_range.mpr hjnot)
        rwa [Nat.add_sub_cancel] at hp_mem
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast,
        (ZMod.natCast_eq_zero_iff _ p).mpr hdvd, zero_mul, C_0]
/-- For $g : \mathbb{N} \to \mathbb{Z}$ with $g(1) = 1$, prime $p$, and $\ell, r \in \mathbb{N}$,
$A_{\ell p + r}^g(X) \equiv A_r^g(X) \cdot A_p^g(X)^\ell \pmod p$. -/
theorem map_scaledDArcaisPoly_mul_add {g : ℕ → ℤ} (hg1 : g 1 = 1) {p : ℕ} (hp : p.Prime)
    (ℓ r : ℕ) : (scaledDArcaisPoly g (ℓ * p + r)).map (Int.castRingHom (ZMod p)) =
      (scaledDArcaisPoly g r).map (Int.castRingHom (ZMod p)) *
        ((scaledDArcaisPoly g p).map (Int.castRingHom (ZMod p))) ^ ℓ := by
  rw [map_scaledDArcaisPoly_prime hg1 hp]; induction ℓ with | zero => simp | succ ℓ ih => ?_
  rw [show (ℓ + 1) * p + r = p + (ℓ * p + r) by ring, map_scaledDArcaisPoly_add_prime hg1 hp, ih,
    mul_assoc, ← pow_succ]
/-- If $g(1) = 1$, $p$ is prime, and $P_p^g(X)$ takes rational integer values at all rational
integers, then $A_p^g(X) \equiv X (X^{p-1} - 1) \pmod p$. -/
theorem map_scaledDArcaisPoly_prime_of_intValued {g : ℕ → ℤ} (hg1 : g 1 = 1) {p : ℕ}
    (hp : p.Prime) (hint : ∀ k : ℤ, ∃ z : ℤ, (dArcaisPoly g p).eval (k : ℚ) = z) :
    (scaledDArcaisPoly g p).map (Int.castRingHom (ZMod p)) = X * (X ^ (p - 1) - 1) := by
  rw [map_scaledDArcaisPoly_prime hg1 hp]; obtain ⟨z, hz⟩ := hint 1
  have hmap := congrArg (eval ((1 : ℤ) : ℚ)) (map_scaledDArcaisPoly_rat g p)
  rw [eval_map, eval₂_at_intCast, eq_intCast, eval_mul, eval_C, hz] at hmap
  have heval_int : (scaledDArcaisPoly g p).eval 1 = (p.factorial : ℤ) * z :=
    Int.cast_injective (α := ℚ) (by simpa using hmap)
  have heval_zmod :
      ((scaledDArcaisPoly g p).map (Int.castRingHom (ZMod p))).eval (1 : ZMod p) = 0 := by
    rw [← Nat.cast_one, eval_map, eval₂_at_natCast, Nat.cast_one, heval_int, map_mul, eq_intCast,
      Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_factorial hp.pos le_rfl),
      zero_mul]
  rw [map_scaledDArcaisPoly_prime hg1 hp, eval_mul, eval_X, eval_sub, eval_pow, eval_X, eval_C,
    one_pow, one_mul, sub_eq_zero] at heval_zmod
  rw [← heval_zmod, C_1]
/-- If $g(1) = 1$, $p$ is prime, and $P_p^g(X)$ is integer-valued on $\mathbb{Z}$, then
$A_p^g(X) \equiv \prod_{c \in \mathbb{F}_p} (X - c) \pmod p$. -/
theorem map_scaledDArcaisPoly_prime_of_intValued_eq_prod {g : ℕ → ℤ} (hg1 : g 1 = 1) {p : ℕ}
    [Fact p.Prime] (hint : ∀ k : ℤ, ∃ z : ℤ, (dArcaisPoly g p).eval (k : ℚ) = z) :
    (scaledDArcaisPoly g p).map (Int.castRingHom (ZMod p)) = ∏ c : ZMod p, (X - C c) := by
  have hp : p.Prime := Fact.out
  rw [map_scaledDArcaisPoly_prime_of_intValued hg1 hp hint,
    show (X * (X ^ (p - 1) - 1) : (ZMod p)[X]) = X ^ p - X by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le]]
  have htot : (X ^ p - X : (ZMod p)[X]).Splits := by
    rw [splits_iff_card_roots, show (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val by
      simpa [ZMod.card p] using FiniteField.roots_X_pow_card_sub_X (ZMod p),
      ← Finset.card_def, Finset.card_univ, ZMod.card p, natDegree_X_pow_sub_X hp.one_lt]
  have heq := htot.eq_prod_roots_of_monic ((monic_X_pow p).sub_of_left (by simp [hp.one_lt]))
  rw [show (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val by
    simpa [ZMod.card p] using FiniteField.roots_X_pow_card_sub_X (ZMod p)] at heq
  exact heq
/-- Falling-factorial congruence modulo $p$: if $g(1) = 1$, $p$ is prime, and $P_p^g(X)$ is
integer-valued on $\mathbb{Z}$, then $A_p^g(X) \equiv X \prod_{i=1}^{p-1} (X - i) \pmod p$. -/
theorem map_scaledDArcaisPoly_prime_of_intValued_eq_X_mul_prod {g : ℕ → ℤ} (hg1 : g 1 = 1) {p : ℕ}
    [Fact p.Prime] (hint : ∀ k : ℤ, ∃ z : ℤ, (dArcaisPoly g p).eval (k : ℚ) = z) :
    (scaledDArcaisPoly g p).map (Int.castRingHom (ZMod p)) =
      X * ∏ i ∈ Finset.Ico 1 p, (X - C (i : ZMod p)) := by
  rw [map_scaledDArcaisPoly_prime_of_intValued_eq_prod hg1 hint,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), C_0, sub_zero]
  congr 1
  symm
  refine Finset.prod_bij (fun (i : ℕ) _ ↦ (i : ZMod p)) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
    (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_Ico] at hi
    rw [Finset.mem_erase, and_iff_left (Finset.mem_univ _)]
    intro h0
    have hdvd : p ∣ i := (ZMod.natCast_eq_zero_iff i p).mp h0
    exact Nat.not_dvd_of_pos_of_lt (by lia) hi.2 hdvd
  · rw [Finset.mem_Ico] at hi₁ hi₂
    have hmod := (ZMod.natCast_eq_natCast_iff' i₁ i₂ p).mp h
    rwa [Nat.mod_eq_of_lt hi₁.2, Nat.mod_eq_of_lt hi₂.2] at hmod
  · rw [Finset.mem_erase] at hc
    refine ⟨c.val, Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt c⟩, ZMod.natCast_zmod_val c⟩
    exact Nat.pos_of_ne_zero fun h0 ↦ hc.1 (by rw [← ZMod.natCast_zmod_val c, h0, Nat.cast_zero])
private lemma splits_map_scaledDArcaisPoly_of_le_two (p : ℕ) {g : ℕ → ℤ} (hg1 : g 1 = 1)
    {r : ℕ} (hr : r ≤ 2) : ((scaledDArcaisPoly g r).map (Int.castRingHom (ZMod p))).Splits := by
  interval_cases r; · simp
  · rw [scaledDArcaisPoly_one_of_eq_one hg1, Polynomial.map_X]; exact Splits.X
  · rw [scaledDArcaisPoly_two_of_eq_one hg1, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_C]; exact Splits.X.mul (Splits.X_add_C _)
/-- For any $g : \mathbb{N} \to \mathbb{Z}$ with $g(1) = 1$ and all $n \in \mathbb{N}$,
$A_n^g(X) \pmod 2$ splits into linear factors over $\mathbb{F}_2$. -/
theorem splits_map_scaledDArcaisPoly_two {g : ℕ → ℤ} (hg1 : g 1 = 1) (n : ℕ) :
    ((scaledDArcaisPoly g n).map (Int.castRingHom (ZMod 2))).Splits := by
  rw [show n = (n / 2) * 2 + n % 2 by rw [mul_comm, Nat.div_add_mod],
    map_scaledDArcaisPoly_mul_add hg1 Nat.prime_two]
  refine (splits_map_scaledDArcaisPoly_of_le_two 2 hg1 (by lia)).mul
    (((splits_map_scaledDArcaisPoly_prime_iff hg1 (p := 2)).mpr ?_).pow _)
  rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero, Int.cast_one]
  rcases (g 2 : ZMod 2) with ⟨_ | _ | k, hk⟩; · exact Or.inl rfl
  · exact Or.inr rfl
  · lia
/-- For any $g : \mathbb{N} \to \mathbb{Z}$ with $g(1) = 1$ and $g(3) \equiv 0, 1 \pmod 3$,
$A_n^g(X) \pmod 3$ splits into linear factors over $\mathbb{F}_3$ for every $n \in \mathbb{N}$. -/
theorem splits_map_scaledDArcaisPoly_three {g : ℕ → ℤ} (hg1 : g 1 = 1)
    (hg3 : g 3 ≡ 0 [ZMOD 3] ∨ g 3 ≡ 1 [ZMOD 3]) (n : ℕ) :
    ((scaledDArcaisPoly g n).map (Int.castRingHom (ZMod 3))).Splits := by
  rw [show n = (n / 3) * 3 + n % 3 by rw [mul_comm, Nat.div_add_mod],
    map_scaledDArcaisPoly_mul_add hg1 Nat.prime_three]
  exact (splits_map_scaledDArcaisPoly_of_le_two 3 hg1 (by lia)).mul
    (((splits_map_scaledDArcaisPoly_prime_iff hg1 (p := 3)).mpr hg3).pow _)
/-- For the identity function $g(n) = n$, $P_2^{\mathrm{id}}(1) = 3/2$. -/
theorem eval_dArcaisPoly_id_two_one : (dArcaisPoly Nat.cast 2).eval 1 = 3 / 2 := by
  rw [dArcaisPoly_def, smul_eq_C_mul, scaledDArcaisPoly_two]; norm_num
/-- The value $P_2^{\mathrm{id}}(1) = 3/2$ is not a rational integer. -/
theorem not_exists_int_eval_dArcaisPoly_id_two_one :
    ¬ ∃ z : ℤ, (dArcaisPoly Nat.cast 2).eval 1 = (z : ℚ) := by
  rw [eval_dArcaisPoly_id_two_one]; rintro ⟨z, hz⟩
  have h2 : 2 * z = 3 := by exact_mod_cast (show (2 * z : ℚ) = 3 by linarith)
  lia
/-- Explicit formula $A_0^\sigma(X) = 1$. -/
theorem scaledDArcaisPoly_sigmaOneZ_zero : scaledDArcaisPoly sigmaOneZ 0 = 1 := by simp
/-- Explicit formula $A_1^\sigma(X) = X$. -/
theorem scaledDArcaisPoly_sigmaOneZ_one : scaledDArcaisPoly sigmaOneZ 1 = X := by simp
/-- Explicit factorization $A_2^\sigma(X) = X (X + 3)$. -/
theorem scaledDArcaisPoly_sigmaOneZ_two : scaledDArcaisPoly sigmaOneZ 2 = X * (X + C 3) := by
  rw [scaledDArcaisPoly_two_of_eq_one sigmaOneZ_one, sigmaOneZ_two]
/-- Explicit factorization $A_3^\sigma(X) = X (X + 8) (X + 1)$. -/
theorem scaledDArcaisPoly_sigmaOneZ_three :
    scaledDArcaisPoly sigmaOneZ 3 = X * (X + C 8) * (X + 1) := by
  rw [scaledDArcaisPoly_three, sigmaOneZ_one, sigmaOneZ_two, sigmaOneZ_three]
  norm_num [C_ofNat]; ring
/-- Explicit factorization $A_4^\sigma(X) = X (X + 14) (X + 3) (X + 1)$. -/
theorem scaledDArcaisPoly_sigmaOneZ_four :
    scaledDArcaisPoly sigmaOneZ 4 = X * (X + C 14) * (X + C 3) * (X + 1) := by
  rw [scaledDArcaisPoly_succ_range _ 3]; simp only [Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  rw [scaledDArcaisPoly_sigmaOneZ_three, scaledDArcaisPoly_sigmaOneZ_two,
    scaledDArcaisPoly_sigmaOneZ_one, scaledDArcaisPoly_sigmaOneZ_zero, sigmaOneZ_one, sigmaOneZ_two,
    sigmaOneZ_three, sigmaOneZ_four]; norm_num [Nat.descFactorial, C_ofNat]; ring
/-- Explicit factorization $A_5^\sigma(X) = X (X + 6) (X + 3) (X^2 + 21 X + 8)$. -/
theorem scaledDArcaisPoly_sigmaOneZ_five :
    scaledDArcaisPoly sigmaOneZ 5 = X * (X + C 6) * (X + C 3) * (X ^ 2 + C 21 * X + C 8) := by
  rw [scaledDArcaisPoly_succ_range _ 4]; simp only [Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  rw [scaledDArcaisPoly_sigmaOneZ_four, scaledDArcaisPoly_sigmaOneZ_three,
    scaledDArcaisPoly_sigmaOneZ_two, scaledDArcaisPoly_sigmaOneZ_one,
    scaledDArcaisPoly_sigmaOneZ_zero, sigmaOneZ_one, sigmaOneZ_two, sigmaOneZ_three, sigmaOneZ_four,
    sigmaOneZ_five]; norm_num [Nat.descFactorial, C_ofNat]; ring
/-- Explicit factorization $A_6^\sigma(X) = X (X + 10) (X + 1) (X^3 + 34 X^2 + 181 X + 144)$. -/
theorem scaledDArcaisPoly_sigmaOneZ_six : scaledDArcaisPoly sigmaOneZ 6 =
    X * (X + C 10) * (X + 1) * (X ^ 3 + C 34 * X ^ 2 + C 181 * X + C 144) := by
  rw [scaledDArcaisPoly_succ_range _ 5]; simp only [Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  rw [scaledDArcaisPoly_sigmaOneZ_five, scaledDArcaisPoly_sigmaOneZ_four,
    scaledDArcaisPoly_sigmaOneZ_three, scaledDArcaisPoly_sigmaOneZ_two,
    scaledDArcaisPoly_sigmaOneZ_one, scaledDArcaisPoly_sigmaOneZ_zero, sigmaOneZ_one, sigmaOneZ_two,
    sigmaOneZ_three, sigmaOneZ_four, sigmaOneZ_five, sigmaOneZ_six]
  norm_num [Nat.descFactorial, C_ofNat]; ring
/-- Irreducibility of $h_5(X) = X^2 + 1$ in $\mathbb{F}_7[X]$. -/
theorem irreducible_zmod_seven_h5 : Irreducible (X ^ 2 + 1 : (ZMod 7)[X]) := by
  have hno : ∀ x : ZMod 7, x ^ 2 + 1 ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
  · have hd : (X ^ 2 + 1 : (ZMod 7)[X]).natDegree = 2 := by compute_degree!
    rw [hd, Finset.mem_Icc]; lia
  · rw [IsRoot.def, eval_add, eval_pow, eval_X, eval_one]; exact hno x
/-- Irreducibility of $h_6(X) = X^3 - X^2 - X + 4$ in $\mathbb{F}_7[X]$. -/
theorem irreducible_zmod_seven_h6 : Irreducible (X ^ 3 - X ^ 2 - X + 4 : (ZMod 7)[X]) := by
  have hno : ∀ x : ZMod 7, x ^ 3 - x ^ 2 - x + 4 ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
  · have hd : (X ^ 3 - X ^ 2 - X + 4 : (ZMod 7)[X]).natDegree = 3 := by compute_degree!
    rw [hd, Finset.mem_Icc]; lia
  · rw [IsRoot.def, eval_add, eval_sub, eval_sub, eval_pow, eval_pow, eval_X, eval_ofNat]
    exact hno x
/-- Irreducibility of $X^2 + 21 X + 8$ over $\mathbb{Z}[X]$. -/
theorem irreducible_int_quadratic_a5 : Irreducible (X ^ 2 + C 21 * X + C 8 : ℤ[X]) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 7)) _ (by monicity!) ?_
  rw [show (X ^ 2 + C 21 * X + C 8 : ℤ[X]).map (Int.castRingHom (ZMod 7)) = X ^ 2 + 1 by
    simp only [C_ofNat, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat]
    simp only [← C_ofNat (R := ZMod 7), show (21 : ZMod 7) = 0 from rfl,
      show (8 : ZMod 7) = 1 from rfl, C_0, zero_mul, add_zero, C_1]]
  exact irreducible_zmod_seven_h5
/-- Irreducibility of $X^3 + 34 X^2 + 181 X + 144$ over $\mathbb{Z}[X]$. -/
theorem irreducible_int_cubic_a6 :
    Irreducible (X ^ 3 + C 34 * X ^ 2 + C 181 * X + C 144 : ℤ[X]) := by
  have h34 : (34 : ZMod 7) = -1 := by decide
  have h181 : (181 : ZMod 7) = -1 := by decide
  have h144 : (144 : ZMod 7) = 4 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 7)) _ (by monicity!) ?_
  rw [show (X ^ 3 + C 34 * X ^ 2 + C 181 * X + C 144 : ℤ[X]).map (Int.castRingHom (ZMod 7)) =
      (X ^ 3 - X ^ 2 - X + 4 : (ZMod 7)[X]) by
    simp only [C_ofNat, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat]
    simp only [← C_ofNat (R := ZMod 7), h34, h181, h144, map_neg, C_1]
    simp only [C_ofNat]; ring]
  exact irreducible_zmod_seven_h6
/-- Irreducibility of the linear factor $X$ over $\mathbb{Z}[X]$. -/
theorem irreducible_int_X : Irreducible (X : ℤ[X]) := Polynomial.irreducible_X
/-- Irreducibility of any monic linear polynomial $X + c$ over $\mathbb{Z}[X]$. -/
theorem irreducible_int_X_add_C (c : ℤ) : Irreducible (X + C c : ℤ[X]) := by
  simpa using Polynomial.irreducible_X_sub_C (-c)
private lemma exists_int_eval_dArcais_natCast (n k : ℕ) :
    ∃ y : ℤ, (Polynomial.dArcais ℚ n).eval (k : ℚ) = (y : ℚ) := by
  refine ⟨(Combinatorics.weightedPartitionCount (fun _ ↦ k) n : ℤ), ?_⟩
  rw [Polynomial.eval_natCast_dArcais ℚ k n, Int.cast_natCast]
private lemma exists_int_eval_dArcais_neg_one (n : ℕ) :
    ∃ y : ℤ, (Polynomial.dArcais ℚ n).eval (-1 : ℚ) = (y : ℚ) := by
  induction n using Nat.strong_induction_on with | ind n ih => ?_
  rcases n with _ | n
  · exact ⟨1, by simp [Polynomial.dArcais_zero]⟩
  · have hadd := Polynomial.eval_add_dArcais (n + 1) (1 : ℚ) (-1 : ℚ)
    rw [add_neg_cancel, Polynomial.eval_zero_dArcais, ite_eq_right (Nat.succ_ne_zero n)] at hadd
    have hsplit := Finset.add_sum_erase (Finset.antidiagonal (n + 1))
      (fun ij : ℕ × ℕ ↦ (Polynomial.dArcais ℚ ij.1).eval 1 *
        (Polynomial.dArcais ℚ ij.2).eval (-1 : ℚ))
      ((Finset.mem_antidiagonal (a := (0, n + 1))).mpr (zero_add (n + 1)))
    rw [Polynomial.dArcais_zero, eval_one, one_mul] at hsplit
    dsimp only at hsplit
    have hrest : ∀ ij ∈ (Finset.antidiagonal (n + 1)).erase (0, n + 1),
        ∃ z : ℤ, (Polynomial.dArcais ℚ ij.1).eval 1 *
          (Polynomial.dArcais ℚ ij.2).eval (-1 : ℚ) = (z : ℚ) := by
      intro ij hij
      rw [Finset.mem_erase, Finset.mem_antidiagonal] at hij
      have hij2 : ij.2 < n + 1 := by
        rcases ij with ⟨a, b⟩
        have ha : a ≠ 0 := fun ha0 ↦ hij.1 (Prod.ext ha0 (by lia))
        lia
      obtain ⟨z2, hz2⟩ := ih ij.2 hij2
      refine ⟨(Fintype.card ij.1.Partition : ℤ) * z2, ?_⟩
      rw [Polynomial.eval_one_dArcais ℚ ij.1, hz2, Int.cast_mul, Int.cast_natCast]
    choose f hf using hrest
    refine ⟨-∑ ij ∈ ((Finset.antidiagonal (n + 1)).erase (0, n + 1)).attach, f ij.1 ij.2, ?_⟩
    have hsum : ∑ ij ∈ (Finset.antidiagonal (n + 1)).erase (0, n + 1),
        (Polynomial.dArcais ℚ ij.1).eval 1 * (Polynomial.dArcais ℚ ij.2).eval (-1 : ℚ) =
        ((∑ ij ∈ ((Finset.antidiagonal (n + 1)).erase (0, n +
          1)).attach, f ij.1 ij.2 : ℤ) : ℚ) := by
      rw [Int.cast_sum, ← Finset.sum_attach]
      exact Finset.sum_congr rfl fun ij _ ↦ hf ij.1 ij.2
    rw [← hsplit, hsum] at hadd
    rw [Int.cast_neg]
    linarith
private lemma exists_int_eval_dArcais_neg_natCast (n m : ℕ) :
    ∃ y : ℤ, (Polynomial.dArcais ℚ n).eval (-(m : ℚ)) = (y : ℚ) := by
  induction m generalizing n with
  | zero =>
    simpa using exists_int_eval_dArcais_natCast n 0
  | succ m ih =>
    have hadd := Polynomial.eval_add_dArcais n (-(m : ℚ)) (-1 : ℚ)
    have heq : -(m : ℚ) + (-1 : ℚ) = -((m + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [heq] at hadd
    have hterm : ∀ ij ∈ Finset.antidiagonal n,
        ∃ z : ℤ, (Polynomial.dArcais ℚ ij.1).eval (-(m : ℚ)) *
          (Polynomial.dArcais ℚ ij.2).eval (-1 : ℚ) = (z : ℚ) := by
      intro ij _
      obtain ⟨z1, hz1⟩ := ih ij.1
      obtain ⟨z2, hz2⟩ := exists_int_eval_dArcais_neg_one ij.2
      exact ⟨z1 * z2, by rw [hz1, hz2, Int.cast_mul]⟩
    choose f hf using hterm
    refine ⟨∑ ij ∈ (Finset.antidiagonal n).attach, f ij.1 ij.2, ?_⟩
    rw [hadd, Int.cast_sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun ij _ ↦ hf ij.1 ij.2
/-- For every $n \in \mathbb{N}$ and every rational integer $x \in \mathbb{Z}$, $P_n^\sigma(x)$ is
a rational integer. -/
theorem intValued_dArcaisPoly_sigmaOneZ (n : ℕ) (x : ℤ) :
    ∃ y : ℤ, (dArcaisPoly sigmaOneZ n).eval (x : ℚ) = (y : ℚ) := by
  rw [dArcaisPoly_sigmaOneZ_eq_dArcais]
  obtain ⟨k, rfl | rfl⟩ := x.eq_nat_or_neg
  · rw [Int.cast_natCast]
    exact exists_int_eval_dArcais_natCast n k
  · rw [Int.cast_neg, Int.cast_natCast]
    exact exists_int_eval_dArcais_neg_natCast n k
/-- The reduced generalized D'Arcais polynomial $H_n^g(X) := P_n^g(X) / X \in \mathbb{Q}[X]$. -/
noncomputable def reducedDArcaisPoly (g : ℕ → ℤ) (n : ℕ) : ℚ[X] := dArcaisPoly g n /ₘ X
/-- Definitional unfolding of `reducedDArcaisPoly`. -/
theorem reducedDArcaisPoly_def (g : ℕ → ℤ) (n : ℕ) :
    reducedDArcaisPoly g n = dArcaisPoly g n /ₘ X := by rfl
@[simp, grind =] theorem reducedDArcaisPoly_zero (g : ℕ → ℤ) : reducedDArcaisPoly g 0 = 0 := by
  rw [reducedDArcaisPoly_def, dArcaisPoly_zero, divByMonic_eq_zero_iff monic_X]; simp
/-- For $n \ge 1$, $X \cdot H_n^g(X) = P_n^g(X)$. -/
theorem mul_X_reducedDArcaisPoly_of_pos {g : ℕ → ℤ} {n : ℕ} (hn : 1 ≤ n) :
    X * reducedDArcaisPoly g n = dArcaisPoly g n := by
  have hdvd : (X : ℚ[X]) ∣ dArcaisPoly g n := by
    obtain ⟨Q, hQ⟩ := X_dvd_scaledDArcaisPoly_of_pos (g := g) hn
    rw [dArcaisPoly_def, smul_eq_C_mul, hQ, Polynomial.map_mul, Polynomial.map_X]
    exact ⟨C ((n.factorial : ℚ)⁻¹) * Q.map (algebraMap ℤ ℚ), by ring⟩
  have hdiv := modByMonic_add_div (dArcaisPoly g n) (X : ℚ[X])
  rwa [(modByMonic_eq_zero_iff_dvd monic_X).mpr hdvd, zero_add, ← reducedDArcaisPoly_def] at hdiv
/-- For $n \ge 1$, $X \cdot H_n^\sigma(X)$ agrees with canonical `Polynomial.dArcais ℚ n`. -/
theorem mul_X_reducedDArcaisPoly_sigmaOneZ_of_pos {n : ℕ} (hn : 1 ≤ n) :
    X * reducedDArcaisPoly sigmaOneZ n = Polynomial.dArcais ℚ n := by
  rw [mul_X_reducedDArcaisPoly_of_pos hn, dArcaisPoly_sigmaOneZ_eq_dArcais]
/-- Every coefficient of $H_n^\sigma(X)$ is non-negative. -/
theorem coeff_reducedDArcaisPoly_sigmaOneZ_nonneg (n k : ℕ) :
    0 ≤ (reducedDArcaisPoly sigmaOneZ n).coeff k := by
  rcases n with _ | n; · simp
  · have hmul := congrArg (fun P : ℚ[X] ↦ P.coeff (k + 1))
      (mul_X_reducedDArcaisPoly_of_pos (g := sigmaOneZ) (Nat.succ_pos n))
    rw [mul_comm X, coeff_mul_X, dArcaisPoly_def, smul_eq_C_mul, coeff_C_mul, coeff_map,
      eq_intCast, coeff_scaledDArcaisPoly_eq_sum_partitions] at hmul
    rw [hmul]; refine mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ mul_nonneg (by positivity)
        (pow_nonneg (div_nonneg ?_ (by positivity)) _)))
    exact_mod_cast sigmaOneZ_nonneg _
/-- For $n \ge 1$ and every real $x \ge 0$, $H_n^\sigma(x) > 0$. -/
theorem aeval_reducedDArcaisPoly_sigmaOneZ_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    0 < aeval x (reducedDArcaisPoly sigmaOneZ n) := by
  rw [aeval_eq_sum_range, Finset.sum_range_succ']
  refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ ↦ ?_) ?_
  · rw [Rat.smul_def]
    exact mul_nonneg (Rat.cast_nonneg.mpr (coeff_reducedDArcaisPoly_sigmaOneZ_nonneg n (k + 1)))
      (pow_nonneg hx _)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hmul := congrArg (fun P : ℚ[X] ↦ P.coeff 1)
      (mul_X_reducedDArcaisPoly_of_pos (g := sigmaOneZ) (Nat.succ_pos m))
    rw [mul_comm X, coeff_mul_X, dArcaisPoly_def, smul_eq_C_mul, coeff_C_mul, coeff_map,
      eq_intCast] at hmul
    rw [pow_zero, Rat.smul_one_eq_cast, Rat.cast_pos, hmul]
    refine mul_pos (by positivity) (Int.cast_pos.mpr ?_)
    rw [scaledDArcaisPoly_succ_range, mul_comm X, coeff_mul_X, finsetSum_coeff,
      Finset.sum_eq_single m (fun j hj _ ↦ by
        rw [Finset.mem_range] at hj
        rw [coeff_C_mul, coeff_scaledDArcaisPoly_zero_of_pos _ (by lia), mul_zero]) (by simp),
      Nat.sub_self, scaledDArcaisPoly_zero, mul_one, coeff_C_zero, Nat.descFactorial_self]
    exact mul_pos (Int.natCast_pos.mpr (Nat.factorial_pos m)) (sigmaOneZ_pos (Nat.succ_pos m))
/-- A polynomial $f \in \mathbb{C}[X]$ is Hurwitz if every complex root has negative real part,
identified with `Polynomial.IsComplexHurwitzStable`. -/
abbrev IsHurwitzPoly : ℂ[X] → Prop := Polynomial.IsComplexHurwitzStable
/-- Characterization of `IsHurwitzPoly` via complex roots having negative real part. -/
theorem isHurwitzPoly_iff (f : ℂ[X]) :
    IsHurwitzPoly f ↔ ∀ z : ℂ, f.eval z = 0 → z.re < 0 := by
  rw [IsHurwitzPoly, Polynomial.isComplexHurwitzStable_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun hf ↦ ?_, h⟩⟩
  have h0 := h 0 (by simp [hf])
  simp at h0
private lemma reducedDArcaisPoly_sigmaOneZ_one :
    reducedDArcaisPoly sigmaOneZ 1 = 1 := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  rw [mul_X_reducedDArcaisPoly_of_pos le_rfl, dArcaisPoly_one, sigmaOneZ_one,
    Int.cast_one, C_1, one_mul, mul_one]
private lemma reducedDArcaisPoly_sigmaOneZ_two :
    reducedDArcaisPoly sigmaOneZ 2 = C ((2 : ℚ)⁻¹) * (X + C 3) := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  rw [mul_X_reducedDArcaisPoly_of_pos (by decide), dArcaisPoly_def, smul_eq_C_mul,
    scaledDArcaisPoly_sigmaOneZ_two, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, map_ofNat]
  norm_num [Nat.factorial]; ring
private lemma reducedDArcaisPoly_sigmaOneZ_three :
    reducedDArcaisPoly sigmaOneZ 3 = C ((6 : ℚ)⁻¹) * ((X + C 8) * (X + 1)) := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  rw [mul_X_reducedDArcaisPoly_of_pos (by decide), dArcaisPoly_def, smul_eq_C_mul,
    scaledDArcaisPoly_sigmaOneZ_three, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, map_ofNat]
  norm_num [Nat.factorial]; ring
private lemma reducedDArcaisPoly_sigmaOneZ_four :
    reducedDArcaisPoly sigmaOneZ 4 = C ((24 : ℚ)⁻¹) * ((X + C 14) * (X + C 3) * (X + 1)) := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  rw [mul_X_reducedDArcaisPoly_of_pos (by decide), dArcaisPoly_def, smul_eq_C_mul,
    scaledDArcaisPoly_sigmaOneZ_four]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
    map_ofNat]
  norm_num [Nat.factorial]; ring
/-- The reduced D'Arcais polynomial $H_1^\sigma(X) = 1$ is Hurwitz. -/
theorem isHurwitzPoly_reducedDArcaisPoly_sigmaOneZ_one :
    IsHurwitzPoly ((reducedDArcaisPoly sigmaOneZ 1).map (algebraMap ℚ ℂ)) := by
  rw [IsHurwitzPoly, reducedDArcaisPoly_sigmaOneZ_one, Polynomial.map_one]
  exact Polynomial.isComplexHurwitzStable_one
/-- The reduced D'Arcais polynomial $H_2^\sigma(X) = \frac{1}{2}(X + 3)$ is Hurwitz. -/
theorem isHurwitzPoly_reducedDArcaisPoly_sigmaOneZ_two :
    IsHurwitzPoly ((reducedDArcaisPoly sigmaOneZ 2).map (algebraMap ℚ ℂ)) := by
  rw [IsHurwitzPoly, reducedDArcaisPoly_sigmaOneZ_two]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  refine (Polynomial.isComplexHurwitzStable_C_mul_iff (by norm_num) _).mpr ?_
  rw [Polynomial.isComplexHurwitzStable_X_add_C_iff]
  simp
/-- The reduced D'Arcais polynomial $H_3^\sigma(X) = \frac{1}{6}(X + 8)(X + 1)$ is Hurwitz. -/
theorem isHurwitzPoly_reducedDArcaisPoly_sigmaOneZ_three :
    IsHurwitzPoly ((reducedDArcaisPoly sigmaOneZ 3).map (algebraMap ℚ ℂ)) := by
  rw [IsHurwitzPoly, reducedDArcaisPoly_sigmaOneZ_three]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, ← C_1]
  refine (Polynomial.isComplexHurwitzStable_C_mul_iff (by norm_num) _).mpr
    (Polynomial.isComplexHurwitzStable_mul_iff.mpr ⟨?_, ?_⟩)
  · rw [Polynomial.isComplexHurwitzStable_X_add_C_iff]; simp
  · rw [Polynomial.isComplexHurwitzStable_X_add_C_iff]; simp
/-- The reduced D'Arcais polynomial $H_4^\sigma(X) = \frac{1}{24}(X + 14)(X + 3)(X + 1)$ is
Hurwitz. -/
theorem isHurwitzPoly_reducedDArcaisPoly_sigmaOneZ_four :
    IsHurwitzPoly ((reducedDArcaisPoly sigmaOneZ 4).map (algebraMap ℚ ℂ)) := by
  rw [IsHurwitzPoly, reducedDArcaisPoly_sigmaOneZ_four]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, ← C_1]
  refine (Polynomial.isComplexHurwitzStable_C_mul_iff (by norm_num) _).mpr
    (Polynomial.isComplexHurwitzStable_mul_iff.mpr ⟨Polynomial.isComplexHurwitzStable_mul_iff.mpr
      ⟨?_, ?_⟩, ?_⟩)
  · rw [Polynomial.isComplexHurwitzStable_X_add_C_iff]; simp
  · rw [Polynomial.isComplexHurwitzStable_X_add_C_iff]; simp
  · rw [Polynomial.isComplexHurwitzStable_X_add_C_iff]; simp

end Papers.arxiv_2511_16276
