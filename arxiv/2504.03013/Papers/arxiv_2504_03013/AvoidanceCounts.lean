module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013 (v1), https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2504_03013.AvoidanceBijection
public import Papers.arxiv_2504_03013.WordAscGF
public import Papers.arxiv_2504_03013.WordDefs

/-!
# Specific Avoidance Cases and Corollary 3.1

This module formalizes the first part of Section 3 of `main.tex`
(`arXiv:2504.03013v1`):
- the $s = 1$ square array `seqA277666Array` (OEIS A277666) with its boundary values, generating
  function, and recurrence;
- OEIS sequences `seqA007070` and `seqA200676` with their generating functions and shift identity;
- Corollary 3.1 enumerating $a_n^{(k,2)}(0)$ for $k \in \{3, 4, 5\}$;
- the cardinality corollary combining Proposition 3.2 with Corollary 3.1.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

open scoped PowerSeries

/-! ## Private power-series helpers -/

private theorem eq_of_mul_eq_one {R : Type*} [CommRing R] {P F G : R⟦X⟧}
    (hF : P * F = 1) (hG : P * G = 1) : F = G := by
  calc
    F = 1 * F := (one_mul F).symm
    _ = (G * P) * F := by rw [mul_comm G P, hG]
    _ = G * (P * F) := mul_assoc G P F
    _ = G := by rw [hF, mul_one]

private theorem coeff_X_mul_eq' {R : Type*} [CommSemiring R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_succ_X_mul]

private theorem coeff_X_pow_mul_eq' {R : Type*} [CommSemiring R] (m n : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff n (PowerSeries.X ^ m * f) =
      if m ≤ n then PowerSeries.coeff (n - m) f else 0 := by
  induction m generalizing n with
  | zero => simp
  | succ r ih =>
    cases n with
    | zero =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
      simp
    | succ t =>
      rw [pow_succ', mul_assoc, coeff_X_mul_eq', ih t]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

private theorem coeff_C_mul_X_pow_mul' {R : Type*} [CommSemiring R] (c : R) (m n : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ m * f) =
      if m ≤ n then c * PowerSeries.coeff (n - m) f else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq']
  split_ifs <;> simp

/-! ## Section 3: Specific avoidance cases and Corollary 3.1 -/

/-- Evaluating `wordAscPoly ℕ k s n 0` counts $k$-ary words of length $n$ avoiding $a(a+s)$. -/
theorem wordAscPoly_zero_eq_card (k s n : ℕ) :
    wordAscPoly ℕ k s n 0 =
      (Finset.univ.filter (fun w : Word k n ↦ ascDiffCount s w = 0)).card := by
  rw [wordAscPoly_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  cases ascDiffCount s w <;> simp

theorem wordAscPoly_zero_cast (R : Type*) [CommSemiring R] (k s n : ℕ) :
    (wordAscPoly ℕ k s n 0 : R) = wordAscPoly R k s n 0 := by
  rw [wordAscPoly_def, wordAscPoly_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  cases ascDiffCount s w <;> simp

/-- Square array $w_{n,k}$ (OEIS A277666): number of $k$-ary words of length $n$ avoiding
$a(a+1)$. -/
def seqA277666Array (n k : ℕ) : ℕ :=
  wordAscPoly ℕ k 1 n 0

theorem seqA277666Array_def (n k : ℕ) :
    seqA277666Array n k = wordAscPoly ℕ k 1 n 0 :=
  (rfl)

theorem seqA277666Array_eq_card (n k : ℕ) :
    seqA277666Array n k =
      (Finset.univ.filter (fun w : Word k n ↦ ascDiffCount 1 w = 0)).card :=
  wordAscPoly_zero_eq_card k 1 n

@[simp]
theorem seqA277666Array_zero_left (k : ℕ) : seqA277666Array 0 k = 1 :=
  wordAscPoly_zero ℕ k 1 0

theorem seqA277666Array_zero_right (n : ℕ) :
    seqA277666Array n 0 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [seqA277666Array_def, wordAscPoly_eq_pow_of_le ℕ (by omega : 0 ≤ 1)]
    simp

/-- Generating function for the $s = 1$ square array (OEIS A277666) for $k \ge 1$. -/
theorem seqA277666Array_genFun (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (1 - ∑ i ∈ Finset.range k,
        PowerSeries.C ((-1 : R) ^ i * ((k : R) - (i : R))) * PowerSeries.X ^ (i + 1)) *
      PowerSeries.mk (fun n ↦ (seqA277666Array n k : R)) = 1 := by
  have hdecomp : k = 1 + 1 * (k - 1) := by omega
  have hmk : PowerSeries.mk (fun n ↦ (seqA277666Array n k : R)) = wordAscGenFun R k 1 0 := by
    ext n
    rw [PowerSeries.coeff_mk, coeff_wordAscGenFun, seqA277666Array_def, wordAscPoly_zero_cast]
  have h := one_sub_wordAscAltSeries_mul_wordAscGenFun (R := R) (k := k) (s := 1) (k' := 1)
    (k'' := k - 1) (by omega) (by omega) (by omega) hdecomp 0
  rw [wordAscAltSeries_eq_of_decomp (by omega) (by omega) (by omega) hdecomp 0] at h
  have hr : k - 1 + 1 = k := by omega
  rw [hr] at h
  simpa [hmk] using h

/-- Recurrence for the $s = 1$ square array (OEIS A277666) for $k \ge 1$ and $n \ge k + 2$. -/
theorem seqA277666Array_recurrence {k n : ℕ} (hk : 1 ≤ k) (hn : k + 2 ≤ n) :
    (seqA277666Array n k : ℤ) =
      ((k : ℤ) - 2) * (seqA277666Array (n - 1) k : ℤ) +
        (k : ℤ) * (seqA277666Array (n - 2) k : ℤ) +
        (-1 : ℤ) ^ (k - 1) * (seqA277666Array (n - k - 2) k : ℤ) := by
  have hdecomp : k = 1 + 1 * (k - 1) := by omega
  have h := wordAscPoly_zero_recurrence (R := ℤ) (k := k) (s := 1) (k' := 1) (k'' := k - 1)
    (n := n) (by omega) (by omega) (by omega) hdecomp (by omega)
  simp only [seqA277666Array_def, wordAscPoly_zero_cast]
  have hsub : n - (k - 1) - 3 = n - k - 2 := by omega
  rw [hsub] at h
  simpa using h

/-- OEIS A007070: $u_0 = 1$, $u_1 = 4$, $u_{n+2} = 4 u_{n+1} - 2 u_n$. -/
def seqA007070 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | n + 2 => 4 * seqA007070 (n + 1) - 2 * seqA007070 n

@[simp] theorem seqA007070_zero : seqA007070 0 = 1 := by rfl
@[simp] theorem seqA007070_one : seqA007070 1 = 4 := by rfl

theorem seqA007070_add_two (n : ℕ) :
    seqA007070 (n + 2) = 4 * seqA007070 (n + 1) - 2 * seqA007070 n := by rfl

private theorem two_mul_seqA007070_le_succ (n : ℕ) : 2 * seqA007070 n ≤ seqA007070 (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [seqA007070_add_two]
    omega

/-- Generating function of OEIS A007070:
$(1 - 4x + 2x^2) \sum_{n \ge 0} \mathrm{A007070}(n) x^n = 1$. -/
theorem seqA007070_genFun (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (4 : R) * PowerSeries.X + PowerSeries.C (2 : R) * PowerSeries.X ^ 2) *
      PowerSeries.mk (fun n ↦ (seqA007070 n : R)) = 1 := by
  ext n
  rw [add_mul, sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_mk,
    show PowerSeries.C (4 : R) * PowerSeries.X * PowerSeries.mk (fun n ↦ (seqA007070 n : R)) =
      PowerSeries.C (4 : R) * PowerSeries.X ^ 1 * PowerSeries.mk (fun n ↦ (seqA007070 n : R))
      by rw [pow_one],
    coeff_C_mul_X_pow_mul', coeff_C_mul_X_pow_mul', PowerSeries.coeff_one]
  match n with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    have hle : 2 * seqA007070 m ≤ 4 * seqA007070 (m + 1) := by
      have := two_mul_seqA007070_le_succ m
      omega
    have hcast : (seqA007070 (m + 2) : R) =
        4 * (seqA007070 (m + 1) : R) - 2 * (seqA007070 m : R) := by
      rw [seqA007070_add_two, Nat.cast_sub hle]
      push_cast
      ring
    simp only [Nat.le_add_left, show 1 ≤ m + 2 by omega, ↓reduceIte, Nat.add_sub_cancel,
      show m + 2 - 1 = m + 1 by omega, PowerSeries.coeff_mk, Nat.add_eq_zero_iff,
      OfNat.ofNat_ne_zero, and_false, hcast]
    ring

/-- OEIS A200676: $1, 0, 0, 1, 5, 22, \ldots$ with generating function
$(1 - 5x + 3x^2)/(1 - 5x + 3x^2 - x^3)$ and recurrence
$a_{n+3} = 5 a_{n+2} - 3 a_{n+1} + a_n$ for $n \ge 0$. -/
def seqA200676 : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | n + 3 => 5 * seqA200676 (n + 2) - 3 * seqA200676 (n + 1) + seqA200676 n

@[simp] theorem seqA200676_zero : seqA200676 0 = 1 := by rfl
@[simp] theorem seqA200676_one : seqA200676 1 = 0 := by rfl
@[simp] theorem seqA200676_two : seqA200676 2 = 0 := by rfl
@[simp] theorem seqA200676_three : seqA200676 3 = 1 := by rfl
@[simp] theorem seqA200676_four : seqA200676 4 = 5 := by rfl
@[simp] theorem seqA200676_five : seqA200676 5 = 22 := by rfl

theorem seqA200676_add_three (n : ℕ) :
    seqA200676 (n + 3) = 5 * seqA200676 (n + 2) - 3 * seqA200676 (n + 1) + seqA200676 n := by
  rfl

theorem seqA200676_add_six (n : ℕ) :
    seqA200676 (n + 6) = 5 * seqA200676 (n + 5) - 3 * seqA200676 (n + 4) + seqA200676 (n + 3) :=
  seqA200676_add_three (n + 3)

private theorem three_mul_seqA200676_le_succ (n : ℕ) :
    3 * seqA200676 (n + 3) ≤ seqA200676 (n + 4) := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have h1 : 3 * seqA200676 (k + 4) ≤ seqA200676 (k + 5) := by
        simpa [Nat.add_assoc] using ih (k + 1) (by omega)
      have hrec := seqA200676_add_six k
      rw [show k + 2 + 3 = k + 5 by omega, show k + 2 + 4 = k + 6 by omega]
      omega

/-- Shifted generating function of OEIS A200676:
$(1 - 5x + 3x^2 - x^3) \sum_{n \ge 0} \mathrm{A200676}(n + 3) x^n = 1$. -/
theorem seqA200676_shift_genFun (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (5 : R) * PowerSeries.X + PowerSeries.C (3 : R) * PowerSeries.X ^ 2 -
        PowerSeries.X ^ 3) *
      PowerSeries.mk (fun n ↦ (seqA200676 (n + 3) : R)) = 1 := by
  ext n
  rw [sub_mul, add_mul, sub_mul, one_mul, map_sub, map_add, map_sub, PowerSeries.coeff_mk,
    show PowerSeries.C (5 : R) * PowerSeries.X *
        PowerSeries.mk (fun n ↦ (seqA200676 (n + 3) : R)) =
      PowerSeries.C (5 : R) * PowerSeries.X ^ 1 *
        PowerSeries.mk (fun n ↦ (seqA200676 (n + 3) : R)) by rw [pow_one],
    coeff_C_mul_X_pow_mul', coeff_C_mul_X_pow_mul', coeff_X_pow_mul_eq', PowerSeries.coeff_one]
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp; ring
  | m + 3 =>
    have hle : 3 * seqA200676 (m + 4) ≤ 5 * seqA200676 (m + 5) := by
      have h := three_mul_seqA200676_le_succ (m + 1)
      rw [show m + 1 + 3 = m + 4 by omega, show m + 1 + 4 = m + 5 by omega] at h
      omega
    have hcast : (seqA200676 (m + 6) : R) =
        5 * (seqA200676 (m + 5) : R) - 3 * (seqA200676 (m + 4) : R) + (seqA200676 (m + 3) : R) := by
      rw [seqA200676_add_six, Nat.cast_add, Nat.cast_sub hle]
      push_cast
      ring
    simp only [Nat.le_add_left, show 1 ≤ m + 3 by omega, show 2 ≤ m + 3 by omega, ↓reduceIte,
      show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, Nat.add_sub_cancel,
      PowerSeries.coeff_mk, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      show m + 3 + 3 = m + 6 by omega, show m + 2 + 3 = m + 5 by omega,
      show m + 1 + 3 = m + 4 by omega, hcast]
    ring

/-- Generating function for $F_{2n+2}$: $(1 - 3x + x^2) \sum_{n \ge 0} F_{2n+2} x^n = 1$. -/
theorem fib_two_mul_add_two_genFun (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (3 : R) * PowerSeries.X + PowerSeries.X ^ 2) *
      PowerSeries.mk (fun n ↦ (Nat.fib (2 * n + 2) : R)) = 1 := by
  ext n
  rw [add_mul, sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_mk,
    show PowerSeries.C (3 : R) * PowerSeries.X *
        PowerSeries.mk (fun n ↦ (Nat.fib (2 * n + 2) : R)) =
      PowerSeries.C (3 : R) * PowerSeries.X ^ 1 *
        PowerSeries.mk (fun n ↦ (Nat.fib (2 * n + 2) : R)) by rw [pow_one],
    coeff_C_mul_X_pow_mul', coeff_X_pow_mul_eq', PowerSeries.coeff_one]
  match n with
  | 0 => simp [Nat.fib_add_two]
  | 1 => simp [Nat.fib_add_two]
  | m + 2 =>
    have hfib : Nat.fib (2 * (m + 2) + 2) + Nat.fib (2 * m + 2) =
        3 * Nat.fib (2 * (m + 1) + 2) := by
      have h1 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) :=
        Nat.fib_add_two
      have h2 : Nat.fib (2 * m + 5) = Nat.fib (2 * m + 3) + Nat.fib (2 * m + 4) :=
        Nat.fib_add_two
      have h3 : Nat.fib (2 * m + 6) = Nat.fib (2 * m + 4) + Nat.fib (2 * m + 5) :=
        Nat.fib_add_two
      rw [show 2 * (m + 2) + 2 = 2 * m + 6 by omega, show 2 * (m + 1) + 2 = 2 * m + 4 by omega]
      omega
    have hfibR : (Nat.fib (2 * (m + 2) + 2) : R) + (Nat.fib (2 * m + 2) : R) =
        3 * (Nat.fib (2 * (m + 1) + 2) : R) := by
      have := congrArg (Nat.cast (R := R)) hfib
      simpa [Nat.cast_add, Nat.cast_mul] using this
    simp only [show 1 ≤ m + 2 by omega, Nat.le_add_left, ↓reduceIte,
      show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel, PowerSeries.coeff_mk,
      Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false]
    linear_combination hfibR

theorem wordAscGenFun_three_two_zero (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (3 : R) * PowerSeries.X + PowerSeries.X ^ 2) *
      wordAscGenFun R 3 2 0 = 1 := by
  have h := one_sub_wordAscAltSeries_mul_wordAscGenFun (R := R) (k := 3) (s := 2) (k' := 1)
    (k'' := 1) (by decide) (by decide) (by decide) rfl 0
  rw [wordAscAltSeries_eq_of_decomp (k := 3) (s := 2) (k' := 1) (k'' := 1)
    (by decide) (by decide) (by decide) rfl 0] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  have heq :
      (1 - (PowerSeries.C ((0 - 1 : R) ^ 0 * ((3 : R) - (0 : R) * (2 : R))) * PowerSeries.X ^ 1 +
          PowerSeries.C ((0 - 1 : R) ^ 1 * ((3 : R) - (1 : R) * (2 : R))) * PowerSeries.X ^ 2)) =
        1 - PowerSeries.C (3 : R) * PowerSeries.X + PowerSeries.X ^ 2 := by
    simp [map_sub, map_ofNat]
    ring
  rw [← heq]
  simpa using h

theorem wordAscGenFun_four_two_zero (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (4 : R) * PowerSeries.X + PowerSeries.C (2 : R) * PowerSeries.X ^ 2) *
      wordAscGenFun R 4 2 0 = 1 := by
  have h := one_sub_wordAscAltSeries_mul_wordAscGenFun (R := R) (k := 4) (s := 2) (k' := 2)
    (k'' := 1) (by decide) (by decide) (by decide) rfl 0
  rw [wordAscAltSeries_eq_of_decomp (k := 4) (s := 2) (k' := 2) (k'' := 1)
    (by decide) (by decide) (by decide) rfl 0] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  have heq :
      (1 - (PowerSeries.C ((0 - 1 : R) ^ 0 * ((4 : R) - (0 : R) * (2 : R))) * PowerSeries.X ^ 1 +
          PowerSeries.C ((0 - 1 : R) ^ 1 * ((4 : R) - (1 : R) * (2 : R))) * PowerSeries.X ^ 2)) =
        1 - PowerSeries.C (4 : R) * PowerSeries.X + PowerSeries.C (2 : R) * PowerSeries.X ^ 2 := by
    simp [map_sub, map_ofNat]
    ring
  rw [← heq]
  simpa using h

theorem wordAscGenFun_five_two_zero (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (5 : R) * PowerSeries.X + PowerSeries.C (3 : R) * PowerSeries.X ^ 2 -
        PowerSeries.X ^ 3) *
      wordAscGenFun R 5 2 0 = 1 := by
  have h := one_sub_wordAscAltSeries_mul_wordAscGenFun (R := R) (k := 5) (s := 2) (k' := 1)
    (k'' := 2) (by decide) (by decide) (by decide) rfl 0
  rw [wordAscAltSeries_eq_of_decomp (k := 5) (s := 2) (k' := 1) (k'' := 2)
    (by decide) (by decide) (by decide) rfl 0] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  have heq :
      (1 - (PowerSeries.C ((0 - 1 : R) ^ 0 * ((5 : R) - (0 : R) * (2 : R))) * PowerSeries.X ^ 1 +
          PowerSeries.C ((0 - 1 : R) ^ 1 * ((5 : R) - (1 : R) * (2 : R))) * PowerSeries.X ^ 2 +
          PowerSeries.C ((0 - 1 : R) ^ 2 * ((5 : R) - (2 : R) * (2 : R))) * PowerSeries.X ^ 3)) =
        1 - PowerSeries.C (5 : R) * PowerSeries.X + PowerSeries.C (3 : R) * PowerSeries.X ^ 2 -
          PowerSeries.X ^ 3 := by
    simp [map_sub, map_mul, map_ofNat]
    ring
  rw [← heq]
  simpa using h

/-- Generating function shift identity for $k = 5, s = 2$ (Section 3, before Corollary 3.1):
$(1 - 5x + 3x^2) A(x)\mid_{k=5,s=2,q=0} - 1 = x^3 A(x)\mid_{k=5,s=2,q=0}$. -/
theorem wordAscGenFun_five_two_zero_shift (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (5 : R) * PowerSeries.X + PowerSeries.C (3 : R) * PowerSeries.X ^ 2) *
        wordAscGenFun R 5 2 0 - 1 =
      PowerSeries.X ^ 3 * wordAscGenFun R 5 2 0 := by
  have h := wordAscGenFun_five_two_zero R
  linear_combination h

/-- Field inverse form of the $k = 5, s = 2$ shift identity:
$(1 - 5x + 3x^2)(1 - 5x + 3x^2 - x^3)^{-1} - 1 = x^3 A(x)\mid_{k=5,s=2,q=0}$. -/
theorem wordAscGenFun_five_two_zero_shift_field (K : Type*) [Field K] :
    (1 - PowerSeries.C (5 : K) * PowerSeries.X + PowerSeries.C (3 : K) * PowerSeries.X ^ 2) *
        (1 - PowerSeries.C (5 : K) * PowerSeries.X + PowerSeries.C (3 : K) * PowerSeries.X ^ 2 -
          PowerSeries.X ^ 3)⁻¹ - 1 =
      PowerSeries.X ^ 3 * wordAscGenFun K 5 2 0 := by
  let D : K⟦X⟧ := 1 - PowerSeries.C (5 : K) * PowerSeries.X +
    PowerSeries.C (3 : K) * PowerSeries.X ^ 2 - PowerSeries.X ^ 3
  have hD0 : PowerSeries.constantCoeff D ≠ 0 := by
    simp [D, pow_succ']
  have hinv : wordAscGenFun K 5 2 0 = D⁻¹ := by
    calc
      wordAscGenFun K 5 2 0 = D⁻¹ * (D * wordAscGenFun K 5 2 0) := by
        rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hD0, one_mul]
      _ = D⁻¹ := by rw [wordAscGenFun_five_two_zero K, mul_one]
  rw [← hinv]
  exact wordAscGenFun_five_two_zero_shift K

/-- Corollary 3.1, case $k = 3, s = 2$: $a_n^{(3,2)}(0) = F_{2n+2}$. -/
theorem wordAscPoly_three_two_zero (n : ℕ) :
    wordAscPoly ℕ 3 2 n 0 = Nat.fib (2 * n + 2) := by
  have hgf := eq_of_mul_eq_one (wordAscGenFun_three_two_zero ℤ) (fib_two_mul_add_two_genFun ℤ)
  have hcoeff := congrArg (PowerSeries.coeff n) hgf
  rw [coeff_wordAscGenFun, PowerSeries.coeff_mk, ← wordAscPoly_zero_cast] at hcoeff
  exact Int.ofNat.inj hcoeff

/-- Corollary 3.1, case $k = 4, s = 2$: $a_n^{(4,2)}(0) = \mathrm{A007070}(n)$. -/
theorem wordAscPoly_four_two_zero (n : ℕ) :
    wordAscPoly ℕ 4 2 n 0 = seqA007070 n := by
  have hgf := eq_of_mul_eq_one (wordAscGenFun_four_two_zero ℤ) (seqA007070_genFun ℤ)
  have hcoeff := congrArg (PowerSeries.coeff n) hgf
  rw [coeff_wordAscGenFun, PowerSeries.coeff_mk, ← wordAscPoly_zero_cast] at hcoeff
  exact Int.ofNat.inj hcoeff

/-- Corollary 3.1, case $k = 5, s = 2$:
$a_n^{(5,2)}(0) = \mathrm{A200676}(n + 3)$. -/
theorem wordAscPoly_five_two_zero (n : ℕ) :
    wordAscPoly ℕ 5 2 n 0 = seqA200676 (n + 3) := by
  have hgf := eq_of_mul_eq_one (wordAscGenFun_five_two_zero ℤ) (seqA200676_shift_genFun ℤ)
  have hcoeff := congrArg (PowerSeries.coeff n) hgf
  rw [coeff_wordAscGenFun, PowerSeries.coeff_mk, ← wordAscPoly_zero_cast] at hcoeff
  exact Int.ofNat.inj hcoeff

/-- Full generating function of OEIS A200676 equals
$1 + x^3 A(x)\mid_{k=5,s=2,q=0}$. -/
theorem seqA200676_genFun_eq_one_add_X_pow_three_mul (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (seqA200676 n : R)) =
      1 + PowerSeries.X ^ 3 * wordAscGenFun R 5 2 0 := by
  ext n
  rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_one, coeff_X_pow_mul_eq',
    coeff_wordAscGenFun]
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | m + 3 =>
    rw [ite_eq_right (by omega), zero_add,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_left 3 m) h),
      Nat.add_sub_cancel, ← wordAscPoly_zero_cast, wordAscPoly_five_two_zero]

/-- Subtracting $1$ from the generating function of OEIS A200676 equals
$x^3 A(x)\mid_{k=5,s=2,q=0}$ (`main.tex` line 238). -/
theorem seqA200676_genFun_sub_one_eq_X_pow_three_mul (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (seqA200676 n : R)) - 1 =
      PowerSeries.X ^ 3 * wordAscGenFun R 5 2 0 := by
  rw [sub_eq_iff_eq_add, add_comm]
  exact seqA200676_genFun_eq_one_add_X_pow_three_mul R

/-- Denominator identity for OEIS A200676 (`main.tex` line 238):
$(1 - 5x + 3x^2 - x^3) \sum_{n \ge 0} \mathrm{A200676}(n) x^n = 1 - 5x + 3x^2$. -/
theorem seqA200676_genFun_mul (R : Type*) [CommRing R] :
    (1 - PowerSeries.C (5 : R) * PowerSeries.X + PowerSeries.C (3 : R) * PowerSeries.X ^ 2 -
        PowerSeries.X ^ 3) *
      PowerSeries.mk (fun n ↦ (seqA200676 n : R)) =
    1 - PowerSeries.C (5 : R) * PowerSeries.X + PowerSeries.C (3 : R) * PowerSeries.X ^ 2 := by
  rw [seqA200676_genFun_eq_one_add_X_pow_three_mul R, mul_add, mul_one, ← mul_assoc,
    mul_comm _ (PowerSeries.X ^ 3), mul_assoc, wordAscGenFun_five_two_zero R, mul_one]
  ring

/-- Field rational generating function of OEIS A200676 (`main.tex` line 238):
$\sum_{n \ge 0} \mathrm{A200676}(n) x^n = (1 - 5x + 3x^2)(1 - 5x + 3x^2 - x^3)^{-1}$. -/
theorem seqA200676_genFun_eq_mul_inv (K : Type*) [Field K] :
    PowerSeries.mk (fun n ↦ (seqA200676 n : K)) =
      (1 - PowerSeries.C (5 : K) * PowerSeries.X + PowerSeries.C (3 : K) * PowerSeries.X ^ 2) *
        (1 - PowerSeries.C (5 : K) * PowerSeries.X + PowerSeries.C (3 : K) * PowerSeries.X ^ 2 -
          PowerSeries.X ^ 3)⁻¹ := by
  let D : K⟦X⟧ := 1 - PowerSeries.C (5 : K) * PowerSeries.X +
    PowerSeries.C (3 : K) * PowerSeries.X ^ 2 - PowerSeries.X ^ 3
  have hD0 : PowerSeries.constantCoeff D ≠ 0 := by
    simp [D, pow_succ']
  calc
    PowerSeries.mk (fun n ↦ (seqA200676 n : K))
      = (D * PowerSeries.mk (fun n ↦ (seqA200676 n : K))) * D⁻¹ := by
        rw [mul_assoc, mul_comm (PowerSeries.mk _), ← mul_assoc,
          PowerSeries.mul_inv_cancel _ hD0, one_mul]
    _ = (1 - PowerSeries.C (5 : K) * PowerSeries.X +
          PowerSeries.C (3 : K) * PowerSeries.X ^ 2) * D⁻¹ := by
        rw [seqA200676_genFun_mul K]

/-- Corollary 3.1 combined summary on avoidance counts. -/
theorem cor3_avoidance_counts (n : ℕ) :
    (Finset.univ.filter (fun w : Word 3 n ↦ ascDiffCount 2 w = 0)).card = Nat.fib (2 * n + 2) ∧
    (Finset.univ.filter (fun w : Word 4 n ↦ ascDiffCount 2 w = 0)).card = seqA007070 n ∧
    (Finset.univ.filter (fun w : Word 5 n ↦ ascDiffCount 2 w = 0)).card = seqA200676 (n + 3) := by
  rw [← wordAscPoly_zero_eq_card, ← wordAscPoly_zero_eq_card, ← wordAscPoly_zero_eq_card]
  exact ⟨wordAscPoly_three_two_zero n, wordAscPoly_four_two_zero n, wordAscPoly_five_two_zero n⟩

/-- Combining Proposition 3.2 with Corollary 3.1: $(2^m - 1)$-color compositions of $n + 1$
are enumerated by $\mathrm{A007070}(n)$. -/
theorem card_twoPowSubOneColorComp_succ (n : ℕ) :
    Fintype.card (TwoPowSubOneColorComp (n + 1)) = seqA007070 n := by
  rw [Fintype.card_congr (twoPowSubOneColorCompEquivAvoids13And24 n), Fintype.card_subtype]
  have hfilt : (Finset.univ.filter (fun w : Word 4 n ↦ Avoids13And24 w)) =
      Finset.univ.filter (fun w : Word 4 n ↦ ascDiffCount 2 w = 0) := by
    ext w
    simp [avoids13And24_def]
  rw [hfilt, ← wordAscPoly_zero_eq_card, wordAscPoly_four_two_zero]

end Papers.arxiv_2504_03013
