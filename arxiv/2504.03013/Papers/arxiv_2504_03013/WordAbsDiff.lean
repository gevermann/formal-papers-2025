module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013, https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03013.WordDefs
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevAlgebraic
public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Generating Functions and Chebyshev Formulas for $|w_{i+1} - w_i| = s$ ($s + 1 \le k \le 2s$)

This module formalizes Section 5.1 of `main.tex`
(`arXiv:2504.03013`) on the distribution $b_n^{(k,s)}(q)$ of occurrences of $a(a \pm s)$ in
$k$-ary words in the regime $s + 1 \le k \le 2s$: generating function equations for $B_i(x)$ and
$B(x)$ (`\eqref{Bxeqn}`), the two-term recurrence `\eqref{bnrec}`, and Theorem 5.1 (`\label{th2}`
at line 504) via homogenized Chebyshev polynomials `chebyshevUHom` as well as literal real and
complex `Polynomial.Chebyshev.U` formulas. (The large-$k$ regime $k \ge 2s + 1$ of Section 5.2 is
formalized in `Papers.arxiv_2504_03013.WordAbsLarge`.)

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

open scoped PowerSeries

/-! ## Section 5.1: The case $s + 1 \le k \le 2s$ -/

private theorem endGenFun_eq_X_mul_of_rec {R : Type*} [CommRing R] {k s : ℕ}
    (i : Fin k) (q : R)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      wordAbsEndPoly R k s (n + 1) i q = wordAbsPoly R k s n q) :
    wordAbsEndGenFun R k s i q = PowerSeries.X * wordAbsGenFun R k s q := by
  ext m
  cases m with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_wordAbsEndGenFun, PowerSeries.coeff_succ_X_mul, coeff_wordAbsGenFun]
    cases n with
    | zero => simp
    | succ r => exact hrec (r + 1) (Nat.succ_pos r)

private theorem endGenFun_eq_X_mul_add_of_rec {R : Type*} [CommRing R] {k s : ℕ}
    (i j : Fin k) (q : R)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      wordAbsEndPoly R k s (n + 1) i q =
        wordAbsPoly R k s n q + (q - 1) * wordAbsEndPoly R k s n j q) :
    wordAbsEndGenFun R k s i q =
      PowerSeries.X * wordAbsGenFun R k s q +
        PowerSeries.C (q - 1) * PowerSeries.X * wordAbsEndGenFun R k s j q := by
  ext m
  cases m with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_wordAbsEndGenFun, map_add, PowerSeries.coeff_succ_X_mul, coeff_wordAbsGenFun,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_wordAbsEndGenFun]
    cases n with
    | zero => simp
    | succ r => exact hrec (r + 1) (Nat.succ_pos r)

/-- Generating function equation for $B_i(x)$ when $s + 1 \le k \le 2s$ and $i + s < k$. -/
theorem wordAbsEndGenFun_le_two_mul_lo {R : Type*} [CommRing R] {k s : ℕ}
    (hs : 1 ≤ s) (hk2 : k ≤ 2 * s) {i : Fin k} (hi : i.1 + s < k) (q : R) :
    wordAbsEndGenFun R k s i q =
      PowerSeries.X * wordAbsGenFun R k s q +
        PowerSeries.C (q - 1) * PowerSeries.X *
          wordAbsEndGenFun R k s ⟨i.1 + s, hi⟩ q :=
  endGenFun_eq_X_mul_add_of_rec i ⟨i.1 + s, hi⟩ q
    fun _ hn ↦ wordAbsEndPoly_succ_le_two_mul_lo hs hk2 hn hi q

/-- Generating function equation for $B_i(x)$ when $s + 1 \le k \le 2s$ and
$k \le i + s$, $i < s$. -/
theorem wordAbsEndGenFun_le_two_mul_mid {R : Type*} [CommRing R] {k s : ℕ}
    (hs : 1 ≤ s) {i : Fin k} (hi1 : k ≤ i.1 + s) (hi2 : i.1 < s) (q : R) :
    wordAbsEndGenFun R k s i q = PowerSeries.X * wordAbsGenFun R k s q :=
  endGenFun_eq_X_mul_of_rec i q
    fun _ hn ↦ wordAbsEndPoly_succ_le_two_mul_mid hs hn hi1 hi2 q

/-- Generating function equation for $B_i(x)$ when $s + 1 \le k \le 2s$ and $s \le i$. -/
theorem wordAbsEndGenFun_le_two_mul_hi {R : Type*} [CommRing R] {k s : ℕ}
    (hs : 1 ≤ s) (hk2 : k ≤ 2 * s) {i : Fin k} (hi : s ≤ i.1) (q : R) :
    wordAbsEndGenFun R k s i q =
      PowerSeries.X * wordAbsGenFun R k s q +
        PowerSeries.C (q - 1) * PowerSeries.X *
          wordAbsEndGenFun R k s ⟨i.1 - s, by omega⟩ q :=
  endGenFun_eq_X_mul_add_of_rec i ⟨i.1 - s, by omega⟩ q
    fun _ hn ↦ wordAbsEndPoly_succ_le_two_mul_hi hs hk2 hn hi q

private theorem one_sub_mul_wordAbsEndGenFun_eq_of_lo {R : Type*} [CommRing R] {k s : ℕ}
    (hs : 1 ≤ s) (hk2 : k ≤ 2 * s) {i : Fin k} (hi : i.1 + s < k) (q : R) :
    (1 - PowerSeries.C (q - 1) * PowerSeries.X) * wordAbsEndGenFun R k s i q =
      PowerSeries.X * wordAbsGenFun R k s q := by
  let t : R⟦X⟧ := PowerSeries.C (q - 1) * PowerSeries.X
  let j : Fin k := ⟨i.1 + s, hi⟩
  have h1 : wordAbsEndGenFun R k s i q =
      PowerSeries.X * wordAbsGenFun R k s q + t * wordAbsEndGenFun R k s j q :=
    wordAbsEndGenFun_le_two_mul_lo hs hk2 hi q
  have h2 : wordAbsEndGenFun R k s j q =
      PowerSeries.X * wordAbsGenFun R k s q + t * wordAbsEndGenFun R k s i q := by
    have hj := wordAbsEndGenFun_le_two_mul_hi hs hk2 (i := j) (by simp [j]) q
    have hidx : (⟨j.1 - s, by omega⟩ : Fin k) = i := by ext; simp [j]
    rwa [hidx] at hj
  have hquad : (1 + t) * ((1 - t) * wordAbsEndGenFun R k s i q) =
      (1 + t) * (PowerSeries.X * wordAbsGenFun R k s q) := by
    linear_combination h1 + t * h2
  have hc : PowerSeries.constantCoeff (1 + t) = ((1 : Rˣ) : R) := by simp [t]
  have hmul := congrArg (PowerSeries.invOfUnit (1 + t) 1 * ·) hquad
  simpa [← mul_assoc, PowerSeries.invOfUnit_mul _ 1 hc, t] using hmul

/-- Solved generating function relation for the paired outer indices when $s + 1 \le k \le 2s$:
for `i.1 + s < k` or `s ≤ i.1`, `(1 - C (q - 1) * X) * B_i(x) = X * B(x)`. -/
theorem one_sub_mul_wordAbsEndGenFun_eq {R : Type*} [CommRing R] {k s : ℕ}
    (hs : 1 ≤ s) (hk2 : k ≤ 2 * s) {i : Fin k}
    (hi : i.1 + s < k ∨ s ≤ i.1) (q : R) :
    (1 - PowerSeries.C (q - 1) * PowerSeries.X) * wordAbsEndGenFun R k s i q =
      PowerSeries.X * wordAbsGenFun R k s q := by
  rcases hi with hlo | hhi
  · exact one_sub_mul_wordAbsEndGenFun_eq_of_lo hs hk2 hlo q
  · let t : R⟦X⟧ := PowerSeries.C (q - 1) * PowerSeries.X
    let j : Fin k := ⟨i.1 - s, by omega⟩
    have hj_lo : j.1 + s < k := by dsimp [j]; omega
    have h1 := wordAbsEndGenFun_le_two_mul_hi hs hk2 hhi q
    have h2 := one_sub_mul_wordAbsEndGenFun_eq_of_lo hs hk2 hj_lo q
    calc
      (1 - t) * wordAbsEndGenFun R k s i q
          = (1 - t) * (PowerSeries.X * wordAbsGenFun R k s q +
              t * wordAbsEndGenFun R k s j q) := by rw [h1]
      _ = (1 - t) * (PowerSeries.X * wordAbsGenFun R k s q) +
            t * ((1 - t) * wordAbsEndGenFun R k s j q) := by ring
      _ = (1 - t) * (PowerSeries.X * wordAbsGenFun R k s q) +
            t * (PowerSeries.X * wordAbsGenFun R k s q) := by rw [h2]
      _ = PowerSeries.X * wordAbsGenFun R k s q := by ring

/-- Field inverse form of the outer end-letter generating function (`main.tex` line 520):
for $s + 1 \le k \le 2s$ and $i \notin [k - s + 1, s]$,
$B_i(x) = x B(x) (1 - (q - 1) x)^{-1}$. -/
theorem wordAbsEndGenFun_le_two_mul_eq_mul_inv {K : Type*} [Field K] {k s : ℕ}
    (hs : 1 ≤ s) (hk2 : k ≤ 2 * s) {i : Fin k} (hi : i.1 + s < k ∨ s ≤ i.1) (q : K) :
    wordAbsEndGenFun K k s i q =
      PowerSeries.X * wordAbsGenFun K k s q *
        (1 - PowerSeries.C (q - 1) * PowerSeries.X)⁻¹ := by
  have hc : PowerSeries.constantCoeff
      (1 - PowerSeries.C (q - 1) * (PowerSeries.X : K⟦X⟧)) ≠ 0 := by
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hc, mul_comm]
  exact one_sub_mul_wordAbsEndGenFun_eq hs hk2 hi q

/-- Equation `\eqref{Bxeqn}` for $s + 1 \le k \le 2s$ in `R⟦X⟧`. -/
theorem wordAbsGenFun_le_two_mul_mul_eq {R : Type*} [CommRing R] {k s : ℕ}
    (hs : 1 ≤ s) (hk1 : s + 1 ≤ k) (hk2 : k ≤ 2 * s) (q : R) :
    (1 + PowerSeries.C (1 - q - k : R) * PowerSeries.X -
        PowerSeries.C ((2 * s - k : R) * (1 - q)) * PowerSeries.X ^ 2) *
      wordAbsGenFun R k s q = 1 + PowerSeries.C (1 - q : R) * PowerSeries.X := by
  let B : R⟦X⟧ := wordAbsGenFun R k s q
  let u : R⟦X⟧ := 1 - PowerSeries.C (q - 1) * PowerSeries.X
  have hu_eq : u = 1 + PowerSeries.C (1 - q) * PowerSeries.X := by
    simp only [u, map_sub, map_one]; ring
  have hsum : u * B = u + ∑ i : Fin k, u * wordAbsEndGenFun R k s i q := by
    conv_lhs => rw [show B = wordAbsGenFun R k s q from rfl, wordAbsGenFun_eq_one_add_sum]
    rw [mul_add, mul_one, Finset.mul_sum]
  have hterm : ∀ i : Fin k, u * wordAbsEndGenFun R k s i q =
      if k ≤ i.1 + s ∧ i.1 < s then u * (PowerSeries.X * B) else PowerSeries.X * B := by
    intro i
    split_ifs with hmid
    · rw [wordAbsEndGenFun_le_two_mul_mid hs hmid.1 hmid.2 q]
    · have hi : i.1 + s < k ∨ s ≤ i.1 := by omega
      exact one_sub_mul_wordAbsEndGenFun_eq hs hk2 hi q
  simp_rw [hterm] at hsum
  have hcard_mid :
      (Finset.univ.filter fun i : Fin k ↦ k ≤ i.1 + s ∧ i.1 < s).card = 2 * s - k := by
    have hsub : s - (k - s) = 2 * s - k := by omega
    rw [← hsub, ← Nat.card_Ico (k - s) s]
    refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_Ico.mpr ⟨by omega, hi.2⟩
    · intro a _ b _ hab; exact Fin.ext hab
    · intro m hm
      rw [Finset.mem_Ico] at hm
      exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
  have hcard_not :
      (Finset.univ.filter fun i : Fin k ↦ ¬(k ≤ i.1 + s ∧ i.1 < s)).card = 2 * (k - s) := by
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (fun i : Fin k ↦ k ≤ i.1 + s ∧ i.1 < s)
    rw [hcard_mid, Finset.card_fin] at hc
    omega
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
    (fun i : Fin k ↦ k ≤ i.1 + s ∧ i.1 < s)] at hsum
  have hs1 :
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ k ≤ i.1 + s ∧ i.1 < s),
        if k ≤ i.1 + s ∧ i.1 < s then u * (PowerSeries.X * B) else PowerSeries.X * B) =
      ((2 * s - k : ℕ) : R⟦X⟧) * (u * (PowerSeries.X * B)) := by
    rw [Finset.sum_congr rfl fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ite_eq_left_iff.mpr fun h ↦ absurd hi h,
      Finset.sum_const, hcard_mid, nsmul_eq_mul]
  have hs2 :
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬(k ≤ i.1 + s ∧ i.1 < s)),
        if k ≤ i.1 + s ∧ i.1 < s then u * (PowerSeries.X * B) else PowerSeries.X * B) =
      ((2 * (k - s) : ℕ) : R⟦X⟧) * (PowerSeries.X * B) := by
    rw [Finset.sum_congr rfl fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hi,
      Finset.sum_const, hcard_not, nsmul_eq_mul]
  rw [hs1, hs2] at hsum
  have hcast1 : ((2 * s - k : ℕ) : R⟦X⟧) = PowerSeries.C (2 * (s : R) - (k : R)) := by
    rw [← map_natCast PowerSeries.C, Nat.cast_sub hk2, Nat.cast_mul, Nat.cast_ofNat]
  have hcast2 : ((2 * (k - s) : ℕ) : R⟦X⟧) = PowerSeries.C (2 * ((k : R) - (s : R))) := by
    rw [← map_natCast PowerSeries.C, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (by omega : s ≤ k)]
  rw [hcast1, hcast2, hu_eq] at hsum
  have halg : (1 + PowerSeries.C (1 - q - k : R) * PowerSeries.X -
        PowerSeries.C ((2 * s - k : R) * (1 - q)) * PowerSeries.X ^ 2) * B =
      (1 + PowerSeries.C (1 - q) * PowerSeries.X) * B -
        PowerSeries.C (2 * (s : R) - (k : R)) * ((1 + PowerSeries.C (1 - q) * PowerSeries.X) *
          (PowerSeries.X * B)) -
        PowerSeries.C (2 * ((k : R) - (s : R))) * (PowerSeries.X * B) := by
    simp only [map_sub, map_mul, map_one, map_ofNat, map_natCast]
    ring
  rw [halg]
  linear_combination hsum

/-- Field inverse form of `\eqref{Bxeqn}` for $s + 1 \le k \le 2s$. -/
theorem wordAbsGenFun_le_two_mul_eq_mul_inv {K : Type*} [Field K] {k s : ℕ}
    (hs : 1 ≤ s) (hk1 : s + 1 ≤ k) (hk2 : k ≤ 2 * s) (q : K) :
    wordAbsGenFun K k s q =
      (1 + PowerSeries.C (1 - q : K) * PowerSeries.X) *
        (1 + PowerSeries.C (1 - q - k : K) * PowerSeries.X -
          PowerSeries.C ((2 * s - k : K) * (1 - q)) * PowerSeries.X ^ 2)⁻¹ := by
  have hc : PowerSeries.constantCoeff
      (1 + PowerSeries.C (1 - q - k : K) * PowerSeries.X -
        PowerSeries.C ((2 * s - k : K) * (1 - q)) * PowerSeries.X ^ 2) ≠ 0 := by
    simp [pow_two]
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hc, mul_comm]
  exact wordAbsGenFun_le_two_mul_mul_eq hs hk1 hk2 q

/-- Two-term recurrence `\eqref{bnrec}` for $b_n^{(k,s)}(q)$ when $s + 1 \le k \le 2s$. -/
theorem wordAbsPoly_le_two_mul_recurrence {R : Type*} [CommRing R] {k s : ℕ}
    (hs : 1 ≤ s) (hk1 : s + 1 ≤ k) (hk2 : k ≤ 2 * s) (n : ℕ) (q : R) :
    wordAbsPoly R k s (n + 2) q =
      (k - 1 + q : R) * wordAbsPoly R k s (n + 1) q +
        (1 - q) * (2 * s - k : R) * wordAbsPoly R k s n q := by
  have h := congrArg (PowerSeries.coeff (n + 2)) (wordAbsGenFun_le_two_mul_mul_eq hs hk1 hk2 q)
  have hsplit : (1 + PowerSeries.C (1 - q - k : R) * PowerSeries.X -
        PowerSeries.C ((2 * s - k : R) * (1 - q)) * PowerSeries.X ^ 2) * wordAbsGenFun R k s q =
      wordAbsGenFun R k s q +
        PowerSeries.C (1 - q - k : R) * (PowerSeries.X * wordAbsGenFun R k s q) -
        PowerSeries.C ((2 * s - k : R) * (1 - q)) *
          (PowerSeries.X ^ 2 * wordAbsGenFun R k s q) := by
    ring
  rw [hsplit, map_sub, map_add, coeff_wordAbsGenFun, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, coeff_wordAbsGenFun, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul, coeff_wordAbsGenFun] at h
  have hrhs : PowerSeries.coeff (n + 2) (1 + PowerSeries.C (1 - q : R) * PowerSeries.X) = 0 := by
    rw [map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), zero_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right_iff.mpr (by omega), mul_zero]
  rw [hrhs] at h
  linear_combination h

/-- Homogenized second-kind Chebyshev sequence $R_n(w, a)$ satisfying $R_{-1} = 0$, $R_0 = 1$,
$R_1 = w$, and $R_{n+2} = w R_{n+1} - a R_n$ for $n \ge -1$. -/
def chebyshevUHom (R : Type*) [CommRing R] (n : ℤ) (w a : R) : R :=
  if n < 0 then 0 else LinearRecurrence.lucasU w a (n.toNat + 1)

theorem chebyshevUHom_def (R : Type*) [CommRing R] (n : ℤ) (w a : R) :
    chebyshevUHom R n w a = if n < 0 then 0 else LinearRecurrence.lucasU w a (n.toNat + 1) :=
  (rfl)

@[simp]
theorem chebyshevUHom_of_neg {R : Type*} [CommRing R] {n : ℤ} (hn : n < 0) (w a : R) :
    chebyshevUHom R n w a = 0 := by
  rw [chebyshevUHom_def, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]

@[simp]
theorem chebyshevUHom_zero (R : Type*) [CommRing R] (w a : R) :
    chebyshevUHom R 0 w a = 1 := by
  simp [chebyshevUHom_def]

@[simp]
theorem chebyshevUHom_one (R : Type*) [CommRing R] (w a : R) :
    chebyshevUHom R 1 w a = w := by
  simp [chebyshevUHom_def]

theorem chebyshevUHom_natCast (R : Type*) [CommRing R] (n : ℕ) (w a : R) :
    chebyshevUHom R n w a = LinearRecurrence.lucasU w a (n + 1) := by
  rw [chebyshevUHom_def, ite_eq_right_iff.mpr (by omega), Int.toNat_natCast]

theorem chebyshevUHom_add_two (R : Type*) [CommRing R] {n : ℤ} (hn : -1 ≤ n) (w a : R) :
    chebyshevUHom R (n + 2) w a =
      w * chebyshevUHom R (n + 1) w a - a * chebyshevUHom R n w a := by
  rcases eq_or_lt_of_le hn with rfl | hpos
  · simp
  · lift n to ℕ using by omega
    rw [show ((n : ℤ) + 2) = ((n + 2 : ℕ) : ℤ) by omega,
      show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega]
    simp only [chebyshevUHom_natCast]
    exact LinearRecurrence.lucasU_add_two w a (n + 1)

theorem chebyshevUHom_zero_right (R : Type*) [CommRing R] (n : ℕ) (w : R) :
    chebyshevUHom R n w 0 = w ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hrec := chebyshevUHom_add_two R (show (-1 : ℤ) ≤ k by omega) w 0
    rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by omega,
      show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega] at hrec
    rw [hrec, ih1, zero_mul, sub_zero, ← pow_succ']

theorem pow_mul_eval_U_eq_chebyshevUHom {R : Type*} [CommRing R] (n : ℕ) (u t : R) :
    u ^ n * (Polynomial.Chebyshev.U R n).eval t = chebyshevUHom R n (2 * u * t) (u ^ 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more k ih0 ih1 =>
    have hU : Polynomial.Chebyshev.U R (k + 2 : ℕ) =
        2 * Polynomial.X * Polynomial.Chebyshev.U R (k + 1 : ℕ) -
          Polynomial.Chebyshev.U R (k : ℕ) := by
      have h := Polynomial.Chebyshev.U_add_two R (k : ℤ)
      norm_cast at h ⊢
    have hrec := chebyshevUHom_add_two R (show (-1 : ℤ) ≤ k by omega) (2 * u * t) (u ^ 2)
    rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by omega,
      show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega] at hrec
    rw [hU, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, hrec, ← ih0, ← ih1]
    ring

theorem powerSeries_chebyshevUHom_mul (R : Type*) [CommRing R] (w a : R) :
    (1 - PowerSeries.C w * PowerSeries.X + PowerSeries.C a * PowerSeries.X ^ 2) *
      PowerSeries.mk (fun n : ℕ ↦ chebyshevUHom R n w a) = 1 := by
  set F : R⟦X⟧ := PowerSeries.mk fun n : ℕ ↦ chebyshevUHom R n w a
  have hdist : (1 - PowerSeries.C w * PowerSeries.X + PowerSeries.C a * PowerSeries.X ^ 2) * F =
      F - PowerSeries.C w * (PowerSeries.X * F) + PowerSeries.C a * (PowerSeries.X ^ 2 * F) := by
    ring
  ext n
  rw [hdist, map_add, map_sub]
  rcases n with _ | _ | m
  · simp [F]
  · simp [F, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]
  · rw [show m + 1 + 1 = m + 2 by omega, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (by omega)]
    have hrec := chebyshevUHom_add_two R (show (-1 : ℤ) ≤ m by omega) w a
    rw [show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by omega,
      show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega] at hrec
    rw [hrec]
    ring

/-- **Theorem 5.1** (`\label{th2}`, unrestricted homogenized form): for all `s + 1 ≤ k ≤ 2 * s`,
`1 ≤ n`, and any `q : R` in any commutative ring `R`,
$b_n = k R_{n-1}(w, a) - a R_{n-2}(w, a)$ with $w = k + q - 1$ and $a = (2s - k)(q - 1)$. -/
theorem wordAbsPoly_le_two_mul_eq {R : Type*} [CommRing R] {k s n : ℕ}
    (hs : 1 ≤ s) (hk1 : s + 1 ≤ k) (hk2 : k ≤ 2 * s) (hn : 1 ≤ n) (q : R) :
    wordAbsPoly R k s n q =
      (k : R) * chebyshevUHom R (n - 1 : ℕ) (k + q - 1) ((2 * s - k : R) * (q - 1)) -
        ((2 * s - k : R) * (q - 1)) *
          chebyshevUHom R ((n : ℤ) - 2) (k + q - 1) ((2 * s - k : R) * (q - 1)) := by
  let w : R := k + q - 1
  let a : R := (2 * s - k : R) * (q - 1)
  let F : R⟦X⟧ := PowerSeries.mk fun m : ℕ ↦ chebyshevUHom R m w a
  have hden : (1 - PowerSeries.C w * PowerSeries.X + PowerSeries.C a * PowerSeries.X ^ 2) =
      1 + PowerSeries.C (1 - q - k : R) * PowerSeries.X -
        PowerSeries.C ((2 * s - k : R) * (1 - q)) * PowerSeries.X ^ 2 := by
    have hC1 : -PowerSeries.C w = PowerSeries.C (1 - q - k : R) := by
      rw [← map_neg]; congr 1; dsimp [w]; ring
    have hC2 : PowerSeries.C a = -PowerSeries.C ((2 * s - k : R) * (1 - q)) := by
      rw [← map_neg]; congr 1; dsimp [a]; ring
    rw [sub_eq_add_neg, ← neg_mul, hC1, hC2, neg_mul, ← sub_eq_add_neg]
  have hB : wordAbsGenFun R k s q = (1 + PowerSeries.C (1 - q : R) * PowerSeries.X) * F := by
    have hgf := wordAbsGenFun_le_two_mul_mul_eq hs hk1 hk2 q
    rw [← hden] at hgf
    have hmul := congrArg (F * ·) hgf
    rw [← mul_assoc, mul_comm F, powerSeries_chebyshevUHom_mul, one_mul, mul_comm F] at hmul
    exact hmul
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) hB
  rw [coeff_wordAbsGenFun, one_add_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hcoeff
  have hrec := chebyshevUHom_add_two R (show (-1 : ℤ) ≤ (m : ℤ) - 1 by omega) w a
  rw [show ((m : ℤ) - 1) + 2 = ((m + 1 : ℕ) : ℤ) by omega,
    show ((m : ℤ) - 1) + 1 = (m : ℤ) by omega] at hrec
  rw [hcoeff, hrec, show m + 1 - 1 = m by omega,
    show ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 by omega]
  change w * chebyshevUHom R m w a - a * chebyshevUHom R ((m : ℤ) - 1) w a +
      (1 - q) * chebyshevUHom R m w a =
    (k : R) * chebyshevUHom R m w a - a * chebyshevUHom R ((m : ℤ) - 1) w a
  have hwk : w + (1 - q) = k := by dsimp [w]; ring
  rw [← hwk]
  ring

/-- Boundary formula at $k = 2s$: $b_n^{(2s,s)}(q) = 2s(2s + q - 1)^{n - 1}$ for $n \ge 1$. -/
theorem wordAbsPoly_two_mul (R : Type*) [CommRing R] (s n : ℕ) (hn : 1 ≤ n) (q : R) :
    wordAbsPoly R (2 * s) s n q = (2 * s : R) * (2 * s + q - 1 : R) ^ (n - 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [wordAbsPoly_def]
    simp
  · have h := wordAbsPoly_le_two_mul_eq (R := R) hs (by omega) le_rfl hn q
    have ha : (2 * (s : R) - ((2 * s : ℕ) : R)) * (q - 1) = 0 := by push_cast; ring
    simpa [ha, chebyshevUHom_zero_right] using h

private theorem wordAbsPoly_le_two_mul_eq_of_sq {K : Type*} [Field K] {k s n : ℕ}
    (hs : 1 ≤ s) (hk1 : s + 1 ≤ k) (hk2 : k ≤ 2 * s) (hn : 1 ≤ n) (q u : K)
    (hu0 : 2 * u ≠ 0) (husq : u ^ 2 = (2 * s - k : K) * (q - 1)) :
    wordAbsPoly K k s n q =
      (k : K) * u ^ (n - 1) *
          (Polynomial.Chebyshev.U K (n - 1 : ℤ)).eval ((k + q - 1) / (2 * u)) -
        u ^ n *
          (Polynomial.Chebyshev.U K ((n : ℤ) - 2)).eval ((k + q - 1) / (2 * u)) := by
  let t : K := (k + q - 1) / (2 * u)
  have h2ut : 2 * u * t = k + q - 1 := mul_div_cancel₀ _ hu0
  have hT1 : u ^ (n - 1) * (Polynomial.Chebyshev.U K (n - 1 : ℤ)).eval t =
      chebyshevUHom K (n - 1 : ℕ) (k + q - 1) ((2 * s - k : K) * (q - 1)) := by
    rw [show (n - 1 : ℤ) = ((n - 1 : ℕ) : ℤ) by omega,
      pow_mul_eval_U_eq_chebyshevUHom, h2ut, husq]
  have hT2 : u ^ n * (Polynomial.Chebyshev.U K ((n : ℤ) - 2)).eval t =
      ((2 * s - k : K) * (q - 1)) *
        chebyshevUHom K ((n : ℤ) - 2) (k + q - 1) ((2 * s - k : K) * (q - 1)) := by
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have hn1 : n = 1 := by omega
      subst hn1
      simp
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
      subst hm
      rw [show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega, show m + 2 = 2 + m by omega,
        pow_add, mul_assoc, husq, pow_mul_eval_U_eq_chebyshevUHom, h2ut, husq]
  dsimp only [t] at hT1 hT2
  rw [wordAbsPoly_le_two_mul_eq hs hk1 hk2 hn q, ← hT1, ← hT2]
  ring

/-- **Theorem 5.1** (`\label{th2}`, real `Polynomial.Chebyshev.U` form) for
$s + 1 \le k < 2s$, $q > 1$, and $n \ge 1$. -/
theorem wordAbsPoly_le_two_mul_eq_real {k s n : ℕ}
    (hs : 1 ≤ s) (hk1 : s + 1 ≤ k) (hk2 : k < 2 * s) (hn : 1 ≤ n) {q : ℝ} (hq : 1 < q) :
    wordAbsPoly ℝ k s n q =
      (k : ℝ) * (((2 * s - k : ℝ) * (q - 1)) ^ (((n - 1 : ℕ) : ℝ) / 2)) *
        (Polynomial.Chebyshev.U ℝ (n - 1 : ℤ)).eval
          ((k + q - 1) / (2 * Real.sqrt ((2 * s - k : ℝ) * (q - 1)))) -
      (((2 * s - k : ℝ) * (q - 1)) ^ ((n : ℝ) / 2)) *
        (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 2)).eval
          ((k + q - 1) / (2 * Real.sqrt ((2 * s - k : ℝ) * (q - 1)))) := by
  let a : ℝ := (2 * s - k : ℝ) * (q - 1)
  have hsk : (0 : ℝ) < 2 * s - k := by
    have : (k : ℝ) < 2 * (s : ℝ) := by exact_mod_cast hk2
    linarith
  have ha_pos : 0 < a := mul_pos hsk (sub_pos.mpr hq)
  have hu_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hrpow : ∀ m : ℕ, a ^ ((m : ℝ) / 2) = (Real.sqrt a) ^ m := fun m ↦ by
    rw [Real.sqrt_eq_rpow a, ← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le]
    ring_nf
  simpa only [a, hrpow (n - 1), hrpow n] using
    wordAbsPoly_le_two_mul_eq_of_sq hs hk1 hk2.le hn q (Real.sqrt a)
      (mul_ne_zero two_ne_zero hu_pos.ne') (Real.sq_sqrt ha_pos.le)

/-- **Theorem 5.1** (`\label{th2}`, complex `Polynomial.Chebyshev.U` form) for
$s + 1 \le k < 2s$, $q \ne 1$, and $n \ge 1$. -/
theorem wordAbsPoly_le_two_mul_eq_complex {k s n : ℕ}
    (hs : 1 ≤ s) (hk1 : s + 1 ≤ k) (hk2 : k < 2 * s) (hn : 1 ≤ n) {q : ℂ} (hq : q ≠ 1) :
    wordAbsPoly ℂ k s n q =
      (k : ℂ) * (((2 * s - k : ℂ) * (q - 1)) ^ (((n - 1 : ℕ) : ℂ) / 2)) *
        (Polynomial.Chebyshev.U ℂ (n - 1 : ℤ)).eval
          ((k + q - 1) / (2 * Complex.sqrt ((2 * s - k : ℂ) * (q - 1)))) -
      (((2 * s - k : ℂ) * (q - 1)) ^ ((n : ℂ) / 2)) *
        (Polynomial.Chebyshev.U ℂ ((n : ℤ) - 2)).eval
          ((k + q - 1) / (2 * Complex.sqrt ((2 * s - k : ℂ) * (q - 1)))) := by
  let a : ℂ := (2 * s - k : ℂ) * (q - 1)
  have hsk : (2 * s - k : ℂ) ≠ 0 := by
    have hnat : ((2 * s - k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [Nat.cast_sub hk2.le] using hnat
  have ha_ne : a ≠ 0 := mul_ne_zero hsk (sub_ne_zero.mpr hq)
  have hu_sq : (Complex.sqrt a) ^ 2 = a := by
    rw [Complex.sqrt]
    exact Complex.cpow_ofNat_inv_pow a 2
  have hu_ne : Complex.sqrt a ≠ 0 := fun h0 ↦ ha_ne (by rw [← hu_sq, h0]; norm_num)
  have hcpow : ∀ m : ℕ, a ^ ((m : ℂ) / 2) = (Complex.sqrt a) ^ m := fun m ↦ by
    rw [Complex.sqrt, show ((m : ℂ) / 2) = (m : ℂ) * (2 : ℂ)⁻¹ by ring, Complex.cpow_nat_mul]
  simpa only [a, hcpow (n - 1), hcpow n] using
    wordAbsPoly_le_two_mul_eq_of_sq hs hk1 hk2.le hn q (Complex.sqrt a)
      (mul_ne_zero two_ne_zero hu_ne) hu_sq

end Papers.arxiv_2504_03013
