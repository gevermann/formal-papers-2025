module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, Jongkyum Kwon,
   Kyo-Shin Hwang, "Recurrence relations for harmonic and derangement numbers",
   arXiv:2509.10404, https://arxiv.org/abs/2509.10404. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Rencontre
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.NumberTheory.Bernoulli.Hyperharmonic.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Binomial

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Definitions and Formal Generating Series for Derangement, Harmonic,
and Degenerate Harmonic Numbers

This module formalizes the core definitions, algebraic identities, and formal power-series
generating functions in Section 1 of Kim, Kim, Kwon, and Hwang (`arXiv:2509.10404`) up through
degenerate harmonic numbers, stated on canonical `Mathlib` and `PaperLib` carriers:
`numDerangements`, `harmonic`, `Harmonic.hyperharmonic`, `Real.degenerateExp`, `Ring.choose`,
`PowerSeries.hyperharmonicSeries`, and `PowerSeries.invOneSubPow`.

## Main declarations

- `Papers.arxiv_2509_10404.numDerangements_eq_factorial_mul_altSum`,
  `Papers.arxiv_2509_10404.derangementGenSeries`,
  `Papers.arxiv_2509_10404.invOneSub_mul_expNeg_eq_derangementGenSeries`: Equation `(1)` and
  formal exponential generating function `(2)` for `numDerangements`.
- `Papers.arxiv_2509_10404.invOneSub_mul_negLogOneSub_eq_harmonicSeries`: formal ordinary
  generating function `(4)` for `harmonic`.
- `Papers.arxiv_2509_10404.degenerateLog`,
  `Papers.arxiv_2509_10404.degenerateLog_mul`: real degenerate logarithm
  $\log_\lambda(t) = (t^\lambda - 1)/\lambda$ (Equation `(5)`) and product law (Equation `(6)`).
- `Papers.arxiv_2509_10404.degenerateHarmonic`,
  `Papers.arxiv_2509_10404.degenerateHarmonic_eq_inv_mul_sum_choose`,
  `Papers.arxiv_2509_10404.degLogNegInvSeries`,
  `Papers.arxiv_2509_10404.degenerateHarmonicSeries`,
  `Papers.arxiv_2509_10404.invOneSub_mul_degLogNegInvSeries_eq_degenerateHarmonicSeries`:
  degenerate harmonic numbers $H_{n,\lambda}$ (Equation `(7)`) and formal generating series
  (Equation `(8)`).

## Source correspondence

- `recurrences_for_harmonic_and_derangement_numbers.tex` (Section 1):
  - Equation `(1)`: `numDerangements_eq_factorial_mul_altSum`.
  - Equation `(2)` (formal): `invOneSub_mul_expNeg_eq_derangementGenSeries`.
  - Equation `(4)` (formal): `invOneSub_mul_negLogOneSub_eq_harmonicSeries`.
  - Equations `(5)`–`(6)`: `degenerateLog`, `degenerateLog_of_ne_zero`, `degenerateLog_mul`,
    `degenerateLog_degenerateExp_one`, `degenerateExp_one_degenerateLog`.
  - Equations `(7)`–`(8)` (formal): `degenerateHarmonic`,
    `degenerateHarmonic_eq_inv_mul_sum_choose`,
    `invOneSub_mul_degLogNegInvSeries_eq_degenerateHarmonicSeries`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset PaperLib
open scoped PowerSeries

namespace Papers.arxiv_2509_10404

/-! ### Private binomial & factorial helpers -/

private lemma succ_mul_choose_eq_mul_choose
    {R : Type*} [CommRing R] [BinomialRing R] (lam : R) (k : ℕ) :
    ((k + 1 : ℕ) : R) * Ring.choose lam (k + 1) = lam * Ring.choose (lam - 1) k := by
  have h := Ring.choose_add_smul_choose (r := lam - 1) (n := k) (k := 1)
  rw [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul] at h
  have h1 : lam - 1 + (1 : ℕ) = lam := by push_cast; ring
  rwa [h1] at h

private lemma ring_choose_neg_one {R : Type*} [CommRing R] [BinomialRing R] (n : ℕ) :
    Ring.choose (-1 : R) n = (-1 : R) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Ring.choose_succ_succ (-1 : R) n
    rw [neg_add_cancel, Ring.choose_zero_succ] at h
    calc
      Ring.choose (-1 : R) (n + 1) = -Ring.choose (-1 : R) n := by linear_combination -h
      _ = -(-1 : R) ^ n := by rw [ih]
      _ = (-1 : R) ^ (n + 1) := by rw [pow_succ', neg_one_mul]

/-! ### 1. Derangement numbers and formal exponential generating function -/

section Derangements

/-- Explicit alternating-sum formula for `numDerangements n` over any commutative
$\mathbb{Q}$-algebra $R$: $D_n = n! \sum_{k=0}^n \frac{(-1)^k}{k!}$. -/
theorem numDerangements_eq_factorial_mul_altSum
    {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    (numDerangements n : R) =
      (n.factorial : R) *
        ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * algebraMap ℚ R (k.factorial : ℚ)⁻¹ := by
  have hrat : (numDerangements n : ℚ) =
      (n.factorial : ℚ) * ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (k.factorial : ℚ)⁻¹ := by
    simpa [div_eq_mul_inv] using Nat.numDerangements_eq_factorial_mul_altSum_rat n
  have hmap := congrArg (algebraMap ℚ R) hrat
  simpa [map_natCast, map_mul, map_sum, map_pow, map_neg, map_one] using hmap

/-- Formal exponential generating power series
$\sum_{n=0}^{\infty} D_n \frac{X^n}{n!} \in R\llbracket X \rrbracket$
for the derangement numbers over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def derangementGenSeries (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (numDerangements n : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹

/-- Definitional unfolding of `derangementGenSeries`. -/
theorem derangementGenSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    derangementGenSeries R =
      PowerSeries.mk fun n ↦ (numDerangements n : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ :=
  rfl

/-- Coefficient of $X^n$ in `derangementGenSeries R`. -/
@[simp, grind =]
theorem coeff_derangementGenSeries {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.coeff n (derangementGenSeries R) =
      (numDerangements n : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ :=
  PowerSeries.coeff_mk _ _

/-- Formal exponential generating function identity
$(1 - X)^{-1} e^{-X} = \sum_{n=0}^{\infty} D_n \frac{X^n}{n!}$ in $R\llbracket X \rrbracket$. -/
theorem invOneSub_mul_expNeg_eq_derangementGenSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    (PowerSeries.invOneSubPow R 1).val * PowerSeries.rescale (-1 : R) (PowerSeries.exp R) =
      derangementGenSeries R := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_derangementGenSeries, numDerangements_eq_factorial_mul_altSum, mul_comm, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul]
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [inv_mul_cancel₀ hn0, map_one, one_mul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [PowerSeries.invOneSubPow, PowerSeries.coeff_mk, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, one_div, Nat.succ_sub_one, Nat.sub_sub_self hkn, Nat.choose_zero_right,
    Nat.cast_one, one_mul]

end Derangements

/-! ### 2. Formal generating function for classical harmonic numbers -/

section ClassicalHarmonic

/-- Formal ordinary generating function identity
$(1 - X)^{-1} \log((1 - X)^{-1}) = \sum_{n=0}^{\infty} H_n X^n$ in $R\llbracket X \rrbracket$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem invOneSub_mul_negLogOneSub_eq_harmonicSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    (PowerSeries.invOneSubPow R 1).val * (-(PowerSeries.log R).subst (-PowerSeries.X)) =
      PowerSeries.hyperharmonicSeries R 1 := by
  rw [← PowerSeries.hyperharmonicSeries_zero_eq_neg_log_subst_neg_X,
    ← PowerSeries.one_sub_X_mul_hyperharmonicSeries_succ (R := R) 0, zero_add]
  have hinv : (PowerSeries.invOneSubPow R 1).val * (1 - PowerSeries.X) = 1 := by
    have h := (PowerSeries.invOneSubPow R 1).val_inv
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  rw [← mul_assoc, hinv, one_mul]

end ClassicalHarmonic

/-! ### 3. Degenerate logarithm and algebraic identities -/

section DegenerateLog

/-- The real degenerate logarithm $\log_\lambda(t) = \frac{1}{\lambda}(t^\lambda - 1)$ for
$\lambda \neq 0$, extended continuously at $\lambda = 0$ by $\log_0(t) = \log(t)$. -/
noncomputable def degenerateLog (lam t : ℝ) : ℝ :=
  if lam = 0 then Real.log t else (t ^ lam - 1) / lam

/-- Unfolding identity for `degenerateLog`. -/
theorem degenerateLog_def (lam t : ℝ) :
    degenerateLog lam t = if lam = 0 then Real.log t else (t ^ lam - 1) / lam :=
  rfl

/-- Evaluation at $\lambda = 0$: $\log_0(t) = \log(t)$. -/
@[simp, grind =]
theorem degenerateLog_zero_left (t : ℝ) : degenerateLog 0 t = Real.log t := by
  simp [degenerateLog_def]

/-- Evaluation formula $\log_\lambda(t) = \frac{1}{\lambda}(t^\lambda - 1)$ for $\lambda \neq 0$. -/
theorem degenerateLog_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    degenerateLog lam t = (t ^ lam - 1) / lam := by
  simp [degenerateLog_def, hlam]

/-- Right-inverse relation $e_\lambda(\log_\lambda(t)) = t$ for $t > 0$ and $\lambda \neq 0$. -/
theorem degenerateExp_one_degenerateLog {lam t : ℝ} (hlam : lam ≠ 0) (ht : 0 < t) :
    Real.degenerateExp lam 1 (degenerateLog lam t) = t := by
  rw [Real.degenerateExp_of_ne_zero hlam, degenerateLog_of_ne_zero hlam, one_div]
  have h1 : 1 + lam * ((t ^ lam - 1) / lam) = t ^ lam := by
    field_simp [hlam]; ring
  rw [h1, ← Real.rpow_mul ht.le, mul_inv_cancel₀ hlam, Real.rpow_one]

/-- Left-inverse relation $\log_\lambda(e_\lambda(t)) = t$ whenever $1 + \lambda t > 0$ and
$\lambda \neq 0$. -/
theorem degenerateLog_degenerateExp_one {lam t : ℝ} (hlam : lam ≠ 0) (hpos : 0 < 1 + lam * t) :
    degenerateLog lam (Real.degenerateExp lam 1 t) = t := by
  rw [Real.degenerateExp_of_ne_zero hlam, degenerateLog_of_ne_zero hlam, one_div,
    ← Real.rpow_mul hpos.le, inv_mul_cancel₀ hlam, Real.rpow_one]
  field_simp [hlam]; ring

/-- Multiplicative addition law
$\log_\lambda(xy) = \log_\lambda(x) + x^\lambda \log_\lambda(y)
= \log_\lambda(y) + y^\lambda \log_\lambda(x)$ for $x, y > 0$. -/
theorem degenerateLog_mul (lam : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    degenerateLog lam (x * y) = degenerateLog lam x + x ^ lam * degenerateLog lam y ∧
      degenerateLog lam (x * y) = degenerateLog lam y + y ^ lam * degenerateLog lam x := by
  by_cases hlam : lam = 0
  · subst hlam
    simp [Real.log_mul hx.ne' hy.ne', add_comm]
  · simp only [degenerateLog_of_ne_zero hlam]
    have hxy : (x * y) ^ lam = x ^ lam * y ^ lam := Real.mul_rpow hx.le hy.le
    constructor <;> · rw [hxy]; field_simp [hlam]; ring

end DegenerateLog

/-! ### 4. Degenerate harmonic numbers and formal generating function -/

section DegenerateHarmonic

/-- The $n$-th degenerate harmonic number
$H_{n,\lambda} = \sum_{k=1}^n \binom{\lambda - 1}{k - 1} \frac{(-1)^{k-1}}{k}$
over any commutative binomial $\mathbb{Q}$-algebra $R$. -/
def degenerateHarmonic
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.Icc 1 n,
    Ring.choose (lam - 1) (k - 1) * (-1 : R) ^ (k - 1) * algebraMap ℚ R (k : ℚ)⁻¹

/-- Definitional unfolding of `degenerateHarmonic`. -/
theorem degenerateHarmonic_def
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    degenerateHarmonic lam n =
      ∑ k ∈ Finset.Icc 1 n,
        Ring.choose (lam - 1) (k - 1) * (-1 : R) ^ (k - 1) * algebraMap ℚ R (k : ℚ)⁻¹ :=
  rfl

/-- Initial value $H_{0,\lambda} = 0$. -/
@[simp, grind =]
theorem degenerateHarmonic_zero
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) :
    degenerateHarmonic lam 0 = 0 := by
  simp [degenerateHarmonic_def]

/-- Step recurrence
$H_{n+1,\lambda} = H_{n,\lambda} + \binom{\lambda-1}{n}\frac{(-1)^n}{n+1}$. -/
theorem degenerateHarmonic_succ
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    degenerateHarmonic lam (n + 1) =
      degenerateHarmonic lam n +
        Ring.choose (lam - 1) n * (-1 : R) ^ n * algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ := by
  simp [degenerateHarmonic_def, Finset.sum_Icc_succ_top (Nat.succ_pos n)]

/-- Classical specialization at $\lambda = 0$: $H_{n,0} = H_n$. -/
@[simp, grind =]
theorem degenerateHarmonic_zero_left
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (n : ℕ) :
    degenerateHarmonic (0 : R) n = algebraMap ℚ R (harmonic n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateHarmonic_succ, ih, harmonic_succ, map_add]
    congr 1
    rw [zero_sub, ring_choose_neg_one, ← pow_add,
      show n + n = 2 * n by ring, pow_mul]
    simp

/-- Ring homomorphisms between commutative binomial $\mathbb{Q}$-algebras preserve
`degenerateHarmonic`. -/
@[simp]
theorem map_degenerateHarmonic
    {R S : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R]
    [CommRing S] [BinomialRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (n : ℕ) :
    f (degenerateHarmonic lam n) = degenerateHarmonic (f lam) n := by
  simp [degenerateHarmonic_def, map_sum, Ring.map_choose, RingHom.map_rat_algebraMap]

/-- Sum-of-binomials formula for degenerate harmonic numbers over any field $K$ of
characteristic zero with $\lambda \neq 0$:
$H_{n,\lambda} = \frac{1}{\lambda} \sum_{k=1}^n \binom{\lambda}{k} (-1)^{k-1}$. -/
theorem degenerateHarmonic_eq_inv_mul_sum_choose {K : Type*} [Field K] [CharZero K]
    {lam : K} (hlam : lam ≠ 0) (n : ℕ) :
    degenerateHarmonic lam n =
      lam⁻¹ * ∑ k ∈ Finset.Icc 1 n, Ring.choose lam k * (-1 : K) ^ (k - 1) := by
  rw [degenerateHarmonic_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hsucc := succ_mul_choose_eq_mul_choose lam m
  have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hmap : algebraMap ℚ K ((m + 1 : ℕ) : ℚ)⁻¹ = (((m + 1 : ℕ) : K))⁻¹ := by
    simp
  rw [Nat.add_sub_cancel, hmap]
  calc
    Ring.choose (lam - 1) m * (-1 : K) ^ m * (((m + 1 : ℕ) : K))⁻¹
        = (lam * Ring.choose (lam - 1) m) * (-1 : K) ^ m * (lam * ((m + 1 : ℕ) : K))⁻¹ := by
          field_simp [hlam, hm1]
    _ = (((m + 1 : ℕ) : K) * Ring.choose lam (m + 1)) * (-1 : K) ^ m *
          (lam * ((m + 1 : ℕ) : K))⁻¹ := by
          rw [hsucc]
    _ = lam⁻¹ * (Ring.choose lam (m + 1) * (-1 : K) ^ m) := by
          field_simp [hlam, hm1]

/-- Formal power series $\log_{-\lambda}\left(\frac{1}{1 - X}\right) = \sum_{k=1}^{\infty}
\binom{\lambda - 1}{k - 1} \frac{(-1)^{k-1}}{k} X^k \in R\llbracket X \rrbracket$. -/
def degLogNegInvSeries
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦
    if k = 0 then 0
    else Ring.choose (lam - 1) (k - 1) * (-1 : R) ^ (k - 1) * algebraMap ℚ R (k : ℚ)⁻¹

/-- Definitional unfolding of `degLogNegInvSeries`. -/
theorem degLogNegInvSeries_def
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) :
    degLogNegInvSeries lam = PowerSeries.mk fun k ↦
      if k = 0 then 0
      else Ring.choose (lam - 1) (k - 1) * (-1 : R) ^ (k - 1) * algebraMap ℚ R (k : ℚ)⁻¹ :=
  rfl

/-- Coefficient of $X^k$ in `degLogNegInvSeries lam`. -/
@[simp, grind =]
theorem coeff_degLogNegInvSeries
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (k : ℕ) :
    PowerSeries.coeff k (degLogNegInvSeries lam) =
      if k = 0 then 0
      else Ring.choose (lam - 1) (k - 1) * (-1 : R) ^ (k - 1) * algebraMap ℚ R (k : ℚ)⁻¹ :=
  PowerSeries.coeff_mk _ _

/-- Constant coefficient of `degLogNegInvSeries lam` is zero. -/
@[simp]
theorem constantCoeff_degLogNegInvSeries
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) :
    PowerSeries.constantCoeff (degLogNegInvSeries lam) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degLogNegInvSeries]; simp

/-- Formal ordinary generating series
$\sum_{n=0}^{\infty} H_{n,\lambda} X^n \in R\llbracket X \rrbracket$. -/
def degenerateHarmonicSeries
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ degenerateHarmonic lam n

/-- Definitional unfolding of `degenerateHarmonicSeries`. -/
theorem degenerateHarmonicSeries_def
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) :
    degenerateHarmonicSeries lam = PowerSeries.mk fun n ↦ degenerateHarmonic lam n :=
  rfl

/-- Coefficient of $X^n$ in `degenerateHarmonicSeries lam`. -/
@[simp, grind =]
theorem coeff_degenerateHarmonicSeries
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    PowerSeries.coeff n (degenerateHarmonicSeries lam) = degenerateHarmonic lam n :=
  PowerSeries.coeff_mk _ _

/-- Formal generating function identity
$(1 - X)^{-1} \log_{-\lambda}\left(\frac{1}{1 - X}\right)
= \sum_{n=0}^{\infty} H_{n,\lambda} X^n$ in $R\llbracket X \rrbracket$. -/
theorem invOneSub_mul_degLogNegInvSeries_eq_degenerateHarmonicSeries
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) :
    (PowerSeries.invOneSubPow R 1).val * degLogNegInvSeries lam =
      degenerateHarmonicSeries lam := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_degenerateHarmonicSeries, degenerateHarmonic_def]
  simp only [PowerSeries.invOneSubPow, PowerSeries.coeff_mk, coeff_degLogNegInvSeries,
    Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, ↓reduceIte, add_zero]
  refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    simp only [Finset.mem_Icc]
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    have h₁ : k₁ < n := Finset.mem_range.mp hk₁
    have h₂ : k₂ < n := Finset.mem_range.mp hk₂
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hne : n - k ≠ 0 := by omega
    simp [hne]

end DegenerateHarmonic

end Papers.arxiv_2509_10404
