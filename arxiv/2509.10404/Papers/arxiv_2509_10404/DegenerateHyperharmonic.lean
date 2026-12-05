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

public import Papers.arxiv_2509_10404.Defs

/-!
# Degenerate Hyperharmonic Numbers and Equation `(13)`

This module formalizes the degenerate hyperharmonic numbers $H_{n,\lambda}^{(r)}$ (Equation `(12)`
of Kim, Kim, Kwon, and Hwang, `arXiv:2509.10404`), their classical specialization at $\lambda = 0$
to `Harmonic.hyperharmonic`, their formal ordinary generating series, and the Conway–Guy-type
binomial relation in Equation `(13)`.

## Main declarations

- `Papers.arxiv_2509_10404.degenerateHyperharmonic`,
  `Papers.arxiv_2509_10404.degenerateHyperharmonic_zero_left_eq_choose`,
  `Papers.arxiv_2509_10404.degenerateHyperharmonic_zero_left_eq_factorial`,
  `Papers.arxiv_2509_10404.degenerateHyperharmonic_zero_param`: degenerate hyperharmonic numbers
  $H_{n,\lambda}^{(r)}$ (Equation `(12)`) and specialization to `Harmonic.hyperharmonic`.
- `Papers.arxiv_2509_10404.degenerateHyperharmonicSeries`,
  `Papers.arxiv_2509_10404.invOneSubPow_mul_degLogNegInvSeries_eq_degenerateHyperharmonicSeries`:
  formal generating series $(1 - X)^{-r} \log_{-\lambda}((1 - X)^{-1}) = \sum H_{n,\lambda}^{(r)}
  X^n$.
- `Papers.arxiv_2509_10404.neg_one_pow_mul_choose_mul_degenerateHyperharmonic`: Conway–Guy-type
  binomial relation (Equation `(13)`).

## Source correspondence

- `recurrences_for_harmonic_and_derangement_numbers.tex` (Section 1):
  - Equation `(12)`: `degenerateHyperharmonic`, `degenerateHyperharmonic_zero_left_eq_factorial`,
    `degenerateHyperharmonic_zero_left_eq_choose`.
  - Equation `(13)`: `neg_one_pow_mul_choose_mul_degenerateHyperharmonic`.
  - Formal generating function for $H_{n,\lambda}^{(r)}$:
    `invOneSubPow_mul_degLogNegInvSeries_eq_degenerateHyperharmonicSeries`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset PaperLib
open scoped PowerSeries

namespace Papers.arxiv_2509_10404

/-! ### Private binomial & factorial helpers -/

private lemma natCast_succ_mul_algebraMap_inv
    {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    ((k + 1 : ℕ) : R) * algebraMap ℚ R ((k + 1 : ℕ) : ℚ)⁻¹ = 1 := by
  have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [← map_natCast (algebraMap ℚ R) (k + 1), ← map_mul, mul_inv_cancel₀ hk, map_one]

private lemma succ_mul_choose_eq_mul_choose_hh
    {R : Type*} [CommRing R] [BinomialRing R] (lam : R) (k : ℕ) :
    ((k + 1 : ℕ) : R) * Ring.choose lam (k + 1) = lam * Ring.choose (lam - 1) k := by
  have h := Ring.choose_add_smul_choose (r := lam - 1) (n := k) (k := 1)
  rw [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul] at h
  have h1 : lam - 1 + (1 : ℕ) = lam := by push_cast; ring
  rwa [h1] at h

private lemma succ_mul_choose_sub_one_hh
    {R : Type*} [CommRing R] [BinomialRing R] (r : R) (k : ℕ) :
    ((k + 1 : ℕ) : R) * Ring.choose r (k + 1) = (r - (k : R)) * Ring.choose r k := by
  have h := Ring.choose_smul_choose r (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, show k.succ - k = 1 by omega, Ring.choose_one_right,
    nsmul_eq_mul, mul_comm (Ring.choose r k)] at h
  exact h

private lemma ring_choose_neg_one_hh {R : Type*} [CommRing R] [BinomialRing R] (n : ℕ) :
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

private lemma nat_succ_mul_choose (n k : ℕ) :
    (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1) := by
  by_cases hkn : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkn)
    rw [Nat.succ_sub_succ, Nat.factorial_succ k, Nat.factorial_succ n] at h2
    have hfac : k.factorial * (n - k).factorial ≠ 0 :=
      Nat.mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero (n - k))
    have h3 : ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) =
        ((k + 1) * (n + 1).choose (k + 1)) * (k.factorial * (n - k).factorial) := by
      calc
        ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial)
            = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by ring
        _ = (n + 1) * n.factorial := by rw [h1]
        _ = (n + 1).choose (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := h2.symm
        _ = ((k + 1) * (n + 1).choose (k + 1)) * (k.factorial * (n - k).factorial) := by ring
    exact (mul_left_inj' hfac).mp h3
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hlt),
      mul_zero, mul_zero]

/-! ### Degenerate hyperharmonic numbers and Equation (13) -/

section DegenerateHyperharmonic

/-- The $r$-th order degenerate hyperharmonic number $H_{n,\lambda}^{(r)}$ over any commutative
binomial $\mathbb{Q}$-algebra $R$, defined recursively by $H_{0,\lambda}^{(r)} = 0$,
$H_{n,\lambda}^{(0)} = \binom{\lambda - 1}{n - 1} \frac{(-1)^{n-1}}{n}$ ($n \ge 1$), and
$H_{n,\lambda}^{(r+1)} = \sum_{k=1}^n H_{k,\lambda}^{(r)}$. -/
def degenerateHyperharmonic
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) : ℕ → ℕ → R
  | 0, n =>
    if n = 0 then 0
    else Ring.choose (lam - 1) (n - 1) * (-1 : R) ^ (n - 1) * algebraMap ℚ R (n : ℚ)⁻¹
  | r + 1, n => ∑ k ∈ Finset.Icc 1 n, degenerateHyperharmonic lam r k

/-- Unfolding at order $r = 0$. -/
@[simp, grind =]
theorem degenerateHyperharmonic_zero_left
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    degenerateHyperharmonic lam 0 n =
      if n = 0 then 0
      else Ring.choose (lam - 1) (n - 1) * (-1 : R) ^ (n - 1) * algebraMap ℚ R (n : ℚ)⁻¹ :=
  rfl

/-- Order-step summation formula $H_{n,\lambda}^{(r+1)} = \sum_{k=1}^n H_{k,\lambda}^{(r)}$. -/
theorem degenerateHyperharmonic_succ_left
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (r n : ℕ) :
    degenerateHyperharmonic lam (r + 1) n =
      ∑ k ∈ Finset.Icc 1 n, degenerateHyperharmonic lam r k :=
  rfl

/-- At index $n = 0$, $H_{0,\lambda}^{(r)} = 0$ for all $r \ge 0$. -/
@[simp, grind =]
theorem degenerateHyperharmonic_zero_right
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (r : ℕ) :
    degenerateHyperharmonic lam r 0 = 0 := by
  cases r with
  | zero => simp
  | succ r => simp [degenerateHyperharmonic_succ_left]

/-- Order $r = 1$ recovers the degenerate harmonic numbers:
$H_{n,\lambda}^{(1)} = H_{n,\lambda}$. -/
@[simp, grind =]
theorem degenerateHyperharmonic_one_left
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    degenerateHyperharmonic lam 1 n = degenerateHarmonic lam n := by
  rw [degenerateHyperharmonic_succ_left, degenerateHarmonic_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
  simp [hk0]

/-- Index-step recurrence
$H_{n+1,\lambda}^{(r+1)} = H_{n,\lambda}^{(r+1)} + H_{n+1,\lambda}^{(r)}$. -/
theorem degenerateHyperharmonic_succ_right
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (r n : ℕ) :
    degenerateHyperharmonic lam (r + 1) (n + 1) =
      degenerateHyperharmonic lam (r + 1) n + degenerateHyperharmonic lam r (n + 1) := by
  rw [degenerateHyperharmonic_succ_left, Finset.sum_Icc_succ_top (Nat.succ_pos n),
    ← degenerateHyperharmonic_succ_left]

/-- Classical specialization at $\lambda = 0$: $H_{n,0}^{(r)} = H_n^{(r)}$. -/
@[simp, grind =]
theorem degenerateHyperharmonic_zero_param
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (r n : ℕ) :
    degenerateHyperharmonic (0 : R) r n = algebraMap ℚ R (Harmonic.hyperharmonic r n) := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ m =>
      simp only [degenerateHyperharmonic_zero_left, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel,
        Harmonic.hyperharmonic_zero_left_of_one_le (Nat.succ_pos m)]
      rw [zero_sub, ring_choose_neg_one_hh, ← pow_add, show m + m = 2 * m by ring, pow_mul]
      simp
  | succ r ih =>
    rw [degenerateHyperharmonic_succ_left, Harmonic.hyperharmonic_succ_left_eq_sum_range,
      map_sum, Finset.sum_range_succ']
    have h0 : algebraMap ℚ R (Harmonic.hyperharmonic r 0) = 0 := by
      simp
    rw [h0, add_zero]
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h
      have h₁ := Finset.mem_Icc.mp hk₁
      have h₂ := Finset.mem_Icc.mp hk₂
      omega
    · intro m hm
      have hm' := Finset.mem_range.mp hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      rw [Nat.sub_add_cancel hk'.1, ih k]

/-- Binomial expression for $H_{n,\lambda}^{(0)}$ over a characteristic-zero
field $K$ with $\lambda \neq 0$ and $n \ge 1$:
$H_{n,\lambda}^{(0)} = \frac{1}{\lambda} \binom{\lambda}{n} (-1)^{n-1}$. -/
theorem degenerateHyperharmonic_zero_left_eq_choose {K : Type*} [Field K] [CharZero K]
    {lam : K} (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    degenerateHyperharmonic lam 0 n = lam⁻¹ * Ring.choose lam n * (-1 : K) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsucc := succ_mul_choose_eq_mul_choose_hh lam m
  have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hmap : algebraMap ℚ K ((m + 1 : ℕ) : ℚ)⁻¹ = (((m + 1 : ℕ) : K))⁻¹ := by
    simp
  simp only [degenerateHyperharmonic_zero_left, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, Nat.add_sub_cancel, hmap]
  calc
    Ring.choose (lam - 1) m * (-1 : K) ^ m * (((m + 1 : ℕ) : K))⁻¹
        = (lam * Ring.choose (lam - 1) m) * (-1 : K) ^ m * (lam * ((m + 1 : ℕ) : K))⁻¹ := by
          field_simp [hlam, hm1]
    _ = (((m + 1 : ℕ) : K) * Ring.choose lam (m + 1)) * (-1 : K) ^ m *
          (lam * ((m + 1 : ℕ) : K))⁻¹ := by
          rw [hsucc]
    _ = lam⁻¹ * Ring.choose lam (m + 1) * (-1 : K) ^ m := by
          field_simp [hlam, hm1]

private lemma degenerateDescFactorial_succ_one {A : Type*} [CommRing A] (lam : A) (m : ℕ) :
    degenerateDescFactorial lam 1 (m + 1) = degenerateDescFactorial lam (1 - lam) m := by
  rw [degenerateDescFactorial_def, Finset.prod_range_succ', Nat.cast_zero, zero_mul, sub_zero,
    mul_one, degenerateDescFactorial_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  push_cast
  ring

private lemma factorial_mul_choose_eq_degenerateDescFactorial
    {R : Type*} [CommRing R] [BinomialRing R] (a : R) (m : ℕ) :
    (m.factorial : R) * Ring.choose a m = degenerateDescFactorial 1 a m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hfac : ((k + 1).factorial : R) = (k.factorial : R) * ((k + 1 : ℕ) : R) := by
      have hn : (k + 1).factorial = k.factorial * (k + 1) := by rw [Nat.factorial_succ, mul_comm]
      simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hn
    rw [hfac, mul_assoc, succ_mul_choose_sub_one_hh, mul_left_comm, ih,
      degenerateDescFactorial_succ, mul_one, mul_comm]

/-- Degenerate falling factorial expression for $H_{n,\lambda}^{(0)}$ over a characteristic-zero
field $K$ with $\lambda \neq 0$ and $n \ge 1$:
$H_{n,\lambda}^{(0)} = \frac{1}{n!} \lambda^{n-1} (-1)^{n-1} (1)_{n, 1/\lambda}$. -/
theorem degenerateHyperharmonic_zero_left_eq_factorial {K : Type*} [Field K] [CharZero K]
    {lam : K} (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    degenerateHyperharmonic lam 0 n =
      ((n.factorial : K))⁻¹ * lam ^ (n - 1) * (-1 : K) ^ (n - 1) *
        degenerateDescFactorial lam⁻¹ 1 n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hfac : ((m + 1).factorial : K) = ((m + 1 : ℕ) : K) * (m.factorial : K) := by
    exact_mod_cast Nat.factorial_succ m
  have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hmap : algebraMap ℚ K ((m + 1 : ℕ) : ℚ)⁻¹ = (((m + 1 : ℕ) : K))⁻¹ := by
    simp
  have hch := factorial_mul_choose_eq_degenerateDescFactorial (lam - 1) m
  have hscale : lam ^ m * degenerateDescFactorial lam⁻¹ 1 (m + 1) =
      degenerateDescFactorial 1 (lam - 1) m := by
    rw [degenerateDescFactorial_succ_one, pow_mul_degenerateDescFactorial,
      mul_sub, mul_one, mul_inv_cancel₀ hlam]
  rw [← hscale] at hch
  simp only [degenerateHyperharmonic_zero_left, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, Nat.add_sub_cancel, hmap]
  calc
    Ring.choose (lam - 1) m * (-1 : K) ^ m * (((m + 1 : ℕ) : K))⁻¹
        = ((m.factorial : K) * Ring.choose (lam - 1) m) * (-1 : K) ^ m *
            (((m + 1 : ℕ) : K) * (m.factorial : K))⁻¹ := by
          field_simp [hm0, hm1]
    _ = ((m + 1).factorial : K)⁻¹ * lam ^ m * (-1 : K) ^ m *
          degenerateDescFactorial lam⁻¹ 1 (m + 1) := by
          rw [hch, hfac]; ring

/-- Formal ordinary generating series
$\sum_{n=0}^{\infty} H_{n,\lambda}^{(r)} X^n \in R\llbracket X \rrbracket$. -/
def degenerateHyperharmonicSeries
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (r : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ degenerateHyperharmonic lam r n

/-- Definitional unfolding of `degenerateHyperharmonicSeries`. -/
theorem degenerateHyperharmonicSeries_def
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (r : ℕ) :
    degenerateHyperharmonicSeries lam r =
      PowerSeries.mk fun n ↦ degenerateHyperharmonic lam r n :=
  rfl

/-- Coefficient of $X^n$ in `degenerateHyperharmonicSeries lam r`. -/
@[simp, grind =]
theorem coeff_degenerateHyperharmonicSeries
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (r n : ℕ) :
    PowerSeries.coeff n (degenerateHyperharmonicSeries lam r) = degenerateHyperharmonic lam r n :=
  PowerSeries.coeff_mk _ _

/-- Formal step equation $(1 - X) \mathcal{H}_{r+1,\lambda}(X) = \mathcal{H}_{r,\lambda}(X)$. -/
theorem one_sub_X_mul_degenerateHyperharmonicSeries_succ
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (r : ℕ) :
    (1 - PowerSeries.X) * degenerateHyperharmonicSeries lam (r + 1) =
      degenerateHyperharmonicSeries lam r := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_degenerateHyperharmonicSeries,
      coeff_degenerateHyperharmonicSeries, coeff_degenerateHyperharmonicSeries,
      degenerateHyperharmonic_succ_right, add_sub_cancel_left]

/-- Formal generating function identity
$(1 - X)^{-r} \log_{-\lambda}\left(\frac{1}{1 - X}\right)
= \sum_{n=0}^{\infty} H_{n,\lambda}^{(r)} X^n$ in $R\llbracket X \rrbracket$ for all $r \ge 0$. -/
theorem invOneSubPow_mul_degLogNegInvSeries_eq_degenerateHyperharmonicSeries
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (r : ℕ) :
    (PowerSeries.invOneSubPow R r).val * degLogNegInvSeries lam =
      degenerateHyperharmonicSeries lam r := by
  induction r with
  | zero =>
    rw [PowerSeries.invOneSubPow_zero, Units.val_one, one_mul]
    ext n; simp [degenerateHyperharmonicSeries_def]
  | succ r ih =>
    have hpow : (PowerSeries.invOneSubPow R (r + 1)).val =
        (PowerSeries.invOneSubPow R 1).val * (PowerSeries.invOneSubPow R r).val := by
      have h1 : PowerSeries.invOneSubPow R (r + 1) =
          PowerSeries.invOneSubPow R 1 * PowerSeries.invOneSubPow R r := by
        rw [PowerSeries.invOneSubPow_eq_inv_one_sub_pow,
          PowerSeries.invOneSubPow_eq_inv_one_sub_pow,
          PowerSeries.invOneSubPow_eq_inv_one_sub_pow, pow_one, ← pow_succ']
      exact congrArg Units.val h1
    rw [hpow, mul_assoc, ih, ← one_sub_X_mul_degenerateHyperharmonicSeries_succ lam r, ← mul_assoc]
    have hinv : (PowerSeries.invOneSubPow R 1).val * (1 - PowerSeries.X) = 1 := by
      have h := (PowerSeries.invOneSubPow R 1).val_inv
      rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
    rw [hinv, one_mul]

private lemma lam_mul_degenerateHarmonic_sub
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (m n : ℕ) :
    lam * (degenerateHarmonic lam (n + m) - degenerateHarmonic lam m) =
      (-1 : R) ^ m * Ring.choose (lam - 1) m -
        (-1 : R) ^ (n + m) * Ring.choose (lam - 1) (n + m) := by
  induction n with
  | zero => simp
  | succ k ihk =>
    have hstep : degenerateHarmonic lam (k + 1 + m) =
        degenerateHarmonic lam (k + m) +
          Ring.choose (lam - 1) (k + m) * (-1 : R) ^ (k + m) *
            algebraMap ℚ R ((k + m + 1 : ℕ) : ℚ)⁻¹ := by
      simpa [Nat.succ_add] using degenerateHarmonic_succ lam (k + m)
    rw [hstep, add_sub_right_comm, mul_add, ihk]
    have hinv_k := natCast_succ_mul_algebraMap_inv (R := R) (k + m)
    have h1 : lam * (Ring.choose (lam - 1) (k + m) * (-1 : R) ^ (k + m) *
        algebraMap ℚ R ((k + m + 1 : ℕ) : ℚ)⁻¹) =
        (((k + m + 1 : ℕ) : R) * algebraMap ℚ R ((k + m + 1 : ℕ) : ℚ)⁻¹) *
          (Ring.choose lam (k + m + 1) * (-1 : R) ^ (k + m)) := by
      calc
        lam * (Ring.choose (lam - 1) (k + m) * (-1 : R) ^ (k + m) *
            algebraMap ℚ R ((k + m + 1 : ℕ) : ℚ)⁻¹)
            = (lam * Ring.choose (lam - 1) (k + m)) *
                ((-1 : R) ^ (k + m) * algebraMap ℚ R ((k + m + 1 : ℕ) : ℚ)⁻¹) := by ring
        _ = (((k + m + 1 : ℕ) : R) * Ring.choose lam (k + m + 1)) *
              ((-1 : R) ^ (k + m) * algebraMap ℚ R ((k + m + 1 : ℕ) : ℚ)⁻¹) := by
              rw [succ_mul_choose_eq_mul_choose_hh]
        _ = (((k + m + 1 : ℕ) : R) * algebraMap ℚ R ((k + m + 1 : ℕ) : ℚ)⁻¹) *
              (Ring.choose lam (k + m + 1) * (-1 : R) ^ (k + m)) := by ring
    have hch : Ring.choose lam (k + m + 1) =
        Ring.choose (lam - 1) (k + m) + Ring.choose (lam - 1) (k + m + 1) := by
      simpa using Ring.choose_succ_succ (lam - 1) (k + m)
    rw [h1, hinv_k, one_mul, hch, show k + 1 + m = (k + m) + 1 by omega, pow_succ', neg_one_mul]
    ring

/-- Conway–Guy-type binomial relation
$(-1)^m \binom{\lambda - 1}{m} H_{n,\lambda}^{(m+1)}
= \binom{n + m}{m} (H_{n+m,\lambda} - H_{m,\lambda})$
for all $m, n \ge 0$ over any commutative binomial $\mathbb{Q}$-algebra $R$. -/
theorem neg_one_pow_mul_choose_mul_degenerateHyperharmonic
    {R : Type*} [CommRing R] [BinomialRing R] [Algebra ℚ R] (lam : R) (m n : ℕ) :
    (-1 : R) ^ m * Ring.choose (lam - 1) m * degenerateHyperharmonic lam (m + 1) n =
      ((n + m).choose m : R) * (degenerateHarmonic lam (n + m) - degenerateHarmonic lam m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have hinv_m1 := natCast_succ_mul_algebraMap_inv (R := R) m
    have hch_m1 : ((m + 1 : ℕ) : R) * Ring.choose (lam - 1) (m + 1) =
        (lam - 1 - (m : R)) * Ring.choose (lam - 1) m :=
      succ_mul_choose_sub_one_hh (lam - 1) m
    suffices hsuff :
        ((m + 1 : ℕ) : R) *
          ((-1 : R) ^ (m + 1) * Ring.choose (lam - 1) (m + 1) *
            degenerateHyperharmonic lam (m + 2) n) =
        ((m + 1 : ℕ) : R) *
          (((n + (m + 1)).choose (m + 1) : R) *
            (degenerateHarmonic lam (n + (m + 1)) - degenerateHarmonic lam (m + 1))) by
      have hmul := congrArg (algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹ * ·) hsuff
      have hinvL : algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹ * ((m + 1 : ℕ) : R) = 1 := by
        rw [mul_comm, hinv_m1]
      rw [← mul_assoc, ← mul_assoc, hinvL, one_mul] at hmul
      rw [← mul_assoc, hinvL, one_mul] at hmul
      exact hmul
    have hlhs_eq : ∀ k : ℕ,
        ((m + 1 : ℕ) : R) *
          ((-1 : R) ^ (m + 1) * Ring.choose (lam - 1) (m + 1) *
            degenerateHyperharmonic lam (m + 2) k) =
        ((m : R) + 1 - lam) *
          ∑ j ∈ Finset.Icc 1 k,
            ((j + m).choose m : R) * (degenerateHarmonic lam (j + m) - degenerateHarmonic lam m) :=
      fun k ↦ by
        calc
          ((m + 1 : ℕ) : R) *
              ((-1 : R) ^ (m + 1) * Ring.choose (lam - 1) (m + 1) *
                degenerateHyperharmonic lam (m + 2) k)
              = (-1 : R) ^ (m + 1) * (((m + 1 : ℕ) : R) * Ring.choose (lam - 1) (m + 1)) *
                  degenerateHyperharmonic lam (m + 2) k := by ring
          _ = ((m : R) + 1 - lam) *
                ((-1 : R) ^ m * Ring.choose (lam - 1) m *
                  degenerateHyperharmonic lam (m + 2) k) := by
                rw [hch_m1, pow_succ', neg_one_mul]; ring
          _ = ((m : R) + 1 - lam) *
                ∑ j ∈ Finset.Icc 1 k,
                  (-1 : R) ^ m * Ring.choose (lam - 1) m *
                    degenerateHyperharmonic lam (m + 1) j := by
                rw [degenerateHyperharmonic_succ_left, Finset.mul_sum]
          _ = ((m : R) + 1 - lam) *
                ∑ j ∈ Finset.Icc 1 k,
                  ((j + m).choose m : R) *
                    (degenerateHarmonic lam (j + m) - degenerateHarmonic lam m) := by
                congr 1; exact Finset.sum_congr rfl fun j _ ↦ ih j
    rw [hlhs_eq n]
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), mul_add, ihn]
      have hbin_n1_nat : (n + 1 + (m + 1)).choose (m + 1) * (m + 1) =
          (n + 1 + m).choose m * (n + m + 2) := by
        have hb := nat_succ_mul_choose (n + 1 + m) m
        rw [show (n + 1 + m) + 1 = n + 1 + (m + 1) by omega] at hb
        linarith
      have hbin_n1 : ((n + 1 + (m + 1)).choose (m + 1) : R) * ((m + 1 : ℕ) : R) =
          ((n + 1 + m).choose m : R) * ((n + m + 2 : ℕ) : R) := by
        simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hbin_n1_nat
      have hzero_nat : (n + m + 1) * (n + m).choose m = (m + 1) * (n + 1 + m).choose (m + 1) := by
        have hc := nat_succ_mul_choose (n + m) m
        rw [show (n + m) + 1 = n + 1 + m by omega] at hc
        simpa [add_right_comm] using hc
      have hbin_rel_nat : (n + 1 + (m + 1)).choose (m + 1) * (m + 1) =
          (n + m + 1) * (n + m).choose m + (m + 1) * (n + 1 + m).choose m := by
        have hpas : (n + 1 + (m + 1)).choose (m + 1) =
            (n + 1 + m).choose m + (n + 1 + m).choose (m + 1) := by
          rw [show n + 1 + (m + 1) = (n + 1 + m) + 1 by omega, Nat.choose_succ_succ]
        rw [hpas, add_mul, hzero_nat]
        ring
      have hbin_rel : ((n + 1 + (m + 1)).choose (m + 1) : R) * ((m + 1 : ℕ) : R) =
          ((n + m + 1 : ℕ) : R) * ((n + m).choose m : R) +
            ((m + 1 : ℕ) : R) * ((n + 1 + m).choose m : R) := by
        simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hbin_rel_nat
      have hzero : ((n + m + 1 : ℕ) : R) * ((n + m).choose m : R) =
          ((m + 1 : ℕ) : R) * ((n + 1 + m).choose (m + 1) : R) := by
        simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hzero_nat
      have hharm_top : degenerateHarmonic lam (n + 1 + (m + 1)) =
          degenerateHarmonic lam (n + 1 + m) +
            Ring.choose (lam - 1) (n + 1 + m) * (-1 : R) ^ (n + 1 + m) *
              algebraMap ℚ R ((n + m + 2 : ℕ) : ℚ)⁻¹ := by
        have hs := degenerateHarmonic_succ lam (n + 1 + m)
        rw [show n + 1 + (m + 1) = n + 1 + m + 1 by omega,
          show n + m + 2 = n + 1 + m + 1 by omega]
        exact hs
      have hharm_bot := degenerateHarmonic_succ lam m
      have hinv_top := natCast_succ_mul_algebraMap_inv (R := R) (n + m + 1)
      have htel := lam_mul_degenerateHarmonic_sub lam m (n + 1)
      have hrhs_diff :
          ((m + 1 : ℕ) : R) *
            (((n + 1 + (m + 1)).choose (m + 1) : R) *
              (degenerateHarmonic lam (n + 1 + (m + 1)) - degenerateHarmonic lam (m + 1))) -
          ((m + 1 : ℕ) : R) *
            (((n + (m + 1)).choose (m + 1) : R) *
              (degenerateHarmonic lam (n + (m + 1)) - degenerateHarmonic lam (m + 1))) =
          ((n + 1 + m).choose m : R) *
            (((m : R) + 1) * (degenerateHarmonic lam (n + 1 + m) - degenerateHarmonic lam m) -
              ((-1 : R) ^ m * Ring.choose (lam - 1) m -
                (-1 : R) ^ (n + 1 + m) * Ring.choose (lam - 1) (n + 1 + m))) := by
        have hstep1 : ((m + 1 : ℕ) : R) *
            (((n + 1 + (m + 1)).choose (m + 1) : R) *
              (degenerateHarmonic lam (n + 1 + (m + 1)) - degenerateHarmonic lam (m + 1))) =
            ((m + 1 : ℕ) : R) * ((n + 1 + (m + 1)).choose (m + 1) : R) *
              (degenerateHarmonic lam (n + 1 + m) - degenerateHarmonic lam (m + 1)) +
            ((n + 1 + m).choose m : R) *
              ((-1 : R) ^ (n + 1 + m) * Ring.choose (lam - 1) (n + 1 + m)) := by
          rw [hharm_top]
          calc
            ((m + 1 : ℕ) : R) * (((n + 1 + (m + 1)).choose (m + 1) : R) *
                (degenerateHarmonic lam (n + 1 + m) +
                  Ring.choose (lam - 1) (n + 1 + m) * (-1 : R) ^ (n + 1 + m) *
                    algebraMap ℚ R ((n + m + 2 : ℕ) : ℚ)⁻¹ - degenerateHarmonic lam (m + 1)))
                = ((m + 1 : ℕ) : R) * ((n + 1 + (m + 1)).choose (m + 1) : R) *
                    (degenerateHarmonic lam (n + 1 + m) - degenerateHarmonic lam (m + 1)) +
                  (((n + 1 + (m + 1)).choose (m + 1) : R) * ((m + 1 : ℕ) : R)) *
                    (Ring.choose (lam - 1) (n + 1 + m) * (-1 : R) ^ (n + 1 + m) *
                      algebraMap ℚ R ((n + m + 2 : ℕ) : ℚ)⁻¹) := by ring
            _ = ((m + 1 : ℕ) : R) * ((n + 1 + (m + 1)).choose (m + 1) : R) *
                  (degenerateHarmonic lam (n + 1 + m) - degenerateHarmonic lam (m + 1)) +
                ((n + 1 + m).choose m : R) *
                  ((-1 : R) ^ (n + 1 + m) * Ring.choose (lam - 1) (n + 1 + m)) := by
                rw [hbin_n1]
                linear_combination
                  (((n + 1 + m).choose m : R) * Ring.choose (lam - 1) (n + 1 + m) *
                    (-1 : R) ^ (n + 1 + m)) * hinv_top
        rw [hstep1]
        have hstep2 : ((m + 1 : ℕ) : R) * ((n + 1 + (m + 1)).choose (m + 1) : R) *
            (degenerateHarmonic lam (n + 1 + m) - degenerateHarmonic lam (m + 1)) -
            ((m + 1 : ℕ) : R) * (((n + (m + 1)).choose (m + 1) : R) *
              (degenerateHarmonic lam (n + (m + 1)) - degenerateHarmonic lam (m + 1))) =
            ((m + 1 : ℕ) : R) * ((n + 1 + m).choose m : R) *
              (degenerateHarmonic lam (n + 1 + m) - degenerateHarmonic lam m) -
            ((n + 1 + m).choose m : R) * ((-1 : R) ^ m * Ring.choose (lam - 1) m) := by
          have hrew : n + (m + 1) = n + 1 + m := by omega
          rw [hrew, ← mul_assoc (((m + 1 : ℕ) : R)), ← sub_mul,
            mul_comm (((m + 1 : ℕ) : R)) ((n + 1 + (m + 1)).choose (m + 1) : R), hbin_rel]
          have hsub_m1 : degenerateHarmonic lam (n + 1 + m) - degenerateHarmonic lam (m + 1) =
              (degenerateHarmonic lam (n + 1 + m) - degenerateHarmonic lam m) -
                Ring.choose (lam - 1) m * (-1 : R) ^ m *
                  algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹ := by
            rw [hharm_bot]; ring
          have hcancel_m1 : ((m + 1 : ℕ) : R) * ((n + 1 + m).choose m : R) *
              (Ring.choose (lam - 1) m * (-1 : R) ^ m *
                algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹) =
              ((n + 1 + m).choose m : R) * ((-1 : R) ^ m * Ring.choose (lam - 1) m) := by
            linear_combination
              (((n + 1 + m).choose m : R) * Ring.choose (lam - 1) m * (-1 : R) ^ m) * hinv_m1
          calc
            (((n + m + 1 : ℕ) : R) * ((n + m).choose m : R) +
                ((m + 1 : ℕ) : R) * ((n + 1 + m).choose m : R) -
                ((m + 1 : ℕ) : R) * ((n + 1 + m).choose (m + 1) : R)) *
                (degenerateHarmonic lam (n + 1 + m) - degenerateHarmonic lam (m + 1))
                = ((m + 1 : ℕ) : R) * ((n + 1 + m).choose m : R) *
                    (degenerateHarmonic lam (n + 1 + m) - degenerateHarmonic lam (m + 1)) +
                  (((n + m + 1 : ℕ) : R) * ((n + m).choose m : R) -
                    ((m + 1 : ℕ) : R) * ((n + 1 + m).choose (m + 1) : R)) *
                    (degenerateHarmonic lam (n + 1 + m) - degenerateHarmonic lam (m + 1)) := by
                  ring
            _ = ((m + 1 : ℕ) : R) * ((n + 1 + m).choose m : R) *
                  (degenerateHarmonic lam (n + 1 + m) - degenerateHarmonic lam m) -
                ((m + 1 : ℕ) : R) * ((n + 1 + m).choose m : R) *
                  (Ring.choose (lam - 1) m * (-1 : R) ^ m *
                    algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹) := by
                  rw [hzero, sub_self, zero_mul, add_zero, hsub_m1]; ring
            _ = ((m + 1 : ℕ) : R) * ((n + 1 + m).choose m : R) *
                  (degenerateHarmonic lam (n + 1 + m) - degenerateHarmonic lam m) -
                ((n + 1 + m).choose m : R) * ((-1 : R) ^ m * Ring.choose (lam - 1) m) := by
                  rw [hcancel_m1]
        push_cast at hstep2 ⊢
        linear_combination hstep2
      have hcomb :
          ((m : R) + 1 - lam) * (((n + 1 + m).choose m : R) *
            (degenerateHarmonic lam (n + 1 + m) - degenerateHarmonic lam m)) =
          ((n + 1 + m).choose m : R) *
            (((m : R) + 1) * (degenerateHarmonic lam (n + 1 + m) - degenerateHarmonic lam m) -
              ((-1 : R) ^ m * Ring.choose (lam - 1) m -
                (-1 : R) ^ (n + 1 + m) * Ring.choose (lam - 1) (n + 1 + m))) := by
        linear_combination -((n + 1 + m).choose m : R) * htel
      linear_combination hrhs_diff.symm + hcomb

end DegenerateHyperharmonic

end Papers.arxiv_2509_10404
