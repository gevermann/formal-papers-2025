module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udvas Acharjee, N. Uday Kiran, "Some
   Generalizations of Totient Function with Elementary Symmetric Sums", arXiv:2511.19502,
   https://arxiv.org/abs/2511.19502. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19502.ModTwoFilter
public import Papers.arxiv_2511_19502.QuadricSymmetric
public import PaperLib.NumberTheory.Polynomial.ModularRoots.PolynomialTotient
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Finset.Powerset

/-!
# Weak Generalized Elementary Symmetric Totients and Inclusion–Exclusion Recurrences

This module bridges the mod-2 roots-of-unity counts (`Papers.arxiv_2511_19502.ModTwoFilter`),
odd-prime quadric counts (`Papers.arxiv_2511_19502.QuadricSymmetric`), and general multivariate
polynomial totient Euler products (`PaperLib.NumberTheory.ModularRoots.PolynomialTotient`) to
establish all weak generalized totient formulas $\varphi_J(n)$ and root-count recurrences from
Section 2 of Udvas Acharjee and N. Uday Kiran, *Some Generalizations of Totient Function with
Elementary Symmetric Sums* (`arXiv:2511.19502`).

## Main declarations

- `Papers.arxiv_2511_19502.cast_weakTotient_eq_mul_prod`,
  `Papers.arxiv_2511_19502.cast_strongTotient_eq_mul_prod`: Euler product formulas for
  $\varphi_J(n)$ and $\phi_J(n)$ over any characteristic-zero field for $k > 0$.
- `Papers.arxiv_2511_19502.esymmZeroCount_two_one`,
  `Papers.arxiv_2511_19502.esymmZeroCount_two_odd_prime`,
  `Papers.arxiv_2511_19502.esymmZeroCount_one_two_one`,
  `Papers.arxiv_2511_19502.esymmZeroCount_one_two_odd_prime`: lifted root-count formulas on
  `esymmZeroCount` for $k = 1$ and odd primes $p > 2$ ($k > 1$).
- `Papers.arxiv_2511_19502.weakTotient_two_eq_mul_prod`,
  `Papers.arxiv_2511_19502.weakTotient_two_explicit`,
  `Papers.arxiv_2511_19502.weakTotient_two_odd`: Euler product and explicit formulas for
  $\varphi_{\{2\}}(n)$.
- `Papers.arxiv_2511_19502.weakTotient_one_two_eq_mul_prod`,
  `Papers.arxiv_2511_19502.weakTotient_one_two_explicit`,
  `Papers.arxiv_2511_19502.weakTotient_one_two_odd`: Euler product and explicit formulas for
  $\varphi_{\{1, 2\}}(n)$.
- `Papers.arxiv_2511_19502.esymmZeroCount_insert_self`: inclusion–exclusion recurrence expressing
  $N_k(J \cup \{k\}, p)$ in terms of $N_{k-j}(J \setminus \{k-j+1, \dots, k-1\}, p)$ for prime
  $p$ and $J \subseteq \{1, \dots, k - 1\}$.
- `Papers.arxiv_2511_19502.esymmZeroCount_two_k_odd_prime`,
  `Papers.arxiv_2511_19502.esymmZeroCount_one_two_k_odd_prime`,
  `Papers.arxiv_2511_19502.weakTotient_two_k_eq_mul_prod`,
  `Papers.arxiv_2511_19502.weakTotient_two_k_explicit`,
  `Papers.arxiv_2511_19502.weakTotient_one_two_k_eq_mul_prod`,
  `Papers.arxiv_2511_19502.weakTotient_one_two_k_explicit`: prime recurrences and full
  explicit Euler products for $\varphi_{\{2, k\}}(n)$ and $\varphi_{\{1, 2, k\}}(n)$ when $k > 2$.
- `Papers.arxiv_2511_19502.erratum_two_k_mod_two_counterexample`,
  `Papers.arxiv_2511_19502.erratum_one_two_k_mod_two_counterexample`: explicit counterexamples
  at $k = 3, p = 2$ showing the discrepancy in the mod-2 branches of the $\{2, k\}$ and
  $\{1, 2, k\}$ corollaries in `main.tex`.

## Source correspondence

Corresponds to Section 2 of `main.tex`:
- Theorem `\label{thm: e2}`: `weakTotient_two_eq_mul_prod`, `esymmZeroCount_two_odd_prime`,
  `weakTotient_two_explicit`, `weakTotient_two_odd`.
- Theorem `\label{thm: e1,e2}`: `weakTotient_one_two_eq_mul_prod`,
  `esymmZeroCount_one_two_odd_prime`, `weakTotient_one_two_explicit`, `weakTotient_one_two_odd`.
- Theorem `\label{thm: including k}`: `esymmZeroCount_insert_self`.
- Corollary `\label{thm: e2, ek}`: `esymmZeroCount_two_k_odd_prime`,
  `weakTotient_two_k_eq_mul_prod`, `weakTotient_two_k_explicit`, and
  `erratum_two_k_mod_two_counterexample`.
- Unlabelled corollary for $\{1, 2, k\}$: `esymmZeroCount_one_two_k_odd_prime`,
  `weakTotient_one_two_k_eq_mul_prod`, `weakTotient_one_two_k_explicit`, and
  `erratum_one_two_k_mod_two_counterexample`.

## Formalization Notes

- For $p = 2$, the corollaries for $N_k(\{2, k\}, 2)$ and $N_k(\{1, 2, k\}, 2)$ in `main.tex`
  subtract $1$ unconditionally from $N_k(\{2\}, 2)$ and $N_k(\{1, 2\}, 2)$, whereas the all-ones
  tuple is a root of $e_2$ only when $k \equiv 0, 1 \pmod 4$ and of $\{e_1, e_2\}$ only when
  $k \equiv 0 \pmod 4$. At $k = 3, p = 2$, `erratum_two_k_mod_two_counterexample` and
  `erratum_one_two_k_mod_two_counterexample` witness the discrepancies $4 \ne 3$ and $1 \ne 0$.
- The Euler product formulas (`cast_weakTotient_eq_mul_prod`, `cast_strongTotient_eq_mul_prod`, and
  their specializations) require $k > 0$ so that $(0 : R)^k = 0$ at $n = 0$.
- In `esymmZeroCount_insert_self`, dropping the nonemptiness hypothesis $J \neq \emptyset$ yields
  a more general identity valid at $J = \emptyset$ and $k = 0$. Likewise,
  `esymmZeroCount_two_k_odd_prime` and `esymmZeroCount_one_two_k_odd_prime` hold for every prime
  $p$ (including $p = 2$), so the hypothesis $p > 2$ is omitted.
-/

public section

namespace Papers.arxiv_2511_19502

open Finset

/-! ### Euler Product Bridges for Elementary Symmetric Totients -/

/-- Euler product formula for the weak elementary symmetric totient $\varphi_J(n)$ over any
characteristic-zero field $R$ when $k > 0$. -/
theorem cast_weakTotient_eq_mul_prod {R : Type*} [Field R] [CharZero R]
    {k : ℕ} (hk : 0 < k) (J : Finset ℕ) (n : ℕ) :
    (weakTotient k J n : R) =
      (n : R) ^ k * ∏ p ∈ n.primeFactors, (1 - (esymmZeroCount k J p : R) / (p : R) ^ k) := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  simpa only [weakTotient_def, esymmZeroCount_def, Fintype.card_fin] using
    PaperLib.MvPolynomial.cast_sysWeakTotient_eq_mul_prod (R := R) (symmSystem k J) n

/-- Euler product formula for the strong elementary symmetric totient $\phi_J(n)$ over any
characteristic-zero field $R$ when $k > 0$. -/
theorem cast_strongTotient_eq_mul_prod {R : Type*} [Field R] [CharZero R]
    {k : ℕ} (hk : 0 < k) (J : Finset ℕ) (n : ℕ) :
    (strongTotient k J n : R) =
      (n : R) ^ k * ∏ p ∈ n.primeFactors, (1 - (esymmUnionCount k J p : R) / (p : R) ^ k) := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  simpa only [strongTotient_def, esymmUnionCount_def, Fintype.card_fin] using
    PaperLib.MvPolynomial.cast_sysStrongTotient_eq_mul_prod (R := R) (symmSystem k J) n

/-! ### Bridges to Odd-Prime Quadric Counts -/

/-- For $k = 1$ and any nonzero modulus $r \ne 0$, $N_1(\{2\}, r) = r$. -/
theorem esymmZeroCount_two_one {r : ℕ} (hr : r ≠ 0) :
    esymmZeroCount 1 {2} r = r := by
  rw [esymmZeroCount_def, symmSystem_def]
  exact sysZeroCount_esymm_two_one hr

/-- Exact closed form for $N_k(\{2\}, p)$ when $p > 2$ is prime and $k > 1$. -/
theorem esymmZeroCount_two_odd_prime {p k : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hk : 1 < k) :
    (esymmZeroCount k {2} p : ℤ) =
      if Even k then
        (p : ℤ) ^ (k - 1) +
          ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 2) / 2) *
            legendreSym p ((-1) ^ (k / 2 + 1) * ((k : ℤ) - 1))
      else
        (p : ℤ) ^ (k - 1) +
          ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 1) / 2) *
            legendreSym p ((-1) ^ ((k - 1) / 2) * (1 - (Nat.gcd (k - 1) p : ℤ))) := by
  rw [esymmZeroCount_def, symmSystem_def]
  exact sysZeroCount_esymm_two_odd_prime hp2 hk

/-- For $k = 1$ and any nonzero modulus $r \ne 0$, $N_1(\{1, 2\}, r) = 1$. -/
theorem esymmZeroCount_one_two_one {r : ℕ} (hr : r ≠ 0) :
    esymmZeroCount 1 {1, 2} r = 1 := by
  rw [esymmZeroCount_def, symmSystem_def]
  exact sysZeroCount_esymm_one_two_one hr

/-- Exact closed form for $N_k(\{1, 2\}, p)$ when $p > 2$ is prime and $k > 1$. -/
theorem esymmZeroCount_one_two_odd_prime {p k : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hk : 1 < k) :
    (esymmZeroCount k {1, 2} p : ℤ) =
      if Even k then
        (p : ℤ) ^ (k - 2) +
          ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 2) / 2) *
            legendreSym p ((-1) ^ (k / 2) * (1 - (Nat.gcd k p : ℤ)))
      else
        (p : ℤ) ^ (k - 2) +
          ((p : ℤ) - 1) * (p : ℤ) ^ ((k - 3) / 2) *
            legendreSym p ((-1) ^ ((k - 1) / 2) * (k : ℤ)) := by
  rw [esymmZeroCount_def, symmSystem_def]
  exact sysZeroCount_esymm_one_two_odd_prime hp2 hk

/-! ### Explicit Product Formulas for $\varphi_{\{2\}}$ and $\varphi_{\{1, 2\}}$ -/

/-- Euler product formula for $\varphi_{\{2\}}(n)$ in $\mathbb{R}$ when $k > 0$. -/
theorem weakTotient_two_eq_mul_prod {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (weakTotient k {2} n : ℝ) =
      (n : ℝ) ^ k * ∏ p ∈ n.primeFactors, (1 - (esymmZeroCount k {2} p : ℝ) / (p : ℝ) ^ k) :=
  cast_weakTotient_eq_mul_prod hk {2} n

/-- Full explicit product formula for $\varphi_{\{2\}}(n)$ when $k > 1$, combining the mod-2
roots-of-unity count and the odd-prime quadric counts. -/
theorem weakTotient_two_explicit {k : ℕ} (hk : 1 < k) (n : ℕ) :
    (weakTotient k {2} n : ℝ) =
      (n : ℝ) ^ k *
        ∏ p ∈ n.primeFactors,
          (1 - (if p = 2 then
              (1 / 4 : ℝ) * ((2 : ℝ) ^ (k + 1) +
                2 * (√2) ^ (k + 1) * Real.cos (Real.pi / 4 - k * Real.pi / 4))
            else if hpP : p.Prime then
              if Even k then
                (p : ℝ) ^ (k - 1) +
                  ((p : ℝ) - 1) * (p : ℝ) ^ ((k - 2) / 2) *
                    (@legendreSym p ⟨hpP⟩ ((-1) ^ (k / 2 + 1) * ((k : ℤ) - 1)) : ℝ)
              else
                (p : ℝ) ^ (k - 1) +
                  ((p : ℝ) - 1) * (p : ℝ) ^ ((k - 1) / 2) *
                    (@legendreSym p ⟨hpP⟩
                      ((-1) ^ ((k - 1) / 2) * (1 - (Nat.gcd (k - 1) p : ℤ))) : ℝ)
            else 0) / (p : ℝ) ^ k) := by
  rw [weakTotient_two_eq_mul_prod (by omega : 0 < k) n]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  by_cases hp2 : p = 2
  · subst hp2
    rw [ite_eq_left rfl, esymmZeroCount_two_two k]
  · have hp_gt : 2 < p := lt_of_le_of_ne hpP.two_le (Ne.symm hp2)
    let _ : Fact p.Prime := ⟨hpP⟩
    have hodd := congrArg (Int.cast : ℤ → ℝ) (esymmZeroCount_two_odd_prime (p := p) hp_gt hk)
    rw [ite_eq_right hp2, dite_eq_left hpP]
    push_cast at hodd
    split_ifs at hodd ⊢ <;> simp only [hodd]

/-- Explicit product formula for $\varphi_{\{2\}}(n)$ when $k > 1$ and $n$ is odd. -/
theorem weakTotient_two_odd {k n : ℕ} (hk : 1 < k) (hn : Odd n) :
    (weakTotient k {2} n : ℝ) =
      (n : ℝ) ^ k *
        ∏ p ∈ n.primeFactors.attach,
          (1 - (if Even k then
              ((p : ℕ) : ℝ) ^ (k - 1) +
                (((p : ℕ) : ℝ) - 1) * ((p : ℕ) : ℝ) ^ ((k - 2) / 2) *
                  (@legendreSym p ⟨Nat.prime_of_mem_primeFactors p.2⟩
                    ((-1) ^ (k / 2 + 1) * ((k : ℤ) - 1)) : ℝ)
            else
              ((p : ℕ) : ℝ) ^ (k - 1) +
                (((p : ℕ) : ℝ) - 1) * ((p : ℕ) : ℝ) ^ ((k - 1) / 2) *
                  (@legendreSym p ⟨Nat.prime_of_mem_primeFactors p.2⟩
                    ((-1) ^ ((k - 1) / 2) * (1 - (Nat.gcd (k - 1) p : ℤ))) : ℝ)) /
            ((p : ℕ) : ℝ) ^ k) := by
  rw [weakTotient_two_eq_mul_prod (by omega : 0 < k) n, ← Finset.prod_attach n.primeFactors]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hpP : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
  have hp2 : (p : ℕ) ≠ 2 := by
    rintro h2
    have hdvd : 2 ∣ n := h2 ▸ Nat.dvd_of_mem_primeFactors p.2
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hdvd)
  have hp_gt : 2 < (p : ℕ) := lt_of_le_of_ne hpP.two_le (Ne.symm hp2)
  let _ : Fact (p : ℕ).Prime := ⟨hpP⟩
  have hodd := congrArg (Int.cast : ℤ → ℝ) (esymmZeroCount_two_odd_prime (p := (p : ℕ)) hp_gt hk)
  push_cast at hodd
  split_ifs at hodd ⊢ <;> simp only [hodd]

/-- Euler product formula for $\varphi_{\{1, 2\}}(n)$ in $\mathbb{R}$ when $k > 0$. -/
theorem weakTotient_one_two_eq_mul_prod {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (weakTotient k {1, 2} n : ℝ) =
      (n : ℝ) ^ k * ∏ p ∈ n.primeFactors, (1 - (esymmZeroCount k {1, 2} p : ℝ) / (p : ℝ) ^ k) :=
  cast_weakTotient_eq_mul_prod hk {1, 2} n

/-- Full explicit product formula for $\varphi_{\{1, 2\}}(n)$ when $k > 1$, combining the mod-2
roots-of-unity count and the odd-prime quadric counts. -/
theorem weakTotient_one_two_explicit {k : ℕ} (hk : 1 < k) (n : ℕ) :
    (weakTotient k {1, 2} n : ℝ) =
      (n : ℝ) ^ k *
        ∏ p ∈ n.primeFactors,
          (1 - (if p = 2 then
              (1 / 4 : ℝ) * ((2 : ℝ) ^ k + 2 * (√2) ^ k * Real.cos (k * Real.pi / 4))
            else if hpP : p.Prime then
              if Even k then
                (p : ℝ) ^ (k - 2) +
                  ((p : ℝ) - 1) * (p : ℝ) ^ ((k - 2) / 2) *
                    (@legendreSym p ⟨hpP⟩ ((-1) ^ (k / 2) * (1 - (Nat.gcd k p : ℤ))) : ℝ)
              else
                (p : ℝ) ^ (k - 2) +
                  ((p : ℝ) - 1) * (p : ℝ) ^ ((k - 3) / 2) *
                    (@legendreSym p ⟨hpP⟩ ((-1) ^ ((k - 1) / 2) * (k : ℤ)) : ℝ)
            else 0) / (p : ℝ) ^ k) := by
  rw [weakTotient_one_two_eq_mul_prod (by omega : 0 < k) n]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  by_cases hp2 : p = 2
  · subst hp2
    rw [ite_eq_left rfl, esymmZeroCount_one_two_two (by omega : 0 < k)]
  · have hp_gt : 2 < p := lt_of_le_of_ne hpP.two_le (Ne.symm hp2)
    let _ : Fact p.Prime := ⟨hpP⟩
    have hodd := congrArg (Int.cast : ℤ → ℝ) (esymmZeroCount_one_two_odd_prime (p := p) hp_gt hk)
    rw [ite_eq_right hp2, dite_eq_left hpP]
    push_cast at hodd
    split_ifs at hodd ⊢ <;> simp only [hodd]

/-- Explicit product formula for $\varphi_{\{1, 2\}}(n)$ when $k > 1$ and $n$ is odd. -/
theorem weakTotient_one_two_odd {k n : ℕ} (hk : 1 < k) (hn : Odd n) :
    (weakTotient k {1, 2} n : ℝ) =
      (n : ℝ) ^ k *
        ∏ p ∈ n.primeFactors.attach,
          (1 - (if Even k then
              ((p : ℕ) : ℝ) ^ (k - 2) +
                (((p : ℕ) : ℝ) - 1) * ((p : ℕ) : ℝ) ^ ((k - 2) / 2) *
                  (@legendreSym p ⟨Nat.prime_of_mem_primeFactors p.2⟩
                    ((-1) ^ (k / 2) * (1 - (Nat.gcd k p : ℤ))) : ℝ)
            else
              ((p : ℕ) : ℝ) ^ (k - 2) +
                (((p : ℕ) : ℝ) - 1) * ((p : ℕ) : ℝ) ^ ((k - 3) / 2) *
                  (@legendreSym p ⟨Nat.prime_of_mem_primeFactors p.2⟩
                    ((-1) ^ ((k - 1) / 2) * (k : ℤ)) : ℝ)) /
            ((p : ℕ) : ℝ) ^ k) := by
  rw [weakTotient_one_two_eq_mul_prod (by omega : 0 < k) n, ← Finset.prod_attach n.primeFactors]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hpP : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
  have hp2 : (p : ℕ) ≠ 2 := by
    rintro h2
    have hdvd : 2 ∣ n := h2 ▸ Nat.dvd_of_mem_primeFactors p.2
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hdvd)
  have hp_gt : 2 < (p : ℕ) := lt_of_le_of_ne hpP.two_le (Ne.symm hp2)
  let _ : Fact (p : ℕ).Prime := ⟨hpP⟩
  have hodd :=
    congrArg (Int.cast : ℤ → ℝ) (esymmZeroCount_one_two_odd_prime (p := (p : ℕ)) hp_gt hk)
  push_cast at hodd
  split_ifs at hodd ⊢ <;> simp only [hodd]

/-! ### Inclusion–Exclusion Recurrence for $J \cup \{k\}$ -/

private lemma esymm_self (k : ℕ) :
    MvPolynomial.esymm (Fin k) ℤ k = ∏ i : Fin k, MvPolynomial.X i := by
  classical
  rw [MvPolynomial.esymm]
  have hpow : (Finset.univ : Finset (Fin k)).powersetCard k = {Finset.univ} := by
    ext t
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.eq_univ_of_card t (by simpa using h), fun h ↦ by simp [h]⟩
  rw [hpow, Finset.sum_singleton]

private lemma esymm_eq_zero_of_lt {m l : ℕ} (hl : m < l) :
    MvPolynomial.esymm (Fin m) ℤ l = 0 := by
  rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simpa using hl), Finset.sum_empty]

private lemma eval₂_esymm_extZero {k p : ℕ} (S : Finset (Fin k))
    (e : {i : Fin k // i ∉ S} ≃ Fin (k - S.card)) (y : Fin (k - S.card) → ZMod p) (l : ℕ) :
    (MvPolynomial.esymm (Fin k) ℤ l).eval₂ (Int.castRingHom (ZMod p))
        (fun i ↦ if hi : i ∈ S then 0 else y (e ⟨i, hi⟩)) =
      (MvPolynomial.esymm (Fin (k - S.card)) ℤ l).eval₂ (Int.castRingHom (ZMod p)) y := by
  classical
  let extZero : Fin k → ZMod p := fun i ↦ if hi : i ∈ S then 0 else y (e ⟨i, hi⟩)
  let f : Fin (k - S.card) ↪ Fin k := ⟨fun r ↦ (e.symm r).1, fun r₁ r₂ h ↦
    e.symm.injective (Subtype.ext h)⟩
  have hmap : (Finset.univ : Finset (Fin (k - S.card))).map f = Sᶜ := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_compl]
    constructor
    · rintro ⟨r, rfl⟩
      exact (e.symm r).2
    · intro hi
      exact ⟨e ⟨i, hi⟩, congrArg Subtype.val (e.symm_apply_apply ⟨i, hi⟩)⟩
  have hval (r : Fin (k - S.card)) : extZero (f r) = y r := by
    have hnot : (e.symm r).1 ∉ S := (e.symm r).2
    change (if hi : (e.symm r).1 ∈ S then 0 else y (e ⟨(e.symm r).1, hi⟩)) = y r
    rw [dite_eq_right hnot]
    exact congrArg y (e.apply_symm_apply r)
  rw [MvPolynomial.esymm, MvPolynomial.esymm, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum]
  simp_rw [MvPolynomial.eval₂_prod, MvPolynomial.eval₂_X]
  have hsub :
      ∑ t ∈ (Finset.univ : Finset (Fin k)).powersetCard l, ∏ i ∈ t, extZero i =
        ∑ t ∈ Sᶜ.powersetCard l, ∏ i ∈ t, extZero i := by
    symm
    refine Finset.sum_subset (Finset.powersetCard_mono (Finset.subset_univ _)) fun t ht hnt ↦ ?_
    have hcard : t.card = l := (Finset.mem_powersetCard.mp ht).2
    have hnsub : ¬ t ⊆ Sᶜ := fun hsub ↦ hnt (Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩)
    obtain ⟨i, hit, hiS⟩ := Finset.not_subset.mp hnsub
    rw [Finset.mem_compl, not_not] at hiS
    have hzero : extZero i = 0 := dite_eq_left hiS
    exact Finset.prod_eq_zero hit hzero
  rw [hsub]
  symm
  refine Finset.sum_bij (fun u _ ↦ u.map f) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
    (fun t ht ↦ ?_) (fun u _ ↦ ?_)
  · obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hu
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · rw [← hmap]
      exact Finset.map_subset_map.mpr (Finset.subset_univ u)
    · rw [Finset.card_map, hcard]
  · exact Finset.map_injective f h
  · obtain ⟨htS, hcard⟩ := Finset.mem_powersetCard.mp ht
    refine ⟨Finset.univ.filter (fun r ↦ f r ∈ t), ?_, ?_⟩
    · have humap : (Finset.univ.filter (fun r ↦ f r ∈ t)).map f = t := by
        ext i
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, hfr, rfl⟩
          exact hfr
        · intro hit
          have hiS : i ∉ S := Finset.mem_compl.mp (htS hit)
          refine ⟨e ⟨i, hiS⟩, ?_, ?_⟩
          · have hfi : f (e ⟨i, hiS⟩) = i := congrArg Subtype.val (e.symm_apply_apply ⟨i, hiS⟩)
            rwa [hfi]
          · exact congrArg Subtype.val (e.symm_apply_apply ⟨i, hiS⟩)
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [← Finset.card_map f, humap, hcard]
    · ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hfr, rfl⟩
        exact hfr
      · intro hit
        have hiS : i ∉ S := Finset.mem_compl.mp (htS hit)
        have hfi : f (e ⟨i, hiS⟩) = i := congrArg Subtype.val (e.symm_apply_apply ⟨i, hiS⟩)
        exact ⟨e ⟨i, hiS⟩, hfi.symm ▸ hit, hfi⟩
  · rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun r _ ↦ (hval r).symm

private lemma card_filter_zero_on_subset (k p : ℕ) [NeZero p] (J : Finset ℕ)
    (hJ : J ⊆ Finset.Icc 1 (k - 1)) (S : Finset (Fin k)) :
    ((Finset.univ : Finset (Fin k → ZMod p)).filter fun x ↦
      (∀ i ∈ S, x i = 0) ∧
      ∀ l ∈ J, (MvPolynomial.esymm (Fin k) ℤ l).eval₂ (Int.castRingHom (ZMod p)) x = 0).card =
      esymmZeroCount (k - S.card) (J \ Finset.Icc (k - S.card + 1) (k - 1)) p := by
  classical
  have hcard_compl : Fintype.card {i : Fin k // i ∉ S} = k - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  let e : {i : Fin k // i ∉ S} ≃ Fin (k - S.card) := Fintype.equivFinOfCardEq hcard_compl
  let extZero : (Fin (k - S.card) → ZMod p) → (Fin k → ZMod p) :=
    fun y i ↦ if hi : i ∈ S then 0 else y (e ⟨i, hi⟩)
  let restrict : (Fin k → ZMod p) → (Fin (k - S.card) → ZMod p) :=
    fun x r ↦ x (e.symm r).1
  have hiff_drop (y : Fin (k - S.card) → ZMod p) :
      (∀ l ∈ J,
          (MvPolynomial.esymm (Fin (k - S.card)) ℤ l).eval₂ (Int.castRingHom (ZMod p)) y = 0) ↔
        ∀ l ∈ J \ Finset.Icc (k - S.card + 1) (k - 1),
          (MvPolynomial.esymm (Fin (k - S.card)) ℤ l).eval₂ (Int.castRingHom (ZMod p)) y = 0 := by
    have hfilt : J.filter (· ≤ k - S.card) = J \ Finset.Icc (k - S.card + 1) (k - 1) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
      constructor
      · rintro ⟨hlJ, hle⟩
        exact ⟨hlJ, fun h ↦ by omega⟩
      · rintro ⟨hlJ, hnot⟩
        have hlIcc := Finset.mem_Icc.mp (hJ hlJ)
        refine ⟨hlJ, ?_⟩
        by_contra hgt
        exact hnot ⟨by omega, hlIcc.2⟩
    rw [← hfilt]
    constructor
    · intro h l hl
      exact h l (Finset.mem_filter.mp hl).1
    · intro h l hl
      by_cases hle : l ≤ k - S.card
      · exact h l (Finset.mem_filter.mpr ⟨hl, hle⟩)
      · rw [esymm_eq_zero_of_lt (by omega : k - S.card < l), MvPolynomial.eval₂_zero]
  rw [esymmZeroCount_eq_card_zmod]
  refine Finset.card_bij (fun x _ ↦ restrict x) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
    (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hx_eq : extZero (restrict x) = x := by
      ext i
      by_cases hi : i ∈ S
      · simp [extZero, hi, hx.1 i hi]
      · simp [extZero, restrict, hi]
    rw [← hiff_drop]
    intro l hl
    rw [← eval₂_esymm_extZero S e (restrict x) l]
    change (MvPolynomial.esymm (Fin k) ℤ l).eval₂ (Int.castRingHom (ZMod p))
      (extZero (restrict x)) = 0
    rw [hx_eq]
    exact hx.2 l hl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    ext i
    by_cases hi : i ∈ S
    · rw [hx₁.1 i hi, hx₂.1 i hi]
    · have hri := congrFun h (e ⟨i, hi⟩)
      simpa [restrict] using hri
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨extZero y, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i hi ↦ dite_eq_left hi, fun l hl ↦ ?_⟩
      rw [eval₂_esymm_extZero S e y l]
      exact (hiff_drop y).mpr hy l hl
    · ext r
      have hnot : (e.symm r).1 ∉ S := (e.symm r).2
      change (if hi : (e.symm r).1 ∈ S then 0 else y (e ⟨(e.symm r).1, hi⟩)) = y r
      rw [dite_eq_right hnot]
      exact congrArg y (e.apply_symm_apply r)

/-- Inclusion–exclusion recurrence for adjoining $e_k$ to a system $\{e_j : j \in J\}$ modulo a
prime $p$:
$N_k(J \cup \{k\}, p) = \sum_{j = 1}^k (-1)^{j + 1} \binom{k}{j}
N_{k - j}(J \setminus \{k - j + 1, \dots, k - 1\}, p)$. -/
theorem esymmZeroCount_insert_self {p : ℕ} (hp : p.Prime) (k : ℕ) (J : Finset ℕ)
    (hJ : J ⊆ Finset.Icc 1 (k - 1)) :
    (esymmZeroCount k (insert k J) p : ℤ) =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℤ) ^ (j + 1) * (k.choose j : ℤ) *
          (esymmZeroCount (k - j) (J \ Finset.Icc (k - j + 1) (k - 1)) p : ℤ) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : esymmZeroCount 0 (insert 0 J) p = 0 := by
      rw [esymmZeroCount_eq_card_zmod]
      have hsub : ((Finset.univ : Finset (Fin 0 → ZMod p)).filter fun x ↦
          ∀ l ∈ insert 0 J,
            (MvPolynomial.esymm (Fin 0) ℤ l).eval₂ (Int.castRingHom (ZMod p)) x = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        have h0 := h 0 (Finset.mem_insert_self 0 J)
        rw [MvPolynomial.esymm_zero, MvPolynomial.eval₂_one] at h0
        exact one_ne_zero h0
      rw [hsub, Finset.card_empty]
    simp [hzero]
  · let B : Fin k → Finset (Fin k → ZMod p) := fun i ↦
      Finset.univ.filter fun x ↦
        x i = 0 ∧ ∀ l ∈ J, (MvPolynomial.esymm (Fin k) ℤ l).eval₂ (Int.castRingHom (ZMod p)) x = 0
    have hunion :
        (Finset.univ : Finset (Fin k)).biUnion B =
          (Finset.univ : Finset (Fin k → ZMod p)).filter fun x ↦
            ∀ l ∈ insert k J,
              (MvPolynomial.esymm (Fin k) ℤ l).eval₂ (Int.castRingHom (ZMod p)) x = 0 := by
      ext x
      simp only [B, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, forall_eq_or_imp]
      constructor
      · rintro ⟨i, hxi, hxJ⟩
        refine ⟨?_, hxJ⟩
        rw [esymm_self, MvPolynomial.eval₂_prod]
        simp only [MvPolynomial.eval₂_X]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hxi
      · rintro ⟨hxk, hxJ⟩
        rw [esymm_self, MvPolynomial.eval₂_prod] at hxk
        simp only [MvPolynomial.eval₂_X] at hxk
        obtain ⟨i, _, hxi⟩ := Finset.prod_eq_zero_iff.mp hxk
        exact ⟨i, hxi, hxJ⟩
    have hie := Finset.inclusion_exclusion_card_biUnion (Finset.univ : Finset (Fin k)) B
    rw [hunion, ← esymmZeroCount_eq_card_zmod] at hie
    have hie' :
        (esymmZeroCount k (insert k J) p : ℤ) =
          ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset with S.Nonempty,
            (-1 : ℤ) ^ (S.card + 1) *
              (esymmZeroCount (k - S.card) (J \ Finset.Icc (k - S.card + 1) (k - 1)) p : ℤ) := by
      rw [hie, ← Finset.sum_attach ((Finset.univ : Finset (Fin k)).powerset.filter Finset.Nonempty)
        (fun S ↦ (-1 : ℤ) ^ (S.card + 1) *
          (esymmZeroCount (k - S.card) (J \ Finset.Icc (k - S.card + 1) (k - 1)) p : ℤ))]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hSne : S.1.Nonempty := (Finset.mem_filter.mp S.2).2
      have hinf : S.1.inf' hSne B =
          (Finset.univ : Finset (Fin k → ZMod p)).filter fun x ↦
            (∀ i ∈ S.1, x i = 0) ∧
            ∀ l ∈ J,
              (MvPolynomial.esymm (Fin k) ℤ l).eval₂ (Int.castRingHom (ZMod p)) x = 0 := by
        ext x
        simp only [Finset.mem_inf', Finset.mem_filter, Finset.mem_univ, true_and, B]
        exact ⟨fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun l hl ↦
          let ⟨i, hi⟩ := hSne; (h i hi).2 l hl⟩,
          fun ⟨h1, h2⟩ i hi ↦ ⟨h1 i hi, h2⟩⟩
      rw [hinf, card_filter_zero_on_subset k p J hJ S.1]
    rw [hie']
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin k)).powerset.filter Finset.Nonempty)
      (t := Finset.Icc 1 k) (g := Finset.card)
      (fun S hS ↦ by
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        exact Finset.mem_Icc.mpr ⟨hS.2.card_pos,
          (Finset.card_le_univ S).trans_eq (Fintype.card_fin k)⟩)
      (fun S ↦ (-1 : ℤ) ^ (S.card + 1) *
        (esymmZeroCount (k - S.card) (J \ Finset.Icc (k - S.card + 1) (k - 1)) p : ℤ))
    rw [← hfib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hpow_eq :
        ((Finset.univ : Finset (Fin k)).powerset.filter Finset.Nonempty).filter
            (fun S ↦ S.card = j) =
          (Finset.univ : Finset (Fin k)).powersetCard j := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨_, hcard⟩
        exact hcard
      · intro hcard
        exact ⟨Finset.card_pos.mp (by omega), hcard⟩
    rw [hpow_eq]
    have hconst :
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
            (-1 : ℤ) ^ (S.card + 1) *
              (esymmZeroCount (k - S.card) (J \ Finset.Icc (k - S.card + 1) (k - 1)) p : ℤ) =
          ∑ _S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
            (-1 : ℤ) ^ (j + 1) *
              (esymmZeroCount (k - j) (J \ Finset.Icc (k - j + 1) (k - 1)) p : ℤ) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring

/-! ### Corollaries for $\{2, k\}$ and $\{1, 2, k\}$ and Explicit Products -/

private lemma esymmZeroCount_empty_nat (k r : ℕ) (hr : r ≠ 0) :
    esymmZeroCount k ∅ r = r ^ k := by
  rw [esymmZeroCount_def, symmSystem_empty, PaperLib.MvPolynomial.sysZeroCount_empty hr,
    Fintype.card_fin]

private lemma esymmZeroCount_one_singleton_one (r : ℕ) (hr : r ≠ 0) :
    esymmZeroCount 1 {1} r = 1 := by
  have : NeZero r := ⟨hr⟩
  rw [esymmZeroCount_eq_card_zmod]
  have hsub : ((Finset.univ : Finset (Fin 1 → ZMod r)).filter fun x ↦
      ∀ l ∈ ({1} : Finset ℕ),
        (MvPolynomial.esymm (Fin 1) ℤ l).eval₂ (Int.castRingHom (ZMod r)) x = 0) =
      {fun _ ↦ 0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, forall_eq, true_and,
      MvPolynomial.esymm_one, MvPolynomial.eval₂_X, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    constructor
    · intro hx
      ext i
      rw [Fin.eq_zero i, hx]
    · intro hx
      subst hx
      rfl
  rw [hsub, Finset.card_singleton]

private lemma sum_Icc_split_two {k : ℕ} (hk : 2 < k) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.Icc 1 k, f j =
      (∑ j ∈ Finset.Icc 1 (k - 2), f j) + f (k - 1) + f k := by
  have h1 : k = (k - 1) + 1 := by omega
  have h2 : k - 1 = (k - 2) + 1 := by omega
  conv_lhs => rw [h1]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (k - 1) + 1)]
  conv_lhs => arg 1; rw [h2]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (k - 2) + 1)]
  rw [← h1, ← h2]

/-- Recurrence for $N_k(\{2, k\}, p)$ when $p$ is prime and $k > 2$:
$N_k(\{2, k\}, p) = \sum_{j = 1}^{k - 2} (-1)^{j + 1} \binom{k}{j} N_{k - j}(\{2\}, p) +
(-1)^k (k p - 1)$. -/
theorem esymmZeroCount_two_k_odd_prime {p k : ℕ} (hp : p.Prime) (hk : 2 < k) :
    (esymmZeroCount k {2, k} p : ℤ) =
      ∑ j ∈ Finset.Icc 1 (k - 2),
        (-1 : ℤ) ^ (j + 1) * (k.choose j : ℤ) * (esymmZeroCount (k - j) {2} p : ℤ) +
        (-1 : ℤ) ^ k * ((k : ℤ) * (p : ℤ) - 1) := by
  have hJ : ({2} : Finset ℕ) ⊆ Finset.Icc 1 (k - 1) := by
    intro l hl
    rw [Finset.mem_singleton.mp hl, Finset.mem_Icc]
    omega
  have hrec := esymmZeroCount_insert_self hp k {2} hJ
  have hset : insert k ({2} : Finset ℕ) = {2, k} := Finset.insert_comm k 2 ∅
  rw [hset] at hrec
  rw [hrec, sum_Icc_split_two hk]
  have hmain :
      ∑ j ∈ Finset.Icc 1 (k - 2),
        (-1 : ℤ) ^ (j + 1) * (k.choose j : ℤ) *
          (esymmZeroCount (k - j) ({2} \ Finset.Icc (k - j + 1) (k - 1)) p : ℤ) =
      ∑ j ∈ Finset.Icc 1 (k - 2),
        (-1 : ℤ) ^ (j + 1) * (k.choose j : ℤ) * (esymmZeroCount (k - j) {2} p : ℤ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k - 2 := (Finset.mem_Icc.mp hj).2
    have hsdiff : ({2} : Finset ℕ) \ Finset.Icc (k - j + 1) (k - 1) = {2} := by
      ext l
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_Icc]
      constructor
      · exact fun h ↦ h.1
      · intro hl
        subst hl
        refine ⟨rfl, fun h ↦ by omega⟩
    rw [hsdiff]
  have hsdiff1 : ({2} : Finset ℕ) \ Finset.Icc (k - (k - 1) + 1) (k - 1) = ∅ := by
    ext l
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_Icc, Finset.notMem_empty,
      iff_false, not_and]
    intro hl
    subst hl
    omega
  have hsdiff0 : ({2} : Finset ℕ) \ Finset.Icc (k - k + 1) (k - 1) = ∅ := by
    ext l
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_Icc, Finset.notMem_empty,
      iff_false, not_and]
    intro hl
    subst hl
    omega
  have hterm1 :
      (-1 : ℤ) ^ (k - 1 + 1) * (k.choose (k - 1) : ℤ) *
          (esymmZeroCount (k - (k - 1)) ({2} \ Finset.Icc (k - (k - 1) + 1) (k - 1)) p : ℤ) =
        (-1 : ℤ) ^ k * (k : ℤ) * (p : ℤ) := by
    have hk1 : k - 1 + 1 = k := by omega
    have hsub1 : k - (k - 1) = 1 := by omega
    have hch : k.choose (k - 1) = k :=
      (Nat.choose_symm (by omega : 1 ≤ k)).trans (Nat.choose_one_right k)
    rw [hsdiff1, hsub1, esymmZeroCount_empty_nat 1 p hp.ne_zero, pow_one, hk1, hch]
  have hterm0 :
      (-1 : ℤ) ^ (k + 1) * (k.choose k : ℤ) *
          (esymmZeroCount (k - k) ({2} \ Finset.Icc (k - k + 1) (k - 1)) p : ℤ) =
        -((-1 : ℤ) ^ k) := by
    rw [hsdiff0, Nat.sub_self, esymmZeroCount_empty_nat 0 p hp.ne_zero, pow_zero, Nat.choose_self,
      Nat.cast_one, mul_one, pow_succ]
    ring
  rw [hmain, hterm1, hterm0]
  ring

/-- Recurrence for $N_k(\{1, 2, k\}, p)$ when $p$ is prime and $k > 2$:
$N_k(\{1, 2, k\}, p) = \sum_{j = 1}^{k - 2} (-1)^{j + 1} \binom{k}{j} N_{k - j}(\{1, 2\}, p) +
(-1)^k (k - 1)$. -/
theorem esymmZeroCount_one_two_k_odd_prime {p k : ℕ} (hp : p.Prime) (hk : 2 < k) :
    (esymmZeroCount k {1, 2, k} p : ℤ) =
      ∑ j ∈ Finset.Icc 1 (k - 2),
        (-1 : ℤ) ^ (j + 1) * (k.choose j : ℤ) * (esymmZeroCount (k - j) {1, 2} p : ℤ) +
        (-1 : ℤ) ^ k * ((k : ℤ) - 1) := by
  have hJ : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (k - 1) := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl2
    · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    · rw [Finset.mem_singleton.mp hl2, Finset.mem_Icc]
      omega
  have hrec := esymmZeroCount_insert_self hp k {1, 2} hJ
  have hset : insert k ({1, 2} : Finset ℕ) = {1, 2, k} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hset] at hrec
  rw [hrec, sum_Icc_split_two hk]
  have hmain :
      ∑ j ∈ Finset.Icc 1 (k - 2),
        (-1 : ℤ) ^ (j + 1) * (k.choose j : ℤ) *
          (esymmZeroCount (k - j) ({1, 2} \ Finset.Icc (k - j + 1) (k - 1)) p : ℤ) =
      ∑ j ∈ Finset.Icc 1 (k - 2),
        (-1 : ℤ) ^ (j + 1) * (k.choose j : ℤ) * (esymmZeroCount (k - j) {1, 2} p : ℤ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k - 2 := (Finset.mem_Icc.mp hj).2
    have hsdiff : ({1, 2} : Finset ℕ) \ Finset.Icc (k - j + 1) (k - 1) = {1, 2} := by
      ext l
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
      constructor
      · exact fun h ↦ h.1
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, fun h ↦ by omega⟩
        · exact ⟨Or.inr rfl, fun h ↦ by omega⟩
    rw [hsdiff]
  have hsdiff1 : ({1, 2} : Finset ℕ) \ Finset.Icc (k - (k - 1) + 1) (k - 1) = {1} := by
    ext l
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    constructor
    · rintro ⟨rfl | rfl, hnot⟩
      · rfl
      · exfalso; exact hnot ⟨by omega, by omega⟩
    · intro hl
      subst hl
      exact ⟨Or.inl rfl, fun h ↦ by omega⟩
  have hsdiff0 : ({1, 2} : Finset ℕ) \ Finset.Icc (k - k + 1) (k - 1) = ∅ := by
    ext l
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl) <;> omega
  have hterm1 :
      (-1 : ℤ) ^ (k - 1 + 1) * (k.choose (k - 1) : ℤ) *
          (esymmZeroCount (k - (k - 1)) ({1, 2} \ Finset.Icc (k - (k - 1) + 1) (k - 1)) p : ℤ) =
        (-1 : ℤ) ^ k * (k : ℤ) := by
    have hk1 : k - 1 + 1 = k := by omega
    have hsub1 : k - (k - 1) = 1 := by omega
    have hch : k.choose (k - 1) = k :=
      (Nat.choose_symm (by omega : 1 ≤ k)).trans (Nat.choose_one_right k)
    rw [hsdiff1, hsub1, esymmZeroCount_one_singleton_one p hp.ne_zero, Nat.cast_one, mul_one,
      hk1, hch]
  have hterm0 :
      (-1 : ℤ) ^ (k + 1) * (k.choose k : ℤ) *
          (esymmZeroCount (k - k) ({1, 2} \ Finset.Icc (k - k + 1) (k - 1)) p : ℤ) =
        -((-1 : ℤ) ^ k) := by
    rw [hsdiff0, Nat.sub_self, esymmZeroCount_empty_nat 0 p hp.ne_zero, pow_zero, Nat.choose_self,
      Nat.cast_one, mul_one, pow_succ]
    ring
  rw [hmain, hterm1, hterm0]
  ring

/-- Euler product formula for $\varphi_{\{2, k\}}(n)$ in $\mathbb{R}$ when $k > 0$. -/
theorem weakTotient_two_k_eq_mul_prod {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (weakTotient k {2, k} n : ℝ) =
      (n : ℝ) ^ k * ∏ p ∈ n.primeFactors, (1 - (esymmZeroCount k {2, k} p : ℝ) / (p : ℝ) ^ k) :=
  cast_weakTotient_eq_mul_prod hk {2, k} n

/-- Explicit Euler product formula for $\varphi_{\{2, k\}}(n)$ when $k > 2$, separating the
corrected mod-2 formula at $p = 2$ and the inclusion–exclusion recurrence at odd primes $p > 2$. -/
theorem weakTotient_two_k_explicit {k : ℕ} (hk : 2 < k) (n : ℕ) :
    (weakTotient k {2, k} n : ℝ) =
      (n : ℝ) ^ k *
        ∏ p ∈ n.primeFactors,
          (1 - (if p = 2 then
              (1 / 4 : ℝ) * ((2 : ℝ) ^ (k + 1) +
                2 * (√2) ^ (k + 1) * Real.cos (Real.pi / 4 - k * Real.pi / 4)) -
                if k % 4 = 0 ∨ k % 4 = 1 then (1 : ℝ) else 0
            else
              (∑ j ∈ Finset.Icc 1 (k - 2),
                (-1 : ℝ) ^ (j + 1) * (k.choose j : ℝ) * (esymmZeroCount (k - j) {2} p : ℝ)) +
                (-1 : ℝ) ^ k * ((k : ℝ) * (p : ℝ) - 1)) / (p : ℝ) ^ k) := by
  rw [weakTotient_two_k_eq_mul_prod (by omega : 0 < k) n]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  by_cases hp2 : p = 2
  · subst hp2
    rw [ite_eq_left rfl]
    have h2 := esymmZeroCount_two_k_two k
    split_ifs at h2 ⊢ <;> simp only [h2]
  · have hodd := congrArg (Int.cast : ℤ → ℝ) (esymmZeroCount_two_k_odd_prime hpP hk)
    rw [ite_eq_right hp2]
    push_cast at hodd
    rw [hodd]

/-- Euler product formula for $\varphi_{\{1, 2, k\}}(n)$ in $\mathbb{R}$ when $k > 0$. -/
theorem weakTotient_one_two_k_eq_mul_prod {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (weakTotient k {1, 2, k} n : ℝ) =
      (n : ℝ) ^ k *
        ∏ p ∈ n.primeFactors, (1 - (esymmZeroCount k {1, 2, k} p : ℝ) / (p : ℝ) ^ k) :=
  cast_weakTotient_eq_mul_prod hk {1, 2, k} n

/-- Explicit Euler product formula for $\varphi_{\{1, 2, k\}}(n)$ when $k > 2$, separating the
corrected mod-2 formula at $p = 2$ and the inclusion–exclusion recurrence at odd primes $p > 2$. -/
theorem weakTotient_one_two_k_explicit {k : ℕ} (hk : 2 < k) (n : ℕ) :
    (weakTotient k {1, 2, k} n : ℝ) =
      (n : ℝ) ^ k *
        ∏ p ∈ n.primeFactors,
          (1 - (if p = 2 then
              (1 / 4 : ℝ) * ((2 : ℝ) ^ k + 2 * (√2) ^ k * Real.cos (k * Real.pi / 4)) -
                if k % 4 = 0 then (1 : ℝ) else 0
            else
              (∑ j ∈ Finset.Icc 1 (k - 2),
                (-1 : ℝ) ^ (j + 1) * (k.choose j : ℝ) * (esymmZeroCount (k - j) {1, 2} p : ℝ)) +
                (-1 : ℝ) ^ k * ((k : ℝ) - 1)) / (p : ℝ) ^ k) := by
  rw [weakTotient_one_two_k_eq_mul_prod (by omega : 0 < k) n]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  by_cases hp2 : p = 2
  · subst hp2
    rw [ite_eq_left rfl]
    have h2 := esymmZeroCount_one_two_k_two (by omega : 0 < k)
    split_ifs at h2 ⊢ <;> simp only [h2]
  · have hodd := congrArg (Int.cast : ℤ → ℝ) (esymmZeroCount_one_two_k_odd_prime hpP hk)
    rw [ite_eq_right hp2]
    push_cast at hodd
    rw [hodd]

/-! ### Explicit Counterexamples for the Mod-2 Corollary Errata -/

/-- Counterexample at $k = 3, p = 2$ (satisfying $k > 2$) showing that $N_3(\{2, 3\}, 2) = 4$
whereas the unguarded formula subtracting $1$ gives $3$. -/
theorem erratum_two_k_mod_two_counterexample :
    (esymmZeroCount 3 {2, 3} 2 : ℝ) = 4 ∧
      (1 / 4 : ℝ) * ((2 : ℝ) ^ (3 + 1) +
        2 * (√2) ^ (3 + 1) * Real.cos (Real.pi / 4 - 3 * Real.pi / 4)) - 1 = 3 ∧
      (esymmZeroCount 3 {2, 3} 2 : ℝ) ≠
        (1 / 4 : ℝ) * ((2 : ℝ) ^ (3 + 1) +
          2 * (√2) ^ (3 + 1) * Real.cos (Real.pi / 4 - 3 * Real.pi / 4)) - 1 := by
  have hcos : Real.cos (Real.pi / 4 - 3 * Real.pi / 4) = 0 := by
    rw [show Real.pi / 4 - 3 * Real.pi / 4 = -(Real.pi / 2) by ring, Real.cos_neg,
      Real.cos_pi_div_two]
  have hact : (esymmZeroCount 3 {2, 3} 2 : ℝ) = 4 := by
    have h := esymmZeroCount_two_k_two 3
    have hmod : ¬ (3 % 4 = 0 ∨ 3 % 4 = 1) := by decide
    rw [ite_eq_right hmod] at h
    push_cast at h
    rw [h, hcos]
    norm_num
  have hclaim :
      (1 / 4 : ℝ) * ((2 : ℝ) ^ (3 + 1) +
        2 * (√2) ^ (3 + 1) * Real.cos (Real.pi / 4 - 3 * Real.pi / 4)) - 1 = 3 := by
    rw [hcos]
    norm_num
  refine ⟨hact, hclaim, ?_⟩
  rw [hact, hclaim]
  norm_num

/-- Counterexample at $k = 3, p = 2$ (satisfying $k > 2$) showing that $N_3(\{1, 2, 3\}, 2) = 1$
whereas the unguarded formula subtracting $1$ gives $0$. -/
theorem erratum_one_two_k_mod_two_counterexample :
    (esymmZeroCount 3 {1, 2, 3} 2 : ℝ) = 1 ∧
      (1 / 4 : ℝ) * ((2 : ℝ) ^ 3 + 2 * (√2) ^ 3 * Real.cos (3 * Real.pi / 4)) - 1 = 0 ∧
      (esymmZeroCount 3 {1, 2, 3} 2 : ℝ) ≠
        (1 / 4 : ℝ) * ((2 : ℝ) ^ 3 + 2 * (√2) ^ 3 * Real.cos (3 * Real.pi / 4)) - 1 := by
  have hcos : Real.cos (3 * Real.pi / 4) = -(√2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hsqrt : (√2 : ℝ) ^ 3 * (-(√2 / 2)) = -2 := by
    have hsq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc
      (√2 : ℝ) ^ 3 * (-(√2 / 2)) = -((√2 * √2) * (√2 * √2) / 2) := by ring
      _ = -(2 * 2 / 2) := by rw [hsq]
      _ = -2 := by norm_num
  have hact : (esymmZeroCount 3 {1, 2, 3} 2 : ℝ) = 1 := by
    have h := esymmZeroCount_one_two_k_two (by decide : 0 < 3)
    have hmod : 3 % 4 ≠ 0 := by decide
    rw [ite_eq_right hmod] at h
    push_cast at h
    rw [h, hcos]
    linarith [hsqrt]
  have hclaim :
      (1 / 4 : ℝ) * ((2 : ℝ) ^ 3 + 2 * (√2) ^ 3 * Real.cos (3 * Real.pi / 4)) - 1 = 0 := by
    rw [hcos]
    linarith [hsqrt]
  refine ⟨hact, hclaim, ?_⟩
  rw [hact, hclaim]
  norm_num

end Papers.arxiv_2511_19502
