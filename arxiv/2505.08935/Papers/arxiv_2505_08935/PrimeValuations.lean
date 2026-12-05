module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max A. Alekseyev, Tewodros Amdeberhan,
   Jeffrey Shallit, Ingrid Vukusic, "On the $p$-adic valuations of values of Legendre
   polynomials", arXiv:2505.08935, https://arxiv.org/abs/2505.08935, DOI:
   https://doi.org/10.1007/s40993-026-00743-0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08935.RodriguesValuations

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit `p`-adic Valuations of Legendre Polynomials at Rationals and Primes

This module proves the explicit valuation theorems of Alekseyev–Amdeberhan–Shallit–Vukusic
(*On the $p$-adic valuations of values of Legendre polynomials*, `arXiv:2505.08935`):

- non-vanishing of `P_n(r)` at `r ≥ 1` and in particular at every prime `p`
  (`legendre_eval_prime_ne_zero`);
- Theorem 3: general rational-point valuation formula in both its
  four-branch piecewise form and unified `(n mod 2) ν_p(r(n + 1))` form;
- Theorem 4: explicit odd-prime formulas expressing
  `ν_p(P_n(p))` both via central binomials and via the base-`p` digit sums
  `(2 s_p(⌊n/2⌋) - s_p(n) + (n mod 2) p) / (p - 1)`;
- Theorem 5: explicit `2`-adic formula
  `ν_2(P_n(2)) = (n mod 2) - ν_2(n!)`.

## Main declarations

- `Papers.arxiv_2505_08935.legendre_eval_pos_of_one_le`,
  `Papers.arxiv_2505_08935.legendre_eval_prime_ne_zero`,
  `Papers.arxiv_2505_08935.padicValTop_legendre_eval_prime`.
- `Papers.arxiv_2505_08935.padicValTop_legendre_eval_piecewise`,
  `Papers.arxiv_2505_08935.padicValTop_legendre_eval_eq`,
  `Papers.arxiv_2505_08935.padicValTop_legendre_eval_eq_unified`,
  `Papers.arxiv_2505_08935.padicValRat_legendre_eval_eq`.
- `Papers.arxiv_2505_08935.padicValRat_legendre_eval_even_prime`,
  `Papers.arxiv_2505_08935.padicValRat_legendre_eval_odd_prime`,
  `Papers.arxiv_2505_08935.padicValRat_legendre_eval_prime_eq_digits`,
  `Papers.arxiv_2505_08935.sub_one_mul_padicValRat_legendre_eval_prime`.
- `Papers.arxiv_2505_08935.padicValRat_legendre_eval_two`,
  `Papers.arxiv_2505_08935.padicValTop_legendre_eval_two`.

## Source correspondence

- `legendre.tex`:
  - Section 3: `\label{thm:vp-Legendre_r}`,
    `\label{thm:vp-Legendre_explicit_p2}`.
  - Section 5: proof of Theorems 3–5.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_08935

open Polynomial PaperLib
open scoped Nat

/-! ### Main Valuation Theorems (Theorems 3, 4, and 5) -/

section MainTheorems

/-- For every `r ≥ 1` and `n : ℕ`, `P_n(r) ≥ 1 > 0`. -/
theorem legendre_eval_pos_of_one_le (n : ℕ) {r : ℚ} (hr : 1 ≤ r) :
    1 ≤ (Polynomial.legendre n).eval r := by
  rw [Polynomial.legendre_eval_eq_sum_choose_mul]
  have hk0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hnonneg : ∀ k ∈ Finset.range (n + 1),
      0 ≤ (n.choose k : ℚ) * ((n + k).choose k : ℚ) * ((r - 1) / 2) ^ k := by
    intro k _
    have h0 : 0 ≤ (r - 1) / 2 := by linarith
    positivity
  calc
    (1 : ℚ) = (n.choose 0 : ℚ) * ((n + 0).choose 0 : ℚ) * ((r - 1) / 2) ^ 0 := by norm_num
    _ ≤ ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) * ((n + k).choose k : ℚ) * ((r - 1) / 2) ^ k :=
      Finset.single_le_sum hnonneg hk0

/-- For every prime `p` and `n : ℕ`, the rational value `P_n(p)` is nonzero. -/
theorem legendre_eval_prime_ne_zero {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Polynomial.legendre n).eval (p : ℚ) ≠ 0 := by
  have h1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
  exact (lt_of_lt_of_le zero_lt_one (legendre_eval_pos_of_one_le n h1)).ne'

/-- At a prime `p`, the extended `p`-adic valuation `padicValTop p (P_n(p))` coincides with
`(padicValRat p (P_n(p)) : WithTop ℤ)`. -/
theorem padicValTop_legendre_eval_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValTop p ((Polynomial.legendre n).eval (p : ℚ)) =
      (padicValRat p ((Polynomial.legendre n).eval (p : ℚ)) : WithTop ℤ) :=
  padicValTop_of_ne_zero p (legendre_eval_prime_ne_zero hp n)

/-- Extended `p`-adic valuation of `P_n(r)` in piecewise form for any prime `p` and rational
`r` with `ν_p(r) ≥ 1` (including `r = 0`, where `ν_p(0) = ⊤`):
- if `n` is even and `p ≥ 3`, `ν_p(P_n(r)) = ν_p(C(n, n/2))`;
- if `n` is odd and `p ≥ 3`, `ν_p(P_n(r)) = ν_p(C(n - 1, (n - 1)/2)) + ν_p(r) + ν_p(n)`;
- if `n` is even and `p = 2`, `ν_2(P_n(r)) = ν_2(C(n, n/2)) - n`;
- if `n` is odd and `p = 2`, `ν_2(P_n(r)) = ν_2(C(n - 1, (n - 1)/2)) + ν_2(r) + 1 - n`. -/
theorem padicValTop_legendre_eval_piecewise {p : ℕ} (hp : p.Prime) {r : ℚ}
    (hr : 1 ≤ padicValTop p r) (n : ℕ) :
    padicValTop p ((Polynomial.legendre n).eval r) =
      if Even n then
        if 3 ≤ p then (multiplicity p (n.choose (n / 2)) : WithTop ℤ)
        else ((multiplicity 2 (n.choose (n / 2)) : ℤ) - (n : ℤ) : WithTop ℤ)
      else
        if 3 ≤ p then
          (multiplicity p ((n - 1).choose ((n - 1) / 2)) : WithTop ℤ) +
            padicValTop p r + (multiplicity p n : WithTop ℤ)
        else
          (multiplicity 2 ((n - 1).choose ((n - 1) / 2)) : WithTop ℤ) +
            padicValTop 2 r + ((1 - (n : ℤ) : ℤ) : WithTop ℤ) := by
  have hdiv :
      (Polynomial.legendre n).eval r = (rodriguesLegendreQ n).eval r / 2 ^ n := by
    rw [rodriguesLegendreQ_eval, mul_div_cancel_left₀ _ (by positivity)]
  rw [hdiv, padicValTop_div_two_pow hp]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : Even (m + m) := ⟨m, rfl⟩
    rw [show m + m = 2 * m by omega] at hm ⊢
    rw [show 2 * m / 2 = m by omega, padicValTop_rodriguesLegendreQ_even hp hr m]
    by_cases hp3 : 3 ≤ p
    · have hp2 : p ≠ 2 := by omega
      simp only [hm, hp3, hp2, ↓reduceIte, add_zero]
    · have hp2 : p = 2 := by have := hp.two_le; omega
      subst hp2
      simp only [hm, hp3, ↓reduceIte]
      rw [sub_eq_add_neg]
      simp only [WithTop.coe_natCast]
  · have hno : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    rw [show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m / 2 = m by omega]
    by_cases hp3 : 3 ≤ p
    · have hp2 : p ≠ 2 := by omega
      simp only [hno, hp3, hp2, ↓reduceIte, add_zero]
      rw [padicValTop_rodriguesLegendreQ_odd_of_three_le hp hp3 hr m]
      abel
    · have hp2 : p = 2 := by have := hp.two_le; omega
      subst hp2
      simp only [hno, hp3, ↓reduceIte]
      rw [padicValTop_rodriguesLegendreQ_odd_two hr m,
        WithTop.LinearOrderedAddCommGroup.coe_sub, sub_eq_add_neg, WithTop.coe_one]
      simp only [WithTop.coe_natCast]
      ac_rfl

/-- Unified extended `p`-adic valuation formula for `P_n(r)` when `ν_p(r) ≥ 1`:
`ν_p(P_n(r)) = ν_p(C(n, ⌊n/2⌋) / 2^n) + (n mod 2) • ν_p(r * (n + 1))`. -/
theorem padicValTop_legendre_eval_eq {p : ℕ} (hp : p.Prime) {r : ℚ}
    (hr : 1 ≤ padicValTop p r) (n : ℕ) :
    padicValTop p ((Polynomial.legendre n).eval r) =
      (padicValRat p ((n.choose (n / 2) : ℚ) / 2 ^ n) : WithTop ℤ) +
        (n % 2) • padicValTop p (r * (n + 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpiece := padicValTop_legendre_eval_piecewise hp hr n
  have hn_ne : n.choose (n / 2) ≠ 0 := Nat.choose_ne_zero (Nat.div_le_self n 2)
  have hq_ne : (n.choose (n / 2) : ℚ) / 2 ^ n ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hn_ne) (by positivity)
  have hbase :
      (padicValRat p ((n.choose (n / 2) : ℚ) / 2 ^ n) : WithTop ℤ) =
        (multiplicity p (n.choose (n / 2)) : WithTop ℤ) +
          if p = 2 then (-(n : ℤ) : WithTop ℤ) else 0 := by
    rw [← padicValTop_of_ne_zero p hq_ne, padicValTop_div_two_pow hp,
      padicValTop_natCast_of_ne_zero p hn_ne]
  rw [hbase]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : Even (m + m) := ⟨m, rfl⟩
    have hmod : (m + m) % 2 = 0 := by omega
    rw [hmod, zero_smul, add_zero, hpiece]
    by_cases hp3 : 3 ≤ p
    · have hp2 : p ≠ 2 := by omega
      simp only [hm, hp3, hp2, ↓reduceIte, add_zero]
    · have hp2 : p = 2 := by have := hp.two_le; omega
      subst hp2
      simp only [hm, hp3, ↓reduceIte]
      rw [sub_eq_add_neg]
      simp only [WithTop.coe_natCast]
  · have hno : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    have hdiv2 : (2 * m + 1) / 2 = m := by omega
    have hnp1 :
        padicValTop p (r * ((2 * m + 1 : ℕ) + 1 : ℚ)) =
          padicValTop p r + (multiplicity p (2 * m + 2) : WithTop ℤ) := by
      rw [show ((2 * m + 1 : ℕ) + 1 : ℚ) = ((2 * m + 2 : ℕ) : ℚ) by push_cast; ring,
        padicValTop_mul hp, padicValTop_natCast_of_ne_zero p (by omega)]
    rw [hmod, one_smul, hpiece, show 2 * m + 1 - 1 = 2 * m by omega,
      show 2 * m / 2 = m by omega, hdiv2, hnp1]
    have hbin_nat := multiplicity_two_mul_add_one_add_choose_eq p m hp
    by_cases hp3 : 3 ≤ p
    · have hp2 : p ≠ 2 := by omega
      have hndvd2 : ¬ p ∣ 2 := fun hd ↦
        hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
      have hm2 : multiplicity p (2 * m + 2) = multiplicity p (m + 1) := by
        rw [show 2 * m + 2 = 2 * (m + 1) by omega, Nat.multiplicity_mul two_ne_zero (by omega),
          multiplicity_eq_zero_of_not_dvd hndvd2, zero_add]
      have htop_eq :
          (multiplicity p ((2 * m).choose m) : WithTop ℤ) +
              (multiplicity p (2 * m + 1) : WithTop ℤ) =
            (multiplicity p ((2 * m + 1).choose m) : WithTop ℤ) +
              (multiplicity p (2 * m + 2) : WithTop ℤ) := by
        have hnat :
            multiplicity p ((2 * m).choose m) + multiplicity p (2 * m + 1) =
              multiplicity p ((2 * m + 1).choose m) + multiplicity p (2 * m + 2) := by
          rw [hm2]
          omega
        exact_mod_cast hnat
      simp only [hno, hp3, hp2, ↓reduceIte, add_zero]
      calc
        (multiplicity p ((2 * m).choose m) : WithTop ℤ) + padicValTop p r +
            (multiplicity p (2 * m + 1) : WithTop ℤ)
          = padicValTop p r + ((multiplicity p ((2 * m).choose m) : WithTop ℤ) +
              (multiplicity p (2 * m + 1) : WithTop ℤ)) := by abel
        _ = padicValTop p r + ((multiplicity p ((2 * m + 1).choose m) : WithTop ℤ) +
              (multiplicity p (2 * m + 2) : WithTop ℤ)) := by rw [htop_eq]
        _ = (multiplicity p ((2 * m + 1).choose m) : WithTop ℤ) +
              (padicValTop p r + (multiplicity p (2 * m + 2) : WithTop ℤ)) := by abel
    · have hp2 : p = 2 := by have := hp.two_le; omega
      subst hp2
      have h2m1_0 : multiplicity 2 (2 * m + 1) = 0 :=
        multiplicity_eq_zero_of_not_dvd (by omega)
      have hm2 : multiplicity 2 (2 * m + 2) = multiplicity 2 (m + 1) + 1 := by
        rw [show 2 * m + 2 = 2 * (m + 1) by omega, Nat.multiplicity_mul two_ne_zero (by omega),
          Nat.Prime.multiplicity_self]
        omega
      have htop_eq :
          (multiplicity 2 ((2 * m).choose m) : WithTop ℤ) + 1 =
            (multiplicity 2 ((2 * m + 1).choose m) : WithTop ℤ) +
              (multiplicity 2 (2 * m + 2) : WithTop ℤ) := by
        have hnat :
            multiplicity 2 ((2 * m).choose m) + 1 =
              multiplicity 2 ((2 * m + 1).choose m) + multiplicity 2 (2 * m + 2) := by
          rw [h2m1_0, zero_add] at hbin_nat
          omega
        exact_mod_cast hnat
      simp only [hno, hp3, ↓reduceIte]
      rw [WithTop.LinearOrderedAddCommGroup.coe_sub, sub_eq_add_neg, WithTop.coe_one]
      simp only [WithTop.coe_natCast]
      calc
        (multiplicity 2 ((2 * m).choose m) : WithTop ℤ) + padicValTop 2 r +
            (1 + -((2 * m + 1 : ℕ) : WithTop ℤ))
          = padicValTop 2 r + -((2 * m + 1 : ℕ) : WithTop ℤ) +
              ((multiplicity 2 ((2 * m).choose m) : WithTop ℤ) + 1) := by ac_rfl
        _ = padicValTop 2 r + -((2 * m + 1 : ℕ) : WithTop ℤ) +
              ((multiplicity 2 ((2 * m + 1).choose m) : WithTop ℤ) +
                (multiplicity 2 (2 * m + 2) : WithTop ℤ)) := by rw [htop_eq]
        _ = (multiplicity 2 ((2 * m + 1).choose m) : WithTop ℤ) +
              -((2 * m + 1 : ℕ) : WithTop ℤ) +
              (padicValTop 2 r + (multiplicity 2 (2 * m + 2) : WithTop ℤ)) := by ac_rfl

/-- Unified extended `p`-adic valuation formula for `P_n(r)` written purely with `padicValTop`:
`ν_p(P_n(r)) = ν_p((1 / 2^n) * C(n, ⌊n/2⌋)) + (n mod 2) • ν_p(r * (n + 1))`. -/
theorem padicValTop_legendre_eval_eq_unified {p : ℕ} (hp : p.Prime) {r : ℚ}
    (hr : 1 ≤ padicValTop p r) (n : ℕ) :
    padicValTop p ((Polynomial.legendre n).eval r) =
      padicValTop p ((1 / 2 ^ n : ℚ) * (n.choose (n / 2) : ℚ)) +
        (n % 2) • padicValTop p (r * (n + 1)) := by
  have hne : (n.choose (n / 2) : ℚ) / 2 ^ n ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (Nat.div_le_self n 2))) (by positivity)
  rw [padicValTop_legendre_eval_eq hp hr n,
    show (1 / 2 ^ n : ℚ) * (n.choose (n / 2) : ℚ) = (n.choose (n / 2) : ℚ) / 2 ^ n by ring,
    padicValTop_of_ne_zero p hne]

/-- Rational `padicValRat` valuation of `P_n(r)` for any prime `p`, nonzero rational `r ≠ 0`
with `ν_p(r) ≥ 1`, and `n : ℕ`. -/
theorem padicValRat_legendre_eval_eq {p : ℕ} (hp : p.Prime) {r : ℚ} (hr0 : r ≠ 0)
    (hr : 1 ≤ padicValRat p r) (n : ℕ) :
    padicValRat p ((Polynomial.legendre n).eval r) =
      padicValRat p ((n.choose (n / 2) : ℚ) / 2 ^ n) +
        (n % 2 : ℕ) * padicValRat p (r * (n + 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hrt : 1 ≤ padicValTop p r := by
    rwa [padicValTop_of_ne_zero p hr0, ← WithTop.coe_one, WithTop.coe_le_coe]
  have h := padicValTop_legendre_eval_eq hp hrt n
  have h1 : padicValTop p (r * (n + 1)) = (padicValRat p (r * (n + 1)) : WithTop ℤ) :=
    padicValTop_of_ne_zero p (mul_ne_zero hr0 (by positivity))
  have hne : (Polynomial.legendre n).eval r ≠ 0 := by
    intro h0
    rw [h0, padicValTop_zero, h1] at h
    exact WithTop.top_ne_coe h
  rw [padicValTop_of_ne_zero p hne, h1] at h
  exact_mod_cast h

/-- Even-degree valuation at an odd prime `p ≥ 3`: for every `m : ℕ`,
`ν_p(P_{2m}(p)) = ν_p(C(2m, m))`. -/
theorem padicValRat_legendre_eval_even_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (m : ℕ) :
    padicValRat p ((Polynomial.legendre (2 * m)).eval (p : ℚ)) =
      multiplicity p ((2 * m).choose m) := by
  have htop : 1 ≤ padicValTop p (p : ℚ) := by rw [padicValTop_self hp]
  have h := padicValTop_legendre_eval_piecewise hp htop (2 * m)
  have hm : Even (2 * m) := ⟨m, by omega⟩
  rw [padicValTop_legendre_eval_prime hp] at h
  simp only [hm, hp3, ↓reduceIte, show 2 * m / 2 = m by omega] at h
  exact WithTop.coe_eq_coe.mp h

/-- Odd-degree valuation at an odd prime `p ≥ 3`: for every `m : ℕ`,
`ν_p(P_{2m + 1}(p)) = 1 + ν_p(2m + 1) + ν_p(C(2m, m))`. -/
theorem padicValRat_legendre_eval_odd_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (m : ℕ) :
    padicValRat p ((Polynomial.legendre (2 * m + 1)).eval (p : ℚ)) =
      1 + multiplicity p (2 * m + 1) + multiplicity p ((2 * m).choose m) := by
  have htop : 1 ≤ padicValTop p (p : ℚ) := by rw [padicValTop_self hp]
  have h := padicValTop_legendre_eval_piecewise hp htop (2 * m + 1)
  have hno : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
  rw [padicValTop_legendre_eval_prime hp, padicValTop_self hp] at h
  simp only [hno, hp3, ↓reduceIte, show 2 * m + 1 - 1 = 2 * m by omega,
    show 2 * m / 2 = m by omega] at h
  rw [← WithTop.coe_natCast, ← WithTop.coe_natCast, ← WithTop.coe_one, ← WithTop.coe_add,
    ← WithTop.coe_add, WithTop.coe_eq_coe] at h
  omega

/-- Explicit base-`p` digit-sum formula for `ν_p(P_n(p))` over `ℚ` at an odd prime `p ≥ 3`:
`ν_p(P_n(p)) = (2 s_p(⌊n/2⌋) - s_p(n) + (n mod 2) p) / (p - 1)`. -/
theorem padicValRat_legendre_eval_prime_eq_digits {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (n : ℕ) :
    (padicValRat p ((Polynomial.legendre n).eval (p : ℚ)) : ℚ) =
      (2 * ((p.digits (n / 2)).sum : ℚ) - (p.digits n).sum + ((n % 2 : ℕ) : ℚ) * p) /
        (p - 1) := by
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.one_lt.ne')
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, padicValRat_legendre_eval_even_prime hp hp3 m,
      show 2 * m / 2 = m by omega, show 2 * m % 2 = 0 by omega, Nat.cast_zero, zero_mul,
      add_zero, Int.cast_natCast, kummer_multiplicity_choose hp (n := 2 * m) (k := m) (by omega),
      show 2 * m - m = m by omega]
    ring
  · rw [padicValRat_legendre_eval_odd_prime hp hp3 m, show (2 * m + 1) / 2 = m by omega,
      show (2 * m + 1) % 2 = 1 by omega, Nat.cast_one, one_mul, Int.cast_add, Int.cast_add,
      Int.cast_one, Int.cast_natCast, Int.cast_natCast]
    have hlem := (multiplicity_two_mul_add_one_add_choose hp m).1.trans
      (multiplicity_two_mul_add_one_add_choose hp m).2
    rw [add_assoc, hlem]
    exact (eq_div_iff hp1).mpr (by rw [add_mul, one_mul, div_mul_cancel₀ _ hp1]; ring)

/-- Integer equality form of the explicit digit-sum formula for `ν_p(P_n(p))` at an odd prime
`p ≥ 3`: `(p - 1) * ν_p(P_n(p)) = 2 * s_p(n / 2) - s_p(n) + (n mod 2) * p`. -/
theorem sub_one_mul_padicValRat_legendre_eval_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (n : ℕ) :
    ((p : ℤ) - 1) * padicValRat p ((Polynomial.legendre n).eval (p : ℚ)) =
      2 * (p.digits (n / 2)).sum - (p.digits n).sum + ((n % 2 : ℕ) : ℤ) * p := by
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.one_lt.ne')
  refine Rat.intCast_inj.mp ?_
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_one]
  rw [padicValRat_legendre_eval_prime_eq_digits hp hp3 n, mul_div_cancel₀ _ hp1]

private lemma multiplicity_two_centralBinom_add_factorial (m : ℕ) :
    multiplicity 2 ((2 * m).choose m) = 2 * m - multiplicity 2 (2 * m)! := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have hk := kummer_multiplicity_choose hp (n := 2 * m) (k := m) (by omega)
  have hleg := legendre_multiplicity_factorial_digitSum hp (2 * m)
  have hs := sum_digits_mul_add (p := 2) m (a := 0) (by omega)
  have hs2 : ((2 : ℕ).digits (2 * m)).sum = ((2 : ℕ).digits m).sum := by
    simpa [Nat.mul_comm, Nat.add_zero] using hs
  rw [show 2 * m - m = m by omega, hs2] at hk
  have hk_int : (multiplicity 2 ((2 * m).choose m) : ℚ) = ((2 : ℕ).digits m).sum := by
    rw [hk]; ring
  have hkm : multiplicity 2 ((2 * m).choose m) = ((2 : ℕ).digits m).sum := by
    exact_mod_cast hk_int
  have hleg2 : multiplicity 2 (2 * m)! = 2 * m - ((2 : ℕ).digits (2 * m)).sum := by
    simpa using hleg
  have hd_le := Nat.digit_sum_le 2 (2 * m)
  omega

/-- Explicit `2`-adic valuation of `P_n(2)`: for every `n : ℕ`,
`ν_2(P_n(2)) = (n mod 2) - ν_2(n!)`. -/
theorem padicValRat_legendre_eval_two (n : ℕ) :
    padicValRat 2 ((Polynomial.legendre n).eval 2) =
      ((n % 2 : ℕ) : ℤ) - (multiplicity 2 (n !) : ℤ) := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨hp⟩
  rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num]
  have htop : 1 ≤ padicValTop 2 ((2 : ℕ) : ℚ) := by rw [padicValTop_self hp]
  have h := padicValTop_legendre_eval_piecewise hp htop n
  rw [padicValTop_legendre_eval_prime hp, padicValTop_self hp] at h
  have hp3 : ¬ (3 : ℕ) ≤ 2 := by decide
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega] at h ⊢
    rw [show 2 * m / 2 = m by omega] at h
    rw [show (2 * m) % 2 = 0 by omega]
    simp only [show Even (2 * m) from ⟨m, by omega⟩, hp3, ↓reduceIte] at h
    rw [← WithTop.LinearOrderedAddCommGroup.coe_sub, WithTop.coe_eq_coe] at h
    have hbin := multiplicity_two_centralBinom_add_factorial m
    have hle : multiplicity 2 (2 * m)! ≤ 2 * m := multiplicity_factorial_le 2 (2 * m)
    omega
  · have hno : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
    simp only [hno, hp3, ↓reduceIte, show 2 * m + 1 - 1 = 2 * m by omega,
      show 2 * m / 2 = m by omega] at h
    rw [← WithTop.coe_one, ← WithTop.coe_natCast, ← WithTop.coe_add, ← WithTop.coe_add,
      WithTop.coe_eq_coe] at h
    rw [show (2 * m + 1) % 2 = 1 by omega]
    have hbin := multiplicity_two_centralBinom_add_factorial m
    have hfac_odd : multiplicity 2 (2 * m + 1)! = multiplicity 2 (2 * m)! := by
      rw [Nat.factorial_succ (2 * m), Nat.multiplicity_mul (by omega) (Nat.factorial_ne_zero _),
        multiplicity_eq_zero_of_not_dvd (by omega), zero_add]
    have hle : multiplicity 2 (2 * m)! ≤ 2 * m := multiplicity_factorial_le 2 (2 * m)
    have hbin_z :
        (multiplicity 2 ((2 * m).choose m) : ℤ) =
          2 * (m : ℤ) - (multiplicity 2 (2 * m)! : ℤ) := by
      omega
    have hfac_z : (multiplicity 2 (2 * m + 1)! : ℤ) = (multiplicity 2 (2 * m)! : ℤ) :=
      congrArg (Nat.cast (R := ℤ)) hfac_odd
    rw [hfac_z]
    omega

/-- Extended `WithTop ℤ` form of the `2`-adic valuation `ν_2(P_n(2)) = (n mod 2) - ν_2(n!)`. -/
theorem padicValTop_legendre_eval_two (n : ℕ) :
    padicValTop 2 ((Polynomial.legendre n).eval 2) =
      (((n % 2 : ℕ) : ℤ) - (multiplicity 2 (n !) : ℤ) : WithTop ℤ) := by
  have hev : (Polynomial.legendre n).eval (2 : ℚ) =
      (Polynomial.legendre n).eval ((2 : ℕ) : ℚ) := by norm_num
  rw [hev, padicValTop_legendre_eval_prime Nat.prime_two n]
  exact congrArg WithTop.some (padicValRat_legendre_eval_two n)

end MainTheorems

/-! ### Non-Vacuity Witnesses (Intended Domain, Including `r = 0`) -/

section NonVacuityWitnesses

/-- Concrete intended-domain witness for `padicValTop_legendre_eval_piecewise` at `p = 3`, `r = 0`,
`n = 4` (even index at `r = 0`: `P_4(0) = 3/8`, `ν_3(3/8) = 1 = ν_3(C(4, 2))`). -/
theorem witness_legendre_eval_three_zero_four :
    padicValTop 3 ((Polynomial.legendre 4).eval 0) =
      (multiplicity 3 ((4 : ℕ).choose 2) : WithTop ℤ) := by
  have h := padicValTop_legendre_eval_piecewise Nat.prime_three (r := 0) (by simp) 4
  simpa only [show Even (4 : ℕ) by decide, ↓reduceIte, show (3 : ℕ) ≤ 3 by decide,
    show (4 : ℕ) / 2 = 2 by decide] using h

/-- Concrete intended-domain witness for `padicValTop_legendre_eval_piecewise` at `p = 3`, `r = 0`,
`n = 5` (odd index at `r = 0`: `P_5(0) = 0`, `ν_3(0) = ⊤`). -/
theorem witness_legendre_eval_three_zero_five :
    padicValTop 3 ((Polynomial.legendre 5).eval 0) = ⊤ := by
  have h := padicValTop_legendre_eval_piecewise Nat.prime_three (r := 0) (by simp) 5
  rw [h]
  simp only [show ¬ Even (5 : ℕ) by decide, ↓reduceIte, show (3 : ℕ) ≤ 3 by decide,
    padicValTop_zero, add_top, top_add]

/-- Concrete intended-domain witness for `padicValRat_legendre_eval_odd_prime` at `p = 5`,
`n = 5` (`ν_5(P_5(5)) = 1 + ν_5(5) + ν_5(C(4, 2)) = 2`). -/
theorem witness_legendre_eval_five_five :
    padicValRat 5 ((Polynomial.legendre 5).eval 5) = 2 := by
  have hp : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp⟩
  have h := padicValRat_legendre_eval_odd_prime hp (by decide) 2
  have h5 : multiplicity 5 (5 : ℕ) = 1 := Nat.Prime.multiplicity_self
  have h6 : multiplicity 5 ((4 : ℕ).choose 2) = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
  rw [show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num, show (5 : ℕ) = 2 * 2 + 1 by decide, h,
    show 2 * 2 = 4 by decide, h5, h6]
  norm_num

/-- Concrete intended-domain witness for `padicValRat_legendre_eval_two` at `n = 4`
(`ν_2(P_4(2)) = 0 - ν_2(4!) = -3`). -/
theorem witness_legendre_eval_two_four :
    padicValRat 2 ((Polynomial.legendre 4).eval 2) = -3 := by
  have h := padicValRat_legendre_eval_two 4
  have hfac : multiplicity 2 (4 !) = 3 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [show (4 : ℕ)! = 2 ^ 3 * 3 by decide, Nat.multiplicity_mul (by norm_num) (by norm_num),
      Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd (by decide)]
  rw [h, hfac]
  norm_num

end NonVacuityWitnesses

end Papers.arxiv_2505_08935
