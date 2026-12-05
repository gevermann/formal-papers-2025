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

public import Papers.arxiv_2505_08935.Preliminaries

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cleared-Denominator Rodrigues `p`-adic Valuation Lemmas

This module proves the core even- and odd-degree valuation lemmas for the cleared-denominator
Legendre polynomials `Q_n(x) = 2^n P_n(x)` from Alekseyev–Amdeberhan–Shallit–Vukusic
(*On the $p$-adic valuations of values of Legendre polynomials*, `arXiv:2505.08935`):

- the odd-factor factorial identity and positive integer cofactors `evenCofactor` and
  `oddCofactor` showing that `a_{2j} / a_0 = b / (2j)!` and `a_{2j+1} / a_1 = b / (2j+1)!` for
  nonzero integers `b`;
- Lemma `\label{lem:main_even}`: `ν_p(Q_{2m}(r)) = ν_p(C(2m, m))` for every prime `p` and
  `r : ℚ` with `ν_p(r) ≥ 1` (including `r = 0`);
- Lemma `\label{lem:main_odd}`: `ν_p(Q_{2m+1}(r)) = ν_p(r) + ν_p(2m + 1) + ν_p(C(2m, m))` for
  primes `p ≥ 3`, and `ν_2(Q_{2m+1}(r)) = 1 + ν_2(r) + ν_2(C(2m, m))` for `p = 2`.

## Main declarations

- `Papers.arxiv_2505_08935.padicValTop_rodriguesLegendreQ_even`.
- `Papers.arxiv_2505_08935.padicValTop_rodriguesLegendreQ_odd_of_three_le`,
  `Papers.arxiv_2505_08935.padicValTop_rodriguesLegendreQ_odd_two`,
  `Papers.arxiv_2505_08935.padicValTop_rodriguesLegendreQ_odd`.

## Source correspondence

- `legendre.tex`:
  - Section 4: `\label{lem:main_even}`, `\label{lem:main_odd}` and their proofs.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_08935

open Polynomial PaperLib
open scoped Nat

/-! ### Divisibility and Factorial Valuation Helpers -/

section DivisibilityHelpers

/-- Core odd-factor factorial identity:
`2 ^ j * (∏ l ∈ range j, (2m + 2l + 1)) * (m + j)! * (2m)! = m! * (2m + 2j)!`. -/
private lemma two_pow_mul_prod_odd_mul_factorial (m j : ℕ) :
    2 ^ j * (∏ l ∈ Finset.range j, (2 * m + 2 * l + 1)) * (m + j)! * (2 * m)! =
      m ! * (2 * m + 2 * j)! := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hfac1 : (2 * m + 2 * (j + 1))! =
        (2 * m + 2 * j + 2) * ((2 * m + 2 * j + 1) * (2 * m + 2 * j)!) := by
      rw [show 2 * m + 2 * (j + 1) = (2 * m + 2 * j + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
    have hfacm : (m + (j + 1))! = (m + j + 1) * (m + j)! := by
      rw [show m + (j + 1) = (m + j) + 1 by omega, Nat.factorial_succ]
    calc
      2 ^ (j + 1) * (∏ l ∈ Finset.range (j + 1), (2 * m + 2 * l + 1)) * (m + (j + 1))! * (2 * m)!
        = (2 * 2 ^ j) *
            ((∏ l ∈ Finset.range j, (2 * m + 2 * l + 1)) * (2 * m + 2 * j + 1)) *
            ((m + j + 1) * (m + j)!) * (2 * m)! := by
          rw [pow_succ', Finset.prod_range_succ, hfacm]
      _ = (2 * (m + j + 1)) * (2 * m + 2 * j + 1) *
            (2 ^ j * (∏ l ∈ Finset.range j, (2 * m + 2 * l + 1)) * (m + j)! * (2 * m)!) := by
          ring
      _ = (2 * m + 2 * j + 2) * (2 * m + 2 * j + 1) * (m ! * (2 * m + 2 * j)!) := by
          rw [ih]; ring
      _ = m ! * ((2 * m + 2 * j + 2) * ((2 * m + 2 * j + 1) * (2 * m + 2 * j)!)) := by ring
      _ = m ! * (2 * m + 2 * (j + 1))! := by rw [← hfac1]

/-- Integer cofactor for even-degree Legendre valuation estimates:
`B_even m j := 2 ^ j * (∏ l < j, (2m + 2l + 1)) * m.descFactorial j`. -/
private def evenCofactor (m j : ℕ) : ℕ :=
  2 ^ j * (∏ l ∈ Finset.range j, (2 * m + 2 * l + 1)) * m.descFactorial j

private lemma evenCofactor_pos {m j : ℕ} (hjm : j ≤ m) : 0 < evenCofactor m j := by
  dsimp [evenCofactor]
  refine mul_pos (mul_pos (pow_pos two_pos j) ?_) ?_
  · exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ by omega)
  · rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact mul_pos (Nat.factorial_pos j) (Nat.choose_pos hjm)

private lemma evenCofactor_identity {m j : ℕ} (hjm : j ≤ m) :
    (2 * j)! * (2 * m).choose (m - j) * (2 * m + 2 * j).choose (2 * m) =
      (2 * m).choose m * evenCofactor m j := by
  have hden : 0 < (m - j)! * (m + j)! * (2 * m)! := by positivity
  apply Nat.eq_of_mul_eq_mul_right hden
  have hc1 : (2 * m).choose (m - j) * (m - j)! * (m + j)! = (2 * m)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m - j) (by omega)
    rwa [show 2 * m - (m - j) = m + j by omega] at h
  have hc2 : (2 * m + 2 * j).choose (2 * m) * (2 * m)! * (2 * j)! = (2 * m + 2 * j)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m + 2 * j) (k := 2 * m) (by omega)
    rwa [show 2 * m + 2 * j - 2 * m = 2 * j by omega] at h
  have hc0 : (2 * m).choose m * m ! * m ! = (2 * m)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
    rwa [show 2 * m - m = m by omega] at h
  have hdesc : m.descFactorial j * (m - j)! = m ! := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    calc
      j ! * m.choose j * (m - j)! = m.choose j * j ! * (m - j)! := by ring
      _ = m ! := Nat.choose_mul_factorial_mul_factorial hjm
  have hLHS :
      (2 * j)! * (2 * m).choose (m - j) * (2 * m + 2 * j).choose (2 * m) *
          ((m - j)! * (m + j)! * (2 * m)!) =
        (2 * m)! * (2 * m + 2 * j)! := by
    calc
      (2 * j)! * (2 * m).choose (m - j) * (2 * m + 2 * j).choose (2 * m) *
          ((m - j)! * (m + j)! * (2 * m)!)
        = ((2 * m).choose (m - j) * (m - j)! * (m + j)!) *
            ((2 * m + 2 * j).choose (2 * m) * (2 * m)! * (2 * j)!) := by ring
      _ = (2 * m)! * (2 * m + 2 * j)! := by rw [hc1, hc2]
  have hRHS :
      (2 * m).choose m * evenCofactor m j * ((m - j)! * (m + j)! * (2 * m)!) =
        (2 * m)! * (2 * m + 2 * j)! := by
    calc
      (2 * m).choose m * evenCofactor m j * ((m - j)! * (m + j)! * (2 * m)!)
        = (2 * m).choose m * (m.descFactorial j * (m - j)!) *
            (2 ^ j * (∏ l ∈ Finset.range j, (2 * m + 2 * l + 1)) * (m + j)! * (2 * m)!) := by
          dsimp [evenCofactor]; ring
      _ = ((2 * m).choose m * m ! * m !) * (2 * m + 2 * j)! := by
          rw [hdesc, two_pow_mul_prod_odd_mul_factorial]; ring
      _ = (2 * m)! * (2 * m + 2 * j)! := by rw [hc0]
  exact hLHS.trans hRHS.symm

/-- Integer cofactor for odd-degree Legendre valuation estimates:
`B_odd m j := 2 ^ j * (∏ l < j, (2m + 2l + 3)) * m.descFactorial j`. -/
private def oddCofactor (m j : ℕ) : ℕ :=
  2 ^ j * (∏ l ∈ Finset.range j, (2 * m + 2 * l + 3)) * m.descFactorial j

private lemma oddCofactor_pos {m j : ℕ} (hjm : j ≤ m) : 0 < oddCofactor m j := by
  dsimp [oddCofactor]
  refine mul_pos (mul_pos (pow_pos two_pos j) ?_) ?_
  · exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ by omega)
  · rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact mul_pos (Nat.factorial_pos j) (Nat.choose_pos hjm)

private lemma oddCofactor_identity {m j : ℕ} (hjm : j ≤ m) :
    (2 * j + 1)! * (2 * m + 1).choose (m - j) * (2 * m + 2 * j + 2).choose (2 * m + 1) =
      (2 * (2 * m + 1) * (2 * m).choose m) * oddCofactor m j := by
  have hden : 0 < (m - j)! * (m + j + 1)! * (2 * m + 1)! := by positivity
  apply Nat.eq_of_mul_eq_mul_right hden
  have hc1 : (2 * m + 1).choose (m - j) * (m - j)! * (m + j + 1)! = (2 * m + 1)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m + 1) (k := m - j) (by omega)
    rwa [show 2 * m + 1 - (m - j) = m + j + 1 by omega] at h
  have hc2 :
      (2 * m + 2 * j + 2).choose (2 * m + 1) * (2 * m + 1)! * (2 * j + 1)! =
        (2 * m + 2 * j + 2)! := by
    have h := Nat.choose_mul_factorial_mul_factorial
      (n := 2 * m + 2 * j + 2) (k := 2 * m + 1) (by omega)
    rwa [show 2 * m + 2 * j + 2 - (2 * m + 1) = 2 * j + 1 by omega] at h
  have hc0 : (2 * m).choose m * m ! * m ! = (2 * m)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
    rwa [show 2 * m - m = m by omega] at h
  have hdesc : m.descFactorial j * (m - j)! = m ! := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    calc
      j ! * m.choose j * (m - j)! = m.choose j * j ! * (m - j)! := by ring
      _ = m ! := Nat.choose_mul_factorial_mul_factorial hjm
  have hprod :
      (2 * m + 1) * ∏ l ∈ Finset.range j, (2 * m + 2 * l + 3) =
        ∏ l ∈ Finset.range (j + 1), (2 * m + 2 * l + 1) := by
    rw [Finset.prod_range_succ' (fun l ↦ 2 * m + 2 * l + 1) j, mul_comm]
    simp only [mul_zero, add_zero]
    congr 1
  have hcore := two_pow_mul_prod_odd_mul_factorial m (j + 1)
  have hLHS :
      (2 * j + 1)! * (2 * m + 1).choose (m - j) * (2 * m + 2 * j + 2).choose (2 * m + 1) *
          ((m - j)! * (m + j + 1)! * (2 * m + 1)!) =
        (2 * m + 1)! * (2 * m + 2 * j + 2)! := by
    calc
      (2 * j + 1)! * (2 * m + 1).choose (m - j) * (2 * m + 2 * j + 2).choose (2 * m + 1) *
          ((m - j)! * (m + j + 1)! * (2 * m + 1)!)
        = ((2 * m + 1).choose (m - j) * (m - j)! * (m + j + 1)!) *
            ((2 * m + 2 * j + 2).choose (2 * m + 1) * (2 * m + 1)! * (2 * j + 1)!) := by ring
      _ = (2 * m + 1)! * (2 * m + 2 * j + 2)! := by rw [hc1, hc2]
  have hRHS :
      (2 * (2 * m + 1) * (2 * m).choose m) * oddCofactor m j *
          ((m - j)! * (m + j + 1)! * (2 * m + 1)!) =
        (2 * m + 1)! * (2 * m + 2 * j + 2)! := by
    have hpow2 : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ']
    calc
      (2 * (2 * m + 1) * (2 * m).choose m) * oddCofactor m j *
          ((m - j)! * (m + j + 1)! * (2 * m + 1)!)
        = (2 * m + 1) * ((2 * m).choose m * (m.descFactorial j * (m - j)!)) *
            ((2 * 2 ^ j) *
              ((2 * m + 1) * ∏ l ∈ Finset.range j, (2 * m + 2 * l + 3)) *
              (m + (j + 1))! * (2 * m)!) := by
          dsimp [oddCofactor]
          rw [Nat.factorial_succ (2 * m), show m + j + 1 = m + (j + 1) by omega]
          ring
      _ = (2 * m + 1) * ((2 * m).choose m * m ! * m !) * (2 * m + 2 * (j + 1))! := by
          rw [hdesc, hpow2, hprod, hcore]; ring
      _ = ((2 * m + 1) * (2 * m)!) * (2 * m + 2 * j + 2)! := by
          rw [hc0, show 2 * m + 2 * (j + 1) = 2 * m + 2 * j + 2 by omega]
      _ = (2 * m + 1)! * (2 * m + 2 * j + 2)! := by rw [Nat.factorial_succ (2 * m)]
  exact hLHS.trans hRHS.symm

private lemma coeff_rodriguesLegendreQ_odd_one (m : ℕ) :
    (rodriguesLegendreQ (2 * m + 1)).coeff 1 =
      (-1 : ℚ) ^ m * 2 * (2 * m + 1 : ℚ) * ((2 * m).choose m : ℚ) := by
  rw [rodriguesLegendreQ_def]
  have hc := Polynomial.coeff_two_pow_mul_legendre_odd_odd (m := m) (j := 0) (Nat.zero_le m)
  have hmul : (2 * m + 1).choose m * (2 * m + 2) = 2 * (2 * m + 1) * (2 * m).choose m := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * m + 1) (k := m) (by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
    rw [show 2 * m + 1 - m = m + 1 by omega] at h1
    rw [show 2 * m - m = m by omega] at h2
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos m))
    calc
      (2 * m + 1).choose m * (2 * m + 2) * (m ! * m !)
        = 2 * ((2 * m + 1).choose m * m ! * ((m + 1) * m !)) := by ring
      _ = 2 * ((2 * m + 1).choose m * m ! * (m + 1)!) := by rw [Nat.factorial_succ m]
      _ = 2 * (2 * m + 1)! := by rw [h1]
      _ = 2 * ((2 * m + 1) * (2 * m)!) := by rw [Nat.factorial_succ (2 * m)]
      _ = 2 * (2 * m + 1) * ((2 * m).choose m * m ! * m !) := by rw [← h2]; ring
      _ = 2 * (2 * m + 1) * (2 * m).choose m * (m ! * m !) := by ring
  have hchoose : (2 * m + 2).choose (2 * m + 1) = 2 * m + 2 := by
    rw [← Nat.choose_symm (by omega), show 2 * m + 2 - (2 * m + 1) = 1 by omega,
      Nat.choose_one_right]
  rw [show 2 * 0 + 1 = 1 by omega] at hc
  rw [hc, Nat.sub_zero, mul_zero, add_zero, hchoose]
  have hmul_q : ((2 * m + 1).choose m : ℚ) * ((2 * m + 2 : ℕ) : ℚ) =
      2 * (2 * m + 1) * ((2 * m).choose m : ℚ) := by
    exact_mod_cast hmul
  calc
    (-1 : ℚ) ^ m * ((2 * m + 1).choose m : ℚ) * ((2 * m + 2 : ℕ) : ℚ)
      = (-1 : ℚ) ^ m * (((2 * m + 1).choose m : ℚ) * ((2 * m + 2 : ℕ) : ℚ)) := by ring
    _ = (-1 : ℚ) ^ m * (2 * (2 * m + 1) * ((2 * m).choose m : ℚ)) := by rw [hmul_q]
    _ = (-1 : ℚ) ^ m * 2 * (2 * m + 1 : ℚ) * ((2 * m).choose m : ℚ) := by ring

private lemma coeff_rodriguesLegendreQ_odd {m j : ℕ} (hjm : j ≤ m) :
    (rodriguesLegendreQ (2 * m + 1)).coeff (2 * j + 1) =
      (-1 : ℚ) ^ (m - j) * ((2 * m + 1).choose (m - j) : ℚ) *
        ((2 * m + 2 * j + 2).choose (2 * m + 1) : ℚ) := by
  rw [rodriguesLegendreQ_def]
  exact Polynomial.coeff_two_pow_mul_legendre_odd_odd hjm

private lemma odd_term_cofactor_eq {m j : ℕ} (hjm : j ≤ m) (r : ℚ) :
    ((2 * j + 1)! : ℚ) * ((rodriguesLegendreQ (2 * m + 1)).coeff (2 * j + 1) * r ^ (2 * j + 1)) =
      (-1 : ℚ) ^ (m - j) * (2 * (2 * m + 1 : ℚ) * ((2 * m).choose m : ℚ)) *
        ((oddCofactor m j : ℚ) * r ^ (2 * j + 1)) := by
  rw [coeff_rodriguesLegendreQ_odd hjm]
  have hid := congrArg (Nat.cast (R := ℚ)) (oddCofactor_identity hjm)
  calc
    ((2 * j + 1)! : ℚ) * ((-1 : ℚ) ^ (m - j) * ((2 * m + 1).choose (m - j) : ℚ) *
        ((2 * m + 2 * j + 2).choose (2 * m + 1) : ℚ) * r ^ (2 * j + 1))
      = (-1 : ℚ) ^ (m - j) * r ^ (2 * j + 1) *
          (((2 * j + 1)! * (2 * m + 1).choose (m - j) *
            (2 * m + 2 * j + 2).choose (2 * m + 1) : ℕ) : ℚ) := by
        push_cast; ring
    _ = (-1 : ℚ) ^ (m - j) * r ^ (2 * j + 1) *
          ((2 * (2 * m + 1) * (2 * m).choose m * oddCofactor m j : ℕ) : ℚ) := by rw [hid]
    _ = (-1 : ℚ) ^ (m - j) * (2 * (2 * m + 1 : ℚ) * ((2 * m).choose m : ℚ)) *
          ((oddCofactor m j : ℚ) * r ^ (2 * j + 1)) := by
        push_cast; ring

private lemma multiplicity_two_mul_factorial_le {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 1 ≤ j) :
    multiplicity p (2 * j)! ≤ 2 * j - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hlt := multiplicity_factorial_lt_of_ne_zero p (n := 2 * j) (by omega)
  omega

private lemma multiplicity_two_mul_add_one_factorial_le {p : ℕ} (hp : p.Prime) {j : ℕ}
    (hj : 1 ≤ j) :
    multiplicity p (2 * j + 1)! ≤ 2 * j - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hndvd : ¬ (2 : ℕ) ∣ 2 * j + 1 := by omega
    rw [Nat.factorial_succ (2 * j),
      Nat.multiplicity_mul (by omega) (Nat.factorial_ne_zero (2 * j)),
      multiplicity_eq_zero_of_not_dvd hndvd, zero_add]
    exact multiplicity_two_mul_factorial_le hp hj
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hlt := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (n := 2 * j + 1) (by omega)
    have h2le : 2 * multiplicity p (2 * j + 1)! ≤ (p - 1) * multiplicity p (2 * j + 1)! :=
      Nat.mul_le_mul_right _ (by omega)
    have hle : multiplicity p (2 * j + 1)! ≤ j := by omega
    omega

end DivisibilityHelpers

/-! ### Core Even and Odd Valuation Lemmas -/

section CoreLemmas

/-- Even-degree `p`-adic valuation of `Q_{2m}(r)` for any prime `p` and `r : ℚ` with `ν_p(r) ≥ 1`:
`ν_p(Q_{2m}(r)) = ν_p(C(2m, m))`. -/
theorem padicValTop_rodriguesLegendreQ_even {p : ℕ} (hp : p.Prime) {r : ℚ}
    (hr : 1 ≤ padicValTop p r) (m : ℕ) :
    padicValTop p ((rodriguesLegendreQ (2 * m)).eval r) =
      (multiplicity p ((2 * m).choose m) : WithTop ℤ) := by
  have hcoeff0 :
      (rodriguesLegendreQ (2 * m)).coeff 0 = (-1 : ℚ) ^ m * ((2 * m).choose m : ℚ) := by
    rw [rodriguesLegendreQ_def]
    simpa using Polynomial.coeff_two_pow_mul_legendre_even_even (m := m) (j := 0) (Nat.zero_le m)
  have hval0 :
      padicValTop p ((rodriguesLegendreQ (2 * m)).coeff 0 * r ^ (2 * 0)) =
        (multiplicity p ((2 * m).choose m) : WithTop ℤ) := by
    have hne : ((2 * m).choose m : ℕ) ≠ 0 := Nat.choose_ne_zero (by omega)
    rw [mul_zero, pow_zero, mul_one, hcoeff0, padicValTop_mul hp, padicValTop_pow hp,
      padicValTop_neg, padicValTop_one, smul_zero, zero_add, padicValTop_natCast_of_ne_zero p hne]
  rw [rodriguesLegendreQ_even_eval]
  rw [padicValTop_sum_add_eq_first hp _ _ (Finset.mem_range.mpr (Nat.succ_pos m))]
  · exact hval0
  · intro j hj hj0
    rw [Finset.mem_range] at hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp hj
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    rw [hval0]
    have hcoeffj :
        (rodriguesLegendreQ (2 * m)).coeff (2 * j) =
          (-1 : ℚ) ^ (m - j) * ((2 * m).choose (m - j) : ℚ) *
            ((2 * m + 2 * j).choose (2 * m) : ℚ) := by
      rw [rodriguesLegendreQ_def]
      exact Polynomial.coeff_two_pow_mul_legendre_even_even hjm
    have hid_q :
        ((2 * j)! : ℚ) * ((rodriguesLegendreQ (2 * m)).coeff (2 * j) * r ^ (2 * j)) =
          (-1 : ℚ) ^ (m - j) * ((2 * m).choose m : ℚ) *
            ((evenCofactor m j : ℚ) * r ^ (2 * j)) := by
      rw [hcoeffj]
      have hid := congrArg (Nat.cast (R := ℚ)) (evenCofactor_identity hjm)
      calc
        ((2 * j)! : ℚ) * ((-1 : ℚ) ^ (m - j) * ((2 * m).choose (m - j) : ℚ) *
            ((2 * m + 2 * j).choose (2 * m) : ℚ) * r ^ (2 * j))
          = (-1 : ℚ) ^ (m - j) * r ^ (2 * j) *
              (((2 * j)! * (2 * m).choose (m - j) * (2 * m + 2 * j).choose (2 * m) : ℕ) : ℚ) := by
            push_cast; ring
        _ = (-1 : ℚ) ^ (m - j) * r ^ (2 * j) *
              (((2 * m).choose m * evenCofactor m j : ℕ) : ℚ) := by rw [hid]
        _ = (-1 : ℚ) ^ (m - j) * ((2 * m).choose m : ℚ) *
              ((evenCofactor m j : ℚ) * r ^ (2 * j)) := by push_cast; ring
    rcases eq_or_ne r 0 with rfl | hrne
    · rw [zero_pow (by omega), mul_zero, padicValTop_zero]
      exact WithTop.coe_lt_top _
    · have hterm_ne : (rodriguesLegendreQ (2 * m)).coeff (2 * j) * r ^ (2 * j) ≠ 0 := by
        rw [hcoeffj]
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_)
          (pow_ne_zero _ hrne)
        · exact Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
        · exact Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
      have hv_eq := congrArg (padicValTop p) hid_q
      have hchoose_ne : (2 * m).choose m ≠ 0 := Nat.choose_ne_zero (by omega)
      rw [padicValTop_mul hp (((2 * j)! : ℚ)), padicValTop_of_ne_zero p hterm_ne] at hv_eq
      simp only [padicValTop_mul hp, padicValTop_pow hp, padicValTop_neg, padicValTop_one,
        smul_zero, zero_add,
        padicValTop_natCast_of_ne_zero p (Nat.factorial_ne_zero (2 * j)),
        padicValTop_natCast_of_ne_zero p hchoose_ne,
        padicValTop_natCast_of_ne_zero p (evenCofactor_pos hjm).ne',
        padicValTop_of_ne_zero p hrne] at hv_eq
      rw [← WithTop.coe_nsmul] at hv_eq
      simp only [← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_eq_coe] at hv_eq
      rw [nsmul_eq_mul] at hv_eq
      have hrl1 : (1 : ℤ) ≤ padicValRat p r := by
        rwa [padicValTop_of_ne_zero p hrne, ← WithTop.coe_one, WithTop.coe_le_coe] at hr
      have hle_fac := multiplicity_two_mul_factorial_le hp hj1
      have hle_fac_z : (multiplicity p (2 * j)! : ℤ) ≤ ((2 * j : ℕ) : ℤ) - 1 := by omega
      have hmul_le : ((2 * j : ℕ) : ℤ) * 1 ≤ ((2 * j : ℕ) : ℤ) * padicValRat p r :=
        mul_le_mul_of_nonneg_left hrl1 (by omega)
      have hcof_z : (0 : ℤ) ≤ multiplicity p (evenCofactor m j) := Int.natCast_nonneg _
      rw [padicValTop_of_ne_zero p hterm_ne, ← WithTop.coe_natCast, WithTop.coe_lt_coe]
      omega

/-- Odd-prime odd-degree `p`-adic valuation of `Q_{2m + 1}(r)` (`p ≥ 3`, `ν_p(r) ≥ 1`):
`ν_p(Q_{2m + 1}(r)) = ν_p(r) + ν_p(2m + 1) + ν_p(C(2m, m))`. -/
theorem padicValTop_rodriguesLegendreQ_odd_of_three_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {r : ℚ} (hr : 1 ≤ padicValTop p r) (m : ℕ) :
    padicValTop p ((rodriguesLegendreQ (2 * m + 1)).eval r) =
      padicValTop p r + (multiplicity p (2 * m + 1) : WithTop ℤ) +
        (multiplicity p ((2 * m).choose m) : WithTop ℤ) := by
  have hp2_ne : p ≠ 2 := by omega
  have hc_ne : (2 * m).choose m ≠ 0 := Nat.choose_ne_zero (by omega)
  have hp2_val : padicValTop p (2 : ℚ) = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact p.Prime := ⟨hp⟩
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by rfl, padicValTop_natCast_of_ne_zero p two_ne_zero,
      multiplicity_primes hp2_ne, Nat.cast_zero]
  have hval1 :
      padicValTop p ((rodriguesLegendreQ (2 * m + 1)).coeff (2 * 0 + 1) * r ^ (2 * 0 + 1)) =
        padicValTop p r + (multiplicity p (2 * m + 1) : WithTop ℤ) +
          (multiplicity p ((2 * m).choose m) : WithTop ℤ) := by
    rw [mul_zero, zero_add, pow_one, coeff_rodriguesLegendreQ_odd_one]
    simp only [padicValTop_mul hp, padicValTop_pow hp, padicValTop_neg, padicValTop_one,
      smul_zero, zero_add, hp2_val,
      show (2 * m + 1 : ℚ) = ((2 * m + 1 : ℕ) : ℚ) by push_cast; ring,
      padicValTop_natCast_of_ne_zero p (show 2 * m + 1 ≠ 0 by omega),
      padicValTop_natCast_of_ne_zero p hc_ne]
    abel
  rcases eq_or_ne r 0 with rfl | hrne
  · simp [rodriguesLegendreQ_odd_eval]
  · rw [rodriguesLegendreQ_odd_eval]
    rw [padicValTop_sum_add_eq_first hp _ _ (Finset.mem_range.mpr (Nat.succ_pos m))]
    · exact hval1
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp hj
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      rw [hval1]
      have hterm_ne :
          (rodriguesLegendreQ (2 * m + 1)).coeff (2 * j + 1) * r ^ (2 * j + 1) ≠ 0 := by
        rw [coeff_rodriguesLegendreQ_odd hjm]
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_)
          (pow_ne_zero _ hrne)
        · exact Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
        · exact Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
      have hv_eq := congrArg (padicValTop p) (odd_term_cofactor_eq hjm r)
      rw [padicValTop_mul hp (((2 * j + 1)! : ℚ)), padicValTop_of_ne_zero p hterm_ne] at hv_eq
      simp only [padicValTop_mul hp, padicValTop_pow hp, padicValTop_neg, padicValTop_one,
        smul_zero, zero_add, hp2_val,
        padicValTop_natCast_of_ne_zero p (Nat.factorial_ne_zero (2 * j + 1)),
        show (2 * m + 1 : ℚ) = ((2 * m + 1 : ℕ) : ℚ) by push_cast; ring,
        padicValTop_natCast_of_ne_zero p (show 2 * m + 1 ≠ 0 by omega),
        padicValTop_natCast_of_ne_zero p hc_ne,
        padicValTop_natCast_of_ne_zero p (oddCofactor_pos hjm).ne',
        padicValTop_of_ne_zero p hrne] at hv_eq
      rw [← WithTop.coe_nsmul] at hv_eq
      simp only [← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_eq_coe] at hv_eq
      rw [nsmul_eq_mul] at hv_eq
      have hrl1 : (1 : ℤ) ≤ padicValRat p r := by
        rwa [padicValTop_of_ne_zero p hrne, ← WithTop.coe_one, WithTop.coe_le_coe] at hr
      have hle_fac := multiplicity_two_mul_add_one_factorial_le hp hj1
      have hle_fac_z : (multiplicity p (2 * j + 1)! : ℤ) ≤ ((2 * j : ℕ) : ℤ) - 1 := by omega
      have hmul_le : ((2 * j : ℕ) : ℤ) * 1 ≤ ((2 * j : ℕ) : ℤ) * padicValRat p r :=
        mul_le_mul_of_nonneg_left hrl1 (by omega)
      have hcof_z : (0 : ℤ) ≤ multiplicity p (oddCofactor m j) := Int.natCast_nonneg _
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hv_eq
      rw [padicValTop_of_ne_zero p hrne, padicValTop_of_ne_zero p hterm_ne]
      simp only [← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_lt_coe]
      omega

/-- Binary (`p = 2`) odd-degree `2`-adic valuation of `Q_{2m + 1}(r)` for `ν_2(r) ≥ 1`:
`ν_2(Q_{2m + 1}(r)) = 1 + ν_2(r) + ν_2(C(2m, m))`. -/
theorem padicValTop_rodriguesLegendreQ_odd_two {r : ℚ} (hr : 1 ≤ padicValTop 2 r) (m : ℕ) :
    padicValTop 2 ((rodriguesLegendreQ (2 * m + 1)).eval r) =
      1 + padicValTop 2 r + (multiplicity 2 ((2 * m).choose m) : WithTop ℤ) := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have hc_ne : (2 * m).choose m ≠ 0 := Nat.choose_ne_zero (by omega)
  have hp2_val : padicValTop 2 (2 : ℚ) = 1 := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by rfl, padicValTop_self hp]
  have hv2_odd : padicValTop 2 (2 * m + 1 : ℚ) = 0 := by
    have hndvd : ¬ (2 : ℕ) ∣ 2 * m + 1 := by omega
    rw [show (2 * m + 1 : ℚ) = ((2 * m + 1 : ℕ) : ℚ) by push_cast; ring,
      padicValTop_natCast_of_ne_zero 2 (by omega), multiplicity_eq_zero_of_not_dvd hndvd,
      Nat.cast_zero]
  have hval1 :
      padicValTop 2 ((rodriguesLegendreQ (2 * m + 1)).coeff (2 * 0 + 1) * r ^ (2 * 0 + 1)) =
        1 + padicValTop 2 r + (multiplicity 2 ((2 * m).choose m) : WithTop ℤ) := by
    rw [mul_zero, zero_add, pow_one, coeff_rodriguesLegendreQ_odd_one]
    simp only [padicValTop_mul hp, padicValTop_pow hp, padicValTop_neg, padicValTop_one,
      smul_zero, zero_add, hp2_val, hv2_odd, add_zero, padicValTop_natCast_of_ne_zero 2 hc_ne]
    abel
  rcases eq_or_ne r 0 with rfl | hrne
  · simp [rodriguesLegendreQ_odd_eval]
  · rw [rodriguesLegendreQ_odd_eval]
    rw [padicValTop_sum_add_eq_first hp _ _ (Finset.mem_range.mpr (Nat.succ_pos m))]
    · exact hval1
    · intro j hj hj0
      rw [Finset.mem_range] at hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp hj
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      rw [hval1]
      have hterm_ne :
          (rodriguesLegendreQ (2 * m + 1)).coeff (2 * j + 1) * r ^ (2 * j + 1) ≠ 0 := by
        rw [coeff_rodriguesLegendreQ_odd hjm]
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_)
          (pow_ne_zero _ hrne)
        · exact Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
        · exact Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
      have hv_eq := congrArg (padicValTop 2) (odd_term_cofactor_eq hjm r)
      rw [padicValTop_mul hp (((2 * j + 1)! : ℚ)), padicValTop_of_ne_zero 2 hterm_ne] at hv_eq
      simp only [padicValTop_mul hp, padicValTop_pow hp, padicValTop_neg, padicValTop_one,
        smul_zero, zero_add, hp2_val, hv2_odd, add_zero,
        padicValTop_natCast_of_ne_zero 2 (Nat.factorial_ne_zero (2 * j + 1)),
        padicValTop_natCast_of_ne_zero 2 hc_ne,
        padicValTop_natCast_of_ne_zero 2 (oddCofactor_pos hjm).ne',
        padicValTop_of_ne_zero 2 hrne] at hv_eq
      rw [← WithTop.coe_nsmul] at hv_eq
      simp only [← WithTop.coe_one, ← WithTop.coe_natCast, ← WithTop.coe_add,
        WithTop.coe_eq_coe] at hv_eq
      rw [nsmul_eq_mul] at hv_eq
      have hrl1 : (1 : ℤ) ≤ padicValRat 2 r := by
        rwa [padicValTop_of_ne_zero 2 hrne, ← WithTop.coe_one, WithTop.coe_le_coe] at hr
      have hle_fac := multiplicity_two_mul_add_one_factorial_le hp hj1
      have hle_fac_z : (multiplicity 2 (2 * j + 1)! : ℤ) ≤ ((2 * j : ℕ) : ℤ) - 1 := by omega
      have hmul_le : ((2 * j : ℕ) : ℤ) * 1 ≤ ((2 * j : ℕ) : ℤ) * padicValRat 2 r :=
        mul_le_mul_of_nonneg_left hrl1 (by omega)
      have hcof_z : (0 : ℤ) ≤ multiplicity 2 (oddCofactor m j) := Int.natCast_nonneg _
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hv_eq
      rw [padicValTop_of_ne_zero 2 hrne, padicValTop_of_ne_zero 2 hterm_ne]
      simp only [← WithTop.coe_one, ← WithTop.coe_natCast, ← WithTop.coe_add,
        WithTop.coe_lt_coe]
      omega

/-- Combined odd-degree `p`-adic valuation of `Q_{2m + 1}(r)` for every prime `p` and every
`r : ℚ` with `ν_p(r) ≥ 1`. -/
theorem padicValTop_rodriguesLegendreQ_odd {p : ℕ} (hp : p.Prime) {r : ℚ}
    (hr : 1 ≤ padicValTop p r) (m : ℕ) :
    padicValTop p ((rodriguesLegendreQ (2 * m + 1)).eval r) =
      if 3 ≤ p then
        padicValTop p r + (multiplicity p (2 * m + 1) : WithTop ℤ) +
          (multiplicity p ((2 * m).choose m) : WithTop ℤ)
      else
        1 + padicValTop p r + (multiplicity p ((2 * m).choose m) : WithTop ℤ) := by
  by_cases hp3 : 3 ≤ p
  · simp only [hp3, ↓reduceIte]
    exact padicValTop_rodriguesLegendreQ_odd_of_three_le hp hp3 hr m
  · have hp2 : p = 2 := by
      have := hp.two_le
      omega
    subst hp2
    simp only [hp3, ↓reduceIte]
    exact padicValTop_rodriguesLegendreQ_odd_two hr m

end CoreLemmas

end Papers.arxiv_2505_08935
