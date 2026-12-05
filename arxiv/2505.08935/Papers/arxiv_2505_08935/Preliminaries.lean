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

public import PaperLib.Combinatorics.Enumerative.WeightedDelannoy.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.LegendreBinomial
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Digits
import TauCeti.NumberTheory.Padics.PadicValRat

/-!
# Preliminaries on Extended `p`-adic Valuations, Legendre Polynomials, and Cigler Polynomials

This module establishes the shared valuation infrastructure and background identities for the
formalization of Alekseyev–Amdeberhan–Shallit–Vukusic (*On the $p$-adic valuations of values of
Legendre polynomials*, `arXiv:2505.08935`):

- the extended `p`-adic valuation `Papers.arxiv_2505_08935.padicValTop` valued in `WithTop ℤ`
  (agreeing with `padicValRat` on `ℚˣ` and sending `0 ↦ ⊤`), together with its multiplicative,
  division, and ultrametric finset-sum API;
- Legendre's factorial valuation formulas (`\eqref{leg1}` and `\eqref{leg2}`), Kummer's
  binomial valuation formula (`\eqref{eq:Kummer_nnover2}`), and the base-`p` digit-sum shift
  identity (`\eqref{eq:Sp_pna}`);
- the odd-index valuation lemma relating
  `ν_p(2m + 1) + ν_p(C(2m, m))`, `ν_p(m + 1) + ν_p(C(2m + 1, m))`, and base-`p` digit sums;
- central Delannoy evaluations `P_n(3) = a(n)` (`\eqref{leg}`), the Cigler polynomials
  `M_n(x)` (`\eqref{eq:Cigler_def}`) and Möbius identity `M_n(x) = (2 - x)^n P_n(x / (2 - x))`
  (`\eqref{eq:MA}`), the cleared-denominator polynomials `Q_n(x) = 2^n P_n(x)`
  (`\eqref{eq:def_Q}`), and the open Franel-cube conjecture predicate (`franelCubeSumConjecture`).

## Main declarations

- `Papers.arxiv_2505_08935.padicValTop`, `Papers.arxiv_2505_08935.padicValTop_def`,
  `Papers.arxiv_2505_08935.padicValTop_zero`,
  `Papers.arxiv_2505_08935.padicValTop_of_ne_zero`,
  `Papers.arxiv_2505_08935.padicValTop_mul`, `Papers.arxiv_2505_08935.padicValTop_div`,
  `Papers.arxiv_2505_08935.min_le_padicValTop_add`,
  `Papers.arxiv_2505_08935.padicValTop_add_eq_of_lt`,
  `Papers.arxiv_2505_08935.padicValTop_sum_add_eq_first`.
- `Papers.arxiv_2505_08935.legendre_multiplicity_factorial`,
  `Papers.arxiv_2505_08935.legendre_multiplicity_factorial_digitSum`,
  `Papers.arxiv_2505_08935.legendre_multiplicity_factorial_rat`,
  `Papers.arxiv_2505_08935.kummer_multiplicity_choose`,
  `Papers.arxiv_2505_08935.sum_digits_mul_add`,
  `Papers.arxiv_2505_08935.multiplicity_two_mul_add_one_add_choose`.
- `Papers.arxiv_2505_08935.centralDelannoyNumber_eq_sum_choose_mul`,
  `Papers.arxiv_2505_08935.legendre_eval_three_eq_centralDelannoyNumber`,
  `Papers.arxiv_2505_08935.ciglerPoly`,
  `Papers.arxiv_2505_08935.ciglerPoly_eval_eq_mul_legendre`,
  `Papers.arxiv_2505_08935.rodriguesLegendreQ`,
  `Papers.arxiv_2505_08935.rodriguesLegendreQ_even_eval`,
  `Papers.arxiv_2505_08935.rodriguesLegendreQ_odd_eval`,
  `Papers.arxiv_2505_08935.franelCubeSum`,
  `Papers.arxiv_2505_08935.franelCubeSumConjecture`.

## Source correspondence

- `legendre.tex`:
  - Section 1 (`ν_p(0) := +∞`, `\eqref{leg1}`, `\eqref{leg2}`).
  - Section 2 (`\eqref{leg}`, `\eqref{eq:Cigler_def}`, open Conjecture on `ν_3(∑ C(n,k)^3 2^k)`).
  - Section 4 (`\eqref{useful}`, `\eqref{eq:Rodrigues}`, `\eqref{eq:Rodrigues_Cigler}`,
    `\eqref{eq:Kummer_nnover2}`, `\eqref{eq:Sp_pna}`, `\eqref{eq:def_Q}`).
  - Section 5 (`\eqref{eq:MA}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_08935

open Polynomial PaperLib
open scoped Nat

/-! ### Extended `p`-adic valuation in `WithTop ℤ` -/

section PadicValTopAPI

/-- The extended `p`-adic valuation on `ℚ`, equal to `⊤` at `0` and to `(padicValRat p r : ℤ)`
for `r ≠ 0`. -/
noncomputable def padicValTop (p : ℕ) (r : ℚ) : WithTop ℤ :=
  if r = 0 then ⊤ else (padicValRat p r : WithTop ℤ)

/-- Definitional unfolding of `padicValTop`. -/
theorem padicValTop_def (p : ℕ) (r : ℚ) :
    padicValTop p r = if r = 0 then ⊤ else (padicValRat p r : WithTop ℤ) :=
  rfl

@[simp]
theorem padicValTop_zero (p : ℕ) : padicValTop p 0 = ⊤ := by
  simp [padicValTop_def]

theorem padicValTop_of_ne_zero (p : ℕ) {r : ℚ} (hr : r ≠ 0) :
    padicValTop p r = (padicValRat p r : WithTop ℤ) :=
  ite_eq_right (fun h ↦ absurd h hr)

@[simp]
theorem padicValTop_one (p : ℕ) : padicValTop p 1 = 0 := by
  rw [padicValTop_of_ne_zero p one_ne_zero, padicValRat.one, WithTop.coe_zero]

@[simp]
theorem padicValTop_neg (p : ℕ) (r : ℚ) : padicValTop p (-r) = padicValTop p r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicValTop_of_ne_zero p (neg_ne_zero.mpr hr), padicValTop_of_ne_zero p hr,
      padicValRat.neg]

@[simp]
theorem padicValTop_abs (p : ℕ) (r : ℚ) : padicValTop p |r| = padicValTop p r := by
  rcases abs_choice r with h | h <;> rw [h]
  exact padicValTop_neg p r

@[simp]
theorem padicValTop_eq_top_iff (p : ℕ) (r : ℚ) : padicValTop p r = ⊤ ↔ r = 0 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · simp [padicValTop_of_ne_zero p hr, hr]

theorem padicValTop_ne_top_iff (p : ℕ) (r : ℚ) : padicValTop p r ≠ ⊤ ↔ r ≠ 0 :=
  (padicValTop_eq_top_iff p r).ne

theorem padicValTop_natCast_of_ne_zero (p : ℕ) {n : ℕ} (hn : n ≠ 0) :
    padicValTop p n = (multiplicity p n : WithTop ℤ) := by
  rw [padicValTop_of_ne_zero p (Nat.cast_ne_zero.mpr hn), padicValRat.of_nat,
    WithTop.coe_natCast]

theorem padicValTop_intCast_of_ne_zero (p : ℕ) {z : ℤ} (hz : z ≠ 0) :
    padicValTop p z = (padicValInt p z : WithTop ℤ) := by
  rw [padicValTop_of_ne_zero p (Int.cast_ne_zero.mpr hz), padicValRat.of_int,
    WithTop.coe_natCast]

@[simp]
theorem padicValTop_self {p : ℕ} (hp : p.Prime) : padicValTop p p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValTop_natCast_of_ne_zero p hp.ne_zero, Nat.Prime.multiplicity_self, Nat.cast_one]

theorem padicValTop_mul {p : ℕ} (hp : p.Prime) (q r : ℚ) :
    padicValTop p (q * r) = padicValTop p q + padicValTop p r := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rw [padicValTop_of_ne_zero p (mul_ne_zero hq hr), padicValTop_of_ne_zero p hq,
    padicValTop_of_ne_zero p hr, padicValRat.mul hq hr, WithTop.coe_add]

theorem padicValTop_pow {p : ℕ} (hp : p.Prime) (q : ℚ) (n : ℕ) :
    padicValTop p (q ^ n) = n • padicValTop p q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, padicValTop_mul hp, ih, succ_nsmul]

theorem padicValTop_inv {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : q ≠ 0) :
    padicValTop p q⁻¹ = ((-padicValRat p q : ℤ) : WithTop ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValTop_of_ne_zero p (inv_ne_zero hq), padicValRat.inv]

theorem padicValTop_div {p : ℕ} (hp : p.Prime) (q : ℚ) {r : ℚ} (hr : r ≠ 0) :
    padicValTop p (q / r) = padicValTop p q + ((-padicValRat p r : ℤ) : WithTop ℤ) := by
  rw [div_eq_mul_inv, padicValTop_mul hp, padicValTop_inv hp hr]

theorem padicValTop_div_two_pow {p : ℕ} (hp : p.Prime) (q : ℚ) (n : ℕ) :
    padicValTop p (q / 2 ^ n) =
      padicValTop p q + if p = 2 then (-(n : ℤ) : WithTop ℤ) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow : (2 : ℚ) ^ n ≠ 0 := by positivity
  rw [padicValTop_div hp q hpow, padicValRat.pow]
  norm_cast
  by_cases hp2 : p = 2
  · subst hp2
    simp
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simp [hp2, multiplicity_primes hp2]

theorem min_le_padicValTop_add {p : ℕ} (hp : p.Prime) (q r : ℚ) :
    min (padicValTop p q) (padicValTop p r) ≤ padicValTop p (q + r) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne (q + r) 0 with hqr | hqr
  · rw [hqr, padicValTop_zero]
    exact le_top
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  rw [padicValTop_of_ne_zero p hqr, padicValTop_of_ne_zero p hq, padicValTop_of_ne_zero p hr]
  exact WithTop.coe_le_coe.mpr (padicValRat.min_le_padicValRat_add hqr)

theorem padicValTop_add_eq_of_lt {p : ℕ} (hp : p.Prime) {q r : ℚ}
    (hlt : padicValTop p q < padicValTop p r) :
    padicValTop p (q + r) = padicValTop p q := by
  have : Fact p.Prime := ⟨hp⟩
  have hq : q ≠ 0 := by
    intro h0
    rw [h0, padicValTop_zero] at hlt
    exact not_top_lt hlt
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hqr : q + r ≠ 0 := by
    intro h0
    have hneg : r = -q := eq_neg_of_add_eq_zero_right h0
    rw [hneg, padicValTop_neg] at hlt
    exact lt_irrefl _ hlt
  rw [padicValTop_of_ne_zero p hqr, padicValTop_of_ne_zero p hq]
  rw [padicValTop_of_ne_zero p hq, padicValTop_of_ne_zero p hr, WithTop.coe_lt_coe] at hlt
  exact congrArg WithTop.some (padicValRat.add_eq_of_lt hqr hq hr hlt)

theorem padicValTop_lt_finset_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (g : ι → ℚ) {v : ℤ} (h : ∀ i ∈ s, (v : WithTop ℤ) < padicValTop p (g i)) :
    (v : WithTop ℤ) < padicValTop p (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, padicValTop_zero]
    exact WithTop.coe_lt_top v
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    have ha : (v : WithTop ℤ) < padicValTop p (g a) := h a (Finset.mem_insert_self a s)
    have hs : (v : WithTop ℤ) < padicValTop p (∑ i ∈ s, g i) :=
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    exact lt_of_lt_of_le (lt_min ha hs) (min_le_padicValTop_add hp (g a) (∑ i ∈ s, g i))

/-- If one term `i₀ ∈ s` has strictly smaller extended `p`-adic valuation than every other
term in `s`, then the extended valuation of `∑ i ∈ s, g i` equals that of `g i₀`. -/
theorem padicValTop_sum_add_eq_first {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (g : ι → ℚ) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (h : ∀ i ∈ s, i ≠ i₀ → padicValTop p (g i₀) < padicValTop p (g i)) :
    padicValTop p (∑ i ∈ s, g i) = padicValTop p (g i₀) := by
  classical
  rw [← Finset.add_sum_erase s g hi₀]
  rcases eq_or_ne (g i₀) 0 with h0 | hne
  · have hemp : s.erase i₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      have hi' := Finset.mem_erase.mp hi
      have hlt := h i hi'.2 hi'.1
      rw [h0, padicValTop_zero] at hlt
      exact not_top_lt hlt
    rw [hemp, Finset.sum_empty, add_zero]
  · have hlt : padicValTop p (g i₀) < padicValTop p (∑ i ∈ s.erase i₀, g i) := by
      rw [padicValTop_of_ne_zero p hne]
      refine padicValTop_lt_finset_sum hp (s.erase i₀) g fun i hi ↦ ?_
      have hi' := Finset.mem_erase.mp hi
      simpa [padicValTop_of_ne_zero p hne] using h i hi'.2 hi'.1
    exact padicValTop_add_eq_of_lt hp hlt

end PadicValTopAPI

/-! ### Factorial, Binomial, and Digit-Sum Identities -/

section ValuationsAndDigits

/-- **Legendre's first factorial valuation formula**: the `p`-adic valuation of `n!` equals
`∑ i ∈ Ico 1 b, ⌊n / p ^ i⌋` whenever `Nat.log p n < b`. -/
theorem legendre_multiplicity_factorial {p : ℕ} (hp : p.Prime) {n b : ℕ}
    (hnb : Nat.log p n < b) :
    multiplicity p (n !) = ∑ i ∈ Finset.Ico 1 b, n / p ^ i :=
  @multiplicity_factorial p n b ⟨hp⟩ hnb

/-- **Legendre's digit-sum factorial valuation formula** over `ℕ`:
`(p - 1) * ν_p(n!) = n - s_p(n)`. -/
theorem legendre_multiplicity_factorial_digitSum {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) * multiplicity p (n !) = n - (p.digits n).sum :=
  hp.sub_one_mul_multiplicity_factorial

/-- **Legendre's digit-sum factorial valuation formula** over `ℚ`:
`ν_p(n!) = (n - s_p(n)) / (p - 1)`. -/
theorem legendre_multiplicity_factorial_rat {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (multiplicity p (n !) : ℚ) = ((n : ℚ) - (p.digits n).sum) / (p - 1) := by
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.one_lt.ne')
  have hnat := legendre_multiplicity_factorial_digitSum hp n
  have hq : ((p - 1 : ℕ) : ℚ) * (multiplicity p (n !) : ℚ) =
      ((n - (p.digits n).sum : ℕ) : ℚ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hp.one_lt.le, Nat.cast_sub (Nat.digit_sum_le p n), Nat.cast_one] at hq
  exact (eq_div_iff hp1).mpr (by rw [mul_comm]; exact hq)

/-- **Kummer's binomial valuation formula** over `ℚ` for `k ≤ n`:
`ν_p(C(n, k)) = (s_p(k) + s_p(n - k) - s_p(n)) / (p - 1)`. -/
theorem kummer_multiplicity_choose {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    (multiplicity p (n.choose k) : ℚ) =
      (((p.digits k).sum : ℚ) + (p.digits (n - k)).sum - (p.digits n).sum) / (p - 1) := by
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.one_lt.ne')
  have hnat := @sub_one_mul_multiplicity_choose_eq_sub_sum_digits p k n ⟨hp⟩ hkn
  have hsum : (p.digits n).sum ≤ (p.digits k).sum + (p.digits (n - k)).sum := by
    have hmul : n ! = n.choose k * (k ! * (n - k)!) := by
      rw [← mul_assoc]
      exact (Nat.choose_mul_factorial_mul_factorial hkn).symm
    have heq : (p - 1) * multiplicity p (n !) =
        (p - 1) * multiplicity p (n.choose k) +
          (p - 1) * multiplicity p (k !) + (p - 1) * multiplicity p ((n - k)!) := by
      have : Fact p.Prime := ⟨hp⟩
      rw [hmul, Nat.multiplicity_mul (Nat.choose_ne_zero hkn)
          (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)),
        Nat.multiplicity_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
      ring
    have hleg_n := hp.sub_one_mul_multiplicity_factorial (n := n)
    have hleg_k := hp.sub_one_mul_multiplicity_factorial (n := k)
    have hleg_nk := hp.sub_one_mul_multiplicity_factorial (n := n - k)
    have hdn := Nat.digit_sum_le p n
    have hdk := Nat.digit_sum_le p k
    have hdnk := Nat.digit_sum_le p (n - k)
    omega
  have hq : ((p - 1 : ℕ) : ℚ) * (multiplicity p (n.choose k) : ℚ) =
      (((p.digits k).sum + (p.digits (n - k)).sum - (p.digits n).sum : ℕ) : ℚ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hp.one_lt.le, Nat.cast_sub hsum, Nat.cast_add, Nat.cast_one] at hq
  exact (eq_div_iff hp1).mpr (by rw [mul_comm]; exact hq)

/-- Base-`p` digit sum of `n * p + a` for `a < p`:
`s_p(n * p + a) = s_p(n) + a`. -/
theorem sum_digits_mul_add {p : ℕ} (n : ℕ) {a : ℕ} (ha : a < p) :
    (p.digits (n * p + a)).sum = (p.digits n).sum + a := by
  rw [Nat.mul_comm n p, Nat.add_comm (p * n) a, Nat.sum_digits_add_mul ha n, Nat.add_comm a]

/-- Digit sum of `k + 1` when `p ∤ k + 1`: `s_p(k + 1) = s_p(k) + 1`. -/
private lemma sum_digits_add_one_of_not_dvd {p k : ℕ} (hp : p.Prime) (hdvd : ¬ p ∣ k + 1) :
    (p.digits (k + 1)).sum = (p.digits k).sum + 1 := by
  have hp_pos : 0 < p := hp.pos
  have hrem_ne : (k + 1) % p ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hdvd
  have hmod_le : k % p < p := Nat.mod_lt _ hp_pos
  have hrem : k % p + 1 < p := by
    have hsucc : (k + 1) % p = (k % p + 1) % p := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt]
    by_contra! hge
    have heq : k % p + 1 = p := by omega
    rw [heq, Nat.mod_self] at hsucc
    exact hrem_ne hsucc
  have hdivmod : k / p * p + k % p = k := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hdec1 : k + 1 = k / p * p + (k % p + 1) := by
    rw [← add_assoc, hdivmod]
  rw [hdec1, sum_digits_mul_add _ hrem]
  conv_rhs => rw [← hdivmod, sum_digits_mul_add _ hmod_le]
  ring

/-- Odd-index central-binomial valuation identity, combinatorial part:
for every prime `p` and `m : ℕ`,
`ν_p(2m + 1) + ν_p(C(2m, m)) = ν_p(m + 1) + ν_p(C(2m + 1, m))`. -/
theorem multiplicity_two_mul_add_one_add_choose_eq (p m : ℕ) (hp : p.Prime) :
    multiplicity p (2 * m + 1) + multiplicity p ((2 * m).choose m) =
      multiplicity p (m + 1) + multiplicity p ((2 * m + 1).choose m) := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (2 * m).choose m * m ! * m ! = (2 * m)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
    rwa [show 2 * m - m = m by omega] at h
  have h2 : (2 * m + 1).choose m * m ! * (m + 1)! = (2 * m + 1)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m + 1) (k := m) (by omega)
    rwa [show 2 * m + 1 - m = m + 1 by omega] at h
  have hid : (2 * m + 1) * (2 * m).choose m = (m + 1) * (2 * m + 1).choose m := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos m))
    calc
      (2 * m + 1) * (2 * m).choose m * (m ! * m !)
        = (2 * m + 1) * ((2 * m).choose m * m ! * m !) := by ring
      _ = (2 * m + 1) * (2 * m)! := by rw [h1]
      _ = (2 * m + 1)! := (Nat.factorial_succ (2 * m)).symm
      _ = (2 * m + 1).choose m * m ! * (m + 1)! := h2.symm
      _ = (m + 1) * (2 * m + 1).choose m * (m ! * m !) := by
          rw [Nat.factorial_succ m]; ring
  have hl1 : 2 * m + 1 ≠ 0 := by omega
  have hl2 : (2 * m).choose m ≠ 0 := Nat.choose_ne_zero (by omega)
  have hr1 : m + 1 ≠ 0 := by omega
  have hr2 : (2 * m + 1).choose m ≠ 0 := Nat.choose_ne_zero (by omega)
  have hmul := congrArg (multiplicity p) hid
  rw [Nat.multiplicity_mul hl1 hl2, Nat.multiplicity_mul hr1 hr2] at hmul
  exact hmul

/-- Odd-index central-binomial valuation identity over `ℚ`:
for every prime `p` and `m : ℕ`,
`ν_p(2m + 1) + ν_p(C(2m, m)) = ν_p(m + 1) + ν_p(C(2m + 1, m))`
and this common value equals `(2 s_p(m) - s_p(2m + 1) + 1) / (p - 1)`. -/
theorem multiplicity_two_mul_add_one_add_choose {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (multiplicity p (2 * m + 1) : ℚ) + multiplicity p ((2 * m).choose m) =
        (multiplicity p (m + 1) : ℚ) + multiplicity p ((2 * m + 1).choose m) ∧
      (multiplicity p (m + 1) : ℚ) + multiplicity p ((2 * m + 1).choose m) =
        (2 * ((p.digits m).sum : ℚ) - (p.digits (2 * m + 1)).sum + 1) / (p - 1) := by
  have hfirst :
      (multiplicity p (2 * m + 1) : ℚ) + multiplicity p ((2 * m).choose m) =
        (multiplicity p (m + 1) : ℚ) + multiplicity p ((2 * m + 1).choose m) := by
    exact_mod_cast multiplicity_two_mul_add_one_add_choose_eq p m hp
  refine ⟨hfirst, ?_⟩
  by_cases hdvd : p ∣ 2 * m + 1
  · have hndvd : ¬ p ∣ m + 1 := by
      intro h1
      have h2 : p ∣ 2 * (m + 1) - (2 * m + 1) := Nat.dvd_sub (dvd_mul_of_dvd_right h1 2) hdvd
      rw [show 2 * (m + 1) - (2 * m + 1) = 1 by omega] at h2
      exact hp.ne_one (Nat.dvd_one.mp h2)
    have hvm1 : multiplicity p (m + 1) = 0 := multiplicity_eq_zero_of_not_dvd hndvd
    have hkum := kummer_multiplicity_choose hp (n := 2 * m + 1) (k := m) (by omega)
    have hs := sum_digits_add_one_of_not_dvd hp hndvd
    rw [hvm1, Nat.cast_zero, zero_add, hkum, show 2 * m + 1 - m = m + 1 by omega, hs,
      Nat.cast_add, Nat.cast_one]
    ring
  · have hv2m1 : multiplicity p (2 * m + 1) = 0 := multiplicity_eq_zero_of_not_dvd hdvd
    have hkum := kummer_multiplicity_choose hp (n := 2 * m) (k := m) (by omega)
    have hs := sum_digits_add_one_of_not_dvd hp hdvd
    rw [← hfirst, hv2m1, Nat.cast_zero, zero_add, hkum, show 2 * m - m = m by omega, hs,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Integer equality form of the odd-index central-binomial valuation identity avoiding division by
`p - 1`: `(p - 1) * (ν_p(2m + 1) + ν_p(C(2m, m))) = 2 * s_p(m) + 1 - s_p(2m + 1)`. -/
theorem sub_one_mul_multiplicity_two_mul_add_one_add_choose {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((p : ℤ) - 1) * (multiplicity p (2 * m + 1) + multiplicity p ((2 * m).choose m)) =
      2 * (p.digits m).sum + 1 - (p.digits (2 * m + 1)).sum := by
  have hp1 : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.one_lt.ne')
  obtain ⟨h1, h2⟩ := multiplicity_two_mul_add_one_add_choose hp m
  refine Rat.intCast_inj.mp ?_
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]
  rw [h1, h2, mul_div_cancel₀ _ hp1]
  ring

end ValuationsAndDigits

/-! ### Central Delannoy Numbers, Legendre Evaluation at `3`, Cigler Polynomials, and `Q_n` -/

section PolynomialIdentities

/-- **Central Delannoy binomial-sum formula**:
`a(n) = ∑ k ∈ range (n + 1), C(n, k) * C(n + k, k)`. -/
theorem centralDelannoyNumber_eq_sum_choose_mul (n : ℕ) :
    Nat.centralDelannoyNumber n =
      ∑ k ∈ Finset.range (n + 1), n.choose k * (n + k).choose k := by
  rw [Nat.centralDelannoyNumber_def, Nat.delannoyNumber_eq_sum_range_choose_mul_choose]
  simp only [min_self]
  rw [← Finset.sum_range_reflect (fun k ↦ n.choose k * (n + k).choose k) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsymm : (n + (n - k)).choose (n - k) = (n + (n - k)).choose n := by
    conv_rhs => rw [← Nat.choose_symm (Nat.le_add_right n (n - k)), Nat.add_sub_cancel_left]
  rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm hkn, hsymm,
    show n + (n - k) = n + n - k by omega, mul_comm]

/-- Evaluating the Legendre polynomial `P_n` at `3` yields the `n`-th central Delannoy number:
`P_n(3) = a(n)`. -/
theorem legendre_eval_three_eq_centralDelannoyNumber (n : ℕ) :
    (Polynomial.legendre n).eval 3 = Nat.centralDelannoyNumber n := by
  rw [Polynomial.legendre_eval_eq_sum_choose_mul n 3, centralDelannoyNumber_eq_sum_choose_mul,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  norm_num [mul_assoc]

/-- The **Cigler polynomial** `M_n(X) := ∑ k ∈ range (n + 1), C(n, k)^2 * (X - 1)^k`. -/
noncomputable def ciglerPoly (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℚ) ^ 2) * (X - 1) ^ k

/-- Definitional unfolding of `ciglerPoly`. -/
theorem ciglerPoly_def (n : ℕ) :
    ciglerPoly n =
      ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℚ) ^ 2) * (X - 1) ^ k :=
  rfl

/-- Pointwise evaluation of the Cigler polynomial `M_n(x)` over `ℚ`. -/
theorem ciglerPoly_eval (n : ℕ) (x : ℚ) :
    (ciglerPoly n).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) ^ 2 * (x - 1) ^ k := by
  simp [ciglerPoly_def, eval_finsetSum]

/-- **Möbius relation between Cigler and Legendre polynomials**:
for every `x ≠ 2` in `ℚ`, `M_n(x) = (2 - x)^n P_n(x / (2 - x))`. -/
theorem ciglerPoly_eval_eq_mul_legendre (n : ℕ) {x : ℚ} (hx : x ≠ 2) :
    (ciglerPoly n).eval x = (2 - x) ^ n * (Polynomial.legendre n).eval (x / (2 - x)) := by
  have h2x : 2 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [ciglerPoly_eval, Polynomial.legendre_eval_eq_sum_choose_sq]
  rw [mul_div_assoc', eq_comm, div_eq_iff (by positivity)]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : x / (2 - x) - 1 = 2 * (x - 1) / (2 - x) := by
    rw [div_sub_one h2x]
    ring
  have hadd : x / (2 - x) + 1 = 2 / (2 - x) := by
    rw [div_add_one h2x]
    ring
  rw [hsub, hadd, div_pow, div_pow, mul_pow]
  have hpow2 : (2 : ℚ) ^ k * (2 : ℚ) ^ (n - k) = 2 ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  have hpowx : (2 - x) ^ k * (2 - x) ^ (n - k) = (2 - x) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  calc
    (2 - x) ^ n *
        ((n.choose k : ℚ) ^ 2 * ((2 : ℚ) ^ k * (x - 1) ^ k / (2 - x) ^ k) *
          ((2 : ℚ) ^ (n - k) / (2 - x) ^ (n - k)))
      = (n.choose k : ℚ) ^ 2 * (x - 1) ^ k * ((2 : ℚ) ^ k * (2 : ℚ) ^ (n - k)) *
          ((2 - x) ^ n / ((2 - x) ^ k * (2 - x) ^ (n - k))) := by ring
    _ = (n.choose k : ℚ) ^ 2 * (x - 1) ^ k * 2 ^ n * 1 := by
      rw [hpow2, hpowx, div_self (pow_ne_zero n h2x)]
    _ = (n.choose k : ℚ) ^ 2 * (x - 1) ^ k * 2 ^ n := mul_one _

/-- The cleared-denominator Legendre polynomial `Q_n(X) := 2^n P_n(X)`. -/
noncomputable def rodriguesLegendreQ (n : ℕ) : ℚ[X] :=
  C (2 ^ n : ℚ) * Polynomial.legendre n

/-- Definitional unfolding of `rodriguesLegendreQ`. -/
theorem rodriguesLegendreQ_def (n : ℕ) :
    rodriguesLegendreQ n = C (2 ^ n : ℚ) * Polynomial.legendre n :=
  rfl

/-- Pointwise evaluation relation `Q_n(x) = 2^n P_n(x)`. -/
theorem rodriguesLegendreQ_eval (n : ℕ) (x : ℚ) :
    (rodriguesLegendreQ n).eval x = 2 ^ n * (Polynomial.legendre n).eval x := by
  simp [rodriguesLegendreQ_def]

/-- Expanded alternating Rodrigues sum formula for `Q_n(X)`. -/
theorem rodriguesLegendreQ_eq_sum_rodrigues (n : ℕ) :
    rodriguesLegendreQ n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        C ((-1 : ℚ) ^ k * n.choose k * (2 * n - 2 * k).choose n) * X ^ (n - 2 * k) :=
  Polynomial.two_pow_mul_legendre_eq_sum_rodrigues n

/-- Even-degree evaluation `Q_{2m}(x) = ∑ j ≤ m, a_{2j} x^{2j}` indexed by `j ∈ range (m + 1)`. -/
theorem rodriguesLegendreQ_even_eval (m : ℕ) (x : ℚ) :
    (rodriguesLegendreQ (2 * m)).eval x =
      ∑ j ∈ Finset.range (m + 1), (rodriguesLegendreQ (2 * m)).coeff (2 * j) * x ^ (2 * j) := by
  rw [rodriguesLegendreQ_eval, Polynomial.two_pow_mul_legendre_eval_eq_sum_rodrigues]
  rw [show 2 * m / 2 + 1 = m + 1 by omega]
  rw [← Finset.sum_range_reflect
    (fun k ↦ (-1 : ℚ) ^ k * (2 * m).choose k * (2 * (2 * m) - 2 * k).choose (2 * m) *
      x ^ (2 * m - 2 * k)) (m + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [rodriguesLegendreQ_def, Polynomial.coeff_two_pow_mul_legendre_even_even hjm]
  rw [show m + 1 - 1 - j = m - j by omega]
  rw [show 2 * m - 2 * (m - j) = 2 * j by omega]
  rw [show 2 * (2 * m) - 2 * (m - j) = 2 * m + 2 * j by omega]

/-- Odd-degree evaluation `Q_{2m + 1}(x) = ∑ j ≤ m, a_{2j + 1} x^{2j + 1}` indexed by
`j ∈ range (m + 1)`. -/
theorem rodriguesLegendreQ_odd_eval (m : ℕ) (x : ℚ) :
    (rodriguesLegendreQ (2 * m + 1)).eval x =
      ∑ j ∈ Finset.range (m + 1),
        (rodriguesLegendreQ (2 * m + 1)).coeff (2 * j + 1) * x ^ (2 * j + 1) := by
  rw [rodriguesLegendreQ_eval, Polynomial.two_pow_mul_legendre_eval_eq_sum_rodrigues]
  rw [show (2 * m + 1) / 2 + 1 = m + 1 by omega]
  rw [← Finset.sum_range_reflect
    (fun k ↦ (-1 : ℚ) ^ k * (2 * m + 1).choose k *
      (2 * (2 * m + 1) - 2 * k).choose (2 * m + 1) * x ^ (2 * m + 1 - 2 * k)) (m + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [rodriguesLegendreQ_def, Polynomial.coeff_two_pow_mul_legendre_odd_odd hjm]
  rw [show m + 1 - 1 - j = m - j by omega]
  rw [show 2 * m + 1 - 2 * (m - j) = 2 * j + 1 by omega]
  rw [show 2 * (2 * m + 1) - 2 * (m - j) = 2 * m + 2 * j + 2 by omega]

end PolynomialIdentities

/-! ### Open Franel-Cube Conjecture (`Conjecture 2`) -/

section OpenConjecture

/-- The Franel-type weighted cubic binomial sum `∑ k ≤ n, C(n, k)^3 * 2^k`. -/
def franelCubeSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k ^ 3 * 2 ^ k

/-- Definitional unfolding of `franelCubeSum`. -/
theorem franelCubeSum_def (n : ℕ) :
    franelCubeSum n = ∑ k ∈ Finset.range (n + 1), n.choose k ^ 3 * 2 ^ k :=
  rfl

/-- Every value `franelCubeSum n` is strictly positive (`≥ 1`), because the `k = 0` summand equals
`1`. -/
theorem franelCubeSum_pos (n : ℕ) : 0 < franelCubeSum n := by
  have hk0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  calc
    0 < n.choose 0 ^ 3 * 2 ^ 0 := by norm_num
    _ ≤ ∑ k ∈ Finset.range (n + 1), n.choose k ^ 3 * 2 ^ k :=
      Finset.single_le_sum (f := fun k ↦ n.choose k ^ 3 * 2 ^ k) (fun _ _ ↦ Nat.zero_le _) hk0

/-- Open `3`-adic valuation conjecture for weighted cubic Franel sums: for every `n : ℕ`,
`ν_3(∑ k ≤ n, C(n, k)^3 * 2^k) = s_3((n - 1) / 2) + 1` if `n ≡ 5 (mod 6)`, and
`s_3((n + 1) / 2)` otherwise. -/
def franelCubeSumConjecture : Prop :=
  ∀ n : ℕ,
    padicValTop 3 (franelCubeSum n) =
      if n % 6 = 5 then
        (((Nat.digits 3 ((n - 1) / 2)).sum + 1 : ℕ) : WithTop ℤ)
      else
        ((Nat.digits 3 ((n + 1) / 2)).sum : WithTop ℤ)

/-- Definitional unfolding of `franelCubeSumConjecture`. -/
theorem franelCubeSumConjecture_def :
    franelCubeSumConjecture =
      (∀ n : ℕ,
        padicValTop 3 (franelCubeSum n) =
          if n % 6 = 5 then
            (((Nat.digits 3 ((n - 1) / 2)).sum + 1 : ℕ) : WithTop ℤ)
          else
            ((Nat.digits 3 ((n + 1) / 2)).sum : WithTop ℤ)) :=
  rfl

/-- Equivalence between `franelCubeSumConjecture` and its finite `multiplicity 3` form. -/
theorem franelCubeSumConjecture_iff_multiplicity :
    franelCubeSumConjecture ↔
      ∀ n : ℕ,
        multiplicity 3 (franelCubeSum n) =
          if n % 6 = 5 then (Nat.digits 3 ((n - 1) / 2)).sum + 1
          else (Nat.digits 3 ((n + 1) / 2)).sum := by
  refine forall_congr' fun n ↦ ?_
  rw [padicValTop_natCast_of_ne_zero 3 (franelCubeSum_pos n).ne']
  by_cases h : n % 6 = 5
  · simp only [h, ↓reduceIte, ← WithTop.coe_natCast, WithTop.coe_eq_coe]
    norm_cast
  · simp only [h, ↓reduceIte, ← WithTop.coe_natCast, WithTop.coe_eq_coe]
    norm_cast

/-- Concrete verification of `franelCubeSum` and its `3`-adic valuation at small indices `n = 0..5`,
covering both the generic branch (`n = 0, 1, 2, 3, 4`) and the exceptional congruence class
`n ≡ 5 (mod 6)` (`n = 5`). -/
theorem franelCubeSum_small_cases :
    ∀ n ∈ ({0, 1, 2, 3, 4, 5} : Finset ℕ),
      multiplicity 3 (franelCubeSum n) =
        if n % 6 = 5 then (Nat.digits 3 ((n - 1) / 2)).sum + 1
        else (Nat.digits 3 ((n + 1) / 2)).sum := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h0 : multiplicity 3 (franelCubeSum 0) = 0 := by
    have hval : franelCubeSum 0 = 1 := by simp [franelCubeSum_def]
    simp [hval]
  have h1 : multiplicity 3 (franelCubeSum 1) = 1 := by
    have hval : franelCubeSum 1 = 3 := by simp [franelCubeSum_def, Finset.sum_range_succ]
    simp [hval]
  have h2 : multiplicity 3 (franelCubeSum 2) = 1 := by
    have hval : franelCubeSum 2 = 21 := by
      simp [franelCubeSum_def, Finset.sum_range_succ]
    rw [hval, show (21 : ℕ) = 3 * 7 by norm_num,
      Nat.multiplicity_mul (by norm_num) (by norm_num),
      Nat.Prime.multiplicity_self, multiplicity_eq_zero_of_not_dvd (by decide)]
  have h3 : multiplicity 3 (franelCubeSum 3) = 2 := by
    have hval : franelCubeSum 3 = 171 := by
      simp [franelCubeSum_def, Finset.sum_range_succ]
    rw [hval, show (171 : ℕ) = 3 ^ 2 * 19 by norm_num,
      Nat.multiplicity_mul (by norm_num) (by norm_num),
      Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd (by decide)]
  have h4 : multiplicity 3 (franelCubeSum 4) = 2 := by
    have hval : franelCubeSum 4 = 1521 := by
      norm_num [franelCubeSum_def, Finset.sum_range_succ, Nat.choose]
    rw [hval, show (1521 : ℕ) = 3 ^ 2 * 169 by norm_num,
      Nat.multiplicity_mul (by norm_num) (by norm_num),
      Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd (by decide)]
  have h5 : multiplicity 3 (franelCubeSum 5) = 3 := by
    have hval : franelCubeSum 5 = 14283 := by
      norm_num [franelCubeSum_def, Finset.sum_range_succ, Nat.choose]
    rw [hval, show (14283 : ℕ) = 3 ^ 3 * 529 by norm_num,
      Nat.multiplicity_mul (by norm_num) (by norm_num),
      Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd (by decide)]
  intro n hn
  rcases Finset.mem_insert.mp hn with rfl | hn
  · simpa using h0
  rcases Finset.mem_insert.mp hn with rfl | hn
  · simpa using h1
  rcases Finset.mem_insert.mp hn with rfl | hn
  · simpa using h2
  rcases Finset.mem_insert.mp hn with rfl | hn
  · simpa using h3
  rcases Finset.mem_insert.mp hn with rfl | hn
  · simpa using h4
  rcases Finset.mem_singleton.mp hn with rfl
  simpa using h5

end OpenConjecture

end Papers.arxiv_2505_08935
