module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "Primes in LCM
   recurrences", arXiv:2510.18891 (v3), https://arxiv.org/abs/2510.18891v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.ProgressionAsymptotic

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Foundations and the Companion–Sieve Framework for LCM Recurrences

Formalization of Sections 1–3 of Benoît Cloitre, *Primes in LCM recurrences*
(`arXiv:2510.18891v3`), covering the $K = 1$ LCM recurrence (`eq:lcm`), its multiplicative
increments (`eq:bn`), the main prime-or-one conjecture (`conj:main`), preliminary properties and
sieve/analytic estimates (`lem:basic`, `thm:SW`, `lem:large-squares`, `lem:two-large`), and the
Companion–Sieve framework (`lem:prime`, `def:stock`, `prop:stock-divides`, `def:1hit`,
`lem:chain`, `prop:deficit`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_18891.lcmSeq`, `Papers.arxiv_2510_18891.lcmInc`,
  `Papers.arxiv_2510_18891.MainConjecture`: the $K = 1$ LCM recurrence $a_n$, multiplicative
  increments $b_n = n / \gcd(n, a_{n-1})$, product identity $a_n = \prod_{k=2}^n (1 + b_k)$, and
  the main conjecture $b_n \in \{1\} \cup \mathbb{P}$ for $n \ge 2$.
- `Papers.arxiv_2510_18891.primeModError`,
  `Papers.arxiv_2510_18891.exists_siegel_walfisz_primeError`: progression error
  $E(x; q, a) = \pi(x; q, a) - \mathrm{Li}(x) / \varphi(q)$ and the Siegel–Walfisz theorem.
- `Papers.arxiv_2510_18891.card_filter_large_prime_sq_dvd_le`,
  `Papers.arxiv_2510_18891.exists_card_filter_two_large_primes_dvd_le`: elementary large-prime
  square and two-large-prime divisibility sieve bounds.
- `Papers.arxiv_2510_18891.guaranteedStock`, `Papers.arxiv_2510_18891.prodCompanion`,
  `Papers.arxiv_2510_18891.oneHitStock`, `Papers.arxiv_2510_18891.oneHitDeficit`,
  `Papers.arxiv_2510_18891.oneHitCompanion`, `Papers.arxiv_2510_18891.totalDeficit`: the
  guaranteed prime-step stock $C_n$, product companion $B^{(P)}_n$, $1$-hit stock $S^{(1)}_p(m)$,
  deficit $\delta^{(1)}_p(n)$, $1$-hit companion $B^{(1)}_n$, divisibility chain, and deficit
  criterion.

## Source correspondence

- `Primes_LCM_V3.tex` (`arXiv:2510.18891v3`, Sections 1–3):
  - `\label{eq:lcm}`, `\label{conj:main}`: `lcmSeq`, `lcmInc`,
    `lcmSeq_eq_mul_one_add`, `lcmInc_eq_div_sub_one`, `lcmSeq_eq_prod_Icc`,
    `lcmInc_initial_values`, `lcmInc_initial_values_extended`, `MainConjecture`.
  - `\label{sec:prelim}` (`E(x; q, a)`): `primeModError`, `primeModError_def`.
  - `\label{lem:basic}`: `lcmInc_dvd`, `one_le_lcmInc`, `lcmInc_le`, `even_lcmSeq`.
  - `\label{thm:SW}`: `exists_siegel_walfisz_primeError`.
  - `\label{lem:large-squares}`: `card_filter_large_prime_sq_dvd_le`.
  - `\label{lem:two-large}`: `exists_card_filter_two_large_primes_dvd_le`.
  - `\label{lem:prime}`: `lcmInc_two`, `lcmInc_three`, `coprime_lcmSeq_pred_of_prime`,
    `lcmInc_of_prime`.
  - `\label{def:stock}`: `guaranteedStock`, `guaranteedStock_def`, `guaranteedStock_one`.
  - `\label{prop:stock-divides}`: `guaranteedStock_dvd_lcmSeq`.
  - `B^{(P)}_n`: `prodCompanion`, `prodCompanion_def`.
  - `\label{def:1hit}`: `oneHitStock`, `oneHitDeficit`, `oneHitCompanion`, and the $n = 50$
    worked example (`oneHitStock_five_49`, `oneHitDeficit_five_50`, `oneHitCompanion_50`,
    `lcmInc_50_eq_one_or_prime`).
  - `\label{lem:chain}`: `lcmInc_dvd_prodCompanion`, `prodCompanion_dvd_oneHitCompanion`,
    `lcmInc_dvd_oneHitCompanion`.
  - `\label{prop:deficit}`: `totalDeficit`, `lcmInc_eq_one_or_prime_of_totalDeficit_le_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_18891

open Finset

/-! ### Section 1: The LCM Recurrence, Multiplicative Increments, and Main Conjecture -/

/-- The LCM recurrence sequence defined by `a_0 = 0`, `a_1 = 1`, and
`a_n = a_{n-1} + \mathrm{lcm}(n, a_{n-1})` for `n \ge 2`. -/
@[expose] def lcmSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => lcmSeq (n + 1) + Nat.lcm (n + 2) (lcmSeq (n + 1))

/-- Value of `lcmSeq` at `0`. -/
@[simp, grind =]
lemma lcmSeq_zero : lcmSeq 0 = 0 := rfl

/-- Value of `lcmSeq` at `1`. -/
@[simp, grind =]
lemma lcmSeq_one : lcmSeq 1 = 1 := rfl

/-- Definitional recurrence equation for `lcmSeq` at `n + 2`. -/
lemma lcmSeq_add_two (n : ℕ) :
    lcmSeq (n + 2) = lcmSeq (n + 1) + Nat.lcm (n + 2) (lcmSeq (n + 1)) := rfl

/-- Recurrence relation for `lcmSeq n` when `2 \le n`. -/
lemma lcmSeq_succ_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    lcmSeq n = lcmSeq (n - 1) + Nat.lcm n (lcmSeq (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact lcmSeq_add_two k

/-- Positivity of `lcmSeq n` for `1 \le n`. -/
lemma lcmSeq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < lcmSeq n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk2 : 2 ≤ k + 1 := by omega
    rw [lcmSeq_succ_of_two_le hk2, Nat.add_sub_cancel]
    exact Nat.add_pos_left ih _

/-- Nonvanishing of `lcmSeq n` for `1 \le n`. -/
lemma lcmSeq_ne_zero {n : ℕ} (hn : 1 ≤ n) : lcmSeq n ≠ 0 :=
  (lcmSeq_pos hn).ne'

/-- Multiplicative increment `b_n = n / \gcd(n, a_{n-1})` of the LCM recurrence. -/
@[expose] def lcmInc (n : ℕ) : ℕ := n / Nat.gcd n (lcmSeq (n - 1))

/-- Definitional equation for `lcmInc`. -/
lemma lcmInc_def (n : ℕ) : lcmInc n = n / Nat.gcd n (lcmSeq (n - 1)) := rfl

/-- Multiplicative recurrence identity `a_n = a_{n-1} (1 + b_n)` for `2 \le n`. -/
lemma lcmSeq_eq_mul_one_add {n : ℕ} (hn : 2 ≤ n) :
    lcmSeq n = lcmSeq (n - 1) * (1 + lcmInc n) := by
  let a := lcmSeq (n - 1)
  let g := Nat.gcd n a
  have ha_pos : 0 < a := lcmSeq_pos (by omega)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n ha_pos
  have hgn : g ∣ n := Nat.gcd_dvd_left n a
  have hn_eq : n = g * lcmInc n := by
    rw [lcmInc_def]; exact (Nat.mul_div_cancel' hgn).symm
  have hlcm_mul : Nat.lcm n a * g = g * (a * lcmInc n) := by
    calc Nat.lcm n a * g
        = n * a := Nat.lcm_mul_gcd n a
      _ = (g * lcmInc n) * a := by conv_lhs => rw [hn_eq]
      _ = g * (a * lcmInc n) := by ring
  have hlcm_eq : Nat.lcm n a = a * lcmInc n :=
    mul_right_cancel₀ hg_pos.ne' (by simpa [mul_comm] using hlcm_mul)
  calc lcmSeq n
      = a + Nat.lcm n a := lcmSeq_succ_of_two_le hn
    _ = a + a * lcmInc n := by rw [hlcm_eq]
    _ = a * (1 + lcmInc n) := by ring

/-- Quotient identity `b_n = a_n / a_{n-1} - 1` for `2 \le n`. -/
lemma lcmInc_eq_div_sub_one {n : ℕ} (hn : 2 ≤ n) :
    lcmInc n = lcmSeq n / lcmSeq (n - 1) - 1 := by
  have ha_pos : 0 < lcmSeq (n - 1) := lcmSeq_pos (by omega)
  rw [lcmSeq_eq_mul_one_add hn, Nat.mul_div_cancel_left _ ha_pos]
  omega

/-- Global accumulation product formula `a_n = \prod_{k=2}^n (1 + b_k)` for `1 \le n`. -/
lemma lcmSeq_eq_prod_Icc {n : ℕ} (hn : 1 ≤ n) :
    lcmSeq n = ∏ k ∈ Finset.Icc 2 n, (1 + lcmInc k) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk2 : 2 ≤ k + 1 := by omega
    have hmul := lcmSeq_eq_mul_one_add hk2
    rw [Nat.add_sub_cancel] at hmul
    rw [Finset.prod_Icc_succ_top hk2, ← ih, ← hmul]

/-- Verification of the first twelve values of `b_n` (`2 \le n \le 13`). -/
theorem lcmInc_initial_values :
    (List.range 12).map (fun i ↦ lcmInc (i + 2)) =
      [2, 1, 2, 5, 1, 7, 1, 1, 5, 11, 1, 13] := by
  decide

/-- Verification of the first twenty-two values of `b_n` (`2 \le n \le 23`). -/
theorem lcmInc_initial_values_extended :
    (List.range 22).map (fun i ↦ lcmInc (i + 2)) =
      [2, 1, 2, 5, 1, 7, 1, 1, 5, 11, 1, 13, 1, 5, 1, 17, 1, 19, 1, 1, 11, 23] := by
  decide

/-- The main conjecture for the LCM recurrence: for every `n \ge 2`, `b_n` is either `1` or
prime. -/
@[expose] def MainConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → lcmInc n = 1 ∨ (lcmInc n).Prime

/-- Definitional equation for `MainConjecture`. -/
lemma mainConjecture_def :
    MainConjecture = (∀ n : ℕ, 2 ≤ n → lcmInc n = 1 ∨ (lcmInc n).Prime) := rfl

/-- Characterization of `MainConjecture`. -/
@[simp, grind =]
theorem mainConjecture_iff :
    MainConjecture ↔ ∀ n : ℕ, 2 ≤ n → lcmInc n = 1 ∨ (lcmInc n).Prime := Iff.rfl

/-! ### Section 2: Preliminaries, Basic Properties, and Sieve Estimates -/

/-- Progression prime-counting error term
`E(x; q, a) = \pi(x; q, a) - \mathrm{Li}(x) / \varphi(q)`. -/
@[expose] noncomputable def primeModError (x : ℝ) (q : ℕ) (a : ℤ) : ℝ :=
  (Nat.primeCountingMod x q a : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ)

/-- Definitional equation for `primeModError`. -/
lemma primeModError_def (x : ℝ) (q : ℕ) (a : ℤ) :
    primeModError x q a =
      (Nat.primeCountingMod x q a : ℝ) - TauCeti.Real.logIntegral x / (q.totient : ℝ) := rfl

/-- Residue congruence invariance of `primeModError`. -/
lemma primeModError_congr (x : ℝ) (q : ℕ) {a b : ℤ} (hab : a ≡ b [ZMOD q]) :
    primeModError x q a = primeModError x q b := by
  rw [primeModError_def, primeModError_def, Nat.primeCountingMod_congr x q hab]

/-- Divisibility `b_n \mid n` for all `n`. -/
theorem lcmInc_dvd (n : ℕ) : lcmInc n ∣ n := by
  rw [lcmInc_def]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n (lcmSeq (n - 1)))

/-- Lower bound `1 \le b_n` for all `2 \le n`. -/
theorem one_le_lcmInc {n : ℕ} (hn : 2 ≤ n) : 1 ≤ lcmInc n := by
  rw [lcmInc_def]
  exact Nat.div_pos (Nat.gcd_le_left _ (by omega))
    (Nat.gcd_pos_of_pos_left _ (by omega))

/-- Upper bound `b_n \le n` for all `n`. -/
theorem lcmInc_le (n : ℕ) : lcmInc n ≤ n := by
  rw [lcmInc_def]
  exact Nat.div_le_self _ _

/-- Parity of the LCM sequence: `a_n` is even for every `n \ge 3`. -/
theorem even_lcmSeq {n : ℕ} (hn : 3 ≤ n) : Even (lcmSeq n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show lcmSeq 3 = 6 by decide]
    exact ⟨3, by norm_num⟩
  | succ k hk ih =>
    have hk2 : 2 ≤ k + 1 := by omega
    rw [lcmSeq_succ_of_two_le hk2, Nat.add_sub_cancel]
    exact ih.add (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp ih).trans
      (Nat.dvd_lcm_right (k + 1) (lcmSeq k))))

/-- Siegel–Walfisz theorem for `primeModError`: for any fixed `A > 0`, uniformly for `x \ge 2`,
`1 \le q \le (\log x)^A`, and `a` coprime to `q`,
`|E(x; q, a)| \le C x \exp(-c \sqrt{\log x})`. -/
theorem exists_siegel_walfisz_primeError :
    ∀ (A : ℝ), 0 < A → ∃ C > 0, ∃ c > 0, ∀ (x : ℝ), 2 ≤ x →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ A →
      ∀ (a : ℤ), IsCoprime a (q : ℤ) →
        |primeModError x q a| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨c, hc_pos, hsw⟩ := Nat.exists_abs_primeCountingMod_sub_logIntegral_le
  intro A hA
  obtain ⟨C, hC_pos, hbound⟩ := hsw A hA
  refine ⟨C, hC_pos, c, hc_pos, fun x hx q hq hq_le a ha ↦ ?_⟩
  rw [primeModError_def]
  exact hbound x hx q hq hq_le a ha

private lemma inv_odd_sq_le_half_sub (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤
      (1 / 2 : ℝ) * (1 / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hcast1 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hcast2 : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
  rw [hcast1, hcast2]
  have hp1 : 0 < 2 * (k : ℝ) - 1 := by linarith
  have hp2 : 0 < 2 * (k : ℝ) + 1 := by linarith
  have hrw : (1 / 2 : ℝ) * (1 / (2 * (k : ℝ) - 1) - 1 / (2 * (k : ℝ) + 1)) =
      1 / ((2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 1)) := by
    field_simp; ring
  rw [hrw]
  refine one_div_le_one_div_of_le (mul_pos hp1 hp2) ?_
  nlinarith

private lemma sum_Icc_inv_odd_sq_le {a b : ℕ} (ha : 1 ≤ a) :
    (∑ k ∈ Finset.Icc a b, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) ≤
      1 / (2 * ((2 * a - 1 : ℕ) : ℝ)) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  have hab' : a ≤ b := not_lt.mp hab
  have htele : ∀ m : ℕ, a ≤ m →
      (∑ k ∈ Finset.Icc a m,
        (1 / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ))) =
        1 / ((2 * a - 1 : ℕ) : ℝ) - 1 / ((2 * m + 1 : ℕ) : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      have hcast : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      rw [hcast]
      ring
  calc (∑ k ∈ Finset.Icc a b, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Icc a b,
          (1 / 2 : ℝ) * (1 / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k hk ↦ inv_odd_sq_le_half_sub k (ha.trans (Finset.mem_Icc.mp hk).1)
    _ = (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc a b,
          (1 / ((2 * k - 1 : ℕ) : ℝ) - 1 / ((2 * k + 1 : ℕ) : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ = (1 / 2 : ℝ) * (1 / ((2 * a - 1 : ℕ) : ℝ) - 1 / ((2 * b + 1 : ℕ) : ℝ)) := by
        rw [htele b hab']
    _ ≤ (1 / 2 : ℝ) * (1 / ((2 * a - 1 : ℕ) : ℝ)) := by
        gcongr; linarith [show (0 : ℝ) ≤ 1 / ((2 * b + 1 : ℕ) : ℝ) by positivity]
    _ = 1 / (2 * ((2 * a - 1 : ℕ) : ℝ)) := by ring

/-- Elementary sieve bound on integers up to `x` divisible by the square of a prime `p > Q`
(`Q \ge 2`). -/
theorem card_filter_large_prime_sq_dvd_le {x Q : ℝ} (hx : 0 ≤ x) (hQ : 2 ≤ Q)
    [DecidablePred (fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ Q < (p : ℝ) ∧ p ^ 2 ∣ n)] :
    (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ Q < (p : ℝ) ∧ p ^ 2 ∣ n)).card : ℝ) ≤ x / Q := by
  classical
  let S := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ Q < (p : ℝ) ∧ p ^ 2 ∣ n)
  let K := (Finset.Icc 1 ⌊x⌋₊).filter (fun k : ℕ ↦ Q < ((2 * k + 1 : ℕ) : ℝ))
  have hcov : S ⊆ K.biUnion
      (fun k ↦ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (2 * k + 1) ^ 2 ∣ n)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, p, hp, hQp, hp2n⟩
    have hp_gt2 : 2 < p := by
      have : (2 : ℝ) < (p : ℝ) := hQ.trans_lt hQp
      exact_mod_cast this
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    obtain ⟨k, hk_eq⟩ := hp_odd
    have hk1 : 1 ≤ k := by omega
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hnx : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hnIcc).2
    have hpn : p ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans (Nat.le_of_dvd hn1 hp2n)
    have hkx : k ≤ ⌊x⌋₊ := (by omega : k ≤ p).trans (hpn.trans hnx)
    exact Finset.mem_biUnion.mpr ⟨k,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkx⟩, hk_eq ▸ hQp⟩,
      Finset.mem_filter.mpr ⟨hnIcc, hk_eq ▸ hp2n⟩⟩
  have hcard : (S.card : ℝ) ≤
      x * ∑ k ∈ K, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
    have hnat : (S.card : ℝ) ≤
        ∑ k ∈ K, (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (2 * k + 1) ^ 2 ∣ n)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    refine hnat.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← div_eq_mul_one_div]
    have hpow := Nat.card_filter_dvd_Icc_le
      (Nat.one_le_pow 2 (2 * k + 1) (by omega)) hx
    simpa [Nat.cast_pow] using hpow
  have hsum_inv : (∑ k ∈ K, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / Q := by
    by_cases hQ3 : Q < 3
    · have hK_sub : K ⊆ Finset.Icc 1 (max 1 ⌊x⌋₊) := fun k hk ↦ by
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1 with ⟨hk1, hkx⟩
        exact Finset.mem_Icc.mpr ⟨hk1, hkx.trans (le_max_right _ _)⟩
      have hsplit : Finset.Icc 1 (max 1 ⌊x⌋₊) = insert 1 (Finset.Icc 2 (max 1 ⌊x⌋₊)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have htail := sum_Icc_inv_odd_sq_le (a := 2) (b := max 1 ⌊x⌋₊) (by decide)
      calc (∑ k ∈ K, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.Icc 1 (max 1 ⌊x⌋₊), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hK_sub fun _ _ _ ↦ by positivity
        _ = (1 : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ) ^ 2 +
              ∑ k ∈ Finset.Icc 2 (max 1 ⌊x⌋₊), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
            rw [hsplit, Finset.sum_insert (by simp)]
        _ ≤ (1 / 9 : ℝ) + 1 / (2 * ((2 * 2 - 1 : ℕ) : ℝ)) := by
            gcongr; norm_num
        _ = 5 / 18 := by norm_num
        _ ≤ 1 / 3 := by norm_num
        _ ≤ 1 / Q := one_div_le_one_div_of_le (by linarith) hQ3.le
    · push Not at hQ3
      let k₀ : ℕ := ⌊(Q - 1) / 2⌋₊ + 1
      have hk₀_gt : (Q - 1) / 2 < (k₀ : ℝ) := by
        dsimp [k₀]; push_cast; exact Nat.lt_floor_add_one _
      have hk₀_ge2 : 2 ≤ k₀ := by
        have h1 : ((1 : ℕ) : ℝ) ≤ (Q - 1) / 2 := by norm_num; linarith
        have := Nat.le_floor h1
        omega
      have hK_sub : K ⊆ Finset.Icc k₀ (max k₀ ⌊x⌋₊) := fun k hk ↦ by
        rcases Finset.mem_filter.mp hk with ⟨hkIcc, hQk⟩
        have hkx := (Finset.mem_Icc.mp hkIcc).2
        have hQk' : (Q - 1) / 2 < (k : ℝ) := by
          have : Q < 2 * (k : ℝ) + 1 := by exact_mod_cast hQk
          linarith
        have hfl : ⌊(Q - 1) / 2⌋₊ < k := (Nat.floor_lt (by linarith)).mpr hQk'
        exact Finset.mem_Icc.mpr ⟨by omega, hkx.trans (le_max_right _ _)⟩
      have htail := sum_Icc_inv_odd_sq_le (a := k₀) (b := max k₀ ⌊x⌋₊) (by omega)
      have hcast : ((2 * k₀ - 1 : ℕ) : ℝ) = 2 * (k₀ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hden_gt : Q < 2 * ((2 * k₀ - 1 : ℕ) : ℝ) := by
        rw [hcast]
        have h1 : Q - 2 < 2 * (k₀ : ℝ) - 1 := by linarith
        have h2 : (3 : ℝ) ≤ 2 * (k₀ : ℝ) - 1 := by
          have : (2 : ℝ) ≤ k₀ := by exact_mod_cast hk₀_ge2
          linarith
        linarith
      calc (∑ k ∈ K, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.Icc k₀ (max k₀ ⌊x⌋₊), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hK_sub fun _ _ _ ↦ by positivity
        _ ≤ 1 / (2 * ((2 * k₀ - 1 : ℕ) : ℝ)) := htail
        _ ≤ 1 / Q := one_div_le_one_div_of_le (by linarith) hden_gt.le
  calc (S.card : ℝ)
      ≤ x * ∑ k ∈ K, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := hcard
    _ ≤ x * (1 / Q) := mul_le_mul_of_nonneg_left hsum_inv hx
    _ = x / Q := mul_one_div x Q

private lemma log_rpow_le_rpow_quarter {B x : ℝ} (hB : 0 < B)
    (hx1 : 1 ≤ x) (hxB : ((8 * B) ^ B) ^ (8 : ℕ) ≤ x) :
    (Real.log x) ^ B ≤ x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  let r : ℝ := 1 / (8 * B)
  have hr_pos : 0 < r := by positivity
  have hlog_xr : Real.log (x ^ r) ≤ x ^ r :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos r)).trans (by linarith)
  have hlog_le : Real.log x ≤ 8 * B * x ^ r := by
    have hrw : Real.log x = (8 * B) * Real.log (x ^ r) := by
      rw [Real.log_rpow hx_pos]; dsimp [r]; field_simp
    rw [hrw]
    exact mul_le_mul_of_nonneg_left hlog_xr (by positivity)
  have hlog_pow : (Real.log x) ^ B ≤ (8 * B) ^ B * x ^ (1 / 8 : ℝ) := by
    calc (Real.log x) ^ B
        ≤ (8 * B * x ^ r) ^ B :=
          Real.rpow_le_rpow (Real.log_nonneg hx1) hlog_le hB.le
      _ = (8 * B) ^ B * (x ^ r) ^ B :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hx_pos.le r)
      _ = (8 * B) ^ B * x ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_mul hx_pos.le]; dsimp [r]; congr 2; field_simp
  have h8B_le : (8 * B) ^ B ≤ x ^ (1 / 8 : ℝ) := by
    have h1 : (((8 * B) ^ B) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hxB (by norm_num)
    have h2 : (((8 * B) ^ B) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = (8 * B) ^ B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [h2] at h1
  calc (Real.log x) ^ B
      ≤ (8 * B) ^ B * x ^ (1 / 8 : ℝ) := hlog_pow
    _ ≤ x ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right h8B_le (Real.rpow_nonneg hx_pos.le _)
    _ = x ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num

private lemma four_le_rpow_quarter {x : ℝ} (hx256 : 256 ≤ x) :
    (4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
  rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx_pos.le]
  norm_num
  exact hx256

private lemma two_large_inner_sum_le {B x : ℝ} (hB : 0 < B)
    (hx_ee : Real.exp (Real.exp 1) ≤ x) (hx256 : 256 ≤ x)
    (hxB : ((8 * B) ^ B) ^ (8 : ℕ) ≤ x) :
    let Q := Real.sqrt x / (Real.log x) ^ B
    (∑ p ∈ (Nat.primesLE ⌊Real.sqrt x⌋₊).filter (fun p : ℕ ↦ Q < (p : ℝ)), (1 / (p : ℝ))) ≤
      (4 * B + 90) * (Real.log (Real.log x) / Real.log x) := by
  intro Q
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlogx_ge_e : Real.exp 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_ee
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := (Real.exp_pos 1).trans_le hlogx_ge_e
  have hlogx_ge1 : 1 ≤ Real.log x :=
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] :
      (1 : ℝ) ≤ Real.exp 1).trans hlogx_ge_e
  have hllx_ge1 : 1 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 1) hlogx_ge_e
    rwa [Real.log_exp] at this
  have hlogB_ge1 : 1 ≤ (Real.log x) ^ B := Real.one_le_rpow hlogx_ge1 hB.le
  have hlogB_pos : 0 < (Real.log x) ^ B := by linarith
  have hlogB_le : (Real.log x) ^ B ≤ x ^ (1 / 4 : ℝ) := log_rpow_le_rpow_quarter hB hx1 hxB
  have hQ_ge_rpow : x ^ (1 / 4 : ℝ) ≤ Q := by
    have hsqrt : Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
    dsimp [Q]
    rw [le_div_iff₀ hlogB_pos, hsqrt]
    exact mul_le_mul_of_nonneg_left hlogB_le (Real.rpow_nonneg hx_pos.le _)
  have h4_le_rpow : (4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := four_le_rpow_quarter hx256
  have hQ4 : 4 ≤ Q := h4_le_rpow.trans hQ_ge_rpow
  have hQ2 : 2 ≤ Q := by linarith
  have hQ_le_sqrt : Q ≤ Real.sqrt x := div_le_self (Real.sqrt_nonneg x) hlogB_ge1
  have hsqrt4 : 4 ≤ Real.sqrt x := hQ4.trans hQ_le_sqrt
  have hsqrt2 : 2 ≤ Real.sqrt x := by linarith
  have hlogQ_ge : Real.log x / 4 ≤ Real.log Q := by
    have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ Real.log Q :=
      Real.log_le_log (by positivity) hQ_ge_rpow
    rw [Real.log_rpow hx_pos] at h1
    linarith
  have hlog_sqrt : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx_pos.le
  have hlogQ_pos : 0 < Real.log Q := by linarith
  have hlog_sqrt_pos : 0 < Real.log (Real.sqrt x) := by linarith
  have hsub_s : (Nat.primesLE ⌊Q⌋₊) ⊆ Nat.primesLE ⌊Real.sqrt x⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hQ_le_sqrt), hp.2⟩
  have hfilter_eq : (Nat.primesLE ⌊Real.sqrt x⌋₊).filter (fun p : ℕ ↦ Q < (p : ℝ)) =
      Nat.primesLE ⌊Real.sqrt x⌋₊ \ Nat.primesLE ⌊Q⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
    refine ⟨fun ⟨⟨hp1, hp2⟩, hQp⟩ ↦ ⟨⟨hp1, hp2⟩, fun ⟨hpQ, _⟩ ↦ ?_⟩,
      fun ⟨⟨hp1, hp2⟩, hnot⟩ ↦ ⟨⟨hp1, hp2⟩, ?_⟩⟩
    · linarith [(Nat.cast_le.mpr hpQ).trans (Nat.floor_le (by linarith))]
    · by_contra! hle
      exact hnot ⟨Nat.le_floor hle, hp2⟩
  have hsum_eq : (∑ p ∈ (Nat.primesLE ⌊Real.sqrt x⌋₊).filter (fun p : ℕ ↦ Q < (p : ℝ)),
        (1 / (p : ℝ))) =
      EulerProduct.mertensSecondSum (Real.sqrt x) - EulerProduct.mertensSecondSum Q := by
    have hsdiff := Finset.sum_sdiff hsub_s (f := fun p : ℕ ↦ (1 / (p : ℝ)))
    rw [hfilter_eq, EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq]
    linarith [hsdiff]
  have hm_sqrt := abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hsqrt2)
  have hm_Q := abs_le.mp
    (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hQ2)
  have hlog_diff : Real.log (Real.log (Real.sqrt x)) - Real.log (Real.log Q) ≤
      4 * B * (Real.log (Real.log x) / Real.log x) := by
    have hlogQ_eq : Real.log Q = Real.log (Real.sqrt x) - B * Real.log (Real.log x) := by
      dsimp [Q]
      rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hlogx_pos]
    calc Real.log (Real.log (Real.sqrt x)) - Real.log (Real.log Q)
        = Real.log (Real.log (Real.sqrt x) / Real.log Q) :=
          (Real.log_div hlog_sqrt_pos.ne' hlogQ_pos.ne').symm
      _ ≤ Real.log (Real.sqrt x) / Real.log Q - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hlog_sqrt_pos hlogQ_pos)
      _ = (Real.log (Real.sqrt x) - Real.log Q) / Real.log Q := by
          field_simp
      _ = (B * Real.log (Real.log x)) / Real.log Q := by rw [hlogQ_eq]; ring
      _ ≤ (B * Real.log (Real.log x)) / (Real.log x / 4) := by gcongr
      _ = 4 * B * (Real.log (Real.log x) / Real.log x) := by ring
  have h15_bound : 15 / Real.log (Real.sqrt x) + 15 / Real.log Q ≤
      90 * (Real.log (Real.log x) / Real.log x) := by
    have h1 : 15 / Real.log (Real.sqrt x) = 30 / Real.log x := by rw [hlog_sqrt]; ring
    have h2 : 15 / Real.log Q ≤ 60 / Real.log x := by
      calc 15 / Real.log Q ≤ 15 / (Real.log x / 4) := by gcongr
        _ = 60 / Real.log x := by ring
    have h3 : 90 / Real.log x ≤ 90 * (Real.log (Real.log x) / Real.log x) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hlogx_pos.le
    calc 15 / Real.log (Real.sqrt x) + 15 / Real.log Q
        ≤ 30 / Real.log x + 60 / Real.log x := add_le_add h1.le h2
      _ = 90 / Real.log x := by ring
      _ ≤ 90 * (Real.log (Real.log x) / Real.log x) := h3
  rw [hsum_eq]
  linarith [hm_sqrt.2, hm_Q.1, hlog_diff, h15_bound]

private lemma card_two_large_of_large {B x : ℝ} (hB : 0 < B)
    (hx_ee : Real.exp (Real.exp 1) ≤ x) (hx256 : 256 ≤ x)
    (hxB : ((8 * B) ^ B) ^ (8 : ℕ) ≤ x)
    [DecidablePred (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
      (Real.sqrt x / (Real.log x) ^ B) < (p₁ : ℝ) ∧
      (Real.sqrt x / (Real.log x) ^ B) < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n)] :
    let Q := Real.sqrt x / (Real.log x) ^ B
    (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
          Q < (p₁ : ℝ) ∧ Q < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n)).card : ℝ) ≤
      ((4 * B + 90) ^ 2 + 32 * (1 + B) * (4 * B + 90)) *
        x * (Real.log (Real.log x) / Real.log x) ^ 2 := by
  classical
  intro Q
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlogx_ge_e : Real.exp 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_ee
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := (Real.exp_pos 1).trans_le hlogx_ge_e
  have hlogx_ge1 : 1 ≤ Real.log x :=
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] :
      (1 : ℝ) ≤ Real.exp 1).trans hlogx_ge_e
  have hllx_ge1 : 1 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 1) hlogx_ge_e
    rwa [Real.log_exp] at this
  have hlogB_ge1 : 1 ≤ (Real.log x) ^ B := Real.one_le_rpow hlogx_ge1 hB.le
  have hlogB_pos : 0 < (Real.log x) ^ B := by linarith
  have hlogB_le : (Real.log x) ^ B ≤ x ^ (1 / 4 : ℝ) := log_rpow_le_rpow_quarter hB hx1 hxB
  have hQ_ge_rpow : x ^ (1 / 4 : ℝ) ≤ Q := by
    have hsqrt : Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num
    dsimp [Q]
    rw [le_div_iff₀ hlogB_pos, hsqrt]
    exact mul_le_mul_of_nonneg_left hlogB_le (Real.rpow_nonneg hx_pos.le _)
  have h4_le_rpow : (4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := four_le_rpow_quarter hx256
  have hQ4 : 4 ≤ Q := h4_le_rpow.trans hQ_ge_rpow
  have hlogQ_ge : Real.log x / 4 ≤ Real.log Q := by
    have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ Real.log Q :=
      Real.log_le_log (by positivity) hQ_ge_rpow
    rw [Real.log_rpow hx_pos] at h1
    linarith
  let P_mid := (Nat.primesLE ⌊Real.sqrt x⌋₊).filter (fun p : ℕ ↦ Q < (p : ℝ))
  let S₁ := (Finset.Icc 1 ⌊x⌋₊).filter
    (fun n : ℕ ↦ ∃ p₁ ∈ P_mid, ∃ p₂ ∈ P_mid, p₁ * p₂ ∣ n)
  let M_fin := Finset.Icc 1 ⌊(Real.log x) ^ B⌋₊
  let S₂ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦
    ∃ p₁ ∈ P_mid, ∃ m ∈ M_fin, ∃ p₂ ∈ Nat.primesLE ⌊x / ((p₁ : ℝ) * (m : ℝ))⌋₊,
      n = p₁ * p₂ * m)
  have hcov : (Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
        Q < (p₁ : ℝ) ∧ Q < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n) ⊆ S₁ ∪ S₂ := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnIcc, p₁, p₂, hp1, hp2, hne, hQp1, hQp2, hdvd⟩
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hnx : (n : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hnIcc).2).trans (Nat.floor_le hx_pos.le)
    have hlt_or : p₁ < p₂ ∨ p₂ < p₁ := Nat.lt_or_gt_of_ne hne
    suffices haux : ∀ q₁ q₂ : ℕ, q₁.Prime → q₂.Prime → q₁ < q₂ → Q < (q₁ : ℝ) → Q < (q₂ : ℝ) →
        q₁ * q₂ ∣ n → n ∈ S₁ ∪ S₂ by
      rcases hlt_or with h12 | h21
      · exact haux p₁ p₂ hp1 hp2 h12 hQp1 hQp2 hdvd
      · exact haux p₂ p₁ hp2 hp1 h21 hQp2 hQp1 (mul_comm p₁ p₂ ▸ hdvd)
    intro q₁ q₂ hq1 hq2 hq12 hQq1 hQq2 hqdvd
    have hq1_sq : (q₁ : ℝ) ^ 2 ≤ x := by
      have h1 : q₁ ^ 2 ≤ q₁ * q₂ := by rw [sq]; exact Nat.mul_le_mul_left q₁ hq12.le
      have h2 : q₁ * q₂ ≤ n := Nat.le_of_dvd hn1 hqdvd
      have hle_real : ((q₁ ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1.trans h2
      simpa [Nat.cast_pow] using hle_real.trans hnx
    have hq1_sqrt : (q₁ : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hx_pos.le]; nlinarith
    have hq1_mem : q₁ ∈ P_mid := Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hq1_sqrt, hq1⟩, hQq1⟩
    by_cases hq2_sqrt : (q₂ : ℝ) ≤ Real.sqrt x
    · have hq2_mem : q₂ ∈ P_mid := Finset.mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hq2_sqrt, hq2⟩, hQq2⟩
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnIcc, q₁, hq1_mem, q₂, hq2_mem, hqdvd⟩)
    · push Not at hq2_sqrt
      rcases hqdvd with ⟨m, hm_eq⟩
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hm_eq; omega
      have hq1_pos : (0 : ℝ) < q₁ := by exact_mod_cast hq1.pos
      have hq2_pos : (0 : ℝ) < q₂ := by exact_mod_cast hq2.pos
      have hprod_pos : (0 : ℝ) < (q₁ : ℝ) * (q₂ : ℝ) := mul_pos hq1_pos hq2_pos
      have hm_lt : (m : ℝ) < (Real.log x) ^ B := by
        have hmx : (q₁ : ℝ) * (q₂ : ℝ) * (m : ℝ) ≤ x := by
          exact_mod_cast (hm_eq ▸ (by exact_mod_cast hnx : (n : ℝ) ≤ x))
        have hQsqrt : Q * Real.sqrt x < (q₁ : ℝ) * (q₂ : ℝ) := by
          nlinarith [hQq1, hq2_sqrt]
        have hQsqrt_eq : Q * Real.sqrt x = x / (Real.log x) ^ B := by
          dsimp [Q]; rw [div_mul_eq_mul_div, Real.mul_self_sqrt hx_pos.le]
        have hm_le : (m : ℝ) ≤ x / ((q₁ : ℝ) * (q₂ : ℝ)) :=
          (le_div_iff₀ hprod_pos).mpr (by linarith)
        have hdiv_lt : x / ((q₁ : ℝ) * (q₂ : ℝ)) < x / (Q * Real.sqrt x) :=
          div_lt_div_of_pos_left hx_pos (by positivity) hQsqrt
        have hrhs : x / (Q * Real.sqrt x) = (Real.log x) ^ B := by
          rw [hQsqrt_eq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hx_pos.ne']
        linarith
      have hm_mem : m ∈ M_fin := Finset.mem_Icc.mpr ⟨hm1, Nat.le_floor hm_lt.le⟩
      have hq2_le : (q₂ : ℝ) ≤ x / ((q₁ : ℝ) * (m : ℝ)) := by
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
        have hq1m_pos : (0 : ℝ) < (q₁ : ℝ) * (m : ℝ) := mul_pos hq1_pos hm_pos
        rw [le_div_iff₀ hq1m_pos]
        have hmx : (q₁ : ℝ) * (q₂ : ℝ) * (m : ℝ) ≤ x := by
          exact_mod_cast (hm_eq ▸ (by exact_mod_cast hnx : (n : ℝ) ≤ x))
        linarith
      have hq2_mem : q₂ ∈ Nat.primesLE ⌊x / ((q₁ : ℝ) * (m : ℝ))⌋₊ :=
        Nat.mem_primesLE.mpr ⟨Nat.le_floor hq2_le, hq2⟩
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hnIcc, q₁, hq1_mem, m, hm_mem, q₂, hq2_mem, by rw [hm_eq]⟩)
  have hS_union : (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
          Q < (p₁ : ℝ) ∧ Q < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n)).card : ℝ) ≤
      (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le S₁ S₂)
  have hinner := two_large_inner_sum_le hB hx_ee hx256 hxB
  have hinner_nn : 0 ≤ ∑ p ∈ P_mid, (1 / (p : ℝ)) := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS1_le : (S₁.card : ℝ) ≤ (4 * B + 90) ^ 2 * x *
      (Real.log (Real.log x) / Real.log x) ^ 2 := by
    have hsub1 : S₁ ⊆ P_mid.biUnion (fun p₁ ↦ P_mid.biUnion (fun p₂ ↦
        (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ p₁ * p₂ ∣ n))) := fun n hn ↦ by
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, p₁, hp1, p₂, hp2, hdvd⟩
      exact Finset.mem_biUnion.mpr ⟨p₁, hp1, Finset.mem_biUnion.mpr
        ⟨p₂, hp2, Finset.mem_filter.mpr ⟨hnIcc, hdvd⟩⟩⟩
    have hcard1 : (S₁.card : ℝ) ≤
        ∑ p₁ ∈ P_mid, ∑ p₂ ∈ P_mid, x / ((p₁ : ℝ) * (p₂ : ℝ)) := by
      have hnat : (S₁.card : ℝ) ≤ ∑ p₁ ∈ P_mid, ∑ p₂ ∈ P_mid,
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ p₁ * p₂ ∣ n)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub1).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
      refine hnat.trans (Finset.sum_le_sum fun p₁ hp1 ↦ Finset.sum_le_sum fun p₂ hp2 ↦ ?_)
      have hp1_pos : 1 ≤ p₁ := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp1).1).2.one_le
      have hp2_pos : 1 ≤ p₂ := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp2).1).2.one_le
      simpa [Nat.cast_mul] using
        Nat.card_filter_dvd_Icc_le (Nat.mul_pos hp1_pos hp2_pos) hx_pos.le
    have hsum1 : (∑ p₁ ∈ P_mid, ∑ p₂ ∈ P_mid, x / ((p₁ : ℝ) * (p₂ : ℝ))) =
        x * (∑ p ∈ P_mid, (1 / (p : ℝ))) ^ 2 := by
      have hrw : ∀ p₁ p₂ : ℕ, x / ((p₁ : ℝ) * (p₂ : ℝ)) =
          x * (1 / (p₁ : ℝ)) * (1 / (p₂ : ℝ)) := fun _ _ ↦ by ring
      simp_rw [hrw, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      rw [← Finset.mul_sum, mul_assoc]
    calc (S₁.card : ℝ)
        ≤ x * (∑ p ∈ P_mid, (1 / (p : ℝ))) ^ 2 := hcard1.trans_eq hsum1
      _ ≤ x * ((4 * B + 90) * (Real.log (Real.log x) / Real.log x)) ^ 2 := by
          gcongr
      _ = (4 * B + 90) ^ 2 * x * (Real.log (Real.log x) / Real.log x) ^ 2 := by ring
  have hS2_le : (S₂.card : ℝ) ≤ 32 * (1 + B) * (4 * B + 90) *
      x * (Real.log (Real.log x) / Real.log x) ^ 2 := by
    have hsub2 : S₂ ⊆ P_mid.biUnion (fun p₁ ↦ M_fin.biUnion (fun m ↦
        (Nat.primesLE ⌊x / ((p₁ : ℝ) * (m : ℝ))⌋₊).image (fun p₂ ↦ p₁ * p₂ * m))) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨_, p₁, hp1, m, hm, p₂, hp2, hneq⟩
      exact Finset.mem_biUnion.mpr ⟨p₁, hp1, Finset.mem_biUnion.mpr
        ⟨m, hm, Finset.mem_image.mpr ⟨p₂, hp2, hneq.symm⟩⟩⟩
    have hcard2 : (S₂.card : ℝ) ≤ ∑ p₁ ∈ P_mid, ∑ m ∈ M_fin,
        (Nat.primeCounting ⌊x / ((p₁ : ℝ) * (m : ℝ))⌋₊ : ℝ) := by
      have hnat : (S₂.card : ℝ) ≤ ∑ p₁ ∈ P_mid, ∑ m ∈ M_fin,
          ((Nat.primesLE ⌊x / ((p₁ : ℝ) * (m : ℝ))⌋₊).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub2).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)))
      simpa only [Nat.primesLE_card_eq_primeCounting] using hnat
    have hpt2 : ∀ p₁ ∈ P_mid, ∀ m ∈ M_fin,
        (Nat.primeCounting ⌊x / ((p₁ : ℝ) * (m : ℝ))⌋₊ : ℝ) ≤
          (32 * x / Real.log x) * (1 / (p₁ : ℝ)) * (1 / (m : ℝ)) := by
      intro p₁ hp₁ m hm
      have hp1_le : (p₁ : ℝ) ≤ Real.sqrt x :=
        (Nat.cast_le.mpr (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp₁).1).1).trans
          (Nat.floor_le (Real.sqrt_nonneg x))
      have hp1_pos : (0 : ℝ) < p₁ := by
        exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp₁).1).2.pos
      have hm_le : (m : ℝ) ≤ (Real.log x) ^ B :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le hlogB_pos.le)
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have harg_ge_Q : Q ≤ x / ((p₁ : ℝ) * (m : ℝ)) := by
        have hpm : (p₁ : ℝ) * (m : ℝ) ≤ Real.sqrt x * (Real.log x) ^ B :=
          mul_le_mul hp1_le hm_le hm_pos.le (Real.sqrt_nonneg x)
        calc Q = Real.sqrt x / (Real.log x) ^ B := rfl
          _ = x / (Real.sqrt x * (Real.log x) ^ B) := by
              have hdiv_sq : x / Real.sqrt x = Real.sqrt x := by
                rw [div_eq_iff (Real.sqrt_pos.mpr hx_pos).ne', Real.mul_self_sqrt hx_pos.le]
              rw [← div_div, hdiv_sq]
          _ ≤ x / ((p₁ : ℝ) * (m : ℝ)) :=
              div_le_div_of_nonneg_left hx_pos.le (mul_pos hp1_pos hm_pos) hpm
      have harg4 : 4 ≤ x / ((p₁ : ℝ) * (m : ℝ)) := hQ4.trans harg_ge_Q
      have hlog_arg : Real.log x / 4 ≤ Real.log (x / ((p₁ : ℝ) * (m : ℝ))) :=
        hlogQ_ge.trans (Real.log_le_log (by linarith) harg_ge_Q)
      calc (Nat.primeCounting ⌊x / ((p₁ : ℝ) * (m : ℝ))⌋₊ : ℝ)
          ≤ 8 * (x / ((p₁ : ℝ) * (m : ℝ))) / Real.log (x / ((p₁ : ℝ) * (m : ℝ))) :=
            Nat.primeCounting_floor_le_mul_div_log harg4
        _ ≤ 8 * (x / ((p₁ : ℝ) * (m : ℝ))) / (Real.log x / 4) := by gcongr
        _ = (32 * x / Real.log x) * (1 / (p₁ : ℝ)) * (1 / (m : ℝ)) := by ring
    have hharm_le : (∑ m ∈ M_fin, (1 / (m : ℝ))) ≤ (1 + B) * Real.log (Real.log x) := by
      have hrw : (∑ m ∈ M_fin, (1 / (m : ℝ))) = (harmonic ⌊(Real.log x) ^ B⌋₊ : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [one_div]
      have hhb := harmonic_floor_le_one_add_log ((Real.log x) ^ B) hlogB_ge1
      rw [Real.log_rpow hlogx_pos] at hhb
      rw [hrw]
      nlinarith
    have hharm_nn : 0 ≤ ∑ m ∈ M_fin, (1 / (m : ℝ)) := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hfac2 : (∑ p₁ ∈ P_mid, ∑ m ∈ M_fin,
          (32 * x / Real.log x) * (1 / (p₁ : ℝ)) * (1 / (m : ℝ))) =
        (32 * x / Real.log x) * (∑ p₁ ∈ P_mid, (1 / (p₁ : ℝ))) *
          (∑ m ∈ M_fin, (1 / (m : ℝ))) := by
      calc (∑ p₁ ∈ P_mid, ∑ m ∈ M_fin,
            (32 * x / Real.log x) * (1 / (p₁ : ℝ)) * (1 / (m : ℝ)))
          = ∑ p₁ ∈ P_mid, ((32 * x / Real.log x) * (1 / (p₁ : ℝ))) *
              ∑ m ∈ M_fin, (1 / (m : ℝ)) :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (∑ p₁ ∈ P_mid, (32 * x / Real.log x) * (1 / (p₁ : ℝ))) *
              (∑ m ∈ M_fin, (1 / (m : ℝ))) := (Finset.sum_mul _ _ _).symm
        _ = (32 * x / Real.log x) * (∑ p₁ ∈ P_mid, (1 / (p₁ : ℝ))) *
              (∑ m ∈ M_fin, (1 / (m : ℝ))) := by rw [← Finset.mul_sum]
    calc (S₂.card : ℝ)
        ≤ ∑ p₁ ∈ P_mid, ∑ m ∈ M_fin,
            (32 * x / Real.log x) * (1 / (p₁ : ℝ)) * (1 / (m : ℝ)) :=
          hcard2.trans (Finset.sum_le_sum fun p₁ hp₁ ↦
            Finset.sum_le_sum fun m hm ↦ hpt2 p₁ hp₁ m hm)
      _ = (32 * x / Real.log x) * (∑ p₁ ∈ P_mid, (1 / (p₁ : ℝ))) *
            (∑ m ∈ M_fin, (1 / (m : ℝ))) := hfac2
      _ ≤ (32 * x / Real.log x) * ((4 * B + 90) * (Real.log (Real.log x) / Real.log x)) *
            ((1 + B) * Real.log (Real.log x)) := by
          gcongr
      _ = 32 * (1 + B) * (4 * B + 90) * x * (Real.log (Real.log x) / Real.log x) ^ 2 := by
          ring
  linarith

/-- Elementary sieve bound on integers up to `x` divisible by two distinct primes exceeding
`Q = \sqrt{x} / (\log x)^B`. -/
theorem exists_card_filter_two_large_primes_dvd_le {B : ℝ} (hB : 0 < B) :
    ∃ C > 0, ∀ {x : ℝ}, Real.exp (Real.exp 1) ≤ x →
      let Q : ℝ := Real.sqrt x / (Real.log x) ^ B
      ∀ [DecidablePred (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
          Q < (p₁ : ℝ) ∧ Q < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n)],
        (((Finset.Icc 1 ⌊x⌋₊).filter
            (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
              Q < (p₁ : ℝ) ∧ Q < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n)).card : ℝ) ≤
          C * x * (Real.log (Real.log x) / Real.log x) ^ 2 := by
  classical
  let x₀ : ℝ := max (Real.exp (Real.exp 1)) (max 256 (((8 * B) ^ B) ^ (8 : ℕ)))
  let C₁ : ℝ := (Real.log x₀) ^ 2
  let C₂ : ℝ := (4 * B + 90) ^ 2 + 32 * (1 + B) * (4 * B + 90)
  have hx₀_256 : 256 ≤ x₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hx₀_gt1 : 1 < x₀ := by linarith
  have hlogx₀_pos : 0 < Real.log x₀ := Real.log_pos hx₀_gt1
  have hC_pos : 0 < max C₁ C₂ := lt_max_of_lt_left (sq_pos_of_pos hlogx₀_pos)
  refine ⟨max C₁ C₂, hC_pos, ?_⟩
  intro x hx Q _
  have hlogx_ge_e : Real.exp 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := (Real.exp_pos 1).trans_le hlogx_ge_e
  have hllx_ge1 : 1 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 1) hlogx_ge_e
    rwa [Real.log_exp] at this
  have hx_pos : 0 < x := (Real.exp_pos _).trans_le hx
  by_cases hbig : x₀ ≤ x
  · have h256 : 256 ≤ x := hx₀_256.trans hbig
    have hxB : ((8 * B) ^ B) ^ (8 : ℕ) ≤ x :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hbig
    have hmain := card_two_large_of_large hB hx h256 hxB
    have hle : C₂ ≤ max C₁ C₂ := le_max_right _ _
    have hfac_nn : 0 ≤ x * (Real.log (Real.log x) / Real.log x) ^ 2 := by positivity
    exact hmain.trans (by nlinarith)
  · push Not at hbig
    have hlog_le : Real.log x ≤ Real.log x₀ := Real.log_le_log hx_pos hbig.le
    have hratio : 1 / Real.log x₀ ≤ Real.log (Real.log x) / Real.log x := by
      calc 1 / Real.log x₀ ≤ 1 / Real.log x :=
            one_div_le_one_div_of_le hlogx_pos hlog_le
        _ ≤ Real.log (Real.log x) / Real.log x :=
            div_le_div_of_nonneg_right hllx_ge1 hlogx_pos.le
    have hsq : 1 ≤ C₁ * (Real.log (Real.log x) / Real.log x) ^ 2 := by
      have h1 : (1 / Real.log x₀) ^ 2 ≤ (Real.log (Real.log x) / Real.log x) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hratio 2
      have hC1_eq : C₁ * (1 / Real.log x₀) ^ 2 = 1 := by
        dsimp [C₁]; field_simp [hlogx₀_pos.ne']
      calc (1 : ℝ) = C₁ * (1 / Real.log x₀) ^ 2 := hC1_eq.symm
        _ ≤ C₁ * (Real.log (Real.log x) / Real.log x) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have hcard_le_x : (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
          Q < (p₁ : ℝ) ∧ Q < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n)).card : ℝ) ≤ x := by
      have h1 : ((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
            Q < (p₁ : ℝ) ∧ Q < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n)).card ≤ ⌊x⌋₊ :=
        (Finset.card_filter_le _ _).trans_eq (by simp)
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hx_pos.le)
    have hle : C₁ ≤ max C₁ C₂ := le_max_left _ _
    have hfac_nn : 0 ≤ x * (Real.log (Real.log x) / Real.log x) ^ 2 := by positivity
    calc (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ ↦ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
            Q < (p₁ : ℝ) ∧ Q < (p₂ : ℝ) ∧ p₁ * p₂ ∣ n)).card : ℝ)
        ≤ x := hcard_le_x
      _ ≤ x * (C₁ * (Real.log (Real.log x) / Real.log x) ^ 2) :=
          le_mul_of_one_le_right hx_pos.le hsq
      _ = C₁ * (x * (Real.log (Real.log x) / Real.log x) ^ 2) := by ring
      _ ≤ max C₁ C₂ * (x * (Real.log (Real.log x) / Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_right hle hfac_nn
      _ = max C₁ C₂ * x * (Real.log (Real.log x) / Real.log x) ^ 2 := by ring

/-! ### Section 3: The Companion–Sieve Framework -/

/-- Value `b_2 = 2`. -/
theorem lcmInc_two : lcmInc 2 = 2 := by decide

/-- Value `b_3 = 1`. -/
theorem lcmInc_three : lcmInc 3 = 1 := by decide

/-- For every prime `q \ge 5`, `q` is coprime to `a_{q-1}`. -/
theorem coprime_lcmSeq_pred_of_prime {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    Nat.Coprime q (lcmSeq (q - 1)) := by
  rw [hq.coprime_iff_not_dvd]
  intro hdvd
  rw [lcmSeq_eq_prod_Icc (by omega)] at hdvd
  obtain ⟨k, hk_mem, hqk⟩ := hq.prime.exists_mem_finset_dvd hdvd
  rcases Finset.mem_Icc.mp hk_mem with ⟨hk2, hkq1⟩
  have hbk_le : lcmInc k ≤ k := lcmInc_le k
  have hbk_ge1 : 1 ≤ lcmInc k := one_le_lcmInc hk2
  have h1bk_pos : 0 < 1 + lcmInc k := by omega
  have h1bk_le : 1 + lcmInc k ≤ q := by omega
  have hq_le : q ≤ 1 + lcmInc k := Nat.le_of_dvd h1bk_pos hqk
  have h1bk_eq : 1 + lcmInc k = q := by omega
  have hkq1_eq : k = q - 1 := by omega
  subst hkq1_eq
  have hbk_eq : lcmInc (q - 1) = q - 1 := by omega
  rw [lcmInc_def] at hbk_eq
  let d := Nat.gcd (q - 1) (lcmSeq (q - 2))
  have hd_eq1 : d = 1 := by
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
    have hmul : d * ((q - 1) / d) = q - 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    rw [show (q - 1) / d = q - 1 from hbk_eq] at hmul
    nlinarith [show 0 < q - 1 by omega]
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have h2_q1 : 2 ∣ q - 1 := by rcases hq_odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have h2_a : 2 ∣ lcmSeq (q - 2) := even_iff_two_dvd.mp (even_lcmSeq (by omega))
  have h2_d : 2 ∣ d := Nat.dvd_gcd h2_q1 h2_a
  rw [hd_eq1] at h2_d
  omega

/-- For every prime `q \ge 5`, `b_q = q`. -/
theorem lcmInc_of_prime {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) : lcmInc q = q := by
  rw [lcmInc_def, (coprime_lcmSeq_pred_of_prime hq hq5).gcd_eq_one, Nat.div_one]

/-- The guaranteed prime-step stock
`C_n = \prod_{q \le n,\, q \in \mathbb{P},\, q \neq 3} (q + 1)`. -/
@[expose] def guaranteedStock (n : ℕ) : ℕ :=
  ∏ q ∈ (Finset.Icc 1 n).filter (fun q : ℕ ↦ q.Prime ∧ q ≠ 3), (q + 1)

/-- Definitional equation for `guaranteedStock`. -/
lemma guaranteedStock_def (n : ℕ) :
    guaranteedStock n =
      ∏ q ∈ (Finset.Icc 1 n).filter (fun q : ℕ ↦ q.Prime ∧ q ≠ 3), (q + 1) := rfl

/-- Value of `guaranteedStock` at `0`. -/
@[simp, grind =]
lemma guaranteedStock_zero : guaranteedStock 0 = 1 := by decide

/-- Value of `guaranteedStock` at `1`. -/
@[simp, grind =]
lemma guaranteedStock_one : guaranteedStock 1 = 1 := by decide

/-- Positivity of `guaranteedStock n` for all `n`. -/
lemma guaranteedStock_pos (n : ℕ) : 0 < guaranteedStock n := by
  rw [guaranteedStock_def]
  exact Finset.prod_pos fun _ _ ↦ Nat.succ_pos _

/-- Divisibility of the LCM sequence by the guaranteed stock: `C_{n-1} \mid a_{n-1}` for
`n \ge 2`. -/
theorem guaranteedStock_dvd_lcmSeq {n : ℕ} (hn : 2 ≤ n) :
    guaranteedStock (n - 1) ∣ lcmSeq (n - 1) := by
  rw [guaranteedStock_def, lcmSeq_eq_prod_Icc (by omega)]
  let S := (Finset.Icc 1 (n - 1)).filter (fun q : ℕ ↦ q.Prime ∧ q ≠ 3)
  have hsub : S ⊆ Finset.Icc 2 (n - 1) := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hqIcc, hqp, _⟩
    exact Finset.mem_Icc.mpr ⟨hqp.two_le, (Finset.mem_Icc.mp hqIcc).2⟩
  have hprod : (∏ q ∈ S, (q + 1)) = ∏ q ∈ S, (1 + lcmInc q) := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rcases Finset.mem_filter.mp hq with ⟨_, hqp, hq3⟩
    by_cases hq2 : q = 2
    · subst hq2; rw [lcmInc_two]
    · have hq5 : 5 ≤ q := by
        have := hqp.two_le
        have h4 : q ≠ 4 := fun h4 ↦ by subst h4; exact (by decide : ¬ Nat.Prime 4) hqp
        omega
      rw [lcmInc_of_prime hqp hq5, add_comm]
  rw [hprod]
  exact Finset.prod_dvd_prod_of_subset S (Finset.Icc 2 (n - 1)) (fun k ↦ 1 + lcmInc k) hsub

/-- The product companion `B^{(P)}_n = n / \gcd(n, C_{n-1})`. -/
@[expose] def prodCompanion (n : ℕ) : ℕ :=
  n / Nat.gcd n (guaranteedStock (n - 1))

/-- Definitional equation for `prodCompanion`. -/
lemma prodCompanion_def (n : ℕ) :
    prodCompanion n = n / Nat.gcd n (guaranteedStock (n - 1)) := rfl

/-- Divisibility `B^{(P)}_n \mid n`. -/
lemma prodCompanion_dvd (n : ℕ) : prodCompanion n ∣ n := by
  rw [prodCompanion_def]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

/-- Positivity of `prodCompanion n` for `1 \le n`. -/
lemma prodCompanion_pos {n : ℕ} (hn : 1 ≤ n) : 0 < prodCompanion n := by
  rw [prodCompanion_def]
  exact Nat.div_pos (Nat.gcd_le_left _ hn) (Nat.gcd_pos_of_pos_left _ hn)

/-- The `1`-hit stock
`S^{(1)}_p(m) = \#\{q \le m : q \in \mathbb{P},\, q \neq 3,\, q \equiv -1 \pmod p\}`. -/
@[expose] def oneHitStock (p m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun q : ℕ ↦ q.Prime ∧ q ≠ 3 ∧ (q : ℤ) ≡ -1 [ZMOD (p : ℤ)])).card

/-- Definitional equation for `oneHitStock`. -/
lemma oneHitStock_def (p m : ℕ) :
    oneHitStock p m =
      ((Finset.Icc 1 m).filter
        (fun q : ℕ ↦ q.Prime ∧ q ≠ 3 ∧ (q : ℤ) ≡ -1 [ZMOD (p : ℤ)])).card := rfl

/-- Divisibility formulation of `oneHitStock` using `p \mid q + 1`. -/
lemma oneHitStock_eq_card_filter_dvd (p m : ℕ) :
    oneHitStock p m =
      ((Finset.Icc 1 m).filter (fun q : ℕ ↦ q.Prime ∧ q ≠ 3 ∧ p ∣ q + 1)).card := by
  rw [oneHitStock_def]
  congr 1
  ext q
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Int.modEq_iff_dvd]
  have hsub : (-1 : ℤ) - (q : ℤ) = -((q + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hsub, dvd_neg, Int.natCast_dvd_natCast]

/-- Monotonicity of `oneHitStock` in `m`. -/
lemma oneHitStock_mono (p : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    oneHitStock p m₁ ≤ oneHitStock p m₂ := by
  rw [oneHitStock_def, oneHitStock_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hm))

/-- Exact relation between `oneHitStock p m` and `Nat.primeCountingMod (m : ℝ) p (-1)`. -/
lemma oneHitStock_eq_primeCountingMod_sub (p m : ℕ) :
    oneHitStock p m =
      Nat.primeCountingMod (m : ℝ) p (-1) - if 3 ≤ m ∧ p ∣ 4 then 1 else 0 := by
  rw [oneHitStock_def, Nat.primeCountingMod_def, Nat.floor_natCast]
  let A := (Finset.Icc 1 m).filter (fun q : ℕ ↦ q.Prime ∧ (q : ℤ) ≡ -1 [ZMOD (p : ℤ)])
  have hfilter : (Finset.Icc 1 m).filter
      (fun q : ℕ ↦ q.Prime ∧ q ≠ 3 ∧ (q : ℤ) ≡ -1 [ZMOD (p : ℤ)]) = A.erase 3 := by
    ext q
    simp only [A, Finset.mem_erase, Finset.mem_filter]
    tauto
  have h3_mem : 3 ∈ A ↔ 3 ≤ m ∧ p ∣ 4 := by
    simp only [A, Finset.mem_filter, Finset.mem_Icc]
    have h3p : Nat.Prime 3 := by decide
    have hmod : ((3 : ℕ) : ℤ) ≡ -1 [ZMOD (p : ℤ)] ↔ p ∣ 4 := by
      rw [Int.modEq_iff_dvd]
      have : (-1 : ℤ) - ((3 : ℕ) : ℤ) = -(4 : ℕ) := by norm_num
      rw [this, dvd_neg, Int.natCast_dvd_natCast]
    constructor
    · rintro ⟨⟨_, hm3⟩, _, h⟩; exact ⟨hm3, hmod.mp h⟩
    · rintro ⟨hm3, hp4⟩; exact ⟨⟨by omega, hm3⟩, h3p, hmod.mpr hp4⟩
  rw [hfilter]
  by_cases h3 : 3 ≤ m ∧ p ∣ 4
  · have h3A : 3 ∈ A := h3_mem.mpr h3
    split_ifs
    exact Finset.card_erase_of_mem h3A
  · have h3A : 3 ∉ A := mt h3_mem.mp h3
    split_ifs
    rw [Finset.erase_eq_self.mpr h3A, Nat.sub_zero]

/-- Exact equality `oneHitStock p m = Nat.primeCountingMod (m : ℝ) p (-1)` whenever `¬ p ∣ 4`. -/
lemma oneHitStock_eq_primeCountingMod_of_not_dvd_four {p : ℕ} (hp : ¬ p ∣ 4) (m : ℕ) :
    oneHitStock p m = Nat.primeCountingMod (m : ℝ) p (-1) := by
  rw [oneHitStock_eq_primeCountingMod_sub]
  split_ifs with hcond
  · exact absurd hcond.2 hp
  · exact Nat.sub_zero _

/-- Upper bound `oneHitStock p m \le Nat.primeCountingMod (m : ℝ) p (-1)`. -/
lemma oneHitStock_le_primeCountingMod (p m : ℕ) :
    oneHitStock p m ≤ Nat.primeCountingMod (m : ℝ) p (-1) := by
  rw [oneHitStock_eq_primeCountingMod_sub]
  exact Nat.sub_le _ _

/-- Lower bound `\pi(m; p, -1) \le oneHitStock p m + 1`. -/
lemma primeCountingMod_le_oneHitStock_add_one (p m : ℕ) :
    Nat.primeCountingMod (m : ℝ) p (-1) ≤ oneHitStock p m + 1 := by
  rw [oneHitStock_eq_primeCountingMod_sub]
  split_ifs <;> omega

/-- The `1`-hit deficit `\delta^{(1)}_p(n) = \max\{0, v_p(n) - S^{(1)}_p(n - 1)\}`.
Because natural-number subtraction truncates at `0`, `n.factorization p - oneHitStock p (n - 1)`
equals the nonnegative integer `max 0 (v_p(n) - S^{(1)}_p(n - 1))`. -/
@[expose] def oneHitDeficit (p n : ℕ) : ℕ :=
  n.factorization p - oneHitStock p (n - 1)

/-- Definitional equation for `oneHitDeficit`. -/
lemma oneHitDeficit_def (p n : ℕ) :
    oneHitDeficit p n = n.factorization p - oneHitStock p (n - 1) := rfl

/-- Integer-cast identity showing `oneHitDeficit p n = \max(0, v_p(n) - S^{(1)}_p(n - 1))`. -/
lemma oneHitDeficit_coe_int (p n : ℕ) :
    (oneHitDeficit p n : ℤ) =
      max 0 ((n.factorization p : ℤ) - (oneHitStock p (n - 1) : ℤ)) := by
  rw [oneHitDeficit_def]
  omega

/-- Identification of `oneHitDeficit p n` via `multiplicity` when `p` is prime. -/
lemma oneHitDeficit_eq_multiplicity_sub {p n : ℕ} (hp : p.Prime) :
    oneHitDeficit p n = multiplicity p n - oneHitStock p (n - 1) := by
  rw [oneHitDeficit_def, Nat.factorization_def n hp]

/-- Vanishing of `oneHitDeficit p n` outside `n.primeFactors`. -/
lemma oneHitDeficit_eq_zero_of_not_mem_primeFactors {p n : ℕ} (hp : p ∉ n.primeFactors) :
    oneHitDeficit p n = 0 := by
  have hfac : n.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hp)
  rw [oneHitDeficit_def, hfac, Nat.zero_sub]

/-- Upper bound `oneHitDeficit p n \le n.factorization p`. -/
lemma oneHitDeficit_le_factorization (p n : ℕ) :
    oneHitDeficit p n ≤ n.factorization p := by
  rw [oneHitDeficit_def]
  exact Nat.sub_le _ _

/-- The `1`-hit companion `B^{(1)}_n = \prod_p p^{\delta^{(1)}_p(n)}`. -/
@[expose] def oneHitCompanion (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ oneHitDeficit p n

/-- Definitional equation for `oneHitCompanion`. -/
lemma oneHitCompanion_def (n : ℕ) :
    oneHitCompanion n = ∏ p ∈ n.primeFactors, p ^ oneHitDeficit p n := rfl

/-- Positivity of `oneHitCompanion n`. -/
lemma oneHitCompanion_pos (n : ℕ) : 0 < oneHitCompanion n := by
  rw [oneHitCompanion_def]
  exact Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- Divisibility `B^{(1)}_n \mid n`. -/
lemma oneHitCompanion_dvd (n : ℕ) : oneHitCompanion n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  rw [oneHitCompanion_def]
  calc (∏ p ∈ n.primeFactors, p ^ oneHitDeficit p n)
      ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦
          Nat.pow_dvd_pow p (oneHitDeficit_le_factorization p n)
    _ = n := by
        have hprod := Nat.prod_factorization_pow_eq_self hn
        rwa [Finsupp.prod, Nat.support_factorization] at hprod

/-- Exact prime-power factorization of `oneHitCompanion n` at every `p`. -/
lemma factorization_oneHitCompanion (n p : ℕ) :
    (oneHitCompanion n).factorization p = oneHitDeficit p n := by
  rw [oneHitCompanion_def, Nat.factorization_prod (fun q hq ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  rw [Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ n.primeFactors,
      (q ^ oneHitDeficit q n).factorization p = if q = p then oneHitDeficit q n else 0 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    rw [Nat.factorization_pow, hqp.factorization]
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    split_ifs with hqp_eq <;> simp [hqp_eq]
  rw [Finset.sum_congr rfl hterm]
  by_cases hp : p ∈ n.primeFactors
  · simp [hp]
  · simp [hp, oneHitDeficit_eq_zero_of_not_mem_primeFactors hp]

/-- Identification of `multiplicity p (oneHitCompanion n)` with `oneHitDeficit p n` for prime
`p`. -/
lemma multiplicity_oneHitCompanion {n p : ℕ} (hp : p.Prime) :
    multiplicity p (oneHitCompanion n) = oneHitDeficit p n := by
  rw [Nat.multiplicity_eq_factorization hp, factorization_oneHitCompanion]

/-- Finsupp-product form of `oneHitCompanion n`. -/
lemma oneHitCompanion_eq_finsuppProd (n : ℕ) :
    oneHitCompanion n = n.factorization.prod (fun p _ ↦ p ^ oneHitDeficit p n) := by
  rw [oneHitCompanion_def, Finsupp.prod, Nat.support_factorization]

/-- Worked example (`n = 50`): `S^{(1)}_5(49) = 2`. -/
theorem oneHitStock_five_49 : oneHitStock 5 49 = 2 := by
  rw [oneHitStock_eq_card_filter_dvd]
  decide

private lemma oneHitStock_two_49 : oneHitStock 2 49 = 13 := by
  rw [oneHitStock_eq_card_filter_dvd]
  decide

private lemma factorization_50_two : (50 : ℕ).factorization 2 = 1 := by
  have h50 : (50 : ℕ) = 2 * 5 ^ 2 := by norm_num
  have hp2 : Nat.Prime 2 := by decide
  have hp5 : Nat.Prime 5 := by decide
  rw [h50, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.coe_add, Pi.add_apply,
    hp2.factorization, Nat.factorization_pow, hp5.factorization, Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]
  norm_num

private lemma factorization_50_five : (50 : ℕ).factorization 5 = 2 := by
  have h50 : (50 : ℕ) = 2 * 5 ^ 2 := by norm_num
  have hp2 : Nat.Prime 2 := by decide
  have hp5 : Nat.Prime 5 := by decide
  rw [h50, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.coe_add, Pi.add_apply,
    hp2.factorization, Nat.factorization_pow, hp5.factorization, Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.single_eq_of_ne (by decide), Finsupp.single_eq_same]
  norm_num

/-- Worked example (`n = 50`): `\delta^{(1)}_5(50) = 0`. -/
theorem oneHitDeficit_five_50 : oneHitDeficit 5 50 = 0 := by
  rw [oneHitDeficit_def, factorization_50_five, oneHitStock_five_49]

/-- Worked example (`n = 50`): `B^{(1)}_{50} = 1`. -/
theorem oneHitCompanion_50 : oneHitCompanion 50 = 1 := by
  have hne : ∀ p ∈ (50 : ℕ).primeFactors, oneHitDeficit p 50 = 0 := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ 50 := Nat.dvd_of_mem_primeFactors hp
    have hp_le : p ≤ 50 := Nat.le_of_dvd (by norm_num) hp_dvd
    have hp_mem : p = 2 ∨ p = 5 := by
      have : p ∈ (Finset.Icc 2 50).filter (fun q : ℕ ↦ q.Prime ∧ q ∣ 50) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.two_le, hp_le⟩, hp_prime, hp_dvd⟩
      have hset : (Finset.Icc 2 50).filter (fun q : ℕ ↦ q.Prime ∧ q ∣ 50) = {2, 5} := by decide
      rw [hset] at this
      simpa using this
    rcases hp_mem with rfl | rfl
    · rw [oneHitDeficit_def, factorization_50_two, oneHitStock_two_49]
    · exact oneHitDeficit_five_50
  rw [oneHitCompanion_def]
  exact Finset.prod_eq_one fun p hp ↦ by rw [hne p hp, pow_zero]

/-- First link of the divisibility chain: `b_n \mid B^{(P)}_n` for all `n \ge 2`. -/
theorem lcmInc_dvd_prodCompanion {n : ℕ} (hn : 2 ≤ n) :
    lcmInc n ∣ prodCompanion n := by
  let g₁ := Nat.gcd n (guaranteedStock (n - 1))
  let g₂ := Nat.gcd n (lcmSeq (n - 1))
  have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg₁₂ : g₁ ∣ g₂ := Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    ((Nat.gcd_dvd_right _ _).trans (guaranteedStock_dvd_lcmSeq hn))
  have hg₂n : g₂ ∣ n := Nat.gcd_dvd_left n (lcmSeq (n - 1))
  rcases hg₁₂ with ⟨k, hk⟩
  have hmul : g₁ * prodCompanion n = g₁ * (lcmInc n * k) := by
    calc g₁ * prodCompanion n
        = n := by rw [prodCompanion_def]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      _ = g₂ * lcmInc n := by rw [lcmInc_def]; exact (Nat.mul_div_cancel' hg₂n).symm
      _ = (g₁ * k) * lcmInc n := by rw [hk]
      _ = g₁ * (lcmInc n * k) := by ring
  exact ⟨k, mul_left_cancel₀ hg₁_pos.ne' hmul⟩

private lemma oneHitStock_le_factorization_guaranteedStock (p m : ℕ) (hp : p.Prime) :
    oneHitStock p m ≤ (guaranteedStock m).factorization p := by
  rw [oneHitStock_def, guaranteedStock_def,
    Nat.factorization_prod (fun q _ ↦ Nat.succ_ne_zero _)]
  rw [Finsupp.finsetSum_apply]
  let S := (Finset.Icc 1 m).filter (fun q : ℕ ↦ q.Prime ∧ q ≠ 3)
  let T := (Finset.Icc 1 m).filter
    (fun q : ℕ ↦ q.Prime ∧ q ≠ 3 ∧ (q : ℤ) ≡ -1 [ZMOD (p : ℤ)])
  have hTS : T ⊆ S := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hq1, hqp, hq3, _⟩
    exact Finset.mem_filter.mpr ⟨hq1, hqp, hq3⟩
  have hpt : ∀ q ∈ T, 1 ≤ (q + 1).factorization p := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨_, _, _, hmod⟩
    have hp_dvd_int : (p : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by
      have hd := Int.ModEq.dvd hmod.symm
      have : ((q : ℤ) - (-1 : ℤ)) = ((q + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [this] at hd
    have hp_dvd : p ∣ q + 1 := Int.natCast_dvd_natCast.mp hp_dvd_int
    exact hp.factorization_pos_of_dvd (Nat.succ_ne_zero q) hp_dvd
  calc T.card
      = ∑ _q ∈ T, 1 := by simp
    _ ≤ ∑ q ∈ T, (q + 1).factorization p := Finset.sum_le_sum hpt
    _ ≤ ∑ q ∈ S, (q + 1).factorization p :=
        Finset.sum_le_sum_of_subset_of_nonneg hTS fun _ _ _ ↦ Nat.zero_le _

/-- Second link of the divisibility chain: `B^{(P)}_n \mid B^{(1)}_n` for all `n \ge 2`. -/
theorem prodCompanion_dvd_oneHitCompanion {n : ℕ} (hn : 2 ≤ n) :
    prodCompanion n ∣ oneHitCompanion n := by
  have hP_ne : prodCompanion n ≠ 0 := (prodCompanion_pos (by omega)).ne'
  have h1_ne : oneHitCompanion n ≠ 0 := (oneHitCompanion_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hP_ne h1_ne]
  intro p
  by_cases hp : p.Prime
  · let g := Nat.gcd n (guaranteedStock (n - 1))
    have hn_eq : g * prodCompanion n = n := by
      rw [prodCompanion_def]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    have hfac_add : g.factorization p + (prodCompanion n).factorization p = n.factorization p := by
      have hfac_eq := congrArg Nat.factorization hn_eq
      rw [Nat.factorization_mul hg_pos.ne' hP_ne] at hfac_eq
      exact congrArg (fun f : ℕ →₀ ℕ ↦ f p) hfac_eq
    have hg_fac : g.factorization p =
        min (n.factorization p) ((guaranteedStock (n - 1)).factorization p) := by
      dsimp [g]
      rw [Nat.factorization_gcd (by omega) (guaranteedStock_pos _).ne']
      rfl
    have hP_fac : (prodCompanion n).factorization p =
        n.factorization p - (guaranteedStock (n - 1)).factorization p := by
      omega
    rw [hP_fac, factorization_oneHitCompanion, oneHitDeficit_def]
    exact Nat.sub_le_sub_left (oneHitStock_le_factorization_guaranteedStock p (n - 1) hp) _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, factorization_oneHitCompanion,
      oneHitDeficit_def, Nat.factorization_eq_zero_of_not_prime _ hp, Nat.zero_sub]

/-- Combined divisibility chain `b_n \mid B^{(1)}_n` for all `n \ge 2`. -/
theorem lcmInc_dvd_oneHitCompanion {n : ℕ} (hn : 2 ≤ n) :
    lcmInc n ∣ oneHitCompanion n :=
  (lcmInc_dvd_prodCompanion hn).trans (prodCompanion_dvd_oneHitCompanion hn)

/-- Total `1`-hit deficit `\sum_p \delta^{(1)}_p(n)`. -/
@[expose] def totalDeficit (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, oneHitDeficit p n

/-- Definitional equation for `totalDeficit`. -/
lemma totalDeficit_def (n : ℕ) :
    totalDeficit n = ∑ p ∈ n.primeFactors, oneHitDeficit p n := rfl

/-- Summation of `oneHitDeficit p n` over any finite superset of `n.primeFactors` equals
`totalDeficit n`. -/
lemma sum_oneHitDeficit_eq_totalDeficit {n : ℕ} {S : Finset ℕ} (hS : n.primeFactors ⊆ S) :
    ∑ p ∈ S, oneHitDeficit p n = totalDeficit n := by
  rw [totalDeficit_def, ← Finset.sum_subset hS]
  intro p _ hp_not
  exact oneHitDeficit_eq_zero_of_not_mem_primeFactors hp_not

/-- If `totalDeficit n = 0`, then `B^{(1)}_n = 1`. -/
lemma oneHitCompanion_eq_one_of_totalDeficit_eq_zero {n : ℕ} (h : totalDeficit n = 0) :
    oneHitCompanion n = 1 := by
  rw [totalDeficit_def, Finset.sum_eq_zero_iff] at h
  rw [oneHitCompanion_def]
  exact Finset.prod_eq_one fun p hp ↦ by rw [h p hp, pow_zero]

private lemma exists_unique_eq_one_of_sum_eq_one {α : Type*}
    {S : Finset α} {f : α → ℕ} (h : ∑ a ∈ S, f a = 1) :
    ∃ a ∈ S, f a = 1 ∧ ∀ b ∈ S, b ≠ a → f b = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at h
  | insert a T haT ih =>
    rw [Finset.sum_insert haT] at h
    rcases Nat.eq_zero_or_pos (f a) with ha0 | ha_pos
    · rw [ha0, zero_add] at h
      obtain ⟨c, hcT, hc1, hother⟩ := ih h
      refine ⟨c, Finset.mem_insert_of_mem hcT, hc1, fun b hb hbc ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbT
      · exact ha0
      · exact hother b hbT hbc
    · have hsum0 : ∑ b ∈ T, f b = 0 := by omega
      have ha1 : f a = 1 := by omega
      rw [Finset.sum_eq_zero_iff] at hsum0
      refine ⟨a, Finset.mem_insert_self a T, ha1, fun b hb hba ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbT
      · exact absurd rfl hba
      · exact hsum0 b hbT

/-- If `totalDeficit n = 1`, then `B^{(1)}_n` is prime. -/
lemma exists_prime_oneHitCompanion_eq_of_totalDeficit_eq_one {n : ℕ} (h : totalDeficit n = 1) :
    ∃ p : ℕ, p.Prime ∧ oneHitCompanion n = p := by
  rw [totalDeficit_def] at h
  obtain ⟨p, hp_mem, hp_eq, hother⟩ := exists_unique_eq_one_of_sum_eq_one h
  refine ⟨p, Nat.prime_of_mem_primeFactors hp_mem, ?_⟩
  rw [oneHitCompanion_def, Finset.prod_eq_single p]
  · rw [hp_eq, pow_one]
  · intro q hq_mem hqp
    rw [hother q hq_mem hqp, pow_zero]
  · intro hp_not
    exact absurd hp_mem hp_not

/-- The deficit criterion: if `\sum_p \delta^{(1)}_p(n) \le 1` (with `2 \le n`), then
`b_n \in \{1\} \cup \mathbb{P}`. -/
theorem lcmInc_eq_one_or_prime_of_totalDeficit_le_one {n : ℕ} (hn : 2 ≤ n)
    (h : totalDeficit n ≤ 1) :
    lcmInc n = 1 ∨ (lcmInc n).Prime := by
  have hdvd := lcmInc_dvd_oneHitCompanion hn
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · rw [oneHitCompanion_eq_one_of_totalDeficit_eq_zero h0, Nat.dvd_one] at hdvd
    exact Or.inl hdvd
  · obtain ⟨p, hp, hB1⟩ := exists_prime_oneHitCompanion_eq_of_totalDeficit_eq_one h1
    rw [hB1] at hdvd
    rcases (Nat.dvd_prime hp).mp hdvd with h_one | h_p
    · exact Or.inl h_one
    · exact Or.inr (h_p ▸ hp)

/-- Worked example (`n = 50`): `b_{50} \in \{1\} \cup \mathbb{P}` via the deficit criterion. -/
theorem lcmInc_50_eq_one_or_prime : lcmInc 50 = 1 ∨ (lcmInc 50).Prime := by
  refine lcmInc_eq_one_or_prime_of_totalDeficit_le_one (by norm_num) ?_
  have htot : totalDeficit 50 = 0 := by
    rw [totalDeficit_def]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hp_le := Nat.le_of_dvd (by norm_num) hp_dvd
    have : p ∈ (Finset.Icc 2 50).filter (fun q : ℕ ↦ q.Prime ∧ q ∣ 50) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.two_le, hp_le⟩, hp_prime, hp_dvd⟩
    have hset : (Finset.Icc 2 50).filter (fun q : ℕ ↦ q.Prime ∧ q ∣ 50) = {2, 5} := by decide
    rw [hset] at this
    rcases Finset.mem_insert.mp this with rfl | hp5
    · rw [oneHitDeficit_def, factorization_50_two, oneHitStock_two_49]
      norm_num
    · rw [Finset.mem_singleton.mp hp5]
      exact oneHitDeficit_five_50
  omega

end Papers.arxiv_2510_18891
