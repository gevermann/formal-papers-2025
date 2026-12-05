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

public import PaperLib.NumberTheory.Prime.BatemanHorn.Dickson
public import PaperLib.NumberTheory.Prime.GoldbachTwin
public import PaperLib.NumberTheory.Sieve.ProgressionTwinSieve
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The $K = 2$ LCM Recurrence and Twin Primes

This module formalizes the $K = 2$ LCM recurrence $x_1 = 1$,
$x_n = 2 x_{n-1} + \mathrm{lcm}(n, x_{n-1})$ ($n \ge 2$), its multiplicative increments
$c_n = n / \gcd(n, x_{n-1})$ (OEIS A135508), and the twin-prime structure theorems from
Benoît Cloitre, *Primes in LCM recurrences* (`arXiv:2510.18891v3`), Sections 1.3 and 6.1–6.5,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_18891.k2Seq`: the $K = 2$ LCM recurrence sequence $(x_n)$.
* `Papers.arxiv_2510_18891.k2Inc`: the multiplicative increment sequence $(c_n)$.
* `Papers.arxiv_2510_18891.ConjectureC1`: the global conjecture that $c_n \in \{1\} \cup \PP$
  for all $n \ge 2$.
* `Papers.arxiv_2510_18891.k2Inc_add_two_eq_one_of_twin`: twin-prime inhibition.
* `Papers.arxiv_2510_18891.prime_sub_two_of_k2Inc_eq_one` and
  `Papers.arxiv_2510_18891.twinPrimeConjecture_of_infinite_k2Inc_eq_one`: twin-prime
  certification and reduction to `Nat.TwinPrimeConjecture` under `ConjectureC1`.
* `Papers.arxiv_2510_18891.k2Inc_twin_of_five_lt`: automatic inhibition beyond $(5, 7)$.
* `Papers.arxiv_2510_18891.staircaseThreshold` and
  `Papers.arxiv_2510_18891.padicValNat_two_k2Seq_and_k2Inc_staircase`: the unconditional
  $2$-adic staircase characterization, yielding `k2Inc_eq_two_of_even` and
  `infinite_setOf_k2Inc_eq_two`.
* `Papers.arxiv_2510_18891.k2Inc_prime_eq_self_of_not_prime_sub_two`: McEachen's observation.
* `Papers.arxiv_2510_18891.le_padicValNat_of_k2Inc_eq_prime`,
  `Papers.arxiv_2510_18891.barrier_larger_twin`, and
  `Papers.arxiv_2510_18891.k2Inc_ne_larger_twin_of_lt_sq_all`: the valuation barrier for larger
  twin primes.
* `Papers.arxiv_2510_18891.k2Inc_prime_eq_one_iff`,
  `Papers.arxiv_2510_18891.twinPrimePairCount`,
  `Papers.arxiv_2510_18891.twinPrimePairCount_eq_twinPrimeCount_sub_two`,
  `Papers.arxiv_2510_18891.card_prime_k2Inc_eq_one_eq_twinPrimePairCount_sub_one`, and
  `Papers.arxiv_2510_18891.card_prime_k2Inc_eq_one_isEquivalent_hardyLittlewood`:
  exact twin-prime detection, counting identity, and Hardy–Littlewood asymptotic frequency.

## Source correspondence

All references are to `Primes_LCM_V3.tex` (`arXiv:2510.18891v3`):
* Section 1.3: `twin_intro`, `k2Inc_eleven_and_thirteen`.
* Section 6 intro (`x_n`, `c_n`, OEIS A135508 values): `k2Seq`, `k2Inc`, `k2Inc_initial_values`.
* Section 6.1: `k2Inc_add_two_eq_one_of_twin`,
  `prime_sub_two_of_k2Inc_eq_one`, `infinite_twinPrimes_of_infinite_k2Inc_eq_one`,
  `twinPrimeConjecture_of_infinite_k2Inc_eq_one`.
* Section 6.2 (`\label{prop:auto-inhibition}`, $(5,7)$ values):
  `k2Inc_twin_of_five_lt`, `k2Inc_larger_twin_eq_one`, `k2Seq_four`, `k2Inc_five`, `k2Inc_seven`,
  `k2Inc_seven_multiples`.
* Section 6.3: `staircaseThreshold`,
  `padicValNat_two_k2Seq_and_k2Inc_staircase`, `k2Inc_eq_two_of_even`,
  `infinite_setOf_k2Inc_eq_two`, `k2Inc_prime_eq_self_of_not_prime_sub_two`.
* Section 6.4:
  `le_padicValNat_of_k2Inc_eq_prime`, `padicValNat_two_k2Seq_two_and_k2Inc_eight`,
  `barrier_larger_twin`, `k2Inc_ne_larger_twin_of_lt_sq_all`.
* Section 6.5 (`\label{prop:detection}`, counting identity, Hardy–Littlewood Conjecture B):
  `k2Inc_prime_eq_one_iff`, `twinPrimePairCount`, `twinPrimePairCount_eq_twinPrimeCount_sub_two`,
  `card_prime_k2Inc_eq_one_eq_twinPrimePairCount_sub_one`,
  `card_prime_k2Inc_eq_one_isEquivalent_hardyLittlewood`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_18891

open PaperLib

/-! ### The $K = 2$ Recurrence and Basic API -/

/-- The $K = 2$ LCM recurrence defined by $x_1 = 1$ and
$x_n = 2 x_{n-1} + \mathrm{lcm}(n, x_{n-1})$ for $n \ge 2$ (with dummy value $x_0 = 0$). -/
@[expose]
def k2Seq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * k2Seq (n + 1) + Nat.lcm (n + 2) (k2Seq (n + 1))

/-- The multiplicative increment $c_n = n / \gcd(n, x_{n-1})$ of the $K = 2$ LCM recurrence. -/
@[expose]
def k2Inc (n : ℕ) : ℕ :=
  n / Nat.gcd n (k2Seq (n - 1))

@[simp, grind =]
theorem k2Seq_zero : k2Seq 0 = 0 := rfl

@[simp, grind =]
theorem k2Seq_one : k2Seq 1 = 1 := rfl

theorem k2Seq_succ_succ (n : ℕ) :
    k2Seq (n + 2) = 2 * k2Seq (n + 1) + Nat.lcm (n + 2) (k2Seq (n + 1)) := rfl

theorem k2Inc_def (n : ℕ) : k2Inc n = n / Nat.gcd n (k2Seq (n - 1)) := rfl

/-- The recurrence relation for `k2Seq n` at any index `n ≥ 2`. -/
theorem k2Seq_succ_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    k2Seq n = 2 * k2Seq (n - 1) + Nat.lcm n (k2Seq (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Every term `k2Seq n` with `1 ≤ n` is strictly positive. -/
theorem k2Seq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < k2Seq n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [k2Seq_succ_succ]
      have hpos : 0 < k2Seq (m + 1) := ih (by omega)
      omega

private theorem k2Seq_ne_zero {n : ℕ} (hn : 1 ≤ n) : k2Seq n ≠ 0 :=
  (k2Seq_pos hn).ne'

/-- Multiplicative form of the recurrence: $x_n = x_{n-1}(2 + c_n)$ for $n \ge 2$. -/
theorem k2Seq_eq_mul_two_add {n : ℕ} (hn : 2 ≤ n) :
    k2Seq n = k2Seq (n - 1) * (2 + k2Inc n) := by
  rw [k2Seq_succ_of_two_le hn, k2Inc_def]
  set g := Nat.gcd n (k2Seq (n - 1))
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hmul : Nat.lcm n (k2Seq (n - 1)) * g = (k2Seq (n - 1) * (n / g)) * g := by
    rw [Nat.lcm_mul_gcd]
    have hdiv : n / g * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n (k2Seq (n - 1)))
    calc
      n * k2Seq (n - 1) = (n / g * g) * k2Seq (n - 1) := by rw [hdiv]
      _ = k2Seq (n - 1) * (n / g) * g := by ring
  have hlcm : Nat.lcm n (k2Seq (n - 1)) = k2Seq (n - 1) * (n / g) :=
    Nat.eq_of_mul_eq_mul_right hg_pos hmul
  rw [hlcm]
  ring

/-- Successor divisibility: $x_n \mid x_{n+1}$ for all $n \ge 1$. -/
theorem k2Seq_dvd_succ {n : ℕ} (hn : 1 ≤ n) : k2Seq n ∣ k2Seq (n + 1) := by
  nth_rw 2 [k2Seq_eq_mul_two_add (by omega)]
  rw [Nat.add_sub_cancel]
  exact dvd_mul_right _ _

/-- Monotone divisibility along the sequence: $x_m \mid x_n$ whenever $1 \le m \le n$. -/
theorem k2Seq_dvd_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : k2Seq m ∣ k2Seq n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact dvd_refl _
    · exact (ih (by omega)).trans (k2Seq_dvd_succ (by omega))

/-- Product representation $x_n = \prod_{k=2}^{n} (2 + c_k)$ for all $n \ge 1$. -/
theorem k2Seq_eq_prod_Icc {n : ℕ} (hn : 1 ≤ n) :
    k2Seq n = ∏ k ∈ Finset.Icc 2 n, (2 + k2Inc k) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hk1 : 1 ≤ m + 1 := by omega
      have hk2 : 2 ≤ m + 2 := by omega
      have hIcc : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 2 ∉ Finset.Icc 2 (m + 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.prod_insert hnotmem, k2Seq_eq_mul_two_add hk2,
        show m + 2 - 1 = m + 1 by omega, ih hk1, mul_comm]

/-- For every $n$, $c_n \mid n$. -/
theorem k2Inc_dvd (n : ℕ) : k2Inc n ∣ n :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n (k2Seq (n - 1)))

/-- For every $n \ge 2$, $1 \le c_n$. -/
theorem one_le_k2Inc {n : ℕ} (hn : 2 ≤ n) : 1 ≤ k2Inc n := by
  rw [k2Inc_def]
  exact Nat.div_pos (Nat.gcd_le_left _ (by omega)) (Nat.gcd_pos_of_pos_left _ (by omega))

/-- For every $n$, $c_n \le n$. -/
theorem k2Inc_le (n : ℕ) : k2Inc n ≤ n :=
  Nat.div_le_self n _

/-- At every prime index $p$, $c_p \in \{1, p\}$. -/
theorem k2Inc_prime_eq_one_or_self {p : ℕ} (hp : p.Prime) : k2Inc p = 1 ∨ k2Inc p = p :=
  hp.eq_one_or_self_of_dvd (k2Inc p) (k2Inc_dvd p)

/-! ### Initial OEIS A135508 Values and Exception $(5, 7)$ -/

/-- The initial terms $c_2, \dots, c_{11}$ of OEIS A135508. -/
theorem k2Inc_initial_values :
    [2, 3, 4, 5, 6, 7, 8, 9, 10, 11].map k2Inc = [2, 3, 1, 1, 1, 7, 2, 1, 1, 11] := by
  decide

/-- The fourth term $x_4 = 60$. -/
theorem k2Seq_four : k2Seq 4 = 60 := by decide

/-- At index $5$, $c_5 = 1$. -/
theorem k2Inc_five : k2Inc 5 = 1 := by decide

/-- At index $7$, $c_7 = 7$. -/
theorem k2Inc_seven : k2Inc 7 = 7 := by decide

/-- Early appearances of $7$ in the increment sequence at $n = 7, 14, 21, 28, 35, 42$. -/
theorem k2Inc_seven_multiples :
    [7, 14, 21, 28, 35, 42].map k2Inc = [7, 7, 7, 7, 7, 7] := by
  decide

/-! ### Conjecture $\mathrm{C}_1$ -/

/-- Global conjecture $\mathrm{C}_1$: for every $n \ge 2$, the multiplicative increment $c_n$ is
either $1$ or prime. -/
@[expose]
def ConjectureC1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → k2Inc n = 1 ∨ (k2Inc n).Prime

theorem conjectureC1_def :
    ConjectureC1 = (∀ n : ℕ, 2 ≤ n → k2Inc n = 1 ∨ (k2Inc n).Prime) := rfl

@[simp, grind =]
theorem conjectureC1_iff :
    ConjectureC1 ↔ ∀ n : ℕ, 2 ≤ n → k2Inc n = 1 ∨ (k2Inc n).Prime := Iff.rfl

/-! ### Inhibition and Certification -/

/-- Twin-prime inhibition: if $(p, p+2)$ are twin primes and $c_p = p$, then $c_{p+2} = 1$. -/
theorem k2Inc_add_two_eq_one_of_twin {p : ℕ} (hp : p.Prime) (hp2 : (p + 2).Prime)
    (hcp : k2Inc p = p) : k2Inc (p + 2) = 1 := by
  have hp2_ge : 2 ≤ p := hp.two_le
  have hp1_ge : 1 ≤ p := hp.one_le
  have hdvd_p : p + 2 ∣ k2Seq p := by
    rw [k2Seq_eq_mul_two_add hp2_ge, hcp, add_comm 2 p]
    exact dvd_mul_left _ _
  have hdvd : p + 2 ∣ k2Seq (p + 1) := hdvd_p.trans (k2Seq_dvd_succ hp1_ge)
  rw [k2Inc_def, show p + 2 - 1 = p + 1 by omega, Nat.gcd_eq_left hdvd, Nat.div_self hp2.pos]

/-- Twin-prime certification: assuming `ConjectureC1`, if $q \ge 5$ is prime and $c_q = 1$, then
$q - 2$ is prime. -/
theorem prime_sub_two_of_k2Inc_eq_one (hC1 : ConjectureC1) {q : ℕ} (hq5 : 5 ≤ q)
    (hq : q.Prime) (hcq : k2Inc q = 1) : (q - 2).Prime := by
  have hgcd_eq : Nat.gcd q (k2Seq (q - 1)) = q := by
    have hmul : k2Inc q * Nat.gcd q (k2Seq (q - 1)) = q := by
      rw [k2Inc_def]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left q (k2Seq (q - 1)))
    rw [hcq, one_mul] at hmul
    exact hmul
  have hdvd_prod : q ∣ ∏ k ∈ Finset.Icc 2 (q - 1), (2 + k2Inc k) := by
    rw [← k2Seq_eq_prod_Icc (by omega)]
    nth_rw 1 [← hgcd_eq]
    exact Nat.gcd_dvd_right q (k2Seq (q - 1))
  obtain ⟨k, hk_mem, hq_dvd⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hdvd_prod
  rw [Finset.mem_Icc] at hk_mem
  have hk_ge2 : 2 ≤ k := hk_mem.1
  have hk_le : k ≤ q - 1 := hk_mem.2
  have hck_ge1 : 1 ≤ k2Inc k := one_le_k2Inc hk_ge2
  have hck_le : k2Inc k ≤ k := k2Inc_le k
  obtain ⟨m, hm⟩ := hq_dvd
  have hm_eq1 : m = 1 := by
    by_contra hm_ne
    have hm_ge2 : 2 ≤ m := by
      cases m with
      | zero => omega
      | succ m' =>
        cases m' with
        | zero => exact (hm_ne rfl).elim
        | succ _ => omega
    have hbig : q * 2 ≤ q * m := Nat.mul_le_mul_left q hm_ge2
    omega
  have hck_eq : k2Inc k = q - 2 := by
    rw [hm_eq1, mul_one] at hm
    omega
  have hdvd_k : q - 2 ∣ k := hck_eq ▸ k2Inc_dvd k
  obtain ⟨t, ht⟩ := hdvd_k
  have ht_eq1 : t = 1 := by
    by_contra ht_ne
    have ht_ge2 : 2 ≤ t := by
      cases t with
      | zero => omega
      | succ t' =>
        cases t' with
        | zero => exact (ht_ne rfl).elim
        | succ _ => omega
    have hbig : (q - 2) * 2 ≤ (q - 2) * t := Nat.mul_le_mul_left (q - 2) ht_ge2
    omega
  have hk_eq : k = q - 2 := by
    rw [ht, ht_eq1, mul_one]
  have hck_qm2 : k2Inc (q - 2) = q - 2 := hk_eq ▸ hck_eq
  rcases hC1 (q - 2) (by omega) with h1 | hprime
  · omega
  · rwa [hck_qm2] at hprime

/-- Conditional reduction to the Twin Prime Conjecture: under `ConjectureC1`, infinitely many
primes $q$ with $c_q = 1$ imply infinitely many twin prime pairs. -/
theorem infinite_twinPrimes_of_infinite_k2Inc_eq_one (hC1 : ConjectureC1)
    (hinf : {q : ℕ | q.Prime ∧ k2Inc q = 1}.Infinite) :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
  let S : Set ℕ := {q : ℕ | q.Prime ∧ k2Inc q = 1 ∧ 5 ≤ q}
  have hS_sub : {q : ℕ | q.Prime ∧ k2Inc q = 1} \ (Finset.range 5 : Set ℕ) ⊆ S := by
    intro q hq
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, not_lt] at hq
    exact ⟨hq.1.1, hq.1.2, hq.2⟩
  have hS_inf : S.Infinite := (hinf.sdiff (Finset.finite_toSet _)).mono hS_sub
  have hinj : Set.InjOn (fun q : ℕ => q - 2) S := by
    intro a ha b hb hab
    have ha5 : 5 ≤ a := ha.2.2
    have hb5 : 5 ≤ b := hb.2.2
    dsimp only at hab
    omega
  have himg : ((fun q : ℕ => q - 2) '' S).Infinite := hS_inf.image hinj
  refine himg.mono ?_
  rintro p ⟨q, hqS, rfl⟩
  have hq5 : 5 ≤ q := hqS.2.2
  have hqm2 : (q - 2).Prime := prime_sub_two_of_k2Inc_eq_one hC1 hq5 hqS.1 hqS.2.1
  have hadd : q - 2 + 2 = q := by omega
  exact ⟨hqm2, hadd ▸ hqS.1⟩

/-- Conditional reduction to `Nat.TwinPrimeConjecture`: under `ConjectureC1`, infinitely many
primes $q$ with $c_q = 1$ imply the Twin Prime Conjecture. -/
theorem twinPrimeConjecture_of_infinite_k2Inc_eq_one (hC1 : ConjectureC1)
    (hinf : {q : ℕ | q.Prime ∧ k2Inc q = 1}.Infinite) : Nat.TwinPrimeConjecture := by
  rw [Nat.twinPrimeConjecture_iff]
  simpa only [Nat.isLowerTwinPrime_def] using
    infinite_twinPrimes_of_infinite_k2Inc_eq_one hC1 hinf

/-! ### Automatic Inhibition Beyond $(5, 7)$ -/

/-- Under `ConjectureC1`, every twin prime pair $(p, p+2)$ with $p > 5$ satisfies
$c_p = p$ and $c_{p+2} = 1$. -/
theorem k2Inc_twin_of_five_lt (hC1 : ConjectureC1) {p : ℕ} (hp5 : 5 < p)
    (hp : p.Prime) (hp2 : (p + 2).Prime) : k2Inc p = p ∧ k2Inc (p + 2) = 1 := by
  have hcp : k2Inc p = p := by
    rcases k2Inc_prime_eq_one_or_self hp with h1 | hself
    · exfalso
      have hpm2 : (p - 2).Prime := prime_sub_two_of_k2Inc_eq_one hC1 (by omega) hp h1
      have h3p : ¬ 3 ∣ p := by
        intro h
        rcases hp.eq_one_or_self_of_dvd 3 h with h31 | h3p <;> omega
      have h3p2 : ¬ 3 ∣ p + 2 := by
        intro h
        rcases hp2.eq_one_or_self_of_dvd 3 h with h31 | h3p <;> omega
      have h3pm2 : 3 ∣ p - 2 := by omega
      rcases hpm2.eq_one_or_self_of_dvd 3 h3pm2 with h31 | h3eq <;> omega
    · exact hself
  exact ⟨hcp, k2Inc_add_two_eq_one_of_twin hp hp2 hcp⟩

/-- Under `ConjectureC1`, the larger member $q \ge 13$ of any twin prime pair satisfies
$c_q = 1$. -/
theorem k2Inc_larger_twin_eq_one (hC1 : ConjectureC1) {q : ℕ} (hq13 : 13 ≤ q)
    (hq : q.Prime) (hq2 : (q - 2).Prime) : k2Inc q = 1 := by
  have hadd : q - 2 + 2 = q := by omega
  have hp2 : (q - 2 + 2).Prime := hadd ▸ hq
  have hres := (k2Inc_twin_of_five_lt hC1 (by omega) hq2 hp2).2
  rwa [hadd] at hres

/-- Two-part twin-prime detection theorem from the introduction. -/
theorem twin_intro :
    (∀ p : ℕ, 5 < p → p.Prime → (p + 2).Prime → k2Inc p = p → k2Inc (p + 2) = 1) ∧
      (ConjectureC1 → ∀ q : ℕ, 5 ≤ q → q.Prime → k2Inc q = 1 → (q - 2).Prime) :=
  ⟨fun _ _ hp hp2 hcp => k2Inc_add_two_eq_one_of_twin hp hp2 hcp,
   fun hC1 _ hq5 hq hcq => prime_sub_two_of_k2Inc_eq_one hC1 hq5 hq hcq⟩

/-- Non-degenerate witness for twin-prime inhibition at the twin pair $(11, 13)$:
both $11$ and $13$ are prime, $c_{11} = 11$, and $c_{13} = 1$. -/
theorem k2Inc_eleven_and_thirteen :
    Nat.Prime 11 ∧ Nat.Prime 13 ∧ k2Inc 11 = 11 ∧ k2Inc 13 = 1 := by
  decide

/-! ### The $2$-Adic Staircase and McEachen's Observation -/

/-- The staircase thresholds $m_k = 2 \cdot 4^k$ for $k \ge 0$. -/
@[expose]
def staircaseThreshold (k : ℕ) : ℕ :=
  2 * 4 ^ k

theorem staircaseThreshold_def (k : ℕ) : staircaseThreshold k = 2 * 4 ^ k := rfl

/-- Closed power-of-$2$ form $m_k = 2^{2k+1}$. -/
theorem staircaseThreshold_eq_two_pow (k : ℕ) : staircaseThreshold k = 2 ^ (2 * k + 1) := by
  rw [staircaseThreshold_def]
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, ← pow_mul, mul_comm 2 k, pow_add, pow_one, mul_comm]

private theorem padicValNat_mul_eq {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [Nat.padicValNat_def]
  exact Nat.multiplicity_mul ha hb

private theorem padicValNat_gcd_eq_min {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (Nat.gcd a b) = min (padicValNat p a) (padicValNat p b) := by
  have hg : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  have hiff (r : ℕ) :
      r ≤ padicValNat p (Nat.gcd a b) ↔ r ≤ min (padicValNat p a) (padicValNat p b) := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
      ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hg,
      le_min_iff,
      ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one ha,
      ← Nat.pow_dvd_iff_le_multiplicity hp.ne_one hb,
      Nat.dvd_gcd_iff]
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

private theorem padicValNat_k2Inc {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    padicValNat p (k2Inc n) = padicValNat p n - padicValNat p (k2Seq (n - 1)) := by
  have hm : k2Seq (n - 1) ≠ 0 := k2Seq_ne_zero (by omega)
  have hg : Nat.gcd n (k2Seq (n - 1)) ≠ 0 := Nat.gcd_ne_zero_left (by omega)
  have hc : k2Inc n ≠ 0 := Nat.ne_of_gt (one_le_k2Inc hn)
  have hmul : k2Inc n * Nat.gcd n (k2Seq (n - 1)) = n := by
    rw [k2Inc_def]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left n (k2Seq (n - 1)))
  have hval : padicValNat p n =
      padicValNat p (k2Inc n) + padicValNat p (Nat.gcd n (k2Seq (n - 1))) := by
    nth_rw 1 [← hmul]
    exact padicValNat_mul_eq hp hc hg
  rw [padicValNat_gcd_eq_min hp (by omega) hm] at hval
  omega

private theorem padicValNat_two_eq_zero_iff_odd {m : ℕ} (hm : m ≠ 0) :
    padicValNat 2 m = 0 ↔ Odd m := by
  rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
  simp only [OfNat.ofNat_ne_one, hm, false_or, ← even_iff_two_dvd, Nat.not_even_iff_odd]

private theorem padicValNat_two_lt_of_lt_pow {n e : ℕ} (hn : 0 < n) (hlt : n < 2 ^ e) :
    padicValNat 2 n < e := by
  by_contra hle
  push Not at hle
  have hdvd : 2 ^ e ∣ n := by
    rw [Nat.padicValNat_def] at hle
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hn.ne').mpr hle
  exact absurd (Nat.le_of_dvd hn hdvd) (not_le_of_gt hlt)

private theorem staircase_block_step {k : ℕ}
    (hstart : padicValNat 2 (k2Seq (staircaseThreshold k)) = 2 * k + 2) :
    (∀ n, staircaseThreshold k ≤ n → n ≤ staircaseThreshold (k + 1) - 1 →
      padicValNat 2 (k2Seq n) = 2 * k + 2) ∧
    (∀ n, staircaseThreshold k < n → n < staircaseThreshold (k + 1) →
      Odd (k2Inc n)) := by
  have hm_pos : 2 ≤ staircaseThreshold k := by
    rw [staircaseThreshold_def]
    have hpow : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
    omega
  have hval_seq : ∀ d : ℕ, staircaseThreshold k + d ≤ staircaseThreshold (k + 1) - 1 →
      padicValNat 2 (k2Seq (staircaseThreshold k + d)) = 2 * k + 2 := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hstart
    | succ d ih =>
      intro hle
      have hprev : padicValNat 2 (k2Seq (staircaseThreshold k + d)) = 2 * k + 2 := ih (by omega)
      set n := staircaseThreshold k + d + 1
      have hn2 : 2 ≤ n := by omega
      have hn_lt : n < 2 ^ (2 * k + 3) := by
        have heq : staircaseThreshold (k + 1) = 2 ^ (2 * k + 3) := by
          rw [staircaseThreshold_eq_two_pow]
          ring_nf
        rw [← heq]
        omega
      have hvn : padicValNat 2 n ≤ 2 * k + 2 :=
        Nat.lt_succ_iff.mp (padicValNat_two_lt_of_lt_pow (by omega) hn_lt)
      have hvc_zero : padicValNat 2 (k2Inc n) = 0 := by
        rw [padicValNat_k2Inc Nat.prime_two hn2, Nat.add_sub_cancel, hprev]
        omega
      have hodd_c : Odd (k2Inc n) :=
        (padicValNat_two_eq_zero_iff_odd (Nat.ne_of_gt (one_le_k2Inc hn2))).mp hvc_zero
      have hodd_add : Odd (2 + k2Inc n) := by
        simpa [add_comm] using hodd_c.add_even (by decide : Even 2)
      have hv_add : padicValNat 2 (2 + k2Inc n) = 0 :=
        (padicValNat_two_eq_zero_iff_odd (by omega)).mpr hodd_add
      have hseq_eq : k2Seq n = k2Seq (staircaseThreshold k + d) * (2 + k2Inc n) := by
        simpa [n] using k2Seq_eq_mul_two_add hn2
      change padicValNat 2 (k2Seq n) = 2 * k + 2
      rw [hseq_eq, padicValNat_mul_eq Nat.prime_two (k2Seq_ne_zero (by omega)) (by omega),
        hprev, hv_add, add_zero]
  refine ⟨fun n hlo hhi => ?_, fun n hlo hhi => ?_⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlo
    exact hval_seq d hhi
  · have hn2 : 2 ≤ n := by omega
    have hprev : padicValNat 2 (k2Seq (n - 1)) = 2 * k + 2 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show staircaseThreshold k ≤ n - 1 by omega)
      rw [hd]
      exact hval_seq d (by omega)
    have hn_lt : n < 2 ^ (2 * k + 3) := by
      have heq : staircaseThreshold (k + 1) = 2 ^ (2 * k + 3) := by
        rw [staircaseThreshold_eq_two_pow]
        ring_nf
      rwa [← heq]
    have hvn : padicValNat 2 n ≤ 2 * k + 2 :=
      Nat.lt_succ_iff.mp (padicValNat_two_lt_of_lt_pow (by omega) hn_lt)
    have hvc_zero : padicValNat 2 (k2Inc n) = 0 := by
      rw [padicValNat_k2Inc Nat.prime_two hn2, hprev]
      omega
    exact (padicValNat_two_eq_zero_iff_odd (Nat.ne_of_gt (one_le_k2Inc hn2))).mp hvc_zero

private theorem staircase_endpoint (k : ℕ) :
    padicValNat 2 (k2Seq (staircaseThreshold k)) = 2 * k + 2 ∧
      k2Inc (staircaseThreshold k) = 2 := by
  induction k with
  | zero =>
    have hst : staircaseThreshold 0 = 2 := by decide
    have hk2 : k2Seq 2 = 4 := by decide
    have hinc : k2Inc 2 = 2 := by decide
    have hval : padicValNat 2 4 = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [Nat.padicValNat_def, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.multiplicity_prime_pow]
    rw [hst, hk2, hinc, hval]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hblock := (staircase_block_step ih.1).1
    have hmk_lt : staircaseThreshold k < staircaseThreshold (k + 1) := by
      rw [staircaseThreshold_def, staircaseThreshold_def, pow_succ]
      have hpow : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
      omega
    have hM_ge2 : 2 ≤ staircaseThreshold (k + 1) := by
      rw [staircaseThreshold_def]
      have hpow : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow (k + 1) 4 (by norm_num)
      omega
    have hm1 : padicValNat 2 (k2Seq (staircaseThreshold (k + 1) - 1)) = 2 * k + 2 :=
      hblock (staircaseThreshold (k + 1) - 1) (by omega) (le_refl _)
    set M := staircaseThreshold (k + 1)
    have hM_eq : M = 2 ^ (2 * k + 3) := by
      change staircaseThreshold (k + 1) = 2 ^ (2 * k + 3)
      rw [staircaseThreshold_eq_two_pow]
      ring_nf
    set x := k2Seq (M - 1)
    have hx_ne : x ≠ 0 := k2Seq_ne_zero (by omega)
    have hdvd_x : 2 ^ (2 * k + 2) ∣ x := by
      rw [Nat.padicValNat_def] at hm1
      exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hx_ne).mpr (le_of_eq hm1.symm)
    have hndvd_x : ¬ 2 ^ (2 * k + 3) ∣ x := by
      intro h
      rw [Nat.padicValNat_def] at hm1
      have hle := (Nat.pow_dvd_iff_le_multiplicity (by decide) hx_ne).mp h
      omega
    have hgcd_eq : Nat.gcd M x = 2 ^ (2 * k + 2) := by
      refine Nat.dvd_antisymm ?_ ?_
      · obtain ⟨j, hj_le, hj_eq⟩ :=
          (Nat.dvd_prime_pow Nat.prime_two).mp (hM_eq ▸ Nat.gcd_dvd_left M x)
        rw [← hM_eq] at hj_eq
        have hj_lt : j ≤ 2 * k + 2 := by
          by_contra hgt
          have hj_eq' : j = 2 * k + 3 := by omega
          apply hndvd_x
          rw [← hj_eq', ← hj_eq]
          exact Nat.gcd_dvd_right M x
        rw [hj_eq]
        exact Nat.pow_dvd_pow 2 hj_lt
      · exact Nat.dvd_gcd (hM_eq ▸ Nat.pow_dvd_pow 2 (by omega)) hdvd_x
    have hc_eq : k2Inc M = 2 := by
      rw [k2Inc_def, hgcd_eq, hM_eq, show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ]
      exact Nat.mul_div_cancel_left 2 (pow_pos (by norm_num) _)
    have hM2 : 2 ≤ M := hM_ge2
    have hv_M : padicValNat 2 (k2Seq M) = 2 * (k + 1) + 2 := by
      rw [k2Seq_eq_mul_two_add hM2, hc_eq,
        padicValNat_mul_eq Nat.prime_two hx_ne (by norm_num)]
      have hval4 : padicValNat 2 4 = 2 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [Nat.padicValNat_def, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.multiplicity_prime_pow]
      rw [show (2 + 2 : ℕ) = 4 by norm_num, hval4, hm1]
      omega
    exact ⟨hv_M, hc_eq⟩

/-- Complete $2$-adic staircase characterization on $[m_k, m_{k+1} - 1]$. -/
theorem padicValNat_two_k2Seq_and_k2Inc_staircase (k : ℕ) :
    (∀ n, staircaseThreshold k ≤ n → n ≤ staircaseThreshold (k + 1) - 1 →
      padicValNat 2 (k2Seq n) = 2 * k + 2) ∧
    k2Inc (staircaseThreshold k) = 2 ∧
    (∀ n, staircaseThreshold k < n → n < staircaseThreshold (k + 1) →
      Odd (k2Inc n)) := by
  have hend := staircase_endpoint k
  have hblk := staircase_block_step hend.1
  exact ⟨hblk.1, hend.2, hblk.2⟩

/-- Projection (i) of the $2$-adic staircase: $v_2(x_n) = 2k + 2$ on $[m_k, m_{k+1} - 1]$. -/
theorem padicValNat_two_k2Seq_staircase {k n : ℕ} (hlo : staircaseThreshold k ≤ n)
    (hhi : n ≤ staircaseThreshold (k + 1) - 1) :
    padicValNat 2 (k2Seq n) = 2 * k + 2 :=
  (padicValNat_two_k2Seq_and_k2Inc_staircase k).1 n hlo hhi

/-- Projection (ii) of the $2$-adic staircase: $c_{m_k} = 2$ for every $k \ge 0$. -/
theorem k2Inc_staircaseThreshold (k : ℕ) : k2Inc (staircaseThreshold k) = 2 :=
  (padicValNat_two_k2Seq_and_k2Inc_staircase k).2.1

/-- Projection (iii) of the $2$-adic staircase: $c_n$ is odd whenever $m_k < n < m_{k+1}$. -/
theorem odd_k2Inc_of_staircase {k n : ℕ} (hlo : staircaseThreshold k < n)
    (hhi : n < staircaseThreshold (k + 1)) : Odd (k2Inc n) :=
  (padicValNat_two_k2Seq_and_k2Inc_staircase k).2.2 n hlo hhi

private theorem exists_staircase_interval {n : ℕ} (hn : 2 ≤ n) :
    ∃ k : ℕ, staircaseThreshold k ≤ n ∧ n < staircaseThreshold (k + 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with hm2 | hm2
    · have hm1 : m = 1 := by omega
      subst hm1
      refine ⟨0, ?_, ?_⟩ <;> decide
    · obtain ⟨k, hklo, hkhi⟩ := ih (by omega)
      by_cases hlt : m + 1 < staircaseThreshold (k + 1)
      · exact ⟨k, by omega, hlt⟩
      · have heq : m + 1 = staircaseThreshold (k + 1) := by omega
        refine ⟨k + 1, by omega, ?_⟩
        rw [heq, staircaseThreshold_def, staircaseThreshold_def, pow_succ]
        have hpow : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow (k + 1) 4 (by norm_num)
        omega

/-- Even-increment dichotomy: if $n \ge 2$ and $c_n$ is even, then $c_n = 2$. -/
theorem k2Inc_eq_two_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even (k2Inc n)) :
    k2Inc n = 2 := by
  obtain ⟨k, hlo, hhi⟩ := exists_staircase_interval hn
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · exact k2Inc_staircaseThreshold k
  · exact absurd (odd_k2Inc_of_staircase hlt hhi) (Nat.not_odd_iff_even.mpr heven)

/-- Infinitely many indices $n \ge 2$ satisfy $c_n = 2$. -/
theorem infinite_setOf_k2Inc_eq_two : {n : ℕ | 2 ≤ n ∧ k2Inc n = 2}.Infinite := by
  have hinj : Function.Injective staircaseThreshold := by
    intro a b hab
    have h4 : 4 ^ a = 4 ^ b := by
      simp only [staircaseThreshold_def] at hab
      omega
    exact Nat.pow_right_injective (by norm_num) h4
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro n ⟨k, rfl⟩
  have hge : 2 ≤ staircaseThreshold k := by
    rw [staircaseThreshold_def]
    have hpow : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
    omega
  exact ⟨hge, k2Inc_staircaseThreshold k⟩

/-- McEachen's observation: under `ConjectureC1`, if $p \ge 5$ is prime and $p - 2$ is not
prime, then $c_p = p$. -/
theorem k2Inc_prime_eq_self_of_not_prime_sub_two (hC1 : ConjectureC1) {p : ℕ} (hp5 : 5 ≤ p)
    (hp : p.Prime) (hcomp : ¬ (p - 2).Prime) : k2Inc p = p := by
  rcases k2Inc_prime_eq_one_or_self hp with h1 | hself
  · exact absurd (prime_sub_two_of_k2Inc_eq_one hC1 hp5 hp h1) hcomp
  · exact hself

/-! ### Valuation Barrier for Larger Twin Primes -/

/-- Valuation barrier: if $v_\ell(x_N) \ge r \ge 1$ for a prime $\ell$ and $N \ge 1$, then any
later index $n \ge N + 1$ with $c_n = \ell$ satisfies $v_\ell(n) \ge r + 1$. -/
theorem le_padicValNat_of_k2Inc_eq_prime {ℓ N r n : ℕ} (hℓ : ℓ.Prime) (hN : 1 ≤ N)
    (hr : 1 ≤ r) (hval : r ≤ padicValNat ℓ (k2Seq N)) (hn : N + 1 ≤ n)
    (hcn : k2Inc n = ℓ) : r + 1 ≤ padicValNat ℓ n := by
  have hdiv : k2Seq N ∣ k2Seq (n - 1) := k2Seq_dvd_of_le hN (by omega)
  have hN_ne : k2Seq N ≠ 0 := by
    intro h0
    rw [h0, Nat.padicValNat_def, multiplicity_zero_right] at hval
    omega
  have hnm1_ne : k2Seq (n - 1) ≠ 0 := k2Seq_ne_zero (by omega)
  have hpow_dvd : ℓ ^ r ∣ k2Seq N := by
    rw [Nat.padicValNat_def] at hval
    exact (Nat.pow_dvd_iff_le_multiplicity hℓ.ne_one hN_ne).mpr hval
  have hle_prev : r ≤ padicValNat ℓ (k2Seq (n - 1)) := by
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity hℓ.ne_one hnm1_ne).mp (hpow_dvd.trans hdiv)
  have hg_ne : Nat.gcd n (k2Seq (n - 1)) ≠ 0 := Nat.gcd_ne_zero_left (by omega)
  have hc_ne : k2Inc n ≠ 0 := Nat.ne_of_gt (one_le_k2Inc (n := n) (by omega))
  have hmul : k2Inc n * Nat.gcd n (k2Seq (n - 1)) = n := by
    rw [k2Inc_def]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left n (k2Seq (n - 1)))
  have hval_n : padicValNat ℓ n =
      padicValNat ℓ (k2Inc n) + padicValNat ℓ (Nat.gcd n (k2Seq (n - 1))) := by
    nth_rw 1 [← hmul]
    exact padicValNat_mul_eq hℓ hc_ne hg_ne
  have hval_ell : padicValNat ℓ ℓ = 1 := by
    have : Fact ℓ.Prime := ⟨hℓ⟩
    rw [Nat.padicValNat_def, Nat.Prime.multiplicity_self]
  rw [hcn, hval_ell, padicValNat_gcd_eq_min hℓ (by omega) hnm1_ne] at hval_n
  omega

/-- Non-degenerate witness for the valuation barrier at $\ell = 2$, $N = 2$, $r = 2$, $n = 8$:
$2$ is prime, $v_2(x_2) \ge 2$, $c_8 = 2$, and $v_2(8) \ge 3$. -/
theorem padicValNat_two_k2Seq_two_and_k2Inc_eight :
    Nat.Prime 2 ∧ 2 ≤ padicValNat 2 (k2Seq 2) ∧ k2Inc 8 = 2 ∧ 3 ≤ padicValNat 2 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨Nat.prime_two, ?_, by decide, ?_⟩
  · have h2 : k2Seq 2 = 2 ^ 2 := by decide
    rw [h2, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
  · have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [h8, Nat.padicValNat_def, Nat.multiplicity_prime_pow]

/-- Valuation barrier for larger twin primes $q \ge 13$ under `ConjectureC1`:
(a) $q \mid x_n$ for all $n \ge q - 2$,
(b) every occurrence $c_m = q$ with $m \ge 2$ satisfies $q^2 \mid m$, and
(c) $c_m \ne q$ for all $2 \le m < q^2$. -/
theorem barrier_larger_twin (hC1 : ConjectureC1) {q : ℕ} (hq13 : 13 ≤ q) (hq : q.Prime)
    (hq2 : (q - 2).Prime) :
    (∀ n, q - 2 ≤ n → q ∣ k2Seq n) ∧
    (∀ m, 2 ≤ m → k2Inc m = q → q ^ 2 ∣ m) ∧
    (∀ m, 2 ≤ m → m < q ^ 2 → k2Inc m ≠ q) := by
  have hadd : q - 2 + 2 = q := by omega
  have hp2 : (q - 2 + 2).Prime := hadd ▸ hq
  have hcq2 : k2Inc (q - 2) = q - 2 :=
    (k2Inc_twin_of_five_lt hC1 (by omega) hq2 hp2).1
  have hq_dvd_base : q ∣ k2Seq (q - 2) := by
    rw [k2Seq_eq_mul_two_add (by omega), hcq2, show 2 + (q - 2) = q by omega]
    exact dvd_mul_left _ _
  have ha : ∀ n, q - 2 ≤ n → q ∣ k2Seq n := fun n hn =>
    hq_dvd_base.trans (k2Seq_dvd_of_le (by omega) hn)
  have hb : ∀ m, 2 ≤ m → k2Inc m = q → q ^ 2 ∣ m := by
    intro m hm hcm
    have hm_ge_q : q ≤ m := by
      calc
        q = k2Inc m := hcm.symm
        _ ≤ m := k2Inc_le m
    have hval1 : 1 ≤ padicValNat q (k2Seq (q - 2)) := by
      have : Fact q.Prime := ⟨hq⟩
      rw [Nat.padicValNat_def]
      exact one_le_multiplicity_of_dvd (k2Seq_ne_zero (by omega)) hq_dvd_base
    have hval2 : 2 ≤ padicValNat q m :=
      le_padicValNat_of_k2Inc_eq_prime hq (by omega) (le_refl 1) hval1 (by omega) hcm
    rw [Nat.padicValNat_def] at hval2
    exact (Nat.pow_dvd_iff_le_multiplicity hq.ne_one (by omega)).mpr hval2
  have hc : ∀ m, 2 ≤ m → m < q ^ 2 → k2Inc m ≠ q := by
    intro m hm hlt hcm
    have hdvd := hb m hm hcm
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (not_le_of_gt hlt)
  exact ⟨ha, hb, hc⟩

/-- Under `ConjectureC1`, for every larger twin prime $q \ge 13$ and $n \ge q - 2$, $q \mid x_n$. -/
theorem prime_dvd_k2Seq_of_larger_twin (hC1 : ConjectureC1) {q n : ℕ} (hq13 : 13 ≤ q)
    (hq : q.Prime) (hq2 : (q - 2).Prime) (hn : q - 2 ≤ n) : q ∣ k2Seq n :=
  (barrier_larger_twin hC1 hq13 hq hq2).1 n hn

/-- Under `ConjectureC1`, for every larger twin prime $q \ge 13$ and $m \ge 2$ with $c_m = q$,
$q^2 \mid m$. -/
theorem sq_dvd_of_k2Inc_eq_larger_twin (hC1 : ConjectureC1) {q m : ℕ} (hq13 : 13 ≤ q)
    (hq : q.Prime) (hq2 : (q - 2).Prime) (hm : 2 ≤ m) (hcm : k2Inc m = q) : q ^ 2 ∣ m :=
  (barrier_larger_twin hC1 hq13 hq hq2).2.1 m hm hcm

/-- Under `ConjectureC1`, for every larger twin prime $q \ge 13$ and $2 \le m < q^2$,
$c_m \ne q$. -/
theorem k2Inc_ne_larger_twin_of_lt_sq (hC1 : ConjectureC1) {q m : ℕ} (hq13 : 13 ≤ q)
    (hq : q.Prime) (hq2 : (q - 2).Prime) (hm : 2 ≤ m) (hlt : m < q ^ 2) : k2Inc m ≠ q :=
  (barrier_larger_twin hC1 hq13 hq hq2).2.2 m hm hlt

/-- Under `ConjectureC1`, for every larger twin prime $q \ge 13$ and every index $m < q^2$
(including $m = 0, 1$), $c_m \ne q$. -/
theorem k2Inc_ne_larger_twin_of_lt_sq_all (hC1 : ConjectureC1) {q m : ℕ} (hq13 : 13 ≤ q)
    (hq : q.Prime) (hq2 : (q - 2).Prime) (hlt : m < q ^ 2) : k2Inc m ≠ q := by
  by_cases hm : 2 ≤ m
  · exact k2Inc_ne_larger_twin_of_lt_sq hC1 hq13 hq hq2 hm hlt
  · have hle : k2Inc m ≤ m := k2Inc_le m
    omega

/-! ### Exact Twin-Prime Detection and Counting Identity -/

/-- Exact twin-prime detection: under `ConjectureC1`, for every prime $q \ge 5$,
$c_q = 1$ if and only if $q - 2$ is prime and $q \ne 7$. -/
theorem k2Inc_prime_eq_one_iff (hC1 : ConjectureC1) {q : ℕ} (hq5 : 5 ≤ q) (hq : q.Prime) :
    k2Inc q = 1 ↔ (q - 2).Prime ∧ q ≠ 7 := by
  constructor
  · intro hcq
    refine ⟨prime_sub_two_of_k2Inc_eq_one hC1 hq5 hq hcq, ?_⟩
    rintro rfl
    rw [k2Inc_seven] at hcq
    omega
  · rintro ⟨hq2, hne7⟩
    by_cases h13 : 13 ≤ q
    · exact k2Inc_larger_twin_eq_one hC1 h13 hq hq2
    · interval_cases q <;>
        first
        | exact absurd hq (by decide)
        | exact absurd hq2 (by decide)
        | exact absurd rfl hne7
        | exact k2Inc_five

/-- The twin-prime counting function $\pi_2(x)$, counting twin prime pairs $(p, p+2)$ with
$p + 2 \le x$ via their larger prime member $q = p + 2 \le \lfloor x \rfloor$, defined via the
canonical carrier `Nat.twinPrimesModCount x 1 0`. -/
@[expose]
noncomputable def twinPrimePairCount (x : ℝ) : ℕ :=
  Nat.twinPrimesModCount x 1 0

theorem twinPrimePairCount_def (x : ℝ) :
    twinPrimePairCount x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun q : ℕ ↦ q.Prime ∧ (q - 2).Prime)).card := by
  change Nat.twinPrimesModCount x 1 0 = _
  rw [Nat.twinPrimesModCount_def]
  have hIoc : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext q; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hIoc]
  congr 1
  ext q
  simp only [Finset.mem_filter, Nat.isTwinPrimeLarger_iff, Nat.cast_one, Int.modEq_one, and_true]

/-- Identification of `twinPrimePairCount x` (counting larger twin primes $q \le x$) with
`Nat.twinPrimeCount (x - 2)` (counting lower twin primes $p \le x - 2$). -/
theorem twinPrimePairCount_eq_twinPrimeCount_sub_two (x : ℝ) :
    twinPrimePairCount x = Nat.twinPrimeCount (x - 2) := by
  by_cases hx : x < 2
  · have h1 : twinPrimePairCount x = 0 :=
      Nat.twinPrimesModCount_of_lt_five (by linarith) 1 0
    have h2 : Nat.twinPrimeCount (x - 2) = 0 :=
      Nat.twinPrimeCount_eq_zero_of_lt_three (by linarith)
    rw [h1, h2]
  · push Not at hx
    rw [twinPrimePairCount_def, Nat.twinPrimeCount_def]
    refine Finset.card_nbij (fun q : ℕ ↦ q - 2) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      rcases hq with ⟨⟨_, hq_le⟩, hq_prime, hqm2_prime⟩
      have hqm2_ge2 : 2 ≤ q - 2 := hqm2_prime.two_le
      have hq_real : (q : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hq_le
      have hqm2_real : ((q - 2 : ℕ) : ℝ) ≤ x - 2 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
        linarith
      have hqm2_floor : q - 2 ≤ ⌊x - 2⌋₊ := Nat.le_floor hqm2_real
      have hadd : q - 2 + 2 = q := by omega
      exact ⟨⟨by omega, hqm2_floor⟩, hqm2_prime, hadd ▸ hq_prime⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hq₁ hq₂
      have h1 : 2 ≤ q₁ - 2 := hq₁.2.2.two_le
      have h2 : 2 ≤ q₂ - 2 := hq₂.2.2.two_le
      dsimp only at heq
      omega
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨_, hp_le⟩, hp_prime, hp2_prime⟩
      have hp_real : (p : ℝ) ≤ x - 2 := (Nat.le_floor_iff (by linarith)).mp hp_le
      have hp2_floor : p + 2 ≤ ⌊x⌋₊ := by
        refine Nat.le_floor ?_
        push_cast
        linarith
      refine ⟨p + 2, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hp2_floor⟩, hp2_prime, by simpa using hp_prime⟩

/-- Counting identity: assuming `ConjectureC1`, for all $x \ge 7$, the number of primes $q \le x$
with $c_q = 1$ equals $\pi_2(x) - 1$. -/
theorem card_prime_k2Inc_eq_one_eq_twinPrimePairCount_sub_one (hC1 : ConjectureC1) {x : ℝ}
    (hx : 7 ≤ x) :
    ((Finset.Icc 1 ⌊x⌋₊).filter (fun q : ℕ ↦ q.Prime ∧ k2Inc q = 1)).card =
      twinPrimePairCount x - 1 := by
  let A := (Finset.Icc 1 ⌊x⌋₊).filter (fun q : ℕ ↦ q.Prime ∧ k2Inc q = 1)
  let B := (Finset.Icc 1 ⌊x⌋₊).filter (fun q : ℕ ↦ q.Prime ∧ (q - 2).Prime)
  have hAB : A = B.erase 7 := by
    ext q
    simp only [A, B, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hmem, hq, hcq⟩
      have hq5 : 5 ≤ q := by
        by_contra hlt
        interval_cases q
        · exact absurd hq (by decide)
        · exact absurd hq (by decide)
        · have h2 : k2Inc 2 = 2 := by decide
          omega
        · have h3 : k2Inc 3 = 3 := by decide
          omega
        · exact absurd hq (by decide)
      have hdet := (k2Inc_prime_eq_one_iff hC1 hq5 hq).mp hcq
      exact ⟨hdet.2, hmem, hq, hdet.1⟩
    · rintro ⟨hne7, hmem, hq, hq2⟩
      have hq5 : 5 ≤ q := by
        by_contra hlt
        interval_cases q <;> first | exact absurd hq (by decide) | exact absurd hq2 (by decide)
      exact ⟨hmem, hq, (k2Inc_prime_eq_one_iff hC1 hq5 hq).mpr ⟨hq2, hne7⟩⟩
  have h7mem : 7 ∈ B := by
    simp only [B, Finset.mem_filter, Finset.mem_Icc]
    have h7_le : 7 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    exact ⟨⟨by norm_num, h7_le⟩, by decide, by decide⟩
  rw [twinPrimePairCount_def]
  change A.card = B.card - 1
  rw [hAB, Finset.card_erase_of_mem h7mem]

/-- Additive form of the counting identity: assuming `ConjectureC1`, for all $x \ge 7$,
$\#\{q \le x : q\text{ prime},\ c_q = 1\} + 1 = \pi_2(x)$. -/
theorem card_prime_k2Inc_eq_one_add_one_eq_twinPrimePairCount (hC1 : ConjectureC1) {x : ℝ}
    (hx : 7 ≤ x) :
    ((Finset.Icc 1 ⌊x⌋₊).filter (fun q : ℕ ↦ q.Prime ∧ k2Inc q = 1)).card + 1 =
      twinPrimePairCount x := by
  have h7_le : 7 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hpos : 0 < twinPrimePairCount x := by
    rw [twinPrimePairCount_def, Finset.card_pos]
    refine ⟨7, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by norm_num, h7_le⟩, by decide, by decide⟩
  rw [card_prime_k2Inc_eq_one_eq_twinPrimePairCount_sub_one hC1 hx]
  omega

section HardyLittlewoodAsymptotics

open Asymptotics
open scoped Topology

private theorem isEquivalent_sub_two_id :
    (fun x : ℝ ↦ x - 2) ~[Filter.atTop] (fun x : ℝ ↦ x) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv : Filter.Tendsto (fun x : ℝ ↦ 1 - 2 / x) Filter.atTop (𝓝 1) := by
      have h0 : Filter.Tendsto (fun x : ℝ ↦ (2 : ℝ) / x) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      simpa using tendsto_const_nhds.sub h0
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 : x ≠ 0 := hx.ne'
    change 1 - 2 / x = (x - 2) / x
    field_simp [hx0]
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    exact hx.ne'

private theorem isEquivalent_log_sub_two :
    (fun x : ℝ ↦ Real.log (x - 2)) ~[Filter.atTop] (fun x : ℝ ↦ Real.log x) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h1m : Filter.Tendsto (fun x : ℝ ↦ 1 - 2 / x) Filter.atTop (𝓝 1) := by
      have h0 : Filter.Tendsto (fun x : ℝ ↦ (2 : ℝ) / x) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      simpa using tendsto_const_nhds.sub h0
    have hlog1m : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 - 2 / x)) Filter.atTop (𝓝 0) := by
      have hcont : Filter.Tendsto Real.log (𝓝 (1 : ℝ)) (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto
      simpa [Function.comp_def, Real.log_one] using hcont.comp h1m
    have hratio : Filter.Tendsto (fun x : ℝ ↦ Real.log (1 - 2 / x) / Real.log x)
        Filter.atTop (𝓝 0) :=
      hlog1m.div_atTop Real.tendsto_log_atTop
    have hsum : Filter.Tendsto (fun x : ℝ ↦ 1 + Real.log (1 - 2 / x) / Real.log x)
        Filter.atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hratio
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have h1m_ne : 1 - 2 / x ≠ 0 := by
      have h2x : 2 / x < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      linarith
    have hlogx_ne : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hprod : x - 2 = x * (1 - 2 / x) := by
      field_simp [hx0]
    change 1 + Real.log (1 - 2 / x) / Real.log x = Real.log (x - 2) / Real.log x
    rw [hprod, Real.log_mul hx0 h1m_ne]
    field_simp [hlogx_ne]
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    exact (Real.log_pos (by linarith)).ne'

private theorem tendsto_norm_hardyLittlewood_atTop :
    Filter.Tendsto
      (fun x : ℝ ↦ ‖2 * Nat.hardyLittlewoodTwinPrimeConstant * (x / (Real.log x) ^ 2)‖)
      Filter.atTop Filter.atTop := by
  have hC : 0 < 2 * Nat.hardyLittlewoodTwinPrimeConstant := by
    have hpos := Nat.hardyLittlewoodTwinPrimeConstant_pos
    linarith
  have hzero : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) Filter.atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  rw [Filter.tendsto_atTop]
  intro M
  set B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hε_pos : 0 < (2 * Nat.hardyLittlewoodTwinPrimeConstant) / B := div_pos hC hB_pos
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (Real.log x) ^ 2 / x < (2 * Nat.hardyLittlewoodTwinPrimeConstant) / B :=
    hzero.eventually (gt_mem_nhds hε_pos)
  filter_upwards [hev, Filter.eventually_ge_atTop (2 : ℝ)] with x hxlt hx2
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_pos : 0 < (Real.log x) ^ 2 := sq_pos_of_pos hlog_pos
  have hval_pos : 0 < 2 * Nat.hardyLittlewoodTwinPrimeConstant * (x / (Real.log x) ^ 2) :=
    mul_pos hC (div_pos hx_pos hlog2_pos)
  rw [Real.norm_of_nonneg hval_pos.le]
  have hmul : (Real.log x) ^ 2 * B < (2 * Nat.hardyLittlewoodTwinPrimeConstant) * x := by
    have h1 := (div_lt_div_iff₀ hx_pos hB_pos).mp hxlt
    linarith
  have hB_lt : B < 2 * Nat.hardyLittlewoodTwinPrimeConstant * (x / (Real.log x) ^ 2) := by
    rw [mul_div_assoc', lt_div_iff₀ hlog2_pos]
    linarith
  exact le_trans (le_max_left M 1) hB_lt.le

/-- Hardy–Littlewood asymptotic frequency of forced-$1$ prime increments: assuming `ConjectureC1`
and `Nat.HardyLittlewoodTwinPrimeConjecture`, the count of primes $q \le x$ with $c_q = 1$ is
asymptotic to $2 C_2 x / (\log x)^2$ as $x \to \infty$. -/
theorem card_prime_k2Inc_eq_one_isEquivalent_hardyLittlewood (hC1 : ConjectureC1)
    (hHL : Nat.HardyLittlewoodTwinPrimeConjecture) :
    (fun x : ℝ ↦ (((Finset.Icc 1 ⌊x⌋₊).filter (fun q : ℕ ↦ q.Prime ∧ k2Inc q = 1)).card : ℝ))
      ~[Filter.atTop]
    (fun x : ℝ ↦ 2 * Nat.hardyLittlewoodTwinPrimeConstant * (x / (Real.log x) ^ 2)) := by
  have htend_sub : Filter.Tendsto (fun x : ℝ ↦ x - 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b + 2, fun x hx ↦ by linarith⟩
  have hHL_shift :
      (fun x : ℝ ↦ (Nat.twinPrimeCount (x - 2) : ℝ)) ~[Filter.atTop]
        (fun x : ℝ ↦
          2 * Nat.hardyLittlewoodTwinPrimeConstant * ((x - 2) / (Real.log (x - 2)) ^ 2)) :=
    (Nat.hardyLittlewoodTwinPrimeConjecture_iff.mp hHL).comp_tendsto htend_sub
  have hmain_equiv :
      (fun x : ℝ ↦
        2 * Nat.hardyLittlewoodTwinPrimeConstant * ((x - 2) / (Real.log (x - 2)) ^ 2))
        ~[Filter.atTop]
      (fun x : ℝ ↦ 2 * Nat.hardyLittlewoodTwinPrimeConstant * (x / (Real.log x) ^ 2)) :=
    Asymptotics.IsEquivalent.refl.mul
      (isEquivalent_sub_two_id.div (isEquivalent_log_sub_two.pow 2))
  have hcount_equiv :
      (fun x : ℝ ↦ (Nat.twinPrimeCount (x - 2) : ℝ)) ~[Filter.atTop]
        (fun x : ℝ ↦ 2 * Nat.hardyLittlewoodTwinPrimeConstant * (x / (Real.log x) ^ 2)) :=
    hHL_shift.trans hmain_equiv
  have hneg1_o :
      (fun _ : ℝ ↦ (-1 : ℝ)) =o[Filter.atTop]
        (fun x : ℝ ↦ 2 * Nat.hardyLittlewoodTwinPrimeConstant * (x / (Real.log x) ^ 2)) :=
    Asymptotics.isLittleO_const_left.mpr (Or.inr tendsto_norm_hardyLittlewood_atTop)
  have hsub1 :
      (fun x : ℝ ↦ (Nat.twinPrimeCount (x - 2) : ℝ) + (-1 : ℝ)) ~[Filter.atTop]
        (fun x : ℝ ↦ 2 * Nat.hardyLittlewoodTwinPrimeConstant * (x / (Real.log x) ^ 2)) :=
    hcount_equiv.add_isLittleO hneg1_o
  refine hsub1.congr_left ?_
  filter_upwards [Filter.eventually_ge_atTop (7 : ℝ)] with x hx
  have hcard := card_prime_k2Inc_eq_one_add_one_eq_twinPrimePairCount hC1 hx
  rw [twinPrimePairCount_eq_twinPrimeCount_sub_two] at hcard
  have hcard_real :
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun q : ℕ ↦ q.Prime ∧ k2Inc q = 1)).card : ℝ) + 1 =
        (Nat.twinPrimeCount (x - 2) : ℝ) := by
    exact_mod_cast hcard
  linarith

end HardyLittlewoodAsymptotics

end Papers.arxiv_2510_18891
