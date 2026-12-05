module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marc Chamberland and Karl Dilcher, "Sums of the floor
function related to class numbers of imaginary quadratic fields",
arXiv:2510.04387 (2025-10-05), https://arxiv.org/abs/2510.04387v1. Original
paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2510_04387/README.md. -/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2510_04387.FloorSums

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence

/-!
# Quadratic Residues, Bouniakowski's Identity, and Products of Primes 1 mod 4

Lean 4 formalization of Section 3 (together with Proposition 1.1 from Section 1) of
Marc Chamberland and Karl Dilcher, *Sums of the floor function related to class numbers of
imaginary quadratic fields* (`floor11.tex`, `arXiv:2510.04387`).

## Main declarations

- `Papers.arxiv_2510_04387.four_mul_sum_sq_mod_prime`,
  `Papers.arxiv_2510_04387.sum_sq_mod_prime`: evaluation of
  `∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (k² % p)` for odd primes `p ≥ 3` in terms of the first
  moment `∑ j ∈ Finset.Ico 1 p, j * (j / p)` of the Legendre symbol.
- `Papers.arxiv_2510_04387.sum_mul_legendreSym_eq_zero_of_mod_four_eq_one`,
  `Papers.arxiv_2510_04387.sum_mul_legendreSym_eq_zero_of_mod_four_eq_one_rat`: vanishing of
  `∑ j ∈ Finset.Ico 1 p, j * (j / p)` for primes `p ≡ 1 (mod 4)`.
- `Papers.arxiv_2510_04387.bouniakowskiDefect_prime_eq_zero`,
  `Papers.arxiv_2510_04387.floorSqrtSum_prime_eq_rat`,
  `Papers.arxiv_2510_04387.floorSqrtSum_prime_eq`: Bouniakowski's identity `f(p) = 0`,
  equivalently `F(p) = (p² - 1) / 12`, for primes `p ≡ 1 (mod 4)`.
- `Papers.arxiv_2510_04387.sum_sq_mod_two_mul`,
  `Papers.arxiv_2510_04387.sum_sq_mod_two_mul_rat`: identity relating
  `∑ k ∈ Finset.Ico 1 n, (k² % (2n))` to `∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (k² % n)` for odd `n`.
- `Papers.arxiv_2510_04387.sum_sq_mod_squarefreePart_ne_at_25`,
  `Papers.arxiv_2510_04387.sum_sq_mod_squarefreePart_ne_at_125`,
  `Papers.arxiv_2510_04387.not_sum_sq_mod_squarefreePart_eq`: counterexamples and disproof
  showing that the literal divisor `P` (interpreted as the squarefree part `P_n`) in the displayed
  remainder sum for nonempty products `1 < n` of primes `≡ 1 (mod 4)` does not match
  `n * (n - Q_n) / 4` when `Q_n > 1`.
- `Papers.arxiv_2510_04387.four_mul_sum_sq_mod_of_prime_mod_four_eq_one`,
  `Papers.arxiv_2510_04387.sum_sq_mod_of_prime_mod_four_eq_one`: repaired evaluation
  `∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (k² % n) = n * (n - Q) / 4` for positive integers `n = P * Q²`
  (`P` squarefree) whose prime factors are all `≡ 1 (mod 4)`.
- `Papers.arxiv_2510_04387.bouniakowskiDefect_of_prime_mod_four_eq_one`,
  `Papers.arxiv_2510_04387.bouniakowskiDefect_two_mul_of_prime_mod_four_eq_one`,
  `Papers.arxiv_2510_04387.bouniakowskiDefect_of_squarefree_prime_mod_four_eq_one`,
  `Papers.arxiv_2510_04387.bouniakowskiDefect_two_mul_of_squarefree_prime_mod_four_eq_one`,
  `Papers.arxiv_2510_04387.bouniakowskiDefect_sixtyFive_eq_zero`: closed forms
  `f(n) = (Q - 1) / 4` and `f(2n) = (Q - 1 - n) / 4` (reducing to `f(n) = 0` and `f(2n) = -n / 4`
  when `n` is squarefree), together with the composite witness `f(65) = 0`.

## Source correspondence

`floor11.tex`:

- Section 1:
  - `(1.3)`, `(1.5)` & Proposition 1.1:
    `Papers.arxiv_2510_04387.bouniakowskiDefect_prime_eq_zero`,
    `Papers.arxiv_2510_04387.floorSqrtSum_prime_eq_rat`,
    `Papers.arxiv_2510_04387.floorSqrtSum_prime_eq`.
- Section 3:
  - Lemma 3.1 (`\label{lem:2.3}`, `(2.24)` / compiled `(3.2)`):
    `Papers.arxiv_2510_04387.four_mul_sum_sq_mod_prime`,
    `Papers.arxiv_2510_04387.sum_sq_mod_prime`.
  - `(2.25)` (compiled `(3.3)`):
    `Papers.arxiv_2510_04387.sum_mul_legendreSym_eq_zero_of_mod_four_eq_one`,
    `Papers.arxiv_2510_04387.sum_mul_legendreSym_eq_zero_of_mod_four_eq_one_rat`.
  - Lemma 3.2 (`\label{lem:4.1}`, `(4.1)` / compiled `(3.5)`):
    `Papers.arxiv_2510_04387.sum_sq_mod_two_mul`,
    `Papers.arxiv_2510_04387.sum_sq_mod_two_mul_rat`.
  - Lemma 3.3 (`\label{lem:5.2}`, `(5.2)` / compiled `(3.6)`):
    `Papers.arxiv_2510_04387.sum_sq_mod_squarefreePart_ne_at_25`,
    `Papers.arxiv_2510_04387.sum_sq_mod_squarefreePart_ne_at_125`,
    `Papers.arxiv_2510_04387.not_sum_sq_mod_squarefreePart_eq` (statement discrepancy
    disproofs), and
    `Papers.arxiv_2510_04387.four_mul_sum_sq_mod_of_prime_mod_four_eq_one`,
    `Papers.arxiv_2510_04387.sum_sq_mod_of_prime_mod_four_eq_one` (repaired statements).
  - Proposition 3.4 (`\label{prop:5.1}`, `(5.1)` & `(5.1a)` / compiled `(3.7)` & `(3.8)`):
    `Papers.arxiv_2510_04387.bouniakowskiDefect_of_prime_mod_four_eq_one`,
    `Papers.arxiv_2510_04387.bouniakowskiDefect_two_mul_of_prime_mod_four_eq_one`,
    `Papers.arxiv_2510_04387.bouniakowskiDefect_of_squarefree_prime_mod_four_eq_one`,
    `Papers.arxiv_2510_04387.bouniakowskiDefect_two_mul_of_squarefree_prime_mod_four_eq_one`,
    `Papers.arxiv_2510_04387.bouniakowskiDefect_sixtyFive_eq_zero`.

## Formalization notes

- **Lemma 3.3 (`\label{lem:5.2}`, displayed equation `\label{5.2}` / compiled `(3.6)`)**:
  In this statement discrepancy, the text writes `n = P_n * Q_n²` with `P_n` squarefree and
  displays `∑_{k=1}^{(n-1)/2} Rem(k² ÷ P) = n(n - Q_n) / 4` with an unsubscripted `P`.
  Interpreting `P` as the squarefree part `P_n` fails for nonempty products `1 < n` whenever
  `Q_n > 1`: for instance, at `n = 25 = 1 * 5²` (`P_n = 1`, `Q_n = 5`) the sum is `0 ≠ 125`, and
  at `n = 125 = 5 * 5²` (`P_n = 5`, `Q_n = 5`) the sum is `125 ≠ 3750`
  (`Papers.arxiv_2510_04387.sum_sq_mod_squarefreePart_ne_at_25`,
  `Papers.arxiv_2510_04387.sum_sq_mod_squarefreePart_ne_at_125`,
  `Papers.arxiv_2510_04387.not_sum_sq_mod_squarefreePart_eq`). Replacing the divisor `P` by `n`
  yields `∑_{k=1}^{(n-1)/2} Rem(k² ÷ n) = n(n - Q_n) / 4`
  (`Papers.arxiv_2510_04387.sum_sq_mod_of_prime_mod_four_eq_one`), which holds for all
  positive products `n` of primes `≡ 1 (mod 4)` and matches how `\eqref{5.2}` is applied
  immediately afterward in the proof of Proposition 3.4.
-/

@[expose] public section

namespace Papers.arxiv_2510_04387

open scoped Finset

/-! ### Folding and modular remainder helpers for odd moduli -/

private lemma sum_Ico_odd_pair {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : Odd n) (f : ℕ → M) :
    ∑ k ∈ Finset.Ico 1 n, f k = ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (f k + f (n - k)) := by
  have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hn
  set m := (n - 1) / 2
  have hn_eq : n = 2 * m + 1 := by omega
  have hpart : Finset.Ico 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [hpart, Finset.sum_union hdisj]
  have hrev : ∑ k ∈ Finset.Icc (m + 1) (2 * m), f k =
      ∑ k ∈ Finset.Icc 1 m, f (n - k) := by
    symm
    refine Finset.sum_nbij (fun k ↦ n - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at hab
      omega
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_Icc] at hb
      exact ⟨n - b, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by
        dsimp only
        omega⟩
  rw [hrev, ← Finset.sum_add_distrib]

private lemma sub_sq_eq_sq_add_mul {n k : ℕ} (h2k : 2 * k ≤ n) :
    (n - k) ^ 2 = k ^ 2 + n * (n - 2 * k) := by
  set d := n - 2 * k
  have hn_eq : n = 2 * k + d := by omega
  have hsub_eq : n - k = k + d := by omega
  rw [hsub_eq, hn_eq]
  ring

private lemma sum_Ico_sq_mod_eq_two_mul_sum_Icc {n : ℕ} (hn : Odd n) :
    ∑ k ∈ Finset.Ico 1 n, (k ^ 2 % n) =
      2 * ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (k ^ 2 % n) := by
  rw [sum_Ico_odd_pair hn (fun k ↦ k ^ 2 % n), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hn
  have h2k : 2 * k ≤ n := by omega
  rw [sub_sq_eq_sq_add_mul h2k, Nat.add_mul_mod_self_left, two_mul]

/-! ### Prime quadratic-residue sums and Bouniakowski's identity -/

private lemma card_filter_sq_mod_eq_legendreSym_add_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {j : ℕ} (hj : j < p) :
    (#{k ∈ Finset.range p | k ^ 2 % p = j} : ℤ) = legendreSym p j + 1 := by
  have hcard : #{k ∈ Finset.range p | k ^ 2 % p = j} =
      {x : ZMod p | x ^ 2 = ((j : ℤ) : ZMod p)}.toFinset.card := by
    refine Finset.card_nbij (fun k : ℕ ↦ (k : ZMod p)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_coe, Set.mem_toFinset, Set.mem_ofPred_eq]
      dsimp only
      rw [Int.cast_natCast, ← Nat.cast_pow, ← ZMod.natCast_mod (k ^ 2) p, hk.2]
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
      have hval := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at hval
    · intro x hx
      rw [Finset.mem_coe, Set.mem_toFinset, Set.mem_ofPred_eq, Int.cast_natCast] at hx
      refine ⟨x.val, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩), ZMod.natCast_zmod_val x⟩
      rw [← ZMod.val_natCast (n := p) (x.val ^ 2), Nat.cast_pow, ZMod.natCast_zmod_val, hx,
        ZMod.val_natCast_of_lt hj]
  rw [hcard, legendreSym.card_sqrts p hp2 j]

private lemma two_mul_sum_Ico_id_int (n : ℕ) :
    2 * ∑ j ∈ Finset.Ico 1 n, (j : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.one_le_iff_ne_zero.mpr hn0), mul_add, ih]
      push_cast
      ring

/-- Integer-cleared form of the prime quadratic-residue remainder sum: for every prime `p ≥ 3`,
`4 * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (k² % p)` equals
`p * (p - 1) + 2 * ∑ j ∈ Finset.Ico 1 p, j * (j / p)`. -/
theorem four_mul_sum_sq_mod_prime {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    4 * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), ((k ^ 2 % p : ℕ) : ℤ) =
      (p : ℤ) * ((p : ℤ) - 1) + 2 * ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * legendreSym p j := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hfold : ∑ k ∈ Finset.Ico 1 p, ((k ^ 2 % p : ℕ) : ℤ) =
      2 * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), ((k ^ 2 % p : ℕ) : ℤ) := by
    exact_mod_cast sum_Ico_sq_mod_eq_two_mul_sum_Icc hp_odd
  have hrange_lhs : ∑ k ∈ Finset.Ico 1 p, ((k ^ 2 % p : ℕ) : ℤ) =
      ∑ k ∈ Finset.range p, ((k ^ 2 % p : ℕ) : ℤ) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p)]
    simp
  have hfiber : ∑ k ∈ Finset.range p, ((k ^ 2 % p : ℕ) : ℤ) =
      ∑ j ∈ Finset.range p, (legendreSym p j + 1) * (j : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun k ↦ k ^ 2 % p) (t := Finset.range p)
      (fun k _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hconst : ∑ k ∈ Finset.range p with k ^ 2 % p = j, ((k ^ 2 % p : ℕ) : ℤ) =
        ∑ k ∈ Finset.range p with k ^ 2 % p = j, (j : ℤ) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul,
      card_filter_sq_mod_eq_legendreSym_add_one hp2 (Finset.mem_range.mp hj)]
  have hrange_rhs : ∑ j ∈ Finset.range p, (legendreSym p j + 1) * (j : ℤ) =
      (∑ j ∈ Finset.Ico 1 p, (j : ℤ)) + ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * legendreSym p j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p)]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2id := two_mul_sum_Ico_id_int p
  linarith

/-- For every prime `p ≥ 3`, the sum of quadratic remainders `k² % p` over `1 ≤ k ≤ (p - 1) / 2`
equals `p * (p - 1) / 4 + (1 / 2) * ∑ j ∈ Finset.Ico 1 p, j * (j / p)`. -/
theorem sum_sq_mod_prime {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), ((k ^ 2 % p : ℕ) : ℚ)) =
      (p : ℚ) * ((p : ℚ) - 1) / 4 +
        (1 / 2 : ℚ) * ∑ j ∈ Finset.Ico 1 p, (j : ℚ) * (legendreSym p j : ℚ) := by
  have h := congrArg (Int.cast (R := ℚ)) (four_mul_sum_sq_mod_prime hp)
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_one,
    Int.cast_sum, Int.cast_natCast] at h
  linarith

private lemma sum_Ico_legendreSym_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ j ∈ Finset.Ico 1 p, legendreSym p j = 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpart : ∑ j ∈ Finset.range p, (#{k ∈ Finset.range p | k ^ 2 % p = j} : ℤ) = (p : ℤ) := by
    have hnat : ∑ j ∈ Finset.range p, #{k ∈ Finset.range p | k ^ 2 % p = j} = #(Finset.range p) :=
      Finset.card_eq_sum_card_fiberwise
        (fun k _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)) |>.symm
    rw [Finset.card_range] at hnat
    exact_mod_cast hnat
  have hrhs : ∑ j ∈ Finset.range p, (#{k ∈ Finset.range p | k ^ 2 % p = j} : ℤ) =
      (∑ j ∈ Finset.range p, legendreSym p j) + (p : ℤ) := by
    calc
      ∑ j ∈ Finset.range p, (#{k ∈ Finset.range p | k ^ 2 % p = j} : ℤ)
        = ∑ j ∈ Finset.range p, (legendreSym p j + 1) :=
          Finset.sum_congr rfl fun j hj ↦
            card_filter_sq_mod_eq_legendreSym_add_one hp2 (Finset.mem_range.mp hj)
      _ = (∑ j ∈ Finset.range p, legendreSym p j) + (p : ℤ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hrange : ∑ j ∈ Finset.range p, legendreSym p j = 0 := by linarith
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp_pos] at hrange
  simpa using hrange

/-- For every prime `p ≡ 1 (mod 4)`, the weighted Legendre-symbol sum
`∑ j ∈ Finset.Ico 1 p, j * (j / p)` vanishes in `ℤ`. -/
theorem sum_mul_legendreSym_eq_zero_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * legendreSym p j = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hbij : ∑ j ∈ Finset.Ico 1 p, ((p - j : ℕ) : ℤ) * legendreSym p (p - j : ℕ) =
      ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * legendreSym p j := by
    refine Finset.sum_nbij (fun j ↦ p - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj
      simp only [Finset.mem_Ico] at hj ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_Ico] at hb
      exact ⟨p - b, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by
        dsimp only
        omega⟩
  have hrev : ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * legendreSym p j =
      ∑ j ∈ Finset.Ico 1 p, ((p : ℤ) - (j : ℤ)) * legendreSym p j := by
    rw [← hbij]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [Nat.cast_sub hj.2.le]
    congr 1
    have hmod : ((p : ℤ) - (j : ℤ)) % (p : ℤ) = (-(j : ℤ)) % (p : ℤ) := by
      rw [show (p : ℤ) - (j : ℤ) = -(j : ℤ) + (p : ℤ) * 1 by ring, Int.add_mul_emod_self_left]
    rw [legendreSym.mod p ((p : ℤ) - j), hmod, ← legendreSym.mod p (-(j : ℤ)),
      legendreSym.at_neg hp2 j, ZMod.χ₄_nat_one_mod_four hp, one_mul]
  have hexpand : ∑ j ∈ Finset.Ico 1 p, ((p : ℤ) - (j : ℤ)) * legendreSym p j =
      (p : ℤ) * (∑ j ∈ Finset.Ico 1 p, legendreSym p j) -
        ∑ j ∈ Finset.Ico 1 p, (j : ℤ) * legendreSym p j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [sum_Ico_legendreSym_eq_zero hp2, mul_zero, zero_sub] at hexpand
  linarith

/-- Rational version of `sum_mul_legendreSym_eq_zero_of_mod_four_eq_one`: for every prime
`p ≡ 1 (mod 4)`, `∑ j ∈ Finset.Ico 1 p, (j : ℚ) * (legendreSym p j : ℚ) = 0`. -/
theorem sum_mul_legendreSym_eq_zero_of_mod_four_eq_one_rat {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 1) :
    ∑ j ∈ Finset.Ico 1 p, (j : ℚ) * (legendreSym p j : ℚ) = 0 := by
  exact_mod_cast sum_mul_legendreSym_eq_zero_of_mod_four_eq_one hp

/-- Bouniakowski's identity in defect form: for every prime `p ≡ 1 (mod 4)`,
`bouniakowskiDefect p = 0`. -/
theorem bouniakowskiDefect_prime_eq_zero {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    bouniakowskiDefect p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have h4 : ¬ 4 ∣ p := by omega
  have hp_eq : p = p * 1 ^ 2 := by ring
  rw [bouniakowskiDefect_eq_of_not_four_dvd (by omega) h4 hp.squarefree hp_eq]
  have h2div : 2 * (p / 4) = (p - 1) / 2 := by omega
  have hdiv_q : ((p / 4 : ℕ) : ℚ) = ((p : ℚ) - 1) / 4 := by
    have h4div : 4 * (p / 4) + 1 = p := by omega
    have hq : (4 : ℚ) * ((p / 4 : ℕ) : ℚ) + 1 = (p : ℚ) := by exact_mod_cast h4div
    linarith
  rw [h2div, sum_sq_mod_prime (by omega : 3 ≤ p),
    sum_mul_legendreSym_eq_zero_of_mod_four_eq_one_rat hp4, hdiv_q]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

/-- Bouniakowski's identity in `ℚ`: for every prime `p ≡ 1 (mod 4)`,
`(floorSqrtSum p : ℚ) = (p² - 1) / 12`. -/
theorem floorSqrtSum_prime_eq_rat {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    (floorSqrtSum p : ℚ) = ((p : ℚ) ^ 2 - 1) / 12 := by
  have h := bouniakowskiDefect_prime_eq_zero hp hp4
  rw [bouniakowskiDefect_def] at h
  linarith

/-- Bouniakowski's identity in `ℕ`: for every prime `p ≡ 1 (mod 4)`,
`floorSqrtSum p = (p² - 1) / 12`. -/
theorem floorSqrtSum_prime_eq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    floorSqrtSum p = (p ^ 2 - 1) / 12 := by
  have hq := floorSqrtSum_prime_eq_rat hp hp4
  have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have h12_q : ((12 * floorSqrtSum p : ℕ) : ℚ) = ((p ^ 2 - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hp1]
    push_cast
    linarith
  have h12 : 12 * floorSqrtSum p = p ^ 2 - 1 := Nat.cast_inj.mp h12_q
  omega

/-! ### Quadratic remainders modulo `2n` for odd `n` -/

private lemma mul_add_mod_two_mul {n t r : ℕ} (hr : r < n) :
    (n * t + r) % (2 * n) = n * (t % 2) + r := by
  have ht : t = 2 * (t / 2) + t % 2 := (Nat.div_add_mod t 2).symm
  have heq : n * t + r = (n * (t % 2) + r) + (2 * n) * (t / 2) := by
    conv_lhs => rw [ht]
    ring
  have hlt : n * (t % 2) + r < 2 * n := by
    have hmod : t % 2 ≤ 1 := by omega
    nlinarith
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma sq_mod_two_mul_add_sub_sq_mod_two_mul {n k : ℕ} (hn : Odd n) (h2k : 2 * k ≤ n) :
    k ^ 2 % (2 * n) + (n - k) ^ 2 % (2 * n) = n + 2 * (k ^ 2 % n) := by
  have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hn
  have hn_pos : 0 < n := by omega
  set q := k ^ 2 / n
  set r := k ^ 2 % n
  set d := n - 2 * k
  have hr : r < n := Nat.mod_lt _ hn_pos
  have hk2 : k ^ 2 = n * q + r := (Nat.div_add_mod (k ^ 2) n).symm
  have hsub2 : (n - k) ^ 2 = n * (q + d) + r := by
    rw [sub_sq_eq_sq_add_mul h2k, hk2]
    ring
  rw [hk2, hsub2, mul_add_mod_two_mul hr, mul_add_mod_two_mul hr]
  have hpar : q % 2 + (q + d) % 2 = 1 := by omega
  calc
    (n * (q % 2) + r) + (n * ((q + d) % 2) + r)
      = n * (q % 2 + (q + d) % 2) + 2 * r := by ring
    _ = n + 2 * r := by rw [hpar, mul_one]

/-- For every odd natural number `n`, `∑ k ∈ Finset.Ico 1 n, (k² % (2 * n))` equals
`n * (n - 1) / 2 + 2 * ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (k² % n)`. -/
theorem sum_sq_mod_two_mul {n : ℕ} (hn : Odd n) :
    ∑ k ∈ Finset.Ico 1 n, (k ^ 2 % (2 * n)) =
      n * (n - 1) / 2 + 2 * ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (k ^ 2 % n) := by
  have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hn
  rw [sum_Ico_odd_pair hn (fun k ↦ k ^ 2 % (2 * n))]
  have hcongr : ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (k ^ 2 % (2 * n) + (n - k) ^ 2 % (2 * n)) =
      ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (n + 2 * (k ^ 2 % n)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact sq_mod_two_mul_add_sub_sq_mod_two_mul hn (by omega)
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
    ← Finset.mul_sum]
  have hconst : ((n - 1) / 2 + 1 - 1) * n = n * (n - 1) / 2 := by
    set m := (n - 1) / 2
    have hn_eq : n = 2 * m + 1 := by omega
    have h1 : m + 1 - 1 = m := by omega
    have h2 : (2 * m + 1) * (2 * m + 1 - 1) = 2 * (m * (2 * m + 1)) := by
      have : 2 * m + 1 - 1 = 2 * m := by omega
      rw [this]
      ring
    rw [h1, hn_eq, h2, Nat.mul_div_right _ (by decide)]
  rw [hconst]

/-- Rational version of `sum_sq_mod_two_mul`: for every odd natural number `n`,
`∑ k ∈ Finset.Ico 1 n, (k² % (2 * n) : ℚ)` equals
`n * (n - 1) / 2 + 2 * ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (k² % n : ℚ)`. -/
theorem sum_sq_mod_two_mul_rat {n : ℕ} (hn : Odd n) :
    ∑ k ∈ Finset.Ico 1 n, ((k ^ 2 % (2 * n) : ℕ) : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) / 2 +
        2 * ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), ((k ^ 2 % n : ℕ) : ℚ) := by
  have h := congrArg (Nat.cast (R := ℚ)) (sum_sq_mod_two_mul hn)
  push_cast at h
  rw [h]
  congr 1
  have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hn
  set m := (n - 1) / 2
  have hn_eq : n = 2 * m + 1 := by omega
  have hdiv : n * (n - 1) / 2 = (2 * m + 1) * m := by
    have hsub : n - 1 = 2 * m := by omega
    rw [hsub, hn_eq, show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
      Nat.mul_div_right _ (by decide)]
  rw [hdiv, hn_eq]
  push_cast
  ring

/-! ### Products of primes `≡ 1 (mod 4)`: statement discrepancy disproofs and repaired sum -/

/-- Counterexample at `n = 25 = 1 * 5²` (`P = 1`, `Q = 5`): dividing by the squarefree part
`P = 1` gives `0`, whereas `25 * (25 - 5) / 4 = 125`. -/
theorem sum_sq_mod_squarefreePart_ne_at_25 :
    (∑ k ∈ Finset.Icc 1 ((25 - 1) / 2), ((k ^ 2 % 1 : ℕ) : ℚ)) ≠
      (25 : ℚ) * ((25 : ℚ) - 5) / 4 := by
  simp only [Nat.mod_one, Nat.cast_zero, Finset.sum_const_zero]
  norm_num

/-- Counterexample at `n = 125 = 5 * 5²` (`P = 5`, `Q = 5`, with prime squarefree part `P > 1`):
dividing by `P = 5` gives `125`, whereas `125 * (125 - 5) / 4 = 3750`. -/
theorem sum_sq_mod_squarefreePart_ne_at_125 :
    (∑ k ∈ Finset.Icc 1 ((125 - 1) / 2), ((k ^ 2 % 5 : ℕ) : ℚ)) ≠
      (125 : ℚ) * ((125 : ℚ) - 5) / 4 := by
  have hnat : ∑ k ∈ Finset.Icc 1 ((125 - 1) / 2), (k ^ 2 % 5) = 125 := by decide
  have hrat : (∑ k ∈ Finset.Icc 1 ((125 - 1) / 2), ((k ^ 2 % 5 : ℕ) : ℚ)) = 125 := by
    exact_mod_cast hnat
  rw [hrat]
  norm_num

/-- Disproof of the literal squarefree-part divisor reading of the remainder sum for nonempty
products `1 < n` of primes `≡ 1 (mod 4)`: `∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (k² % P)` does not
equal `n * (n - Q) / 4` for all `1 < n = P * Q²` with `P` squarefree and prime factors
`≡ 1 (mod 4)`. -/
theorem not_sum_sq_mod_squarefreePart_eq :
    ¬ ∀ (n P Q : ℕ), 1 < n → (∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) →
      Squarefree P → n = P * Q ^ 2 →
      (∑ k ∈ Finset.Icc 1 ((n - 1) / 2), ((k ^ 2 % P : ℕ) : ℚ)) =
        (n : ℚ) * ((n : ℚ) - Q) / 4 := by
  intro h
  refine sum_sq_mod_squarefreePart_ne_at_125 (h 125 5 5 (by decide) ?_ Nat.prime_five.squarefree
    (by norm_num))
  intro p hp hdvd
  have hp5 : p ∣ 5 := hp.dvd_of_dvd_pow (by simpa using hdvd : p ∣ 5 ^ 3)
  have hpeq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hp5
  subst hpeq
  decide

private lemma mod_four_eq_one_of_forall_prime_dvd {n : ℕ} (hn : 0 < n)
    (hn1 : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) : n % 4 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hne1
    · rfl
    · have hp : n.minFac.Prime := Nat.minFac_prime hne1
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      set m := n / n.minFac
      have hnm : n = n.minFac * m := (Nat.mul_div_cancel' hdvd).symm
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with hm0 | hpos
        · rw [hm0, mul_zero] at hnm
          omega
        · exact hpos
      have hm_dvd : m ∣ n := ⟨n.minFac, by rw [mul_comm, ← hnm]⟩
      have hm_lt : m < n := Nat.div_lt_self hn hp.one_lt
      have hm1 : m % 4 = 1 := ih m hm_lt hm_pos fun q hq hqm ↦ hn1 q hq (hqm.trans hm_dvd)
      have hp1 : n.minFac % 4 = 1 := hn1 n.minFac hp hdvd
      rw [hnm, Nat.mul_mod, hp1, hm1]

private lemma exists_sq_eq_neg_one_zmod {n : ℕ} (hn : 0 < n)
    (hn1 : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) :
    ∃ u : ZMod n, u ^ 2 = -1 := by
  have hn4 : n % 4 = 1 := mod_four_eq_one_of_forall_prime_dvd hn hn1
  have h4 : ¬ 4 ∣ n := by omega
  have hcard := TauCeti.ZMod.natCard_sq_add_one_eq_zero n
  simp only [h4, ↓reduceIte] at hcard
  have hprod_pos : 0 < ∏ p ∈ n.primeFactors, (1 + ZMod.χ₄ p) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    rw [ZMod.χ₄_nat_one_mod_four (hn1 p hpp hpd)]
    decide
  have hcard_pos : 0 < (Nat.card {x : ZMod n // x ^ 2 + 1 = 0} : ℤ) := by linarith
  have hne : Nonempty {x : ZMod n // x ^ 2 + 1 = 0} := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    simp [Nat.card_of_isEmpty] at hcard_pos
  rcases hne with ⟨⟨u, hu⟩⟩
  exact ⟨u, eq_neg_of_add_eq_zero_left hu⟩

private lemma val_add_neg_val_zmod {n : ℕ} [NeZero n] (y : ZMod n) :
    y.val + (-y).val = if y = 0 then 0 else n := by
  split_ifs with hy
  · subst hy
    simp
  · have hn_pos : 0 < n := NeZero.pos n
    have ha_pos : 0 < y.val := by
      refine Nat.pos_of_ne_zero fun h0 ↦ hy ?_
      rw [← ZMod.natCast_zmod_val y, h0, Nat.cast_zero]
    have hb_pos : 0 < (-y).val := by
      refine Nat.pos_of_ne_zero fun h0 ↦ hy ?_
      have hny : -y = 0 := by rw [← ZMod.natCast_zmod_val (-y), h0, Nat.cast_zero]
      exact neg_eq_zero.mp hny
    have ha_lt : y.val < n := ZMod.val_lt y
    have hb_lt : (-y).val < n := ZMod.val_lt (-y)
    have hdvd : n ∣ y.val + (-y).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      simp
    rcases hdvd with ⟨c, hc⟩
    have hc1 : c = 1 := by nlinarith
    rw [hc1, mul_one] at hc
    exact hc

private lemma sq_mul_dvd_sq_iff_dvd {P Q k : ℕ} (hP : Squarefree P) :
    P * Q ^ 2 ∣ k ^ 2 ↔ P * Q ∣ k := by
  constructor
  · intro hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    rcases eq_or_ne Q 0 with rfl | hQ0
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_dvd_iff, sq_eq_zero_iff] at hk
      exact absurd hk hk0
    have hP0 : P ≠ 0 := hP.ne_zero
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hP0 hQ0) hk0]
    intro p
    have hle := (Nat.factorization_le_iff_dvd (mul_ne_zero hP0 (pow_ne_zero 2 hQ0))
      (pow_ne_zero 2 hk0)).mpr hk p
    simp only [Nat.factorization_mul hP0 (pow_ne_zero 2 hQ0), Nat.factorization_pow,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle
    rw [Nat.factorization_mul hP0 hQ0, Finsupp.coe_add, Pi.add_apply]
    have hP1 : P.factorization p ≤ 1 := hP.natFactorization_le_one p
    omega
  · rintro ⟨t, rfl⟩
    exact ⟨P * t ^ 2, by ring⟩

private lemma card_range_not_dvd_sq {n P Q : ℕ} (hn : 0 < n) (hP : Squarefree P)
    (hn_eq : n = P * Q ^ 2) :
    #{k ∈ Finset.range n | ¬ n ∣ k ^ 2} = n - Q := by
  have hP_pos : 0 < P := Nat.pos_of_ne_zero hP.ne_zero
  have hQ_pos : 0 < Q := by
    by_contra hle
    have hQ0 : Q = 0 := by omega
    simp [hQ0] at hn_eq
    omega
  have hPQ_pos : 0 < P * Q := Nat.mul_pos hP_pos hQ_pos
  have hdvd_set : {k ∈ Finset.range n | n ∣ k ^ 2} =
      Finset.image (fun t ↦ t * (P * Q)) (Finset.range Q) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, hdvd⟩
      rw [hn_eq, sq_mul_dvd_sq_iff_dvd hP] at hdvd
      rcases hdvd with ⟨t, rfl⟩
      have ht : t < Q := by
        have hlt : (P * Q) * t < (P * Q) * Q := by
          calc
            (P * Q) * t < n := hk
            _ = (P * Q) * Q := by rw [hn_eq]; ring
        exact Nat.lt_of_mul_lt_mul_left hlt
      exact ⟨t, ht, by ring⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, ?_⟩
      · calc
          t * (P * Q) < Q * (P * Q) := Nat.mul_lt_mul_of_pos_right ht hPQ_pos
          _ = n := by rw [hn_eq]; ring
      · rw [hn_eq, sq_mul_dvd_sq_iff_dvd hP]
        exact ⟨t, by ring⟩
  have hcard_dvd : #{k ∈ Finset.range n | n ∣ k ^ 2} = Q := by
    rw [hdvd_set, Finset.card_image_of_injective _ (fun a b hab ↦
      Nat.eq_of_mul_eq_mul_right hPQ_pos hab), Finset.card_range]
  have hpart := Finset.card_filter_add_card_filter_not (fun k ↦ n ∣ k ^ 2) (s := Finset.range n)
  rw [hcard_dvd, Finset.card_range] at hpart
  omega

/-- Repaired quadratic-remainder sum in `ℕ`: for every positive `n = P * Q²` with `P` squarefree
whose prime factors are all `≡ 1 (mod 4)`,
`4 * ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (k² % n) = n * (n - Q)`. -/
theorem four_mul_sum_sq_mod_of_prime_mod_four_eq_one {n P Q : ℕ}
    (hn : 0 < n) (hn1 : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1)
    (hP : Squarefree P) (hn_eq : n = P * Q ^ 2) :
    4 * ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (k ^ 2 % n) = n * (n - Q) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hn4 : n % 4 = 1 := mod_four_eq_one_of_forall_prime_dvd hn hn1
  have hodd : Odd n := Nat.odd_iff.mpr (by omega)
  rcases exists_sq_eq_neg_one_zmod hn hn1 with ⟨u, hu⟩
  let e : ZMod n ≃ ZMod n :=
    { toFun := fun x ↦ u * x
      invFun := fun x ↦ -u * x
      left_inv := fun x ↦ by
        calc
          -u * (u * x) = -(u ^ 2) * x := by ring
          _ = x := by rw [hu]; ring
      right_inv := fun x ↦ by
        calc
          u * (-u * x) = -(u ^ 2) * x := by ring
          _ = x := by rw [hu]; ring }
  have hperm : ∑ x : ZMod n, ((u * x) ^ 2).val = ∑ x : ZMod n, (x ^ 2).val :=
    Equiv.sum_comp e (fun x : ZMod n ↦ (x ^ 2).val)
  have htwo_zmod : 2 * ∑ x : ZMod n, (x ^ 2).val =
      #{x : ZMod n | x ^ 2 ≠ 0} * n := by
    calc
      2 * ∑ x : ZMod n, (x ^ 2).val
        = (∑ x : ZMod n, (x ^ 2).val) + ∑ x : ZMod n, ((u * x) ^ 2).val := by rw [two_mul, hperm]
      _ = ∑ x : ZMod n, ((x ^ 2).val + ((u * x) ^ 2).val) := Finset.sum_add_distrib.symm
      _ = ∑ x : ZMod n, (if x ^ 2 = 0 then 0 else n) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hux : (u * x) ^ 2 = -(x ^ 2) := by
            calc
              (u * x) ^ 2 = u ^ 2 * x ^ 2 := by ring
              _ = -(x ^ 2) := by rw [hu]; ring
          rw [hux, val_add_neg_val_zmod (x ^ 2)]
      _ = #{x : ZMod n | x ^ 2 ≠ 0} * n := by
          have hite : ∑ x : ZMod n, (if x ^ 2 = 0 then 0 else n) =
              ∑ x : ZMod n, (if x ^ 2 ≠ 0 then 1 else 0) * n := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : x ^ 2 = 0 <;> simp [hx]
          rw [hite, ← Finset.sum_mul, Finset.sum_boole, Nat.cast_id]
  have hzmod_sum : ∑ x : ZMod n, (x ^ 2).val = ∑ k ∈ Finset.range n, (k ^ 2 % n) := by
    refine Finset.sum_nbij ZMod.val ?_ ?_ ?_ ?_
    · exact fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x)
    · intro a _ b _ hab
      rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, hab]
    · intro k hk
      exact ⟨k, Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
    · intro x _
      rw [← ZMod.val_natCast (n := n) (x.val ^ 2), Nat.cast_pow, ZMod.natCast_zmod_val]
  have hzmod_card : #{x : ZMod n | x ^ 2 ≠ 0} = #{k ∈ Finset.range n | ¬ n ∣ k ^ 2} := by
    refine Finset.card_nbij ZMod.val ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_pow, ZMod.natCast_zmod_val]
      exact hx
    · intro a _ b _ hab
      rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, hab]
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨(k : ZMod n), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_⟩), ZMod.val_natCast_of_lt hk.1⟩
      rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff]
      exact hk.2
  have hrange_sum : ∑ k ∈ Finset.range n, (k ^ 2 % n) =
      2 * ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (k ^ 2 % n) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]
    simp [sum_Ico_sq_mod_eq_two_mul_sum_Icc hodd]
  rw [hzmod_sum, hrange_sum, hzmod_card, card_range_not_dvd_sq hn hP hn_eq] at htwo_zmod
  linarith

/-- Repaired quadratic-remainder sum in `ℚ`: for every positive `n = P * Q²` with `P` squarefree
whose prime factors are all `≡ 1 (mod 4)`,
`∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (k² % n : ℚ) = n * (n - Q) / 4`. -/
theorem sum_sq_mod_of_prime_mod_four_eq_one {n P Q : ℕ}
    (hn : 0 < n) (hn1 : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1)
    (hP : Squarefree P) (hn_eq : n = P * Q ^ 2) :
    ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), ((k ^ 2 % n : ℕ) : ℚ) =
      (n : ℚ) * ((n : ℚ) - Q) / 4 := by
  have hP_pos : 0 < P := Nat.pos_of_ne_zero hP.ne_zero
  have hQ_pos : 0 < Q := by
    by_contra hle
    have hQ0 : Q = 0 := by omega
    simp [hQ0] at hn_eq
    omega
  have hQ_le : Q ≤ n := by
    calc
      Q ≤ Q * Q := Nat.le_mul_of_pos_right Q hQ_pos
      _ = Q ^ 2 := by ring
      _ ≤ P * Q ^ 2 := Nat.le_mul_of_pos_left (Q ^ 2) hP_pos
      _ = n := hn_eq.symm
  have hnat := congrArg (Nat.cast (R := ℚ))
    (four_mul_sum_sq_mod_of_prime_mod_four_eq_one hn hn1 hP hn_eq)
  simp only [Nat.cast_mul, Nat.cast_sub hQ_le, Nat.cast_sum, Nat.cast_ofNat] at hnat
  linarith

/-! ### Defect formulas for `n` and `2n` when all prime factors of `n` are `≡ 1 (mod 4)` -/

/-- For every positive `n = P * Q²` with `P` squarefree whose prime factors are all `≡ 1 (mod 4)`,
`bouniakowskiDefect n = (Q - 1) / 4`. -/
theorem bouniakowskiDefect_of_prime_mod_four_eq_one {n P Q : ℕ}
    (hn : 0 < n) (hn1 : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1)
    (hP : Squarefree P) (hn_eq : n = P * Q ^ 2) :
    bouniakowskiDefect n = ((Q : ℚ) - 1) / 4 := by
  have hn4 : n % 4 = 1 := mod_four_eq_one_of_forall_prime_dvd hn hn1
  have h4 : ¬ 4 ∣ n := by omega
  rw [bouniakowskiDefect_eq_of_not_four_dvd hn h4 hP hn_eq]
  have h2div : 2 * (n / 4) = (n - 1) / 2 := by omega
  have hdiv_q : ((n / 4 : ℕ) : ℚ) = ((n : ℚ) - 1) / 4 := by
    have h4div : 4 * (n / 4) + 1 = n := by omega
    have hq : (4 : ℚ) * ((n / 4 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast h4div
    linarith
  rw [h2div, sum_sq_mod_of_prime_mod_four_eq_one hn hn1 hP hn_eq, hdiv_q]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

/-- For every positive `n = P * Q²` with `P` squarefree whose prime factors are all `≡ 1 (mod 4)`,
`bouniakowskiDefect (2 * n) = (Q - 1 - n) / 4`. -/
theorem bouniakowskiDefect_two_mul_of_prime_mod_four_eq_one {n P Q : ℕ}
    (hn : 0 < n) (hn1 : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1)
    (hP : Squarefree P) (hn_eq : n = P * Q ^ 2) :
    bouniakowskiDefect (2 * n) = ((Q : ℚ) - 1 - n) / 4 := by
  have hn4 : n % 4 = 1 := mod_four_eq_one_of_forall_prime_dvd hn hn1
  have hodd : Odd n := Nat.odd_iff.mpr (by omega)
  have h4 : ¬ 4 ∣ 2 * n := by omega
  have h2_not_dvd_P : ¬ 2 ∣ P := by
    rintro ⟨c, rfl⟩
    have h2n : 2 ∣ n := ⟨c * Q ^ 2, by rw [hn_eq]; ring⟩
    omega
  have hcop : Nat.Coprime 2 P := Nat.prime_two.coprime_iff_not_dvd.mpr h2_not_dvd_P
  have h2P : Squarefree (2 * P) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop, Nat.prime_two.squarefree, hP⟩
  have h2n_eq : 2 * n = (2 * P) * Q ^ 2 := by rw [hn_eq]; ring
  rw [bouniakowskiDefect_eq_of_not_four_dvd (by omega) h4 h2P h2n_eq]
  have h2div : 2 * ((2 * n) / 4) = n - 1 := by omega
  have hIcc : Finset.Icc 1 (n - 1) = Finset.Ico 1 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hdiv_q : (((2 * n) / 4 : ℕ) : ℚ) = ((n : ℚ) - 1) / 2 := by
    have h4div : 2 * ((2 * n) / 4) + 1 = n := by omega
    have hq : (2 : ℚ) * (((2 * n) / 4 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast h4div
    linarith
  rw [h2div, hIcc, sum_sq_mod_two_mul_rat hodd,
    sum_sq_mod_of_prime_mod_four_eq_one hn hn1 hP hn_eq, hdiv_q]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast
  field_simp
  ring

/-- Generalization of Bouniakowski's identity to squarefree products of primes `≡ 1 (mod 4)`:
if `n` is squarefree and every prime dividing `n` satisfies `p % 4 = 1`, then
`bouniakowskiDefect n = 0`. -/
theorem bouniakowskiDefect_of_squarefree_prime_mod_four_eq_one {n : ℕ}
    (hn_sqf : Squarefree n) (hn1 : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) :
    bouniakowskiDefect n = 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero hn_sqf.ne_zero
  rw [bouniakowskiDefect_of_prime_mod_four_eq_one hn hn1 hn_sqf (by ring : n = n * 1 ^ 2)]
  norm_num

/-- Companion defect evaluation at `2n` for squarefree products of primes `≡ 1 (mod 4)`:
if `n` is squarefree and every prime dividing `n` satisfies `p % 4 = 1`, then
`bouniakowskiDefect (2 * n) = -n / 4`. -/
theorem bouniakowskiDefect_two_mul_of_squarefree_prime_mod_four_eq_one {n : ℕ}
    (hn_sqf : Squarefree n) (hn1 : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) :
    bouniakowskiDefect (2 * n) = -(n : ℚ) / 4 := by
  have hn : 0 < n := Nat.pos_of_ne_zero hn_sqf.ne_zero
  rw [bouniakowskiDefect_two_mul_of_prime_mod_four_eq_one hn hn1 hn_sqf (by ring : n = n * 1 ^ 2)]
  ring

/-- Concrete non-prime composite witness for Bouniakowski's identity (`65 = 5 * 13`):
`bouniakowskiDefect 65 = 0`. -/
theorem bouniakowskiDefect_sixtyFive_eq_zero : bouniakowskiDefect 65 = 0 := by
  refine bouniakowskiDefect_of_squarefree_prime_mod_four_eq_one ?_ ?_
  · have h13 : Nat.Prime 13 := by decide
    exact (Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_five.squarefree, h13.squarefree⟩)
  · intro p hp hdvd
    have h13 : Nat.Prime 13 := by decide
    rcases hp.dvd_mul.mp (show p ∣ 5 * 13 from hdvd) with h5 | h13d
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h5]
    · rw [(Nat.prime_dvd_prime_iff_eq hp h13).mp h13d]

end Papers.arxiv_2510_04387
