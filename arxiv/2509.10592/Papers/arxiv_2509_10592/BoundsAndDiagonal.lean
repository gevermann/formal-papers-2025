module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "The Modular Energy
   Function: Exact Identities and a Primality Equivalence", arXiv:2509.10592 (v1),
   https://arxiv.org/abs/2509.10592v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10592.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.LcmUpto

/-!
# Modular Energy Function: Bounds, Diagonal Identities, Primality, and Quotient Grouping

This module formalizes elementary bounds and extremal characterizations, complementary symmetry,
the diagonal divisor-sum identity, the modular-energy primality equivalence, verification and
erratum documentation for the diagonal numerical table, and the $O(\sqrt{n})$ quotient-grouping
algorithm for $E_m(n)$.

## Main declarations

* `modularEnergy_nonneg_le`, `intModularEnergy_nonneg_le`, `modularEnergy_eq_zero_iff`,
  `intModularEnergy_eq_zero_iff`, `modularEnergy_eq_upper_iff`,
  `modularEnergy_eq_upper_iff_dvd_succ`, `intModularEnergy_eq_upper_iff`: sharp bounds
  $0 \le E_m(n) \le \frac{m(m-1)}{2}$ and exact characterizations of the extremal cases via
  $\mathrm{lcm}(1, \dots, m)$.
* `complementary_symmetry_term`, `complementary_symmetry`: termwise and global complementary
  symmetry $E_m(n) + E_m(-n-1) = \frac{m(m-1)}{2}$.
* `sum_mul_div_self_eq_sum_sigma_one`, `sum_Icc_sigma_one_le`, `diagonal_identity`,
  `int_diagonal_identity`: the diagonal identity $E_n(n) = n^2 - \sum_{d=1}^n \sigma(d)$.
* `sigma_one_eq_succ_iff_prime`, `diagonal_diff_eq`, `primality_equivalence`,
  `primality_equivalence_nat`: exact three-way equivalence between primality of $n \ge 2$,
  $\sigma(n) = n + 1$, and $E_n(n) - E_{n-1}(n-1) = n - 2$.
* `diagonal_table_true_values`, `paper_table_disagrees_from_four`,
  `paper_table_exceeds_upper_bound`, `paper_table_violates_primality_five`: verified diagonal
  values for $1 \le n \le 20$ and counterexamples documenting the Section 6.1 numerical table
  erratum.
* `card_image_div_Icc_le_two_mul_sqrt`, `div_eq_of_mem_Icc_div`, `div_lt_of_div_div_lt`,
  `sum_Icc_nat_eq`, `quotientGroupingSub`, `quotientGroupingEnergy`,
  `quotientGroupingEnergy_eq_modularEnergy`: $2\sqrt{n}$ distinct-quotient bound,
  constant-quotient intervals, and correctness of the quotient-grouping evaluation algorithm.

## Source correspondence

Corresponds to Sections 4, 5, and 6 of
`Modular_energy_function.tex` (`arXiv:2509.10592v1`):
* Section 4 `\label{prop:bounds-extremal}` (lines 142--164): `modularEnergy_nonneg_le`,
  `intModularEnergy_nonneg_le`, `modularEnergy_eq_zero_iff`, `intModularEnergy_eq_zero_iff`,
  `modularEnergy_eq_upper_iff`, `modularEnergy_eq_upper_iff_dvd_succ`,
  `intModularEnergy_eq_upper_iff`.
* Section 4 `\label{prop:complementary}` (lines 170--191): `complementary_symmetry_term`,
  `complementary_symmetry`.
* Section 5 `\label{prop:diagonal}` (lines 199--230): `sum_mul_div_self_eq_sum_sigma_one`,
  `sum_Icc_sigma_one_le`, `diagonal_identity`, `int_diagonal_identity`.
* Section 5.1 `\label{thm:primality}` (lines 239--266): `sigma_one_eq_succ_iff_prime`,
  `diagonal_diff_eq`, `primality_equivalence`, `primality_equivalence_nat`.
* Section 6.1 Numerical table (lines 275--292): `diagonal_table_true_values`,
  `paper_table_disagrees_from_four`, `paper_table_exceeds_upper_bound`,
  `paper_table_violates_primality_five`.
* Section 6.2 Computational remarks (lines 304--326): `card_image_div_Icc_le_two_mul_sqrt`,
  `div_eq_of_mem_Icc_div`, `div_lt_of_div_div_lt`, `sum_Icc_nat_eq`, `quotientGroupingSub`,
  `quotientGroupingEnergy`, `quotientGroupingEnergy_eq_modularEnergy`.

## Formalization Notes

* **Section 6.1 Numerical table (lines 275--292)**: The table matches $E_n(n)$ for
  $1 \le n \le 3$ ($0, 0, 1$), but all 17 entries for $4 \le n \le 20$
  ($4, 8, 18, 24, 40, 54, 80, 110, 168, 156, 180, 216, 256, 272, 378, 342, 520$) disagree with the
  true values ($1, 4, 3, 8, 8, 12, 13, 22, 17, 28, 31, 36, 36, 51, 47, 64, 61$), exceed the
  trivial upper bound $\frac{n(n-1)}{2}$ for $6 \le n \le 20$, and violate `thm:primality` at
  $n = 5$ ($8 - 4 \ne 5 - 2$).
-/

public section

namespace Papers.arxiv_2509_10592

open Finset

/-! ### Section 4: Elementary bounds, extremal characterizations, and complementary symmetry -/

private lemma lcmUpto_dvd_iff_forall_mem_Icc {m d : ℕ} :
    Nat.lcmUpto m ∣ d ↔ ∀ k ∈ Finset.Icc 1 m, k ∣ d := by
  refine ⟨fun h k hk ↦ ?_, fun h ↦ Finset.lcm_dvd fun k hk ↦ h k hk⟩
  obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
  exact (Nat.dvd_lcmUpto hk1 hkm).trans h

private lemma emod_eq_sub_one_iff_modEq {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    n % (k : ℤ) = (k : ℤ) - 1 ↔ n ≡ -1 [ZMOD (k : ℤ)] := by
  have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk
  have hlt : (0 : ℤ) ≤ (k : ℤ) - 1 ∧ (k : ℤ) - 1 < (k : ℤ) := by omega
  have hneg1 : (-1 : ℤ) % (k : ℤ) = (k : ℤ) - 1 := by
    have heq : (-1 : ℤ) % (k : ℤ) = ((k : ℤ) - 1) % (k : ℤ) := by
      rw [Int.ModEq.eq]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        (Int.emod_eq_zero_of_dvd ⟨-1, by ring⟩)
    rw [heq, Int.emod_eq_of_lt hlt.1 hlt.2]
  rw [Int.ModEq, hneg1]

/-- Elementary bounds $0 \le E_m(n) \le \frac{m(m-1)}{2}$ on $\mathbb{N}$
(`prop:bounds-extremal`). -/
theorem modularEnergy_nonneg_le (m n : ℕ) :
    0 ≤ modularEnergy m n ∧ modularEnergy m n ≤ m * (m - 1) / 2 :=
  ⟨Nat.zero_le _, modularEnergy_le m n⟩

/-- Elementary bounds $0 \le E_m(n) \le \frac{m(m-1)}{2}$ on $\mathbb{Z}$
(`prop:bounds-extremal`). -/
theorem intModularEnergy_nonneg_le (m : ℕ) (n : ℤ) :
    0 ≤ intModularEnergy m n ∧ intModularEnergy m n ≤ ((m * (m - 1) / 2 : ℕ) : ℤ) :=
  intModularEnergy_bounds m n

/-- Lower extremal characterization (`prop:bounds-extremal` (1)):
$E_m(n) = 0 \iff \mathrm{lcm}(1, 2, \dots, m) \mid n$. -/
theorem modularEnergy_eq_zero_iff (m n : ℕ) :
    modularEnergy m n = 0 ↔ Nat.lcmUpto m ∣ n := by
  rw [modularEnergy_def, Finset.sum_eq_zero_iff, lcmUpto_dvd_iff_forall_mem_Icc]
  refine forall₂_congr fun k _ ↦ ?_
  rw [Nat.dvd_iff_mod_eq_zero]

/-- Integer-argument lower extremal characterization (`prop:bounds-extremal` (1)):
$E_m(n) = 0 \iff \mathrm{lcm}(1, 2, \dots, m) \mid n$. -/
theorem intModularEnergy_eq_zero_iff (m : ℕ) (n : ℤ) :
    intModularEnergy m n = 0 ↔ (Nat.lcmUpto m : ℤ) ∣ n := by
  rw [intModularEnergy_def, Finset.sum_eq_zero_iff_of_nonneg]
  · rw [Int.natCast_dvd, lcmUpto_dvd_iff_forall_mem_Icc]
    refine forall₂_congr fun k _ ↦ ?_
    rw [← Int.natCast_dvd, Int.dvd_iff_emod_eq_zero]
  · intro k hk
    have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr (Finset.mem_Icc.mp hk).1
    exact Int.emod_nonneg n hk0.ne'

/-- Integer-argument upper extremal characterization (`prop:bounds-extremal` (2)):
$E_m(n) = \frac{m(m-1)}{2} \iff n \equiv -1 \pmod{\mathrm{lcm}(1, 2, \dots, m)}$. -/
theorem intModularEnergy_eq_upper_iff (m : ℕ) (n : ℤ) :
    intModularEnergy m n = ((m * (m - 1) / 2 : ℕ) : ℤ) ↔ n ≡ -1 [ZMOD (Nat.lcmUpto m : ℤ)] := by
  have hsum : ∑ k ∈ Finset.Icc 1 m, (((k : ℤ) - 1) - n % (k : ℤ)) =
      ((m * (m - 1) / 2 : ℕ) : ℤ) - intModularEnergy m n := by
    rw [Finset.sum_sub_distrib, sum_Icc_sub_one_int, intModularEnergy_def]
  have hdiff : intModularEnergy m n = ((m * (m - 1) / 2 : ℕ) : ℤ) ↔
      ∑ k ∈ Finset.Icc 1 m, (((k : ℤ) - 1) - n % (k : ℤ)) = 0 := by
    rw [hsum, sub_eq_zero, eq_comm]
  rw [hdiff, Finset.sum_eq_zero_iff_of_nonneg]
  · have hforall : (∀ k ∈ Finset.Icc 1 m, ((k : ℤ) - 1) - n % (k : ℤ) = 0) ↔
        (∀ k ∈ Finset.Icc 1 m, (k : ℤ) ∣ n + 1) := by
      refine forall₂_congr fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [sub_eq_zero, eq_comm, emod_eq_sub_one_iff_modEq hk1 n, Int.modEq_iff_dvd]
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨-q, by linarith⟩
      · rintro ⟨q, hq⟩
        exact ⟨-q, by linarith⟩
    rw [hforall, Int.modEq_iff_dvd]
    have hlcm : (∀ k ∈ Finset.Icc 1 m, (k : ℤ) ∣ n + 1) ↔ (Nat.lcmUpto m : ℤ) ∣ n + 1 := by
      simp_rw [Int.natCast_dvd]
      exact lcmUpto_dvd_iff_forall_mem_Icc.symm
    rw [hlcm]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨-q, by linarith⟩
    · rintro ⟨q, hq⟩
      exact ⟨-q, by linarith⟩
  · intro k hk
    have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr (Finset.mem_Icc.mp hk).1
    have hlt : n % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos n hk0
    omega

/-- Natural-number upper extremal characterization (`prop:bounds-extremal` (2)):
for all $m, n \in \mathbb{N}$ (in particular $m, n \ge 1$),
$E_m(n) = \frac{m(m-1)}{2} \iff n \equiv -1 \pmod{\mathrm{lcm}(1, 2, \dots, m)}$. -/
theorem modularEnergy_eq_upper_iff (m n : ℕ) :
    modularEnergy m n = m * (m - 1) / 2 ↔ (n : ℤ) ≡ -1 [ZMOD (Nat.lcmUpto m : ℤ)] := by
  have hcast : modularEnergy m n = m * (m - 1) / 2 ↔
      intModularEnergy m (n : ℤ) = ((m * (m - 1) / 2 : ℕ) : ℤ) := by
    rw [intModularEnergy_natCast]
    exact Int.ofNat_inj.symm
  exact hcast.trans (intModularEnergy_eq_upper_iff m (n : ℤ))

/-- Divisibility form of the natural-number upper extremal characterization:
$E_m(n) = \frac{m(m-1)}{2} \iff \mathrm{lcm}(1, 2, \dots, m) \mid n + 1$. -/
theorem modularEnergy_eq_upper_iff_dvd_succ (m n : ℕ) :
    modularEnergy m n = m * (m - 1) / 2 ↔ Nat.lcmUpto m ∣ n + 1 := by
  rw [modularEnergy_eq_upper_iff, Int.modEq_iff_dvd, ← Int.natCast_dvd_natCast]
  push_cast
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨-q, by linarith⟩
  · rintro ⟨q, hq⟩
    exact ⟨-q, by linarith⟩

/-- Termwise complementary symmetry (`prop:complementary`): for $k \ge 1$ and $n \in \mathbb{Z}$,
$(n \bmod k) + ((-n - 1) \bmod k) = k - 1$. -/
theorem complementary_symmetry_term {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    n % (k : ℤ) + (-n - 1) % (k : ℤ) = (k : ℤ) - 1 := by
  have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk
  have hdiv : (k : ℤ) * (n / (k : ℤ)) + n % (k : ℤ) = n := Int.mul_ediv_add_emod n (k : ℤ)
  have hr0 : 0 ≤ n % (k : ℤ) := Int.emod_nonneg n hk0.ne'
  have hrk : n % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos n hk0
  have hdecomp : -n - 1 = ((k : ℤ) - 1 - n % (k : ℤ)) + (k : ℤ) * (-(n / (k : ℤ)) - 1) := by
    linarith
  have hmod2 : (-n - 1) % (k : ℤ) = (k : ℤ) - 1 - n % (k : ℤ) := by
    rw [hdecomp, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [hmod2]
  ring

/-- Global complementary symmetry (`prop:complementary`): for all $m \in \mathbb{N}$ and
$n \in \mathbb{Z}$, $E_m(n) + E_m(-n - 1) = \frac{m(m-1)}{2}$. -/
theorem complementary_symmetry (m : ℕ) (n : ℤ) :
    intModularEnergy m n + intModularEnergy m (-n - 1) = ((m * (m - 1) / 2 : ℕ) : ℤ) := by
  rw [intModularEnergy_def, intModularEnergy_def, ← Finset.sum_add_distrib,
    ← sum_Icc_sub_one_int m]
  exact Finset.sum_congr rfl fun k hk ↦
    complementary_symmetry_term (Finset.mem_Icc.mp hk).1 n

/-! ### Section 5: Diagonal identity and primality equivalence -/

/-- Double-sum interchange on the diagonal:
$\sum_{k=1}^n k \lfloor n / k \rfloor = \sum_{d=1}^n \sigma(d)$. -/
theorem sum_mul_div_self_eq_sum_sigma_one (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, k * (n / k) = ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 d := by
  rw [sum_mul_div_eq_sum_divisorsLe n n]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Nat.divisorsLe_of_ge (Finset.mem_Icc.mp hd).2, ArithmeticFunction.sigma_one_apply]

/-- Upper bound guaranteeing exact natural-number subtraction in `diagonal_identity`:
$\sum_{d=1}^n \sigma(d) \le n^2$. -/
theorem sum_Icc_sigma_one_le (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 d ≤ n ^ 2 := by
  rw [← sum_mul_div_self_eq_sum_sigma_one n, sq]
  exact sum_mul_div_le n n

/-- **Diagonal identity** (`prop:diagonal`): for all $n \in \mathbb{N}$ (in particular $n \ge 1$),
$E_n(n) = n^2 - \sum_{d=1}^n \sigma(d)$. -/
theorem diagonal_identity (n : ℕ) :
    modularEnergy n n = n ^ 2 - ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 d := by
  rw [floor_sum_identity, sq, sum_mul_div_self_eq_sum_sigma_one]

/-- Integer-valued **diagonal identity** (`prop:diagonal`):
$E_n(n) = n^2 - \sum_{d=1}^n \sigma(d)$ in $\mathbb{Z}$. -/
theorem int_diagonal_identity (n : ℕ) :
    (modularEnergy n n : ℤ) =
      (n : ℤ) ^ 2 - ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.sigma 1 d : ℤ) := by
  rw [diagonal_identity, Int.ofNat_sub (sum_Icc_sigma_one_le n)]
  push_cast
  rfl

/-- Divisor-sum primality characterization: $\sigma(n) = n + 1 \iff n$ is prime. -/
theorem sigma_one_eq_succ_iff_prime (n : ℕ) :
    ArithmeticFunction.sigma 1 n = n + 1 ↔ n.Prime := by
  constructor
  · intro hsig
    by_contra hnp
    rcases le_or_gt n 1 with hn1 | hn2
    · interval_cases n
      · simp at hsig
      · simp at hsig
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hpne1 : p ≠ 1 := hp.ne_one
      have hpnen : p ≠ n := fun h ↦ hnp (h ▸ hp)
      have hn0 : n ≠ 0 := by omega
      have hsub : {1, p, n} ⊆ n.divisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl
        · exact Nat.one_mem_divisors.mpr hn0
        · exact Nat.mem_divisors.mpr ⟨hpdvd, hn0⟩
        · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
      have hle : ∑ d ∈ ({1, p, n} : Finset ℕ), d ≤ ArithmeticFunction.sigma 1 n := by
        rw [ArithmeticFunction.sigma_one_apply]
        exact Finset.sum_le_sum_of_subset hsub
      have hsum : ∑ d ∈ ({1, p, n} : Finset ℕ), d = 1 + p + n := by
        have h1p : (1 : ℕ) ≠ p := hpne1.symm
        have h1n : (1 : ℕ) ≠ n := by omega
        rw [Finset.sum_insert (by simp [h1p, h1n]), Finset.sum_pair hpnen]
        ring
      have hp2 : 2 ≤ p := hp.two_le
      omega
  · intro hp
    rw [ArithmeticFunction.sigma_one_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]
    ring

/-- First difference of diagonal modular energy (`thm:primality` proof step): for $n \ge 1$,
$E_n(n) - E_{n-1}(n-1) = 2n - 1 - \sigma(n)$. -/
theorem diagonal_diff_eq {n : ℕ} (hn : 1 ≤ n) :
    (modularEnergy n n : ℤ) - (modularEnergy (n - 1) (n - 1) : ℤ) =
      2 * (n : ℤ) - 1 - (ArithmeticFunction.sigma 1 n : ℤ) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  subst hk
  rw [Nat.add_sub_cancel, int_diagonal_identity (k + 1), int_diagonal_identity k,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
  push_cast
  ring

/-- **Primality equivalence** (`thm:primality`, integer difference): for every integer $n \ge 2$,
the following are equivalent:
1. $n$ is prime;
2. $\sigma(n) = n + 1$;
3. $E_n(n) - E_{n-1}(n-1) = n - 2$. -/
theorem primality_equivalence {n : ℕ} (hn : 2 ≤ n) :
    List.TFAE [
      n.Prime,
      ArithmeticFunction.sigma 1 n = n + 1,
      (modularEnergy n n : ℤ) - (modularEnergy (n - 1) (n - 1) : ℤ) = (n : ℤ) - 2
    ] := by
  have h12 : n.Prime ↔ ArithmeticFunction.sigma 1 n = n + 1 :=
    (sigma_one_eq_succ_iff_prime n).symm
  have h23 : ArithmeticFunction.sigma 1 n = n + 1 ↔
      (modularEnergy n n : ℤ) - (modularEnergy (n - 1) (n - 1) : ℤ) = (n : ℤ) - 2 := by
    rw [diagonal_diff_eq (by omega : 1 ≤ n)]
    omega
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨h12, h23, List.tfae_singleton _⟩

/-- **Primality equivalence** (`thm:primality`, natural-number difference): for every integer
$n \ge 2$, the following are equivalent:
1. $n$ is prime;
2. $\sigma(n) = n + 1$;
3. $E_n(n) - E_{n-1}(n-1) = n - 2$ in $\mathbb{N}$. -/
theorem primality_equivalence_nat {n : ℕ} (hn : 2 ≤ n) :
    List.TFAE [
      n.Prime,
      ArithmeticFunction.sigma 1 n = n + 1,
      modularEnergy n n - modularEnergy (n - 1) (n - 1) = n - 2
    ] := by
  have h3_iff : modularEnergy n n - modularEnergy (n - 1) (n - 1) = n - 2 ↔
      (modularEnergy n n : ℤ) - (modularEnergy (n - 1) (n - 1) : ℤ) = (n : ℤ) - 2 := by
    rcases eq_or_lt_of_le hn with rfl | hn3
    · simp only [Nat.reduceSub, modularEnergy_def]
      decide
    · omega
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  have hT := primality_equivalence hn
  exact ⟨hT.out 1 2, (hT.out 2 3).trans h3_iff.symm, List.tfae_singleton _⟩

/-! ### Section 6.1: Numerical table verification and source erratum -/

/-- Exact diagonal values $E_n(n)$ for $1 \le n \le 20$ computed from the defining sum. -/
theorem diagonal_table_true_values :
    modularEnergy 1 1 = 0 ∧ modularEnergy 2 2 = 0 ∧ modularEnergy 3 3 = 1 ∧
      modularEnergy 4 4 = 1 ∧ modularEnergy 5 5 = 4 ∧ modularEnergy 6 6 = 3 ∧
      modularEnergy 7 7 = 8 ∧ modularEnergy 8 8 = 8 ∧ modularEnergy 9 9 = 12 ∧
      modularEnergy 10 10 = 13 ∧ modularEnergy 11 11 = 22 ∧ modularEnergy 12 12 = 17 ∧
      modularEnergy 13 13 = 28 ∧ modularEnergy 14 14 = 31 ∧ modularEnergy 15 15 = 36 ∧
      modularEnergy 16 16 = 36 ∧ modularEnergy 17 17 = 51 ∧ modularEnergy 18 18 = 47 ∧
      modularEnergy 19 19 = 64 ∧ modularEnergy 20 20 = 61 := by
  simp only [modularEnergy_def]
  decide

/-- Erratum for Section 6.1 numerical table: while $n = 1, 2, 3$ match ($0, 0, 1$), all 17
reported entries for $4 \le n \le 20$ disagree with $E_n(n)$. Moreover, the reported values for
$6 \le n \le 20$ violate `modularEnergy_nonneg_le`, and the reported entries at $n = 4, 5$ violate
`primality_equivalence` (`8 - 4 ≠ 5 - 2`). -/
theorem paper_table_disagrees_from_four :
    modularEnergy 4 4 ≠ 4 ∧ modularEnergy 5 5 ≠ 8 ∧ modularEnergy 6 6 ≠ 18 ∧
      modularEnergy 7 7 ≠ 24 ∧ modularEnergy 8 8 ≠ 40 ∧ modularEnergy 9 9 ≠ 54 ∧
      modularEnergy 10 10 ≠ 80 ∧ modularEnergy 11 11 ≠ 110 ∧ modularEnergy 12 12 ≠ 168 ∧
      modularEnergy 13 13 ≠ 156 ∧ modularEnergy 14 14 ≠ 180 ∧ modularEnergy 15 15 ≠ 216 ∧
      modularEnergy 16 16 ≠ 256 ∧ modularEnergy 17 17 ≠ 272 ∧ modularEnergy 18 18 ≠ 378 ∧
      modularEnergy 19 19 ≠ 342 ∧ modularEnergy 20 20 ≠ 520 := by
  simp only [modularEnergy_def]
  decide

/-- Erratum corroboration: the reported Section 6.1 table values for $6 \le n \le 20$ strictly
exceed the trivial upper bound $\frac{n(n-1)}{2}$ (`modularEnergy_nonneg_le`). -/
theorem paper_table_exceeds_upper_bound :
    6 * (6 - 1) / 2 < 18 ∧ 7 * (7 - 1) / 2 < 24 ∧ 8 * (8 - 1) / 2 < 40 ∧
      9 * (9 - 1) / 2 < 54 ∧ 10 * (10 - 1) / 2 < 80 ∧ 11 * (11 - 1) / 2 < 110 ∧
      12 * (12 - 1) / 2 < 168 ∧ 13 * (13 - 1) / 2 < 156 ∧ 14 * (14 - 1) / 2 < 180 ∧
      15 * (15 - 1) / 2 < 216 ∧ 16 * (16 - 1) / 2 < 256 ∧ 17 * (17 - 1) / 2 < 272 ∧
      18 * (18 - 1) / 2 < 378 ∧ 19 * (19 - 1) / 2 < 342 ∧ 20 * (20 - 1) / 2 < 520 := by
  decide

/-- Erratum corroboration: the reported Section 6.1 values at $n = 4$ ($4$) and $n = 5$ ($8$)
violate `thm:primality` for the prime $n = 5$ ($8 - 4 \ne 5 - 2$). -/
theorem paper_table_violates_primality_five : (8 : ℤ) - 4 ≠ (5 : ℤ) - 2 := by
  norm_num

/-! ### Section 6.2: Quotient-grouping bounds and algorithm correctness -/

/-- The map $k \mapsto \lfloor n / k \rfloor$ takes at most $2\lfloor\sqrt{n}\rfloor$ distinct
values on $1 \le k \le n$ (Section 6.2, Remark 2). -/
theorem card_image_div_Icc_le_two_mul_sqrt (n : ℕ) :
    ((Finset.Icc 1 n).image (fun k ↦ n / k)).card ≤ 2 * Nat.sqrt n := by
  let s1 := Finset.Icc 1 (Nat.sqrt n)
  let s2 := Finset.Icc (Nat.sqrt n + 1) n
  have hsub : Finset.Icc 1 n ⊆ s1 ∪ s2 := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    omega
  have himg_sub : (Finset.Icc 1 n).image (fun k ↦ n / k) ⊆
      s1.image (fun k ↦ n / k) ∪ s2.image (fun k ↦ n / k) := by
    rw [← Finset.image_union]
    exact Finset.image_subset_image hsub
  have hs1 : (s1.image (fun k ↦ n / k)).card ≤ Nat.sqrt n := by
    refine Finset.card_image_le.trans ?_
    simp [s1]
  have hs2_sub : s2.image (fun k ↦ n / k) ⊆ Finset.Icc 1 (Nat.sqrt n) := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk
    rw [Finset.mem_Icc]
    refine ⟨Nat.div_pos hk_hi (by omega), ?_⟩
    by_contra hgt
    have hge : Nat.sqrt n + 1 ≤ n / k := by omega
    have hmul_le : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ k * (n / k) :=
      Nat.mul_le_mul hk_lo hge
    have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hdiv_le : k * (n / k) ≤ n := Nat.mul_div_le n k
    omega
  have hs2 : (s2.image (fun k ↦ n / k)).card ≤ Nat.sqrt n := by
    refine (Finset.card_le_card hs2_sub).trans ?_
    simp
  calc
    ((Finset.Icc 1 n).image (fun k ↦ n / k)).card
        ≤ (s1.image (fun k ↦ n / k) ∪ s2.image (fun k ↦ n / k)).card :=
          Finset.card_le_card himg_sub
    _ ≤ (s1.image (fun k ↦ n / k)).card + (s2.image (fun k ↦ n / k)).card :=
          Finset.card_union_le _ _
    _ ≤ Nat.sqrt n + Nat.sqrt n := Nat.add_le_add hs1 hs2
    _ = 2 * Nat.sqrt n := (two_mul _).symm

/-- Constant-quotient interval property: if $k \ge 1$ and $q = \lfloor n / k \rfloor > 0$, then
$\lfloor n / x \rfloor = q$ for every $k \le x \le \lfloor n / q \rfloor$. -/
theorem div_eq_of_mem_Icc_div {n k x : ℕ} (hk : 1 ≤ k) (hq : 0 < n / k)
    (hx : x ∈ Finset.Icc k (n / (n / k))) : n / x = n / k := by
  obtain ⟨hkx, hx_hi⟩ := Finset.mem_Icc.mp hx
  have hxpos : 0 < x := lt_of_lt_of_le hk hkx
  have hle : n / x ≤ n / k := Nat.div_le_div_left hkx hk
  have hmul_le : x * (n / k) ≤ n := (Nat.le_div_iff_mul_le hq).mp hx_hi
  have hge : n / k ≤ n / x :=
    (Nat.le_div_iff_mul_le hxpos).mpr (by simpa [mul_comm] using hmul_le)
  exact le_antisymm hle hge

/-- Strict quotient decrease beyond $\lfloor n / \lfloor n / k \rfloor \rfloor$:
if $q = \lfloor n / k \rfloor > 0$ and $x > \lfloor n / q \rfloor$, then
$\lfloor n / x \rfloor < q$. -/
theorem div_lt_of_div_div_lt {n k x : ℕ} (hq : 0 < n / k) (hx : n / (n / k) < x) :
    n / x < n / k := by
  have hxpos : 0 < x := lt_of_le_of_lt (Nat.zero_le _) hx
  by_contra hge
  have hle : n / k ≤ n / x := not_lt.mp hge
  have hmul : x * (n / k) ≤ n := calc
    x * (n / k) ≤ x * (n / x) := Nat.mul_le_mul_left _ hle
    _ ≤ n := Nat.mul_div_le n x
  have hle_div : x ≤ n / (n / k) := (Nat.le_div_iff_mul_le hq).mpr hmul
  omega

private lemma two_mul_sum_Icc_add {k K : ℕ} (hk : 1 ≤ k) (hK : k ≤ K + 1) :
    2 * ∑ j ∈ Finset.Icc k K, j + (k - 1) * k = K * (K + 1) := by
  have hK' : k - 1 ≤ K := by omega
  induction K, hK' using Nat.le_induction with
  | base =>
    have hlt : k - 1 < k := by omega
    rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty, mul_zero, zero_add]
    have heq : k - 1 + 1 = k := by omega
    rw [heq]
  | succ K hK' ih =>
    have hkK : k ≤ K + 1 := by omega
    rw [Finset.sum_Icc_succ_top hkK, mul_add]
    have heq : 2 * ∑ j ∈ Finset.Icc k K, j + 2 * (K + 1) + (k - 1) * k =
        (2 * ∑ j ∈ Finset.Icc k K, j + (k - 1) * k) + 2 * (K + 1) := by ring
    rw [heq, ih hkK]
    ring

/-- Closed form for the arithmetic-progression sum $\sum_{j=k}^{K} j$:
for $1 \le k \le K + 1$, $\sum_{j=k}^{K} j = \frac{K(K + 1) - (k - 1)k}{2}$. -/
theorem sum_Icc_nat_eq {k K : ℕ} (hk : 1 ≤ k) (hK : k ≤ K + 1) :
    ∑ j ∈ Finset.Icc k K, j = (K * (K + 1) - (k - 1) * k) / 2 := by
  have h := two_mul_sum_Icc_add hk hK
  have hsub : K * (K + 1) - (k - 1) * k = 2 * ∑ j ∈ Finset.Icc k K, j := by omega
  rw [hsub, Nat.mul_div_right _ Nat.zero_lt_two]

/-- Tail-to-end accumulator computing $\sum_{j=k}^{m} j \lfloor n / j \rfloor$ by grouping
constant-quotient intervals $[k, \min(m, \lfloor n / q \rfloor)]$ (Section 6.2, Remark 2). -/
def quotientGroupingSub (m n k : ℕ) : ℕ :=
  if hk : k = 0 ∨ m < k then 0
  else if hq : n / k = 0 then 0
  else
    (n / k) * ((min m (n / (n / k)) * (min m (n / (n / k)) + 1) - (k - 1) * k) / 2) +
      quotientGroupingSub m n (min m (n / (n / k)) + 1)
termination_by m + 1 - k
decreasing_by
  have hkm : k ≤ m := not_lt.mp fun h ↦ hk (Or.inr h)
  have hqpos : 0 < n / k := Nat.pos_of_ne_zero hq
  have hkdiv : k ≤ n / (n / k) := (Nat.le_div_iff_mul_le hqpos).mpr (Nat.mul_div_le n k)
  have hkK : k ≤ min m (n / (n / k)) := le_min hkm hkdiv
  omega

/-- Unfolding identity for `quotientGroupingSub`. -/
theorem quotientGroupingSub_def (m n k : ℕ) :
    quotientGroupingSub m n k =
      if k = 0 ∨ m < k then 0
      else if n / k = 0 then 0
      else
        (n / k) * ((min m (n / (n / k)) * (min m (n / (n / k)) + 1) - (k - 1) * k) / 2) +
          quotientGroupingSub m n (min m (n / (n / k)) + 1) := by
  rw [quotientGroupingSub]
  split_ifs <;> simp_all

/-- Exact sum invariant of `quotientGroupingSub`: for all $k \ge 1$,
`quotientGroupingSub m n k` equals $\sum_{j=k}^{m} j \lfloor n / j \rfloor$. -/
theorem quotientGroupingSub_eq_sum (m n : ℕ) :
    ∀ k, 1 ≤ k → quotientGroupingSub m n k = ∑ j ∈ Finset.Icc k m, j * (n / j) := by
  intro k hk
  fun_induction quotientGroupingSub m n k with
  | case1 k hk' =>
    rcases hk' with rfl | hmk
    · omega
    · rw [Finset.Icc_eq_empty_of_lt hmk, Finset.sum_empty]
  | case2 k hk' hq =>
    have hzero : ∀ j ∈ Finset.Icc k m, j * (n / j) = 0 := by
      intro j hj
      have hkj : k ≤ j := (Finset.mem_Icc.mp hj).1
      have hdiv0 : n / j ≤ n / k := Nat.div_le_div_left hkj hk
      rw [hq] at hdiv0
      have hjeq : n / j = 0 := Nat.le_zero.mp hdiv0
      rw [hjeq, mul_zero]
    exact (Finset.sum_eq_zero hzero).symm
  | case3 k hk' hq ih =>
    have hkm : k ≤ m := not_lt.mp fun h ↦ hk' (Or.inr h)
    have hqpos : 0 < n / k := Nat.pos_of_ne_zero hq
    set q := n / k
    set K := min m (n / q)
    have hkdiv : k ≤ n / q := (Nat.le_div_iff_mul_le hqpos).mpr (Nat.mul_div_le n k)
    have hkK : k ≤ K := le_min hkm hkdiv
    have hKm : K ≤ m := min_le_left _ _
    have hKnq : K ≤ n / q := min_le_right _ _
    have ih' := ih (by omega : 1 ≤ K + 1)
    rw [ih']
    have hsplit : ∑ j ∈ Finset.Icc k m, j * (n / j) =
        ∑ j ∈ Finset.Icc k K, j * (n / j) + ∑ j ∈ Finset.Icc (K + 1) m, j * (n / j) := by
      have hdisj : Disjoint (Finset.Icc k K) (Finset.Icc (K + 1) m) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_Icc] at hj1 hj2
        omega
      have hunion : Finset.Icc k m = Finset.Icc k K ∪ Finset.Icc (K + 1) m := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      rw [hunion, Finset.sum_union hdisj]
    rw [hsplit]
    congr 1
    have hconst : ∑ j ∈ Finset.Icc k K, j * (n / j) = ∑ j ∈ Finset.Icc k K, q * j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_div : j ∈ Finset.Icc k (n / q) := by
        rw [Finset.mem_Icc] at hj ⊢
        exact ⟨hj.1, hj.2.trans hKnq⟩
      rw [div_eq_of_mem_Icc_div hk hqpos hj_div, mul_comm]
    rw [hconst, ← Finset.mul_sum, sum_Icc_nat_eq hk (by omega : k ≤ K + 1)]

/-- Quotient-grouping evaluation of $E_m(n)$ (Section 6.2, Remark 2):
$mn - \sum_{j=1}^{m} j \lfloor n / j \rfloor$ computed over constant-quotient blocks. -/
def quotientGroupingEnergy (m n : ℕ) : ℕ :=
  m * n - quotientGroupingSub m n 1

/-- Unfolding identity for `quotientGroupingEnergy`. -/
theorem quotientGroupingEnergy_def (m n : ℕ) :
    quotientGroupingEnergy m n = m * n - quotientGroupingSub m n 1 := by rfl

/-- Correctness of the quotient-grouping algorithm (`Section 6.2`, Remark 2):
for all $m, n \in \mathbb{N}$, `quotientGroupingEnergy m n = modularEnergy m n`. -/
theorem quotientGroupingEnergy_eq_modularEnergy (m n : ℕ) :
    quotientGroupingEnergy m n = modularEnergy m n := by
  rw [quotientGroupingEnergy_def, quotientGroupingSub_eq_sum m n 1 le_rfl, floor_sum_identity]

end Papers.arxiv_2509_10592
