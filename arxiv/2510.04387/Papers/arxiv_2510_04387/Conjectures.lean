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

public import PaperLib.NumberTheory.QuadraticOrder.ImaginaryClassNumber
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2510_04387.FloorSums
public import Papers.arxiv_2510_04387.OddPrimeCases
public import Papers.arxiv_2510_04387.QuadraticResidues
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Conjectures, Statement Discrepancies, and Möbius Inversion

Lean 4 formalization of Section 7 of Marc Chamberland and Karl Dilcher, *Sums of the floor
function related to class numbers of imaginary quadratic fields*
(`floor11.tex`, `arXiv:2510.04387`).
The subfamily asymptotic limits `(7.11)`–`(7.14)` are formalized in
`Papers.arxiv_2510_04387.Asymptotics`.

## Main declarations

* `normRemSum` (`S_n`): normalized remainder sum `(1 / n) * ∑_{k=1}^{n-1} Rem(k^2 ÷ n)`.
* `Conjecture7_1_Original`, `not_conjecture7_1_original`, and `Conjecture7_1` (Conjecture 7.1,
  `(7.1)`): literal statement disproved at `n = 15 = 5 * 3` (`14/3 ≠ 26/3`) and corrected statement
  verified at `n = 15`, `n = 45 = 5 * 3^2`, and `n = 75 = 5^2 * 3`.
* `Conjecture7_2`, `conjecture7_2_imp_sqfree_normRemSum` (`(7.3)`), and
  `conjecture7_2_imp_sqfree_bouniakowskiDefect` (`(7.4)`), verified at `n = 21 = 3 * 7` and
  `n = 63 = 3^2 * 7`.
* `Conjecture7_3` (`(7.5)`–`(7.6)`), verified unconditionally at `n = 15 = 3 * 5`
  (`conjecture7_3_at_fifteen`) and `n = 21 = 3 * 7` (`conjecture7_3_at_twentyOne`), its special
  cases `conjecture7_3_imp_prime_mod_four_eq_one`,
  `conjecture7_3_imp_sqfree_prime_mod_four_eq_one`, and
  `conjecture7_3_imp_two_primes_mod_four_eq_three`, `extendedConjecture7_3F`,
  `conjecture7_3_imp_extended_moebius` (`(7.6c)`), `Conjecture7_4` (`(7.6d)`),
  `conjecture7_3_iff_conjecture7_4` (equivalence via Möbius inversion `(7.6a)`–`(7.6d)`),
  `conjecture7_4_imp_bouniakowskiDefect_prime`, and `conjecture7_4_imp_prop1_2` (Proposition 1.2).
* `Conjecture7_5_Original`, `not_conjecture7_5_original`, and `Conjecture7_5` (`(7.7)`–`(7.10)`):
  refutation of the literal `(7.10)` numerator `4n + 2` from `(7.9)` and corrected statement with
  `4n + 3`.
-/

@[expose] public section

namespace Papers.arxiv_2510_04387

open Filter Topology

/-! ### Normalized Remainder Sum `S_n` and Benchmark at `n = 15` -/

/-- The normalized remainder sum `S_n = (1 / n) * ∑_{k=1}^{n-1} Rem(k^2 ÷ n)` from Section 7. -/
def normRemSum (n : ℕ) : ℚ :=
  (1 / (n : ℚ)) * ∑ k ∈ Finset.Ico 1 n, ((k ^ 2 % n : ℕ) : ℚ)

/-- Relation between `f(n)` and `S_n` for squarefree odd `n ≥ 1`:
`f(n) = (1 - n) / 4 + S_n / 2` when `n ≡ 1 (mod 4)`, and
`f(n) = (1 - n) / 2 + S_n / 2` when `n ≡ 3 (mod 4)`. -/
theorem bouniakowskiDefect_eq_normRemSum_of_odd_squarefree
    {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) (hsf : Squarefree n) :
    bouniakowskiDefect n =
      (if n % 4 = 1 then (1 - (n : ℚ)) / 4 else (1 - (n : ℚ)) / 2) + normRemSum n / 2 := by
  have h4 : ¬ 4 ∣ n := by obtain ⟨k, rfl⟩ := hodd; omega
  rw [bouniakowskiDefect_eq_of_not_four_dvd hn h4 hsf (by ring : n = n * 1 ^ 2), normRemSum]
  have hsym : ∑ k ∈ Finset.Ico 1 n, ((k ^ 2 % n : ℕ) : ℚ) =
      2 * ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), ((k ^ 2 % n : ℕ) : ℚ) := by
    obtain ⟨t, rfl⟩ := hodd
    have hhalf : (2 * t + 1 - 1) / 2 = t := by omega
    rw [hhalf]
    have hnat : ∑ k ∈ Finset.Ico 1 (2 * t + 1), (k ^ 2 % (2 * t + 1)) =
        2 * ∑ k ∈ Finset.Icc 1 t, (k ^ 2 % (2 * t + 1)) := by
      have hIco : Finset.Ico 1 (2 * t + 1) = Finset.Icc 1 t ∪ Finset.Ioc t (2 * t) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 t) (Finset.Ioc t (2 * t)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
      have hupper : ∑ k ∈ Finset.Ioc t (2 * t), (k ^ 2 % (2 * t + 1)) =
          ∑ k ∈ Finset.Icc 1 t, (k ^ 2 % (2 * t + 1)) := by
        refine (Finset.sum_nbij (fun k : ℕ ↦ 2 * t + 1 - k) ?_ ?_ ?_ ?_).symm
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk ⊢; omega
        · intro a ha b hb hab
          dsimp only at hab
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
          omega
        · intro b hb; rw [Finset.mem_coe, Finset.mem_Ioc] at hb
          exact ⟨2 * t + 1 - b, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            by dsimp only; omega⟩
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          set d := 2 * t + 1 - 2 * k
          have heq : 2 * t + 1 = 2 * k + d := by omega
          have hsub : 2 * t + 1 - k = k + d := by omega
          have hsq : (2 * t + 1 - k) ^ 2 = k ^ 2 + (2 * t + 1) * d := by rw [hsub, heq]; ring
          rw [hsq, Nat.add_mul_mod_self_left]
      rw [hIco, Finset.sum_union hdisj, hupper]
      ring
    exact_mod_cast hnat
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by obtain ⟨k, rfl⟩ := hodd; omega
  rw [hsym]
  push_cast
  rcases hmod with hm1 | hm3
  · have h2div : 2 * (n / 4) = (n - 1) / 2 := by omega
    have hdiv_q : ((n / 4 : ℕ) : ℚ) = ((n : ℚ) - 1) / 4 := by
      have h1 : 4 * (n / 4) + 1 = n := by omega
      have h2 : (4 : ℚ) * ((n / 4 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast h1
      linarith
    simp only [hm1, ↓reduceIte]
    rw [h2div, hdiv_q]
    field_simp [hn0]
    ring
  · have h2div : (n - 1) / 2 = 2 * (n / 4) + 1 := by omega
    have hsplit : ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), ((k ^ 2 % n : ℕ) : ℚ) =
        ∑ k ∈ Finset.Icc 1 (2 * (n / 4)), ((k ^ 2 % n : ℕ) : ℚ) +
          (((2 * (n / 4) + 1) ^ 2 % n : ℕ) : ℚ) := by
      rw [h2div, Finset.sum_Icc_succ_top (by omega)]
    have hlast_mod : (2 * (n / 4) + 1) ^ 2 % n = (n + 1) / 4 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 3 := ⟨n / 4, by omega⟩
      have h1 : 2 * ((4 * m + 3) / 4) + 1 = 2 * m + 1 := by omega
      have h2 : (4 * m + 3 + 1) / 4 = m + 1 := by omega
      rw [h1, h2]
      have hsq : (2 * m + 1) ^ 2 = (4 * m + 3) * m + (m + 1) := by ring
      rw [hsq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hlast_q : (((2 * (n / 4) + 1) ^ 2 % n : ℕ) : ℚ) = ((n : ℚ) + 1) / 4 := by
      rw [hlast_mod]
      have h1 : 4 * ((n + 1) / 4) = n + 1 := by omega
      have h2 : (4 : ℚ) * (((n + 1) / 4 : ℕ) : ℚ) = (n : ℚ) + 1 := by exact_mod_cast h1
      linarith
    have hdiv_q : ((n / 4 : ℕ) : ℚ) = ((n : ℚ) - 3) / 4 := by
      have h1 : 4 * (n / 4) + 3 = n := by omega
      have h2 : (4 : ℚ) * ((n / 4 : ℕ) : ℚ) + 3 = (n : ℚ) := by exact_mod_cast h1
      linarith
    simp only [show n % 4 ≠ 1 by omega, ↓reduceIte]
    rw [hsplit, hlast_q, hdiv_q]
    field_simp [hn0]
    ring

/-- Benchmark evaluation: `S_{15} = 14 / 3`. -/
theorem normRemSum_fifteen : normRemSum 15 = 14 / 3 := by
  rw [normRemSum]
  have hset : (Finset.Ico 1 15 : Finset ℕ) =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by decide
  rw [hset]
  norm_num [Finset.sum_insert]

private lemma jacobiSym_fifteen_eq (a : ℤ) :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    jacobiSym a 15 = legendreSym 3 a * legendreSym 5 a := by
  intro _ _
  have h15 : jacobiSym a 15 = jacobiSym a [3, 5].prod := rfl
  rw [h15, jacobiSym.list_prod_right (a := a) (l := [3, 5]) (by decide),
    jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym]
  simp

private lemma leg3_at_one : have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    legendreSym 3 1 = 1 := by intro _; exact legendreSym.at_one 3

private lemma leg3_at_two : have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    legendreSym 3 2 = -1 := by
  intro _
  exact (legendreSym.eq_neg_one_iff 3).mpr (by decide)

private lemma leg3_at_zero : have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    legendreSym 3 0 = 0 := by intro _; exact legendreSym.at_zero 3

private lemma leg5_at_one : have : Fact (Nat.Prime 5) := ⟨by decide⟩
    legendreSym 5 1 = 1 := by intro _; exact legendreSym.at_one 5

private lemma leg5_at_two : have : Fact (Nat.Prime 5) := ⟨by decide⟩
    legendreSym 5 2 = -1 := by
  intro _
  exact (legendreSym.eq_neg_one_iff 5).mpr (by decide)

private lemma leg5_at_three : have : Fact (Nat.Prime 5) := ⟨by decide⟩
    legendreSym 5 3 = -1 := by
  intro _
  exact (legendreSym.eq_neg_one_iff 5).mpr (by decide)

private lemma leg5_at_four : have : Fact (Nat.Prime 5) := ⟨by decide⟩
    legendreSym 5 4 = 1 := by
  intro _
  exact (legendreSym.eq_one_iff 5 (by decide)).mpr ⟨2, by decide⟩

private lemma leg5_at_zero : have : Fact (Nat.Prime 5) := ⟨by decide⟩
    legendreSym 5 0 = 0 := by intro _; exact legendreSym.at_zero 5

/-- Benchmark evaluation: `h(-15) = 2`. -/
theorem classNumber_neg_fifteen :
    NumberField.classNumber (QuadraticAlgebra ℚ ((-((15 : ℕ) : ℤ) : ℤ) : ℚ) 0) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hj1 : jacobiSym 1 15 = 1 := by
    rw [jacobiSym_fifteen_eq, leg3_at_one, leg5_at_one]; norm_num
  have hj2 : jacobiSym 2 15 = 1 := by
    rw [jacobiSym_fifteen_eq, leg3_at_two, leg5_at_two]; norm_num
  have hj3 : jacobiSym 3 15 = 0 := by
    rw [jacobiSym_fifteen_eq, legendreSym.mod 3 3]
    norm_num [leg3_at_zero]
  have hj4 : jacobiSym 4 15 = 1 := by
    rw [jacobiSym_fifteen_eq, legendreSym.mod 3 4]
    norm_num [leg3_at_one, leg5_at_four]
  have hj5 : jacobiSym 5 15 = 0 := by
    rw [jacobiSym_fifteen_eq, legendreSym.mod 5 5]
    norm_num [leg5_at_zero]
  have hj6 : jacobiSym 6 15 = 0 := by
    rw [jacobiSym_fifteen_eq, legendreSym.mod 3 6]
    norm_num [leg3_at_zero]
  have hj7 : jacobiSym 7 15 = -1 := by
    rw [jacobiSym_fifteen_eq, legendreSym.mod 3 7, legendreSym.mod 5 7]
    norm_num [leg3_at_one, leg5_at_two]
  have hj8 : jacobiSym 8 15 = 1 := by
    rw [jacobiSym_fifteen_eq, legendreSym.mod 3 8, legendreSym.mod 5 8]
    norm_num [leg3_at_two, leg5_at_three]
  have hj9 : jacobiSym 9 15 = 0 := by
    rw [jacobiSym_fifteen_eq, legendreSym.mod 3 9]
    norm_num [leg3_at_zero]
  have hj10 : jacobiSym 10 15 = 0 := by
    rw [jacobiSym_fifteen_eq, legendreSym.mod 5 10]
    norm_num [leg5_at_zero]
  have hj11 : jacobiSym 11 15 = -1 := by
    rw [jacobiSym_fifteen_eq, legendreSym.mod 3 11, legendreSym.mod 5 11]
    norm_num [leg3_at_two, leg5_at_one]
  have hj12 : jacobiSym 12 15 = 0 := by
    rw [jacobiSym_fifteen_eq, legendreSym.mod 3 12]
    norm_num [leg3_at_zero]
  have hj13 : jacobiSym 13 15 = -1 := by
    rw [jacobiSym_fifteen_eq, legendreSym.mod 3 13, legendreSym.mod 5 13]
    norm_num [leg3_at_one, leg5_at_three]
  have hj14 : jacobiSym 14 15 = -1 := by
    rw [jacobiSym_fifteen_eq, legendreSym.mod 3 14, legendreSym.mod 5 14]
    norm_num [leg3_at_two, leg5_at_four]
  have hsf15 : Squarefree 15 :=
    show Squarefree (3 * 5) from
      Nat.squarefree_mul_iff.mpr
        ⟨by decide, Nat.prime_three.squarefree, (by decide : Nat.Prime 5).squarefree⟩
  have hform :=
    QuadraticAlgebra.classNumber_neg_of_mod_four_eq_three (d := 15) hsf15 rfl (by decide)
  have hset : (Finset.Ico 1 15 : Finset ℕ) =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by decide
  rw [hset] at hform
  norm_num [Finset.sum_insert, hj1, hj2, hj3, hj4, hj5, hj6, hj7, hj8, hj9, hj10,
    hj11, hj12, hj13, hj14] at hform
  exact_mod_cast hform

/-- Benchmark evaluation: `h^*(-15) = 2`. -/
theorem hStar_fifteen : hStar 15 = 2 := by
  rw [hStar_of_ne_three (by decide), classNumber_neg_fifteen]
  norm_num

/-- Benchmark evaluation: `S_{45} = 56 / 3`. -/
theorem normRemSum_fortyFive : normRemSum 45 = 56 / 3 := by
  rw [normRemSum]
  have hnat : ∑ k ∈ Finset.Ico 1 45, (k ^ 2 % 45) = 840 := by decide
  have hq : ∑ k ∈ Finset.Ico 1 45, ((k ^ 2 % 45 : ℕ) : ℚ) = 840 := by exact_mod_cast hnat
  rw [hq]
  norm_num

/-! ### Conjecture 7.1 (`(7.1)`) and Sign Discrepancy -/

/-- Literal right-hand side of `(7.1)` in Conjecture 7.1 (with a minus sign before `h^*(-pq)`). -/
noncomputable def conjecture7_1_literal_rhs (p q α β : ℕ) [Fact p.Prime] [Fact q.Prime] : ℚ :=
  (((p ^ α * q ^ β : ℕ) : ℚ) - ((p ^ (α / 2) * q ^ (β / 2) : ℕ) : ℚ)) / 2 -
    (((q ^ ((β + 1) / 2) : ℕ) : ℚ) - 1) / ((q : ℚ) - 1) *
      (((((p ^ ((α + 2) / 2) : ℕ) : ℚ) - 1) / ((p : ℚ) - 1) -
          (((p ^ (α / 2) : ℕ) : ℚ) - 1) / ((p : ℚ) - 1) * (legendreSym q p : ℚ)) *
        hStar q -
        (((p ^ ((α + 1) / 2) : ℕ) : ℚ) - 1) / ((p : ℚ) - 1) * hStar (p * q))

/-- Repaired right-hand side of `(7.1)` in Conjecture 7.1 (with `+` before `h^*(-pq)`). -/
noncomputable def conjecture7_1_rhs (p q α β : ℕ) [Fact p.Prime] [Fact q.Prime] : ℚ :=
  (((p ^ α * q ^ β : ℕ) : ℚ) - ((p ^ (α / 2) * q ^ (β / 2) : ℕ) : ℚ)) / 2 -
    (((q ^ ((β + 1) / 2) : ℕ) : ℚ) - 1) / ((q : ℚ) - 1) *
      (((((p ^ ((α + 2) / 2) : ℕ) : ℚ) - 1) / ((p : ℚ) - 1) -
          (((p ^ (α / 2) : ℕ) : ℚ) - 1) / ((p : ℚ) - 1) * (legendreSym q p : ℚ)) *
        hStar q +
        (((p ^ ((α + 1) / 2) : ℕ) : ℚ) - 1) / ((p : ℚ) - 1) * hStar (p * q))

/-- **Conjecture 7.1 (`(7.1)`, literal statement).** -/
def Conjecture7_1_Original : Prop :=
  ∀ {p q : ℕ} [Fact p.Prime] [Fact q.Prime],
    p % 4 = 1 → q % 4 = 3 → ∀ {α β : ℕ}, 1 ≤ α → 1 ≤ β →
      normRemSum (p ^ α * q ^ β) = conjecture7_1_literal_rhs p q α β

/-- **Statement discrepancy in Conjecture 7.1 (`(7.1)`).** The literal formula `(7.1)` fails at
`n = 15 = 5^1 * 3^1`, where `S_{15} = 14 / 3` while `(7.1)` evaluates to `26 / 3`. -/
theorem not_conjecture7_1_original : ¬ Conjecture7_1_Original := by
  intro h
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h15 := h (p := 5) (q := 3) rfl rfl (α := 1) (β := 1) le_rfl le_rfl
  dsimp [conjecture7_1_literal_rhs] at h15
  rw [normRemSum_fifteen, hStar_three, hStar_fifteen] at h15
  norm_num at h15

/-- **Conjecture 7.1 (`(7.1)`, sign-corrected).** For primes `p ≡ 1 (mod 4)`, `q ≡ 3 (mod 4)` and
`α, β ≥ 1`, `S_{p^α q^β} = conjecture7_1_rhs p q α β`. -/
def Conjecture7_1 : Prop :=
  ∀ {p q : ℕ} [Fact p.Prime] [Fact q.Prime],
    p % 4 = 1 → q % 4 = 3 → ∀ {α β : ℕ}, 1 ≤ α → 1 ≤ β →
      normRemSum (p ^ α * q ^ β) = conjecture7_1_rhs p q α β

/-- Verification of the repaired Conjecture 7.1 formula at `n = 15 = 5^1 * 3^1`. -/
theorem conjecture7_1_at_fifteen :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    normRemSum (5 ^ 1 * 3 ^ 1) = conjecture7_1_rhs 5 3 1 1 := by
  intro _ _
  dsimp [conjecture7_1_rhs]
  rw [normRemSum_fifteen, hStar_three, hStar_fifteen]
  norm_num

/-- Verification of the repaired Conjecture 7.1 formula at `n = 45 = 5^1 * 3^2`. -/
theorem conjecture7_1_at_fortyFive :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    normRemSum (5 ^ 1 * 3 ^ 2) = conjecture7_1_rhs 5 3 1 2 := by
  intro _ _
  dsimp [conjecture7_1_rhs]
  rw [normRemSum_fortyFive, hStar_three, hStar_fifteen]
  norm_num

/-- Benchmark evaluation: `S_{75} = 92 / 3`. -/
theorem normRemSum_seventyFive : normRemSum 75 = 92 / 3 := by
  rw [normRemSum]
  have hnat : ∑ k ∈ Finset.Ico 1 75, (k ^ 2 % 75) = 2300 := by decide
  have hq : ∑ k ∈ Finset.Ico 1 75, ((k ^ 2 % 75 : ℕ) : ℚ) = 2300 := by exact_mod_cast hnat
  rw [hq]
  norm_num

/-- Verification of the repaired Conjecture 7.1 formula at `n = 75 = 5^2 * 3^1`. -/
theorem conjecture7_1_at_seventyFive :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    normRemSum (5 ^ 2 * 3 ^ 1) = conjecture7_1_rhs 5 3 2 1 := by
  intro _ _
  dsimp [conjecture7_1_rhs]
  have h35 : legendreSym 3 5 = -1 := by
    rw [legendreSym.mod 3 5]
    norm_num [leg3_at_two]
  rw [normRemSum_seventyFive, hStar_three, hStar_fifteen, h35]
  norm_num

/-! ### Conjecture 7.2 (`(7.2)`) and Squarefree Special Cases `(7.3)`–`(7.4)` -/

/-- Right-hand side of `(7.2)` in Conjecture 7.2. -/
noncomputable def conjecture7_2_rhs (p q α β : ℕ) [Fact p.Prime] [Fact q.Prime] : ℚ :=
  (((p ^ α * q ^ β : ℕ) : ℚ) - ((p ^ (α / 2) * q ^ (β / 2) : ℕ) : ℚ)) / 2 -
    ((((q ^ (β / 2) : ℕ) : ℚ) - 1) / ((q : ℚ) - 1) * (legendreSym q p : ℚ) +
        (((q ^ (β / 2 + 1) : ℕ) : ℚ) - 1) / ((q : ℚ) - 1)) *
      ((((p ^ ((α + 1) / 2) : ℕ) : ℚ) - 1) / ((p : ℚ) - 1) * hStar p) -
    ((((p ^ (α / 2) : ℕ) : ℚ) - 1) / ((p : ℚ) - 1) * (legendreSym p q : ℚ) +
        (((p ^ (α / 2 + 1) : ℕ) : ℚ) - 1) / ((p : ℚ) - 1)) *
      ((((q ^ ((β + 1) / 2) : ℕ) : ℚ) - 1) / ((q : ℚ) - 1) * hStar q)

/-- **Conjecture 7.2 (`(7.2)`).** For distinct primes `p ≡ q ≡ 3 (mod 4)` and `α, β ≥ 1`,
`S_{p^α q^β} = conjecture7_2_rhs p q α β`. -/
def Conjecture7_2 : Prop :=
  ∀ {p q : ℕ} [Fact p.Prime] [Fact q.Prime],
    p ≠ q → p % 4 = 3 → q % 4 = 3 → ∀ {α β : ℕ}, 1 ≤ α → 1 ≤ β →
      normRemSum (p ^ α * q ^ β) = conjecture7_2_rhs p q α β

/-- **Identity `(7.3)` (from Conjecture 7.2 at `α = β = 1`).** For distinct primes
`p ≡ q ≡ 3 (mod 4)`, `S_{pq} = (pq - 1) / 2 - h^*(-p) - h^*(-q)`. -/
theorem conjecture7_2_imp_sqfree_normRemSum (h : Conjecture7_2)
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) :
    normRemSum (p * q) = ((p : ℚ) * q - 1) / 2 - hStar p - hStar q := by
  have h1 := h hpq hp4 hq4 (α := 1) (β := 1) le_rfl le_rfl
  dsimp [conjecture7_2_rhs] at h1
  simp only [pow_one, sub_self, zero_div, zero_mul, zero_add] at h1
  have hp_sub0 : (p : ℚ) - 1 ≠ 0 := by
    have : (3 : ℚ) ≤ p := by exact_mod_cast (by have := hp.out.two_le; omega : 3 ≤ p)
    linarith
  have hq_sub0 : (q : ℚ) - 1 ≠ 0 := by
    have : (3 : ℚ) ≤ q := by exact_mod_cast (by have := hq.out.two_le; omega : 3 ≤ q)
    linarith
  rw [h1]
  push_cast
  field_simp [hp_sub0, hq_sub0]

/-- **Identity `(7.4)` (from Conjecture 7.2 at `α = β = 1`).** For distinct primes
`p ≡ q ≡ 3 (mod 4)`, `f(pq) = -(h^*(-p) + h^*(-q)) / 2`. -/
theorem conjecture7_2_imp_sqfree_bouniakowskiDefect (h : Conjecture7_2)
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) :
    bouniakowskiDefect (p * q) = -(hStar p + hStar q) / 2 := by
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.out.odd_of_ne_two (by omega)
  have hpq_odd : Odd (p * q) := hp_odd.mul hq_odd
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp.out hq.out).mpr hpq
  have hsf : Squarefree (p * q) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop, hp.out.squarefree, hq.out.squarefree⟩
  rw [bouniakowskiDefect_eq_normRemSum_of_odd_squarefree
      (Nat.mul_pos hp.out.pos hq.out.pos) hpq_odd hsf,
    conjecture7_2_imp_sqfree_normRemSum h hpq hp4 hq4]
  have hmod4 : p * q % 4 = 1 := by
    rw [Nat.mul_mod, hp4, hq4]
  simp only [hmod4, ↓reduceIte]
  push_cast
  ring

/-- Benchmark evaluation: `S_{21} = 26 / 3`. -/
theorem normRemSum_twentyOne : normRemSum 21 = 26 / 3 := by
  rw [normRemSum]
  have hnat : ∑ k ∈ Finset.Ico 1 21, (k ^ 2 % 21) = 182 := by decide
  have hq : ∑ k ∈ Finset.Ico 1 21, ((k ^ 2 % 21 : ℕ) : ℚ) = 182 := by exact_mod_cast hnat
  rw [hq]
  norm_num

/-- Benchmark evaluation: `S_{63} = 74 / 3`. -/
theorem normRemSum_sixtyThree : normRemSum 63 = 74 / 3 := by
  rw [normRemSum]
  have hnat : ∑ k ∈ Finset.Ico 1 63, (k ^ 2 % 63) = 1554 := by decide
  have hq : ∑ k ∈ Finset.Ico 1 63, ((k ^ 2 % 63 : ℕ) : ℚ) = 1554 := by exact_mod_cast hnat
  rw [hq]
  norm_num

/-- Benchmark evaluation: `h^*(-7) = 1`. -/
theorem hStar_seven : hStar 7 = 1 := by
  rw [hStar_of_ne_three (by decide), QuadraticAlgebra.classNumber_neg_seven]
  norm_num

/-- Verification of Conjecture 7.2 at `n = 21 = 3^1 * 7^1`. -/
theorem conjecture7_2_at_twentyOne :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    normRemSum (3 ^ 1 * 7 ^ 1) = conjecture7_2_rhs 3 7 1 1 := by
  intro _ _
  dsimp [conjecture7_2_rhs]
  rw [normRemSum_twentyOne, hStar_three, hStar_seven]
  norm_num

/-- Verification of Conjecture 7.2 at `n = 63 = 3^2 * 7^1`. -/
theorem conjecture7_2_at_sixtyThree :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    normRemSum (3 ^ 2 * 7 ^ 1) = conjecture7_2_rhs 3 7 2 1 := by
  intro _ _
  dsimp [conjecture7_2_rhs]
  have h37 : legendreSym 3 7 = 1 := by
    rw [legendreSym.mod 3 7]
    norm_num [legendreSym.at_one]
  rw [normRemSum_sixtyThree, hStar_three, hStar_seven, h37]
  norm_num

/-! ### Conjectures 7.3 and 7.4 and Möbius Inversion (`(7.5)`–`(7.6d)`) -/

/-- Indicator `δ(n) = 1` if `n ≡ 3 (mod 4)` and `0` otherwise (`(7.6b)`). -/
def deltaModFour (n : ℕ) : ℚ :=
  if n % 4 = 3 then 1 else 0

/-- Totalized helper for `h^*(-d)` on `d : ℕ` (returning `0` at `d = 0`). -/
noncomputable def hStarNat (d : ℕ) : ℚ :=
  if h : d = 0 then 0 else @hStar d ⟨h⟩

/-- Characterization of `hStarNat d` for nonzero `d`. -/
theorem hStarNat_eq (d : ℕ) [NeZero d] : hStarNat d = hStar d := by
  simp only [hStarNat, NeZero.ne d, ↓reduceDIte]

/-- **Conjecture 7.3 (`(7.5)`–`(7.6)`).** For any odd squarefree positive integer `n`,
`f(n) = -(1 / 2) ∑_{d ∣ n, d ≡ 3 (mod 4)} h^*(-d)` when `n ≡ 1 (mod 4)`, and
`f(n) = (1 - n) / 4 - (1 / 2) ∑_{d ∣ n, d ≡ 3 (mod 4)} h^*(-d)` when `n ≡ 3 (mod 4)`. -/
def Conjecture7_3 : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → Odd n → Squarefree n →
    (n % 4 = 1 → bouniakowskiDefect n =
      -(1 / 2 : ℚ) * ∑ d ∈ n.divisors.filter (fun d ↦ d % 4 = 3), hStarNat d) ∧
    (n % 4 = 3 → bouniakowskiDefect n =
      (1 - (n : ℚ)) / 4 -
        (1 / 2 : ℚ) * ∑ d ∈ n.divisors.filter (fun d ↦ d % 4 = 3), hStarNat d)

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

/-- **First identity of `(5.1a)` (from Conjecture 7.3).** For every squarefree positive integer
`n` whose prime factors are all `≡ 1 (mod 4)`, `f(n) = 0`. -/
theorem conjecture7_3_imp_sqfree_prime_mod_four_eq_one (h : Conjecture7_3)
    {n : ℕ} (hn_sqf : Squarefree n) (hn1 : ∀ p : ℕ, p.Prime → p ∣ n → p % 4 = 1) :
    bouniakowskiDefect n = 0 := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_sqf.ne_zero
  have hn4 : n % 4 = 1 := mod_four_eq_one_of_forall_prime_dvd hn_pos hn1
  have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
  have h3 := (h hn_pos hn_odd hn_sqf).1 hn4
  have hempty : n.divisors.filter (fun d ↦ d % 4 = 3) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d hd hd4
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd_pos : 0 < d := by omega
    have hd1 : d % 4 = 1 :=
      mod_four_eq_one_of_forall_prime_dvd hd_pos fun p hp hpd ↦ hn1 p hp (dvd_trans hpd hdn)
    omega
  rw [h3, hempty, Finset.sum_empty, mul_zero]

/-- **Proposition 1.1 (from Conjecture 7.3).** For every prime `p ≡ 1 (mod 4)`, `f(p) = 0`. -/
theorem conjecture7_3_imp_prime_mod_four_eq_one (h : Conjecture7_3)
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) :
    bouniakowskiDefect p = 0 := by
  refine conjecture7_3_imp_sqfree_prime_mod_four_eq_one h hp.out.squarefree ?_
  intro q hq hdvd
  rw [(Nat.prime_dvd_prime_iff_eq hq hp.out).mp hdvd]
  exact hp4

/-- **Identity `(7.4)` (from Conjecture 7.3).** For distinct primes `p ≡ q ≡ 3 (mod 4)`,
`f(pq) = -(h^*(-p) + h^*(-q)) / 2`. -/
theorem conjecture7_3_imp_two_primes_mod_four_eq_three (h : Conjecture7_3)
    {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) :
    bouniakowskiDefect (p * q) = -(hStar p + hStar q) / 2 := by
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.out.odd_of_ne_two (by omega)
  have hpq_odd : Odd (p * q) := hp_odd.mul hq_odd
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp.out hq.out).mpr hpq
  have hsf : Squarefree (p * q) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop, hp.out.squarefree, hq.out.squarefree⟩
  have hpq4 : (p * q) % 4 = 1 := by rw [Nat.mul_mod, hp4, hq4]
  have h3 := (h (Nat.mul_pos hp.out.pos hq.out.pos) hpq_odd hsf).1 hpq4
  have hdiv : (p * q).divisors = {1, p, q, p * q} := by
    ext d
    simp only [Nat.mem_divisors, ne_eq, mul_eq_zero, hp.out.ne_zero, hq.out.ne_zero, or_self,
      not_false_eq_true, and_true, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hd
      rcases Nat.dvd_mul.mp hd with ⟨a, b, ha, hb, rfl⟩
      rcases (Nat.dvd_prime hp.out).mp ha with rfl | rfl <;>
        rcases (Nat.dvd_prime hq.out).mp hb with rfl | rfl
      · left; ring
      · right; right; left; ring
      · right; left; ring
      · right; right; right; rfl
    · rintro (hd1 | hdp | hdq | hdpq)
      · rw [hd1]; exact one_dvd _
      · rw [hdp]; exact dvd_mul_right p q
      · rw [hdq]; exact dvd_mul_left q p
      · rw [hdpq]
  have hfilt : (p * q).divisors.filter (fun d ↦ d % 4 = 3) = {p, q} := by
    rw [hdiv]
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd1 | hdp | hdq | hdpq, hd4⟩
      · omega
      · exact Or.inl hdp
      · exact Or.inr hdq
      · omega
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hp4⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hq4⟩
  rw [h3, hfilt, Finset.sum_pair hpq, hStarNat_eq p, hStarNat_eq q]
  ring

/-- **Joint form `(7.6a)` of Conjecture 7.3.** -/
theorem conjecture7_3_iff_joint :
    Conjecture7_3 ↔
      ∀ {n : ℕ}, 1 ≤ n → Odd n → Squarefree n →
        ((1 - (n : ℚ)) / 4) * deltaModFour n - bouniakowskiDefect n =
          ∑ d ∈ n.divisors, hStarNat d * (deltaModFour d / 2) := by
  have hsum_eq : ∀ n : ℕ,
      ∑ d ∈ n.divisors, hStarNat d * (deltaModFour d / 2) =
        (1 / 2 : ℚ) * ∑ d ∈ n.divisors.filter (fun d ↦ d % 4 = 3), hStarNat d := by
    intro n
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp [deltaModFour]
    split_ifs <;> ring
  constructor
  · intro h n hn hodd hsf
    obtain ⟨h1, h3⟩ := h hn hodd hsf
    have hmod : n % 4 = 1 ∨ n % 4 = 3 := by obtain ⟨k, rfl⟩ := hodd; omega
    rw [hsum_eq]
    rcases hmod with hm1 | hm3
    · have := h1 hm1
      simp only [deltaModFour, hm1, show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, mul_zero, zero_sub]
      linarith
    · have := h3 hm3
      simp only [deltaModFour, hm3, ↓reduceIte, mul_one]
      linarith
  · intro h n hn hodd hsf
    have hj := h hn hodd hsf
    rw [hsum_eq] at hj
    constructor
    · intro hm1
      simp only [deltaModFour, hm1, show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, mul_zero,
        zero_sub] at hj
      linarith
    · intro hm3
      simp only [deltaModFour, hm3, ↓reduceIte, mul_one] at hj
      linarith

/-- Unconditional verification of Conjecture 7.3 (`(7.6)`) at `n = 15 = 3 * 5`
(`n ≡ 3 (mod 4)`). -/
theorem conjecture7_3_at_fifteen :
    bouniakowskiDefect 15 =
      (1 - (15 : ℚ)) / 4 -
        (1 / 2 : ℚ) * ∑ d ∈ (15 : ℕ).divisors.filter (fun d ↦ d % 4 = 3), hStarNat d := by
  have hf : bouniakowskiDefect 15 = -14 / 3 := by
    rw [bouniakowskiDefect_def, floorSqrtSum_def]
    have hIcc : Finset.Icc 1 (15 / 4) = {1, 2, 3} := by decide
    have hs1 : Nat.sqrt (1 * 15) = 3 := by symm; rw [Nat.eq_sqrt']; norm_num
    have hs2 : Nat.sqrt (2 * 15) = 5 := by symm; rw [Nat.eq_sqrt']; norm_num
    have hs3 : Nat.sqrt (3 * 15) = 6 := by symm; rw [Nat.eq_sqrt']; norm_num
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hs1, hs2, hs3]
    norm_num
  have hfilt : (15 : ℕ).divisors.filter (fun d ↦ d % 4 = 3) = {3, 15} := by decide
  rw [hf, hfilt, Finset.sum_pair (by decide), hStarNat_eq 3, hStarNat_eq 15,
    hStar_three, hStar_fifteen]
  norm_num

/-- Unconditional verification of Conjecture 7.3 (`(7.5)`) at `n = 21 = 3 * 7`
(`n ≡ 1 (mod 4)`). -/
theorem conjecture7_3_at_twentyOne :
    bouniakowskiDefect 21 =
      -(1 / 2 : ℚ) * ∑ d ∈ (21 : ℕ).divisors.filter (fun d ↦ d % 4 = 3), hStarNat d := by
  have hf : bouniakowskiDefect 21 = -2 / 3 := by
    rw [bouniakowskiDefect_def, floorSqrtSum_def]
    have hIcc : Finset.Icc 1 (21 / 4) = {1, 2, 3, 4, 5} := by decide
    have hs1 : Nat.sqrt (1 * 21) = 4 := by symm; rw [Nat.eq_sqrt']; norm_num
    have hs2 : Nat.sqrt (2 * 21) = 6 := by symm; rw [Nat.eq_sqrt']; norm_num
    have hs3 : Nat.sqrt (3 * 21) = 7 := by symm; rw [Nat.eq_sqrt']; norm_num
    have hs4 : Nat.sqrt (4 * 21) = 9 := by symm; rw [Nat.eq_sqrt']; norm_num
    have hs5 : Nat.sqrt (5 * 21) = 10 := by symm; rw [Nat.eq_sqrt']; norm_num
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hs1, hs2, hs3, hs4, hs5]
    norm_num
  have hfilt : (21 : ℕ).divisors.filter (fun d ↦ d % 4 = 3) = {3, 7} := by decide
  rw [hf, hfilt, Finset.sum_pair (by decide), hStarNat_eq 3, hStarNat_eq 7,
    hStar_three, hStar_seven]
  norm_num

/-- Extended function `F(n)` from `(7.6a)`–`(7.6c)`: equals
`((1 - n) / 4) * δ(n) - f(n)` when `n ≥ 1` is odd and squarefree, and
`∑_{d ∣ n} h^*(-d) * (δ(d) / 2)` otherwise. -/
noncomputable def extendedConjecture7_3F (n : ℕ) : ℚ := by
  classical
  exact if 1 ≤ n ∧ Odd n ∧ Squarefree n then
    ((1 - (n : ℚ)) / 4) * deltaModFour n - bouniakowskiDefect n
  else
    ∑ d ∈ n.divisors, hStarNat d * (deltaModFour d / 2)

/-- **Extended Möbius inversion `(7.6c)` (from Conjecture 7.3).** Assuming Conjecture 7.3,
`extendedConjecture7_3F d = ∑ c ∈ d.divisors, hStarNat c * (deltaModFour c / 2)` for every `d`, so
Möbius inversion gives `h^*(-n) * δ(n) / 2 = ∑_{d ∣ n} μ(n / d) * F(d)` for all `n ≥ 1`. -/
theorem conjecture7_3_imp_extended_moebius (h : Conjecture7_3)
    {n : ℕ} (hn : 1 ≤ n) :
    hStarNat n * (deltaModFour n / 2) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℚ) * extendedConjecture7_3F d := by
  classical
  let f : ℕ → ℚ := fun d ↦ hStarNat d * (deltaModFour d / 2)
  have hF : ∀ d : ℕ, extendedConjecture7_3F d = ∑ c ∈ d.divisors, f c := by
    intro d
    dsimp [extendedConjecture7_3F]
    split_ifs with hd
    · exact (conjecture7_3_iff_joint.mp h) hd.1 hd.2.1 hd.2.2
    · rfl
  have hmob := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (f := f)
    (g := extendedConjecture7_3F) Set.univ (fun _ _ _ _ ↦ trivial)).mp
    (fun d _ _ ↦ (hF d).symm) n hn trivial
  dsimp only [f] at hmob
  rw [← hmob, Nat.sum_divisorsAntidiagonal'
    (f := fun x y ↦ (ArithmeticFunction.moebius x : ℚ) * extendedConjecture7_3F y)]

/-- **Conjecture 7.4 (`(7.6d)`).** For any odd squarefree positive integer `n`,
`h^*(-n) * δ(n) = ∑_{d ∣ n} μ(n / d) * ((1 - d) / 2 * δ(d) - 2 f(d))`. -/
def Conjecture7_4 : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → Odd n → Squarefree n →
    hStarNat n * deltaModFour n =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℚ) *
        (((1 - (d : ℚ)) / 2) * deltaModFour d - 2 * bouniakowskiDefect d)

/-- **Möbius inversion equivalence `(7.6a)`–`(7.6d)`:** Conjecture 7.3 holds if and only if
Conjecture 7.4 holds. -/
theorem conjecture7_3_iff_conjecture7_4 : Conjecture7_3 ↔ Conjecture7_4 := by
  let s : Set ℕ := {n : ℕ | 1 ≤ n ∧ Odd n ∧ Squarefree n}
  have hs_closed : ∀ m n : ℕ, m ∣ n → n ∈ s → m ∈ s := by
    rintro m n hdvd ⟨hn1, hn_odd, hn_sf⟩
    have hm0 : m ≠ 0 := by rintro rfl; simp [zero_dvd_iff] at hdvd; omega
    exact ⟨Nat.pos_of_ne_zero hm0, hn_odd.of_dvd_nat hdvd, hn_sf.squarefree_of_dvd hdvd⟩
  let f : ℕ → ℚ := fun d ↦ hStarNat d * (deltaModFour d / 2)
  let g : ℕ → ℚ := fun d ↦ ((1 - (d : ℚ)) / 4) * deltaModFour d - bouniakowskiDefect d
  have hmob := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (f := f) (g := g) s hs_closed
  rw [conjecture7_3_iff_joint]
  have h1 : (∀ {n : ℕ}, 1 ≤ n → Odd n → Squarefree n → g n = ∑ d ∈ n.divisors, f d) ↔
      (∀ n > 0, n ∈ s → (∑ d ∈ n.divisors, f d) = g n) := by
    constructor
    · intro h n _ hn; exact (h hn.1 hn.2.1 hn.2.2).symm
    · intro h n hn1 hnodd hnsf; exact (h n hn1 ⟨hn1, hnodd, hnsf⟩).symm
  have h2 : (∀ n > 0, n ∈ s →
      (∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.fst : ℚ) * g x.snd) = f n) ↔
      Conjecture7_4 := by
    have hrew : ∀ n : ℕ,
        2 * (∑ x ∈ n.divisorsAntidiagonal,
          (ArithmeticFunction.moebius x.fst : ℚ) * g x.snd) =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℚ) *
          (((1 - (d : ℚ)) / 2) * deltaModFour d - 2 * bouniakowskiDefect d) := by
      intro n
      rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ (ArithmeticFunction.moebius x : ℚ) * g y),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp [g]
      ring
    constructor
    · intro h n hn1 hnodd hnsf
      have hfn := h n hn1 ⟨hn1, hnodd, hnsf⟩
      have h2fn : 2 * f n = hStarNat n * deltaModFour n := by dsimp [f]; ring
      rw [← h2fn, ← hfn, hrew]
    · intro h n _ hn
      have h4 := h hn.1 hn.2.1 hn.2.2
      have h2fn : 2 * f n = hStarNat n * deltaModFour n := by dsimp [f]; ring
      have hmul : 2 * (∑ x ∈ n.divisorsAntidiagonal,
          (ArithmeticFunction.moebius x.fst : ℚ) * g x.snd) = 2 * f n := by
        rw [hrew n, ← h4, h2fn]
      linarith
  exact h1.trans (hmob.trans h2)

/-- Specialization of Conjecture 7.4 to primes `p ≡ 3 (mod 4)` (recovering Proposition 1.2). -/
theorem conjecture7_4_prime (h : Conjecture7_4)
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) :
    hStar p = (1 - (p : ℚ)) / 2 - 2 * bouniakowskiDefect p := by
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have h4 := h hp.out.pos hp_odd hp.out.squarefree
  rw [hStarNat_eq, hp.out.divisors,
    Finset.sum_pair (by have := hp.out.two_le; omega)] at h4
  have hdiv1 : p / 1 = p := Nat.div_one p
  have hdivp : p / p = 1 := Nat.div_self hp.out.pos
  have hmob_p : ArithmeticFunction.moebius p = -1 := ArithmeticFunction.moebius_apply_prime hp.out
  have hmob_1 : ArithmeticFunction.moebius 1 = 1 := ArithmeticFunction.moebius_apply_one
  have hd1 : deltaModFour 1 = 0 := by simp [deltaModFour]
  have hdp : deltaModFour p = 1 := by simp [deltaModFour, hp4]
  have hf1 : bouniakowskiDefect 1 = 0 := by
    rw [bouniakowskiDefect_def, floorSqrtSum_def]
    simp
  rw [hdiv1, hdivp, hmob_p, hmob_1, hd1, hdp, hf1] at h4
  norm_num at h4 ⊢
  linarith

/-- **Proposition 1.2 (from Conjecture 7.4).** For every prime `p ≡ 3 (mod 4)`,
`f(p) = (1 - p - 2 h^*(-p)) / 4`. -/
theorem conjecture7_4_imp_bouniakowskiDefect_prime (h : Conjecture7_4)
    {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) :
    bouniakowskiDefect p = (1 / 4 : ℚ) * (1 - (p : ℚ) - 2 * hStar p) := by
  have h4 := @conjecture7_4_prime h p hp hp4
  linarith

/-- **Proposition 1.2 (from Conjecture 7.4, class number form).** For every prime `p ≥ 7` with
`p ≡ 3 (mod 4)`, `f(p) = (1 - p - 2 h(-p)) / 4`. -/
theorem conjecture7_4_imp_prop1_2 (h : Conjecture7_4) {p : ℕ} [hp : Fact p.Prime]
    (hp7 : 7 ≤ p) (hp4 : p % 4 = 3) :
    bouniakowskiDefect p =
      (1 / 4 : ℚ) * (1 - (p : ℚ) -
        2 * (NumberField.classNumber (QuadraticAlgebra ℚ ((-(p : ℤ) : ℤ) : ℚ) 0) : ℚ)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp3 : p ≠ 3 := by omega
  rw [conjecture7_4_imp_bouniakowskiDefect_prime h hp4, hStar_of_ne_three hp3]

/-! ### Conjecture 7.5 (`(7.7)`–`(7.10)`) and `(7.10)` Statement Discrepancy -/

/-- **Conjecture 7.5 (`(7.7)`–`(7.10)`, literal statement with numerator `4n + 2` in `(7.10)`).** -/
def Conjecture7_5_Original : Prop :=
  Tendsto (fun n : ℕ ↦ (bouniakowskiDefect (4 * n) : ℝ) / ((4 * n : ℕ) : ℝ))
      atTop (nhds (1 / 8)) ∧
    Tendsto (fun n : ℕ ↦ (bouniakowskiDefect (4 * n + 1) : ℝ) / ((4 * n + 1 : ℕ) : ℝ))
      atTop (nhds 0) ∧
    Tendsto (fun n : ℕ ↦ (bouniakowskiDefect (4 * n + 2) : ℝ) / ((4 * n + 2 : ℕ) : ℝ))
      atTop (nhds (-1 / 8)) ∧
    Tendsto (fun n : ℕ ↦ (bouniakowskiDefect (4 * n + 2) : ℝ) / ((4 * n + 3 : ℕ) : ℝ))
      atTop (nhds (-1 / 4))

/-- **Statement discrepancy in Conjecture 7.5 (`(7.10)`).** Under `(7.9)`,
`f(4n + 2) / (4n + 2) → -1/8` implies `f(4n + 2) / (4n + 3) → -1/8 ≠ -1/4`, so the literal system
`(7.7)`–`(7.10)` is inconsistent. -/
theorem not_conjecture7_5_original : ¬ Conjecture7_5_Original := by
  rintro ⟨_, _, h79, h710⟩
  have hratio : Tendsto (fun n : ℕ ↦ ((4 * n + 2 : ℕ) : ℝ) / ((4 * n + 3 : ℕ) : ℝ))
      atTop (nhds 1) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        ((4 * n + 2 : ℕ) : ℝ) / ((4 * n + 3 : ℕ) : ℝ) =
          (4 + 2 * (1 / (n : ℝ))) / (4 + 3 * (1 / (n : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hnr]
    rw [tendsto_congr' hev]
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hnum : Tendsto (fun n : ℕ ↦ 4 + 2 * (1 / (n : ℝ))) atTop (nhds 4) := by
      simpa using tendsto_const_nhds.add (hinv.const_mul 2)
    have hden : Tendsto (fun n : ℕ ↦ 4 + 3 * (1 / (n : ℝ))) atTop (nhds 4) := by
      simpa using tendsto_const_nhds.add (hinv.const_mul 3)
    have hdiv : Tendsto (fun n : ℕ ↦ (4 + 2 * (1 / (n : ℝ))) / (4 + 3 * (1 / (n : ℝ))))
        atTop (nhds (4 / 4)) := hnum.div hden (by norm_num : (4 : ℝ) ≠ 0)
    simpa using hdiv
  have hprod : Tendsto (fun n : ℕ ↦ (bouniakowskiDefect (4 * n + 2) : ℝ) / ((4 * n + 3 : ℕ) : ℝ))
      atTop (nhds (-1 / 8)) := by
    have hmul := h79.mul hratio
    have heq : (fun n : ℕ ↦
        ((bouniakowskiDefect (4 * n + 2) : ℝ) / ((4 * n + 2 : ℕ) : ℝ)) *
          (((4 * n + 2 : ℕ) : ℝ) / ((4 * n + 3 : ℕ) : ℝ))) =
        fun n : ℕ ↦ (bouniakowskiDefect (4 * n + 2) : ℝ) / ((4 * n + 3 : ℕ) : ℝ) := by
      ext n
      have hne : ((4 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [heq] at hmul
    simpa using hmul
  have heq_lim : (-1 / 8 : ℝ) = -1 / 4 := tendsto_nhds_unique hprod h710
  norm_num at heq_lim

/-- **Conjecture 7.5 (`(7.7)`–`(7.10)`, repaired numerator `4n + 3` in `(7.10)`).** -/
def Conjecture7_5 : Prop :=
  Tendsto (fun n : ℕ ↦ (bouniakowskiDefect (4 * n) : ℝ) / ((4 * n : ℕ) : ℝ))
      atTop (nhds (1 / 8)) ∧
    Tendsto (fun n : ℕ ↦ (bouniakowskiDefect (4 * n + 1) : ℝ) / ((4 * n + 1 : ℕ) : ℝ))
      atTop (nhds 0) ∧
    Tendsto (fun n : ℕ ↦ (bouniakowskiDefect (4 * n + 2) : ℝ) / ((4 * n + 2 : ℕ) : ℝ))
      atTop (nhds (-1 / 8)) ∧
    Tendsto (fun n : ℕ ↦ (bouniakowskiDefect (4 * n + 3) : ℝ) / ((4 * n + 3 : ℕ) : ℝ))
      atTop (nhds (-1 / 4))

end Papers.arxiv_2510_04387
