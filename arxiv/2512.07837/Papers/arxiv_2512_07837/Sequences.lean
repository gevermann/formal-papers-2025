module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Selime Beyza Özçevik and Abdullah Dertli, "Cartan Horadam Spinors", arXiv:2512.07837 (v1),
   https://arxiv.org/abs/2512.07837v1. Original paper copyright (c) 2025 Selime Beyza Özçevik and
   Abdullah Dertli, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas

/-!
# Horadam Scalar Sequences and Linear Identities

This file develops the shifted recurrence law, named scalar sequence specializations, and linear
and closed-form scalar identities underlying the Cartan--Horadam numbers and spinors of Selime
Beyza Özçevik and Abdullah Dertli, *Cartan Horadam Spinors* (`arXiv:2512.07837v1`). Quadratic-root
Binet formulas and formal as well as convergent analytic generating functions are developed in
`Papers.arxiv_2512_07837.SequenceAnalysis`.

Building on `LinearRecurrence.horadam`, we establish:
* the index-addition shift law `Papers.arxiv_2512_07837.horadam_add`, expressing
  `n ↦ horadam a b p q (n + k)` as a Horadam sequence with initial values
  `(horadam a b p q k, horadam a b p q (k + 1))` and the same recurrence parameters `(p, q)`;
* the named scalar Horadam specializations for Fibonacci (`fibSeq`), Lucas (`lucasSeq`),
  Pell (`pellSeq`), Pell--Lucas (`pellLucasSeq`), modified Pell (`modifiedPellSeq`), classical
  companion Pell--Lucas (`pellCompanionSeq`), Jacobsthal (`jacobsthalSeq`), and Jacobsthal--Lucas
  (`jacobsthalLucasSeq`) numbers over arbitrary semirings, together with canonical bridges to
  `Nat.fib`, `Nat.lucas`, `Nat.pell`, `Nat.pellLucas`, `Nat.jacobsthal`, and
  `Nat.jacobsthalLucas`;
* the scalar Pell, Pell--Lucas, modified Pell, companion Pell--Lucas, Jacobsthal, and
  Jacobsthal--Lucas linear and closed-form identities.

## Main declarations

* `Papers.arxiv_2512_07837.horadam_add`: shift identity
  `horadam a b p q (n + k) = horadam (horadam a b p q k) (horadam a b p q (k + 1)) p q n`.
* `Papers.arxiv_2512_07837.horadam_two`, `Papers.arxiv_2512_07837.horadam_three`: explicit
  low-index expansions of `horadam a b p q`.
* `Papers.arxiv_2512_07837.fibSeq`, `Papers.arxiv_2512_07837.lucasSeq`,
  `Papers.arxiv_2512_07837.pellSeq`, `Papers.arxiv_2512_07837.pellLucasSeq`,
  `Papers.arxiv_2512_07837.modifiedPellSeq`, `Papers.arxiv_2512_07837.pellCompanionSeq`,
  `Papers.arxiv_2512_07837.jacobsthalSeq`, `Papers.arxiv_2512_07837.jacobsthalLucasSeq`:
  named Horadam scalar sequences over a semiring `R`.
* `Papers.arxiv_2512_07837.fibSeq_eq_nat_fib`,
  `Papers.arxiv_2512_07837.lucasSeq_eq_nat_lucas`,
  `Papers.arxiv_2512_07837.pellSeq_eq_nat_pell`,
  `Papers.arxiv_2512_07837.pellCompanionSeq_eq_nat_pellLucas`,
  `Papers.arxiv_2512_07837.jacobsthalSeq_eq_nat_jacobsthal`,
  `Papers.arxiv_2512_07837.jacobsthalLucasSeq_eq_nat_jacobsthalLucas`: canonical bridges
  identifying the named Horadam specializations with `Nat.fib`, `Nat.lucas`, `Nat.pell`,
  `Nat.pellLucas`, `Nat.jacobsthal`, and `Nat.jacobsthalLucas` over any semiring `R`.
* `Papers.arxiv_2512_07837.two_mul_pellSeq_add_pellSeq_succ`,
  `Papers.arxiv_2512_07837.two_mul_pellSeq_succ_sub_three_mul_pellSeq`,
  `Papers.arxiv_2512_07837.pellSeq_add_pellSeq_succ`,
  `Papers.arxiv_2512_07837.pellSeq_succ_sub_pellSeq`,
  `Papers.arxiv_2512_07837.pellSeq_pred_add_pellSeq_succ`,
  `Papers.arxiv_2512_07837.pellCompanionSeq_eq_two_mul_modifiedPellSeq`,
  `Papers.arxiv_2512_07837.two_mul_pellSeq_add_modifiedPellSeq`: scalar Pell and Pell-companion
  linear relations.
* `Papers.arxiv_2512_07837.three_mul_jacobsthalSeq`,
  `Papers.arxiv_2512_07837.jacobsthalLucasSeq_eq_pow_add`,
  `Papers.arxiv_2512_07837.jacobsthalSeq_add_jacobsthalLucasSeq`,
  `Papers.arxiv_2512_07837.three_mul_jacobsthalSeq_add_jacobsthalLucasSeq`,
  `Papers.arxiv_2512_07837.jacobsthalLucasSeq_succ_add_two_mul_pred`: closed-form and linear
  identities for Jacobsthal and Jacobsthal--Lucas sequences.

## Source correspondence

* `arXiv:2512.07837v1`, Section 1 (recurrence and sequence table, pp. 2--3) and Section 2
  (sequence table and Definitions 2.1--2.3, 2.5--2.6, 2.10): `horadam_add`, `fibSeq`,
  `fibSeq_eq_nat_fib`, `lucasSeq`, `lucasSeq_two`, `lucasSeq_three`, `lucasSeq_eq_nat_lucas`,
  `pellSeq`, `pellSeq_eq_nat_pell`, `pellLucasSeq`, `modifiedPellSeq`, `pellCompanionSeq`,
  `pellCompanionSeq_eq_nat_pellLucas`, `jacobsthalSeq`, `jacobsthalSeq_eq_nat_jacobsthal`,
  `jacobsthalLucasSeq`, `jacobsthalLucasSeq_eq_nat_jacobsthalLucas`.
* `arXiv:2512.07837v1`, Section 2, Theorem 2.4 (scalar Pell--Lucas relations):
  `two_mul_pellSeq_add_pellSeq_succ`, `two_mul_pellSeq_succ_sub_three_mul_pellSeq`,
  `pellSeq_add_pellSeq_succ`, `pellSeq_succ_sub_pellSeq`, `pellSeq_pred_add_pellSeq_succ`,
  `pellCompanionSeq_eq_two_mul_modifiedPellSeq`, `two_mul_pellSeq_add_modifiedPellSeq`.
* `arXiv:2512.07837v1`, Section 2, Theorem 2.7 (scalar Jacobsthal and Jacobsthal--Lucas relations):
  `three_mul_jacobsthalSeq`, `jacobsthalLucasSeq_eq_pow_add`,
  `jacobsthalSeq_add_jacobsthalLucasSeq`, `three_mul_jacobsthalSeq_add_jacobsthalLucasSeq`,
  `jacobsthalLucasSeq_succ_add_two_mul_pred`.

## Formalization notes

* In `arXiv:2512.07837v1`, the tables in Sections 1--2 and Definition 2.3 specify the Pell--Lucas
  sequence via $(a, b, p, q) = (2, 1, 2, 1)$ (`pellLucasSeq`: $2, 1, 4, 9, 22, \dots$), for which
  $2 P_n + P_{n+1} = p_{n+1}$ and $2 P_{n+1} - 3 P_n = p_n$. In Theorem 2.4, the first, second,
  and fourth linear relations hold for the modified Pell (half Pell--Lucas) convention
  $(1, 1, 2, 1)$ (`modifiedPellSeq`: $1, 1, 3, 7, 17, \dots$), while the third relation
  $P_{n-1} + P_{n+1}$ (for $n \ge 1$) produces the classical companion Pell--Lucas sequence
  $(2, 2, 2, 1)$ (`pellCompanionSeq`: $2, 2, 6, 14, 34, \dots$, equal to twice `modifiedPellSeq`
  and matching `Nat.pellLucas`). All three conventions are defined separately here so each relation
  is formalized under its matching initial conditions.
* In Theorem 2.7 of `arXiv:2512.07837v1`, the scalar identities underlying the first two spinor
  relations are $J_n + j_n = 2 J_{n+1}$ and $3 J_n + j_n = 2^{n+1}$, formalized here as
  `jacobsthalSeq_add_jacobsthalLucasSeq` and `three_mul_jacobsthalSeq_add_jacobsthalLucasSeq`.
-/

public section

namespace Papers.arxiv_2512_07837

open LinearRecurrence

/-! ### Shifted Horadam recurrence and named scalar specializations -/

section Semiring

variable {R : Type*} [Semiring R]

/-- Index-addition law for `LinearRecurrence.horadam`: shifting `horadam a b p q` by `k` yields the
Horadam sequence with initial terms `(horadam a b p q k, horadam a b p q (k + 1))` and the same
recurrence coefficients `(p, q)`. -/
theorem horadam_add (a b p q : R) (n k : ℕ) :
    horadam a b p q (n + k) =
      horadam (horadam a b p q k) (horadam a b p q (k + 1)) p q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [Nat.add_comm 1 k, horadam_one]
  | more n ih0 ih1 =>
    rw [Nat.add_right_comm n 2 k, horadam_add_two, ← Nat.add_right_comm n 1 k, ih1, ih0,
      horadam_add_two]

/-- Explicit expansion of `horadam a b p q 2` over any semiring. -/
theorem horadam_two (a b p q : R) : horadam a b p q 2 = p * b + q * a := by
  simp

/-- Explicit expansion of `horadam a b p q 3` over any semiring. -/
theorem horadam_three (a b p q : R) :
    horadam a b p q 3 = p * (p * b + q * a) + q * b := by
  simp

private lemma eq_of_horadam_rec (p q : R) {u v : ℕ → R}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (hu : ∀ n, u (n + 2) = p * u (n + 1) + q * u n)
    (hv : ∀ n, v (n + 2) = p * v (n + 1) + q * v n) (n : ℕ) :
    u n = v n := by
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih0 ih1 => rw [hu n, hv n, ih0, ih1]

end Semiring

section NamedSequences

/-- The Fibonacci sequence `0, 1, 1, 2, 3, 5, 8, ...` in a semiring `R`, defined as
`horadam 0 1 1 1`. -/
def fibSeq (R : Type*) [Semiring R] (n : ℕ) : R := horadam 0 1 1 1 n

/-- Unfolding identity expressing `fibSeq R n` as `horadam 0 1 1 1 n`. -/
theorem fibSeq_def (R : Type*) [Semiring R] (n : ℕ) : fibSeq R n = horadam 0 1 1 1 n := by rfl

@[simp, grind =] theorem fibSeq_zero (R : Type*) [Semiring R] : fibSeq R 0 = 0 := by rfl
@[simp, grind =] theorem fibSeq_one (R : Type*) [Semiring R] : fibSeq R 1 = 1 := by rfl

@[simp, grind =]
theorem fibSeq_add_two (R : Type*) [Semiring R] (n : ℕ) :
    fibSeq R (n + 2) = fibSeq R (n + 1) + fibSeq R n := by simp [fibSeq_def]

/-- Functoriality of `fibSeq` under semiring homomorphisms. -/
theorem fibSeq_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    f (fibSeq R n) = fibSeq S n := by simp [fibSeq_def, horadam_map]

/-- In every semiring `R`, `fibSeq R n` coincides with `(Nat.fib n : R)`. -/
theorem fibSeq_eq_nat_fib (R : Type*) [Semiring R] (n : ℕ) :
    fibSeq R n = (Nat.fib n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [fibSeq_add_two, Nat.fib_add_two, ih0, ih1, Nat.cast_add, add_comm]

/-- The Lucas sequence `2, 1, 3, 4, 7, 11, 18, ...` in a semiring `R`, defined as
`horadam 2 1 1 1`. -/
def lucasSeq (R : Type*) [Semiring R] (n : ℕ) : R := horadam 2 1 1 1 n

/-- Unfolding identity expressing `lucasSeq R n` as `horadam 2 1 1 1 n`. -/
theorem lucasSeq_def (R : Type*) [Semiring R] (n : ℕ) : lucasSeq R n = horadam 2 1 1 1 n := by rfl

@[simp, grind =] theorem lucasSeq_zero (R : Type*) [Semiring R] : lucasSeq R 0 = 2 := by rfl
@[simp, grind =] theorem lucasSeq_one (R : Type*) [Semiring R] : lucasSeq R 1 = 1 := by rfl

@[simp, grind =]
theorem lucasSeq_add_two (R : Type*) [Semiring R] (n : ℕ) :
    lucasSeq R (n + 2) = lucasSeq R (n + 1) + lucasSeq R n := by simp [lucasSeq_def]

/-- Functoriality of `lucasSeq` under semiring homomorphisms. -/
theorem lucasSeq_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    f (lucasSeq R n) = lucasSeq S n := by simp [lucasSeq_def, horadam_map, map_ofNat]

/-- Evaluation `lucasSeq R 2 = 3`. -/
theorem lucasSeq_two (R : Type*) [Semiring R] : lucasSeq R 2 = 3 := by
  simp only [lucasSeq_add_two, zero_add, lucasSeq_one, lucasSeq_zero]; norm_num

/-- Evaluation `lucasSeq R 3 = 4`. -/
theorem lucasSeq_three (R : Type*) [Semiring R] : lucasSeq R 3 = 4 := by
  simp only [lucasSeq_add_two, lucasSeq_one, lucasSeq_zero]; norm_num

/-- In every semiring `R`, `lucasSeq R n` coincides with `(Nat.lucas n : R)`. -/
theorem lucasSeq_eq_nat_lucas (R : Type*) [Semiring R] (n : ℕ) :
    lucasSeq R n = (Nat.lucas n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lucasSeq_add_two, Nat.lucas_add_two, ih0, ih1, Nat.cast_add, add_comm]

/-- The Pell sequence `0, 1, 2, 5, 12, 29, 70, ...` in a semiring `R`, defined as
`horadam 0 1 2 1`. -/
def pellSeq (R : Type*) [Semiring R] (n : ℕ) : R := horadam 0 1 2 1 n

/-- Unfolding identity expressing `pellSeq R n` as `horadam 0 1 2 1 n`. -/
theorem pellSeq_def (R : Type*) [Semiring R] (n : ℕ) : pellSeq R n = horadam 0 1 2 1 n := by rfl

@[simp, grind =] theorem pellSeq_zero (R : Type*) [Semiring R] : pellSeq R 0 = 0 := by rfl
@[simp, grind =] theorem pellSeq_one (R : Type*) [Semiring R] : pellSeq R 1 = 1 := by rfl

@[simp, grind =]
theorem pellSeq_add_two (R : Type*) [Semiring R] (n : ℕ) :
    pellSeq R (n + 2) = 2 * pellSeq R (n + 1) + pellSeq R n := by simp [pellSeq_def]

/-- Functoriality of `pellSeq` under semiring homomorphisms. -/
theorem pellSeq_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    f (pellSeq R n) = pellSeq S n := by simp [pellSeq_def, horadam_map, map_ofNat]

/-- Evaluation `pellSeq R 2 = 2`. -/
theorem pellSeq_two (R : Type*) [Semiring R] : pellSeq R 2 = 2 := by simp
/-- Evaluation `pellSeq R 3 = 5`. -/
theorem pellSeq_three (R : Type*) [Semiring R] : pellSeq R 3 = 5 := by
  simp only [pellSeq_add_two, pellSeq_one, pellSeq_zero]; norm_num
/-- Evaluation `pellSeq R 4 = 12`. -/
theorem pellSeq_four (R : Type*) [Semiring R] : pellSeq R 4 = 12 := by
  simp only [pellSeq_add_two, pellSeq_one, pellSeq_zero]; norm_num
/-- Evaluation `pellSeq R 5 = 29`. -/
theorem pellSeq_five (R : Type*) [Semiring R] : pellSeq R 5 = 29 := by
  simp only [pellSeq_add_two, pellSeq_one, pellSeq_zero]; norm_num
/-- Evaluation `pellSeq R 6 = 70`. -/
theorem pellSeq_six (R : Type*) [Semiring R] : pellSeq R 6 = 70 := by
  simp only [pellSeq_add_two, pellSeq_one, pellSeq_zero]; norm_num

/-- In every semiring `R`, `pellSeq R n` coincides with `(Nat.pell n : R)`. -/
theorem pellSeq_eq_nat_pell (R : Type*) [Semiring R] (n : ℕ) :
    pellSeq R n = (Nat.pell n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [pellSeq_add_two, Nat.pell_add_two, ih0, ih1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

/-- The Pell--Lucas sequence `2, 1, 4, 9, 22, 53, 128, ...` with initial values `(2, 1)` and
recurrence parameters `(2, 1)`, defined as `horadam 2 1 2 1`. -/
def pellLucasSeq (R : Type*) [Semiring R] (n : ℕ) : R := horadam 2 1 2 1 n

/-- Unfolding identity expressing `pellLucasSeq R n` as `horadam 2 1 2 1 n`. -/
theorem pellLucasSeq_def (R : Type*) [Semiring R] (n : ℕ) :
    pellLucasSeq R n = horadam 2 1 2 1 n := by rfl

@[simp, grind =] theorem pellLucasSeq_zero (R : Type*) [Semiring R] : pellLucasSeq R 0 = 2 := by rfl
@[simp, grind =] theorem pellLucasSeq_one (R : Type*) [Semiring R] : pellLucasSeq R 1 = 1 := by rfl

@[simp, grind =]
theorem pellLucasSeq_add_two (R : Type*) [Semiring R] (n : ℕ) :
    pellLucasSeq R (n + 2) = 2 * pellLucasSeq R (n + 1) + pellLucasSeq R n := by
  simp [pellLucasSeq_def]

/-- Functoriality of `pellLucasSeq` under semiring homomorphisms. -/
theorem pellLucasSeq_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    f (pellLucasSeq R n) = pellLucasSeq S n := by simp [pellLucasSeq_def, horadam_map, map_ofNat]

/-- Evaluation `pellLucasSeq R 2 = 4`. -/
theorem pellLucasSeq_two (R : Type*) [Semiring R] : pellLucasSeq R 2 = 4 := by
  simp only [pellLucasSeq_add_two, zero_add, pellLucasSeq_one, pellLucasSeq_zero]; norm_num
/-- Evaluation `pellLucasSeq R 3 = 9`. -/
theorem pellLucasSeq_three (R : Type*) [Semiring R] : pellLucasSeq R 3 = 9 := by
  simp only [pellLucasSeq_add_two, pellLucasSeq_one, pellLucasSeq_zero]; norm_num
/-- Evaluation `pellLucasSeq R 4 = 22`. -/
theorem pellLucasSeq_four (R : Type*) [Semiring R] : pellLucasSeq R 4 = 22 := by
  simp only [pellLucasSeq_add_two, pellLucasSeq_one, pellLucasSeq_zero]; norm_num
/-- Evaluation `pellLucasSeq R 5 = 53`. -/
theorem pellLucasSeq_five (R : Type*) [Semiring R] : pellLucasSeq R 5 = 53 := by
  simp only [pellLucasSeq_add_two, pellLucasSeq_one, pellLucasSeq_zero]; norm_num
/-- Evaluation `pellLucasSeq R 6 = 128`. -/
theorem pellLucasSeq_six (R : Type*) [Semiring R] : pellLucasSeq R 6 = 128 := by
  simp only [pellLucasSeq_add_two, pellLucasSeq_one, pellLucasSeq_zero]; norm_num

/-- The modified Pell (half Pell--Lucas) sequence `1, 1, 3, 7, 17, 41, 99, ...` in a semiring `R`,
defined as `horadam 1 1 2 1`. -/
def modifiedPellSeq (R : Type*) [Semiring R] (n : ℕ) : R := horadam 1 1 2 1 n

/-- Unfolding identity expressing `modifiedPellSeq R n` as `horadam 1 1 2 1 n`. -/
theorem modifiedPellSeq_def (R : Type*) [Semiring R] (n : ℕ) :
    modifiedPellSeq R n = horadam 1 1 2 1 n := by rfl

@[simp, grind =]
theorem modifiedPellSeq_zero (R : Type*) [Semiring R] : modifiedPellSeq R 0 = 1 := by rfl

@[simp, grind =]
theorem modifiedPellSeq_one (R : Type*) [Semiring R] : modifiedPellSeq R 1 = 1 := by rfl

@[simp, grind =]
theorem modifiedPellSeq_add_two (R : Type*) [Semiring R] (n : ℕ) :
    modifiedPellSeq R (n + 2) = 2 * modifiedPellSeq R (n + 1) + modifiedPellSeq R n := by
  simp [modifiedPellSeq_def]

/-- Functoriality of `modifiedPellSeq` under semiring homomorphisms. -/
theorem modifiedPellSeq_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    f (modifiedPellSeq R n) = modifiedPellSeq S n := by
  simp [modifiedPellSeq_def, horadam_map, map_ofNat]

/-- Evaluation `modifiedPellSeq R 2 = 3`. -/
theorem modifiedPellSeq_two (R : Type*) [Semiring R] : modifiedPellSeq R 2 = 3 := by
  simp only [modifiedPellSeq_add_two, zero_add, modifiedPellSeq_one, modifiedPellSeq_zero]; norm_num

/-- Evaluation `modifiedPellSeq R 3 = 7`. -/
theorem modifiedPellSeq_three (R : Type*) [Semiring R] : modifiedPellSeq R 3 = 7 := by
  simp only [modifiedPellSeq_add_two, modifiedPellSeq_one, modifiedPellSeq_zero]; norm_num

/-- The classical companion Pell--Lucas sequence `2, 2, 6, 14, 34, 82, ...` in a semiring `R`,
defined as `horadam 2 2 2 1` (coinciding with `lucasV 2 (-1)` over commutative rings). -/
def pellCompanionSeq (R : Type*) [Semiring R] (n : ℕ) : R := horadam 2 2 2 1 n

/-- Unfolding identity expressing `pellCompanionSeq R n` as `horadam 2 2 2 1 n`. -/
theorem pellCompanionSeq_def (R : Type*) [Semiring R] (n : ℕ) :
    pellCompanionSeq R n = horadam 2 2 2 1 n := by rfl

@[simp, grind =]
theorem pellCompanionSeq_zero (R : Type*) [Semiring R] : pellCompanionSeq R 0 = 2 := by rfl

@[simp, grind =]
theorem pellCompanionSeq_one (R : Type*) [Semiring R] : pellCompanionSeq R 1 = 2 := by rfl

@[simp, grind =]
theorem pellCompanionSeq_add_two (R : Type*) [Semiring R] (n : ℕ) :
    pellCompanionSeq R (n + 2) = 2 * pellCompanionSeq R (n + 1) + pellCompanionSeq R n := by
  simp [pellCompanionSeq_def]

/-- Functoriality of `pellCompanionSeq` under semiring homomorphisms. -/
theorem pellCompanionSeq_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    f (pellCompanionSeq R n) = pellCompanionSeq S n := by
  simp [pellCompanionSeq_def, horadam_map, map_ofNat]

/-- Over a commutative ring, `pellCompanionSeq R` agrees with `lucasV 2 (-1)`. -/
theorem pellCompanionSeq_eq_lucasV (R : Type*) [CommRing R] (n : ℕ) :
    pellCompanionSeq R n = lucasV 2 (-1) n := by
  simpa [pellCompanionSeq_def] using horadam_two_eq_lucasV (2 : R) 1 n

/-- In every semiring `R`, `pellCompanionSeq R n` coincides with `(Nat.pellLucas n : R)`. -/
theorem pellCompanionSeq_eq_nat_pellLucas (R : Type*) [Semiring R] (n : ℕ) :
    pellCompanionSeq R n = (Nat.pellLucas n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [pellCompanionSeq_add_two, Nat.pellLucas_add_two, ih0, ih1, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]

/-- The Jacobsthal sequence `0, 1, 1, 3, 5, 11, 21, ...` in a semiring `R`, defined as
`horadam 0 1 1 2`. -/
def jacobsthalSeq (R : Type*) [Semiring R] (n : ℕ) : R := horadam 0 1 1 2 n

/-- Unfolding identity expressing `jacobsthalSeq R n` as `horadam 0 1 1 2 n`. -/
theorem jacobsthalSeq_def (R : Type*) [Semiring R] (n : ℕ) :
    jacobsthalSeq R n = horadam 0 1 1 2 n := by rfl

@[simp, grind =]
theorem jacobsthalSeq_zero (R : Type*) [Semiring R] : jacobsthalSeq R 0 = 0 := by rfl

@[simp, grind =]
theorem jacobsthalSeq_one (R : Type*) [Semiring R] : jacobsthalSeq R 1 = 1 := by rfl

@[simp, grind =]
theorem jacobsthalSeq_add_two (R : Type*) [Semiring R] (n : ℕ) :
    jacobsthalSeq R (n + 2) = jacobsthalSeq R (n + 1) + 2 * jacobsthalSeq R n := by
  simp [jacobsthalSeq_def]

/-- Functoriality of `jacobsthalSeq` under semiring homomorphisms. -/
theorem jacobsthalSeq_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    f (jacobsthalSeq R n) = jacobsthalSeq S n := by simp [jacobsthalSeq_def, horadam_map, map_ofNat]

/-- Evaluation `jacobsthalSeq R 2 = 1`. -/
theorem jacobsthalSeq_two (R : Type*) [Semiring R] : jacobsthalSeq R 2 = 1 := by simp
/-- Evaluation `jacobsthalSeq R 3 = 3`. -/
theorem jacobsthalSeq_three (R : Type*) [Semiring R] : jacobsthalSeq R 3 = 3 := by
  simp only [jacobsthalSeq_add_two, jacobsthalSeq_one, jacobsthalSeq_zero]; norm_num
/-- Evaluation `jacobsthalSeq R 4 = 5`. -/
theorem jacobsthalSeq_four (R : Type*) [Semiring R] : jacobsthalSeq R 4 = 5 := by
  simp only [jacobsthalSeq_add_two, jacobsthalSeq_one, jacobsthalSeq_zero]; norm_num
/-- Evaluation `jacobsthalSeq R 5 = 11`. -/
theorem jacobsthalSeq_five (R : Type*) [Semiring R] : jacobsthalSeq R 5 = 11 := by
  simp only [jacobsthalSeq_add_two, jacobsthalSeq_one, jacobsthalSeq_zero]; norm_num
/-- Evaluation `jacobsthalSeq R 6 = 21`. -/
theorem jacobsthalSeq_six (R : Type*) [Semiring R] : jacobsthalSeq R 6 = 21 := by
  simp only [jacobsthalSeq_add_two, jacobsthalSeq_one, jacobsthalSeq_zero]; norm_num

/-- In every semiring `R`, `jacobsthalSeq R n` coincides with `(Nat.jacobsthal n : R)`. -/
theorem jacobsthalSeq_eq_nat_jacobsthal (R : Type*) [Semiring R] (n : ℕ) :
    jacobsthalSeq R n = (Nat.jacobsthal n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [jacobsthalSeq_add_two, Nat.jacobsthal_add_two, ih0, ih1, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]

/-- The Jacobsthal--Lucas sequence `2, 1, 5, 7, 17, 31, 65, 127, ...` in a semiring `R`, defined as
`horadam 2 1 1 2`. -/
def jacobsthalLucasSeq (R : Type*) [Semiring R] (n : ℕ) : R := horadam 2 1 1 2 n

/-- Unfolding identity expressing `jacobsthalLucasSeq R n` as `horadam 2 1 1 2 n`. -/
theorem jacobsthalLucasSeq_def (R : Type*) [Semiring R] (n : ℕ) :
    jacobsthalLucasSeq R n = horadam 2 1 1 2 n := by rfl

@[simp, grind =]
theorem jacobsthalLucasSeq_zero (R : Type*) [Semiring R] : jacobsthalLucasSeq R 0 = 2 := by rfl

@[simp, grind =]
theorem jacobsthalLucasSeq_one (R : Type*) [Semiring R] : jacobsthalLucasSeq R 1 = 1 := by rfl

@[simp, grind =]
theorem jacobsthalLucasSeq_add_two (R : Type*) [Semiring R] (n : ℕ) :
    jacobsthalLucasSeq R (n + 2) =
      jacobsthalLucasSeq R (n + 1) + 2 * jacobsthalLucasSeq R n := by
  simp [jacobsthalLucasSeq_def]

/-- Functoriality of `jacobsthalLucasSeq` under semiring homomorphisms. -/
theorem jacobsthalLucasSeq_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    f (jacobsthalLucasSeq R n) = jacobsthalLucasSeq S n := by
  simp [jacobsthalLucasSeq_def, horadam_map, map_ofNat]

/-- Evaluation `jacobsthalLucasSeq R 2 = 5`. -/
theorem jacobsthalLucasSeq_two (R : Type*) [Semiring R] : jacobsthalLucasSeq R 2 = 5 := by
  simp only [jacobsthalLucasSeq_add_two, zero_add, jacobsthalLucasSeq_one, jacobsthalLucasSeq_zero]
  norm_num
/-- Evaluation `jacobsthalLucasSeq R 3 = 7`. -/
theorem jacobsthalLucasSeq_three (R : Type*) [Semiring R] : jacobsthalLucasSeq R 3 = 7 := by
  simp only [jacobsthalLucasSeq_add_two, jacobsthalLucasSeq_one, jacobsthalLucasSeq_zero]; norm_num
/-- Evaluation `jacobsthalLucasSeq R 4 = 17`. -/
theorem jacobsthalLucasSeq_four (R : Type*) [Semiring R] : jacobsthalLucasSeq R 4 = 17 := by
  simp only [jacobsthalLucasSeq_add_two, jacobsthalLucasSeq_one, jacobsthalLucasSeq_zero]; norm_num
/-- Evaluation `jacobsthalLucasSeq R 5 = 31`. -/
theorem jacobsthalLucasSeq_five (R : Type*) [Semiring R] : jacobsthalLucasSeq R 5 = 31 := by
  simp only [jacobsthalLucasSeq_add_two, jacobsthalLucasSeq_one, jacobsthalLucasSeq_zero]; norm_num
/-- Evaluation `jacobsthalLucasSeq R 6 = 65`. -/
theorem jacobsthalLucasSeq_six (R : Type*) [Semiring R] : jacobsthalLucasSeq R 6 = 65 := by
  simp only [jacobsthalLucasSeq_add_two, jacobsthalLucasSeq_one, jacobsthalLucasSeq_zero]; norm_num
/-- Evaluation `jacobsthalLucasSeq R 7 = 127`. -/
theorem jacobsthalLucasSeq_seven (R : Type*) [Semiring R] : jacobsthalLucasSeq R 7 = 127 := by
  simp only [jacobsthalLucasSeq_add_two, jacobsthalLucasSeq_one, jacobsthalLucasSeq_zero]; norm_num

/-- In every semiring `R`, `jacobsthalLucasSeq R n` coincides with
`(Nat.jacobsthalLucas n : R)`. -/
theorem jacobsthalLucasSeq_eq_nat_jacobsthalLucas (R : Type*) [Semiring R] (n : ℕ) :
    jacobsthalLucasSeq R n = (Nat.jacobsthalLucas n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [jacobsthalLucasSeq_add_two, Nat.jacobsthalLucas_add_two, ih0, ih1, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]

end NamedSequences

/-! ### Scalar linear and closed-form identities -/

section ScalarIdentities

/-- Over any semiring `R`, `2 * pellSeq R n + pellSeq R (n + 1) = pellLucasSeq R (n + 1)`. -/
theorem two_mul_pellSeq_add_pellSeq_succ (R : Type*) [Semiring R] (n : ℕ) :
    2 * pellSeq R n + pellSeq R (n + 1) = pellLucasSeq R (n + 1) := by
  refine eq_of_horadam_rec (2 : R) 1
    (u := fun k ↦ 2 * pellSeq R k + pellSeq R (k + 1)) (v := fun k ↦ pellLucasSeq R (k + 1))
    (by simp) (by rw [pellSeq_one, pellSeq_two, pellLucasSeq_two]; norm_num) ?_ ?_ n
  · intro k; simp only [pellSeq_add_two, two_mul, one_mul]; abel
  · intro k; simpa only [one_mul] using pellLucasSeq_add_two R (k + 1)

/-- Over any commutative ring `R`,
`2 * pellSeq R (n + 1) - 3 * pellSeq R n = pellLucasSeq R n`. -/
theorem two_mul_pellSeq_succ_sub_three_mul_pellSeq (R : Type*) [CommRing R] (n : ℕ) :
    2 * pellSeq R (n + 1) - 3 * pellSeq R n = pellLucasSeq R n := by
  refine eq_of_horadam_rec (2 : R) 1
    (u := fun k ↦ 2 * pellSeq R (k + 1) - 3 * pellSeq R k) (v := pellLucasSeq R)
    (by simp) (by rw [pellSeq_two, pellSeq_one, pellLucasSeq_one]; norm_num) ?_ ?_ n
  · intro k; simp only [pellSeq_add_two]; ring
  · intro k; simpa only [one_mul] using pellLucasSeq_add_two R k

/-- Over any semiring `R`, `pellSeq R n + pellSeq R (n + 1) = modifiedPellSeq R (n + 1)`. -/
theorem pellSeq_add_pellSeq_succ (R : Type*) [Semiring R] (n : ℕ) :
    pellSeq R n + pellSeq R (n + 1) = modifiedPellSeq R (n + 1) := by
  refine eq_of_horadam_rec (2 : R) 1
    (u := fun k ↦ pellSeq R k + pellSeq R (k + 1)) (v := fun k ↦ modifiedPellSeq R (k + 1))
    (by simp) (by rw [pellSeq_one, pellSeq_two, modifiedPellSeq_two]; norm_num) ?_ ?_ n
  · intro k; simp only [pellSeq_add_two, two_mul, one_mul]; abel
  · intro k; simpa only [one_mul] using modifiedPellSeq_add_two R (k + 1)

/-- Over any commutative ring `R`, `pellSeq R (n + 1) - pellSeq R n = modifiedPellSeq R n`. -/
theorem pellSeq_succ_sub_pellSeq (R : Type*) [CommRing R] (n : ℕ) :
    pellSeq R (n + 1) - pellSeq R n = modifiedPellSeq R n := by
  cases n with
  | zero => simp
  | succ m => rw [pellSeq_add_two, ← pellSeq_add_pellSeq_succ]; ring

/-- Over any semiring `R` and `1 ≤ n`,
`pellSeq R (n - 1) + pellSeq R (n + 1) = pellCompanionSeq R n`. -/
theorem pellSeq_pred_add_pellSeq_succ (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    pellSeq R (n - 1) + pellSeq R (n + 1) = pellCompanionSeq R n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.add_sub_cancel]
  refine eq_of_horadam_rec (2 : R) 1
    (u := fun k ↦ pellSeq R k + pellSeq R (k + 2)) (v := fun k ↦ pellCompanionSeq R (k + 1))
    (by rw [pellSeq_zero, zero_add, pellSeq_two, pellCompanionSeq_one])
    (by rw [pellSeq_one, pellSeq_three, pellCompanionSeq_def, horadam_two]; norm_num) ?_ ?_ m
  · intro k; simp only [pellSeq_add_two, two_mul, one_mul]; abel
  · intro k; simpa only [one_mul] using pellCompanionSeq_add_two R (k + 1)

/-- Over any semiring `R`, `pellCompanionSeq R n = 2 * modifiedPellSeq R n`. -/
theorem pellCompanionSeq_eq_two_mul_modifiedPellSeq (R : Type*) [Semiring R] (n : ℕ) :
    pellCompanionSeq R n = 2 * modifiedPellSeq R n := by
  refine eq_of_horadam_rec (2 : R) 1
    (u := pellCompanionSeq R) (v := fun k ↦ 2 * modifiedPellSeq R k)
    (by rw [pellCompanionSeq_zero, modifiedPellSeq_zero, mul_one])
    (by rw [pellCompanionSeq_one, modifiedPellSeq_one, mul_one]) ?_ ?_ n
  · intro k; simpa only [one_mul] using pellCompanionSeq_add_two R k
  · intro k; simp only [modifiedPellSeq_add_two, two_mul, one_mul]; abel

/-- Over any semiring `R`, `2 * pellSeq R n + modifiedPellSeq R n = modifiedPellSeq R (n + 1)`. -/
theorem two_mul_pellSeq_add_modifiedPellSeq (R : Type*) [Semiring R] (n : ℕ) :
    2 * pellSeq R n + modifiedPellSeq R n = modifiedPellSeq R (n + 1) := by
  refine eq_of_horadam_rec (2 : R) 1
    (u := fun k ↦ 2 * pellSeq R k + modifiedPellSeq R k) (v := fun k ↦ modifiedPellSeq R (k + 1))
    (by simp) (by rw [pellSeq_one, modifiedPellSeq_one, modifiedPellSeq_two]; norm_num) ?_ ?_ n
  · intro k; simp only [pellSeq_add_two, modifiedPellSeq_add_two, two_mul, one_mul]; abel
  · intro k; simpa only [one_mul] using modifiedPellSeq_add_two R (k + 1)

/-- Closed-form identity `3 * jacobsthalSeq R n = 2 ^ n - (-1 : R) ^ n` over any commutative
ring `R`. -/
theorem three_mul_jacobsthalSeq (R : Type*) [CommRing R] (n : ℕ) :
    3 * jacobsthalSeq R n = 2 ^ n - (-1 : R) ^ n := by
  have h := sub_mul_horadam_eq (0 : R) 1 2 (-1) n
  have h1 : (2 : R) - (-1) = 3 := by norm_num
  have h2 : (2 : R) + (-1) = 1 := by norm_num
  have h3 : -((2 : R) * (-1)) = 2 := by norm_num
  rw [h1, h2, h3, ← jacobsthalSeq_def] at h
  linear_combination h

/-- Closed-form identity `jacobsthalLucasSeq R n = 2 ^ n + (-1 : R) ^ n` over any commutative
ring `R`. -/
theorem jacobsthalLucasSeq_eq_pow_add (R : Type*) [CommRing R] (n : ℕ) :
    jacobsthalLucasSeq R n = 2 ^ n + (-1 : R) ^ n := by
  rw [jacobsthalLucasSeq_def, horadam_two_eq_lucasV]
  have h := lucasV_eq_add_pow (2 : R) (-1) n
  have h1 : (2 : R) + (-1) = 1 := by norm_num
  have h2 : (2 : R) * (-1) = -2 := by norm_num
  rwa [h1, h2] at h

/-- Over any semiring `R`,
`jacobsthalSeq R n + jacobsthalLucasSeq R n = 2 * jacobsthalSeq R (n + 1)`. -/
theorem jacobsthalSeq_add_jacobsthalLucasSeq (R : Type*) [Semiring R] (n : ℕ) :
    jacobsthalSeq R n + jacobsthalLucasSeq R n = 2 * jacobsthalSeq R (n + 1) := by
  refine eq_of_horadam_rec (1 : R) 2
    (u := fun k ↦ jacobsthalSeq R k + jacobsthalLucasSeq R k)
    (v := fun k ↦ 2 * jacobsthalSeq R (k + 1))
    (by simp)
    (by rw [jacobsthalSeq_one, jacobsthalLucasSeq_one, jacobsthalSeq_two]; norm_num) ?_ ?_ n
  · intro k
    simp only [jacobsthalSeq_add_two, jacobsthalLucasSeq_add_two, two_mul, one_mul]
    abel
  · intro k
    simp only [jacobsthalSeq_add_two, two_mul, one_mul]
    abel

/-- Over any semiring `R`,
`3 * jacobsthalSeq R n + jacobsthalLucasSeq R n = 2 ^ (n + 1)`. -/
theorem three_mul_jacobsthalSeq_add_jacobsthalLucasSeq (R : Type*) [Semiring R] (n : ℕ) :
    3 * jacobsthalSeq R n + jacobsthalLucasSeq R n = 2 ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [jacobsthalSeq_one, jacobsthalLucasSeq_one]
    norm_num
  | more n ih0 ih1 =>
    have h3 : (3 : R) = 2 + 1 := by norm_num
    have hstep :
        3 * jacobsthalSeq R (n + 2) + jacobsthalLucasSeq R (n + 2) =
          (3 * jacobsthalSeq R (n + 1) + jacobsthalLucasSeq R (n + 1)) +
            2 * (3 * jacobsthalSeq R n + jacobsthalLucasSeq R n) := by
      simp only [jacobsthalSeq_add_two, jacobsthalLucasSeq_add_two, h3, add_mul, two_mul, one_mul]
      abel
    rw [hstep, ih1, ih0, ← pow_succ', ← two_mul, ← pow_succ']

/-- Over any semiring `R` and `1 ≤ n`,
`jacobsthalLucasSeq R (n + 1) + 2 * jacobsthalLucasSeq R (n - 1) = 9 * jacobsthalSeq R n`. -/
theorem jacobsthalLucasSeq_succ_add_two_mul_pred (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    jacobsthalLucasSeq R (n + 1) + 2 * jacobsthalLucasSeq R (n - 1) = 9 * jacobsthalSeq R n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.add_sub_cancel]
  refine eq_of_horadam_rec (1 : R) 2
    (u := fun k ↦ jacobsthalLucasSeq R (k + 2) + 2 * jacobsthalLucasSeq R k)
    (v := fun k ↦ 9 * jacobsthalSeq R (k + 1))
    (by
      rw [jacobsthalLucasSeq_two, jacobsthalLucasSeq_zero, jacobsthalSeq_one]
      norm_num)
    (by
      rw [jacobsthalLucasSeq_three, jacobsthalLucasSeq_one, jacobsthalSeq_two]
      norm_num) ?_ ?_ m
  · intro k
    simp only [jacobsthalLucasSeq_add_two, two_mul, one_mul]
    abel
  · intro k
    have h92 : (9 : R) * (2 * jacobsthalSeq R (k + 1)) =
        2 * (9 * jacobsthalSeq R (k + 1)) := by
      rw [← mul_assoc, ← mul_assoc]
      norm_num
    rw [jacobsthalSeq_add_two R (k + 1), mul_add, one_mul, h92]

end ScalarIdentities

end Papers.arxiv_2512_07837

end
