module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Azim Shaikh, Amitabha Tripathi, "On
   the Frobenius Problem for Some Generalized Fibonacci Subsequences -- II", arXiv:2507.00495
   (arXiv:2507.00495v1), https://arxiv.org/abs/2507.00495v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import PaperLib.NumberTheory.NumericalSemigroup.Apery
public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Preliminaries for Generalized Fibonacci Subsequence Semigroups

This module develops the foundational results from Sections 1 and 2 (together with the parity-safe
ratio inequality from Section 3) of Shaikh and Tripathi, *On the Frobenius Problem for Some
Generalized Fibonacci Subsequences -- II* (`arXiv:2507.00495v1`), under standard Lean axioms.

It introduces the generalized Fibonacci sequence `genFib a b` (`V_1 = a`, `V_2 = b`,
`V_{n+2} = V_{n+1} + V_n` for `n ≥ 1`), specializes Selmer's Apéry-set Frobenius and genus
formulas and the two-generator formulas, proves the Fibonacci–Fibonacci and repaired
Fibonacci–Lucas product inequalities, establishes the linear/determinant/summation identities
connecting `genFib`, `Nat.fib`, and `Nat.lucas` (making explicit the paper's standing hypothesis
that the step `d ≥ 2` is even where used), and derives the strict monotonicity of even-stepped
Fibonacci ratios.

## Main declarations

- `Papers.arxiv_2507_00495.genFib`, `genFib_def`, `genFib_add_two`, `genFib_one_one`,
  `genFib_one_three`, `genFib_pos`, `genFib_lt_succ`, `genFib_strictMonoOn`, `genFib_lt_add_even`:
  generalized Fibonacci sequences and their basic positivity and monotonicity properties.
- `apery_frobenius_eq`, `apery_genus_eq`, `pair_aperySet`, `pair_frobenius`,
  `pair_numericalFrobenius`, `pair_genus`, `pair_genus_rat`: Apéry-set Frobenius and genus
  formulas and two-generator formulas.
- `fib_sq_sub_mul`, `lucas_sq_sub_mul`, `fib_mul_fib_gt_lt`, `fib_mul_fib_two`,
  `fib_mul_fib_one`, `fib_mul_lucas_eq`, `fib_mul_lucas_ge_three`, `fib_mul_lucas_two`,
  `fib_mul_lucas_one`: Fibonacci–Lucas determinant and product inequalities.
- `genFib_add`, `fib_dvd_fib_mul`, `fib_mul_genFib_sub`, `fib_mul_genFib_sub_particular`,
  `fib_d_mul_genFib_add_eq`, `fib_d_mul_genFib_add_eq_nat`, `fib_mul_eq_lucas_mul_sub`,
  `fib_mul_sub_lucas_sub_one`, `fib_mul_div_fib_mul_eq`, `fib_mul_eq_sum_lucas`,
  `fib_mul_eq_sum_lucas_two`, `lucas_sub_two_mul_sum_fib`, `lucas_sub_two_mul_sum_genFib_int`,
  `lucas_sub_two_mul_sum_genFib`, `lucas_sub_two_mul_sum_genFib_one`: generalized Fibonacci and
  even-stepped Fibonacci/Lucas identities.
- `inc_ratio_nat`, `inc_ratio`, `inc_ratio_le`, `two_mul_fib_mul_lt`,
  `fib_even_mul_div_strictMono`, `fib_even_mul_div_lt`, `two_mul_fib_even_mul_div_lt`:
  ratio and growth inequalities for `Nat.fib (k * d)`.

## Source correspondence

Specification file: `Ryan.tex` (`arXiv:2507.00495v1`).

- Section 1:
  - `\label{prelims}` — `apery_frobenius_eq`, `apery_genus_eq`.
  - `\eqref{e(S)=2}` — `pair_aperySet`, `toFinset_pair_aperySet`, `pair_frobenius`,
    `pair_numericalFrobenius`, `pair_genus`, `pair_genus_rat`.
- Section 2:
  - `\eqref{gen_def}` — `genFib`, `genFib_def`, `genFib_zero`, `genFib_one`, `genFib_two`,
    `genFib_add_three`, `genFib_add_two`, `genFib_one_one`, `genFib_one_three`, `genFib_pos`,
    `genFib_lt_succ`, `genFib_strictMonoOn`, `genFib_lt_add_even`.
  - `\eqref{FL_identities}` — `fib_sq_sub_mul`, `lucas_sq_sub_mul`.
  - `\label{prod_ineq}`(i) — `fib_mul_fib_gt_lt`, `fib_mul_fib_two`, `fib_mul_fib_one`.
  - `\label{prod_ineq}`(ii) — `fib_mul_lucas_eq`, `fib_mul_lucas_ge_three`, `fib_mul_lucas_two`,
    `fib_mul_lucas_one`.
  - `\label{F_identity}`(i) — `genFib_add`, `fib_dvd_fib_mul`.
  - `\label{F_identity}`(ii) — `fib_mul_genFib_sub`, `fib_mul_genFib_sub_particular`,
    `fib_d_mul_genFib_add_eq`, `fib_d_mul_genFib_add_eq_nat`, `genFib_add_mul_eq_div`.
  - `\label{F_identity}`(iii) — `fib_mul_eq_lucas_mul_sub`, `fib_mul_sub_lucas_sub_one`,
    `fib_mul_sub_lucas_sub_one_int`.
  - `\label{F_identity}`(iv) — `fib_mul_div_fib_mul_eq`, `fib_two_mul_div_fib`,
    `two_mul_fib_mul_lt`, `fib_even_mul_div_strictMono`, `fib_even_mul_div_lt`,
    `two_mul_fib_even_mul_div_lt`.
  - `\label{F_identity}`(v) — `fib_mul_eq_sum_lucas`, `fib_mul_eq_sum_lucas_two`,
    `lucas_sub_two_mul_sum_fib`.
  - `\label{F_identity}`(vi) — `genFib_add_mul_eq_lucas_mul_sub`,
    `lucas_sub_two_mul_sum_genFib_int`, `lucas_sub_two_mul_sum_genFib`,
    `lucas_sub_two_mul_sum_genFib_add`, `lucas_sub_two_mul_sum_genFib_one`,
    `lucas_sub_two_mul_sum_genFib_one_int`.
- Section 3:
  - `\eqref{inc_ratio}` — `inc_ratio_nat`, `inc_ratio`, `inc_ratio_le`.

## Formalization Notes

* In `Ryan.tex` (`arXiv:2507.00495v1`, Lemma `\ref{prod_ineq}`(ii),
  lines 169–170), the bound `F_{m+n-1} < F_m L_n < F_{m+n}` for `m ≥ n ≥ 3` does not hold
  unconditionally: from `F_m L_n = F_{m+n} + (-1)^n F_{m-n}` (`fib_mul_lucas_eq`), equality
  `F_n L_n = F_{2n}` holds whenever `m = n` (witnessed by `m = n = 3`: `F_3 L_3 = 8 = F_6`,
  `prod_ineq_part_ii_counterexample_eq`), and `F_{m+n} < F_m L_n < F_{m+n+1}` holds whenever
  `m > n` and `n` is even (witnessed by `m = 5, n = 4`: `F_5 L_4 = 35 > 34 = F_9`,
  `prod_ineq_part_ii_counterexample_even`). The strict bound `F_{m+n-1} < F_m L_n < F_{m+n}`
  holds when `m > n ≥ 3` and `n` is odd (`fib_mul_lucas_ge_three`).
-/

@[expose] public section

namespace Papers.arxiv_2507_00495

section GeneralizedFibonacci

/-- The generalized Fibonacci sequence `(V_n)_{n ≥ 1}` with `V_1 = a`, `V_2 = b`, and
`V_{n+2} = V_{n+1} + V_n` for `n ≥ 1` (extended by `V_0 = 0`). -/
def genFib (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => a
  | 2 => b
  | n + 3 => genFib a b (n + 2) + genFib a b (n + 1)

/-- Explicit pattern-matching characterization of `genFib`. -/
theorem genFib_def (a b n : ℕ) :
    genFib a b n = match n with
      | 0 => 0
      | 1 => a
      | 2 => b
      | k + 3 => genFib a b (k + 2) + genFib a b (k + 1) := by
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ j => rfl

/-- Base value `genFib a b 0 = 0`. -/
@[simp, grind =]
theorem genFib_zero (a b : ℕ) : genFib a b 0 = 0 := rfl

/-- Base value `genFib a b 1 = a`. -/
@[simp, grind =]
theorem genFib_one (a b : ℕ) : genFib a b 1 = a := rfl

/-- Base value `genFib a b 2 = b`. -/
@[simp, grind =]
theorem genFib_two (a b : ℕ) : genFib a b 2 = b := rfl

/-- Step recurrence `genFib a b (n + 3) = genFib a b (n + 2) + genFib a b (n + 1)`. -/
@[grind =]
theorem genFib_add_three (a b n : ℕ) :
    genFib a b (n + 3) = genFib a b (n + 2) + genFib a b (n + 1) := rfl

/-- Generalized Fibonacci recurrence for all indices `1 ≤ n`:
`genFib a b (n + 2) = genFib a b (n + 1) + genFib a b n`. -/
theorem genFib_add_two {a b n : ℕ} (hn : 1 ≤ n) :
    genFib a b (n + 2) = genFib a b (n + 1) + genFib a b n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- With initial values `(1, 1)`, `genFib 1 1` coincides with `Nat.fib` on all of `ℕ`. -/
@[simp, grind =]
theorem genFib_one_one (n : ℕ) : genFib 1 1 n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih0 ih1 =>
    rcases n with _ | k
    · rfl
    · rw [show k + 1 + 2 = k + 3 from rfl, genFib_add_three, ih1, ih0]
      conv_rhs => rw [show k + 3 = (k + 1) + 2 from rfl, Nat.fib_add_two]
      omega

/-- With initial values `(1, 3)`, `genFib 1 3` agrees with `Nat.lucas` for all `1 ≤ n`. -/
theorem genFib_one_three {n : ℕ} (hn : 1 ≤ n) : genFib 1 3 n = Nat.lucas n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k using Nat.twoStepInduction with
  | zero => simp [Nat.lucas_one]
  | one =>
    rw [show 1 + 1 = 2 from rfl, genFib_two, Nat.lucas_two]
  | more k ih0 ih1 =>
    rw [show k + 2 + 1 = k + 3 from rfl, genFib_add_three, ih1, ih0,
      show k + 1 + 1 = k + 2 from rfl, Nat.lucas_add_two (k + 1)]
    ring

/-- Positivity of `genFib a b n` for `0 < a`, `0 < b`, and `1 ≤ n`. -/
theorem genFib_pos {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ n) :
    0 < genFib a b n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k using Nat.twoStepInduction with
  | zero => simpa using ha
  | one => simpa using hb
  | more k _ _ =>
    rw [show k + 2 + 1 = k + 3 from rfl, genFib_add_three]
    omega

/-- Strict one-step growth `genFib a b n < genFib a b (n + 1)` for `2 ≤ n`. -/
theorem genFib_lt_succ {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 2 ≤ n) :
    genFib a b n < genFib a b (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpos : 0 < genFib a b (k + 1) := genFib_pos ha hb (by omega)
  rw [show k + 2 + 1 = k + 3 from rfl, genFib_add_three]
  omega

/-- Strict monotonicity of `genFib a b` on `Set.Ici 2`. -/
theorem genFib_strictMonoOn {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (genFib a b) (Set.Ici 2) := by
  have hmono : StrictMono (fun k ↦ genFib a b (k + 2)) :=
    strictMono_nat_of_lt_succ fun k ↦ genFib_lt_succ ha hb (by omega)
  intro m hm n hn hmn
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact hmono (by omega)

/-- Non-strict comparison for `genFib a b` on `Set.Ici 2`. -/
theorem genFib_le_of_le {a b m n : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : 2 ≤ m) (hmn : m ≤ n) :
    genFib a b m ≤ genFib a b n :=
  (genFib_strictMonoOn ha hb).monotoneOn hm (le_trans hm hmn) hmn

/-- Strict comparison `genFib a b n < genFib a b (n + d)` for `1 ≤ n` and `2 ≤ d`
(including `n = 1` where `V_1 = a < a + b = V_3 ≤ V_{1 + d}`). -/
theorem genFib_lt_add_even {a b n d : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ n)
    (hd : 2 ≤ d) :
    genFib a b n < genFib a b (n + d) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h13 : genFib a b 1 < genFib a b 3 := by
      rw [genFib_one, genFib_add_two (by decide), genFib_two, genFib_one]
      omega
    have h3d : genFib a b 3 ≤ genFib a b (1 + d) :=
      genFib_le_of_le ha hb (by decide) (by omega)
    exact lt_of_lt_of_le h13 h3d
  · exact genFib_strictMonoOn ha hb (by simp [Set.mem_Ici]; omega)
      (by simp [Set.mem_Ici]; omega) (by omega)

end GeneralizedFibonacci

section SemigroupPreliminaries

/-- Selmer's Apéry-set formula for the Frobenius number of a numerical semigroup `S` with respect
to any positive element `a ∈ S`. -/
theorem apery_frobenius_eq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {a : ℕ}
    (ha : a ∈ S) (ha_pos : 0 < a) :
    S.numericalFrobenius =
      (((hS.finite_aperySet a).toFinset.max'
          ⟨0, by simp [AddSubmonoid.zero_mem_aperySet S ha_pos]⟩ : ℕ) : ℤ) - a :=
  AddSubmonoid.numericalFrobenius_eq_max'_aperySet_sub hS ha ha_pos

/-- Selmer's Apéry-set formula for the genus of a numerical semigroup `S` with respect to any
positive element `a ∈ S`. -/
theorem apery_genus_eq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {a : ℕ}
    (ha : a ∈ S) (ha_pos : 0 < a) :
    (S.numericalGenus : ℚ) =
      (∑ n ∈ (hS.finite_aperySet a).toFinset, (n : ℚ)) / (a : ℚ) - ((a : ℚ) - 1) / 2 :=
  AddSubmonoid.numericalGenus_cast_rat_eq hS ha ha_pos

/-- The Apéry set of `⟨a, b⟩` with respect to `a` is `{b * x | 0 ≤ x < a}` when `a.Coprime b`. -/
theorem pair_aperySet {a b : ℕ} (hab : a.Coprime b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).aperySet a = (fun x ↦ b * x) '' Set.Iio a := by
  rw [AddSubmonoid.aperySet_closure_pair hab]
  ext n
  simp only [Set.mem_image]
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, mul_comm _ _⟩

/-- Finset form of `pair_aperySet` for coprime `a, b`. -/
theorem toFinset_pair_aperySet {a b : ℕ} (hab : a.Coprime b) :
    (((AddSubmonoid.isNumericalSemigroup_closure_pair_iff a b).mpr hab).finite_aperySet
        a).toFinset = (Finset.range a).image (fun x ↦ b * x) := by
  ext n
  simp [pair_aperySet hab]

/-- Sylvester's Frobenius number formula for two coprime generators `1 < a` and `1 < b`. -/
theorem pair_frobenius {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hab : a.Coprime b) :
    FrobeniusNumber (a * b - a - b) {a, b} :=
  frobeniusNumber_pair hab ha hb

/-- Integer-valued Frobenius number formula for `⟨a, b⟩` when `1 < a`, `1 < b`, and
`a.Coprime b`. -/
theorem pair_numericalFrobenius {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hab : a.Coprime b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius = (a : ℤ) * b - a - b := by
  have hfn := frobeniusNumber_iff.mp (pair_frobenius ha hb hab)
  have hle : a + b ≤ a * b := Nat.add_le_mul ha hb
  have hle' : a ≤ a * b := by omega
  have hcast : ((a * b - a - b : ℕ) : ℤ) = (a : ℤ) * b - a - b := by
    rw [Nat.sub_sub]
    zify [hle]
    ring
  rw [← hcast]
  exact (AddSubmonoid.numericalFrobenius_eq_natCast_iff _ _).mpr hfn

/-- Sylvester's genus formula for `⟨a, b⟩` in `ℕ`. -/
theorem pair_genus {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hab : a.Coprime b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus = (a - 1) * (b - 1) / 2 :=
  AddSubmonoid.numericalGenus_closure_pair (by omega) (by omega) hab

/-- Rational Sylvester genus formula for `⟨a, b⟩`. -/
theorem pair_genus_rat {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hab : a.Coprime b) :
    ((AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus : ℚ) =
      ((a : ℚ) - 1) * ((b : ℚ) - 1) / 2 := by
  have h := pair_genus ha hb hab
  have hle : 2 ∣ (a - 1) * (b - 1) := by
    rcases Nat.even_or_odd (a - 1) with ⟨k, hk⟩ | ha_odd
    · exact ⟨k * (b - 1), by rw [hk]; ring⟩
    · have ha_even : Even a := by
        obtain ⟨k, hk⟩ := ha_odd
        refine ⟨k + 1, ?_⟩
        omega
      have hb_odd : Odd b := by
        by_contra hb_not
        rw [Nat.not_odd_iff_even] at hb_not
        have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd ha_even.two_dvd hb_not.two_dvd
        rw [hab.gcd_eq_one] at h2
        omega
      obtain ⟨k, hk⟩ := hb_odd
      refine ⟨(a - 1) * k, ?_⟩
      have hbk : b - 1 = 2 * k := by omega
      rw [hbk]
      ring
  have hmul : 2 * (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus = (a - 1) * (b - 1) := by
    rw [h]
    exact Nat.mul_div_cancel' hle
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hmulq : (2 : ℚ) * ((AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus : ℚ) =
      ((a : ℚ) - 1) * ((b : ℚ) - 1) := by
    have := congrArg (Nat.cast (R := ℚ)) hmul
    push_cast [ha1, hb1] at this
    exact this
  linarith

end SemigroupPreliminaries

section FibonacciLucasProducts

/-- Cassini's identity in signed form: `F_n^2 - F_{n+1} F_{n-1} = (-1)^(n-1)` for `1 ≤ n`. -/
theorem fib_sq_sub_mul {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib n : ℤ) ^ 2 - (Nat.fib (n + 1) : ℤ) * Nat.fib (n - 1) = (-1 : ℤ) ^ (n - 1) := by
  have h := Nat.fib_add_one_mul_fib_sub_one_sub_sq hn
  have hpow : (-1 : ℤ) ^ n = -(-1 : ℤ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  linarith

/-- Lucas Cassini identity: `L_n^2 - L_{n+1} L_{n-1} = (-1)^n * 5` for `1 ≤ n`. -/
theorem lucas_sq_sub_mul {n : ℕ} (hn : 1 ≤ n) :
    (Nat.lucas n : ℤ) ^ 2 - (Nat.lucas (n + 1) : ℤ) * Nat.lucas (n - 1) =
      (-1 : ℤ) ^ n * 5 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    rw [show 0 + 1 = 1 from rfl, show 1 + 1 = 2 from rfl, show 1 - 1 = 0 from rfl,
      Nat.lucas_one, Nat.lucas_two, Nat.lucas_zero]
    norm_num
  | succ k ih =>
    have hL1 : (Nat.lucas (k + 2) : ℤ) = Nat.lucas k + Nat.lucas (k + 1) := by
      exact_mod_cast Nat.lucas_add_two k
    have hL2 : (Nat.lucas (k + 3) : ℤ) = Nat.lucas (k + 1) + Nat.lucas (k + 2) := by
      exact_mod_cast Nat.lucas_add_two (k + 1)
    have ih' : (Nat.lucas (k + 1) : ℤ) ^ 2 - (Nat.lucas (k + 2) : ℤ) * Nat.lucas k =
        (-1 : ℤ) ^ (k + 1) * 5 := by
      simpa using ih
    rw [show k + 1 + 1 = k + 2 from rfl, show k + 2 + 1 = k + 3 from rfl,
      show k + 2 - 1 = k + 1 from rfl, show (-1 : ℤ) ^ (k + 2) * 5 = -((-1 : ℤ) ^ (k + 1) * 5)
        by rw [pow_succ]; ring, ← ih']
    linear_combination (Nat.lucas (k + 2) : ℤ) * hL1 - (Nat.lucas (k + 1) : ℤ) * hL2

/-- Product bounds for `F_m * F_n` when `3 ≤ n ≤ m`: `F_{m + n - 2} < F_m * F_n < F_{m + n - 1}`.
-/
theorem fib_mul_fib_gt_lt {m n : ℕ} (hmn : n ≤ m) (hn : 3 ≤ n) :
    Nat.fib (m + n - 2) < Nat.fib m * Nat.fib n ∧
      Nat.fib m * Nat.fib n < Nat.fib (m + n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k using Nat.twoStepInduction with
  | zero =>
    have hm2 : 2 ≤ m - 1 := by omega
    have hlt : Nat.fib (m - 1) < Nat.fib m := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using Nat.fib_lt_fib_succ hm2
    have hpos : 0 < Nat.fib (m - 1) := Nat.fib_pos.mpr (by omega)
    have hf1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
      rw [show m + 1 = (m - 1) + 2 by omega, Nat.fib_add_two,
        show m - 1 + 1 = m by omega]
    have hf2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := by
      rw [Nat.fib_add_two, add_comm]
    have hf3 : Nat.fib 3 = 2 := by decide
    rw [show m + (0 + 3) - 2 = m + 1 by omega, show m + (0 + 3) - 1 = m + 2 by omega,
      zero_add, hf3]
    omega
  | one =>
    have hm2 : 2 ≤ m - 1 := by omega
    have hlt : Nat.fib (m - 1) < Nat.fib m := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using Nat.fib_lt_fib_succ hm2
    have hpos : 0 < Nat.fib (m - 1) := Nat.fib_pos.mpr (by omega)
    have hf1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
      rw [show m + 1 = (m - 1) + 2 by omega, Nat.fib_add_two,
        show m - 1 + 1 = m by omega]
    have hf2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := by
      rw [Nat.fib_add_two, add_comm]
    have hf3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have hf4 : Nat.fib 4 = 3 := by decide
    rw [show m + (1 + 3) - 2 = m + 2 by omega, show m + (1 + 3) - 1 = m + 3 by omega, hf4]
    omega
  | more k ih0 ih1 =>
    obtain ⟨hlt0, hgt0⟩ := ih0 (by omega)
    obtain ⟨hlt1, hgt1⟩ := ih1 (by omega)
    have hf_lo : Nat.fib (m + (k + 2 + 3) - 2) =
        Nat.fib (m + (k + 3) - 2) + Nat.fib (m + (k + 1 + 3) - 2) := by
      rw [show m + (k + 2 + 3) - 2 = (m + k + 1) + 2 by omega,
        show m + (k + 3) - 2 = m + k + 1 by omega,
        show m + (k + 1 + 3) - 2 = m + k + 2 by omega, Nat.fib_add_two]
    have hf_hi : Nat.fib (m + (k + 2 + 3) - 1) =
        Nat.fib (m + (k + 3) - 1) + Nat.fib (m + (k + 1 + 3) - 1) := by
      rw [show m + (k + 2 + 3) - 1 = (m + k + 2) + 2 by omega,
        show m + (k + 3) - 1 = m + k + 2 by omega,
        show m + (k + 1 + 3) - 1 = m + k + 3 by omega, Nat.fib_add_two]
    have hf_mid : Nat.fib (k + 2 + 3) = Nat.fib (k + 3) + Nat.fib (k + 1 + 3) := by
      rw [show k + 2 + 3 = (k + 3) + 2 by omega, show k + 1 + 3 = k + 4 from rfl,
        Nat.fib_add_two]
    rw [hf_lo, hf_hi, hf_mid, mul_add]
    omega

/-- Product identity and strict upper bound for `F_m * F_2` when `2 ≤ m`. -/
theorem fib_mul_fib_two {m : ℕ} (hm : 2 ≤ m) :
    Nat.fib (m + 2 - 2) = Nat.fib m * Nat.fib 2 ∧
      Nat.fib m * Nat.fib 2 < Nat.fib (m + 2 - 1) := by
  refine ⟨by simp, ?_⟩
  simpa using Nat.fib_lt_fib_succ hm

/-- Product characterization for `F_m * F_1` when `1 ≤ m`. -/
theorem fib_mul_fib_one (m : ℕ) (hm : 1 ≤ m) :
    (Nat.fib (m + 1 - 2) = Nat.fib m * Nat.fib 1 ↔ m = 2) ∧
      Nat.fib m * Nat.fib 1 = Nat.fib (m + 1 - 1) := by
  refine ⟨?_, by simp⟩
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · rcases eq_or_lt_of_le (by omega : 2 ≤ m) with rfl | hm3
    · simp
    · have hlt : Nat.fib (m - 1) < Nat.fib m := by
        simpa [Nat.sub_add_cancel hm] using Nat.fib_lt_fib_succ (by omega : 2 ≤ m - 1)
      have hne : Nat.fib (m + 1 - 2) ≠ Nat.fib m * Nat.fib 1 := by
        rw [Nat.fib_one, mul_one, show m + 1 - 2 = m - 1 by omega]
        exact hlt.ne
      exact ⟨fun h ↦ absurd h hne, fun h ↦ by omega⟩

/-- Exact product identity in `ℤ` for `n ≤ m`:
`F_m * L_n = F_{m + n} + (-1)^n * F_{m - n}`. -/
theorem fib_mul_lucas_eq {m n : ℕ} (hmn : n ≤ m) :
    (Nat.fib m : ℤ) * Nat.lucas n =
      Nat.fib (m + n) + (-1 : ℤ) ^ n * Nat.fib (m - n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.lucas_zero, Nat.cast_ofNat, add_zero, pow_zero, one_mul, tsub_zero]
    ring
  | one =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmn
    have hf : (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
      exact_mod_cast Nat.fib_add_two (n := k)
    simp only [Nat.lucas_one, Nat.cast_one, mul_one, pow_one, neg_one_mul,
      show k + 1 + 1 = k + 2 from rfl, show k + 1 - 1 = k from rfl]
    linarith
  | more n ih0 ih1 =>
    have hL : (Nat.lucas (n + 2) : ℤ) = Nat.lucas n + Nat.lucas (n + 1) := by
      exact_mod_cast Nat.lucas_add_two n
    have hf_add : (Nat.fib (m + (n + 2)) : ℤ) = Nat.fib (m + n) + Nat.fib (m + n + 1) := by
      rw [show m + (n + 2) = (m + n) + 2 by omega]
      exact_mod_cast Nat.fib_add_two (n := m + n)
    have hf_sub : (Nat.fib (m - n) : ℤ) =
        Nat.fib (m - (n + 2)) + Nat.fib (m - (n + 1)) := by
      rw [show m - n = (m - (n + 2)) + 2 by omega, show m - (n + 1) = (m - (n + 2)) + 1 by omega]
      exact_mod_cast Nat.fib_add_two (n := m - (n + 2))
    have h0 := ih0 (by omega)
    have h1 := ih1 (by omega)
    rw [show m + (n + 1) = m + n + 1 by omega] at h1
    rw [hL, mul_add, h0, h1, hf_add]
    rw [show (-1 : ℤ) ^ (n + 1) = -(-1 : ℤ) ^ n by rw [pow_succ]; ring]
    rw [show (-1 : ℤ) ^ (n + 2) = (-1 : ℤ) ^ n by rw [pow_add]; ring]
    rw [hf_sub]
    ring

/-- Sharp product bounds for `F_m * L_n` when `3 ≤ n ≤ m`:
* `F_{m + n - 1} < F_m * L_n`;
* if `m = n`, then `F_m * L_n = F_{m + n}`;
* if `n < m` and `n` is odd, then `F_m * L_n < F_{m + n}`;
* if `n < m` and `n` is even, then `F_{m + n} < F_m * L_n < F_{m + n + 1}`. -/
theorem fib_mul_lucas_ge_three {m n : ℕ} (hmn : n ≤ m) (hn : 3 ≤ n) :
    Nat.fib (m + n - 1) < Nat.fib m * Nat.lucas n ∧
      (m = n → Nat.fib m * Nat.lucas n = Nat.fib (m + n)) ∧
      (n < m → Odd n → Nat.fib m * Nat.lucas n < Nat.fib (m + n)) ∧
      (n < m → Even n →
        Nat.fib (m + n) < Nat.fib m * Nat.lucas n ∧
          Nat.fib m * Nat.lucas n < Nat.fib (m + n + 1)) := by
  have heq := fib_mul_lucas_eq hmn
  have h1 : Nat.fib (m + n - 1) < Nat.fib m * Nat.lucas n := by
    have hlt_mn : Nat.fib (m + n - 1) < Nat.fib (m + n) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ m + n)] using
        Nat.fib_lt_fib_succ (by omega : 2 ≤ m + n - 1)
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp only [Nat.sub_self, Nat.fib_zero, Nat.cast_zero, mul_zero, add_zero] at heq
      have hmul : Nat.fib n * Nat.lucas n = Nat.fib (n + n) := by exact_mod_cast heq
      rw [hmul]
      exact hlt_mn
    · rcases Nat.even_or_odd n with hn_even | hn_odd
      · rw [hn_even.neg_one_pow, one_mul] at heq
        have hmul : Nat.fib m * Nat.lucas n = Nat.fib (m + n) + Nat.fib (m - n) := by
          exact_mod_cast heq
        omega
      · rw [hn_odd.neg_one_pow, neg_one_mul] at heq
        have hmul : Nat.fib m * Nat.lucas n + Nat.fib (m - n) = Nat.fib (m + n) := by
          zify
          linarith
        have hf_sub : Nat.fib (m + n) = Nat.fib (m + n - 2) + Nat.fib (m + n - 1) := by
          conv_lhs => rw [show m + n = (m + n - 2) + 2 by omega]
          rw [Nat.fib_add_two, show m + n - 2 + 1 = m + n - 1 by omega]
        have hlt_sub : Nat.fib (m - n) < Nat.fib (m + n - 2) := by
          rcases lt_or_ge (m - n) 2 with h2 | h2
          · have hle1 : Nat.fib (m - n) ≤ 1 := by
              interval_cases m - n <;> decide
            have hge2 : 2 ≤ Nat.fib (m + n - 2) := by
              have h3 : 3 ≤ m + n - 2 := by omega
              exact (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono h3
            omega
          · exact Nat.fib_strictMonoOn h2 (by simp [Set.mem_Ici]; omega) (by omega)
        omega
  refine ⟨h1, ?_, ?_, ?_⟩
  · rintro rfl
    simp only [Nat.sub_self, Nat.fib_zero, Nat.cast_zero, mul_zero, add_zero] at heq
    exact_mod_cast heq
  · intro hlt hn_odd
    rw [hn_odd.neg_one_pow, neg_one_mul] at heq
    have hpos : 0 < Nat.fib (m - n) := Nat.fib_pos.mpr (by omega)
    have hmul : Nat.fib m * Nat.lucas n + Nat.fib (m - n) = Nat.fib (m + n) := by
      zify
      linarith
    omega
  · intro hlt hn_even
    rw [hn_even.neg_one_pow, one_mul] at heq
    have hmul : Nat.fib m * Nat.lucas n = Nat.fib (m + n) + Nat.fib (m - n) := by
      exact_mod_cast heq
    have hpos : 0 < Nat.fib (m - n) := Nat.fib_pos.mpr (by omega)
    have hadd : Nat.fib (m + n + 1) = Nat.fib (m + n - 1) + Nat.fib (m + n) := by
      conv_lhs => rw [show m + n + 1 = (m + n - 1) + 2 by omega]
      rw [Nat.fib_add_two, show m + n - 1 + 1 = m + n by omega]
    have hlt_sub : Nat.fib (m - n) < Nat.fib (m + n - 1) := by
      rcases lt_or_ge (m - n) 2 with h2 | h2
      · have hle1 : Nat.fib (m - n) ≤ 1 := by
          interval_cases m - n <;> decide
        have hge2 : 2 ≤ Nat.fib (m + n - 1) := by
          have h3 : 3 ≤ m + n - 1 := by omega
          exact (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono h3
        omega
      · exact Nat.fib_strictMonoOn h2 (by simp [Set.mem_Ici]; omega) (by omega)
    omega

/-- Counterexample showing `F_m * L_n < F_{m + n}` fails for `m = n = 3` (`F_3 * L_3 = 8 = F_6`). -/
theorem prod_ineq_part_ii_counterexample_eq :
    3 ≤ 3 ∧ ¬ Nat.fib 3 * Nat.lucas 3 < Nat.fib (3 + 3) := by
  have hF3 : Nat.fib 3 = 2 := by decide
  have hF6 : Nat.fib (3 + 3) = 8 := by decide
  have hL3 : Nat.lucas 3 = 4 := by
    rw [show 3 = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
  rw [hF3, hF6, hL3]
  omega

/-- Counterexample showing `F_m * L_n < F_{m + n}` fails for `m = 5, n = 4`
(`F_5 * L_4 = 35 > 34 = F_9`). -/
theorem prod_ineq_part_ii_counterexample_even :
    4 ≤ 5 ∧ 3 ≤ 4 ∧ ¬ Nat.fib 5 * Nat.lucas 4 < Nat.fib (5 + 4) := by
  have hF5 : Nat.fib 5 = 5 := by decide
  have hF9 : Nat.fib (5 + 4) = 34 := by decide
  have hL3 : Nat.lucas 3 = 4 := by
    rw [show 3 = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
  have hL4 : Nat.lucas 4 = 7 := by
    rw [show 4 = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two, hL3]
  rw [hF5, hF9, hL4]
  omega

/-- Sharp product bounds for `F_m * L_2` when `2 ≤ m`. -/
theorem fib_mul_lucas_two {m : ℕ} (hm : 2 ≤ m) :
    Nat.fib (m + 2) ≤ Nat.fib m * Nat.lucas 2 ∧
      Nat.fib m * Nat.lucas 2 < Nat.fib (m + 2 + 1) ∧
      (Nat.fib m * Nat.lucas 2 = Nat.fib (m + 2) ↔ m = 2) := by
  have heq := fib_mul_lucas_eq hm
  simp only [show (-1 : ℤ) ^ 2 = 1 from by norm_num, one_mul] at heq
  have hmul : Nat.fib m * Nat.lucas 2 = Nat.fib (m + 2) + Nat.fib (m - 2) := by
    exact_mod_cast heq
  have hf3 : Nat.fib (m + 2 + 1) = Nat.fib (m + 1) + Nat.fib (m + 2) := by
    rw [show m + 2 + 1 = (m + 1) + 2 by omega, Nat.fib_add_two,
      show m + 1 + 1 = m + 2 from rfl]
  have hlt_sub : Nat.fib (m - 2) < Nat.fib (m + 1) := by
    rcases lt_or_ge (m - 2) 2 with h2 | h2
    · have hle1 : Nat.fib (m - 2) ≤ 1 := by
        interval_cases m - 2 <;> decide
      have hge2 : 2 ≤ Nat.fib (m + 1) :=
        (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono (by omega)
      omega
    · exact Nat.fib_strictMonoOn h2 (by simp [Set.mem_Ici]; omega) (by omega)
  refine ⟨by omega, by omega, ?_⟩
  rw [hmul, Nat.add_eq_left, Nat.fib_eq_zero]
  omega

/-- Product characterization for `F_m * L_1` when `1 ≤ m`. -/
theorem fib_mul_lucas_one {m : ℕ} (hm : 1 ≤ m) :
    Nat.fib m * Nat.lucas 1 = Nat.fib (m + 1 - 1) ∧
      (Nat.fib m * Nat.lucas 1 = Nat.fib (m + 1) ↔ m = 1) := by
  refine ⟨by simp, ?_⟩
  rw [Nat.lucas_one, mul_one]
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have hlt : Nat.fib m < Nat.fib (m + 1) := Nat.fib_lt_fib_succ hm2
    exact ⟨fun h ↦ absurd h hlt.ne, fun h ↦ by omega⟩

end FibonacciLucasProducts

section Identities

private lemma three_le_lucas_of_two_le {d : ℕ} (hd : 2 ≤ d) : 3 ≤ Nat.lucas d := by
  have h := Nat.lucas_strictMonoOn.monotoneOn (by simp : (2 : ℕ) ∈ Set.Ici 1)
    (by simp [Set.mem_Ici]; omega : d ∈ Set.Ici 1) hd
  rwa [Nat.lucas_two] at h

/-- Addition law for generalized Fibonacci sequences: for `1 ≤ m` and `1 ≤ n`,
`V_{m + n} = F_{n - 1} * V_m + F_n * V_{m + 1}`. -/
theorem genFib_add {a b m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    genFib a b (m + n) = Nat.fib (n - 1) * genFib a b m + Nat.fib n * genFib a b (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  rw [show k + 1 - 1 = k from rfl]
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show m + (1 + 1) = m + 2 by omega, genFib_add_two hm, Nat.fib_one, Nat.fib_two, one_mul,
      one_mul, add_comm]
  | more k ih0 ih1 =>
    have hf1 : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have hf2 : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 1 + 1) := by
      rw [show k + 2 + 1 = (k + 1) + 2 from rfl, Nat.fib_add_two]
    rw [show m + (k + 2 + 1) = (m + k + 1) + 2 by omega, genFib_add_two (by omega),
      show m + k + 1 + 1 = m + (k + 1 + 1) by omega, show m + k + 1 = m + (k + 1) by omega,
      ih0, ih1, hf2, hf1]
    ring

/-- Divisibility property `F_n ∣ F_{k * n}` for all `n, k : ℕ`. -/
theorem fib_dvd_fib_mul (n k : ℕ) : Nat.fib n ∣ Nat.fib (k * n) :=
  Nat.fib_dvd n (k * n) (dvd_mul_left n k)

private lemma fib_mul_genFib_sub_aux {a b m n d : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (Nat.fib n : ℤ) * genFib a b (m + n + d) -
      (Nat.fib (n + d) : ℤ) * genFib a b (m + n) =
      (-1 : ℤ) ^ (n - 1) * Nat.fib d * genFib a b m := by
  have h1 : (genFib a b (m + n + d) : ℤ) =
      Nat.fib (n + d - 1) * genFib a b m + Nat.fib (n + d) * genFib a b (m + 1) := by
    rw [show m + n + d = m + (n + d) by omega]
    exact_mod_cast genFib_add hm (by omega : 1 ≤ n + d)
  have h2 : (genFib a b (m + n) : ℤ) =
      Nat.fib (n - 1) * genFib a b m + Nat.fib n * genFib a b (m + 1) := by
    exact_mod_cast genFib_add hm hn
  have hdoc := Nat.fib_mul_fib_succ_sub (m := n + d - 1) (n := n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, show n + d - 1 + 1 = n + d by omega,
    show n + d - 1 - (n - 1) = d by omega] at hdoc
  rw [h1, h2]
  linear_combination (genFib a b m : ℤ) * hdoc

/-- Cross-determinant identity for generalized Fibonacci sequences (`1 ≤ m, n` and any `d : ℕ`):
`F_n * V_{m + n + d} - F_{n + d} * V_{m + n} = (-1)^(n - 1) * F_d * V_m`. -/
theorem fib_mul_genFib_sub {a b m n d : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (Nat.fib n : ℤ) * genFib a b (m + n + d) -
      (Nat.fib (n + d) : ℤ) * genFib a b (m + n) =
      (-1 : ℤ) ^ (n - 1) * Nat.fib d * genFib a b m :=
  fib_mul_genFib_sub_aux hm hn

/-- Particular case (`1 ≤ k`, `1 ≤ n`, `1 ≤ d`):
`F_d * V_{n + k * d} - F_{k * d} * V_{n + d} = (-1)^(d - 1) * F_{(k - 1) * d} * V_n`. -/
theorem fib_mul_genFib_sub_particular {a b n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (Nat.fib d : ℤ) * genFib a b (n + k * d) -
      (Nat.fib (k * d) : ℤ) * genFib a b (n + d) =
      (-1 : ℤ) ^ (d - 1) * Nat.fib ((k - 1) * d) * genFib a b n := by
  have h := fib_mul_genFib_sub_aux (a := a) (b := b) (m := n) (n := d) (d := (k - 1) * d) hn hd
  have h1 : n + d + (k - 1) * d = n + k * d := by
    calc n + d + (k - 1) * d = n + (1 + (k - 1)) * d := by ring
      _ = n + k * d := by rw [Nat.add_sub_of_le hk]
  have h2 : d + (k - 1) * d = k * d := by
    calc d + (k - 1) * d = (1 + (k - 1)) * d := by ring
      _ = k * d := by rw [Nat.add_sub_of_le hk]
  rwa [h1, h2] at h

/-- Even-`d` `ℤ` corollary of `fib_mul_genFib_sub_particular`:
`F_d * V_{n + k * d} = F_{k * d} * V_{n + d} - F_{(k - 1) * d} * V_n`. -/
theorem fib_d_mul_genFib_add_eq {a b n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hd : 2 ≤ d) (hd_even : Even d) :
    (Nat.fib d : ℤ) * genFib a b (n + k * d) =
      (Nat.fib (k * d) : ℤ) * genFib a b (n + d) -
        (Nat.fib ((k - 1) * d) : ℤ) * genFib a b n := by
  have h := fib_mul_genFib_sub_particular (a := a) (b := b) hn hk (by omega : 1 ≤ d)
  have hd_odd : Odd (d - 1) := by
    obtain ⟨m, hm⟩ := hd_even
    refine ⟨m - 1, ?_⟩
    omega
  rw [hd_odd.neg_one_pow, neg_one_mul] at h
  linarith

/-- Even-`d` `ℕ` corollary:
`F_d * V_{n + k * d} + F_{(k - 1) * d} * V_n = F_{k * d} * V_{n + d}`. -/
theorem fib_d_mul_genFib_add_eq_nat {a b n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hd : 2 ≤ d) (hd_even : Even d) :
    Nat.fib d * genFib a b (n + k * d) + Nat.fib ((k - 1) * d) * genFib a b n =
      Nat.fib (k * d) * genFib a b (n + d) := by
  have h := fib_d_mul_genFib_add_eq (a := a) (b := b) hn hk hd hd_even
  zify
  linarith

/-- Divisibility-quotient form of `fib_d_mul_genFib_add_eq` in `ℤ`:
`V_{n + k * d} = (F_{k * d} / F_d) * V_{n + d} - (F_{(k - 1) * d} / F_d) * V_n`. -/
theorem genFib_add_mul_eq_div {a b n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hd : 2 ≤ d) (hd_even : Even d) :
    (genFib a b (n + k * d) : ℤ) =
      ((Nat.fib (k * d) / Nat.fib d : ℕ) : ℤ) * genFib a b (n + d) -
        ((Nat.fib ((k - 1) * d) / Nat.fib d : ℕ) : ℤ) * genFib a b n := by
  have hfd_pos : 0 < Nat.fib d := Nat.fib_pos.mpr (by omega)
  have hfd_ne : (Nat.fib d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hfd_pos.ne'
  apply mul_left_cancel₀ hfd_ne
  have h1 : Nat.fib d * (Nat.fib (k * d) / Nat.fib d) = Nat.fib (k * d) :=
    Nat.mul_div_cancel' (fib_dvd_fib_mul d k)
  have h2 : Nat.fib d * (Nat.fib ((k - 1) * d) / Nat.fib d) = Nat.fib ((k - 1) * d) :=
    Nat.mul_div_cancel' (fib_dvd_fib_mul d (k - 1))
  have h1z : (Nat.fib d : ℤ) * (Nat.fib (k * d) / Nat.fib d : ℕ) = Nat.fib (k * d) := by
    exact_mod_cast h1
  have h2z : (Nat.fib d : ℤ) * (Nat.fib ((k - 1) * d) / Nat.fib d : ℕ) =
      Nat.fib ((k - 1) * d) := by
    exact_mod_cast h2
  calc
    (Nat.fib d : ℤ) * genFib a b (n + k * d)
      = (Nat.fib (k * d) : ℤ) * genFib a b (n + d) -
          (Nat.fib ((k - 1) * d) : ℤ) * genFib a b n :=
        fib_d_mul_genFib_add_eq hn hk hd hd_even
    _ = (Nat.fib d : ℤ) * (((Nat.fib (k * d) / Nat.fib d : ℕ) : ℤ) * genFib a b (n + d) -
          ((Nat.fib ((k - 1) * d) / Nat.fib d : ℕ) : ℤ) * genFib a b n) := by
        linear_combination (genFib a b (n + d) : ℤ) * (-h1z) + (genFib a b n : ℤ) * h2z

/-- Even-`d` Lucas recurrence for `F_{k * d}` (`2 ≤ k`):
`F_{k * d} + F_{(k - 2) * d} = L_d * F_{(k - 1) * d}`. -/
theorem fib_mul_eq_lucas_mul_sub {d k : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 2 ≤ k) :
    Nat.fib (k * d) + Nat.fib ((k - 2) * d) = Nat.lucas d * Nat.fib ((k - 1) * d) := by
  have h := fib_d_mul_genFib_add_eq_nat (a := 1) (b := 1) (n := d) (k := k - 1) (d := d)
    (by omega) (by omega) hd hd_even
  simp only [genFib_one_one] at h
  have hk1 : d + (k - 1) * d = k * d := by
    calc d + (k - 1) * d = (1 + (k - 1)) * d := by ring
      _ = k * d := by rw [Nat.add_sub_of_le (by omega : 1 ≤ k)]
  have hk2 : k - 1 - 1 = k - 2 := by omega
  have hf2d : Nat.fib (d + d) = Nat.fib d * Nat.lucas d := by
    rw [← two_mul]
    exact Nat.fib_two_mul_eq_fib_mul_lucas d
  rw [hk1, hk2, hf2d] at h
  have hfd_pos : 0 < Nat.fib d := Nat.fib_pos.mpr (by omega)
  apply Nat.eq_of_mul_eq_mul_left hfd_pos
  linarith

/-- Even-`d` subtraction form of `fib_mul_eq_lucas_mul_sub` (`2 ≤ k`):
`F_{k * d} - (L_d - 1) * F_{(k - 1) * d} = F_{(k - 1) * d} - F_{(k - 2) * d}`. -/
theorem fib_mul_sub_lucas_sub_one {d k : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 2 ≤ k) :
    Nat.fib (k * d) - (Nat.lucas d - 1) * Nat.fib ((k - 1) * d) =
      Nat.fib ((k - 1) * d) - Nat.fib ((k - 2) * d) := by
  have h := fib_mul_eq_lucas_mul_sub hd hd_even hk
  have hL : 1 ≤ Nat.lucas d := Nat.one_le_lucas d
  have hle : Nat.fib ((k - 2) * d) ≤ Nat.fib ((k - 1) * d) :=
    Nat.fib_mono (Nat.mul_le_mul_right d (by omega))
  have hmul : Nat.lucas d * Nat.fib ((k - 1) * d) =
      (Nat.lucas d - 1) * Nat.fib ((k - 1) * d) + Nat.fib ((k - 1) * d) := by
    conv_lhs => rw [← Nat.sub_add_cancel hL, add_mul, one_mul]
  omega

/-- Signed `ℤ` form of `fib_mul_sub_lucas_sub_one` (`2 ≤ k`). -/
theorem fib_mul_sub_lucas_sub_one_int {d k : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 2 ≤ k) :
    (Nat.fib (k * d) : ℤ) - ((Nat.lucas d : ℤ) - 1) * Nat.fib ((k - 1) * d) =
      Nat.fib ((k - 1) * d) - Nat.fib ((k - 2) * d) := by
  have h := fib_mul_eq_lucas_mul_sub hd hd_even hk
  zify at h
  linarith

/-- Floor quotient formula for consecutive even-stepped Fibonacci numbers (`3 ≤ k`, even `d ≥ 2`):
`F_{k * d} / F_{(k - 1) * d} = L_d - 1`. -/
theorem fib_mul_div_fib_mul_eq {d k : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 3 ≤ k) :
    Nat.fib (k * d) / Nat.fib ((k - 1) * d) = Nat.lucas d - 1 := by
  have heq := fib_mul_eq_lucas_mul_sub hd hd_even (by omega : 2 ≤ k)
  have hL : 1 ≤ Nat.lucas d := Nat.one_le_lucas d
  have hmul : Nat.lucas d * Nat.fib ((k - 1) * d) =
      Nat.fib ((k - 1) * d) * (Nat.lucas d - 1) + Nat.fib ((k - 1) * d) := by
    conv_lhs => rw [← Nat.sub_add_cancel hL, add_mul, one_mul, mul_comm (Nat.lucas d - 1)]
  have h2le1 : 2 ≤ (k - 2) * d := le_trans hd (Nat.le_mul_of_pos_left d (by omega))
  have h2le2 : 2 ≤ (k - 1) * d := le_trans hd (Nat.le_mul_of_pos_left d (by omega))
  have hlt_idx : (k - 2) * d < (k - 1) * d := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hlt : Nat.fib ((k - 2) * d) < Nat.fib ((k - 1) * d) :=
    Nat.fib_strictMonoOn h2le1 h2le2 hlt_idx
  have hdecomp : Nat.fib (k * d) =
      (Nat.fib ((k - 1) * d) - Nat.fib ((k - 2) * d)) +
        Nat.fib ((k - 1) * d) * (Nat.lucas d - 1) := by
    rw [hmul] at heq
    omega
  have hpos : 0 < Nat.fib ((k - 2) * d) :=
    Nat.fib_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hrem_lt : Nat.fib ((k - 1) * d) - Nat.fib ((k - 2) * d) < Nat.fib ((k - 1) * d) := by
    omega
  rw [hdecomp, Nat.add_mul_div_left _ _ (Nat.fib_pos.mpr (Nat.mul_pos (by omega) (by omega))),
    Nat.div_eq_of_lt hrem_lt, zero_add]

/-- Base quotient formula `F_{2 * d} / F_d = L_d` for `1 ≤ d`. -/
theorem fib_two_mul_div_fib {d : ℕ} (hd : 1 ≤ d) :
    Nat.fib (2 * d) / Nat.fib d = Nat.lucas d := by
  rw [Nat.fib_two_mul_eq_fib_mul_lucas, Nat.mul_div_cancel_left _ (Nat.fib_pos.mpr hd)]

/-- Strict doubling inequality `2 * F_{(k - 1) * d} < F_{k * d}` for `2 ≤ k` and even `d ≥ 2`. -/
theorem two_mul_fib_mul_lt {d k : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 2 ≤ k) :
    2 * Nat.fib ((k - 1) * d) < Nat.fib (k * d) := by
  have hL3 : 3 ≤ Nat.lucas d := three_le_lucas_of_two_le hd
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [show 2 - 1 = 1 from rfl, one_mul, Nat.fib_two_mul_eq_fib_mul_lucas]
    have hfd : 0 < Nat.fib d := Nat.fib_pos.mpr (by omega)
    nlinarith
  · have heq := fib_mul_eq_lucas_mul_sub hd hd_even hk
    have h2le1 : 2 ≤ (k - 2) * d := le_trans hd (Nat.le_mul_of_pos_left d (by omega))
    have h2le2 : 2 ≤ (k - 1) * d := le_trans hd (Nat.le_mul_of_pos_left d (by omega))
    have hlt_idx : (k - 2) * d < (k - 1) * d := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hlt : Nat.fib ((k - 2) * d) < Nat.fib ((k - 1) * d) :=
      Nat.fib_strictMonoOn h2le1 h2le2 hlt_idx
    have hge : 3 * Nat.fib ((k - 1) * d) ≤ Nat.lucas d * Nat.fib ((k - 1) * d) :=
      Nat.mul_le_mul_right _ hL3
    omega

/-- Strict monotonicity of `k ↦ F_{k * d} / F_d` on `ℕ` for `2 ≤ d`. -/
theorem fib_even_mul_div_strictMono {d : ℕ} (hd : 2 ≤ d) :
    StrictMono (fun k ↦ Nat.fib (k * d) / Nat.fib d) := by
  intro k₁ k₂ hk
  have hfd_pos : 0 < Nat.fib d := Nat.fib_pos.mpr (by omega)
  have h1 : Nat.fib d * (Nat.fib (k₁ * d) / Nat.fib d) = Nat.fib (k₁ * d) :=
    Nat.mul_div_cancel' (fib_dvd_fib_mul d k₁)
  have h2 : Nat.fib d * (Nat.fib (k₂ * d) / Nat.fib d) = Nat.fib (k₂ * d) :=
    Nat.mul_div_cancel' (fib_dvd_fib_mul d k₂)
  have hfib_lt : Nat.fib (k₁ * d) < Nat.fib (k₂ * d) := by
    rcases Nat.eq_zero_or_pos k₁ with rfl | hk1_pos
    · simp only [zero_mul, Nat.fib_zero]
      exact Nat.fib_pos.mpr (Nat.mul_pos (by omega) (by omega))
    · have h2le1 : 2 ≤ k₁ * d := le_trans hd (Nat.le_mul_of_pos_left d hk1_pos)
      have h2le2 : 2 ≤ k₂ * d := le_trans hd (Nat.le_mul_of_pos_left d (by omega))
      have hlt_idx : k₁ * d < k₂ * d := Nat.mul_lt_mul_of_pos_right hk (by omega)
      exact Nat.fib_strictMonoOn h2le1 h2le2 hlt_idx
  nlinarith

/-- Strict inequality form of `fib_even_mul_div_strictMono`. -/
theorem fib_even_mul_div_lt {d k₁ k₂ : ℕ} (hd : 2 ≤ d) (hk : k₁ < k₂) :
    Nat.fib (k₁ * d) / Nat.fib d < Nat.fib (k₂ * d) / Nat.fib d :=
  fib_even_mul_div_strictMono hd hk

/-- Strict doubling inequality for quotients: `2 * (F_{k * d} / F_d) < F_{(k + 1) * d} / F_d`
for `1 ≤ k` and even `d ≥ 2`. -/
theorem two_mul_fib_even_mul_div_lt {d k : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 1 ≤ k) :
    2 * (Nat.fib (k * d) / Nat.fib d) < Nat.fib ((k + 1) * d) / Nat.fib d := by
  have hfd_pos : 0 < Nat.fib d := Nat.fib_pos.mpr (by omega)
  have h1 : Nat.fib d * (Nat.fib (k * d) / Nat.fib d) = Nat.fib (k * d) :=
    Nat.mul_div_cancel' (fib_dvd_fib_mul d k)
  have h2 : Nat.fib d * (Nat.fib ((k + 1) * d) / Nat.fib d) = Nat.fib ((k + 1) * d) :=
    Nat.mul_div_cancel' (fib_dvd_fib_mul d (k + 1))
  have hmul : 2 * Nat.fib (k * d) < Nat.fib ((k + 1) * d) := by
    simpa [Nat.add_sub_cancel] using two_mul_fib_mul_lt hd hd_even (by omega : 2 ≤ k + 1)
  nlinarith

/-- Summation identity for even-stepped Fibonacci numbers (`2 ≤ t ≤ k - 1`, even `d ≥ 2`):
`F_{k * d} + F_{(t - 2) * d} = (L_d - 1) F_{(k - 1) * d} + (L_d - 2) ∑_{i=t}^{k-2} F_{i * d}
  + (L_d - 1) F_{(t - 1) * d}`. -/
theorem fib_mul_eq_sum_lucas {d k t : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    (ht : 2 ≤ t) (htk : t ≤ k - 1) :
    Nat.fib (k * d) + Nat.fib ((t - 2) * d) =
      (Nat.lucas d - 1) * Nat.fib ((k - 1) * d) +
        (Nat.lucas d - 2) * (∑ i ∈ Finset.Icc t (k - 2), Nat.fib (i * d)) +
        (Nat.lucas d - 1) * Nat.fib ((t - 1) * d) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' htk
  have hk_eq : k = m + (t + 1) := by omega
  subst hk_eq
  clear htk hm
  have hL : 2 ≤ Nat.lucas d := le_trans (by decide : 2 ≤ 3) (three_le_lucas_of_two_le hd)
  have hL1 : 1 ≤ Nat.lucas d := Nat.one_le_lucas d
  induction m with
  | zero =>
    rw [zero_add]
    have hIcc : Finset.Icc t (t + 1 - 2) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, mul_zero, add_zero, show t + 1 - 1 = t from rfl]
    have h1 := fib_mul_eq_lucas_mul_sub hd hd_even (by omega : 2 ≤ t + 1)
    have h2 := fib_mul_eq_lucas_mul_sub hd hd_even ht
    rw [show t + 1 - 2 = t - 1 from rfl, show t + 1 - 1 = t from rfl] at h1
    zify [hL, hL1] at h1 h2 ⊢
    linarith
  | succ m ih =>
    have hIcc : Finset.Icc t (m + 1 + (t + 1) - 2) =
        insert (m + (t + 1) - 1) (Finset.Icc t (m + (t + 1) - 2)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + (t + 1) - 1 ∉ Finset.Icc t (m + (t + 1) - 2) := by
      simp only [Finset.mem_Icc, not_and, not_le]
      intro _
      omega
    rw [hIcc, Finset.sum_insert hnot, show m + 1 + (t + 1) - 1 = m + (t + 1) by omega]
    have hrec := fib_mul_eq_lucas_mul_sub hd hd_even (k := m + 1 + (t + 1)) (by omega)
    rw [show m + 1 + (t + 1) - 2 = m + (t + 1) - 1 by omega,
      show m + 1 + (t + 1) - 1 = m + (t + 1) by omega] at hrec
    zify [hL, hL1] at ih hrec ⊢
    linarith

/-- Particular case `t = 2` (`3 ≤ k`, even `d ≥ 2`):
`F_{k * d} = (L_d - 1) F_{(k - 1) * d} + (L_d - 2) ∑_{i=2}^{k-2} F_{i * d} + (L_d - 1) F_d`. -/
theorem fib_mul_eq_sum_lucas_two {d k : ℕ} (hd : 2 ≤ d) (hd_even : Even d) (hk : 3 ≤ k) :
    Nat.fib (k * d) =
      (Nat.lucas d - 1) * Nat.fib ((k - 1) * d) +
        (Nat.lucas d - 2) * (∑ i ∈ Finset.Icc 2 (k - 2), Nat.fib (i * d)) +
        (Nat.lucas d - 1) * Nat.fib d := by
  have h := fib_mul_eq_sum_lucas (d := d) (k := k) (t := 2) hd hd_even (by decide) (by omega)
  simpa only [Nat.sub_self, zero_mul, Nat.fib_zero, add_zero, show 2 - 1 = 1 from rfl,
    one_mul] using h

/-- Even-stepped Lucas recurrence for `genFib`: for `1 ≤ n`, `1 ≤ k`, and even `d ≥ 2`,
`V_{n + (k + 1) * d} + V_{n + (k - 1) * d} = L_d * V_{n + k * d}`. -/
theorem genFib_add_mul_eq_lucas_mul_sub {a b n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hd : 2 ≤ d) (hd_even : Even d) :
    genFib a b (n + (k + 1) * d) + genFib a b (n + (k - 1) * d) =
      Nat.lucas d * genFib a b (n + k * d) := by
  have h := fib_d_mul_genFib_add_eq_nat (a := a) (b := b) (n := n + (k - 1) * d) (k := 2)
    (d := d) (by omega) (by decide) hd hd_even
  have h1 : n + (k - 1) * d + 2 * d = n + (k + 1) * d := by
    calc n + (k - 1) * d + 2 * d = n + ((k - 1) + 2) * d := by ring
      _ = n + (k + 1) * d := by rw [show k - 1 + 2 = k + 1 by omega]
  have h2 : n + (k - 1) * d + d = n + k * d := by
    calc n + (k - 1) * d + d = n + ((k - 1) + 1) * d := by ring
      _ = n + k * d := by rw [Nat.sub_add_cancel hk]
  have h3 : (2 - 1) * d = d := by simp
  rw [h1, h2, h3, Nat.fib_two_mul_eq_fib_mul_lucas] at h
  have hfd_pos : 0 < Nat.fib d := Nat.fib_pos.mpr (by omega)
  apply Nat.eq_of_mul_eq_mul_left hfd_pos
  linarith

/-- Difference-sum identity in `ℤ` for `genFib` (`1 ≤ n`, `1 ≤ t ≤ k`, even `d ≥ 2`):
`(L_d - 2) ∑_{i=t}^k V_{n + i * d} = (V_{n + (k + 1) * d} - V_{n + k * d}) -
  (V_{n + t * d} - V_{n + (t - 1) * d})`. -/
theorem lucas_sub_two_mul_sum_genFib_int {a b n t k d : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (htk : t ≤ k) (hd : 2 ≤ d) (hd_even : Even d) :
    ((Nat.lucas d : ℤ) - 2) * (∑ i ∈ Finset.Icc t k, (genFib a b (n + i * d) : ℤ)) =
      ((genFib a b (n + (k + 1) * d) : ℤ) - genFib a b (n + k * d)) -
        ((genFib a b (n + t * d) : ℤ) - genFib a b (n + (t - 1) * d)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' htk
  have hk_eq : k = m + t := by omega
  subst hk_eq
  clear htk hm
  induction m with
  | zero =>
    rw [zero_add, Finset.Icc_self, Finset.sum_singleton]
    have h := genFib_add_mul_eq_lucas_mul_sub (a := a) (b := b) hn ht hd hd_even
    zify at h
    linarith
  | succ m ih =>
    have hIcc : Finset.Icc t (m + 1 + t) = insert (m + 1 + t) (Finset.Icc t (m + t)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 + t ∉ Finset.Icc t (m + t) := by
      simp only [Finset.mem_Icc, not_and, not_le]
      intro _
      omega
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    have h := genFib_add_mul_eq_lucas_mul_sub (a := a) (b := b) (k := m + 1 + t)
      hn (by omega) hd hd_even
    rw [show m + 1 + t - 1 = m + t by omega, show m + 1 + t + 1 = m + t + 2 by omega] at h
    rw [show m + 1 + t = m + t + 1 by omega] at h ⊢
    rw [show m + t + 1 + 1 = m + t + 2 by omega]
    zify at h
    linarith

/-- Cleared-subtraction `ℕ` form of `lucas_sub_two_mul_sum_genFib_int`. -/
theorem lucas_sub_two_mul_sum_genFib_add {a b n t k d : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t)
    (htk : t ≤ k) (hd : 2 ≤ d) (hd_even : Even d) :
    (Nat.lucas d - 2) * (∑ i ∈ Finset.Icc t k, genFib a b (n + i * d)) +
        genFib a b (n + k * d) + genFib a b (n + t * d) =
      genFib a b (n + (k + 1) * d) + genFib a b (n + (t - 1) * d) := by
  have h := lucas_sub_two_mul_sum_genFib_int (a := a) (b := b) hn ht htk hd hd_even
  have hL : 2 ≤ Nat.lucas d := le_trans (by decide : 2 ≤ 3) (three_le_lucas_of_two_le hd)
  zify [hL] at h ⊢
  linarith

/-- Truncated-subtraction `ℕ` form of `lucas_sub_two_mul_sum_genFib_int` when `0 < a` and `0 < b`.
-/
theorem lucas_sub_two_mul_sum_genFib {a b n t k d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : 1 ≤ n) (ht : 1 ≤ t) (htk : t ≤ k) (hd : 2 ≤ d) (hd_even : Even d) :
    (Nat.lucas d - 2) * (∑ i ∈ Finset.Icc t k, genFib a b (n + i * d)) =
      (genFib a b (n + (k + 1) * d) - genFib a b (n + k * d)) -
        (genFib a b (n + t * d) - genFib a b (n + (t - 1) * d)) := by
  have h1 : genFib a b (n + k * d) ≤ genFib a b (n + (k + 1) * d) := by
    have hlt := genFib_lt_add_even ha hb (n := n + k * d) (d := d) (by omega) hd
    rw [show n + k * d + d = n + (k + 1) * d by ring] at hlt
    exact hlt.le
  have h2 : genFib a b (n + (t - 1) * d) ≤ genFib a b (n + t * d) := by
    have hlt := genFib_lt_add_even ha hb (n := n + (t - 1) * d) (d := d) (by omega) hd
    have heq : n + (t - 1) * d + d = n + t * d := by
      calc n + (t - 1) * d + d = n + ((t - 1) + 1) * d := by ring
        _ = n + t * d := by rw [Nat.sub_add_cancel ht]
    rw [heq] at hlt
    exact hlt.le
  have hadd := lucas_sub_two_mul_sum_genFib_add (a := a) (b := b) hn ht htk hd hd_even
  omega

/-- Particular case `t = 1` in `ℕ` (`1 ≤ k`, `0 < a`, `0 < b`, `1 ≤ n`, even `d ≥ 2`). -/
theorem lucas_sub_two_mul_sum_genFib_one {a b n k d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hd : 2 ≤ d) (hd_even : Even d) :
    (Nat.lucas d - 2) * (∑ i ∈ Finset.Icc 1 k, genFib a b (n + i * d)) =
      (genFib a b (n + (k + 1) * d) - genFib a b (n + k * d)) -
        (genFib a b (n + d) - genFib a b n) := by
  have h := lucas_sub_two_mul_sum_genFib ha hb hn (le_refl 1) hk hd hd_even
  simpa only [Nat.sub_self, zero_mul, add_zero, one_mul] using h

/-- Particular case `t = 1` in `ℤ` (`1 ≤ k`, `1 ≤ n`, even `d ≥ 2`). -/
theorem lucas_sub_two_mul_sum_genFib_one_int {a b n k d : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hd : 2 ≤ d) (hd_even : Even d) :
    ((Nat.lucas d : ℤ) - 2) * (∑ i ∈ Finset.Icc 1 k, (genFib a b (n + i * d) : ℤ)) =
      ((genFib a b (n + (k + 1) * d) : ℤ) - genFib a b (n + k * d)) -
        ((genFib a b (n + d) : ℤ) - genFib a b n) := by
  have h := lucas_sub_two_mul_sum_genFib_int (a := a) (b := b) hn (le_refl 1) hk hd hd_even
  simpa only [Nat.sub_self, zero_mul, add_zero, one_mul] using h

/-- Difference-sum identity for `Nat.fib` (`1 ≤ t ≤ k`, even `d ≥ 2`):
`(L_d - 2) ∑_{i=t}^k F_{i * d} = (F_{(k + 1) * d} - F_{k * d}) - (F_{t * d} - F_{(t - 1) * d})`.
-/
theorem lucas_sub_two_mul_sum_fib {t k d : ℕ} (ht : 1 ≤ t) (htk : t ≤ k)
    (hd : 2 ≤ d) (hd_even : Even d) :
    (Nat.lucas d - 2) * (∑ i ∈ Finset.Icc t k, Nat.fib (i * d)) =
      (Nat.fib ((k + 1) * d) - Nat.fib (k * d)) -
        (Nat.fib (t * d) - Nat.fib ((t - 1) * d)) := by
  have hL : 2 ≤ Nat.lucas d := le_trans (by decide : 2 ≤ 3) (three_le_lucas_of_two_le hd)
  have hz : ∀ t' k', 1 ≤ t' → t' ≤ k' →
      ((Nat.lucas d : ℤ) - 2) * (∑ i ∈ Finset.Icc t' k', (Nat.fib (i * d) : ℤ)) =
        ((Nat.fib ((k' + 1) * d) : ℤ) - Nat.fib (k' * d)) -
          ((Nat.fib (t' * d) : ℤ) - Nat.fib ((t' - 1) * d)) := by
    intro t' k' ht' htk'
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' htk'
    have hk_eq : k' = m + t' := by omega
    subst hk_eq
    clear htk' hm
    induction m with
    | zero =>
      rw [zero_add, Finset.Icc_self, Finset.sum_singleton]
      rcases eq_or_lt_of_le ht' with rfl | ht2
      · rw [one_mul, Nat.sub_self, zero_mul, Nat.fib_zero, Nat.cast_zero, sub_zero,
          show 1 + 1 = 2 from rfl, Nat.fib_two_mul_eq_fib_mul_lucas]
        push_cast
        ring
      · have heq := fib_mul_eq_lucas_mul_sub hd hd_even (k := t' + 1) (by omega)
        rw [show t' + 1 - 2 = t' - 1 by omega, show t' + 1 - 1 = t' by omega] at heq
        zify at heq
        linarith
    | succ m ih =>
      have hIcc : Finset.Icc t' (m + 1 + t') = insert (m + 1 + t') (Finset.Icc t' (m + t')) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : m + 1 + t' ∉ Finset.Icc t' (m + t') := by
        simp only [Finset.mem_Icc, not_and, not_le]
        intro _
        omega
      rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
      have heq := fib_mul_eq_lucas_mul_sub hd hd_even (k := m + t' + 2) (by omega)
      rw [show m + t' + 2 - 2 = m + t' by omega, show m + t' + 2 - 1 = m + t' + 1 by omega] at heq
      rw [show m + 1 + t' = m + t' + 1 by omega, show m + t' + 1 + 1 = m + t' + 2 by omega]
      zify at heq
      linarith
  have hfib := hz t k ht htk
  have hk_le : Nat.fib (k * d) ≤ Nat.fib ((k + 1) * d) :=
    Nat.fib_mono (Nat.mul_le_mul_right d (by omega))
  have ht_le : Nat.fib ((t - 1) * d) ≤ Nat.fib (t * d) :=
    Nat.fib_mono (Nat.mul_le_mul_right d (by omega))
  rcases le_or_gt (Nat.fib (t * d) - Nat.fib ((t - 1) * d))
      (Nat.fib ((k + 1) * d) - Nat.fib (k * d)) with hsub | hsub
  · zify [hL, hk_le, ht_le, hsub]
    exact hfib
  · zify [hk_le, ht_le] at hsub
    have hnonneg : 0 ≤ ((Nat.lucas d : ℤ) - 2) *
        ∑ i ∈ Finset.Icc t k, (Nat.fib (i * d) : ℤ) :=
      mul_nonneg (by omega) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    linarith

/-- Strict cross-multiplication ratio inequality in `ℕ` for even `d ≥ 2` and `1 ≤ i < k`:
`F_{(i - 1) * d} * F_{k * d} < F_{i * d} * F_{(k - 1) * d}`. -/
theorem inc_ratio_nat {i k d : ℕ} (hi : 1 ≤ i) (hik : i < k) (hd : 2 ≤ d) (hd_even : Even d) :
    Nat.fib ((i - 1) * d) * Nat.fib (k * d) < Nat.fib (i * d) * Nat.fib ((k - 1) * d) := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · simp only [Nat.sub_self, zero_mul, Nat.fib_zero, one_mul]
    exact Nat.mul_pos (Nat.fib_pos.mpr (by omega))
      (Nat.fib_pos.mpr (Nat.mul_pos (by omega) (by omega)))
  · have h := fib_mul_genFib_sub (a := 1) (b := 1) (m := (k - i) * d) (n := (i - 1) * d)
      (d := d) (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
    simp only [genFib_one_one] at h
    have h1 : (k - i) * d + (i - 1) * d + d = k * d := by
      calc (k - i) * d + (i - 1) * d + d = ((k - i) + ((i - 1) + 1)) * d := by ring
        _ = ((k - i) + i) * d := by rw [Nat.sub_add_cancel hi]
        _ = k * d := by rw [Nat.sub_add_cancel hik.le]
    have h2 : (i - 1) * d + d = i * d := by
      calc (i - 1) * d + d = ((i - 1) + 1) * d := by ring
        _ = i * d := by rw [Nat.sub_add_cancel hi]
    have h3 : (k - i) * d + (i - 1) * d = (k - 1) * d := by
      calc (k - i) * d + (i - 1) * d = ((k - i) + (i - 1)) * d := by ring
        _ = (k - 1) * d := by rw [show k - i + (i - 1) = k - 1 by omega]
    rw [h1, h2, h3] at h
    have hodd : Odd ((i - 1) * d - 1) := by
      obtain ⟨m, hm⟩ := hd_even
      have hm_pos : 1 ≤ m := by omega
      refine ⟨(i - 1) * m - 1, ?_⟩
      have heq : (i - 1) * (m + m) = 2 * ((i - 1) * m) := by ring
      rw [hm, heq]
      have hpos : 1 ≤ (i - 1) * m := Nat.mul_pos (by omega) hm_pos
      omega
    rw [hodd.neg_one_pow, neg_one_mul] at h
    have hpos : 0 < (Nat.fib d : ℤ) * Nat.fib ((k - i) * d) :=
      mul_pos (by exact_mod_cast Nat.fib_pos.mpr (by omega))
        (by exact_mod_cast Nat.fib_pos.mpr (Nat.mul_pos (by omega) (by omega)))
    zify
    linarith

/-- Strict increasing-ratio inequality in `ℚ` for even `d ≥ 2` and `1 ≤ i < k`:
`F_{(i - 1) * d} / F_{(k - 1) * d} < F_{i * d} / F_{k * d}`. -/
theorem inc_ratio {i k d : ℕ} (hi : 1 ≤ i) (hik : i < k) (hd : 2 ≤ d) (hd_even : Even d) :
    (Nat.fib ((i - 1) * d) : ℚ) / Nat.fib ((k - 1) * d) <
      (Nat.fib (i * d) : ℚ) / Nat.fib (k * d) := by
  have hk1_pos : (0 : ℚ) < Nat.fib ((k - 1) * d) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hk_pos : (0 : ℚ) < Nat.fib (k * d) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.mul_pos (by omega) (by omega))
  rw [div_lt_div_iff₀ hk1_pos hk_pos]
  exact_mod_cast inc_ratio_nat hi hik hd hd_even

/-- Non-strict consecutive-ratio monotonicity in `ℚ` for even `d ≥ 2` and `1 ≤ i ≤ k`:
`F_{(i - 1) * d} / F_{i * d} ≤ F_{(k - 1) * d} / F_{k * d}`. -/
theorem inc_ratio_le {i k d : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hd : 2 ≤ d) (hd_even : Even d) :
    (Nat.fib ((i - 1) * d) : ℚ) / Nat.fib (i * d) ≤
      (Nat.fib ((k - 1) * d) : ℚ) / Nat.fib (k * d) := by
  rcases eq_or_lt_of_le hik with rfl | hlt
  · exact le_rfl
  · have hi_pos : (0 : ℚ) < Nat.fib (i * d) := by
      exact_mod_cast Nat.fib_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have hk_pos : (0 : ℚ) < Nat.fib (k * d) := by
      exact_mod_cast Nat.fib_pos.mpr (Nat.mul_pos (by omega) (by omega))
    rw [div_le_div_iff₀ hi_pos hk_pos, mul_comm (Nat.fib ((k - 1) * d) : ℚ)]
    exact_mod_cast (inc_ratio_nat hi hlt hd hd_even).le

end Identities

end Papers.arxiv_2507_00495
