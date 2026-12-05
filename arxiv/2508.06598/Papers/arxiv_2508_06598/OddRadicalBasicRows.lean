module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "On pairs
   of triangular numbers whose product is a perfect square and pairs of intervals of successive
   integers with equal sums of squares", arXiv:2508.06598v4, https://arxiv.org/abs/2508.06598.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Defs
public import Papers.arxiv_2508_06598.OddIdentities
public import Papers.arxiv_2508_06598.PellPythagorean

import PaperLib.NumberTheory.Pell.GeneralizedPell.Chebyshev
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd Radical Theory, Triangular Pell Reduction, and Basic Rows

This module formalizes the Section 1 odd-radical and basic-row theory of Vladimir Gurvich and
Mariya Naumova, *On pairs of triangular numbers whose product is a perfect square and pairs of
intervals of successive integers with equal sums of squares* (`arXiv:2508.06598v4`, lines
153–405), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_06598.oddRad`, `oddRad_pos`, `squarefree_oddRad`, `exists_sq_mul_oddRad`,
  `oddRad_unique`, `oddRad_eq_one_iff`, `one_lt_oddRad_iff`, `prime_dvd_oddRad_iff`,
  `oddRad_eq_prod_primeFactors`: odd radical on positive naturals and its core properties.
- `Papers.arxiv_2508_06598.isSquare_mul_iff_oddRad_eq`,
  `Papers.arxiv_2508_06598.isSquare_mul_of_isSquare_mul`: product-square equivalence
  (Observation `\label{o-0}`) and transitivity corollary.
- `Papers.arxiv_2508_06598.infinite_oddRad_class`,
  `Papers.arxiv_2508_06598.infinite_oddRad_values`: infinitude of each odd-radical class and of
  all odd-radical values (Observation `\label{o-1}`).
- `Papers.arxiv_2508_06598.isSquare_consec_pair_iff_oddRad_eq`,
  `triangularNumber_eq_oddRad_mul_sq`, `triangularNumber_eq_mul_sq_iff_pell`,
  `isSquare_two_mul_iff_of_squarefree`, `pell_two_mul_solution_parity`,
  `not_exists_pell_eq_b_two`, `infinite_pell_eq_b_of_ne_two`, `exists_oddRad_triangular_iff`,
  `infinite_triangular_class_of_oddRad`, `infinite_triangular_oddRad_values`: triangular
  odd-radical reduction, Pell parity, exclusion of `d = 2`, and infinitude of triangular classes.
- `Papers.arxiv_2508_06598.polyKNat`, `polyK_explicit_zero_to_six`, `two_mul_polyKNat_add_one`,
  `polyKNat_comp`, `row_subset_of_mem`, `oddRad_triangular_polyKNat`, `IsBasicRow`,
  `isBasicRow_iff_isFundamental`, `isBasicRow_iff_minimal`, `basicRowEquivSquarefreeNeTwo`,
  `isSquarePair_iff_exists_basicRow`, `basicRow_unique_of_eq`: row polynomials `k_i = k + j_i(k)`,
  Chebyshev composition, basic-row bijection, and completeness for all square pairs.

## Source correspondence

- `main.tex` (`arXiv:2508.06598v4`), Section 1 (lines 153–405):
  odd radical (`o-0`, `o-1`, lines 194–238), equations `\label{eq-a}`–`\label{eq-b}` and
  Proposition (lines 241–298), row polynomials `k_i` (`i = 0, …, 6`) and Table 2 row structure
  (lines 319–397), and basic-row bijection and completeness (lines 399–405).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2508_06598

open scoped BigOperators

/-! ### Odd radical on positive natural numbers -/

/-- The odd radical `oddrad(n)` of a natural number `n`, defined as the product of all primes
appearing to an odd exponent in the prime factorization of `n`. -/
noncomputable def oddRad (n : ℕ) : ℕ :=
  if 1 ≤ n then ∏ p ∈ n.primeFactors.filter (fun p ↦ Odd (n.factorization p)), p else 0

lemma oddRad_def (n : ℕ) :
    oddRad n =
      if 1 ≤ n then ∏ p ∈ n.primeFactors.filter (fun p ↦ Odd (n.factorization p)), p
      else 0 := by
  rfl

/-- Explicit prime-factorization product formula for `oddRad n` (`1 ≤ n`). -/
theorem oddRad_eq_prod_primeFactors {n : ℕ} (hn : 1 ≤ n) :
    oddRad n = ∏ p ∈ n.primeFactors.filter (fun p ↦ Odd (n.factorization p)), p := by
  simp [oddRad_def, hn]

/-- At `n = 0`, `oddRad 0 = 0`. -/
@[simp]
theorem oddRad_zero : oddRad 0 = 0 := by
  simp [oddRad]

/-- At `n = 1`, `oddRad 1 = 1`. -/
@[simp]
theorem oddRad_one : oddRad 1 = 1 := by
  simp [oddRad]

/-- Every positive integer `n` has a positive odd radical `0 < oddRad n`. -/
theorem oddRad_pos {n : ℕ} (hn : 1 ≤ n) : 0 < oddRad n := by
  rw [oddRad_eq_prod_primeFactors hn]
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

private lemma primeFactors_oddRad {n : ℕ} (hn : 1 ≤ n) :
    (oddRad n).primeFactors = n.primeFactors.filter (fun p ↦ Odd (n.factorization p)) := by
  rw [oddRad_eq_prod_primeFactors hn]
  exact Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

/-- For every `n ≥ 1`, `oddRad n` is squarefree. -/
theorem squarefree_oddRad {n : ℕ} (hn : 1 ≤ n) : Squarefree (oddRad n) := by
  have hprod : oddRad n = ∏ p ∈ (oddRad n).primeFactors, p := by
    rw [primeFactors_oddRad hn, oddRad_eq_prod_primeFactors hn]
  rw [hprod]
  exact Nat.squarefree_prod_primeFactors (oddRad n)

/-- A prime `p` divides `oddRad n` (`1 ≤ n`) if and only if `p` appears to an odd exponent in
`n.factorization`. -/
theorem prime_dvd_oddRad_iff {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    p ∣ oddRad n ↔ Odd (n.factorization p) := by
  have hpos : oddRad n ≠ 0 := (oddRad_pos hn).ne'
  have hmem : p ∣ oddRad n ↔ p ∈ (oddRad n).primeFactors :=
    ⟨fun h ↦ (Nat.mem_primeFactors_of_ne_zero hpos).mpr ⟨hp, h⟩,
      fun h ↦ ((Nat.mem_primeFactors_of_ne_zero hpos).mp h).2⟩
  rw [hmem, primeFactors_oddRad hn, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun hodd ↦ ⟨?_, hodd⟩⟩
  have hne : n.factorization p ≠ 0 := fun h0 ↦ by simp [h0] at hodd
  exact (Nat.mem_primeFactors_of_ne_zero (by omega)).mpr ⟨hp, Nat.dvd_of_factorization_pos hne⟩

/-- Uniqueness of the squarefree part in `n = t ^ 2 * d`: if `1 ≤ n` and `Squarefree d`, then
`d = oddRad n`. -/
theorem oddRad_unique {n t d : ℕ} (hn : 1 ≤ n) (hsf : Squarefree d) (h : n = t ^ 2 * d) :
    d = oddRad n := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at h; omega
  have hd0 : d ≠ 0 := hsf.ne_zero
  refine (Nat.Squarefree.ext_iff hsf (squarefree_oddRad hn)).mpr fun p hp ↦ ?_
  have hp' : p.Prime := hp
  rw [prime_dvd_oddRad_iff hn hp', h, Nat.factorization_mul (pow_ne_zero 2 ht0) hd0,
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.odd_add]
  have hev : ¬ Odd (2 * t.factorization p) := Nat.not_odd_iff_even.mpr ⟨_, by ring⟩
  simp only [hev, false_iff]
  have hle : d.factorization p ≤ 1 := hsf.natFactorization_le_one p
  have hdvd : p ∣ d ↔ d.factorization p = 1 := by
    rw [hp'.dvd_iff_one_le_factorization hd0]; omega
  rw [hdvd, ← Nat.not_odd_iff_even, Nat.odd_iff]
  omega

/-- Every positive natural number `n ≥ 1` factors as `n = t ^ 2 * oddRad n` for some `t ≥ 1`. -/
theorem exists_sq_mul_oddRad {n : ℕ} (hn : 1 ≤ n) :
    ∃ t : ℕ, 1 ≤ t ∧ n = t ^ 2 * oddRad n := by
  obtain ⟨d, t, _, ht0, hmul, hsf⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < n)
  exact ⟨t, ht0, (oddRad_unique hn hsf hmul.symm) ▸ hmul.symm⟩

/-- For `1 ≤ n`, `oddRad n = 1` if and only if `n` is a perfect square. -/
theorem oddRad_eq_one_iff {n : ℕ} (hn : 1 ≤ n) : oddRad n = 1 ↔ IsSquare n := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · obtain ⟨t, _, ht⟩ := exists_sq_mul_oddRad hn
    rw [h, mul_one, sq] at ht
    exact ⟨t, ht⟩
  · exact (oddRad_unique hn squarefree_one (show n = r ^ 2 * 1 by rw [hr, sq, mul_one])).symm

/-- For `1 ≤ n`, `1 < oddRad n` if and only if `n` is not a perfect square. -/
theorem one_lt_oddRad_iff {n : ℕ} (hn : 1 ≤ n) : 1 < oddRad n ↔ ¬ IsSquare n := by
  have hpos := oddRad_pos hn
  rw [← oddRad_eq_one_iff hn]
  omega

/-! ### Product-square characterization and infinitude of odd-radical classes -/

/-- Observation `\label{o-0}`: for `1 ≤ a` and `1 ≤ b`, `a * b` is a perfect square if and only if
`oddRad a = oddRad b`. -/
theorem isSquare_mul_iff_oddRad_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsSquare (a * b) ↔ oddRad a = oddRad b := by
  rw [Nat.isSquare_iff_even_factorization,
    Nat.Squarefree.ext_iff (squarefree_oddRad ha) (squarefree_oddRad hb)]
  refine forall₂_congr fun p hp ↦ ?_
  have hp' : p.Prime := hp
  rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.even_add,
    prime_dvd_oddRad_iff ha hp', prime_dvd_oddRad_iff hb hp',
    ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even]
  tauto

/-- Corollary (`main.tex:214–218`): if `n * n'` and `n * n''` are both perfect squares (`1 ≤ n, n',
n''`), then `n' * n''` is also a perfect square. -/
theorem isSquare_mul_of_isSquare_mul {n n' n'' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (hn'' : 1 ≤ n'') : IsSquare (n * n') → IsSquare (n * n'') → IsSquare (n' * n'') := by
  intro h1 h2
  rw [isSquare_mul_iff_oddRad_eq hn hn'] at h1
  rw [isSquare_mul_iff_oddRad_eq hn hn''] at h2
  exact (isSquare_mul_iff_oddRad_eq hn' hn'').mpr (h1.symm.trans h2)

/-- Observation `\label{o-1}` (part 1): for every squarefree `d ≥ 1`, the class of positive integers
with odd radical `d` is infinite. -/
theorem infinite_oddRad_class {d : ℕ} (hd : 1 ≤ d) (hsf : Squarefree d) :
    {n : ℕ | 1 ≤ n ∧ oddRad n = d}.Infinite := by
  let f : ℕ → ℕ := fun t ↦ (t + 1) ^ 2 * d
  refine Set.infinite_of_injective_forall_mem (f := f) (fun t₁ t₂ h ↦ ?_) fun t ↦ ?_
  · dsimp [f] at h
    have hsq : (t₁ + 1) ^ 2 = (t₂ + 1) ^ 2 := mul_right_cancel₀ (by omega : d ≠ 0) h
    nlinarith
  · have hpos : 1 ≤ f t := Nat.succ_le_of_lt (mul_pos (pow_pos (Nat.succ_pos t) 2) hd)
    exact ⟨hpos, (oddRad_unique hpos hsf rfl).symm⟩

/-- Observation `\label{o-1}` (part 2): the set of all realized odd radicals is infinite. -/
theorem infinite_oddRad_values : {d : ℕ | ∃ n : ℕ, 1 ≤ n ∧ oddRad n = d}.Infinite := by
  refine Set.Infinite.mono ?_ (Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime)
  intro p hp
  have hp' : p.Prime := hp
  refine ⟨p, hp'.one_le, (oddRad_unique hp'.one_le hp'.squarefree (show p =
    1 ^ 2 * p by ring)).symm⟩

/-! ### Triangular odd-radical reduction, Pell parity, and `d ≠ 2` characterization -/

private lemma one_le_triangularNumber {k : ℕ} (hk : 1 ≤ k) : 1 ≤ triangularNumber k := by
  have h := two_mul_triangularNumber k; nlinarith

private lemma isSquare_four_mul_iff {m : ℕ} : IsSquare (4 * m) ↔ IsSquare m := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ⟨2 * d, by rw [hd]; ring⟩⟩
  rcases (Nat.even_mul.mp ⟨2 * m, by linarith⟩).elim id id with ⟨d, rfl⟩
  exact ⟨d, by linarith⟩

/-- For `1 ≤ k, k'`, `k(k + 1) k'(k' + 1)` is a perfect square if and only if the triangular
numbers `triangularNumber k` and `triangularNumber k'` share the same odd radical. -/
theorem isSquare_consec_pair_iff_oddRad_eq {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    IsSquare (k * (k + 1) * k' * (k' + 1)) ↔
      oddRad (triangularNumber k) = oddRad (triangularNumber k') := by
  have hmul : k * (k + 1) * k' * (k' + 1) =
      4 * (triangularNumber k * triangularNumber k') := by
    have h1 := two_mul_triangularNumber k
    have h2 := two_mul_triangularNumber k'
    nlinarith
  rw [hmul, isSquare_four_mul_iff]
  exact isSquare_mul_iff_oddRad_eq (one_le_triangularNumber hk) (one_le_triangularNumber hk')

/-- Equation `\label{eq-a}`: every triangular number `triangularNumber k` (`1 ≤ k`) decomposes as
`d * t ^ 2` where `d = oddRad (triangularNumber k)` and `1 ≤ t`. -/
theorem triangularNumber_eq_oddRad_mul_sq {k : ℕ} (hk : 1 ≤ k) :
    ∃ t : ℕ, 1 ≤ t ∧ triangularNumber k = oddRad (triangularNumber k) * t ^ 2 := by
  obtain ⟨t, ht, h⟩ := exists_sq_mul_oddRad (one_le_triangularNumber hk)
  exact ⟨t, ht, h.trans (mul_comm _ _)⟩

/-- Equation `\label{eq-b}`: `k(k + 1)/2 = d t^2` is equivalent to the Pell equation
`(2k + 1)^2 - 2d (2t)^2 = 1`. -/
theorem triangularNumber_eq_mul_sq_iff_pell (k d t : ℕ) :
    triangularNumber k = d * t ^ 2 ↔
      (2 * (k : ℤ) + 1) ^ 2 - 2 * (d : ℤ) * (2 * (t : ℤ)) ^ 2 = 1 := by
  have h2 := two_mul_triangularNumber k
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hZ : (k : ℤ) * ((k : ℤ) + 1) = 2 * (d : ℤ) * (t : ℤ) ^ 2 := by
      exact_mod_cast (by linarith : k * (k + 1) = 2 * d * t ^ 2)
    linear_combination 4 * hZ
  · have hZ : (k : ℤ) * ((k : ℤ) + 1) = 2 * (d : ℤ) * (t : ℤ) ^ 2 := by linarith
    have hN : k * (k + 1) = 2 * (d * t ^ 2) := by
      exact_mod_cast (by linarith : (k : ℤ) * ((k : ℤ) + 1) = 2 * ((d : ℤ) * (t : ℤ) ^ 2))
    omega

/-- For squarefree `d`, `2 * d` is a perfect square if and only if `d = 2`. -/
theorem isSquare_two_mul_iff_of_squarefree {d : ℕ} (hsf : Squarefree d) :
    IsSquare (2 * d) ↔ d = 2 := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ ⟨2, by rw [h]⟩⟩
  rcases (Nat.even_mul.mp ⟨d, by linarith⟩).elim id id with ⟨r, rfl⟩
  have hr2 : d = 2 * r ^ 2 := by linarith
  have hunit : IsUnit r := hsf r ⟨2, by rw [hr2]; ring⟩
  rw [Nat.isUnit_iff.mp hunit] at hr2
  omega

private lemma not_isSquare_two_mul_int_of_ne_two {d : ℕ} (hsf : Squarefree d) (hne : d ≠ 2) :
    ¬ IsSquare (2 * (d : ℤ)) := by
  rintro ⟨m, hm⟩
  apply (isSquare_two_mul_iff_of_squarefree hsf).not.mpr hne
  refine ⟨m.natAbs, ?_⟩
  apply Nat.cast_injective (R := ℤ)
  push_cast
  rw [← sq, sq_abs, hm]
  ring

/-- Parity of solutions to `x^2 - 2d y^2 = 1` for squarefree `d`: `sol.x` is odd and `sol.y` is
even. -/
theorem pell_two_mul_solution_parity {d : ℕ} (hsf : Squarefree d)
    (sol : Pell.Solution₁ (2 * (d : ℤ))) :
    Odd sol.x ∧ Even sol.y := by
  have hprop := sol.prop
  have hx_odd : Odd sol.x := by
    rw [Int.odd_iff]
    have hmod : sol.x ^ 2 % 2 = 1 := by
      have : sol.x ^ 2 = 1 + 2 * ((d : ℤ) * sol.y ^ 2) := by linarith
      omega
    rcases Int.emod_two_eq_zero_or_one sol.x with h0 | h1
    · have : sol.x ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, h0]; norm_num
      omega
    · exact h1
  refine ⟨hx_odd, ?_⟩
  obtain ⟨k, hk⟩ := hx_odd
  have hkx : sol.x ^ 2 - 1 = 4 * (k * (k + 1)) := by rw [hk]; ring
  have h8 : (8 : ℤ) ∣ sol.x ^ 2 - 1 := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (2 * m + 1), by rw [hkx]; ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by rw [hkx]; ring⟩
  have h4dy : (4 : ℤ) ∣ (d : ℤ) * sol.y ^ 2 := by rcases h8 with ⟨q, hq⟩; exact ⟨q, by linarith⟩
  rcases Int.even_or_odd sol.y with hy | ⟨r, hr⟩
  · exact hy
  · exfalso
    rw [hr] at h4dy
    have h4d : (4 : ℤ) ∣ (d : ℤ) := by
      rcases h4dy with ⟨q, hq⟩
      have hsq : (2 * r + 1) ^ 2 = 4 * (r * (r + 1)) + 1 := by ring
      exact ⟨q - (d : ℤ) * (r * (r + 1)), by rw [hsq] at hq; linarith⟩
    have h4N : 2 * 2 ∣ d := by exact_mod_cast h4d
    exact absurd (Nat.isUnit_iff.mp (hsf 2 h4N)) (by decide)

private lemma pell_two_mul_pos_solution_nat {d : ℕ} (hsf : Squarefree d)
    (sol : Pell.Solution₁ (2 * (d : ℤ))) (hax : 1 < sol.x) (hay : 0 < sol.y) :
    ∃ k t : ℕ, 1 ≤ k ∧ 1 ≤ t ∧ sol.x = 2 * (k : ℤ) + 1 ∧ sol.y = 2 * (t : ℤ) := by
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := pell_two_mul_solution_parity hsf sol
  refine ⟨r.toNat, s.toNat, by omega, by omega, ?_, ?_⟩ <;>
    rw [Int.toNat_of_nonneg (by omega)] <;> linarith

/-- Proposition (`main.tex:291–298`, part 1): equation `\eqref{eq-b}` has no positive `(k, t)`
solutions when `d = 2`. -/
theorem not_exists_pell_eq_b_two :
    ¬ ∃ k t : ℕ, 1 ≤ k ∧ 1 ≤ t ∧ (2 * (k : ℤ) + 1) ^ 2 - 4 * (2 * (t : ℤ)) ^ 2 = 1 := by
  rintro ⟨k, t, _, ht, h⟩
  have hdiff : ((2 * (k : ℤ) + 1) - 4 * (t : ℤ)) * ((2 * (k : ℤ) + 1) + 4 * (t : ℤ)) = 1 := by
    linarith
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private lemma exists_fundamental_pell_two_mul {d : ℕ} (hd : 1 ≤ d) (hsf : Squarefree d)
    (hne : d ≠ 2) : ∃ a₁ : Pell.Solution₁ (2 * (d : ℤ)), Pell.IsFundamental a₁ :=
  Pell.IsFundamental.exists_of_not_isSquare (by omega)
    (not_isSquare_two_mul_int_of_ne_two hsf hne)

private lemma pell_pow_succ_pos_and_inj {d : ℕ} (hsf : Squarefree d)
    {a₁ : Pell.Solution₁ (2 * (d : ℤ))} (ha₁ : Pell.IsFundamental a₁) :
    (∀ m : ℕ, ∃ k t : ℕ, 1 ≤ k ∧ 1 ≤ t ∧
      (a₁ ^ (m + 1)).x = 2 * (k : ℤ) + 1 ∧ (a₁ ^ (m + 1)).y = 2 * (t : ℤ) ∧
      ((a₁ ^ (m + 1)).x.natAbs - 1) / 2 = k ∧ (a₁ ^ (m + 1)).y.natAbs / 2 = t) ∧
    Function.Injective (fun m : ℕ ↦ ((a₁ ^ (m + 1)).x.natAbs - 1) / 2) := by
  have ha₁_pos := (Pell.pos_generator_iff_fundamental a₁).mpr ha₁
  have hx_gt : ∀ m : ℕ, 1 < (a₁ ^ (m + 1)).x := fun m ↦ by
    have hmono := PaperLib.NumberTheory.Pell.Solution₁.x_pow_strictMono ha₁_pos.1 ha₁_pos.2.1
    have hm := hmono.monotone (Nat.succ_le_succ (Nat.zero_le m))
    rw [pow_one] at hm; exact lt_of_lt_of_le ha₁_pos.1 hm
  have hy_gt : ∀ m : ℕ, 0 < (a₁ ^ (m + 1)).y := fun m ↦
    Pell.Solution₁.y_pow_succ_pos ha₁.x_pos ha₁_pos.2.1 m
  refine ⟨fun m ↦ ?_, fun m₁ m₂ heq ↦ ?_⟩
  · obtain ⟨k, t, hk, ht, hkx, hty⟩ :=
      pell_two_mul_pos_solution_nat hsf (a₁ ^ (m + 1)) (hx_gt m) (hy_gt m)
    exact ⟨k, t, hk, ht, hkx, hty, by omega, by omega⟩
  · obtain ⟨r₁, hr₁⟩ := (pell_two_mul_solution_parity hsf (a₁ ^ (m₁ + 1))).1
    obtain ⟨r₂, hr₂⟩ := (pell_two_mul_solution_parity hsf (a₁ ^ (m₂ + 1))).1
    have hx1 := hx_gt m₁; have hx2 := hx_gt m₂
    dsimp only at heq
    have hx_eq : (a₁ ^ (m₁ + 1)).x = (a₁ ^ (m₂ + 1)).x := by omega
    have hmono := PaperLib.NumberTheory.Pell.Solution₁.x_pow_strictMono ha₁_pos.1 ha₁_pos.2.1
    have hinj := hmono.injective hx_eq
    omega

/-- Proposition (`main.tex:291–298`, part 2): for every squarefree `d ≥ 1` with `d ≠ 2`, equation
`\eqref{eq-b}` has infinitely many positive `(k, t)` solutions. -/
theorem infinite_pell_eq_b_of_ne_two {d : ℕ} (hd : 1 ≤ d) (hsf : Squarefree d) (hne : d ≠ 2) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧
      (2 * (p.1 : ℤ) + 1) ^ 2 - 2 * (d : ℤ) * (2 * (p.2 : ℤ)) ^ 2 = 1}.Infinite := by
  obtain ⟨a₁, ha₁⟩ := exists_fundamental_pell_two_mul hd hsf hne
  obtain ⟨hpar, hinj⟩ := pell_pow_succ_pos_and_inj hsf ha₁
  let f : ℕ → ℕ × ℕ := fun m ↦ (((a₁ ^ (m + 1)).x.natAbs - 1) / 2, (a₁ ^ (m + 1)).y.natAbs / 2)
  refine Set.infinite_of_injective_forall_mem (f := f)
    (fun m₁ m₂ heq ↦ hinj (congr_arg Prod.fst heq)) fun m ↦ ?_
  obtain ⟨k, t, hk, ht, hkx, hty, hfk, hft⟩ := hpar m
  dsimp only [f, Set.mem_ofPred_eq]; rw [hfk, hft]
  exact ⟨hk, ht, by rw [← hkx, ← hty]; exact (a₁ ^ (m + 1)).prop⟩

/-- Proposition (`main.tex:291–298`, existence equivalence): equation `\eqref{eq-b}` has a
positive `(k, t)` solution if and only if `d ≠ 2`. -/
theorem exists_pell_eq_b_iff {d : ℕ} (hd : 1 ≤ d) (hsf : Squarefree d) :
    (∃ k t : ℕ, 1 ≤ k ∧ 1 ≤ t ∧
      (2 * (k : ℤ) + 1) ^ 2 - 2 * (d : ℤ) * (2 * (t : ℤ)) ^ 2 = 1) ↔ d ≠ 2 := by
  refine ⟨fun ⟨k, t, hk, ht, hp⟩ hd2 ↦ ?_, fun hne ↦ ?_⟩
  · subst hd2
    have hp' : (2 * (k : ℤ) + 1) ^ 2 - 4 * (2 * (t : ℤ)) ^ 2 = 1 := by push_cast at hp; linarith
    exact not_exists_pell_eq_b_two ⟨k, t, hk, ht, hp'⟩
  · obtain ⟨⟨k, t⟩, hk, ht, hp⟩ := (infinite_pell_eq_b_of_ne_two hd hsf hne).nonempty
    exact ⟨k, t, hk, ht, hp⟩

/-- Proposition (`main.tex:291–298`, part 3): a squarefree positive integer `d` occurs as the odd
radical of a triangular number `triangularNumber k` (`k ≥ 1`) if and only if `d ≠ 2`. -/
theorem exists_oddRad_triangular_iff {d : ℕ} (hd : 1 ≤ d) (hsf : Squarefree d) :
    (∃ k ≥ 1, oddRad (triangularNumber k) = d) ↔ d ≠ 2 := by
  refine ⟨fun ⟨k, hk, h⟩ hd2 ↦ ?_, fun hne ↦ ?_⟩
  · subst hd2
    obtain ⟨t, ht, hmul⟩ := triangularNumber_eq_oddRad_mul_sq hk
    rw [h] at hmul
    exact (exists_pell_eq_b_iff hd hsf).mp
      ⟨k, t, hk, ht, (triangularNumber_eq_mul_sq_iff_pell k 2 t).mp hmul⟩ rfl
  · obtain ⟨k, t, hk, _, hp⟩ := (exists_pell_eq_b_iff hd hsf).mpr hne
    have htri := (triangularNumber_eq_mul_sq_iff_pell k d t).mpr hp
    exact ⟨k, hk, (oddRad_unique (one_le_triangularNumber hk) hsf
      (by rw [htri, mul_comm] : triangularNumber k = t ^ 2 * d)).symm⟩

/-- For every squarefree `d ≥ 1` with `d ≠ 2`, infinitely many positive indices `k` have
`oddRad (triangularNumber k) = d`. -/
theorem infinite_triangular_class_of_oddRad {d : ℕ} (hd : 1 ≤ d) (hsf : Squarefree d)
    (hne : d ≠ 2) : {k : ℕ | 1 ≤ k ∧ oddRad (triangularNumber k) = d}.Infinite := by
  obtain ⟨a₁, ha₁⟩ := exists_fundamental_pell_two_mul hd hsf hne
  obtain ⟨hpar, hinj⟩ := pell_pow_succ_pos_and_inj hsf ha₁
  let f : ℕ → ℕ := fun m ↦ ((a₁ ^ (m + 1)).x.natAbs - 1) / 2
  refine Set.infinite_of_injective_forall_mem (f := f) hinj fun m ↦ ?_
  obtain ⟨k, t, hk, _, hkx, hty, hfk, _⟩ := hpar m
  dsimp only [f, Set.mem_ofPred_eq]; rw [hfk]
  have hp := (a₁ ^ (m + 1)).prop; rw [hkx, hty] at hp
  have htri := (triangularNumber_eq_mul_sq_iff_pell k d t).mpr hp
  exact ⟨hk, (oddRad_unique (one_le_triangularNumber hk) hsf
    (by rw [htri, mul_comm] : triangularNumber k = t ^ 2 * d)).symm⟩

/-- Infinitely many odd radicals occur among the triangular numbers (`1 ≤ k`). -/
theorem infinite_triangular_oddRad_values :
    {d : ℕ | ∃ k : ℕ, 1 ≤ k ∧ oddRad (triangularNumber k) = d}.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦ ?_
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (max B 2 + 1)
  have hmem := (exists_oddRad_triangular_iff hp.one_le hp.squarefree).mpr (by omega : p ≠ 2)
  have hle := hB hmem; omega

/-! ### Row polynomials `k_i = k + j_i(k)`, Chebyshev composition, and basic rows -/

/-- The `i`-th entry `k_i = k + j_i(k)` in row `k` of Table 2 (`main.tex:319–325`). -/
def polyKNat (i k : ℕ) : ℕ := k + polyJNat i k

lemma polyKNat_def (i k : ℕ) : polyKNat i k = k + polyJNat i k := by rfl

/-- At `i = 0`, `polyKNat 0 k = k`. -/
@[simp]
theorem polyKNat_zero (k : ℕ) : polyKNat 0 k = k := by simp [polyKNat]

/-- Identity `polyKNat i k + 1 = polyCNat i k`. -/
theorem polyKNat_add_one_eq_polyCNat (i k : ℕ) : polyKNat i k + 1 = polyCNat i k := by
  have hle := add_one_le_polyCNat i k
  rw [polyKNat_def, polyJNat_def]; omega

/-- For `1 ≤ k`, every row entry `polyKNat i k` satisfies `1 ≤ polyKNat i k`. -/
theorem one_le_polyKNat {i k : ℕ} (hk : 1 ≤ k) : 1 ≤ polyKNat i k := by
  rw [polyKNat_def]; omega

/-- Explicit formulas for `k_0, k_1, …, k_6` as polynomials in `k` (`main.tex:327–330`). -/
theorem polyK_explicit_zero_to_six (k : ℕ) :
    polyKNat 0 k = k ∧
      polyKNat 1 k = (2 * k + 1) ^ 2 - 1 ∧
      polyKNat 2 k = (k + 1) * (4 * k + 1) ^ 2 - 1 ∧
      polyKNat 3 k = (8 * k ^ 2 + 8 * k + 1) ^ 2 - 1 ∧
      polyKNat 4 k = (k + 1) * ((4 * k) ^ 2 + 3 * (4 * k) + 1) ^ 2 - 1 ∧
      polyKNat 5 k = (2 * k + 1) ^ 2 * (16 * k ^ 2 + 16 * k + 1) ^ 2 - 1 ∧
      polyKNat 6 k = (k + 1) * ((4 * k) ^ 3 + 5 * (4 * k) ^ 2 + 6 * (4 * k) + 1) ^ 2 - 1 := by
  have h1 : polyBNat 1 k = 2 * k + 1 := by rw [polyBNat_def]; simp [Nat.choose]; ring
  have h2 : polyBNat 2 k = 4 * k + 1 := by
    rw [polyBNat_def]; simp [Finset.sum_range_succ, Nat.choose]; ring
  have h3 : polyBNat 3 k = 8 * k ^ 2 + 8 * k + 1 := by
    rw [polyBNat_def]; simp [Finset.sum_range_succ, Nat.choose]; ring
  have h4 : polyBNat 4 k = (4 * k) ^ 2 + 3 * (4 * k) + 1 := by
    rw [polyBNat_def]; simp [Finset.sum_range_succ, Nat.choose]; ring
  have h5 : polyBNat 5 k = (2 * k + 1) * (16 * k ^ 2 + 16 * k + 1) := by
    rw [polyBNat_def]; simp [Finset.sum_range_succ, Nat.choose]; ring
  have h6 : polyBNat 6 k = (4 * k) ^ 3 + 5 * (4 * k) ^ 2 + 6 * (4 * k) + 1 := by
    rw [polyBNat_def]; simp [Finset.sum_range_succ, Nat.choose]; ring
  have hc1 := polyKNat_add_one_eq_polyCNat 1 k
  have hc2 := polyKNat_add_one_eq_polyCNat 2 k
  have hc3 := polyKNat_add_one_eq_polyCNat 3 k
  have hc4 := polyKNat_add_one_eq_polyCNat 4 k
  have hc5 := polyKNat_add_one_eq_polyCNat 5 k
  have hc6 := polyKNat_add_one_eq_polyCNat 6 k
  rw [polyCNat_def] at hc1 hc2 hc3 hc4 hc5 hc6
  simp only [Nat.reduceMod, one_ne_zero, ↓reduceIte, h1, h2, h3, h4, h5, h6]
    at hc1 hc2 hc3 hc4 hc5 hc6
  refine ⟨polyKNat_zero k, by omega, by omega, by omega, by omega, ?_, by omega⟩
  have hsq : ((2 * k + 1) * (16 * k ^ 2 + 16 * k + 1)) ^ 2 =
      (2 * k + 1) ^ 2 * (16 * k ^ 2 + 16 * k + 1) ^ 2 := by ring
  omega

/-- Shifted Chebyshev relation `2 k_i + 1 = T_{i+1}(2k + 1)` over `ℤ`. -/
theorem two_mul_polyKNat_add_one (i k : ℕ) :
    2 * (polyKNat i k : ℤ) + 1 =
      (Polynomial.Chebyshev.T ℤ (i + 1)).eval (2 * (k : ℤ) + 1) := by
  apply Int.cast_injective (α := ℚ)
  have hrat := congr_arg (Polynomial.eval (k : ℚ)) (two_mul_polyC_sub_one i)
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one,
    ← cast_polyCNat, Polynomial.eval_comp] at hrat
  have hsum : (polyKNat i k : ℤ) + 1 = (polyCNat i k : ℤ) := by
    exact_mod_cast polyKNat_add_one_eq_polyCNat i k
  have hmap := congr_arg (fun p : Polynomial ℚ ↦ p.eval (2 * (k : ℚ) + 1))
    (Polynomial.Chebyshev.map_T (Int.castRingHom ℚ) ((i : ℤ) + 1))
  have hcast : (2 * (k : ℚ) + 1) = (Int.castRingHom ℚ) (2 * (k : ℤ) + 1) := by simp
  rw [Polynomial.eval_map, hcast, Polynomial.eval₂_at_apply, ← hcast] at hmap
  have hmap' : (((Polynomial.Chebyshev.T ℤ ((i : ℤ) + 1)).eval (2 * (k : ℤ) + 1) : ℤ) : ℚ) =
      (Polynomial.Chebyshev.T ℚ ((i : ℤ) + 1)).eval (2 * (k : ℚ) + 1) := hmap
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_one] at hrat
  push_cast; rw [hmap', ← hrat]
  have hsumQ : (polyCNat i k : ℚ) = (polyKNat i k : ℚ) + 1 := by exact_mod_cast hsum.symm
  linarith

/-- Row composition law: entry `j` of row `polyKNat i k` equals entry `(i + 1)(j + 1) - 1` of
row `k`. -/
theorem polyKNat_comp (i j k : ℕ) :
    polyKNat j (polyKNat i k) = polyKNat ((i + 1) * (j + 1) - 1) k := by
  have hZ : 2 * (polyKNat j (polyKNat i k) : ℤ) + 1 =
      2 * (polyKNat ((i + 1) * (j + 1) - 1) k : ℤ) + 1 := by
    rw [two_mul_polyKNat_add_one, two_mul_polyKNat_add_one, two_mul_polyKNat_add_one,
      ← Polynomial.eval_comp, ← Polynomial.Chebyshev.T_mul]
    have hpos : 1 ≤ (i + 1) * (j + 1) := Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos j)
    have hnat : (i + 1) * (j + 1) = ((i + 1) * (j + 1) - 1) + 1 := by omega
    have hZ' : ((i : ℤ) + 1) * ((j : ℤ) + 1) = (((i + 1) * (j + 1) - 1 : ℕ) : ℤ) + 1 := by
      exact_mod_cast hnat
    rw [show ((j : ℤ) + 1) * ((i : ℤ) + 1) = (((i + 1) * (j + 1) - 1 : ℕ) : ℤ) + 1 by linarith]
  omega

/-- If `k'` appears in row `k`, then every entry of row `k'` also appears in row `k`
(`main.tex:390–392`). -/
theorem row_subset_of_mem {k k' : ℕ} (hmem : ∃ i : ℕ, k' = polyKNat i k) :
    {m : ℕ | ∃ j : ℕ, m = polyKNat j k'} ⊆ {m : ℕ | ∃ j : ℕ, m = polyKNat j k} := by
  rintro m ⟨j, rfl⟩; obtain ⟨i, rfl⟩ := hmem
  exact ⟨(i + 1) * (j + 1) - 1, polyKNat_comp i j k⟩

/-- Every entry `polyKNat i k` (`1 ≤ k`) yields a triangular number with the same odd radical as
`triangularNumber k`. -/
theorem oddRad_triangular_polyKNat (i : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    oddRad (triangularNumber (polyKNat i k)) = oddRad (triangularNumber k) := by
  have hsq : IsSquare (k * (k + 1) * polyKNat i k * (polyKNat i k + 1)) := by
    simpa [polyKNat_def, quadraticNumber_def, isSquarePair_iff] using isSquarePair_polyJNat i k
  exact ((isSquare_consec_pair_iff_oddRad_eq hk (one_le_polyKNat hk)).mp hsq).symm

/-- Predicate defining a basic row (`main.tex:394–396`): `k ≥ 1` does not appear in any earlier row
`k' < k`. -/
def IsBasicRow (k : ℕ) : Prop :=
  1 ≤ k ∧ ¬ ∃ k' i : ℕ, 1 ≤ k' ∧ k' < k ∧ k = polyKNat i k'

lemma isBasicRow_def (k : ℕ) :
    IsBasicRow k ↔ 1 ≤ k ∧ ¬ ∃ k' i : ℕ, 1 ≤ k' ∧ k' < k ∧ k = polyKNat i k' := by
  rfl

private lemma exists_pell_of_triangular {k d : ℕ} (hk : 1 ≤ k)
    (hodd : oddRad (triangularNumber k) = d) :
    ∃ sol : Pell.Solution₁ (2 * (d : ℤ)), sol.x = 2 * (k : ℤ) + 1 ∧ 0 < sol.y := by
  obtain ⟨t, ht, hmul⟩ := triangularNumber_eq_oddRad_mul_sq hk
  rw [hodd] at hmul
  have hp := (triangularNumber_eq_mul_sq_iff_pell k d t).mp hmul
  exact ⟨Pell.Solution₁.mk (2 * (k : ℤ) + 1) (2 * (t : ℤ)) hp, rfl,
    by rw [Pell.Solution₁.y_mk]; omega⟩

private lemma polyKNat_strictMono_index {k : ℕ} (hk : 1 ≤ k) :
    StrictMono (fun i ↦ polyKNat i k) := by
  obtain ⟨sol, hsolx, hsoly⟩ := exists_pell_of_triangular hk rfl
  have hmono := PaperLib.NumberTheory.Pell.Solution₁.x_pow_strictMono (a := sol) (by omega) hsoly
  intro i₁ i₂ hi
  have hx := hmono (by omega : i₁ + 1 < i₂ + 1)
  dsimp only at hx
  rw [PaperLib.NumberTheory.Pell.Solution₁.x_pow_eq_chebyshevT,
    PaperLib.NumberTheory.Pell.Solution₁.x_pow_eq_chebyshevT, hsolx] at hx
  push_cast at hx; rw [← two_mul_polyKNat_add_one, ← two_mul_polyKNat_add_one] at hx
  dsimp only; omega

private lemma exists_polyKNat_of_isFundamental_eq {k k₀ : ℕ} (hk : 1 ≤ k)
    {sol₀ : Pell.Solution₁ (2 * (oddRad (triangularNumber k₀) : ℤ))}
    (hfund : Pell.IsFundamental sol₀) (hsol₀ : sol₀.x = 2 * (k₀ : ℤ) + 1)
    (heq : oddRad (triangularNumber k) = oddRad (triangularNumber k₀)) :
    ∃ i : ℕ, k = polyKNat i k₀ := by
  obtain ⟨sol, hsolx, hsoly⟩ := exists_pell_of_triangular hk heq
  obtain ⟨m, hm⟩ := hfund.eq_pow_of_nonneg (a := sol) (by omega) hsoly.le
  have hm0 : m ≠ 0 := by
    rintro rfl
    have h1 := congr_arg Pell.Solution₁.x hm
    rw [pow_zero, Pell.Solution₁.x_one, hsolx] at h1; omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  refine ⟨i, ?_⟩
  have h1 := congr_arg Pell.Solution₁.x hm
  rw [hsolx, PaperLib.NumberTheory.Pell.Solution₁.x_pow_eq_chebyshevT, hsol₀] at h1
  push_cast at h1; rw [← two_mul_polyKNat_add_one] at h1; omega

private lemma isFundamental_cast_oddRad {k₀ d : ℕ} (hodd : oddRad (triangularNumber k₀) = d)
    {sol₀ : Pell.Solution₁ (2 * (d : ℤ))} (hfund : Pell.IsFundamental sol₀) :
    Pell.IsFundamental (Pell.Solution₁.mk sol₀.x sol₀.y (by simpa [hodd] using sol₀.prop) :
        Pell.Solution₁ (2 * (oddRad (triangularNumber k₀) : ℤ))) := by
  let sol₀' : Pell.Solution₁ (2 * (oddRad (triangularNumber k₀) : ℤ)) :=
    Pell.Solution₁.mk sol₀.x sol₀.y (by simpa [hodd] using sol₀.prop)
  have hp := (Pell.pos_generator_iff_fundamental sol₀).mpr hfund
  refine (Pell.pos_generator_iff_fundamental sol₀').mp ⟨hp.1, hp.2.1, fun b ↦ ?_⟩
  let b' : Pell.Solution₁ (2 * (d : ℤ)) := Pell.Solution₁.mk b.x b.y (by simpa [hodd] using b.prop)
  obtain ⟨n, hn | hn⟩ := hp.2.2 b'
  · refine ⟨n, Or.inl (Pell.Solution₁.ext ?_ ?_)⟩
    · simpa [b', sol₀', PaperLib.NumberTheory.Pell.Solution₁.x_zpow_eq_chebyshevT] using
        congr_arg Pell.Solution₁.x hn
    · simpa [b', sol₀', PaperLib.NumberTheory.Pell.Solution₁.y_zpow_eq_mul_chebyshevU] using
        congr_arg Pell.Solution₁.y hn
  · refine ⟨n, Or.inr (Pell.Solution₁.ext ?_ ?_)⟩
    · simpa [b', sol₀', Pell.Solution₁.x_neg,
        PaperLib.NumberTheory.Pell.Solution₁.x_zpow_eq_chebyshevT] using
        congr_arg Pell.Solution₁.x hn
    · simpa [b', sol₀', Pell.Solution₁.y_neg,
        PaperLib.NumberTheory.Pell.Solution₁.y_zpow_eq_mul_chebyshevU] using
        congr_arg Pell.Solution₁.y hn

private lemma le_of_isFundamental_oddRad_eq {k k' : ℕ} (hk' : 1 ≤ k')
    {sol : Pell.Solution₁ (2 * (oddRad (triangularNumber k) : ℤ))}
    (hfund : Pell.IsFundamental sol) (hsol : sol.x = 2 * (k : ℤ) + 1)
    (heq : oddRad (triangularNumber k') = oddRad (triangularNumber k)) : k ≤ k' := by
  obtain ⟨sol', hsolx, _⟩ := exists_pell_of_triangular hk' heq
  have hle_x := hfund.x_le_x (a := sol') (by omega)
  omega

/-- Equivalence between `IsBasicRow k` and `2k + 1` being the `x`-coordinate of the fundamental
solution of `x^2 - 2 d y^2 = 1` for `d = oddRad (triangularNumber k)`. -/
theorem isBasicRow_iff_isFundamental (k : ℕ) :
    IsBasicRow k ↔
      1 ≤ k ∧ ∃ sol : Pell.Solution₁ (2 * (oddRad (triangularNumber k) : ℤ)),
        Pell.IsFundamental sol ∧ sol.x = 2 * (k : ℤ) + 1 := by
  refine ⟨fun ⟨hk, hnb⟩ ↦ ?_, fun ⟨hk, sol, hfund, hsol⟩ ↦ ⟨hk, ?_⟩⟩
  · let d := oddRad (triangularNumber k)
    have hd : 1 ≤ d := oddRad_pos (one_le_triangularNumber hk)
    have hsf : Squarefree d := squarefree_oddRad (one_le_triangularNumber hk)
    have hne : d ≠ 2 := (exists_oddRad_triangular_iff hd hsf).mp ⟨k, hk, rfl⟩
    obtain ⟨sol₀, hfund⟩ := exists_fundamental_pell_two_mul hd hsf hne
    have hpos := (Pell.pos_generator_iff_fundamental sol₀).mpr hfund
    obtain ⟨k₀, t₀, hk₀, _, hkx, hty⟩ :=
      pell_two_mul_pos_solution_nat hsf sol₀ hpos.1 hpos.2.1
    have hp := sol₀.prop; rw [hkx, hty] at hp
    have htri := (triangularNumber_eq_mul_sq_iff_pell k₀ d t₀).mpr hp
    have hodd : oddRad (triangularNumber k₀) = d :=
      (oddRad_unique (one_le_triangularNumber hk₀) hsf
        (by rw [htri, mul_comm] : triangularNumber k₀ = t₀ ^ 2 * d)).symm
    obtain ⟨i, hi⟩ := exists_polyKNat_of_isFundamental_eq hk
      (isFundamental_cast_oddRad hodd hfund) hkx hodd.symm
    obtain ⟨solk, hsolkx, _⟩ := exists_pell_of_triangular hk (rfl : oddRad (triangularNumber k) = d)
    have hle_x := hfund.x_le_x (a := solk) (by omega)
    have hk_eq : k₀ = k := by
      by_contra hne'
      exact hnb ⟨k₀, i, hk₀, by omega, hi⟩
    subst hk_eq; exact ⟨hk, sol₀, hfund, hkx⟩
  · rintro ⟨k', i, hk', hk'lt, rfl⟩
    have hle := le_of_isFundamental_oddRad_eq hk' hfund hsol (oddRad_triangular_polyKNat i hk').symm
    omega

/-- A row `k` is basic if and only if `k ≥ 1` is minimal among all positive indices `k'` sharing
the same triangular odd radical `oddRad (triangularNumber k')`. -/
theorem isBasicRow_iff_minimal (k : ℕ) :
    IsBasicRow k ↔ 1 ≤ k ∧ ∀ k' : ℕ, 1 ≤ k' →
      oddRad (triangularNumber k') = oddRad (triangularNumber k) → k ≤ k' := by
  refine ⟨fun h ↦ ?_, fun ⟨hk, hmin⟩ ↦ ⟨hk, fun ⟨k', i, hk', hk'lt, heq⟩ ↦ ?_⟩⟩
  · obtain ⟨hk, _, hfund, hsol⟩ := (isBasicRow_iff_isFundamental k).mp h
    exact ⟨hk, fun k' hk' heq ↦ le_of_isFundamental_oddRad_eq hk' hfund hsol heq⟩
  · have hle := hmin k' hk' (by rw [heq, oddRad_triangular_polyKNat i hk'])
    omega

/-- Two basic rows with the same triangular odd radical coincide. -/
theorem basicRow_inj_oddRad {k₀ k₁ : ℕ} (h₀ : IsBasicRow k₀) (h₁ : IsBasicRow k₁)
    (heq : oddRad (triangularNumber k₀) = oddRad (triangularNumber k₁)) : k₀ = k₁ := by
  have h01 : k₀ ≤ k₁ := ((isBasicRow_iff_minimal k₀).mp h₀).2 k₁ h₁.1 heq.symm
  have h10 : k₁ ≤ k₀ := ((isBasicRow_iff_minimal k₁).mp h₁).2 k₀ h₀.1 heq
  omega

/-- Concrete non-vacuity and counterexample witnesses for `IsBasicRow`: rows `1` and `2` are basic,
while row `8 = polyKNat 1 1` is not basic. -/
theorem isBasicRow_one_two_not_eight :
    IsBasicRow 1 ∧ IsBasicRow 2 ∧ ¬ IsBasicRow 8 := by
  have h1 : IsBasicRow 1 := (isBasicRow_iff_minimal 1).mpr ⟨le_rfl, fun k' hk' _ ↦ hk'⟩
  have h2 : IsBasicRow 2 := by
    refine (isBasicRow_iff_minimal 2).mpr ⟨by omega, fun k' hk' heq ↦ ?_⟩
    by_contra hlt
    have hk'1 : k' = 1 := by omega
    subst hk'1
    have htri2 : triangularNumber 2 = 3 := by have h := two_mul_triangularNumber 2; omega
    rw [triangularNumber_one, htri2, oddRad_one] at heq
    have hd : (3 : ℕ) ∣ oddRad 3 := (prime_dvd_oddRad_iff (by norm_num) Nat.prime_three).mpr
      (by rw [Nat.Prime.factorization_self Nat.prime_three]; exact odd_one)
    rw [← heq] at hd
    omega
  have h8 : ¬ IsBasicRow 8 := by
    intro h
    have h18 : polyKNat 1 1 = 8 := by
      have hk := (polyK_explicit_zero_to_six 1).2.1
      norm_num at hk; exact hk
    exact h.2 ⟨1, 1, le_rfl, by omega, h18.symm⟩
  exact ⟨h1, h2, h8⟩

private noncomputable def basicRowOfOddRad
    (d : {d : ℕ // 1 ≤ d ∧ Squarefree d ∧ d ≠ 2}) : {k : ℕ // IsBasicRow k} := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ oddRad (triangularNumber k) = d.1 :=
    (exists_oddRad_triangular_iff d.2.1 d.2.2.1).mpr d.2.2.2
  exact ⟨Nat.find hex, (isBasicRow_iff_minimal (Nat.find hex)).mpr
    ⟨(Nat.find_spec hex).1, fun k' hk' heq ↦
      Nat.find_min' hex ⟨hk', heq.trans (Nat.find_spec hex).2⟩⟩⟩

private lemma oddRad_triangular_basicRowOfOddRad
    (d : {d : ℕ // 1 ≤ d ∧ Squarefree d ∧ d ≠ 2}) :
    oddRad (triangularNumber (basicRowOfOddRad d).1) = d.1 := by
  classical
  exact (Nat.find_spec ((exists_oddRad_triangular_iff d.2.1 d.2.2.1).mpr d.2.2.2)).2

/-- Explicit bijection between basic rows `{k : ℕ // IsBasicRow k}` and squarefree positive
integers distinct from `2` (`main.tex:399–403`). -/
noncomputable def basicRowEquivSquarefreeNeTwo :
    {k : ℕ // IsBasicRow k} ≃ {d : ℕ // 1 ≤ d ∧ Squarefree d ∧ d ≠ 2} where
  toFun k :=
    ⟨oddRad (triangularNumber k.1), oddRad_pos (one_le_triangularNumber k.2.1),
      squarefree_oddRad (one_le_triangularNumber k.2.1),
      (exists_oddRad_triangular_iff (oddRad_pos (one_le_triangularNumber k.2.1))
        (squarefree_oddRad (one_le_triangularNumber k.2.1))).mp ⟨k.1, k.2.1, rfl⟩⟩
  invFun := basicRowOfOddRad
  left_inv k := by
    ext; exact basicRow_inj_oddRad (basicRowOfOddRad _).2 k.2 (oddRad_triangular_basicRowOfOddRad _)
  right_inv d := by ext; exact oddRad_triangular_basicRowOfOddRad d

@[simp]
theorem basicRowEquivSquarefreeNeTwo_apply (k : {k : ℕ // IsBasicRow k}) :
    (basicRowEquivSquarefreeNeTwo k).1 = oddRad (triangularNumber k.1) := by rfl

@[simp]
theorem oddRad_triangular_basicRowEquivSquarefreeNeTwo_symm
    (d : {d : ℕ // 1 ≤ d ∧ Squarefree d ∧ d ≠ 2}) :
    oddRad (triangularNumber (basicRowEquivSquarefreeNeTwo.symm d).1) = d.1 :=
  congr_arg Subtype.val (basicRowEquivSquarefreeNeTwo.apply_symm_apply d)

/-- Completeness of basic rows (`main.tex:404–405`): for `1 ≤ k, k'`, `k(k + 1) k'(k' + 1)` is a
perfect square if and only if `k` and `k'` belong to the same basic row `k₀`. -/
theorem isSquarePair_iff_exists_basicRow {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    IsSquare (k * (k + 1) * k' * (k' + 1)) ↔
      ∃ k₀ i j : ℕ, IsBasicRow k₀ ∧ k = polyKNat i k₀ ∧ k' = polyKNat j k₀ := by
  refine ⟨fun hsq ↦ ?_, fun ⟨k₀, i, j, hk₀, hk_eq, hk'_eq⟩ ↦ ?_⟩
  · have hodd := (isSquare_consec_pair_iff_oddRad_eq hk hk').mp hsq
    let d := oddRad (triangularNumber k)
    have hd : 1 ≤ d := oddRad_pos (one_le_triangularNumber hk)
    have hsf : Squarefree d := squarefree_oddRad (one_le_triangularNumber hk)
    have hne : d ≠ 2 := (exists_oddRad_triangular_iff hd hsf).mp ⟨k, hk, rfl⟩
    let k₀Sub := basicRowEquivSquarefreeNeTwo.symm ⟨d, hd, hsf, hne⟩
    have hk₀ : IsBasicRow k₀Sub.1 := k₀Sub.2
    have hodd₀ : oddRad (triangularNumber k₀Sub.1) = d :=
      oddRad_triangular_basicRowEquivSquarefreeNeTwo_symm ⟨d, hd, hsf, hne⟩
    obtain ⟨_, sol₀, hfund, hsol₀⟩ := (isBasicRow_iff_isFundamental k₀Sub.1).mp hk₀
    obtain ⟨i, hi⟩ := exists_polyKNat_of_isFundamental_eq hk hfund hsol₀ hodd₀.symm
    obtain ⟨j, hj⟩ := exists_polyKNat_of_isFundamental_eq hk' hfund hsol₀
      (hodd.symm.trans hodd₀.symm)
    exact ⟨k₀Sub.1, i, j, hk₀, hi, hj⟩
  · subst hk_eq; subst hk'_eq
    refine (isSquare_consec_pair_iff_oddRad_eq hk hk').mpr ?_
    rw [oddRad_triangular_polyKNat i hk₀.1, oddRad_triangular_polyKNat j hk₀.1]

/-- Uniqueness of the basic row and row index representing a given natural number `k`: if
`polyKNat i k₀ = polyKNat j k₁` for basic rows `k₀, k₁`, then `k₀ = k₁` and `i = j`. -/
theorem basicRow_unique_of_eq {k₀ k₁ i j : ℕ} (h₀ : IsBasicRow k₀) (h₁ : IsBasicRow k₁)
    (heq : polyKNat i k₀ = polyKNat j k₁) : k₀ = k₁ ∧ i = j := by
  have hodd : oddRad (triangularNumber k₀) = oddRad (triangularNumber k₁) := by
    rw [← oddRad_triangular_polyKNat i h₀.1, heq, oddRad_triangular_polyKNat j h₁.1]
  have hk_eq : k₀ = k₁ := basicRow_inj_oddRad h₀ h₁ hodd
  subst hk_eq
  exact ⟨rfl, (polyKNat_strictMono_index h₀.1).injective heq⟩

end Papers.arxiv_2508_06598
