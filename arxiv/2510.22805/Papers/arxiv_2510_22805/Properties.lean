module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Shakov,
   "A 2-Regular Sequence That Counts The Divisors of n^2 + 1", arXiv:2510.22805 (v1),
   https://arxiv.org/abs/2510.22805v1 (Journal of Integer Sequences 28 (2025), Article 25.6.2).
   Original paper copyright (c) 2025 Anton Shakov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2510_22805.Sequence

import Mathlib.Data.Nat.Prime.Int

/-!
# Row Averages and Primality Criterion for $n^2 + 1$

This module formalizes the first half of Section 2 (*"Other properties of the sequence"*) of
Anton Shakov, *"A $2$-Regular Sequence That Counts The Divisors of $n^2 + 1$"*
(`arXiv:2510.22805v1`):

- **Row sums and row averages (`Proposition 7`)**:
  - `Papers.arxiv_2510_22805.shakovRowSum`: the sum $r_n := \sum_{2^n \le t < 2^{n+1}} s(t)$ on
    row $n \ge 0$ of the second-component tree, satisfying $r_0 = 0$, $r_1 = 2$,
    $r_{n+2} = 5 r_{n+1} - 2 r_n$ (`Papers.arxiv_2510_22805.shakovRowSum_add_two`), and
    $r_n = 5 r_{n-1} - 2 r_{n-2}$ for $n \ge 2$ (`Papers.arxiv_2510_22805.shakovRowSum_rec_sub`).
  - `Papers.arxiv_2510_22805.shakovRowAvg_eq` (`Proposition 7`, `lines 365–370`): exact
    closed-form formula for the average value on row $n \ge 0$:
    \[
      \frac{1}{2^n} \sum_{2^n \le t < 2^{n+1}} s(t)
      = \frac{(5 + \sqrt{17})^n - (5 - \sqrt{17})^n}{2^{2n - 1} \sqrt{17}}
    \]
    over $\mathbb{R}$.
- **Primality characterization of $n^2 + 1$ (`Proposition 8`)**:
  - `Papers.arxiv_2510_22805.shakovSeq_two_pow` and
    `Papers.arxiv_2510_22805.shakovSeq_two_pow_succ_sub_one`: endpoint evaluations
    $s(2^n) = n$ and $s(2^{n+1} - 1) = n$ for all $n \ge 0$.
  - `Papers.arxiv_2510_22805.not_iff_prime_sq_add_one_zero`: counterexample at $n = 0$ where
    $0^2 + 1 = 1$ is neither prime nor composite while
    $\{m \ge 1 \mid s(m) = 0\} = \{1\} = \{2^0, 2^1 - 1\}$.
  - `Papers.arxiv_2510_22805.prime_sq_add_one_iff_shakovSeq_fiber`,
    `Papers.arxiv_2510_22805.prime_sq_add_one_iff_shakovSeq_set_eq`, and
    `Papers.arxiv_2510_22805.prime_sq_add_one_iff_int_fiber` (`Proposition 8`, `lines 372–380`):
    for every positive integer $n \ge 1$ (and every nonzero integer
    $n \in \mathbb{Z} \setminus \{0\}$ with $n \ge 1$), $n^2 + 1$ is prime if and only if
    $\{m \ge 1 \mid s(m) = n\} = \{2^n, 2^{n+1} - 1\}$ (and across all $n \in \mathbb{N}$ upon
    conjoining $1 \le n$, `Papers.arxiv_2510_22805.prime_sq_add_one_iff_pos_and_fiber`).

## Main declarations

- `Papers.arxiv_2510_22805.shakovRowSum`, `Papers.arxiv_2510_22805.shakovRowSum_zero`,
  `Papers.arxiv_2510_22805.shakovRowSum_one`, `Papers.arxiv_2510_22805.shakovRowSum_add_two`,
  `Papers.arxiv_2510_22805.shakovRowSum_rec_sub`,
  `Papers.arxiv_2510_22805.shakovRowSum_eq_two_mul_lucasU`,
  `Papers.arxiv_2510_22805.shakovRowAvg_eq`
- `Papers.arxiv_2510_22805.shakovTreeNode_two_pow`,
  `Papers.arxiv_2510_22805.shakovTreeNode_two_pow_succ_sub_one`,
  `Papers.arxiv_2510_22805.shakovSeq_two_pow`,
  `Papers.arxiv_2510_22805.shakovSeq_two_pow_succ_sub_one`
- `Papers.arxiv_2510_22805.not_iff_prime_sq_add_one_zero`,
  `Papers.arxiv_2510_22805.prime_sq_add_one_iff_shakovSeq_fiber`,
  `Papers.arxiv_2510_22805.prime_sq_add_one_iff_shakovSeq_set_eq`,
  `Papers.arxiv_2510_22805.prime_sq_add_one_iff_pos_and_fiber`,
  `Papers.arxiv_2510_22805.prime_sq_add_one_iff_int_fiber`

## Source correspondence

- `main.tex` (`arXiv:2510.22805v1`, Section 2):
  - Row sum recurrence (`line 364`) and Proposition 7 (`lines 365–370`):
    `Papers.arxiv_2510_22805.shakovRowSum`, `Papers.arxiv_2510_22805.shakovRowSum_add_two`,
    `Papers.arxiv_2510_22805.shakovRowSum_rec_sub`, `Papers.arxiv_2510_22805.shakovRowAvg_eq`.
  - Proposition 8 (`lines 372–380`): `Papers.arxiv_2510_22805.shakovSeq_two_pow`,
    `Papers.arxiv_2510_22805.shakovSeq_two_pow_succ_sub_one`,
    `Papers.arxiv_2510_22805.not_iff_prime_sq_add_one_zero`,
    `Papers.arxiv_2510_22805.prime_sq_add_one_iff_shakovSeq_fiber`,
    `Papers.arxiv_2510_22805.prime_sq_add_one_iff_shakovSeq_set_eq`,
    `Papers.arxiv_2510_22805.prime_sq_add_one_iff_pos_and_fiber`,
    `Papers.arxiv_2510_22805.prime_sq_add_one_iff_int_fiber`.

## Formalization Notes

- Proposition 8 (`lines 372–380`, `arXiv:2510.22805v1`): the proof partitions $n^2 + 1$ into
  prime and composite cases, leaving $n \ge 1$ implicit (for $n < 0$, $s(m) \ge 0 > n$ makes
  $\{m \ge 1 \mid s(m) = n\} = \emptyset$, while at $n = 0$, $0^2 + 1 = 1$ is neither prime nor
  composite whereas $\{m \ge 1 \mid s(m) = 0\} = \{1\} = \{2^0, 2^{0+1} - 1\}$,
  `Papers.arxiv_2510_22805.not_iff_prime_sq_add_one_zero`). Requiring $n \ge 1$ yields the sharp
  equivalence `Papers.arxiv_2510_22805.prime_sq_add_one_iff_shakovSeq_fiber` (and
  `Papers.arxiv_2510_22805.prime_sq_add_one_iff_int_fiber`).
-/

public section

namespace Papers.arxiv_2510_22805

open scoped ArithmeticFunction.sigma

/-! ### Row sums and Proposition 7 (Row Average Formula) -/

section RowAverage

/-- Sum of `shakovSeq` across row $n \ge 0$ of the second-component tree:
$r_n := \sum_{2^n \le t < 2^{n+1}} s(t)$. -/
def shakovRowSum (n : ℕ) : ℤ :=
  ∑ t ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), shakovSeq t

/-- Definitional unfolding of `Papers.arxiv_2510_22805.shakovRowSum`. -/
theorem shakovRowSum_def (n : ℕ) :
    shakovRowSum n = ∑ t ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), shakovSeq t := by
  rfl

/-- Initial condition $r_0 = 0$. -/
@[simp, grind =]
theorem shakovRowSum_zero : shakovRowSum 0 = 0 := by
  simp [shakovRowSum_def]

/-- Initial condition $r_1 = 2$. -/
@[simp, grind =]
theorem shakovRowSum_one : shakovRowSum 1 = 2 := by
  have hIco : Finset.Ico (2 ^ 1) (2 ^ (1 + 1)) = {2, 3} := by decide
  rw [shakovRowSum_def, hIco]
  simp

private lemma sum_Ico_four_mul_add {M : Type*} [AddCommMonoid M] (A d : ℕ) (f : ℕ → M) :
    (∑ t ∈ Finset.Ico (4 * A) (4 * (A + d)), f t) =
      ∑ k ∈ Finset.Ico A (A + d), (f (4 * k) + f (4 * k + 1) + f (4 * k + 2) + f (4 * k + 3)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit1 : Finset.Ico (4 * A) (4 * (A + (d + 1))) =
        Finset.Ico (4 * A) (4 * (A + d)) ∪
          {4 * (A + d), 4 * (A + d) + 1, 4 * (A + d) + 2, 4 * (A + d) + 3} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Ico (4 * A) (4 * (A + d)))
        {4 * (A + d), 4 * (A + d) + 1, 4 * (A + d) + 2, 4 * (A + d) + 3} := by
      rw [Finset.disjoint_right]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_Ico]
      omega
    rw [hsplit1, Finset.sum_union hdisj, ih]
    have hn1 : 4 * (A + d) ∉
        ({4 * (A + d) + 1, 4 * (A + d) + 2, 4 * (A + d) + 3} : Finset ℕ) := by simp
    have hn2 : 4 * (A + d) + 1 ∉ ({4 * (A + d) + 2, 4 * (A + d) + 3} : Finset ℕ) := by simp
    have hn3 : 4 * (A + d) + 2 ∉ ({4 * (A + d) + 3} : Finset ℕ) := by simp
    have h4 : ∑ x ∈ ({4 * (A + d), 4 * (A + d) + 1, 4 * (A + d) + 2, 4 * (A + d) + 3} :
          Finset ℕ), f x =
        f (4 * (A + d)) + f (4 * (A + d) + 1) + f (4 * (A + d) + 2) +
          f (4 * (A + d) + 3) := by
      rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3,
        Finset.sum_singleton]
      abel
    have hIco : Finset.Ico A (A + (d + 1)) = Insert.insert (A + d) (Finset.Ico A (A + d)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [h4, hIco, Finset.sum_insert (by simp)]
    abel

/-- Splitting a sum over $[4 A, 4 B)$ into its four residue classes modulo $4$. -/
private lemma sum_Ico_four_mul {M : Type*} [AddCommMonoid M] (A B : ℕ) (f : ℕ → M) :
    (∑ t ∈ Finset.Ico (4 * A) (4 * B), f t) =
      ∑ k ∈ Finset.Ico A B, (f (4 * k) + f (4 * k + 1) + f (4 * k + 2) + f (4 * k + 3)) := by
  rcases le_or_gt A B with hAB | hBA
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAB
    exact sum_Ico_four_mul_add A d f
  · have h1 : Finset.Ico (4 * A) (4 * B) = ∅ := Finset.Ico_eq_empty (by omega)
    have h2 : Finset.Ico A B = ∅ := Finset.Ico_eq_empty (by omega)
    simp [h1, h2]

private lemma sum_Ico_two_mul_add {M : Type*} [AddCommMonoid M] (A d : ℕ) (f : ℕ → M) :
    (∑ t ∈ Finset.Ico (2 * A) (2 * (A + d)), f t) =
      ∑ k ∈ Finset.Ico A (A + d), (f (2 * k) + f (2 * k + 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit1 : Finset.Ico (2 * A) (2 * (A + (d + 1))) =
        Finset.Ico (2 * A) (2 * (A + d)) ∪ {2 * (A + d), 2 * (A + d) + 1} := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Ico (2 * A) (2 * (A + d)))
        {2 * (A + d), 2 * (A + d) + 1} := by
      rw [Finset.disjoint_right]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_Ico]
      omega
    rw [hsplit1, Finset.sum_union hdisj, ih, Finset.sum_pair (by omega)]
    have hIco : Finset.Ico A (A + (d + 1)) = Insert.insert (A + d) (Finset.Ico A (A + d)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert (by simp)]
    abel

/-- Splitting a sum over $[2 A, 2 B)$ into even and odd indices. -/
private lemma sum_Ico_two_mul {M : Type*} [AddCommMonoid M] (A B : ℕ) (f : ℕ → M) :
    (∑ t ∈ Finset.Ico (2 * A) (2 * B), f t) =
      ∑ k ∈ Finset.Ico A B, (f (2 * k) + f (2 * k + 1)) := by
  rcases le_or_gt A B with hAB | hBA
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAB
    exact sum_Ico_two_mul_add A d f
  · have h1 : Finset.Ico (2 * A) (2 * B) = ∅ := Finset.Ico_eq_empty (by omega)
    have h2 : Finset.Ico A B = ∅ := Finset.Ico_eq_empty (by omega)
    simp [h1, h2]

/-- Second-order linear recurrence for the row sums $r_n$:
$r_{n + 2} = 5 r_{n + 1} - 2 r_n$ for all $n \in \mathbb{N}$. -/
theorem shakovRowSum_add_two (n : ℕ) :
    shakovRowSum (n + 2) = 5 * shakovRowSum (n + 1) - 2 * shakovRowSum n := by
  have hpow2 : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
  have hpow3 : 2 ^ (n + 2 + 1) = 4 * 2 ^ (n + 1) := by ring
  have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hpow2' : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
  rw [shakovRowSum_def (n + 2), hpow2, hpow3, sum_Ico_four_mul]
  have hcongr : ∑ k ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)),
      (shakovSeq (4 * k) + shakovSeq (4 * k + 1) + shakovSeq (4 * k + 2) +
        shakovSeq (4 * k + 3)) =
      ∑ k ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)),
        (5 * (shakovSeq (2 * k) + shakovSeq (2 * k + 1)) - 2 * shakovSeq k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := le_trans Nat.one_le_two_pow (Finset.mem_Ico.mp hk).1
    rw [shakovSeq_four_mul k, shakovSeq_four_mul_add_one hk1,
      shakovSeq_four_mul_add_two hk1, shakovSeq_four_mul_add_three hk1]
    ring
  rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hr1 : shakovRowSum (n + 1) =
      ∑ k ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), (shakovSeq (2 * k) + shakovSeq (2 * k + 1)) := by
    rw [shakovRowSum_def (n + 1), hpow1, hpow2', sum_Ico_two_mul, ← hpow1]
  rw [hr1, shakovRowSum_def n]

/-- Backward-shifted second-order linear recurrence for the row sums $r_n$:
$r_n = 5 r_{n - 1} - 2 r_{n - 2}$ for all $n \ge 2$. -/
theorem shakovRowSum_rec_sub {n : ℕ} (hn : 2 ≤ n) :
    shakovRowSum n = 5 * shakovRowSum (n - 1) - 2 * shakovRowSum (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 2 + m - 1 = m + 1 := by omega
  have h2 : 2 + m - 2 = m := by omega
  have h3 : 2 + m = m + 2 := by omega
  rw [h1, h2, h3, shakovRowSum_add_two]

/-- Connection to `LinearRecurrence.lucasU`: `shakovRowSum n = 2 * lucasU 5 2 n` in $\mathbb{Z}$. -/
theorem shakovRowSum_eq_two_mul_lucasU (n : ℕ) :
    shakovRowSum n = 2 * LinearRecurrence.lucasU (5 : ℤ) 2 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [shakovRowSum_add_two, LinearRecurrence.lucasU_add_two, ih0, ih1]
    ring

/-- Exact closed-form Binet formula for the average value of $s(t)$ on row $n \ge 0$ of the
second-component tree:
\[
  \frac{1}{2^n} \sum_{2^n \le t < 2^{n+1}} s(t)
  = \frac{(5 + \sqrt{17})^n - (5 - \sqrt{17})^n}{2^{2n - 1} \sqrt{17}}.
\] -/
theorem shakovRowAvg_eq (n : ℕ) :
    (1 / (2 : ℝ) ^ n) * (∑ t ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), (shakovSeq t : ℝ)) =
      ((5 + Real.sqrt 17) ^ n - (5 - Real.sqrt 17) ^ n) /
        ((2 : ℝ) ^ (2 * (n : ℤ) - 1) * Real.sqrt 17) := by
  let α : ℝ := (5 + Real.sqrt 17) / 2
  let β : ℝ := (5 - Real.sqrt 17) / 2
  have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hsum_αβ : α + β = 5 := by simp only [α, β]; ring
  have hmul_αβ : α * β = 2 := by
    simp only [α, β]
    calc
      (5 + Real.sqrt 17) / 2 * ((5 - Real.sqrt 17) / 2)
        = (25 - Real.sqrt 17 ^ 2) / 4 := by ring
      _ = 2 := by rw [hsq17]; norm_num
  have hdiff_αβ : α - β = Real.sqrt 17 := by simp only [α, β]; ring
  have hsqrt_pos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hlucas_cast : ∀ m : ℕ, ((LinearRecurrence.lucasU (5 : ℤ) 2 m : ℤ) : ℝ) =
      LinearRecurrence.lucasU (5 : ℝ) 2 m := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih0 ih1 =>
      rw [LinearRecurrence.lucasU_add_two, LinearRecurrence.lucasU_add_two]
      push_cast
      rw [ih0, ih1]
  have hbinet := LinearRecurrence.sub_mul_lucasU_eq_sub_pow α β n
  rw [hsum_αβ, hmul_αβ, hdiff_αβ] at hbinet
  have hrow_real : (∑ t ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), (shakovSeq t : ℝ)) =
      2 * ((α ^ n - β ^ n) / Real.sqrt 17) := by
    have hcast : (∑ t ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)), (shakovSeq t : ℝ)) =
        (shakovRowSum n : ℝ) := by
      rw [shakovRowSum_def]
      push_cast
      rfl
    rw [hcast, shakovRowSum_eq_two_mul_lucasU, Int.cast_mul, Int.cast_ofNat, hlucas_cast n]
    have hU : LinearRecurrence.lucasU (5 : ℝ) 2 n = (α ^ n - β ^ n) / Real.sqrt 17 := by
      rw [eq_div_iff hsqrt_pos.ne', mul_comm, hbinet]
    rw [hU]
  rw [hrow_real]
  have hα_pow : (5 + Real.sqrt 17) ^ n = (2 : ℝ) ^ n * α ^ n := by
    have h : 5 + Real.sqrt 17 = 2 * α := by simp only [α]; ring
    rw [h, mul_pow]
  have hβ_pow : (5 - Real.sqrt 17) ^ n = (2 : ℝ) ^ n * β ^ n := by
    have h : 5 - Real.sqrt 17 = 2 * β := by simp only [β]; ring
    rw [h, mul_pow]
  have hzpow : (2 : ℝ) ^ (2 * (n : ℤ) - 1) = (2 : ℝ) ^ (2 * n) / 2 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    norm_cast
  have h2pow2n : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by ring
  rw [hα_pow, hβ_pow, hzpow, h2pow2n]
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hsqrt_ne : Real.sqrt 17 ≠ 0 := hsqrt_pos.ne'
  field_simp [h2n_ne, hsqrt_ne]

end RowAverage

/-! ### Proposition 8: Primality Criterion for $n^2 + 1$ -/

section PrimalityCriterion

/-- Leftmost node on row $n$: `shakovTreeNode (2 ^ n) = (1, n)` for all $n \in \mathbb{N}$. -/
theorem shakovTreeNode_two_pow (n : ℕ) : shakovTreeNode (2 ^ n) = (1, n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', shakovTreeNode_two_mul Nat.one_le_two_pow, ih]
    simp

/-- Rightmost node on row $n$: `shakovTreeNode (2 ^ (n + 1) - 1) = (n ^ 2 + 1, n)` for all
$n \in \mathbb{N}$. -/
theorem shakovTreeNode_two_pow_succ_sub_one (n : ℕ) :
    shakovTreeNode (2 ^ (n + 1) - 1) = (n ^ 2 + 1, n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hidx : 2 ^ (n + 2) - 1 = 2 * (2 ^ (n + 1) - 1) + 1 := by
      have h1 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := pow_succ' 2 (n + 1)
      have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      omega
    have hk1 : 1 ≤ 2 ^ (n + 1) - 1 := by
      have h2 : 2 ≤ 2 ^ (n + 1) := by
        rw [pow_succ']
        have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        omega
      omega
    rw [hidx, shakovTreeNode_two_mul_add_one hk1, ih, shakovRight_apply]
    have hpos : 0 < n ^ 2 + 1 := by positivity
    have hdiv1 : (n ^ 2 + 1) / (n ^ 2 + 1) = 1 := Nat.div_self hpos
    have hnum : (n + (n ^ 2 + 1)) ^ 2 + 1 = (n ^ 2 + 1) * ((n + 1) ^ 2 + 1) := by ring
    rw [hdiv1, hnum, Nat.mul_div_cancel_left _ hpos]

/-- Leftmost evaluation $s(2^n) = n$ for all $n \ge 0$. -/
@[simp, grind =]
theorem shakovSeq_two_pow (n : ℕ) : shakovSeq (2 ^ n) = (n : ℤ) := by
  rw [shakovSeq_eq_treeNode_snd Nat.one_le_two_pow, shakovTreeNode_two_pow]

/-- Rightmost evaluation $s(2^{n+1} - 1) = n$ for all $n \ge 0$. -/
@[simp, grind =]
theorem shakovSeq_two_pow_succ_sub_one (n : ℕ) :
    shakovSeq (2 ^ (n + 1) - 1) = (n : ℤ) := by
  have h1 : 1 ≤ 2 ^ (n + 1) - 1 := by
    have h2 : 2 ≤ 2 ^ (n + 1) := by
      rw [pow_succ']
      have h1' : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    omega
  rw [shakovSeq_eq_treeNode_snd h1, shakovTreeNode_two_pow_succ_sub_one]

/-- Counterexample at $n = 0$ showing that the primality equivalence fails without requiring
$n \ge 1$: $0^2 + 1 = 1$ is not prime, yet
$\{m \ge 1 \mid s(m) = 0\} = \{1\} = \{2^0, 2^{0+1} - 1\}$. -/
theorem not_iff_prime_sq_add_one_zero :
    ¬ (Nat.Prime (0 ^ 2 + 1) ↔
        {m : ℕ | 1 ≤ m ∧ shakovSeq m = (0 : ℤ)} = {2 ^ 0, 2 ^ (0 + 1) - 1}) := by
  intro hiff
  have hset : {m : ℕ | 1 ≤ m ∧ shakovSeq m = (0 : ℤ)} = {2 ^ 0, 2 ^ (0 + 1) - 1} := by
    ext m
    simp only [Set.mem_ofPred_eq, pow_zero, zero_add, pow_one,
      Set.insert_eq_of_mem (Set.mem_singleton 1), Set.mem_singleton_iff]
    constructor
    · rintro ⟨hm1, hsm⟩
      have hsm' : shakovSeq m = ((0 : ℕ) : ℤ) := by simpa using hsm
      have hlt : m < 2 ^ (0 + 1) := lt_two_pow_succ_of_shakovSeq_eq hm1 hsm'
      omega
    · rintro rfl
      exact ⟨le_rfl, shakovSeq_one⟩
  exact Nat.not_prime_one (hiff.mpr hset)

private lemma prime_iff_card_divisors_eq_two {N : ℕ} (hN : 2 ≤ N) :
    Nat.Prime N ↔ N.divisors.card = 2 := by
  constructor
  · intro hp
    rw [hp.divisors, Finset.card_pair hp.one_lt.ne]
  · intro hcard
    have hsub : ({1, N} : Finset ℕ) ⊆ N.divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Nat.one_mem_divisors.mpr (by omega)
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hpair_card : ({1, N} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    have heq : N.divisors = {1, N} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hpair_card])).symm
    refine Nat.prime_def.mpr ⟨hN, fun m hm ↦ ?_⟩
    have hmem : m ∈ N.divisors := Nat.mem_divisors.mpr ⟨hm, by omega⟩
    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem

/-- Primality characterization of $n^2 + 1$ for every positive integer $n \ge 1$:
$n^2 + 1$ is prime if and only if $\{m \ge 1 \mid s(m) = n\} = \{2^n, 2^{n+1} - 1\}$. -/
theorem prime_sq_add_one_iff_shakovSeq_fiber {n : ℕ} (hn : 1 ≤ n) :
    Nat.Prime (n ^ 2 + 1) ↔
      {m : ℕ | 1 ≤ m ∧ shakovSeq m = (n : ℤ)} = {2 ^ n, 2 ^ (n + 1) - 1} := by
  have hsub : ({2 ^ n, 2 ^ (n + 1) - 1} : Set ℕ) ⊆
      {m : ℕ | 1 ≤ m ∧ shakovSeq m = (n : ℤ)} := by
    intro m hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl
    · exact ⟨Nat.one_le_two_pow, shakovSeq_two_pow n⟩
    · have h1 : 1 ≤ 2 ^ (n + 1) - 1 := by
        have h2 : 2 ≤ 2 ^ (n + 1) := by
          rw [pow_succ']; have := Nat.one_le_two_pow (n := n); omega
        omega
      exact ⟨h1, shakovSeq_two_pow_succ_sub_one n⟩
  have hne : 2 ^ n ≠ 2 ^ (n + 1) - 1 := by
    have h2 : 2 ≤ 2 ^ n := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_comm 1 k, pow_succ']
      have := Nat.one_le_two_pow (n := k)
      omega
    rw [pow_succ']
    omega
  have hpair_ncard : ({2 ^ n, 2 ^ (n + 1) - 1} : Set ℕ).ncard = 2 := Set.ncard_pair hne
  have hN2 : 2 ≤ n ^ 2 + 1 := by nlinarith
  rw [prime_iff_card_divisors_eq_two hN2, ← ncard_shakovSeq_eq_card_divisors]
  constructor
  · intro hcard
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, hpair_ncard])
      (finite_shakovSeq_fiber n)).symm
  · intro heq
    rw [heq, hpair_ncard]

/-- Unconditional fiber form over $\mathbb{N}$: for every $n \ge 1$ (since $s(0) = 0 \ne n$),
$n^2 + 1$ is prime if and only if $\{m \in \mathbb{N} \mid s(m) = n\} = \{2^n, 2^{n+1} - 1\}$. -/
theorem prime_sq_add_one_iff_shakovSeq_set_eq {n : ℕ} (hn : 1 ≤ n) :
    Nat.Prime (n ^ 2 + 1) ↔
      {m : ℕ | shakovSeq m = (n : ℤ)} = {2 ^ n, 2 ^ (n + 1) - 1} := by
  have heq_set : {m : ℕ | shakovSeq m = (n : ℤ)} = {m : ℕ | 1 ≤ m ∧ shakovSeq m = (n : ℤ)} := by
    ext m
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hm ↦ ⟨?_, hm⟩, fun h ↦ h.2⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · simp at hm; omega
    · exact Nat.pos_of_ne_zero hm0
  rw [heq_set, prime_sq_add_one_iff_shakovSeq_fiber hn]

/-- All-$n \in \mathbb{N}$ equivalence: $n^2 + 1$ is prime if and only if $1 \le n$ and
$\{m \ge 1 \mid s(m) = n\} = \{2^n, 2^{n+1} - 1\}$. -/
theorem prime_sq_add_one_iff_pos_and_fiber (n : ℕ) :
    Nat.Prime (n ^ 2 + 1) ↔
      1 ≤ n ∧ {m : ℕ | 1 ≤ m ∧ shakovSeq m = (n : ℤ)} = {2 ^ n, 2 ^ (n + 1) - 1} := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Nat.not_prime_one]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    simp [hn1, prime_sq_add_one_iff_shakovSeq_fiber hn1]

/-- Integer-binder formulation of the primality criterion: for every integer $n \ge 1$,
$n^2 + 1$ is prime in $\mathbb{Z}$ if and only if
$\{m \ge 1 \mid s(m) = n\} = \{2^{n.\mathrm{toNat}}, 2^{n.\mathrm{toNat} + 1} - 1\}$. -/
theorem prime_sq_add_one_iff_int_fiber {n : ℤ} (hn : 1 ≤ n) :
    Prime (n ^ 2 + 1) ↔
      {m : ℕ | 1 ≤ m ∧ shakovSeq m = n} = {2 ^ n.toNat, 2 ^ (n.toNat + 1) - 1} := by
  have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hn_nat : 1 ≤ n.toNat := by omega
  have hsq : n ^ 2 + 1 = ((n.toNat ^ 2 + 1 : ℕ) : ℤ) := by
    push_cast
    rw [hn_eq]
  rw [hsq, ← Nat.prime_iff_prime_int]
  conv_rhs => rw [← hn_eq]
  exact prime_sq_add_one_iff_shakovSeq_fiber hn_nat

end PrimalityCriterion

end Papers.arxiv_2510_22805
