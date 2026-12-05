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

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2510_22805.Properties

/-!
# The Fibonacci Path, Compositeness of $F_n^2 + 1$, and Row Maxima

This module formalizes the Fibonacci-path results of Section 2 (*"Other properties of the
sequence"*) of Anton Shakov, *"A $2$-Regular Sequence That Counts The Divisors of $n^2 + 1$"*
(`arXiv:2510.22805v1`):

- **Fibonacci path (`Proposition 9`)**:
  - `Papers.arxiv_2510_22805.shakovFib`: the paper's $1$-indexed Fibonacci sequence
    $F_n = \mathrm{Nat.fib}(n - 1)$ satisfying $F_1 = 0$, $F_2 = 1$, and
    $F_{n+1} = F_n + F_{n-1}$ (`line 511`).
  - `Papers.arxiv_2510_22805.shakovFibIndex`: the $1$-indexed path sequence $a(n)$
    (`lines 513–523`).
  - `Papers.arxiv_2510_22805.shakovSeq_shakovFibIndex`
    (`Proposition 9`, `lines 512–534`): $s(a(n)) = F_n$ for all $n \ge 1$.
  - `Papers.arxiv_2510_22805.posToTreePath_shakovFibIndex_cycle` (`Figure 7`, `lines 388–455`):
    four-direction tree-path cycle along $a(4k+1), \dots, a(4k+5)$.
  - `Papers.arxiv_2510_22805.shakovFib_children_cases` (`Figures 8–9`, `lines 457–509`):
    two-case Fibonacci children and grandchildren configuration.
- **Compositeness of $F_n^2 + 1$ and Cassini factorizations (`Corollary 10`)**:
  - `Papers.arxiv_2510_22805.composite_shakovFib_sq_add_one` (`Corollary 10`, `lines 536–542`):
    for every $n > 4$, $F_n^2 + 1 \ge 2$ and $F_n^2 + 1$ is not prime, proved via the interior
    tree witness $a(n)$ (`Papers.arxiv_2510_22805.shakovFibIndex_notMem_endpoints`).
  - `Papers.arxiv_2510_22805.not_cassini_unshifted_shakovFib`,
    `Papers.arxiv_2510_22805.cassini_shakovFib`,
    `Papers.arxiv_2510_22805.odd_sq_add_one_shakovFib`, and
    `Papers.arxiv_2510_22805.even_sq_add_one_shakovFib` (`line 544`):
    $1$-indexed Cassini identity $F_{n-1} F_{n+1} - F_n^2 = (-1)^{n-1}$ and factorizations
    $F_{2k+1}^2 + 1 = F_{2k} F_{2k+2}$ ($k \ge 1$) and $F_{2k}^2 + 1 = F_{2k-2} F_{2k+2}$
    ($k \ge 2$).
- **Row maxima (`Corollary 11`)**:
  - `Papers.arxiv_2510_22805.not_isGreatest_shakovSeq_row_two`: counterexample at row $n = 2$
    ($2^2 \le t < 2^3$, entries $2, 3, 3, 2$), where the largest integer is $3 = F_5$ rather
    than $F_4 = 2$ (and under $1$-indexed rows where the second row is $[1, 1]$, $F_4 = 2$ does
    not appear on that row).
  - `Papers.arxiv_2510_22805.shakovSeq_le_shakovFib_two_mul_add_one`,
    `Papers.arxiv_2510_22805.isGreatest_shakovSeq_row`,
    `Papers.arxiv_2510_22805.sup'_shakovSeq_row_eq_shakovFib`,
    `Papers.arxiv_2510_22805.shakovZigzagPath`,
    `Papers.arxiv_2510_22805.snd_shakovTreeWalk_shakovZigzagPath`,
    `Papers.arxiv_2510_22805.shakovSeq_treePathToPos_shakovZigzagPath`
    (`Corollary 11`, `lines 546–552`, repaired index): for every row $n \ge 0$ of the
    second-component tree ($2^n \le t < 2^{n+1}$), the largest integer on row $n$ is
    $F_{2n + 1} = \mathrm{Nat.fib}(2n)$, achieved by both alternating zigzag paths $LRLR\cdots$
    and $RLRL\cdots$ (and under $1$-indexed rows where the $m$-th row is $2^{m-1} \le t < 2^m$
    for $m \ge 1$, the largest integer is $F_{2m - 1}$,
    `Papers.arxiv_2510_22805.isGreatest_shakovSeq_oneIndexedRow`).

## Main declarations

- `Papers.arxiv_2510_22805.shakovFib`, `Papers.arxiv_2510_22805.shakovFib_one`,
  `Papers.arxiv_2510_22805.shakovFib_two`, `Papers.arxiv_2510_22805.shakovFib_add_two`,
  `Papers.arxiv_2510_22805.shakovFib_succ_eq_fib`
- `Papers.arxiv_2510_22805.shakovFibIndex`, `Papers.arxiv_2510_22805.shakovFibIndex_one`,
  `Papers.arxiv_2510_22805.shakovFibIndex_four_mul`,
  `Papers.arxiv_2510_22805.shakovFibIndex_four_mul_add_one`,
  `Papers.arxiv_2510_22805.shakovFibIndex_four_mul_add_two`,
  `Papers.arxiv_2510_22805.shakovFibIndex_four_mul_add_three`,
  `Papers.arxiv_2510_22805.shakovFibIndex_cycle`,
  `Papers.arxiv_2510_22805.shakovSeq_shakovFibIndex`,
  `Papers.arxiv_2510_22805.posToTreePath_shakovFibIndex_cycle`,
  `Papers.arxiv_2510_22805.shakovFib_children_cases`
- `Papers.arxiv_2510_22805.shakovFibIndex_strict_row_bounds`,
  `Papers.arxiv_2510_22805.shakovFibIndex_notMem_endpoints`,
  `Papers.arxiv_2510_22805.composite_shakovFib_sq_add_one`
- `Papers.arxiv_2510_22805.not_cassini_unshifted_shakovFib`,
  `Papers.arxiv_2510_22805.cassini_shakovFib`,
  `Papers.arxiv_2510_22805.odd_sq_add_one_shakovFib`,
  `Papers.arxiv_2510_22805.even_sq_add_one_shakovFib`
- `Papers.arxiv_2510_22805.not_isGreatest_shakovSeq_row_two`,
  `Papers.arxiv_2510_22805.shakovSeq_le_shakovFib_two_mul_add_one`,
  `Papers.arxiv_2510_22805.isGreatest_shakovSeq_row`,
  `Papers.arxiv_2510_22805.sup'_shakovSeq_row_eq_shakovFib`,
  `Papers.arxiv_2510_22805.isGreatest_shakovSeq_oneIndexedRow`
- `Papers.arxiv_2510_22805.shakovZigzagPath`,
  `Papers.arxiv_2510_22805.shakovZigzagPath_map_not`,
  `Papers.arxiv_2510_22805.snd_shakovTreeWalk_shakovZigzagPath`,
  `Papers.arxiv_2510_22805.shakovSeq_treePathToPos_shakovZigzagPath`

## Source correspondence

- `main.tex` (`arXiv:2510.22805v1`, Section 2):
  - Proposition 9 (`\label{fibonacci_prop}`, `lines 512–534`) and Figures 7–9 (`lines 388–509`):
    `Papers.arxiv_2510_22805.shakovFib`, `Papers.arxiv_2510_22805.shakovFibIndex`,
    `Papers.arxiv_2510_22805.shakovSeq_shakovFibIndex`,
    `Papers.arxiv_2510_22805.posToTreePath_shakovFibIndex_cycle`,
    `Papers.arxiv_2510_22805.shakovFib_children_cases`.
  - Corollary 10 and post-proof remark (`lines 536–544`):
    `Papers.arxiv_2510_22805.composite_shakovFib_sq_add_one`,
    `Papers.arxiv_2510_22805.not_cassini_unshifted_shakovFib`,
    `Papers.arxiv_2510_22805.cassini_shakovFib`,
    `Papers.arxiv_2510_22805.odd_sq_add_one_shakovFib`,
    `Papers.arxiv_2510_22805.even_sq_add_one_shakovFib`.
  - Corollary 11 (`lines 546–552`): `Papers.arxiv_2510_22805.not_isGreatest_shakovSeq_row_two`,
    `Papers.arxiv_2510_22805.shakovSeq_le_shakovFib_two_mul_add_one`,
    `Papers.arxiv_2510_22805.isGreatest_shakovSeq_row`,
    `Papers.arxiv_2510_22805.sup'_shakovSeq_row_eq_shakovFib`,
    `Papers.arxiv_2510_22805.isGreatest_shakovSeq_oneIndexedRow`,
    `Papers.arxiv_2510_22805.shakovZigzagPath`,
    `Papers.arxiv_2510_22805.snd_shakovTreeWalk_shakovZigzagPath`,
    `Papers.arxiv_2510_22805.shakovSeq_treePathToPos_shakovZigzagPath`.

## Formalization Notes

- Post-Corollary 10 remark (`line 544`, `arXiv:2510.22805v1`): the paper defines $F_1 = 0$,
  $F_2 = 1$ (`line 511`, so $F_n = \mathrm{fib}(n - 1)$), whereas the remark quotes the $0$-indexed
  parity forms $F_{n-1} F_{n+1} - F_n^2 = (-1)^n$ (for $n = 2k$) and
  $F_{2k-1} F_{2k+3} - F_{2k+1}^2 = 1$ (for $n = 2k + 1$). Under $F_1 = 0, F_2 = 1$, the index
  shift flips the parity (`Papers.arxiv_2510_22805.not_cassini_unshifted_shakovFib`), giving
  $F_{n-1} F_{n+1} - F_n^2 = (-1)^{n-1}$ (`Papers.arxiv_2510_22805.cassini_shakovFib`),
  $F_{2k} F_{2k+2} - F_{2k+1}^2 = 1$ (`Papers.arxiv_2510_22805.odd_sq_add_one_shakovFib`), and
  $F_{2k-2} F_{2k+2} - F_{2k}^2 = 1$ (`Papers.arxiv_2510_22805.even_sq_add_one_shakovFib`).
- Corollary 11 (`lines 546–552`, `arXiv:2510.22805v1`): Section 2 indexes rows of the
  second-component tree by $n \ge 0$ (`line 364`: $r_n := \sum_{2^n \le t < 2^{n+1}} s(t)$), and
  defines $F_1 = 0, F_2 = 1, F_3 = 1, F_4 = 2, F_5 = 3$ (`line 511`). Under these conventions, row
  $n = 2$ ($4 \le t < 8$, entries $2, 3, 3, 2$) has maximum $3 = F_5 \ne F_4 = 2$
  (`Papers.arxiv_2510_22805.not_isGreatest_shakovSeq_row_two`), and in general for every row
  $n \ge 0$ the largest integer on row $n$ is $F_{2n + 1} = \mathrm{fib}(2n)$
  (`Papers.arxiv_2510_22805.isGreatest_shakovSeq_row`), or $F_{2m - 1}$ on the $m$-th $1$-indexed
  row $2^{m-1} \le t < 2^m$ (`Papers.arxiv_2510_22805.isGreatest_shakovSeq_oneIndexedRow`).
-/

public section

namespace Papers.arxiv_2510_22805

/-! ### Proposition 9 and Corollary 10: The Fibonacci Path and Compositeness of $F_n^2 + 1$ -/

section FibonacciPath

/-- $1$-indexed Fibonacci sequence $F_n$: $F_1 = 0$, $F_2 = 1$, and
$F_{n+1} = F_n + F_{n-1}$ for $n \ge 2$, related to Mathlib's $0$-indexed `Nat.fib` by
$F_n = \mathrm{Nat.fib}(n - 1)$ for all $n \ge 1$ (with `shakovFib 0 = 0`). -/
def shakovFib (n : ℕ) : ℕ :=
  Nat.fib (n - 1)

/-- Definitional unfolding of `Papers.arxiv_2510_22805.shakovFib`. -/
theorem shakovFib_def (n : ℕ) : shakovFib n = Nat.fib (n - 1) := by
  rfl

/-- Initial condition $F_1 = 0$. -/
@[simp, grind =]
theorem shakovFib_one : shakovFib 1 = 0 := by
  simp [shakovFib_def]

/-- Initial condition $F_2 = 1$. -/
@[simp, grind =]
theorem shakovFib_two : shakovFib 2 = 1 := by
  simp [shakovFib_def]

@[simp, grind =]
theorem shakovFib_three : shakovFib 3 = 1 := by
  simp [shakovFib_def]

/-- Evaluation $F_4 = 2$. -/
@[simp, grind =]
theorem shakovFib_four : shakovFib 4 = 2 := by
  rw [shakovFib_def]
  decide

/-- Fibonacci recurrence $F_{n + 2} = F_{n + 1} + F_n$ for all $n \ge 1$. -/
theorem shakovFib_add_two {n : ℕ} (hn : 1 ≤ n) :
    shakovFib (n + 2) = shakovFib (n + 1) + shakovFib n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [shakovFib_def]
  have h1 : 1 + m + 2 - 1 = m + 2 := by omega
  have h2 : 1 + m + 1 - 1 = m + 1 := by omega
  have h3 : 1 + m - 1 = m := by omega
  rw [h1, h2, h3, Nat.fib_add_two, add_comm]

/-- Bridge to Mathlib's `Nat.fib`: $F_{m + 1} = \mathrm{Nat.fib}(m)$ for all $m \in \mathbb{N}$. -/
@[grind =]
theorem shakovFib_succ_eq_fib (m : ℕ) : shakovFib (m + 1) = Nat.fib m := by
  rw [shakovFib_def, Nat.add_sub_cancel]

/-- The $1$-indexed path sequence $a(n)$, defined by $a(1) = 1$,
$a(4k) = 2 a(4k - 1)$, $a(4k + 1) = a(4k) + 1$, $a(4k + 2) = 2 a(4k + 1) + 1$, and
$a(4k + 3) = a(4k + 2) - 1$ for $n \ge 2$ (extended with $a(0) = 0$). -/
def shakovFibIndex : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    match (n + 2) % 4 with
    | 0 => 2 * shakovFibIndex (n + 1)
    | 1 => shakovFibIndex (n + 1) + 1
    | 2 => 2 * shakovFibIndex (n + 1) + 1
    | _ => shakovFibIndex (n + 1) - 1

@[simp, grind =]
theorem shakovFibIndex_zero : shakovFibIndex 0 = 0 := by
  rfl

/-- Initial condition $a(1) = 1$. -/
@[simp, grind =]
theorem shakovFibIndex_one : shakovFibIndex 1 = 1 := by
  rfl

/-- Case $n = 4k$ ($k \ge 1$): $a(4k) = 2 a(4k - 1)$. -/
theorem shakovFibIndex_four_mul {k : ℕ} (hk : 1 ≤ k) :
    shakovFibIndex (4 * k) = 2 * shakovFibIndex (4 * k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : 4 * (1 + m) = (4 * m + 2) + 2 := by omega
  have h2 : 4 * (1 + m) - 1 = 4 * m + 3 := by omega
  have hmod : (4 * m + 2 + 2) % 4 = 0 := by omega
  rw [h2, h1, shakovFibIndex]
  simp [hmod]

/-- Case $n = 4k + 1$ ($k \ge 1$): $a(4k + 1) = a(4k) + 1$. -/
theorem shakovFibIndex_four_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    shakovFibIndex (4 * k + 1) = shakovFibIndex (4 * k) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 : 4 * (1 + m) + 1 = (4 * m + 3) + 2 := by omega
  have h2 : 4 * (1 + m) = 4 * m + 4 := by omega
  have hmod : (4 * m + 3 + 2) % 4 = 1 := by omega
  rw [h1, h2, shakovFibIndex]
  simp [hmod]

/-- Case $n = 4k + 2$: $a(4k + 2) = 2 a(4k + 1) + 1$ for all $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem shakovFibIndex_four_mul_add_two (k : ℕ) :
    shakovFibIndex (4 * k + 2) = 2 * shakovFibIndex (4 * k + 1) + 1 := by
  have h1 : 4 * k + 2 = (4 * k) + 2 := by omega
  have hmod : (4 * k + 2) % 4 = 2 := by omega
  rw [h1, shakovFibIndex]
  simp [hmod]

/-- Case $n = 4k + 3$: $a(4k + 3) = a(4k + 2) - 1$ for all $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem shakovFibIndex_four_mul_add_three (k : ℕ) :
    shakovFibIndex (4 * k + 3) = shakovFibIndex (4 * k + 2) - 1 := by
  have h1 : 4 * k + 3 = (4 * k + 1) + 2 := by omega
  have hmod : (4 * k + 1 + 2) % 4 = 3 := by omega
  rw [h1, shakovFibIndex]
  simp [hmod]

/-- Pairing identity across modulo-$4$ cycles: for every $k \in \mathbb{N}$:
- $a(4k + 2) = 2 a(4k + 1) + 1$,
- $a(4k + 3) = 2 a(4k + 1)$,
- $a(4k + 4) = 4 a(4k + 1)$,
- $a(4k + 5) = 4 a(4k + 1) + 1$. -/
theorem shakovFibIndex_cycle (k : ℕ) :
    shakovFibIndex (4 * k + 2) = 2 * shakovFibIndex (4 * k + 1) + 1 ∧
      shakovFibIndex (4 * k + 3) = 2 * shakovFibIndex (4 * k + 1) ∧
      shakovFibIndex (4 * k + 4) = 4 * shakovFibIndex (4 * k + 1) ∧
      shakovFibIndex (4 * k + 5) = 4 * shakovFibIndex (4 * k + 1) + 1 := by
  have h2 := shakovFibIndex_four_mul_add_two k
  have h3 : shakovFibIndex (4 * k + 3) = 2 * shakovFibIndex (4 * k + 1) := by
    rw [shakovFibIndex_four_mul_add_three, h2, Nat.add_sub_cancel]
  have h4 : shakovFibIndex (4 * k + 4) = 4 * shakovFibIndex (4 * k + 1) := by
    have hidx : 4 * k + 4 = 4 * (k + 1) := by ring
    have hsub : 4 * (k + 1) - 1 = 4 * k + 3 := by omega
    rw [hidx, shakovFibIndex_four_mul (Nat.succ_pos k), hsub, h3]
    ring
  have h5 : shakovFibIndex (4 * k + 5) = 4 * shakovFibIndex (4 * k + 1) + 1 := by
    have hidx : 4 * k + 5 = 4 * (k + 1) + 1 := by ring
    have hidx4 : 4 * (k + 1) = 4 * k + 4 := by ring
    rw [hidx, shakovFibIndex_four_mul_add_one (Nat.succ_pos k), hidx4, h4]
  exact ⟨h2, h3, h4, h5⟩

/-- Positivity $a(n) \ge 1$ for all $n \ge 1$. -/
theorem one_le_shakovFibIndex {n : ℕ} (hn : 1 ≤ n) : 1 ≤ shakovFibIndex n := by
  have hpos_4k1 : ∀ k, 1 ≤ shakovFibIndex (4 * k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h5 := (shakovFibIndex_cycle k).2.2.2
      have hidx : 4 * (k + 1) + 1 = 4 * k + 5 := by ring
      rw [hidx, h5]
      omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hmod : (1 + m) % 4 = 1 ∨ (1 + m) % 4 = 2 ∨ (1 + m) % 4 = 3 ∨ (1 + m) % 4 = 0 := by omega
  rcases hmod with h1 | h2 | h3 | h0
  · have hq : 1 + m = 4 * ((1 + m) / 4) + 1 := by omega
    rw [hq]
    exact hpos_4k1 _
  · have hq : 1 + m = 4 * ((1 + m) / 4) + 2 := by omega
    rw [hq, (shakovFibIndex_cycle _).1]
    omega
  · have hq : 1 + m = 4 * ((1 + m) / 4) + 3 := by omega
    rw [hq, (shakovFibIndex_cycle _).2.1]
    have := hpos_4k1 ((1 + m) / 4)
    omega
  · have hq : 1 + m = 4 * ((1 + m - 4) / 4) + 4 := by omega
    rw [hq, (shakovFibIndex_cycle _).2.2.1]
    have := hpos_4k1 ((1 + m - 4) / 4)
    omega

/-- Simultaneous induction step along the four-direction Fibonacci path:
for every $k \in \mathbb{N}$,
- $s(a(4k + 1)) = F_{4k + 1}$,
- $s(a(4k + 2)) = F_{4k + 2}$,
- $s(a(4k + 3)) = F_{4k + 3}$,
- $s(a(4k + 4)) = F_{4k + 4}$. -/
private lemma shakovSeq_shakovFibIndex_block (k : ℕ) :
    shakovSeq (shakovFibIndex (4 * k + 1)) = (shakovFib (4 * k + 1) : ℤ) ∧
      shakovSeq (shakovFibIndex (4 * k + 2)) = (shakovFib (4 * k + 2) : ℤ) ∧
      shakovSeq (shakovFibIndex (4 * k + 3)) = (shakovFib (4 * k + 3) : ℤ) ∧
      shakovSeq (shakovFibIndex (4 * k + 4)) = (shakovFib (4 * k + 4) : ℤ) := by
  induction k with
  | zero =>
    have ha2 : shakovFibIndex 2 = 3 := by rfl
    have ha3 : shakovFibIndex 3 = 2 := by rfl
    have ha4 : shakovFibIndex 4 = 4 := (shakovFibIndex_cycle 0).2.2.1
    have hs4 : shakovSeq 4 = 2 := by simpa using shakovSeq_four_mul 1
    simp [ha2, ha3, ha4, hs4]
  | succ k ih =>
    obtain ⟨_, ih2, ih3, ih4⟩ := ih
    obtain ⟨hc2, hc3, hc4, hc5⟩ := shakovFibIndex_cycle k
    obtain ⟨hd2, hd3, hd4, _⟩ := shakovFibIndex_cycle (k + 1)
    let m := shakovFibIndex (4 * k + 1)
    have hm1 : 1 ≤ m := one_le_shakovFibIndex (by omega)
    have h_a5 : shakovFibIndex (4 * (k + 1) + 1) = 4 * m + 1 := by
      have hidx : 4 * (k + 1) + 1 = 4 * k + 5 := by ring
      rw [hidx, hc5]
    have h_s5 : shakovSeq (shakovFibIndex (4 * (k + 1) + 1)) = (shakovFib (4 * k + 5) : ℤ) := by
      have h2m_eq : 2 * m = shakovFibIndex (4 * k + 3) := hc3.symm
      have h2m1_eq : 2 * m + 1 = shakovFibIndex (4 * k + 2) := hc2.symm
      rw [h_a5, shakovSeq_four_mul_add_one hm1, h2m1_eq, h2m_eq, ih3, ih2]
      simp only [shakovFib_succ_eq_fib]
      have hfib3 : Nat.fib (4 * k + 3) = Nat.fib (4 * k + 1) + Nat.fib (4 * k + 2) :=
        Nat.fib_add_two
      have hfib4 : Nat.fib (4 * k + 4) = Nat.fib (4 * k + 2) + Nat.fib (4 * k + 3) :=
        Nat.fib_add_two
      rw [hfib4, hfib3]
      push_cast
      ring
    let p := shakovFibIndex (4 * (k + 1) + 1)
    have hp_eq : p = 4 * m + 1 := h_a5
    have h2m_pos : 1 ≤ 2 * m := by omega
    have h_s5' : shakovSeq (shakovFibIndex (4 * k + 5)) = (shakovFib (4 * k + 5) : ℤ) := by
      simpa [show 4 * (k + 1) + 1 = 4 * k + 5 by ring] using h_s5
    have h4m1_eq : 4 * m + 1 = shakovFibIndex (4 * k + 5) := hc5.symm
    have h4m_eq : 4 * m = shakovFibIndex (4 * k + 4) := hc4.symm
    have h2m_eq : 2 * m = shakovFibIndex (4 * k + 3) := hc3.symm
    have h_s6 : shakovSeq (shakovFibIndex (4 * (k + 1) + 2)) = (shakovFib (4 * k + 6) : ℤ) := by
      rw [hd2]
      have h2p1 : 2 * p + 1 = 4 * (2 * m) + 3 := by rw [hp_eq]; ring
      have h2_2m1 : 2 * (2 * m) + 1 = 4 * m + 1 := by ring
      rw [h2p1, shakovSeq_four_mul_add_three h2m_pos, h2_2m1, h4m1_eq, h2m_eq, h_s5', ih3]
      simp only [shakovFib_succ_eq_fib]
      have hfib4 : Nat.fib (4 * k + 4) = Nat.fib (4 * k + 2) + Nat.fib (4 * k + 3) :=
        Nat.fib_add_two
      have hfib5 : Nat.fib (4 * k + 5) = Nat.fib (4 * k + 3) + Nat.fib (4 * k + 4) :=
        Nat.fib_add_two
      rw [hfib5, hfib4]
      push_cast
      ring
    have h_s7 : shakovSeq (shakovFibIndex (4 * (k + 1) + 3)) = (shakovFib (4 * k + 7) : ℤ) := by
      rw [hd3]
      have h2p : 2 * p = 4 * (2 * m) + 2 := by rw [hp_eq]; ring
      have h2_2m1 : 2 * (2 * m) + 1 = 4 * m + 1 := by ring
      have h2_2m : 2 * (2 * m) = 4 * m := by ring
      rw [h2p, shakovSeq_four_mul_add_two h2m_pos, h2_2m1, h2_2m, h4m1_eq, h4m_eq, h_s5', ih4]
      simp only [shakovFib_succ_eq_fib]
      have hfib5 : Nat.fib (4 * k + 5) = Nat.fib (4 * k + 3) + Nat.fib (4 * k + 4) :=
        Nat.fib_add_two
      have hfib6 : Nat.fib (4 * k + 6) = Nat.fib (4 * k + 4) + Nat.fib (4 * k + 5) :=
        Nat.fib_add_two
      rw [hfib6, hfib5]
      push_cast
      ring
    have h_s8 : shakovSeq (shakovFibIndex (4 * (k + 1) + 4)) = (shakovFib (4 * k + 8) : ℤ) := by
      have h2p_eq : 2 * p = shakovFibIndex (4 * (k + 1) + 3) := hd3.symm
      rw [hd4, shakovSeq_four_mul p, h2p_eq, h_s7, h_s5]
      simp only [shakovFib_succ_eq_fib]
      have hfib6 : Nat.fib (4 * k + 6) = Nat.fib (4 * k + 4) + Nat.fib (4 * k + 5) :=
        Nat.fib_add_two
      have hfib7 : Nat.fib (4 * k + 7) = Nat.fib (4 * k + 5) + Nat.fib (4 * k + 6) :=
        Nat.fib_add_two
      rw [hfib7, hfib6]
      push_cast
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [show 4 * (k + 1) + 1 = 4 * k + 5 by ring] using h_s5
    · simpa [show 4 * (k + 1) + 2 = 4 * k + 6 by ring] using h_s6
    · simpa [show 4 * (k + 1) + 3 = 4 * k + 7 by ring] using h_s7
    · simpa [show 4 * (k + 1) + 4 = 4 * k + 8 by ring] using h_s8

/-- Evaluation along the Fibonacci path: for every $n \ge 1$, $s(a(n)) = F_n$. -/
theorem shakovSeq_shakovFibIndex {n : ℕ} (hn : 1 ≤ n) :
    shakovSeq (shakovFibIndex n) = (shakovFib n : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hmod : (1 + m) % 4 = 1 ∨ (1 + m) % 4 = 2 ∨ (1 + m) % 4 = 3 ∨ (1 + m) % 4 = 0 := by omega
  rcases hmod with h1 | h2 | h3 | h0
  · have hq : 1 + m = 4 * ((1 + m) / 4) + 1 := by omega
    rw [hq]
    exact (shakovSeq_shakovFibIndex_block ((1 + m) / 4)).1
  · have hq : 1 + m = 4 * ((1 + m) / 4) + 2 := by omega
    rw [hq]
    exact (shakovSeq_shakovFibIndex_block ((1 + m) / 4)).2.1
  · have hq : 1 + m = 4 * ((1 + m) / 4) + 3 := by omega
    rw [hq]
    exact (shakovSeq_shakovFibIndex_block ((1 + m) / 4)).2.2.1
  · have hq : 1 + m = 4 * ((1 + m - 4) / 4) + 4 := by omega
    rw [hq]
    exact (shakovSeq_shakovFibIndex_block ((1 + m - 4) / 4)).2.2.2

/-- Exact dyadic row bounds for `shakovFibIndex`: for every $k \ge 1$, $a(4k+1), a(4k+2), a(4k+3),
a(4k+4)$ lie strictly between the row endpoints $2^r$ and $2^{r+1} - 1$. -/
theorem shakovFibIndex_strict_row_bounds :
    ∀ k : ℕ,
      (1 ≤ k → 2 ^ (2 * k) < shakovFibIndex (4 * k + 1) ∧
          shakovFibIndex (4 * k + 1) < 2 ^ (2 * k + 1) - 1) ∧
      (1 ≤ k → 2 ^ (2 * k + 1) < shakovFibIndex (4 * k + 2) ∧
          shakovFibIndex (4 * k + 2) < 2 ^ (2 * k + 2) - 1) ∧
      (1 ≤ k → 2 ^ (2 * k + 1) < shakovFibIndex (4 * k + 3) ∧
          shakovFibIndex (4 * k + 3) < 2 ^ (2 * k + 2) - 1) ∧
      (1 ≤ k → 2 ^ (2 * k + 2) < shakovFibIndex (4 * k + 4) ∧
          shakovFibIndex (4 * k + 4) < 2 ^ (2 * k + 3) - 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · have ha5 : shakovFibIndex 5 = 5 := (shakovFibIndex_cycle 0).2.2.2
      have ha6 : shakovFibIndex 6 = 11 := by rw [(shakovFibIndex_cycle 1).1, ha5]
      have ha7 : shakovFibIndex 7 = 10 := by rw [(shakovFibIndex_cycle 1).2.1, ha5]
      have ha8 : shakovFibIndex 8 = 20 := by rw [(shakovFibIndex_cycle 1).2.2.1, ha5]
      refine ⟨fun _ ↦ by rw [ha5]; norm_num, fun _ ↦ by rw [ha6]; norm_num,
        fun _ ↦ by rw [ha7]; norm_num, fun _ ↦ by rw [ha8]; norm_num⟩
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      obtain ⟨ih1, _, _, _⟩ := ih
      obtain ⟨hlo1, hhi1⟩ := ih1 hk1
      obtain ⟨_, _, _, hc5⟩ := shakovFibIndex_cycle k
      obtain ⟨hd2, hd3, hd4, _⟩ := shakovFibIndex_cycle (k + 1)
      have hidx5 : 4 * (k + 1) + 1 = 4 * k + 5 := by ring
      have hp_lo : 2 ^ (2 * (k + 1)) < shakovFibIndex (4 * (k + 1) + 1) := by
        rw [hidx5, hc5]
        have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by ring
        omega
      have hp_hi : shakovFibIndex (4 * (k + 1) + 1) < 2 ^ (2 * (k + 1) + 1) - 1 := by
        rw [hidx5, hc5]
        have hpow1 : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
        have hpos : 2 ≤ 2 ^ (2 * k + 1) := by
          rw [pow_succ']
          have := Nat.one_le_two_pow (n := 2 * k)
          omega
        omega
      refine ⟨fun _ ↦ ⟨hp_lo, hp_hi⟩, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
      · rw [hd2]
        have hpow_lo : 2 ^ (2 * (k + 1) + 1) = 2 * 2 ^ (2 * (k + 1)) := by ring
        have hpow_hi : 2 ^ (2 * (k + 1) + 2) = 2 * 2 ^ (2 * (k + 1) + 1) := by ring
        have hpos : 2 ≤ 2 ^ (2 * (k + 1) + 1) := by
          rw [pow_succ']; have := Nat.one_le_two_pow (n := 2 * (k + 1)); omega
        exact ⟨by omega, by omega⟩
      · rw [hd3]
        have hpow_lo : 2 ^ (2 * (k + 1) + 1) = 2 * 2 ^ (2 * (k + 1)) := by ring
        have hpow_hi : 2 ^ (2 * (k + 1) + 2) = 2 * 2 ^ (2 * (k + 1) + 1) := by ring
        have hpos : 2 ≤ 2 ^ (2 * (k + 1) + 1) := by
          rw [pow_succ']; have := Nat.one_le_two_pow (n := 2 * (k + 1)); omega
        exact ⟨by omega, by omega⟩
      · rw [hd4]
        have hpow_lo : 2 ^ (2 * (k + 1) + 2) = 4 * 2 ^ (2 * (k + 1)) := by ring
        have hpow_hi : 2 ^ (2 * (k + 1) + 3) = 4 * 2 ^ (2 * (k + 1) + 1) := by ring
        have hpos : 2 ≤ 2 ^ (2 * (k + 1) + 1) := by
          rw [pow_succ']; have := Nat.one_le_two_pow (n := 2 * (k + 1)); omega
        exact ⟨by omega, by omega⟩

/-- For every $n > 4$, $a(n) \notin \bigcup_{r \ge 0} \{2^r, 2^{r+1} - 1\}$. -/
theorem shakovFibIndex_notMem_endpoints {n : ℕ} (hn : 4 < n) :
    ∀ r : ℕ, shakovFibIndex n ≠ 2 ^ r ∧ shakovFibIndex n ≠ 2 ^ (r + 1) - 1 := by
  have hex_row : ∃ R : ℕ, 2 ^ R < shakovFibIndex n ∧ shakovFibIndex n < 2 ^ (R + 1) - 1 := by
    have hmod : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 ∨ n % 4 = 0 := by omega
    rcases hmod with h1 | h2 | h3 | h0
    · let k := n / 4
      have hk1 : 1 ≤ k := by omega
      have hn_eq : n = 4 * k + 1 := by omega
      rw [hn_eq]
      exact ⟨2 * k, (shakovFibIndex_strict_row_bounds k).1 hk1⟩
    · let k := n / 4
      have hk1 : 1 ≤ k := by omega
      have hn_eq : n = 4 * k + 2 := by omega
      rw [hn_eq]
      exact ⟨2 * k + 1, (shakovFibIndex_strict_row_bounds k).2.1 hk1⟩
    · let k := n / 4
      have hk1 : 1 ≤ k := by omega
      have hn_eq : n = 4 * k + 3 := by omega
      rw [hn_eq]
      exact ⟨2 * k + 1, (shakovFibIndex_strict_row_bounds k).2.2.1 hk1⟩
    · let k := (n - 4) / 4
      have hk1 : 1 ≤ k := by omega
      have hn_eq : n = 4 * k + 4 := by omega
      rw [hn_eq]
      exact ⟨2 * k + 2, (shakovFibIndex_strict_row_bounds k).2.2.2 hk1⟩
  obtain ⟨R, hlo, hhi⟩ := hex_row
  intro r
  constructor
  · intro heq
    rcases le_or_gt r R with hrR | hRr
    · have hpow : 2 ^ r ≤ 2 ^ R := Nat.pow_le_pow_right (by omega) hrR
      omega
    · have hpow : 2 ^ (R + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hRr
      omega
  · intro heq
    rcases lt_or_ge r R with hrR | hRr
    · have hpow : 2 ^ (r + 1) ≤ 2 ^ R := Nat.pow_le_pow_right (by omega) hrR
      omega
    · rcases lt_or_eq_of_le hRr with hgt | rfl
      · have hle : R + 2 ≤ r + 1 := by omega
        have hpow : 2 ^ (R + 2) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) hle
        have hR2 : 2 ^ (R + 2) = 2 * 2 ^ (R + 1) := pow_succ' 2 (R + 1)
        have hpos : 2 ≤ 2 ^ (R + 1) := by
          rw [pow_succ']; have := Nat.one_le_two_pow (n := R); omega
        omega
      · omega

/-- Compositeness of $F_n^2 + 1$ for $n > 4$: for every $n > 4$,
$2 \le F_n^2 + 1$ and $\neg \mathrm{Nat.Prime}(F_n^2 + 1)$. -/
theorem composite_shakovFib_sq_add_one {n : ℕ} (hn : 4 < n) :
    2 ≤ shakovFib n ^ 2 + 1 ∧ ¬ Nat.Prime (shakovFib n ^ 2 + 1) := by
  have hFn_pos : 1 ≤ shakovFib n := by
    rw [shakovFib_def]
    exact Nat.fib_pos.mpr (by omega)
  refine ⟨by nlinarith, fun hprime ↦ ?_⟩
  have hfiber := (prime_sq_add_one_iff_shakovSeq_fiber hFn_pos).mp hprime
  have hmem : shakovFibIndex n ∈ {m : ℕ | 1 ≤ m ∧ shakovSeq m = (shakovFib n : ℤ)} :=
    ⟨one_le_shakovFibIndex (by omega), shakovSeq_shakovFibIndex (by omega)⟩
  rw [hfiber, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hnot := shakovFibIndex_notMem_endpoints hn (shakovFib n)
  rcases hmem with h1 | h2
  · exact hnot.1 h1
  · exact hnot.2 h2

/-- Counterexample at $n = 6$ ($k = 3$) showing that the unshifted Cassini and gap-$2$ parity
formulas fail under the $1$-indexed convention $F_1 = 0, F_2 = 1$:
$F_5 F_7 - F_6^2 = 3 \cdot 8 - 5^2 = -1 \ne (-1)^6$ and
$F_5 F_9 - F_7^2 = 3 \cdot 21 - 8^2 = -1 \ne 1$. -/
theorem not_cassini_unshifted_shakovFib :
    (shakovFib 5 : ℤ) * (shakovFib 7 : ℤ) - (shakovFib 6 : ℤ) ^ 2 ≠ (-1 : ℤ) ^ 6 ∧
      (shakovFib 5 : ℤ) * (shakovFib 9 : ℤ) - (shakovFib 7 : ℤ) ^ 2 ≠ 1 := by
  rw [shakovFib_def, shakovFib_def, shakovFib_def, shakovFib_def]
  decide

/-- Cassini's identity under the $1$-indexed Fibonacci convention ($F_1 = 0$, $F_2 = 1$):
for all $n \ge 2$, $F_{n - 1} F_{n + 1} - F_n^2 = (-1)^{n - 1}$. -/
theorem cassini_shakovFib {n : ℕ} (hn : 2 ≤ n) :
    (shakovFib (n - 1) : ℤ) * (shakovFib (n + 1) : ℤ) - (shakovFib n : ℤ) ^ 2 =
      (-1 : ℤ) ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 2 + k - 1 = k + 1 := by omega
  have h2 : 2 + k + 1 = k + 3 := by omega
  have h3 : 2 + k = k + 2 := by omega
  rw [h1, h2, h3]
  simp only [shakovFib_succ_eq_fib]
  have hcass := LinearRecurrence.lucasU_sq_sub_mul (1 : ℤ) (-1) k
  simp only [LinearRecurrence.lucasU_one_neg_one_eq_fib] at hcass
  have hpow : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
  rw [hpow]
  linarith

/-- Algebraic factorization of $F_{2k + 1}^2 + 1$ for odd indices $n = 2k + 1$ ($k \ge 1$) under
$F_1 = 0, F_2 = 1$: $F_{2k + 1}^2 + 1 = F_{2k} F_{2k + 2}$. -/
theorem odd_sq_add_one_shakovFib {k : ℕ} (hk : 1 ≤ k) :
    shakovFib (2 * k + 1) ^ 2 + 1 = shakovFib (2 * k) * shakovFib (2 * k + 2) := by
  have hc := cassini_shakovFib (n := 2 * k + 1) (by omega)
  have hidx1 : 2 * k + 1 - 1 = 2 * k := by omega
  have hidx2 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  rw [hidx1, hidx2] at hc
  have hpow : (-1 : ℤ) ^ (2 * k) = 1 := by simp [pow_mul]
  rw [hpow] at hc
  have hint : ((shakovFib (2 * k + 1) ^ 2 + 1 : ℕ) : ℤ) =
      ((shakovFib (2 * k) * shakovFib (2 * k + 2) : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hint

/-- Algebraic factorization of $F_{2k}^2 + 1$ for even indices $n = 2k$ ($k \ge 2$) under
$F_1 = 0, F_2 = 1$: $F_{2k}^2 + 1 = F_{2k - 2} F_{2k + 2}$. -/
theorem even_sq_add_one_shakovFib {k : ℕ} (hk : 2 ≤ k) :
    shakovFib (2 * k) ^ 2 + 1 = shakovFib (2 * k - 2) * shakovFib (2 * k + 2) := by
  have hc_prev := cassini_shakovFib (n := 2 * k - 1) (by omega)
  have hc_even := cassini_shakovFib (n := 2 * k) (by omega)
  have hidx1 : 2 * k - 1 - 1 = 2 * k - 2 := by omega
  have hidx2 : 2 * k - 1 + 1 = 2 * k := by omega
  have hpow_even : (-1 : ℤ) ^ (2 * k - 2) = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have he : 2 * (2 + m) - 2 = 2 * (m + 1) := by omega
    rw [he]
    simp [pow_mul]
  have hpow_odd : (-1 : ℤ) ^ (2 * k - 1) = -1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have ho : 2 * (2 + m) - 1 = 2 * (m + 1) + 1 := by omega
    rw [ho]
    simp [pow_add, pow_mul]
  rw [hidx1, hidx2, hpow_even] at hc_prev
  rw [hpow_odd] at hc_even
  have hf2 : (shakovFib (2 * k + 2) : ℤ) =
      (shakovFib (2 * k + 1) : ℤ) + (shakovFib (2 * k) : ℤ) := by
    exact_mod_cast shakovFib_add_two (by omega : 1 ≤ 2 * k)
  have hf1 : (shakovFib (2 * k + 1) : ℤ) =
      (shakovFib (2 * k) : ℤ) + (shakovFib (2 * k - 1) : ℤ) := by
    have h := shakovFib_add_two (n := 2 * k - 1) (by omega)
    have ha : 2 * k - 1 + 2 = 2 * k + 1 := by omega
    have hb : 2 * k - 1 + 1 = 2 * k := by omega
    rw [ha, hb] at h
    exact_mod_cast h
  have hf0 : (shakovFib (2 * k) : ℤ) =
      (shakovFib (2 * k - 1) : ℤ) + (shakovFib (2 * k - 2) : ℤ) := by
    have h := shakovFib_add_two (n := 2 * k - 2) (by omega)
    have ha : 2 * k - 2 + 2 = 2 * k := by omega
    have hb : 2 * k - 2 + 1 = 2 * k - 1 := by omega
    rw [ha, hb] at h
    exact_mod_cast h
  have hint : ((shakovFib (2 * k) ^ 2 + 1 : ℕ) : ℤ) =
      ((shakovFib (2 * k - 2) * shakovFib (2 * k + 2) : ℕ) : ℤ) := by
    push_cast
    nlinarith
  exact_mod_cast hint

/-- Four-direction cycle path on the tree (`Figure 7`,
`main.tex`, lines 388–455 & 528–534): starting from
`w := posToTreePath (shakovFibIndex (4 * k + 1))`, the four consecutive vertices
`a(4k+1)`, `a(4k+2)`, `a(4k+3)`, `a(4k+4)`, and `a(4k+5)` have tree paths `w`,
`w ++ [true]` (south-east), `w ++ [false]` (west sibling), `w ++ [false, false]`
(south-west), and `w ++ [false, true]` (east sibling). -/
theorem posToTreePath_shakovFibIndex_cycle (k : ℕ) :
    let w := posToTreePath (shakovFibIndex (4 * k + 1))
    posToTreePath (shakovFibIndex (4 * k + 2)) = w ++ [true] ∧
      posToTreePath (shakovFibIndex (4 * k + 3)) = w ++ [false] ∧
      posToTreePath (shakovFibIndex (4 * k + 4)) = w ++ [false, false] ∧
      posToTreePath (shakovFibIndex (4 * k + 5)) = w ++ [false, true] := by
  dsimp only
  obtain ⟨hc2, hc3, hc4, hc5⟩ := shakovFibIndex_cycle k
  let a := shakovFibIndex (4 * k + 1)
  have ha1 : 1 ≤ a := one_le_shakovFibIndex (by omega)
  have h2a1 : 1 ≤ 2 * a := by omega
  have h4a : 4 * a = 2 * (2 * a) := by ring
  have h4a1 : 4 * a + 1 = 2 * (2 * a) + 1 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc2]; exact posToTreePath_two_mul_add_one ha1
  · rw [hc3]; exact posToTreePath_two_mul ha1
  · rw [hc4, h4a, posToTreePath_two_mul h2a1, posToTreePath_two_mul ha1, List.append_assoc]; rfl
  · rw [hc5, h4a1, posToTreePath_two_mul_add_one h2a1, posToTreePath_two_mul ha1, List.append_assoc]
    rfl

/-- Two-case Fibonacci children configuration (`Figures 8–9`, `\label{fig:path1}` and
`\label{fig:path2}`, `main.tex`, lines 457–509 & 530–531): if a tree node `(d, m)` (`d ≥ 1`,
`d ∣ m^2 + 1`) has second component `m = F_n` (`n ≥ 1`) and children
`{m_L, m_R} = {F_{n+1}, F_{n+2}}`, then either `(m_L, m_R) = (F_{n+1}, F_{n+2})` with
grandchildren `(m_{LR}, m_{R^2}) = (F_{n+4}, F_{n+3})` (`Figure 8`), or
`(m_L, m_R) = (F_{n+2}, F_{n+1})` with grandchildren
`(m_{L^2}, m_{RL}) = (F_{n+3}, F_{n+4})` (`Figure 9`). -/
theorem shakovFib_children_cases {d m n : ℕ} (hd1 : 1 ≤ d) (hd : d ∣ m ^ 2 + 1) (hn : 1 ≤ n)
    (hm : m = shakovFib n)
    (hchildren :
      ((shakovLeft (d, m)).2 = shakovFib (n + 1) ∧
          (shakovRight (d, m)).2 = shakovFib (n + 2)) ∨
        ((shakovLeft (d, m)).2 = shakovFib (n + 2) ∧
          (shakovRight (d, m)).2 = shakovFib (n + 1))) :
    (((shakovLeft (d, m)).2 = shakovFib (n + 1) ∧
        (shakovRight (d, m)).2 = shakovFib (n + 2)) ∧
      (shakovLeft (shakovRight (d, m))).2 = shakovFib (n + 4) ∧
      (shakovRight (shakovRight (d, m))).2 = shakovFib (n + 3)) ∨
    (((shakovLeft (d, m)).2 = shakovFib (n + 2) ∧
        (shakovRight (d, m)).2 = shakovFib (n + 1)) ∧
      (shakovLeft (shakovLeft (d, m))).2 = shakovFib (n + 3) ∧
      (shakovRight (shakovLeft (d, m))).2 = shakovFib (n + 4)) := by
  obtain ⟨hLL, hRL, hLR, hRR⟩ := shakovTree_generation_relations hd1 hd
  have hf2 : shakovFib (n + 2) = shakovFib (n + 1) + shakovFib n := shakovFib_add_two hn
  have hf3 : shakovFib (n + 3) = shakovFib (n + 2) + shakovFib (n + 1) :=
    shakovFib_add_two (by omega)
  have hf4 : shakovFib (n + 4) = shakovFib (n + 3) + shakovFib (n + 2) :=
    shakovFib_add_two (by omega)
  rcases hchildren with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · left
    refine ⟨⟨hL, hR⟩, ?_, ?_⟩
    · exact_mod_cast (by rw [hLR, hL, hR]; omega :
        ((shakovLeft (shakovRight (d, m))).2 : ℤ) = (shakovFib (n + 4) : ℤ))
    · exact_mod_cast (by rw [hRR, hR, hm]; omega :
        ((shakovRight (shakovRight (d, m))).2 : ℤ) = (shakovFib (n + 3) : ℤ))
  · right
    refine ⟨⟨hL, hR⟩, ?_, ?_⟩
    · exact_mod_cast (by rw [hLL, hL, hm]; omega :
        ((shakovLeft (shakovLeft (d, m))).2 : ℤ) = (shakovFib (n + 3) : ℤ))
    · exact_mod_cast (by rw [hRL, hL, hR]; omega :
        ((shakovRight (shakovLeft (d, m))).2 : ℤ) = (shakovFib (n + 4) : ℤ))

end FibonacciPath

/-! ### Corollary 11: Largest Integer on Row $n$ -/

section RowMaximum

/-- Counterexample at $n = 2$ showing that $F_{2n}$ is not the greatest value on row $2$: on
row $2$ ($2^2 \le t < 2^3$), $s(5) = 3 > 2 = F_4$, so $F_{2 \cdot 2}$ is not an upper bound
(and under $1$-indexed rows where row $2$ is $2 \le t < 4$, the values are $s(2) = 1$,
$s(3) = 1$, so $F_4 = 2$ does not appear on that row). -/
theorem not_isGreatest_shakovSeq_row_two :
    ¬ IsGreatest (shakovSeq '' Set.Ico (2 ^ 2) (2 ^ (2 + 1))) (shakovFib (2 * 2) : ℤ) ∧
      ¬ IsGreatest (shakovSeq '' Set.Ico (2 ^ (2 - 1)) (2 ^ 2)) (shakovFib (2 * 2) : ℤ) := by
  have hf4 : (shakovFib (2 * 2) : ℤ) = 2 := by
    change (shakovFib 4 : ℤ) = 2
    rw [shakovFib_four]
    rfl
  constructor
  · intro h
    have hs5 : shakovSeq 5 = 3 := by simpa using shakovSeq_four_mul_add_one (le_rfl : 1 ≤ 1)
    have hmem : (3 : ℤ) ∈ shakovSeq '' Set.Ico (2 ^ 2) (2 ^ (2 + 1)) :=
      ⟨5, by norm_num, hs5⟩
    have hle := h.2 hmem
    omega
  · intro h
    obtain ⟨t, ht, hst⟩ := h.1
    simp only [Set.mem_Ico] at ht
    have ht_cases : t = 2 ∨ t = 3 := by omega
    rw [hf4] at hst
    rcases ht_cases with rfl | rfl <;> simp at hst

/-- Exact five-part sibling invariant across row $n \ge 0$ ($2^n \le k < 2^{n+1}$):
- $2 s(2k) - s(k) \le F_{2n + 4}$,
- $2 s(2k + 1) - s(k) \le F_{2n + 4}$,
- $s(2k) + s(2k + 1) \le F_{2n + 4}$,
- $2 s(2k) + s(2k + 1) \le F_{2n + 5}$,
- $2 s(2k + 1) + s(2k) \le F_{2n + 5}$. -/
private lemma row_pair_fib_bounds (n : ℕ) :
    ∀ k : ℕ, 2 ^ n ≤ k → k < 2 ^ (n + 1) →
      2 * shakovSeq (2 * k) - shakovSeq k ≤ (shakovFib (2 * n + 4) : ℤ) ∧
        2 * shakovSeq (2 * k + 1) - shakovSeq k ≤ (shakovFib (2 * n + 4) : ℤ) ∧
        shakovSeq (2 * k) + shakovSeq (2 * k + 1) ≤ (shakovFib (2 * n + 4) : ℤ) ∧
        2 * shakovSeq (2 * k) + shakovSeq (2 * k + 1) ≤ (shakovFib (2 * n + 5) : ℤ) ∧
        2 * shakovSeq (2 * k + 1) + shakovSeq (2 * k) ≤ (shakovFib (2 * n + 5) : ℤ) := by
  induction n with
  | zero =>
    intro k hlo hhi
    have hlo' : 1 ≤ k := by simpa using hlo
    have hhi' : k < 2 := by simpa using hhi
    have hk1 : k = 1 := by omega
    subst hk1
    have hf4 : (shakovFib (2 * 0 + 4) : ℤ) = 2 := by
      change (shakovFib 4 : ℤ) = 2; rw [shakovFib_four]; rfl
    have hf5 : (shakovFib (2 * 0 + 5) : ℤ) = 3 := by
      change (Nat.fib 4 : ℤ) = 3; decide
    rw [hf4, hf5]
    simp
  | succ n ih =>
    intro t hlo hhi
    have hf6 : (shakovFib (2 * (n + 1) + 4) : ℤ) =
        (shakovFib (2 * n + 5) : ℤ) + (shakovFib (2 * n + 4) : ℤ) := by
      have h := shakovFib_add_two (n := 2 * n + 4) (by omega)
      have hidx : 2 * (n + 1) + 4 = 2 * n + 4 + 2 := by ring
      rw [hidx]
      exact_mod_cast h
    have hf7 : (shakovFib (2 * (n + 1) + 5) : ℤ) =
        (shakovFib (2 * (n + 1) + 4) : ℤ) + (shakovFib (2 * n + 5) : ℤ) := by
      have h := shakovFib_add_two (n := 2 * n + 5) (by omega)
      have hidx1 : 2 * (n + 1) + 5 = 2 * n + 5 + 2 := by ring
      have hidx2 : 2 * (n + 1) + 4 = 2 * n + 5 + 1 := by ring
      rw [hidx1, hidx2]
      exact_mod_cast h
    have hfib_le : (shakovFib (2 * n + 4) : ℤ) ≤ (shakovFib (2 * n + 5) : ℤ) := by
      simp only [shakovFib_succ_eq_fib]
      exact_mod_cast Nat.fib_le_fib_succ
    rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
    · have hq_lo : 2 ^ n ≤ q := by rw [pow_succ'] at hlo; omega
      have hq_hi : q < 2 ^ (n + 1) := by rw [pow_succ'] at hhi; omega
      have hq1 : 1 ≤ q := le_trans Nat.one_le_two_pow hq_lo
      obtain ⟨hd0, hd1, hsum, hw0, hw1⟩ := ih q hq_lo hq_hi
      have hsq_nn : 0 ≤ shakovSeq q := shakovSeq_nonneg q
      have hs2q_nn : 0 ≤ shakovSeq (2 * q) := shakovSeq_nonneg (2 * q)
      have hs2q1_nn : 0 ≤ shakovSeq (2 * q + 1) := shakovSeq_nonneg (2 * q + 1)
      have h4q : 2 * (2 * q) = 4 * q := by ring
      have h4q1 : 2 * (2 * q) + 1 = 4 * q + 1 := by ring
      rw [h4q1, h4q, shakovSeq_four_mul q, shakovSeq_four_mul_add_one hq1]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · have hq_lo : 2 ^ n ≤ q := by rw [pow_succ'] at hlo; omega
      have hq_hi : q < 2 ^ (n + 1) := by rw [pow_succ'] at hhi; omega
      have hq1 : 1 ≤ q := le_trans Nat.one_le_two_pow hq_lo
      obtain ⟨hd0, hd1, hsum, hw0, hw1⟩ := ih q hq_lo hq_hi
      have hsq_nn : 0 ≤ shakovSeq q := shakovSeq_nonneg q
      have hs2q_nn : 0 ≤ shakovSeq (2 * q) := shakovSeq_nonneg (2 * q)
      have hs2q1_nn : 0 ≤ shakovSeq (2 * q + 1) := shakovSeq_nonneg (2 * q + 1)
      have h4q2 : 2 * (2 * q + 1) = 4 * q + 2 := by ring
      have h4q3 : 2 * (2 * q + 1) + 1 = 4 * q + 3 := by ring
      rw [h4q3, h4q2, shakovSeq_four_mul_add_two hq1, shakovSeq_four_mul_add_three hq1]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Sharp upper bound on row $n \ge 0$: for every $t$ with $2^n \le t < 2^{n+1}$,
$s(t) \le F_{2n + 1} = \mathrm{Nat.fib}(2n)$. -/
theorem shakovSeq_le_shakovFib_two_mul_add_one {n t : ℕ} (hlo : 2 ^ n ≤ t)
    (hhi : t < 2 ^ (n + 1)) :
    shakovSeq t ≤ (shakovFib (2 * n + 1) : ℤ) := by
  cases n with
  | zero =>
    have ht1 : t = 1 := by simp at hlo hhi; omega
    subst ht1
    simp
  | succ m =>
    cases m with
    | zero =>
      have ht23 : t = 2 ∨ t = 3 := by norm_num at hlo hhi; omega
      rcases ht23 with rfl | rfl <;> simp
    | succ r =>
      have hidx : 2 * (r + 1 + 1) + 1 = 2 * r + 5 := by ring
      rw [hidx]
      have hpow_lo : 2 ^ (r + 1 + 1) = 4 * 2 ^ r := by ring
      have hpow_hi : 2 ^ (r + 1 + 1 + 1) = 4 * 2 ^ (r + 1) := by ring
      obtain ⟨k, hk_lo, hk_hi, hmod⟩ :
          ∃ k : ℕ, 2 ^ r ≤ k ∧ k < 2 ^ (r + 1) ∧
            (t = 4 * k ∨ t = 4 * k + 1 ∨ t = 4 * k + 2 ∨ t = 4 * k + 3) :=
        ⟨t / 4, by omega, by omega, by omega⟩
      have hk1 : 1 ≤ k := le_trans Nat.one_le_two_pow hk_lo
      obtain ⟨hd0, hd1, _, hw0, hw1⟩ := row_pair_fib_bounds r k hk_lo hk_hi
      have hf5_ge : (shakovFib (2 * r + 4) : ℤ) ≤ (shakovFib (2 * r + 5) : ℤ) := by
        simp only [shakovFib_succ_eq_fib]
        exact_mod_cast Nat.fib_le_fib_succ
      rcases hmod with rfl | rfl | rfl | rfl
      · rw [shakovSeq_four_mul k]; linarith
      · rw [shakovSeq_four_mul_add_one hk1]; exact hw0
      · rw [shakovSeq_four_mul_add_two hk1]; exact hw1
      · rw [shakovSeq_four_mul_add_three hk1]; linarith

/-- Row location of $a(2n + 1)$ for every $n \ge 0$: $2^n \le a(2n + 1) < 2^{n+1}$. -/
theorem shakovFibIndex_two_mul_add_one_mem_row (n : ℕ) :
    2 ^ n ≤ shakovFibIndex (2 * n + 1) ∧ shakovFibIndex (2 * n + 1) < 2 ^ (n + 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · have ha3 : shakovFibIndex 3 = 2 := by rfl
      norm_num [ha3]
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hk1 : 1 ≤ k := by omega
        have hidx : 2 * (2 * k) + 1 = 4 * k + 1 := by ring
        rw [hidx]
        obtain ⟨hlo, hhi⟩ := (shakovFibIndex_strict_row_bounds k).1 hk1
        exact ⟨le_of_lt hlo, lt_of_lt_of_le hhi (Nat.sub_le _ _)⟩
      · have hk1 : 1 ≤ k := by omega
        have hidx : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by ring
        rw [hidx]
        obtain ⟨hlo, hhi⟩ := (shakovFibIndex_strict_row_bounds k).2.2.1 hk1
        exact ⟨le_of_lt hlo, lt_of_lt_of_le hhi (Nat.sub_le _ _)⟩

/-- Largest integer on row $n \ge 0$ (`IsGreatest` form): for every row $n \ge 0$ of the
second-component tree, $F_{2n + 1}$ ($= \mathrm{Nat.fib}(2n)$) is the greatest value of $s(t)$
across $2^n \le t < 2^{n+1}$. -/
theorem isGreatest_shakovSeq_row (n : ℕ) :
    IsGreatest (shakovSeq '' Set.Ico (2 ^ n) (2 ^ (n + 1))) (shakovFib (2 * n + 1) : ℤ) := by
  refine ⟨⟨shakovFibIndex (2 * n + 1), shakovFibIndex_two_mul_add_one_mem_row n,
    shakovSeq_shakovFibIndex (by omega)⟩, ?_⟩
  rintro _ ⟨t, ⟨hlo, hhi⟩, rfl⟩
  exact shakovSeq_le_shakovFib_two_mul_add_one hlo hhi

/-- Nonemptiness of row $n$: `Finset.Ico (2 ^ n) (2 ^ (n + 1))` is nonempty for every
$n \in \mathbb{N}$. -/
theorem nonempty_row_Ico (n : ℕ) : (Finset.Ico (2 ^ n) (2 ^ (n + 1))).Nonempty := by
  refine ⟨2 ^ n, Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩⟩
  rw [pow_succ']
  have := Nat.one_le_two_pow (n := n)
  omega

/-- Largest integer on row $n \ge 0$ (`Finset.sup'` form, repaired index): for every $n \ge 0$, the
maximum of `shakovSeq` on `Finset.Ico (2 ^ n) (2 ^ (n + 1))` equals `shakovFib (2 * n + 1)`. -/
theorem sup'_shakovSeq_row_eq_shakovFib (n : ℕ) :
    (Finset.Ico (2 ^ n) (2 ^ (n + 1))).sup' (nonempty_row_Ico n) shakovSeq =
      (shakovFib (2 * n + 1) : ℤ) := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro t ht
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ht
    exact shakovSeq_le_shakovFib_two_mul_add_one hlo hhi
  · have hmem : shakovFibIndex (2 * n + 1) ∈ Finset.Ico (2 ^ n) (2 ^ (n + 1)) :=
      Finset.mem_Ico.mpr (shakovFibIndex_two_mul_add_one_mem_row n)
    calc
      (shakovFib (2 * n + 1) : ℤ) = shakovSeq (shakovFibIndex (2 * n + 1)) :=
        (shakovSeq_shakovFibIndex (by omega)).symm
      _ ≤ (Finset.Ico (2 ^ n) (2 ^ (n + 1))).sup' (nonempty_row_Ico n) shakovSeq :=
        Finset.le_sup' shakovSeq hmem

/-- Largest integer on the $m$-th $1$-indexed row ($2^{m - 1} \le t < 2^m$, $m \ge 1$): the
greatest value of $s(t)$ on $2^{m - 1} \le t < 2^m$ is $F_{2m - 1}$. -/
theorem isGreatest_shakovSeq_oneIndexedRow {m : ℕ} (hm : 1 ≤ m) :
    IsGreatest (shakovSeq '' Set.Ico (2 ^ (m - 1)) (2 ^ m)) (shakovFib (2 * m - 1) : ℤ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : 1 + n - 1 = n := by omega
  have h2 : 1 + n = n + 1 := by omega
  have h3 : 2 * (1 + n) - 1 = 2 * n + 1 := by omega
  rw [h3, h1, h2]
  exact isGreatest_shakovSeq_row n

/-- At $n = 1$, $F_{2n} = F_2 = 1 = F_3 = F_{2n + 1}$, so the value $F_{2n}$ agrees on row
$n = 1$. -/
theorem isGreatest_shakovSeq_row_one :
    IsGreatest (shakovSeq '' Set.Ico (2 ^ 1) (2 ^ (1 + 1))) (shakovFib (2 * 1) : ℤ) := by
  simpa using isGreatest_shakovSeq_row 1

/-- Alternating zigzag path of length `n`, starting with right (`true`) when `startRight = true`
($RLRL\cdots$) or left (`false`) when `startRight = false` ($LRLR\cdots$). -/
def shakovZigzagPath (startRight : Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => startRight :: shakovZigzagPath (!startRight) n

@[simp, grind =]
theorem shakovZigzagPath_zero (b : Bool) : shakovZigzagPath b 0 = [] := by
  simp [shakovZigzagPath]

@[simp, grind =]
theorem shakovZigzagPath_succ (b : Bool) (n : ℕ) :
    shakovZigzagPath b (n + 1) = b :: shakovZigzagPath (!b) n := by
  simp [shakovZigzagPath]

@[simp]
theorem length_shakovZigzagPath (b : Bool) (n : ℕ) : (shakovZigzagPath b n).length = n := by
  induction n generalizing b with
  | zero => simp
  | succ n ih => simp [ih]

/-- Flipping every direction in an alternating zigzag path negates its starting direction. -/
theorem shakovZigzagPath_map_not (b : Bool) (n : ℕ) :
    (shakovZigzagPath b n).map (!·) = shakovZigzagPath (!b) n := by
  induction n generalizing b with
  | zero => simp
  | succ n ih => simp [ih]

private lemma shakovZigzagPath_append_step (b : Bool) (n : ℕ) :
    shakovZigzagPath b (n + 1) =
      shakovZigzagPath b n ++ [if n % 2 = 0 then b else !b] := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [shakovZigzagPath_succ, ih (!b), shakovZigzagPath_succ, List.cons_append]
    by_cases hn : n % 2 = 0
    · have hn' : (n + 1) % 2 ≠ 0 := by omega
      simp [hn, hn']
    · have hn' : (n + 1) % 2 = 0 := by omega
      simp [hn, hn']

private lemma treePathToPos_shakovZigzagPath_false_even (k : ℕ) :
    treePathToPos (shakovZigzagPath false (2 * k)) = shakovFibIndex (4 * k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h1, shakovZigzagPath_append_step, shakovZigzagPath_append_step]
    have hm1 : (2 * k + 1) % 2 = 1 := by omega
    have hm0 : (2 * k) % 2 = 0 := by omega
    rw [hm1, hm0]
    simp only [Nat.one_ne_zero, ↓reduceIte, Bool.not_false, treePathToPos_append_true,
      treePathToPos_append_false, ih]
    have hidx : 4 * (k + 1) + 1 = 4 * k + 5 := by ring
    rw [hidx, (shakovFibIndex_cycle k).2.2.2]
    ring

private lemma treePathToPos_shakovZigzagPath_false (n : ℕ) :
    treePathToPos (shakovZigzagPath false n) = shakovFibIndex (2 * n + 1) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hidx : 2 * (2 * k) + 1 = 4 * k + 1 := by ring
    rw [hidx, treePathToPos_shakovZigzagPath_false_even]
  · have hidx : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by ring
    rw [hidx, shakovZigzagPath_append_step]
    have hm0 : (2 * k) % 2 = 0 := by omega
    simp only [hm0, ↓reduceIte, treePathToPos_append_false,
      treePathToPos_shakovZigzagPath_false_even, (shakovFibIndex_cycle k).2.1]

/-- For both alternating zigzag paths (`b = false` for $LRLR\cdots$ and `b = true` for
$RLRL\cdots$) and every row $n \ge 0$, the reached pair has second component $F_{2n + 1}$. -/
theorem snd_shakovTreeWalk_shakovZigzagPath (b : Bool) (n : ℕ) :
    (shakovTreeWalk (shakovZigzagPath b n)).2 = shakovFib (2 * n + 1) := by
  have hfalse : (shakovTreeWalk (shakovZigzagPath false n)).2 = shakovFib (2 * n + 1) := by
    have hs : shakovSeq (treePathToPos (shakovZigzagPath false n)) =
        (shakovFib (2 * n + 1) : ℤ) := by
      rw [treePathToPos_shakovZigzagPath_false, shakovSeq_shakovFibIndex (by omega)]
    rw [shakovSeq_eq_treeNode_snd (one_le_treePathToPos _), shakovTreeNode_def,
      posToTreePath_treePathToPos] at hs
    exact_mod_cast hs
  cases b
  · exact hfalse
  · rw [← Bool.not_false, ← shakovZigzagPath_map_not false n, snd_shakovTreeWalk_map_not]
    exact hfalse

/-- For both alternating zigzag paths (`b = false` for $LRLR\cdots$ and `b = true` for
$RLRL\cdots$) and every row $n \ge 0$, `shakovSeq` at the path's breadth-first index equals
$F_{2n + 1}$. -/
theorem shakovSeq_treePathToPos_shakovZigzagPath (b : Bool) (n : ℕ) :
    shakovSeq (treePathToPos (shakovZigzagPath b n)) = (shakovFib (2 * n + 1) : ℤ) := by
  rw [shakovSeq_eq_treeNode_snd (one_le_treePathToPos _), shakovTreeNode_def,
    posToTreePath_treePathToPos, snd_shakovTreeWalk_shakovZigzagPath]

end RowMaximum

end Papers.arxiv_2510_22805
