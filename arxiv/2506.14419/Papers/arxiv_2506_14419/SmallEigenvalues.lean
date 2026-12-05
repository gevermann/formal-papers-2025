module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization and documentation) from: Cheng Yeaw Ku, Leyou Xu,
   "Proof of a conjecture on eigenvalues of transposition graph", arXiv:2506.14419v1
   (https://arxiv.org/abs/2506.14419). Copyright (c) 2025 Cheng Yeaw Ku, Leyou Xu. Licensed under
   CC BY 4.0 (CC-BY-4.0, https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: mathematical statements and proofs translated and formalized in Lean
   4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14419.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Young.Diagram

/-!
# Small Eigenvalues of the Transposition Graph

Explicit bounded-row and bounded-column integer partitions realizing the small adjacency
eigenvalues $0, 1, 2, 3$ of $\mathrm{Cay}(S_n, T_n)$ together with small-$n$ non-existence
sharpness checks under standard Lean axioms:

1. **Eigenvalues $0$ and $1$ with row and column bounds**: `exists_partition_zero`,
   `eigenvalue_zero`, `exists_partition_one_bounded`, `exists_partition_one`, `eigenvalue_one`,
   and `exists_partition_one_two_mul_add_two` for $n \ge 15$ (and $n = 2q + 2$ with $q \ge 7$).
2. **Small eigenvalues $2$ and $3$**: parity-refined constructions `small_eigenvalue_two_odd`
   ($n \ge 11$ odd), `small_eigenvalue_two_even` ($n \ge 12$ even),
   `small_eigenvalue_three_odd` ($n \ge 13$ odd), `small_eigenvalue_three_even` ($n \ge 10$
   even), their bounded-partition counterparts, and uniform consequences
   `eigenvalue_two_of_ge_fifteen` and `eigenvalue_three_of_ge_fifteen` for $n \ge 15$.
3. **Sharpness of the small-$n$ thresholds**: `small_eigenvalue_sharpness` establishing that $2$
   is not an eigenvalue of $\mathrm{Cay}(S_n, T_n)$ for $n \in \{9, 10\}$ and $3$ is not an
   eigenvalue for $n \in \{8, 11\}$.

## Main declarations

- `Papers.«arxiv-2506.14419».exists_partition_zero`,
  `Papers.«arxiv-2506.14419».eigenvalue_zero`.
- `Papers.«arxiv-2506.14419».exists_partition_one_bounded`,
  `Papers.«arxiv-2506.14419».exists_partition_one`,
  `Papers.«arxiv-2506.14419».eigenvalue_one`,
  `Papers.«arxiv-2506.14419».exists_partition_one_two_mul_add_two`.
- `Papers.«arxiv-2506.14419».exists_partition_small_two_odd`,
  `Papers.«arxiv-2506.14419».small_eigenvalue_two_odd`,
  `Papers.«arxiv-2506.14419».exists_partition_small_two_even`,
  `Papers.«arxiv-2506.14419».small_eigenvalue_two_even`,
  `Papers.«arxiv-2506.14419».exists_partition_two_of_ge_fifteen`,
  `Papers.«arxiv-2506.14419».eigenvalue_two_of_ge_fifteen`.
- `Papers.«arxiv-2506.14419».exists_partition_small_three_odd`,
  `Papers.«arxiv-2506.14419».small_eigenvalue_three_odd`,
  `Papers.«arxiv-2506.14419».exists_partition_small_three_even`,
  `Papers.«arxiv-2506.14419».small_eigenvalue_three_even`,
  `Papers.«arxiv-2506.14419».exists_partition_three_of_ge_fifteen`,
  `Papers.«arxiv-2506.14419».eigenvalue_three_of_ge_fifteen`.
- `Papers.«arxiv-2506.14419».not_isEigenvalue_nine_two`,
  `Papers.«arxiv-2506.14419».not_isEigenvalue_ten_two`,
  `Papers.«arxiv-2506.14419».not_isEigenvalue_eight_three`,
  `Papers.«arxiv-2506.14419».not_isEigenvalue_eleven_three`,
  `Papers.«arxiv-2506.14419».small_eigenvalue_sharpness`.

## Source correspondence

Corresponds to `transposition_eigenvalue_V3.tex`
(`arXiv:2506.14419`, Section 3.3 and bounded base-eigenvalue witnesses for Section 4):
- Base eigenvalues $0$ and $1$ for $n \ge 15$ (lines 742–746, 765–769): `exists_partition_zero`,
  `eigenvalue_zero`, `exists_partition_one`, `eigenvalue_one`,
  `exists_partition_one_two_mul_add_two`.
- Section 3.3 item (a) (lines 724–730): `small_eigenvalue_two_odd`,
  `small_eigenvalue_two_even`, `eigenvalue_two_of_ge_fifteen`.
- Section 3.3 item (b) (lines 731–738): `small_eigenvalue_three_odd`,
  `small_eigenvalue_three_even`, `eigenvalue_three_of_ge_fifteen`.
- Section 3.3 sharpness remark (line 740): `not_isEigenvalue_nine_two`,
  `not_isEigenvalue_ten_two`, `not_isEigenvalue_eight_three`, `not_isEigenvalue_eleven_three`,
  `small_eigenvalue_sharpness`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2506_14419

/-! ### 1. Block-List Helpers for Three- and Four-Block Partitions -/

private lemma exists_bounded_four {n M p₀ m₀ p₁ m₁ p₂ m₂ p₃ m₃ : ℕ} {k : ℤ}
    (hp₃ : 0 < p₃) (h₂₃ : p₃ ≤ p₂) (h₁₂ : p₂ ≤ p₁) (h₀₁ : p₁ ≤ p₀) (hp₀ : p₀ ≤ M)
    (hsum : p₀ * m₀ + (p₁ * m₁ + (p₂ * m₂ + p₃ * m₃)) = n)
    (hlen : m₀ + (m₁ + (m₂ + m₃)) ≤ M)
    (hk : blockContentTwoSum [⟨p₀, m₀⟩, ⟨p₁, m₁⟩, ⟨p₂, m₂⟩, ⟨p₃, m₃⟩] 0 = 2 * k) :
    ∃ lam : n.Partition,
      lam.totalContent = k ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ M ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ M := by
  have hvalid : ValidBlocks n [⟨p₀, m₀⟩, ⟨p₁, m₁⟩, ⟨p₂, m₂⟩, ⟨p₃, m₃⟩] := by
    refine validBlocks_of_adjacent _ ?_ ?_ ?_
    · rintro b hb _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> dsimp <;> omega
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      rcases i with _ | _ | _ | i
      · simpa using h₀₁
      · simpa using h₁₂
      · simpa using h₂₃
      · omega
    · simp only [blocksSum_cons, blocksSum_nil, add_zero]
      exact hsum
  refine exists_partition_bounded_of_blocks _ hvalid hk ?_ ?_
  · rintro b hb _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> dsimp <;> omega
  · simp only [blocksLen_cons, blocksLen_nil, add_zero]
    exact hlen

private lemma exists_bounded_three {n M p₀ m₀ p₁ m₁ p₂ m₂ : ℕ} {k : ℤ}
    (hp₂ : 0 < p₂) (h₁₂ : p₂ ≤ p₁) (h₀₁ : p₁ ≤ p₀) (hp₀ : p₀ ≤ M)
    (hsum : p₀ * m₀ + (p₁ * m₁ + p₂ * m₂) = n) (hlen : m₀ + (m₁ + m₂) ≤ M)
    (hk : blockContentTwoSum [⟨p₀, m₀⟩, ⟨p₁, m₁⟩, ⟨p₂, m₂⟩] 0 = 2 * k) :
    ∃ lam : n.Partition,
      lam.totalContent = k ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ M ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ M :=
  exists_bounded_four (p₃ := 1) (m₃ := 0) (by omega) (by omega) h₁₂ h₀₁ hp₀
    (by omega) (by omega) (by simpa using hk)

/-! ### 2. Eigenvalue $0$ and Eigenvalue $1$ -/

/-- For every $n \ge 15$, there exists a partition $\lambda \vdash n$ of total content $0$ whose
first row and first column both have length at most $\lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_zero {n : ℕ} (hn : 15 ≤ n) :
    ∃ lam : n.Partition,
      lam.totalContent = 0 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · set m := n / 2 - 8
    refine exists_bounded_four (p₀ := m + 7) (m₀ := 1) (p₁ := 3) (m₁ := 1) (p₂ := 2) (m₂ := 1)
      (p₃ := 1) (m₃ := m + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) ?_
    simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]
    push_cast
    ring
  · set m := (n - 1) / 2 - 7
    refine exists_bounded_three (p₀ := m + 6) (m₀ := 1) (p₁ := 3) (m₁ := 2)
      (p₂ := 1) (m₂ := m + 3) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) ?_
    simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]
    push_cast
    ring

/-- For every $n \ge 15$, $0$ is an adjacency eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem eigenvalue_zero {n : ℕ} (hn : 15 ≤ n) : isEigenvalue n 0 := by
  obtain ⟨lam, htot, -, -⟩ := exists_partition_zero hn
  exact isEigenvalue_of_partition_eq lam htot

/-- Strengthened bounded-partition realization of eigenvalue $1$: for every $n \ge 15$, there
exists a partition $\lambda \vdash n$ with $\rho_\lambda = 1$ whose first row and first column
both have length at most $\lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_one_bounded {n : ℕ} (hn : 15 ≤ n) :
    ∃ lam : n.Partition,
      lam.totalContent = 1 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · set m := n / 2 - 8
    refine exists_bounded_four (p₀ := m + 5) (m₀ := 1) (p₁ := 4) (m₁ := 2) (p₂ := 2) (m₂ := 1)
      (p₃ := 1) (m₃ := m + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) ?_
    simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]
    push_cast
    ring
  · set m := (n - 1) / 2 - 7
    refine exists_bounded_three (p₀ := m + 7) (m₀ := 1) (p₁ := 3) (m₁ := 1)
      (p₂ := 1) (m₂ := m + 5) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) ?_
    simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]
    push_cast
    ring

/-- For every $n \ge 15$, there exists a partition $\lambda \vdash n$ of total content $1$ with
first row at most $\lfloor (n - 1) / 2 \rfloor$ and first column at most $\lfloor n / 2 \rfloor$. -/
theorem exists_partition_one {n : ℕ} (hn : 15 ≤ n) :
    ∃ lam : n.Partition,
      lam.totalContent = 1 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ n / 2 := by
  obtain ⟨lam, htot, hrow, hcol⟩ := exists_partition_one_bounded hn
  exact ⟨lam, htot, hrow, le_trans hcol (by omega)⟩

/-- For every $n \ge 15$, $1$ is an adjacency eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem eigenvalue_one {n : ℕ} (hn : 15 ≤ n) : isEigenvalue n 1 := by
  obtain ⟨lam, htot, -, -⟩ := exists_partition_one hn
  exact isEigenvalue_of_partition_eq lam htot

/-- For every $q \ge 7$, there exists a partition $\lambda \vdash 2q + 2$ of total content $1$
whose first row and first column both have length at most $q$. -/
theorem exists_partition_one_two_mul_add_two {q : ℕ} (hq : 7 ≤ q) :
    ∃ lam : (2 * q + 2).Partition,
      lam.totalContent = 1 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ q ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ q := by
  obtain ⟨lam, htot, hrow, hcol⟩ := exists_partition_one_bounded (n := 2 * q + 2) (by omega)
  exact ⟨lam, htot, le_trans hrow (by omega), le_trans hcol (by omega)⟩

/-! ### 3. Small Eigenvalues $2$ and $3$ -/

/-- For every odd $n \ge 11$, the partition
$\bigl(\frac{n - 3}{2}, 4, 2, 1 \times \frac{n - 9}{2}\bigr) \vdash n$ has total content $2$ and
satisfies both row and column bounds $\le \lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_small_two_odd {n : ℕ} (hn : 11 ≤ n) (hodd : n % 2 = 1) :
    ∃ lam : n.Partition,
      lam.totalContent = 2 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  set m := (n - 9) / 2
  refine exists_bounded_four (p₀ := m + 3) (m₀ := 1) (p₁ := 4) (m₁ := 1)
    (p₂ := 2) (m₂ := 1) (p₃ := 1) (m₃ := m) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) ?_
  simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]
  push_cast
  ring

/-- For every odd $n \ge 11$, $2$ is an adjacency eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem small_eigenvalue_two_odd {n : ℕ} (hn : 11 ≤ n) (hodd : n % 2 = 1) :
    isEigenvalue n 2 := by
  obtain ⟨lam, htot, -, -⟩ := exists_partition_small_two_odd hn hodd
  exact isEigenvalue_of_partition_eq lam htot

/-- For every even $n \ge 12$, the partition
$\bigl(\frac{n - 4}{2}, 4, 3, 1 \times \frac{n - 10}{2}\bigr) \vdash n$ has total content $2$ and
satisfies both row and column bounds $\le \lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_small_two_even {n : ℕ} (hn : 12 ≤ n) (heven : n % 2 = 0) :
    ∃ lam : n.Partition,
      lam.totalContent = 2 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  set m := (n - 10) / 2
  refine exists_bounded_four (p₀ := m + 3) (m₀ := 1) (p₁ := 4) (m₁ := 1)
    (p₂ := 3) (m₂ := 1) (p₃ := 1) (m₃ := m) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) ?_
  simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]
  push_cast
  ring

/-- For every even $n \ge 12$, $2$ is an adjacency eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem small_eigenvalue_two_even {n : ℕ} (hn : 12 ≤ n) (heven : n % 2 = 0) :
    isEigenvalue n 2 := by
  obtain ⟨lam, htot, -, -⟩ := exists_partition_small_two_even hn heven
  exact isEigenvalue_of_partition_eq lam htot

/-- For every $n \ge 15$, there exists a partition $\lambda \vdash n$ of total content $2$ whose
first row and first column both have length at most $\lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_two_of_ge_fifteen {n : ℕ} (hn : 15 ≤ n) :
    ∃ lam : n.Partition,
      lam.totalContent = 2 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · exact exists_partition_small_two_even (by omega) heven
  · exact exists_partition_small_two_odd (by omega) hodd

/-- For every $n \ge 15$, $2$ is an adjacency eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem eigenvalue_two_of_ge_fifteen {n : ℕ} (hn : 15 ≤ n) : isEigenvalue n 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · exact small_eigenvalue_two_even (by omega) heven
  · exact small_eigenvalue_two_odd (by omega) hodd

/-- For every odd $n \ge 13$, the partition
$\bigl(\frac{n - 5}{2}, 4 \times 2, 1 \times \frac{n - 11}{2}\bigr) \vdash n$ has total content
$3$ and satisfies both row and column bounds $\le \lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_small_three_odd {n : ℕ} (hn : 13 ≤ n) (hodd : n % 2 = 1) :
    ∃ lam : n.Partition,
      lam.totalContent = 3 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  set m := (n - 11) / 2
  refine exists_bounded_three (p₀ := m + 3) (m₀ := 1) (p₁ := 4) (m₁ := 2)
    (p₂ := 1) (m₂ := m) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) ?_
  simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]
  push_cast
  ring

/-- For every odd $n \ge 13$, $3$ is an adjacency eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem small_eigenvalue_three_odd {n : ℕ} (hn : 13 ≤ n) (hodd : n % 2 = 1) :
    isEigenvalue n 3 := by
  obtain ⟨lam, htot, -, -⟩ := exists_partition_small_three_odd hn hodd
  exact isEigenvalue_of_partition_eq lam htot

/-- For every even $n \ge 10$, the partition
$\bigl(\frac{n - 2}{2}, 4, 1 \times \frac{n - 6}{2}\bigr) \vdash n$ has total content $3$ and
satisfies both row and column bounds $\le \lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_small_three_even {n : ℕ} (hn : 10 ≤ n) (heven : n % 2 = 0) :
    ∃ lam : n.Partition,
      lam.totalContent = 3 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  set m := (n - 6) / 2
  refine exists_bounded_three (p₀ := m + 2) (m₀ := 1) (p₁ := 4) (m₁ := 1)
    (p₂ := 1) (m₂ := m) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) ?_
  simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]
  push_cast
  ring

/-- For every even $n \ge 10$, $3$ is an adjacency eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem small_eigenvalue_three_even {n : ℕ} (hn : 10 ≤ n) (heven : n % 2 = 0) :
    isEigenvalue n 3 := by
  obtain ⟨lam, htot, -, -⟩ := exists_partition_small_three_even hn heven
  exact isEigenvalue_of_partition_eq lam htot

/-- For every $n \ge 15$, there exists a partition $\lambda \vdash n$ of total content $3$ whose
first row and first column both have length at most $\lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_three_of_ge_fifteen {n : ℕ} (hn : 15 ≤ n) :
    ∃ lam : n.Partition,
      lam.totalContent = 3 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · exact exists_partition_small_three_even (by omega) heven
  · exact exists_partition_small_three_odd (by omega) hodd

/-- For every $n \ge 15$, $3$ is an adjacency eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem eigenvalue_three_of_ge_fifteen {n : ℕ} (hn : 15 ≤ n) : isEigenvalue n 3 := by
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · exact small_eigenvalue_three_even (by omega) heven
  · exact small_eigenvalue_three_odd (by omega) hodd

/-! ### 4. Sharpness of the Small-$n$ Bounds -/

private lemma length_le_sum_of_pos :
    ∀ (l : List ℕ), (∀ x ∈ l, 0 < x) → l.length ≤ l.sum
  | [], _ => Nat.zero_le _
  | a :: l, hpos => by
    have ha : 0 < a := hpos a List.mem_cons_self
    have hl := length_le_sum_of_pos l fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons]
    omega

private def rowListTwoContent : List ℕ → ℕ → ℤ
  | [], _ => 0
  | r :: rs, i => (r : ℤ) * ((r : ℤ) - 2 * (i : ℤ) - 1) + rowListTwoContent rs (i + 1)

private lemma sum_range_getElem_eq_rowListTwoContent :
    ∀ (rs : List ℕ) (s : ℕ),
      (∑ j ∈ Finset.range rs.length,
        (rs[j]! : ℤ) * ((rs[j]! : ℤ) - 2 * ((s + j : ℕ) : ℤ) - 1)) =
      rowListTwoContent rs s
  | [], _ => by simp [rowListTwoContent]
  | r :: rs, s => by
    rw [List.length_cons, Nat.add_comm _ 1, Finset.sum_range_add, rowListTwoContent]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.add_zero]
    congr 1
    rw [← sum_range_getElem_eq_rowListTwoContent rs (s + 1)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (r :: rs)[1 + j]! = rs[j]! := by rw [Nat.add_comm 1 j]; rfl
    rw [h1, show s + (1 + j) = (s + 1) + j by omega]

private def noPartitionWithTwoContent : ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → Bool
  | 0, rem, _, _, acc, target => !(rem == 0 && acc == target)
  | _ + 1, 0, _, _, acc, target => !(acc == target)
  | fuel + 1, rem + 1, cap, i, acc, target =>
    (List.range (min (rem + 1) cap)).all fun d ↦
      let r := d + 1
      noPartitionWithTwoContent fuel (rem - d) r (i + 1)
        (acc + (r : ℤ) * ((r : ℤ) - 2 * (i : ℤ) - 1)) target

private lemma ne_of_noPartitionWithTwoContent :
    ∀ (rs : List ℕ) (fuel cap i : ℕ) (acc target : ℤ),
      (∀ x ∈ rs, 0 < x) →
      (∀ x ∈ rs, x ≤ cap) →
      rs.Pairwise (· ≥ ·) →
      rs.length ≤ fuel →
      noPartitionWithTwoContent fuel rs.sum cap i acc target = true →
      acc + rowListTwoContent rs i ≠ target
  | [], 0, _, _, acc, target, _, _, _, _, hok => by
    simp only [List.sum_nil, noPartitionWithTwoContent, beq_self_eq_true, Bool.true_and,
      Bool.not_eq_true', beq_eq_false_iff_ne] at hok
    simpa [rowListTwoContent] using hok
  | [], _ + 1, _, _, acc, target, _, _, _, _, hok => by
    simp only [List.sum_nil, noPartitionWithTwoContent, Bool.not_eq_true',
      beq_eq_false_iff_ne] at hok
    simpa [rowListTwoContent] using hok
  | r :: rs, 0, _, _, _, _, _, _, _, hlen, _ => by simp at hlen
  | r :: rs, fuel + 1, cap, i, acc, target, hpos, hcap, hsort, hlen, hok => by
    have hr_pos : 0 < r := hpos r List.mem_cons_self
    have hr_cap : r ≤ cap := hcap r List.mem_cons_self
    have hsum_pos : 0 < (r :: rs).sum := by simp only [List.sum_cons]; omega
    obtain ⟨m, hm⟩ : ∃ m, (r :: rs).sum = m + 1 := ⟨(r :: rs).sum - 1, by omega⟩
    rw [hm] at hok
    simp only [noPartitionWithTwoContent, List.all_eq_true, List.mem_range] at hok
    have hd_mem : r - 1 < min (m + 1) cap := by
      have : r ≤ m + 1 := by simp only [List.sum_cons] at hm; omega
      omega
    have hstep := hok (r - 1) hd_mem
    have hr1 : r - 1 + 1 = r := by omega
    have hrem : m - (r - 1) = rs.sum := by simp only [List.sum_cons] at hm; omega
    rw [hr1, hrem] at hstep
    have hcons := List.pairwise_cons.mp hsort
    have hrec := ne_of_noPartitionWithTwoContent rs fuel r (i + 1)
      (acc + (r : ℤ) * ((r : ℤ) - 2 * (i : ℤ) - 1)) target
      (fun x hx ↦ hpos x (List.mem_cons_of_mem r hx))
      hcons.1 hcons.2 (by simp only [List.length_cons] at hlen; omega) hstep
    rw [rowListTwoContent, ← add_assoc]
    exact hrec

private lemma not_isEigenvalue_of_noPartition {n : ℕ} {k : ℤ}
    (hok : noPartitionWithTwoContent n n n 0 0 (2 * k) = true) :
    ¬ isEigenvalue n k := by
  rw [isEigenvalue_iff_exists_partition]
  rintro ⟨lam, hlam⟩
  set D := YoungDiagram.ofPartition lam
  have hsum : D.rowLens.sum = n := D.sum_rowLens_eq_card.trans (YoungDiagram.card_ofPartition lam)
  have hpos : ∀ x ∈ D.rowLens, 0 < x := fun x hx ↦ D.pos_of_mem_rowLens x hx
  have hcap : ∀ x ∈ D.rowLens, x ≤ n := by
    intro x hx
    have hle : x ≤ D.rowLens.sum := List.le_sum_of_mem hx
    omega
  have hsort : D.rowLens.Pairwise (· ≥ ·) :=
    List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦
      D.rowLens_sorted.getElem_ge_getElem_of_le hij.le
  have hlen : D.rowLens.length ≤ n := by
    have := length_le_sum_of_pos D.rowLens hpos
    omega
  have htwo := two_mul_totalContent_eq_sum_rowLen lam
  have hcol : D.colLen 0 = D.rowLens.length := D.length_rowLens.symm
  have hrl_eq :
      (∑ i ∈ Finset.range (D.colLen 0),
        (D.rowLen i : ℤ) * ((D.rowLen i : ℤ) - 2 * (i : ℤ) - 1)) =
      rowListTwoContent D.rowLens 0 := by
    rw [hcol, ← sum_range_getElem_eq_rowListTwoContent D.rowLens 0]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < D.rowLens.length := Finset.mem_range.mp hi
    have hget : D.rowLen i = D.rowLens[i]! := by
      rw [← YoungDiagram.get_rowLens (h := hi')]
      exact (getElem!_pos D.rowLens i hi').symm
    simp [hget]
  have hne := ne_of_noPartitionWithTwoContent D.rowLens n n 0 0 (2 * k)
    hpos hcap hsort hlen (hsum.symm ▸ hok)
  rw [zero_add, ← hrl_eq, ← htwo, hlam] at hne
  exact hne rfl

/-- $2$ is not an adjacency eigenvalue of $\mathrm{Cay}(S_9, T_9)$, showing that the odd bound
$n \ge 11$ in `small_eigenvalue_two_odd` is sharp. -/
theorem not_isEigenvalue_nine_two : ¬ isEigenvalue 9 2 :=
  not_isEigenvalue_of_noPartition (by decide)

/-- $2$ is not an adjacency eigenvalue of $\mathrm{Cay}(S_{10}, T_{10})$, showing that the even
bound $n \ge 12$ in `small_eigenvalue_two_even` is sharp. -/
theorem not_isEigenvalue_ten_two : ¬ isEigenvalue 10 2 :=
  not_isEigenvalue_of_noPartition (by decide)

/-- $3$ is not an adjacency eigenvalue of $\mathrm{Cay}(S_8, T_8)$, showing that the even bound
$n \ge 10$ in `small_eigenvalue_three_even` is sharp. -/
theorem not_isEigenvalue_eight_three : ¬ isEigenvalue 8 3 :=
  not_isEigenvalue_of_noPartition (by decide)

/-- $3$ is not an adjacency eigenvalue of $\mathrm{Cay}(S_{11}, T_{11})$, showing that the odd
bound $n \ge 13$ in `small_eigenvalue_three_odd` is sharp. -/
theorem not_isEigenvalue_eleven_three : ¬ isEigenvalue 11 3 :=
  not_isEigenvalue_of_noPartition (by decide)

/-- **Sharpness of the small-eigenvalue thresholds**: $2$ is not an adjacency eigenvalue of
$\mathrm{Cay}(S_n, T_n)$ for $n \in \{9, 10\}$, and $3$ is not an adjacency eigenvalue for
$n \in \{8, 11\}$. -/
theorem small_eigenvalue_sharpness :
    ¬ isEigenvalue 9 2 ∧ ¬ isEigenvalue 10 2 ∧
      ¬ isEigenvalue 8 3 ∧ ¬ isEigenvalue 11 3 :=
  ⟨not_isEigenvalue_nine_two, not_isEigenvalue_ten_two,
    not_isEigenvalue_eight_three, not_isEigenvalue_eleven_three⟩

end Papers.arxiv_2506_14419
