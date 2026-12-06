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

/-!
# Section 3.2: The Even Case

Explicit multiplicity-block partitions realizing every integer eigenvalue in the quadratic segment
$\bigl[\binom{a-1}{2} + 1, \binom{a}{2}\bigr]$ of the transposition graph $\mathrm{Cay}(S_n, T_n)$
when $n - a \equiv 0 \pmod 2$, formalizing Section 3.2 (Lemmas 3.6–3.12,
Corollary 3.2, and Theorem 3.2) of Ku and Xu (`arXiv:2506.14419v1`). Each construction
produces a partition $\lambda \vdash n$ whose first row and column height are bounded by
$\lfloor (n - 1) / 2 \rfloor$, supporting the inductive row-prepending argument in Section 4.

## Main declarations

- `Papers.arxiv_2506_14419.lemma_even`, `Papers.arxiv_2506_14419.exists_partition_even`:
  eigenvalue $\binom{a}{2}$ (Lemma 3.6).
- `Papers.arxiv_2506_14419.lemma_even1`, `Papers.arxiv_2506_14419.exists_partition_even1`:
  eigenvalue $\binom{a}{2} - 1$ (Lemma 3.7).
- `Papers.arxiv_2506_14419.lemma_even2`, `Papers.arxiv_2506_14419.exists_partition_even2`:
  eigenvalue $\binom{a}{2} - 2$ (Lemma 3.8).
- `Papers.arxiv_2506_14419.lemma_even3`, `Papers.arxiv_2506_14419.exists_partition_even3`:
  eigenvalue $\binom{a}{2} - 3$ (Lemma 3.9).
- `Papers.arxiv_2506_14419.lemma_even4`, `Papers.arxiv_2506_14419.exists_partition_even4`:
  eigenvalue $\binom{a}{2} - b$ for $4 \le b \le a - 2$ (Lemma 3.10).
- `Papers.arxiv_2506_14419.corollary_coreven`,
  `Papers.arxiv_2506_14419.exists_partition_coreven`: interval coverage for
  $3 \le a \le \lfloor (n + 4) / 5 \rfloor$ (Corollary 3.2).
- `Papers.arxiv_2506_14419.lemma_even5`, `Papers.arxiv_2506_14419.exists_partition_even5`,
  `Papers.arxiv_2506_14419.even5_table3_even_b_counterexample`: Table 3 partitions for
  $2 \le c \le b + 1$ (Lemma 3.11).
- `Papers.arxiv_2506_14419.lemma_even6`, `Papers.arxiv_2506_14419.exists_partition_even6`:
  Table 4 partitions for $b + 2 \le c \le a - 2$ (Lemma 3.12).
- `Papers.arxiv_2506_14419.theorem_x2`, `Papers.arxiv_2506_14419.exists_partition_x2`:
  complete even-parity segment theorem (Theorem 3.2).

## Source correspondence

Corresponds to `transposition_eigenvalue_V3.tex`
(`arXiv:2506.14419v1`, Section 3.2, lines 213–215 and 441–718):
- Lemma 3.6 (`even`, lines 448–459): `lemma_even`, `exists_partition_even`.
- Lemma 3.7 (`even1`, lines 461–470): `lemma_even1`, `exists_partition_even1`.
- Lemma 3.8 (`even2`, lines 472–483): `lemma_even2`, `exists_partition_even2`.
- Lemma 3.9 (`even3`, lines 485–495): `lemma_even3`, `exists_partition_even3`.
- Lemma 3.10 (`even4`, lines 498–525): `lemma_even4`, `exists_partition_even4`.
- Corollary 3.2 (`coreven`, lines 529–535): `corollary_coreven`, `exists_partition_coreven`.
- Lemma 3.11 (`even5`) & Table 3 (lines 548–624): `lemma_even5`, `exists_partition_even5`.
- Lemma 3.12 (`even6`) & Table 4 (lines 631–695): `lemma_even6`, `exists_partition_even6`.
- Theorem 3.2 (`x2`, lines 213–215, 716–718): `theorem_x2`, `exists_partition_x2`.
-/

public section

namespace Papers.arxiv_2506_14419

/-! ### Internal Block-Chain Verification Helpers -/

/-- Recursive positivity and monotonicity chain on `PartBlock` part sizes under cap `M`. -/
private def BlocksChain : ℕ → List PartBlock → Prop
  | _, [] => True
  | M, b :: bs => 0 < b.part ∧ b.part ≤ M ∧ BlocksChain b.part bs

@[local simp]
private theorem BlocksChain_nil (M : ℕ) : BlocksChain M [] = True := (rfl)

@[local simp]
private theorem BlocksChain_cons (M p m : ℕ) (bs : List PartBlock) :
    BlocksChain M (⟨p, m⟩ :: bs) = (0 < p ∧ p ≤ M ∧ BlocksChain p bs) := (rfl)

private theorem BlocksChain.mono {M M' : ℕ} {bs : List PartBlock} (h : BlocksChain M bs)
    (hle : M ≤ M') : BlocksChain M' bs := by
  cases bs with
  | nil => trivial
  | cons b bs => exact ⟨h.1, le_trans h.2.1 hle, h.2.2⟩

private theorem BlocksChain.part_pos {M : ℕ} {bs : List PartBlock} (h : BlocksChain M bs) :
    ∀ b ∈ bs, 0 < b.mult → 0 < b.part := by
  induction bs generalizing M with
  | nil => simp
  | cons b₀ bs ih =>
    simp only [List.mem_cons]
    rintro b (rfl | hb) hm
    · exact h.1
    · exact ih h.2.2 b hb hm

private theorem BlocksChain.part_le {M : ℕ} {bs : List PartBlock} (h : BlocksChain M bs) :
    ∀ b ∈ bs, 0 < b.mult → b.part ≤ M := by
  induction bs generalizing M with
  | nil => simp
  | cons b₀ bs ih =>
    simp only [List.mem_cons]
    rintro b (rfl | hb) hm
    · exact h.2.1
    · exact ih (h.2.2.mono h.2.1) b hb hm

private theorem BlocksChain.adj_le {M : ℕ} {bs : List PartBlock} (h : BlocksChain M bs) :
    ∀ i (hi : i + 1 < bs.length), bs[i + 1].part ≤ bs[i].part := by
  induction bs generalizing M with
  | nil => intro i hi; simp at hi
  | cons b₀ bs ih =>
    intro i hi
    cases bs with
    | nil => simp at hi
    | cons b₁ bs' =>
      cases i with
      | zero => exact h.2.2.2.1
      | succ j => exact ih h.2.2 j (Nat.lt_of_succ_lt_succ hi)

private theorem validBlocks_of_chain {n M : ℕ} (bs : List PartBlock) (hchain : BlocksChain M bs)
    (hsum : blocksSum bs = n) : ValidBlocks n bs :=
  validBlocks_of_adjacent bs hchain.part_pos hchain.adj_le hsum

private theorem exists_bounded_of_chain {n M : ℕ} {k : ℤ} (bs : List PartBlock)
    (hchain : BlocksChain M bs) (hsum : blocksSum bs = n) (hlen : blocksLen bs ≤ M)
    (hk : blockContentTwoSum bs 0 = 2 * k) :
    ∃ lam : n.Partition,
      lam.totalContent = k ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ M ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ M :=
  exists_partition_bounded_of_blocks bs (validBlocks_of_chain bs hchain hsum) hk
    hchain.part_le hlen

private theorem two_mul_choose_two (a : ℕ) :
    2 * (a.choose 2 : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

private theorem choose_two_pred_add_one {a : ℕ} (ha : 2 ≤ a) :
    ((a - 1).choose 2 : ℤ) + 1 = (a.choose 2 : ℤ) - ((a : ℤ) - 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, a = d + 2 := ⟨a - 2, by omega⟩
  have h1 := two_mul_choose_two (d + 1)
  have h2 := two_mul_choose_two (d + 2)
  have hd : d + 2 - 1 = d + 1 := by omega
  rw [hd]
  push_cast at h1 h2 ⊢
  linarith

/-! ### 1. Base Constructions (Lemmas 3.6–3.10) -/

/-- Bounded partition for **Lemma 3.6** (`even`): for $n \ge 13$ and
$3 \le a \le \lfloor (n - 4) / 3 \rfloor$ with $n - a$ even, the partition
$\bigl((n - a - 2)/2,\, a + 1,\, 4,\, 1 \times (n - a - 8)/2\bigr)$ has total content
$\binom{a}{2}$ and first row and column height at most $\lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_even {n a : ℕ} (hn : 13 ≤ n) (ha1 : 3 ≤ a) (ha2 : a ≤ (n - 4) / 3)
    (hpar : (n - a) % 2 = 0) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  have hn4 : a * 3 + 4 ≤ n :=
    (Nat.le_sub_iff_add_le (le_trans (by decide : 4 ≤ 13) hn)).mp
      ((Nat.le_div_iff_mul_le (by decide)).mp ha2)
  set m := (n - a - 8) / 2
  set p₀ := (n - a - 2) / 2
  have hp₀ : p₀ = m + 3 := by omega
  refine exists_bounded_of_chain [⟨p₀, 1⟩, ⟨a + 1, 1⟩, ⟨4, 1⟩, ⟨1, m⟩] ?_ ?_ ?_ ?_
  · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
  · simp only [blocksSum_cons, blocksSum_nil]; omega
  · simp only [blocksLen_cons, blocksLen_nil]; omega
  · rw [hp₀, two_mul_choose_two]
    simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]
    push_cast
    ring

/-- **Lemma 3.6** (`even`): for $n \ge 13$ and $3 \le a \le \lfloor (n - 4) / 3 \rfloor$ with
$n - a \equiv 0 \pmod 2$, $\binom{a}{2}$ is an eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem lemma_even {n a : ℕ} (hn : 13 ≤ n) (ha1 : 3 ≤ a) (ha2 : a ≤ (n - 4) / 3)
    (hpar : (n - a) % 2 = 0) :
    isEigenvalue n (a.choose 2 : ℤ) := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_even hn ha1 ha2 hpar
  exact isEigenvalue_of_partition_eq lam hlam

/-- Bounded partition for **Lemma 3.7** (`even1`): for $n \ge 10$ and
$2 \le a \le \lfloor (n - 2) / 3 \rfloor$ with $n - a$ even, the partition
$\bigl((n - a)/2,\, a + 1,\, 2,\, 1 \times (n - a - 6)/2\bigr)$ has total content
$\binom{a}{2} - 1$ and first row and column height at most $\lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_even1 {n a : ℕ} (hn : 10 ≤ n) (ha1 : 2 ≤ a) (ha2 : a ≤ (n - 2) / 3)
    (hpar : (n - a) % 2 = 0) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - 1 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  have hn2 : a * 3 + 2 ≤ n :=
    (Nat.le_sub_iff_add_le (le_trans (by decide : 2 ≤ 10) hn)).mp
      ((Nat.le_div_iff_mul_le (by decide)).mp ha2)
  set m := (n - a - 6) / 2
  set p₀ := (n - a) / 2
  have hp₀ : p₀ = m + 3 := by omega
  refine exists_bounded_of_chain [⟨p₀, 1⟩, ⟨a + 1, 1⟩, ⟨2, 1⟩, ⟨1, m⟩] ?_ ?_ ?_ ?_
  · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
  · simp only [blocksSum_cons, blocksSum_nil]; omega
  · simp only [blocksLen_cons, blocksLen_nil]; omega
  · rw [hp₀, mul_sub, two_mul_choose_two]
    simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]
    push_cast
    ring

/-- **Lemma 3.7** (`even1`): for $n \ge 10$ and $2 \le a \le \lfloor (n - 2) / 3 \rfloor$ with
$n - a \equiv 0 \pmod 2$, $\binom{a}{2} - 1$ is an eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem lemma_even1 {n a : ℕ} (hn : 10 ≤ n) (ha1 : 2 ≤ a) (ha2 : a ≤ (n - 2) / 3)
    (hpar : (n - a) % 2 = 0) :
    isEigenvalue n ((a.choose 2 : ℤ) - 1) := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_even1 hn ha1 ha2 hpar
  exact isEigenvalue_of_partition_eq lam hlam

/-- Bounded partition for **Lemma 3.8** (`even2`): for $n \ge 27$ and
$5 \le a \le \lfloor (n - 12) / 3 \rfloor$ with $n - a$ even, the partition
$\bigl((n - a - 10)/2,\, a + 1,\, 6,\, 5,\, 3,\, 1 \times (n - a - 20)/2\bigr)$ has total content
$\binom{a}{2} - 2$ and first row and column height at most $\lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_even2 {n a : ℕ} (hn : 27 ≤ n) (ha1 : 5 ≤ a) (ha2 : a ≤ (n - 12) / 3)
    (hpar : (n - a) % 2 = 0) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - 2 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  have hn12 : a * 3 + 12 ≤ n :=
    (Nat.le_sub_iff_add_le (le_trans (by decide : 12 ≤ 27) hn)).mp
      ((Nat.le_div_iff_mul_le (by decide)).mp ha2)
  set m := (n - a - 20) / 2
  set p₀ := (n - a - 10) / 2
  have hp₀ : p₀ = m + 5 := by omega
  refine exists_bounded_of_chain
      [⟨p₀, 1⟩, ⟨a + 1, 1⟩, ⟨6, 1⟩, ⟨5, 1⟩, ⟨3, 1⟩, ⟨1, m⟩] ?_ ?_ ?_ ?_
  · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
  · simp only [blocksSum_cons, blocksSum_nil]; omega
  · simp only [blocksLen_cons, blocksLen_nil]; omega
  · rw [hp₀, mul_sub, two_mul_choose_two]
    simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]
    push_cast
    ring

/-- **Lemma 3.8** (`even2`): for $n \ge 27$ and $5 \le a \le \lfloor (n - 12) / 3 \rfloor$ with
$n - a \equiv 0 \pmod 2$, $\binom{a}{2} - 2$ is an eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem lemma_even2 {n a : ℕ} (hn : 27 ≤ n) (ha1 : 5 ≤ a) (ha2 : a ≤ (n - 12) / 3)
    (hpar : (n - a) % 2 = 0) :
    isEigenvalue n ((a.choose 2 : ℤ) - 2) := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_even2 hn ha1 ha2 hpar
  exact isEigenvalue_of_partition_eq lam hlam

/-- Bounded partition for **Lemma 3.9** (`even3`): for $n \ge 19$ and
$5 \le a \le \lfloor (n - 4) / 3 \rfloor$ with $n - a$ even, the partition
$\bigl((n - a - 2)/2,\, a + 1,\, 3,\, 2,\, 1 \times (n - a - 10)/2\bigr)$ has total content
$\binom{a}{2} - 3$ and first row and column height at most $\lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_even3 {n a : ℕ} (hn : 19 ≤ n) (ha1 : 5 ≤ a) (ha2 : a ≤ (n - 4) / 3)
    (hpar : (n - a) % 2 = 0) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - 3 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  have hn4 : a * 3 + 4 ≤ n :=
    (Nat.le_sub_iff_add_le (le_trans (by decide : 4 ≤ 19) hn)).mp
      ((Nat.le_div_iff_mul_le (by decide)).mp ha2)
  set m := (n - a - 10) / 2
  set p₀ := (n - a - 2) / 2
  have hp₀ : p₀ = m + 4 := by omega
  refine exists_bounded_of_chain [⟨p₀, 1⟩, ⟨a + 1, 1⟩, ⟨3, 1⟩, ⟨2, 1⟩, ⟨1, m⟩] ?_ ?_ ?_ ?_
  · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
  · simp only [blocksSum_cons, blocksSum_nil]; omega
  · simp only [blocksLen_cons, blocksLen_nil]; omega
  · rw [hp₀, mul_sub, two_mul_choose_two]
    simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]
    push_cast
    ring

/-- **Lemma 3.9** (`even3`): for $n \ge 19$ and $5 \le a \le \lfloor (n - 4) / 3 \rfloor$ with
$n - a \equiv 0 \pmod 2$, $\binom{a}{2} - 3$ is an eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem lemma_even3 {n a : ℕ} (hn : 19 ≤ n) (ha1 : 5 ≤ a) (ha2 : a ≤ (n - 4) / 3)
    (hpar : (n - a) % 2 = 0) :
    isEigenvalue n ((a.choose 2 : ℤ) - 3) := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_even3 hn ha1 ha2 hpar
  exact isEigenvalue_of_partition_eq lam hlam

/-- Bounded partition for **Lemma 3.10** (`even4`): for $n \ge 26$,
$6 \le a \le \lfloor (n + 4) / 5 \rfloor$ with $n - a$ even, and $4 \le b \le a - 2$, the
partition
$\bigl((n - a - 2b + 2)/2,\, a + 1,\, b + 1,\, 3,\, 2 \times (b - 3),\,
1 \times (n - a - 4b)/2\bigr)$ has total content $\binom{a}{2} - b$ and first row and column
height at most $\lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_even4 {n a b : ℕ} (hn : 26 ≤ n) (ha1 : 6 ≤ a) (ha2 : a ≤ (n + 4) / 5)
    (hpar : (n - a) % 2 = 0) (hb1 : 4 ≤ b) (hb2 : b + 2 ≤ a) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - (b : ℤ) ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  have hn5 : a * 5 ≤ n + 4 := le_trans ((Nat.le_div_iff_mul_le (by decide)).mp ha2)
    (Nat.add_le_add_right hn 4 |> fun _ ↦ le_refl _)
  set m := (n - a - 4 * b) / 2
  set d := b - 3
  set p₀ := (n - a - 2 * b + 2) / 2
  have hb : b = d + 3 := by omega
  have hp₀ : p₀ = m + d + 4 := by omega
  refine exists_bounded_of_chain
      [⟨p₀, 1⟩, ⟨a + 1, 1⟩, ⟨b + 1, 1⟩, ⟨3, 1⟩, ⟨2, d⟩, ⟨1, m⟩] ?_ ?_ ?_ ?_
  · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
  · simp only [blocksSum_cons, blocksSum_nil]; omega
  · simp only [blocksLen_cons, blocksLen_nil]; omega
  · rw [hp₀, hb, mul_sub, two_mul_choose_two]
    simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]
    push_cast
    ring

/-- **Lemma 3.10** (`even4`): for $n \ge 26$, $6 \le a \le \lfloor (n + 4) / 5 \rfloor$ with
$n - a \equiv 0 \pmod 2$, and $4 \le b \le a - 2$, $\binom{a}{2} - b$ is an eigenvalue of
$\mathrm{Cay}(S_n, T_n)$. -/
theorem lemma_even4 {n a b : ℕ} (hn : 26 ≤ n) (ha1 : 6 ≤ a) (ha2 : a ≤ (n + 4) / 5)
    (hpar : (n - a) % 2 = 0) (hb1 : 4 ≤ b) (hb2 : b + 2 ≤ a) :
    isEigenvalue n ((a.choose 2 : ℤ) - (b : ℤ)) := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_even4 hn ha1 ha2 hpar hb1 hb2
  exact isEigenvalue_of_partition_eq lam hlam

/-! ### 2. Small-$a$ Interval Coverage (Corollary 3.2) -/

private theorem exists_partition_coreven_a4_c2 {n : ℕ} (hn : 27 ≤ n) (hpar : (n - 4) % 2 = 0) :
    ∃ lam : n.Partition,
      lam.totalContent = 4 ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  set m := (n - 18) / 2
  set p₀ := (n - 8) / 2
  have hp₀ : p₀ = m + 5 := by omega
  refine exists_bounded_of_chain [⟨p₀, 1⟩, ⟨6, 1⟩, ⟨3, 1⟩, ⟨2, 2⟩, ⟨1, m⟩] ?_ ?_ ?_ ?_
  · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
  · simp only [blocksSum_cons, blocksSum_nil]; omega
  · simp only [blocksLen_cons, blocksLen_nil]; omega
  · rw [hp₀]
    simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]
    push_cast
    ring

/-- Bounded partition for **Corollary 3.2** (`coreven`): for $n \ge 27$,
$3 \le a \le \lfloor (n + 4) / 5 \rfloor$ with $n - a \equiv 0 \pmod 2$, and every integer
$k \in \bigl[\binom{a-1}{2} + 1, \binom{a}{2}\bigr]$, there exists $\lambda \vdash n$ with
$\rho_\lambda = k$ and first row and column height at most $\lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_coreven {n a : ℕ} (hn : 27 ≤ n) (ha1 : 3 ≤ a) (ha2 : a ≤ (n + 4) / 5)
    (hpar : (n - a) % 2 = 0) {k : ℤ} (hk1 : ((a - 1).choose 2 : ℤ) + 1 ≤ k)
    (hk2 : k ≤ (a.choose 2 : ℤ)) :
    ∃ lam : n.Partition,
      lam.totalContent = k ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  have hlow := choose_two_pred_add_one (by omega : 2 ≤ a)
  obtain ⟨c, rfl, hc_le⟩ : ∃ c : ℕ, k = (a.choose 2 : ℤ) - (c : ℤ) ∧ c + 2 ≤ a :=
    ⟨((a.choose 2 : ℤ) - k).toNat, by omega, by omega⟩
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · simpa using exists_partition_even (by omega) ha1 (by omega) hpar
  · rcases eq_or_lt_of_le (by omega : 1 ≤ c) with hc1 | hc2
    · subst hc1
      simpa using exists_partition_even1 (by omega) (by omega) (by omega) hpar
    · rcases eq_or_lt_of_le (by omega : 4 ≤ a) with rfl | ha5
      · have hc_eq : c = 2 := by omega
        subst hc_eq
        have h4 : ((4 : ℕ).choose 2 : ℤ) - ((2 : ℕ) : ℤ) = 4 := by decide
        rw [h4]
        exact exists_partition_coreven_a4_c2 hn hpar
      · rcases eq_or_lt_of_le (by omega : 2 ≤ c) with rfl | hc3
        · by_cases h28 : n = 28 ∧ a = 6
          · rcases h28 with ⟨rfl, rfl⟩
            refine exists_bounded_of_chain [⟨13, 1⟩, ⟨2, 5⟩, ⟨1, 5⟩] ?_ (by simp) (by simp) ?_
            · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
            · have hbin : ((6 : ℕ).choose 2 : ℤ) - ((2 : ℕ) : ℤ) = 13 := by decide
              rw [hbin]; simp
          · by_cases h31 : n = 31 ∧ a = 7
            · rcases h31 with ⟨rfl, rfl⟩
              refine exists_bounded_of_chain
                  [⟨13, 1⟩, ⟨6, 1⟩, ⟨2, 2⟩, ⟨1, 8⟩] ?_ (by simp) (by simp) ?_
              · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
              · have hbin : ((7 : ℕ).choose 2 : ℤ) - ((2 : ℕ) : ℤ) = 19 := by decide
                rw [hbin]; simp
            · exact exists_partition_even2 hn (by omega) (by omega) hpar
        · rcases eq_or_lt_of_le (by omega : 3 ≤ c) with rfl | hc4
          · exact exists_partition_even3 (by omega) (by omega) (by omega) hpar
          · exact exists_partition_even4 (by omega) (by omega) ha2 hpar (by omega) hc_le

/-- **Corollary 3.2** (`coreven`): for $n \ge 27$ and
$3 \le a \le \lfloor (n + 4) / 5 \rfloor$ with $n - a \equiv 0 \pmod 2$, every integer in
$\bigl[\binom{a-1}{2} + 1, \binom{a}{2}\bigr]$ is an eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem corollary_coreven {n a : ℕ} (hn : 27 ≤ n) (ha1 : 3 ≤ a) (ha2 : a ≤ (n + 4) / 5)
    (hpar : (n - a) % 2 = 0) {k : ℤ} (hk1 : ((a - 1).choose 2 : ℤ) + 1 ≤ k)
    (hk2 : k ≤ (a.choose 2 : ℤ)) :
    isEigenvalue n k := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_coreven hn ha1 ha2 hpar hk1 hk2
  exact isEigenvalue_of_partition_eq lam hlam

/-! ### 3. Intermediate-$c$ Constructions (Lemma 3.11 & Table 3) -/

/-- Bounded partition for **Lemma 3.11** (`even5`, Table 3): for $n \ge 45$,
$\lceil (n + 4) / 5 \rceil \le a \le \lfloor (n - 15) / 3 \rfloor$ with $n - a$ even,
$b = (n - 3a + 2) / 2$, and $2 \le c \le b + 1$, there exists $\lambda \vdash n$ with
$\rho_\lambda = \binom{a}{2} - c$ and first row and column height at most
$\lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_even5 {n a c : ℕ} (hn : 45 ≤ n) (ha1 : (n + 8) / 5 ≤ a)
    (ha2 : a ≤ (n - 15) / 3) (hpar : (n - a) % 2 = 0) (hc1 : 2 ≤ c)
    (hc2 : c ≤ (n - 3 * a + 2) / 2 + 1) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - (c : ℤ) ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  have hn15 : a * 3 + 15 ≤ n :=
    (Nat.le_sub_iff_add_le (le_trans (by decide : 15 ≤ 45) hn)).mp
      ((Nat.le_div_iff_mul_le (by decide)).mp ha2)
  set b := (n - 3 * a + 2) / 2
  rcases le_or_gt c ((b - 1) / 2) with hrow1 | hgt1
  · set u := c - 2; set v := b - 2 * c - 1; set w := a - b + c - 3
    set p₂ := 3 + b - c; set p₃ := 3 + c; set m₃ := c - 1
    have hp₂ : p₂ = u + v + 6 := by omega
    have hp₃ : p₃ = u + 5 := by omega
    have hm₃ : m₃ = u + 1 := by omega
    have ha : a = u + v + w + 6 := by omega
    have hc : c = u + 2 := by omega
    refine exists_bounded_of_chain [⟨a, 2⟩, ⟨p₂, 1⟩, ⟨p₃, 1⟩, ⟨3, m₃⟩, ⟨2, v⟩, ⟨1, w⟩]
        ?_ ?_ ?_ ?_
    · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
    · simp only [blocksSum_cons, blocksSum_nil]; omega
    · simp only [blocksLen_cons, blocksLen_nil]; omega
    · rw [hp₂, hp₃, hm₃, ha, hc, mul_sub, two_mul_choose_two]
      simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]; push_cast; ring
  · rcases eq_or_lt_of_le (by omega : (b + 1) / 2 ≤ c) with hmid | hgt2
    · rcases Nat.mod_two_eq_zero_or_one b with hbeven | hbodd
      · set u := b / 2 - 5; set w := a - b / 2 - 5
        set p₁ := a - 1; set p₂ := b / 2 + 4; set p₃ := b / 2 + 2; set m₅ := b / 2 - 3
        have hp₁ : p₁ = u + w + 9 := by omega
        have hp₂ : p₂ = u + 9 := by omega
        have hp₃ : p₃ = u + 7 := by omega
        have hm₅ : m₅ = u + 2 := by omega
        have ha : a = u + w + 10 := by omega
        have hc : c = u + 5 := by omega
        refine exists_bounded_of_chain
            [⟨a, 1⟩, ⟨p₁, 1⟩, ⟨p₂, 1⟩, ⟨p₃, 1⟩, ⟨5, 1⟩, ⟨3, m₅⟩, ⟨2, 1⟩, ⟨1, w⟩] ?_ ?_ ?_ ?_
        · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
        · simp only [blocksSum_cons, blocksSum_nil]; omega
        · simp only [blocksLen_cons, blocksLen_nil]; omega
        · rw [hp₁, hp₂, hp₃, hm₅, ha, hc, mul_sub, two_mul_choose_two]
          simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]; push_cast; ring
      · set u := (b - 9) / 2; set w := a - (b + 9) / 2
        set p₁ := a - 1; set p₂ := (b + 7) / 2; set p₃ := (b + 5) / 2; set m₅ := (b - 5) / 2
        have hp₁ : p₁ = u + w + 8 := by omega
        have hp₂ : p₂ = u + 8 := by omega
        have hp₃ : p₃ = u + 7 := by omega
        have hm₅ : m₅ = u + 2 := by omega
        have ha : a = u + w + 9 := by omega
        have hc : c = u + 5 := by omega
        refine exists_bounded_of_chain
            [⟨a, 1⟩, ⟨p₁, 1⟩, ⟨p₂, 1⟩, ⟨p₃, 1⟩, ⟨5, 1⟩, ⟨3, m₅⟩, ⟨1, w⟩] ?_ ?_ ?_ ?_
        · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
        · simp only [blocksSum_cons, blocksSum_nil]; omega
        · simp only [blocksLen_cons, blocksLen_nil]; omega
        · rw [hp₁, hp₂, hp₃, hm₅, ha, hc, mul_sub, two_mul_choose_two]
          simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]; push_cast; ring
    · rcases le_or_gt c (b - 1) with hrow3 | hgt3
      · by_cases hbdry : a = b + 1 ∧ c = b - 1
        · set u := a - 10; set p₁ := a - 1; set m₄ := a - 8
          have hp₁ : p₁ = u + 9 := by omega
          have hm₄ : m₄ = u + 2 := by omega
          have ha : a = u + 10 := by omega
          have hc : c = u + 8 := by omega
          refine exists_bounded_of_chain
              [⟨a, 1⟩, ⟨p₁, 2⟩, ⟨7, 1⟩, ⟨3, 2⟩, ⟨2, m₄⟩, ⟨1, 1⟩] ?_ ?_ ?_ ?_
          · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
          · simp only [blocksSum_cons, blocksSum_nil]; omega
          · simp only [blocksLen_cons, blocksLen_nil]; omega
          · rw [hp₁, hm₄, ha, hc, mul_sub, two_mul_choose_two]
            simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]; push_cast; ring
        · set u := b - 1 - c; set v := 2 * c - b - 1; set w := a - c - 3
          set p₁ := 2 + c; set p₂ := b - c + 4
          have hp₁ : p₁ = u + v + 4 := by omega
          have hp₂ : p₂ = u + 5 := by omega
          have ha : a = u + v + w + 5 := by omega
          have hc : c = u + v + 2 := by omega
          refine exists_bounded_of_chain
              [⟨a, 2⟩, ⟨p₁, 1⟩, ⟨p₂, 1⟩, ⟨3, u⟩, ⟨2, v⟩, ⟨1, w⟩] ?_ ?_ ?_ ?_
          · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
          · simp only [blocksSum_cons, blocksSum_nil]; omega
          · simp only [blocksLen_cons, blocksLen_nil]; omega
          · rw [hp₁, hp₂, ha, hc, mul_sub, two_mul_choose_two]
            simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]; push_cast; ring
      · rcases eq_or_lt_of_le (by omega : b ≤ c) with hrow4 | hrow5
        · set u := b - 7; set w := a - b - 1; set p₁ := a - 1; set p₂ := b - 1
          have hp₁ : p₁ = u + w + 7 := by omega
          have hp₂ : p₂ = u + 6 := by omega
          have ha : a = u + w + 8 := by omega
          have hc : c = u + 7 := by omega
          refine exists_bounded_of_chain
              [⟨a, 1⟩, ⟨p₁, 1⟩, ⟨p₂, 1⟩, ⟨6, 2⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, w⟩] ?_ ?_ ?_ ?_
          · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
          · simp only [blocksSum_cons, blocksSum_nil]; omega
          · simp only [blocksLen_cons, blocksLen_nil]; omega
          · rw [hp₁, hp₂, ha, hc, mul_sub, two_mul_choose_two]
            simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]; push_cast; ring
        · set u := b - 5; set w := a - b - 1
          have hb : b = u + 5 := by omega
          have ha : a = u + w + 6 := by omega
          have hc : c = u + 6 := by omega
          refine exists_bounded_of_chain
              [⟨a, 2⟩, ⟨b, 1⟩, ⟨5, 1⟩, ⟨4, 1⟩, ⟨2, u⟩, ⟨1, w⟩] ?_ ?_ ?_ ?_
          · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
          · simp only [blocksSum_cons, blocksSum_nil]; omega
          · simp only [blocksLen_cons, blocksLen_nil]; omega
          · rw [hb, ha, hc, mul_sub, two_mul_choose_two]
            simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]; push_cast; ring

/-- **Lemma 3.11** (`even5`): for $n \ge 45$,
$\lceil (n + 4) / 5 \rceil \le a \le \lfloor (n - 15) / 3 \rfloor$ with $n - a \equiv 0 \pmod 2$,
$b = (n - 3a + 2) / 2$, and $2 \le c \le b + 1$, $\binom{a}{2} - c$ is an eigenvalue of
$\mathrm{Cay}(S_n, T_n)$. -/
theorem lemma_even5 {n a c : ℕ} (hn : 45 ≤ n) (ha1 : (n + 8) / 5 ≤ a)
    (ha2 : a ≤ (n - 15) / 3) (hpar : (n - a) % 2 = 0) (hc1 : 2 ≤ c)
    (hc2 : c ≤ (n - 3 * a + 2) / 2 + 1) :
    isEigenvalue n ((a.choose 2 : ℤ) - (c : ℤ)) := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_even5 hn ha1 ha2 hpar hc1 hc2
  exact isEigenvalue_of_partition_eq lam hlam

/-- Counterexample to the printed even-$b$ row of Table 3 in Lemma 3.11 (`even5`) at
$(n, a, b, c) = (51, 11, 10, 5)$ (inside Lemma 3.11's domain:
$45 \le 51$, $\lceil (51 + 4) / 5 \rceil = 11 \le 11 \le \lfloor (51 - 15) / 3 \rfloor = 12$,
$(51 - 11) \bmod 2 = 0$, $b = (51 - 33 + 2) / 2 = 10$ even, and $2 \le 5 \le 11$): the printed
block list $(11, 10, 9, 8, 5, 3 \times 4, 1)$ has `blocksSum = 56 ≠ 51` (and hence is not a
partition of $51$), whereas the repaired block list
$(11, 10, 9, 7, 5, 3 \times 2, 2, 1)$ sums to $51$ and yields a valid partition of $51$ with
total content $50 = \binom{11}{2} - 5$. -/
theorem even5_table3_even_b_counterexample :
    (45 ≤ 51 ∧ (51 + 8) / 5 ≤ 11 ∧ 11 ≤ (51 - 15) / 3 ∧ (51 - 11) % 2 = 0 ∧
        (51 - 3 * 11 + 2) / 2 = 10 ∧ 10 % 2 = 0 ∧ 2 ≤ 5 ∧ 5 ≤ 10 + 1) ∧
      blocksSum [⟨11, 1⟩, ⟨10, 1⟩, ⟨9, 1⟩, ⟨8, 1⟩, ⟨5, 1⟩, ⟨3, 4⟩, ⟨1, 1⟩] = 56 ∧
      ¬ ValidBlocks 51 [⟨11, 1⟩, ⟨10, 1⟩, ⟨9, 1⟩, ⟨8, 1⟩, ⟨5, 1⟩, ⟨3, 4⟩, ⟨1, 1⟩] ∧
      ∃ h : ValidBlocks 51
          [⟨11, 1⟩, ⟨10, 1⟩, ⟨9, 1⟩, ⟨7, 1⟩, ⟨5, 1⟩, ⟨3, 2⟩, ⟨2, 1⟩, ⟨1, 1⟩],
        blocksSum [⟨11, 1⟩, ⟨10, 1⟩, ⟨9, 1⟩, ⟨7, 1⟩, ⟨5, 1⟩, ⟨3, 2⟩, ⟨2, 1⟩, ⟨1, 1⟩] = 51 ∧
          (partitionOfBlocks
              [⟨11, 1⟩, ⟨10, 1⟩, ⟨9, 1⟩, ⟨7, 1⟩, ⟨5, 1⟩, ⟨3, 2⟩, ⟨2, 1⟩, ⟨1, 1⟩]
              h).totalContent = ((11 : ℕ).choose 2 : ℤ) - 5 := by
  refine ⟨by decide, by simp, fun hv ↦ by have hs := hv.sum_eq; simp at hs, ?_⟩
  have hv : ValidBlocks 51
      [⟨11, 1⟩, ⟨10, 1⟩, ⟨9, 1⟩, ⟨7, 1⟩, ⟨5, 1⟩, ⟨3, 2⟩, ⟨2, 1⟩, ⟨1, 1⟩] :=
    validBlocks_of_chain (M := 11) _
      (by simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega) (by simp)
  refine ⟨hv, by simp, ?_⟩
  have h2 := two_mul_totalContent_partitionOfBlocks _ hv
  have hc : blockContentTwoSum
      [⟨11, 1⟩, ⟨10, 1⟩, ⟨9, 1⟩, ⟨7, 1⟩, ⟨5, 1⟩, ⟨3, 2⟩, ⟨2, 1⟩, ⟨1, 1⟩] 0 = 100 := by simp
  have hbin : ((11 : ℕ).choose 2 : ℤ) - 5 = 50 := by decide
  linarith

/-! ### 4. Large-$c$ Constructions (Lemma 3.12 & Table 4) -/

/-- Bounded partition for **Lemma 3.12** (`even6`, Table 4): for $n \ge 45$,
$\lceil (n + 10) / 5 \rceil \le a \le \lfloor (n - 2) / 3 \rfloor$ with $n - a$ even,
$b = (n - 3a + 2) / 2$, and $b + 2 \le c \le a - 2$, there exists $\lambda \vdash n$ with
$\rho_\lambda = \binom{a}{2} - c$ and first row and column height at most
$\lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_even6 {n a c : ℕ} (hn : 45 ≤ n) (ha1 : (n + 14) / 5 ≤ a)
    (ha2 : a ≤ (n - 2) / 3) (hpar : (n - a) % 2 = 0) (hc1 : (n - 3 * a + 2) / 2 + 2 ≤ c)
    (hc2 : c + 2 ≤ a) :
    ∃ lam : n.Partition,
      lam.totalContent = (a.choose 2 : ℤ) - (c : ℤ) ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  set b := (n - 3 * a + 2) / 2
  rcases le_or_gt c ((a + b - 2) / 2) with hrow1 | hrow2
  · set u := c - 3; set v := a + b - 2 * c - 1; set w := c - b - 2
    set p₁ := a + b - c + 1; set p₂ := c + 1
    have hp₁ : p₁ = u + v + 5 := by omega
    have hp₂ : p₂ = u + 4 := by omega
    have ha : a = u + v + w + 6 := by omega
    have hc : c = u + 3 := by omega
    refine exists_bounded_of_chain
        [⟨a, 1⟩, ⟨p₁, 1⟩, ⟨p₂, 1⟩, ⟨3, 1⟩, ⟨2, u⟩, ⟨1, v⟩] ?_ ?_ ?_ ?_
    · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
    · simp only [blocksSum_cons, blocksSum_nil]; omega
    · simp only [blocksLen_cons, blocksLen_nil]; omega
    · rw [hp₁, hp₂, ha, hc, mul_sub, two_mul_choose_two]
      simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]; push_cast; ring
  · by_cases hbdry : 3 * a = n - 2 ∧ c = a - 2
    · set u := a - 15; set p₀ := a + 1; set p₁ := a - 4; set m₅ := a - 9
      have hp₀ : p₀ = u + 16 := by omega
      have hp₁ : p₁ = u + 11 := by omega
      have hm₅ : m₅ = u + 6 := by omega
      have ha : a = u + 15 := by omega
      have hc : c = u + 13 := by omega
      refine exists_bounded_of_chain
          [⟨p₀, 1⟩, ⟨p₁, 1⟩, ⟨6, 1⟩, ⟨3, 2⟩, ⟨2, 1⟩, ⟨1, m₅⟩] ?_ ?_ ?_ ?_
      · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
      · simp only [blocksSum_cons, blocksSum_nil]; omega
      · simp only [blocksLen_cons, blocksLen_nil]; omega
      · rw [hp₀, hp₁, hm₅, ha, hc, mul_sub, two_mul_choose_two]
        simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]; push_cast; ring
    · set u := a + b - c - 5; set v := 2 * c + 1 - a - b; set w := a - 2 - c
      set p₁ := c + 1; set p₂ := a + b - c; set m₅ := 2 * c + 2 - a - b
      have hp₁ : p₁ = u + v + 5 := by omega
      have hp₂ : p₂ = u + 5 := by omega
      have hm₅ : m₅ = v + 1 := by omega
      have ha : a = u + v + w + 6 := by omega
      have hc : c = u + v + 4 := by omega
      refine exists_bounded_of_chain
          [⟨a, 1⟩, ⟨p₁, 1⟩, ⟨p₂, 1⟩, ⟨5, 1⟩, ⟨2, u⟩, ⟨1, m₅⟩] ?_ ?_ ?_ ?_
      · simp only [BlocksChain_cons, BlocksChain_nil, and_true]; omega
      · simp only [blocksSum_cons, blocksSum_nil]; omega
      · simp only [blocksLen_cons, blocksLen_nil]; omega
      · rw [hp₁, hp₂, hm₅, ha, hc, mul_sub, two_mul_choose_two]
        simp only [blockContentTwoSum_cons, blockContentTwoSum_nil]; push_cast; ring

/-- **Lemma 3.12** (`even6`): for $n \ge 45$,
$\lceil (n + 10) / 5 \rceil \le a \le \lfloor (n - 2) / 3 \rfloor$ with $n - a \equiv 0 \pmod 2$,
$b = (n - 3a + 2) / 2$, and $b + 2 \le c \le a - 2$, $\binom{a}{2} - c$ is an eigenvalue of
$\mathrm{Cay}(S_n, T_n)$. -/
theorem lemma_even6 {n a c : ℕ} (hn : 45 ≤ n) (ha1 : (n + 14) / 5 ≤ a)
    (ha2 : a ≤ (n - 2) / 3) (hpar : (n - a) % 2 = 0) (hc1 : (n - 3 * a + 2) / 2 + 2 ≤ c)
    (hc2 : c + 2 ≤ a) :
    isEigenvalue n ((a.choose 2 : ℤ) - (c : ℤ)) := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_even6 hn ha1 ha2 hpar hc1 hc2
  exact isEigenvalue_of_partition_eq lam hlam

/-! ### 5. Main Even-Case Segment Theorem (Theorem 3.2) -/

/-- Bounded partition for **Theorem 3.2** (`x2`): for $n \ge 27$,
$3 \le a \le \lfloor (n - 15) / 3 \rfloor$ with $n - a \equiv 0 \pmod 2$, and every integer
$k \in \bigl[\binom{a-1}{2} + 1, \binom{a}{2}\bigr]$, there exists $\lambda \vdash n$ with
$\rho_\lambda = k$ and first row and column height at most $\lfloor (n - 1) / 2 \rfloor$. -/
theorem exists_partition_x2 {n a : ℕ} (hn : 27 ≤ n) (ha1 : 3 ≤ a) (ha2 : a ≤ (n - 15) / 3)
    (hpar : (n - a) % 2 = 0) {k : ℤ} (hk1 : ((a - 1).choose 2 : ℤ) + 1 ≤ k)
    (hk2 : k ≤ (a.choose 2 : ℤ)) :
    ∃ lam : n.Partition,
      lam.totalContent = k ∧
        (YoungDiagram.ofPartition lam).rowLen 0 ≤ (n - 1) / 2 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ (n - 1) / 2 := by
  rcases le_or_gt a ((n + 4) / 5) with ha_small | ha_large
  · exact exists_partition_coreven hn ha1 ha_small hpar hk1 hk2
  · have hn45 : 45 ≤ n := by omega
    have ha8 : (n + 8) / 5 ≤ a := by omega
    have hlow := choose_two_pred_add_one (by omega : 2 ≤ a)
    obtain ⟨c, rfl, hc_le⟩ : ∃ c : ℕ, k = (a.choose 2 : ℤ) - (c : ℤ) ∧ c + 2 ≤ a :=
      ⟨((a.choose 2 : ℤ) - k).toNat, by omega, by omega⟩
    rcases Nat.eq_zero_or_pos c with rfl | hc_pos
    · simpa using exists_partition_even (by omega) ha1 (by omega) hpar
    · rcases eq_or_lt_of_le (by omega : 1 ≤ c) with hc1 | hc2
      · subst hc1
        simpa using exists_partition_even1 (by omega) (by omega) (by omega) hpar
      · rcases le_or_gt c ((n - 3 * a + 2) / 2 + 1) with hc_mid | hc_high
        · exact exists_partition_even5 hn45 ha8 ha2 hpar hc2 hc_mid
        · exact exists_partition_even6 hn45 (by omega) (by omega) hpar hc_high hc_le

/-- **Theorem 3.2** (`x2`, the even case): for $n \ge 27$ and
$3 \le a \le \lfloor (n - 15) / 3 \rfloor$ with $n - a \equiv 0 \pmod 2$, every integer in
$\bigl[\binom{a-1}{2} + 1, \binom{a}{2}\bigr]$ is an eigenvalue of $\mathrm{Cay}(S_n, T_n)$. -/
theorem theorem_x2 {n a : ℕ} (hn : 27 ≤ n) (ha1 : 3 ≤ a) (ha2 : a ≤ (n - 15) / 3)
    (hpar : (n - a) % 2 = 0) {k : ℤ} (hk1 : ((a - 1).choose 2 : ℤ) + 1 ≤ k)
    (hk2 : k ≤ (a.choose 2 : ℤ)) :
    isEigenvalue n k := by
  obtain ⟨lam, hlam, _, _⟩ := exists_partition_x2 hn ha1 ha2 hpar hk1 hk2
  exact isEigenvalue_of_partition_eq lam hlam

/-! ### 6. Proof-Level Partition Boundary Witnesses -/

/-- At $(n, a) = (28, 4)$ in the proof of Corollary 3.2 (`coreven`), the printed tuple
$(\frac{1}{2}(n-a-8), 6, 2 \times 3, 1 \times \frac{1}{2}(n-a-18)) = (8, 6, 2 \times 3, 1 \times 3)$
sums to $23 \ne 28$, whereas $(10, 6, 3, 2 \times 2, 1 \times 5) \vdash 28$ realizes $4$. -/
theorem coreven_a4_printed_sum_counterexample :
    blocksSum [⟨8, 1⟩, ⟨6, 1⟩, ⟨2, 3⟩, ⟨1, 3⟩] = 23 ∧
    ¬ ValidBlocks 28 [⟨8, 1⟩, ⟨6, 1⟩, ⟨2, 3⟩, ⟨1, 3⟩] ∧
    isEigenvalue 28 4 := by
  refine ⟨by simp, fun hv ↦ by have hs := hv.sum_eq; simp at hs, ?_⟩
  exact corollary_coreven (n := 28) (a := 4) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- At $(n, a, b, c) = (46, 10, 9, 8)$ in Table 3 Row 3 of Lemma 3.11 (`even5`), the printed
$1$-multiplicity expression $a - c - 3 = -1$ is negative in $\mathbb{Z}$, whereas
`lemma_even5` realizes $\binom{10}{2} - 8 = 37$ on $S_{46}$. -/
theorem even5_row3_boundary_counterexample :
    ((10 : ℤ) - 8 - 3 = -1) ∧ isEigenvalue 46 (((10 : ℕ).choose 2 : ℤ) - 8) :=
  ⟨by decide, lemma_even5 (n := 46) (a := 10) (c := 8) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)⟩

/-- At $(n, a, b, c) = (47, 15, 2, 13)$ in Table 4 Row 2 of Lemma 3.12 (`even6`), the printed
third part $a + b - c = 4$ is strictly smaller than the fourth part $5$ and $a + b - c - 5 = -1$,
whereas `lemma_even6` realizes $\binom{15}{2} - 13 = 92$ on $S_{47}$. -/
theorem even6_row2_boundary_counterexample :
    (15 + 2 - 13 < 5 ∧ ((15 : ℤ) + 2 - 13 - 5 = -1)) ∧
    isEigenvalue 47 (((15 : ℕ).choose 2 : ℤ) - 13) :=
  ⟨⟨by decide, by decide⟩, lemma_even6 (n := 47) (a := 15) (c := 13) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)⟩

end Papers.arxiv_2506_14419
