module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, "Block-Separated
   Overpartitions: Fibonacci Structure and Euler Factorization", arXiv:2511.16580 (v2),
   https://arxiv.org/abs/2511.16580v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import Papers.arxiv_2511_16580.Fibonacci
public import Papers.arxiv_2511_16580.TransferMatrix

/-!
# Examples, Initial Tables, and Non-Vacuity Witnesses

Formalizes the concrete examples and initial numerical tables of Sections 1–6 of
`main.tex` (`arXiv:2511.16580v2`):

- Introduction example (`main.tex:134-139`) of the `8` overpartitions of `3` vs `b(3) = 7`;
- Example 1 (`main.tex:213-226`) and non-vacuity/non-tautology witnesses at `n = 5`;
- Table 1 (`main.tex:257-273`) and the generating-series
  expansion to `q^{10}` (`main.tex:930-934`);
- Example `\label{ex:local-transitions}` (`main.tex:503-543`);
- Example `\label{ex:M123}` (`main.tex:832-928`).

## Main declarations

- `Papers.arxiv_2511_16580.partition21`,
  `Papers.arxiv_2511_16580.example_three_overpartitions`: Introduction example at `n = 3`.
- `Papers.arxiv_2511_16580.partition221`,
  `Papers.arxiv_2511_16580.exists_isBlockSeparatedOverpartition_and_not_five`,
  `Papers.arxiv_2511_16580.example_five_counts`,
  `Papers.arxiv_2511_16580.example_five_fibonacci_blocks`: Example 1 and non-vacuity witnesses at
  `n = 5`.
- `Papers.arxiv_2511_16580.card_partition_small_values`,
  `Papers.arxiv_2511_16580.overpartitionCount_small_values`,
  `Papers.arxiv_2511_16580.blockSeparatedCount_small_values`,
  `Papers.arxiv_2511_16580.table_comparison_le_ten`,
  `Papers.arxiv_2511_16580.coeff_blockSeparatedSeries_le_ten`: Table 1 (`0 ≤ n ≤ 10`) and
  initial expansion of `\mathcal{F}(q)`.
- `Papers.arxiv_2511_16580.example_local_transitions_blockGenSeries`,
  `Papers.arxiv_2511_16580.example_local_transitions_automaton`,
  `Papers.arxiv_2511_16580.example_local_transitions_j2_state0`: Example
  `ex:local-transitions`.
- `Papers.arxiv_2511_16580.example_M123_blockGenSeries`,
  `Papers.arxiv_2511_16580.example_M123_matrices`,
  `Papers.arxiv_2511_16580.example_M123_steps`: Example `ex:M123` (`j = 1, 2, 3`, modulo `q^4`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.16580v2`):

- Introduction (`main.tex:134-139`): `partition21`, `partition21_parts`,
  `example_three_overpartitions`.
- Example 1 (`main.tex:213-226`): `partition221`, `example_five_valid`,
  `example_five_forbidden`, `exists_isBlockSeparatedOverpartition_and_not_five`,
  `example_five_counts`, `example_five_fibonacci_blocks`.
- Table 1 (`main.tex:257-273`) and eq.
  (`main.tex:930-934`): `card_partition_small_values`, `overpartitionCount_small_values`,
  `blockSeparatedCount_small_values`, `table_comparison_le_ten`,
  `coeff_blockSeparatedSeries_le_ten`.
- Example `\label{ex:local-transitions}` (`main.tex:503-543`):
  `example_local_transitions_blockGenSeries`, `example_local_transitions_automaton`,
  `example_local_transitions_j2_state0`.
- Example `\label{ex:M123}` (`main.tex:832-928`): `example_M123_blockGenSeries`,
  `example_M123_matrices`, `example_M123_steps`.
-/

public section

namespace Papers.arxiv_2511_16580

open PowerSeries
open scoped Finset Matrix PowerSeries

/-! ### Pentagonal and Normalized-Recurrence Helpers for `0 ≤ n ≤ 10` -/

private theorem pentagonal_not_mem_of_bounds {n : ℕ}
    (h : ∀ k : ℤ, -2 ≤ k → k ≤ 2 → pentagonal k ≠ n) (hn : n ≤ 10) :
    n ∉ Set.range pentagonal := by
  rintro ⟨k, hk⟩
  have hk_ge : -2 ≤ k := by
    by_contra hlt
    have hk3 : k ≤ -3 := by omega
    have hmul : 22 ≤ k * (3 * k - 1) := by nlinarith
    have hpt : (11 : ℤ) ≤ k * (3 * k - 1) / 2 := by omega
    rw [pentagonal_def] at hk
    omega
  have hk_le : k ≤ 2 := by
    by_contra hlt
    have hk3 : 3 ≤ k := by omega
    have hmul : 22 ≤ k * (3 * k - 1) := by nlinarith
    have hpt : (11 : ℤ) ≤ k * (3 * k - 1) / 2 := by omega
    rw [pentagonal_def] at hk
    omega
  exact h k hk_ge hk_le hk

private def pentCoeffSmall : ℕ → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 5 => 1
  | 7 => 1
  | _ => 0

private def pentSqCoeffSmall (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1), pentCoeffSmall i * pentCoeffSmall (k - i)

private theorem coeff_pentagonalSeries_le_ten {k : ℕ} (hk : k ≤ 10) :
    (PowerSeries.pentagonalSeries ℤ).coeff k = pentCoeffSmall k := by
  have h0 : pentagonal (0 : ℤ) = 0 := by simp [pentagonal_def]
  have h1 : pentagonal (1 : ℤ) = 1 := by simp [pentagonal_def]
  have hn1 : pentagonal (-1 : ℤ) = 2 := by simp [pentagonal_def]
  have h2 : pentagonal (2 : ℤ) = 5 := by simp [pentagonal_def]
  have hn2 : pentagonal (-2 : ℤ) = 7 := by simp [pentagonal_def]
  have hrange : ∀ {m : ℕ}, m ≤ 10 → m ≠ 0 → m ≠ 1 → m ≠ 2 → m ≠ 5 → m ≠ 7 →
      m ∉ Set.range pentagonal := by
    intro m hm h0' h1' h2' h5' h7'
    refine pentagonal_not_mem_of_bounds (fun t ht1 ht2 ↦ ?_) hm
    have hcases : t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp [pentagonal_def] <;> omega
  rcases eq_or_ne k 0 with rfl | hne0
  · rw [← h0, PowerSeries.coeff_pentagonalSeries_pentagonal, h0]; simp [pentCoeffSmall]
  rcases eq_or_ne k 1 with rfl | hne1
  · rw [← h1, PowerSeries.coeff_pentagonalSeries_pentagonal, h1]; simp [pentCoeffSmall]
  rcases eq_or_ne k 2 with rfl | hne2
  · rw [← hn1, PowerSeries.coeff_pentagonalSeries_pentagonal, hn1]; simp [pentCoeffSmall]
  rcases eq_or_ne k 5 with rfl | hne5
  · rw [← h2, PowerSeries.coeff_pentagonalSeries_pentagonal, h2]; simp [pentCoeffSmall]
  rcases eq_or_ne k 7 with rfl | hne7
  · rw [← hn2, PowerSeries.coeff_pentagonalSeries_pentagonal, hn2]; simp [pentCoeffSmall]
  rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ (hrange hk hne0 hne1 hne2 hne5 hne7)]
  rcases (by omega : k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 9 ∨ k = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem coeff_pentagonalSeries_sq_le_ten {k : ℕ} (hk : k ≤ 10) :
    ((PowerSeries.pentagonalSeries ℤ ^ 2).coeff k) = pentSqCoeffSmall k := by
  rw [sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ (PowerSeries.pentagonalSeries ℤ).coeff x *
        (PowerSeries.pentagonalSeries ℤ).coeff y),
    pentSqCoeffSmall]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_pentagonalSeries_le_ten (hi_le.trans hk),
    coeff_pentagonalSeries_le_ten ((Nat.sub_le k i).trans hk)]

private def normSeqCoeff : ℕ → ℕ → ℤ × ℤ
  | 0, d => (if d = 0 then 1 else 0, 0)
  | k + 1, d =>
    let prev := normSeqCoeff k d
    let sh := if k + 1 ≤ d then normSeqCoeff k (d - (k + 1)) else (0, 0)
    (prev.1 + sh.2, sh.1 + prev.2 - sh.2)

private theorem coeff_normalizedSeq_eq_normSeqCoeff (k d : ℕ) :
    (((normalizedSeq ℤ k).1).coeff d, ((normalizedSeq ℤ k).2).coeff d) =
      normSeqCoeff k d := by
  induction k generalizing d with
  | zero =>
    rw [normalizedSeq_zero, PowerSeries.coeff_one, map_zero]
    rfl
  | succ k ih =>
    have ih_d := congrArg Prod.fst (ih d)
    have ih_d1 := congrArg Prod.snd (ih d)
    have ih_sub0 := congrArg Prod.fst (ih (d - (k + 1)))
    have ih_sub1 := congrArg Prod.snd (ih (d - (k + 1)))
    dsimp only at ih_d ih_d1 ih_sub0 ih_sub1
    have hfst : ((normalizedSeq ℤ (k + 1)).1).coeff d = (normSeqCoeff (k + 1) d).1 := by
      rw [normalizedSeq_succ, map_add, PowerSeries.coeff_X_pow_mul']
      by_cases hkd : k + 1 ≤ d
      · simp [normSeqCoeff, hkd, ih_d, ih_sub1]
      · simp [normSeqCoeff, hkd, ih_d]
    have hsnd : ((normalizedSeq ℤ (k + 1)).2).coeff d = (normSeqCoeff (k + 1) d).2 := by
      have hmul : (1 - X ^ (k + 1)) * (normalizedSeq ℤ k).2 =
          (normalizedSeq ℤ k).2 - X ^ (k + 1) * (normalizedSeq ℤ k).2 := by ring
      rw [normalizedSeq_succ]
      dsimp only
      rw [map_add, hmul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      by_cases hkd : k + 1 ≤ d
      · simp only [hkd, ↓reduceIte, normSeqCoeff]
        rw [← ih_d1, ← ih_sub0, ← ih_sub1]
        ring
      · simp only [hkd, ↓reduceIte, normSeqCoeff, zero_add, sub_zero]
        rw [← ih_d1]
    exact Prod.ext hfst hsnd

private theorem coeff_pentagonal_mul_partition_eq (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        (PowerSeries.pentagonalSeries ℤ).coeff i * (Fintype.card (Nat.Partition (n - i)) : ℤ) =
      if n = 0 then 1 else 0 := by
  have hmul := congrArg (PowerSeries.coeff n) (Nat.Partition.pentagonalSeries_mul_partitionSeries ℤ)
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ (PowerSeries.pentagonalSeries ℤ).coeff x *
        (Nat.Partition.partitionSeries ℤ).coeff y),
    PowerSeries.coeff_one] at hmul
  simpa only [Nat.Partition.coeff_partitionSeries] using hmul

private theorem coeff_pentagonal_sq_mul_overpartition_eq (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        (PowerSeries.pentagonalSeries ℤ ^ 2).coeff i *
          (Nat.Partition.overpartitionCount (n - i) : ℤ) =
      if 2 ∣ n then (PowerSeries.pentagonalSeries ℤ).coeff (n / 2) else 0 := by
  have hmul := congrArg (PowerSeries.coeff n)
    (Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq ℤ)
  rw [mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ (PowerSeries.pentagonalSeries ℤ ^ 2).coeff x *
        (Nat.Partition.overpartitionSeries ℤ).coeff y),
    PowerSeries.coeff_expand] at hmul
  simpa only [Nat.Partition.coeff_overpartitionSeries] using hmul

private theorem coeff_pentagonal_mul_blockSeparated_eq (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        (PowerSeries.pentagonalSeries ℤ).coeff i * (blockSeparatedCount (n - i) : ℤ) =
      (normSeqCoeff n n).1 + (normSeqCoeff n n).2 := by
  have hmul := congrArg (PowerSeries.coeff n) (pentagonalSeries_mul_blockSeparatedSeries ℤ)
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ (PowerSeries.pentagonalSeries ℤ).coeff x * (blockSeparatedSeries ℤ).coeff y),
    map_add, coeff_normalizedLimit₀, coeff_normalizedLimit₁] at hmul
  have h0 := congrArg Prod.fst (coeff_normalizedSeq_eq_normSeqCoeff n n)
  have h1 := congrArg Prod.snd (coeff_normalizedSeq_eq_normSeqCoeff n n)
  dsimp only at h0 h1
  simpa only [coeff_blockSeparatedSeries, h0, h1] using hmul

/-! ### Example 1 (`main.tex:213-226`) and Non-Vacuity Witnesses -/

/-- The explicit integer partition `2 + 2 + 1` of `5` from Example 1 (`main.tex:215`). -/
def partition221 : Nat.Partition 5 where
  parts := {2, 2, 1}
  parts_pos := by decide
  parts_sum := by decide

theorem partition221_parts : partition221.parts = ({2, 2, 1} : Multiset ℕ) := by
  unfold partition221; rfl

private theorem distinctPartsList_partition221 : distinctPartsList partition221 = [2, 1] := by
  have hto : partition221.parts.toFinset = insert (2 : ℕ) ({1} : Finset ℕ) := by
    rw [partition221_parts]; decide
  rw [distinctPartsList_def, hto, Finset.sort_insert]
  · rw [Finset.sort_singleton]
  · intro b hb; simp_all
  · simp

/-- In Example 1 (`main.tex:215`), `2 + 2 + \overline{1}` is a valid block-separated overpartition
of `5`. -/
theorem example_five_valid : IsBlockSeparatedOverpartition partition221 {1} := by
  rw [isBlockSeparatedOverpartition_iff, Nat.Partition.isOverpartition_iff,
    distinctPartsList_partition221]
  refine ⟨?_, by decide⟩
  rw [partition221_parts]; decide

/-- In Example 1 (`main.tex:215`), `\overline{2} + 2 + \overline{1}` is a classical overpartition
of `5` that fails to be block-separated because both `2` and `1` are overlined. -/
theorem example_five_forbidden :
    partition221.IsOverpartition {2, 1} ∧ ¬ IsBlockSeparatedOverpartition partition221 {2, 1} := by
  refine ⟨?_, ?_⟩
  · rw [Nat.Partition.isOverpartition_iff, partition221_parts]; decide
  · rw [isBlockSeparatedOverpartition_iff, distinctPartsList_partition221]
    intro ⟨_, hchain⟩
    exact absurd hchain (by decide)

/-- Non-vacuity and non-tautology witness for `IsBlockSeparatedOverpartition` on `Nat.Partition 5`.
-/
theorem exists_isBlockSeparatedOverpartition_and_not_five :
    (∃ (p : Nat.Partition 5) (S : Finset ℕ), IsBlockSeparatedOverpartition p S) ∧
      (∃ (p : Nat.Partition 5) (S : Finset ℕ),
        p.IsOverpartition S ∧ ¬ IsBlockSeparatedOverpartition p S) :=
  ⟨⟨partition221, {1}, example_five_valid⟩, ⟨partition221, {2, 1}, example_five_forbidden⟩⟩

/-- Fibonacci count witness on `partition221` (`2 + 2 + 1`): the `2` distinct parts `{2, 1}` admit
`Nat.fib (2 + 2) = 3` block-separated overlining patterns (`∅`, `{1}`, `{2}`), matching
`\mathcal{B}`-overlining words `[0, 0]`, `[0, 1]`, `[1, 0]` avoiding `11`. -/
theorem example_five_fibonacci_blocks :
    partition221.parts.toFinset.card = 2 ∧
      Fintype.card {S : Finset ℕ // IsBlockSeparatedOverpartition partition221 S} = 3 := by
  have hcard : partition221.parts.toFinset.card = 2 := by
    have hto : partition221.parts.toFinset = ({1, 2} : Finset ℕ) := by
      rw [partition221_parts]; decide
    rw [hto]; decide
  refine ⟨hcard, ?_⟩
  rw [card_blockSeparated_for_partition, hcard]
  decide

/-! ### Table 1 (`main.tex:257-274`) and Initial Series Expansion (`main.tex:930-934`) -/

/-- Exact values of `p(n) = Fintype.card (Nat.Partition n)` for `0 ≤ n ≤ 10` (Table 1). -/
theorem card_partition_small_values :
    Fintype.card (Nat.Partition 0) = 1 ∧
      Fintype.card (Nat.Partition 1) = 1 ∧
      Fintype.card (Nat.Partition 2) = 2 ∧
      Fintype.card (Nat.Partition 3) = 3 ∧
      Fintype.card (Nat.Partition 4) = 5 ∧
      Fintype.card (Nat.Partition 5) = 7 ∧
      Fintype.card (Nat.Partition 6) = 11 ∧
      Fintype.card (Nat.Partition 7) = 15 ∧
      Fintype.card (Nat.Partition 8) = 22 ∧
      Fintype.card (Nat.Partition 9) = 30 ∧
      Fintype.card (Nat.Partition 10) = 42 := by
  have hp : ∀ n ≤ 10,
      ∑ i ∈ Finset.range (n + 1),
          pentCoeffSmall i * (Fintype.card (Nat.Partition (n - i)) : ℤ) =
        if n = 0 then 1 else 0 := fun n hn ↦ by
    have heq := coeff_pentagonal_mul_partition_eq n
    rw [← heq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_pentagonalSeries_le_ten (hi_le.trans hn)]
  have e0 := hp 0 (by decide)
  have e1 := hp 1 (by decide)
  have e2 := hp 2 (by decide)
  have e3 := hp 3 (by decide)
  have e4 := hp 4 (by decide)
  have e5 := hp 5 (by decide)
  have e6 := hp 6 (by decide)
  have e7 := hp 7 (by decide)
  have e8 := hp 8 (by decide)
  have e9 := hp 9 (by decide)
  have e10 := hp 10 (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.reduceSub, pentCoeffSmall, one_mul, zero_mul, add_zero, neg_mul, ↓reduceIte,
    OfNat.ofNat_ne_zero] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  omega

private theorem pentSqCoeffSmall_vals :
    pentSqCoeffSmall 0 = 1 ∧ pentSqCoeffSmall 1 = -2 ∧ pentSqCoeffSmall 2 = -1 ∧
      pentSqCoeffSmall 3 = 2 ∧ pentSqCoeffSmall 4 = 1 ∧ pentSqCoeffSmall 5 = 2 ∧
      pentSqCoeffSmall 6 = -2 ∧ pentSqCoeffSmall 7 = 0 ∧ pentSqCoeffSmall 8 = -2 ∧
      pentSqCoeffSmall 9 = -2 ∧ pentSqCoeffSmall 10 = 1 := by
  decide

/-- Exact values of `\overline{p}(n) = Nat.Partition.overpartitionCount n` for `0 ≤ n ≤ 10`
(Table 1). -/
theorem overpartitionCount_small_values :
    Nat.Partition.overpartitionCount 0 = 1 ∧
      Nat.Partition.overpartitionCount 1 = 2 ∧
      Nat.Partition.overpartitionCount 2 = 4 ∧
      Nat.Partition.overpartitionCount 3 = 8 ∧
      Nat.Partition.overpartitionCount 4 = 14 ∧
      Nat.Partition.overpartitionCount 5 = 24 ∧
      Nat.Partition.overpartitionCount 6 = 40 ∧
      Nat.Partition.overpartitionCount 7 = 64 ∧
      Nat.Partition.overpartitionCount 8 = 100 ∧
      Nat.Partition.overpartitionCount 9 = 154 ∧
      Nat.Partition.overpartitionCount 10 = 232 := by
  have hp : ∀ n ≤ 10,
      ∑ i ∈ Finset.range (n + 1),
          pentSqCoeffSmall i * (Nat.Partition.overpartitionCount (n - i) : ℤ) =
        if 2 ∣ n then pentCoeffSmall (n / 2) else 0 := fun n hn ↦ by
    have hsum :
        ∑ i ∈ Finset.range (n + 1),
            pentSqCoeffSmall i * (Nat.Partition.overpartitionCount (n - i) : ℤ) =
          ∑ i ∈ Finset.range (n + 1),
            (PowerSeries.pentagonalSeries ℤ ^ 2).coeff i *
              (Nat.Partition.overpartitionCount (n - i) : ℤ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_pentagonalSeries_sq_le_ten (hi_le.trans hn)]
    rw [hsum, coeff_pentagonal_sq_mul_overpartition_eq n]
    split_ifs with h2
    · rw [coeff_pentagonalSeries_le_ten (by omega)]
    · rfl
  rcases pentSqCoeffSmall_vals with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩
  have e0 := hp 0 (by decide)
  have e1 := hp 1 (by decide)
  have e2 := hp 2 (by decide)
  have e3 := hp 3 (by decide)
  have e4 := hp 4 (by decide)
  have e5 := hp 5 (by decide)
  have e6 := hp 6 (by decide)
  have e7 := hp 7 (by decide)
  have e8 := hp 8 (by decide)
  have e9 := hp 9 (by decide)
  have e10 := hp 10 (by decide)
  have r0 : (if 2 ∣ 0 then pentCoeffSmall (0 / 2) else 0) = 1 := by decide
  have r1 : (if 2 ∣ 1 then pentCoeffSmall (1 / 2) else 0) = 0 := by decide
  have r2 : (if 2 ∣ 2 then pentCoeffSmall (2 / 2) else 0) = -1 := by decide
  have r3 : (if 2 ∣ 3 then pentCoeffSmall (3 / 2) else 0) = 0 := by decide
  have r4 : (if 2 ∣ 4 then pentCoeffSmall (4 / 2) else 0) = -1 := by decide
  have r5 : (if 2 ∣ 5 then pentCoeffSmall (5 / 2) else 0) = 0 := by decide
  have r6 : (if 2 ∣ 6 then pentCoeffSmall (6 / 2) else 0) = 0 := by decide
  have r7 : (if 2 ∣ 7 then pentCoeffSmall (7 / 2) else 0) = 0 := by decide
  have r8 : (if 2 ∣ 8 then pentCoeffSmall (8 / 2) else 0) = 0 := by decide
  have r9 : (if 2 ∣ 9 then pentCoeffSmall (9 / 2) else 0) = 0 := by decide
  have r10 : (if 2 ∣ 10 then pentCoeffSmall (10 / 2) else 0) = 1 := by decide
  rw [r0] at e0; rw [r1] at e1; rw [r2] at e2; rw [r3] at e3; rw [r4] at e4
  rw [r5] at e5; rw [r6] at e6; rw [r7] at e7; rw [r8] at e8; rw [r9] at e9
  rw [r10] at e10
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.reduceSub, s0, s1, s2, s3, s4, s5] at e0 e1 e2 e3 e4 e5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.reduceSub, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10] at e6 e7 e8 e9 e10
  omega

/-- Exact values of `b(n) = blockSeparatedCount n` for `0 ≤ n ≤ 10` (Table 1 and
`main.tex:930-934`). -/
theorem blockSeparatedCount_small_values :
    blockSeparatedCount 0 = 1 ∧
      blockSeparatedCount 1 = 2 ∧
      blockSeparatedCount 2 = 4 ∧
      blockSeparatedCount 3 = 7 ∧
      blockSeparatedCount 4 = 12 ∧
      blockSeparatedCount 5 = 19 ∧
      blockSeparatedCount 6 = 31 ∧
      blockSeparatedCount 7 = 47 ∧
      blockSeparatedCount 8 = 72 ∧
      blockSeparatedCount 9 = 107 ∧
      blockSeparatedCount 10 = 157 := by
  have hb : ∀ n ≤ 10,
      ∑ i ∈ Finset.range (n + 1), pentCoeffSmall i * (blockSeparatedCount (n - i) : ℤ) =
        (normSeqCoeff n n).1 + (normSeqCoeff n n).2 := fun n hn ↦ by
    have heq := coeff_pentagonal_mul_blockSeparated_eq n
    rw [← heq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_pentagonalSeries_le_ten (hi_le.trans hn)]
  have e0 := hb 0 (by decide)
  have e1 := hb 1 (by decide)
  have e2 := hb 2 (by decide)
  have e3 := hb 3 (by decide)
  have e4 := hb 4 (by decide)
  have e5 := hb 5 (by decide)
  have e6 := hb 6 (by decide)
  have e7 := hb 7 (by decide)
  have e8 := hb 8 (by decide)
  have e9 := hb 9 (by decide)
  have e10 := hb 10 (by decide)
  have hnc0 : (normSeqCoeff 0 0).1 + (normSeqCoeff 0 0).2 = 1 := by decide
  have hnc1 : (normSeqCoeff 1 1).1 + (normSeqCoeff 1 1).2 = 1 := by decide
  have hnc2 : (normSeqCoeff 2 2).1 + (normSeqCoeff 2 2).2 = 1 := by decide
  have hnc3 : (normSeqCoeff 3 3).1 + (normSeqCoeff 3 3).2 = 1 := by decide
  have hnc4 : (normSeqCoeff 4 4).1 + (normSeqCoeff 4 4).2 = 1 := by decide
  have hnc5 : (normSeqCoeff 5 5).1 + (normSeqCoeff 5 5).2 = 1 := by decide
  have hnc6 : (normSeqCoeff 6 6).1 + (normSeqCoeff 6 6).2 = 2 := by decide
  have hnc7 : (normSeqCoeff 7 7).1 + (normSeqCoeff 7 7).2 = 2 := by decide
  have hnc8 : (normSeqCoeff 8 8).1 + (normSeqCoeff 8 8).2 = 3 := by decide
  have hnc9 : (normSeqCoeff 9 9).1 + (normSeqCoeff 9 9).2 = 4 := by decide
  have hnc10 : (normSeqCoeff 10 10).1 + (normSeqCoeff 10 10).2 = 4 := by decide
  rw [hnc0] at e0; rw [hnc1] at e1; rw [hnc2] at e2; rw [hnc3] at e3; rw [hnc4] at e4
  rw [hnc5] at e5; rw [hnc6] at e6; rw [hnc7] at e7; rw [hnc8] at e8; rw [hnc9] at e9
  rw [hnc10] at e10
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.reduceSub, pentCoeffSmall, one_mul, zero_mul, add_zero, neg_mul] at e0 e1 e2 e3 e4 e5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.reduceSub, pentCoeffSmall, one_mul, zero_mul, add_zero, neg_mul] at e6 e7 e8 e9 e10
  omega

/-- Example 1 (`main.tex:213-226`): `p(5) = 7`, `b(5) = 19`, `\overline{p}(5) = 24`. -/
theorem example_five_counts :
    Fintype.card (Nat.Partition 5) = 7 ∧
      Nat.Partition.overpartitionCount 5 = 24 ∧
      blockSeparatedCount 5 = 19 :=
  ⟨card_partition_small_values.2.2.2.2.2.1,
    overpartitionCount_small_values.2.2.2.2.2.1,
    blockSeparatedCount_small_values.2.2.2.2.2.1⟩

/-! ### Introduction Example (`main.tex:134-139`) -/

/-- The explicit integer partition `2 + 1` of `3` from the Introduction (`main.tex:134-139`). -/
def partition21 : Nat.Partition 3 where
  parts := {2, 1}
  parts_pos := by decide
  parts_sum := by decide

theorem partition21_parts : partition21.parts = ({2, 1} : Multiset ℕ) := by
  unfold partition21; rfl

private theorem distinctPartsList_partition21 : distinctPartsList partition21 = [2, 1] := by
  have hto : partition21.parts.toFinset = insert (2 : ℕ) ({1} : Finset ℕ) := by
    rw [partition21_parts]; decide
  rw [distinctPartsList_def, hto, Finset.sort_insert]
  · rw [Finset.sort_singleton]
  · intro b hb; simp_all
  · simp

/-- In the Introduction example (`main.tex:134-139`), `\overline{p}(3) = 8` and `\overline{2} +
\overline{1}` is the unique classical overpartition of `3` that fails to be block-separated,
leaving `b(3) = 7`. -/
theorem example_three_overpartitions :
    partition21.IsOverpartition {2, 1} ∧
      ¬ IsBlockSeparatedOverpartition partition21 {2, 1} ∧
      Nat.Partition.overpartitionCount 3 = 8 ∧
      blockSeparatedCount 3 = 7 := by
  refine ⟨?_, ?_, overpartitionCount_small_values.2.2.2.1,
    blockSeparatedCount_small_values.2.2.2.1⟩
  · rw [Nat.Partition.isOverpartition_iff, partition21_parts]; decide
  · rw [isBlockSeparatedOverpartition_iff, distinctPartsList_partition21]
    intro ⟨_, hchain⟩
    exact absurd hchain (by decide)

/-- Table 1 (`main.tex:257-274`): exact comparison of
`p(n)`, `\overline{p}(n)`, and `b(n)` together with `p(n) ≤ b(n) ≤ \overline{p}(n)` for all
`0 ≤ n ≤ 10`. -/
theorem table_comparison_le_ten :
    (Fintype.card (Nat.Partition 0) = 1 ∧ Nat.Partition.overpartitionCount 0 = 1 ∧
        blockSeparatedCount 0 = 1) ∧
      (Fintype.card (Nat.Partition 1) = 1 ∧ Nat.Partition.overpartitionCount 1 = 2 ∧
        blockSeparatedCount 1 = 2) ∧
      (Fintype.card (Nat.Partition 2) = 2 ∧ Nat.Partition.overpartitionCount 2 = 4 ∧
        blockSeparatedCount 2 = 4) ∧
      (Fintype.card (Nat.Partition 3) = 3 ∧ Nat.Partition.overpartitionCount 3 = 8 ∧
        blockSeparatedCount 3 = 7) ∧
      (Fintype.card (Nat.Partition 4) = 5 ∧ Nat.Partition.overpartitionCount 4 = 14 ∧
        blockSeparatedCount 4 = 12) ∧
      (Fintype.card (Nat.Partition 5) = 7 ∧ Nat.Partition.overpartitionCount 5 = 24 ∧
        blockSeparatedCount 5 = 19) ∧
      (Fintype.card (Nat.Partition 6) = 11 ∧ Nat.Partition.overpartitionCount 6 = 40 ∧
        blockSeparatedCount 6 = 31) ∧
      (Fintype.card (Nat.Partition 7) = 15 ∧ Nat.Partition.overpartitionCount 7 = 64 ∧
        blockSeparatedCount 7 = 47) ∧
      (Fintype.card (Nat.Partition 8) = 22 ∧ Nat.Partition.overpartitionCount 8 = 100 ∧
        blockSeparatedCount 8 = 72) ∧
      (Fintype.card (Nat.Partition 9) = 30 ∧ Nat.Partition.overpartitionCount 9 = 154 ∧
        blockSeparatedCount 9 = 107) ∧
      (Fintype.card (Nat.Partition 10) = 42 ∧ Nat.Partition.overpartitionCount 10 = 232 ∧
        blockSeparatedCount 10 = 157) ∧
      ∀ n ≤ 10,
        Fintype.card (Nat.Partition n) ≤ blockSeparatedCount n ∧
          blockSeparatedCount n ≤ Nat.Partition.overpartitionCount n := by
  rcases card_partition_small_values with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
  rcases overpartitionCount_small_values with ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩
  rcases blockSeparatedCount_small_values with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩
  refine ⟨⟨p0, o0, b0⟩, ⟨p1, o1, b1⟩, ⟨p2, o2, b2⟩, ⟨p3, o3, b3⟩, ⟨p4, o4, b4⟩, ⟨p5, o5, b5⟩,
    ⟨p6, o6, b6⟩, ⟨p7, o7, b7⟩, ⟨p8, o8, b8⟩, ⟨p9, o9, b9⟩, ⟨p10, o10, b10⟩, fun n _ ↦ ?_⟩
  exact ⟨card_partition_le_blockSeparatedCount n, blockSeparatedCount_le_overpartitionCount n⟩

/-- Initial expansion of `\mathcal{F}(q)` through degree `10` (`main.tex:930-934`):
`1 + 2q + 4q^2 + 7q^3 + 12q^4 + 19q^5 + 31q^6 + 47q^7 + 72q^8 + 107q^9 + 157q^{10} + ⋯`. -/
theorem coeff_blockSeparatedSeries_le_ten (R : Type*) [Semiring R] :
    (blockSeparatedSeries R).coeff 0 = 1 ∧
      (blockSeparatedSeries R).coeff 1 = 2 ∧
      (blockSeparatedSeries R).coeff 2 = 4 ∧
      (blockSeparatedSeries R).coeff 3 = 7 ∧
      (blockSeparatedSeries R).coeff 4 = 12 ∧
      (blockSeparatedSeries R).coeff 5 = 19 ∧
      (blockSeparatedSeries R).coeff 6 = 31 ∧
      (blockSeparatedSeries R).coeff 7 = 47 ∧
      (blockSeparatedSeries R).coeff 8 = 72 ∧
      (blockSeparatedSeries R).coeff 9 = 107 ∧
      (blockSeparatedSeries R).coeff 10 = 157 := by
  rcases blockSeparatedCount_small_values with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩
  simp [coeff_blockSeparatedSeries, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]

/-! ### Example `ex:local-transitions` (`main.tex:503-543`) -/

/-- Truncated coefficients of `S_1(q) = q + q^2 + q^3 + ⋯` and `S_2(q) = q^2 + q^4 + q^6 + ⋯`
from Example `ex:local-transitions` (`main.tex:508, 526`). -/
theorem example_local_transitions_blockGenSeries (R : Type*) [Semiring R] :
    ((blockGenSeries R 1).coeff 0 = 0 ∧ (blockGenSeries R 1).coeff 1 = 1 ∧
        (blockGenSeries R 1).coeff 2 = 1 ∧ (blockGenSeries R 1).coeff 3 = 1) ∧
      ((blockGenSeries R 2).coeff 0 = 0 ∧ (blockGenSeries R 2).coeff 1 = 0 ∧
        (blockGenSeries R 2).coeff 2 = 1 ∧ (blockGenSeries R 2).coeff 3 = 0 ∧
        (blockGenSeries R 2).coeff 4 = 1 ∧ (blockGenSeries R 2).coeff 5 = 0 ∧
        (blockGenSeries R 2).coeff 6 = 1) := by
  simp [coeff_blockGenSeries]

/-- Local automaton transitions and weights at `j = 1, 2` from Example `ex:local-transitions`
(`main.tex:510-536`): transitions from state `0` (absent/plain/overlined) and state `1`
(absent/plain allowed, overlined forbidden). -/
theorem example_local_transitions_automaton (R : Type*) [Semiring R] :
    (transitionState 0 .absent = some 0 ∧ choiceWeight R 1 .absent = 1 ∧
        transitionState 0 .plain = some 0 ∧ choiceWeight R 1 .plain = blockGenSeries R 1 ∧
        transitionState 0 .overlined = some 1 ∧
          choiceWeight R 1 .overlined = blockGenSeries R 1) ∧
      (transitionState 1 .absent = some 1 ∧ choiceWeight R 1 .absent = 1 ∧
        transitionState 1 .plain = some 0 ∧ choiceWeight R 1 .plain = blockGenSeries R 1 ∧
        transitionState 1 .overlined = none) ∧
      (transitionState 1 .absent = some 1 ∧ choiceWeight R 2 .absent = 1 ∧
        transitionState 1 .plain = some 0 ∧ choiceWeight R 2 .plain = blockGenSeries R 2 ∧
        transitionState 1 .overlined = none) := by
  simp

/-- Local automaton transitions and weights at `j = 2` from state `0` in Example
`ex:local-transitions` (`main.tex:528-529`). -/
theorem example_local_transitions_j2_state0 (R : Type*) [Semiring R] :
    transitionState 0 .absent = some 0 ∧ choiceWeight R 2 .absent = 1 ∧
      transitionState 0 .plain = some 0 ∧ choiceWeight R 2 .plain = blockGenSeries R 2 ∧
      transitionState 0 .overlined = some 1 ∧
        choiceWeight R 2 .overlined = blockGenSeries R 2 := by
  simp

/-! ### Example `ex:M123` (`main.tex:832-928`) -/

private theorem transferProd_one_eq (R : Type*) [Semiring R] :
    transferProd R 1 = transferMatrix R 1 := by
  rw [transferProd_succ, transferProd_zero, Matrix.one_mul]

private theorem coeff_one_le3 (R : Type*) [Semiring R] :
    (1 : R⟦X⟧).coeff 0 = 1 ∧ (1 : R⟦X⟧).coeff 1 = 0 ∧
      (1 : R⟦X⟧).coeff 2 = 0 ∧ (1 : R⟦X⟧).coeff 3 = 0 := by
  simp [PowerSeries.coeff_one]

private theorem coeff_S1_le3 (R : Type*) [Semiring R] :
    (blockGenSeries R 1).coeff 0 = 0 ∧ (blockGenSeries R 1).coeff 1 = 1 ∧
      (blockGenSeries R 1).coeff 2 = 1 ∧ (blockGenSeries R 1).coeff 3 = 1 := by
  simp [coeff_blockGenSeries]

private theorem coeff_S2_le3 (R : Type*) [Semiring R] :
    (blockGenSeries R 2).coeff 0 = 0 ∧ (blockGenSeries R 2).coeff 1 = 0 ∧
      (blockGenSeries R 2).coeff 2 = 1 ∧ (blockGenSeries R 2).coeff 3 = 0 := by
  simp [coeff_blockGenSeries]

private theorem coeff_S3_le3 (R : Type*) [Semiring R] :
    (blockGenSeries R 3).coeff 0 = 0 ∧ (blockGenSeries R 3).coeff 1 = 0 ∧
      (blockGenSeries R 3).coeff 2 = 0 ∧ (blockGenSeries R 3).coeff 3 = 1 := by
  simp [coeff_blockGenSeries]

private theorem coeff_mul_le3 {R : Type*} [Semiring R] (f g : R⟦X⟧) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 ∧
      (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 ∧
      (f * g).coeff 2 =
        f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 ∧
      (f * g).coeff 3 =
        f.coeff 0 * g.coeff 3 + f.coeff 1 * g.coeff 2 + f.coeff 2 * g.coeff 1 +
          f.coeff 3 * g.coeff 0 := by
  have ha0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have ha2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have ha3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_mul, ha0, Finset.sum_singleton]
  · rw [PowerSeries.coeff_mul, ha1, Finset.sum_insert (by decide), Finset.sum_singleton]
  · rw [PowerSeries.coeff_mul, ha2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, add_assoc]
  · rw [PowerSeries.coeff_mul, ha3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc, add_assoc]

/-- Truncated series `S_1, S_2, S_3` through degree `3` from Example `ex:M123`
(`main.tex:839-841`). -/
theorem example_M123_blockGenSeries (R : Type*) [Semiring R] :
    (∀ d ≤ 3, (blockGenSeries R 1).coeff d = if d = 0 then 0 else 1) ∧
      (∀ d ≤ 3, (blockGenSeries R 2).coeff d = if d = 2 then 1 else 0) ∧
      (∀ d ≤ 3, (blockGenSeries R 3).coeff d = if d = 3 then 1 else 0) := by
  refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_, fun d hd ↦ ?_⟩ <;>
    · rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
        simp [coeff_blockGenSeries]

/-- Truncated matrices `M_1(q), M_2(q), M_3(q)` through degree `3` from Example `ex:M123`
(`main.tex:845-875`). -/
theorem example_M123_matrices (R : Type*) [Semiring R] :
    (∀ d ≤ 3,
        (transferMatrix R 1 0 0).coeff d = 1 ∧
          (transferMatrix R 1 0 1).coeff d = (if d = 0 then 0 else 1) ∧
          (transferMatrix R 1 1 0).coeff d = (if d = 0 then 0 else 1) ∧
          (transferMatrix R 1 1 1).coeff d = (if d = 0 then 1 else 0)) ∧
      (∀ d ≤ 3,
        (transferMatrix R 2 0 0).coeff d = (if d = 0 ∨ d = 2 then 1 else 0) ∧
          (transferMatrix R 2 0 1).coeff d = (if d = 2 then 1 else 0) ∧
          (transferMatrix R 2 1 0).coeff d = (if d = 2 then 1 else 0) ∧
          (transferMatrix R 2 1 1).coeff d = (if d = 0 then 1 else 0)) ∧
      (∀ d ≤ 3,
        (transferMatrix R 3 0 0).coeff d = (if d = 0 ∨ d = 3 then 1 else 0) ∧
          (transferMatrix R 3 0 1).coeff d = (if d = 3 then 1 else 0) ∧
          (transferMatrix R 3 1 0).coeff d = (if d = 3 then 1 else 0) ∧
          (transferMatrix R 3 1 1).coeff d = (if d = 0 then 1 else 0)) := by
  refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_, fun d hd ↦ ?_⟩ <;>
    · rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
        simp [coeff_blockGenSeries]

private theorem coeff_transferProd_two_zero (R : Type*) [Semiring R] :
    ((transferProd R 2 0 0).coeff 0 = 1 ∧ (transferProd R 2 0 0).coeff 1 = 1 ∧
        (transferProd R 2 0 0).coeff 2 = 2 ∧ (transferProd R 2 0 0).coeff 3 = 3) ∧
      ((transferProd R 2 0 1).coeff 0 = 0 ∧ (transferProd R 2 0 1).coeff 1 = 1 ∧
        (transferProd R 2 0 1).coeff 2 = 2 ∧ (transferProd R 2 0 1).coeff 3 = 2) := by
  have hp10 : transferProd R 1 0 0 = 1 + blockGenSeries R 1 := by
    rw [transferProd_one_eq, transferMatrix_zero_zero]
  have hp11 : transferProd R 1 0 1 = blockGenSeries R 1 := by
    rw [transferProd_one_eq, transferMatrix_zero_one]
  rcases coeff_one_le3 R with ⟨c0, c1, c2, c3⟩
  rcases coeff_S1_le3 R with ⟨s10, s11, s12, s13⟩
  rcases coeff_S2_le3 R with ⟨s20, s21, s22, s23⟩
  have hm0 : transferProd R 2 0 0 =
      transferProd R 1 0 0 * (1 + blockGenSeries R 2) +
        transferProd R 1 0 1 * blockGenSeries R 2 := by
    rw [transferProd_succ R 1, Matrix.mul_apply, Fin.sum_univ_two,
      transferMatrix_zero_zero, transferMatrix_one_zero]
  have hm1 : transferProd R 2 0 1 =
      transferProd R 1 0 0 * blockGenSeries R 2 + transferProd R 1 0 1 := by
    rw [transferProd_succ R 1, Matrix.mul_apply, Fin.sum_univ_two,
      transferMatrix_zero_one, transferMatrix_one_one, mul_one]
  have ha := coeff_mul_le3 (transferProd R 1 0 0) (1 + blockGenSeries R 2)
  have hb := coeff_mul_le3 (transferProd R 1 0 1) (blockGenSeries R 2)
  have hc := coeff_mul_le3 (transferProd R 1 0 0) (blockGenSeries R 2)
  simp only [hp10, hp11, map_add, c0, c1, c2, c3, s10, s11, s12, s13, s20, s21, s22, s23,
    add_zero, zero_add, mul_one, mul_zero] at ha hb hc
  refine ⟨?_, ?_⟩
  · rw [hm0, hp10, hp11, map_add, map_add, map_add, map_add, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2,
      hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    norm_num
  · rw [hm1, hp10, hp11, map_add, map_add, map_add, map_add, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
      s10, s11, s12, s13]
    norm_num

/-- Steps 1–3 of Example `ex:M123` (`main.tex:879-924`): truncated partial products
`F_0^{(j)}, F_1^{(j)}` for `j = 1, 2, 3` and their sum recovering `b(0)=1, b(1)=2, b(2)=4, b(3)=7`.
-/
theorem example_M123_steps (R : Type*) [Semiring R] :
    ((initialStateVec R ᵥ* transferProd R 1) 0 = 1 + blockGenSeries R 1 ∧
        (initialStateVec R ᵥ* transferProd R 1) 1 = blockGenSeries R 1) ∧
      (((initialStateVec R ᵥ* transferProd R 2) 0).coeff 0 = 1 ∧
        ((initialStateVec R ᵥ* transferProd R 2) 0).coeff 1 = 1 ∧
        ((initialStateVec R ᵥ* transferProd R 2) 0).coeff 2 = 2 ∧
        ((initialStateVec R ᵥ* transferProd R 2) 0).coeff 3 = 3 ∧
        ((initialStateVec R ᵥ* transferProd R 2) 1).coeff 0 = 0 ∧
        ((initialStateVec R ᵥ* transferProd R 2) 1).coeff 1 = 1 ∧
        ((initialStateVec R ᵥ* transferProd R 2) 1).coeff 2 = 2 ∧
        ((initialStateVec R ᵥ* transferProd R 2) 1).coeff 3 = 2) ∧
      (((initialStateVec R ᵥ* transferProd R 3) 0).coeff 0 = 1 ∧
        ((initialStateVec R ᵥ* transferProd R 3) 0).coeff 1 = 1 ∧
        ((initialStateVec R ᵥ* transferProd R 3) 0).coeff 2 = 2 ∧
        ((initialStateVec R ᵥ* transferProd R 3) 0).coeff 3 = 4 ∧
        ((initialStateVec R ᵥ* transferProd R 3) 1).coeff 0 = 0 ∧
        ((initialStateVec R ᵥ* transferProd R 3) 1).coeff 1 = 1 ∧
        ((initialStateVec R ᵥ* transferProd R 3) 1).coeff 2 = 2 ∧
        ((initialStateVec R ᵥ* transferProd R 3) 1).coeff 3 = 3) ∧
      (((initialStateVec R ᵥ* transferProd R 3) ⬝ᵥ finalStateVec R).coeff 0 = 1 ∧
        ((initialStateVec R ᵥ* transferProd R 3) ⬝ᵥ finalStateVec R).coeff 1 = 2 ∧
        ((initialStateVec R ᵥ* transferProd R 3) ⬝ᵥ finalStateVec R).coeff 2 = 4 ∧
        ((initialStateVec R ᵥ* transferProd R 3) ⬝ᵥ finalStateVec R).coeff 3 = 7) := by
  have hvm : ∀ (N : ℕ) (b : Fin 2), (initialStateVec R ᵥ* transferProd R N) b =
      transferProd R N 0 b := fun N b ↦ by
    rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, initialStateVec_zero, initialStateVec_one,
      one_mul, zero_mul, add_zero]
  have hstep1 : (initialStateVec R ᵥ* transferProd R 1) 0 = 1 + blockGenSeries R 1 ∧
      (initialStateVec R ᵥ* transferProd R 1) 1 = blockGenSeries R 1 := by
    rw [hvm 1 0, hvm 1 1, transferProd_one_eq, transferMatrix_zero_zero, transferMatrix_zero_one]
    exact ⟨rfl, rfl⟩
  rcases coeff_transferProd_two_zero R with ⟨⟨p200, p201, p202, p203⟩, ⟨p210, p211, p212, p213⟩⟩
  have hstep2 : ((initialStateVec R ᵥ* transferProd R 2) 0).coeff 0 = 1 ∧
      ((initialStateVec R ᵥ* transferProd R 2) 0).coeff 1 = 1 ∧
      ((initialStateVec R ᵥ* transferProd R 2) 0).coeff 2 = 2 ∧
      ((initialStateVec R ᵥ* transferProd R 2) 0).coeff 3 = 3 ∧
      ((initialStateVec R ᵥ* transferProd R 2) 1).coeff 0 = 0 ∧
      ((initialStateVec R ᵥ* transferProd R 2) 1).coeff 1 = 1 ∧
      ((initialStateVec R ᵥ* transferProd R 2) 1).coeff 2 = 2 ∧
      ((initialStateVec R ᵥ* transferProd R 2) 1).coeff 3 = 2 := by
    rw [hvm 2 0, hvm 2 1]
    exact ⟨p200, p201, p202, p203, p210, p211, p212, p213⟩
  rcases coeff_one_le3 R with ⟨c0, c1, c2, c3⟩
  rcases coeff_S3_le3 R with ⟨s30, s31, s32, s33⟩
  have hm30 : transferProd R 3 0 0 =
      transferProd R 2 0 0 * (1 + blockGenSeries R 3) +
        transferProd R 2 0 1 * blockGenSeries R 3 := by
    rw [transferProd_succ R 2, Matrix.mul_apply, Fin.sum_univ_two,
      transferMatrix_zero_zero, transferMatrix_one_zero]
  have hm31 : transferProd R 3 0 1 =
      transferProd R 2 0 0 * blockGenSeries R 3 + transferProd R 2 0 1 := by
    rw [transferProd_succ R 2, Matrix.mul_apply, Fin.sum_univ_two,
      transferMatrix_zero_one, transferMatrix_one_one, mul_one]
  have ha := coeff_mul_le3 (transferProd R 2 0 0) (1 + blockGenSeries R 3)
  have hb := coeff_mul_le3 (transferProd R 2 0 1) (blockGenSeries R 3)
  have hc := coeff_mul_le3 (transferProd R 2 0 0) (blockGenSeries R 3)
  simp only [map_add, c0, c1, c2, c3, p200, p201, p202, p203, p210, p211, p212, p213,
    s30, s31, s32, s33, add_zero, zero_add, mul_one, mul_zero] at ha hb hc
  have hstep3 : ((initialStateVec R ᵥ* transferProd R 3) 0).coeff 0 = 1 ∧
      ((initialStateVec R ᵥ* transferProd R 3) 0).coeff 1 = 1 ∧
      ((initialStateVec R ᵥ* transferProd R 3) 0).coeff 2 = 2 ∧
      ((initialStateVec R ᵥ* transferProd R 3) 0).coeff 3 = 4 ∧
      ((initialStateVec R ᵥ* transferProd R 3) 1).coeff 0 = 0 ∧
      ((initialStateVec R ᵥ* transferProd R 3) 1).coeff 1 = 1 ∧
      ((initialStateVec R ᵥ* transferProd R 3) 1).coeff 2 = 2 ∧
      ((initialStateVec R ᵥ* transferProd R 3) 1).coeff 3 = 3 := by
    rw [hvm 3 0, hvm 3 1, hm30, hm31]
    simp only [map_add, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
      hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, p210, p211, p212, p213, add_zero, zero_add]
    norm_num
  have hdot : ∀ d, ((initialStateVec R ᵥ* transferProd R 3) ⬝ᵥ finalStateVec R).coeff d =
      ((initialStateVec R ᵥ* transferProd R 3) 0).coeff d +
        ((initialStateVec R ᵥ* transferProd R 3) 1).coeff d := fun d ↦ by
    rw [dotProduct, Fin.sum_univ_two, finalStateVec_zero, finalStateVec_one, mul_one, mul_one,
      map_add]
  refine ⟨hstep1, hstep2, hstep3, ?_⟩
  simp only [hdot, hstep3.1, hstep3.2.1, hstep3.2.2.1, hstep3.2.2.2.1,
    hstep3.2.2.2.2.1, hstep3.2.2.2.2.2.1, hstep3.2.2.2.2.2.2.1, hstep3.2.2.2.2.2.2.2]
  norm_num

end Papers.arxiv_2511_16580
