module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Kaur and M. Rana, "Partitions with unique
   largest part and their generating functions", arXiv:2506.11447 (v1),
   https://arxiv.org/abs/2506.11447v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11447.Basic

import Papers.arxiv_2506_11447.FormalQSeriesBridge

/-!
# Peeling Bijections, Even-Argument Recurrences, and Multi-Part Interpretations

Master peeling bijection `uniqueLargestEquiv` between
`{p : (2 * m).Partition // IsUniqueLargestSum p}` and `{q : m.Partition // q ≠ indiscrete m}`,
exact even-argument formulas in `ℕ` and over any `[Ring R]`, OEIS multi-part (`2 ≤ q.parts.card`)
equinumerosity `dp_3(m) = p_6(m)`, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_11447.ne_indiscrete_iff_forall_lt`,
  `Papers.arxiv_2506_11447.ne_indiscrete_iff_two_le_card_parts`,
  `Papers.arxiv_2506_11447.uniqueLargestEquiv`,
  `Papers.arxiv_2506_11447.uniqueLargestEquiv_apply_coe_parts`,
  `Papers.arxiv_2506_11447.uniqueLargestEquiv_symm_apply_coe_parts`.
- Even-argument counting formulas (`ℕ` and `[Ring R]`):
  `Papers.arxiv_2506_11447.uniqueLargestCount_two_mul`,
  `Papers.arxiv_2506_11447.uniqueLargestDistinctCount_two_mul`,
  `Papers.arxiv_2506_11447.uniqueLargestOddCount_two_mul`,
  `Papers.arxiv_2506_11447.uniqueLargestOddDistinctCount_two_mul`,
  `Papers.arxiv_2506_11447.uniqueLargestModThreeDistinctCount_two_mul`,
  `Papers.arxiv_2506_11447.uniqueLargestModSixCount_two_mul`,
  `Papers.arxiv_2506_11447.natCast_uniqueLargestCount_two_mul`,
  `Papers.arxiv_2506_11447.natCast_uniqueLargestDistinctCount_two_mul`,
  `Papers.arxiv_2506_11447.natCast_uniqueLargestOddCount_two_mul`,
  `Papers.arxiv_2506_11447.natCast_uniqueLargestOddDistinctCount_two_mul`,
  `Papers.arxiv_2506_11447.natCast_uniqueLargestModThreeDistinctCount_two_mul`,
  `Papers.arxiv_2506_11447.natCast_uniqueLargestModSixCount_two_mul`.
- OEIS multi-part interpretations and Euler--Schur equinumerosity:
  `Papers.arxiv_2506_11447.uniqueLargestCount_two_mul_eq_card_two_le_parts`,
  `Papers.arxiv_2506_11447.uniqueLargestDistinctCount_two_mul_eq_card_two_le_parts`,
  `Papers.arxiv_2506_11447.uniqueLargestOddCount_two_mul_eq_card_two_le_parts`,
  `Papers.arxiv_2506_11447.uniqueLargestOddDistinctCount_two_mul_eq_card_two_le_parts`,
  `Papers.arxiv_2506_11447.card_modThreeDistincts_eq_card_modSixOneOrFive`,
  `Papers.arxiv_2506_11447.card_modThreeDistincts_eq_card_schurPartitions`.

## Source correspondence

Source file: `JIS.tex` (`arXiv:2506.11447v1`):

- `\label{theorem1}`--`\label{theorem5}` (combinatorial counts and peeling recurrences):
  `uniqueLargestEquiv`, `uniqueLargestCount_two_mul`, `uniqueLargestDistinctCount_two_mul`,
  `uniqueLargestOddCount_two_mul`, `uniqueLargestOddDistinctCount_two_mul`,
  `uniqueLargestModThreeDistinctCount_two_mul`, `uniqueLargestModSixCount_two_mul`, their
  `natCast_*` forms, and `card_modThreeDistincts_eq_card_modSixOneOrFive`.
- `\label{table1}` (OEIS multi-part interpretations in Example 7):
  `uniqueLargestCount_two_mul_eq_card_two_le_parts`,
  `uniqueLargestDistinctCount_two_mul_eq_card_two_le_parts`,
  `uniqueLargestOddCount_two_mul_eq_card_two_le_parts`,
  `uniqueLargestOddDistinctCount_two_mul_eq_card_two_le_parts`.

## Formalization Notes

- In `\label{theorem4}` and `\label{theorem5}`, the source generating functions omit `- 1` from
  the empty partition `dp_3(0) = p_6(0) = 1`; the exact counts at `m = 0` are captured cleanly by
  the `m = 0` branches of `uniqueLargestModThreeDistinctCount_two_mul` and
  `uniqueLargestModSixCount_two_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2506_11447

open Nat.Partition PaperLib.Nat.Partition
open scoped Finset

private theorem mod_three_eq_one_or_two_iff_not_dvd {x : ℕ} :
    x % 3 = 1 ∨ x % 3 = 2 ↔ ¬ 3 ∣ x := by
  omega

/-! ### Master Peeling Bijection and Exact Even-Argument Counting Formulas -/

/-- For `m > 0`, a partition `q` of `m` differs from `indiscrete m` if and only if every part of
`q` is strictly less than `m`. -/
theorem ne_indiscrete_iff_forall_lt {m : ℕ} (hm : 0 < m) {q : m.Partition} :
    q ≠ indiscrete m ↔ ∀ x ∈ q.parts, x < m := by
  constructor
  · intro hne x hx
    have hle : x ≤ m := q.le_of_mem_parts hx
    have hnx : x ≠ m := by
      intro hxm
      subst hxm
      have hsplit := congrArg Multiset.sum (Multiset.cons_erase hx)
      rw [Multiset.sum_cons, q.parts_sum] at hsplit
      have hzero : (q.parts.erase x).sum = 0 := by omega
      have herase : q.parts.erase x = 0 :=
        Multiset.eq_zero_of_forall_notMem fun y hy ↦
          (q.parts_pos (Multiset.mem_of_mem_erase hy)).ne'
            ((Multiset.sum_eq_zero_iff.mp hzero) y hy)
      have hparts : q.parts = ({x} : Multiset ℕ) := by
        simpa [herase] using (Multiset.cons_erase hx).symm
      exact hne (Nat.Partition.ext (hparts.trans (indiscrete_parts hm.ne').symm))
    exact lt_of_le_of_ne hle hnx
  · intro hlt heq
    have hmem : m ∈ q.parts := by
      rw [heq, indiscrete_parts hm.ne']
      exact Multiset.mem_singleton_self m
    exact (lt_irrefl m) (hlt m hmem)

/-- For `m > 0`, a partition `q` of `m` is distinct from the single-part partition `indiscrete m`
if and only if `q` has at least two parts. -/
theorem ne_indiscrete_iff_two_le_card_parts {m : ℕ} (hm : 0 < m) {q : m.Partition} :
    q ≠ indiscrete m ↔ 2 ≤ q.parts.card := by
  constructor
  · intro hne
    have hpos : 0 < q.parts.card := by
      rw [Multiset.card_pos]
      intro h0
      have hsum := q.parts_sum
      rw [h0, Multiset.sum_zero] at hsum
      omega
    have hne1 : q.parts.card ≠ 1 := by
      intro h1
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1
      have hsum := q.parts_sum
      rw [ha, Multiset.sum_singleton] at hsum
      subst hsum
      exact hne (Nat.Partition.ext (ha.trans (indiscrete_parts hm.ne').symm))
    omega
  · intro hle heq
    rw [heq, indiscrete_parts hm.ne', Multiset.card_singleton] at hle
    omega

/-- Master peeling bijection for `m > 0`: erasing the unique largest part `m` maps
`{p : (2 * m).Partition // IsUniqueLargestSum p}` bijectively onto
`{q : m.Partition // q ≠ indiscrete m}`. -/
def uniqueLargestEquiv {m : ℕ} (hm : 0 < m) :
    {p : (2 * m).Partition // IsUniqueLargestSum p} ≃ {q : m.Partition // q ≠ indiscrete m} where
  toFun p :=
    ⟨⟨p.1.parts.erase m, fun hx ↦ p.1.parts_pos (Multiset.mem_of_mem_erase hx), by
        have hmax : p.1.largestPart = m := p.2.largestPart_eq_of_two_mul
        have hp := (isUniqueLargestSum_iff.mp p.2).2
        rwa [hmax] at hp⟩,
      by
        refine (ne_indiscrete_iff_forall_lt hm).mpr fun x hx ↦ ?_
        have hmax : p.1.largestPart = m := p.2.largestPart_eq_of_two_mul
        have hx' : x ∈ p.1.parts.erase p.1.largestPart := hmax.symm ▸ hx
        have hlt := p.2.lt_largestPart_of_mem_erase hx'
        rwa [hmax] at hlt⟩
  invFun q :=
    let hlt : ∀ x ∈ q.1.parts, x < m := (ne_indiscrete_iff_forall_lt hm).mp q.2
    let p : (2 * m).Partition :=
      { parts := m ::ₘ q.1.parts
        parts_pos := fun hx ↦ by
          rcases Multiset.mem_cons.mp hx with rfl | hx
          · exact hm
          · exact q.1.parts_pos hx
        parts_sum := by
          rw [Multiset.sum_cons, q.1.parts_sum]
          omega }
    have hmax : p.largestPart = m := by
      rw [largestPart_eq_iff hm]
      refine ⟨Multiset.mem_cons_self m _, fun a ha ↦ ?_⟩
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact le_rfl
      · exact (hlt a ha).le
    have hp : IsUniqueLargestSum p := by
      rw [isUniqueLargestSum_iff_two_mul, hmax]
      have hnot : m ∉ q.1.parts := fun hmem ↦ (lt_irrefl m) (hlt m hmem)
      refine ⟨?_, rfl⟩
      change (m ::ₘ q.1.parts).count m = 1
      rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr hnot]
    ⟨p, hp⟩
  left_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    have hmax : p.1.largestPart = m := p.2.largestPart_eq_of_two_mul
    have hcnt : p.1.parts.count m = 1 := by
      have h1 := (isUniqueLargestSum_iff.mp p.2).1
      rwa [hmax] at h1
    exact Multiset.cons_erase (Multiset.count_pos.mp (by omega))
  right_inv q := by
    apply Subtype.ext
    apply Nat.Partition.ext
    exact Multiset.erase_cons_head m q.1.parts

/-- Forward evaluation of `uniqueLargestEquiv` on parts: erases `m`. -/
@[simp]
theorem uniqueLargestEquiv_apply_coe_parts {m : ℕ} (hm : 0 < m)
    (p : {p : (2 * m).Partition // IsUniqueLargestSum p}) :
    (uniqueLargestEquiv hm p).1.parts = p.1.parts.erase m :=
  rfl

/-- Inverse evaluation of `uniqueLargestEquiv` on parts: adjoins `m`. -/
@[simp]
theorem uniqueLargestEquiv_symm_apply_coe_parts {m : ℕ} (hm : 0 < m)
    (q : {q : m.Partition // q ≠ indiscrete m}) :
    ((uniqueLargestEquiv hm).symm q).1.parts = m ::ₘ q.1.parts :=
  rfl

private theorem card_uniqueLargest_filter_two_mul (Q : Multiset ℕ → Prop) [DecidablePred Q]
    {m : ℕ} (hm : 0 < m) :
    #{p ∈ uniqueLargestPartitions (2 * m) | Q (p.parts.erase p.largestPart)} =
      #{q ∈ (Finset.univ : Finset m.Partition) | Q q.parts ∧ q ≠ indiscrete m} := by
  refine Finset.card_bij (fun p hp ↦ (uniqueLargestEquiv hm ⟨p, by
      simp only [Finset.mem_filter, mem_uniqueLargestPartitions] at hp; exact hp.1⟩).1)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, mem_uniqueLargestPartitions] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, (uniqueLargestEquiv hm ⟨p, hp.1⟩).2⟩
    have hmax : p.largestPart = m := hp.1.largestPart_eq_of_two_mul
    change Q ((uniqueLargestEquiv hm ⟨p, hp.1⟩).1.parts)
    rw [uniqueLargestEquiv_apply_coe_parts]
    have hp2 := hp.2
    rwa [hmax] at hp2
  · simp only [Finset.mem_filter, mem_uniqueLargestPartitions] at hp₁ hp₂
    have heq := (uniqueLargestEquiv hm).injective (Subtype.ext h)
    exact congrArg Subtype.val heq
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨((uniqueLargestEquiv hm).symm ⟨q, hq.2⟩).1, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_uniqueLargestPartitions]
      have hp := ((uniqueLargestEquiv hm).symm ⟨q, hq.2⟩).2
      refine ⟨hp, ?_⟩
      rw [hp.largestPart_eq_of_two_mul, uniqueLargestEquiv_symm_apply_coe_parts,
        Multiset.erase_cons_head]
      exact hq.1
    · exact congrArg (fun x ↦ x.1) ((uniqueLargestEquiv hm).right_inv ⟨q, hq.2⟩)

private theorem card_filter_eq_sub_indiscrete {m : ℕ} (T : Finset m.Partition)
    (Q : Multiset ℕ → Prop) [DecidablePred Q] (hT : ∀ q : m.Partition, q ∈ T ↔ Q q.parts) :
    #{q ∈ (Finset.univ : Finset m.Partition) | Q q.parts ∧ q ≠ indiscrete m} =
      if indiscrete m ∈ T then #T - 1 else #T := by
  have hset :
      {q ∈ (Finset.univ : Finset m.Partition) | Q q.parts ∧ q ≠ indiscrete m} =
        T.filter (· ≠ indiscrete m) := by
    ext q
    simp [hT q]
  rw [hset, Finset.filter_ne']
  split_ifs with hmem
  · exact Finset.card_erase_of_mem hmem
  · rw [Finset.erase_eq_of_notMem hmem]

private theorem card_filter_ne_indiscrete_eq_two_le_parts {m : ℕ} (hm : 0 < m)
    (T : Finset m.Partition) :
    #{q ∈ (Finset.univ : Finset m.Partition) | q ∈ T ∧ q ≠ indiscrete m} =
      #{q ∈ T | 2 ≤ q.parts.card} := by
  congr 1
  ext q
  simp [ne_indiscrete_iff_two_le_card_parts hm]

/-- For every `m : ℕ`, `uniqueLargestCount (2 * m) = Fintype.card m.Partition - 1`. -/
theorem uniqueLargestCount_two_mul (m : ℕ) :
    uniqueLargestCount (2 * m) = Fintype.card m.Partition - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h := card_uniqueLargest_filter_two_mul (fun _ ↦ True) hm
    have hlhs :
        #{p ∈ uniqueLargestPartitions (2 * m) | True} = uniqueLargestCount (2 * m) := by
      simp [uniqueLargestCount_def]
    have hrhs := card_filter_eq_sub_indiscrete (Finset.univ : Finset m.Partition)
      (fun _ ↦ True) (fun _ ↦ by simp)
    rw [ite_eq_left (Finset.mem_univ _)] at hrhs
    rw [← hlhs, h, hrhs, Finset.card_univ]

/-- For every `m : ℕ`, `uniqueLargestDistinctCount (2 * m) = #(distincts m) - 1`. -/
theorem uniqueLargestDistinctCount_two_mul (m : ℕ) :
    uniqueLargestDistinctCount (2 * m) = #(distincts m) - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : #(distincts 0) = 1 := by
      rw [show distincts 0 = {default} by ext q; simp [distincts, Subsingleton.elim q default],
        Finset.card_singleton]
    simp [h0]
  · have h := card_uniqueLargest_filter_two_mul Multiset.Nodup hm
    have hmem : indiscrete m ∈ distincts m := by
      simp [distincts, indiscrete_parts hm.ne']
    have hrhs := card_filter_eq_sub_indiscrete (distincts m) Multiset.Nodup
      (fun q ↦ by simp [distincts])
    rw [uniqueLargestDistinctCount_def, uniqueLargestDistincts_def, h, hrhs, ite_eq_left hmem]

/-- For every `m : ℕ`, `uniqueLargestOddCount (2 * m)` equals `#(odds m) - 1` when `m = 0 ∨ Odd m`
and `#(odds m)` when `0 < m` and `Even m`. -/
theorem uniqueLargestOddCount_two_mul (m : ℕ) :
    uniqueLargestOddCount (2 * m) = if m = 0 ∨ Odd m then #(odds m) - 1 else #(odds m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : #(odds 0) = 1 := by
      rw [show odds 0 = {default} by ext q; simp [odds, restricted, Subsingleton.elim q default],
        Finset.card_singleton]
    simp [h0]
  · have h := card_uniqueLargest_filter_two_mul (fun s ↦ ∀ x ∈ s, ¬ Even x) hm
    have hmem : indiscrete m ∈ odds m ↔ Odd m := by
      simp [odds, restricted, indiscrete_parts hm.ne', Nat.not_even_iff_odd]
    have hrhs := card_filter_eq_sub_indiscrete (odds m) (fun s ↦ ∀ x ∈ s, ¬ Even x)
      (fun q ↦ by simp [odds, restricted])
    rw [uniqueLargestOddCount_def, uniqueLargestOdds_def, h, hrhs]
    simp [hm.ne', hmem]

/-- For every `m : ℕ`, `uniqueLargestOddDistinctCount (2 * m)` equals `#(oddDistincts m) - 1` when
`m = 0 ∨ Odd m` and `#(oddDistincts m)` when `0 < m` and `Even m`. -/
theorem uniqueLargestOddDistinctCount_two_mul (m : ℕ) :
    uniqueLargestOddDistinctCount (2 * m) =
      if m = 0 ∨ Odd m then #(oddDistincts m) - 1 else #(oddDistincts m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : #(oddDistincts 0) = 1 := by
      rw [show oddDistincts 0 = {default} by
        ext q; simp [oddDistincts, odds, restricted, distincts, Subsingleton.elim q default],
        Finset.card_singleton]
    simp [h0]
  · have h := card_uniqueLargest_filter_two_mul (fun s ↦ (∀ x ∈ s, ¬ Even x) ∧ s.Nodup) hm
    have hlhs :
        #{p ∈ uniqueLargestPartitions (2 * m) |
            (∀ x ∈ p.parts.erase p.largestPart, ¬ Even x) ∧
              (p.parts.erase p.largestPart).Nodup} =
          uniqueLargestOddDistinctCount (2 * m) := by
      rw [uniqueLargestOddDistinctCount_def]
      congr 1
      ext p
      simp [and_assoc]
    have hmem : indiscrete m ∈ oddDistincts m ↔ Odd m := by
      simp [oddDistincts, odds, restricted, distincts, indiscrete_parts hm.ne',
        Nat.not_even_iff_odd]
    have hrhs := card_filter_eq_sub_indiscrete (oddDistincts m)
      (fun s ↦ (∀ x ∈ s, ¬ Even x) ∧ s.Nodup)
      (fun q ↦ by simp [oddDistincts, odds, restricted, distincts])
    rw [← hlhs, h, hrhs]
    simp [hm.ne', hmem]

/-- For every `m : ℕ`, `uniqueLargestModThreeDistinctCount (2 * m)` equals
`#(modThreeDistincts m) - 1` when `m = 0 ∨ ¬ 3 ∣ m` and `#(modThreeDistincts m)` when `0 < m` and
`3 ∣ m`. -/
theorem uniqueLargestModThreeDistinctCount_two_mul (m : ℕ) :
    uniqueLargestModThreeDistinctCount (2 * m) =
      if m = 0 ∨ ¬ 3 ∣ m then #(modThreeDistincts m) - 1 else #(modThreeDistincts m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : #(modThreeDistincts 0) = 1 := by
      rw [show modThreeDistincts 0 = {default} by
        ext q; simp [Subsingleton.elim q default],
        Finset.card_singleton]
    simp [h0]
  · have h := card_uniqueLargest_filter_two_mul
      (fun s ↦ s.Nodup ∧ ∀ x ∈ s, x % 3 = 1 ∨ x % 3 = 2) hm
    have hmem : indiscrete m ∈ modThreeDistincts m ↔ ¬ 3 ∣ m := by
      simp [indiscrete_parts hm.ne', mod_three_eq_one_or_two_iff_not_dvd]
    have hrhs := card_filter_eq_sub_indiscrete (modThreeDistincts m)
      (fun s ↦ s.Nodup ∧ ∀ x ∈ s, x % 3 = 1 ∨ x % 3 = 2)
      (fun q ↦ by simp [and_comm])
    rw [uniqueLargestModThreeDistinctCount_def, uniqueLargestModThreeDistincts_def, h, hrhs]
    simp [hm.ne', hmem]

/-- For every `m : ℕ`, `uniqueLargestModSixCount (2 * m)` equals `#(modSixOneOrFive m) - 1` when
`m = 0 ∨ m % 6 = 1 ∨ m % 6 = 5` and `#(modSixOneOrFive m)` otherwise. -/
theorem uniqueLargestModSixCount_two_mul (m : ℕ) :
    uniqueLargestModSixCount (2 * m) =
      if m = 0 ∨ m % 6 = 1 ∨ m % 6 = 5 then
        #(modSixOneOrFive m) - 1
      else #(modSixOneOrFive m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h := card_uniqueLargest_filter_two_mul
      (fun s ↦ ∀ x ∈ s, x % 6 = 1 ∨ x % 6 = 5) hm
    have hmem : indiscrete m ∈ modSixOneOrFive m ↔ m % 6 = 1 ∨ m % 6 = 5 := by
      rw [mem_modSixOneOrFive, isModSixOneOrFive_iff, indiscrete_parts hm.ne']
      simp
    have hrhs := card_filter_eq_sub_indiscrete (modSixOneOrFive m)
      (fun s ↦ ∀ x ∈ s, x % 6 = 1 ∨ x % 6 = 5)
      (fun q ↦ by rw [mem_modSixOneOrFive, isModSixOneOrFive_iff])
    rw [uniqueLargestModSixCount_def, uniqueLargestModSix_def, h, hrhs]
    simp [hm.ne', hmem]

/-! ### Ring-Cast Formulas Without Natural-Number Truncated Subtraction -/

/-- Ring-cast counting formula for `uniqueLargestCount (2 * m)` over any ring `R`. -/
theorem natCast_uniqueLargestCount_two_mul (R : Type*) [Ring R] (m : ℕ) :
    (uniqueLargestCount (2 * m) : R) = (Fintype.card m.Partition : R) - 1 := by
  have hpos : 1 ≤ Fintype.card m.Partition := Fintype.card_pos
  rw [uniqueLargestCount_two_mul, Nat.cast_sub hpos, Nat.cast_one]

/-- Ring-cast counting formula for `uniqueLargestDistinctCount (2 * m)` over any ring `R`. -/
theorem natCast_uniqueLargestDistinctCount_two_mul (R : Type*) [Ring R] (m : ℕ) :
    (uniqueLargestDistinctCount (2 * m) : R) = (#(distincts m) : R) - 1 := by
  have hmem : indiscrete m ∈ distincts m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [distincts, Subsingleton.elim (indiscrete 0) default]
    · simp [distincts, indiscrete_parts hm.ne']
  have hpos : 1 ≤ #(distincts m) := Finset.card_pos.mpr ⟨indiscrete m, hmem⟩
  rw [uniqueLargestDistinctCount_two_mul, Nat.cast_sub hpos, Nat.cast_one]

/-- Ring-cast counting formula for `uniqueLargestOddCount (2 * m)` over any ring `R`. -/
theorem natCast_uniqueLargestOddCount_two_mul (R : Type*) [Ring R] (m : ℕ) :
    (uniqueLargestOddCount (2 * m) : R) =
      (#(odds m) : R) - if m = 0 ∨ Odd m then 1 else 0 := by
  rw [uniqueLargestOddCount_two_mul]
  split_ifs with h
  · have hmem : indiscrete m ∈ odds m := by
      rcases h with rfl | hm_odd
      · simp [odds, restricted, Subsingleton.elim (indiscrete 0) default]
      · simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and,
          indiscrete_parts hm_odd.pos.ne', Multiset.mem_singleton, forall_eq]
        exact Nat.not_even_iff_odd.mpr hm_odd
    have hpos : 1 ≤ #(odds m) := Finset.card_pos.mpr ⟨indiscrete m, hmem⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
  · rw [sub_zero]

/-- Ring-cast counting formula for `uniqueLargestOddDistinctCount (2 * m)` over any ring `R`. -/
theorem natCast_uniqueLargestOddDistinctCount_two_mul (R : Type*) [Ring R] (m : ℕ) :
    (uniqueLargestOddDistinctCount (2 * m) : R) =
      (#(oddDistincts m) : R) - if m = 0 ∨ Odd m then 1 else 0 := by
  rw [uniqueLargestOddDistinctCount_two_mul]
  split_ifs with h
  · have hmem : indiscrete m ∈ oddDistincts m := by
      rcases h with rfl | hm_odd
      · simp [oddDistincts, odds, restricted, distincts, Subsingleton.elim (indiscrete 0) default]
      · simp only [oddDistincts, Finset.mem_inter, odds, restricted, distincts, Finset.mem_filter,
          Finset.mem_univ, true_and, indiscrete_parts hm_odd.pos.ne', Multiset.mem_singleton,
          forall_eq, Multiset.nodup_singleton, and_true]
        exact Nat.not_even_iff_odd.mpr hm_odd
    have hpos : 1 ≤ #(oddDistincts m) := Finset.card_pos.mpr ⟨indiscrete m, hmem⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
  · rw [sub_zero]

/-- Ring-cast counting formula for `uniqueLargestModThreeDistinctCount (2 * m)` over any ring
`R`. -/
theorem natCast_uniqueLargestModThreeDistinctCount_two_mul (R : Type*) [Ring R] (m : ℕ) :
    (uniqueLargestModThreeDistinctCount (2 * m) : R) =
      (#(modThreeDistincts m) : R) - if m = 0 ∨ ¬ 3 ∣ m then 1 else 0 := by
  rw [uniqueLargestModThreeDistinctCount_two_mul]
  split_ifs with h
  · have hmem : indiscrete m ∈ modThreeDistincts m := by
      rcases h with rfl | hm3
      · simp [Subsingleton.elim (indiscrete 0) default]
      · have hm0 : m ≠ 0 := fun h0 ↦ hm3 (h0 ▸ dvd_zero 3)
        simp [indiscrete_parts hm0, mod_three_eq_one_or_two_iff_not_dvd.mpr hm3]
    have hpos : 1 ≤ #(modThreeDistincts m) := Finset.card_pos.mpr ⟨indiscrete m, hmem⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
  · rw [sub_zero]

/-- Ring-cast counting formula for `uniqueLargestModSixCount (2 * m)` over any ring `R`. -/
theorem natCast_uniqueLargestModSixCount_two_mul (R : Type*) [Ring R] (m : ℕ) :
    (uniqueLargestModSixCount (2 * m) : R) =
      (#(modSixOneOrFive m) : R) - if m = 0 ∨ m % 6 = 1 ∨ m % 6 = 5 then 1 else 0 := by
  rw [uniqueLargestModSixCount_two_mul]
  split_ifs with h
  · have hmem : indiscrete m ∈ modSixOneOrFive m := by
      rcases h with rfl | hm6
      · simp [Subsingleton.elim (indiscrete 0) default]
      · have hm0 : m ≠ 0 := by omega
        rw [mem_modSixOneOrFive, isModSixOneOrFive_iff, indiscrete_parts hm0]
        simpa using hm6
    have hpos : 1 ≤ #(modSixOneOrFive m) := Finset.card_pos.mpr ⟨indiscrete m, hmem⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
  · rw [sub_zero]

/-! ### OEIS Multi-Part Characterizations and Euler--Schur Equinumerosity -/

/-- For `m > 0`, `uniqueLargestCount (2 * m)` equals the number of partitions of `m` into at least
two parts. -/
theorem uniqueLargestCount_two_mul_eq_card_two_le_parts {m : ℕ} (hm : 0 < m) :
    uniqueLargestCount (2 * m) = #{q ∈ (Finset.univ : Finset m.Partition) | 2 ≤ q.parts.card} := by
  have h := card_uniqueLargest_filter_two_mul (fun _ ↦ True) hm
  have h1 : #{p ∈ uniqueLargestPartitions (2 * m) | True} = uniqueLargestCount (2 * m) := by
    simp [uniqueLargestCount_def]
  have h2 :
      #{q ∈ (Finset.univ : Finset m.Partition) | True ∧ q ≠ indiscrete m} =
        #{q ∈ (Finset.univ : Finset m.Partition) | 2 ≤ q.parts.card} := by
    simpa using card_filter_ne_indiscrete_eq_two_le_parts hm (Finset.univ : Finset m.Partition)
  exact h1.symm.trans (h.trans h2)

/-- For `m > 0`, `uniqueLargestDistinctCount (2 * m)` equals the number of partitions of `m` into
at least two distinct parts. -/
theorem uniqueLargestDistinctCount_two_mul_eq_card_two_le_parts {m : ℕ} (hm : 0 < m) :
    uniqueLargestDistinctCount (2 * m) = #{q ∈ distincts m | 2 ≤ q.parts.card} := by
  have h := card_uniqueLargest_filter_two_mul Multiset.Nodup hm
  have h2 :
      #{q ∈ (Finset.univ : Finset m.Partition) | q.parts.Nodup ∧ q ≠ indiscrete m} =
        #{q ∈ distincts m | 2 ≤ q.parts.card} := by
    simpa [distincts] using card_filter_ne_indiscrete_eq_two_le_parts hm (distincts m)
  rw [uniqueLargestDistinctCount_def, uniqueLargestDistincts_def, h, h2]

/-- For `m > 0`, `uniqueLargestOddCount (2 * m)` equals the number of partitions of `m` into two
or more odd parts. -/
theorem uniqueLargestOddCount_two_mul_eq_card_two_le_parts {m : ℕ} (hm : 0 < m) :
    uniqueLargestOddCount (2 * m) = #{q ∈ odds m | 2 ≤ q.parts.card} := by
  have h := card_uniqueLargest_filter_two_mul (fun s ↦ ∀ x ∈ s, ¬ Even x) hm
  have h2 :
      #{q ∈ (Finset.univ : Finset m.Partition) | (∀ x ∈ q.parts, ¬ Even x) ∧ q ≠ indiscrete m} =
        #{q ∈ odds m | 2 ≤ q.parts.card} := by
    simpa [odds, restricted] using card_filter_ne_indiscrete_eq_two_le_parts hm (odds m)
  rw [uniqueLargestOddCount_def, uniqueLargestOdds_def, h, h2]

/-- For `m > 0`, `uniqueLargestOddDistinctCount (2 * m)` equals the number of partitions of `m`
into two or more distinct odd parts. -/
theorem uniqueLargestOddDistinctCount_two_mul_eq_card_two_le_parts {m : ℕ} (hm : 0 < m) :
    uniqueLargestOddDistinctCount (2 * m) = #{q ∈ oddDistincts m | 2 ≤ q.parts.card} := by
  have h := card_uniqueLargest_filter_two_mul (fun s ↦ (∀ x ∈ s, ¬ Even x) ∧ s.Nodup) hm
  have h1 :
      #{p ∈ uniqueLargestPartitions (2 * m) |
          (∀ x ∈ p.parts.erase p.largestPart, ¬ Even x) ∧
            (p.parts.erase p.largestPart).Nodup} =
        uniqueLargestOddDistinctCount (2 * m) := by
    rw [uniqueLargestOddDistinctCount_def]
    congr 1
    ext p
    simp [and_assoc]
  have h2 :
      #{q ∈ (Finset.univ : Finset m.Partition) |
          ((∀ x ∈ q.parts, ¬ Even x) ∧ q.parts.Nodup) ∧ q ≠ indiscrete m} =
        #{q ∈ oddDistincts m | 2 ≤ q.parts.card} := by
    simpa [oddDistincts, odds, restricted, distincts] using
      card_filter_ne_indiscrete_eq_two_le_parts hm (oddDistincts m)
  rw [← h1, h, h2]

/-- Equinumerosity of partitions of `m` into distinct parts congruent to `1` or `2` modulo `3`
(`dp_3(m)`) and partitions of `m` into parts congruent to `1` or `5` modulo `6` (`p_6(m)`). -/
theorem card_modThreeDistincts_eq_card_modSixOneOrFive (m : ℕ) :
    #(modThreeDistincts m) = #(modSixOneOrFive m) := by
  simpa only [modThreeDistincts_def] using
    card_restricted_mod_three_inter_distincts_eq_card_modSixOneOrFive m

/-- Equinumerosity of `modThreeDistincts m` (`dp_3(m)`) and
`schurPartitions m` (`|\mathcal{S}(m)|`). -/
theorem card_modThreeDistincts_eq_card_schurPartitions (m : ℕ) :
    #(modThreeDistincts m) = #(schurPartitions m) :=
  (card_modThreeDistincts_eq_card_modSixOneOrFive m).trans
    (card_modSixOneOrFive_eq_card_schurPartitions m)

end Papers.arxiv_2506_11447
