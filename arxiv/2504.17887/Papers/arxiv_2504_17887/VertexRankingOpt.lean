module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17887.PartialDT

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Bitwise Schäffer Inequality, Spanning Rooted Trees, and Ranking Equivalence

Helper module supporting Section 3.2 (`Corollary vertexRankingCorollary`) of Michał Szyfelbein,
*"Searching in trees with $k$-up-modular cost functions"* (arXiv:2504.17887).

## Main definitions

- `Papers.arxiv_2504_17887.lowestZeroBit`, `chooseGreedyLabel`, `maskVal`: `O(1)` bitwise
  greedy label choice and binary-sum encoding of visible label sets.
- `Papers.arxiv_2504_17887.IsSpanningRootedTree`: rooted rose-tree representation of `T[S]`.
- `Papers.arxiv_2504_17887.SearchTree.nodeHeight`: vertex ranking induced by a decision tree.

## Main results

- `Papers.arxiv_2504_17887.schaeffer_step_le`: Schäffer's binary-sum optimality inequality.
- `Papers.arxiv_2504_17887.exists_spanningRootedTree`: existence of spanning rooted trees.
- `Papers.arxiv_2504_17887.isVertexRanking_nodeHeight`: every decision tree induces a vertex
  ranking with maximum label at most `D.depth`.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph

/-! ### Section 1: Bitwise Operations and Schäffer's Binary-Sum Optimality Inequality -/

section BitwiseAndSchaeffer

/-- The smallest index `i : ℕ` whose bit is `0` in `x`, computed in `O(1)` word operations via
`Nat.log 2 (x ^^^ (x + 1))`. -/
def lowestZeroBit (x : ℕ) : ℕ :=
  Nat.log 2 (x ^^^ (x + 1))

private theorem xor_succ_even {q : ℕ} : (2 * q) ^^^ (2 * q + 1) = 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp [Nat.testBit_zero]
  | succ k =>
    simp only [Nat.testBit_succ]
    have h1 : (2 * q) / 2 = q := by omega
    have h2 : (2 * q + 1) / 2 = q := by omega
    have h3 : (1 : ℕ) / 2 = 0 := by omega
    rw [h1, h2, h3]
    simp

private theorem xor_succ_odd {q : ℕ} :
    (2 * q + 1) ^^^ (2 * q + 2) = 2 * (q ^^^ (q + 1)) + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    have h1 : (2 * q + 1) % 2 = 1 := by omega
    have h2 : (2 * q + 2) % 2 = 0 := by omega
    have h3 : (2 * (q ^^^ (q + 1)) + 1) % 2 = 1 := by omega
    rw [h1, h2, h3]
    decide
  | succ k =>
    simp only [Nat.testBit_succ]
    have h1 : (2 * q + 1) / 2 = q := by omega
    have h2 : (2 * q + 2) / 2 = q + 1 := by omega
    have h3 : (2 * (q ^^^ (q + 1)) + 1) / 2 = q ^^^ (q + 1) := by omega
    rw [h1, h2, h3, Nat.testBit_xor]

private theorem xor_succ_pos (x : ℕ) : 0 < x ^^^ (x + 1) := by
  by_contra h
  have h0 : x ^^^ (x + 1) = 0 := by omega
  have htb := congrArg (fun n ↦ n.testBit 0) h0
  rw [Nat.testBit_xor, Nat.zero_testBit] at htb
  simp only [Nat.testBit_zero] at htb
  rcases Nat.even_or_odd' x with ⟨q, rfl | rfl⟩
  · have h1 : 2 * q % 2 = 0 := by omega
    have h2 : (2 * q + 1) % 2 = 1 := by omega
    rw [h1, h2] at htb
    exact Bool.noConfusion htb
  · have h1 : (2 * q + 1) % 2 = 1 := by omega
    have h2 : (2 * q + 1 + 1) % 2 = 0 := by omega
    rw [h1, h2] at htb
    exact Bool.noConfusion htb

/-- `lowestZeroBit x` is the least natural number `k` with `x.testBit k = false`. -/
theorem lowestZeroBit_spec (x : ℕ) :
    x.testBit (lowestZeroBit x) = false ∧ ∀ i < lowestZeroBit x, x.testBit i = true := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.even_or_odd' x with ⟨q, rfl | rfl⟩
    · have h0 : lowestZeroBit (2 * q) = 0 := by
        simp [lowestZeroBit, xor_succ_even]
      rw [h0]
      refine ⟨?_, fun i hi ↦ by omega⟩
      simp [Nat.testBit_zero]
    · have hlt : q < 2 * q + 1 := by omega
      obtain ⟨hfalse, htrue⟩ := ih q hlt
      have hpos : 0 < q ^^^ (q + 1) := xor_succ_pos q
      have hlog : lowestZeroBit (2 * q + 1) = lowestZeroBit q + 1 := by
        unfold lowestZeroBit
        rw [show 2 * q + 1 + 1 = 2 * q + 2 by omega, xor_succ_odd]
        have h2 : 2 * (q ^^^ (q + 1)) + 1 ≥ 2 := by omega
        rw [Nat.log_eq_iff (by norm_num)]
        have h1 := Nat.pow_log_le_self 2 (by omega : q ^^^ (q + 1) ≠ 0)
        have h3 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (q ^^^ (q + 1))
        constructor
        · rw [pow_succ']
          omega
        · rw [pow_succ', pow_succ']
          omega
      rw [hlog]
      refine ⟨?_, ?_⟩
      · rw [Nat.testBit_succ, show (2 * q + 1) / 2 = q by omega]
        exact hfalse
      · intro i hi
        cases i with
        | zero => simp [Nat.testBit_zero]
        | succ k =>
          rw [Nat.testBit_succ, show (2 * q + 1) / 2 = q by omega]
          exact htrue k (by omega)

/-- Schäffer's greedy 0-indexed label choice from `unionMask` and `collMask` in `O(1)` word ops. -/
def chooseGreedyLabel (unionMask collMask : ℕ) : ℕ :=
  let lo := if collMask = 0 then 0 else Nat.log 2 collMask + 1
  lo + lowestZeroBit (unionMask >>> lo)

/-- Specification of `chooseGreedyLabel`: it returns the smallest `r : ℕ` strictly above every bit
set in `collMask` and unset in `unionMask`. -/
theorem chooseGreedyLabel_spec (unionMask collMask : ℕ) :
    let r := chooseGreedyLabel unionMask collMask
    (∀ i, collMask.testBit i = true → i < r) ∧
    unionMask.testBit r = false ∧
    ∀ c < r, (∃ i, c ≤ i ∧ collMask.testBit i = true) ∨ unionMask.testBit c = true := by
  dsimp only [chooseGreedyLabel]
  set lo := if collMask = 0 then 0 else Nat.log 2 collMask + 1
  set k := lowestZeroBit (unionMask >>> lo)
  have hspec := lowestZeroBit_spec (unionMask >>> lo)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hne : collMask ≠ 0 := by
      rintro rfl; simp at hi
    have hlo : lo = Nat.log 2 collMask + 1 := by simp only [lo, hne, ↓reduceIte]
    have hle : i ≤ Nat.log 2 collMask := by
      have hpow : 2 ^ i ≤ collMask := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff] at hi
        have hdiv : 1 ≤ collMask / 2 ^ i := by
          by_contra h0
          have hzero : collMask / 2 ^ i = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
          rw [hzero] at hi
          simp at hi
        have := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ i)).mp hdiv
        simpa using this
      exact Nat.le_log_of_pow_le (by norm_num) hpow
    omega
  · have htb := hspec.1
    rw [Nat.testBit_shiftRight] at htb
    exact htb
  · intro c hc
    by_cases hcl : c < lo
    · left
      have hne : collMask ≠ 0 := by
        intro h0
        simp [lo, h0] at hcl
      have hlo : lo = Nat.log 2 collMask + 1 := by simp only [lo, hne, ↓reduceIte]
      refine ⟨Nat.log 2 collMask, by omega, ?_⟩
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have h1 := Nat.pow_log_le_self 2 hne
      have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) collMask
      have hdiv : collMask / 2 ^ Nat.log 2 collMask = 1 :=
        Nat.div_eq_of_lt_le (by simpa using h1) (by rw [pow_succ'] at h2; omega)
      simp [hdiv]
    · right
      have htb := hspec.2 (c - lo) (by omega)
      rw [Nat.testBit_shiftRight, show lo + (c - lo) = c by omega] at htb
      exact htb

/-- Binary value `∑_{c ∈ L} 2^c` encoding a finite set `L : Finset ℕ` of 0-indexed labels. -/
def maskVal (L : Finset ℕ) : ℕ :=
  ∑ c ∈ L, 2 ^ c

theorem maskVal_eq_sum (L : Finset ℕ) : maskVal L = ∑ c ∈ L, 2 ^ c := by rfl

theorem maskVal_empty : maskVal ∅ = 0 := by
  simp [maskVal]

theorem maskVal_insert_of_not_mem {L : Finset ℕ} {c : ℕ} (hc : c ∉ L) :
    maskVal (insert c L) = 2 ^ c + maskVal L := by
  simp [maskVal, Finset.sum_insert hc]

theorem sum_pow_two_range (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

theorem sum_pow_two_Ico {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, 2 ^ i = 2 ^ b - 2 ^ a := by
  have h := Finset.sum_range_add_sum_Ico (fun i ↦ 2 ^ i) hab
  rw [sum_pow_two_range a, sum_pow_two_range b] at h
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h2 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  omega

theorem maskVal_filter_lt_lt (L : Finset ℕ) (t : ℕ) :
    maskVal (L.filter (· < t)) < 2 ^ t := by
  have hsub : L.filter (· < t) ⊆ Finset.range t := by
    intro x hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  have hle : maskVal (L.filter (· < t)) ≤ ∑ i ∈ Finset.range t, 2 ^ i :=
    Finset.sum_le_sum_of_subset hsub
  rw [sum_pow_two_range] at hle
  have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  omega

theorem maskVal_split (L : Finset ℕ) (t : ℕ) :
    maskVal L = maskVal (L.filter (· < t)) + maskVal (L.filter (t ≤ ·)) := by
  unfold maskVal
  rw [← Finset.sum_filter_add_sum_filter_not L (· < t)]
  congr 1
  apply Finset.sum_congr
  · ext x; simp only [Finset.mem_filter, not_lt]
  · intro _ _; rfl

theorem pow_two_dvd_maskVal_filter_ge (L : Finset ℕ) (t : ℕ) :
    2 ^ t ∣ maskVal (L.filter (t ≤ ·)) := by
  unfold maskVal
  apply Finset.dvd_sum
  intro c hc
  exact Nat.pow_dvd_pow 2 (Finset.mem_filter.mp hc).2

/-- Bit `c` of `maskVal L` is set iff `c ∈ L`. -/
theorem maskVal_testBit_iff (L : Finset ℕ) (c : ℕ) :
    (maskVal L).testBit c = true ↔ c ∈ L := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  have hsp1 := maskVal_split L c
  have hlt := maskVal_filter_lt_lt L c
  have hge := pow_two_dvd_maskVal_filter_ge L c
  have hpos : 0 < 2 ^ c := by positivity
  obtain ⟨q, hq⟩ := hge
  have hdiv : maskVal L / 2 ^ c = q := by
    rw [hsp1, hq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
  rw [hdiv]
  have hge_split : L.filter (c ≤ ·) =
      (if c ∈ L then insert c (L.filter (c + 1 ≤ ·)) else L.filter (c + 1 ≤ ·)) := by
    ext x
    split_ifs with hcL
    · simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hxL, hcx⟩
        rcases eq_or_lt_of_le hcx with rfl | hgt
        · exact Or.inl rfl
        · exact Or.inr ⟨hxL, by omega⟩
      · rintro (rfl | ⟨hxL, hcx⟩)
        · exact ⟨hcL, le_rfl⟩
        · exact ⟨hxL, by omega⟩
    · simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxL, hcx⟩
        have hne : x ≠ c := fun h ↦ hcL (h ▸ hxL)
        exact ⟨hxL, by omega⟩
      · rintro ⟨hxL, hcx⟩
        exact ⟨hxL, by omega⟩
  have hgt_dvd : 2 ^ (c + 1) ∣ maskVal (L.filter (c + 1 ≤ ·)) :=
    pow_two_dvd_maskVal_filter_ge L (c + 1)
  obtain ⟨q', hq'⟩ := hgt_dvd
  by_cases hcL : c ∈ L
  · rw [hge_split] at hq
    simp only [hcL, ↓reduceIte] at hq
    have hnot : c ∉ L.filter (c + 1 ≤ ·) := by simp
    rw [maskVal_insert_of_not_mem hnot, hq', pow_succ] at hq
    have hqeq : q = 1 + 2 * q' := by
      have : 2 ^ c * q = 2 ^ c * (1 + 2 * q') := by linarith
      exact Nat.eq_of_mul_eq_mul_left hpos this
    simp [hcL, hqeq]
  · rw [hge_split] at hq
    simp only [hcL, ↓reduceIte] at hq
    rw [hq', pow_succ] at hq
    have hqeq : q = 2 * q' := by
      have : 2 ^ c * q = 2 ^ c * (2 * q') := by linarith
      exact Nat.eq_of_mul_eq_mul_left hpos this
    simp [hcL, hqeq]

/-- High-bit monotonicity: `maskVal A ≤ maskVal B` implies
`maskVal (A.filter (t ≤ ·)) ≤ maskVal (B.filter (t ≤ ·))` for every threshold `t`. -/
theorem maskVal_filter_ge_mono {A B : Finset ℕ} (h : maskVal A ≤ maskVal B) (t : ℕ) :
    maskVal (A.filter (t ≤ ·)) ≤ maskVal (B.filter (t ≤ ·)) := by
  obtain ⟨qA, hqA⟩ := pow_two_dvd_maskVal_filter_ge A t
  obtain ⟨qB, hqB⟩ := pow_two_dvd_maskVal_filter_ge B t
  have hA := maskVal_split A t
  have hB := maskVal_split B t
  have hltB := maskVal_filter_lt_lt B t
  rw [hqA, hqB]
  by_contra hlt
  push Not at hlt
  have hq : qB + 1 ≤ qA := by
    have hpos : 0 < 2 ^ t := by positivity
    nlinarith
  have : maskVal B < maskVal A := by
    rw [hA, hB, hqA, hqB]
    nlinarith
  omega

/-- If `maskVal B < maskVal A`, there exists a largest element `m ∈ A \ B` above which `A` and `B`
agree. -/
theorem exists_max_diff_of_maskVal_lt {A B : Finset ℕ} (h : maskVal B < maskVal A) :
    ∃ m ∈ A, m ∉ B ∧ ∀ c, m < c → (c ∈ A ↔ c ∈ B) := by
  let D := (A \ B) ∪ (B \ A)
  have hDne : D.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hAB : A = B := by
      ext x
      have hx : x ∉ D := hemp ▸ Finset.notMem_empty x
      simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hx
      exact ⟨hx.1, hx.2⟩
    subst hAB
    omega
  let m := D.max' hDne
  have hmD : m ∈ D := Finset.max'_mem D hDne
  have hagree : ∀ c, m < c → (c ∈ A ↔ c ∈ B) := by
    intro c hc
    have hcnot : c ∉ D := fun hmem ↦ by
      have := Finset.le_max' D c hmem
      omega
    simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hcnot
    exact ⟨hcnot.1, hcnot.2⟩
  have hA_gt_eq : A.filter (m + 1 ≤ ·) = B.filter (m + 1 ≤ ·) := by
    ext c
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hcA, hle⟩ ↦ ⟨(hagree c (by omega)).mp hcA, hle⟩,
      fun ⟨hcB, hle⟩ ↦ ⟨(hagree c (by omega)).mpr hcB, hle⟩⟩
  rcases Finset.mem_union.mp hmD with hmAB | hmBA
  · exact ⟨m, (Finset.mem_sdiff.mp hmAB).1, (Finset.mem_sdiff.mp hmAB).2, hagree⟩
  · exfalso
    have hmB : m ∈ B := (Finset.mem_sdiff.mp hmBA).1
    have hmA : m ∉ A := (Finset.mem_sdiff.mp hmBA).2
    have hA_le : maskVal A = maskVal (A.filter (· < m)) + maskVal (A.filter (m + 1 ≤ ·)) := by
      rw [maskVal_split A m]
      congr 1
      apply Finset.sum_congr
      · ext x; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxA, hle⟩; exact ⟨hxA, by have : x ≠ m := fun h ↦ hmA (h ▸ hxA); omega⟩
        · rintro ⟨hxA, hle⟩; exact ⟨hxA, by omega⟩
      · intro _ _; rfl
    have hB_ge : 2 ^ m + maskVal (B.filter (m + 1 ≤ ·)) ≤ maskVal B := by
      have hsub : insert m (B.filter (m + 1 ≤ ·)) ⊆ B := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hmB
        · exact (Finset.mem_filter.mp hx').1
      have hnot : m ∉ B.filter (m + 1 ≤ ·) := by simp
      have := Finset.sum_le_sum_of_subset (f := fun i ↦ 2 ^ i) hsub
      rw [Finset.sum_insert hnot] at this
      exact this
    have hlt := maskVal_filter_lt_lt A m
    rw [hA_gt_eq] at hA_le
    omega

/-- **Schäffer's binary-sum optimality step**: if each child's greedy visible label set `L j` has
binary value at most `L' j`, then the greedy label choice `r` at the parent produces a visible set
`L` whose binary value is at most that of any valid parent choice `r'`. -/
theorem schaeffer_step_le {ι : Type*} (I : Finset ι)
    (L L' : ι → Finset ℕ) (r r' : ℕ)
    (hIH : ∀ j ∈ I, maskVal (L j) ≤ maskVal (L' j))
    (hr_coll : ∀ j₁ ∈ I, ∀ j₂ ∈ I, j₁ ≠ j₂ → ∀ a ∈ L j₁, a ∈ L j₂ → a < r)
    (hr_fresh : ∀ j ∈ I, r ∉ L j)
    (hr_min : ∀ c < r, (∃ j₁ ∈ I, ∃ j₂ ∈ I, j₁ ≠ j₂ ∧ ∃ a, c ≤ a ∧ a ∈ L j₁ ∧ a ∈ L j₂) ∨
      ∃ j ∈ I, c ∈ L j)
    (hr'_coll : ∀ j₁ ∈ I, ∀ j₂ ∈ I, j₁ ≠ j₂ → ∀ a ∈ L' j₁, a ∈ L' j₂ → a < r')
    (hr'_fresh : ∀ j ∈ I, r' ∉ L' j) :
    maskVal (insert r ((I.biUnion L).filter (r < ·))) ≤
      maskVal (insert r' ((I.biUnion L').filter (r' < ·))) := by
  classical
  set S := insert r ((I.biUnion L).filter (r < ·))
  set S' := insert r' ((I.biUnion L').filter (r' < ·))
  -- Key consequence of IH: for every threshold `t`, the sum of high-bit values satisfies LHS ≤ RHS.
  have hsum : ∀ t : ℕ, ∑ j ∈ I, maskVal ((L j).filter (t ≤ ·)) ≤
      ∑ j ∈ I, maskVal ((L' j).filter (t ≤ ·)) := fun t ↦
    Finset.sum_le_sum fun j hj ↦ maskVal_filter_ge_mono (hIH j hj) t
  -- Helper: when `t ≥ r`, the sets `(L j).filter (t ≤ ·)` are pairwise disjoint, so their sum
  -- equals `maskVal ((I.biUnion L).filter (t ≤ ·))`.
  have hsum_disj : ∀ (F : ι → Finset ℕ) (t r0 : ℕ),
      (∀ j₁ ∈ I, ∀ j₂ ∈ I, j₁ ≠ j₂ → ∀ a ∈ F j₁, a ∈ F j₂ → a < r0) →
      r0 ≤ t →
      ∑ j ∈ I, maskVal ((F j).filter (t ≤ ·)) = maskVal ((I.biUnion F).filter (t ≤ ·)) := by
    intro F t r0 hcoll hrt
    have hpw : (I : Set ι).PairwiseDisjoint (fun j ↦ (F j).filter (t ≤ ·)) := by
      intro j₁ hj₁ j₂ hj₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have h1 := Finset.mem_filter.mp ha1
      have h2 := Finset.mem_filter.mp ha2
      have hlt := hcoll j₁ hj₁ j₂ hj₂ hne a h1.1 h2.1
      omega
    have hbi : (I.biUnion F).filter (t ≤ ·) = I.biUnion (fun j ↦ (F j).filter (t ≤ ·)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨j, hj, ha⟩, hle⟩; exact ⟨j, hj, ha, hle⟩
      · rintro ⟨j, hj, ha, hle⟩; exact ⟨⟨j, hj, ha⟩, hle⟩
    rw [hbi]
    unfold maskVal
    exact (Finset.sum_biUnion hpw).symm
  -- Helper: for any `t > r`, `(I.biUnion L).filter (t ≤ ·) = S.filter (t ≤ ·)` (and `S'`).
  have hbi_eq_S : ∀ t, r < t → (I.biUnion L).filter (t ≤ ·) = S.filter (t ≤ ·) := by
    intro t ht
    ext a
    simp only [S, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨ha, hle⟩; exact ⟨Or.inr ⟨ha, by omega⟩, hle⟩
    · rintro ⟨rfl | ⟨ha, _⟩, hle⟩
      · omega
      · exact ⟨ha, hle⟩
  have hbi_eq_S' : ∀ t, r' < t → (I.biUnion L').filter (t ≤ ·) = S'.filter (t ≤ ·) := by
    intro t ht
    ext a
    simp only [S', Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨ha, hle⟩; exact ⟨Or.inr ⟨ha, by omega⟩, hle⟩
    · rintro ⟨rfl | ⟨ha, _⟩, hle⟩
      · omega
      · exact ⟨ha, hle⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hmS, hmS', hagree⟩ := exists_max_diff_of_maskVal_lt hlt
  have hmr : r ≤ m := by
    rcases Finset.mem_insert.mp hmS with rfl | hm'
    · exact le_rfl
    · exact le_of_lt (Finset.mem_filter.mp hm').2
  -- Helper: if `t > m` and `t > r` and `t ≥ r'`, we cannot have `t ∈ S` and `t ∉ I.biUnion L'`.
  have hno_r'_gt : ¬ (m < r') := by
    intro hmr'
    have hr'S' : r' ∈ S' := Finset.mem_insert_self _ _
    have hr'S : r' ∈ S := (hagree r' hmr').mpr hr'S'
    have hr'_bi : r' ∈ I.biUnion L := by
      rcases Finset.mem_insert.mp hr'S with heq | h'
      · omega
      · exact (Finset.mem_filter.mp h').1
    have hL : ∑ j ∈ I, maskVal ((L j).filter (r' ≤ ·)) =
        2 ^ r' + maskVal (S.filter (r' + 1 ≤ ·)) := by
      rw [hsum_disj L r' r hr_coll (by omega), hbi_eq_S r' (by omega)]
      have heq : S.filter (r' ≤ ·) = insert r' (S.filter (r' + 1 ≤ ·)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨ha, hle⟩
          rcases eq_or_lt_of_le hle with rfl | hgt
          · exact Or.inl rfl
          · exact Or.inr ⟨ha, by omega⟩
        · rintro (rfl | ⟨ha, hle⟩)
          · exact ⟨hr'S, le_rfl⟩
          · exact ⟨ha, by omega⟩
      rw [heq, maskVal_insert_of_not_mem (by simp)]
    have hR : ∑ j ∈ I, maskVal ((L' j).filter (r' ≤ ·)) =
        maskVal (S'.filter (r' + 1 ≤ ·)) := by
      rw [hsum_disj L' r' r' hr'_coll le_rfl, ← hbi_eq_S' (r' + 1) (by omega)]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨j, hj, ha⟩, hle⟩
        have hne : a ≠ r' := fun h ↦ hr'_fresh j hj (h ▸ ha)
        exact ⟨⟨j, hj, ha⟩, by omega⟩
      · rintro ⟨h, hle⟩
        exact ⟨h, by omega⟩
    have hgt_eq : S.filter (r' + 1 ≤ ·) = S'.filter (r' + 1 ≤ ·) := by
      ext a; simp only [Finset.mem_filter]
      exact ⟨fun ⟨ha, hle⟩ ↦ ⟨(hagree a (by omega)).mp ha, hle⟩,
        fun ⟨ha, hle⟩ ↦ ⟨(hagree a (by omega)).mpr ha, hle⟩⟩
    have hle := hsum r'
    rw [hL, hR, hgt_eq] at hle
    have : 0 < 2 ^ r' := by positivity
    omega
  have hr'_ne_m : r' ≠ m := fun h ↦ hmS' (h ▸ Finset.mem_insert_self _ _)
  have hr'_lt_m : r' < m := by omega
  -- Case 1: `r < m`. Contradict `hsum m`.
  rcases eq_or_lt_of_le hmr with rfl | hrm
  · -- Case 2: `m = r` and `r' < r`.
    -- Both `L` and `L'` agree above `r`, and neither contains `r`.
    have hhi_eq : ∑ j ∈ I, maskVal ((L j).filter (r ≤ ·)) =
        ∑ j ∈ I, maskVal ((L' j).filter (r ≤ ·)) := by
      have hL_r : (I.biUnion L).filter (r ≤ ·) = S.filter (r + 1 ≤ ·) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_biUnion, S, Finset.mem_insert]
        constructor
        · rintro ⟨⟨j, hj, ha⟩, hle⟩
          have hne : a ≠ r := fun h ↦ hr_fresh j hj (h ▸ ha)
          exact ⟨Or.inr ⟨⟨j, hj, ha⟩, by omega⟩, by omega⟩
        · rintro ⟨rfl | ⟨h, _⟩, hle⟩
          · omega
          · exact ⟨h, by omega⟩
      have hR_r : (I.biUnion L').filter (r ≤ ·) = S'.filter (r + 1 ≤ ·) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_biUnion, S', Finset.mem_insert]
        constructor
        · rintro ⟨⟨j, hj, ha⟩, hle⟩
          have hne : a ≠ r := by
            rintro rfl
            exact hmS' (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hj, ha⟩, hr'_lt_m⟩))
          exact ⟨Or.inr ⟨⟨j, hj, ha⟩, by omega⟩, by omega⟩
        · rintro ⟨rfl | ⟨h, _⟩, hle⟩
          · omega
          · exact ⟨h, by omega⟩
      have hgt_eq : S.filter (r + 1 ≤ ·) = S'.filter (r + 1 ≤ ·) := by
        ext a; simp only [Finset.mem_filter]
        exact ⟨fun ⟨ha, hle⟩ ↦ ⟨(hagree a (by omega)).mp ha, hle⟩,
          fun ⟨ha, hle⟩ ↦ ⟨(hagree a (by omega)).mpr ha, hle⟩⟩
      rw [hsum_disj L r r hr_coll le_rfl, hsum_disj L' r r' hr'_coll (by omega),
        hL_r, hR_r, hgt_eq]
    -- Split on whether any collision occurs in `[r', r)`.
    by_cases hcoll_ex : ∃ j₁ ∈ I, ∃ j₂ ∈ I, j₁ ≠ j₂ ∧ ∃ a, r' ≤ a ∧ a ∈ L j₁ ∧ a ∈ L j₂
    · -- Let `aStar` be the maximum collision in `[r', r)`.
      let C := (Finset.Ico r' r).filter fun a ↦
        ∃ j₁ ∈ I, ∃ j₂ ∈ I, j₁ ≠ j₂ ∧ a ∈ L j₁ ∧ a ∈ L j₂
      have hCne : C.Nonempty := by
        obtain ⟨j₁, hj₁, j₂, hj₂, hne, a, har', ha1, ha2⟩ := hcoll_ex
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
          ⟨har', hr_coll j₁ hj₁ j₂ hj₂ hne a ha1 ha2⟩, j₁, hj₁, j₂, hj₂, hne, ha1, ha2⟩⟩
      let aStar := C.max' hCne
      have haStar_mem := Finset.mem_filter.mp (Finset.max'_mem C hCne)
      have haStar_ge : r' ≤ aStar := (Finset.mem_Ico.mp haStar_mem.1).1
      have haStar_lt : aStar < r := (Finset.mem_Ico.mp haStar_mem.1).2
      obtain ⟨j₁, hj₁, j₂, hj₂, hjne, ha1, ha2⟩ := haStar_mem.2
      -- Every `c ∈ (aStar, r)` has no collision `≥ c`, hence appears in some `L j`.
      have hcov : ∀ c ∈ Finset.Ico (aStar + 1) r, ∃ j ∈ I, c ∈ L j := by
        intro c hc
        have hcr : c < r := (Finset.mem_Ico.mp hc).2
        have hca : aStar < c := by have := (Finset.mem_Ico.mp hc).1; omega
        rcases hr_min c hcr with ⟨k₁, hk₁, k₂, hk₂, hkne, a, hca_le, ha_k1, ha_k2⟩ | hex
        · exfalso
          have har : a < r := hr_coll k₁ hk₁ k₂ hk₂ hkne a ha_k1 ha_k2
          have haC : a ∈ C := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by omega, har⟩, k₁, hk₁, k₂, hk₂, hkne, ha_k1, ha_k2⟩
          have := Finset.le_max' C a haC
          omega
        · exact hex
      -- Lower bound LHS in `[aStar, r)`: `≥ 2 * 2^aStar + ∑_{c ∈ Ico (aStar+1) r} 2^c = 2^r`.
      have hsplit_L : ∀ j ∈ I, maskVal ((L j).filter (aStar ≤ ·)) =
          maskVal ((L j).filter (fun c ↦ aStar ≤ c ∧ c < r)) +
          maskVal ((L j).filter (r ≤ ·)) := by
        intro j _
        unfold maskVal
        rw [← Finset.sum_filter_add_sum_filter_not ((L j).filter (aStar ≤ ·)) (· < r)]
        congr 1
        · apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter]; tauto) (fun _ _ ↦ rfl)
        · apply Finset.sum_congr (by
            ext x; simp only [Finset.mem_filter, not_lt]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by omega⟩, h2⟩⟩)
            (fun _ _ ↦ rfl)
      have hsplit_R : ∀ j ∈ I, maskVal ((L' j).filter (aStar ≤ ·)) =
          maskVal ((L' j).filter (fun c ↦ aStar ≤ c ∧ c < r)) +
          maskVal ((L' j).filter (r ≤ ·)) := by
        intro j _
        unfold maskVal
        rw [← Finset.sum_filter_add_sum_filter_not ((L' j).filter (aStar ≤ ·)) (· < r)]
        congr 1
        · apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter]; tauto) (fun _ _ ↦ rfl)
        · apply Finset.sum_congr (by
            ext x; simp only [Finset.mem_filter, not_lt]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by omega⟩, h2⟩⟩)
            (fun _ _ ↦ rfl)
      -- Count occurrences of each `c ∈ [aStar, r)` across `L j`.
      have hLHS_mid : 2 ^ r ≤
          ∑ j ∈ I, maskVal ((L j).filter (fun c ↦ aStar ≤ c ∧ c < r)) := by
        have hswap : ∑ j ∈ I, maskVal ((L j).filter (fun c ↦ aStar ≤ c ∧ c < r)) =
            ∑ c ∈ Finset.Ico aStar r, (I.filter fun j ↦ c ∈ L j).card * 2 ^ c := by
          unfold maskVal
          trans ∑ j ∈ I, ∑ c ∈ Finset.Ico aStar r, if c ∈ L j then 2 ^ c else 0
          · apply Finset.sum_congr rfl
            intro j _
            rw [← Finset.sum_filter]
            apply Finset.sum_congr
            · ext c; simp only [Finset.mem_filter, Finset.mem_Ico]; tauto
            · intro _ _; rfl
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro c _
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        rw [hswap]
        have hIco : Finset.Ico aStar r = insert aStar (Finset.Ico (aStar + 1) r) := by
          ext c; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        have hcard_aStar : 2 ≤ (I.filter fun j ↦ aStar ∈ L j).card := by
          have hsub : ({j₁, j₂} : Finset ι) ⊆ I.filter (fun j ↦ aStar ∈ L j) := by
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact Finset.mem_filter.mpr ⟨hj₁, ha1⟩
            · rw [Finset.mem_singleton.mp hj']
              exact Finset.mem_filter.mpr ⟨hj₂, ha2⟩
          have := Finset.card_le_card hsub
          rwa [Finset.card_pair hjne] at this
        have hterm_a : 2 * 2 ^ aStar ≤ (I.filter fun j ↦ aStar ∈ L j).card * 2 ^ aStar :=
          Nat.mul_le_mul_right _ hcard_aStar
        have hrest : ∑ c ∈ Finset.Ico (aStar + 1) r, 2 ^ c ≤
            ∑ c ∈ Finset.Ico (aStar + 1) r, (I.filter fun j ↦ c ∈ L j).card * 2 ^ c := by
          apply Finset.sum_le_sum
          intro c hc
          obtain ⟨j, hj, hcj⟩ := hcov c hc
          have hpos : 1 ≤ (I.filter fun j ↦ c ∈ L j).card :=
            Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hcj⟩⟩
          calc 2 ^ c = 1 * 2 ^ c := (one_mul _).symm
            _ ≤ (I.filter fun j ↦ c ∈ L j).card * 2 ^ c := Nat.mul_le_mul_right _ hpos
        rw [sum_pow_two_Ico (by omega)] at hrest
        have hpow_le : 2 ^ (aStar + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ'] at hpow_le hrest
        omega
      -- Upper bound RHS in `[aStar, r)`: pairwise disjoint, so `≤ 2^r - 2^aStar`.
      have hRHS_mid : ∑ j ∈ I, maskVal ((L' j).filter (fun c ↦ aStar ≤ c ∧ c < r)) ≤
          2 ^ r - 2 ^ aStar := by
        have hpw : (I : Set ι).PairwiseDisjoint
            (fun j ↦ (L' j).filter (fun c ↦ aStar ≤ c ∧ c < r)) := by
          intro k₁ hk₁ k₂ hk₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro a ha1' ha2'
          have hlt' := hr'_coll k₁ hk₁ k₂ hk₂ hne a
            (Finset.mem_filter.mp ha1').1 (Finset.mem_filter.mp ha2').1
          have := (Finset.mem_filter.mp ha1').2.1
          omega
        unfold maskVal
        rw [← Finset.sum_biUnion hpw]
        have hsub : I.biUnion (fun j ↦ (L' j).filter (fun c ↦ aStar ≤ c ∧ c < r)) ⊆
            Finset.Ico aStar r := by
          intro c hc
          obtain ⟨_, _, hc'⟩ := Finset.mem_biUnion.mp hc
          exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hc').2
        exact (Finset.sum_le_sum_of_subset hsub).trans (le_of_eq (sum_pow_two_Ico (by omega)))
      have hle := hsum aStar
      rw [Finset.sum_congr rfl hsplit_L, Finset.sum_congr rfl hsplit_R,
        Finset.sum_add_distrib, Finset.sum_add_distrib, hhi_eq] at hle
      have hpos : 0 < 2 ^ aStar := by positivity
      have hpow_le : 2 ^ aStar ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · -- No collision in `[r', r)`. Every `c ∈ [r', r)` appears in some `L j`.
      have hcov : ∀ c ∈ Finset.Ico r' r, ∃ j ∈ I, c ∈ L j := by
        intro c hc
        have hcr : c < r := (Finset.mem_Ico.mp hc).2
        have hcr' : r' ≤ c := (Finset.mem_Ico.mp hc).1
        rcases hr_min c hcr with ⟨k₁, hk₁, k₂, hk₂, hkne, a, hca, ha1, ha2⟩ | hex
        · exact absurd ⟨k₁, hk₁, k₂, hk₂, hkne, a, by omega, ha1, ha2⟩ hcoll_ex
        · exact hex
      have hsplit_L : ∀ j ∈ I, maskVal ((L j).filter (r' ≤ ·)) =
          maskVal ((L j).filter (fun c ↦ r' ≤ c ∧ c < r)) +
          maskVal ((L j).filter (r ≤ ·)) := by
        intro j _
        unfold maskVal
        rw [← Finset.sum_filter_add_sum_filter_not ((L j).filter (r' ≤ ·)) (· < r)]
        congr 1
        · apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter]; tauto) (fun _ _ ↦ rfl)
        · apply Finset.sum_congr (by
            ext x; simp only [Finset.mem_filter, not_lt]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by omega⟩, h2⟩⟩)
            (fun _ _ ↦ rfl)
      have hsplit_R : ∀ j ∈ I, maskVal ((L' j).filter (r' ≤ ·)) =
          maskVal ((L' j).filter (fun c ↦ r' ≤ c ∧ c < r)) +
          maskVal ((L' j).filter (r ≤ ·)) := by
        intro j _
        unfold maskVal
        rw [← Finset.sum_filter_add_sum_filter_not ((L' j).filter (r' ≤ ·)) (· < r)]
        congr 1
        · apply Finset.sum_congr (by ext x; simp only [Finset.mem_filter]; tauto) (fun _ _ ↦ rfl)
        · apply Finset.sum_congr (by
            ext x; simp only [Finset.mem_filter, not_lt]
            exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by omega⟩, h2⟩⟩)
            (fun _ _ ↦ rfl)
      have hLHS_mid : 2 ^ r - 2 ^ r' ≤
          ∑ j ∈ I, maskVal ((L j).filter (fun c ↦ r' ≤ c ∧ c < r)) := by
        have hswap : ∑ j ∈ I, maskVal ((L j).filter (fun c ↦ r' ≤ c ∧ c < r)) =
            ∑ c ∈ Finset.Ico r' r, (I.filter fun j ↦ c ∈ L j).card * 2 ^ c := by
          unfold maskVal
          trans ∑ j ∈ I, ∑ c ∈ Finset.Ico r' r, if c ∈ L j then 2 ^ c else 0
          · apply Finset.sum_congr rfl
            intro j _
            rw [← Finset.sum_filter]
            apply Finset.sum_congr
            · ext c; simp only [Finset.mem_filter, Finset.mem_Ico]; tauto
            · intro _ _; rfl
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro c _
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        rw [hswap, ← sum_pow_two_Ico (by omega)]
        apply Finset.sum_le_sum
        intro c hc
        obtain ⟨j, hj, hcj⟩ := hcov c hc
        have hpos : 1 ≤ (I.filter fun j ↦ c ∈ L j).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hcj⟩⟩
        calc 2 ^ c = 1 * 2 ^ c := (one_mul _).symm
          _ ≤ (I.filter fun j ↦ c ∈ L j).card * 2 ^ c := Nat.mul_le_mul_right _ hpos
      have hRHS_mid : ∑ j ∈ I, maskVal ((L' j).filter (fun c ↦ r' ≤ c ∧ c < r)) ≤
          2 ^ r - 2 ^ (r' + 1) := by
        have hpw : (I : Set ι).PairwiseDisjoint
            (fun j ↦ (L' j).filter (fun c ↦ r' ≤ c ∧ c < r)) := by
          intro k₁ hk₁ k₂ hk₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro a ha1' ha2'
          have hlt' := hr'_coll k₁ hk₁ k₂ hk₂ hne a
            (Finset.mem_filter.mp ha1').1 (Finset.mem_filter.mp ha2').1
          have := (Finset.mem_filter.mp ha1').2.1
          omega
        unfold maskVal
        rw [← Finset.sum_biUnion hpw]
        have hsub : I.biUnion (fun j ↦ (L' j).filter (fun c ↦ r' ≤ c ∧ c < r)) ⊆
            Finset.Ico (r' + 1) r := by
          intro c hc
          obtain ⟨j, hj, hc'⟩ := Finset.mem_biUnion.mp hc
          have ⟨hcL', hge, hlt'⟩ := Finset.mem_filter.mp hc'
          have hne : c ≠ r' := fun h ↦ hr'_fresh j hj (h ▸ hcL')
          exact Finset.mem_Ico.mpr ⟨by omega, hlt'⟩
        exact (Finset.sum_le_sum_of_subset hsub).trans (le_of_eq (sum_pow_two_Ico (by omega)))
      have hle := hsum r'
      rw [Finset.sum_congr rfl hsplit_L, Finset.sum_congr rfl hsplit_R,
        Finset.sum_add_distrib, Finset.sum_add_distrib, hhi_eq] at hle
      have hpos : 0 < 2 ^ r' := by positivity
      have hpow_le : 2 ^ (r' + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ'] at hpow_le hRHS_mid
      omega
  · -- Case 1: `r < m` and `r' < m`. Contradict `hsum m`.
    have hL : ∑ j ∈ I, maskVal ((L j).filter (m ≤ ·)) =
        2 ^ m + maskVal (S.filter (m + 1 ≤ ·)) := by
      rw [hsum_disj L m r hr_coll (by omega), hbi_eq_S m hrm]
      have heq : S.filter (m ≤ ·) = insert m (S.filter (m + 1 ≤ ·)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨ha, hle⟩
          rcases eq_or_lt_of_le hle with rfl | hgt
          · exact Or.inl rfl
          · exact Or.inr ⟨ha, by omega⟩
        · rintro (rfl | ⟨ha, hle⟩)
          · exact ⟨hmS, le_rfl⟩
          · exact ⟨ha, by omega⟩
      rw [heq, maskVal_insert_of_not_mem (by simp)]
    have hR : ∑ j ∈ I, maskVal ((L' j).filter (m ≤ ·)) =
        maskVal (S'.filter (m + 1 ≤ ·)) := by
      rw [hsum_disj L' m r' hr'_coll (by omega), hbi_eq_S' m hr'_lt_m]
      congr 1
      ext a; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ha, hle⟩
        have hne : a ≠ m := fun h ↦ hmS' (h ▸ ha)
        exact ⟨ha, by omega⟩
      · rintro ⟨ha, hle⟩
        exact ⟨ha, by omega⟩
    have hgt_eq : S.filter (m + 1 ≤ ·) = S'.filter (m + 1 ≤ ·) := by
      ext a; simp only [Finset.mem_filter]
      exact ⟨fun ⟨ha, hle⟩ ↦ ⟨(hagree a (by omega)).mp ha, hle⟩,
        fun ⟨ha, hle⟩ ↦ ⟨(hagree a (by omega)).mpr ha, hle⟩⟩
    have hle := hsum m
    rw [hL, hR, hgt_eq] at hle
    have : 0 < 2 ^ m := by positivity
    omega

end BitwiseAndSchaeffer

/-! ### Section 2: Spanning Rooted Tree Representation -/

section SpanningRootedTree

variable {V : Type*}

/-- A rooted rose tree `R : SearchTree V` is a spanning rooted-tree representation of `T[S]` when
its vertex set is `S` without duplicates and every parent-child edge of `R` is an edge of `T`. -/
def IsSpanningRootedTree [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (R : SearchTree V) : Prop :=
  R.verts = S ∧ R.NodupVerts ∧ ∀ u v, R.HasParentChild u v → T.Adj u v

theorem isSpanningRootedTree_iff [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {R : SearchTree V} :
    IsSpanningRootedTree T S R ↔
      R.verts = S ∧ R.NodupVerts ∧ ∀ u v, R.HasParentChild u v → T.Adj u v := by
  rfl

/-- Every vertex in a spanning rooted tree `R` has a walk in `T[R.verts]` to `R.root`. -/
theorem IsSpanningRootedTree.isSubtreeSet [DecidableEq V] {T : SimpleGraph V} {S : Finset V}
    {R : SearchTree V} (hR : IsSpanningRootedTree T S R) : IsSubtreeSet T S := by
  obtain ⟨rfl, hnd, hadj⟩ := isSpanningRootedTree_iff.mp hR
  refine isSubtreeSet_iff.mpr ⟨⟨R.root, R.root_mem_verts⟩, ?_⟩
  have hreach : ∀ (D : SearchTree V), D.NodupVerts → (∀ u v, D.HasParentChild u v → T.Adj u v) →
      ∀ x (hx : x ∈ D.verts),
        (T.induce (D.verts : Set V)).Reachable ⟨x, hx⟩ ⟨D.root, D.root_mem_verts⟩ := by
    intro D
    induction D using SearchTree.ind with
    | h q cs ih =>
      intro hDnd hD x hx
      obtain ⟨hqnot, hcs_nd, _⟩ := SearchTree.nodupVerts_node_iff.mp hDnd
      rcases SearchTree.mem_verts_node_iff.mp hx with rfl | ⟨c, hc, hxc⟩
      · exact SimpleGraph.Reachable.refl _
      · have hch_adj : ∀ u v, c.HasParentChild u v → T.Adj u v := fun u v huv ↦
          hD u v (SearchTree.HasParentChild.child hc huv)
        have hr_c := ih c hc (hcs_nd c hc) hch_adj x hxc
        let f : T.induce (c.verts : Set V) →g T.induce ((SearchTree.node q cs).verts : Set V) :=
          ⟨fun y ↦ ⟨y.1, SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨c, hc, y.2⟩)⟩, fun h ↦ h⟩
        have hr1 : (T.induce ((SearchTree.node q cs).verts : Set V)).Reachable
            ⟨x, hx⟩ ⟨c.root, SearchTree.mem_verts_node_iff.mpr
              (Or.inr ⟨c, hc, c.root_mem_verts⟩)⟩ := hr_c.map f
        have hqne : q ≠ c.root := fun h ↦
          hqnot (SearchTree.mem_vertsList_iff.mpr ⟨c, hc, h ▸ c.root_mem_verts⟩)
        have hqc : T.Adj q c.root :=
          hD q c.root (SearchTree.HasParentChild.direct hc hqne)
        exact hr1.trans (SimpleGraph.Adj.reachable hqc.symm)
  let : Nonempty (R.verts : Set V) := ⟨⟨R.root, R.root_mem_verts⟩⟩
  exact ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ (hreach R hnd hadj x hx).trans (hreach R hnd hadj y hy).symm⟩

/-- Structural decomposition of a spanning rooted tree `R = .node v cs` of `T[S]`. -/
theorem IsSpanningRootedTree.node_spec [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {v : V} {cs : List (SearchTree V)}
    (hR : IsSpanningRootedTree T S (.node v cs)) :
    v ∈ S ∧
    (∀ c ∈ cs, T.Adj v c.root ∧ c.verts ∈ compSets T (S.erase v) ∧
      IsSpanningRootedTree T c.verts c) ∧
    (cs.map SearchTree.verts).Nodup ∧
    (∀ K ∈ compSets T (S.erase v), ∃ c ∈ cs, c.verts = K) := by
  obtain ⟨hverts, hnd, hadj⟩ := isSpanningRootedTree_iff.mp hR
  have hS : IsSubtreeSet T S := hR.isSubtreeSet
  have hvS : v ∈ S := hverts ▸ SearchTree.root_mem_verts _
  obtain ⟨hvnot, hcs_nd, hpair_disj⟩ := SearchTree.nodupVerts_node_iff.mp hnd
  have hcs_span : ∀ c ∈ cs, IsSpanningRootedTree T c.verts c := fun c hc ↦
    isSpanningRootedTree_iff.mpr ⟨rfl, hcs_nd c hc, fun u w huw ↦
      hadj u w (SearchTree.HasParentChild.child hc huw)⟩
  have hcs_adj : ∀ c ∈ cs, T.Adj v c.root := fun c hc ↦
    hadj v c.root (SearchTree.HasParentChild.direct hc fun h ↦
      hvnot (SearchTree.mem_vertsList_iff.mpr ⟨c, hc, h ▸ c.root_mem_verts⟩))
  have hcs_comp : ∀ c ∈ cs, c.verts ∈ compSets T (S.erase v) := by
    intro c hc
    have hc_sub : c.verts ⊆ S.erase v := by
      intro x hx
      have hxS : x ∈ S := hverts ▸ SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨c, hc, hx⟩)
      have hxv : x ≠ v := fun h ↦ hvnot (SearchTree.mem_vertsList_iff.mpr ⟨c, hc, h ▸ hx⟩)
      exact Finset.mem_erase.mpr ⟨hxv, hxS⟩
    have hc_tree : IsSubtreeSet T c.verts := (hcs_span c hc).isSubtreeSet
    have hrootE : c.root ∈ S.erase v := hc_sub c.root_mem_verts
    have hEq : c.verts = compOf T (S.erase v) c.root := by
      apply Finset.Subset.antisymm
      · exact (existsUnique_compSets_superset hc_tree hc_sub).exists.elim fun K hK ↦ by
          have hKeq := compOf_eq_of_mem_compSets hK.1 (hK.2 c.root_mem_verts)
          exact hKeq ▸ hK.2
      · intro x hx
        have hxE : x ∈ S.erase v := compOf_subset c.root hx
        have hxS : x ∈ S := Finset.mem_of_mem_erase hxE
        have hxv : x ≠ v := (Finset.mem_erase.mp hxE).1
        rw [← hverts] at hxS
        rcases SearchTree.mem_verts_node_iff.mp hxS with rfl | ⟨d, hd, hxd⟩
        · exact absurd rfl hxv
        · by_cases hdc : d = c
          · exact hdc ▸ hxd
          · exfalso
            -- `c.root` and `d.root` are both adjacent to `v`, yet connected in `S.erase v` via `x`.
            have hnotv1 : v ∉ treePathVerts T hT c.root x :=
              (mem_compOf_erase_iff_not_mem_path hT hS hrootE hxE).mp hx
            have hd_sub : d.verts ⊆ S.erase v := by
              intro y hy
              exact Finset.mem_erase.mpr
                ⟨fun h ↦ hvnot (SearchTree.mem_vertsList_iff.mpr ⟨d, hd, h ▸ hy⟩),
                  hverts ▸ SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨d, hd, hy⟩)⟩
            have hd_tree := (hcs_span d hd).isSubtreeSet
            have hnotv2 : v ∉ treePathVerts T hT x d.root := fun hvP ↦
              (Finset.mem_erase.mp (hd_sub
                (treePathVerts_subset_of_isSubtreeSet hT hd_tree hxd d.root_mem_verts hvP))).1 rfl
            have hnotv3 : v ∉ treePathVerts T hT c.root d.root := fun hvP ↦ by
              rcases Finset.mem_union.mp (treePathVerts_subset_union hT c.root x d.root hvP) with
                h1 | h2
              · exact hnotv1 h1
              · exact hnotv2 h2
            -- Yet `c.root - v - d.root` is a path in `T` (as `c.root ≠ d.root`)!
            have hcr_ne_dr : c.root ≠ d.root := by
              have hdisj : Disjoint c.verts d.verts := by
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
                rcases lt_trichotomy i j with hlt | rfl | hgt
                · exact List.pairwise_iff_getElem.mp hpair_disj i j hi hj hlt
                · exact absurd rfl hdc
                · exact (List.pairwise_iff_getElem.mp hpair_disj j i hj hi hgt).symm
              exact fun heq ↦
                Finset.disjoint_left.mp hdisj c.root_mem_verts (heq ▸ d.root_mem_verts)
            let hw : T.Walk c.root d.root :=
              Walk.cons (hcs_adj c hc).symm (Walk.cons (hcs_adj d hd) Walk.nil)
            have hpath : hw.IsPath := by
              rw [Walk.isPath_def]
              simp only [hw, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
                List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
              exact ⟨⟨(hcs_adj c hc).ne.symm, hcr_ne_dr⟩, (hcs_adj d hd).ne, not_false⟩
            have hup := hT.uniquePath_eq_of_isPath hpath
            have hv_in : v ∈ treePathVerts T hT c.root d.root := by
              rw [mem_treePathVerts_iff hT, ← hup]
              simp [hw]
            exact hnotv3 hv_in
    rw [hEq]
    exact mem_compSets_iff.mpr ⟨c.root, hrootE, rfl⟩
  refine ⟨hvS, fun c hc ↦ ⟨hcs_adj c hc, hcs_comp c hc, hcs_span c hc⟩, ?_, ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact hpair_disj.imp fun {c₁ c₂} hdisj (heq : c₁.verts = c₂.verts) ↦
      Finset.disjoint_left.mp hdisj c₁.root_mem_verts (heq ▸ c₁.root_mem_verts)
  · intro K hK
    obtain ⟨x, hxK⟩ := (isSubtreeSet_of_mem_compSets hK).nonempty
    have hxE : x ∈ S.erase v := subset_of_mem_compSets hK hxK
    have hxS : x ∈ (SearchTree.node v cs).verts := hverts.symm ▸ Finset.mem_of_mem_erase hxE
    rcases SearchTree.mem_verts_node_iff.mp hxS with rfl | ⟨c, hc, hxc⟩
    · exact absurd rfl (Finset.mem_erase.mp hxE).1
    · refine ⟨c, hc, ?_⟩
      exact (compOf_eq_of_mem_compSets (hcs_comp c hc) hxc).symm.trans
        (compOf_eq_of_mem_compSets hK hxK)

/-- Every finite subtree `T[S]` admits a spanning rooted-tree representation rooted at any chosen
vertex `r ∈ S`. -/
theorem exists_spanningRootedTree_with_root [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {r : V} (hr : r ∈ S) :
    ∃ R : SearchTree V, IsSpanningRootedTree T S R ∧ R.root = r := by
  induction hn : S.card using Nat.strongRecOn generalizing S r with
  | ind n ih =>
    have hK_lt : ∀ K ∈ compSets T (S.erase r), K.card < n := by
      intro K hK
      have hsub : K ⊆ S.erase r := subset_of_mem_compSets hK
      have h1 : K.card ≤ (S.erase r).card := Finset.card_le_card hsub
      have h2 : (S.erase r).card < S.card := Finset.card_erase_lt_of_mem hr
      omega
    have hchoose : ∀ K : { K // K ∈ compSets T (S.erase r) },
        ∃ R : SearchTree V, IsSpanningRootedTree T K.1 R ∧ T.Adj r R.root := by
      intro ⟨K, hK⟩
      obtain ⟨u, ⟨huK, hadj⟩, _⟩ := existsUnique_adj_of_mem_compSets_erase hT hS hr hK
      obtain ⟨R, hR, hRroot⟩ := ih K.card (hK_lt K hK) (isSubtreeSet_of_mem_compSets hK) huK rfl
      exact ⟨R, hR, hRroot.symm ▸ hadj⟩
    choose f hf_span hf_adj using hchoose
    let lK := (compSets T (S.erase r)).attach.toList
    let cs := lK.map f
    refine ⟨.node r cs, isSpanningRootedTree_iff.mpr ⟨?_, ?_, ?_⟩, rfl⟩
    · ext x
      simp only [SearchTree.mem_verts_node_iff, cs, List.mem_map]
      constructor
      · rintro (rfl | ⟨c, ⟨K, _, rfl⟩, hxc⟩)
        · exact hr
        · rw [(hf_span K).1] at hxc
          exact Finset.erase_subset r S (subset_of_mem_compSets K.2 hxc)
      · intro hxS
        by_cases hxr : x = r
        · exact Or.inl hxr
        · right
          have hxE : x ∈ S.erase r := Finset.mem_erase.mpr ⟨hxr, hxS⟩
          let K : { K // K ∈ compSets T (S.erase r) } :=
            ⟨compOf T (S.erase r) x, mem_compSets_iff.mpr ⟨x, hxE, rfl⟩⟩
          refine ⟨f K, ⟨K, Finset.mem_toList.mpr (Finset.mem_attach _ K), rfl⟩, ?_⟩
          rw [(hf_span K).1]
          exact mem_compOf_self hxE
    · rw [SearchTree.nodupVerts_node_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro hmem
        obtain ⟨c, hc, hrc⟩ := SearchTree.mem_vertsList_iff.mp hmem
        obtain ⟨K, _, rfl⟩ := List.mem_map.mp hc
        rw [(hf_span K).1] at hrc
        exact (Finset.mem_erase.mp (subset_of_mem_compSets K.2 hrc)).1 rfl
      · intro c hc
        obtain ⟨K, _, rfl⟩ := List.mem_map.mp hc
        exact (hf_span K).2.1
      · rw [List.pairwise_map]
        have hnd_lK : lK.Nodup := Finset.nodup_toList _
        exact (List.nodup_iff_pairwise_ne.mp hnd_lK).imp fun {K₁ K₂} hne ↦ by
          rw [(hf_span K₁).1, (hf_span K₂).1]
          exact disjoint_of_mem_compSets K₁.2 K₂.2 (fun h ↦ hne (Subtype.ext h))
    · intro u w huw
      cases huw with
      | direct hc _ =>
        obtain ⟨K, _, rfl⟩ := List.mem_map.mp hc
        exact hf_adj K
      | child hc huw' =>
        obtain ⟨K, _, rfl⟩ := List.mem_map.mp hc
        exact (hf_span K).2.2 u w huw'

/-- Every finite subtree `T[S]` admits a spanning rooted-tree representation. -/
theorem exists_spanningRootedTree [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) :
    ∃ R : SearchTree V, IsSpanningRootedTree T S R := by
  obtain ⟨r, hr⟩ := hS.nonempty
  obtain ⟨R, hR, _⟩ := exists_spanningRootedTree_with_root hT hS hr
  exact ⟨R, hR⟩

/-- Path from `u ∈ c.verts` to `v` in a spanning rooted tree `.node v cs` equals
`insert v (treePathVerts T hT u c.root)`. -/
theorem treePathVerts_child_to_root [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {v : V} {cs : List (SearchTree V)}
    (hR : IsSpanningRootedTree T S (.node v cs)) {c : SearchTree V} (hc : c ∈ cs)
    {u : V} (hu : u ∈ c.verts) :
    treePathVerts T hT u v = insert v (treePathVerts T hT u c.root) := by
  obtain ⟨hvS, hcs, _, _⟩ := hR.node_spec hT
  obtain ⟨hadj, hcK, hcSpan⟩ := hcs c hc
  have hS := hR.isSubtreeSet
  have hcTree := hcSpan.isSubtreeSet
  have hcr_in : c.root ∈ treePathVerts T hT u v := by
    by_contra hnot
    -- If `c.root ∉ P(u, v)`, wait: `c.root` is the unique neighbor of `v` in `c.verts`.
    have hP_sub : treePathVerts T hT u c.root ⊆ c.verts :=
      treePathVerts_subset_of_isSubtreeSet hT hcTree hu c.root_mem_verts
    have hvnot : v ∉ treePathVerts T hT u c.root := fun h ↦
      (Finset.mem_erase.mp (subset_of_mem_compSets hcK (hP_sub h))).1 rfl
    let p := hT.uniquePath u c.root
    let w : T.Walk u v := p.concat hadj.symm
    have hw_path : w.IsPath := by
      rw [Walk.isPath_def]
      change (p.concat hadj.symm).support.Nodup
      rw [Walk.support_concat, List.nodup_append]
      refine ⟨(hT.uniquePath_isPath u c.root).support_nodup, List.nodup_singleton v, ?_⟩
      intro a ha b hb heq
      rw [List.mem_singleton.mp hb] at heq
      subst heq
      exact hvnot ((mem_treePathVerts_iff hT).mpr ha)
    have hup := hT.uniquePath_eq_of_isPath hw_path
    have hcr_sup : c.root ∈ (hT.uniquePath u v).support := by
      rw [← hup]
      change c.root ∈ (p.concat hadj.symm).support
      rw [Walk.support_concat]
      exact List.mem_append_left _ p.end_mem_support
    exact hnot ((mem_treePathVerts_iff hT).mpr hcr_sup)
  rw [treePathVerts_eq_union_of_mem hT hcr_in]
  have hpair : treePathVerts T hT c.root v = {c.root, v} := by
    let hw : T.Walk c.root v := Walk.cons hadj.symm Walk.nil
    have hpath : hw.IsPath := by
      rw [Walk.isPath_def]; simp [hw, hadj.ne.symm]
    have hup := hT.uniquePath_eq_of_isPath hpath
    ext x
    simp only [mem_treePathVerts_iff hT, ← hup, hw, Walk.support_cons, Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
  rw [hpair]
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (hx | rfl | rfl)
    · exact Or.inr hx
    · exact Or.inr (right_mem_treePathVerts hT u c.root)
    · exact Or.inl rfl
  · rintro (rfl | hx)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl hx

/-- Path between vertices in distinct child subtrees of `.node v cs` passes through `v`,
splitting into `treePathVerts u₁ c₁.root ∪ {v} ∪ treePathVerts c₂.root u₂`. -/
theorem treePathVerts_between_children [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {v : V} {cs : List (SearchTree V)}
    (hR : IsSpanningRootedTree T S (.node v cs)) {c₁ c₂ : SearchTree V}
    (hc₁ : c₁ ∈ cs) (hc₂ : c₂ ∈ cs) (hne : c₁ ≠ c₂) {u₁ u₂ : V}
    (hu₁ : u₁ ∈ c₁.verts) (hu₂ : u₂ ∈ c₂.verts) :
    v ∈ openPath T hT u₁ u₂ ∧
    treePathVerts T hT u₁ u₂ =
      insert v (treePathVerts T hT u₁ c₁.root ∪ treePathVerts T hT u₂ c₂.root) := by
  obtain ⟨hvS, hcs, hnd, _⟩ := hR.node_spec hT
  have hS := hR.isSubtreeSet
  have hK1 := (hcs c₁ hc₁).2.1
  have hK2 := (hcs c₂ hc₂).2.1
  have hverts_ne : c₁.verts ≠ c₂.verts := by
    have hpw := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hnd)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₁
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₂
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt
    · exact absurd rfl hne
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hgt).symm
  have hu1E : u₁ ∈ S.erase v := subset_of_mem_compSets hK1 hu₁
  have hu2E : u₂ ∈ S.erase v := subset_of_mem_compSets hK2 hu₂
  have hv_mem : v ∈ treePathVerts T hT u₁ u₂ := by
    by_contra hnot
    have h2in1 : u₂ ∈ compOf T (S.erase v) u₁ :=
      (mem_compOf_erase_iff_not_mem_path hT hS hu1E hu2E).mpr hnot
    rw [compOf_eq_of_mem_compSets hK1 hu₁] at h2in1
    exact Finset.disjoint_left.mp (disjoint_of_mem_compSets hK1 hK2 hverts_ne) h2in1 hu₂
  refine ⟨(mem_openPath_iff hT).mpr ⟨(mem_treePathVerts_iff hT).mp hv_mem,
    (Finset.mem_erase.mp hu1E).1.symm, (Finset.mem_erase.mp hu2E).1.symm⟩, ?_⟩
  rw [treePathVerts_eq_union_of_mem hT hv_mem, treePathVerts_symm hT v u₂,
    treePathVerts_child_to_root hT hR hc₁ hu₁, treePathVerts_child_to_root hT hR hc₂ hu₂]
  ext x
  simp only [Finset.mem_union, Finset.mem_insert]
  tauto

end SpanningRootedTree

/-! ### Section 3: Decision Tree to Vertex Ranking Equivalence -/

section DecisionTreeToRanking

variable {V : Type*}

mutual
/-- The height (subtree depth) of vertex `v` inside decision tree `D` (`0` if `v ∉ D.verts`). -/
def SearchTree.nodeHeight [DecidableEq V] (v : V) : SearchTree V → ℕ
  | .node q cs => if v = q then (SearchTree.node q cs).depth else nodeHeightList v cs
termination_by D => sizeOf D

/-- Helper computing `nodeHeight` across a list of child subtrees. -/
def SearchTree.nodeHeightList [DecidableEq V] (v : V) : List (SearchTree V) → ℕ
  | [] => 0
  | c :: cs => if v ∈ c.verts then c.nodeHeight v else nodeHeightList v cs
termination_by cs => sizeOf cs
end

private theorem nodeHeightList_eq_of_mem [DecidableEq V] {v : V} {cs : List (SearchTree V)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ Disjoint c₁.verts c₂.verts) {c : SearchTree V}
    (hc : c ∈ cs) (hv : v ∈ c.verts) :
    SearchTree.nodeHeightList v cs = c.nodeHeight v := by
  induction cs with
  | nil => simp at hc
  | cons a cs ih =>
    rw [List.pairwise_cons] at hpw
    rw [SearchTree.nodeHeightList]
    rcases List.mem_cons.mp hc with rfl | hmem
    · simp only [hv, ↓reduceIte]
    · have hnot : v ∉ a.verts := fun hva ↦ Finset.disjoint_left.mp (hpw.1 c hmem) hva hv
      simp only [hnot, ↓reduceIte]
      exact ih hpw.2 hmem

private theorem nodeHeight_pos_and_le_depth [DecidableEq V] {D : SearchTree V}
    (hnd : D.NodupVerts) {v : V} (hv : v ∈ D.verts) :
    1 ≤ D.nodeHeight v ∧ D.nodeHeight v ≤ D.depth := by
  induction D using SearchTree.ind with
  | h q cs ih =>
    rw [SearchTree.nodeHeight]
    split_ifs with hvq
    · exact ⟨SearchTree.one_le_depth _, le_rfl⟩
    · rcases SearchTree.mem_verts_node_iff.mp hv with rfl | ⟨c, hc, hvc⟩
      · exact absurd rfl hvq
      · obtain ⟨_, hcs_nd, hpw⟩ := SearchTree.nodupVerts_node_iff.mp hnd
        rw [nodeHeightList_eq_of_mem hpw hc hvc]
        obtain ⟨h1, h2⟩ := ih c hc (hcs_nd c hc) hvc
        have hlt : c.depth < (SearchTree.node q cs).depth := by
          have := SearchTree.depth_node q cs
          have hle := SearchTree.depth_le_depthList hc
          omega
        exact ⟨h1, le_of_lt (lt_of_le_of_lt h2 hlt)⟩

/-- Every valid decision tree `D` for `T[S]` induces a valid vertex ranking `D.nodeHeight` with
all labels in `{1, ..., D.depth}`. -/
theorem isVertexRanking_nodeHeight [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {D : SearchTree V} (hD : IsDecisionTree T S D) :
    IsVertexRanking T hT S (fun v ↦ D.nodeHeight v) ∧ ∀ v ∈ S, D.nodeHeight v ≤ D.depth := by
  refine ⟨isVertexRanking_iff.mpr ⟨fun v hv ↦
    (nodeHeight_pos_and_le_depth hD.nodupVerts (hD.verts_eq ▸ hv)).1, ?_⟩, fun v hv ↦
    (nodeHeight_pos_and_le_depth hD.nodupVerts (hD.verts_eq ▸ hv)).2⟩
  induction D using SearchTree.ind generalizing S with
  | h q cs ih =>
    obtain ⟨hqS, hcs, hnd_v, _⟩ := isDecisionTree_node_iff.mp hD
    obtain ⟨hvnot, hcs_nd, hpw⟩ := SearchTree.nodupVerts_node_iff.mp hD.nodupVerts
    have hq_height : (SearchTree.node q cs).nodeHeight q = (SearchTree.node q cs).depth := by
      rw [SearchTree.nodeHeight]; simp
    have hch_lt : ∀ c ∈ cs, ∀ x ∈ c.verts,
        (SearchTree.node q cs).nodeHeight x < (SearchTree.node q cs).depth := by
      intro c hc x hx
      have hxq : x ≠ q := fun h ↦ hvnot (SearchTree.mem_vertsList_iff.mpr ⟨c, hc, h ▸ hx⟩)
      rw [SearchTree.nodeHeight]
      simp only [hxq, ↓reduceIte]
      rw [nodeHeightList_eq_of_mem hpw hc hx]
      have h2 := (nodeHeight_pos_and_le_depth (hcs_nd c hc) hx).2
      have hdep := SearchTree.depth_node q cs
      have hle' := SearchTree.depth_le_depthList hc
      omega
    intro u hu v hv huv heq
    rw [← hD.verts_eq] at hu hv
    rcases SearchTree.mem_verts_node_iff.mp hu with rfl | ⟨c₁, hc₁, hu₁⟩
    · rcases SearchTree.mem_verts_node_iff.mp hv with rfl | ⟨c₂, hc₂, hv₂⟩
      · exact absurd rfl huv
      · have := hch_lt c₂ hc₂ v hv₂
        omega
    · rcases SearchTree.mem_verts_node_iff.mp hv with rfl | ⟨c₂, hc₂, hv₂⟩
      · have := hch_lt c₁ hc₁ u hu₁
        omega
      · by_cases hc12 : c₁ = c₂
        · subst hc12
          have huq : u ≠ q := fun h ↦ hvnot (SearchTree.mem_vertsList_iff.mpr ⟨c₁, hc₁, h ▸ hu₁⟩)
          have hvq : v ≠ q := fun h ↦ hvnot (SearchTree.mem_vertsList_iff.mpr ⟨c₁, hc₁, h ▸ hv₂⟩)
          rw [SearchTree.nodeHeight, SearchTree.nodeHeight] at heq
          simp only [huq, hvq, ↓reduceIte] at heq
          rw [nodeHeightList_eq_of_mem hpw hc₁ hu₁, nodeHeightList_eq_of_mem hpw hc₁ hv₂] at heq
          obtain ⟨z, hz, hlt⟩ := ih c₁ hc₁ (isSubtreeSet_of_mem_compSets (hcs c₁ hc₁).1)
            (hcs c₁ hc₁).2 u hu₁ v hv₂ huv heq
          have hz_c1 : z ∈ c₁.verts :=
            treePathVerts_subset_of_isSubtreeSet hT
              (isSubtreeSet_of_mem_compSets (hcs c₁ hc₁).1) hu₁ hv₂
              ((mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hz).1)
          have hzq : z ≠ q := fun h ↦ hvnot (SearchTree.mem_vertsList_iff.mpr ⟨c₁, hc₁, h ▸ hz_c1⟩)
          refine ⟨z, hz, ?_⟩
          rw [SearchTree.nodeHeight, SearchTree.nodeHeight]
          simp only [hvq, hzq, ↓reduceIte]
          rw [nodeHeightList_eq_of_mem hpw hc₁ hv₂, nodeHeightList_eq_of_mem hpw hc₁ hz_c1]
          exact hlt
        · -- `u` and `v` lie in distinct components of `S.erase q`, so `q ∈ openPath u v`.
          have hK1 := (hcs c₁ hc₁).1
          have hK2 := (hcs c₂ hc₂).1
          have hne_v : c₁.verts ≠ c₂.verts := by
            have hpw_v := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hnd_v)
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₁
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₂
            rcases lt_trichotomy i j with hlt | rfl | hgt
            · exact List.pairwise_iff_getElem.mp hpw_v i j hi hj hlt
            · exact absurd rfl hc12
            · exact (List.pairwise_iff_getElem.mp hpw_v j i hj hi hgt).symm
          have huE : u ∈ S.erase q := subset_of_mem_compSets hK1 hu₁
          have hvE : v ∈ S.erase q := subset_of_mem_compSets hK2 hv₂
          have hq_mem : q ∈ treePathVerts T hT u v := by
            by_contra hnot
            have hvin : v ∈ compOf T (S.erase q) u :=
              (mem_compOf_erase_iff_not_mem_path hT hS huE hvE).mpr hnot
            rw [compOf_eq_of_mem_compSets hK1 hu₁] at hvin
            exact Finset.disjoint_left.mp (disjoint_of_mem_compSets hK1 hK2 hne_v) hvin hv₂
          refine ⟨q, (mem_openPath_iff hT).mpr ⟨(mem_treePathVerts_iff hT).mp hq_mem,
            (Finset.mem_erase.mp huE).1.symm, (Finset.mem_erase.mp hvE).1.symm⟩, ?_⟩
          rw [hq_height]
          exact hch_lt c₂ hc₂ v hv₂

end DecisionTreeToRanking


end Papers.arxiv_2504_17887
