module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert Fokkink, Gandhar Joshi,
   "Anti-recurrence sequences", arXiv:2506.13337, https://arxiv.org/abs/2506.13337. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2506_13337.Defs
public import TauCeti.Computability.AutomaticSequence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence, Uniqueness, Clergyman's Conjecture, and $A_1$-Boundedness

This module formalizes the existence and uniqueness of anti-recurrence sequences via sequential
`mex` extraction, Clergyman's Conjecture, $A_1$-bounded linear forms, and the initial lower bound
$\tau + \binom{k}{2} \le A_1$ from Sections 1 and 4 of Robbert Fokkink and Gandhar Joshi,
*Anti-recurrence sequences* (`arXiv:2506.13337`, lines 239–330 and 974–990).

## Main declarations

- `antiRecSeq`, `nonAntiRecSeq`: the canonical complementary anti-recurrence and
  non-anti-recurrence sequences determined by a positive linear form `a : Fin k → ℕ` (0-indexed:
  `antiRecSeq a n` is $A_{n+1}$ and `nonAntiRecSeq a i` is $B_{i+1}$).
- `isAntiRecurrence_antiRecSeq`, `antiRecSeq_unique`: existence and uniqueness of the
  complementary anti-recurrence pair.
- `nonAntiRecSeq_of_lt`, `antiRecSeq_zero_eq`: initial block $B_j = j$ for $1 \le j \le k$ and
  explicit formula $A_1 = \sum_{j=0}^{k-1} (j + 1) a_j$.
- `ClergymansConjecture`: the meta-conjecture that $A_n - \kappa n$ is
  $\tau$-automatic for every positive integral vector of dimension $k \ge 2$.
- `IsA1Bounded`, `isA1Bounded_iff_initTerm`, `isA1Bounded_two_iff`: $A_1$-boundedness
  ($A_1 \le (k - 1)\tau + 2$) and its equivalence with $a_2 \le 2$ in dimension $k = 2$.
- `trace_add_choose_le_antiRecSeq_zero`, `trace_add_choose_lt_antiRecSeq_zero_iff`,
  `not_trace_add_choose_lt_antiRecSeq_zero_of_ne_antiFibonacci`: the initial lower bound
  $\tau + \binom{k}{2} \le A_1$, its sharp strictness characterization
  ($\tau + \binom{k}{2} < A_1 \iff \exists j \ge 1, 1 < a_j$), and counterexamples
  (`antiTribonacci_trace_add_choose_eq`, `antiJacobsthal_trace_add_choose_eq`) refuting the
  stronger strictness claim in `\label{lem:ineq}`.

## Source correspondence

- `\label{lem:1}` (`antirecurrence.tex`): `antiRecSeq`,
  `nonAntiRecSeq`, `isAntiRecurrence_antiRecSeq`, `antiRecSeq_unique`.
- `\label{conj:1}` (`antirecurrence.tex`):
  `ClergymansConjecture`.
- Section 4 definition of $A_1$-boundedness
  (`antirecurrence.tex`, lines 974–980): `IsA1Bounded`,
  `isA1Bounded_iff_initTerm`, `isA1Bounded_two_iff`.
- `\label{lem:ineq}` (`antirecurrence.tex`, lines 982–990):
  `trace_add_choose_le_antiRecSeq_zero`, `trace_add_choose_lt_antiRecSeq_zero_iff`,
  `not_trace_add_choose_lt_antiRecSeq_zero_of_ne_antiFibonacci`,
  `antiTribonacci_trace_add_choose_eq`, `antiJacobsthal_trace_add_choose_eq`.

## Formalization Notes

In `\label{lem:ineq}` (`antirecurrence.tex`, lines 982–990), the strict inequality
$\tau + t_{k-1} < A_1$ is claimed whenever $\mathbf{a}$ is not anti-Fibonacci (i.e., $k > 2$ or
some $a_j > 1$). Since $A_1 - (\tau + t_{k-1}) = \sum_{j=2}^k (j - 1)(a_j - 1)$, strictness holds
if and only if $a_j > 1$ for some $j \ge 2$ (0-based `0 < j.1`); equality holds for all
anti-$k$-bonacci forms such as `![1, 1, 1]` and for `![2, 1]`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_13337

open scoped BigOperators

/-! ### Recursive `mex` construction, existence, and uniqueness -/

section ExistenceUniqueness

private noncomputable def antiRecStep {k : ℕ} (a : Fin k → ℕ) :
    ℕ → Finset ℕ × (ℕ → ℕ) × (ℕ → ℕ)
  | 0 => (∅, fun _ ↦ 0, fun _ ↦ 0)
  | n + 1 =>
      let prev := antiRecStep a n
      let S := prev.1
      let A := prev.2.1
      let B := prev.2.2
      let blk := takeMexList k S
      let B' : ℕ → ℕ := fun i ↦
        if h : n * k ≤ i ∧ i < (n + 1) * k then
          blk[i - n * k]'(by rw [length_takeMexList]; rw [Nat.add_mul, one_mul] at h; omega)
        else B i
      let an : ℕ := ∑ j : Fin k, a j * blk[j.1]'(by rw [length_takeMexList]; exact j.2)
      let A' : ℕ → ℕ := fun m ↦ if m = n then an else A m
      let S' : Finset ℕ := insert an (S ∪ blk.toFinset)
      (S', A', B')

/-- The canonical **anti-recurrence sequence** `antiRecSeq a : ℕ → ℕ` (0-indexed: `antiRecSeq a n`
is $A_{n+1}$) determined by a positive linear form `a : Fin k → ℕ`. -/
noncomputable def antiRecSeq {k : ℕ} (a : Fin k → ℕ) (n : ℕ) : ℕ :=
  (antiRecStep a (n + 1)).2.1 n

/-- The canonical **non-anti-recurrence sequence** `nonAntiRecSeq a : ℕ → ℕ` (0-indexed:
`nonAntiRecSeq a i` is $B_{i+1}$) complementary to `antiRecSeq a`. -/
noncomputable def nonAntiRecSeq {k : ℕ} (a : Fin k → ℕ) (i : ℕ) : ℕ :=
  (antiRecStep a (i / k + 1)).2.2 i

private def StepInv {k : ℕ} (a : Fin k → ℕ) (n : ℕ)
    (st : Finset ℕ × (ℕ → ℕ) × (ℕ → ℕ)) : Prop :=
  let S := st.1
  let A := st.2.1
  let B := st.2.2
  (∀ m < n, 1 ≤ A m) ∧
  (∀ i < n * k, 1 ≤ B i) ∧
  (∀ m₁ m₂, m₁ < m₂ → m₂ < n → A m₁ < A m₂) ∧
  (∀ i₁ i₂, i₁ < i₂ → i₂ < n * k → B i₁ < B i₂) ∧
  (∀ m < n, A m = ∑ j : Fin k, a j * B (m * k + j)) ∧
  (∀ x, x ∈ S ↔ (∃ m < n, A m = x) ∨ (∃ i < n * k, B i = x)) ∧
  (∀ m < n, ∀ i < n * k, A m ≠ B i) ∧
  (∀ z, 1 ≤ z → (∃ i < n * k, z ≤ B i) → z ∈ S)

private lemma stepInv_zero {k : ℕ} (a : Fin k → ℕ) : StepInv a 0 (antiRecStep a 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro <;> simp [antiRecStep]

private lemma sum_gt_last_of_chain {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    {blk : List ℕ} (hlen : blk.length = k) (h1 : ∀ y ∈ blk, 1 ≤ y) :
    blk[k - 1]'(by rw [hlen]; omega) < ∑ j : Fin k, a j * blk[j.1]'(by rw [hlen]; exact j.2) := by
  let j0 : Fin k := ⟨0, by omega⟩
  let jlast : Fin k := ⟨k - 1, by omega⟩
  have hne : j0 ≠ jlast := fun h ↦ by have := congrArg Fin.val h; dsimp [j0, jlast] at this; omega
  have h0_ge : 1 ≤ a j0 * blk[0]'(by rw [hlen]; omega) :=
    Nat.mul_pos (ha j0) (h1 _ (List.getElem_mem _))
  have hlast_ge : blk[k - 1]'(by rw [hlen]; omega) ≤ a jlast * blk[k - 1]'(by rw [hlen]; omega) :=
    Nat.le_mul_of_pos_left _ (ha jlast)
  have hsum_ge :
      a j0 * blk[0]'(by rw [hlen]; omega) + a jlast * blk[k - 1]'(by rw [hlen]; omega) ≤
        ∑ j : Fin k, a j * blk[j.1]'(by rw [hlen]; exact j.2) := by
    calc
      a j0 * blk[0]'(by rw [hlen]; omega) + a jlast * blk[k - 1]'(by rw [hlen]; omega) =
          ∑ j ∈ ({j0, jlast} : Finset (Fin k)), a j * blk[j.1]'(by rw [hlen]; exact j.2) := by
        rw [Finset.sum_pair hne]
      _ ≤ ∑ j : Fin k, a j * blk[j.1]'(by rw [hlen]; exact j.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
  omega

private lemma stepInv_succ {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    {n : ℕ} (ih : StepInv a n (antiRecStep a n)) :
    StepInv a (n + 1) (antiRecStep a (n + 1)) := by
  rcases ih with ⟨hA1, hB1, hAmono, hBmono, hAeq, hSmem, hdisj, hcov⟩
  set st := antiRecStep a n
  set S := st.1
  set A := st.2.1
  set B := st.2.2
  set blk := takeMexList k S
  have hlen : blk.length = k := length_takeMexList k S
  have hblk_lt : ∀ {i j : ℕ} (hi : i < k) (hj : j < k), i < j →
      blk[i]'(by omega) < blk[j]'(by omega) := fun hi hj hij ↦
    getElem_takeMexList_strictMono k S hi hj hij
  have hblk1 : ∀ y ∈ blk, 1 ≤ y := fun y hy ↦ (mem_takeMexList_prop hy).1
  have hblkS : ∀ y ∈ blk, y ∉ S := fun y hy ↦ (mem_takeMexList_prop hy).2
  set B' : ℕ → ℕ := fun i ↦
    if h : n * k ≤ i ∧ i < (n + 1) * k then
      blk[i - n * k]'(by rw [hlen]; rw [Nat.add_mul, one_mul] at h; omega)
    else B i
  set an : ℕ := ∑ j : Fin k, a j * blk[j.1]'(by rw [hlen]; exact j.2)
  set A' : ℕ → ℕ := fun m ↦ if m = n then an else A m
  set S' : Finset ℕ := insert an (S ∪ blk.toFinset)
  have hB'_old : ∀ i < n * k, B' i = B i := fun i hi ↦ by
    simp only [B', dite_eq_right (show ¬(n * k ≤ i ∧ i < (n + 1) * k) by omega)]
  have hB'_new : ∀ r : ℕ, (hr : r < k) → B' (n * k + r) = blk[r]'(by omega) := fun r hr ↦ by
    have hcond : n * k ≤ n * k + r ∧ n * k + r < (n + 1) * k := by
      rw [Nat.add_mul, one_mul]; omega
    simp only [B', dite_eq_left hcond]
    congr 1; omega
  have hB_lt_blk0 : ∀ i < n * k, B i < blk[0]'(by omega) := by
    intro i hi
    by_contra hgeB
    push Not at hgeB
    exact hblkS _ (List.getElem_mem _)
      (hcov (blk[0]'(by omega)) (hblk1 _ (List.getElem_mem _)) ⟨i, hi, hgeB⟩)
  have han_gt_last : blk[k - 1]'(by omega) < an := sum_gt_last_of_chain hk ha hlen hblk1
  have han_gt_blk : ∀ y ∈ blk, y < an := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [hlen] at hr
    by_cases hlast : r = k - 1
    · subst hlast; exact han_gt_last
    · exact lt_trans (hblk_lt hr (by omega) (by omega)) han_gt_last
  have han_gt_prevA : ∀ m < n, A m < an := by
    intro m hm
    rw [hAeq m hm]
    have hmk : ∀ j : Fin k, m * k + j.1 < n * k := fun j ↦ by
      have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hm)
      rw [Nat.succ_mul] at this
      omega
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
    · have hbl : blk[0]'(by omega) ≤ blk[j.1]'(by omega) := by
        rcases eq_or_ne j.1 0 with hj0 | hj0
        · simp [hj0]
        · exact (hblk_lt (by omega) j.2 (by omega)).le
      exact Nat.mul_le_mul_left (a j) (le_trans (hB_lt_blk0 _ (hmk j)).le hbl)
    · exact Nat.mul_lt_mul_of_pos_left (hB_lt_blk0 _ (hmk ⟨0, by omega⟩)) (ha ⟨0, by omega⟩)
  have hB'_lt_an : ∀ i < (n + 1) * k, B' i < an := by
    intro i hi
    by_cases hi_old : i < n * k
    · rw [hB'_old i hi_old]
      exact lt_trans (hB_lt_blk0 i hi_old) (han_gt_blk _ (List.getElem_mem _))
    · have hr : i - n * k < k := by rw [Nat.add_mul, one_mul] at hi; omega
      rw [show i = n * k + (i - n * k) by omega, hB'_new (i - n * k) hr]
      exact han_gt_blk _ (List.getElem_mem _)
  change StepInv a (n + 1) (S', A', B')
  dsimp only [StepInv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    simp only [A']
    split_ifs with hmn
    · have hmem0 : blk[0]'(by rw [hlen]; omega) ∈ blk := List.getElem_mem _
      exact le_trans (hblk1 _ hmem0) (han_gt_blk _ hmem0).le
    · exact hA1 m (by omega)
  · intro i hi
    by_cases hi_old : i < n * k
    · rw [hB'_old i hi_old]; exact hB1 i hi_old
    · have hr : i - n * k < k := by rw [Nat.add_mul, one_mul] at hi; omega
      rw [show i = n * k + (i - n * k) by omega, hB'_new (i - n * k) hr]
      exact hblk1 _ (List.getElem_mem _)
  · intro m₁ m₂ hm12 hm2
    simp only [A']
    split_ifs with h1n h2n h2n
    · omega
    · omega
    · exact han_gt_prevA m₁ (by omega)
    · exact hAmono m₁ m₂ hm12 (by omega)
  · intro i₁ i₂ hi12 hi2
    by_cases h2_old : i₂ < n * k
    · rw [hB'_old i₁ (by omega), hB'_old i₂ h2_old]
      exact hBmono i₁ i₂ hi12 h2_old
    · by_cases h1_old : i₁ < n * k
      · have hr2 : i₂ - n * k < k := by rw [Nat.add_mul, one_mul] at hi2; omega
        rw [hB'_old i₁ h1_old, show i₂ = n * k + (i₂ - n * k) by omega, hB'_new (i₂ - n * k) hr2]
        rcases eq_or_lt_of_le (Nat.zero_le (i₂ - n * k)) with hr0 | hrpos
        · simp [← hr0, hB_lt_blk0 i₁ h1_old]
        · exact lt_trans (hB_lt_blk0 i₁ h1_old) (hblk_lt (by omega) hr2 hrpos)
      · have hr1 : i₁ - n * k < k := by rw [Nat.add_mul, one_mul] at hi2; omega
        have hr2 : i₂ - n * k < k := by rw [Nat.add_mul, one_mul] at hi2; omega
        rw [show i₁ = n * k + (i₁ - n * k) by omega, show i₂ = n * k + (i₂ - n * k) by omega,
          hB'_new (i₁ - n * k) hr1, hB'_new (i₂ - n * k) hr2]
        exact hblk_lt hr1 hr2 (by omega)
  · intro m hm
    simp only [A']
    split_ifs with hmn
    · subst hmn
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hB'_new j.1 j.2]
    · rw [hAeq m (by omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjlt : m * k + j.1 < n * k := by
        have := Nat.mul_le_mul_right k (show m + 1 ≤ n by omega)
        rw [Nat.add_mul, one_mul] at this
        omega
      rw [hB'_old _ hjlt]
  · intro x
    simp only [S', Finset.mem_insert, Finset.mem_union, List.mem_toFinset]
    constructor
    · rintro (rfl | hxS | hxblk)
      · exact Or.inl ⟨n, Nat.lt_succ_self n, by simp [A']⟩
      · rcases (hSmem x).mp hxS with ⟨m, hm, rfl⟩ | ⟨i, hi, rfl⟩
        · exact Or.inl ⟨m, by omega, by simp [A', show m ≠ n by omega]⟩
        · exact Or.inr ⟨i, by rw [Nat.add_mul, one_mul]; omega, hB'_old i hi⟩
      · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hxblk
        rw [hlen] at hr
        exact Or.inr ⟨n * k + r, by rw [Nat.add_mul, one_mul]; omega, hB'_new r hr⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨i, hi, rfl⟩)
      · simp only [A']
        split_ifs with hmn
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ((hSmem _).mpr (Or.inl ⟨m, by omega, rfl⟩)))
      · by_cases hi_old : i < n * k
        · rw [hB'_old i hi_old]
          exact Or.inr (Or.inl ((hSmem _).mpr (Or.inr ⟨i, hi_old, rfl⟩)))
        · have hr : i - n * k < k := by rw [Nat.add_mul, one_mul] at hi; omega
          rw [show i = n * k + (i - n * k) by omega, hB'_new (i - n * k) hr]
          exact Or.inr (Or.inr (List.getElem_mem _))
  · intro m hm i hi heq
    simp only [A'] at heq
    split_ifs at heq with hmn
    · have := hB'_lt_an i hi; omega
    · by_cases hi_old : i < n * k
      · rw [hB'_old i hi_old] at heq
        exact hdisj m (by omega) i hi_old heq
      · have hr : i - n * k < k := by rw [Nat.add_mul, one_mul] at hi; omega
        rw [show i = n * k + (i - n * k) by omega, hB'_new (i - n * k) hr] at heq
        exact hblkS _ (List.getElem_mem _) ((hSmem _).mpr (Or.inl ⟨m, by omega, heq⟩))
  · intro z hz1 ⟨i, hi, hzi⟩
    by_cases hi_old : i < n * k
    · rw [hB'_old i hi_old] at hzi
      simp only [S', Finset.mem_insert, Finset.mem_union]
      exact Or.inr (Or.inl (hcov z hz1 ⟨i, hi_old, hzi⟩))
    · have hr : i - n * k < k := by rw [Nat.add_mul, one_mul] at hi; omega
      rw [show i = n * k + (i - n * k) by omega, hB'_new (i - n * k) hr] at hzi
      rcases eq_or_lt_of_le hzi with rfl | hzlt
      · simp only [S', Finset.mem_insert, Finset.mem_union, List.mem_toFinset]
        exact Or.inr (Or.inr (List.getElem_mem _))
      · have hu := mem_union_takeMexList_of_lt (y := blk[i - n * k]'(by omega))
          (List.getElem_mem _) hz1 hzlt
        simp only [S', Finset.mem_insert, Finset.mem_union, List.mem_toFinset] at hu ⊢
        exact Or.inr hu

private lemma stepInv_all {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j) (n : ℕ) :
    StepInv a n (antiRecStep a n) := by
  induction n with
  | zero => exact stepInv_zero a
  | succ n ih => exact stepInv_succ hk ha ih

private lemma antiRecStep_agree_A {k : ℕ} (a : Fin k → ℕ) {n₁ n₂ m : ℕ}
    (hm1 : m < n₁) (h12 : n₁ ≤ n₂) :
    (antiRecStep a n₁).2.1 m = (antiRecStep a n₂).2.1 m := by
  induction n₂ with
  | zero => omega
  | succ n₂ ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · rw [ih (by omega)]
      simp only [antiRecStep, ite_eq_right (show m ≠ n₂ by omega)]

private lemma antiRecStep_agree_B {k : ℕ} (a : Fin k → ℕ) {n₁ n₂ i : ℕ}
    (hi1 : i < n₁ * k) (h12 : n₁ ≤ n₂) :
    (antiRecStep a n₁).2.2 i = (antiRecStep a n₂).2.2 i := by
  induction n₂ with
  | zero =>
    obtain rfl : n₁ = 0 := by omega
    simp at hi1
  | succ n₂ ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · rw [ih (by omega)]
      have hnot : ¬(n₂ * k ≤ i ∧ i < (n₂ + 1) * k) := by
        have := Nat.mul_le_mul_right k (show n₁ ≤ n₂ by omega); omega
      simp only [antiRecStep, dite_eq_right hnot]

private lemma lt_div_succ_mul {k : ℕ} (hk0 : 0 < k) (i : ℕ) : i < (i / k + 1) * k := by
  rw [Nat.add_mul, one_mul]
  have h1 := Nat.div_add_mod i k
  have h2 := Nat.mod_lt i hk0
  rw [Nat.mul_comm k (i / k)] at h1
  omega

/-- Existence of anti-recurrence sequences: for every dimension `k ≥ 2` and positive integral
vector `a : Fin k → ℕ`, `(antiRecSeq a, nonAntiRecSeq a)` is a complementary anti-recurrence
pair. -/
theorem isAntiRecurrence_antiRecSeq {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j) :
    IsAntiRecurrence a (antiRecSeq a) (nonAntiRecSeq a) := by
  have hk0 : 0 < k := by omega
  have hB_strict : StrictMono (nonAntiRecSeq a) := by
    intro i₁ i₂ hi12
    have hi1_lt := lt_div_succ_mul hk0 i₁
    have hi2_lt := lt_div_succ_mul hk0 i₂
    have hdiv_le : i₁ / k + 1 ≤ i₂ / k + 1 := Nat.add_le_add_right (Nat.div_le_div_right hi12.le) 1
    simp only [nonAntiRecSeq]
    rw [antiRecStep_agree_B a hi1_lt hdiv_le]
    exact (stepInv_all hk ha (i₂ / k + 1)).2.2.2.1 i₁ i₂ hi12 hi2_lt
  refine IsAntiRecurrence.intro (AreComplementary.intro ?_ hB_strict ?_ ?_ ?_ ?_) ?_
  · intro m₁ m₂ hm12
    simp only [antiRecSeq]
    rw [antiRecStep_agree_A a (Nat.lt_succ_self m₁) (by omega : m₁ + 1 ≤ m₂ + 1)]
    exact (stepInv_all hk ha (m₂ + 1)).2.2.1 m₁ m₂ hm12 (Nat.lt_succ_self m₂)
  · intro n
    exact (stepInv_all hk ha (n + 1)).1 n (Nat.lt_succ_self n)
  · intro i
    exact (stepInv_all hk ha (i / k + 1)).2.1 i (lt_div_succ_mul hk0 i)
  · rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ ⟨i, heq⟩
    let n := max (m + 1) (i / k + 1)
    have hm_lt : m < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
    have hi_lt : i < n * k :=
      lt_of_lt_of_le (lt_div_succ_mul hk0 i) (Nat.mul_le_mul_right k (le_max_right _ _))
    simp only [antiRecSeq, nonAntiRecSeq] at heq
    rw [antiRecStep_agree_A a (Nat.lt_succ_self m) (le_max_left _ _),
      antiRecStep_agree_B a (lt_div_succ_mul hk0 i) (le_max_right _ _)] at heq
    exact (stepInv_all hk ha n).2.2.2.2.2.2.1 m hm_lt i hi_lt heq.symm
  · ext z
    simp only [Set.mem_union, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨n, rfl⟩ | ⟨i, rfl⟩)
      · exact (stepInv_all hk ha (n + 1)).1 n (Nat.lt_succ_self n)
      · exact (stepInv_all hk ha (i / k + 1)).2.1 i (lt_div_succ_mul hk0 i)
    · intro hz1
      have hBz : z ≤ nonAntiRecSeq a z := by
        have h1 := hB_strict.add_le_nat z 0
        have h0 : 1 ≤ nonAntiRecSeq a 0 := (stepInv_all hk ha (0 / k + 1)).2.1 0 (by simp [hk0])
        simp only [Nat.add_zero] at h1
        omega
      let n := z / k + 1
      have hz_lt : z < n * k := lt_div_succ_mul hk0 z
      have hinv := stepInv_all hk ha n
      rcases (hinv.2.2.2.2.2.1 z).mp (hinv.2.2.2.2.2.2.2 z hz1 ⟨z, hz_lt, hBz⟩) with
        ⟨m, hm, hzm⟩ | ⟨i, hi, hzi⟩
      · exact Or.inl ⟨m, hzm ▸ antiRecStep_agree_A a (Nat.lt_succ_self m) (Nat.succ_le_of_lt hm)⟩
      · have hdiv_le : i / k + 1 ≤ n := by
          have : i / k < n := (Nat.div_lt_iff_lt_mul hk0).2 hi
          omega
        exact Or.inr ⟨i, hzi ▸ antiRecStep_agree_B a (lt_div_succ_mul hk0 i) hdiv_le⟩
  · intro n
    have hAn := (stepInv_all hk ha (n + 1)).2.2.2.2.1 n (Nat.lt_succ_self n)
    simp only [antiRecSeq, nonAntiRecSeq]
    rw [hAn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiv_le : (n * k + j.1) / k + 1 ≤ n + 1 := by
      have : (n * k + j.1) / k < n + 1 := (Nat.div_lt_iff_lt_mul hk0).2
        (by rw [Nat.add_mul, one_mul]; omega)
      omega
    rw [antiRecStep_agree_B a (lt_div_succ_mul hk0 (n * k + j.1)) hdiv_le]

private lemma antiRecurrence_lt_term {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    {A B : ℕ → ℕ} (h : IsAntiRecurrence a A B) (n : ℕ) (r : Fin k) :
    B (n * k + r.1) < A n := by
  rw [h.eq_sum n]
  have hne : ∃ j1 : Fin k, j1 ≠ r := by
    rcases eq_or_ne r.1 0 with hr0 | hr0
    · exact ⟨⟨1, by omega⟩, fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega⟩
  obtain ⟨j1, hj1⟩ := hne
  have hle1 : B (n * k + r.1) ≤ a r * B (n * k + r.1) := Nat.le_mul_of_pos_left _ (ha r)
  have hpos1 : 0 < a j1 * B (n * k + j1.1) := Nat.mul_pos (ha j1) (h.one_le_B _)
  have hsum : a r * B (n * k + r.1) + a j1 * B (n * k + j1.1) ≤
      ∑ j : Fin k, a j * B (n * k + j.1) := by
    calc
      a r * B (n * k + r.1) + a j1 * B (n * k + j1.1) =
          ∑ j ∈ ({r, j1} : Finset (Fin k)), a j * B (n * k + j.1) := by
        rw [Finset.sum_pair hj1.symm]
      _ ≤ ∑ j : Fin k, a j * B (n * k + j.1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
  omega

private lemma le_of_antiRecurrence_prefix {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    {A₁ B₁ A₂ B₂ : ℕ → ℕ} (h₁ : IsAntiRecurrence a A₁ B₁) (h₂ : IsAntiRecurrence a A₂ B₂)
    {n r : ℕ} (hr : r < k) (hAeq : ∀ m < n, A₁ m = A₂ m)
    (hBeq : ∀ u < n * k + r, B₁ u = B₂ u) :
    B₁ (n * k + r) ≤ B₂ (n * k + r) := by
  by_contra hlt
  push Not at hlt
  have hmem : B₂ (n * k + r) ∈ Set.range A₁ ∪ Set.range B₁ := by
    rw [h₁.union_eq]; exact h₂.one_le_B _
  rcases hmem with ⟨m, hm_eq⟩ | ⟨u, hu_eq⟩
  · by_cases hmn : m < n
    · rw [hAeq m hmn] at hm_eq
      exact Set.disjoint_left.mp h₂.disjoint ⟨m, hm_eq⟩ ⟨n * k + r, rfl⟩
    · have hge : A₁ n ≤ A₁ m := h₁.strictMono_A.monotone (by omega)
      have hltA : B₁ (n * k + r) < A₁ n := antiRecurrence_lt_term hk ha h₁ n ⟨r, hr⟩
      omega
  · by_cases hu : u < n * k + r
    · rw [hBeq u hu] at hu_eq
      exact (h₂.strictMono_B hu).ne hu_eq
    · have hge : B₁ (n * k + r) ≤ B₁ u := h₁.strictMono_B.monotone (by omega)
      omega

/-- Uniqueness of anti-recurrence sequences: any complementary anti-recurrence pair `(A, B)` for a
positive linear form `a` (`2 ≤ k`) coincides with `(antiRecSeq a, nonAntiRecSeq a)`. -/
theorem antiRecSeq_unique {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    {A B : ℕ → ℕ} (h : IsAntiRecurrence a A B) :
    A = antiRecSeq a ∧ B = nonAntiRecSeq a := by
  have hcan := isAntiRecurrence_antiRecSeq hk ha
  have hmain : ∀ n : ℕ, (∀ i < n * k, B i = nonAntiRecSeq a i) ∧
      (∀ m < n, A m = antiRecSeq a m) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ hi ↦ by omega, fun _ hm ↦ by omega⟩
    | succ n ih =>
      rcases ih with ⟨ihB, ihA⟩
      have hB_blk : ∀ r < k, B (n * k + r) = nonAntiRecSeq a (n * k + r) := by
        intro r hr
        induction r using Nat.strong_induction_on with
        | ind r ihr =>
          have hprev : ∀ u < n * k + r, B u = nonAntiRecSeq a u := fun u hu ↦ by
            by_cases hu_old : u < n * k
            · exact ihB u hu_old
            · rw [show u = n * k + (u - n * k) by omega]
              exact ihr (u - n * k) (by omega) (by omega)
          exact le_antisymm
            (le_of_antiRecurrence_prefix hk ha h hcan hr ihA hprev)
            (le_of_antiRecurrence_prefix hk ha hcan h hr
              (fun m hm ↦ (ihA m hm).symm) (fun u hu ↦ (hprev u hu).symm))
      refine ⟨fun i hi ↦ ?_, fun m hm ↦ ?_⟩
      · by_cases hi_old : i < n * k
        · exact ihB i hi_old
        · have hr : i - n * k < k := by rw [Nat.add_mul, one_mul] at hi; omega
          rw [show i = n * k + (i - n * k) by omega]
          exact hB_blk (i - n * k) hr
      · by_cases hmn : m < n
        · exact ihA m hmn
        · obtain rfl : m = n := by omega
          rw [h.eq_sum m, hcan.eq_sum m]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hB_blk j.1 j.2]
  refine ⟨funext fun m ↦ (hmain (m + 1)).2 m (Nat.lt_succ_self m), funext fun i ↦ ?_⟩
  exact (hmain (i / k + 1)).1 i (lt_div_succ_mul (by omega) i)

/-- The first `k` non-anti-recurrence numbers for any positive linear form (`2 ≤ k`) are
`1, 2, ..., k`. -/
theorem nonAntiRecSeq_of_lt {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j)
    {j : ℕ} (hj : j < k) :
    nonAntiRecSeq a j = j + 1 := by
  have hcan := isAntiRecurrence_antiRecSeq hk ha
  have hB_ge : ∀ i, i + 1 ≤ nonAntiRecSeq a i := fun i ↦ by
    have h1 := hcan.strictMono_B.add_le_nat i 0
    have h0 := hcan.one_le_B 0
    simp only [Nat.add_zero] at h1
    omega
  have hA0_gt : k < antiRecSeq a 0 := by
    rw [hcan.eq_sum 0]
    simp only [Nat.zero_mul, Nat.zero_add]
    have hlin : ∑ i : Fin k, (i.1 + 1) ≤ ∑ i : Fin k, a i * nonAntiRecSeq a i.1 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact le_trans (hB_ge i.1) (Nat.le_mul_of_pos_left _ (ha i))
    have hgt : k < ∑ i : Fin k, (i.1 + 1) := by
      calc
        k = ∑ _i : Fin k, 1 := by simp
        _ < ∑ i : Fin k, (i.1 + 1) :=
          Finset.sum_lt_sum (fun i _ ↦ by omega)
            ⟨⟨1, by omega⟩, Finset.mem_univ _, by simp⟩
    omega
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    refine le_antisymm ?_ (hB_ge j)
    by_contra hgt
    push Not at hgt
    have hmem : j + 1 ∈ Set.range (antiRecSeq a) ∪ Set.range (nonAntiRecSeq a) := by
      rw [hcan.union_eq, Set.mem_ofPred_eq]; omega
    rcases hmem with ⟨m, hm_eq⟩ | ⟨u, hu_eq⟩
    · have := hcan.strictMono_A.monotone (Nat.zero_le m); omega
    · by_cases huj : u < j
      · rw [ih u huj (by omega)] at hu_eq; omega
      · have := hcan.strictMono_B.monotone (show j ≤ u by omega); omega

/-- Explicit formula $A_1 = \sum_{j=0}^{k-1} (j + 1) a_j$ for the first anti-recurrence term of
any positive linear form (`2 ≤ k`). -/
theorem antiRecSeq_zero_eq {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j) :
    antiRecSeq a 0 = initTerm a := by
  rw [(isAntiRecurrence_antiRecSeq hk ha).eq_sum 0, initTerm_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.zero_mul, Nat.zero_add, nonAntiRecSeq_of_lt hk ha j.2]
  ring

end ExistenceUniqueness

/-! ### Clergyman's Conjecture, $A_1$-boundedness, and initial lower bound -/

section ConjectureAndBoundedness

/-- **Clergyman's Conjecture**: for every dimension `k ≥ 2` and positive integral vector
`a : Fin k → ℕ`, the shifted difference sequence
`n ↦ (antiRecSeq a n : ℤ) - (kappa a : ℤ) * (n + 1)` is `trace a`-automatic. -/
def ClergymansConjecture : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (a : Fin k → ℕ) (ha : ∀ j, 0 < a j),
    have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
    TauCeti.IsAutomatic (trace a) fun n : ℕ ↦ (antiRecSeq a n : ℤ) - (kappa a : ℤ) * (n + 1)

/-- Definitional unfolding of `ClergymansConjecture`. -/
theorem clergymansConjecture_def :
    ClergymansConjecture =
      (∀ (k : ℕ) (hk : 2 ≤ k) (a : Fin k → ℕ) (ha : ∀ j, 0 < a j),
        have : NeZero (trace a) := ⟨by have := le_trace ha; omega⟩
        TauCeti.IsAutomatic (trace a)
          fun n : ℕ ↦ (antiRecSeq a n : ℤ) - (kappa a : ℤ) * (n + 1)) :=
  (rfl)

/-- A positive linear form `a : Fin k → ℕ` is **$A_1$-bounded** if its first anti-recurrence term
satisfies $A_1 \le (k - 1)\tau + 2$. -/
def IsA1Bounded {k : ℕ} (a : Fin k → ℕ) : Prop :=
  antiRecSeq a 0 ≤ (k - 1) * trace a + 2

/-- Definitional unfolding of `IsA1Bounded`. -/
theorem isA1Bounded_def {k : ℕ} (a : Fin k → ℕ) :
    IsA1Bounded a = (antiRecSeq a 0 ≤ (k - 1) * trace a + 2) :=
  (rfl)

/-- Characterization of `IsA1Bounded a` in terms of the explicit weighted sum `initTerm a`. -/
theorem isA1Bounded_iff_initTerm {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ j, 0 < a j) :
    IsA1Bounded a ↔ initTerm a ≤ (k - 1) * trace a + 2 := by
  rw [isA1Bounded_def, antiRecSeq_zero_eq hk ha]

/-- For a 2-dimensional positive linear form `a = (a 0, a 1)`, `IsA1Bounded a` holds if and only if
`a 1 ≤ 2`. -/
theorem isA1Bounded_two_iff {a : Fin 2 → ℕ} (ha : ∀ j, 0 < a j) :
    IsA1Bounded a ↔ a 1 ≤ 2 := by
  rw [isA1Bounded_iff_initTerm (by decide : 2 ≤ 2) ha, initTerm_def, trace_def,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  omega

private lemma choose_two_eq_sum_fin (k : ℕ) : k.choose 2 = ∑ j : Fin k, j.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Fin.sum_univ_castSucc, ih]
    simp [Nat.add_comm]

/-- For every dimension `k ≥ 2` and positive integral vector `a : Fin k → ℕ`, the initial
anti-recurrence term satisfies $\tau + \binom{k}{2} \le A_1$. -/
theorem trace_add_choose_le_antiRecSeq_zero {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ j, 0 < a j) :
    trace a + k.choose 2 ≤ antiRecSeq a 0 := by
  rw [antiRecSeq_zero_eq hk ha, initTerm_def, trace_def, choose_two_eq_sum_fin,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have haj : 1 ≤ a j := ha j
  calc
    a j + j.1 ≤ a j + j.1 * a j := Nat.add_le_add_left (Nat.le_mul_of_pos_right j.1 haj) _
    _ = (j.1 + 1) * a j := by ring

/-- Sharp characterization of strictness in the initial lower bound:
$\tau + \binom{k}{2} < A_1$ holds if and only if `1 < a j` for some index `j : Fin k` with
`0 < j.1` (equivalently, some coordinate after the first exceeds `1`). -/
theorem trace_add_choose_lt_antiRecSeq_zero_iff {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ j, 0 < a j) :
    trace a + k.choose 2 < antiRecSeq a 0 ↔ ∃ j : Fin k, 0 < j.1 ∧ 1 < a j := by
  rw [antiRecSeq_zero_eq hk ha, initTerm_def, trace_def, choose_two_eq_sum_fin,
    ← Finset.sum_add_distrib]
  have hle : ∀ j : Fin k, a j + j.1 ≤ (j.1 + 1) * a j := fun j ↦ by
    have haj : 1 ≤ a j := ha j
    calc
      a j + j.1 ≤ a j + j.1 * a j := Nat.add_le_add_left (Nat.le_mul_of_pos_right j.1 haj) _
      _ = (j.1 + 1) * a j := by ring
  constructor
  · intro hlt
    by_contra hnot
    push Not at hnot
    have heq : ∑ j : Fin k, (a j + j.1) = ∑ j : Fin k, (j.1 + 1) * a j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · simp [hj0]
      · have haj1 : a j = 1 := le_antisymm (hnot j hjpos) (ha j)
        simp [haj1]; ring
    omega
  · rintro ⟨j, hjpos, haj⟩
    refine Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨j, Finset.mem_univ j, ?_⟩
    have h1 : j.1 < j.1 * a j := by nlinarith
    have h2 : (j.1 + 1) * a j = a j + j.1 * a j := by ring
    omega

/-- Counterexample (`k = 3`, anti-Tribonacci `![1, 1, 1]`): equality $\tau + \binom{3}{2} = A_1$
holds even though `k > 2` (so the vector is not anti-Fibonacci). -/
theorem antiTribonacci_trace_add_choose_eq :
    trace (![1, 1, 1] : Fin 3 → ℕ) + Nat.choose 3 2 =
      antiRecSeq (![1, 1, 1] : Fin 3 → ℕ) 0 := by
  have ha : ∀ j : Fin 3, 0 < (![1, 1, 1] : Fin 3 → ℕ) j := by decide
  rw [antiRecSeq_zero_eq (by decide : 2 ≤ 3) ha, initTerm_def, trace_def]
  decide

/-- Counterexample (`k = 2`, anti-Jacobsthal `![2, 1]`): equality $\tau + \binom{2}{2} = A_1$
holds even though `a 0 = 2 > 1` (so the vector is not anti-Fibonacci). -/
theorem antiJacobsthal_trace_add_choose_eq :
    trace (![2, 1] : Fin 2 → ℕ) + Nat.choose 2 2 =
      antiRecSeq (![2, 1] : Fin 2 → ℕ) 0 := by
  have ha : ∀ j : Fin 2, 0 < (![2, 1] : Fin 2 → ℕ) j := by decide
  rw [antiRecSeq_zero_eq (by decide : 2 ≤ 2) ha, initTerm_def, trace_def]
  decide

/-- Refutation of the strictness clause of `\label{lem:ineq}`: being non-anti-Fibonacci
(`2 < k ∨ ∃ j, 1 < a j`) does not imply $\tau + \binom{k}{2} < A_1$. -/
theorem not_trace_add_choose_lt_antiRecSeq_zero_of_ne_antiFibonacci :
    ¬ ∀ (k : ℕ), 2 ≤ k → ∀ (a : Fin k → ℕ), (∀ j, 0 < a j) →
      (2 < k ∨ ∃ j, 1 < a j) → trace a + k.choose 2 < antiRecSeq a 0 := by
  intro h
  have h3 := h 3 (by decide) ![1, 1, 1] (by decide) (Or.inl (by decide))
  have heq := antiTribonacci_trace_add_choose_eq
  omega

end ConjectureAndBoundedness

end Papers.arxiv_2506_13337
