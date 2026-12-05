module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins,
   "Combinatorial Extensions on Andrews and El Bachraoui's Almost-Distinct Partitions",
   arXiv:2508.17459 (v1), https://arxiv.org/abs/2508.17459v1.
   Original paper copyright (c) 2025 Brian Hopkins, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2508_17459.Defs

/-!
# Almost-Distinct Integer Partitions: Structural Properties and Small-Value Evaluations

This module develops the foundational structural characterizations and concrete small-value
evaluations for the families $S_k(n)$ (`repeatedSmallestDistincts k n`) and $L_k(n)$
(`repeatedLargestDistincts k n`) defined in `Papers.arxiv_2508_17459.Defs`:

- **Extremal-part formulas and multiset decompositions**: proves
  `smallestPart_eq_of_parts_eq_add_replicate`, `largestPart_eq_of_parts_eq_replicate_add`,
  `mem_repeatedSmallestDistincts_iff_exists`, and `mem_repeatedLargestDistincts_iff_exists`.
- **Sub-diagonal vanishing, diagonal singletons, and $k = 1$ base cases**: proves
  `repeatedSmallestDistincts_eq_empty_of_lt`, `repeatedLargestDistincts_eq_empty_of_lt`,
  `repeatedSmallestDistincts_self`, `repeatedLargestDistincts_self`,
  `repeatedSmallestDistincts_one`, and `repeatedLargestDistincts_one`.
- **Worked evaluations of $S_2(8)$, $L_2(8)$, and $q(n)$ ($0 \le n \le 15$)**: explicitly enumerates
  `repeatedSmallestDistincts 2 8` and `repeatedLargestDistincts 2 8`, and computes
  `(Nat.Partition.distincts n).card` for $0 \le n \le 15$ via the bounded-largest-part recurrence
  `distinctsMaxCount`.

## Main declarations

- `Papers.arxiv_2508_17459.smallestPart_eq_of_parts_eq_add_replicate`,
  `Papers.arxiv_2508_17459.largestPart_eq_of_parts_eq_replicate_add`,
  `Papers.arxiv_2508_17459.mem_repeatedSmallestDistincts_iff_exists`,
  `Papers.arxiv_2508_17459.mem_repeatedLargestDistincts_iff_exists`: extremal-part formulas and
  multiset decomposition characterizations of $S_k(n)$ and $L_k(n)$.
- `Papers.arxiv_2508_17459.repeatedSmallestDistincts_eq_empty_of_lt`,
  `Papers.arxiv_2508_17459.repeatedLargestDistincts_eq_empty_of_lt`,
  `Papers.arxiv_2508_17459.repeatedSmallestDistincts_self`,
  `Papers.arxiv_2508_17459.repeatedLargestDistincts_self`,
  `Papers.arxiv_2508_17459.repeatedSmallestDistincts_one`,
  `Papers.arxiv_2508_17459.repeatedLargestDistincts_one`: boundary, diagonal, and $k = 1$
  evaluations.
- `Papers.arxiv_2508_17459.repeatedSmallestDistincts_two_eight`,
  `Papers.arxiv_2508_17459.card_repeatedSmallestDistincts_two_eight`,
  `Papers.arxiv_2508_17459.repeatedLargestDistincts_two_eight`,
  `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_two_eight`: explicit evaluations of
  $S_2(8)$ and $L_2(8)$.
- `Papers.arxiv_2508_17459.card_distincts_zero`,
  `Papers.arxiv_2508_17459.card_distincts_one_to_fifteen`: evaluations of $q(n) = |Q(n)|$ for
  $0 \le n \le 15$.

## Source correspondence

Source file: `AEBx.tex` (`arXiv:2508.17459v1`):

- Section 1, inline remarks following Definition 1 (line 45):
  `repeatedSmallestDistincts_one`, `repeatedSmallestDistincts_two_eight`,
  `card_repeatedSmallestDistincts_two_eight`.
- Section 3, inline remarks following Definition 2 (line 177):
  `repeatedLargestDistincts_one`, `repeatedLargestDistincts_two_eight`,
  `card_repeatedLargestDistincts_two_eight`.

## Formalization notes

- In `arXiv:2508.17459v1`, Section 1 (line 45), the illustrative example immediately following
  Definition 1 writes $S_2(8) = \{(6,1,1), (4,4), (4,2,2))\}$, omitting the fourth partition
  $(4, 2, 1, 1)$ of $8$, whose smallest part $1$ occurs twice and whose other parts $4$ and $2$
  are distinct (note that $(4, 2, 1, 1) \in S_2(8)$ does appear later in Table 2 on line 131, and
  matches $s_2(8) = 2q(7) - q(8) = 2 \cdot 5 - 6 = 4$). The complete four-element evaluation is
  formalized in `repeatedSmallestDistincts_two_eight` and
  `card_repeatedSmallestDistincts_two_eight`.
-/

public section

namespace Papers.arxiv_2508_17459

open Nat.Partition

/-! ### Extremal-Part Formulas and Multiset Decompositions -/

/-- If `p.parts = r + Multiset.replicate k m` with `1 ≤ k`, `0 < m`, and every element of `r` at
least `m`, then `p.smallestPart = m`. -/
theorem smallestPart_eq_of_parts_eq_add_replicate {n k m : ℕ} {p : n.Partition}
    {r : Multiset ℕ} (hk : 1 ≤ k) (hm : 0 < m) (hr : ∀ a ∈ r, m ≤ a)
    (hp : p.parts = r + Multiset.replicate k m) : p.smallestPart = m := by
  rw [smallestPart_eq_iff hm, hp]
  refine ⟨Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)), ?_⟩
  intro a ha
  rcases Multiset.mem_add.mp ha with har | harep
  · exact hr a har
  · rw [(Multiset.mem_replicate.mp harep).2]

/-- If `p.parts = Multiset.replicate k m + r` with `1 ≤ k`, `0 < m`, and every element of `r` at
most `m`, then `p.largestPart = m`. -/
theorem largestPart_eq_of_parts_eq_replicate_add {n k m : ℕ} {p : n.Partition}
    {r : Multiset ℕ} (hk : 1 ≤ k) (hm : 0 < m) (hr : ∀ a ∈ r, a ≤ m)
    (hp : p.parts = Multiset.replicate k m + r) : p.largestPart = m := by
  rw [largestPart_eq_iff hm, hp]
  refine ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)), ?_⟩
  intro a ha
  rcases Multiset.mem_add.mp ha with harep | har
  · rw [(Multiset.mem_replicate.mp harep).2]
  · exact hr a har

/-- For `1 ≤ k`, a partition `p` of `n` belongs to `repeatedSmallestDistincts k n` if and only if
its parts decompose as `r + Multiset.replicate k m` for some `m > 0` and duplicate-free multiset
`r` whose parts are all strictly greater than `m`. -/
theorem mem_repeatedSmallestDistincts_iff_exists {k n : ℕ} (hk : 1 ≤ k) {p : n.Partition} :
    p ∈ repeatedSmallestDistincts k n ↔
      ∃ m > 0, ∃ r : Multiset ℕ,
        r.Nodup ∧ (∀ a ∈ r, m < a) ∧ p.parts = r + Multiset.replicate k m := by
  rw [mem_repeatedSmallestDistincts]
  constructor
  · rintro ⟨hn, hcount, hother⟩
    refine ⟨p.smallestPart, smallestPart_pos hn p, p.parts.filter (· ≠ p.smallestPart),
      ?_, ?_, ?_⟩
    · rw [Multiset.nodup_iff_count_le_one]
      intro a
      rw [Multiset.count_filter]
      split_ifs with ha
      · by_cases hmem : a ∈ p.parts
        · rw [hother a hmem ha]
        · rw [Multiset.count_eq_zero_of_notMem hmem]
          omega
      · omega
    · intro a ha
      obtain ⟨hamem, hane⟩ := Multiset.mem_filter.mp ha
      exact lt_of_le_of_ne (smallestPart_le_of_mem hamem) hane.symm
    · ext a
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
      by_cases ha : a = p.smallestPart
      · subst ha
        simp [hcount]
      · simp [ha, Ne.symm ha]
  · rintro ⟨m, hm, r, hr_nodup, hr_gt, hp⟩
    have hmin : p.smallestPart = m :=
      smallestPart_eq_of_parts_eq_add_replicate hk hm (fun a ha ↦ (hr_gt a ha).le) hp
    have hm_mem : m ∈ p.parts := by
      rw [hp]
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    have hm_notMem : m ∉ r := fun hmr ↦ (lt_irrefl m) (hr_gt m hmr)
    refine ⟨hm.trans_le (p.le_of_mem_parts hm_mem), ?_, ?_⟩
    · rw [hmin, hp, Multiset.count_add, Multiset.count_eq_zero_of_notMem hm_notMem,
        Multiset.count_replicate_self, zero_add]
    · intro a ha hne
      rw [hmin] at hne
      rw [hp] at ha ⊢
      have har : a ∈ r := by
        rcases Multiset.mem_add.mp ha with har | harep
        · exact har
        · exact False.elim (hne (Multiset.mem_replicate.mp harep).2)
      simp only [Multiset.count_add, Multiset.count_eq_one_of_mem hr_nodup har,
        Multiset.count_replicate, Ne.symm hne, ↓reduceIte, add_zero]

/-- For `1 ≤ k`, a partition `p` of `n` belongs to `repeatedLargestDistincts k n` if and only if
its parts decompose as `Multiset.replicate k m + r` for some `m > 0` and duplicate-free multiset
`r` whose parts are all strictly less than `m`. -/
theorem mem_repeatedLargestDistincts_iff_exists {k n : ℕ} (hk : 1 ≤ k) {p : n.Partition} :
    p ∈ repeatedLargestDistincts k n ↔
      ∃ m > 0, ∃ r : Multiset ℕ,
        r.Nodup ∧ (∀ a ∈ r, a < m) ∧ p.parts = Multiset.replicate k m + r := by
  rw [mem_repeatedLargestDistincts]
  constructor
  · rintro ⟨hn, hcount, hother⟩
    refine ⟨p.largestPart, largestPart_pos hn p, p.parts.filter (· ≠ p.largestPart),
      ?_, ?_, ?_⟩
    · rw [Multiset.nodup_iff_count_le_one]
      intro a
      rw [Multiset.count_filter]
      split_ifs with ha
      · by_cases hmem : a ∈ p.parts
        · rw [hother a hmem ha]
        · rw [Multiset.count_eq_zero_of_notMem hmem]
          omega
      · omega
    · intro a ha
      obtain ⟨hamem, hane⟩ := Multiset.mem_filter.mp ha
      exact lt_of_le_of_ne (le_largestPart_of_mem hamem) hane
    · ext a
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
      by_cases ha : a = p.largestPart
      · subst ha
        simp [hcount]
      · simp [ha, Ne.symm ha]
  · rintro ⟨m, hm, r, hr_nodup, hr_lt, hp⟩
    have hmax : p.largestPart = m :=
      largestPart_eq_of_parts_eq_replicate_add hk hm (fun a ha ↦ (hr_lt a ha).le) hp
    have hm_mem : m ∈ p.parts := by
      rw [hp]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    have hm_notMem : m ∉ r := fun hmr ↦ (lt_irrefl m) (hr_lt m hmr)
    refine ⟨hm.trans_le (p.le_of_mem_parts hm_mem), ?_, ?_⟩
    · rw [hmax, hp, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero_of_notMem hm_notMem, add_zero]
    · intro a ha hne
      rw [hmax] at hne
      rw [hp] at ha ⊢
      have har : a ∈ r := by
        rcases Multiset.mem_add.mp ha with harep | har
        · exact False.elim (hne (Multiset.mem_replicate.mp harep).2)
        · exact har
      simp only [Multiset.count_add, Multiset.count_replicate, Ne.symm hne, ↓reduceIte,
        Multiset.count_eq_one_of_mem hr_nodup har, zero_add]

/-! ### Sub-Diagonal Vanishing, Diagonal Singletons, and the `k = 1` Base Case -/

/-- When `1 ≤ k` and `n < k`, no partition of `n` has its smallest part repeated `k` times. -/
theorem repeatedSmallestDistincts_eq_empty_of_lt {k n : ℕ} (hk : 1 ≤ k) (h : n < k) :
    repeatedSmallestDistincts k n = ∅ := by
  ext p
  simp only [Finset.notMem_empty, iff_false]
  intro hp
  obtain ⟨m, hm, r, _, _, hparts⟩ := (mem_repeatedSmallestDistincts_iff_exists hk).mp hp
  have hsum : (r + Multiset.replicate k m).sum = n := hparts ▸ p.parts_sum
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hkm : k ≤ k * m := Nat.le_mul_of_pos_right k hm
  omega

/-- When `1 ≤ k` and `n < k`, no partition of `n` has its largest part repeated `k` times. -/
theorem repeatedLargestDistincts_eq_empty_of_lt {k n : ℕ} (hk : 1 ≤ k) (h : n < k) :
    repeatedLargestDistincts k n = ∅ := by
  ext p
  simp only [Finset.notMem_empty, iff_false]
  intro hp
  obtain ⟨m, hm, r, _, _, hparts⟩ := (mem_repeatedLargestDistincts_iff_exists hk).mp hp
  have hsum : (Multiset.replicate k m + r).sum = n := hparts ▸ p.parts_sum
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hkm : k ≤ k * m := Nat.le_mul_of_pos_right k hm
  omega

/-- For `1 ≤ k`, the unique partition of `k` in `repeatedSmallestDistincts k k` is the all-ones
partition `(1^k)`. -/
theorem repeatedSmallestDistincts_self {k : ℕ} (hk : 1 ≤ k) :
    repeatedSmallestDistincts k k = {TauCeti.Nat.Partition.ones k} := by
  ext p
  rw [mem_repeatedSmallestDistincts_iff_exists hk, Finset.mem_singleton]
  constructor
  · rintro ⟨m, hm, r, _, hr_gt, hparts⟩
    have hsum : (r + Multiset.replicate k m).sum = k := hparts ▸ p.parts_sum
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
    have hm1 : m = 1 := by
      by_contra hne
      have hm2 : 2 ≤ m := by omega
      have hkm : k * 2 ≤ k * m := Nat.mul_le_mul_left k hm2
      omega
    subst hm1
    have hr0 : r = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun a ha ↦ ?_
      have hlt := hr_gt a ha
      have hle := Multiset.le_sum_of_mem ha
      omega
    subst hr0
    apply Nat.Partition.ext
    rw [hparts, zero_add, TauCeti.Nat.Partition.ones_parts]
  · rintro rfl
    exact ⟨1, Nat.one_pos, 0, Multiset.nodup_zero, by simp, by simp⟩

/-- For `1 ≤ k`, the unique partition of `k` in `repeatedLargestDistincts k k` is the all-ones
partition `(1^k)`. -/
theorem repeatedLargestDistincts_self {k : ℕ} (hk : 1 ≤ k) :
    repeatedLargestDistincts k k = {TauCeti.Nat.Partition.ones k} := by
  ext p
  rw [mem_repeatedLargestDistincts_iff_exists hk, Finset.mem_singleton]
  constructor
  · rintro ⟨m, hm, r, _, hr_lt, hparts⟩
    have hsum : (Multiset.replicate k m + r).sum = k := hparts ▸ p.parts_sum
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
    have hm1 : m = 1 := by
      by_contra hne
      have hm2 : 2 ≤ m := by omega
      have hkm : k * 2 ≤ k * m := Nat.mul_le_mul_left k hm2
      omega
    subst hm1
    have hr0 : r = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun a ha ↦ ?_
      have hpos : 0 < a := p.parts_pos (hparts ▸ Multiset.mem_add.mpr (Or.inr ha))
      have hlt := hr_lt a ha
      omega
    subst hr0
    apply Nat.Partition.ext
    rw [hparts, add_zero, TauCeti.Nat.Partition.ones_parts]
  · rintro rfl
    exact ⟨1, Nat.one_pos, 0, Multiset.nodup_zero, by simp, by simp⟩

/-- For `1 ≤ n`, requiring the smallest part to have multiplicity `1` and all other parts to have
multiplicity `1` recovers the strict partitions `distincts n`. -/
theorem repeatedSmallestDistincts_one {n : ℕ} (hn : 1 ≤ n) :
    repeatedSmallestDistincts 1 n = distincts n := by
  ext p
  simp only [mem_repeatedSmallestDistincts, distincts, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨_, hmin, hother⟩
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    by_cases hmem : a ∈ p.parts
    · by_cases ha : a = p.smallestPart
      · rw [ha, hmin]
      · rw [hother a hmem ha]
    · rw [Multiset.count_eq_zero_of_notMem hmem]
      omega
  · intro hnodup
    refine ⟨hn, Multiset.count_eq_one_of_mem hnodup (smallestPart_mem_parts hn p), ?_⟩
    intro a ha _
    exact Multiset.count_eq_one_of_mem hnodup ha

/-- For `1 ≤ n`, requiring the largest part to have multiplicity `1` and all other parts to have
multiplicity `1` recovers the strict partitions `distincts n`. -/
theorem repeatedLargestDistincts_one {n : ℕ} (hn : 1 ≤ n) :
    repeatedLargestDistincts 1 n = distincts n := by
  ext p
  simp only [mem_repeatedLargestDistincts, distincts, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨_, hmax, hother⟩
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    by_cases hmem : a ∈ p.parts
    · by_cases ha : a = p.largestPart
      · rw [ha, hmax]
      · rw [hother a hmem ha]
    · rw [Multiset.count_eq_zero_of_notMem hmem]
      omega
  · intro hnodup
    refine ⟨hn, Multiset.count_eq_one_of_mem hnodup (largestPart_mem_parts hn p), ?_⟩
    intro a ha _
    exact Multiset.count_eq_one_of_mem hnodup ha

/-! ### Explicit Worked Evaluations of `S_2(8)` and `L_2(8)` -/

private theorem strict_sorted_of_nodup {r : Multiset ℕ} (hr : r.Nodup) :
    (r.sort (· ≥ ·)).Pairwise (· > ·) := by
  have hge := Multiset.pairwise_sort r (· ≥ ·)
  have hnd : (r.sort (· ≥ ·)).Nodup := Multiset.coe_nodup.mp (by rwa [Multiset.sort_eq])
  rw [List.Nodup] at hnd
  exact (hge.and hnd).imp fun {a b} h ↦ lt_of_le_of_ne h.1 h.2.symm

/-- Explicit evaluation of $S_2(8)$: the partitions of `8` whose smallest part occurs twice and
whose remaining parts are distinct are `(6, 1, 1)`, `(4, 4)`, `(4, 2, 2)`, and `(4, 2, 1, 1)`. -/
theorem repeatedSmallestDistincts_two_eight :
    repeatedSmallestDistincts 2 8 =
      {mkOfPosList 8 [6, 1, 1] (by decide) (by decide),
       mkOfPosList 8 [4, 4] (by decide) (by decide),
       mkOfPosList 8 [4, 2, 2] (by decide) (by decide),
       mkOfPosList 8 [4, 2, 1, 1] (by decide) (by decide)} := by
  ext p
  rw [mem_repeatedSmallestDistincts_iff_exists (by omega : 1 ≤ 2)]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨m, hm, r, hr_nodup, hr_gt, hparts⟩
    have hsum : (r.sort (· ≥ ·)).sum + 2 * m = 8 := by
      have hp_sum : (r + Multiset.replicate 2 m).sum = 8 := hparts ▸ p.parts_sum
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hp_sum
      have hsort_sum : (r.sort (· ≥ ·)).sum = r.sum := by
        rw [← Multiset.sum_coe, Multiset.sort_eq]
      omega
    have hstrict : (r.sort (· ≥ ·)).Pairwise (· > ·) := strict_sorted_of_nodup hr_nodup
    have hgt : ∀ a ∈ r.sort (· ≥ ·), m < a := fun a ha ↦ hr_gt a ((Multiset.mem_sort _).mp ha)
    have hparts' : p.parts = (r.sort (· ≥ ·) : Multiset ℕ) + (List.replicate 2 m : List ℕ) := by
      rw [Multiset.sort_eq, Multiset.coe_replicate, hparts]
    generalize r.sort (· ≥ ·) = l at hsum hstrict hgt hparts'
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · simp only [List.sum_nil, zero_add] at hsum
      have hm4 : m = 4 := by omega
      subst hm4
      right; left
      exact Nat.Partition.ext (by rw [hparts', mkOfPosList_parts]; rfl)
    · simp only [List.sum_cons, List.sum_nil, List.mem_singleton, forall_eq] at hsum hgt
      have hcases : (m = 1 ∧ a = 6) ∨ (m = 2 ∧ a = 4) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        exact Nat.Partition.ext (by rw [hparts', mkOfPosList_parts]; rfl)
      · right; right; left
        exact Nat.Partition.ext (by rw [hparts', mkOfPosList_parts]; rfl)
    · simp only [List.sum_cons, List.sum_nil, List.pairwise_cons, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil,
        and_true] at hsum hstrict hgt
      have hvals : m = 1 ∧ b = 2 ∧ a = 4 := by omega
      rcases hvals with ⟨rfl, rfl, rfl⟩
      right; right; right
      exact Nat.Partition.ext (by rw [hparts', mkOfPosList_parts]; rfl)
    · simp only [List.sum_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
        at hsum hstrict hgt
      omega
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨1, by omega, ([6] : List ℕ), by decide, by decide, ?_⟩
      rw [mkOfPosList_parts, ← Multiset.coe_replicate]
      rfl
    · refine ⟨4, by omega, ([] : List ℕ), by decide, by decide, ?_⟩
      rw [mkOfPosList_parts, ← Multiset.coe_replicate]
      rfl
    · refine ⟨2, by omega, ([4] : List ℕ), by decide, by decide, ?_⟩
      rw [mkOfPosList_parts, ← Multiset.coe_replicate]
      rfl
    · refine ⟨1, by omega, ([4, 2] : List ℕ), by decide, by decide, ?_⟩
      rw [mkOfPosList_parts, ← Multiset.coe_replicate]
      rfl

/-- The finset $S_2(8)$ has cardinality `4`. -/
theorem card_repeatedSmallestDistincts_two_eight :
    (repeatedSmallestDistincts 2 8).card = 4 := by
  rw [repeatedSmallestDistincts_two_eight]
  decide

/-- Explicit evaluation of $L_2(8)$: the partitions of `8` whose largest part occurs twice and
whose remaining parts are distinct are `(4, 4)` and `(3, 3, 2)`. -/
theorem repeatedLargestDistincts_two_eight :
    repeatedLargestDistincts 2 8 =
      {mkOfPosList 8 [4, 4] (by decide) (by decide),
       mkOfPosList 8 [3, 3, 2] (by decide) (by decide)} := by
  ext p
  rw [mem_repeatedLargestDistincts_iff_exists (by omega : 1 ≤ 2)]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨m, hm, r, hr_nodup, hr_lt, hparts⟩
    have hsum : 2 * m + (r.sort (· ≥ ·)).sum = 8 := by
      have hp_sum : (Multiset.replicate 2 m + r).sum = 8 := hparts ▸ p.parts_sum
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hp_sum
      have hsort_sum : (r.sort (· ≥ ·)).sum = r.sum := by
        rw [← Multiset.sum_coe, Multiset.sort_eq]
      omega
    have hstrict : (r.sort (· ≥ ·)).Pairwise (· > ·) := strict_sorted_of_nodup hr_nodup
    have hlt : ∀ a ∈ r.sort (· ≥ ·), 0 < a ∧ a < m := by
      intro a ha
      have har : a ∈ r := (Multiset.mem_sort _).mp ha
      exact ⟨p.parts_pos (hparts ▸ Multiset.mem_add.mpr (Or.inr har)), hr_lt a har⟩
    have hparts' : p.parts = (List.replicate 2 m : List ℕ) + (r.sort (· ≥ ·) : Multiset ℕ) := by
      rw [Multiset.sort_eq, Multiset.coe_replicate, hparts]
    generalize r.sort (· ≥ ·) = l at hsum hstrict hlt hparts'
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp only [List.sum_nil, add_zero] at hsum
      have hm4 : m = 4 := by omega
      subst hm4
      left
      exact Nat.Partition.ext (by rw [hparts', mkOfPosList_parts]; rfl)
    · simp only [List.sum_cons, List.sum_nil, List.mem_singleton, forall_eq] at hsum hlt
      have hvals : m = 3 ∧ a = 2 := by omega
      rcases hvals with ⟨rfl, rfl⟩
      right
      exact Nat.Partition.ext (by rw [hparts', mkOfPosList_parts]; rfl)
    · simp only [List.sum_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
        at hsum hstrict hlt
      omega
  · rintro (rfl | rfl)
    · refine ⟨4, by omega, ([] : List ℕ), by decide, by decide, ?_⟩
      rw [mkOfPosList_parts, ← Multiset.coe_replicate]
      rfl
    · refine ⟨3, by omega, ([2] : List ℕ), by decide, by decide, ?_⟩
      rw [mkOfPosList_parts, ← Multiset.coe_replicate]
      rfl

/-- The finset $L_2(8)$ has cardinality `2`. -/
theorem card_repeatedLargestDistincts_two_eight :
    (repeatedLargestDistincts 2 8).card = 2 := by
  rw [repeatedLargestDistincts_two_eight]
  decide

/-! ### Fast Recurrence Computation of `(distincts n).card` for `0 ≤ n ≤ 15` -/

private def boundedDistincts (n m : ℕ) : Finset n.Partition :=
  (distincts n).filter fun p ↦ ∀ a ∈ p.parts, a ≤ m

private theorem boundedDistincts_self (n : ℕ) :
    boundedDistincts n n = distincts n := by
  rw [boundedDistincts, Finset.filter_true_of_mem]
  intro p _ a ha
  exact p.le_of_mem_parts ha

private theorem card_boundedDistincts_zero_zero :
    (boundedDistincts 0 0).card = 1 := by
  have heq : boundedDistincts 0 0 = {default} := by
    ext p
    simp [boundedDistincts, distincts, Subsingleton.elim p default]
  rw [heq, Finset.card_singleton]

private theorem card_boundedDistincts_succ_zero (n : ℕ) :
    (boundedDistincts (n + 1) 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [boundedDistincts, Finset.mem_filter] at hp
  have hzero : p.parts = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun a ha ↦ ?_
    have hpos := p.parts_pos ha
    have hle := hp.2 a ha
    omega
  have hsum := p.parts_sum
  rw [hzero, Multiset.sum_zero] at hsum
  omega

private theorem filter_notMem_boundedDistincts_succ (n m : ℕ) :
    (boundedDistincts n (m + 1)).filter (fun p ↦ m + 1 ∉ p.parts) = boundedDistincts n m := by
  ext p
  simp only [boundedDistincts, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hd, hle⟩, hnotMem⟩
    refine ⟨hd, fun a ha ↦ ?_⟩
    have h1 := hle a ha
    have hne : a ≠ m + 1 := fun h ↦ hnotMem (h ▸ ha)
    omega
  · rintro ⟨hd, hle⟩
    refine ⟨⟨hd, fun a ha ↦ Nat.le_succ_of_le (hle a ha)⟩, fun hmem ↦ ?_⟩
    have := hle (m + 1) hmem
    omega

private theorem card_filter_mem_boundedDistincts_succ (n m : ℕ) :
    ((boundedDistincts n (m + 1)).filter (fun p ↦ m + 1 ∈ p.parts)).card =
      if m + 1 ≤ n then (boundedDistincts (n - (m + 1)) m).card else 0 := by
  split_ifs with hmn
  · symm
    let e := partitionWithPartEquiv (Nat.le_add_left 1 m) hmn
    refine Finset.card_bij (fun q _ ↦ (e.symm q).1) ?_ ?_ ?_
    · intro q hq
      simp only [boundedDistincts, distincts, Finset.mem_filter, Finset.mem_univ,
        true_and] at hq ⊢
      have hparts : (e.symm q).1.parts = (m + 1) ::ₘ q.parts :=
        partitionWithPartEquiv_symm_apply_parts (Nat.le_add_left 1 m) hmn q
      rw [hparts]
      have hnotMem : m + 1 ∉ q.parts := fun hm ↦ by
        have := hq.2 (m + 1) hm
        omega
      refine ⟨⟨Multiset.nodup_cons.mpr ⟨hnotMem, hq.1⟩, ?_⟩, Multiset.mem_cons_self _ _⟩
      intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | haq
      · exact le_rfl
      · exact Nat.le_succ_of_le (hq.2 a haq)
    · intro q₁ _ q₂ _ heq
      exact e.symm.injective (Subtype.ext heq)
    · intro p hp
      simp only [boundedDistincts, distincts, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      obtain ⟨⟨hnd, hle⟩, hmem⟩ := hp
      refine ⟨e ⟨p, hmem⟩, ?_, by simp [e]⟩
      simp only [boundedDistincts, distincts, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcons : (m + 1) ::ₘ (e ⟨p, hmem⟩).parts = p.parts := by
        have hsymm : (e.symm (e ⟨p, hmem⟩)).1 = p := by simp [e]
        calc (m + 1) ::ₘ (e ⟨p, hmem⟩).parts
            = (e.symm (e ⟨p, hmem⟩)).1.parts :=
              (partitionWithPartEquiv_symm_apply_parts (Nat.le_add_left 1 m) hmn _).symm
          _ = p.parts := congrArg Nat.Partition.parts hsymm
      obtain ⟨hnotMem, hnd'⟩ := Multiset.nodup_cons.mp (hcons ▸ hnd)
      refine ⟨hnd', fun a ha ↦ ?_⟩
      have hap : a ∈ p.parts := hcons ▸ Multiset.mem_cons_of_mem ha
      have h1 := hle a hap
      have hne : a ≠ m + 1 := fun h ↦ hnotMem (h ▸ ha)
      omega
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Finset.mem_filter] at hp
    exact hmn (p.le_of_mem_parts hp.2)

private theorem card_boundedDistincts_eq_distinctsMaxCount (n m : ℕ) :
    (boundedDistincts n m).card = distinctsMaxCount n m := by
  induction m generalizing n with
  | zero =>
    rcases n with _ | n
    · exact card_boundedDistincts_zero_zero
    · exact card_boundedDistincts_succ_zero n
  | succ m ih =>
    have hsplit :=
      (Finset.card_filter_add_card_filter_not (s := boundedDistincts n (m + 1))
        (p := fun p : n.Partition ↦ m + 1 ∈ p.parts)).symm
    rw [filter_notMem_boundedDistincts_succ, card_filter_mem_boundedDistincts_succ] at hsplit
    rw [hsplit, Nat.add_comm _ (boundedDistincts n m).card, distinctsMaxCount_succ_right, ih]
    split_ifs
    · rw [ih]
    · rfl

private theorem card_distincts_eq_distinctsMaxCount (n : ℕ) :
    (distincts n).card = distinctsMaxCount n n := by
  rw [← boundedDistincts_self n, card_boundedDistincts_eq_distinctsMaxCount]

/-- The empty partition is the unique strict partition of `0`, so `(distincts 0).card = 1`. -/
theorem card_distincts_zero : (distincts 0).card = 1 :=
  card_distincts_eq_distinctsMaxCount 0

/-- Exact values of $q(n) = |Q(n)| = (\mathrm{distincts}\; n).\mathrm{card}$ for
$1 \le n \le 15$. -/
theorem card_distincts_one_to_fifteen :
    (distincts 1).card = 1 ∧ (distincts 2).card = 1 ∧ (distincts 3).card = 2 ∧
      (distincts 4).card = 2 ∧ (distincts 5).card = 3 ∧ (distincts 6).card = 4 ∧
      (distincts 7).card = 5 ∧ (distincts 8).card = 6 ∧ (distincts 9).card = 8 ∧
      (distincts 10).card = 10 ∧ (distincts 11).card = 12 ∧ (distincts 12).card = 15 ∧
      (distincts 13).card = 18 ∧ (distincts 14).card = 22 ∧ (distincts 15).card = 27 := by
  simp only [card_distincts_eq_distinctsMaxCount]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Papers.arxiv_2508_17459
