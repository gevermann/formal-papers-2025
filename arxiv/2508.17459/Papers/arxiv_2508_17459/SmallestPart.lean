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

public import Papers.arxiv_2508_17459.Structure

/-!
# Repeated Smallest Part Bijections and Recurrence

This module formalizes the combinatorial bijections and general recurrence identity for the
repeated-smallest-part partition family $S_k(n)$
(`Papers.arxiv_2508_17459.repeatedSmallestDistincts k n`):

- **Smallest-part union split**: decomposes $S_k(n) \cup S_{k-1}(n)$ into the disjoint subsets
  $C(n)$ (`Papers.arxiv_2508_17459.smallestOneUnion k n`, partitions with smallest part $1$) and
  $D(n)$ (`Papers.arxiv_2508_17459.smallestGtOneUnion k n`, partitions with smallest part
  strictly greater than $1$), specializing at $k = 2$ for $n \ge 1$ to the split
  $A(n) \sqcup B(n) = S_2(n) \cup Q(n)$.
- **Combinatorial bijections and general recurrence**: constructs explicit equivalences
  `Papers.arxiv_2508_17459.smallestOneUnionEquiv` ($C(n) \simeq Q(n - k + 1)$) and
  `Papers.arxiv_2508_17459.smallestGtOneUnionEquiv` ($D(n) \simeq S_{k-1}(n - k + 1)$) for
  $2 \le k \le n$, classifies the preimage fibers of $S_k(n)$ and $S_{k-1}(n)$ under both
  equivalences, establishes the $k = 2$ specializations $A(n) \simeq Q(n - 1)$,
  $B(n) \simeq Q(n - 1)$, and $A(n) \simeq B(n)$, and deduces the general recurrence
  $s_k(n) = -s_{k-1}(n) + s_{k-1}(n - k + 1) + q(n - k + 1)$ for $2 \le k \le n$.

Closed $q(n)$ expansions, distinct-partition inequalities, worked table evaluations, and source
counterexamples are developed in `Papers.arxiv_2508_17459.SmallestPartBounds`.

## Main declarations

- `Papers.arxiv_2508_17459.smallestOneUnion`,
  `Papers.arxiv_2508_17459.smallestOneUnion_def`,
  `Papers.arxiv_2508_17459.mem_smallestOneUnion`,
  `Papers.arxiv_2508_17459.smallestGtOneUnion`,
  `Papers.arxiv_2508_17459.smallestGtOneUnion_def`,
  `Papers.arxiv_2508_17459.mem_smallestGtOneUnion`,
  `Papers.arxiv_2508_17459.disjoint_smallestOneUnion_smallestGtOneUnion`,
  `Papers.arxiv_2508_17459.smallestOneUnion_union_smallestGtOneUnion`,
  `Papers.arxiv_2508_17459.smallestOneUnion_two_eq`,
  `Papers.arxiv_2508_17459.smallestGtOneUnion_two_eq`,
  `Papers.arxiv_2508_17459.smallestOneUnion_two_union_smallestGtOneUnion_two`,
  `Papers.arxiv_2508_17459.mem_union_and_smallestPart_eq_iff`: decomposition and multiset
  characterization of $S_k(n) \cup S_{k-1}(n)$ according to smallest part.
- `Papers.arxiv_2508_17459.smallestOneUnionEquiv`,
  `Papers.arxiv_2508_17459.smallestOneUnionEquiv_apply_parts`,
  `Papers.arxiv_2508_17459.smallestOneUnionEquiv_symm_apply_parts`,
  `Papers.arxiv_2508_17459.symm_mem_repeatedSmallestDistincts_of_one`,
  `Papers.arxiv_2508_17459.symm_mem_repeatedSmallestDistincts_pred_of_one`,
  `Papers.arxiv_2508_17459.smallestGtOneUnionEquiv`,
  `Papers.arxiv_2508_17459.smallestGtOneUnionEquiv_apply_parts`,
  `Papers.arxiv_2508_17459.smallestGtOneUnionEquiv_symm_apply_parts`,
  `Papers.arxiv_2508_17459.symm_mem_repeatedSmallestDistincts_of_gt_one`,
  `Papers.arxiv_2508_17459.symm_mem_repeatedSmallestDistincts_pred_of_gt_one`: combinatorial
  bijections $C(n) \simeq Q(n - k + 1)$ and $D(n) \simeq S_{k-1}(n - k + 1)$ for $2 \le k \le n$
  and their preimage fiber classifications in $S_k(n)$ and $S_{k-1}(n)$.
- `Papers.arxiv_2508_17459.smallestOneUnionTwoEquiv`,
  `Papers.arxiv_2508_17459.smallestOneUnionTwoEquiv_apply_parts`,
  `Papers.arxiv_2508_17459.smallestOneUnionTwoEquiv_symm_apply_parts`,
  `Papers.arxiv_2508_17459.smallestGtOneUnionTwoEquiv`,
  `Papers.arxiv_2508_17459.smallestGtOneUnionTwoEquiv_apply_parts`,
  `Papers.arxiv_2508_17459.smallestGtOneUnionTwoEquiv_symm_apply_parts`,
  `Papers.arxiv_2508_17459.smallestOneUnionTwoEquivGtOne`,
  `Papers.arxiv_2508_17459.smallestOneUnionTwoEquivGtOne_def`,
  `Papers.arxiv_2508_17459.card_smallestOneUnion_two_eq_card_smallestGtOneUnion_two`: $k = 2$
  bijections $A(n) \simeq Q(n - 1)$, $B(n) \simeq Q(n - 1)$, and $A(n) \simeq B(n)$ for $n \ge 2$.
- `Papers.arxiv_2508_17459.card_repeatedSmallestDistincts_add_pred`,
  `Papers.arxiv_2508_17459.card_repeatedSmallestDistincts_sub_eq`: general recurrence for
  $s_k(n)$ ($2 \le k \le n$).

## Source correspondence

Source file: `AEBx.tex` (`arXiv:2508.17459v1`):

- Section 2, combinatorial proof of `\eqref{cor5a}` and equinumerosity remark (lines 74--87):
  `smallestOneUnion_two_eq`, `smallestGtOneUnion_two_eq`,
  `smallestOneUnion_two_union_smallestGtOneUnion_two`, `smallestOneUnionTwoEquiv`,
  `smallestGtOneUnionTwoEquiv`, `smallestOneUnionTwoEquivGtOne`,
  `card_smallestOneUnion_two_eq_card_smallestGtOneUnion_two`.
- Section 2, Theorem 2 (`\label{genSn}`, lines 107--122):
  `smallestOneUnion`, `smallestGtOneUnion`, `disjoint_smallestOneUnion_smallestGtOneUnion`,
  `smallestOneUnion_union_smallestGtOneUnion`, `smallestOneUnionEquiv`,
  `symm_mem_repeatedSmallestDistincts_of_one`,
  `symm_mem_repeatedSmallestDistincts_pred_of_one`,
  `smallestGtOneUnionEquiv`,
  `symm_mem_repeatedSmallestDistincts_of_gt_one`,
  `symm_mem_repeatedSmallestDistincts_pred_of_gt_one`,
  `card_repeatedSmallestDistincts_add_pred`,
  `card_repeatedSmallestDistincts_sub_eq`.

## Formalization notes

- **Section 2, proof conclusion of Theorem 2 (line 121)**: `arXiv:2508.17459v1` contains a minor
  display slip writing $s_{k-1}(n - k - 1)$ for $s_{k-1}(n - k + 1)$ when restating Theorem 2's
  identity (correctly stated with $n - k + 1$ on lines 109 and 114).
-/

public section

namespace Papers.arxiv_2508_17459

open Nat.Partition

/-! ### Decomposition of $S_k(n) \cup S_{k-1}(n)$ by Smallest Part -/

/-- The subset $C(n) \subseteq S_k(n) \cup S_{k-1}(n)$ of partitions in the union whose smallest
part equals `1` (denoted $A(n)$ in the $k = 2$ case). -/
def smallestOneUnion (k n : ℕ) : Finset n.Partition :=
  (repeatedSmallestDistincts k n ∪ repeatedSmallestDistincts (k - 1) n).filter
    fun p ↦ p.smallestPart = 1

/-- Definitional unfolding of `smallestOneUnion`. -/
theorem smallestOneUnion_def (k n : ℕ) :
    smallestOneUnion k n =
      (repeatedSmallestDistincts k n ∪ repeatedSmallestDistincts (k - 1) n).filter
        fun p ↦ p.smallestPart = 1 := by
  rfl

@[simp, grind =]
theorem mem_smallestOneUnion {k n : ℕ} {p : n.Partition} :
    p ∈ smallestOneUnion k n ↔
      (p ∈ repeatedSmallestDistincts k n ∨ p ∈ repeatedSmallestDistincts (k - 1) n) ∧
        p.smallestPart = 1 := by
  simp [smallestOneUnion_def]

/-- The subset $D(n) \subseteq S_k(n) \cup S_{k-1}(n)$ of partitions in the union whose smallest
part is strictly greater than `1` (denoted $B(n)$ in the $k = 2$ case). -/
def smallestGtOneUnion (k n : ℕ) : Finset n.Partition :=
  (repeatedSmallestDistincts k n ∪ repeatedSmallestDistincts (k - 1) n).filter
    fun p ↦ 1 < p.smallestPart

/-- Definitional unfolding of `smallestGtOneUnion`. -/
theorem smallestGtOneUnion_def (k n : ℕ) :
    smallestGtOneUnion k n =
      (repeatedSmallestDistincts k n ∪ repeatedSmallestDistincts (k - 1) n).filter
        fun p ↦ 1 < p.smallestPart := by
  rfl

@[simp, grind =]
theorem mem_smallestGtOneUnion {k n : ℕ} {p : n.Partition} :
    p ∈ smallestGtOneUnion k n ↔
      (p ∈ repeatedSmallestDistincts k n ∨ p ∈ repeatedSmallestDistincts (k - 1) n) ∧
        1 < p.smallestPart := by
  simp [smallestGtOneUnion_def]

/-- The subsets `smallestOneUnion k n` and `smallestGtOneUnion k n` are disjoint. -/
theorem disjoint_smallestOneUnion_smallestGtOneUnion (k n : ℕ) :
    Disjoint (smallestOneUnion k n) (smallestGtOneUnion k n) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_smallestOneUnion] at hp₁
  rw [mem_smallestGtOneUnion] at hp₂
  omega

/-- Every partition in `repeatedSmallestDistincts k n ∪ repeatedSmallestDistincts (k - 1) n` has
positive smallest part, so `smallestOneUnion k n` and `smallestGtOneUnion k n` exhaust the
union. -/
theorem smallestOneUnion_union_smallestGtOneUnion (k n : ℕ) :
    smallestOneUnion k n ∪ smallestGtOneUnion k n =
      repeatedSmallestDistincts k n ∪ repeatedSmallestDistincts (k - 1) n := by
  ext p
  simp only [Finset.mem_union, mem_smallestOneUnion, mem_smallestGtOneUnion]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    have hn : 0 < n := by
      rcases h with hk | hk'
      · exact (mem_repeatedSmallestDistincts.mp hk).1
      · exact (mem_repeatedSmallestDistincts.mp hk').1
    have hpos : 0 < p.smallestPart := smallestPart_pos hn p
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with heq | hgt
    · exact Or.inl ⟨h, heq.symm⟩
    · exact Or.inr ⟨h, hgt⟩

/-- For `1 ≤ n`, `smallestOneUnion 2 n` is the subset $A(n)$ of
`repeatedSmallestDistincts 2 n ∪ distincts n` with smallest part `1`. -/
theorem smallestOneUnion_two_eq {n : ℕ} (hn : 1 ≤ n) :
    smallestOneUnion 2 n =
      (repeatedSmallestDistincts 2 n ∪ distincts n).filter fun p ↦ p.smallestPart = 1 := by
  rw [smallestOneUnion_def]
  change (repeatedSmallestDistincts 2 n ∪ repeatedSmallestDistincts 1 n).filter
      (fun p ↦ p.smallestPart = 1) = _
  rw [repeatedSmallestDistincts_one hn]

/-- For `1 ≤ n`, `smallestGtOneUnion 2 n` is the subset $B(n)$ of
`repeatedSmallestDistincts 2 n ∪ distincts n` with smallest part strictly greater than `1`. -/
theorem smallestGtOneUnion_two_eq {n : ℕ} (hn : 1 ≤ n) :
    smallestGtOneUnion 2 n =
      (repeatedSmallestDistincts 2 n ∪ distincts n).filter fun p ↦ 1 < p.smallestPart := by
  rw [smallestGtOneUnion_def]
  change (repeatedSmallestDistincts 2 n ∪ repeatedSmallestDistincts 1 n).filter
      (fun p ↦ 1 < p.smallestPart) = _
  rw [repeatedSmallestDistincts_one hn]

/-- For `1 ≤ n`, $A(n) \cup B(n) = S_2(n) \cup Q(n)$. -/
theorem smallestOneUnion_two_union_smallestGtOneUnion_two {n : ℕ} (hn : 1 ≤ n) :
    smallestOneUnion 2 n ∪ smallestGtOneUnion 2 n =
      repeatedSmallestDistincts 2 n ∪ distincts n := by
  rw [smallestOneUnion_union_smallestGtOneUnion]
  change repeatedSmallestDistincts 2 n ∪ repeatedSmallestDistincts 1 n = _
  rw [repeatedSmallestDistincts_one hn]

/-! ### Multiset Characterization of $S_k(n) \cup S_{k-1}(n)$ and Combinatorial Bijections -/

/-- Unified multiset decomposition for partitions in $S_k(n) \cup S_{k-1}(n)$ with smallest part
`m` when `2 ≤ k` and `0 < m`: separating `k - 1` copies of `m` leaves a duplicate-free multiset `r`
whose parts are all at least `m` (with `m ∈ r` corresponding to $S_k(n)$ and `m ∉ r` corresponding
to $S_{k-1}(n)$). -/
theorem mem_union_and_smallestPart_eq_iff {k n m : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    {p : n.Partition} :
    ((p ∈ repeatedSmallestDistincts k n ∨ p ∈ repeatedSmallestDistincts (k - 1) n) ∧
        p.smallestPart = m) ↔
      ∃ r : Multiset ℕ,
        r.Nodup ∧ (∀ a ∈ r, m ≤ a) ∧ p.parts = r + Multiset.replicate (k - 1) m := by
  have hk1 : 1 ≤ k := by omega
  have hkm1 : 1 ≤ k - 1 := by omega
  constructor
  · rintro ⟨hp | hp, rfl⟩
    · obtain ⟨m', hm', r₀, hr₀_nd, hr₀_gt, hparts⟩ :=
        (mem_repeatedSmallestDistincts_iff_exists hk1).mp hp
      have hm_eq : p.smallestPart = m' :=
        smallestPart_eq_of_parts_eq_add_replicate hk1 hm' (fun a ha ↦ (hr₀_gt a ha).le) hparts
      subst hm_eq
      have hnotMem : p.smallestPart ∉ r₀ := fun h ↦ (lt_irrefl _) (hr₀_gt _ h)
      refine ⟨p.smallestPart ::ₘ r₀, Multiset.nodup_cons.mpr ⟨hnotMem, hr₀_nd⟩, ?_, ?_⟩
      · intro a ha
        rcases Multiset.mem_cons.mp ha with rfl | har₀
        · exact le_rfl
        · exact (hr₀_gt a har₀).le
      · have hk_eq : k = (k - 1) + 1 := by omega
        calc p.parts
            = r₀ + Multiset.replicate k p.smallestPart := hparts
          _ = r₀ + (p.smallestPart ::ₘ Multiset.replicate (k - 1) p.smallestPart) := by
              conv_lhs => rw [hk_eq, Multiset.replicate_succ]
          _ = (p.smallestPart ::ₘ r₀) + Multiset.replicate (k - 1) p.smallestPart := by
              rw [Multiset.add_cons, Multiset.cons_add]
    · obtain ⟨m', hm', r₀, hr₀_nd, hr₀_gt, hparts⟩ :=
        (mem_repeatedSmallestDistincts_iff_exists hkm1).mp hp
      have hm_eq : p.smallestPart = m' :=
        smallestPart_eq_of_parts_eq_add_replicate hkm1 hm' (fun a ha ↦ (hr₀_gt a ha).le) hparts
      subst hm_eq
      exact ⟨r₀, hr₀_nd, fun a ha ↦ (hr₀_gt a ha).le, hparts⟩
  · rintro ⟨r, hr_nd, hr_ge, hparts⟩
    have hmin : p.smallestPart = m :=
      smallestPart_eq_of_parts_eq_add_replicate hkm1 hm hr_ge hparts
    refine ⟨?_, hmin⟩
    by_cases hmr : m ∈ r
    · left
      rw [mem_repeatedSmallestDistincts_iff_exists hk1]
      have hcons : m ::ₘ r.erase m = r := Multiset.cons_erase hmr
      obtain ⟨hnotMem, herase_nd⟩ := Multiset.nodup_cons.mp (hcons ▸ hr_nd)
      refine ⟨m, hm, r.erase m, herase_nd, ?_, ?_⟩
      · intro a ha
        have har : a ∈ r := Multiset.mem_of_mem_erase ha
        have hne : a ≠ m := fun h ↦ hnotMem (h ▸ ha)
        exact lt_of_le_of_ne (hr_ge a har) hne.symm
      · have hk_eq : k = (k - 1) + 1 := by omega
        calc p.parts
            = (m ::ₘ r.erase m) + Multiset.replicate (k - 1) m := by rw [hcons, hparts]
          _ = r.erase m + (m ::ₘ Multiset.replicate (k - 1) m) := by
              rw [Multiset.cons_add, Multiset.add_cons]
          _ = r.erase m + Multiset.replicate k m := by
              conv_rhs => rw [hk_eq, Multiset.replicate_succ]
    · right
      rw [mem_repeatedSmallestDistincts_iff_exists hkm1]
      refine ⟨m, hm, r, hr_nd, ?_, hparts⟩
      intro a ha
      have hne : a ≠ m := fun h ↦ hmr (h ▸ ha)
      exact lt_of_le_of_ne (hr_ge a ha) hne.symm

/-- For `2 ≤ k` and `k ≤ n`, removing `k - 1` parts equal to `1` defines a bijection from
`smallestOneUnion k n` ($C(n)$) onto `distincts (n - k + 1)` ($Q(n - k + 1)$), with inverse
appending `k - 1` parts equal to `1`. -/
def smallestOneUnionEquiv {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    ↥(smallestOneUnion k n) ≃ ↥(distincts (n - k + 1)) where
  toFun p := by
    refine ⟨⟨p.1.parts - Multiset.replicate (k - 1) 1, ?_, ?_⟩, ?_⟩
    · intro a ha
      exact p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
    · obtain ⟨r, _, _, hparts⟩ :=
        (mem_union_and_smallestPart_eq_iff hk Nat.one_pos).mp (mem_smallestOneUnion.mp p.2)
      have hsum : (r + Multiset.replicate (k - 1) 1).sum = n := hparts ▸ p.1.parts_sum
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
      rw [hparts, Multiset.add_sub_cancel_right]
      omega
    · obtain ⟨r, hr_nd, _, hparts⟩ :=
        (mem_union_and_smallestPart_eq_iff hk Nat.one_pos).mp (mem_smallestOneUnion.mp p.2)
      simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa only [hparts, Multiset.add_sub_cancel_right] using hr_nd
  invFun q := by
    refine ⟨⟨q.1.parts + Multiset.replicate (k - 1) 1, ?_, ?_⟩, ?_⟩
    · intro a ha
      rcases Multiset.mem_add.mp ha with haq | harep
      · exact q.1.parts_pos haq
      · rw [(Multiset.mem_replicate.mp harep).2]
        exact Nat.one_pos
    · rw [Multiset.sum_add, q.1.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one]
      omega
    · rw [mem_smallestOneUnion, mem_union_and_smallestPart_eq_iff hk Nat.one_pos]
      have hnd : q.1.parts.Nodup := by
        simpa only [distincts, Finset.mem_filter, Finset.mem_univ, true_and] using q.2
      exact ⟨q.1.parts, hnd, fun a ha ↦ q.1.parts_pos ha, rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    obtain ⟨r, _, _, hparts⟩ :=
      (mem_union_and_smallestPart_eq_iff hk Nat.one_pos).mp (mem_smallestOneUnion.mp p.2)
    change (p.1.parts - Multiset.replicate (k - 1) 1) + Multiset.replicate (k - 1) 1 = p.1.parts
    rw [hparts, Multiset.add_sub_cancel_right]
  right_inv q := by
    apply Subtype.ext
    apply Nat.Partition.ext
    change (q.1.parts + Multiset.replicate (k - 1) 1) - Multiset.replicate (k - 1) 1 = q.1.parts
    exact Multiset.add_sub_cancel_right

@[simp, grind =]
theorem smallestOneUnionEquiv_apply_parts {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (p : ↥(smallestOneUnion k n)) :
    (smallestOneUnionEquiv hk hn p).1.parts = p.1.parts - Multiset.replicate (k - 1) 1 := by
  rfl

@[simp, grind =]
theorem smallestOneUnionEquiv_symm_apply_parts {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (q : ↥(distincts (n - k + 1))) :
    ((smallestOneUnionEquiv hk hn).symm q).1.parts = q.1.parts + Multiset.replicate (k - 1) 1 := by
  rfl

/-- Inverse fiber classification for `smallestOneUnionEquiv`: for `q ∈ distincts (n - k + 1)`, the
preimage under `smallestOneUnionEquiv` belongs to `repeatedSmallestDistincts k n` if and only if
`1 ∈ q.parts`. -/
theorem symm_mem_repeatedSmallestDistincts_of_one {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (q : ↥(distincts (n - k + 1))) :
    ((smallestOneUnionEquiv hk hn).symm q).1 ∈ repeatedSmallestDistincts k n ↔ 1 ∈ q.1.parts := by
  set p := (smallestOneUnionEquiv hk hn).symm q
  obtain ⟨hmem, hmin⟩ := mem_smallestOneUnion.mp p.2
  have hcnt : p.1.parts.count 1 = q.1.parts.count 1 + (k - 1) := by
    rw [smallestOneUnionEquiv_symm_apply_parts hk hn q, Multiset.count_add,
      Multiset.count_replicate_self]
  have hnd : q.1.parts.Nodup := by
    simpa only [distincts, Finset.mem_filter, Finset.mem_univ, true_and] using q.2
  constructor
  · intro hp
    have hpk : p.1.parts.count p.1.smallestPart = k := (mem_repeatedSmallestDistincts.mp hp).2.1
    rw [hmin, hcnt] at hpk
    exact Multiset.count_pos.mp (by omega)
  · intro h1
    have hq1 : q.1.parts.count 1 = 1 := Multiset.count_eq_one_of_mem hnd h1
    rcases hmem with hp | hp
    · exact hp
    · have hpkm1 : p.1.parts.count p.1.smallestPart = k - 1 :=
        (mem_repeatedSmallestDistincts.mp hp).2.1
      rw [hmin, hcnt, hq1] at hpkm1
      omega

/-- Inverse complementary fiber classification for `smallestOneUnionEquiv`: for
`q ∈ distincts (n - k + 1)`, the preimage under `smallestOneUnionEquiv` belongs to
`repeatedSmallestDistincts (k - 1) n` if and only if `1 ∉ q.parts`. -/
theorem symm_mem_repeatedSmallestDistincts_pred_of_one {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (q : ↥(distincts (n - k + 1))) :
    ((smallestOneUnionEquiv hk hn).symm q).1 ∈ repeatedSmallestDistincts (k - 1) n ↔
      1 ∉ q.1.parts := by
  rw [← symm_mem_repeatedSmallestDistincts_of_one hk hn q]
  obtain ⟨hmem, _⟩ := mem_smallestOneUnion.mp ((smallestOneUnionEquiv hk hn).symm q).2
  have hdisj := disjoint_repeatedSmallestDistincts (n := n) (by omega : k ≠ k - 1)
  rcases hmem with hp | hp
  · exact ⟨fun hp' ↦ False.elim (Finset.disjoint_left.mp hdisj hp hp'),
      fun hnot ↦ False.elim (hnot hp)⟩
  · exact ⟨fun _ hk_mem ↦ Finset.disjoint_left.mp hdisj hk_mem hp, fun _ ↦ hp⟩

private def decSmallestParts {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (p : ↥(smallestGtOneUnion k n)) : (n - k + 1).Partition where
  parts :=
    (p.1.parts - Multiset.replicate (k - 1) p.1.smallestPart) +
      Multiset.replicate (k - 1) (p.1.smallestPart - 1)
  parts_pos {a} ha := by
    obtain ⟨_, hgt⟩ := mem_smallestGtOneUnion.mp p.2
    rcases Multiset.mem_add.mp ha with hasub | harep
    · exact p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hasub)
    · rw [(Multiset.mem_replicate.mp harep).2]
      omega
  parts_sum := by
    obtain ⟨hmem, hgt⟩ := mem_smallestGtOneUnion.mp p.2
    obtain ⟨r, _, _, hparts⟩ :=
      (mem_union_and_smallestPart_eq_iff hk (by omega)).mp ⟨hmem, rfl⟩
    have hsum : (r + Multiset.replicate (k - 1) p.1.smallestPart).sum = n :=
      hparts ▸ p.1.parts_sum
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
    have hm_eq : p.1.smallestPart = (p.1.smallestPart - 1) + 1 := by omega
    have hmul : (k - 1) * p.1.smallestPart =
        (k - 1) * (p.1.smallestPart - 1) + (k - 1) := by
      conv_lhs => rw [hm_eq]
      rw [Nat.mul_add, Nat.mul_one]
    rw [hparts, Multiset.add_sub_cancel_right, Multiset.sum_add, Multiset.sum_replicate,
      smul_eq_mul]
    omega

private def incSmallestParts {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (q : ↥(repeatedSmallestDistincts (k - 1) (n - k + 1))) : n.Partition where
  parts :=
    (q.1.parts - Multiset.replicate (k - 1) q.1.smallestPart) +
      Multiset.replicate (k - 1) (q.1.smallestPart + 1)
  parts_pos {a} ha := by
    rcases Multiset.mem_add.mp ha with hasub | harep
    · exact q.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hasub)
    · rw [(Multiset.mem_replicate.mp harep).2]
      omega
  parts_sum := by
    have hkm1 : 1 ≤ k - 1 := by omega
    obtain ⟨j, hj_pos, r, _, hr_gt, hparts⟩ :=
      (mem_repeatedSmallestDistincts_iff_exists hkm1).mp q.2
    have hmin_q : q.1.smallestPart = j :=
      smallestPart_eq_of_parts_eq_add_replicate hkm1 hj_pos
        (fun a ha ↦ (hr_gt a ha).le) hparts
    have hsum : (r + Multiset.replicate (k - 1) j).sum = n - k + 1 :=
      hparts ▸ q.1.parts_sum
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
    rw [hmin_q, hparts, Multiset.add_sub_cancel_right, Multiset.sum_add,
      Multiset.sum_replicate, smul_eq_mul, Nat.mul_add, Nat.mul_one]
    omega

/-- For `2 ≤ k` and `k ≤ n`, decreasing `k - 1` copies of the smallest part by `1` defines a
bijection from `smallestGtOneUnion k n` ($D(n)$) onto
`repeatedSmallestDistincts (k - 1) (n - k + 1)` ($S_{k-1}(n - k + 1)$), with inverse increasing all
`k - 1` copies of the smallest part by `1`. -/
def smallestGtOneUnionEquiv {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    ↥(smallestGtOneUnion k n) ≃ ↥(repeatedSmallestDistincts (k - 1) (n - k + 1)) where
  toFun p := by
    refine ⟨decSmallestParts hk hn p, ?_⟩
    obtain ⟨hmem, hgt⟩ := mem_smallestGtOneUnion.mp p.2
    obtain ⟨r, hr_nd, hr_ge, hparts⟩ :=
      (mem_union_and_smallestPart_eq_iff hk (by omega)).mp ⟨hmem, rfl⟩
    rw [mem_repeatedSmallestDistincts_iff_exists (by omega : 1 ≤ k - 1)]
    refine ⟨p.1.smallestPart - 1, by omega, r, hr_nd, ?_, ?_⟩
    · intro a ha
      have := hr_ge a ha
      omega
    · change (p.1.parts - Multiset.replicate (k - 1) p.1.smallestPart) +
          Multiset.replicate (k - 1) (p.1.smallestPart - 1) =
        r + Multiset.replicate (k - 1) (p.1.smallestPart - 1)
      rw [hparts, Multiset.add_sub_cancel_right]
  invFun q := by
    refine ⟨incSmallestParts hk hn q, ?_⟩
    have hkm1 : 1 ≤ k - 1 := by omega
    obtain ⟨j, hj_pos, r, hr_nd, hr_gt, hparts⟩ :=
      (mem_repeatedSmallestDistincts_iff_exists hkm1).mp q.2
    have hmin_q : q.1.smallestPart = j :=
      smallestPart_eq_of_parts_eq_add_replicate hkm1 hj_pos (fun a ha ↦ (hr_gt a ha).le) hparts
    have hparts_img : (incSmallestParts hk hn q).parts =
      r + Multiset.replicate (k - 1) (j + 1) := by
      change (q.1.parts - Multiset.replicate (k - 1) q.1.smallestPart) +
          Multiset.replicate (k - 1) (q.1.smallestPart + 1) = _
      rw [hmin_q, hparts, Multiset.add_sub_cancel_right]
    obtain ⟨hmem_img, hmin_img⟩ :=
      (mem_union_and_smallestPart_eq_iff (p := incSmallestParts hk hn q) hk
        (by omega : 0 < j + 1)).mpr
        ⟨r, hr_nd, fun a ha ↦ Nat.succ_le_of_lt (hr_gt a ha), hparts_img⟩
    exact mem_smallestGtOneUnion.mpr ⟨hmem_img, by omega⟩
  left_inv p := by
    obtain ⟨hmem, hgt⟩ := mem_smallestGtOneUnion.mp p.2
    obtain ⟨r, _, hr_ge, hparts⟩ :=
      (mem_union_and_smallestPart_eq_iff hk (by omega)).mp ⟨hmem, rfl⟩
    have hq_parts : (decSmallestParts hk hn p).parts =
        r + Multiset.replicate (k - 1) (p.1.smallestPart - 1) := by
      change (p.1.parts - Multiset.replicate (k - 1) p.1.smallestPart) +
          Multiset.replicate (k - 1) (p.1.smallestPart - 1) = _
      rw [hparts, Multiset.add_sub_cancel_right]
    have hq_min : (decSmallestParts hk hn p).smallestPart = p.1.smallestPart - 1 :=
      smallestPart_eq_of_parts_eq_add_replicate (by omega) (by omega)
        (fun a ha ↦ by have := hr_ge a ha; omega) hq_parts
    apply Subtype.ext
    apply Nat.Partition.ext
    change ((decSmallestParts hk hn p).parts -
          Multiset.replicate (k - 1) (decSmallestParts hk hn p).smallestPart) +
        Multiset.replicate (k - 1) ((decSmallestParts hk hn p).smallestPart + 1) = p.1.parts
    rw [hq_min, hq_parts, Multiset.add_sub_cancel_right, Nat.sub_add_cancel (by omega), hparts]
  right_inv q := by
    have hkm1 : 1 ≤ k - 1 := by omega
    obtain ⟨j, hj_pos, r, _, hr_gt, hparts⟩ :=
      (mem_repeatedSmallestDistincts_iff_exists hkm1).mp q.2
    have hmin_q : q.1.smallestPart = j :=
      smallestPart_eq_of_parts_eq_add_replicate hkm1 hj_pos (fun a ha ↦ (hr_gt a ha).le) hparts
    have hp_parts : (incSmallestParts hk hn q).parts = r + Multiset.replicate (k - 1) (j + 1) := by
      change (q.1.parts - Multiset.replicate (k - 1) q.1.smallestPart) +
          Multiset.replicate (k - 1) (q.1.smallestPart + 1) = _
      rw [hmin_q, hparts, Multiset.add_sub_cancel_right]
    have hp_min : (incSmallestParts hk hn q).smallestPart = j + 1 :=
      smallestPart_eq_of_parts_eq_add_replicate hkm1 (by omega)
        (fun a ha ↦ Nat.succ_le_of_lt (hr_gt a ha)) hp_parts
    apply Subtype.ext
    apply Nat.Partition.ext
    change ((incSmallestParts hk hn q).parts -
          Multiset.replicate (k - 1) (incSmallestParts hk hn q).smallestPart) +
        Multiset.replicate (k - 1) ((incSmallestParts hk hn q).smallestPart - 1) = q.1.parts
    rw [hp_min, hp_parts, Multiset.add_sub_cancel_right, Nat.add_sub_cancel, hparts]

@[simp, grind =]
theorem smallestGtOneUnionEquiv_apply_parts {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (p : ↥(smallestGtOneUnion k n)) :
    (smallestGtOneUnionEquiv hk hn p).1.parts =
      (p.1.parts - Multiset.replicate (k - 1) p.1.smallestPart) +
        Multiset.replicate (k - 1) (p.1.smallestPart - 1) := by
  rfl

@[simp, grind =]
theorem smallestGtOneUnionEquiv_symm_apply_parts {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (q : ↥(repeatedSmallestDistincts (k - 1) (n - k + 1))) :
    ((smallestGtOneUnionEquiv hk hn).symm q).1.parts =
      (q.1.parts - Multiset.replicate (k - 1) q.1.smallestPart) +
        Multiset.replicate (k - 1) (q.1.smallestPart + 1) := by
  rfl

/-- Inverse fiber classification for `smallestGtOneUnionEquiv`: for
`q ∈ repeatedSmallestDistincts (k - 1) (n - k + 1)`, the preimage under `smallestGtOneUnionEquiv`
belongs to `repeatedSmallestDistincts k n` if and only if `q.smallestPart + 1 ∈ q.parts`. -/
theorem symm_mem_repeatedSmallestDistincts_of_gt_one {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (q : ↥(repeatedSmallestDistincts (k - 1) (n - k + 1))) :
    ((smallestGtOneUnionEquiv hk hn).symm q).1 ∈ repeatedSmallestDistincts k n ↔
      q.1.smallestPart + 1 ∈ q.1.parts := by
  set p := (smallestGtOneUnionEquiv hk hn).symm q
  obtain ⟨hmem, _⟩ := mem_smallestGtOneUnion.mp p.2
  obtain ⟨_, hq_cnt, hq_other⟩ := mem_repeatedSmallestDistincts.mp q.2
  have hmin : p.1.smallestPart = q.1.smallestPart + 1 := by
    refine smallestPart_eq_of_parts_eq_add_replicate (by omega : 1 ≤ k - 1) (by omega) ?_
      (smallestGtOneUnionEquiv_symm_apply_parts hk hn q)
    intro a ha
    have hlt_cnt := Multiset.mem_sub.mp ha
    have hamem : a ∈ q.1.parts := Multiset.count_pos.mp ((Nat.zero_le _).trans_lt hlt_cnt)
    have hne : a ≠ q.1.smallestPart := by
      intro heq
      subst heq
      rw [Multiset.count_replicate_self, hq_cnt] at hlt_cnt
      exact (lt_irrefl _) hlt_cnt
    have hle := smallestPart_le_of_mem hamem
    omega
  have hcnt : p.1.parts.count (q.1.smallestPart + 1) =
      q.1.parts.count (q.1.smallestPart + 1) + (k - 1) := by
    have hne : q.1.smallestPart ≠ q.1.smallestPart + 1 := by omega
    rw [smallestGtOneUnionEquiv_symm_apply_parts hk hn q]
    simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_replicate, hne, ↓reduceIte,
      Nat.sub_zero]
  constructor
  · intro hp
    have hpk : p.1.parts.count p.1.smallestPart = k := (mem_repeatedSmallestDistincts.mp hp).2.1
    rw [hmin, hcnt] at hpk
    exact Multiset.count_pos.mp (by omega)
  · intro hsucc
    have hq_succ : q.1.parts.count (q.1.smallestPart + 1) = 1 :=
      hq_other (q.1.smallestPart + 1) hsucc (by omega)
    rcases hmem with hp | hp
    · exact hp
    · have hpkm1 : p.1.parts.count p.1.smallestPart = k - 1 :=
        (mem_repeatedSmallestDistincts.mp hp).2.1
      rw [hmin, hcnt, hq_succ] at hpkm1
      omega

/-- Inverse complementary fiber classification for `smallestGtOneUnionEquiv`: for
`q ∈ repeatedSmallestDistincts (k - 1) (n - k + 1)`, the preimage under `smallestGtOneUnionEquiv`
belongs to `repeatedSmallestDistincts (k - 1) n` if and only if
`q.smallestPart + 1 ∉ q.parts`. -/
theorem symm_mem_repeatedSmallestDistincts_pred_of_gt_one {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (q : ↥(repeatedSmallestDistincts (k - 1) (n - k + 1))) :
    ((smallestGtOneUnionEquiv hk hn).symm q).1 ∈ repeatedSmallestDistincts (k - 1) n ↔
      q.1.smallestPart + 1 ∉ q.1.parts := by
  rw [← symm_mem_repeatedSmallestDistincts_of_gt_one hk hn q]
  obtain ⟨hmem, _⟩ := mem_smallestGtOneUnion.mp ((smallestGtOneUnionEquiv hk hn).symm q).2
  have hdisj := disjoint_repeatedSmallestDistincts (n := n) (by omega : k ≠ k - 1)
  rcases hmem with hp | hp
  · exact ⟨fun hp' ↦ False.elim (Finset.disjoint_left.mp hdisj hp hp'),
      fun hnot ↦ False.elim (hnot hp)⟩
  · exact ⟨fun _ hk_mem ↦ Finset.disjoint_left.mp hdisj hk_mem hp, fun _ ↦ hp⟩

/-! ### Explicit `k = 2` Bijections and Equinumerosity of $A(n)$ and $B(n)$ -/

/-- For `2 ≤ n`, removing one copy of the smallest part `1` defines a bijection from
`smallestOneUnion 2 n` ($A(n)$) onto `distincts (n - 1)` ($Q(n - 1)$), with inverse appending a
part `1`. -/
def smallestOneUnionTwoEquiv {n : ℕ} (hn : 2 ≤ n) :
    ↥(smallestOneUnion 2 n) ≃ ↥(distincts (n - 1)) :=
  (smallestOneUnionEquiv (le_rfl : 2 ≤ 2) hn).trans
    ((Equiv.cast (congrArg Nat.Partition (by omega : n - 2 + 1 = n - 1))).subtypeEquiv fun a ↦ by
      simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and,
        TauCeti.parts_equivCast (by omega : n - 2 + 1 = n - 1)])

@[simp, grind =]
theorem smallestOneUnionTwoEquiv_apply_parts {n : ℕ} (hn : 2 ≤ n)
    (p : ↥(smallestOneUnion 2 n)) :
    (smallestOneUnionTwoEquiv hn p).1.parts = p.1.parts - {1} := by
  have heq : n - 2 + 1 = n - 1 := by omega
  change (Equiv.cast (congrArg Nat.Partition heq)
      (smallestOneUnionEquiv (le_rfl : 2 ≤ 2) hn p).1).parts = _
  rw [TauCeti.parts_equivCast heq, smallestOneUnionEquiv_apply_parts]
  rfl

@[simp, grind =]
theorem smallestOneUnionTwoEquiv_symm_apply_parts {n : ℕ} (hn : 2 ≤ n)
    (q : ↥(distincts (n - 1))) :
    ((smallestOneUnionTwoEquiv hn).symm q).1.parts = q.1.parts + {1} := by
  have heq : n - 1 = n - 2 + 1 := by omega
  change ((smallestOneUnionEquiv (le_rfl : 2 ≤ 2) hn).symm
      ⟨Equiv.cast (congrArg Nat.Partition heq) q.1, _⟩).1.parts = _
  rw [smallestOneUnionEquiv_symm_apply_parts, TauCeti.parts_equivCast heq]
  rfl

/-- For `2 ≤ n`, decreasing one copy of the smallest part by `1` defines a bijection from
`smallestGtOneUnion 2 n` ($B(n)$) onto `distincts (n - 1)` ($Q(n - 1)$), obtained by composing
`smallestGtOneUnionEquiv` with `repeatedSmallestDistincts_one`. -/
def smallestGtOneUnionTwoEquiv {n : ℕ} (hn : 2 ≤ n) :
    ↥(smallestGtOneUnion 2 n) ≃ ↥(distincts (n - 1)) :=
  (smallestGtOneUnionEquiv (le_rfl : 2 ≤ 2) hn).trans
    ((Equiv.cast (congrArg Nat.Partition (by omega : n - 2 + 1 = n - 1))).subtypeEquiv fun a ↦ by
      rw [repeatedSmallestDistincts_one (by omega : 1 ≤ n - 2 + 1)]
      simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and,
        TauCeti.parts_equivCast (by omega : n - 2 + 1 = n - 1)])

@[simp, grind =]
theorem smallestGtOneUnionTwoEquiv_apply_parts {n : ℕ} (hn : 2 ≤ n)
    (p : ↥(smallestGtOneUnion 2 n)) :
    (smallestGtOneUnionTwoEquiv hn p).1.parts =
      (p.1.parts - {p.1.smallestPart}) + {p.1.smallestPart - 1} := by
  have heq : n - 2 + 1 = n - 1 := by omega
  change (Equiv.cast (congrArg Nat.Partition heq)
      (smallestGtOneUnionEquiv (le_rfl : 2 ≤ 2) hn p).1).parts = _
  rw [TauCeti.parts_equivCast heq, smallestGtOneUnionEquiv_apply_parts]
  rfl

@[simp, grind =]
theorem smallestGtOneUnionTwoEquiv_symm_apply_parts {n : ℕ} (hn : 2 ≤ n)
    (q : ↥(distincts (n - 1))) :
    ((smallestGtOneUnionTwoEquiv hn).symm q).1.parts =
      (q.1.parts - {q.1.smallestPart}) + {q.1.smallestPart + 1} := by
  have heq : n - 1 = n - 2 + 1 := by omega
  have hcast_parts : (Equiv.cast (congrArg Nat.Partition heq) q.1).parts = q.1.parts :=
    TauCeti.parts_equivCast heq q.1
  have hcast_min : (Equiv.cast (congrArg Nat.Partition heq) q.1).smallestPart =
    q.1.smallestPart := by
    have hpos : 0 < q.1.smallestPart := smallestPart_pos (by omega) q.1
    rw [smallestPart_eq_iff hpos, hcast_parts]
    exact (smallestPart_eq_iff hpos).mp rfl
  change ((smallestGtOneUnionEquiv (le_rfl : 2 ≤ 2) hn).symm
      ⟨Equiv.cast (congrArg Nat.Partition heq) q.1, _⟩).1.parts = _
  rw [smallestGtOneUnionEquiv_symm_apply_parts, hcast_parts, hcast_min]
  rfl

/-- Explicit bijection between `smallestOneUnion 2 n` ($A(n)$) and `smallestGtOneUnion 2 n`
($B(n)$) for `2 ≤ n`, factoring through `distincts (n - 1)`. -/
def smallestOneUnionTwoEquivGtOne {n : ℕ} (hn : 2 ≤ n) :
    ↥(smallestOneUnion 2 n) ≃ ↥(smallestGtOneUnion 2 n) :=
  (smallestOneUnionTwoEquiv hn).trans (smallestGtOneUnionTwoEquiv hn).symm

/-- Definitional unfolding of `smallestOneUnionTwoEquivGtOne`. -/
theorem smallestOneUnionTwoEquivGtOne_def {n : ℕ} (hn : 2 ≤ n) :
    smallestOneUnionTwoEquivGtOne hn =
      (smallestOneUnionTwoEquiv hn).trans (smallestGtOneUnionTwoEquiv hn).symm := by
  rfl

/-- For `2 ≤ n`, the subsets $A(n)$ (`smallestOneUnion 2 n`) and $B(n)$ (`smallestGtOneUnion 2 n`)
of $S_2(n) \cup Q(n)$ have equal cardinality. -/
theorem card_smallestOneUnion_two_eq_card_smallestGtOneUnion_two {n : ℕ} (hn : 2 ≤ n) :
    (smallestOneUnion 2 n).card = (smallestGtOneUnion 2 n).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (smallestOneUnionTwoEquivGtOne hn)

/-! ### General Recurrence for `s_k(n)` -/

/-- Additive natural-number recurrence for `repeatedSmallestDistincts`: for `2 ≤ k` and `k ≤ n`,
$s_k(n) + s_{k-1}(n) = s_{k-1}(n - k + 1) + q(n - k + 1)$. -/
theorem card_repeatedSmallestDistincts_add_pred {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    (repeatedSmallestDistincts k n).card + (repeatedSmallestDistincts (k - 1) n).card =
      (repeatedSmallestDistincts (k - 1) (n - k + 1)).card + (distincts (n - k + 1)).card := by
  have hdisj_union :
      (repeatedSmallestDistincts k n ∪ repeatedSmallestDistincts (k - 1) n).card =
        (repeatedSmallestDistincts k n).card + (repeatedSmallestDistincts (k - 1) n).card :=
    Finset.card_union_of_disjoint (disjoint_repeatedSmallestDistincts (by omega))
  have hsplit :
      (smallestOneUnion k n ∪ smallestGtOneUnion k n).card =
        (smallestOneUnion k n).card + (smallestGtOneUnion k n).card :=
    Finset.card_union_of_disjoint (disjoint_smallestOneUnion_smallestGtOneUnion k n)
  have hcardC : (smallestOneUnion k n).card = (distincts (n - k + 1)).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (smallestOneUnionEquiv hk hn)
  have hcardD :
      (smallestGtOneUnion k n).card = (repeatedSmallestDistincts (k - 1) (n - k + 1)).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr (smallestGtOneUnionEquiv hk hn)
  rw [smallestOneUnion_union_smallestGtOneUnion] at hsplit
  omega

/-- Integer recurrence for $s_k(n)$: for `2 ≤ k` and `k ≤ n`,
$s_k(n) = -s_{k-1}(n) + s_{k-1}(n - k + 1) + q(n - k + 1)$. -/
theorem card_repeatedSmallestDistincts_sub_eq {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    ((repeatedSmallestDistincts k n).card : ℤ) =
      -((repeatedSmallestDistincts (k - 1) n).card : ℤ) +
        ((repeatedSmallestDistincts (k - 1) (n - k + 1)).card : ℤ) +
        ((distincts (n - k + 1)).card : ℤ) := by
  have h := card_repeatedSmallestDistincts_add_pred hk hn
  omega

end Papers.arxiv_2508_17459
