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

public import Papers.arxiv_2508_17459.SmallestPart

/-!
# Closed $q(n)$ Expansions, Distinct-Partition Bounds, and Worked Tables for $S_k(n)$

This module formalizes the closed $q(n)$ formulas, distinct-partition inequalities, worked
table evaluations, and source counterexamples from Sections 1--2 of Brian Hopkins,
*Combinatorial Extensions on Andrews and El Bachraoui's Almost-Distinct Partitions*
(`arXiv:2508.17459v1`), building on the combinatorial bijections and recurrence
$s_k(n) = -s_{k-1}(n) + s_{k-1}(n - k + 1) + q(n - k + 1)$ in
`Papers.arxiv_2508_17459.SmallestPart`:

- **Closed $q(n)$ expansions and distinct-partition inequalities**: proves the identities for
  $s_2(n)$ ($n \ge 2$), $s_3(n)$ ($n \ge 4$), $s_4(n)$ ($n \ge 7$), and the repaired formula for
  $s_5(n)$ ($n \ge 11$) in terms of $q(n) = |Q(n)|$, together with the resulting alternating upper
  and lower bounds on $q(n)$.
- **Worked Table 1 ($n = 9, k = 2$) and Table 2 ($n = 10, k = 3$)**: verifies the cardinalities
  and evaluates `smallestOneUnionTwoEquiv`, `smallestGtOneUnionTwoEquiv`,
  `smallestOneUnionEquiv`, and `smallestGtOneUnionEquiv` on every bijection pair in Table 1 and
  Table 2 (including the omitted tenth pair $(5, 5) \mapsto (4, 4)$ in Table 2).
- **Source counterexamples**: exhibits $(4, 2, 1, 1) \in S_2(8)$ showing $|S_2(8)| \ne 3$,
  and proves counterexamples at $n = 11$ to the printed $+2q(n - 6) - 2q(n - 5)$ signs in the
  $s_5(n)$ identity and the second inequality of Corollary 3.

## Main declarations

- `Papers.arxiv_2508_17459.card_repeatedSmallestDistincts_two`,
  `Papers.arxiv_2508_17459.card_distincts_le_two_mul_pred`,
  `Papers.arxiv_2508_17459.card_repeatedSmallestDistincts_three`,
  `Papers.arxiv_2508_17459.card_distincts_bounds_of_four_le`,
  `Papers.arxiv_2508_17459.card_repeatedSmallestDistincts_four`,
  `Papers.arxiv_2508_17459.card_repeatedSmallestDistincts_five`,
  `Papers.arxiv_2508_17459.card_distincts_le_of_seven_le`,
  `Papers.arxiv_2508_17459.card_distincts_ge_of_eleven_le`: closed $q(n)$ expansions for
  $s_2(n), s_3(n), s_4(n), s_5(n)$ and alternating inequalities for $q(n)$.
- `Papers.arxiv_2508_17459.table_one_counts_nine`,
  `Papers.arxiv_2508_17459.table_one_bijection_examples_nine`: cardinality checks and all 12
  explicit bijection pairs in Table 1 (`n = 9, k = 2`).
- `Papers.arxiv_2508_17459.five_five_mem_smallestGtOneUnion_three_ten`,
  `Papers.arxiv_2508_17459.smallestGtOneUnionEquiv_five_five`,
  `Papers.arxiv_2508_17459.table_two_counts_ten`,
  `Papers.arxiv_2508_17459.table_two_bijection_examples_ten`: cardinality checks, the omitted
  row $(5, 5) \mapsto (4, 4)$, and all 10 explicit bijection pairs in Table 2 (`n = 10, k = 3`).
- `Papers.arxiv_2508_17459.four_two_one_one_mem_repeatedSmallestDistincts_two_eight`,
  `Papers.arxiv_2508_17459.card_repeatedSmallestDistincts_two_eight_ne_three`,
  `Papers.arxiv_2508_17459.card_repeatedSmallestDistincts_five_eleven_ne_printed`,
  `Papers.arxiv_2508_17459.not_printed_card_distincts_ge_at_eleven`: explicit counterexamples
  to the $S_2(8)$ display omission and the printed $s_5(n)$ / Corollary 3 signs at $n = 11$.

## Source correspondence

Source file: `AEBx.tex` (`arXiv:2508.17459v1`):

- Section 1, inline $S_2(8)$ display (line 45) and Proposition 1 (`\label{s3}`, lines 49--62):
  `four_two_one_one_mem_repeatedSmallestDistincts_two_eight`,
  `card_repeatedSmallestDistincts_two_eight_ne_three`,
  `card_repeatedSmallestDistincts_two`, `card_distincts_le_two_mul_pred`,
  `card_repeatedSmallestDistincts_three`, `card_distincts_bounds_of_four_le`.
- Section 2, Table 1 (`\label{5aex}`, lines 90--103) and Table 2 (`\label{genSnex}`,
  lines 126--139):
  `table_one_counts_nine`, `table_one_bijection_examples_nine`,
  `five_five_mem_smallestGtOneUnion_three_ten`, `smallestGtOneUnionEquiv_five_five`,
  `table_two_counts_ten`, `table_two_bijection_examples_ten`.
- Section 2, equations `\eqref{s45}` (lines 150--154) and Corollary 3 (`\label{qS45}`,
  lines 158--163):
  `card_repeatedSmallestDistincts_four`, `card_repeatedSmallestDistincts_five`,
  `card_distincts_le_of_seven_le`, `card_distincts_ge_of_eleven_le`,
  `card_repeatedSmallestDistincts_five_eleven_ne_printed`,
  `not_printed_card_distincts_ge_at_eleven`.

## Formalization notes

- **Section 1, $S_2(8)$ example (line 45) & Section 2, Table 2 (lines 126--139)**: line 45 omits
  $(4, 2, 1, 1) \in S_2(8)$, whereas $|S_2(8)| = 4 \ne 3$; Table 2 includes $(4, 2, 1, 1)$ but
  omits $(5, 5) \in D(10)$ and its image $(4, 4) \in S_2(8)$.
- **Section 2, equation `\eqref{s45}` (lines 152--153) & Corollary 3 (line 162)**:
  `arXiv:2508.17459v1` prints $+2q(n - 6) - 2q(n - 5)$ in $s_5(n)$ and $+2q(n - 5) - 2q(n - 6)$ in
  Corollary 3; at $n = 11$, $s_5(11) = 2 \ne -2$ and $q(11) = 12 < 14$, whereas
  $-2q(n - 6) + 2q(n - 5)$ holds for all $n \ge 11$.
-/

public section

namespace Papers.arxiv_2508_17459

open Nat.Partition

/-! ### Closed $q(n)$ Expansions and Distinct-Partition Inequalities -/

/-- Closed formula for $s_2(n)$ in terms of strict-partition counts (`\eqref{cor5a}`): for
`2 ≤ n`, $s_2(n) = 2q(n - 1) - q(n)$. -/
theorem card_repeatedSmallestDistincts_two {n : ℕ} (hn : 2 ≤ n) :
    ((repeatedSmallestDistincts 2 n).card : ℤ) =
      2 * ((distincts (n - 1)).card : ℤ) - ((distincts n).card : ℤ) := by
  have h := card_repeatedSmallestDistincts_sub_eq (k := 2) (n := n) (by omega) hn
  rw [show 2 - 1 = 1 from rfl, show n - 2 + 1 = n - 1 by omega,
    repeatedSmallestDistincts_one (by omega : 1 ≤ n),
    repeatedSmallestDistincts_one (by omega : 1 ≤ n - 1)] at h
  omega

/-- Upper bound on strict-partition counts from nonnegativity of $s_2(n)$ (`\eqref{cor6}`): for
`2 ≤ n`, $q(n) \le 2q(n - 1)$. -/
theorem card_distincts_le_two_mul_pred {n : ℕ} (hn : 2 ≤ n) :
    (distincts n).card ≤ 2 * (distincts (n - 1)).card := by
  have h := card_repeatedSmallestDistincts_two hn
  omega

/-- Closed formula for $s_3(n)$ in terms of strict-partition counts (`\eqref{cor5b}`): for
`4 ≤ n`, $s_3(n) = 2q(n - 3) - 2q(n - 1) + q(n)$. -/
theorem card_repeatedSmallestDistincts_three {n : ℕ} (hn : 4 ≤ n) :
    ((repeatedSmallestDistincts 3 n).card : ℤ) =
      2 * ((distincts (n - 3)).card : ℤ) - 2 * ((distincts (n - 1)).card : ℤ) +
        ((distincts n).card : ℤ) := by
  have h := card_repeatedSmallestDistincts_sub_eq (k := 3) (n := n) (by omega) (by omega)
  rw [show 3 - 1 = 2 from rfl, show n - 3 + 1 = n - 2 by omega,
    card_repeatedSmallestDistincts_two (by omega : 2 ≤ n),
    card_repeatedSmallestDistincts_two (by omega : 2 ≤ n - 2),
    show n - 2 - 1 = n - 3 by omega] at h
  omega

/-- Two-sided inequality for strict-partition counts (`\eqref{cor6}`): for `4 ≤ n`,
$2q(n - 1) - 2q(n - 3) \le q(n) \le 2q(n - 1)$. -/
theorem card_distincts_bounds_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    2 * ((distincts (n - 1)).card : ℤ) - 2 * ((distincts (n - 3)).card : ℤ) ≤
        ((distincts n).card : ℤ) ∧
      ((distincts n).card : ℤ) ≤ 2 * ((distincts (n - 1)).card : ℤ) := by
  have h3 := card_repeatedSmallestDistincts_three hn
  have h2 := card_distincts_le_two_mul_pred (by omega : 2 ≤ n)
  omega

/-- Closed formula for $s_4(n)$ in terms of strict-partition counts (`\eqref{s45}`): for
`7 ≤ n`, $s_4(n) = 2q(n - 6) - 2q(n - 4) + 2q(n - 1) - q(n)$. -/
theorem card_repeatedSmallestDistincts_four {n : ℕ} (hn : 7 ≤ n) :
    ((repeatedSmallestDistincts 4 n).card : ℤ) =
      2 * ((distincts (n - 6)).card : ℤ) - 2 * ((distincts (n - 4)).card : ℤ) +
        2 * ((distincts (n - 1)).card : ℤ) - ((distincts n).card : ℤ) := by
  have h := card_repeatedSmallestDistincts_sub_eq (k := 4) (n := n) (by omega) (by omega)
  rw [show 4 - 1 = 3 from rfl, show n - 4 + 1 = n - 3 by omega,
    card_repeatedSmallestDistincts_three (by omega : 4 ≤ n),
    card_repeatedSmallestDistincts_three (by omega : 4 ≤ n - 3),
    show n - 3 - 3 = n - 6 by omega, show n - 3 - 1 = n - 4 by omega] at h
  omega

/-- Repaired closed formula for $s_5(n)$ in terms of strict-partition counts: for `11 ≤ n`,
$s_5(n) = 2q(n - 10) - 2q(n - 8) - 2q(n - 6) + 2q(n - 5) + 2q(n - 4) - 2q(n - 1) + q(n)$
(correcting the swapped signs $+2q(n - 6) - 2q(n - 5)$ in `arXiv:2508.17459v1`). -/
theorem card_repeatedSmallestDistincts_five {n : ℕ} (hn : 11 ≤ n) :
    ((repeatedSmallestDistincts 5 n).card : ℤ) =
      2 * ((distincts (n - 10)).card : ℤ) - 2 * ((distincts (n - 8)).card : ℤ) -
        2 * ((distincts (n - 6)).card : ℤ) + 2 * ((distincts (n - 5)).card : ℤ) +
        2 * ((distincts (n - 4)).card : ℤ) - 2 * ((distincts (n - 1)).card : ℤ) +
        ((distincts n).card : ℤ) := by
  have h := card_repeatedSmallestDistincts_sub_eq (k := 5) (n := n) (by omega) (by omega)
  rw [show 5 - 1 = 4 from rfl, show n - 5 + 1 = n - 4 by omega,
    card_repeatedSmallestDistincts_four (by omega : 7 ≤ n),
    card_repeatedSmallestDistincts_four (by omega : 7 ≤ n - 4),
    show n - 4 - 6 = n - 10 by omega, show n - 4 - 4 = n - 8 by omega,
    show n - 4 - 1 = n - 5 by omega] at h
  omega

/-- Upper bound on strict-partition counts from nonnegativity of $s_4(n)$ (Corollary 3): for
`7 ≤ n`, $q(n) \le 2q(n - 1) - 2q(n - 4) + 2q(n - 6)$. -/
theorem card_distincts_le_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    ((distincts n).card : ℤ) ≤
      2 * ((distincts (n - 1)).card : ℤ) - 2 * ((distincts (n - 4)).card : ℤ) +
        2 * ((distincts (n - 6)).card : ℤ) := by
  have h := card_repeatedSmallestDistincts_four hn
  omega

/-- Repaired lower bound on strict-partition counts from nonnegativity of $s_5(n)$ (Corollary 3):
for `11 ≤ n`,
$2q(n - 1) - 2q(n - 4) - 2q(n - 5) + 2q(n - 6) + 2q(n - 8) - 2q(n - 10) \le q(n)$
(correcting the swapped signs $+2q(n - 5) - 2q(n - 6)$ in `arXiv:2508.17459v1`). -/
theorem card_distincts_ge_of_eleven_le {n : ℕ} (hn : 11 ≤ n) :
    2 * ((distincts (n - 1)).card : ℤ) - 2 * ((distincts (n - 4)).card : ℤ) -
        2 * ((distincts (n - 5)).card : ℤ) + 2 * ((distincts (n - 6)).card : ℤ) +
        2 * ((distincts (n - 8)).card : ℤ) - 2 * ((distincts (n - 10)).card : ℤ) ≤
      ((distincts n).card : ℤ) := by
  have h := card_repeatedSmallestDistincts_five hn
  omega

/-! ### Worked Table 1 (`n = 9, k = 2`) Verification -/

private theorem mem_smallestOneUnionTwo_of_list {l r : List ℕ}
    {hpos : ∀ a ∈ l, 0 < a} {hsum : l.sum = 9}
    (hr_nd : r.Nodup) (hr_ge : ∀ a ∈ r, 1 ≤ a)
    (heq : ((l : Multiset ℕ) = ((r ++ [1] : List ℕ) : Multiset ℕ))) :
    mkOfPosList 9 l hpos hsum ∈ smallestOneUnion 2 9 := by
  rw [mem_smallestOneUnion, mem_union_and_smallestPart_eq_iff (by omega : 2 ≤ 2) Nat.one_pos]
  refine ⟨(r : Multiset ℕ), Multiset.coe_nodup.mpr hr_nd,
    fun a ha ↦ hr_ge a (Multiset.mem_coe.mp ha), ?_⟩
  rw [mkOfPosList_parts, heq, ← Multiset.coe_add]
  rfl

private theorem smallestOneUnionTwoEquiv_mkOfPosList_eq {l l' : List ℕ}
    {hpos : ∀ a ∈ l, 0 < a} {hsum : l.sum = 9}
    {hpos' : ∀ a ∈ l', 0 < a} {hsum' : l'.sum = 8}
    (hp : mkOfPosList 9 l hpos hsum ∈ smallestOneUnion 2 9)
    (heval : (((l.diff [1] : List ℕ) : Multiset ℕ) = (l' : Multiset ℕ))) :
    (smallestOneUnionTwoEquiv (by omega : 2 ≤ 9)
      ⟨mkOfPosList 9 l hpos hsum, hp⟩).1 = mkOfPosList 8 l' hpos' hsum' := by
  apply Nat.Partition.ext
  rw [smallestOneUnionTwoEquiv_apply_parts, mkOfPosList_parts, mkOfPosList_parts]
  change ((l : Multiset ℕ) - (([1] : List ℕ) : Multiset ℕ)) = (l' : Multiset ℕ)
  rw [Multiset.coe_sub]
  exact heval

private theorem mem_smallestGtOneUnionTwo_of_list {m : ℕ} {l r : List ℕ}
    (hm : 1 < m) {hpos : ∀ a ∈ l, 0 < a} {hsum : l.sum = 9}
    (hr_nd : r.Nodup) (hr_ge : ∀ a ∈ r, m ≤ a)
    (heq : ((l : Multiset ℕ) = ((r ++ [m] : List ℕ) : Multiset ℕ))) :
    mkOfPosList 9 l hpos hsum ∈ smallestGtOneUnion 2 9 := by
  rw [mem_smallestGtOneUnion]
  obtain ⟨hmem, hmin⟩ :=
    (mem_union_and_smallestPart_eq_iff (p := mkOfPosList 9 l hpos hsum)
      (by omega : 2 ≤ 2) (by omega : 0 < m)).mpr
      ⟨(r : Multiset ℕ), Multiset.coe_nodup.mpr hr_nd,
        fun a ha ↦ hr_ge a (Multiset.mem_coe.mp ha),
        by rw [mkOfPosList_parts, heq, ← Multiset.coe_add]; rfl⟩
  exact ⟨hmem, hmin ▸ hm⟩

private theorem smallestGtOneUnionTwoEquiv_mkOfPosList_eq {m : ℕ} {l l' r : List ℕ}
    (hm : 0 < m) {hpos : ∀ a ∈ l, 0 < a} {hsum : l.sum = 9}
    {hpos' : ∀ a ∈ l', 0 < a} {hsum' : l'.sum = 8}
    (hr_ge : ∀ a ∈ r, m ≤ a)
    (heq : ((l : Multiset ℕ) = ((r ++ [m] : List ℕ) : Multiset ℕ)))
    (hp : mkOfPosList 9 l hpos hsum ∈ smallestGtOneUnion 2 9)
    (heval : (((l.diff [m] ++ [m - 1] : List ℕ) : Multiset ℕ) = (l' : Multiset ℕ))) :
    (smallestGtOneUnionTwoEquiv (by omega : 2 ≤ 9)
      ⟨mkOfPosList 9 l hpos hsum, hp⟩).1 = mkOfPosList 8 l' hpos' hsum' := by
  have hmin : (mkOfPosList 9 l hpos hsum).smallestPart = m :=
    smallestPart_eq_of_parts_eq_add_replicate (k := 1) (by omega) hm
      (fun a ha ↦ hr_ge a (Multiset.mem_coe.mp ha))
      (by rw [mkOfPosList_parts, heq, ← Multiset.coe_add]; rfl)
  apply Nat.Partition.ext
  rw [smallestGtOneUnionTwoEquiv_apply_parts, hmin, mkOfPosList_parts, mkOfPosList_parts]
  change ((l : Multiset ℕ) - (([m] : List ℕ) : Multiset ℕ)) +
    (([m - 1] : List ℕ) : Multiset ℕ) = (l' : Multiset ℕ)
  rw [Multiset.coe_sub, Multiset.coe_add]
  exact heval

/-- Cardinality verification for Table 1 (`n = 9, k = 2`):
$|A(9)| = 6$, $|B(9)| = 6$, and $|Q(8)| = 6$. -/
theorem table_one_counts_nine :
    (smallestOneUnion 2 9).card = 6 ∧
      (smallestGtOneUnion 2 9).card = 6 ∧
      (distincts 8).card = 6 := by
  obtain ⟨_, _, _, _, _, _, _, hq8, _, _, _, _, _, _, _⟩ := card_distincts_one_to_fifteen
  have hA : (smallestOneUnion 2 9).card = 6 := by
    have hc := Fintype.card_congr (smallestOneUnionTwoEquiv (by omega : 2 ≤ 9))
    simpa only [Fintype.card_coe, show 9 - 1 = 8 from rfl, hq8] using hc
  have hB : (smallestGtOneUnion 2 9).card = 6 := by
    have hc := Fintype.card_congr (smallestGtOneUnionTwoEquiv (by omega : 2 ≤ 9))
    simpa only [Fintype.card_coe, show 9 - 1 = 8 from rfl, hq8] using hc
  exact ⟨hA, hB, hq8⟩

/-- Explicit verification of all 12 bijection pairs in Table 1 (`\label{5aex}`, `n = 9, k = 2`)
under `smallestOneUnionTwoEquiv` (`(7,1,1) ↦ (7,1)`, `(5,2,1,1) ↦ (5,2,1)`,
`(4,3,1,1) ↦ (4,3,1)`, `(8,1) ↦ (8)`, `(6,2,1) ↦ (6,2)`, `(5,3,1) ↦ (5,3)`) and
`smallestGtOneUnionTwoEquiv` (`(5,2,2) ↦ (5,2,1)`, `(9) ↦ (8)`, `(7,2) ↦ (7,1)`, `(6,3) ↦ (6,2)`,
`(5,4) ↦ (5,3)`, `(4,3,2) ↦ (4,3,1)`). -/
theorem table_one_bijection_examples_nine :
    (∃ hp : mkOfPosList 9 [7, 1, 1] (by decide) (by decide) ∈ smallestOneUnion 2 9,
      (smallestOneUnionTwoEquiv (by omega : 2 ≤ 9)
        ⟨mkOfPosList 9 [7, 1, 1] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [7, 1] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 9 [5, 2, 1, 1] (by decide) (by decide) ∈ smallestOneUnion 2 9,
      (smallestOneUnionTwoEquiv (by omega : 2 ≤ 9)
        ⟨mkOfPosList 9 [5, 2, 1, 1] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [5, 2, 1] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 9 [4, 3, 1, 1] (by decide) (by decide) ∈ smallestOneUnion 2 9,
      (smallestOneUnionTwoEquiv (by omega : 2 ≤ 9)
        ⟨mkOfPosList 9 [4, 3, 1, 1] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [4, 3, 1] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 9 [8, 1] (by decide) (by decide) ∈ smallestOneUnion 2 9,
      (smallestOneUnionTwoEquiv (by omega : 2 ≤ 9)
        ⟨mkOfPosList 9 [8, 1] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [8] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 9 [6, 2, 1] (by decide) (by decide) ∈ smallestOneUnion 2 9,
      (smallestOneUnionTwoEquiv (by omega : 2 ≤ 9)
        ⟨mkOfPosList 9 [6, 2, 1] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [6, 2] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 9 [5, 3, 1] (by decide) (by decide) ∈ smallestOneUnion 2 9,
      (smallestOneUnionTwoEquiv (by omega : 2 ≤ 9)
        ⟨mkOfPosList 9 [5, 3, 1] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [5, 3] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 9 [5, 2, 2] (by decide) (by decide) ∈ smallestGtOneUnion 2 9,
      (smallestGtOneUnionTwoEquiv (by omega : 2 ≤ 9)
        ⟨mkOfPosList 9 [5, 2, 2] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [5, 2, 1] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 9 [9] (by decide) (by decide) ∈ smallestGtOneUnion 2 9,
      (smallestGtOneUnionTwoEquiv (by omega : 2 ≤ 9)
        ⟨mkOfPosList 9 [9] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [8] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 9 [7, 2] (by decide) (by decide) ∈ smallestGtOneUnion 2 9,
      (smallestGtOneUnionTwoEquiv (by omega : 2 ≤ 9)
        ⟨mkOfPosList 9 [7, 2] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [7, 1] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 9 [6, 3] (by decide) (by decide) ∈ smallestGtOneUnion 2 9,
      (smallestGtOneUnionTwoEquiv (by omega : 2 ≤ 9)
        ⟨mkOfPosList 9 [6, 3] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [6, 2] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 9 [5, 4] (by decide) (by decide) ∈ smallestGtOneUnion 2 9,
      (smallestGtOneUnionTwoEquiv (by omega : 2 ≤ 9)
        ⟨mkOfPosList 9 [5, 4] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [5, 3] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 9 [4, 3, 2] (by decide) (by decide) ∈ smallestGtOneUnion 2 9,
      (smallestGtOneUnionTwoEquiv (by omega : 2 ≤ 9)
        ⟨mkOfPosList 9 [4, 3, 2] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [4, 3, 1] (by decide) (by decide)) := by
  refine ⟨⟨mem_smallestOneUnionTwo_of_list (r := [7, 1]) (by decide) (by decide) (by decide),
      smallestOneUnionTwoEquiv_mkOfPosList_eq _ (by decide)⟩,
    ⟨mem_smallestOneUnionTwo_of_list (r := [5, 2, 1]) (by decide) (by decide) (by decide),
      smallestOneUnionTwoEquiv_mkOfPosList_eq _ (by decide)⟩,
    ⟨mem_smallestOneUnionTwo_of_list (r := [4, 3, 1]) (by decide) (by decide) (by decide),
      smallestOneUnionTwoEquiv_mkOfPosList_eq _ (by decide)⟩,
    ⟨mem_smallestOneUnionTwo_of_list (r := [8]) (by decide) (by decide) (by decide),
      smallestOneUnionTwoEquiv_mkOfPosList_eq _ (by decide)⟩,
    ⟨mem_smallestOneUnionTwo_of_list (r := [6, 2]) (by decide) (by decide) (by decide),
      smallestOneUnionTwoEquiv_mkOfPosList_eq _ (by decide)⟩,
    ⟨mem_smallestOneUnionTwo_of_list (r := [5, 3]) (by decide) (by decide) (by decide),
      smallestOneUnionTwoEquiv_mkOfPosList_eq _ (by decide)⟩,
    ⟨mem_smallestGtOneUnionTwo_of_list (m := 2) (r := [5, 2]) (by decide) (by decide)
        (by decide) (by decide),
      smallestGtOneUnionTwoEquiv_mkOfPosList_eq (m := 2) (r := [5, 2]) (by decide)
        (by decide) (by decide) _ (by decide)⟩,
    ⟨mem_smallestGtOneUnionTwo_of_list (m := 9) (r := []) (by decide) (by decide)
        (by decide) (by decide),
      smallestGtOneUnionTwoEquiv_mkOfPosList_eq (m := 9) (r := []) (by decide)
        (by decide) (by decide) _ (by decide)⟩,
    ⟨mem_smallestGtOneUnionTwo_of_list (m := 2) (r := [7]) (by decide) (by decide)
        (by decide) (by decide),
      smallestGtOneUnionTwoEquiv_mkOfPosList_eq (m := 2) (r := [7]) (by decide)
        (by decide) (by decide) _ (by decide)⟩,
    ⟨mem_smallestGtOneUnionTwo_of_list (m := 3) (r := [6]) (by decide) (by decide)
        (by decide) (by decide),
      smallestGtOneUnionTwoEquiv_mkOfPosList_eq (m := 3) (r := [6]) (by decide)
        (by decide) (by decide) _ (by decide)⟩,
    ⟨mem_smallestGtOneUnionTwo_of_list (m := 4) (r := [5]) (by decide) (by decide)
        (by decide) (by decide),
      smallestGtOneUnionTwoEquiv_mkOfPosList_eq (m := 4) (r := [5]) (by decide)
        (by decide) (by decide) _ (by decide)⟩,
    ⟨mem_smallestGtOneUnionTwo_of_list (m := 2) (r := [4, 3]) (by decide) (by decide)
        (by decide) (by decide),
      smallestGtOneUnionTwoEquiv_mkOfPosList_eq (m := 2) (r := [4, 3]) (by decide)
        (by decide) (by decide) _ (by decide)⟩⟩

/-! ### Worked Table 2 (`n = 10, k = 3`) and Omitted Row `(5, 5) ↦ (4, 4)` -/

private theorem mem_smallestOneUnionThree_of_list {l r : List ℕ}
    {hpos : ∀ a ∈ l, 0 < a} {hsum : l.sum = 10}
    (hr_nd : r.Nodup) (hr_ge : ∀ a ∈ r, 1 ≤ a)
    (heq : ((l : Multiset ℕ) = ((r ++ [1, 1] : List ℕ) : Multiset ℕ))) :
    mkOfPosList 10 l hpos hsum ∈ smallestOneUnion 3 10 := by
  rw [mem_smallestOneUnion, mem_union_and_smallestPart_eq_iff (by omega : 2 ≤ 3) Nat.one_pos]
  refine ⟨(r : Multiset ℕ), Multiset.coe_nodup.mpr hr_nd,
    fun a ha ↦ hr_ge a (Multiset.mem_coe.mp ha), ?_⟩
  rw [mkOfPosList_parts, heq, ← Multiset.coe_add]
  rfl

private theorem smallestOneUnionThreeEquiv_mkOfPosList_eq {l l' : List ℕ}
    {hpos : ∀ a ∈ l, 0 < a} {hsum : l.sum = 10}
    {hpos' : ∀ a ∈ l', 0 < a} {hsum' : l'.sum = 8}
    (hp : mkOfPosList 10 l hpos hsum ∈ smallestOneUnion 3 10)
    (heval : (((l.diff [1, 1] : List ℕ) : Multiset ℕ) = (l' : Multiset ℕ))) :
    (smallestOneUnionEquiv (by omega : 2 ≤ 3) (by omega : 3 ≤ 10)
      ⟨mkOfPosList 10 l hpos hsum, hp⟩).1 = mkOfPosList 8 l' hpos' hsum' := by
  apply Nat.Partition.ext
  rw [smallestOneUnionEquiv_apply_parts, mkOfPosList_parts, mkOfPosList_parts]
  change ((l : Multiset ℕ) - (([1, 1] : List ℕ) : Multiset ℕ)) = (l' : Multiset ℕ)
  rw [Multiset.coe_sub]
  exact heval

private theorem mem_smallestGtOneUnionThree_of_list {m : ℕ} {l r : List ℕ}
    (hm : 1 < m) {hpos : ∀ a ∈ l, 0 < a} {hsum : l.sum = 10}
    (hr_nd : r.Nodup) (hr_ge : ∀ a ∈ r, m ≤ a)
    (heq : ((l : Multiset ℕ) = ((r ++ [m, m] : List ℕ) : Multiset ℕ))) :
    mkOfPosList 10 l hpos hsum ∈ smallestGtOneUnion 3 10 := by
  rw [mem_smallestGtOneUnion]
  obtain ⟨hmem, hmin⟩ :=
    (mem_union_and_smallestPart_eq_iff (p := mkOfPosList 10 l hpos hsum)
      (by omega : 2 ≤ 3) (by omega : 0 < m)).mpr
      ⟨(r : Multiset ℕ), Multiset.coe_nodup.mpr hr_nd,
        fun a ha ↦ hr_ge a (Multiset.mem_coe.mp ha),
        by rw [mkOfPosList_parts, heq, ← Multiset.coe_add]; rfl⟩
  exact ⟨hmem, hmin ▸ hm⟩

private theorem smallestGtOneUnionThreeEquiv_mkOfPosList_eq {m : ℕ} {l l' r : List ℕ}
    (hm : 0 < m) {hpos : ∀ a ∈ l, 0 < a} {hsum : l.sum = 10}
    {hpos' : ∀ a ∈ l', 0 < a} {hsum' : l'.sum = 8}
    (hr_ge : ∀ a ∈ r, m ≤ a)
    (heq : ((l : Multiset ℕ) = ((r ++ [m, m] : List ℕ) : Multiset ℕ)))
    (hp : mkOfPosList 10 l hpos hsum ∈ smallestGtOneUnion 3 10)
    (heval :
      (((l.diff [m, m] ++ [m - 1, m - 1] : List ℕ) : Multiset ℕ) = (l' : Multiset ℕ))) :
    (smallestGtOneUnionEquiv (by omega : 2 ≤ 3) (by omega : 3 ≤ 10)
      ⟨mkOfPosList 10 l hpos hsum, hp⟩).1 = mkOfPosList 8 l' hpos' hsum' := by
  have hmin : (mkOfPosList 10 l hpos hsum).smallestPart = m :=
    smallestPart_eq_of_parts_eq_add_replicate (k := 2) (by omega) hm
      (fun a ha ↦ hr_ge a (Multiset.mem_coe.mp ha))
      (by rw [mkOfPosList_parts, heq, ← Multiset.coe_add]; rfl)
  apply Nat.Partition.ext
  rw [smallestGtOneUnionEquiv_apply_parts, hmin, mkOfPosList_parts, mkOfPosList_parts]
  change ((l : Multiset ℕ) - (([m, m] : List ℕ) : Multiset ℕ)) +
    (([m - 1, m - 1] : List ℕ) : Multiset ℕ) = (l' : Multiset ℕ)
  rw [Multiset.coe_sub, Multiset.coe_add]
  exact heval

/-- The partition `(5, 5)` of `10` belongs to `smallestGtOneUnion 3 10` ($D(10)$), providing the
fourth element omitted from the right-hand half of Table 2. -/
theorem five_five_mem_smallestGtOneUnion_three_ten :
    mkOfPosList 10 [5, 5] (by decide) (by decide) ∈ smallestGtOneUnion 3 10 :=
  mem_smallestGtOneUnionThree_of_list (m := 5) (r := []) (by decide) (by decide)
    (by decide) (by decide)

/-- Under `smallestGtOneUnionEquiv` for `k = 3, n = 10`, `(5, 5) ∈ D(10)` maps to
`(4, 4) ∈ S_2(8)`. -/
theorem smallestGtOneUnionEquiv_five_five :
    (smallestGtOneUnionEquiv (by omega : 2 ≤ 3) (by omega : 3 ≤ 10)
      ⟨mkOfPosList 10 [5, 5] (by decide) (by decide),
        five_five_mem_smallestGtOneUnion_three_ten⟩).1 =
      mkOfPosList 8 [4, 4] (by decide) (by decide) :=
  smallestGtOneUnionThreeEquiv_mkOfPosList_eq (m := 5) (r := []) (by decide) (by decide)
    (by decide) _ (by decide)

/-- Cardinality verification for Table 2 (`n = 10, k = 3`) together with the omitted bijection
pair `(5, 5) ↦ (4, 4)`: $|C(10)| = 6$, $|D(10)| = 4$, and $|S_2(8)| = 4$. -/
theorem table_two_counts_ten :
    (smallestOneUnion 3 10).card = 6 ∧
      (smallestGtOneUnion 3 10).card = 4 ∧
      (repeatedSmallestDistincts 2 8).card = 4 ∧
      (smallestGtOneUnionEquiv (by omega : 2 ≤ 3) (by omega : 3 ≤ 10)
        ⟨mkOfPosList 10 [5, 5] (by decide) (by decide),
          five_five_mem_smallestGtOneUnion_three_ten⟩).1 =
        mkOfPosList 8 [4, 4] (by decide) (by decide) := by
  obtain ⟨_, _, _, _, _, _, _, hq8, _, _, _, _, _, _, _⟩ := card_distincts_one_to_fifteen
  have hC : (smallestOneUnion 3 10).card = 6 := by
    have hc := Fintype.card_congr
      (smallestOneUnionEquiv (by omega : 2 ≤ 3) (by omega : 3 ≤ 10))
    rw [Fintype.card_coe, Fintype.card_coe, show 10 - 3 + 1 = 8 from rfl, hq8] at hc
    exact hc
  have hD : (smallestGtOneUnion 3 10).card = 4 := by
    have hc := Fintype.card_congr
      (smallestGtOneUnionEquiv (by omega : 2 ≤ 3) (by omega : 3 ≤ 10))
    rw [Fintype.card_coe, Fintype.card_coe, show 3 - 1 = 2 from rfl,
      show 10 - 3 + 1 = 8 from rfl, card_repeatedSmallestDistincts_two_eight] at hc
    exact hc
  exact ⟨hC, hD, card_repeatedSmallestDistincts_two_eight, smallestGtOneUnionEquiv_five_five⟩

/-- Explicit verification of all 9 printed bijection pairs plus the omitted 10th bijection pair
`(5, 5) ↦ (4, 4)` in Table 2 (`\label{genSnex}`, `n = 10, k = 3`) under `smallestOneUnionEquiv`
(`(7,1,1,1) ↦ (7,1)`, `(5,2,1,1,1) ↦ (5,2,1)`, `(4,3,1,1,1) ↦ (4,3,1)`, `(8,1,1) ↦ (8)`,
`(6,2,1,1) ↦ (6,2)`, `(5,3,1,1) ↦ (5,3)`) and `smallestGtOneUnionEquiv`
(`(4,2,2,2) ↦ (4,2,1,1)`, `(6,2,2) ↦ (6,1,1)`, `(4,3,3) ↦ (4,2,2)`, `(5,5) ↦ (4,4)`). -/
theorem table_two_bijection_examples_ten :
    (∃ hp : mkOfPosList 10 [7, 1, 1, 1] (by decide) (by decide) ∈ smallestOneUnion 3 10,
      (smallestOneUnionEquiv (by omega : 2 ≤ 3) (by omega : 3 ≤ 10)
        ⟨mkOfPosList 10 [7, 1, 1, 1] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [7, 1] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 10 [5, 2, 1, 1, 1] (by decide) (by decide) ∈ smallestOneUnion 3 10,
      (smallestOneUnionEquiv (by omega : 2 ≤ 3) (by omega : 3 ≤ 10)
        ⟨mkOfPosList 10 [5, 2, 1, 1, 1] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [5, 2, 1] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 10 [4, 3, 1, 1, 1] (by decide) (by decide) ∈ smallestOneUnion 3 10,
      (smallestOneUnionEquiv (by omega : 2 ≤ 3) (by omega : 3 ≤ 10)
        ⟨mkOfPosList 10 [4, 3, 1, 1, 1] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [4, 3, 1] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 10 [8, 1, 1] (by decide) (by decide) ∈ smallestOneUnion 3 10,
      (smallestOneUnionEquiv (by omega : 2 ≤ 3) (by omega : 3 ≤ 10)
        ⟨mkOfPosList 10 [8, 1, 1] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [8] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 10 [6, 2, 1, 1] (by decide) (by decide) ∈ smallestOneUnion 3 10,
      (smallestOneUnionEquiv (by omega : 2 ≤ 3) (by omega : 3 ≤ 10)
        ⟨mkOfPosList 10 [6, 2, 1, 1] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [6, 2] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 10 [5, 3, 1, 1] (by decide) (by decide) ∈ smallestOneUnion 3 10,
      (smallestOneUnionEquiv (by omega : 2 ≤ 3) (by omega : 3 ≤ 10)
        ⟨mkOfPosList 10 [5, 3, 1, 1] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [5, 3] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 10 [4, 2, 2, 2] (by decide) (by decide) ∈ smallestGtOneUnion 3 10,
      (smallestGtOneUnionEquiv (by omega : 2 ≤ 3) (by omega : 3 ≤ 10)
        ⟨mkOfPosList 10 [4, 2, 2, 2] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [4, 2, 1, 1] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 10 [6, 2, 2] (by decide) (by decide) ∈ smallestGtOneUnion 3 10,
      (smallestGtOneUnionEquiv (by omega : 2 ≤ 3) (by omega : 3 ≤ 10)
        ⟨mkOfPosList 10 [6, 2, 2] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [6, 1, 1] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 10 [4, 3, 3] (by decide) (by decide) ∈ smallestGtOneUnion 3 10,
      (smallestGtOneUnionEquiv (by omega : 2 ≤ 3) (by omega : 3 ≤ 10)
        ⟨mkOfPosList 10 [4, 3, 3] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [4, 2, 2] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 10 [5, 5] (by decide) (by decide) ∈ smallestGtOneUnion 3 10,
      (smallestGtOneUnionEquiv (by omega : 2 ≤ 3) (by omega : 3 ≤ 10)
        ⟨mkOfPosList 10 [5, 5] (by decide) (by decide), hp⟩).1 =
        mkOfPosList 8 [4, 4] (by decide) (by decide)) := by
  refine ⟨⟨mem_smallestOneUnionThree_of_list (r := [7, 1]) (by decide) (by decide) (by decide),
      smallestOneUnionThreeEquiv_mkOfPosList_eq _ (by decide)⟩,
    ⟨mem_smallestOneUnionThree_of_list (r := [5, 2, 1]) (by decide) (by decide) (by decide),
      smallestOneUnionThreeEquiv_mkOfPosList_eq _ (by decide)⟩,
    ⟨mem_smallestOneUnionThree_of_list (r := [4, 3, 1]) (by decide) (by decide) (by decide),
      smallestOneUnionThreeEquiv_mkOfPosList_eq _ (by decide)⟩,
    ⟨mem_smallestOneUnionThree_of_list (r := [8]) (by decide) (by decide) (by decide),
      smallestOneUnionThreeEquiv_mkOfPosList_eq _ (by decide)⟩,
    ⟨mem_smallestOneUnionThree_of_list (r := [6, 2]) (by decide) (by decide) (by decide),
      smallestOneUnionThreeEquiv_mkOfPosList_eq _ (by decide)⟩,
    ⟨mem_smallestOneUnionThree_of_list (r := [5, 3]) (by decide) (by decide) (by decide),
      smallestOneUnionThreeEquiv_mkOfPosList_eq _ (by decide)⟩,
    ⟨mem_smallestGtOneUnionThree_of_list (m := 2) (r := [4, 2]) (by decide) (by decide)
        (by decide) (by decide),
      smallestGtOneUnionThreeEquiv_mkOfPosList_eq (m := 2) (r := [4, 2]) (by decide)
        (by decide) (by decide) _ (by decide)⟩,
    ⟨mem_smallestGtOneUnionThree_of_list (m := 2) (r := [6]) (by decide) (by decide)
        (by decide) (by decide),
      smallestGtOneUnionThreeEquiv_mkOfPosList_eq (m := 2) (r := [6]) (by decide)
        (by decide) (by decide) _ (by decide)⟩,
    ⟨mem_smallestGtOneUnionThree_of_list (m := 3) (r := [4]) (by decide) (by decide)
        (by decide) (by decide),
      smallestGtOneUnionThreeEquiv_mkOfPosList_eq (m := 3) (r := [4]) (by decide)
        (by decide) (by decide) _ (by decide)⟩,
    ⟨five_five_mem_smallestGtOneUnion_three_ten, smallestGtOneUnionEquiv_five_five⟩⟩

/-! ### Source Counterexamples (`S_2(8)` and `n = 11` Signs) -/

/-- The partition `(4, 2, 1, 1)` of `8` belongs to `repeatedSmallestDistincts 2 8` ($S_2(8)$),
providing the fourth element omitted from the inline display on line 45 of `AEBx.tex`. -/
theorem four_two_one_one_mem_repeatedSmallestDistincts_two_eight :
    mkOfPosList 8 [4, 2, 1, 1] (by decide) (by decide) ∈ repeatedSmallestDistincts 2 8 := by
  rw [repeatedSmallestDistincts_two_eight]
  simp

/-- Because `(4, 2, 1, 1) ∈ S_2(8)` in addition to `(6, 1, 1)`, `(4, 4)`, and `(4, 2, 2)`, the
cardinality of $S_2(8)$ is `4` rather than `3`. -/
theorem card_repeatedSmallestDistincts_two_eight_ne_three :
    (repeatedSmallestDistincts 2 8).card ≠ 3 := by
  rw [card_repeatedSmallestDistincts_two_eight]
  omega

/-- Counterexample at `n = 11` (where `11 ≤ 11` and every argument `1, 3, 5, 6, 7, 10, 11` is
strictly positive): $s_5(11) = 2$, whereas the printed expression with $+2q(n - 6) - 2q(n - 5)$
evaluates to `-2`. -/
theorem card_repeatedSmallestDistincts_five_eleven_ne_printed :
    ((repeatedSmallestDistincts 5 11).card : ℤ) = 2 ∧
      ((repeatedSmallestDistincts 5 11).card : ℤ) ≠
        2 * ((distincts (11 - 10)).card : ℤ) - 2 * ((distincts (11 - 8)).card : ℤ) +
          2 * ((distincts (11 - 6)).card : ℤ) - 2 * ((distincts (11 - 5)).card : ℤ) +
          2 * ((distincts (11 - 4)).card : ℤ) - 2 * ((distincts (11 - 1)).card : ℤ) +
          ((distincts 11).card : ℤ) := by
  have h5 := card_repeatedSmallestDistincts_five (by omega : 11 ≤ 11)
  obtain ⟨hq1, _, hq3, _, hq5, hq6, hq7, _, _, hq10, hq11, _, _, _, _⟩ :=
    card_distincts_one_to_fifteen
  simp only [Nat.reduceSub, hq1, hq3, hq5, hq6, hq7, hq10, hq11] at h5 ⊢
  omega

/-- Counterexample at `n = 11` (where `11 ≤ 11`) to the printed second inequality of Corollary 3
(`AEBx.tex` line 162): at `n = 11`, $q(11) = 12$ while the printed lower bound
$2q(10) - 2q(7) + 2q(6) - 2q(5) + 2q(3) - 2q(1)$ evaluates to `14`. -/
theorem not_printed_card_distincts_ge_at_eleven :
    ¬ (2 * ((distincts (11 - 1)).card : ℤ) - 2 * ((distincts (11 - 4)).card : ℤ) +
          2 * ((distincts (11 - 5)).card : ℤ) - 2 * ((distincts (11 - 6)).card : ℤ) +
          2 * ((distincts (11 - 8)).card : ℤ) - 2 * ((distincts (11 - 10)).card : ℤ) ≤
        ((distincts 11).card : ℤ)) := by
  obtain ⟨hq1, _, hq3, _, hq5, hq6, hq7, _, _, hq10, hq11, _, _, _, _⟩ :=
    card_distincts_one_to_fifteen
  simp only [Nat.reduceSub, hq1, hq3, hq5, hq6, hq7, hq10, hq11]
  omega

end Papers.arxiv_2508_17459
