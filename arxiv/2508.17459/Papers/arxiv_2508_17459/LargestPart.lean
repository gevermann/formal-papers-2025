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
# Repeated Largest Part Identities and Distinct-Partition Inequalities

This module formalizes Section 3 ("The largest part") of Brian Hopkins, *Combinatorial Extensions
on Andrews and El Bachraoui's Almost-Distinct Partitions* (`arXiv:2508.17459v1`), establishing the
combinatorial recurrence for the number $\ell_k(n) = |L_k(n)|$ of partitions of $n$ whose largest
part occurs with multiplicity $k$ and whose remaining parts are distinct, together with the
resulting expressions for $\ell_k(n)$ ($2 \le k \le 5$) in terms of the strict-partition count
$q(n) = |Q(n)|$ and the associated inequalities for $q(n)$:

- **Combinatorial bijection and general recurrence**: constructs the explicit equivalence
  `Papers.arxiv_2508_17459.repeatedLargestUnionEquiv` between $L_k(n) \cup L_{k-1}(n)$ and
  $L_{k-1}(n + k - 1)$ for $k \ge 2$ and $n \ge 1$ by increasing $k - 1$ copies of the largest part
  by $1$ (with inverse decreasing all $k - 1$ copies of the largest part by $1$, guarded by
  `Papers.arxiv_2508_17459.two_le_largestPart_of_mem_repeatedLargestDistincts_add`), classifies
  the fibers of $L_k(n)$ and $L_{k-1}(n)$ by membership of $\mathrm{largestPart} - 1$, and deduces
  $\ell_k(n) = -\ell_{k-1}(n) + \ell_{k-1}(n + k - 1)$.
- **Worked $n = 12, k = 3$ example**: verifies the cardinalities
  $|L_3(12)| = 2$, $|L_2(12)| = 3$, $|L_3(12) \cup L_2(12)| = 5$, and $|L_2(14)| = 5$, and
  evaluates `Papers.arxiv_2508_17459.repeatedLargestUnionEquiv` on all five bijection pairs:
  $(4, 4, 4) \mapsto (5, 5, 4)$, $(3, 3, 3, 2, 1) \mapsto (4, 4, 3, 2, 1)$,
  $(6, 6) \mapsto (7, 7)$, $(5, 5, 2) \mapsto (6, 6, 2)$, and $(4, 4, 3, 1) \mapsto (5, 5, 3, 1)$.
- **Explicit $q(n)$ expansions and inequalities for $2 \le k \le 5$**: proves the formulas for
  $\ell_2(n)$, $\ell_3(n)$, $\ell_4(n)$, and $\ell_5(n)$ in terms of $q(n) = |Q(n)|$ for all
  $n \ge 1$, deduces the four alternating upper and lower bounds on $q(n)$ as well as the
  descending-argument inequality for $n \ge 7$, and records joint non-vacuity witnesses at
  $n = 12$.

## Main declarations

- `Papers.arxiv_2508_17459.two_le_largestPart_of_mem_repeatedLargestDistincts_add`: positivity
  guard showing that every $q \in L_{k-1}(n + k - 1)$ satisfies $2 \le q.\mathrm{largestPart}$ when
  $k \ge 2$ and $n \ge 1$.
- `Papers.arxiv_2508_17459.repeatedLargestUnionEquiv`,
  `Papers.arxiv_2508_17459.repeatedLargestUnionEquiv_apply_parts`,
  `Papers.arxiv_2508_17459.repeatedLargestUnionEquiv_symm_apply_parts`,
  `Papers.arxiv_2508_17459.largestPart_repeatedLargestUnionEquiv_apply`,
  `Papers.arxiv_2508_17459.largestPart_repeatedLargestUnionEquiv_symm_apply`,
  `Papers.arxiv_2508_17459.mem_repeatedLargestDistincts_iff_apply_largestPart_sub_one_mem`,
  `Papers.arxiv_2508_17459.symm_mem_repeatedLargestDistincts_iff`,
  `Papers.arxiv_2508_17459.symm_mem_repeatedLargestDistincts_pred_iff`,
`Papers.arxiv_2508_17459.mem_repeatedLargestDistincts_pred_iff_apply_largestPart_sub_one_notMem`:
  explicit combinatorial bijection $L_k(n) \cup L_{k-1}(n) \simeq L_{k-1}(n + k - 1)$ and its
  fiber classification.
- `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_add_pred`,
  `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_sub_eq`: additive and signed cardinality
  recurrences $\ell_k(n) + \ell_{k-1}(n) = \ell_{k-1}(n + k - 1)$ and
  $\ell_k(n) = -\ell_{k-1}(n) + \ell_{k-1}(n + k - 1)$.
- `Papers.arxiv_2508_17459.table_three_counts_twelve`,
  `Papers.arxiv_2508_17459.table_three_bijection_examples_twelve`: cardinalities and all five
  explicit bijection evaluations for the $n = 12, k = 3$ example.
- `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_two`,
  `Papers.arxiv_2508_17459.card_distincts_le_succ`,
  `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_three`,
  `Papers.arxiv_2508_17459.card_distincts_ge_add_one_two_sub_three`,
  `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_four`,
  `Papers.arxiv_2508_17459.card_distincts_le_add_one_two_sub_four_five_add_six`,
  `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_five`,
  `Papers.arxiv_2508_17459.card_distincts_ge_add_one_two_sub_five_add_eight_nine_sub_ten`:
  expressions for $\ell_2(n), \ell_3(n), \ell_4(n), \ell_5(n)$ in terms of $q(n)$ and the resulting
  distinct-part partition inequalities for $n \ge 1$.
- `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_five_three_ne_printed`,
  `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_five_five_ne_printed`: concrete
  counterexamples at $n = 3$ and $n = 5$ to the printed sign in the $\ell_5(n)$ formula before
  repairing $-q(n - 2) - q(n - 1)$ to $-q(n + 2) - q(n + 1)$.
- `Papers.arxiv_2508_17459.card_distincts_ge_sub_one_two_four_five_six`,
  `Papers.arxiv_2508_17459.card_distincts_le_add_one_two_sub_four_five_add_six_iff_ge_sub`:
  descending-argument form of the $k = 4$ inequality for $n \ge 7$ and its equivalence with the
  ascending form for $n \ge 1$.
- `Papers.arxiv_2508_17459.almostDistinct_intended_domain_witness_twelve`,
  `Papers.arxiv_2508_17459.almostDistinct_higher_order_intended_domain_witness`: simultaneous
  non-vacuity witnesses across $Q(12)$, $S_2(12)$, $S_3(12)$, $L_2(12)$, $L_3(12)$ and across the
  higher-order families $S_4(12)$, $S_5(12)$, $L_4(12)$, $L_5(11)$.

## Source correspondence

Source file: `AEBx.tex` (`arXiv:2508.17459v1`, Section 3):

- Theorem 4 (`\label{genLs}`, lines 181--196):
  `Papers.arxiv_2508_17459.two_le_largestPart_of_mem_repeatedLargestDistincts_add`,
  `Papers.arxiv_2508_17459.repeatedLargestUnionEquiv`,
  `Papers.arxiv_2508_17459.mem_repeatedLargestDistincts_iff_apply_largestPart_sub_one_mem`,
  `Papers.arxiv_2508_17459.symm_mem_repeatedLargestDistincts_iff`,
  `Papers.arxiv_2508_17459.symm_mem_repeatedLargestDistincts_pred_iff`,
  `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_add_pred`,
  `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_sub_eq`,
`Papers.arxiv_2508_17459.mem_repeatedLargestDistincts_pred_iff_apply_largestPart_sub_one_notMem`.
- Table 3 (`\label{tabLs}`, lines 200--212):
  `Papers.arxiv_2508_17459.table_three_counts_twelve`,
  `Papers.arxiv_2508_17459.table_three_bijection_examples_twelve`.
- Corollary 5 (`\label{qL}`, lines 216--228):
  - (a) lines 219--220: `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_two`,
    `Papers.arxiv_2508_17459.card_distincts_le_succ`.
  - (b) lines 221--222: `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_three`,
    `Papers.arxiv_2508_17459.card_distincts_ge_add_one_two_sub_three`.
  - (c) lines 223--224: `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_four`,
    `Papers.arxiv_2508_17459.card_distincts_le_add_one_two_sub_four_five_add_six`.
  - (d) lines 225--226: `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_five`,
    `Papers.arxiv_2508_17459.card_distincts_ge_add_one_two_sub_five_add_eight_nine_sub_ten`,
    `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_five_three_ne_printed`,
    `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_five_five_ne_printed`.
- Concluding descending-argument remark (lines 230--231):
  `Papers.arxiv_2508_17459.card_distincts_ge_sub_one_two_four_five_six`,
  `Papers.arxiv_2508_17459.card_distincts_le_add_one_two_sub_four_five_add_six_iff_ge_sub`,
  `Papers.arxiv_2508_17459.almostDistinct_higher_order_intended_domain_witness`.

## Formalization notes

- In `arXiv:2508.17459v1`, Section 3, Corollary 5(d) (line 225), the displayed identity writes
  $\ell_5(n) = q(n+10) - q(n+9) - q(n+8) + 2q(n+5) - q(n-2) - q(n-1) + q(n)$, with shifted
  arguments $n - 2$ and $n - 1$ in place of $n + 2$ and $n + 1$. Applying
  $\ell_5(n) = -\ell_4(n) + \ell_4(n + 4)$ to Corollary 5(c) gives $-q(n + 2) - q(n + 1)$, which is
  already reflected in the valid companion inequality on line 226. At $n = 3$ and $n = 5$ (where
  every argument in the printed expression is a positive integer, and $L_5(5) = \{(1^5)\}$ is
  nonempty), the printed right-hand side evaluates to $3 \ne 0 = \ell_5(3)$ and
  $6 \ne 1 = \ell_5(5)$; see
  `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_five_three_ne_printed`,
  `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_five_five_ne_printed`, and the repaired
  identity `Papers.arxiv_2508_17459.card_repeatedLargestDistincts_five`.
-/

public section

namespace Papers.arxiv_2508_17459

open Nat.Partition

/-! ### Combinatorial Bijection and Recurrence for `L_k(n)` -/

/-- For `2 ≤ k` and `1 ≤ n`, every partition `q` of `n + k - 1` whose largest part occurs `k - 1`
times and whose remaining parts are distinct satisfies `2 ≤ q.largestPart`. -/
theorem two_le_largestPart_of_mem_repeatedLargestDistincts_add {k n : ℕ} (hk : 2 ≤ k)
    (hn : 1 ≤ n) {q : (n + k - 1).Partition}
    (hq : q ∈ repeatedLargestDistincts (k - 1) (n + k - 1)) :
    2 ≤ q.largestPart := by
  obtain ⟨m, hm, r, _, hr_lt, hparts⟩ :=
    (mem_repeatedLargestDistincts_iff_exists (by omega : 1 ≤ k - 1)).mp hq
  have hmax : q.largestPart = m :=
    largestPart_eq_of_parts_eq_replicate_add (by omega : 1 ≤ k - 1) hm
      (fun a ha ↦ (hr_lt a ha).le) hparts
  rw [hmax]
  by_contra hlt2
  have hm1 : m = 1 := by omega
  subst hm1
  have hr0 : r = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun a ha ↦ ?_
    have hpos : 0 < a := q.parts_pos (hparts ▸ Multiset.mem_add.mpr (Or.inr ha))
    have ha1 := hr_lt a ha
    omega
  have hsum : (Multiset.replicate (k - 1) 1 + r).sum = n + k - 1 := hparts ▸ q.parts_sum
  rw [hr0, add_zero, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
  omega

private theorem replicate_largestPart_le_of_mem_union {k n : ℕ}
    (p : ↥(repeatedLargestDistincts k n ∪ repeatedLargestDistincts (k - 1) n)) :
    Multiset.replicate (k - 1) p.1.largestPart ≤ p.1.parts := by
  rw [← Multiset.le_count_iff_replicate_le]
  rcases Finset.mem_union.mp p.2 with hp | hp <;>
    rw [mem_repeatedLargestDistincts] at hp <;> omega

private theorem mem_parts_and_ne_largestPart_of_mem_sub {k m : ℕ} {q : m.Partition}
    (hq : q ∈ repeatedLargestDistincts (k - 1) m) {a : ℕ}
    (ha : a ∈ q.parts - Multiset.replicate (k - 1) q.largestPart) :
    a ∈ q.parts ∧ a ≠ q.largestPart := by
  have hlt_cnt := Multiset.mem_sub.mp ha
  have hq_count := (mem_repeatedLargestDistincts.mp hq).2.1
  refine ⟨Multiset.count_pos.mp ((Nat.zero_le _).trans_lt hlt_cnt), fun heq ↦ ?_⟩
  subst heq
  rw [Multiset.count_replicate_self, hq_count] at hlt_cnt
  exact (lt_irrefl _) hlt_cnt

private theorem le_largestPart_sub_one_of_mem_sub {k m : ℕ} {q : m.Partition}
    (hq : q ∈ repeatedLargestDistincts (k - 1) m) {a : ℕ}
    (ha : a ∈ q.parts - Multiset.replicate (k - 1) q.largestPart) :
    a ≤ q.largestPart - 1 := by
  obtain ⟨hmem, hne⟩ := mem_parts_and_ne_largestPart_of_mem_sub hq ha
  have hlt : a < q.largestPart := lt_of_le_of_ne (le_largestPart_of_mem hmem) hne
  omega

/-- Explicit combinatorial bijection between
`repeatedLargestDistincts k n ∪ repeatedLargestDistincts (k - 1) n` and
`repeatedLargestDistincts (k - 1) (n + k - 1)` for `2 ≤ k` and `1 ≤ n`: the forward map increases
`k - 1` copies of the largest part by `1`, and the inverse map decreases all `k - 1` copies of the
largest part by `1`. -/
def repeatedLargestUnionEquiv {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ↥(repeatedLargestDistincts k n ∪ repeatedLargestDistincts (k - 1) n) ≃
      ↥(repeatedLargestDistincts (k - 1) (n + k - 1)) where
  toFun p :=
    ⟨{ parts := p.1.parts - Multiset.replicate (k - 1) p.1.largestPart +
          Multiset.replicate (k - 1) (p.1.largestPart + 1)
       parts_pos := fun {a} ha ↦ by
         rcases Multiset.mem_add.mp ha with hsub | hrep
         · exact p.1.parts_pos (Multiset.count_pos.mp
             ((Nat.zero_le _).trans_lt (Multiset.mem_sub.mp hsub)))
         · rw [(Multiset.mem_replicate.mp hrep).2]
           omega
       parts_sum := by
         have hcancel := congrArg Multiset.sum
           (Multiset.sub_add_cancel (replicate_largestPart_le_of_mem_union p))
         rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.1.parts_sum] at hcancel
         rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_add, mul_one]
         omega },
     by
       rw [mem_repeatedLargestDistincts_iff_exists (by omega : 1 ≤ k - 1)]
       refine ⟨p.1.largestPart + 1, by omega,
         p.1.parts - Multiset.replicate (k - 1) p.1.largestPart, ?_, ?_, add_comm _ _⟩
       · rw [Multiset.nodup_iff_count_le_one]
         intro a
         rw [Multiset.count_sub, Multiset.count_replicate]
         split_ifs with ha
         · subst ha
           rcases Finset.mem_union.mp p.2 with hp | hp <;>
             rw [mem_repeatedLargestDistincts] at hp <;> omega
         · by_cases hmem : a ∈ p.1.parts
           · rcases Finset.mem_union.mp p.2 with hp | hp <;>
               rw [mem_repeatedLargestDistincts] at hp <;>
               rw [hp.2.2 a hmem (Ne.symm ha)]
           · rw [Multiset.count_eq_zero_of_notMem hmem]
             omega
       · intro a ha
         have hmem : a ∈ p.1.parts :=
           Multiset.count_pos.mp ((Nat.zero_le _).trans_lt (Multiset.mem_sub.mp ha))
         exact Nat.lt_succ_of_le (le_largestPart_of_mem hmem)⟩
  invFun q :=
    let p' : n.Partition :=
      { parts := q.1.parts - Multiset.replicate (k - 1) q.1.largestPart +
            Multiset.replicate (k - 1) (q.1.largestPart - 1)
        parts_pos := fun {a} ha ↦ by
          have h2 := two_le_largestPart_of_mem_repeatedLargestDistincts_add hk hn q.2
          rcases Multiset.mem_add.mp ha with hsub | hrep
          · exact q.1.parts_pos (Multiset.count_pos.mp
              ((Nat.zero_le _).trans_lt (Multiset.mem_sub.mp hsub)))
          · rw [(Multiset.mem_replicate.mp hrep).2]
            omega
        parts_sum := by
          have h2 := two_le_largestPart_of_mem_repeatedLargestDistincts_add hk hn q.2
          have hq := (mem_repeatedLargestDistincts.mp q.2).2.1
          have hle : Multiset.replicate (k - 1) q.1.largestPart ≤ q.1.parts :=
            Multiset.le_count_iff_replicate_le.mp (by omega)
          have hcancel := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.1.parts_sum] at hcancel
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
          have hmul : (k - 1) * q.1.largestPart = (k - 1) * (q.1.largestPart - 1) + (k - 1) := by
            conv_lhs => rw [show q.1.largestPart = (q.1.largestPart - 1) + 1 by omega]
            rw [mul_add, mul_one]
          omega }
    ⟨p', by
      have h2 := two_le_largestPart_of_mem_repeatedLargestDistincts_add hk hn q.2
      obtain ⟨_, _, hq_other⟩ := mem_repeatedLargestDistincts.mp q.2
      set r' := q.1.parts - Multiset.replicate (k - 1) q.1.largestPart
      have hmax : p'.largestPart = q.1.largestPart - 1 :=
        largestPart_eq_of_parts_eq_replicate_add (by omega : 1 ≤ k - 1) (by omega)
          (fun _ ha ↦ le_largestPart_sub_one_of_mem_sub q.2 ha) (add_comm _ _)
      have hother : ∀ a ∈ p'.parts, a ≠ p'.largestPart → p'.parts.count a = 1 := by
        intro a ha hne
        rw [hmax] at hne
        change (r' + Multiset.replicate (k - 1) (q.1.largestPart - 1)).count a = 1
        simp only [Multiset.count_add, Multiset.count_replicate, Ne.symm hne, ↓reduceIte, add_zero]
        have har' : a ∈ r' := by
          rcases Multiset.mem_add.mp ha with har | hrep
          · exact har
          · exact False.elim (hne (Multiset.mem_replicate.mp hrep).2)
        obtain ⟨hmem_q, hne_q⟩ := mem_parts_and_ne_largestPart_of_mem_sub q.2 har'
        simp only [r', Multiset.count_sub, Multiset.count_replicate, Ne.symm hne_q, ↓reduceIte,
          hq_other a hmem_q hne_q, Nat.sub_zero]
      have hcnt_top :
          p'.parts.count p'.largestPart = (k - 1) + q.1.parts.count (q.1.largestPart - 1) := by
        rw [hmax]
        change (r' + Multiset.replicate (k - 1) (q.1.largestPart - 1)).count
          (q.1.largestPart - 1) = _
        have hne_top : q.1.largestPart ≠ q.1.largestPart - 1 := by omega
        simp only [r', Multiset.count_add, Multiset.count_replicate_self, Multiset.count_sub,
          Multiset.count_replicate, hne_top, ↓reduceIte, Nat.sub_zero, add_comm]
      rw [Finset.mem_union]
      by_cases hmem_sub : q.1.largestPart - 1 ∈ q.1.parts
      · left
        rw [mem_repeatedLargestDistincts]
        have h1 : q.1.parts.count (q.1.largestPart - 1) = 1 :=
          hq_other _ hmem_sub (by omega)
        exact ⟨hn, by omega, hother⟩
      · right
        rw [mem_repeatedLargestDistincts]
        have h0 : q.1.parts.count (q.1.largestPart - 1) = 0 :=
          Multiset.count_eq_zero_of_notMem hmem_sub
        exact ⟨hn, by omega, hother⟩⟩
  left_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    dsimp only
    set q : (n + k - 1).Partition :=
      { parts := p.1.parts - Multiset.replicate (k - 1) p.1.largestPart +
            Multiset.replicate (k - 1) (p.1.largestPart + 1)
        parts_pos := _
        parts_sum := _ }
    have hq_max : q.largestPart = p.1.largestPart + 1 := by
      refine largestPart_eq_of_parts_eq_replicate_add (by omega : 1 ≤ k - 1) (by omega) ?_
        (add_comm _ _)
      intro a ha
      have hmem : a ∈ p.1.parts :=
        Multiset.count_pos.mp ((Nat.zero_le _).trans_lt (Multiset.mem_sub.mp ha))
      exact Nat.le_succ_of_le (le_largestPart_of_mem hmem)
    change q.parts - Multiset.replicate (k - 1) q.largestPart +
        Multiset.replicate (k - 1) (q.largestPart - 1) = p.1.parts
    rw [hq_max, Nat.add_sub_cancel]
    change (p.1.parts - Multiset.replicate (k - 1) p.1.largestPart +
        Multiset.replicate (k - 1) (p.1.largestPart + 1)) -
        Multiset.replicate (k - 1) (p.1.largestPart + 1) +
        Multiset.replicate (k - 1) p.1.largestPart = p.1.parts
    rw [Multiset.add_sub_cancel_right,
      Multiset.sub_add_cancel (replicate_largestPart_le_of_mem_union p)]
  right_inv q := by
    apply Subtype.ext
    apply Nat.Partition.ext
    dsimp only
    have h2 := two_le_largestPart_of_mem_repeatedLargestDistincts_add hk hn q.2
    have hq_count := (mem_repeatedLargestDistincts.mp q.2).2.1
    set p' : n.Partition :=
      { parts := q.1.parts - Multiset.replicate (k - 1) q.1.largestPart +
            Multiset.replicate (k - 1) (q.1.largestPart - 1)
        parts_pos := _
        parts_sum := _ }
    have hp'_max : p'.largestPart = q.1.largestPart - 1 :=
      largestPart_eq_of_parts_eq_replicate_add (by omega : 1 ≤ k - 1) (by omega)
        (fun _ ha ↦ le_largestPart_sub_one_of_mem_sub q.2 ha) (add_comm _ _)
    have hle : Multiset.replicate (k - 1) q.1.largestPart ≤ q.1.parts :=
      Multiset.le_count_iff_replicate_le.mp (by omega)
    change p'.parts - Multiset.replicate (k - 1) p'.largestPart +
        Multiset.replicate (k - 1) (p'.largestPart + 1) = q.1.parts
    rw [hp'_max, show q.1.largestPart - 1 + 1 = q.1.largestPart by omega]
    change (q.1.parts - Multiset.replicate (k - 1) q.1.largestPart +
        Multiset.replicate (k - 1) (q.1.largestPart - 1)) -
        Multiset.replicate (k - 1) (q.1.largestPart - 1) +
        Multiset.replicate (k - 1) q.1.largestPart = q.1.parts
    rw [Multiset.add_sub_cancel_right, Multiset.sub_add_cancel hle]

@[simp, grind =]
theorem repeatedLargestUnionEquiv_apply_parts {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (p : ↥(repeatedLargestDistincts k n ∪ repeatedLargestDistincts (k - 1) n)) :
    (repeatedLargestUnionEquiv hk hn p).1.parts =
      p.1.parts - Multiset.replicate (k - 1) p.1.largestPart +
        Multiset.replicate (k - 1) (p.1.largestPart + 1) := by
  rfl

@[simp, grind =]
theorem repeatedLargestUnionEquiv_symm_apply_parts {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (q : ↥(repeatedLargestDistincts (k - 1) (n + k - 1))) :
    ((repeatedLargestUnionEquiv hk hn).symm q).1.parts =
      q.1.parts - Multiset.replicate (k - 1) q.1.largestPart +
        Multiset.replicate (k - 1) (q.1.largestPart - 1) := by
  rfl

/-- Applying `repeatedLargestUnionEquiv` increases `largestPart` by `1`. -/
@[simp]
theorem largestPart_repeatedLargestUnionEquiv_apply {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (p : ↥(repeatedLargestDistincts k n ∪ repeatedLargestDistincts (k - 1) n)) :
    (repeatedLargestUnionEquiv hk hn p).1.largestPart = p.1.largestPart + 1 := by
  refine largestPart_eq_of_parts_eq_replicate_add (by omega : 1 ≤ k - 1) (by omega) ?_
    (by rw [repeatedLargestUnionEquiv_apply_parts, add_comm])
  intro a ha
  have hmem : a ∈ p.1.parts :=
    Multiset.count_pos.mp ((Nat.zero_le _).trans_lt (Multiset.mem_sub.mp ha))
  exact Nat.le_succ_of_le (le_largestPart_of_mem hmem)

/-- Applying `(repeatedLargestUnionEquiv hk hn).symm` decreases `largestPart` by `1`. -/
@[simp]
theorem largestPart_repeatedLargestUnionEquiv_symm_apply {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (q : ↥(repeatedLargestDistincts (k - 1) (n + k - 1))) :
    ((repeatedLargestUnionEquiv hk hn).symm q).1.largestPart = q.1.largestPart - 1 := by
  have h2 := two_le_largestPart_of_mem_repeatedLargestDistincts_add hk hn q.2
  exact largestPart_eq_of_parts_eq_replicate_add (by omega : 1 ≤ k - 1) (by omega)
    (fun _ ha ↦ le_largestPart_sub_one_of_mem_sub q.2 ha)
    (by rw [repeatedLargestUnionEquiv_symm_apply_parts, add_comm])

/-- Fiber classification for `repeatedLargestUnionEquiv`: a partition `p` in
`repeatedLargestDistincts k n ∪ repeatedLargestDistincts (k - 1) n` lies in
`repeatedLargestDistincts k n` if and only if its image contains a part equal to
`largestPart - 1` (corresponding to $\lambda_{k-1} - 1 = \lambda_k$). -/
theorem mem_repeatedLargestDistincts_iff_apply_largestPart_sub_one_mem {k n : ℕ}
    (hk : 2 ≤ k) (hn : 1 ≤ n)
    (p : ↥(repeatedLargestDistincts k n ∪ repeatedLargestDistincts (k - 1) n)) :
    p.1 ∈ repeatedLargestDistincts k n ↔
      (repeatedLargestUnionEquiv hk hn p).1.largestPart - 1 ∈
        (repeatedLargestUnionEquiv hk hn p).1.parts := by
  rw [largestPart_repeatedLargestUnionEquiv_apply, Nat.add_sub_cancel,
    repeatedLargestUnionEquiv_apply_parts, Multiset.mem_add]
  have hnot_rep : p.1.largestPart ∉ Multiset.replicate (k - 1) (p.1.largestPart + 1) := by
    rw [Multiset.mem_replicate]
    omega
  rw [or_iff_left hnot_rep, Multiset.mem_sub, Multiset.count_replicate_self]
  rcases Finset.mem_union.mp p.2 with hp | hp
  · refine ⟨fun _ ↦ ?_, fun _ ↦ hp⟩
    rw [mem_repeatedLargestDistincts] at hp
    omega
  · have hdisj : p.1 ∉ repeatedLargestDistincts k n :=
      Finset.disjoint_right.mp (disjoint_repeatedLargestDistincts (by omega : k ≠ k - 1)) hp
    rw [mem_repeatedLargestDistincts] at hp
    refine ⟨fun hk_mem ↦ False.elim (hdisj hk_mem), fun hlt ↦ by omega⟩

/-- Complementary fiber classification for `repeatedLargestUnionEquiv`: a partition `p` in
`repeatedLargestDistincts k n ∪ repeatedLargestDistincts (k - 1) n` lies in
`repeatedLargestDistincts (k - 1) n` if and only if its image does not contain a part equal to
`largestPart - 1` (corresponding to $\lambda_{k-1} - 1 > \lambda_k$ when a $k$-th part exists). -/
theorem mem_repeatedLargestDistincts_pred_iff_apply_largestPart_sub_one_notMem {k n : ℕ}
    (hk : 2 ≤ k) (hn : 1 ≤ n)
    (p : ↥(repeatedLargestDistincts k n ∪ repeatedLargestDistincts (k - 1) n)) :
    p.1 ∈ repeatedLargestDistincts (k - 1) n ↔
      (repeatedLargestUnionEquiv hk hn p).1.largestPart - 1 ∉
        (repeatedLargestUnionEquiv hk hn p).1.parts := by
  rw [← mem_repeatedLargestDistincts_iff_apply_largestPart_sub_one_mem hk hn p]
  have hdisj := disjoint_repeatedLargestDistincts (n := n) (by omega : k ≠ k - 1)
  rcases Finset.mem_union.mp p.2 with hp | hp
  · exact ⟨fun hp' ↦ False.elim (Finset.disjoint_left.mp hdisj hp hp'),
      fun hnot ↦ False.elim (hnot hp)⟩
  · exact ⟨fun _ hmem ↦ Finset.disjoint_left.mp hdisj hmem hp, fun _ ↦ hp⟩

/-- Inverse fiber classification: for `q ∈ repeatedLargestDistincts (k - 1) (n + k - 1)`, the
preimage under `repeatedLargestUnionEquiv` belongs to `repeatedLargestDistincts k n` if and only if
`q.largestPart - 1 ∈ q.parts`. -/
theorem symm_mem_repeatedLargestDistincts_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (q : ↥(repeatedLargestDistincts (k - 1) (n + k - 1))) :
    ((repeatedLargestUnionEquiv hk hn).symm q).1 ∈ repeatedLargestDistincts k n ↔
      q.1.largestPart - 1 ∈ q.1.parts := by
  simpa using mem_repeatedLargestDistincts_iff_apply_largestPart_sub_one_mem hk hn
    ((repeatedLargestUnionEquiv hk hn).symm q)

/-- Inverse complementary fiber classification: for
`q ∈ repeatedLargestDistincts (k - 1) (n + k - 1)`, the preimage under `repeatedLargestUnionEquiv`
belongs to `repeatedLargestDistincts (k - 1) n` if and only if
`q.largestPart - 1 ∉ q.parts`. -/
theorem symm_mem_repeatedLargestDistincts_pred_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (q : ↥(repeatedLargestDistincts (k - 1) (n + k - 1))) :
    ((repeatedLargestUnionEquiv hk hn).symm q).1 ∈ repeatedLargestDistincts (k - 1) n ↔
      q.1.largestPart - 1 ∉ q.1.parts := by
  simpa using mem_repeatedLargestDistincts_pred_iff_apply_largestPart_sub_one_notMem hk hn
    ((repeatedLargestUnionEquiv hk hn).symm q)

/-- Additive cardinality recurrence for repeated-largest almost-distinct partitions: for `2 ≤ k`
and `1 ≤ n`, $\ell_k(n) + \ell_{k-1}(n) = \ell_{k-1}(n + k - 1)$. -/
theorem card_repeatedLargestDistincts_add_pred {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (repeatedLargestDistincts k n).card + (repeatedLargestDistincts (k - 1) n).card =
      (repeatedLargestDistincts (k - 1) (n + k - 1)).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_repeatedLargestDistincts (by omega : k ≠ k - 1)),
    ← Fintype.card_coe, Fintype.card_congr (repeatedLargestUnionEquiv hk hn), Fintype.card_coe]

/-- Recurrence for $\ell_k(n) = |L_k(n)|$: for integers `k ≥ 2` and `n ≥ 1`,
$\ell_k(n) = -\ell_{k-1}(n) + \ell_{k-1}(n + k - 1)$. -/
theorem card_repeatedLargestDistincts_sub_eq {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ((repeatedLargestDistincts k n).card : ℤ) =
      -((repeatedLargestDistincts (k - 1) n).card : ℤ) +
        ((repeatedLargestDistincts (k - 1) (n + k - 1)).card : ℤ) := by
  have hadd := card_repeatedLargestDistincts_add_pred hk hn
  omega

/-! ### Worked `n = 12, k = 3` Bijection Example -/

private theorem mem_repeatedLargestDistincts_mkOfPosList {k n m : ℕ} {r l : List ℕ}
    (hk : 1 ≤ k) (hm : 0 < m) (hpos : ∀ a ∈ l, 0 < a) (hsum : l.sum = n)
    (hnd : r.Nodup) (hlt : ∀ a ∈ r, a < m) (heq : l = List.replicate k m ++ r) :
    mkOfPosList n l hpos hsum ∈ repeatedLargestDistincts k n := by
  rw [mem_repeatedLargestDistincts_iff_exists hk]
  refine ⟨m, hm, (r : Multiset ℕ), Multiset.coe_nodup.mpr hnd,
    fun a ha ↦ hlt a (Multiset.mem_coe.mp ha), ?_⟩
  rw [mkOfPosList_parts, heq, ← Multiset.coe_add, Multiset.coe_replicate]

private theorem mem_repeatedSmallestDistincts_mkOfPosList {k n m : ℕ} {r l : List ℕ}
    (hk : 1 ≤ k) (hm : 0 < m) (hpos : ∀ a ∈ l, 0 < a) (hsum : l.sum = n)
    (hnd : r.Nodup) (hgt : ∀ a ∈ r, m < a) (heq : l = r ++ List.replicate k m) :
    mkOfPosList n l hpos hsum ∈ repeatedSmallestDistincts k n := by
  rw [mem_repeatedSmallestDistincts_iff_exists hk]
  refine ⟨m, hm, (r : Multiset ℕ), Multiset.coe_nodup.mpr hnd,
    fun a ha ↦ hgt a (Multiset.mem_coe.mp ha), ?_⟩
  rw [mkOfPosList_parts, heq, ← Multiset.coe_add, Multiset.coe_replicate]

/-- Cardinality verification for the `n = 12, k = 3` example of `repeatedLargestUnionEquiv`:
$|L_3(12)| = 2$, $|L_2(12)| = 3$, $|L_3(12) \cup L_2(12)| = 5$, and $|L_2(14)| = 5$. -/
theorem table_three_counts_twelve :
    (repeatedLargestDistincts 3 12).card = 2 ∧
      (repeatedLargestDistincts 2 12).card = 3 ∧
      (repeatedLargestDistincts 3 12 ∪ repeatedLargestDistincts 2 12).card = 5 ∧
      (repeatedLargestDistincts 2 14).card = 5 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hq12, hq13, hq14, hq15⟩ := card_distincts_one_to_fifteen
  have h2_12 : (repeatedLargestDistincts 2 12).card = 3 := by
    have h := card_repeatedLargestDistincts_add_pred (k := 2) (n := 12) (by omega) (by omega)
    rw [show 2 - 1 = 1 from rfl, show 12 + 2 - 1 = 13 from rfl,
      repeatedLargestDistincts_one (by omega : 1 ≤ 12),
      repeatedLargestDistincts_one (by omega : 1 ≤ 13), hq12, hq13] at h
    omega
  have h2_14 : (repeatedLargestDistincts 2 14).card = 5 := by
    have h := card_repeatedLargestDistincts_add_pred (k := 2) (n := 14) (by omega) (by omega)
    rw [show 2 - 1 = 1 from rfl, show 14 + 2 - 1 = 15 from rfl,
      repeatedLargestDistincts_one (by omega : 1 ≤ 14),
      repeatedLargestDistincts_one (by omega : 1 ≤ 15), hq14, hq15] at h
    omega
  have h3_12 : (repeatedLargestDistincts 3 12).card = 2 := by
    have h := card_repeatedLargestDistincts_add_pred (k := 3) (n := 12) (by omega) (by omega)
    rw [show 3 - 1 = 2 from rfl, show 12 + 3 - 1 = 14 from rfl, h2_12, h2_14] at h
    omega
  have hunion : (repeatedLargestDistincts 3 12 ∪ repeatedLargestDistincts 2 12).card = 5 := by
    rw [Finset.card_union_of_disjoint (disjoint_repeatedLargestDistincts (by omega)), h3_12, h2_12]
  exact ⟨h3_12, h2_12, hunion, h2_14⟩

private theorem repeatedLargestUnionEquiv_mkOfPosList_eq {k m : ℕ} {r l l' : List ℕ}
    (hk : 1 ≤ k) (hm : 0 < m) {hpos : ∀ a ∈ l, 0 < a} {hsum : l.sum = 12}
    {hpos' : ∀ a ∈ l', 0 < a} {hsum' : l'.sum = 14} (hlt : ∀ a ∈ r, a < m)
    (heq : l = List.replicate k m ++ r)
    (hp : mkOfPosList 12 l hpos hsum ∈
      repeatedLargestDistincts 3 12 ∪ repeatedLargestDistincts 2 12)
    (heval :
      ((l.diff (List.replicate 2 m) ++ List.replicate 2 (m + 1) : List ℕ) : Multiset ℕ) =
        (l' : Multiset ℕ)) :
    (repeatedLargestUnionEquiv (by decide : 2 ≤ 3) (by decide : 1 ≤ 12)
      ⟨mkOfPosList 12 l hpos hsum, hp⟩).1 = mkOfPosList 14 l' hpos' hsum' := by
  apply Nat.Partition.ext
  have hmax : (mkOfPosList 12 l hpos hsum).largestPart = m :=
    largestPart_eq_of_parts_eq_replicate_add hk hm
      (fun a ha ↦ (hlt a (Multiset.mem_coe.mp ha)).le)
      (by rw [mkOfPosList_parts, heq, ← Multiset.coe_add, Multiset.coe_replicate])
  rw [repeatedLargestUnionEquiv_apply_parts, hmax, mkOfPosList_parts, mkOfPosList_parts,
    ← Multiset.coe_replicate, ← Multiset.coe_replicate, Multiset.coe_sub, Multiset.coe_add]
  exact heval

/-- Concrete evaluation of `repeatedLargestUnionEquiv` at `n = 12, k = 3` on all five partitions in
$L_3(12) \cup L_2(12)$, verifying `(4, 4, 4) ↦ (5, 5, 4)`, `(3, 3, 3, 2, 1) ↦ (4, 4, 3, 2, 1)`,
`(6, 6) ↦ (7, 7)`, `(5, 5, 2) ↦ (6, 6, 2)`, and `(4, 4, 3, 1) ↦ (5, 5, 3, 1)`. -/
theorem table_three_bijection_examples_twelve :
    (∃ hp : mkOfPosList 12 [4, 4, 4] (by decide) (by decide) ∈ repeatedLargestDistincts 3 12,
      (repeatedLargestUnionEquiv (by decide : 2 ≤ 3) (by decide : 1 ≤ 12)
        ⟨mkOfPosList 12 [4, 4, 4] (by decide) (by decide), Finset.mem_union_left _ hp⟩).1 =
        mkOfPosList 14 [5, 5, 4] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 12 [3, 3, 3, 2, 1] (by decide) (by decide) ∈ repeatedLargestDistincts 3 12,
      (repeatedLargestUnionEquiv (by decide : 2 ≤ 3) (by decide : 1 ≤ 12)
        ⟨mkOfPosList 12 [3, 3, 3, 2, 1] (by decide) (by decide), Finset.mem_union_left _ hp⟩).1 =
        mkOfPosList 14 [4, 4, 3, 2, 1] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 12 [6, 6] (by decide) (by decide) ∈ repeatedLargestDistincts 2 12,
      (repeatedLargestUnionEquiv (by decide : 2 ≤ 3) (by decide : 1 ≤ 12)
        ⟨mkOfPosList 12 [6, 6] (by decide) (by decide), Finset.mem_union_right _ hp⟩).1 =
        mkOfPosList 14 [7, 7] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 12 [5, 5, 2] (by decide) (by decide) ∈ repeatedLargestDistincts 2 12,
      (repeatedLargestUnionEquiv (by decide : 2 ≤ 3) (by decide : 1 ≤ 12)
        ⟨mkOfPosList 12 [5, 5, 2] (by decide) (by decide), Finset.mem_union_right _ hp⟩).1 =
        mkOfPosList 14 [6, 6, 2] (by decide) (by decide)) ∧
    (∃ hp : mkOfPosList 12 [4, 4, 3, 1] (by decide) (by decide) ∈ repeatedLargestDistincts 2 12,
      (repeatedLargestUnionEquiv (by decide : 2 ≤ 3) (by decide : 1 ≤ 12)
        ⟨mkOfPosList 12 [4, 4, 3, 1] (by decide) (by decide), Finset.mem_union_right _ hp⟩).1 =
        mkOfPosList 14 [5, 5, 3, 1] (by decide) (by decide)) := by
  refine ⟨⟨mem_repeatedLargestDistincts_mkOfPosList (m := 4) (r := [])
      (by decide) (by decide) _ _ (by decide) (by decide) rfl,
      repeatedLargestUnionEquiv_mkOfPosList_eq (k := 3) (m := 4) (r := [])
        (by decide) (by decide) (by decide) rfl _ (by decide)⟩,
    ⟨mem_repeatedLargestDistincts_mkOfPosList (m := 3) (r := [2, 1])
      (by decide) (by decide) _ _ (by decide) (by decide) rfl,
      repeatedLargestUnionEquiv_mkOfPosList_eq (k := 3) (m := 3) (r := [2, 1])
        (by decide) (by decide) (by decide) rfl _ (by decide)⟩,
    ⟨mem_repeatedLargestDistincts_mkOfPosList (m := 6) (r := [])
      (by decide) (by decide) _ _ (by decide) (by decide) rfl,
      repeatedLargestUnionEquiv_mkOfPosList_eq (k := 2) (m := 6) (r := [])
        (by decide) (by decide) (by decide) rfl _ (by decide)⟩,
    ⟨mem_repeatedLargestDistincts_mkOfPosList (m := 5) (r := [2])
      (by decide) (by decide) _ _ (by decide) (by decide) rfl,
      repeatedLargestUnionEquiv_mkOfPosList_eq (k := 2) (m := 5) (r := [2])
        (by decide) (by decide) (by decide) rfl _ (by decide)⟩,
    ⟨mem_repeatedLargestDistincts_mkOfPosList (m := 4) (r := [3, 1])
      (by decide) (by decide) _ _ (by decide) (by decide) rfl,
      repeatedLargestUnionEquiv_mkOfPosList_eq (k := 2) (m := 4) (r := [3, 1])
        (by decide) (by decide) (by decide) rfl _ (by decide)⟩⟩

/-! ### Explicit `q(n)` Formulas for `\ell_k(n)` (`2 ≤ k ≤ 5`) and Distinct-Part Inequalities -/

/-- For `1 ≤ n`, $\ell_2(n) = q(n + 1) - q(n)$. -/
theorem card_repeatedLargestDistincts_two {n : ℕ} (hn : 1 ≤ n) :
    ((repeatedLargestDistincts 2 n).card : ℤ) =
      ((distincts (n + 1)).card : ℤ) - ((distincts n).card : ℤ) := by
  have h := card_repeatedLargestDistincts_sub_eq (k := 2) (n := n) (by omega) hn
  rw [show 2 - 1 = 1 from rfl, show n + 2 - 1 = n + 1 by omega,
    repeatedLargestDistincts_one hn,
    repeatedLargestDistincts_one (by omega : 1 ≤ n + 1)] at h
  omega

/-- Monotonicity of strict-partition counts for positive integers: `q(n) ≤ q(n + 1)` for all
`1 ≤ n`. -/
theorem card_distincts_le_succ {n : ℕ} (hn : 1 ≤ n) :
    (distincts n).card ≤ (distincts (n + 1)).card := by
  have h := card_repeatedLargestDistincts_two hn
  omega

/-- For `1 ≤ n`, $\ell_3(n) = q(n + 3) - q(n + 2) - q(n + 1) + q(n)$. -/
theorem card_repeatedLargestDistincts_three {n : ℕ} (hn : 1 ≤ n) :
    ((repeatedLargestDistincts 3 n).card : ℤ) =
      ((distincts (n + 3)).card : ℤ) - ((distincts (n + 2)).card : ℤ) -
        ((distincts (n + 1)).card : ℤ) + ((distincts n).card : ℤ) := by
  have h := card_repeatedLargestDistincts_sub_eq (k := 3) (n := n) (by omega) hn
  rw [show 3 - 1 = 2 from rfl, show n + 3 - 1 = n + 2 by omega,
    card_repeatedLargestDistincts_two hn,
    card_repeatedLargestDistincts_two (by omega : 1 ≤ n + 2),
    show n + 2 + 1 = n + 3 by omega] at h
  omega

/-- Lower bound on `q(n)` from nonnegativity of $\ell_3(n)$: for `1 ≤ n`,
$q(n + 1) + q(n + 2) - q(n + 3) \le q(n)$. -/
theorem card_distincts_ge_add_one_two_sub_three {n : ℕ} (hn : 1 ≤ n) :
    ((distincts (n + 1)).card : ℤ) + ((distincts (n + 2)).card : ℤ) -
        ((distincts (n + 3)).card : ℤ) ≤
      ((distincts n).card : ℤ) := by
  have h := card_repeatedLargestDistincts_three hn
  omega

/-- For `1 ≤ n`, $\ell_4(n) = q(n + 6) - q(n + 5) - q(n + 4) + q(n + 2) + q(n + 1) - q(n)$. -/
theorem card_repeatedLargestDistincts_four {n : ℕ} (hn : 1 ≤ n) :
    ((repeatedLargestDistincts 4 n).card : ℤ) =
      ((distincts (n + 6)).card : ℤ) - ((distincts (n + 5)).card : ℤ) -
        ((distincts (n + 4)).card : ℤ) + ((distincts (n + 2)).card : ℤ) +
        ((distincts (n + 1)).card : ℤ) - ((distincts n).card : ℤ) := by
  have h := card_repeatedLargestDistincts_sub_eq (k := 4) (n := n) (by omega) hn
  rw [show 4 - 1 = 3 from rfl, show n + 4 - 1 = n + 3 by omega,
    card_repeatedLargestDistincts_three hn,
    card_repeatedLargestDistincts_three (by omega : 1 ≤ n + 3),
    show n + 3 + 3 = n + 6 by omega, show n + 3 + 2 = n + 5 by omega,
    show n + 3 + 1 = n + 4 by omega] at h
  omega

/-- Upper bound on `q(n)` from nonnegativity of $\ell_4(n)$: for `1 ≤ n`,
$q(n) \le q(n + 1) + q(n + 2) - q(n + 4) - q(n + 5) + q(n + 6)$. -/
theorem card_distincts_le_add_one_two_sub_four_five_add_six {n : ℕ} (hn : 1 ≤ n) :
    ((distincts n).card : ℤ) ≤
      ((distincts (n + 1)).card : ℤ) + ((distincts (n + 2)).card : ℤ) -
        ((distincts (n + 4)).card : ℤ) - ((distincts (n + 5)).card : ℤ) +
        ((distincts (n + 6)).card : ℤ) := by
  have h := card_repeatedLargestDistincts_four hn
  omega

/-- Repaired identity for $\ell_5(n)$: for `1 ≤ n`,
$\ell_5(n) = q(n + 10) - q(n + 9) - q(n + 8) + 2q(n + 5) - q(n + 2) - q(n + 1) + q(n)$
(correcting the printed terms $-q(n - 2) - q(n - 1)$ to $-q(n + 2) - q(n + 1)$). -/
theorem card_repeatedLargestDistincts_five {n : ℕ} (hn : 1 ≤ n) :
    ((repeatedLargestDistincts 5 n).card : ℤ) =
      ((distincts (n + 10)).card : ℤ) - ((distincts (n + 9)).card : ℤ) -
        ((distincts (n + 8)).card : ℤ) + 2 * ((distincts (n + 5)).card : ℤ) -
        ((distincts (n + 2)).card : ℤ) - ((distincts (n + 1)).card : ℤ) +
        ((distincts n).card : ℤ) := by
  have h := card_repeatedLargestDistincts_sub_eq (k := 5) (n := n) (by omega) hn
  rw [show 5 - 1 = 4 from rfl, show n + 5 - 1 = n + 4 by omega,
    card_repeatedLargestDistincts_four hn,
    card_repeatedLargestDistincts_four (by omega : 1 ≤ n + 4),
    show n + 4 + 6 = n + 10 by omega, show n + 4 + 5 = n + 9 by omega,
    show n + 4 + 4 = n + 8 by omega, show n + 4 + 2 = n + 6 by omega,
    show n + 4 + 1 = n + 5 by omega] at h
  omega

/-- Lower bound on `q(n)` from nonnegativity of $\ell_5(n)$: for `1 ≤ n`,
$q(n + 1) + q(n + 2) - 2q(n + 5) + q(n + 8) + q(n + 9) - q(n + 10) \le q(n)$. -/
theorem card_distincts_ge_add_one_two_sub_five_add_eight_nine_sub_ten {n : ℕ} (hn : 1 ≤ n) :
    ((distincts (n + 1)).card : ℤ) + ((distincts (n + 2)).card : ℤ) -
        2 * ((distincts (n + 5)).card : ℤ) + ((distincts (n + 8)).card : ℤ) +
        ((distincts (n + 9)).card : ℤ) - ((distincts (n + 10)).card : ℤ) ≤
      ((distincts n).card : ℤ) := by
  have h := card_repeatedLargestDistincts_five hn
  omega

/-! ### Counterexamples to the Printed Sign in the `\ell_5(n)` Formula -/

/-- Counterexample at `n = 3` (where every argument `13, 12, 11, 8, 1, 2, 3` is strictly positive):
$\ell_5(3) = 0$, whereas the printed expression with $-q(n - 2) - q(n - 1)$ evaluates to `3`. -/
theorem card_repeatedLargestDistincts_five_three_ne_printed :
    ((repeatedLargestDistincts 5 3).card : ℤ) = 0 ∧
      ((repeatedLargestDistincts 5 3).card : ℤ) ≠
        ((distincts (3 + 10)).card : ℤ) - ((distincts (3 + 9)).card : ℤ) -
          ((distincts (3 + 8)).card : ℤ) + 2 * ((distincts (3 + 5)).card : ℤ) -
          ((distincts (3 - 2)).card : ℤ) - ((distincts (3 - 1)).card : ℤ) +
          ((distincts 3).card : ℤ) := by
  have h5 := card_repeatedLargestDistincts_five (by omega : 1 ≤ 3)
  obtain ⟨hq1, hq2, hq3, hq4, hq5, _, _, hq8, _, _, hq11, hq12, hq13, _, _⟩ :=
    card_distincts_one_to_fifteen
  simp only [Nat.reduceAdd] at h5
  simp only [Nat.reduceAdd, Nat.reduceSub, hq1, hq2, hq3, hq4, hq5, hq8, hq11, hq12, hq13]
    at h5 ⊢
  omega

/-- Counterexample at `n = 5` (where every argument `15, 14, 13, 10, 3, 4, 5` is strictly positive
and `L_5(5) = {(1^5)}` is nonempty): $\ell_5(5) = 1$, whereas the printed expression with
$-q(n - 2) - q(n - 1)$ evaluates to `6`. -/
theorem card_repeatedLargestDistincts_five_five_ne_printed :
    (repeatedLargestDistincts 5 5).Nonempty ∧
      ((repeatedLargestDistincts 5 5).card : ℤ) = 1 ∧
      ((repeatedLargestDistincts 5 5).card : ℤ) ≠
        ((distincts (5 + 10)).card : ℤ) - ((distincts (5 + 9)).card : ℤ) -
          ((distincts (5 + 8)).card : ℤ) + 2 * ((distincts (5 + 5)).card : ℤ) -
          ((distincts (5 - 2)).card : ℤ) - ((distincts (5 - 1)).card : ℤ) +
          ((distincts 5).card : ℤ) := by
  have hself := repeatedLargestDistincts_self (by omega : 1 ≤ 5)
  have hne : (repeatedLargestDistincts 5 5).Nonempty := by
    rw [hself]
    exact Finset.singleton_nonempty _
  have hcard : (repeatedLargestDistincts 5 5).card = 1 := by
    rw [hself, Finset.card_singleton]
  obtain ⟨_, _, hq3, hq4, hq5, _, _, _, _, hq10, _, _, hq13, hq14, hq15⟩ :=
    card_distincts_one_to_fifteen
  simp only [Nat.reduceAdd, Nat.reduceSub, hcard, hq3, hq4, hq5, hq10, hq13, hq14, hq15]
  exact ⟨hne, by omega, by omega⟩

/-! ### Descending-Argument Inequality and Intended-Domain Witnesses -/

/-- Descending-argument reformulation of the `k = 4` inequality: for `7 ≤ n`,
$q(n - 1) + q(n - 2) - q(n - 4) - q(n - 5) + q(n - 6) \le q(n)$. -/
theorem card_distincts_ge_sub_one_two_four_five_six {n : ℕ} (hn : 7 ≤ n) :
    ((distincts (n - 1)).card : ℤ) + ((distincts (n - 2)).card : ℤ) -
        ((distincts (n - 4)).card : ℤ) - ((distincts (n - 5)).card : ℤ) +
        ((distincts (n - 6)).card : ℤ) ≤
      ((distincts n).card : ℤ) := by
  have h := card_distincts_le_add_one_two_sub_four_five_add_six (n := n - 6) (by omega)
  have h1 : n - 6 + 1 = n - 5 := by omega
  have h2 : n - 6 + 2 = n - 4 := by omega
  have h4 : n - 6 + 4 = n - 2 := by omega
  have h5 : n - 6 + 5 = n - 1 := by omega
  have h6 : n - 6 + 6 = n := by omega
  rw [h1, h2, h4, h5, h6] at h
  omega

/-- Simultaneous intended-domain non-vacuity witness at `n = 12` (satisfying every threshold
`1, 2, 4, 7, 11` across the paper), showing that `distincts 12`, `repeatedSmallestDistincts 2 12`,
`repeatedSmallestDistincts 3 12`, `repeatedLargestDistincts 2 12`, and
`repeatedLargestDistincts 3 12` are all simultaneously nonempty on explicit multi-part
partitions. -/
theorem almostDistinct_intended_domain_witness_twelve :
    (distincts 12).Nonempty ∧
      (repeatedSmallestDistincts 2 12).Nonempty ∧
      (repeatedSmallestDistincts 3 12).Nonempty ∧
      (repeatedLargestDistincts 2 12).Nonempty ∧
      (repeatedLargestDistincts 3 12).Nonempty := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← repeatedLargestDistincts_one (by omega : 1 ≤ 12)]
    exact ⟨mkOfPosList 12 [6, 3, 2, 1] (by decide) (by decide),
      mem_repeatedLargestDistincts_mkOfPosList (m := 6) (r := [3, 2, 1])
        (by decide) (by decide) _ _ (by decide) (by decide) rfl⟩
  · exact ⟨mkOfPosList 12 [7, 3, 1, 1] (by decide) (by decide),
      mem_repeatedSmallestDistincts_mkOfPosList (m := 1) (r := [7, 3])
        (by decide) (by decide) _ _ (by decide) (by decide) rfl⟩
  · exact ⟨mkOfPosList 12 [6, 3, 1, 1, 1] (by decide) (by decide),
      mem_repeatedSmallestDistincts_mkOfPosList (m := 1) (r := [6, 3])
        (by decide) (by decide) _ _ (by decide) (by decide) rfl⟩
  · exact ⟨mkOfPosList 12 [4, 4, 3, 1] (by decide) (by decide),
      mem_repeatedLargestDistincts_mkOfPosList (m := 4) (r := [3, 1])
        (by decide) (by decide) _ _ (by decide) (by decide) rfl⟩
  · exact ⟨mkOfPosList 12 [3, 3, 3, 2, 1] (by decide) (by decide),
      mem_repeatedLargestDistincts_mkOfPosList (m := 3) (r := [2, 1])
        (by decide) (by decide) _ _ (by decide) (by decide) rfl⟩

/-- Explicit equivalence between the ascending `k = 4` inequality for `1 ≤ n` and the
descending-argument `k = 4` inequality for `7 ≤ n`. -/
theorem card_distincts_le_add_one_two_sub_four_five_add_six_iff_ge_sub :
    (∀ n : ℕ, 1 ≤ n →
      ((distincts n).card : ℤ) ≤
        ((distincts (n + 1)).card : ℤ) + ((distincts (n + 2)).card : ℤ) -
          ((distincts (n + 4)).card : ℤ) - ((distincts (n + 5)).card : ℤ) +
          ((distincts (n + 6)).card : ℤ)) ↔
    (∀ n : ℕ, 7 ≤ n →
      ((distincts (n - 1)).card : ℤ) + ((distincts (n - 2)).card : ℤ) -
          ((distincts (n - 4)).card : ℤ) - ((distincts (n - 5)).card : ℤ) +
          ((distincts (n - 6)).card : ℤ) ≤
        ((distincts n).card : ℤ)) := by
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · have h' := h (n - 6) (by omega)
    have h1 : n - 6 + 1 = n - 5 := by omega
    have h2 : n - 6 + 2 = n - 4 := by omega
    have h4 : n - 6 + 4 = n - 2 := by omega
    have h5 : n - 6 + 5 = n - 1 := by omega
    have h6 : n - 6 + 6 = n := by omega
    rw [h1, h2, h4, h5, h6] at h'
    omega
  · have h' := h (n + 6) (by omega)
    have h1 : n + 6 - 1 = n + 5 := by omega
    have h2 : n + 6 - 2 = n + 4 := by omega
    have h4 : n + 6 - 4 = n + 2 := by omega
    have h5 : n + 6 - 5 = n + 1 := by omega
    have h6 : n + 6 - 6 = n := by omega
    rw [h1, h2, h4, h5, h6] at h'
    omega

/-- Simultaneous intended-domain non-vacuity witness across the higher-order families
`repeatedSmallestDistincts 4 12`, `repeatedSmallestDistincts 5 12`,
`repeatedLargestDistincts 4 12`, and `repeatedLargestDistincts 5 11`. -/
theorem almostDistinct_higher_order_intended_domain_witness :
    (repeatedSmallestDistincts 4 12).Nonempty ∧
      (repeatedSmallestDistincts 5 12).Nonempty ∧
      (repeatedLargestDistincts 4 12).Nonempty ∧
      (repeatedLargestDistincts 5 11).Nonempty := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨mkOfPosList 12 [8, 1, 1, 1, 1] (by decide) (by decide),
      mem_repeatedSmallestDistincts_mkOfPosList (m := 1) (r := [8])
        (by decide) (by decide) _ _ (by decide) (by decide) rfl⟩
  · exact ⟨mkOfPosList 12 [7, 1, 1, 1, 1, 1] (by decide) (by decide),
      mem_repeatedSmallestDistincts_mkOfPosList (m := 1) (r := [7])
        (by decide) (by decide) _ _ (by decide) (by decide) rfl⟩
  · exact ⟨mkOfPosList 12 [3, 3, 3, 3] (by decide) (by decide),
      mem_repeatedLargestDistincts_mkOfPosList (m := 3) (r := [])
        (by decide) (by decide) _ _ (by decide) (by decide) rfl⟩
  · exact ⟨mkOfPosList 11 [2, 2, 2, 2, 2, 1] (by decide) (by decide),
      mem_repeatedLargestDistincts_mkOfPosList (m := 2) (r := [1])
        (by decide) (by decide) _ _ (by decide) (by decide) rfl⟩

end Papers.arxiv_2508_17459
