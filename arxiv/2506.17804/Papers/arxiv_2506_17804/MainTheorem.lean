module

/-
Source paper attribution (adapted work):
- Title: Greedy Gossiping
- Author: Kada K. Williams (2025)
- Source: arXiv:2506.17804v1 (https://arxiv.org/abs/2506.17804v1)
- Copyright: Copyright © 2025 Kada K. Williams
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Warranty disclaimer: Licensed work is provided "as-is" without warranty of any kind
  (CC BY 4.0 §5).
- Adaptation notice: This file is an AI-generated Lean 4 formalization adapted from the source
  paper.
- Non-endorsement: The author and licensor do not endorse this adaptation or its use.
-/

public import Papers.arxiv_2506_17804.NoSelfGossip
public import Papers.arxiv_2506_17804.Subcase2nSub5

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Theorem 1 (Main Theorem) and Section 3 Hypergraph Greedy Gossiping Bridge

This module completes the formalization of Kada K. Williams, *"Greedy Gossiping"*
(`arXiv:2506.17804v1`), assembling Sections 2.1--2.5 to prove **Theorem 1** (`\label{main}`,
`main.tex:43-45`) unconditionally for all $0 \le m \le 2n - 5$, and connecting the 2-person
telephone model to the $k$-uniform conference call model of **Conjecture 8** (`main.tex:155-162`):

1. **Theorem 1 without self-gossip (`totalGossip_le_optimalGossipCount_of_no_self_gossip`)**:
   Combines the range $0 \le m \le n - 1$ (`totalGossip_le_add_sum_Icc` from Section 2.2),
   $n - 1 \le m \le 2n - 6$ (`totalGossip_le_optimalGossipCount_of_le_two_mul_sub_six` from
   Section 2.4), and $m = 2n - 5$ (`totalGossip_le_optimalGossipCount_of_eq_two_mul_sub_five` from
   Section 2.5).
2. **Unconditional Theorem 1 (`totalGossip_le_optimalGossipCount` and
   `totalGossip_le_totalGossip_starCallSeq`, `main.tex:43-45, 89-91`)**:
   Removes the no-self-gossip hypothesis via strong induction on $n$ and the Section 2.3 minimal
   counterexample reduction (`exists_smaller_counterexample_of_hearsOwnGossip` from Lemma 3),
   establishing that for all $n$ dons and $0 \le m \le 2n - 5$, every valid call schedule of length
   $m$ has total gossip knowledge at most `optimalGossipCount n m = totalGossip (starCallSeq n m)`.
3. **Greedy optimality of the star schedule (`IsGreedyCallAt`, `IsGreedyCallSeq`,
   `isGreedyCallSeq_starCallSeq`, `exists_greedy_callSeq_maximizing_totalGossip`)**:
   Proves that for all $0 \le m \le 2n - 3$, every call in `starCallSeq n m` maximizes the
   step-by-step new gossip gain `stepGossipGain` (reaching $n^2$ at $m = 2n - 3$, matching
   `main.tex:32`), and for $0 \le m \le 2n - 5$ it maximizes total gossip knowledge among all valid
   $m$-call schedules.
4. **Section 3 bridge to $k$-uniform conference calls (`isUniformCallSeq_two_map_toFinset_iff`,
   `isGreedyConfCallSeq_two_map_toFinset_iff`, `conferenceGreedyGossip_two_of_le_two_mul_sub_five`,
   `confTotalGossip_le_of_isGreedyConfCallSeq_of_conjecture`, `main.tex:155-162`)**:
   Establishes the isomorphism between valid 2-person telephone call schedules (`IsValidCallSeq`)
   and 2-uniform conference call schedules (`IsUniformCallSeq 2`) via `Sym2.toFinset`, proving
   optimality of the greedy 2-uniform star schedule for $0 \le m \le 2n - 5$ and stating the
   universal and existential conditional consequences of Conjecture 8
   (`SimpleGraph.ConferenceGreedyGossipConjecture`).

## Main declarations

- `Papers.arxiv_2506_17804.totalGossip_le_optimalGossipCount_of_no_self_gossip`
- `Papers.arxiv_2506_17804.totalGossip_le_optimalGossipCount`
- `Papers.arxiv_2506_17804.totalGossip_le_totalGossip_starCallSeq`
- `Papers.arxiv_2506_17804.IsGreedyCallAt`, `Papers.arxiv_2506_17804.IsGreedyCallSeq`,
  `Papers.arxiv_2506_17804.isGreedyCallSeq_starCallSeq`,
  `Papers.arxiv_2506_17804.exists_greedy_callSeq_maximizing_totalGossip`
- `Papers.arxiv_2506_17804.isUniformCallSeq_two_map_toFinset_iff`,
  `Papers.arxiv_2506_17804.isGreedyConfCallSeq_two_map_toFinset_iff`,
  `Papers.arxiv_2506_17804.conferenceGreedyGossip_two_of_le_two_mul_sub_five`,
  `Papers.arxiv_2506_17804.confTotalGossip_le_of_isGreedyConfCallSeq_of_conjecture`,
  `Papers.arxiv_2506_17804.exists_greedy_confCallSeq_of_conjecture`

## Source correspondence

- `main.tex`, Abstract (line 32), Theorem 1 (lines 43--45),
  Section 2.3 (lines 89--91), Section 2.5 (line 153), and Section 3 Conjecture 8 (lines 155--162).

## Formalization Notes

None (see `README.md#formalization-notes` for minor intermediate proof typos in Sections 2.4
and 2.5 that do not affect Theorem 1).
-/

public section

namespace Papers.arxiv_2506_17804

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-! ### Theorem 1: Unconditional Proof via Minimal Counterexample Induction (`main.tex:43-45`) -/

/-- **Theorem 1 under the no-self-gossip reduction**: For any finite vertex set `V` of size $n$,
any $0 \le m \le 2n - 5$, and any valid call schedule `calls` of length $m$ in which no don hears
her own gossip, `totalGossip calls ≤ optimalGossipCount n m`. -/
theorem totalGossip_le_optimalGossipCount_of_no_self_gossip [Fintype V] {n m : ℕ}
    (hcard : Fintype.card V = n) (hm : m ≤ 2 * n - 5) {calls : List (Sym2 V)}
    (hlen : calls.length = m) (hvalid : IsValidCallSeq calls)
    (hno : ∀ v : V, ¬ HearsOwnGossip calls v) :
    totalGossip calls ≤ optimalGossipCount n m := by
  by_cases hm₁ : m ≤ n - 1
  · rw [optimalGossipCount_of_le_sub_one hm₁, ← hcard, ← hlen]
    exact totalGossip_le_add_sum_Icc calls
  · have hn5 : 5 ≤ n := by omega
    by_cases hm₂ : m ≤ 2 * n - 6
    · exact totalGossip_le_optimalGossipCount_of_le_two_mul_sub_six hcard (by omega) hm₂ hlen
        hvalid hno
    · have hm_eq : m = 2 * n - 5 := by omega
      subst hm_eq
      exact totalGossip_le_optimalGossipCount_of_eq_two_mul_sub_five hcard hn5 hlen hvalid hno

/-- **Theorem 1 (`\label{main}`, `main.tex:43-45`, optimal-value form)**: Let $n$ dons gossip over
the phone in a valid call schedule `calls` of length $m$, with $0 \le m \le 2n - 5$. Then the total
number of gossip items known across all $n$ dons is at most `optimalGossipCount n m`. -/
theorem totalGossip_le_optimalGossipCount {n : ℕ} :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ},
      Fintype.card V = n → m ≤ 2 * n - 5 → ∀ {calls : List (Sym2 V)},
        calls.length = m → IsValidCallSeq calls →
          totalGossip calls ≤ optimalGossipCount n m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ m hcard hm calls hlen hvalid
    by_cases hm₁ : m ≤ n - 1
    · rw [optimalGossipCount_of_le_sub_one hm₁, ← hcard, ← hlen]
      exact totalGossip_le_add_sum_Icc calls
    · by_cases hno : ∀ v : V, ¬ HearsOwnGossip calls v
      · exact totalGossip_le_optimalGossipCount_of_no_self_gossip hcard hm hlen hvalid hno
      · push Not at hno
        rcases hno with ⟨v_star, hself⟩
        have hn5 : 5 ≤ n := by omega
        let n' : ℕ := n - 1
        have hn_eq : n = n' + 1 := by omega
        have hn'2 : 2 ≤ n' := by omega
        have hcard' : Fintype.card V = n' + 1 := hcard.trans hn_eq
        have hm' : n' + 1 ≤ m := by omega
        by_contra hgt
        push Not at hgt
        rw [hn_eq] at hgt
        rcases exists_smaller_counterexample_of_hearsOwnGossip hn'2 hcard' hm' hlen hvalid hself
          hgt with ⟨calls', hlen', hvalid', hgt'⟩
        have hcard_sub : Fintype.card {u : V // u ≠ v_star} = n' := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        have hle' : totalGossip calls' ≤ optimalGossipCount n' (m - 2) :=
          ih n' (by omega) hcard_sub (by omega) hlen' hvalid'
        omega

/-- **Theorem 1 (`\label{main}`, `main.tex:43-45`, star-schedule comparison form)**: For $n \ge 2$
dons and $0 \le m \le 2n - 5$, the first $m$ calls of the greedy star schedule `starCallSeq n m`
maximize total gossip knowledge among all valid call sequences of length $m$. -/
theorem totalGossip_le_totalGossip_starCallSeq [Fintype V] {n m : ℕ}
    (hn : 2 ≤ n) (hcard : Fintype.card V = n) (hm : m ≤ 2 * n - 5)
    {calls : List (Sym2 V)} (hlen : calls.length = m) (hvalid : IsValidCallSeq calls) :
    totalGossip calls ≤ totalGossip (starCallSeq n m) := by
  rw [totalGossip_starCallSeq hn (by omega)]
  exact totalGossip_le_optimalGossipCount hcard hm hlen hvalid

/-! ### Greedy Optimality of `starCallSeq` (`main.tex:43-45, 57-61`) -/

/-- A call `e : Sym2 V` is greedy after prefix `calls` if it is a valid non-diagonal call that
maximizes the amount of new gossip overheard (`stepGossipGain (gossipState calls)`) among all
valid calls. -/
def IsGreedyCallAt (calls : List (Sym2 V)) (e : Sym2 V) : Prop :=
  ¬ e.IsDiag ∧
    ∀ e' : Sym2 V, ¬ e'.IsDiag →
      stepGossipGain (gossipState calls) e' ≤ stepGossipGain (gossipState calls) e

lemma isGreedyCallAt_def (calls : List (Sym2 V)) (e : Sym2 V) :
    IsGreedyCallAt calls e =
      (¬ e.IsDiag ∧
        ∀ e' : Sym2 V, ¬ e'.IsDiag →
          stepGossipGain (gossipState calls) e' ≤ stepGossipGain (gossipState calls) e) := by
  rfl

lemma isGreedyCallAt_iff (calls : List (Sym2 V)) (e : Sym2 V) :
    IsGreedyCallAt calls e ↔
      ¬ e.IsDiag ∧
        ∀ e' : Sym2 V, ¬ e'.IsDiag →
          stepGossipGain (gossipState calls) e' ≤ stepGossipGain (gossipState calls) e := by
  rfl

/-- A call schedule `calls` is a greedy call sequence if every call `calls[t]` maximizes the amount
of new gossip overheard at step `t` (`main.tex:43-45`). -/
def IsGreedyCallSeq (calls : List (Sym2 V)) : Prop :=
  ∀ t : Fin calls.length, IsGreedyCallAt (calls.take t) calls[t]

lemma isGreedyCallSeq_def (calls : List (Sym2 V)) :
    IsGreedyCallSeq calls = ∀ t : Fin calls.length, IsGreedyCallAt (calls.take t) calls[t] := by
  rfl

lemma isGreedyCallSeq_iff (calls : List (Sym2 V)) :
    IsGreedyCallSeq calls ↔ ∀ t : Fin calls.length, IsGreedyCallAt (calls.take t) calls[t] := by
  rfl

/-- For $n \ge 2$ and $0 \le m \le 2n - 3$, the star call sequence `starCallSeq n m` is a greedy
call sequence: every call maximizes the amount of new gossip overheard, reaching total knowledge
$n^2$ at $m = 2n - 3$ (`main.tex:32, 44-45, 57-61`). -/
theorem isGreedyCallSeq_starCallSeq {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ 2 * n - 3) :
    IsGreedyCallSeq (starCallSeq n m) := by
  intro t
  have hlen_star : (starCallSeq n m).length = m := length_starCallSeq hn hm
  have ht_lt_m : (t : ℕ) < m := t.isLt.trans_eq hlen_star
  have htake_t : (starCallSeq n m).take (t : ℕ) = starCallSeq n (t : ℕ) := by
    simp only [starCallSeq_def, List.take_take]
    congr 1; omega
  have htake_succ :
      starCallSeq n ((t : ℕ) + 1) =
        starCallSeq n (t : ℕ) ++ [(starCallSeq n m)[t]] := by
    have h1 : ((starCallSeq n m).take ((t : ℕ) + 1)) = starCallSeq n ((t : ℕ) + 1) := by
      simp only [starCallSeq_def, List.take_take]
      congr 1; omega
    rw [← h1, List.take_add_one, List.getElem?_eq_getElem t.isLt, Option.toList_some, htake_t]
    rfl
  have hnd_t : ¬ ((starCallSeq n m)[t]).IsDiag :=
    (isValidCallSeq_iff _).mp (isValidCallSeq_starCallSeq n m) _ (List.getElem_mem t.isLt)
  rw [isGreedyCallAt_iff, htake_t]
  refine ⟨hnd_t, ?_⟩
  intro e' hnd'
  have htot_star :
      optimalGossipCount n ((t : ℕ) + 1) =
        optimalGossipCount n (t : ℕ) +
          stepGossipGain (gossipState (starCallSeq n (t : ℕ))) (starCallSeq n m)[t] := by
    rw [← totalGossip_starCallSeq hn (by omega), ← totalGossip_starCallSeq hn (by omega),
      htake_succ, totalGossip_append_singleton_eq _ hnd_t]
  by_cases ht_ph1 : (t : ℕ) + 1 ≤ n - 1
  · have hgain_star :
        stepGossipGain (gossipState (starCallSeq n (t : ℕ))) (starCallSeq n m)[t] =
          (t : ℕ) + 2 := by
      rw [optimalGossipCount_of_le_sub_one ht_ph1,
        optimalGossipCount_of_le_sub_one (by omega : (t : ℕ) ≤ n - 1),
        Finset.sum_Icc_succ_top (by omega)] at htot_star
      omega
    have hle' := stepGossipGain_le_length_add_two (starCallSeq n (t : ℕ)) e'
    have hlen_t : (starCallSeq n (t : ℕ)).length = (t : ℕ) := length_starCallSeq hn (by omega)
    omega
  · have ht_ge : n - 1 ≤ (t : ℕ) := by omega
    let k : ℕ := (t : ℕ) - (n - 1)
    have hsub1 : 2 * n - 2 - (t : ℕ) = (n - 2 - k) + 1 := by omega
    have hsub2 : 2 * n - 2 - ((t : ℕ) + 1) = n - 2 - k := by omega
    have hgain_star :
        stepGossipGain (gossipState (starCallSeq n (t : ℕ))) (starCallSeq n m)[t] =
          n - 2 - k := by
      rw [optimalGossipCount_of_ge_sub_one ht_ge,
        optimalGossipCount_of_ge_sub_one (by omega : n - 1 ≤ (t : ℕ) + 1), hsub1, hsub2,
        Finset.sum_Ico_succ_top (by omega)] at htot_star
      have hsum_le : ∑ j ∈ Finset.Ico 1 (n - 2 - k + 1), j ≤ n ^ 2 := by
        have h1 : ∑ j ∈ Finset.Ico 1 (n - 2 - k + 1), j ≤
            ∑ _j ∈ Finset.Ico 1 (n - 2 - k + 1), n :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [Finset.mem_Ico] at hj; omega
        simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.add_sub_cancel] at h1
        have h2 : (n - 2 - k) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        rw [sq]
        omega
      rw [Finset.sum_Ico_succ_top (by omega)] at hsum_le
      omega
    rw [hgain_star]
    induction e' using Sym2.ind with
    | _ x y =>
      have hstate : ∀ v : Fin n,
          gossipState (starCallSeq n (t : ℕ)) v =
            if v.val ≤ k then Finset.univ
            else Finset.univ.filter fun u : Fin n ↦ u.val ≤ v.val :=
        fun v ↦ gossipState_starCallSeq_of_ge_sub_one hn ht_ge (by omega) v
      have hcard_ge : ∀ v : Fin n, k + 2 ≤ (gossipState (starCallSeq n (t : ℕ)) v).card := by
        intro v
        rw [hstate v]
        split_ifs with hv
        · rw [card_univ, Fintype.card_fin]; omega
        · have hsub :
              (Finset.range (k + 2)).attach.image
                (fun r ↦ (⟨r.1, by have := Finset.mem_range.mp r.2; omega⟩ : Fin n)) ⊆
                Finset.univ.filter fun u : Fin n ↦ u.val ≤ v.val := by
            intro u hu
            simp only [mem_image, mem_attach, true_and, Subtype.exists, mem_range] at hu
            rcases hu with ⟨r, hr, rfl⟩
            simp only [mem_filter, mem_univ, true_and]
            omega
          have hle := card_le_card hsub
          rw [card_image_of_injective _ (fun a b hab ↦ by ext; exact congrArg Fin.val hab),
            card_attach, card_range] at hle
          exact hle
      have hcomp :
          gossipState (starCallSeq n (t : ℕ)) x ⊆ gossipState (starCallSeq n (t : ℕ)) y ∨
            gossipState (starCallSeq n (t : ℕ)) y ⊆ gossipState (starCallSeq n (t : ℕ)) x := by
        rw [hstate x, hstate y]
        split_ifs with hx hy hy
        · exact Or.inl Subset.rfl
        · exact Or.inr (subset_univ _)
        · exact Or.inl (subset_univ _)
        · rcases le_total x.val y.val with hxy | hyx
          · left
            intro u hu
            simp only [mem_filter, mem_univ, true_and] at hu ⊢
            omega
          · right
            intro u hu
            simp only [mem_filter, mem_univ, true_and] at hu ⊢
            omega
      rw [stepGossipGain_mk]
      have hcx_le : (gossipState (starCallSeq n (t : ℕ)) x).card ≤ n := by
        simpa [Fintype.card_fin] using card_le_univ (gossipState (starCallSeq n (t : ℕ)) x)
      have hcy_le : (gossipState (starCallSeq n (t : ℕ)) y).card ≤ n := by
        simpa [Fintype.card_fin] using card_le_univ (gossipState (starCallSeq n (t : ℕ)) y)
      have hcx_ge := hcard_ge x
      have hcy_ge := hcard_ge y
      rcases hcomp with hsub | hsub
      · rw [sdiff_eq_empty_iff_subset.mpr hsub, card_empty, add_zero, card_sdiff_of_subset hsub]
        omega
      · rw [sdiff_eq_empty_iff_subset.mpr hsub, card_empty, zero_add, card_sdiff_of_subset hsub]
        omega

/-- **Theorem 1 (`\label{main}`, `main.tex:43-45`, existential greedy-maximization form)**: For all
$n \ge 2$ and $0 \le m \le 2n - 5$, there exists a valid greedy call sequence `gCalls` of length $m$
on `Fin n` (namely `starCallSeq n m`) whose total gossip knowledge is at least that of any valid
call schedule of length $m$ on any $n$-element vertex type `V`. -/
theorem exists_greedy_callSeq_maximizing_totalGossip [Fintype V] {n m : ℕ}
    (hn : 2 ≤ n) (hcard : Fintype.card V = n) (hm : m ≤ 2 * n - 5) :
    ∃ gCalls : List (Sym2 (Fin n)),
      gCalls.length = m ∧
        IsValidCallSeq gCalls ∧
        IsGreedyCallSeq gCalls ∧
        ∀ calls : List (Sym2 V),
          calls.length = m → IsValidCallSeq calls → totalGossip calls ≤ totalGossip gCalls :=
  ⟨starCallSeq n m,
   length_starCallSeq hn (by omega),
   isValidCallSeq_starCallSeq n m,
   isGreedyCallSeq_starCallSeq hn (by omega),
   fun _ hlen hvalid ↦ totalGossip_le_totalGossip_starCallSeq hn hcard hm hlen hvalid⟩

/-! ### Section 3 — Bridge to 2-Uniform Hypergraph Conference Calls (`main.tex:155-162`) -/

lemma card_toFinset_eq_two_iff (e : Sym2 V) :
    e.toFinset.card = 2 ↔ ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.toFinset_mk_eq, Sym2.mk_isDiag_iff]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [card_pair hxy, hxy]

/-- A mapped call sequence `calls.map Sym2.toFinset` is 2-uniform if and only if `calls` is a valid
non-diagonal 2-person call sequence. -/
theorem isUniformCallSeq_two_map_toFinset_iff (calls : List (Sym2 V)) :
    IsUniformCallSeq 2 (calls.map Sym2.toFinset) ↔ IsValidCallSeq calls := by
  simp [isUniformCallSeq_iff, isValidCallSeq_iff, card_toFinset_eq_two_iff]

/-- Every 2-uniform conference call sequence `confCalls : List (Finset V)` arises as
`calls.map Sym2.toFinset` for a valid 2-person call sequence `calls : List (Sym2 V)`. -/
theorem exists_validCallSeq_of_isUniformCallSeq_two {confCalls : List (Finset V)}
    (hunif : IsUniformCallSeq 2 confCalls) :
    ∃ calls : List (Sym2 V),
      IsValidCallSeq calls ∧ calls.map Sym2.toFinset = confCalls := by
  induction confCalls with
  | nil =>
    exact ⟨[], by simp [isValidCallSeq_iff], rfl⟩
  | cons C rest ih =>
    rw [isUniformCallSeq_iff] at hunif
    have hC : C.card = 2 := hunif C List.mem_cons_self
    rcases Finset.card_eq_two.mp hC with ⟨x, y, hxy, rfl⟩
    have hrest : IsUniformCallSeq 2 rest := by
      rw [isUniformCallSeq_iff]
      intro C' hC'
      exact hunif C' (List.mem_cons_of_mem _ hC')
    rcases ih hrest with ⟨calls₀, hvalid₀, hmap₀⟩
    refine ⟨s(x, y) :: calls₀, ?_, by simp [Sym2.toFinset_mk_eq, hmap₀]⟩
    rw [isValidCallSeq_iff] at hvalid₀ ⊢
    intro e he
    rcases List.mem_cons.mp he with rfl | he₀
    · simpa [Sym2.mk_isDiag_iff] using hxy
    · exact hvalid₀ e he₀

lemma confTotalGossip_append_singleton_toFinset [Fintype V] (calls : List (Sym2 V))
    (e : Sym2 V) (hnd : ¬ e.IsDiag) :
    confTotalGossip ((calls.map Sym2.toFinset) ++ [e.toFinset]) =
      confTotalGossip (calls.map Sym2.toFinset) + stepGossipGain (gossipState calls) e := by
  have hmap : (calls.map Sym2.toFinset) ++ [e.toFinset] = (calls ++ [e]).map Sym2.toFinset := by
    simp
  rw [hmap, confTotalGossip_map_toFinset, confTotalGossip_map_toFinset,
    totalGossip_append_singleton_eq calls hnd]

lemma isGreedyConfStep_two_toFinset_iff [Fintype V] (calls : List (Sym2 V)) (e : Sym2 V) :
    IsGreedyConfStep 2 (confGossipState (calls.map Sym2.toFinset)) e.toFinset ↔
      IsGreedyCallAt calls e := by
  rw [isGreedyConfStep_iff, card_toFinset_eq_two_iff, isGreedyCallAt_iff]
  refine and_congr_right fun hnd ↦ ?_
  constructor
  · intro h e' hnd'
    have hC' : e'.toFinset.card = 2 := (card_toFinset_eq_two_iff e').mpr hnd'
    have hstep := h e'.toFinset hC'
    have h1 :
        (∑ v : V, (confGossipStep (confGossipState (calls.map Sym2.toFinset))
          e'.toFinset v).card) =
          confTotalGossip ((calls.map Sym2.toFinset) ++ [e'.toFinset]) := by
      rw [confTotalGossip_def, confGossipState_concat]
    have h2 :
        (∑ v : V, (confGossipStep (confGossipState (calls.map Sym2.toFinset))
          e.toFinset v).card) =
          confTotalGossip ((calls.map Sym2.toFinset) ++ [e.toFinset]) := by
      rw [confTotalGossip_def, confGossipState_concat]
    rw [h1, h2, confTotalGossip_append_singleton_toFinset calls e' hnd',
      confTotalGossip_append_singleton_toFinset calls e hnd] at hstep
    omega
  · intro h C' hC'
    rcases Finset.card_eq_two.mp hC' with ⟨x, y, hxy, rfl⟩
    have hnd' : ¬ (s(x, y) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hxy
    have hgain := h s(x, y) hnd'
    have h1 :
        (∑ v : V, (confGossipStep (confGossipState (calls.map Sym2.toFinset))
          (s(x, y) : Sym2 V).toFinset v).card) =
          confTotalGossip ((calls.map Sym2.toFinset) ++ [(s(x, y) : Sym2 V).toFinset]) := by
      rw [confTotalGossip_def, confGossipState_concat]
    have h2 :
        (∑ v : V, (confGossipStep (confGossipState (calls.map Sym2.toFinset))
          e.toFinset v).card) =
          confTotalGossip ((calls.map Sym2.toFinset) ++ [e.toFinset]) := by
      rw [confTotalGossip_def, confGossipState_concat]
    have hpair : ({x, y} : Finset V) = (s(x, y) : Sym2 V).toFinset := by
      simp [Sym2.toFinset_mk_eq]
    rw [hpair, h1, h2, confTotalGossip_append_singleton_toFinset calls s(x, y) hnd',
      confTotalGossip_append_singleton_toFinset calls e hnd]
    omega

/-- A mapped call sequence `calls.map Sym2.toFinset` is a greedy 2-uniform conference call sequence
if and only if `calls` is a greedy 2-person call sequence. -/
theorem isGreedyConfCallSeq_two_map_toFinset_iff [Fintype V] (calls : List (Sym2 V)) :
    IsGreedyConfCallSeq 2 (calls.map Sym2.toFinset) ↔ IsGreedyCallSeq calls := by
  rw [isGreedyConfCallSeq_iff, isGreedyCallSeq_iff]
  constructor
  · intro h t
    have ht' : (t : ℕ) < (calls.map Sym2.toFinset).length := by simp [t.isLt]
    have hstep := h ⟨(t : ℕ), ht'⟩
    change IsGreedyConfStep 2 (confGossipState ((calls.map Sym2.toFinset).take (t : ℕ)))
      (calls.map Sym2.toFinset)[(t : ℕ)] at hstep
    rw [← List.map_take, List.getElem_map] at hstep
    exact (isGreedyConfStep_two_toFinset_iff (calls.take t) calls[t]).mp hstep
  · intro h t
    have hlen_map : (calls.map Sym2.toFinset).length = calls.length := by simp
    have ht' : (t : ℕ) < calls.length := t.isLt.trans_eq hlen_map
    have hstep :=
      (isGreedyConfStep_two_toFinset_iff (calls.take (t : ℕ)) (calls[(t : ℕ)]'ht')).mpr
        (h ⟨(t : ℕ), ht'⟩)
    change IsGreedyConfStep 2 (confGossipState ((calls.map Sym2.toFinset).take (t : ℕ)))
      (calls.map Sym2.toFinset)[(t : ℕ)]
    rwa [← List.map_take, List.getElem_map]

/-- **Theorem 1 in the language of 2-uniform conference calls (`main.tex:43-45, 159-161`)**: For
$k = 2$ and $0 \le m \le 2n - 5$ ($n \ge 2$), the mapped star schedule
`(starCallSeq n m).map Sym2.toFinset` is a greedy 2-uniform conference call sequence of length $m$
that maximizes `confTotalGossip` among all 2-uniform conference call sequences of length $m$ on
`Fin n`. -/
theorem conferenceGreedyGossip_two_of_le_two_mul_sub_five {n m : ℕ}
    (hn : 2 ≤ n) (hm : m ≤ 2 * n - 5) :
    ∃ gCalls : List (Finset (Fin n)),
      gCalls.length = m ∧
        IsGreedyConfCallSeq 2 gCalls ∧
        ∀ calls : List (Finset (Fin n)),
          calls.length = m → IsUniformCallSeq 2 calls →
            confTotalGossip calls ≤ confTotalGossip gCalls := by
  refine ⟨(starCallSeq n m).map Sym2.toFinset, ?_, ?_, ?_⟩
  · rw [List.length_map, length_starCallSeq hn (by omega)]
  · rw [isGreedyConfCallSeq_two_map_toFinset_iff]
    exact isGreedyCallSeq_starCallSeq hn (by omega)
  · intro confCalls hlen hunif
    rcases exists_validCallSeq_of_isUniformCallSeq_two hunif with ⟨calls, hvalid, rfl⟩
    rw [List.length_map] at hlen
    rw [confTotalGossip_map_toFinset, confTotalGossip_map_toFinset]
    exact totalGossip_le_totalGossip_starCallSeq hn (Fintype.card_fin n) hm hlen hvalid

/-- **Conditional universal consequence of Conjecture 8 (`main.tex:159-161`)**: Under the open
`ConferenceGreedyGossipConjecture`, for any $n \ge k \ge 2$ and any $m$ strictly less than the
minimal number of $k$-person conference calls needed for complete gossiping, every greedy
$k$-uniform conference call schedule `gCalls` of length $m$ maximizes `confTotalGossip` among all
$k$-uniform conference call schedules of length $m$. -/
theorem confTotalGossip_le_of_isGreedyConfCallSeq_of_conjecture
    (hconj : ConferenceGreedyGossipConjecture) {n k m : ℕ}
    (hk : 2 ≤ k) (hn : k ≤ n) (hm : ¬ CanCompleteConfGossipIn n k m)
    {gCalls calls : List (Finset (Fin n))} (hglen : gCalls.length = m)
    (hgreedy : IsGreedyConfCallSeq k gCalls) (hlen : calls.length = m)
    (hunif : IsUniformCallSeq k calls) :
    confTotalGossip calls ≤ confTotalGossip gCalls :=
  ((conferenceGreedyGossipConjectureAt_iff n k m).mp
    ((conferenceGreedyGossipConjecture_iff.mp hconj) n k m)) hk hn hm gCalls hglen hgreedy
    calls hlen hunif

/-- **Conditional existential consequence of Conjecture 8 (`main.tex:159-161`)**: Under the open
`ConferenceGreedyGossipConjecture`, for any $n \ge k \ge 2$ and any $m$ strictly less than the
minimal number of $k$-person conference calls needed for complete gossiping, there exists a greedy
$k$-uniform conference call schedule of length $m$ maximizing `confTotalGossip`. -/
theorem exists_greedy_confCallSeq_of_conjecture
    (hconj : ConferenceGreedyGossipConjecture) {n k m : ℕ}
    (hk : 2 ≤ k) (hn : k ≤ n) (hm : ¬ CanCompleteConfGossipIn n k m) :
    ∃ gCalls : List (Finset (Fin n)),
      gCalls.length = m ∧
        IsGreedyConfCallSeq k gCalls ∧
        ∀ calls : List (Finset (Fin n)),
          calls.length = m → IsUniformCallSeq k calls →
            confTotalGossip calls ≤ confTotalGossip gCalls := by
  rcases exists_isGreedyConfCallSeq (V := Fin n) (by simpa using hn) m with
    ⟨gCalls, hglen, hgreedy⟩
  exact ⟨gCalls, hglen, hgreedy, fun calls hlen hunif ↦
    confTotalGossip_le_of_isGreedyConfCallSeq_of_conjecture hconj hk hn hm hglen hgreedy hlen
      hunif⟩

end Papers.arxiv_2506_17804
