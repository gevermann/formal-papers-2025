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

public import Papers.arxiv_2506_17804.FirstFinalCalls
public import Papers.arxiv_2506_17804.StarSchedule

/-!
# Section 2.5 (Part 4) — Resolution of the Subcase $m = 2n - 5$

This module completes the formalization of Section 2.5 of Kada K. Williams, *"Greedy Gossiping"*
(`arXiv:2506.17804v1`), lines 123--153, proving that when $m = 2n - 5$ ($n \ge 5$) and no don hears
her own gossip, the total gossip knowledge satisfies
$$N \le n^2 - 3 = \text{optimalGossipCount } n\; (2n - 5).$$

## Proof outline (`main.tex:123-153`)

1. By Lemma 5 (`exists_hearersCard_le_or_knownCard_le_sub_two`), either some don $v_0$ has
   $a_{v_0} \le n - 2$ or some don $v_0$ has $b_{v_0} \le n - 2$. By reversing the call sequence
   (`totalGossip_reverse`, `hearersCard_reverse`, `hearsOwnGossip_reverse_iff`), we reduce to the
   case where $a_{v_0} \le n - 2$ for some $v_0$.
2. Assuming for contradiction that $N \ge n^2 - 2$, we must have $N = n^2 - 2$, $a_{v_0} = n - 2$,
   and $a_v = n$ for all $v \ne v_0$.
3. By Lemma 6 (`isMutualFirstCall_of_hearersCard_eq_card` and
   `hearersCard_eq_of_isMutualFirstCall`), a vertex has a mutual first call if and only if
   $v \ne v_0$, so $2\,|\text{mutualFirstCalls}| = n - 1$ (in particular $n$ is odd).
4. By the time-reversed dual of Lemma 6 (`isMutualFinalCall_of_knownCard_eq_card` and
   `knownCard_eq_of_isMutualFinalCall`) and parity, there is a unique vertex $v_{\text{last}}$ whose
   final call is not mutual, $2\,|\text{mutualFinalCalls}| = n - 1$, $b_{v_{\text{last}}} = n - 2$,
   and $b_v = n$ for all $v \ne v_{\text{last}}$.
5. The mutual first calls and mutual final calls are disjoint (else a pair of callers would only
   know at most $2 < n - 2$ gossips), leaving $|\text{miscCalls}| = (2n - 5) - (n - 1) = n - 4$
   miscellaneous calls.
6. If the miscellaneous calls do not isolate any vertex, Lemma 7
   (`one_le_unrelatedCallsCard_of_no_misc_isolated`) gives $c_v \ge 1$ for all $v$, and summing
   Lemma 4 (`two_mul_totalGossip_add_sum_unrelated_le`) yields $N \le n^2 - 5$, a contradiction.
   Otherwise, some vertex $v_i$ is isolated by miscellaneous calls, so $d_{v_i} \le 2$; since
   neither $v_0$ nor $v_{\text{last}}$ can be isolated by miscellaneous calls, $a_{v_i} = n$ and
   $b_{v_i} = n$, contradicting Lemma 4 ($2 \ge 3 + c_{v_i}$).

## Main declarations

- `Papers.arxiv_2506_17804.optimalGossipCount_two_mul_sub_five`
- `Papers.arxiv_2506_17804.section25_sum_identity`
- `Papers.arxiv_2506_17804.section25_printed_sum_counterexample`
- `Papers.arxiv_2506_17804.totalGossip_le_optimalGossipCount_of_eq_two_mul_sub_five`

## Source correspondence

- `main.tex`, Section 2.5 (lines 123--153).

## Formalization Notes

See `README.md#formalization-notes` (Item 3): in `main.tex:147` (`arXiv:2506.17804v1`),
summing $d_i + (n - a_i) + (n - b_i) \ge 3 + c_i$ over $i = 1, \dots, n$ yields
$2m + 2(n^2 - N) \ge 4n$ (proved in `section25_sum_identity`) rather than the printed
$2m + (n^2 - N) \ge 4n$, which drops the factor of $2$ on $n^2 - N$ (refuted in
`section25_printed_sum_counterexample`); the subsequent conclusion $N \le n^2 - 5$ follows from the
corrected sum $2m + 2(n^2 - N) \ge 4n$.
-/

public section

namespace Papers.arxiv_2506_17804

open Finset SimpleGraph

variable {V : Type*}

/-! ### Value of `optimalGossipCount n (2 * n - 5)` -/

/-- For $n \ge 5$, `optimalGossipCount n (2 * n - 5) = n ^ 2 - 3` (`main.tex:60, 125`). -/
theorem optimalGossipCount_two_mul_sub_five {n : ℕ} (hn : 5 ≤ n) :
    optimalGossipCount n (2 * n - 5) = n ^ 2 - 3 := by
  rw [optimalGossipCount_of_ge_sub_one (by omega)]
  have hsub : 2 * n - 2 - (2 * n - 5) = 3 := by omega
  have hsum : ∑ j ∈ Finset.Ico 1 3, j = 3 := by decide
  rw [hsub, hsum]

/-! ### Pairwise-Disjoint Call Families (`main.tex:135, 148`) -/

private lemma mutualFirstCalls_pairwise (calls : List (Sym2 V)) :
    ∀ t₁ ∈ mutualFirstCalls calls, ∀ t₂ ∈ mutualFirstCalls calls, ∀ v : V,
      v ∈ calls[t₁] → v ∈ calls[t₂] → t₁ = t₂ := by
  intro t₁ ht₁ t₂ ht₂ v hv₁ hv₂
  rw [mem_mutualFirstCalls_iff, isMutualFirstCall_iff] at ht₁ ht₂
  exact (ht₁ v hv₁).unique (ht₂ v hv₂)

private lemma mutualFinalCalls_pairwise (calls : List (Sym2 V)) :
    ∀ t₁ ∈ mutualFinalCalls calls, ∀ t₂ ∈ mutualFinalCalls calls, ∀ v : V,
      v ∈ calls[t₁] → v ∈ calls[t₂] → t₁ = t₂ := by
  intro t₁ ht₁ t₂ ht₂ v hv₁ hv₂
  rw [mem_mutualFinalCalls_iff, isMutualFinalCall_iff] at ht₁ ht₂
  exact (ht₁ v hv₁).unique (ht₂ v hv₂)

variable [DecidableEq V]

/-- If `M` is a family of calls in a schedule `calls` such that no vertex belongs to two distinct
calls of `M`, then each vertex belongs to at most one call of `M`. -/
private lemma card_filter_mem_le_one_of_pairwise {calls : List (Sym2 V)}
    {M : Finset (Fin calls.length)}
    (hpair : ∀ t₁ ∈ M, ∀ t₂ ∈ M, ∀ v : V, v ∈ calls[t₁] → v ∈ calls[t₂] → t₁ = t₂)
    (v : V) :
    (M.filter fun t ↦ v ∈ calls[t]).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro t₁ t₂ ht₁ ht₂
  rw [mem_filter] at ht₁ ht₂
  exact hpair t₁ ht₁.1 t₂ ht₂.1 v ht₁.2 ht₂.2

/-- If a vertex `v` is isolated by the miscellaneous calls (`∀ t ∈ miscCalls calls, v ∉ calls[t]`),
then `v` participates in at most $2$ calls in total (`incidentCallsCard calls v ≤ 2`,
`main.tex:148`). -/
private lemma incidentCallsCard_le_two_of_misc_isolated {calls : List (Sym2 V)} {v : V}
    (hiso : ∀ t ∈ miscCalls calls, v ∉ calls[t]) :
    incidentCallsCard calls v ≤ 2 := by
  let F₁ := (mutualFirstCalls calls).filter fun t ↦ v ∈ calls[t]
  let F₂ := (mutualFinalCalls calls).filter fun t ↦ v ∈ calls[t]
  have hsub : incidentCalls calls v ⊆ F₁ ∪ F₂ := by
    intro t ht
    rw [mem_incidentCalls_iff] at ht
    by_contra hnot
    rw [mem_union, mem_filter, mem_filter, not_or] at hnot
    have h1 : t ∉ mutualFirstCalls calls := fun h ↦ hnot.1 ⟨h, ht⟩
    have h2 : t ∉ mutualFinalCalls calls := fun h ↦ hnot.2 ⟨h, ht⟩
    have hmisc : t ∈ miscCalls calls := by
      rw [miscCalls_def, mem_sdiff, mem_union]
      exact ⟨mem_univ t, not_or.mpr ⟨h1, h2⟩⟩
    exact hiso t hmisc ht
  have hle1 : F₁.card ≤ 1 :=
    card_filter_mem_le_one_of_pairwise (mutualFirstCalls_pairwise calls) v
  have hle2 : F₂.card ≤ 1 :=
    card_filter_mem_le_one_of_pairwise (mutualFinalCalls_pairwise calls) v
  rw [incidentCallsCard_def]
  have hcard_le := (card_le_card hsub).trans (card_union_le F₁ F₂)
  omega

/-! ### Closed-Pair Gossip Bound (`main.tex:135, 149`) -/

/-- If a vertex `v` never participates in any call of `calls`, then `knownCard calls v = 1`. -/
private lemma knownCard_eq_one_of_forall_not_mem {calls : List (Sym2 V)} {v : V}
    (h : ∀ t : Fin calls.length, v ∉ calls[t]) :
    knownCard calls v = 1 := by
  have hno : ∀ e ∈ calls, v ∉ e := by
    intro e he
    rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
    exact h ⟨i, hi⟩
  have hstate : gossipState calls v = {v} := by
    simpa using gossipState_append_eq_of_forall_not_mem [] calls hno
  rw [knownCard_def, hstate, card_singleton]

/-- If every call in `l` that involves `x` or `y` has both endpoints in `{x, y}`, then
`gossipState l x ⊆ {x, y}` and `gossipState l y ⊆ {x, y}`. -/
private lemma gossipState_subset_pair_of_closed {l : List (Sym2 V)} {x y : V}
    (hcl : ∀ e ∈ l, (x ∈ e ∨ y ∈ e) → ∀ z ∈ e, z = x ∨ z = y) :
    gossipState l x ⊆ ({x, y} : Finset V) ∧ gossipState l y ⊆ ({x, y} : Finset V) := by
  induction l using List.reverseRecOn with
  | nil =>
    simp [gossipState_nil]
  | append_singleton init e ih =>
    have hinit : ∀ e' ∈ init, (x ∈ e' ∨ y ∈ e') → ∀ z ∈ e', z = x ∨ z = y :=
      fun e' he' ↦ hcl e' (List.mem_append_left _ he')
    rcases ih hinit with ⟨ihx, ihy⟩
    have he_mem : e ∈ init ++ [e] := List.mem_append_right _ (List.mem_singleton_self e)
    induction e using Sym2.ind with
    | _ p q =>
      refine ⟨?_, ?_⟩
      · rw [gossipState_concat, gossipStep_mk]
        split_ifs with hx
        · have hpq := hcl s(p, q) he_mem (Or.inl (by simpa using hx))
          have hp : p = x ∨ p = y := hpq p (by simp)
          have hq : q = x ∨ q = y := hpq q (by simp)
          have hsub_p : gossipState init p ⊆ {x, y} := by rcases hp with rfl | rfl <;> assumption
          have hsub_q : gossipState init q ⊆ {x, y} := by rcases hq with rfl | rfl <;> assumption
          exact union_subset hsub_p hsub_q
        · exact ihx
      · rw [gossipState_concat, gossipStep_mk]
        split_ifs with hy
        · have hpq := hcl s(p, q) he_mem (Or.inr (by simpa using hy))
          have hp : p = x ∨ p = y := hpq p (by simp)
          have hq : q = x ∨ q = y := hpq q (by simp)
          have hsub_p : gossipState init p ⊆ {x, y} := by rcases hp with rfl | rfl <;> assumption
          have hsub_q : gossipState init q ⊆ {x, y} := by rcases hq with rfl | rfl <;> assumption
          exact union_subset hsub_p hsub_q
        · exact ihy

/-- If `t` is the final call of `v_last` (`calls[t] = s(v_last, u)`), and `t` is also a mutual first
call, then `v_last` only ever learns the gossip of `v_last` and `u`, so
`knownCard calls v_last ≤ 2`. -/
private lemma knownCard_le_two_of_finalCall_isMutualFirstCall {calls : List (Sym2 V)}
    {v_last : V} {t : Fin calls.length} (hfinal : IsFinalCallOf calls v_last t)
    (hfirst : IsMutualFirstCall calls t) :
    knownCard calls v_last ≤ 2 := by
  rw [isFinalCallOf_iff] at hfinal
  rw [isMutualFirstCall_iff] at hfirst
  rcases Sym2.mem_iff_exists.mp hfinal.1 with ⟨u, he⟩
  have htake_succ : calls.take ((t : ℕ) + 1) = calls.take (t : ℕ) ++ [s(v_last, u)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem t.isLt, Option.toList_some]
    exact congrArg (fun x ↦ calls.take (t : ℕ) ++ [x]) he
  have hfirst_v : v_last ∈ calls[t] ∧ ∀ s : Fin calls.length, s < t → v_last ∉ calls[s] :=
    (isFirstCallOf_iff calls v_last t).mp (hfirst v_last (by rw [he]; simp))
  have hfirst_u : u ∈ calls[t] ∧ ∀ s : Fin calls.length, s < t → u ∉ calls[s] :=
    (isFirstCallOf_iff calls u t).mp (hfirst u (by rw [he]; simp))
  have hnot_pre_v : ∀ e ∈ calls.take (t : ℕ), v_last ∉ e := by
    intro e he'
    rcases List.mem_iff_getElem.mp he' with ⟨i, hi, rfl⟩
    rw [List.getElem_take]
    have hi_lt : i < (t : ℕ) := by rw [List.length_take] at hi; omega
    exact hfirst_v.2 ⟨i, hi_lt.trans t.isLt⟩ hi_lt
  have hnot_pre_u : ∀ e ∈ calls.take (t : ℕ), u ∉ e := by
    intro e he'
    rcases List.mem_iff_getElem.mp he' with ⟨i, hi, rfl⟩
    rw [List.getElem_take]
    have hi_lt : i < (t : ℕ) := by rw [List.length_take] at hi; omega
    exact hfirst_u.2 ⟨i, hi_lt.trans t.isLt⟩ hi_lt
  have hnot_suf_v : ∀ e ∈ calls.drop ((t : ℕ) + 1), v_last ∉ e := by
    intro e he'
    rcases List.mem_iff_getElem.mp he' with ⟨i, hi, rfl⟩
    rw [List.getElem_drop]
    have hi_lt : (t : ℕ) + 1 + i < calls.length := by rw [List.length_drop] at hi; omega
    have hlt_i : t < ⟨(t : ℕ) + 1 + i, hi_lt⟩ := by change (t : ℕ) < (t : ℕ) + 1 + i; omega
    exact hfinal.2 ⟨(t : ℕ) + 1 + i, hi_lt⟩ hlt_i
  have hpre_v : gossipState (calls.take (t : ℕ)) v_last = {v_last} := by
    simpa using gossipState_append_eq_of_forall_not_mem [] (calls.take (t : ℕ)) hnot_pre_v
  have hpre_u : gossipState (calls.take (t : ℕ)) u = {u} := by
    simpa using gossipState_append_eq_of_forall_not_mem [] (calls.take (t : ℕ)) hnot_pre_u
  have hstate : gossipState calls v_last = ({v_last, u} : Finset V) := by
    conv_lhs => rw [← List.take_append_drop ((t : ℕ) + 1) calls]
    rw [gossipState_append_eq_of_forall_not_mem _ _ hnot_suf_v, htake_succ, gossipState_concat,
      gossipStep_mk]
    simp [hpre_v, hpre_u]
  rw [knownCard_def, hstate]
  exact card_le_two

section Fintype

variable [Fintype V]

/-- If `M` is a family of calls in a valid schedule `calls` such that no vertex belongs to two
distinct calls of `M`, then the number of vertices covered by `M` is exactly $2\,|M|$. -/
private lemma card_filter_exists_mem_eq_two_mul_card {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) {M : Finset (Fin calls.length)}
    (hpair : ∀ t₁ ∈ M, ∀ t₂ ∈ M, ∀ v : V, v ∈ calls[t₁] → v ∈ calls[t₂] → t₁ = t₂) :
    (Finset.univ.filter fun v : V ↦ ∃ t ∈ M, v ∈ calls[t]).card = 2 * M.card := by
  have hcard_V : ∀ (p : V → Prop) [DecidablePred p],
      (Finset.univ.filter p).card = ∑ v : V, if p v then 1 else 0 := by
    intro p _; rw [← Finset.sum_filter]; simp
  have hcard_M : ∀ (p : Fin calls.length → Prop) [DecidablePred p],
      (M.filter p).card = ∑ t ∈ M, if p t then 1 else 0 := by
    intro p _; rw [← Finset.sum_filter]; simp
  have hsum_v :
      (Finset.univ.filter fun v : V ↦ ∃ t ∈ M, v ∈ calls[t]).card =
        ∑ v : V, ∑ t ∈ M, if v ∈ calls[t] then 1 else 0 := by
    rw [hcard_V]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← hcard_M]
    by_cases hex : ∃ t ∈ M, v ∈ calls[t]
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨t₀, ht₀M, hvt₀⟩
      have hle : (M.filter fun t ↦ v ∈ calls[t]).card ≤ 1 :=
        card_filter_mem_le_one_of_pairwise hpair v
      have hpos : 0 < (M.filter fun t ↦ v ∈ calls[t]).card :=
        Finset.card_pos.mpr ⟨t₀, mem_filter.mpr ⟨ht₀M, hvt₀⟩⟩
      omega
    · simp only [hex, ↓reduceIte]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht hvt
      exact hex ⟨t, ht, hvt⟩
  rw [hsum_v, Finset.sum_comm]
  have heach : ∀ t ∈ M, (∑ v : V, if v ∈ calls[t] then 1 else 0) = 2 := by
    intro t _
    have hnd : ¬ calls[t].IsDiag :=
      (isValidCallSeq_iff calls).mp hvalid calls[t] (List.getElem_mem t.isLt)
    generalize calls[t] = e at hnd
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hnd
      have hset : (Finset.univ.filter fun v : V ↦ v ∈ s(x, y)) = {x, y} := by
        ext v; simp
      rw [← hcard_V, hset, card_pair hxy]
  rw [Finset.sum_congr rfl heach]
  simp [mul_comm]

/-- If `t` is the first call of `v₀` (`calls[t] = s(v₀, u)`), and `t` is also a mutual final call,
then only `v₀` and `u` ever learn `v₀`'s gossip, so `hearersCard calls v₀ ≤ 2`. -/
private lemma hearersCard_le_two_of_firstCall_isMutualFinalCall {calls : List (Sym2 V)}
    {v₀ : V} {t : Fin calls.length} (hfirst : IsFirstCallOf calls v₀ t)
    (hfinal : IsMutualFinalCall calls t) :
    hearersCard calls v₀ ≤ 2 := by
  rw [isFirstCallOf_iff] at hfirst
  rw [isMutualFinalCall_iff] at hfinal
  rcases Sym2.mem_iff_exists.mp hfirst.1 with ⟨u, he⟩
  have htake_succ : calls.take ((t : ℕ) + 1) = calls.take (t : ℕ) ++ [s(v₀, u)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem t.isLt, Option.toList_some]
    exact congrArg (fun x ↦ calls.take (t : ℕ) ++ [x]) he
  have hnot_pre : ∀ e ∈ calls.take (t : ℕ), v₀ ∉ e := by
    intro e he'
    rcases List.mem_iff_getElem.mp he' with ⟨i, hi, rfl⟩
    rw [List.getElem_take]
    have hi_lt : i < (t : ℕ) := by rw [List.length_take] at hi; omega
    exact hfirst.2 ⟨i, hi_lt.trans t.isLt⟩ hi_lt
  have hpref : ∀ w : V,
      v₀ ∈ gossipState (calls.take ((t : ℕ) + 1)) w ↔ w = v₀ ∨ w = u := by
    intro w
    rw [htake_succ, gossipState_concat, gossipStep_mk]
    split_ifs with hw
    · simp only [mem_union, mem_gossipState_iff_eq_of_forall_not_mem hnot_pre, true_or, hw]
    · rw [mem_gossipState_iff_eq_of_forall_not_mem hnot_pre]
      exact ⟨fun h ↦ False.elim (hw (Or.inl h)), fun h ↦ False.elim (hw h)⟩
  have hfin_v₀ : v₀ ∈ calls[t] ∧ ∀ s : Fin calls.length, t < s → v₀ ∉ calls[s] :=
    (isFinalCallOf_iff calls v₀ t).mp (hfinal v₀ (by rw [he]; simp))
  have hfin_u : u ∈ calls[t] ∧ ∀ s : Fin calls.length, t < s → u ∉ calls[s] :=
    (isFinalCallOf_iff calls u t).mp (hfinal u (by rw [he]; simp))
  have hnot_suf_v₀ : ∀ e ∈ calls.drop ((t : ℕ) + 1), v₀ ∉ e := by
    intro e he'
    rcases List.mem_iff_getElem.mp he' with ⟨i, hi, rfl⟩
    rw [List.getElem_drop]
    have hi_lt : (t : ℕ) + 1 + i < calls.length := by rw [List.length_drop] at hi; omega
    have hlt_i : t < ⟨(t : ℕ) + 1 + i, hi_lt⟩ := by change (t : ℕ) < (t : ℕ) + 1 + i; omega
    exact hfin_v₀.2 ⟨(t : ℕ) + 1 + i, hi_lt⟩ hlt_i
  have hnot_suf_u : ∀ e ∈ calls.drop ((t : ℕ) + 1), u ∉ e := by
    intro e he'
    rcases List.mem_iff_getElem.mp he' with ⟨i, hi, rfl⟩
    rw [List.getElem_drop]
    have hi_lt : (t : ℕ) + 1 + i < calls.length := by rw [List.length_drop] at hi; omega
    have hlt_i : t < ⟨(t : ℕ) + 1 + i, hi_lt⟩ := by change (t : ℕ) < (t : ℕ) + 1 + i; omega
    exact hfin_u.2 ⟨(t : ℕ) + 1 + i, hi_lt⟩ hlt_i
  have hsub : hearersOf calls v₀ ⊆ ({v₀, u} : Finset V) := by
    intro w hw
    rw [mem_hearersOf_iff, ← List.take_append_drop ((t : ℕ) + 1) calls,
      mem_gossipState_append_iff] at hw
    rcases hw with ⟨z, hz1, hz2⟩
    rcases (hpref z).mp hz1 with rfl | rfl
    · rw [mem_gossipState_iff_eq_of_forall_not_mem hnot_suf_v₀] at hz2
      simp [hz2]
    · rw [mem_gossipState_iff_eq_of_forall_not_mem hnot_suf_u] at hz2
      simp [hz2]
  rw [hearersCard_def]
  exact (card_le_card hsub).trans card_le_two

/-! ### Main Deduction for $m = 2n - 5$ Assuming $a_{v_0} \le n - 2$ (`main.tex:125-153`) -/

private theorem totalGossip_le_sq_sub_three_of_exists_hearersCard_le {n : ℕ}
    (hcard : Fintype.card V = n) (hn : 5 ≤ n) {calls : List (Sym2 V)}
    (hlen : calls.length = 2 * n - 5) (hvalid : IsValidCallSeq calls)
    (hno : ∀ v : V, ¬ HearsOwnGossip calls v) (v₀ : V) (hv₀ : hearersCard calls v₀ ≤ n - 2) :
    totalGossip calls ≤ n ^ 2 - 3 := by
  by_contra hgt
  have htot_ge : n ^ 2 - 2 ≤ totalGossip calls := by omega
  have ha_le : ∀ v : V, hearersCard calls v ≤ n := by
    intro v; rw [← hcard, hearersCard_def]; exact card_le_univ _
  have hb_le : ∀ v : V, knownCard calls v ≤ n := by
    intro v; rw [← hcard, knownCard_def]; exact card_le_univ _
  have hsum_a_split :
      totalGossip calls =
        hearersCard calls v₀ + ∑ v ∈ Finset.univ.erase v₀, hearersCard calls v := by
    rw [← sum_hearersCard_eq_totalGossip, ← Finset.add_sum_erase _ _ (mem_univ v₀)]
  have herase_card : (Finset.univ.erase v₀).card = n - 1 := by
    rw [card_erase_of_mem (mem_univ v₀), card_univ, hcard]
  have hsum_erase_le : ∑ v ∈ Finset.univ.erase v₀, hearersCard calls v ≤ (n - 1) * n := by
    calc ∑ v ∈ Finset.univ.erase v₀, hearersCard calls v
        ≤ ∑ _v ∈ Finset.univ.erase v₀, n := Finset.sum_le_sum fun v _ ↦ ha_le v
      _ = (n - 1) * n := by simp [herase_card]
  have hmax_sum : (n - 2) + (n - 1) * n = n ^ 2 - 2 := by
    have h1 : n ^ 2 = (n - 1 + 1) * n := by
      rw [sq]
      congr 1; omega
    rw [h1, Nat.add_mul, one_mul]
    omega
  have htot_eq : totalGossip calls = n ^ 2 - 2 := by omega
  have ha_v₀ : hearersCard calls v₀ = n - 2 := by omega
  have ha_ne : ∀ v : V, v ≠ v₀ → hearersCard calls v = n := by
    intro v hv_ne
    by_contra hne_n
    have hv_lt : hearersCard calls v ≤ n - 1 := by have := ha_le v; omega
    have hv_mem : v ∈ Finset.univ.erase v₀ := mem_erase.mpr ⟨hv_ne, mem_univ v⟩
    have hsplit2 :
        ∑ w ∈ Finset.univ.erase v₀, hearersCard calls w =
          hearersCard calls v + ∑ w ∈ (Finset.univ.erase v₀).erase v, hearersCard calls w :=
      (Finset.add_sum_erase _ _ hv_mem).symm
    have hrest_le :
        ∑ w ∈ (Finset.univ.erase v₀).erase v, hearersCard calls w ≤ (n - 2) * n := by
      calc ∑ w ∈ (Finset.univ.erase v₀).erase v, hearersCard calls w
          ≤ ∑ _w ∈ (Finset.univ.erase v₀).erase v, n := Finset.sum_le_sum fun w _ ↦ ha_le w
        _ = (n - 2) * n := by
          rw [Finset.sum_const, card_erase_of_mem hv_mem, herase_card, smul_eq_mul]
          congr 1
    have hmul : (n - 1) + (n - 2) * n + 1 = (n - 1) * n := by
      have : (n - 1) * n = (n - 2 + 1) * n := by congr 1; omega
      rw [this, Nat.add_mul, one_mul]; omega
    omega
  have hb_ge : ∀ v : V, n - 2 ≤ knownCard calls v := by
    intro v
    have hsplit_b :
        totalGossip calls =
          knownCard calls v + ∑ w ∈ Finset.univ.erase v, knownCard calls w := by
      rw [← sum_knownCard_eq_totalGossip, ← Finset.add_sum_erase _ _ (mem_univ v)]
    have hrest_b : ∑ w ∈ Finset.univ.erase v, knownCard calls w ≤ (n - 1) * n := by
      calc ∑ w ∈ Finset.univ.erase v, knownCard calls w
          ≤ ∑ _w ∈ Finset.univ.erase v, n := Finset.sum_le_sum fun w _ ↦ hb_le w
        _ = (n - 1) * n := by
          rw [Finset.sum_const, card_erase_of_mem (mem_univ v), card_univ, hcard, smul_eq_mul]
    omega
  have hex_call : ∀ v : V, ∃ t : Fin calls.length, v ∈ calls[t] := by
    intro v
    by_contra hnone
    push Not at hnone
    have hb1 := knownCard_eq_one_of_forall_not_mem hnone
    have := hb_ge v
    omega
  -- Step 3: Mutual first calls partition V \ {v₀}
  have hfirst_set :
      (Finset.univ.filter fun v : V ↦ ∃ t ∈ mutualFirstCalls calls, v ∈ calls[t]) =
        Finset.univ.erase v₀ := by
    ext v
    rw [mem_filter, mem_erase]
    simp only [mem_univ, true_and, and_true]
    constructor
    · rintro ⟨t, ht_mut, hvt⟩ rfl
      rw [mem_mutualFirstCalls_iff] at ht_mut
      rcases Sym2.mem_iff_exists.mp hvt with ⟨u, he⟩
      have hnd : ¬ calls[t].IsDiag :=
        (isValidCallSeq_iff calls).mp hvalid calls[t] (List.getElem_mem t.isLt)
      have huv₀ : u ≠ v := by
        rw [he, Sym2.mk_isDiag_iff] at hnd
        exact Ne.symm hnd
      have ha_eq := hearersCard_eq_of_isMutualFirstCall ht_mut he
      have ha_u := ha_ne u huv₀
      omega
    · intro hv_ne
      rcases exists_isFirstCallOf_of_exists_mem (hex_call v) with ⟨t, ht_first⟩
      have hmut : IsMutualFirstCall calls t :=
        isMutualFirstCall_of_hearersCard_eq_card hvalid hno
          ((ha_ne v hv_ne).trans hcard.symm) ht_first
      exact ⟨t, (mem_mutualFirstCalls_iff calls t).mpr hmut,
        ((isFirstCallOf_iff calls v t).mp ht_first).1⟩
  have hcard_mutFirst : 2 * (mutualFirstCalls calls).card = n - 1 := by
    rw [← card_filter_exists_mem_eq_two_mul_card hvalid (mutualFirstCalls_pairwise calls),
      hfirst_set, herase_card]
  -- Step 4: Mutual final calls and the unique non-mutual final vertex v_last
  let S_final : Finset V :=
    Finset.univ.filter fun v : V ↦ ∃ t ∈ mutualFinalCalls calls, v ∈ calls[t]
  let U_non : Finset V :=
    Finset.univ.filter fun v : V ↦ ¬ ∃ t ∈ mutualFinalCalls calls, v ∈ calls[t]
  have hS_final_card : S_final.card = 2 * (mutualFinalCalls calls).card :=
    card_filter_exists_mem_eq_two_mul_card hvalid (mutualFinalCalls_pairwise calls)
  have hSU_part : S_final.card + U_non.card = n := by
    have h := Finset.card_filter_add_card_filter_not
      (fun v : V ↦ ∃ t ∈ mutualFinalCalls calls, v ∈ calls[t]) (s := Finset.univ)
    rwa [card_univ, hcard] at h
  have hsum_def_b : ∑ v : V, (n - knownCard calls v) = 2 := by
    have hadd :
        (∑ v : V, (n - knownCard calls v)) + ∑ v : V, knownCard calls v = ∑ _v : V, n := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hb_le v)
    rw [sum_knownCard_eq_totalGossip, htot_eq, Finset.sum_const, card_univ, hcard,
      smul_eq_mul, ← sq] at hadd
    omega
  have hU_non_def_ge : ∀ v ∈ U_non, 1 ≤ n - knownCard calls v := by
    intro v hv
    rw [mem_filter] at hv
    have hne_n : knownCard calls v ≠ n := by
      intro hbn
      rcases exists_isFinalCallOf_of_exists_mem (hex_call v) with ⟨t, ht_fin⟩
      have hmut : IsMutualFinalCall calls t :=
        isMutualFinalCall_of_knownCard_eq_card hvalid hno (hbn.trans hcard.symm) ht_fin
      exact hv.2 ⟨t, (mem_mutualFinalCalls_iff calls t).mpr hmut,
        ((isFinalCallOf_iff calls v t).mp ht_fin).1⟩
    have := hb_le v
    omega
  have hU_non_card_le : U_non.card ≤ 2 := by
    calc U_non.card
        = ∑ _v ∈ U_non, 1 := by simp
      _ ≤ ∑ v ∈ U_non, (n - knownCard calls v) := Finset.sum_le_sum hU_non_def_ge
      _ ≤ ∑ v : V, (n - knownCard calls v) :=
        Finset.sum_le_sum_of_subset (subset_univ U_non)
      _ = 2 := hsum_def_b
  have hU_non_card_eq : U_non.card = 1 := by omega
  have hcard_mutFinal : 2 * (mutualFinalCalls calls).card = n - 1 := by omega
  rcases Finset.card_eq_one.mp hU_non_card_eq with ⟨v_last, hv_last_eq⟩
  have hv_last_mem : v_last ∈ U_non := by rw [hv_last_eq]; exact mem_singleton_self v_last
  have hnot_mutFinal_v_last : ∀ t ∈ mutualFinalCalls calls, v_last ∉ calls[t] := by
    have h := (mem_filter.mp hv_last_mem).2
    push Not at h
    exact h
  have hb_ne : ∀ v : V, v ≠ v_last → knownCard calls v = n := by
    intro v hv_ne
    have hv_not_U : v ∉ U_non := by rw [hv_last_eq, mem_singleton]; exact hv_ne
    have hv_in_S : v ∈ S_final := by
      simp only [U_non, S_final, mem_filter, mem_univ, true_and, not_not] at hv_not_U ⊢
      exact hv_not_U
    rw [mem_filter] at hv_in_S
    rcases hv_in_S.2 with ⟨t, ht_mut, hvt⟩
    rcases Sym2.mem_iff_exists.mp hvt with ⟨u, he⟩
    have hnd : ¬ calls[t].IsDiag :=
      (isValidCallSeq_iff calls).mp hvalid calls[t] (List.getElem_mem t.isLt)
    have huv : u ≠ v := by
      rw [he, Sym2.mk_isDiag_iff] at hnd
      exact Ne.symm hnd
    have hu_in_t : u ∈ calls[t] := by rw [he]; simp
    have hu_ne_last : u ≠ v_last := by
      intro h_eq; subst h_eq; exact hnot_mutFinal_v_last t ht_mut hu_in_t
    have hb_eq : knownCard calls v = knownCard calls u :=
      knownCard_eq_of_isMutualFinalCall ((mem_mutualFinalCalls_iff calls t).mp ht_mut) he
    by_contra hne_n
    have hv_def : 1 ≤ n - knownCard calls v := by have := hb_le v; omega
    have hu_def : 1 ≤ n - knownCard calls u := by omega
    have hlast_def : 1 ≤ n - knownCard calls v_last := hU_non_def_ge v_last hv_last_mem
    let T : Finset V := {v, u, v_last}
    have hvu : v ≠ u := huv.symm
    have hT_sum :
        ∑ w ∈ T, (n - knownCard calls w) =
          (n - knownCard calls v) + (n - knownCard calls u) + (n - knownCard calls v_last) := by
      have hnot1 : v ∉ ({u, v_last} : Finset V) := by simp [hvu, hv_ne]
      have hnot2 : u ∉ ({v_last} : Finset V) := by simp [hu_ne_last]
      dsimp [T]
      rw [sum_insert hnot1, sum_insert hnot2, sum_singleton, add_assoc]
    have hT_le : ∑ w ∈ T, (n - knownCard calls w) ≤ ∑ w : V, (n - knownCard calls w) :=
      Finset.sum_le_sum_of_subset (subset_univ T)
    omega
  have hb_v_last : knownCard calls v_last = n - 2 := by
    have hsplit :
        ∑ w : V, (n - knownCard calls w) =
          (n - knownCard calls v_last) +
            ∑ w ∈ Finset.univ.erase v_last, (n - knownCard calls w) :=
      (Finset.add_sum_erase _ _ (mem_univ v_last)).symm
    have hzero : ∑ w ∈ Finset.univ.erase v_last, (n - knownCard calls w) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      rw [hb_ne w (mem_erase.mp hw).1, Nat.sub_self]
    have := hb_le v_last
    omega
  -- Step 5: Disjointness of mutualFirstCalls and mutualFinalCalls, so |miscCalls| = n - 4
  have hdisj_mut : Disjoint (mutualFirstCalls calls) (mutualFinalCalls calls) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [mem_mutualFirstCalls_iff, isMutualFirstCall_iff] at ht1
    rw [mem_mutualFinalCalls_iff, isMutualFinalCall_iff] at ht2
    generalize he : calls[t] = e
    induction e using Sym2.ind with
    | _ x y =>
      have hcl : ∀ e' ∈ calls, (x ∈ e' ∨ y ∈ e') → ∀ z ∈ e', z = x ∨ z = y := by
        intro e' he' hxy z hz
        rcases List.mem_iff_getElem.mp he' with ⟨i, hi, rfl⟩
        let s : Fin calls.length := ⟨i, hi⟩
        have hst : s = t := by
          rcases hxy with hx | hy
          · have hfx := (isFirstCallOf_iff calls x t).mp (ht1 x (by rw [he]; simp))
            have hfinx := (isFinalCallOf_iff calls x t).mp (ht2 x (by rw [he]; simp))
            rcases lt_trichotomy s t with hlt | h_eq | hgt
            · exact False.elim (hfx.2 s hlt hx)
            · exact h_eq
            · exact False.elim (hfinx.2 s hgt hx)
          · have hfy := (isFirstCallOf_iff calls y t).mp (ht1 y (by rw [he]; simp))
            have hfiny := (isFinalCallOf_iff calls y t).mp (ht2 y (by rw [he]; simp))
            rcases lt_trichotomy s t with hlt | h_eq | hgt
            · exact False.elim (hfy.2 s hlt hy)
            · exact h_eq
            · exact False.elim (hfiny.2 s hgt hy)
        have hs_eq : calls[i] = calls[t] :=
          congrArg (fun idx : Fin calls.length ↦ calls[idx]) hst
        rw [hs_eq, he, Sym2.mem_iff] at hz
        exact hz
      have hsub_x : gossipState calls x ⊆ ({x, y} : Finset V) :=
        (gossipState_subset_pair_of_closed hcl).1
      have hbx_le : knownCard calls x ≤ 2 := by
        rw [knownCard_def]
        exact (card_le_card hsub_x).trans card_le_two
      have hbx_ge := hb_ge x
      omega
  have hcard_misc : (miscCalls calls).card = n - 4 := by
    rw [miscCalls_def]
    have hsub :
        mutualFirstCalls calls ∪ mutualFinalCalls calls ⊆
          (Finset.univ : Finset (Fin calls.length)) := subset_univ _
    rw [card_sdiff_of_subset hsub, card_univ, Fintype.card_fin,
      card_union_of_disjoint hdisj_mut]
    omega
  -- Step 6: Neither v₀ nor v_last is isolated by miscCalls, and conclude via Lemma 7 vs Lemma 4
  by_cases hno_iso : ∀ w : V, ∃ t ∈ miscCalls calls, w ∈ calls[t]
  · have hc_ge : ∀ v : V, 1 ≤ unrelatedCallsCard calls v :=
      one_le_unrelatedCallsCard_of_no_misc_isolated (by rw [hcard_misc, hcard]; omega) hno_iso
    have hsum_c : n ≤ ∑ v : V, unrelatedCallsCard calls v := by
      calc n = ∑ _v : V, 1 := by simp [hcard]
        _ ≤ ∑ v : V, unrelatedCallsCard calls v := Finset.sum_le_sum fun v _ ↦ hc_ge v
    have h2N := two_mul_totalGossip_add_sum_unrelated_le hvalid hno
    rw [htot_eq, hcard, hlen] at h2N
    have h2N' : 2 * (n ^ 2 - 2) + n ≤ n * (2 * n - 5 + 2) + 2 * (2 * n - 5) :=
      le_trans (Nat.add_le_add_left hsum_c _) h2N
    have hmul_expand : n * (2 * n - 5 + 2) = 2 * n ^ 2 - 3 * n := by
      have h1 : 2 * n - 5 + 2 = 2 * n - 3 := by omega
      rw [h1, Nat.mul_sub_left_distrib, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc,
        ← sq, Nat.mul_comm n 3]
    have h3n_le : 3 * n ≤ 2 * n ^ 2 := by
      rw [sq, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right n (by omega)
    rw [hmul_expand] at h2N'
    omega
  · push Not at hno_iso
    rcases hno_iso with ⟨v_i, hiso⟩
    have hvi_ne_v₀ : v_i ≠ v₀ := by
      intro h_eq
      subst h_eq
      rcases exists_isFirstCallOf_of_exists_mem (hex_call v_i) with ⟨t₁, ht₁⟩
      have hv_in_t₁ : v_i ∈ calls[t₁] := ((isFirstCallOf_iff calls v_i t₁).mp ht₁).1
      have ht₁_not_first : t₁ ∉ mutualFirstCalls calls := by
        intro hmut
        have hmem : v_i ∈ Finset.univ.filter fun v : V ↦
            ∃ t ∈ mutualFirstCalls calls, v ∈ calls[t] :=
          mem_filter.mpr ⟨mem_univ v_i, ⟨t₁, hmut, hv_in_t₁⟩⟩
        rw [hfirst_set] at hmem
        exact (mem_erase.mp hmem).1 rfl
      have ht₁_not_final : t₁ ∉ mutualFinalCalls calls := by
        intro hmut
        rw [mem_mutualFinalCalls_iff] at hmut
        have hle2 := hearersCard_le_two_of_firstCall_isMutualFinalCall ht₁ hmut
        omega
      have ht₁_misc : t₁ ∈ miscCalls calls := by
        rw [miscCalls_def, mem_sdiff, mem_union]
        exact ⟨mem_univ t₁, not_or.mpr ⟨ht₁_not_first, ht₁_not_final⟩⟩
      exact hiso t₁ ht₁_misc hv_in_t₁
    have hvi_ne_last : v_i ≠ v_last := by
      intro h_eq
      subst h_eq
      rcases exists_isFinalCallOf_of_exists_mem (hex_call v_i) with ⟨t₂, ht₂⟩
      have hv_in_t₂ : v_i ∈ calls[t₂] := ((isFinalCallOf_iff calls v_i t₂).mp ht₂).1
      have ht₂_not_final : t₂ ∉ mutualFinalCalls calls :=
        fun hmut ↦ hnot_mutFinal_v_last t₂ hmut hv_in_t₂
      have ht₂_not_first : t₂ ∉ mutualFirstCalls calls := by
        intro hmut
        rw [mem_mutualFirstCalls_iff] at hmut
        have hle2 := knownCard_le_two_of_finalCall_isMutualFirstCall ht₂ hmut
        omega
      have ht₂_misc : t₂ ∈ miscCalls calls := by
        rw [miscCalls_def, mem_sdiff, mem_union]
        exact ⟨mem_univ t₂, not_or.mpr ⟨ht₂_not_first, ht₂_not_final⟩⟩
      exact hiso t₂ ht₂_misc hv_in_t₂
    have ha_vi : hearersCard calls v_i = n := ha_ne v_i hvi_ne_v₀
    have hb_vi : knownCard calls v_i = n := hb_ne v_i hvi_ne_last
    have hd_vi : incidentCallsCard calls v_i ≤ 2 :=
      incidentCallsCard_le_two_of_misc_isolated hiso
    have hlem4 := hearersCard_add_knownCard_add_unrelated_le hvalid (hno v_i)
    rw [ha_vi, hb_vi, hlen] at hlem4
    omega

/-- **Section 2.5 Bound (`main.tex:123-153`)**: For $n \ge 5$ dons and a valid call schedule
`calls` of length $m = 2n - 5$ in which no don hears her own gossip, the total gossip knowledge
satisfies
$$\text{totalGossip calls} \le \text{optimalGossipCount } n\; (2n - 5) = n^2 - 3.$$ -/
theorem totalGossip_le_optimalGossipCount_of_eq_two_mul_sub_five {n : ℕ}
    (hcard : Fintype.card V = n) (hn : 5 ≤ n) {calls : List (Sym2 V)}
    (hlen : calls.length = 2 * n - 5) (hvalid : IsValidCallSeq calls)
    (hno : ∀ v : V, ¬ HearsOwnGossip calls v) :
    totalGossip calls ≤ optimalGossipCount n (2 * n - 5) := by
  rw [optimalGossipCount_two_mul_sub_five hn]
  rcases exists_hearersCard_le_or_knownCard_le_sub_two hcard hn hlen with
    ⟨v₀, hv₀⟩ | ⟨v₀, hv₀⟩
  · exact totalGossip_le_sq_sub_three_of_exists_hearersCard_le hcard hn hlen hvalid hno v₀ hv₀
  · have hlen_rev : calls.reverse.length = 2 * n - 5 := by
      rw [List.length_reverse, hlen]
    have hvalid_rev : IsValidCallSeq calls.reverse := by
      rw [isValidCallSeq_iff] at hvalid ⊢
      intro e he
      exact hvalid e (List.mem_reverse.mp he)
    have hno_rev : ∀ v : V, ¬ HearsOwnGossip calls.reverse v := by
      intro v
      rw [hearsOwnGossip_reverse_iff hvalid]
      exact hno v
    have hv₀_rev : hearersCard calls.reverse v₀ ≤ n - 2 := by
      rwa [hearersCard_reverse]
    rw [← totalGossip_reverse]
    exact totalGossip_le_sq_sub_three_of_exists_hearersCard_le hcard hn hlen_rev hvalid_rev
      hno_rev v₀ hv₀_rev

/-- **Exact summed identity for Section 2.5 (`main.tex:146-147`)**: For any valid call schedule
`calls` on a finite vertex set `V` of size $n$,
$$\sum_{v \in V} (d_v + (n - a_v) + (n - b_v)) = 2m + 2(n^2 - N).$$ -/
theorem section25_sum_identity {n : ℕ} (hcard : Fintype.card V = n) {calls : List (Sym2 V)}
    (hvalid : IsValidCallSeq calls) :
    (∑ v : V, (incidentCallsCard calls v + (n - hearersCard calls v) + (n - knownCard calls v))) =
      2 * calls.length + 2 * (n ^ 2 - totalGossip calls) := by
  have ha_sum : (∑ v : V, (n - hearersCard calls v)) = n ^ 2 - totalGossip calls := by
    have hadd : (∑ v : V, (n - hearersCard calls v)) + ∑ v : V, hearersCard calls v =
        ∑ _v : V, n := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦
        Nat.sub_add_cancel (hcard ▸ hearersCard_le_card calls v)
    rw [sum_hearersCard_eq_totalGossip, Finset.sum_const, card_univ, hcard, smul_eq_mul, ← sq]
      at hadd
    omega
  have hb_sum : (∑ v : V, (n - knownCard calls v)) = n ^ 2 - totalGossip calls := by
    have hadd : (∑ v : V, (n - knownCard calls v)) + ∑ v : V, knownCard calls v =
        ∑ _v : V, n := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦
        Nat.sub_add_cancel (hcard ▸ knownCard_le_card calls v)
    rw [sum_knownCard_eq_totalGossip, Finset.sum_const, card_univ, hcard, smul_eq_mul, ← sq]
      at hadd
    omega
  simp only [Finset.sum_add_distrib, sum_incidentCallsCard_eq_two_mul_length hvalid, ha_sum, hb_sum]
  omega

end Fintype

/-- **Counterexample witness for `main.tex:147` (`arXiv:2506.17804v1`)**: On $n = 5$ dons, the valid
no-self-gossip schedule `calls = [s(0, 1), s(1, 2), s(3, 4), s(2, 4), s(1, 3)]` of length
$m = 2n - 5 = 5$ has total gossip $N = 22 < 25$, so the actual sum
$\sum_v (d_v + (n - a_v) + (n - b_v)) = 2m + 2(n^2 - N) = 16$ differs from the printed expression
$2m + (n^2 - N) = 13$ in `main.tex:147`. See `README.md#formalization-notes`. -/
theorem section25_printed_sum_counterexample :
    ∃ calls : List (Sym2 (Fin 5)),
      calls.length = 2 * 5 - 5 ∧
        IsValidCallSeq calls ∧
        (∀ v : Fin 5, ¬ HearsOwnGossip calls v) ∧
        (∑ v : Fin 5,
            (incidentCallsCard calls v + (5 - hearersCard calls v) + (5 - knownCard calls v))) ≠
          2 * calls.length + (5 ^ 2 - totalGossip calls) := by
  let calls : List (Sym2 (Fin 5)) := [s(0, 1), s(1, 2), s(3, 4), s(2, 4), s(1, 3)]
  have hvalid : IsValidCallSeq calls := by
    simp [calls, isValidCallSeq_iff, Sym2.mk_isDiag_iff]
  have hno_self : ∀ v : Fin 5, ¬ HearsOwnGossip calls v := by
    intro v hself
    rw [hearsOwnGossip_iff_exists_split hvalid] at hself
    rcases hself with ⟨k, hk, x, hxv, h1, h2⟩
    have hk5 : k ≤ 5 := by simpa [calls] using hk
    have hcheck : ∀ (k : ℕ), k ≤ 5 → ∀ v x : Fin 5,
        x ≠ v → v ∈ gossipState (calls.take k) x → x ∉ gossipState (calls.drop k) v := by
      intro k hk
      rcases k with _ | _ | _ | _ | _ | _ | k
      · simp only [calls, List.take, List.drop, gossipState_def, List.foldl, gossipStep_mk]; decide
      · simp only [calls, List.take, List.drop, gossipState_def, List.foldl, gossipStep_mk]; decide
      · simp only [calls, List.take, List.drop, gossipState_def, List.foldl, gossipStep_mk]; decide
      · simp only [calls, List.take, List.drop, gossipState_def, List.foldl, gossipStep_mk]; decide
      · simp only [calls, List.take, List.drop, gossipState_def, List.foldl, gossipStep_mk]; decide
      · simp only [calls, List.take, List.drop, gossipState_def, List.foldl, gossipStep_mk]; decide
      · omega
    exact hcheck k hk5 v x hxv h1 h2
  refine ⟨calls, rfl, hvalid, hno_self, ?_⟩
  rw [section25_sum_identity (Fintype.card_fin 5) hvalid]
  have htot : totalGossip calls = 22 := by
    simp only [totalGossip_def, calls, gossipState_def, List.foldl, gossipStep_mk]
    decide
  rw [htot]
  simp [calls]

end Papers.arxiv_2506_17804
