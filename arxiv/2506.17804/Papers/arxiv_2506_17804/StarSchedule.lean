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

public import Papers.arxiv_2506_17804.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Section 2.1 — Star Call Sequence and Optimal Gossip Knowledge Formula

This module formalizes Section 2.1 of Kada K. Williams, *Greedy Gossiping* (`arXiv:2506.17804v1`),
constructing the $2n - 3$ star call sequence $\epsilon_1, \dots, \epsilon_{2n-3}$ on `Fin n` (dons
$2, 3, \dots, n$ call don $1$, then don $1$ calls dons $2, 3, \dots, n - 1$), evaluating its total
gossip knowledge $N$ in closed form across the entire range $0 \le m \le 2n - 3$, and establishing
Theorem 1 in the regime $0 \le m \le n - 1$.

## Main declarations

- `Papers.arxiv_2506_17804.firstPhaseCalls`, `Papers.arxiv_2506_17804.secondPhaseCalls`,
  `Papers.arxiv_2506_17804.starCallPool`, `Papers.arxiv_2506_17804.starCallSeq`: the canonical
  $2n - 3$ star call schedule and its $m$-call prefix (`main.tex:44-45, 57`).
- `Papers.arxiv_2506_17804.optimalGossipCount`: the piecewise formula for maximal total gossip
  knowledge $N$ after $m$ calls (`main.tex:60`).
- `Papers.arxiv_2506_17804.totalGossip_starCallSeq`: exact evaluation
  `totalGossip (starCallSeq n m) = optimalGossipCount n m` for $0 \le m \le 2n - 3$ (`main.tex:60`).
- `Papers.arxiv_2506_17804.secondPhaseCalls_printed_last_redundant`: witness showing the extra
  $(2n - 2)$-th call $\{v_1, v_n\}$ from `main.tex:57`'s $1 \le t \le n - 1$ range yields zero
  gossip gain after `starCallPool n`.
- `Papers.arxiv_2506_17804.totalGossip_le_starCallSeq_of_le_sub_one`: optimality of
  `starCallSeq n m` in the regime $0 \le m \le n - 1$ (`main.tex:73`).

## Source correspondence

- `main.tex`, Theorem 1 (lines 43--45), Section 2.1 (lines 53--62), and Section 2.2 (line 73).

## Formalization Notes

See `README.md#formalization-notes` (Item 4): in `main.tex:57` (`arXiv:2506.17804v1`), the
second phase is written as $\epsilon_{n-1+t} = \{v_1, v_{t+1}\}$ for $1 \le t \le n - 1$ ($2n - 2$
calls), whereas Theorem 1 (`main.tex:44-45`), the Abstract (`main.tex:32`), and `main.tex:60`
($1 \le m' \le n - 1$) use $n - 2$ second-phase calls (`secondPhaseCalls n`, $2n - 3$ calls total).
`secondPhaseCalls_printed_last_redundant` proves that the extra $t = n - 1$ call `{0, n - 1}`
after `starCallPool n` achieves zero gossip gain and leaves total gossip unchanged at $n^2$.
-/

public section

namespace Papers.arxiv_2506_17804

open Finset SimpleGraph

variable {V : Type*}

/-! ### Section 2.1 — Star Call Sequence and Optimal Gossip Knowledge Formula -/

section StarCallSequence

/-- First phase of the optimal star schedule on `Fin n`: dons $2, 3, \dots, n$ call don $1$
($n - 1$ calls $\{0, 1\}, \{0, 2\}, \dots, \{0, n - 1\}$; `main.tex:44-45, 57`). -/
def firstPhaseCalls (n : ℕ) : List (Sym2 (Fin n)) :=
  if h : 0 < n then
    ((List.finRange n).drop 1).map fun v ↦ s(⟨0, h⟩, v)
  else
    []

lemma firstPhaseCalls_def (n : ℕ) :
    firstPhaseCalls n =
      if h : 0 < n then
        ((List.finRange n).drop 1).map fun v ↦ s(⟨0, h⟩, v)
      else
        [] := by rfl

@[simp, grind =]
lemma length_firstPhaseCalls (n : ℕ) : (firstPhaseCalls n).length = n - 1 := by
  by_cases h : 0 < n
  · simp [firstPhaseCalls, h]
  · have hn : n = 0 := by omega
    subst hn
    simp [firstPhaseCalls]

/-- Second phase of the optimal star schedule on `Fin n`: don $1$ calls dons $2, 3, \dots, n - 1$
($n - 2$ calls $\{0, 1\}, \{0, 2\}, \dots, \{0, n - 2\}$; `main.tex:44-45, 57`). -/
def secondPhaseCalls (n : ℕ) : List (Sym2 (Fin n)) :=
  if h : 0 < n then
    (((List.finRange n).drop 1).dropLast).map fun v ↦ s(⟨0, h⟩, v)
  else
    []

lemma secondPhaseCalls_def (n : ℕ) :
    secondPhaseCalls n =
      if h : 0 < n then
        (((List.finRange n).drop 1).dropLast).map fun v ↦ s(⟨0, h⟩, v)
      else
        [] := by rfl

@[simp, grind =]
lemma length_secondPhaseCalls (n : ℕ) : (secondPhaseCalls n).length = n - 2 := by
  by_cases h : 0 < n
  · simp [secondPhaseCalls, h]
    omega
  · have hn : n = 0 := by omega
    subst hn
    simp [secondPhaseCalls]

/-- The full pool of $2n - 3$ calls in Theorem 1 (`main.tex:44-45`): dons $2, 3, \dots, n$ call
don $1$, then don $1$ calls dons $2, 3, \dots, n - 1$. -/
def starCallPool (n : ℕ) : List (Sym2 (Fin n)) :=
  firstPhaseCalls n ++ secondPhaseCalls n

lemma starCallPool_def (n : ℕ) :
    starCallPool n = firstPhaseCalls n ++ secondPhaseCalls n := by rfl

@[simp, grind =]
lemma length_starCallPool {n : ℕ} (hn : 2 ≤ n) :
    (starCallPool n).length = 2 * n - 3 := by
  simp only [starCallPool, List.length_append, length_firstPhaseCalls, length_secondPhaseCalls]
  omega

/-- The prefix of the first $m$ calls of the star call pool (`main.tex:44-45, 57-59`). -/
def starCallSeq (n m : ℕ) : List (Sym2 (Fin n)) :=
  (starCallPool n).take m

lemma starCallSeq_def (n m : ℕ) :
    starCallSeq n m = (starCallPool n).take m := by rfl

@[simp, grind =]
lemma starCallSeq_zero (n : ℕ) : starCallSeq n 0 = [] := by
  simp [starCallSeq]

@[simp, grind =]
lemma length_starCallSeq {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ 2 * n - 3) :
    (starCallSeq n m).length = m := by
  simp [starCallSeq, length_starCallPool hn, hm]

lemma isValidCallSeq_firstPhaseCalls (n : ℕ) :
    IsValidCallSeq (firstPhaseCalls n) := by
  by_cases h : 0 < n
  · simp only [firstPhaseCalls, h, ↓reduceDIte, isValidCallSeq_iff, List.mem_map]
    rintro e ⟨v, hv, rfl⟩
    rw [Sym2.mk_isDiag_iff]
    intro heq
    have hv_idx : v ∈ (List.finRange n).drop 1 := hv
    rw [List.mem_iff_getElem] at hv_idx
    rcases hv_idx with ⟨i, hi, hget⟩
    simp only [List.getElem_drop, List.getElem_finRange] at hget
    have hval : v.val = 1 + i := by
      rw [← hget]
      rfl
    have h0 : v.val = 0 := congrArg Fin.val heq.symm
    omega
  · simp [firstPhaseCalls, h]

lemma isValidCallSeq_secondPhaseCalls (n : ℕ) :
    IsValidCallSeq (secondPhaseCalls n) := by
  by_cases h : 0 < n
  · simp only [secondPhaseCalls, h, ↓reduceDIte, isValidCallSeq_iff, List.mem_map]
    rintro e ⟨v, hv, rfl⟩
    have hv' : v ∈ (List.finRange n).drop 1 := List.dropLast_subset _ hv
    have hmem : s(⟨0, h⟩, v) ∈ firstPhaseCalls n := by
      simp only [firstPhaseCalls, h, ↓reduceDIte, List.mem_map]
      exact ⟨v, hv', rfl⟩
    exact (isValidCallSeq_iff _).mp (isValidCallSeq_firstPhaseCalls n) s(⟨0, h⟩, v) hmem
  · simp [secondPhaseCalls, h]

lemma isValidCallSeq_starCallPool (n : ℕ) :
    IsValidCallSeq (starCallPool n) := by
  rw [starCallPool, isValidCallSeq_append_iff]
  exact ⟨isValidCallSeq_firstPhaseCalls n, isValidCallSeq_secondPhaseCalls n⟩

/-- The star call sequence `starCallSeq n m` consists of valid non-diagonal calls. -/
theorem isValidCallSeq_starCallSeq (n m : ℕ) :
    IsValidCallSeq (starCallSeq n m) :=
  (isValidCallSeq_starCallPool n).take m

/-- The piecewise formula for optimal total gossip knowledge $N$ after $m$ calls among $n$ dons
(`main.tex:60`):
$$N = \begin{cases} n + (2 + 3 + \dots + (m + 1)) & \text{if } 0 \le m \le n - 1 \\
n^2 - (1 + 2 + \dots + (m' - 1)) & \text{if } m = 2n - 2 - m',\; 1 \le m' \le n - 1.\end{cases}$$ -/
def optimalGossipCount (n m : ℕ) : ℕ :=
  if m ≤ n - 1 then
    n + ∑ t ∈ Finset.Icc 1 m, (t + 1)
  else
    n ^ 2 - ∑ j ∈ Finset.Ico 1 (2 * n - 2 - m), j

lemma optimalGossipCount_def (n m : ℕ) :
    optimalGossipCount n m =
      if m ≤ n - 1 then
        n + ∑ t ∈ Finset.Icc 1 m, (t + 1)
      else
        n ^ 2 - ∑ j ∈ Finset.Ico 1 (2 * n - 2 - m), j := by rfl

lemma optimalGossipCount_of_le_sub_one {n m : ℕ} (hm : m ≤ n - 1) :
    optimalGossipCount n m = n + ∑ t ∈ Finset.Icc 1 m, (t + 1) := by
  simp [optimalGossipCount, hm]

@[simp, grind =]
lemma optimalGossipCount_zero (n : ℕ) : optimalGossipCount n 0 = n := by
  simp [optimalGossipCount]

private lemma sum_Icc_add_one_add_sum_Ico_eq_sq (n : ℕ) (hn : 1 ≤ n) :
    (n + ∑ t ∈ Finset.Icc 1 (n - 1), (t + 1)) + ∑ j ∈ Finset.Ico 1 (n - 1), j = n ^ 2 := by
  have haux : ∀ m : ℕ,
      (m + 1 + ∑ t ∈ Finset.Icc 1 m, (t + 1)) + ∑ j ∈ Finset.Ico 1 m, j = (m + 1) ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rcases m with _ | m'
      · simp
      · rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top (by omega)]
        have hring : (m' + 1 + 1 + 1) ^ 2 = (m' + 1 + 1) ^ 2 + 2 * m' + 5 := by ring
        omega
  rcases n with _ | m
  · omega
  · simpa using haux m

/-- For $n - 1 \le m \le 2n - 3$ (so $m' = 2n - 2 - m$ satisfies $1 \le m' \le n - 1$),
`optimalGossipCount n m` equals $n^2 - \sum_{j=1}^{m'-1} j$ (`main.tex:60`). -/
theorem optimalGossipCount_of_ge_sub_one {n m : ℕ} (hm₁ : n - 1 ≤ m) :
    optimalGossipCount n m = n ^ 2 - ∑ j ∈ Finset.Ico 1 (2 * n - 2 - m), j := by
  by_cases hm₂ : m ≤ n - 1
  · have hm : m = n - 1 := le_antisymm hm₂ hm₁
    subst hm
    rcases n with _ | n'
    · simp [optimalGossipCount]
    · have hsub : 2 * (n' + 1) - 2 - (n' + 1 - 1) = n' + 1 - 1 := by omega
      rw [optimalGossipCount_of_le_sub_one (le_refl _), hsub]
      have hsq := sum_Icc_add_one_add_sum_Ico_eq_sq (n' + 1) (by omega)
      omega
  · simp [optimalGossipCount, hm₂]

private lemma firstPhaseCalls_getElem {n : ℕ} (hn : 0 < n) (t : ℕ) (ht : t < n - 1) :
    (firstPhaseCalls n)[t]'(by simp [ht]) = s(⟨0, hn⟩, ⟨t + 1, by omega⟩) := by
  simp [firstPhaseCalls, hn]

private lemma secondPhaseCalls_getElem {n : ℕ} (hn : 0 < n) (t : ℕ) (ht : t < n - 2) :
    (secondPhaseCalls n)[t]'(by simp [ht]) = s(⟨0, hn⟩, ⟨t + 1, by omega⟩) := by
  simp [secondPhaseCalls, hn]

private lemma gossipState_firstPhaseCalls_take {n m : ℕ} (hn : 0 < n) (hm : m ≤ n - 1)
    (v : Fin n) :
    gossipState ((firstPhaseCalls n).take m) v =
      if v.val = 0 then
        Finset.univ.filter fun u : Fin n ↦ u.val ≤ m
      else if v.val ≤ m then
        Finset.univ.filter fun u : Fin n ↦ u.val ≤ v.val
      else
        {v} := by
  induction m generalizing v with
  | zero =>
    ext u
    simp only [List.take_zero, gossipState_nil, Nat.le_zero]
    split_ifs with hv0
    · simp [Fin.ext_iff, hv0]
    · rfl
  | succ m ih =>
    have hm' : m ≤ n - 1 := by omega
    have hlt : m < (firstPhaseCalls n).length := by
      rw [length_firstPhaseCalls]
      omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      gossipState_concat, firstPhaseCalls_getElem hn m (by omega), gossipStep_mk]
    have h0_ne : (⟨0, hn⟩ : Fin n) ≠ ⟨m + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    have ih0 : gossipState ((firstPhaseCalls n).take m) ⟨0, hn⟩ =
        Finset.univ.filter fun u : Fin n ↦ u.val ≤ m := by
      simpa using ih hm' ⟨0, hn⟩
    have ihm1 : gossipState ((firstPhaseCalls n).take m) ⟨m + 1, by omega⟩ =
        {⟨m + 1, by omega⟩} := by
      have := ih hm' ⟨m + 1, by omega⟩
      simpa [Nat.succ_ne_zero] using this
    have hunion :
        (Finset.univ.filter fun u : Fin n ↦ u.val ≤ m) ∪ {⟨m + 1, by omega⟩} =
          Finset.univ.filter fun u : Fin n ↦ u.val ≤ m + 1 := by
      ext u
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      omega
    by_cases hv : v = ⟨0, hn⟩ ∨ v = ⟨m + 1, by omega⟩
    · simp only [hv, ↓reduceIte, ih0, ihm1, hunion]
      rcases hv with rfl | rfl
      · simp
      · simp
    · simp only [hv, ↓reduceIte, ih hm' v]
      simp only [not_or, Fin.ext_iff] at hv
      rcases hv with ⟨hv0, hvm1⟩
      simp only [hv0, ↓reduceIte]
      by_cases hle : v.val ≤ m
      · have hle' : v.val ≤ m + 1 := by omega
        simp [hle, hle']
      · have hle' : ¬ v.val ≤ m + 1 := by omega
        simp [hle, hle']

private lemma card_filter_val_le {n : ℕ} (k : ℕ) (hk : k < n) :
    (Finset.univ.filter fun u : Fin n ↦ u.val ≤ k).card = k + 1 := by
  have hbij : (Finset.univ.filter fun u : Fin n ↦ u.val ≤ k) =
      (Finset.range (k + 1)).attach.image
        (fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hk⟩) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, true_and, Subtype.exists,
      mem_range, Fin.ext_iff]
    exact ⟨fun h ↦ ⟨u.val, by omega, rfl⟩, fun ⟨a, ha, hEq⟩ ↦ by omega⟩
  rw [hbij, card_image_of_injective]
  · simp
  · intro a b hab
    ext
    exact congrArg Fin.val hab

private lemma totalGossip_firstPhaseCalls_take {n m : ℕ} (hn : 0 < n) (hm : m ≤ n - 1) :
    totalGossip ((firstPhaseCalls n).take m) = optimalGossipCount n m := by
  rw [optimalGossipCount_of_le_sub_one hm]
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hm' : m ≤ n - 1 := by omega
    have hlt : m < (firstPhaseCalls n).length := by
      rw [length_firstPhaseCalls]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      firstPhaseCalls_getElem hn m (by omega)]
    have hnd : ¬ (s((⟨0, hn⟩ : Fin n), ⟨m + 1, by omega⟩)).IsDiag := by
      simp [Sym2.mk_isDiag_iff, Fin.ext_iff]
    rw [totalGossip_append_singleton_eq _ hnd, ih hm', Finset.sum_Icc_succ_top (by omega)]
    have h0 : gossipState ((firstPhaseCalls n).take m) ⟨0, hn⟩ =
        Finset.univ.filter fun u : Fin n ↦ u.val ≤ m := by
      simpa using gossipState_firstPhaseCalls_take hn hm' ⟨0, hn⟩
    have hm1 : gossipState ((firstPhaseCalls n).take m) ⟨m + 1, by omega⟩ =
        {⟨m + 1, by omega⟩} := by
      have := gossipState_firstPhaseCalls_take hn hm' ⟨m + 1, by omega⟩
      simpa using this
    rw [stepGossipGain_mk, h0, hm1]
    have hs1 : ({(⟨m + 1, by omega⟩ : Fin n)} \
        (Finset.univ.filter fun u : Fin n ↦ u.val ≤ m)) = {⟨m + 1, by omega⟩} := by
      ext u
      simp only [mem_sdiff, mem_singleton, mem_filter, mem_univ, true_and, Fin.ext_iff]
      omega
    have hs2 : ((Finset.univ.filter fun u : Fin n ↦ u.val ≤ m) \
        {⟨m + 1, by omega⟩}) = Finset.univ.filter fun u : Fin n ↦ u.val ≤ m := by
      ext u
      simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      omega
    rw [hs1, hs2, card_singleton, card_filter_val_le m (by omega)]
    omega

private lemma gossipState_starCallPool_phase2 {n k : ℕ} (hn : 0 < n) (hk : k ≤ n - 2)
    (v : Fin n) :
    gossipState (firstPhaseCalls n ++ (secondPhaseCalls n).take k) v =
      if v.val ≤ k then
        Finset.univ
      else
        Finset.univ.filter fun u : Fin n ↦ u.val ≤ v.val := by
  induction k generalizing v with
  | zero =>
    simp only [List.take_zero, List.append_nil, Nat.le_zero]
    have h := gossipState_firstPhaseCalls_take hn (le_refl (n - 1)) v
    rw [List.take_of_length_le (by simp)] at h
    rw [h]
    by_cases hv0 : v.val = 0
    · simp only [hv0, ↓reduceIte]
      ext u
      simp only [mem_filter, mem_univ, true_and, iff_true]
      omega
    · have hle : v.val ≤ n - 1 := by omega
      simp [hv0, hle]
  | succ k ih =>
    have hk' : k ≤ n - 2 := by omega
    have hlt : k < (secondPhaseCalls n).length := by
      rw [length_secondPhaseCalls]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      ← List.append_assoc, gossipState_concat, secondPhaseCalls_getElem hn k (by omega),
      gossipStep_mk]
    have ih0 : gossipState (firstPhaseCalls n ++ (secondPhaseCalls n).take k) ⟨0, hn⟩ =
        Finset.univ := by
      simpa using ih hk' ⟨0, hn⟩
    by_cases hv : v = ⟨0, hn⟩ ∨ v = ⟨k + 1, by omega⟩
    · have huniv : Finset.univ ∪
          gossipState (firstPhaseCalls n ++ (secondPhaseCalls n).take k) ⟨k + 1, by omega⟩ =
          Finset.univ := by
        ext u; simp
      simp only [hv, ↓reduceIte, ih0, huniv]
      rcases hv with rfl | rfl <;> simp
    · simp only [hv, ↓reduceIte, ih hk' v]
      simp only [not_or, Fin.ext_iff] at hv
      have hiff : v.val ≤ k ↔ v.val ≤ k + 1 := by omega
      simp [hiff]

private lemma totalGossip_starCallPool_phase2 {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 2) :
    totalGossip (firstPhaseCalls n ++ (secondPhaseCalls n).take k) =
      optimalGossipCount n (n - 1 + k) := by
  have hn0 : 0 < n := by omega
  rw [optimalGossipCount_of_ge_sub_one (by omega)]
  induction k with
  | zero =>
    simp only [List.take_zero, List.append_nil]
    have h1 := totalGossip_firstPhaseCalls_take hn0 (le_refl (n - 1))
    rw [List.take_of_length_le (by simp)] at h1
    rw [h1, optimalGossipCount_of_ge_sub_one (le_refl _)]
    rfl
  | succ k ih =>
    have hk' : k ≤ n - 2 := by omega
    have hlt : k < (secondPhaseCalls n).length := by
      rw [length_secondPhaseCalls]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      ← List.append_assoc, secondPhaseCalls_getElem hn0 k (by omega)]
    have hnd : ¬ (s((⟨0, hn0⟩ : Fin n), ⟨k + 1, by omega⟩)).IsDiag := by
      simp [Sym2.mk_isDiag_iff, Fin.ext_iff]
    rw [totalGossip_append_singleton_eq _ hnd, ih hk']
    have h0 : gossipState (firstPhaseCalls n ++ (secondPhaseCalls n).take k) ⟨0, hn0⟩ =
        Finset.univ := by
      simpa using gossipState_starCallPool_phase2 hn0 hk' ⟨0, hn0⟩
    have hk1 : gossipState (firstPhaseCalls n ++ (secondPhaseCalls n).take k) ⟨k + 1, by omega⟩ =
        Finset.univ.filter fun u : Fin n ↦ u.val ≤ k + 1 := by
      have := gossipState_starCallPool_phase2 hn0 hk' ⟨k + 1, by omega⟩
      simpa using this
    rw [stepGossipGain_mk, h0, hk1]
    have hs1 : (Finset.univ.filter fun u : Fin n ↦ u.val ≤ k + 1) \ Finset.univ = ∅ := by
      ext u; simp
    have hcard_k1 : (Finset.univ.filter fun u : Fin n ↦ u.val ≤ k + 1).card = k + 2 :=
      card_filter_val_le (k + 1) (by omega)
    have hs2 : (Finset.univ \ (Finset.univ.filter fun u : Fin n ↦ u.val ≤ k + 1)).card =
        n - (k + 2) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard_k1]
    rw [hs1, card_empty, zero_add, hs2]
    have hsub1 : 2 * n - 2 - (n - 1 + k) = n - 1 - k := by omega
    have hsub2 : 2 * n - 2 - (n - 1 + (k + 1)) = n - 2 - k := by omega
    rw [hsub1, hsub2]
    have hsucc : n - 1 - k = (n - 2 - k) + 1 := by omega
    rw [hsucc, Finset.sum_Ico_succ_top (by omega)]
    have hbound : (∑ j ∈ Finset.Ico 1 (n - 2 - k), j) + (n - 2 - k) ≤ n ^ 2 := by
      have hsq := sum_Icc_add_one_add_sum_Ico_eq_sq n (by omega)
      have hsub_sum : ∑ j ∈ Finset.Ico 1 (n - 2 - k + 1), j ≤ ∑ j ∈ Finset.Ico 1 (n - 1), j :=
        Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))
      rw [Finset.sum_Ico_succ_top (by omega)] at hsub_sum
      omega
    omega

/-- **Section 2.1 Evaluation (`main.tex:57-61`)**: For all $n \ge 2$ and $0 \le m \le 2n - 3$,
the first $m$ calls of the star call sequence achieve total gossip knowledge
`optimalGossipCount n m`. -/
theorem totalGossip_starCallSeq {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ 2 * n - 3) :
    totalGossip (starCallSeq n m) = optimalGossipCount n m := by
  have hn0 : 0 < n := by omega
  by_cases hm₁ : m ≤ n - 1
  · have hlen1 : m ≤ (firstPhaseCalls n).length := by
      rw [length_firstPhaseCalls]
      exact hm₁
    have htake : starCallSeq n m = (firstPhaseCalls n).take m := by
      simp only [starCallSeq, starCallPool]
      exact List.take_append_of_le_length hlen1
    rw [htake]
    exact totalGossip_firstPhaseCalls_take hn0 hm₁
  · have hlen1 : (firstPhaseCalls n).length ≤ m := by
      rw [length_firstPhaseCalls]
      omega
    have htake : starCallSeq n m =
        firstPhaseCalls n ++ (secondPhaseCalls n).take (m - (n - 1)) := by
      simp only [starCallSeq, starCallPool]
      rw [List.take_append, List.take_of_length_le hlen1, length_firstPhaseCalls]
    have hm_eq : m = n - 1 + (m - (n - 1)) := by omega
    rw [htake, totalGossip_starCallPool_phase2 hn (by omega), ← hm_eq]

/-- **Formalization note witness for Section 2.1 (`main.tex:57`, `arXiv:2506.17804v1`)**:
In `main.tex:57`, the second phase is written as $\epsilon_{n-1+t} = \{v_1, v_{t+1}\}$ for
$1 \le t \le n - 1$ (giving $2n - 2$ calls), whereas Theorem 1 (`main.tex:44-45`), the Abstract
(`main.tex:32`), and `main.tex:60` ($1 \le m' \le n - 1$) use only the first $n - 2$ second-phase
calls (`secondPhaseCalls n`, $2n - 3$ calls total). For every $n \ge 2$, after `starCallPool n`
($2n - 3$ calls), every don already knows all $n$ gossips, so appending the extra $t = n - 1$ call
`{0, n - 1}` yields zero gossip gain (`stepGossipGain = 0`) and leaves total gossip unchanged at
$n^2$. See `README.md#formalization-notes` (Item 4). -/
theorem secondPhaseCalls_printed_last_redundant {n : ℕ} (hn : 2 ≤ n) :
    let e_extra : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨n - 1, by omega⟩)
    totalGossip (starCallPool n) = n ^ 2 ∧
      stepGossipGain (gossipState (starCallPool n)) e_extra = 0 ∧
      totalGossip (starCallPool n ++ [e_extra]) = n ^ 2 := by
  intro e_extra
  have hpool : starCallPool n = starCallSeq n (2 * n - 3) := by
    rw [starCallSeq_def, List.take_of_length_le (length_starCallPool hn).le]
  have hstate : ∀ v : Fin n, gossipState (starCallPool n) v = Finset.univ := by
    intro v
    have hph : starCallPool n = firstPhaseCalls n ++ (secondPhaseCalls n).take (n - 2) := by
      rw [starCallPool_def, List.take_of_length_le (length_secondPhaseCalls n).le]
    rw [hph, gossipState_starCallPool_phase2 (by omega) (le_refl _)]
    split_ifs with hv
    · rfl
    · ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
  have htot : totalGossip (starCallPool n) = n ^ 2 := by
    rw [hpool, totalGossip_starCallSeq hn (le_refl _), optimalGossipCount_of_ge_sub_one (by omega)]
    have hsub : 2 * n - 2 - (2 * n - 3) = 1 := by omega
    rw [hsub]
    simp
  have hgain : stepGossipGain (gossipState (starCallPool n)) e_extra = 0 := by
    simp only [e_extra, stepGossipGain_mk, hstate, Finset.sdiff_self, Finset.card_empty, add_zero]
  have hnd : ¬ e_extra.IsDiag := by
    simp only [e_extra, Sym2.mk_isDiag_iff, Fin.ext_iff]
    omega
  refine ⟨htot, hgain, ?_⟩
  rw [totalGossip_append_singleton_eq _ hnd, htot, hgain, add_zero]

/-- **Section 2.1 State Characterization (Phase 1, `main.tex:57`)**: For $0 < n$ and
$0 \le m \le n - 1$, after `starCallSeq n m`, vertex $0$ knows $\{0, \dots, m\}$, each vertex
$1 \le v \le m$ knows $\{0, \dots, v\}$, and each vertex $v > m$ knows $\{v\}$. -/
theorem gossipState_starCallSeq_of_le_sub_one {n m : ℕ} (hn : 0 < n) (hm : m ≤ n - 1)
    (v : Fin n) :
    gossipState (starCallSeq n m) v =
      if v.val = 0 then
        Finset.univ.filter fun u : Fin n ↦ u.val ≤ m
      else if v.val ≤ m then
        Finset.univ.filter fun u : Fin n ↦ u.val ≤ v.val
      else
        {v} := by
  have hlen1 : m ≤ (firstPhaseCalls n).length := by
    rw [length_firstPhaseCalls]
    exact hm
  have htake : starCallSeq n m = (firstPhaseCalls n).take m := by
    simp only [starCallSeq, starCallPool]
    exact List.take_append_of_le_length hlen1
  rw [htake]
  exact gossipState_firstPhaseCalls_take hn hm v

/-- **Section 2.1 State Characterization (Phase 2, `main.tex:57`)**: For $2 \le n$ and
$n - 1 \le m \le 2n - 3$, after `starCallSeq n m` (with $k = m - (n - 1)$), every vertex with
`v.val ≤ k` knows all $n$ gossips (`Finset.univ`), and every vertex with `v.val > k` knows
$\{u \mid u \le v\}$. -/
theorem gossipState_starCallSeq_of_ge_sub_one {n m : ℕ} (hn : 2 ≤ n) (hm₁ : n - 1 ≤ m)
    (hm₂ : m ≤ 2 * n - 3) (v : Fin n) :
    gossipState (starCallSeq n m) v =
      if v.val ≤ m - (n - 1) then
        Finset.univ
      else
        Finset.univ.filter fun u : Fin n ↦ u.val ≤ v.val := by
  have hlen1 : (firstPhaseCalls n).length ≤ m := by
    rw [length_firstPhaseCalls]
    exact hm₁
  have htake : starCallSeq n m =
      firstPhaseCalls n ++ (secondPhaseCalls n).take (m - (n - 1)) := by
    simp only [starCallSeq, starCallPool]
    rw [List.take_append, List.take_of_length_le hlen1, length_firstPhaseCalls]
  rw [htake]
  exact gossipState_starCallPool_phase2 (by omega) (by omega) v

/-- **Theorem 1 in the Case $0 \le m \le n - 1$ (`main.tex:63-74`)**: For $0 \le m \le n - 1$,
every schedule `calls` of $m$ calls on a vertex set `V` of size $n$ has total gossip knowledge at
most that of `starCallSeq n m` (`optimalGossipCount n m`). -/
theorem totalGossip_le_starCallSeq_of_le_sub_one [Fintype V] [DecidableEq V] {n m : ℕ}
    (hn : 2 ≤ n) (hcard : Fintype.card V = n) (hm : m ≤ n - 1) (calls : List (Sym2 V))
    (hlen : calls.length = m) :
    totalGossip calls ≤ totalGossip (starCallSeq n m) := by
  rw [totalGossip_starCallSeq hn (by omega), optimalGossipCount_of_le_sub_one hm,
    ← hcard, ← hlen]
  exact totalGossip_le_add_sum_Icc calls

end StarCallSequence

end Papers.arxiv_2506_17804
