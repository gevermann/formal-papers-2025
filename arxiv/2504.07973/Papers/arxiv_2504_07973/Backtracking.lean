module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel A. N. Vargas, "Dynamical structure of AGM over finite fields with order congruent to
5 mod 8", arXiv:2504.07973 (submission-with-bbl.tex, 2025-03-25),
https://arxiv.org/abs/2504.07973. Original paper copyright (c) 2025 Daniel A. N. Vargas, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2504_07973/README.md. -/

public import Papers.arxiv_2504_07973.Counts

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# AGM Backtracking Criteria, Stabilization, and Quarter Overlap for $q \equiv 5 \bmod 8$

This module formalizes Section 4 and Proposition `\label{cycle fractions}`
of Vargas (arXiv:2504.07973), together with parts (1)–(4) of Theorem
`\label{5mod8backtrackingresults}` under standard Lean axioms:

1. **Node reversal and one-step backtracking**:
   `AGM.swapNode` swapping `(a, b) ↦ (b, a)`, `AGM.mem_backSet_one_iff`
   ($u \in S_K^{\mathrm{back}_1} \iff a^2 - b^2 \in K^2$), `AGM.adj_parent_iff_eq_or_eq_swap`
   (a node with parent `v` has exactly two distinct parents `v` and `swapNode v`), and
   `AGM.four_mul_sub_sq_eq_sub_sq_of_adj` ($4(a_n^2 - b_n^2) = (a_{n-1} - b_{n-1})^2$).
2. **Parental backtrackability and twice-backtrackability**:
   `AGM.swapNode_mem_backSet_one_iff`, `AGM.parents_mem_backSet_one_iff` (when $-1 \in K^2$, both
   parents lie in $S_K^{\mathrm{back}_1}$ or neither does), and `AGM.mem_backSet_two_iff`
   ($u \in S_K^{\mathrm{back}_2} \iff a^2(a^2 - b^2)$ is a fourth power).
3. **Unique continuation and stabilization for $q \equiv 5 \bmod 8$**:
   `AGM.not_both_parents_mem_backSet_two`,
   `AGM.existsUnique_parent_mem_backSet_two_of_mod_eight_eq_five`,
   `AGM.backInfSet_eq_backSet_two_of_mod_eight_eq_five`,
   `AGM.backInfSet_eq_isFourthPower_of_mod_eight_eq_five`,
   `AGM.existsUnique_adj_backInfGraph_of_mod_eight_eq_five`,
   `AGM.inDegree_backInfGraph_eq_one_of_mod_eight_eq_five`, and
   `AGM.kBackInfSet_eq_isFourthPower_of_mod_eight_eq_five`.
4. **Quarter overlap, count equality, and cycle fraction**:
   `AGM.four_mul_card_cycSet_eq_card_advInfSet_of_mod_eight_eq_five`,
   `AGM.four_mul_card_cycSet_eq_card_backInfSet_of_mod_eight_eq_five`,
   `AGM.card_advInfSet_eq_card_backInfSet_of_mod_eight_eq_five`,
   `AGM.card_cycSet_eq_card_advInfSet_div_four_of_mod_eight_eq_five`, and the ratio counterparts
   `AGM.four_mul_card_kCycSet_eq_card_kAdvInfSet_of_mod_eight_eq_five`,
   `AGM.four_mul_card_kCycSet_eq_card_kBackInfSet_of_mod_eight_eq_five`, and
   `AGM.card_kAdvInfSet_eq_card_kBackInfSet_of_mod_eight_eq_five`.

## Source correspondence

- Compiled TeX source (`submission-with-bbl.tex`):
  - Section 1 Proposition `\label{cycle fractions}` (lines 338–341) & Section 7.5 (lines 815–818):
    `AGM.card_cycSet_eq_card_advInfSet_div_four_of_mod_eight_eq_five`.
  - Section 1 Theorem `\label{5mod8backtrackingresults}` (1)–(4) (lines 285–293) & Section 7.3
    (lines 805–808): `AGM.backInfSet_eq_backSet_two_of_mod_eight_eq_five`,
    `AGM.backInfSet_eq_isFourthPower_of_mod_eight_eq_five`,
    `AGM.card_backInfSet_of_mod_eight_eq_five`, `AGM.backInfSet_eq_empty_iff`,
    `AGM.inDegree_backInfGraph_eq_one_of_mod_eight_eq_five`.
  - Section 4 Lemma `\label{backtracking once}` & Remarks (lines 533–549):
    `AGM.swapNode`, `AGM.mem_backSet_one_iff`, `AGM.adj_parent_iff_eq_or_eq_swap`,
    `AGM.four_mul_sub_sq_eq_sub_sq_of_adj`.
  - Section 4 Corollary `\label{parental backtrackability}` (lines 552–558):
    `AGM.swapNode_mem_backSet_one_iff`, `AGM.parents_mem_backSet_one_iff`.
  - Section 4 Lemma `\label{backtracking twice}` (lines 561–571): `AGM.mem_backSet_two_iff`.
  - Section 4 Lemma `\label{backtrackability extension}` & Remark `\label{unique backtracking}`
    (lines 574–589): `AGM.not_both_parents_mem_backSet_two`,
    `AGM.existsUnique_parent_mem_backSet_two_of_mod_eight_eq_five`.
  - Section 4 Corollary `\label{backtracking twice to infinite}` & Remark
    `\label{lambda backtracking criteria}` (lines 592–605):
    `AGM.backInfSet_eq_backSet_two_of_mod_eight_eq_five`,
    `AGM.backInfSet_eq_isFourthPower_of_mod_eight_eq_five`,
    `AGM.kBackInfSet_eq_isFourthPower_of_mod_eight_eq_five`.
  - Section 4 Theorem `\label{quarter overlap}`, Corollary
    `\label{advance backtrack count equality}`, and Remark
    `\label{lambda advance backtrack count equality}` (lines 610–631):
    `AGM.four_mul_card_cycSet_eq_card_advInfSet_of_mod_eight_eq_five`,
    `AGM.four_mul_card_cycSet_eq_card_backInfSet_of_mod_eight_eq_five`,
    `AGM.card_advInfSet_eq_card_backInfSet_of_mod_eight_eq_five`,
    `AGM.four_mul_card_kCycSet_eq_card_kAdvInfSet_of_mod_eight_eq_five`,
    `AGM.four_mul_card_kCycSet_eq_card_kBackInfSet_of_mod_eight_eq_five`,
    `AGM.card_kAdvInfSet_eq_card_kBackInfSet_of_mod_eight_eq_five`.

## Formalization Notes

None in the statements of Section 4 or Proposition `\ref{cycle fractions}`. (In the proof of Lemma
`\ref{backtracking twice}` on line 570, the text writes "the two square roots of $a_n^2 - b_n^2$
are $\pm \frac{a_{n-1}^2 - b_{n-1}^2}{4}$", meaning the two square roots of
$a_n^2(a_n^2 - b_n^2)$; `AGM.mem_backSet_two_iff` directly uses the exact identity
$16 a_n^2(a_n^2 - b_n^2) = (a_{n-1}^2 - b_{n-1}^2)^2$.)
-/

@[expose] public section

namespace Papers.arxiv_2504_07973

open Finset Function

namespace AGM

/-! ### Node Reversal and One-Step Backtracking -/

section ReversalAndOneStep

variable {K : Type*} [Field K]

/-- Reversal `(a, b) ↦ (b, a)` of a nontrivial AGM node in `nodeSet K`. -/
def swapNode (u : nodeSet K) : nodeSet K :=
  ⟨(u.1.2, u.1.1), by
    have hu := (mem_nodeSet_iff u.1).mp u.2
    exact ⟨hu.2.1, hu.1, fun h ↦ hu.2.2.1 (by linear_combination h),
      fun h ↦ hu.2.2.2 (by linear_combination -h)⟩⟩

@[simp]
theorem swapNode_fst (u : nodeSet K) : (swapNode u).1.1 = u.1.2 := rfl

@[simp]
theorem swapNode_snd (u : nodeSet K) : (swapNode u).1.2 = u.1.1 := rfl

@[simp]
theorem swapNode_swapNode (u : nodeSet K) : swapNode (swapNode u) = u := by
  ext <;> rfl

/-- Any nontrivial AGM node `(a, b)` is distinct from its reversal `(b, a)`. -/
theorem swapNode_ne_self (u : nodeSet K) : swapNode u ≠ u := by
  intro h
  have h1 : u.1.2 = u.1.1 := congrArg (fun x : nodeSet K ↦ x.1.1) h
  exact ((mem_nodeSet_iff u.1).mp u.2).2.2.2 (by linear_combination -h1)

/-- Reversing a parent preserves AGM adjacency: `(b, a) ↦ u` iff `(a, b) ↦ u`. -/
theorem adj_swapNode_iff (u v : nodeSet K) :
    (graph K).Adj (swapNode u) v ↔ (graph K).Adj u v := by
  rw [graph_adj, step_iff, graph_adj, step_iff]
  simp only [swapNode_fst, swapNode_snd]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Second part of Lemma `\label{backtracking once}`: if `v` is a parent of `u` in `graph K`,
then the parents of `u` are precisely `v` and its reversal `swapNode v`. -/
theorem adj_parent_iff_eq_or_eq_swap {u v w : nodeSet K} (hvu : (graph K).Adj v u) :
    (graph K).Adj w u ↔ w = v ∨ w = swapNode v := by
  rw [graph_adj, step_iff] at hvu
  rw [graph_adj, step_iff]
  constructor
  · rintro ⟨hw1, hw2⟩
    have hquad : (w.1.1 - v.1.1) * (w.1.1 - v.1.2) = 0 := by
      linear_combination w.1.1 * (hvu.1 - hw1) + (hw2 - hvu.2)
    rcases mul_eq_zero.mp hquad with hx1 | hx2
    · left
      have hx : w.1.1 = v.1.1 := sub_eq_zero.mp hx1
      have hy : w.1.2 = v.1.2 := by linear_combination hvu.1 - hw1 - hx
      exact Subtype.ext (Prod.ext hx hy)
    · right
      have hx : w.1.1 = v.1.2 := sub_eq_zero.mp hx2
      have hy : w.1.2 = v.1.1 := by linear_combination hvu.1 - hw1 - hx
      exact Subtype.ext (Prod.ext hx hy)
  · rintro (rfl | rfl)
    · exact hvu
    · exact (adj_swapNode_iff v u).mpr hvu

/-- Remark after Lemma `\label{backtracking once}`: if `v` is a parent of `u`, then
`4 * (u.1.1 ^ 2 - u.1.2 ^ 2) = (v.1.1 - v.1.2) ^ 2`. -/
theorem four_mul_sub_sq_eq_sub_sq_of_adj {v u : nodeSet K} (hvu : (graph K).Adj v u) :
    4 * (u.1.1 ^ 2 - u.1.2 ^ 2) = (v.1.1 - v.1.2) ^ 2 := by
  rw [graph_adj, step_iff] at hvu
  linear_combination (2 * u.1.1 + v.1.1 + v.1.2) * hvu.1 - 4 * hvu.2

private lemma sixteen_mul_sq_mul_sub_sq_of_adj {v u : nodeSet K} (hvu : (graph K).Adj v u) :
    16 * (u.1.1 ^ 2 * (u.1.1 ^ 2 - u.1.2 ^ 2)) = (v.1.1 ^ 2 - v.1.2 ^ 2) ^ 2 := by
  have h4diff := four_mul_sub_sq_eq_sub_sq_of_adj hvu
  rw [graph_adj, step_iff] at hvu
  calc
    16 * (u.1.1 ^ 2 * (u.1.1 ^ 2 - u.1.2 ^ 2))
      = (2 * u.1.1) ^ 2 * (4 * (u.1.1 ^ 2 - u.1.2 ^ 2)) := by ring
    _ = (v.1.1 + v.1.2) ^ 2 * (v.1.1 - v.1.2) ^ 2 := by rw [hvu.1, h4diff]
    _ = (v.1.1 ^ 2 - v.1.2 ^ 2) ^ 2 := by ring

private lemma parent_fourthPower_product {u v₁ v₂ : nodeSet K}
    (hv₁u : (graph K).Adj v₁ u) (hswap : v₂ = swapNode v₁) {d : K}
    (hd : d ^ 2 = v₁.1.1 ^ 2 - v₁.1.2 ^ 2) :
    (v₁.1.1 ^ 2 * (v₁.1.1 ^ 2 - v₁.1.2 ^ 2)) * (v₂.1.1 ^ 2 * (v₂.1.1 ^ 2 - v₂.1.2 ^ 2)) =
      (-1 : K) * (u.1.2 * d) ^ 4 := by
  rw [graph_adj, step_iff] at hv₁u
  rw [hswap, swapNode_fst, swapNode_snd]
  calc
    (v₁.1.1 ^ 2 * (v₁.1.1 ^ 2 - v₁.1.2 ^ 2)) * (v₁.1.2 ^ 2 * (v₁.1.2 ^ 2 - v₁.1.1 ^ 2))
      = -(v₁.1.1 * v₁.1.2) ^ 2 * (v₁.1.1 ^ 2 - v₁.1.2 ^ 2) ^ 2 := by ring
    _ = -(u.1.2 ^ 2) ^ 2 * (d ^ 2) ^ 2 := by rw [← hv₁u.2, ← hd]
    _ = (-1 : K) * (u.1.2 * d) ^ 4 := by ring

end ReversalAndOneStep

/-! ### Backtracking Criteria over Fields with $2 \ne 0$ -/

section GeneralField

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- **Lemma `\label{backtracking once}` (first part)**: over any field `K` with `2 ≠ 0`, a
nontrivial node `(a, b)` can be backtracked at least once iff `a ^ 2 - b ^ 2` is a square. -/
theorem mem_backSet_one_iff (u : nodeSet K) :
    u ∈ backSet K 1 ↔ IsSquare (u.1.1 ^ 2 - u.1.2 ^ 2) := by
  rw [mem_backSet_succ_iff]
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  constructor
  · rintro ⟨v, _, hvu⟩
    have h4diff := four_mul_sub_sq_eq_sub_sq_of_adj hvu
    refine ⟨(v.1.1 - v.1.2) / 2, ?_⟩
    calc
      u.1.1 ^ 2 - u.1.2 ^ 2 = (4 * (u.1.1 ^ 2 - u.1.2 ^ 2)) / 4 :=
        (mul_div_cancel_left₀ _ h4).symm
      _ = (v.1.1 - v.1.2) ^ 2 / 4 := by rw [h4diff]
      _ = ((v.1.1 - v.1.2) / 2) * ((v.1.1 - v.1.2) / 2) := by
        rw [← pow_two, div_pow, show (2 : K) ^ 2 = 4 by norm_num]
  · rintro ⟨d, hd⟩
    have hstep : Step K (u.1.1 + d, u.1.1 - d) u.1 :=
      ⟨by ring, by linear_combination -hd⟩
    have hv_mem : (u.1.1 + d, u.1.1 - d) ∈ nodeSet K :=
      (nontrivial_of_step_iff hstep).mpr u.2
    exact ⟨⟨(u.1.1 + d, u.1.1 - d), hv_mem⟩, trivial, hstep⟩

/-- **Corollary `\label{parental backtrackability}` (reversal form)**: if `-1` is a square in `K`,
then `swapNode v ∈ S_K^{\mathrm{back}_1}` iff `v ∈ S_K^{\mathrm{back}_1}`. -/
theorem swapNode_mem_backSet_one_iff (hneg1 : IsSquare (-1 : K)) (v : nodeSet K) :
    swapNode v ∈ backSet K 1 ↔ v ∈ backSet K 1 := by
  rw [mem_backSet_one_iff, mem_backSet_one_iff, swapNode_fst, swapNode_snd]
  constructor
  · intro h
    rw [show v.1.1 ^ 2 - v.1.2 ^ 2 = (-1 : K) * (v.1.2 ^ 2 - v.1.1 ^ 2) by ring]
    exact hneg1.mul h
  · intro h
    rw [show v.1.2 ^ 2 - v.1.1 ^ 2 = (-1 : K) * (v.1.1 ^ 2 - v.1.2 ^ 2) by ring]
    exact hneg1.mul h

/-- **Corollary `\label{parental backtrackability}`**: if `-1` is a square in `K` and `v₁`, `v₂`
are parents of `u`, then `v₁ ∈ S_K^{\mathrm{back}_1}` iff `v₂ ∈ S_K^{\mathrm{back}_1}`. -/
theorem parents_mem_backSet_one_iff (hneg1 : IsSquare (-1 : K)) {u v₁ v₂ : nodeSet K}
    (hv₁ : (graph K).Adj v₁ u) (hv₂ : (graph K).Adj v₂ u) :
    v₁ ∈ backSet K 1 ↔ v₂ ∈ backSet K 1 := by
  rcases (adj_parent_iff_eq_or_eq_swap hv₁).mp hv₂ with rfl | rfl
  · exact Iff.rfl
  · exact (swapNode_mem_backSet_one_iff hneg1 v₁).symm

private lemma isFourthPower_of_mem_backSet_two {u : nodeSet K} (hu : u ∈ backSet K 2) :
    IsFourthPower (u.1.1 ^ 2 * (u.1.1 ^ 2 - u.1.2 ^ 2)) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h16 : (16 : K) ≠ 0 := by rw [show (16 : K) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2
  obtain ⟨v, hv1, hvu⟩ := (mem_backSet_succ_iff 1 u).mp hu
  obtain ⟨d, hd⟩ := (mem_backSet_one_iff v).mp hv1
  have h16eq := sixteen_mul_sq_mul_sub_sq_of_adj hvu
  refine ⟨d / 2, ?_⟩
  apply mul_left_cancel₀ h16
  calc
    16 * (d / 2) ^ 4 = (2 * (d / 2)) ^ 4 := by ring
    _ = d ^ 4 := by rw [mul_div_cancel₀ _ h2]
    _ = (d * d) ^ 2 := by ring
    _ = (v.1.1 ^ 2 - v.1.2 ^ 2) ^ 2 := by rw [← hd]
    _ = 16 * (u.1.1 ^ 2 * (u.1.1 ^ 2 - u.1.2 ^ 2)) := h16eq.symm

/-- **Lemma `\label{backtracking twice}`**: over any field `K` with `2 ≠ 0` and `-1 ∈ K^2`,
`(a, b) ∈ S_K` is at least twice backtrackable iff `a ^ 2 * (a ^ 2 - b ^ 2)` is a fourth power. -/
theorem mem_backSet_two_iff (hneg1 : IsSquare (-1 : K)) (u : nodeSet K) :
    u ∈ backSet K 2 ↔ IsFourthPower (u.1.1 ^ 2 * (u.1.1 ^ 2 - u.1.2 ^ 2)) := by
  refine ⟨isFourthPower_of_mem_backSet_two, ?_⟩
  rintro ⟨d, hd⟩
  have ha0 : u.1.1 ≠ 0 := ((mem_nodeSet_iff u.1).mp u.2).1
  have ha2 : u.1.1 ^ 2 ≠ 0 := pow_ne_zero 2 ha0
  have hu1 : u ∈ backSet K 1 := by
    rw [mem_backSet_one_iff]
    refine ⟨d ^ 2 / u.1.1, ?_⟩
    calc
      u.1.1 ^ 2 - u.1.2 ^ 2 = (u.1.1 ^ 2 * (u.1.1 ^ 2 - u.1.2 ^ 2)) / u.1.1 ^ 2 :=
        (mul_div_cancel_left₀ _ ha2).symm
      _ = d ^ 4 / u.1.1 ^ 2 := by rw [hd]
      _ = (d ^ 2 / u.1.1) * (d ^ 2 / u.1.1) := by ring
  obtain ⟨v, -, hvu⟩ := (mem_backSet_succ_iff 0 u).mp hu1
  have h16eq := sixteen_mul_sq_mul_sub_sq_of_adj hvu
  have hsq : (v.1.1 ^ 2 - v.1.2 ^ 2) ^ 2 = (4 * d ^ 2) ^ 2 := by
    calc
      (v.1.1 ^ 2 - v.1.2 ^ 2) ^ 2 = 16 * (u.1.1 ^ 2 * (u.1.1 ^ 2 - u.1.2 ^ 2)) := h16eq.symm
      _ = 16 * d ^ 4 := by rw [hd]
      _ = (4 * d ^ 2) ^ 2 := by ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · have hv1 : v ∈ backSet K 1 :=
      (mem_backSet_one_iff v).mpr ⟨2 * d, by linear_combination hpos⟩
    exact ⟨v, hv1, hvu⟩
  · have hv1 : v ∈ backSet K 1 := by
      rw [mem_backSet_one_iff]
      rw [show v.1.1 ^ 2 - v.1.2 ^ 2 = (-1 : K) * ((2 * d) * (2 * d)) by linear_combination hneg]
      exact hneg1.mul ⟨2 * d, rfl⟩
    exact ⟨v, hv1, hvu⟩

/-- **Remark `\label{unique backtracking}`**: over any field `K` with `2 ≠ 0` in which `-1` is
not a fourth power, no node has two distinct parents in `S_K^{\mathrm{back}_2}`. -/
theorem not_both_parents_mem_backSet_two (hneg1_n4 : ¬ IsFourthPower (-1 : K))
    {u v₁ v₂ : nodeSet K} (hv₁u : (graph K).Adj v₁ u) (hv₂u : (graph K).Adj v₂ u)
    (hv₁ : v₁ ∈ backSet K 2) (hv₂ : v₂ ∈ backSet K 2) : v₁ = v₂ := by
  by_contra hne
  rcases (adj_parent_iff_eq_or_eq_swap hv₁u).mp hv₂u with h_eq | h_swap
  · exact hne h_eq.symm
  · have hA := isFourthPower_of_mem_backSet_two hv₁
    have hB := isFourthPower_of_mem_backSet_two hv₂
    have hAB := hA.mul hB
    have hv₁_1 : v₁ ∈ backSet K 1 := Digraph.backSet_antitone (graph K) (by omega) hv₁
    obtain ⟨d, hd⟩ := (mem_backSet_one_iff v₁).mp hv₁_1
    have hd2 : d ^ 2 = v₁.1.1 ^ 2 - v₁.1.2 ^ 2 := by linear_combination -hd
    rw [parent_fourthPower_product hv₁u h_swap hd2] at hAB
    have hv1_nz := (mem_nodeSet_iff v₁.1).mp v₁.2
    have hdiff_nz : v₁.1.1 ^ 2 - v₁.1.2 ^ 2 ≠ 0 := by
      rw [show v₁.1.1 ^ 2 - v₁.1.2 ^ 2 = (v₁.1.1 + v₁.1.2) * (v₁.1.1 - v₁.1.2) by ring]
      exact mul_ne_zero hv1_nz.2.2.1 hv1_nz.2.2.2
    have hd0 : d ≠ 0 := fun h0 ↦ hdiff_nz (by rw [← hd2, h0, zero_pow two_ne_zero])
    have hu2_0 : u.1.2 ≠ 0 := ((mem_nodeSet_iff u.1).mp u.2).2.1
    exact hneg1_n4 ((isFourthPower_mul_self_sq_iff (mul_ne_zero hu2_0 hd0)).mp hAB)

end GeneralField

/-! ### Unique Backtracking, Stabilization, and Quarter Overlap for $q \equiv 5 \bmod 8$ -/

section FiveModEight

variable {F : Type*} [Field F] [Finite F]

/-- **Lemma `\label{backtrackability extension}`**: if `q ≡ 5 (mod 8)` and
`(a_n, b_n) ∈ S_{\mathbb{F}_q}^{\mathrm{back}_2}`, then **exactly one** of its parents lies in
`S_{\mathbb{F}_q}^{\mathrm{back}_2}`. -/
theorem existsUnique_parent_mem_backSet_two_of_mod_eight_eq_five
    (hq : Nat.card F % 8 = 5) {u : nodeSet F} (hu : u ∈ backSet F 2) :
    ∃! v : nodeSet F, (graph F).Adj v u ∧ v ∈ backSet F 2 := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have hneg1_sq : IsSquare (-1 : F) := isSquare_neg_one_of_mod_four_eq_one (by omega)
  have hneg1_n4 : ¬ IsFourthPower (-1 : F) := not_isFourthPower_neg_one_of_mod_eight_eq_five hq
  obtain ⟨v₁, hv₁_1, hv₁u⟩ := (mem_backSet_succ_iff 1 u).mp hu
  let v₂ := swapNode v₁
  have hv₂u : (graph F).Adj v₂ u := (adj_swapNode_iff v₁ u).mpr hv₁u
  have hv₂_1 : v₂ ∈ backSet F 1 := (swapNode_mem_backSet_one_iff hneg1_sq v₁).mpr hv₁_1
  obtain ⟨d, hd⟩ := (mem_backSet_one_iff v₁).mp hv₁_1
  have hd2 : d ^ 2 = v₁.1.1 ^ 2 - v₁.1.2 ^ 2 := by linear_combination -hd
  have hA_sq : IsSquare (v₁.1.1 ^ 2 * (v₁.1.1 ^ 2 - v₁.1.2 ^ 2)) :=
    ⟨v₁.1.1 * d, by
      calc v₁.1.1 ^ 2 * (v₁.1.1 ^ 2 - v₁.1.2 ^ 2)
        _ = v₁.1.1 ^ 2 * (d * d) := by rw [hd]
        _ = (v₁.1.1 * d) * (v₁.1.1 * d) := by ring⟩
  obtain ⟨d', hd'⟩ := (mem_backSet_one_iff v₂).mp hv₂_1
  have hB_sq : IsSquare (v₂.1.1 ^ 2 * (v₂.1.1 ^ 2 - v₂.1.2 ^ 2)) :=
    ⟨v₂.1.1 * d', by
      calc v₂.1.1 ^ 2 * (v₂.1.1 ^ 2 - v₂.1.2 ^ 2)
        _ = v₂.1.1 ^ 2 * (d' * d') := by rw [hd']
        _ = (v₂.1.1 * d') * (v₂.1.1 * d') := by ring⟩
  have hv1_nz := (mem_nodeSet_iff v₁.1).mp v₁.2
  have hdiff_nz : v₁.1.1 ^ 2 - v₁.1.2 ^ 2 ≠ 0 := by
    rw [show v₁.1.1 ^ 2 - v₁.1.2 ^ 2 = (v₁.1.1 + v₁.1.2) * (v₁.1.1 - v₁.1.2) by ring]
    exact mul_ne_zero hv1_nz.2.2.1 hv1_nz.2.2.2
  have hd0 : d ≠ 0 := fun h0 ↦ hdiff_nz (by rw [← hd2, h0, zero_pow two_ne_zero])
  have hu2_0 : u.1.2 ≠ 0 := ((mem_nodeSet_iff u.1).mp u.2).2.1
  have hAB_n4 : ¬ IsFourthPower
      ((v₁.1.1 ^ 2 * (v₁.1.1 ^ 2 - v₁.1.2 ^ 2)) *
       (v₂.1.1 ^ 2 * (v₂.1.1 ^ 2 - v₂.1.2 ^ 2))) := by
    rw [parent_fourthPower_product hv₁u rfl hd2,
      isFourthPower_mul_self_sq_iff (mul_ne_zero hu2_0 hd0)]
    exact hneg1_n4
  rcases xor_isFourthPower_of_isSquare_of_not_isFourthPower_mul hq hA_sq hB_sq hAB_n4 with
    ⟨h1, _⟩ | ⟨h2_4, _⟩
  · have hv₁_2 : v₁ ∈ backSet F 2 := (mem_backSet_two_iff hneg1_sq v₁).mpr h1
    refine ⟨v₁, ⟨hv₁u, hv₁_2⟩, fun w ⟨hwu, hw2⟩ ↦ ?_⟩
    exact not_both_parents_mem_backSet_two hneg1_n4 hwu hv₁u hw2 hv₁_2
  · have hv₂_2 : v₂ ∈ backSet F 2 := (mem_backSet_two_iff hneg1_sq v₂).mpr h2_4
    refine ⟨v₂, ⟨hv₂u, hv₂_2⟩, fun w ⟨hwu, hw2⟩ ↦ ?_⟩
    exact not_both_parents_mem_backSet_two hneg1_n4 hwu hv₂u hw2 hv₂_2

/-- **Corollary `\label{backtracking twice to infinite}` (part 1)** and Theorem
`\label{5mod8backtrackingresults}` (part 1): for `q ≡ 5 (mod 8)`,
`S_{\mathbb{F}_q}^{\mathrm{back}_\infty} = S_{\mathbb{F}_q}^{\mathrm{back}_2}`. -/
theorem backInfSet_eq_backSet_two_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5) :
    backInfSet F = backSet F 2 := by
  refine Digraph.backInfSet_eq_backSet_of_forall_adj (D := graph F) fun u hu ↦ ?_
  obtain ⟨v, ⟨hvu, hv2⟩, -⟩ := existsUnique_parent_mem_backSet_two_of_mod_eight_eq_five hq hu
  exact ⟨v, hv2, hvu⟩

/-- **Corollary `\label{backtracking twice to infinite}` (part 2)** and Theorem
`\label{5mod8backtrackingresults}` (part 2, first half): for `q ≡ 5 (mod 8)`,
`S_{\mathbb{F}_q}^{\mathrm{back}_\infty}` consists of those `(a, b) ∈ S_{\mathbb{F}_q}` for
which `a ^ 2 * (a ^ 2 - b ^ 2) ∈ (\mathbb{F}_q^\times)⁴`. -/
theorem backInfSet_eq_isFourthPower_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5) :
    backInfSet F = {u : nodeSet F | IsFourthPower (u.1.1 ^ 2 * (u.1.1 ^ 2 - u.1.2 ^ 2))} := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have hneg1_sq : IsSquare (-1 : F) := isSquare_neg_one_of_mod_four_eq_one (by omega)
  ext u
  rw [backInfSet_eq_backSet_two_of_mod_eight_eq_five hq, mem_backSet_two_iff hneg1_sq]
  rfl

/-- **Theorem `\label{5mod8backtrackingresults}` (part 4)**: for `q ≡ 5 (mod 8)`, every node in
`F_{\mathbb{F}_q}^{\mathrm{back}_\infty}` has a unique parent in
`F_{\mathbb{F}_q}^{\mathrm{back}_\infty}`. -/
theorem existsUnique_adj_backInfGraph_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5)
    (u : backInfSet F) : ∃! v : backInfSet F, (backInfGraph F).Adj v u := by
  have heq := Set.ext_iff.mp (backInfSet_eq_backSet_two_of_mod_eight_eq_five hq)
  have hu2 : u.1 ∈ backSet F 2 := (heq u.1).mp u.2
  obtain ⟨v, ⟨hvu, hv2⟩, huniq⟩ := existsUnique_parent_mem_backSet_two_of_mod_eight_eq_five hq hu2
  have hv_inf : v ∈ backInfSet F := (heq v).mpr hv2
  refine ⟨⟨v, hv_inf⟩, (backInfGraph_adj _ _).mpr ((graph_adj v u.1).mp hvu), fun w hw ↦ ?_⟩
  exact Subtype.ext
    (huniq w.1 ⟨(graph_adj w.1 u.1).mpr ((backInfGraph_adj _ _).mp hw), (heq w.1).mp w.2⟩)

/-- In terms of `Digraph.inDegree`, every vertex of `F_{\mathbb{F}_q}^{\mathrm{back}_\infty}` has
in-degree `1` when `q ≡ 5 (mod 8)`. -/
theorem inDegree_backInfGraph_eq_one_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5)
    [Fintype (backInfSet F)] (u : backInfSet F) : (backInfGraph F).inDegree u = 1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter]
  obtain ⟨v, hv, huniq⟩ := existsUnique_adj_backInfGraph_of_mod_eight_eq_five hq u
  have hset : Finset.univ.filter (fun w ↦ (backInfGraph F).Adj w u) = {v} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hv⟩
  rw [hset, Finset.card_singleton]

/-- **Remark `\label{lambda backtracking criteria}`**: for `q ≡ 5 (mod 8)`,
`T_{\mathbb{F}_q}^{\mathrm{back}_\infty}` equals
`\{k \in T_{\mathbb{F}_q} \mid 1 - k^2 \text{ is a fourth power}\}`. -/
theorem kBackInfSet_eq_isFourthPower_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5) :
    kBackInfSet F = {k : kSet F | IsFourthPower (1 - k.1 ^ 2)} := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  ext k
  have hu := mem_backInfSet_iff_ratioOfNode_mem_kBackInfSet (nodeOfUnitK (1 : Fˣ) k)
  rw [ratioOfNode_nodeOfUnitK] at hu
  rw [← hu]
  have hS := Set.ext_iff.mp (backInfSet_eq_isFourthPower_of_mod_eight_eq_five hq)
    (nodeOfUnitK (1 : Fˣ) k)
  rw [hS]
  simp only [Set.mem_ofPred_eq, nodeOfUnitK_fst, nodeOfUnitK_snd, Units.val_one, one_pow, one_mul,
    mul_one]

private lemma mem_advInfSet_of_adj_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5)
    {x y : nodeSet F} (hxy : (graph F).Adj x y) (hy : y ∈ advInfSet F) : x ∈ advInfSet F := by
  rw [advInfSet_eq_advSet_two_of_mod_eight_eq_five hq] at hy ⊢
  exact Digraph.advSet_succ_subset (graph F) 2 ⟨y, hy, hxy⟩

private lemma mem_backInfSet_of_adj_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5)
    {x y : nodeSet F} (hxy : (graph F).Adj x y) (hx : x ∈ backInfSet F) : y ∈ backInfSet F := by
  rw [backInfSet_eq_backSet_two_of_mod_eight_eq_five hq] at hx ⊢
  have hy3 : y ∈ backSet F 3 := ⟨x, hx, hxy⟩
  exact Digraph.backSet_antitone (graph F) (by omega) hy3

/-- **Theorem `\label{quarter overlap}` (first half)**: for `q ≡ 5 (mod 8)`, the 2-step
advancement map partitions `S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}` into 4-element fibers over
`S_{\mathbb{F}_q}^{\mathrm{cyc}}`, giving
`4 * |S_{\mathbb{F}_q}^{\mathrm{cyc}}| = |S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}|`. -/
theorem four_mul_card_cycSet_eq_card_advInfSet_of_mod_eight_eq_five
    (hq : Nat.card F % 8 = 5) :
    4 * Nat.card (cycSet F) = Nat.card (advInfSet F) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
  have hneg1_sq : IsSquare (-1 : F) := isSquare_neg_one_of_mod_four_eq_one (by omega)
  let nextAdv : advInfSet F → advInfSet F := fun u ↦
    Classical.choose (existsUnique_adj_advInfGraph_of_mod_eight_eq_five hq u)
  have hnext_adj : ∀ u : advInfSet F, (advInfGraph F).Adj u (nextAdv u) := fun u ↦
    (Classical.choose_spec (existsUnique_adj_advInfGraph_of_mod_eight_eq_five hq u)).1
  have hnext_uniq : ∀ {u v : advInfSet F}, (advInfGraph F).Adj u v → v = nextAdv u :=
    fun {u v} huv ↦
      (Classical.choose_spec (existsUnique_adj_advInfGraph_of_mod_eight_eq_five hq u)).2 v huv
  let grandChild : advInfSet F → cycSet F := fun u ↦
    let v := nextAdv u
    let w := nextAdv v
    have hw_back2 : w.1 ∈ backSet F 2 :=
      ⟨v.1, ⟨u.1, trivial, (graph_adj u.1 v.1).mpr ((advInfGraph_adj u v).mp (hnext_adj u))⟩,
        (graph_adj v.1 w.1).mpr ((advInfGraph_adj v w).mp (hnext_adj v))⟩
    have hw_backInf : w.1 ∈ backInfSet F := by
      rw [backInfSet_eq_backSet_two_of_mod_eight_eq_five hq]
      exact hw_back2
    ⟨w.1, ⟨w.2, hw_backInf⟩⟩
  have hfib : ∀ w : cycSet F, Nat.card {u : advInfSet F // grandChild u = w} = 4 := by
    intro w
    have hw_back2 : w.1 ∈ backSet F 2 := by
      rw [← backInfSet_eq_backSet_two_of_mod_eight_eq_five hq]
      exact w.2.2
    obtain ⟨v₀, hv₀_1, hv₀w⟩ := (mem_backSet_succ_iff 1 w.1).mp hw_back2
    obtain ⟨u₀, -, hu₀v₀⟩ := (mem_backSet_succ_iff 0 v₀).mp hv₀_1
    have hsv₀_1 : swapNode v₀ ∈ backSet F 1 :=
      (swapNode_mem_backSet_one_iff hneg1_sq v₀).mpr hv₀_1
    obtain ⟨u₁, -, hu₁sv₀⟩ := (mem_backSet_succ_iff 0 (swapNode v₀)).mp hsv₀_1
    have hv₀_inf : v₀ ∈ advInfSet F :=
      mem_advInfSet_of_adj_of_mod_eight_eq_five hq hv₀w w.2.1
    have hsv₀_inf : swapNode v₀ ∈ advInfSet F :=
      mem_advInfSet_of_adj_of_mod_eight_eq_five hq ((adj_swapNode_iff v₀ w.1).mpr hv₀w) w.2.1
    have hu₀_inf : u₀ ∈ advInfSet F :=
      mem_advInfSet_of_adj_of_mod_eight_eq_five hq hu₀v₀ hv₀_inf
    have hsu₀_inf : swapNode u₀ ∈ advInfSet F :=
      mem_advInfSet_of_adj_of_mod_eight_eq_five hq ((adj_swapNode_iff u₀ v₀).mpr hu₀v₀) hv₀_inf
    have hu₁_inf : u₁ ∈ advInfSet F :=
      mem_advInfSet_of_adj_of_mod_eight_eq_five hq hu₁sv₀ hsv₀_inf
    have hsu₁_inf : swapNode u₁ ∈ advInfSet F :=
      mem_advInfSet_of_adj_of_mod_eight_eq_five hq
        ((adj_swapNode_iff u₁ (swapNode v₀)).mpr hu₁sv₀) hsv₀_inf
    have hgc_of : ∀ (x y : advInfSet F), (graph F).Adj x.1 y.1 → (graph F).Adj y.1 w.1 →
        grandChild x = w := by
      intro x y hxy hyw
      have hy_eq : nextAdv x = y :=
        (hnext_uniq ((advInfGraph_adj x y).mpr ((graph_adj x.1 y.1).mp hxy))).symm
      let w_adv : advInfSet F := ⟨w.1, w.2.1⟩
      have hw_eq : nextAdv y = w_adv :=
        (hnext_uniq ((advInfGraph_adj y w_adv).mpr ((graph_adj y.1 w.1).mp hyw))).symm
      apply Subtype.ext
      change (nextAdv (nextAdv x)).1 = w.1
      rw [hy_eq, hw_eq]
    have hdisj : ∀ {x : nodeSet F},
        (graph F).Adj x v₀ → (graph F).Adj x (swapNode v₀) → False := by
      intro x hxv0 hxsv0
      rw [graph_adj, step_iff] at hxv0 hxsv0
      simp only [swapNode_fst] at hxsv0
      have hv_eq : v₀.1.1 = v₀.1.2 := by
        apply mul_left_cancel₀ h2
        linear_combination hxv0.1 - hxsv0.1
      exact ((mem_nodeSet_iff v₀.1).mp v₀.2).2.2.2 (by linear_combination hv_eq)
    have hne_02 : u₀ ≠ u₁ := fun h ↦ hdisj hu₀v₀ (h ▸ hu₁sv₀)
    have hne_03 : u₀ ≠ swapNode u₁ := fun h ↦
      hdisj hu₀v₀ (h ▸ ((adj_swapNode_iff u₁ (swapNode v₀)).mpr hu₁sv₀))
    have hne_12 : swapNode u₀ ≠ u₁ := fun h ↦
      hdisj ((adj_swapNode_iff u₀ v₀).mpr hu₀v₀) (h ▸ hu₁sv₀)
    have hne_13 : swapNode u₀ ≠ swapNode u₁ := fun h ↦
      hdisj ((adj_swapNode_iff u₀ v₀).mpr hu₀v₀)
        (h ▸ ((adj_swapNode_iff u₁ (swapNode v₀)).mpr hu₁sv₀))
    let fibFun : Fin 4 → {u : advInfSet F // grandChild u = w}
      | ⟨0, _⟩ => ⟨⟨u₀, hu₀_inf⟩, hgc_of ⟨u₀, hu₀_inf⟩ ⟨v₀, hv₀_inf⟩ hu₀v₀ hv₀w⟩
      | ⟨1, _⟩ => ⟨⟨swapNode u₀, hsu₀_inf⟩,
          hgc_of ⟨swapNode u₀, hsu₀_inf⟩ ⟨v₀, hv₀_inf⟩ ((adj_swapNode_iff u₀ v₀).mpr hu₀v₀) hv₀w⟩
      | ⟨2, _⟩ => ⟨⟨u₁, hu₁_inf⟩,
          hgc_of ⟨u₁, hu₁_inf⟩ ⟨swapNode v₀, hsv₀_inf⟩ hu₁sv₀
            ((adj_swapNode_iff v₀ w.1).mpr hv₀w)⟩
      | ⟨3, _⟩ => ⟨⟨swapNode u₁, hsu₁_inf⟩,
          hgc_of ⟨swapNode u₁, hsu₁_inf⟩ ⟨swapNode v₀, hsv₀_inf⟩
            ((adj_swapNode_iff u₁ (swapNode v₀)).mpr hu₁sv₀)
            ((adj_swapNode_iff v₀ w.1).mpr hv₀w)⟩
    have hbij : Function.Bijective fibFun := by
      constructor
      · intro a b hab
        have hnode : (fibFun a).1.1 = (fibFun b).1.1 :=
          congrArg (fun z : {u : advInfSet F // grandChild u = w} ↦ z.1.1) hab
        fin_cases a <;> fin_cases b <;> dsimp only [fibFun] at hnode <;> first
          | rfl
          | exact absurd hnode (swapNode_ne_self u₀)
          | exact absurd hnode.symm (swapNode_ne_self u₀)
          | exact absurd hnode (swapNode_ne_self u₁)
          | exact absurd hnode.symm (swapNode_ne_self u₁)
          | exact absurd hnode hne_02 | exact absurd hnode.symm hne_02
          | exact absurd hnode hne_03 | exact absurd hnode.symm hne_03
          | exact absurd hnode hne_12 | exact absurd hnode.symm hne_12
          | exact absurd hnode hne_13 | exact absurd hnode.symm hne_13
      · rintro ⟨u, huw⟩
        let v := nextAdv u
        have huv : (graph F).Adj u.1 v.1 :=
          (graph_adj u.1 v.1).mpr ((advInfGraph_adj u v).mp (hnext_adj u))
        have hvw : (graph F).Adj v.1 w.1 := by
          have hadj := (graph_adj v.1 (nextAdv v).1).mpr
            ((advInfGraph_adj v (nextAdv v)).mp (hnext_adj v))
          have hval : (nextAdv v).1 = w.1 := congrArg Subtype.val huw
          rwa [hval] at hadj
        rcases (adj_parent_iff_eq_or_eq_swap hv₀w).mp hvw with hv_eq | hv_swap
        · rw [hv_eq] at huv
          rcases (adj_parent_iff_eq_or_eq_swap hu₀v₀).mp huv with hu_eq | hu_swap
          · exact ⟨0, Subtype.ext (Subtype.ext hu_eq.symm)⟩
          · exact ⟨1, Subtype.ext (Subtype.ext hu_swap.symm)⟩
        · rw [hv_swap] at huv
          rcases (adj_parent_iff_eq_or_eq_swap hu₁sv₀).mp huv with hu_eq | hu_swap
          · exact ⟨2, Subtype.ext (Subtype.ext hu_eq.symm)⟩
          · exact ⟨3, Subtype.ext (Subtype.ext hu_swap.symm)⟩
    rw [← Nat.card_congr (Equiv.ofBijective fibFun hbij), Nat.card_fin]
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv grandChild).symm,
    Nat.card_eq_fintype_card (α := Σ w : cycSet F, {u : advInfSet F // grandChild u = w}),
    Fintype.card_sigma]
  have hsum :
      (∑ w : cycSet F, Fintype.card {u : advInfSet F // grandChild u = w}) =
        ∑ _w : cycSet F, 4 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Nat.card_eq_fintype_card]
    exact hfib w
  rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

/-- **Theorem `\label{quarter overlap}` (second half)**: for `q ≡ 5 (mod 8)`, the 2-step
backtracking map partitions `S_{\mathbb{F}_q}^{\mathrm{back}_\infty}` into 4-element fibers over
`S_{\mathbb{F}_q}^{\mathrm{cyc}}`, giving
`4 * |S_{\mathbb{F}_q}^{\mathrm{cyc}}| = |S_{\mathbb{F}_q}^{\mathrm{back}_\infty}|`. -/
theorem four_mul_card_cycSet_eq_card_backInfSet_of_mod_eight_eq_five
    (hq : Nat.card F % 8 = 5) :
    4 * Nat.card (cycSet F) = Nat.card (backInfSet F) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
  have hneg1_sq : IsSquare (-1 : F) := isSquare_neg_one_of_mod_four_eq_one (by omega)
  let prevBack : backInfSet F → backInfSet F := fun u ↦
    Classical.choose (existsUnique_adj_backInfGraph_of_mod_eight_eq_five hq u)
  have hprev_adj : ∀ u : backInfSet F, (backInfGraph F).Adj (prevBack u) u := fun u ↦
    (Classical.choose_spec (existsUnique_adj_backInfGraph_of_mod_eight_eq_five hq u)).1
  have hprev_uniq : ∀ {u v : backInfSet F}, (backInfGraph F).Adj v u → v = prevBack u :=
    fun {u v} hvu ↦
      (Classical.choose_spec (existsUnique_adj_backInfGraph_of_mod_eight_eq_five hq u)).2 v hvu
  let grandParent : backInfSet F → cycSet F := fun u ↦
    let v := prevBack u
    let w := prevBack v
    have hw_adv2 : w.1 ∈ advSet F 2 :=
      ⟨v.1, ⟨u.1, trivial, (graph_adj v.1 u.1).mpr ((backInfGraph_adj v u).mp (hprev_adj u))⟩,
        (graph_adj w.1 v.1).mpr ((backInfGraph_adj w v).mp (hprev_adj v))⟩
    have hw_advInf : w.1 ∈ advInfSet F := by
      rw [advInfSet_eq_advSet_two_of_mod_eight_eq_five hq]
      exact hw_adv2
    ⟨w.1, ⟨hw_advInf, w.2⟩⟩
  have hfib : ∀ w : cycSet F, Nat.card {u : backInfSet F // grandParent u = w} = 4 := by
    intro w
    have hw_adv2 : w.1 ∈ advSet F 2 := by
      rw [← advInfSet_eq_advSet_two_of_mod_eight_eq_five hq]
      exact w.2.1
    obtain ⟨v₀, hv₀_1, hwv₀⟩ := (mem_advSet_succ_iff 1 w.1).mp hw_adv2
    obtain ⟨u₀, -, hv₀u₀⟩ := (mem_advSet_succ_iff 0 v₀).mp hv₀_1
    obtain ⟨v₁, hv₁_eq, hwv₁, _⟩ := neg_child_mem_and_adj hwv₀
    have hv₁_1 : v₁ ∈ advSet F 1 :=
      children_mem_advSet_one_of_mem_advSet_two hneg1_sq hw_adv2 hwv₁
    obtain ⟨u₁, -, hv₁u₁⟩ := (mem_advSet_succ_iff 0 v₁).mp hv₁_1
    obtain ⟨u₀', hu₀'_eq, hv₀u₀', hu₀'_ne⟩ := neg_child_mem_and_adj hv₀u₀
    obtain ⟨u₁', hu₁'_eq, hv₁u₁', hu₁'_ne⟩ := neg_child_mem_and_adj hv₁u₁
    have hv₀_inf : v₀ ∈ backInfSet F :=
      mem_backInfSet_of_adj_of_mod_eight_eq_five hq hwv₀ w.2.2
    have hv₁_inf : v₁ ∈ backInfSet F :=
      mem_backInfSet_of_adj_of_mod_eight_eq_five hq hwv₁ w.2.2
    have hu₀_inf : u₀ ∈ backInfSet F :=
      mem_backInfSet_of_adj_of_mod_eight_eq_five hq hv₀u₀ hv₀_inf
    have hu₀'_inf : u₀' ∈ backInfSet F :=
      mem_backInfSet_of_adj_of_mod_eight_eq_five hq hv₀u₀' hv₀_inf
    have hu₁_inf : u₁ ∈ backInfSet F :=
      mem_backInfSet_of_adj_of_mod_eight_eq_five hq hv₁u₁ hv₁_inf
    have hu₁'_inf : u₁' ∈ backInfSet F :=
      mem_backInfSet_of_adj_of_mod_eight_eq_five hq hv₁u₁' hv₁_inf
    have hgp_of : ∀ (x y : backInfSet F), (graph F).Adj w.1 y.1 → (graph F).Adj y.1 x.1 →
        grandParent x = w := by
      intro x y hwy hyx
      have hy_eq : prevBack x = y :=
        (hprev_uniq ((backInfGraph_adj y x).mpr ((graph_adj y.1 x.1).mp hyx))).symm
      let w_back : backInfSet F := ⟨w.1, w.2.2⟩
      have hw_eq : prevBack y = w_back :=
        (hprev_uniq ((backInfGraph_adj w_back y).mpr ((graph_adj w.1 y.1).mp hwy))).symm
      apply Subtype.ext
      change (prevBack (prevBack x)).1 = w.1
      rw [hy_eq, hw_eq]
    have hdisj : ∀ {x : nodeSet F},
        (graph F).Adj v₀ x → (graph F).Adj v₁ x → False := by
      intro x hv0x hv1x
      rw [graph_adj, step_iff] at hv0x hv1x
      rw [hv₁_eq] at hv1x
      have hv_prod : v₀.1.1 * v₀.1.2 = 0 := by
        apply mul_left_cancel₀ h2
        linear_combination hv1x.2 - hv0x.2
      have hv0_nz := (mem_nodeSet_iff v₀.1).mp v₀.2
      exact mul_ne_zero hv0_nz.1 hv0_nz.2.1 hv_prod
    have hne_02 : u₀ ≠ u₁ := fun h ↦ hdisj hv₀u₀ (h ▸ hv₁u₁)
    have hne_03 : u₀ ≠ u₁' := fun h ↦ hdisj hv₀u₀ (h ▸ hv₁u₁')
    have hne_12 : u₀' ≠ u₁ := fun h ↦ hdisj hv₀u₀' (h ▸ hv₁u₁)
    have hne_13 : u₀' ≠ u₁' := fun h ↦ hdisj hv₀u₀' (h ▸ hv₁u₁')
    let fibFun : Fin 4 → {u : backInfSet F // grandParent u = w}
      | ⟨0, _⟩ => ⟨⟨u₀, hu₀_inf⟩, hgp_of ⟨u₀, hu₀_inf⟩ ⟨v₀, hv₀_inf⟩ hwv₀ hv₀u₀⟩
      | ⟨1, _⟩ => ⟨⟨u₀', hu₀'_inf⟩, hgp_of ⟨u₀', hu₀'_inf⟩ ⟨v₀, hv₀_inf⟩ hwv₀ hv₀u₀'⟩
      | ⟨2, _⟩ => ⟨⟨u₁, hu₁_inf⟩, hgp_of ⟨u₁, hu₁_inf⟩ ⟨v₁, hv₁_inf⟩ hwv₁ hv₁u₁⟩
      | ⟨3, _⟩ => ⟨⟨u₁', hu₁'_inf⟩, hgp_of ⟨u₁', hu₁'_inf⟩ ⟨v₁, hv₁_inf⟩ hwv₁ hv₁u₁'⟩
    have hbij : Function.Bijective fibFun := by
      constructor
      · intro a b hab
        have hnode : (fibFun a).1.1 = (fibFun b).1.1 :=
          congrArg (fun z : {u : backInfSet F // grandParent u = w} ↦ z.1.1) hab
        fin_cases a <;> fin_cases b <;> dsimp only [fibFun] at hnode <;> first
          | rfl
          | exact absurd hnode hu₀'_ne.symm
          | exact absurd hnode hu₀'_ne
          | exact absurd hnode hu₁'_ne.symm
          | exact absurd hnode hu₁'_ne
          | exact absurd hnode hne_02 | exact absurd hnode.symm hne_02
          | exact absurd hnode hne_03 | exact absurd hnode.symm hne_03
          | exact absurd hnode hne_12 | exact absurd hnode.symm hne_12
          | exact absurd hnode hne_13 | exact absurd hnode.symm hne_13
      · rintro ⟨u, huw⟩
        let v := prevBack u
        have hvu : (graph F).Adj v.1 u.1 :=
          (graph_adj v.1 u.1).mpr ((backInfGraph_adj v u).mp (hprev_adj u))
        have hwv : (graph F).Adj w.1 v.1 := by
          have hadj := (graph_adj (prevBack v).1 v.1).mpr
            ((backInfGraph_adj (prevBack v) v).mp (hprev_adj v))
          have hval : (prevBack v).1 = w.1 := congrArg Subtype.val huw
          rwa [hval] at hadj
        rcases (adj_iff_eq_or_eq_neg hwv₀).mp hwv with hv_eq | hv_neg
        · rw [hv_eq] at hvu
          rcases (adj_iff_eq_or_eq_neg hv₀u₀).mp hvu with hu_eq | hu_neg
          · exact ⟨0, Subtype.ext (Subtype.ext hu_eq.symm)⟩
          · exact ⟨1, Subtype.ext (Subtype.ext (Subtype.ext (hu_neg.trans hu₀'_eq.symm)).symm)⟩
        · have hv_eq : v.1 = v₁ := Subtype.ext (hv_neg.trans hv₁_eq.symm)
          rw [hv_eq] at hvu
          rcases (adj_iff_eq_or_eq_neg hv₁u₁).mp hvu with hu_eq | hu_neg
          · exact ⟨2, Subtype.ext (Subtype.ext hu_eq.symm)⟩
          · exact ⟨3, Subtype.ext (Subtype.ext (Subtype.ext (hu_neg.trans hu₁'_eq.symm)).symm)⟩
    rw [← Nat.card_congr (Equiv.ofBijective fibFun hbij), Nat.card_fin]
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv grandParent).symm,
    Nat.card_eq_fintype_card (α := Σ w : cycSet F, {u : backInfSet F // grandParent u = w}),
    Fintype.card_sigma]
  have hsum :
      (∑ w : cycSet F, Fintype.card {u : backInfSet F // grandParent u = w}) =
        ∑ _w : cycSet F, 4 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Nat.card_eq_fintype_card]
    exact hfib w
  rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

/-- **Corollary `\label{advance backtrack count equality}`**: for `q ≡ 5 (mod 8)`,
`|S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}| = |S_{\mathbb{F}_q}^{\mathrm{back}_\infty}|`. -/
theorem card_advInfSet_eq_card_backInfSet_of_mod_eight_eq_five
    (hq : Nat.card F % 8 = 5) :
    Nat.card (advInfSet F) = Nat.card (backInfSet F) :=
  (four_mul_card_cycSet_eq_card_advInfSet_of_mod_eight_eq_five hq).symm.trans
    (four_mul_card_cycSet_eq_card_backInfSet_of_mod_eight_eq_five hq)

/-- **Proposition `\label{cycle fractions}`**: for `q ≡ 5 (mod 8)`,
`|S_{\mathbb{F}_q}^{\mathrm{cyc}}| = |S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}| / 4`. -/
theorem card_cycSet_eq_card_advInfSet_div_four_of_mod_eight_eq_five
    (hq : Nat.card F % 8 = 5) :
    Nat.card (cycSet F) = Nat.card (advInfSet F) / 4 := by
  rw [← four_mul_card_cycSet_eq_card_advInfSet_of_mod_eight_eq_five hq]
  omega

/-- **Remark `\label{lambda advance backtrack count equality}` (quarter overlap for `T_F`)**:
for `q ≡ 5 (mod 8)`,
`4 * |T_{\mathbb{F}_q}^{\mathrm{cyc}}| = |T_{\mathbb{F}_q}^{\mathrm{adv}_\infty}|`. -/
theorem four_mul_card_kCycSet_eq_card_kAdvInfSet_of_mod_eight_eq_five
    (hq : Nat.card F % 8 = 5) :
    4 * Nat.card (kCycSet F) = Nat.card (kAdvInfSet F) := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have hpos : 0 < Nat.card F - 1 := by omega
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    (Nat.card F - 1) * (4 * Nat.card (kCycSet F))
      = 4 * ((Nat.card F - 1) * Nat.card (kCycSet F)) := by ring
    _ = 4 * Nat.card (cycSet F) := by rw [card_cycSet_eq_sub_one_mul_card_kCycSet]
    _ = Nat.card (advInfSet F) := four_mul_card_cycSet_eq_card_advInfSet_of_mod_eight_eq_five hq
    _ = (Nat.card F - 1) * Nat.card (kAdvInfSet F) :=
        card_advInfSet_eq_sub_one_mul_card_kAdvInfSet F

/-- **Remark `\label{lambda advance backtrack count equality}` (quarter overlap for `T_F`)**:
for `q ≡ 5 (mod 8)`,
`4 * |T_{\mathbb{F}_q}^{\mathrm{cyc}}| = |T_{\mathbb{F}_q}^{\mathrm{back}_\infty}|`. -/
theorem four_mul_card_kCycSet_eq_card_kBackInfSet_of_mod_eight_eq_five
    (hq : Nat.card F % 8 = 5) :
    4 * Nat.card (kCycSet F) = Nat.card (kBackInfSet F) := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have hpos : 0 < Nat.card F - 1 := by omega
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    (Nat.card F - 1) * (4 * Nat.card (kCycSet F))
      = 4 * ((Nat.card F - 1) * Nat.card (kCycSet F)) := by ring
    _ = 4 * Nat.card (cycSet F) := by rw [card_cycSet_eq_sub_one_mul_card_kCycSet]
    _ = Nat.card (backInfSet F) :=
        four_mul_card_cycSet_eq_card_backInfSet_of_mod_eight_eq_five hq
    _ = (Nat.card F - 1) * Nat.card (kBackInfSet F) :=
        card_backInfSet_eq_sub_one_mul_card_kBackInfSet F

/-- **Remark `\label{lambda advance backtrack count equality}`**: for `q ≡ 5 (mod 8)`,
`|T_{\mathbb{F}_q}^{\mathrm{adv}_\infty}| = |T_{\mathbb{F}_q}^{\mathrm{back}_\infty}|`. -/
theorem card_kAdvInfSet_eq_card_kBackInfSet_of_mod_eight_eq_five
    (hq : Nat.card F % 8 = 5) :
    Nat.card (kAdvInfSet F) = Nat.card (kBackInfSet F) :=
  (four_mul_card_kCycSet_eq_card_kAdvInfSet_of_mod_eight_eq_five hq).symm.trans
    (four_mul_card_kCycSet_eq_card_kBackInfSet_of_mod_eight_eq_five hq)

/-- **Theorem `\label{5mod8backtrackingresults}` (part 3)**: for `q ≡ 5 (mod 8)`,
`|S_{\mathbb{F}_q}^{\mathrm{back}_\infty}| = (q - 1) * (q - a_q - 7) / 4`, where `a_q` is the
Frobenius trace of `y² = x³ - x` over `\mathbb{F}_q`. -/
theorem card_backInfSet_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5) :
    (Nat.card (backInfSet F) : ℤ) =
      ((Nat.card F : ℤ) - 1) *
        ((Nat.card F : ℤ) - (TauCeti.CurveX3SubX.curve F).frobeniusTrace - 7) / 4 := by
  rw [← card_advInfSet_eq_card_backInfSet_of_mod_eight_eq_five hq]
  exact card_advInfSet_of_mod_eight_eq_five hq

/-- **Theorem `\label{5mod8backtrackingresults}` (part 2, second half)**: for `q ≡ 5 (mod 8)`,
`S_{\mathbb{F}_q}^{\mathrm{back}_\infty} = ∅` if and only if `q = 5` or `q = 13`. -/
theorem backInfSet_eq_empty_iff (hq : Nat.card F % 8 = 5) :
    backInfSet F = ∅ ↔ Nat.card F = 5 ∨ Nat.card F = 13 := by
  rw [← advInfSet_eq_empty_iff hq]
  have hcard : Nat.card (advInfSet F) = Nat.card (backInfSet F) :=
    card_advInfSet_eq_card_backInfSet_of_mod_eight_eq_five hq
  constructor
  · intro hback
    have h0 : Nat.card (backInfSet F) = 0 := by rw [hback]; simp
    rw [← hcard, Nat.card_eq_zero] at h0
    rcases h0 with hadv | hinf
    · exact Set.isEmpty_coe_sort.mp hadv
    · exact False.elim hinf.false
  · intro hadv
    have h0 : Nat.card (advInfSet F) = 0 := by rw [hadv]; simp
    rw [hcard, Nat.card_eq_zero] at h0
    rcases h0 with hback | hinf
    · exact Set.isEmpty_coe_sort.mp hback
    · exact False.elim hinf.false

end FiveModEight

end AGM

end Papers.arxiv_2504_07973

end
