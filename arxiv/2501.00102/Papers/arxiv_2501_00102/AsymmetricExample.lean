module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Abundancy of $z$-\v
   Solt\'es' digraphs", arXiv:2501.00102 (v1), https://arxiv.org/abs/2501.00102v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00102.Circulant3306Sandwich

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix C Printed Digraph Counterexamples (`arXiv:2501.00102v1`)

This module formalizes both interpretations of the vertex-dependent order-`3306` digraph printed in
Appendix C (`\label{sec:app3}`, lines 388–389) of Stijn Cambie, *"Abundancy of $z$-\v Solt\'es'
digraphs"* (`arXiv:2501.00102v1`), under standard Lean axioms:

1. **With `(i, i - 1)` arcs per Definition 4** (`printedAppCDigraph`): sandwiched between
   `circulantDigraph 3306 circulantMin3306` and `circulantDigraph 3306 circulantMax3306`
   (`printedAppC_sandwich`), `13`-out-regular (`outDegree_printedAppCDigraph`), with in-degrees `12`
   at `14` and `14` at `16` (`inDegree_printedAppCDigraph_14`, `inDegree_printedAppCDigraph_16`),
   so `W(D) - W(D \ 14) = 1` and `W(D) - W(D \ 16) = -1` (`printedAppCDigraph_totalDist_sub_14`,
   `printedAppCDigraph_totalDist_sub_16`, `not_isSoltesDigraph_printedAppCDigraph`).
2. **Without `(i, i - 1)` arcs, matching the literal union** (`printedAppCDigraphNoNegOne`):
   `12`-out-regular (`outDegree_printedAppCDigraphNoNegOne`), strongly connected
   (`noNegOne_stronglyConnected`), and satisfies `W(D) ≠ W(D \ 0)`.

## Main declarations

- `Papers.arxiv_2501_00102.printedAppCJumpSet`, `Papers.arxiv_2501_00102.printedAppCDigraph`,
  `Papers.arxiv_2501_00102.printedAppCDigraph_adj`,
  `Papers.arxiv_2501_00102.printedAppC_sandwich`,
  `Papers.arxiv_2501_00102.outDegree_printedAppCDigraph`,
  `Papers.arxiv_2501_00102.inDegree_printedAppCDigraph_14`,
  `Papers.arxiv_2501_00102.inDegree_printedAppCDigraph_16`,
  `Papers.arxiv_2501_00102.printedAppCDigraph_totalDist_sub_14`,
  `Papers.arxiv_2501_00102.printedAppCDigraph_totalDist_sub_16`,
  `Papers.arxiv_2501_00102.not_isSoltesDigraph_printedAppCDigraph`
- `Papers.arxiv_2501_00102.printedAppCDigraphNoNegOne`,
  `Papers.arxiv_2501_00102.printedAppCDigraphNoNegOne_adj`,
  `Papers.arxiv_2501_00102.outDegree_printedAppCDigraphNoNegOne`,
  `Papers.arxiv_2501_00102.noNegOne_stronglyConnected`,
  `Papers.arxiv_2501_00102.not_isSoltesDigraph_printedAppCDigraphNoNegOne`

## Source correspondence

- `SD.tex`: Section 1 (lines 162–164), Section 2 Definition 4
  (lines 184–187), and Appendix C (`\label{sec:app3}`, lines 373–390).

## Formalization Notes

In `arXiv:2501.00102v1` (`SD.tex`, Appendix C, lines 388–389), switching only `i ∈ {7, 13, 19}` from
`S₂` (`+7`) to `S₁` (`+9`) yields out-degree `13` everywhere while leaving `14, 20, 26` with
in-degree `12` and `16, 22, 28` with in-degree `14`, so `W(D) - W(D \ 14) = 1` and
`W(D) - W(D \ 16) = -1`; omitting `(i, i - 1)` arcs yields `W(D) - W(D \ 0) > 0`. Repaired
order-`3306` digraphs appear in `Papers/arxiv_2501_00102/RepairedAsymmetric3306.lean`.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2501_00102

/-- Vertex-dependent jump-set selector on `ZMod 3306` assigning `circulantS₁` when
`i.val % 3 = 0` or `i ∈ {7, 13, 19}`, `circulantS₃` when `i.val % 3 = 2`, and `circulantS₂`
otherwise. -/
def printedAppCJumpSet (i : ZMod 3306) : Finset ℕ :=
  if i.val % 3 = 0 ∨ i = 7 ∨ i = 13 ∨ i = 19 then circulantS₁
  else if i.val % 3 = 2 then circulantS₃ else circulantS₂

/-- Definitional unfolding of `printedAppCJumpSet`. -/
lemma printedAppCJumpSet_def (i : ZMod 3306) :
    printedAppCJumpSet i =
      if i.val % 3 = 0 ∨ i = 7 ∨ i = 13 ∨ i = 19 then circulantS₁
      else if i.val % 3 = 2 then circulantS₃ else circulantS₂ := by rfl

/-- Digraph on `ZMod 3306` with `(i, i - 1)` cycle arcs and jumps in `printedAppCJumpSet i`. -/
def printedAppCDigraph : Digraph (ZMod 3306) where
  Adj i j := j = i - 1 ∨ ∃ k ∈ printedAppCJumpSet i, j = i + (k : ZMod 3306)

/-- Adjacency characterization for `printedAppCDigraph`. -/
@[simp, grind =] theorem printedAppCDigraph_adj (i j : ZMod 3306) :
    printedAppCDigraph.Adj i j ↔
      j = i - 1 ∨ ∃ k ∈ printedAppCJumpSet i, j = i + (k : ZMod 3306) := by rfl

/-- Decidability of adjacency in `printedAppCDigraph`. -/
instance instDecidableRelPrintedAppCAdj : DecidableRel printedAppCDigraph.Adj := fun i j ↦
  decidable_of_iff (j = i - 1 ∨ ∃ k ∈ printedAppCJumpSet i, j = i + (k : ZMod 3306))
    (printedAppCDigraph_adj i j).symm

/-- Digraph on `ZMod 3306` with forward jumps from `printedAppCJumpSet i` and no `(i, i - 1)`
arcs. -/
def printedAppCDigraphNoNegOne : Digraph (ZMod 3306) where
  Adj i j := ∃ k ∈ printedAppCJumpSet i, j = i + (k : ZMod 3306)

/-- Adjacency characterization for `printedAppCDigraphNoNegOne`. -/
@[simp, grind =] theorem printedAppCDigraphNoNegOne_adj (i j : ZMod 3306) :
    printedAppCDigraphNoNegOne.Adj i j ↔
      ∃ k ∈ printedAppCJumpSet i, j = i + (k : ZMod 3306) := by rfl

/-- Decidability of adjacency in `printedAppCDigraphNoNegOne`. -/
instance instDecidableRelPrintedAppCNoNegOneAdj : DecidableRel printedAppCDigraphNoNegOne.Adj :=
  fun i j ↦ decidable_of_iff (∃ k ∈ printedAppCJumpSet i, j = i + (k : ZMod 3306))
    (printedAppCDigraphNoNegOne_adj i j).symm

private def extraJump (i : ZMod 3306) : ℕ :=
  if i.val % 3 = 0 ∨ i = 7 ∨ i = 13 ∨ i = 19 then 9 else if i.val % 3 = 2 then 11 else 7
private lemma printedAppCJumpSet_eq_insert (i : ZMod 3306) :
    printedAppCJumpSet i = insert (extraJump i) circulantMin3306 := by
  dsimp only [printedAppCJumpSet, extraJump]; split_ifs <;> decide
private lemma extraJump_mem_max (i : ZMod 3306) : extraJump i ∈ circulantMax3306 := by
  dsimp only [extraJump]; split_ifs <;> decide
private lemma extraJump_notMem_min (i : ZMod 3306) : extraJump i ∉ circulantMin3306 := by
  dsimp only [extraJump]; split_ifs <;> decide
private lemma mem_max_le23 (k : ℕ) (hk : k ∈ circulantMax3306) : k ≤ 23 := by decide +revert
private lemma mem_max_lt {k : ℕ} (hk : k ∈ circulantMax3306) : k < 3306 := by decide +revert
private lemma min_sub_max3306 (k : ℕ) (hk : k ∈ circulantMin3306) : k ∈ circulantMax3306 := by
  decide +revert
private lemma jumpSet_sub_max {i : ZMod 3306} {k : ℕ} (hk : k ∈ printedAppCJumpSet i) :
    k ∈ circulantMax3306 := by
  rw [printedAppCJumpSet_eq_insert, Finset.mem_insert] at hk
  exact hk.elim (fun h ↦ h ▸ extraJump_mem_max i) (min_sub_max3306 k)
private lemma min_sub_jumpSet (i : ZMod 3306) {k : ℕ} (hk : k ∈ circulantMin3306) :
    k ∈ printedAppCJumpSet i := by rw [printedAppCJumpSet_eq_insert]; exact mem_insert_of_mem hk
private lemma card_printedAppCJumpSet (i : ZMod 3306) : (printedAppCJumpSet i).card = 12 := by
  rw [printedAppCJumpSet_eq_insert, Finset.card_insert_of_notMem (extraJump_notMem_min i)]; decide

/-- `printedAppCDigraph` is sandwiched between `circulantDigraph 3306 circulantMin3306` and
`circulantDigraph 3306 circulantMax3306`. -/
lemma printedAppC_sandwich :
    circulantDigraph 3306 circulantMin3306 ≤ printedAppCDigraph ∧
      printedAppCDigraph ≤ circulantDigraph 3306 circulantMax3306 :=
  ⟨fun i _ hij ↦ ((circulantDigraph_adj _ _ _ _).mp hij).elim .inl
      fun ⟨k, hk, h⟩ ↦ .inr ⟨k, min_sub_jumpSet i hk, h⟩,
    fun _ _ hij ↦ (circulantDigraph_adj _ _ _ _).mpr <| hij.elim .inl
      fun ⟨k, hk, h⟩ ↦ .inr ⟨k, jumpSet_sub_max hk, h⟩⟩

private lemma natCast_ne_neg_one_of_mem_max {k : ℕ} (hk : k ∈ circulantMax3306) :
    (k : ZMod 3306) ≠ -1 := fun h ↦ by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (mem_max_lt hk), show (-1 : ZMod 3306).val = 3305 by decide] at hv
  have := mem_max_le23 k hk; omega
private lemma natCast_eq_iff_of_mem_max {a b : ℕ} (ha : a ∈ circulantMax3306)
    (hb : b ∈ circulantMax3306) (heq : (a : ZMod 3306) = b) : a = b := by
  have hv := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt (mem_max_lt ha), ZMod.val_natCast_of_lt (mem_max_lt hb)] at hv
private lemma card_image_add_of_sub_max (v : ZMod 3306) {S : Finset ℕ}
    (hS : ∀ k ∈ S, k ∈ circulantMax3306) :
    (S.image fun k : ℕ ↦ v + (k : ZMod 3306)).card = S.card :=
  Finset.card_image_of_injOn fun a ha b hb heq ↦ natCast_eq_iff_of_mem_max
    (hS a (Finset.mem_coe.mp ha)) (hS b (Finset.mem_coe.mp hb)) (add_left_cancel heq)

/-- Every vertex of `printedAppCDigraphNoNegOne` has out-degree `12`. -/
theorem outDegree_printedAppCDigraphNoNegOne (v : ZMod 3306) :
    printedAppCDigraphNoNegOne.outDegree v = 12 := by
  rw [Digraph.outDegree_eq_card_filter]
  have hset : (Finset.univ.filter fun w : ZMod 3306 ↦ printedAppCDigraphNoNegOne.Adj v w) =
      (printedAppCJumpSet v).image fun k : ℕ ↦ v + (k : ZMod 3306) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      printedAppCDigraphNoNegOne_adj]
    exact ⟨fun ⟨k, hk, hw⟩ ↦ ⟨k, hk, hw.symm⟩, fun ⟨k, hk, hw⟩ ↦ ⟨k, hk, hw.symm⟩⟩
  rw [hset, card_image_add_of_sub_max v fun _ hk ↦ jumpSet_sub_max hk, card_printedAppCJumpSet]

/-- Every vertex of `printedAppCDigraph` has out-degree `13`. -/
theorem outDegree_printedAppCDigraph (v : ZMod 3306) :
    printedAppCDigraph.outDegree v = 13 := by
  rw [Digraph.outDegree_eq_card_filter]
  let img := (printedAppCJumpSet v).image fun k : ℕ ↦ v + (k : ZMod 3306)
  have hset : (Finset.univ.filter fun w : ZMod 3306 ↦ printedAppCDigraph.Adj v w) =
      insert (v - 1) img := by
    ext w; simp only [img, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image, printedAppCDigraph_adj]
    exact or_congr Iff.rfl ⟨fun ⟨k, hk, hw⟩ ↦ ⟨k, hk, hw.symm⟩, fun ⟨k, hk, hw⟩ ↦ ⟨k, hk, hw.symm⟩⟩
  have hnot : v - 1 ∉ img := by
    simp only [img, Finset.mem_image, not_exists, not_and]; exact fun k hk heq ↦
      natCast_ne_neg_one_of_mem_max (jumpSet_sub_max hk) (by linear_combination heq)
  rw [hset, Finset.card_insert_of_notMem hnot,
    card_image_add_of_sub_max v fun _ hk ↦ jumpSet_sub_max hk, card_printedAppCJumpSet]

private lemma printedAppC_extra_arc_iff (u w : ZMod 3306) :
    (printedAppCDigraph.Adj u w ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj u w) ↔
      w = u + (extraJump u : ZMod 3306) := by
  refine ⟨?_, fun hw ↦ ⟨.inr ⟨extraJump u, ?_, hw⟩, ?_⟩⟩
  · rintro ⟨rfl | ⟨k, hk, rfl⟩, hnot⟩
    · exact absurd ((circulantDigraph_adj 3306 circulantMin3306 u _).mpr (.inl rfl)) hnot
    · rw [printedAppCJumpSet_eq_insert, Finset.mem_insert] at hk
      exact hk.elim (fun h ↦ by rw [h]) fun hm ↦
        absurd ((circulantDigraph_adj 3306 circulantMin3306 u _).mpr (.inr ⟨k, hm, rfl⟩)) hnot
  · rw [printedAppCJumpSet_eq_insert]; exact Finset.mem_insert_self _ _
  · rw [hw, circulantDigraph_adj]; exact fun h ↦ h.elim
      (fun heq ↦ natCast_ne_neg_one_of_mem_max (extraJump_mem_max u) (by linear_combination heq))
      fun ⟨k, hk, heq⟩ ↦ extraJump_notMem_min u (natCast_eq_iff_of_mem_max (extraJump_mem_max u)
        (min_sub_max3306 k hk) (add_left_cancel heq) ▸ hk)
private lemma extraOutDeg3306_printedAppC (v : ZMod 3306) :
    extraOutDeg3306 printedAppCDigraph v = 1 := by
  have hset : (Finset.univ.filter fun w : ZMod 3306 ↦
      printedAppCDigraph.Adj v w ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj v w) =
      {v + (extraJump v : ZMod 3306)} := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      printedAppC_extra_arc_iff]
  rw [extraOutDeg3306_def, hset, Finset.card_singleton]
private lemma extraJump_cases (u : ZMod 3306) :
    extraJump u = 7 ∨ extraJump u = 9 ∨ extraJump u = 11 := by unfold extraJump; split_ifs <;> simp
private lemma extraInDeg3306_printedAppC_14 : extraInDeg3306 printedAppCDigraph 14 = 0 := by
  rw [extraInDeg3306_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _; rw [printedAppC_extra_arc_iff]; intro heq
  rcases extraJump_cases u with hj | hj | hj <;> rw [hj] at heq
  · rw [show u = 7 by linear_combination -heq] at hj; revert hj; dsimp only [extraJump]; decide
  · rw [show u = 5 by linear_combination -heq] at hj; revert hj; dsimp only [extraJump]; decide
  · rw [show u = 3 by linear_combination -heq] at hj; revert hj; dsimp only [extraJump]; decide
private lemma extraInDeg3306_printedAppC_16 : extraInDeg3306 printedAppCDigraph 16 = 2 := by
  have hset : (Finset.univ.filter fun u : ZMod 3306 ↦
      printedAppCDigraph.Adj u 16 ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj u 16) =
      {5, 7} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, printedAppC_extra_arc_iff,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun heq ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> (dsimp only [extraJump]; decide)⟩
    rcases extraJump_cases u with hj | hj | hj <;> rw [hj] at heq
    · rw [show u = 9 by linear_combination -heq] at hj
      exact absurd hj (by dsimp only [extraJump]; decide)
    · exact .inr (by linear_combination -heq)
    · exact .inl (by linear_combination -heq)
  rw [extraInDeg3306_def, hset, Finset.card_pair (by decide)]
private lemma printedAppC_inDegree_eq (v : ZMod 3306) :
    printedAppCDigraph.inDegree v = 12 + extraInDeg3306 printedAppCDigraph v := by
  have hmin : (circulantDigraph 3306 circulantMin3306).inDegree v = 12 := by
    rw [Digraph.inDegree_eq_card_filter]
    let img := circulantMin3306.image fun k : ℕ ↦ v - (k : ZMod 3306)
    have hset : (Finset.univ.filter fun u : ZMod 3306 ↦
        (circulantDigraph 3306 circulantMin3306).Adj u v) = insert (v + 1) img := by
      ext u; simp only [img, Finset.mem_filter, Finset.mem_univ, true_and, circulantDigraph_adj,
        Finset.mem_insert, Finset.mem_image]
      exact or_congr ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
        ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, by linear_combination h⟩,
          fun ⟨k, hk, h⟩ ↦ ⟨k, hk, by linear_combination h⟩⟩
    have hnot : v + 1 ∉ img := by
      simp only [img, Finset.mem_image, not_exists, not_and]; exact fun k hk heq ↦
        natCast_ne_neg_one_of_mem_max (min_sub_max3306 k hk) (by linear_combination -heq)
    rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn fun a ha b hb heq ↦
      natCast_eq_iff_of_mem_max (min_sub_max3306 a (Finset.mem_coe.mp ha))
        (min_sub_max3306 b (Finset.mem_coe.mp hb)) (by linear_combination -heq),
      show circulantMin3306.card = 11 by decide]
  rw [Digraph.inDegree_eq_card_filter, ← hmin, Digraph.inDegree_eq_card_filter,
    extraInDeg3306_def, ← Finset.card_union_of_disjoint]
  · refine congrArg Finset.card ?_; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h ↦ if hm : (circulantDigraph 3306 circulantMin3306).Adj u v then .inl hm
        else .inr ⟨h, hm⟩, fun h ↦ h.elim (fun hm ↦ printedAppC_sandwich.1 hm) And.left⟩
  · rw [Finset.disjoint_filter]; exact fun _ _ hm h ↦ h.2 hm

/-- Vertex `14` in `printedAppCDigraph` has in-degree `12`. -/
theorem inDegree_printedAppCDigraph_14 : printedAppCDigraph.inDegree 14 = 12 := by
  rw [printedAppC_inDegree_eq, extraInDeg3306_printedAppC_14]

/-- Vertex `16` in `printedAppCDigraph` has in-degree `14`. -/
theorem inDegree_printedAppCDigraph_16 : printedAppCDigraph.inDegree 16 = 14 := by
  rw [printedAppC_inDegree_eq, extraInDeg3306_printedAppC_16]

/-- Deleting vertex `14` from `printedAppCDigraph` satisfies `W(D) - W(D \ 14) = 1`. -/
theorem printedAppCDigraph_totalDist_sub_14 :
    (totalDist printedAppCDigraph : ℤ) - (totalDist (deleteVert printedAppCDigraph 14) : ℤ) = 1 :=
  by rw [totalDist_sub_deleteVert_sandwich3306 printedAppC_sandwich.1 printedAppC_sandwich.2 14,
       extraOutDeg3306_printedAppC, extraInDeg3306_printedAppC_14]; norm_num

/-- Deleting vertex `16` from `printedAppCDigraph` satisfies `W(D) - W(D \ 16) = -1`. -/
theorem printedAppCDigraph_totalDist_sub_16 :
    (totalDist printedAppCDigraph : ℤ) - (totalDist (deleteVert printedAppCDigraph 16) : ℤ) = -1 :=
  by rw [totalDist_sub_deleteVert_sandwich3306 printedAppC_sandwich.1 printedAppC_sandwich.2 16,
       extraOutDeg3306_printedAppC, extraInDeg3306_printedAppC_16]; norm_num

/-- `printedAppCDigraph` is not a Šoltés' digraph because `W(D) ≠ W(D \ 14)`. -/
theorem not_isSoltesDigraph_printedAppCDigraph : ¬ IsSoltesDigraph printedAppCDigraph := fun h ↦ by
  have := (isSoltesDigraph_iff.mp h).2.2.2 14; have := printedAppCDigraph_totalDist_sub_14; omega

private lemma noNegOne_adj_bound {u v : ZMod 3306} (h : printedAppCDigraphNoNegOne.Adj u v) :
    ∃ k ∈ circulantMax3306, v = u + (k : ZMod 3306) :=
  let ⟨k, hk, hv⟩ := h; ⟨k, jumpSet_sub_max hk, hv⟩
private lemma noNegOne_min_adj {u : ZMod 3306} {k : ℕ} (hk : k ∈ circulantMin3306) :
    printedAppCDigraphNoNegOne.Adj u (u + (k : ZMod 3306)) := ⟨k, min_sub_jumpSet u hk, rfl⟩
private lemma noNegOne_walk_mul {m : ℕ} (hm : m ∈ circulantMin3306) (k : ℕ) (x : ZMod 3306) :
    ReflTransGen printedAppCDigraphNoNegOne.Adj x (x + ((m * k : ℕ) : ZMod 3306)) := by
  induction k with
  | zero => rw [mul_zero, Nat.cast_zero, add_zero]
  | succ k ih =>
    rw [show x + ((m * (k + 1) : ℕ) : ZMod 3306) = (x + ((m * k : ℕ) : ZMod 3306)) + m by
      push_cast; ring]
    exact ih.tail (noNegOne_min_adj hm)

/-- `printedAppCDigraphNoNegOne` is strongly connected. -/
theorem noNegOne_stronglyConnected : printedAppCDigraphNoNegOne.IsStronglyConnected := by
  intro u w; let t := (w - u).val
  have ht : w = u + (t : ZMod 3306) := by dsimp only [t]; rw [ZMod.natCast_zmod_val]; ring
  have hmod : (23 * t + 22 * (3305 * t) : ℕ) ≡ t [MOD 3306] := by
    rw [show 23 * t + 22 * (3305 * t) = t + 22 * 3306 * t by ring, Nat.modEq_iff_dvd]
    exact ⟨-22 * (t : ℤ), by push_cast; ring⟩
  rw [ht, ← (ZMod.natCast_eq_natCast_iff _ _ 3306).mpr hmod, Nat.cast_add, ← add_assoc]
  exact (noNegOne_walk_mul (by decide) t u).trans (noNegOne_walk_mul (by decide) (3305 * t) _)

private lemma val_pos_of_ne_zero {x : ZMod 3306} (hx : x ≠ 0) : 0 < x.val :=
  Nat.pos_of_ne_zero fun h0 ↦ hx (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])
private lemma noNegOne_walk_val_bound {a b : ZMod 3306}
    (p : TauCeti.ArrowWalk printedAppCDigraphNoNegOne.AdjHom a b) :
    b.val + 3306 ≤ a.val + 23 * p.length ∨ (a.val ≤ b.val ∧ b.val ≤ a.val + 23 * p.length) := by
  induction p with | nil => exact .inr ⟨le_rfl, by simp⟩ | @cons c d q e ih =>
    obtain ⟨k, hk, hcd⟩ := noNegOne_adj_bound e.down
    have hk23 := mem_max_le23 k hk; have hc_lt := c.val_lt
    have hdv : d.val = (c.val + k) % 3306 := by
      rw [hcd, show c + (k : ZMod 3306) = ((c.val + k : ℕ) : ZMod 3306) by
        rw [Nat.cast_add, ZMod.natCast_zmod_val], ZMod.val_natCast]
    change d.val + 3306 ≤ a.val + 23 * (TauCeti.ArrowWalk.length q + 1) ∨
      (a.val ≤ d.val ∧ d.val ≤ a.val + 23 * (TauCeti.ArrowWalk.length q + 1))
    rcases ih with hwrap | ⟨hac, hca⟩ <;> omega
private lemma noNegOne_dist_zero_lb (x : ZMod 3306) :
    x.val ≤ 23 * printedAppCDigraphNoNegOne.dist 0 x := by
  obtain ⟨p, -, hplen⟩ := noNegOne_stronglyConnected.exists_isPath_length_eq_dist 0 x
  have h := noNegOne_walk_val_bound p
  change x.val + 3306 ≤ 0 + 23 * p.length ∨ (0 ≤ x.val ∧ x.val ≤ 0 + 23 * p.length) at h; omega
private lemma noNegOne_dist_to_zero_lb (x : ZMod 3306) (hx : x ≠ 0) :
    3306 - x.val ≤ 23 * printedAppCDigraphNoNegOne.dist x 0 := by
  obtain ⟨p, -, hplen⟩ := noNegOne_stronglyConnected.exists_isPath_length_eq_dist x 0
  have h := noNegOne_walk_val_bound p
  change 0 + 3306 ≤ x.val + 23 * p.length ∨ (x.val ≤ 0 ∧ 0 ≤ x.val + 23 * p.length) at h
  have := val_pos_of_ne_zero hx; omega
private lemma noNegOne_wrap_dist_lb {u w : ZMod 3306} (hwu : w.val < u.val) :
    3306 + w.val - u.val ≤ 23 * printedAppCDigraphNoNegOne.dist u w := by
  obtain ⟨p, -, hplen⟩ := noNegOne_stronglyConnected.exists_isPath_length_eq_dist u w
  rcases noNegOne_walk_val_bound p with hwrap | ⟨huw, _⟩ <;> omega
private abbrev NonZero3306 := {x : ZMod 3306 // x ≠ 0}
private abbrev noNegOneDel0 := deleteVert printedAppCDigraphNoNegOne 0
private lemma walk_split_pred_zero {x y : ZMod 3306} (hx : x ≠ 0)
    (p : TauCeti.ArrowWalk printedAppCDigraphNoNegOne.AdjHom x y) :
    (∃ hy : y ≠ 0, noNegOneDel0.edist ⟨x, hx⟩ ⟨y, hy⟩ ≤ p.length) ∨
      ∃ a : NonZero3306, printedAppCDigraphNoNegOne.Adj a.1 0 ∧
        noNegOneDel0.edist ⟨x, hx⟩ a + 1 + printedAppCDigraphNoNegOne.edist 0 y ≤ p.length := by
  induction p with | nil => exact .inl ⟨hx, by simp⟩ | @cons c d q e ih =>
    rw [show TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.cons q e) =
      TauCeti.ArrowWalk.length q + 1 from rfl, Nat.cast_add, Nat.cast_one]
    rcases ih with ⟨hc, hdel⟩ | ⟨a, ha0, hvia0⟩
    · by_cases hd : d = 0
      · subst hd; refine .inr ⟨⟨c, hc⟩, e.down, ?_⟩
        rw [Digraph.edist_self, add_zero]; exact add_le_add hdel le_rfl
      · exact .inl ⟨hd, (Digraph.edist_triangle _ _ ⟨c, hc⟩ _).trans
          (add_le_add hdel (Digraph.edist_le_of_adj ((deleteVert_adj _ 0 _ _).mpr e.down)))⟩
    · exact .inr ⟨a, ha0, (add_le_add le_rfl (Digraph.edist_triangle _ _ c _)).trans
        ((by ac_rfl : _ = (noNegOneDel0.edist ⟨x, hx⟩ a + 1 + printedAppCDigraphNoNegOne.edist 0 c)
          + printedAppCDigraphNoNegOne.edist c d).trans_le
          (add_le_add hvia0 (Digraph.edist_le_of_adj e.down)))⟩
private lemma exists_succ_zero_aux {y : ZMod 3306}
    (p : TauCeti.ArrowWalk printedAppCDigraphNoNegOne.AdjHom 0 y) :
    y = 0 ∨ ∃ b : NonZero3306, printedAppCDigraphNoNegOne.Adj 0 b.1 ∧
      ∀ hy : y ≠ 0, noNegOneDel0.edist b ⟨y, hy⟩ + 1 ≤ p.length := by
  induction p with | nil => exact .inl rfl | @cons c d q e ih =>
    rw [show TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.cons q e) =
      TauCeti.ArrowWalk.length q + 1 from rfl, Nat.cast_add, Nat.cast_one]
    by_cases hd : d = 0
    · exact .inl hd
    · right; by_cases hc : c = 0
      · subst hc; refine ⟨⟨d, hd⟩, e.down, fun _ ↦ ?_⟩
        simp only [Digraph.edist_self, zero_add]; exact le_add_self
      · obtain ⟨b, h0b, hbc⟩ := ih.resolve_left hc
        exact ⟨b, h0b, fun hd' ↦ (add_le_add (Digraph.edist_triangle _ _ ⟨c, hc⟩ _) le_rfl).trans
          ((by ac_rfl : _ = (noNegOneDel0.edist b ⟨c, hc⟩ + 1) +
            noNegOneDel0.edist ⟨c, hc⟩ ⟨d, hd'⟩).trans_le
            (add_le_add (hbc hc) (Digraph.edist_le_of_adj ((deleteVert_adj _ 0 _ _).mpr e.down))))⟩
private lemma noNegOne_bypass_cases (k₁ : ℕ) (hk₁ : k₁ ∈ circulantMax3306)
    (k₂ : ℕ) (hk₂ : k₂ ∈ circulantS₁) :
    (k₁ = 2 ∧ k₂ = 9) ∨ (k₁ = 9 ∧ k₂ = 2) ∨ (k₁ = 7 ∧ (k₂ = 2 ∨ k₂ = 4)) ∨
    k₁ + k₂ ∈ circulantMin3306 ∨
    (∃ c₁ ∈ circulantMin3306, c₁ ≠ k₁ ∧ c₁ ≤ k₁ + k₂ ∧ k₁ + k₂ - c₁ ∈ circulantMin3306) ∨
    (∃ c₁ ∈ circulantMin3306, ∃ c₂ ∈ circulantMin3306, c₁ ≠ k₁ ∧ c₁ + c₂ ≠ k₁ ∧
      c₁ + c₂ ≤ k₁ + k₂ ∧ k₁ + k₂ - c₁ - c₂ ∈ circulantMin3306) := by decide +revert
private lemma edist_del0_le3_2 {a b : NonZero3306} {x : ZMod 3306} (hx : x ≠ 0)
    (h1 : printedAppCDigraphNoNegOne.Adj a.1 x)
    (h2 : printedAppCDigraphNoNegOne.Adj x b.1) : noNegOneDel0.edist a b ≤ 3 :=
  (Digraph.edist_triangle _ _ ⟨x, hx⟩ _).trans
    ((add_le_add (Digraph.edist_le_of_adj ((deleteVert_adj _ 0 _ _).mpr h1))
      (Digraph.edist_le_of_adj ((deleteVert_adj _ 0 _ _).mpr h2))).trans (by norm_num))
private lemma edist_del0_le3_3 {a b : NonZero3306} {x y : ZMod 3306} (hx : x ≠ 0) (hy : y ≠ 0)
    (h1 : printedAppCDigraphNoNegOne.Adj a.1 x) (h2 : printedAppCDigraphNoNegOne.Adj x y)
    (h3 : printedAppCDigraphNoNegOne.Adj y b.1) : noNegOneDel0.edist a b ≤ 3 :=
  (Digraph.edist_triangle _ _ ⟨x, hx⟩ _).trans ((add_le_add
    (Digraph.edist_le_of_adj ((deleteVert_adj _ 0 _ _).mpr h1))
    ((Digraph.edist_triangle _ _ ⟨y, hy⟩ _).trans (add_le_add
      (Digraph.edist_le_of_adj ((deleteVert_adj _ 0 _ _).mpr h2))
      (Digraph.edist_le_of_adj ((deleteVert_adj _ 0 _ _).mpr h3))))).trans (by norm_num))
private lemma add_natCast_ne_zero {a : ZMod 3306} {k c : ℕ} (ha0 : (0 : ZMod 3306) = a + k)
    (hk : k < 3306) (hc : c < 3306) (hne : c ≠ k) : a + (c : ZMod 3306) ≠ 0 := fun h0 ↦ by
  have hv := congrArg ZMod.val (by linear_combination h0 + ha0 : (c : ZMod 3306) = k)
  rw [ZMod.val_natCast_of_lt hc, ZMod.val_natCast_of_lt hk] at hv; exact hne hv
private lemma edist_bypass_zero_le_three (a b : NonZero3306)
    (ha : printedAppCDigraphNoNegOne.Adj a.1 0) (hb : printedAppCDigraphNoNegOne.Adj 0 b.1) :
    noNegOneDel0.edist a b ≤ 3 := by
  obtain ⟨k₁, hk₁_J, ha0⟩ := ha; obtain ⟨k₂, hk₂_J, hb0⟩ := hb
  have hk₁ : k₁ ∈ circulantMax3306 := jumpSet_sub_max hk₁_J
  have hk₂ : k₂ ∈ circulantS₁ := by
    rwa [show printedAppCJumpSet 0 = circulantS₁ by decide] at hk₂_J
  have hab : b.1 = a.1 + ((k₁ + k₂ : ℕ) : ZMod 3306) := by push_cast; linear_combination hb0 + ha0
  rcases noNegOne_bypass_cases k₁ hk₁ k₂ hk₂ with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | hsum |
      ⟨c₁, hc₁, hne₁, hle₁, hc₂⟩ | ⟨c₁, hc₁, c₂, hc₂, hne₁, hne₂, hle₁₂, hc₃⟩
  · have ha' : a.1 = 3304 := (by linear_combination -ha0 : a.1 = 0 - (2 : ZMod 3306)).trans
      (by decide)
    exact edist_del0_le3_2 (x := 5) (by decide)
      (by rw [ha']; exact ⟨7, by dsimp only [printedAppCJumpSet]; decide, by decide⟩)
      (by rw [hb0.trans (by decide : (0 : ZMod 3306) + (9 : ℕ) = 9)]
          exact ⟨4, by dsimp only [printedAppCJumpSet]; decide, by decide⟩)
  · have ha' : a.1 = 3297 := (by linear_combination -ha0 : a.1 = 0 - (9 : ZMod 3306)).trans
      (by decide)
    exact edist_del0_le3_2 (x := 3301) (by decide)
      (by rw [ha']; exact ⟨4, by dsimp only [printedAppCJumpSet]; decide, by decide⟩)
      (by rw [hb0.trans (by decide : (0 : ZMod 3306) + (2 : ℕ) = 2)]
          exact ⟨7, by dsimp only [printedAppCJumpSet]; decide, by decide⟩)
  · exfalso
    have ha' : a.1 = 3299 := (by linear_combination -ha0 : a.1 = 0 - (7 : ZMod 3306)).trans
      (by decide)
    rw [ha'] at hk₁_J; revert hk₁_J; dsimp only [printedAppCJumpSet]; decide
  · exact (Digraph.edist_le_of_adj ((deleteVert_adj _ 0 _ _).mpr
      (hab ▸ noNegOne_min_adj hsum))).trans (by norm_num)
  · refine edist_del0_le3_2 (add_natCast_ne_zero ha0 (mem_max_lt hk₁)
      (mem_max_lt (min_sub_max3306 c₁ hc₁)) hne₁) (noNegOne_min_adj hc₁) ?_
    rw [hab, show k₁ + k₂ = c₁ + (k₁ + k₂ - c₁) by omega, Nat.cast_add, ← add_assoc]
    exact noNegOne_min_adj hc₂
  · have := mem_max_le23 c₁ (min_sub_max3306 c₁ hc₁)
    have := mem_max_le23 c₂ (min_sub_max3306 c₂ hc₂)
    refine edist_del0_le3_3 (x := a.1 + c₁) (y := a.1 + ((c₁ + c₂ : ℕ) : ZMod 3306))
      (add_natCast_ne_zero ha0 (mem_max_lt hk₁) (by omega) hne₁)
      (add_natCast_ne_zero ha0 (mem_max_lt hk₁) (by omega) hne₂) (noNegOne_min_adj hc₁)
      (by rw [Nat.cast_add, ← add_assoc]; exact noNegOne_min_adj hc₂) ?_
    conv_rhs =>
      rw [hab, show k₁ + k₂ = (c₁ + c₂) + (k₁ + k₂ - c₁ - c₂) by omega, Nat.cast_add, ← add_assoc]
    exact noNegOne_min_adj hc₃
private lemma dist_le_of_edist_le_nat {V : Type*} {G : Digraph V} {u w : V} {n : ℕ}
    (h : G.edist u w ≤ n) : G.dist u w ≤ n := by
  rw [Digraph.dist_def]
  exact (ENat.toNat_le_toNat h (ENat.natCast_ne_top n)).trans_eq (ENat.toNat_natCast n)
private lemma noNegOne_detour_bound (u w : NonZero3306) :
    noNegOneDel0.dist u w ≤ printedAppCDigraphNoNegOne.dist u.1 w.1 + 1 := by
  obtain ⟨p, -, hplen⟩ := noNegOne_stronglyConnected.exists_isPath_length_eq_dist u.1 w.1
  rcases walk_split_pred_zero u.2 p with ⟨_, hdel⟩ | ⟨a, ha0, hvia0⟩
  · rw [hplen] at hdel; exact (dist_le_of_edist_le_nat hdel).trans (Nat.le_succ _)
  · obtain ⟨p₂, -, hp₂⟩ := noNegOne_stronglyConnected.exists_isPath_length_eq_dist 0 w.1
    obtain ⟨b, h0b, hbw⟩ := (exists_succ_zero_aux p₂).resolve_left w.2
    have hvia0' : noNegOneDel0.edist u a + 1 + p₂.length ≤
        printedAppCDigraphNoNegOne.dist u.1 w.1 := by
      rwa [← noNegOne_stronglyConnected.natCast_dist_eq_edist 0 w.1, ← hp₂, hplen] at hvia0
    have hed2 : noNegOneDel0.edist u w + 2 ≤
        ((printedAppCDigraphNoNegOne.dist u.1 w.1 + 3 : ℕ) : ℕ∞) :=
      (add_le_add ((Digraph.edist_triangle _ _ a _).trans
      (add_le_add le_rfl (Digraph.edist_triangle _ _ b _))) (by norm_num : (2 : ℕ∞) ≤ 1 + 1)).trans
        ((by ac_rfl : _ = (noNegOneDel0.edist u a + 1 + (noNegOneDel0.edist b w + 1)) +
          noNegOneDel0.edist a b).trans_le ((add_le_add ((add_le_add le_rfl (hbw w.2)).trans hvia0')
            (edist_bypass_zero_le_three a b ha0 h0b)).trans_eq (by push_cast; rfl)))
    have htop := ne_top_of_le_ne_top (ENat.natCast_ne_top _) (le_self_add.trans hed2)
    rw [Digraph.dist_def]; rw [← ENat.natCast_toNat htop] at hed2
    have : (noNegOneDel0.edist u w).toNat + 2 ≤ printedAppCDigraphNoNegOne.dist u.1 w.1 + 3 := by
      exact_mod_cast hed2
    omega
private lemma natCast_ne_zero_of_mod_ne_zero {n : ℕ} (h : n % 3306 ≠ 0) : (n : ZMod 3306) ≠ 0 :=
  fun h0 ↦ h (by simpa using congrArg ZMod.val h0)
private lemma edist_end {s : ℕ} {v w : NonZero3306} (hv : (s : ZMod 3306) = v.1)
    (hsw : (s : ZMod 3306) = w.1) : noNegOneDel0.edist v w ≤ (0 : ℕ) := by
  rw [Subtype.ext (hv.symm.trans hsw)]; simp
private lemma edist_block {m : ℕ} (hm : m ∈ circulantMin3306) :
    ∀ (n s : ℕ) {u w : NonZero3306} {k : ℕ}, (s : ZMod 3306) = u.1 →
      (∀ i ≤ n, (s + m * i) % 3306 ≠ 0) →
      (∀ v : NonZero3306, ((s + m * n : ℕ) : ZMod 3306) = v.1 → noNegOneDel0.edist v w ≤ k) →
      noNegOneDel0.edist u w ≤ (n + k : ℕ)
  | 0, s, u, _, _, hu, _, hrest => by simpa using hrest u (by simpa using hu)
  | n + 1, s, u, w, k, hu, havoid, hrest => by
    let u₁ : NonZero3306 := ⟨((s + m : ℕ) : ZMod 3306),
      natCast_ne_zero_of_mod_ne_zero (by simpa using havoid 1 (by omega))⟩
    have hadj : noNegOneDel0.Adj u u₁ := by
      rw [deleteVert_adj, ← hu]; dsimp only [u₁]; rw [Nat.cast_add]; exact noNegOne_min_adj hm
    have ih := edist_block hm n (s + m) (u := u₁) (w := w) (k := k) rfl
      (fun i hi ↦ by
        simpa [show s + m + m * i = s + m * (i + 1) by ring] using havoid (i + 1) (by omega))
      (fun v hv ↦ hrest v (by rw [← hv]; congr 1; ring))
    exact (Digraph.edist_triangle _ _ u₁ _).trans
      ((add_le_add (Digraph.edist_le_of_adj hadj) ih).trans_eq (by push_cast; ac_rfl))
private lemma noNegOne_regionA_le {u w : NonZero3306} (huw : u.1.val ≤ w.1.val)
    (hgap : w.1.val - u.1.val ∉ ({1, 3, 5, 7, 9, 11} : Finset ℕ)) :
    noNegOneDel0.dist u w ≤ printedAppCDigraphNoNegOne.dist u.1 w.1 := by
  let Δ := w.1.val - u.1.val; have hupos := val_pos_of_ne_zero u.2; have hwlt := w.1.val_lt
  have hwend : ∀ t : ℕ, t = w.1.val → (t : ZMod 3306) = w.1 :=
    fun _ ht ↦ ht ▸ ZMod.natCast_zmod_val w.1
  have hex : ∃ len : ℕ, 23 * len ≤ Δ + 370 ∧ noNegOneDel0.edist u w ≤ len := by
    by_cases hev : Δ % 2 = 0
    · exact ⟨Δ / 22 + ((Δ % 22) / 2 + 0), by omega,
        edist_block (m := 22) (by decide) (Δ / 22) u.1.val (ZMod.natCast_zmod_val u.1)
          (fun _ _ ↦ by omega) fun v₁ hv₁ ↦
        edist_block (m := 2) (by decide) ((Δ % 22) / 2) _ hv₁ (fun _ _ ↦ by omega) fun v₂ hv₂ ↦
        edist_end hv₂ (hwend _ (by omega))⟩
    · have h13 : 13 ≤ Δ := by
        by_contra h
        exact hgap ((by decide : ∀ d ∈ Finset.range 13, d % 2 = 1 →
          d ∈ ({1, 3, 5, 7, 9, 11} : Finset ℕ)) Δ (Finset.mem_range.mpr (by omega)) (by omega))
      exact ⟨1 + ((Δ - 13) / 22 + (((Δ - 13) % 22) / 2 + 0)), by omega,
        edist_block (m := 13) (by decide) 1 u.1.val (ZMod.natCast_zmod_val u.1)
          (fun _ _ ↦ by rw [Nat.mod_eq_of_lt (by omega)]; omega) fun v₁ hv₁ ↦
        edist_block (m := 22) (by decide) ((Δ - 13) / 22) _ hv₁
          (fun _ _ ↦ by rw [Nat.mod_eq_of_lt (by omega)]; omega) fun v₂ hv₂ ↦
        edist_block (m := 2) (by decide) (((Δ - 13) % 22) / 2) _ hv₂
          (fun _ _ ↦ by rw [Nat.mod_eq_of_lt (by omega)]; omega) fun v₃ hv₃ ↦
        edist_end hv₃ (hwend _ (by omega))⟩
  obtain ⟨len, h23, hed⟩ := hex
  obtain ⟨p, -, hplen⟩ := noNegOne_stronglyConnected.exists_isPath_length_eq_dist u.1 w.1
  rcases walk_split_pred_zero u.2 p with ⟨_, hdel⟩ | ⟨a, ha0, hvia0⟩
  · rw [hplen] at hdel; exact dist_le_of_edist_le_nat hdel
  · exfalso
    have hvia : printedAppCDigraphNoNegOne.edist u.1 0 + printedAppCDigraphNoNegOne.edist 0 w.1 ≤
        p.length := le_trans (add_le_add ((Digraph.edist_triangle _ _ a.1 _).trans
      (add_le_add (edist_le_edist_deleteVert _ 0 u a) (Digraph.edist_le_of_adj ha0))) le_rfl) hvia0
    rw [← noNegOne_stronglyConnected.natCast_dist_eq_edist u.1 0,
      ← noNegOne_stronglyConnected.natCast_dist_eq_edist 0 w.1, hplen] at hvia
    have h1 : printedAppCDigraphNoNegOne.dist u.1 0 + printedAppCDigraphNoNegOne.dist 0 w.1 ≤
        printedAppCDigraphNoNegOne.dist u.1 w.1 := by exact_mod_cast hvia
    have h2 := dist_le_of_edist_le_nat ((edist_le_edist_deleteVert _ 0 u w).trans hed)
    have := noNegOne_dist_to_zero_lb u.1 u.2; have := noNegOne_dist_zero_lb w.1; omega
private lemma natCast_3306_add_val (x : ZMod 3306) : ((3306 + x.val : ℕ) : ZMod 3306) = x := by
  rw [Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
private lemma noNegOne_wrap_le {u w : NonZero3306} (hwu : w.1.val < u.1.val)
    (hΔ : 484 < 3306 + w.1.val - u.1.val)
    (hdvd : ¬ (23 ∣ (3306 - u.1.val)) ∨ ¬ (23 ∣ w.1.val)) :
    noNegOneDel0.dist u w ≤ printedAppCDigraphNoNegOne.dist u.1 w.1 := by
  let Δ := 3306 + w.1.val - u.1.val; let q := (Δ + 22) / 23; let s := 23 * q - Δ; let r := q - s
  have := val_pos_of_ne_zero u.2; have := u.1.val_lt; have := val_pos_of_ne_zero w.2
  have hsr : 22 * s + 23 * r = Δ ∧ s + r = q ∧ s ≤ 22 ∧ 1 ≤ r := by omega
  have hwend : ∀ t : ℕ, t = 3306 + w.1.val → (t : ZMod 3306) = w.1 :=
    fun _ ht ↦ ht ▸ natCast_3306_add_val w.1
  have hlb := noNegOne_wrap_dist_lb hwu
  refine (dist_le_of_edist_le_nat (n := q) ?_).trans (by omega)
  rcases hdvd with hdvd | hdvd
  · by_cases hhit : ∃ j ≤ s, u.1.val + 23 * r + 22 * j = 3306
    · obtain ⟨j₀, hj₀, hit₀⟩ := hhit; rw [show q = (r - 1) + (s + (1 + 0)) by omega]
      exact edist_block (m := 23) (by decide) (r - 1) u.1.val (ZMod.natCast_zmod_val u.1)
        (fun i _ _ ↦ hdvd ⟨i, by omega⟩) fun v₁ hv₁ ↦
        edist_block (m := 22) (by decide) s _ hv₁ (fun _ _ ↦ by omega) fun v₂ hv₂ ↦
        edist_block (m := 23) (by decide) 1 _ hv₂ (fun _ _ ↦ by omega) fun v₃ hv₃ ↦
        edist_end hv₃ (hwend _ (by omega))
    · rw [show q = r + (s + 0) by omega]
      exact edist_block (m := 23) (by decide) r u.1.val (ZMod.natCast_zmod_val u.1)
        (fun i _ _ ↦ hdvd ⟨i, by omega⟩) fun v₁ hv₁ ↦
        edist_block (m := 22) (by decide) s _ hv₁ (fun j hj _ ↦ hhit ⟨j, hj, by omega⟩) fun v₂ hv₂ ↦
        edist_end hv₂ (hwend _ (by omega))
  · by_cases hhit : ∃ i ≤ s, u.1.val + 22 * i = 3306
    · obtain ⟨i₀, hi₀, hit₀⟩ := hhit; rw [show q = 1 + (s + ((r - 1) + 0)) by omega]
      exact edist_block (m := 23) (by decide) 1 u.1.val (ZMod.natCast_zmod_val u.1)
        (fun _ _ ↦ by omega) fun v₁ hv₁ ↦
        edist_block (m := 22) (by decide) s _ hv₁ (fun _ _ ↦ by omega) fun v₂ hv₂ ↦
        edist_block (m := 23) (by decide) (r - 1) _ hv₂
          (fun k _ _ ↦ hdvd ⟨r - (k + 1), by omega⟩) fun v₃ hv₃ ↦
        edist_end hv₃ (hwend _ (by omega))
    · rw [show q = s + (r + 0) by omega]
      exact edist_block (m := 22) (by decide) s u.1.val (ZMod.natCast_zmod_val u.1)
        (fun i hi _ ↦ hhit ⟨i, hi, by omega⟩) fun v₁ hv₁ ↦
        edist_block (m := 23) (by decide) r _ hv₁ (fun j _ _ ↦ hdvd ⟨r - j, by omega⟩) fun v₂ hv₂ ↦
        edist_end hv₂ (hwend _ (by omega))
private lemma card_filter_le_of_injOn (p : NonZero3306 → Prop) [DecidablePred p]
    (t : Finset ℕ) (f : NonZero3306 → ℕ) {c : ℕ} (ht : t.card ≤ c)
    (hmaps : ∀ u : NonZero3306, p u → f u ∈ t)
    (hinj : ∀ a b : NonZero3306, p a → p b → f a = f b → a = b) :
    (Finset.univ.filter p).card ≤ c :=
  (Finset.card_le_card_of_injOn f
    (fun u hu ↦ Finset.mem_coe.mpr (hmaps u (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2))
    (fun a ha b hb h ↦ hinj a b (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2 h)).trans ht
private lemma card_filter_val_Icc_le (p : NonZero3306 → Prop) [DecidablePred p] (a b c : ℕ)
    (hsub : ∀ u : NonZero3306, p u → a ≤ u.1.val ∧ u.1.val ≤ b) (hc : b + 1 - a ≤ c) :
    (Finset.univ.filter p).card ≤ c :=
  card_filter_le_of_injOn p (Finset.Icc a b) (fun u ↦ u.1.val) (by rw [Nat.card_Icc]; exact hc)
    (fun u hp ↦ Finset.mem_Icc.mpr (hsub u hp))
    (fun _ _ _ _ heq ↦ Subtype.ext (ZMod.val_injective 3306 heq))
private lemma card_dvd23_le :
    (Finset.univ.filter fun w : NonZero3306 ↦ 23 ∣ w.1.val).card ≤ 143 :=
  card_filter_le_of_injOn _ (Finset.Icc 1 143) (fun w ↦ w.1.val / 23) (by rw [Nat.card_Icc])
    (fun w ⟨_, hq⟩ ↦ by
      have := val_pos_of_ne_zero w.2; have := w.1.val_lt; rw [Finset.mem_Icc]; omega)
    (fun a b ⟨_, _⟩ ⟨_, _⟩ heq ↦ Subtype.ext (ZMod.val_injective 3306 (by omega)))
private lemma sum_boole_prod_le (p q : NonZero3306 → Prop) [DecidablePred p] [DecidablePred q]
    {cp cq : ℕ} (hp : (Finset.univ.filter p).card ≤ cp) (hq : (Finset.univ.filter q).card ≤ cq) :
    (∑ u : NonZero3306, ∑ w : NonZero3306, (if p u ∧ q w then (1 : ℤ) else 0)) ≤ (cp : ℤ) * cq := by
  have hw : ∀ u : NonZero3306, (∑ w : NonZero3306, (if p u ∧ q w then (1 : ℤ) else 0)) =
      (if p u then 1 else 0) * ((Finset.univ.filter q).card : ℤ) := fun u ↦ by
    by_cases hpu : p u
    · simp only [hpu, true_and, ↓reduceIte, one_mul, Finset.sum_boole]
    · simp only [hpu, false_and, ↓reduceIte, Finset.sum_const_zero, zero_mul]
  simp_rw [hw, ← Finset.sum_mul, Finset.sum_boole]
  exact mul_le_mul (Nat.cast_le.mpr hp) (Nat.cast_le.mpr hq) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
private lemma sum_val_zmod3306 : ∑ x : ZMod 3306, x.val = 5463165 := by
  have heq : (∑ x : ZMod 3306, x.val) = ∑ i ∈ Finset.range 3306, i :=
    Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
      (fun _ _ _ _ h ↦ ZMod.val_injective 3306 h)
      (fun i hi ↦ ⟨(i : ZMod 3306), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩) (fun _ _ ↦ rfl)
  exact heq.trans ((Finset.sum_range_id 3306).trans (by norm_num))
private lemma outTransmission_lb_of_dist_lb (D : Digraph (ZMod 3306))
    (h : ∀ x : ZMod 3306, x.val ≤ 23 * D.dist 0 x) : 237529 ≤ outTransmission D 0 := by
  have hout_sum : ∑ x : ZMod 3306, x.val ≤ 23 * outTransmission D 0 := by
    rw [outTransmission_def, Finset.mul_sum]; exact Finset.sum_le_sum fun x _ ↦ h x
  rw [sum_val_zmod3306] at hout_sum; omega
private lemma inTransmission_lb_of_dist_lb (D : Digraph (ZMod 3306))
    (h : ∀ x : ZMod 3306, x ≠ 0 → 3306 - x.val ≤ 23 * D.dist x 0) :
    237529 ≤ inTransmission D 0 := by
  have hneg : (∑ x : ZMod 3306, (-x).val) = ∑ x : ZMod 3306, x.val :=
    Equiv.sum_comp (Equiv.neg (ZMod 3306)) ZMod.val
  have hin_sum : ∑ x : ZMod 3306, x.val ≤ 23 * inTransmission D 0 := by
    rw [← hneg, inTransmission_def, Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [ZMod.neg_val]; split_ifs with hx
    · exact Nat.zero_le _
    · exact h x hx
  rw [sum_val_zmod3306] at hin_sum; omega
private abbrev detP₁ (u w : NonZero3306) : Prop :=
  u.1.val ≤ w.1.val ∧ w.1.val - u.1.val ∈ ({1, 3, 5, 7, 9, 11} : Finset ℕ)
private abbrev detP₂ (u w : NonZero3306) : Prop := 2823 ≤ u.1.val ∧ w.1.val ≤ 483
private abbrev detP₃ (u w : NonZero3306) : Prop := 23 ∣ (3306 - u.1.val) ∧ 23 ∣ w.1.val
private lemma noNegOne_detour_sum_ub :
    (∑ u : NonZero3306, ∑ w : NonZero3306,
      ((noNegOneDel0.dist u w : ℤ) - (printedAppCDigraphNoNegOne.dist u.1 w.1 : ℤ))) ≤ 273568 := by
  have hpt : ∀ u w : NonZero3306,
      ((noNegOneDel0.dist u w : ℤ) - (printedAppCDigraphNoNegOne.dist u.1 w.1 : ℤ)) ≤
      (if detP₁ u w then 1 else 0) + (if detP₂ u w then 1 else 0) +
        (if detP₃ u w then 1 else 0) := by
    intro u w; have h1 := noNegOne_detour_bound u w
    by_cases huw : u.1.val ≤ w.1.val
    · by_cases hg : w.1.val - u.1.val ∈ ({1, 3, 5, 7, 9, 11} : Finset ℕ)
      · simp only [detP₁, huw, hg, and_self, ↓reduceIte]; split_ifs <;> omega
      · have := noNegOne_regionA_le huw hg; split_ifs <;> omega
    · by_cases h484 : 484 < 3306 + w.1.val - u.1.val
      · by_cases hd3 : detP₃ u w
        · split_ifs <;> omega
        · have := noNegOne_wrap_le (by omega) h484 (not_and_or.mp hd3); split_ifs <;> omega
      · have hw483 : w.1.val ≤ 483 := by have := u.1.val_lt; omega
        have hu2823 : 2823 ≤ u.1.val := by have := val_pos_of_ne_zero w.2; omega
        simp only [detP₂, hu2823, hw483, and_self, ↓reduceIte]; split_ifs <;> omega
  have hsum1 : (∑ u : NonZero3306, ∑ w : NonZero3306,
      (if detP₁ u w then (1 : ℤ) else 0)) ≤ 19830 := by
    have hrow : ∀ u : NonZero3306,
        (∑ w : NonZero3306, (if detP₁ u w then (1 : ℤ) else 0)) ≤ 6 := fun u ↦ by
      rw [Finset.sum_boole]
      exact_mod_cast card_filter_le_of_injOn (detP₁ u) {1, 3, 5, 7, 9, 11}
        (fun w ↦ w.1.val - u.1.val) (by decide) (fun _ h ↦ h.2) fun a b ha hb heq ↦
        Subtype.ext (ZMod.val_injective 3306 (by have := ha.1; have := hb.1; omega))
    have hcard_u : (Finset.univ : Finset NonZero3306).card ≤ 3305 := by
      rw [← Finset.filter_true (Finset.univ : Finset NonZero3306)]
      exact card_filter_val_Icc_le (fun _ ↦ True) 1 3305 3305
        (fun u _ ↦ ⟨val_pos_of_ne_zero u.2, Nat.le_sub_one_of_lt u.1.val_lt⟩) (by norm_num)
    exact (Finset.sum_le_sum fun u _ ↦ hrow u).trans ((by rw [Finset.sum_const, nsmul_eq_mul] :
      _ = ((Finset.univ : Finset NonZero3306).card : ℤ) * 6).trans_le
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_u) (by norm_num)).trans (by norm_num)))
  have hsum2 : (∑ u : NonZero3306, ∑ w : NonZero3306,
      (if detP₂ u w then (1 : ℤ) else 0)) ≤ 233289 :=
    (sum_boole_prod_le _ _
      (card_filter_val_Icc_le _ 2823 3305 483
        (fun u hu ↦ ⟨hu, Nat.le_sub_one_of_lt u.1.val_lt⟩) (by norm_num))
      (card_filter_val_Icc_le _ 1 483 483
        (fun w hw ↦ ⟨val_pos_of_ne_zero w.2, hw⟩) (by norm_num))).trans (by norm_num)
  have hsum3 : (∑ u : NonZero3306, ∑ w : NonZero3306,
      (if detP₃ u w then (1 : ℤ) else 0)) ≤ 20449 := by
    have hA3 := card_filter_le_of_injOn (fun u : NonZero3306 ↦ 23 ∣ (3306 - u.1.val))
      (Finset.Icc 1 143) (fun u ↦ (3306 - u.1.val) / 23) (by rw [Nat.card_Icc])
      (fun u ⟨_, _⟩ ↦ by
        have := val_pos_of_ne_zero u.2; have := u.1.val_lt; rw [Finset.mem_Icc]; omega)
      (fun a b ⟨_, _⟩ ⟨_, _⟩ heq ↦ Subtype.ext (ZMod.val_injective 3306
        (by have := a.1.val_lt; have := b.1.val_lt; omega)))
    exact (sum_boole_prod_le _ _ hA3 card_dvd23_le).trans (by norm_num)
  refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ hpt u w).trans ?_
  simp_rw [Finset.sum_add_distrib]
  exact (add_le_add (add_le_add hsum1 hsum2) hsum3).trans (by norm_num)
private lemma not_isSoltesDigraph_of_zero_bounds (D : Digraph (ZMod 3306))
    {iF : Fintype NonZero3306} (hout : 237529 ≤ outTransmission D 0)
    (hin : 237529 ≤ inTransmission D 0)
    (hdet : @Finset.sum _ _ _ (@Finset.univ _ iF) (fun u ↦ @Finset.sum _ _ _ (@Finset.univ _ iF)
      (fun w ↦ (((deleteVert D 0).dist u w : ℤ) - (D.dist u.1 w.1 : ℤ)))) ≤ 273568) :
    ¬ IsSoltesDigraph D := fun hS ↦ by
  have hW0 := (isSoltesDigraph_iff.mp hS).2.2.2 0
  have hdecomp := totalDist_sub_totalDist_deleteVert D 0
  have hconv : ∀ (i₁ i₂ : Fintype NonZero3306) (f : NonZero3306 → NonZero3306 → ℤ),
      @Finset.sum _ _ _ (@Finset.univ _ i₁) (fun u ↦ @Finset.sum _ _ _ (@Finset.univ _ i₁) (f u)) =
      @Finset.sum _ _ _ (@Finset.univ _ i₂) (fun u ↦ @Finset.sum _ _ _ (@Finset.univ _ i₂) (f u)) :=
    fun i₁ i₂ _ ↦ by rw [Subsingleton.elim i₁ i₂]
  rw [hconv _ iF] at hdecomp; linarith

/-- `printedAppCDigraphNoNegOne` is not a Šoltés' digraph (`W(D) ≠ W(D \ 0)`). -/
theorem not_isSoltesDigraph_printedAppCDigraphNoNegOne :
    ¬ IsSoltesDigraph printedAppCDigraphNoNegOne :=
  not_isSoltesDigraph_of_zero_bounds _ (outTransmission_lb_of_dist_lb _ noNegOne_dist_zero_lb)
    (inTransmission_lb_of_dist_lb _ noNegOne_dist_to_zero_lb) noNegOne_detour_sum_ub

end Papers.arxiv_2501_00102
