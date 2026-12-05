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

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import Papers.arxiv_2501_00102.Circulant3306Sandwich

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Repaired Order-3306 Asymmetric Šoltés' Digraphs (`arXiv:2501.00102v1`)

This module formalizes the degree-balance obstruction and two explicit repaired order-`3306`
oriented Šoltés' digraphs with trivial automorphism group within the sandwich
`[circulantDigraph 3306 circulantMin3306, circulantDigraph 3306 circulantMax3306]`, corresponding to
Section 1 (lines 160–164) and Appendix C (`\label{sec:app3}`, lines 373–390) of Stijn Cambie,
*"Abundancy of $z$-\v Solt\'es' digraphs"* (`arXiv:2501.00102v1`), under standard Lean axioms:

1. **Degree decomposition and degree-balance obstruction in the order-`3306` sandwich**:
   every digraph `D` containing `circulantDigraph 3306 circulantMin3306` has vertex degrees
   `D.outDegree v = 12 + extraOutDeg3306 D v` and `D.inDegree v = 12 + extraInDeg3306 D v`
   (`outDegree_eq_twelve_add_extraOutDeg3306`, `inDegree_eq_twelve_add_extraInDeg3306`). Since any
   Šoltés' digraph in `[circulantDigraph 3306 circulantMin3306, circulantDigraph 3306
   circulantMax3306]` satisfies `extraOutDeg3306 D v + extraInDeg3306 D v = 2` at every vertex `v`,
   no Šoltés' digraph in this sandwich can simultaneously have constant indegree `13` and
   nonconstant outdegree (`no_inRegular13_nonOutRegular_soltes_in_sandwich3306`).
2. **Repair 1 — Pure `{S₁, S₂, S₃}` combination (`repairedS123Digraph`)**:
   modifying the `mod 3` assignment of `{circulantS₁, circulantS₂, circulantS₃}` on the balanced
   triple `{3, 5, 7}` yields a `13`-regular (`outDegree = inDegree = 13`) oriented Šoltés' digraph
   of order `3306` with trivial automorphism group (`Subsingleton (repairedS123Digraph.Iso
   repairedS123Digraph)`) and `¬ repairedS123Digraph.IsVertexTransitive`.
3. **Repair 2 — Non-regular sandwich Šoltés' digraph (`repairedNonRegular3306Digraph`)**:
   perturbing `circulantS₁` at `{0, 7, 9}` inside the same sandwich yields a non-regular oriented
   Šoltés' digraph of order `3306` with `δ⁺ = δ⁻ = 12 < Δ⁺ = Δ⁻ = 14`, trivial automorphism group
   (`Subsingleton (repairedNonRegular3306Digraph.Iso repairedNonRegular3306Digraph)`), and
   `¬ repairedNonRegular3306Digraph.IsVertexTransitive`.

## Main declarations

- `Papers.arxiv_2501_00102.outDegree_eq_twelve_add_extraOutDeg3306`,
  `Papers.arxiv_2501_00102.inDegree_eq_twelve_add_extraInDeg3306`,
  `Papers.arxiv_2501_00102.no_inRegular13_nonOutRegular_soltes_in_sandwich3306`
- `Papers.arxiv_2501_00102.repairedS123JumpSet`,
  `Papers.arxiv_2501_00102.repairedS123Digraph`,
  `Papers.arxiv_2501_00102.repairedS123_sandwich`,
  `Papers.arxiv_2501_00102.isOriented_repairedS123Digraph`,
  `Papers.arxiv_2501_00102.outDegree_repairedS123Digraph`,
  `Papers.arxiv_2501_00102.inDegree_repairedS123Digraph`,
  `Papers.arxiv_2501_00102.isSoltesDigraph_repairedS123Digraph`,
  `Papers.arxiv_2501_00102.subsingleton_iso_repairedS123Digraph`,
  `Papers.arxiv_2501_00102.not_isVertexTransitive_repairedS123Digraph`
- `Papers.arxiv_2501_00102.repairedNonRegularJumpSet`,
  `Papers.arxiv_2501_00102.repairedNonRegular3306Digraph`,
  `Papers.arxiv_2501_00102.repairedNonRegular3306_sandwich`,
  `Papers.arxiv_2501_00102.isOriented_repairedNonRegular3306Digraph`,
  `Papers.arxiv_2501_00102.outDegree_repairedNonRegular3306Digraph`,
  `Papers.arxiv_2501_00102.inDegree_repairedNonRegular3306Digraph`,
  `Papers.arxiv_2501_00102.isSoltesDigraph_repairedNonRegular3306Digraph`,
  `Papers.arxiv_2501_00102.minOutDegree_repairedNonRegular3306Digraph`,
  `Papers.arxiv_2501_00102.maxOutDegree_repairedNonRegular3306Digraph`,
  `Papers.arxiv_2501_00102.minInDegree_repairedNonRegular3306Digraph`,
  `Papers.arxiv_2501_00102.maxInDegree_repairedNonRegular3306Digraph`,
  `Papers.arxiv_2501_00102.subsingleton_iso_repairedNonRegular3306Digraph`,
  `Papers.arxiv_2501_00102.not_isVertexTransitive_repairedNonRegular3306Digraph`

## Source correspondence

- `SD.tex` (`arXiv:2501.00102v1`):
  - Section 1 (lines 162–164): claimed order-`3306` non-regular Šoltés' digraph with trivial
    automorphism group and `δ⁺ = 12 < Δ⁺ = 14`, `δ⁻ = Δ⁻ = 13`.
  - Appendix C (`\label{sec:app3}`, lines 373–390): order-`3306` vertex-dependent combination of
    `S₁, S₂, S₃`.

## Formalization Notes

In `SD.tex` (`arXiv:2501.00102v1`), the literal formula in
Appendix C (lines 388–389) fails the Šoltés' property both with `(i, i - 1)` arcs included and
without them (see `Papers/arxiv_2501_00102/AsymmetricExample.lean`), and the degree profile
`δ⁺ = 12 < Δ⁺ = 14`, `δ⁻ = Δ⁻ = 13` stated in Section 1 (line 163) is impossible for any Šoltés'
digraph in `[circulantDigraph 3306 circulantMin3306, circulantDigraph 3306 circulantMax3306]`
because `W(D) - W(D \ v) = 0` forces `outDegree v + inDegree v = 26` at every vertex `v`
(`no_inRegular13_nonOutRegular_soltes_in_sandwich3306`; in fact, directed handshaking rules out
`δ⁻ = Δ⁻ = 13` whenever the average outdegree differs from `13`, while in the sandwich every vertex
with `inDegree v = 13` must have `outDegree v = 13`). This module provides two sharp repairs in the
same order-`3306` sandwich: a `13`-regular pure `{S₁, S₂, S₃}` combination (`repairedS123Digraph`)
repairing Appendix C, and a non-regular Šoltés' digraph with `δ⁺ = δ⁻ = 12 < Δ⁺ = Δ⁻ = 14`
(`repairedNonRegular3306Digraph`) repairing Section 1's non-regularity claim, both with trivial
automorphism group.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2501_00102

/-! ### Part 1: Degree Decomposition and Degree-Balance Obstruction in the Sandwich -/

section SandwichDegrees3306

private lemma mem_min3306_lt {k : ℕ} (hk : k ∈ circulantMin3306) : k < 3306 := by decide +revert
private lemma mem_S1_sub_max {k : ℕ} (hk : k ∈ circulantS₁) : k ∈ circulantMax3306 := by
  decide +revert
private lemma mem_S2_sub_max {k : ℕ} (hk : k ∈ circulantS₂) : k ∈ circulantMax3306 := by
  decide +revert
private lemma mem_S3_sub_max {k : ℕ} (hk : k ∈ circulantS₃) : k ∈ circulantMax3306 := by
  decide +revert
private lemma mem_min_sub_max {k : ℕ} (hk : k ∈ circulantMin3306) : k ∈ circulantMax3306 := by
  decide +revert
private lemma mem_min_sub_S1 {k : ℕ} (hk : k ∈ circulantMin3306) : k ∈ circulantS₁ := by
  decide +revert
private lemma mem_min_sub_S2 {k : ℕ} (hk : k ∈ circulantMin3306) : k ∈ circulantS₂ := by
  decide +revert
private lemma mem_min_sub_S3 {k : ℕ} (hk : k ∈ circulantMin3306) : k ∈ circulantS₃ := by
  decide +revert

private lemma mem_max_lt {k : ℕ} (hk : k ∈ circulantMax3306) : k < 3306 := by
  have : k ≤ 23 := by decide +revert
  omega

private lemma natCast_ne_neg_one_of_mem_max {k : ℕ} (hk : k ∈ circulantMax3306) :
    (k : ZMod 3306) ≠ -1 := by
  intro h
  have hv := congrArg ZMod.val h
  have hkn := mem_max_lt hk
  have h3305 : (-1 : ZMod 3306).val = 3305 := by decide
  rw [ZMod.val_natCast_of_lt hkn, h3305] at hv
  have hk23 : k ≤ 23 := by decide +revert
  omega

private lemma outDegree_circulantMin3306 (v : ZMod 3306) :
    (circulantDigraph 3306 circulantMin3306).outDegree v = 12 := by
  rw [Digraph.outDegree_eq_card_filter]
  have hset : ({w : ZMod 3306 | (circulantDigraph 3306 circulantMin3306).Adj v w} :
      Finset (ZMod 3306)) =
      insert (v - 1) (circulantMin3306.image fun k : ℕ ↦ v + (k : ZMod 3306)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, circulantDigraph_adj,
      Finset.mem_insert, Finset.mem_image]
    exact or_congr Iff.rfl
      ⟨fun ⟨k, hk, hw⟩ ↦ ⟨k, hk, hw.symm⟩, fun ⟨k, hk, hw⟩ ↦ ⟨k, hk, hw.symm⟩⟩
  have hnotMem : v - 1 ∉ circulantMin3306.image (fun k : ℕ ↦ v + (k : ZMod 3306)) := by
    rw [Finset.mem_image]
    rintro ⟨k, hk, heq⟩
    exact natCast_ne_neg_one_of_mem_max (mem_min_sub_max hk) (by
      calc (k : ZMod 3306) = (v + (k : ZMod 3306)) - v := by ring
        _ = (v - 1) - v := by rw [heq]
        _ = -1 := by ring)
  have hinj : Set.InjOn (fun k : ℕ ↦ v + (k : ZMod 3306)) circulantMin3306 := by
    intro a ha b hb hab
    have hval := congrArg ZMod.val (add_left_cancel hab)
    rwa [ZMod.val_natCast_of_lt (mem_min3306_lt ha),
      ZMod.val_natCast_of_lt (mem_min3306_lt hb)] at hval
  rw [hset, Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injOn hinj,
    (by decide : circulantMin3306.card = 11)]

private lemma inDegree_circulantMin3306 (v : ZMod 3306) :
    (circulantDigraph 3306 circulantMin3306).inDegree v = 12 := by
  have h := (circulantNegReverseIso 3306 circulantMin3306).outDegree_eq (-v)
  have happ : circulantNegReverseIso 3306 circulantMin3306 (-v) = v := neg_neg v
  rwa [happ, Digraph.outDegree_reverse, outDegree_circulantMin3306] at h

/-- For any digraph `D` on `ZMod 3306` containing `circulantDigraph 3306 circulantMin3306`, the
outdegree of any vertex `v` equals `12 + extraOutDeg3306 D v`. -/
theorem outDegree_eq_twelve_add_extraOutDeg3306 {D : Digraph (ZMod 3306)}
    (hlo : circulantDigraph 3306 circulantMin3306 ≤ D) [DecidableRel D.Adj] (v : ZMod 3306) :
    D.outDegree v = 12 + extraOutDeg3306 D v := by
  rw [Digraph.outDegree_eq_card_filter, extraOutDeg3306_def, ← outDegree_circulantMin3306 v,
    Digraph.outDegree_eq_card_filter]
  let A : Finset (ZMod 3306) := {w : ZMod 3306 | (circulantDigraph 3306 circulantMin3306).Adj v w}
  let B : Finset (ZMod 3306) := Finset.univ.filter fun w : ZMod 3306 ↦
    D.Adj v w ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj v w
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun w hwA hwB ↦
    (Finset.mem_filter.mp hwB).2.2 (Finset.mem_filter.mp hwA).2
  have hunion : ({w : ZMod 3306 | D.Adj v w} : Finset (ZMod 3306)) = A ∪ B := by
    ext w
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hD ↦ if hmin : (circulantDigraph 3306 circulantMin3306).Adj v w
      then .inl hmin else .inr ⟨hD, hmin⟩,
      fun h ↦ h.elim (fun hmin ↦ hlo hmin) (fun hex ↦ hex.1)⟩
  exact (congrArg Finset.card hunion).trans (Finset.card_union_of_disjoint hdisj)

/-- For any digraph `D` on `ZMod 3306` containing `circulantDigraph 3306 circulantMin3306`, the
indegree of any vertex `v` equals `12 + extraInDeg3306 D v`. -/
theorem inDegree_eq_twelve_add_extraInDeg3306 {D : Digraph (ZMod 3306)}
    (hlo : circulantDigraph 3306 circulantMin3306 ≤ D) [DecidableRel D.Adj] (v : ZMod 3306) :
    D.inDegree v = 12 + extraInDeg3306 D v := by
  rw [Digraph.inDegree_eq_card_filter, extraInDeg3306_def, ← inDegree_circulantMin3306 v,
    Digraph.inDegree_eq_card_filter]
  let A : Finset (ZMod 3306) := {u : ZMod 3306 | (circulantDigraph 3306 circulantMin3306).Adj u v}
  let B : Finset (ZMod 3306) := Finset.univ.filter fun u : ZMod 3306 ↦
    D.Adj u v ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj u v
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun u huA huB ↦
    (Finset.mem_filter.mp huB).2.2 (Finset.mem_filter.mp huA).2
  have hunion : ({u : ZMod 3306 | D.Adj u v} : Finset (ZMod 3306)) = A ∪ B := by
    ext u
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hD ↦ if hmin : (circulantDigraph 3306 circulantMin3306).Adj u v
      then .inl hmin else .inr ⟨hD, hmin⟩,
      fun h ↦ h.elim (fun hmin ↦ hlo hmin) (fun hex ↦ hex.1)⟩
  exact (congrArg Finset.card hunion).trans (Finset.card_union_of_disjoint hdisj)

/-- No Šoltés' digraph `D` sandwiched between `circulantDigraph 3306 circulantMin3306` and
`circulantDigraph 3306 circulantMax3306` can be `13`-in-regular while having a vertex of outdegree
different from `13`: at every vertex `v`, `W(D) = W(D \ v)` forces
`extraOutDeg3306 D v + extraInDeg3306 D v = 2`, so `D.inDegree v = 13` implies
`D.outDegree v = 13`. -/
theorem no_inRegular13_nonOutRegular_soltes_in_sandwich3306 {D : Digraph (ZMod 3306)}
    (hlo : circulantDigraph 3306 circulantMin3306 ≤ D)
    (hhi : D ≤ circulantDigraph 3306 circulantMax3306)
    (hsol : IsSoltesDigraph D)
    (hin : ∀ v : ZMod 3306, D.inDegree v = 13) :
    ¬ ∃ v : ZMod 3306, D.outDegree v ≠ 13 := by
  classical
  rintro ⟨v, hv⟩
  have hin_eq : 12 + extraInDeg3306 D v = 13 :=
    (inDegree_eq_twelve_add_extraInDeg3306 hlo v).symm.trans (hin v)
  have hex_in : extraInDeg3306 D v = 1 := by omega
  have hW0 : (totalDist D : ℤ) - (totalDist (deleteVert D v) : ℤ) = 0 :=
    hsol.totalDist_sub_totalDist_deleteVert v
  rw [totalDist_sub_deleteVert_sandwich3306 hlo hhi v] at hW0
  have hex_out : extraOutDeg3306 D v = 1 := by omega
  have hout_eq : D.outDegree v = 13 := by
    rw [outDegree_eq_twelve_add_extraOutDeg3306 hlo v, hex_out]
  exact hv hout_eq

end SandwichDegrees3306

/-! ### Part 2: Repair 1 — Pure `{S₁, S₂, S₃}` Combination (`13`-Regular, `|Aut| = 1`) -/

section RepairedS123

/-- Repaired vertex-dependent jump-set selector taking values in `{circulantS₁, circulantS₂,
circulantS₃}` on `ZMod 3306`: `circulantS₃` at `3`, `circulantS₂` at `5`, `circulantS₁` at `7`,
and otherwise `circulantS₁` for `i ≡ 0 (mod 3)`, `circulantS₃` for `i ≡ 2 (mod 3)`, and
`circulantS₂` for `i ≡ 1 (mod 3)`. -/
def repairedS123JumpSet (i : ZMod 3306) : Finset ℕ :=
  if i = 3 then circulantS₃
  else if i = 5 then circulantS₂
  else if i = 7 then circulantS₁
  else if i.val % 3 = 0 then circulantS₁
  else if i.val % 3 = 2 then circulantS₃
  else circulantS₂

/-- Definitional unfolding of `repairedS123JumpSet`. -/
lemma repairedS123JumpSet_def (i : ZMod 3306) :
    repairedS123JumpSet i =
      if i = 3 then circulantS₃
      else if i = 5 then circulantS₂
      else if i = 7 then circulantS₁
      else if i.val % 3 = 0 then circulantS₁
      else if i.val % 3 = 2 then circulantS₃
      else circulantS₂ := by rfl

/-- Repaired `13`-regular order-`3306` digraph built from `{circulantS₁, circulantS₂, circulantS₃}`
together with all `-1` arcs `(i, i - 1)`. -/
def repairedS123Digraph : Digraph (ZMod 3306) where
  Adj i j := j = i - 1 ∨ ∃ k ∈ repairedS123JumpSet i, j = i + (k : ZMod 3306)

/-- Definitional unfolding of `repairedS123Digraph`. -/
lemma repairedS123Digraph_def :
    repairedS123Digraph =
      ⟨fun i j ↦ j = i - 1 ∨ ∃ k ∈ repairedS123JumpSet i, j = i + (k : ZMod 3306)⟩ := by rfl

/-- Adjacency characterization for `repairedS123Digraph`. -/
@[simp, grind =] theorem repairedS123Digraph_adj (i j : ZMod 3306) :
    repairedS123Digraph.Adj i j ↔
      j = i - 1 ∨ ∃ k ∈ repairedS123JumpSet i, j = i + (k : ZMod 3306) := by rfl

/-- Decidability of adjacency in `repairedS123Digraph`. -/
instance instDecidableRelRepairedS123Adj : DecidableRel repairedS123Digraph.Adj :=
  fun i j ↦ decidable_of_iff
    (j = i - 1 ∨ ∃ k ∈ repairedS123JumpSet i, j = i + (k : ZMod 3306))
    (repairedS123Digraph_adj i j).symm

/-- `repairedS123Digraph` lies in the sandwich `[circulantDigraph 3306 circulantMin3306,
circulantDigraph 3306 circulantMax3306]`. -/
theorem repairedS123_sandwich :
    circulantDigraph 3306 circulantMin3306 ≤ repairedS123Digraph ∧
      repairedS123Digraph ≤ circulantDigraph 3306 circulantMax3306 := by
  constructor
  · intro i j hij
    rcases hij with rfl | ⟨k, hk, rfl⟩
    · exact .inl rfl
    · refine .inr ⟨k, ?_, rfl⟩
      rw [repairedS123JumpSet_def]
      split_ifs <;> first
        | exact mem_min_sub_S1 hk
        | exact mem_min_sub_S2 hk
        | exact mem_min_sub_S3 hk
  · intro i j hij
    rcases hij with rfl | ⟨k, hk, rfl⟩
    · exact .inl rfl
    · refine .inr ⟨k, ?_, rfl⟩
      rw [repairedS123JumpSet_def] at hk
      split_ifs at hk <;> first
        | exact mem_S1_sub_max hk
        | exact mem_S2_sub_max hk
        | exact mem_S3_sub_max hk

/-- `repairedS123Digraph` is oriented (asymmetric, hence loopless). -/
theorem isOriented_repairedS123Digraph : repairedS123Digraph.IsOriented :=
  isOriented_circulantMax3306.anti repairedS123_sandwich.2

private lemma val_add_mod_three (x y : ZMod 3306) :
    (x + y).val % 3 = (x.val + y.val) % 3 := by
  have heq : x + y = ((x.val + y.val : ℕ) : ZMod 3306) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [heq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 3306)]

private lemma not_adj_min3306_add_iff {u : ZMod 3306} {k : ℕ} (hk : k ∈ circulantMax3306) :
    ¬ (circulantDigraph 3306 circulantMin3306).Adj u (u + (k : ZMod 3306)) ↔
      k ∉ circulantMin3306 := by
  rw [circulantDigraph_adj]
  constructor
  · intro hnot hkM
    exact hnot (.inr ⟨k, hkM, rfl⟩)
  · rintro hnot (heq | ⟨j, hj, heq⟩)
    · exact natCast_ne_neg_one_of_mem_max hk (by
        calc (k : ZMod 3306) = (u + (k : ZMod 3306)) - u := by ring
          _ = (u - 1) - u := by rw [heq]
          _ = -1 := by ring)
    · have hv := congrArg ZMod.val (add_left_cancel heq)
      rw [ZMod.val_natCast_of_lt (mem_max_lt hk), ZMod.val_natCast_of_lt (mem_min3306_lt hj)] at hv
      exact hnot (hv ▸ hj)

private lemma single_extra_of_insert_min {S : Finset ℕ} {m : ℕ}
    (hS : S = insert m circulantMin3306) (hm_max : m ∈ circulantMax3306)
    (hm_not : m ∉ circulantMin3306) {u w : ZMod 3306} :
    ((w = u - 1 ∨ ∃ k ∈ S, w = u + (k : ZMod 3306)) ∧
      ¬ (circulantDigraph 3306 circulantMin3306).Adj u w) ↔ w = u + (m : ZMod 3306) := by
  subst hS
  constructor
  · rintro ⟨rfl | ⟨k, hk, rfl⟩, hnot⟩
    · exact absurd (.inl rfl) hnot
    · rcases Finset.mem_insert.mp hk with rfl | hkM
      · rfl
      · exact absurd (.inr ⟨k, hkM, rfl⟩) hnot
  · rintro rfl
    exact ⟨.inr ⟨m, Finset.mem_insert_self m circulantMin3306, rfl⟩,
      (not_adj_min3306_add_iff hm_max).mpr hm_not⟩

private lemma single_extra_of_S1 {u w : ZMod 3306} :
    ((w = u - 1 ∨ ∃ k ∈ circulantS₁, w = u + (k : ZMod 3306)) ∧
      ¬ (circulantDigraph 3306 circulantMin3306).Adj u w) ↔ w = u + 9 := by
  simpa using single_extra_of_insert_min (S := circulantS₁) (m := 9)
    (by decide) (by decide) (by decide) (u := u) (w := w)

private lemma single_extra_of_S2 {u w : ZMod 3306} :
    ((w = u - 1 ∨ ∃ k ∈ circulantS₂, w = u + (k : ZMod 3306)) ∧
      ¬ (circulantDigraph 3306 circulantMin3306).Adj u w) ↔ w = u + 7 := by
  simpa using single_extra_of_insert_min (S := circulantS₂) (m := 7)
    (by decide) (by decide) (by decide) (u := u) (w := w)

private lemma single_extra_of_S3 {u w : ZMod 3306} :
    ((w = u - 1 ∨ ∃ k ∈ circulantS₃, w = u + (k : ZMod 3306)) ∧
      ¬ (circulantDigraph 3306 circulantMin3306).Adj u w) ↔ w = u + 11 := by
  simpa using single_extra_of_insert_min (S := circulantS₃) (m := 11)
    (by decide) (by decide) (by decide) (u := u) (w := w)

private def mod3ExtraEquiv : ZMod 3306 ≃ ZMod 3306 where
  toFun u := if u.val % 3 = 0 then u + 9 else if u.val % 3 = 2 then u + 11 else u + 7
  invFun v := if v.val % 3 = 0 then v - 9 else if v.val % 3 = 2 then v - 7 else v - 11
  left_inv u := by
    dsimp only
    by_cases h0 : u.val % 3 = 0
    · simp only [h0, ↓reduceIte]
      have h9 := val_add_mod_three u 9
      have hv9 : (9 : ZMod 3306).val = 9 := by decide
      have hm : (u + 9).val % 3 = 0 := by omega
      simp [hm]
    · by_cases h2 : u.val % 3 = 2
      · simp only [h2, ↓reduceIte]
        have h11 := val_add_mod_three u 11
        have hv11 : (11 : ZMod 3306).val = 11 := by decide
        have hm0 : (u + 11).val % 3 ≠ 0 := by omega
        have hm2 : (u + 11).val % 3 ≠ 2 := by omega
        simp [hm0, hm2]
      · simp only [h0, h2, ↓reduceIte]
        have h7 := val_add_mod_three u 7
        have hv7 : (7 : ZMod 3306).val = 7 := by decide
        have hm2 : (u + 7).val % 3 = 2 := by omega
        simp [hm2]
  right_inv v := by
    dsimp only
    by_cases h0 : v.val % 3 = 0
    · simp only [h0, ↓reduceIte]
      have h9 := val_add_mod_three (v - 9) 9
      have hv9 : (9 : ZMod 3306).val = 9 := by decide
      rw [sub_add_cancel, h0] at h9
      have hm : (v - 9).val % 3 = 0 := by omega
      simp [hm]
    · by_cases h2 : v.val % 3 = 2
      · simp only [h2, ↓reduceIte]
        have h7 := val_add_mod_three (v - 7) 7
        have hv7 : (7 : ZMod 3306).val = 7 := by decide
        rw [sub_add_cancel, h2] at h7
        have hm0 : (v - 7).val % 3 ≠ 0 := by omega
        have hm2 : (v - 7).val % 3 ≠ 2 := by omega
        simp [hm0, hm2]
      · simp only [h0, h2, ↓reduceIte]
        have h11 := val_add_mod_three (v - 11) 11
        have hv11 : (11 : ZMod 3306).val = 11 := by decide
        rw [sub_add_cancel] at h11
        have hv1 : v.val % 3 = 1 := by omega
        rw [hv1] at h11
        have hm2 : (v - 11).val % 3 = 2 := by omega
        simp [hm2]

private def cycle357Equiv : ZMod 3306 ≃ ZMod 3306 where
  toFun u := if u = 3 then 7 else if u = 5 then 3 else if u = 7 then 5 else u
  invFun v := if v = 7 then 3 else if v = 3 then 5 else if v = 5 then 7 else v
  left_inv u := by
    dsimp only
    by_cases h3 : u = 3
    · subst h3; decide
    · by_cases h5 : u = 5
      · subst h5; decide
      · by_cases h7 : u = 7
        · subst h7; decide
        · simp [h3, h5, h7]
  right_inv v := by
    dsimp only
    by_cases h7 : v = 7
    · subst h7; decide
    · by_cases h3 : v = 3
      · subst h3; decide
      · by_cases h5 : v = 5
        · subst h5; decide
        · simp [h7, h3, h5]

private def repairedS123ExtraEquiv : ZMod 3306 ≃ ZMod 3306 :=
  cycle357Equiv.trans mod3ExtraEquiv

private lemma repairedS123_extra_arc_iff (u w : ZMod 3306) :
    (repairedS123Digraph.Adj u w ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj u w) ↔
      w = repairedS123ExtraEquiv u := by
  rw [repairedS123Digraph_adj, repairedS123JumpSet_def]
  dsimp only [repairedS123ExtraEquiv, Equiv.trans_apply, cycle357Equiv, mod3ExtraEquiv,
    Equiv.coe_fn_mk]
  by_cases h3 : u = 3
  · subst h3
    simp only [↓reduceIte, single_extra_of_S3, (by decide : (7 : ZMod 3306).val % 3 = 1)]
    norm_num
  · by_cases h5 : u = 5
    · subst h5
      simp only [h3, ↓reduceIte, single_extra_of_S2, (by decide : (3 : ZMod 3306).val % 3 = 0)]
      norm_num
    · by_cases h7 : u = 7
      · subst h7
        simp only [h3, h5, ↓reduceIte, single_extra_of_S1,
          (by decide : (5 : ZMod 3306).val % 3 = 2)]
        norm_num
      · simp only [h3, h5, h7, ↓reduceIte]
        split_ifs
        · exact single_extra_of_S1
        · exact single_extra_of_S3
        · exact single_extra_of_S2

private lemma extraOutDeg3306_repairedS123 (v : ZMod 3306) :
    extraOutDeg3306 repairedS123Digraph v = 1 := by
  rw [extraOutDeg3306_def]
  have hset : (Finset.univ.filter fun w : ZMod 3306 ↦
      repairedS123Digraph.Adj v w ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj v w) =
      {repairedS123ExtraEquiv v} := by
    ext w
    rw [Finset.mem_filter, Finset.mem_singleton, repairedS123_extra_arc_iff]
    simp
  rw [hset, Finset.card_singleton]

private lemma extraInDeg3306_repairedS123 (v : ZMod 3306) :
    extraInDeg3306 repairedS123Digraph v = 1 := by
  rw [extraInDeg3306_def]
  have hset : (Finset.univ.filter fun u : ZMod 3306 ↦
      repairedS123Digraph.Adj u v ∧ ¬ (circulantDigraph 3306 circulantMin3306).Adj u v) =
      {repairedS123ExtraEquiv.symm v} := by
    ext u
    rw [Finset.mem_filter, Finset.mem_singleton, repairedS123_extra_arc_iff]
    simp only [Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by simpa using congrArg repairedS123ExtraEquiv.symm h.symm,
      fun h ↦ by subst h; simp⟩
  rw [hset, Finset.card_singleton]

/-- Every vertex in `repairedS123Digraph` has outdegree `13`. -/
theorem outDegree_repairedS123Digraph (v : ZMod 3306) :
    repairedS123Digraph.outDegree v = 13 := by
  rw [outDegree_eq_twelve_add_extraOutDeg3306 repairedS123_sandwich.1 v,
    extraOutDeg3306_repairedS123]

/-- Every vertex in `repairedS123Digraph` has indegree `13`. -/
theorem inDegree_repairedS123Digraph (v : ZMod 3306) :
    repairedS123Digraph.inDegree v = 13 := by
  rw [inDegree_eq_twelve_add_extraInDeg3306 repairedS123_sandwich.1 v,
    extraInDeg3306_repairedS123]

/-- `repairedS123Digraph` is an oriented Šoltés' digraph of order `3306`. -/
theorem isSoltesDigraph_repairedS123Digraph : IsSoltesDigraph repairedS123Digraph :=
  isSoltesDigraph_of_sandwich3306_extra repairedS123_sandwich.1 repairedS123_sandwich.2 fun v ↦ by
    rw [extraOutDeg3306_repairedS123, extraInDeg3306_repairedS123]

private lemma adj_add_eleven_repairedS123_iff (u : ZMod 3306) :
    repairedS123Digraph.Adj u (u + 11) ↔ u = 3 ∨ (u.val % 3 = 2 ∧ u ≠ 5) := by
  have h11_mem_iff : 11 ∈ repairedS123JumpSet u ↔ u = 3 ∨ (u.val % 3 = 2 ∧ u ≠ 5) := by
    rw [repairedS123JumpSet_def]
    by_cases h3 : u = 3
    · subst h3; decide
    · by_cases h5 : u = 5
      · subst h5; decide
      · by_cases h7 : u = 7
        · subst h7; decide
        · simp only [h3, h5, h7, ↓reduceIte, false_or, ne_eq, not_false_eq_true, and_true]
          split_ifs with hm0 hm2
          · simp [(by decide : 11 ∉ circulantS₁), hm0]
          · simp [(by decide : 11 ∈ circulantS₃), hm2]
          · simp [(by decide : 11 ∉ circulantS₂), hm2]
  rw [← h11_mem_iff, repairedS123Digraph_adj]
  constructor
  · rintro (heq | ⟨k, hk, heq⟩)
    · exfalso
      exact natCast_ne_neg_one_of_mem_max (by decide : 11 ∈ circulantMax3306) (by
        calc ((11 : ℕ) : ZMod 3306) = (u + 11) - u := by push_cast; ring
          _ = (u - 1) - u := by rw [heq]
          _ = -1 := by ring)
    · have hkmax : k ∈ circulantMax3306 := by
        rw [repairedS123JumpSet_def] at hk
        split_ifs at hk <;> first
          | exact mem_S1_sub_max hk
          | exact mem_S2_sub_max hk
          | exact mem_S3_sub_max hk
      have hcast : ((11 : ℕ) : ZMod 3306) = (k : ZMod 3306) := by
        calc ((11 : ℕ) : ZMod 3306) = (u + 11) - u := by push_cast; ring
          _ = (u + (k : ZMod 3306)) - u := by rw [heq]
          _ = (k : ZMod 3306) := by ring
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (by omega : 11 < 3306),
        ZMod.val_natCast_of_lt (mem_max_lt hkmax)] at hv
      rwa [hv]
  · intro h11
    exact .inr ⟨11, h11, by push_cast; ring⟩

/-- `repairedS123Digraph` has trivial automorphism group (`|Aut(repairedS123Digraph)| = 1`). -/
theorem subsingleton_iso_repairedS123Digraph :
    Subsingleton (repairedS123Digraph.Iso repairedS123Digraph) := by
  have htriv : ∀ φ : repairedS123Digraph.Iso repairedS123Digraph, ∀ u : ZMod 3306, φ u = u := by
    intro φ
    set c : ZMod 3306 := φ 0
    have hshift : ∀ u : ZMod 3306, φ u = c + u :=
      iso_eq_add_const_of_sandwich3306 repairedS123_sandwich.1 repairedS123_sandwich.2 φ
    have hpres11 : ∀ u : ZMod 3306,
        (u = 3 ∨ (u.val % 3 = 2 ∧ u ≠ 5)) →
          (c + u = 3 ∨ ((c + u).val % 3 = 2 ∧ c + u ≠ 5)) := fun u hu ↦ by
      have hadj := (adj_add_eleven_repairedS123_iff u).mpr hu
      have hadj' : repairedS123Digraph.Adj (φ u) (φ (u + 11)) := φ.map_rel_iff.mpr hadj
      rw [hshift u, hshift (u + 11), ← add_assoc] at hadj'
      exact (adj_add_eleven_repairedS123_iff (c + u)).mp hadj'
    have hc_ne2 : c.val % 3 ≠ 2 := fun hc2 ↦ by
      have h2 := hpres11 2 (.inr ⟨by decide, by decide⟩)
      have hm : (c + 2).val % 3 = 1 := by
        have h := val_add_mod_three c 2
        have hv2 : (2 : ZMod 3306).val = 2 := by decide
        omega
      rcases h2 with heq3 | ⟨hm2, _⟩
      · rw [heq3] at hm; exact absurd hm (by decide)
      · omega
    have hc_ne1 : c.val % 3 ≠ 1 := fun hc1 ↦ by
      have h8 := hpres11 8 (.inr ⟨by decide, by decide⟩)
      have hm8 : (c + 8).val % 3 = 0 := by
        have h := val_add_mod_three c 8
        have hv8 : (8 : ZMod 3306).val = 8 := by decide
        omega
      have hc8 : c + 8 = 3 := h8.resolve_right fun ⟨hm2, _⟩ ↦ by omega
      have h11 := hpres11 11 (.inr ⟨by decide, by decide⟩)
      have hm11 : (c + 11).val % 3 = 0 := by
        have h := val_add_mod_three c 11
        have hv11 : (11 : ZMod 3306).val = 11 := by decide
        omega
      have hc11 : c + 11 = 3 := h11.resolve_right fun ⟨hm2, _⟩ ↦ by omega
      have h30 : (3 : ZMod 3306) = 0 := by
        calc (3 : ZMod 3306) = (c + 11) - (c + 8) := by ring
          _ = 3 - 3 := by rw [hc11, hc8]
          _ = 0 := by ring
      exact absurd h30 (by decide)
    have hc0_mod : c.val % 3 = 0 := by omega
    have h3 := hpres11 3 (.inl rfl)
    have hm3 : (c + 3).val % 3 = 0 := by
      have h := val_add_mod_three c 3
      have hv3 : (3 : ZMod 3306).val = 3 := by decide
      omega
    have hc3 : c + 3 = 3 := h3.resolve_right fun ⟨hm2, _⟩ ↦ by omega
    have hc_eq : c = 0 := by
      calc c = (c + 3) - 3 := by ring
        _ = 3 - 3 := by rw [hc3]
        _ = 0 := by ring
    intro u
    rw [hshift u, hc_eq, zero_add]
  exact ⟨fun φ₁ φ₂ ↦ DFunLike.ext φ₁ φ₂ fun u ↦ (htriv φ₁ u).trans (htriv φ₂ u).symm⟩

/-- `Subsingleton` instance for automorphisms of `repairedS123Digraph`. -/
instance instSubsingletonIsoRepairedS123Digraph :
    Subsingleton (repairedS123Digraph.Iso repairedS123Digraph) :=
  subsingleton_iso_repairedS123Digraph

/-- `repairedS123Digraph` is not vertex-transitive. -/
theorem not_isVertexTransitive_repairedS123Digraph : ¬ repairedS123Digraph.IsVertexTransitive := by
  intro hvt
  obtain ⟨φ, hφ⟩ := Digraph.isVertexTransitive_iff.mp hvt 0 1
  have hid : φ = RelIso.refl _ := Subsingleton.elim φ (RelIso.refl _)
  rw [hid] at hφ
  exact absurd hφ (by decide)

end RepairedS123

/-! ### Part 3: Repair 2 — Non-Regular Sandwich Šoltés' Digraph (`δ⁺ = 12 < Δ⁺ = 14`) -/

section RepairedNonRegular3306

/-- Vertex-dependent jump-set selector on `ZMod 3306` yielding a non-regular Šoltés' digraph:
`circulantS₂` at `0`, `circulantMin3306` at `7`, `insert 7 circulantS₁` at `9`, and `circulantS₁`
at all other vertices. -/
def repairedNonRegularJumpSet (i : ZMod 3306) : Finset ℕ :=
  if i = 0 then circulantS₂
  else if i = 7 then circulantMin3306
  else if i = 9 then insert 7 circulantS₁
  else circulantS₁

/-- Definitional unfolding of `repairedNonRegularJumpSet`. -/
lemma repairedNonRegularJumpSet_def (i : ZMod 3306) :
    repairedNonRegularJumpSet i =
      if i = 0 then circulantS₂
      else if i = 7 then circulantMin3306
      else if i = 9 then insert 7 circulantS₁
      else circulantS₁ := by rfl

/-- Non-regular order-`3306` digraph built from `repairedNonRegularJumpSet` together with all `-1`
arcs `(i, i - 1)`. -/
def repairedNonRegular3306Digraph : Digraph (ZMod 3306) where
  Adj i j := j = i - 1 ∨ ∃ k ∈ repairedNonRegularJumpSet i, j = i + (k : ZMod 3306)

/-- Definitional unfolding of `repairedNonRegular3306Digraph`. -/
lemma repairedNonRegular3306Digraph_def :
    repairedNonRegular3306Digraph =
      ⟨fun i j ↦ j = i - 1 ∨ ∃ k ∈ repairedNonRegularJumpSet i, j = i + (k : ZMod 3306)⟩ := by rfl

/-- Adjacency characterization for `repairedNonRegular3306Digraph`. -/
@[simp, grind =] theorem repairedNonRegular3306Digraph_adj (i j : ZMod 3306) :
    repairedNonRegular3306Digraph.Adj i j ↔
      j = i - 1 ∨ ∃ k ∈ repairedNonRegularJumpSet i, j = i + (k : ZMod 3306) := by rfl

/-- Decidability of adjacency in `repairedNonRegular3306Digraph`. -/
instance instDecidableRelRepairedNonRegular3306Adj :
    DecidableRel repairedNonRegular3306Digraph.Adj :=
  fun i j ↦ decidable_of_iff
    (j = i - 1 ∨ ∃ k ∈ repairedNonRegularJumpSet i, j = i + (k : ZMod 3306))
    (repairedNonRegular3306Digraph_adj i j).symm

/-- `repairedNonRegular3306Digraph` lies in the sandwich `[circulantDigraph 3306 circulantMin3306,
circulantDigraph 3306 circulantMax3306]`. -/
theorem repairedNonRegular3306_sandwich :
    circulantDigraph 3306 circulantMin3306 ≤ repairedNonRegular3306Digraph ∧
      repairedNonRegular3306Digraph ≤ circulantDigraph 3306 circulantMax3306 := by
  constructor
  · intro i j hij
    rcases hij with rfl | ⟨k, hk, rfl⟩
    · exact .inl rfl
    · refine .inr ⟨k, ?_, rfl⟩
      rw [repairedNonRegularJumpSet_def]
      split_ifs
      · exact mem_min_sub_S2 hk
      · exact hk
      · exact Finset.mem_insert_of_mem (mem_min_sub_S1 hk)
      · exact mem_min_sub_S1 hk
  · intro i j hij
    rcases hij with rfl | ⟨k, hk, rfl⟩
    · exact .inl rfl
    · refine .inr ⟨k, ?_, rfl⟩
      rw [repairedNonRegularJumpSet_def] at hk
      split_ifs at hk
      · exact mem_S2_sub_max hk
      · exact mem_min_sub_max hk
      · rcases Finset.mem_insert.mp hk with rfl | hk1
        · decide
        · exact mem_S1_sub_max hk1
      · exact mem_S1_sub_max hk

/-- `repairedNonRegular3306Digraph` is oriented (asymmetric, hence loopless). -/
theorem isOriented_repairedNonRegular3306Digraph : repairedNonRegular3306Digraph.IsOriented :=
  isOriented_circulantMax3306.anti repairedNonRegular3306_sandwich.2

private lemma repairedNonRegular_extra_arc_iff (u w : ZMod 3306) :
    (repairedNonRegular3306Digraph.Adj u w ∧
        ¬ (circulantDigraph 3306 circulantMin3306).Adj u w) ↔
      (u = 0 ∧ w = 7) ∨ (u = 9 ∧ w = 16) ∨ (u ≠ 0 ∧ u ≠ 7 ∧ w = u + 9) := by
  rw [repairedNonRegular3306Digraph_adj, repairedNonRegularJumpSet_def]
  by_cases h0 : u = 0
  · subst h0
    simp only [↓reduceIte, true_and, (by decide : (0 : ZMod 3306) ≠ 9), false_and, ne_eq,
      not_true_eq_false, or_false]
    simpa using single_extra_of_S2 (u := (0 : ZMod 3306)) (w := w)
  · by_cases h7 : u = 7
    · subst h7
      simp only [h0, ↓reduceIte, circulantDigraph_adj, false_and,
        (by decide : (7 : ZMod 3306) ≠ 9), ne_eq, not_true_eq_false, and_false, or_self, iff_false]
      rintro ⟨hmin, hnot⟩
      exact hnot hmin
    · by_cases h9 : u = 9
      · subst h9
        simp only [h0, h7, ↓reduceIte, false_and, true_and, ne_eq, not_false_eq_true, false_or]
        constructor
        · rintro ⟨rfl | ⟨k, hk, rfl⟩, hnot⟩
          · exact absurd (.inl rfl) hnot
          · rcases Finset.mem_insert.mp hk with rfl | hk1
            · left; ring
            · have hk9 : k = 9 := by
                have hnotM := (not_adj_min3306_add_iff (mem_S1_sub_max hk1)).mp hnot
                revert k hk1 hnotM; decide
              subst hk9; right; rfl
        · rintro (rfl | h18)
          · refine ⟨.inr ⟨7, Finset.mem_insert_self 7 circulantS₁, by ring⟩, ?_⟩
            have h16 : (16 : ZMod 3306) = 9 + ((7 : ℕ) : ZMod 3306) := by ring
            rw [h16]
            exact (not_adj_min3306_add_iff (by decide)).mpr (by decide)
          · rw [h18]
            exact ⟨.inr ⟨9, Finset.mem_insert_of_mem (by decide), rfl⟩,
              (not_adj_min3306_add_iff (by decide)).mpr (by decide)⟩
      · simp only [h0, h7, h9, ↓reduceIte, false_and, ne_eq, not_false_eq_true, true_and, false_or]
        exact single_extra_of_S1

private lemma extraOutDeg3306_repairedNonRegular (v : ZMod 3306) :
    extraOutDeg3306 repairedNonRegular3306Digraph v =
      if v = 7 then 0 else if v = 9 then 2 else 1 := by
  rw [extraOutDeg3306_def]
  by_cases h7 : v = 7
  · subst h7
    simp only [↓reduceIte, Finset.card_eq_zero]
    ext w
    rw [Finset.mem_filter, repairedNonRegular_extra_arc_iff]
    simp [(by decide : (7 : ZMod 3306) ≠ 0), (by decide : (7 : ZMod 3306) ≠ 9)]
  · by_cases h9 : v = 9
    · subst h9
      simp only [h7, ↓reduceIte]
      have hset : (Finset.univ.filter fun w : ZMod 3306 ↦
          repairedNonRegular3306Digraph.Adj 9 w ∧
            ¬ (circulantDigraph 3306 circulantMin3306).Adj 9 w) = {16, 18} := by
        ext w
        rw [Finset.mem_filter, repairedNonRegular_extra_arc_iff]
        simp only [Finset.mem_univ, true_and, (by decide : (9 : ZMod 3306) ≠ 0), false_and,
          true_and, ne_eq, (by decide : (9 : ZMod 3306) ≠ 7), not_false_eq_true, false_or,
          Finset.mem_insert, Finset.mem_singleton]
        exact or_congr Iff.rfl (by norm_num)
      rw [hset, Finset.card_pair (by decide : (16 : ZMod 3306) ≠ 18)]
    · simp only [h7, h9, ↓reduceIte]
      by_cases h0 : v = 0
      · subst h0
        have hset : (Finset.univ.filter fun w : ZMod 3306 ↦
            repairedNonRegular3306Digraph.Adj 0 w ∧
              ¬ (circulantDigraph 3306 circulantMin3306).Adj 0 w) = {7} := by
          ext w
          rw [Finset.mem_filter, Finset.mem_singleton, repairedNonRegular_extra_arc_iff]
          simp [(by decide : (0 : ZMod 3306) ≠ 9)]
        rw [hset, Finset.card_singleton]
      · have hset : (Finset.univ.filter fun w : ZMod 3306 ↦
            repairedNonRegular3306Digraph.Adj v w ∧
              ¬ (circulantDigraph 3306 circulantMin3306).Adj v w) = {v + 9} := by
          ext w
          rw [Finset.mem_filter, Finset.mem_singleton, repairedNonRegular_extra_arc_iff]
          simp [h0, h7, h9]
        rw [hset, Finset.card_singleton]

private lemma extraInDeg3306_repairedNonRegular (v : ZMod 3306) :
    extraInDeg3306 repairedNonRegular3306Digraph v =
      if v = 7 then 2 else if v = 9 then 0 else 1 := by
  rw [extraInDeg3306_def]
  have hin_iff : ∀ u : ZMod 3306,
      (repairedNonRegular3306Digraph.Adj u v ∧
          ¬ (circulantDigraph 3306 circulantMin3306).Adj u v) ↔
        (v = 7 ∧ u = 0) ∨ (v = 16 ∧ u = 9) ∨ (v ≠ 9 ∧ v ≠ 16 ∧ u = v - 9) := fun u ↦ by
    rw [repairedNonRegular_extra_arc_iff]
    refine or_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
      (or_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩ ?_)
    constructor
    · rintro ⟨hu0, hu7, rfl⟩
      refine ⟨fun h9 ↦ hu0 ?_, fun h16 ↦ hu7 ?_, by ring⟩
      · calc u = (u + 9) - 9 := by ring
          _ = 9 - 9 := by rw [h9]
          _ = 0 := by ring
      · calc u = (u + 9) - 9 := by ring
          _ = 16 - 9 := by rw [h16]
          _ = 7 := by ring
    · rintro ⟨hv9, hv16, rfl⟩
      refine ⟨fun h0 ↦ hv9 ?_, fun h7 ↦ hv16 ?_, by ring⟩
      · calc v = (v - 9) + 9 := by ring
          _ = 0 + 9 := by rw [h0]
          _ = 9 := by ring
      · calc v = (v - 9) + 9 := by ring
          _ = 7 + 9 := by rw [h7]
          _ = 16 := by ring
  by_cases h7 : v = 7
  · subst h7
    simp only [↓reduceIte]
    have hset : (Finset.univ.filter fun u : ZMod 3306 ↦
        repairedNonRegular3306Digraph.Adj u 7 ∧
          ¬ (circulantDigraph 3306 circulantMin3306).Adj u 7) = {0, -2} := by
      ext u
      rw [Finset.mem_filter, hin_iff]
      simp only [Finset.mem_univ, true_and, (by decide : (7 : ZMod 3306) ≠ 16), false_and, ne_eq,
        (by decide : (7 : ZMod 3306) ≠ 9), not_false_eq_true, false_or, Finset.mem_insert,
        Finset.mem_singleton]
      exact or_congr Iff.rfl (by norm_num)
    rw [hset, Finset.card_pair (by decide : (0 : ZMod 3306) ≠ -2)]
  · by_cases h9 : v = 9
    · subst h9
      simp only [h7, ↓reduceIte, Finset.card_eq_zero]
      ext u
      rw [Finset.mem_filter, hin_iff]
      simp [(by decide : (9 : ZMod 3306) ≠ 7), (by decide : (9 : ZMod 3306) ≠ 16)]
    · simp only [h7, h9, ↓reduceIte]
      by_cases h16 : v = 16
      · subst h16
        have hset : (Finset.univ.filter fun u : ZMod 3306 ↦
            repairedNonRegular3306Digraph.Adj u 16 ∧
              ¬ (circulantDigraph 3306 circulantMin3306).Adj u 16) = {9} := by
          ext u
          rw [Finset.mem_filter, hin_iff]
          simp [(by decide : (16 : ZMod 3306) ≠ 7)]
        rw [hset, Finset.card_singleton]
      · have hset : (Finset.univ.filter fun u : ZMod 3306 ↦
            repairedNonRegular3306Digraph.Adj u v ∧
              ¬ (circulantDigraph 3306 circulantMin3306).Adj u v) = {v - 9} := by
          ext u
          rw [Finset.mem_filter, hin_iff]
          simp [h7, h9, h16]
        rw [hset, Finset.card_singleton]

/-- Exact vertex outdegree profile of `repairedNonRegular3306Digraph`: `12` at `7`, `14` at `9`,
and `13` at every other vertex. -/
theorem outDegree_repairedNonRegular3306Digraph (v : ZMod 3306) :
    repairedNonRegular3306Digraph.outDegree v =
      if v = 7 then 12 else if v = 9 then 14 else 13 := by
  rw [outDegree_eq_twelve_add_extraOutDeg3306 repairedNonRegular3306_sandwich.1 v,
    extraOutDeg3306_repairedNonRegular]
  split_ifs <;> rfl

/-- Exact vertex indegree profile of `repairedNonRegular3306Digraph`: `14` at `7`, `12` at `9`,
and `13` at every other vertex. -/
theorem inDegree_repairedNonRegular3306Digraph (v : ZMod 3306) :
    repairedNonRegular3306Digraph.inDegree v =
      if v = 7 then 14 else if v = 9 then 12 else 13 := by
  rw [inDegree_eq_twelve_add_extraInDeg3306 repairedNonRegular3306_sandwich.1 v,
    extraInDeg3306_repairedNonRegular]
  split_ifs <;> rfl

/-- `repairedNonRegular3306Digraph` is an oriented Šoltés' digraph of order `3306`. -/
theorem isSoltesDigraph_repairedNonRegular3306Digraph :
    IsSoltesDigraph repairedNonRegular3306Digraph :=
  isSoltesDigraph_of_sandwich3306_extra
    repairedNonRegular3306_sandwich.1 repairedNonRegular3306_sandwich.2 fun v ↦ by
      rw [extraOutDeg3306_repairedNonRegular, extraInDeg3306_repairedNonRegular]
      split_ifs <;> rfl

/-- The minimum outdegree `δ⁺(repairedNonRegular3306Digraph)` equals `12`. -/
theorem minOutDegree_repairedNonRegular3306Digraph :
    repairedNonRegular3306Digraph.minOutDegree = 12 := by
  refine le_antisymm ?_ (Digraph.le_minOutDegree_iff.mpr fun v ↦ ?_)
  · have h7 : repairedNonRegular3306Digraph.outDegree 7 = 12 := by
      rw [outDegree_repairedNonRegular3306Digraph]; decide
    exact h7 ▸ repairedNonRegular3306Digraph.minOutDegree_le (7 : ZMod 3306)
  · rw [outDegree_repairedNonRegular3306Digraph]
    split_ifs <;> omega

/-- The maximum outdegree `Δ⁺(repairedNonRegular3306Digraph)` equals `14`. -/
theorem maxOutDegree_repairedNonRegular3306Digraph :
    repairedNonRegular3306Digraph.maxOutDegree = 14 := by
  refine le_antisymm (Digraph.maxOutDegree_le_iff.mpr fun v ↦ ?_) ?_
  · rw [outDegree_repairedNonRegular3306Digraph]
    split_ifs <;> omega
  · have h9 : repairedNonRegular3306Digraph.outDegree 9 = 14 := by
      rw [outDegree_repairedNonRegular3306Digraph]; decide
    exact h9 ▸ repairedNonRegular3306Digraph.outDegree_le_maxOutDegree (9 : ZMod 3306)

/-- The minimum indegree `δ⁻(repairedNonRegular3306Digraph)` equals `12`. -/
theorem minInDegree_repairedNonRegular3306Digraph :
    repairedNonRegular3306Digraph.minInDegree = 12 := by
  refine le_antisymm ?_ (Digraph.le_minInDegree_iff.mpr fun v ↦ ?_)
  · have h9 : repairedNonRegular3306Digraph.inDegree 9 = 12 := by
      rw [inDegree_repairedNonRegular3306Digraph]; decide
    exact h9 ▸ repairedNonRegular3306Digraph.minInDegree_le (9 : ZMod 3306)
  · rw [inDegree_repairedNonRegular3306Digraph]
    split_ifs <;> omega

/-- The maximum indegree `Δ⁻(repairedNonRegular3306Digraph)` equals `14`. -/
theorem maxInDegree_repairedNonRegular3306Digraph :
    repairedNonRegular3306Digraph.maxInDegree = 14 := by
  refine le_antisymm (Digraph.maxInDegree_le_iff.mpr fun v ↦ ?_) ?_
  · rw [inDegree_repairedNonRegular3306Digraph]
    split_ifs <;> omega
  · have h7 : repairedNonRegular3306Digraph.inDegree 7 = 14 := by
      rw [inDegree_repairedNonRegular3306Digraph]; decide
    exact h7 ▸ repairedNonRegular3306Digraph.inDegree_le_maxInDegree (7 : ZMod 3306)

/-- `repairedNonRegular3306Digraph` has trivial automorphism group
(`|Aut(repairedNonRegular3306Digraph)| = 1`). -/
theorem subsingleton_iso_repairedNonRegular3306Digraph :
    Subsingleton (repairedNonRegular3306Digraph.Iso repairedNonRegular3306Digraph) := by
  have htriv :
      ∀ φ : repairedNonRegular3306Digraph.Iso repairedNonRegular3306Digraph,
        ∀ u : ZMod 3306, φ u = u := by
    intro φ
    have hshift : ∀ u : ZMod 3306, φ u = φ 0 + u :=
      iso_eq_add_const_of_sandwich3306
        repairedNonRegular3306_sandwich.1 repairedNonRegular3306_sandwich.2 φ
    have hdeg7 : repairedNonRegular3306Digraph.outDegree (φ 7) = 12 := by
      rw [φ.outDegree_eq 7, outDegree_repairedNonRegular3306Digraph]
      decide
    have hphi7 : φ 7 = 7 := by
      rw [outDegree_repairedNonRegular3306Digraph] at hdeg7
      split_ifs at hdeg7 with h7
      · exact h7
      · omega
      · omega
    have h07 : φ 0 + 7 = 7 := (hshift 7).symm.trans hphi7
    have h0 : φ 0 = 0 := by
      calc φ 0 = (φ 0 + 7) - 7 := by ring
        _ = 7 - 7 := by rw [h07]
        _ = 0 := by ring
    intro u
    rw [hshift u, h0, zero_add]
  exact ⟨fun φ₁ φ₂ ↦ DFunLike.ext φ₁ φ₂ fun u ↦ (htriv φ₁ u).trans (htriv φ₂ u).symm⟩

/-- `Subsingleton` instance for automorphisms of `repairedNonRegular3306Digraph`. -/
instance instSubsingletonIsoRepairedNonRegular3306Digraph :
    Subsingleton (repairedNonRegular3306Digraph.Iso repairedNonRegular3306Digraph) :=
  subsingleton_iso_repairedNonRegular3306Digraph

/-- `repairedNonRegular3306Digraph` is not vertex-transitive. -/
theorem not_isVertexTransitive_repairedNonRegular3306Digraph :
    ¬ repairedNonRegular3306Digraph.IsVertexTransitive := by
  intro hvt
  obtain ⟨φ, hφ⟩ := Digraph.isVertexTransitive_iff.mp hvt 0 1
  have hid : φ = RelIso.refl _ := Subsingleton.elim φ (RelIso.refl _)
  rw [hid] at hφ
  exact absurd hφ (by decide)

end RepairedNonRegular3306

end Papers.arxiv_2501_00102
