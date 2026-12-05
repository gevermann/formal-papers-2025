module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "On the Hardness
   of Order Finding and Equivalence Testing for ROABPs", arXiv:2509.13238,
   https://arxiv.org/abs/2509.13238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13238.GraphLayout

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Unconditional NP-Hardness of Subcubic Cutwidth (`CutWidth3`) and Linear Rank-Width

This module proves unconditionally under standard Lean axioms that:

1. **`CutWidth3`** (Problem 2.6, `preliminaries.tex:44-46`: `CutWidth` restricted to simple
   graphs of maximum degree at most `3`) is `NP`-hard (`CutWidth3_npHard`).
2. **`LinearRankWidth F`** (Problem 2.8,
   `preliminaries.tex:56-58`: linear rank-width over an arbitrary field `F`) is `NP`-hard over
   every field `F` (`LinearRankWidth_npHard`).

Both results are established by a single unified polynomial-time **brick-slab wall reduction**
from `CutWidth` (`CutWidth_npHard` in `GraphLayout.lean`): each vertex `v` of an `n`-vertex,
`m`-edge graph `G` is replaced by a subcubic `M × L` brick-slab wall `W_v` whose left and right
wings each contain `Q` pairwise non-adjacent connected 2-column brick slabs separated by
insulator columns, and whose vertical-edge-free middle column `S = 3 Q` hosts `C` parallel copies
of every edge of `G` at distinct even rows `2 (C · e + t)`. Setting `C = 2` yields `CutWidth3`
(`cutwidth (G') ≤ M + 2 w + 1 ↔ cutwidth G ≤ w`), while `C = 1` yields `LinearRankWidth F`
(`linearRankWidth F G' ≤ M + w ↔ cutwidth G ≤ w`) uniformly over every field `F`.

## Main definitions

* `Papers.arxiv_2509_13238.WallReduction.canonicalEdges`: ordered list of undirected edges
  `(i, j)` (`i < j`) of `G.induced`.
* `Papers.arxiv_2509_13238.WallReduction.wallGraph`: the subcubic brick-slab wall graph of
  multiplicity `C`.
* `Papers.arxiv_2509_13238.WallReduction.toCutWidth3`,
  `Papers.arxiv_2509_13238.WallReduction.toLinearRankWidth`: polynomial-time reductions.

## Main results

* `Papers.arxiv_2509_13238.CutWidth3_npHard`: `NPHard encCutWidth CutWidth3`.
* `Papers.arxiv_2509_13238.LinearRankWidth_npHard`: `∀ (F : Type*) [Field F], NPHard
  encLinearRankWidth (LinearRankWidth F)`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2509_13238

open Finset Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

namespace WallReduction

/-! ### Canonical Edge List and Brick-Slab Wall Graph Construction -/

/-- Canonical list of undirected edges `(i, j)` (`0 ≤ i < j < n`) of `G.induced`, indexed by
positions in `G.distinctVertices`. -/
def canonicalEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  let n := vs.length
  (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j =>
      if decide (i < j) && G.adjBool (vs.getD i 0) (vs.getD j 0) then [(i, j)] else []

/-- Height `M = 3 * C * m + 4` of each brick-slab wall. -/
@[expose] def wallHeight (C m : ℕ) : ℕ := 3 * C * m + 4

/-- Number of brick slabs `Q = 4 * C * m + 8` in each wing of a wall. -/
@[expose] def wingSlabs (C m : ℕ) : ℕ := 4 * C * m + 8

/-- Number of columns `L = 6 * Q + 2` in each brick-slab wall. -/
@[expose] def wallCols (C m : ℕ) : ℕ := 6 * wingSlabs C m + 2

/-- Middle column index `S = 3 * Q` of each brick-slab wall (zero vertical edges). -/
@[expose] def midCol (C m : ℕ) : ℕ := 3 * wingSlabs C m

theorem wallHeight_eq (C m : ℕ) : wallHeight C m = 3 * C * m + 4 := rfl

theorem wingSlabs_eq (C m : ℕ) : wingSlabs C m = 4 * C * m + 8 := rfl

theorem wallCols_eq (C m : ℕ) : wallCols C m = 6 * wingSlabs C m + 2 := rfl

theorem midCol_eq (C m : ℕ) : midCol C m = 3 * wingSlabs C m := rfl

theorem wallHeight_pos (C m : ℕ) : 0 < wallHeight C m := by
  rw [wallHeight_eq]; omega

theorem wingSlabs_pos (C m : ℕ) : 0 < wingSlabs C m := by
  rw [wingSlabs_eq]; omega

theorem wallCols_pos (C m : ℕ) : 0 < wallCols C m := by
  rw [wallCols_eq]; omega

theorem midCol_lt_wallCols (C m : ℕ) : midCol C m < wallCols C m := by
  rw [midCol_eq, wallCols_eq]; omega

/-- Linear vertex index `(v, r, c) ↦ v * (M * L) + r * L + c`. -/
def wallVertIdx (M L v r c : ℕ) : ℕ := v * (M * L) + r * L + c

/-- Left-wing slab `q ∈ [0, Q)` starts at column `3 * q`; right-wing slab `q ∈ [0, Q)` starts at
column `3 * Q + 2 + 3 * q`. -/
def slabStartCol (Q : ℕ) (isRight : Bool) (q : ℕ) : ℕ :=
  if isRight then 3 * Q + 2 + 3 * q else 3 * q

/-- Internal edges of a single brick-slab wall `W_v`: all horizontal edges plus alternating
vertical matchings inside the `2 Q` two-column brick slabs. -/
def singleWallEdges (M Q L v : ℕ) : List (ℕ × ℕ) :=
  let horiz :=
    (List.range M).flatMap fun r =>
      (List.range (L - 1)).map fun c =>
        (wallVertIdx M L v r c, wallVertIdx M L v r (c + 1))
  let slabVert (c0 : ℕ) : List (ℕ × ℕ) :=
    let evenCol :=
      (List.range M).flatMap fun r =>
        if r % 2 = 0 && r + 1 < M then
          [(wallVertIdx M L v r c0, wallVertIdx M L v (r + 1) c0)]
        else []
    let oddCol :=
      (List.range M).flatMap fun r =>
        if r % 2 = 1 && r + 1 < M then
          [(wallVertIdx M L v r (c0 + 1), wallVertIdx M L v (r + 1) (c0 + 1))]
        else []
    evenCol ++ oddCol
  let leftVert := (List.range Q).flatMap fun q => slabVert (3 * q)
  let rightVert := (List.range Q).flatMap fun q => slabVert (3 * Q + 2 + 3 * q)
  horiz ++ leftVert ++ rightVert

/-- Internal wall edges across all `n` walls of `wallGraph C G`. -/
def wallGraphWallEdges (C : ℕ) (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  (List.range G.distinctVertices.length).flatMap fun v =>
    singleWallEdges (wallHeight C (canonicalEdges G).length)
      (wingSlabs C (canonicalEdges G).length) (wallCols C (canonicalEdges G).length) v

/-- External multiplicity-`C` edges between wall middle columns in `wallGraph C G`. -/
def wallGraphExtEdges (C : ℕ) (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  (List.range (canonicalEdges G).length).flatMap fun eIdx =>
    (List.range C).map fun t =>
      (wallVertIdx (wallHeight C (canonicalEdges G).length)
        (wallCols C (canonicalEdges G).length) ((canonicalEdges G).getD eIdx (0, 0)).1
        (2 * (C * eIdx + t)) (midCol C (canonicalEdges G).length),
       wallVertIdx (wallHeight C (canonicalEdges G).length)
        (wallCols C (canonicalEdges G).length) ((canonicalEdges G).getD eIdx (0, 0)).2
        (2 * (C * eIdx + t)) (midCol C (canonicalEdges G).length))

/-- The subcubic brick-slab wall graph `wallGraph C G` of multiplicity `C`: `n` walls `W_v`
(`v < n`) of size `M × L`, plus `C` parallel edges for each edge `eIdx` of `canonicalEdges G`
connecting `(u, 2 * (C * eIdx + t), S)` to `(v, 2 * (C * eIdx + t), S)`. -/
def wallGraph (C : ℕ) (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let m := (canonicalEdges G).length
  ⟨List.range (G.distinctVertices.length * (wallHeight C m * wallCols C m)),
    wallGraphWallEdges C G ++ wallGraphExtEdges C G⟩

/-- Polynomial-time reduction from `CutWidth` to `CutWidth3` (max degree `≤ 3`). -/
def toCutWidth3 (x : CutWidthInstance) : CutWidthInstance :=
  let m := (canonicalEdges x.graph).length
  if m ≤ x.bound then
    ⟨⟨[], []⟩, 0⟩
  else
    ⟨wallGraph 2 x.graph, wallHeight 2 m + 2 * x.bound + 1⟩

/-- Polynomial-time reduction from `CutWidth` to `LinearRankWidth F` (uniform in `F`). -/
def toLinearRankWidth (x : CutWidthInstance) : LinearRankWidthInstance :=
  let m := (canonicalEdges x.graph).length
  if m ≤ x.bound then
    ⟨⟨[], []⟩, 0⟩
  else
    ⟨wallGraph 1 x.graph, wallHeight 1 m + x.bound⟩

private theorem of_fun_eq {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (h : ComputableInPolyTime f encA encB) (heq : ∀ x, g x = f x) :
    ComputableInPolyTime g encA encB :=
  h.of_enc_eq fun x => congrArg encB (heq x)

private theorem range_binary : ComputableInPolyTime List.range encUnary (encList encNat) :=
  of_fun_eq ((map unary_to_binary).comp range) fun x => by simp

theorem computableInPolyTime_canonicalEdges :
    ComputableInPolyTime canonicalEdges encGraph (encList (encPair encNat encNat)) := by
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    by fun_prop
  have hinner : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        if decide (q.1.2 < q.2) &&
            q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
              (q.1.1.distinctVertices.getD q.2 0) then
          [(q.1.2, q.2)]
        else [])
      (encPair (encPair encGraph encUnary) encUnary) (encList (encPair encNat encNat)) := by
    have hq1 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
    have hq2 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary := by fun_prop
    have hlt : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => decide (q.1.2 < q.2))
        (encPair (encPair encGraph encUnary) encUnary) encBool := unary_lt' hq1 hq2
    have hget1 : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.1.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      (listGetD (encA := encNat) 0).comp ((by fun_prop : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices) _ _).prod hq1)
    have hget2 : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.getD q.2 0)
        (encPair (encPair encGraph encUnary) encUnary) encNat :=
      (listGetD (encA := encNat) 0).comp ((by fun_prop : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices) _ _).prod hq2)
    have hadj : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ =>
          q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
            (q.1.1.distinctVertices.getD q.2 0))
        (encPair (encPair encGraph encUnary) encUnary) encBool := by fun_prop
    have hcond : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ =>
          decide (q.1.2 < q.2) &&
            q.1.1.adjBool (q.1.1.distinctVertices.getD q.1.2 0)
              (q.1.1.distinctVertices.getD q.2 0))
        (encPair (encPair encGraph encUnary) encUnary) encBool :=
      bool_and.comp (hlt.prod hadj)
    have hpair : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => [(q.1.2, q.2)])
        (encPair (encPair encGraph encUnary) encUnary) (encList (encPair encNat encNat)) := by
      have hp : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => (q.1.2, q.2))
          (encPair (encPair encGraph encUnary) encUnary) (encPair encNat encNat) :=
        (unary_to_binary.comp hq1).prod (unary_to_binary.comp hq2)
      have hnil : ComputableInPolyTime (fun _ : (Graph × ℕ) × ℕ => ([] : List (ℕ × ℕ)))
          (encPair (encPair encGraph encUnary) encUnary) (encList (encPair encNat encNat)) :=
        const []
      exact hp.cons' hnil
    exact (hcond.ite hpair (const (encOut := encList (encPair encNat encNat)) [])).of_enc_eq
      fun _ => rfl
  exact flatMapWithInput (encA := encUnary) (range.comp hn)
    (flatMapWithInput (encA := encUnary) (range.comp (hn.comp (fst encGraph encUnary))) hinner)

attribute [local fun_prop] computableInPolyTime_canonicalEdges

private theorem unary_mod2_eq (b : ℕ) :
    ComputableInPolyTime (fun r : ℕ => decide (r % 2 = b)) encUnary encBool := by
  have hbit : ComputableInPolyTime (fun r : ℕ => r.testBit 0) encUnary encBool :=
    unary_testBit' id' (const 0)
  by_cases hb0 : b = 0
  · subst hb0
    refine (bool_not.comp hbit).of_enc_eq fun r => congrArg encBool (by
      simp only [Function.comp_apply, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h])
  · by_cases hb1 : b = 1
    · subst hb1
      refine hbit.of_enc_eq fun r => congrArg encBool (by
        simp [Nat.testBit_zero])
    · refine (const false).of_enc_eq fun r => congrArg encBool (by
        have : r % 2 ≠ b := by omega
        simp [this])

private theorem computableInPolyTime_slabVert :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        let M := p.1.1.1.1
        let L := p.1.1.2
        let v := p.1.2
        let c0 := p.2
        ((List.range M).flatMap fun r =>
          if r % 2 = 0 && r + 1 < M then
            [(wallVertIdx M L v r c0, wallVertIdx M L v (r + 1) c0)]
          else []) ++
        ((List.range M).flatMap fun r =>
          if r % 2 = 1 && r + 1 < M then
            [(wallVertIdx M L v r (c0 + 1), wallVertIdx M L v (r + 1) (c0 + 1))]
          else []))
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
      (encList (encPair encNat encNat)) := by
  set encP := encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary
  have hM : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1) encP encUnary :=
    by fun_prop
  have hside (par off : ℕ) : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        (List.range p.1.1.1.1).flatMap fun r =>
          if r % 2 = par && r + 1 < p.1.1.1.1 then
            [(wallVertIdx p.1.1.1.1 p.1.1.2 p.1.2 r (p.2 + off),
              wallVertIdx p.1.1.1.1 p.1.1.2 p.1.2 (r + 1) (p.2 + off))]
          else [])
      encP (encList (encPair encNat encNat)) := by
    have hr : ComputableInPolyTime (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.2)
        (encPair encP encUnary) encUnary := by fun_prop
    have hM' : ComputableInPolyTime (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.1)
        (encPair encP encUnary) encUnary := by fun_prop
    have hc1 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => decide (q.2 % 2 = par))
        (encPair encP encUnary) encBool := (unary_mod2_eq par).comp hr
    have hc2 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => decide (q.2 + 1 < q.1.1.1.1.1))
        (encPair encP encUnary) encBool := unary_lt' (by fun_prop) hM'
    have hcond : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          decide (q.2 % 2 = par) && decide (q.2 + 1 < q.1.1.1.1.1))
        (encPair encP encUnary) encBool := bool_and.comp (hc1.prod hc2)
    have hv1 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          wallVertIdx q.1.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 (q.1.2 + off))
        (encPair encP encUnary) encNat :=
      unary_to_binary.comp (by fun_prop)
    have hv2 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          wallVertIdx q.1.1.1.1.1 q.1.1.1.2 q.1.1.2 (q.2 + 1) (q.1.2 + off))
        (encPair encP encUnary) encNat :=
      unary_to_binary.comp (by fun_prop)
    have hpair : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          [(wallVertIdx q.1.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2 (q.1.2 + off),
            wallVertIdx q.1.1.1.1.1 q.1.1.1.2 q.1.1.2 (q.2 + 1) (q.1.2 + off))])
        (encPair encP encUnary) (encList (encPair encNat encNat)) := by
      have hp := hv1.prod hv2
      have hnil : ComputableInPolyTime
          (fun _ : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => ([] : List (ℕ × ℕ)))
          (encPair encP encUnary) (encList (encPair encNat encNat)) := const []
      exact hp.cons' hnil
    refine flatMapWithInput (encA := encUnary) (range.comp hM) ?_
    exact (hcond.ite hpair (const (encOut := encList (encPair encNat encNat)) [])).of_enc_eq
      fun _ => rfl
  have h0 : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        (List.range p.1.1.1.1).flatMap fun r =>
          if r % 2 = 0 && r + 1 < p.1.1.1.1 then
            [(wallVertIdx p.1.1.1.1 p.1.1.2 p.1.2 r p.2,
              wallVertIdx p.1.1.1.1 p.1.1.2 p.1.2 (r + 1) p.2)]
          else [])
      encP (encList (encPair encNat encNat)) :=
    (hside 0 0).of_enc_eq fun p => congrArg (encList (encPair encNat encNat)) (by simp)
  exact ((listAppend (encPair encNat encNat)).comp (h0.prod (hside 1 1))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_singleWallEdges :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => singleWallEdges p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
      (encList (encPair encNat encNat)) := by
  set encP := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hM : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) encP encUnary :=
    by fun_prop
  have hQ : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.2) encP encUnary :=
    by fun_prop
  have hL1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2 - 1) encP encUnary :=
    by fun_prop
  have hhoriz : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        (List.range p.1.1.1).flatMap fun r =>
          (List.range (p.1.2 - 1)).map fun c =>
            (wallVertIdx p.1.1.1 p.1.2 p.2 r c, wallVertIdx p.1.1.1 p.1.2 p.2 r (c + 1)))
      encP (encList (encPair encNat encNat)) := by
    refine flatMapWithInput (encA := encUnary) (range.comp hM) ?_
    refine mapWithInput (encA := encUnary) (range.comp (hL1.comp (fst encP encUnary))) ?_
    have hv1 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          wallVertIdx q.1.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
        (encPair (encPair encP encUnary) encUnary) encNat :=
      unary_to_binary.comp (by fun_prop)
    have hv2 : ComputableInPolyTime
        (fun q : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
          wallVertIdx q.1.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 (q.2 + 1))
        (encPair (encPair encP encUnary) encUnary) encNat :=
      unary_to_binary.comp (by fun_prop)
    exact hv1.prod hv2
  have hleftCol : ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => 3 * x.2) (encPair encP encUnary) encUnary :=
    by fun_prop
  have hleft : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        (List.range p.1.1.2).flatMap fun q =>
          ((List.range p.1.1.1).flatMap fun r =>
            if r % 2 = 0 && r + 1 < p.1.1.1 then
              [(wallVertIdx p.1.1.1 p.1.2 p.2 r (3 * q),
                wallVertIdx p.1.1.1 p.1.2 p.2 (r + 1) (3 * q))]
            else []) ++
          ((List.range p.1.1.1).flatMap fun r =>
            if r % 2 = 1 && r + 1 < p.1.1.1 then
              [(wallVertIdx p.1.1.1 p.1.2 p.2 r (3 * q + 1),
                wallVertIdx p.1.1.1 p.1.2 p.2 (r + 1) (3 * q + 1))]
            else []))
      encP (encList (encPair encNat encNat)) :=
    (flatMapWithInput (encA := encUnary) (range.comp hQ)
      (computableInPolyTime_slabVert.comp ((fst encP encUnary).prod hleftCol))).of_enc_eq
        fun _ => rfl
  have hrightCol : ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => 3 * x.1.1.1.2 + 2 + 3 * x.2)
      (encPair encP encUnary) encUnary := by fun_prop
  have hright : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        (List.range p.1.1.2).flatMap fun q =>
          ((List.range p.1.1.1).flatMap fun r =>
            if r % 2 = 0 && r + 1 < p.1.1.1 then
              [(wallVertIdx p.1.1.1 p.1.2 p.2 r (3 * p.1.1.2 + 2 + 3 * q),
                wallVertIdx p.1.1.1 p.1.2 p.2 (r + 1) (3 * p.1.1.2 + 2 + 3 * q))]
            else []) ++
          ((List.range p.1.1.1).flatMap fun r =>
            if r % 2 = 1 && r + 1 < p.1.1.1 then
              [(wallVertIdx p.1.1.1 p.1.2 p.2 r (3 * p.1.1.2 + 2 + 3 * q + 1),
                wallVertIdx p.1.1.1 p.1.2 p.2 (r + 1) (3 * p.1.1.2 + 2 + 3 * q + 1))]
            else []))
      encP (encList (encPair encNat encNat)) :=
    (flatMapWithInput (encA := encUnary) (range.comp hQ)
      (computableInPolyTime_slabVert.comp ((fst encP encUnary).prod hrightCol))).of_enc_eq
        fun _ => rfl
  exact ((listAppend (encPair encNat encNat)).comp
    (((listAppend (encPair encNat encNat)).comp (hhoriz.prod hleft)).prod hright)).of_enc_eq
      fun _ => rfl

private theorem computableInPolyTime_wallHeight_graph (C : ℕ) :
    ComputableInPolyTime (fun G : Graph => wallHeight C (canonicalEdges G).length)
      encGraph encUnary := by
  have hm : ComputableInPolyTime (fun G : Graph => (canonicalEdges G).length) encGraph encUnary :=
    by fun_prop
  exact (unary_add' (unary_mul' (const (3 * C)) hm) (const 4)).of_enc_eq fun _ =>
    congrArg encUnary rfl

private theorem computableInPolyTime_wingSlabs_graph (C : ℕ) :
    ComputableInPolyTime (fun G : Graph => wingSlabs C (canonicalEdges G).length)
      encGraph encUnary := by
  have hm : ComputableInPolyTime (fun G : Graph => (canonicalEdges G).length) encGraph encUnary :=
    by fun_prop
  exact (unary_add' (unary_mul' (const (4 * C)) hm) (const 8)).of_enc_eq fun _ =>
    congrArg encUnary rfl

private theorem computableInPolyTime_wallCols_graph (C : ℕ) :
    ComputableInPolyTime (fun G : Graph => wallCols C (canonicalEdges G).length)
      encGraph encUnary :=
  (unary_add' (unary_mul' (const 6) (computableInPolyTime_wingSlabs_graph C)) (const 2)).of_enc_eq
    fun _ => congrArg encUnary rfl

private theorem computableInPolyTime_wallGraphWallEdges (C : ℕ) :
    ComputableInPolyTime (wallGraphWallEdges C) encGraph (encList (encPair encNat encNat)) := by
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    by fun_prop
  have hM := computableInPolyTime_wallHeight_graph C
  have hQ := computableInPolyTime_wingSlabs_graph C
  have hL := computableInPolyTime_wallCols_graph C
  have hlist : ComputableInPolyTime (fun G : Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) :=
    of_fun_eq (range.comp hn) fun _ => rfl
  have hbody : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        singleWallEdges (wallHeight C (canonicalEdges p.1).length)
          (wingSlabs C (canonicalEdges p.1).length)
          (wallCols C (canonicalEdges p.1).length) p.2)
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) :=
    of_fun_eq (computableInPolyTime_singleWallEdges.comp
      ((((hM.comp (fst encGraph encUnary)).prod (hQ.comp (fst encGraph encUnary))).prod
        (hL.comp (fst encGraph encUnary))).prod (snd encGraph encUnary))) fun _ => rfl
  exact flatMapWithInput (encA := encUnary) hlist hbody

private theorem computableInPolyTime_wallVertIdx_binary :
    ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        wallVertIdx x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair (encPair encNat encNat) encNat) encNat) encNat) encNat := by
  let encA := encPair (encPair (encPair (encPair encNat encNat) encNat) encNat) encNat
  have hM : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1) encA encNat :=
    of_fun_eq (((fst encNat encNat).comp (fst _ encNat)).comp
      ((fst _ encNat).comp (fst _ encNat))) fun _ => rfl
  have hL : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2) encA encNat :=
    of_fun_eq (((snd encNat encNat).comp (fst _ encNat)).comp
      ((fst _ encNat).comp (fst _ encNat))) fun _ => rfl
  have hv : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2) encA encNat :=
    of_fun_eq ((snd _ encNat).comp ((fst _ encNat).comp (fst _ encNat))) fun _ => rfl
  have hr : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => x.1.2) encA encNat :=
    of_fun_eq ((snd _ encNat).comp (fst _ encNat)) fun _ => rfl
  have hc : ComputableInPolyTime (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => x.2) encA encNat :=
    snd _ encNat
  exact of_fun_eq
    (binary_add' (binary_add' (binary_mul' hv (binary_mul' hM hL)) (binary_mul' hr hL)) hc)
    fun _ => rfl

private theorem computableInPolyTime_wallGraphExtEnd (C : ℕ) (proj : ℕ × ℕ → ℕ)
    (hproj : ComputableInPolyTime proj (encPair encNat encNat) encNat) :
    ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        wallVertIdx (wallHeight C (canonicalEdges q.1.1).length)
          (wallCols C (canonicalEdges q.1.1).length)
          (proj ((canonicalEdges q.1.1).getD q.1.2 (0, 0)))
          (2 * (C * q.1.2 + q.2)) (midCol C (canonicalEdges q.1.1).length))
      (encPair (encPair encGraph encUnary) encUnary) encNat := by
  let encQ := encPair (encPair encGraph encUnary) encUnary
  have hM := computableInPolyTime_wallHeight_graph C
  have hQ := computableInPolyTime_wingSlabs_graph C
  have hL := computableInPolyTime_wallCols_graph C
  have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1) encQ encGraph :=
    of_fun_eq ((fst encGraph encUnary).comp (fst (encPair encGraph encUnary) encUnary))
      fun _ => rfl
  have heIdx : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2) encQ encUnary :=
    of_fun_eq ((snd encGraph encUnary).comp (fst (encPair encGraph encUnary) encUnary))
      fun _ => rfl
  have ht : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2) encQ encUnary :=
    snd (encPair encGraph encUnary) encUnary
  have he : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => (canonicalEdges q.1.1).getD q.1.2 (0, 0))
      encQ (encPair encNat encNat) :=
    of_fun_eq ((listGetD (encA := encPair encNat encNat) (0, 0)).comp
      ((computableInPolyTime_canonicalEdges.comp hG).prod heIdx)) fun _ => rfl
  have hMn : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => wallHeight C (canonicalEdges q.1.1).length) encQ encNat :=
    of_fun_eq (unary_to_binary.comp (hM.comp hG)) fun _ => rfl
  have hLn : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => wallCols C (canonicalEdges q.1.1).length) encQ encNat :=
    of_fun_eq (unary_to_binary.comp (hL.comp hG)) fun _ => rfl
  have hSn : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => midCol C (canonicalEdges q.1.1).length) encQ encNat :=
    of_fun_eq (unary_to_binary.comp (of_fun_eq (unary_mul' (const 3) (hQ.comp hG)) fun _ => rfl))
      fun _ => rfl
  have hrn : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => 2 * (C * q.1.2 + q.2)) encQ encNat :=
    of_fun_eq
      (unary_to_binary.comp (unary_mul' (const 2) (unary_add' (unary_mul' (const C) heIdx) ht)))
      fun _ => rfl
  have hep : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => proj ((canonicalEdges q.1.1).getD q.1.2 (0, 0))) encQ encNat :=
    of_fun_eq (hproj.comp he) fun _ => rfl
  have harg : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        ((((wallHeight C (canonicalEdges q.1.1).length,
            wallCols C (canonicalEdges q.1.1).length),
           proj ((canonicalEdges q.1.1).getD q.1.2 (0, 0))),
          2 * (C * q.1.2 + q.2)),
         midCol C (canonicalEdges q.1.1).length))
      encQ (encPair (encPair (encPair (encPair encNat encNat) encNat) encNat) encNat) :=
    (((hMn.prod hLn).prod hep).prod hrn).prod hSn
  exact of_fun_eq (computableInPolyTime_wallVertIdx_binary.comp harg) fun _ => rfl

private theorem computableInPolyTime_wallGraphExtEdgePair (C : ℕ) :
    ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        (wallVertIdx (wallHeight C (canonicalEdges q.1.1).length)
          (wallCols C (canonicalEdges q.1.1).length)
          ((canonicalEdges q.1.1).getD q.1.2 (0, 0)).1
          (2 * (C * q.1.2 + q.2)) (midCol C (canonicalEdges q.1.1).length),
         wallVertIdx (wallHeight C (canonicalEdges q.1.1).length)
          (wallCols C (canonicalEdges q.1.1).length)
          ((canonicalEdges q.1.1).getD q.1.2 (0, 0)).2
          (2 * (C * q.1.2 + q.2)) (midCol C (canonicalEdges q.1.1).length)))
      (encPair (encPair encGraph encUnary) encUnary) (encPair encNat encNat) :=
  (computableInPolyTime_wallGraphExtEnd C Prod.fst (fst encNat encNat)).prod
    (computableInPolyTime_wallGraphExtEnd C Prod.snd (snd encNat encNat))

private theorem computableInPolyTime_wallGraphExtEdges (C : ℕ) :
    ComputableInPolyTime (wallGraphExtEdges C) encGraph (encList (encPair encNat encNat)) := by
  have hm : ComputableInPolyTime (fun G : Graph => (canonicalEdges G).length) encGraph encUnary :=
    by fun_prop
  have hlist : ComputableInPolyTime (fun G : Graph => List.range (canonicalEdges G).length)
      encGraph (encList encUnary) :=
    of_fun_eq (range.comp hm) fun _ => rfl
  have hbody : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (List.range C).map fun t =>
          (wallVertIdx (wallHeight C (canonicalEdges p.1).length)
            (wallCols C (canonicalEdges p.1).length) ((canonicalEdges p.1).getD p.2 (0, 0)).1
            (2 * (C * p.2 + t)) (midCol C (canonicalEdges p.1).length),
           wallVertIdx (wallHeight C (canonicalEdges p.1).length)
            (wallCols C (canonicalEdges p.1).length) ((canonicalEdges p.1).getD p.2 (0, 0)).2
            (2 * (C * p.2 + t)) (midCol C (canonicalEdges p.1).length)))
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) :=
    mapWithInput (encA := encUnary) (const (encOut := encList encUnary) (List.range C))
      (computableInPolyTime_wallGraphExtEdgePair C)
  exact flatMapWithInput (encA := encUnary) hlist hbody

private theorem computableInPolyTime_wallGraph (C : ℕ) :
    ComputableInPolyTime (wallGraph C) encGraph encGraph := by
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    by fun_prop
  have hM := computableInPolyTime_wallHeight_graph C
  have hL := computableInPolyTime_wallCols_graph C
  have hverts : ComputableInPolyTime
      (fun G : Graph => List.range (G.distinctVertices.length *
        (wallHeight C (canonicalEdges G).length * wallCols C (canonicalEdges G).length)))
      encGraph (encList encNat) :=
    range_binary.comp (unary_mul' hn (unary_mul' hM hL))
  refine of_fun_eq (encGraph_mk_polyTime hverts
    ((listAppend (encPair encNat encNat)).comp
      ((computableInPolyTime_wallGraphWallEdges C).prod
        (computableInPolyTime_wallGraphExtEdges C)))) ?_
  intro G
  rfl

attribute [local fun_prop] computableInPolyTime_wallGraph

/-- `toCutWidth3` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toCutWidth3 :
    ComputableInPolyTime toCutWidth3 encCutWidth encCutWidth := by
  have hG : ComputableInPolyTime (fun x : CutWidthInstance => x.graph) encCutWidth encGraph :=
    encCutWidth_graph_polyTime id'
  have hb : ComputableInPolyTime (fun x : CutWidthInstance => x.bound) encCutWidth encNat :=
    encCutWidth_bound_polyTime id'
  have hm : ComputableInPolyTime (fun x : CutWidthInstance => (canonicalEdges x.graph).length)
      encCutWidth encNat := unary_to_binary.comp (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun x : CutWidthInstance => decide ((canonicalEdges x.graph).length ≤ x.bound))
      encCutWidth encBool := binary_le' hm hb
  have hM : ComputableInPolyTime
      (fun x : CutWidthInstance => wallHeight 2 (canonicalEdges x.graph).length)
      encCutWidth encNat := unary_to_binary.comp (by fun_prop)
  have hbound : ComputableInPolyTime
      (fun x : CutWidthInstance => wallHeight 2 (canonicalEdges x.graph).length + 2 * x.bound + 1)
      encCutWidth encNat := by fun_prop
  have hmain : ComputableInPolyTime
      (fun x : CutWidthInstance =>
        (⟨wallGraph 2 x.graph, wallHeight 2 (canonicalEdges x.graph).length + 2 * x.bound + 1⟩ :
          CutWidthInstance))
      encCutWidth encCutWidth :=
    encCutWidth_mk_polyTime ((computableInPolyTime_wallGraph 2).comp hG) hbound
  exact (hcond.ite (const ⟨⟨[], []⟩, 0⟩) hmain).of_enc_eq fun x => congrArg encCutWidth (by
    unfold toCutWidth3; dsimp only; by_cases h : (canonicalEdges x.graph).length ≤ x.bound <;>
      simp [h])

/-- `toLinearRankWidth` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toLinearRankWidth :
    ComputableInPolyTime toLinearRankWidth encCutWidth encLinearRankWidth := by
  have hG : ComputableInPolyTime (fun x : CutWidthInstance => x.graph) encCutWidth encGraph :=
    encCutWidth_graph_polyTime id'
  have hb : ComputableInPolyTime (fun x : CutWidthInstance => x.bound) encCutWidth encNat :=
    encCutWidth_bound_polyTime id'
  have hm : ComputableInPolyTime (fun x : CutWidthInstance => (canonicalEdges x.graph).length)
      encCutWidth encNat := unary_to_binary.comp (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun x : CutWidthInstance => decide ((canonicalEdges x.graph).length ≤ x.bound))
      encCutWidth encBool := binary_le' hm hb
  have hM : ComputableInPolyTime
      (fun x : CutWidthInstance => wallHeight 1 (canonicalEdges x.graph).length)
      encCutWidth encNat := unary_to_binary.comp (by fun_prop)
  have hbound : ComputableInPolyTime
      (fun x : CutWidthInstance => wallHeight 1 (canonicalEdges x.graph).length + x.bound)
      encCutWidth encNat := by fun_prop
  have hmain : ComputableInPolyTime
      (fun x : CutWidthInstance =>
        (⟨wallGraph 1 x.graph, wallHeight 1 (canonicalEdges x.graph).length + x.bound⟩ :
          LinearRankWidthInstance))
      encCutWidth encLinearRankWidth :=
    encLinearRankWidth_mk_polyTime ((computableInPolyTime_wallGraph 1).comp hG) hbound
  exact (hcond.ite (const ⟨⟨[], []⟩, 0⟩) hmain).of_enc_eq fun x => congrArg encLinearRankWidth (by
    unfold toLinearRankWidth; dsimp only; by_cases h : (canonicalEdges x.graph).length ≤ x.bound <;>
      simp [h])

theorem toCutWidth3_of_ge {x : CutWidthInstance}
    (h : (canonicalEdges x.graph).length ≤ x.bound) :
    toCutWidth3 x = ⟨⟨[], []⟩, 0⟩ := by
  simp [toCutWidth3, h]

theorem toCutWidth3_of_lt {x : CutWidthInstance}
    (h : x.bound < (canonicalEdges x.graph).length) :
    toCutWidth3 x = ⟨wallGraph 2 x.graph,
      wallHeight 2 (canonicalEdges x.graph).length + 2 * x.bound + 1⟩ := by
  simp [toCutWidth3, not_le.mpr h]

theorem toLinearRankWidth_of_ge {x : CutWidthInstance}
    (h : (canonicalEdges x.graph).length ≤ x.bound) :
    toLinearRankWidth x = ⟨⟨[], []⟩, 0⟩ := by
  simp [toLinearRankWidth, h]

theorem toLinearRankWidth_of_lt {x : CutWidthInstance}
    (h : x.bound < (canonicalEdges x.graph).length) :
    toLinearRankWidth x = ⟨wallGraph 1 x.graph,
      wallHeight 1 (canonicalEdges x.graph).length + x.bound⟩ := by
  simp [toLinearRankWidth, not_le.mpr h]

/-! ### Abstract Brick-Slab Wall Graph on `Fin n × Fin M × Fin L` -/

/-- Whether column `c` carries a vertical edge between rows `r` and `r + 1` in a brick-slab wall
with `Q` slabs per wing (`L = 6 * Q + 2`). -/
@[expose] def hasVertEdge (Q r c : ℕ) : Prop :=
  (∃ q < Q,
      (c = 3 * q ∧ r % 2 = 0) ∨
      (c = 3 * q + 1 ∧ r % 2 = 1) ∨
      (c = 3 * Q + 2 + 3 * q ∧ r % 2 = 0) ∨
      (c = 3 * Q + 3 + 3 * q ∧ r % 2 = 1))

instance instDecidableHasVertEdge (Q r c : ℕ) : Decidable (hasVertEdge Q r c) := by
  unfold hasVertEdge
  infer_instance

/-- Exact predicate for adjacency in the brick-slab wall model on `Fin n × Fin M × Fin L`
built from a simple graph `H : SimpleGraph (Fin n)` with canonical edge list `es` (`es.length = m`)
and multiplicity `C`. -/
abbrev WallVert (n M L : ℕ) : Type := Fin n × Fin M × Fin L

theorem card_wallVert (n M L : ℕ) : Fintype.card (WallVert n M L) = n * (M * L) := by
  simp [WallVert, Fintype.card_prod, Fintype.card_fin]

/-- Adjacency in the brick-slab wall simple graph on `WallVert n (wallHeight C es.length)
(wallCols C es.length)` for a duplicate-free list `es` of pairs `(i, j)` (`i < j < n`). -/
@[expose] def wallSimpleGraph (C n : ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    SimpleGraph (WallVert n (wallHeight C es.length) (wallCols C es.length)) where
  Adj a b :=
    let Q := wingSlabs C es.length
    let S := midCol C es.length
    (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ (a.2.2.val + 1 = b.2.2.val ∨ b.2.2.val + 1 = a.2.2.val)) ∨
    (a.1 = b.1 ∧ a.2.2 = b.2.2 ∧
      ((a.2.1.val + 1 = b.2.1.val ∧ hasVertEdge Q a.2.1.val a.2.2.val) ∨
       (b.2.1.val + 1 = a.2.1.val ∧ hasVertEdge Q b.2.1.val a.2.2.val))) ∨
    (a.2.2.val = S ∧ b.2.2.val = S ∧ a.2.1 = b.2.1 ∧
      ∃ (eIdx : Fin es.length) (t : Fin C),
        a.2.1.val = 2 * (C * eIdx.val + t.val) ∧
        ((a.1.val = (es[eIdx.val]).1 ∧ b.1.val = (es[eIdx.val]).2) ∨
         (a.1.val = (es[eIdx.val]).2 ∧ b.1.val = (es[eIdx.val]).1)))
  symm := ⟨fun a b h => by
    rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3, eIdx, t, hr, h4 | h4⟩
    · exact Or.inl ⟨h1.symm, h2.symm, Or.inr h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm, Or.inl h3⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, Or.inr (h2 ▸ h3)⟩)
    · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, Or.inl (h2 ▸ h3)⟩)
    · exact Or.inr (Or.inr ⟨h2, h1, h3.symm, eIdx, t, h3 ▸ hr, Or.inr ⟨h4.2, h4.1⟩⟩)
    · exact Or.inr (Or.inr ⟨h2, h1, h3.symm, eIdx, t, h3 ▸ hr, Or.inl ⟨h4.2, h4.1⟩⟩)⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨_, _, h3 | h3⟩ | ⟨_, _, ⟨h3, _⟩ | ⟨h3, _⟩⟩ | ⟨_, _, _, eIdx, _, _, h4 | h4⟩
    · omega
    · omega
    · omega
    · omega
    · have := hes (es[eIdx.val]) (List.getElem_mem eIdx.isLt); omega
    · have := hes (es[eIdx.val]) (List.getElem_mem eIdx.isLt); omega⟩

instance instDecidableRelWallSimpleGraph (C n : ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    DecidableRel (wallSimpleGraph C n es hes).Adj := by
  intro a b
  unfold wallSimpleGraph
  dsimp only
  infer_instance

/-! ### Helper Properties of `canonicalEdges` and `wallGraph ≃g wallSimpleGraph` -/

theorem canonicalEdges_mem_iff (G : Cslib.Complexity.Graph) (p : ℕ × ℕ) :
    p ∈ canonicalEdges G ↔
      p.1 < p.2 ∧ p.2 < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD p.1 0) (G.distinctVertices.getD p.2 0) := by
  simp only [canonicalEdges, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, hmem⟩
    split_ifs at hmem with hc
    · simp only [List.mem_singleton] at hmem
      subst hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hc
      exact ⟨hc.1, hj, hc.2⟩
    · exact absurd hmem List.not_mem_nil
  · rintro ⟨hlt, hj, hadj⟩
    refine ⟨p.1, lt_trans hlt hj, p.2, hj, ?_⟩
    have hc : (decide (p.1 < p.2) &&
        G.adjBool (G.distinctVertices.getD p.1 0) (G.distinctVertices.getD p.2 0)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
      exact ⟨hlt, hadj⟩
    rw [ite_eq_left hc]
    exact List.mem_singleton_self _

theorem nodup_canonicalEdges (G : Cslib.Complexity.Graph) : (canonicalEdges G).Nodup := by
  unfold canonicalEdges
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ => by split_ifs <;> simp, ?_⟩
    exact List.nodup_range.imp_of_mem fun {j₁ j₂} _ _ hne p hp1 hp2 => by
      dsimp only at hp1 hp2
      split_ifs at hp1 hp2
      · simp only [List.mem_singleton] at hp1 hp2
        exact hne (congrArg Prod.snd (hp1.symm.trans hp2))
      all_goals exact absurd ‹_› List.not_mem_nil
  · exact List.nodup_range.imp_of_mem fun {i₁ i₂} _ _ hne p hp1 hp2 => by
      simp only [List.mem_flatMap, List.mem_range] at hp1 hp2
      obtain ⟨j₁, _, hj1⟩ := hp1
      obtain ⟨j₂, _, hj2⟩ := hp2
      split_ifs at hj1 hj2
      · simp only [List.mem_singleton] at hj1 hj2
        exact hne (congrArg Prod.fst (hj1.symm.trans hj2))
      all_goals exact absurd ‹_› List.not_mem_nil

theorem length_canonicalEdges_eq_card_edgeFinset (G : Cslib.Complexity.Graph) :
    (canonicalEdges G).length = G.induced.edgeFinset.card := by
  rw [← List.toFinset_card_of_nodup (nodup_canonicalEdges G)]
  refine Finset.card_bij
    (fun p hp =>
      have hp' := (canonicalEdges_mem_iff G p).mp (List.mem_toFinset.mp hp)
      s(G.vertexEquiv ⟨p.1, lt_trans hp'.1 hp'.2.1⟩, G.vertexEquiv ⟨p.2, hp'.2.1⟩))
    ?_ ?_ ?_
  · intro p hp
    have hp' := (canonicalEdges_mem_iff G p).mp (List.mem_toFinset.mp hp)
    rw [SimpleGraph.mem_edgeFinset]
    change G.toSimpleGraph.Adj (G.vertexEquiv ⟨p.1, lt_trans hp'.1 hp'.2.1⟩).1
      (G.vertexEquiv ⟨p.2, hp'.2.1⟩).1
    rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
    exact hp'.2.2
  · intro p hp q hq heq
    have hp' := (canonicalEdges_mem_iff G p).mp (List.mem_toFinset.mp hp)
    have hq' := (canonicalEdges_mem_iff G q).mp (List.mem_toFinset.mp hq)
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (congrArg Fin.val (G.vertexEquiv.injective h1))
        (congrArg Fin.val (G.vertexEquiv.injective h2))
    · have e1 := congrArg Fin.val (G.vertexEquiv.injective h1)
      have e2 := congrArg Fin.val (G.vertexEquiv.injective h2)
      dsimp only at e1 e2
      omega
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      have hadj : G.toSimpleGraph.Adj u.1 v.1 := he
      let i := G.vertexEquiv.symm u
      let j := G.vertexEquiv.symm v
      have hij : i ≠ j := fun h => hadj.ne (congrArg Subtype.val (G.vertexEquiv.symm.injective h))
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · refine ⟨(i.val, j.val), List.mem_toFinset.mpr ((canonicalEdges_mem_iff G _).mpr
          ⟨hlt, j.isLt, ?_⟩), ?_⟩
        · rw [← Graph.vertexEquiv_apply G i, ← Graph.vertexEquiv_apply G j,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact hadj
        · simp [i, j]
      · refine ⟨(j.val, i.val), List.mem_toFinset.mpr ((canonicalEdges_mem_iff G _).mpr
          ⟨hgt, i.isLt, ?_⟩), ?_⟩
        · rw [← Graph.vertexEquiv_apply G j, ← Graph.vertexEquiv_apply G i,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact hadj.symm
        · simp [i, j, Sym2.eq_swap]

/-- `wallVertIdx M L` gives a bijection `WallVert n M L ≃ Fin (n * (M * L))`. -/
def wallVertEquiv (n M L : ℕ) (hM : 0 < M) (hL : 0 < L) :
    WallVert n M L ≃ { k : ℕ // k ∈ List.range (n * (M * L)) } where
  toFun a := ⟨wallVertIdx M L a.1.val a.2.1.val a.2.2.val, List.mem_range.mpr (by
    unfold wallVertIdx
    have h1 : a.2.1.val * L + a.2.2.val < M * L := by
      have : (a.2.1.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L a.2.1.isLt
      nlinarith [a.2.2.isLt]
    have h2 : (a.1.val + 1) * (M * L) ≤ n * (M * L) := Nat.mul_le_mul_right (M * L) a.1.isLt
    nlinarith)⟩
  invFun k :=
    have hk : k.1 < n * (M * L) := List.mem_range.mp k.2
    have hML : 0 < M * L := Nat.mul_pos hM hL
    (⟨k.1 / (M * L), (Nat.div_lt_iff_lt_mul hML).mpr hk⟩,
     ⟨(k.1 % (M * L)) / L, (Nat.div_lt_iff_lt_mul hL).mpr (Nat.mod_lt _ hML)⟩,
     ⟨(k.1 % (M * L)) % L, Nat.mod_lt _ hL⟩)
  left_inv a := by
    have hML : 0 < M * L := Nat.mul_pos hM hL
    have hrem : a.2.1.val * L + a.2.2.val < M * L := by
      have : (a.2.1.val + 1) * L ≤ M * L := Nat.mul_le_mul_right L a.2.1.isLt
      nlinarith [a.2.2.isLt]
    have hdiv1 : (a.1.val * (M * L) + (a.2.1.val * L + a.2.2.val)) / (M * L) = a.1.val := by
      rw [Nat.mul_comm a.1.val, Nat.mul_add_div hML, Nat.div_eq_of_lt hrem, add_zero]
    have hmod1 : (a.1.val * (M * L) + (a.2.1.val * L + a.2.2.val)) % (M * L) =
        a.2.1.val * L + a.2.2.val := by
      rw [Nat.mul_comm a.1.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    have hdiv2 : (a.2.1.val * L + a.2.2.val) / L = a.2.1.val := by
      rw [Nat.mul_comm a.2.1.val, Nat.mul_add_div hL, Nat.div_eq_of_lt a.2.2.isLt, add_zero]
    have hmod2 : (a.2.1.val * L + a.2.2.val) % L = a.2.2.val := by
      rw [Nat.mul_comm a.2.1.val, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2.2.isLt]
    ext
    · simp [wallVertIdx, add_assoc, hdiv1]
    · simp [wallVertIdx, add_assoc, hmod1, hdiv2]
    · simp [wallVertIdx, add_assoc, hmod1, hmod2]
  right_inv k := by
    apply Subtype.ext
    simp only [wallVertIdx]
    have h1 := Nat.div_add_mod (k.1 % (M * L)) L
    have h2 := Nat.div_add_mod k.1 (M * L)
    linarith

private theorem wallVertIdx_inj {M L v₁ r₁ c₁ v₂ r₂ c₂ : ℕ}
    (hr₁ : r₁ < M) (hc₁ : c₁ < L) (hr₂ : r₂ < M) (hc₂ : c₂ < L)
    (heq : wallVertIdx M L v₁ r₁ c₁ = wallVertIdx M L v₂ r₂ c₂) :
    v₁ = v₂ ∧ r₁ = r₂ ∧ c₁ = c₂ := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hr₁
  have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hc₁
  have hML : 0 < M * L := Nat.mul_pos hM hL
  have hrem1 : r₁ * L + c₁ < M * L := by
    have : (r₁ + 1) * L ≤ M * L := Nat.mul_le_mul_right L hr₁; nlinarith
  have hrem2 : r₂ * L + c₂ < M * L := by
    have : (r₂ + 1) * L ≤ M * L := Nat.mul_le_mul_right L hr₂; nlinarith
  unfold wallVertIdx at heq
  have hv : v₁ = v₂ := by
    have h1 : (v₁ * (M * L) + (r₁ * L + c₁)) / (M * L) = v₁ := by
      rw [Nat.mul_comm v₁, Nat.mul_add_div hML, Nat.div_eq_of_lt hrem1, add_zero]
    have h2 : (v₂ * (M * L) + (r₂ * L + c₂)) / (M * L) = v₂ := by
      rw [Nat.mul_comm v₂, Nat.mul_add_div hML, Nat.div_eq_of_lt hrem2, add_zero]
    rw [← h1, ← h2, show v₁ * (M * L) + (r₁ * L + c₁) = v₂ * (M * L) + (r₂ * L + c₂) by omega]
  subst hv
  have hrc : r₁ * L + c₁ = r₂ * L + c₂ := by omega
  have hr : r₁ = r₂ := by
    have h1 : (r₁ * L + c₁) / L = r₁ := by
      rw [Nat.mul_comm r₁, Nat.mul_add_div hL, Nat.div_eq_of_lt hc₁, add_zero]
    have h2 : (r₂ * L + c₂) / L = r₂ := by
      rw [Nat.mul_comm r₂, Nat.mul_add_div hL, Nat.div_eq_of_lt hc₂, add_zero]
    rw [← h1, ← h2, hrc]
  subst hr
  exact ⟨rfl, rfl, by omega⟩

/-- The encoded graph `(wallGraph C G).induced` is isomorphic to `wallSimpleGraph`. -/
def wallGraph_iso (C : ℕ) (G : Cslib.Complexity.Graph) :
    (wallGraph C G).induced ≃g
      wallSimpleGraph C G.distinctVertices.length (canonicalEdges G)
        (fun e he => let h := (canonicalEdges_mem_iff G e).mp he; ⟨h.1, h.2.1⟩) := by
  have hM : 0 < wallHeight C (canonicalEdges G).length := by simp [wallHeight]
  have hL : 0 < wallCols C (canonicalEdges G).length := by simp [wallCols]
  let hes : ∀ e ∈ canonicalEdges G, e.1 < e.2 ∧ e.2 < G.distinctVertices.length := fun e he =>
    let h := (canonicalEdges_mem_iff G e).mp he
    ⟨h.1, h.2.1⟩
  let e : { v // v ∈ (wallGraph C G).vertices } ≃
      WallVert G.distinctVertices.length (wallHeight C (canonicalEdges G).length)
        (wallCols C (canonicalEdges G).length) :=
    (wallVertEquiv G.distinctVertices.length (wallHeight C (canonicalEdges G).length)
      (wallCols C (canonicalEdges G).length) hM hL).symm
  refine ⟨e, ?_⟩
  intro x y
  obtain ⟨a, rfl⟩ := e.symm.surjective x
  obtain ⟨b, rfl⟩ := e.symm.surjective y
  simp only [Equiv.apply_symm_apply]
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  have hval : ∀ u : WallVert G.distinctVertices.length (wallHeight C (canonicalEdges G).length)
      (wallCols C (canonicalEdges G).length),
      (e.symm u).1 = (wallVertEquiv G.distinctVertices.length
        (wallHeight C (canonicalEdges G).length)
        (wallCols C (canonicalEdges G).length) hM hL u).1 :=
    fun _ => rfl
  rw [hval a, hval b]
  have hdir : ∀ (u v : WallVert G.distinctVertices.length (wallHeight C (canonicalEdges G).length)
      (wallCols C (canonicalEdges G).length)),
      ((wallVertEquiv G.distinctVertices.length (wallHeight C (canonicalEdges G).length)
          (wallCols C (canonicalEdges G).length) hM hL u).1,
       (wallVertEquiv G.distinctVertices.length (wallHeight C (canonicalEdges G).length)
          (wallCols C (canonicalEdges G).length) hM hL v).1) ∈ (wallGraph C G).edges ↔
        (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2.val + 1 = v.2.2.val) ∨
        (u.1 = v.1 ∧ u.2.2 = v.2.2 ∧ u.2.1.val + 1 = v.2.1.val ∧
          hasVertEdge (wingSlabs C (canonicalEdges G).length) u.2.1.val u.2.2.val) ∨
        (u.2.2.val = midCol C (canonicalEdges G).length ∧
          v.2.2.val = midCol C (canonicalEdges G).length ∧ u.2.1 = v.2.1 ∧
          ∃ (eIdx : Fin (canonicalEdges G).length) (t : Fin C),
            u.2.1.val = 2 * (C * eIdx.val + t.val) ∧
            u.1.val = ((canonicalEdges G)[eIdx.val]).1 ∧
            v.1.val = ((canonicalEdges G)[eIdx.val]).2) := by
    intro u v
    simp only [wallVertEquiv, Equiv.coe_fn_mk, wallGraph, wallGraphWallEdges, wallGraphExtEdges,
      List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, singleWallEdges]
    constructor
    · rintro (⟨w, hw, ((⟨r, hr, c, hc, hp⟩ | ⟨q, hq, (⟨r, hr, hp⟩ | ⟨r, hr, hp⟩)⟩) |
          ⟨q, hq, (⟨r, hr, hp⟩ | ⟨r, hr, hp⟩)⟩)⟩ | ⟨eIdx, heIdx, t, ht, hp⟩)
      · simp only [Prod.mk.injEq] at hp
        have hc1 : c < wallCols C (canonicalEdges G).length := by omega
        have hc2 : c + 1 < wallCols C (canonicalEdges G).length := by omega
        have h1 := wallVertIdx_inj u.2.1.isLt u.2.2.isLt hr hc1 hp.1.symm
        have h2 := wallVertIdx_inj v.2.1.isLt v.2.2.isLt hr hc2 hp.2.symm
        exact Or.inl ⟨Fin.ext (h1.1.trans h2.1.symm), Fin.ext (h1.2.1.trans h2.2.1.symm), by omega⟩
      · split_ifs at hp with hcond
        · simp only [List.mem_singleton, Prod.mk.injEq, Bool.and_eq_true,
            decide_eq_true_eq] at hp hcond
          have hcq : 3 * q < wallCols C (canonicalEdges G).length := by simp [wallCols]; omega
          have h1 := wallVertIdx_inj u.2.1.isLt u.2.2.isLt hr hcq hp.1
          have h2 := wallVertIdx_inj v.2.1.isLt v.2.2.isLt hcond.2 hcq hp.2
          exact Or.inr (Or.inl ⟨Fin.ext (h1.1.trans h2.1.symm), Fin.ext (h1.2.2.trans h2.2.2.symm),
            by omega, ⟨q, hq, Or.inl ⟨by omega, by omega⟩⟩⟩)
        · exact absurd hp List.not_mem_nil
      · split_ifs at hp with hcond
        · simp only [List.mem_singleton, Prod.mk.injEq, Bool.and_eq_true,
            decide_eq_true_eq] at hp hcond
          have hcq : 3 * q + 1 < wallCols C (canonicalEdges G).length := by simp [wallCols]; omega
          have h1 := wallVertIdx_inj u.2.1.isLt u.2.2.isLt hr hcq hp.1
          have h2 := wallVertIdx_inj v.2.1.isLt v.2.2.isLt hcond.2 hcq hp.2
          exact Or.inr (Or.inl ⟨Fin.ext (h1.1.trans h2.1.symm), Fin.ext (h1.2.2.trans h2.2.2.symm),
            by omega, ⟨q, hq, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩⟩)
        · exact absurd hp List.not_mem_nil
      · split_ifs at hp with hcond
        · simp only [List.mem_singleton, Prod.mk.injEq, Bool.and_eq_true,
            decide_eq_true_eq] at hp hcond
          have hcq : 3 * wingSlabs C (canonicalEdges G).length + 2 + 3 * q <
              wallCols C (canonicalEdges G).length := by simp [wallCols]; omega
          have h1 := wallVertIdx_inj u.2.1.isLt u.2.2.isLt hr hcq hp.1
          have h2 := wallVertIdx_inj v.2.1.isLt v.2.2.isLt hcond.2 hcq hp.2
          exact Or.inr (Or.inl ⟨Fin.ext (h1.1.trans h2.1.symm), Fin.ext (h1.2.2.trans h2.2.2.symm),
            by omega, ⟨q, hq, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩⟩)
        · exact absurd hp List.not_mem_nil
      · split_ifs at hp with hcond
        · simp only [List.mem_singleton, Prod.mk.injEq, Bool.and_eq_true,
            decide_eq_true_eq] at hp hcond
          have hcq : 3 * wingSlabs C (canonicalEdges G).length + 2 + 3 * q + 1 <
              wallCols C (canonicalEdges G).length := by simp [wallCols]; omega
          have h1 := wallVertIdx_inj u.2.1.isLt u.2.2.isLt hr hcq hp.1
          have h2 := wallVertIdx_inj v.2.1.isLt v.2.2.isLt hcond.2 hcq hp.2
          exact Or.inr (Or.inl ⟨Fin.ext (h1.1.trans h2.1.symm), Fin.ext (h1.2.2.trans h2.2.2.symm),
            by omega, ⟨q, hq, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩⟩)
        · exact absurd hp List.not_mem_nil
      · simp only [Prod.mk.injEq] at hp
        have hrlt : 2 * (C * eIdx + t) < wallHeight C (canonicalEdges G).length := by
          have h1 : C * eIdx + t < C * (canonicalEdges G).length := by
            have : C * (eIdx + 1) ≤ C * (canonicalEdges G).length := Nat.mul_le_mul_left C heIdx
            nlinarith
          simp only [wallHeight]
          nlinarith
        have hSlt : midCol C (canonicalEdges G).length < wallCols C (canonicalEdges G).length := by
          simp [midCol, wallCols]; omega
        have h1 := wallVertIdx_inj u.2.1.isLt u.2.2.isLt hrlt hSlt hp.1.symm
        have h2 := wallVertIdx_inj v.2.1.isLt v.2.2.isLt hrlt hSlt hp.2.symm
        have hget : (canonicalEdges G).getD eIdx (0, 0) = (canonicalEdges G)[eIdx] :=
          List.getD_eq_getElem (canonicalEdges G) (0, 0) heIdx
        rw [hget] at h1 h2
        exact Or.inr (Or.inr ⟨h1.2.2, h2.2.2, Fin.ext (h1.2.1.trans h2.2.1.symm),
          ⟨eIdx, heIdx⟩, ⟨t, ht⟩, h1.2.1, h1.1, h2.1⟩)
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3, q, hq, hv⟩ | ⟨h1, h2, h3, eIdx, t, hr, hu1, hv1⟩)
      · left
        refine ⟨u.1.val, u.1.isLt, Or.inl (Or.inl ⟨u.2.1.val, u.2.1.isLt, u.2.2.val, by omega, ?_⟩)⟩
        rw [h1, h2, h3]
      · left
        refine ⟨u.1.val, u.1.isLt, ?_⟩
        rcases hv with ⟨hc, hpar⟩ | ⟨hc, hpar⟩ | ⟨hc, hpar⟩ | ⟨hc, hpar⟩
        · refine Or.inl (Or.inr ⟨q, hq, Or.inl ⟨u.2.1.val, u.2.1.isLt, ?_⟩⟩)
          have hcond : (decide (u.2.1.val % 2 = 0) &&
              decide (u.2.1.val + 1 < wallHeight C (canonicalEdges G).length)) = true := by
            simp [hpar, show u.2.1.val + 1 < wallHeight C (canonicalEdges G).length by omega]
          rw [ite_eq_left hcond, List.mem_singleton, Prod.mk.injEq]
          exact ⟨by rw [hc], by rw [h1, ← h2, ← h3, hc]⟩
        · refine Or.inl (Or.inr ⟨q, hq, Or.inr ⟨u.2.1.val, u.2.1.isLt, ?_⟩⟩)
          have hcond : (decide (u.2.1.val % 2 = 1) &&
              decide (u.2.1.val + 1 < wallHeight C (canonicalEdges G).length)) = true := by
            simp [hpar, show u.2.1.val + 1 < wallHeight C (canonicalEdges G).length by omega]
          rw [ite_eq_left hcond, List.mem_singleton, Prod.mk.injEq]
          exact ⟨by rw [hc], by rw [h1, ← h2, ← h3, hc]⟩
        · refine Or.inr ⟨q, hq, Or.inl ⟨u.2.1.val, u.2.1.isLt, ?_⟩⟩
          have hcond : (decide (u.2.1.val % 2 = 0) &&
              decide (u.2.1.val + 1 < wallHeight C (canonicalEdges G).length)) = true := by
            simp [hpar, show u.2.1.val + 1 < wallHeight C (canonicalEdges G).length by omega]
          rw [ite_eq_left hcond, List.mem_singleton, Prod.mk.injEq]
          exact ⟨by rw [hc], by rw [h1, ← h2, ← h3, hc]⟩
        · refine Or.inr ⟨q, hq, Or.inr ⟨u.2.1.val, u.2.1.isLt, ?_⟩⟩
          have hcond : (decide (u.2.1.val % 2 = 1) &&
              decide (u.2.1.val + 1 < wallHeight C (canonicalEdges G).length)) = true := by
            simp [hpar, show u.2.1.val + 1 < wallHeight C (canonicalEdges G).length by omega]
          rw [ite_eq_left hcond, List.mem_singleton, Prod.mk.injEq]
          exact ⟨by rw [hc]; congr 1; omega, by rw [h1, ← h2, ← h3, hc]; congr 1; omega⟩
      · right
        refine ⟨eIdx.val, eIdx.isLt, t.val, t.isLt, ?_⟩
        rw [List.getD_eq_getElem (canonicalEdges G) (0, 0) eIdx.isLt, Prod.mk.injEq]
        exact ⟨by rw [← hu1, ← hr, ← h1], by rw [← hv1, ← h3, ← hr, ← h2]⟩
  rw [hdir a b, hdir b a]
  simp only [wallSimpleGraph]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro heq
      have hab : a = b := (wallVertEquiv G.distinctVertices.length
        (wallHeight C (canonicalEdges G).length) (wallCols C (canonicalEdges G).length)
        hM hL).injective (Subtype.ext heq)
      subst hab
      exact (wallSimpleGraph C G.distinctVertices.length (canonicalEdges G) hes).loopless.irrefl a h
    · rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, ⟨h3, hv⟩ | ⟨h3, hv⟩⟩ |
          ⟨h1, h2, h3, eIdx, t, hr, ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩⟩
      · exact Or.inl (Or.inl ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, h3⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨h1, h2, h3, hv⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2.symm, h3, h2 ▸ hv⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨h1, h2, h3, eIdx, t, hr, ha1, hb1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, h3.symm, eIdx, t, h3 ▸ hr, hb1, ha1⟩))
  · rintro ⟨_, (h | h)⟩
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, hv⟩ | ⟨h1, h2, h3, eIdx, t, hr, ha1, hb1⟩
      · exact Or.inl ⟨h1, h2, Or.inl h3⟩
      · exact Or.inr (Or.inl ⟨h1, h2, Or.inl ⟨h3, hv⟩⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, h3, eIdx, t, hr, Or.inl ⟨ha1, hb1⟩⟩)
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, hv⟩ | ⟨h1, h2, h3, eIdx, t, hr, hb1, ha1⟩
      · exact Or.inl ⟨h1.symm, h2.symm, Or.inr h3⟩
      · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, Or.inr ⟨h3, h2 ▸ hv⟩⟩)
      · exact Or.inr (Or.inr ⟨h2, h1, h3.symm, eIdx, t, h3 ▸ hr, Or.inr ⟨ha1, hb1⟩⟩)

/-! ### Degree Bound `Δ ≤ 3` for `wallSimpleGraph` -/

/-- Every vertex of `wallSimpleGraph C n es hes` has degree at most `3`. -/
theorem wallSimpleGraph_degree_le_three (C n : ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) (a : WallVert n (wallHeight C es.length)
      (wallCols C es.length)) :
    (wallSimpleGraph C n es hes).degree a ≤ 3 := by
  let M := wallHeight C es.length
  let Q := wingSlabs C es.length
  let L := wallCols C es.length
  let S := midCol C es.length
  let G := wallSimpleGraph C n es hes
  let leftN : Finset (WallVert n M L) :=
    if h : 0 < a.2.2.val then {(a.1, a.2.1, ⟨a.2.2.val - 1, by omega⟩)} else ∅
  let rightN : Finset (WallVert n M L) :=
    if h : a.2.2.val + 1 < L then {(a.1, a.2.1, ⟨a.2.2.val + 1, h⟩)} else ∅
  let extraN : Finset (WallVert n M L) :=
    Finset.univ.filter fun b =>
      (a.1 = b.1 ∧ a.2.2 = b.2.2 ∧
        ((a.2.1.val + 1 = b.2.1.val ∧ hasVertEdge Q a.2.1.val a.2.2.val) ∨
         (b.2.1.val + 1 = a.2.1.val ∧ hasVertEdge Q b.2.1.val a.2.2.val))) ∨
      (a.2.2.val = S ∧ b.2.2.val = S ∧ a.2.1 = b.2.1 ∧
        ∃ (eIdx : Fin es.length) (t : Fin C),
          a.2.1.val = 2 * (C * eIdx.val + t.val) ∧
          ((a.1.val = (es[eIdx.val]).1 ∧ b.1.val = (es[eIdx.val]).2) ∨
           (a.1.val = (es[eIdx.val]).2 ∧ b.1.val = (es[eIdx.val]).1)))
  have hsub : G.neighborFinset a ⊆ leftN ∪ rightN ∪ extraN := by
    intro b hb
    rw [SimpleGraph.mem_neighborFinset] at hb
    simp only [Finset.mem_union]
    rcases hb with ⟨h1, h2, h3 | h3⟩ | hv | he
    · left; right
      have hlt : a.2.2.val + 1 < L := by have := b.2.2.isLt; dsimp only [L]; omega
      simp only [rightN, hlt, ↓reduceDIte, Finset.mem_singleton]
      exact Prod.ext h1.symm (Prod.ext h2.symm (Fin.ext (by dsimp only; omega)))
    · left; left
      have hpos : 0 < a.2.2.val := by omega
      simp only [leftN, hpos, ↓reduceDIte, Finset.mem_singleton]
      exact Prod.ext h1.symm (Prod.ext h2.symm (Fin.ext (by dsimp only; omega)))
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hv⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr he⟩)
  have hl : leftN.card ≤ 1 := by dsimp only [leftN]; split_ifs <;> simp
  have hr : rightN.card ≤ 1 := by dsimp only [rightN]; split_ifs <;> simp
  have hextra : extraN.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ => ?_
    have h1 := (Finset.mem_filter.mp hb₁).2
    have h2 := (Finset.mem_filter.mp hb₂).2
    have hnoS : ∀ r, ¬ hasVertEdge Q r S := by
      rintro r ⟨q, hq, h | h | h | h⟩ <;> simp [S, midCol] at h <;> omega
    rcases h1 with ⟨ha1, hc1, ⟨hr1, hv1⟩ | ⟨hr1, hv1⟩⟩ | ⟨hS1, hbS1, hr1, e1, t1, hval1, he1⟩
    · rcases h2 with ⟨ha2, hc2, ⟨hr2, _⟩ | ⟨hr2, hv2⟩⟩ | ⟨hS2, _, _, _, _, _, _⟩
      · exact Prod.ext (ha1.symm.trans ha2) (Prod.ext (Fin.ext (by omega)) (hc1.symm.trans hc2))
      · exfalso
        rcases hv1 with ⟨q1, _, h1a | h1a | h1a | h1a⟩ <;>
        rcases hv2 with ⟨q2, _, h2a | h2a | h2a | h2a⟩ <;> omega
      · exact absurd (hS2 ▸ hv1) (hnoS _)
    · rcases h2 with ⟨ha2, hc2, ⟨hr2, hv2⟩ | ⟨hr2, _⟩⟩ | ⟨hS2, _, _, _, _, _, _⟩
      · exfalso
        rcases hv1 with ⟨q1, _, h1a | h1a | h1a | h1a⟩ <;>
        rcases hv2 with ⟨q2, _, h2a | h2a | h2a | h2a⟩ <;> omega
      · exact Prod.ext (ha1.symm.trans ha2) (Prod.ext (Fin.ext (by omega)) (hc1.symm.trans hc2))
      · exact absurd (hS2 ▸ hv1) (hnoS _)
    · rcases h2 with ⟨_, _, ⟨_, hv2⟩ | ⟨_, hv2⟩⟩ | ⟨_, hbS2, hr2, e2, t2, hval2, he2⟩
      · exact absurd (hS1 ▸ hv2) (hnoS _)
      · exact absurd (hS1 ▸ hv2) (hnoS _)
      · have hCpos : 0 < C := t1.pos
        have hsum : C * e1.val + t1.val = C * e2.val + t2.val := by omega
        have heq_e : e1 = e2 := Fin.ext (by
          have h1d : (C * e1.val + t1.val) / C = e1.val := by
            rw [Nat.mul_add_div hCpos, Nat.div_eq_of_lt t1.isLt, add_zero]
          have h2d : (C * e2.val + t2.val) / C = e2.val := by
            rw [Nat.mul_add_div hCpos, Nat.div_eq_of_lt t2.isLt, add_zero]
          rw [← h1d, ← h2d, hsum])
        subst heq_e
        have hlt := hes (es[e1.val]) (List.getElem_mem e1.isLt)
        have hbv : b₁.1 = b₂.1 := Fin.ext (by
          rcases he1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases he2 with ⟨h2a, h2b⟩ | ⟨h2a,
            h2b⟩ <;> omega)
        exact Prod.ext hbv (Prod.ext (hr1.symm.trans hr2) (Fin.ext (hbS1.trans hbS2.symm)))
  have hdeg : G.degree a = (G.neighborFinset a).card := rfl
  rw [hdeg]
  calc (G.neighborFinset a).card
      ≤ (leftN ∪ rightN ∪ extraN).card := Finset.card_le_card hsub
    _ ≤ (leftN ∪ rightN).card + extraN.card := Finset.card_union_le _ _
    _ ≤ leftN.card + rightN.card + extraN.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 1 + 1 + 1 := by omega

theorem hasMaxDegreeLe_wallGraph (C : ℕ) (G : Cslib.Complexity.Graph) :
    HasMaxDegreeLe 3 (wallGraph C G) := by
  rw [hasMaxDegreeLe_iff]
  intro v
  have hiso := wallGraph_iso C G
  rw [← hiso.degree_eq v]
  exact wallSimpleGraph_degree_le_three C G.distinctVertices.length (canonicalEdges G) _ (hiso v)

end WallReduction

end Papers.arxiv_2509_13238
