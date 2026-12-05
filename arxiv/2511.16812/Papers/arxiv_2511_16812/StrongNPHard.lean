module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2511_16812.Defs
public import Papers.arxiv_2511_16812.ThreeDMHard
public import Papers.arxiv_2511_16812.ThreePartitionBase
public import Papers.arxiv_2511_16812.ThreePartitionHard

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong NP-Hardness with Multiple Unlinked Blocks per Vertex (Theorem 4)

Formalizes Section 6 of *Minimizing Vertical Length in Linked
Bar Charts* (arXiv:2511.16812): minimizing vertical link length for a fixed bar order is strongly
NP-hard when vertices may have multiple unlinked blocks that can be ordered arbitrarily throughout
the linked blocks.

## Main definitions

- `Papers.arxiv_2511_16812.MultiUnlinkedChart`: linked bar chart in fixed left-to-right bar order
  where each bar carries an arbitrary multiset of unlinked block weights.
- `Papers.arxiv_2511_16812.encMultiUnlinkedChartUnary`: unary encoding of `MultiUnlinkedChart`
  capturing strong NP-hardness.
- `Papers.arxiv_2511_16812.MultiBarBlock`, `MultiUnlinkedChart.IsValidBarStacking`,
  `MultiUnlinkedChart.multiTotalVerticalLength`: noncrossing bar-stacking semantics with freely
  interleaved unlinked blocks and exact orthogonal vertical link length reusing `linkLengthAt`.
- `Papers.arxiv_2511_16812.MultiUnlinkedZeroLength`,
  `Papers.arxiv_2511_16812.MultiUnlinkedVerticalLengthDecision`: decision languages for zero and
  bounded total vertical link length.
- `Papers.arxiv_2511_16812.threePartitionToChart`: polynomial-time reduction from unary
  `ThreePartitionStrict` to unary `MultiUnlinkedZeroLength`.

## Main results

- `Papers.arxiv_2511_16812.computableInPolyTime_threePartitionToChart`: `threePartitionToChart` is
  polynomial-time computable under unary encodings.
- `Papers.arxiv_2511_16812.threePartitionToChart_mem_iff`: exact yes/no equivalence
  `threePartitionToChart S ∈ MultiUnlinkedZeroLength ↔ S ∈ ThreePartitionStrict`.
- `Papers.arxiv_2511_16812.multiUnlinkedZeroLength_npHard` and
  `Papers.arxiv_2511_16812.multiUnlinkedVerticalLength_npHard`: **Theorem 4**
  (`thm:nphardmultivertex`), strong NP-hardness of vertical link length minimization with multiple
  unlinked blocks per vertex.
-/

public section

namespace Papers.arxiv_2511_16812

open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Multi-Unlinked Linked Bar Chart Model and Unary Encoding -/

/-- A linked bar chart on `numBars` bars in fixed left-to-right order `0, ..., numBars - 1`, where
each bar may carry multiple unlinked blocks (`unlinkedWeights`) and undirected links `(u, v, w)`
(`u < v < numBars`) of weight `w`. -/
@[ext]
structure MultiUnlinkedChart where
  /-- Number of bars `n` in fixed left-to-right order. -/
  numBars : ℕ
  /-- For each bar `b < numBars`, the list (multiset) of unlinked block weights at bar `b`. -/
  unlinkedWeights : List (List ℕ)
  /-- Links `(u, v, w)` connecting bars `u < v < numBars` with block weight `w`. -/
  links : List (ℕ × ℕ × ℕ)
  deriving DecidableEq

/-- Unary encoding of a `MultiUnlinkedChart`: bar count, all unlinked block weights, link endpoints,
and link weights are encoded in unary (`encUnary`), capturing strong NP-hardness. -/
def encMultiUnlinkedChartUnary : MultiUnlinkedChart ↪ List Bool :=
  ⟨fun C =>
      encPair encUnary (encPair (encList (encList encUnary)) (encList encTripleUnary))
        (C.numBars, (C.unlinkedWeights, C.links)),
    fun C₁ C₂ h => by
      have h' := (encPair encUnary
        (encPair (encList (encList encUnary)) (encList encTripleUnary))).injective h
      rcases Prod.mk.inj h' with ⟨h1, h23⟩
      rcases Prod.mk.inj h23 with ⟨h2, h3⟩
      exact MultiUnlinkedChart.ext h1 h2 h3⟩

/-- A single block stacked inside a bar of a `MultiUnlinkedChart`: either a leftward linked block
to neighbor `neighbor < b`, a rightward linked block to neighbor `neighbor > b`, or an unlinked
block of weight `wt`. -/
inductive MultiBarBlock where
  /-- Leftward linked block connecting to bar `neighbor` with weight `wt`. -/
  | leftLink (neighbor : ℕ) (wt : ℕ)
  /-- Rightward linked block connecting to bar `neighbor` with weight `wt`. -/
  | rightLink (neighbor : ℕ) (wt : ℕ)
  /-- Unlinked block of weight `wt`. -/
  | unlinked (wt : ℕ)
  deriving DecidableEq

/-- Height (weight) of a `MultiBarBlock`. -/
def MultiBarBlock.blkWeight : MultiBarBlock → ℕ
  | .leftLink _ w => w
  | .rightLink _ w => w
  | .unlinked w => w

/-- Total height of a stacked sequence of blocks. -/
def barStackHeight (stk : List MultiBarBlock) : ℕ :=
  (stk.map MultiBarBlock.blkWeight).sum

/-- Leftward linked blocks appearing in `stk`, in bottom-to-top stacking order. -/
def leftBlocksOf (stk : List MultiBarBlock) : List (ℕ × ℕ) :=
  stk.filterMap fun
    | .leftLink u w => some (u, w)
    | _ => none

/-- Rightward linked blocks appearing in `stk`, in bottom-to-top stacking order. -/
def rightBlocksOf (stk : List MultiBarBlock) : List (ℕ × ℕ) :=
  stk.filterMap fun
    | .rightLink v w => some (v, w)
    | _ => none

/-- Unlinked block weights appearing in `stk`, in bottom-to-top stacking order. -/
def unlinkedOf (stk : List MultiBarBlock) : List ℕ :=
  stk.filterMap fun
    | .unlinked w => some w
    | _ => none

private lemma leftBlocksOf_nil : leftBlocksOf [] = [] := rfl
private lemma leftBlocksOf_cons_left (u w : ℕ) (as : List MultiBarBlock) :
    leftBlocksOf (.leftLink u w :: as) = (u, w) :: leftBlocksOf as := rfl
private lemma leftBlocksOf_cons_right (v w : ℕ) (as : List MultiBarBlock) :
    leftBlocksOf (.rightLink v w :: as) = leftBlocksOf as := rfl
private lemma leftBlocksOf_cons_unlinked (w : ℕ) (as : List MultiBarBlock) :
    leftBlocksOf (.unlinked w :: as) = leftBlocksOf as := rfl
private lemma leftBlocksOf_append (a b : List MultiBarBlock) :
    leftBlocksOf (a ++ b) = leftBlocksOf a ++ leftBlocksOf b := List.filterMap_append

private lemma rightBlocksOf_nil : rightBlocksOf [] = [] := rfl
private lemma rightBlocksOf_cons_left (u w : ℕ) (as : List MultiBarBlock) :
    rightBlocksOf (.leftLink u w :: as) = rightBlocksOf as := rfl
private lemma rightBlocksOf_cons_right (v w : ℕ) (as : List MultiBarBlock) :
    rightBlocksOf (.rightLink v w :: as) = (v, w) :: rightBlocksOf as := rfl
private lemma rightBlocksOf_cons_unlinked (w : ℕ) (as : List MultiBarBlock) :
    rightBlocksOf (.unlinked w :: as) = rightBlocksOf as := rfl
private lemma rightBlocksOf_append (a b : List MultiBarBlock) :
    rightBlocksOf (a ++ b) = rightBlocksOf a ++ rightBlocksOf b := List.filterMap_append

private lemma unlinkedOf_nil : unlinkedOf [] = [] := rfl
private lemma unlinkedOf_cons_left (u w : ℕ) (as : List MultiBarBlock) :
    unlinkedOf (.leftLink u w :: as) = unlinkedOf as := rfl
private lemma unlinkedOf_cons_right (v w : ℕ) (as : List MultiBarBlock) :
    unlinkedOf (.rightLink v w :: as) = unlinkedOf as := rfl
private lemma unlinkedOf_cons_unlinked (w : ℕ) (as : List MultiBarBlock) :
    unlinkedOf (.unlinked w :: as) = w :: unlinkedOf as := rfl
private lemma unlinkedOf_append (a b : List MultiBarBlock) :
    unlinkedOf (a ++ b) = unlinkedOf a ++ unlinkedOf b := List.filterMap_append

/-- Cumulative height of all blocks strictly below the first occurrence of `blk` in `stk`. -/
def heightBelow (stk : List MultiBarBlock) (blk : MultiBarBlock) : ℕ :=
  barStackHeight (stk.takeWhile fun x => x != blk)

/-- Vertical center coordinate of block `blk` in stacking `stk`. -/
noncomputable def blockCenter (stk : List MultiBarBlock) (blk : MultiBarBlock) : ℝ :=
  (heightBelow stk blk : ℝ) + (blk.blkWeight : ℝ) / 2

namespace MultiUnlinkedChart

/-- Well-formedness of a `MultiUnlinkedChart`: one unlinked-weight list per bar, every link
satisfies `u < v < numBars`, and links form a simple graph (no parallel links). -/
@[expose] def WellFormed (C : MultiUnlinkedChart) : Prop :=
  C.unlinkedWeights.length = C.numBars ∧
  (∀ e ∈ C.links, e.1 < e.2.1 ∧ e.2.1 < C.numBars) ∧
  (C.links.map fun e => (e.1, e.2.1)).Nodup

/-- Leftward incident `(neighbor, weight)` pairs of bar `b`. -/
def leftIncident (C : MultiUnlinkedChart) (b : ℕ) : List (ℕ × ℕ) :=
  (C.links.filter fun e => e.2.1 == b).map fun e => (e.1, e.2.2)

/-- Rightward incident `(neighbor, weight)` pairs of bar `b`. -/
def rightIncident (C : MultiUnlinkedChart) (b : ℕ) : List (ℕ × ℕ) :=
  (C.links.filter fun e => e.1 == b).map fun e => (e.2.1, e.2.2)

/-- Valid noncrossing bar stacking of bar `b`: leftward blocks match `leftIncident b` in strictly
decreasing neighbor order, rightward blocks match `rightIncident b` in strictly increasing neighbor
order, and unlinked blocks are any permutation of `unlinkedWeights[b]` interleaved arbitrarily. -/
@[expose] def IsValidBarStacking (C : MultiUnlinkedChart) (b : ℕ) (stk : List MultiBarBlock) :
    Prop :=
  (leftBlocksOf stk).Perm (C.leftIncident b) ∧
  ((leftBlocksOf stk).map Prod.fst).Pairwise (· > ·) ∧
  (rightBlocksOf stk).Perm (C.rightIncident b) ∧
  ((rightBlocksOf stk).map Prod.fst).Pairwise (· < ·) ∧
  (unlinkedOf stk).Perm (C.unlinkedWeights.getD b [])

/-- Total height of bar `b` (independent of block ordering). -/
def barHeight (C : MultiUnlinkedChart) (b : ℕ) : ℕ :=
  (C.unlinkedWeights.getD b []).sum +
  ((C.leftIncident b).map Prod.snd).sum +
  ((C.rightIncident b).map Prod.snd).sum

/-- Maximum height of all intermediate bars strictly between `u` and `v` (or `0` if none). -/
def interHeightNat (C : MultiUnlinkedChart) (u v : ℕ) : ℕ :=
  (((List.range C.numBars).filter fun x => u < x && x < v).map C.barHeight).foldr max 0

/-- Vertical length of link `e = (u, v, w)` under `stackings`, using `linkLengthAt`. -/
noncomputable def multiLinkLength (C : MultiUnlinkedChart)
    (stackings : ℕ → List MultiBarBlock) (e : ℕ × ℕ × ℕ) : ℝ :=
  LinkedBarChart.linkLengthAt (C.interHeightNat e.1 e.2.1 : ℝ)
    (blockCenter (stackings e.1) (.rightLink e.2.1 e.2.2))
    (blockCenter (stackings e.2.1) (.leftLink e.1 e.2.2))

/-- Total vertical link length of `C` under bar stackings `stackings`. -/
noncomputable def multiTotalVerticalLength (C : MultiUnlinkedChart)
    (stackings : ℕ → List MultiBarBlock) : ℝ :=
  (C.links.map (C.multiLinkLength stackings)).sum

/-- Total vertical link length is always nonnegative. -/
lemma multiTotalVerticalLength_nonneg (C : MultiUnlinkedChart)
    (stackings : ℕ → List MultiBarBlock) : 0 ≤ C.multiTotalVerticalLength stackings := by
  unfold multiTotalVerticalLength multiLinkLength
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
  exact LinkedBarChart.linkLengthAt_nonneg _ _ _

/-- Every valid bar stacking has total height equal to `C.barHeight b`. -/
lemma barStackHeight_eq_barHeight {C : MultiUnlinkedChart} {b : ℕ} {stk : List MultiBarBlock}
    (h : C.IsValidBarStacking b stk) : barStackHeight stk = C.barHeight b := by
  have hsplit : ∀ l : List MultiBarBlock,
      barStackHeight l =
        (unlinkedOf l).sum + ((leftBlocksOf l).map Prod.snd).sum +
        ((rightBlocksOf l).map Prod.snd).sum := by
    intro l
    induction l with
    | nil => simp [barStackHeight, unlinkedOf_nil, leftBlocksOf_nil, rightBlocksOf_nil]
    | cons a as ih =>
      unfold barStackHeight at ih ⊢
      cases a with
      | leftLink u w =>
        simp only [List.map_cons, List.sum_cons, MultiBarBlock.blkWeight,
          unlinkedOf_cons_left, leftBlocksOf_cons_left, rightBlocksOf_cons_left]
        omega
      | rightLink v w =>
        simp only [List.map_cons, List.sum_cons, MultiBarBlock.blkWeight,
          unlinkedOf_cons_right, leftBlocksOf_cons_right, rightBlocksOf_cons_right]
        omega
      | unlinked w =>
        simp only [List.map_cons, List.sum_cons, MultiBarBlock.blkWeight,
          unlinkedOf_cons_unlinked, leftBlocksOf_cons_unlinked, rightBlocksOf_cons_unlinked]
        omega
  rw [hsplit stk, barHeight, h.2.2.2.2.sum_eq, (h.1.map Prod.snd).sum_eq,
    (h.2.2.1.map Prod.snd).sum_eq]

end MultiUnlinkedChart

/-- Language of well-formed `MultiUnlinkedChart`s admitting a valid noncrossing stacking with zero
total vertical link length. -/
@[expose] def MultiUnlinkedZeroLength : Set MultiUnlinkedChart :=
  { C | C.WellFormed ∧ ∃ stackings : ℕ → List MultiBarBlock,
      (∀ b < C.numBars, C.IsValidBarStacking b (stackings b)) ∧
      C.multiTotalVerticalLength stackings = 0 }

/-- Decision language for minimizing vertical link length with multiple unlinked blocks per bar:
`(C, B)` belongs to the language iff `C` is well-formed and admits a valid stacking with total
vertical link length `≤ B`. -/
@[expose] def MultiUnlinkedVerticalLengthDecision : Set (MultiUnlinkedChart × ℕ) :=
  { p | p.1.WellFormed ∧ ∃ stackings : ℕ → List MultiBarBlock,
      (∀ b < p.1.numBars, p.1.IsValidBarStacking b (stackings b)) ∧
      p.1.multiTotalVerticalLength stackings ≤ (p.2 : ℝ) }

/-! ### 2. The Reduction `threePartitionToChart` and Polynomial-Time Computability -/

/-- Unary-friendly division helper: for `b ≥ 1`, equals `a / b`. -/
def unaryDiv (a b : ℕ) : ℕ :=
  ((List.range a).filter fun q => decide ((q + 1) * b ≤ a)).length

/-- For any `b ≥ 1`, `unaryDiv a b = a / b`. -/
lemma unaryDiv_eq_div {a b : ℕ} (hb : 1 ≤ b) : unaryDiv a b = a / b := by
  unfold unaryDiv
  have hperm : ((List.range a).filter fun q => decide ((q + 1) * b ≤ a)).Perm
      (List.range (a / b)) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) List.nodup_range).2 fun q => ?_
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hle⟩
      have h1 : q + 1 ≤ a / b := (Nat.le_div_iff_mul_le (by omega)).2 hle
      omega
    · intro hlt
      have h1 : q + 1 ≤ a / b := by omega
      have hle : (q + 1) * b ≤ a := (Nat.le_div_iff_mul_le (by omega)).1 h1
      have hqa : q < a := by nlinarith
      exact ⟨hqa, hle⟩
  rw [hperm.length_eq, List.length_range]

/-- Decidable check that `S : List ℕ` satisfies the syntactic preconditions of
`ThreePartitionStrict`: `S.length = 3 * k` with `k ≥ 1`, `S.sum = k * T`, and every `s ∈ S`
strictly lies in `(T / 4, T / 2)`. -/
def strict3PSyntaxCheck (S : List ℕ) : Bool :=
  let k := unaryDiv S.length 3
  let total := S.sum
  let T := unaryDiv total k
  decide (1 ≤ k) && (3 * k == S.length) && (k * T == total) &&
    S.all fun s => decide (T < 4 * s && 2 * s < T)

/-- Fixed small well-formed no-instance of `MultiUnlinkedZeroLength` (bar 1 of height 4 forces
the single link `(0, 2, 1)` to have vertical length `7 > 0`). -/
def noZeroLengthChart : MultiUnlinkedChart :=
  ⟨3, [[], [4], []], [(0, 2, 1)]⟩

/-- Polynomial-time reduction from unary `ThreePartitionStrict` to unary `MultiUnlinkedZeroLength`
following Section 6 (`main.tex` L599–611): for valid `S` of length `3k` and target `T = S.sum / k`,
produces `2k - 1` bars with `S` as unlinked blocks of `B_0`, orange links `(0, 2i, 1)`, and green
height-fixing links `(2i - 1, 2i, i * T + (i - 1))` for `1 ≤ i ≤ k - 1`. -/
def threePartitionToChart (S : List ℕ) : MultiUnlinkedChart :=
  if strict3PSyntaxCheck S then
    let k := unaryDiv S.length 3
    let T := unaryDiv S.sum k
    let unlinked : List (List ℕ) := List.replicate 1 S ++ List.replicate (2 * k - 2) []
    let links : List (ℕ × ℕ × ℕ) :=
      (List.range (k - 1)).flatMap fun r =>
        let i := r + 1
        List.replicate 1 (0, (2 * i, 1)) ++
          List.replicate 1 (2 * i - 1, (2 * i, i * T + (i - 1)))
    ⟨2 * k - 1, unlinked, links⟩
  else
    noZeroLengthChart

private lemma computableInPolyTime_listSum :
    ComputableInPolyTime (fun S : List ℕ => S.sum) (encList encUnary) encUnary := by
  have hrep : ComputableInPolyTime
      (fun p : List ℕ × ℕ => List.replicate p.2 false)
      (encPair (encList encUnary) encUnary) (encList encBool) :=
    replicate (snd (encList encUnary) encUnary) (const false)
  have hfm : ComputableInPolyTime
      (fun S : List ℕ => S.flatMap fun n => List.replicate n false)
      (encList encUnary) (encList encBool) :=
    flatMapWithInput (encA := encUnary) (encB := encBool) id' hrep
  have hlen := (length_list encBool).comp hfm
  have hfn : (fun S : List ℕ => S.sum) =
      ((fun l : List Bool => l.length) ∘
        fun S : List ℕ => S.flatMap fun n => List.replicate n false) := by
    funext S
    simp only [Function.comp_def]
    induction S with
    | nil => simp
    | cons a as ih =>
      simp only [List.sum_cons, List.flatMap_cons, List.length_append, List.length_replicate, ih]
  rw [hfn]
  exact hlen

private lemma computableInPolyTime_unaryDiv {α : Type} {encIn : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => unaryDiv (f x) (g x)) encIn encUnary := by
  have hrange : ComputableInPolyTime (fun x => List.range (f x)) encIn (encList encUnary) :=
    range.comp hf
  have hpred : ComputableInPolyTime
      (fun p : α × ℕ => decide ((p.2 + 1) * g p.1 ≤ f p.1))
      (encPair encIn encUnary) encBool := by
    have hq : ComputableInPolyTime (fun p : α × ℕ => p.2) (encPair encIn encUnary) encUnary :=
      snd encIn encUnary
    have hfp : ComputableInPolyTime (fun p : α × ℕ => f p.1) (encPair encIn encUnary) encUnary :=
      hf.comp (fst encIn encUnary)
    have hgp : ComputableInPolyTime (fun p : α × ℕ => g p.1) (encPair encIn encUnary) encUnary :=
      hg.comp (fst encIn encUnary)
    exact unary_le' (unary_mul' (unary_add' hq (const 1)) hgp) hfp
  exact (length_list encUnary).comp
    (filterWithInput (encA := encUnary) hrange hpred)

private lemma computableInPolyTime_strict3PSyntaxCheck :
    ComputableInPolyTime strict3PSyntaxCheck (encList encUnary) encBool := by
  have hlen : ComputableInPolyTime (fun S : List ℕ => S.length) (encList encUnary) encUnary :=
    length_list encUnary
  have hk : ComputableInPolyTime (fun S : List ℕ => unaryDiv S.length 3)
      (encList encUnary) encUnary :=
    computableInPolyTime_unaryDiv hlen (const 3)
  have hsum : ComputableInPolyTime (fun S : List ℕ => S.sum) (encList encUnary) encUnary :=
    computableInPolyTime_listSum
  have hT : ComputableInPolyTime (fun S : List ℕ => unaryDiv S.sum (unaryDiv S.length 3))
      (encList encUnary) encUnary :=
    computableInPolyTime_unaryDiv hsum hk
  have hc1 : ComputableInPolyTime (fun S : List ℕ => decide (1 ≤ unaryDiv S.length 3))
      (encList encUnary) encBool :=
    unary_le' (const 1) hk
  have hc2 : ComputableInPolyTime (fun S : List ℕ => 3 * unaryDiv S.length 3 == S.length)
      (encList encUnary) encBool :=
    unary_beq (unary_mul' (const 3) hk) hlen
  have hc3 : ComputableInPolyTime
      (fun S : List ℕ => unaryDiv S.length 3 * unaryDiv S.sum (unaryDiv S.length 3) == S.sum)
      (encList encUnary) encBool :=
    unary_beq (unary_mul' hk hT) hsum
  have hpred : ComputableInPolyTime
      (fun p : List ℕ × ℕ =>
        decide (unaryDiv p.1.sum (unaryDiv p.1.length 3) < 4 * p.2 &&
          2 * p.2 < unaryDiv p.1.sum (unaryDiv p.1.length 3)))
      (encPair (encList encUnary) encUnary) encBool := by
    have hTp : ComputableInPolyTime
        (fun p : List ℕ × ℕ => unaryDiv p.1.sum (unaryDiv p.1.length 3))
        (encPair (encList encUnary) encUnary) encUnary :=
      hT.comp (fst (encList encUnary) encUnary)
    have hsp : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2)
        (encPair (encList encUnary) encUnary) encUnary :=
      snd (encList encUnary) encUnary
    have hfn : (fun p : List ℕ × ℕ =>
          decide (unaryDiv p.1.sum (unaryDiv p.1.length 3) < 4 * p.2 &&
            2 * p.2 < unaryDiv p.1.sum (unaryDiv p.1.length 3))) =
        (fun p : List ℕ × ℕ =>
          decide (unaryDiv p.1.sum (unaryDiv p.1.length 3) < 4 * p.2) &&
            decide (2 * p.2 < unaryDiv p.1.sum (unaryDiv p.1.length 3))) := by
      funext p; simp
    rw [hfn]; fun_prop
  have hc4 : ComputableInPolyTime
      (fun S : List ℕ => S.all fun s =>
        decide (unaryDiv S.sum (unaryDiv S.length 3) < 4 * s &&
          2 * s < unaryDiv S.sum (unaryDiv S.length 3)))
      (encList encUnary) encBool :=
    allWithInput (encA := encUnary) id' hpred
  unfold strict3PSyntaxCheck
  dsimp only
  fun_prop

/-- `threePartitionToChart` is polynomial-time computable under unary encodings. -/
theorem computableInPolyTime_threePartitionToChart :
    ComputableInPolyTime threePartitionToChart (encList encUnary) encMultiUnlinkedChartUnary := by
  have hlen : ComputableInPolyTime (fun S : List ℕ => S.length) (encList encUnary) encUnary :=
    length_list encUnary
  have hk : ComputableInPolyTime (fun S : List ℕ => unaryDiv S.length 3)
      (encList encUnary) encUnary :=
    computableInPolyTime_unaryDiv hlen (const 3)
  have hT : ComputableInPolyTime (fun S : List ℕ => unaryDiv S.sum (unaryDiv S.length 3))
      (encList encUnary) encUnary :=
    computableInPolyTime_unaryDiv computableInPolyTime_listSum hk
  have hnumBars : ComputableInPolyTime (fun S : List ℕ => 2 * unaryDiv S.length 3 - 1)
      (encList encUnary) encUnary :=
    unary_sub' (unary_mul' (const 2) hk) (const 1)
  have hunlinked : ComputableInPolyTime
      (fun S : List ℕ => List.replicate 1 S ++ List.replicate (2 * unaryDiv S.length 3 - 2) [])
      (encList encUnary) (encList (encList encUnary)) :=
    (listAppend (encList encUnary)).comp
      ((replicate (const 1) id').prod
        (replicate (unary_sub' (unary_mul' (const 2) hk) (const 2)) (const ([] : List ℕ))))
  have hlinks : ComputableInPolyTime
      (fun S : List ℕ =>
        (List.range (unaryDiv S.length 3 - 1)).flatMap fun r =>
          List.replicate 1 (0, (2 * (r + 1), 1)) ++
            List.replicate 1 (2 * (r + 1) - 1,
              (2 * (r + 1), (r + 1) * unaryDiv S.sum (unaryDiv S.length 3) + (r + 1 - 1))))
      (encList encUnary) (encList encTripleUnary) := by
    have hrange : ComputableInPolyTime (fun S : List ℕ => List.range (unaryDiv S.length 3 - 1))
        (encList encUnary) (encList encUnary) :=
      range.comp (unary_sub' hk (const 1))
    have hr : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2)
        (encPair (encList encUnary) encUnary) encUnary :=
      snd (encList encUnary) encUnary
    have hi : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2 + 1)
        (encPair (encList encUnary) encUnary) encUnary :=
      unary_add' hr (const 1)
    have h2i : ComputableInPolyTime (fun p : List ℕ × ℕ => 2 * (p.2 + 1))
        (encPair (encList encUnary) encUnary) encUnary :=
      unary_mul' (const 2) hi
    have hTp : ComputableInPolyTime
        (fun p : List ℕ × ℕ => unaryDiv p.1.sum (unaryDiv p.1.length 3))
        (encPair (encList encUnary) encUnary) encUnary :=
      hT.comp (fst (encList encUnary) encUnary)
    have horange : ComputableInPolyTime
        (fun p : List ℕ × ℕ => (0, (2 * (p.2 + 1), 1)))
        (encPair (encList encUnary) encUnary) encTripleUnary :=
      (const 0).prod (h2i.prod (const 1))
    have hgreenWt : ComputableInPolyTime
        (fun p : List ℕ × ℕ =>
          (p.2 + 1) * unaryDiv p.1.sum (unaryDiv p.1.length 3) + (p.2 + 1 - 1))
        (encPair (encList encUnary) encUnary) encUnary :=
      unary_add' (unary_mul' hi hTp) (unary_sub' hi (const 1))
    have hgreen : ComputableInPolyTime
        (fun p : List ℕ × ℕ =>
          (2 * (p.2 + 1) - 1,
            (2 * (p.2 + 1),
              (p.2 + 1) * unaryDiv p.1.sum (unaryDiv p.1.length 3) + (p.2 + 1 - 1))))
        (encPair (encList encUnary) encUnary) encTripleUnary :=
      (unary_sub' h2i (const 1)).prod (h2i.prod hgreenWt)
    have hstep : ComputableInPolyTime
        (fun p : List ℕ × ℕ =>
          List.replicate 1 (0, (2 * (p.2 + 1), 1)) ++
            List.replicate 1 (2 * (p.2 + 1) - 1,
              (2 * (p.2 + 1),
                (p.2 + 1) * unaryDiv p.1.sum (unaryDiv p.1.length 3) + (p.2 + 1 - 1))))
        (encPair (encList encUnary) encUnary) (encList encTripleUnary) :=
      (listAppend encTripleUnary).comp
        ((replicate (const 1) horange).prod (replicate (const 1) hgreen))
    exact flatMapWithInput (encA := encUnary) (encB := encTripleUnary) hrange hstep
  have hvalidRaw := hnumBars.prod (hunlinked.prod hlinks)
  have hmk : ComputableInPolyTime
      (fun p : ℕ × (List (List ℕ) × List (ℕ × ℕ × ℕ)) =>
        (⟨p.1, p.2.1, p.2.2⟩ : MultiUnlinkedChart))
      (encPair encUnary (encPair (encList (encList encUnary)) (encList encTripleUnary)))
      encMultiUnlinkedChartUnary :=
    of_eq fun _ => rfl
  have hvalid : ComputableInPolyTime
      (fun S : List ℕ =>
        let k := unaryDiv S.length 3
        let T := unaryDiv S.sum k
        let unlinked : List (List ℕ) := List.replicate 1 S ++ List.replicate (2 * k - 2) []
        let links : List (ℕ × ℕ × ℕ) :=
          (List.range (k - 1)).flatMap fun r =>
            let i := r + 1
            List.replicate 1 (0, (2 * i, 1)) ++
              List.replicate 1 (2 * i - 1, (2 * i, i * T + (i - 1)))
        (⟨2 * k - 1, unlinked, links⟩ : MultiUnlinkedChart))
      (encList encUnary) encMultiUnlinkedChartUnary :=
    hmk.comp hvalidRaw
  exact computableInPolyTime_strict3PSyntaxCheck.ite' hvalid (const noZeroLengthChart)

/-! ### 3. Structural Lemmas on Bar Stackings and the Reduction Gadget -/

private lemma strict3PSyntaxCheck_iff (S : List ℕ) :
    strict3PSyntaxCheck S = true ↔
      ∃ k T : ℕ, 1 ≤ k ∧ S.length = 3 * k ∧ S.sum = k * T ∧
        ∀ s ∈ S, T < 4 * s ∧ 2 * s < T := by
  unfold strict3PSyntaxCheck
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
    rcases h with ⟨⟨⟨hk1, hlen⟩, hsum⟩, hall⟩
    refine ⟨unaryDiv S.length 3, unaryDiv S.sum (unaryDiv S.length 3), hk1, hlen.symm, hsum.symm,
      fun s hs => ?_⟩
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hall s hs
  · rintro ⟨k, T, hk1, hlen, hsum, hall⟩
    have hdk : unaryDiv S.length 3 = k := by rw [unaryDiv_eq_div (by omega), hlen]; omega
    have hdT : unaryDiv S.sum k = T := by
      rw [unaryDiv_eq_div hk1, hsum, Nat.mul_div_cancel_left _ (by omega)]
    simp only [hdk, hdT, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
    exact ⟨⟨⟨hk1, by omega⟩, by omega⟩, fun s hs => by
      have := hall s hs; simp [this.1, this.2]⟩

private lemma foldr_max_le_iff (L : List ℕ) (c : ℕ) :
    L.foldr max 0 ≤ c ↔ ∀ x ∈ L, x ≤ c := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons, Nat.max_le, List.mem_cons, forall_eq_or_imp, ih]

private lemma blockList_length_split (l : List MultiBarBlock) :
    l.length = (leftBlocksOf l).length + (rightBlocksOf l).length + (unlinkedOf l).length := by
  induction l with
  | nil => simp [leftBlocksOf_nil, rightBlocksOf_nil, unlinkedOf_nil]
  | cons a as ih =>
    cases a with
    | leftLink u w =>
      simp only [List.length_cons, leftBlocksOf_cons_left, rightBlocksOf_cons_left,
        unlinkedOf_cons_left]
      omega
    | rightLink v w =>
      simp only [List.length_cons, leftBlocksOf_cons_right, rightBlocksOf_cons_right,
        unlinkedOf_cons_right]
      omega
    | unlinked w =>
      simp only [List.length_cons, leftBlocksOf_cons_unlinked, rightBlocksOf_cons_unlinked,
        unlinkedOf_cons_unlinked]
      omega

private lemma noZeroLengthChart_not_mem : noZeroLengthChart ∉ MultiUnlinkedZeroLength := by
  rintro ⟨_, stackings, hvalid, hzero⟩
  have h0 := hvalid 0 (by decide)
  have h2 := hvalid 2 (by decide)
  have hstk0 : stackings 0 = [.rightLink 2 1] := by
    obtain ⟨hL, _, hR, _, hU⟩ := h0
    have hL0 : leftBlocksOf (stackings 0) = [] := by
      simpa [noZeroLengthChart, MultiUnlinkedChart.leftIncident] using hL.eq_nil
    have hR0 : rightBlocksOf (stackings 0) = [(2, 1)] := by
      simpa [noZeroLengthChart, MultiUnlinkedChart.rightIncident] using hR.eq_singleton
    have hU0 : unlinkedOf (stackings 0) = [] := by
      simpa [noZeroLengthChart] using hU.eq_nil
    have hlen : (stackings 0).length = 1 := by
      rw [blockList_length_split, hL0, hR0, hU0]; rfl
    rcases hst : stackings 0 with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [hst] at hlen
    · cases a with
      | leftLink _ _ => simp [hst, leftBlocksOf_cons_left] at hL0
      | rightLink v w =>
        rw [hst, rightBlocksOf_cons_right, rightBlocksOf_nil] at hR0
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hR0
        rcases hR0 with ⟨rfl, rfl⟩; rfl
      | unlinked _ => simp [hst, unlinkedOf_cons_unlinked] at hU0
    · simp [hst] at hlen
  have hstk2 : stackings 2 = [.leftLink 0 1] := by
    obtain ⟨hL, _, hR, _, hU⟩ := h2
    have hL2 : leftBlocksOf (stackings 2) = [(0, 1)] := by
      simpa [noZeroLengthChart, MultiUnlinkedChart.leftIncident] using hL.eq_singleton
    have hR2 : rightBlocksOf (stackings 2) = [] := by
      simpa [noZeroLengthChart, MultiUnlinkedChart.rightIncident] using hR.eq_nil
    have hU2 : unlinkedOf (stackings 2) = [] := by
      simpa [noZeroLengthChart] using hU.eq_nil
    have hlen : (stackings 2).length = 1 := by
      rw [blockList_length_split, hL2, hR2, hU2]; rfl
    rcases hst : stackings 2 with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [hst] at hlen
    · cases a with
      | leftLink u w =>
        rw [hst, leftBlocksOf_cons_left, leftBlocksOf_nil] at hL2
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hL2
        rcases hL2 with ⟨rfl, rfl⟩; rfl
      | rightLink _ _ => simp [hst, rightBlocksOf_cons_right] at hR2
      | unlinked _ => simp [hst, unlinkedOf_cons_unlinked] at hU2
    · simp [hst] at hlen
  have hH : noZeroLengthChart.interHeightNat 0 2 = 4 := by decide
  unfold MultiUnlinkedChart.multiTotalVerticalLength MultiUnlinkedChart.multiLinkLength at hzero
  simp only [noZeroLengthChart, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at hzero
  change LinkedBarChart.linkLengthAt (noZeroLengthChart.interHeightNat 0 2 : ℝ)
    (blockCenter (stackings 0) (.rightLink 2 1))
    (blockCenter (stackings 2) (.leftLink 0 1)) = 0 at hzero
  rw [hH, hstk0, hstk2] at hzero
  unfold blockCenter heightBelow barStackHeight at hzero
  simp only [List.takeWhile_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    List.map_nil, List.sum_nil, MultiBarBlock.blkWeight, Nat.cast_zero, zero_add,
    Nat.cast_ofNat, Nat.cast_one] at hzero
  rw [LinkedBarChart.linkLengthAt_eq_of_le_left (by norm_num)] at hzero
  norm_num at hzero

private lemma pairwise_fst_perm_eq {l₁ l₂ : List (ℕ × ℕ)} {R : ℕ → ℕ → Prop}
    (hanti : ∀ a b, R a b → ¬ R b a)
    (hp : l₁.Perm l₂) (h1 : (l₁.map Prod.fst).Pairwise R) (h2 : (l₂.map Prod.fst).Pairwise R) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a as ih =>
    cases l₂ with
    | nil => exact (hp.symm.nil_eq).symm
    | cons b bs =>
      simp only [List.map_cons, List.pairwise_cons] at h1 h2
      have hab : a = b := by
        by_contra hne
        have ha_in : a ∈ bs := by
          rcases List.mem_cons.1 (hp.subset List.mem_cons_self) with rfl | h
          · exact absurd rfl hne
          · exact h
        have hb_in : b ∈ as := by
          rcases List.mem_cons.1 (hp.symm.subset List.mem_cons_self) with h | h
          · exact absurd h.symm hne
          · exact h
        have hRab : R a.1 b.1 := h1.1 b.1 (List.mem_map.2 ⟨b, hb_in, rfl⟩)
        have hRba : R b.1 a.1 := h2.1 a.1 (List.mem_map.2 ⟨a, ha_in, rfl⟩)
        exact hanti a.1 b.1 hRab hRba
      subst hab
      congr 1
      exact ih hp.cons_inv h1.2 h2.2

/-- Splits a bar stacking into the lists of unlinked block weights separated by `.rightLink`
blocks. -/
private def splitUnlinked : List MultiBarBlock → List (List ℕ)
  | [] => [[]]
  | .unlinked w :: rest =>
    match splitUnlinked rest with
    | g :: gs => (w :: g) :: gs
    | [] => [[w]]
  | .rightLink _ _ :: rest => [] :: splitUnlinked rest
  | .leftLink _ _ :: rest => splitUnlinked rest

private lemma splitUnlinked_ne_nil (stk : List MultiBarBlock) : splitUnlinked stk ≠ [] := by
  induction stk with
  | nil => simp [splitUnlinked]
  | cons a as ih =>
    cases a with
    | leftLink _ _ => simpa [splitUnlinked] using ih
    | rightLink _ _ => simp [splitUnlinked]
    | unlinked w =>
      unfold splitUnlinked
      cases splitUnlinked as <;> simp

private lemma splitUnlinked_length (stk : List MultiBarBlock) :
    (splitUnlinked stk).length = (rightBlocksOf stk).length + 1 := by
  induction stk with
  | nil => simp [splitUnlinked, rightBlocksOf_nil]
  | cons a as ih =>
    cases a with
    | leftLink _ _ => simpa [splitUnlinked, rightBlocksOf_cons_left] using ih
    | rightLink v w => simp [splitUnlinked, rightBlocksOf_cons_right, ih]
    | unlinked w =>
      simp only [splitUnlinked, rightBlocksOf_cons_unlinked]
      cases h : splitUnlinked as with
      | nil => exact absurd h (splitUnlinked_ne_nil as)
      | cons g gs => simp [h] at ih; simp [ih]

private lemma splitUnlinked_flatten (stk : List MultiBarBlock) :
    (splitUnlinked stk).flatten = unlinkedOf stk := by
  induction stk with
  | nil => simp [splitUnlinked, unlinkedOf_nil]
  | cons a as ih =>
    cases a with
    | leftLink _ _ => simpa [splitUnlinked, unlinkedOf_cons_left] using ih
    | rightLink _ _ => simp [splitUnlinked, unlinkedOf_cons_right, ih]
    | unlinked w =>
      simp only [splitUnlinked, unlinkedOf_cons_unlinked]
      cases h : splitUnlinked as with
      | nil => exact absurd h (splitUnlinked_ne_nil as)
      | cons g gs => simp [h] at ih; simp [ih]

private lemma heightBelow_rightLink_eq_splitUnlinked (stk : List MultiBarBlock)
    (hL : leftBlocksOf stk = []) (hnd : (rightBlocksOf stk).Nodup)
    (hw1 : ∀ p ∈ rightBlocksOf stk, p.2 = 1)
    {r : ℕ} (hr : r < (rightBlocksOf stk).length) :
    let v := ((rightBlocksOf stk)[r]'hr).1
    heightBelow stk (.rightLink v 1) = ((splitUnlinked stk).take (r + 1)).flatten.sum + r := by
  induction stk generalizing r with
  | nil => simp [rightBlocksOf_nil] at hr
  | cons a as ih =>
    cases a with
    | leftLink u w => simp [leftBlocksOf_cons_left] at hL
    | unlinked w =>
      have hL' : leftBlocksOf as = [] := by simpa [leftBlocksOf_cons_unlinked] using hL
      have hnd' : (rightBlocksOf as).Nodup := by simpa [rightBlocksOf_cons_unlinked] using hnd
      have hw1' : ∀ p ∈ rightBlocksOf as, p.2 = 1 := by
        simpa [rightBlocksOf_cons_unlinked] using hw1
      have hr' : r < (rightBlocksOf as).length := by
        simpa [rightBlocksOf_cons_unlinked] using hr
      have hih := ih hL' hnd' hw1' hr'
      have hv_eq : ((rightBlocksOf (.unlinked w :: as))[r]'hr).1 =
          ((rightBlocksOf as)[r]'hr').1 := rfl
      dsimp only
      rw [hv_eq]
      have hhb : heightBelow (.unlinked w :: as) (.rightLink ((rightBlocksOf as)[r]'hr').1 1) =
          w + heightBelow as (.rightLink ((rightBlocksOf as)[r]'hr').1 1) := by
        simp [heightBelow, barStackHeight, MultiBarBlock.blkWeight]
      rw [hhb, hih]
      simp only [splitUnlinked]
      cases hsp : splitUnlinked as with
      | nil => exact absurd hsp (splitUnlinked_ne_nil as)
      | cons g gs =>
        simp [List.take_succ_cons, List.flatten_cons, List.sum_append]
        omega
    | rightLink v' w' =>
      have hL' : leftBlocksOf as = [] := by simpa [leftBlocksOf_cons_right] using hL
      have hw'_eq : w' = 1 := hw1 (v', w') (by simp [rightBlocksOf_cons_right])
      subst hw'_eq
      simp only [rightBlocksOf_cons_right] at hnd hw1 hr ⊢
      obtain ⟨hnot_in, hnd'⟩ := List.nodup_cons.1 hnd
      have hw1' : ∀ p ∈ rightBlocksOf as, p.2 = 1 :=
        fun p hp => hw1 p (List.mem_cons_of_mem _ hp)
      cases r with
      | zero =>
        simp [heightBelow, barStackHeight, splitUnlinked]
      | succ r' =>
        have hr' : r' < (rightBlocksOf as).length := by
          simp only [List.length_cons] at hr; omega
        have hih := ih hL' hnd' hw1' hr'
        have hmem_r : ((rightBlocksOf as)[r']'hr') ∈ rightBlocksOf as := List.getElem_mem hr'
        have hw_r : ((rightBlocksOf as)[r']'hr').2 = 1 := hw1' _ hmem_r
        have hne_v : v' ≠ ((rightBlocksOf as)[r']'hr').1 := by
          intro heq
          apply hnot_in
          have hpair : (v', 1) = (rightBlocksOf as)[r']'hr' := Prod.ext heq hw_r.symm
          rw [hpair]; exact hmem_r
        have hne_blk : (MultiBarBlock.rightLink v' 1 !=
            MultiBarBlock.rightLink ((rightBlocksOf as)[r']'hr').1 1) = true :=
          bne_iff_ne.2 fun h => hne_v (MultiBarBlock.rightLink.inj h).1
        have hhb : heightBelow (.rightLink v' 1 :: as)
            (.rightLink ((rightBlocksOf as)[r']'hr').1 1) =
            1 + heightBelow as (.rightLink ((rightBlocksOf as)[r']'hr').1 1) := by
          simp [heightBelow, barStackHeight, MultiBarBlock.blkWeight, hne_blk]
        dsimp only at hih ⊢
        rw [List.getElem_cons_succ, hhb, hih]
        simp only [splitUnlinked, List.take_succ_cons, List.flatten_cons, List.nil_append]
        omega

/-- Helper computing `links` of `threePartitionToChart S` on a valid input. -/
private def gadgetLinks (k T : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (k - 1)).flatMap fun r =>
    let i := r + 1
    List.replicate 1 (0, (2 * i, 1)) ++
      List.replicate 1 (2 * i - 1, (2 * i, i * T + (i - 1)))

private lemma mem_gadgetLinks_iff {k T : ℕ} {e : ℕ × ℕ × ℕ} :
    e ∈ gadgetLinks k T ↔
      ∃ i, 1 ≤ i ∧ i ≤ k - 1 ∧
        (e = (0, (2 * i, 1)) ∨ e = (2 * i - 1, (2 * i, i * T + (i - 1)))) := by
  unfold gadgetLinks
  simp only [List.mem_flatMap, List.mem_range, List.mem_append, List.mem_replicate, ne_eq,
    one_ne_zero, not_false_eq_true, true_and]
  constructor
  · rintro ⟨r, hr, h⟩; exact ⟨r + 1, by omega, by omega, h⟩
  · rintro ⟨i, hi1, hi2, h⟩
    refine ⟨i - 1, by omega, ?_⟩
    have : i - 1 + 1 = i := by omega
    rw [this]; exact h

private lemma gadgetChart_props {S : List ℕ} {k T : ℕ} (hk1 : 1 ≤ k)
    (hlen : S.length = 3 * k) (hsum : S.sum = k * T) (hall : ∀ s ∈ S, T < 4 * s ∧ 2 * s < T) :
    let C := threePartitionToChart S
    C = ⟨2 * k - 1, List.replicate 1 S ++ List.replicate (2 * k - 2) [], gadgetLinks k T⟩ ∧
    C.WellFormed ∧
    C.leftIncident 0 = [] ∧
    C.rightIncident 0 = (List.range (k - 1)).map (fun r => (2 * (r + 1), 1)) ∧
    (∀ i, 1 ≤ i → i ≤ k - 1 →
      C.leftIncident (2 * i - 1) = [] ∧
      C.rightIncident (2 * i - 1) = [(2 * i, i * T + (i - 1))] ∧
      C.leftIncident (2 * i) = [(0, 1), (2 * i - 1, i * T + (i - 1))] ∧
      C.rightIncident (2 * i) = [] ∧
      C.barHeight (2 * i - 1) = i * T + (i - 1) ∧
      C.barHeight (2 * i) = 1 + (i * T + (i - 1))) := by
  have hchk : strict3PSyntaxCheck S = true :=
    (strict3PSyntaxCheck_iff S).2 ⟨k, T, hk1, hlen, hsum, hall⟩
  have hdk : unaryDiv S.length 3 = k := by rw [unaryDiv_eq_div (by omega), hlen]; omega
  have hdT : unaryDiv S.sum k = T := by
    rw [unaryDiv_eq_div hk1, hsum, Nat.mul_div_cancel_left _ (by omega)]
  have hCeq : threePartitionToChart S =
      ⟨2 * k - 1, List.replicate 1 S ++ List.replicate (2 * k - 2) [], gadgetLinks k T⟩ := by
    unfold threePartitionToChart
    simp only [hchk, ↓reduceIte, hdk, hdT, gadgetLinks]
  set C := threePartitionToChart S
  have hC_unlinked_0 : C.unlinkedWeights.getD 0 [] = S := by
    rw [hCeq]; simp
  have hC_unlinked_pos : ∀ b, 1 ≤ b → C.unlinkedWeights.getD b [] = [] := by
    intro b hb
    rw [hCeq]
    cases b with
    | zero => omega
    | succ b' =>
      simp only [List.replicate_one, List.singleton_append, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ]
      by_cases hlt : b' < 2 * k - 2
      · rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem_replicate]; rfl
      · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  have hwf : C.WellFormed := by
    rw [hCeq]
    refine ⟨by simp; omega, ?_, ?_⟩
    · intro e he
      obtain ⟨i, hi1, hi2, rfl | rfl⟩ := mem_gadgetLinks_iff.1 he <;> (dsimp only; omega)
    · unfold gadgetLinks
      rw [List.map_flatMap]
      have hfm : ∀ n : ℕ, ((List.range n).flatMap fun r =>
          [(0, 2 * (r + 1)), (2 * (r + 1) - 1, 2 * (r + 1))]).Nodup := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
          refine ⟨ih, by simp; omega, ?_⟩
          intro p hp1 p' hp2 heq
          subst heq
          simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
            or_false] at hp1 hp2
          obtain ⟨r, hr, rfl | rfl⟩ := hp1 <;> rcases hp2 with h | h <;>
            rcases Prod.mk.inj h with ⟨h1, h2⟩ <;> omega
      simpa [List.replicate_one] using hfm (k - 1)
  have hL0 : C.leftIncident 0 = [] := by
    rw [hCeq]; unfold MultiUnlinkedChart.leftIncident
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he
    obtain ⟨i, hi1, _, rfl | rfl⟩ := mem_gadgetLinks_iff.1 he <;> simp <;> omega
  have hR0 : C.rightIncident 0 = (List.range (k - 1)).map (fun r => (2 * (r + 1), 1)) := by
    rw [hCeq]; unfold MultiUnlinkedChart.rightIncident gadgetLinks
    have hgen : ∀ n : ℕ, (((List.range n).flatMap fun r =>
        [(0, (2 * (r + 1), 1)),
          (2 * (r + 1) - 1, (2 * (r + 1), (r + 1) * T + (r + 1 - 1)))]).filter
          fun e => e.1 == 0).map (fun e => (e.2.1, e.2.2)) =
        (List.range n).map fun r => (2 * (r + 1), 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append,
          List.map_append, List.map_append, ih]
        have hne : (2 * (n + 1) - 1 == 0) = false := beq_false_of_ne (by omega)
        simp [hne]
    simpa [List.replicate_one] using hgen (k - 1)
  have hbars : ∀ i, 1 ≤ i → i ≤ k - 1 →
      C.leftIncident (2 * i - 1) = [] ∧
      C.rightIncident (2 * i - 1) = [(2 * i, i * T + (i - 1))] ∧
      C.leftIncident (2 * i) = [(0, 1), (2 * i - 1, i * T + (i - 1))] ∧
      C.rightIncident (2 * i) = [] ∧
      C.barHeight (2 * i - 1) = i * T + (i - 1) ∧
      C.barHeight (2 * i) = 1 + (i * T + (i - 1)) := by
    intro i hi1 hi2
    have hfilt_gen : ∀ (P : ℕ × ℕ × ℕ → Bool) (n : ℕ),
        (∀ r < n, r + 1 ≠ i →
          P (0, (2 * (r + 1), 1)) = false ∧
          P (2 * (r + 1) - 1, (2 * (r + 1), (r + 1) * T + (r + 1 - 1))) = false) →
        i - 1 < n →
        ((List.range n).flatMap fun r =>
          [(0, (2 * (r + 1), 1)),
            (2 * (r + 1) - 1, (2 * (r + 1), (r + 1) * T + (r + 1 - 1)))]).filter P =
        ([(0, (2 * i, 1)), (2 * i - 1, (2 * i, i * T + (i - 1)))].filter P) := by
      intro P n hzero hlt
      induction n with
      | zero => omega
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append]
        by_cases hni : n = i - 1
        · subst hni
          have hpre : ((List.range (i - 1)).flatMap fun r =>
              [(0, (2 * (r + 1), 1)),
                (2 * (r + 1) - 1, (2 * (r + 1), (r + 1) * T + (r + 1 - 1)))]).filter P = [] := by
            rw [List.filter_eq_nil_iff]
            intro e he
            simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
              or_false] at he
            obtain ⟨r, hr, rfl | rfl⟩ := he
            · rw [(hzero r (by omega) (by omega)).1]; simp
            · rw [(hzero r (by omega) (by omega)).2]; simp
          rw [hpre, List.nil_append]
          have hi_eq : i - 1 + 1 = i := by omega
          rw [hi_eq]
        · have hlt' : i - 1 < n := by omega
          have hz' : ∀ r < n, r + 1 ≠ i →
              P (0, (2 * (r + 1), 1)) = false ∧
              P (2 * (r + 1) - 1, (2 * (r + 1), (r + 1) * T + (r + 1 - 1))) = false :=
            fun r hr hne => hzero r (by omega) hne
          rw [ih hz' hlt']
          have htail := hzero n (by omega) (by omega)
          have hn1 : n + 1 - 1 = n := by omega
          rw [hn1] at htail
          simp [htail.1, htail.2]
    have hLodd : C.leftIncident (2 * i - 1) = [] := by
      rw [hCeq]; unfold MultiUnlinkedChart.leftIncident
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro e he
      obtain ⟨j, hj1, _, rfl | rfl⟩ := mem_gadgetLinks_iff.1 he <;> simp <;> omega
    have hRodd : C.rightIncident (2 * i - 1) = [(2 * i, i * T + (i - 1))] := by
      rw [hCeq]; unfold MultiUnlinkedChart.rightIncident gadgetLinks
      have hf := hfilt_gen (fun e => e.1 == 2 * i - 1) (k - 1)
        (fun r _ hne => ⟨beq_false_of_ne (by dsimp only; omega),
          beq_false_of_ne (by dsimp only; omega)⟩) (by omega)
      have hne0 : (0 == 2 * i - 1) = false := beq_false_of_ne (by omega)
      simp only [List.replicate_one, List.singleton_append]
      rw [hf]; simp [hne0]
    have hLeven : C.leftIncident (2 * i) = [(0, 1), (2 * i - 1, i * T + (i - 1))] := by
      rw [hCeq]; unfold MultiUnlinkedChart.leftIncident gadgetLinks
      have hf := hfilt_gen (fun e => e.2.1 == 2 * i) (k - 1)
        (fun r _ hne => ⟨beq_false_of_ne (by dsimp only; omega),
          beq_false_of_ne (by dsimp only; omega)⟩) (by omega)
      simp only [List.replicate_one, List.singleton_append]
      rw [hf]; simp
    have hReven : C.rightIncident (2 * i) = [] := by
      rw [hCeq]; unfold MultiUnlinkedChart.rightIncident
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro e he
      obtain ⟨j, hj1, _, rfl | rfl⟩ := mem_gadgetLinks_iff.1 he <;> simp <;> omega
    have hHodd : C.barHeight (2 * i - 1) = i * T + (i - 1) := by
      unfold MultiUnlinkedChart.barHeight
      rw [hC_unlinked_pos (2 * i - 1) (by omega), hLodd, hRodd]; simp
    have hHeven : C.barHeight (2 * i) = 1 + (i * T + (i - 1)) := by
      unfold MultiUnlinkedChart.barHeight
      rw [hC_unlinked_pos (2 * i) (by omega), hLeven, hReven]; simp
    exact ⟨hLodd, hRodd, hLeven, hReven, hHodd, hHeven⟩
  exact ⟨hCeq, hwf, hL0, hR0, hbars⟩

private lemma gadgetChart_interHeight_le {S : List ℕ} {k T : ℕ} (hk1 : 1 ≤ k)
    (hlen : S.length = 3 * k) (hsum : S.sum = k * T) (hall : ∀ s ∈ S, T < 4 * s ∧ 2 * s < T)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ k - 1) :
    (threePartitionToChart S).interHeightNat 0 (2 * i) ≤ i * T + (i - 1) := by
  obtain ⟨hCeq, _, _, _, hbars⟩ := gadgetChart_props hk1 hlen hsum hall
  have hTpos : 1 ≤ T := by
    cases S with
    | nil => simp at hlen; omega
    | cons s _ => have := hall s List.mem_cons_self; omega
  unfold MultiUnlinkedChart.interHeightNat
  rw [foldr_max_le_iff]
  intro h hh
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hh
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hx
  rcases hx with ⟨_, hx0, hxi⟩
  by_cases hev : x % 2 = 0
  · set j := x / 2
    have hx_eq : x = 2 * j := by omega
    have hj1 : 1 ≤ j := by omega
    have hj2 : j ≤ i - 1 := by omega
    rw [hx_eq, (hbars j hj1 (by omega)).2.2.2.2.2]
    have hmul : j * T + T ≤ i * T := by
      have : j + 1 ≤ i := by omega
      calc j * T + T = (j + 1) * T := by ring
        _ ≤ i * T := Nat.mul_le_mul_right T this
    omega
  · set j := x / 2 + 1
    have hx_eq : x = 2 * j - 1 := by omega
    have hj1 : 1 ≤ j := by omega
    have hj2 : j ≤ i := by omega
    rw [hx_eq, (hbars j hj1 (by omega)).2.2.2.2.1]
    have hmul : j * T ≤ i * T := Nat.mul_le_mul_right T hj2
    omega

/-! ### 4. Forward and Backward Equivalence (`ThreePartitionStrict ↔ MultiUnlinkedZeroLength`) -/

/-- Builds the bar `B_0` stacking interleaving groups `gs` with orange links to
`2, 4, ..., 2 * (k - 1)`. -/
private def buildBar0Stacking : ℕ → List (List ℕ) → List MultiBarBlock
  | _, [] => []
  | _, [g] => g.map MultiBarBlock.unlinked
  | idx, g :: gs =>
    g.map MultiBarBlock.unlinked ++
      [.rightLink (2 * (idx + 1)) 1] ++ buildBar0Stacking (idx + 1) gs

private lemma leftBlocksOf_buildBar0 (idx : ℕ) (gs : List (List ℕ)) :
    leftBlocksOf (buildBar0Stacking idx gs) = [] := by
  have h1 : ∀ g : List ℕ, leftBlocksOf (g.map MultiBarBlock.unlinked) = [] := fun g => by
    induction g with
    | nil => rfl
    | cons w ws ihg => simpa only [List.map_cons, leftBlocksOf_cons_unlinked] using ihg
  induction gs generalizing idx with
  | nil => rfl
  | cons g gs ih =>
    cases gs with
    | nil => exact h1 g
    | cons g' gs' =>
      simp only [buildBar0Stacking, leftBlocksOf_append, leftBlocksOf_cons_right, leftBlocksOf_nil,
        h1 g, ih (idx + 1), List.append_nil]

private lemma unlinkedOf_buildBar0 (idx : ℕ) (gs : List (List ℕ)) :
    unlinkedOf (buildBar0Stacking idx gs) = gs.flatten := by
  have h1 : ∀ g : List ℕ, unlinkedOf (g.map MultiBarBlock.unlinked) = g := fun g => by
    induction g with
    | nil => rfl
    | cons w ws ihg => simp [List.map_cons, unlinkedOf_cons_unlinked, ihg]
  induction gs generalizing idx with
  | nil => rfl
  | cons g gs ih =>
    cases gs with
    | nil => simp [buildBar0Stacking, h1]
    | cons g' gs' =>
      simp only [buildBar0Stacking, unlinkedOf_append, unlinkedOf_cons_right, unlinkedOf_nil,
        h1 g, ih (idx + 1), List.append_nil, List.flatten_cons]

private lemma rightBlocksOf_buildBar0 (idx : ℕ) (gs : List (List ℕ)) :
    rightBlocksOf (buildBar0Stacking idx gs) =
      (List.range (gs.length - 1)).map fun r => (2 * (idx + r + 1), 1) := by
  have h1 : ∀ g : List ℕ, rightBlocksOf (g.map MultiBarBlock.unlinked) = [] := fun g => by
    induction g with
    | nil => rfl
    | cons w ws ihg => simpa only [List.map_cons, rightBlocksOf_cons_unlinked] using ihg
  induction gs generalizing idx with
  | nil => simp [buildBar0Stacking, rightBlocksOf_nil]
  | cons g gs ih =>
    cases gs with
    | nil => simp [buildBar0Stacking, h1]
    | cons g' gs' =>
      simp only [buildBar0Stacking, rightBlocksOf_append, rightBlocksOf_cons_right,
        rightBlocksOf_nil, h1 g, List.nil_append, List.singleton_append]
      rw [ih (idx + 1)]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun r _ => ?_
      simp only [Function.comp_def]
      congr 1; omega

private lemma splitUnlinked_buildBar0 (idx : ℕ) {gs : List (List ℕ)} (hne : gs ≠ []) :
    splitUnlinked (buildBar0Stacking idx gs) = gs := by
  have hpre : ∀ (g : List ℕ) (rest : List MultiBarBlock),
      splitUnlinked (g.map MultiBarBlock.unlinked ++ rest) =
        match splitUnlinked rest with
        | h :: hs => (g ++ h) :: hs
        | [] => [g] := by
    intro g rest
    induction g with
    | nil =>
      cases h : splitUnlinked rest with
      | nil => exact absurd h (splitUnlinked_ne_nil rest)
      | cons x xs => simp [h]
    | cons w ws ihg =>
      simp only [List.map_cons, List.cons_append, splitUnlinked, ihg]
      cases h : splitUnlinked rest with
      | nil => exact absurd h (splitUnlinked_ne_nil rest)
      | cons x xs => simp
  induction gs generalizing idx with
  | nil => exact absurd rfl hne
  | cons g gs ih =>
    cases gs with
    | nil =>
      have := hpre g []
      simpa [buildBar0Stacking, splitUnlinked] using this
    | cons g' gs' =>
      have hstep := hpre g (.rightLink (2 * (idx + 1)) 1 :: buildBar0Stacking (idx + 1) (g' :: gs'))
      simp only [buildBar0Stacking, List.append_assoc, List.singleton_append]
      rw [hstep]
      simp only [splitUnlinked, ih (idx + 1) (by simp), List.append_nil]

private lemma zeroLength_of_threePartition {S : List ℕ} (h : S ∈ ThreePartitionStrict) :
    threePartitionToChart S ∈ MultiUnlinkedZeroLength := by
  obtain ⟨k, T, hk1, hlen, hsum, hall, groups, hflat_perm, hgroups⟩ := h
  obtain ⟨hCeq, hwf, hL0, hR0, hbars⟩ := gadgetChart_props hk1 hlen hsum hall
  set C := threePartitionToChart S
  have hgroups_len : groups.length = k := by
    have hfl : groups.flatten.length = 3 * k := by rw [hflat_perm.length_eq, hlen]
    have h3 : groups.flatten.length = 3 * groups.length := by
      rw [List.length_flatten]
      have hmap : groups.map List.length = List.replicate groups.length 3 :=
        List.eq_replicate_iff.2 ⟨by simp, fun x hx => by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx; exact (hgroups g hg).1⟩
      rw [hmap, List.sum_replicate, smul_eq_mul]; ring
    omega
  let stackings : ℕ → List MultiBarBlock := fun b =>
    if b = 0 then buildBar0Stacking 0 groups
    else if b % 2 = 1 then
      let i := b / 2 + 1
      [.rightLink (2 * i) (i * T + (i - 1))]
    else
      let i := b / 2
      [.leftLink (2 * i - 1) (i * T + (i - 1)), .leftLink 0 1]
  refine ⟨hwf, stackings, ?_, ?_⟩
  · intro b hb
    have hb_lt : b < 2 * k - 1 := by rw [hCeq] at hb; exact hb
    by_cases hb0 : b = 0
    · subst hb0
      have hst : stackings 0 = buildBar0Stacking 0 groups := by simp [stackings]
      rw [hst]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [leftBlocksOf_buildBar0, hL0]
      · rw [leftBlocksOf_buildBar0]; simp
      · rw [rightBlocksOf_buildBar0, hR0, hgroups_len]
        have heq : ((List.range (k - 1)).map fun r => (2 * (0 + r + 1), 1)) =
            (List.range (k - 1)).map fun r => (2 * (r + 1), 1) := by
          refine List.map_congr_left fun r _ => by simp
        rw [heq]
      · rw [rightBlocksOf_buildBar0, List.map_map]
        exact List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => by
          simp only [Function.comp_def]; omega)
      · rw [unlinkedOf_buildBar0]
        have hu0 : C.unlinkedWeights.getD 0 [] = S := by rw [hCeq]; simp
        rw [hu0]; exact hflat_perm
    · have hu_pos : C.unlinkedWeights.getD b [] = [] := by
        rw [hCeq]
        cases b with
        | zero => exact absurd rfl hb0
        | succ b' =>
          simp only [List.replicate_one, List.singleton_append, List.getD_eq_getElem?_getD,
            List.getElem?_cons_succ]
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]; rfl
      by_cases hodd : b % 2 = 1
      · set i := b / 2 + 1
        have hb_eq : b = 2 * i - 1 := by omega
        have hi1 : 1 ≤ i := by omega
        have hi2 : i ≤ k - 1 := by omega
        have hst : stackings b = [.rightLink (2 * i) (i * T + (i - 1))] := by
          simp [stackings, hb0, hodd, i]
        obtain ⟨hLo, hRo, _, _, _, _⟩ := hbars i hi1 hi2
        unfold MultiUnlinkedChart.IsValidBarStacking
        rw [hst, hu_pos, hb_eq, hLo, hRo]
        exact ⟨List.Perm.refl _, by simp [leftBlocksOf], List.Perm.refl _,
          by simp [rightBlocksOf], List.Perm.refl _⟩
      · set i := b / 2
        have hb_eq : b = 2 * i := by omega
        have hi1 : 1 ≤ i := by omega
        have hi2 : i ≤ k - 1 := by omega
        have hst : stackings b = [.leftLink (2 * i - 1) (i * T + (i - 1)), .leftLink 0 1] := by
          simp [stackings, hb0, hodd, i]
        obtain ⟨_, _, hLe, hRe, _, _⟩ := hbars i hi1 hi2
        unfold MultiUnlinkedChart.IsValidBarStacking
        rw [hst, hu_pos, hb_eq, hLe, hRe]
        refine ⟨?_, ?_, List.Perm.refl _, by simp [rightBlocksOf], List.Perm.refl _⟩
        · simp only [leftBlocksOf, List.filterMap_cons, List.filterMap_nil]
          exact List.Perm.swap _ _ []
        · simp [leftBlocksOf_cons_left, leftBlocksOf_nil]; omega
  · unfold MultiUnlinkedChart.multiTotalVerticalLength
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    have he' : e ∈ gadgetLinks k T := by rw [hCeq] at he; exact he
    obtain ⟨i, hi1, hi2, rfl | rfl⟩ := mem_gadgetLinks_iff.1 he'
    · -- Orange link `(0, 2*i, 1)`: both centers sit at `i * T + (i - 1) + 1/2 > interHeight`.
      unfold MultiUnlinkedChart.multiLinkLength
      have hH_le := gadgetChart_interHeight_le hk1 hlen hsum hall hi1 hi2
      have hst0 : stackings 0 = buildBar0Stacking 0 groups := by simp [stackings]
      have hst2i : stackings (2 * i) = [.leftLink (2 * i - 1) (i * T + (i - 1)), .leftLink 0 1] :=
        by
        have hne0 : 2 * i ≠ 0 := by omega
        have hdiv : (2 * i) / 2 = i := by omega
        simp [stackings, hne0, hdiv]
      have hR_hb : heightBelow (stackings (2 * i)) (.leftLink 0 1) = i * T + (i - 1) := by
        rw [hst2i]
        have hne : (MultiBarBlock.leftLink (2 * i - 1) (i * T + (i - 1)) !=
            MultiBarBlock.leftLink 0 1) = true :=
          bne_iff_ne.2 fun h => by have := (MultiBarBlock.leftLink.inj h).1; omega
        simp [heightBelow, barStackHeight, MultiBarBlock.blkWeight, hne]
      have hL_hb : heightBelow (stackings 0) (.rightLink (2 * i) 1) = i * T + (i - 1) := by
        rw [hst0]
        have hrb := rightBlocksOf_buildBar0 0 groups
        have hnd : (rightBlocksOf (buildBar0Stacking 0 groups)).Nodup := by
          rw [hrb]
          exact List.Nodup.map (fun a b h => by rcases Prod.mk.inj h with ⟨h1, _⟩; omega)
            List.nodup_range
        have hw1 : ∀ p ∈ rightBlocksOf (buildBar0Stacking 0 groups), p.2 = 1 := by
          rw [hrb]; intro p hp; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hp; rfl
        have hr_lt : i - 1 < (rightBlocksOf (buildBar0Stacking 0 groups)).length := by
          rw [hrb, List.length_map, List.length_range, hgroups_len]; omega
        have hhb := heightBelow_rightLink_eq_splitUnlinked (buildBar0Stacking 0 groups)
          (leftBlocksOf_buildBar0 0 groups) hnd hw1 hr_lt
        have hv_eq : ((rightBlocksOf (buildBar0Stacking 0 groups))[i - 1]'hr_lt).1 = 2 * i := by
          have hget : (rightBlocksOf (buildBar0Stacking 0 groups))[i - 1]'hr_lt =
              (2 * (0 + (i - 1) + 1), 1) := by
            simp only [hrb, List.getElem_map, List.getElem_range]
          rw [hget]; omega
        dsimp only at hhb
        rw [hv_eq, splitUnlinked_buildBar0 0 (by intro h; simp [h] at hgroups_len; omega)] at hhb
        have htake_sum : (groups.take (i - 1 + 1)).flatten.sum = i * T := by
          have hi_eq : i - 1 + 1 = i := by omega
          rw [hi_eq, List.sum_flatten]
          have hmap : (groups.take i).map List.sum = List.replicate i T :=
            List.eq_replicate_iff.2 ⟨by simp [hgroups_len]; omega, fun s hs => by
              obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hs
              exact (hgroups g (List.mem_of_mem_take hg)).2⟩
          rw [hmap, List.sum_replicate, smul_eq_mul]
        rw [hhb, htake_sum]
      have hyL : blockCenter (stackings 0) (.rightLink (2 * i) 1) =
          ((i * T + (i - 1) : ℕ) : ℝ) + 1 / 2 := by
        unfold blockCenter; rw [hL_hb]; simp [MultiBarBlock.blkWeight]
      have hyR : blockCenter (stackings (2 * i)) (.leftLink 0 1) =
          ((i * T + (i - 1) : ℕ) : ℝ) + 1 / 2 := by
        unfold blockCenter; rw [hR_hb]; simp [MultiBarBlock.blkWeight]
      rw [hyL, hyR]
      have hH_le_y : (C.interHeightNat 0 (2 * i) : ℝ) ≤ ((i * T + (i - 1) : ℕ) : ℝ) + 1 / 2 := by
        have hleR : (C.interHeightNat 0 (2 * i) : ℝ) ≤ ((i * T + (i - 1) : ℕ) : ℝ) :=
          Nat.cast_le.2 hH_le
        linarith
      rw [LinkedBarChart.linkLengthAt_eq_abs_of_le_right hH_le_y, sub_self, abs_zero]
    · -- Green link `(2*i - 1, 2*i, i*T + (i-1))`: adjacent bars (`interHeight = 0`), both bottom.
      unfold MultiUnlinkedChart.multiLinkLength
      have hH0 : C.interHeightNat (2 * i - 1) (2 * i) = 0 := by
        unfold MultiUnlinkedChart.interHeightNat
        have hfilt : ((List.range C.numBars).filter fun x => 2 * i - 1 < x && x < 2 * i) = [] := by
          rw [List.filter_eq_nil_iff]; intro x _; simp; omega
        rw [hfilt]; rfl
      have hst_odd : stackings (2 * i - 1) = [.rightLink (2 * i) (i * T + (i - 1))] := by
        have hne0 : 2 * i - 1 ≠ 0 := by omega
        have hodd : (2 * i - 1) % 2 = 1 := by omega
        have hdiv2 : (2 * i - 1) / 2 = i - 1 := by omega
        have hi_sub : i - 1 + 1 = i := by omega
        simp [stackings, hne0, hodd, hdiv2, hi_sub]
      have hst_even : stackings (2 * i) =
          [.leftLink (2 * i - 1) (i * T + (i - 1)), .leftLink 0 1] := by
        have hne0 : 2 * i ≠ 0 := by omega
        have hdiv : (2 * i) / 2 = i := by omega
        simp [stackings, hne0, hdiv]
      rw [hH0, hst_odd, hst_even]
      unfold blockCenter heightBelow barStackHeight
      simp only [List.takeWhile_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.map_nil, List.sum_nil, MultiBarBlock.blkWeight, Nat.cast_zero, zero_add]
      have hnn : (0 : ℝ) ≤ ((i * T + (i - 1) : ℕ) : ℝ) / 2 := by positivity
      rw [LinkedBarChart.linkLengthAt_eq_abs_of_le_right hnn, sub_self, abs_zero]

private lemma sum_eq_zero_of_nonneg_real {L : List ℝ} (hnn : ∀ x ∈ L, 0 ≤ x)
    (h0 : L.sum = 0) : ∀ x ∈ L, x = 0 := by
  induction L with
  | nil => intro _ hx; simp at hx
  | cons a as ih =>
    simp only [List.sum_cons] at h0
    have ha : 0 ≤ a := hnn a List.mem_cons_self
    have has_nn : ∀ x ∈ as, 0 ≤ x := fun x hx => hnn x (List.mem_cons_of_mem a hx)
    have has_sum : 0 ≤ as.sum := List.sum_nonneg has_nn
    have ha0 : a = 0 := by linarith
    have has0 : as.sum = 0 := by linarith
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hmem
    · exact ha0
    · exact ih has_nn has0 x hmem

private lemma threePartition_of_zeroLength {S : List ℕ}
    (h : threePartitionToChart S ∈ MultiUnlinkedZeroLength) : S ∈ ThreePartitionStrict := by
  by_cases hchk : strict3PSyntaxCheck S = true
  · obtain ⟨k, T, hk1, hlen, hsum, hall⟩ := (strict3PSyntaxCheck_iff S).1 hchk
    obtain ⟨hCeq, _, hL0, hR0, hbars⟩ := gadgetChart_props hk1 hlen hsum hall
    set C := threePartitionToChart S
    obtain ⟨_, stackings, hvalid, hzero⟩ := h
    have heach_zero : ∀ e ∈ C.links, C.multiLinkLength stackings e = 0 := by
      have hall0 : ∀ x ∈ C.links.map (C.multiLinkLength stackings), x = 0 := by
        refine sum_eq_zero_of_nonneg_real (fun x hx => ?_) hzero
        obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
        exact LinkedBarChart.linkLengthAt_nonneg _ _ _
      intro e he
      exact hall0 _ (List.mem_map.2 ⟨e, he, rfl⟩)
    -- Analyze bar `B_0`.
    have hvalid0 := hvalid 0 (by rw [hCeq]; dsimp only; omega)
    obtain ⟨h0L_perm, _, h0R_perm, h0R_pw, h0U_perm⟩ := hvalid0
    have h0L_nil : leftBlocksOf (stackings 0) = [] := by
      rw [hL0] at h0L_perm; exact h0L_perm.eq_nil
    have h0R_eq : rightBlocksOf (stackings 0) =
        (List.range (k - 1)).map (fun r => (2 * (r + 1), 1)) := by
      rw [hR0] at h0R_perm
      have hpw_rhs : (((List.range (k - 1)).map (fun r => (2 * (r + 1), 1))).map Prod.fst).Pairwise
          (· < ·) := by
        rw [List.map_map]
        exact List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => by
          simp only [Function.comp_def]; omega)
      exact pairwise_fst_perm_eq (fun a b h => Nat.not_lt.2 (le_of_lt h)) h0R_perm h0R_pw hpw_rhs
    have hu0 : C.unlinkedWeights.getD 0 [] = S := by rw [hCeq]; simp
    rw [hu0] at h0U_perm
    set gs := splitUnlinked (stackings 0)
    have hgs_len : gs.length = k := by
      rw [splitUnlinked_length, h0R_eq, List.length_map, List.length_range]; omega
    have hgs_perm : gs.flatten.Perm S := by
      rw [splitUnlinked_flatten]; exact h0U_perm
    -- For every `1 ≤ i ≤ k - 1`, bar `B_{2i}` has unique stacking, fixing `B_0`'s prefix sums.
    have hprefix : ∀ i, 1 ≤ i → i ≤ k - 1 → (gs.take i).flatten.sum = i * T := by
      intro i hi1 hi2
      have hvalid2i := hvalid (2 * i) (by rw [hCeq]; dsimp only; omega)
      obtain ⟨h2iL_perm, h2iL_pw, h2iR_perm, _, h2iU_perm⟩ := hvalid2i
      obtain ⟨_, _, hLe, hRe, _, _⟩ := hbars i hi1 hi2
      rw [hLe] at h2iL_perm
      rw [hRe] at h2iR_perm
      have h2iR_nil : rightBlocksOf (stackings (2 * i)) = [] := h2iR_perm.eq_nil
      have hu2i : C.unlinkedWeights.getD (2 * i) [] = [] := by
        rw [hCeq]
        have h2i_pos : 2 * i = (2 * i - 1) + 1 := by omega
        rw [h2i_pos]
        simp only [List.replicate_one, List.singleton_append, List.getD_eq_getElem?_getD,
          List.getElem?_cons_succ]
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]; rfl
      rw [hu2i] at h2iU_perm
      have h2iU_nil : unlinkedOf (stackings (2 * i)) = [] := h2iU_perm.eq_nil
      have h2iL_eq : leftBlocksOf (stackings (2 * i)) =
          [(2 * i - 1, i * T + (i - 1)), (0, 1)] := by
        have hperm_sw : (leftBlocksOf (stackings (2 * i))).Perm
            [(2 * i - 1, i * T + (i - 1)), (0, 1)] :=
          h2iL_perm.trans (List.Perm.swap _ _ [])
        have hpw_rhs : (([(2 * i - 1, i * T + (i - 1)), (0, 1)]).map Prod.fst).Pairwise
            (· > ·) := by
          simp; omega
        exact pairwise_fst_perm_eq (fun a b h => Nat.not_lt.2 (le_of_lt h))
          hperm_sw h2iL_pw hpw_rhs
      have hst2i : stackings (2 * i) =
          [.leftLink (2 * i - 1) (i * T + (i - 1)), .leftLink 0 1] := by
        have hmap_left : ∀ l : List MultiBarBlock,
            rightBlocksOf l = [] → unlinkedOf l = [] →
            l = (leftBlocksOf l).map fun p => MultiBarBlock.leftLink p.1 p.2 := by
          intro l hR hU
          induction l with
          | nil => simp [leftBlocksOf]
          | cons a as ih =>
            cases a with
            | leftLink u w =>
              simp only [leftBlocksOf, List.filterMap_cons, List.map_cons]
              congr 1; exact ih (by simpa [rightBlocksOf] using hR) (by simpa [unlinkedOf] using hU)
            | rightLink _ _ => simp [rightBlocksOf] at hR
            | unlinked _ => simp [unlinkedOf] at hU
        rw [hmap_left (stackings (2 * i)) h2iR_nil h2iU_nil, h2iL_eq]; rfl
      have hlink_mem : (0, (2 * i, 1)) ∈ C.links := by
        rw [hCeq]; exact mem_gadgetLinks_iff.2 ⟨i, hi1, hi2, Or.inl rfl⟩
      have hlen0 := heach_zero (0, (2 * i, 1)) hlink_mem
      unfold MultiUnlinkedChart.multiLinkLength at hlen0
      have hH_le := gadgetChart_interHeight_le hk1 hlen hsum hall hi1 hi2
      have hR_hb : heightBelow (stackings (2 * i)) (.leftLink 0 1) = i * T + (i - 1) := by
        rw [hst2i]
        have hne : (MultiBarBlock.leftLink (2 * i - 1) (i * T + (i - 1)) !=
            MultiBarBlock.leftLink 0 1) = true :=
          bne_iff_ne.2 fun h => by have := (MultiBarBlock.leftLink.inj h).1; omega
        simp [heightBelow, barStackHeight, MultiBarBlock.blkWeight, hne]
      have hyR : blockCenter (stackings (2 * i)) (.leftLink 0 1) =
          ((i * T + (i - 1) : ℕ) : ℝ) + 1 / 2 := by
        unfold blockCenter; rw [hR_hb]; simp [MultiBarBlock.blkWeight]
      rw [hyR] at hlen0
      have hH_le_y : (C.interHeightNat 0 (2 * i) : ℝ) ≤ ((i * T + (i - 1) : ℕ) : ℝ) + 1 / 2 := by
        have hleR : (C.interHeightNat 0 (2 * i) : ℝ) ≤ ((i * T + (i - 1) : ℕ) : ℝ) :=
          Nat.cast_le.2 hH_le
        linarith
      rw [LinkedBarChart.linkLengthAt_eq_abs_of_le_right hH_le_y, abs_eq_zero,
        sub_eq_zero] at hlen0
      unfold blockCenter at hlen0
      simp only [MultiBarBlock.blkWeight, Nat.cast_one] at hlen0
      have hhb_eq : heightBelow (stackings 0) (.rightLink (2 * i) 1) = i * T + (i - 1) := by
        exact_mod_cast (show (heightBelow (stackings 0) (.rightLink (2 * i) 1) : ℝ) =
          ((i * T + (i - 1) : ℕ) : ℝ) by linarith)
      have hnd0 : (rightBlocksOf (stackings 0)).Nodup := by
        rw [h0R_eq]
        exact List.Nodup.map (fun a b h => by rcases Prod.mk.inj h with ⟨h1, _⟩; omega)
          List.nodup_range
      have hw10 : ∀ p ∈ rightBlocksOf (stackings 0), p.2 = 1 := by
        rw [h0R_eq]; intro p hp; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hp; rfl
      have hr_lt : i - 1 < (rightBlocksOf (stackings 0)).length := by
        rw [h0R_eq, List.length_map, List.length_range]; omega
      have hhb_sp := heightBelow_rightLink_eq_splitUnlinked (stackings 0) h0L_nil hnd0 hw10 hr_lt
      have hv_eq : ((rightBlocksOf (stackings 0))[i - 1]'hr_lt).1 = 2 * i := by
        have hget : (rightBlocksOf (stackings 0))[i - 1]'hr_lt = (2 * (i - 1 + 1), 1) := by
          simp only [h0R_eq, List.getElem_map, List.getElem_range]
        rw [hget]; omega
      dsimp only at hhb_sp
      rw [hv_eq, hhb_eq] at hhb_sp
      have hi_eq : i - 1 + 1 = i := by omega
      rw [hi_eq] at hhb_sp
      dsimp only [gs] at *
      omega
    have hprefix_all : ∀ i ≤ k, (gs.take i).flatten.sum = i * T := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp
      · by_cases hik : i = k
        · subst hik
          rw [List.take_of_length_le (by omega), hgs_perm.sum_eq, hsum]
        · exact hprefix i (by omega) (by omega)
    have hgs_sum : ∀ g ∈ gs, g.sum = T := by
      intro g hg
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hg
      have htake_succ : gs.take (idx + 1) = gs.take idx ++ [gs[idx]'hidx] :=
        List.take_succ_eq_append_getElem hidx
      have h1 := hprefix_all (idx + 1) (by omega)
      have h0 := hprefix_all idx (by omega)
      rw [htake_succ, List.flatten_append, List.flatten_singleton, List.sum_append, h0] at h1
      have hstep : (idx + 1) * T = idx * T + T := by ring
      omega
    refine ⟨k, T, hk1, hlen, hsum, hall, gs, hgs_perm, fun g hg => ?_⟩
    have hg_sum := hgs_sum g hg
    have hg_all : ∀ x ∈ g, T < 4 * x ∧ 2 * x < T :=
      fun x hx => hall x (hgs_perm.subset (List.mem_flatten.2 ⟨g, hg, hx⟩))
    have hg_len : g.length = 3 := by
      rcases g with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
      · cases S with
        | nil => simp at hlen; omega
        | cons s _ => have := hall s List.mem_cons_self; simp at hg_sum; omega
      · have ha := hg_all a List.mem_cons_self; simp at hg_sum; omega
      · have ha := hg_all a (by simp); have hb := hg_all b (by simp); simp at hg_sum; omega
      · rfl
      · have ha := hg_all a (by simp); have hb := hg_all b (by simp)
        have hc := hg_all c (by simp); have hd := hg_all d (by simp)
        simp only [List.sum_cons] at hg_sum
        omega
    exact ⟨hg_len, hg_sum⟩
  · exfalso
    have hno : threePartitionToChart S = noZeroLengthChart := by
      unfold threePartitionToChart; rw [ite_eq_right (by simpa using hchk)]
    rw [hno] at h
    exact noZeroLengthChart_not_mem h

/-- Exact yes/no equivalence for `threePartitionToChart`. -/
theorem threePartitionToChart_mem_iff (S : List ℕ) :
    threePartitionToChart S ∈ MultiUnlinkedZeroLength ↔ S ∈ ThreePartitionStrict :=
  ⟨threePartition_of_zeroLength, zeroLength_of_threePartition⟩

/-! ### 5. Theorem 4 (`thm:nphardmultivertex`): Strong NP-Hardness -/

/-- Unary `ThreePartitionStrict` polynomial-time reduces to unary `MultiUnlinkedZeroLength`. -/
theorem polyTimeReducible_threePartitionStrict_multiUnlinkedZeroLength :
    PolyTimeReducible (encList encUnary) encMultiUnlinkedChartUnary
      ThreePartitionStrict MultiUnlinkedZeroLength :=
  ⟨threePartitionToChart, computableInPolyTime_threePartitionToChart,
    fun S => (threePartitionToChart_mem_iff S).symm⟩

/-- **Theorem 4 (`thm:nphardmultivertex`, zero-length form)**: deciding whether a linked bar chart
with multiple arbitrarily interleaved unlinked blocks per bar admits a valid stacking of vertical
link length zero is strongly NP-hard (NP-hard under the unary encoding
`encMultiUnlinkedChartUnary`). -/
theorem multiUnlinkedZeroLength_npHard :
    NPHard encMultiUnlinkedChartUnary MultiUnlinkedZeroLength :=
  threePartitionStrict_npHard.trans
    polyTimeReducible_threePartitionStrict_multiUnlinkedZeroLength

/-- **Theorem 4 (`thm:nphardmultivertex`, general threshold decision form)**: minimizing vertical
link length for a fixed bar order when vertices have multiple unlinked blocks that may be ordered
arbitrarily throughout the linked blocks is strongly NP-hard (NP-hard under the unary encoding
`encPair encMultiUnlinkedChartUnary encUnary`). -/
theorem multiUnlinkedVerticalLength_npHard :
    NPHard (encPair encMultiUnlinkedChartUnary encUnary) MultiUnlinkedVerticalLengthDecision := by
  refine multiUnlinkedZeroLength_npHard.trans
    ⟨fun C => (C, 0), id'.prod (const 0), fun C => ?_⟩
  simp only [Set.mem_ofPred_eq, MultiUnlinkedZeroLength, MultiUnlinkedVerticalLengthDecision,
    Nat.cast_zero]
  constructor
  · rintro ⟨hwf, stackings, hval, h0⟩
    exact ⟨hwf, stackings, hval, le_of_eq h0⟩
  · rintro ⟨hwf, stackings, hval, hle⟩
    exact ⟨hwf, stackings, hval, le_antisymm hle (C.multiTotalVerticalLength_nonneg stackings)⟩

end Papers.arxiv_2511_16812
