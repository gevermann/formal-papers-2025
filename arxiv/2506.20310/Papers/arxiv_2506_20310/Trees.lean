module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Chirica, Mário Pereira, "Unfolding
   Iterators: Specification and Verification of Higher-Order Iterators, in OCaml",
   arXiv:2506.20310, https://arxiv.org/abs/2506.20310. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Tree.Basic
public import Papers.arxiv_2506_20310.Sequences

/-!
# Binary Tree Iterators: `sum_tree`, `height_tree` (`fold_level`), and `gt_tree`

This module formalizes the Binary Trees case studies from Section 8.4 (Table 1,
`main.tex:1523-1528, 1567-1582`) of Chirica & Pereira (`arXiv:2506.20310`) on top of Mathlib's
canonical `BinaryTree` carrier (`Mathlib.Data.Tree.Basic`):

* `treeFlatten`, `treeSum`, `treeHeight`, `treeCountGt`, `levelNodes`, `treeLevels`: standard
  structural operations and level-by-level breadth-first decomposition of a `BinaryTree`.
* `treeCursorSpec`: flattening cursor specification (`main.tex:1568-1569`).
* `treeLevelCursorSpec`: level-order (`fold_level`) cursor specification ensuring position `i`
  of the visited sequence holds all elements at level `i` (`main.tex:1572-1576`).
* `sumTreeClient`, `sumTree_hoare`: `fold`-based summation of a `BinaryTree ℤ` (`main.tex:1524`).
* `heightTreeClient`, `heightTree_hoare`: `fold_level`-based height computation (`main.tex:1526`).
* `gtTreeClient`, `gtTree_hoare`: effectful `iter`-based threshold counting using `counterSpec`
  (`main.tex:1527, 1577-1581`).
* `trees_nonvacuity_witness`: concrete non-degenerate height-3 binary tree witness.
-/

public section

namespace Papers.arxiv_2506_20310

open Cslib.DataStructure

universe u

/-! ### Structural Operations on `BinaryTree` -/

/-- Pre-order flattening of a `BinaryTree` into a sequence (`main.tex:1568-1569`). -/
def treeFlatten {α : Type u} : BinaryTree α → List α
  | .nil => []
  | .node x l r => x :: (treeFlatten l ++ treeFlatten r)

/-- Recursive sum of all integer values stored in a `BinaryTree ℤ` (`main.tex:1524, 1569-1571`). -/
def treeSum : BinaryTree ℤ → ℤ
  | .nil => 0
  | .node x l r => x + treeSum l + treeSum r

/-- Recursive count of values strictly greater than threshold `k` in a `BinaryTree ℤ`
(`main.tex:1527, 1577-1581`). -/
def treeCountGt (k : ℤ) : BinaryTree ℤ → ℕ
  | .nil => 0
  | .node x l r => (if k < x then 1 else 0) + treeCountGt k l + treeCountGt k r

/-- Recursive height of a `BinaryTree` (`main.tex:1526, 1571-1576`). -/
def treeHeight {α : Type u} : BinaryTree α → ℕ
  | .nil => 0
  | .node _ l r => 1 + max (treeHeight l) (treeHeight r)

/-- Sequence of all node values at depth `d` in a `BinaryTree` (`main.tex:1574-1576`). -/
def levelNodes {α : Type u} : BinaryTree α → ℕ → List α
  | .nil, _ => []
  | .node x _ _, 0 => [x]
  | .node _ l r, d + 1 => levelNodes l d ++ levelNodes r d

/-- Level-by-level decomposition of a `BinaryTree`: position `i` holds `levelNodes t i` for
`0 ≤ i < treeHeight t` (`main.tex:1572-1576`). -/
def treeLevels {α : Type u} (t : BinaryTree α) : List (List α) :=
  (List.range (treeHeight t)).map (levelNodes t)

/-- The sum of `treeFlatten t` equals `treeSum t`. -/
theorem treeFlatten_sum (t : BinaryTree ℤ) : (treeFlatten t).sum = treeSum t := by
  induction t with
  | nil => rfl
  | node x l r ihl ihr =>
    simp only [treeFlatten, treeSum, List.sum_cons, List.sum_append, ihl, ihr, add_assoc]

/-- Counting elements strictly above `k` in `treeFlatten t` equals `treeCountGt k t`. -/
theorem treeFlatten_countP_gt (k : ℤ) (t : BinaryTree ℤ) :
    (treeFlatten t).countP (fun x => decide (k < x)) = treeCountGt k t := by
  induction t with
  | nil => rfl
  | node x l r ihl ihr =>
    simp only [treeFlatten, treeCountGt, List.countP_cons, List.countP_append, ihl, ihr]
    by_cases h : k < x
    · simp only [h, decide_true, ite_true]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      omega

/-- The number of levels in `treeLevels t` equals `treeHeight t`. -/
@[simp]
theorem treeLevels_length {α : Type u} (t : BinaryTree α) :
    (treeLevels t).length = treeHeight t := by
  simp only [treeLevels, List.length_map, List.length_range]

/-- Entry `i` of `treeLevels t` holds precisely `levelNodes t i` (`main.tex:1574-1576`). -/
theorem treeLevels_getElem {α : Type u} (t : BinaryTree α) {i : ℕ}
    (hi : i < (treeLevels t).length) :
    (treeLevels t)[i] = levelNodes t i := by
  simp only [treeLevels, List.getElem_map, List.getElem_range]

/-- Every level strictly below `treeHeight t` is nonempty. -/
theorem levelNodes_ne_nil_of_lt_height {α : Type u} (t : BinaryTree α) :
    ∀ {d : ℕ}, d < treeHeight t → levelNodes t d ≠ [] := by
  induction t with
  | nil =>
    intro d hd
    exact absurd hd (Nat.not_lt_zero d)
  | node x l r ihl ihr =>
    intro d hd
    cases d with
    | zero =>
      simp only [levelNodes, ne_eq, reduceCtorEq, not_false_eq_true]
    | succ k =>
      simp only [treeHeight] at hd
      simp only [levelNodes, ne_eq, List.append_eq_nil_iff, not_and]
      by_cases hkl : k < treeHeight l
      · exact fun h => absurd h (ihl hkl)
      · have hkr : k < treeHeight r := by omega
        exact fun _ => ihr hkr

/-- Every level at or above `treeHeight t` is empty. -/
theorem levelNodes_eq_nil_of_height_le {α : Type u} (t : BinaryTree α) :
    ∀ {d : ℕ}, treeHeight t ≤ d → levelNodes t d = [] := by
  induction t with
  | nil =>
    intro d _
    rfl
  | node x l r ihl ihr =>
    intro d hd
    cases d with
    | zero =>
      simp only [treeHeight] at hd
      omega
    | succ k =>
      simp only [treeHeight] at hd
      have hkl : treeHeight l ≤ k := by omega
      have hkr : treeHeight r ≤ k := by omega
      simp only [levelNodes, ihl hkl, ihr hkr, List.append_nil]

/-! ### Binary Tree Cursors and Verified Clients (`main.tex:1523-1528, 1567-1582`) -/

/-- Flattening cursor specification for a `BinaryTree` (`main.tex:1568-1569`). -/
def treeCursorSpec {α : Type u} (t : BinaryTree α) : CursorSpec α :=
  seqCursorSpec (treeFlatten t)

/-- Level-order (`fold_level`) cursor specification for a `BinaryTree` (`main.tex:1572-1576`). -/
def treeLevelCursorSpec {α : Type u} (t : BinaryTree α) : CursorSpec (List α) :=
  seqCursorSpec (treeLevels t)

/-- Every permitted visited sequence of `treeLevelCursorSpec t` has length `≤ treeHeight t` and
carries `levelNodes t i` at each position `i < v.length` (`main.tex:1574-1576`). -/
theorem treeLevelCursorSpec_permitted_getElem {α : Type u} (t : BinaryTree α)
    {v : List (List α)} (hp : (treeLevelCursorSpec t).permitted v) :
    v.length ≤ treeHeight t ∧
      ∀ i (hi : i < v.length), v[i] = levelNodes t i := by
  have hseq : seqPermitted (treeLevels t) v := (seqCursorSpec_permitted_iff _ _).mp hp
  have hpref : v <+: treeLevels t := (seqPermitted_iff_isPrefix (treeLevels t) v).mp hseq
  have hlen' : v.length ≤ (treeLevels t).length := hpref.length_le
  have htake : v = (treeLevels t).take v.length := eq_take_of_seqPermitted hseq
  refine ⟨treeLevels_length t ▸ hlen', fun i hi => ?_⟩
  have hi' : i < (treeLevels t).length := lt_of_lt_of_le hi hlen'
  have hget? : v[i]? = (treeLevels t)[i]? := by
    conv_lhs => rw [htake]
    rw [List.getElem?_take_of_lt hi]
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.some.injEq] at hget?
  exact hget?.trans (treeLevels_getElem t hi')

/-- Unfolded `sum_tree` client (`main.tex:1524, 1569-1571`). -/
@[expose] def sumTreeClient (t : BinaryTree ℤ) :
    (treeCursorSpec t).toStateTransitionSpec.Client ℤ :=
  cursorFoldClient (treeCursorSpec t) (· + ·) ((treeFlatten t).length + 1) 0

/-- **Verification of `sum_tree`** (`main.tex:1524, 1569-1571`):
folding `(· + ·)` over `treeCursorSpec t` computes `treeSum t`. -/
theorem sumTree_hoare (t : BinaryTree ℤ) :
    (treeCursorSpec t).toStateTransitionSpec.Hoare
      (fun st => st.visited = [])
      (sumTreeClient t)
      (fun res st' => res = treeSum t ∧ st'.visited = treeFlatten t) := by
  have hsum := sumCursor_hoare (treeFlatten t)
  refine StateTransitionSpec.Hoare.consequence hsum (fun _ h => h) ?_
  intro res st' ⟨_, hres, hvis⟩
  exact ⟨hres.trans (treeFlatten_sum t), hvis⟩

/-- Unfolded `height_tree` client using `fold_level` (`main.tex:1526, 1571-1576`). -/
@[expose] def heightTreeClient {α : Type u} (t : BinaryTree α) :
    (treeLevelCursorSpec t).toStateTransitionSpec.Client ℕ :=
  cursorFoldClient (treeLevelCursorSpec t) (fun acc _ => acc + 1) (treeHeight t + 1) 0

/-- **Verification of `height_tree` via `fold_level`** (`main.tex:1526, 1571-1576`):
folding level-by-level over `treeLevelCursorSpec t` with invariant `acc = v.length` computes
`treeHeight t`. -/
theorem heightTree_hoare {α : Type u} (t : BinaryTree α) :
    (treeLevelCursorSpec t).toStateTransitionSpec.Hoare
      (fun st => st.visited = [])
      (heightTreeClient t)
      (fun res st' => res = treeHeight t ∧ st'.visited = treeLevels t) := by
  have hvar : (treeLevelCursorSpec t).IsVariant (fun v => (treeLevels t).length - v.length) :=
    seqCursorSpec_isVariant (treeLevels t)
  have hmain := cursorFold_from_init_hoare (treeLevelCursorSpec t)
    (fun acc _ => acc + 1) 0 (fun a v => a = v.length)
    (fun v => (treeLevels t).length - v.length) hvar rfl
    (by
      intro a v x _ _ _ ha
      simp only [ha, List.length_append, List.length_singleton])
  have hfuelEq : (treeLevels t).length - ([] : List (List α)).length + 1 = treeHeight t + 1 := by
    simp only [treeLevels_length, List.length_nil, Nat.sub_zero]
  rw [hfuelEq] at hmain
  refine StateTransitionSpec.Hoare.consequence hmain (fun _ h => h) ?_
  intro res st' ⟨hres, hc⟩
  have hvis : st'.visited = treeLevels t :=
    eq_of_seqPermitted_complete
      ((seqCursorSpec_permitted_iff (treeLevels t) st'.visited).mp st'.permitted_visited)
      ((seqCursorSpec_complete_iff (treeLevels t) st'.visited).mp hc)
  rw [hvis, treeLevels_length] at hres
  exact ⟨hres, hvis⟩

/-- Unfolded effectful `gt_tree` client (`main.tex:1527, 1577-1581`): iterates over
`treeCursorSpec t` and increments a mutable `counterSpec` whenever an element exceeds `k`. -/
@[expose] def gtTreeClient (k : ℤ) (t : BinaryTree ℤ) :
    (product (treeCursorSpec t).toStateTransitionSpec counterSpec.{0}).Client PUnit :=
  cursorIterClient (treeCursorSpec t) counterSpec.{0}
    (fun x =>
      if k < x then
        .liftBind CounterOp.inc fun _ => .pure PUnit.unit
      else
        .pure PUnit.unit)
    ((treeFlatten t).length + 1)

/-- **Verification of `gt_tree`** (`main.tex:1527, 1577-1581`):
iterating over `treeCursorSpec t` and incrementing the counter reference for each node `> k`
establishes `count' = treeCountGt k t`. -/
theorem gtTree_hoare (k : ℤ) (t : BinaryTree ℤ) :
    (product (treeCursorSpec t).toStateTransitionSpec counterSpec.{0}).Hoare
      (fun st => st.1.visited = [] ∧ st.2.down = 0)
      (gtTreeClient k t)
      (fun _ st' => st'.2.down = treeCountGt k t ∧ st'.1.visited = treeFlatten t) := by
  have hiter := cursorIter_hoare (treeCursorSpec t) counterSpec.{0}
    (fun x =>
      if k < x then
        .liftBind CounterOp.inc fun _ => .pure PUnit.unit
      else
        .pure PUnit.unit)
    (fun c => c.down = 0)
    (fun v c => c.down = v.countP (fun x => decide (k < x)))
    (fun v => (treeFlatten t).length - v.length)
    (seqCursorSpec_isVariant (treeFlatten t))
    (fun _ hc0 => hc0)
    (by
      intro v x _ _ _
      by_cases hkx : k < x
      · simp only [hkx, ite_true]
        have hinc := counterSpec_hoare_inc.{0}
          (fun c => c.down = v.countP (fun y => decide (k < y)))
          (fun _ c' => c'.down = (v ++ [x]).countP (fun y => decide (k < y)))
          fun c hc => by
            simp only [hc, List.countP_append, List.countP_cons, List.countP_nil,
              hkx, decide_true, ite_true]
        exact StateTransitionSpec.Hoare.bind hinc
          (fun _ => StateTransitionSpec.Hoare.pure _ PUnit.unit _ fun _ h => h)
      · simp only [hkx, ite_false]
        refine StateTransitionSpec.Hoare.pure _ PUnit.unit _ fun c hc => ?_
        simp only [hc, List.countP_append, List.countP_cons, List.countP_nil,
          hkx, decide_false, Bool.false_eq_true, ite_false, add_zero])
  refine StateTransitionSpec.Hoare.consequence hiter (fun _ h => h) ?_
  intro _ st' ⟨hcnt, hc⟩
  have hvis : st'.1.visited = treeFlatten t :=
    eq_of_seqPermitted_complete
      ((seqCursorSpec_permitted_iff (treeFlatten t) st'.1.visited).mp st'.1.permitted_visited)
      ((seqCursorSpec_complete_iff (treeFlatten t) st'.1.visited).mp hc)
  rw [hvis, treeFlatten_countP_gt] at hcnt
  exact ⟨hcnt, hvis⟩

/-! ### Non-Degenerate Concrete Binary Tree Witness -/

/-- Non-degenerate concrete witness on a height-3 `BinaryTree ℤ` with mixed positive and negative
values, verifying `treeSum`, `treeHeight`, `treeCountGt`, and `treeLevels`. -/
theorem trees_nonvacuity_witness :
    let t : BinaryTree ℤ :=
      .node 5 (.node (-2) (.node 7 .nil .nil) .nil) (.node 3 .nil (.node 1 .nil .nil))
    treeSum t = 14 ∧
    treeHeight t = 3 ∧
    treeCountGt 2 t = 3 ∧
    treeLevels t = [[5], [-2, 3], [7, 1]] := by
  decide

end Papers.arxiv_2506_20310

end
