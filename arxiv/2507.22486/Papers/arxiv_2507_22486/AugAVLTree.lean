module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Boneh, Shay Golan, Matan Kraus,
   "Deterministic Longest Common Subsequence Approximation in Near-Linear Time",
   arXiv:2507.22486, https://arxiv.org/abs/2507.22486. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.DataStructure.AVLTree.Erase
public import Mathlib.Data.Nat.Log

/-!
# Height- and Subtree-Size-Augmented Key-Value AVL Trees

Defines `AugAVLTree κ ν`, a balanced binary search tree storing `(key, val)` entries along
with cached subtree height and cached subtree size (`O(1)` rank and order-statistic
selection). Its forgetful projection `toAVL : AugAVLTree κ ν → Cslib.DataStructure.AVLTree κ`
commutes with `mkNode`, `rotateLeft`, `rotateRight`, `balance`, `insert`, and `erase`,
inheriting full AVL balance, validity preservation, and the Fibonacci logarithmic height
bound `cachedHeight ≤ 2 * Nat.log 2 (cachedSize + 1)` directly from
`CslibFrontier.DataStructure.AVLTree`.

Every operation (`lookupTimed`, `insertTimed`, `eraseTimed`, `rankTimed`, `selectTimed`,
`toListTimed`) explicitly counts tree-node visits in `Cslib.Algorithms.Lean.TimeM ℕ`.

## Main definitions

* `AugAVLTree`: inductive augmented AVL tree type.
* `AugAVLTree.Valid`: underlying `AVLTree.Valid` plus `SizeConsistent`.
* `AugAVLTree.lookupTimed`, `insertTimed`, `eraseTimed`, `rankTimed`, `selectTimed`,
  `toListTimed`: timed balanced-tree operations.

## Main results

* `AugAVLTree.Valid.cachedHeight_le_two_mul_log`: logarithmic height bound.
* `AugAVLTree.lookupTimed_spec`, `rankTimed_spec`, `selectTimed_spec`, `toListTimed_spec`,
  `insertTimed_valid`, `eraseTimed_valid`, `toList_eraseTimed`: exact semantics and
  logarithmic/linear node-visit bounds.
-/

public section

namespace Papers.arxiv_2507_22486

open Cslib.Algorithms.Lean Cslib.DataStructure

/-- Height- and subtree-size-augmented binary search tree storing `(key, val)` pairs. -/
inductive AugAVLTree (κ : Type*) (ν : Type*) where
  | nil
  | node (key : κ) (val : ν) (height : ℕ) (size : ℕ) (left right : AugAVLTree κ ν)

namespace AugAVLTree

section Shape

variable {κ : Type*} {ν : Type*}

/-- Cached subtree height (`0` for `nil`). -/
@[expose] def cachedHeight : AugAVLTree κ ν → ℕ
  | .nil => 0
  | .node _ _ h _ _ _ => h

/-- Cached subtree size (`0` for `nil`). -/
@[expose] def cachedSize : AugAVLTree κ ν → ℕ
  | .nil => 0
  | .node _ _ _ s _ _ => s

/-- Forgetful projection to `Cslib.DataStructure.AVLTree κ`. -/
@[expose] def toAVL : AugAVLTree κ ν → AVLTree κ
  | .nil => .nil
  | .node k _ h _ l r => .node k h l.toAVL r.toAVL

/-- In-order list of `(key, val)` entries. -/
@[expose] def toList : AugAVLTree κ ν → List (κ × ν)
  | .nil => []
  | .node k v _ _ l r => l.toList ++ [(k, v)] ++ r.toList

/-- Subtree-size cache consistency predicate. -/
def SizeConsistent : AugAVLTree κ ν → Prop
  | .nil => True
  | .node _ _ _ s l r =>
      s = 1 + l.cachedSize + r.cachedSize ∧ SizeConsistent l ∧ SizeConsistent r

@[simp] theorem cachedHeight_nil : cachedHeight (.nil : AugAVLTree κ ν) = 0 := rfl
@[simp] theorem cachedHeight_node (k : κ) (v : ν) (h s : ℕ) (l r : AugAVLTree κ ν) :
    cachedHeight (.node k v h s l r) = h := rfl
@[simp] theorem cachedSize_nil : cachedSize (.nil : AugAVLTree κ ν) = 0 := rfl
@[simp] theorem cachedSize_node (k : κ) (v : ν) (h s : ℕ) (l r : AugAVLTree κ ν) :
    cachedSize (.node k v h s l r) = s := rfl
@[simp] theorem toAVL_nil : toAVL (.nil : AugAVLTree κ ν) = .nil := rfl
@[simp] theorem toAVL_node (k : κ) (v : ν) (h s : ℕ) (l r : AugAVLTree κ ν) :
    toAVL (.node k v h s l r) = .node k h l.toAVL r.toAVL := rfl
@[simp] theorem toList_nil : toList (.nil : AugAVLTree κ ν) = [] := rfl
@[simp] theorem toList_node (k : κ) (v : ν) (h s : ℕ) (l r : AugAVLTree κ ν) :
    toList (.node k v h s l r) = l.toList ++ [(k, v)] ++ r.toList := rfl

theorem cachedHeight_toAVL (t : AugAVLTree κ ν) : t.toAVL.cachedHeight = t.cachedHeight := by
  cases t <;> rfl

theorem length_toList_eq_numNodes (t : AugAVLTree κ ν) :
    t.toList.length = t.toAVL.numNodes := by
  induction t with
  | nil => rfl
  | node k v h s l r ihl ihr =>
    simp only [toList_node, List.length_append, List.length_singleton, toAVL_node,
      AVLTree.numNodes_node, ihl, ihr]
    omega

theorem SizeConsistent.cachedSize_eq_numNodes {t : AugAVLTree κ ν} (hs : t.SizeConsistent) :
    t.cachedSize = t.toAVL.numNodes := by
  induction t with
  | nil => rfl
  | node k v h s l r ihl ihr =>
    obtain ⟨rfl, hsl, hsr⟩ := hs
    simp only [cachedSize_node, toAVL_node, AVLTree.numNodes_node, ihl hsl, ihr hsr]

theorem SizeConsistent.length_toList {t : AugAVLTree κ ν} (hs : t.SizeConsistent) :
    t.toList.length = t.cachedSize := by
  rw [length_toList_eq_numNodes, hs.cachedSize_eq_numNodes]

/-- Construct a node with freshly computed cached height and size in `O(1)`. -/
@[expose] def mkNode (k : κ) (v : ν) (l r : AugAVLTree κ ν) : AugAVLTree κ ν :=
  .node k v (1 + max l.cachedHeight r.cachedHeight) (1 + l.cachedSize + r.cachedSize) l r

@[simp] theorem toAVL_mkNode (k : κ) (v : ν) (l r : AugAVLTree κ ν) :
    (mkNode k v l r).toAVL = AVLTree.mkNode k l.toAVL r.toAVL := by
  simp [mkNode, AVLTree.mkNode, cachedHeight_toAVL]

@[simp] theorem toList_mkNode (k : κ) (v : ν) (l r : AugAVLTree κ ν) :
    (mkNode k v l r).toList = l.toList ++ [(k, v)] ++ r.toList := rfl

theorem sizeConsistent_mkNode {k : κ} {v : ν} {l r : AugAVLTree κ ν}
    (hl : l.SizeConsistent) (hr : r.SizeConsistent) : (mkNode k v l r).SizeConsistent :=
  ⟨rfl, hl, hr⟩

/-- Single right rotation preserving `toList`, height cache, and size cache. -/
@[expose] def rotateRight (k : κ) (v : ν) : AugAVLTree κ ν → AugAVLTree κ ν → AugAVLTree κ ν
  | .node lk lv _ _ ll lr, r => mkNode lk lv ll (mkNode k v lr r)
  | .nil, r => mkNode k v .nil r

/-- Single left rotation preserving `toList`, height cache, and size cache. -/
@[expose] def rotateLeft (k : κ) (v : ν) (l : AugAVLTree κ ν) :
    AugAVLTree κ ν → AugAVLTree κ ν
  | .node rk rv _ _ rl rr => mkNode rk rv (mkNode k v l rl) rr
  | .nil => mkNode k v l .nil

theorem toAVL_rotateRight (k : κ) (v : ν) (l r : AugAVLTree κ ν) :
    (rotateRight k v l r).toAVL = AVLTree.rotateRight k l.toAVL r.toAVL := by
  cases l <;> simp [rotateRight, AVLTree.rotateRight]

theorem toAVL_rotateLeft (k : κ) (v : ν) (l r : AugAVLTree κ ν) :
    (rotateLeft k v l r).toAVL = AVLTree.rotateLeft k l.toAVL r.toAVL := by
  cases r <;> simp [rotateLeft, AVLTree.rotateLeft]

theorem toList_rotateRight (k : κ) (v : ν) (l r : AugAVLTree κ ν) :
    (rotateRight k v l r).toList = l.toList ++ [(k, v)] ++ r.toList := by
  cases l <;> simp [rotateRight, List.append_assoc]

theorem toList_rotateLeft (k : κ) (v : ν) (l r : AugAVLTree κ ν) :
    (rotateLeft k v l r).toList = l.toList ++ [(k, v)] ++ r.toList := by
  cases r <;> simp [rotateLeft, List.append_assoc]

theorem sizeConsistent_rotateRight {k : κ} {v : ν} {l r : AugAVLTree κ ν}
    (hl : l.SizeConsistent) (hr : r.SizeConsistent) : (rotateRight k v l r).SizeConsistent := by
  cases l with
  | nil => exact ⟨rfl, trivial, hr⟩
  | node _ _ _ _ _ _ => exact ⟨rfl, hl.2.1, ⟨rfl, hl.2.2, hr⟩⟩

theorem sizeConsistent_rotateLeft {k : κ} {v : ν} {l r : AugAVLTree κ ν}
    (hl : l.SizeConsistent) (hr : r.SizeConsistent) : (rotateLeft k v l r).SizeConsistent := by
  cases r with
  | nil => exact ⟨rfl, hl, trivial⟩
  | node _ _ _ _ _ _ => exact ⟨rfl, ⟨rfl, hl, hr.2.1⟩, hr.2.2⟩

/-- Rebalance a node whose children differ in height by at most `2`. -/
@[expose] def balance (k : κ) (v : ν) (l r : AugAVLTree κ ν) : AugAVLTree κ ν :=
  if r.cachedHeight + 1 < l.cachedHeight then
    match l with
    | .nil => mkNode k v l r
    | .node lk lv _ _ ll lr =>
      if lr.cachedHeight ≤ ll.cachedHeight then
        rotateRight k v l r
      else
        rotateRight k v (rotateLeft lk lv ll lr) r
  else if l.cachedHeight + 1 < r.cachedHeight then
    match r with
    | .nil => mkNode k v l r
    | .node rk rv _ _ rl rr =>
      if rl.cachedHeight ≤ rr.cachedHeight then
        rotateLeft k v l r
      else
        rotateLeft k v l (rotateRight rk rv rl rr)
  else
    mkNode k v l r

theorem toAVL_balance (k : κ) (v : ν) (l r : AugAVLTree κ ν) :
    (balance k v l r).toAVL = AVLTree.balance k l.toAVL r.toAVL := by
  unfold balance AVLTree.balance
  simp only [← cachedHeight_toAVL]
  split_ifs with h1 h2
  · cases l with
    | nil => exact toAVL_mkNode k v .nil r
    | node lk lv lh ls ll lr =>
      dsimp only
      by_cases hle : lr.toAVL.cachedHeight ≤ ll.toAVL.cachedHeight
      · simp [hle, toAVL_rotateRight]
      · simp [hle, toAVL_rotateRight, toAVL_rotateLeft]
  · cases r with
    | nil => exact toAVL_mkNode k v l .nil
    | node rk rv rh rs rl rr =>
      dsimp only
      by_cases hle : rl.toAVL.cachedHeight ≤ rr.toAVL.cachedHeight
      · simp [hle, toAVL_rotateLeft]
      · simp [hle, toAVL_rotateLeft, toAVL_rotateRight]
  · exact toAVL_mkNode k v l r

theorem toList_balance (k : κ) (v : ν) (l r : AugAVLTree κ ν) :
    (balance k v l r).toList = l.toList ++ [(k, v)] ++ r.toList := by
  unfold balance
  split_ifs with h1 h2
  · cases l with
    | nil => rfl
    | node lk lv lh ls ll lr =>
      dsimp only
      split_ifs
      · exact toList_rotateRight k v _ r
      · rw [toList_rotateRight, toList_rotateLeft]; rfl
  · cases r with
    | nil => rfl
    | node rk rv rh rs rl rr =>
      dsimp only
      split_ifs
      · exact toList_rotateLeft k v l _
      · rw [toList_rotateLeft, toList_rotateRight]; rfl
  · rfl

theorem sizeConsistent_balance {k : κ} {v : ν} {l r : AugAVLTree κ ν}
    (hl : l.SizeConsistent) (hr : r.SizeConsistent) : (balance k v l r).SizeConsistent := by
  unfold balance
  split_ifs with h1 h2
  · cases l with
    | nil => exact ⟨rfl, trivial, hr⟩
    | node lk lv lh ls ll lr =>
      dsimp only
      split_ifs
      · exact sizeConsistent_rotateRight hl hr
      · exact sizeConsistent_rotateRight (sizeConsistent_rotateLeft hl.2.1 hl.2.2) hr
  · cases r with
    | nil => exact ⟨rfl, hl, trivial⟩
    | node rk rv rh rs rl rr =>
      dsimp only
      split_ifs
      · exact sizeConsistent_rotateLeft hl hr
      · exact sizeConsistent_rotateLeft hl (sizeConsistent_rotateRight hr.2.1 hr.2.2)
  · exact ⟨rfl, hl, hr⟩

/-- Detach the leftmost `(key, val)` entry of `.node k v _ _ l r`, charging `1` tick per
visited node. -/
private def splitMinTimed (k : κ) (v : ν) :
    AugAVLTree κ ν → AugAVLTree κ ν → TimeM ℕ ((κ × ν) × AugAVLTree κ ν)
  | .nil, r => ⟨((k, v), r), 1⟩
  | .node lk lv _ _ ll lr, r =>
    let res := splitMinTimed lk lv ll lr
    ⟨(res.ret.1, balance k v res.ret.2 r), res.time + 1⟩

private theorem splitMinTimed_spec (k : κ) (v : ν) (l r : AugAVLTree κ ν) :
    let res := splitMinTimed k v l r
    res.ret.1.1 = (AVLTree.splitMin k l.toAVL r.toAVL).1 ∧
    res.ret.2.toAVL = (AVLTree.splitMin k l.toAVL r.toAVL).2 ∧
    res.ret.1 :: res.ret.2.toList = l.toList ++ [(k, v)] ++ r.toList ∧
    (l.SizeConsistent → r.SizeConsistent → res.ret.2.SizeConsistent) ∧
    (l.toAVL.HeightConsistent → res.time ≤ l.cachedHeight + 1) := by
  induction l generalizing k v r with
  | nil =>
    refine ⟨rfl, rfl, rfl, fun _ hr => hr, fun _ => le_rfl⟩
  | node lk lv lh ls ll lr ihll _ =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ihll lk lv lr
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · simp only [splitMinTimed, toAVL_node, AVLTree.splitMin, toAVL_balance, h2]
    · simp only [splitMinTimed, toList_balance, toList_node]
      rw [← List.cons_append, ← List.cons_append, h3, List.append_assoc]
    · intro hl hr
      exact sizeConsistent_balance (h4 hl.2.1 hl.2.2) hr
    · intro hcl
      obtain ⟨rfl, hcll, _⟩ := hcl
      have ht := h5 hcll
      simp only [splitMinTimed, cachedHeight_node, cachedHeight_toAVL] at ht ⊢
      omega

/-- Join the two children of a deleted node. -/
private def glueTimed (l : AugAVLTree κ ν) : AugAVLTree κ ν → TimeM ℕ (AugAVLTree κ ν)
  | .nil => ⟨l, 1⟩
  | .node rk rv _ _ rl rr =>
    let res := splitMinTimed rk rv rl rr
    ⟨balance res.ret.1.1 res.ret.1.2 l res.ret.2, res.time + 1⟩

private theorem glueTimed_spec (l r : AugAVLTree κ ν) :
    let res := glueTimed l r
    res.ret.toAVL = AVLTree.glue l.toAVL r.toAVL ∧
    res.ret.toList = l.toList ++ r.toList ∧
    (l.SizeConsistent → r.SizeConsistent → res.ret.SizeConsistent) ∧
    (r.toAVL.HeightConsistent → res.time ≤ r.cachedHeight + 1) := by
  cases r with
  | nil =>
    exact ⟨rfl, by simp [glueTimed], fun hl _ => hl, fun _ => le_rfl⟩
  | node rk rv rh rs rl rr =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := splitMinTimed_spec rk rv rl rr
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [glueTimed, toAVL_node, AVLTree.glue, toAVL_balance, h1, h2]
    · simp only [glueTimed, toList_balance, toList_node]
      rw [List.append_assoc, List.singleton_append, h3]
    · intro hl hr
      exact sizeConsistent_balance hl (h4 hr.2.1 hr.2.2)
    · intro hcr
      obtain ⟨rfl, hcrl, _⟩ := hcr
      have ht := h5 hcrl
      simp only [glueTimed, cachedHeight_node, cachedHeight_toAVL] at ht ⊢
      omega

/-- Timed in-order traversal returning `t.toList` in `O(t.cachedSize)` ticks. -/
def toListTimed (t : AugAVLTree κ ν) : TimeM ℕ (List (κ × ν)) :=
  go t []
where
  /-- Accumulating traversal charging `1` tick per node visited. -/
  go : AugAVLTree κ ν → List (κ × ν) → TimeM ℕ (List (κ × ν))
    | .nil, acc => ⟨acc, 1⟩
    | .node k v _ _ l r, acc =>
      let rRes := go r acc
      let lRes := go l ((k, v) :: rRes.ret)
      ⟨lRes.ret, lRes.time + rRes.time + 1⟩

private theorem toListTimed_go_spec (t : AugAVLTree κ ν) (acc : List (κ × ν)) :
    (toListTimed.go t acc).ret = t.toList ++ acc ∧
    (toListTimed.go t acc).time ≤ 3 * t.toAVL.numNodes + 1 := by
  induction t generalizing acc with
  | nil => simp [toListTimed.go]
  | node k v h s l r ihl ihr =>
    obtain ⟨hr_ret, hr_t⟩ := ihr acc
    obtain ⟨hl_ret, hl_t⟩ := ihl ((k, v) :: (toListTimed.go r acc).ret)
    refine ⟨?_, ?_⟩
    · dsimp only [toListTimed.go]
      rw [hl_ret, hr_ret]
      simp [toList_node]
    · simp only [toListTimed.go, toAVL_node, AVLTree.numNodes_node]
      omega

theorem toListTimed_spec (t : AugAVLTree κ ν) (hs : t.SizeConsistent) :
    (toListTimed t).ret = t.toList ∧ (toListTimed t).time ≤ 3 * t.cachedSize + 1 := by
  obtain ⟨hret, ht⟩ := toListTimed_go_spec t []
  rw [hs.cachedSize_eq_numNodes]
  unfold toListTimed
  exact ⟨by simpa using hret, ht⟩

/-- Select the `i`-th `(key, val)` pair in sorted order (`0`-based) using cached subtree sizes,
charging `1` tick per visited node. -/
def selectTimed (i : ℕ) : AugAVLTree κ ν → TimeM ℕ (Option (κ × ν))
  | .nil => ⟨none, 1⟩
  | .node k v _ _ l r =>
    if i < l.cachedSize then
      let res := selectTimed i l
      ⟨res.ret, res.time + 1⟩
    else if i = l.cachedSize then
      ⟨some (k, v), 1⟩
    else
      let res := selectTimed (i - l.cachedSize - 1) r
      ⟨res.ret, res.time + 1⟩

theorem selectTimed_spec {t : AugAVLTree κ ν} (hs : t.SizeConsistent)
    (hc : t.toAVL.HeightConsistent) (i : ℕ) :
    (selectTimed i t).ret = t.toList[i]? ∧
    (selectTimed i t).time ≤ t.cachedHeight + 1 := by
  induction t generalizing i with
  | nil => simp [selectTimed]
  | node k v h s l r ihl ihr =>
    obtain ⟨_, hsl, hsr⟩ := hs
    obtain ⟨rfl, hcl, hcr⟩ := hc
    have hll : l.toList.length = l.cachedSize := hsl.length_toList
    unfold selectTimed
    split_ifs with hlt heq
    · obtain ⟨hret, ht⟩ := ihl hsl hcl i
      refine ⟨?_, ?_⟩
      · simp only [toList_node, List.append_assoc, hret]
        rw [List.getElem?_append_left (by omega)]
      · simp only [cachedHeight_node, cachedHeight_toAVL] at ht ⊢
        omega
    · refine ⟨?_, by simp⟩
      simp only [toList_node, List.append_assoc, heq]
      rw [List.getElem?_append_right (by omega)]
      simp [hll]
    · obtain ⟨hret, ht⟩ := ihr hsr hcr (i - l.cachedSize - 1)
      refine ⟨?_, ?_⟩
      · simp only [toList_node, List.append_assoc, hret]
        rw [List.getElem?_append_right (by omega), List.singleton_append]
        have hsub : i - l.toList.length = (i - l.cachedSize - 1) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ]
      · simp only [cachedHeight_node, cachedHeight_toAVL] at ht ⊢
        omega

end Shape

section Ordered

variable {κ : Type*} [LinearOrder κ] {ν : Type*}

/-- Full validity of an augmented AVL tree: underlying AVL validity plus size consistency. -/
@[expose] def Valid (t : AugAVLTree κ ν) : Prop :=
  t.toAVL.Valid ∧ t.SizeConsistent

theorem valid_nil : Valid (.nil : AugAVLTree κ ν) :=
  ⟨AVLTree.valid_nil, trivial⟩

/-- Logarithmic height bound inherited directly from `Cslib.DataStructure.AVLTree`. -/
theorem Valid.cachedHeight_le_two_mul_log {t : AugAVLTree κ ν} (ht : t.Valid) :
    t.cachedHeight ≤ 2 * Nat.log 2 (t.cachedSize + 1) := by
  have h1 := ht.1.cachedHeight_le_two_mul_log
  rw [cachedHeight_toAVL, AVLTree.card_elements ht.1.ordered, ← ht.2.cachedSize_eq_numNodes] at h1
  exact h1

theorem mem_map_fst_toList_iff (t : AugAVLTree κ ν) (k : κ) :
    k ∈ t.toList.map Prod.fst ↔ k ∈ AVLTree.elements t.toAVL := by
  induction t with
  | nil => simp
  | node a v h s l r ihl ihr =>
    simp only [toList_node, List.map_append, List.map_singleton, List.mem_append,
      List.mem_singleton, toAVL_node, AVLTree.mem_elements_node, ihl, ihr]
    tauto

theorem pairwise_lt_map_fst_toList {t : AugAVLTree κ ν} (ho : t.toAVL.Ordered) :
    (t.toList.map Prod.fst).Pairwise (· < ·) := by
  induction t with
  | nil => exact List.Pairwise.nil
  | node a v h s l r ihl ihr =>
    obtain ⟨hol, hor, hl_a, ha_r⟩ := ho
    simp only [toList_node, List.map_append, List.append_assoc, List.singleton_append,
      List.map_cons]
    rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨ihl hol, ⟨fun b hb => ha_r b ((mem_map_fst_toList_iff r b).mp hb), ihr hor⟩, ?_⟩
    intro x hx y hy
    have hxa : x < a := hl_a x ((mem_map_fst_toList_iff l x).mp hx)
    rcases List.mem_cons.mp hy with rfl | hyr
    · exact hxa
    · exact lt_trans hxa (ha_r y ((mem_map_fst_toList_iff r y).mp hyr))

/-- Timed key lookup charging `1` tick per visited node. -/
def lookupTimed (k : κ) : AugAVLTree κ ν → TimeM ℕ (Option ν)
  | .nil => ⟨none, 1⟩
  | .node a v _ _ l r =>
    if k < a then
      let res := lookupTimed k l
      ⟨res.ret, res.time + 1⟩
    else if a < k then
      let res := lookupTimed k r
      ⟨res.ret, res.time + 1⟩
    else
      ⟨some v, 1⟩

private theorem valid_node_elim {a : κ} {b : ν} {h s : ℕ} {l r : AugAVLTree κ ν}
    (ht : (AugAVLTree.node a b h s l r).Valid) :
    l.Valid ∧ r.Valid ∧
    (∀ x ∈ l.toAVL.elements, x < a) ∧ (∀ x ∈ r.toAVL.elements, a < x) ∧
    h = 1 + max l.cachedHeight r.cachedHeight ∧
    l.toList.length = l.cachedSize := by
  obtain ⟨⟨hol, hor, hl_a, ha_r⟩, ⟨rfl, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩ := ht.1
  obtain ⟨_, hsl, hsr⟩ := ht.2
  exact ⟨⟨⟨hol, hcl, hbl⟩, hsl⟩, ⟨⟨hor, hcr, hbr⟩, hsr⟩, hl_a, ha_r,
    by rw [cachedHeight_toAVL, cachedHeight_toAVL], hsl.length_toList⟩

theorem lookupTimed_spec {t : AugAVLTree κ ν} (ht : t.Valid) (k : κ) :
    (∀ v, (lookupTimed k t).ret = some v ↔ (k, v) ∈ t.toList) ∧
    ((lookupTimed k t).ret = none ↔ k ∉ t.toList.map Prod.fst) ∧
    (lookupTimed k t).time ≤ t.cachedHeight + 1 := by
  induction t with
  | nil => simp [lookupTimed]
  | node a b h s l r ihl ihr =>
    obtain ⟨hvl, hvr, hl_a, ha_r, hh, _⟩ := valid_node_elim ht
    unfold lookupTimed
    split_ifs with hlt hgt
    · obtain ⟨h1, h2, h3⟩ := ihl hvl
      have hne : k ≠ a := ne_of_lt hlt
      have hnr : k ∉ r.toList.map Prod.fst := fun hm =>
        lt_asymm hlt (ha_r k ((mem_map_fst_toList_iff r k).mp hm))
      refine ⟨fun v => ?_, ?_, ?_⟩
      · rw [h1 v]
        simp only [toList_node, List.mem_append, List.mem_singleton, Prod.mk.injEq]
        refine ⟨fun hm => Or.inl (Or.inl hm), fun hm => ?_⟩
        rcases hm with (hm | ⟨rfl, _⟩) | hm
        · exact hm
        · exact absurd rfl hne
        · exact absurd (List.mem_map.mpr ⟨(k, v), hm, rfl⟩) hnr
      · rw [h2]
        simp only [toList_node, List.map_append, List.map_singleton, List.mem_append,
          List.mem_singleton, not_or]
        exact ⟨fun hnl => ⟨⟨hnl, hne⟩, hnr⟩, fun h => h.1.1⟩
      · simp only [cachedHeight_node] at h3 ⊢; omega
    · obtain ⟨h1, h2, h3⟩ := ihr hvr
      have hne : k ≠ a := ne_of_gt hgt
      have hnl : k ∉ l.toList.map Prod.fst := fun hm =>
        lt_asymm hgt (hl_a k ((mem_map_fst_toList_iff l k).mp hm))
      refine ⟨fun v => ?_, ?_, ?_⟩
      · rw [h1 v]
        simp only [toList_node, List.mem_append, List.mem_singleton, Prod.mk.injEq]
        refine ⟨fun hm => Or.inr hm, fun hm => ?_⟩
        rcases hm with (hm | ⟨rfl, _⟩) | hm
        · exact absurd (List.mem_map.mpr ⟨(k, v), hm, rfl⟩) hnl
        · exact absurd rfl hne
        · exact hm
      · rw [h2]
        simp only [toList_node, List.map_append, List.map_singleton, List.mem_append,
          List.mem_singleton, not_or]
        exact ⟨fun hnr => ⟨⟨hnl, hne⟩, hnr⟩, fun h => h.2⟩
      · simp only [cachedHeight_node] at h3 ⊢; omega
    · have hka : k = a := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hka
      have hnl : k ∉ l.toList.map Prod.fst := fun hm =>
        lt_irrefl k (hl_a k ((mem_map_fst_toList_iff l k).mp hm))
      have hnr : k ∉ r.toList.map Prod.fst := fun hm =>
        lt_irrefl k (ha_r k ((mem_map_fst_toList_iff r k).mp hm))
      refine ⟨fun v => ?_, ?_, by simp⟩
      · simp only [Option.some.injEq, toList_node, List.mem_append, List.mem_singleton,
          Prod.mk.injEq, true_and]
        refine ⟨fun hv => Or.inl (Or.inr hv.symm), fun hm => ?_⟩
        rcases hm with (hm | hv) | hm
        · exact absurd (List.mem_map.mpr ⟨(k, v), hm, rfl⟩) hnl
        · exact hv.symm
        · exact absurd (List.mem_map.mpr ⟨(k, v), hm, rfl⟩) hnr
      · simp [toList_node]

/-- Timed rank query returning the number of entries in `t` with key strictly less than `k`,
charging `1` tick per visited node. -/
def rankTimed (k : κ) : AugAVLTree κ ν → TimeM ℕ ℕ
  | .nil => ⟨0, 1⟩
  | .node a _ _ _ l r =>
    if k < a then
      let res := rankTimed k l
      ⟨res.ret, res.time + 1⟩
    else if a < k then
      let res := rankTimed k r
      ⟨l.cachedSize + 1 + res.ret, res.time + 1⟩
    else
      ⟨l.cachedSize, 1⟩

theorem rankTimed_spec {t : AugAVLTree κ ν} (ht : t.Valid) (k : κ) :
    (rankTimed k t).ret = (t.toList.filter fun p => decide (p.1 < k)).length ∧
    (rankTimed k t).time ≤ t.cachedHeight + 1 := by
  induction t with
  | nil => simp [rankTimed]
  | node a v h s l r ihl ihr =>
    obtain ⟨hvl, hvr, hl_a, ha_r, hh, hll⟩ := valid_node_elim ht
    unfold rankTimed
    split_ifs with hlt hgt
    · obtain ⟨hret, htime⟩ := ihl hvl
      have hfr : r.toList.filter (fun p => decide (p.1 < k)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp => by
          have hpa : a < p.1 := ha_r p.1 ((mem_map_fst_toList_iff r p.1).mp
            (List.mem_map.mpr ⟨p, hp, rfl⟩))
          simp [not_lt.mpr (le_of_lt (lt_trans hlt hpa))]
      refine ⟨?_, ?_⟩
      · simp only [toList_node, List.filter_append, List.filter_cons, hfr, List.length_append,
          List.length_nil, Nat.add_zero, hret, decide_eq_false (not_lt.mpr (le_of_lt hlt)),
          Bool.false_eq_true, ↓reduceIte, List.filter_nil]
      · simp only [cachedHeight_node] at htime ⊢; omega
    · obtain ⟨hret, htime⟩ := ihr hvr
      have hfl : l.toList.filter (fun p => decide (p.1 < k)) = l.toList :=
        List.filter_eq_self.mpr fun p hp => by
          have hpa : p.1 < a := hl_a p.1 ((mem_map_fst_toList_iff l p.1).mp
            (List.mem_map.mpr ⟨p, hp, rfl⟩))
          exact decide_eq_true (lt_trans hpa hgt)
      refine ⟨?_, ?_⟩
      · simp only [toList_node, List.filter_append, List.filter_cons, hfl, hll, hret,
          decide_eq_true hgt, ↓reduceIte, List.filter_nil, List.length_append,
          List.length_singleton]
      · simp only [cachedHeight_node] at htime ⊢; omega
    · have hka : k = a := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hka
      have hfl : l.toList.filter (fun p => decide (p.1 < k)) = l.toList :=
        List.filter_eq_self.mpr fun p hp =>
          decide_eq_true (hl_a p.1 ((mem_map_fst_toList_iff l p.1).mp
            (List.mem_map.mpr ⟨p, hp, rfl⟩)))
      have hfr : r.toList.filter (fun p => decide (p.1 < k)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp => by
          have hpk : k < p.1 := ha_r p.1 ((mem_map_fst_toList_iff r p.1).mp
            (List.mem_map.mpr ⟨p, hp, rfl⟩))
          simp [not_lt.mpr (le_of_lt hpk)]
      refine ⟨?_, by simp⟩
      simp [toList_node, hfl, hfr, hll]

/-- Timed insertion / replacement of `(k, v)` in `t`, rebalancing along the path. -/
def insertTimed (k : κ) (v : ν) : AugAVLTree κ ν → TimeM ℕ (AugAVLTree κ ν)
  | .nil => ⟨mkNode k v .nil .nil, 1⟩
  | .node a b h s l r =>
    if k < a then
      let res := insertTimed k v l
      ⟨balance a b res.ret r, res.time + 1⟩
    else if a < k then
      let res := insertTimed k v r
      ⟨balance a b l res.ret, res.time + 1⟩
    else
      ⟨.node a v h s l r, 1⟩

theorem toAVL_insertTimed (k : κ) (v : ν) (t : AugAVLTree κ ν) :
    (insertTimed k v t).ret.toAVL = AVLTree.insert k t.toAVL := by
  induction t with
  | nil => simp [insertTimed, AVLTree.insert]
  | node a b h s l r ihl ihr =>
    dsimp only [insertTimed, toAVL_node, AVLTree.insert]
    split_ifs with hlt hgt
    · simp [toAVL_balance, ihl]
    · simp [toAVL_balance, ihr]
    · rfl

theorem sizeConsistent_insertTimed (k : κ) (v : ν) {t : AugAVLTree κ ν} (hs : t.SizeConsistent) :
    (insertTimed k v t).ret.SizeConsistent := by
  induction t with
  | nil => exact ⟨rfl, trivial, trivial⟩
  | node a b h s l r ihl ihr =>
    unfold insertTimed
    split_ifs
    · exact sizeConsistent_balance (ihl hs.2.1) hs.2.2
    · exact sizeConsistent_balance hs.2.1 (ihr hs.2.2)
    · exact hs

theorem insertTimed_valid {t : AugAVLTree κ ν} (ht : t.Valid) (k : κ) (v : ν) :
    (insertTimed k v t).ret.Valid :=
  ⟨toAVL_insertTimed k v t ▸ AVLTree.valid_insert ht.1 k,
   sizeConsistent_insertTimed k v ht.2⟩

theorem insertTimed_time_le {t : AugAVLTree κ ν} (ht : t.Valid) (k : κ) (v : ν) :
    (insertTimed k v t).time ≤ t.cachedHeight + 1 := by
  induction t with
  | nil => simp [insertTimed]
  | node a b h s l r ihl ihr =>
    obtain ⟨⟨hol, hor, _, _⟩, ⟨rfl, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩ := ht.1
    obtain ⟨_, hsl, hsr⟩ := ht.2
    unfold insertTimed
    split_ifs
    · have hl := ihl ⟨⟨hol, hcl, hbl⟩, hsl⟩
      simp only [cachedHeight_node, cachedHeight_toAVL] at hl ⊢; omega
    · have hr := ihr ⟨⟨hor, hcr, hbr⟩, hsr⟩
      simp only [cachedHeight_node, cachedHeight_toAVL] at hr ⊢; omega
    · simp

/-- Membership characterization of `(insertTimed k v t).ret.toList`. -/
theorem mem_toList_insertTimed {t : AugAVLTree κ ν} (ht : t.Valid) (k : κ) (v : ν)
    (k' : κ) (v' : ν) :
    (k', v') ∈ (insertTimed k v t).ret.toList ↔
      (k' = k ∧ v' = v) ∨ (k' ≠ k ∧ (k', v') ∈ t.toList) := by
  induction t with
  | nil =>
    simp [insertTimed]
  | node a b h s l r ihl ihr =>
    obtain ⟨⟨hol, hor, hl_a, ha_r⟩, ⟨rfl, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩ := ht.1
    obtain ⟨_, hsl, hsr⟩ := ht.2
    have hvl : l.Valid := ⟨⟨hol, hcl, hbl⟩, hsl⟩
    have hvr : r.Valid := ⟨⟨hor, hcr, hbr⟩, hsr⟩
    unfold insertTimed
    split_ifs with hlt hgt
    · simp only [toList_balance, List.mem_append, List.mem_singleton, ihl hvl, toList_node,
        Prod.mk.injEq]
      have hne_a : a ≠ k := ne_of_gt hlt
      have hne_r : (k', v') ∈ r.toList → k' ≠ k := fun hmr heq => by
        have := ha_r k' ((mem_map_fst_toList_iff r k').mp (List.mem_map.mpr ⟨(k', v'), hmr, rfl⟩))
        exact lt_asymm hlt (heq ▸ this)
      constructor
      · rintro (((h | ⟨hne, hml⟩) | ⟨rfl, rfl⟩) | hmr)
        · exact Or.inl h
        · exact Or.inr ⟨hne, Or.inl (Or.inl hml)⟩
        · exact Or.inr ⟨hne_a, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
        · exact Or.inr ⟨hne_r hmr, Or.inr hmr⟩
      · rintro (h | ⟨hne, (hml | ⟨rfl, rfl⟩) | hmr⟩)
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr ⟨hne, hml⟩))
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr hmr
    · simp only [toList_balance, List.mem_append, List.mem_singleton, ihr hvr, toList_node,
        Prod.mk.injEq]
      have hne_a : a ≠ k := ne_of_lt hgt
      have hne_l : (k', v') ∈ l.toList → k' ≠ k := fun hml heq => by
        have := hl_a k' ((mem_map_fst_toList_iff l k').mp (List.mem_map.mpr ⟨(k', v'), hml, rfl⟩))
        exact lt_asymm hgt (heq ▸ this)
      constructor
      · rintro ((hml | ⟨rfl, rfl⟩) | (h | ⟨hne, hmr⟩))
        · exact Or.inr ⟨hne_l hml, Or.inl (Or.inl hml)⟩
        · exact Or.inr ⟨hne_a, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
        · exact Or.inl h
        · exact Or.inr ⟨hne, Or.inr hmr⟩
      · rintro (h | ⟨hne, (hml | ⟨rfl, rfl⟩) | hmr⟩)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inl hml)
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨hne, hmr⟩)
    · have hka : k = a := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hka
      simp only [toList_node, List.mem_append, List.mem_singleton, Prod.mk.injEq]
      have hne_l : (k', v') ∈ l.toList → k' ≠ k := fun hml =>
        ne_of_lt (hl_a k' ((mem_map_fst_toList_iff l k').mp
          (List.mem_map.mpr ⟨(k', v'), hml, rfl⟩)))
      have hne_r : (k', v') ∈ r.toList → k' ≠ k := fun hmr =>
        ne_of_gt (ha_r k' ((mem_map_fst_toList_iff r k').mp
          (List.mem_map.mpr ⟨(k', v'), hmr, rfl⟩)))
      constructor
      · rintro ((hml | ⟨rfl, rfl⟩) | hmr)
        · exact Or.inr ⟨hne_l hml, Or.inl (Or.inl hml)⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hne_r hmr, Or.inr hmr⟩
      · rintro (⟨rfl, rfl⟩ | ⟨hne, (hml | ⟨rfl, rfl⟩) | hmr⟩)
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inl (Or.inl hml)
        · exact absurd rfl hne
        · exact Or.inr hmr

/-- When inserting a strictly larger key `k` than all existing keys, `toList` appends `(k, v)`. -/
theorem toList_insertTimed_of_gt {t : AugAVLTree κ ν} (ht : t.Valid) (k : κ) (v : ν)
    (hgt : ∀ p ∈ t.toList, p.1 < k) :
    (insertTimed k v t).ret.toList = t.toList ++ [(k, v)] := by
  induction t with
  | nil => simp [insertTimed]
  | node a b h s l r _ ihr =>
    obtain ⟨⟨_, hor, _, _⟩, ⟨rfl, _, hcr⟩, ⟨_, _, _, hbr⟩⟩ := ht.1
    obtain ⟨_, _, hsr⟩ := ht.2
    have hak : a < k := hgt (a, b) (by simp [toList_node])
    have hnotlt : ¬ k < a := not_lt.mpr (le_of_lt hak)
    have hr_gt : ∀ p ∈ r.toList, p.1 < k := fun p hp => hgt p (by simp [toList_node, hp])
    unfold insertTimed
    simp only [hnotlt, hak, ↓reduceIte, toList_balance, toList_node,
      ihr ⟨⟨hor, hcr, hbr⟩, hsr⟩ hr_gt, List.append_assoc]

/-- Timed deletion of key `k` from `t`, rebalancing along the search and `splitMin` path. -/
def eraseTimed (k : κ) : AugAVLTree κ ν → TimeM ℕ (AugAVLTree κ ν)
  | .nil => ⟨.nil, 1⟩
  | .node a b _ _ l r =>
    if k < a then
      let res := eraseTimed k l
      ⟨balance a b res.ret r, res.time + 1⟩
    else if a < k then
      let res := eraseTimed k r
      ⟨balance a b l res.ret, res.time + 1⟩
    else
      let res := glueTimed l r
      ⟨res.ret, res.time + 1⟩

theorem toAVL_eraseTimed (k : κ) (t : AugAVLTree κ ν) :
    (eraseTimed k t).ret.toAVL = AVLTree.erase k t.toAVL := by
  induction t with
  | nil => rfl
  | node a b h s l r ihl ihr =>
    dsimp only [eraseTimed, toAVL_node, AVLTree.erase]
    split_ifs with hlt hgt
    · simp [toAVL_balance, ihl]
    · simp [toAVL_balance, ihr]
    · exact (glueTimed_spec l r).1

theorem sizeConsistent_eraseTimed (k : κ) {t : AugAVLTree κ ν} (hs : t.SizeConsistent) :
    (eraseTimed k t).ret.SizeConsistent := by
  induction t with
  | nil => trivial
  | node a b h s l r ihl ihr =>
    unfold eraseTimed
    split_ifs
    · exact sizeConsistent_balance (ihl hs.2.1) hs.2.2
    · exact sizeConsistent_balance hs.2.1 (ihr hs.2.2)
    · exact (glueTimed_spec l r).2.2.1 hs.2.1 hs.2.2

theorem eraseTimed_valid {t : AugAVLTree κ ν} (ht : t.Valid) (k : κ) :
    (eraseTimed k t).ret.Valid :=
  ⟨toAVL_eraseTimed k t ▸ AVLTree.valid_erase ht.1 k,
   sizeConsistent_eraseTimed k ht.2⟩

theorem eraseTimed_time_le {t : AugAVLTree κ ν} (ht : t.Valid) (k : κ) :
    (eraseTimed k t).time ≤ 2 * t.cachedHeight + 2 := by
  induction t with
  | nil => simp [eraseTimed]
  | node a b h s l r ihl ihr =>
    obtain ⟨⟨hol, hor, _, _⟩, ⟨rfl, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩ := ht.1
    obtain ⟨_, hsl, hsr⟩ := ht.2
    unfold eraseTimed
    split_ifs
    · have hl := ihl ⟨⟨hol, hcl, hbl⟩, hsl⟩
      simp only [cachedHeight_node, cachedHeight_toAVL] at hl ⊢; omega
    · have hr := ihr ⟨⟨hor, hcr, hbr⟩, hsr⟩
      simp only [cachedHeight_node, cachedHeight_toAVL] at hr ⊢; omega
    · have hg := (glueTimed_spec l r).2.2.2 hcr
      simp only [cachedHeight_node, cachedHeight_toAVL] at hg ⊢; omega

/-- Erasing key `k` removes exactly the entry with key `k` from `toList`, preserving order. -/
theorem toList_eraseTimed {t : AugAVLTree κ ν} (ht : t.Valid) (k : κ) :
    (eraseTimed k t).ret.toList = t.toList.filter (fun p => decide (p.1 ≠ k)) := by
  induction t with
  | nil => simp [eraseTimed]
  | node a b h s l r ihl ihr =>
    obtain ⟨hvl, hvr, hl_a, ha_r, _, _⟩ := valid_node_elim ht
    unfold eraseTimed
    split_ifs with hlt hgt
    · have hfr : r.toList.filter (fun p => decide (p.1 ≠ k)) = r.toList :=
        List.filter_eq_self.mpr fun p hp => decide_eq_true (ne_of_gt (lt_trans hlt
          (ha_r p.1 ((mem_map_fst_toList_iff r p.1).mp (List.mem_map.mpr ⟨p, hp, rfl⟩)))))
      simp only [toList_balance, toList_node, List.filter_append, List.filter_cons,
        decide_eq_true (ne_of_gt hlt), ↓reduceIte, List.filter_nil, hfr, ihl hvl]
    · have hfl : l.toList.filter (fun p => decide (p.1 ≠ k)) = l.toList :=
        List.filter_eq_self.mpr fun p hp => decide_eq_true (ne_of_lt (lt_trans
          (hl_a p.1 ((mem_map_fst_toList_iff l p.1).mp (List.mem_map.mpr ⟨p, hp, rfl⟩))) hgt))
      simp only [toList_balance, toList_node, List.filter_append, List.filter_cons,
        decide_eq_true (ne_of_lt hgt), ↓reduceIte, List.filter_nil, hfl, ihr hvr]
    · have hka : k = a := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hka
      have hfl : l.toList.filter (fun p => decide (p.1 ≠ k)) = l.toList :=
        List.filter_eq_self.mpr fun p hp => decide_eq_true (ne_of_lt
          (hl_a p.1 ((mem_map_fst_toList_iff l p.1).mp (List.mem_map.mpr ⟨p, hp, rfl⟩))))
      have hfr : r.toList.filter (fun p => decide (p.1 ≠ k)) = r.toList :=
        List.filter_eq_self.mpr fun p hp => decide_eq_true (ne_of_gt
          (ha_r p.1 ((mem_map_fst_toList_iff r p.1).mp (List.mem_map.mpr ⟨p, hp, rfl⟩))))
      rw [(glueTimed_spec l r).2.1]
      simp only [toList_node, List.filter_append, List.filter_cons, List.filter_nil,
        ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]
      rw [hfl, hfr]

end Ordered

end AugAVLTree

end Papers.arxiv_2507_22486
