module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17887.VertexRankingOpt

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Schäffer's Greedy Vertex Ranking and Optimality

Helper module proving correctness and exact optimality of Schäffer's bottom-up greedy bitmask
vertex ranking for Section 3.2 (`Corollary vertexRankingCorollary`) of Michał Szyfelbein,
*"Searching in trees with $k$-up-modular cost functions"* (arXiv:2504.17887).

## Main definitions

- `Papers.arxiv_2504_17887.IsZeroRanking`, `IsVisibleAt`, `visLabels`: 0-indexed vertex rankings
  and visible labels at the root of a rooted tree.
- `Papers.arxiv_2504_17887.greedyMask`, `greedyLabel`: Schäffer's bottom-up greedy bitmask and
  vertex labeling.

## Main results

- `Papers.arxiv_2504_17887.greedyLabel_spec`: `greedyLabel` is a valid 0-indexed vertex ranking
  minimizing the binary value `maskVal (visLabels T hT R f)` over all valid rankings `f`.
- `Papers.arxiv_2504_17887.greedyLabel_le_of_isDecisionTree`, `greedyLabel_le_log`: optimality
  against every valid decision tree and `≤ Nat.log 2 S.card` label bound.

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph

/-! ### Section 4: Schäffer's Greedy Labeling and Optimality -/

section GreedyLabelAndOptimality

variable {V : Type*}

/-- A 0-indexed vertex ranking on `T[S]` (shifting by `+1` yields an `IsVertexRanking`). -/
def IsZeroRanking [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (S : Finset V) (f : V → ℕ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → f u = f v → ∃ z ∈ openPath T hT u v, f v < f z

theorem isZeroRanking_iff [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {S : Finset V} {f : V → ℕ} :
    IsZeroRanking T hT S f ↔
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → f u = f v → ∃ z ∈ openPath T hT u v, f v < f z := by rfl

/-- A vertex `u ∈ R.verts` is visible at `R.root` under `f` when every other vertex on the path
from `u` to `R.root` has a strictly smaller label. -/
def IsVisibleAt [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (R : SearchTree V) (f : V → ℕ) (u : V) : Prop :=
  u ∈ R.verts ∧ ∀ z ∈ treePathVerts T hT u R.root, z ≠ u → f z < f u

theorem isVisibleAt_iff [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {R : SearchTree V} {f : V → ℕ} {u : V} :
    IsVisibleAt T hT R f u ↔
      u ∈ R.verts ∧ ∀ z ∈ treePathVerts T hT u R.root, z ≠ u → f z < f u := by rfl

theorem IsVisibleAt.mem_verts [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {R : SearchTree V} {f : V → ℕ} {u : V} (h : IsVisibleAt T hT R f u) : u ∈ R.verts := h.1

theorem IsVisibleAt.lt_of_mem_path [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {R : SearchTree V} {f : V → ℕ} {u : V} (h : IsVisibleAt T hT R f u)
    {z : V} (hz : z ∈ treePathVerts T hT u R.root) (hne : z ≠ u) : f z < f u := h.2 z hz hne

/-- The finite set of visible 0-indexed labels at `R.root`. -/
noncomputable def visLabels [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (R : SearchTree V) (f : V → ℕ) : Finset ℕ := by
  classical
  exact (R.verts.filter fun u ↦ ∀ z ∈ treePathVerts T hT u R.root, z ≠ u → f z < f u).image f

theorem mem_visLabels_iff [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {R : SearchTree V} {f : V → ℕ} {c : ℕ} :
    c ∈ visLabels T hT R f ↔ ∃ u, IsVisibleAt T hT R f u ∧ f u = c := by
  classical
  simp [visLabels, IsVisibleAt]

theorem root_isVisibleAt [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree)
    (R : SearchTree V) (f : V → ℕ) : IsVisibleAt T hT R f R.root := by
  refine ⟨R.root_mem_verts, fun z hz hne ↦ ?_⟩
  rw [treePathVerts_self hT, Finset.mem_singleton] at hz
  exact absurd hz hne

/-- Under a 0-indexed vertex ranking, at most one visible vertex at `R.root` has any given label. -/
theorem visible_unique_of_isZeroRanking [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {R : SearchTree V} {f : V → ℕ} (hf : IsZeroRanking T hT R.verts f)
    {u₁ u₂ : V} (h₁ : IsVisibleAt T hT R f u₁) (h₂ : IsVisibleAt T hT R f u₂)
    (heq : f u₁ = f u₂) : u₁ = u₂ := by
  by_contra hne
  obtain ⟨z, hz, hlt⟩ := hf u₁ h₁.1 u₂ h₂.1 hne heq
  have hz_mem : z ∈ treePathVerts T hT u₁ u₂ :=
    (mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hz).1
  have hz_ne1 := ((mem_openPath_iff hT).mp hz).2.1
  have hz_ne2 := ((mem_openPath_iff hT).mp hz).2.2
  rcases Finset.mem_union.mp (treePathVerts_subset_union hT u₁ R.root u₂ hz_mem) with h1 | h2
  · have := h₁.2 z h1 hz_ne1; omega
  · rw [treePathVerts_symm hT] at h2
    have := h₂.2 z h2 hz_ne2; omega

/-- Visibility and collision characterization at an internal node `R = .node v cs` of a spanning
rooted tree under any 0-indexed vertex ranking `f`. -/
theorem visLabels_node_spec [DecidableEq V] {T : SimpleGraph V} {hT : T.IsTree}
    {S : Finset V} {v : V} {cs : List (SearchTree V)}
    (hR : IsSpanningRootedTree T S (.node v cs)) {f : V → ℕ}
    (hf : IsZeroRanking T hT S f) :
    (∀ c₁ ∈ cs, ∀ c₂ ∈ cs, c₁ ≠ c₂ →
      ∀ a ∈ visLabels T hT c₁ f, a ∈ visLabels T hT c₂ f → a < f v) ∧
    (∀ c ∈ cs, f v ∉ visLabels T hT c f) ∧
    (∀ a, a ∈ visLabels T hT (.node v cs) f ↔
      a = f v ∨ (f v < a ∧ ∃ c ∈ cs, a ∈ visLabels T hT c f)) := by
  have hverts := (isSpanningRootedTree_iff.mp hR).1
  have hvS : v ∈ S := hverts ▸ SearchTree.root_mem_verts _
  have hvnot := (SearchTree.nodupVerts_node_iff.mp (isSpanningRootedTree_iff.mp hR).2.1).1
  refine ⟨?_, ?_, ?_⟩
  · intro c₁ hc₁ c₂ hc₂ hne a ha1 ha2
    obtain ⟨u₁, hu₁, rfl⟩ := mem_visLabels_iff.mp ha1
    obtain ⟨u₂, hu₂, hfeq⟩ := mem_visLabels_iff.mp ha2
    have hu1S : u₁ ∈ S := hverts ▸ SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨c₁, hc₁, hu₁.1⟩)
    have hu2S : u₂ ∈ S := hverts ▸ SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨c₂, hc₂, hu₂.1⟩)
    have hu12 : u₁ ≠ u₂ := by
      have hpw := (SearchTree.nodupVerts_node_iff.mp (isSpanningRootedTree_iff.mp hR).2.1).2.2
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₁
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₂
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact fun h ↦ Finset.disjoint_left.mp
          (List.pairwise_iff_getElem.mp hpw i j hi hj hlt) hu₁.1 (h ▸ hu₂.1)
      · exact absurd rfl hne
      · exact fun h ↦ Finset.disjoint_left.mp
          (List.pairwise_iff_getElem.mp hpw j i hj hi hgt) hu₂.1 (h.symm ▸ hu₁.1)
    obtain ⟨z, hz, hlt⟩ := hf u₁ hu1S u₂ hu2S hu12 hfeq.symm
    have hzP : z ∈ treePathVerts T hT u₁ u₂ :=
      (mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hz).1
    have hzu1 := ((mem_openPath_iff hT).mp hz).2.1
    have hzu2 := ((mem_openPath_iff hT).mp hz).2.2
    have hP := (treePathVerts_between_children hT hR hc₁ hc₂ hne hu₁.1 hu₂.1).2
    rw [hP] at hzP
    rcases Finset.mem_insert.mp hzP with rfl | hzU
    · omega
    · rcases Finset.mem_union.mp hzU with hz1 | hz2
      · have := hu₁.2 z hz1 hzu1; omega
      · have := hu₂.2 z hz2 hzu2; omega
  · intro c hc hmem
    obtain ⟨u, hu, hfu⟩ := mem_visLabels_iff.mp hmem
    have huS : u ∈ S := hverts ▸ SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨c, hc, hu.1⟩)
    have huv : u ≠ v := fun h ↦ hvnot (SearchTree.mem_vertsList_iff.mpr ⟨c, hc, h ▸ hu.1⟩)
    obtain ⟨z, hz, hlt⟩ := hf u huS v hvS huv hfu
    have hzP : z ∈ treePathVerts T hT u v :=
      (mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hz).1
    have hzu := ((mem_openPath_iff hT).mp hz).2.1
    have hzv := ((mem_openPath_iff hT).mp hz).2.2
    rw [treePathVerts_child_to_root hT hR hc hu.1] at hzP
    rcases Finset.mem_insert.mp hzP with rfl | hz1
    · exact hzv rfl
    · have := hu.2 z hz1 hzu; omega
  · intro a
    simp only [mem_visLabels_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases SearchTree.mem_verts_node_iff.mp hu.1 with rfl | ⟨c, hc, huc⟩
      · exact Or.inl rfl
      · right
        have huv : u ≠ v := fun h ↦ hvnot (SearchTree.mem_vertsList_iff.mpr ⟨c, hc, h ▸ huc⟩)
        have hP := treePathVerts_child_to_root hT hR hc huc
        have hfv_lt : f v < f u :=
          hu.2 v (by rw [SearchTree.root_node, hP]; exact Finset.mem_insert_self _ _) huv.symm
        exact ⟨hfv_lt, c, hc, u, ⟨huc, fun z hz hzu ↦ hu.2 z (by
          rw [SearchTree.root_node, hP]; exact Finset.mem_insert_of_mem hz) hzu⟩, rfl⟩
    · rintro (rfl | ⟨hfv_lt, c, hc, u, hu, rfl⟩)
      · exact ⟨v, root_isVisibleAt T hT (.node v cs) f, rfl⟩
      · refine ⟨u, ⟨SearchTree.mem_verts_node_iff.mpr (Or.inr ⟨c, hc, hu.1⟩), ?_⟩, rfl⟩
        intro z hz hzu
        rw [SearchTree.root_node, treePathVerts_child_to_root hT hR hc hu.1] at hz
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact hfv_lt
        · exact hu.2 z hz1 hzu

mutual
/-- Compute `(unionMask, collMask)` over the greedy child masks of `cs`. -/
def greedyChildMasks : List (SearchTree V) → ℕ × ℕ
  | [] => (0, 0)
  | c :: cs =>
    let m := greedyMask c
    let (u, col) := greedyChildMasks cs
    (u ||| m, col ||| (u &&& m))
termination_by cs => sizeOf cs

/-- Schäffer's greedy visible-label bitmask for a rooted tree `R`. -/
def greedyMask : SearchTree V → ℕ
  | .node _ cs =>
    let (u, col) := greedyChildMasks cs
    let r := chooseGreedyLabel u col
    ((u >>> r) ||| 1) <<< r
termination_by R => sizeOf R
end

/-- Equation lemma for `greedyChildMasks []`. -/
theorem greedyChildMasks_nil : greedyChildMasks ([] : List (SearchTree V)) = (0, 0) := by
  rw [greedyChildMasks]

/-- Equation lemma for `greedyChildMasks (c :: cs)`. -/
theorem greedyChildMasks_cons (c : SearchTree V) (cs : List (SearchTree V)) :
    greedyChildMasks (c :: cs) =
      ((greedyChildMasks cs).1 ||| greedyMask c,
        (greedyChildMasks cs).2 ||| ((greedyChildMasks cs).1 &&& greedyMask c)) := by
  rw [greedyChildMasks]

/-- Equation lemma for `greedyMask (.node v cs)`. -/
theorem greedyMask_node (v : V) (cs : List (SearchTree V)) :
    greedyMask (.node v cs) =
      let (u, col) := greedyChildMasks cs
      let r := chooseGreedyLabel u col
      ((u >>> r) ||| 1) <<< r := by
  rw [greedyMask]

theorem greedyChildMasks_testBit (cs : List (SearchTree V)) (i : ℕ) :
    ((greedyChildMasks cs).1.testBit i = true ↔ ∃ c ∈ cs, (greedyMask c).testBit i = true) ∧
    ((greedyChildMasks cs).2.testBit i = true ↔
      ∃ idx₁ idx₂ : Fin cs.length, idx₁ ≠ idx₂ ∧
        (greedyMask cs[idx₁]).testBit i = true ∧ (greedyMask cs[idx₂]).testBit i = true) := by
  induction cs with
  | nil => simp [greedyChildMasks]
  | cons a cs ih =>
    rw [greedyChildMasks]
    simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, ih.1, ih.2]
    constructor
    · constructor
      · rintro (⟨c, hc, h⟩ | ha)
        · exact ⟨c, List.mem_cons_of_mem _ hc, h⟩
        · exact ⟨a, List.mem_cons_self, ha⟩
      · rintro ⟨c, hc, h⟩
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact Or.inr h
        · exact Or.inl ⟨c, hmem, h⟩
    · constructor
      · rintro (⟨idx₁, idx₂, hne, h1, h2⟩ | ⟨⟨c, hc, hc_b⟩, ha_b⟩)
        · refine ⟨idx₁.succ, idx₂.succ, Fin.succ_injective _ |>.ne hne, h1, h2⟩
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
          exact ⟨⟨0, Nat.succ_pos _⟩, ⟨k + 1, Nat.succ_lt_succ hk⟩, by simp, ha_b, hc_b⟩
      · rintro ⟨idx₁, idx₂, hne, h1, h2⟩
        cases idx₁ using Fin.cases with
        | zero =>
          cases idx₂ using Fin.cases with
          | zero => exact absurd rfl hne
          | succ j => exact Or.inr ⟨⟨cs[j], List.getElem_mem _, h2⟩, h1⟩
        | succ i =>
          cases idx₂ using Fin.cases with
          | zero => exact Or.inr ⟨⟨cs[i], List.getElem_mem _, h1⟩, h2⟩
          | succ j => exact Or.inl ⟨i, j, fun h ↦ hne (congrArg Fin.succ h), h1, h2⟩

/-- Mask update formula: bit `i` of `((u >>> r) ||| 1) <<< r` is set iff
`i = r` or `(r < i ∧ u.testBit i = true)`. -/
theorem shiftMask_testBit (u r i : ℕ) :
    (((u >>> r) ||| 1) <<< r).testBit i = true ↔ i = r ∨ (r < i ∧ u.testBit i = true) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hri : r ≤ i
  · simp only [decide_eq_true hri, Bool.true_and, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_shiftRight, show r + (i - r) = i by omega]
    by_cases heq : i = r
    · subst heq; simp
    · have hgt : r < i := by omega
      have h1 : (1 : ℕ).testBit (i - r) = false := by
        cases h : i - r with
        | zero => omega
        | succ k => simp [Nat.testBit_succ]
      simp [heq, hgt, h1]
  · simp only [decide_eq_false hri, Bool.false_and, Bool.false_eq_true, false_iff, not_or, not_and]
    exact ⟨by omega, fun h ↦ by omega⟩

mutual
/-- The 0-indexed Schäffer greedy label assigned to each vertex of `R` (`0` outside `R.verts`). -/
def greedyLabel [DecidableEq V] (v : V) : SearchTree V → ℕ
  | .node q cs =>
    if v = q then
      let (u, col) := greedyChildMasks cs
      chooseGreedyLabel u col
    else
      greedyLabelList v cs
termination_by R => sizeOf R

/-- Helper looking up `greedyLabel` in the child containing `v`. -/
def greedyLabelList [DecidableEq V] (v : V) : List (SearchTree V) → ℕ
  | [] => 0
  | c :: cs => if v ∈ c.verts then greedyLabel v c else greedyLabelList v cs
termination_by cs => sizeOf cs
end

/-- Equation lemma for `greedyLabel` at the root of `.node v cs`. -/
theorem greedyLabel_root [DecidableEq V] (v : V) (cs : List (SearchTree V)) :
    greedyLabel v (.node v cs) =
      chooseGreedyLabel (greedyChildMasks cs).1 (greedyChildMasks cs).2 := by
  rw [greedyLabel]
  simp

private theorem greedyLabelList_eq_of_mem [DecidableEq V] {v : V} {cs : List (SearchTree V)}
    (hpw : cs.Pairwise fun c₁ c₂ ↦ Disjoint c₁.verts c₂.verts) {c : SearchTree V}
    (hc : c ∈ cs) (hv : v ∈ c.verts) :
    greedyLabelList v cs = greedyLabel v c := by
  induction cs with
  | nil => simp at hc
  | cons a cs ih =>
    rw [List.pairwise_cons] at hpw
    rw [greedyLabelList]
    rcases List.mem_cons.mp hc with rfl | hmem
    · simp only [hv, ↓reduceIte]
    · have hnot : v ∉ a.verts := fun hva ↦ Finset.disjoint_left.mp (hpw.1 c hmem) hva hv
      simp only [hnot, ↓reduceIte]
      exact ih hpw.2 hmem

theorem greedyLabel_eq_on_child [DecidableEq V] {v : V} {cs : List (SearchTree V)}
    (hnd : (SearchTree.node v cs).NodupVerts) {c : SearchTree V} (hc : c ∈ cs)
    {x : V} (hx : x ∈ c.verts) :
    greedyLabel x (.node v cs) = greedyLabel x c := by
  obtain ⟨hvnot, _, hpw⟩ := SearchTree.nodupVerts_node_iff.mp hnd
  have hxv : x ≠ v := fun h ↦ hvnot (SearchTree.mem_vertsList_iff.mpr ⟨c, hc, h ▸ hx⟩)
  rw [greedyLabel]
  simp only [hxv, ↓reduceIte]
  exact greedyLabelList_eq_of_mem hpw hc hx

/-- `greedyLabel · R` is a valid 0-indexed vertex ranking on `T[S]`, its visible-label set has
binary value `greedyMask R`, and it minimizes `maskVal (visLabels T hT R f)` over all valid
0-indexed rankings `f`. -/
theorem greedyLabel_spec [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {R : SearchTree V} (hR : IsSpanningRootedTree T S R) :
    IsZeroRanking T hT S (fun x ↦ greedyLabel x R) ∧
    greedyMask R = maskVal (visLabels T hT R (fun x ↦ greedyLabel x R)) ∧
    ∀ f : V → ℕ, IsZeroRanking T hT S f →
      greedyMask R ≤ maskVal (visLabels T hT R f) := by
  induction R using SearchTree.ind generalizing S with
  | h v cs ih =>
    obtain ⟨hvS, hcs, hnd_v, _⟩ := hR.node_spec hT
    have hverts := (isSpanningRootedTree_iff.mp hR).1
    have hnd := (isSpanningRootedTree_iff.mp hR).2.1
    obtain ⟨hvnot, hcs_nd, hpw⟩ := SearchTree.nodupVerts_node_iff.mp hnd
    have hcs_nodup : cs.Nodup := List.Nodup.of_map SearchTree.verts hnd_v
    set u := (greedyChildMasks cs).1
    set col := (greedyChildMasks cs).2
    set r := chooseGreedyLabel u col
    have hr_spec := chooseGreedyLabel_spec u col
    have hv_lbl : greedyLabel v (.node v cs) = r := by rw [greedyLabel]; simp [u, col, r]
    -- Apply IH to every child `c ∈ cs`.
    have hih : ∀ c ∈ cs,
        IsZeroRanking T hT c.verts (fun x ↦ greedyLabel x c) ∧
        greedyMask c = maskVal (visLabels T hT c (fun x ↦ greedyLabel x c)) ∧
        ∀ f : V → ℕ, IsZeroRanking T hT c.verts f →
          greedyMask c ≤ maskVal (visLabels T hT c f) :=
      fun c hc ↦ ih c hc (hcs c hc).2.2
    -- Relate `u` and `col` to `visLabels` of children.
    have hu_iff : ∀ a, u.testBit a = true ↔
        ∃ c ∈ cs, a ∈ visLabels T hT c (fun x ↦ greedyLabel x c) := by
      intro a
      rw [(greedyChildMasks_testBit cs a).1]
      constructor
      · rintro ⟨c, hc, hb⟩
        rw [(hih c hc).2.1, maskVal_testBit_iff] at hb
        exact ⟨c, hc, hb⟩
      · rintro ⟨c, hc, ha⟩
        exact ⟨c, hc, by rw [(hih c hc).2.1, maskVal_testBit_iff]; exact ha⟩
    have hcol_iff : ∀ a, col.testBit a = true ↔
        ∃ c₁ ∈ cs, ∃ c₂ ∈ cs, c₁ ≠ c₂ ∧
          a ∈ visLabels T hT c₁ (fun x ↦ greedyLabel x c₁) ∧
          a ∈ visLabels T hT c₂ (fun x ↦ greedyLabel x c₂) := by
      intro a
      rw [(greedyChildMasks_testBit cs a).2]
      constructor
      · rintro ⟨i, j, hne, h1, h2⟩
        have hc1 : cs[i.1] ∈ cs := List.getElem_mem i.2
        have hc2 : cs[j.1] ∈ cs := List.getElem_mem j.2
        have hne_c : cs[i.1] ≠ cs[j.1] := fun h ↦
          hne ((List.nodup_iff_injective_getElem.mp hcs_nodup) h)
        change (greedyMask cs[i.1]).testBit a = true at h1
        change (greedyMask cs[j.1]).testBit a = true at h2
        rw [(hih _ hc1).2.1, maskVal_testBit_iff] at h1
        rw [(hih _ hc2).2.1, maskVal_testBit_iff] at h2
        exact ⟨cs[i.1], hc1, cs[j.1], hc2, hne_c, h1, h2⟩
      · rintro ⟨c₁, hc₁, c₂, hc₂, hne, h1, h2⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₁
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₂
        have hij : (⟨i, hi⟩ : Fin cs.length) ≠ ⟨j, hj⟩ := fun h ↦ hne (by cases h; rfl)
        refine ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, ?_, ?_⟩
        · change (greedyMask cs[i]).testBit a = true
          rw [(hih _ hc₁).2.1, maskVal_testBit_iff]; exact h1
        · change (greedyMask cs[j]).testBit a = true
          rw [(hih _ hc₂).2.1, maskVal_testBit_iff]; exact h2
    -- Helper: if every `z ≠ u` on `P(u, c.root)` has `greedyLabel z c ≤ greedyLabel u c`,
    -- then `u` is visible at `c.root`.
    have hvis_of_le : ∀ c ∈ cs, ∀ u ∈ c.verts,
        (∀ z ∈ treePathVerts T hT u c.root, z ≠ u → greedyLabel z c ≤ greedyLabel u c) →
        IsVisibleAt T hT c (fun w ↦ greedyLabel w c) u := by
      intro c hc u hu hle_all
      refine ⟨hu, fun z hz hzu ↦ ?_⟩
      have hz_c : z ∈ c.verts :=
        treePathVerts_subset_of_isSubtreeSet hT (hcs c hc).2.2.isSubtreeSet hu c.root_mem_verts hz
      rcases lt_or_eq_of_le (hle_all z hz hzu) with hlt | hzeq
      · exact hlt
      · exfalso
        obtain ⟨w, hw, hwlt⟩ := (hih c hc).1 z hz_c u hu hzu hzeq
        have hw_path : w ∈ treePathVerts T hT z u :=
          (mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hw).1
        have hwP : w ∈ treePathVerts T hT u c.root := by
          have := treePathVerts_eq_union_of_mem hT hz
          rw [treePathVerts_symm hT u z] at this
          rw [this]
          exact Finset.mem_union_left _ hw_path
        have hwu : w ≠ u := ((mem_openPath_iff hT).mp hw).2.2
        have := hle_all w hwP hwu
        dsimp only at hwlt
        omega
    -- Step 1: `greedyLabel · (.node v cs)` is a valid 0-indexed vertex ranking on `S`.
    have hzr : IsZeroRanking T hT S (fun x ↦ greedyLabel x (.node v cs)) := by
      intro x hx y hy hxy heq
      dsimp only at heq ⊢
      rw [← hverts] at hx hy
      rcases SearchTree.mem_verts_node_iff.mp hx with rfl | ⟨c₁, hc₁, hx₁⟩
      · rcases SearchTree.mem_verts_node_iff.mp hy with rfl | ⟨c₂, hc₂, hy₂⟩
        · exact absurd rfl hxy
        · rw [hv_lbl, greedyLabel_eq_on_child hnd hc₂ hy₂] at heq
          by_contra hno
          push Not at hno
          have hy_vis : IsVisibleAt T hT c₂ (fun w ↦ greedyLabel w c₂) y := by
            apply hvis_of_le c₂ hc₂ y hy₂
            intro z hz hzy
            have hz_c2 : z ∈ c₂.verts :=
              treePathVerts_subset_of_isSubtreeSet hT (hcs c₂ hc₂).2.2.isSubtreeSet hy₂
                c₂.root_mem_verts hz
            have hzx : z ≠ x :=
              fun h ↦ hvnot (SearchTree.mem_vertsList_iff.mpr ⟨c₂, hc₂, h ▸ hz_c2⟩)
            have hzP : z ∈ openPath T hT x y := by
              rw [mem_openPath_iff hT, ← mem_treePathVerts_iff hT, treePathVerts_symm hT,
                treePathVerts_child_to_root hT hR hc₂ hy₂]
              exact ⟨Finset.mem_insert_of_mem hz, hzx, hzy⟩
            have hle := hno z hzP
            rwa [greedyLabel_eq_on_child hnd hc₂ hz_c2, greedyLabel_eq_on_child hnd hc₂ hy₂] at hle
          have hmem : r ∈ visLabels T hT c₂ (fun w ↦ greedyLabel w c₂) :=
            mem_visLabels_iff.mpr ⟨y, hy_vis, heq.symm⟩
          have htrue : u.testBit r = true := (hu_iff r).mpr ⟨c₂, hc₂, hmem⟩
          rw [hr_spec.2.1] at htrue
          exact Bool.false_ne_true htrue
      · rcases SearchTree.mem_verts_node_iff.mp hy with rfl | ⟨c₂, hc₂, hy₂⟩
        · rw [hv_lbl, greedyLabel_eq_on_child hnd hc₁ hx₁] at heq
          by_contra hno
          push Not at hno
          have hx_vis : IsVisibleAt T hT c₁ (fun w ↦ greedyLabel w c₁) x := by
            apply hvis_of_le c₁ hc₁ x hx₁
            intro z hz hzx
            have hz_c1 : z ∈ c₁.verts :=
              treePathVerts_subset_of_isSubtreeSet hT (hcs c₁ hc₁).2.2.isSubtreeSet hx₁
                c₁.root_mem_verts hz
            have hzy : z ≠ y :=
              fun h ↦ hvnot (SearchTree.mem_vertsList_iff.mpr ⟨c₁, hc₁, h ▸ hz_c1⟩)
            have hzP : z ∈ openPath T hT x y := by
              rw [mem_openPath_iff hT, ← mem_treePathVerts_iff hT,
                treePathVerts_child_to_root hT hR hc₁ hx₁]
              exact ⟨Finset.mem_insert_of_mem hz, hzx, hzy⟩
            have hle := hno z hzP
            rwa [greedyLabel_eq_on_child hnd hc₁ hz_c1, hv_lbl, ← heq] at hle
          have hmem : r ∈ visLabels T hT c₁ (fun w ↦ greedyLabel w c₁) :=
            mem_visLabels_iff.mpr ⟨x, hx_vis, heq⟩
          have htrue : u.testBit r = true := (hu_iff r).mpr ⟨c₁, hc₁, hmem⟩
          rw [hr_spec.2.1] at htrue
          exact Bool.false_ne_true htrue
        · by_cases hc12 : c₁ = c₂
          · subst hc12
            rw [greedyLabel_eq_on_child hnd hc₁ hx₁, greedyLabel_eq_on_child hnd hc₁ hy₂] at heq
            obtain ⟨z, hz, hlt⟩ := (hih c₁ hc₁).1 x hx₁ y hy₂ hxy heq
            have hz_c1 : z ∈ c₁.verts :=
              treePathVerts_subset_of_isSubtreeSet hT (hcs c₁ hc₁).2.2.isSubtreeSet hx₁ hy₂
                ((mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hz).1)
            refine ⟨z, hz, ?_⟩
            rw [greedyLabel_eq_on_child hnd hc₁ hz_c1, greedyLabel_eq_on_child hnd hc₁ hy₂]
            exact hlt
          · have ⟨hvO, hPeq⟩ := treePathVerts_between_children hT hR hc₁ hc₂ hc12 hx₁ hy₂
            rw [greedyLabel_eq_on_child hnd hc₁ hx₁, greedyLabel_eq_on_child hnd hc₂ hy₂] at heq
            have hdisj : Disjoint c₁.verts c₂.verts := by
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc₁
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc₂
              rcases lt_trichotomy i j with hlt | rfl | hgt
              · exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt
              · exact absurd rfl hc12
              · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hgt).symm
            by_contra hno
            push Not at hno
            have hvle : r ≤ greedyLabel y c₂ := by
              have := hno v hvO
              rwa [hv_lbl, greedyLabel_eq_on_child hnd hc₂ hy₂] at this
            have hvis1 : IsVisibleAt T hT c₁ (fun w ↦ greedyLabel w c₁) x := by
              apply hvis_of_le c₁ hc₁ x hx₁
              intro z hz hzx
              have hz_c1 : z ∈ c₁.verts :=
                treePathVerts_subset_of_isSubtreeSet hT (hcs c₁ hc₁).2.2.isSubtreeSet hx₁
                  c₁.root_mem_verts hz
              have hzy : z ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hz_c1 (h ▸ hy₂)
              have hzO : z ∈ openPath T hT x y := (mem_openPath_iff hT).mpr
                ⟨(mem_treePathVerts_iff hT).mp
                  (hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)), hzx, hzy⟩
              have hle := hno z hzO
              rwa [greedyLabel_eq_on_child hnd hc₁ hz_c1, greedyLabel_eq_on_child hnd hc₂ hy₂,
                ← heq] at hle
            have hvis2 : IsVisibleAt T hT c₂ (fun w ↦ greedyLabel w c₂) y := by
              apply hvis_of_le c₂ hc₂ y hy₂
              intro z hz hzy
              have hz_c2 : z ∈ c₂.verts :=
                treePathVerts_subset_of_isSubtreeSet hT (hcs c₂ hc₂).2.2.isSubtreeSet hy₂
                  c₂.root_mem_verts hz
              have hzx : z ≠ x := fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ hx₁) hz_c2
              have hzO : z ∈ openPath T hT x y := (mem_openPath_iff hT).mpr
                ⟨(mem_treePathVerts_iff hT).mp
                  (hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)), hzx, hzy⟩
              have hle := hno z hzO
              rwa [greedyLabel_eq_on_child hnd hc₂ hz_c2,
                greedyLabel_eq_on_child hnd hc₂ hy₂] at hle
            have hcol_true : col.testBit (greedyLabel y c₂) = true :=
              (hcol_iff _).mpr ⟨c₁, hc₁, c₂, hc₂, hc12,
                mem_visLabels_iff.mpr ⟨x, hvis1, heq⟩,
                mem_visLabels_iff.mpr ⟨y, hvis2, rfl⟩⟩
            have hlt := hr_spec.1 _ hcol_true
            omega
    -- Step 2: `greedyMask (.node v cs) = maskVal (visLabels ...)`.
    have hvis_child_eq : ∀ c ∈ cs,
        visLabels T hT c (fun x ↦ greedyLabel x (.node v cs)) =
        visLabels T hT c (fun x ↦ greedyLabel x c) := by
      intro c hc
      ext a
      simp only [mem_visLabels_iff, IsVisibleAt]
      constructor
      · rintro ⟨x, ⟨hx, hpath⟩, rfl⟩
        refine ⟨x, ⟨hx, fun z hz hzx ↦ ?_⟩, (greedyLabel_eq_on_child hnd hc hx).symm⟩
        have hz_c := treePathVerts_subset_of_isSubtreeSet hT (hcs c hc).2.2.isSubtreeSet hx
          c.root_mem_verts hz
        have := hpath z hz hzx
        rwa [greedyLabel_eq_on_child hnd hc hz_c, greedyLabel_eq_on_child hnd hc hx] at this
      · rintro ⟨x, ⟨hx, hpath⟩, rfl⟩
        refine ⟨x, ⟨hx, fun z hz hzx ↦ ?_⟩, greedyLabel_eq_on_child hnd hc hx⟩
        have hz_c := treePathVerts_subset_of_isSubtreeSet hT (hcs c hc).2.2.isSubtreeSet hx
          c.root_mem_verts hz
        rw [greedyLabel_eq_on_child hnd hc hz_c, greedyLabel_eq_on_child hnd hc hx]
        exact hpath z hz hzx
    have hvis_eq := (visLabels_node_spec hR hzr).2.2
    have hmask_eq : greedyMask (.node v cs) =
        maskVal (visLabels T hT (.node v cs) (fun x ↦ greedyLabel x (.node v cs))) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Bool.eq_iff_iff, maskVal_testBit_iff, hvis_eq, hv_lbl, greedyMask]
      dsimp only [u, col, r]
      rw [shiftMask_testBit]
      constructor
      · rintro (rfl | ⟨hri, hbi⟩)
        · exact Or.inl rfl
        · obtain ⟨c, hc, hi⟩ := (hu_iff i).mp hbi
          exact Or.inr ⟨hri, c, hc, (hvis_child_eq c hc).symm ▸ hi⟩
      · rintro (rfl | ⟨hri, c, hc, hi⟩)
        · exact Or.inl rfl
        · rw [hvis_child_eq c hc] at hi
          exact Or.inr ⟨hri, (hu_iff i).mpr ⟨c, hc, hi⟩⟩
    -- Step 3: Optimality via `schaeffer_step_le`!
    refine ⟨hzr, hmask_eq, ?_⟩
    intro f hf
    classical
    obtain ⟨hf_coll, hf_fresh, hf_vis⟩ := visLabels_node_spec hR hf
    have hL_set : visLabels T hT (.node v cs) (fun x ↦ greedyLabel x (.node v cs)) =
        insert r ((cs.toFinset.biUnion fun c ↦ visLabels T hT c (fun x ↦ greedyLabel x c)).filter
          (r < ·)) := by
      ext a
      rw [hvis_eq, hv_lbl]
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset]
      constructor
      · rintro (rfl | ⟨hra, c, hc, ha⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨c, hc, (hvis_child_eq c hc) ▸ ha⟩, hra⟩
      · rintro (rfl | ⟨⟨c, hc, ha⟩, hra⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hra, c, hc, (hvis_child_eq c hc).symm ▸ ha⟩
    have hL'_set : visLabels T hT (.node v cs) f =
        insert (f v) ((cs.toFinset.biUnion fun c ↦ visLabels T hT c f).filter (f v < ·)) := by
      ext a
      rw [hf_vis]
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_biUnion, List.mem_toFinset]
      tauto
    rw [hmask_eq, hL_set, hL'_set]
    apply schaeffer_step_le cs.toFinset (fun c ↦ visLabels T hT c (fun x ↦ greedyLabel x c))
      (fun c ↦ visLabels T hT c f) r (f v)
    · intro c hc
      rw [List.mem_toFinset] at hc
      have hsub : c.verts ⊆ S :=
        (subset_of_mem_compSets (hcs c hc).2.1).trans (Finset.erase_subset v S)
      have hfc : IsZeroRanking T hT c.verts f := fun x hx y hy hxy heq ↦
        hf x (hsub hx) y (hsub hy) hxy heq
      rw [← (hih c hc).2.1]
      exact (hih c hc).2.2 f hfc
    · intro c₁ hc₁ c₂ hc₂ hne a ha1 ha2
      rw [List.mem_toFinset] at hc₁ hc₂
      exact hr_spec.1 a ((hcol_iff a).mpr ⟨c₁, hc₁, c₂, hc₂, hne, ha1, ha2⟩)
    · intro c hc hr_in
      rw [List.mem_toFinset] at hc
      have htrue := (hu_iff r).mpr ⟨c, hc, hr_in⟩
      rw [hr_spec.2.1] at htrue
      exact Bool.false_ne_true htrue
    · intro c' hc'
      rcases hr_spec.2.2 c' hc' with ⟨a, hca, ha_col⟩ | ha_u
      · obtain ⟨c₁, hc₁, c₂, hc₂, hne, ha1, ha2⟩ := (hcol_iff a).mp ha_col
        exact Or.inl ⟨c₁, List.mem_toFinset.mpr hc₁, c₂, List.mem_toFinset.mpr hc₂, hne, a, hca,
          ha1, ha2⟩
      · obtain ⟨c₀, hc₀, ha0⟩ := (hu_iff c').mp ha_u
        exact Or.inr ⟨c₀, List.mem_toFinset.mpr hc₀, ha0⟩
    · intro c₁ hc₁ c₂ hc₂ hne a ha1 ha2
      rw [List.mem_toFinset] at hc₁ hc₂
      exact hf_coll c₁ hc₁ c₂ hc₂ hne a ha1 ha2
    · intro c hc
      rw [List.mem_toFinset] at hc
      exact hf_fresh c hc

/-- Maximum label bound: for any valid decision tree `D'` of `T[S]`, every greedy label satisfies
`greedyLabel x R + 1 ≤ D'.depth`; in particular `greedyLabel x R ≤ Nat.log 2 S.card`. -/
theorem greedyLabel_le_of_isDecisionTree [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {R : SearchTree V} (hR : IsSpanningRootedTree T S R)
    {D' : SearchTree V} (hD' : IsDecisionTree T S D') :
    ∀ x ∈ S, greedyLabel x R + 1 ≤ D'.depth := by
  have hS := hR.isSubtreeSet
  obtain ⟨hzr, hmask, hopt⟩ := greedyLabel_spec hT hR
  obtain ⟨hvr, hle_dep⟩ := isVertexRanking_nodeHeight hT hS hD'
  let f' : V → ℕ := fun v ↦ D'.nodeHeight v - 1
  have hf'_zr : IsZeroRanking T hT S f' := by
    intro u hu v hv huv heq
    have hu1 := (isVertexRanking_iff.mp hvr).1 u hu
    have hv1 := (isVertexRanking_iff.mp hvr).1 v hv
    have heq' : D'.nodeHeight u = D'.nodeHeight v := by simp only [f'] at heq; omega
    obtain ⟨z, hz, hlt⟩ := (isVertexRanking_iff.mp hvr).2 u hu v hv huv heq'
    exact ⟨z, hz, by simp only [f']; omega⟩
  have hmask_le : greedyMask R ≤ maskVal (visLabels T hT R f') := hopt f' hf'_zr
  have hmask_lt : maskVal (visLabels T hT R f') < 2 ^ D'.depth := by
    have hsub : visLabels T hT R f' ⊆ Finset.range D'.depth := by
      intro c hc
      obtain ⟨u, hu, rfl⟩ := mem_visLabels_iff.mp hc
      have huS : u ∈ S := (isSpanningRootedTree_iff.mp hR).1 ▸ hu.1
      have h1 := (isVertexRanking_iff.mp hvr).1 u huS
      have h2 := hle_dep u huS
      exact Finset.mem_range.mpr (by simp only [f']; omega)
    have hsum := Finset.sum_le_sum_of_subset (f := fun i ↦ 2 ^ i) hsub
    rw [sum_pow_two_range, ← maskVal_eq_sum] at hsum
    have : 1 ≤ 2 ^ D'.depth := Nat.one_le_two_pow
    omega
  -- Every vertex `x ∈ S` has label `≤` the maximum label in `S`, which is visible at `R.root`.
  obtain ⟨x_max, hx_max_S, hx_max⟩ :=
    Finset.exists_max_image S (fun x ↦ greedyLabel x R) hS.nonempty
  have hvis_max : IsVisibleAt T hT R (fun x ↦ greedyLabel x R) x_max := by
    refine ⟨(isSpanningRootedTree_iff.mp hR).1.symm ▸ hx_max_S, fun z hz hzx ↦ ?_⟩
    have hzS : z ∈ S := treePathVerts_subset_of_isSubtreeSet hT hS hx_max_S
      ((isSpanningRootedTree_iff.mp hR).1 ▸ R.root_mem_verts) hz
    have hle := hx_max z hzS
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · obtain ⟨w, hw, hwlt⟩ := hzr z hzS x_max hx_max_S hzx heq
      dsimp only at hwlt
      have hwS : w ∈ S := treePathVerts_subset_of_isSubtreeSet hT hS hzS hx_max_S
        ((mem_treePathVerts_iff hT).mpr ((mem_openPath_iff hT).mp hw).1)
      have := hx_max w hwS
      omega
  have hmem_vis : greedyLabel x_max R ∈ visLabels T hT R (fun x ↦ greedyLabel x R) :=
    mem_visLabels_iff.mpr ⟨x_max, hvis_max, rfl⟩
  have hpow_le : 2 ^ greedyLabel x_max R ≤ greedyMask R := by
    rw [hmask, maskVal_eq_sum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem_vis
  have hlt_pow : 2 ^ greedyLabel x_max R < 2 ^ D'.depth :=
    lt_of_le_of_lt (hpow_le.trans hmask_le) hmask_lt
  have hlt_dep : greedyLabel x_max R < D'.depth :=
    (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt_pow
  intro x hx
  have := hx_max x hx
  omega

/-- Every greedy label in `R` is at most `Nat.log 2 S.card`. -/
theorem greedyLabel_le_log [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} {R : SearchTree V} (hR : IsSpanningRootedTree T S R) :
    ∀ x ∈ S, greedyLabel x R ≤ Nat.log 2 S.card := by
  obtain ⟨D', hD', hdep⟩ := exists_decisionTree_depth_le_log hT hR.isSubtreeSet
  intro x hx
  have := greedyLabel_le_of_isDecisionTree hT hR hD' x hx
  omega

end GreedyLabelAndOptimality


end Papers.arxiv_2504_17887
