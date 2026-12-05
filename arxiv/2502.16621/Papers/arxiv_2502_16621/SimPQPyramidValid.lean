module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Matthias Pfretzschner, Peter
   Stumpf, "Segment Intersection Representations, Level Planarity and Constrained Ordering
   Problems", arXiv:2502.16621, https://arxiv.org/abs/2502.16621. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16621.SimPQPyramidDefs

import Mathlib.Tactic.Linarith

/-!
# Pyramid Structural Invariants, 2-Fixedness, and P-Node Child Construction Spec

This module establishes the structural invariants of the normalization pyramid and the exact
specification and time bound of `buildPNodeChildM` (`SimPQPyramidDefs.lean`):

* `NodeBasicValid`, `ChildHit`, `HitsTwoChildren`, and `PyramidPartialValid`: structural
  invariants of the normalization pyramid through diagonal `maxD`.
* `two_fixed_left` and `two_fixed_right`: at every degree-`≥ 3` P-node `μ` of every pyramid node,
  at most one left child and at most one right child hits `≥ 2` children of `μ`.
* `buildPNodeChildM_time_le` and `buildPNodeChildM_ret_spec`: uniform time bound and full
  correctness, normalized-arc, completeness, and conflict specifications for `buildPNodeChildM`.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Basic Cell Predicates and Two-List Equality -/

/-- Access cell `(l, r)` in a flattened `k × k` cell array. -/
def cellAt (k : ℕ) (cells : Array (List PyramidNode)) (l r : ℕ) : List PyramidNode :=
  (cells[l * k + r]?).getD []

/-- Unfolding equation for `cellAt`. -/
theorem cellAt_eq (k : ℕ) (cells : Array (List PyramidNode)) (l r : ℕ) :
    cellAt k cells l r = (cells[l * k + r]?).getD [] := by rfl

/-- `Pyramid.cell` equals `cellAt`. -/
theorem Pyramid.cell_eq_cellAt (pyr : Pyramid) (l r : ℕ) :
    pyr.cell l r = cellAt pyr.numSinks pyr.cells l r := by
  rw [Pyramid.cell_eq, cellAt_eq]

/-- Basic validity of a `PyramidNode`: canonical, non-null, leaves permute `List.range numLeaves`.
-/
def NodeBasicValid (N : PyramidNode) : Prop :=
  N.tree.IsCanonical ∧ N.tree ≠ .null ∧ N.tree.leavesList.Perm (List.range N.numLeaves)

/-- Characterization of `NodeBasicValid`. -/
theorem nodeBasicValid_iff (N : PyramidNode) :
    NodeBasicValid N ↔
      N.tree.IsCanonical ∧ N.tree ≠ .null ∧ N.tree.leavesList.Perm (List.range N.numLeaves) :=
  Iff.rfl

/-- Candidate `U` (under leaf map `uMap`) hits child `ci` of `μ`. -/
def ChildHit (μ : PQTree ℕ) (U : PyramidNode) (uMap : Array ℕ) (ci : ℕ) : Prop :=
  ∃ (hci : ci < μ.children.length) (y : ℕ),
    y < U.numLeaves ∧ uMap.getD y 0 ∈ (μ.children[ci]'hci).leavesList

/-- Characterization of `ChildHit`. -/
theorem childHit_iff (μ : PQTree ℕ) (U : PyramidNode) (uMap : Array ℕ) (ci : ℕ) :
    ChildHit μ U uMap ci ↔
      ∃ (hci : ci < μ.children.length) (y : ℕ),
        y < U.numLeaves ∧ uMap.getD y 0 ∈ (μ.children[ci]'hci).leavesList := Iff.rfl

/-- Candidate `U` (under leaf map `uMap`) hits at least two distinct children of `μ`. -/
def HitsTwoChildren (μ : PQTree ℕ) (U : PyramidNode) (uMap : Array ℕ) : Prop :=
  ∃ c₁ c₂, c₁ ≠ c₂ ∧ ChildHit μ U uMap c₁ ∧ ChildHit μ U uMap c₂

/-- Characterization of `HitsTwoChildren`. -/
theorem hitsTwoChildren_iff (μ : PQTree ℕ) (U : PyramidNode) (uMap : Array ℕ) :
    HitsTwoChildren μ U uMap ↔
      ∃ c₁ c₂, c₁ ≠ c₂ ∧ ChildHit μ U uMap c₁ ∧ ChildHit μ U uMap c₂ :=
  Iff.rfl

/-- Helper: two duplicate-free permutations with identical `Precedes` relation are equal. -/
theorem eq_of_perm_of_precedes_iff {α : Type*} {l₁ l₂ : List α}
    (hnd₁ : l₁.Nodup) (hp : l₁.Perm l₂)
    (hprec : ∀ x ∈ l₁, ∀ y ∈ l₁, Precedes l₁ x y ↔ Precedes l₂ x y) :
    l₁ = l₂ := by
  have hnd₂ : l₂.Nodup := hp.nodup_iff.mp hnd₁
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq.symm.symm
  | cons a rest ih =>
    cases l₂ with
    | nil => exact absurd hp.symm.nil_eq (Ne.symm (List.cons_ne_nil a rest))
    | cons b rest₂ =>
      rw [List.nodup_cons] at hnd₁ hnd₂
      have hab : a = b := by
        by_contra hne
        have hb_mem : b ∈ a :: rest := hp.symm.subset List.mem_cons_self
        have ha_mem : a ∈ b :: rest₂ := hp.subset List.mem_cons_self
        have hb_rest : b ∈ rest := (List.mem_cons.mp hb_mem).resolve_left (Ne.symm hne)
        have ha_rest₂ : a ∈ rest₂ := (List.mem_cons.mp ha_mem).resolve_left hne
        obtain ⟨d₁, d₂, hr⟩ := List.append_of_mem hb_rest
        have h1 : Precedes (a :: rest) a b :=
          precedes_iff.mpr ⟨[], d₁, d₂, by rw [List.nil_append, List.cons_append, hr]⟩
        obtain ⟨e₁, e₂, hr₂⟩ := List.append_of_mem ha_rest₂
        have h2 : Precedes (b :: rest₂) b a :=
          precedes_iff.mpr ⟨[], e₁, e₂, by rw [List.nil_append, List.cons_append, hr₂]⟩
        exact ((hprec a List.mem_cons_self b hb_mem).mp h1).not_symm
          (List.nodup_cons.mpr hnd₂) h2
      subst hab
      congr 1
      refine ih hnd₁.2 ((List.perm_cons a).mp hp) (fun x hx y hy ↦ ?_) hnd₂.2
      have hxa : x ≠ a := fun h ↦ hnd₁.1 (h ▸ hx)
      have h1 : Precedes (a :: rest) x y ↔ Precedes rest x y := by
        constructor
        · intro h; rw [precedes_iff] at h; obtain ⟨c₁, c₂, c₃, heq⟩ := h
          cases c₁ with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            exact absurd heq.1.symm hxa
          | cons _ c₁' =>
            simp only [List.cons_append, List.cons.injEq] at heq
            exact precedes_iff.mpr ⟨c₁', c₂, c₃, heq.2⟩
        · intro h; rw [precedes_iff] at h; obtain ⟨c₁, c₂, c₃, rfl⟩ := h
          exact precedes_iff.mpr ⟨a :: c₁, c₂, c₃, rfl⟩
      have h2 : Precedes (a :: rest₂) x y ↔ Precedes rest₂ x y := by
        constructor
        · intro h; rw [precedes_iff] at h; obtain ⟨c₁, c₂, c₃, heq⟩ := h
          cases c₁ with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
            exact absurd heq.1.symm hxa
          | cons _ c₁' =>
            simp only [List.cons_append, List.cons.injEq] at heq
            exact precedes_iff.mpr ⟨c₁', c₂, c₃, heq.2⟩
        · intro h; rw [precedes_iff] at h; obtain ⟨c₁, c₂, c₃, rfl⟩ := h
          exact precedes_iff.mpr ⟨a :: c₁, c₂, c₃, rfl⟩
      exact h1.symm.trans
        ((hprec x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)).trans h2)

/-- Helper: `optAt (childIndexArrayM n μ).ret a = some ci` characterizes membership in
`μ.children[ci].leavesList` for canonical `mid` and `μ.IsSubtreeOf mid.tree`. -/
theorem childIndexArrayM_some_iff {mid : PyramidNode} (hmid : NodeBasicValid mid)
    {μ : PQTree ℕ} (hμ_sub : μ.IsSubtreeOf mid.tree) (a : ℕ) (ha : a < mid.numLeaves)
    (ci : ℕ) :
    optAt (childIndexArrayM mid.numLeaves μ).ret a = some ci ↔
      ∃ hci : ci < μ.children.length, a ∈ (μ.children[ci]'hci).leavesList := by
  have hnd_mid : mid.tree.leavesList.Nodup := ((PQTree.isCanonical_iff _).mp hmid.1).1
  have hnd_μ : μ.leavesList.Nodup := hμ_sub.nodup hnd_mid
  obtain ⟨_, hsome, hnone, _⟩ := childIndexArrayM_spec mid.numLeaves μ hnd_μ
  constructor
  · intro h
    by_cases hex : ∃ c ∈ μ.children, a ∈ c.leavesList
    · obtain ⟨c, hc, hac⟩ := hex
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      have hEq := hsome a ha k hk hac
      rw [h] at hEq
      cases hEq
      exact ⟨hk, hac⟩
    · have hnot : ∀ c ∈ μ.children, a ∉ c.leavesList :=
        fun c hc hac ↦ hex ⟨c, hc, hac⟩
      rw [hnone a ha hnot] at h
      cases h
  · rintro ⟨hci, hac⟩
    exact hsome a ha ci hci hac

/-- Helper: any `some ci` entry in `(childIndexArrayM mid.numLeaves μ).ret` satisfies
`ci < μ.children.length`. -/
theorem childIndexArrayM_lt {mid : PyramidNode} (hmid : NodeBasicValid mid)
    {μ : PQTree ℕ} (hμ_sub : μ.IsSubtreeOf mid.tree) (a ci : ℕ)
    (h : optAt (childIndexArrayM mid.numLeaves μ).ret a = some ci) : ci < μ.children.length := by
  have hnd_mid : mid.tree.leavesList.Nodup := ((PQTree.isCanonical_iff _).mp hmid.1).1
  have hnd_μ : μ.leavesList.Nodup := hμ_sub.nodup hnd_mid
  obtain ⟨hsz, _, _, _⟩ := childIndexArrayM_spec mid.numLeaves μ hnd_μ
  by_cases ha : a < mid.numLeaves
  · exact ((childIndexArrayM_some_iff hmid hμ_sub a ha ci).mp h).1
  · rw [optAt_eq] at h
    have hnone : (childIndexArrayM mid.numLeaves μ).ret[a]? = Option.none :=
      Array.getElem?_eq_none (by omega)
    rw [hnone] at h
    cases h

/-- Helper: `HitsTwoChildren` iff a filter over `List.range μ.children.length` has length `≥ 2`.
-/
theorem hitsTwoChildren_iff_filter_ge_two {mid U : PyramidNode} {uMap : Array ℕ}
    (hmid : NodeBasicValid mid) {μ : PQTree ℕ} (hμ_sub : μ.IsSubtreeOf mid.tree)
    (hmap_lt : ∀ y, y < U.numLeaves → uMap.getD y 0 < mid.numLeaves) :
    HitsTwoChildren μ U uMap ↔
      2 ≤ ((List.range μ.children.length).filter fun ci ↦
        decide (∃ y, y < U.numLeaves ∧
          optAt (childIndexArrayM mid.numLeaves μ).ret (uMap.getD y 0) = some ci)).length := by
  set childIdx := (childIndexArrayM mid.numLeaves μ).ret
  set flt := (List.range μ.children.length).filter fun ci ↦
    decide (∃ y, y < U.numLeaves ∧ optAt childIdx (uMap.getD y 0) = some ci)
  have hmem_flt : ∀ ci, ci ∈ flt ↔ ChildHit μ U uMap ci := fun ci ↦ by
    simp only [flt, List.mem_filter, List.mem_range, decide_eq_true_eq, childHit_iff]
    constructor
    · rintro ⟨hci, y, hy, hopt⟩
      exact ⟨hci, y, hy,
        ((childIndexArrayM_some_iff hmid hμ_sub _ (hmap_lt y hy) ci).mp hopt).2⟩
    · rintro ⟨hci, y, hy, hmem⟩
      exact ⟨hci, y, hy,
        (childIndexArrayM_some_iff hmid hμ_sub _ (hmap_lt y hy) ci).mpr ⟨hci, hmem⟩⟩
  rw [hitsTwoChildren_iff]
  constructor
  · rintro ⟨c₁, c₂, hne, h1, h2⟩
    have hm1 : c₁ ∈ flt := (hmem_flt c₁).mpr h1
    have hm2 : c₂ ∈ flt := (hmem_flt c₂).mpr h2
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hm1
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hm2
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
    omega
  · intro hlen
    have hnd : flt.Nodup := List.nodup_range.filter _
    have hne : flt[0]'(by omega) ≠ flt[1]'(by omega) := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    exact ⟨flt[0]'(by omega), flt[1]'(by omega), hne,
      (hmem_flt _).mp (List.getElem_mem (by omega)),
      (hmem_flt _).mp (List.getElem_mem (by omega))⟩

/-! ### Structural Pyramid Invariant (`PyramidPartialValid`) and 2-Fixedness -/

/-- Full structural invariant for a partial normalization pyramid built through diagonal `maxD`
for a nonempty alternating-path `SimPQInstance` (`k ≥ 1`, `2 * k - 1 = S.numNodes`). -/
structure PyramidPartialValid (S : SimPQInstance) (k : ℕ) (hk : 2 * k - 1 = S.numNodes)
    (maxD : ℕ) (cells : Array (List PyramidNode)) : Prop where
  /-- `0 < k`. -/
  k_pos : 0 < k
  /-- Arc count matches alternating-path format. -/
  arcs_len : S.arcs.length = 2 * (k - 1)
  /-- Arc endpoints match alternating-path format. -/
  arcs_endpoints : ∀ j, j + 1 < k →
    ∀ (h1 : 2 * j < S.arcs.length) (h2 : 2 * j + 1 < S.arcs.length),
      (S.arcs[2 * j]'h1).src.1 = k + j ∧ (S.arcs[2 * j]'h1).tgt.1 = j ∧
      (S.arcs[2 * j + 1]'h2).src.1 = k + j ∧ (S.arcs[2 * j + 1]'h2).tgt.1 = j + 1
  /-- Cell array has size `k * k`. -/
  cells_size : cells.size = k * k
  /-- All trees of `S` are non-null. -/
  all_nonnull : ∀ u : Fin S.numNodes, S.tree u ≠ .null
  /-- Every node in every built cell satisfies `NodeBasicValid`. -/
  basic : ∀ l r, l ≤ r → r < k → r - l ≤ maxD →
    ∀ N ∈ cellAt k cells l r, NodeBasicValid N
  /-- Diagonal `d = 0`: singleton canonicalized sink tree `S.tree l`. -/
  level0 : ∀ l (hl : l < k), ∃ N, cellAt k cells l l = [N] ∧
    N.numLeaves = S.leafBound ⟨l, by omega⟩ ∧
    N.tree = (S.tree ⟨l, by omega⟩).canonicalize.map Fin.val
  /-- Diagonal `d = 1`: singleton normalized intersection of `T_l`, `T_{l+1}`, and `U_l`. -/
  level1 : ∀ l (hl : l + 1 < k), 1 ≤ maxD →
    ∃ N, cellAt k cells l (l + 1) = [N] ∧
      N.numLeaves = S.leafBound ⟨k + l, by omega⟩ ∧
      N.leftParentIdx = 0 ∧ N.rightParentIdx = 0 ∧
      N.leftMap.size = N.numLeaves ∧ N.rightMap.size = N.numLeaves ∧
      (∀ (x : Fin (S.leafBound ⟨k + l, by omega⟩))
          (h1 : 2 * l < S.arcs.length) (h2 : 2 * l + 1 < S.arcs.length)
          (hs1 : (S.arcs[2 * l]'h1).src = ⟨k + l, by omega⟩)
          (hs2 : (S.arcs[2 * l + 1]'h2).src = ⟨k + l, by omega⟩),
        N.leftMap.getD x.1 0 = ((S.arcs[2 * l]'h1).leafMap (hs1.symm ▸ x)).1 ∧
        N.rightMap.getD x.1 0 = ((S.arcs[2 * l + 1]'h2).leafMap (hs2.symm ▸ x)).1) ∧
      (∀ nodeL ∈ cellAt k cells l l,
        NormalizedArc (fun i ↦ N.leftMap.getD i 0) N.tree nodeL.tree ∧
        ∀ x, x < N.numLeaves → N.leftMap.getD x 0 < nodeL.numLeaves) ∧
      (∀ nodeR ∈ cellAt k cells (l + 1) (l + 1),
        NormalizedArc (fun i ↦ N.rightMap.getD i 0) N.tree nodeR.tree ∧
        ∀ x, x < N.numLeaves → N.rightMap.getD x 0 < nodeR.numLeaves) ∧
      (∀ l₀ : List (Fin (S.leafBound ⟨k + l, by omega⟩)),
        N.tree.Represents (l₀.map Fin.val) → (S.tree ⟨k + l, by omega⟩).Represents l₀)
  /-- Diagonals `d ≥ 2`: origin metadata, normalized parent arcs, and child-index coupling. -/
  level2_node : ∀ l r, l + 2 ≤ r → r < k → r - l ≤ maxD →
    ∀ W ∈ cellAt k cells l r,
      2 ≤ W.numLeaves ∧
      ∃ (hm : W.originMidIdx < (cellAt k cells (l + 1) (r - 1)).length)
        (hlp : W.leftParentIdx < (cellAt k cells l (r - 1)).length)
        (hrp : W.rightParentIdx < (cellAt k cells (l + 1) r).length),
        let M := (cellAt k cells (l + 1) (r - 1))[W.originMidIdx]'hm
        let UL := (cellAt k cells l (r - 1))[W.leftParentIdx]'hlp
        let UR := (cellAt k cells (l + 1) r)[W.rightParentIdx]'hrp
        W.originPNode ∈ M.tree.pNodes3 ∧
        UL.rightParentIdx = W.originMidIdx ∧
        UR.leftParentIdx = W.originMidIdx ∧
        W.leftMap.size = W.numLeaves ∧
        W.rightMap.size = W.numLeaves ∧
        W.midChildIdx.size = W.numLeaves ∧
        NormalizedArc (fun i ↦ W.leftMap.getD i 0) W.tree UL.tree ∧
        NormalizedArc (fun i ↦ W.rightMap.getD i 0) W.tree UR.tree ∧
        (∀ idx, idx < W.numLeaves →
          W.leftMap.getD idx 0 < UL.numLeaves ∧
          W.rightMap.getD idx 0 < UR.numLeaves ∧
          ∃ hc : W.midChildIdx.getD idx 0 < W.originPNode.children.length,
            UL.rightMap.getD (W.leftMap.getD idx 0) 0 ∈
              (W.originPNode.children[W.midChildIdx.getD idx 0]'hc).leavesList ∧
            UR.leftMap.getD (W.rightMap.getD idx 0) 0 ∈
              (W.originPNode.children[W.midChildIdx.getD idx 0]'hc).leavesList) ∧
        (∀ a b, a < W.numLeaves → b < W.numLeaves → a < b →
          W.midChildIdx.getD a 0 < W.midChildIdx.getD b 0)
  /-- Diagonals `d ≥ 2`: distinct nodes in the same cell have distinct
  `(originMidIdx, originPNode)`. -/
  level2_uniq : ∀ l r, l + 2 ≤ r → r < k → r - l ≤ maxD →
    ∀ (i j : ℕ) (hi : i < (cellAt k cells l r).length) (hj : j < (cellAt k cells l r).length),
      ((cellAt k cells l r)[i]'hi).originMidIdx = ((cellAt k cells l r)[j]'hj).originMidIdx →
      ((cellAt k cells l r)[i]'hi).originPNode = ((cellAt k cells l r)[j]'hj).originPNode →
      i = j
  /-- Diagonals `d ≥ 2`: completeness for every shared degree-`≥ 3` P-node. -/
  level2_complete : ∀ l r, l + 2 ≤ r → r < k → r - l ≤ maxD →
    ∀ (midIdx : ℕ) (hm : midIdx < (cellAt k cells (l + 1) (r - 1)).length),
      let M := (cellAt k cells (l + 1) (r - 1))[midIdx]'hm
      ∀ μ ∈ M.tree.pNodes3,
        ∀ (lIdx : ℕ) (hlp : lIdx < (cellAt k cells l (r - 1)).length)
          (rIdx : ℕ) (hrp : rIdx < (cellAt k cells (l + 1) r).length),
          let UL := (cellAt k cells l (r - 1))[lIdx]'hlp
          let UR := (cellAt k cells (l + 1) r)[rIdx]'hrp
          UL.rightParentIdx = midIdx → UR.leftParentIdx = midIdx →
          HitsTwoChildren μ UL UL.rightMap → HitsTwoChildren μ UR UR.leftMap →
          (∃ c₁ c₂, c₁ ≠ c₂ ∧
            ChildHit μ UL UL.rightMap c₁ ∧ ChildHit μ UR UR.leftMap c₁ ∧
            ChildHit μ UL UL.rightMap c₂ ∧ ChildHit μ UR UR.leftMap c₂) →
          ∃ W ∈ cellAt k cells l r,
            W.originMidIdx = midIdx ∧ W.originPNode = μ ∧
            W.leftParentIdx = lIdx ∧ W.rightParentIdx = rIdx ∧
            ∀ c, ChildHit μ UL UL.rightMap c → ChildHit μ UR UR.leftMap c →
              ∃ idx, idx < W.numLeaves ∧ W.midChildIdx.getD idx 0 = c

/-- Helper: every node at level `d ≥ 1` has `leftParent` and `rightParent` arcs normalized. -/
theorem PyramidPartialValid.parent_arcs {S : SimPQInstance} {k : ℕ} {hk : 2 * k - 1 = S.numNodes}
    {maxD : ℕ} {cells : Array (List PyramidNode)}
    (hv : PyramidPartialValid S k hk maxD cells)
    {l r : ℕ} (hlr : l < r) (hrk : r < k) (hd : r - l ≤ maxD)
    {W : PyramidNode} (hW : W ∈ cellAt k cells l r) :
    ∃ (hlp : W.leftParentIdx < (cellAt k cells l (r - 1)).length)
      (hrp : W.rightParentIdx < (cellAt k cells (l + 1) r).length),
      let UL := (cellAt k cells l (r - 1))[W.leftParentIdx]'hlp
      let UR := (cellAt k cells (l + 1) r)[W.rightParentIdx]'hrp
      W.leftMap.size = W.numLeaves ∧ W.rightMap.size = W.numLeaves ∧
      NormalizedArc (fun i ↦ W.leftMap.getD i 0) W.tree UL.tree ∧
      NormalizedArc (fun i ↦ W.rightMap.getD i 0) W.tree UR.tree ∧
      (∀ x, x < W.numLeaves → W.leftMap.getD x 0 < UL.numLeaves) ∧
      (∀ x, x < W.numLeaves → W.rightMap.getD x 0 < UR.numLeaves) := by
  by_cases hd1 : r = l + 1
  · subst hd1
    obtain ⟨N, hcell, _, hlp0, hrp0, hszL, hszR, _, hL, hR, _⟩ := hv.level1 l hrk (by omega)
    rw [hcell, List.mem_singleton] at hW
    subst hW
    obtain ⟨nodeL, hcellL, _, _⟩ := hv.level0 l (by omega)
    obtain ⟨nodeR, hcellR, _, _⟩ := hv.level0 (l + 1) hrk
    have hsub : l + 1 - 1 = l := by omega
    have hlp : W.leftParentIdx < (cellAt k cells l (l + 1 - 1)).length := by
      rw [hsub, hcellL, hlp0]; simp
    have hrp : W.rightParentIdx < (cellAt k cells (l + 1) (l + 1)).length := by
      rw [hcellR, hrp0]; simp
    refine ⟨hlp, hrp, hszL, hszR, ?_, ?_, ?_, ?_⟩
    · have hmemL : (cellAt k cells l (l + 1 - 1))[W.leftParentIdx]'hlp ∈ cellAt k cells l l := by
        simp [hsub]
      exact (hL _ hmemL).1
    · have hmemR : (cellAt k cells (l + 1) (l + 1))[W.rightParentIdx]'hrp ∈
          cellAt k cells (l + 1) (l + 1) := List.getElem_mem hrp
      exact (hR _ hmemR).1
    · have hmemL : (cellAt k cells l (l + 1 - 1))[W.leftParentIdx]'hlp ∈ cellAt k cells l l := by
        simp [hsub]
      exact (hL _ hmemL).2
    · have hmemR : (cellAt k cells (l + 1) (l + 1))[W.rightParentIdx]'hrp ∈
          cellAt k cells (l + 1) (l + 1) := List.getElem_mem hrp
      exact (hR _ hmemR).2
  · obtain ⟨_, hm, hlp, hrp, _, _, _, hszL, hszR, _, harcL, harcR, hidx, _⟩ :=
      hv.level2_node l r (by omega) hrk hd W hW
    exact ⟨hlp, hrp, hszL, hszR, harcL, harcR,
      fun x hx ↦ (hidx x hx).1, fun x hx ↦ (hidx x hx).2.1⟩

/-- **2-Fixedness (Left Children)**: At any degree-`≥ 3` P-node `μ` of any pyramid node `M` in
cell `(l, r)`, at most one left child `U ∈ cell[l - 1, r]` (with `U.rightParentIdx = midIdx`)
hits `≥ 2` children of `μ`. -/
theorem PyramidPartialValid.two_fixed_left {S : SimPQInstance} {k : ℕ}
    {hk : 2 * k - 1 = S.numNodes} {maxD : ℕ} {cells : Array (List PyramidNode)}
    (hv : PyramidPartialValid S k hk maxD cells)
    {l r : ℕ} (hl1 : 1 ≤ l) (hlr : l ≤ r) (hrk : r < k) (hd : r - (l - 1) ≤ maxD)
    {midIdx : ℕ} (hm : midIdx < (cellAt k cells l r).length)
    {μ : PQTree ℕ} (hμ : μ ∈ ((cellAt k cells l r)[midIdx]'hm).tree.pNodes3)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < (cellAt k cells (l - 1) r).length)
    (hi₂ : i₂ < (cellAt k cells (l - 1) r).length)
    (hp₁ : ((cellAt k cells (l - 1) r)[i₁]'hi₁).rightParentIdx = midIdx)
    (hp₂ : ((cellAt k cells (l - 1) r)[i₂]'hi₂).rightParentIdx = midIdx)
    (hh₁ : HitsTwoChildren μ ((cellAt k cells (l - 1) r)[i₁]'hi₁)
      ((cellAt k cells (l - 1) r)[i₁]'hi₁).rightMap)
    (hh₂ : HitsTwoChildren μ ((cellAt k cells (l - 1) r)[i₂]'hi₂)
      ((cellAt k cells (l - 1) r)[i₂]'hi₂).rightMap) : i₁ = i₂ := by
  by_cases heq : l = r
  · subst heq
    obtain ⟨N, hcell, _⟩ := hv.level1 (l - 1) (by omega) (by omega)
    have hcell' : cellAt k cells (l - 1) l = [N] := by
      have h1 : l - 1 + 1 = l := by omega
      rwa [h1] at hcell
    have hlen : (cellAt k cells (l - 1) l).length = 1 := by rw [hcell']; simp
    omega
  · have hge2 : (l - 1) + 2 ≤ r := by omega
    set M := (cellAt k cells l r)[midIdx]'hm
    set U₁ := (cellAt k cells (l - 1) r)[i₁]'hi₁
    set U₂ := (cellAt k cells (l - 1) r)[i₂]'hi₂
    obtain ⟨_, hm₁, _, hrp₁, hμ₁, _, hMlp₁, _, _, _, _, _, hidx₁, hstr₁⟩ :=
      hv.level2_node (l - 1) r hge2 hrk hd U₁ (List.getElem_mem hi₁)
    obtain ⟨_, hm₂, _, hrp₂, hμ₂, _, hMlp₂, _, _, _, _, _, hidx₂, hstr₂⟩ :=
      hv.level2_node (l - 1) r hge2 hrk hd U₂ (List.getElem_mem hi₂)
    have hl1_eq : l - 1 + 1 = l := by omega
    have hM_eq₁ : (cellAt k cells (l - 1 + 1) r)[U₁.rightParentIdx]'hrp₁ = M := by
      simp only [hl1_eq, hp₁]; rfl
    have hM_eq₂ : (cellAt k cells (l - 1 + 1) r)[U₂.rightParentIdx]'hrp₂ = M := by
      simp only [hl1_eq, hp₂]; rfl
    have horig_eq : U₁.originMidIdx = U₂.originMidIdx := by
      have h1 : M.leftParentIdx = U₁.originMidIdx := hM_eq₁ ▸ hMlp₁
      have h2 : M.leftParentIdx = U₂.originMidIdx := hM_eq₂ ▸ hMlp₂
      exact h1.symm.trans h2
    obtain ⟨hMlp, _, _, _, harcM, _, _, _⟩ :=
      hv.parent_arcs (by omega : l < r) hrk (by omega) (List.getElem_mem hm)
    set P := (cellAt k cells l (r - 1))[M.leftParentIdx]'hMlp
    have hP_eq₁ : (cellAt k cells (l - 1 + 1) (r - 1))[U₁.originMidIdx]'hm₁ = P := by
      have h1 : M.leftParentIdx = U₁.originMidIdx := hM_eq₁ ▸ hMlp₁
      simp only [hl1_eq, ← h1]; rfl
    have hP_eq₂ : (cellAt k cells (l - 1 + 1) (r - 1))[U₂.originMidIdx]'hm₂ = P := by
      have h2 : M.leftParentIdx = U₂.originMidIdx := hM_eq₂ ▸ hMlp₂
      simp only [hl1_eq, ← h2]; rfl
    have hν₁_sub : U₁.originPNode.IsSubtreeOf P.tree :=
      ((PQTree.mem_pNodes3_iff P.tree U₁.originPNode).mp (hP_eq₁ ▸ hμ₁)).1
    have hν₂_sub : U₂.originPNode.IsSubtreeOf P.tree :=
      ((PQTree.mem_pNodes3_iff P.tree U₂.originPNode).mp (hP_eq₂ ▸ hμ₂)).1
    have hPnd : P.tree.leavesList.Nodup :=
      ((PQTree.isCanonical_iff _).mp
        (hv.basic l (r - 1) (by omega) (by omega) (by omega) P (List.getElem_mem hMlp)).1).1
    obtain ⟨hμ_sub, hμ_p3⟩ := (PQTree.mem_pNodes3_iff M.tree μ).mp hμ
    rw [PQTree.isPNode3_iff] at hμ_p3
    obtain ⟨vs, rfl, _⟩ := hμ_p3
    obtain ⟨c₁, c₂, hcne1, ⟨hc₁, x₁, hx₁lt, hx₁mem⟩, ⟨hc₂, y₁, hy₁lt, hy₁mem⟩⟩ :=
      hh₁
    obtain ⟨d₁, d₂, hdne2, ⟨hd₁, x₂, hx₂lt, hx₂mem⟩, ⟨hd₂, y₂, hy₂lt, hy₂mem⟩⟩ :=
      hh₂
    simp only [PQTree.children_pNode] at hc₁ hc₂ hd₁ hd₂ hx₁mem hy₁mem hx₂mem hy₂mem
    have hx₁_ne_y₁ : x₁ ≠ y₁ := fun heq ↦ by
      subst heq
      have hMnd : M.tree.leavesList.Nodup :=
        ((PQTree.isCanonical_iff _).mp
          (hv.basic l r hlr hrk (by omega) M (List.getElem_mem hm)).1).1
      have hvs_nd : (vs.flatMap PQTree.leavesList).Nodup := by
        simpa [PQTree.leavesList_pNode] using hμ_sub.nodup hMnd
      exact disjoint_getElem_leavesList hvs_nd hc₁ hc₂ hcne1 hx₁mem hy₁mem
    have hx₂_ne_y₂ : x₂ ≠ y₂ := fun heq ↦ by
      subst heq
      have hMnd : M.tree.leavesList.Nodup :=
        ((PQTree.isCanonical_iff _).mp
          (hv.basic l r hlr hrk (by omega) M (List.getElem_mem hm)).1).1
      have hvs_nd : (vs.flatMap PQTree.leavesList).Nodup := by
        simpa [PQTree.leavesList_pNode] using hμ_sub.nodup hMnd
      exact disjoint_getElem_leavesList hvs_nd hd₁ hd₂ hdne2 hx₂mem hy₂mem
    obtain ⟨_, _, hkx₁, _, hgx₁⟩ := hidx₁ x₁ hx₁lt
    obtain ⟨_, _, hky₁, _, hgy₁⟩ := hidx₁ y₁ hy₁lt
    obtain ⟨_, _, hkx₂, _, hgx₂⟩ := hidx₂ x₂ hx₂lt
    obtain ⟨_, _, hky₂, _, hgy₂⟩ := hidx₂ y₂ hy₂lt
    rw [hM_eq₁] at hgx₁ hgy₁
    rw [hM_eq₂] at hgx₂ hgy₂
    have hmc1_ne : U₁.midChildIdx.getD x₁ 0 ≠ U₁.midChildIdx.getD y₁ 0 := by
      rcases lt_or_gt_of_ne hx₁_ne_y₁ with hlt | hgt
      · exact Nat.ne_of_lt (hstr₁ x₁ y₁ hx₁lt hy₁lt hlt)
      · exact Nat.ne_of_gt (hstr₁ y₁ x₁ hy₁lt hx₁lt hgt)
    have hmc2_ne : U₂.midChildIdx.getD x₂ 0 ≠ U₂.midChildIdx.getD y₂ 0 := by
      rcases lt_or_gt_of_ne hx₂_ne_y₂ with hlt | hgt
      · exact Nat.ne_of_lt (hstr₂ x₂ y₂ hx₂lt hy₂lt hlt)
      · exact Nat.ne_of_gt (hstr₂ y₂ x₂ hy₂lt hx₂lt hgt)
    have hmem_of_ch : ∀ {ν : PQTree ℕ} {k' : ℕ} (hk' : k' < ν.children.length) {z : ℕ},
        z ∈ (ν.children[k']'hk').leavesList → z ∈ ν.leavesList :=
      fun {ν} {k'} hk' {z} hz ↦ by
      cases ν with
      | null | empty | leaf _ => simp at hk'
      | pNode cs =>
        simp only [PQTree.children_pNode] at hk' hz
        rw [PQTree.leavesList_pNode, List.mem_flatMap]; exact ⟨_, List.getElem_mem hk', hz⟩
      | qNode cs =>
        simp only [PQTree.children_qNode] at hk' hz
        rw [PQTree.leavesList_qNode, List.mem_flatMap]; exact ⟨_, List.getElem_mem hk', hz⟩
    have hsep_of_ch : ∀ {ν : PQTree ℕ} (hν_nd : ν.leavesList.Nodup) {k₁ k₂ : ℕ}
        (hk₁ : k₁ < ν.children.length) (hk₂ : k₂ < ν.children.length), k₁ ≠ k₂ →
        ∀ {z₁ z₂ : ℕ}, z₁ ∈ (ν.children[k₁]'hk₁).leavesList →
        z₂ ∈ (ν.children[k₂]'hk₂).leavesList →
        ∀ c ∈ ν.children, z₁ ∈ c.leavesList → z₂ ∉ c.leavesList := by
      intro ν hν_nd k₁ k₂ hk₁ hk₂ hkne z₁ z₂ hz₁ hz₂ c hc hzc₁ hzc₂
      have hch_nd : (ν.children.flatMap PQTree.leavesList).Nodup := by
        cases ν with
        | null | empty | leaf _ => simp
        | pNode cs => simpa [PQTree.leavesList_pNode] using hν_nd
        | qNode cs => simpa [PQTree.leavesList_qNode] using hν_nd
      obtain ⟨kc, hkc, rfl⟩ := List.mem_iff_getElem.mp hc
      have h1 : k₁ = kc := by
        by_contra h; exact disjoint_getElem_leavesList hch_nd hk₁ hkc h hz₁ hzc₁
      have h2 : k₂ = kc := by
        by_contra h; exact disjoint_getElem_leavesList hch_nd hk₂ hkc h hz₂ hzc₂
      exact hkne (h1.trans h2.symm)
    have hpnode_eq : U₁.originPNode = U₂.originPNode :=
      at_most_one_pNode_hits_two harcM hν₁_sub hν₂_sub hμ_sub
        hc₁ hc₂ hcne1 hd₁ hd₂ hdne2 hx₁mem hy₁mem hx₂mem hy₂mem
        (hmem_of_ch hkx₁ hgx₁) (hmem_of_ch hky₁ hgy₁)
        (hmem_of_ch hkx₂ hgx₂) (hmem_of_ch hky₂ hgy₂)
        (hsep_of_ch (hν₁_sub.nodup hPnd) hkx₁ hky₁ hmc1_ne hgx₁ hgy₁)
        (hsep_of_ch (hν₂_sub.nodup hPnd) hkx₂ hky₂ hmc2_ne hgx₂ hgy₂)
    exact hv.level2_uniq (l - 1) r hge2 hrk hd i₁ i₂ hi₁ hi₂ horig_eq hpnode_eq

/-- **2-Fixedness (Right Children)**: At any degree-`≥ 3` P-node `μ` of any pyramid node `M` in
cell `(l, r)`, at most one right child `U ∈ cell[l, r + 1]` (with `U.leftParentIdx = midIdx`)
hits `≥ 2` children of `μ`. -/
theorem PyramidPartialValid.two_fixed_right {S : SimPQInstance} {k : ℕ}
    {hk : 2 * k - 1 = S.numNodes} {maxD : ℕ} {cells : Array (List PyramidNode)}
    (hv : PyramidPartialValid S k hk maxD cells)
    {l r : ℕ} (hlr : l ≤ r) (hrk1 : r + 1 < k) (hd : r + 1 - l ≤ maxD)
    {midIdx : ℕ} (hm : midIdx < (cellAt k cells l r).length)
    {μ : PQTree ℕ} (hμ : μ ∈ ((cellAt k cells l r)[midIdx]'hm).tree.pNodes3)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < (cellAt k cells l (r + 1)).length)
    (hi₂ : i₂ < (cellAt k cells l (r + 1)).length)
    (hp₁ : ((cellAt k cells l (r + 1))[i₁]'hi₁).leftParentIdx = midIdx)
    (hp₂ : ((cellAt k cells l (r + 1))[i₂]'hi₂).leftParentIdx = midIdx)
    (hh₁ : HitsTwoChildren μ ((cellAt k cells l (r + 1))[i₁]'hi₁)
      ((cellAt k cells l (r + 1))[i₁]'hi₁).leftMap)
    (hh₂ : HitsTwoChildren μ ((cellAt k cells l (r + 1))[i₂]'hi₂)
      ((cellAt k cells l (r + 1))[i₂]'hi₂).leftMap) : i₁ = i₂ := by
  by_cases heq : l = r
  · subst heq
    obtain ⟨N, hcell, _⟩ := hv.level1 l hrk1 (by omega)
    have hlen : (cellAt k cells l (l + 1)).length = 1 := by rw [hcell]; simp
    omega
  · have hge2 : l + 2 ≤ r + 1 := by omega
    set M := (cellAt k cells l r)[midIdx]'hm
    set U₁ := (cellAt k cells l (r + 1))[i₁]'hi₁
    set U₂ := (cellAt k cells l (r + 1))[i₂]'hi₂
    obtain ⟨_, hm₁, hlp₁, _, hμ₁, hMrp₁, _, _, _, _, _, _, hidx₁, hstr₁⟩ :=
      hv.level2_node l (r + 1) hge2 hrk1 hd U₁ (List.getElem_mem hi₁)
    obtain ⟨_, hm₂, hlp₂, _, hμ₂, hMrp₂, _, _, _, _, _, _, hidx₂, hstr₂⟩ :=
      hv.level2_node l (r + 1) hge2 hrk1 hd U₂ (List.getElem_mem hi₂)
    have hr1_eq : r + 1 - 1 = r := by omega
    have hM_eq₁ : (cellAt k cells l (r + 1 - 1))[U₁.leftParentIdx]'hlp₁ = M := by
      simp only [hr1_eq, hp₁]; rfl
    have hM_eq₂ : (cellAt k cells l (r + 1 - 1))[U₂.leftParentIdx]'hlp₂ = M := by
      simp only [hr1_eq, hp₂]; rfl
    have horig_eq : U₁.originMidIdx = U₂.originMidIdx := by
      have h1 : M.rightParentIdx = U₁.originMidIdx := hM_eq₁ ▸ hMrp₁
      have h2 : M.rightParentIdx = U₂.originMidIdx := hM_eq₂ ▸ hMrp₂
      exact h1.symm.trans h2
    obtain ⟨_, hMrp, _, _, _, harcM, _, _⟩ :=
      hv.parent_arcs (by omega : l < r) (by omega) (by omega) (List.getElem_mem hm)
    set P := (cellAt k cells (l + 1) r)[M.rightParentIdx]'hMrp
    have hP_eq₁ : (cellAt k cells (l + 1) (r + 1 - 1))[U₁.originMidIdx]'hm₁ = P := by
      have h1 : M.rightParentIdx = U₁.originMidIdx := hM_eq₁ ▸ hMrp₁
      simp only [hr1_eq, ← h1]; rfl
    have hP_eq₂ : (cellAt k cells (l + 1) (r + 1 - 1))[U₂.originMidIdx]'hm₂ = P := by
      have h2 : M.rightParentIdx = U₂.originMidIdx := hM_eq₂ ▸ hMrp₂
      simp only [hr1_eq, ← h2]; rfl
    have hν₁_sub : U₁.originPNode.IsSubtreeOf P.tree :=
      ((PQTree.mem_pNodes3_iff P.tree U₁.originPNode).mp (hP_eq₁ ▸ hμ₁)).1
    have hν₂_sub : U₂.originPNode.IsSubtreeOf P.tree :=
      ((PQTree.mem_pNodes3_iff P.tree U₂.originPNode).mp (hP_eq₂ ▸ hμ₂)).1
    have hPnd : P.tree.leavesList.Nodup :=
      ((PQTree.isCanonical_iff _).mp
        (hv.basic (l + 1) r (by omega) (by omega) (by omega) P (List.getElem_mem hMrp)).1).1
    obtain ⟨hμ_sub, hμ_p3⟩ := (PQTree.mem_pNodes3_iff M.tree μ).mp hμ
    rw [PQTree.isPNode3_iff] at hμ_p3
    obtain ⟨vs, rfl, _⟩ := hμ_p3
    obtain ⟨c₁, c₂, hcne1, ⟨hc₁, x₁, hx₁lt, hx₁mem⟩, ⟨hc₂, y₁, hy₁lt, hy₁mem⟩⟩ :=
      hh₁
    obtain ⟨d₁, d₂, hdne2, ⟨hd₁, x₂, hx₂lt, hx₂mem⟩, ⟨hd₂, y₂, hy₂lt, hy₂mem⟩⟩ :=
      hh₂
    simp only [PQTree.children_pNode] at hc₁ hc₂ hd₁ hd₂ hx₁mem hy₁mem hx₂mem hy₂mem
    have hx₁_ne_y₁ : x₁ ≠ y₁ := fun heq ↦ by
      subst heq
      have hMnd : M.tree.leavesList.Nodup :=
        ((PQTree.isCanonical_iff _).mp
          (hv.basic l r hlr (by omega) (by omega) M (List.getElem_mem hm)).1).1
      have hvs_nd : (vs.flatMap PQTree.leavesList).Nodup := by
        simpa [PQTree.leavesList_pNode] using hμ_sub.nodup hMnd
      exact disjoint_getElem_leavesList hvs_nd hc₁ hc₂ hcne1 hx₁mem hy₁mem
    have hx₂_ne_y₂ : x₂ ≠ y₂ := fun heq ↦ by
      subst heq
      have hMnd : M.tree.leavesList.Nodup :=
        ((PQTree.isCanonical_iff _).mp
          (hv.basic l r hlr (by omega) (by omega) M (List.getElem_mem hm)).1).1
      have hvs_nd : (vs.flatMap PQTree.leavesList).Nodup := by
        simpa [PQTree.leavesList_pNode] using hμ_sub.nodup hMnd
      exact disjoint_getElem_leavesList hvs_nd hd₁ hd₂ hdne2 hx₂mem hy₂mem
    obtain ⟨_, _, hkx₁, hgx₁, _⟩ := hidx₁ x₁ hx₁lt
    obtain ⟨_, _, hky₁, hgy₁, _⟩ := hidx₁ y₁ hy₁lt
    obtain ⟨_, _, hkx₂, hgx₂, _⟩ := hidx₂ x₂ hx₂lt
    obtain ⟨_, _, hky₂, hgy₂, _⟩ := hidx₂ y₂ hy₂lt
    rw [hM_eq₁] at hgx₁ hgy₁
    rw [hM_eq₂] at hgx₂ hgy₂
    have hmc1_ne : U₁.midChildIdx.getD x₁ 0 ≠ U₁.midChildIdx.getD y₁ 0 := by
      rcases lt_or_gt_of_ne hx₁_ne_y₁ with hlt | hgt
      · exact Nat.ne_of_lt (hstr₁ x₁ y₁ hx₁lt hy₁lt hlt)
      · exact Nat.ne_of_gt (hstr₁ y₁ x₁ hy₁lt hx₁lt hgt)
    have hmc2_ne : U₂.midChildIdx.getD x₂ 0 ≠ U₂.midChildIdx.getD y₂ 0 := by
      rcases lt_or_gt_of_ne hx₂_ne_y₂ with hlt | hgt
      · exact Nat.ne_of_lt (hstr₂ x₂ y₂ hx₂lt hy₂lt hlt)
      · exact Nat.ne_of_gt (hstr₂ y₂ x₂ hy₂lt hx₂lt hgt)
    have hmem_of_ch : ∀ {ν : PQTree ℕ} {k' : ℕ} (hk' : k' < ν.children.length) {z : ℕ},
        z ∈ (ν.children[k']'hk').leavesList → z ∈ ν.leavesList :=
      fun {ν} {k'} hk' {z} hz ↦ by
      cases ν with
      | null | empty | leaf _ => simp at hk'
      | pNode cs =>
        simp only [PQTree.children_pNode] at hk' hz
        rw [PQTree.leavesList_pNode, List.mem_flatMap]; exact ⟨_, List.getElem_mem hk', hz⟩
      | qNode cs =>
        simp only [PQTree.children_qNode] at hk' hz
        rw [PQTree.leavesList_qNode, List.mem_flatMap]; exact ⟨_, List.getElem_mem hk', hz⟩
    have hsep_of_ch : ∀ {ν : PQTree ℕ} (hν_nd : ν.leavesList.Nodup) {k₁ k₂ : ℕ}
        (hk₁ : k₁ < ν.children.length) (hk₂ : k₂ < ν.children.length), k₁ ≠ k₂ →
        ∀ {z₁ z₂ : ℕ}, z₁ ∈ (ν.children[k₁]'hk₁).leavesList →
        z₂ ∈ (ν.children[k₂]'hk₂).leavesList →
        ∀ c ∈ ν.children, z₁ ∈ c.leavesList → z₂ ∉ c.leavesList := by
      intro ν hν_nd k₁ k₂ hk₁ hk₂ hkne z₁ z₂ hz₁ hz₂ c hc hzc₁ hzc₂
      have hch_nd : (ν.children.flatMap PQTree.leavesList).Nodup := by
        cases ν with
        | null | empty | leaf _ => simp
        | pNode cs => simpa [PQTree.leavesList_pNode] using hν_nd
        | qNode cs => simpa [PQTree.leavesList_qNode] using hν_nd
      obtain ⟨kc, hkc, rfl⟩ := List.mem_iff_getElem.mp hc
      have h1 : k₁ = kc := by
        by_contra h; exact disjoint_getElem_leavesList hch_nd hk₁ hkc h hz₁ hzc₁
      have h2 : k₂ = kc := by
        by_contra h; exact disjoint_getElem_leavesList hch_nd hk₂ hkc h hz₂ hzc₂
      exact hkne (h1.trans h2.symm)
    have hpnode_eq : U₁.originPNode = U₂.originPNode :=
      at_most_one_pNode_hits_two harcM hν₁_sub hν₂_sub hμ_sub
        hc₁ hc₂ hcne1 hd₁ hd₂ hdne2 hx₁mem hy₁mem hx₂mem hy₂mem
        (hmem_of_ch hkx₁ hgx₁) (hmem_of_ch hky₁ hgy₁)
        (hmem_of_ch hkx₂ hgx₂) (hmem_of_ch hky₂ hgy₂)
        (hsep_of_ch (hν₁_sub.nodup hPnd) hkx₁ hky₁ hmc1_ne hgx₁ hgy₁)
        (hsep_of_ch (hν₂_sub.nodup hPnd) hkx₂ hky₂ hmc2_ne hgx₂ hgy₂)
    exact hv.level2_uniq l (r + 1) hge2 hrk1 hd i₁ i₂ hi₁ hi₂ horig_eq hpnode_eq

/-! ### Step Specifications (`buildPNodeChildM`) -/

/-- Helper: every subtree has `nodeCount ≤` the host tree's `nodeCount`. -/
theorem subtree_nodeCount_le {α : Type*} {A B : PQTree α} (hsub : A.IsSubtreeOf B) :
    A.nodeCount ≤ B.nodeCount := by
  induction hsub with
  | refl => exact le_refl _
  | @pChild cs c hc _ ih =>
    rw [PQTree.nodeCount_pNode]
    have hle : c.nodeCount ≤ (cs.map PQTree.nodeCount).sum :=
      List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hc)
    omega
  | @qChild cs c hc _ ih =>
    rw [PQTree.nodeCount_qNode]
    have hle : c.nodeCount ≤ (cs.map PQTree.nodeCount).sum :=
      List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hc)
    omega

/-- Helper: intersection branch specification for `buildPNodeChildM` with abstract arrays. -/
private theorem buildPNodeChildM_inter_aux (UL UR : PyramidNode) (kμ : ℕ)
    (leftMap rightMap : Array ℕ) (hUL : NodeBasicValid UL) (hUR : NodeBasicValid UR)
    (hszL : leftMap.size = kμ) (hszR : rightMap.size = kμ)
    (hltL : ∀ idx (h : idx < kμ), leftMap[idx]'(hszL.symm ▸ h) < UL.numLeaves)
    (hltR : ∀ idx (h : idx < kμ), rightMap[idx]'(hszR.symm ▸ h) < UR.numLeaves)
    (hinjL : ∀ i j (hi : i < kμ) (hj : j < kμ),
      leftMap[i]'(hszL.symm ▸ hi) = leftMap[j]'(hszL.symm ▸ hj) → i = j)
    (hinjR : ∀ i j (hi : i < kμ) (hj : j < kμ),
      rightMap[i]'(hszR.symm ▸ hi) = rightMap[j]'(hszR.symm ▸ hj) → i = j) :
    let projL := (projMapFinM UL.numLeaves kμ leftMap UL.tree).ret
    let projR := (projMapFinM UR.numLeaves kμ rightMap UR.tree).ret
    let inter := (pqIntersectFinM projL projR).ret
    (inter.isNull = true → ∀ l₀ : List (Fin kμ),
      ¬ ((UL.tree.proj (fun y ↦ decide (y ∈ leftMap.toList))).Represents
            (l₀.map fun x ↦ leftMap.getD x.1 0) ∧
         (UR.tree.proj (fun y ↦ decide (y ∈ rightMap.toList))).Represents
            (l₀.map fun x ↦ rightMap.getD x.1 0))) ∧
    (inter.isNull = false →
      let treeNat := (inter.mapM Fin.val).ret
      treeNat.IsCanonical ∧ treeNat ≠ .null ∧ treeNat.leavesList.Perm (List.range kμ) ∧
      NormalizedArc (fun i ↦ leftMap.getD i 0) treeNat UL.tree ∧
      NormalizedArc (fun i ↦ rightMap.getD i 0) treeNat UR.tree ∧
      (∀ l : List ℕ, treeNat.Represents l ↔
        ∃ l₀ : List (Fin kμ), l = l₀.map Fin.val ∧
          (UL.tree.proj (fun y ↦ decide (y ∈ leftMap.toList))).Represents
            (l₀.map fun x ↦ leftMap.getD x.1 0) ∧
          (UR.tree.proj (fun y ↦ decide (y ∈ rightMap.toList))).Represents
            (l₀.map fun x ↦ rightMap.getD x.1 0))) ∧
    (projMapFinM UL.numLeaves kμ leftMap UL.tree).time +
      (projMapFinM UR.numLeaves kμ rightMap UR.tree).time +
      (pqIntersectFinM projL projR).time +
      (inter.mapM Fin.val).time ≤
      9 * UL.numLeaves + 9 * UR.numLeaves + 14 * kμ + 56 * (kμ + 1) ^ 2 + 16 := by
  obtain ⟨hpL_can, _, hpL_perm, hpL_rep, hpL_t⟩ :=
    projMapFinM_spec UL.numLeaves kμ leftMap hUL.1 hUL.2.1 hUL.2.2 hszL hltL hinjL
  obtain ⟨hpR_can, _, hpR_perm, hpR_rep, hpR_t⟩ :=
    projMapFinM_spec UR.numLeaves kμ rightMap hUR.1 hUR.2.1 hUR.2.2 hszR hltR hinjR
  set projL := (projMapFinM UL.numLeaves kμ leftMap UL.tree).ret
  set projR := (projMapFinM UR.numLeaves kμ rightMap UR.tree).ret
  have hpermLR : projL ≠ .null → projR ≠ .null → projL.leavesList.Perm projR.leavesList :=
    fun _ _ ↦ hpL_perm.trans hpR_perm.symm
  have hinter_ret : (pqIntersectFinM projL projR).ret = pqIntersect projL projR :=
    pqIntersectFinM_ret hpL_can
  obtain ⟨hI_can, hI_perm, hI_rep⟩ := pqIntersect_spec hpL_can hpR_can hpermLR
  have hI_t : (pqIntersectFinM projL projR).time ≤ 56 * (kμ + 1) ^ 2 :=
    pqIntersectFinM_time_le hpL_can hpR_can
      (by rw [hpL_perm.length_eq, List.length_finRange])
      (by rw [hpR_perm.length_eq, List.length_finRange])
  have hmapL : ∀ l₀ : List (Fin kμ),
      (l₀.map fun x ↦ leftMap[x.1]'(hszL.symm ▸ x.2)) = l₀.map fun x ↦ leftMap.getD x.1 0 :=
    fun l₀ ↦ List.map_congr_left fun x _ ↦ by simp [Array.getD, hszL, x.2]
  have hmapR : ∀ l₀ : List (Fin kμ),
      (l₀.map fun x ↦ rightMap[x.1]'(hszR.symm ▸ x.2)) = l₀.map fun x ↦ rightMap.getD x.1 0 :=
    fun l₀ ↦ List.map_congr_left fun x _ ↦ by simp [Array.getD, hszR, x.2]
  have hmap_sp := PQTree.mapM_spec Fin.val (pqIntersectFinM projL projR).ret
  refine ⟨fun hnull l₀ ⟨hl1, hl2⟩ ↦ ?_, fun hnf ↦ ?_, ?_⟩
  · have hI_null : pqIntersect projL projR = .null := by
      rw [← hinter_ret]; exact (isNull_eq_true_iff _).mp hnull
    have h1 : projL.Represents l₀ := (hpL_rep l₀).mpr (hmapL l₀ ▸ hl1)
    have h2 : projR.Represents l₀ := (hpR_rep l₀).mpr (hmapR l₀ ▸ hl2)
    have h3 := (hI_rep l₀).mpr ⟨h1, h2⟩
    rw [hI_null] at h3
    exact PQTree.not_represents_null l₀ h3
  · have hI_ne : pqIntersect projL projR ≠ .null := by
      intro h; have h1 : (pqIntersectFinM projL projR).ret.isNull = true := by
        rw [hinter_ret, h]; rfl
      rw [h1] at hnf; cases hnf
    have hI_perm_fin : (pqIntersect projL projR).leavesList.Perm (List.finRange kμ) :=
      (hI_perm hI_ne).trans hpL_perm
    have htree_eq : ((pqIntersectFinM projL projR).ret.mapM Fin.val).ret =
        (pqIntersect projL projR).map Fin.val := by rw [hmap_sp.1, hinter_ret]
    have hW_perm : ((pqIntersect projL projR).map Fin.val).leavesList.Perm (List.range kμ) := by
      rw [PQTree.leavesList_map]
      have h1 := hI_perm_fin.map Fin.val
      have h2 : (List.finRange kμ).map Fin.val = List.range kμ :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      rwa [h2] at h1
    dsimp only
    rw [htree_eq]
    refine ⟨PQTree.map_isCanonical hI_can (fun x _ y _ h ↦ Fin.ext h),
      PQTree.map_ne_null Fin.val hI_ne, hW_perm,
      normalizedArc_of_refines_projMapFin hUL.1 hUL.2.1 hUL.2.2 hszL hltL hinjL
        hI_can hI_ne hI_perm_fin (fun l₀ hl₀ ↦ ((hI_rep l₀).mp hl₀).1),
      normalizedArc_of_refines_projMapFin hUR.1 hUR.2.1 hUR.2.2 hszR hltR hinjR
        hI_can hI_ne hI_perm_fin (fun l₀ hl₀ ↦ ((hI_rep l₀).mp hl₀).2),
      fun l ↦ ?_⟩
    rw [PQTree.map_represents_iff_of_inj Fin.val_injective hI_can.wellFormed]
    constructor
    · rintro ⟨l₀, hl₀, rfl⟩
      obtain ⟨h1, h2⟩ := (hI_rep l₀).mp hl₀
      exact ⟨l₀, rfl, hmapL l₀ ▸ (hpL_rep l₀).mp h1, hmapR l₀ ▸ (hpR_rep l₀).mp h2⟩
    · rintro ⟨l₀, rfl, h1, h2⟩
      exact ⟨l₀, (hI_rep l₀).mpr ⟨(hpL_rep l₀).mpr ((hmapL l₀).symm ▸ h1),
        (hpR_rep l₀).mpr ((hmapR l₀).symm ▸ h2)⟩, rfl⟩
  · have hUL_nc : UL.tree.nodeCount ≤ 2 * UL.numLeaves + 1 := by
      have h := hUL.1.nodeCount_le; rw [hUL.2.2.length_eq, List.length_range] at h; exact h
    have hUR_nc : UR.tree.nodeCount ≤ 2 * UR.numLeaves + 1 := by
      have h := hUR.1.nodeCount_le; rw [hUR.2.2.length_eq, List.length_range] at h; exact h
    have hI_nc : (pqIntersectFinM projL projR).ret.nodeCount ≤ 2 * kμ + 1 := by
      rw [hinter_ret]
      by_cases hnull : pqIntersect projL projR = .null
      · rw [hnull]; simp
      · have h := hI_can.nodeCount_le
        have hlen := ((hI_perm hnull).trans hpL_perm).length_eq
        rw [hlen, List.length_finRange] at h; exact h
    have hmap_t := hmap_sp.2
    omega

/-- Helper: extract valid map arrays and injectivity from `collectSharedM`. -/
private theorem shared_arrays_props {mid UL UR : PyramidNode} {μ : PQTree ℕ}
    (hmid : NodeBasicValid mid) (hμ : μ ∈ mid.tree.pNodes3)
    (hUL_mlt : ∀ y, y < UL.numLeaves → UL.rightMap.getD y 0 < mid.numLeaves)
    (hUR_mlt : ∀ y, y < UR.numLeaves → UR.leftMap.getD y 0 < mid.numLeaves)
    {repsL repsR : Array (Option ℕ)}
    (hrepsL : ∀ ci, ci < μ.children.length → ∀ y, optAt repsL ci = some y →
      y < UL.numLeaves ∧
      optAt (childIndexArrayM mid.numLeaves μ).ret (UL.rightMap.getD y 0) = some ci)
    (hrepsR : ∀ ci, ci < μ.children.length → ∀ y, optAt repsR ci = some y →
      y < UR.numLeaves ∧
      optAt (childIndexArrayM mid.numLeaves μ).ret (UR.leftMap.getD y 0) = some ci) :
    let sh := (collectSharedM μ.children.length repsL repsR).ret
    let kμ := sh.length
    let leftMap : Array ℕ := (sh.map fun t ↦ t.2.1).toArray
    let rightMap : Array ℕ := (sh.map fun t ↦ t.2.2).toArray
    let midChildIdx : Array ℕ := (sh.map fun t ↦ t.1).toArray
    leftMap.size = kμ ∧ rightMap.size = kμ ∧ midChildIdx.size = kμ ∧
    (∀ idx (h : idx < kμ),
      leftMap.getD idx 0 = (sh[idx]'h).2.1 ∧
      rightMap.getD idx 0 = (sh[idx]'h).2.2 ∧
      midChildIdx.getD idx 0 = (sh[idx]'h).1 ∧
      leftMap.getD idx 0 < UL.numLeaves ∧ rightMap.getD idx 0 < UR.numLeaves ∧
      ∃ hc : midChildIdx.getD idx 0 < μ.children.length,
        UL.rightMap.getD (leftMap.getD idx 0) 0 ∈
          (μ.children[midChildIdx.getD idx 0]'hc).leavesList ∧
        UR.leftMap.getD (rightMap.getD idx 0) 0 ∈
          (μ.children[midChildIdx.getD idx 0]'hc).leavesList) ∧
    (∀ a b, a < kμ → b < kμ → a < b → midChildIdx.getD a 0 < midChildIdx.getD b 0) ∧
    (∀ i j (hi : i < kμ) (hj : j < kμ),
      leftMap[i]'(by simpa [leftMap] using hi) =
      leftMap[j]'(by simpa [leftMap] using hj) → i = j) ∧
    (∀ i j (hi : i < kμ) (hj : j < kμ),
      rightMap[i]'(by simpa [rightMap] using hi) =
      rightMap[j]'(by simpa [rightMap] using hj) → i = j) := by
  obtain ⟨hμ_sub, hμ_p3⟩ := (PQTree.mem_pNodes3_iff mid.tree μ).mp hμ
  have hmid_nd : mid.tree.leavesList.Nodup := ((PQTree.isCanonical_iff _).mp hmid.1).1
  have hμ_ch_nd : (μ.children.flatMap PQTree.leavesList).Nodup := by
    rw [PQTree.isPNode3_iff] at hμ_p3; obtain ⟨cs, rfl, _⟩ := hμ_p3
    simpa [PQTree.leavesList_pNode] using hμ_sub.nodup hmid_nd
  obtain ⟨_, hsh_mem, _, hsh_inc, _⟩ := collectSharedM_spec μ.children.length repsL repsR
  set sh := (collectSharedM μ.children.length repsL repsR).ret
  set kμ := sh.length
  set leftMap : Array ℕ := (sh.map fun t ↦ t.2.1).toArray
  set rightMap : Array ℕ := (sh.map fun t ↦ t.2.2).toArray
  set midChildIdx : Array ℕ := (sh.map fun t ↦ t.1).toArray
  have hszL : leftMap.size = kμ := by simp [leftMap, kμ]
  have hszR : rightMap.size = kμ := by simp [rightMap, kμ]
  have hszM : midChildIdx.size = kμ := by simp [midChildIdx, kμ]
  have hprops : ∀ idx (h : idx < kμ),
      leftMap.getD idx 0 = (sh[idx]'h).2.1 ∧ rightMap.getD idx 0 = (sh[idx]'h).2.2 ∧
      midChildIdx.getD idx 0 = (sh[idx]'h).1 ∧
      leftMap.getD idx 0 < UL.numLeaves ∧ rightMap.getD idx 0 < UR.numLeaves ∧
      ∃ hc : midChildIdx.getD idx 0 < μ.children.length,
        UL.rightMap.getD (leftMap.getD idx 0) 0 ∈
          (μ.children[midChildIdx.getD idx 0]'hc).leavesList ∧
        UR.leftMap.getD (rightMap.getD idx 0) 0 ∈
          (μ.children[midChildIdx.getD idx 0]'hc).leavesList := by
    intro idx hidx
    have hidx' : idx < sh.length := hidx
    have hL : leftMap.getD idx 0 = (sh[idx]'hidx).2.1 := by
      simp [leftMap, Array.getD, hidx']
    have hR : rightMap.getD idx 0 = (sh[idx]'hidx).2.2 := by
      simp [rightMap, Array.getD, hidx']
    have hM : midChildIdx.getD idx 0 = (sh[idx]'hidx).1 := by
      simp [midChildIdx, Array.getD, hidx']
    obtain ⟨hc, hoptL, hoptR⟩ := hsh_mem _ (List.getElem_mem hidx)
    obtain ⟨hyL_lt, hchL⟩ := hrepsL _ hc _ hoptL
    obtain ⟨hyR_lt, hchR⟩ := hrepsR _ hc _ hoptR
    have hmL := ((childIndexArrayM_some_iff hmid hμ_sub _ (hUL_mlt _ hyL_lt) _).mp hchL).2
    have hmR := ((childIndexArrayM_some_iff hmid hμ_sub _ (hUR_mlt _ hyR_lt) _).mp hchR).2
    exact ⟨hL, hR, hM, hL.symm ▸ hyL_lt, hR.symm ▸ hyR_lt, hM.symm ▸ hc,
      by simpa only [hL, hM] using hmL, by simpa only [hR, hM] using hmR⟩
  have hstrM : ∀ a b, a < kμ → b < kμ → a < b → midChildIdx.getD a 0 < midChildIdx.getD b 0 :=
    fun a b ha hb hab ↦ by
      rw [(hprops a ha).2.2.1, (hprops b hb).2.2.1]; exact hsh_inc a b ha hb hab
  refine ⟨hszL, hszR, hszM, hprops, hstrM, fun i j hi hj heq ↦ ?_, fun i j hi hj heq ↦ ?_⟩
  · by_contra hne
    have hci_ne : midChildIdx.getD i 0 ≠ midChildIdx.getD j 0 := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact Nat.ne_of_lt (hstrM i j hi hj h)
      · exact Nat.ne_of_gt (hstrM j i hj hi h)
    obtain ⟨hci, hmi, _⟩ := (hprops i hi).2.2.2.2.2
    obtain ⟨hcj, hmj, _⟩ := (hprops j hj).2.2.2.2.2
    have hdeq : leftMap.getD i 0 = leftMap.getD j 0 := by
      rw [(hprops i hi).1, (hprops j hj).1]; simpa using heq
    rw [hdeq] at hmi
    exact disjoint_getElem_leavesList hμ_ch_nd hci hcj hci_ne hmi hmj
  · by_contra hne
    have hci_ne : midChildIdx.getD i 0 ≠ midChildIdx.getD j 0 := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact Nat.ne_of_lt (hstrM i j hi hj h)
      · exact Nat.ne_of_gt (hstrM j i hj hi h)
    obtain ⟨hci, _, hmi⟩ := (hprops i hi).2.2.2.2.2
    obtain ⟨hcj, _, hmj⟩ := (hprops j hj).2.2.2.2.2
    have hdeq : rightMap.getD i 0 = rightMap.getD j 0 := by
      rw [(hprops i hi).2.1, (hprops j hj).2.1]; simpa using heq
    rw [hdeq] at hmi
    exact disjoint_getElem_leavesList hμ_ch_nd hci hcj hci_ne hmi hmj

/-- Uniform time bound for `buildPNodeChildM`. -/
theorem buildPNodeChildM_time_le (midIdx : ℕ) (mid : PyramidNode) (μ : PQTree ℕ)
    (candsL candsR : List PyramidNode)
    (hmid : NodeBasicValid mid) (hμ : μ ∈ mid.tree.pNodes3)
    (hcandsL : ∀ U ∈ candsL, NodeBasicValid U ∧
      (U.rightParentIdx = midIdx →
        U.rightMap.size = U.numLeaves ∧
        NormalizedArc (fun i ↦ U.rightMap.getD i 0) U.tree mid.tree ∧
        ∀ y, y < U.numLeaves → U.rightMap.getD y 0 < mid.numLeaves))
    (hcandsR : ∀ U ∈ candsR, NodeBasicValid U ∧
      (U.leftParentIdx = midIdx →
        U.leftMap.size = U.numLeaves ∧
        NormalizedArc (fun i ↦ U.leftMap.getD i 0) U.tree mid.tree ∧
        ∀ y, y < U.numLeaves → U.leftMap.getD y 0 < mid.numLeaves)) :
    (buildPNodeChildM midIdx mid μ candsL candsR).time ≤
      5 * mid.numLeaves + 2 +
      (candsL.length + candsR.length) * (μ.children.length + 2) +
      10 * ((candsL.map PyramidNode.numLeaves).sum + (candsR.map PyramidNode.numLeaves).sum) +
      76 * (μ.children.length + 1) ^ 2 + 30 := by
  obtain ⟨hμ_sub, _⟩ := (PQTree.mem_pNodes3_iff mid.tree μ).mp hμ
  have hmid_nd : mid.tree.leavesList.Nodup := ((PQTree.isCanonical_iff _).mp hmid.1).1
  have hmid_nc : mid.tree.nodeCount ≤ 2 * mid.numLeaves + 1 := by
    have h1 := hmid.1.nodeCount_le
    rw [hmid.2.2.length_eq, List.length_range] at h1; exact h1
  have hμ_nc : μ.nodeCount ≤ mid.tree.nodeCount := subtree_nodeCount_le hμ_sub
  obtain ⟨_, _, _, hch_t⟩ := childIndexArrayM_spec mid.numLeaves μ (hμ_sub.nodup hmid_nd)
  have hch_lt := childIndexArrayM_lt hmid hμ_sub
  obtain ⟨hL_some, _, hL_t⟩ :=
    findHittingChildM_spec true midIdx μ.children.length (childIndexArrayM mid.numLeaves μ).ret
      hch_lt 0 candsL
  obtain ⟨hR_some, _, hR_t⟩ :=
    findHittingChildM_spec false midIdx μ.children.length (childIndexArrayM mid.numLeaves μ).ret
      hch_lt 0 candsR
  have hdist : candsL.length * (μ.children.length + 2) + candsR.length * (μ.children.length + 2) =
      (candsL.length + candsR.length) * (μ.children.length + 2) := (Nat.add_mul _ _ _).symm
  have hbind_t : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
      (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).time = m.time + (f m.ret).time :=
    fun _ _ ↦ rfl
  have hpure_t : ∀ {α : Type} (x : α), (pure x : Cslib.Algorithms.Lean.TimeM ℕ α).time = 0 :=
    fun _ ↦ rfl
  rw [buildPNodeChildM_eq]
  simp only [hbind_t]
  cases hresL : (findHittingChildM true midIdx μ.children.length
      (childIndexArrayM mid.numLeaves μ).ret 0 candsL).ret with
  | none =>
    simp only [hpure_t, add_zero]
    omega
  | some valL =>
    rcases valL with ⟨lIdx, UL, repsL⟩
    simp only [hbind_t]
    obtain ⟨kL, hkL, _, hgetL, hpL, _, hrepsL_spec, _⟩ := hL_some lIdx UL repsL hresL
    simp only [↓reduceIte] at hpL hrepsL_spec
    have hUL_mem : UL ∈ candsL := hgetL ▸ List.getElem_mem hkL
    obtain ⟨hUL_basic, hUL_arc_all⟩ := hcandsL UL hUL_mem
    obtain ⟨_, _, hUL_mlt⟩ := hUL_arc_all hpL
    cases hresR : (findHittingChildM false midIdx μ.children.length
        (childIndexArrayM mid.numLeaves μ).ret 0 candsR).ret with
    | none =>
      simp only [hpure_t, add_zero]
      omega
    | some valR =>
      rcases valR with ⟨rIdx, UR, repsR⟩
      simp only [hbind_t]
      obtain ⟨kR, hkR, _, hgetR, hpR, _, hrepsR_spec, _⟩ := hR_some rIdx UR repsR hresR
      simp only [Bool.false_eq_true, ↓reduceIte] at hpR hrepsR_spec
      have hUR_mem : UR ∈ candsR := hgetR ▸ List.getElem_mem hkR
      obtain ⟨hUR_basic, hUR_arc_all⟩ := hcandsR UR hUR_mem
      obtain ⟨_, _, hUR_mlt⟩ := hUR_arc_all hpR
      obtain ⟨hsh_len, _, _, _, hsh_t⟩ := collectSharedM_spec μ.children.length repsL repsR
      split_ifs with hk2
      · simp only [hpure_t, add_zero]
        have hsq : μ.children.length ≤ (μ.children.length + 1) ^ 2 := by
          calc μ.children.length ≤ μ.children.length + 1 := Nat.le_succ _
            _ ≤ (μ.children.length + 1) * (μ.children.length + 1) := Nat.le_mul_self _
            _ = (μ.children.length + 1) ^ 2 := (sq _).symm
        omega
      · obtain ⟨hszL, hszR, _, hprops, _, hinjL, hinjR⟩ :=
          shared_arrays_props hmid hμ hUL_mlt hUR_mlt
            (fun ci hci y hy ↦ (hrepsL_spec ci hci).1 y hy)
            (fun ci hci y hy ↦ (hrepsR_spec ci hci).1 y hy)
        have hltL : ∀ idx (h : idx < (collectSharedM μ.children.length repsL repsR).ret.length),
            (((collectSharedM μ.children.length repsL repsR).ret.map fun t ↦ t.2.1).toArray[idx]'(
              hszL.symm ▸ h)) < UL.numLeaves := fun idx h ↦ by
          have := (hprops idx h).2.2.2.1; simpa [Array.getD, hszL, h] using this
        have hltR : ∀ idx (h : idx < (collectSharedM μ.children.length repsL repsR).ret.length),
            (((collectSharedM μ.children.length repsL repsR).ret.map fun t ↦ t.2.2).toArray[idx]'(
              hszR.symm ▸ h)) < UR.numLeaves := fun idx h ↦ by
          have := (hprops idx h).2.2.2.2.1; simpa [Array.getD, hszR, h] using this
        have hinter_t := (buildPNodeChildM_inter_aux UL UR _ _ _ hUL_basic hUR_basic
          hszL hszR hltL hltR hinjL hinjR).2.2
        have hUL_le : UL.numLeaves ≤ (candsL.map PyramidNode.numLeaves).sum :=
          List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hUL_mem)
        have hUR_le : UR.numLeaves ≤ (candsR.map PyramidNode.numLeaves).sum :=
          List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hUR_mem)
        have hsq1 : ((collectSharedM μ.children.length repsL repsR).ret.length + 1) ^ 2 ≤
            (μ.children.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hsq_lin : μ.children.length ≤ (μ.children.length + 1) ^ 2 := by
          calc μ.children.length ≤ μ.children.length + 1 := Nat.le_succ _
            _ ≤ (μ.children.length + 1) * (μ.children.length + 1) := Nat.le_mul_self _
            _ = (μ.children.length + 1) ^ 2 := (sq _).symm
        clear hmid hμ hcandsL hcandsR hμ_sub hmid_nd hch_lt hL_some hR_some hgetL hpL hrepsL_spec
          hUL_mem hUL_basic hUL_arc_all hUL_mlt hgetR hpR hrepsR_spec hUR_mem hUR_basic hUR_arc_all
          hUR_mlt hszL hszR hprops hinjL hinjR hltL hltR hresL hresR
        simp only [hbind_t]
        have hst : (stepTicks
            (3 * (collectSharedM μ.children.length repsL repsR).ret.length + 1)).time =
            3 * (collectSharedM μ.children.length repsL repsR).ret.length + 1 := rfl
        rw [hst]
        split_ifs <;> simp only [hbind_t, hpure_t, add_zero] <;> omega

/-- Exact return-value specification of `buildPNodeChildM`. -/
theorem buildPNodeChildM_ret_spec (midIdx : ℕ) (mid : PyramidNode) (μ : PQTree ℕ)
    (candsL candsR : List PyramidNode)
    (hmid : NodeBasicValid mid) (hμ : μ ∈ mid.tree.pNodes3)
    (hcandsL : ∀ U ∈ candsL, NodeBasicValid U ∧
      (U.rightParentIdx = midIdx →
        U.rightMap.size = U.numLeaves ∧
        NormalizedArc (fun i ↦ U.rightMap.getD i 0) U.tree mid.tree ∧
        ∀ y, y < U.numLeaves → U.rightMap.getD y 0 < mid.numLeaves))
    (hcandsR : ∀ U ∈ candsR, NodeBasicValid U ∧
      (U.leftParentIdx = midIdx →
        U.leftMap.size = U.numLeaves ∧
        NormalizedArc (fun i ↦ U.leftMap.getD i 0) U.tree mid.tree ∧
        ∀ y, y < U.numLeaves → U.leftMap.getD y 0 < mid.numLeaves))
    (huniqL : ∀ (i j : ℕ) (hi : i < candsL.length) (hj : j < candsL.length),
      (candsL[i]'hi).rightParentIdx = midIdx → (candsL[j]'hj).rightParentIdx = midIdx →
      HitsTwoChildren μ (candsL[i]'hi) (candsL[i]'hi).rightMap →
      HitsTwoChildren μ (candsL[j]'hj) (candsL[j]'hj).rightMap → i = j)
    (huniqR : ∀ (i j : ℕ) (hi : i < candsR.length) (hj : j < candsR.length),
      (candsR[i]'hi).leftParentIdx = midIdx → (candsR[j]'hj).leftParentIdx = midIdx →
      HitsTwoChildren μ (candsR[i]'hi) (candsR[i]'hi).leftMap →
      HitsTwoChildren μ (candsR[j]'hj) (candsR[j]'hj).leftMap → i = j) :
    (∀ W, (buildPNodeChildM midIdx mid μ candsL candsR).ret = some (some W) →
      NodeBasicValid W ∧ 2 ≤ W.numLeaves ∧ W.numLeaves ≤ μ.children.length ∧
      W.originMidIdx = midIdx ∧ W.originPNode = μ ∧
      ∃ (hlp : W.leftParentIdx < candsL.length) (hrp : W.rightParentIdx < candsR.length),
        let UL := candsL[W.leftParentIdx]'hlp
        let UR := candsR[W.rightParentIdx]'hrp
        UL.rightParentIdx = midIdx ∧ UR.leftParentIdx = midIdx ∧
        W.leftMap.size = W.numLeaves ∧ W.rightMap.size = W.numLeaves ∧
        W.midChildIdx.size = W.numLeaves ∧
        NormalizedArc (fun i ↦ W.leftMap.getD i 0) W.tree UL.tree ∧
        NormalizedArc (fun i ↦ W.rightMap.getD i 0) W.tree UR.tree ∧
        (∀ idx, idx < W.numLeaves →
          W.leftMap.getD idx 0 < UL.numLeaves ∧ W.rightMap.getD idx 0 < UR.numLeaves ∧
          ∃ hc : W.midChildIdx.getD idx 0 < μ.children.length,
            UL.rightMap.getD (W.leftMap.getD idx 0) 0 ∈
              (μ.children[W.midChildIdx.getD idx 0]'hc).leavesList ∧
            UR.leftMap.getD (W.rightMap.getD idx 0) 0 ∈
              (μ.children[W.midChildIdx.getD idx 0]'hc).leavesList) ∧
        (∀ a b, a < W.numLeaves → b < W.numLeaves → a < b →
          W.midChildIdx.getD a 0 < W.midChildIdx.getD b 0) ∧
        (∀ c, ChildHit μ UL UL.rightMap c → ChildHit μ UR UR.leftMap c →
          ∃ idx, idx < W.numLeaves ∧ W.midChildIdx.getD idx 0 = c) ∧
        (∀ l : List ℕ, W.tree.Represents l ↔
          ∃ l₀ : List (Fin W.numLeaves), l = l₀.map Fin.val ∧
            (UL.tree.proj (fun y ↦ decide (y ∈ W.leftMap.toList))).Represents
              (l₀.map fun x ↦ W.leftMap.getD x.1 0) ∧
            (UR.tree.proj (fun y ↦ decide (y ∈ W.rightMap.toList))).Represents
              (l₀.map fun x ↦ W.rightMap.getD x.1 0))) ∧
    ((buildPNodeChildM midIdx mid μ candsL candsR).ret = some Option.none →
      ∀ (lIdx : ℕ) (hlp : lIdx < candsL.length) (rIdx : ℕ) (hrp : rIdx < candsR.length),
        let UL := candsL[lIdx]'hlp
        let UR := candsR[rIdx]'hrp
        UL.rightParentIdx = midIdx → UR.leftParentIdx = midIdx →
        HitsTwoChildren μ UL UL.rightMap → HitsTwoChildren μ UR UR.leftMap →
        ¬ ∃ c₁ c₂, c₁ ≠ c₂ ∧ ChildHit μ UL UL.rightMap c₁ ∧ ChildHit μ UR UR.leftMap c₁ ∧
          ChildHit μ UL UL.rightMap c₂ ∧ ChildHit μ UR UR.leftMap c₂) ∧
    ((buildPNodeChildM midIdx mid μ candsL candsR).ret = Option.none →
      ∃ (lIdx : ℕ) (hlp : lIdx < candsL.length) (rIdx : ℕ) (hrp : rIdx < candsR.length)
        (kμ : ℕ) (leftMap rightMap midChildIdx : Array ℕ),
        let UL := candsL[lIdx]'hlp
        let UR := candsR[rIdx]'hrp
        UL.rightParentIdx = midIdx ∧ UR.leftParentIdx = midIdx ∧
        2 ≤ kμ ∧ leftMap.size = kμ ∧ rightMap.size = kμ ∧ midChildIdx.size = kμ ∧
        (∀ idx, idx < kμ →
          leftMap.getD idx 0 < UL.numLeaves ∧ rightMap.getD idx 0 < UR.numLeaves ∧
          ∃ hc : midChildIdx.getD idx 0 < μ.children.length,
            UL.rightMap.getD (leftMap.getD idx 0) 0 ∈
              (μ.children[midChildIdx.getD idx 0]'hc).leavesList ∧
            UR.leftMap.getD (rightMap.getD idx 0) 0 ∈
              (μ.children[midChildIdx.getD idx 0]'hc).leavesList) ∧
        (∀ a b, a < kμ → b < kμ → a < b → midChildIdx.getD a 0 < midChildIdx.getD b 0) ∧
        ∀ l₀ : List (Fin kμ),
          ¬ ((UL.tree.proj (fun y ↦ decide (y ∈ leftMap.toList))).Represents
                (l₀.map fun x ↦ leftMap.getD x.1 0) ∧
             (UR.tree.proj (fun y ↦ decide (y ∈ rightMap.toList))).Represents
                (l₀.map fun x ↦ rightMap.getD x.1 0))) := by
  obtain ⟨hμ_sub, _⟩ := (PQTree.mem_pNodes3_iff mid.tree μ).mp hμ
  have hch_lt := childIndexArrayM_lt hmid hμ_sub
  obtain ⟨hL_some, hL_none, _⟩ :=
    findHittingChildM_spec true midIdx μ.children.length (childIndexArrayM mid.numLeaves μ).ret
      hch_lt 0 candsL
  obtain ⟨hR_some, hR_none, _⟩ :=
    findHittingChildM_spec false midIdx μ.children.length (childIndexArrayM mid.numLeaves μ).ret
      hch_lt 0 candsR
  rw [buildPNodeChildM_eq]
  simp only [Cslib.Algorithms.Lean.TimeM.ret_bind]
  cases hresL : (findHittingChildM true midIdx μ.children.length
      (childIndexArrayM mid.numLeaves μ).ret 0 candsL).ret with
  | none =>
    simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]
    refine ⟨(fun W h ↦ by cases h), fun _ lIdx hlp rIdx hrp hpL hpR hhL hhR _ ↦ ?_,
      (fun h ↦ by cases h)⟩
    have hnoneL := hL_none hresL (candsL[lIdx]'hlp) (List.getElem_mem hlp) hpL
    have h2L := (hitsTwoChildren_iff_filter_ge_two hmid hμ_sub
      ((hcandsL _ (List.getElem_mem hlp)).2 hpL).2.2).mp hhL
    simp only [↓reduceIte] at hnoneL; omega
  | some valL =>
    rcases valL with ⟨lIdx, UL, repsL⟩
    obtain ⟨kL, hkL, hlIdx_eq, hgetL, hpL, _, hrepsL_spec, hrepsL_2⟩ :=
      hL_some lIdx UL repsL hresL
    simp only [Nat.zero_add] at hlIdx_eq; subst hlIdx_eq
    simp only [↓reduceIte] at hpL hrepsL_spec
    have hUL_mem : UL ∈ candsL := hgetL ▸ List.getElem_mem hkL
    obtain ⟨hUL_basic, hUL_arc_all⟩ := hcandsL UL hUL_mem
    obtain ⟨_, _, hUL_mlt⟩ := hUL_arc_all hpL
    have hUL_hits2 : HitsTwoChildren μ UL UL.rightMap := by
      rw [hitsTwoChildren_iff_filter_ge_two hmid hμ_sub hUL_mlt]
      have hflt : (List.range μ.children.length).filter (fun ci ↦ decide (∃ y, y < UL.numLeaves ∧
            optAt (childIndexArrayM mid.numLeaves μ).ret (UL.rightMap.getD y 0) = some ci)) =
          (List.range μ.children.length).filter fun ci ↦ (optAt repsL ci).isSome := by
        refine List.filter_congr fun ci hci ↦ ?_
        have hiff := (hrepsL_spec ci (List.mem_range.mp hci)).2
        cases hopt : (optAt repsL ci).isSome
        · simp only [decide_eq_false_iff_not]
          intro h; have := hiff.mp h; rw [hopt] at this; cases this
        · simp only [decide_eq_true_eq]; exact hiff.mpr hopt
      rw [hflt]; exact hrepsL_2
    simp only [Cslib.Algorithms.Lean.TimeM.ret_bind]
    cases hresR : (findHittingChildM false midIdx μ.children.length
        (childIndexArrayM mid.numLeaves μ).ret 0 candsR).ret with
    | none =>
      simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]
      refine ⟨(fun W h ↦ by cases h), fun _ lIdx' hlp' rIdx' hrp' hpL' hpR' hhL' hhR' _ ↦ ?_,
        (fun h ↦ by cases h)⟩
      have hnoneR := hR_none hresR (candsR[rIdx']'hrp') (List.getElem_mem hrp') hpR'
      have h2R := (hitsTwoChildren_iff_filter_ge_two hmid hμ_sub
        ((hcandsR _ (List.getElem_mem hrp')).2 hpR').2.2).mp hhR'
      simp only [Bool.false_eq_true, ↓reduceIte] at hnoneR; omega
    | some valR =>
      rcases valR with ⟨rIdx, UR, repsR⟩
      obtain ⟨kR, hkR, hrIdx_eq, hgetR, hpR, _, hrepsR_spec, hrepsR_2⟩ :=
        hR_some rIdx UR repsR hresR
      simp only [Nat.zero_add] at hrIdx_eq; subst hrIdx_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hpR hrepsR_spec
      have hUR_mem : UR ∈ candsR := hgetR ▸ List.getElem_mem hkR
      obtain ⟨hUR_basic, hUR_arc_all⟩ := hcandsR UR hUR_mem
      obtain ⟨_, _, hUR_mlt⟩ := hUR_arc_all hpR
      have hUR_hits2 : HitsTwoChildren μ UR UR.leftMap := by
        rw [hitsTwoChildren_iff_filter_ge_two hmid hμ_sub hUR_mlt]
        have hflt : (List.range μ.children.length).filter (fun ci ↦ decide (∃ y, y < UR.numLeaves ∧
              optAt (childIndexArrayM mid.numLeaves μ).ret (UR.leftMap.getD y 0) = some ci)) =
            (List.range μ.children.length).filter fun ci ↦ (optAt repsR ci).isSome := by
          refine List.filter_congr fun ci hci ↦ ?_
          have hiff := (hrepsR_spec ci (List.mem_range.mp hci)).2
          cases hopt : (optAt repsR ci).isSome
          · simp only [decide_eq_false_iff_not]
            intro h; have := hiff.mp h; rw [hopt] at this; cases this
          · simp only [decide_eq_true_eq]; exact hiff.mpr hopt
        rw [hflt]; exact hrepsR_2
      obtain ⟨hsh_len, _, hsh_comp, _, _⟩ := collectSharedM_spec μ.children.length repsL repsR
      have hsh_hit : ∀ c, ChildHit μ UL UL.rightMap c → ChildHit μ UR UR.leftMap c →
          ∃ yL yR, (c, yL, yR) ∈ (collectSharedM μ.children.length repsL repsR).ret :=
        fun c hcL hcR ↦ by
          obtain ⟨hc_lt, yL0, hyL0, hmemL⟩ := hcL
          obtain ⟨_, yR0, hyR0, hmemR⟩ := hcR
          have hsL : (optAt repsL c).isSome = true := (hrepsL_spec c hc_lt).2.mp
            ⟨yL0, hyL0, (childIndexArrayM_some_iff hmid hμ_sub _ (hUL_mlt yL0 hyL0) c).mpr
              ⟨hc_lt, hmemL⟩⟩
          have hsR : (optAt repsR c).isSome = true := (hrepsR_spec c hc_lt).2.mp
            ⟨yR0, hyR0, (childIndexArrayM_some_iff hmid hμ_sub _ (hUR_mlt yR0 hyR0) c).mpr
              ⟨hc_lt, hmemR⟩⟩
          cases hoptL : optAt repsL c with
          | none => rw [hoptL] at hsL; cases hsL
          | some yL =>
            cases hoptR : optAt repsR c with
            | none => rw [hoptR] at hsR; cases hsR
            | some yR => exact ⟨yL, yR, hsh_comp c hc_lt yL yR hoptL hoptR⟩
      simp only [Cslib.Algorithms.Lean.TimeM.ret_bind]
      by_cases hk2 : (collectSharedM μ.children.length repsL repsR).ret.length < 2
      · simp only [hk2, ↓reduceIte, Cslib.Algorithms.Lean.TimeM.ret_pure]
        refine ⟨(fun W h ↦ by cases h),
          fun _ lIdx' hlp' rIdx' hrp' hpL' hpR' hhL' hhR'
            ⟨c₁, c₂, hcne, hL1, hR1, hL2, hR2⟩ ↦ ?_,
          (fun h ↦ by cases h)⟩
        have heqL : lIdx' = lIdx :=
          huniqL lIdx' lIdx hlp' hkL hpL' (hgetL ▸ hpL) hhL' (hgetL ▸ hUL_hits2)
        have heqR : rIdx' = rIdx :=
          huniqR rIdx' rIdx hrp' hkR hpR' (hgetR ▸ hpR) hhR' (hgetR ▸ hUR_hits2)
        subst heqL; subst heqR
        rw [hgetL] at hL1 hL2; rw [hgetR] at hR1 hR2
        obtain ⟨yL1, yR1, hm1⟩ := hsh_hit c₁ hL1 hR1
        obtain ⟨yL2, yR2, hm2⟩ := hsh_hit c₂ hL2 hR2
        obtain ⟨a, ha, hae⟩ := List.mem_iff_getElem.mp hm1
        obtain ⟨b, hb, hbe⟩ := List.mem_iff_getElem.mp hm2
        have hab : a ≠ b := fun h ↦ hcne (by
          have h1 := congrArg Prod.fst hae
          have h2 := congrArg Prod.fst hbe
          subst h; exact h1.symm.trans h2)
        omega
      · simp only [hk2, ↓reduceIte, Cslib.Algorithms.Lean.TimeM.ret_bind]
        obtain ⟨hszL, hszR, hszM, hprops, hstrM, hinjL, hinjR⟩ :=
          shared_arrays_props hmid hμ hUL_mlt hUR_mlt
            (fun ci hci y hy ↦ (hrepsL_spec ci hci).1 y hy)
            (fun ci hci y hy ↦ (hrepsR_spec ci hci).1 y hy)
        have hltL : ∀ idx (h : idx < (collectSharedM μ.children.length repsL repsR).ret.length),
            (((collectSharedM μ.children.length repsL repsR).ret.map fun t ↦ t.2.1).toArray[idx]'(
              hszL.symm ▸ h)) < UL.numLeaves := fun idx h ↦ by
          have := (hprops idx h).2.2.2.1; simpa [Array.getD, hszL, h] using this
        have hltR : ∀ idx (h : idx < (collectSharedM μ.children.length repsL repsR).ret.length),
            (((collectSharedM μ.children.length repsL repsR).ret.map fun t ↦ t.2.2).toArray[idx]'(
              hszR.symm ▸ h)) < UR.numLeaves := fun idx h ↦ by
          have := (hprops idx h).2.2.2.2.1; simpa [Array.getD, hszR, h] using this
        obtain ⟨hnull_sp, hne_sp, _⟩ := buildPNodeChildM_inter_aux UL UR _ _ _ hUL_basic hUR_basic
          hszL hszR hltL hltR hinjL hinjR
        cases hnull : (pqIntersectFinM
          (projMapFinM UL.numLeaves (collectSharedM μ.children.length repsL repsR).ret.length
            ((collectSharedM μ.children.length repsL repsR).ret.map fun t ↦ t.2.1).toArray
            UL.tree).ret
          (projMapFinM UR.numLeaves (collectSharedM μ.children.length repsL repsR).ret.length
            ((collectSharedM μ.children.length repsL repsR).ret.map fun t ↦ t.2.2).toArray
            UR.tree).ret).ret.isNull with
        | true =>
          simp only [↓reduceIte, Cslib.Algorithms.Lean.TimeM.ret_pure]
          refine ⟨(fun W h ↦ by cases h), (fun h ↦ by cases h), fun _ ↦ ?_⟩
          refine ⟨lIdx, hkL, rIdx, hkR, _, _, _, _,
            hgetL ▸ hpL, hgetR ▸ hpR, by omega, hszL, hszR, hszM, fun idx hidx ↦ ?_, hstrM, ?_⟩
          · rw [hgetL, hgetR]
            exact ⟨(hprops idx hidx).2.2.2.1, (hprops idx hidx).2.2.2.2.1,
              (hprops idx hidx).2.2.2.2.2⟩
          · rw [hgetL, hgetR]; exact hnull_sp hnull
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Cslib.Algorithms.Lean.TimeM.ret_bind,
            Cslib.Algorithms.Lean.TimeM.ret_pure]
          obtain ⟨hcan, hne, hperm, harcL, harcR, hrep⟩ := hne_sp hnull
          refine ⟨fun W hW ↦ ?_, (fun h ↦ by cases h), (fun h ↦ by cases h)⟩
          cases hW
          refine ⟨⟨hcan, hne, hperm⟩, by dsimp only; omega, hsh_len, rfl, rfl, hkL, hkR,
            hgetL ▸ hpL, hgetR ▸ hpR, hszL, hszR, hszM,
            by dsimp only; rw [hgetL]; exact harcL,
            by dsimp only; rw [hgetR]; exact harcR,
            fun idx hidx ↦ by
              dsimp only; rw [hgetL, hgetR]
              exact ⟨(hprops idx hidx).2.2.2.1, (hprops idx hidx).2.2.2.2.1,
                (hprops idx hidx).2.2.2.2.2⟩,
            hstrM,
            fun c hcL hcR ↦ by
              dsimp only at hcL hcR ⊢
              rw [hgetL] at hcL; rw [hgetR] at hcR
              obtain ⟨yL, yR, hmem⟩ := hsh_hit c hcL hcR
              obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
              exact ⟨idx, hidx, by rw [(hprops idx hidx).2.2.1, heq]⟩,
            fun l ↦ by dsimp only; rw [hgetL, hgetR]; exact hrep l⟩

end Papers.arxiv_2502_16621
