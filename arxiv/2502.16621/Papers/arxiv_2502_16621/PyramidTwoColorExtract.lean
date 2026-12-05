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

public import Papers.arxiv_2502_16621.PyramidTwoColorDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variable Offsets and Per-Cell Edge Extraction for Pyramid 2-Coloring

This module proves duplicate-freeness of `PQTree.binaryNodes`, the variable-offset specification
`buildVarOffsetsM_spec`, and the bottom-up per-child, per-Q-node, and per-parent edge extraction
specifications used by `PyramidTwoColor.lean`.

## Main definitions

* `cellBinCount`, `cellNodeCountSum`: per-cell binary-node and total-node-count totals.
* `ValidPyramidEdge`: exact semantic invariant of every raw signed edge emitted by
  `extractRawEdgesM`.

## Main results

* `PQTree.binaryNodes_nodup`: `T.binaryNodes` is duplicate-free on canonical subtrees.
* `buildVarOffsetsM_spec`: exact variable offsets, disjointness across nodes, and linear-in-pyramid
  time bound.
* `extractEdgesForParentListM_spec`: soundness, completeness, edge-count, and time bounds for
  per-cell parent-list edge extraction.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Duplicate-Freeness of `PQTree.binaryNodes` -/

/-- `T.binaryNodes` is duplicate-free when `T` is a canonical subtree. -/
theorem PQTree.binaryNodes_nodup {α : Type*} {T : PQTree α}
    (hnd : T.leavesList.Nodup) (hcan : T.IsCanonicalSubtree) : T.binaryNodes.Nodup := by
  match T with
  | .null => exact absurd hcan not_isCanonicalSubtree_null
  | .empty => exact absurd hcan not_isCanonicalSubtree_empty
  | .leaf _ => simp [PQTree.binaryNodes_leaf]
  | .pNode cs =>
    rw [PQTree.binaryNodes_pNode, List.nodup_append]
    rw [PQTree.isCanonicalSubtree_pNode] at hcan
    rw [PQTree.leavesList_pNode] at hnd
    have hflat : ∀ ds : List (PQTree α),
        (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.pNode cs)) →
        (ds.flatMap PQTree.leavesList).Nodup →
        (∀ c ∈ ds, c.IsCanonicalSubtree) →
        (ds.flatMap PQTree.binaryNodes).Nodup := by
      intro ds hsz hnd' hc'
      induction ds with
      | nil => simp
      | cons c rest ih =>
        rw [List.flatMap_cons, List.nodup_append] at hnd' ⊢
        refine ⟨binaryNodes_nodup hnd'.1 (hc' c List.mem_cons_self),
          ih (fun x hx ↦ hsz x (List.mem_cons_of_mem _ hx)) hnd'.2.1
            (fun x hx ↦ hc' x (List.mem_cons_of_mem _ hx)), ?_⟩
        intro a ha b hb hab
        subst hab
        rw [PQTree.mem_binaryNodes_iff] at ha
        rw [List.mem_flatMap] at hb
        obtain ⟨c₂, hc₂, ha₂⟩ := hb
        rw [PQTree.mem_binaryNodes_iff] at ha₂
        have hpos := PQTree.length_leavesList_pos_of_isNonNullSubtree a
          (ha.1.isCanonicalSubtree (hc' c List.mem_cons_self)).isNonNullSubtree
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hpos
        exact hnd'.2.2 x (ha.1.leavesList_subset x hx) x
          (List.mem_flatMap.mpr ⟨c₂, hc₂, ha₂.1.leavesList_subset x hx⟩) rfl
    refine ⟨by split_ifs <;> simp, hflat cs (fun c hc ↦ by
      have := List.sizeOf_lt_of_mem hc; simp only [PQTree.pNode.sizeOf_spec]; omega) hnd hcan.2,
      fun a ha b hb hab ↦ ?_⟩
    subst hab
    split_ifs at ha with h2
    · rw [List.mem_singleton] at ha; subst ha
      rw [List.mem_flatMap] at hb
      obtain ⟨c, hc, hmem⟩ := hb
      have hsub := ((PQTree.mem_binaryNodes_iff c _).mp hmem).1
      have h1 := hsub.sizeOf_le
      have h2' := List.sizeOf_lt_of_mem hc
      simp only [PQTree.pNode.sizeOf_spec] at h1
      omega
    · exact absurd ha List.not_mem_nil
  | .qNode cs =>
    rw [PQTree.binaryNodes_qNode, List.nodup_append]
    rw [PQTree.isCanonicalSubtree_qNode] at hcan
    rw [PQTree.leavesList_qNode] at hnd
    have hflat : ∀ ds : List (PQTree α),
        (∀ c ∈ ds, sizeOf c < sizeOf (PQTree.qNode cs)) →
        (ds.flatMap PQTree.leavesList).Nodup →
        (∀ c ∈ ds, c.IsCanonicalSubtree) →
        (ds.flatMap PQTree.binaryNodes).Nodup := by
      intro ds hsz hnd' hc'
      induction ds with
      | nil => simp
      | cons c rest ih =>
        rw [List.flatMap_cons, List.nodup_append] at hnd' ⊢
        refine ⟨binaryNodes_nodup hnd'.1 (hc' c List.mem_cons_self),
          ih (fun x hx ↦ hsz x (List.mem_cons_of_mem _ hx)) hnd'.2.1
            (fun x hx ↦ hc' x (List.mem_cons_of_mem _ hx)), ?_⟩
        intro a ha b hb hab
        subst hab
        rw [PQTree.mem_binaryNodes_iff] at ha
        rw [List.mem_flatMap] at hb
        obtain ⟨c₂, hc₂, ha₂⟩ := hb
        rw [PQTree.mem_binaryNodes_iff] at ha₂
        have hpos := PQTree.length_leavesList_pos_of_isNonNullSubtree a
          (ha.1.isCanonicalSubtree (hc' c List.mem_cons_self)).isNonNullSubtree
        obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hpos
        exact hnd'.2.2 x (ha.1.leavesList_subset x hx) x
          (List.mem_flatMap.mpr ⟨c₂, hc₂, ha₂.1.leavesList_subset x hx⟩) rfl
    refine ⟨by split_ifs <;> simp, hflat cs (fun c hc ↦ by
      have := List.sizeOf_lt_of_mem hc; simp only [PQTree.qNode.sizeOf_spec]; omega) hnd hcan.2,
      fun a ha b hb hab ↦ ?_⟩
    subst hab
    split_ifs at ha with h3
    · rw [List.mem_singleton] at ha; subst ha
      rw [List.mem_flatMap] at hb
      obtain ⟨c, hc, hmem⟩ := hb
      have hsub := ((PQTree.mem_binaryNodes_iff c _).mp hmem).1
      have h1 := hsub.sizeOf_le
      have h2' := List.sizeOf_lt_of_mem hc
      simp only [PQTree.qNode.sizeOf_spec] at h1
      omega
    · exact absurd ha List.not_mem_nil
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := hsz c List.mem_cons_self
    first | (simp only [PQTree.pNode.sizeOf_spec] at hlt ⊢; exact hlt)
          | (simp only [PQTree.qNode.sizeOf_spec] at hlt ⊢; exact hlt)

/-! ### Variable Offset Assignment Specification (`buildVarOffsetsM_spec`) -/

/-- Total number of binary nodes across all pyramid nodes in a cell list. -/
def cellBinCount (nodes : List PyramidNode) : ℕ :=
  (nodes.map fun N ↦ N.tree.binaryNodes.length).sum

/-- Equation lemma for `cellBinCount`. -/
theorem cellBinCount_eq (nodes : List PyramidNode) :
    cellBinCount nodes = (nodes.map fun N ↦ N.tree.binaryNodes.length).sum := by rfl

/-- Total `nodeCount` across all pyramid nodes in a cell list. -/
def cellNodeCountSum (nodes : List PyramidNode) : ℕ :=
  (nodes.map fun N ↦ N.tree.nodeCount).sum

/-- Equation lemma for `cellNodeCountSum`. -/
theorem cellNodeCountSum_eq (nodes : List PyramidNode) :
    cellNodeCountSum nodes = (nodes.map fun N ↦ N.tree.nodeCount).sum := by rfl

/-- Helper: `Array.push` lookup for `getD`. -/
private theorem array_push_getD {α : Type*} (a : Array α) (v d : α) (i : ℕ) :
    (a.push v).getD i d = if i < a.size then a.getD i d else if i = a.size then v else d := by
  change (if h : i < (a.push v).size then (a.push v)[i] else d) =
    if i < a.size then (if h : i < a.size then a[i] else d) else if i = a.size then v else d
  by_cases h1 : i < a.size
  · have hlt : i < (a.push v).size := by simp; omega
    simp only [h1, hlt, ↓reduceDIte, ↓reduceIte, Array.getElem_push_lt]
  · by_cases h2 : i = a.size
    · subst h2
      have hlt : a.size < (a.push v).size := by simp
      simp only [h1, hlt, ↓reduceDIte, ↓reduceIte, Array.getElem_push_eq]
    · have hge : ¬ i < (a.push v).size := by simp; omega
      simp only [h1, h2, hge, ↓reduceDIte, ↓reduceIte]

/-- Exact specification and linear time bound of `buildCellOffsetsM`. -/
theorem buildCellOffsetsM_spec (nodes : List PyramidNode) (acc : Array ℕ) (curOff : ℕ) :
    let res := (buildCellOffsetsM nodes acc curOff).ret
    res.1.size = acc.size + nodes.length ∧
    (∀ i, i < acc.size → res.1.getD i 0 = acc.getD i 0) ∧
    (∀ j, j < nodes.length →
      res.1.getD (acc.size + j) 0 =
        curOff + ((nodes.take j).map fun N ↦ N.tree.binaryNodes.length).sum) ∧
    res.2 = curOff + cellBinCount nodes ∧
    (buildCellOffsetsM nodes acc curOff).time ≤ nodes.length + 2 * cellNodeCountSum nodes := by
  induction nodes generalizing acc curOff with
  | nil =>
    rw [buildCellOffsetsM_nil, cellBinCount_eq, cellNodeCountSum_eq]
    simp
  | cons N rest ih =>
    rw [buildCellOffsetsM_cons, cellBinCount_eq, cellNodeCountSum_eq]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Cslib.Algorithms.Lean.TimeM.ret_bind,
      Cslib.Algorithms.Lean.TimeM.time_bind, stepTick_time]
    have hbn := PQTree.binaryNodesM_spec N.tree
    rw [hbn.1]
    obtain ⟨hsz, hpre, hj, hnext, ht⟩ := ih (acc.push curOff) (curOff + N.tree.binaryNodes.length)
    rw [cellBinCount_eq] at hnext
    rw [cellNodeCountSum_eq] at ht
    have hps : (acc.push curOff).size = acc.size + 1 := by simp
    refine ⟨by omega, fun i hi ↦ ?_, fun j hj' ↦ ?_, by omega, by omega⟩
    · rw [hpre i (by omega), array_push_getD]
      simp [hi]
    · cases j with
      | zero =>
        rw [Nat.add_zero, hpre acc.size (by omega), array_push_getD]
        simp
      | succ j' =>
        have hidx : acc.size + (j' + 1) = (acc.push curOff).size + j' := by omega
        rw [hidx, hj j' (by omega)]
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

/-- Helper: `Array.set!` lookup for `Array (Array ℕ)` on an in-bounds `k × k` grid. -/
private theorem offs_set_getD {k : ℕ} (arr : Array (Array ℕ)) (hsz : arr.size = k * k)
    {l r a b : ℕ} (hl : l < k) (hr : r < k) (ha : a < k) (hb : b < k) (v : Array ℕ) :
    ((arr.set! (l * k + r) v)[a * k + b]?).getD #[] =
      if a = l ∧ b = r then v else (arr[a * k + b]?).getD #[] := by
  have hlr : l * k + r < arr.size := by rw [hsz]; nlinarith
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : a = l ∧ b = r
  · obtain ⟨rfl, rfl⟩ := h
    simp [hlr]
  · have hne : l * k + r ≠ a * k + b := by
      intro heq
      have hle : l = a := by
        by_contra hne'
        rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt <;> nlinarith
      exact h ⟨hle.symm, by nlinarith⟩
    simp [h, hne]

/-- Exact specification, variable-interval disjointness, and time bound of `buildVarOffsetsM`. -/
theorem buildVarOffsetsM_spec (k : ℕ) (cells : Array (List PyramidNode)) :
    let (offs, totalVars) := (buildVarOffsetsM k cells).ret
    offs.size = k * k ∧
    (∀ l r, l ≤ r → r < k →
      let arr := (offs[l * k + r]?).getD #[]
      let nodes := cellAt k cells l r
      arr.size = nodes.length ∧
      ∀ (i : ℕ) (hi : i < nodes.length),
        arr.getD i 0 + (nodes[i]'hi).tree.binaryNodes.length ≤ totalVars) ∧
    (∀ l₁ r₁ l₂ r₂, l₁ ≤ r₁ → r₁ < k → l₂ ≤ r₂ → r₂ < k →
      ∀ (i₁ : ℕ) (hi₁ : i₁ < (cellAt k cells l₁ r₁).length)
        (i₂ : ℕ) (hi₂ : i₂ < (cellAt k cells l₂ r₂).length),
        (l₁ ≠ l₂ ∨ r₁ ≠ r₂ ∨ i₁ ≠ i₂) →
        let o₁ := ((offs[l₁ * k + r₁]?).getD #[]).getD i₁ 0
        let o₂ := ((offs[l₂ * k + r₂]?).getD #[]).getD i₂ 0
        o₁ + ((cellAt k cells l₁ r₁)[i₁]'hi₁).tree.binaryNodes.length ≤ o₂ ∨
        o₂ + ((cellAt k cells l₂ r₂)[i₂]'hi₂).tree.binaryNodes.length ≤ o₁) ∧
    totalVars = ((List.range k).map fun l ↦
      ((List.range (k - l)).map fun d ↦ cellBinCount (cellAt k cells l (l + d))).sum).sum ∧
    (buildVarOffsetsM k cells).time ≤
      3 * k * k + 1 + 2 * ((List.range k).map fun l ↦
        ((List.range (k - l)).map fun d ↦
          (cellAt k cells l (l + d)).length +
            cellNodeCountSum (cellAt k cells l (l + d))).sum).sum := by
  have htake_le : ∀ (nodes : List PyramidNode) (i : ℕ) (hi : i < nodes.length),
      ((nodes.take i).map fun N ↦ N.tree.binaryNodes.length).sum +
        (nodes[i]'hi).tree.binaryNodes.length ≤ cellBinCount nodes := by
    intro nodes i hi
    rw [cellBinCount_eq]
    have hsp : nodes = nodes.take i ++ (nodes[i]'hi) :: nodes.drop (i + 1) := by
      have h1 := (List.take_append_drop i nodes).symm
      rw [List.drop_eq_getElem_cons hi] at h1; exact h1
    conv_rhs => rw [hsp]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega
  have htake_ord : ∀ (nodes : List PyramidNode) (i j : ℕ) (hi : i < nodes.length)
      (hj : j < nodes.length), i < j →
      ((nodes.take i).map fun N ↦ N.tree.binaryNodes.length).sum +
        (nodes[i]'hi).tree.binaryNodes.length ≤
      ((nodes.take j).map fun N ↦ N.tree.binaryNodes.length).sum := by
    intro nodes i j hi hj hij
    have hsp : nodes.take j = nodes.take i ++ (nodes[i]'hi) :: ((nodes.take j).drop (i + 1)) := by
      have h1 := (List.take_append_drop i (nodes.take j)).symm
      rw [List.take_take, Nat.min_eq_left (by omega)] at h1
      have hlt : i < (nodes.take j).length := by rw [List.length_take]; omega
      rw [List.drop_eq_getElem_cons hlt, List.getElem_take] at h1
      exact h1
    conv_rhs => rw [hsp]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega
  let CellInv : Array (Array ℕ) → ℕ → (ℕ → ℕ → Prop) → Prop := fun offs curOff Done ↦
    offs.size = k * k ∧
    (∀ l r, l ≤ r → r < k → Done l r →
      let arr := (offs[l * k + r]?).getD #[]
      let nodes := cellAt k cells l r
      arr.size = nodes.length ∧
      (∀ (i : ℕ) (hi : i < nodes.length),
        arr.getD i 0 + (nodes[i]'hi).tree.binaryNodes.length ≤ curOff) ∧
      (∀ (i₁ i₂ : ℕ) (hi₁ : i₁ < nodes.length) (hi₂ : i₂ < nodes.length), i₁ < i₂ →
        arr.getD i₁ 0 + (nodes[i₁]'hi₁).tree.binaryNodes.length ≤ arr.getD i₂ 0)) ∧
    (∀ l₁ r₁ l₂ r₂, l₁ ≤ r₁ → r₁ < k → l₂ ≤ r₂ → r₂ < k →
      Done l₁ r₁ → Done l₂ r₂ → (l₁ < l₂ ∨ (l₁ = l₂ ∧ r₁ < r₂)) →
      ∀ (i₁ : ℕ) (hi₁ : i₁ < (cellAt k cells l₁ r₁).length)
        (i₂ : ℕ) (hi₂ : i₂ < (cellAt k cells l₂ r₂).length),
        ((offs[l₁ * k + r₁]?).getD #[]).getD i₁ 0 +
          ((cellAt k cells l₁ r₁)[i₁]'hi₁).tree.binaryNodes.length ≤
        ((offs[l₂ * k + r₂]?).getD #[]).getD i₂ 0)
  let P_out : ℕ → (Array (Array ℕ) × ℕ) → Prop := fun m st ↦
    CellInv st.1 st.2 (fun l _ ↦ l < m) ∧
    st.2 = ((List.range m).map fun l ↦
      ((List.range (k - l)).map fun d ↦ cellBinCount (cellAt k cells l (l + d))).sum).sum
  let bnd_out : ℕ → ℕ := fun l ↦
    (k - l) + ((List.range (k - l)).map fun d ↦
      (cellAt k cells l (l + d)).length + 2 * cellNodeCountSum (cellAt k cells l (l + d))).sum
  have hP0 : P_out 0 (Array.replicate (k * k) #[], 0) :=
    ⟨⟨Array.size_replicate, fun _ _ _ _ h ↦ by omega, fun _ _ _ _ _ _ _ _ h ↦ by omega⟩, by simp⟩
  have houter := scanRangeM_time_le
    (fun l st ↦
      scanRangeM
        (fun d st' ↦ do
          let r := l + d
          let nodes := (cells[l * k + r]?).getD []
          let (nodeOffs, nextOff) ← buildCellOffsetsM nodes #[] st'.2
          pure (st'.1.set! (l * k + r) nodeOffs, nextOff))
        0 (k - l) st)
    P_out bnd_out 0 k (Array.replicate (k * k) #[], 0) hP0 fun l st _ hlk hPl ↦ by
      simp only [Nat.zero_add] at hlk
      let P_in : ℕ → (Array (Array ℕ) × ℕ) → Prop := fun m st' ↦
        CellInv st'.1 st'.2 (fun a b ↦ a < l ∨ (a = l ∧ b < l + m)) ∧
        st'.2 = st.2 + ((List.range m).map fun d ↦ cellBinCount (cellAt k cells l (l + d))).sum
      let bnd_in : ℕ → ℕ := fun d ↦
        (cellAt k cells l (l + d)).length + 2 * cellNodeCountSum (cellAt k cells l (l + d))
      have hPin0 : P_in 0 st := by
        refine ⟨⟨hPl.1.1, fun a b hab hbk hd ↦ ?_,
            fun a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hd₁ hd₂ hlt ↦ ?_⟩,
          by simp⟩
        · have hal : a < l := by
            rcases hd with h | ⟨rfl, h⟩
            · exact h
            · omega
          exact hPl.1.2.1 a b hab hbk hal
        · have h1 : a₁ < l := by
            rcases hd₁ with h | ⟨rfl, h⟩
            · exact h
            · omega
          have h2 : a₂ < l := by
            rcases hd₂ with h | ⟨rfl, h⟩
            · exact h
            · omega
          exact hPl.1.2.2 a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ h1 h2 hlt
      have hinner := scanRangeM_time_le
        (fun d st' ↦ do
          let r := l + d
          let nodes := (cells[l * k + r]?).getD []
          let (nodeOffs, nextOff) ← buildCellOffsetsM nodes #[] st'.2
          pure (st'.1.set! (l * k + r) nodeOffs, nextOff))
        P_in bnd_in 0 (k - l) st hPin0 fun d st' _ hd hPd ↦ by
          simp only [Nat.zero_add] at hd
          have hldk : l + d < k := by omega
          have hcell := buildCellOffsetsM_spec (cellAt k cells l (l + d)) #[] st'.2
          dsimp only at hcell
          obtain ⟨hsz_n, _, hj_n, hnext_n, ht_n⟩ := hcell
          simp only [Array.size_empty, Nat.zero_add] at hsz_n hj_n
          have hbind_r : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
              (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).ret = (f m.ret).ret :=
            fun _ _ ↦ rfl
          have hbind_t : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
              (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).time = m.time + (f m.ret).time :=
            fun _ _ ↦ rfl
          have hpure_t : ∀ {α : Type} (v : α),
              (pure v : Cslib.Algorithms.Lean.TimeM ℕ α).time = 0 := fun _ ↦ rfl
          refine ⟨?_, ?_⟩
          · dsimp only [P_in]
            rw [hbind_r]
            simp only [← cellAt_eq, Cslib.Algorithms.Lean.TimeM.ret_pure]
            rw [hnext_n]
            refine ⟨⟨by rw [Array.size_set!, hPd.1.1], fun a b hab hbk hd' ↦ ?_,
                fun a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hd₁ hd₂ hlt i₁ hi₁ i₂ hi₂ ↦ ?_⟩, ?_⟩
            · rw [offs_set_getD st'.1 hPd.1.1 hlk hldk (by omega) hbk]
              by_cases heq : a = l ∧ b = l + d
              · obtain ⟨rfl, rfl⟩ := heq
                simp only [and_self, ↓reduceIte]
                refine ⟨hsz_n, fun i hi ↦ ?_, fun i₁ i₂ hi₁ hi₂ hlt ↦ ?_⟩
                · rw [hj_n i hi]
                  have := htake_le (cellAt k cells a (a + d)) i hi; omega
                · rw [hj_n i₁ hi₁, hj_n i₂ hi₂]
                  have := htake_ord (cellAt k cells a (a + d)) i₁ i₂ hi₁ hi₂ hlt; omega
              · simp only [heq, ↓reduceIte]
                have hd_old : a < l ∨ (a = l ∧ b < l + d) := by
                  rcases hd' with h | ⟨rfl, h⟩
                  · exact Or.inl h
                  · refine Or.inr ⟨rfl, ?_⟩
                    by_contra hge
                    exact heq ⟨rfl, by omega⟩
                obtain ⟨hs, hle, hord⟩ := hPd.1.2.1 a b hab hbk hd_old
                exact ⟨hs, fun i hi ↦ by have := hle i hi; omega, hord⟩
            · rw [offs_set_getD st'.1 hPd.1.1 hlk hldk (by omega) hb₁,
                offs_set_getD st'.1 hPd.1.1 hlk hldk (by omega) hb₂]
              by_cases heq2 : a₂ = l ∧ b₂ = l + d
              · obtain ⟨rfl, rfl⟩ := heq2
                have hne1 : ¬ (a₁ = a₂ ∧ b₁ = a₂ + d) := by
                  rintro ⟨rfl, rfl⟩; omega
                simp only [hne1, and_self, ↓reduceIte]
                have hd1_old : a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < a₂ + d) := by
                  rcases hd₁ with h | ⟨rfl, h⟩
                  · exact Or.inl h
                  · refine Or.inr ⟨rfl, ?_⟩; omega
                have h1_le := (hPd.1.2.1 a₁ b₁ ha₁ hb₁ hd1_old).2.1 i₁ hi₁
                rw [hj_n i₂ hi₂]
                omega
              · have hne1 : ¬ (a₁ = l ∧ b₁ = l + d) := by
                  rintro ⟨rfl, rfl⟩
                  rcases hd₂ with h | ⟨rfl, h⟩
                  · omega
                  · rcases hlt with h' | ⟨_, h'⟩ <;> omega
                simp only [hne1, heq2, ↓reduceIte]
                have hd1_old : a₁ < l ∨ (a₁ = l ∧ b₁ < l + d) := by
                  rcases hd₁ with h | ⟨rfl, h⟩
                  · exact Or.inl h
                  · exact Or.inr ⟨rfl, by by_contra hge; exact hne1 ⟨rfl, by omega⟩⟩
                have hd2_old : a₂ < l ∨ (a₂ = l ∧ b₂ < l + d) := by
                  rcases hd₂ with h | ⟨rfl, h⟩
                  · exact Or.inl h
                  · exact Or.inr ⟨rfl, by by_contra hge; exact heq2 ⟨rfl, by omega⟩⟩
                exact hPd.1.2.2 a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hd1_old hd2_old hlt i₁ hi₁ i₂ hi₂
            · rw [hPd.2, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton]
              omega
          · rw [hbind_t]
            dsimp only
            rw [hpure_t, add_zero, ← cellAt_eq]
            exact ht_n
      refine ⟨?_, by simpa only [bnd_out, bnd_in, Nat.zero_add] using hinner.2⟩
      obtain ⟨hCi, htot⟩ := hinner.1
      simp only [Nat.zero_add] at hCi htot
      have hdone_iff : ∀ a b, a ≤ b → b < k → ((a < l ∨ (a = l ∧ b < l + (k - l))) ↔ a < l + 1) :=
        fun a b _ hbk ↦ by constructor <;> intro h <;> omega
      refine ⟨⟨hCi.1, fun a b hab hbk ha ↦ hCi.2.1 a b hab hbk ((hdone_iff a b hab hbk).mpr ha),
        fun a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ h1 h2 hlt ↦
          hCi.2.2 a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ ((hdone_iff a₁ b₁ ha₁ hb₁).mpr h1)
            ((hdone_iff a₂ b₂ ha₂ hb₂).mpr h2) hlt⟩, ?_⟩
      rw [htot, hPl.2, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
  have hbind_t : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
      (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).time = m.time + (f m.ret).time :=
    fun _ _ ↦ rfl
  have hst_t : (stepTicks (k * k + 1)).time = k * k + 1 := rfl
  have hret_eq : (buildVarOffsetsM k cells).ret =
      (scanRangeM
        (fun l st ↦
          scanRangeM
            (fun d st' ↦ do
              let r := l + d
              let nodes := (cells[l * k + r]?).getD []
              let (nodeOffs, nextOff) ← buildCellOffsetsM nodes #[] st'.2
              pure (st'.1.set! (l * k + r) nodeOffs, nextOff))
            0 (k - l) st)
        0 k (Array.replicate (k * k) #[], 0)).ret := by
    rw [buildVarOffsetsM_eq]; rfl
  have ht_eq : (buildVarOffsetsM k cells).time = k * k + 1 +
      (scanRangeM
        (fun l st ↦
          scanRangeM
            (fun d st' ↦ do
              let r := l + d
              let nodes := (cells[l * k + r]?).getD []
              let (nodeOffs, nextOff) ← buildCellOffsetsM nodes #[] st'.2
              pure (st'.1.set! (l * k + r) nodeOffs, nextOff))
            0 (k - l) st)
        0 k (Array.replicate (k * k) #[], 0)).time := by
    rw [buildVarOffsetsM_eq, hbind_t, hst_t]
  dsimp only
  rw [ht_eq]
  obtain ⟨hP, ht⟩ := houter
  rw [← hret_eq] at hP
  simp only [Nat.zero_add] at hP ht
  refine ⟨hP.1.1, fun l r hlr hrk ↦ ⟨(hP.1.2.1 l r hlr hrk (by omega)).1,
      (hP.1.2.1 l r hlr hrk (by omega)).2.1⟩,
    fun l₁ r₁ l₂ r₂ h1 hr1 h2 hr2 i₁ hi₁ i₂ hi₂ hne ↦ ?_, hP.2, ?_⟩
  · by_cases hl : l₁ < l₂
    · exact Or.inl (hP.1.2.2 l₁ r₁ l₂ r₂ h1 hr1 h2 hr2 (by omega) (by omega) (Or.inl hl)
        i₁ hi₁ i₂ hi₂)
    · by_cases hl' : l₂ < l₁
      · exact Or.inr (hP.1.2.2 l₂ r₂ l₁ r₁ h2 hr2 h1 hr1 (by omega) (by omega) (Or.inl hl')
          i₂ hi₂ i₁ hi₁)
      · have hleq : l₁ = l₂ := by omega
        subst hleq
        by_cases hr : r₁ < r₂
        · exact Or.inl (hP.1.2.2 l₁ r₁ l₁ r₂ h1 hr1 h2 hr2 (by omega) (by omega)
            (Or.inr ⟨rfl, hr⟩) i₁ hi₁ i₂ hi₂)
        · by_cases hr' : r₂ < r₁
          · exact Or.inr (hP.1.2.2 l₁ r₂ l₁ r₁ h2 hr2 h1 hr1 (by omega) (by omega)
              (Or.inr ⟨rfl, hr'⟩) i₂ hi₂ i₁ hi₁)
          · have hreq : r₁ = r₂ := by omega
            subst hreq
            have hi_ne : i₁ ≠ i₂ := by
              rcases hne with h | h | h
              · exact absurd rfl h
              · exact absurd rfl h
              · exact h
            rcases Nat.lt_or_gt_of_ne hi_ne with hlt | hgt
            · exact Or.inl ((hP.1.2.1 l₁ r₁ h1 hr1 (by omega)).2.2 i₁ i₂ hi₁ hi₂ hlt)
            · exact Or.inr ((hP.1.2.1 l₁ r₁ h1 hr1 (by omega)).2.2 i₂ i₁ hi₂ hi₁ hgt)
  · have hsum_bnd : ((List.range k).map bnd_out).sum ≤
        k * k + 2 * ((List.range k).map fun l ↦
          ((List.range (k - l)).map fun d ↦
            (cellAt k cells l (l + d)).length +
              cellNodeCountSum (cellAt k cells l (l + d))).sum).sum := by
      have hgen : ∀ ls : List ℕ, (ls.map bnd_out).sum ≤
          k * ls.length + 2 * (ls.map fun l ↦
            ((List.range (k - l)).map fun d ↦
              (cellAt k cells l (l + d)).length +
                cellNodeCountSum (cellAt k cells l (l + d))).sum).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons l rest ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons]
          have hhead : bnd_out l = (k - l) + ((List.range (k - l)).map fun d ↦
              (cellAt k cells l (l + d)).length +
                2 * cellNodeCountSum (cellAt k cells l (l + d))).sum := rfl
          rw [hhead]
          have hlin : ∀ ds : List ℕ,
              (ds.map fun d ↦ (cellAt k cells l (l + d)).length +
                2 * cellNodeCountSum (cellAt k cells l (l + d))).sum ≤
              2 * (ds.map fun d ↦ (cellAt k cells l (l + d)).length +
                cellNodeCountSum (cellAt k cells l (l + d))).sum := by
            intro ds; induction ds with
            | nil => simp
            | cons d r ihd => simp only [List.map_cons, List.sum_cons]; omega
          have h1 := hlin (List.range (k - l))
          have h2 : k * (rest.length + 1) = k * rest.length + k := by ring
          omega
      have h := hgen (List.range k)
      rw [List.length_range] at h
      exact h
    have ht' : (scanRangeM
        (fun l st ↦
          scanRangeM
            (fun d st' ↦ do
              let r := l + d
              let nodes := (cells[l * k + r]?).getD []
              let (nodeOffs, nextOff) ← buildCellOffsetsM nodes #[] st'.2
              pure (st'.1.set! (l * k + r) nodeOffs, nextOff))
            0 (k - l) st)
        0 k (Array.replicate (k * k) #[], 0)).time ≤ k + ((List.range k).map bnd_out).sum := ht
    have hk_le : k ≤ k * k := Nat.le_mul_self k
    have h3kk : 3 * k * k = k * k + k * k + k * k := by ring
    omega

/-! ### Semantic Specification and Bounds for Raw Edge Extraction -/

/-- Exact semantic invariant of a raw signed edge `(qVar, vVar, diff)` emitted by
`extractRawEdgesM`: it witnesses a parent-child binary-node split pair `(y₁, y₂)` with matching
relative orientation parity `diff`. -/
def ValidPyramidEdge (k : ℕ) (cells : Array (List PyramidNode)) (offs : Array (Array ℕ))
    (e : ℕ × ℕ × Bool) : Prop :=
  ∃ (a b : ℕ) (_ : a ≤ b) (_ : b < k) (tIdx : ℕ) (ht : tIdx < (cellAt k cells a b).length),
    let T := (cellAt k cells a b)[tIdx]'ht
    ∃ (qIdx : ℕ) (hq : qIdx < T.tree.binaryNodes.length),
      let q := T.tree.binaryNodes[qIdx]'hq
      let qVar := ((offs[a * k + b]?).getD #[]).getD tIdx 0 + qIdx
      ∃ (ca cb : ℕ) (_ : ca ≤ cb) (_ : cb < k)
        (isLeft : Bool) (_ : (isLeft = true ∧ ca = a ∧ cb = b + 1) ∨
          (isLeft = false ∧ 0 < a ∧ ca = a - 1 ∧ cb = b))
        (uIdx : ℕ) (hu : uIdx < (cellAt k cells ca cb).length),
        let U := (cellAt k cells ca cb)[uIdx]'hu
        let uMap := if isLeft then U.leftMap else U.rightMap
        (if isLeft then U.leftParentIdx else U.rightParentIdx) = tIdx ∧
        ∃ (vIdx : ℕ) (hv : vIdx < U.tree.binaryNodes.length),
          let v := U.tree.binaryNodes[vIdx]'hv
          let vVar := ((offs[ca * k + cb]?).getD #[]).getD uIdx 0 + vIdx
          ∃ (y₁ y₂ : ℕ), y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
            ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
              i₁ ≠ i₂ ∧ uMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
              uMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList ∧
              ∃ (j₁ j₂ : ℕ) (hj₁ : j₁ < v.children.length) (hj₂ : j₂ < v.children.length),
                j₁ ≠ j₂ ∧ y₁ ∈ (v.children[j₁]'hj₁).leavesList ∧
                y₂ ∈ (v.children[j₂]'hj₂).leavesList ∧
                e = (qVar, vVar, xor (decide (i₁ < i₂)) (decide (j₁ < j₂)))

/-- Characterization lemma for `ValidPyramidEdge`. -/
theorem validPyramidEdge_iff (k : ℕ) (cells : Array (List PyramidNode)) (offs : Array (Array ℕ))
    (e : ℕ × ℕ × Bool) :
    ValidPyramidEdge k cells offs e ↔
      ∃ (a b : ℕ) (_ : a ≤ b) (_ : b < k) (tIdx : ℕ) (ht : tIdx < (cellAt k cells a b).length),
        let T := (cellAt k cells a b)[tIdx]'ht
        ∃ (qIdx : ℕ) (hq : qIdx < T.tree.binaryNodes.length),
          let q := T.tree.binaryNodes[qIdx]'hq
          let qVar := ((offs[a * k + b]?).getD #[]).getD tIdx 0 + qIdx
          ∃ (ca cb : ℕ) (_ : ca ≤ cb) (_ : cb < k)
            (isLeft : Bool) (_ : (isLeft = true ∧ ca = a ∧ cb = b + 1) ∨
              (isLeft = false ∧ 0 < a ∧ ca = a - 1 ∧ cb = b))
            (uIdx : ℕ) (hu : uIdx < (cellAt k cells ca cb).length),
            let U := (cellAt k cells ca cb)[uIdx]'hu
            let uMap := if isLeft then U.leftMap else U.rightMap
            (if isLeft then U.leftParentIdx else U.rightParentIdx) = tIdx ∧
            ∃ (vIdx : ℕ) (hv : vIdx < U.tree.binaryNodes.length),
              let v := U.tree.binaryNodes[vIdx]'hv
              let vVar := ((offs[ca * k + cb]?).getD #[]).getD uIdx 0 + vIdx
              ∃ (y₁ y₂ : ℕ), y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
                ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
                  i₁ ≠ i₂ ∧ uMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
                  uMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList ∧
                  ∃ (j₁ j₂ : ℕ) (hj₁ : j₁ < v.children.length) (hj₂ : j₂ < v.children.length),
                    j₁ ≠ j₂ ∧ y₁ ∈ (v.children[j₁]'hj₁).leavesList ∧
                    y₂ ∈ (v.children[j₂]'hj₂).leavesList ∧
                    e = (qVar, vVar, xor (decide (i₁ < i₂)) (decide (j₁ < j₂))) := Iff.rfl

private theorem timeM_ret_bind {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
    (f : α → Cslib.Algorithms.Lean.TimeM ℕ β) : (m >>= f).ret = (f m.ret).ret :=
  Cslib.Algorithms.Lean.TimeM.ret_bind m f

private theorem timeM_time_bind {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
    (f : α → Cslib.Algorithms.Lean.TimeM ℕ β) : (m >>= f).time = m.time + (f m.ret).time :=
  Cslib.Algorithms.Lean.TimeM.time_bind m f

private def EdgeWitness (q v : PQTree ℕ) (U : PyramidNode) (uMap : Array ℕ)
    (qVar vVar : ℕ) (e : ℕ × ℕ × Bool) : Prop :=
  ∃ (y₁ y₂ : ℕ), y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
    ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
      i₁ ≠ i₂ ∧ uMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
      uMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList ∧
      ∃ (j₁ j₂ : ℕ) (hj₁ : j₁ < v.children.length) (hj₂ : j₂ < v.children.length),
        j₁ ≠ j₂ ∧ y₁ ∈ (v.children[j₁]'hj₁).leavesList ∧
        y₂ ∈ (v.children[j₂]'hj₂).leavesList ∧
        e = (qVar, vVar, xor (decide (i₁ < i₂)) (decide (j₁ < j₂)))

private def EdgeWitnessMem (q v : PQTree ℕ) (U : PyramidNode) (uMap : Array ℕ)
    (qVar vVar : ℕ) (res : List (ℕ × ℕ × Bool)) : Prop :=
  ∃ (y₁ y₂ : ℕ), y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
    ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
      i₁ ≠ i₂ ∧ uMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
      uMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList ∧
      ∃ (j₁ j₂ : ℕ) (hj₁ : j₁ < v.children.length) (hj₂ : j₂ < v.children.length),
        j₁ ≠ j₂ ∧ y₁ ∈ (v.children[j₁]'hj₁).leavesList ∧
        y₂ ∈ (v.children[j₂]'hj₂).leavesList ∧
        (qVar, vVar, xor (decide (i₁ < i₂)) (decide (j₁ < j₂))) ∈ res

/-- Helper: per-child edge extraction specification (soundness, completeness, edge count, time). -/
private theorem extractEdgeForChildM_spec
    {T : PyramidNode} (hT_v : NodeBasicValid T)
    {q : PQTree ℕ} (hq_sub : q.IsSubtreeOf T.tree) (hq_bin : q.IsBinaryNode)
    (qVar parentIdx : ℕ) (isLeft : Bool) (childOffs : Array ℕ) (uIdx : ℕ)
    {U : PyramidNode} (hU_v : NodeBasicValid U)
    (harc_if : (if isLeft then U.leftParentIdx else U.rightParentIdx) = parentIdx →
      (if isLeft then U.leftMap else U.rightMap).size = U.numLeaves ∧
      NormalizedArc (fun i ↦ (if isLeft then U.leftMap else U.rightMap).getD i 0) U.tree T.tree ∧
      ∀ y, y < U.numLeaves → (if isLeft then U.leftMap else U.rightMap).getD y 0 < T.numLeaves)
    (acc : List (ℕ × ℕ × Bool)) :
    let childIdx := (childIndexArrayM T.numLeaves q).ret
    let uMap := if isLeft then U.leftMap else U.rightMap
    let pIdx := if isLeft then U.leftParentIdx else U.rightParentIdx
    let res := (extractEdgeForChildM childIdx qVar parentIdx isLeft childOffs uIdx U acc).ret
    (∀ e ∈ acc, e ∈ res) ∧
    (∀ e ∈ res, e ∈ acc ∨
      (pIdx = parentIdx ∧
       ∃ (vIdx : ℕ) (hv : vIdx < U.tree.binaryNodes.length),
         EdgeWitness q (U.tree.binaryNodes[vIdx]'hv) U uMap qVar
           (childOffs.getD uIdx 0 + vIdx) e)) ∧
    (pIdx = parentIdx →
      (∃ y₁ y₂ i₁ i₂, y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
        ∃ (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
          i₁ ≠ i₂ ∧ uMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
          uMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList) →
      ∃ (vIdx : ℕ) (hv : vIdx < U.tree.binaryNodes.length),
        EdgeWitnessMem q (U.tree.binaryNodes[vIdx]'hv) U uMap qVar
          (childOffs.getD uIdx 0 + vIdx) res) ∧
    res.length ≤ acc.length +
      (if pIdx = parentIdx ∧ q.splitsPred (fun a ↦ decide (a ∈ uMap.toList)) = true then 1 else 0) ∧
    (extractEdgeForChildM childIdx qVar parentIdx isLeft childOffs uIdx U acc).time ≤
      1 + if pIdx = parentIdx then
        U.numLeaves +
          (if q.splitsPred (fun a ↦ decide (a ∈ uMap.toList)) = true then 2 * U.tree.nodeCount
           else 0)
      else 0 := by
  intro childIdx uMap pIdx
  obtain ⟨hT_can, hT_ne, hT_perm⟩ := (nodeBasicValid_iff T).mp hT_v
  obtain ⟨hU_can, hU_ne, hU_perm⟩ := (nodeBasicValid_iff U).mp hU_v
  have hT_nd : T.tree.leavesList.Nodup := ((PQTree.isCanonical_iff _).mp hT_can).1
  have hU_nd : U.tree.leavesList.Nodup := ((PQTree.isCanonical_iff _).mp hU_can).1
  have hsub_nd : ∀ {A B : PQTree ℕ}, A.IsSubtreeOf B → B.leavesList.Nodup → A.leavesList.Nodup := by
    intro A B hsub
    induction hsub with
    | refl => exact fun h ↦ h
    | pChild hc _ ih =>
      intro h; rw [PQTree.leavesList_pNode] at h; exact ih (nodup_child_leavesList h hc)
    | qChild hc _ ih =>
      intro h; rw [PQTree.leavesList_qNode] at h; exact ih (nodup_child_leavesList h hc)
  have hq_nd : q.leavesList.Nodup := hsub_nd hq_sub hT_nd
  obtain ⟨_, hci_some, hci_none, _⟩ := childIndexArrayM_spec T.numLeaves q hq_nd
  have hopt_to_mem : ∀ a i, a < T.numLeaves → optAt childIdx a = some i →
      ∃ hi : i < q.children.length, a ∈ (q.children[i]'hi).leavesList := by
    intro a i ha hopt
    by_contra hno
    by_cases hmem : ∃ c ∈ q.children, a ∈ c.leavesList
    · obtain ⟨c, hc, hac⟩ := hmem
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      have h1 := hci_some a ha k hk hac
      rw [hopt] at h1
      have hki : i = k := Option.some.inj h1
      subst hki
      exact hno ⟨hk, hac⟩
    · push Not at hmem
      have h1 := hci_none a ha hmem
      rw [hopt] at h1; cases h1
  have hmem_toList : ∀ {uMap' : Array ℕ} (hsz : uMap'.size = U.numLeaves) {y : ℕ}
      (hy : y < U.numLeaves), uMap'.getD y 0 ∈ uMap'.toList := by
    intro uMap' hsz y hy
    have hlt : y < uMap'.size := hsz.symm ▸ hy
    simp only [Array.getD, hlt, ↓reduceDIte]
    exact List.mem_iff_getElem.mpr ⟨y, by simpa using hlt, rfl⟩
  have hbind_r := @timeM_ret_bind
  have hbind_t := @timeM_time_bind
  have hpure_r : ∀ {α : Type} (v : α),
      (pure v : Cslib.Algorithms.Lean.TimeM ℕ α).ret = v := fun _ ↦ rfl
  have hpure_t : ∀ {α : Type} (v : α),
      (pure v : Cslib.Algorithms.Lean.TimeM ℕ α).time = 0 := fun _ ↦ rfl
  have htick_t : stepTick.time = 1 := stepTick_time
  rw [extractEdgeForChildM_eq]
  dsimp only
  rw [hbind_r, hbind_t, htick_t]
  by_cases hp : pIdx = parentIdx
  · obtain ⟨hsz_u, harc, hlt_u⟩ := harc_if hp
    have hbeq : (pIdx == parentIdx) = true := beq_iff_eq.mpr hp
    simp only [pIdx] at hbeq
    rw [ite_eq_left hbeq]
    obtain ⟨hsp_s, hsp_c, hsp_t⟩ := findFirstSplitPairM_spec childIdx uMap U.numLeaves
    cases hsp : (findFirstSplitPairM childIdx uMap U.numLeaves).ret with
    | none =>
      rw [hbind_r, hbind_t, hsp]
      dsimp only
      rw [hpure_r, hpure_t]
      refine ⟨fun e he ↦ he, fun e he ↦ Or.inl he,
        fun _ ⟨y₁, y₂, i₁, i₂, hy₁, hy₂, hi₁, hi₂, hne, hm₁, hm₂⟩ ↦ ?_,
        by omega, by dsimp only [uMap] at hsp_t ⊢; simp only [hp, ↓reduceIte]; omega⟩
      have ho₁ := hci_some _ (hlt_u y₁ hy₁) i₁ hi₁ hm₁
      have ho₂ := hci_some _ (hlt_u y₂ hy₂) i₂ hi₂ hm₂
      have hsome := hsp_c ⟨y₁, y₂, i₁, i₂, hy₁, hy₂, hne, ho₁, ho₂⟩
      rw [hsp] at hsome; cases hsome
    | some quad =>
      obtain ⟨y₁, i₁, y₂, i₂⟩ := quad
      obtain ⟨hy₁, hy₂, hi_ne, ho₁, ho₂⟩ := hsp_s y₁ i₁ y₂ i₂ hsp
      obtain ⟨hi₁, hm₁⟩ := hopt_to_mem _ i₁ (hlt_u y₁ hy₁) ho₁
      obtain ⟨hi₂, hm₂⟩ := hopt_to_mem _ i₂ (hlt_u y₂ hy₂) ho₂
      have hsplit_pred : q.splitsPred (fun a ↦ decide (a ∈ uMap.toList)) = true :=
        PQTree.splitsPred_of_split_pair hi₁ hi₂ hi_ne hm₁ hm₂
          (decide_eq_true (hmem_toList hsz_u hy₁)) (decide_eq_true (hmem_toList hsz_u hy₂))
      have hq_sp : IsSplitNode q (uMap.getD y₁ 0) (uMap.getD y₂ 0) :=
        (isSplitNode_iff _ _ _).mpr ⟨i₁, i₂, hi₁, hi₂, hi_ne, hm₁, hm₂⟩
      have hy₁_ne_y₂ : y₁ ≠ y₂ := fun heq ↦ by
        subst heq; exact disjoint_getElem_leavesList (by
          cases q with
          | null | empty | leaf _ => simp at hi₁
          | pNode cs => simpa [PQTree.leavesList_pNode] using hq_nd
          | qNode cs => simpa [PQTree.leavesList_qNode] using hq_nd) hi₁ hi₂ hi_ne hm₁ hm₂
      have hy₁_mem : y₁ ∈ U.tree.leavesList := hU_perm.symm.subset (List.mem_range.mpr hy₁)
      have hy₂_mem : y₂ ∈ U.tree.leavesList := hU_perm.symm.subset (List.mem_range.mpr hy₂)
      have hU_cs : U.tree.IsCanonicalSubtree := by
        rcases ((PQTree.isCanonical_iff _).mp hU_can).2 with hnull | hempty | hs
        · exact absurd hnull hU_ne
        · rw [hempty, PQTree.leavesList_empty] at hy₁_mem; cases hy₁_mem
        · exact hs
      obtain ⟨v, hv_sub, hv_sp⟩ :=
        exists_splitNode_of_mem_leavesList hU_nd hU_cs hy₁_mem hy₂_mem hy₁_ne_y₂
      have hv_bin : v.IsBinaryNode :=
        harc.binaryNode_split_lifts hq_sub hq_bin hv_sub hv_sp hq_sp
      obtain ⟨hfb_s, hfb_c, hfb_t⟩ := findSplitBinIdxM_spec y₁ y₂ U.tree hU_nd
      have hfb_isSome : (findSplitBinIdxM y₁ y₂ U.tree).ret.isSome = true :=
        hfb_c v hv_sub hv_bin hv_sp
      cases hfb : (findSplitBinIdxM y₁ y₂ U.tree).ret with
      | none => rw [hfb] at hfb_isSome; cases hfb_isSome
      | some tri =>
        obtain ⟨vIdx, j₁, j₂⟩ := tri
        obtain ⟨hvIdx, hj₁, hj₂, hj_ne, hmy₁, hmy₂⟩ := hfb_s vIdx j₁ j₂ hfb
        rw [hbind_r, hbind_t, hsp]
        dsimp only
        rw [hbind_r, hbind_t, hfb]
        dsimp only
        rw [hpure_r, hpure_t]
        refine ⟨fun e he ↦ List.mem_cons_of_mem _ he, fun e he ↦ ?_, fun _ _ ↦ ?_,
          by simp only [hp, hsplit_pred, and_self, ↓reduceIte, List.length_cons]; omega,
          by
            dsimp only [uMap] at hsp_t hsplit_pred ⊢
            simp only [hp, hsplit_pred, ↓reduceIte]
            omega⟩
        · simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · exact Or.inr ⟨hp, vIdx, hvIdx, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hi_ne, hm₁, hm₂,
              j₁, j₂, hj₁, hj₂, hj_ne, hmy₁, hmy₂, rfl⟩
          · exact Or.inl he'
        · exact ⟨vIdx, hvIdx, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hi_ne, hm₁, hm₂,
            j₁, j₂, hj₁, hj₂, hj_ne, hmy₁, hmy₂, List.mem_cons_self⟩
  · have hbeq : ¬ ((pIdx == parentIdx) = true) := fun h ↦ hp (beq_iff_eq.mp h)
    simp only [pIdx] at hbeq
    rw [ite_eq_right hbeq, hpure_r, hpure_t]
    refine ⟨fun e he ↦ he, fun e he ↦ Or.inl he,
      fun hp' ↦ absurd hp' hp, by omega, by simp [hp]⟩

/-- Helper: children-list edge extraction specification. -/
private theorem extractEdgesForChildrenListM_spec
    {T : PyramidNode} (hT_v : NodeBasicValid T)
    {q : PQTree ℕ} (hq_sub : q.IsSubtreeOf T.tree) (hq_bin : q.IsBinaryNode)
    (qVar parentIdx : ℕ) (isLeft : Bool) (childOffs : Array ℕ)
    (baseIdx : ℕ) (children : List PyramidNode)
    (hvalid : ∀ U ∈ children, NodeBasicValid U ∧
      ((if isLeft then U.leftParentIdx else U.rightParentIdx) = parentIdx →
        (if isLeft then U.leftMap else U.rightMap).size = U.numLeaves ∧
        NormalizedArc (fun i ↦ (if isLeft then U.leftMap else U.rightMap).getD i 0) U.tree T.tree ∧
        ∀ y, y < U.numLeaves → (if isLeft then U.leftMap else U.rightMap).getD y 0 < T.numLeaves))
    (acc : List (ℕ × ℕ × Bool)) :
    let childIdx := (childIndexArrayM T.numLeaves q).ret
    let res := (extractEdgesForChildrenListM childIdx qVar parentIdx isLeft childOffs
      baseIdx children acc).ret
    (∀ e ∈ acc, e ∈ res) ∧
    (∀ e ∈ res, e ∈ acc ∨
      ∃ (j : ℕ) (hj : j < children.length),
        let U := children[j]'hj
        let uMap := if isLeft then U.leftMap else U.rightMap
        (if isLeft then U.leftParentIdx else U.rightParentIdx) = parentIdx ∧
        ∃ (vIdx : ℕ) (hv : vIdx < U.tree.binaryNodes.length),
          EdgeWitness q (U.tree.binaryNodes[vIdx]'hv) U uMap qVar
            (childOffs.getD (baseIdx + j) 0 + vIdx) e) ∧
    (∀ (j : ℕ) (hj : j < children.length),
      let U := children[j]'hj
      let uMap := if isLeft then U.leftMap else U.rightMap
      (if isLeft then U.leftParentIdx else U.rightParentIdx) = parentIdx →
      (∃ y₁ y₂ i₁ i₂, y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
        ∃ (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
          i₁ ≠ i₂ ∧ uMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
          uMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList) →
      ∃ (vIdx : ℕ) (hv : vIdx < U.tree.binaryNodes.length),
        EdgeWitnessMem q (U.tree.binaryNodes[vIdx]'hv) U uMap qVar
          (childOffs.getD (baseIdx + j) 0 + vIdx) res) ∧
    res.length ≤ acc.length + (children.map fun U ↦
      if (if isLeft then U.leftParentIdx else U.rightParentIdx) = parentIdx ∧
          q.splitsPred (fun a ↦ decide (a ∈ (if isLeft then U.leftMap else U.rightMap).toList)) =
            true
      then 1 else 0).sum ∧
    (extractEdgesForChildrenListM childIdx qVar parentIdx isLeft childOffs
      baseIdx children acc).time ≤
      2 * children.length + (children.map PyramidNode.numLeaves).sum +
      (children.map fun U ↦
        if (if isLeft then U.leftParentIdx else U.rightParentIdx) = parentIdx ∧
            q.splitsPred (fun a ↦ decide (a ∈ (if isLeft then U.leftMap else U.rightMap).toList)) =
              true
        then 2 * U.tree.nodeCount else 0).sum := by
  intro childIdx
  have hbind_r := @timeM_ret_bind
  have hbind_t := @timeM_time_bind
  have htick_t : stepTick.time = 1 := stepTick_time
  induction children generalizing baseIdx acc with
  | nil =>
    rw [extractEdgesForChildrenListM_nil]
    refine ⟨fun _ h ↦ h, fun _ h ↦ Or.inl h, fun _ h ↦ by simp at h,
      by simp,
      by simp⟩
  | cons U rest ih =>
    rw [extractEdgesForChildrenListM_cons]
    dsimp only
    rw [hbind_r, hbind_r, hbind_t, htick_t, hbind_t]
    obtain ⟨hUv, hUarc⟩ := hvalid U List.mem_cons_self
    obtain ⟨h1_acc, h1_s, h1_c, h1_len, h1_t⟩ :=
      extractEdgeForChildM_spec hT_v hq_sub hq_bin qVar parentIdx isLeft childOffs baseIdx
        hUv hUarc acc
    set acc₁ := (extractEdgeForChildM childIdx qVar parentIdx isLeft childOffs baseIdx U acc).ret
    obtain ⟨h2_acc, h2_s, h2_c, h2_len, h2_t⟩ :=
      ih (baseIdx + 1) (fun X hX ↦ hvalid X (List.mem_cons_of_mem _ hX)) acc₁
    refine ⟨fun e he ↦ h2_acc e (h1_acc e he), fun e he ↦ ?_, fun j hj hp hex ↦ ?_, ?_, ?_⟩
    · rcases h2_s e he with h1 | ⟨j, hj, hp, rest_ex⟩
      · rcases h1_s e h1 with h0 | ⟨hp, rest_ex⟩
        · exact Or.inl h0
        · exact Or.inr ⟨0, by simp, hp, by simpa using rest_ex⟩
      · exact Or.inr ⟨j + 1, by simp at hj ⊢; omega, hp, by
          rw [show baseIdx + (j + 1) = baseIdx + 1 + j by omega]
          exact rest_ex⟩
    · cases j with
      | zero =>
        obtain ⟨vIdx, hv, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
          j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, hmem⟩ := h1_c hp hex
        exact ⟨vIdx, hv, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
          j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, h2_acc _ (by simpa using hmem)⟩
      | succ j' =>
        rw [show baseIdx + (j' + 1) = baseIdx + 1 + j' by omega]
        exact h2_c j' (by simp at hj ⊢; omega) hp hex
    · dsimp only [childIdx, acc₁] at h1_len h2_len ⊢
      simp only [List.map_cons, List.sum_cons]
      omega
    · dsimp only [childIdx, acc₁] at h1_t h2_t ⊢
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      by_cases hp : (if isLeft then U.leftParentIdx else U.rightParentIdx) = parentIdx
      · by_cases hs : q.splitsPred
            (fun a ↦ decide (a ∈ (if isLeft then U.leftMap else U.rightMap).toList)) = true
        · simp only [hp, hs, and_self, ↓reduceIte] at h1_t ⊢; omega
        · have hsf : q.splitsPred
              (fun a ↦ decide (a ∈ (if isLeft then U.leftMap else U.rightMap).toList)) = false :=
            Bool.eq_false_iff.mpr hs
          simp only [hp, hsf, Bool.false_eq_true, and_false, ↓reduceIte] at h1_t ⊢; omega
      · simp only [hp, false_and, ↓reduceIte] at h1_t ⊢; omega

/-- Helper: per-parent binary-node list extraction specification. -/
private theorem extractEdgesForQListM_spec
    {T : PyramidNode} (hT_v : NodeBasicValid T)
    (tOff tIdx : ℕ) (leftChildren rightChildren : List PyramidNode)
    (leftOffs rightOffs : Array ℕ)
    (hL_valid : ∀ U ∈ leftChildren, NodeBasicValid U ∧
      (U.leftParentIdx = tIdx → U.leftMap.size = U.numLeaves ∧
        NormalizedArc (fun i ↦ U.leftMap.getD i 0) U.tree T.tree ∧
        ∀ y, y < U.numLeaves → U.leftMap.getD y 0 < T.numLeaves))
    (hR_valid : ∀ U ∈ rightChildren, NodeBasicValid U ∧
      (U.rightParentIdx = tIdx → U.rightMap.size = U.numLeaves ∧
        NormalizedArc (fun i ↦ U.rightMap.getD i 0) U.tree T.tree ∧
        ∀ y, y < U.numLeaves → U.rightMap.getD y 0 < T.numLeaves))
    (baseQ : ℕ) (qs : List (PQTree ℕ))
    (hqs : ∀ q ∈ qs, q.IsSubtreeOf T.tree ∧ q.IsBinaryNode)
    (acc : List (ℕ × ℕ × Bool)) :
    let res := (extractEdgesForQListM T tOff tIdx leftChildren rightChildren leftOffs rightOffs
      baseQ qs acc).ret
    (∀ e ∈ acc, e ∈ res) ∧
    (∀ e ∈ res, e ∈ acc ∨
      ∃ (qi : ℕ) (hqi : qi < qs.length),
        let q := qs[qi]'hqi
        let qVar := tOff + (baseQ + qi)
        (∃ (j : ℕ) (hj : j < leftChildren.length),
          let U := leftChildren[j]'hj
          U.leftParentIdx = tIdx ∧
          ∃ (vIdx : ℕ) (hv : vIdx < U.tree.binaryNodes.length),
            let v := U.tree.binaryNodes[vIdx]'hv
            ∃ (y₁ y₂ : ℕ), y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
              ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
                i₁ ≠ i₂ ∧ U.leftMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
                U.leftMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList ∧
                ∃ (j₁ j₂ : ℕ) (hj₁ : j₁ < v.children.length) (hj₂ : j₂ < v.children.length),
                  j₁ ≠ j₂ ∧ y₁ ∈ (v.children[j₁]'hj₁).leavesList ∧
                  y₂ ∈ (v.children[j₂]'hj₂).leavesList ∧
                  e = (qVar, leftOffs.getD j 0 + vIdx,
                    xor (decide (i₁ < i₂)) (decide (j₁ < j₂)))) ∨
        (∃ (j : ℕ) (hj : j < rightChildren.length),
          let U := rightChildren[j]'hj
          U.rightParentIdx = tIdx ∧
          ∃ (vIdx : ℕ) (hv : vIdx < U.tree.binaryNodes.length),
            let v := U.tree.binaryNodes[vIdx]'hv
            ∃ (y₁ y₂ : ℕ), y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
              ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
                i₁ ≠ i₂ ∧ U.rightMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
                U.rightMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList ∧
                ∃ (j₁ j₂ : ℕ) (hj₁ : j₁ < v.children.length) (hj₂ : j₂ < v.children.length),
                  j₁ ≠ j₂ ∧ y₁ ∈ (v.children[j₁]'hj₁).leavesList ∧
                  y₂ ∈ (v.children[j₂]'hj₂).leavesList ∧
                  e = (qVar, rightOffs.getD j 0 + vIdx,
                    xor (decide (i₁ < i₂)) (decide (j₁ < j₂))))) ∧
    (∀ (qi : ℕ) (hqi : qi < qs.length),
      let q := qs[qi]'hqi
      let qVar := tOff + (baseQ + qi)
      (∀ (j : ℕ) (hj : j < leftChildren.length),
        let U := leftChildren[j]'hj
        U.leftParentIdx = tIdx →
        (∃ y₁ y₂ i₁ i₂, y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
          ∃ (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
            i₁ ≠ i₂ ∧ U.leftMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
            U.leftMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList) →
        ∃ (vIdx : ℕ) (hv : vIdx < U.tree.binaryNodes.length),
          let v := U.tree.binaryNodes[vIdx]'hv
          ∃ (y₁ y₂ : ℕ), y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
            ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
              i₁ ≠ i₂ ∧ U.leftMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
              U.leftMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList ∧
              ∃ (j₁ j₂ : ℕ) (hj₁ : j₁ < v.children.length) (hj₂ : j₂ < v.children.length),
                j₁ ≠ j₂ ∧ y₁ ∈ (v.children[j₁]'hj₁).leavesList ∧
                y₂ ∈ (v.children[j₂]'hj₂).leavesList ∧
                (qVar, leftOffs.getD j 0 + vIdx,
                  xor (decide (i₁ < i₂)) (decide (j₁ < j₂))) ∈ res) ∧
      (∀ (j : ℕ) (hj : j < rightChildren.length),
        let U := rightChildren[j]'hj
        U.rightParentIdx = tIdx →
        (∃ y₁ y₂ i₁ i₂, y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
          ∃ (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
            i₁ ≠ i₂ ∧ U.rightMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
            U.rightMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList) →
        ∃ (vIdx : ℕ) (hv : vIdx < U.tree.binaryNodes.length),
          let v := U.tree.binaryNodes[vIdx]'hv
          ∃ (y₁ y₂ : ℕ), y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
            ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
              i₁ ≠ i₂ ∧ U.rightMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
              U.rightMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList ∧
              ∃ (j₁ j₂ : ℕ) (hj₁ : j₁ < v.children.length) (hj₂ : j₂ < v.children.length),
                j₁ ≠ j₂ ∧ y₁ ∈ (v.children[j₁]'hj₁).leavesList ∧
                y₂ ∈ (v.children[j₂]'hj₂).leavesList ∧
                (qVar, rightOffs.getD j 0 + vIdx,
                  xor (decide (i₁ < i₂)) (decide (j₁ < j₂))) ∈ res)) ∧
    res.length ≤ acc.length +
      (leftChildren.map fun U ↦ if U.leftParentIdx = tIdx then
        (qs.filter (PQTree.splitsPred fun a ↦ decide (a ∈ U.leftMap.toList))).length else 0).sum +
      (rightChildren.map fun U ↦ if U.rightParentIdx = tIdx then
        (qs.filter (PQTree.splitsPred fun a ↦ decide (a ∈ U.rightMap.toList))).length else 0).sum ∧
    (extractEdgesForQListM T tOff tIdx leftChildren rightChildren leftOffs rightOffs
      baseQ qs acc).time ≤
      qs.length * (1 + T.numLeaves + 2 * T.tree.nodeCount +
        2 * leftChildren.length + (leftChildren.map PyramidNode.numLeaves).sum +
        2 * rightChildren.length + (rightChildren.map PyramidNode.numLeaves).sum) +
      (leftChildren.map fun U ↦ if U.leftParentIdx = tIdx then
        (qs.filter (PQTree.splitsPred fun a ↦ decide (a ∈ U.leftMap.toList))).length *
          (2 * U.tree.nodeCount) else 0).sum +
      (rightChildren.map fun U ↦ if U.rightParentIdx = tIdx then
        (qs.filter (PQTree.splitsPred fun a ↦ decide (a ∈ U.rightMap.toList))).length *
          (2 * U.tree.nodeCount) else 0).sum := by
  have hT_can := ((nodeBasicValid_iff T).mp hT_v).1
  have hT_nd := ((PQTree.isCanonical_iff _).mp hT_can).1
  have hsub_nd : ∀ {A B : PQTree ℕ}, A.IsSubtreeOf B → B.leavesList.Nodup → A.leavesList.Nodup := by
    intro A B hsub
    induction hsub with
    | refl => exact fun h ↦ h
    | pChild hc _ ih =>
      intro h; rw [PQTree.leavesList_pNode] at h; exact ih (nodup_child_leavesList h hc)
    | qChild hc _ ih =>
      intro h; rw [PQTree.leavesList_qNode] at h; exact ih (nodup_child_leavesList h hc)
  have hsub_nc : ∀ {A B : PQTree ℕ}, A.IsSubtreeOf B → A.nodeCount ≤ B.nodeCount := by
    intro A B hsub
    induction hsub with
    | refl => exact le_refl _
    | pChild hc _ ih =>
      rw [PQTree.nodeCount_pNode]
      have h1 : _ ≤ _ := List.single_le_sum (fun x _ ↦ Nat.zero_le x) _
        (List.mem_map_of_mem (f := PQTree.nodeCount) hc)
      omega
    | qChild hc _ ih =>
      rw [PQTree.nodeCount_qNode]
      have h1 : _ ≤ _ := List.single_le_sum (fun x _ ↦ Nat.zero_le x) _
        (List.mem_map_of_mem (f := PQTree.nodeCount) hc)
      omega
  have hbind_r := @timeM_ret_bind
  have hbind_t := @timeM_time_bind
  have htick_t : stepTick.time = 1 := stepTick_time
  have hsum_step : ∀ (cs : List PyramidNode) (f_p : PyramidNode → ℕ)
      (f_m : PyramidNode → Array ℕ) (w : PyramidNode → ℕ) (q : PQTree ℕ) (rest : List (PQTree ℕ)),
      (cs.map fun U ↦ if f_p U = tIdx ∧
          q.splitsPred (fun a ↦ decide (a ∈ (f_m U).toList)) = true then w U else 0).sum +
      (cs.map fun U ↦ if f_p U = tIdx then
          (rest.filter (PQTree.splitsPred fun a ↦ decide (a ∈ (f_m U).toList))).length * w U
        else 0).sum =
      (cs.map fun U ↦ if f_p U = tIdx then
          ((q :: rest).filter (PQTree.splitsPred fun a ↦ decide (a ∈ (f_m U).toList))).length * w U
        else 0).sum := by
    intro cs f_p f_m w q rest
    induction cs with
    | nil => simp
    | cons U us ihu =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hp : f_p U = tIdx
      · by_cases hs : q.splitsPred (fun a ↦ decide (a ∈ (f_m U).toList)) = true
        · simp only [hp, hs, and_self, ↓reduceIte, List.length_cons]
          have : ((rest.filter (PQTree.splitsPred fun a ↦ decide (a ∈ (f_m U).toList))).length +
              1) * w U =
            (rest.filter (PQTree.splitsPred fun a ↦ decide (a ∈ (f_m U).toList))).length * w U +
              w U := by ring
          omega
        · have hsf : q.splitsPred (fun a ↦ decide (a ∈ (f_m U).toList)) = false :=
            Bool.eq_false_iff.mpr hs
          simp only [hp, hsf, Bool.false_eq_true, and_false, ↓reduceIte]
          omega
      · simp only [hp, false_and, ↓reduceIte]; omega
  induction qs generalizing baseQ acc with
  | nil =>
    rw [extractEdgesForQListM_nil]
    refine ⟨fun _ h ↦ h, fun _ h ↦ Or.inl h, fun _ h ↦ by simp at h,
      by simp,
      by simp⟩
  | cons q rest ih =>
    rw [extractEdgesForQListM_cons]
    dsimp only
    rw [hbind_r, hbind_r, hbind_r, hbind_r, hbind_t, htick_t, hbind_t, hbind_t, hbind_t]
    obtain ⟨hq_sub, hq_bin⟩ := hqs q List.mem_cons_self
    have hci_t := (childIndexArrayM_spec T.numLeaves q (hsub_nd hq_sub hT_nd)).2.2.2
    have hq_nc : q.nodeCount ≤ T.tree.nodeCount := hsub_nc hq_sub
    set childIdx := (childIndexArrayM T.numLeaves q).ret
    obtain ⟨hL_acc, hL_s, hL_c, hL_len, hL_t⟩ :=
      extractEdgesForChildrenListM_spec hT_v hq_sub hq_bin (tOff + baseQ) tIdx true leftOffs
        0 leftChildren (fun U hU ↦ by simpa using hL_valid U hU) acc
    set acc₁ := (extractEdgesForChildrenListM childIdx (tOff + baseQ) tIdx true leftOffs
      0 leftChildren acc).ret
    obtain ⟨hR_acc, hR_s, hR_c, hR_len, hR_t⟩ :=
      extractEdgesForChildrenListM_spec hT_v hq_sub hq_bin (tOff + baseQ) tIdx false rightOffs
        0 rightChildren (fun U hU ↦ by simpa using hR_valid U hU) acc₁
    set acc₂ := (extractEdgesForChildrenListM childIdx (tOff + baseQ) tIdx false rightOffs
      0 rightChildren acc₁).ret
    obtain ⟨h3_acc, h3_s, h3_c, h3_len, h3_t⟩ :=
      ih (baseQ + 1) (fun q' hq' ↦ hqs q' (List.mem_cons_of_mem _ hq')) acc₂
    refine ⟨fun e he ↦ h3_acc e (hR_acc e (hL_acc e he)), fun e he ↦ ?_,
      fun qi hqi ↦ ?_, ?_, ?_⟩
    · rcases h3_s e he with h2 | ⟨qi, hqi, hlr⟩
      · rcases hR_s e h2 with h1 | ⟨j, hj, hp, rest_ex⟩
        · rcases hL_s e h1 with h0 | ⟨j, hj, hp, rest_ex⟩
          · exact Or.inl h0
          · exact Or.inr ⟨0, by simp, Or.inl ⟨j, hj, hp, by simpa [EdgeWitness] using rest_ex⟩⟩
        · exact Or.inr ⟨0, by simp, Or.inr ⟨j, hj, hp, by simpa [EdgeWitness] using rest_ex⟩⟩
      · exact Or.inr ⟨qi + 1, by simp at hqi ⊢; omega, by
          rw [show baseQ + (qi + 1) = baseQ + 1 + qi by omega]
          exact hlr⟩
    · cases qi with
      | zero =>
        refine ⟨fun j hj hp hex ↦ ?_, fun j hj hp hex ↦ ?_⟩
        · obtain ⟨vIdx, hv, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
            j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, hmem⟩ := hL_c j hj hp hex
          exact ⟨vIdx, hv, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
            j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, h3_acc _ (hR_acc _ (by simpa using hmem))⟩
        · obtain ⟨vIdx, hv, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
            j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, hmem⟩ := hR_c j hj hp hex
          exact ⟨vIdx, hv, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
            j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, h3_acc _ (by simpa using hmem)⟩
      | succ qi' =>
        rw [show baseQ + (qi' + 1) = baseQ + 1 + qi' by omega]
        exact h3_c qi' (by simp at hqi ⊢; omega)
    · have hL1 := hsum_step leftChildren PyramidNode.leftParentIdx PyramidNode.leftMap
        (fun _ ↦ 1) q rest
      have hR1 := hsum_step rightChildren PyramidNode.rightParentIdx PyramidNode.rightMap
        (fun _ ↦ 1) q rest
      simp only [mul_one] at hL1 hR1
      dsimp only [childIdx, acc₁, acc₂] at hL_len hR_len h3_len ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hL_len hR_len
      rw [← hL1, ← hR1]
      omega
    · have hL2 := hsum_step leftChildren PyramidNode.leftParentIdx PyramidNode.leftMap
        (fun U ↦ 2 * U.tree.nodeCount) q rest
      have hR2 := hsum_step rightChildren PyramidNode.rightParentIdx PyramidNode.rightMap
        (fun U ↦ 2 * U.tree.nodeCount) q rest
      dsimp only [childIdx, acc₁, acc₂] at hL_t hR_t h3_t ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hL_t hR_t
      have hmul : (rest.length + 1) * (1 + T.numLeaves + 2 * T.tree.nodeCount +
          2 * leftChildren.length + (leftChildren.map PyramidNode.numLeaves).sum +
          2 * rightChildren.length + (rightChildren.map PyramidNode.numLeaves).sum) =
          rest.length * (1 + T.numLeaves + 2 * T.tree.nodeCount +
          2 * leftChildren.length + (leftChildren.map PyramidNode.numLeaves).sum +
          2 * rightChildren.length + (rightChildren.map PyramidNode.numLeaves).sum) +
          (1 + T.numLeaves + 2 * T.tree.nodeCount +
          2 * leftChildren.length + (leftChildren.map PyramidNode.numLeaves).sum +
          2 * rightChildren.length + (rightChildren.map PyramidNode.numLeaves).sum) := by ring
      simp only [List.length_cons]
      rw [← hL2, ← hR2]
      omega

/-- Sum of `(if f U = base + d then w U else 0)` over a range of `d` is at most `∑ w U`. -/
theorem sum_parent_indicator_le (cs : List PyramidNode) (f : PyramidNode → ℕ)
    (w : PyramidNode → ℕ) (base n : ℕ) :
    ((List.range n).map fun d ↦
      (cs.map fun U ↦ if f U = base + d then w U else 0).sum).sum ≤
      (cs.map w).sum := by
  induction cs with
  | nil => simp
  | cons U rest ih =>
    have hsplit : ∀ m, ((List.range m).map fun d ↦
        ((U :: rest).map fun X ↦ if f X = base + d then w X else 0).sum).sum =
        ((List.range m).map fun d ↦ if f U = base + d then w U else 0).sum +
        ((List.range m).map fun d ↦
          (rest.map fun X ↦ if f X = base + d then w X else 0).sum).sum := by
      intro m
      induction m with
      | zero => simp
      | succ m' ihm =>
        simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        rw [List.map_cons, List.sum_cons]
        omega
    have hsingle : ∀ (b m : ℕ),
        ((List.range m).map fun d ↦ if f U = b + d then w U else 0).sum ≤ w U := by
      intro b m
      induction m generalizing b with
      | zero => simp
      | succ m' ihm =>
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        have hcomp : ((List.range m').map ((fun d ↦ if f U = b + d then w U else 0) ∘ Nat.succ)) =
            (List.range m').map fun d ↦ if f U = (b + 1) + d then w U else 0 :=
          List.map_congr_left fun d _ ↦ by dsimp only [Function.comp_apply]; congr 2; omega
        rw [hcomp]
        by_cases heq : f U = b + 0
        · have hzero :
              ((List.range m').map fun d ↦ if f U = (b + 1) + d then w U else 0).sum = 0 := by
            apply List.sum_eq_zero
            intro x hx
            obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
            simp [show f U ≠ b + 1 + d by omega]
          rw [hzero]; simp [heq]
        · simp only [heq, ↓reduceIte, zero_add]
          exact ihm (b + 1)
    rw [hsplit n, List.map_cons, List.sum_cons]
    have h1 := hsingle base n
    omega

/-- Per-cell parent-list extraction specification (soundness, completeness, edge count, time). -/
theorem extractEdgesForParentListM_spec
    (tOffs : Array ℕ) (leftChildren rightChildren : List PyramidNode)
    (leftOffs rightOffs : Array ℕ) (baseT : ℕ) (parents : List PyramidNode)
    (hP_valid : ∀ (ti : ℕ) (hti : ti < parents.length),
      let T := parents[ti]'hti
      NodeBasicValid T ∧
      (∀ U ∈ leftChildren, NodeBasicValid U ∧
        (U.leftParentIdx = baseT + ti → U.leftMap.size = U.numLeaves ∧
          NormalizedArc (fun i ↦ U.leftMap.getD i 0) U.tree T.tree ∧
          ∀ y, y < U.numLeaves → U.leftMap.getD y 0 < T.numLeaves)) ∧
      (∀ U ∈ rightChildren, NodeBasicValid U ∧
        (U.rightParentIdx = baseT + ti → U.rightMap.size = U.numLeaves ∧
          NormalizedArc (fun i ↦ U.rightMap.getD i 0) U.tree T.tree ∧
          ∀ y, y < U.numLeaves → U.rightMap.getD y 0 < T.numLeaves)))
    (acc : List (ℕ × ℕ × Bool)) :
    let res := (extractEdgesForParentListM tOffs leftChildren rightChildren leftOffs rightOffs
      baseT parents acc).ret
    (∀ e ∈ acc, e ∈ res) ∧
    (∀ e ∈ res, e ∈ acc ∨
      ∃ (ti : ℕ) (hti : ti < parents.length),
        let T := parents[ti]'hti
        ∃ (qIdx : ℕ) (hq : qIdx < T.tree.binaryNodes.length),
          let q := T.tree.binaryNodes[qIdx]'hq
          let qVar := tOffs.getD (baseT + ti) 0 + qIdx
          (∃ (j : ℕ) (hj : j < leftChildren.length),
            let U := leftChildren[j]'hj
            U.leftParentIdx = baseT + ti ∧
            ∃ (vIdx : ℕ) (hv : vIdx < U.tree.binaryNodes.length),
              let v := U.tree.binaryNodes[vIdx]'hv
              ∃ (y₁ y₂ : ℕ), y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
                ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
                  i₁ ≠ i₂ ∧ U.leftMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
                  U.leftMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList ∧
                  ∃ (j₁ j₂ : ℕ) (hj₁ : j₁ < v.children.length) (hj₂ : j₂ < v.children.length),
                    j₁ ≠ j₂ ∧ y₁ ∈ (v.children[j₁]'hj₁).leavesList ∧
                    y₂ ∈ (v.children[j₂]'hj₂).leavesList ∧
                    e = (qVar, leftOffs.getD j 0 + vIdx,
                      xor (decide (i₁ < i₂)) (decide (j₁ < j₂)))) ∨
          (∃ (j : ℕ) (hj : j < rightChildren.length),
            let U := rightChildren[j]'hj
            U.rightParentIdx = baseT + ti ∧
            ∃ (vIdx : ℕ) (hv : vIdx < U.tree.binaryNodes.length),
              let v := U.tree.binaryNodes[vIdx]'hv
              ∃ (y₁ y₂ : ℕ), y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
                ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
                  i₁ ≠ i₂ ∧ U.rightMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
                  U.rightMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList ∧
                  ∃ (j₁ j₂ : ℕ) (hj₁ : j₁ < v.children.length) (hj₂ : j₂ < v.children.length),
                    j₁ ≠ j₂ ∧ y₁ ∈ (v.children[j₁]'hj₁).leavesList ∧
                    y₂ ∈ (v.children[j₂]'hj₂).leavesList ∧
                    e = (qVar, rightOffs.getD j 0 + vIdx,
                      xor (decide (i₁ < i₂)) (decide (j₁ < j₂))))) ∧
    (∀ (ti : ℕ) (hti : ti < parents.length),
      let T := parents[ti]'hti
      ∀ (qIdx : ℕ) (hq : qIdx < T.tree.binaryNodes.length),
        let q := T.tree.binaryNodes[qIdx]'hq
        let qVar := tOffs.getD (baseT + ti) 0 + qIdx
        (∀ (j : ℕ) (hj : j < leftChildren.length),
          let U := leftChildren[j]'hj
          U.leftParentIdx = baseT + ti →
          (∃ y₁ y₂ i₁ i₂, y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
            ∃ (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
              i₁ ≠ i₂ ∧ U.leftMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
              U.leftMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList) →
          ∃ (vIdx : ℕ) (hv : vIdx < U.tree.binaryNodes.length),
            let v := U.tree.binaryNodes[vIdx]'hv
            ∃ (y₁ y₂ : ℕ), y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
              ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
                i₁ ≠ i₂ ∧ U.leftMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
                U.leftMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList ∧
                ∃ (j₁ j₂ : ℕ) (hj₁ : j₁ < v.children.length) (hj₂ : j₂ < v.children.length),
                  j₁ ≠ j₂ ∧ y₁ ∈ (v.children[j₁]'hj₁).leavesList ∧
                  y₂ ∈ (v.children[j₂]'hj₂).leavesList ∧
                  (qVar, leftOffs.getD j 0 + vIdx,
                    xor (decide (i₁ < i₂)) (decide (j₁ < j₂))) ∈ res) ∧
        (∀ (j : ℕ) (hj : j < rightChildren.length),
          let U := rightChildren[j]'hj
          U.rightParentIdx = baseT + ti →
          (∃ y₁ y₂ i₁ i₂, y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
            ∃ (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
              i₁ ≠ i₂ ∧ U.rightMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
              U.rightMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList) →
          ∃ (vIdx : ℕ) (hv : vIdx < U.tree.binaryNodes.length),
            let v := U.tree.binaryNodes[vIdx]'hv
            ∃ (y₁ y₂ : ℕ), y₁ < U.numLeaves ∧ y₂ < U.numLeaves ∧
              ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ < q.children.length) (hi₂ : i₂ < q.children.length),
                i₁ ≠ i₂ ∧ U.rightMap.getD y₁ 0 ∈ (q.children[i₁]'hi₁).leavesList ∧
                U.rightMap.getD y₂ 0 ∈ (q.children[i₂]'hi₂).leavesList ∧
                ∃ (j₁ j₂ : ℕ) (hj₁ : j₁ < v.children.length) (hj₂ : j₂ < v.children.length),
                  j₁ ≠ j₂ ∧ y₁ ∈ (v.children[j₁]'hj₁).leavesList ∧
                  y₂ ∈ (v.children[j₂]'hj₂).leavesList ∧
                  (qVar, rightOffs.getD j 0 + vIdx,
                    xor (decide (i₁ < i₂)) (decide (j₁ < j₂))) ∈ res)) ∧
    res.length ≤ acc.length +
      ((List.range parents.length).map fun d ↦
        (leftChildren.map fun U ↦ if U.leftParentIdx = baseT + d then U.numLeaves else 0).sum).sum +
      ((List.range parents.length).map fun d ↦
        (rightChildren.map fun U ↦
          if U.rightParentIdx = baseT + d then U.numLeaves else 0).sum).sum ∧
    (extractEdgesForParentListM tOffs leftChildren rightChildren leftOffs rightOffs
      baseT parents acc).time ≤
      parents.length + 2 * cellNodeCountSum parents +
      cellBinCount parents * (1 + (parents.map PyramidNode.numLeaves).sum +
        2 * cellNodeCountSum parents +
        2 * leftChildren.length + (leftChildren.map PyramidNode.numLeaves).sum +
        2 * rightChildren.length + (rightChildren.map PyramidNode.numLeaves).sum) +
      ((List.range parents.length).map fun d ↦
        (leftChildren.map fun U ↦
          if U.leftParentIdx = baseT + d then
            U.numLeaves * (2 * U.tree.nodeCount)
          else 0).sum).sum +
      ((List.range parents.length).map fun d ↦
        (rightChildren.map fun U ↦
          if U.rightParentIdx = baseT + d then
            U.numLeaves * (2 * U.tree.nodeCount)
          else 0).sum).sum := by
  have hmap_sum_le : ∀ (l : List PyramidNode) (f g : PyramidNode → ℕ),
      (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro l f g hfg
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hfg x List.mem_cons_self
      have h2 := ih fun y hy ↦ hfg y (List.mem_cons_of_mem _ hy)
      omega
  have hbind_r := @timeM_ret_bind
  have hbind_t := @timeM_time_bind
  have htick_t : stepTick.time = 1 := stepTick_time
  induction parents generalizing baseT acc with
  | nil =>
    rw [extractEdgesForParentListM_nil, cellBinCount_eq, cellNodeCountSum_eq]
    refine ⟨fun _ h ↦ h, fun _ h ↦ Or.inl h, fun _ h ↦ by simp at h,
      by simp,
      by simp⟩
  | cons T rest ih =>
    rw [extractEdgesForParentListM_cons]
    dsimp only
    rw [hbind_r, hbind_r, hbind_r, hbind_t, htick_t, hbind_t, hbind_t]
    obtain ⟨hTv, hTL, hTR⟩ := hP_valid 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hTv hTL hTR
    have hT_nd := ((PQTree.isCanonical_iff _).mp ((nodeBasicValid_iff T).mp hTv).1).1
    have hbn := PQTree.binaryNodesM_spec T.tree
    rw [hbn.1]
    have hqs_mem : ∀ q ∈ T.tree.binaryNodes, q.IsSubtreeOf T.tree ∧ q.IsBinaryNode :=
      fun q hq ↦ (PQTree.mem_binaryNodes_iff T.tree q).mp hq
    obtain ⟨h1_acc, h1_s, h1_c, h1_len, h1_t⟩ :=
      extractEdgesForQListM_spec hTv (tOffs.getD baseT 0) baseT leftChildren rightChildren
        leftOffs rightOffs hTL hTR 0 T.tree.binaryNodes hqs_mem acc
    set acc₁ := (extractEdgesForQListM T (tOffs.getD baseT 0) baseT leftChildren rightChildren
      leftOffs rightOffs 0 T.tree.binaryNodes acc).ret
    obtain ⟨h2_acc, h2_s, h2_c, h2_len, h2_t⟩ :=
      ih (baseT + 1) (fun ti hti ↦ by
        have h := hP_valid (ti + 1) (by simp at hti ⊢; omega)
        simpa only [show baseT + (ti + 1) = baseT + 1 + ti by omega,
          List.getElem_cons_succ] using h) acc₁
    refine ⟨fun e he ↦ h2_acc e (h1_acc e he), fun e he ↦ ?_, fun ti hti qIdx hq ↦ ?_, ?_, ?_⟩
    · rcases h2_s e he with h1 | ⟨ti, hti, qIdx, hq, hlr⟩
      · rcases h1_s e h1 with h0 | ⟨qIdx, hq, hlr⟩
        · exact Or.inl h0
        · exact Or.inr ⟨0, by simp, qIdx, hq, by simpa using hlr⟩
      · exact Or.inr ⟨ti + 1, by simp at hti ⊢; omega, qIdx, hq, by
          rw [show baseT + (ti + 1) = baseT + 1 + ti by omega]
          exact hlr⟩
    · cases ti with
      | zero =>
        obtain ⟨hL, hR⟩ := h1_c qIdx hq
        refine ⟨fun j hj hp hex ↦ ?_, fun j hj hp hex ↦ ?_⟩
        · obtain ⟨vIdx, hv, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
            j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, hmem⟩ := hL j hj (by simpa using hp) hex
          exact ⟨vIdx, hv, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
            j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, h2_acc _ (by simpa using hmem)⟩
        · obtain ⟨vIdx, hv, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
            j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, hmem⟩ := hR j hj (by simpa using hp) hex
          exact ⟨vIdx, hv, y₁, y₂, hy₁, hy₂, i₁, i₂, hi₁, hi₂, hne, hm₁, hm₂,
            j₁, j₂, hj₁, hj₂, hnj, hmy₁, hmy₂, h2_acc _ (by simpa using hmem)⟩
      | succ ti' =>
        rw [show baseT + (ti' + 1) = baseT + 1 + ti' by omega]
        exact h2_c ti' (by simp at hti ⊢; omega) qIdx hq
    · have hspL : (leftChildren.map fun U ↦ if U.leftParentIdx = baseT then
          (T.tree.binaryNodes.filter
            (PQTree.splitsPred fun a ↦ decide (a ∈ U.leftMap.toList))).length
          else 0).sum ≤
          (leftChildren.map fun U ↦ if U.leftParentIdx = baseT then U.numLeaves else 0).sum := by
        refine hmap_sum_le leftChildren _ _ fun U hU ↦ ?_
        by_cases hp : U.leftParentIdx = baseT
        · simp only [hp, ↓reduceIte]
          have hsz := ((hTL U hU).2 hp).1
          exact hsz ▸ binaryNodes_splitsPred_le_array hT_nd U.leftMap
        · simp [hp]
      have hspR : (rightChildren.map fun U ↦ if U.rightParentIdx = baseT then
          (T.tree.binaryNodes.filter
            (PQTree.splitsPred fun a ↦ decide (a ∈ U.rightMap.toList))).length
          else 0).sum ≤
          (rightChildren.map fun U ↦ if U.rightParentIdx = baseT then U.numLeaves else 0).sum := by
        refine hmap_sum_le rightChildren _ _ fun U hU ↦ ?_
        by_cases hp : U.rightParentIdx = baseT
        · simp only [hp, ↓reduceIte]
          have hsz := ((hTR U hU).2 hp).1
          exact hsz ▸ binaryNodes_splitsPred_le_array hT_nd U.rightMap
        · simp [hp]
      have hrng : ∀ (f : PyramidNode → ℕ) (cs : List PyramidNode),
          ((List.range (rest.length + 1)).map fun d ↦
            (cs.map fun U ↦ if f U = baseT + d then U.numLeaves else 0).sum).sum =
          (cs.map fun U ↦ if f U = baseT then U.numLeaves else 0).sum +
          ((List.range rest.length).map fun d ↦
            (cs.map fun U ↦ if f U = baseT + 1 + d then U.numLeaves else 0).sum).sum := by
        intro f cs
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Nat.add_zero]
        congr 1; congr 1
        exact List.map_congr_left fun d _ ↦ by
          dsimp only [Function.comp_apply]; congr 1; congr 1; funext U
          congr 2; omega
      dsimp only [acc₁] at h1_len h2_len ⊢
      simp only [List.length_cons]
      rw [hrng PyramidNode.leftParentIdx leftChildren,
        hrng PyramidNode.rightParentIdx rightChildren]
      omega
    · have hspL2 : (leftChildren.map fun U ↦ if U.leftParentIdx = baseT then
          (T.tree.binaryNodes.filter
            (PQTree.splitsPred fun a ↦ decide (a ∈ U.leftMap.toList))).length *
            (2 * U.tree.nodeCount) else 0).sum ≤
          (leftChildren.map fun U ↦ if U.leftParentIdx = baseT then
            U.numLeaves * (2 * U.tree.nodeCount) else 0).sum := by
        refine hmap_sum_le leftChildren _ _ fun U hU ↦ ?_
        by_cases hp : U.leftParentIdx = baseT
        · simp only [hp, ↓reduceIte]
          have hsz := ((hTL U hU).2 hp).1
          exact Nat.mul_le_mul_right _ (hsz ▸ binaryNodes_splitsPred_le_array hT_nd U.leftMap)
        · simp [hp]
      have hspR2 : (rightChildren.map fun U ↦ if U.rightParentIdx = baseT then
          (T.tree.binaryNodes.filter
            (PQTree.splitsPred fun a ↦ decide (a ∈ U.rightMap.toList))).length *
            (2 * U.tree.nodeCount) else 0).sum ≤
          (rightChildren.map fun U ↦ if U.rightParentIdx = baseT then
            U.numLeaves * (2 * U.tree.nodeCount) else 0).sum := by
        refine hmap_sum_le rightChildren _ _ fun U hU ↦ ?_
        by_cases hp : U.rightParentIdx = baseT
        · simp only [hp, ↓reduceIte]
          have hsz := ((hTR U hU).2 hp).1
          exact Nat.mul_le_mul_right _ (hsz ▸ binaryNodes_splitsPred_le_array hT_nd U.rightMap)
        · simp [hp]
      have hrng2 : ∀ (f : PyramidNode → ℕ) (cs : List PyramidNode),
          ((List.range (rest.length + 1)).map fun d ↦
            (cs.map fun U ↦
              if f U = baseT + d then U.numLeaves * (2 * U.tree.nodeCount) else 0).sum).sum =
          (cs.map fun U ↦ if f U = baseT then U.numLeaves * (2 * U.tree.nodeCount) else 0).sum +
          ((List.range rest.length).map fun d ↦
            (cs.map fun U ↦
              if f U = baseT + 1 + d then
                U.numLeaves * (2 * U.tree.nodeCount)
              else 0).sum).sum := by
        intro f cs
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Nat.add_zero]
        congr 1; congr 1
        exact List.map_congr_left fun d _ ↦ by
          dsimp only [Function.comp_apply]; congr 1; congr 1; funext U
          congr 2; omega
      dsimp only [acc₁] at h1_t h2_t ⊢
      simp only [List.length_cons, cellBinCount_eq, cellNodeCountSum_eq, List.map_cons,
        List.sum_cons] at h2_t ⊢
      rw [hrng2 PyramidNode.leftParentIdx leftChildren,
        hrng2 PyramidNode.rightParentIdx rightChildren]
      have hmul1 : T.tree.binaryNodes.length * (1 + T.numLeaves + 2 * T.tree.nodeCount +
          2 * leftChildren.length + (leftChildren.map PyramidNode.numLeaves).sum +
          2 * rightChildren.length + (rightChildren.map PyramidNode.numLeaves).sum) ≤
          T.tree.binaryNodes.length * (1 + (T.numLeaves + (rest.map PyramidNode.numLeaves).sum) +
            2 * (T.tree.nodeCount + (rest.map fun N ↦ N.tree.nodeCount).sum) +
            2 * leftChildren.length + (leftChildren.map PyramidNode.numLeaves).sum +
            2 * rightChildren.length + (rightChildren.map PyramidNode.numLeaves).sum) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmul2 : (rest.map fun N ↦ N.tree.binaryNodes.length).sum *
          (1 + (rest.map PyramidNode.numLeaves).sum +
            2 * (rest.map fun N ↦ N.tree.nodeCount).sum +
            2 * leftChildren.length + (leftChildren.map PyramidNode.numLeaves).sum +
            2 * rightChildren.length + (rightChildren.map PyramidNode.numLeaves).sum) ≤
          (rest.map fun N ↦ N.tree.binaryNodes.length).sum *
          (1 + (T.numLeaves + (rest.map PyramidNode.numLeaves).sum) +
            2 * (T.tree.nodeCount + (rest.map fun N ↦ N.tree.nodeCount).sum) +
            2 * leftChildren.length + (leftChildren.map PyramidNode.numLeaves).sum +
            2 * rightChildren.length + (rightChildren.map PyramidNode.numLeaves).sum) :=
        Nat.mul_le_mul_left _ (by omega)
      have hdist : (T.tree.binaryNodes.length + (rest.map fun N ↦ N.tree.binaryNodes.length).sum) *
          (1 + (T.numLeaves + (rest.map PyramidNode.numLeaves).sum) +
            2 * (T.tree.nodeCount + (rest.map fun N ↦ N.tree.nodeCount).sum) +
            2 * leftChildren.length + (leftChildren.map PyramidNode.numLeaves).sum +
            2 * rightChildren.length + (rightChildren.map PyramidNode.numLeaves).sum) =
          T.tree.binaryNodes.length * (1 + (T.numLeaves + (rest.map PyramidNode.numLeaves).sum) +
            2 * (T.tree.nodeCount + (rest.map fun N ↦ N.tree.nodeCount).sum) +
            2 * leftChildren.length + (leftChildren.map PyramidNode.numLeaves).sum +
            2 * rightChildren.length + (rightChildren.map PyramidNode.numLeaves).sum) +
          (rest.map fun N ↦ N.tree.binaryNodes.length).sum *
          (1 + (T.numLeaves + (rest.map PyramidNode.numLeaves).sum) +
            2 * (T.tree.nodeCount + (rest.map fun N ↦ N.tree.nodeCount).sum) +
            2 * leftChildren.length + (leftChildren.map PyramidNode.numLeaves).sum +
            2 * rightChildren.length + (rightChildren.map PyramidNode.numLeaves).sum) := by ring
      omega


end Papers.arxiv_2502_16621
