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

public import Papers.arxiv_2502_16621.SimPQPyramidPotential

import Mathlib.Tactic.Linarith

/-!
# Normalization Pyramid Builder, Cell Return Specs, and Level-0 Specification

This module implements the full Bläsius–Rutter normalization pyramid builder (`buildPyramidM`)
for alternating-path Simultaneous PQ-Ordering instances and establishes its cell-level and level-0
specifications:

* `buildLevel0M`, `buildLevel1M`, `buildLevelGe2M`, `buildLevelsGe2M`, `checkAllNonNullM`, and
  `buildPyramidM`.
* `checkAllNonNullM_spec`, `Level2NodeSpec`, `CellConflictWitness`, `buildNodesForMidM_ret_spec`,
  and `buildCellM_ret_spec`.
* `buildLevel0M_spec`: level-0 pyramid construction validity and linear time bound.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Full Pyramid Builder (`buildLevel0M` .. `buildPyramidM`) -/

/-- Build level `d = 0` (`cell[l, l] = [T_l.canonicalize.map Fin.val]`) for all `l < k`. -/
def buildLevel0M (S : SimPQInstance) (k : ℕ) (hk : k ≤ S.numNodes)
    (cells : Array (List PyramidNode)) :
    Cslib.Algorithms.Lean.TimeM ℕ (Option (Array (List PyramidNode))) :=
  scanRangeOptM
    (fun l cur ↦
      if hl : l < k then do
        let u : Fin S.numNodes := ⟨l, by omega⟩
        let T := S.tree u
        if T.isNull then
          pure Option.none
        else do
          let Tc ← T.canonicalizeM
          let Tn ← Tc.mapM Fin.val
          let node : PyramidNode := {
            numLeaves := S.leafBound u
            tree := Tn
            leftParentIdx := 0
            rightParentIdx := 0
            leftMap := #[]
            rightMap := #[]
            originMidIdx := 0
            originPNode := .empty
            midChildIdx := #[]
          }
          pure (some (cur.set! (l * k + l) [node]))
      else
        pure (some cur))
    0 k cells

/-- Build level `d = 1` (`cell[l, l + 1]`) for all `0 ≤ l < k - 1` from `arcsArr`. -/
def buildLevel1M (S : SimPQInstance) (k : ℕ) (hk : 2 * k - 1 = S.numNodes)
    (arcsArr : Array (SimPQArc S.numNodes S.leafBound)) (harcs : arcsArr.size = 2 * (k - 1))
    (cells : Array (List PyramidNode)) :
    Cslib.Algorithms.Lean.TimeM ℕ (Option (Array (List PyramidNode))) :=
  scanRangeOptM
    (fun l cur ↦
      if hl : l + 1 < k then do
        let aL := arcsArr[2 * l]'(by omega)
        let aR := arcsArr[2 * l + 1]'(by omega)
        let srcU : Fin S.numNodes := ⟨k + l, by omega⟩
        let tgtL : Fin S.numNodes := ⟨l, by omega⟩
        let tgtR : Fin S.numNodes := ⟨l + 1, by omega⟩
        if hMatch : aL.src = srcU ∧ aL.tgt = tgtL ∧ aR.src = srcU ∧ aR.tgt = tgtR then do
          let U := S.tree srcU
          if U.isNull then
            pure Option.none
          else do
            let r := S.leafBound srcU
            let _ ← stepTicks (2 * r + 2)
            let leftMap : Array ℕ :=
              Array.ofFn (fun x : Fin r ↦ (aL.leafMap (hMatch.1.symm ▸ x)).1)
            let rightMap : Array ℕ :=
              Array.ofFn (fun x : Fin r ↦ (aR.leafMap (hMatch.2.2.1.symm ▸ x)).1)
            match ((cur[l * k + l]?).getD []), ((cur[(l + 1) * k + (l + 1)]?).getD []) with
            | [nodeL], [nodeR] => do
              let projL ← projMapFinM nodeL.numLeaves r leftMap nodeL.tree
              let projR ← projMapFinM nodeR.numLeaves r rightMap nodeR.tree
              let Uc ← U.canonicalizeM
              let inter₁ ← pqIntersectFinM projL projR
              let inter₂ ← pqIntersectFinM inter₁ Uc
              if inter₂.isNull then
                pure Option.none
              else do
                let treeNat ← inter₂.mapM Fin.val
                let node : PyramidNode := {
                  numLeaves := r
                  tree := treeNat
                  leftParentIdx := 0
                  rightParentIdx := 0
                  leftMap := leftMap
                  rightMap := rightMap
                  originMidIdx := 0
                  originPNode := .empty
                  midChildIdx := #[]
                }
                pure (some (cur.set! (l * k + (l + 1)) [node]))
            | _, _ => pure Option.none
        else
          pure Option.none
      else
        pure (some cur))
    0 (k - 1) cells

/-- Build all cells at diagonal `d ≥ 2` (`cell[l, l + d]` for `0 ≤ l < k - d`). -/
def buildLevelGe2M (k d : ℕ) (cells : Array (List PyramidNode)) :
    Cslib.Algorithms.Lean.TimeM ℕ (Option (Array (List PyramidNode))) :=
  scanRangeOptM
    (fun l cur ↦ do
      let r := l + d
      let mids := (cur[(l + 1) * k + (r - 1)]?).getD []
      let candsL := (cur[l * k + (r - 1)]?).getD []
      let candsR := (cur[(l + 1) * k + r]?).getD []
      let res ← buildCellM candsL candsR 0 mids []
      match res with
      | Option.none => pure Option.none
      | some nodes => pure (some (cur.set! (l * k + r) nodes)))
    0 (k - d) cells

/-- Build all diagonals `d = 2, ..., k - 1`. -/
def buildLevelsGe2M (k : ℕ) (cells : Array (List PyramidNode)) :
    Cslib.Algorithms.Lean.TimeM ℕ (Option (Array (List PyramidNode))) :=
  scanRangeOptM (fun d cur ↦ buildLevelGe2M k d cur) 2 (k - 2) cells

/-- Check that no node tree in `S` is `.null`, in `O(S.numNodes)` ticks. -/
def checkAllNonNullM (S : SimPQInstance) : Cslib.Algorithms.Lean.TimeM ℕ Bool :=
  scanRangeM
    (fun u ok ↦
      if hu : u < S.numNodes then
        pure (ok && !(S.tree ⟨u, hu⟩).isNull)
      else pure ok)
    0 S.numNodes true

/-- Build the complete Bläsius–Rutter normalization pyramid for an alternating-path `SimPQInstance`.
Returns `Option.none` if the instance is malformed or infeasible (an empty intersection is found),
and `some pyr` otherwise. -/
def buildPyramidM (S : SimPQInstance) : Cslib.Algorithms.Lean.TimeM ℕ (Option Pyramid) := do
  let _ ← stepTick
  if S.numNodes = 0 then
    if S.arcs.isEmpty then
      pure (some { numSinks := 0, cells := #[] })
    else
      pure Option.none
  else do
    let k := (S.numNodes + 1) / 2
    if hk : 2 * k - 1 = S.numNodes then do
      let _ ← stepTicks (S.arcs.length + 1)
      let arcsArr := S.arcs.toArray
      if harcs : arcsArr.size = 2 * (k - 1) then do
        let allOk ← checkAllNonNullM S
        if !allOk then
          pure Option.none
        else do
          let _ ← stepTicks (k * k + 1)
          let initCells : Array (List PyramidNode) := Array.replicate (k * k) []
          let c0 ← buildLevel0M S k (by omega) initCells
          match c0 with
          | Option.none => pure Option.none
          | some cells0 => do
            let c1 ← buildLevel1M S k hk arcsArr harcs cells0
            match c1 with
            | Option.none => pure Option.none
            | some cells1 => do
              let c2 ← buildLevelsGe2M k cells1
              match c2 with
              | Option.none => pure Option.none
              | some cells2 => pure (some { numSinks := k, cells := cells2 })
      else
        pure Option.none
    else
      pure Option.none

/-- Unfolding equation for `buildLevel1M`. -/
theorem buildLevel1M_eq (S : SimPQInstance) (k : ℕ) (hk : 2 * k - 1 = S.numNodes)
    (arcsArr : Array (SimPQArc S.numNodes S.leafBound)) (harcs : arcsArr.size = 2 * (k - 1))
    (cells : Array (List PyramidNode)) :
    buildLevel1M S k hk arcsArr harcs cells =
      scanRangeOptM
        (fun l cur ↦
          if hl : l + 1 < k then do
            let aL := arcsArr[2 * l]'(by omega)
            let aR := arcsArr[2 * l + 1]'(by omega)
            let srcU : Fin S.numNodes := ⟨k + l, by omega⟩
            let tgtL : Fin S.numNodes := ⟨l, by omega⟩
            let tgtR : Fin S.numNodes := ⟨l + 1, by omega⟩
            if hMatch : aL.src = srcU ∧ aL.tgt = tgtL ∧ aR.src = srcU ∧ aR.tgt = tgtR then do
              let U := S.tree srcU
              if U.isNull then
                pure Option.none
              else do
                let r := S.leafBound srcU
                let _ ← stepTicks (2 * r + 2)
                let leftMap : Array ℕ :=
                  Array.ofFn (fun x : Fin r ↦ (aL.leafMap (hMatch.1.symm ▸ x)).1)
                let rightMap : Array ℕ :=
                  Array.ofFn (fun x : Fin r ↦ (aR.leafMap (hMatch.2.2.1.symm ▸ x)).1)
                match ((cur[l * k + l]?).getD []), ((cur[(l + 1) * k + (l + 1)]?).getD []) with
                | [nodeL], [nodeR] => do
                  let projL ← projMapFinM nodeL.numLeaves r leftMap nodeL.tree
                  let projR ← projMapFinM nodeR.numLeaves r rightMap nodeR.tree
                  let Uc ← U.canonicalizeM
                  let inter₁ ← pqIntersectFinM projL projR
                  let inter₂ ← pqIntersectFinM inter₁ Uc
                  if inter₂.isNull then
                    pure Option.none
                  else do
                    let treeNat ← inter₂.mapM Fin.val
                    let node : PyramidNode := {
                      numLeaves := r
                      tree := treeNat
                      leftParentIdx := 0
                      rightParentIdx := 0
                      leftMap := leftMap
                      rightMap := rightMap
                      originMidIdx := 0
                      originPNode := .empty
                      midChildIdx := #[]
                    }
                    pure (some (cur.set! (l * k + (l + 1)) [node]))
                | _, _ => pure Option.none
            else
              pure Option.none
          else
            pure (some cur))
        0 (k - 1) cells := by rfl

/-- Unfolding equation for `buildLevelGe2M`. -/
theorem buildLevelGe2M_eq (k d : ℕ) (cells : Array (List PyramidNode)) :
    buildLevelGe2M k d cells =
      scanRangeOptM
        (fun l cur ↦ do
          let r := l + d
          let mids := (cur[(l + 1) * k + (r - 1)]?).getD []
          let candsL := (cur[l * k + (r - 1)]?).getD []
          let candsR := (cur[(l + 1) * k + r]?).getD []
          let res ← buildCellM candsL candsR 0 mids []
          match res with
          | Option.none => pure Option.none
          | some nodes => pure (some (cur.set! (l * k + r) nodes)))
        0 (k - d) cells := by rfl

/-- Unfolding equation for `buildLevelsGe2M`. -/
theorem buildLevelsGe2M_eq (k : ℕ) (cells : Array (List PyramidNode)) :
    buildLevelsGe2M k cells =
      scanRangeOptM (fun d cur ↦ buildLevelGe2M k d cur) 2 (k - 2) cells := by rfl

/-- Unfolding equation for `buildPyramidM`. -/
theorem buildPyramidM_eq (S : SimPQInstance) :
    buildPyramidM S =
      (do
        let _ ← stepTick
        if S.numNodes = 0 then
          if S.arcs.isEmpty then
            pure (some { numSinks := 0, cells := #[] })
          else
            pure Option.none
        else do
          let k := (S.numNodes + 1) / 2
          if hk : 2 * k - 1 = S.numNodes then do
            let _ ← stepTicks (S.arcs.length + 1)
            let arcsArr := S.arcs.toArray
            if harcs : arcsArr.size = 2 * (k - 1) then do
              let allOk ← checkAllNonNullM S
              if !allOk then
                pure Option.none
              else do
                let _ ← stepTicks (k * k + 1)
                let initCells : Array (List PyramidNode) := Array.replicate (k * k) []
                let c0 ← buildLevel0M S k (by omega) initCells
                match c0 with
                | Option.none => pure Option.none
                | some cells0 => do
                  let c1 ← buildLevel1M S k hk arcsArr harcs cells0
                  match c1 with
                  | Option.none => pure Option.none
                  | some cells1 => do
                    let c2 ← buildLevelsGe2M k cells1
                    match c2 with
                    | Option.none => pure Option.none
                    | some cells2 => pure (some { numSinks := k, cells := cells2 })
            else
              pure Option.none
          else
            pure Option.none) := by rfl

/-! ### `checkAllNonNullM` Specification -/

/-- Exact specification and time bound of `checkAllNonNullM`. -/
theorem checkAllNonNullM_spec (S : SimPQInstance) :
    ((checkAllNonNullM S).ret = true ↔ ∀ u : Fin S.numNodes, S.tree u ≠ .null) ∧
    (checkAllNonNullM S).time ≤ S.numNodes := by
  let P : ℕ → Bool → Prop := fun m ok ↦
    ok = true ↔ ∀ (u : ℕ) (hu : u < m) (hs : u < S.numNodes), S.tree ⟨u, hs⟩ ≠ .null
  have hP0 : P 0 true := by
    simp only [P, true_iff]; intro _ h; omega
  have hscan := scanRangeM_time_le
    (fun u ok ↦ if hu : u < S.numNodes then pure (ok && !(S.tree ⟨u, hu⟩).isNull) else pure ok)
    P (fun _ ↦ 0) 0 S.numNodes true hP0 fun k ok _ hk hPk ↦ by
      simp only [Nat.zero_add] at hk
      refine ⟨?_, by simp [hk]⟩
      simp only [P, hk, ↓reduceDIte, Cslib.Algorithms.Lean.TimeM.ret_pure, Bool.and_eq_true,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq, isNull_eq_true_iff]
      dsimp only [P] at hPk
      rw [hPk]
      constructor
      · rintro ⟨hprev, hcur⟩ u hu hs
        by_cases huk : u = k
        · subst huk; exact hcur
        · exact hprev u (by omega) hs
      · intro hall
        exact ⟨fun u hu hs ↦ hall u (by omega) hs, hall k (by omega) hk⟩
  rw [checkAllNonNullM]
  simp only [Nat.zero_add] at hscan
  have hzero : ((List.range S.numNodes).map fun _ ↦ (0 : ℕ)).sum = 0 := by simp
  refine ⟨?_, by have := hscan.2; rw [hzero] at this; omega⟩
  have h1 := hscan.1
  dsimp only [P] at h1
  rw [h1]
  constructor
  · intro h u; exact h u.1 u.2 u.2
  · intro h u _ hs; exact h ⟨u, hs⟩

/-! ### Cell Construction Return Specifications (`buildNodesForMidM`, `buildCellM`) -/

/-- Exact validity predicate for a single level-`d ≥ 2` node `W` relative to `(mids, candsL,
candsR)`, including its representation characterization as the intersection of its parents'
projections. -/
def Level2NodeSpec (mids candsL candsR : List PyramidNode) (W : PyramidNode) : Prop :=
  NodeBasicValid W ∧ 2 ≤ W.numLeaves ∧
  ∃ (hm : W.originMidIdx < mids.length)
    (hlp : W.leftParentIdx < candsL.length)
    (hrp : W.rightParentIdx < candsR.length),
    let M := mids[W.originMidIdx]'hm
    let UL := candsL[W.leftParentIdx]'hlp
    let UR := candsR[W.rightParentIdx]'hrp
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
      W.midChildIdx.getD a 0 < W.midChildIdx.getD b 0) ∧
    (∀ l : List ℕ, W.tree.Represents l ↔
      ∃ l₀ : List (Fin W.numLeaves), l = l₀.map Fin.val ∧
        (UL.tree.proj (fun y ↦ decide (y ∈ W.leftMap.toList))).Represents
          (l₀.map fun x ↦ W.leftMap.getD x.1 0) ∧
        (UR.tree.proj (fun y ↦ decide (y ∈ W.rightMap.toList))).Represents
          (l₀.map fun x ↦ W.rightMap.getD x.1 0))

/-- Characterization of `Level2NodeSpec`. -/
theorem level2NodeSpec_iff (mids candsL candsR : List PyramidNode) (W : PyramidNode) :
    Level2NodeSpec mids candsL candsR W ↔
      NodeBasicValid W ∧ 2 ≤ W.numLeaves ∧
      ∃ (hm : W.originMidIdx < mids.length)
        (hlp : W.leftParentIdx < candsL.length)
        (hrp : W.rightParentIdx < candsR.length),
        let M := mids[W.originMidIdx]'hm
        let UL := candsL[W.leftParentIdx]'hlp
        let UR := candsR[W.rightParentIdx]'hrp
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
          W.midChildIdx.getD a 0 < W.midChildIdx.getD b 0) ∧
        (∀ l : List ℕ, W.tree.Represents l ↔
          ∃ l₀ : List (Fin W.numLeaves), l = l₀.map Fin.val ∧
            (UL.tree.proj (fun y ↦ decide (y ∈ W.leftMap.toList))).Represents
              (l₀.map fun x ↦ W.leftMap.getD x.1 0) ∧
            (UR.tree.proj (fun y ↦ decide (y ∈ W.rightMap.toList))).Represents
              (l₀.map fun x ↦ W.rightMap.getD x.1 0)) := Iff.rfl

/-- Conflict witness predicate when `buildCellM` returns `Option.none`. -/
def CellConflictWitness (mids candsL candsR : List PyramidNode) : Prop :=
  ∃ (midIdx : ℕ) (hm : midIdx < mids.length) (μ : PQTree ℕ),
    μ ∈ (mids[midIdx]'hm).tree.pNodes3 ∧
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
              (l₀.map fun x ↦ rightMap.getD x.1 0))

/-- Characterization of `CellConflictWitness`. -/
theorem cellConflictWitness_iff (mids candsL candsR : List PyramidNode) :
    CellConflictWitness mids candsL candsR ↔
      ∃ (midIdx : ℕ) (hm : midIdx < mids.length) (μ : PQTree ℕ),
        μ ∈ (mids[midIdx]'hm).tree.pNodes3 ∧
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
                  (l₀.map fun x ↦ rightMap.getD x.1 0)) := Iff.rfl

/-- Exact return specification of `buildNodesForMidM`. -/
theorem buildNodesForMidM_ret_spec (mids candsL candsR : List PyramidNode)
    (midIdx : ℕ) (hm : midIdx < mids.length) (acc : List PyramidNode)
    (hmid : NodeBasicValid (mids[midIdx]'hm))
    (hcandsL : ∀ U ∈ candsL, NodeBasicValid U ∧
      (U.rightParentIdx = midIdx →
        U.rightMap.size = U.numLeaves ∧
        NormalizedArc (fun i ↦ U.rightMap.getD i 0) U.tree (mids[midIdx]'hm).tree ∧
        ∀ y, y < U.numLeaves → U.rightMap.getD y 0 < (mids[midIdx]'hm).numLeaves))
    (hcandsR : ∀ U ∈ candsR, NodeBasicValid U ∧
      (U.leftParentIdx = midIdx →
        U.leftMap.size = U.numLeaves ∧
        NormalizedArc (fun i ↦ U.leftMap.getD i 0) U.tree (mids[midIdx]'hm).tree ∧
        ∀ y, y < U.numLeaves → U.leftMap.getD y 0 < (mids[midIdx]'hm).numLeaves))
    (huniqL : ∀ μ ∈ (mids[midIdx]'hm).tree.pNodes3,
      ∀ (i j : ℕ) (hi : i < candsL.length) (hj : j < candsL.length),
        (candsL[i]'hi).rightParentIdx = midIdx → (candsL[j]'hj).rightParentIdx = midIdx →
        HitsTwoChildren μ (candsL[i]'hi) (candsL[i]'hi).rightMap →
        HitsTwoChildren μ (candsL[j]'hj) (candsL[j]'hj).rightMap → i = j)
    (huniqR : ∀ μ ∈ (mids[midIdx]'hm).tree.pNodes3,
      ∀ (i j : ℕ) (hi : i < candsR.length) (hj : j < candsR.length),
        (candsR[i]'hi).leftParentIdx = midIdx → (candsR[j]'hj).leftParentIdx = midIdx →
        HitsTwoChildren μ (candsR[i]'hi) (candsR[i]'hi).leftMap →
        HitsTwoChildren μ (candsR[j]'hj) (candsR[j]'hj).leftMap → i = j)
    (hacc_spec : ∀ W ∈ acc, Level2NodeSpec mids candsL candsR W)
    (hacc_lt : ∀ W ∈ acc, W.originMidIdx < midIdx)
    (hacc_uniq : ∀ (i j : ℕ) (hi : i < acc.length) (hj : j < acc.length),
      (acc[i]'hi).originMidIdx = (acc[j]'hj).originMidIdx →
      (acc[i]'hi).originPNode = (acc[j]'hj).originPNode → i = j) :
    (∀ out, (buildNodesForMidM midIdx (mids[midIdx]'hm) candsL candsR acc).ret = some out →
      (∀ W ∈ acc, W ∈ out) ∧
      (∀ W ∈ out, Level2NodeSpec mids candsL candsR W) ∧
      (∀ W ∈ out, W.originMidIdx ≤ midIdx) ∧
      (∀ (i j : ℕ) (hi : i < out.length) (hj : j < out.length),
        (out[i]'hi).originMidIdx = (out[j]'hj).originMidIdx →
        (out[i]'hi).originPNode = (out[j]'hj).originPNode → i = j) ∧
      (∀ μ ∈ (mids[midIdx]'hm).tree.pNodes3,
        ∀ (lIdx : ℕ) (hlp : lIdx < candsL.length) (rIdx : ℕ) (hrp : rIdx < candsR.length),
          let UL := candsL[lIdx]'hlp
          let UR := candsR[rIdx]'hrp
          UL.rightParentIdx = midIdx → UR.leftParentIdx = midIdx →
          HitsTwoChildren μ UL UL.rightMap → HitsTwoChildren μ UR UR.leftMap →
          (∃ c₁ c₂, c₁ ≠ c₂ ∧ ChildHit μ UL UL.rightMap c₁ ∧ ChildHit μ UR UR.leftMap c₁ ∧
            ChildHit μ UL UL.rightMap c₂ ∧ ChildHit μ UR UR.leftMap c₂) →
          ∃ W ∈ out, W.originMidIdx = midIdx ∧ W.originPNode = μ ∧
            W.leftParentIdx = lIdx ∧ W.rightParentIdx = rIdx ∧
            ∀ c, ChildHit μ UL UL.rightMap c → ChildHit μ UR UR.leftMap c →
              ∃ idx, idx < W.numLeaves ∧ W.midChildIdx.getD idx 0 = c)) ∧
    ((buildNodesForMidM midIdx (mids[midIdx]'hm) candsL candsR acc).ret = Option.none →
      CellConflictWitness mids candsL candsR) := by
  set M := mids[midIdx]'hm
  obtain ⟨hM_can, hM_ne, _⟩ := (nodeBasicValid_iff M).mp hmid
  have hp3_nd : M.tree.pNodes3.Nodup := by
    have hMcan := (PQTree.isCanonical_iff M.tree).mp hM_can
    rcases hMcan.2 with hnull | hempty | hcs
    · exact absurd hnull hM_ne
    · rw [hempty, PQTree.pNodes3_empty]; exact List.nodup_nil
    · exact PQTree.pNodes3_nodup hMcan.1 hcs
  let fstep : PQTree ℕ → List PyramidNode →
      Cslib.Algorithms.Lean.TimeM ℕ (Option (List PyramidNode)) :=
    fun μ cur ↦ do
      let r ← buildPNodeChildM midIdx M μ candsL candsR
      match r with
      | Option.none => pure Option.none
      | some Option.none => pure (some cur)
      | some (some node) => pure (some (node :: cur))
  let Inv : List (PQTree ℕ) → List PyramidNode → Prop := fun pre cur ↦
    (∀ W ∈ acc, W ∈ cur) ∧
    (∀ W ∈ cur, Level2NodeSpec mids candsL candsR W) ∧
    (∀ W ∈ cur, W.originMidIdx < midIdx ∨ (W.originMidIdx = midIdx ∧ W.originPNode ∈ pre)) ∧
    (∀ (i j : ℕ) (hi : i < cur.length) (hj : j < cur.length),
      (cur[i]'hi).originMidIdx = (cur[j]'hj).originMidIdx →
      (cur[i]'hi).originPNode = (cur[j]'hj).originPNode → i = j) ∧
    (∀ μ ∈ pre,
      ∀ (lIdx : ℕ) (hlp : lIdx < candsL.length) (rIdx : ℕ) (hrp : rIdx < candsR.length),
        let UL := candsL[lIdx]'hlp
        let UR := candsR[rIdx]'hrp
        UL.rightParentIdx = midIdx → UR.leftParentIdx = midIdx →
        HitsTwoChildren μ UL UL.rightMap → HitsTwoChildren μ UR UR.leftMap →
        (∃ c₁ c₂, c₁ ≠ c₂ ∧ ChildHit μ UL UL.rightMap c₁ ∧ ChildHit μ UR UR.leftMap c₁ ∧
          ChildHit μ UL UL.rightMap c₂ ∧ ChildHit μ UR UR.leftMap c₂) →
        ∃ W ∈ cur, W.originMidIdx = midIdx ∧ W.originPNode = μ ∧
          W.leftParentIdx = lIdx ∧ W.rightParentIdx = rIdx ∧
          ∀ c, ChildHit μ UL UL.rightMap c → ChildHit μ UR UR.leftMap c →
            ∃ idx, idx < W.numLeaves ∧ W.midChildIdx.getD idx 0 = c)
  have hInv0 : Inv [] acc :=
    ⟨fun _ h ↦ h, hacc_spec, fun W hW ↦ Or.inl (hacc_lt W hW), hacc_uniq,
      fun _ h ↦ absurd h List.not_mem_nil⟩
  have hfold : ∀ (pre suf : List (PQTree ℕ)) (cur : List PyramidNode),
      pre ++ suf = M.tree.pNodes3 → Inv pre cur →
      (∀ out, (foldOptMTime fstep suf cur).ret = some out → Inv M.tree.pNodes3 out) ∧
      ((foldOptMTime fstep suf cur).ret = Option.none →
        CellConflictWitness mids candsL candsR) := by
    intro pre suf
    induction suf generalizing pre with
    | nil =>
      intro cur heq hI
      rw [List.append_nil] at heq; subst heq
      refine ⟨fun out hout ↦ ?_, fun hnone ↦ ?_⟩
      · rw [foldOptMTime_nil] at hout
        simp only [Option.some.injEq, Cslib.Algorithms.Lean.TimeM.ret_pure] at hout
        subst hout; exact hI
      · rw [foldOptMTime_nil] at hnone
        cases hnone
    | cons μ rest ih =>
      intro cur heq hI
      have hμ_mem : μ ∈ M.tree.pNodes3 := by rw [← heq]; simp
      have hμ_notin : μ ∉ pre := by
        have hnd' : (pre ++ μ :: rest).Nodup := heq ▸ hp3_nd
        rw [List.nodup_append] at hnd'
        intro hm; exact hnd'.2.2 μ hm μ List.mem_cons_self rfl
      obtain ⟨hret_some, hret_none, hret_fail⟩ :=
        buildPNodeChildM_ret_spec midIdx M μ candsL candsR hmid hμ_mem hcandsL hcandsR
          (huniqL μ hμ_mem) (huniqR μ hμ_mem)
      rw [foldOptMTime_cons]
      dsimp only [fstep]
      simp only [Cslib.Algorithms.Lean.TimeM.ret_bind]
      cases hres : (buildPNodeChildM midIdx M μ candsL candsR).ret with
      | none =>
        simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]
        refine ⟨(fun _ h ↦ by cases h), fun _ ↦ ?_⟩
        exact (cellConflictWitness_iff _ _ _).mpr ⟨midIdx, hm, μ, hμ_mem, hret_fail hres⟩
      | some o =>
        cases o with
        | none =>
          simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]
          have hI' : Inv (pre ++ [μ]) cur := by
            refine ⟨hI.1, hI.2.1, fun W hW ↦ ?_, hI.2.2.2.1, fun μ' hμ' lIdx hlp rIdx hrp
              hpL hpR hhL hhR hex ↦ ?_⟩
            · rcases hI.2.2.1 W hW with hlt | ⟨heqm, hmp⟩
              · exact Or.inl hlt
              · exact Or.inr ⟨heqm, List.mem_append_left _ hmp⟩
            · rw [List.mem_append, List.mem_singleton] at hμ'
              rcases hμ' with hmp | rfl
              · exact hI.2.2.2.2 μ' hmp lIdx hlp rIdx hrp hpL hpR hhL hhR hex
              · exact absurd hex (hret_none hres lIdx hlp rIdx hrp hpL hpR hhL hhR)
          exact ih (pre ++ [μ]) cur (by simpa [List.append_assoc] using heq) hI'
        | some node =>
          simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]
          obtain ⟨hnb, h2l, _, hmid_eq, hμ_eq, hlp, hrp, hpL, hpR, hszL, hszR, hszM,
            harcL, harcR, hidx, hstr, hcov, hrep⟩ := hret_some node hres
          have hnode_spec : Level2NodeSpec mids candsL candsR node := by
            rw [level2NodeSpec_iff]
            refine ⟨hnb, h2l, hmid_eq.symm ▸ hm, hlp, hrp, ?_, ?_, ?_, hszL, hszR, hszM,
              harcL, harcR, ?_, hstr, hrep⟩
            · have hMeq : mids[node.originMidIdx]'(hmid_eq.symm ▸ hm) = M := by
                simp only [hmid_eq]; rfl
              rw [hMeq, hμ_eq]; exact hμ_mem
            · rw [hmid_eq]; exact hpL
            · rw [hmid_eq]; exact hpR
            · intro i hi; rw [hμ_eq]; exact hidx i hi
          have hnode_fresh : ∀ W ∈ cur,
              W.originMidIdx = node.originMidIdx → W.originPNode ≠ node.originPNode := by
            intro W hW hm_eq hp_eq
            rw [hmid_eq] at hm_eq; rw [hμ_eq] at hp_eq
            rcases hI.2.2.1 W hW with hlt | ⟨_, hmp⟩
            · omega
            · exact hμ_notin (hp_eq ▸ hmp)
          have hI' : Inv (pre ++ [μ]) (node :: cur) := by
            refine ⟨fun W hW ↦ List.mem_cons_of_mem _ (hI.1 W hW),
              fun W hW ↦ (List.mem_cons.mp hW).elim (fun h ↦ h ▸ hnode_spec) (hI.2.1 W),
              fun W hW ↦ ?_, fun i j hi hj hm_eq hp_eq ↦ ?_,
              fun μ' hμ' lIdx hlp' rIdx hrp' hpL' hpR' hhL' hhR' hex ↦ ?_⟩
            · rcases List.mem_cons.mp hW with rfl | hW'
              · exact Or.inr ⟨hmid_eq, by simp [hμ_eq]⟩
              · rcases hI.2.2.1 W hW' with hlt | ⟨heqm, hmp⟩
                · exact Or.inl hlt
                · exact Or.inr ⟨heqm, List.mem_append_left _ hmp⟩
            · cases i with
              | zero =>
                cases j with
                | zero => rfl
                | succ j' =>
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hm_eq hp_eq
                  exact absurd hp_eq.symm (hnode_fresh _
                    (List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hm_eq.symm)
              | succ i' =>
                cases j with
                | zero =>
                  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hm_eq hp_eq
                  exact absurd hp_eq (hnode_fresh _
                    (List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hm_eq)
                | succ j' =>
                  simp only [List.getElem_cons_succ] at hm_eq hp_eq
                  exact congrArg Nat.succ (hI.2.2.2.1 i' j' (Nat.lt_of_succ_lt_succ hi)
                    (Nat.lt_of_succ_lt_succ hj) hm_eq hp_eq)
            · rw [List.mem_append, List.mem_singleton] at hμ'
              rcases hμ' with hmp | rfl
              · obtain ⟨W, hW, h1, h2, h3, h4, h5⟩ :=
                  hI.2.2.2.2 μ' hmp lIdx hlp' rIdx hrp' hpL' hpR' hhL' hhR' hex
                exact ⟨W, List.mem_cons_of_mem _ hW, h1, h2, h3, h4, h5⟩
              · have heqL : lIdx = node.leftParentIdx := by
                  have hnodeL_hits : HitsTwoChildren μ' (candsL[node.leftParentIdx]'hlp)
                      (candsL[node.leftParentIdx]'hlp).rightMap := by
                    refine (hitsTwoChildren_iff _ _ _).mpr ⟨node.midChildIdx.getD 0 0,
                      node.midChildIdx.getD 1 0, Nat.ne_of_lt (hstr 0 1 (by omega) (by omega)
                        (by omega)), ?_, ?_⟩
                    · obtain ⟨hL0, _, hc0, hmL0, _⟩ := hidx 0 (by omega)
                      exact (childHit_iff _ _ _ _).mpr ⟨hc0, node.leftMap.getD 0 0, hL0, hmL0⟩
                    · obtain ⟨hL1, _, hc1, hmL1, _⟩ := hidx 1 (by omega)
                      exact (childHit_iff _ _ _ _).mpr ⟨hc1, node.leftMap.getD 1 0, hL1, hmL1⟩
                  exact huniqL μ' hμ_mem lIdx node.leftParentIdx hlp' hlp hpL' hpL hhL' hnodeL_hits
                have heqR : rIdx = node.rightParentIdx := by
                  have hnodeR_hits : HitsTwoChildren μ' (candsR[node.rightParentIdx]'hrp)
                      (candsR[node.rightParentIdx]'hrp).leftMap := by
                    refine (hitsTwoChildren_iff _ _ _).mpr ⟨node.midChildIdx.getD 0 0,
                      node.midChildIdx.getD 1 0, Nat.ne_of_lt (hstr 0 1 (by omega) (by omega)
                        (by omega)), ?_, ?_⟩
                    · obtain ⟨_, hR0, hc0, _, hmR0⟩ := hidx 0 (by omega)
                      exact (childHit_iff _ _ _ _).mpr ⟨hc0, node.rightMap.getD 0 0, hR0, hmR0⟩
                    · obtain ⟨_, hR1, hc1, _, hmR1⟩ := hidx 1 (by omega)
                      exact (childHit_iff _ _ _ _).mpr ⟨hc1, node.rightMap.getD 1 0, hR1, hmR1⟩
                  exact huniqR μ' hμ_mem rIdx node.rightParentIdx hrp' hrp hpR' hpR hhR'
                    hnodeR_hits
                subst heqL; subst heqR
                exact ⟨node, List.mem_cons_self, hmid_eq, hμ_eq, rfl, rfl, hcov⟩
          exact ih (pre ++ [μ]) (node :: cur) (by simpa [List.append_assoc] using heq) hI'
  rw [buildNodesForMidM_eq]
  simp only [(PQTree.pNodes3M_spec M.tree).1, Cslib.Algorithms.Lean.TimeM.ret_bind]
  obtain ⟨hsome, hnone⟩ := hfold [] M.tree.pNodes3 acc rfl hInv0
  refine ⟨fun out hout ↦ ?_, hnone⟩
  have hI := hsome out hout
  exact ⟨hI.1, hI.2.1, fun W hW ↦ (hI.2.2.1 W hW).elim (fun h ↦ by omega) (fun h ↦ by omega),
    hI.2.2.2.1, hI.2.2.2.2⟩

/-- Exact return specification of `buildCellM` at cell `(l, r)` (`l + 2 ≤ r < k`) on any partial
valid pyramid through diagonal `r - l - 1`. -/
theorem PyramidPartialValid.buildCellM_ret_spec {S : SimPQInstance} {k : ℕ}
    {hk : 2 * k - 1 = S.numNodes} {maxD : ℕ} {cells : Array (List PyramidNode)}
    (hv : PyramidPartialValid S k hk maxD cells)
    {l r : ℕ} (hlr : l + 2 ≤ r) (hrk : r < k) (hd : r - l - 1 ≤ maxD) :
    let mids := cellAt k cells (l + 1) (r - 1)
    let candsL := cellAt k cells l (r - 1)
    let candsR := cellAt k cells (l + 1) r
    (∀ nodes, (buildCellM candsL candsR 0 mids []).ret = some nodes →
      (∀ W ∈ nodes, Level2NodeSpec mids candsL candsR W) ∧
      (∀ (i j : ℕ) (hi : i < nodes.length) (hj : j < nodes.length),
        (nodes[i]'hi).originMidIdx = (nodes[j]'hj).originMidIdx →
        (nodes[i]'hi).originPNode = (nodes[j]'hj).originPNode → i = j) ∧
      (∀ (midIdx : ℕ) (hm : midIdx < mids.length),
        let M := mids[midIdx]'hm
        ∀ μ ∈ M.tree.pNodes3,
          ∀ (lIdx : ℕ) (hlp : lIdx < candsL.length) (rIdx : ℕ) (hrp : rIdx < candsR.length),
            let UL := candsL[lIdx]'hlp
            let UR := candsR[rIdx]'hrp
            UL.rightParentIdx = midIdx → UR.leftParentIdx = midIdx →
            HitsTwoChildren μ UL UL.rightMap → HitsTwoChildren μ UR UR.leftMap →
            (∃ c₁ c₂, c₁ ≠ c₂ ∧ ChildHit μ UL UL.rightMap c₁ ∧ ChildHit μ UR UR.leftMap c₁ ∧
              ChildHit μ UL UL.rightMap c₂ ∧ ChildHit μ UR UR.leftMap c₂) →
            ∃ W ∈ nodes, W.originMidIdx = midIdx ∧ W.originPNode = μ ∧
              W.leftParentIdx = lIdx ∧ W.rightParentIdx = rIdx ∧
              ∀ c, ChildHit μ UL UL.rightMap c → ChildHit μ UR UR.leftMap c →
                ∃ idx, idx < W.numLeaves ∧ W.midChildIdx.getD idx 0 = c)) ∧
    ((buildCellM candsL candsR 0 mids []).ret = Option.none →
      CellConflictWitness mids candsL candsR) := by
  dsimp only
  set mids := cellAt k cells (l + 1) (r - 1)
  set candsL := cellAt k cells l (r - 1)
  set candsR := cellAt k cells (l + 1) r
  have hcandsL_ok : ∀ (midIdx : ℕ) (hm : midIdx < mids.length),
      ∀ U ∈ candsL, NodeBasicValid U ∧
        (U.rightParentIdx = midIdx →
          U.rightMap.size = U.numLeaves ∧
          NormalizedArc (fun i ↦ U.rightMap.getD i 0) U.tree (mids[midIdx]'hm).tree ∧
          ∀ y, y < U.numLeaves → U.rightMap.getD y 0 < (mids[midIdx]'hm).numLeaves) := by
    intro midIdx hm U hU
    refine ⟨hv.basic l (r - 1) (by omega) (by omega) (by omega) U hU, fun hp ↦ ?_⟩
    obtain ⟨_, hrp, _, hszR, _, harcR, _, hltR⟩ :=
      hv.parent_arcs (by omega : l < r - 1) (by omega) (by omega) hU
    have hM_eq : (cellAt k cells (l + 1) (r - 1))[U.rightParentIdx]'hrp = mids[midIdx]'hm := by
      simp only [hp]; rfl
    exact ⟨hszR, hM_eq ▸ harcR, hM_eq ▸ hltR⟩
  have hcandsR_ok : ∀ (midIdx : ℕ) (hm : midIdx < mids.length),
      ∀ U ∈ candsR, NodeBasicValid U ∧
        (U.leftParentIdx = midIdx →
          U.leftMap.size = U.numLeaves ∧
          NormalizedArc (fun i ↦ U.leftMap.getD i 0) U.tree (mids[midIdx]'hm).tree ∧
          ∀ y, y < U.numLeaves → U.leftMap.getD y 0 < (mids[midIdx]'hm).numLeaves) := by
    intro midIdx hm U hU
    refine ⟨hv.basic (l + 1) r (by omega) hrk (by omega) U hU, fun hp ↦ ?_⟩
    obtain ⟨hlp, _, hszL, _, harcL, _, hltL, _⟩ :=
      hv.parent_arcs (by omega : l + 1 < r) hrk (by omega) hU
    have hM_eq : (cellAt k cells (l + 1) (r - 1))[U.leftParentIdx]'hlp = mids[midIdx]'hm := by
      simp only [hp]; rfl
    exact ⟨hszL, hM_eq ▸ harcL, hM_eq ▸ hltL⟩
  have huniqL_ok : ∀ (midIdx : ℕ) (hm : midIdx < mids.length)
      (μ : PQTree ℕ) (_hμ : μ ∈ (mids[midIdx]'hm).tree.pNodes3)
      (i j : ℕ) (hi : i < candsL.length) (hj : j < candsL.length),
      (candsL[i]'hi).rightParentIdx = midIdx → (candsL[j]'hj).rightParentIdx = midIdx →
      HitsTwoChildren μ (candsL[i]'hi) (candsL[i]'hi).rightMap →
      HitsTwoChildren μ (candsL[j]'hj) (candsL[j]'hj).rightMap → i = j := by
    intro midIdx hm μ hμ i j hi hj hp1 hp2 hh1 hh2
    have hl1 : l + 1 - 1 = l := by omega
    exact hv.two_fixed_left (l := l + 1) (r := r - 1) (by omega) (by omega) (by omega)
      (by omega) hm hμ (by simpa [hl1] using hi) (by simpa [hl1] using hj)
      (by simpa [hl1] using hp1) (by simpa [hl1] using hp2)
      (by simpa [hl1] using hh1) (by simpa [hl1] using hh2)
  have huniqR_ok : ∀ (midIdx : ℕ) (hm : midIdx < mids.length)
      (μ : PQTree ℕ) (_hμ : μ ∈ (mids[midIdx]'hm).tree.pNodes3)
      (i j : ℕ) (hi : i < candsR.length) (hj : j < candsR.length),
      (candsR[i]'hi).leftParentIdx = midIdx → (candsR[j]'hj).leftParentIdx = midIdx →
      HitsTwoChildren μ (candsR[i]'hi) (candsR[i]'hi).leftMap →
      HitsTwoChildren μ (candsR[j]'hj) (candsR[j]'hj).leftMap → i = j := by
    intro midIdx hm μ hμ i j hi hj hp1 hp2 hh1 hh2
    have hr1 : r - 1 + 1 = r := by omega
    exact hv.two_fixed_right (l := l + 1) (r := r - 1) (by omega) (by omega) (by omega)
      hm hμ (by simpa [hr1] using hi) (by simpa [hr1] using hj)
      (by simpa [hr1] using hp1) (by simpa [hr1] using hp2)
      (by simpa [hr1] using hh1) (by simpa [hr1] using hh2)
  let Inv : ℕ → List PyramidNode → Prop := fun m acc ↦
    (∀ W ∈ acc, Level2NodeSpec mids candsL candsR W) ∧
    (∀ W ∈ acc, W.originMidIdx < m) ∧
    (∀ (i j : ℕ) (hi : i < acc.length) (hj : j < acc.length),
      (acc[i]'hi).originMidIdx = (acc[j]'hj).originMidIdx →
      (acc[i]'hi).originPNode = (acc[j]'hj).originPNode → i = j) ∧
    (∀ (midIdx : ℕ) (hm : midIdx < mids.length), midIdx < m →
      let M := mids[midIdx]'hm
      ∀ μ ∈ M.tree.pNodes3,
        ∀ (lIdx : ℕ) (hlp : lIdx < candsL.length) (rIdx : ℕ) (hrp : rIdx < candsR.length),
          let UL := candsL[lIdx]'hlp
          let UR := candsR[rIdx]'hrp
          UL.rightParentIdx = midIdx → UR.leftParentIdx = midIdx →
          HitsTwoChildren μ UL UL.rightMap → HitsTwoChildren μ UR UR.leftMap →
          (∃ c₁ c₂, c₁ ≠ c₂ ∧ ChildHit μ UL UL.rightMap c₁ ∧ ChildHit μ UR UR.leftMap c₁ ∧
            ChildHit μ UL UL.rightMap c₂ ∧ ChildHit μ UR UR.leftMap c₂) →
          ∃ W ∈ acc, W.originMidIdx = midIdx ∧ W.originPNode = μ ∧
            W.leftParentIdx = lIdx ∧ W.rightParentIdx = rIdx ∧
            ∀ c, ChildHit μ UL UL.rightMap c → ChildHit μ UR UR.leftMap c →
              ∃ idx, idx < W.numLeaves ∧ W.midChildIdx.getD idx 0 = c)
  have hrec : ∀ (midIdx : ℕ) (suf acc : List PyramidNode)
      (_hlen : midIdx + suf.length = mids.length),
      (∀ i (hi : i < suf.length), suf[i]'hi = mids[midIdx + i]'(by omega)) →
      Inv midIdx acc →
      (∀ out, (buildCellM candsL candsR midIdx suf acc).ret = some out → Inv mids.length out) ∧
      ((buildCellM candsL candsR midIdx suf acc).ret = Option.none →
        CellConflictWitness mids candsL candsR) := by
    intro midIdx suf
    induction suf generalizing midIdx with
    | nil =>
      intro acc hlen _ hI
      have hm_eq : midIdx = mids.length := by simpa using hlen
      subst hm_eq
      refine ⟨fun out hout ↦ ?_, fun hnone ↦ ?_⟩
      · rw [buildCellM_nil] at hout
        simp only [Option.some.injEq, Cslib.Algorithms.Lean.TimeM.ret_pure] at hout
        subst hout; exact hI
      · rw [buildCellM_nil] at hnone
        simp at hnone
    | cons mid rest ih =>
      intro acc hlen hget hI
      have hm0 : midIdx < mids.length := by simp only [List.length_cons] at hlen; omega
      have hmid_eq : mid = mids[midIdx]'hm0 := by
        have h0 := hget 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at h0
        exact h0
      have hmid_v : NodeBasicValid (mids[midIdx]'hm0) :=
        hv.basic (l + 1) (r - 1) (by omega) (by omega) (by omega) _ (List.getElem_mem hm0)
      obtain ⟨hns_some, hns_none⟩ := buildNodesForMidM_ret_spec mids candsL candsR midIdx hm0 acc
        hmid_v (hcandsL_ok midIdx hm0) (hcandsR_ok midIdx hm0)
        (huniqL_ok midIdx hm0) (huniqR_ok midIdx hm0) hI.1 hI.2.1 hI.2.2.1
      rw [buildCellM_cons]
      simp only [hmid_eq, Cslib.Algorithms.Lean.TimeM.ret_bind]
      cases hres : (buildNodesForMidM midIdx (mids[midIdx]'hm0) candsL candsR acc).ret with
      | none =>
        simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]
        exact ⟨(fun _ h ↦ by cases h), fun _ ↦ hns_none hres⟩
      | some acc₁ =>
        obtain ⟨hsub, hsp₁, hle₁, huniq₁, hcomp₁⟩ := hns_some acc₁ hres
        have hI₁ : Inv (midIdx + 1) acc₁ := by
          refine ⟨hsp₁, fun W hW ↦ Nat.lt_succ_of_le (hle₁ W hW), huniq₁,
            fun mIdx hm hlt μ hμ lIdx hlp rIdx hrp hpL hpR hhL hhR hex ↦ ?_⟩
          by_cases heqm : mIdx = midIdx
          · subst heqm; exact hcomp₁ μ hμ lIdx hlp rIdx hrp hpL hpR hhL hhR hex
          · obtain ⟨W, hW, h1, h2, h3, h4, h5⟩ :=
              hI.2.2.2 mIdx hm (by omega) μ hμ lIdx hlp rIdx hrp hpL hpR hhL hhR hex
            exact ⟨W, hsub W hW, h1, h2, h3, h4, h5⟩
        exact ih (midIdx + 1) acc₁ (by simp only [List.length_cons] at hlen; omega)
          (fun i hi ↦ by
            have h := hget (i + 1) (by simp; omega)
            simp only [List.getElem_cons_succ] at h
            rw [h]; congr 1; omega)
          hI₁
  have hInv0 : Inv 0 [] := ⟨(fun _ h ↦ by cases h), (fun _ h ↦ by cases h),
    (fun _ _ h ↦ by simp at h), (fun _ _ h ↦ by omega)⟩
  obtain ⟨hs, hn⟩ := hrec 0 mids [] (by simp) (fun _ _ ↦ by simp) hInv0
  refine ⟨fun nodes hnodes ↦ ?_, hn⟩
  have hI := hs nodes hnodes
  exact ⟨hI.1, hI.2.2.1, fun mIdx hm ↦ hI.2.2.2 mIdx hm hm⟩

/-! ### Level-0 and Level-1 Specifications -/

/-- Exact specification and linear time bound of `buildLevel0M`. -/
theorem buildLevel0M_spec (S : SimPQInstance) (k : ℕ) (hk : 2 * k - 1 = S.numNodes)
    (hk_pos : 0 < k) (harcs : S.arcs.length = 2 * (k - 1))
    (hep : ∀ j, j + 1 < k →
      ∀ (h1 : 2 * j < S.arcs.length) (h2 : 2 * j + 1 < S.arcs.length),
        (S.arcs[2 * j]'h1).src.1 = k + j ∧ (S.arcs[2 * j]'h1).tgt.1 = j ∧
        (S.arcs[2 * j + 1]'h2).src.1 = k + j ∧ (S.arcs[2 * j + 1]'h2).tgt.1 = j + 1)
    (hnn : ∀ u : Fin S.numNodes, S.tree u ≠ .null) :
    (∃ cells0, (buildLevel0M S k (by omega) (Array.replicate (k * k) [])).ret = some cells0 ∧
      PyramidPartialValid S k hk 0 cells0) ∧
    (buildLevel0M S k (by omega) (Array.replicate (k * k) [])).time ≤
      k + ((List.range k).map fun l ↦
        if hl : l < k then
          4 * (S.tree ⟨l, by omega⟩).nodeCount + 4 * S.leafBound ⟨l, by omega⟩ + 3
        else 0).sum := by
  let P : ℕ → Array (List PyramidNode) → Prop := fun m cur ↦
    cur.size = k * k ∧
    ∀ l (hl : l < m) (hlk : l < k),
      ∃ N, cellAt k cur l l = [N] ∧
        NodeBasicValid N ∧
        N.numLeaves = S.leafBound ⟨l, by omega⟩ ∧
        N.tree = (S.tree ⟨l, by omega⟩).canonicalize.map Fin.val
  have hP0 : P 0 (Array.replicate (k * k) []) := ⟨Array.size_replicate, fun _ hl ↦ by omega⟩
  let bnd : ℕ → ℕ := fun l ↦
    if hl : l < k then
      4 * (S.tree ⟨l, by omega⟩).nodeCount + 4 * S.leafBound ⟨l, by omega⟩ + 3
    else 0
  have hstep_gen : ∀ l (cur : Array (List PyramidNode)), l < k → P l cur →
      let step := fun (l : ℕ) (cur : Array (List PyramidNode)) ↦
        if hl : l < k then do
          let u : Fin S.numNodes := ⟨l, by omega⟩
          let T := S.tree u
          if T.isNull then
            pure Option.none
          else do
            let Tc ← T.canonicalizeM
            let Tn ← Tc.mapM Fin.val
            let node : PyramidNode := {
              numLeaves := S.leafBound u
              tree := Tn
              leftParentIdx := 0
              rightParentIdx := 0
              leftMap := #[]
              rightMap := #[]
              originMidIdx := 0
              originPNode := .empty
              midChildIdx := #[]
            }
            pure (some (cur.set! (l * k + l) [node]))
        else
          pure (some cur)
      (∃ cur', (step l cur).ret = some cur' ∧ P (l + 1) cur') ∧ (step l cur).time ≤ bnd l := by
    intro l cur hlk hPl
    dsimp only
    set u : Fin S.numNodes := ⟨l, by omega⟩
    have hTne : S.tree u ≠ .null := hnn u
    have hTnull : (S.tree u).isNull = false := by
      cases h : (S.tree u).isNull
      · rfl
      · exact absurd ((isNull_eq_true_iff _).mp h) hTne
    have hTwf : (S.tree u).WellFormed := S.tree_wf u
    have hTcan : (S.tree u).canonicalize.IsCanonical := PQTree.canonicalize_isCanonical hTwf
    have hTc_ne : (S.tree u).canonicalize ≠ .null := PQTree.canonicalize_ne_null hTwf hTne
    have hTc_perm : (S.tree u).canonicalize.leavesList.Perm (List.finRange (S.leafBound u)) := by
      have hnd1 : (S.tree u).canonicalize.leavesList.Nodup :=
        ((PQTree.isCanonical_iff _).mp hTcan).1
      refine (List.perm_ext_iff_of_nodup hnd1 (List.nodup_finRange _)).mpr fun x ↦ ?_
      rw [PQTree.canonicalize_eq_proj_true, PQTree.leavesList_proj]
      simp only [List.filter_true, List.mem_finRange, iff_true]
      have hlv := S.tree_leaves u hTne
      have hx : x ∈ (S.tree u).leaves := by rw [hlv]; exact Finset.mem_univ x
      exact (PQTree.mem_leaves _ _).mp hx
    have hTn_can : ((S.tree u).canonicalize.map Fin.val).IsCanonical :=
      PQTree.map_isCanonical hTcan fun x _ y _ h ↦ Fin.ext h
    have hTn_ne : (S.tree u).canonicalize.map Fin.val ≠ .null :=
      PQTree.map_ne_null Fin.val hTc_ne
    have hTn_perm : ((S.tree u).canonicalize.map Fin.val).leavesList.Perm
        (List.range (S.leafBound u)) := by
      rw [PQTree.leavesList_map]
      have h1 := hTc_perm.map Fin.val
      have h2 : (List.finRange (S.leafBound u)).map Fin.val = List.range (S.leafBound u) :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      rwa [h2] at h1
    have hmap_sp := PQTree.mapM_spec Fin.val (S.tree u).canonicalizeM.ret
    have hcan_ret := PQTree.canonicalizeM_ret (S.tree u)
    have hcan_t := PQTree.canonicalizeM_time_le (S.tree u)
    have hTc_nc : (S.tree u).canonicalize.nodeCount ≤ 2 * S.leafBound u + 1 := by
      have h1 := hTcan.nodeCount_le
      rw [hTc_perm.length_eq, List.length_finRange] at h1; exact h1
    have hTnull' : (S.tree ⟨l, by omega⟩).isNull = false := hTnull
    simp only [hlk, ↓reduceDIte, hTnull', Bool.false_eq_true, ↓reduceIte, add_zero,
      Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
      Cslib.Algorithms.Lean.TimeM.ret_pure, Cslib.Algorithms.Lean.TimeM.time_pure]
    let node : PyramidNode := {
      numLeaves := S.leafBound u
      tree := ((S.tree u).canonicalizeM.ret.mapM Fin.val).ret
      leftParentIdx := 0
      rightParentIdx := 0
      leftMap := #[]
      rightMap := #[]
      originMidIdx := 0
      originPNode := .empty
      midChildIdx := #[]
    }
    refine ⟨⟨cur.set! (l * k + l) [node], rfl, by simp [hPl.1],
      fun l' hl' hlk' ↦ ?_⟩, ?_⟩
    · have hget := cells_set_getD cur hPl.1 hlk hlk hlk' hlk' [node]
      rw [cellAt_eq, hget]
      by_cases heql : l' = l
      · subst heql
        simp only [and_self, ↓reduceIte]
        refine ⟨node, rfl, ?_, rfl, ?_⟩
        · rw [nodeBasicValid_iff]
          dsimp only [node]; rw [hmap_sp.1, hcan_ret]
          exact ⟨hTn_can, hTn_ne, hTn_perm⟩
        · dsimp only [node]; rw [hmap_sp.1, hcan_ret]
      · simp only [heql, false_and, ↓reduceIte]
        rw [← cellAt_eq]
        exact hPl.2 l' (by omega) hlk'
    · have hmt := hmap_sp.2
      rw [hcan_ret] at hmt
      simp only [bnd, hlk, ↓reduceDIte]
      change (S.tree u).canonicalizeM.time + ((S.tree u).canonicalizeM.ret.mapM Fin.val).time ≤
        4 * (S.tree u).nodeCount + 4 * S.leafBound u + 3
      rw [hcan_ret]
      omega
  have hscan_t := (scanRangeOptM_spec _ P bnd 0 k (Array.replicate (k * k) []) hP0
    fun l cur _ hlk hPl ↦ by
      simp only [Nat.zero_add] at hlk
      obtain ⟨⟨cur', hret, hP'⟩, ht⟩ := hstep_gen l cur hlk hPl
      refine ⟨fun a' ha' ↦ ?_, ht⟩
      rw [hret] at ha'; cases ha'; exact hP').2
  obtain ⟨cells0, hret0, hPk⟩ := scanRangeOptM_some_of_step_some _ P 0 k
    (Array.replicate (k * k) []) hP0 fun l cur _ hlk hPl ↦ by
      simp only [Nat.zero_add] at hlk
      exact (hstep_gen l cur hlk hPl).1
  simp only [Nat.zero_add] at hPk
  refine ⟨⟨cells0, hret0, ?_⟩, ?_⟩
  · refine ⟨hk_pos, harcs, hep, hPk.1, hnn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l r hlr hrk hd N hN
      have heq : l = r := by omega
      subst heq
      obtain ⟨N0, hcell, hnb, _, _⟩ := hPk.2 l hrk hrk
      rw [hcell, List.mem_singleton] at hN; subst hN; exact hnb
    · intro l hl
      obtain ⟨N0, hcell, _, hnl, htr⟩ := hPk.2 l hl hl
      exact ⟨N0, hcell, hnl, htr⟩
    · intro _ _ h1; omega
    · intro l r hlr _ hd; omega
    · intro l r hlr _ hd; omega
    · intro l r hlr _ hd; omega
  · rw [buildLevel0M]
    simpa [bnd, Nat.zero_add] using hscan_t


end Papers.arxiv_2502_16621
