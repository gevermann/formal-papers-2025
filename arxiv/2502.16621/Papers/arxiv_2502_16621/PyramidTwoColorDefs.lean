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

public import Papers.arxiv_2502_16621.SimPQPyramidSound

import Mathlib.Tactic.Linarith

/-!
# Binary-Node 2-Coloring Constraint Extraction Definitions and Local Primitives

This module defines the `O(nodeCount)` binary split-node locator (`findSplitBinIdxM`), the
splitting-count upper bound (`PQTree.binaryNodes_splitsPred_length_le`), the linear-time split
pair scanner (`findFirstSplitPairM`), and the quadratic-time 2-coloring constraint extractor
(`extractTwoColorM`) over a Bläsius–Rutter normalization pyramid.

## Main definitions

* `findSplitBinIdxM`: locates the DFS index in `T.binaryNodes` and child indices `(iX, iY)` of the
  split node of two leaves `(x, y)` in `T` (when that split node is binary), in `O(T.nodeCount)`
  time.
* `PQTree.splitsPred`: boolean predicate testing whether a node has at least two children
  containing leaves satisfying `p`.
* `findFirstSplitPairM`: finds two leaves of a child node landing in distinct children of a parent
  binary node in `O(n)` time.
* `buildVarOffsetsM`, `extractRawEdgesM`, `rawToSignedEdgesM`, `extractTwoColorM`: full
  signed-graph extraction from a completed `Pyramid`.

## Main results

* `findSplitBinIdxM_spec`: exact correctness and `≤ 2 * T.nodeCount` time bound of
  `findSplitBinIdxM`.
* `PQTree.binaryNodes_splitsPred_length_le`: at most `(T.leavesList.filter p).length` binary nodes
  of `T` split leaves satisfying `p`.
* `findFirstSplitPairM_spec`: exact soundness, completeness, and `= n` time bound of
  `findFirstSplitPairM`.
-/

public section

namespace Papers.arxiv_2502_16621

/-! ### Linear-Time Binary Split-Node Index Finder (`findSplitBinIdxM`) -/

/-- State threaded across children in `findSplitBinAuxM`: `(childIdx, gotX, gotY, curBin, found)`.
-/
private abbrev SplitScanSt := ℕ × Option ℕ × Option ℕ × ℕ × Option (ℕ × ℕ × ℕ)

/-- Local left fold in `Cslib.Algorithms.Lean.TimeM ℕ`, charging `1` tick per list element. -/
private def foldSplitM {α β : Type} (f : α → β → Cslib.Algorithms.Lean.TimeM ℕ β) :
    List α → β → Cslib.Algorithms.Lean.TimeM ℕ β
  | [], acc => pure acc
  | a :: rest, acc => do
    let _ ← stepTick
    let acc₁ ← f a acc
    foldSplitM f rest acc₁

/-- Bottom-up DFS returning `(hasX, hasY, binCount, splitInfo)` where `splitInfo = some (bIdx, iX,
iY)` gives the index `bIdx` in `T.binaryNodes` and child indices `(iX, iY)` of the binary split
node of `(x, y)` in `T`. -/
def findSplitBinAuxM (x y : ℕ) :
    PQTree ℕ → Cslib.Algorithms.Lean.TimeM ℕ (Bool × Bool × ℕ × Option (ℕ × ℕ × ℕ))
  | .null => do
    let _ ← stepTick
    pure (false, false, 0, Option.none)
  | .empty => do
    let _ ← stepTick
    pure (false, false, 0, Option.none)
  | .leaf a => do
    let _ ← stepTick
    pure (decide (a = x), decide (a = y), 0, Option.none)
  | .pNode cs => do
    let _ ← stepTick
    let isBin : Bool := decide (cs.length = 2)
    let selfCnt : ℕ := if isBin then 1 else 0
    let st ← foldSplitM
      (fun (c : {t : PQTree ℕ // t ∈ cs}) (st : SplitScanSt) ↦ do
        let (cIdx, gotX, gotY, curBin, found) := st
        let (hX, hY, cnt, subRes) ← findSplitBinAuxM x y c.1
        let gotX' := if hX then some cIdx else gotX
        let gotY' := if hY then some cIdx else gotY
        let found' := match found with
          | some res => some res
          | Option.none => match subRes with
            | some (bIdx, iX, iY) => some (curBin + bIdx, iX, iY)
            | Option.none => Option.none
        pure (cIdx + 1, gotX', gotY', curBin + cnt, found'))
      cs.attach (0, Option.none, Option.none, selfCnt, Option.none)
    let (_, gotX, gotY, curBin, found) := st
    let finalFound := match found with
      | some res => some res
      | Option.none => match gotX, gotY with
        | some iX, some iY =>
          if isBin && decide (iX ≠ iY) then some (0, iX, iY) else Option.none
        | _, _ => Option.none
    pure (gotX.isSome, gotY.isSome, curBin, finalFound)
  | .qNode cs => do
    let _ ← stepTick
    let isBin : Bool := decide (3 ≤ cs.length)
    let selfCnt : ℕ := if isBin then 1 else 0
    let st ← foldSplitM
      (fun (c : {t : PQTree ℕ // t ∈ cs}) (st : SplitScanSt) ↦ do
        let (cIdx, gotX, gotY, curBin, found) := st
        let (hX, hY, cnt, subRes) ← findSplitBinAuxM x y c.1
        let gotX' := if hX then some cIdx else gotX
        let gotY' := if hY then some cIdx else gotY
        let found' := match found with
          | some res => some res
          | Option.none => match subRes with
            | some (bIdx, iX, iY) => some (curBin + bIdx, iX, iY)
            | Option.none => Option.none
        pure (cIdx + 1, gotX', gotY', curBin + cnt, found'))
      cs.attach (0, Option.none, Option.none, selfCnt, Option.none)
    let (_, gotX, gotY, curBin, found) := st
    let finalFound := match found with
      | some res => some res
      | Option.none => match gotX, gotY with
        | some iX, some iY =>
          if isBin && decide (iX ≠ iY) then some (0, iX, iY) else Option.none
        | _, _ => Option.none
    pure (gotX.isSome, gotY.isSome, curBin, finalFound)
termination_by T => sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem c.2
    first | (simp only [PQTree.pNode.sizeOf_spec]; omega)
          | (simp only [PQTree.qNode.sizeOf_spec]; omega)

/-- Locate the binary split node index in `T.binaryNodes` and child indices `(iX, iY)` for leaves
`(x, y)` in `T`, in `O(T.nodeCount)` time. -/
def findSplitBinIdxM (x y : ℕ) (T : PQTree ℕ) :
    Cslib.Algorithms.Lean.TimeM ℕ (Option (ℕ × ℕ × ℕ)) := do
  let (_, _, _, res) ← findSplitBinAuxM x y T
  pure res

/-- Helper: children-scan specification shared by `pNode` and `qNode` in `findSplitBinAuxM`. -/
private theorem findSplitBinAuxM_fold_spec (x y : ℕ) (cs : List (PQTree ℕ))
    (ih : ∀ c ∈ cs, c.leavesList.Nodup →
      let r := (findSplitBinAuxM x y c).ret
      r.1 = decide (x ∈ c.leavesList) ∧
      r.2.1 = decide (y ∈ c.leavesList) ∧
      r.2.2.1 = c.binaryNodes.length ∧
      (∀ bIdx iX iY, r.2.2.2 = some (bIdx, iX, iY) →
        ∃ hb : bIdx < c.binaryNodes.length,
          let v := c.binaryNodes[bIdx]'hb
          ∃ hiX : iX < v.children.length, ∃ hiY : iY < v.children.length,
            iX ≠ iY ∧ x ∈ (v.children[iX]'hiX).leavesList ∧
            y ∈ (v.children[iY]'hiY).leavesList) ∧
      (∀ v, v.IsSubtreeOf c → v.IsBinaryNode → IsSplitNode v x y → r.2.2.2.isSome = true) ∧
      (findSplitBinAuxM x y c).time + 1 ≤ 2 * c.nodeCount)
    (l : List {t : PQTree ℕ // t ∈ cs}) (baseIdx : ℕ)
    (hnd : ((l.map Subtype.val).flatMap PQTree.leavesList).Nodup)
    (gotX0 gotY0 : Option ℕ) (curBin0 : ℕ) (found0 : Option (ℕ × ℕ × ℕ)) :
    let step : {t : PQTree ℕ // t ∈ cs} → SplitScanSt → Cslib.Algorithms.Lean.TimeM ℕ SplitScanSt :=
      fun c st ↦ do
        let (cIdx, gotX, gotY, curBin, found) := st
        let (hX, hY, cnt, subRes) ← findSplitBinAuxM x y c.1
        let gotX' := if hX then some cIdx else gotX
        let gotY' := if hY then some cIdx else gotY
        let found' := match found with
          | some res => some res
          | Option.none => match subRes with
            | some (bIdx, iX, iY) => some (curBin + bIdx, iX, iY)
            | Option.none => Option.none
        pure (cIdx + 1, gotX', gotY', curBin + cnt, found')
    let r := (foldSplitM step l (baseIdx, gotX0, gotY0, curBin0, found0)).ret
    let ds := l.map Subtype.val
    let flats := ds.flatMap PQTree.binaryNodes
    r.1 = baseIdx + l.length ∧
    ((∀ i, r.2.1 = some i →
        gotX0 = some i ∨
        ∃ (j : ℕ) (hj : j < ds.length), i = baseIdx + j ∧ x ∈ (ds[j]'hj).leavesList) ∧
      (∀ j (hj : j < ds.length), x ∈ (ds[j]'hj).leavesList → r.2.1.isSome = true) ∧
      (gotX0.isSome = true → r.2.1.isSome = true)) ∧
    ((∀ i, r.2.2.1 = some i →
        gotY0 = some i ∨
        ∃ (j : ℕ) (hj : j < ds.length), i = baseIdx + j ∧ y ∈ (ds[j]'hj).leavesList) ∧
      (∀ j (hj : j < ds.length), y ∈ (ds[j]'hj).leavesList → r.2.2.1.isSome = true) ∧
      (gotY0.isSome = true → r.2.2.1.isSome = true)) ∧
    r.2.2.2.1 = curBin0 + flats.length ∧
    (∀ bIdx iX iY, r.2.2.2.2 = some (bIdx, iX, iY) →
      found0 = some (bIdx, iX, iY) ∨
      ∃ (k : ℕ) (hk : k < flats.length), bIdx = curBin0 + k ∧
        let v := flats[k]'hk
        ∃ hiX : iX < v.children.length, ∃ hiY : iY < v.children.length,
          iX ≠ iY ∧ x ∈ (v.children[iX]'hiX).leavesList ∧
          y ∈ (v.children[iY]'hiY).leavesList) ∧
    (found0.isSome = true → r.2.2.2.2.isSome = true) ∧
    (∀ c ∈ ds, ∀ v, v.IsSubtreeOf c → v.IsBinaryNode → IsSplitNode v x y →
      r.2.2.2.2.isSome = true) ∧
    (foldSplitM step l (baseIdx, gotX0, gotY0, curBin0, found0)).time ≤
      2 * (ds.map PQTree.nodeCount).sum := by
  intro step
  have hbind_r : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
      (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).ret = (f m.ret).ret := fun _ _ ↦ rfl
  have hbind_t : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
      (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).time = m.time + (f m.ret).time :=
    fun _ _ ↦ rfl
  have hpure_r : ∀ {α : Type} (v : α), (pure v : Cslib.Algorithms.Lean.TimeM ℕ α).ret = v :=
    fun _ ↦ rfl
  have hpure_t : ∀ {α : Type} (v : α), (pure v : Cslib.Algorithms.Lean.TimeM ℕ α).time = 0 :=
    fun _ ↦ rfl
  have htick_t : stepTick.time = 1 := rfl
  induction l generalizing baseIdx gotX0 gotY0 curBin0 found0 with
  | nil =>
    refine ⟨by simp [foldSplitM],
      ⟨fun i hi ↦ Or.inl hi, fun j hj ↦ by simp at hj, fun h ↦ h⟩,
      ⟨fun i hi ↦ Or.inl hi, fun j hj ↦ by simp at hj, fun h ↦ h⟩,
      by simp [foldSplitM],
      fun _ _ _ h ↦ Or.inl h, fun h ↦ h, fun c hc ↦ by simp at hc,
      by simp [foldSplitM]⟩
  | cons a rest ihL =>
    obtain ⟨c, hc⟩ := a
    rw [List.map_cons, List.flatMap_cons, List.nodup_append] at hnd
    obtain ⟨hhX, hhY, hcnt, hsub_some, hsub_comp, hct⟩ := ih c hc hnd.1
    rw [foldSplitM]
    set res_c := (findSplitBinAuxM x y c).ret
    set gotX1 : Option ℕ := if res_c.1 = true then some baseIdx else gotX0
    set gotY1 : Option ℕ := if res_c.2.1 = true then some baseIdx else gotY0
    set found1 : Option (ℕ × ℕ × ℕ) := match found0 with
      | some res => some res
      | Option.none => match res_c.2.2.2 with
        | some (bIdx, iX, iY) => some (curBin0 + bIdx, iX, iY)
        | Option.none => Option.none
    have hstep_r : (step ⟨c, hc⟩ (baseIdx, gotX0, gotY0, curBin0, found0)).ret =
        (baseIdx + 1, gotX1, gotY1, curBin0 + res_c.2.2.1, found1) := rfl
    have hstep_t : (step ⟨c, hc⟩ (baseIdx, gotX0, gotY0, curBin0, found0)).time =
        (findSplitBinAuxM x y c).time := by
      dsimp only [step]; rw [hbind_t, hpure_t, add_zero]
    have hfold_r : (do
        let _ ← stepTick
        let acc₁ ← step ⟨c, hc⟩ (baseIdx, gotX0, gotY0, curBin0, found0)
        foldSplitM step rest acc₁).ret =
        (foldSplitM step rest (baseIdx + 1, gotX1, gotY1, curBin0 + res_c.2.2.1, found1)).ret := by
      rw [hbind_r, hbind_r, hstep_r]
    have hfold_t : (do
        let _ ← stepTick
        let acc₁ ← step ⟨c, hc⟩ (baseIdx, gotX0, gotY0, curBin0, found0)
        foldSplitM step rest acc₁).time =
        1 + (findSplitBinAuxM x y c).time +
          (foldSplitM step rest
            (baseIdx + 1, gotX1, gotY1, curBin0 + res_c.2.2.1, found1)).time := by
      rw [hbind_t, htick_t, hbind_t, hstep_t, hstep_r]; omega
    obtain ⟨hr1, ⟨hX_s, hX_m, hX_p⟩, ⟨hY_s, hY_m, hY_p⟩, hr_cnt, hf_s, hf_p, hf_c, hrt⟩ :=
      ihL (baseIdx + 1) hnd.2.1 gotX1 gotY1 (curBin0 + res_c.2.2.1) found1
    rw [hfold_r, hfold_t]
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · intro i hi
      rcases hX_s i hi with h1 | ⟨j, hj, hij, hxm⟩
      · dsimp only [gotX1] at h1
        by_cases hx : res_c.1 = true
        · rw [ite_eq_left hx] at h1
          have hi_eq : baseIdx = i := Option.some.inj h1
          have hxm : x ∈ c.leavesList := of_decide_eq_true (hhX ▸ hx)
          exact Or.inr ⟨0, by simp, by omega, by simpa using hxm⟩
        · rw [ite_eq_right hx] at h1; exact Or.inl h1
      · exact Or.inr ⟨j + 1, by simp at hj ⊢; omega, by omega, by simpa using hxm⟩
    · intro j hj hxm
      cases j with
      | zero =>
        have hx : res_c.1 = true := hhX ▸ decide_eq_true (by simpa using hxm)
        exact hX_p (by simp [gotX1, hx])
      | succ j' =>
        exact hX_m j' (by simp at hj ⊢; omega) (by simpa using hxm)
    · intro hg
      refine hX_p ?_
      dsimp only [gotX1]; split_ifs <;> [rfl; exact hg]
    · intro i hi
      rcases hY_s i hi with h1 | ⟨j, hj, hij, hym⟩
      · dsimp only [gotY1] at h1
        by_cases hy : res_c.2.1 = true
        · rw [ite_eq_left hy] at h1
          have hi_eq : baseIdx = i := Option.some.inj h1
          have hym : y ∈ c.leavesList := of_decide_eq_true (hhY ▸ hy)
          exact Or.inr ⟨0, by simp, by omega, by simpa using hym⟩
        · rw [ite_eq_right hy] at h1; exact Or.inl h1
      · exact Or.inr ⟨j + 1, by simp at hj ⊢; omega, by omega, by simpa using hym⟩
    · intro j hj hym
      cases j with
      | zero =>
        have hy : res_c.2.1 = true := hhY ▸ decide_eq_true (by simpa using hym)
        exact hY_p (by simp [gotY1, hy])
      | succ j' =>
        exact hY_m j' (by simp at hj ⊢; omega) (by simpa using hym)
    · intro hg
      refine hY_p ?_
      dsimp only [gotY1]; split_ifs <;> [rfl; exact hg]
    · simp only [List.map_cons, List.flatMap_cons, List.length_append]
      rw [hr_cnt, hcnt]; omega
    · intro bIdx iX iY hres
      rcases hf_s bIdx iX iY hres with h1 | ⟨k, hk, hbk, hiX, hiY, hne, hxm, hym⟩
      · dsimp only [found1] at h1
        cases hf0 : found0 with
        | some z => rw [hf0] at h1; exact Or.inl h1
        | none =>
          rw [hf0] at h1
          cases hsr : res_c.2.2.2 with
          | none => rw [hsr] at h1; cases h1
          | some p =>
            obtain ⟨b', iX', iY'⟩ := p
            rw [hsr] at h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl, rfl⟩ := h1
            obtain ⟨hb', hiX', hiY', hne', hx', hy'⟩ := hsub_some b' iX' iY' hsr
            have hkb : b' < (c.binaryNodes ++
                (rest.map Subtype.val).flatMap PQTree.binaryNodes).length := by
              rw [List.length_append]; omega
            refine Or.inr ⟨b', by simpa using hkb, rfl, ?_⟩
            have hget : ((⟨c, hc⟩ :: rest).map Subtype.val |>.flatMap
                PQTree.binaryNodes)[b']'(by simpa using hkb) =
                c.binaryNodes[b']'hb' := by
              simp [List.map_cons, List.flatMap_cons, List.getElem_append_left hb']
            simpa only [hget] using ⟨hiX', hiY', hne', hx', hy'⟩
      · have hkb : c.binaryNodes.length + k <
            (c.binaryNodes ++ (rest.map Subtype.val).flatMap PQTree.binaryNodes).length := by
          rw [List.length_append]; omega
        refine Or.inr ⟨c.binaryNodes.length + k, by simpa using hkb, by rw [hbk, hcnt]; omega, ?_⟩
        have hget : ((⟨c, hc⟩ :: rest).map Subtype.val |>.flatMap
            PQTree.binaryNodes)[c.binaryNodes.length + k]'(by simpa using hkb) =
            ((rest.map Subtype.val).flatMap PQTree.binaryNodes)[k]'hk := by
          simp [List.map_cons, List.flatMap_cons, List.getElem_append_right (Nat.le_add_right _ _)]
        simpa only [hget] using ⟨hiX, hiY, hne, hxm, hym⟩
    · intro hf0
      refine hf_p ?_
      dsimp only [found1]
      cases h : found0 with
      | none => rw [h] at hf0; cases hf0
      | some z => rfl
    · intro c' hc' v hv hvb hvsp
      simp only [List.map_cons, List.mem_cons] at hc'
      rcases hc' with rfl | hrest
      · have hsr := hsub_comp v hv hvb hvsp
        refine hf_p ?_
        dsimp only [found1]
        cases found0 with
        | some _ => rfl
        | none =>
          cases h : res_c.2.2.2 with
          | none => rw [h] at hsr; cases hsr
          | some _ => rfl
      · exact hf_c c' hrest v hv hvb hvsp
    · simp only [List.map_cons, List.sum_cons]; omega

/-- Exact specification and linear time bound of `findSplitBinAuxM`. -/
theorem findSplitBinAuxM_spec (x y : ℕ) (T : PQTree ℕ) (hnd : T.leavesList.Nodup) :
    let r := (findSplitBinAuxM x y T).ret
    r.1 = decide (x ∈ T.leavesList) ∧
    r.2.1 = decide (y ∈ T.leavesList) ∧
    r.2.2.1 = T.binaryNodes.length ∧
    (∀ bIdx iX iY, r.2.2.2 = some (bIdx, iX, iY) →
      ∃ hb : bIdx < T.binaryNodes.length,
        let v := T.binaryNodes[bIdx]'hb
        ∃ hiX : iX < v.children.length, ∃ hiY : iY < v.children.length,
          iX ≠ iY ∧ x ∈ (v.children[iX]'hiX).leavesList ∧
          y ∈ (v.children[iY]'hiY).leavesList) ∧
    (∀ v, v.IsSubtreeOf T → v.IsBinaryNode → IsSplitNode v x y → r.2.2.2.isSome = true) ∧
    (findSplitBinAuxM x y T).time + 1 ≤ 2 * T.nodeCount := by
  match T with
  | .null =>
    rw [findSplitBinAuxM]
    refine ⟨by simp,
      by simp,
      by simp [PQTree.binaryNodes_null],
      fun _ _ _ h ↦ by simp at h,
      fun v hv _ hsp ↦ by
        rw [PQTree.isSubtreeOf_null] at hv; subst hv
        obtain ⟨_, _, hi, _⟩ := (isSplitNode_iff _ _ _).mp hsp; simp at hi,
      by simp⟩
  | .empty =>
    rw [findSplitBinAuxM]
    refine ⟨by simp,
      by simp,
      by simp [PQTree.binaryNodes_empty],
      fun _ _ _ h ↦ by simp at h,
      fun v hv _ hsp ↦ by
        rw [PQTree.isSubtreeOf_empty] at hv; subst hv
        obtain ⟨_, _, hi, _⟩ := (isSplitNode_iff _ _ _).mp hsp; simp at hi,
      by simp⟩
  | .leaf a =>
    rw [findSplitBinAuxM]
    refine ⟨by simp [eq_comm],
      by simp [eq_comm],
      by simp [PQTree.binaryNodes_leaf],
      fun _ _ _ h ↦ by simp at h,
      fun v hv _ hsp ↦ by
        rw [PQTree.isSubtreeOf_leaf] at hv; subst hv
        obtain ⟨_, _, hi, _⟩ := (isSplitNode_iff _ _ _).mp hsp; simp at hi,
      by simp⟩
  | .pNode cs =>
    rw [PQTree.leavesList_pNode] at hnd
    have hih : ∀ c ∈ cs, c.leavesList.Nodup → _ := fun c hc hndc ↦ findSplitBinAuxM_spec x y c hndc
    have hmap_val : cs.attach.map Subtype.val = cs := by simp
    have hfold := findSplitBinAuxM_fold_spec x y cs hih cs.attach 0 (by rwa [hmap_val])
      Option.none Option.none (if decide (cs.length = 2) = true then 1 else 0) Option.none
    rw [hmap_val] at hfold
    obtain ⟨_, ⟨hX_s, hX_m, _⟩, ⟨hY_s, hY_m, _⟩, hr_cnt, hf_s, _, hf_c, hrt⟩ := hfold
    have hbind_r : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
        (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).ret = (f m.ret).ret := fun _ _ ↦ rfl
    have hbind_t : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
        (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).time = m.time + (f m.ret).time :=
      fun _ _ ↦ rfl
    have hpure_r : ∀ {α : Type} (v : α), (pure v : Cslib.Algorithms.Lean.TimeM ℕ α).ret = v :=
      fun _ ↦ rfl
    have hpure_t : ∀ {α : Type} (v : α), (pure v : Cslib.Algorithms.Lean.TimeM ℕ α).time = 0 :=
      fun _ ↦ rfl
    have htick_t : stepTick.time = 1 := rfl
    rw [findSplitBinAuxM]
    rw [hbind_r, hbind_r, hpure_r, hbind_t, htick_t, hbind_t, hpure_t, add_zero]
    set st := (foldSplitM _ cs.attach (0, Option.none, Option.none,
      if decide (cs.length = 2) = true then 1 else 0, Option.none)).ret
    have hX_iff : st.2.1.isSome = decide (x ∈ (PQTree.pNode cs).leavesList) := by
      rw [PQTree.leavesList_pNode]
      cases h : st.2.1 with
      | none =>
        simp only [Option.isSome_none, false_eq_decide_iff, List.mem_flatMap, not_exists, not_and]
        intro c hc hxm
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        have := hX_m j hj hxm; rw [h] at this; cases this
      | some i =>
        simp only [Option.isSome_some, true_eq_decide_iff, List.mem_flatMap]
        rcases hX_s i h with h0 | ⟨j, hj, _, hxm⟩
        · cases h0
        · exact ⟨cs[j]'hj, List.getElem_mem hj, hxm⟩
    have hY_iff : st.2.2.1.isSome = decide (y ∈ (PQTree.pNode cs).leavesList) := by
      rw [PQTree.leavesList_pNode]
      cases h : st.2.2.1 with
      | none =>
        simp only [Option.isSome_none, false_eq_decide_iff, List.mem_flatMap, not_exists, not_and]
        intro c hc hym
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        have := hY_m j hj hym; rw [h] at this; cases this
      | some i =>
        simp only [Option.isSome_some, true_eq_decide_iff, List.mem_flatMap]
        rcases hY_s i h with h0 | ⟨j, hj, _, hym⟩
        · cases h0
        · exact ⟨cs[j]'hj, List.getElem_mem hj, hym⟩
    refine ⟨hX_iff, hY_iff, ?_, ?_, ?_, ?_⟩
    · rw [PQTree.binaryNodes_pNode, List.length_append, hr_cnt]
      by_cases h2 : cs.length = 2 <;> simp [h2]
    · intro bIdx iX iY hres
      dsimp only at hres
      cases hf : st.2.2.2.2 with
      | some res =>
        rw [hf] at hres
        simp only [Option.some.injEq] at hres; subst hres
        rcases hf_s bIdx iX iY hf with h0 | ⟨k, hk, hbk, hiX, hiY, hne, hx, hy⟩
        · cases h0
        · have hb : bIdx < (PQTree.pNode cs).binaryNodes.length := by
            rw [PQTree.binaryNodes_pNode, List.length_append, hbk]
            by_cases h2 : cs.length = 2
            · simp only [h2, decide_true, ↓reduceIte, List.length_singleton]; omega
            · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil,
                Nat.zero_add]; exact hk
          refine ⟨hb, ?_⟩
          have hget : (PQTree.pNode cs).binaryNodes[bIdx]'hb =
              (cs.flatMap PQTree.binaryNodes)[k]'hk := by
            simp only [PQTree.binaryNodes_pNode]
            by_cases h2 : cs.length = 2
            · simp only [h2, decide_true, ↓reduceIte] at hbk ⊢
              have hk1 : 1 + k = k + 1 := by omega
              simp [hbk, hk1]
            · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hbk ⊢
              simp [hbk]
          simpa only [hget] using ⟨hiX, hiY, hne, hx, hy⟩
      | none =>
        rw [hf] at hres
        cases hgx : st.2.1 with
        | none => rw [hgx] at hres; cases hres
        | some ix =>
          cases hgy : st.2.2.1 with
          | none => rw [hgx, hgy] at hres; cases hres
          | some iy =>
            rw [hgx, hgy] at hres
            dsimp only at hres
            by_cases hcnd : (decide (cs.length = 2) && decide (ix ≠ iy)) = true
            · rw [ite_eq_left hcnd] at hres
              simp only [Option.some.injEq, Prod.mk.injEq] at hres
              obtain ⟨rfl, rfl, rfl⟩ := hres
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcnd
              rcases hX_s ix hgx with h0 | ⟨jx, hjx, hix, hxm⟩
              · cases h0
              rcases hY_s iy hgy with h0 | ⟨jy, hjy, hiy, hym⟩
              · cases h0
              have h0b : 0 < (PQTree.pNode cs).binaryNodes.length := by
                rw [PQTree.binaryNodes_pNode, ite_eq_left hcnd.1]; simp
              refine ⟨h0b, ?_⟩
              have hget : (PQTree.pNode cs).binaryNodes[0]'h0b = .pNode cs := by
                simp [PQTree.binaryNodes_pNode, hcnd.1]
              rw [hget]
              exact ⟨by simpa [hix] using hjx, by simpa [hiy] using hjy, hcnd.2,
                by simpa [hix] using hxm, by simpa [hiy] using hym⟩
            · rw [ite_eq_right hcnd] at hres; cases hres
    · intro v hv hvb hvsp
      rw [PQTree.isSubtreeOf_pNode] at hv
      rcases hv with rfl | ⟨c, hc, hsub⟩
      · cases hf : st.2.2.2.2 with
        | some _ => rfl
        | none =>
          obtain ⟨i, j, hi, hj, hij, hxm, hym⟩ := (isSplitNode_iff _ _ _).mp hvsp
          simp only [PQTree.children_pNode] at hi hj hxm hym
          have h2 : cs.length = 2 := by
            obtain ⟨ds, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ := (PQTree.isBinaryNode_iff _).mp hvb
            · cases h1
            · cases h1; exact h2
          have hxs := hX_m i hi hxm
          have hys := hY_m j hj hym
          cases hgx : st.2.1 with
          | none => rw [hgx] at hxs; cases hxs
          | some ix =>
            cases hgy : st.2.2.1 with
            | none => rw [hgy] at hys; cases hys
            | some iy =>
              rcases hX_s ix hgx with h0 | ⟨jx, hjx, hix, hxm'⟩
              · cases h0
              rcases hY_s iy hgy with h0 | ⟨jy, hjy, hiy, hym'⟩
              · cases h0
              have hix_eq : jx = i := by
                by_contra hne
                exact disjoint_getElem_leavesList hnd hjx hi hne hxm' hxm
              have hiy_eq : jy = j := by
                by_contra hne
                exact disjoint_getElem_leavesList hnd hjy hj hne hym' hym
              have hne_xy : ix ≠ iy := by omega
              simp [h2, hne_xy]
      · have hsome := hf_c c hc v hsub hvb hvsp
        cases hf : st.2.2.2.2 with
        | none => rw [hf] at hsome; cases hsome
        | some _ => rfl
    · rw [PQTree.nodeCount_pNode]; omega
  | .qNode cs =>
    rw [PQTree.leavesList_qNode] at hnd
    have hih : ∀ c ∈ cs, c.leavesList.Nodup → _ := fun c hc hndc ↦ findSplitBinAuxM_spec x y c hndc
    have hmap_val : cs.attach.map Subtype.val = cs := by simp
    have hfold := findSplitBinAuxM_fold_spec x y cs hih cs.attach 0 (by rwa [hmap_val])
      Option.none Option.none (if decide (3 ≤ cs.length) = true then 1 else 0) Option.none
    rw [hmap_val] at hfold
    obtain ⟨_, ⟨hX_s, hX_m, _⟩, ⟨hY_s, hY_m, _⟩, hr_cnt, hf_s, _, hf_c, hrt⟩ := hfold
    have hbind_r : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
        (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).ret = (f m.ret).ret := fun _ _ ↦ rfl
    have hbind_t : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
        (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).time = m.time + (f m.ret).time :=
      fun _ _ ↦ rfl
    have hpure_r : ∀ {α : Type} (v : α), (pure v : Cslib.Algorithms.Lean.TimeM ℕ α).ret = v :=
      fun _ ↦ rfl
    have hpure_t : ∀ {α : Type} (v : α), (pure v : Cslib.Algorithms.Lean.TimeM ℕ α).time = 0 :=
      fun _ ↦ rfl
    have htick_t : stepTick.time = 1 := rfl
    rw [findSplitBinAuxM]
    rw [hbind_r, hbind_r, hpure_r, hbind_t, htick_t, hbind_t, hpure_t, add_zero]
    set st := (foldSplitM _ cs.attach (0, Option.none, Option.none,
      if decide (3 ≤ cs.length) = true then 1 else 0, Option.none)).ret
    have hX_iff : st.2.1.isSome = decide (x ∈ (PQTree.qNode cs).leavesList) := by
      rw [PQTree.leavesList_qNode]
      cases h : st.2.1 with
      | none =>
        simp only [Option.isSome_none, false_eq_decide_iff, List.mem_flatMap, not_exists, not_and]
        intro c hc hxm
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        have := hX_m j hj hxm; rw [h] at this; cases this
      | some i =>
        simp only [Option.isSome_some, true_eq_decide_iff, List.mem_flatMap]
        rcases hX_s i h with h0 | ⟨j, hj, _, hxm⟩
        · cases h0
        · exact ⟨cs[j]'hj, List.getElem_mem hj, hxm⟩
    have hY_iff : st.2.2.1.isSome = decide (y ∈ (PQTree.qNode cs).leavesList) := by
      rw [PQTree.leavesList_qNode]
      cases h : st.2.2.1 with
      | none =>
        simp only [Option.isSome_none, false_eq_decide_iff, List.mem_flatMap, not_exists, not_and]
        intro c hc hym
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        have := hY_m j hj hym; rw [h] at this; cases this
      | some i =>
        simp only [Option.isSome_some, true_eq_decide_iff, List.mem_flatMap]
        rcases hY_s i h with h0 | ⟨j, hj, _, hym⟩
        · cases h0
        · exact ⟨cs[j]'hj, List.getElem_mem hj, hym⟩
    refine ⟨hX_iff, hY_iff, ?_, ?_, ?_, ?_⟩
    · rw [PQTree.binaryNodes_qNode, List.length_append, hr_cnt]
      by_cases h3 : 3 ≤ cs.length <;> simp [h3]
    · intro bIdx iX iY hres
      dsimp only at hres
      cases hf : st.2.2.2.2 with
      | some res =>
        rw [hf] at hres
        simp only [Option.some.injEq] at hres; subst hres
        rcases hf_s bIdx iX iY hf with h0 | ⟨k, hk, hbk, hiX, hiY, hne, hx, hy⟩
        · cases h0
        · have hb : bIdx < (PQTree.qNode cs).binaryNodes.length := by
            rw [PQTree.binaryNodes_qNode, List.length_append, hbk]
            by_cases h3 : 3 ≤ cs.length
            · simp only [h3, decide_true, ↓reduceIte, List.length_singleton]; omega
            · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil,
                Nat.zero_add]; exact hk
          refine ⟨hb, ?_⟩
          have hget : (PQTree.qNode cs).binaryNodes[bIdx]'hb =
              (cs.flatMap PQTree.binaryNodes)[k]'hk := by
            simp only [PQTree.binaryNodes_qNode]
            by_cases h3 : 3 ≤ cs.length
            · simp only [h3, decide_true, ↓reduceIte] at hbk ⊢
              have hk1 : 1 + k = k + 1 := by omega
              simp [hbk, hk1]
            · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hbk ⊢
              simp [hbk]
          simpa only [hget] using ⟨hiX, hiY, hne, hx, hy⟩
      | none =>
        rw [hf] at hres
        cases hgx : st.2.1 with
        | none => rw [hgx] at hres; cases hres
        | some ix =>
          cases hgy : st.2.2.1 with
          | none => rw [hgx, hgy] at hres; cases hres
          | some iy =>
            rw [hgx, hgy] at hres
            dsimp only at hres
            by_cases hcnd : (decide (3 ≤ cs.length) && decide (ix ≠ iy)) = true
            · rw [ite_eq_left hcnd] at hres
              simp only [Option.some.injEq, Prod.mk.injEq] at hres
              obtain ⟨rfl, rfl, rfl⟩ := hres
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcnd
              rcases hX_s ix hgx with h0 | ⟨jx, hjx, hix, hxm⟩
              · cases h0
              rcases hY_s iy hgy with h0 | ⟨jy, hjy, hiy, hym⟩
              · cases h0
              have h0b : 0 < (PQTree.qNode cs).binaryNodes.length := by
                rw [PQTree.binaryNodes_qNode, ite_eq_left hcnd.1]; simp
              refine ⟨h0b, ?_⟩
              have hget : (PQTree.qNode cs).binaryNodes[0]'h0b = .qNode cs := by
                simp [PQTree.binaryNodes_qNode, hcnd.1]
              rw [hget]
              exact ⟨by simpa [hix] using hjx, by simpa [hiy] using hjy, hcnd.2,
                by simpa [hix] using hxm, by simpa [hiy] using hym⟩
            · rw [ite_eq_right hcnd] at hres; cases hres
    · intro v hv hvb hvsp
      rw [PQTree.isSubtreeOf_qNode] at hv
      rcases hv with rfl | ⟨c, hc, hsub⟩
      · cases hf : st.2.2.2.2 with
        | some _ => rfl
        | none =>
          obtain ⟨i, j, hi, hj, hij, hxm, hym⟩ := (isSplitNode_iff _ _ _).mp hvsp
          simp only [PQTree.children_qNode] at hi hj hxm hym
          have h3 : 3 ≤ cs.length := by
            obtain ⟨ds, ⟨h1, h3⟩ | ⟨h1, _⟩⟩ := (PQTree.isBinaryNode_iff _).mp hvb
            · cases h1; exact h3
            · cases h1
          have hxs := hX_m i hi hxm
          have hys := hY_m j hj hym
          cases hgx : st.2.1 with
          | none => rw [hgx] at hxs; cases hxs
          | some ix =>
            cases hgy : st.2.2.1 with
            | none => rw [hgy] at hys; cases hys
            | some iy =>
              rcases hX_s ix hgx with h0 | ⟨jx, hjx, hix, hxm'⟩
              · cases h0
              rcases hY_s iy hgy with h0 | ⟨jy, hjy, hiy, hym'⟩
              · cases h0
              have hix_eq : jx = i := by
                by_contra hne
                exact disjoint_getElem_leavesList hnd hjx hi hne hxm' hxm
              have hiy_eq : jy = j := by
                by_contra hne
                exact disjoint_getElem_leavesList hnd hjy hj hne hym' hym
              have hne_xy : ix ≠ iy := by omega
              simp [h3, hne_xy]
      · have hsome := hf_c c hc v hsub hvb hvsp
        cases hf : st.2.2.2.2 with
        | none => rw [hf] at hsome; cases hsome
        | some _ => rfl
    · rw [PQTree.nodeCount_qNode]; omega
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | (simp only [PQTree.pNode.sizeOf_spec]; omega)
          | (simp only [PQTree.qNode.sizeOf_spec]; omega)

/-- Exact specification and linear time bound of `findSplitBinIdxM`. -/
theorem findSplitBinIdxM_spec (x y : ℕ) (T : PQTree ℕ) (hnd : T.leavesList.Nodup) :
    (∀ bIdx iX iY, (findSplitBinIdxM x y T).ret = some (bIdx, iX, iY) →
      ∃ hb : bIdx < T.binaryNodes.length,
        let v := T.binaryNodes[bIdx]'hb
        ∃ hiX : iX < v.children.length, ∃ hiY : iY < v.children.length,
          iX ≠ iY ∧ x ∈ (v.children[iX]'hiX).leavesList ∧
          y ∈ (v.children[iY]'hiY).leavesList) ∧
    (∀ v, v.IsSubtreeOf T → v.IsBinaryNode → IsSplitNode v x y →
      (findSplitBinIdxM x y T).ret.isSome = true) ∧
    (findSplitBinIdxM x y T).time ≤ 2 * T.nodeCount := by
  have h := findSplitBinAuxM_spec x y T hnd
  rw [findSplitBinIdxM]
  simp only [add_zero, Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
    Cslib.Algorithms.Lean.TimeM.ret_pure, Cslib.Algorithms.Lean.TimeM.time_pure]
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, by omega⟩

/-! ### Splitting-Node Count Bound (`binaryNodes_splitsPred_length_le`) -/

/-- Boolean test: node `μ` has at least two children containing a leaf satisfying `p`. -/
def PQTree.splitsPred {α : Type*} (p : α → Bool) (μ : PQTree α) : Bool :=
  decide (2 ≤ (μ.children.filter fun c ↦ c.leavesList.any p).length)

/-- Equation lemma for `PQTree.splitsPred`. -/
theorem PQTree.splitsPred_eq {α : Type*} (p : α → Bool) (μ : PQTree α) :
    μ.splitsPred p = decide (2 ≤ (μ.children.filter fun c ↦ c.leavesList.any p).length) := by rfl

/-- If `μ` splits two leaves satisfying `p`, then `μ.splitsPred p = true`. -/
theorem PQTree.splitsPred_of_split_pair {α : Type*} {p : α → Bool} {μ : PQTree α}
    {i j : ℕ} (hi : i < μ.children.length) (hj : j < μ.children.length) (hij : i ≠ j)
    {x y : α} (hx : x ∈ (μ.children[i]'hi).leavesList) (hy : y ∈ (μ.children[j]'hj).leavesList)
    (hpx : p x = true) (hpy : p y = true) :
    μ.splitsPred p = true := by
  rw [splitsPred_eq, decide_eq_true_eq]
  have hgen : ∀ (ds : List (PQTree α)) (a b : ℕ) (ha : a < ds.length) (hb : b < ds.length),
      a ≠ b → (ds[a]'ha).leavesList.any p = true → (ds[b]'hb).leavesList.any p = true →
      2 ≤ (ds.filter fun c ↦ c.leavesList.any p).length := by
    intro ds
    induction ds with
    | nil => intro _ _ ha; simp at ha
    | cons d rest ih =>
      intro a b ha hb hab hpa hpb
      cases a with
      | zero =>
        cases b with
        | zero => exact absurd rfl hab
        | succ b' =>
          simp only [List.getElem_cons_zero] at hpa
          simp only [List.getElem_cons_succ] at hpb
          simp only [List.filter_cons, hpa, ↓reduceIte, List.length_cons]
          have hmem : rest[b']'(by simpa using hb) ∈ rest.filter (fun c ↦ c.leavesList.any p) :=
            List.mem_filter.mpr ⟨List.getElem_mem _, hpb⟩
          have hpos : 0 < (rest.filter fun c ↦ c.leavesList.any p).length :=
            List.length_pos_of_mem hmem
          omega
      | succ a' =>
        cases b with
        | zero =>
          simp only [List.getElem_cons_succ] at hpa
          simp only [List.getElem_cons_zero] at hpb
          simp only [List.filter_cons, hpb, ↓reduceIte, List.length_cons]
          have hmem : rest[a']'(by simpa using ha) ∈ rest.filter (fun c ↦ c.leavesList.any p) :=
            List.mem_filter.mpr ⟨List.getElem_mem _, hpa⟩
          have hpos : 0 < (rest.filter fun c ↦ c.leavesList.any p).length :=
            List.length_pos_of_mem hmem
          omega
        | succ b' =>
          simp only [List.getElem_cons_succ] at hpa hpb
          have hrec := ih a' b' (by simpa using ha) (by simpa using hb) (by omega) hpa hpb
          simp only [List.filter_cons]
          split_ifs
          · simp only [List.length_cons]; omega
          · omega
  exact hgen μ.children i j hi hj hij (List.any_eq_true.mpr ⟨x, hx, hpx⟩)
    (List.any_eq_true.mpr ⟨y, hy, hpy⟩)

/-- **Splitting-Node Count Bound**: in any PQ-tree `T`, the number of binary nodes splitting at
least two `p`-leaves plus the indicator `T.leavesList.any p` is at most
`(T.leavesList.filter p).length`. -/
theorem PQTree.binaryNodes_splitsPred_length_le {α : Type*} (p : α → Bool) (T : PQTree α) :
    (T.binaryNodes.filter (PQTree.splitsPred p)).length + (if T.leavesList.any p then 1 else 0) ≤
      (T.leavesList.filter p).length := by
  have hsum_step : ∀ (cs : List (PQTree α)),
      (∀ c ∈ cs,
        (c.binaryNodes.filter (PQTree.splitsPred p)).length +
          (if c.leavesList.any p then 1 else 0) ≤ (c.leavesList.filter p).length) →
      ((cs.flatMap PQTree.binaryNodes).filter (PQTree.splitsPred p)).length +
        (cs.filter fun c ↦ c.leavesList.any p).length ≤
        ((cs.flatMap PQTree.leavesList).filter p).length := by
    intro cs hcs
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons]
      have h1 := hcs c List.mem_cons_self
      have h2 := ih fun d hd ↦ hcs d (List.mem_cons_of_mem _ hd)
      cases ha : c.leavesList.any p with
      | false => simp only [ha, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; omega
      | true => simp only [ha, ↓reduceIte, List.length_cons] at h1 ⊢; omega
  match T with
  | .null => simp [PQTree.binaryNodes_null]
  | .empty => simp [PQTree.binaryNodes_empty]
  | .leaf a =>
    rw [PQTree.binaryNodes_leaf, PQTree.leavesList_leaf]
    cases hp : p a <;> simp [hp]
  | .pNode cs =>
    have hcs : ∀ c ∈ cs,
        (c.binaryNodes.filter (PQTree.splitsPred p)).length +
          (if c.leavesList.any p then 1 else 0) ≤ (c.leavesList.filter p).length :=
      fun c hc ↦ PQTree.binaryNodes_splitsPred_length_le p c
    have hsum := hsum_step cs hcs
    rw [PQTree.binaryNodes_pNode, PQTree.leavesList_pNode, List.filter_append, List.length_append]
    have hany_iff : (cs.flatMap PQTree.leavesList).any p = true ↔
        1 ≤ (cs.filter fun c ↦ c.leavesList.any p).length := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨a, ha, hpa⟩
        obtain ⟨c, hc, hac⟩ := List.mem_flatMap.mp ha
        have hmem : c ∈ cs.filter fun c ↦ c.leavesList.any p :=
          List.mem_filter.mpr ⟨hc, List.any_eq_true.mpr ⟨a, hac, hpa⟩⟩
        exact List.length_pos_of_mem hmem
      · intro hpos
        obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos hpos
        obtain ⟨hc_cs, hca⟩ := List.mem_filter.mp hc
        obtain ⟨a, ha, hpa⟩ := List.any_eq_true.mp hca
        exact ⟨a, List.mem_flatMap.mpr ⟨c, hc_cs, ha⟩, hpa⟩
    have hroot : ((if cs.length = 2 then [PQTree.pNode cs] else []).filter
        (PQTree.splitsPred p)).length ≤
        if 2 ≤ (cs.filter fun c ↦ c.leavesList.any p).length then 1 else 0 := by
      by_cases h2 : cs.length = 2
      · simp only [h2, ↓reduceIte, List.filter_cons, List.filter_nil, splitsPred_eq,
          PQTree.children_pNode]
        by_cases h2k : 2 ≤ (cs.filter fun c ↦ c.leavesList.any p).length <;> simp [h2k]
      · simp [h2]
    by_cases h2k : 2 ≤ (cs.filter fun c ↦ c.leavesList.any p).length
    · simp only [h2k, ↓reduceIte] at hroot
      have : (if (cs.flatMap PQTree.leavesList).any p = true then 1 else 0) ≤ 1 := by
        split_ifs <;> omega
      omega
    · simp only [h2k, ↓reduceIte] at hroot
      by_cases h1k : 1 ≤ (cs.filter fun c ↦ c.leavesList.any p).length
      · have hany : (cs.flatMap PQTree.leavesList).any p = true := hany_iff.mpr h1k
        simp only [hany, ↓reduceIte]; omega
      · have hany : (cs.flatMap PQTree.leavesList).any p = false :=
          Bool.eq_false_iff.mpr fun h ↦ h1k (hany_iff.mp h)
        simp only [hany, Bool.false_eq_true, ↓reduceIte]; omega
  | .qNode cs =>
    have hcs : ∀ c ∈ cs,
        (c.binaryNodes.filter (PQTree.splitsPred p)).length +
          (if c.leavesList.any p then 1 else 0) ≤ (c.leavesList.filter p).length :=
      fun c hc ↦ PQTree.binaryNodes_splitsPred_length_le p c
    have hsum := hsum_step cs hcs
    rw [PQTree.binaryNodes_qNode, PQTree.leavesList_qNode, List.filter_append, List.length_append]
    have hany_iff : (cs.flatMap PQTree.leavesList).any p = true ↔
        1 ≤ (cs.filter fun c ↦ c.leavesList.any p).length := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨a, ha, hpa⟩
        obtain ⟨c, hc, hac⟩ := List.mem_flatMap.mp ha
        have hmem : c ∈ cs.filter fun c ↦ c.leavesList.any p :=
          List.mem_filter.mpr ⟨hc, List.any_eq_true.mpr ⟨a, hac, hpa⟩⟩
        exact List.length_pos_of_mem hmem
      · intro hpos
        obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos hpos
        obtain ⟨hc_cs, hca⟩ := List.mem_filter.mp hc
        obtain ⟨a, ha, hpa⟩ := List.any_eq_true.mp hca
        exact ⟨a, List.mem_flatMap.mpr ⟨c, hc_cs, ha⟩, hpa⟩
    have hroot : ((if 3 ≤ cs.length then [PQTree.qNode cs] else []).filter
        (PQTree.splitsPred p)).length ≤
        if 2 ≤ (cs.filter fun c ↦ c.leavesList.any p).length then 1 else 0 := by
      by_cases h3 : 3 ≤ cs.length
      · simp only [h3, ↓reduceIte, List.filter_cons, List.filter_nil, splitsPred_eq,
          PQTree.children_qNode]
        by_cases h2k : 2 ≤ (cs.filter fun c ↦ c.leavesList.any p).length <;> simp [h2k]
      · simp [h3]
    by_cases h2k : 2 ≤ (cs.filter fun c ↦ c.leavesList.any p).length
    · simp only [h2k, ↓reduceIte] at hroot
      have : (if (cs.flatMap PQTree.leavesList).any p = true then 1 else 0) ≤ 1 := by
        split_ifs <;> omega
      omega
    · simp only [h2k, ↓reduceIte] at hroot
      by_cases h1k : 1 ≤ (cs.filter fun c ↦ c.leavesList.any p).length
      · have hany : (cs.flatMap PQTree.leavesList).any p = true := hany_iff.mpr h1k
        simp only [hany, ↓reduceIte]; omega
      · have hany : (cs.flatMap PQTree.leavesList).any p = false :=
          Bool.eq_false_iff.mpr fun h ↦ h1k (hany_iff.mp h)
        simp only [hany, Bool.false_eq_true, ↓reduceIte]; omega
termination_by sizeOf T
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    first | (simp only [PQTree.pNode.sizeOf_spec]; omega)
          | (simp only [PQTree.qNode.sizeOf_spec]; omega)

/-- Corollary: for a duplicate-free PQ-tree `T` and leaf map `uMap : Array ℕ`, at most `uMap.size`
binary nodes of `T` split any pair of leaves in `uMap`. -/
theorem binaryNodes_splitsPred_le_array {T : PQTree ℕ} (hnd : T.leavesList.Nodup)
    (uMap : Array ℕ) :
    (T.binaryNodes.filter (PQTree.splitsPred fun a ↦ decide (a ∈ uMap.toList))).length ≤
      uMap.size := by
  have h1 := PQTree.binaryNodes_splitsPred_length_le (fun a ↦ decide (a ∈ uMap.toList)) T
  have h2 : (T.leavesList.filter fun a ↦ decide (a ∈ uMap.toList)).length ≤ uMap.size := by
    have hnd_f : (T.leavesList.filter fun a ↦ decide (a ∈ uMap.toList)).Nodup := hnd.filter _
    have hsub : (T.leavesList.filter fun a ↦ decide (a ∈ uMap.toList)).toFinset ⊆
        uMap.toList.toFinset := by
      intro a ha
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ha
      exact List.mem_toFinset.mpr ha.2
    calc (T.leavesList.filter fun a ↦ decide (a ∈ uMap.toList)).length
        = (T.leavesList.filter fun a ↦ decide (a ∈ uMap.toList)).toFinset.card :=
          (List.toFinset_card_of_nodup hnd_f).symm
      _ ≤ uMap.toList.toFinset.card := Finset.card_le_card hsub
      _ ≤ uMap.toList.length := List.toFinset_card_le _
      _ = uMap.size := by simp
  omega

/-! ### Linear-Time Split-Pair Scanner (`findFirstSplitPairM`) -/

/-- Scan `y ∈ [0, n)` looking for two leaves `y₁, y₂ < n` whose images under `uMap` land in
distinct child slots `i₁ ≠ i₂` of `childIdx`, in `n` ticks. -/
def findFirstSplitPairM (childIdx : Array (Option ℕ)) (uMap : Array ℕ) (n : ℕ) :
    Cslib.Algorithms.Lean.TimeM ℕ (Option (ℕ × ℕ × ℕ × ℕ)) := do
  let (_, res) ← scanRangeM
    (fun y (st : Option (ℕ × ℕ) × Option (ℕ × ℕ × ℕ × ℕ)) ↦
      match st.2 with
      | some _ => pure st
      | Option.none =>
        match optAt childIdx (uMap.getD y 0) with
        | Option.none => pure st
        | some i =>
          match st.1 with
          | Option.none => pure (some (y, i), Option.none)
          | some (y₁, i₁) =>
            if i ≠ i₁ then pure (st.1, some (y₁, i₁, y, i))
            else pure st)
    0 n (Option.none, Option.none)
  pure res

/-- Exact soundness, completeness, and linear time bound of `findFirstSplitPairM`. -/
theorem findFirstSplitPairM_spec (childIdx : Array (Option ℕ)) (uMap : Array ℕ) (n : ℕ) :
    (∀ y₁ i₁ y₂ i₂, (findFirstSplitPairM childIdx uMap n).ret = some (y₁, i₁, y₂, i₂) →
      y₁ < n ∧ y₂ < n ∧ i₁ ≠ i₂ ∧
      optAt childIdx (uMap.getD y₁ 0) = some i₁ ∧ optAt childIdx (uMap.getD y₂ 0) = some i₂) ∧
    ((∃ y₁ y₂ i₁ i₂, y₁ < n ∧ y₂ < n ∧ i₁ ≠ i₂ ∧
        optAt childIdx (uMap.getD y₁ 0) = some i₁ ∧ optAt childIdx (uMap.getD y₂ 0) = some i₂) →
      (findFirstSplitPairM childIdx uMap n).ret.isSome = true) ∧
    (findFirstSplitPairM childIdx uMap n).time ≤ n := by
  let P : ℕ → (Option (ℕ × ℕ) × Option (ℕ × ℕ × ℕ × ℕ)) → Prop := fun m st ↦
    (∀ y₁ i₁, st.1 = some (y₁, i₁) → y₁ < m ∧ optAt childIdx (uMap.getD y₁ 0) = some i₁) ∧
    (∀ y i, y < m → optAt childIdx (uMap.getD y 0) = some i → st.1.isSome = true) ∧
    (∀ y₁ i₁ y₂ i₂, st.2 = some (y₁, i₁, y₂, i₂) →
      y₁ < m ∧ y₂ < m ∧ i₁ ≠ i₂ ∧
      optAt childIdx (uMap.getD y₁ 0) = some i₁ ∧ optAt childIdx (uMap.getD y₂ 0) = some i₂) ∧
    ((∃ y₁ y₂ i₁ i₂, y₁ < m ∧ y₂ < m ∧ i₁ ≠ i₂ ∧
        optAt childIdx (uMap.getD y₁ 0) = some i₁ ∧ optAt childIdx (uMap.getD y₂ 0) = some i₂) →
      st.2.isSome = true)
  have hP0 : P 0 (Option.none, Option.none) :=
    ⟨fun _ _ h ↦ (by cases h), fun _ _ h ↦ (by omega), fun _ _ _ _ h ↦ (by cases h),
      fun ⟨_, _, _, _, h, _⟩ ↦ (by omega)⟩
  have hscan := scanRangeM_time_le
    (fun y (st : Option (ℕ × ℕ) × Option (ℕ × ℕ × ℕ × ℕ)) ↦
      match st.2 with
      | some _ => pure st
      | Option.none =>
        match optAt childIdx (uMap.getD y 0) with
        | Option.none => pure st
        | some i =>
          match st.1 with
          | Option.none => pure (some (y, i), Option.none)
          | some (y₁, i₁) =>
            if i ≠ i₁ then pure (st.1, some (y₁, i₁, y, i))
            else pure st)
    P (fun _ ↦ 0) 0 n (Option.none, Option.none) hP0 fun k st _ _ hPk ↦ by
      obtain ⟨h1s, h1m, h2s, h2c⟩ := hPk
      refine ⟨?_, ?_⟩
      · cases hst2 : st.2 with
        | some p =>
          obtain ⟨a, b, c, d⟩ := p
          simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]
          refine ⟨fun y₁ i₁ h ↦ ⟨by have := (h1s y₁ i₁ h).1; omega, (h1s y₁ i₁ h).2⟩,
            fun y i hy hopt ↦ ?_,
            fun y₁ i₁ y₂ i₂ h ↦ ?_,
            fun _ ↦ by simp [hst2]⟩
          · by_cases hyk : y < k
            · exact h1m y i hyk hopt
            · have hr := h2s a b c d hst2
              exact h1m a b hr.1 hr.2.2.2.1
          · have hr := h2s y₁ i₁ y₂ i₂ h
            exact ⟨by omega, by omega, hr.2.2⟩
        | none =>
          cases hopt : optAt childIdx (uMap.getD k 0) with
          | none =>
            simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]
            refine ⟨fun y₁ i₁ h ↦ ⟨by have := (h1s y₁ i₁ h).1; omega, (h1s y₁ i₁ h).2⟩,
              ?_, ?_, ?_⟩
            · intro y i hy hopt'
              by_cases hyk : y = k
              · subst hyk; rw [hopt] at hopt'; cases hopt'
              · exact h1m y i (by omega) hopt'
            · intro _ _ _ _ h; rw [hst2] at h; cases h
            · rintro ⟨y₁, y₂, i₁, i₂, hy₁, hy₂, hne, ho₁, ho₂⟩
              have hy₁' : y₁ < k := by
                by_contra hge
                have heq : y₁ = k := by omega
                subst heq; rw [hopt] at ho₁; cases ho₁
              have hy₂' : y₂ < k := by
                by_contra hge
                have heq : y₂ = k := by omega
                subst heq; rw [hopt] at ho₂; cases ho₂
              exact h2c ⟨y₁, y₂, i₁, i₂, hy₁', hy₂', hne, ho₁, ho₂⟩
          | some i =>
            cases hst1 : st.1 with
            | none =>
              simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]
              refine ⟨?_, fun _ _ _ _ ↦ rfl, fun _ _ _ _ h ↦ (by cases h), ?_⟩
              · intro y₁ i₁ h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h; exact ⟨by omega, hopt⟩
              · rintro ⟨y₁, y₂, i₁, i₂, hy₁, hy₂, hne, ho₁, ho₂⟩
                have h1_eq : y₁ = k := by
                  by_contra hlt
                  have hs := h1m y₁ i₁ (by omega) ho₁
                  rw [hst1] at hs; cases hs
                have h2_eq : y₂ = k := by
                  by_contra hlt
                  have hs := h1m y₂ i₂ (by omega) ho₂
                  rw [hst1] at hs; cases hs
                subst h1_eq; subst h2_eq
                rw [ho₁] at ho₂; exact absurd (Option.some.inj ho₂) hne
            | some p1 =>
              obtain ⟨y₁, i₁⟩ := p1
              dsimp only
              by_cases hdiff : i ≠ i₁
              · rw [ite_eq_left hdiff]
                simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]
                refine ⟨fun a b h ↦ ⟨by have := (h1s a b (hst1.trans h)).1; omega,
                    (h1s a b (hst1.trans h)).2⟩,
                  fun _ _ _ _ ↦ rfl, ?_, fun _ ↦ rfl⟩
                intro a b c d h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                have hp := h1s y₁ i₁ hst1
                exact ⟨by omega, by omega, Ne.symm hdiff, hp.2, hopt⟩
              · rw [ite_eq_right hdiff]
                simp only [Cslib.Algorithms.Lean.TimeM.ret_pure]
                have hi_eq : i = i₁ := Classical.not_not.mp hdiff
                subst hi_eq
                refine ⟨fun a b h ↦ ⟨by have := (h1s a b h).1; omega, (h1s a b h).2⟩,
                  fun _ _ _ _ ↦ by simp [hst1],
                  fun _ _ _ _ h ↦ (by rw [hst2] at h; cases h), ?_⟩
                rintro ⟨a, b, ia, ib, ha, hb, hne, hoa, hob⟩
                by_cases hak : a < k
                · by_cases hbk : b < k
                  · exact h2c ⟨a, b, ia, ib, hak, hbk, hne, hoa, hob⟩
                  · have hbe : b = k := by omega
                    subst b; rw [hopt] at hob
                    have hib : i = ib := Option.some.inj hob
                    subst hib
                    have hp := h1s y₁ i hst1
                    exact h2c ⟨a, y₁, ia, i, hak, hp.1, hne, hoa, hp.2⟩
                · have hae : a = k := by omega
                  subst a; rw [hopt] at hoa
                  have hia : i = ia := Option.some.inj hoa
                  subst hia
                  have hbk : b < k := by
                    by_contra hge
                    have hbe : b = k := by omega
                    subst b; rw [hopt] at hob
                    exact hne (Option.some.inj hob)
                  have hp := h1s y₁ i hst1
                  exact h2c ⟨y₁, b, i, ib, hp.1, hbk, hne, hp.2, hob⟩
      · cases st.2 with
        | some _ => rfl
        | none =>
          cases optAt childIdx (uMap.getD k 0) with
          | none => rfl
          | some i =>
            cases st.1 with
            | none => rfl
            | some p => dsimp only; split_ifs <;> rfl
  have hbind_t : ∀ {α β : Type} (m : Cslib.Algorithms.Lean.TimeM ℕ α)
      (f : α → Cslib.Algorithms.Lean.TimeM ℕ β), (m >>= f).time = m.time + (f m.ret).time :=
    fun _ _ ↦ rfl
  have hpure_t : ∀ {α : Type} (x : α), (pure x : Cslib.Algorithms.Lean.TimeM ℕ α).time = 0 :=
    fun _ ↦ rfl
  have hP := hscan.1
  simp only [Nat.zero_add] at hP
  have hzero : ((List.range n).map fun _ ↦ (0 : ℕ)).sum = 0 := by simp
  have ht := hscan.2
  rw [hzero, add_zero] at ht
  refine ⟨hP.2.2.1, hP.2.2.2, ?_⟩
  rw [findFirstSplitPairM, hbind_t]
  dsimp only
  rw [hpure_t, add_zero]
  exact ht

/-! ### Variable Offset Assignment and Signed-Graph Extraction (`extractTwoColorM`) -/

/-- Assign consecutive variable offsets to a list of pyramid nodes within one cell. -/
def buildCellOffsetsM :
    List PyramidNode → Array ℕ → ℕ → Cslib.Algorithms.Lean.TimeM ℕ (Array ℕ × ℕ)
  | [], acc, curOff => pure (acc, curOff)
  | N :: rest, acc, curOff => do
    let _ ← stepTick
    let bns ← N.tree.binaryNodesM
    buildCellOffsetsM rest (acc.push curOff) (curOff + bns.length)

/-- Build the per-cell starting variable offsets `offs[l * k + r][nodeIdx]` and total variable
count across all cells `0 ≤ l ≤ r < k`. -/
def buildVarOffsetsM (k : ℕ) (cells : Array (List PyramidNode)) :
    Cslib.Algorithms.Lean.TimeM ℕ (Array (Array ℕ) × ℕ) := do
  let _ ← stepTicks (k * k + 1)
  let initOffs : Array (Array ℕ) := Array.replicate (k * k) #[]
  scanRangeM
    (fun l st ↦
      scanRangeM
        (fun d st' ↦ do
          let r := l + d
          let nodes := (cells[l * k + r]?).getD []
          let (nodeOffs, nextOff) ← buildCellOffsetsM nodes #[] st'.2
          pure (st'.1.set! (l * k + r) nodeOffs, nextOff))
        0 (k - l) st)
    0 k (initOffs, 0)

/-- Inspect a single candidate child node `U` (at index `uIdx` in its cell) against parent node
`parentIdx` and binary node variable `qVar` (with precomputed `childIdx`), emitting at most one
raw signed edge `(qVar, vVar, diff)`. -/
def extractEdgeForChildM (childIdx : Array (Option ℕ)) (qVar parentIdx : ℕ) (isLeft : Bool)
    (childOffs : Array ℕ) (uIdx : ℕ) (U : PyramidNode) (acc : List (ℕ × ℕ × Bool)) :
    Cslib.Algorithms.Lean.TimeM ℕ (List (ℕ × ℕ × Bool)) := do
  let _ ← stepTick
  let pIdx := if isLeft then U.leftParentIdx else U.rightParentIdx
  if pIdx == parentIdx then do
    let uMap := if isLeft then U.leftMap else U.rightMap
    let sp ← findFirstSplitPairM childIdx uMap U.numLeaves
    match sp with
    | Option.none => pure acc
    | some (y₁, i₁, y₂, i₂) => do
      let binRes ← findSplitBinIdxM y₁ y₂ U.tree
      match binRes with
      | Option.none => pure acc
      | some (vIdx, j₁, j₂) =>
        let vVar := childOffs.getD uIdx 0 + vIdx
        let diff := xor (decide (i₁ < i₂)) (decide (j₁ < j₂))
        pure ((qVar, vVar, diff) :: acc)
  else
    pure acc

/-- Scan a list of candidate children against one parent binary node `(qVar, childIdx)`. -/
def extractEdgesForChildrenListM (childIdx : Array (Option ℕ)) (qVar parentIdx : ℕ) (isLeft : Bool)
    (childOffs : Array ℕ) :
    ℕ → List PyramidNode → List (ℕ × ℕ × Bool) →
      Cslib.Algorithms.Lean.TimeM ℕ (List (ℕ × ℕ × Bool))
  | _, [], acc => pure acc
  | uIdx, U :: rest, acc => do
    let _ ← stepTick
    let acc₁ ← extractEdgeForChildM childIdx qVar parentIdx isLeft childOffs uIdx U acc
    extractEdgesForChildrenListM childIdx qVar parentIdx isLeft childOffs (uIdx + 1) rest acc₁

/-- Scan all binary nodes `q` of a single parent node `T` against left children (in `cell[a, b+1]`)
and right children (in `cell[a-1, b]`). -/
def extractEdgesForQListM (T : PyramidNode) (tOff tIdx : ℕ)
    (leftChildren rightChildren : List PyramidNode) (leftOffs rightOffs : Array ℕ) :
    ℕ → List (PQTree ℕ) → List (ℕ × ℕ × Bool) →
      Cslib.Algorithms.Lean.TimeM ℕ (List (ℕ × ℕ × Bool))
  | _, [], acc => pure acc
  | qIdx, q :: rest, acc => do
    let _ ← stepTick
    let childIdx ← childIndexArrayM T.numLeaves q
    let qVar := tOff + qIdx
    let acc₁ ← extractEdgesForChildrenListM childIdx qVar tIdx true leftOffs 0 leftChildren acc
    let acc₂ ← extractEdgesForChildrenListM childIdx qVar tIdx false rightOffs 0 rightChildren acc₁
    extractEdgesForQListM T tOff tIdx leftChildren rightChildren leftOffs rightOffs
      (qIdx + 1) rest acc₂

/-- Scan all parent nodes `T` in one cell `cell[a, b]`. -/
def extractEdgesForParentListM (tOffs : Array ℕ)
    (leftChildren rightChildren : List PyramidNode) (leftOffs rightOffs : Array ℕ) :
    ℕ → List PyramidNode → List (ℕ × ℕ × Bool) →
      Cslib.Algorithms.Lean.TimeM ℕ (List (ℕ × ℕ × Bool))
  | _, [], acc => pure acc
  | tIdx, T :: rest, acc => do
    let _ ← stepTick
    let bns ← T.tree.binaryNodesM
    let tOff := tOffs.getD tIdx 0
    let acc₁ ← extractEdgesForQListM T tOff tIdx leftChildren rightChildren leftOffs rightOffs
      0 bns acc
    extractEdgesForParentListM tOffs leftChildren rightChildren leftOffs rightOffs
      (tIdx + 1) rest acc₁

/-- Extract all raw signed edges `(u, v, diff)` across every parent cell `(a, b)` (`0 ≤ a ≤ b < k`)
of the normalization pyramid. -/
def extractRawEdgesM (k : ℕ) (cells : Array (List PyramidNode)) (offs : Array (Array ℕ)) :
    Cslib.Algorithms.Lean.TimeM ℕ (List (ℕ × ℕ × Bool)) :=
  scanRangeM
    (fun a acc ↦
      scanRangeM
        (fun d acc' ↦ do
          let b := a + d
          let parents := (cells[a * k + b]?).getD []
          let tOffs := (offs[a * k + b]?).getD #[]
          let leftChildren := if b + 1 < k then (cells[a * k + (b + 1)]?).getD [] else []
          let leftOffs := if b + 1 < k then (offs[a * k + (b + 1)]?).getD #[] else #[]
          let rightChildren := if 0 < a then (cells[(a - 1) * k + b]?).getD [] else []
          let rightOffs := if 0 < a then (offs[(a - 1) * k + b]?).getD #[] else #[]
          extractEdgesForParentListM tOffs leftChildren rightChildren leftOffs rightOffs
            0 parents acc')
        0 (k - a) acc)
    0 k []

/-- Convert raw triples `(u, v, diff)` into `SignedEdge n`, filtering to indices `< n`. -/
def rawToSignedEdgesM (n : ℕ) :
    List (ℕ × ℕ × Bool) → Cslib.Algorithms.Lean.TimeM ℕ (List (SignedEdge n))
  | [] => pure []
  | (u, v, d) :: rest => do
    let _ ← stepTick
    let tl ← rawToSignedEdgesM n rest
    if hu : u < n then
      if hv : v < n then
        pure (⟨⟨u, hu⟩, ⟨v, hv⟩, d⟩ :: tl)
      else pure tl
    else pure tl

/-- Extract the complete 2-coloring constraint system `(totalVars, signedEdges)` from a completed
normalization pyramid `pyr` in `O((S.size + 1)^2)` time. -/
def extractTwoColorM (pyr : Pyramid) :
    Cslib.Algorithms.Lean.TimeM ℕ (Σ n : ℕ, List (SignedEdge n)) := do
  let (offs, totalVars) ← buildVarOffsetsM pyr.numSinks pyr.cells
  let rawEdges ← extractRawEdgesM pyr.numSinks pyr.cells offs
  let edges ← rawToSignedEdgesM totalVars rawEdges
  pure ⟨totalVars, edges⟩

/-! ### Unfolding Equations -/

/-- Unfolding equation for `buildCellOffsetsM` on `[]`. -/
theorem buildCellOffsetsM_nil (acc : Array ℕ) (curOff : ℕ) :
    buildCellOffsetsM [] acc curOff = pure (acc, curOff) := by rfl

/-- Unfolding equation for `buildCellOffsetsM` on `cons`. -/
theorem buildCellOffsetsM_cons (N : PyramidNode) (rest : List PyramidNode)
    (acc : Array ℕ) (curOff : ℕ) :
    buildCellOffsetsM (N :: rest) acc curOff =
      (do
        let _ ← stepTick
        let bns ← N.tree.binaryNodesM
        buildCellOffsetsM rest (acc.push curOff) (curOff + bns.length)) := by rfl

/-- Unfolding equation for `buildVarOffsetsM`. -/
theorem buildVarOffsetsM_eq (k : ℕ) (cells : Array (List PyramidNode)) :
    buildVarOffsetsM k cells =
      (do
        let _ ← stepTicks (k * k + 1)
        let initOffs : Array (Array ℕ) := Array.replicate (k * k) #[]
        scanRangeM
          (fun l st ↦
            scanRangeM
              (fun d st' ↦ do
                let r := l + d
                let nodes := (cells[l * k + r]?).getD []
                let (nodeOffs, nextOff) ← buildCellOffsetsM nodes #[] st'.2
                pure (st'.1.set! (l * k + r) nodeOffs, nextOff))
              0 (k - l) st)
          0 k (initOffs, 0)) := by rfl

/-- Unfolding equation for `extractEdgeForChildM`. -/
theorem extractEdgeForChildM_eq (childIdx : Array (Option ℕ)) (qVar parentIdx : ℕ)
    (isLeft : Bool) (childOffs : Array ℕ) (uIdx : ℕ) (U : PyramidNode)
    (acc : List (ℕ × ℕ × Bool)) :
    extractEdgeForChildM childIdx qVar parentIdx isLeft childOffs uIdx U acc =
      (do
        let _ ← stepTick
        let pIdx := if isLeft then U.leftParentIdx else U.rightParentIdx
        if pIdx == parentIdx then do
          let uMap := if isLeft then U.leftMap else U.rightMap
          let sp ← findFirstSplitPairM childIdx uMap U.numLeaves
          match sp with
          | Option.none => pure acc
          | some (y₁, i₁, y₂, i₂) => do
            let binRes ← findSplitBinIdxM y₁ y₂ U.tree
            match binRes with
            | Option.none => pure acc
            | some (vIdx, j₁, j₂) =>
              let vVar := childOffs.getD uIdx 0 + vIdx
              let diff := xor (decide (i₁ < i₂)) (decide (j₁ < j₂))
              pure ((qVar, vVar, diff) :: acc)
        else
          pure acc) := by rfl

/-- Unfolding equation for `extractEdgesForChildrenListM` on `[]`. -/
theorem extractEdgesForChildrenListM_nil (childIdx : Array (Option ℕ)) (qVar parentIdx : ℕ)
    (isLeft : Bool) (childOffs : Array ℕ) (uIdx : ℕ) (acc : List (ℕ × ℕ × Bool)) :
    extractEdgesForChildrenListM childIdx qVar parentIdx isLeft childOffs uIdx [] acc =
      pure acc := by rfl

/-- Unfolding equation for `extractEdgesForChildrenListM` on `cons`. -/
theorem extractEdgesForChildrenListM_cons (childIdx : Array (Option ℕ)) (qVar parentIdx : ℕ)
    (isLeft : Bool) (childOffs : Array ℕ) (uIdx : ℕ) (U : PyramidNode)
    (rest : List PyramidNode) (acc : List (ℕ × ℕ × Bool)) :
    extractEdgesForChildrenListM childIdx qVar parentIdx isLeft childOffs uIdx (U :: rest) acc =
      (do
        let _ ← stepTick
        let acc₁ ← extractEdgeForChildM childIdx qVar parentIdx isLeft childOffs uIdx U acc
        extractEdgesForChildrenListM childIdx qVar parentIdx isLeft childOffs
          (uIdx + 1) rest acc₁) := by rfl

/-- Unfolding equation for `extractEdgesForQListM` on `[]`. -/
theorem extractEdgesForQListM_nil (T : PyramidNode) (tOff tIdx : ℕ)
    (leftChildren rightChildren : List PyramidNode) (leftOffs rightOffs : Array ℕ)
    (qIdx : ℕ) (acc : List (ℕ × ℕ × Bool)) :
    extractEdgesForQListM T tOff tIdx leftChildren rightChildren leftOffs rightOffs qIdx [] acc =
      pure acc := by rfl

/-- Unfolding equation for `extractEdgesForQListM` on `cons`. -/
theorem extractEdgesForQListM_cons (T : PyramidNode) (tOff tIdx : ℕ)
    (leftChildren rightChildren : List PyramidNode) (leftOffs rightOffs : Array ℕ)
    (qIdx : ℕ) (q : PQTree ℕ) (rest : List (PQTree ℕ)) (acc : List (ℕ × ℕ × Bool)) :
    extractEdgesForQListM T tOff tIdx leftChildren rightChildren leftOffs rightOffs
      qIdx (q :: rest) acc =
      (do
        let _ ← stepTick
        let childIdx ← childIndexArrayM T.numLeaves q
        let qVar := tOff + qIdx
        let acc₁ ← extractEdgesForChildrenListM childIdx qVar tIdx true leftOffs 0 leftChildren acc
        let acc₂ ← extractEdgesForChildrenListM childIdx qVar tIdx false rightOffs 0 rightChildren
          acc₁
        extractEdgesForQListM T tOff tIdx leftChildren rightChildren leftOffs rightOffs
          (qIdx + 1) rest acc₂) := by rfl

/-- Unfolding equation for `extractEdgesForParentListM` on `[]`. -/
theorem extractEdgesForParentListM_nil (tOffs : Array ℕ)
    (leftChildren rightChildren : List PyramidNode) (leftOffs rightOffs : Array ℕ)
    (tIdx : ℕ) (acc : List (ℕ × ℕ × Bool)) :
    extractEdgesForParentListM tOffs leftChildren rightChildren leftOffs rightOffs tIdx [] acc =
      pure acc := by rfl

/-- Unfolding equation for `extractEdgesForParentListM` on `cons`. -/
theorem extractEdgesForParentListM_cons (tOffs : Array ℕ)
    (leftChildren rightChildren : List PyramidNode) (leftOffs rightOffs : Array ℕ)
    (tIdx : ℕ) (T : PyramidNode) (rest : List PyramidNode) (acc : List (ℕ × ℕ × Bool)) :
    extractEdgesForParentListM tOffs leftChildren rightChildren leftOffs rightOffs
      tIdx (T :: rest) acc =
      (do
        let _ ← stepTick
        let bns ← T.tree.binaryNodesM
        let tOff := tOffs.getD tIdx 0
        let acc₁ ← extractEdgesForQListM T tOff tIdx leftChildren rightChildren leftOffs rightOffs
          0 bns acc
        extractEdgesForParentListM tOffs leftChildren rightChildren leftOffs rightOffs
          (tIdx + 1) rest acc₁) := by rfl

/-- Unfolding equation for `extractRawEdgesM`. -/
theorem extractRawEdgesM_eq (k : ℕ) (cells : Array (List PyramidNode))
    (offs : Array (Array ℕ)) :
    extractRawEdgesM k cells offs =
      scanRangeM
        (fun a acc ↦
          scanRangeM
            (fun d acc' ↦ do
              let b := a + d
              let parents := (cells[a * k + b]?).getD []
              let tOffs := (offs[a * k + b]?).getD #[]
              let leftChildren := if b + 1 < k then (cells[a * k + (b + 1)]?).getD [] else []
              let leftOffs := if b + 1 < k then (offs[a * k + (b + 1)]?).getD #[] else #[]
              let rightChildren := if 0 < a then (cells[(a - 1) * k + b]?).getD [] else []
              let rightOffs := if 0 < a then (offs[(a - 1) * k + b]?).getD #[] else #[]
              extractEdgesForParentListM tOffs leftChildren rightChildren leftOffs rightOffs
                0 parents acc')
            0 (k - a) acc)
        0 k [] := by rfl

/-- Unfolding equation for `extractTwoColorM`. -/
theorem extractTwoColorM_eq (pyr : Pyramid) :
    extractTwoColorM pyr =
      (do
        let (offs, totalVars) ← buildVarOffsetsM pyr.numSinks pyr.cells
        let rawEdges ← extractRawEdgesM pyr.numSinks pyr.cells offs
        let edges ← rawToSignedEdgesM totalVars rawEdges
        pure ⟨totalVars, edges⟩) := by rfl

/-- Exact specification and linear time bound of `rawToSignedEdgesM`. -/
theorem rawToSignedEdgesM_spec (n : ℕ) (raw : List (ℕ × ℕ × Bool)) :
    (∀ e ∈ (rawToSignedEdgesM n raw).ret, (e.u.1, e.v.1, e.diff) ∈ raw) ∧
    (∀ u v d, (u, v, d) ∈ raw → ∀ (hu : u < n) (hv : v < n),
      (⟨⟨u, hu⟩, ⟨v, hv⟩, d⟩ : SignedEdge n) ∈ (rawToSignedEdgesM n raw).ret) ∧
    (rawToSignedEdgesM n raw).ret.length ≤ raw.length ∧
    (rawToSignedEdgesM n raw).time = raw.length := by
  induction raw with
  | nil =>
    simp [rawToSignedEdgesM]
  | cons p rest ih =>
    obtain ⟨u, v, d⟩ := p
    rw [rawToSignedEdgesM]
    simp only [Cslib.Algorithms.Lean.TimeM.ret_bind, Cslib.Algorithms.Lean.TimeM.time_bind,
      stepTick_time]
    by_cases hu : u < n
    · by_cases hv : v < n
      · simp only [hu, hv, ↓reduceDIte, List.length_cons, add_zero,
        Cslib.Algorithms.Lean.TimeM.ret_pure, Cslib.Algorithms.Lean.TimeM.time_pure]
        refine ⟨fun e he ↦ ?_, fun u' v' d' hm hu' hv' ↦ ?_, by omega, by omega⟩
        · simp only [List.mem_cons] at he
          rcases he with rfl | he'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih.1 e he')
        · simp only [List.mem_cons, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl, rfl⟩ | hm'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih.2.1 u' v' d' hm' hu' hv')
      · simp only [hu, hv, ↓reduceDIte, List.length_cons, add_zero,
        Cslib.Algorithms.Lean.TimeM.ret_pure, Cslib.Algorithms.Lean.TimeM.time_pure]
        refine ⟨fun e he ↦ List.mem_cons_of_mem _ (ih.1 e he), fun u' v' d' hm hu' hv' ↦ ?_,
          by omega, by omega⟩
        simp only [List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | hm'
        · exact absurd hv' hv
        · exact ih.2.1 u' v' d' hm' hu' hv'
    · simp only [hu, ↓reduceDIte, List.length_cons, add_zero, Cslib.Algorithms.Lean.TimeM.ret_pure,
      Cslib.Algorithms.Lean.TimeM.time_pure]
      refine ⟨fun e he ↦ List.mem_cons_of_mem _ (ih.1 e he), fun u' v' d' hm hu' hv' ↦ ?_,
        by omega, by omega⟩
      simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | hm'
      · exact absurd hu' hu
      · exact ih.2.1 u' v' d' hm' hu' hv'

end Papers.arxiv_2502_16621
