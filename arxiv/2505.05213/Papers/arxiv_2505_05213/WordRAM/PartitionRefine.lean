module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Pål Grønås Drange, Erlend
   Haugen, "Overlapping Biclustering", arXiv:2505.05213, https://arxiv.org/abs/2505.05213.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05213.WordRAM.Layout
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time CIS Partition Refinement on the Word-RAM (`arXiv:2505.05213`)

This module defines Valmari's linear-time (`O(n + m)`) partition-refinement routines computing the
critical independent sets (false-twin classes `N(u) = N(v)`) of a CSR-encoded bipartite graph on
the Word-RAM (`Basis.exact`), together with their realization certificates, history-admissibility
certificates, and loop invariants:

* `markStep`, `relabelStep`, `splitStep`, `pivotStep`, `partRefineProg`: partition-refinement
  `Memory.Prog` routines.
* `partRefineProg_realizes`: exact-basis realization certificate needing only
  `Fits w (cisTop n twoM)`.
* `validHistory_partRefineProg`: memory-safety certificate needing only
  `MemReady w (cisTop n twoM) s`.
* `PartInv`, `MarkInv`, `SplitInv`: outer and inner invariants proved in
  `PartitionRefineSteps.lean` and `PartitionRefineSpec.lean`.
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ### Partition-Refinement `Memory.Prog` Routines -/

section Programs

/-- Pass-1 step of partition refinement for pivot `x` (`d = (((n, twoM), offLo), (t, numT))`):
read neighbor `v = adj[offLo + t]`, record `cls[v]` in `touched` on first hit, swap `v` to
`splitPos[cls[v]]`, and advance `splitPos[cls[v]]`. -/
@[expose] def markStep (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let n := d.1.1.1
  let twoM := d.1.1.2
  let offLo := d.1.2
  let t := d.2.1
  let numT := d.2.2
  let v ← Memory.read (edgeBase n + offLo + t)
  if v < n then
    let c ← Memory.read (clsBase n twoM + v)
    if c < n then
      let st ← Memory.read (startBase n twoM + c)
      let sp ← Memory.read (splitBase n twoM + c)
      let pv ← Memory.read (posBase n twoM + v)
      if sp < n ∧ pv < n then
        let numT' ←
          if sp = st ∧ numT < n then
            Memory.write (touchedBase n twoM + numT) c
            pure (numT + 1)
          else
            pure numT
        let w ← Memory.read (permBase n twoM + sp)
        if w < n then
          Memory.write (permBase n twoM + pv) w
          Memory.write (permBase n twoM + sp) v
          Memory.write (posBase n twoM + w) pv
          Memory.write (posBase n twoM + v) sp
          Memory.write (splitBase n twoM + c) (sp + 1)
          pure (t + 1, numT')
        else
          pure (t + 1, numT')
      else
        pure (t + 1, numT)
    else
      pure (t + 1, numT)
  else
    pure (t + 1, numT)

/-- Relabel step of Pass 2 (`d = (((n, twoM), (st, newC)), j)`):
assign `cls[perm[st + j]] := newC`. -/
@[expose] def relabelStep (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ := do
  let n := d.1.1.1
  let twoM := d.1.1.2
  let st := d.1.2.1
  let newC := d.1.2.2
  let j := d.2
  let v ← Memory.read (permBase n twoM + st + j)
  if v < n then
    Memory.write (clsBase n twoM + v) newC
  else
    pure ()
  pure (j + 1)

/-- Pass-2 step of partition refinement (`d = ((n, twoM), (idx, curCls))`): split touched class
`c = touched[idx]` into `[sp, en)` (retained as `c`) and `[st, sp)` (new class `curCls`) when
`st < sp < en`, relabeling only the neighbor slice `[st, sp)`; otherwise reset `splitPos[c]`. -/
@[expose] def splitStep (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let n := d.1.1
  let twoM := d.1.2
  let idx := d.2.1
  let curCls := d.2.2
  let c ← Memory.read (touchedBase n twoM + idx)
  if c < n then
    let st ← Memory.read (startBase n twoM + c)
    let en ← Memory.read (endBase n twoM + c)
    let sp ← Memory.read (splitBase n twoM + c)
    if st < sp ∧ sp < en ∧ en ≤ n ∧ curCls < n then
      Memory.write (startBase n twoM + c) sp
      Memory.write (splitBase n twoM + c) sp
      Memory.write (startBase n twoM + curCls) st
      Memory.write (endBase n twoM + curCls) sp
      Memory.write (splitBase n twoM + curCls) st
      let _ ← iterate relabelStep ((n, twoM), (st, curCls)) (sp - st) 0
      pure (idx + 1, curCls + 1)
    else if st ≤ n then
      Memory.write (splitBase n twoM + c) st
      pure (idx + 1, curCls)
    else
      pure (idx + 1, curCls)
  else
    pure (idx + 1, curCls)

/-- One pivot refinement round (`d = ((n, twoM), (x, curCls))`): refine the partition by the
neighborhood of vertex `x`. -/
@[expose] def pivotStep (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let n := d.1.1
  let twoM := d.1.2
  let x := d.2.1
  let curCls := d.2.2
  let offLo ← Memory.read (offBase + x)
  let offHi ← Memory.read (offBase + x + 1)
  if offLo ≤ offHi ∧ offHi ≤ twoM then
    let deg := offHi - offLo
    let res1 ← iterate markStep ((n, twoM), offLo) deg (0, 0)
    let numT := res1.2
    if numT ≤ n then
      let res2 ← iterate splitStep (n, twoM) numT (0, curCls)
      pure (x + 1, res2.2)
    else
      pure (x + 1, curCls)
  else
    pure (x + 1, curCls)

/-- Full linear-time CIS partition refinement on `n` vertices and `twoM` directed edges: initializes
the single class `[0, n)` (when `n > 0`) and refines against every pivot `0 .. n - 1`, returning
the final number of critical independent sets `numCls`. -/
@[expose] def partRefineProg (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let n := d.1
  let twoM := d.2
  if n = 0 then
    pure 0
  else
    iotaRange (permBase n twoM, n)
    iotaRange (posBase n twoM, n)
    fillRange ((clsBase n twoM, 0), n)
    Memory.write (startBase n twoM) 0
    Memory.write (endBase n twoM) n
    Memory.write (splitBase n twoM) 0
    let res ← iterate pivotStep (n, twoM) n (0, 1)
    pure res.2

end Programs

/-! ### Result Step Lemmas, Realization, and History Admissibility -/

section RealizationAndValidity

private theorem clientResult_markStep_fst (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientResult s (markStep d)).1 = d.2.1 + 1 := by
  unfold markStep
  dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_write, clientResult_bind, clientResult_bind_read]
        split_ifs
        · simp only [clientResult_bind_write, clientResult_pure]
        · rfl
      · rw [clientResult_bind, clientResult_bind_read]
        split_ifs
        · simp only [clientResult_bind_write, clientResult_pure]
        · rfl
      · rfl
    · rfl
  · rfl

private theorem clientResult_relabelStep (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (relabelStep d) = d.2 + 1 := by
  unfold relabelStep
  dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_write, clientResult_pure]
  · rfl

private theorem clientResult_splitStep_fst (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientResult s (splitStep d)).1 = d.2.1 + 1 := by
  unfold splitStep
  dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read]
    split_ifs
    · simp only [clientResult_bind, clientResult_pure]
    · simp only [clientResult_bind_write, clientResult_pure]
    · rfl
  · rfl

private theorem clientResult_pivotStep_fst (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientResult s (pivotStep d)).1 = d.2.1 + 1 := by
  unfold pivotStep
  dsimp only
  rw [clientResult_bind_read, clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind]
    split_ifs
    · rw [clientResult_bind, clientResult_pure]
    · rfl
  · rfl

private theorem markStep_realizes :
    Realizes .exact markStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (cisTop d.1.1.1 d.1.1.2) ∧ d.1.2 + d.2.1 < d.1.1.2)
      (fun _ _ => 0) := by
  unfold markStep
  realize
  all_goals
    obtain ⟨hw, hlt⟩ := h
    simp only [cisTop_offset, clsBase_offset, startBase_offset, splitBase_offset,
      posBase_offset, touchedBase_offset, permBase_offset] at *
    simp only [initFrontier_offset] at *
    first | omega | (apply hw.of_le; omega)

private theorem relabelStep_realizes :
    Realizes .exact relabelStep (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (cisTop d.1.1.1 d.1.1.2) ∧ d.1.2.1 + d.2 < d.1.1.1)
      (fun _ _ => 0) := by
  unfold relabelStep
  realize
  all_goals
    obtain ⟨hw, hlt⟩ := h
    simp only [cisTop_offset, permBase_offset, clsBase_offset] at *
    first | omega | (apply hw.of_le; omega)

private theorem splitStep_realizes :
    Realizes .exact splitStep (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (cisTop d.1.1 d.1.2) ∧ d.2.1 < d.1.1)
      (fun _ _ => 0) := by
  unfold splitStep
  realize [relabelStep_realizes]
  all_goals
    obtain ⟨hw, hidx⟩ := h
    simp only [cisTop_offset, touchedBase_offset, startBase_offset, endBase_offset,
      splitBase_offset] at *
    try first | omega | (apply hw.of_le; omega)
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (j : ℕ) _ => j + rem = _) ?_ (Nat.zero_add _)
  intro rem j _ hsum
  dsimp only at *
  rw [clientResult_relabelStep]
  exact ⟨⟨hw, by omega⟩, by omega⟩

private theorem pivotStep_realizes :
    Realizes .exact pivotStep (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (cisTop d.1.1 d.1.2) ∧ d.2.1 < d.1.1)
      (fun _ _ => 0) := by
  unfold pivotStep
  realize [markStep_realizes, splitStep_realizes]
  all_goals
    obtain ⟨hw, hx⟩ := h
    simp only [cisTop_offset] at *
    simp only [offBase_offset, initFrontier_offset] at *
    try first | omega | (apply hw.of_le; omega)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (tn : ℕ × ℕ) _ => tn.1 + rem = _) ?_ (Nat.zero_add _)
    intro rem tn _ hsum
    dsimp only at *
    rw [clientResult_markStep_fst]
    dsimp only
    exact ⟨⟨hw, by omega⟩, by omega⟩
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (ic : ℕ × ℕ) _ => ic.1 + rem = _) ?_ (Nat.zero_add _)
    intro rem ic _ hsum
    dsimp only at *
    rw [clientResult_splitStep_fst]
    dsimp only
    exact ⟨⟨hw, by omega⟩, by omega⟩

/-- Exact-basis realization certificate for `partRefineProg`. -/
theorem partRefineProg_realizes :
    Realizes .exact partRefineProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (cisTop d.1 d.2)) (fun _ _ => 0) := by
  unfold partRefineProg
  realize [iotaRange_realizes, fillRange_realizes, pivotStep_realizes]
  all_goals
    simp only [cisTop_offset, permBase_offset, posBase_offset, clsBase_offset, startBase_offset,
      endBase_offset, splitBase_offset] at *
    try first | omega | (apply h.of_le; omega)
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (xc : ℕ × ℕ) _ => xc.1 + rem = d.1) ?_ (Nat.zero_add _)
  intro rem xc _ hsum
  dsimp only at *
  rw [clientResult_pivotStep_fst]
  dsimp only
  exact ⟨⟨h, by omega⟩, by omega⟩

/-- Chain a `Memory.write` under `MemReady w F`, threading the updated `MemReady` certificate into
the continuation without manual state annotations. -/
theorem validHistory_write_bind_ready {α : Type} {w F a v : ℕ} {s : Memory.State}
    {q : Unit → Memory.Prog α} (hs : MemReady w F s) (ha : a < s.frontier) (hv : Fits w v)
    (hq : MemReady w F ⟨Function.update s.mem a v, s.frontier⟩ →
      (Memory.spec w).ValidHistory ⟨Function.update s.mem a v, s.frontier⟩
        ((Memory.spec w).clientHistory ⟨Function.update s.mem a v, s.frontier⟩ (q ()))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (Memory.write a v >>= q)) :=
  validHistory_write_bind ha hv (hq (memReady_write hs a v hv))

private theorem validHistory_markStep_tail {w n twoM c sp pv t numT' : ℕ} {v : ℕ}
    {s : Memory.State} (hs : MemReady w (cisTop n twoM) s)
    (hv : v < n) (hc : c < n) (hsp : sp < n) (hpv : pv < n) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (do
      let wv ← Memory.read (permBase n twoM + sp)
      if wv < n then
        Memory.write (permBase n twoM + pv) wv
        Memory.write (permBase n twoM + sp) v
        Memory.write (posBase n twoM + wv) pv
        Memory.write (posBase n twoM + v) sp
        Memory.write (splitBase n twoM + c) (sp + 1)
        pure (t + 1, numT')
      else
        pure (t + 1, numT'))) := by
  have hfr := hs.2
  have hfit := hs.1.frontier_fits
  have := cisLayout_offsets n twoM
  refine validHistory_read_bind (by omega) ?_
  split_ifs with hwv
  · refine validHistory_write_bind (by omega) (hfit.of_le (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
      (validHistory_pure _ _ _)
  · exact validHistory_pure _ _ _

private theorem validHistory_markStep {w n twoM offLo : ℕ} {tn : ℕ × ℕ} {s : Memory.State}
    (hs : MemReady w (cisTop n twoM) s) (hlt : offLo + tn.1 < twoM) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (markStep (((n, twoM), offLo), tn))) := by
  rcases tn with ⟨t, numT⟩
  have hfr := hs.2
  have hfit := hs.1.frontier_fits
  have := cisLayout_offsets n twoM
  unfold markStep
  dsimp only
  refine validHistory_read_bind (by omega) ?_
  split_ifs with hv
  · refine validHistory_read_bind (by omega) ?_
    split_ifs with hc
    · refine validHistory_read_bind (by omega) ?_
      refine validHistory_read_bind (by omega) ?_
      refine validHistory_read_bind (by omega) ?_
      split_ifs with hbd hfst
      · refine validHistory_write_bind_ready hs (by omega)
          (hfit.of_le (by omega)) fun hs1 => ?_
        exact validHistory_bind_step (validHistory_pure _ _ _)
          (validHistory_markStep_tail hs1 hv hc hbd.1 hbd.2)
      · exact validHistory_bind_step (validHistory_pure _ _ _)
          (validHistory_markStep_tail hs hv hc hbd.1 hbd.2)
      · exact validHistory_pure _ _ _
    · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

private theorem validHistory_relabelStep {w n twoM st newC j : ℕ} {s : Memory.State}
    (hs : MemReady w (cisTop n twoM) s) (hlt : st + j < n) (hnewC : newC < n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (relabelStep (((n, twoM), (st, newC)), j))) := by
  have hfr := hs.2
  have hfit := hs.1.frontier_fits
  have := cisLayout_offsets n twoM
  unfold relabelStep
  dsimp only
  refine validHistory_read_bind (by omega) ?_
  split_ifs with hv
  · exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
      (validHistory_pure _ _ _)
  · exact validHistory_bind_step (validHistory_pure _ _ _) (validHistory_pure _ _ _)

private theorem validHistory_splitStep {w n twoM : ℕ} {ic : ℕ × ℕ} {s : Memory.State}
    (hs : MemReady w (cisTop n twoM) s) (hidx : ic.1 < n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (splitStep ((n, twoM), ic))) := by
  rcases ic with ⟨idx, curCls⟩
  have hfr := hs.2
  have hfit := hs.1.frontier_fits
  have := cisLayout_offsets n twoM
  unfold splitStep
  dsimp only
  refine validHistory_read_bind (by omega) ?_
  split_ifs with hc
  · refine validHistory_read_bind (by omega) ?_
    refine validHistory_read_bind (by omega) ?_
    refine validHistory_read_bind (by omega) ?_
    split_ifs with hsp hst
    · refine validHistory_write_bind_ready hs (by omega)
        (hfit.of_le (by omega)) fun hs1 => ?_
      refine validHistory_write_bind_ready hs1 (by omega)
        (hfit.of_le (by omega)) fun hs2 => ?_
      refine validHistory_write_bind_ready hs2 (by omega)
        (hfit.of_le (by omega)) fun hs3 => ?_
      refine validHistory_write_bind_ready hs3 (by omega)
        (hfit.of_le (by omega)) fun hs4 => ?_
      refine validHistory_write_bind_ready hs4 (by omega)
        (hfit.of_le (by omega)) fun hs5 => ?_
      refine validHistory_bind_step
        (validHistory_iterate_nat (Inv := MemReady w (cisTop n twoM))
          (s.mem (splitBase n twoM + s.mem (touchedBase n twoM + idx)) -
            s.mem (startBase n twoM + s.mem (touchedBase n twoM + idx))) 0
          (fun j hj t ht =>
            ⟨validHistory_relabelStep ht (by omega) hsp.2.2.2, clientResult_relabelStep _ t⟩) hs5)
        (validHistory_pure _ _ _)
    · exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
        (validHistory_pure _ _ _)
    · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

private theorem validHistory_pivotStep {w n twoM : ℕ} {xc : ℕ × ℕ} {s : Memory.State}
    (hs : MemReady w (cisTop n twoM) s) (hx : xc.1 < n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (pivotStep ((n, twoM), xc))) := by
  rcases xc with ⟨x, curCls⟩
  have hfr := hs.2
  have := cisLayout_offsets n twoM
  unfold pivotStep
  dsimp only
  refine validHistory_read_bind (by omega) ?_
  refine validHistory_read_bind (by omega) ?_
  split_ifs with hoff
  · have hloop1 := validHistory_iterate_fst (Inv := MemReady w (cisTop n twoM))
      (body := markStep) (d := ((n, twoM), s.mem (offBase + x)))
      (s.mem (offBase + x + 1) - s.mem (offBase + x)) 0 0
      (fun t ht numT st hst =>
        ⟨validHistory_markStep hst (by omega), clientResult_markStep_fst _ st⟩) hs
    refine validHistory_bind_step hloop1 ?_
    have ht1 : MemReady w (cisTop n twoM) _ := MonotoneMemInv.pres hs hloop1
    split_ifs with hnt
    · refine validHistory_bind_step
        (validHistory_iterate_fst (Inv := MemReady w (cisTop n twoM))
          (body := splitStep) (d := (n, twoM)) _ 0 curCls
          (fun idx hidx c st hst =>
            ⟨validHistory_splitStep hst (by omega), clientResult_splitStep_fst _ st⟩) ht1)
        (validHistory_pure _ _ _)
    · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

/-- `ValidHistory` certificate for `partRefineProg`, requiring only
`MemReady w (cisTop n twoM) s`. -/
theorem validHistory_partRefineProg {w n twoM : ℕ} {s : Memory.State}
    (hs : MemReady w (cisTop n twoM) s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (partRefineProg (n, twoM))) := by
  have hlay := cisLayout_offsets n twoM
  unfold partRefineProg
  dsimp only
  split_ifs with hn
  · exact validHistory_pure _ _ _
  · have h1 := validHistory_iotaRange (d := (permBase n twoM, n)) hs (by omega)
    refine validHistory_bind_step h1 ?_
    have hs1 := MonotoneMemInv.pres hs h1
    have h2 := validHistory_iotaRange (d := (posBase n twoM, n)) hs1 (by omega)
    refine validHistory_bind_step h2 ?_
    have hs2 := MonotoneMemInv.pres hs1 h2
    have h3 := validHistory_fillRange (d := ((clsBase n twoM, 0), n)) hs2
      (by omega) (fits_zero w)
    refine validHistory_bind_step h3 ?_
    have hs3 := MonotoneMemInv.pres hs2 h3
    have hfr3 := hs3.2
    have hfit3 := hs3.1.frontier_fits
    refine validHistory_write_bind_ready hs3 (by omega) (fits_zero w)
      fun hs4 => ?_
    refine validHistory_write_bind_ready hs4 (by omega) (hfit3.of_le (by omega))
      fun hs5 => ?_
    refine validHistory_write_bind_ready hs5 (by omega) (fits_zero w)
      fun hs6 => ?_
    refine validHistory_bind_step
      (validHistory_iterate_fst (Inv := MemReady w (cisTop n twoM))
        (body := pivotStep) (d := (n, twoM)) n 0 1
        (fun x hx c st hst =>
          ⟨validHistory_pivotStep hst (by omega), clientResult_pivotStep_fst _ st⟩) hs6)
      (validHistory_pure _ _ _)

private theorem frontier_iterate_aux {δ α : Type} (step : δ × α → Memory.Prog α)
    (hstep : ∀ d a s, ((Memory.spec 0).clientState s (step (d, a))).frontier = s.frontier)
    (d : δ) (n : ℕ) (a : α) (s : Memory.State) :
    ((Memory.spec 0).clientState s (iterate step d n a)).frontier = s.frontier := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    dsimp only [iterate]
    rw [clientState_bind]
    exact (ih _ _).trans (hstep d a s)

/-- `partRefineProg` preserves the memory frontier. -/
theorem frontier_partRefineProg (d : ℕ × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (partRefineProg d)).frontier = s.frontier := by
  have hm : ∀ x a t, ((Memory.spec 0).clientState t (markStep (x, a))).frontier = t.frontier := by
    intro x a t
    unfold markStep; dsimp only
    rw [clientState_bind_read]
    split_ifs
    · rw [clientState_bind_read]
      split_ifs
      · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read]
        split_ifs
        · rw [clientState_bind_write, clientState_bind, clientState_pure, clientState_bind_read]
          split_ifs
          · rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
              clientState_bind_write, clientState_bind_write, clientState_pure]
          · rfl
        · rw [clientState_bind, clientState_pure, clientState_bind_read]
          split_ifs
          · rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
              clientState_bind_write, clientState_bind_write, clientState_pure]
          · rfl
        · rfl
      · rfl
    · rfl
  have hr : ∀ x a t,
      ((Memory.spec 0).clientState t (relabelStep (x, a))).frontier = t.frontier := by
    intro x a t
    unfold relabelStep; dsimp only
    rw [clientState_bind_read]
    split_ifs
    · rw [clientState_bind_write, clientState_pure]
    · rfl
  have hs : ∀ x a t, ((Memory.spec 0).clientState t (splitStep (x, a))).frontier = t.frontier := by
    intro x a t
    unfold splitStep; dsimp only
    rw [clientState_bind_read]
    split_ifs
    · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read]
      split_ifs
      · rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
          clientState_bind_write, clientState_bind_write, clientState_bind, clientState_pure]
        exact frontier_iterate_aux relabelStep hr _ _ _ _
      · rw [clientState_bind_write, clientState_pure]
      · rfl
    · rfl
  have hp : ∀ x a t, ((Memory.spec 0).clientState t (pivotStep (x, a))).frontier = t.frontier := by
    intro x a t
    unfold pivotStep; dsimp only
    rw [clientState_bind_read, clientState_bind_read]
    split_ifs
    · rw [clientState_bind]
      split_ifs
      · rw [clientState_bind, clientState_pure]
        exact (frontier_iterate_aux splitStep hs _ _ _ _).trans
          (frontier_iterate_aux markStep hm _ _ _ _)
      · exact frontier_iterate_aux markStep hm _ _ _ _
    · rfl
  unfold partRefineProg; dsimp only
  split_ifs
  · rfl
  · rw [clientState_bind, clientState_bind, clientState_bind,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind, clientState_pure]
    rw [frontier_iterate_aux pivotStep hp]
    dsimp only
    rw [frontier_fillRange, frontier_iotaRange, frontier_iotaRange]

/-- Execution and cost characterization of `markStep` on valid indices (`sp = st` first-touch
branch and `sp ≠ st` subsequent-touch branch). -/
theorem markStep_eval {n twoM offLo t numT v : ℕ} {s : Memory.State}
    (hv_mem : s.mem (edgeBase n + offLo + t) = v) (hv_lt : v < n)
    (hc_lt : s.mem (clsBase n twoM + v) < n)
    (hsp_lt : s.mem (splitBase n twoM + s.mem (clsBase n twoM + v)) < n)
    (hpv_lt : s.mem (posBase n twoM + v) < n)
    (hw_lt : s.mem (permBase n twoM +
      s.mem (splitBase n twoM + s.mem (clsBase n twoM + v))) < n)
    (hnt : s.mem (splitBase n twoM + s.mem (clsBase n twoM + v)) =
      s.mem (startBase n twoM + s.mem (clsBase n twoM + v)) → numT < n) :
    let c := s.mem (clsBase n twoM + v)
    let st := s.mem (startBase n twoM + c)
    let sp := s.mem (splitBase n twoM + c)
    let pv := s.mem (posBase n twoM + v)
    let w := s.mem (permBase n twoM + sp)
    let s1 : Memory.State :=
      if sp = st then ⟨Function.update s.mem (touchedBase n twoM + numT) c, s.frontier⟩ else s
    let numT' := if sp = st then numT + 1 else numT
    let m' : ℕ → ℕ :=
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update s1.mem (permBase n twoM + pv) w)
              (permBase n twoM + sp) v)
            (posBase n twoM + w) pv)
          (posBase n twoM + v) sp)
        (splitBase n twoM + c) (sp + 1)
    let d := (((n, twoM), offLo), (t, numT))
    (Memory.spec 0).clientResult s (markStep d) = (t + 1, numT') ∧
    (Memory.spec 0).clientState s (markStep d) = ⟨m', s.frontier⟩ ∧
    memoryCost (markStep d) s ≤ 12 := by
  intro c st sp pv w s1 numT' m' d
  have hperm_upd :
      (Function.update s.mem (touchedBase n twoM + numT) (s.mem (clsBase n twoM + v)))
        (permBase n twoM + s.mem (splitBase n twoM + s.mem (clsBase n twoM + v))) = w := by
    refine Function.update_of_ne ?_ _ _
    rw [permBase_offset, touchedBase_offset]
    omega
  by_cases hst_eq : sp = st
  · have hnt' : numT < n := hnt hst_eq
    have hs1_def : s1 = ⟨Function.update s.mem (touchedBase n twoM + numT) c, s.frontier⟩ := by
      dsimp only [s1]; rw [ite_eq_left hst_eq]
    have hnt'_def : numT' = numT + 1 := by dsimp only [numT']; rw [ite_eq_left hst_eq]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [markStep, d]
      rw [clientResult_bind_read, hv_mem, ite_eq_left hv_lt,
        clientResult_bind_read, ite_eq_left hc_lt,
        clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        ite_eq_left ⟨hsp_lt, hpv_lt⟩, ite_eq_left ⟨hst_eq, hnt'⟩,
        clientResult_bind_write, clientResult_bind, clientResult_pure, clientState_pure,
        clientResult_bind_read]
      dsimp only
      simp only [hperm_upd]
      rw [ite_eq_left hw_lt,
        clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
        clientResult_bind_write, clientResult_bind_write, clientResult_pure, hnt'_def]
    · dsimp only [markStep, d]
      rw [clientState_bind_read, hv_mem, ite_eq_left hv_lt,
        clientState_bind_read, ite_eq_left hc_lt,
        clientState_bind_read, clientState_bind_read, clientState_bind_read,
        ite_eq_left ⟨hsp_lt, hpv_lt⟩, ite_eq_left ⟨hst_eq, hnt'⟩,
        clientState_bind_write, clientState_bind, clientResult_pure, clientState_pure,
        clientState_bind_read]
      dsimp only
      simp only [hperm_upd]
      rw [ite_eq_left hw_lt,
        clientState_bind_write, clientState_bind_write, clientState_bind_write,
        clientState_bind_write, clientState_bind_write, clientState_pure]
      dsimp only [m']; rw [hs1_def]
    · unfold markStep; dsimp only [d]
      rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_mem,
        ite_eq_left hv_lt, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        ite_eq_left hc_lt, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        ite_eq_left ⟨hsp_lt, hpv_lt⟩, ite_eq_left ⟨hst_eq, hnt'⟩,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_pure, clientResult_pure, clientState_pure,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
      dsimp only
      simp only [hperm_upd]
      rw [ite_eq_left hw_lt,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_pure]
  · have hs1_def : s1 = s := by dsimp only [s1]; rw [ite_eq_right hst_eq]
    have hnt'_def : numT' = numT := by dsimp only [numT']; rw [ite_eq_right hst_eq]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [markStep, d]
      rw [clientResult_bind_read, hv_mem, ite_eq_left hv_lt,
        clientResult_bind_read, ite_eq_left hc_lt,
        clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        ite_eq_left ⟨hsp_lt, hpv_lt⟩, ite_eq_right (fun h => hst_eq h.1),
        clientResult_bind, clientResult_pure, clientState_pure,
        clientResult_bind_read, ite_eq_left hw_lt,
        clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
        clientResult_bind_write, clientResult_bind_write, clientResult_pure, hnt'_def]
    · dsimp only [markStep, d]
      rw [clientState_bind_read, hv_mem, ite_eq_left hv_lt,
        clientState_bind_read, ite_eq_left hc_lt,
        clientState_bind_read, clientState_bind_read, clientState_bind_read,
        ite_eq_left ⟨hsp_lt, hpv_lt⟩, ite_eq_right (fun h => hst_eq h.1),
        clientState_bind, clientResult_pure, clientState_pure,
        clientState_bind_read, ite_eq_left hw_lt,
        clientState_bind_write, clientState_bind_write, clientState_bind_write,
        clientState_bind_write, clientState_bind_write, clientState_pure]
      dsimp only [m']; rw [hs1_def]
    · unfold markStep; dsimp only [d]
      rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_mem,
        ite_eq_left hv_lt, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        ite_eq_left hc_lt, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        ite_eq_left ⟨hsp_lt, hpv_lt⟩, ite_eq_right (fun h => hst_eq h.1),
        memoryCost_bind', memoryCost_pure, clientResult_pure, clientState_pure,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        ite_eq_left hw_lt,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_pure]
      omega

/-- Execution characterization of `relabelStep` when `perm[st + j] < n`. -/
theorem relabelStep_eval {n twoM st newC j : ℕ} {s : Memory.State}
    (hv : s.mem (permBase n twoM + st + j) < n) :
    (Memory.spec 0).clientResult s (relabelStep (((n, twoM), (st, newC)), j)) = j + 1 ∧
    (Memory.spec 0).clientState s (relabelStep (((n, twoM), (st, newC)), j)) =
      ⟨Function.update s.mem (clsBase n twoM + s.mem (permBase n twoM + st + j)) newC,
        s.frontier⟩ := by
  unfold relabelStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_left hv,
    clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- `memoryCost` bound for a single `relabelStep`. -/
theorem memoryCost_relabelStep_le (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (relabelStep d) s ≤ 2 := by
  unfold relabelStep
  rw [memoryCost_bind', memoryCost_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
  · dsimp only; rw [memoryCost_pure]; omega

/-- Execution and cost characterization of `splitStep` in the proper-split branch
(`st < sp < en ≤ n`, `curCls < n`). -/
theorem splitStep_eval_split {n twoM idx curCls : ℕ} {s : Memory.State}
    (hc : s.mem (touchedBase n twoM + idx) < n)
    (hcond :
      let c := s.mem (touchedBase n twoM + idx)
      let st := s.mem (startBase n twoM + c)
      let en := s.mem (endBase n twoM + c)
      let sp := s.mem (splitBase n twoM + c)
      st < sp ∧ sp < en ∧ en ≤ n ∧ curCls < n) :
    let c := s.mem (touchedBase n twoM + idx)
    let st := s.mem (startBase n twoM + c)
    let sp := s.mem (splitBase n twoM + c)
    let s5 : Memory.State :=
      ⟨Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update s.mem (startBase n twoM + c) sp)
              (splitBase n twoM + c) sp)
            (startBase n twoM + curCls) st)
          (endBase n twoM + curCls) sp)
        (splitBase n twoM + curCls) st, s.frontier⟩
    (Memory.spec 0).clientResult s (splitStep ((n, twoM), (idx, curCls))) =
      (idx + 1, curCls + 1) ∧
    (Memory.spec 0).clientState s (splitStep ((n, twoM), (idx, curCls))) =
      (Memory.spec 0).clientState s5 (iterate relabelStep ((n, twoM), (st, curCls)) (sp - st) 0) ∧
    memoryCost (splitStep ((n, twoM), (idx, curCls))) s =
      9 + memoryCost (iterate relabelStep ((n, twoM), (st, curCls)) (sp - st) 0) s5 := by
  intro c st sp s5
  refine ⟨?_, ?_, ?_⟩
  · unfold splitStep; dsimp only
    rw [clientResult_bind_read, ite_eq_left hc,
      clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
      ite_eq_left hcond,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind_write, clientResult_bind_write,
      clientResult_bind, clientResult_pure]
  · unfold splitStep; dsimp only
    rw [clientState_bind_read, ite_eq_left hc,
      clientState_bind_read, clientState_bind_read, clientState_bind_read,
      ite_eq_left hcond,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_bind_write,
      clientState_bind, clientState_pure]
  · unfold splitStep; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, ite_eq_left hc,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      ite_eq_left hcond,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_pure]
    change 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
      (memoryCost (iterate relabelStep ((n, twoM), (st, curCls)) (sp - st) 0) s5 + 0))))))))) = _
    omega

/-- Execution and cost characterization of `splitStep` in the no-split reset branch
(`¬(st < sp ∧ sp < en ∧ en ≤ n ∧ curCls < n)` and `st ≤ n`). -/
theorem splitStep_eval_nosplit {n twoM idx curCls : ℕ} {s : Memory.State}
    (hc : s.mem (touchedBase n twoM + idx) < n)
    (hncond :
      let c := s.mem (touchedBase n twoM + idx)
      let st := s.mem (startBase n twoM + c)
      let en := s.mem (endBase n twoM + c)
      let sp := s.mem (splitBase n twoM + c)
      ¬(st < sp ∧ sp < en ∧ en ≤ n ∧ curCls < n))
    (hst : s.mem (startBase n twoM + s.mem (touchedBase n twoM + idx)) ≤ n) :
    let c := s.mem (touchedBase n twoM + idx)
    let st := s.mem (startBase n twoM + c)
    (Memory.spec 0).clientResult s (splitStep ((n, twoM), (idx, curCls))) = (idx + 1, curCls) ∧
    (Memory.spec 0).clientState s (splitStep ((n, twoM), (idx, curCls))) =
      ⟨Function.update s.mem (splitBase n twoM + c) st, s.frontier⟩ ∧
    memoryCost (splitStep ((n, twoM), (idx, curCls))) s = 5 := by
  intro c st
  refine ⟨?_, ?_, ?_⟩
  · unfold splitStep; dsimp only
    rw [clientResult_bind_read, ite_eq_left hc,
      clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
      ite_eq_right hncond, ite_eq_left hst, clientResult_bind_write, clientResult_pure]
  · unfold splitStep; dsimp only
    rw [clientState_bind_read, ite_eq_left hc,
      clientState_bind_read, clientState_bind_read, clientState_bind_read,
      ite_eq_right hncond, ite_eq_left hst, clientState_bind_write, clientState_pure]
  · unfold splitStep; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, ite_eq_left hc,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      ite_eq_right hncond, ite_eq_left hst, memoryCost_bind', memoryCost_write, memoryCost_pure]

/-- Execution and cost characterization of `pivotStep` under valid CSR offsets and touched count. -/
theorem pivotStep_eval {n twoM x curCls offLo offHi deg : ℕ} {s : Memory.State}
    (hoffLo : s.mem (offBase + x) = offLo) (hoffHi : s.mem (offBase + x + 1) = offHi)
    (hoff_le : offLo ≤ offHi ∧ offHi ≤ twoM) (hdeg : offHi - offLo = deg)
    (hnumT : ((Memory.spec 0).clientResult s (iterate markStep ((n, twoM), offLo) deg (0, 0))).2 ≤
      n) :
    let r1 := (Memory.spec 0).clientResult s (iterate markStep ((n, twoM), offLo) deg (0, 0))
    let s1 := (Memory.spec 0).clientState s (iterate markStep ((n, twoM), offLo) deg (0, 0))
    let r2 := (Memory.spec 0).clientResult s1 (iterate splitStep (n, twoM) r1.2 (0, curCls))
    let s2 := (Memory.spec 0).clientState s1 (iterate splitStep (n, twoM) r1.2 (0, curCls))
    (Memory.spec 0).clientResult s (pivotStep ((n, twoM), (x, curCls))) = (x + 1, r2.2) ∧
    (Memory.spec 0).clientState s (pivotStep ((n, twoM), (x, curCls))) = s2 ∧
    memoryCost (pivotStep ((n, twoM), (x, curCls))) s =
      2 + memoryCost (iterate markStep ((n, twoM), offLo) deg (0, 0)) s +
        memoryCost (iterate splitStep (n, twoM) r1.2 (0, curCls)) s1 := by
  intro r1 s1 r2 s2
  refine ⟨?_, ?_, ?_⟩
  · unfold pivotStep; dsimp only
    rw [clientResult_bind_read, hoffLo, clientResult_bind_read, hoffHi,
      ite_eq_left hoff_le, hdeg, clientResult_bind]
    change (Memory.spec 0).clientResult s1 (if r1.2 ≤ n then _ else _) = _
    rw [ite_eq_left hnumT, clientResult_bind, clientResult_pure]
  · unfold pivotStep; dsimp only
    rw [clientState_bind_read, hoffLo, clientState_bind_read, hoffHi,
      ite_eq_left hoff_le, hdeg, clientState_bind]
    change (Memory.spec 0).clientState s1 (if r1.2 ≤ n then _ else _) = _
    rw [ite_eq_left hnumT, clientState_bind, clientState_pure]
  · unfold pivotStep; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hoffLo,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hoffHi,
      ite_eq_left hoff_le, hdeg, memoryCost_bind']
    change 1 + (1 + (memoryCost (iterate markStep ((n, twoM), offLo) deg (0, 0)) s +
      memoryCost (if r1.2 ≤ n then
        iterate splitStep (n, twoM) r1.2 (0, curCls) >>= fun res2 => pure (x + 1, res2.2)
      else pure (x + 1, curCls)) s1)) = _
    rw [ite_eq_left hnumT, memoryCost_bind', memoryCost_pure]
    omega

/-- Execution characterization of `partRefineProg` when `n = 0`. -/
theorem partRefineProg_zero_eval (twoM : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (partRefineProg (0, twoM)) = 0 ∧
    (Memory.spec 0).clientState s (partRefineProg (0, twoM)) = s ∧
    memoryCost (partRefineProg (0, twoM)) s = 0 := by
  unfold partRefineProg; dsimp only
  rw [ite_eq_left rfl, clientResult_pure, clientState_pure, memoryCost_pure]
  exact ⟨rfl, rfl, rfl⟩

/-- Execution and cost characterization of `partRefineProg` when `n ≠ 0`. -/
theorem partRefineProg_pos_eval {n twoM : ℕ} (hn : n ≠ 0) (s : Memory.State) :
    let s1 := (Memory.spec 0).clientState s (iotaRange (permBase n twoM, n))
    let s2 := (Memory.spec 0).clientState s1 (iotaRange (posBase n twoM, n))
    let s3 := (Memory.spec 0).clientState s2 (fillRange ((clsBase n twoM, 0), n))
    let s6 : Memory.State :=
      ⟨Function.update
        (Function.update
          (Function.update s3.mem (startBase n twoM) 0)
          (endBase n twoM) n)
        (splitBase n twoM) 0, s3.frontier⟩
    (Memory.spec 0).clientResult s (partRefineProg (n, twoM)) =
      ((Memory.spec 0).clientResult s6 (iterate pivotStep (n, twoM) n (0, 1))).2 ∧
    (Memory.spec 0).clientState s (partRefineProg (n, twoM)) =
      (Memory.spec 0).clientState s6 (iterate pivotStep (n, twoM) n (0, 1)) ∧
    memoryCost (partRefineProg (n, twoM)) s =
      memoryCost (iotaRange (permBase n twoM, n)) s +
      memoryCost (iotaRange (posBase n twoM, n)) s1 +
      memoryCost (fillRange ((clsBase n twoM, 0), n)) s2 + 3 +
      memoryCost (iterate pivotStep (n, twoM) n (0, 1)) s6 := by
  intro s1 s2 s3 s6
  refine ⟨?_, ?_, ?_⟩
  · unfold partRefineProg; dsimp only
    rw [ite_eq_right hn, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
      clientResult_bind, clientResult_pure]
  · unfold partRefineProg; dsimp only
    rw [ite_eq_right hn, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind_write, clientState_bind_write, clientState_bind_write,
      clientState_bind, clientState_pure]
  · unfold partRefineProg; dsimp only
    rw [ite_eq_right hn]
    simp only [memoryCost_bind', memoryCost_write, memoryCost_pure]
    change memoryCost (iotaRange (permBase n twoM, n)) s +
      (memoryCost (iotaRange (posBase n twoM, n)) s1 +
        (memoryCost (fillRange ((clsBase n twoM, 0), n)) s2 +
          (1 + (1 + (1 + (memoryCost (iterate pivotStep (n, twoM) n (0, 1)) s6 + 0)))))) = _
    omega

end RealizationAndValidity

/-! ### Partition-Refinement Invariants -/

section Invariants

/-- Core partition-refinement invariant after processing pivots `0, …, x - 1` (`0 < n₁ + n₂`):
* `CSRLoaded G k s` holds;
* `perm` and `pos` are inverse permutations of `0 .. n - 1`;
* classes `0 .. numCls - 1` partition `[0, n)` into nonempty intervals `[start[c], end_[c])` with
  `splitPos[c] = start[c]` and total length `n`;
* two vertices `u, v` share a class iff they have identical adjacency to all pivots `< x`. -/
structure PartInv {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (k x numCls : ℕ) (s : Memory.State) : Prop where
  /-- Input CSR remains intact. -/
  csr : CSRLoaded G k s
  /-- At least one class. -/
  numCls_pos : 1 ≤ numCls
  /-- At most `n` classes. -/
  numCls_le : numCls ≤ n₁ + n₂
  /-- `perm` maps `[0, n)` into `[0, n)`. -/
  perm_lt : ∀ i < n₁ + n₂, s.mem (permBase (n₁ + n₂) (twoM G) + i) < n₁ + n₂
  /-- `pos` maps `[0, n)` into `[0, n)`. -/
  pos_lt : ∀ v < n₁ + n₂, s.mem (posBase (n₁ + n₂) (twoM G) + v) < n₁ + n₂
  /-- `pos[perm[i]] = i`. -/
  pos_perm : ∀ i < n₁ + n₂,
    s.mem (posBase (n₁ + n₂) (twoM G) + s.mem (permBase (n₁ + n₂) (twoM G) + i)) = i
  /-- `perm[pos[v]] = v`. -/
  perm_pos : ∀ v < n₁ + n₂,
    s.mem (permBase (n₁ + n₂) (twoM G) + s.mem (posBase (n₁ + n₂) (twoM G) + v)) = v
  /-- Each class interval is nonempty and within `[0, n]`. -/
  interval_bounds : ∀ c < numCls,
    s.mem (startBase (n₁ + n₂) (twoM G) + c) < s.mem (endBase (n₁ + n₂) (twoM G) + c) ∧
    s.mem (endBase (n₁ + n₂) (twoM G) + c) ≤ n₁ + n₂
  /-- Sum of class sizes equals `n`. -/
  interval_sum : (∑ c : Fin numCls,
    (s.mem (endBase (n₁ + n₂) (twoM G) + c.1) - s.mem (startBase (n₁ + n₂) (twoM G) + c.1))) =
    n₁ + n₂
  /-- Split cursors are reset to class starts. -/
  split_eq_start : ∀ c < numCls,
    s.mem (splitBase (n₁ + n₂) (twoM G) + c) = s.mem (startBase (n₁ + n₂) (twoM G) + c)
  /-- Every vertex's class id is `< numCls` and its position lies inside its class interval. -/
  pos_mem_interval : ∀ v < n₁ + n₂,
    let c := s.mem (clsBase (n₁ + n₂) (twoM G) + v)
    c < numCls ∧
    s.mem (startBase (n₁ + n₂) (twoM G) + c) ≤ s.mem (posBase (n₁ + n₂) (twoM G) + v) ∧
    s.mem (posBase (n₁ + n₂) (twoM G) + v) < s.mem (endBase (n₁ + n₂) (twoM G) + c)
  /-- Every slot inside `[start[c], end_[c])` belongs to class `c`. -/
  cls_of_interval : ∀ c < numCls, ∀ i,
    s.mem (startBase (n₁ + n₂) (twoM G) + c) ≤ i →
    i < s.mem (endBase (n₁ + n₂) (twoM G) + c) →
    s.mem (clsBase (n₁ + n₂) (twoM G) + s.mem (permBase (n₁ + n₂) (twoM G) + i)) = c
  /-- Exact neighborhood agreement on pivots `< x`. -/
  refines : ∀ (u v : Fin (n₁ + n₂)),
    s.mem (clsBase (n₁ + n₂) (twoM G) + u.1) = s.mem (clsBase (n₁ + n₂) (twoM G) + v.1) ↔
      ∀ p : Fin (n₁ + n₂), p.1 < x → (G.Adj (toSum p) (toSum u) ↔ G.Adj (toSum p) (toSum v))

/-- Intermediate invariant during Pass 1 (`markStep`) for pivot `x` after `t` distinct neighbors. -/
structure MarkInv {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (k : ℕ) (x : Fin (n₁ + n₂)) (numCls t numT : ℕ) (s : Memory.State) : Prop where
  /-- Input CSR remains intact. -/
  csr : CSRLoaded G k s
  /-- At least one class. -/
  numCls_pos : 1 ≤ numCls
  /-- At most `n` classes. -/
  numCls_le : numCls ≤ n₁ + n₂
  /-- `perm` maps `[0, n)` into `[0, n)`. -/
  perm_lt : ∀ i < n₁ + n₂, s.mem (permBase (n₁ + n₂) (twoM G) + i) < n₁ + n₂
  /-- `pos` maps `[0, n)` into `[0, n)`. -/
  pos_lt : ∀ v < n₁ + n₂, s.mem (posBase (n₁ + n₂) (twoM G) + v) < n₁ + n₂
  /-- `pos[perm[i]] = i`. -/
  pos_perm : ∀ i < n₁ + n₂,
    s.mem (posBase (n₁ + n₂) (twoM G) + s.mem (permBase (n₁ + n₂) (twoM G) + i)) = i
  /-- `perm[pos[v]] = v`. -/
  perm_pos : ∀ v < n₁ + n₂,
    s.mem (permBase (n₁ + n₂) (twoM G) + s.mem (posBase (n₁ + n₂) (twoM G) + v)) = v
  /-- Each class interval is nonempty and within `[0, n]`. -/
  interval_bounds : ∀ c < numCls,
    s.mem (startBase (n₁ + n₂) (twoM G) + c) < s.mem (endBase (n₁ + n₂) (twoM G) + c) ∧
    s.mem (endBase (n₁ + n₂) (twoM G) + c) ≤ n₁ + n₂
  /-- Sum of class sizes equals `n`. -/
  interval_sum : (∑ c : Fin numCls,
    (s.mem (endBase (n₁ + n₂) (twoM G) + c.1) - s.mem (startBase (n₁ + n₂) (twoM G) + c.1))) =
    n₁ + n₂
  /-- `splitPos[c]` lies in `[start[c], end_[c]]`. -/
  split_bounds : ∀ c < numCls,
    s.mem (startBase (n₁ + n₂) (twoM G) + c) ≤ s.mem (splitBase (n₁ + n₂) (twoM G) + c) ∧
    s.mem (splitBase (n₁ + n₂) (twoM G) + c) ≤ s.mem (endBase (n₁ + n₂) (twoM G) + c)
  /-- Every vertex lies inside its class interval. -/
  pos_mem_interval : ∀ v < n₁ + n₂,
    let c := s.mem (clsBase (n₁ + n₂) (twoM G) + v)
    c < numCls ∧
    s.mem (startBase (n₁ + n₂) (twoM G) + c) ≤ s.mem (posBase (n₁ + n₂) (twoM G) + v) ∧
    s.mem (posBase (n₁ + n₂) (twoM G) + v) < s.mem (endBase (n₁ + n₂) (twoM G) + c)
  /-- Every slot inside `[start[c], end_[c])` belongs to class `c`. -/
  cls_of_interval : ∀ c < numCls, ∀ i,
    s.mem (startBase (n₁ + n₂) (twoM G) + c) ≤ i →
    i < s.mem (endBase (n₁ + n₂) (twoM G) + c) →
    s.mem (clsBase (n₁ + n₂) (twoM G) + s.mem (permBase (n₁ + n₂) (twoM G) + i)) = c
  /-- Previous pivot refinement invariant. -/
  refines_prev : ∀ (u v : Fin (n₁ + n₂)),
    s.mem (clsBase (n₁ + n₂) (twoM G) + u.1) = s.mem (clsBase (n₁ + n₂) (twoM G) + v.1) ↔
      ∀ p : Fin (n₁ + n₂), p.1 < x.1 → (G.Adj (toSum p) (toSum u) ↔ G.Adj (toSum p) (toSum v))
  /-- Exact characterization of marked vertices (those swapped before `splitPos[cls[v]]`). -/
  marked_iff : ∀ (v : Fin (n₁ + n₂)),
    let c := s.mem (clsBase (n₁ + n₂) (twoM G) + v.1)
    s.mem (posBase (n₁ + n₂) (twoM G) + v.1) < s.mem (splitBase (n₁ + n₂) (twoM G) + c) ↔
      ∃ j < t, ∃ hj' : j < (adjList G x).length, (adjList G x)[j] = v
  /-- Number of touched classes is at most `numCls`. -/
  numT_le : numT ≤ numCls
  /-- Touched entries are valid class indices `< numCls`. -/
  touched_lt : ∀ idx < numT, s.mem (touchedBase (n₁ + n₂) (twoM G) + idx) < numCls
  /-- Touched entries are pairwise distinct. -/
  touched_inj : ∀ i < numT, ∀ j < numT,
    s.mem (touchedBase (n₁ + n₂) (twoM G) + i) = s.mem (touchedBase (n₁ + n₂) (twoM G) + j) →
    i = j
  /-- A class is in `touched[0..numT)` iff it has at least one marked vertex. -/
  touched_iff : ∀ c < numCls,
    (∃ idx < numT, s.mem (touchedBase (n₁ + n₂) (twoM G) + idx) = c) ↔
      s.mem (startBase (n₁ + n₂) (twoM G) + c) < s.mem (splitBase (n₁ + n₂) (twoM G) + c)
  /-- Sum of marked prefix lengths equals `t`. -/
  split_sum : (∑ c : Fin numCls,
    (s.mem (splitBase (n₁ + n₂) (twoM G) + c.1) - s.mem (startBase (n₁ + n₂) (twoM G) + c.1))) = t

/-- Intermediate invariant during Pass 2 (`splitStep`) for pivot `x`, after processing `idx` of
the `numT` touched classes, having `curCls` total classes (`numCls₀ ≤ curCls ≤ n`). -/
structure SplitInv {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (k : ℕ) (x : Fin (n₁ + n₂)) (numCls₀ numT idx curCls : ℕ) (s : Memory.State) : Prop where
  /-- Input CSR remains intact. -/
  csr : CSRLoaded G k s
  /-- At least one initial class. -/
  numCls₀_pos : 1 ≤ numCls₀
  /-- Class count only grows. -/
  numCls₀_le : numCls₀ ≤ curCls
  /-- At most `n` classes. -/
  curCls_le : curCls ≤ n₁ + n₂
  /-- `perm` maps `[0, n)` into `[0, n)`. -/
  perm_lt : ∀ i < n₁ + n₂, s.mem (permBase (n₁ + n₂) (twoM G) + i) < n₁ + n₂
  /-- `pos` maps `[0, n)` into `[0, n)`. -/
  pos_lt : ∀ v < n₁ + n₂, s.mem (posBase (n₁ + n₂) (twoM G) + v) < n₁ + n₂
  /-- `pos[perm[i]] = i`. -/
  pos_perm : ∀ i < n₁ + n₂,
    s.mem (posBase (n₁ + n₂) (twoM G) + s.mem (permBase (n₁ + n₂) (twoM G) + i)) = i
  /-- `perm[pos[v]] = v`. -/
  perm_pos : ∀ v < n₁ + n₂,
    s.mem (permBase (n₁ + n₂) (twoM G) + s.mem (posBase (n₁ + n₂) (twoM G) + v)) = v
  /-- Each class interval is nonempty and within `[0, n]`. -/
  interval_bounds : ∀ c < curCls,
    s.mem (startBase (n₁ + n₂) (twoM G) + c) < s.mem (endBase (n₁ + n₂) (twoM G) + c) ∧
    s.mem (endBase (n₁ + n₂) (twoM G) + c) ≤ n₁ + n₂
  /-- Sum of class sizes equals `n`. -/
  interval_sum : (∑ c : Fin curCls,
    (s.mem (endBase (n₁ + n₂) (twoM G) + c.1) - s.mem (startBase (n₁ + n₂) (twoM G) + c.1))) =
    n₁ + n₂
  /-- Every vertex lies inside its class interval. -/
  pos_mem_interval : ∀ v < n₁ + n₂,
    let c := s.mem (clsBase (n₁ + n₂) (twoM G) + v)
    c < curCls ∧
    s.mem (startBase (n₁ + n₂) (twoM G) + c) ≤ s.mem (posBase (n₁ + n₂) (twoM G) + v) ∧
    s.mem (posBase (n₁ + n₂) (twoM G) + v) < s.mem (endBase (n₁ + n₂) (twoM G) + c)
  /-- Every slot inside `[start[c], end_[c])` belongs to class `c`. -/
  cls_of_interval : ∀ c < curCls, ∀ i,
    s.mem (startBase (n₁ + n₂) (twoM G) + c) ≤ i →
    i < s.mem (endBase (n₁ + n₂) (twoM G) + c) →
    s.mem (clsBase (n₁ + n₂) (twoM G) + s.mem (permBase (n₁ + n₂) (twoM G) + i)) = c
  /-- Touched entries are valid initial class indices `< numCls₀`. -/
  touched_lt : ∀ i < numT, s.mem (touchedBase (n₁ + n₂) (twoM G) + i) < numCls₀
  /-- Touched entries are pairwise distinct. -/
  touched_inj : ∀ i < numT, ∀ j < numT,
    s.mem (touchedBase (n₁ + n₂) (twoM G) + i) = s.mem (touchedBase (n₁ + n₂) (twoM G) + j) →
    i = j
  /-- Unprocessed touched classes hold their marked split prefix matching `G.Adj x`. -/
  split_pending : ∀ i, idx ≤ i → i < numT →
    let c := s.mem (touchedBase (n₁ + n₂) (twoM G) + i)
    s.mem (startBase (n₁ + n₂) (twoM G) + c) < s.mem (splitBase (n₁ + n₂) (twoM G) + c) ∧
    s.mem (splitBase (n₁ + n₂) (twoM G) + c) ≤ s.mem (endBase (n₁ + n₂) (twoM G) + c) ∧
    ∀ v : Fin (n₁ + n₂), s.mem (clsBase (n₁ + n₂) (twoM G) + v.1) = c →
      (s.mem (posBase (n₁ + n₂) (twoM G) + v.1) < s.mem (splitBase (n₁ + n₂) (twoM G) + c) ↔
        G.Adj (toSum x) (toSum v))
  /-- All classes not pending refinement have `splitPos[c] = start[c]`. -/
  split_done : ∀ c < curCls,
    (∀ i, idx ≤ i → i < numT → s.mem (touchedBase (n₁ + n₂) (twoM G) + i) ≠ c) →
    s.mem (splitBase (n₁ + n₂) (twoM G) + c) = s.mem (startBase (n₁ + n₂) (twoM G) + c)
  /-- Every vertex in a class not pending refinement agrees with its classmates on pivot `x`. -/
  refines_split : ∀ (u v : Fin (n₁ + n₂)),
    s.mem (clsBase (n₁ + n₂) (twoM G) + u.1) = s.mem (clsBase (n₁ + n₂) (twoM G) + v.1) ↔
      (∀ p : Fin (n₁ + n₂), p.1 < x.1 → (G.Adj (toSum p) (toSum u) ↔ G.Adj (toSum p) (toSum v))) ∧
      ((∀ i, idx ≤ i → i < numT →
          s.mem (touchedBase (n₁ + n₂) (twoM G) + i) ≠
            s.mem (clsBase (n₁ + n₂) (twoM G) + u.1)) →
        (G.Adj (toSum x) (toSum u) ↔ G.Adj (toSum x) (toSum v)))
  /-- Remaining work potential: sum of marked sizes of unprocessed touched classes. -/
  rem_work_le : (∑ i : Fin numT,
    if idx ≤ i.1 then
      let c := s.mem (touchedBase (n₁ + n₂) (twoM G) + i.1)
      s.mem (splitBase (n₁ + n₂) (twoM G) + c) - s.mem (startBase (n₁ + n₂) (twoM G) + c)
    else 0) ≤ (adjList G x).length

end Invariants

end Papers.arxiv_2505_05213
