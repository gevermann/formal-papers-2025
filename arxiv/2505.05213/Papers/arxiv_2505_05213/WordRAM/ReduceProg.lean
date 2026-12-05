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

public import Papers.arxiv_2505_05213.WordRAM.PartitionRefineSpec
public import Papers.arxiv_2505_05213.Kernel
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Reduction Rules 1 & 2 on the Word-RAM (`arXiv:2505.05213`)

Building directly on `partRefineProg`, this module defines the `O(n + m)` Word-RAM (`Basis.exact`)
routines implementing Reduction rules 1 and 2 (`\label{red:1}`,
`main.tex:525-536`), together with their realization and history-admissibility certificates,
postcondition structure `ReduceInv`, and helper specifications:

* `qDegScanStep`, `qDegClassStep`: read-only scan of one representative per CIS computing its
  capped quotient degree `qDeg[c] ∈ {0, 1, 2}` and first neighbor class `firstNbr[c]`.
* `rr1Step`: marks `keepCls[c] = 1` iff CIS `c` survives Reduction rule 1, counting `remCls`.
* `markKeepVtxStep`, `rr2Step`: marks `keepVtx[v] = 1` for the first `min(|I_c|, kCap + 1)`
  vertices of each surviving CIS `c`.
* `reduceProg`: combines `partRefineProg`, quotient degrees, RR1, and RR2, returning
  `(numCls, remCls)`.
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ### Reduction-Rule `Memory.Prog` Routines -/

section Programs

/-- Read-only scan step (`d = (((n, twoM), offLo), (t, (degQ, fNbr)))`): inspect the `t`-th
neighbor of a CIS representative, tracking whether the CIS has `0`, `1`, or `≥ 2` distinct neighbor
classes (`degQ ∈ {0, 1, 2}`) and recording the first neighbor class `fNbr`. -/
@[expose] def qDegScanStep (d : ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))) :
    Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let n := d.1.1.1
  let twoM := d.1.1.2
  let offLo := d.1.2
  let t := d.2.1
  let degQ := d.2.2.1
  let fNbr := d.2.2.2
  let u ← Memory.read (edgeBase n + offLo + t)
  if u < n then
    let dCls ← Memory.read (clsBase n twoM + u)
    if degQ = 0 ∧ dCls < n then
      pure (t + 1, (1, dCls))
    else if degQ = 1 ∧ dCls ≠ fNbr then
      pure (t + 1, (2, fNbr))
    else
      pure (t + 1, (degQ, fNbr))
  else
    pure (t + 1, (degQ, fNbr))

/-- Compute `qDeg[c] ∈ {0, 1, 2}` and `firstNbr[c]` for CIS class `c` by scanning the adjacency
list of its canonical representative `perm[start[c]]`. -/
@[expose] def qDegClassStep (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let n := d.1.1
  let twoM := d.1.2
  let c := d.2
  let st ← Memory.read (startBase n twoM + c)
  if st < n then
    let rep ← Memory.read (permBase n twoM + st)
    if rep < n then
      let offLo ← Memory.read (offBase + rep)
      let offHi ← Memory.read (offBase + rep + 1)
      if offLo ≤ offHi ∧ offHi ≤ twoM then
        let res ← iterate qDegScanStep ((n, twoM), offLo) (offHi - offLo) (0, (0, 0))
        let degQ := res.2.1
        let fNbr := res.2.2
        if degQ ≤ 2 ∧ fNbr < n then
          Memory.write (qDegBase n twoM + c) degQ
          Memory.write (firstNbrBase n twoM + c) fNbr
          pure (c + 1)
        else
          pure (c + 1)
      else
        pure (c + 1)
    else
      pure (c + 1)
  else
    pure (c + 1)

/-- Reduction rule 1 class-marking step (`d = ((n, twoM), (c, remCls))`): set `keepCls[c] := 0`
if `c` is isolated (`qDeg[c] = 0`) or part of an isolated edge (`qDeg[c] = 1 ∧ qDeg[firstNbr[c]] =
1`), and `keepCls[c] := 1` (incrementing `remCls`) otherwise. -/
@[expose] def rr1Step (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let n := d.1.1
  let twoM := d.1.2
  let c := d.2.1
  let remCls := d.2.2
  let qd ← Memory.read (qDegBase n twoM + c)
  if qd = 0 then
    Memory.write (keepClsBase n twoM + c) 0
    pure (c + 1, remCls)
  else if qd = 1 then
    let nb ← Memory.read (firstNbrBase n twoM + c)
    if nb < n then
      let nbDeg ← Memory.read (qDegBase n twoM + nb)
      if nbDeg = 1 then
        Memory.write (keepClsBase n twoM + c) 0
        pure (c + 1, remCls)
      else
        Memory.write (keepClsBase n twoM + c) 1
        pure (c + 1, remCls + 1)
    else
      Memory.write (keepClsBase n twoM + c) 0
      pure (c + 1, remCls)
  else
    Memory.write (keepClsBase n twoM + c) 1
    pure (c + 1, remCls + 1)

/-- Reduction rule 2 inner marking step (`d = (((n, twoM), st), j)`): mark `perm[st + j]` as
surviving (`keepVtx[v] := 1`). -/
@[expose] def markKeepVtxStep (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let n := d.1.1.1
  let twoM := d.1.1.2
  let st := d.1.2
  let j := d.2
  let v ← Memory.read (permBase n twoM + st + j)
  if v < n then
    Memory.write (keepVtxBase n twoM + v) 1
  else
    pure ()
  pure (j + 1)

/-- Reduction rule 2 class step (`d = (((n, twoM), kCap), c)`): if `keepCls[c] = 1`, mark the
first `min (end_[c] - start[c]) (kCap + 1)` vertices in class `c` as surviving in `keepVtx`. -/
@[expose] def rr2Step (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let n := d.1.1.1
  let twoM := d.1.1.2
  let kCap := d.1.2
  let c := d.2
  let kc ← Memory.read (keepClsBase n twoM + c)
  if kc = 1 then
    let st ← Memory.read (startBase n twoM + c)
    let en ← Memory.read (endBase n twoM + c)
    if st ≤ en ∧ en ≤ n then
      let sz := en - st
      if kCap + 1 < sz then
        let _ ← iterate markKeepVtxStep ((n, twoM), st) (kCap + 1) 0
        pure (c + 1)
      else
        let _ ← iterate markKeepVtxStep ((n, twoM), st) sz 0
        pure (c + 1)
    else
      pure (c + 1)
  else
    pure (c + 1)

/-- Full linear-time CIS + Reduction rules 1 & 2 pipeline (`d = ((n, twoM), kCap)`): computes CIS
classes, marks surviving CISs in `keepCls` and surviving vertices in `keepVtx`, and returns
`(numCls, remCls)`. -/
@[expose] def reduceProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog (ℕ × ℕ) := do
  let n := d.1.1
  let twoM := d.1.2
  let kCap := d.2
  let numCls ← partRefineProg (n, twoM)
  if n = 0 ∨ numCls > n then
    pure (0, 0)
  else
    let _ ← iterate qDegClassStep (n, twoM) numCls 0
    let res1 ← iterate rr1Step (n, twoM) numCls (0, 0)
    fillRange ((keepVtxBase n twoM, 0), n)
    let _ ← iterate rr2Step ((n, twoM), kCap) numCls 0
    pure (numCls, res1.2)

end Programs

/-! ### Result Step Lemmas, Realization, and History Admissibility -/

section RealizationAndValidity

/-- `qDegScanStep` always increments its neighbor index `t`. -/
theorem clientResult_qDegScanStep_fst (d : ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ)))
    (s : Memory.State) :
    ((Memory.spec 0).clientResult s (qDegScanStep d)).1 = d.2.1 + 1 := by
  unfold qDegScanStep
  dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_read]; split_ifs <;> rfl
  · rfl

/-- `qDegScanStep` is read-only. -/
theorem clientState_qDegScanStep (d : ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ)))
    (s : Memory.State) :
    (Memory.spec 0).clientState s (qDegScanStep d) = s := by
  unfold qDegScanStep
  dsimp only
  rw [clientState_bind_read]
  split_ifs
  · rw [clientState_bind_read]; split_ifs <;> rfl
  · rfl

/-- `qDegClassStep` always increments its class index `c`. -/
theorem clientResult_qDegClassStep (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (qDegClassStep d) = d.2 + 1 := by
  unfold qDegClassStep
  dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read, clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind]
        split_ifs
        · rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]
        · rfl
      · rfl
    · rfl
  · rfl

/-- `rr1Step` always increments its class index `c`. -/
theorem clientResult_rr1Step_fst (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientResult s (rr1Step d)).1 = d.2.1 + 1 := by
  unfold rr1Step
  dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_write, clientResult_pure]
  · rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read]
      split_ifs <;> rw [clientResult_bind_write, clientResult_pure]
    · rw [clientResult_bind_write, clientResult_pure]
  · rw [clientResult_bind_write, clientResult_pure]

/-- `markKeepVtxStep` always increments its offset `j`. -/
theorem clientResult_markKeepVtxStep (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (markKeepVtxStep d) = d.2 + 1 := by
  unfold markKeepVtxStep
  dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_write, clientResult_pure]
  · rfl

/-- `rr2Step` always increments its class index `c`. -/
theorem clientResult_rr2Step (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (rr2Step d) = d.2 + 1 := by
  unfold rr2Step
  dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_read, clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind, clientResult_pure]
    · rw [clientResult_bind, clientResult_pure]
    · rfl
  · rfl

private theorem qDegScanStep_realizes :
    Realizes .exact qDegScanStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ => Fits w (cisTop d.1.1.1 d.1.1.2) ∧ d.1.2 + d.2.1 < d.1.1.2)
      (fun _ _ => 0) := by
  unfold qDegScanStep
  realize
  all_goals
    obtain ⟨hw, hlt⟩ := h
    simp only [cisTop_offset, clsBase_offset] at *
    simp only [edgeBase_offset, initFrontier_offset] at *
    first | omega | (apply hw.of_le; omega)

private theorem qDegClassStep_realizes :
    Realizes .exact qDegClassStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (cisTop d.1.1 d.1.2) ∧ d.2 < d.1.1)
      (fun _ _ => 0) := by
  unfold qDegClassStep
  realize [qDegScanStep_realizes]
  all_goals
    obtain ⟨hw, hc⟩ := h
    simp only [cisTop_offset, startBase_offset, permBase_offset, qDegBase_offset,
      firstNbrBase_offset] at *
    simp only [offBase_offset, initFrontier_offset] at *
    try first | omega | (apply hw.of_le; omega)
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (st : ℕ × (ℕ × ℕ)) _ => st.1 + rem = _) ?_ (Nat.zero_add _)
  intro rem st _ hsum
  dsimp only at *
  rw [clientResult_qDegScanStep_fst]
  dsimp only
  exact ⟨⟨hw, by omega⟩, by omega⟩

private theorem rr1Step_realizes :
    Realizes .exact rr1Step (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (cisTop d.1.1 d.1.2) ∧ d.2.1 < d.1.1 ∧ d.2.2 ≤ d.2.1)
      (fun _ _ => 0) := by
  unfold rr1Step
  realize
  all_goals
    obtain ⟨hw, hc, hrem⟩ := h
    simp only [cisTop_offset, qDegBase_offset, firstNbrBase_offset, keepClsBase_offset] at *
    first | omega | (apply hw.of_le; omega)

private theorem markKeepVtxStep_realizes :
    Realizes .exact markKeepVtxStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (cisTop d.1.1.1 d.1.1.2) ∧ d.1.2 + d.2 < d.1.1.1)
      (fun _ _ => 0) := by
  unfold markKeepVtxStep
  realize
  all_goals
    obtain ⟨hw, hlt⟩ := h
    simp only [cisTop_offset, permBase_offset, keepVtxBase_offset] at *
    first | omega | (apply hw.of_le; omega)

private theorem rr2Step_realizes :
    Realizes .exact rr2Step (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (cisTop d.1.1.1 d.1.1.2) ∧ d.1.2 ≤ d.1.1.1 ∧ d.2 < d.1.1.1)
      (fun _ _ => 0) := by
  unfold rr2Step
  realize [markKeepVtxStep_realizes]
  all_goals
    obtain ⟨hw, hk, hc⟩ := h
    simp only [cisTop_offset, keepClsBase_offset, startBase_offset, endBase_offset] at *
    try first | omega | (apply hw.of_le; omega)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (j : ℕ) _ => j + rem = _) ?_ (Nat.zero_add _)
    intro rem j _ hsum
    dsimp only at *
    rw [clientResult_markKeepVtxStep]
    dsimp only
    exact ⟨⟨hw, by omega⟩, by omega⟩
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (j : ℕ) _ => j + rem = _) ?_ (Nat.zero_add _)
    intro rem j _ hsum
    dsimp only at *
    rw [clientResult_markKeepVtxStep]
    dsimp only
    exact ⟨⟨hw, by omega⟩, by omega⟩

private theorem clientResult_rr1Step_snd_le (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    ((Memory.spec 0).clientResult s (rr1Step d)).2 ≤ d.2.2 + 1 := by
  unfold rr1Step
  dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_write, clientResult_pure]; omega
  · rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_write, clientResult_pure]; omega
      · rw [clientResult_bind_write, clientResult_pure]
    · rw [clientResult_bind_write, clientResult_pure]; omega
  · rw [clientResult_bind_write, clientResult_pure]

/-- Exact-basis realization certificate for `reduceProg`. -/
theorem reduceProg_realizes :
    Realizes .exact reduceProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => Fits w (cisTop d.1.1 d.1.2) ∧ d.2 ≤ d.1.1)
      (fun _ _ => 0) := by
  unfold reduceProg
  realize [partRefineProg_realizes, qDegClassStep_realizes, rr1Step_realizes,
    fillRange_realizes, rr2Step_realizes]
  all_goals
    obtain ⟨hw, hk⟩ := h
    simp only [cisTop_offset, keepVtxBase_offset] at *
    try first | omega | (apply hw.of_le; omega)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (c : ℕ) _ => c + rem = _) ?_ (Nat.zero_add _)
    intro rem c _ hsum
    dsimp only at *
    rw [clientResult_qDegClassStep]
    dsimp only
    exact ⟨⟨hw, by omega⟩, by omega⟩
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (cr : ℕ × ℕ) _ => cr.1 + rem = _ ∧ cr.2 ≤ cr.1) ?_ ⟨Nat.zero_add _, le_rfl⟩
    intro rem cr t ⟨hsum, hle⟩
    dsimp only at *
    have h1 := clientResult_rr1Step_fst ((d.1.1, d.1.2), cr) t
    have h2 := clientResult_rr1Step_snd_le ((d.1.1, d.1.2), cr) t
    dsimp only at h1 h2
    exact ⟨⟨hw, by omega, hle⟩, by omega, by omega⟩
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (c : ℕ) _ => c + rem = _) ?_ (Nat.zero_add _)
    intro rem c _ hsum
    dsimp only at *
    rw [clientResult_rr2Step]
    dsimp only
    exact ⟨⟨hw, hk, by omega⟩, by omega⟩

private theorem validHistory_qDegScanStep {w n twoM offLo : ℕ} {st : ℕ × (ℕ × ℕ)}
    {s : Memory.State} (hs : MemReady w (cisTop n twoM) s) (hlt : offLo + st.1 < twoM) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (qDegScanStep (((n, twoM), offLo), st))) := by
  rcases st with ⟨t, degQ, fNbr⟩
  have hfr := hs.2
  simp only [cisTop_offset] at hfr
  unfold qDegScanStep
  dsimp only
  refine validHistory_read_bind (by
    simp only [edgeBase_offset, initFrontier_offset] at hfr ⊢; omega) ?_
  split_ifs with hu
  · refine validHistory_read_bind (by simp only [clsBase_offset]; omega) ?_
    split_ifs <;> exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

private theorem validHistory_qDegClassStep {w n twoM c : ℕ} {s : Memory.State}
    (hs : MemReady w (cisTop n twoM) s) (hc : c < n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (qDegClassStep ((n, twoM), c))) := by
  have hfr := hs.2
  have hfit := hs.1.frontier_fits
  simp only [cisTop_offset] at hfr
  unfold qDegClassStep
  dsimp only
  refine validHistory_read_bind (by simp only [startBase_offset]; omega) ?_
  split_ifs with hst
  · refine validHistory_read_bind (by rw [permBase_offset]; omega) ?_
    split_ifs with hrep
    · refine validHistory_read_bind (by
        rw [offBase_offset]; rw [initFrontier_offset] at hfr; omega) ?_
      refine validHistory_read_bind (by
        rw [offBase_offset]; rw [initFrontier_offset] at hfr; omega) ?_
      split_ifs with hoff
      · have hloop := validHistory_iterate_fst (Inv := MemReady w (cisTop n twoM))
          (body := qDegScanStep) (d := ((n, twoM), s.mem (offBase + s.mem (permBase n twoM +
            s.mem (startBase n twoM + c)))))
          (s.mem (offBase + s.mem (permBase n twoM + s.mem (startBase n twoM + c)) + 1) -
            s.mem (offBase + s.mem (permBase n twoM + s.mem (startBase n twoM + c))))
          0 (0, 0)
          (fun t ht df st' hst' =>
            ⟨validHistory_qDegScanStep hst' (by omega), clientResult_qDegScanStep_fst _ st'⟩) hs
        refine validHistory_bind_step hloop ?_
        have hs1 := MonotoneMemInv.pres hs hloop
        have hfr1 := hs1.2
        have hfit1 := hs1.1.frontier_fits
        simp only [cisTop_offset] at hfr1
        split_ifs with hbd
        · refine validHistory_write_bind (by simp only [qDegBase_offset]; omega)
            (hfit1.of_le (by omega)) ?_
          exact validHistory_write_bind (by simp only [firstNbrBase_offset]; omega)
            (hfit1.of_le (by omega)) (validHistory_pure _ _ _)
        · exact validHistory_pure _ _ _
      · exact validHistory_pure _ _ _
    · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

private theorem validHistory_rr1Step {w n twoM : ℕ} {cr : ℕ × ℕ} {s : Memory.State}
    (hs : MemReady w (cisTop n twoM) s) (hc : cr.1 < n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (rr1Step ((n, twoM), cr))) := by
  rcases cr with ⟨c, remCls⟩
  have hfr := hs.2
  have hfit := hs.1.frontier_fits
  simp only [cisTop_offset] at hfr
  unfold rr1Step
  dsimp only
  refine validHistory_read_bind (by simp only [qDegBase_offset]; omega) ?_
  split_ifs with h0 h1
  · exact validHistory_write_bind (by simp only [keepClsBase_offset]; omega) (fits_zero w)
      (validHistory_pure _ _ _)
  · refine validHistory_read_bind (by simp only [firstNbrBase_offset]; omega) ?_
    split_ifs with hnb
    · refine validHistory_read_bind (by simp only [qDegBase_offset]; omega) ?_
      split_ifs
      · exact validHistory_write_bind (by simp only [keepClsBase_offset]; omega) (fits_zero w)
          (validHistory_pure _ _ _)
      · exact validHistory_write_bind (by
        simp only [keepClsBase_offset]; omega) (hfit.of_le (by omega))
          (validHistory_pure _ _ _)
    · exact validHistory_write_bind (by simp only [keepClsBase_offset]; omega) (fits_zero w)
        (validHistory_pure _ _ _)
  · exact validHistory_write_bind (by simp only [keepClsBase_offset]; omega) (hfit.of_le (by omega))
      (validHistory_pure _ _ _)

private theorem validHistory_markKeepVtxStep {w n twoM st j : ℕ} {s : Memory.State}
    (hs : MemReady w (cisTop n twoM) s) (hlt : st + j < n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (markKeepVtxStep (((n, twoM), st), j))) := by
  have hfr := hs.2
  have hfit := hs.1.frontier_fits
  simp only [cisTop_offset] at hfr
  unfold markKeepVtxStep
  dsimp only
  refine validHistory_read_bind (by simp only [permBase_offset]; omega) ?_
  split_ifs with hv
  · exact validHistory_write_bind (by simp only [keepVtxBase_offset]; omega) (hfit.of_le (by omega))
      (validHistory_pure _ _ _)
  · exact validHistory_bind_step (validHistory_pure _ _ _) (validHistory_pure _ _ _)

private theorem validHistory_rr2Step {w n twoM kCap c : ℕ} {s : Memory.State}
    (hs : MemReady w (cisTop n twoM) s) (hc : c < n) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (rr2Step (((n, twoM), kCap), c))) := by
  have hfr := hs.2
  simp only [cisTop_offset] at hfr
  unfold rr2Step
  dsimp only
  refine validHistory_read_bind (by simp only [keepClsBase_offset]; omega) ?_
  split_ifs with hkc
  · refine validHistory_read_bind (by simp only [startBase_offset]; omega) ?_
    refine validHistory_read_bind (by simp only [endBase_offset]; omega) ?_
    split_ifs with hbd hlt
    · refine validHistory_bind_step
        (validHistory_iterate_nat (Inv := MemReady w (cisTop n twoM))
          (body := markKeepVtxStep)
          (d := ((n, twoM), s.mem (startBase n twoM + c))) (kCap + 1) 0
          (fun j hj t ht =>
            ⟨validHistory_markKeepVtxStep ht (by omega), clientResult_markKeepVtxStep _ t⟩) hs)
        (validHistory_pure _ _ _)
    · refine validHistory_bind_step
        (validHistory_iterate_nat (Inv := MemReady w (cisTop n twoM))
          (body := markKeepVtxStep)
          (d := ((n, twoM), s.mem (startBase n twoM + c)))
          (s.mem (endBase n twoM + c) - s.mem (startBase n twoM + c)) 0
          (fun j hj t ht =>
            ⟨validHistory_markKeepVtxStep ht (by omega), clientResult_markKeepVtxStep _ t⟩) hs)
        (validHistory_pure _ _ _)
    · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

/-- `ValidHistory` certificate for `reduceProg`, requiring only `MemReady w (cisTop n twoM) s`. -/
theorem validHistory_reduceProg {w n twoM kCap : ℕ} {s : Memory.State}
    (hs : MemReady w (cisTop n twoM) s) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (reduceProg ((n, twoM), kCap))) := by
  unfold reduceProg
  dsimp only
  have h0 := validHistory_partRefineProg (n := n) (twoM := twoM) hs
  refine validHistory_bind_step h0 ?_
  have hs0 := MonotoneMemInv.pres hs h0
  set m := (Memory.spec 0).clientResult s (partRefineProg (n, twoM))
  split_ifs with hskip
  · exact validHistory_pure _ _ _
  · have hm_le : m ≤ n := by omega
    have h1 := validHistory_iterate_nat (Inv := MemReady w (cisTop n twoM))
      (body := qDegClassStep) (d := (n, twoM)) m 0
      (fun c hc t ht => ⟨validHistory_qDegClassStep ht (by omega), clientResult_qDegClassStep _ t⟩)
      hs0
    refine validHistory_bind_step h1 ?_
    have hs1 := MonotoneMemInv.pres hs0 h1
    have h2 := validHistory_iterate_fst (Inv := MemReady w (cisTop n twoM))
      (body := rr1Step) (d := (n, twoM)) m 0 0
      (fun c hc r t ht => ⟨validHistory_rr1Step ht (by omega), clientResult_rr1Step_fst _ t⟩) hs1
    refine validHistory_bind_step h2 ?_
    have hs2 := MonotoneMemInv.pres hs1 h2
    have h3 := validHistory_fillRange (d := ((keepVtxBase n twoM, 0), n)) hs2
      (by simp only [keepVtxBase_offset, cisTop_offset]; omega) (fits_zero w)
    refine validHistory_bind_step h3 ?_
    have hs3 := MonotoneMemInv.pres hs2 h3
    have h4 := validHistory_iterate_nat (Inv := MemReady w (cisTop n twoM))
      (body := rr2Step) (d := ((n, twoM), kCap)) m 0
      (fun c hc t ht => ⟨validHistory_rr2Step ht (by omega), clientResult_rr2Step _ t⟩) hs3
    exact validHistory_bind_step h4 (validHistory_pure _ _ _)

private theorem frontier_iterate_red {δ α : Type} (step : δ × α → Memory.Prog α)
    (hstep : ∀ d a s, ((Memory.spec 0).clientState s (step (d, a))).frontier = s.frontier)
    (d : δ) (n : ℕ) (a : α) (s : Memory.State) :
    ((Memory.spec 0).clientState s (iterate step d n a)).frontier = s.frontier := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    dsimp only [iterate]
    rw [clientState_bind]
    exact (ih _ _).trans (hstep d a s)

/-- `reduceProg` preserves the memory frontier. -/
theorem frontier_reduceProg (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (reduceProg d)).frontier = s.frontier := by
  have hqd : ∀ x a t,
      ((Memory.spec 0).clientState t (qDegClassStep (x, a))).frontier = t.frontier := by
    intro x a t
    unfold qDegClassStep; dsimp only
    rw [clientState_bind_read]
    split_ifs
    · rw [clientState_bind_read]
      split_ifs
      · rw [clientState_bind_read, clientState_bind_read]
        split_ifs
        · rw [clientState_bind,
            clientState_iterate_eq_of qDegScanStep _ (fun _ u => clientState_qDegScanStep _ u)]
          split_ifs
          · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
          · rfl
        · rfl
      · rfl
    · rfl
  have hr1 : ∀ x a t, ((Memory.spec 0).clientState t (rr1Step (x, a))).frontier = t.frontier := by
    intro x a t
    unfold rr1Step; dsimp only
    rw [clientState_bind_read]
    split_ifs
    · rw [clientState_bind_write, clientState_pure]
    · rw [clientState_bind_read]
      split_ifs
      · rw [clientState_bind_read]
        split_ifs
        · rw [clientState_bind_write, clientState_pure]
        · rw [clientState_bind_write, clientState_pure]
      · rw [clientState_bind_write, clientState_pure]
    · rw [clientState_bind_write, clientState_pure]
  have hmk : ∀ x a t,
      ((Memory.spec 0).clientState t (markKeepVtxStep (x, a))).frontier = t.frontier := by
    intro x a t
    unfold markKeepVtxStep; dsimp only
    rw [clientState_bind_read]
    split_ifs
    · rw [clientState_bind_write, clientState_pure]
    · rfl
  have hr2 : ∀ x a t, ((Memory.spec 0).clientState t (rr2Step (x, a))).frontier = t.frontier := by
    intro x a t
    unfold rr2Step; dsimp only
    rw [clientState_bind_read]
    split_ifs
    · rw [clientState_bind_read, clientState_bind_read]
      split_ifs
      · rw [clientState_bind, clientState_pure]
        exact frontier_iterate_red markKeepVtxStep hmk _ _ _ _
      · rw [clientState_bind, clientState_pure]
        exact frontier_iterate_red markKeepVtxStep hmk _ _ _ _
      · rfl
    · rfl
  unfold reduceProg; dsimp only
  rw [clientState_bind]
  split_ifs
  · rw [clientState_pure]; exact frontier_partRefineProg _ s
  · rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_pure]
    rw [frontier_iterate_red rr2Step hr2, frontier_fillRange, frontier_iterate_red rr1Step hr1,
      frontier_iterate_red qDegClassStep hqd, frontier_partRefineProg]

/-- Execution and cost characterization of `qDegClassStep` on a valid class representative. -/
theorem qDegClassStep_eval {n twoM c st rep offLo offHi deg : ℕ} {t : Memory.State}
    (hst_eq : t.mem (startBase n twoM + c) = st) (hst_lt : st < n)
    (hrep_eq : t.mem (permBase n twoM + st) = rep) (hrep_lt : rep < n)
    (hoffLo : t.mem (offBase + rep) = offLo) (hoffHi : t.mem (offBase + rep + 1) = offHi)
    (hoff_le : offLo ≤ offHi ∧ offHi ≤ twoM) (hdeg : offHi - offLo = deg)
    (hscan_ro : (Memory.spec 0).clientState t
      (iterate qDegScanStep ((n, twoM), offLo) deg (0, (0, 0))) = t)
    (hdeg_le : ((Memory.spec 0).clientResult t
      (iterate qDegScanStep ((n, twoM), offLo) deg (0, (0, 0)))).2.1 ≤ 2)
    (hfn_lt : ((Memory.spec 0).clientResult t
      (iterate qDegScanStep ((n, twoM), offLo) deg (0, (0, 0)))).2.2 < n) :
    let sr := (Memory.spec 0).clientResult t
      (iterate qDegScanStep ((n, twoM), offLo) deg (0, (0, 0)))
    ((Memory.spec 0).clientState t (qDegClassStep ((n, twoM), c))).mem =
      Function.update (Function.update t.mem (qDegBase n twoM + c) sr.2.1)
        (firstNbrBase n twoM + c) sr.2.2 ∧
    memoryCost (qDegClassStep ((n, twoM), c)) t =
      6 + memoryCost (iterate qDegScanStep ((n, twoM), offLo) deg (0, (0, 0))) t := by
  intro sr
  refine ⟨?_, ?_⟩
  · unfold qDegClassStep; dsimp only
    rw [clientState_bind_read, hst_eq, ite_eq_left hst_lt,
      clientState_bind_read, hrep_eq, ite_eq_left hrep_lt,
      clientState_bind_read, hoffLo, clientState_bind_read, hoffHi,
      ite_eq_left hoff_le, hdeg, clientState_bind, hscan_ro]
    change ((Memory.spec 0).clientState t
      (if sr.2.1 ≤ 2 ∧ sr.2.2 < n then _ else _)).mem = _
    rw [ite_eq_left ⟨hdeg_le, hfn_lt⟩, clientState_bind_write, clientState_bind_write,
      clientState_pure]
  · unfold qDegClassStep; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      hst_eq, ite_eq_left hst_lt,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      hrep_eq, ite_eq_left hrep_lt,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hoffLo,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hoffHi,
      ite_eq_left hoff_le, hdeg, memoryCost_bind', hscan_ro]
    change 1 + (1 + (1 + (1 + (memoryCost _ t +
      memoryCost (if sr.2.1 ≤ 2 ∧ sr.2.2 < n then _ else _) t)))) = _
    rw [ite_eq_left ⟨hdeg_le, hfn_lt⟩, memoryCost_bind', memoryCost_write,
      memoryCost_bind', memoryCost_write, memoryCost_pure]
    omega

/-- Execution and cost characterization of `rr1Step` when `qDeg[c] = 0`. -/
theorem rr1Step_eval_zero {n twoM c rem : ℕ} {t : Memory.State}
    (hq0 : t.mem (qDegBase n twoM + c) = 0) :
    memoryCost (rr1Step ((n, twoM), (c, rem))) t ≤ 4 ∧
    (Memory.spec 0).clientResult t (rr1Step ((n, twoM), (c, rem))) = (c + 1, rem) ∧
    ((Memory.spec 0).clientState t (rr1Step ((n, twoM), (c, rem)))).mem =
      Function.update t.mem (keepClsBase n twoM + c) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold rr1Step; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      hq0, ite_eq_left rfl, memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
  · unfold rr1Step; dsimp only
    rw [clientResult_bind_read, hq0, ite_eq_left rfl, clientResult_bind_write, clientResult_pure]
  · unfold rr1Step; dsimp only
    rw [clientState_bind_read, hq0, ite_eq_left rfl, clientState_bind_write, clientState_pure]

/-- Execution and cost characterization of `rr1Step` when `qDeg[c] = 1` and `firstNbr[c] < n`. -/
theorem rr1Step_eval_one {n twoM c rem nb : ℕ} {t : Memory.State}
    (hq1 : t.mem (qDegBase n twoM + c) = 1) (hnb : t.mem (firstNbrBase n twoM + c) = nb)
    (hnb_lt : nb < n) :
    let bit := if t.mem (qDegBase n twoM + nb) = 1 then 0 else 1
    memoryCost (rr1Step ((n, twoM), (c, rem))) t ≤ 4 ∧
    (Memory.spec 0).clientResult t (rr1Step ((n, twoM), (c, rem))) = (c + 1, rem + bit) ∧
    ((Memory.spec 0).clientState t (rr1Step ((n, twoM), (c, rem)))).mem =
      Function.update t.mem (keepClsBase n twoM + c) bit := by
  intro bit
  by_cases hd : t.mem (qDegBase n twoM + nb) = 1
  · have hbit : bit = 0 := ite_eq_left hd
    rw [hbit, add_zero]
    refine ⟨?_, ?_, ?_⟩
    · unfold rr1Step; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        hq1, ite_eq_right (by omega), ite_eq_left rfl,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        hnb, ite_eq_left hnb_lt,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        ite_eq_left hd, memoryCost_bind', memoryCost_write, memoryCost_pure]
    · unfold rr1Step; dsimp only
      rw [clientResult_bind_read, hq1, ite_eq_right (by omega), ite_eq_left rfl,
        clientResult_bind_read, hnb, ite_eq_left hnb_lt,
        clientResult_bind_read, ite_eq_left hd, clientResult_bind_write, clientResult_pure]
    · unfold rr1Step; dsimp only
      rw [clientState_bind_read, hq1, ite_eq_right (by omega), ite_eq_left rfl,
        clientState_bind_read, hnb, ite_eq_left hnb_lt,
        clientState_bind_read, ite_eq_left hd, clientState_bind_write, clientState_pure]
  · have hbit : bit = 1 := ite_eq_right hd
    rw [hbit]
    refine ⟨?_, ?_, ?_⟩
    · unfold rr1Step; dsimp only
      rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        hq1, ite_eq_right (by omega), ite_eq_left rfl,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        hnb, ite_eq_left hnb_lt,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
        ite_eq_right hd, memoryCost_bind', memoryCost_write, memoryCost_pure]
    · unfold rr1Step; dsimp only
      rw [clientResult_bind_read, hq1, ite_eq_right (by omega), ite_eq_left rfl,
        clientResult_bind_read, hnb, ite_eq_left hnb_lt,
        clientResult_bind_read, ite_eq_right hd, clientResult_bind_write, clientResult_pure]
    · unfold rr1Step; dsimp only
      rw [clientState_bind_read, hq1, ite_eq_right (by omega), ite_eq_left rfl,
        clientState_bind_read, hnb, ite_eq_left hnb_lt,
        clientState_bind_read, ite_eq_right hd, clientState_bind_write, clientState_pure]

/-- Execution and cost characterization of `rr1Step` when `qDeg[c] ≥ 2`. -/
theorem rr1Step_eval_ge_two {n twoM c rem : ℕ} {t : Memory.State}
    (hq0 : t.mem (qDegBase n twoM + c) ≠ 0) (hq1 : t.mem (qDegBase n twoM + c) ≠ 1) :
    memoryCost (rr1Step ((n, twoM), (c, rem))) t ≤ 4 ∧
    (Memory.spec 0).clientResult t (rr1Step ((n, twoM), (c, rem))) = (c + 1, rem + 1) ∧
    ((Memory.spec 0).clientState t (rr1Step ((n, twoM), (c, rem)))).mem =
      Function.update t.mem (keepClsBase n twoM + c) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold rr1Step; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      ite_eq_right hq0, ite_eq_right hq1, memoryCost_bind', memoryCost_write, memoryCost_pure]
    omega
  · unfold rr1Step; dsimp only
    rw [clientResult_bind_read, ite_eq_right hq0, ite_eq_right hq1,
      clientResult_bind_write, clientResult_pure]
  · unfold rr1Step; dsimp only
    rw [clientState_bind_read, ite_eq_right hq0, ite_eq_right hq1,
      clientState_bind_write, clientState_pure]

/-- `memoryCost` bound for a single `markKeepVtxStep`. -/
theorem memoryCost_markKeepVtxStep_le (d : ((ℕ × ℕ) × ℕ) × ℕ) (u : Memory.State) :
    memoryCost (markKeepVtxStep d) u ≤ 2 := by
  unfold markKeepVtxStep; dsimp only
  rw [memoryCost_bind', memoryCost_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
  · rw [memoryCost_pure]; omega

/-- State update of `markKeepVtxStep` when `perm[st + j] = v0 < n`. -/
theorem clientState_markKeepVtxStep_lt {n twoM st j v0 : ℕ} {u : Memory.State}
    (hp : u.mem (permBase n twoM + st + j) = v0) (hv : v0 < n) :
    ((Memory.spec 0).clientState u (markKeepVtxStep (((n, twoM), st), j))).mem =
      Function.update u.mem (keepVtxBase n twoM + v0) 1 := by
  unfold markKeepVtxStep; dsimp only
  rw [clientState_bind_read, hp, ite_eq_left hv, clientState_bind_write, clientState_pure]

/-- Execution and cost characterization of `rr2Step` when `keepCls[c] = 1` and `st ≤ en ≤ n`. -/
theorem rr2Step_eval_keep {n twoM kCap c st en : ℕ} {t : Memory.State}
    (hkc : t.mem (keepClsBase n twoM + c) = 1) (hst : t.mem (startBase n twoM + c) = st)
    (hen : t.mem (endBase n twoM + c) = en) (hbd : st ≤ en ∧ en ≤ n) :
    let lim := min (en - st) (kCap + 1)
    (Memory.spec 0).clientState t (rr2Step (((n, twoM), kCap), c)) =
      (Memory.spec 0).clientState t (iterate markKeepVtxStep ((n, twoM), st) lim 0) ∧
    memoryCost (rr2Step (((n, twoM), kCap), c)) t =
      3 + memoryCost (iterate markKeepVtxStep ((n, twoM), st) lim 0) t := by
  intro lim
  refine ⟨?_, ?_⟩
  · unfold rr2Step; dsimp only
    rw [clientState_bind_read, hkc, ite_eq_left rfl,
      clientState_bind_read, hst, clientState_bind_read, hen, ite_eq_left hbd]
    by_cases hkl : kCap + 1 < en - st
    · rw [ite_eq_left hkl, clientState_bind, clientState_pure,
        show lim = kCap + 1 by dsimp only [lim]; omega]
    · rw [ite_eq_right hkl, clientState_bind, clientState_pure,
        show lim = en - st by dsimp only [lim]; omega]
  · unfold rr2Step; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      hkc, ite_eq_left rfl,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hst,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hen,
      ite_eq_left hbd]
    by_cases hkl : kCap + 1 < en - st
    · rw [ite_eq_left hkl, memoryCost_bind', memoryCost_pure,
        show kCap + 1 = lim by dsimp only [lim]; omega]; omega
    · rw [ite_eq_right hkl, memoryCost_bind', memoryCost_pure,
        show en - st = lim by dsimp only [lim]; omega]; omega

/-- Execution and cost characterization of `rr2Step` when `keepCls[c] ≠ 1`. -/
theorem rr2Step_eval_drop {n twoM kCap c : ℕ} {t : Memory.State}
    (hkc : t.mem (keepClsBase n twoM + c) ≠ 1) :
    (Memory.spec 0).clientState t (rr2Step (((n, twoM), kCap), c)) = t ∧
    memoryCost (rr2Step (((n, twoM), kCap), c)) t = 1 := by
  refine ⟨?_, ?_⟩
  · unfold rr2Step; dsimp only; rw [clientState_bind_read, ite_eq_right hkc]; rfl
  · unfold rr2Step; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      ite_eq_right hkc, memoryCost_pure]

/-- Execution and cost characterization of `reduceProg` in the skip branch
(`n = 0 ∨ numCls > n`). -/
theorem reduceProg_skip_eval {n twoM kCap : ℕ} {s : Memory.State}
    (hskip : n = 0 ∨ (Memory.spec 0).clientResult s (partRefineProg (n, twoM)) > n) :
    let s0 := (Memory.spec 0).clientState s (partRefineProg (n, twoM))
    (Memory.spec 0).clientResult s (reduceProg ((n, twoM), kCap)) = (0, 0) ∧
    (Memory.spec 0).clientState s (reduceProg ((n, twoM), kCap)) = s0 ∧
    memoryCost (reduceProg ((n, twoM), kCap)) s = memoryCost (partRefineProg (n, twoM)) s := by
  intro s0
  refine ⟨?_, ?_, ?_⟩
  · unfold reduceProg; dsimp only
    rw [clientResult_bind]
    change (Memory.spec 0).clientResult s0 (if n = 0 ∨ _ > n then _ else _) = _
    rw [ite_eq_left hskip, clientResult_pure]
  · unfold reduceProg; dsimp only
    rw [clientState_bind]
    change (Memory.spec 0).clientState s0 (if n = 0 ∨ _ > n then _ else _) = _
    rw [ite_eq_left hskip, clientState_pure]
  · unfold reduceProg; dsimp only
    rw [memoryCost_bind']
    change memoryCost (partRefineProg (n, twoM)) s +
      memoryCost (if n = 0 ∨ _ > n then _ else _) s0 = _
    rw [ite_eq_left hskip, memoryCost_pure, add_zero]

/-- Execution and cost characterization of `reduceProg` in the active branch
(`¬(n = 0 ∨ numCls > n)`). -/
theorem reduceProg_run_eval {n twoM kCap : ℕ} {s : Memory.State}
    (hnot : ¬(n = 0 ∨ (Memory.spec 0).clientResult s (partRefineProg (n, twoM)) > n)) :
    let numCls := (Memory.spec 0).clientResult s (partRefineProg (n, twoM))
    let s0 := (Memory.spec 0).clientState s (partRefineProg (n, twoM))
    let s1 := (Memory.spec 0).clientState s0 (iterate qDegClassStep (n, twoM) numCls 0)
    let r1 := (Memory.spec 0).clientResult s1 (iterate rr1Step (n, twoM) numCls (0, 0))
    let s2 := (Memory.spec 0).clientState s1 (iterate rr1Step (n, twoM) numCls (0, 0))
    let s3 := (Memory.spec 0).clientState s2 (fillRange ((keepVtxBase n twoM, 0), n))
    let s4 := (Memory.spec 0).clientState s3 (iterate rr2Step ((n, twoM), kCap) numCls 0)
    (Memory.spec 0).clientResult s (reduceProg ((n, twoM), kCap)) = (numCls, r1.2) ∧
    (Memory.spec 0).clientState s (reduceProg ((n, twoM), kCap)) = s4 ∧
    memoryCost (reduceProg ((n, twoM), kCap)) s =
      memoryCost (partRefineProg (n, twoM)) s +
      memoryCost (iterate qDegClassStep (n, twoM) numCls 0) s0 +
      memoryCost (iterate rr1Step (n, twoM) numCls (0, 0)) s1 +
      memoryCost (fillRange ((keepVtxBase n twoM, 0), n)) s2 +
      memoryCost (iterate rr2Step ((n, twoM), kCap) numCls 0) s3 := by
  intro numCls s0 s1 r1 s2 s3 s4
  refine ⟨?_, ?_, ?_⟩
  · unfold reduceProg; dsimp only
    rw [clientResult_bind]
    change (Memory.spec 0).clientResult s0 (if n = 0 ∨ numCls > n then _ else _) = _
    rw [ite_eq_right hnot, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_bind, clientResult_pure]
  · unfold reduceProg; dsimp only
    rw [clientState_bind]
    change (Memory.spec 0).clientState s0 (if n = 0 ∨ numCls > n then _ else _) = _
    rw [ite_eq_right hnot, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_pure]
  · unfold reduceProg; dsimp only
    rw [memoryCost_bind']
    change memoryCost (partRefineProg (n, twoM)) s +
      memoryCost (if n = 0 ∨ numCls > n then _ else _) s0 = _
    rw [ite_eq_right hnot, memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_bind', memoryCost_pure]
    dsimp only [numCls, s0, s1, s2, s3]
    omega

end RealizationAndValidity

/-! ### Reduction Postcondition and Helper Lemmas -/

section Helpers

/-- Postcondition of `reduceProg` on a nonempty bipartite graph `G` with `kCap ≤ n₁ + n₂`:
`PartInv` holds unchanged, `keepCls` marks exactly the CISs surviving Reduction rule 1, `remCls`
counts them, and `keepVtx` marks the first `min(|I_c|, kCap + 1)` vertices of each surviving CIS. -/
structure ReduceInv {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (k kCap numCls remCls : ℕ) (s : Memory.State) : Prop where
  /-- Underlying exact CIS partition invariant. -/
  part : PartInv G k (n₁ + n₂) numCls s
  /-- `keepCls[c]` is `0` or `1` for every class `c < numCls`. -/
  keepCls_val : ∀ c < numCls,
    s.mem (keepClsBase (n₁ + n₂) (twoM G) + c) = 0 ∨
    s.mem (keepClsBase (n₁ + n₂) (twoM G) + c) = 1
  /-- A vertex's CIS survives Reduction rule 1 iff its class has `keepCls = 1`. -/
  keepCls_iff : ∀ v : Fin (n₁ + n₂),
    s.mem (keepClsBase (n₁ + n₂) (twoM G) + s.mem (clsBase (n₁ + n₂) (twoM G) + v.1)) = 1 ↔
      survivesRule1 G (toCIS G (toSum v))
  /-- `remCls` is the exact count of surviving CISs. -/
  remCls_eq : remCls = (Finset.univ.filter fun c : Fin numCls =>
    s.mem (keepClsBase (n₁ + n₂) (twoM G) + c.1) = 1).card
  /-- `keepVtx[v]` is `0` or `1` for every vertex `v < n₁ + n₂`. -/
  keepVtx_val : ∀ v < n₁ + n₂,
    s.mem (keepVtxBase (n₁ + n₂) (twoM G) + v) = 0 ∨
    s.mem (keepVtxBase (n₁ + n₂) (twoM G) + v) = 1
  /-- `keepVtx[v] = 1` iff `v` belongs to a surviving CIS and lies among its first
  `min(|I_c|, kCap + 1)` slots in `perm`. -/
  keepVtx_iff : ∀ v < n₁ + n₂,
    s.mem (keepVtxBase (n₁ + n₂) (twoM G) + v) = 1 ↔
      s.mem (keepClsBase (n₁ + n₂) (twoM G) + s.mem (clsBase (n₁ + n₂) (twoM G) + v)) = 1 ∧
      s.mem (posBase (n₁ + n₂) (twoM G) + v) <
        s.mem (startBase (n₁ + n₂) (twoM G) + s.mem (clsBase (n₁ + n₂) (twoM G) + v)) +
          min (s.mem (endBase (n₁ + n₂) (twoM G) + s.mem (clsBase (n₁ + n₂) (twoM G) + v)) -
            s.mem (startBase (n₁ + n₂) (twoM G) + s.mem (clsBase (n₁ + n₂) (twoM G) + v)))
            (kCap + 1)

/-- Transport `PartInv` across any memory update that preserves all addresses `< touchedBase`. -/
theorem partInv_of_agree {n₁ n₂ k x numCls : ℕ} {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)}
    [DecidableRel G.Adj] {s s' : Memory.State} (hp : PartInv G k x numCls s)
    (hagree : ∀ a < touchedBase (n₁ + n₂) (twoM G), s'.mem a = s.mem a) :
    PartInv G k x numCls s' := by
  have hlt : ∀ a < initFrontier (n₁ + n₂) (twoM G), s'.mem a = s.mem a := fun a ha =>
    hagree a (by simp only [touchedBase_offset] at ha ⊢; omega)
  have hperm : ∀ i < n₁ + n₂, s'.mem (permBase (n₁ + n₂) (twoM G) + i) =
      s.mem (permBase (n₁ + n₂) (twoM G) + i) := fun i hi =>
    hagree _ (by simp only [permBase_offset, touchedBase_offset]; omega)
  have hpos : ∀ v < n₁ + n₂, s'.mem (posBase (n₁ + n₂) (twoM G) + v) =
      s.mem (posBase (n₁ + n₂) (twoM G) + v) := fun v hv =>
    hagree _ (by simp only [posBase_offset, touchedBase_offset]; omega)
  have hcls : ∀ v < n₁ + n₂, s'.mem (clsBase (n₁ + n₂) (twoM G) + v) =
      s.mem (clsBase (n₁ + n₂) (twoM G) + v) := fun v hv =>
    hagree _ (by simp only [clsBase_offset, touchedBase_offset]; omega)
  have hst : ∀ c < numCls, s'.mem (startBase (n₁ + n₂) (twoM G) + c) =
      s.mem (startBase (n₁ + n₂) (twoM G) + c) := fun c hc =>
    hagree _ (by have := hp.numCls_le; simp only [startBase_offset, touchedBase_offset]; omega)
  have hen : ∀ c < numCls, s'.mem (endBase (n₁ + n₂) (twoM G) + c) =
      s.mem (endBase (n₁ + n₂) (twoM G) + c) := fun c hc =>
    hagree _ (by have := hp.numCls_le; simp only [endBase_offset, touchedBase_offset]; omega)
  have hsp : ∀ c < numCls, s'.mem (splitBase (n₁ + n₂) (twoM G) + c) =
      s.mem (splitBase (n₁ + n₂) (twoM G) + c) := fun c hc =>
    hagree _ (by have := hp.numCls_le; simp only [splitBase_offset, touchedBase_offset]; omega)
  exact
    { csr := csrLoaded_of_agree hp.csr hlt
      numCls_pos := hp.numCls_pos
      numCls_le := hp.numCls_le
      perm_lt := fun i hi => by rw [hperm i hi]; exact hp.perm_lt i hi
      pos_lt := fun v hv => by rw [hpos v hv]; exact hp.pos_lt v hv
      pos_perm := fun i hi => by rw [hperm i hi, hpos _ (hp.perm_lt i hi)]; exact hp.pos_perm i hi
      perm_pos := fun v hv => by rw [hpos v hv, hperm _ (hp.pos_lt v hv)]; exact hp.perm_pos v hv
      interval_bounds := fun c hc => by rw [hst c hc, hen c hc]; exact hp.interval_bounds c hc
      interval_sum := by
        refine (Finset.sum_congr rfl fun c _ => ?_).trans hp.interval_sum
        rw [hen c.1 c.2, hst c.1 c.2]
      split_eq_start := fun c hc => by rw [hsp c hc, hst c hc]; exact hp.split_eq_start c hc
      pos_mem_interval := fun v hv => by
        dsimp only
        rw [hcls v hv, hpos v hv]
        have hi := hp.pos_mem_interval v hv
        rw [hst _ hi.1, hen _ hi.1]
        exact hi
      cls_of_interval := fun c hc i hlo hhi => by
        rw [hst c hc] at hlo; rw [hen c hc] at hhi
        have hi_lt : i < n₁ + n₂ := lt_of_lt_of_le hhi (hp.interval_bounds c hc).2
        rw [hperm i hi_lt, hcls _ (hp.perm_lt i hi_lt)]
        exact hp.cls_of_interval c hc i hlo hhi
      refines := fun u v => by rw [hcls u.1 u.2, hcls v.1 v.2]; exact hp.refines u v }

/-- Canonical vertex representative `perm[start[c]]` of CIS class `c < numCls`. -/
@[expose] def repOfClass {n₁ n₂ k numCls : ℕ} {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)}
    [DecidableRel G.Adj] {s : Memory.State} (hp : PartInv G k (n₁ + n₂) numCls s)
    {c : ℕ} (hc : c < numCls) : Fin (n₁ + n₂) :=
  ⟨s.mem (permBase (n₁ + n₂) (twoM G) + s.mem (startBase (n₁ + n₂) (twoM G) + c)),
    hp.perm_lt _ (lt_of_lt_of_le (hp.interval_bounds c hc).1 (hp.interval_bounds c hc).2)⟩

/-- Index value of `repOfClass hp hc`. -/
theorem repOfClass_val {n₁ n₂ k numCls : ℕ} {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)}
    [DecidableRel G.Adj] {s : Memory.State} (hp : PartInv G k (n₁ + n₂) numCls s)
    {c : ℕ} (hc : c < numCls) :
    (repOfClass hp hc).1 =
      s.mem (permBase (n₁ + n₂) (twoM G) + s.mem (startBase (n₁ + n₂) (twoM G) + c)) := rfl

/-- `cls[repOfClass hp hc] = c`. -/
theorem cls_repOfClass {n₁ n₂ k numCls : ℕ} {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)}
    [DecidableRel G.Adj] {s : Memory.State} (hp : PartInv G k (n₁ + n₂) numCls s)
    {c : ℕ} (hc : c < numCls) :
    s.mem (clsBase (n₁ + n₂) (twoM G) + (repOfClass hp hc).1) = c :=
  hp.cls_of_interval c hc _ le_rfl (hp.interval_bounds c hc).1

/-- Distinct CIS classes have distinct canonical representatives. -/
theorem repOfClass_inj {n₁ n₂ k numCls : ℕ} {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)}
    [DecidableRel G.Adj] {s : Memory.State} (hp : PartInv G k (n₁ + n₂) numCls s)
    {c₁ c₂ : ℕ} (hc₁ : c₁ < numCls) (hc₂ : c₂ < numCls)
    (heq : repOfClass hp hc₁ = repOfClass hp hc₂) : c₁ = c₂ := by
  have h := congrArg (fun u : Fin (n₁ + n₂) => s.mem (clsBase (n₁ + n₂) (twoM G) + u.1)) heq
  rw [cls_repOfClass hp hc₁, cls_repOfClass hp hc₂] at h
  exact h

/-- `qDegScanStep` loop specification: read-only scan distinguishing `0`, `1` (with unique
neighbor class `fNbr`), and `≥ 2` distinct neighbor classes of `x` in `≤ 2 * deg(x)` queries. -/
theorem qDegScanLoop_spec {n₁ n₂ k numCls : ℕ} {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)}
    [DecidableRel G.Adj] {s : Memory.State} (hp : PartInv G k (n₁ + n₂) numCls s)
    (x : Fin (n₁ + n₂)) :
    let prog := iterate qDegScanStep ((n₁ + n₂, twoM G), csrOff G x.1) (adjList G x).length
      (0, (0, 0))
    let res := (Memory.spec 0).clientResult s prog
    memoryCost prog s ≤ 2 * (adjList G x).length ∧
    (Memory.spec 0).clientState s prog = s ∧
    res.2.1 ≤ 2 ∧
    res.2.2 < n₁ + n₂ ∧
    (res.2.1 = 0 ↔ ∀ u ∈ adjList G x, False) ∧
    (res.2.1 = 1 → res.2.2 < numCls ∧
      (∃ u ∈ adjList G x, s.mem (clsBase (n₁ + n₂) (twoM G) + u.1) = res.2.2) ∧
      (∀ u ∈ adjList G x, s.mem (clsBase (n₁ + n₂) (twoM G) + u.1) = res.2.2)) ∧
    (res.2.1 = 2 → ∃ u₁ ∈ adjList G x, ∃ u₂ ∈ adjList G x,
      s.mem (clsBase (n₁ + n₂) (twoM G) + u₁.1) ≠
        s.mem (clsBase (n₁ + n₂) (twoM G) + u₂.1)) := by
  intro prog res
  have hn_pos : 0 < n₁ + n₂ := lt_of_lt_of_le Nat.zero_lt_one (le_trans hp.numCls_pos hp.numCls_le)
  have hro : (Memory.spec 0).clientState s prog = s :=
    clientState_iterate_eq_of qDegScanStep _ (fun _ t => clientState_qDegScanStep _ t) _ _ s
  have hcost : memoryCost prog s ≤ 2 * (adjList G x).length := by
    refine memoryCost_iterate_le_of qDegScanStep 2 _ (fun st t => ?_) _ _ s
    unfold qDegScanStep; dsimp only
    rw [memoryCost_bind', memoryCost_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_read]; split_ifs <;> simp [memoryCost_pure]
    · simp [memoryCost_pure]
  have hinv := iterate_invariant_of qDegScanStep ((n₁ + n₂, twoM G), csrOff G x.1)
    (fun rem (st : ℕ × (ℕ × ℕ)) t => t = s ∧ st.1 + rem = (adjList G x).length ∧
      st.2.1 ≤ 2 ∧ st.2.2 < n₁ + n₂ ∧
      (st.2.1 = 0 ↔ st.1 = 0) ∧
      (st.2.1 = 1 → st.2.2 < numCls ∧
        (∃ j < st.1, ∃ hj : j < (adjList G x).length,
          s.mem (clsBase (n₁ + n₂) (twoM G) + ((adjList G x)[j]).1) = st.2.2) ∧
        (∀ j < st.1, ∀ hj : j < (adjList G x).length,
          s.mem (clsBase (n₁ + n₂) (twoM G) + ((adjList G x)[j]).1) = st.2.2)) ∧
      (st.2.1 = 2 → ∃ j₁ < st.1, ∃ hj₁ : j₁ < (adjList G x).length,
        ∃ j₂ < st.1, ∃ hj₂ : j₂ < (adjList G x).length,
          s.mem (clsBase (n₁ + n₂) (twoM G) + ((adjList G x)[j₁]).1) ≠
            s.mem (clsBase (n₁ + n₂) (twoM G) + ((adjList G x)[j₂]).1)))
    (fun rem ⟨j, degQ, fNbr⟩ t ⟨ht_eq, hsum, hdeg, hfn, h0, h1, h2⟩ => by
      subst t
      have hj_lt : j < (adjList G x).length := by omega
      set uFin := (adjList G x)[j]
      have hu_mem : s.mem (edgeBase (n₁ + n₂) + csrOff G x.1 + j) = uFin.1 :=
        hp.csr.2.2.2.2.2 x j hj_lt
      have hu_lt : uFin.1 < n₁ + n₂ := uFin.2
      set dCls := s.mem (clsBase (n₁ + n₂) (twoM G) + uFin.1)
      have hd_lt : dCls < numCls := (hp.pos_mem_interval uFin.1 hu_lt).1
      have hd_n : dCls < n₁ + n₂ := lt_of_lt_of_le hd_lt hp.numCls_le
      have hst_eq := clientState_qDegScanStep (((n₁ + n₂, twoM G), csrOff G x.1), (j, degQ, fNbr)) s
      rw [hst_eq]
      unfold qDegScanStep
      dsimp only
      rw [clientResult_bind_read, hu_mem, ite_eq_left hu_lt, clientResult_bind_read]
      by_cases hd0 : degQ = 0
      · rw [ite_eq_left ⟨hd0, hd_n⟩, clientResult_pure]
        dsimp only
        have hj0 : j = 0 := h0.mp hd0
        refine ⟨rfl, by omega, by omega, hd_n, by omega, fun _ =>
          ⟨hd_lt, ⟨j, Nat.lt_succ_self _, hj_lt, rfl⟩, fun j' hj' hj'_l => by
            have : j' = j := by omega
            subst this; rfl⟩,
          fun h => by omega⟩
      · rw [ite_eq_right (fun h => hd0 h.1)]
        by_cases hd1 : degQ = 1 ∧ dCls ≠ fNbr
        · rw [ite_eq_left hd1, clientResult_pure]
          dsimp only
          obtain ⟨_, ⟨j₁, hj₁, hj₁_l, hcls₁⟩, _⟩ := h1 hd1.1
          refine ⟨rfl, by omega, by omega, hfn, by omega, fun h => by omega, fun _ =>
            ⟨j₁, by omega, hj₁_l, j, Nat.lt_succ_self _, hj_lt, fun heq =>
              hd1.2 (heq.symm.trans hcls₁)⟩⟩
        · rw [ite_eq_right hd1, clientResult_pure]
          dsimp only
          refine ⟨rfl, by omega, hdeg, hfn, by omega, fun hdeg1 => ?_, fun hdeg2 => ?_⟩
          · obtain ⟨hf_lt, ⟨j₁, hj₁, hj₁_l, hcls₁⟩, hall⟩ := h1 hdeg1
            have hd_eq : dCls = fNbr := by by_contra hne; exact hd1 ⟨hdeg1, hne⟩
            refine ⟨hf_lt, ⟨j₁, by omega, hj₁_l, hcls₁⟩, fun j' hj' hj'_l => ?_⟩
            by_cases hjj : j' = j
            · subst hjj; exact hd_eq
            · exact hall j' (by omega) hj'_l
          · obtain ⟨j₁, hj₁, hj₁_l, j₂, hj₂, hj₂_l, hne⟩ := h2 hdeg2
            exact ⟨j₁, by omega, hj₁_l, j₂, by omega, hj₂_l, hne⟩)
    (n := (adjList G x).length) (a := (0, (0, 0))) (s := s)
    ⟨rfl, Nat.zero_add _, Nat.zero_le _, hn_pos, ⟨fun _ => rfl, fun _ => rfl⟩,
      fun h => by simp at h, fun h => by simp at h⟩
  obtain ⟨_, hlen_eq, hdeg, hfn, h0, h1, h2⟩ := hinv
  have hlen : res.1 = (adjList G x).length := by omega
  refine ⟨hcost, hro, hdeg, hfn, ?_, ?_, ?_⟩
  · rw [h0, hlen]
    constructor
    · intro hempty u hu
      have := List.length_pos_of_mem hu; omega
    · intro hall
      cases hL : adjList G x with
      | nil => rfl
      | cons a tl => exact absurd (by simp [hL]) (hall a)
  · intro hd1
    obtain ⟨hf_lt, ⟨j, hj, hj_l, hcls⟩, hall⟩ := h1 hd1
    refine ⟨hf_lt, ⟨(adjList G x)[j], List.getElem_mem hj_l, hcls⟩, fun u hu => ?_⟩
    obtain ⟨j', hj'_l, rfl⟩ := List.getElem_of_mem hu
    exact hall j' (by omega) hj'_l
  · intro hd2
    obtain ⟨j₁, _, hj₁_l, j₂, _, hj₂_l, hne⟩ := h2 hd2
    exact ⟨(adjList G x)[j₁], List.getElem_mem hj₁_l, (adjList G x)[j₂], List.getElem_mem hj₂_l,
      hne⟩

end Helpers

end Papers.arxiv_2505_05213
