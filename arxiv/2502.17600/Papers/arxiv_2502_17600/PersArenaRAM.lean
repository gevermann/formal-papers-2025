module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17600.PersArenaOps

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Real-RAM Serialization and Search for `PersArena` (`arXiv:2502.17600`, Section 4)

This module serializes the Sarnak–Tarjan node-copying persistent `(2, 5)`-B+-tree arena
(`PersArena`, 48 words per `PhysNode`) into static Real-RAM memory and verifies the structured
Real-RAM search program `persBTreeSearchCode` that answers historical predecessor queries in
`O(h + 1)` machine steps without modifying memory.

## Main definitions

- `encodePayload`, `encodePhysNode`: flat 11-word `NodePayload` and 48-word `PhysNode` encodings.
- `PayloadAt`, `ArenaAt`: predicates matching serialized payloads and arenas in RAM memory.
- `selectPayloadCode`: `O(1)`-step version-stamped payload selector (`readPayload`).
- `routePayloadCode`: `O(1)`-step internal-node routing (`payloadRouteIdx`).
- `persBTreeSearchCode`: `O(h + 1)`-step read-only Real-RAM persistent predecessor search.

## Main results

- `exec_persBTreeSearchCode`: exact correctness and `≤ 95 * h + 115` step bound matching
  `searchArena_spec`.
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Part 1: 48-word serialization of `PersArena` in Real-RAM memory -/

/-- Number of Real-RAM words per serialized `NodePayload`. -/
@[expose] def payloadWords : ℕ := 11

/-- Number of Real-RAM words per serialized `PhysNode` (`1 + 11 + 3 * (1 + 11) = 48`). -/
@[expose] def physNodeWords : ℕ := 48

/-- Flat 11-word encoding of a `NodePayload`. -/
@[expose] def encodePayload (pay : NodePayload) (o : ℕ) : realRAM.Value :=
  match o with
  | 0 => .inl (if pay.isLeaf then 1 else 0)
  | 1 => .inl (if pay.isLeaf then pay.val else pay.deg)
  | 2 => .inr (if pay.isLeaf then pay.key else pay.seps 0)
  | 3 => .inr (pay.seps 1)
  | 4 => .inr (pay.seps 2)
  | 5 => .inr (pay.seps 3)
  | 6 => .inl (if pay.isLeaf then pay.prevPhys else pay.ch 0)
  | 7 => .inl (if pay.isLeaf then (if pay.hasPrev then 1 else 0) else pay.ch 1)
  | 8 => .inl (pay.ch 2)
  | 9 => .inl (pay.ch 3)
  | 10 => .inl (pay.ch 4)
  | _ => rZero

/-- Flat 48-word encoding of a `PhysNode`:
- offset `0`: `modCount`
- offsets `1..11`: `base`
- offset `12`, `13..23`: `modVer 0`, `modPay 0`
- offset `24`, `25..35`: `modVer 1`, `modPay 1`
- offset `36`, `37..47`: `modVer 2`, `modPay 2`. -/
@[expose] def encodePhysNode (pn : PhysNode) (o : ℕ) : realRAM.Value :=
  if o = 0 then .inl pn.modCount
  else if o < 12 then encodePayload pn.base (o - 1)
  else if o = 12 then .inl (pn.modVer 0)
  else if o < 24 then encodePayload (pn.modPay 0) (o - 13)
  else if o = 24 then .inl (pn.modVer 1)
  else if o < 36 then encodePayload (pn.modPay 1) (o - 25)
  else if o = 36 then .inl (pn.modVer 2)
  else if o < 48 then encodePayload (pn.modPay 2) (o - 37)
  else rZero

/-- Memory region `[payAddr, payAddr + 11)` stores `pay`. -/
@[expose] def PayloadAt (mem : ℕ → realRAM.Value) (payAddr : ℕ) (pay : NodePayload) : Prop :=
  ∀ o < 11, mem (payAddr + o) = encodePayload pay o

/-- Memory region `[arenaBase, arenaBase + 48 * a.size)` stores `a`. -/
@[expose] def ArenaAt (mem : ℕ → realRAM.Value) (arenaBase : ℕ) (a : PersArena) : Prop :=
  ∀ p < a.size, ∀ o < 48, mem (arenaBase + 48 * p + o) = encodePhysNode (a.node p) o

/-- Offset within a 48-word `PhysNode` block of the active payload at version `ver`. -/
@[expose] def payOffset (pn : PhysNode) (ver : ℕ) : ℕ :=
  if 3 ≤ pn.modCount ∧ pn.modVer 2 ≤ ver then 37
  else if 2 ≤ pn.modCount ∧ pn.modVer 1 ≤ ver then 25
  else if 1 ≤ pn.modCount ∧ pn.modVer 0 ≤ ver then 13
  else 1

theorem payloadAt_of_arenaAt {mem : ℕ → realRAM.Value} {arenaBase : ℕ} {a : PersArena}
    {p ver : ℕ} (hA : ArenaAt mem arenaBase a) (hp : p < a.size) :
    PayloadAt mem (arenaBase + 48 * p + payOffset (a.node p) ver)
      ((a.node p).readPayload ver) := by
  intro o ho
  simp only [payOffset, PhysNode.readPayload_eq]
  split_ifs
  · have h := hA p hp (37 + o) (by omega)
    rw [show arenaBase + 48 * p + 37 + o = arenaBase + 48 * p + (37 + o) by omega, h]
    simp only [encodePhysNode]
    split_ifs <;> try omega
    simp
  · have h := hA p hp (25 + o) (by omega)
    rw [show arenaBase + 48 * p + 25 + o = arenaBase + 48 * p + (25 + o) by omega, h]
    simp only [encodePhysNode]
    split_ifs <;> try omega
    simp
  · have h := hA p hp (13 + o) (by omega)
    rw [show arenaBase + 48 * p + 13 + o = arenaBase + 48 * p + (13 + o) by omega, h]
    simp only [encodePhysNode]
    split_ifs <;> try omega
    simp
  · have h := hA p hp (1 + o) (by omega)
    rw [show arenaBase + 48 * p + 1 + o = arenaBase + 48 * p + (1 + o) by omega, h]
    simp only [encodePhysNode]
    split_ifs <;> try omega
    simp

/-- Helper: setting any register inside `S` preserves every register outside `S`. -/
theorem rdata_set_regs_of_not_mem {r : ℕ} {x : RData r} {S : List (Fin r)}
    {d reg : Fin r} {v : realRAM.Value} (hd : d ∈ S) (hreg : reg ∉ S) :
    (x.set d v).regs reg = x.regs reg :=
  rdata_set_regs_of_ne x (fun h : reg = d ↦ hreg (h ▸ hd)) v

/-! ### Part 2: `selectPayloadCode` (`readPayload` in `≤ 36` Real-RAM steps) -/

/-- Check one modification slot `(slotMin, verOff, payOff)` and update `rPay` if active. -/
def checkModSlotCode {r : ℕ} (slotMin verOff payOff : ℕ)
    (rVer rPay rNode rMc rTmp rC : Fin r) : RCode r :=
  .seq (rConstNat rC slotMin)
  (.branch (tNatLe rC rMc)
    (.seq (rConstNat rC verOff)
    (.seq (rNatAdd rTmp rNode rC)
    (.seq (rLoad rTmp rTmp)
    (.branch (tNatLe rTmp rVer)
      (.seq (rConstNat rC payOff)
            (rNatAdd rPay rNode rC))
      .skip))))
    .skip)

private theorem exec_checkModSlotCode {r : ℕ} (slotMin verOff payOff : ℕ)
    {rVer rPay rNode rMc rTmp rC : Fin r}
    (hDistinct : ([rVer, rPay, rNode, rMc, rTmp, rC] : List (Fin r)).Nodup)
    {x : RData r} {ver curPay nodeAddr mc slotVer : ℕ}
    (hVer : x.regs rVer = .inl ver)
    (hPay : x.regs rPay = .inl curPay)
    (hNode : x.regs rNode = .inl nodeAddr)
    (hMc : x.regs rMc = .inl mc)
    (hMem : x.mem (nodeAddr + verOff) = .inl slotVer) :
    ∃ y : RData r,
      RExecWithin r (checkModSlotCode slotMin verOff payOff rVer rPay rNode rMc rTmp rC) x y 10 ∧
      y.mem = x.mem ∧
      (∀ reg : Fin r, reg ∉ ([rPay, rTmp, rC] : List (Fin r)) → y.regs reg = x.regs reg) ∧
      y.regs rPay = .inl (if slotMin ≤ mc ∧ slotVer ≤ ver then nodeAddr + payOff else curPay) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hDistinct
  have hVerPay : rVer ≠ rPay := hDistinct.1.1
  have hVerTmp : rVer ≠ rTmp := hDistinct.1.2.2.2.1
  have hVerC : rVer ≠ rC := hDistinct.1.2.2.2.2
  have hPayNode : rPay ≠ rNode := hDistinct.2.1.1
  have hPayTmp : rPay ≠ rTmp := hDistinct.2.1.2.2.1
  have hPayC : rPay ≠ rC := hDistinct.2.1.2.2.2
  have hNodeTmp : rNode ≠ rTmp := hDistinct.2.2.1.2.1
  have hNodeC : rNode ≠ rC := hDistinct.2.2.1.2.2
  have hMcC : rMc ≠ rC := hDistinct.2.2.2.1.2
  have hTmpC : rTmp ≠ rC := hDistinct.2.2.2.2.1
  let s1 := x.set rC (.inl slotMin)
  have e1 : RExecWithin r (rConstNat rC slotMin) x s1 1 := exec_rConstNat rC slotMin x
  have hs1C : s1.regs rC = .inl slotMin := rdata_set_regs_self _ _ _
  have hs1Mc : s1.regs rMc = .inl mc := by rw [rdata_set_regs_of_ne _ hMcC, hMc]
  by_cases hmc : slotMin ≤ mc
  · have hH1 : (realRAMIS r).Holds (tNatLe rC rMc) s1 := (holds_tNatLe hs1C hs1Mc).mpr hmc
    let s2 := s1.set rC (.inl verOff)
    let s3 := s2.set rTmp (.inl (nodeAddr + verOff))
    let s4 := s3.set rTmp (.inl slotVer)
    have e2 : RExecWithin r (rConstNat rC verOff) s1 s2 1 := exec_rConstNat rC verOff s1
    have hs2Node : s2.regs rNode = .inl nodeAddr := by
      dsimp [s2, s1]
      rw [rdata_set_regs_of_ne _ hNodeC, rdata_set_regs_of_ne _ hNodeC, hNode]
    have e3 : RExecWithin r (rNatAdd rTmp rNode rC) s2 s3 1 :=
      exec_rNatAdd hs2Node (rdata_set_regs_self _ _ _)
    have e4 : RExecWithin r (rLoad rTmp rTmp) s3 s4 1 := by
      have hm : s3.mem (nodeAddr + verOff) = .inl slotVer := hMem
      simpa [s4, hm] using exec_rLoad (d := rTmp) (a := rTmp) (x := s3) (rdata_set_regs_self _ _ _)
    have hs4Tmp : s4.regs rTmp = .inl slotVer := rdata_set_regs_self _ _ _
    have hs4Ver : s4.regs rVer = .inl ver := by
      dsimp [s4, s3, s2, s1]
      rw [rdata_set_regs_of_ne _ hVerTmp, rdata_set_regs_of_ne _ hVerTmp,
        rdata_set_regs_of_ne _ hVerC, rdata_set_regs_of_ne _ hVerC, hVer]
    by_cases hsv : slotVer ≤ ver
    · have hH2 : (realRAMIS r).Holds (tNatLe rTmp rVer) s4 := (holds_tNatLe hs4Tmp hs4Ver).mpr hsv
      let s5 := s4.set rC (.inl payOff)
      let s6 := s5.set rPay (.inl (nodeAddr + payOff))
      have e5 : RExecWithin r (rConstNat rC payOff) s4 s5 1 := exec_rConstNat rC payOff s4
      have hs5Node : s5.regs rNode = .inl nodeAddr := by
        dsimp [s5, s4, s3]
        rw [rdata_set_regs_of_ne _ hNodeC, rdata_set_regs_of_ne _ hNodeTmp,
          rdata_set_regs_of_ne _ hNodeTmp, hs2Node]
      have e6 : RExecWithin r (rNatAdd rPay rNode rC) s5 s6 1 :=
        exec_rNatAdd hs5Node (rdata_set_regs_self _ _ _)
      have eInner := Cslib.Program.ExecWithin.branch_pos (neg := .skip) hH2 (e5.seq e6)
      have eOuter := Cslib.Program.ExecWithin.branch_pos (neg := .skip) hH1
        (e2.seq (e3.seq (e4.seq eInner)))
      refine ⟨s6, (e1.seq eOuter).mono (by omega), rfl, fun reg hreg ↦ ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
        dsimp [s6, s5, s4, s3, s2, s1]
        rw [rdata_set_regs_of_ne _ hreg.1, rdata_set_regs_of_ne _ hreg.2.2,
          rdata_set_regs_of_ne _ hreg.2.1, rdata_set_regs_of_ne _ hreg.2.1,
          rdata_set_regs_of_ne _ hreg.2.2, rdata_set_regs_of_ne _ hreg.2.2]
      · simp [s6, hmc, hsv]
    · have hH2 : ¬ (realRAMIS r).Holds (tNatLe rTmp rVer) s4 := by
        rw [holds_tNatLe hs4Tmp hs4Ver]; exact hsv
      have eInner := Cslib.Program.ExecWithin.branch_neg
        (pos := .seq (rConstNat rC payOff) (rNatAdd rPay rNode rC)) hH2
        (Cslib.Program.ExecWithin.skip (T := 0))
      have eOuter := Cslib.Program.ExecWithin.branch_pos (neg := .skip) hH1
        (e2.seq (e3.seq (e4.seq eInner)))
      refine ⟨s4, (e1.seq eOuter).mono (by omega), rfl, fun reg hreg ↦ ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
        dsimp [s4, s3, s2, s1]
        rw [rdata_set_regs_of_ne _ hreg.2.1, rdata_set_regs_of_ne _ hreg.2.1,
          rdata_set_regs_of_ne _ hreg.2.2, rdata_set_regs_of_ne _ hreg.2.2]
      · dsimp [s4, s3, s2, s1]
        rw [rdata_set_regs_of_ne _ hPayTmp, rdata_set_regs_of_ne _ hPayTmp,
          rdata_set_regs_of_ne _ hPayC, rdata_set_regs_of_ne _ hPayC, hPay]
        simp [hmc, hsv]
  · have hH1 : ¬ (realRAMIS r).Holds (tNatLe rC rMc) s1 := by
      rw [holds_tNatLe hs1C hs1Mc]; exact hmc
    refine ⟨s1, (e1.seq (Cslib.Program.ExecWithin.branch_neg hH1
      (Cslib.Program.ExecWithin.skip (T := 0)))).mono (by omega), rfl, fun reg hreg ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
      dsimp [s1]; rw [rdata_set_regs_of_ne _ hreg.2.2]
    · dsimp [s1]; rw [rdata_set_regs_of_ne _ hPayC, hPay]; simp [hmc]

/-- Select the active payload address `arenaBase + 48 * p + payOffset (a.node p) ver` into
`rPay`. -/
def selectPayloadCode {r : ℕ}
    (rArenaBase rP rVer rPay rNode rMc rTmp rC : Fin r) : RCode r :=
  .seq (rConstNat rC 48)
  (.seq (rNatMul rNode rC rP)
  (.seq (rNatAdd rNode rArenaBase rNode)
  (.seq (rLoad rMc rNode)
  (.seq (rConstNat rC 1)
  (.seq (rNatAdd rPay rNode rC)
  (.seq (checkModSlotCode 1 12 13 rVer rPay rNode rMc rTmp rC)
  (.seq (checkModSlotCode 2 24 25 rVer rPay rNode rMc rTmp rC)
        (checkModSlotCode 3 36 37 rVer rPay rNode rMc rTmp rC))))))))

theorem exec_selectPayloadCode {r : ℕ}
    {rArenaBase rP rVer rPay rNode rMc rTmp rC : Fin r}
    (hDistinct :
      ([rArenaBase, rP, rVer, rPay, rNode, rMc, rTmp, rC] : List (Fin r)).Nodup)
    {x : RData r} {arenaBase p ver : ℕ} {a : PersArena}
    (hBase : x.regs rArenaBase = .inl arenaBase)
    (hP : x.regs rP = .inl p)
    (hVer : x.regs rVer = .inl ver)
    (hA : ArenaAt x.mem arenaBase a)
    (hp : p < a.size) :
    ∃ y : RData r,
      RExecWithin r (selectPayloadCode rArenaBase rP rVer rPay rNode rMc rTmp rC) x y 36 ∧
      y.mem = x.mem ∧
      (∀ reg : Fin r, reg ∉ ([rPay, rNode, rMc, rTmp, rC] : List (Fin r)) →
        y.regs reg = x.regs reg) ∧
      y.regs rPay = .inl (arenaBase + 48 * p + payOffset (a.node p) ver) := by
  have hSub : ([rVer, rPay, rNode, rMc, rTmp, rC] : List (Fin r)).Nodup := hDistinct.tail.tail
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hDistinct
  have hBaseNode : rArenaBase ≠ rNode := hDistinct.1.2.2.2.1
  have hBaseC : rArenaBase ≠ rC := hDistinct.1.2.2.2.2.2.2
  have hPC : rP ≠ rC := hDistinct.2.1.2.2.2.2.2
  have hVerPay : rVer ≠ rPay := hDistinct.2.2.1.1
  have hVerNode : rVer ≠ rNode := hDistinct.2.2.1.2.1
  have hVerMc : rVer ≠ rMc := hDistinct.2.2.1.2.2.1
  have hVerC : rVer ≠ rC := hDistinct.2.2.1.2.2.2.2
  have hNodeMc : rNode ≠ rMc := hDistinct.2.2.2.2.1.1
  have hNodeC : rNode ≠ rC := hDistinct.2.2.2.2.1.2.2
  have hMcC : rMc ≠ rC := hDistinct.2.2.2.2.2.1.2
  set nodeAddr := arenaBase + 48 * p
  let s1 := x.set rC (.inl 48)
  let s2 := s1.set rNode (.inl (48 * p))
  let s3 := s2.set rNode (.inl nodeAddr)
  let s4 := s3.set rMc (.inl (a.node p).modCount)
  let s5 := s4.set rC (.inl 1)
  let s6 := s5.set rPay (.inl (nodeAddr + 1))
  have e1 : RExecWithin r (rConstNat rC 48) x s1 1 := exec_rConstNat rC 48 x
  have hs1P : s1.regs rP = .inl p := by rw [rdata_set_regs_of_ne _ hPC, hP]
  have e2 : RExecWithin r (rNatMul rNode rC rP) s1 s2 1 :=
    exec_rNatMul (rdata_set_regs_self _ _ _) hs1P
  have hs2Base : s2.regs rArenaBase = .inl arenaBase := by
    dsimp [s2, s1]
    rw [rdata_set_regs_of_ne _ hBaseNode, rdata_set_regs_of_ne _ hBaseC, hBase]
  have e3 : RExecWithin r (rNatAdd rNode rArenaBase rNode) s2 s3 1 :=
    exec_rNatAdd hs2Base (rdata_set_regs_self _ _ _)
  have e4 : RExecWithin r (rLoad rMc rNode) s3 s4 1 := by
    have hm : s3.mem nodeAddr = .inl (a.node p).modCount := by
      have h := hA p hp 0 (by omega)
      simpa [s3, s2, s1, nodeAddr, encodePhysNode] using h
    simpa [s4, hm] using exec_rLoad (d := rMc) (a := rNode) (x := s3) (rdata_set_regs_self _ _ _)
  have e5 : RExecWithin r (rConstNat rC 1) s4 s5 1 := exec_rConstNat rC 1 s4
  have hs5Node : s5.regs rNode = .inl nodeAddr := by
    dsimp [s5, s4]
    rw [rdata_set_regs_of_ne _ hNodeC, rdata_set_regs_of_ne _ hNodeMc, rdata_set_regs_self]
  have e6 : RExecWithin r (rNatAdd rPay rNode rC) s5 s6 1 :=
    exec_rNatAdd hs5Node (rdata_set_regs_self _ _ _)
  have hs6Ver : s6.regs rVer = .inl ver := by
    dsimp [s6, s5, s4, s3, s2, s1]
    rw [rdata_set_regs_of_ne _ hVerPay, rdata_set_regs_of_ne _ hVerC,
      rdata_set_regs_of_ne _ hVerMc, rdata_set_regs_of_ne _ hVerNode,
      rdata_set_regs_of_ne _ hVerNode, rdata_set_regs_of_ne _ hVerC, hVer]
  have hPayNode : rPay ≠ rNode := hDistinct.2.2.2.1.1
  have hPayMc : rPay ≠ rMc := hDistinct.2.2.2.1.2.1
  have hNodeTmp : rNode ≠ rTmp := hDistinct.2.2.2.2.1.2.1
  have hMcTmp : rMc ≠ rTmp := hDistinct.2.2.2.2.2.1.1
  have hVerTmp : rVer ≠ rTmp := hDistinct.2.2.1.2.2.2.1
  have hs6Node : s6.regs rNode = .inl nodeAddr := by
    dsimp [s6]; rw [rdata_set_regs_of_ne _ hPayNode.symm, hs5Node]
  have hs6Mc : s6.regs rMc = .inl (a.node p).modCount := by
    dsimp [s6, s5]
    rw [rdata_set_regs_of_ne _ hPayMc.symm, rdata_set_regs_of_ne _ hMcC, rdata_set_regs_self]
  have hm0 : x.mem (nodeAddr + 12) = .inl ((a.node p).modVer 0) := by
    simpa [nodeAddr, encodePhysNode] using hA p hp 12 (by omega)
  have hm1 : x.mem (nodeAddr + 24) = .inl ((a.node p).modVer 1) := by
    simpa [nodeAddr, encodePhysNode] using hA p hp 24 (by omega)
  have hm2 : x.mem (nodeAddr + 36) = .inl ((a.node p).modVer 2) := by
    simpa [nodeAddr, encodePhysNode] using hA p hp 36 (by omega)
  obtain ⟨y1, ey1, hy1_mem, hy1_fr, hy1_pay⟩ :=
    exec_checkModSlotCode 1 12 13 hSub hs6Ver (rdata_set_regs_self _ _ _) hs6Node hs6Mc hm0
  have hy1Ver : y1.regs rVer = .inl ver := by
    rw [hy1_fr rVer (by simp [hVerPay, hVerTmp, hVerC]), hs6Ver]
  have hy1Node : y1.regs rNode = .inl nodeAddr := by
    rw [hy1_fr rNode (by simp [hPayNode.symm, hNodeTmp, hNodeC]), hs6Node]
  have hy1Mc : y1.regs rMc = .inl (a.node p).modCount := by
    rw [hy1_fr rMc (by simp [hPayMc.symm, hMcTmp, hMcC]), hs6Mc]
  obtain ⟨y2, ey2, hy2_mem, hy2_fr, hy2_pay⟩ :=
    exec_checkModSlotCode 2 24 25 hSub hy1Ver hy1_pay hy1Node hy1Mc (by rw [hy1_mem]; exact hm1)
  have hy2Ver : y2.regs rVer = .inl ver := by
    rw [hy2_fr rVer (by simp [hVerPay, hVerTmp, hVerC]), hy1Ver]
  have hy2Node : y2.regs rNode = .inl nodeAddr := by
    rw [hy2_fr rNode (by simp [hPayNode.symm, hNodeTmp, hNodeC]), hy1Node]
  have hy2Mc : y2.regs rMc = .inl (a.node p).modCount := by
    rw [hy2_fr rMc (by simp [hPayMc.symm, hMcTmp, hMcC]), hy1Mc]
  obtain ⟨y3, ey3, hy3_mem, hy3_fr, hy3_pay⟩ :=
    exec_checkModSlotCode 3 36 37 hSub hy2Ver hy2_pay hy2Node hy2Mc
      (by rw [hy2_mem, hy1_mem]; exact hm2)
  refine ⟨y3,
    (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (ey1.seq (ey2.seq ey3)))))))).mono (by omega),
    by rw [hy3_mem, hy2_mem, hy1_mem]; rfl, fun reg hreg ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
    rw [hy3_fr reg (by simp [hreg]), hy2_fr reg (by simp [hreg]), hy1_fr reg (by simp [hreg])]
    dsimp [s6, s5, s4, s3, s2, s1]
    rw [rdata_set_regs_of_ne _ hreg.1, rdata_set_regs_of_ne _ hreg.2.2.2.2,
      rdata_set_regs_of_ne _ hreg.2.2.1, rdata_set_regs_of_ne _ hreg.2.1,
      rdata_set_regs_of_ne _ hreg.2.1, rdata_set_regs_of_ne _ hreg.2.2.2.2]
  · rw [hy3_pay]
    dsimp only [payOffset]
    split_ifs <;> rfl

/-! ### Part 3: `routePayloadCode` (`payloadRouteIdx` in `≤ 49` Real-RAM steps) -/

/-- Check one separator `(degMin, sepOff, idxVal)` and update `rIdx := idxVal` if active. -/
def checkSepCode {r : ℕ} (degMin sepOff idxVal : ℕ)
    (rB rPay rMc rTmp rC rIdx : Fin r) : RCode r :=
  .seq (rConstNat rC degMin)
  (.branch (tNatLe rC rMc)
    (.seq (rConstNat rC sepOff)
    (.seq (rNatAdd rTmp rPay rC)
    (.seq (rLoad rTmp rTmp)
    (.branch (tRealLt rB rTmp)
      (rConstNat rIdx idxVal)
      .skip))))
    .skip)

private theorem exec_checkSepCode {r : ℕ} (degMin sepOff idxVal : ℕ)
    {rB rPay rMc rTmp rC rIdx : Fin r}
    (hDistinct : ([rB, rPay, rMc, rTmp, rC, rIdx] : List (Fin r)).Nodup)
    {x : RData r} {b sep : ℝ} {payAddr deg curIdx : ℕ}
    (hB : x.regs rB = .inr b)
    (hPay : x.regs rPay = .inl payAddr)
    (hMc : x.regs rMc = .inl deg)
    (hIdx : x.regs rIdx = .inl curIdx)
    (hMem : x.mem (payAddr + sepOff) = .inr sep) :
    ∃ y : RData r,
      RExecWithin r (checkSepCode degMin sepOff idxVal rB rPay rMc rTmp rC rIdx) x y 10 ∧
      y.mem = x.mem ∧
      (∀ reg : Fin r, reg ∉ ([rTmp, rC, rIdx] : List (Fin r)) → y.regs reg = x.regs reg) ∧
      y.regs rIdx = .inl (if degMin ≤ deg ∧ b < sep then idxVal else curIdx) := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hDistinct
  have hBTmp : rB ≠ rTmp := hDistinct.1.2.2.1
  have hBC : rB ≠ rC := hDistinct.1.2.2.2.1
  have hPayTmp : rPay ≠ rTmp := hDistinct.2.1.2.1
  have hPayC : rPay ≠ rC := hDistinct.2.1.2.2.1
  have hMcC : rMc ≠ rC := hDistinct.2.2.1.2.1
  have hTmpIdx : rTmp ≠ rIdx := hDistinct.2.2.2.1.2
  have hCIdx : rC ≠ rIdx := hDistinct.2.2.2.2.1
  let s1 := x.set rC (.inl degMin)
  have e1 : RExecWithin r (rConstNat rC degMin) x s1 1 := exec_rConstNat rC degMin x
  have hs1C : s1.regs rC = .inl degMin := rdata_set_regs_self _ _ _
  have hs1Mc : s1.regs rMc = .inl deg := by rw [rdata_set_regs_of_ne _ hMcC, hMc]
  by_cases hdeg : degMin ≤ deg
  · have hH1 : (realRAMIS r).Holds (tNatLe rC rMc) s1 := (holds_tNatLe hs1C hs1Mc).mpr hdeg
    let s2 := s1.set rC (.inl sepOff)
    let s3 := s2.set rTmp (.inl (payAddr + sepOff))
    let s4 := s3.set rTmp (.inr sep)
    have e2 : RExecWithin r (rConstNat rC sepOff) s1 s2 1 := exec_rConstNat rC sepOff s1
    have hs2Pay : s2.regs rPay = .inl payAddr := by
      dsimp [s2, s1]
      rw [rdata_set_regs_of_ne _ hPayC, rdata_set_regs_of_ne _ hPayC, hPay]
    have e3 : RExecWithin r (rNatAdd rTmp rPay rC) s2 s3 1 :=
      exec_rNatAdd hs2Pay (rdata_set_regs_self _ _ _)
    have e4 : RExecWithin r (rLoad rTmp rTmp) s3 s4 1 := by
      have hm : s3.mem (payAddr + sepOff) = .inr sep := hMem
      simpa [s4, hm] using exec_rLoad (d := rTmp) (a := rTmp) (x := s3) (rdata_set_regs_self _ _ _)
    have hs4Tmp : s4.regs rTmp = .inr sep := rdata_set_regs_self _ _ _
    have hs4B : s4.regs rB = .inr b := by
      dsimp [s4, s3, s2, s1]
      rw [rdata_set_regs_of_ne _ hBTmp, rdata_set_regs_of_ne _ hBTmp,
        rdata_set_regs_of_ne _ hBC, rdata_set_regs_of_ne _ hBC, hB]
    by_cases hlt : b < sep
    · have hH2 : (realRAMIS r).Holds (tRealLt rB rTmp) s4 := (holds_tRealLt hs4B hs4Tmp).mpr hlt
      let s5 := s4.set rIdx (.inl idxVal)
      have e5 : RExecWithin r (rConstNat rIdx idxVal) s4 s5 1 := exec_rConstNat rIdx idxVal s4
      have eInner := Cslib.Program.ExecWithin.branch_pos (neg := .skip) hH2 e5
      have eOuter := Cslib.Program.ExecWithin.branch_pos (neg := .skip) hH1
        (e2.seq (e3.seq (e4.seq eInner)))
      refine ⟨s5, (e1.seq eOuter).mono (by omega), rfl, fun reg hreg ↦ ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
        dsimp [s5, s4, s3, s2, s1]
        rw [rdata_set_regs_of_ne _ hreg.2.2, rdata_set_regs_of_ne _ hreg.1,
          rdata_set_regs_of_ne _ hreg.1, rdata_set_regs_of_ne _ hreg.2.1,
          rdata_set_regs_of_ne _ hreg.2.1]
      · simp [s5, hdeg, hlt]
    · have hH2 : ¬ (realRAMIS r).Holds (tRealLt rB rTmp) s4 := by
        rw [holds_tRealLt hs4B hs4Tmp]; exact hlt
      have eInner := Cslib.Program.ExecWithin.branch_neg
        (pos := rConstNat rIdx idxVal) hH2 (Cslib.Program.ExecWithin.skip (T := 0))
      have eOuter := Cslib.Program.ExecWithin.branch_pos (neg := .skip) hH1
        (e2.seq (e3.seq (e4.seq eInner)))
      refine ⟨s4, (e1.seq eOuter).mono (by omega), rfl, fun reg hreg ↦ ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
        dsimp [s4, s3, s2, s1]
        rw [rdata_set_regs_of_ne _ hreg.1, rdata_set_regs_of_ne _ hreg.1,
          rdata_set_regs_of_ne _ hreg.2.1, rdata_set_regs_of_ne _ hreg.2.1]
      · dsimp [s4, s3, s2, s1]
        rw [rdata_set_regs_of_ne _ hTmpIdx.symm, rdata_set_regs_of_ne _ hTmpIdx.symm,
          rdata_set_regs_of_ne _ hCIdx.symm, rdata_set_regs_of_ne _ hCIdx.symm, hIdx]
        simp [hdeg, hlt]
  · have hH1 : ¬ (realRAMIS r).Holds (tNatLe rC rMc) s1 := by
      rw [holds_tNatLe hs1C hs1Mc]; exact hdeg
    refine ⟨s1, (e1.seq (Cslib.Program.ExecWithin.branch_neg hH1
      (Cslib.Program.ExecWithin.skip (T := 0)))).mono (by omega), rfl, fun reg hreg ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
      dsimp [s1]; rw [rdata_set_regs_of_ne _ hreg.2.1]
    · dsimp [s1]; rw [rdata_set_regs_of_ne _ hCIdx.symm, hIdx]; simp [hdeg]

/-- Route key `rB` inside an internal node payload at `rPay`, placing child physical address in
`rP`. -/
def routePayloadCode {r : ℕ}
    (rB rPay rP rMc rTmp rC rIdx : Fin r) : RCode r :=
  .seq (rConstNat rC 1)
  (.seq (rNatAdd rTmp rPay rC)
  (.seq (rLoad rMc rTmp)
  (.seq (rNatSub rIdx rMc rC)
  (.seq (checkSepCode 5 5 3 rB rPay rMc rTmp rC rIdx)
  (.seq (checkSepCode 4 4 2 rB rPay rMc rTmp rC rIdx)
  (.seq (checkSepCode 3 3 1 rB rPay rMc rTmp rC rIdx)
  (.seq (checkSepCode 2 2 0 rB rPay rMc rTmp rC rIdx)
  (.seq (rConstNat rC 6)
  (.seq (rNatAdd rTmp rPay rC)
  (.seq (rNatAdd rTmp rTmp rIdx)
        (rLoad rP rTmp)))))))))))

theorem exec_routePayloadCode {r : ℕ}
    {rB rPay rP rMc rTmp rC rIdx : Fin r}
    (hDistinct : ([rB, rPay, rP, rMc, rTmp, rC, rIdx] : List (Fin r)).Nodup)
    {x : RData r} {b : ℝ} {payAddr : ℕ} {pay : NodePayload}
    (hB : x.regs rB = .inr b)
    (hPay : x.regs rPay = .inl payAddr)
    (hMem : PayloadAt x.mem payAddr pay)
    (hInt : pay.isLeaf = false)
    (h2 : 2 ≤ pay.deg)
    (h5 : pay.deg ≤ 5) :
    ∃ y : RData r,
      RExecWithin r (routePayloadCode rB rPay rP rMc rTmp rC rIdx) x y 48 ∧
      y.mem = x.mem ∧
      (∀ reg : Fin r, reg ∉ ([rP, rMc, rTmp, rC, rIdx] : List (Fin r)) →
        y.regs reg = x.regs reg) ∧
      y.regs rP = .inl (pay.ch ⟨payloadRouteIdx pay b, by
        dsimp only [payloadRouteIdx]; split_ifs <;> omega⟩) := by
  classical
  have hSub : ([rB, rPay, rMc, rTmp, rC, rIdx] : List (Fin r)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hDistinct ⊢
    tauto
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hDistinct
  have hBMc : rB ≠ rMc := hDistinct.1.2.2.1
  have hBTmp : rB ≠ rTmp := hDistinct.1.2.2.2.1
  have hBC : rB ≠ rC := hDistinct.1.2.2.2.2.1
  have hBIdx : rB ≠ rIdx := hDistinct.1.2.2.2.2.2
  have hPayMc : rPay ≠ rMc := hDistinct.2.1.2.1
  have hPayTmp : rPay ≠ rTmp := hDistinct.2.1.2.2.1
  have hPayC : rPay ≠ rC := hDistinct.2.1.2.2.2.1
  have hPayIdx : rPay ≠ rIdx := hDistinct.2.1.2.2.2.2
  have hMcTmp : rMc ≠ rTmp := hDistinct.2.2.2.1.1
  have hMcC : rMc ≠ rC := hDistinct.2.2.2.1.2.1
  have hMcIdx : rMc ≠ rIdx := hDistinct.2.2.2.1.2.2
  have hTmpC : rTmp ≠ rC := hDistinct.2.2.2.2.1.1
  have hTmpIdx : rTmp ≠ rIdx := hDistinct.2.2.2.2.1.2
  have hCIdx : rC ≠ rIdx := hDistinct.2.2.2.2.2.1
  let s1 := x.set rC (.inl 1)
  let s2 := s1.set rTmp (.inl (payAddr + 1))
  let s3 := s2.set rMc (.inl pay.deg)
  let s4 := s3.set rIdx (.inl (pay.deg - 1))
  have e1 : RExecWithin r (rConstNat rC 1) x s1 1 := exec_rConstNat rC 1 x
  have hs1Pay : s1.regs rPay = .inl payAddr := by rw [rdata_set_regs_of_ne _ hPayC, hPay]
  have e2 : RExecWithin r (rNatAdd rTmp rPay rC) s1 s2 1 :=
    exec_rNatAdd hs1Pay (rdata_set_regs_self _ _ _)
  have e3 : RExecWithin r (rLoad rMc rTmp) s2 s3 1 := by
    have hm : s2.mem (payAddr + 1) = .inl pay.deg := by
      simpa [s2, s1, encodePayload, hInt] using hMem 1 (by omega)
    simpa [s3, hm] using exec_rLoad (d := rMc) (a := rTmp) (x := s2) (rdata_set_regs_self _ _ _)
  have hs3C : s3.regs rC = .inl 1 := by
    dsimp [s3, s2]
    rw [rdata_set_regs_of_ne _ hMcC.symm, rdata_set_regs_of_ne _ hTmpC.symm, rdata_set_regs_self]
  have e4 : RExecWithin r (rNatSub rIdx rMc rC) s3 s4 1 :=
    exec_rNatSub (rdata_set_regs_self _ _ _) hs3C
  have hs4B : s4.regs rB = .inr b := by
    dsimp [s4, s3, s2, s1]
    rw [rdata_set_regs_of_ne _ hBIdx, rdata_set_regs_of_ne _ hBMc, rdata_set_regs_of_ne _ hBTmp,
      rdata_set_regs_of_ne _ hBC, hB]
  have hs4Pay : s4.regs rPay = .inl payAddr := by
    dsimp [s4, s3, s2, s1]
    rw [rdata_set_regs_of_ne _ hPayIdx, rdata_set_regs_of_ne _ hPayMc,
      rdata_set_regs_of_ne _ hPayTmp, rdata_set_regs_of_ne _ hPayC, hPay]
  have hs4Mc : s4.regs rMc = .inl pay.deg := by
    dsimp [s4]; rw [rdata_set_regs_of_ne _ hMcIdx, rdata_set_regs_self]
  have hsep3 : x.mem (payAddr + 5) = .inr (pay.seps 3) := by
    simpa [encodePayload] using hMem 5 (by omega)
  have hsep2 : x.mem (payAddr + 4) = .inr (pay.seps 2) := by
    simpa [encodePayload] using hMem 4 (by omega)
  have hsep1 : x.mem (payAddr + 3) = .inr (pay.seps 1) := by
    simpa [encodePayload] using hMem 3 (by omega)
  have hsep0 : x.mem (payAddr + 2) = .inr (pay.seps 0) := by
    simpa [encodePayload, hInt] using hMem 2 (by omega)
  obtain ⟨y1, ey1, hy1_mem, hy1_fr, hy1_idx⟩ :=
    exec_checkSepCode 5 5 3 hSub hs4B hs4Pay hs4Mc (rdata_set_regs_self _ _ _) hsep3
  have hy1B : y1.regs rB = .inr b := by rw [hy1_fr rB (by simp [hBTmp, hBC, hBIdx]), hs4B]
  have hy1Pay : y1.regs rPay = .inl payAddr := by
    rw [hy1_fr rPay (by simp [hPayTmp, hPayC, hPayIdx]), hs4Pay]
  have hy1Mc : y1.regs rMc = .inl pay.deg := by
    rw [hy1_fr rMc (by simp [hMcTmp, hMcC, hMcIdx]), hs4Mc]
  obtain ⟨y2, ey2, hy2_mem, hy2_fr, hy2_idx⟩ :=
    exec_checkSepCode 4 4 2 hSub hy1B hy1Pay hy1Mc hy1_idx (by rw [hy1_mem]; exact hsep2)
  have hy2B : y2.regs rB = .inr b := by rw [hy2_fr rB (by simp [hBTmp, hBC, hBIdx]), hy1B]
  have hy2Pay : y2.regs rPay = .inl payAddr := by
    rw [hy2_fr rPay (by simp [hPayTmp, hPayC, hPayIdx]), hy1Pay]
  have hy2Mc : y2.regs rMc = .inl pay.deg := by
    rw [hy2_fr rMc (by simp [hMcTmp, hMcC, hMcIdx]), hy1Mc]
  obtain ⟨y3, ey3, hy3_mem, hy3_fr, hy3_idx⟩ :=
    exec_checkSepCode 3 3 1 hSub hy2B hy2Pay hy2Mc hy2_idx
      (by rw [hy2_mem, hy1_mem]; exact hsep1)
  have hy3B : y3.regs rB = .inr b := by rw [hy3_fr rB (by simp [hBTmp, hBC, hBIdx]), hy2B]
  have hy3Pay : y3.regs rPay = .inl payAddr := by
    rw [hy3_fr rPay (by simp [hPayTmp, hPayC, hPayIdx]), hy2Pay]
  have hy3Mc : y3.regs rMc = .inl pay.deg := by
    rw [hy3_fr rMc (by simp [hMcTmp, hMcC, hMcIdx]), hy2Mc]
  obtain ⟨y4, ey4, hy4_mem, hy4_fr, hy4_idx⟩ :=
    exec_checkSepCode 2 2 0 hSub hy3B hy3Pay hy3Mc hy3_idx
      (by rw [hy3_mem, hy2_mem, hy1_mem]; exact hsep0)
  have hj_eq : y4.regs rIdx = .inl (payloadRouteIdx pay b) := by
    by_cases h0 : 2 ≤ pay.deg ∧ b < pay.seps 0
    · rw [payloadRouteIdx_eq_zero h0.1 h0.2]; simpa [h0] using hy4_idx
    · by_cases h1 : 3 ≤ pay.deg ∧ b < pay.seps 1
      · rw [payloadRouteIdx_eq_one h1.1 (not_lt.mp fun hc ↦ h0 ⟨by omega, hc⟩) h1.2]
        simpa [h0, h1] using hy4_idx
      · by_cases h2 : 4 ≤ pay.deg ∧ b < pay.seps 2
        · rw [payloadRouteIdx_eq_two h2.1 (not_lt.mp fun hc ↦ h0 ⟨by omega, hc⟩)
            (not_lt.mp fun hc ↦ h1 ⟨by omega, hc⟩) h2.2]
          simpa [h0, h1, h2] using hy4_idx
        · by_cases h3 : 5 ≤ pay.deg ∧ b < pay.seps 3
          · rw [payloadRouteIdx_eq_three h3.1 (not_lt.mp fun hc ↦ h0 ⟨by omega, hc⟩)
              (not_lt.mp fun hc ↦ h1 ⟨by omega, hc⟩) (not_lt.mp fun hc ↦ h2 ⟨by omega, hc⟩) h3.2]
            simpa [h0, h1, h2, h3] using hy4_idx
          · rw [payloadRouteIdx_eq_last h0 h1 h2 h3]; simpa [h0, h1, h2, h3] using hy4_idx
  have hj_lt : payloadRouteIdx pay b < 5 := by
    have := payloadRouteIdx_lt_deg (pay := pay) (x := b) (by omega)
    omega
  have hy4Pay : y4.regs rPay = .inl payAddr := by
    rw [hy4_fr rPay (by simp [hPayTmp, hPayC, hPayIdx]), hy3Pay]
  have hy4_mem' : y4.mem = x.mem := by rw [hy4_mem, hy3_mem, hy2_mem, hy1_mem]; rfl
  let z1 := y4.set rC (.inl 6)
  let z2 := z1.set rTmp (.inl (payAddr + 6))
  let z3 := z2.set rTmp (.inl (payAddr + 6 + payloadRouteIdx pay b))
  let z4 := z3.set rP (.inl (pay.ch ⟨payloadRouteIdx pay b, hj_lt⟩))
  have ez1 : RExecWithin r (rConstNat rC 6) y4 z1 1 := exec_rConstNat rC 6 y4
  have hz1Pay : z1.regs rPay = .inl payAddr := by rw [rdata_set_regs_of_ne _ hPayC, hy4Pay]
  have ez2 : RExecWithin r (rNatAdd rTmp rPay rC) z1 z2 1 :=
    exec_rNatAdd hz1Pay (rdata_set_regs_self _ _ _)
  have hz2Idx : z2.regs rIdx = .inl (payloadRouteIdx pay b) := by
    dsimp [z2, z1]
    rw [rdata_set_regs_of_ne _ hTmpIdx.symm, rdata_set_regs_of_ne _ hCIdx.symm, hj_eq]
  have ez3 : RExecWithin r (rNatAdd rTmp rTmp rIdx) z2 z3 1 :=
    exec_rNatAdd (rdata_set_regs_self _ _ _) hz2Idx
  have ez4 : RExecWithin r (rLoad rP rTmp) z3 z4 1 := by
    have hm : z3.mem (payAddr + 6 + payloadRouteIdx pay b) =
        .inl (pay.ch ⟨payloadRouteIdx pay b, hj_lt⟩) := by
      have h := hMem (6 + payloadRouteIdx pay b) (by omega)
      rw [show z3.mem = x.mem from hy4_mem',
        show payAddr + 6 + payloadRouteIdx pay b = payAddr + (6 + payloadRouteIdx pay b) by omega,
        h]
      generalize payloadRouteIdx pay b = j at hj_lt ⊢
      have hj5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hj5 with rfl | rfl | rfl | rfl | rfl
      · simp [encodePayload, hInt]
      · simp [encodePayload, hInt]
      · simp [encodePayload]
      · simp [encodePayload]
      · simp [encodePayload]
    simpa [z4, hm] using exec_rLoad (d := rP) (a := rTmp) (x := z3) (rdata_set_regs_self _ _ _)
  refine ⟨z4,
    (e1.seq (e2.seq (e3.seq (e4.seq (ey1.seq (ey2.seq (ey3.seq (ey4.seq
      (ez1.seq (ez2.seq (ez3.seq ez4))))))))))).mono (by omega),
    hy4_mem', fun reg hreg ↦ ?_, rdata_set_regs_self _ _ _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
  dsimp [z4, z3, z2, z1]
  rw [rdata_set_regs_of_ne _ hreg.1, rdata_set_regs_of_ne _ hreg.2.2.1,
    rdata_set_regs_of_ne _ hreg.2.2.1, rdata_set_regs_of_ne _ hreg.2.2.2.1,
    hy4_fr reg (by simp [hreg]), hy3_fr reg (by simp [hreg]),
    hy2_fr reg (by simp [hreg]), hy1_fr reg (by simp [hreg])]
  dsimp [s4, s3, s2, s1]
  rw [rdata_set_regs_of_ne _ hreg.2.2.2.2, rdata_set_regs_of_ne _ hreg.2.1,
    rdata_set_regs_of_ne _ hreg.2.2.1, rdata_set_regs_of_ne _ hreg.2.2.2.1]

/-! ### Part 4: Full persistent B+-tree search program (`persBTreeSearchCode`) -/

/-- Read-only Real-RAM predecessor search on a serialized `PersArena`.
Inputs: `rArenaBase = inl arenaBase`, `rVer = inl ver`, `rB = inr b`, `rP = inl rootP`.
Outputs: `rFound = inl (0 | 1)`, `rAns = inl val` (exact match with `searchArena`). -/
def persBTreeSearchCode {r : ℕ}
    (rArenaBase rVer rB rP rFound rAns rPay rNode rMc rTmp rC rIdx : Fin r) : RCode r :=
  .seq (rConstNat rFound 0)
  (.seq (rConstNat rAns 0)
  (.seq (selectPayloadCode rArenaBase rP rVer rPay rNode rMc rTmp rC)
  (.seq (rLoad rMc rPay)
  (.seq (rConstNat rC 0)
  (.seq (.loop (tNatEq rMc rC)
    (.seq (routePayloadCode rB rPay rP rMc rTmp rC rIdx)
    (.seq (selectPayloadCode rArenaBase rP rVer rPay rNode rMc rTmp rC)
    (.seq (rLoad rMc rPay)
          (rConstNat rC 0)))))
  (.seq (rConstNat rC 2)
  (.seq (rNatAdd rTmp rPay rC)
  (.seq (rLoad rTmp rTmp)
  (.branch (tRealLe rTmp rB)
    (.seq (rConstNat rFound 1)
    (.seq (rConstNat rC 1)
    (.seq (rNatAdd rNode rPay rC)
          (rLoad rAns rNode))))
    (.seq (rConstNat rC 7)
    (.seq (rNatAdd rTmp rPay rC)
    (.seq (rLoad rTmp rTmp)
    (.seq (rConstNat rC 1)
    (.branch (tNatEq rTmp rC)
      (.seq (rConstNat rC 6)
      (.seq (rNatAdd rTmp rPay rC)
      (.seq (rLoad rP rTmp)
      (.seq (selectPayloadCode rArenaBase rP rVer rPay rNode rMc rTmp rC)
      (.seq (rConstNat rFound 1)
      (.seq (rConstNat rC 1)
      (.seq (rNatAdd rNode rPay rC)
            (rLoad rAns rNode))))))))
      .skip))))))))))))))

/-- One internal-node routing step in `aFinal` at version `ver` for key `b`. -/
private noncomputable def stepArena (aFinal : PersArena) (ver : ℕ) (b : ℝ) (p : ℕ) : ℕ :=
  let pay := (aFinal.node p).readPayload ver
  let j := payloadRouteIdx pay b
  if h : j < 5 then pay.ch ⟨j, h⟩ else 0

/-- Exact number of internal steps from `p` to the first leaf along `stepArena`. -/
private noncomputable def physDepth (aFinal : PersArena) (ver : ℕ) (b : ℝ) (p : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, ((aFinal.node ((stepArena aFinal ver b)^[k] p)).readPayload ver).isLeaf = true
    then Nat.find h else 0

private theorem physDepth_spec_aux {aSnap aFinal : PersArena} {phys : ℕ → Option ℕ}
    {ver : ℕ} {b : ℝ} {sub : BTree} {rem : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ} {currP : ℕ}
    (hwf : sub.WF rem lo hi)
    (hsync : TreeSyncedAt aSnap phys ver sub)
    (hagree : ∀ p < aSnap.size, (aFinal.node p).readPayload ver = (aSnap.node p).readPayload ver)
    (hroot : phys sub.rootId = some currP)
    (hcur_lt : currP < aSnap.size)
    (hleaf_phys : ∀ lid k v, (lid, k, v) ∈ sub.leaves → ∃ p, phys lid = some p ∧ p < aSnap.size)
    (hleaf_pay : ∀ lid k v, (lid, k, v) ∈ sub.leaves → ∀ p, phys lid = some p →
      ((aSnap.node p).readPayload ver).isLeaf = true) :
    ((aFinal.node ((stepArena aFinal ver b)^[rem] currP)).readPayload ver).isLeaf = true ∧
    ∀ k < rem,
      ((aFinal.node ((stepArena aFinal ver b)^[k] currP)).readPayload ver).isLeaf = false := by
  classical
  induction rem generalizing sub lo hi currP with
  | zero =>
    cases sub with
    | node _ _ _ => exact hwf.elim
    | leaf lid k v =>
      refine ⟨?_, fun _ hk ↦ by omega⟩
      simp only [Function.iterate_zero, id_eq]
      rw [hagree currP hcur_lt]
      exact hleaf_pay lid k v (by simp) currP hroot
  | succ rem' ih =>
    cases sub with
    | leaf _ _ _ => exact hwf.elim
    | node nid seps cs =>
      rcases hwf with ⟨h2, h5, hlen, hcs⟩
      rw [treeSyncedAt_node_iff] at hsync
      rcases hsync with ⟨⟨p, hp, hplt, hpay⟩, hcs_sync⟩
      have hEq : currP = p := Option.some.inj (hroot.symm.trans hp)
      subst hEq
      have hread : (aFinal.node currP).readPayload ver =
          NodePayload.mkInternal seps (cs.map fun c ↦ (phys c.rootId).getD 0) :=
        (hagree currP hplt).trans hpay
      have hnotleaf : ((aFinal.node currP).readPayload ver).isLeaf = false := by
        rw [hread]; rfl
      set j := payloadRouteIdx ((aFinal.node currP).readPayload ver) b
      have hj_lt_cs : j < cs.length := by
        have hlt := payloadRouteIdx_lt_deg (pay := (aFinal.node currP).readPayload ver) (x := b)
          (by rw [hread]; simpa using h2)
        simpa [j, hread] using hlt
      have hj5 : j < 5 := by omega
      have hch_root : ∃ pC, phys (cs[j]'hj_lt_cs).rootId = some pC ∧ pC < aSnap.size := by
        cases hcj : cs[j]'hj_lt_cs with
        | leaf lid k v =>
          exact hleaf_phys lid k v (by
            simp only [BTree.leaves_node, List.mem_flatMap]
            exact ⟨cs[j]'hj_lt_cs, List.getElem_mem hj_lt_cs, by simp [hcj]⟩)
        | node cid _ _ =>
          have hsc := hcs_sync (cs[j]'hj_lt_cs) (List.getElem_mem hj_lt_cs)
          rw [hcj, treeSyncedAt_node_iff] at hsc
          rcases hsc.1 with ⟨pC, hpC, hpC_lt, _⟩
          exact ⟨pC, hpC, hpC_lt⟩
      rcases hch_root with ⟨pC, hpC, hpC_lt⟩
      have hstep_eq : stepArena aFinal ver b currP = pC := by
        dsimp only [stepArena]
        change (if h : j < 5 then ((aFinal.node currP).readPayload ver).ch ⟨j, h⟩ else 0) = pC
        rw [dite_eq_left hj5, hread]
        simp only [NodePayload.mkInternal_ch, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem hj_lt_cs, Option.map_some, hpC,
          Option.getD_some]
      have hih := ih (hcs j hj_lt_cs) (hcs_sync _ (List.getElem_mem hj_lt_cs)) hpC hpC_lt
        (fun lid k v hm ↦ hleaf_phys lid k v (by
          simp only [BTree.leaves_node, List.mem_flatMap]
          exact ⟨cs[j]'hj_lt_cs, List.getElem_mem hj_lt_cs, hm⟩))
        (fun lid k v hm ↦ hleaf_pay lid k v (by
          simp only [BTree.leaves_node, List.mem_flatMap]
          exact ⟨cs[j]'hj_lt_cs, List.getElem_mem hj_lt_cs, hm⟩))
      refine ⟨by rw [Function.iterate_succ_apply, hstep_eq]; exact hih.1, fun k hk ↦ ?_⟩
      cases k with
      | zero => simpa using hnotleaf
      | succ k' => rw [Function.iterate_succ_apply, hstep_eq]; exact hih.2 k' (by omega)

private theorem physDepth_of_subtree {aSnap aFinal : PersArena} {phys : ℕ → Option ℕ}
    {ver : ℕ} {b : ℝ} {sub : BTree} {rem : ℕ} {lo : WithBot ℝ} {hi : WithTop ℝ} {currP : ℕ}
    (hwf : sub.WF rem lo hi)
    (hsync : TreeSyncedAt aSnap phys ver sub)
    (hagree : ∀ p < aSnap.size, (aFinal.node p).readPayload ver = (aSnap.node p).readPayload ver)
    (hroot : phys sub.rootId = some currP)
    (hcur_lt : currP < aSnap.size)
    (hleaf_phys : ∀ lid k v, (lid, k, v) ∈ sub.leaves → ∃ p, phys lid = some p ∧ p < aSnap.size)
    (hleaf_pay : ∀ lid k v, (lid, k, v) ∈ sub.leaves → ∀ p, phys lid = some p →
      ((aSnap.node p).readPayload ver).isLeaf = true) :
    physDepth aFinal ver b currP = rem := by
  classical
  have ⟨htrue, hfalse⟩ :=
    physDepth_spec_aux (b := b) hwf hsync hagree hroot hcur_lt hleaf_phys hleaf_pay
  have hex : ∃ k,
      ((aFinal.node ((stepArena aFinal ver b)^[k] currP)).readPayload ver).isLeaf = true :=
    ⟨rem, htrue⟩
  simp only [physDepth, dite_eq_left hex]
  apply le_antisymm
  · exact Nat.find_min' hex htrue
  · by_contra hlt
    have hf := hfalse (Nat.find hex) (by omega)
    have ht := Nat.find_spec hex
    rw [hf] at ht; cases ht

private theorem vec12_inj_of_nodup {α : Type*}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : α}
    (h : [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11].Nodup) :
    Function.Injective
      (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] : Fin 12 → α) := by
  intro i j hij
  have hinj := List.nodup_iff_injective_getElem.mp h
  have hget : ∀ k : Fin 12,
      ([a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11])[k.val]'(by simp) =
      (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] : Fin 12 → α) k := by
    intro k; fin_cases k <;> rfl
  have h1 := hinj (a₁ := ⟨i.val, by simp⟩) (a₂ := ⟨j.val, by simp⟩)
    (by dsimp only; rw [hget i, hget j]; exact hij)
  exact Fin.ext (congrArg Fin.val h1)

private theorem leavesSyncedAt_getElem_ram {a : PersArena} {phys : ℕ → Option ℕ} {ver : ℕ}
    {L : List (ℕ × ℝ × ℕ)} {prev? : Option ℕ} (hs : LeavesSyncedAt a phys ver L prev?)
    (idx : ℕ) (hidx : idx < L.length) :
    ∃ p, phys (L[idx]'hidx).1 = some p ∧ p < a.size ∧
      (a.node p).readPayload ver =
        NodePayload.mkLeaf (L[idx]'hidx).2.1 (L[idx]'hidx).2.2
          (match idx with
           | 0 => prev?
           | idx' + 1 => phys (L[idx']'(by omega)).1) := by
  induction L generalizing prev? idx with
  | nil => simp at hidx
  | cons hd tl ih =>
    rcases hd with ⟨hid, hk, hv⟩
    rcases hs with ⟨p0, hp0, hp0_lt, hpay0, htl⟩
    cases idx with
    | zero => exact ⟨p0, hp0, hp0_lt, hpay0⟩
    | succ idx' =>
      rcases ih htl idx' (by simp at hidx; omega) with ⟨p, hp, hp_lt, hpay⟩
      refine ⟨p, hp, hp_lt, ?_⟩
      cases idx' with
      | zero => simpa [hp0] using hpay
      | succ idx'' => exact hpay

/-- **Exact Real-RAM execution theorem for `persBTreeSearchCode`**:
Given a well-formed snapshot `(aSnap, phys, ver, t)` of height `h` serialized in `aFinal` at
`arenaBase` (with `aFinal` agreeing on `ver`), `persBTreeSearchCode` runs in at most
`95 * h + 115` read-only Real-RAM steps, preserves memory and all non-scratch registers, and
computes the exact predecessor result matching `searchArena aFinal rootP ver b (h + 1)`. -/
theorem exec_persBTreeSearchCode {r : ℕ}
    {rArenaBase rVer rB rP rFound rAns rPay rNode rMc rTmp rC rIdx : Fin r}
    (hDistinct :
      ([rArenaBase, rVer, rB, rP, rFound, rAns, rPay, rNode, rMc, rTmp, rC, rIdx] :
        List (Fin r)).Nodup)
    {x : RData r} {arenaBase ver rootP h : ℕ} {b : ℝ}
    {aSnap aFinal : PersArena} {phys : ℕ → Option ℕ} {t : BTree}
    (hBase : x.regs rArenaBase = .inl arenaBase)
    (hVer : x.regs rVer = .inl ver)
    (hB : x.regs rB = .inr b)
    (hP : x.regs rP = .inl rootP)
    (hA : ArenaAt x.mem arenaBase aFinal)
    (hsz : aSnap.size ≤ aFinal.size)
    (hwf : t.WF h ⊥ ⊤)
    (hsync : SnapshotMatches aSnap phys ver t)
    (hagree : ∀ p < aSnap.size, (aFinal.node p).readPayload ver = (aSnap.node p).readPayload ver)
    (hroot : phys t.rootId = some rootP)
    (hroot_lt : rootP < aSnap.size) :
    ∃ y : RData r,
      RExecWithin r
        (persBTreeSearchCode rArenaBase rVer rB rP rFound rAns rPay rNode rMc rTmp rC rIdx)
        x y (95 * h + 115) ∧
      y.mem = x.mem ∧
      (∀ reg : Fin r,
        reg ∉ ([rP, rFound, rAns, rPay, rNode, rMc, rTmp, rC, rIdx] : List (Fin r)) →
        y.regs reg = x.regs reg) ∧
      (match searchArena aFinal rootP ver b (h + 1) with
       | none => y.regs rFound = .inl 0
       | some (_, v) => y.regs rFound = .inl 1 ∧ y.regs rAns = .inl v) := by
  classical
  have hf := vec12_inj_of_nodup hDistinct
  have hSelSub : ([rArenaBase, rP, rVer, rPay, rNode, rMc, rTmp, rC] : List (Fin r)).Nodup :=
    List.Nodup.map hf (l := ([0, 3, 1, 6, 7, 8, 9, 10] : List (Fin 12))) (by decide)
  have hRouteSub : ([rB, rPay, rP, rMc, rTmp, rC, rIdx] : List (Fin r)).Nodup :=
    List.Nodup.map hf (l := ([2, 6, 3, 8, 9, 10, 11] : List (Fin 12))) (by decide)
  have hBaseNotS : rArenaBase ∉ ([rP, rFound, rAns, rPay, rNode, rMc, rTmp, rC, rIdx] :
      List (Fin r)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hf.ne (by decide : (0 : Fin 12) ≠ 3), hf.ne (by decide : (0 : Fin 12) ≠ 4),
      hf.ne (by decide : (0 : Fin 12) ≠ 5), hf.ne (by decide : (0 : Fin 12) ≠ 6),
      hf.ne (by decide : (0 : Fin 12) ≠ 7), hf.ne (by decide : (0 : Fin 12) ≠ 8),
      hf.ne (by decide : (0 : Fin 12) ≠ 9), hf.ne (by decide : (0 : Fin 12) ≠ 10),
      hf.ne (by decide : (0 : Fin 12) ≠ 11)⟩
  have hVerNotS : rVer ∉ ([rP, rFound, rAns, rPay, rNode, rMc, rTmp, rC, rIdx] :
      List (Fin r)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hf.ne (by decide : (1 : Fin 12) ≠ 3), hf.ne (by decide : (1 : Fin 12) ≠ 4),
      hf.ne (by decide : (1 : Fin 12) ≠ 5), hf.ne (by decide : (1 : Fin 12) ≠ 6),
      hf.ne (by decide : (1 : Fin 12) ≠ 7), hf.ne (by decide : (1 : Fin 12) ≠ 8),
      hf.ne (by decide : (1 : Fin 12) ≠ 9), hf.ne (by decide : (1 : Fin 12) ≠ 10),
      hf.ne (by decide : (1 : Fin 12) ≠ 11)⟩
  have hBNotS : rB ∉ ([rP, rFound, rAns, rPay, rNode, rMc, rTmp, rC, rIdx] :
      List (Fin r)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hf.ne (by decide : (2 : Fin 12) ≠ 3), hf.ne (by decide : (2 : Fin 12) ≠ 4),
      hf.ne (by decide : (2 : Fin 12) ≠ 5), hf.ne (by decide : (2 : Fin 12) ≠ 6),
      hf.ne (by decide : (2 : Fin 12) ≠ 7), hf.ne (by decide : (2 : Fin 12) ≠ 8),
      hf.ne (by decide : (2 : Fin 12) ≠ 9), hf.ne (by decide : (2 : Fin 12) ≠ 10),
      hf.ne (by decide : (2 : Fin 12) ≠ 11)⟩
  have hnot_sel : ∀ {reg : Fin r},
      reg ∉ ([rP, rFound, rAns, rPay, rNode, rMc, rTmp, rC, rIdx] : List (Fin r)) →
      reg ∉ ([rPay, rNode, rMc, rTmp, rC] : List (Fin r)) := fun hnot hm ↦ hnot (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp)
  have hnot_route : ∀ {reg : Fin r},
      reg ∉ ([rP, rFound, rAns, rPay, rNode, rMc, rTmp, rC, rIdx] : List (Fin r)) →
      reg ∉ ([rP, rMc, rTmp, rC, rIdx] : List (Fin r)) := fun hnot hm ↦ hnot (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp)
  have hleaf_sync := leavesSyncedAt_getElem_ram hsync.1
  have hleaf_phys :
      ∀ lid k v, (lid, k, v) ∈ t.leaves → ∃ p, phys lid = some p ∧ p < aSnap.size := by
    intro lid k v hm
    rcases List.getElem_of_mem hm with ⟨idx, hidx, hEq⟩
    rcases hleaf_sync idx hidx with ⟨p, hp, hplt, _⟩
    rw [hEq] at hp; exact ⟨p, hp, hplt⟩
  have hleaf_pay : ∀ lid k v, (lid, k, v) ∈ t.leaves → ∀ p, phys lid = some p →
      ((aSnap.node p).readPayload ver).isLeaf = true := by
    intro lid k v hm p hp
    rcases List.getElem_of_mem hm with ⟨idx, hidx, hEq⟩
    rcases hleaf_sync idx hidx with ⟨p', hp', _, hpay'⟩
    rw [hEq] at hp'
    have hEqp : p = p' := Option.some.inj (hp.symm.trans hp')
    subst hEqp; rw [hpay']; rfl
  have hPNotSel : rP ∉ ([rPay, rNode, rMc, rTmp, rC] : List (Fin r)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hf.ne (by decide : (3 : Fin 12) ≠ 6), hf.ne (by decide : (3 : Fin 12) ≠ 7),
      hf.ne (by decide : (3 : Fin 12) ≠ 8), hf.ne (by decide : (3 : Fin 12) ≠ 9),
      hf.ne (by decide : (3 : Fin 12) ≠ 10)⟩
  have hFndNotSel : rFound ∉ ([rPay, rNode, rMc, rTmp, rC] : List (Fin r)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hf.ne (by decide : (4 : Fin 12) ≠ 6), hf.ne (by decide : (4 : Fin 12) ≠ 7),
      hf.ne (by decide : (4 : Fin 12) ≠ 8), hf.ne (by decide : (4 : Fin 12) ≠ 9),
      hf.ne (by decide : (4 : Fin 12) ≠ 10)⟩
  have hFndNotRoute : rFound ∉ ([rP, rMc, rTmp, rC, rIdx] : List (Fin r)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hf.ne (by decide : (4 : Fin 12) ≠ 3), hf.ne (by decide : (4 : Fin 12) ≠ 8),
      hf.ne (by decide : (4 : Fin 12) ≠ 9), hf.ne (by decide : (4 : Fin 12) ≠ 10),
      hf.ne (by decide : (4 : Fin 12) ≠ 11)⟩
  have hPFnd : rP ≠ rFound := hf.ne (by decide : (3 : Fin 12) ≠ 4)
  have hPAns : rP ≠ rAns := hf.ne (by decide : (3 : Fin 12) ≠ 5)
  have hPMc : rP ≠ rMc := hf.ne (by decide : (3 : Fin 12) ≠ 8)
  have hPC : rP ≠ rC := hf.ne (by decide : (3 : Fin 12) ≠ 10)
  have hFndAns : rFound ≠ rAns := hf.ne (by decide : (4 : Fin 12) ≠ 5)
  have hFndNode : rFound ≠ rNode := hf.ne (by decide : (4 : Fin 12) ≠ 7)
  have hFndMc : rFound ≠ rMc := hf.ne (by decide : (4 : Fin 12) ≠ 8)
  have hFndTmp : rFound ≠ rTmp := hf.ne (by decide : (4 : Fin 12) ≠ 9)
  have hFndC : rFound ≠ rC := hf.ne (by decide : (4 : Fin 12) ≠ 10)
  have hPayFnd : rPay ≠ rFound := hf.ne (by decide : (6 : Fin 12) ≠ 4)
  have hPayMc : rPay ≠ rMc := hf.ne (by decide : (6 : Fin 12) ≠ 8)
  have hPayTmp : rPay ≠ rTmp := hf.ne (by decide : (6 : Fin 12) ≠ 9)
  have hPayC : rPay ≠ rC := hf.ne (by decide : (6 : Fin 12) ≠ 10)
  have hMcC : rMc ≠ rC := hf.ne (by decide : (8 : Fin 12) ≠ 10)
  have hTmpC : rTmp ≠ rC := hf.ne (by decide : (9 : Fin 12) ≠ 10)
  -- Initial setup before loop.
  let x1 := x.set rFound (.inl 0)
  let x2 := x1.set rAns (.inl 0)
  have e1 : RExecWithin r (rConstNat rFound 0) x x1 1 := exec_rConstNat rFound 0 x
  have e2 : RExecWithin r (rConstNat rAns 0) x1 x2 1 := exec_rConstNat rAns 0 x1
  have hx2Base : x2.regs rArenaBase = .inl arenaBase := by
    dsimp [x2, x1]
    rw [rdata_set_regs_of_not_mem (by simp) hBaseNotS,
      rdata_set_regs_of_not_mem (by simp) hBaseNotS, hBase]
  have hx2P : x2.regs rP = .inl rootP := by
    dsimp [x2, x1]; rw [rdata_set_regs_of_ne _ hPAns, rdata_set_regs_of_ne _ hPFnd, hP]
  have hx2Ver : x2.regs rVer = .inl ver := by
    dsimp [x2, x1]
    rw [rdata_set_regs_of_not_mem (by simp) hVerNotS,
      rdata_set_regs_of_not_mem (by simp) hVerNotS, hVer]
  obtain ⟨x3, e3, hx3_mem, hx3_fr, hx3_pay⟩ :=
    exec_selectPayloadCode hSelSub hx2Base hx2P hx2Ver hA (lt_of_lt_of_le hroot_lt hsz)
  have hpay_root := payloadAt_of_arenaAt (ver := ver) hA (lt_of_lt_of_le hroot_lt hsz)
  let x4 := x3.set rMc (.inl (if ((aFinal.node rootP).readPayload ver).isLeaf then 1 else 0))
  let x5 := x4.set rC (.inl 0)
  have e4 : RExecWithin r (rLoad rMc rPay) x3 x4 1 := by
    have hm : x3.mem (arenaBase + 48 * rootP + payOffset (aFinal.node rootP) ver) =
        .inl (if ((aFinal.node rootP).readPayload ver).isLeaf then 1 else 0) := by
      rw [hx3_mem]
      simpa [x2, x1, encodePayload] using hpay_root 0 (by omega)
    simpa [x4, hm] using exec_rLoad (d := rMc) (a := rPay) (x := x3) hx3_pay
  have e5 : RExecWithin r (rConstNat rC 0) x4 x5 1 := exec_rConstNat rC 0 x4
  -- Loop invariant `P` and measure `μ`.
  let P (st : RData r) : Prop :=
    st.mem = x.mem ∧
    (∀ reg : Fin r,
      reg ∉ ([rP, rFound, rAns, rPay, rNode, rMc, rTmp, rC, rIdx] : List (Fin r)) →
      st.regs reg = x.regs reg) ∧
    st.regs rFound = .inl 0 ∧
    st.regs rC = .inl 0 ∧
    ∃ (rem : ℕ) (sub : BTree) (lo : WithBot ℝ) (hi : WithTop ℝ) (currP : ℕ),
      rem ≤ h ∧
      sub.WF rem lo hi ∧
      TreeSyncedAt aSnap phys ver sub ∧
      (∀ lid k v, (lid, k, v) ∈ sub.leaves → (lid, k, v) ∈ t.leaves) ∧
      phys sub.rootId = some currP ∧
      currP < aSnap.size ∧
      searchArena aFinal rootP ver b (h + 1) = searchArena aFinal currP ver b (rem + 1) ∧
      st.regs rP = .inl currP ∧
      st.regs rPay = .inl (arenaBase + 48 * currP + payOffset (aFinal.node currP) ver) ∧
      st.regs rMc = .inl (if ((aFinal.node currP).readPayload ver).isLeaf then 1 else 0)
  let μ (st : RData r) : ℕ :=
    match st.regs rP with
    | .inl p => physDepth aFinal ver b p
    | _ => 0
  have hx5P : x5.regs rP = .inl rootP := by
    dsimp [x5, x4]
    rw [rdata_set_regs_of_ne _ hPC, rdata_set_regs_of_ne _ hPMc, hx3_fr rP hPNotSel, hx2P]
  have hx5Pay : x5.regs rPay =
      .inl (arenaBase + 48 * rootP + payOffset (aFinal.node rootP) ver) := by
    dsimp [x5, x4]; rw [rdata_set_regs_of_ne _ hPayC, rdata_set_regs_of_ne _ hPayMc, hx3_pay]
  have hx5Mc : x5.regs rMc =
      .inl (if ((aFinal.node rootP).readPayload ver).isLeaf then 1 else 0) := by
    dsimp [x5]; rw [rdata_set_regs_of_ne _ hMcC, rdata_set_regs_self]
  have hPx5 : P x5 := by
    refine ⟨hx3_mem, fun reg hreg ↦ ?_, ?_, rdata_set_regs_self _ _ _,
      h, t, ⊥, ⊤, rootP, le_rfl, hwf, hsync.2, fun _ _ _ hm ↦ hm, hroot, hroot_lt, rfl,
      hx5P, hx5Pay, hx5Mc⟩
    · dsimp [x5, x4]
      rw [rdata_set_regs_of_not_mem (by simp) hreg, rdata_set_regs_of_not_mem (by simp) hreg,
        hx3_fr reg (hnot_sel hreg)]
      dsimp [x2, x1]
      rw [rdata_set_regs_of_not_mem (by simp) hreg, rdata_set_regs_of_not_mem (by simp) hreg]
    · dsimp [x5, x4]
      rw [rdata_set_regs_of_ne _ hFndC, rdata_set_regs_of_ne _ hFndMc, hx3_fr rFound hFndNotSel]
      dsimp [x2, x1]; rw [rdata_set_regs_of_ne _ hFndAns, rdata_set_regs_self]
  have hμx5 : μ x5 = h := by
    dsimp only [μ]; rw [hx5P]
    exact physDepth_of_subtree hwf hsync.2 hagree hroot hroot_lt hleaf_phys hleaf_pay
  have hbody : ∀ st, P st → (realRAMIS r).Holds (tNatEq rMc rC) st →
      ∃ st', RExecWithin r
        (.seq (routePayloadCode rB rPay rP rMc rTmp rC rIdx)
        (.seq (selectPayloadCode rArenaBase rP rVer rPay rNode rMc rTmp rC)
        (.seq (rLoad rMc rPay)
              (rConstNat rC 0)))) st st' 86 ∧ P st' ∧ μ st' < μ st := by
    intro st ⟨hmem_st, hfr_st, hfnd_st, hC_st, rem, sub, lo, hi, currP, hrem_le,
      hsub_wf, hsub_sync, hsub_lv, hsub_root, hcur_lt, hsearch_eq, hP_st, hPay_st, hMc_st⟩ htest
    have his0 : (if ((aFinal.node currP).readPayload ver).isLeaf then 1 else 0) = 0 :=
      (holds_tNatEq hMc_st hC_st).mp htest
    have hnotleaf : ((aFinal.node currP).readPayload ver).isLeaf = false := by
      cases hl : ((aFinal.node currP).readPayload ver).isLeaf
      · rfl
      · simp [hl] at his0
    cases rem with
    | zero =>
      cases sub with
      | node _ _ _ => exact hsub_wf.elim
      | leaf lid k v =>
        have htl : ((aFinal.node currP).readPayload ver).isLeaf = true := by
          rw [hagree currP hcur_lt]
          exact hleaf_pay lid k v (hsub_lv lid k v (by simp)) currP hsub_root
        rw [htl] at hnotleaf; cases hnotleaf
    | succ rem' =>
      cases sub with
      | leaf _ _ _ => exact hsub_wf.elim
      | node nid seps cs =>
        rcases hsub_wf with ⟨h2, h5, hlen, hcs⟩
        rw [treeSyncedAt_node_iff] at hsub_sync
        rcases hsub_sync with ⟨⟨p, hp, hplt, hpay⟩, hcs_sync⟩
        have hEqp : currP = p := Option.some.inj (hsub_root.symm.trans hp)
        subst hEqp
        have hread : (aFinal.node currP).readPayload ver =
            NodePayload.mkInternal seps (cs.map fun c ↦ (phys c.rootId).getD 0) :=
          (hagree currP hplt).trans hpay
        have hdeg_eq : ((aFinal.node currP).readPayload ver).deg = cs.length := by
          rw [hread]; simp
        have hB_st : st.regs rB = .inr b := by rw [hfr_st rB hBNotS, hB]
        have hBase_st : st.regs rArenaBase = .inl arenaBase := by
          rw [hfr_st rArenaBase hBaseNotS, hBase]
        have hVer_st : st.regs rVer = .inl ver := by rw [hfr_st rVer hVerNotS, hVer]
        have hpayAt : PayloadAt st.mem
            (arenaBase + 48 * currP + payOffset (aFinal.node currP) ver)
            ((aFinal.node currP).readPayload ver) := by
          rw [hmem_st]; exact payloadAt_of_arenaAt hA (lt_of_lt_of_le hplt hsz)
        obtain ⟨s1, es1, hs1_mem, hs1_fr, hs1_P⟩ :=
          exec_routePayloadCode hRouteSub hB_st hPay_st hpayAt hnotleaf
            (hdeg_eq ▸ h2) (hdeg_eq ▸ h5)
        set j := payloadRouteIdx ((aFinal.node currP).readPayload ver) b
        have hj_lt : j < cs.length := by
          have hlt := payloadRouteIdx_lt_deg (pay := (aFinal.node currP).readPayload ver) (x := b)
            (by rw [hread]; simpa using h2)
          simpa [j, hread] using hlt
        have hj5 : j < 5 := by omega
        have hch_root : ∃ pC, phys (cs[j]'hj_lt).rootId = some pC ∧ pC < aSnap.size := by
          cases hcj : cs[j]'hj_lt with
          | leaf lid k v =>
            exact hleaf_phys lid k v (hsub_lv lid k v (by
              simp only [BTree.leaves_node, List.mem_flatMap]
              exact ⟨cs[j]'hj_lt, List.getElem_mem hj_lt, by simp [hcj]⟩))
          | node cid _ _ =>
            have hsc := hcs_sync (cs[j]'hj_lt) (List.getElem_mem hj_lt)
            rw [hcj, treeSyncedAt_node_iff] at hsc
            rcases hsc.1 with ⟨pC, hpC, hpC_lt, _⟩
            exact ⟨pC, hpC, hpC_lt⟩
        rcases hch_root with ⟨pC, hpC, hpC_lt⟩
        have hch_val : ((aFinal.node currP).readPayload ver).ch ⟨j, hj5⟩ = pC := by
          rw [hread]
          simp only [NodePayload.mkInternal_ch, List.getD_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_eq_getElem hj_lt, Option.map_some, hpC,
            Option.getD_some]
        rw [hch_val] at hs1_P
        have hs1Base : s1.regs rArenaBase = .inl arenaBase := by
          rw [hs1_fr rArenaBase (hnot_route hBaseNotS), hBase_st]
        have hs1Ver : s1.regs rVer = .inl ver := by
          rw [hs1_fr rVer (hnot_route hVerNotS), hVer_st]
        obtain ⟨s2, es2, hs2_mem, hs2_fr, hs2_pay⟩ :=
          exec_selectPayloadCode hSelSub hs1Base hs1_P hs1Ver
            (by rw [hs1_mem, hmem_st]; exact hA) (lt_of_lt_of_le hpC_lt hsz)
        have hpayC := payloadAt_of_arenaAt (ver := ver) hA (lt_of_lt_of_le hpC_lt hsz)
        let s3 := s2.set rMc (.inl (if ((aFinal.node pC).readPayload ver).isLeaf then 1 else 0))
        let s4 := s3.set rC (.inl 0)
        have es3 : RExecWithin r (rLoad rMc rPay) s2 s3 1 := by
          have hm : s2.mem (arenaBase + 48 * pC + payOffset (aFinal.node pC) ver) =
              .inl (if ((aFinal.node pC).readPayload ver).isLeaf then 1 else 0) := by
            rw [hs2_mem, hs1_mem, hmem_st]
            simpa [encodePayload] using hpayC 0 (by omega)
          simpa [s3, hm] using exec_rLoad (d := rMc) (a := rPay) (x := s2) hs2_pay
        have es4 : RExecWithin r (rConstNat rC 0) s3 s4 1 := exec_rConstNat rC 0 s3
        have hsearch' : searchArena aFinal currP ver b (rem' + 1 + 1) =
            searchArena aFinal pC ver b (rem' + 1) := by
          rw [searchArena_succ_internal hnotleaf]; dsimp only
          change searchArena aFinal
            (if h : j < 5 then ((aFinal.node currP).readPayload ver).ch ⟨j, h⟩ else 0)
            ver b (rem' + 1) = searchArena aFinal pC ver b (rem' + 1)
          rw [dite_eq_left hj5, hch_val]
        have hs4P : s4.regs rP = .inl pC := by
          dsimp [s4, s3]
          rw [rdata_set_regs_of_ne _ hPC, rdata_set_regs_of_ne _ hPMc, hs2_fr rP hPNotSel, hs1_P]
        have hs4Pay : s4.regs rPay =
            .inl (arenaBase + 48 * pC + payOffset (aFinal.node pC) ver) := by
          dsimp [s4, s3]
          rw [rdata_set_regs_of_ne _ hPayC, rdata_set_regs_of_ne _ hPayMc, hs2_pay]
        have hs4Mc : s4.regs rMc =
            .inl (if ((aFinal.node pC).readPayload ver).isLeaf then 1 else 0) := by
          dsimp [s4]; rw [rdata_set_regs_of_ne _ hMcC, rdata_set_regs_self]
        refine ⟨s4, (es1.seq (es2.seq (es3.seq es4))).mono (by omega), ?_, ?_⟩
        · refine ⟨by dsimp [s4, s3]; rw [hs2_mem, hs1_mem, hmem_st], fun reg hreg ↦ ?_, ?_,
            rdata_set_regs_self _ _ _, rem', cs[j]'hj_lt, _, _, pC, by omega, hcs j hj_lt,
            hcs_sync _ (List.getElem_mem hj_lt),
            fun lid k v hm ↦ hsub_lv lid k v (by
              simp only [BTree.leaves_node, List.mem_flatMap]
              exact ⟨cs[j]'hj_lt, List.getElem_mem hj_lt, hm⟩),
            hpC, hpC_lt, hsearch_eq.trans hsearch', hs4P, hs4Pay, hs4Mc⟩
          · dsimp [s4, s3]
            rw [rdata_set_regs_of_not_mem (by simp) hreg,
              rdata_set_regs_of_not_mem (by simp) hreg,
              hs2_fr reg (hnot_sel hreg), hs1_fr reg (hnot_route hreg)]
            exact hfr_st reg hreg
          · dsimp [s4, s3]
            rw [rdata_set_regs_of_ne _ hFndC, rdata_set_regs_of_ne _ hFndMc,
              hs2_fr rFound hFndNotSel, hs1_fr rFound hFndNotRoute, hfnd_st]
        · dsimp only [μ]; rw [hs4P, hP_st]; dsimp only
          have hd1 := physDepth_of_subtree (b := b) (sub := cs[j]'hj_lt) (rem := rem')
            (currP := pC) (hcs j hj_lt) (hcs_sync _ (List.getElem_mem hj_lt)) hagree hpC hpC_lt
            (fun lid k v hm ↦ hleaf_phys lid k v (hsub_lv lid k v (by
              simp only [BTree.leaves_node, List.mem_flatMap]
              exact ⟨cs[j]'hj_lt, List.getElem_mem hj_lt, hm⟩)))
            (fun lid k v hm ↦ hleaf_pay lid k v (hsub_lv lid k v (by
              simp only [BTree.leaves_node, List.mem_flatMap]
              exact ⟨cs[j]'hj_lt, List.getElem_mem hj_lt, hm⟩)))
          have hd2 := physDepth_of_subtree (b := b) (sub := BTree.node nid seps cs)
            (rem := rem' + 1) (currP := currP) ⟨h2, h5, hlen, hcs⟩
            ((treeSyncedAt_node_iff ..).mpr ⟨⟨currP, hp, hplt, hpay⟩, hcs_sync⟩)
            hagree hsub_root hplt
            (fun lid k v hm ↦ hleaf_phys lid k v (hsub_lv lid k v hm))
            (fun lid k v hm ↦ hleaf_pay lid k v (hsub_lv lid k v hm))
          omega
  obtain ⟨w, hloop, hPw, hExit⟩ :=
    Cslib.Program.ExecWithin.loop_invariant (I := realRAMIS r) P μ hbody hPx5
  rcases hPw with ⟨hmem_w, hfr_w, hfnd_w, hC_w, rem, sub, lo, hi, pL, hrem_le,
    hsub_wf, hsub_sync, hsub_lv, hsub_root, hpL_lt, hsearch_eq, hP_w, hPay_w, hMc_w⟩
  have hnot0 : (if ((aFinal.node pL).readPayload ver).isLeaf then 1 else 0) ≠ 0 := fun h ↦
    hExit ((holds_tNatEq hMc_w hC_w).mpr h)
  have hleaf_true : ((aFinal.node pL).readPayload ver).isLeaf = true := by
    cases hl : ((aFinal.node pL).readPayload ver).isLeaf
    · simp [hl] at hnot0
    · rfl
  have hrem0 : rem = 0 := by
    cases rem with
    | zero => rfl
    | succ rem' =>
      cases sub with
      | leaf _ _ _ => exact hsub_wf.elim
      | node nid seps cs =>
        rw [treeSyncedAt_node_iff] at hsub_sync
        rcases hsub_sync.1 with ⟨p, hp, hplt, hpay⟩
        have hEqp : pL = p := Option.some.inj (hsub_root.symm.trans hp)
        subst hEqp
        have hread := (hagree pL hplt).trans hpay
        rw [hread] at hleaf_true; simp at hleaf_true
  subst hrem0
  set payL := (aFinal.node pL).readPayload ver
  have hpayAtL : PayloadAt w.mem (arenaBase + 48 * pL + payOffset (aFinal.node pL) ver) payL := by
    rw [hmem_w]; exact payloadAt_of_arenaAt hA (lt_of_lt_of_le hpL_lt hsz)
  have hB_w : w.regs rB = .inr b := by rw [hfr_w rB hBNotS, hB]
  have hBase_w : w.regs rArenaBase = .inl arenaBase := by rw [hfr_w rArenaBase hBaseNotS, hBase]
  have hVer_w : w.regs rVer = .inl ver := by rw [hfr_w rVer hVerNotS, hVer]
  let u1 := w.set rC (.inl 2)
  let u2 := u1.set rTmp (.inl (arenaBase + 48 * pL + payOffset (aFinal.node pL) ver + 2))
  let u3 := u2.set rTmp (.inr payL.key)
  have eu1 : RExecWithin r (rConstNat rC 2) w u1 1 := exec_rConstNat rC 2 w
  have hu1Pay : u1.regs rPay = .inl (arenaBase + 48 * pL + payOffset (aFinal.node pL) ver) := by
    rw [rdata_set_regs_of_ne _ hPayC, hPay_w]
  have eu2 : RExecWithin r (rNatAdd rTmp rPay rC) u1 u2 1 :=
    exec_rNatAdd hu1Pay (rdata_set_regs_self _ _ _)
  have eu3 : RExecWithin r (rLoad rTmp rTmp) u2 u3 1 := by
    have hm : u2.mem (arenaBase + 48 * pL + payOffset (aFinal.node pL) ver + 2) =
        .inr payL.key := by
      simpa [u2, u1, encodePayload, hleaf_true] using hpayAtL 2 (by omega)
    simpa [u3, hm] using exec_rLoad (d := rTmp) (a := rTmp) (x := u2) (rdata_set_regs_self _ _ _)
  have hu3Tmp : u3.regs rTmp = .inr payL.key := rdata_set_regs_self _ _ _
  have hu3B : u3.regs rB = .inr b := by
    dsimp [u3, u2, u1]
    rw [rdata_set_regs_of_not_mem (by simp) hBNotS,
      rdata_set_regs_of_not_mem (by simp) hBNotS,
      rdata_set_regs_of_not_mem (by simp) hBNotS, hB_w]
  have hu3Pay : u3.regs rPay = .inl (arenaBase + 48 * pL + payOffset (aFinal.node pL) ver) := by
    dsimp [u3, u2]; rw [rdata_set_regs_of_ne _ hPayTmp, rdata_set_regs_of_ne _ hPayTmp, hu1Pay]
  have hTail : ∃ y : RData r,
      RExecWithin r
        (.branch (tRealLe rTmp rB)
          (.seq (rConstNat rFound 1)
          (.seq (rConstNat rC 1)
          (.seq (rNatAdd rNode rPay rC)
                (rLoad rAns rNode))))
          (.seq (rConstNat rC 7)
          (.seq (rNatAdd rTmp rPay rC)
          (.seq (rLoad rTmp rTmp)
          (.seq (rConstNat rC 1)
          (.branch (tNatEq rTmp rC)
            (.seq (rConstNat rC 6)
            (.seq (rNatAdd rTmp rPay rC)
            (.seq (rLoad rP rTmp)
            (.seq (selectPayloadCode rArenaBase rP rVer rPay rNode rMc rTmp rC)
            (.seq (rConstNat rFound 1)
            (.seq (rConstNat rC 1)
            (.seq (rNatAdd rNode rPay rC)
                  (rLoad rAns rNode))))))))
            .skip)))))) u3 y 55 ∧
      y.mem = x.mem ∧
      (∀ reg : Fin r,
        reg ∉ ([rP, rFound, rAns, rPay, rNode, rMc, rTmp, rC, rIdx] : List (Fin r)) →
        y.regs reg = x.regs reg) ∧
      (match searchArena aFinal pL ver b 1 with
       | none => y.regs rFound = .inl 0
       | some (_, v) => y.regs rFound = .inl 1 ∧ y.regs rAns = .inl v) := by
    by_cases hle : payL.key ≤ b
    · have hH : (realRAMIS r).Holds (tRealLe rTmp rB) u3 := (holds_tRealLe hu3Tmp hu3B).mpr hle
      let v1 := u3.set rFound (.inl 1)
      let v2 := v1.set rC (.inl 1)
      let v3 := v2.set rNode (.inl (arenaBase + 48 * pL + payOffset (aFinal.node pL) ver + 1))
      let v4 := v3.set rAns (.inl payL.val)
      have ev1 := exec_rConstNat rFound 1 u3
      have ev2 := exec_rConstNat rC 1 v1
      have hv2Pay : v2.regs rPay =
          .inl (arenaBase + 48 * pL + payOffset (aFinal.node pL) ver) := by
        dsimp [v2, v1]; rw [rdata_set_regs_of_ne _ hPayC, rdata_set_regs_of_ne _ hPayFnd, hu3Pay]
      have ev3 : RExecWithin r (rNatAdd rNode rPay rC) v2 v3 1 :=
        exec_rNatAdd hv2Pay (rdata_set_regs_self _ _ _)
      have ev4 : RExecWithin r (rLoad rAns rNode) v3 v4 1 := by
        have hm : v3.mem (arenaBase + 48 * pL + payOffset (aFinal.node pL) ver + 1) =
            .inl payL.val := by
          simpa [v3, v2, v1, u3, u2, u1, encodePayload, hleaf_true] using hpayAtL 1 (by omega)
        simpa [v4, hm] using exec_rLoad (d := rAns) (a := rNode) (x := v3)
          (rdata_set_regs_self _ _ _)
      have hsr : searchArena aFinal pL ver b 1 = some (payL.key, payL.val) :=
        searchArena_succ_leaf_of_le hleaf_true hle
      refine ⟨v4, (Cslib.Program.ExecWithin.branch_pos hH
        (ev1.seq (ev2.seq (ev3.seq ev4)))).mono (by omega), hmem_w, fun reg hreg ↦ ?_, ?_⟩
      · dsimp [v4, v3, v2, v1, u3, u2, u1]
        repeat rw [rdata_set_regs_of_not_mem (by simp) hreg]
        exact hfr_w reg hreg
      · rw [hsr]
        refine ⟨?_, rdata_set_regs_self _ _ _⟩
        dsimp [v4, v3, v2, v1]
        rw [rdata_set_regs_of_ne _ hFndAns, rdata_set_regs_of_ne _ hFndNode,
          rdata_set_regs_of_ne _ hFndC, rdata_set_regs_self]
    · have hH : ¬ (realRAMIS r).Holds (tRealLe rTmp rB) u3 := by
        rw [holds_tRealLe hu3Tmp hu3B]; exact hle
      let v1 := u3.set rC (.inl 7)
      let v2 := v1.set rTmp (.inl (arenaBase + 48 * pL + payOffset (aFinal.node pL) ver + 7))
      let v3 := v2.set rTmp (.inl (if payL.hasPrev then 1 else 0))
      let v4 := v3.set rC (.inl 1)
      have ev1 := exec_rConstNat rC 7 u3
      have hv1Pay : v1.regs rPay =
          .inl (arenaBase + 48 * pL + payOffset (aFinal.node pL) ver) := by
        rw [rdata_set_regs_of_ne _ hPayC, hu3Pay]
      have ev2 : RExecWithin r (rNatAdd rTmp rPay rC) v1 v2 1 :=
        exec_rNatAdd hv1Pay (rdata_set_regs_self _ _ _)
      have ev3 : RExecWithin r (rLoad rTmp rTmp) v2 v3 1 := by
        have hm : v2.mem (arenaBase + 48 * pL + payOffset (aFinal.node pL) ver + 7) =
            .inl (if payL.hasPrev then 1 else 0) := by
          simpa [v2, v1, u3, u2, u1, encodePayload, hleaf_true] using hpayAtL 7 (by omega)
        simpa [v3, hm] using exec_rLoad (d := rTmp) (a := rTmp) (x := v2)
          (rdata_set_regs_self _ _ _)
      have ev4 := exec_rConstNat rC 1 v3
      have hv4Tmp : v4.regs rTmp = .inl (if payL.hasPrev then 1 else 0) := by
        dsimp [v4]; rw [rdata_set_regs_of_ne _ hTmpC, rdata_set_regs_self]
      have hv4C : v4.regs rC = .inl 1 := rdata_set_regs_self _ _ _
      cases hhp : payL.hasPrev with
      | false =>
        have hH2 : ¬ (realRAMIS r).Holds (tNatEq rTmp rC) v4 := by
          rw [holds_tNatEq hv4Tmp hv4C]; simp [hhp]
        have hsr : searchArena aFinal pL ver b 1 = none :=
          searchArena_succ_leaf_of_gt_noPrev hleaf_true hle hhp
        refine ⟨v4, (Cslib.Program.ExecWithin.branch_neg hH
          (ev1.seq (ev2.seq (ev3.seq (ev4.seq (Cslib.Program.ExecWithin.branch_neg hH2
            (Cslib.Program.ExecWithin.skip (T := 0)))))))).mono (by omega), hmem_w,
          fun reg hreg ↦ ?_, ?_⟩
        · dsimp [v4, v3, v2, v1, u3, u2, u1]
          repeat rw [rdata_set_regs_of_not_mem (by simp) hreg]
          exact hfr_w reg hreg
        · rw [hsr]
          dsimp [v4, v3, v2, v1, u3, u2, u1]
          rw [rdata_set_regs_of_ne _ hFndC, rdata_set_regs_of_ne _ hFndTmp,
            rdata_set_regs_of_ne _ hFndTmp, rdata_set_regs_of_ne _ hFndC,
            rdata_set_regs_of_ne _ hFndTmp, rdata_set_regs_of_ne _ hFndTmp,
            rdata_set_regs_of_ne _ hFndC, hfnd_w]
      | true =>
        have hprev_lt : payL.prevPhys < aSnap.size ∧
            ((aFinal.node payL.prevPhys).readPayload ver).isLeaf = true := by
          cases sub with
          | node _ _ _ => exact hsub_wf.elim
          | leaf lid k v =>
            have hmem_t : (lid, k, v) ∈ t.leaves := hsub_lv lid k v (by simp)
            rcases List.getElem_of_mem hmem_t with ⟨idx, hidx, hEq⟩
            rcases hleaf_sync idx hidx with ⟨pIdx, hpIdx, hpIdx_lt, hpayIdx⟩
            rw [hEq] at hpIdx
            have hpEq : pL = pIdx := Option.some.inj (hsub_root.symm.trans hpIdx)
            subst hpEq
            have hpayL_eq : payL = _ := (hagree pL hpIdx_lt).trans hpayIdx
            cases idx with
            | zero =>
              rw [hpayL_eq] at hhp; simp at hhp
            | succ idx' =>
              rcases hleaf_sync idx' (by omega) with ⟨pPr, hpPr, hpPr_lt, hpayPr⟩
              have hprevEq : payL.prevPhys = pPr := by
                rw [hpayL_eq]; simp [hpPr]
              refine ⟨hprevEq ▸ hpPr_lt, ?_⟩
              rw [hprevEq, hagree pPr hpPr_lt, hpayPr]; rfl
        have hH2 : (realRAMIS r).Holds (tNatEq rTmp rC) v4 := by
          rw [holds_tNatEq hv4Tmp hv4C]; simp [hhp]
        let q1 := v4.set rC (.inl 6)
        let q2 := q1.set rTmp (.inl (arenaBase + 48 * pL + payOffset (aFinal.node pL) ver + 6))
        let q3 := q2.set rP (.inl payL.prevPhys)
        have eq1 := exec_rConstNat rC 6 v4
        have hq1Pay : q1.regs rPay =
            .inl (arenaBase + 48 * pL + payOffset (aFinal.node pL) ver) := by
          dsimp [q1, v4, v3, v2]
          rw [rdata_set_regs_of_ne _ hPayC, rdata_set_regs_of_ne _ hPayC,
            rdata_set_regs_of_ne _ hPayTmp, rdata_set_regs_of_ne _ hPayTmp, hv1Pay]
        have eq2 : RExecWithin r (rNatAdd rTmp rPay rC) q1 q2 1 :=
          exec_rNatAdd hq1Pay (rdata_set_regs_self _ _ _)
        have eq3 : RExecWithin r (rLoad rP rTmp) q2 q3 1 := by
          have hm : q2.mem (arenaBase + 48 * pL + payOffset (aFinal.node pL) ver + 6) =
              .inl payL.prevPhys := by
            simpa [q2, q1, v4, v3, v2, v1, u3, u2, u1, encodePayload, hleaf_true] using
              hpayAtL 6 (by omega)
          simpa [q3, hm] using exec_rLoad (d := rP) (a := rTmp) (x := q2)
            (rdata_set_regs_self _ _ _)
        have hq3Base : q3.regs rArenaBase = .inl arenaBase := by
          dsimp [q3, q2, q1, v4, v3, v2, v1, u3, u2, u1]
          repeat rw [rdata_set_regs_of_not_mem (by simp) hBaseNotS]
          exact hBase_w
        have hq3Ver : q3.regs rVer = .inl ver := by
          dsimp [q3, q2, q1, v4, v3, v2, v1, u3, u2, u1]
          repeat rw [rdata_set_regs_of_not_mem (by simp) hVerNotS]
          exact hVer_w
        obtain ⟨q4, eq4, hq4_mem, hq4_fr, hq4_pay⟩ :=
          exec_selectPayloadCode hSelSub hq3Base (rdata_set_regs_self _ _ _) hq3Ver
            (by rw [show q3.mem = x.mem from hmem_w]; exact hA)
            (lt_of_lt_of_le hprev_lt.1 hsz)
        set payPr := (aFinal.node payL.prevPhys).readPayload ver
        have hpayAtPr : PayloadAt q4.mem
            (arenaBase + 48 * payL.prevPhys + payOffset (aFinal.node payL.prevPhys) ver) payPr := by
          rw [hq4_mem, show q3.mem = x.mem from hmem_w]
          exact payloadAt_of_arenaAt hA (lt_of_lt_of_le hprev_lt.1 hsz)
        let q5 := q4.set rFound (.inl 1)
        let q6 := q5.set rC (.inl 1)
        let q7 := q6.set rNode
          (.inl (arenaBase + 48 * payL.prevPhys + payOffset (aFinal.node payL.prevPhys) ver + 1))
        let q8 := q7.set rAns (.inl payPr.val)
        have eq5 := exec_rConstNat rFound 1 q4
        have eq6 := exec_rConstNat rC 1 q5
        have hq6Pay : q6.regs rPay =
            .inl (arenaBase + 48 * payL.prevPhys + payOffset (aFinal.node payL.prevPhys) ver) := by
          dsimp [q6, q5]; rw [rdata_set_regs_of_ne _ hPayC, rdata_set_regs_of_ne _ hPayFnd, hq4_pay]
        have eq7 : RExecWithin r (rNatAdd rNode rPay rC) q6 q7 1 :=
          exec_rNatAdd hq6Pay (rdata_set_regs_self _ _ _)
        have eq8 : RExecWithin r (rLoad rAns rNode) q7 q8 1 := by
          have hm : q7.mem
              (arenaBase + 48 * payL.prevPhys + payOffset (aFinal.node payL.prevPhys) ver + 1) =
              .inl payPr.val := by
            simpa [q7, q6, q5, encodePayload, hprev_lt.2] using hpayAtPr 1 (by omega)
          simpa [q8, hm] using exec_rLoad (d := rAns) (a := rNode) (x := q7)
            (rdata_set_regs_self _ _ _)
        have eIn := Cslib.Program.ExecWithin.branch_pos (neg := .skip) hH2
          (eq1.seq (eq2.seq (eq3.seq (eq4.seq (eq5.seq (eq6.seq (eq7.seq eq8)))))))
        have hsr : searchArena aFinal pL ver b 1 = some (payPr.key, payPr.val) :=
          searchArena_succ_leaf_of_gt_prev hleaf_true hle hhp
        refine ⟨q8, (Cslib.Program.ExecWithin.branch_neg hH
          (ev1.seq (ev2.seq (ev3.seq (ev4.seq eIn))))).mono (by omega),
          by rw [show q8.mem = q4.mem from rfl, hq4_mem]; exact hmem_w,
          fun reg hreg ↦ ?_, ?_⟩
        · dsimp [q8, q7, q6, q5]
          repeat rw [rdata_set_regs_of_not_mem (by simp) hreg]
          rw [hq4_fr reg (hnot_sel hreg)]
          dsimp [q3, q2, q1, v4, v3, v2, v1, u3, u2, u1]
          repeat rw [rdata_set_regs_of_not_mem (by simp) hreg]
          exact hfr_w reg hreg
        · rw [hsr]
          refine ⟨?_, rdata_set_regs_self _ _ _⟩
          dsimp [q8, q7, q6, q5]
          rw [rdata_set_regs_of_ne _ hFndAns, rdata_set_regs_of_ne _ hFndNode,
            rdata_set_regs_of_ne _ hFndC, rdata_set_regs_self]
  obtain ⟨y, ey, hy_mem, hy_fr, hy_res⟩ := hTail
  refine ⟨y, ?_, hy_mem, hy_fr, ?_⟩
  · have hcomb : RExecWithin r
        (persBTreeSearchCode rArenaBase rVer rB rP rFound rAns rPay rNode rMc rTmp rC rIdx) x y
        (40 + (μ x5 * (86 + 2) + 2) + 58) := by
      dsimp only [persBTreeSearchCode]
      exact (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (hloop.seq
        (eu1.seq (eu2.seq (eu3.seq ey))))))))).mono (by omega)
    rw [hμx5] at hcomb
    exact hcomb.mono (by omega)
  · rw [hsearch_eq]
    exact hy_res

end Papers.arxiv_2502_17600
