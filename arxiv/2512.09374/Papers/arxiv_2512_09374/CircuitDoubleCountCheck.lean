module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.CircuitDoubleCountDFS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stack-DFS and `CheckLayer` Double-Counting Correctness for `circuitDCQM`

1. Proves `dfsNode_spec` (`phase = 16`): exact stack-DFS exploration of every proof tree
   `t : ProofTree C u`, factored cleanly by gate kind (leaf, unary AND, binary AND, OR).
2. Proves `checkLayer_loop_spec` and `checkLayer_spec` (`phase = 13`): given `IsMinIsolatingLe`
   and exact layer tallies `(cL, sL) = (circuitLayerCount C l, circuitLayerWeightSum C w l)`,
   `circuitDCQM` verifies every gate `qGate` at layer `l` with exact multiplicity `1`, delivering
   `qHit = decide (C.Eval qGate)` and `qW = if C.Eval qGate then minTreeWeight C w qGate else 0`
   to `chkRet`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

section DFSProof

variable {E SInit SGate SOr SWeight : Type}
  {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
  {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
  {B : CircuitDCBackend E SInit SGate SOr SWeight} {input : List Bool}

private abbrev DfsSpecAt
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input) (d : ℕ) : Prop :=
  ∀ {l cL sL nC nS g cI : ℕ} {scan : CDCScan} {chk : CDCChk}
    {u : Fin ctx.N} {w0 bi bv gL gT g1 g2 wA : ℕ}
    {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight} {stk : List Bool}
    {contFuel : ℕ} (K : ℕ → ℕ),
    ctx.C.layer u ≤ d →
    w0 + nodeBudget (ctx.C.layer u) * ctx.Wmax ≤ ctx.ValMax →
    CDCLayBound ctx.ValMax (16, l, cL, sL, nC, nS, g, cI) →
    CDCScanBound ctx.ValMax scan →
    CDCChkBound ctx.ValMax chk →
    CDCDfsBound ctx.ValMax ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)) →
    CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW →
    (∀ (w1 : ℕ) (subR : ℕ) (dfs' : CDCDfs) (sG' : SGate) (sO' : SOr) (sW' : SWeight),
      (∃ t : ProofTree ctx.C u, w1 = w0 + t.weight ctx.w) →
      subR ≤ 31 →
      CDCDfsBound ctx.ValMax ((dfs'.1.1, w1, 0, 0), dfs'.2) →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI sG' sO' sW' →
      let sc' : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
        scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, subR)
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true contFuel
        (ctx.params, (30, l, cL, sL, nC, nS, g, cI), sc', chk,
          ((dfs'.1.1, w1, 0, 0), dfs'.2), sI, sG', sO', sW') stk ∧
      (circuitDCQM B).acceptCount input contFuel
        (ctx.params, (30, l, cL, sL, nC, nS, g, cI), sc', chk,
          ((dfs'.1.1, w1, 0, 0), dfs'.2), sI, sG', sO', sW') stk = K w1) →
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true
      (nodeBudget (ctx.C.layer u) * dfsStepUnit ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight +
        contFuel)
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk ∧
    (circuitDCQM B).acceptCount input
      (nodeBudget (ctx.C.layer u) * dfsStepUnit ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight +
        contFuel)
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk =
    proofTreeSum ctx.C u fun t => K (w0 + t.weight ctx.w)

private theorem dfsNode_leaf_case
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input) :
    DfsSpecAt ctx 0 := by
  have h27 : 27 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h22 : 22 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  set stepU := dfsStepUnit ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight
  intro l cL sL nC nS g cI scan chk u w0 bi bv gL gT g1 g2 wA sI sG sO sW stk contFuel K
    hlu hw0 hL hS hC hD hSub hCont
  have hlu0 : ctx.C.layer u = 0 := by omega
  obtain ⟨b, hb⟩ := ctx.hnorm.leaf_of_layer_zero hlu0
  set tagB : ℕ := if b then 1 else 0
  have hgt : gateKindTuple ctx.C u = (0, tagB, 0, 0) := by
    rw [gateKindTuple_eq]; rw [hb, hlu0]; cases b <;> rfl
  have htagB : tagB ≤ ctx.ValMax := by dsimp only [tagB]; split_ifs <;> omega
  have hD27 : CDCDfsBound ctx.ValMax ((u.val, w0, bi, bv), (0, tagB, 0, 0, ctx.w u)) :=
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, Nat.zero_le _, htagB, Nat.zero_le _, Nat.zero_le _,
      (ctx.hw_le u).trans ctx.hValW⟩
  have hS27 : CDCScanBound ctx.ValMax (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1,
      scan.2.2.2.2.1, scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, 27) :=
    ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, h27⟩
  obtain ⟨hB16, hA16⟩ := dfsNode_fetch_spec ctx (f27 := contFuel + 2) hgt (Nat.zero_le _) htagB
    (Nat.zero_le _) (Nat.zero_le _) hL hS hC hD hSub
    (target := proofTreeSum ctx.C u fun t => K (w0 + t.weight ctx.w)) fun sG1 sW1 hlenG hlenW => by
    intro sc27
    have hsz27 := ctx.state_len_le (lay := (27, l, cL, sL, nC, nS, g, cI))
      ⟨h27, hL.2⟩ hS27 hC hD27 ⟨hSub.1, hlenG, hSub.2.2.1, hlenW⟩
    have hact27 : (circuitDCQM B).action
        (ctx.params, (27, l, cL, sL, nC, nS, g, cI), sc27, chk,
          ((u.val, w0, bi, bv), (0, tagB, 0, 0, ctx.w u)), sI, sG1, sO, sW1) = .nop := by
      simp [circuitDCQM_action, CDCCtx.params_eq]
    cases b
    · have hnxt27 : (circuitDCQM B).next
          ((ctx.params, (27, l, cL, sL, nC, nS, g, cI), sc27, chk,
            ((u.val, w0, bi, bv), (0, tagB, 0, 0, ctx.w u)), sI, sG1, sO, sW1), none) =
          (ctx.params, (22, l, cL, sL, nC, nS, g, cI), sc27, chk,
            ((u.val, w0, bi, bv), (0, tagB, 0, 0, ctx.w u)), sI, sG1, sO, sW1) := by
        simp [circuitDCQM_next, CDCCtx.params_eq, tagB]
      have hsz22 := ctx.state_len_le (lay := (22, l, cL, sL, nC, nS, g, cI))
        ⟨h22, hL.2⟩ hS27 hC hD27 ⟨hSub.1, hlenG, hSub.2.2.1, hlenW⟩
      have hact22 : (circuitDCQM B).action
          (ctx.params, (22, l, cL, sL, nC, nS, g, cI), sc27, chk,
            ((u.val, w0, bi, bv), (0, tagB, 0, 0, ctx.w u)), sI, sG1, sO, sW1) = .emitReject := by
        simp [circuitDCQM_action, CDCCtx.params_eq]
      refine ⟨.nop hsz27 hact27 (by rw [hnxt27]; exact .emitReject hsz22 hact22), ?_⟩
      simp only [StackNondetQM.acceptCount_succ, hact27, hnxt27, hact22, proofTreeSum_leaf_false hb]
    · have hnxt27 : (circuitDCQM B).next
          ((ctx.params, (27, l, cL, sL, nC, nS, g, cI), sc27, chk,
            ((u.val, w0, bi, bv), (0, tagB, 0, 0, ctx.w u)), sI, sG1, sO, sW1), none) =
          (ctx.params, (30, l, cL, sL, nC, nS, g, cI), sc27, chk,
            ((u.val, w0 + ctx.w u, 0, 0), (0, tagB, 0, 0, ctx.w u)), sI, sG1, sO, sW1) := by
        simp [circuitDCQM_next, CDCCtx.params_eq, tagB]
      have hw1_le : w0 + ctx.w u ≤ w0 + nodeBudget (ctx.C.layer u) * ctx.Wmax := by
        rw [hlu0, nodeBudget_zero, one_mul]; exact Nat.add_le_add_left (ctx.hw_le u) w0
      have hD30 : CDCDfsBound ctx.ValMax
          ((u.val, w0 + ctx.w u, 0, 0), (0, tagB, 0, 0, ctx.w u)) :=
        ⟨hD.1, hw1_le.trans hw0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, htagB,
          Nat.zero_le _, Nat.zero_le _, (ctx.hw_le u).trans ctx.hValW⟩
      obtain ⟨hBc, hAc⟩ := hCont (w0 + ctx.w u) 27
        ((u.val, w0 + ctx.w u, 0, 0), (0, tagB, 0, 0, ctx.w u)) sG1 sO sW1
        ⟨.leaf hb, rfl⟩ (by omega) hD30 ⟨hSub.1, hlenG, hSub.2.2.1, hlenW⟩
      refine ⟨.nop hsz27 hact27 (by rw [hnxt27]; exact hBc.mono_fuel (by omega)), ?_⟩
      rw [show contFuel + 2 = (contFuel + 1) + 1 by omega,
        acceptCount_nop _ _ _ hact27, hnxt27, proofTreeSum_leaf_true hb]
      exact (hBc.acceptCount_eq_of_le (by omega)).trans hAc
  have hfuelLe : ctx.tGate + ctx.tWeight + 4 + (contFuel + 2) ≤
      nodeBudget (ctx.C.layer u) * stepU + contFuel := by
    rw [hlu0, nodeBudget_zero, one_mul]; dsimp only [stepU]; rw [dfsStepUnit_eq]; omega
  exact ⟨hB16.mono_fuel hfuelLe, (hB16.acceptCount_eq_of_le hfuelLe).trans hA16⟩

private theorem dfsNode_step27_nop
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {l cL sL nC nS g cI : ℕ} {sc27 : CDCScan} {chk : CDCChk}
    {dfs27 dfsNext : CDCDfs} {layNext fuel target : ℕ}
    {sI : SInit} {sG1 : SGate} {sO : SOr} {sW1 : SWeight} {stk : List Bool}
    (hL27 : CDCLayBound ctx.ValMax (27, l, cL, sL, nC, nS, g, cI))
    (hS27 : CDCScanBound ctx.ValMax sc27) (hC : CDCChkBound ctx.ValMax chk)
    (hD27 : CDCDfsBound ctx.ValMax dfs27)
    (hSub1 : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG1 sO sW1)
    (hact : (circuitDCQM B).action
      (ctx.params, (27, l, cL, sL, nC, nS, g, cI), sc27, chk, dfs27, sI, sG1, sO, sW1) = .nop)
    (hnxt : (circuitDCQM B).next
      ((ctx.params, (27, l, cL, sL, nC, nS, g, cI), sc27, chk, dfs27, sI, sG1, sO, sW1), none) =
      (ctx.params, (layNext, l, cL, sL, nC, nS, g, cI), sc27, chk, dfsNext, sI, sG1, sO, sW1))
    (hB : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true fuel
      (ctx.params, (layNext, l, cL, sL, nC, nS, g, cI), sc27, chk, dfsNext, sI, sG1, sO, sW1) stk)
    (hA : (circuitDCQM B).acceptCount input fuel
      (ctx.params, (layNext, l, cL, sL, nC, nS, g, cI), sc27, chk, dfsNext, sI, sG1, sO, sW1)
      stk = target) :
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true (fuel + 1)
      (ctx.params, (27, l, cL, sL, nC, nS, g, cI), sc27, chk, dfs27, sI, sG1, sO, sW1) stk ∧
    (circuitDCQM B).acceptCount input (fuel + 1)
      (ctx.params, (27, l, cL, sL, nC, nS, g, cI), sc27, chk, dfs27, sI, sG1, sO, sW1) stk =
    target := by
  have hsz27 := ctx.state_len_le hL27 hS27 hC hD27 hSub1
  refine ⟨.nop hsz27 hact (by rw [hnxt]; exact hB), ?_⟩
  rw [acceptCount_nop _ _ _ hact, hnxt, hA]

private theorem dfsNode_andUnary_case
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {d : ℕ} (ih : DfsSpecAt ctx d) (hEvenD : Even d)
    {l cL sL nC nS g cI : ℕ} {scan : CDCScan} {chk : CDCChk}
    {u c : Fin ctx.N} {w0 bi bv gL gT g1 g2 wA : ℕ}
    {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight} {stk : List Bool}
    {contFuel : ℕ} (K : ℕ → ℕ)
    (hluEq : ctx.C.layer u = d + 1) (hk : ctx.C.kind u = .and (.unary c))
    (hw0 : w0 + nodeBudget (ctx.C.layer u) * ctx.Wmax ≤ ctx.ValMax)
    (hL : CDCLayBound ctx.ValMax (16, l, cL, sL, nC, nS, g, cI))
    (hS : CDCScanBound ctx.ValMax scan) (hC : CDCChkBound ctx.ValMax chk)
    (hD : CDCDfsBound ctx.ValMax ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)))
    (hSub : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW)
    (hCont : ∀ (w1 : ℕ) (subR : ℕ) (dfs' : CDCDfs) (sG' : SGate) (sO' : SOr) (sW' : SWeight),
      (∃ t : ProofTree ctx.C u, w1 = w0 + t.weight ctx.w) →
      subR ≤ 31 →
      CDCDfsBound ctx.ValMax ((dfs'.1.1, w1, 0, 0), dfs'.2) →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI sG' sO' sW' →
      let sc' : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
        scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, subR)
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true contFuel
        (ctx.params, (30, l, cL, sL, nC, nS, g, cI), sc', chk,
          ((dfs'.1.1, w1, 0, 0), dfs'.2), sI, sG', sO', sW') stk ∧
      (circuitDCQM B).acceptCount input contFuel
        (ctx.params, (30, l, cL, sL, nC, nS, g, cI), sc', chk,
          ((dfs'.1.1, w1, 0, 0), dfs'.2), sI, sG', sO', sW') stk = K w1) :
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true
      (nodeBudget (ctx.C.layer u) * dfsStepUnit ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight +
        contFuel)
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk ∧
    (circuitDCQM B).acceptCount input
      (nodeBudget (ctx.C.layer u) * dfsStepUnit ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight +
        contFuel)
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk =
    proofTreeSum ctx.C u fun t => K (w0 + t.weight ctx.w) := by
  have h27 : 27 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h2Val : 2 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  set stepU := dfsStepUnit ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight
  have huLayVal : ctx.C.layer u ≤ ctx.ValMax := (ctx.hlayer_le u).trans ctx.hValLay
  have hnbU : nodeBudget (ctx.C.layer u) = 2 * nodeBudget d + 1 := by
    rw [hluEq, nodeBudget_succ_even hEvenD]
  have hlc : ctx.C.layer c = d := by have := ctx.C.layer_andUnary hk; omega
  have hgt : gateKindTuple ctx.C u = (ctx.C.layer u, 2, c.val, 0) := by
    rw [gateKindTuple_eq]; rw [hk]
  have hcVal : c.val ≤ ctx.ValMax := c.isLt.le.trans ctx.hValN
  have hS27 : CDCScanBound ctx.ValMax (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1,
      scan.2.2.2.2.1, scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, 27) :=
    ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, h27⟩
  have hD27 : CDCDfsBound ctx.ValMax
      ((u.val, w0, bi, bv), (ctx.C.layer u, 2, c.val, 0, ctx.w u)) :=
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, huLayVal, h2Val, hcVal, Nat.zero_le _,
      (ctx.hw_le u).trans ctx.hValW⟩
  obtain ⟨hB16, hA16⟩ := dfsNode_fetch_spec ctx
    (f27 := nodeBudget (ctx.C.layer c) * stepU + contFuel + 1) hgt huLayVal h2Val hcVal
    (Nat.zero_le _) hL hS hC hD hSub
    (target := proofTreeSum ctx.C u fun t => K (w0 + t.weight ctx.w))
    fun sG1 sW1 hlenG hlenW => by
    intro sc27
    have hwChild : w0 + ctx.w u + nodeBudget (ctx.C.layer c) * ctx.Wmax ≤
        w0 + nodeBudget (ctx.C.layer u) * ctx.Wmax := by
      rw [hlc, hnbU]; have := ctx.hw_le u; nlinarith [nodeBudget_pos d]
    have hDc : CDCDfsBound ctx.ValMax
        ((c.val, w0 + ctx.w u, 0, 0), (ctx.C.layer u, 2, c.val, 0, ctx.w u)) :=
      ⟨hcVal, (Nat.le_add_right _ _).trans (hwChild.trans hw0), Nat.zero_le _, Nat.zero_le _,
        huLayVal, h2Val, hcVal, Nat.zero_le _, (ctx.hw_le u).trans ctx.hValW⟩
    obtain ⟨hBc, hAc⟩ := ih K (u := c) (w0 := w0 + ctx.w u) (scan := sc27)
      hlc.le (hwChild.trans hw0) hL hS27 hC hDc ⟨hSub.1, hlenG, hSub.2.2.1, hlenW⟩
      (fun w1 subR dfs' sG' sO' sW' ⟨sub, hw1⟩ hsubR hD' hSub' =>
        hCont w1 subR dfs' sG' sO' sW'
          ⟨.andUnary hk sub, by simp only [ProofTree.weight, hw1, Nat.add_assoc]⟩
          hsubR hD' hSub')
    exact dfsNode_step27_nop ctx ⟨h27, hL.2⟩ hS27 hC hD27 ⟨hSub.1, hlenG, hSub.2.2.1, hlenW⟩
      (by simp [circuitDCQM_action, CDCCtx.params_eq]) (by simp [circuitDCQM_next,
        CDCCtx.params_eq]) hBc
      (hAc.trans (by
        rw [proofTreeSum_andUnary hk]
        exact proofTreeSum_congr fun sub => by simp only [ProofTree.weight, Nat.add_assoc]))
  have hfuelLe : ctx.tGate + ctx.tWeight + 4 +
      (nodeBudget (ctx.C.layer c) * stepU + contFuel + 1) ≤
      nodeBudget (ctx.C.layer u) * stepU + contFuel := by
    rw [hlc, hnbU]; dsimp only [stepU]; rw [dfsStepUnit_eq]
    have := nodeBudget_pos d; nlinarith
  exact ⟨hB16.mono_fuel hfuelLe, (hB16.acceptCount_eq_of_le hfuelLe).trans hA16⟩

private theorem dfsNode_andBinary_case
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {d : ℕ} (ih : DfsSpecAt ctx d) (hEvenD : Even d)
    {l cL sL nC nS g cI : ℕ} {scan : CDCScan} {chk : CDCChk}
    {u c1 c2 : Fin ctx.N} {w0 bi bv gL gT g1 g2 wA : ℕ}
    {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight} {stk : List Bool}
    {contFuel : ℕ} (K : ℕ → ℕ)
    (hluEq : ctx.C.layer u = d + 1) (hk : ctx.C.kind u = .and (.binary c1 c2))
    (hw0 : w0 + nodeBudget (ctx.C.layer u) * ctx.Wmax ≤ ctx.ValMax)
    (hL : CDCLayBound ctx.ValMax (16, l, cL, sL, nC, nS, g, cI))
    (hS : CDCScanBound ctx.ValMax scan) (hC : CDCChkBound ctx.ValMax chk)
    (hD : CDCDfsBound ctx.ValMax ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)))
    (hSub : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW)
    (hCont : ∀ (w1 : ℕ) (subR : ℕ) (dfs' : CDCDfs) (sG' : SGate) (sO' : SOr) (sW' : SWeight),
      (∃ t : ProofTree ctx.C u, w1 = w0 + t.weight ctx.w) →
      subR ≤ 31 →
      CDCDfsBound ctx.ValMax ((dfs'.1.1, w1, 0, 0), dfs'.2) →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI sG' sO' sW' →
      let sc' : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
        scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, subR)
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true contFuel
        (ctx.params, (30, l, cL, sL, nC, nS, g, cI), sc', chk,
          ((dfs'.1.1, w1, 0, 0), dfs'.2), sI, sG', sO', sW') stk ∧
      (circuitDCQM B).acceptCount input contFuel
        (ctx.params, (30, l, cL, sL, nC, nS, g, cI), sc', chk,
          ((dfs'.1.1, w1, 0, 0), dfs'.2), sI, sG', sO', sW') stk = K w1) :
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true
      (nodeBudget (ctx.C.layer u) * dfsStepUnit ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight +
        contFuel)
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk ∧
    (circuitDCQM B).acceptCount input
      (nodeBudget (ctx.C.layer u) * dfsStepUnit ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight +
        contFuel)
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk =
    proofTreeSum ctx.C u fun t => K (w0 + t.weight ctx.w) := by
  have h31 : 31 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h30 : 30 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h28 : 28 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h27 : 27 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h3Val : 3 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have hbitsLe : ctx.bitsN ≤ ctx.ValMax := Nat.lt_two_pow_self.le.trans ctx.hValPow
  set stepU := dfsStepUnit ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight
  have huLayVal : ctx.C.layer u ≤ ctx.ValMax := (ctx.hlayer_le u).trans ctx.hValLay
  have hnbU : nodeBudget (ctx.C.layer u) = 2 * nodeBudget d + 1 := by
    rw [hluEq, nodeBudget_succ_even hEvenD]
  have hlr := ctx.C.layer_andBinary hk
  have hlc1 : ctx.C.layer c1 = d := by omega
  have hlc2 : ctx.C.layer c2 = d := by omega
  have hgt : gateKindTuple ctx.C u = (ctx.C.layer u, 3, c1.val, c2.val) := by
    rw [gateKindTuple_eq]; rw [hk]
  have hc1Val : c1.val ≤ ctx.ValMax := c1.isLt.le.trans ctx.hValN
  have hc2Val : c2.val ≤ ctx.ValMax := c2.isLt.le.trans ctx.hValN
  have hS27 : CDCScanBound ctx.ValMax (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1,
      scan.2.2.2.2.1, scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, 27) :=
    ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, h27⟩
  have hD27 : CDCDfsBound ctx.ValMax
      ((u.val, w0, bi, bv), (ctx.C.layer u, 3, c1.val, c2.val, ctx.w u)) :=
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, huLayVal, h3Val, hc1Val, hc2Val,
      (ctx.hw_le u).trans ctx.hValW⟩
  set fuelAfterC1 : ℕ :=
    (ctx.bitsN + 1) + (nodeBudget (ctx.C.layer c2) * stepU + contFuel)
  obtain ⟨hB16, hA16⟩ := dfsNode_fetch_spec ctx
    (f27 := ctx.bitsN + 1 + (nodeBudget (ctx.C.layer c1) * stepU + fuelAfterC1) + 1)
    hgt huLayVal h3Val hc1Val hc2Val hL hS hC hD hSub
    (target := proofTreeSum ctx.C u fun t => K (w0 + t.weight ctx.w))
    fun sG1 sW1 hlenG hlenW => by
    intro sc27
    let K1 : ℕ → ℕ := fun w1 => proofTreeSum ctx.C c2 fun t2 => K (w1 + t2.weight ctx.w)
    have hwC1 : w0 + ctx.w u + nodeBudget (ctx.C.layer c1) * ctx.Wmax ≤
        w0 + nodeBudget (ctx.C.layer u) * ctx.Wmax := by
      rw [hlc1, hnbU]; have := ctx.hw_le u; nlinarith [nodeBudget_pos d]
    have hwC12 : ∀ w1, w1 ≤ w0 + ctx.w u + nodeBudget (ctx.C.layer c1) * ctx.Wmax →
        w1 + nodeBudget (ctx.C.layer c2) * ctx.Wmax ≤
          w0 + nodeBudget (ctx.C.layer u) * ctx.Wmax := fun w1 hw1 => by
      rw [hlc1] at hw1; rw [hlc2, hnbU]; have := ctx.hw_le u; nlinarith
    have hContC1 : ∀ (w1 : ℕ) (subR : ℕ) (dfs' : CDCDfs) (sG' : SGate) (sO' : SOr)
        (sW' : SWeight),
        (∃ t1 : ProofTree ctx.C c1, w1 = w0 + ctx.w u + t1.weight ctx.w) →
        subR ≤ 31 →
        CDCDfsBound ctx.ValMax ((dfs'.1.1, w1, 0, 0), dfs'.2) →
        CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
          sI sG' sO' sW' →
        let sc' : CDCScan := (sc27.1, sc27.2.1, sc27.2.2.1, sc27.2.2.2.1, sc27.2.2.2.2.1,
          sc27.2.2.2.2.2.1, sc27.2.2.2.2.2.2.1, subR)
        (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
          ctx.Smax ctx.PosMax true fuelAfterC1
          (ctx.params, (30, l, cL, sL, nC, nS, g, cI), sc', chk,
            ((dfs'.1.1, w1, 0, 0), dfs'.2), sI, sG', sO', sW')
          (pushNatBits ctx.bitsN c2.val ++ stk) ∧
        (circuitDCQM B).acceptCount input fuelAfterC1
          (ctx.params, (30, l, cL, sL, nC, nS, g, cI), sc', chk,
            ((dfs'.1.1, w1, 0, 0), dfs'.2), sI, sG', sO', sW')
          (pushNatBits ctx.bitsN c2.val ++ stk) = K1 w1 := by
      intro w1 subR dfs' sG' sO' sW' ⟨t1, ht1⟩ hsubR hD' hSub' sc'
      have hw1 : w1 ≤ w0 + ctx.w u + nodeBudget (ctx.C.layer c1) * ctx.Wmax := by
        rw [ht1]
        exact Nat.add_le_add_left (proofTree_weight_le_nodeBudget ctx.hnorm ctx.hw_le t1) _
      have hS' : CDCScanBound ctx.ValMax sc' :=
        ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hsubR.trans h31⟩
      have hfold : (pushNatBits ctx.bitsN c2.val).foldl
          (fun a b => 2 * a + if b then 1 else 0) 0 = c2.val := by
        rw [pushNatBits_foldl, zero_mul, zero_add]
        exact Nat.mod_eq_of_lt (c2.isLt.trans_le ctx.hN_le_pow)
      have hDc2 : CDCDfsBound ctx.ValMax ((c2.val, w1, 0, 0), dfs'.2) :=
        ⟨hc2Val, hD'.2.1, Nat.zero_le _, Nat.zero_le _, hD'.2.2.2.2⟩
      obtain ⟨hBc2, hAc2⟩ := ih K (u := c2) (w0 := w1) (scan := sc')
        hlc2.le ((hwC12 w1 hw1).trans hw0) hL hS' hC hDc2 hSub'
        (fun w2 subR2 dfs2 sG2 sO2 sW2 ⟨t2, ht2⟩ hsubR2 hD2 hSub2 =>
          hCont w2 subR2 dfs2 sG2 sO2 sW2
            ⟨.andBinary hk t1 t2, by simp only [ProofTree.weight, ht2, ht1, Nat.add_assoc]⟩
            hsubR2 hD2 hSub2)
      obtain ⟨hBpop, hApop⟩ := popGate_run ctx ⟨h30, hL.2⟩ hS' hC hSub'
        hD'.1 hD'.2.1 hD'.2.2.2.2.1 hD'.2.2.2.2.2.1 hD'.2.2.2.2.2.2.1
        hD'.2.2.2.2.2.2.2.1 hD'.2.2.2.2.2.2.2.2 (pushNatBits ctx.bitsN c2.val) 0 0 stk
        (nodeBudget (ctx.C.layer c2) * stepU + contFuel)
        (by rw [zero_add, pushNatBits_length]) (by simp)
        (by rw [hfold]; exact hBc2)
      rw [pushNatBits_length] at hBpop hApop
      rw [hfold] at hApop
      exact ⟨hBpop, hApop.trans hAc2⟩
    have hDc1 : CDCDfsBound ctx.ValMax
        ((c1.val, w0 + ctx.w u, ctx.bitsN, c2.val / 2 ^ ctx.bitsN),
          (ctx.C.layer u, 3, c1.val, c2.val, ctx.w u)) :=
      ⟨hc1Val, (Nat.le_add_right _ _).trans (hwC1.trans hw0), hbitsLe,
        (Nat.div_le_self _ _).trans hc2Val, huLayVal, h3Val, hc1Val, hc2Val,
        (ctx.hw_le u).trans ctx.hValW⟩
    obtain ⟨hBc1, hAc1⟩ := ih K1 (u := c1) (w0 := w0 + ctx.w u) (scan := sc27)
      (stk := pushNatBits ctx.bitsN c2.val ++ stk) (contFuel := fuelAfterC1)
      hlc1.le (hwC1.trans hw0) hL hS27 hC hDc1 ⟨hSub.1, hlenG, hSub.2.2.1, hlenW⟩ hContC1
    obtain ⟨hBpush, hApush⟩ := pushGate_run ctx ⟨h28, hL.2⟩ hS27 hC
      ⟨hSub.1, hlenG, hSub.2.2.1, hlenW⟩ hc1Val
      ((Nat.le_add_right _ _).trans (hwC1.trans hw0)) huLayVal h3Val hc1Val hc2Val
      ((ctx.hw_le u).trans ctx.hValW) ctx.bitsN 0 c2.val stk
      (nodeBudget (ctx.C.layer c1) * stepU + fuelAfterC1) (zero_add _) hc2Val hBc1
    exact dfsNode_step27_nop ctx ⟨h27, hL.2⟩ hS27 hC hD27 ⟨hSub.1, hlenG, hSub.2.2.1, hlenW⟩
      (by simp [circuitDCQM_action, CDCCtx.params_eq]) (by simp [circuitDCQM_next,
        CDCCtx.params_eq]) hBpush
      (by
        rw [hApush, hAc1, proofTreeSum_andBinary hk]
        exact proofTreeSum_congr fun t1 => proofTreeSum_congr fun t2 => by
          simp only [ProofTree.weight, Nat.add_assoc])
  have hfuelLe : ctx.tGate + ctx.tWeight + 4 +
      (ctx.bitsN + 1 + (nodeBudget (ctx.C.layer c1) * stepU + fuelAfterC1) + 1) ≤
      nodeBudget (ctx.C.layer u) * stepU + contFuel := by
    dsimp only [fuelAfterC1]
    rw [hlc1, hlc2, hnbU]; dsimp only [stepU]; rw [dfsStepUnit_eq]; ring_nf; omega
  exact ⟨hB16.mono_fuel hfuelLe, (hB16.acceptCount_eq_of_le hfuelLe).trans hA16⟩

private theorem dfsNode_or_case
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {d : ℕ} (ih : DfsSpecAt ctx d) (hOddD : Odd d)
    {l cL sL nC nS g cI : ℕ} {scan : CDCScan} {chk : CDCChk}
    {u : Fin ctx.N} {w0 bi bv gL gT g1 g2 wA : ℕ}
    {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight} {stk : List Bool}
    {contFuel : ℕ} (K : ℕ → ℕ)
    (hluEq : ctx.C.layer u = d + 1)
    (hw0 : w0 + nodeBudget (ctx.C.layer u) * ctx.Wmax ≤ ctx.ValMax)
    (hL : CDCLayBound ctx.ValMax (16, l, cL, sL, nC, nS, g, cI))
    (hS : CDCScanBound ctx.ValMax scan) (hC : CDCChkBound ctx.ValMax chk)
    (hD : CDCDfsBound ctx.ValMax ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)))
    (hSub : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW)
    (hCont : ∀ (w1 : ℕ) (subR : ℕ) (dfs' : CDCDfs) (sG' : SGate) (sO' : SOr) (sW' : SWeight),
      (∃ t : ProofTree ctx.C u, w1 = w0 + t.weight ctx.w) →
      subR ≤ 31 →
      CDCDfsBound ctx.ValMax ((dfs'.1.1, w1, 0, 0), dfs'.2) →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI sG' sO' sW' →
      let sc' : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
        scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, subR)
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true contFuel
        (ctx.params, (30, l, cL, sL, nC, nS, g, cI), sc', chk,
          ((dfs'.1.1, w1, 0, 0), dfs'.2), sI, sG', sO', sW') stk ∧
      (circuitDCQM B).acceptCount input contFuel
        (ctx.params, (30, l, cL, sL, nC, nS, g, cI), sc', chk,
          ((dfs'.1.1, w1, 0, 0), dfs'.2), sI, sG', sO', sW') stk = K w1) :
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true
      (nodeBudget (ctx.C.layer u) * dfsStepUnit ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight +
        contFuel)
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk ∧
    (circuitDCQM B).acceptCount input
      (nodeBudget (ctx.C.layer u) * dfsStepUnit ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight +
        contFuel)
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk =
    proofTreeSum ctx.C u fun t => K (w0 + t.weight ctx.w) := by
  classical
  have h31 : 31 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h29 : 29 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h27 : 27 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h4Val : 4 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h1Val : 1 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  set stepU := dfsStepUnit ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight
  have huLayVal : ctx.C.layer u ≤ ctx.ValMax := (ctx.hlayer_le u).trans ctx.hValLay
  have hposU : 0 < ctx.C.layer u := by omega
  have hEvU : Even (ctx.C.layer u) := by rcases hOddD with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
  have hk : ctx.C.kind u = .or := ctx.hnorm.or_of_pos_even hposU hEvU
  have hnbU : nodeBudget (ctx.C.layer u) = nodeBudget d + 1 := by
    rw [hluEq, nodeBudget_succ_odd hOddD]
  have hgt : gateKindTuple ctx.C u = (ctx.C.layer u, 4, 0, 0) := by
    rw [gateKindTuple_eq]; rw [hk]
  have hS27 : CDCScanBound ctx.ValMax (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1,
      scan.2.2.2.2.1, scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, 27) :=
    ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, h27⟩
  have hD27 : CDCDfsBound ctx.ValMax
      ((u.val, w0, bi, bv), (ctx.C.layer u, 4, 0, 0, ctx.w u)) :=
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, huLayVal, h4Val, Nat.zero_le _, Nat.zero_le _,
      (ctx.hw_le u).trans ctx.hValW⟩
  obtain ⟨hB16, hA16⟩ := dfsNode_fetch_spec ctx
    (f27 := ctx.bitsN + (ctx.tOr + 4) + (nodeBudget d * stepU + contFuel) + 1)
    hgt huLayVal h4Val (Nat.zero_le _) (Nat.zero_le _) hL hS hC hD hSub
    (target := proofTreeSum ctx.C u fun t => K (w0 + t.weight ctx.w))
    fun sG1 sW1 hlenG hlenW => by
    intro sc27
    set sc31 : CDCScan := (sc27.1, sc27.2.1, sc27.2.2.1, sc27.2.2.2.1, sc27.2.2.2.2.1,
      sc27.2.2.2.2.2.1, sc27.2.2.2.2.2.2.1, 31)
    have hS31 : CDCScanBound ctx.ValMax sc31 := ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, h31⟩
    have hwChild : w0 + ctx.w u + nodeBudget d * ctx.Wmax ≤
        w0 + nodeBudget (ctx.C.layer u) * ctx.Wmax := by
      rw [hnbU]; have := ctx.hw_le u; nlinarith
    let Kchild : Fin ctx.N → ℕ := fun c => proofTreeSum ctx.C c fun sub =>
      K (w0 + ctx.w u + sub.weight ctx.w)
    have hChild : ∀ c : Fin ctx.N, ctx.C.orChild u c →
        ∀ sO' : SOr, (encO sO').length ≤ ctx.subOMax →
          (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
            ctx.Smax ctx.PosMax true (nodeBudget d * stepU + contFuel)
            (ctx.params, (16, l, cL, sL, nC, nS, g, cI), sc31, chk,
              ((c.val, w0 + ctx.w u, 0, 0), (ctx.C.layer u, 4, 0, 0, 1)),
              sI, sG1, sO', sW1) stk ∧
          (circuitDCQM B).acceptCount input (nodeBudget d * stepU + contFuel)
            (ctx.params, (16, l, cL, sL, nC, nS, g, cI), sc31, chk,
              ((c.val, w0 + ctx.w u, 0, 0), (ctx.C.layer u, 4, 0, 0, 1)),
              sI, sG1, sO', sW1) stk = Kchild c := by
      intro c hch sO' hsO'
      have hlc : ctx.C.layer c = d := by have := ctx.C.layer_orChild hk hch; omega
      have hDc : CDCDfsBound ctx.ValMax
          ((c.val, w0 + ctx.w u, 0, 0), (ctx.C.layer u, 4, 0, 0, 1)) :=
        ⟨c.isLt.le.trans ctx.hValN, (Nat.le_add_right _ _).trans (hwChild.trans hw0),
          Nat.zero_le _, Nat.zero_le _, huLayVal, h4Val, Nat.zero_le _, Nat.zero_le _, h1Val⟩
      obtain ⟨hBc, hAc⟩ := ih K (u := c) (w0 := w0 + ctx.w u) (scan := sc31)
        hlc.le (by rw [hlc]; exact hwChild.trans hw0) hL hS31 hC hDc
        ⟨hSub.1, hlenG, hsO', hlenW⟩
        (fun w1 subR dfs' sG' sO'' sW' ⟨sub, hw1⟩ hsubR hD' hSub' =>
          hCont w1 subR dfs' sG' sO'' sW'
            ⟨.orChoice hk hch sub, by simp only [ProofTree.weight, hw1, Nat.add_assoc]⟩
            hsubR hD' hSub')
      rw [hlc] at hBc hAc
      exact ⟨hBc, hAc⟩
    obtain ⟨hBor, hAor⟩ := guessOr_run ctx ⟨h29, hL.2⟩ hS27 hC
      ⟨hSub.1, hlenG, hSub.2.2.1, hlenW⟩
      ((Nat.le_add_right _ _).trans (hwChild.trans hw0))
      huLayVal h4Val (Nat.zero_le _) (Nat.zero_le _) ((ctx.hw_le u).trans ctx.hValW)
      Kchild hChild ctx.bitsN 0 0 (zero_add _) (by simp)
    refine dfsNode_step27_nop ctx ⟨h27, hL.2⟩ hS27 hC hD27 ⟨hSub.1, hlenG, hSub.2.2.1, hlenW⟩
      (by simp [circuitDCQM_action, CDCCtx.params_eq]) (by simp [circuitDCQM_next,
        CDCCtx.params_eq]) hBor ?_
    rw [hAor]
    simp only [zero_mul, zero_add]
    have hsumEq :
        (∑ j ∈ Finset.range (2 ^ ctx.bitsN),
          if h : j < ctx.N then
            if ctx.C.orChild u ⟨j, h⟩ then Kchild ⟨j, h⟩ else 0 else 0) =
        ∑ c : Fin ctx.N, if h : ctx.C.orChild u c then
          proofTreeSum ctx.C c fun sub => K (w0 + (ProofTree.orChoice hk h sub).weight ctx.w)
        else 0 := by
      rw [← Finset.sum_subset (s₁ := Finset.range ctx.N)
        (Finset.range_mono ctx.hN_le_pow)
        (fun j _ hj => by
          have hge : ¬ j < ctx.N := by simp only [Finset.mem_range] at hj; omega
          simp [hge])]
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [c.isLt, ↓reduceDIte]
      by_cases hch : ctx.C.orChild u c
      · simp only [hch, ↓reduceDIte, ↓reduceIte, Kchild, ProofTree.weight]
        exact proofTreeSum_congr fun sub => by rw [Nat.add_assoc]
      · simp only [hch, ↓reduceDIte, ↓reduceIte]
    rw [hsumEq, proofTreeSum_or hk (fun t => K (w0 + t.weight ctx.w))]
  have hfuelLe : ctx.tGate + ctx.tWeight + 4 +
      (ctx.bitsN + (ctx.tOr + 4) + (nodeBudget d * stepU + contFuel) + 1) ≤
      nodeBudget (ctx.C.layer u) * stepU + contFuel := by
    rw [hnbU]; dsimp only [stepU]; rw [dfsStepUnit_eq]; ring_nf; omega
  exact ⟨hB16.mono_fuel hfuelLe, (hB16.acceptCount_eq_of_le hfuelLe).trans hA16⟩

/-- **Core stack-DFS specification (`phase = 16`)**: starting at gate `u` (`C.layer u ≤ d`) with
accumulated weight `w0` and arbitrary pending stack `stk`, `circuitDCQM` explores every proof tree
`t : ProofTree C u`, hands `w0 + t.weight w` to `phase = 30` with the same stack `stk`, stays
within `nodeBudget (C.layer u) * dfsStepUnit + contFuel` steps, and satisfies
`acceptCount = proofTreeSum C u (fun t => K (w0 + t.weight w))`. -/
theorem dfsNode_spec (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    (d : ℕ) :
    ∀ {l cL sL nC nS g cI : ℕ} {scan : CDCScan} {chk : CDCChk}
      {u : Fin ctx.N} {w0 bi bv gL gT g1 g2 wA : ℕ}
      {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight} {stk : List Bool}
      {contFuel : ℕ} (K : ℕ → ℕ),
      ctx.C.layer u ≤ d →
      w0 + nodeBudget (ctx.C.layer u) * ctx.Wmax ≤ ctx.ValMax →
      CDCLayBound ctx.ValMax (16, l, cL, sL, nC, nS, g, cI) →
      CDCScanBound ctx.ValMax scan →
      CDCChkBound ctx.ValMax chk →
      CDCDfsBound ctx.ValMax ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)) →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI sG sO sW →
      (∀ (w1 : ℕ) (subR : ℕ) (dfs' : CDCDfs) (sG' : SGate) (sO' : SOr) (sW' : SWeight),
        (∃ t : ProofTree ctx.C u, w1 = w0 + t.weight ctx.w) →
        subR ≤ 31 →
        CDCDfsBound ctx.ValMax ((dfs'.1.1, w1, 0, 0), dfs'.2) →
        CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
          sI sG' sO' sW' →
        let sc' : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
          scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, subR)
        (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
          ctx.Smax ctx.PosMax true contFuel
          (ctx.params, (30, l, cL, sL, nC, nS, g, cI), sc', chk,
            ((dfs'.1.1, w1, 0, 0), dfs'.2), sI, sG', sO', sW') stk ∧
        (circuitDCQM B).acceptCount input contFuel
          (ctx.params, (30, l, cL, sL, nC, nS, g, cI), sc', chk,
            ((dfs'.1.1, w1, 0, 0), dfs'.2), sI, sG', sO', sW') stk = K w1) →
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true
        (nodeBudget (ctx.C.layer u) * dfsStepUnit ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight +
          contFuel)
        (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk ∧
      (circuitDCQM B).acceptCount input
        (nodeBudget (ctx.C.layer u) * dfsStepUnit ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight +
          contFuel)
        (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk =
      proofTreeSum ctx.C u fun t => K (w0 + t.weight ctx.w) := by
  induction d with
  | zero => exact dfsNode_leaf_case ctx
  | succ d ih =>
    intro l cL sL nC nS g cI scan chk u w0 bi bv gL gT g1 g2 wA sI sG sO sW stk contFuel K
      hlu hw0 hL hS hC hD hSub hCont
    by_cases hleD : ctx.C.layer u ≤ d
    · exact ih K hleD hw0 hL hS hC hD hSub hCont
    · have hluEq : ctx.C.layer u = d + 1 := by omega
      rcases Nat.even_or_odd d with hEvenD | hOddD
      · have hOddU : Odd (ctx.C.layer u) := by
          rcases hEvenD with ⟨m, hm⟩; exact ⟨m, by omega⟩
        obtain ⟨inp, hk⟩ := ctx.hnorm.and_of_odd hOddU
        cases inp with
        | unary c => exact dfsNode_andUnary_case ctx ih hEvenD K hluEq hk hw0 hL hS hC hD hSub hCont
        | binary c1 c2 =>
          exact dfsNode_andBinary_case ctx ih hEvenD K hluEq hk hw0 hL hS hC hD hSub hCont
      · exact dfsNode_or_case ctx ih hOddD K hluEq hw0 hL hS hC hD hSub hCont

end DFSProof

section CheckLayerProof

variable {E SInit SGate SOr SWeight : Type}
  {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
  {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
  {B : CircuitDCBackend E SInit SGate SOr SWeight} {input : List Bool}

theorem circuitLayerWeightSumPrefix_le {N : ℕ}
    (C : LayeredSemiUnboundedCircuit (Fin N)) (hnorm : C.InNormalForm)
    {w : Fin N → ℕ} {Wmax : ℕ} (hw : ∀ g, w g ≤ Wmax) (l : ℕ) {m : ℕ} (hm : m ≤ N) :
    circuitLayerWeightSumPrefix C w l m ≤ m * (nodeBudget l * Wmax) := by
  classical
  induction m with
  | zero => simp [circuitLayerWeightSumPrefix_zero]
  | succ m ih =>
    have hlt : m < N := by omega
    rw [circuitLayerWeightSumPrefix_succ C w l hlt]
    by_cases hmem : C.layer ⟨m, hlt⟩ = l ∧ C.Eval ⟨m, hlt⟩
    · simp only [hmem, and_self, ↓reduceIte]
      obtain ⟨t, ht⟩ := exists_proofTree_minTreeWeight C w hmem.2
      have hle := proofTree_weight_le_nodeBudget hnorm hw t
      rw [hmem.1, ht] at hle
      have := ih (by omega)
      rw [Nat.add_mul, one_mul]; omega
    · simp only [hmem, ↓reduceIte, add_zero]
      exact (ih (by omega)).trans (Nat.mul_le_mul_right _ (Nat.le_succ m))

theorem circuitLayerCountPrefix_le {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (l : ℕ) {m : ℕ} (hm : m ≤ N) : circuitLayerCountPrefix C l m ≤ m := by
  classical
  induction m with
  | zero => simp [circuitLayerCountPrefix_zero]
  | succ m ih =>
    have hlt : m < N := by omega
    rw [circuitLayerCountPrefix_succ C l hlt]
    have := ih (by omega)
    split_ifs <;> omega

/-- Bounds on the 4-tuple returned by `gateKindTuple`: layer equals `C.layer g`, tag `≤ 4`, and
both child indices are `< N`. -/
theorem gateKindTuple_bounds {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N)) (g : Fin N)
    {gl gt gc1 gc2 : ℕ} (hgt : gateKindTuple C g = (gl, gt, gc1, gc2)) :
    gl = C.layer g ∧ gt ≤ 4 ∧ gc1 < N ∧ gc2 < N := by
  have hNpos : 0 < N := Fin.pos g
  rw [gateKindTuple_eq] at hgt
  cases hk : C.kind g with
  | leaf b =>
    cases b <;> (simp only [hk, Prod.mk.injEq] at hgt; obtain ⟨rfl, rfl, rfl, rfl⟩ := hgt; omega)
  | and inp =>
    cases inp with
    | unary c =>
      simp only [hk, Prod.mk.injEq] at hgt
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hgt
      exact ⟨rfl, by decide, c.isLt, hNpos⟩
    | binary c1 c2 =>
      simp only [hk, Prod.mk.injEq] at hgt
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hgt
      exact ⟨rfl, by decide, c1.isLt, c2.isLt⟩
  | or =>
    simp only [hk, Prod.mk.injEq] at hgt
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hgt
    exact ⟨rfl, le_rfl, hNpos, hNpos⟩

/-- Inductive invariant for `CheckLayer` (`phase = 13`) at remaining count `rem`. -/
private def CheckLayerAt
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    (l nC nS g cI chkRet : ℕ) (scan : CDCScan) (qGate : Fin ctx.N)
    (contFuel K rem : ℕ) : Prop :=
  ∀ {v sC sS qW subR : ℕ} {qH : Bool} {dfs : CDCDfs}
    {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight},
    v + rem = ctx.N →
    sC ≤ circuitLayerCountPrefix ctx.C l v →
    (sC = circuitLayerCountPrefix ctx.C l v → circuitLayerWeightSumPrefix ctx.C ctx.w l v ≤ sS) →
    sS ≤ v * (nodeBudget l * ctx.Wmax) →
    (v ≤ qGate.val → qH = false ∧ qW = 0) →
    (qGate.val < v → sC = circuitLayerCountPrefix ctx.C l v →
      sS = circuitLayerWeightSumPrefix ctx.C ctx.w l v →
      qH = @decide (ctx.C.Eval qGate) (Classical.propDecidable _) ∧
      qW = @ite _ (ctx.C.Eval qGate) (Classical.propDecidable _)
        (minTreeWeight ctx.C ctx.w qGate) 0) →
    qW ≤ ctx.ValMax → subR ≤ 31 →
    CDCDfsBound ctx.ValMax dfs →
    CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW →
    let sc : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
      scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, subR)
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true
      (rem * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2 + contFuel)
      (ctx.params, (13, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
        nC, nS, g, cI), sc, (qGate.val, v, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW) [] ∧
    (circuitDCQM B).acceptCount input
      (rem * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2 + contFuel)
      (ctx.params, (13, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
        nC, nS, g, cI), sc, (qGate.val, v, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW) [] =
    if sC = circuitLayerCountPrefix ctx.C l v ∧
        sS = circuitLayerWeightSumPrefix ctx.C ctx.w l v then K else 0

private theorem checkLayer_base
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {l nC nS g cI chkRet : ℕ} {scan : CDCScan}
    (hlLe : l ≤ ctx.targetLayer) (hchkRet : chkRet ≤ 31) {qGate : Fin ctx.N}
    (hLbase : l ≤ ctx.ValMax ∧ circuitLayerCount ctx.C l ≤ ctx.ValMax ∧
      circuitLayerWeightSum ctx.C ctx.w l ≤ ctx.ValMax ∧
      nC ≤ ctx.ValMax ∧ nS ≤ ctx.ValMax ∧ g ≤ ctx.ValMax ∧ cI ≤ ctx.ValMax)
    (hS : CDCScanBound ctx.ValMax scan) {contFuel : ℕ} (K : ℕ)
    (hCont : ∀ (subR : ℕ) (dfs' : CDCDfs) (sI : SInit) (sG' : SGate)
        (sO' : SOr) (sW' : SWeight),
      subR ≤ 31 → CDCDfsBound ctx.ValMax dfs' →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI sG' sO' sW' →
      let sc' : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
        scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, subR)
      let qHitAns : Bool := @decide (ctx.C.Eval qGate) (Classical.propDecidable _)
      let qWAns : ℕ := @ite _ (ctx.C.Eval qGate) (Classical.propDecidable _)
        (minTreeWeight ctx.C ctx.w qGate) 0
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true contFuel
        (ctx.params, (chkRet, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
          nC, nS, g, cI), sc',
          (qGate.val, ctx.N, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
            qWAns, chkRet, qHitAns), dfs', sI, sG', sO', sW') [] ∧
      (circuitDCQM B).acceptCount input contFuel
        (ctx.params, (chkRet, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
          nC, nS, g, cI), sc',
          (qGate.val, ctx.N, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
            qWAns, chkRet, qHitAns), dfs', sI, sG', sO', sW') [] = K) :
    CheckLayerAt ctx l nC nS g cI chkRet scan qGate contFuel K 0 := by
  classical
  intro v sC sS qW subR qH dfs sI sG sO sW hv hsC _ hsS _ hqPast hqW hsubR hD hSub sc
  have h31 : 31 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h22 : 22 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h13 : 13 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  set cL := circuitLayerCount ctx.C l
  set sL := circuitLayerWeightSum ctx.C ctx.w l
  have hnbLe : nodeBudget l ≤ nodeBudget ctx.targetLayer := nodeBudget_mono hlLe
  have hqVal : qGate.val ≤ ctx.ValMax := qGate.isLt.le.trans ctx.hValN
  have hchkVal : chkRet ≤ ctx.ValMax := hchkRet.trans h31
  have hvN : v = ctx.N := by omega
  subst hvN
  have hsCVal : sC ≤ ctx.ValMax := (hsC.trans (circuitLayerCountPrefix_le ctx.C l le_rfl)).trans
    ctx.hValN
  have hsSVal : sS ≤ ctx.ValMax :=
    (hsS.trans (Nat.mul_le_mul_left ctx.N (Nat.mul_le_mul_right ctx.Wmax hnbLe))).trans ctx.hValSum
  have hSsc : CDCScanBound ctx.ValMax sc := ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hsubR.trans h31⟩
  have hC13 : CDCChkBound ctx.ValMax (qGate.val, ctx.N, sC, sS, qW, chkRet, qH) :=
    ⟨hqVal, ctx.hValN, hsCVal, hsSVal, hqW, hchkVal⟩
  have hsz13 := ctx.state_len_le (lay := (13, l, cL, sL, nC, nS, g, cI))
    ⟨h13, hLbase⟩ hSsc hC13 hD hSub
  have hact13 : (circuitDCQM B).action
      (ctx.params, (13, l, cL, sL, nC, nS, g, cI), sc,
        (qGate.val, ctx.N, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW) = .nop := rfl
  simp only [zero_mul, zero_add, circuitLayerCountPrefix_all, circuitLayerWeightSumPrefix_all]
  by_cases hEq : sC = cL ∧ sS = sL
  · have hAns := hqPast qGate.isLt
      (by rw [circuitLayerCountPrefix_all]; exact hEq.1)
      (by rw [circuitLayerWeightSumPrefix_all]; exact hEq.2)
    have hnxt13 : (circuitDCQM B).next
        ((ctx.params, (13, l, cL, sL, nC, nS, g, cI), sc,
          (qGate.val, ctx.N, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW), none) =
        (ctx.params, (chkRet, l, cL, sL, nC, nS, g, cI), sc,
          (qGate.val, ctx.N, cL, sL,
            if ctx.C.Eval qGate then minTreeWeight ctx.C ctx.w qGate else 0, chkRet,
            decide (ctx.C.Eval qGate)), dfs, sI, sG, sO, sW) := by
      simp only [circuitDCQM_next, CDCCtx.params_eq]
      simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, lt_irrefl, ↓reduceIte, hEq.1, hEq.2,
        and_self, hAns.1, hAns.2]
    obtain ⟨hBc, hAc⟩ := hCont subR dfs sI sG sO sW hsubR hD hSub
    rw [show 2 + contFuel = (contFuel + 1) + 1 by omega]
    refine ⟨.nop hsz13 hact13 (by rw [hnxt13]; exact hBc.mono_fuel (by omega)), ?_⟩
    have hite : (if sC = cL ∧ sS = sL then K else 0) = K := by simp only [hEq, and_self, ↓reduceIte]
    rw [hite, acceptCount_nop _ _ _ hact13, hnxt13]
    exact (hBc.acceptCount_eq_of_le (by omega)).trans hAc
  · have hnxt13 : (circuitDCQM B).next
        ((ctx.params, (13, l, cL, sL, nC, nS, g, cI), sc,
          (qGate.val, ctx.N, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW), none) =
        (ctx.params, (22, l, cL, sL, nC, nS, g, cI), sc,
          (qGate.val, ctx.N, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW) := by
      simp only [circuitDCQM_next, CDCCtx.params_eq]
      simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, lt_irrefl, ↓reduceIte, hEq]
    have hsz22 := ctx.state_len_le (lay := (22, l, cL, sL, nC, nS, g, cI))
      ⟨h22, hLbase⟩ hSsc hC13 hD hSub
    have hact22 : (circuitDCQM B).action
        (ctx.params, (22, l, cL, sL, nC, nS, g, cI), sc,
          (qGate.val, ctx.N, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW) = .emitReject := rfl
    rw [show 2 + contFuel = (contFuel + 1) + 1 by omega]
    refine ⟨.nop hsz13 hact13 (by rw [hnxt13]; exact .emitReject hsz22 hact22), ?_⟩
    have hite : (if sC = cL ∧ sS = sL then K else 0) = 0 := by simp only [hEq, ↓reduceIte]
    rw [hite, acceptCount_nop _ _ _ hact13, hnxt13, acceptCount_emitReject _ _ _ hact22]

private theorem checkLayer_step_match
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {l nC nS g cI chkRet contFuel K rem v sC sS qW subR : ℕ} {scan : CDCScan}
    {qGate : Fin ctx.N} {qH : Bool} {dfs : CDCDfs} {sI : SInit} {sG sG1 : SGate}
    {sO : SOr} {sW : SWeight}
    (hlLe : l ≤ ctx.targetLayer) (hiso : IsMinIsolatingLe ctx.C ctx.w l)
    (hchkRet : chkRet ≤ 31)
    (hLbase : l ≤ ctx.ValMax ∧ circuitLayerCount ctx.C l ≤ ctx.ValMax ∧
      circuitLayerWeightSum ctx.C ctx.w l ≤ ctx.ValMax ∧
      nC ≤ ctx.ValMax ∧ nS ≤ ctx.ValMax ∧ g ≤ ctx.ValMax ∧ cI ≤ ctx.ValMax)
    (hS : CDCScanBound ctx.ValMax scan)
    (ih : CheckLayerAt ctx l nC nS g cI chkRet scan qGate contFuel K rem)
    (hv : v + (rem + 1) = ctx.N)
    (hsC : sC ≤ circuitLayerCountPrefix ctx.C l v)
    (hsSge : sC = circuitLayerCountPrefix ctx.C l v →
      circuitLayerWeightSumPrefix ctx.C ctx.w l v ≤ sS)
    (hsS : sS ≤ v * (nodeBudget l * ctx.Wmax))
    (hqPre : v ≤ qGate.val → qH = false ∧ qW = 0)
    (hqPast : qGate.val < v → sC = circuitLayerCountPrefix ctx.C l v →
      sS = circuitLayerWeightSumPrefix ctx.C ctx.w l v →
      qH = @decide (ctx.C.Eval qGate) (Classical.propDecidable _) ∧
      qW = @ite _ (ctx.C.Eval qGate) (Classical.propDecidable _)
        (minTreeWeight ctx.C ctx.w qGate) 0)
    (hqW : qW ≤ ctx.ValMax) (hsubR : subR ≤ 31)
    (hD : CDCDfsBound ctx.ValMax dfs)
    (hSub : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW)
    (hvLt : v < ctx.N)
    (hLayEq : ctx.C.layer ⟨v, hvLt⟩ = l)
    {glv gtv gc1v gc2v : ℕ}
    (hrunG : DetSubRun encG B.gateDone B.actGate B.nextGate input ctx.subGMax ctx.PosMax
      ctx.tGate (B.startGate (ctx.env, v)) sG1)
    (hansG : B.gateAns sG1 = (glv, gtv, gc1v, gc2v))
    (hglv : glv = l) (hgtv : gtv ≤ 4) (hgc1v : gc1v ≤ ctx.N) (hgc2v : gc2v ≤ ctx.N) :
    let sc : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
      scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, subR)
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true
      ((rem + 1) * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2 + contFuel)
      (ctx.params, (13, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
        nC, nS, g, cI), sc, (qGate.val, v, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW) [] ∧
    (circuitDCQM B).acceptCount input
      ((rem + 1) * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2 + contFuel)
      (ctx.params, (13, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
        nC, nS, g, cI), sc, (qGate.val, v, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW) [] =
    if sC = circuitLayerCountPrefix ctx.C l v ∧
        sS = circuitLayerWeightSumPrefix ctx.C ctx.w l v then K else 0 := by
  classical
  intro sc
  have h31 : 31 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h30 : 30 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h18 : 18 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h16 : 16 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h15 : 15 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h14 : 14 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h13 : 13 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  set cL := circuitLayerCount ctx.C l
  set sL := circuitLayerWeightSum ctx.C ctx.w l
  set cUnit := chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight
  set dUnit := dfsStepUnit ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight
  set remFuel : ℕ := rem * cUnit + 2 + contFuel
  set gv : Fin ctx.N := ⟨v, hvLt⟩
  have hnbLe : nodeBudget l ≤ nodeBudget ctx.targetLayer := nodeBudget_mono hlLe
  have hvVal : v ≤ ctx.ValMax := hvLt.le.trans ctx.hValN
  have hqVal : qGate.val ≤ ctx.ValMax := qGate.isLt.le.trans ctx.hValN
  have hchkVal : chkRet ≤ ctx.ValMax := hchkRet.trans h31
  have hsCVal : sC ≤ ctx.ValMax :=
    (hsC.trans (circuitLayerCountPrefix_le ctx.C l hvLt.le)).trans hvVal
  have hsSVal : sS ≤ ctx.ValMax :=
    (hsS.trans (Nat.mul_le_mul hvLt.le (Nat.mul_le_mul_right ctx.Wmax hnbLe))).trans ctx.hValSum
  have hSsc : CDCScanBound ctx.ValMax sc := ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hsubR.trans h31⟩
  set sc14 : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
    scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, 14)
  have hS14 : CDCScanBound ctx.ValMax sc14 := ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, h14⟩
  have hC13 : CDCChkBound ctx.ValMax (qGate.val, v, sC, sS, qW, chkRet, qH) :=
    ⟨hqVal, hvVal, hsCVal, hsSVal, hqW, hchkVal⟩
  have hsz13 := ctx.state_len_le (lay := (13, l, cL, sL, nC, nS, g, cI))
    ⟨h13, hLbase⟩ hSsc hC13 hD hSub
  have hact13 : (circuitDCQM B).action
      (ctx.params, (13, l, cL, sL, nC, nS, g, cI), sc,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW) = .nop := rfl
  have hnxt13 : (circuitDCQM B).next
      ((ctx.params, (13, l, cL, sL, nC, nS, g, cI), sc,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW), none) =
      (ctx.params, (18, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs,
        sI, B.startGate (ctx.env, v), sO, sW) := by
    simp only [circuitDCQM_next, CDCCtx.params_eq, sc, sc14]
    simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, hvLt]
  obtain ⟨hdG, hlenG⟩ := CDCCtx.detSubRun_end_len hrunG
  set dfs14 : CDCDfs := (dfs.1, (glv, gtv, gc1v, gc2v, dfs.2.2.2.2.2))
  have hglvVal : glv ≤ ctx.ValMax := hglv ▸ hLbase.1
  have hD14 : CDCDfsBound ctx.ValMax dfs14 :=
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hglvVal,
      hgtv.trans (by have := ctx.hVal32; omega), hgc1v.trans ctx.hValN, hgc2v.trans ctx.hValN,
      hD.2.2.2.2.2.2.2.2⟩
  have hnxt18 : (circuitDCQM B).next
      ((ctx.params, (18, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs, sI, sG1, sO, sW), none) =
      (ctx.params, (14, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs14, sI, sG1, sO, sW) := by
    simp only [circuitDCQM_next, CDCCtx.params_eq, sc14, dfs14]
    simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, hdG, hansG]
  have hsz14 := ctx.state_len_le (lay := (14, l, cL, sL, nC, nS, g, cI))
    ⟨h14, hLbase⟩ hS14 hC13 hD14 ⟨hSub.1, hlenG, hSub.2.2⟩
  have hact14 : (circuitDCQM B).action
      (ctx.params, (14, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs14, sI, sG1, sO, sW) = .nop := rfl
  have hnxt14 : (circuitDCQM B).next
      ((ctx.params, (14, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs14, sI, sG1, sO, sW), none) =
      (ctx.params, (15, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs14, sI, sG1, sO, sW) := by
    simp only [circuitDCQM_next, CDCCtx.params_eq, dfs14]
    simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, hglv]
  have hsz15 := ctx.state_len_le (lay := (15, l, cL, sL, nC, nS, g, cI))
    ⟨h15, hLbase⟩ hS14 hC13 hD14 ⟨hSub.1, hlenG, hSub.2.2⟩
  have hact15 : (circuitDCQM B).action
      (ctx.params, (15, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs14, sI, sG1, sO, sW) = .branch := rfl
  have hnxt15F : (circuitDCQM B).next
      ((ctx.params, (15, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs14, sI, sG1, sO, sW), some false) =
      (ctx.params, (13, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v + 1, sC, sS, qW, chkRet, qH), dfs14, sI, sG1, sO, sW) := rfl
  have hnxt15T : (circuitDCQM B).next
      ((ctx.params, (15, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs14, sI, sG1, sO, sW), some true) =
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH),
        ((v, 0, 0, 0), dfs14.2), sI, sG1, sO, sW) := rfl
  have hprefC : circuitLayerCountPrefix ctx.C l (v + 1) =
      circuitLayerCountPrefix ctx.C l v + if ctx.C.layer gv = l ∧ ctx.C.Eval gv then 1 else 0 :=
    circuitLayerCountPrefix_succ ctx.C l hvLt
  have hprefS : circuitLayerWeightSumPrefix ctx.C ctx.w l (v + 1) =
      circuitLayerWeightSumPrefix ctx.C ctx.w l v +
        if ctx.C.layer gv = l ∧ ctx.C.Eval gv then minTreeWeight ctx.C ctx.w gv else 0 :=
    circuitLayerWeightSumPrefix_succ ctx.C ctx.w l hvLt
  have hLayGv : ctx.C.layer gv = l := hLayEq
  have hsC_skip : sC ≤ circuitLayerCountPrefix ctx.C l (v + 1) := by
    rw [hprefC]; split_ifs <;> omega
  have hsSge_skip : sC = circuitLayerCountPrefix ctx.C l (v + 1) →
      circuitLayerWeightSumPrefix ctx.C ctx.w l (v + 1) ≤ sS := by
    intro hEq
    rw [hprefC] at hEq; rw [hprefS]
    split_ifs at hEq ⊢ with hm
    · omega
    · rw [add_zero]; exact hsSge hEq
  have hsS_skip : sS ≤ (v + 1) * (nodeBudget l * ctx.Wmax) :=
    hsS.trans (Nat.mul_le_mul_right _ (Nat.le_succ v))
  have hqPast_skip : qGate.val < v + 1 → sC = circuitLayerCountPrefix ctx.C l (v + 1) →
      sS = circuitLayerWeightSumPrefix ctx.C ctx.w l (v + 1) →
      qH = decide (ctx.C.Eval qGate) ∧
      qW = if ctx.C.Eval qGate then minTreeWeight ctx.C ctx.w qGate else 0 := by
    intro hlt hEqC hEqS
    rw [hprefC] at hEqC; rw [hprefS] at hEqS
    by_cases hev : ctx.C.Eval gv
    · simp only [hLayGv, hev, and_self, ↓reduceIte] at hEqC; omega
    · simp only [hLayGv, hev, and_false, ↓reduceIte, add_zero] at hEqC hEqS
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq'
      · exact hqPast hlt' hEqC hEqS
      · have hgvQ : gv = qGate := Fin.ext heq'.symm
        have hnotEvQ : ¬ ctx.C.Eval qGate := hgvQ ▸ hev
        obtain ⟨hF, h0⟩ := hqPre (by omega)
        simp only [hnotEvQ, decide_false, ↓reduceIte, hF, h0, and_self]
  obtain ⟨hBF, hAF⟩ := ih (v := v + 1) (sC := sC) (sS := sS) (qW := qW) (subR := 14)
    (qH := qH) (dfs := dfs14) (sG := sG1)
    (by omega) hsC_skip hsSge_skip hsS_skip (fun hle => hqPre (by omega)) hqPast_skip
    hqW (by omega) hD14 ⟨hSub.1, hlenG, hSub.2.2⟩
  let Kdfs : ℕ → ℕ := fun w1 =>
    if sC + 1 = circuitLayerCountPrefix ctx.C l (v + 1) ∧
        sS + w1 = circuitLayerWeightSumPrefix ctx.C ctx.w l (v + 1) then K else 0
  have hw0_dfs : 0 + nodeBudget (ctx.C.layer gv) * ctx.Wmax ≤ ctx.ValMax := by
    rw [zero_add, hLayGv]
    exact (Nat.mul_le_mul_right ctx.Wmax hnbLe).trans ctx.treeWMax_le
  have hD16 : CDCDfsBound ctx.ValMax ((gv.val, 0, 0, 0), dfs14.2) :=
    ⟨hvVal, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hD14.2.2.2.2⟩
  have hContDfs : ∀ (w1 : ℕ) (subR' : ℕ) (dfs' : CDCDfs) (sG' : SGate) (sO' : SOr)
      (sW' : SWeight),
      (∃ t : ProofTree ctx.C gv, w1 = 0 + t.weight ctx.w) →
      subR' ≤ 31 →
      CDCDfsBound ctx.ValMax ((dfs'.1.1, w1, 0, 0), dfs'.2) →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI sG' sO' sW' →
      let sc' : CDCScan := (sc14.1, sc14.2.1, sc14.2.2.1, sc14.2.2.2.1, sc14.2.2.2.2.1,
        sc14.2.2.2.2.2.1, sc14.2.2.2.2.2.2.1, subR')
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true (remFuel + 1)
        (ctx.params, (30, l, cL, sL, nC, nS, g, cI), sc',
          (qGate.val, v, sC, sS, qW, chkRet, qH),
          ((dfs'.1.1, w1, 0, 0), dfs'.2), sI, sG', sO', sW') [] ∧
      (circuitDCQM B).acceptCount input (remFuel + 1)
        (ctx.params, (30, l, cL, sL, nC, nS, g, cI), sc',
          (qGate.val, v, sC, sS, qW, chkRet, qH),
          ((dfs'.1.1, w1, 0, 0), dfs'.2), sI, sG', sO', sW') [] = Kdfs w1 := by
    intro w1 subR' dfs' sG' sO' sW' ⟨t, ht⟩ hsubR' hD' hSub' sc'
    have hev : ctx.C.Eval gv := (ctx.C.eval_iff_nonempty_proofTree gv).mpr ⟨t⟩
    have hw1Eq : w1 = t.weight ctx.w := by simpa using ht
    have hw1Nb : w1 ≤ nodeBudget l * ctx.Wmax := by
      rw [hw1Eq, ← hLayGv]; exact proofTree_weight_le_nodeBudget ctx.hnorm ctx.hw_le t
    have hminLe : minTreeWeight ctx.C ctx.w gv ≤ w1 := by
      rw [hw1Eq]; exact minTreeWeight_le ctx.C ctx.w t
    have hw1Val : w1 ≤ ctx.ValMax :=
      (hw1Nb.trans (Nat.mul_le_mul_right ctx.Wmax hnbLe)).trans ctx.treeWMax_le
    have hS' : CDCScanBound ctx.ValMax sc' :=
      ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hsubR'.trans h31⟩
    have hqW' : (if v = qGate.val then w1 else qW) ≤ ctx.ValMax := by
      split_ifs
      · exact hw1Val
      · exact hqW
    have hsC' : sC + 1 ≤ circuitLayerCountPrefix ctx.C l (v + 1) := by
      rw [hprefC]; simp only [hLayGv, hev, and_self, ↓reduceIte]; omega
    have hsSge' : sC + 1 = circuitLayerCountPrefix ctx.C l (v + 1) →
        circuitLayerWeightSumPrefix ctx.C ctx.w l (v + 1) ≤ sS + w1 := by
      intro hEq
      rw [hprefC] at hEq; rw [hprefS]
      simp only [hLayGv, hev, and_self, ↓reduceIte] at hEq ⊢
      have := hsSge (by omega); omega
    have hsS' : sS + w1 ≤ (v + 1) * (nodeBudget l * ctx.Wmax) := by
      rw [Nat.add_mul, one_mul]; omega
    have hqPre' : v + 1 ≤ qGate.val →
        (if v = qGate.val then true else qH) = false ∧
        (if v = qGate.val then w1 else qW) = 0 := by
      intro hle
      have hne : v ≠ qGate.val := by omega
      simp only [hne, ↓reduceIte]; exact hqPre (by omega)
    have hqPast' : qGate.val < v + 1 →
        sC + 1 = circuitLayerCountPrefix ctx.C l (v + 1) →
        sS + w1 = circuitLayerWeightSumPrefix ctx.C ctx.w l (v + 1) →
        (if v = qGate.val then true else qH) = decide (ctx.C.Eval qGate) ∧
        (if v = qGate.val then w1 else qW) =
          if ctx.C.Eval qGate then minTreeWeight ctx.C ctx.w qGate else 0 := by
      intro hlt hEqC hEqS
      rw [hprefC] at hEqC; rw [hprefS] at hEqS
      simp only [hLayGv, hev, and_self, ↓reduceIte] at hEqC hEqS
      have hscEq : sC = circuitLayerCountPrefix ctx.C l v := by omega
      have hssGe := hsSge hscEq
      have hssEq : sS = circuitLayerWeightSumPrefix ctx.C ctx.w l v := by omega
      have hw1Min : w1 = minTreeWeight ctx.C ctx.w gv := by omega
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt' | heq'
      · have hne : v ≠ qGate.val := by omega
        simp only [hne, ↓reduceIte]
        exact hqPast hlt' hscEq hssEq
      · have hgvQ : gv = qGate := Fin.ext heq'.symm
        have hevQ : ctx.C.Eval qGate := hgvQ ▸ hev
        simp only [heq'.symm, ↓reduceIte, hevQ, decide_true, hw1Min, hgvQ, and_self]
    obtain ⟨hBnext, hAnext⟩ := ih (v := v + 1) (sC := sC + 1) (sS := sS + w1)
      (qW := if v = qGate.val then w1 else qW) (subR := subR')
      (qH := if v = qGate.val then true else qH)
      (dfs := ((dfs'.1.1, w1, 0, 0), dfs'.2)) (sG := sG') (sO := sO') (sW := sW')
      (by omega) hsC' hsSge' hsS' hqPre' hqPast' hqW' hsubR' hD' hSub'
    obtain ⟨hBpop, hApop⟩ := popGate_empty_run ctx ⟨h30, hLbase⟩ hS' hC13 hSub'
      hD'.1 hw1Val hD'.2.2.2.2.1 hD'.2.2.2.2.2.1 hD'.2.2.2.2.2.2.1
      hD'.2.2.2.2.2.2.2.1 hD'.2.2.2.2.2.2.2.2 hBnext
    exact ⟨hBpop, hApop.trans hAnext⟩
  obtain ⟨hBdfs, hAdfs⟩ := dfsNode_spec ctx l Kdfs (u := gv) (w0 := 0) (scan := sc14)
    (chk := (qGate.val, v, sC, sS, qW, chkRet, qH)) (stk := []) (contFuel := remFuel + 1)
    hLayGv.le hw0_dfs ⟨h16, hLbase⟩ hS14 hC13 hD16 ⟨hSub.1, hlenG, hSub.2.2⟩ hContDfs
  have hB15 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true (nodeBudget l * dUnit + (remFuel + 1) + 1)
      (ctx.params, (15, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs14, sI, sG1, sO, sW) [] :=
    .branch hsz15 hact15
      (by rw [hnxt15F]; exact hBF.mono_fuel (by dsimp only [remFuel, cUnit]; omega))
      (by rw [hnxt15T]; rw [hLayGv] at hBdfs; exact hBdfs)
  have hB14 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true (nodeBudget l * dUnit + (remFuel + 1) + 1 + 1)
      (ctx.params, (14, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs14, sI, sG1, sO, sW) [] :=
    .nop hsz14 hact14 (by rw [hnxt14]; exact hB15)
  obtain ⟨hB18, hA18⟩ := gateSub_run B hrunG
    (fun sg hsg => ctx.state_len_le (lay := (18, l, cL, sL, nC, nS, g, cI))
      ⟨h18, hLbase⟩ hS14 hC13 hD ⟨hSub.1, hsg, hSub.2.2⟩)
    (by rw [hnxt18]; exact hB14)
  have hB13 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true
      (ctx.tGate + 1 + (nodeBudget l * dUnit + (remFuel + 1) + 1 + 1) + 1)
      (ctx.params, (13, l, cL, sL, nC, nS, g, cI), sc,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW) [] :=
    .nop hsz13 hact13 (by rw [hnxt13]; exact hB18)
  have hfuelLe : ctx.tGate + 1 + (nodeBudget l * dUnit + (remFuel + 1) + 1 + 1) + 1 ≤
      (rem + 1) * cUnit + 2 + contFuel := by
    dsimp only [remFuel, cUnit, dUnit]; rw [chkStepUnit_eq]; rw [Nat.add_mul, one_mul]; omega
  refine ⟨hB13.mono_fuel hfuelLe, ?_⟩
  rw [hB13.acceptCount_eq_of_le hfuelLe, acceptCount_nop _ _ _ hact13, hnxt13, hA18, hnxt18,
    acceptCount_nop _ _ _ hact14, hnxt14, acceptCount_branch _ _ _ hact15, hnxt15F, hnxt15T]
  rw [hLayGv] at hAdfs
  rw [hBF.acceptCount_eq_of_le (by dsimp only [remFuel, cUnit]; omega), hAF, hAdfs]
  by_cases hev : ctx.C.Eval gv
  · have hprefC' : circuitLayerCountPrefix ctx.C l (v + 1) =
        circuitLayerCountPrefix ctx.C l v + 1 := by
      rw [hprefC]; simp only [hLayGv, hev, and_self, ↓reduceIte]
    have hprefS' : circuitLayerWeightSumPrefix ctx.C ctx.w l (v + 1) =
        circuitLayerWeightSumPrefix ctx.C ctx.w l v + minTreeWeight ctx.C ctx.w gv := by
      rw [hprefS]; simp only [hLayGv, hev, and_self, ↓reduceIte]
    have hskipZero : ¬ (sC = circuitLayerCountPrefix ctx.C l (v + 1) ∧
        sS = circuitLayerWeightSumPrefix ctx.C ctx.w l (v + 1)) := by
      rw [hprefC']; omega
    simp only [hskipZero, ↓reduceIte, zero_add]
    by_cases hMatch : sC = circuitLayerCountPrefix ctx.C l v ∧
        sS = circuitLayerWeightSumPrefix ctx.C ctx.w l v
    · simp only [hMatch, and_self, ↓reduceIte]
      obtain ⟨t₀, ht₀Min, ht₀Uniq⟩ := hiso gv hLayGv.le hev
      have ht₀W : t₀.weight ctx.w = minTreeWeight ctx.C ctx.w gv :=
        (isMinOn_iff_weight_eq_minTreeWeight ctx.C ctx.w t₀).mp ht₀Min
      have hsingle := proofTreeSum_eq_single (fun t => Kdfs (t.weight ctx.w)) t₀ fun t hne => by
        have hnotMin : ¬ IsMinOn (ProofTree.weight ctx.w) Set.univ t :=
          fun hm => hne (ht₀Uniq t hm)
        have hneW : t.weight ctx.w ≠ minTreeWeight ctx.C ctx.w gv :=
          fun heq => hnotMin ((isMinOn_iff_weight_eq_minTreeWeight ctx.C ctx.w t).mpr heq)
        dsimp only [Kdfs]
        rw [hprefC', hprefS', hMatch.1, hMatch.2]
        have hneq : circuitLayerWeightSumPrefix ctx.C ctx.w l v + t.weight ctx.w ≠
            circuitLayerWeightSumPrefix ctx.C ctx.w l v + minTreeWeight ctx.C ctx.w gv := by
          omega
        simp only [hneq, and_false, ↓reduceIte]
      rw [hsingle]
      dsimp only [Kdfs]
      rw [ht₀W, hprefC', hprefS', hMatch.1, hMatch.2]
      simp only [and_self, ↓reduceIte]
    · simp only [hMatch, ↓reduceIte]
      have hall0 : ∀ t : ProofTree ctx.C gv, Kdfs (t.weight ctx.w) = 0 := by
        intro t
        dsimp only [Kdfs]
        rw [hprefC', hprefS']
        have hmin := minTreeWeight_le ctx.C ctx.w t
        have hneq : ¬ (sC + 1 = circuitLayerCountPrefix ctx.C l v + 1 ∧
            sS + t.weight ctx.w =
              circuitLayerWeightSumPrefix ctx.C ctx.w l v + minTreeWeight ctx.C ctx.w gv) := by
          intro ⟨h1, h2⟩
          have hscEq : sC = circuitLayerCountPrefix ctx.C l v := by omega
          have hssGe := hsSge hscEq
          have hssEq : sS = circuitLayerWeightSumPrefix ctx.C ctx.w l v := by omega
          exact hMatch ⟨hscEq, hssEq⟩
        simp only [hneq, ↓reduceIte]
      rw [proofTreeSum_congr hall0, proofTreeSum_zero]
  · rw [proofTreeSum_of_not_eval hev, add_zero]
    have hprefC' : circuitLayerCountPrefix ctx.C l (v + 1) =
        circuitLayerCountPrefix ctx.C l v := by
      rw [hprefC]; simp [hev]
    have hprefS' : circuitLayerWeightSumPrefix ctx.C ctx.w l (v + 1) =
        circuitLayerWeightSumPrefix ctx.C ctx.w l v := by
      rw [hprefS]; simp [hev]
    rw [hprefC', hprefS']

private theorem checkLayer_step_skip
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {l nC nS g cI chkRet contFuel K rem v sC sS qW subR : ℕ} {scan : CDCScan}
    {qGate : Fin ctx.N} {qH : Bool} {dfs : CDCDfs} {sI : SInit} {sG sG1 : SGate}
    {sO : SOr} {sW : SWeight}
    (hlLe : l ≤ ctx.targetLayer) (hchkRet : chkRet ≤ 31)
    (hqLay : ctx.C.layer qGate = l)
    (hLbase : l ≤ ctx.ValMax ∧ circuitLayerCount ctx.C l ≤ ctx.ValMax ∧
      circuitLayerWeightSum ctx.C ctx.w l ≤ ctx.ValMax ∧
      nC ≤ ctx.ValMax ∧ nS ≤ ctx.ValMax ∧ g ≤ ctx.ValMax ∧ cI ≤ ctx.ValMax)
    (hS : CDCScanBound ctx.ValMax scan)
    (ih : CheckLayerAt ctx l nC nS g cI chkRet scan qGate contFuel K rem)
    (hv : v + (rem + 1) = ctx.N)
    (hsC : sC ≤ circuitLayerCountPrefix ctx.C l v)
    (hsSge : sC = circuitLayerCountPrefix ctx.C l v →
      circuitLayerWeightSumPrefix ctx.C ctx.w l v ≤ sS)
    (hsS : sS ≤ v * (nodeBudget l * ctx.Wmax))
    (hqPre : v ≤ qGate.val → qH = false ∧ qW = 0)
    (hqPast : qGate.val < v → sC = circuitLayerCountPrefix ctx.C l v →
      sS = circuitLayerWeightSumPrefix ctx.C ctx.w l v →
      qH = @decide (ctx.C.Eval qGate) (Classical.propDecidable _) ∧
      qW = @ite _ (ctx.C.Eval qGate) (Classical.propDecidable _)
        (minTreeWeight ctx.C ctx.w qGate) 0)
    (hqW : qW ≤ ctx.ValMax) (hsubR : subR ≤ 31)
    (hD : CDCDfsBound ctx.ValMax dfs)
    (hSub : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW)
    (hvLt : v < ctx.N)
    (hLayNe : ctx.C.layer ⟨v, hvLt⟩ ≠ l)
    {glv gtv gc1v gc2v : ℕ}
    (hrunG : DetSubRun encG B.gateDone B.actGate B.nextGate input ctx.subGMax ctx.PosMax
      ctx.tGate (B.startGate (ctx.env, v)) sG1)
    (hansG : B.gateAns sG1 = (glv, gtv, gc1v, gc2v))
    (hglv : glv = ctx.C.layer ⟨v, hvLt⟩) (hgtv : gtv ≤ 4)
    (hgc1v : gc1v ≤ ctx.N) (hgc2v : gc2v ≤ ctx.N) :
    let sc : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
      scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, subR)
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true
      ((rem + 1) * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2 + contFuel)
      (ctx.params, (13, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
        nC, nS, g, cI), sc, (qGate.val, v, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW) [] ∧
    (circuitDCQM B).acceptCount input
      ((rem + 1) * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2 + contFuel)
      (ctx.params, (13, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
        nC, nS, g, cI), sc, (qGate.val, v, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW) [] =
    if sC = circuitLayerCountPrefix ctx.C l v ∧
        sS = circuitLayerWeightSumPrefix ctx.C ctx.w l v then K else 0 := by
  classical
  intro sc
  have h31 : 31 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h18 : 18 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h14 : 14 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h13 : 13 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  set cL := circuitLayerCount ctx.C l
  set sL := circuitLayerWeightSum ctx.C ctx.w l
  set cUnit := chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight
  set remFuel : ℕ := rem * cUnit + 2 + contFuel
  have hnbLe : nodeBudget l ≤ nodeBudget ctx.targetLayer := nodeBudget_mono hlLe
  have hvVal : v ≤ ctx.ValMax := hvLt.le.trans ctx.hValN
  have hqVal : qGate.val ≤ ctx.ValMax := qGate.isLt.le.trans ctx.hValN
  have hchkVal : chkRet ≤ ctx.ValMax := hchkRet.trans h31
  have hsCVal : sC ≤ ctx.ValMax :=
    (hsC.trans (circuitLayerCountPrefix_le ctx.C l hvLt.le)).trans hvVal
  have hsSVal : sS ≤ ctx.ValMax :=
    (hsS.trans (Nat.mul_le_mul hvLt.le (Nat.mul_le_mul_right ctx.Wmax hnbLe))).trans ctx.hValSum
  have hSsc : CDCScanBound ctx.ValMax sc := ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hsubR.trans h31⟩
  set sc14 : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
    scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, 14)
  have hS14 : CDCScanBound ctx.ValMax sc14 := ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, h14⟩
  have hC13 : CDCChkBound ctx.ValMax (qGate.val, v, sC, sS, qW, chkRet, qH) :=
    ⟨hqVal, hvVal, hsCVal, hsSVal, hqW, hchkVal⟩
  have hsz13 := ctx.state_len_le (lay := (13, l, cL, sL, nC, nS, g, cI))
    ⟨h13, hLbase⟩ hSsc hC13 hD hSub
  have hact13 : (circuitDCQM B).action
      (ctx.params, (13, l, cL, sL, nC, nS, g, cI), sc,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW) = .nop := rfl
  have hnxt13 : (circuitDCQM B).next
      ((ctx.params, (13, l, cL, sL, nC, nS, g, cI), sc,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW), none) =
      (ctx.params, (18, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs,
        sI, B.startGate (ctx.env, v), sO, sW) := by
    simp only [circuitDCQM_next, CDCCtx.params_eq, sc, sc14]
    simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, hvLt]
  obtain ⟨hdG, hlenG⟩ := CDCCtx.detSubRun_end_len hrunG
  set dfs14 : CDCDfs := (dfs.1, (glv, gtv, gc1v, gc2v, dfs.2.2.2.2.2))
  have hglvVal : glv ≤ ctx.ValMax := hglv ▸ (ctx.hlayer_le ⟨v, hvLt⟩).trans ctx.hValLay
  have hD14 : CDCDfsBound ctx.ValMax dfs14 :=
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hglvVal,
      hgtv.trans (by have := ctx.hVal32; omega), hgc1v.trans ctx.hValN, hgc2v.trans ctx.hValN,
      hD.2.2.2.2.2.2.2.2⟩
  have hnxt18 : (circuitDCQM B).next
      ((ctx.params, (18, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs, sI, sG1, sO, sW), none) =
      (ctx.params, (14, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs14, sI, sG1, sO, sW) := by
    simp only [circuitDCQM_next, CDCCtx.params_eq, sc14, dfs14]
    simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, hdG, hansG]
  have hsz14 := ctx.state_len_le (lay := (14, l, cL, sL, nC, nS, g, cI))
    ⟨h14, hLbase⟩ hS14 hC13 hD14 ⟨hSub.1, hlenG, hSub.2.2⟩
  have hact14 : (circuitDCQM B).action
      (ctx.params, (14, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs14, sI, sG1, sO, sW) = .nop := rfl
  have hglvNe : glv ≠ l := fun h => hLayNe (hglv.symm.trans h)
  have hnxt14 : (circuitDCQM B).next
      ((ctx.params, (14, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs14, sI, sG1, sO, sW), none) =
      (ctx.params, (13, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v + 1, sC, sS, qW, chkRet, qH), dfs14, sI, sG1, sO, sW) := by
    simp only [circuitDCQM_next, CDCCtx.params_eq, dfs14]
    simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, hglvNe]
  have hprefC' : circuitLayerCountPrefix ctx.C l (v + 1) = circuitLayerCountPrefix ctx.C l v := by
    rw [circuitLayerCountPrefix_succ ctx.C l hvLt]; simp [hLayNe]
  have hprefS' : circuitLayerWeightSumPrefix ctx.C ctx.w l (v + 1) =
      circuitLayerWeightSumPrefix ctx.C ctx.w l v := by
    rw [circuitLayerWeightSumPrefix_succ ctx.C ctx.w l hvLt]; simp [hLayNe]
  have hvNeQ : v ≠ qGate.val := fun h => hLayNe (by
    have hEq : (⟨v, hvLt⟩ : Fin ctx.N) = qGate := Fin.ext h; rw [hEq, hqLay])
  have hqPast' : qGate.val < v + 1 → sC = circuitLayerCountPrefix ctx.C l (v + 1) →
      sS = circuitLayerWeightSumPrefix ctx.C ctx.w l (v + 1) →
      qH = decide (ctx.C.Eval qGate) ∧
      qW = if ctx.C.Eval qGate then minTreeWeight ctx.C ctx.w qGate else 0 := by
    intro hlt hEqC hEqS
    rw [hprefC'] at hEqC; rw [hprefS'] at hEqS
    exact hqPast (by omega) hEqC hEqS
  obtain ⟨hBnext, hAnext⟩ := ih (v := v + 1) (sC := sC) (sS := sS) (qW := qW) (subR := 14)
    (qH := qH) (dfs := dfs14) (sG := sG1)
    (by omega) (by rw [hprefC']; exact hsC)
    (by rw [hprefC', hprefS']; exact hsSge)
    (hsS.trans (Nat.mul_le_mul_right _ (Nat.le_succ v)))
    (fun hle => hqPre (by omega)) hqPast' hqW (by omega) hD14 ⟨hSub.1, hlenG, hSub.2.2⟩
  have hB14 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true (remFuel + 1)
      (ctx.params, (14, l, cL, sL, nC, nS, g, cI), sc14,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs14, sI, sG1, sO, sW) [] :=
    .nop hsz14 hact14 (by rw [hnxt14]; exact hBnext)
  obtain ⟨hB18, hA18⟩ := gateSub_run B hrunG
    (fun sg hsg => ctx.state_len_le (lay := (18, l, cL, sL, nC, nS, g, cI))
      ⟨h18, hLbase⟩ hS14 hC13 hD ⟨hSub.1, hsg, hSub.2.2⟩)
    (by rw [hnxt18]; exact hB14)
  have hB13 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true (ctx.tGate + 1 + (remFuel + 1) + 1)
      (ctx.params, (13, l, cL, sL, nC, nS, g, cI), sc,
        (qGate.val, v, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW) [] :=
    .nop hsz13 hact13 (by rw [hnxt13]; exact hB18)
  have hfuelLe : ctx.tGate + 1 + (remFuel + 1) + 1 ≤
      (rem + 1) * cUnit + 2 + contFuel := by
    dsimp only [remFuel, cUnit]; rw [chkStepUnit_eq]; rw [Nat.add_mul, one_mul]; omega
  refine ⟨hB13.mono_fuel hfuelLe, ?_⟩
  rw [hB13.acceptCount_eq_of_le hfuelLe, acceptCount_nop _ _ _ hact13, hnxt13, hA18, hnxt18,
    acceptCount_nop _ _ _ hact14, hnxt14, hAnext, hprefC', hprefS']

/-- Inductive step of `CheckLayer` (`phase = 13`) from vertex `v` (`N - v = rem`) to `N`. -/
theorem checkLayer_loop_spec
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {l nC nS g cI chkRet : ℕ} {scan : CDCScan}
    (hlLe : l ≤ ctx.targetLayer) (hiso : IsMinIsolatingLe ctx.C ctx.w l)
    (hchkRet : chkRet ≤ 31)
    {qGate : Fin ctx.N} (hqLay : ctx.C.layer qGate = l)
    (hLbase : l ≤ ctx.ValMax ∧ circuitLayerCount ctx.C l ≤ ctx.ValMax ∧
      circuitLayerWeightSum ctx.C ctx.w l ≤ ctx.ValMax ∧
      nC ≤ ctx.ValMax ∧ nS ≤ ctx.ValMax ∧ g ≤ ctx.ValMax ∧ cI ≤ ctx.ValMax)
    (hS : CDCScanBound ctx.ValMax scan)
    {contFuel : ℕ} (K : ℕ)
    (hCont : ∀ (subR : ℕ) (dfs' : CDCDfs) (sI : SInit) (sG' : SGate)
        (sO' : SOr) (sW' : SWeight),
      subR ≤ 31 →
      CDCDfsBound ctx.ValMax dfs' →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI sG' sO' sW' →
      let sc' : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
        scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, subR)
      let qHitAns : Bool := @decide (ctx.C.Eval qGate) (Classical.propDecidable _)
      let qWAns : ℕ := @ite _ (ctx.C.Eval qGate) (Classical.propDecidable _)
        (minTreeWeight ctx.C ctx.w qGate) 0
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true contFuel
        (ctx.params, (chkRet, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
          nC, nS, g, cI), sc',
          (qGate.val, ctx.N, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
            qWAns, chkRet, qHitAns), dfs', sI, sG', sO', sW') [] ∧
      (circuitDCQM B).acceptCount input contFuel
        (ctx.params, (chkRet, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
          nC, nS, g, cI), sc',
          (qGate.val, ctx.N, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
            qWAns, chkRet, qHitAns), dfs', sI, sG', sO', sW') [] = K)
    (rem : ℕ) :
    ∀ {v sC sS qW subR : ℕ} {qH : Bool} {dfs : CDCDfs}
      {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight},
      v + rem = ctx.N →
      sC ≤ circuitLayerCountPrefix ctx.C l v →
      (sC = circuitLayerCountPrefix ctx.C l v → circuitLayerWeightSumPrefix ctx.C ctx.w l v ≤ sS) →
      sS ≤ v * (nodeBudget l * ctx.Wmax) →
      (v ≤ qGate.val → qH = false ∧ qW = 0) →
      (qGate.val < v → sC = circuitLayerCountPrefix ctx.C l v →
        sS = circuitLayerWeightSumPrefix ctx.C ctx.w l v →
        qH = @decide (ctx.C.Eval qGate) (Classical.propDecidable _) ∧
        qW = @ite _ (ctx.C.Eval qGate) (Classical.propDecidable _)
          (minTreeWeight ctx.C ctx.w qGate) 0) →
      qW ≤ ctx.ValMax → subR ≤ 31 →
      CDCDfsBound ctx.ValMax dfs →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI sG sO sW →
      let sc : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
        scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, subR)
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true
        (rem * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2 + contFuel)
        (ctx.params, (13, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
          nC, nS, g, cI), sc, (qGate.val, v, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW) [] ∧
      (circuitDCQM B).acceptCount input
        (rem * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2 + contFuel)
        (ctx.params, (13, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
          nC, nS, g, cI), sc, (qGate.val, v, sC, sS, qW, chkRet, qH), dfs, sI, sG, sO, sW) [] =
      if sC = circuitLayerCountPrefix ctx.C l v ∧
          sS = circuitLayerWeightSumPrefix ctx.C ctx.w l v then K else 0 := by
  classical
  change CheckLayerAt ctx l nC nS g cI chkRet scan qGate contFuel K rem
  induction rem with
  | zero => exact checkLayer_base ctx hlLe hchkRet hLbase hS K hCont
  | succ rem ih =>
    intro v sC sS qW subR qH dfs sI sG sO sW hv hsC hsSge hsS hqPre hqPast hqW hsubR hD hSub
    have hvLt : v < ctx.N := by omega
    obtain ⟨sG1, hrunG, hansG⟩ := ctx.hGate ⟨v, hvLt⟩
    rcases hgt : gateKindTuple ctx.C ⟨v, hvLt⟩ with ⟨glv, gtv, gc1v, gc2v⟩
    obtain ⟨hglv, hgtv, hgc1v, hgc2v⟩ := gateKindTuple_bounds ctx.C ⟨v, hvLt⟩ hgt
    rw [hgt] at hansG
    by_cases hLayEq : ctx.C.layer ⟨v, hvLt⟩ = l
    · exact checkLayer_step_match ctx hlLe hiso hchkRet hLbase hS ih hv hsC hsSge hsS
        hqPre hqPast hqW hsubR hD hSub hvLt hLayEq hrunG hansG (hglv.trans hLayEq) hgtv
        hgc1v.le hgc2v.le
    · exact checkLayer_step_skip ctx hlLe hchkRet hqLay hLbase hS ih hv hsC hsSge hsS
        hqPre hqPast hqW hsubR hD hSub hvLt hLayEq hrunG hansG hglv hgtv hgc1v.le hgc2v.le

/-- Full `CheckLayer` specification (`phase = 13`, starting from `v = 0, seenC = 0, seenS = 0,
qW = 0, qH = false`): assuming `IsMinIsolatingLe C w l`, delivers exact `(decide (C.Eval qGate),
if C.Eval qGate then minTreeWeight C w qGate else 0)` to `chkRet` with multiplicity `1`. -/
theorem checkLayer_spec
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {l nC nS g cI chkRet : ℕ} {scan : CDCScan} {dfs : CDCDfs}
    {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight}
    (hlLe : l ≤ ctx.targetLayer) (hiso : IsMinIsolatingLe ctx.C ctx.w l)
    (hchkRet : chkRet ≤ 31)
    {qGate : Fin ctx.N} (hqLay : ctx.C.layer qGate = l)
    (hLbase : l ≤ ctx.ValMax ∧ circuitLayerCount ctx.C l ≤ ctx.ValMax ∧
      circuitLayerWeightSum ctx.C ctx.w l ≤ ctx.ValMax ∧
      nC ≤ ctx.ValMax ∧ nS ≤ ctx.ValMax ∧ g ≤ ctx.ValMax ∧ cI ≤ ctx.ValMax)
    (hS : CDCScanBound ctx.ValMax scan) (hsubR : scan.2.2.2.2.2.2.2 ≤ 31)
    (hD : CDCDfsBound ctx.ValMax dfs)
    (hSub : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW)
    {contFuel : ℕ} (K : ℕ)
    (hCont : ∀ (subR : ℕ) (dfs' : CDCDfs) (sI' : SInit) (sG' : SGate)
        (sO' : SOr) (sW' : SWeight),
      subR ≤ 31 →
      CDCDfsBound ctx.ValMax dfs' →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI' sG' sO' sW' →
      let sc' : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
        scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, subR)
      let qHitAns : Bool := @decide (ctx.C.Eval qGate) (Classical.propDecidable _)
      let qWAns : ℕ := @ite _ (ctx.C.Eval qGate) (Classical.propDecidable _)
        (minTreeWeight ctx.C ctx.w qGate) 0
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true contFuel
        (ctx.params, (chkRet, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
          nC, nS, g, cI), sc',
          (qGate.val, ctx.N, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
            qWAns, chkRet, qHitAns), dfs', sI', sG', sO', sW') [] ∧
      (circuitDCQM B).acceptCount input contFuel
        (ctx.params, (chkRet, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
          nC, nS, g, cI), sc',
          (qGate.val, ctx.N, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
            qWAns, chkRet, qHitAns), dfs', sI', sG', sO', sW') [] = K) :
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true
      (ctx.N * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2 + contFuel)
      (ctx.params, (13, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
        nC, nS, g, cI), scan, (qGate.val, 0, 0, 0, 0, chkRet, false), dfs, sI, sG, sO, sW) [] ∧
    (circuitDCQM B).acceptCount input
      (ctx.N * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2 + contFuel)
      (ctx.params, (13, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
        nC, nS, g, cI), scan, (qGate.val, 0, 0, 0, 0, chkRet, false), dfs, sI, sG, sO, sW) [] =
    K := by
  classical
  have h := checkLayer_loop_spec ctx hlLe hiso hchkRet hqLay hLbase hS K hCont ctx.N
    (v := 0) (sC := 0) (sS := 0) (qW := 0) (subR := scan.2.2.2.2.2.2.2) (qH := false)
    (dfs := dfs) (sI := sI) (sG := sG) (sO := sO) (sW := sW)
    (zero_add _) (by simp [circuitLayerCountPrefix_zero])
    (fun _ => by simp [circuitLayerWeightSumPrefix_zero]) (by simp) (fun _ => ⟨rfl, rfl⟩)
    (fun hlt => by omega) (Nat.zero_le _) hsubR hD hSub
  simp only [circuitLayerCountPrefix_zero, circuitLayerWeightSumPrefix_zero, and_self,
    ↓reduceIte] at h
  exact h

end CheckLayerProof

end Papers.arxiv_2512_09374
