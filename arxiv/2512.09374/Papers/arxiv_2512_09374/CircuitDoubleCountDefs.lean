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

public import Papers.arxiv_2512_09374.CircuitCatalyticCore
public import Papers.arxiv_2512_09374.ReachabilityDoubleCountDefs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simps.Basic

/-!
# Stack-Equipped Circuit Double-Counting Machine (`CircuitDCBackend`, `circuitDCQM`)

Defines the generic stack-equipped unambiguous double-counting `StackNondetQM` engine
`circuitDCQM` parameterized over a deterministic 4-subroutine backend `CircuitDCBackend` (`init`,
`gate`, `orChild`, `weight`), proves `PolyTimeLinSpace` for `action` and `next`, and provides
deterministic subroutine-execution and stack-bit-push/pop helper lemmas.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Circuits.Boolean

section CircuitDCMachine

/-- Parsed instance parameters handed from Phase 0 (`init`) to the circuit double-counting engine:
`(numGates, bitsN, targetLayer, evalMode, targetGate, targetW)` paired with backend environment
`env : E`. -/
abbrev CDCParams (E : Type) := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × E

/-- Canonical binary encoding of `CDCParams E`. -/
@[expose] def encCDCParams {E : Type} (encE : E ↪ List Bool) : CDCParams E ↪ List Bool :=
  encPair
    (encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))))
    encE

/-- Outer layer-induction registers: `(phase, l, cL, sL, nextC, nextS, g, cIdx)`. -/
abbrev CDCLayer := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- OR-scanner, gate-weight cache, target-gate evaluation cache, and subroutine return phase:
`(bestF, bestW, bestTie, gWeight, evalHit, evalW, targetLayerGate, subRet)`. -/
abbrev CDCScan := Bool × ℕ × Bool × ℕ × Bool × ℕ × ℕ × ℕ

/-- Layer-verification (`CheckLayer`) registers:
`(qGate, v, seenC, seenS, qW, chkRet, qHit)`. -/
abbrev CDCChk := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool

/-- Stack-DFS and subroutine-result registers:
`(curGate, treeW, bitIdx, bitsVal, gLay, gTag, gC1, gC2, wAns)`. -/
abbrev CDCDfs := (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)

/-- Canonical binary encoding of `CDCLayer`. -/
@[expose] def encCDCLayer : CDCLayer ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat
    (encPair encNat (encPair encNat (encPair encNat encNat))))))

/-- Canonical binary encoding of `CDCScan`. -/
@[expose] def encCDCScan : CDCScan ↪ List Bool :=
  encPair encBool (encPair encNat (encPair encBool (encPair encNat
    (encPair encBool (encPair encNat (encPair encNat encNat))))))

/-- Canonical binary encoding of `CDCChk`. -/
@[expose] def encCDCChk : CDCChk ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat
    (encPair encNat (encPair encNat encBool)))))

/-- Canonical binary encoding of `CDCDfs`. -/
@[expose] def encCDCDfs : CDCDfs ↪ List Bool :=
  encPair
    (encPair encNat (encPair encNat (encPair encNat encNat)))
    (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))

/-- Full abstract state of `circuitDCQM`. -/
abbrev CDCState (E SInit SGate SOr SWeight : Type) :=
  CDCParams E × CDCLayer × CDCScan × CDCChk × CDCDfs × SInit × SGate × SOr × SWeight

/-- Canonical binary encoding of `CDCState`. -/
@[expose] def encCDCState {E SInit SGate SOr SWeight : Type}
    (encE : E ↪ List Bool) (encI : SInit ↪ List Bool) (encG : SGate ↪ List Bool)
    (encO : SOr ↪ List Bool) (encW : SWeight ↪ List Bool) :
    CDCState E SInit SGate SOr SWeight ↪ List Bool :=
  encPair (encCDCParams encE)
    (encPair encCDCLayer (encPair encCDCScan (encPair encCDCChk (encPair encCDCDfs
      (encPair encI (encPair encG (encPair encO encW)))))))

/-- Deterministic 4-subroutine backend for `circuitDCQM`:
1. `init`: parses the input into `CDCParams E` (or sets `initOk = false`),
2. `gate`: returns `(layer, tag, c1, c2)` for gate `g` (`tag`: `0` = leaf false, `1` = leaf true,
   `2` = unary AND `c1`, `3` = binary AND `(c1, c2)`, `4` = OR),
3. `orChild`: returns `Bool` deciding `C.orChild g c`,
4. `weight`: returns `w g : ℕ`. -/
structure CircuitDCBackend (E SInit SGate SOr SWeight : Type) where
  /-- Placeholder environment value used before initialization completes. -/
  defaultEnv : E
  /-- Initial state of the input-header parsing subroutine. -/
  initState : SInit
  /-- Placeholder state of the gate-kind subroutine. -/
  defaultGate : SGate
  /-- Placeholder state of the OR-child subroutine. -/
  defaultOr : SOr
  /-- Placeholder state of the gate-weight subroutine. -/
  defaultWeight : SWeight
  /-- Termination predicate of the init subroutine. -/
  initDone : SInit → Bool
  /-- Validity flag returned by a finished init state. -/
  initOk : SInit → Bool
  /-- Decoded circuit parameters and environment from a finished init state. -/
  initParams : SInit → CDCParams E
  /-- Stack/input action emitted by the init subroutine. -/
  actInit : SInit → StackAct
  /-- State transition of the init subroutine. -/
  nextInit : SInit × Option Bool → SInit
  /-- Initialize the gate-kind subroutine for `(env, g)`. -/
  startGate : E × ℕ → SGate
  /-- Termination predicate of the gate-kind subroutine. -/
  gateDone : SGate → Bool
  /-- Decoded `(tag, layer, c1, c2)` gate record from a finished gate state. -/
  gateAns : SGate → ℕ × ℕ × ℕ × ℕ
  /-- Stack/input action emitted by the gate-kind subroutine. -/
  actGate : SGate → StackAct
  /-- State transition of the gate-kind subroutine. -/
  nextGate : SGate × Option Bool → SGate
  /-- Initialize the OR-child subroutine for `(env, g, c)`. -/
  startOr : E × ℕ × ℕ → SOr
  /-- Termination predicate of the OR-child subroutine. -/
  orDone : SOr → Bool
  /-- Boolean answer `C.orChild g c` from a finished OR-child state. -/
  orAns : SOr → Bool
  /-- Stack/input action emitted by the OR-child subroutine. -/
  actOr : SOr → StackAct
  /-- State transition of the OR-child subroutine. -/
  nextOr : SOr × Option Bool → SOr
  /-- Initialize the gate-weight subroutine for `(env, g)`. -/
  startWeight : E × ℕ → SWeight
  /-- Termination predicate of the gate-weight subroutine. -/
  weightDone : SWeight → Bool
  /-- Decoded gate weight `w g` from a finished weight state. -/
  weightAns : SWeight → ℕ
  /-- Stack/input action emitted by the gate-weight subroutine. -/
  actWeight : SWeight → StackAct
  /-- State transition of the gate-weight subroutine. -/
  nextWeight : SWeight × Option Bool → SWeight

/-- Default `CDCParams E` before `init` completes. -/
@[expose] def defaultCDCParams {E : Type} (e0 : E) : CDCParams E :=
  ((0, 0, 0, 0, 0, 0), e0)

theorem defaultCDCParams_eq {E : Type} (e0 : E) :
    defaultCDCParams e0 = ((0, 0, 0, 0, 0, 0), e0) := rfl

/-- Stack-equipped unambiguous circuit double-counting `StackNondetQM` parameterized by `B`. -/
@[simps -isSimp, expose] def circuitDCQM {E SInit SGate SOr SWeight : Type}
    (B : CircuitDCBackend E SInit SGate SOr SWeight) :
    StackNondetQM (CDCState E SInit SGate SOr SWeight) where
  init :=
    (defaultCDCParams B.defaultEnv,
      (0, 0, 0, 0, 0, 0, 0, 0),
      (false, 0, false, 0, false, 0, 0, 0),
      (0, 0, 0, 0, 0, 0, false),
      ((0, 0, 0, 0), (0, 0, 0, 0, 0)),
      B.initState, B.defaultGate, B.defaultOr, B.defaultWeight)
  action st :=
    let (((_, bitsN, _, _, _, _), _), (phase, _, _, _, _, _, _, _), _, _,
      ((_, _, bitIdx, bitsVal), _), sI, sG, sO, sW) := st
    if phase = 0 then if B.initDone sI then .nop else B.actInit sI
    else if phase = 15 then .branch
    else if phase = 18 then if B.gateDone sG then .nop else B.actGate sG
    else if phase = 19 then if B.orDone sO then .nop else B.actOr sO
    else if phase = 20 then if B.weightDone sW then .nop else B.actWeight sW
    else if phase = 21 then .emitAccept
    else if phase = 22 then .emitReject
    else if phase = 28 then if bitIdx < bitsN then .push (decide (bitsVal % 2 = 1)) else .nop
    else if phase = 29 then if bitIdx < bitsN then .branch else .nop
    else if phase = 30 then if bitIdx < bitsN then .pop else .nop
    else .nop
  next p :=
    let st := p.1
    let rep := p.2
    let (params, lay, scan, chk, dfs, sI, sG, sO, sW) := st
    let ((numGates, bitsN, targetLayer, evalMode, targetGate, targetW), env) := params
    let (phase, l, cL, sL, nextC, nextS, g, cIdx) := lay
    let (bestF, bestW, bestTie, gWeight, evalHit, evalW, targetLayerGate, subRet) := scan
    let (qGate, v, seenC, seenS, qW, chkRet, qHit) := chk
    let ((curGate, treeW, bitIdx, bitsVal), (gLay, gTag, gC1, gC2, wAns)) := dfs
    if phase = 0 then
      if B.initDone sI then
        if B.initOk sI then
          let p' := B.initParams sI
          let ((n', b', _, eM', tG', _), env') := p'
          if n' = 0 || b' = 0 then
            (p', (22, 0, 0, 0, 0, 0, 0, 0), scan, chk, dfs, sI, sG, sO, sW)
          else if eM' = 0 then
            (p', (2, 0, 0, 0, 0, 0, 0, 0), (false, 0, false, 0, false, 0, 0, 0), chk, dfs,
              sI, sG, sO, sW)
          else if tG' < n' then
            (p', (18, 0, 0, 0, 0, 0, 0, 0), (false, 0, false, 0, false, 0, 0, 1), chk, dfs,
              sI, B.startGate (env', tG'), sO, sW)
          else
            (p', (22, 0, 0, 0, 0, 0, 0, 0), scan, chk, dfs, sI, sG, sO, sW)
        else
          (params, (22, l, cL, sL, nextC, nextS, g, cIdx), scan, chk, dfs, sI, sG, sO, sW)
      else
        (params, lay, scan, chk, dfs, B.nextInit (sI, rep), sG, sO, sW)
    else if phase = 1 then
      if targetLayer < gLay then
        (params, (22, 0, 0, 0, 0, 0, 0, 0), scan, chk, dfs, sI, sG, sO, sW)
      else
        (params, (2, 0, 0, 0, 0, 0, 0, 0), (false, 0, false, 0, false, 0, gLay, 0), chk, dfs,
          sI, sG, sO, sW)
    else if phase = 2 then
      if g < numGates then
        (params, (18, l, cL, sL, nextC, nextS, g, cIdx),
          (bestF, bestW, bestTie, gWeight, evalHit, evalW, targetLayerGate, 3),
          chk, dfs, sI, B.startGate (env, g), sO, sW)
      else
        (params, (5, l, cL, sL, nextC, nextS, g, cIdx), scan, chk, dfs, sI, sG, sO, sW)
    else if phase = 3 then
      if gLay = 0 ∧ gTag = 1 then
        (params, (20, l, cL, sL, nextC, nextS, g, cIdx),
          (bestF, bestW, bestTie, gWeight, evalHit, evalW, targetLayerGate, 4),
          chk, dfs, sI, sG, sO, B.startWeight (env, g))
      else
        (params, (2, l, cL, sL, nextC, nextS, g + 1, cIdx), scan, chk, dfs, sI, sG, sO, sW)
    else if phase = 4 then
      (params, (2, l, cL + 1, sL + wAns, nextC, nextS, g + 1, cIdx), scan, chk, dfs,
        sI, sG, sO, sW)
    else if phase = 5 then
      if evalMode ≠ 0 ∧ targetLayerGate = l then
        (params, (13, l, cL, sL, nextC, nextS, g, cIdx), scan,
          (targetGate, 0, 0, 0, 0, 6, false), dfs, sI, sG, sO, sW)
      else
        (params, (7, l, cL, sL, nextC, nextS, g, cIdx), scan, chk, dfs, sI, sG, sO, sW)
    else if phase = 6 then
      (params, (7, l, cL, sL, nextC, nextS, g, cIdx),
        (bestF, bestW, bestTie, gWeight, qHit, qW, targetLayerGate, subRet),
        chk, dfs, sI, sG, sO, sW)
    else if phase = 7 then
      if l < targetLayer then
        (params, (8, l, cL, sL, 0, 0, 0, 0), scan, chk, dfs, sI, sG, sO, sW)
      else if evalMode = 0 then
        (params, (21, l, cL, sL, nextC, nextS, g, cIdx), scan, chk, dfs, sI, sG, sO, sW)
      else if evalMode = 1 then
        let ok := evalHit && decide (evalW = targetW)
        (params, (if ok then 21 else 22, l, cL, sL, nextC, nextS, g, cIdx), scan, chk, dfs,
          sI, sG, sO, sW)
      else
        (params, (if evalHit then 21 else 22, l, cL, sL, nextC, nextS, g, cIdx), scan, chk, dfs,
          sI, sG, sO, sW)
    else if phase = 8 then
      if g < numGates then
        (params, (18, l, cL, sL, nextC, nextS, g, cIdx),
          (bestF, bestW, bestTie, gWeight, evalHit, evalW, targetLayerGate, 9),
          chk, dfs, sI, B.startGate (env, g), sO, sW)
      else
        (params, (5, l + 1, nextC, nextS, 0, 0, 0, 0), scan, chk, dfs, sI, sG, sO, sW)
    else if phase = 9 then
      if gLay = l + 1 then
        (params, (20, l, cL, sL, nextC, nextS, g, cIdx),
          (bestF, bestW, bestTie, gWeight, evalHit, evalW, targetLayerGate, 10),
          chk, dfs, sI, sG, sO, B.startWeight (env, g))
      else
        (params, (8, l, cL, sL, nextC, nextS, g + 1, cIdx), scan, chk, dfs, sI, sG, sO, sW)
    else if phase = 10 then
      let scan' := (bestF, bestW, bestTie, wAns, evalHit, evalW, targetLayerGate, subRet)
      if gTag = 2 then
        (params, (13, l, cL, sL, nextC, nextS, g, cIdx), scan',
          (gC1, 0, 0, 0, 0, 11, false), dfs, sI, sG, sO, sW)
      else if gTag = 3 then
        (params, (13, l, cL, sL, nextC, nextS, g, gC2), scan',
          (gC1, 0, 0, 0, 0, 12, false), dfs, sI, sG, sO, sW)
      else if gTag = 4 then
        (params, (23, l, cL, sL, nextC, nextS, g, 0),
          (false, 0, false, wAns, evalHit, evalW, targetLayerGate, subRet),
          chk, dfs, sI, sG, sO, sW)
      else
        (params, (22, l, cL, sL, nextC, nextS, g, cIdx), scan', chk, dfs, sI, sG, sO, sW)
    else if phase = 11 then
      let nextC' := if qHit then nextC + 1 else nextC
      let nextS' := if qHit then nextS + gWeight + qW else nextS
      (params, (8, l, cL, sL, nextC', nextS', g + 1, cIdx), scan, chk, dfs, sI, sG, sO, sW)
    else if phase = 12 then
      if qHit then
        (params, (13, l, cL, sL, nextC, nextS, g, cIdx),
          (bestF, qW, bestTie, gWeight, evalHit, evalW, targetLayerGate, subRet),
          (cIdx, 0, 0, 0, 0, 25, false), dfs, sI, sG, sO, sW)
      else
        (params, (8, l, cL, sL, nextC, nextS, g + 1, cIdx), scan, chk, dfs, sI, sG, sO, sW)
    else if phase = 13 then
      if v < numGates then
        (params, (18, l, cL, sL, nextC, nextS, g, cIdx),
          (bestF, bestW, bestTie, gWeight, evalHit, evalW, targetLayerGate, 14),
          chk, dfs, sI, B.startGate (env, v), sO, sW)
      else if seenC = cL ∧ seenS = sL then
        (params, (chkRet, l, cL, sL, nextC, nextS, g, cIdx), scan, chk, dfs, sI, sG, sO, sW)
      else
        (params, (22, l, cL, sL, nextC, nextS, g, cIdx), scan, chk, dfs, sI, sG, sO, sW)
    else if phase = 14 then
      if gLay = l then
        (params, (15, l, cL, sL, nextC, nextS, g, cIdx), scan, chk, dfs, sI, sG, sO, sW)
      else
        (params, (13, l, cL, sL, nextC, nextS, g, cIdx), scan,
          (qGate, v + 1, seenC, seenS, qW, chkRet, qHit), dfs, sI, sG, sO, sW)
    else if phase = 15 then
      if rep.getD false then
        (params, (16, l, cL, sL, nextC, nextS, g, cIdx), scan, chk,
          ((v, 0, 0, 0), (gLay, gTag, gC1, gC2, wAns)), sI, sG, sO, sW)
      else
        (params, (13, l, cL, sL, nextC, nextS, g, cIdx), scan,
          (qGate, v + 1, seenC, seenS, qW, chkRet, qHit), dfs, sI, sG, sO, sW)
    else if phase = 16 then
      (params, (18, l, cL, sL, nextC, nextS, g, cIdx),
        (bestF, bestW, bestTie, gWeight, evalHit, evalW, targetLayerGate, 17),
        chk, dfs, sI, B.startGate (env, curGate), sO, sW)
    else if phase = 17 then
      (params, (20, l, cL, sL, nextC, nextS, g, cIdx),
        (bestF, bestW, bestTie, gWeight, evalHit, evalW, targetLayerGate, 27),
        chk, dfs, sI, sG, sO, B.startWeight (env, curGate))
    else if phase = 18 then
      if B.gateDone sG then
        let (gl', gt', gc1', gc2') := B.gateAns sG
        (params, (subRet, l, cL, sL, nextC, nextS, g, cIdx), scan, chk,
          ((curGate, treeW, bitIdx, bitsVal), (gl', gt', gc1', gc2', wAns)),
          sI, sG, sO, sW)
      else
        (params, lay, scan, chk, dfs, sI, B.nextGate (sG, rep), sO, sW)
    else if phase = 19 then
      if B.orDone sO then
        let ansN := if B.orAns sO then 1 else 0
        (params, (subRet, l, cL, sL, nextC, nextS, g, cIdx), scan, chk,
          ((curGate, treeW, bitIdx, bitsVal), (gLay, gTag, gC1, gC2, ansN)),
          sI, sG, sO, sW)
      else
        (params, lay, scan, chk, dfs, sI, sG, B.nextOr (sO, rep), sW)
    else if phase = 20 then
      if B.weightDone sW then
        (params, (subRet, l, cL, sL, nextC, nextS, g, cIdx), scan, chk,
          ((curGate, treeW, bitIdx, bitsVal), (gLay, gTag, gC1, gC2, B.weightAns sW)),
          sI, sG, sO, sW)
      else
        (params, lay, scan, chk, dfs, sI, sG, sO, B.nextWeight (sW, rep))
    else if phase = 23 then
      if cIdx < numGates then
        (params, (19, l, cL, sL, nextC, nextS, g, cIdx),
          (bestF, bestW, bestTie, gWeight, evalHit, evalW, targetLayerGate, 24),
          chk, dfs, sI, sG, B.startOr (env, g, cIdx), sW)
      else if bestF && bestTie then
        (params, (22, l, cL, sL, nextC, nextS, g, cIdx), scan, chk, dfs, sI, sG, sO, sW)
      else
        let nextC' := if bestF then nextC + 1 else nextC
        let nextS' := if bestF then nextS + gWeight + bestW else nextS
        (params, (8, l, cL, sL, nextC', nextS', g + 1, cIdx), scan, chk, dfs, sI, sG, sO, sW)
    else if phase = 24 then
      if wAns = 1 then
        (params, (13, l, cL, sL, nextC, nextS, g, cIdx), scan,
          (cIdx, 0, 0, 0, 0, 26, false), dfs, sI, sG, sO, sW)
      else
        (params, (23, l, cL, sL, nextC, nextS, g, cIdx + 1), scan, chk, dfs, sI, sG, sO, sW)
    else if phase = 25 then
      let nextC' := if qHit then nextC + 1 else nextC
      let nextS' := if qHit then nextS + gWeight + bestW + qW else nextS
      (params, (8, l, cL, sL, nextC', nextS', g + 1, cIdx), scan, chk, dfs, sI, sG, sO, sW)
    else if phase = 26 then
      let (f', w', ti') := if qHit then updateBestChild (bestF, bestW, bestTie) qW
        else (bestF, bestW, bestTie)
      (params, (23, l, cL, sL, nextC, nextS, g, cIdx + 1),
        (f', w', ti', gWeight, evalHit, evalW, targetLayerGate, subRet),
        chk, dfs, sI, sG, sO, sW)
    else if phase = 27 then
      let tw' := treeW + wAns
      if gTag = 1 then
        (params, (30, l, cL, sL, nextC, nextS, g, cIdx), scan, chk,
          ((curGate, tw', 0, 0), (gLay, gTag, gC1, gC2, wAns)), sI, sG, sO, sW)
      else if gTag = 2 then
        (params, (16, l, cL, sL, nextC, nextS, g, cIdx), scan, chk,
          ((gC1, tw', 0, 0), (gLay, gTag, gC1, gC2, wAns)), sI, sG, sO, sW)
      else if gTag = 3 then
        (params, (28, l, cL, sL, nextC, nextS, g, cIdx), scan, chk,
          ((gC1, tw', 0, gC2), (gLay, gTag, gC1, gC2, wAns)), sI, sG, sO, sW)
      else if gTag = 4 then
        (params, (29, l, cL, sL, nextC, nextS, g, cIdx), scan, chk,
          ((curGate, tw', 0, 0), (gLay, gTag, gC1, gC2, wAns)), sI, sG, sO, sW)
      else
        (params, (22, l, cL, sL, nextC, nextS, g, cIdx), scan, chk, dfs, sI, sG, sO, sW)
    else if phase = 28 then
      if bitIdx < bitsN then
        (params, (28, l, cL, sL, nextC, nextS, g, cIdx), scan, chk,
          ((curGate, treeW, bitIdx + 1, bitsVal / 2), (gLay, gTag, gC1, gC2, wAns)),
          sI, sG, sO, sW)
      else
        (params, (16, l, cL, sL, nextC, nextS, g, cIdx), scan, chk, dfs, sI, sG, sO, sW)
    else if phase = 29 then
      if bitIdx < bitsN then
        let bv' := 2 * bitsVal + if rep.getD false then 1 else 0
        (params, (29, l, cL, sL, nextC, nextS, g, cIdx), scan, chk,
          ((curGate, treeW, bitIdx + 1, bv'), (gLay, gTag, gC1, gC2, wAns)),
          sI, sG, sO, sW)
      else if bitsVal < numGates then
        (params, (19, l, cL, sL, nextC, nextS, g, cIdx),
          (bestF, bestW, bestTie, gWeight, evalHit, evalW, targetLayerGate, 31),
          chk, dfs, sI, sG, B.startOr (env, curGate, bitsVal), sW)
      else
        (params, (22, l, cL, sL, nextC, nextS, g, cIdx), scan, chk, dfs, sI, sG, sO, sW)
    else if phase = 30 then
      if bitIdx < bitsN then
        match rep with
        | none =>
          if bitIdx = 0 then
            let qHit' := if v = qGate then true else qHit
            let qW' := if v = qGate then treeW else qW
            (params, (13, l, cL, sL, nextC, nextS, g, cIdx), scan,
              (qGate, v + 1, seenC + 1, seenS + treeW, qW', chkRet, qHit'),
              dfs, sI, sG, sO, sW)
          else
            (params, (22, l, cL, sL, nextC, nextS, g, cIdx), scan, chk, dfs, sI, sG, sO, sW)
        | some b =>
          let bv' := 2 * bitsVal + if b then 1 else 0
          (params, (30, l, cL, sL, nextC, nextS, g, cIdx), scan, chk,
            ((curGate, treeW, bitIdx + 1, bv'), (gLay, gTag, gC1, gC2, wAns)),
            sI, sG, sO, sW)
      else
        (params, (16, l, cL, sL, nextC, nextS, g, cIdx), scan, chk,
          ((bitsVal, treeW, 0, 0), (gLay, gTag, gC1, gC2, wAns)), sI, sG, sO, sW)
    else if phase = 31 then
      if wAns = 1 then
        (params, (16, l, cL, sL, nextC, nextS, g, cIdx), scan, chk,
          ((bitsVal, treeW, 0, 0), (gLay, gTag, gC1, gC2, wAns)), sI, sG, sO, sW)
      else
        (params, (22, l, cL, sL, nextC, nextS, g, cIdx), scan, chk, dfs, sI, sG, sO, sW)
    else
      (params, (22, l, cL, sL, nextC, nextS, g, cIdx), scan, chk, dfs, sI, sG, sO, sW)

/-! ### 2. `PolyTimeLinSpace` Preservation for `circuitDCQM` -/

/-- `PolyTimeLinSpace` bundle for all callbacks of a `CircuitDCBackend`. -/
structure CircuitDCBackendPTLS {E SInit SGate SOr SWeight : Type}
    (B : CircuitDCBackend E SInit SGate SOr SWeight)
    (encE : E ↪ List Bool) (encI : SInit ↪ List Bool) (encG : SGate ↪ List Bool)
    (encO : SOr ↪ List Bool) (encW : SWeight ↪ List Bool) : Prop where
  initDone : PolyTimeLinSpace B.initDone encI encBool
  initOk : PolyTimeLinSpace B.initOk encI encBool
  initParams : PolyTimeLinSpace B.initParams encI (encCDCParams encE)
  actInit : PolyTimeLinSpace B.actInit encI encStackAct
  nextInit : PolyTimeLinSpace B.nextInit (encPair encI (encOption encBool)) encI
  startGate : PolyTimeLinSpace B.startGate (encPair encE encNat) encG
  gateDone : PolyTimeLinSpace B.gateDone encG encBool
  gateAns : PolyTimeLinSpace B.gateAns encG
    (encPair encNat (encPair encNat (encPair encNat encNat)))
  actGate : PolyTimeLinSpace B.actGate encG encStackAct
  nextGate : PolyTimeLinSpace B.nextGate (encPair encG (encOption encBool)) encG
  startOr : PolyTimeLinSpace B.startOr (encPair encE (encPair encNat encNat)) encO
  orDone : PolyTimeLinSpace B.orDone encO encBool
  orAns : PolyTimeLinSpace B.orAns encO encBool
  actOr : PolyTimeLinSpace B.actOr encO encStackAct
  nextOr : PolyTimeLinSpace B.nextOr (encPair encO (encOption encBool)) encO
  startWeight : PolyTimeLinSpace B.startWeight (encPair encE encNat) encW
  weightDone : PolyTimeLinSpace B.weightDone encW encBool
  weightAns : PolyTimeLinSpace B.weightAns encW encNat
  actWeight : PolyTimeLinSpace B.actWeight encW encStackAct
  nextWeight : PolyTimeLinSpace B.nextWeight (encPair encW (encOption encBool)) encW

theorem circuitDCQM_action_ptls {E SInit SGate SOr SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
    {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
    {B : CircuitDCBackend E SInit SGate SOr SWeight}
    (hB : CircuitDCBackendPTLS B encE encI encG encO encW) :
    PolyTimeLinSpace (circuitDCQM B).action (encCDCState encE encI encG encO encW) encStackAct := by
  let encS := encCDCState encE encI encG encO encW
  have hpar : PolyTimeLinSpace (fun st : CDCState E SInit SGate SOr SWeight => st.1)
      encS (encCDCParams encE) := PolyTimeLinSpace.fst
  have hbitsN := hpar.fst'.snd'.fst'
  have hr1 : PolyTimeLinSpace (fun st : CDCState E SInit SGate SOr SWeight => st.2)
      encS _ := PolyTimeLinSpace.snd
  have hph := hr1.fst'.fst'
  have hr2 := hr1.snd'
  have hr3 := hr2.snd'
  have hr4 := hr3.snd'
  have hdfs := hr4.fst'
  have hbitIdx := hdfs.fst'.snd'.snd'.fst'
  have hbitsVal := hdfs.fst'.snd'.snd'.snd'
  have hsI := hr4.snd'.fst'
  have hsG := hr4.snd'.snd'.fst'
  have hsO := hr4.snd'.snd'.snd'.fst'
  have hsW := hr4.snd'.snd'.snd'.snd'
  have h0 := (hB.initDone.comp hsI).ite (PolyTimeLinSpace.const StackAct.nop) (hB.actInit.comp hsI)
  have h18 := (hB.gateDone.comp hsG).ite (PolyTimeLinSpace.const StackAct.nop) (hB.actGate.comp hsG)
  have h19 := (hB.orDone.comp hsO).ite (PolyTimeLinSpace.const StackAct.nop) (hB.actOr.comp hsO)
  have h20 := (hB.weightDone.comp hsW).ite (PolyTimeLinSpace.const StackAct.nop)
    (hB.actWeight.comp hsW)
  have h28 := PolyTimeLinSpace.iteDecide (hbitIdx.natLt hbitsN)
    (PolyTimeLinSpace.stackAct_push ((hbitsVal.natMod (PolyTimeLinSpace.const 2)).eq
      (PolyTimeLinSpace.const 1)))
    (PolyTimeLinSpace.const StackAct.nop)
  have h29 := PolyTimeLinSpace.iteDecide (hbitIdx.natLt hbitsN)
    (PolyTimeLinSpace.const (encB := encStackAct) StackAct.branch)
    (PolyTimeLinSpace.const (encB := encStackAct) StackAct.nop)
  have h30 := PolyTimeLinSpace.iteDecide (hbitIdx.natLt hbitsN)
    (PolyTimeLinSpace.const (encB := encStackAct) StackAct.pop)
    (PolyTimeLinSpace.const (encB := encStackAct) StackAct.nop)
  refine (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 0)) h0
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 15))
      (PolyTimeLinSpace.const StackAct.branch)
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 18)) h18
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 19)) h19
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 20)) h20
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 21))
      (PolyTimeLinSpace.const StackAct.emitAccept)
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 22))
      (PolyTimeLinSpace.const StackAct.emitReject)
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 28)) h28
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 29)) h29
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 30)) h30
      (PolyTimeLinSpace.const StackAct.nop))))))))))).of_fun_eq fun st => by
    rcases st with ⟨⟨⟨_, _, _, _, _, _⟩, _⟩, ⟨_, _, _, _, _, _, _, _⟩, _, _,
      ⟨⟨_, _, _, _⟩, _⟩, _, _, _, _⟩
    rfl

private theorem updateBestChild_ptls {α : Type} {encA : α ↪ List Bool}
    {f : α → Bool} {bW : α → ℕ} {ti : α → Bool} {wC : α → ℕ}
    (hf : PolyTimeLinSpace f encA encBool) (hbW : PolyTimeLinSpace bW encA encNat)
    (hti : PolyTimeLinSpace ti encA encBool) (hwC : PolyTimeLinSpace wC encA encNat) :
    PolyTimeLinSpace (fun a => updateBestChild (f a, bW a, ti a) (wC a)) encA
      (encPair encBool (encPair encNat encBool)) :=
  ((hf.boolNot).ite
    ((PolyTimeLinSpace.const true).prod (hwC.prod (PolyTimeLinSpace.const false)))
    (PolyTimeLinSpace.iteDecide (hwC.natLt hbW)
      ((PolyTimeLinSpace.const true).prod (hwC.prod (PolyTimeLinSpace.const false)))
      (PolyTimeLinSpace.iteDecide (hwC.eq hbW)
        ((PolyTimeLinSpace.const true).prod (hbW.prod (PolyTimeLinSpace.const true)))
        ((PolyTimeLinSpace.const true).prod (hbW.prod hti))))).of_fun_eq fun _ => rfl

theorem circuitDCQM_next_ptls {E SInit SGate SOr SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
    {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
    {B : CircuitDCBackend E SInit SGate SOr SWeight}
    (hB : CircuitDCBackendPTLS B encE encI encG encO encW) :
    PolyTimeLinSpace (circuitDCQM B).next
      (encPair (encCDCState encE encI encG encO encW) (encOption encBool))
      (encCDCState encE encI encG encO encW) := by
  let encS := encCDCState encE encI encG encO encW
  let encP := encPair encS (encOption encBool)
  have hst : PolyTimeLinSpace (fun p : CDCState E SInit SGate SOr SWeight × Option Bool => p.1)
      encP encS := PolyTimeLinSpace.fst
  have hrep : PolyTimeLinSpace (fun p : CDCState E SInit SGate SOr SWeight × Option Bool => p.2)
      encP (encOption encBool) := PolyTimeLinSpace.snd
  have hrepB : PolyTimeLinSpace (fun p : CDCState E SInit SGate SOr SWeight × Option Bool =>
      p.2.getD false) encP encBool :=
    PolyTimeLinSpace.optionBoolCases hrep (PolyTimeLinSpace.const false)
      (PolyTimeLinSpace.const false) (PolyTimeLinSpace.const true) |>.of_fun_eq fun p => by
        cases p.2 with | none => rfl | some b => cases b <;> rfl
  have hpar := hst.fst'
  have hnums := hpar.fst'
  have henv := hpar.snd'
  have hN := hnums.fst'
  have hbitsN := hnums.snd'.fst'
  have htLay := hnums.snd'.snd'.fst'
  have heMode := hnums.snd'.snd'.snd'.fst'
  have htGate := hnums.snd'.snd'.snd'.snd'.fst'
  have htW := hnums.snd'.snd'.snd'.snd'.snd'
  have hlay := hst.snd'.fst'
  have hph := hlay.fst'
  have hl := hlay.snd'.fst'
  have hcL := hlay.snd'.snd'.fst'
  have hsL := hlay.snd'.snd'.snd'.fst'
  have hnextC := hlay.snd'.snd'.snd'.snd'.fst'
  have hnextS := hlay.snd'.snd'.snd'.snd'.snd'.fst'
  have hg := hlay.snd'.snd'.snd'.snd'.snd'.snd'.fst'
  have hcIdx := hlay.snd'.snd'.snd'.snd'.snd'.snd'.snd'
  have hscan := hst.snd'.snd'.fst'
  have hbestF := hscan.fst'
  have hbestW := hscan.snd'.fst'
  have hbestTie := hscan.snd'.snd'.fst'
  have hgWeight := hscan.snd'.snd'.snd'.fst'
  have hevalHit := hscan.snd'.snd'.snd'.snd'.fst'
  have hevalW := hscan.snd'.snd'.snd'.snd'.snd'.fst'
  have htLayG := hscan.snd'.snd'.snd'.snd'.snd'.snd'.fst'
  have hsubRet := hscan.snd'.snd'.snd'.snd'.snd'.snd'.snd'
  have hchk := hst.snd'.snd'.snd'.fst'
  have hqGate := hchk.fst'
  have hv := hchk.snd'.fst'
  have hseenC := hchk.snd'.snd'.fst'
  have hseenS := hchk.snd'.snd'.snd'.fst'
  have hqW := hchk.snd'.snd'.snd'.snd'.fst'
  have hchkRet := hchk.snd'.snd'.snd'.snd'.snd'.fst'
  have hqHit := hchk.snd'.snd'.snd'.snd'.snd'.snd'
  have hdfs := hst.snd'.snd'.snd'.snd'.fst'
  have hcurG := hdfs.fst'.fst'
  have htreeW := hdfs.fst'.snd'.fst'
  have hbitIdx := hdfs.fst'.snd'.snd'.fst'
  have hbitsVal := hdfs.fst'.snd'.snd'.snd'
  have hgLay := hdfs.snd'.fst'
  have hgTag := hdfs.snd'.snd'.fst'
  have hgC1 := hdfs.snd'.snd'.snd'.fst'
  have hgC2 := hdfs.snd'.snd'.snd'.snd'.fst'
  have hwAns := hdfs.snd'.snd'.snd'.snd'.snd'
  have hsubs := hst.snd'.snd'.snd'.snd'.snd'
  have hsI := hsubs.fst'
  have hsG := hsubs.snd'.fst'
  have hsO := hsubs.snd'.snd'.fst'
  have hsW := hsubs.snd'.snd'.snd'
  have mkL : ∀ {a1 a2 a3 a4 a5 a6 a7 a8 : CDCState E SInit SGate SOr SWeight × Option Bool → ℕ},
      PolyTimeLinSpace a1 encP encNat → PolyTimeLinSpace a2 encP encNat →
      PolyTimeLinSpace a3 encP encNat → PolyTimeLinSpace a4 encP encNat →
      PolyTimeLinSpace a5 encP encNat → PolyTimeLinSpace a6 encP encNat →
      PolyTimeLinSpace a7 encP encNat → PolyTimeLinSpace a8 encP encNat →
      PolyTimeLinSpace (fun p => (a1 p, a2 p, a3 p, a4 p, a5 p, a6 p, a7 p, a8 p))
        encP encCDCLayer :=
    fun h1 h2 h3 h4 h5 h6 h7 h8 =>
      h1.prod (h2.prod (h3.prod (h4.prod (h5.prod (h6.prod (h7.prod h8))))))
  have mkSc : ∀ {a1 a3 a5 : CDCState E SInit SGate SOr SWeight × Option Bool → Bool}
      {a2 a4 a6 a7 a8 : CDCState E SInit SGate SOr SWeight × Option Bool → ℕ},
      PolyTimeLinSpace a1 encP encBool → PolyTimeLinSpace a2 encP encNat →
      PolyTimeLinSpace a3 encP encBool → PolyTimeLinSpace a4 encP encNat →
      PolyTimeLinSpace a5 encP encBool → PolyTimeLinSpace a6 encP encNat →
      PolyTimeLinSpace a7 encP encNat → PolyTimeLinSpace a8 encP encNat →
      PolyTimeLinSpace (fun p => (a1 p, a2 p, a3 p, a4 p, a5 p, a6 p, a7 p, a8 p))
        encP encCDCScan :=
    fun h1 h2 h3 h4 h5 h6 h7 h8 =>
      h1.prod (h2.prod (h3.prod (h4.prod (h5.prod (h6.prod (h7.prod h8))))))
  have mkCk : ∀ {a1 a2 a3 a4 a5 a6 : CDCState E SInit SGate SOr SWeight × Option Bool → ℕ}
      {a7 : CDCState E SInit SGate SOr SWeight × Option Bool → Bool},
      PolyTimeLinSpace a1 encP encNat → PolyTimeLinSpace a2 encP encNat →
      PolyTimeLinSpace a3 encP encNat → PolyTimeLinSpace a4 encP encNat →
      PolyTimeLinSpace a5 encP encNat → PolyTimeLinSpace a6 encP encNat →
      PolyTimeLinSpace a7 encP encBool →
      PolyTimeLinSpace (fun p => (a1 p, a2 p, a3 p, a4 p, a5 p, a6 p, a7 p)) encP encCDCChk :=
    fun h1 h2 h3 h4 h5 h6 h7 => h1.prod (h2.prod (h3.prod (h4.prod (h5.prod (h6.prod h7)))))
  have mkDf : ∀ {a1 a2 a3 a4 a5 a6 a7 a8 a9 : CDCState E SInit SGate SOr SWeight × Option Bool → ℕ},
      PolyTimeLinSpace a1 encP encNat → PolyTimeLinSpace a2 encP encNat →
      PolyTimeLinSpace a3 encP encNat → PolyTimeLinSpace a4 encP encNat →
      PolyTimeLinSpace a5 encP encNat → PolyTimeLinSpace a6 encP encNat →
      PolyTimeLinSpace a7 encP encNat → PolyTimeLinSpace a8 encP encNat →
      PolyTimeLinSpace a9 encP encNat →
      PolyTimeLinSpace (fun p => ((a1 p, a2 p, a3 p, a4 p), (a5 p, a6 p, a7 p, a8 p, a9 p)))
        encP encCDCDfs :=
    fun h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      (h1.prod (h2.prod (h3.prod h4))).prod (h5.prod (h6.prod (h7.prod (h8.prod h9))))
  have mkSt : ∀ {fp : _ → CDCParams E} {fl : _ → CDCLayer} {fsc : _ → CDCScan} {fck : _ → CDCChk}
      {fdf : _ → CDCDfs} {fi : _ → SInit} {fg' : _ → SGate} {fo : _ → SOr} {fw : _ → SWeight},
      PolyTimeLinSpace fp encP (encCDCParams encE) → PolyTimeLinSpace fl encP encCDCLayer →
      PolyTimeLinSpace fsc encP encCDCScan → PolyTimeLinSpace fck encP encCDCChk →
      PolyTimeLinSpace fdf encP encCDCDfs → PolyTimeLinSpace fi encP encI →
      PolyTimeLinSpace fg' encP encG → PolyTimeLinSpace fo encP encO →
      PolyTimeLinSpace fw encP encW →
      PolyTimeLinSpace (fun p => (fp p, fl p, fsc p, fck p, fdf p, fi p, fg' p, fo p, fw p))
        encP encS :=
    fun h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      h1.prod (h2.prod (h3.prod (h4.prod (h5.prod (h6.prod (h7.prod (h8.prod h9)))))))
  have c0 := PolyTimeLinSpace.const (encA := encP) (encB := encNat) 0
  have c1 := PolyTimeLinSpace.const (encA := encP) (encB := encNat) 1
  have c2 := PolyTimeLinSpace.const (encA := encP) (encB := encNat) 2
  have cF := PolyTimeLinSpace.const (encA := encP) (encB := encBool) false
  have cT := PolyTimeLinSpace.const (encA := encP) (encB := encBool) true
  have hRej := mkSt hpar (mkL (PolyTimeLinSpace.const 22) hl hcL hsL hnextC hnextS hg hcIdx)
    hscan hchk hdfs hsI hsG hsO hsW
  -- Branch 0: INIT
  have hp' := hB.initParams.comp hsI
  have hn' := hp'.fst'.fst'
  have hb' := hp'.fst'.snd'.fst'
  have heM' := hp'.fst'.snd'.snd'.snd'.fst'
  have htG' := hp'.fst'.snd'.snd'.snd'.snd'.fst'
  have henv' := hp'.snd'
  have hbr0 := (hB.initDone.comp hsI).ite
    ((hB.initOk.comp hsI).ite
      (((hn'.eq c0).boolOr (hb'.eq c0)).ite
        (mkSt hp' (mkL (PolyTimeLinSpace.const 22) c0 c0 c0 c0 c0 c0 c0)
          hscan hchk hdfs hsI hsG hsO hsW)
        (PolyTimeLinSpace.iteDecide (heM'.eq c0)
          (mkSt hp' (mkL c2 c0 c0 c0 c0 c0 c0 c0)
            (mkSc cF c0 cF c0 cF c0 c0 c0) hchk hdfs hsI hsG hsO hsW)
          (PolyTimeLinSpace.iteDecide (htG'.natLt hn')
            (mkSt hp' (mkL (PolyTimeLinSpace.const 18) c0 c0 c0 c0 c0 c0 c0)
              (mkSc cF c0 cF c0 cF c0 c0 c1) hchk hdfs hsI
              (hB.startGate.comp (henv'.prod htG')) hsO hsW)
            (mkSt hp' (mkL (PolyTimeLinSpace.const 22) c0 c0 c0 c0 c0 c0 c0)
              hscan hchk hdfs hsI hsG hsO hsW))))
      hRej)
    (mkSt hpar hlay hscan hchk hdfs (hB.nextInit.comp (hsI.prod hrep)) hsG hsO hsW)
  have hbr1 := PolyTimeLinSpace.iteDecide (htLay.natLt hgLay)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 22) c0 c0 c0 c0 c0 c0 c0)
      hscan hchk hdfs hsI hsG hsO hsW)
    (mkSt hpar (mkL c2 c0 c0 c0 c0 c0 c0 c0)
      (mkSc cF c0 cF c0 cF c0 hgLay c0) hchk hdfs hsI hsG hsO hsW)
  have hbr2 := PolyTimeLinSpace.iteDecide (hg.natLt hN)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 18) hl hcL hsL hnextC hnextS hg hcIdx)
      (mkSc hbestF hbestW hbestTie hgWeight hevalHit hevalW htLayG (PolyTimeLinSpace.const 3))
      hchk hdfs hsI (hB.startGate.comp (henv.prod hg)) hsO hsW)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 5) hl hcL hsL hnextC hnextS hg hcIdx)
      hscan hchk hdfs hsI hsG hsO hsW)
  have hbr3 := ((hgLay.eq c0).boolAnd (hgTag.eq c1)).ite
    (mkSt hpar (mkL (PolyTimeLinSpace.const 20) hl hcL hsL hnextC hnextS hg hcIdx)
      (mkSc hbestF hbestW hbestTie hgWeight hevalHit hevalW htLayG (PolyTimeLinSpace.const 4))
      hchk hdfs hsI hsG hsO (hB.startWeight.comp (henv.prod hg)))
    (mkSt hpar (mkL c2 hl hcL hsL hnextC hnextS hg.natSucc hcIdx)
      hscan hchk hdfs hsI hsG hsO hsW)
  have hbr4 := mkSt hpar
    (mkL c2 hl hcL.natSucc (hsL.natAdd hwAns) hnextC hnextS hg.natSucc hcIdx)
    hscan hchk hdfs hsI hsG hsO hsW
  have hbr5 := (((heMode.eq c0).boolNot).boolAnd (htLayG.eq hl)).ite
    (mkSt hpar (mkL (PolyTimeLinSpace.const 13) hl hcL hsL hnextC hnextS hg hcIdx)
      hscan (mkCk htGate c0 c0 c0 c0 (PolyTimeLinSpace.const 6) cF) hdfs hsI hsG hsO hsW)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 7) hl hcL hsL hnextC hnextS hg hcIdx)
      hscan hchk hdfs hsI hsG hsO hsW)
  have hbr6 := mkSt hpar (mkL (PolyTimeLinSpace.const 7) hl hcL hsL hnextC hnextS hg hcIdx)
    (mkSc hbestF hbestW hbestTie hgWeight hqHit hqW htLayG hsubRet)
    hchk hdfs hsI hsG hsO hsW
  have hbr7 := PolyTimeLinSpace.iteDecide (hl.natLt htLay)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 8) hl hcL hsL c0 c0 c0 c0)
      hscan hchk hdfs hsI hsG hsO hsW)
    (PolyTimeLinSpace.iteDecide (heMode.eq c0)
      (mkSt hpar (mkL (PolyTimeLinSpace.const 21) hl hcL hsL hnextC hnextS hg hcIdx)
        hscan hchk hdfs hsI hsG hsO hsW)
      (PolyTimeLinSpace.iteDecide (heMode.eq c1)
        (mkSt hpar (mkL ((hevalHit.boolAnd (hevalW.eq htW)).ite
          (PolyTimeLinSpace.const 21) (PolyTimeLinSpace.const 22))
          hl hcL hsL hnextC hnextS hg hcIdx) hscan hchk hdfs hsI hsG hsO hsW)
        (mkSt hpar (mkL (hevalHit.ite (PolyTimeLinSpace.const 21) (PolyTimeLinSpace.const 22))
          hl hcL hsL hnextC hnextS hg hcIdx) hscan hchk hdfs hsI hsG hsO hsW)))
  have hbr8 := PolyTimeLinSpace.iteDecide (hg.natLt hN)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 18) hl hcL hsL hnextC hnextS hg hcIdx)
      (mkSc hbestF hbestW hbestTie hgWeight hevalHit hevalW htLayG (PolyTimeLinSpace.const 9))
      hchk hdfs hsI (hB.startGate.comp (henv.prod hg)) hsO hsW)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 5) hl.natSucc hnextC hnextS c0 c0 c0 c0)
      hscan hchk hdfs hsI hsG hsO hsW)
  have hbr9 := PolyTimeLinSpace.iteDecide (hgLay.eq hl.natSucc)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 20) hl hcL hsL hnextC hnextS hg hcIdx)
      (mkSc hbestF hbestW hbestTie hgWeight hevalHit hevalW htLayG (PolyTimeLinSpace.const 10))
      hchk hdfs hsI hsG hsO (hB.startWeight.comp (henv.prod hg)))
    (mkSt hpar (mkL (PolyTimeLinSpace.const 8) hl hcL hsL hnextC hnextS hg.natSucc hcIdx)
      hscan hchk hdfs hsI hsG hsO hsW)
  have hscan10 := mkSc hbestF hbestW hbestTie hwAns hevalHit hevalW htLayG hsubRet
  have hbr10 := PolyTimeLinSpace.iteDecide (hgTag.eq c2)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 13) hl hcL hsL hnextC hnextS hg hcIdx)
      hscan10 (mkCk hgC1 c0 c0 c0 c0 (PolyTimeLinSpace.const 11) cF) hdfs hsI hsG hsO hsW)
    (PolyTimeLinSpace.iteDecide (hgTag.eq (PolyTimeLinSpace.const 3))
      (mkSt hpar (mkL (PolyTimeLinSpace.const 13) hl hcL hsL hnextC hnextS hg hgC2)
        hscan10 (mkCk hgC1 c0 c0 c0 c0 (PolyTimeLinSpace.const 12) cF) hdfs hsI hsG hsO hsW)
      (PolyTimeLinSpace.iteDecide (hgTag.eq (PolyTimeLinSpace.const 4))
        (mkSt hpar (mkL (PolyTimeLinSpace.const 23) hl hcL hsL hnextC hnextS hg c0)
          (mkSc cF c0 cF hwAns hevalHit hevalW htLayG hsubRet) hchk hdfs hsI hsG hsO hsW)
        (mkSt hpar (mkL (PolyTimeLinSpace.const 22) hl hcL hsL hnextC hnextS hg hcIdx)
          hscan10 hchk hdfs hsI hsG hsO hsW)))
  have hbr11 := mkSt hpar (mkL (PolyTimeLinSpace.const 8) hl hcL hsL
    (hqHit.ite hnextC.natSucc hnextC)
    (hqHit.ite ((hnextS.natAdd hgWeight).natAdd hqW) hnextS) hg.natSucc hcIdx)
    hscan hchk hdfs hsI hsG hsO hsW
  have hbr12 := hqHit.ite
    (mkSt hpar (mkL (PolyTimeLinSpace.const 13) hl hcL hsL hnextC hnextS hg hcIdx)
      (mkSc hbestF hqW hbestTie hgWeight hevalHit hevalW htLayG hsubRet)
      (mkCk hcIdx c0 c0 c0 c0 (PolyTimeLinSpace.const 25) cF) hdfs hsI hsG hsO hsW)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 8) hl hcL hsL hnextC hnextS hg.natSucc hcIdx)
      hscan hchk hdfs hsI hsG hsO hsW)
  have hbr13 := PolyTimeLinSpace.iteDecide (hv.natLt hN)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 18) hl hcL hsL hnextC hnextS hg hcIdx)
      (mkSc hbestF hbestW hbestTie hgWeight hevalHit hevalW htLayG (PolyTimeLinSpace.const 14))
      hchk hdfs hsI (hB.startGate.comp (henv.prod hv)) hsO hsW)
    (((hseenC.eq hcL).boolAnd (hseenS.eq hsL)).ite
      (mkSt hpar (mkL hchkRet hl hcL hsL hnextC hnextS hg hcIdx)
        hscan hchk hdfs hsI hsG hsO hsW) hRej)
  have hbr14 := PolyTimeLinSpace.iteDecide (hgLay.eq hl)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 15) hl hcL hsL hnextC hnextS hg hcIdx)
      hscan hchk hdfs hsI hsG hsO hsW)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 13) hl hcL hsL hnextC hnextS hg hcIdx)
      hscan (mkCk hqGate hv.natSucc hseenC hseenS hqW hchkRet hqHit) hdfs hsI hsG hsO hsW)
  have hbr15 := hrepB.ite
    (mkSt hpar (mkL (PolyTimeLinSpace.const 16) hl hcL hsL hnextC hnextS hg hcIdx)
      hscan hchk (mkDf hv c0 c0 c0 hgLay hgTag hgC1 hgC2 hwAns) hsI hsG hsO hsW)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 13) hl hcL hsL hnextC hnextS hg hcIdx)
      hscan (mkCk hqGate hv.natSucc hseenC hseenS hqW hchkRet hqHit) hdfs hsI hsG hsO hsW)
  have hbr16 := mkSt hpar (mkL (PolyTimeLinSpace.const 18) hl hcL hsL hnextC hnextS hg hcIdx)
    (mkSc hbestF hbestW hbestTie hgWeight hevalHit hevalW htLayG (PolyTimeLinSpace.const 17))
    hchk hdfs hsI (hB.startGate.comp (henv.prod hcurG)) hsO hsW
  have hbr17 := mkSt hpar (mkL (PolyTimeLinSpace.const 20) hl hcL hsL hnextC hnextS hg hcIdx)
    (mkSc hbestF hbestW hbestTie hgWeight hevalHit hevalW htLayG (PolyTimeLinSpace.const 27))
    hchk hdfs hsI hsG hsO (hB.startWeight.comp (henv.prod hcurG))
  have hga := hB.gateAns.comp hsG
  have hbr18 := (hB.gateDone.comp hsG).ite
    (mkSt hpar (mkL hsubRet hl hcL hsL hnextC hnextS hg hcIdx) hscan hchk
      (mkDf hcurG htreeW hbitIdx hbitsVal hga.fst' hga.snd'.fst' hga.snd'.snd'.fst'
        hga.snd'.snd'.snd' hwAns) hsI hsG hsO hsW)
    (mkSt hpar hlay hscan hchk hdfs hsI (hB.nextGate.comp (hsG.prod hrep)) hsO hsW)
  have hbr19 := (hB.orDone.comp hsO).ite
    (mkSt hpar (mkL hsubRet hl hcL hsL hnextC hnextS hg hcIdx) hscan hchk
      (mkDf hcurG htreeW hbitIdx hbitsVal hgLay hgTag hgC1 hgC2 ((hB.orAns.comp hsO).ite c1 c0))
      hsI hsG hsO hsW)
    (mkSt hpar hlay hscan hchk hdfs hsI hsG (hB.nextOr.comp (hsO.prod hrep)) hsW)
  have hbr20 := (hB.weightDone.comp hsW).ite
    (mkSt hpar (mkL hsubRet hl hcL hsL hnextC hnextS hg hcIdx) hscan hchk
      (mkDf hcurG htreeW hbitIdx hbitsVal hgLay hgTag hgC1 hgC2 (hB.weightAns.comp hsW))
      hsI hsG hsO hsW)
    (mkSt hpar hlay hscan hchk hdfs hsI hsG hsO (hB.nextWeight.comp (hsW.prod hrep)))
  have hbr23 := PolyTimeLinSpace.iteDecide (hcIdx.natLt hN)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 19) hl hcL hsL hnextC hnextS hg hcIdx)
      (mkSc hbestF hbestW hbestTie hgWeight hevalHit hevalW htLayG (PolyTimeLinSpace.const 24))
      hchk hdfs hsI hsG (hB.startOr.comp (henv.prod (hg.prod hcIdx))) hsW)
    ((hbestF.boolAnd hbestTie).ite hRej
      (mkSt hpar (mkL (PolyTimeLinSpace.const 8) hl hcL hsL
        (hbestF.ite hnextC.natSucc hnextC)
        (hbestF.ite ((hnextS.natAdd hgWeight).natAdd hbestW) hnextS) hg.natSucc hcIdx)
        hscan hchk hdfs hsI hsG hsO hsW))
  have hbr24 := PolyTimeLinSpace.iteDecide (hwAns.eq c1)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 13) hl hcL hsL hnextC hnextS hg hcIdx)
      hscan (mkCk hcIdx c0 c0 c0 c0 (PolyTimeLinSpace.const 26) cF) hdfs hsI hsG hsO hsW)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 23) hl hcL hsL hnextC hnextS hg hcIdx.natSucc)
      hscan hchk hdfs hsI hsG hsO hsW)
  have hbr25 := mkSt hpar (mkL (PolyTimeLinSpace.const 8) hl hcL hsL
    (hqHit.ite hnextC.natSucc hnextC)
    (hqHit.ite (((hnextS.natAdd hgWeight).natAdd hbestW).natAdd hqW) hnextS) hg.natSucc hcIdx)
    hscan hchk hdfs hsI hsG hsO hsW
  have hupd := hqHit.ite (updateBestChild_ptls hbestF hbestW hbestTie hqW)
    (hbestF.prod (hbestW.prod hbestTie))
  have hbr26 := mkSt hpar
    (mkL (PolyTimeLinSpace.const 23) hl hcL hsL hnextC hnextS hg hcIdx.natSucc)
    (mkSc hupd.fst' hupd.snd'.fst' hupd.snd'.snd' hgWeight hevalHit hevalW htLayG hsubRet)
    hchk hdfs hsI hsG hsO hsW
  have htw' := htreeW.natAdd hwAns
  have hbr27 := PolyTimeLinSpace.iteDecide (hgTag.eq c1)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 30) hl hcL hsL hnextC hnextS hg hcIdx)
      hscan hchk (mkDf hcurG htw' c0 c0 hgLay hgTag hgC1 hgC2 hwAns) hsI hsG hsO hsW)
    (PolyTimeLinSpace.iteDecide (hgTag.eq c2)
      (mkSt hpar (mkL (PolyTimeLinSpace.const 16) hl hcL hsL hnextC hnextS hg hcIdx)
        hscan hchk (mkDf hgC1 htw' c0 c0 hgLay hgTag hgC1 hgC2 hwAns) hsI hsG hsO hsW)
      (PolyTimeLinSpace.iteDecide (hgTag.eq (PolyTimeLinSpace.const 3))
        (mkSt hpar (mkL (PolyTimeLinSpace.const 28) hl hcL hsL hnextC hnextS hg hcIdx)
          hscan hchk (mkDf hgC1 htw' c0 hgC2 hgLay hgTag hgC1 hgC2 hwAns) hsI hsG hsO hsW)
        (PolyTimeLinSpace.iteDecide (hgTag.eq (PolyTimeLinSpace.const 4))
          (mkSt hpar (mkL (PolyTimeLinSpace.const 29) hl hcL hsL hnextC hnextS hg hcIdx)
            hscan hchk (mkDf hcurG htw' c0 c0 hgLay hgTag hgC1 hgC2 hwAns) hsI hsG hsO hsW)
          hRej)))
  have hbr28 := PolyTimeLinSpace.iteDecide (hbitIdx.natLt hbitsN)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 28) hl hcL hsL hnextC hnextS hg hcIdx)
      hscan hchk (mkDf hcurG htreeW hbitIdx.natSucc (hbitsVal.natDiv c2)
        hgLay hgTag hgC1 hgC2 hwAns) hsI hsG hsO hsW)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 16) hl hcL hsL hnextC hnextS hg hcIdx)
      hscan hchk hdfs hsI hsG hsO hsW)
  have hbv29 := (c2.natMul hbitsVal).natAdd (hrepB.ite c1 c0)
  have hbr29 := PolyTimeLinSpace.iteDecide (hbitIdx.natLt hbitsN)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 29) hl hcL hsL hnextC hnextS hg hcIdx)
      hscan hchk (mkDf hcurG htreeW hbitIdx.natSucc hbv29 hgLay hgTag hgC1 hgC2 hwAns)
      hsI hsG hsO hsW)
    (PolyTimeLinSpace.iteDecide (hbitsVal.natLt hN)
      (mkSt hpar (mkL (PolyTimeLinSpace.const 19) hl hcL hsL hnextC hnextS hg hcIdx)
        (mkSc hbestF hbestW hbestTie hgWeight hevalHit hevalW htLayG (PolyTimeLinSpace.const 31))
        hchk hdfs hsI hsG (hB.startOr.comp (henv.prod (hcurG.prod hbitsVal))) hsW)
      hRej)
  have hpopNone := PolyTimeLinSpace.iteDecide (hbitIdx.eq c0)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 13) hl hcL hsL hnextC hnextS hg hcIdx)
      hscan (mkCk hqGate hv.natSucc hseenC.natSucc (hseenS.natAdd htreeW)
        (PolyTimeLinSpace.iteDecide (hv.eq hqGate) htreeW hqW) hchkRet
        (PolyTimeLinSpace.iteDecide (hv.eq hqGate) cT hqHit))
      hdfs hsI hsG hsO hsW)
    hRej
  have hpopF := mkSt hpar (mkL (PolyTimeLinSpace.const 30) hl hcL hsL hnextC hnextS hg hcIdx)
    hscan hchk (mkDf hcurG htreeW hbitIdx.natSucc ((c2.natMul hbitsVal).natAdd c0)
      hgLay hgTag hgC1 hgC2 hwAns) hsI hsG hsO hsW
  have hpopT := mkSt hpar (mkL (PolyTimeLinSpace.const 30) hl hcL hsL hnextC hnextS hg hcIdx)
    hscan hchk (mkDf hcurG htreeW hbitIdx.natSucc ((c2.natMul hbitsVal).natAdd c1)
      hgLay hgTag hgC1 hgC2 hwAns) hsI hsG hsO hsW
  have hbr30 := PolyTimeLinSpace.iteDecide (hbitIdx.natLt hbitsN)
    (PolyTimeLinSpace.optionBoolCases hrep hpopNone hpopF hpopT)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 16) hl hcL hsL hnextC hnextS hg hcIdx)
      hscan hchk (mkDf hbitsVal htreeW c0 c0 hgLay hgTag hgC1 hgC2 hwAns) hsI hsG hsO hsW)
  have hbr31 := PolyTimeLinSpace.iteDecide (hwAns.eq c1)
    (mkSt hpar (mkL (PolyTimeLinSpace.const 16) hl hcL hsL hnextC hnextS hg hcIdx)
      hscan hchk (mkDf hbitsVal htreeW c0 c0 hgLay hgTag hgC1 hgC2 hwAns) hsI hsG hsO hsW)
    hRej
  have hTail23 :=
    PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 23)) hbr23
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 24)) hbr24
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 25)) hbr25
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 26)) hbr26
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 27)) hbr27
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 28)) hbr28
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 29)) hbr29
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 30)) hbr30
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 31)) hbr31 hRej))))))))
  have hTail11 :=
    PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 11)) hbr11
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 12)) hbr12
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 13)) hbr13
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 14)) hbr14
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 15)) hbr15
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 16)) hbr16
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 17)) hbr17
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 18)) hbr18
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 19)) hbr19
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 20)) hbr20 hTail23)))))))))
  have hAll :=
    PolyTimeLinSpace.iteDecide (hph.eq c0) hbr0
    (PolyTimeLinSpace.iteDecide (hph.eq c1) hbr1
    (PolyTimeLinSpace.iteDecide (hph.eq c2) hbr2
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 3)) hbr3
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 4)) hbr4
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 5)) hbr5
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 6)) hbr6
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 7)) hbr7
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 8)) hbr8
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 9)) hbr9
    (PolyTimeLinSpace.iteDecide (hph.eq (PolyTimeLinSpace.const 10)) hbr10 hTail11))))))))))
  refine hAll.of_fun_eq fun p => ?_
  rcases p with ⟨⟨⟨⟨n, bN, tL, eM, tG, tW⟩, env⟩, ⟨ph, l, cL, sL, nC, nS, g, cI⟩,
    ⟨bF, bW, bT, gW, eH, eW, tLG, sR⟩, ⟨qG, v, sC, sS, qW, cR, qH⟩,
    ⟨⟨cG, tWr, bi, bv⟩, ⟨gL, gT, g1, g2, wA⟩⟩, sI, sG, sO, sW⟩, rep⟩
  dsimp only [circuitDCQM, hAll, hTail11, hTail23, hbr0, hbr1, hbr2, hbr3, hbr4, hbr5, hbr6,
    hbr7, hbr8, hbr9, hbr10, hbr11, hbr12, hbr13, hbr14, hbr15, hbr16, hbr17, hbr18, hbr19, hbr20,
    hbr23, hbr24, hbr25, hbr26, hbr27, hbr28, hbr29, hbr30, hbr31, hRej, hscan10, hupd, htw',
    hbv29, hpopNone, hpopF, hpopT]
  by_cases h0 : ph = 0
  · subst h0; simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : ph = 1; · subst h1; simp only [↓reduceIte]
    simp only [h1, ↓reduceIte]
    by_cases h2 : ph = 2; · subst h2; simp only [↓reduceIte]
    simp only [h2, ↓reduceIte]
    by_cases h3 : ph = 3; · subst h3; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    simp only [h3, ↓reduceIte]
    by_cases h4 : ph = 4; · subst h4; simp only [↓reduceIte]
    simp only [h4, ↓reduceIte]
    by_cases h5 : ph = 5
    · subst h5; simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
    simp only [h5, ↓reduceIte]
    by_cases h6 : ph = 6; · subst h6; simp only [↓reduceIte]
    simp only [h6, ↓reduceIte]
    by_cases h7 : ph = 7; · subst h7; simp only [↓reduceIte]
    simp only [h7, ↓reduceIte]
    by_cases h8 : ph = 8; · subst h8; simp only [↓reduceIte]
    simp only [h8, ↓reduceIte]
    by_cases h9 : ph = 9; · subst h9; simp only [↓reduceIte]
    simp only [h9, ↓reduceIte]
    by_cases h10 : ph = 10; · subst h10; simp only [↓reduceIte]
    simp only [h10, ↓reduceIte]
    by_cases h11 : ph = 11; · subst h11; simp only [↓reduceIte]
    simp only [h11, ↓reduceIte]
    by_cases h12 : ph = 12; · subst h12; simp only [↓reduceIte]
    simp only [h12, ↓reduceIte]
    by_cases h13 : ph = 13; · subst h13; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    simp only [h13, ↓reduceIte]
    by_cases h14 : ph = 14; · subst h14; simp only [↓reduceIte]
    simp only [h14, ↓reduceIte]
    by_cases h15 : ph = 15; · subst h15; simp only [↓reduceIte]
    simp only [h15, ↓reduceIte]
    by_cases h16 : ph = 16; · subst h16; simp only [↓reduceIte]
    simp only [h16, ↓reduceIte]
    by_cases h17 : ph = 17; · subst h17; simp only [↓reduceIte]
    simp only [h17, ↓reduceIte]
    by_cases h18 : ph = 18; · subst h18; simp only [↓reduceIte]
    simp only [h18, ↓reduceIte]
    by_cases h19 : ph = 19; · subst h19; simp only [↓reduceIte]
    simp only [h19, ↓reduceIte]
    by_cases h20 : ph = 20; · subst h20; simp only [↓reduceIte]
    simp only [h20, ↓reduceIte]
    by_cases h23 : ph = 23; · subst h23; simp only [↓reduceIte]
    simp only [h23, ↓reduceIte]
    by_cases h24 : ph = 24; · subst h24; simp only [↓reduceIte]
    simp only [h24, ↓reduceIte]
    by_cases h25 : ph = 25; · subst h25; simp only [↓reduceIte]
    simp only [h25, ↓reduceIte]
    by_cases h26 : ph = 26; · subst h26; simp only [↓reduceIte]
    simp only [h26, ↓reduceIte]
    by_cases h27 : ph = 27; · subst h27; simp only [↓reduceIte]
    simp only [h27, ↓reduceIte]
    by_cases h28 : ph = 28; · subst h28; simp only [↓reduceIte]
    simp only [h28, ↓reduceIte]
    by_cases h29 : ph = 29; · subst h29; simp only [↓reduceIte]
    simp only [h29, ↓reduceIte]
    by_cases h30 : ph = 30
    · subst h30; simp only [↓reduceIte]
      by_cases hbi : bi < bN
      · simp only [hbi, ↓reduceIte]; cases rep with | none => rfl | some b => cases b <;> rfl
      · simp only [hbi, ↓reduceIte]
    simp only [h30, ↓reduceIte]

/-! ### 3. State Size Bound, Subroutine Runners, and Stack Bit Push/Pop Lemmas -/

/-- Uniform upper bound on `(encCDCState ... st).length` in terms of a scalar bit-budget `B` and
subroutine state budgets `(envMax, subIMax, subGMax, subOMax, subWMax)`. -/
theorem encCDCState_length_le {E SInit SGate SOr SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
    {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
    {st : CDCState E SInit SGate SOr SWeight} {B envMax subIMax subGMax subOMax subWMax : ℕ}
    (hN : (encNat st.1.1.1).length ≤ B) (hBN : (encNat st.1.1.2.1).length ≤ B)
    (hTL : (encNat st.1.1.2.2.1).length ≤ B) (hEM : (encNat st.1.1.2.2.2.1).length ≤ B)
    (hTG : (encNat st.1.1.2.2.2.2.1).length ≤ B) (hTW : (encNat st.1.1.2.2.2.2.2).length ≤ B)
    (hE : (encE st.1.2).length ≤ envMax)
    (hL1 : (encNat st.2.1.1).length ≤ B) (hL2 : (encNat st.2.1.2.1).length ≤ B)
    (hL3 : (encNat st.2.1.2.2.1).length ≤ B) (hL4 : (encNat st.2.1.2.2.2.1).length ≤ B)
    (hL5 : (encNat st.2.1.2.2.2.2.1).length ≤ B) (hL6 : (encNat st.2.1.2.2.2.2.2.1).length ≤ B)
    (hL7 : (encNat st.2.1.2.2.2.2.2.2.1).length ≤ B)
    (hL8 : (encNat st.2.1.2.2.2.2.2.2.2).length ≤ B)
    (hS2 : (encNat st.2.2.1.2.1).length ≤ B) (hS4 : (encNat st.2.2.1.2.2.2.1).length ≤ B)
    (hS6 : (encNat st.2.2.1.2.2.2.2.2.1).length ≤ B)
    (hS7 : (encNat st.2.2.1.2.2.2.2.2.2.1).length ≤ B)
    (hS8 : (encNat st.2.2.1.2.2.2.2.2.2.2).length ≤ B)
    (hC1 : (encNat st.2.2.2.1.1).length ≤ B) (hC2 : (encNat st.2.2.2.1.2.1).length ≤ B)
    (hC3 : (encNat st.2.2.2.1.2.2.1).length ≤ B) (hC4 : (encNat st.2.2.2.1.2.2.2.1).length ≤ B)
    (hC5 : (encNat st.2.2.2.1.2.2.2.2.1).length ≤ B)
    (hC6 : (encNat st.2.2.2.1.2.2.2.2.2.1).length ≤ B)
    (hD1 : (encNat st.2.2.2.2.1.1.1).length ≤ B) (hD2 : (encNat st.2.2.2.2.1.1.2.1).length ≤ B)
    (hD3 : (encNat st.2.2.2.2.1.1.2.2.1).length ≤ B)
    (hD4 : (encNat st.2.2.2.2.1.1.2.2.2).length ≤ B)
    (hD5 : (encNat st.2.2.2.2.1.2.1).length ≤ B) (hD6 : (encNat st.2.2.2.2.1.2.2.1).length ≤ B)
    (hD7 : (encNat st.2.2.2.2.1.2.2.2.1).length ≤ B)
    (hD8 : (encNat st.2.2.2.2.1.2.2.2.2.1).length ≤ B)
    (hD9 : (encNat st.2.2.2.2.1.2.2.2.2.2).length ≤ B)
    (hI : (encI st.2.2.2.2.2.1).length ≤ subIMax) (hG : (encG st.2.2.2.2.2.2.1).length ≤ subGMax)
    (hO : (encO st.2.2.2.2.2.2.2.1).length ≤ subOMax)
    (hW : (encW st.2.2.2.2.2.2.2.2).length ≤ subWMax) :
    (encCDCState encE encI encG encO encW st).length ≤
      800 * B + 16 * envMax + 16 * subIMax + 16 * subGMax + 16 * subOMax + 16 * subWMax + 600 := by
  rcases st with ⟨⟨⟨n, bN, tL, eM, tG, tW⟩, env⟩, ⟨ph, l, cL, sL, nC, nS, g, cI⟩,
    ⟨bF, bW, bT, gW, eH, eW, tLG, sR⟩, ⟨qG, v, sC, sS, qW, cR, qH⟩,
    ⟨⟨cG, tWr, bi, bv⟩, ⟨gL, gT, g1, g2, wA⟩⟩, sI, sG, sO, sW⟩
  dsimp only at *
  simp only [encCDCState, encCDCParams, encCDCLayer, encCDCScan, encCDCChk, encCDCDfs,
    length_encPair, encBool_apply, List.length_singleton]
  linarith

/-- Deterministic execution helper for `phase = 18` (`GateSub`). -/
private theorem detSubRun_lift_cdc {St Sub : Type}
    (M : StackNondetQM St) (encM : St ↪ List Bool) (encSub : Sub ↪ List Bool)
    (done : Sub → Bool) (actSub : Sub → StackAct) (nextSub : Sub × Option Bool → Sub)
    (embed : Sub → St)
    {input : List Bool} {Smax PosMax subMax t fuel : ℕ} {s s1 : Sub} {stk : List Bool}
    (hactDone : ∀ u, done u = true → M.action (embed u) = .nop)
    (hactStep : ∀ u, done u = false → M.action (embed u) = actSub u)
    (hnxtStep : ∀ u rep, done u = false → M.next (embed u, rep) = embed (nextSub (u, rep)))
    (hrun : DetSubRun encSub done actSub nextSub input subMax PosMax t s s1)
    (hsz : ∀ u : Sub, (encSub u).length ≤ subMax → (encM (embed u)).length ≤ Smax)
    (hcont : M.BoundedExec encM input Smax PosMax true fuel (M.next (embed s1, none)) stk) :
    M.BoundedExec encM input Smax PosMax true (t + 1 + fuel) (embed s) stk ∧
    M.acceptCount input (t + 1 + fuel) (embed s) stk =
      M.acceptCount input fuel (M.next (embed s1, none)) stk := by
  induction t generalizing s with
  | zero =>
    rw [DetSubRun.zero_iff] at hrun
    obtain ⟨hd, rfl, hl⟩ := hrun
    have hact := hactDone s hd
    rw [zero_add, Nat.add_comm 1 fuel]
    exact ⟨.nop (hsz s hl) hact hcont, by simp [StackNondetQM.acceptCount_succ, hact]⟩
  | succ t ih =>
    rw [DetSubRun.succ_iff] at hrun
    obtain ⟨hl, hrest⟩ := hrun
    rw [show t + 1 + 1 + fuel = (t + 1 + fuel) + 1 by omega]
    cases hd : done s
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrest
      have hact := hactStep s hd
      have hnxt := fun rep => hnxtStep s rep hd
      cases ha : actSub s with
      | nop =>
        simp only [ha] at hrest
        obtain ⟨hB, hA⟩ := ih hrest
        rw [ha] at hact
        refine ⟨.nop (hsz s hl) hact (by rw [hnxt]; exact hB), ?_⟩
        simp only [StackNondetQM.acceptCount_succ, hact, hnxt]; exact hA
      | readInput pos =>
        simp only [ha] at hrest
        obtain ⟨hpos, hrest'⟩ := hrest
        obtain ⟨hB, hA⟩ := ih hrest'
        rw [ha] at hact
        refine ⟨.readInput (hsz s hl) hact hpos (by rw [hnxt]; exact hB), ?_⟩
        simp only [StackNondetQM.acceptCount_succ, hact, hnxt]; exact hA
      | emitAccept | emitReject | branch | push _ | pop =>
        simp only [ha] at hrest
    · simp only [hd, ↓reduceIte] at hrest
      subst hrest
      have hact := hactDone s hd
      have hmono := hcont.mono_fuel (by omega : fuel ≤ t + 1 + fuel)
      refine ⟨.nop (hsz s hl) hact hmono, ?_⟩
      simp only [StackNondetQM.acceptCount_succ, hact]
      exact hcont.acceptCount_eq_of_le (by omega)

theorem gateSub_run {E SInit SGate SOr SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
    {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
    (B : CircuitDCBackend E SInit SGate SOr SWeight)
    {input : List Bool} {Smax PosMax subGMax tG fuel : ℕ}
    {params : CDCParams E} {l cL sL nC nS g cI : ℕ} {scan : CDCScan} {chk : CDCChk}
    {dfs : CDCDfs} {sI : SInit} {sG sG1 : SGate} {sO : SOr} {sW : SWeight} {stk : List Bool}
    (hrun : DetSubRun encG B.gateDone B.actGate B.nextGate input subGMax PosMax tG sG sG1)
    (hsz : ∀ sg : SGate, (encG sg).length ≤ subGMax →
      (encCDCState encE encI encG encO encW
        (params, (18, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sg, sO, sW)).length ≤ Smax)
    (hcont : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input Smax PosMax
      true fuel ((circuitDCQM B).next
        ((params, (18, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG1, sO, sW), none)) stk) :
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input Smax PosMax true
      (tG + 1 + fuel)
      (params, (18, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG, sO, sW) stk ∧
    (circuitDCQM B).acceptCount input (tG + 1 + fuel)
      (params, (18, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG, sO, sW) stk =
    (circuitDCQM B).acceptCount input fuel
      ((circuitDCQM B).next
        ((params, (18, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG1, sO, sW), none)) stk :=
  detSubRun_lift_cdc (circuitDCQM B) (encCDCState encE encI encG encO encW) encG
    B.gateDone B.actGate B.nextGate
    (fun sg => (params, (18, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sg, sO, sW))
    (fun _ hd => by simp [circuitDCQM, hd]) (fun _ hd => by simp [circuitDCQM, hd])
    (fun _ _ hd => by simp [circuitDCQM, hd]) hrun hsz hcont

/-- Deterministic execution helper for `phase = 19` (`OrSub`). -/
theorem orSub_run {E SInit SGate SOr SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
    {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
    (B : CircuitDCBackend E SInit SGate SOr SWeight)
    {input : List Bool} {Smax PosMax subOMax tO fuel : ℕ}
    {params : CDCParams E} {l cL sL nC nS g cI : ℕ} {scan : CDCScan} {chk : CDCChk}
    {dfs : CDCDfs} {sI : SInit} {sG : SGate} {sO sO1 : SOr} {sW : SWeight} {stk : List Bool}
    (hrun : DetSubRun encO B.orDone B.actOr B.nextOr input subOMax PosMax tO sO sO1)
    (hsz : ∀ so : SOr, (encO so).length ≤ subOMax →
      (encCDCState encE encI encG encO encW
        (params, (19, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG, so, sW)).length ≤ Smax)
    (hcont : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input Smax PosMax
      true fuel ((circuitDCQM B).next
        ((params, (19, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG, sO1, sW), none)) stk) :
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input Smax PosMax true
      (tO + 1 + fuel)
      (params, (19, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG, sO, sW) stk ∧
    (circuitDCQM B).acceptCount input (tO + 1 + fuel)
      (params, (19, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG, sO, sW) stk =
    (circuitDCQM B).acceptCount input fuel
      ((circuitDCQM B).next
        ((params, (19, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG, sO1, sW), none)) stk :=
  detSubRun_lift_cdc (circuitDCQM B) (encCDCState encE encI encG encO encW) encO
    B.orDone B.actOr B.nextOr
    (fun so => (params, (19, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG, so, sW))
    (fun _ hd => by simp [circuitDCQM, hd]) (fun _ hd => by simp [circuitDCQM, hd])
    (fun _ _ hd => by simp [circuitDCQM, hd]) hrun hsz hcont

/-- Deterministic execution helper for `phase = 20` (`WeightSub`). -/
theorem circuitWeightSub_run {E SInit SGate SOr SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
    {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
    (B : CircuitDCBackend E SInit SGate SOr SWeight)
    {input : List Bool} {Smax PosMax subWMax tW fuel : ℕ}
    {params : CDCParams E} {l cL sL nC nS g cI : ℕ} {scan : CDCScan} {chk : CDCChk}
    {dfs : CDCDfs} {sI : SInit} {sG : SGate} {sO : SOr} {sW sW1 : SWeight} {stk : List Bool}
    (hrun : DetSubRun encW B.weightDone B.actWeight B.nextWeight input subWMax PosMax tW sW sW1)
    (hsz : ∀ sw : SWeight, (encW sw).length ≤ subWMax →
      (encCDCState encE encI encG encO encW
        (params, (20, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG, sO, sw)).length ≤ Smax)
    (hcont : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input Smax PosMax
      true fuel ((circuitDCQM B).next
        ((params, (20, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG, sO, sW1), none)) stk) :
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input Smax PosMax true
      (tW + 1 + fuel)
      (params, (20, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG, sO, sW) stk ∧
    (circuitDCQM B).acceptCount input (tW + 1 + fuel)
      (params, (20, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG, sO, sW) stk =
    (circuitDCQM B).acceptCount input fuel
      ((circuitDCQM B).next
        ((params, (20, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG, sO, sW1), none)) stk :=
  detSubRun_lift_cdc (circuitDCQM B) (encCDCState encE encI encG encO encW) encW
    B.weightDone B.actWeight B.nextWeight
    (fun sw => (params, (20, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG, sO, sw))
    (fun _ hd => by simp [circuitDCQM, hd]) (fun _ hd => by simp [circuitDCQM, hd])
    (fun _ _ hd => by simp [circuitDCQM, hd]) hrun hsz hcont

/-- Deterministic execution helper for `phase = 0` (`InitSub`). -/
theorem circuitInitSub_run {E SInit SGate SOr SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
    {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
    (B : CircuitDCBackend E SInit SGate SOr SWeight)
    {input : List Bool} {Smax PosMax subIMax tI fuel : ℕ}
    {params : CDCParams E} {l cL sL nC nS g cI : ℕ} {scan : CDCScan} {chk : CDCChk}
    {dfs : CDCDfs} {sI sI1 : SInit} {sG : SGate} {sO : SOr} {sW : SWeight} {stk : List Bool}
    (hrun : DetSubRun encI B.initDone B.actInit B.nextInit input subIMax PosMax tI sI sI1)
    (hsz : ∀ si : SInit, (encI si).length ≤ subIMax →
      (encCDCState encE encI encG encO encW
        (params, (0, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, si, sG, sO, sW)).length ≤ Smax)
    (hcont : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input Smax PosMax
      true fuel ((circuitDCQM B).next
        ((params, (0, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI1, sG, sO, sW), none)) stk) :
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input Smax PosMax true
      (tI + 1 + fuel)
      (params, (0, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG, sO, sW) stk ∧
    (circuitDCQM B).acceptCount input (tI + 1 + fuel)
      (params, (0, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI, sG, sO, sW) stk =
    (circuitDCQM B).acceptCount input fuel
      ((circuitDCQM B).next
        ((params, (0, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, sI1, sG, sO, sW), none)) stk :=
  detSubRun_lift_cdc (circuitDCQM B) (encCDCState encE encI encG encO encW) encI
    B.initDone B.actInit B.nextInit
    (fun si => (params, (0, l, cL, sL, nC, nS, g, cI), scan, chk, dfs, si, sG, sO, sW))
    (fun _ hd => by simp [circuitDCQM, hd]) (fun _ hd => by simp [circuitDCQM, hd])
    (fun _ _ hd => by simp [circuitDCQM, hd]) hrun hsz hcont

/-- MSB-first `k`-bit encoding pushed onto the stack when pushing `x` LSB-first (`pushNatBits k x`
has bit `k - 1` at the head, so popping `k` bits reconstructs `x % 2 ^ k`). -/
@[expose] def pushNatBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, x => pushNatBits k (x / 2) ++ [decide (x % 2 = 1)]

theorem pushNatBits_zero (x : ℕ) : pushNatBits 0 x = [] := rfl

theorem pushNatBits_succ (k x : ℕ) :
    pushNatBits (k + 1) x = pushNatBits k (x / 2) ++ [decide (x % 2 = 1)] := rfl

theorem pushNatBits_length (k x : ℕ) : (pushNatBits k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [pushNatBits, ih]

theorem pushNatBits_foldl (k x acc : ℕ) :
    (pushNatBits k x).foldl (fun a b => 2 * a + if b then 1 else 0) acc =
      acc * 2 ^ k + x % 2 ^ k := by
  induction k generalizing x acc with
  | zero => simp [pushNatBits, Nat.mod_one]
  | succ k ih =>
    rw [pushNatBits, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    have hmod : x % 2 ^ (k + 1) = 2 * ((x / 2) % 2 ^ k) + x % 2 := by
      have h1 : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
      have h2 : x / 2 = (x / 2) / 2 ^ k * 2 ^ k + (x / 2) % 2 ^ k := by
        rw [mul_comm]; exact (Nat.div_add_mod (x / 2) (2 ^ k)).symm
      have hlt : 2 * ((x / 2) % 2 ^ k) + x % 2 < 2 ^ (k + 1) := by
        have ha : (x / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        have hb : x % 2 < 2 := Nat.mod_lt x two_pos
        rw [pow_succ']; omega
      conv_lhs => rw [h1, h2]
      have h3 : 2 * ((x / 2) / 2 ^ k * 2 ^ k + (x / 2) % 2 ^ k) + x % 2 =
          (2 * ((x / 2) % 2 ^ k) + x % 2) + 2 ^ (k + 1) * ((x / 2) / 2 ^ k) := by
        rw [pow_succ']; ring
      rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hbit : (if decide (x % 2 = 1) = true then 1 else 0) = x % 2 := by
      have hlt := Nat.mod_lt x two_pos
      split_ifs with h
      · exact (of_decide_eq_true h).symm
      · have hne : x % 2 ≠ 1 := fun heq => h (decide_eq_true heq)
        omega
    rw [hbit, hmod, pow_succ']
    ring

end CircuitDCMachine

end Papers.arxiv_2512_09374
