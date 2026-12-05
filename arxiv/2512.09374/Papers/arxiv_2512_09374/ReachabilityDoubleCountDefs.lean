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

public import Papers.arxiv_2512_09374.ReachabilityDoubleCountMath
public import Papers.arxiv_2512_09374.UnambiguousCompiler
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simps.Basic

/-!
# Parameterized Weighted Layered Double-Counting Machine (`LayeredDCBackend`, `layeredDCQM`)

Defines the generic stack-free `StackNondetQM` engine (`layeredDCQM`) parameterized over a
deterministic 3-subroutine backend `LayeredDCBackend`, proves `PolyTimeLinSpace` for `action` and
`next`, and provides deterministic subroutine execution helpers (`DetSubRun`, `edgeSub_run`,
`weightSub_run`, `initSub_run`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity

/-! ### 2. Generic Parameterized Unambiguous Double-Counting Machine (`LayeredDCBackend`) -/

section LayeredDCMachine

/-- Parsed instance parameters handed from Phase 0 (`init`) to the double-counting engine:
`(width, depth, span, evalMode, startL, startV, targetL, targetV, targetW)` paired with backend
environment `env : E`. -/
abbrev DCParams (E : Type) := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × E

/-- Canonical binary encoding of `DCParams E`. -/
@[expose] def encDCParams {E : Type} (encE : E ↪ List Bool) : DCParams E ↪ List Bool :=
  encPair
    (encPair encNat (encPair encNat (encPair encNat (encPair encNat
      (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))))))
    encE

/-- Double-counting engine scalar registers split into two clean 8-tuples and 5-tuples:
- `ctrl = (phase, l0, s, k, cK, sK, nextC, nextS)`
- `inner = (v, u, seenC, seenS, step, curV, cand, pathW)`
- `flags = (bestF, bestW, bestU, evalHit, evalDist, retPhase)` -/
abbrev DCCtrl := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
/-- Tuple of inner-loop counters for layered-digraph double counting. -/
abbrev DCInner := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
/-- Tuple of control flags and accumulators for layered-digraph double counting. -/
abbrev DCFlags := Bool × ℕ × Bool × Bool × ℕ × ℕ

/-- Canonical binary encoding of `DCCtrl`. -/
@[expose] def encDCCtrl : DCCtrl ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat
    (encPair encNat (encPair encNat (encPair encNat encNat))))))

/-- Canonical binary encoding of `DCInner`. -/
@[expose] def encDCInner : DCInner ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat
    (encPair encNat (encPair encNat (encPair encNat encNat))))))

/-- Canonical binary encoding of `DCFlags`. -/
@[expose] def encDCFlags : DCFlags ↪ List Bool :=
  encPair encBool (encPair encNat (encPair encBool (encPair encBool (encPair encNat encNat))))

/-- Full abstract state of `layeredDCQM`:
`(params, ctrl, inner, flags, sInit, sEdge, sWeight)`. -/
abbrev DCState (E SInit SEdge SWeight : Type) :=
  DCParams E × DCCtrl × DCInner × DCFlags × SInit × SEdge × SWeight

/-- Canonical binary encoding of `DCState`. -/
@[expose] def encDCState {E SInit SEdge SWeight : Type}
    (encE : E ↪ List Bool) (encI : SInit ↪ List Bool)
    (encEd : SEdge ↪ List Bool) (encW : SWeight ↪ List Bool) :
    DCState E SInit SEdge SWeight ↪ List Bool :=
  encPair (encDCParams encE)
    (encPair encDCCtrl (encPair encDCInner (encPair encDCFlags
      (encPair encI (encPair encEd encW)))))

/-- Deterministic 3-subroutine backend for `layeredDCQM`:
1. `init`: parses the input into `DCParams E` (or sets `initOk = false` on malformed input),
2. `edge`: queries `G.edge l u v : Bool` given `(env, l, u, v)`,
3. `weight`: queries `w l u : ℕ` given `(env, l, u)`. -/
structure LayeredDCBackend (E SInit SEdge SWeight : Type) where
  /-- Placeholder environment used before header parsing completes. -/
  defaultEnv : E
  /-- Initial state of the header-parsing subroutine. -/
  initState : SInit
  /-- Placeholder state of the edge-query subroutine. -/
  defaultEdge : SEdge
  /-- Placeholder state of the weight-query subroutine. -/
  defaultWeight : SWeight
  /-- Termination predicate of the init subroutine. -/
  initDone : SInit → Bool
  /-- Validity flag returned by a finished init state. -/
  initOk : SInit → Bool
  /-- Decoded digraph parameters and environment from a finished init state. -/
  initParams : SInit → DCParams E
  /-- Stack/input action emitted by the init subroutine. -/
  actInit : SInit → StackAct
  /-- State transition of the init subroutine. -/
  nextInit : SInit × Option Bool → SInit
  /-- Initialize the edge-query subroutine for `(env, l, u, v)`. -/
  startEdge : E × ℕ × ℕ × ℕ → SEdge
  /-- Termination predicate of the edge-query subroutine. -/
  edgeDone : SEdge → Bool
  /-- Boolean edge-presence answer from a finished edge state. -/
  edgeAns : SEdge → Bool
  /-- Stack/input action emitted by the edge-query subroutine. -/
  actEdge : SEdge → StackAct
  /-- State transition of the edge-query subroutine. -/
  nextEdge : SEdge × Option Bool → SEdge
  /-- Initialize the vertex-weight subroutine for `(env, l, u)`. -/
  startWeight : E × ℕ × ℕ → SWeight
  /-- Termination predicate of the vertex-weight subroutine. -/
  weightDone : SWeight → Bool
  /-- Decoded vertex weight from a finished weight state. -/
  weightAns : SWeight → ℕ
  /-- Stack/input action emitted by the vertex-weight subroutine. -/
  actWeight : SWeight → StackAct
  /-- State transition of the vertex-weight subroutine. -/
  nextWeight : SWeight × Option Bool → SWeight

/-- Default `DCParams E` used before `init` completes. -/
@[expose] def defaultDCParams {E : Type} (e0 : E) : DCParams E :=
  ((0, 0, 1, 0, 0, 0, 0, 0, 0), e0)

/-- Stack-free unambiguous double-counting `StackNondetQM` parameterized by `B`. -/
@[simps -isSimp, expose] def layeredDCQM {E SInit SEdge SWeight : Type}
    (B : LayeredDCBackend E SInit SEdge SWeight) :
    StackNondetQM (DCState E SInit SEdge SWeight) where
  init :=
    (defaultDCParams B.defaultEnv,
      (0, 0, 0, 0, 0, 0, 0, 0),
      (0, 0, 0, 0, 0, 0, 0, 0),
      (false, 0, true, false, 0, 0),
      B.initState, B.defaultEdge, B.defaultWeight)
  action st :=
    let (_, (phase, _, _, _, _, _, _, _), (_, u, _, _, _, _, cand, _), _, sI, sEd, sW) := st
    let width := st.1.1.1
    if phase = 0 then if B.initDone sI then .nop else B.actInit sI
    else if phase = 4 then if u < width then .branch else .nop
    else if phase = 6 then if cand < width then .branch else .nop
    else if phase = 16 then if B.edgeDone sEd then .nop else B.actEdge sEd
    else if phase = 17 then if B.weightDone sW then .nop else B.actWeight sW
    else if phase = 18 then .emitAccept
    else if phase = 19 then .emitReject
    else .nop
  next p :=
    let st := p.1
    let rep := p.2
    let (params, ctrl, inner, flags, sI, sEd, sW) := st
    let ((width, depth, span, evalMode, startL, startV, targetL, targetV, targetW), env) := params
    let (phase, l0, s, k, cK, sK, nextC, nextS) := ctrl
    let (v, u, seenC, seenS, step, curV, cand, pathW) := inner
    let (bestF, bestW, bestU, evalHit, evalDist, retPhase) := flags
    if phase = 0 then
      if B.initDone sI then
        if B.initOk sI then
          let np := B.initParams sI
          let ((w0, d0, sp0, _, sL0, sV0, tL0, tV0, _), _) := np
          if 1 ≤ w0 ∧ 1 ≤ sp0 then
            let hit0 := decide (sL0 ≤ d0 ∧ sV0 < w0 ∧ sL0 = tL0 ∧ sV0 = tV0)
            (np, (1, 0, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
              (false, 0, true, hit0, 0, 0), B.initState, B.defaultEdge, B.defaultWeight)
          else
            (params, (19, l0, s, k, cK, sK, nextC, nextS), inner, flags,
              B.initState, B.defaultEdge, B.defaultWeight)
        else
          (params, (19, l0, s, k, cK, sK, nextC, nextS), inner, flags,
            B.initState, B.defaultEdge, B.defaultWeight)
      else
        (params, ctrl, inner, flags, B.nextInit (sI, rep), sEd, sW)
    else if phase = 1 then
      if l0 < depth then
        if s < width then
          (params, (2, l0, s, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
            (false, 0, true, evalHit, evalDist, 0), sI, sEd, sW)
        else
          (params, (1, l0 + 1, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
            (false, 0, true, evalHit, evalDist, 0), sI, sEd, sW)
      else
        (params, (15, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, evalHit, evalDist, 0), sI, sEd, sW)
    else if phase = 2 then
      let kMax := min ((l0 / span + 1) * span) depth - l0
      if k < kMax then
        (params, (3, l0, s, k, cK, sK, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, evalHit, evalDist, 0), sI, sEd, sW)
      else
        (params, (1, l0, s + 1, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, evalHit, evalDist, 0), sI, sEd, sW)
    else if phase = 3 then
      if v < width then
        (params, (4, l0, s, k, cK, sK, nextC, nextS), (v, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, evalHit, evalDist, 0), sI, sEd, sW)
      else
        (params, (2, l0, s, k + 1, nextC, nextS, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, evalHit, evalDist, 0), sI, sEd, sW)
    else if phase = 4 then
      if u < width then
        if rep = some true then
          (params, (5, l0, s, k, cK, sK, nextC, nextS), (v, u, seenC, seenS, 0, s, 0, 0),
            flags, sI, sEd, sW)
        else
          (params, (4, l0, s, k, cK, sK, nextC, nextS),
            (v, u + 1, seenC, seenS, 0, 0, 0, 0), flags, sI, sEd, sW)
      else
        if seenC = cK ∧ seenS = sK then
          (params, (11, l0, s, k, cK, sK, nextC, nextS), inner,
            (bestF, bestW, bestU, evalHit, evalDist, 0), sI, sEd, sW)
        else
          (params, (19, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sW)
    else if phase = 5 then
      if step < k then
        (params, (6, l0, s, k, cK, sK, nextC, nextS),
          (v, u, seenC, seenS, step, curV, 0, pathW), flags, sI, sEd, sW)
      else
        if curV = u then
          (params, (16, l0, s, k, cK, sK, nextC, nextS),
            (v, u, seenC + 1, seenS + pathW, step, curV, cand, pathW),
            (bestF, bestW, bestU, evalHit, evalDist, 1),
            sI, B.startEdge (env, l0 + k, u, v), sW)
        else
          (params, (19, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sW)
    else if phase = 6 then
      if cand < width then
        if rep = some true then
          (params, (16, l0, s, k, cK, sK, nextC, nextS), inner,
            (bestF, bestW, bestU, evalHit, evalDist, 0),
            sI, B.startEdge (env, l0 + step, curV, cand), sW)
        else
          (params, (6, l0, s, k, cK, sK, nextC, nextS),
            (v, u, seenC, seenS, step, curV, cand + 1, pathW), flags, sI, sEd, sW)
      else
        (params, (19, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sW)
    else if phase = 11 then
      if !bestF then
        (params, (3, l0, s, k, cK, sK, nextC, nextS),
          (v + 1, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, evalHit, evalDist, 0), sI, sEd, sW)
      else if !bestU then
        (params, (19, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sW)
      else
        (params, (17, l0, s, k, cK, sK, nextC, nextS), inner,
          (bestF, bestW, bestU, evalHit, evalDist, 3),
          sI, sEd, B.startWeight (env, l0 + k + 1, v))
    else if phase = 14 then
      if evalDist = 0 then
        (params, (19, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, bestW, true, evalHit, 0, 0), sI, sEd, sW)
      else if bestW = targetW then
        let ph := if evalDist % 2 = 1 then 18 else 19
        (params, (ph, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, bestW, true, evalHit, evalDist, 0), sI, sEd, sW)
      else
        (params, (14, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, bestW + 1, true, evalHit, evalDist / 2, 0), sI, sEd, sW)
    else if phase = 15 then
      if evalMode = 0 then
        (params, (18, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sW)
      else if evalMode = 1 then
        let ph := if evalHit then 18 else 19
        (params, (ph, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sW)
      else
        if evalHit ∧ startL ≤ depth ∧ startV < width then
          (params, (17, l0, s, k, cK, sK, nextC, nextS), inner,
            (bestF, bestW, bestU, evalHit, evalDist, 4),
            sI, sEd, B.startWeight (env, startL, startV))
        else
          (params, (19, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sW)
    else if phase = 16 then
      if B.edgeDone sEd then
        let hasE := B.edgeAns sEd
        if retPhase = 0 then
          if hasE then
            (params, (17, l0, s, k, cK, sK, nextC, nextS), inner,
              (bestF, bestW, bestU, evalHit, evalDist, 2),
              sI, B.defaultEdge, B.startWeight (env, l0 + step + 1, cand))
          else
            (params, (19, l0, s, k, cK, sK, nextC, nextS), inner, flags,
              sI, B.defaultEdge, sW)
        else
          let nb := if hasE then updateBest (bestF, bestW, bestU) pathW else (bestF, bestW, bestU)
          (params, (4, l0, s, k, cK, sK, nextC, nextS),
            (v, u + 1, seenC, seenS, 0, 0, 0, 0),
            (nb.1, nb.2.1, nb.2.2, evalHit, evalDist, retPhase),
            sI, B.defaultEdge, sW)
      else
        (params, ctrl, inner, flags, sI, B.nextEdge (sEd, rep), sW)
    else if phase = 17 then
      if B.weightDone sW then
        let wt := B.weightAns sW
        if retPhase = 2 then
          (params, (5, l0, s, k, cK, sK, nextC, nextS),
            (v, u, seenC, seenS, step + 1, cand, 0, pathW + wt), flags,
            sI, sEd, B.defaultWeight)
        else if retPhase = 3 then
          let dNew := bestW + wt
          let hit := decide (l0 = startL ∧ s = startV ∧ l0 + k + 1 = targetL ∧ v = targetV)
          let evalHit' := if hit then true else evalHit
          let evalDist' := if hit then dNew else evalDist
          (params, (3, l0, s, k, cK, sK, nextC + 1, nextS + dNew),
            (v + 1, 0, 0, 0, 0, 0, 0, 0),
            (false, 0, true, evalHit', evalDist', 0),
            sI, sEd, B.defaultWeight)
        else
          if evalMode = 2 then
            let ph := if wt + evalDist = targetW then 18 else 19
            (params, (ph, l0, s, k, cK, sK, nextC, nextS), inner, flags,
              sI, sEd, B.defaultWeight)
          else
            (params, (14, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
              (false, 0, true, evalHit, wt + evalDist, 0), sI, sEd, B.defaultWeight)
      else
        (params, ctrl, inner, flags, sI, sEd, B.nextWeight (sW, rep))
    else st

/-! #### `PolyTimeLinSpace` for `layeredDCQM` -/

/-- Bundled `PolyTimeLinSpace` hypotheses for a `LayeredDCBackend`. -/
structure LayeredDCBackendPTLS {E SInit SEdge SWeight : Type}
    (encE : E ↪ List Bool) (encI : SInit ↪ List Bool)
    (encEd : SEdge ↪ List Bool) (encW : SWeight ↪ List Bool)
    (B : LayeredDCBackend E SInit SEdge SWeight) : Prop where
  initDone : PolyTimeLinSpace B.initDone encI encBool
  initOk : PolyTimeLinSpace B.initOk encI encBool
  initParams : PolyTimeLinSpace B.initParams encI (encDCParams encE)
  actInit : PolyTimeLinSpace B.actInit encI encStackAct
  nextInit : PolyTimeLinSpace B.nextInit (encPair encI (encOption encBool)) encI
  startEdge : PolyTimeLinSpace B.startEdge
    (encPair encE (encPair encNat (encPair encNat encNat))) encEd
  edgeDone : PolyTimeLinSpace B.edgeDone encEd encBool
  edgeAns : PolyTimeLinSpace B.edgeAns encEd encBool
  actEdge : PolyTimeLinSpace B.actEdge encEd encStackAct
  nextEdge : PolyTimeLinSpace B.nextEdge (encPair encEd (encOption encBool)) encEd
  startWeight : PolyTimeLinSpace B.startWeight (encPair encE (encPair encNat encNat)) encW
  weightDone : PolyTimeLinSpace B.weightDone encW encBool
  weightAns : PolyTimeLinSpace B.weightAns encW encNat
  actWeight : PolyTimeLinSpace B.actWeight encW encStackAct
  nextWeight : PolyTimeLinSpace B.nextWeight (encPair encW (encOption encBool)) encW

theorem layeredDCQM_action_ptls {E SInit SEdge SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool}
    {encEd : SEdge ↪ List Bool} {encW : SWeight ↪ List Bool}
    {B : LayeredDCBackend E SInit SEdge SWeight}
    (hB : LayeredDCBackendPTLS encE encI encEd encW B) :
    PolyTimeLinSpace (layeredDCQM B).action (encDCState encE encI encEd encW) encStackAct := by
  let pP := PolyTimeLinSpace.fst (encA := encDCParams encE)
    (encB := encPair encDCCtrl (encPair encDCInner (encPair encDCFlags
      (encPair encI (encPair encEd encW)))))
  let pRest := PolyTimeLinSpace.snd (encA := encDCParams encE)
    (encB := encPair encDCCtrl (encPair encDCInner (encPair encDCFlags
      (encPair encI (encPair encEd encW)))))
  let pCtrl := PolyTimeLinSpace.fst.comp pRest
  let pRest2 := PolyTimeLinSpace.snd.comp pRest
  let pInn := PolyTimeLinSpace.fst.comp pRest2
  let pRest3 := PolyTimeLinSpace.snd.comp pRest2
  let pRest4 := PolyTimeLinSpace.snd.comp pRest3
  let pSI := PolyTimeLinSpace.fst.comp pRest4
  let pRest5 := PolyTimeLinSpace.snd.comp pRest4
  let pSEd := PolyTimeLinSpace.fst.comp pRest5
  let pSW := PolyTimeLinSpace.snd.comp pRest5
  let pPhase := PolyTimeLinSpace.fst.comp pCtrl
  let pWidth := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.fst.comp pP)
  let pU := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp pInn)
  let pCand := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
      (PolyTimeLinSpace.snd.comp pInn))))))
  exact
    PolyTimeLinSpace.iteDecide (pPhase.eq (.const 0))
      ((hB.initDone.comp pSI).ite (.const StackAct.nop) (hB.actInit.comp pSI))
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 4))
      (PolyTimeLinSpace.iteDecide (pU.natLt pWidth) (.const StackAct.branch) (.const StackAct.nop))
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 6))
      (PolyTimeLinSpace.iteDecide (pCand.natLt pWidth) (.const StackAct.branch)
        (.const StackAct.nop))
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 16))
      ((hB.edgeDone.comp pSEd).ite (.const StackAct.nop) (hB.actEdge.comp pSEd))
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 17))
      ((hB.weightDone.comp pSW).ite (.const StackAct.nop) (hB.actWeight.comp pSW))
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 18)) (.const StackAct.emitAccept)
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 19)) (.const StackAct.emitReject)
      (.const StackAct.nop)))))))

theorem layeredDCQM_next_ptls {E SInit SEdge SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool}
    {encEd : SEdge ↪ List Bool} {encW : SWeight ↪ List Bool}
    {B : LayeredDCBackend E SInit SEdge SWeight}
    (hB : LayeredDCBackendPTLS encE encI encEd encW B) :
    PolyTimeLinSpace (layeredDCQM B).next
      (encPair (encDCState encE encI encEd encW) (encOption encBool))
      (encDCState encE encI encEd encW) := by
  let encS := encDCState encE encI encEd encW
  let pSt := PolyTimeLinSpace.fst (encA := encS) (encB := encOption encBool)
  let pRep := PolyTimeLinSpace.snd (encA := encS) (encB := encOption encBool)
  let pP := PolyTimeLinSpace.fst.comp pSt
  let pR1 := PolyTimeLinSpace.snd.comp pSt
  let pCtrl := PolyTimeLinSpace.fst.comp pR1
  let pR2 := PolyTimeLinSpace.snd.comp pR1
  let pInn := PolyTimeLinSpace.fst.comp pR2
  let pR3 := PolyTimeLinSpace.snd.comp pR2
  let pFlg := PolyTimeLinSpace.fst.comp pR3
  let pR4 := PolyTimeLinSpace.snd.comp pR3
  let pSI := PolyTimeLinSpace.fst.comp pR4
  let pR5 := PolyTimeLinSpace.snd.comp pR4
  let pSEd := PolyTimeLinSpace.fst.comp pR5
  let pSW := PolyTimeLinSpace.snd.comp pR5
  -- Params fields
  let pPN := PolyTimeLinSpace.fst.comp pP
  let pEnv := PolyTimeLinSpace.snd.comp pP
  let pWidth := PolyTimeLinSpace.fst.comp pPN
  let pPN1 := PolyTimeLinSpace.snd.comp pPN
  let pDepth := PolyTimeLinSpace.fst.comp pPN1
  let pPN2 := PolyTimeLinSpace.snd.comp pPN1
  let pSpan := PolyTimeLinSpace.fst.comp pPN2
  let pPN3 := PolyTimeLinSpace.snd.comp pPN2
  let pMode := PolyTimeLinSpace.fst.comp pPN3
  let pPN4 := PolyTimeLinSpace.snd.comp pPN3
  let pStartL := PolyTimeLinSpace.fst.comp pPN4
  let pPN5 := PolyTimeLinSpace.snd.comp pPN4
  let pStartV := PolyTimeLinSpace.fst.comp pPN5
  let pPN6 := PolyTimeLinSpace.snd.comp pPN5
  let pTargL := PolyTimeLinSpace.fst.comp pPN6
  let pPN7 := PolyTimeLinSpace.snd.comp pPN6
  let pTargV := PolyTimeLinSpace.fst.comp pPN7
  let pTargW := PolyTimeLinSpace.snd.comp pPN7
  -- Ctrl fields
  let pPhase := PolyTimeLinSpace.fst.comp pCtrl
  let pC1 := PolyTimeLinSpace.snd.comp pCtrl
  let pL0 := PolyTimeLinSpace.fst.comp pC1
  let pC2 := PolyTimeLinSpace.snd.comp pC1
  let pS := PolyTimeLinSpace.fst.comp pC2
  let pC3 := PolyTimeLinSpace.snd.comp pC2
  let pK := PolyTimeLinSpace.fst.comp pC3
  let pC4 := PolyTimeLinSpace.snd.comp pC3
  let pCK := PolyTimeLinSpace.fst.comp pC4
  let pC5 := PolyTimeLinSpace.snd.comp pC4
  let pSK := PolyTimeLinSpace.fst.comp pC5
  let pC6 := PolyTimeLinSpace.snd.comp pC5
  let pNextC := PolyTimeLinSpace.fst.comp pC6
  let pNextS := PolyTimeLinSpace.snd.comp pC6
  -- Inner fields
  let pV := PolyTimeLinSpace.fst.comp pInn
  let pI1 := PolyTimeLinSpace.snd.comp pInn
  let pU := PolyTimeLinSpace.fst.comp pI1
  let pI2 := PolyTimeLinSpace.snd.comp pI1
  let pSeenC := PolyTimeLinSpace.fst.comp pI2
  let pI3 := PolyTimeLinSpace.snd.comp pI2
  let pSeenS := PolyTimeLinSpace.fst.comp pI3
  let pI4 := PolyTimeLinSpace.snd.comp pI3
  let pStep := PolyTimeLinSpace.fst.comp pI4
  let pI5 := PolyTimeLinSpace.snd.comp pI4
  let pCurV := PolyTimeLinSpace.fst.comp pI5
  let pI6 := PolyTimeLinSpace.snd.comp pI5
  let pCand := PolyTimeLinSpace.fst.comp pI6
  let pPathW := PolyTimeLinSpace.snd.comp pI6
  -- Flags fields
  let pBestF := PolyTimeLinSpace.fst.comp pFlg
  let pF1 := PolyTimeLinSpace.snd.comp pFlg
  let pBestW := PolyTimeLinSpace.fst.comp pF1
  let pF2 := PolyTimeLinSpace.snd.comp pF1
  let pBestU := PolyTimeLinSpace.fst.comp pF2
  let pF3 := PolyTimeLinSpace.snd.comp pF2
  let pEvHit := PolyTimeLinSpace.fst.comp pF3
  let pF4 := PolyTimeLinSpace.snd.comp pF3
  let pEvDist := PolyTimeLinSpace.fst.comp pF4
  let pRet := PolyTimeLinSpace.snd.comp pF4
  let encIn := encPair encS (encOption encBool)
  let mkCtrl' {f1 f2 f3 f4 f5 f6 f7 f8}
      (ph : PolyTimeLinSpace f1 encIn encNat) (l : PolyTimeLinSpace f2 encIn encNat)
      (s : PolyTimeLinSpace f3 encIn encNat) (k : PolyTimeLinSpace f4 encIn encNat)
      (c : PolyTimeLinSpace f5 encIn encNat) (sk : PolyTimeLinSpace f6 encIn encNat)
      (nc : PolyTimeLinSpace f7 encIn encNat) (ns : PolyTimeLinSpace f8 encIn encNat) :=
    ph.prod (l.prod (s.prod (k.prod (c.prod (sk.prod (nc.prod ns))))))
  let mkInn' {f1 f2 f3 f4 f5 f6 f7 f8}
      (v : PolyTimeLinSpace f1 encIn encNat) (u : PolyTimeLinSpace f2 encIn encNat)
      (sc : PolyTimeLinSpace f3 encIn encNat) (ss : PolyTimeLinSpace f4 encIn encNat)
      (st : PolyTimeLinSpace f5 encIn encNat) (cv : PolyTimeLinSpace f6 encIn encNat)
      (ca : PolyTimeLinSpace f7 encIn encNat) (pw : PolyTimeLinSpace f8 encIn encNat) :=
    v.prod (u.prod (sc.prod (ss.prod (st.prod (cv.prod (ca.prod pw))))))
  let mkFlg' {f1 f2 f3 f4 f5 f6}
      (bf : PolyTimeLinSpace f1 encIn encBool) (bw : PolyTimeLinSpace f2 encIn encNat)
      (bu : PolyTimeLinSpace f3 encIn encBool) (eh : PolyTimeLinSpace f4 encIn encBool)
      (ed : PolyTimeLinSpace f5 encIn encNat) (rp : PolyTimeLinSpace f6 encIn encNat) :=
    bf.prod (bw.prod (bu.prod (eh.prod (ed.prod rp))))
  let mkSt {f1 f2 f3 f4 f5 f6 f7}
      (pp : PolyTimeLinSpace f1 encIn (encDCParams encE)) (cc : PolyTimeLinSpace f2 encIn encDCCtrl)
      (ii : PolyTimeLinSpace f3 encIn encDCInner) (ff : PolyTimeLinSpace f4 encIn encDCFlags)
      (si : PolyTimeLinSpace f5 encIn encI) (se : PolyTimeLinSpace f6 encIn encEd)
      (sw : PolyTimeLinSpace f7 encIn encW) :=
    pp.prod (cc.prod (ii.prod (ff.prod (si.prod (se.prod sw)))))
  let pRej := mkSt pP (mkCtrl' (.const 19) pL0 pS pK pCK pSK pNextC pNextS) pInn pFlg pSI pSEd pSW
  let pRej0 := mkSt pP (mkCtrl' (.const 19) pL0 pS pK pCK pSK pNextC pNextS) pInn pFlg
    (.const B.initState) (.const B.defaultEdge) (.const B.defaultWeight)
  -- Phase 0
  let pNP := hB.initParams.comp pSI
  let pNPN := PolyTimeLinSpace.fst.comp pNP
  let pW0 := PolyTimeLinSpace.fst.comp pNPN
  let pD0 := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp pNPN)
  let pSp0 := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp pNPN))
  let pN4 := PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp pNPN)))
  let pSL0 := PolyTimeLinSpace.fst.comp pN4
  let pSV0 := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp pN4)
  let pTL0 := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp pN4))
  let pTV0 := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp pN4)))
  let pHit0 := (((pSL0.natLe pD0).boolAnd (pSV0.natLt pW0)).boolAnd
    (pSL0.eq pTL0)).boolAnd (pSV0.eq pTV0)
  let pInn0 := mkInn' (.const 0) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0)
    (.const 0)
  let pPh0 := (hB.initDone.comp pSI).ite
    ((hB.initOk.comp pSI).ite
      (((PolyTimeLinSpace.const (encA := encIn) 1).natLe pW0 |>.boolAnd
        ((PolyTimeLinSpace.const (encA := encIn) 1).natLe pSp0)).ite
        (mkSt pNP (mkCtrl' (.const 1) (.const 0) (.const 0) (.const 0) (.const 1)
            (.const 0) (.const 0) (.const 0)) pInn0
          (mkFlg' (.const false) (.const 0) (.const true) pHit0 (.const 0) (.const 0))
          (.const B.initState) (.const B.defaultEdge) (.const B.defaultWeight))
        pRej0)
      pRej0)
    (mkSt pP pCtrl pInn pFlg (hB.nextInit.comp (pSI.prod pRep)) pSEd pSW)
  let pFlg0 := mkFlg' (.const false) (.const 0) (.const true) pEvHit pEvDist (.const 0)
  -- Phase 1
  let pPh1 := PolyTimeLinSpace.iteDecide (pL0.natLt pDepth)
    (PolyTimeLinSpace.iteDecide (pS.natLt pWidth)
      (mkSt pP (mkCtrl' (.const 2) pL0 pS (.const 0) (.const 1) (.const 0) (.const 0) (.const 0))
        pInn0 pFlg0 pSI pSEd pSW)
      (mkSt pP (mkCtrl' (.const 1) pL0.natSucc (.const 0) (.const 0) (.const 1) (.const 0)
          (.const 0) (.const 0)) pInn0 pFlg0 pSI pSEd pSW))
    (mkSt pP (mkCtrl' (.const 15) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0)
        (.const 0) (.const 0)) pInn0 pFlg0 pSI pSEd pSW)
  -- Phase 2
  let pKMax := (((pL0.natDiv pSpan).natSucc.natMul pSpan).natMin pDepth).natSub pL0
  let pPh2 := PolyTimeLinSpace.iteDecide (pK.natLt pKMax)
    (mkSt pP (mkCtrl' (.const 3) pL0 pS pK pCK pSK (.const 0) (.const 0)) pInn0 pFlg0 pSI pSEd pSW)
    (mkSt pP (mkCtrl' (.const 1) pL0 pS.natSucc (.const 0) (.const 1) (.const 0) (.const 0)
        (.const 0)) pInn0 pFlg0 pSI pSEd pSW)
  -- Phase 3
  let pPh3 := PolyTimeLinSpace.iteDecide (pV.natLt pWidth)
    (mkSt pP (mkCtrl' (.const 4) pL0 pS pK pCK pSK pNextC pNextS)
      (mkInn' pV (.const 0) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0))
      pFlg0 pSI pSEd pSW)
    (mkSt pP (mkCtrl' (.const 2) pL0 pS pK.natSucc pNextC pNextS (.const 0) (.const 0))
      pInn0 pFlg0 pSI pSEd pSW)
  -- Phase 4
  let pPh4 := PolyTimeLinSpace.iteDecide (pU.natLt pWidth)
    (PolyTimeLinSpace.iteDecide (pRep.eq (.const (some true)))
      (mkSt pP (mkCtrl' (.const 5) pL0 pS pK pCK pSK pNextC pNextS)
        (mkInn' pV pU pSeenC pSeenS (.const 0) pS (.const 0) (.const 0)) pFlg pSI pSEd pSW)
      (mkSt pP (mkCtrl' (.const 4) pL0 pS pK pCK pSK pNextC pNextS)
        (mkInn' pV pU.natSucc pSeenC pSeenS (.const 0) (.const 0) (.const 0) (.const 0))
        pFlg pSI pSEd pSW))
    (((pSeenC.eq pCK).boolAnd (pSeenS.eq pSK)).ite
      (mkSt pP (mkCtrl' (.const 11) pL0 pS pK pCK pSK pNextC pNextS) pInn
        (mkFlg' pBestF pBestW pBestU pEvHit pEvDist (.const 0)) pSI pSEd pSW)
      pRej)
  -- Phase 5
  let pPh5 := PolyTimeLinSpace.iteDecide (pStep.natLt pK)
    (mkSt pP (mkCtrl' (.const 6) pL0 pS pK pCK pSK pNextC pNextS)
      (mkInn' pV pU pSeenC pSeenS pStep pCurV (.const 0) pPathW) pFlg pSI pSEd pSW)
    (PolyTimeLinSpace.iteDecide (pCurV.eq pU)
      (mkSt pP (mkCtrl' (.const 16) pL0 pS pK pCK pSK pNextC pNextS)
        (mkInn' pV pU pSeenC.natSucc (pSeenS.natAdd pPathW) pStep pCurV pCand pPathW)
        (mkFlg' pBestF pBestW pBestU pEvHit pEvDist (.const 1))
        pSI (hB.startEdge.comp (pEnv.prod ((pL0.natAdd pK).prod (pU.prod pV)))) pSW)
      pRej)
  -- Phase 6
  let pPh6 := PolyTimeLinSpace.iteDecide (pCand.natLt pWidth)
    (PolyTimeLinSpace.iteDecide (pRep.eq (.const (some true)))
      (mkSt pP (mkCtrl' (.const 16) pL0 pS pK pCK pSK pNextC pNextS) pInn
        (mkFlg' pBestF pBestW pBestU pEvHit pEvDist (.const 0))
        pSI (hB.startEdge.comp (pEnv.prod ((pL0.natAdd pStep).prod (pCurV.prod pCand)))) pSW)
      (mkSt pP (mkCtrl' (.const 6) pL0 pS pK pCK pSK pNextC pNextS)
        (mkInn' pV pU pSeenC pSeenS pStep pCurV pCand.natSucc pPathW) pFlg pSI pSEd pSW))
    pRej
  -- Phase 11
  let pPh11 := pBestF.boolNot.ite
    (mkSt pP (mkCtrl' (.const 3) pL0 pS pK pCK pSK pNextC pNextS)
      (mkInn' pV.natSucc (.const 0) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0)
        (.const 0)) pFlg0 pSI pSEd pSW)
    (pBestU.boolNot.ite pRej
      (mkSt pP (mkCtrl' (.const 17) pL0 pS pK pCK pSK pNextC pNextS) pInn
        (mkFlg' pBestF pBestW pBestU pEvHit pEvDist (.const 3))
        pSI pSEd (hB.startWeight.comp (pEnv.prod (((pL0.natAdd pK).natSucc).prod pV)))))
  -- Phase 14 (bit-extraction loop for `evalMode ≥ 3`: tests `(wt + evalDist).testBit targetW`)
  let pPh14 := PolyTimeLinSpace.iteDecide (pEvDist.eq (.const 0))
    (mkSt pP (mkCtrl' (.const 19) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0)
      (.const 0)) pInn0 (mkFlg' (.const false) pBestW (.const true) pEvHit (.const 0) (.const 0))
      pSI pSEd pSW)
    (PolyTimeLinSpace.iteDecide (pBestW.eq pTargW)
      (mkSt pP (mkCtrl' (PolyTimeLinSpace.iteDecide ((pEvDist.natMod (.const 2)).eq (.const 1))
          (.const 18) (.const 19)) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0)
          (.const 0) (.const 0)) pInn0
        (mkFlg' (.const false) pBestW (.const true) pEvHit pEvDist (.const 0)) pSI pSEd pSW)
      (mkSt pP (mkCtrl' (.const 14) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0)
        (.const 0) (.const 0)) pInn0
        (mkFlg' (.const false) pBestW.natSucc (.const true) pEvHit (pEvDist.natDiv (.const 2))
          (.const 0)) pSI pSEd pSW))
  -- Phase 15
  let pPh15 := PolyTimeLinSpace.iteDecide (pMode.eq (.const 0))
    (mkSt pP (mkCtrl' (.const 18) pL0 pS pK pCK pSK pNextC pNextS) pInn pFlg pSI pSEd pSW)
    (PolyTimeLinSpace.iteDecide (pMode.eq (.const 1))
      (mkSt pP (mkCtrl' (pEvHit.ite (.const 18) (.const 19)) pL0 pS pK pCK pSK pNextC pNextS)
        pInn pFlg pSI pSEd pSW)
      ((pEvHit.boolAnd ((pStartL.natLe pDepth).boolAnd (pStartV.natLt pWidth))).ite
        (mkSt pP (mkCtrl' (.const 17) pL0 pS pK pCK pSK pNextC pNextS) pInn
          (mkFlg' pBestF pBestW pBestU pEvHit pEvDist (.const 4))
          pSI pSEd (hB.startWeight.comp (pEnv.prod (pStartL.prod pStartV))))
        pRej))
  -- Phase 16
  let pHasE := hB.edgeAns.comp pSEd
  let pUpdF := pBestF.boolNot.ite (.const true)
    (PolyTimeLinSpace.iteDecide (pPathW.natLt pBestW) (.const true)
      (PolyTimeLinSpace.iteDecide (pPathW.eq pBestW) (.const true) pBestF))
  let pUpdW := pBestF.boolNot.ite pPathW
    (PolyTimeLinSpace.iteDecide (pPathW.natLt pBestW) pPathW
      (PolyTimeLinSpace.iteDecide (pPathW.eq pBestW) pBestW pBestW))
  let pUpdU := pBestF.boolNot.ite (.const true)
    (PolyTimeLinSpace.iteDecide (pPathW.natLt pBestW) (.const true)
      (PolyTimeLinSpace.iteDecide (pPathW.eq pBestW) (.const false) pBestU))
  let pNbF := pHasE.ite pUpdF pBestF
  let pNbW := pHasE.ite pUpdW pBestW
  let pNbU := pHasE.ite pUpdU pBestU
  let pPh16 := (hB.edgeDone.comp pSEd).ite
    (PolyTimeLinSpace.iteDecide (pRet.eq (.const 0))
      (pHasE.ite
        (mkSt pP (mkCtrl' (.const 17) pL0 pS pK pCK pSK pNextC pNextS) pInn
          (mkFlg' pBestF pBestW pBestU pEvHit pEvDist (.const 2))
          pSI (.const B.defaultEdge)
          (hB.startWeight.comp (pEnv.prod (((pL0.natAdd pStep).natSucc).prod pCand))))
        (mkSt pP (mkCtrl' (.const 19) pL0 pS pK pCK pSK pNextC pNextS) pInn pFlg
          pSI (.const B.defaultEdge) pSW))
      (mkSt pP (mkCtrl' (.const 4) pL0 pS pK pCK pSK pNextC pNextS)
        (mkInn' pV pU.natSucc pSeenC pSeenS (.const 0) (.const 0) (.const 0) (.const 0))
        (mkFlg' pNbF pNbW pNbU pEvHit pEvDist pRet) pSI (.const B.defaultEdge) pSW))
    (mkSt pP pCtrl pInn pFlg pSI (hB.nextEdge.comp (pSEd.prod pRep)) pSW)
  -- Phase 17
  let pWt := hB.weightAns.comp pSW
  let pDNew := pBestW.natAdd pWt
  let pHit := (((pL0.eq pStartL).boolAnd (pS.eq pStartV)).boolAnd
    (((pL0.natAdd pK).natSucc).eq pTargL)).boolAnd (pV.eq pTargV)
  let pPh17 := (hB.weightDone.comp pSW).ite
    (PolyTimeLinSpace.iteDecide (pRet.eq (.const 2))
      (mkSt pP (mkCtrl' (.const 5) pL0 pS pK pCK pSK pNextC pNextS)
        (mkInn' pV pU pSeenC pSeenS pStep.natSucc pCand (.const 0) (pPathW.natAdd pWt))
        pFlg pSI pSEd (.const B.defaultWeight))
      (PolyTimeLinSpace.iteDecide (pRet.eq (.const 3))
        (mkSt pP (mkCtrl' (.const 3) pL0 pS pK pCK pSK pNextC.natSucc (pNextS.natAdd pDNew))
          (mkInn' pV.natSucc (.const 0) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0)
            (.const 0))
          (mkFlg' (.const false) (.const 0) (.const true) (pHit.ite (.const true) pEvHit)
            (pHit.ite pDNew pEvDist) (.const 0))
          pSI pSEd (.const B.defaultWeight))
        (PolyTimeLinSpace.iteDecide (pMode.eq (.const 2))
          (mkSt pP (mkCtrl' (PolyTimeLinSpace.iteDecide ((pWt.natAdd pEvDist).eq pTargW)
              (.const 18) (.const 19)) pL0 pS pK pCK pSK pNextC pNextS)
            pInn pFlg pSI pSEd (.const B.defaultWeight))
          (mkSt pP (mkCtrl' (.const 14) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0)
              (.const 0) (.const 0)) pInn0
            (mkFlg' (.const false) (.const 0) (.const true) pEvHit (pWt.natAdd pEvDist) (.const 0))
            pSI pSEd (.const B.defaultWeight)))))
    (mkSt pP pCtrl pInn pFlg pSI pSEd (hB.nextWeight.comp (pSW.prod pRep)))
  refine (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 0)) pPh0
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 1)) pPh1
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 2)) pPh2
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 3)) pPh3
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 4)) pPh4
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 5)) pPh5
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 6)) pPh6
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 11)) pPh11
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 14)) pPh14
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 15)) pPh15
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 16)) pPh16
    (PolyTimeLinSpace.iteDecide (pPhase.eq (.const 17)) pPh17 pSt)))))))))))).of_fun_eq fun p => ?_
  rcases p with ⟨⟨⟨⟨width, depth, span, evalMode, startL, startV, targetL, targetV, targetW⟩, env⟩,
    ⟨phase, l0, s, k, cK, sK, nextC, nextS⟩,
    ⟨v, u, seenC, seenS, step, curV, cand, pathW⟩,
    ⟨bestF, bestW, bestU, evalHit, evalDist, retPhase⟩, sI, sEd, sW⟩, rep⟩
  dsimp only [layeredDCQM, pSt, pRep, pP, pR1, pCtrl, pR2, pInn, pR3, pFlg, pR4, pSI, pR5, pSEd,
    pSW, pPN, pEnv, pWidth, pPN1, pDepth, pPN2, pSpan, pPN3, pMode, pPN4, pStartL, pPN5, pStartV,
    pPN6, pTargL, pPN7, pTargV, pTargW, pPhase, pC1, pL0, pC2, pS, pC3, pK, pC4, pCK, pC5, pSK,
    pC6, pNextC, pNextS, pV, pI1, pU, pI2, pSeenC, pI3, pSeenS, pI4, pStep, pI5, pCurV, pI6,
    pCand, pPathW, pBestF, pF1, pBestW, pF2, pBestU, pF3, pEvHit, pF4, pEvDist, pRet,
    mkCtrl', mkInn', mkFlg', mkSt, pRej, pRej0, pInn0, pFlg0, pNP, pNPN, pW0, pD0, pSp0, pN4, pSL0,
    pSV0, pTL0, pTV0, pHit0, pPh0, pPh1, pPh2, pPh3, pPh4, pPh5, pPh6, pPh11, pPh14, pPh15, pPh16,
    pPh17, pKMax, pHasE, pUpdF, pUpdW, pUpdU, pNbF, pNbW, pNbU, pWt, pDNew, pHit, updateBest_eq]
  by_cases h0 : phase = 0
  · simp only [h0, ↓reduceIte]
    cases B.initDone sI <;> simp only [Bool.false_eq_true, ↓reduceIte]
    cases B.initOk sI <;> simp only [Bool.false_eq_true, ↓reduceIte]
    rcases B.initParams sI with ⟨⟨w0, d0, sp0, m0, sL0, sV0, tL0, tV0, tW0⟩, e0⟩
    by_cases hws : 1 ≤ w0 ∧ 1 ≤ sp0 <;> simp [hws, Bool.and_assoc]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : phase = 1; · simp [h1]
    simp only [h1, ↓reduceIte]
    by_cases h2 : phase = 2; · simp [h2]
    simp only [h2, ↓reduceIte]
    by_cases h3 : phase = 3; · simp [h3]
    simp only [h3, ↓reduceIte]
    by_cases h4 : phase = 4
    · simp only [h4, ↓reduceIte]
      by_cases hu : u < width
      · simp [hu]
      · simp only [hu, ↓reduceIte]
        by_cases hcs : seenC = cK ∧ seenS = sK <;> simp [hcs]
    simp only [h4, ↓reduceIte]
    by_cases h5 : phase = 5; · simp [h5]
    simp only [h5, ↓reduceIte]
    by_cases h6 : phase = 6; · simp [h6]
    simp only [h6, ↓reduceIte]
    by_cases h11 : phase = 11; · simp [h11]
    simp only [h11, ↓reduceIte]
    by_cases h14 : phase = 14; · simp [h14]
    simp only [h14, ↓reduceIte]
    by_cases h15 : phase = 15
    · simp only [h15, ↓reduceIte]
      by_cases hm0 : evalMode = 0; · simp [hm0]
      simp only [hm0, ↓reduceIte]
      by_cases hm1 : evalMode = 1; · simp [hm1]
      simp only [hm1, ↓reduceIte]
      by_cases heh : evalHit = true ∧ startL ≤ depth ∧ startV < width <;> simp [heh]
    simp only [h15, ↓reduceIte]
    by_cases h16 : phase = 16
    · simp only [h16, ↓reduceIte]
      cases B.edgeDone sEd <;> simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hr0 : retPhase = 0
      · simp [hr0]
      · simp only [hr0, ↓reduceIte]
        cases B.edgeAns sEd
        · simp
        · cases bestF
          · simp
          · by_cases hlt : pathW < bestW
            · simp [hlt]
            · by_cases heq : pathW = bestW <;> simp [hlt, heq]
    simp only [h16, ↓reduceIte]
    by_cases h17 : phase = 17
    · simp only [h17, ↓reduceIte]
      cases B.weightDone sW <;> simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hr2 : retPhase = 2
      · simp [hr2]
      · simp only [hr2, ↓reduceIte]
        by_cases hr3 : retPhase = 3
        · simp only [hr3, ↓reduceIte]
          by_cases hhit : l0 = startL ∧ s = startV ∧ l0 + k + 1 = targetL ∧ v = targetV <;>
            simp_all [Bool.and_assoc]
        · by_cases hm2 : evalMode = 2 <;> simp [hr3, hm2]
    · simp [h17]

/-! #### Deterministic Subroutine Execution Specs -/

/-- A deterministic sub-computation `(done, act, next)` runs on `input` from `s0` to `s1` within
`steps` steps, using only `.nop` and `.readInput pos` (`pos ≤ PosMax`), keeping `(enc s).length ≤
subSmax`. -/
@[expose] def DetSubRun {S : Type} (enc : S ↪ List Bool) (done : S → Bool) (act : S → StackAct)
    (next : S × Option Bool → S) (input : List Bool) (subSmax PosMax : ℕ) :
    ℕ → S → S → Prop
  | 0, s0, s1 => done s0 = true ∧ s0 = s1 ∧ (enc s0).length ≤ subSmax
  | n + 1, s0, s1 =>
    (enc s0).length ≤ subSmax ∧
    if done s0 then s0 = s1
    else
      match act s0 with
      | .nop => DetSubRun enc done act next input subSmax PosMax n (next (s0, none)) s1
      | .readInput pos =>
        pos ≤ PosMax ∧
        DetSubRun enc done act next input subSmax PosMax n (next (s0, input[pos]?)) s1
      | _ => False

theorem DetSubRun.zero_iff {S : Type} {enc : S ↪ List Bool} {done : S → Bool} {act : S → StackAct}
    {next : S × Option Bool → S} {input : List Bool} {subSmax PosMax : ℕ} {s0 s1 : S} :
    DetSubRun enc done act next input subSmax PosMax 0 s0 s1 ↔
      done s0 = true ∧ s0 = s1 ∧ (enc s0).length ≤ subSmax := Iff.rfl

theorem DetSubRun.succ_iff {S : Type} {enc : S ↪ List Bool} {done : S → Bool} {act : S → StackAct}
    {next : S × Option Bool → S} {input : List Bool} {subSmax PosMax n : ℕ} {s0 s1 : S} :
    DetSubRun enc done act next input subSmax PosMax (n + 1) s0 s1 ↔
      (enc s0).length ≤ subSmax ∧
      if done s0 then s0 = s1
      else
        match act s0 with
        | .nop => DetSubRun enc done act next input subSmax PosMax n (next (s0, none)) s1
        | .readInput pos =>
          pos ≤ PosMax ∧
          DetSubRun enc done act next input subSmax PosMax n (next (s0, input[pos]?)) s1
        | _ => False := Iff.rfl

theorem DetSubRun.mono {S : Type} {enc : S ↪ List Bool} {done : S → Bool} {act : S → StackAct}
    {next : S × Option Bool → S} {input : List Bool} {subSmax PosMax n m : ℕ} {s0 s1 : S}
    (h : DetSubRun enc done act next input subSmax PosMax n s0 s1) (hnm : n ≤ m) :
    DetSubRun enc done act next input subSmax PosMax m s0 s1 := by
  induction n generalizing m s0 with
  | zero =>
    obtain ⟨hd, rfl, hl⟩ := h
    cases m with
    | zero => exact ⟨hd, rfl, hl⟩
    | succ m => exact ⟨hl, by simp [hd]⟩
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨hl, hrest⟩ := h
    refine ⟨hl, ?_⟩
    cases hd : done s0
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      cases ha : act s0 with
      | nop => simp only [ha] at hrest ⊢; exact ih hrest (by omega)
      | readInput pos => simp only [ha] at hrest ⊢; exact ⟨hrest.1, ih hrest.2 (by omega)⟩
      | emitAccept | emitReject | branch | push _ | pop => simp only [ha] at hrest ⊢
    · simpa [hd] using hrest

theorem DetSubRun.done_eq_true {S : Type} {enc : S ↪ List Bool} {done : S → Bool}
    {act : S → StackAct} {next : S × Option Bool → S} {input : List Bool} {subSmax PosMax n : ℕ}
    {s0 s1 : S} (h : DetSubRun enc done act next input subSmax PosMax n s0 s1) :
    done s1 = true := by
  induction n generalizing s0 with
  | zero => exact h.2.1 ▸ h.1
  | succ n ih =>
    obtain ⟨_, hr⟩ := h
    cases hd : done s0
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hr
      cases ha : act s0 with
      | nop => simp only [ha] at hr; exact ih hr
      | readInput pos => simp only [ha] at hr; exact ih hr.2
      | emitAccept | emitReject | branch | push _ | pop => simp only [ha] at hr
    · simp only [hd, ↓reduceIte] at hr; exact hr ▸ hd

theorem DetSubRun.of_done {S : Type} {enc : S ↪ List Bool} {done : S → Bool}
    {act : S → StackAct} {next : S × Option Bool → S} {input : List Bool} {subSmax PosMax : ℕ}
    {s0 : S} (hd : done s0 = true) (hsz : (enc s0).length ≤ subSmax) :
    DetSubRun enc done act next input subSmax PosMax 0 s0 s0 :=
  ⟨hd, rfl, hsz⟩

theorem DetSubRun.of_nop {S : Type} {enc : S ↪ List Bool} {done : S → Bool}
    {act : S → StackAct} {next : S × Option Bool → S} {input : List Bool} {subSmax PosMax n : ℕ}
    {s0 s1 : S} (hsz : (enc s0).length ≤ subSmax) (hd : done s0 = false) (ha : act s0 = .nop)
    (hnext : DetSubRun enc done act next input subSmax PosMax n (next (s0, none)) s1) :
    DetSubRun enc done act next input subSmax PosMax (n + 1) s0 s1 :=
  ⟨hsz, by simp only [hd, Bool.false_eq_true, ↓reduceIte, ha]; exact hnext⟩

theorem DetSubRun.of_readInput {S : Type} {enc : S ↪ List Bool} {done : S → Bool}
    {act : S → StackAct} {next : S × Option Bool → S} {input : List Bool} {subSmax PosMax n : ℕ}
    {s0 s1 : S} {pos : ℕ} (hsz : (enc s0).length ≤ subSmax) (hd : done s0 = false)
    (ha : act s0 = .readInput pos) (hpos : pos ≤ PosMax)
    (hnext : DetSubRun enc done act next input subSmax PosMax n (next (s0, input[pos]?)) s1) :
    DetSubRun enc done act next input subSmax PosMax (n + 1) s0 s1 :=
  ⟨hsz, by simp only [hd, Bool.false_eq_true, ↓reduceIte, ha]; exact ⟨hpos, hnext⟩⟩

theorem DetSubRun.embed {S T : Type} {encS : S ↪ List Bool} {encT : T ↪ List Bool}
    {doneS : S → Bool} {actS : S → StackAct} {nextS : S × Option Bool → S}
    {doneT : T → Bool} {actT : T → StackAct} {nextT : T × Option Bool → T}
    {input : List Bool} {sMax tMax PosMax n m : ℕ} {s0 s1 : S} {t1 : T}
    (emb : S → T)
    (hrun : DetSubRun encS doneS actS nextS input sMax PosMax n s0 s1)
    (hsz : ∀ s, (encS s).length ≤ sMax → (encT (emb s)).length ≤ tMax)
    (hnd : ∀ s, doneS s = false → doneT (emb s) = false)
    (hact : ∀ s, doneS s = false → actT (emb s) = actS s)
    (hnxt : ∀ s rep, doneS s = false → nextT (emb s, rep) = emb (nextS (s, rep)))
    (hcont : DetSubRun encT doneT actT nextT input tMax PosMax m (emb s1) t1) :
    DetSubRun encT doneT actT nextT input tMax PosMax (n + m) (emb s0) t1 := by
  induction n generalizing s0 with
  | zero =>
    obtain ⟨_, rfl, _⟩ := hrun
    simpa only [Nat.zero_add] using hcont
  | succ n ih =>
    obtain ⟨hs0, hrest⟩ := hrun
    cases hd : doneS s0 with
    | true =>
      simp only [hd, ↓reduceIte] at hrest
      subst hrest
      exact hcont.mono (by omega)
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrest
      rw [Nat.succ_add]
      cases ha : actS s0 with
      | nop =>
        simp only [ha] at hrest
        exact DetSubRun.of_nop (hsz s0 hs0) (hnd s0 hd) ((hact s0 hd).trans ha)
          (by rw [hnxt s0 none hd]; exact ih hrest)
      | readInput pos =>
        simp only [ha] at hrest
        exact DetSubRun.of_readInput (hsz s0 hs0) (hnd s0 hd) ((hact s0 hd).trans ha) hrest.1
          (by rw [hnxt s0 input[pos]? hd]; exact ih hrest.2)
      | emitAccept | emitReject | branch | push _ | pop => simp only [ha] at hrest

/-- Length bound on `encDCState` from component lengths. -/
theorem length_encDCState_le {E SInit SEdge SWeight : Type}
    (encE : E ↪ List Bool) (encI : SInit ↪ List Bool)
    (encEd : SEdge ↪ List Bool) (encW : SWeight ↪ List Bool)
    (st : DCState E SInit SEdge SWeight)
    {M Emax Imax Edmax Wmax : ℕ}
    (hN : ∀ x ∈ [st.1.1.1, st.1.1.2.1, st.1.1.2.2.1, st.1.1.2.2.2.1, st.1.1.2.2.2.2.1,
        st.1.1.2.2.2.2.2.1, st.1.1.2.2.2.2.2.2.1, st.1.1.2.2.2.2.2.2.2.1, st.1.1.2.2.2.2.2.2.2.2,
        st.2.1.1, st.2.1.2.1, st.2.1.2.2.1, st.2.1.2.2.2.1, st.2.1.2.2.2.2.1, st.2.1.2.2.2.2.2.1,
        st.2.1.2.2.2.2.2.2.1, st.2.1.2.2.2.2.2.2.2,
        st.2.2.1.1, st.2.2.1.2.1, st.2.2.1.2.2.1, st.2.2.1.2.2.2.1, st.2.2.1.2.2.2.2.1,
        st.2.2.1.2.2.2.2.2.1, st.2.2.1.2.2.2.2.2.2.1, st.2.2.1.2.2.2.2.2.2.2,
        st.2.2.2.1.2.1, st.2.2.2.1.2.2.2.2.1, st.2.2.2.1.2.2.2.2.2],
      (encNat x).length ≤ M)
    (hE : (encE st.1.2).length ≤ Emax)
    (hI : (encI st.2.2.2.2.1).length ≤ Imax)
    (hEd : (encEd st.2.2.2.2.2.1).length ≤ Edmax)
    (hW : (encW st.2.2.2.2.2.2).length ≤ Wmax) :
    (encDCState encE encI encEd encW st).length ≤
      2000 * (M + 1) + 16 * Emax + 8 * Imax + 8 * Edmax + 8 * Wmax + 2000 := by
  rcases st with ⟨⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, env⟩,
    ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩,
    ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩,
    ⟨d1, d2, d3, d4, d5, d6⟩, sI, sEd, sW⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hN
  rcases hN with ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9,
    hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8,
    hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hd2, hd5, hd6⟩
  dsimp only at hE hI hEd hW
  simp only [encDCState, encDCParams, encDCCtrl, encDCInner, encDCFlags, length_encPair,
    encBool_apply, List.length_singleton]
  omega

private theorem detSubRun_lift_ldc {St Sub : Type}
    (M : StackNondetQM St) (encM : St ↪ List Bool) (encSub : Sub ↪ List Bool)
    (done : Sub → Bool) (actSub : Sub → StackAct) (nextSub : Sub × Option Bool → Sub)
    (embed : Sub → St)
    {input : List Bool} {Smax PosMax subMax t fuel : ℕ} {s s1 : Sub}
    (hactDone : ∀ u, done u = true → M.action (embed u) = .nop)
    (hactStep : ∀ u, done u = false → M.action (embed u) = actSub u)
    (hnxtStep : ∀ u rep, done u = false → M.next (embed u, rep) = embed (nextSub (u, rep)))
    (hrun : DetSubRun encSub done actSub nextSub input subMax PosMax t s s1)
    (hsz : ∀ u : Sub, (encSub u).length ≤ subMax → (encM (embed u)).length ≤ Smax)
    (hcont : M.BoundedExec encM input Smax PosMax false fuel (M.next (embed s1, none)) []) :
    M.BoundedExec encM input Smax PosMax false (t + 1 + fuel) (embed s) [] ∧
    M.acceptCount input (t + 1 + fuel) (embed s) [] =
      M.acceptCount input fuel (M.next (embed s1, none)) [] := by
  induction t generalizing s with
  | zero =>
    obtain ⟨hd, rfl, hl⟩ := hrun
    have hact := hactDone s hd
    rw [zero_add, Nat.add_comm 1 fuel]
    exact ⟨.nop (hsz s hl) hact hcont, by simp [StackNondetQM.acceptCount_succ, hact]⟩
  | succ t ih =>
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

/-- Deterministic execution helper: stepping `layeredDCQM B` in `phase = 16` (`EdgeSub`) consumes at
most `tEd + 1` fuel and preserves `acceptCount` and `BoundedExec`. -/
theorem edgeSub_run {E SInit SEdge SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool}
    {encEd : SEdge ↪ List Bool} {encW : SWeight ↪ List Bool}
    (B : LayeredDCBackend E SInit SEdge SWeight)
    {input : List Bool} {Smax PosMax subEdMax tEd fuel : ℕ}
    {params : DCParams E} {l0 s k cK sK nextC nextS : ℕ}
    {inner : DCInner} {flags : DCFlags} {sI : SInit} {sEd sEd1 : SEdge} {sW : SWeight}
    (hrun : DetSubRun encEd B.edgeDone B.actEdge B.nextEdge input subEdMax PosMax tEd sEd sEd1)
    (hsz : ∀ se : SEdge, (encEd se).length ≤ subEdMax →
      (encDCState encE encI encEd encW
        (params, (16, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, se, sW)).length ≤ Smax)
    (hcont : (layeredDCQM B).BoundedExec (encDCState encE encI encEd encW) input Smax PosMax false
      fuel ((layeredDCQM B).next
        ((params, (16, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd1, sW), none)) []) :
    (layeredDCQM B).BoundedExec (encDCState encE encI encEd encW) input Smax PosMax false
      (tEd + 1 + fuel)
      (params, (16, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sW) [] ∧
    (layeredDCQM B).acceptCount input (tEd + 1 + fuel)
      (params, (16, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sW) [] =
    (layeredDCQM B).acceptCount input fuel
      ((layeredDCQM B).next
        ((params, (16, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd1, sW), none)) [] :=
  detSubRun_lift_ldc (layeredDCQM B) (encDCState encE encI encEd encW) encEd
    B.edgeDone B.actEdge B.nextEdge
    (fun se => (params, (16, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, se, sW))
    (fun _ hd => by simp [layeredDCQM, hd]) (fun _ hd => by simp [layeredDCQM, hd])
    (fun _ _ hd => by simp [layeredDCQM, hd]) hrun hsz hcont

/-- Deterministic execution helper for `phase = 17` (`WeightSub`). -/
theorem weightSub_run {E SInit SEdge SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool}
    {encEd : SEdge ↪ List Bool} {encW : SWeight ↪ List Bool}
    (B : LayeredDCBackend E SInit SEdge SWeight)
    {input : List Bool} {Smax PosMax subWMax tW fuel : ℕ}
    {params : DCParams E} {l0 s k cK sK nextC nextS : ℕ}
    {inner : DCInner} {flags : DCFlags} {sI : SInit} {sEd : SEdge} {sW sW1 : SWeight}
    (hrun : DetSubRun encW B.weightDone B.actWeight B.nextWeight input subWMax PosMax tW sW sW1)
    (hsz : ∀ sw : SWeight, (encW sw).length ≤ subWMax →
      (encDCState encE encI encEd encW
        (params, (17, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sw)).length ≤ Smax)
    (hcont : (layeredDCQM B).BoundedExec (encDCState encE encI encEd encW) input Smax PosMax false
      fuel ((layeredDCQM B).next
        ((params, (17, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sW1), none)) []) :
    (layeredDCQM B).BoundedExec (encDCState encE encI encEd encW) input Smax PosMax false
      (tW + 1 + fuel)
      (params, (17, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sW) [] ∧
    (layeredDCQM B).acceptCount input (tW + 1 + fuel)
      (params, (17, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sW) [] =
    (layeredDCQM B).acceptCount input fuel
      ((layeredDCQM B).next
        ((params, (17, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sW1), none)) [] :=
  detSubRun_lift_ldc (layeredDCQM B) (encDCState encE encI encEd encW) encW
    B.weightDone B.actWeight B.nextWeight
    (fun sw => (params, (17, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sw))
    (fun _ hd => by simp [layeredDCQM, hd]) (fun _ hd => by simp [layeredDCQM, hd])
    (fun _ _ hd => by simp [layeredDCQM, hd]) hrun hsz hcont

/-- Deterministic execution helper for `phase = 0` (`InitSub`). -/
theorem initSub_run {E SInit SEdge SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool}
    {encEd : SEdge ↪ List Bool} {encW : SWeight ↪ List Bool}
    (B : LayeredDCBackend E SInit SEdge SWeight)
    {input : List Bool} {Smax PosMax subIMax tI fuel : ℕ}
    {params : DCParams E} {l0 s k cK sK nextC nextS : ℕ}
    {inner : DCInner} {flags : DCFlags} {sI sI1 : SInit} {sEd : SEdge} {sW : SWeight}
    (hrun : DetSubRun encI B.initDone B.actInit B.nextInit input subIMax PosMax tI sI sI1)
    (hsz : ∀ si : SInit, (encI si).length ≤ subIMax →
      (encDCState encE encI encEd encW
        (params, (0, l0, s, k, cK, sK, nextC, nextS), inner, flags, si, sEd, sW)).length ≤ Smax)
    (hcont : (layeredDCQM B).BoundedExec (encDCState encE encI encEd encW) input Smax PosMax false
      fuel ((layeredDCQM B).next
        ((params, (0, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI1, sEd, sW), none)) []) :
    (layeredDCQM B).BoundedExec (encDCState encE encI encEd encW) input Smax PosMax false
      (tI + 1 + fuel)
      (params, (0, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sW) [] ∧
    (layeredDCQM B).acceptCount input (tI + 1 + fuel)
      (params, (0, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI, sEd, sW) [] =
    (layeredDCQM B).acceptCount input fuel
      ((layeredDCQM B).next
        ((params, (0, l0, s, k, cK, sK, nextC, nextS), inner, flags, sI1, sEd, sW), none)) [] :=
  detSubRun_lift_ldc (layeredDCQM B) (encDCState encE encI encEd encW) encI
    B.initDone B.actInit B.nextInit
    (fun si => (params, (0, l0, s, k, cK, sK, nextC, nextS), inner, flags, si, sEd, sW))
    (fun _ hd => by simp [layeredDCQM, hd]) (fun _ hd => by simp [layeredDCQM, hd])
    (fun _ _ hd => by simp [layeredDCQM, hd]) hrun hsz hcont

/-! #### Full Unambiguity & Exact Acceptance Theorem for `layeredDCQM` -/

/-- Exact fuel budget for one `layeredDCQM` execution after `init` finishes, as an explicit
polynomial in `(width, depth, log Wmax, tEd, tW)`. -/
@[expose] def dcBodyFuel (width depth Wmax tEd tW : ℕ) : ℕ :=
  let fPath := (depth + 1) * (width + tEd + tW + 6) + tEd + 6
  let fU := (width + 1) * (fPath + 3) + 4
  let fV := (width + 1) * (fU + tW + 6) + 4
  let fK := (depth + 1) * (fV + 4) + 4
  (depth + 1) * (width + 1) * (fK + 4) + tW + Nat.log2 ((depth + 1) * Wmax) + 25

theorem dcBodyFuel_eq (width depth Wmax tEd tW : ℕ) :
    dcBodyFuel width depth Wmax tEd tW =
      let fPath := (depth + 1) * (width + tEd + tW + 6) + tEd + 6
      let fU := (width + 1) * (fPath + 3) + 4
      let fV := (width + 1) * (fU + tW + 6) + 4
      let fK := (depth + 1) * (fV + 4) + 4
      (depth + 1) * (width + 1) * (fK + 4) + tW + Nat.log2 ((depth + 1) * Wmax) + 25 := rfl

end LayeredDCMachine

end Papers.arxiv_2512_09374
