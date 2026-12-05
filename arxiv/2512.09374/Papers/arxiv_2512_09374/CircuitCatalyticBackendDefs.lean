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

public import Papers.arxiv_2512_09374.CircuitDoubleCount
public import Papers.arxiv_2512_09374.CircuitAuxPDATransitions
public import Papers.arxiv_2512_09374.CircuitAuxPDABackend
public import Papers.arxiv_2512_09374.CircuitSacHardQM
public import Papers.arxiv_2512_09374.ReachabilityCatalyticBackend

/-!
# Logspace Backend Definitions & `PolyTimeLinSpace` for the `SAC^1` Oracle (`circuit.tex`)

Defines the deterministic 4-subroutine backend `circuitBackend` (`CircuitDCBackend`) on
`hashCompQuery` bitstrings for a fixed `LogCFL` auxiliary pushdown automaton `M`:

1. **`CircuitInitState`**: parses `HCHdrReadState`, validates all header bounds, computes
   `s = cSpace * (log2 n + 1)`, `P3 = 3 ^ (2 * s + 1)`, `R = compiledRounds (At * (n + 1) ^ Dt)`,
   `S = surfCard`, `N = balancedGateCount S R`, `startID = initSurfaceCode`, `bitsN = log2 N + 1`,
   `r = (N + 1) ^ 5`, and finds `pr = cwPrime N r` via `PrimeSearchState`.
2. **`CircuitGateState`**: 0-step pure-arithmetic `balancedGateInfo` decoder.
3. **`CircuitOrState`**: `balancedOrClassify` + `Pow3VecState` + `≤ 2` input reads for
   `acceptSurfaceBool`, `stayStepBool`, and `pushPopStepBool`.
4. **`CircuitWeightState`**: evaluates `circuitWeight` via `balancedGateInfo`, `WordReadState`,
   `cwHashWithPrime`, and `remPow < Δ` multiplications by `circuitGamma r = 8 * r + 1`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.AuxPDA
open Cslib Cslib.Complexity Cslib.Circuits.Boolean

/-! ### 1. State Types, Encodings, and Backend Callbacks -/

section CircuitBackendDefs

/-- Environment carried by `circuitBackend`:
`((hlen, n, Δ, b, m), (cand, s, P3, R, S, N), (startID, pr, r, isEval))`. -/
abbrev CircuitEnv :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × Bool)

/-- Canonical binary encoding of `CircuitEnv`. -/
@[expose] def encCircuitEnv : CircuitEnv ↪ List Bool :=
  encPair
    (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))
    (encPair
      (encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))))
      (encPair encNat (encPair encNat (encPair encNat encBool))))

theorem encCircuitEnv_apply (x : CircuitEnv) :
    encCircuitEnv x =
      encPair
        (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))
        (encPair
          (encPair encNat
            (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))))
          (encPair encNat (encPair encNat (encPair encNat encBool)))) x := rfl

/-- Default idle `CircuitEnv`. -/
@[expose] def circuitDefaultEnv : CircuitEnv :=
  ((0, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0), (0, 2, 1, false))

/-- Auxiliary numeric registers `((vTmp, cnt, s, P3, R), (S, N, startID, bitsN, r))` of
`CircuitInitState`. -/
abbrev CircuitInitAux := (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)

/-- Canonical binary encoding of `CircuitInitAux`. -/
@[expose] def encCircuitInitAux : CircuitInitAux ↪ List Bool :=
  encPair
    (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))
    (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))

theorem encCircuitInitAux_apply (x : CircuitInitAux) :
    encCircuitInitAux x =
      encPair
        (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))
        (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))) x := rfl

/-- State `((stage, ok), hSt, pSt, aux)` of the `A_sac` initializer. -/
abbrev CircuitInitState := (ℕ × Bool) × HCHdrReadState × PrimeSearchState × CircuitInitAux

/-- Canonical binary encoding of `CircuitInitState`. -/
@[expose] def encCircuitInitState : CircuitInitState ↪ List Bool :=
  encPair (encPair encNat encBool)
    (encPair encHCHdrReadState (encPair encPrimeSearchState encCircuitInitAux))

theorem encCircuitInitState_apply (x : CircuitInitState) :
    encCircuitInitState x =
      encPair (encPair encNat encBool)
        (encPair encHCHdrReadState (encPair encPrimeSearchState encCircuitInitAux)) x := rfl

/-- Initial state of `CircuitInitState`. -/
@[expose] def circuitInitStart : CircuitInitState :=
  ((0, false), hcHdrInit, (2, 2, false), ((0, 1, 0, 1, 0), (0, 0, 0, 1, 1)))

/-- Termination predicate of `CircuitInitState`. -/
@[expose] def circuitInitDone (s : CircuitInitState) : Bool := decide (s.1.1 = 6)

/-- Validity flag of `CircuitInitState`. -/
@[expose] def circuitInitOk (s : CircuitInitState) : Bool := s.1.2

theorem circuitInitOk_eq (s : CircuitInitState) : circuitInitOk s = s.1.2 := rfl

/-- Action of `CircuitInitState`. -/
@[expose] def circuitInitAct (s : CircuitInitState) : StackAct :=
  if s.1.1 = 0 then hcHdrAct s.2.1 else .nop

theorem circuitInitAct_eq (s : CircuitInitState) :
    circuitInitAct s = if s.1.1 = 0 then hcHdrAct s.2.1 else .nop := rfl

/-- Transition of `CircuitInitState`. -/
@[expose] def circuitInitNext (k mStack mState q0Code cSpace At Dt cHash cCap : ℕ)
    (ΔFn : ℕ → ℕ) (p : CircuitInitState × Option Bool) : CircuitInitState :=
  let ((stg, ok), hSt, pSt, ((vTmp, cnt, s, P3, R), (S, N, startID, bitsN, r))) := p.1
  if stg = 0 then
    if hcHdrDone hSt then
      let inLen := hcHdrInputLen hSt
      let inLog := hcHdrLogLen hSt
      let n := hcHdrN hSt
      let Δ := hcHdrDelta hSt
      let b := hcHdrB hSt
      let m := hcHdrM hSt
      let hlen := hcHdrHlen hSt
      let ok0 := hcHdrOk hSt && decide (n ≤ inLen) && decide (1 ≤ Δ) &&
        decide (Δ ≤ ΔFn n) && decide (1 ≤ b) && decide (b ≤ cHash * inLog) &&
        decide (hlen + n + m * b ≤ inLen)
      if ok0 then
        ((1, false), hSt, pSt, ((n, 1, 0, 1, 0), (0, 0, 0, 1, 1)))
      else ((6, false), hSt, pSt, ((0, 1, 0, 1, 0), (0, 0, 0, 1, 1)))
    else
      ((0, false), hcHdrNext cCap (hSt, p.2), pSt,
        ((vTmp, cnt, s, P3, R), (S, N, startID, bitsN, r)))
  else if stg = 1 then
    if 1 < vTmp then
      ((1, false), hSt, pSt, ((vTmp / 2, cnt + 1, 0, 1, 0), (0, 0, 0, 1, 1)))
    else
      let sVal := cSpace * cnt
      ((2, false), hSt, pSt, ((2 * sVal + 1, 0, sVal, 1, 0), (0, 0, 0, 1, 1)))
  else if stg = 2 then
    if 0 < vTmp then
      ((2, false), hSt, pSt, ((vTmp - 1, 0, s, 3 * P3, 0), (0, 0, 0, 1, 1)))
    else
      let n := hcHdrN hSt
      let tVal := At * (n + 1) ^ Dt
      ((3, false), hSt, pSt, ((4 * tVal + 3, 1, s, P3, 0), (0, 0, 0, 1, 1)))
  else if stg = 3 then
    if 1 < vTmp then
      ((3, false), hSt, pSt, ((vTmp / 2, cnt + 1, s, P3, 0), (0, 0, 0, 1, 1)))
    else
      let Rval := 6 * cnt
      let ℓ := Rval + 2
      let isEval := hcHdrIsEval hSt
      let m := hcHdrM hSt
      let Δ := hcHdrDelta hSt
      let mEff := if isEval then m else m + 1
      let ok1 := decide (mEff ≤ ℓ) && (if isEval then decide (ℓ ≤ m * Δ) else true)
      if ok1 then
        let n := hcHdrN hSt
        let Sval := surfCardOfP3 mStack mState k n s P3
        let Nval := balancedGateCount Sval Rval
        let stID := initSurfaceCode mStack mState k n s q0Code
        ((4, false), hSt, pSt, ((Nval, 1, s, P3, Rval), (Sval, Nval, stID, 1, 1)))
      else ((6, false), hSt, pSt, ((0, 1, 0, 1, 0), (0, 0, 0, 1, 1)))
  else if stg = 4 then
    if 1 < vTmp then
      ((4, false), hSt, pSt, ((vTmp / 2, cnt + 1, s, P3, R), (S, N, startID, 1, 1)))
    else
      let rVal := (N + 1) ^ 5
      ((5, false), hSt, primeSearchStart N rVal, ((0, 0, s, P3, R), (S, N, startID, cnt, rVal)))
  else if stg = 5 then
    if primeSearchDone pSt then
      ((6, true), hSt, pSt, ((0, 0, s, P3, R), (S, N, startID, bitsN, r)))
    else
      ((5, false), hSt, primeSearchNext (pSt, none),
        ((0, 0, s, P3, R), (S, N, startID, bitsN, r)))
  else ((stg, ok), hSt, pSt, ((vTmp, cnt, s, P3, R), (S, N, startID, bitsN, r)))

theorem circuitInitNext_eq (k mStack mState q0Code cSpace At Dt cHash cCap : ℕ)
    (ΔFn : ℕ → ℕ) (p : CircuitInitState × Option Bool) :
    circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn p =
      (let ((stg, ok), hSt, pSt, ((vTmp, cnt, s, P3, R), (S, N, startID, bitsN, r))) := p.1
      if stg = 0 then
        if hcHdrDone hSt then
          let inLen := hcHdrInputLen hSt
          let inLog := hcHdrLogLen hSt
          let n := hcHdrN hSt
          let Δ := hcHdrDelta hSt
          let b := hcHdrB hSt
          let m := hcHdrM hSt
          let hlen := hcHdrHlen hSt
          let ok0 := hcHdrOk hSt && decide (n ≤ inLen) && decide (1 ≤ Δ) &&
            decide (Δ ≤ ΔFn n) && decide (1 ≤ b) && decide (b ≤ cHash * inLog) &&
            decide (hlen + n + m * b ≤ inLen)
          if ok0 then
            ((1, false), hSt, pSt, ((n, 1, 0, 1, 0), (0, 0, 0, 1, 1)))
          else ((6, false), hSt, pSt, ((0, 1, 0, 1, 0), (0, 0, 0, 1, 1)))
        else
          ((0, false), hcHdrNext cCap (hSt, p.2), pSt,
            ((vTmp, cnt, s, P3, R), (S, N, startID, bitsN, r)))
      else if stg = 1 then
        if 1 < vTmp then
          ((1, false), hSt, pSt, ((vTmp / 2, cnt + 1, 0, 1, 0), (0, 0, 0, 1, 1)))
        else
          let sVal := cSpace * cnt
          ((2, false), hSt, pSt, ((2 * sVal + 1, 0, sVal, 1, 0), (0, 0, 0, 1, 1)))
      else if stg = 2 then
        if 0 < vTmp then
          ((2, false), hSt, pSt, ((vTmp - 1, 0, s, 3 * P3, 0), (0, 0, 0, 1, 1)))
        else
          let n := hcHdrN hSt
          let tVal := At * (n + 1) ^ Dt
          ((3, false), hSt, pSt, ((4 * tVal + 3, 1, s, P3, 0), (0, 0, 0, 1, 1)))
      else if stg = 3 then
        if 1 < vTmp then
          ((3, false), hSt, pSt, ((vTmp / 2, cnt + 1, s, P3, 0), (0, 0, 0, 1, 1)))
        else
          let Rval := 6 * cnt
          let ℓ := Rval + 2
          let isEval := hcHdrIsEval hSt
          let m := hcHdrM hSt
          let Δ := hcHdrDelta hSt
          let mEff := if isEval then m else m + 1
          let ok1 := decide (mEff ≤ ℓ) && (if isEval then decide (ℓ ≤ m * Δ) else true)
          if ok1 then
            let n := hcHdrN hSt
            let Sval := surfCardOfP3 mStack mState k n s P3
            let Nval := balancedGateCount Sval Rval
            let stID := initSurfaceCode mStack mState k n s q0Code
            ((4, false), hSt, pSt, ((Nval, 1, s, P3, Rval), (Sval, Nval, stID, 1, 1)))
          else ((6, false), hSt, pSt, ((0, 1, 0, 1, 0), (0, 0, 0, 1, 1)))
      else if stg = 4 then
        if 1 < vTmp then
          ((4, false), hSt, pSt, ((vTmp / 2, cnt + 1, s, P3, R), (S, N, startID, 1, 1)))
        else
          let rVal := (N + 1) ^ 5
          ((5, false), hSt, primeSearchStart N rVal,
            ((0, 0, s, P3, R), (S, N, startID, cnt, rVal)))
      else if stg = 5 then
        if primeSearchDone pSt then
          ((6, true), hSt, pSt, ((0, 0, s, P3, R), (S, N, startID, bitsN, r)))
        else
          ((5, false), hSt, primeSearchNext (pSt, none),
            ((0, 0, s, P3, R), (S, N, startID, bitsN, r)))
      else ((stg, ok), hSt, pSt, ((vTmp, cnt, s, P3, R), (S, N, startID, bitsN, r)))) := rfl

/-- Decoded `CDCParams CircuitEnv` produced by `CircuitInitState`. -/
@[expose] def circuitInitParams (st : CircuitInitState) : CDCParams CircuitEnv :=
  let (_, hSt, pSt, ((_, _, s, P3, R), (S, N, startID, bitsN, r))) := st
  let isEval := hcHdrIsEval hSt
  let m := hcHdrM hSt
  let Δ := hcHdrDelta hSt
  let mEff := if isEval then m else m + 1
  let blk := min (R + 2) (mEff * Δ)
  let targetLayer := 2 * blk
  let evalMode := if isEval then 2 else 0
  let targetGate := if isEval then N - 1 else 0
  ((N, bitsN, targetLayer, evalMode, targetGate, 0),
    ((hcHdrHlen hSt, hcHdrN hSt, Δ, hcHdrB hSt, m),
      (hcHdrCand hSt, s, P3, R, S, N),
      (startID, primeSearchAns pSt, r, isEval)))

theorem circuitInitParams_eq (st : CircuitInitState) :
    circuitInitParams st =
      (let (_, hSt, pSt, ((_, _, s, P3, R), (S, N, startID, bitsN, r))) := st
      let isEval := hcHdrIsEval hSt
      let m := hcHdrM hSt
      let Δ := hcHdrDelta hSt
      let mEff := if isEval then m else m + 1
      let blk := min (R + 2) (mEff * Δ)
      let targetLayer := 2 * blk
      let evalMode := if isEval then 2 else 0
      let targetGate := if isEval then N - 1 else 0
      ((N, bitsN, targetLayer, evalMode, targetGate, 0),
        ((hcHdrHlen hSt, hcHdrN hSt, Δ, hcHdrB hSt, m),
          (hcHdrCand hSt, s, P3, R, S, N),
          (startID, primeSearchAns pSt, r, isEval)))) := rfl

/-- 0-step gate-decoder state `(layer, tag, c1, c2)`. -/
abbrev CircuitGateState := ℕ × ℕ × ℕ × ℕ

/-- Canonical binary encoding of `CircuitGateState`. -/
@[expose] def encCircuitGateState : CircuitGateState ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat encNat))

theorem encCircuitGateState_apply (x : CircuitGateState) :
    encCircuitGateState x =
      encPair encNat (encPair encNat (encPair encNat encNat)) x := rfl

/-- 0-step gate decoder invoking `balancedGateInfo`. -/
@[expose] def circuitGateStart (p : CircuitEnv × ℕ) : CircuitGateState :=
  let ((_, (_, _, _, R, S, _), (startID, _, _, _)), g) := p
  balancedGateInfo S R startID g

theorem circuitGateStart_eq (p : CircuitEnv × ℕ) :
    circuitGateStart p =
      (let ((_, (_, _, _, R, S, _), (startID, _, _, _)), g) := p
      balancedGateInfo S R startID g) := rfl

/-- State `((stg, ans, g, c), env, (pCodeU, pCodeY, inSymU), pSt)` of the `A_sac` OR-child
subroutine (`stg = 7` is terminal). -/
abbrev CircuitOrState :=
  (ℕ × Bool × ℕ × ℕ) × CircuitEnv × (ℕ × ℕ × Option Bool) × Pow3VecState

/-- Canonical binary encoding of `CircuitOrState`. -/
@[expose] def encCircuitOrState : CircuitOrState ↪ List Bool :=
  encPair (encPair encNat (encPair encBool (encPair encNat encNat)))
    (encPair encCircuitEnv
      (encPair (encPair encNat (encPair encNat (encOption encBool))) encPow3VecState))

theorem encCircuitOrState_apply (x : CircuitOrState) :
    encCircuitOrState x =
      encPair (encPair encNat (encPair encBool (encPair encNat encNat)))
        (encPair encCircuitEnv
          (encPair (encPair encNat (encPair encNat (encOption encBool)))
            encPow3VecState)) x := rfl

/-- Default idle `CircuitOrState`. -/
@[expose] def circuitOrDefault : CircuitOrState :=
  ((7, false, 0, 0), circuitDefaultEnv, (0, 0, none), pow3VecStart 1 1 0)

/-- Start state for OR-child query `(g, c)` of `A_sac`. -/
@[expose] def circuitOrStart (k mStack mState : ℕ) (p : CircuitEnv × ℕ × ℕ) : CircuitOrState :=
  let (env, g, c) := p
  let ((_, n, _, _, _), (_, s, P3, R, S, N), _) := env
  let cl := balancedOrClassify S R g c
  if cl = 0 then ((7, false, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0)
  else if cl = 1 then ((7, true, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0)
  else if cl = 4 then
    ((7, acceptSurfaceBool mStack mState (c - (N - 1 - S)), 0, 0), env, (0, 0, none),
      pow3VecStart 1 1 0)
  else if cl = 2 then
    let u := (g - 2) / S
    ((1, false, g, c), env, (0, 0, none),
      pow3VecStart (2 * s + 1) P3 (surfWp mStack mState k n s u))
  else if cl = 3 then
    let u := ((g - (2 + (R + 1) * (S * S))) / (S * S)) / S
    ((3, false, g, c), env, (0, 0, none),
      pow3VecStart (2 * s + 1) P3 (surfWp mStack mState k n s u))
  else ((7, false, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0)

theorem circuitOrStart_eq (k mStack mState : ℕ) (p : CircuitEnv × ℕ × ℕ) :
    circuitOrStart k mStack mState p =
      (let (env, g, c) := p
      let ((_, n, _, _, _), (_, s, P3, R, S, N), _) := env
      let cl := balancedOrClassify S R g c
      if cl = 0 then ((7, false, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0)
      else if cl = 1 then ((7, true, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0)
      else if cl = 4 then
        ((7, acceptSurfaceBool mStack mState (c - (N - 1 - S)), 0, 0), env, (0, 0, none),
          pow3VecStart 1 1 0)
      else if cl = 2 then
        let u := (g - 2) / S
        ((1, false, g, c), env, (0, 0, none),
          pow3VecStart (2 * s + 1) P3 (surfWp mStack mState k n s u))
      else if cl = 3 then
        let u := ((g - (2 + (R + 1) * (S * S))) / (S * S)) / S
        ((3, false, g, c), env, (0, 0, none),
          pow3VecStart (2 * s + 1) P3 (surfWp mStack mState k n s u))
      else ((7, false, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0)) := rfl

/-- Termination predicate of `CircuitOrState`. -/
@[expose] def circuitOrDone (s : CircuitOrState) : Bool := decide (s.1.1 = 7)

/-- Output answer of `CircuitOrState`. -/
@[expose] def circuitOrAns (s : CircuitOrState) : Bool := s.1.2.1

theorem circuitOrAns_eq (s : CircuitOrState) : circuitOrAns s = s.1.2.1 := rfl

/-- Action of `CircuitOrState`. -/
@[expose] def circuitOrAct (mStack mState : ℕ) (st : CircuitOrState) : StackAct :=
  let ((stg, _, g, _), ((hlen, n, _, _, _), (_, _, _, R, S, _), _), _, _) := st
  if stg = 2 then
    let u := (g - 2) / S
    let ipU := surfIP mStack mState n u
    if 0 < ipU ∧ ipU ≤ n then .readInput (hlen + (ipU - 1)) else .nop
  else if stg = 5 then
    let u := ((g - (2 + (R + 1) * (S * S))) / (S * S)) / S
    let ipU := surfIP mStack mState n u
    if 0 < ipU ∧ ipU ≤ n then .readInput (hlen + (ipU - 1)) else .nop
  else if stg = 6 then
    let y := ((g - (2 + (R + 1) * (S * S))) % (S * S)) % S
    let ipY := surfIP mStack mState n y
    if 0 < ipY ∧ ipY ≤ n then .readInput (hlen + (ipY - 1)) else .nop
  else .nop

theorem circuitOrAct_eq (mStack mState : ℕ) (st : CircuitOrState) :
    circuitOrAct mStack mState st =
      (let ((stg, _, g, _), ((hlen, n, _, _, _), (_, _, _, R, S, _), _), _, _) := st
      if stg = 2 then
        let u := (g - 2) / S
        let ipU := surfIP mStack mState n u
        if 0 < ipU ∧ ipU ≤ n then .readInput (hlen + (ipU - 1)) else .nop
      else if stg = 5 then
        let u := ((g - (2 + (R + 1) * (S * S))) / (S * S)) / S
        let ipU := surfIP mStack mState n u
        if 0 < ipU ∧ ipU ≤ n then .readInput (hlen + (ipU - 1)) else .nop
      else if stg = 6 then
        let y := ((g - (2 + (R + 1) * (S * S))) % (S * S)) % S
        let ipY := surfIP mStack mState n y
        if 0 < ipY ∧ ipY ≤ n then .readInput (hlen + (ipY - 1)) else .nop
      else .nop) := rfl

/-- Transition of `CircuitOrState`. -/
@[expose] noncomputable def circuitOrNext {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (p : CircuitOrState × Option Bool) : CircuitOrState :=
  let (((stg, ans, g, c), env, (pCodeU, pCodeY, inSymU), pSt), rep) := p
  let ((_, n, _, _, _), (_, s, P3, R, S, _), _) := env
  if stg = 1 then
    if pow3VecDone k pSt then
      ((2, false, g, c), env, (pow3VecAns pSt, pCodeY, inSymU), pSt)
    else ((1, false, g, c), env, (pCodeU, pCodeY, inSymU), pow3VecNext k pSt)
  else if stg = 2 then
    let u := (g - 2) / S
    let v := (g - 2) % S
    let ipU := surfIP mStack mState n u
    let symU := if 0 < ipU ∧ ipU ≤ n then rep else none
    let ok := stayStepBool M eStack eState n s P3 u v pCodeU symU
    ((7, ok, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0)
  else if stg = 3 then
    if pow3VecDone k pSt then
      let y := ((g - (2 + (R + 1) * (S * S))) % (S * S)) % S
      ((4, false, g, c), env, (pow3VecAns pSt, pCodeY, inSymU),
        pow3VecStart (2 * s + 1) P3 (surfWp mStack mState k n s y))
    else ((3, false, g, c), env, (pCodeU, pCodeY, inSymU), pow3VecNext k pSt)
  else if stg = 4 then
    if pow3VecDone k pSt then
      ((5, false, g, c), env, (pCodeU, pow3VecAns pSt, inSymU), pSt)
    else ((4, false, g, c), env, (pCodeU, pCodeY, inSymU), pow3VecNext k pSt)
  else if stg = 5 then
    let u := ((g - (2 + (R + 1) * (S * S))) / (S * S)) / S
    let ipU := surfIP mStack mState n u
    let symU := if 0 < ipU ∧ ipU ≤ n then rep else none
    ((6, false, g, c), env, (pCodeU, pCodeY, symU), pSt)
  else if stg = 6 then
    let d := g - (2 + (R + 1) * (S * S))
    let uv := d / (S * S)
    let xy := d % (S * S)
    let y := xy % S
    let ipY := surfIP mStack mState n y
    let symY := if 0 < ipY ∧ ipY ≤ n then rep else none
    let ok := pushPopStepBool M eStack eState n s P3 (uv / S) (uv % S) (xy / S) y
      pCodeU pCodeY inSymU symY
    ((7, ok, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0)
  else ((stg, ans, g, c), env, (pCodeU, pCodeY, inSymU), pSt)

theorem circuitOrNext_eq {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (p : CircuitOrState × Option Bool) :
    circuitOrNext M eStack eState p =
      (let (((stg, ans, g, c), env, (pCodeU, pCodeY, inSymU), pSt), rep) := p
      let ((_, n, _, _, _), (_, s, P3, R, S, _), _) := env
      if stg = 1 then
        if pow3VecDone k pSt then
          ((2, false, g, c), env, (pow3VecAns pSt, pCodeY, inSymU), pSt)
        else ((1, false, g, c), env, (pCodeU, pCodeY, inSymU), pow3VecNext k pSt)
      else if stg = 2 then
        let u := (g - 2) / S
        let v := (g - 2) % S
        let ipU := surfIP mStack mState n u
        let symU := if 0 < ipU ∧ ipU ≤ n then rep else none
        let ok := stayStepBool M eStack eState n s P3 u v pCodeU symU
        ((7, ok, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0)
      else if stg = 3 then
        if pow3VecDone k pSt then
          let y := ((g - (2 + (R + 1) * (S * S))) % (S * S)) % S
          ((4, false, g, c), env, (pow3VecAns pSt, pCodeY, inSymU),
            pow3VecStart (2 * s + 1) P3 (surfWp mStack mState k n s y))
        else ((3, false, g, c), env, (pCodeU, pCodeY, inSymU), pow3VecNext k pSt)
      else if stg = 4 then
        if pow3VecDone k pSt then
          ((5, false, g, c), env, (pCodeU, pow3VecAns pSt, inSymU), pSt)
        else ((4, false, g, c), env, (pCodeU, pCodeY, inSymU), pow3VecNext k pSt)
      else if stg = 5 then
        let u := ((g - (2 + (R + 1) * (S * S))) / (S * S)) / S
        let ipU := surfIP mStack mState n u
        let symU := if 0 < ipU ∧ ipU ≤ n then rep else none
        ((6, false, g, c), env, (pCodeU, pCodeY, symU), pSt)
      else if stg = 6 then
        let d := g - (2 + (R + 1) * (S * S))
        let uv := d / (S * S)
        let xy := d % (S * S)
        let y := xy % S
        let ipY := surfIP mStack mState n y
        let symY := if 0 < ipY ∧ ipY ≤ n then rep else none
        let ok := pushPopStepBool M eStack eState n s P3 (uv / S) (uv % S) (xy / S) y
          pCodeU pCodeY inSymU symY
        ((7, ok, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0)
      else ((stg, ans, g, c), env, (pCodeU, pCodeY, inSymU), pSt)) := rfl

/-- State `((stg, remPow, acc, g), env, wSt)` of the `A_sac` streaming hash-and-shift weight
evaluator (`stg = 3` is terminal). -/
abbrev CircuitWeightState := (ℕ × ℕ × ℕ × ℕ) × CircuitEnv × WordReadState

/-- Canonical binary encoding of `CircuitWeightState`. -/
@[expose] def encCircuitWeightState : CircuitWeightState ↪ List Bool :=
  encPair (encPair encNat (encPair encNat (encPair encNat encNat)))
    (encPair encCircuitEnv encWordReadState)

theorem encCircuitWeightState_apply (x : CircuitWeightState) :
    encCircuitWeightState x =
      encPair (encPair encNat (encPair encNat (encPair encNat encNat)))
        (encPair encCircuitEnv encWordReadState) x := rfl

/-- Default idle `CircuitWeightState`. -/
@[expose] def circuitWeightDefault : CircuitWeightState :=
  ((3, 0, 0, 0), circuitDefaultEnv, wordReadDefault)

/-- Start state for weight query `g` of `A_sac`. -/
@[expose] def circuitWeightStart (p : CircuitEnv × ℕ) : CircuitWeightState :=
  let (env, g) := p
  let ((hlen, n, Δ, b, m), (cand, _, _, R, S, _), (startID, pr, r, isEval)) := env
  let (gl, gt, _, _) := balancedGateInfo S R startID g
  let mEff := if isEval then m else m + 1
  let lv := gl / 2
  if (gt = 2 ∨ gt = 3) ∧ 0 < Δ ∧ lv < mEff * Δ then
    let i1 := lv / Δ
    let i0 := lv % Δ
    if i1 < m then
      ((1, i0, 0, g), env, wordReadStart (hlen + n + i1 * b) b)
    else
      ((2, i0, cwHashWithPrime pr r cand g, g), env, wordReadDefault)
  else ((3, 0, 0, g), env, wordReadDefault)

theorem circuitWeightStart_eq (p : CircuitEnv × ℕ) :
    circuitWeightStart p =
      (let (env, g) := p
      let ((hlen, n, Δ, b, m), (cand, _, _, R, S, _), (startID, pr, r, isEval)) := env
      let (gl, gt, _, _) := balancedGateInfo S R startID g
      let mEff := if isEval then m else m + 1
      let lv := gl / 2
      if (gt = 2 ∨ gt = 3) ∧ 0 < Δ ∧ lv < mEff * Δ then
        let i1 := lv / Δ
        let i0 := lv % Δ
        if i1 < m then
          ((1, i0, 0, g), env, wordReadStart (hlen + n + i1 * b) b)
        else
          ((2, i0, cwHashWithPrime pr r cand g, g), env, wordReadDefault)
      else ((3, 0, 0, g), env, wordReadDefault)) := rfl

/-- Termination predicate of `CircuitWeightState`. -/
@[expose] def circuitWeightDone (s : CircuitWeightState) : Bool := decide (s.1.1 = 3)

/-- Output weight of `CircuitWeightState`. -/
@[expose] def circuitWeightAns (s : CircuitWeightState) : ℕ := s.1.2.2.1

/-- Action of `CircuitWeightState`. -/
@[expose] def circuitWeightAct (s : CircuitWeightState) : StackAct :=
  if s.1.1 = 1 then wordReadAct s.2.2 else .nop

theorem circuitWeightAct_eq (s : CircuitWeightState) :
    circuitWeightAct s = if s.1.1 = 1 then wordReadAct s.2.2 else .nop := rfl

/-- Transition of `CircuitWeightState`. -/
@[expose] def circuitWeightNext (p : CircuitWeightState × Option Bool) : CircuitWeightState :=
  let (((stg, remPow, acc, g), env, wSt), rep) := p
  let (_, _, (_, pr, r, _)) := env
  if stg = 1 then
    if wordReadDone wSt then
      let hVal := cwHashWithPrime pr r (wordReadAns wSt) g
      ((2, remPow, hVal, g), env, wordReadDefault)
    else ((1, remPow, acc, g), env, wordReadNext (wSt, rep))
  else if stg = 2 then
    if 0 < remPow then
      ((2, remPow - 1, acc * (8 * r + 1), g), env, wordReadDefault)
    else ((3, 0, acc, g), env, wordReadDefault)
  else p.1

theorem circuitWeightNext_eq (p : CircuitWeightState × Option Bool) :
    circuitWeightNext p =
      (let (((stg, remPow, acc, g), env, wSt), rep) := p
      let (_, _, (_, pr, r, _)) := env
      if stg = 1 then
        if wordReadDone wSt then
          let hVal := cwHashWithPrime pr r (wordReadAns wSt) g
          ((2, remPow, hVal, g), env, wordReadDefault)
        else ((1, remPow, acc, g), env, wordReadNext (wSt, rep))
      else if stg = 2 then
        if 0 < remPow then
          ((2, remPow - 1, acc * (8 * r + 1), g), env, wordReadDefault)
        else ((3, 0, acc, g), env, wordReadDefault)
      else p.1) := rfl

/-- Complete `CircuitDCBackend` for the `A_sac` unambiguous auxiliary pushdown oracle. -/
@[expose] noncomputable def circuitBackend {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (cSpace At Dt cHash cCap : ℕ) (ΔFn : ℕ → ℕ) :
    CircuitDCBackend CircuitEnv CircuitInitState CircuitGateState CircuitOrState
      CircuitWeightState where
  defaultEnv := circuitDefaultEnv
  initState := circuitInitStart
  defaultGate := (0, 0, 0, 0)
  defaultOr := circuitOrDefault
  defaultWeight := circuitWeightDefault
  initDone := circuitInitDone
  initOk := circuitInitOk
  initParams := circuitInitParams
  actInit := circuitInitAct
  nextInit := circuitInitNext k mStack mState (eState M.q₀).val cSpace At Dt cHash cCap ΔFn
  startGate := circuitGateStart
  gateDone := fun _ => true
  gateAns := id
  actGate := fun _ => .nop
  nextGate := Prod.fst
  startOr := circuitOrStart k mStack mState
  orDone := circuitOrDone
  orAns := circuitOrAns
  actOr := circuitOrAct mStack mState
  nextOr := circuitOrNext M eStack eState
  startWeight := circuitWeightStart
  weightDone := circuitWeightDone
  weightAns := circuitWeightAns
  actWeight := circuitWeightAct
  nextWeight := circuitWeightNext

end CircuitBackendDefs

/-! ### 2. `PolyTimeLinSpace` Certificates for `circuitBackend` -/

section CircuitBackendPTLS

private theorem hdrInputLen_ptls : PolyTimeLinSpace hcHdrInputLen encHCHdrReadState encNat :=
  (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp
    (PolyTimeLinSpace.fst (encA := encHCHdrCtrl) (encB := encPair encHCHdrAcc encHCHdrVals))

private theorem hdrLogLen_ptls : PolyTimeLinSpace hcHdrLogLen encHCHdrReadState encNat :=
  (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp
    (PolyTimeLinSpace.fst (encA := encHCHdrCtrl) (encB := encPair encHCHdrAcc encHCHdrVals))

private theorem hdrVals_ptls :
    PolyTimeLinSpace (fun s : HCHdrReadState => s.2.2) encHCHdrReadState encHCHdrVals :=
  PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd (encA := encHCHdrCtrl) (encB := encPair encHCHdrAcc encHCHdrVals))

private theorem hdrIsEval_ptls : PolyTimeLinSpace hcHdrIsEval encHCHdrReadState encBool :=
  PolyTimeLinSpace.fst.comp hdrVals_ptls

private theorem hdrN_ptls : PolyTimeLinSpace hcHdrN encHCHdrReadState encNat :=
  (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hdrVals_ptls

private theorem hdrDelta_ptls : PolyTimeLinSpace hcHdrDelta encHCHdrReadState encNat :=
  (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hdrVals_ptls

private theorem hdrB_ptls : PolyTimeLinSpace hcHdrB encHCHdrReadState encNat :=
  (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hdrVals_ptls

private theorem hdrM_ptls : PolyTimeLinSpace hcHdrM encHCHdrReadState encNat :=
  (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp
    hdrVals_ptls

private theorem hdrCand_ptls : PolyTimeLinSpace hcHdrCand encHCHdrReadState encNat :=
  (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))))).comp
    hdrVals_ptls

private theorem hdrHlen_ptls : PolyTimeLinSpace hcHdrHlen encHCHdrReadState encNat :=
  (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))))).comp
    hdrVals_ptls

private theorem balancedGateCount_ptls :
    PolyTimeLinSpace (fun p : ℕ × ℕ => balancedGateCount p.1 p.2)
      (encPair encNat encNat) encNat := by
  have hS : PolyTimeLinSpace (fun p : ℕ × ℕ => p.1) (encPair encNat encNat) encNat :=
    PolyTimeLinSpace.fst
  have hR : PolyTimeLinSpace (fun p : ℕ × ℕ => p.2) (encPair encNat encNat) encNat :=
    PolyTimeLinSpace.snd
  have hS2 := hS.natMul hS
  have hS4 := hS2.natMul hS2
  have hS5 := hS4.natMul hS
  have hS6 := hS4.natMul hS2
  have hN := (((((((((PolyTimeLinSpace.const 1).natAdd (PolyTimeLinSpace.const 1)).natAdd
    (hR.natSucc.natMul hS2)).natAdd (hR.natSucc.natMul hS4)).natAdd
    (hR.natMul hS4)).natAdd (hR.natMul hS6)).natAdd
    (hR.natMul hS5)).natAdd (hR.natMul hS5)).natAdd hS).natAdd (PolyTimeLinSpace.const 1)
  exact hN.of_fun_eq fun _ => rfl

private theorem circuitInitNext_ptls (k mStack mState q0Code cSpace At Dt cHash cCap : ℕ)
    (ΔFn : ℕ → ℕ) (hΔ : PolyTimeLinSpace ΔFn encNat encNat) :
    PolyTimeLinSpace
      (circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
      (encPair encCircuitInitState (encOption encBool)) encCircuitInitState := by
  let encIn := encPair encCircuitInitState (encOption encBool)
  let cN (v : ℕ) : PolyTimeLinSpace (fun _ : CircuitInitState × Option Bool => v) encIn encNat :=
    .const v
  let cB (v : Bool) : PolyTimeLinSpace (fun _ : CircuitInitState × Option Bool => v) encIn
      encBool := .const v
  have hSt : PolyTimeLinSpace (fun p : CircuitInitState × Option Bool => p.1) encIn
      encCircuitInitState := PolyTimeLinSpace.fst
  have hRep : PolyTimeLinSpace (fun p : CircuitInitState × Option Bool => p.2) encIn
      (encOption encBool) := PolyTimeLinSpace.snd
  have hStg := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst).comp hSt
  have hH := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hSt
  have hP := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hSt
  have hAux :=
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hSt
  have hA1 := PolyTimeLinSpace.fst.comp hAux
  have hA2 := PolyTimeLinSpace.snd.comp hAux
  have hVT := PolyTimeLinSpace.fst.comp hA1
  have hCnt := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hA1
  have hs := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hA1
  have hP3 := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hA1
  have hR := (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hA1
  have hS := PolyTimeLinSpace.fst.comp hA2
  have hN := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hA2
  have hStID :=
    (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hA2
  have hBN := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hA2
  have hr := (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hA2
  let mk5 {f1 f2 f3 f4 f5 : CircuitInitState × Option Bool → ℕ}
      (a1 : PolyTimeLinSpace f1 encIn encNat) (a2 : PolyTimeLinSpace f2 encIn encNat)
      (a3 : PolyTimeLinSpace f3 encIn encNat) (a4 : PolyTimeLinSpace f4 encIn encNat)
      (a5 : PolyTimeLinSpace f5 encIn encNat) :=
    a1.prod (a2.prod (a3.prod (a4.prod a5)))
  let hA0 := (mk5 (cN 0) (cN 1) (cN 0) (cN 1) (cN 0)).prod
    (mk5 (cN 0) (cN 0) (cN 0) (cN 1) (cN 1))
  let hFail := ((cN 6).prod (cB false)).prod (hH.prod (hP.prod hA0))
  have hInLen := hdrInputLen_ptls.comp hH
  have hInLog := hdrLogLen_ptls.comp hH
  have hn := hdrN_ptls.comp hH
  have hDlt := hdrDelta_ptls.comp hH
  have hb := hdrB_ptls.comp hH
  have hm := hdrM_ptls.comp hH
  have hHl := hdrHlen_ptls.comp hH
  have hIE := hdrIsEval_ptls.comp hH
  have hOk0 := ((((((hcHdrOk_ptls.comp hH).boolAnd (hn.natLe hInLen)).boolAnd
    ((cN 1).natLe hDlt)).boolAnd (hDlt.natLe (hΔ.comp hn))).boolAnd
    ((cN 1).natLe hb)).boolAnd (hb.natLe ((cN cHash).natMul hInLog))).boolAnd
    (((hHl.natAdd hn).natAdd (hm.natMul hb)).natLe hInLen)
  have hBr0 := (hcHdrDone_ptls.comp hH).ite
    (hOk0.ite
      (((cN 1).prod (cB false)).prod (hH.prod (hP.prod
        ((mk5 hn (cN 1) (cN 0) (cN 1) (cN 0)).prod
          (mk5 (cN 0) (cN 0) (cN 0) (cN 1) (cN 1))))))
      hFail)
    (((cN 0).prod (cB false)).prod ((hcHdrNext_ptls cCap).comp (hH.prod hRep) |>.prod
      (hP.prod hAux)))
  have hsVal := (cN cSpace).natMul hCnt
  have hBr1 := PolyTimeLinSpace.iteDecide ((cN 1).natLt hVT)
    (((cN 1).prod (cB false)).prod (hH.prod (hP.prod
      ((mk5 (hVT.natDiv (cN 2)) hCnt.natSucc (cN 0) (cN 1) (cN 0)).prod
        (mk5 (cN 0) (cN 0) (cN 0) (cN 1) (cN 1))))))
    (((cN 2).prod (cB false)).prod (hH.prod (hP.prod
      ((mk5 (((cN 2).natMul hsVal).natAdd (cN 1)) (cN 0) hsVal (cN 1) (cN 0)).prod
        (mk5 (cN 0) (cN 0) (cN 0) (cN 1) (cN 1))))))
  have htVal := (cN At).natMul (hn.natSucc.natPow Dt)
  have hBr2 := PolyTimeLinSpace.iteDecide ((cN 0).natLt hVT)
    (((cN 2).prod (cB false)).prod (hH.prod (hP.prod
      ((mk5 hVT.natPred (cN 0) hs ((cN 3).natMul hP3) (cN 0)).prod
        (mk5 (cN 0) (cN 0) (cN 0) (cN 1) (cN 1))))))
    (((cN 3).prod (cB false)).prod (hH.prod (hP.prod
      ((mk5 (((cN 4).natMul htVal).natAdd (cN 3)) (cN 1) hs hP3 (cN 0)).prod
        (mk5 (cN 0) (cN 0) (cN 0) (cN 1) (cN 1))))))
  have hRval := (cN 6).natMul hCnt
  have hEll := hRval.natAdd (cN 2)
  have hmEff := hIE.ite hm hm.natSucc
  have hOk1 := (hmEff.natLe hEll).boolAnd (hIE.ite (hEll.natLe (hm.natMul hDlt)) (cB true))
  have hWin := ((cN 2).natMul hs).natAdd (cN 1)
  have hSval := (cN 3).natMul ((cN (mStack + 1)).natMul ((cN (mState + 2)).natMul
    ((hn.natAdd (cN 2)).natMul ((hWin.natPow k).natMul (hP3.natPow k)))))
  have hNval := balancedGateCount_ptls.comp (hSval.prod hRval)
  have hStIDval := (cN 3).natMul ((cN (mStack + 1)).natMul ((cN (q0Code + 2)).natAdd
    ((cN (mState + 2)).natMul ((cN 1).natAdd ((hn.natAdd (cN 2)).natMul
      ((constTupleCode_ptls k).comp (hWin.prod hs)))))))
  have hBr3 := PolyTimeLinSpace.iteDecide ((cN 1).natLt hVT)
    (((cN 3).prod (cB false)).prod (hH.prod (hP.prod
      ((mk5 (hVT.natDiv (cN 2)) hCnt.natSucc hs hP3 (cN 0)).prod
        (mk5 (cN 0) (cN 0) (cN 0) (cN 1) (cN 1))))))
    (hOk1.ite
      (((cN 4).prod (cB false)).prod (hH.prod (hP.prod
        ((mk5 hNval (cN 1) hs hP3 hRval).prod
          (mk5 hSval hNval hStIDval (cN 1) (cN 1))))))
      hFail)
  have hrVal := hN.natSucc.natPow 5
  have hBr4 := PolyTimeLinSpace.iteDecide ((cN 1).natLt hVT)
    (((cN 4).prod (cB false)).prod (hH.prod (hP.prod
      ((mk5 (hVT.natDiv (cN 2)) hCnt.natSucc hs hP3 hR).prod
        (mk5 hS hN hStID (cN 1) (cN 1))))))
    (((cN 5).prod (cB false)).prod (hH.prod ((primeSearchStart_ptls.comp (hN.prod hrVal)).prod
      ((mk5 (cN 0) (cN 0) hs hP3 hR).prod (mk5 hS hN hStID hCnt hrVal)))))
  have hBr5 := (primeSearchDone_ptls.comp hP).ite
    (((cN 6).prod (cB true)).prod (hH.prod (hP.prod
      ((mk5 (cN 0) (cN 0) hs hP3 hR).prod (mk5 hS hN hStID hBN hr)))))
    (((cN 5).prod (cB false)).prod (hH.prod
      ((primeSearchNext_ptls.comp (hP.prod (.const none))).prod
        ((mk5 (cN 0) (cN 0) hs hP3 hR).prod (mk5 hS hN hStID hBN hr)))))
  refine (PolyTimeLinSpace.iteDecide (hStg.eq (cN 0)) hBr0
    (PolyTimeLinSpace.iteDecide (hStg.eq (cN 1)) hBr1
    (PolyTimeLinSpace.iteDecide (hStg.eq (cN 2)) hBr2
    (PolyTimeLinSpace.iteDecide (hStg.eq (cN 3)) hBr3
    (PolyTimeLinSpace.iteDecide (hStg.eq (cN 4)) hBr4
    (PolyTimeLinSpace.iteDecide (hStg.eq (cN 5)) hBr5 hSt)))))).of_fun_eq fun p => ?_
  rcases p with ⟨⟨⟨stg, ok⟩, hSt, pSt, ⟨⟨vTmp, cnt, s, P3, R⟩, ⟨S, N, stID, bN, r⟩⟩⟩, rep⟩
  rfl

private theorem circuitInitParams_ptls :
    PolyTimeLinSpace circuitInitParams encCircuitInitState (encCDCParams encCircuitEnv) := by
  let cN (v : ℕ) : PolyTimeLinSpace (fun _ : CircuitInitState => v) encCircuitInitState encNat :=
    .const v
  have hH := PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd (encA := encPair encNat encBool)
      (encB := encPair encHCHdrReadState (encPair encPrimeSearchState encCircuitInitAux)))
  have hP := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp
    (PolyTimeLinSpace.snd (encA := encPair encNat encBool)
      (encB := encPair encHCHdrReadState (encPair encPrimeSearchState encCircuitInitAux)))
  have hAux := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp
    (PolyTimeLinSpace.snd (encA := encPair encNat encBool)
      (encB := encPair encHCHdrReadState (encPair encPrimeSearchState encCircuitInitAux)))
  have hA1 := PolyTimeLinSpace.fst.comp hAux
  have hA2 := PolyTimeLinSpace.snd.comp hAux
  have hs := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hA1
  have hP3 := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hA1
  have hR := (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hA1
  have hS := PolyTimeLinSpace.fst.comp hA2
  have hN := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hA2
  have hStID :=
    (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hA2
  have hBN := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hA2
  have hr := (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hA2
  have hIE := hdrIsEval_ptls.comp hH
  have hm := hdrM_ptls.comp hH
  have hDlt := hdrDelta_ptls.comp hH
  have hmEff := hIE.ite hm hm.natSucc
  have hEll := hR.natAdd (cN 2)
  have hMd := hmEff.natMul hDlt
  have hBlk : PolyTimeLinSpace (fun st : CircuitInitState =>
      min (st.2.2.2.1.2.2.2.2 + 2)
        ((if hcHdrIsEval st.2.1 then hcHdrM st.2.1 else hcHdrM st.2.1 + 1) * hcHdrDelta st.2.1))
      encCircuitInitState encNat :=
    (PolyTimeLinSpace.iteDecide (hEll.natLe hMd) hEll hMd).of_fun_eq fun _ => by
      simp only [Nat.min_def]
  have hTL := (cN 2).natMul hBlk
  have hEM := hIE.ite (cN 2) (cN 0)
  have hTG := hIE.ite hN.natPred (cN 0)
  have hEnv1 := (hdrHlen_ptls.comp hH).prod ((hdrN_ptls.comp hH).prod
    (hDlt.prod ((hdrB_ptls.comp hH).prod hm)))
  have hEnv2 := (hdrCand_ptls.comp hH).prod (hs.prod (hP3.prod (hR.prod (hS.prod hN))))
  have hEnv3 := hStID.prod ((primeSearchAns_ptls.comp hP).prod (hr.prod hIE))
  exact ((hN.prod (hBN.prod (hTL.prod (hEM.prod (hTG.prod (cN 0)))))).prod
    (hEnv1.prod (hEnv2.prod hEnv3))).of_fun_eq fun _ => rfl

private theorem circuitOrStart_ptls (k mStack mState : ℕ) :
    PolyTimeLinSpace (circuitOrStart k mStack mState)
      (encPair encCircuitEnv (encPair encNat encNat)) encCircuitOrState := by
  let encIn := encPair encCircuitEnv (encPair encNat encNat)
  let cN (v : ℕ) : PolyTimeLinSpace (fun _ : CircuitEnv × ℕ × ℕ => v) encIn encNat := .const v
  let cB (v : Bool) : PolyTimeLinSpace (fun _ : CircuitEnv × ℕ × ℕ => v) encIn encBool := .const v
  have hE : PolyTimeLinSpace (fun p : CircuitEnv × ℕ × ℕ => p.1) encIn encCircuitEnv :=
    PolyTimeLinSpace.fst
  have hg : PolyTimeLinSpace (fun p : CircuitEnv × ℕ × ℕ => p.2.1) encIn encNat :=
    PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd
  have hc : PolyTimeLinSpace (fun p : CircuitEnv × ℕ × ℕ => p.2.2) encIn encNat :=
    PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd
  have hE1 := PolyTimeLinSpace.fst.comp hE
  have hE2 := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE
  have hn := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE1
  have hs := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE2
  have hP3 := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hE2
  have hR := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hE2
  have hS := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hE2
  have hN := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hE2
  have hCl := balancedOrClassify_ptls.comp ((hS.prod hR).prod (hg.prod hc))
  have hWin := ((cN 2).natMul hs).natAdd (cN 1)
  have hWk := hWin.natPow k
  have hS2 := hS.natMul hS
  have ho3 := (cN 2).natAdd (hR.natSucc.natMul hS2)
  have hu2 := (hg.natSub (cN 2)).natDiv hS
  have hu3 := ((hg.natSub ho3).natDiv hS2).natDiv hS
  let sWp {f : CircuitEnv × ℕ × ℕ → ℕ} (hf : PolyTimeLinSpace f encIn encNat) :=
    ((((hf.natDiv (cN 3)).natDiv (cN (mStack + 1))).natDiv (cN (mState + 2))).natDiv
      (hn.natAdd (cN 2))).natMod hWk
  have hAux0 : PolyTimeLinSpace (fun _ : CircuitEnv × ℕ × ℕ => (0, 0, (none : Option Bool)))
      encIn (encPair encNat (encPair encNat (encOption encBool))) :=
    (cN 0).prod ((cN 0).prod (.const none))
  have hP3Zero : PolyTimeLinSpace (fun _ : CircuitEnv × ℕ × ℕ => pow3VecStart 1 1 0)
      encIn encPow3VecState := .const (pow3VecStart 1 1 0)
  have hDoneF := ((cN 7).prod ((cB false).prod ((cN 0).prod (cN 0)))).prod
    (hE.prod (hAux0.prod hP3Zero))
  have hDoneT := ((cN 7).prod ((cB true).prod ((cN 0).prod (cN 0)))).prod
    (hE.prod (hAux0.prod hP3Zero))
  have hAcc := (acceptSurfaceBool_ptls mStack mState).comp (hc.natSub (hN.natPred.natSub hS))
  have hDone4 := ((cN 7).prod (hAcc.prod ((cN 0).prod (cN 0)))).prod
    (hE.prod (hAux0.prod hP3Zero))
  have hBr2 := ((cN 1).prod ((cB false).prod (hg.prod hc))).prod
    (hE.prod (hAux0.prod (pow3VecStart_ptls.comp ((hWin.prod hP3).prod (sWp hu2)))))
  have hBr3 := ((cN 3).prod ((cB false).prod (hg.prod hc))).prod
    (hE.prod (hAux0.prod (pow3VecStart_ptls.comp ((hWin.prod hP3).prod (sWp hu3)))))
  exact (PolyTimeLinSpace.iteDecide (hCl.eq (cN 0)) hDoneF
    (PolyTimeLinSpace.iteDecide (hCl.eq (cN 1)) hDoneT
    (PolyTimeLinSpace.iteDecide (hCl.eq (cN 4)) hDone4
    (PolyTimeLinSpace.iteDecide (hCl.eq (cN 2)) hBr2
    (PolyTimeLinSpace.iteDecide (hCl.eq (cN 3)) hBr3 hDoneF))))).of_fun_eq fun p => by
      rcases p with ⟨⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _⟩⟩, g, c⟩; rfl

private theorem circuitOrAct_ptls (mStack mState : ℕ) :
    PolyTimeLinSpace (circuitOrAct mStack mState) encCircuitOrState encStackAct := by
  let cN (v : ℕ) : PolyTimeLinSpace (fun _ : CircuitOrState => v) encCircuitOrState encNat :=
    .const v
  have hC := PolyTimeLinSpace.fst (encA := encPair encNat (encPair encBool (encPair encNat encNat)))
    (encB := encPair encCircuitEnv
      (encPair (encPair encNat (encPair encNat (encOption encBool))) encPow3VecState))
  have hRest := PolyTimeLinSpace.snd
    (encA := encPair encNat (encPair encBool (encPair encNat encNat)))
    (encB := encPair encCircuitEnv
      (encPair (encPair encNat (encPair encNat (encOption encBool))) encPow3VecState))
  have hStg := PolyTimeLinSpace.fst.comp hC
  have hg := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hC
  have hE := PolyTimeLinSpace.fst.comp hRest
  have hE1 := PolyTimeLinSpace.fst.comp hE
  have hE2 := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE
  have hHl := PolyTimeLinSpace.fst.comp hE1
  have hn := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE1
  have hR := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hE2
  have hS := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hE2
  have hS2 := hS.natMul hS
  have ho3 := (cN 2).natAdd (hR.natSucc.natMul hS2)
  let mkRead {f : CircuitOrState → ℕ} (hf : PolyTimeLinSpace f encCircuitOrState encNat) :=
    let hip := (((hf.natDiv (cN 3)).natDiv (cN (mStack + 1))).natDiv
      (cN (mState + 2))).natMod (hn.natAdd (cN 2))
    (((cN 0).natLt hip).boolAnd (hip.natLe hn)).ite
      (PolyTimeLinSpace.stackAct_readInput (hHl.natAdd hip.natPred))
      (PolyTimeLinSpace.stackAct_const .nop)
  have h2 := mkRead ((hg.natSub (cN 2)).natDiv hS)
  have h5 := mkRead (((hg.natSub ho3).natDiv hS2).natDiv hS)
  have h6 := mkRead (((hg.natSub ho3).natMod hS2).natMod hS)
  exact (PolyTimeLinSpace.iteDecide (hStg.eq (cN 2)) h2
    (PolyTimeLinSpace.iteDecide (hStg.eq (cN 5)) h5
    (PolyTimeLinSpace.iteDecide (hStg.eq (cN 6)) h6
      (PolyTimeLinSpace.stackAct_const .nop)))).of_fun_eq fun st => by
    rcases st with ⟨⟨stg, _, g, _⟩, ⟨⟨hlen, n, _, _, _⟩, ⟨_, _, _, R, S, _⟩, _⟩, _, _⟩
    simp only [circuitOrAct, surfIP_eq]
    by_cases h2' : stg = 2
    · subst h2'; simp only [↓reduceIte, decide_eq_true_eq, Bool.and_eq_true]; rfl
    · simp only [h2', ↓reduceIte]
      by_cases h5' : stg = 5
      · subst h5'; simp only [↓reduceIte, decide_eq_true_eq, Bool.and_eq_true]; rfl
      · simp only [h5', ↓reduceIte]
        by_cases h6' : stg = 6
        · subst h6'; simp only [↓reduceIte, decide_eq_true_eq, Bool.and_eq_true]; rfl
        · simp only [h6', ↓reduceIte]

private theorem circuitOrNext_ptls {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) :
    PolyTimeLinSpace (circuitOrNext M eStack eState)
      (encPair encCircuitOrState (encOption encBool)) encCircuitOrState := by
  let encIn := encPair encCircuitOrState (encOption encBool)
  let cN (v : ℕ) : PolyTimeLinSpace (fun _ : CircuitOrState × Option Bool => v) encIn encNat :=
    .const v
  let cB (v : Bool) : PolyTimeLinSpace (fun _ : CircuitOrState × Option Bool => v) encIn encBool :=
    .const v
  have hS0 : PolyTimeLinSpace (fun p : CircuitOrState × Option Bool => p.1) encIn
      encCircuitOrState := PolyTimeLinSpace.fst
  have hRep : PolyTimeLinSpace (fun p : CircuitOrState × Option Bool => p.2) encIn
      (encOption encBool) := PolyTimeLinSpace.snd
  have hC := PolyTimeLinSpace.fst.comp hS0
  have hRest := PolyTimeLinSpace.snd.comp hS0
  have hStg := PolyTimeLinSpace.fst.comp hC
  have hg := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hC
  have hc := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hC
  have hE := PolyTimeLinSpace.fst.comp hRest
  have hAux := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hRest
  have hpSt := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp hRest
  have hpU := PolyTimeLinSpace.fst.comp hAux
  have hpY := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hAux
  have hInU := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp hAux
  have hE1 := PolyTimeLinSpace.fst.comp hE
  have hE2 := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE
  have hn := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE1
  have hs := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE2
  have hP3 := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hE2
  have hR := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hE2
  have hS := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hE2
  have hWin := ((cN 2).natMul hs).natAdd (cN 1)
  have hWk := hWin.natPow k
  have hS2 := hS.natMul hS
  have ho3 := (cN 2).natAdd (hR.natSucc.natMul hS2)
  have hP3Done : PolyTimeLinSpace (fun a => pow3VecDone k (a.1.2.2.2)) encIn encBool :=
    ((cN k).natLe ((PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
      PolyTimeLinSpace.fst)).comp hpSt)).of_fun_eq fun _ => rfl
  have hP3Ans : PolyTimeLinSpace (fun a => pow3VecAns (a.1.2.2.2)) encIn encNat :=
    ((PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp
      hpSt).of_fun_eq fun _ => rfl
  have hP3Next := (pow3VecNext_ptls k).comp hpSt
  have hAux0 :
      PolyTimeLinSpace (fun _ : CircuitOrState × Option Bool => (0, 0, (none : Option Bool)))
      encIn (encPair encNat (encPair encNat (encOption encBool))) :=
    (cN 0).prod ((cN 0).prod (.const none))
  have hP3Zero : PolyTimeLinSpace (fun _ : CircuitOrState × Option Bool => pow3VecStart 1 1 0)
      encIn encPow3VecState := .const (pow3VecStart 1 1 0)
  let mkSym {f : CircuitOrState × Option Bool → ℕ} (hf : PolyTimeLinSpace f encIn encNat) :=
    let hip := (((hf.natDiv (cN 3)).natDiv (cN (mStack + 1))).natDiv
      (cN (mState + 2))).natMod (hn.natAdd (cN 2))
    (((cN 0).natLt hip).boolAnd (hip.natLe hn)).ite hRep (.const none)
  have hBr1 := hP3Done.ite
    (((cN 2).prod ((cB false).prod (hg.prod hc))).prod
      (hE.prod ((hP3Ans.prod (hpY.prod hInU)).prod hpSt)))
    (((cN 1).prod ((cB false).prod (hg.prod hc))).prod (hE.prod (hAux.prod hP3Next)))
  have hu2 := (hg.natSub (cN 2)).natDiv hS
  have hv2 := (hg.natSub (cN 2)).natMod hS
  have hStay := (stayStepBool_ptls M eStack eState).comp
    ((hn.prod (hs.prod hP3)).prod (hu2.prod (hv2.prod (hpU.prod (mkSym hu2)))))
  have hBr2 := ((cN 7).prod (hStay.prod ((cN 0).prod (cN 0)))).prod
    (hE.prod (hAux0.prod hP3Zero))
  have hd3 := hg.natSub ho3
  have huv3 := hd3.natDiv hS2
  have hxy3 := hd3.natMod hS2
  have hu3 := huv3.natDiv hS
  have hv3 := huv3.natMod hS
  have hx3 := hxy3.natDiv hS
  have hy3 := hxy3.natMod hS
  have hWpY := ((((hy3.natDiv (cN 3)).natDiv (cN (mStack + 1))).natDiv (cN (mState + 2))).natDiv
    (hn.natAdd (cN 2))).natMod hWk
  have hBr3 := hP3Done.ite
    (((cN 4).prod ((cB false).prod (hg.prod hc))).prod
      (hE.prod ((hP3Ans.prod (hpY.prod hInU)).prod
        (pow3VecStart_ptls.comp ((hWin.prod hP3).prod hWpY)))))
    (((cN 3).prod ((cB false).prod (hg.prod hc))).prod (hE.prod (hAux.prod hP3Next)))
  have hBr4 := hP3Done.ite
    (((cN 5).prod ((cB false).prod (hg.prod hc))).prod
      (hE.prod ((hpU.prod (hP3Ans.prod hInU)).prod hpSt)))
    (((cN 4).prod ((cB false).prod (hg.prod hc))).prod (hE.prod (hAux.prod hP3Next)))
  have hBr5 := ((cN 6).prod ((cB false).prod (hg.prod hc))).prod
    (hE.prod ((hpU.prod (hpY.prod (mkSym hu3))).prod hpSt))
  have hPP := (pushPopStepBool_ptls M eStack eState).comp
    ((hn.prod (hs.prod hP3)).prod
      ((hu3.prod (hv3.prod (hx3.prod hy3))).prod
        (hpU.prod (hpY.prod (hInU.prod (mkSym hy3))))))
  have hBr6 := ((cN 7).prod (hPP.prod ((cN 0).prod (cN 0)))).prod
    (hE.prod (hAux0.prod hP3Zero))
  refine (PolyTimeLinSpace.iteDecide (hStg.eq (cN 1)) hBr1
    (PolyTimeLinSpace.iteDecide (hStg.eq (cN 2)) hBr2
    (PolyTimeLinSpace.iteDecide (hStg.eq (cN 3)) hBr3
    (PolyTimeLinSpace.iteDecide (hStg.eq (cN 4)) hBr4
    (PolyTimeLinSpace.iteDecide (hStg.eq (cN 5)) hBr5
    (PolyTimeLinSpace.iteDecide (hStg.eq (cN 6)) hBr6 hS0)))))).of_fun_eq fun p => ?_
  rcases p with ⟨⟨⟨stg, ans, g, c⟩, ⟨⟨hlen, n, Δ, b, m⟩, ⟨cand, s, P3, R, S, N⟩,
    ⟨stID, pr, r, ie⟩⟩, ⟨pU, pY, iU⟩, pSt⟩, rep⟩
  simp only [circuitOrNext, surfIP_eq, surfWp_eq]
  by_cases h1 : stg = 1
  · subst h1; simp only [↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : stg = 2
    · subst h2; simp only [↓reduceIte, decide_eq_true_eq, Bool.and_eq_true]; rfl
    · simp only [h2, ↓reduceIte]
      by_cases h3 : stg = 3
      · subst h3; simp only [↓reduceIte]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : stg = 4
        · subst h4; simp only [↓reduceIte]
        · simp only [h4, ↓reduceIte]
          by_cases h5 : stg = 5
          · subst h5; simp only [↓reduceIte, decide_eq_true_eq, Bool.and_eq_true]; rfl
          · simp only [h5, ↓reduceIte]
            by_cases h6 : stg = 6
            · subst h6; simp only [↓reduceIte, decide_eq_true_eq, Bool.and_eq_true]; rfl
            · simp only [h6, ↓reduceIte]

private theorem circuitWeightStart_ptls :
    PolyTimeLinSpace circuitWeightStart (encPair encCircuitEnv encNat) encCircuitWeightState := by
  let encIn := encPair encCircuitEnv encNat
  let cN (v : ℕ) : PolyTimeLinSpace (fun _ : CircuitEnv × ℕ => v) encIn encNat := .const v
  have hE : PolyTimeLinSpace (fun p : CircuitEnv × ℕ => p.1) encIn encCircuitEnv :=
    PolyTimeLinSpace.fst
  have hg : PolyTimeLinSpace (fun p : CircuitEnv × ℕ => p.2) encIn encNat := PolyTimeLinSpace.snd
  have hE1 := PolyTimeLinSpace.fst.comp hE
  have hE2 := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE
  have hE3 := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp hE
  have hHl := PolyTimeLinSpace.fst.comp hE1
  have hn := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE1
  have hDlt := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hE1
  have hb := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hE1
  have hm := (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hE1
  have hCand := PolyTimeLinSpace.fst.comp hE2
  have hR := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hE2
  have hS := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hE2
  have hStID := PolyTimeLinSpace.fst.comp hE3
  have hPr := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE3
  have hr := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hE3
  have hIE := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hE3
  have hInfo := balancedGateInfo_ptls.comp ((hS.prod hR).prod (hStID.prod hg))
  have hgl := PolyTimeLinSpace.fst.comp hInfo
  have hgt := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hInfo
  have hmEff := hIE.ite hm hm.natSucc
  have hlv := hgl.natDiv (cN 2)
  have hCond := (((hgt.eq (cN 2)).boolOr (hgt.eq (cN 3))).boolAnd ((cN 0).natLt hDlt)).boolAnd
    (hlv.natLt (hmEff.natMul hDlt))
  have hi1 := hlv.natDiv hDlt
  have hi0 := hlv.natMod hDlt
  have hValC := cwHashWithPrime_ptls.comp ((hPr.prod hr).prod (hCand.prod hg))
  have hWDef : PolyTimeLinSpace (fun _ : CircuitEnv × ℕ => wordReadDefault) encIn
      encWordReadState := .const wordReadDefault
  have hBr1 := ((cN 1).prod (hi0.prod ((cN 0).prod hg))).prod
    (hE.prod (wordReadStart_ptls.comp (((hHl.natAdd hn).natAdd (hi1.natMul hb)).prod hb)))
  have hBr2 := ((cN 2).prod (hi0.prod (hValC.prod hg))).prod (hE.prod hWDef)
  have hBr3 := ((cN 3).prod ((cN 0).prod ((cN 0).prod hg))).prod (hE.prod hWDef)
  exact (hCond.ite (PolyTimeLinSpace.iteDecide (hi1.natLt hm) hBr1 hBr2) hBr3).of_fun_eq fun p => by
    rcases p with ⟨⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _⟩⟩, g⟩
    dsimp only [circuitWeightStart]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

private theorem circuitWeightNext_ptls :
    PolyTimeLinSpace circuitWeightNext
      (encPair encCircuitWeightState (encOption encBool)) encCircuitWeightState := by
  let encIn := encPair encCircuitWeightState (encOption encBool)
  let cN (v : ℕ) : PolyTimeLinSpace (fun _ : CircuitWeightState × Option Bool => v) encIn encNat :=
    .const v
  have hS0 : PolyTimeLinSpace (fun p : CircuitWeightState × Option Bool => p.1) encIn
      encCircuitWeightState := PolyTimeLinSpace.fst
  have hRep : PolyTimeLinSpace (fun p : CircuitWeightState × Option Bool => p.2) encIn
      (encOption encBool) := PolyTimeLinSpace.snd
  have hC := PolyTimeLinSpace.fst.comp hS0
  have hRest := PolyTimeLinSpace.snd.comp hS0
  have hStg := PolyTimeLinSpace.fst.comp hC
  have hRP := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hC
  have hAcc := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hC
  have hg := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hC
  have hE := PolyTimeLinSpace.fst.comp hRest
  have hW := PolyTimeLinSpace.snd.comp hRest
  have hE3 := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp hE
  have hPr := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE3
  have hr := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hE3
  have hWDef : PolyTimeLinSpace (fun _ : CircuitWeightState × Option Bool => wordReadDefault)
      encIn encWordReadState := .const wordReadDefault
  have hValW := cwHashWithPrime_ptls.comp ((hPr.prod hr).prod ((wordReadAns_ptls.comp hW).prod hg))
  have hBr1 := (wordReadDone_ptls.comp hW).ite
    (((cN 2).prod (hRP.prod (hValW.prod hg))).prod (hE.prod hWDef))
    (((cN 1).prod (hRP.prod (hAcc.prod hg))).prod
      (hE.prod (wordReadNext_ptls.comp (hW.prod hRep))))
  have hGam := ((cN 8).natMul hr).natSucc
  have hBr2 := PolyTimeLinSpace.iteDecide ((cN 0).natLt hRP)
    (((cN 2).prod (hRP.natPred.prod ((hAcc.natMul hGam).prod hg))).prod (hE.prod hWDef))
    (((cN 3).prod ((cN 0).prod (hAcc.prod hg))).prod (hE.prod hWDef))
  exact (PolyTimeLinSpace.iteDecide (hStg.eq (cN 1)) hBr1
    (PolyTimeLinSpace.iteDecide (hStg.eq (cN 2)) hBr2 hS0)).of_fun_eq fun p => by
      rcases p with ⟨⟨⟨stg, rp, acc, g⟩, ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, ⟨_, pr, r, _⟩⟩,
        wSt⟩, rep⟩
      rfl

/-- Complete `CircuitDCBackendPTLS` certificate for `circuitBackend`. -/
theorem circuitBackend_ptls {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (cSpace At Dt cHash cCap : ℕ)
    (ΔFn : ℕ → ℕ) (hΔ : PolyTimeLinSpace ΔFn encNat encNat) :
    CircuitDCBackendPTLS
      (circuitBackend M eStack eState cSpace At Dt cHash cCap ΔFn)
      encCircuitEnv encCircuitInitState encCircuitGateState encCircuitOrState
      encCircuitWeightState where
  initDone := ((PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst).eq (.const 6)).of_fun_eq
    fun _ => rfl
  initOk := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.fst).of_fun_eq fun _ => rfl
  initParams := circuitInitParams_ptls
  actInit := (PolyTimeLinSpace.iteDecide
    ((PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst).eq (.const 0))
    (hcHdrAct_ptls.comp (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd))
    (PolyTimeLinSpace.stackAct_const .nop)).of_fun_eq fun _ => rfl
  nextInit := circuitInitNext_ptls k mStack mState (eState M.q₀).val cSpace At Dt cHash cCap ΔFn hΔ
  startGate := by
    let encIn := encPair encCircuitEnv encNat
    have hE : PolyTimeLinSpace (fun p : CircuitEnv × ℕ => p.1) encIn encCircuitEnv :=
      PolyTimeLinSpace.fst
    have hg : PolyTimeLinSpace (fun p : CircuitEnv × ℕ => p.2) encIn encNat := PolyTimeLinSpace.snd
    have hE2 := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE
    have hE3 := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp hE
    have hR := (PolyTimeLinSpace.fst.comp
      (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hE2
    have hS := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
      (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hE2
    have hStID := PolyTimeLinSpace.fst.comp hE3
    exact (balancedGateInfo_ptls.comp ((hS.prod hR).prod (hStID.prod hg))).of_fun_eq fun _ => rfl
  gateDone := .const true
  gateAns := PolyTimeLinSpace.id
  actGate := PolyTimeLinSpace.stackAct_const .nop
  nextGate := PolyTimeLinSpace.fst
  startOr := circuitOrStart_ptls k mStack mState
  orDone := ((PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst).eq (.const 7)).of_fun_eq fun _ => rfl
  orAns := ((PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp PolyTimeLinSpace.fst).of_fun_eq
    fun _ => rfl
  actOr := circuitOrAct_ptls mStack mState
  nextOr := circuitOrNext_ptls M eStack eState
  startWeight := circuitWeightStart_ptls
  weightDone := ((PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst).eq (.const 3)).of_fun_eq
    fun _ => rfl
  weightAns := ((PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp PolyTimeLinSpace.fst).of_fun_eq
    fun _ => rfl
  actWeight := (PolyTimeLinSpace.iteDecide
    ((PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst).eq (.const 1))
    (wordReadAct_ptls.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))
    (PolyTimeLinSpace.stackAct_const .nop)).of_fun_eq fun _ => rfl
  nextWeight := circuitWeightNext_ptls

end CircuitBackendPTLS

end Papers.arxiv_2512_09374
