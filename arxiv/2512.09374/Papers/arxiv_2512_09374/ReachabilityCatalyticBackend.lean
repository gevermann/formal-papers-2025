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

public import Papers.arxiv_2512_09374.ReachabilityDoubleCount
public import Papers.arxiv_2512_09374.StreamingHCHeader
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logspace Backend for the Reachability Unambiguous Oracle `A_reach` (`log2.tex`)

Instantiates `LayeredDCBackend` (`ReachabilityDoubleCountDefs.lean`) on `hashCompQuery` bitstrings
for a fixed `NL` nondeterministic Turing machine `ntm` (with space constant `cSpace`), hash-seed
bit-width factor `cHash`, header cap factor `cCap`, and constructible shift-scale schedule `ΔFn`:

1. **`ReachInitState`**: runs `HCHdrReadState`, validates all parameter bounds (`n ≤ inLen`,
   `1 ≤ Δ ≤ ΔFn n`, `1 ≤ b ≤ cHash * inLogLen`, `hlen + n + m * b ≤ inLen`), computes
   `ℓ = stconLogDepth width`, `depth = 2 ^ ℓ`, `span = 2 ^ min ℓ (mEff * Δ)`, and runs
   `PrimeSearchState` to obtain `p = cwPrime numV r` (`r = (numV + 1) ^ 7`).
2. **`ReachEdgeState`**: evaluates `(paddedLayeredDigraph (STCON.configurationInstance ntm cSpace
   x)).edge l u v` in 1 step via `edgeWithSymbol` and `bad`.
3. **`ReachWeightState`**: evaluates `reachWeight G Δ r hsEff l u` by computing `layerLevel l`,
   streaming the selected `b`-bit hash seed via `WordReadState` (or `cand`), evaluating
   `cwHashWithPrime p r seed (l * width + u)`, and multiplying by `reachGamma r = 8 * r + 1`
   exactly `i₀ < Δ` times.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open Cslib Cslib.Complexity

/-! ### 1. Prime-Parameterized Carter–Wegman Hash & `ReachEnv` -/

section ReachBackendDefs

/-- Carter–Wegman hash evaluated with an already-computed prime `p`, agreeing with
`cwHashBits m r s u` whenever `p = cwPrime m r`. -/
@[expose] def cwHashWithPrime (p r s u : ℕ) : ℕ :=
  let idx := s % ((p - 1) * p)
  (((idx / p + 1) * u + idx % p) % p) % r

theorem cwHashWithPrime_eq_cwHashBits (m r s u : ℕ) :
    cwHashWithPrime (cwPrime m r) r s u = cwHashBits m r s u := rfl

theorem cwHashWithPrime_lt (p : ℕ) {r : ℕ} (hr : 0 < r) (s u : ℕ) :
    cwHashWithPrime p r s u < r :=
  Nat.mod_lt _ hr

theorem cwHashWithPrime_ptls :
    PolyTimeLinSpace (fun x : (ℕ × ℕ) × (ℕ × ℕ) => cwHashWithPrime x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair encNat encNat) (encPair encNat encNat)) encNat := by
  let encIn := encPair (encPair encNat encNat) (encPair encNat encNat)
  have hp : PolyTimeLinSpace (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1) encIn encNat :=
    PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst
  have hr : PolyTimeLinSpace (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.2) encIn encNat :=
    PolyTimeLinSpace.snd.comp PolyTimeLinSpace.fst
  have hs : PolyTimeLinSpace (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1) encIn encNat :=
    PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd
  have hu : PolyTimeLinSpace (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.2) encIn encNat :=
    PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd
  have hM := hp.natPred.natMul hp
  have hIdx := hs.natMod hM
  have hA := (hIdx.natDiv hp).natSucc
  have hB := hIdx.natMod hp
  exact ((((hA.natMul hu).natAdd hB).natMod hp).natMod hr).of_fun_eq fun _ => rfl

/-- Environment carried by `reachBackend`:
`((hlen, n, Δ, b, m), (cand, width, depth, p, r, isEval))`. -/
abbrev ReachEnv := (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × Bool)

/-- Canonical binary encoding of `ReachEnv`. -/
@[expose] def encReachEnv : ReachEnv ↪ List Bool :=
  encPair (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))
    (encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat encBool)))))

theorem encReachEnv_apply (e : ReachEnv) :
    encReachEnv e =
      encPair (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))
        (encPair encNat (encPair encNat (encPair encNat
          (encPair encNat (encPair encNat encBool))))) e := rfl

/-- Auxiliary numeric registers `(vTmp, ℓ, depth, remSp, span, r)` of `ReachInitState`. -/
abbrev ReachInitAux := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Canonical binary encoding of `ReachInitAux`. -/
@[expose] def encReachInitAux : ReachInitAux ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))

/-- State `((stage, ok), hSt, pSt, aux)` of the `A_reach` initializer. -/
abbrev ReachInitState := (ℕ × Bool) × HCHdrReadState × PrimeSearchState × ReachInitAux

/-- Canonical binary encoding of `ReachInitState`. -/
@[expose] def encReachInitState : ReachInitState ↪ List Bool :=
  encPair (encPair encNat encBool)
    (encPair encHCHdrReadState (encPair encPrimeSearchState encReachInitAux))

/-- Initial state of `ReachInitState`. -/
@[expose] def reachInitStart : ReachInitState :=
  ((0, false), hcHdrInit, (2, 2, false), (0, 1, 2, 0, 1, 0))

/-- Termination predicate of `ReachInitState`. -/
@[expose] def reachInitDone (s : ReachInitState) : Bool := decide (s.1.1 = 4)

/-- Validity flag of `ReachInitState`. -/
@[expose] def reachInitOk (s : ReachInitState) : Bool := s.1.2

/-- Action of `ReachInitState`. -/
@[expose] def reachInitAct (s : ReachInitState) : StackAct :=
  if s.1.1 = 0 then hcHdrAct s.2.1 else .nop

/-- Transition of `ReachInitState` for fixed `(k, D, cHash, cCap, ΔFn)`. -/
@[expose] def reachInitNext (k D cHash cCap : ℕ) (ΔFn : ℕ → ℕ)
    (p : ReachInitState × Option Bool) : ReachInitState :=
  let ((stg, ok), hSt, pSt, (vTmp, ℓ, depth, remSp, span, r)) := p.1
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
        let vB := vertexBound (k := k) (radix D n)
        ((1, false), hSt, pSt, (vB, 1, 2, 0, 1, 0))
      else ((4, false), hSt, pSt, (0, 1, 2, 0, 1, 0))
    else ((0, false), hcHdrNext cCap (hSt, p.2), pSt, (vTmp, ℓ, depth, remSp, span, r))
  else if stg = 1 then
    if 1 < vTmp then
      ((1, false), hSt, pSt, (vTmp / 2, ℓ + 1, depth + depth, 0, 1, 0))
    else
      let isEval := hcHdrIsEval hSt
      let m := hcHdrM hSt
      let Δ := hcHdrDelta hSt
      let mEff := if isEval then m else m + 1
      let ok1 := decide (mEff ≤ ℓ) && (if isEval then decide (ℓ ≤ m * Δ) else true)
      if ok1 then
        let blk := min ℓ (mEff * Δ)
        ((2, false), hSt, pSt, (0, ℓ, depth, blk, 1, 0))
      else ((4, false), hSt, pSt, (0, 1, 2, 0, 1, 0))
  else if stg = 2 then
    if 0 < remSp then
      ((2, false), hSt, pSt, (vTmp, ℓ, depth, remSp - 1, span + span, 0))
    else
      let width := vertexBound (k := k) (radix D (hcHdrN hSt)) + 1
      let numV := (depth + 1) * width
      let rVal := (numV + 1) ^ 7
      ((3, false), hSt, primeSearchStart numV rVal, (vTmp, ℓ, depth, 0, span, rVal))
  else if stg = 3 then
    if primeSearchDone pSt then
      ((4, true), hSt, pSt, (vTmp, ℓ, depth, 0, span, r))
    else ((3, false), hSt, primeSearchNext (pSt, none), (vTmp, ℓ, depth, 0, span, r))
  else ((stg, ok), hSt, pSt, (vTmp, ℓ, depth, remSp, span, r))

theorem reachInitNext_stg0_not_done {k D cHash cCap : ℕ} {ΔFn : ℕ → ℕ} {ok : Bool}
    {hSt : HCHdrReadState} {pSt : PrimeSearchState} {aux : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ}
    {rep : Option Bool} (hnd : hcHdrDone hSt = false) :
    reachInitNext k D cHash cCap ΔFn (((0, ok), hSt, pSt, aux), rep) =
      ((0, false), hcHdrNext cCap (hSt, rep), pSt, aux) := by
  simp [reachInitNext, hnd]

/-- Decoded `DCParams ReachEnv` produced by `ReachInitState`. -/
@[expose] noncomputable def reachInitParams {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (D : ℕ) (s : ReachInitState) : DCParams ReachEnv :=
  let (_, hSt, pSt, (_, _, depth, _, span, r)) := s
  let n := hcHdrN hSt
  let B := radix D n
  let vB := vertexBound (k := k) B
  let width := vB + 1
  let isEval := hcHdrIsEval hSt
  let evalMode := if isEval then 1 else 0
  let sV := startID ntm B
  ((width, depth, span, evalMode, 0, sV, depth, vB, 0),
    ((hcHdrHlen hSt, n, hcHdrDelta hSt, hcHdrB hSt, hcHdrM hSt),
      (hcHdrCand hSt, width, depth, primeSearchAns pSt, r, isEval)))

/-- State `((hlen, n, u, v, q), (done, ans))` of the 1-step `A_reach` edge reader. -/
abbrev ReachEdgeState := (ℕ × ℕ × ℕ × ℕ × ℕ) × (Bool × Bool)

/-- Canonical binary encoding of `ReachEdgeState`. -/
@[expose] def encReachEdgeState : ReachEdgeState ↪ List Bool :=
  encPair (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))
    (encPair encBool encBool)

theorem encReachEdgeState_apply (s : ReachEdgeState) :
    encReachEdgeState s =
      encPair (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))
        (encPair encBool encBool) s := rfl

/-- Start state for edge query `(l, u, v)` of `A_reach`. -/
@[expose] noncomputable def reachEdgeStart (k D : ℕ) (p : ReachEnv × ℕ × ℕ × ℕ) :
    ReachEdgeState :=
  let (((hlen, n, _, _, _), _), _, u, v) := p
  ((hlen, n, u, v, queryIndex (k := k) (radix D n) u), (false, false))

/-- Action of `ReachEdgeState`. -/
@[expose] def reachEdgeAct (s : ReachEdgeState) : StackAct :=
  let ((hlen, n, _, _, q), (done, _)) := s
  if done then .nop else if q < n then .readInput (hlen + q) else .nop

/-- Transition of `ReachEdgeState`. -/
@[expose] noncomputable def reachEdgeNext {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (D : ℕ) (p : ReachEdgeState × Option Bool) :
    ReachEdgeState :=
  let (((hlen, n, u, v, q), (done, _)), rep) := p
  if done then p.1
  else
    let B := radix D n
    let vB := vertexBound (k := k) B
    let sym := if q < n then rep else none
    let ans := decide (u = v) ||
      (if u < vB + 1 ∧ v < vB + 1 then
        if v < vB then edgeWithSymbol ntm B n u v sym
        else bad (k := k) (State := State) B n u
      else false)
    ((hlen, n, u, v, q), (true, ans))

/-- State `(ctrl, env, wSt)` of the `A_reach` streaming hash-and-shift weight evaluator, where
`ctrl = (stage, lCur, level, remPow, acc, uIdx)`. -/
abbrev ReachWeightState := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ReachEnv × WordReadState

/-- Canonical binary encoding of `ReachWeightState`. -/
@[expose] def encReachWeightState : ReachWeightState ↪ List Bool :=
  encPair
    (encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))))
    (encPair encReachEnv encWordReadState)

theorem encReachWeightState_apply (s : ReachWeightState) : encReachWeightState s =
    encPair (encPair encNat (encPair encNat (encPair encNat (encPair encNat
      (encPair encNat encNat))))) (encPair encReachEnv encWordReadState) s := rfl

/-- Default idle `ReachEnv`. -/
@[expose] def reachDefaultEnv : ReachEnv := ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0, false))

theorem reachDefaultEnv_eq : reachDefaultEnv = ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0, false)) := rfl

/-- Default idle `ReachWeightState`. -/
@[expose] def reachWeightDefault : ReachWeightState :=
  ((3, 0, 0, 0, 0, 0), reachDefaultEnv, wordReadDefault)

/-- Start state for weight query `(l, u)` of `A_reach`. -/
@[expose] def reachWeightStart (p : ReachEnv × ℕ × ℕ) : ReachWeightState :=
  let (env, l, u) := p
  let ((_, _, Δ, _, _), (_, width, depth, _, _, _)) := env
  if l = 0 ∨ l = depth ∨ Δ = 0 then ((3, 0, 0, 0, 0, 0), env, wordReadDefault)
  else ((0, l, 1, 0, 0, l * width + u), env, wordReadDefault)

/-- Termination predicate of `ReachWeightState`. -/
@[expose] def reachWeightDone (s : ReachWeightState) : Bool := decide (s.1.1 = 3)

/-- Output weight of `ReachWeightState`. -/
@[expose] def reachWeightAns (s : ReachWeightState) : ℕ := s.1.2.2.2.2.1

/-- Action of `ReachWeightState`. -/
@[expose] def reachWeightAct (s : ReachWeightState) : StackAct :=
  if s.1.1 = 1 then wordReadAct s.2.2 else .nop

/-- Transition of `ReachWeightState`. -/
@[expose] def reachWeightNext (p : ReachWeightState × Option Bool) : ReachWeightState :=
  let (((stg, lCur, level, remPow, acc, uIdx), env, wSt), rep) := p
  let ((hlen, n, Δ, b, m), (cand, _, _, pr, r, isEval)) := env
  if stg = 0 then
    if lCur % 2 = 0 ∧ 0 < lCur then
      ((0, lCur / 2, level + 1, 0, 0, uIdx), env, wSt)
    else
      let mEff := if isEval then m else m + 1
      if mEff * Δ < level then ((3, 0, 0, 0, 0, uIdx), env, wordReadDefault)
      else
        let i1 := (level - 1) / Δ
        let i0 := (level - 1) % Δ
        if i1 < m then
          ((1, 0, level, i0, 0, uIdx), env, wordReadStart (hlen + n + i1 * b) b)
        else
          let hVal := cwHashWithPrime pr r cand uIdx
          ((2, 0, level, i0, hVal, uIdx), env, wordReadDefault)
  else if stg = 1 then
    if wordReadDone wSt then
      let hVal := cwHashWithPrime pr r (wordReadAns wSt) uIdx
      ((2, 0, level, remPow, hVal, uIdx), env, wordReadDefault)
    else ((1, lCur, level, remPow, acc, uIdx), env, wordReadNext (wSt, rep))
  else if stg = 2 then
    if 0 < remPow then
      ((2, 0, level, remPow - 1, acc * (8 * r + 1), uIdx), env, wordReadDefault)
    else ((3, 0, level, 0, acc, uIdx), env, wordReadDefault)
  else p.1

/-- Complete `LayeredDCBackend` for the `A_reach` oracle. -/
@[expose] noncomputable def reachBackend {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (D cHash cCap : ℕ) (ΔFn : ℕ → ℕ) :
    LayeredDCBackend ReachEnv ReachInitState ReachEdgeState ReachWeightState where
  defaultEnv := reachDefaultEnv
  initState := reachInitStart
  defaultEdge := ((0, 0, 0, 0, 0), (true, false))
  defaultWeight := reachWeightDefault
  initDone := reachInitDone
  initOk := reachInitOk
  initParams := reachInitParams ntm D
  actInit := reachInitAct
  nextInit := reachInitNext k D cHash cCap ΔFn
  startEdge := reachEdgeStart k D
  edgeDone := fun s => s.2.1
  edgeAns := fun s => s.2.2
  actEdge := reachEdgeAct
  nextEdge := reachEdgeNext ntm D
  startWeight := reachWeightStart
  weightDone := reachWeightDone
  weightAns := reachWeightAns
  actWeight := reachWeightAct
  nextWeight := reachWeightNext

end ReachBackendDefs

/-! ### 2. `PolyTimeLinSpace` Certificates for `reachBackend` -/

section ReachBackendPTLS

private theorem hcHdrInputLen_ptls :
    PolyTimeLinSpace hcHdrInputLen encHCHdrReadState encNat :=
  (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp
    (PolyTimeLinSpace.fst (encA := encHCHdrCtrl) (encB := encPair encHCHdrAcc encHCHdrVals))

private theorem hcHdrLogLen_ptls :
    PolyTimeLinSpace hcHdrLogLen encHCHdrReadState encNat :=
  (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp
    (PolyTimeLinSpace.fst (encA := encHCHdrCtrl) (encB := encPair encHCHdrAcc encHCHdrVals))

private theorem hcHdrVals_ptls :
    PolyTimeLinSpace (fun s : HCHdrReadState => s.2.2) encHCHdrReadState encHCHdrVals :=
  PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd (encA := encHCHdrCtrl) (encB := encPair encHCHdrAcc encHCHdrVals))

private theorem hcHdrIsEval_ptls : PolyTimeLinSpace hcHdrIsEval encHCHdrReadState encBool :=
  PolyTimeLinSpace.fst.comp hcHdrVals_ptls

private theorem hcHdrN_ptls : PolyTimeLinSpace hcHdrN encHCHdrReadState encNat :=
  (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hcHdrVals_ptls

private theorem hcHdrDelta_ptls : PolyTimeLinSpace hcHdrDelta encHCHdrReadState encNat :=
  (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hcHdrVals_ptls

private theorem hcHdrB_ptls : PolyTimeLinSpace hcHdrB encHCHdrReadState encNat :=
  (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp
    hcHdrVals_ptls

private theorem hcHdrM_ptls : PolyTimeLinSpace hcHdrM encHCHdrReadState encNat :=
  (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp
    hcHdrVals_ptls

private theorem hcHdrCand_ptls : PolyTimeLinSpace hcHdrCand encHCHdrReadState encNat :=
  (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))))).comp
    hcHdrVals_ptls

private theorem hcHdrHlen_ptls : PolyTimeLinSpace hcHdrHlen encHCHdrReadState encNat :=
  (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))))).comp
    hcHdrVals_ptls

private theorem reachInitNext_ptls (k D cHash cCap : ℕ) (ΔFn : ℕ → ℕ)
    (hΔ : PolyTimeLinSpace ΔFn encNat encNat) :
    PolyTimeLinSpace (reachInitNext k D cHash cCap ΔFn)
      (encPair encReachInitState (encOption encBool)) encReachInitState := by
  let encIn := encPair encReachInitState (encOption encBool)
  let cN (v : ℕ) : PolyTimeLinSpace (fun _ : ReachInitState × Option Bool => v) encIn encNat :=
    .const v
  let cB (v : Bool) : PolyTimeLinSpace (fun _ : ReachInitState × Option Bool => v) encIn encBool :=
    .const v
  have hS : PolyTimeLinSpace (fun p : ReachInitState × Option Bool => p.1) encIn
      encReachInitState := PolyTimeLinSpace.fst
  have hRep : PolyTimeLinSpace (fun p : ReachInitState × Option Bool => p.2) encIn
      (encOption encBool) := PolyTimeLinSpace.snd
  have hStg := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst).comp hS
  have hH := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hS
  have hP := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hS
  have hAux :=
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hS
  have hVT := PolyTimeLinSpace.fst.comp hAux
  have hL := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hAux
  have hDep := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp
    hAux
  have hRem := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hAux
  have hSp := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hAux
  have hR := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hAux
  have hInLen := hcHdrInputLen_ptls.comp hH
  have hInLog := hcHdrLogLen_ptls.comp hH
  have hN := hcHdrN_ptls.comp hH
  have hDlt := hcHdrDelta_ptls.comp hH
  have hB := hcHdrB_ptls.comp hH
  have hM := hcHdrM_ptls.comp hH
  have hHl := hcHdrHlen_ptls.comp hH
  have hIsEv := hcHdrIsEval_ptls.comp hH
  have hHOk := hcHdrOk_ptls.comp hH
  let mkAux (a b c d e f : ReachInitState × Option Bool → ℕ)
      (ha : PolyTimeLinSpace a encIn encNat) (hb : PolyTimeLinSpace b encIn encNat)
      (hc : PolyTimeLinSpace c encIn encNat) (hd : PolyTimeLinSpace d encIn encNat)
      (he : PolyTimeLinSpace e encIn encNat) (hf : PolyTimeLinSpace f encIn encNat) :=
    ha.prod (hb.prod (hc.prod (hd.prod (he.prod hf))))
  have hFail := ((cN 4).prod (cB false)).prod
    (hH.prod (hP.prod (mkAux _ _ _ _ _ _ (cN 0) (cN 1) (cN 2) (cN 0) (cN 1) (cN 0))))
  have hVB := PolyTimeLinSpace.vertexBound_ptls (k := k) (PolyTimeLinSpace.radix_ptls D hN)
  have hOk0 := (((((hHOk.boolAnd (hN.natLe hInLen)).boolAnd ((cN 1).natLe hDlt)).boolAnd
    (hDlt.natLe (hΔ.comp hN))).boolAnd ((cN 1).natLe hB)).boolAnd
    (hB.natLe ((cN cHash).natMul hInLog))).boolAnd
    (((hHl.natAdd hN).natAdd (hM.natMul hB)).natLe hInLen)
  have hS0Done := hOk0.ite
    (((cN 1).prod (cB false)).prod
      (hH.prod (hP.prod (mkAux _ _ _ _ _ _ hVB (cN 1) (cN 2) (cN 0) (cN 1) (cN 0)))))
    hFail
  have hS0 := (hcHdrDone_ptls.comp hH).ite hS0Done
    (((cN 0).prod (cB false)).prod
      (((hcHdrNext_ptls cCap).comp (hH.prod hRep)).prod (hP.prod hAux)))
  have hMEff := hIsEv.ite hM hM.natSucc
  have hOk1 := (hMEff.natLe hL).boolAnd
    (hIsEv.ite (hL.natLe (hM.natMul hDlt)) (cB true))
  have hBlk := PolyTimeLinSpace.iteDecide (hL.natLe (hMEff.natMul hDlt)) hL (hMEff.natMul hDlt)
  have hS1 := PolyTimeLinSpace.iteDecide ((cN 1).natLt hVT)
    (((cN 1).prod (cB false)).prod
      (hH.prod (hP.prod (mkAux _ _ _ _ _ _ (hVT.natDiv (cN 2)) hL.natSucc
        (hDep.natAdd hDep) (cN 0) (cN 1) (cN 0)))))
    (hOk1.ite
      (((cN 2).prod (cB false)).prod
        (hH.prod (hP.prod (mkAux _ _ _ _ _ _ (cN 0) hL hDep hBlk (cN 1) (cN 0)))))
      hFail)
  have hNumV := hDep.natSucc.natMul hVB.natSucc
  have hRVal := hNumV.natSucc.natPow 7
  have hS2 := PolyTimeLinSpace.iteDecide ((cN 0).natLt hRem)
    (((cN 2).prod (cB false)).prod
      (hH.prod (hP.prod (mkAux _ _ _ _ _ _ hVT hL hDep hRem.natPred
        (hSp.natAdd hSp) (cN 0)))))
    (((cN 3).prod (cB false)).prod
      (hH.prod ((primeSearchStart_ptls.comp (hNumV.prod hRVal)).prod
        (mkAux _ _ _ _ _ _ hVT hL hDep (cN 0) hSp hRVal))))
  have hS3 := (primeSearchDone_ptls.comp hP).ite
    (((cN 4).prod (cB true)).prod
      (hH.prod (hP.prod (mkAux _ _ _ _ _ _ hVT hL hDep (cN 0) hSp hR))))
    (((cN 3).prod (cB false)).prod
      (hH.prod ((primeSearchNext_ptls.comp (hP.prod (.const none))).prod
        (mkAux _ _ _ _ _ _ hVT hL hDep (cN 0) hSp hR))))
  refine (PolyTimeLinSpace.iteDecide (hStg.eq (cN 0)) hS0
    (PolyTimeLinSpace.iteDecide (hStg.eq (cN 1)) hS1
    (PolyTimeLinSpace.iteDecide (hStg.eq (cN 2)) hS2
    (PolyTimeLinSpace.iteDecide (hStg.eq (cN 3)) hS3 hS)))).of_fun_eq fun p => ?_
  rcases p with ⟨⟨⟨stg, ok⟩, hSt, pSt, ⟨vTmp, ℓ, depth, remSp, span, r⟩⟩, rep⟩
  dsimp only [reachInitNext]
  by_cases h0 : stg = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : stg = 1
    · simp only [h1, ↓reduceIte]
      by_cases hvt : 1 < vTmp
      · simp [hvt]
      · simp only [hvt, ↓reduceIte]
        have hmin : (if ℓ ≤ (if hcHdrIsEval hSt = true then hcHdrM hSt else hcHdrM hSt + 1) *
            hcHdrDelta hSt then ℓ else
            (if hcHdrIsEval hSt = true then hcHdrM hSt else hcHdrM hSt + 1) * hcHdrDelta hSt) =
            min ℓ ((if hcHdrIsEval hSt = true then hcHdrM hSt else hcHdrM hSt + 1) *
              hcHdrDelta hSt) := by simp [min_def]
        rw [hmin]
    · simp only [h1, ↓reduceIte]

private theorem reachInitParams_ptls {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (D : ℕ) :
    PolyTimeLinSpace (reachInitParams ntm D) encReachInitState (encDCParams encReachEnv) := by
  let cN (v : ℕ) : PolyTimeLinSpace (fun _ : ReachInitState => v) encReachInitState encNat :=
    .const v
  have hH : PolyTimeLinSpace (fun s : ReachInitState => s.2.1) encReachInitState
      encHCHdrReadState := PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd
  have hP : PolyTimeLinSpace (fun s : ReachInitState => s.2.2.1) encReachInitState
      encPrimeSearchState :=
    PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)
  have hAux : PolyTimeLinSpace (fun s : ReachInitState => s.2.2.2) encReachInitState
      encReachInitAux :=
    PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)
  have hDep := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp
    hAux
  have hSp := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hAux
  have hR := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hAux
  have hN := hcHdrN_ptls.comp hH
  have hB := PolyTimeLinSpace.radix_ptls D hN
  have hVB := PolyTimeLinSpace.vertexBound_ptls (k := k) hB
  have hW := hVB.natSucc
  have hIsEv := hcHdrIsEval_ptls.comp hH
  have hMode := hIsEv.ite (cN 1) (cN 0)
  have hSV := PolyTimeLinSpace.startID_ptls ntm hB
  have hP1 := hW.prod (hDep.prod (hSp.prod (hMode.prod ((cN 0).prod
    (hSV.prod (hDep.prod (hVB.prod (cN 0))))))))
  have hE1 := (hcHdrHlen_ptls.comp hH).prod (hN.prod ((hcHdrDelta_ptls.comp hH).prod
    ((hcHdrB_ptls.comp hH).prod (hcHdrM_ptls.comp hH))))
  have hE2 := (hcHdrCand_ptls.comp hH).prod (hW.prod (hDep.prod
    ((primeSearchAns_ptls.comp hP).prod (hR.prod hIsEv))))
  exact (hP1.prod (hE1.prod hE2)).of_fun_eq fun _ => rfl

theorem reachBackend_ptls {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (D cHash cCap : ℕ) (ΔFn : ℕ → ℕ)
    (hΔ : PolyTimeLinSpace ΔFn encNat encNat) :
    LayeredDCBackendPTLS encReachEnv encReachInitState encReachEdgeState encReachWeightState
      (reachBackend ntm D cHash cCap ΔFn) where
  initDone := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst).eq (.const 4)
  initOk := PolyTimeLinSpace.snd.comp PolyTimeLinSpace.fst
  actInit :=
    PolyTimeLinSpace.iteDecide ((PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst).eq (.const 0))
      (hcHdrAct_ptls.comp (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd))
      (.const StackAct.nop)
  nextInit := reachInitNext_ptls k D cHash cCap ΔFn hΔ
  initParams := reachInitParams_ptls ntm D
  startEdge := by
    let encIn := encPair encReachEnv (encPair encNat (encPair encNat encNat))
    have hE1 := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.fst (encA := encReachEnv)
      (encB := encPair encNat (encPair encNat encNat)))
    have hHl := PolyTimeLinSpace.fst.comp hE1
    have hN := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE1
    have hU := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp
      (PolyTimeLinSpace.snd (encA := encReachEnv) (encB := encPair encNat (encPair encNat encNat)))
    have hV := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp
      (PolyTimeLinSpace.snd (encA := encReachEnv) (encB := encPair encNat (encPair encNat encNat)))
    have hQ := PolyTimeLinSpace.queryIndex_ptls (k := k) (PolyTimeLinSpace.radix_ptls D hN) hU
    exact ((hHl.prod (hN.prod (hU.prod (hV.prod hQ)))).prod
      ((PolyTimeLinSpace.const false).prod (.const false))).of_fun_eq fun _ => rfl
  edgeDone := PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd
  edgeAns := PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd
  actEdge := by
    have hA := PolyTimeLinSpace.fst (encA := encPair encNat (encPair encNat
      (encPair encNat (encPair encNat encNat)))) (encB := encPair encBool encBool)
    have hHl := PolyTimeLinSpace.fst.comp hA
    have hN := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hA
    have hQ := (PolyTimeLinSpace.snd.comp
      (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hA
    have hDone : PolyTimeLinSpace (fun s : ReachEdgeState => s.2.1) encReachEdgeState encBool :=
      PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd
    exact (hDone.ite (.const StackAct.nop)
      (PolyTimeLinSpace.iteDecide (hQ.natLt hN)
        (PolyTimeLinSpace.stackAct_readInput (hHl.natAdd hQ)) (.const StackAct.nop))).of_fun_eq
      fun _ => rfl
  nextEdge := by
    let encIn := encPair encReachEdgeState (encOption encBool)
    have hS : PolyTimeLinSpace (fun p : ReachEdgeState × Option Bool => p.1) encIn
        encReachEdgeState := PolyTimeLinSpace.fst
    have hRep : PolyTimeLinSpace (fun p : ReachEdgeState × Option Bool => p.2) encIn
        (encOption encBool) := PolyTimeLinSpace.snd
    have hA := PolyTimeLinSpace.fst.comp hS
    have hN := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hA
    have hU := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hA
    have hV := (PolyTimeLinSpace.fst.comp
      (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hA
    have hQ := (PolyTimeLinSpace.snd.comp
      (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hA
    have hDone := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hS
    have hB := PolyTimeLinSpace.radix_ptls D hN
    have hVB := PolyTimeLinSpace.vertexBound_ptls (k := k) hB
    have hSym := PolyTimeLinSpace.iteDecide (hQ.natLt hN) hRep (.const none)
    have hEd := PolyTimeLinSpace.edgeWithSymbol_ptls ntm hB hN hU hV hSym
    have hBad := PolyTimeLinSpace.bad_ptls (k := k) (State := State) hB hN hU
    have hIn := (hU.natLt hVB.natSucc).boolAnd (hV.natLt hVB.natSucc)
    have hAns := (hU.eq hV).boolOr (hIn.ite (PolyTimeLinSpace.iteDecide (hV.natLt hVB) hEd hBad)
      (.const false))
    exact (hDone.ite hS (hA.prod ((PolyTimeLinSpace.const true).prod hAns))).of_fun_eq fun p => by
      rcases p with ⟨⟨⟨hlen, n, u, v, q⟩, ⟨done, ans⟩⟩, rep⟩
      cases done
      · simp only [reachBackend, reachEdgeNext, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : u < vertexBound (k := k) (radix D n) + 1 ∧
            v < vertexBound (k := k) (radix D n) + 1 <;> simp [h1]
      · rfl
  startWeight := by
    let encIn := encPair encReachEnv (encPair encNat encNat)
    let cN (v : ℕ) : PolyTimeLinSpace (fun _ : ReachEnv × ℕ × ℕ => v) encIn encNat := .const v
    have hE : PolyTimeLinSpace (fun p : ReachEnv × ℕ × ℕ => p.1) encIn encReachEnv :=
      PolyTimeLinSpace.fst
    have hE1 := PolyTimeLinSpace.fst.comp hE
    have hE2 := PolyTimeLinSpace.snd.comp hE
    have hDlt := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp
      hE1
    have hW := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE2
    have hDep := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp
      hE2
    have hL := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd (encA := encReachEnv)
      (encB := encPair encNat encNat))
    have hU := PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd (encA := encReachEnv)
      (encB := encPair encNat encNat))
    have hZ := ((hL.eq (cN 0)).boolOr (hL.eq hDep)).boolOr (hDlt.eq (cN 0))
    have hCtrl0 := (cN 3).prod ((cN 0).prod ((cN 0).prod ((cN 0).prod ((cN 0).prod (cN 0)))))
    have hCtrl1 := (cN 0).prod (hL.prod ((cN 1).prod ((cN 0).prod ((cN 0).prod
      ((hL.natMul hW).natAdd hU)))))
    exact (hZ.ite (hCtrl0.prod (hE.prod (.const wordReadDefault)))
      (hCtrl1.prod (hE.prod (.const wordReadDefault)))).of_fun_eq fun p => by
        rcases p with ⟨⟨⟨hl, n, Δ, b, m⟩, ⟨cand, w, d, pr, r, ie⟩⟩, l, u⟩
        simp only [reachBackend, reachWeightStart]
        by_cases h : l = 0 ∨ l = d ∨ Δ = 0
        · rcases h with rfl | rfl | rfl <;> simp
        · push Not at h; simp [h.1, h.2.1, h.2.2]
  weightDone := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst).eq (.const 3)
  weightAns := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp
    PolyTimeLinSpace.fst
  actWeight :=
    PolyTimeLinSpace.iteDecide ((PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst).eq (.const 1))
      (wordReadAct_ptls.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))
      (.const StackAct.nop)
  nextWeight := by
    let encIn := encPair encReachWeightState (encOption encBool)
    let cN (v : ℕ) : PolyTimeLinSpace (fun _ : ReachWeightState × Option Bool => v) encIn encNat :=
      .const v
    have hS : PolyTimeLinSpace (fun p : ReachWeightState × Option Bool => p.1) encIn
        encReachWeightState := PolyTimeLinSpace.fst
    have hRep : PolyTimeLinSpace (fun p : ReachWeightState × Option Bool => p.2) encIn
        (encOption encBool) := PolyTimeLinSpace.snd
    have hC := PolyTimeLinSpace.fst.comp hS
    have hE := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hS
    have hW := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp hS
    have hStg := PolyTimeLinSpace.fst.comp hC
    have hLC := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hC
    have hLv := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hC
    have hRP := (PolyTimeLinSpace.fst.comp
      (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hC
    have hAcc := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
      (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hC
    have hUI := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
      (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hC
    have hE1 := PolyTimeLinSpace.fst.comp hE
    have hE2 := PolyTimeLinSpace.snd.comp hE
    have hHl := PolyTimeLinSpace.fst.comp hE1
    have hN := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE1
    have hDlt := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp
      hE1
    have hB := (PolyTimeLinSpace.fst.comp
      (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hE1
    have hM := (PolyTimeLinSpace.snd.comp
      (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hE1
    have hCand := PolyTimeLinSpace.fst.comp hE2
    have hPr := (PolyTimeLinSpace.fst.comp
      (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hE2
    have hR := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
      (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hE2
    have hIsEv := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
      (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hE2
    let mkC (a b c d e f : ReachWeightState × Option Bool → ℕ)
        (ha : PolyTimeLinSpace a encIn encNat) (hb : PolyTimeLinSpace b encIn encNat)
        (hc : PolyTimeLinSpace c encIn encNat) (hd : PolyTimeLinSpace d encIn encNat)
        (he : PolyTimeLinSpace e encIn encNat) (hf : PolyTimeLinSpace f encIn encNat) :=
      ha.prod (hb.prod (hc.prod (hd.prod (he.prod hf))))
    let cW : PolyTimeLinSpace (fun _ : ReachWeightState × Option Bool => wordReadDefault)
        encIn encWordReadState := .const wordReadDefault
    have hEven := ((hLC.natMod (cN 2)).eq (cN 0)).boolAnd ((cN 0).natLt hLC)
    have hMEff := hIsEv.ite hM hM.natSucc
    have hI1 := hLv.natPred.natDiv hDlt
    have hI0 := hLv.natPred.natMod hDlt
    have hHValC := cwHashWithPrime_ptls.comp ((hPr.prod hR).prod (hCand.prod hUI))
    have hS0 := hEven.ite
      ((mkC _ _ _ _ _ _ (cN 0) (hLC.natDiv (cN 2)) hLv.natSucc (cN 0) (cN 0) hUI).prod (hE.prod hW))
      (PolyTimeLinSpace.iteDecide ((hMEff.natMul hDlt).natLt hLv)
        ((mkC _ _ _ _ _ _ (cN 3) (cN 0) (cN 0) (cN 0) (cN 0) hUI).prod (hE.prod cW))
        (PolyTimeLinSpace.iteDecide (hI1.natLt hM)
          ((mkC _ _ _ _ _ _ (cN 1) (cN 0) hLv hI0 (cN 0) hUI).prod
            (hE.prod (wordReadStart_ptls.comp (((hHl.natAdd hN).natAdd (hI1.natMul hB)).prod hB))))
          ((mkC _ _ _ _ _ _ (cN 2) (cN 0) hLv hI0 hHValC hUI).prod (hE.prod cW))))
    have hHValW := cwHashWithPrime_ptls.comp
      ((hPr.prod hR).prod ((wordReadAns_ptls.comp hW).prod hUI))
    have hS1 := (wordReadDone_ptls.comp hW).ite
      ((mkC _ _ _ _ _ _ (cN 2) (cN 0) hLv hRP hHValW hUI).prod (hE.prod cW))
      ((mkC _ _ _ _ _ _ (cN 1) hLC hLv hRP hAcc hUI).prod
        (hE.prod (wordReadNext_ptls.comp (hW.prod hRep))))
    have hGam := ((cN 8).natMul hR).natSucc
    have hS2 := PolyTimeLinSpace.iteDecide ((cN 0).natLt hRP)
      ((mkC _ _ _ _ _ _ (cN 2) (cN 0) hLv hRP.natPred (hAcc.natMul hGam) hUI).prod (hE.prod cW))
      ((mkC _ _ _ _ _ _ (cN 3) (cN 0) hLv (cN 0) hAcc hUI).prod (hE.prod cW))
    refine (PolyTimeLinSpace.iteDecide (hStg.eq (cN 0)) hS0
      (PolyTimeLinSpace.iteDecide (hStg.eq (cN 1)) hS1
      (PolyTimeLinSpace.iteDecide (hStg.eq (cN 2)) hS2 hS))).of_fun_eq fun p => ?_
    rcases p with ⟨⟨⟨stg, lCur, level, remPow, acc, uIdx⟩,
      ⟨⟨hlen, n, Δ, b, m⟩, ⟨cand, w, d, pr, r, ie⟩⟩, wSt⟩, rep⟩
    dsimp only [reachBackend, reachWeightNext]
    by_cases h0 : stg = 0
    · simp only [h0, ↓reduceIte]
      by_cases he : lCur % 2 = 0 ∧ 0 < lCur
      · simp [he]
      · simp only [he, decide_eq_true_eq, Bool.and_eq_true, ↓reduceIte]
    · simp only [h0, ↓reduceIte]

end ReachBackendPTLS

/-! ### 3. Deterministic Subroutine Execution Specs (`Init`, `Edge`, `Weight`) -/

section ReachBackendRuns

theorem length_encReachEnv_le {hlen n Δ b m cand w d pr r B : ℕ} {ie : Bool}
    (h1 : hlen ≤ B) (h2 : n ≤ B) (h3 : Δ ≤ B) (h4 : b ≤ B) (h5 : m ≤ B)
    (h6 : cand ≤ B) (h7 : w ≤ B) (h8 : d ≤ B) (h9 : pr ≤ B) (h10 : r ≤ B) :
    (encReachEnv ((hlen, n, Δ, b, m), (cand, w, d, pr, r, ie))).length ≤
      32 * (Nat.log2 B + 1) + 32 := by
  have hL : ∀ x ≤ B, (encNat x).length ≤ Nat.log2 B + 1 := fun x hx =>
    (length_encNat_le_of_le hx).trans (length_encNat_le_log2_succ B)
  have a1 := hL hlen h1; have a2 := hL n h2; have a3 := hL Δ h3; have a4 := hL b h4
  have a5 := hL m h5; have a6 := hL cand h6; have a7 := hL w h7; have a8 := hL d h8
  have a9 := hL pr h9; have a10 := hL r h10
  simp only [encReachEnv, length_encPair, encBool_apply, List.length_singleton]
  omega

theorem length_encReachInitState_le {stg vTmp ℓ dep remSp sp r B : ℕ} {ok : Bool}
    {hSt : HCHdrReadState} {pSt : PrimeSearchState} {Hmax Pmax : ℕ}
    (h1 : stg ≤ B) (h2 : vTmp ≤ B) (h3 : ℓ ≤ B) (h4 : dep ≤ B) (h5 : remSp ≤ B)
    (h6 : sp ≤ B) (h7 : r ≤ B) (hH : (encHCHdrReadState hSt).length ≤ Hmax)
    (hP : (encPrimeSearchState pSt).length ≤ Pmax) :
    (encReachInitState ((stg, ok), hSt, pSt, (vTmp, ℓ, dep, remSp, sp, r))).length ≤
      32 * (Nat.log2 B + 1) + 4 * Hmax + 4 * Pmax + 32 := by
  have hL : ∀ x ≤ B, (encNat x).length ≤ Nat.log2 B + 1 := fun x hx =>
    (length_encNat_le_of_le hx).trans (length_encNat_le_log2_succ B)
  have a1 := hL stg h1; have a2 := hL vTmp h2; have a3 := hL ℓ h3; have a4 := hL dep h4
  have a5 := hL remSp h5; have a6 := hL sp h6; have a7 := hL r h7
  simp only [encReachInitState, encReachInitAux, length_encPair, encBool_apply,
    List.length_singleton]
  omega

theorem length_encReachEdgeState_le {hl n u v q B : ℕ} {done ans : Bool}
    (h1 : hl ≤ B) (h2 : n ≤ B) (h3 : u ≤ B) (h4 : v ≤ B) (h5 : q ≤ B) :
    (encReachEdgeState ((hl, n, u, v, q), (done, ans))).length ≤
      32 * (Nat.log2 B + 1) + 32 := by
  have hL : ∀ x ≤ B, (encNat x).length ≤ Nat.log2 B + 1 := fun x hx =>
    (length_encNat_le_of_le hx).trans (length_encNat_le_log2_succ B)
  have a1 := hL hl h1; have a2 := hL n h2; have a3 := hL u h3; have a4 := hL v h4
  have a5 := hL q h5
  simp only [encReachEdgeState, length_encPair, encBool_apply, List.length_singleton]
  omega

theorem length_encReachWeightState_le {stg lC lv rp acc uIdx B : ℕ}
    {env : ReachEnv} {wSt : WordReadState} {Emax Wmax : ℕ}
    (h1 : stg ≤ B) (h2 : lC ≤ B) (h3 : lv ≤ B) (h4 : rp ≤ B) (h5 : acc ≤ B) (h6 : uIdx ≤ B)
    (hE : (encReachEnv env).length ≤ Emax) (hW : (encWordReadState wSt).length ≤ Wmax) :
    (encReachWeightState ((stg, lC, lv, rp, acc, uIdx), env, wSt)).length ≤
      32 * (Nat.log2 B + 1) + 4 * Emax + 4 * Wmax + 32 := by
  have hL : ∀ x ≤ B, (encNat x).length ≤ Nat.log2 B + 1 := fun x hx =>
    (length_encNat_le_of_le hx).trans (length_encNat_le_log2_succ B)
  have a1 := hL stg h1; have a2 := hL lC h2; have a3 := hL lv h3; have a4 := hL rp h4
  have a5 := hL acc h5; have a6 := hL uIdx h6
  simp only [encReachWeightState, length_encPair]
  omega

/-- Stage 1 halving loop of `ReachInitState` computes `ℓ = Nat.log2 v0 + 1` and `depth = 2 ^ ℓ`. -/
private theorem reachInit_stage1 (k D cHash cCap : ℕ) (ΔFn : ℕ → ℕ) (input : List Bool)
    (subSmax PosMax remSteps : ℕ) (hSt : HCHdrReadState) (pSt : PrimeSearchState)
    (v0 : ℕ) (sEnd : ReachInitState)
    (hSz : ∀ v ℓ dep, v ≤ v0 → ℓ ≤ Nat.log2 v0 + 1 → dep ≤ 2 ^ (Nat.log2 v0 + 1) →
      (encReachInitState ((1, false), hSt, pSt, (v, ℓ, dep, 0, 1, 0))).length ≤ subSmax)
    (hCont : ∀ v1 ≤ 1,
      DetSubRun encReachInitState reachInitDone reachInitAct
        (reachInitNext k D cHash cCap ΔFn) input subSmax PosMax remSteps
        ((1, false), hSt, pSt, (v1, Nat.log2 v0 + 1, 2 ^ (Nat.log2 v0 + 1), 0, 1, 0)) sEnd) :
    DetSubRun encReachInitState reachInitDone reachInitAct
      (reachInitNext k D cHash cCap ΔFn) input subSmax PosMax (Nat.log2 v0 + remSteps)
      ((1, false), hSt, pSt, (v0, 1, 2, 0, 1, 0)) sEnd := by
  have hloop : ∀ (j v ℓ : ℕ), Nat.log2 v = j → v ≤ v0 → j + ℓ = Nat.log2 v0 + 1 →
      DetSubRun encReachInitState reachInitDone reachInitAct
        (reachInitNext k D cHash cCap ΔFn) input subSmax PosMax (j + remSteps)
        ((1, false), hSt, pSt, (v, ℓ, 2 ^ ℓ, 0, 1, 0)) sEnd := by
    intro j
    induction j with
    | zero =>
      intro v ℓ hj _ hsum
      have hv1 : v ≤ 1 := by
        by_contra hgt
        have h1 : 1 ≤ Nat.log2 v := by
          rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by decide) (by omega)
        omega
      have hℓ : ℓ = Nat.log2 v0 + 1 := by omega
      subst hℓ; simpa using hCont v hv1
    | succ j ih =>
      intro v ℓ hj hv hsum
      have hv1 : 1 < v := by
        by_contra hle
        have h0 : Nat.log2 v = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : v ≤ 1) with rfl | rfl <;> decide
        omega
      have hlog2 : Nat.log2 (v / 2) = j := by
        have h1 := Nat.log2_eq_log_two (n := v)
        have h2 := Nat.log2_eq_log_two (n := v / 2)
        have h3 := Nat.log_div_base 2 v
        omega
      have hpow : 2 ^ ℓ + 2 ^ ℓ = 2 ^ (ℓ + 1) := by rw [pow_succ']; omega
      rw [show j + 1 + remSteps = (j + remSteps) + 1 by omega]
      refine DetSubRun.of_nop (hSz v ℓ (2 ^ ℓ) hv (by omega)
        (Nat.pow_le_pow_right two_pos (by omega))) rfl rfl ?_
      simp only [reachInitNext, Nat.reduceEqDiff, hv1, hpow, ↓reduceIte]
      exact ih (v / 2) (ℓ + 1) hlog2 ((Nat.div_le_self v 2).trans hv) (by omega)
  simpa using hloop (Nat.log2 v0) v0 1 rfl le_rfl (by omega)

/-- Stage 2 doubling loop of `ReachInitState` computes `span = 2 ^ blk` in `blk` steps. -/
private theorem reachInit_stage2 (k D cHash cCap : ℕ) (ΔFn : ℕ → ℕ) (input : List Bool)
    (subSmax PosMax remSteps : ℕ) (hSt : HCHdrReadState) (pSt : PrimeSearchState)
    (v1 ℓ dep blk : ℕ) (sEnd : ReachInitState)
    (hSz : ∀ rem sp, rem ≤ blk → sp ≤ 2 ^ blk →
      (encReachInitState ((2, false), hSt, pSt, (v1, ℓ, dep, rem, sp, 0))).length ≤ subSmax)
    (hCont : DetSubRun encReachInitState reachInitDone reachInitAct
      (reachInitNext k D cHash cCap ΔFn) input subSmax PosMax remSteps
      ((2, false), hSt, pSt, (v1, ℓ, dep, 0, 2 ^ blk, 0)) sEnd) :
    DetSubRun encReachInitState reachInitDone reachInitAct
      (reachInitNext k D cHash cCap ΔFn) input subSmax PosMax (blk + remSteps)
      ((2, false), hSt, pSt, (v1, ℓ, dep, blk, 1, 0)) sEnd := by
  have hloop : ∀ (rem acc : ℕ), rem + acc = blk →
      DetSubRun encReachInitState reachInitDone reachInitAct
        (reachInitNext k D cHash cCap ΔFn) input subSmax PosMax (rem + remSteps)
        ((2, false), hSt, pSt, (v1, ℓ, dep, rem, 2 ^ acc, 0)) sEnd := by
    intro rem
    induction rem with
    | zero =>
      intro acc hsum
      have ha : acc = blk := by omega
      subst ha; simpa using hCont
    | succ rem ih =>
      intro acc hsum
      have hpow : 2 ^ acc + 2 ^ acc = 2 ^ (acc + 1) := by rw [pow_succ']; omega
      rw [show rem + 1 + remSteps = (rem + remSteps) + 1 by omega]
      refine DetSubRun.of_nop (hSz (rem + 1) (2 ^ acc) (by omega)
        (Nat.pow_le_pow_right two_pos (by omega))) rfl rfl ?_
      simp only [reachInitNext, Nat.reduceEqDiff, Nat.succ_pos, Nat.add_sub_cancel, hpow,
        ↓reduceIte]
      exact ih (acc + 1) (by omega)
  simpa using hloop blk 0 (by omega)

/-- Stage 0 of `ReachWeightState` computes `layerLevel l` in `≤ Nat.log2 l` steps for `0 < l`. -/
private theorem reachWeight_stage0 (input : List Bool) (subSmax PosMax remSteps : ℕ)
    (env : ReachEnv) (wSt : WordReadState) (l uIdx : ℕ) (hl : 0 < l) (sEnd : ReachWeightState)
    (hSz : ∀ lC lv, lC ≤ l → lv ≤ layerLevel l →
      (encReachWeightState ((0, lC, lv, 0, 0, uIdx), env, wSt)).length ≤ subSmax)
    (hCont : ∀ lOdd, lOdd ≤ l → lOdd % 2 = 1 →
      DetSubRun encReachWeightState reachWeightDone reachWeightAct reachWeightNext
        input subSmax PosMax remSteps
        ((0, lOdd, layerLevel l, 0, 0, uIdx), env, wSt) sEnd) :
    DetSubRun encReachWeightState reachWeightDone reachWeightAct reachWeightNext
      input subSmax PosMax (layerLevel l + remSteps)
      ((0, l, 1, 0, 0, uIdx), env, wSt) sEnd := by
  have hloop : ∀ (j lC lv : ℕ), 0 < lC → layerLevel lC = j + 1 → lC ≤ l →
      lv + j = layerLevel l →
      DetSubRun encReachWeightState reachWeightDone reachWeightAct reachWeightNext
        input subSmax PosMax (j + remSteps)
        ((0, lC, lv, 0, 0, uIdx), env, wSt) sEnd := by
    intro j
    induction j with
    | zero =>
      intro lC lv hlC hj hle hsum
      have hodd : lC % 2 = 1 := by
        cases lC with
        | zero => omega
        | succ m =>
          rw [layerLevel_succ] at hj
          by_cases ho : (m + 1) % 2 = 1
          · exact ho
          · simp only [ho, ↓reduceIte] at hj
            have hp : 1 ≤ layerLevel ((m + 1) / 2) := layerLevel_pos (by omega)
            omega
      have hlv : lv = layerLevel l := by omega
      subst hlv; simpa using hCont lC hle hodd
    | succ j ih =>
      intro lC lv hlC hj hle hsum
      have heven : lC % 2 = 0 := by
        cases lC with
        | zero => omega
        | succ m =>
          rw [layerLevel_succ] at hj
          by_cases ho : (m + 1) % 2 = 1
          · simp [ho] at hj
          · omega
      have hdiv : layerLevel (lC / 2) = j + 1 := by
        cases lC with
        | zero => omega
        | succ m =>
          rw [layerLevel_succ] at hj
          have hne : (m + 1) % 2 ≠ 1 := by omega
          simp only [hne, ↓reduceIte] at hj
          omega
      rw [show j + 1 + remSteps = (j + remSteps) + 1 by omega]
      refine DetSubRun.of_nop (hSz lC lv hle (by omega)) rfl rfl ?_
      simp only [reachWeightNext, heven, hlC, and_self, ↓reduceIte]
      exact ih (lC / 2) (lv + 1) (by omega) hdiv ((Nat.div_le_self lC 2).trans hle) (by omega)
  have hpos := layerLevel_pos hl
  have h1 := hloop (layerLevel l - 1) l 1 hl (by omega) le_rfl (by omega)
  exact h1.mono (by omega)

/-- Stage 2 of `ReachWeightState` multiplies `acc0` by `(8 * r + 1) ^ rem0` in `rem0 + 1` steps. -/
private theorem reachWeight_stage2 (input : List Bool) (subSmax PosMax : ℕ)
    (env : ReachEnv) (lv rem0 acc0 uIdx : ℕ)
    (hSz : ∀ rem acc, rem ≤ rem0 → acc ≤ acc0 * (8 * env.2.2.2.2.2.1 + 1) ^ (rem0 - rem) →
      (encReachWeightState ((2, 0, lv, rem, acc, uIdx), env, wordReadDefault)).length ≤ subSmax)
    (hSz3 : (encReachWeightState ((3, 0, lv, 0, acc0 * (8 * env.2.2.2.2.2.1 + 1) ^ rem0, uIdx),
      env, wordReadDefault)).length ≤ subSmax) :
    DetSubRun encReachWeightState reachWeightDone reachWeightAct reachWeightNext
      input subSmax PosMax (rem0 + 1)
      ((2, 0, lv, rem0, acc0, uIdx), env, wordReadDefault)
      ((3, 0, lv, 0, acc0 * (8 * env.2.2.2.2.2.1 + 1) ^ rem0, uIdx), env, wordReadDefault) := by
  set γ := 8 * env.2.2.2.2.2.1 + 1
  have hloop : ∀ (rem k : ℕ), rem + k = rem0 →
      DetSubRun encReachWeightState reachWeightDone reachWeightAct reachWeightNext
        input subSmax PosMax (rem + 1)
        ((2, 0, lv, rem, acc0 * γ ^ k, uIdx), env, wordReadDefault)
        ((3, 0, lv, 0, acc0 * γ ^ rem0, uIdx), env, wordReadDefault) := by
    intro rem
    induction rem with
    | zero =>
      intro k hk
      have hkeq : k = rem0 := by omega
      subst hkeq
      refine DetSubRun.of_nop (hSz 0 (acc0 * γ ^ k) (Nat.zero_le _) (by simp [γ])) rfl rfl ?_
      simp only [reachWeightNext, Nat.reduceEqDiff, lt_irrefl, ↓reduceIte]
      exact DetSubRun.of_done rfl hSz3
    | succ rem ih =>
      intro k hk
      have hsub : rem0 - (rem + 1) = k := by omega
      refine DetSubRun.of_nop (hSz (rem + 1) (acc0 * γ ^ k) (by omega)
        (by rw [hsub])) rfl rfl ?_
      have hmul : acc0 * γ ^ k * γ = acc0 * γ ^ (k + 1) := by rw [pow_succ]; ring
      simp only [reachWeightNext, Nat.reduceEqDiff, Nat.succ_pos, Nat.add_sub_cancel, ↓reduceIte]
      change DetSubRun _ _ _ _ _ _ _ (rem + 1)
        ((2, 0, lv, rem, acc0 * γ ^ k * γ, uIdx), env, wordReadDefault) _
      rw [hmul]
      exact ih (k + 1) (by omega)
  simpa using hloop rem0 0 (by omega)

/-- Execution specification of `ReachEdgeState` on any input whose payload `x` of length `n` begins
at offset `hlen`. -/
theorem reachEdge_run {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (D : ℕ) (input : List Bool) (env : ReachEnv)
    (subEdMax PosMax l u v : ℕ)
    (x : List Bool) (hxLen : x.length = env.1.2.1)
    (hxSlice : ∀ i < env.1.2.1, input[env.1.1 + i]? = x[i]?)
    (hPos : env.1.1 + env.1.2.1 ≤ PosMax)
    (hu : u < vertexBound (k := k) (radix D env.1.2.1) + 1)
    (hv : v < vertexBound (k := k) (radix D env.1.2.1) + 1)
    (hSz : ∀ d a : Bool,
      (encReachEdgeState ((env.1.1, env.1.2.1, u, v,
        queryIndex (k := k) (radix D env.1.2.1) u), (d, a))).length ≤ subEdMax) :
    ∃ se1, DetSubRun encReachEdgeState (fun s => s.2.1) reachEdgeAct (reachEdgeNext ntm D)
        input subEdMax PosMax 1 (reachEdgeStart k D (env, l, u, v)) se1 ∧
      se1.2.2 = (decide (u = v) || STCON.sinkAdj ntm D x u v) := by
  rcases env with ⟨⟨hlen, n, Δ, b, m⟩, ⟨cand, w, d, pr, r, ie⟩⟩
  simp only at hxLen hxSlice hPos hu hv hSz
  set B := radix D n
  set vB := vertexBound (k := k) B
  set q := queryIndex (k := k) B u
  have hEq : (decide (u = v) ||
      (if u < vB + 1 ∧ v < vB + 1 then
        if v < vB then edgeWithSymbol ntm B n u v (if q < n then input[hlen + q]? else none)
        else bad (k := k) (State := State) B n u
      else false)) = (decide (u = v) || STCON.sinkAdj ntm D x u v) := by
    unfold STCON.sinkAdj
    rw [hxLen]
    simp only [hu, hv, and_self, ↓reduceIte]
    by_cases hq : q < n
    · have hxq : input[hlen + q]? = x[q]? := hxSlice q hq
      simp only [hq, ↓reduceIte, hxq, B, vB, q]
    · have hxn : x[q]? = none := List.getElem?_eq_none (by omega)
      simp only [hq, ↓reduceIte, hxn, B, vB, q]
  by_cases hq : q < n
  · let ans := decide (u = v) ||
      (if u < vB + 1 ∧ v < vB + 1 then
        if v < vB then edgeWithSymbol ntm B n u v input[hlen + q]?
        else bad (k := k) (State := State) B n u
      else false)
    have hEq' : ans = (decide (u = v) || STCON.sinkAdj ntm D x u v) := by
      simpa only [ans, hq, ↓reduceIte] using hEq
    refine ⟨((hlen, n, u, v, q), (true, ans)),
      DetSubRun.of_readInput (pos := hlen + q) (hSz false false) rfl
        (by simp [reachEdgeAct, hq, reachEdgeStart, B, q]) (by omega) ?_, hEq'⟩
    simp only [reachEdgeNext, Bool.false_eq_true, ↓reduceIte, reachEdgeStart, hq, B, vB, q, ans]
    exact DetSubRun.of_done rfl (hSz true ans)
  · let ans := decide (u = v) ||
      (if u < vB + 1 ∧ v < vB + 1 then
        if v < vB then edgeWithSymbol ntm B n u v none
        else bad (k := k) (State := State) B n u
      else false)
    have hEq' : ans = (decide (u = v) || STCON.sinkAdj ntm D x u v) := by
      simpa only [ans, hq, ↓reduceIte] using hEq
    refine ⟨((hlen, n, u, v, q), (true, ans)),
      DetSubRun.of_nop (hSz false false) rfl
        (by simp [reachEdgeAct, hq, reachEdgeStart, B, q]) ?_, hEq'⟩
    simp only [reachEdgeNext, Bool.false_eq_true, ↓reduceIte, reachEdgeStart, hq, B, vB, q, ans]
    exact DetSubRun.of_done rfl (hSz true ans)

/-- Execution specification of `ReachWeightState` on any input whose hash words `hs` (of length `m`,
each `b` bits) start at offset `hlen + n`. -/
theorem reachWeight_run (input : List Bool) (env : ReachEnv)
    (subWMax subWrMax PosMax l u : ℕ)
    (G : RectLayeredDigraph) (hs : List ℕ)
    (hGw : G.width = env.2.2.1) (hGd : G.depth = env.2.2.2.1)
    (hr : 1 ≤ env.2.2.2.2.2.1)
    (hPr : env.2.2.2.2.1 = cwPrime G.numVertices env.2.2.2.2.2.1)
    (hmEq : hs.length = env.1.2.2.2.2)
    (hhsLt : ∀ h ∈ hs, h < 2 ^ env.1.2.2.2.1)
    (hhsDrop : ∀ i < hs.length, ∃ rest,
      input.drop (env.1.1 + env.1.2.1 + i * env.1.2.2.2.1) =
        encodeHashWord env.1.2.2.2.1 (hs.getD i 0) ++ rest)
    (hPos : env.1.1 + env.1.2.1 + env.1.2.2.2.2 * env.1.2.2.2.1 ≤ PosMax)
    (hl : l ≤ env.2.2.2.1) (hu : u < env.2.2.1)
    (hB : ∀ stg lC lv rp acc uIdx wSt,
      stg ≤ 3 → lC ≤ l → lv ≤ layerLevel l → rp ≤ env.1.2.2.1 →
      acc ≤ env.2.2.2.2.2.1 * (8 * env.2.2.2.2.2.1 + 1) ^ env.1.2.2.1 →
      uIdx ≤ l * env.2.2.1 + u →
      (encWordReadState wSt).length ≤ subWrMax →
      (encReachWeightState ((stg, lC, lv, rp, acc, uIdx), env, wSt)).length ≤ subWMax)
    (hWordSz : ∀ off bit val, off ≤ env.1.1 + env.1.2.1 + env.1.2.2.2.2 * env.1.2.2.2.1 →
      bit ≤ env.1.2.2.2.1 → val < 2 ^ bit →
      (encWordReadState (off, bit, env.1.2.2.2.1, val, 2 ^ bit)).length ≤ subWrMax)
    (hDefW : (encWordReadState wordReadDefault).length ≤ subWrMax) :
    let hsEff := if env.2.2.2.2.2.2 then hs else hs ++ [env.2.1]
    ∃ sw1, DetSubRun encReachWeightState reachWeightDone reachWeightAct reachWeightNext
        input subWMax PosMax (layerLevel l + env.1.2.2.2.1 + env.1.2.2.1 + 4)
        (reachWeightStart (env, l, u)) sw1 ∧
      reachWeightAns sw1 = reachWeight G env.1.2.2.1 env.2.2.2.2.2.1 hsEff l u := by
  rcases env with ⟨⟨hlen, n, Δ, b, m⟩, ⟨cand, w, d, pr, r, ie⟩⟩
  simp only at hGw hGd hr hPr hmEq hhsLt hhsDrop hPos hl hu hB hWordSz
  set env : ReachEnv := ((hlen, n, Δ, b, m), (cand, w, d, pr, r, ie))
  set hsEff := if ie then hs else hs ++ [cand]
  change ∃ sw1, DetSubRun encReachWeightState reachWeightDone reachWeightAct reachWeightNext
      input subWMax PosMax (layerLevel l + b + Δ + 4) (reachWeightStart (env, l, u)) sw1 ∧
    reachWeightAns sw1 = reachWeight G Δ r hsEff l u
  have hLenEff : hsEff.length = if ie then m else m + 1 := by
    dsimp only [hsEff]; cases ie <;> simp [hmEq]
  by_cases hz : l = 0 ∨ l = d ∨ Δ = 0
  · refine ⟨((3, 0, 0, 0, 0, 0), env, wordReadDefault), ?_, ?_⟩
    · have hst : reachWeightStart (env, l, u) = ((3, 0, 0, 0, 0, 0), env, wordReadDefault) := by
        simp [reachWeightStart, env, hz]
      rw [hst]
      exact (DetSubRun.of_done rfl (hB 3 0 0 0 0 0 wordReadDefault le_rfl (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hDefW)).mono
        (Nat.zero_le _)
    · rw [reachWeight_eq]; unfold reachWeightAns
      rcases hz with rfl | rfl | rfl <;> simp [hGd]
  · push Not at hz
    obtain ⟨hl0, hld, hΔ0⟩ := hz
    have hlPos : 0 < l := Nat.pos_of_ne_zero hl0
    have hst : reachWeightStart (env, l, u) =
        ((0, l, 1, 0, 0, l * w + u), env, wordReadDefault) := by
      simp [reachWeightStart, env, hl0, hld, hΔ0]
    rw [hst]
    set lv := layerLevel l
    have hlvPos : 1 ≤ lv := layerLevel_pos hlPos
    set mEff := if ie then m else m + 1
    by_cases hgt : mEff * Δ < lv
    · have hCont : ∀ lOdd, lOdd ≤ l → lOdd % 2 = 1 →
          DetSubRun encReachWeightState reachWeightDone reachWeightAct reachWeightNext
            input subWMax PosMax (b + Δ + 4)
            ((0, lOdd, lv, 0, 0, l * w + u), env, wordReadDefault)
            ((3, 0, 0, 0, 0, l * w + u), env, wordReadDefault) := by
        intro lOdd hle hodd
        have h0 : DetSubRun encReachWeightState reachWeightDone reachWeightAct reachWeightNext
            input subWMax PosMax 1
            ((0, lOdd, lv, 0, 0, l * w + u), env, wordReadDefault)
            ((3, 0, 0, 0, 0, l * w + u), env, wordReadDefault) := by
          refine DetSubRun.of_nop
            (hB 0 lOdd lv 0 0 (l * w + u) wordReadDefault (by omega) hle le_rfl (Nat.zero_le _)
              (Nat.zero_le _) le_rfl hDefW) rfl rfl ?_
          have hne : ¬(lOdd % 2 = 0 ∧ 0 < lOdd) := by omega
          have hnxt : reachWeightNext (((0, lOdd, lv, 0, 0, l * w + u), env, wordReadDefault),
              none) = ((3, 0, 0, 0, 0, l * w + u), env, wordReadDefault) := by
            dsimp only [reachWeightNext, env]
            simp only [hne, ↓reduceIte, hgt, mEff]
          rw [hnxt]
          exact DetSubRun.of_done rfl
            (hB 3 0 0 0 0 (l * w + u) wordReadDefault le_rfl (Nat.zero_le _) (Nat.zero_le _)
              (Nat.zero_le _) (Nat.zero_le _) le_rfl hDefW)
        exact h0.mono (by omega)
      have hrun := reachWeight_stage0 input subWMax PosMax (b + Δ + 4) env wordReadDefault l
        (l * w + u) hlPos _ (fun lC lv' hlC hlv' => hB 0 lC lv' 0 0 (l * w + u) wordReadDefault
          (by omega) hlC hlv' (Nat.zero_le _) (Nat.zero_le _) le_rfl hDefW) hCont
      refine ⟨_, hrun.mono (by omega), ?_⟩
      rw [reachWeight_eq]; unfold reachWeightAns
      have hcond : l = 0 ∨ l = G.depth ∨ Δ = 0 ∨ hsEff.length * Δ < layerLevel l :=
        Or.inr (Or.inr (Or.inr (by rw [hLenEff]; exact hgt)))
      simp only [hcond, ↓reduceIte]
    · set i1 := (lv - 1) / Δ
      set i0 := (lv - 1) % Δ
      have hi0_lt : i0 < Δ := Nat.mod_lt _ (Nat.pos_of_ne_zero hΔ0)
      have hseedEq : hsEff.getD i1 0 = if i1 < m then hs.getD i1 0 else cand := by
        have hi1_lt : i1 < mEff := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
        dsimp only [hsEff, mEff] at hi1_lt ⊢
        cases ie
        · simp only [Bool.false_eq_true, ↓reduceIte] at hi1_lt ⊢
          by_cases hlt : i1 < m
          · simp [hlt, List.getD_eq_getElem?_getD, List.getElem?_append_left (hmEq.symm ▸ hlt)]
          · have heq : i1 = m := by omega
            simp [heq, List.getD_eq_getElem?_getD, ← hmEq]
        · simp only [↓reduceIte] at hi1_lt ⊢
          simp [hi1_lt]
      set seed := if i1 < m then hs.getD i1 0 else cand
      set hVal := cwHashWithPrime pr r seed (l * w + u)
      have hhVal_le : hVal ≤ r := (cwHashWithPrime_lt pr (by omega) seed (l * w + u)).le
      have hWfinal : reachWeight G Δ r hsEff l u = hVal * (8 * r + 1) ^ i0 := by
        rw [reachWeight_eq, reachGamma_eq]
        have hnot : ¬(l = 0 ∨ l = G.depth ∨ Δ = 0 ∨ hsEff.length * Δ < lv) := by
          rw [hGd, hLenEff]; push Not; exact ⟨hl0, hld, hΔ0, by omega⟩
        simp only [hnot, ↓reduceIte, hseedEq, hGw, hPr, cwHashWithPrime_eq_cwHashBits, hVal, seed,
          i1, i0, lv]
      have hSt2 := reachWeight_stage2 input subWMax PosMax env lv i0 hVal (l * w + u)
        (fun rem acc hrem hacc =>
          hB 2 0 lv rem acc (l * w + u) wordReadDefault (by omega) (Nat.zero_le _) le_rfl
            (hrem.trans hi0_lt.le)
            (hacc.trans (Nat.mul_le_mul hhVal_le (Nat.pow_le_pow_right (by omega) (by omega))))
            le_rfl hDefW)
        (hB 3 0 lv 0 (hVal * (8 * r + 1) ^ i0) (l * w + u) wordReadDefault le_rfl (Nat.zero_le _)
          le_rfl (Nat.zero_le _)
          (Nat.mul_le_mul hhVal_le (Nat.pow_le_pow_right (by omega) hi0_lt.le)) le_rfl hDefW)
      have hCont : ∀ lOdd, lOdd ≤ l → lOdd % 2 = 1 →
          DetSubRun encReachWeightState reachWeightDone reachWeightAct reachWeightNext
            input subWMax PosMax (b + Δ + 4)
            ((0, lOdd, lv, 0, 0, l * w + u), env, wordReadDefault)
            ((3, 0, lv, 0, hVal * (8 * r + 1) ^ i0, l * w + u), env, wordReadDefault) := by
        intro lOdd hle hodd
        have hne : ¬(lOdd % 2 = 0 ∧ 0 < lOdd) := by omega
        by_cases hi1 : i1 < m
        · obtain ⟨rest, hdrop⟩ := hhsDrop i1 (hmEq.symm ▸ hi1)
          have hmem : hs.getD i1 0 ∈ hs := by
            rw [List.getD_eq_getElem _ _ (hmEq.symm ▸ hi1)]
            exact List.getElem_mem _
          have hlt2b : hs.getD i1 0 < 2 ^ b := hhsLt _ hmem
          have hoffLe : hlen + n + i1 * b + b ≤ hlen + n + m * b := by
            have h1 : (i1 + 1) * b ≤ m * b := Nat.mul_le_mul_right b hi1
            have h2 : (i1 + 1) * b = i1 * b + b := by ring
            omega
          obtain ⟨sw0, hWRun0, hWAns0, hsw0Sz⟩ := wordRead_run_encodeHashWord_sz input rest
            (hlen + n + i1 * b) b (hs.getD i1 0) subWrMax PosMax hdrop hlt2b
            (hoffLe.trans hPos) fun bit hbit val hval =>
              hWordSz (hlen + n + i1 * b) bit val (by omega) hbit hval
          have hsw0Done : wordReadDone sw0 = true := hWRun0.done_eq_true
          have hValEq : cwHashWithPrime pr r (wordReadAns sw0) (l * w + u) = hVal := by
            simp [hWAns0, hVal, seed, hi1]
          have hStep1 : DetSubRun encReachWeightState reachWeightDone reachWeightAct reachWeightNext
              input subWMax PosMax (i0 + 1 + 1)
              ((1, 0, lv, i0, 0, l * w + u), env, sw0)
              ((3, 0, lv, 0, hVal * (8 * r + 1) ^ i0, l * w + u), env, wordReadDefault) :=
            DetSubRun.of_nop
              (hB 1 0 lv i0 0 (l * w + u) sw0 (by omega) (Nat.zero_le _) le_rfl hi0_lt.le
                (Nat.zero_le _) le_rfl hsw0Sz)
              rfl (by
                have hge : sw0.2.2.1 ≤ sw0.2.1 := by simpa [wordReadDone_eq] using hsw0Done
                simp [reachWeightAct, wordReadAct_eq, Nat.not_lt.mpr hge])
              (by
                simp only [reachWeightNext, env, Nat.reduceEqDiff, hsw0Done, ↓reduceIte, hValEq]
                exact hSt2)
          have hEmb := DetSubRun.embed
            (emb := fun ws => ((1, 0, lv, i0, 0, l * w + u), env, ws))
            (doneT := reachWeightDone) (actT := reachWeightAct) (nextT := reachWeightNext)
            (tMax := subWMax) hWRun0
            (fun ws hws => hB 1 0 lv i0 0 (l * w + u) ws (by omega) (Nat.zero_le _) le_rfl
              hi0_lt.le (Nat.zero_le _) le_rfl hws)
            (fun _ _ => rfl) (fun _ _ => rfl)
            (fun ws rep hnd => by simp [reachWeightNext, hnd])
            hStep1
          have hRun1 : DetSubRun encReachWeightState reachWeightDone reachWeightAct reachWeightNext
              input subWMax PosMax (b + (i0 + 1 + 1) + 1)
              ((0, lOdd, lv, 0, 0, l * w + u), env, wordReadDefault)
              ((3, 0, lv, 0, hVal * (8 * r + 1) ^ i0, l * w + u), env, wordReadDefault) := by
            refine DetSubRun.of_nop
              (hB 0 lOdd lv 0 0 (l * w + u) wordReadDefault (by omega) hle le_rfl (Nat.zero_le _)
                (Nat.zero_le _) le_rfl hDefW) rfl rfl ?_
            have hnxt : reachWeightNext (((0, lOdd, lv, 0, 0, l * w + u), env, wordReadDefault),
                none) =
                ((1, 0, lv, i0, 0, l * w + u), env, wordReadStart (hlen + n + i1 * b) b) := by
              dsimp only [reachWeightNext, env]
              simp only [hne, hgt, hi1, ↓reduceIte, mEff, i1, i0]
            rw [hnxt]
            exact hEmb
          exact hRun1.mono (by omega)
        · have hValEq : cwHashWithPrime pr r cand (l * w + u) = hVal := by
            simp [hVal, seed, hi1]
          have hRun2 : DetSubRun encReachWeightState reachWeightDone reachWeightAct reachWeightNext
              input subWMax PosMax (i0 + 1 + 1)
              ((0, lOdd, lv, 0, 0, l * w + u), env, wordReadDefault)
              ((3, 0, lv, 0, hVal * (8 * r + 1) ^ i0, l * w + u), env, wordReadDefault) := by
            refine DetSubRun.of_nop
              (hB 0 lOdd lv 0 0 (l * w + u) wordReadDefault (by omega) hle le_rfl (Nat.zero_le _)
                (Nat.zero_le _) le_rfl hDefW) rfl rfl ?_
            have hnxt : reachWeightNext (((0, lOdd, lv, 0, 0, l * w + u), env, wordReadDefault),
                none) =
                ((2, 0, lv, i0, hVal, l * w + u), env, wordReadDefault) := by
              dsimp only [reachWeightNext, env]
              simp only [hne, hgt, hi1, ↓reduceIte, mEff, i1, i0, hValEq]
            rw [hnxt]
            exact hSt2
          exact hRun2.mono (by omega)
      have hrun := reachWeight_stage0 input subWMax PosMax (b + Δ + 4) env wordReadDefault l
        (l * w + u) hlPos _ (fun lC lv' hlC hlv' => hB 0 lC lv' 0 0 (l * w + u) wordReadDefault
          (by omega) hlC hlv' (Nat.zero_le _) (Nat.zero_le _) le_rfl hDefW) hCont
      refine ⟨_, hrun.mono (by omega), ?_⟩
      rw [hWfinal]; rfl

/-- Shared continuation of `ReachInitState` after `HCHdrReadState` finishes at `hS1`. -/
theorem reachInit_from_hdr {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (D cHash cCap : ℕ) (ΔFn : ℕ → ℕ)
    (input : List Bool) (Bmax subSmax PosMax tPrime : ℕ) (hS1 : HCHdrReadState)
    (hHdrDone : hcHdrDone hS1 = true)
    (hInLen : hcHdrInputLen hS1 = input.length)
    (hInLog : hcHdrLogLen hS1 = Nat.log2 input.length + 1)
    (hB_ge : ∀ n ≤ input.length,
      let vB := vertexBound (k := k) (radix D n)
      let ℓ := Nat.log2 vB + 1
      let depth := 2 ^ ℓ
      let numV := (depth + 1) * (vB + 1)
      let r := (numV + 1) ^ 7
      2 * cwPrimeBase numV r ≤ Bmax ∧ 4 * (cwPrimeBase numV r) ^ 2 + 4 ≤ tPrime ∧
      4 ≤ Bmax ∧ ℓ ≤ Bmax ∧ depth ≤ Bmax ∧ r ≤ Bmax)
    (hB_def : 4 ≤ Bmax)
    (hHdrSz :
      let cap := cCap * (Nat.log2 input.length + 1) + 20
      let Hmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
      (encHCHdrReadState hS1).length ≤ Hmax)
    (hSz :
      let cap := cCap * (Nat.log2 input.length + 1) + 20
      let Hmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
      let Pmax := 8 * (Nat.log2 Bmax + 1) + 8
      32 * (Nat.log2 Bmax + 1) + 4 * Hmax + 4 * Pmax + 32 ≤ subSmax) :
    let L := Nat.log2 input.length + 1
    let n := hcHdrN hS1
    let Δ := hcHdrDelta hS1
    let b := hcHdrB hS1
    let m := hcHdrM hS1
    let hlen := hcHdrHlen hS1
    let isEval := hcHdrIsEval hS1
    let vB := vertexBound (k := k) (radix D n)
    let ℓ := Nat.log2 vB + 1
    let depth := 2 ^ ℓ
    let mEff := if isEval then m else m + 1
    let blk := min ℓ (mEff * Δ)
    let numV := (depth + 1) * (vB + 1)
    let r := (numV + 1) ^ 7
    ∃ s1, DetSubRun encReachInitState reachInitDone reachInitAct
        (reachInitNext k D cHash cCap ΔFn) input subSmax PosMax (2 * Bmax + tPrime + 10)
        ((0, false), hS1, (2, 2, false), (0, 1, 2, 0, 1, 0)) s1 ∧
      s1.2.1 = hS1 ∧
      (reachInitOk s1 = true ↔
        hcHdrOk hS1 = true ∧ n ≤ input.length ∧ 1 ≤ Δ ∧ Δ ≤ ΔFn n ∧ 1 ≤ b ∧
        b ≤ cHash * L ∧ hlen + n + m * b ≤ input.length ∧ mEff ≤ ℓ ∧
        (isEval = true → ℓ ≤ m * Δ)) ∧
      (reachInitOk s1 = true →
        reachInitParams ntm D s1 =
          ((vB + 1, depth, 2 ^ blk, if isEval then 1 else 0, 0, startID ntm (radix D n),
            depth, vB, 0),
           ((hlen, n, Δ, b, m), (hcHdrCand hS1, vB + 1, depth, cwPrime numV r, r, isEval)))) := by
  intro L n Δ b m hlen isEval vB ℓ depth mEff blk numV r
  set cap := cCap * L + 20
  set Hmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
  set Pmax := 8 * (Nat.log2 Bmax + 1) + 8
  have hDefP : (encPrimeSearchState (2, 2, false)).length ≤ Pmax :=
    length_encPrimeSearchState_le (by omega) (by omega)
  have hMkSz : ∀ stg ok hSt pSt vTmp ℓ' dep remSp sp r',
      stg ≤ Bmax → vTmp ≤ Bmax → ℓ' ≤ Bmax → dep ≤ Bmax → remSp ≤ Bmax → sp ≤ Bmax → r' ≤ Bmax →
      (encHCHdrReadState hSt).length ≤ Hmax → (encPrimeSearchState pSt).length ≤ Pmax →
      (encReachInitState ((stg, ok), hSt, pSt, (vTmp, ℓ', dep, remSp, sp, r'))).length ≤ subSmax :=
    fun stg ok hSt pSt vTmp ℓ' dep remSp sp r' h1 h2 h3 h4 h5 h6 h7 hH hP =>
      (length_encReachInitState_le h1 h2 h3 h4 h5 h6 h7 hH hP).trans hSz
  let ok0 := hcHdrOk hS1 && decide (n ≤ input.length) && decide (1 ≤ Δ) &&
    decide (Δ ≤ ΔFn n) && decide (1 ≤ b) && decide (b ≤ cHash * L) &&
    decide (hlen + n + m * b ≤ input.length)
  have hSzS0 := hMkSz 0 false hS1 (2, 2, false) 0 1 2 0 1 0 (Nat.zero_le _) (Nat.zero_le _)
    (by omega) (by omega) (Nat.zero_le _) (by omega) (Nat.zero_le _) hHdrSz hDefP
  have hSzFail := hMkSz 4 false hS1 (2, 2, false) 0 1 2 0 1 0 hB_def (Nat.zero_le _)
    (by omega) (by omega) (Nat.zero_le _) (by omega) (Nat.zero_le _) hHdrSz hDefP
  have hAct0 : reachInitAct ((0, false), hS1, (2, 2, false), (0, 1, 2, 0, 1, 0)) = .nop := by
    have hge : 4 ≤ hS1.1.1 := by simpa [hcHdrDone_eq] using hHdrDone
    unfold reachInitAct; dsimp only [hcHdrAct_eq]
    have h0 : hS1.1.1 ≠ 0 := by omega
    have h2 : ¬(hS1.1.1 = 2 ∨ hS1.1.1 = 3) := by omega
    simp only [↓reduceIte, h0, h2]
  by_cases hok0 : ok0 = true
  · have hok0' := hok0
    simp only [ok0, Bool.and_eq_true, decide_eq_true_eq] at hok0'
    obtain ⟨⟨⟨⟨⟨⟨hHOk, hnLe⟩, hΔ1⟩, hΔFn⟩, hb1⟩, hbLe⟩, hInB⟩ := hok0'
    obtain ⟨hPB, hTP, h4B, hℓB, hDepB, hRB⟩ := hB_ge n hnLe
    have hvB_le : vB ≤ Bmax := by
      have hlt : vB < 2 ^ ℓ := Nat.lt_log2_self
      change 2 ^ ℓ ≤ Bmax at hDepB; omega
    have hlogB : Nat.log2 vB ≤ Bmax := by change Nat.log2 vB + 1 ≤ Bmax at hℓB; omega
    have hTP' : 4 * (cwPrimeBase numV r) ^ 2 + 4 ≤ tPrime := hTP
    have hBlk_le : blk ≤ ℓ := Nat.min_le_left ..
    have hSp_le : 2 ^ blk ≤ depth := Nat.pow_le_pow_right two_pos hBlk_le
    have hblkB : blk ≤ Bmax := hBlk_le.trans hℓB
    by_cases hok1 : mEff ≤ ℓ ∧ (isEval = true → ℓ ≤ m * Δ)
    · obtain ⟨hmEffLe, hEvLe⟩ := hok1
      obtain ⟨pEnd, hPRun, hPAns, hPSz⟩ := primeSearch_run_sz input numV r Pmax PosMax
        fun cand hc d hd dn => length_encPrimeSearchState_le (hc.trans hPB) (hd.trans hPB)
      have hPDone : primeSearchDone pEnd = true := hPRun.done_eq_true
      have hStep3 : DetSubRun encReachInitState reachInitDone reachInitAct
            (reachInitNext k D cHash cCap ΔFn) input subSmax PosMax
            (4 * (cwPrimeBase numV r) ^ 2 + 4 + 1)
            ((3, false), hS1, primeSearchStart numV r, (0, ℓ, depth, 0, 2 ^ blk, r))
            ((4, true), hS1, pEnd, (0, ℓ, depth, 0, 2 ^ blk, r)) :=
        DetSubRun.embed
          (emb := fun ps => ((3, false), hS1, ps, (0, ℓ, depth, 0, 2 ^ blk, r)))
          (doneT := reachInitDone) (actT := reachInitAct)
          (nextT := reachInitNext k D cHash cCap ΔFn) (tMax := subSmax) hPRun
          (fun ps hps => hMkSz 3 false hS1 ps 0 ℓ depth 0 (2 ^ blk) r (by omega)
            (Nat.zero_le _) hℓB hDepB (Nat.zero_le _) (hSp_le.trans hDepB) hRB hHdrSz hps)
          (fun _ _ => rfl) (fun _ _ => rfl)
          (fun ps rep hnd => by cases rep <;> simp [reachInitNext, primeSearchNext_eq, hnd])
          (DetSubRun.of_nop
            (hMkSz 3 false hS1 pEnd 0 ℓ depth 0 (2 ^ blk) r (by omega) (Nat.zero_le _) hℓB hDepB
              (Nat.zero_le _) (hSp_le.trans hDepB) hRB hHdrSz hPSz) rfl rfl (by
              simp only [reachInitNext, Nat.reduceEqDiff, hPDone, ↓reduceIte]
              exact DetSubRun.of_done rfl
                (hMkSz 4 true hS1 pEnd 0 ℓ depth 0 (2 ^ blk) r h4B (Nat.zero_le _) hℓB hDepB
                  (Nat.zero_le _) (hSp_le.trans hDepB) hRB hHdrSz hPSz)))
      have hSt1End : ∀ v1 ≤ 1,
          DetSubRun encReachInitState reachInitDone reachInitAct
            (reachInitNext k D cHash cCap ΔFn) input subSmax PosMax
            (blk + (4 * (cwPrimeBase numV r) ^ 2 + 4 + 1 + 1) + 1)
            ((1, false), hS1, (2, 2, false), (v1, ℓ, depth, 0, 1, 0))
            ((4, true), hS1, pEnd, (0, ℓ, depth, 0, 2 ^ blk, r)) := fun v1 hv1 => by
        have hnot1 : ¬(1 < v1) := by omega
        have hok1B : (decide (mEff ≤ ℓ) && (if isEval = true then decide (ℓ ≤ m * Δ) else true)) =
            true := by
          by_cases hev : isEval = true
          · simp [hev, hmEffLe, hEvLe hev]
          · simp [hev, hmEffLe]
        refine DetSubRun.of_nop
          (hMkSz 1 false hS1 (2, 2, false) v1 ℓ depth 0 1 0 (by omega) (by omega) hℓB hDepB
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hHdrSz hDefP) rfl rfl ?_
        simp only [reachInitNext, Nat.reduceEqDiff, hnot1, hok1B, ↓reduceIte,
          isEval, m, Δ, mEff, blk]
        exact reachInit_stage2 k D cHash cCap ΔFn input subSmax PosMax _ hS1 (2, 2, false)
          0 ℓ depth blk _
          (fun rem sp hrem hsp => hMkSz 2 false hS1 (2, 2, false) 0 ℓ depth rem sp 0
            (by omega) (Nat.zero_le _) hℓB hDepB (hrem.trans hblkB)
            (hsp.trans (hSp_le.trans hDepB)) (Nat.zero_le _) hHdrSz hDefP)
          (DetSubRun.of_nop
            (hMkSz 2 false hS1 (2, 2, false) 0 ℓ depth 0 (2 ^ blk) 0 (by omega) (Nat.zero_le _)
              hℓB hDepB (Nat.zero_le _) (hSp_le.trans hDepB) (Nat.zero_le _) hHdrSz hDefP)
            rfl rfl (by
              simp only [reachInitNext, Nat.reduceEqDiff, lt_irrefl, ↓reduceIte]
              exact hStep3))
      have hSt1 := reachInit_stage1 k D cHash cCap ΔFn input subSmax PosMax
        (blk + (4 * (cwPrimeBase numV r) ^ 2 + 4 + 1 + 1) + 1) hS1 (2, 2, false) vB
        ((4, true), hS1, pEnd, (0, ℓ, depth, 0, 2 ^ blk, r))
        (fun v ℓ' dep' hv hℓ' hdep' => hMkSz 1 false hS1 (2, 2, false) v ℓ' dep' 0 1 0
          (by omega) (hv.trans hvB_le) (hℓ'.trans hℓB) (hdep'.trans hDepB) (Nat.zero_le _)
          (by omega) (Nat.zero_le _) hHdrSz hDefP)
        hSt1End
      have hRun0' : DetSubRun encReachInitState reachInitDone reachInitAct
          (reachInitNext k D cHash cCap ΔFn) input subSmax PosMax
          (Nat.log2 vB + (blk + (4 * (cwPrimeBase numV r) ^ 2 + 4 + 1 + 1) + 1) + 1)
          ((0, false), hS1, (2, 2, false), (0, 1, 2, 0, 1, 0))
          ((4, true), hS1, pEnd, (0, ℓ, depth, 0, 2 ^ blk, r)) := by
        refine DetSubRun.of_nop hSzS0 rfl hAct0 ?_
        simp only [reachInitNext, hHdrDone, hInLen, hInLog, ↓reduceIte]
        change DetSubRun _ _ _ _ _ _ _ _
          (if ok0 = true then ((1, false), hS1, (2, 2, false), (vB, 1, 2, 0, 1, 0)) else _) _
        simp only [hok0, ↓reduceIte]
        exact hSt1
      have hRun0 := hRun0'.mono (by omega :
        Nat.log2 vB + (blk + (4 * (cwPrimeBase numV r) ^ 2 + 4 + 1 + 1) + 1) + 1 ≤
          2 * Bmax + tPrime + 10)
      refine ⟨_, hRun0, rfl,
        ⟨fun _ => ⟨hHOk, hnLe, hΔ1, hΔFn, hb1, hbLe, hInB, hmEffLe, hEvLe⟩, fun _ => rfl⟩,
        fun _ => ?_⟩
      simp [reachInitParams, hPAns, n, vB, depth, blk, numV, r, isEval, m, Δ, b, hlen]
    · let sFail : ReachInitState := ((4, false), hS1, (2, 2, false), (0, 1, 2, 0, 1, 0))
      have hok1B : (decide (mEff ≤ ℓ) && (if isEval = true then decide (ℓ ≤ m * Δ) else true)) =
          false := by
        by_cases hev : isEval = true
        · simp only [hev, ↓reduceIte, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases hm : mEff ≤ ℓ
          · right; intro hle; exact hok1 ⟨hm, fun _ => hle⟩
          · left; exact hm
        · have hevF : isEval = false := Bool.eq_false_iff.mpr hev
          simp only [hevF, Bool.false_eq_true, ↓reduceIte, Bool.and_true, decide_eq_false_iff_not]
          intro hm; exact hok1 ⟨hm, fun h => absurd h hev⟩
      have hSt1Fail : ∀ v1 ≤ 1,
          DetSubRun encReachInitState reachInitDone reachInitAct
            (reachInitNext k D cHash cCap ΔFn) input subSmax PosMax 1
            ((1, false), hS1, (2, 2, false), (v1, ℓ, depth, 0, 1, 0)) sFail := fun v1 hv1 => by
        have hnot1 : ¬(1 < v1) := by omega
        refine DetSubRun.of_nop
          (hMkSz 1 false hS1 (2, 2, false) v1 ℓ depth 0 1 0 (by omega) (by omega) hℓB hDepB
            (Nat.zero_le _) (by omega) (Nat.zero_le _) hHdrSz hDefP) rfl rfl ?_
        simp only [reachInitNext, Nat.reduceEqDiff, hnot1, hok1B, ↓reduceIte,
          isEval, m, Δ, mEff]
        exact DetSubRun.of_done rfl hSzFail
      have hSt1 := reachInit_stage1 k D cHash cCap ΔFn input subSmax PosMax 1 hS1 (2, 2, false)
        vB sFail
        (fun v ℓ' dep' hv hℓ' hdep' => hMkSz 1 false hS1 (2, 2, false) v ℓ' dep' 0 1 0
          (by omega) (hv.trans hvB_le) (hℓ'.trans hℓB) (hdep'.trans hDepB) (Nat.zero_le _)
          (by omega) (Nat.zero_le _) hHdrSz hDefP)
        hSt1Fail
      have hRun0' : DetSubRun encReachInitState reachInitDone reachInitAct
          (reachInitNext k D cHash cCap ΔFn) input subSmax PosMax (Nat.log2 vB + 1 + 1)
          ((0, false), hS1, (2, 2, false), (0, 1, 2, 0, 1, 0)) sFail := by
        refine DetSubRun.of_nop hSzS0 rfl hAct0 ?_
        simp only [reachInitNext, hHdrDone, hInLen, hInLog, ↓reduceIte]
        change DetSubRun _ _ _ _ _ _ _ _
          (if ok0 = true then ((1, false), hS1, (2, 2, false), (vB, 1, 2, 0, 1, 0)) else _) _
        simp only [hok0, ↓reduceIte]
        exact hSt1
      have hRun0 := hRun0'.mono (by omega : Nat.log2 vB + 1 + 1 ≤ 2 * Bmax + tPrime + 10)
      refine ⟨sFail, hRun0, rfl, ⟨fun h => by simp [reachInitOk, sFail] at h, fun h => ?_⟩,
        fun h => by simp [reachInitOk, sFail] at h⟩
      exact (hok1 ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩).elim
  · let sFail : ReachInitState := ((4, false), hS1, (2, 2, false), (0, 1, 2, 0, 1, 0))
    have hRun0' : DetSubRun encReachInitState reachInitDone reachInitAct
        (reachInitNext k D cHash cCap ΔFn) input subSmax PosMax 1
        ((0, false), hS1, (2, 2, false), (0, 1, 2, 0, 1, 0)) sFail := by
      refine DetSubRun.of_nop hSzS0 rfl hAct0 ?_
      simp only [reachInitNext, hHdrDone, hInLen, hInLog, ↓reduceIte]
      change DetSubRun _ _ _ _ _ _ _ _ (if ok0 = true then _ else sFail) sFail
      simp only [hok0]
      exact DetSubRun.of_done rfl hSzFail
    have hRun0 := hRun0'.mono (by omega : 1 ≤ 2 * Bmax + tPrime + 10)
    refine ⟨sFail, hRun0, rfl, ⟨fun h => by simp [reachInitOk, sFail] at h, fun h => ?_⟩,
      fun h => by simp [reachInitOk, sFail] at h⟩
    exfalso
    apply hok0
    simp only [ok0, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.1⟩

/-- Execution specification of `ReachInitState` on an arbitrary `input : List Bool`:
either rejects early (`initOk s1 = false`), or accepts with full parameter invariants satisfied. -/
theorem reachInit_run_any {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (D cHash cCap : ℕ) (hcCap : 1 ≤ cCap) (ΔFn : ℕ → ℕ)
    (input : List Bool) (Bmax subSmax tPrime : ℕ)
    (hB_ge : ∀ n ≤ input.length,
      let vB := vertexBound (k := k) (radix D n)
      let ℓ := Nat.log2 vB + 1
      let depth := 2 ^ ℓ
      let numV := (depth + 1) * (vB + 1)
      let r := (numV + 1) ^ 7
      2 * cwPrimeBase numV r ≤ Bmax ∧ 4 * (cwPrimeBase numV r) ^ 2 + 4 ≤ tPrime ∧
      4 ≤ Bmax ∧ ℓ ≤ Bmax ∧ depth ≤ Bmax ∧ r ≤ Bmax)
    (hB_def : 4 ≤ Bmax)
    (hSz :
      let cap := cCap * (Nat.log2 input.length + 1) + 20
      let Hmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
      let Pmax := 8 * (Nat.log2 Bmax + 1) + 8
      32 * (Nat.log2 Bmax + 1) + 4 * Hmax + 4 * Pmax + 32 ≤ subSmax) :
    let L := Nat.log2 input.length + 1
    let cap := cCap * L + 20
    let PosMax := input.length + 24 * cap + 30
    let tHdr := input.length + L + 24 * cap + 30
    ∃ s1, DetSubRun encReachInitState reachInitDone reachInitAct
        (reachInitNext k D cHash cCap ΔFn) input subSmax PosMax
        (tHdr + 2 * Bmax + tPrime + 10) reachInitStart s1 ∧
      (reachInitOk s1 = true →
        let hSt := s1.2.1; let n := hcHdrN hSt; let Δ := hcHdrDelta hSt
        let b := hcHdrB hSt; let m := hcHdrM hSt; let hlen := hcHdrHlen hSt
        let isEval := hcHdrIsEval hSt; let vB := vertexBound (k := k) (radix D n)
        let ℓ := Nat.log2 vB + 1; let depth := 2 ^ ℓ; let mEff := if isEval then m else m + 1
        let blk := min ℓ (mEff * Δ); let numV := (depth + 1) * (vB + 1); let r := (numV + 1) ^ 7
        hcHdrOk hSt = true ∧ n ≤ input.length ∧ 1 ≤ Δ ∧ Δ ≤ ΔFn n ∧ 1 ≤ b ∧
        b ≤ cHash * L ∧ hlen + n + m * b ≤ input.length ∧ mEff ≤ ℓ ∧
        (isEval = true → ℓ ≤ m * Δ) ∧ hcHdrCand hSt < 2 ^ cap ∧
        reachInitParams ntm D s1 =
          ((vB + 1, depth, 2 ^ blk, if isEval then 1 else 0, 0, startID ntm (radix D n),
            depth, vB, 0),
           ((hlen, n, Δ, b, m), (hcHdrCand hSt, vB + 1, depth, cwPrime numV r, r, isEval)))) := by
  intro L cap PosMax tHdr
  set Hmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
  set Pmax := 8 * (Nat.log2 Bmax + 1) + 8
  have hDefP : (encPrimeSearchState (2, 2, false)).length ≤ Pmax :=
    length_encPrimeSearchState_le (by omega) (by omega)
  obtain ⟨hS1, hHdrRun, hHdrSz, hInLen, hInLog, hHdrBds⟩ := hcHdrRead_run_any cCap hcCap input
  obtain ⟨s1, hContRun, hEqH, hOkIff, hPar⟩ := reachInit_from_hdr ntm D cHash cCap ΔFn input Bmax
    subSmax PosMax tPrime hS1 hHdrRun.done_eq_true hInLen hInLog hB_ge hB_def hHdrSz hSz
  refine ⟨s1, ?_, fun hok => ?_⟩
  · have hFull := DetSubRun.embed
      (emb := fun hSt => ((0, false), hSt, (2, 2, false), (0, 1, 2, 0, 1, 0)))
      (doneT := reachInitDone) (actT := reachInitAct) (nextT := reachInitNext k D cHash cCap ΔFn)
      (tMax := subSmax) hHdrRun
      (fun hSt hh => (length_encReachInitState_le (Nat.zero_le _) (Nat.zero_le _) (by omega)
        (by omega) (Nat.zero_le _) (by omega) (Nat.zero_le _) hh hDefP).trans hSz)
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun hSt rep hnd => by cases rep <;> simp [reachInitNext, hnd]) hContRun
    exact hFull.mono (le_of_eq (by dsimp only [tHdr, cap, L]; ring))
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hOkIff.mp hok
    rw [hEqH]; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, (hHdrBds h1).2.2.2.2.2, hPar hok⟩

end ReachBackendRuns

end Papers.arxiv_2512_09374

